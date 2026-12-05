module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naga V. C. Gudapati, Enrico Malaguti,
   Michele Monaci, "Network Design with Service Requirements: Scaling-up the Size of Solvable
   Problems", arXiv:2107.01101v1, https://arxiv.org/abs/2107.01101. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01101.Labeling

import Mathlib.Tactic

/-!
# Repaired Bi-Criteria Shortest-Path Labeling Algorithm for NDSR

This module formalizes the repaired exact constrained shortest-path labeling algorithm (Algorithm 2,
`algo:labelling-best`, Section 3.1 of `arXiv:2107.01101v1`) under standard Lean axioms.

As demonstrated by `Papers.arxiv_2107_01101.erratum2_mutual_dominance_empty_result`, literal
Algorithm 2 marks mutually equal labels at a vertex under symmetric non-strict dominance. The
repaired algorithm fixes this via asymmetric tie-breaking precedence:

1. An incoming label `ℓ'` is pruned (`pruned`) whenever **some** existing unmarked label `ℓ''` at
   `ℓ'.vertex` satisfies `DominatesNonStrict arcCost ℓ'' ℓ'` (in particular, ties are won by the
   existing unmarked label).
2. Otherwise (`¬ ∃ ℓ'' ∈ existingAtV, DominatesNonStrict arcCost ℓ'' ℓ'`), `ℓ'` is retained as
   unmarked and prunes only those existing unmarked labels `ℓ''` strictly dominated by `ℓ'`
   (`DominatesStrict arcCost ℓ' ℓ''`).

Under nonnegative arc costs and nonnegative metric weights (and distinct terminals `s^k ≠ t^k`),
the repaired algorithm strictly terminates in finitely many node expansions (`expandBestPathStep`),
maintains feasibility of all generated labels (`BestPathInv`), and returns a minimum-cost feasible
simple `s^k`–`t^k` path over `I.feasiblePaths k` whenever one exists.

## Main declarations

* `Papers.arxiv_2107_01101.NDSRInstance.BestPathState`: state tracking active nodes, unmarked
  labels, expanded labels, and dominance-pruned labels.
* `Papers.arxiv_2107_01101.NDSRInstance.insertBestLabel`: dominance-pruned label insertion with
  asymmetric tie-breaking.
* `Papers.arxiv_2107_01101.NDSRInstance.expandBestPathStep`: single outer-loop node expansion.
* `Papers.arxiv_2107_01101.NDSRInstance.BestPathReachable`: reachability under arbitrary active
  node selection.
* `Papers.arxiv_2107_01101.NDSRInstance.BestPathInv`: full inductive invariant for soundness and
  optimality.
* `Papers.arxiv_2107_01101.NDSRInstance.exists_terminal_bestPathState`: finite termination.
* `Papers.arxiv_2107_01101.NDSRInstance.bestPath_sound`,
  `Papers.arxiv_2107_01101.NDSRInstance.bestPath_complete_optimal`,
  `Papers.arxiv_2107_01101.NDSRInstance.exists_optimal_bestPath_label`: soundness, optimality, and
  optimal-path extraction.
* `Papers.arxiv_2107_01101.bestPath_witness_fin4`: non-degenerate cyclic 4-vertex witness
  exhibiting resource-infeasible shortcut pruning, strict Pareto dominance, and sink tie-breaking.

## Source correspondence

* Section 3.1, Algorithm 2 (`algo:labelling-best`, lines 824–881): `BestPathState`,
  `insertBestLabel`, `expandBestPathStep`, `exists_terminal_bestPathState`, `bestPath_sound`,
  `bestPath_complete_optimal`, `exists_optimal_bestPath_label`, `bestPath_sound_and_optimal`.

## Formalization Notes

* Repairs the symmetric non-strict dominance discrepancy in Algorithm 2 (`algo:labelling-best`,
  lines 830–833, 860–873, 878; see `Papers.arxiv_2107_01101.Labeling` and
  `Papers/arxiv_2107_01101/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Finset

namespace NDSRInstance

section RepairedAlgorithm2

variable {V K M : Type*} [Fintype V] [DecidableEq V] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- State of the dominance-pruned shortest-path labeling algorithm for commodity `k`: active node
set `T`, active unmarked labels, expanded labels, and dominance-pruned labels. -/
@[ext]
structure BestPathState (k : K) where
  /-- Active nodes `T` with pending unmarked labels. -/
  activeNodes : Finset V
  /-- Surviving unmarked labels waiting for expansion or output. -/
  unmarked : Finset (I.PathLabel k)
  /-- Labels already expanded from `unmarked`. -/
  expanded : Finset (I.PathLabel k)
  /-- Labels pruned by non-strict dominance. -/
  pruned : Finset (I.PathLabel k)

/-- Initial state of the dominance-pruned shortest-path labeling algorithm for commodity `k`:
`T = {s^k}`, one unmarked trivial label at `s^k`, and no expanded or pruned labels. -/
def initialBestPathState (k : K) : I.BestPathState k where
  activeNodes := {I.source k}
  unmarked := {I.initialLabel k}
  expanded := ∅
  pruned := ∅

/-- Asymmetric dominance-checked insertion of candidate label `ℓ'` into `s`: existing unmarked
labels win ties (`existsDom`), and otherwise `ℓ'` prunes only strictly dominated existing labels. -/
noncomputable def insertBestLabel {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ' : I.PathLabel k) (s : I.BestPathState k) : I.BestPathState k := by
  classical
  let existingAtV := s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)
  let existsDom := ∃ ℓ'' ∈ existingAtV, I.DominatesNonStrict arcCost ℓ'' ℓ'
  let domStrictOld := existingAtV.filter fun ℓ'' ↦ I.DominatesStrict arcCost ℓ' ℓ''
  exact if existsDom then
    { activeNodes := s.activeNodes
      unmarked := s.unmarked
      expanded := s.expanded
      pruned := insert ℓ' s.pruned }
  else
    { activeNodes :=
        if ℓ'.vertex ≠ I.sink k then insert ℓ'.vertex s.activeNodes else s.activeNodes
      unmarked := insert ℓ' (s.unmarked \ domStrictOld)
      expanded := s.expanded
      pruned := s.pruned ∪ domStrictOld }

omit [Fintype V] [DecidableRel I.graph.Adj] in
lemma insertBestLabel_def {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ' : I.PathLabel k) (s : I.BestPathState k) :
    I.insertBestLabel arcCost ℓ' s = (by
      classical
      let existingAtV := s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)
      let existsDom := ∃ ℓ'' ∈ existingAtV, I.DominatesNonStrict arcCost ℓ'' ℓ'
      let domStrictOld := existingAtV.filter fun ℓ'' ↦ I.DominatesStrict arcCost ℓ' ℓ''
      exact if existsDom then
        { activeNodes := s.activeNodes
          unmarked := s.unmarked
          expanded := s.expanded
          pruned := insert ℓ' s.pruned }
      else
        { activeNodes :=
            if ℓ'.vertex ≠ I.sink k then insert ℓ'.vertex s.activeNodes else s.activeNodes
          unmarked := insert ℓ' (s.unmarked \ domStrictOld)
          expanded := s.expanded
          pruned := s.pruned ∪ domStrictOld }) := rfl

/-- Single outer-loop expansion of node `u` in the dominance-pruned shortest-path labeling
algorithm. -/
noncomputable def expandBestPathStep {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (u : V) (s : I.BestPathState k) : I.BestPathState k := by
  classical
  let unmarkedAtU := s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u)
  let s₁ : I.BestPathState k :=
    { activeNodes := s.activeNodes.erase u
      unmarked := s.unmarked \ unmarkedAtU
      expanded := s.expanded ∪ unmarkedAtU
      pruned := s.pruned }
  let candidates := I.allPathsCandidates false unmarkedAtU
  exact candidates.toList.foldl (fun st ℓ' ↦ I.insertBestLabel arcCost ℓ' st) s₁

/-- Reachability relation for the dominance-pruned shortest-path labeling algorithm under arbitrary
node selections `u ∈ s₁.activeNodes`. -/
inductive BestPathReachable {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) :
    I.BestPathState k → I.BestPathState k → Prop
  | refl (s : I.BestPathState k) : BestPathReachable arcCost s s
  | step {s₁ s₂ s₃ : I.BestPathState k} {u : V} (hu : u ∈ s₁.activeNodes)
      (hstep : s₂ = I.expandBestPathStep arcCost u s₁)
      (hrest : BestPathReachable arcCost s₂ s₃) :
      BestPathReachable arcCost s₁ s₃

omit [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] in
/-- Immediate prefix parent of a non-trivial path label, or `none` for a length-zero label. -/
def parentLabel? {k : K} (ℓ : I.PathLabel k) : Option (I.PathLabel k) :=
  match ℓ with
  | ⟨_, ⟨@Quiver.Path.nil V ⟨I.graph.AdjHom⟩ _, _⟩⟩ => none
  | ⟨_, ⟨@Quiver.Path.cons V ⟨I.graph.AdjHom⟩ _ u _ q _, hp⟩⟩ => some ⟨u, ⟨q, hp.of_cons⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] in
@[simp]
lemma parentLabel?_initialLabel (k : K) : I.parentLabel? (I.initialLabel k) = none := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] in
@[simp]
lemma parentLabel?_extendLabel {k : K} (ℓ : I.PathLabel k) {v : V}
    (e : I.graph.AdjHom ℓ.vertex v) (hv : v ∉ ℓ.path.1.vertices) :
    I.parentLabel? (I.extendLabel ℓ e hv) = some ℓ := rfl

/-- Core inductive invariant for dominance-pruned shortest-path labeling on commodity `k`. -/
structure BestPathInv {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (s : I.BestPathState k) : Prop where
  /-- Every generated label (`unmarked`, `expanded`, or `pruned`) satisfies the resource bounds. -/
  all_feasible : ∀ ℓ ∈ s.unmarked ∪ s.expanded ∪ s.pruned, I.IsLabelFeasible ℓ
  /-- The trivial source label belongs to the union of all generated labels. -/
  initial_mem : I.initialLabel k ∈ s.unmarked ∪ s.expanded ∪ s.pruned
  /-- Unmarked and expanded label sets are disjoint. -/
  unmarked_expanded_disjoint : Disjoint s.unmarked s.expanded
  /-- Every active vertex currently holds at least one unmarked label. -/
  active_has_unmarked : ∀ v ∈ s.activeNodes, ∃ ℓ ∈ s.unmarked, ℓ.vertex = v
  /-- Every non-sink unmarked label keeps its endpoint in `activeNodes`. -/
  unmarked_ne_sink : ∀ ℓ ∈ s.unmarked, ℓ.vertex ≠ I.sink k → ℓ.vertex ∈ s.activeNodes
  /-- Every feasible one-arc extension of an expanded label has been generated. -/
  expanded_closed : ∀ ℓ ∈ s.expanded, ∀ {v : V} (e : I.graph.AdjHom ℓ.vertex v)
    (hv : v ∉ ℓ.path.1.vertices),
    I.IsLabelFeasible (I.extendLabel ℓ e hv) →
    I.extendLabel ℓ e hv ∈ s.unmarked ∪ s.expanded ∪ s.pruned
  /-- Every pruned label is non-trivially dominated by some surviving unmarked or expanded label
  at the same vertex. -/
  pruned_dominated : ∀ ℓp ∈ s.pruned, ∃ ℓd ∈ s.unmarked ∪ s.expanded,
    ℓd.vertex = ℓp.vertex ∧ I.DominatesNonStrict arcCost ℓd ℓp
  /-- Whenever `source k ≠ sink k`, the sink vertex never enters `activeNodes`. -/
  active_ne_sink : I.source k ≠ I.sink k → ∀ v ∈ s.activeNodes, v ≠ I.sink k
  /-- Whenever `source k ≠ sink k`, no sink label is ever expanded. -/
  expanded_ne_sink : I.source k ≠ I.sink k → ∀ ℓ ∈ s.expanded, ℓ.vertex ≠ I.sink k
  /-- The immediate prefix of every generated non-trivial label has already been expanded. -/
  parent_expanded : ∀ ℓ' ∈ s.unmarked ∪ s.expanded ∪ s.pruned,
    ∀ p, I.parentLabel? ℓ' = some p → p ∈ s.expanded

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- The initial state `initialBestPathState k` satisfies `BestPathInv` whenever `0 ≤ limit k m`. -/
lemma bestPathInv_initial {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (hlim : ∀ m : M, 0 ≤ I.limit k m) :
    I.BestPathInv arcCost (I.initialBestPathState k) where
  all_feasible ℓ hℓ m := by
    have h0 : ℓ = I.initialLabel k := by
      simpa [initialBestPathState] using hℓ
    subst h0
    rw [labelUsage_initialLabel]
    exact hlim m
  initial_mem := by simp [initialBestPathState]
  unmarked_expanded_disjoint := by simp [initialBestPathState]
  active_has_unmarked v hv := by
    simp only [initialBestPathState, mem_singleton] at hv ⊢
    exact ⟨I.initialLabel k, rfl, hv.symm⟩
  unmarked_ne_sink ℓ hℓ _ := by
    simp only [initialBestPathState, mem_singleton] at hℓ ⊢
    subst hℓ; rfl
  expanded_closed ℓ hℓ := by simp [initialBestPathState] at hℓ
  pruned_dominated ℓp hp := by simp [initialBestPathState] at hp
  active_ne_sink hne v hv := by
    simp only [initialBestPathState, mem_singleton] at hv
    subst hv; exact hne
  expanded_ne_sink _ ℓ hℓ := by simp [initialBestPathState] at hℓ
  parent_expanded ℓ' hℓ' p hp := by
    have h0 : ℓ' = I.initialLabel k := by simpa [initialBestPathState] using hℓ'
    subst h0
    simp at hp

omit [Fintype V] [DecidableRel I.graph.Adj] in
private lemma insertBestLabel_expanded {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ' : I.PathLabel k) (s : I.BestPathState k) :
    (I.insertBestLabel arcCost ℓ' s).expanded = s.expanded := by
  classical
  dsimp only [insertBestLabel]
  split_ifs <;> rfl

omit [Fintype V] [DecidableRel I.graph.Adj] in
private lemma insertBestLabel_total_eq {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ' : I.PathLabel k) (s : I.BestPathState k) :
    (I.insertBestLabel arcCost ℓ' s).unmarked ∪ (I.insertBestLabel arcCost ℓ' s).expanded ∪
        (I.insertBestLabel arcCost ℓ' s).pruned =
      insert ℓ' (s.unmarked ∪ s.expanded ∪ s.pruned) := by
  classical
  dsimp only [insertBestLabel]
  by_cases hdom : ∃ ℓ'' ∈ s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex),
      I.DominatesNonStrict arcCost ℓ'' ℓ'
  · simp only [hdom, ↓reduceIte]
    ext x; simp only [mem_insert, mem_union]; tauto
  · simp only [hdom, ↓reduceIte]
    ext x
    simp only [mem_insert, mem_union, mem_sdiff, mem_filter]
    by_cases hdx : (x ∈ s.unmarked ∧ x.vertex = ℓ'.vertex) ∧ I.DominatesStrict arcCost ℓ' x <;>
      tauto

private structure MidBestInv {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (s : I.BestPathState k) : Prop where
  all_feasible : ∀ ℓ ∈ s.unmarked ∪ s.expanded ∪ s.pruned, I.IsLabelFeasible ℓ
  initial_mem : I.initialLabel k ∈ s.unmarked ∪ s.expanded ∪ s.pruned
  unmarked_expanded_disjoint : Disjoint s.unmarked s.expanded
  active_has_unmarked : ∀ v ∈ s.activeNodes, ∃ ℓ ∈ s.unmarked, ℓ.vertex = v
  unmarked_ne_sink : ∀ ℓ ∈ s.unmarked, ℓ.vertex ≠ I.sink k → ℓ.vertex ∈ s.activeNodes
  pruned_dominated : ∀ ℓp ∈ s.pruned, ∃ ℓd ∈ s.unmarked ∪ s.expanded,
    ℓd.vertex = ℓp.vertex ∧ I.DominatesNonStrict arcCost ℓd ℓp
  active_ne_sink : I.source k ≠ I.sink k → ∀ v ∈ s.activeNodes, v ≠ I.sink k
  expanded_ne_sink : I.source k ≠ I.sink k → ∀ ℓ ∈ s.expanded, ℓ.vertex ≠ I.sink k
  parent_expanded : ∀ ℓ' ∈ s.unmarked ∪ s.expanded ∪ s.pruned,
    ∀ p, I.parentLabel? ℓ' = some p → p ∈ s.expanded

omit [Fintype V] [DecidableRel I.graph.Adj] in
private lemma insertBestLabel_preserves_mid {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) {ℓ' : I.PathLabel k}
    {s : I.BestPathState k} (hm : I.MidBestInv arcCost s)
    (hfresh : ℓ' ∉ s.unmarked ∪ s.expanded ∪ s.pruned) (hfeas : I.IsLabelFeasible ℓ')
    (hpar : ∀ p, I.parentLabel? ℓ' = some p → p ∈ s.expanded) :
    I.MidBestInv arcCost (I.insertBestLabel arcCost ℓ' s) := by
  classical
  have htot := I.insertBestLabel_total_eq arcCost ℓ' s
  have hexp := I.insertBestLabel_expanded arcCost ℓ' s
  have hall_f : ∀ ℓ ∈ (I.insertBestLabel arcCost ℓ' s).unmarked ∪
      (I.insertBestLabel arcCost ℓ' s).expanded ∪
      (I.insertBestLabel arcCost ℓ' s).pruned, I.IsLabelFeasible ℓ := by
    intro ℓ hℓ; rw [htot, mem_insert] at hℓ
    exact hℓ.elim (fun h ↦ h ▸ hfeas) (hm.all_feasible ℓ)
  have hinit_f : I.initialLabel k ∈ (I.insertBestLabel arcCost ℓ' s).unmarked ∪
      (I.insertBestLabel arcCost ℓ' s).expanded ∪
      (I.insertBestLabel arcCost ℓ' s).pruned := by
    rw [htot]; exact mem_insert_of_mem hm.initial_mem
  have hpar_f : ∀ ℓ'' ∈ (I.insertBestLabel arcCost ℓ' s).unmarked ∪
      (I.insertBestLabel arcCost ℓ' s).expanded ∪
      (I.insertBestLabel arcCost ℓ' s).pruned,
      ∀ p, I.parentLabel? ℓ'' = some p → p ∈ (I.insertBestLabel arcCost ℓ' s).expanded := by
    intro ℓ'' hℓ'' p hp; rw [htot, mem_insert] at hℓ''; rw [hexp]
    exact hℓ''.elim (fun h ↦ hpar p (h ▸ hp)) (fun h ↦ hm.parent_expanded ℓ'' h p hp)
  have hnotExp : ℓ' ∉ s.expanded :=
    fun h ↦ hfresh (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h))))
  refine ⟨hall_f, hinit_f, ?_, ?_, ?_, ?_, ?_, ?_, hpar_f⟩ <;>
    dsimp only [insertBestLabel]
  · by_cases hdom : ∃ ℓ'' ∈ s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex),
        I.DominatesNonStrict arcCost ℓ'' ℓ'
    · simp only [hdom, ↓reduceIte]; exact hm.unmarked_expanded_disjoint
    · simp only [hdom, ↓reduceIte, Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_insert.mp hx1 with rfl | hx1'
      · exact hnotExp hx2
      · exact Finset.disjoint_left.mp hm.unmarked_expanded_disjoint (mem_sdiff.mp hx1').1 hx2
  · by_cases hdom : ∃ ℓ'' ∈ s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex),
        I.DominatesNonStrict arcCost ℓ'' ℓ'
    · simp only [hdom, ↓reduceIte]; exact hm.active_has_unmarked
    · simp only [hdom, ↓reduceIte]
      intro v hv
      split_ifs at hv with hns
      · rcases mem_insert.mp hv with rfl | hv'
        · exact ⟨ℓ', mem_insert_self _ _, rfl⟩
        · obtain ⟨ℓ, hℓ, rfl⟩ := hm.active_has_unmarked v hv'
          by_cases hrm : ℓ ∈ (s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)).filter
              (fun ℓ'' ↦ I.DominatesStrict arcCost ℓ' ℓ'')
          · obtain ⟨hf, _⟩ := mem_filter.mp hrm
            exact ⟨ℓ', mem_insert_self _ _, (mem_filter.mp hf).2.symm⟩
          · exact ⟨ℓ, mem_insert_of_mem (mem_sdiff.mpr ⟨hℓ, hrm⟩), rfl⟩
      · obtain ⟨ℓ, hℓ, rfl⟩ := hm.active_has_unmarked v hv
        by_cases hrm : ℓ ∈ (s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)).filter
            (fun ℓ'' ↦ I.DominatesStrict arcCost ℓ' ℓ'')
        · obtain ⟨hf, _⟩ := mem_filter.mp hrm
          exact ⟨ℓ', mem_insert_self _ _, (mem_filter.mp hf).2.symm⟩
        · exact ⟨ℓ, mem_insert_of_mem (mem_sdiff.mpr ⟨hℓ, hrm⟩), rfl⟩
  · by_cases hdom : ∃ ℓ'' ∈ s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex),
        I.DominatesNonStrict arcCost ℓ'' ℓ'
    · simp only [hdom, ↓reduceIte]; exact hm.unmarked_ne_sink
    · simp only [hdom, ↓reduceIte]
      intro ℓ hℓ hns
      rcases mem_insert.mp hℓ with rfl | hℓ'
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hns h]
        exact mem_insert_self _ _
      · have hact := hm.unmarked_ne_sink ℓ (mem_sdiff.mp hℓ').1 hns
        split_ifs
        · exact mem_insert_of_mem hact
        · exact hact
  · by_cases hdom : ∃ ℓ'' ∈ s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex),
        I.DominatesNonStrict arcCost ℓ'' ℓ'
    · simp only [hdom, ↓reduceIte]
      intro ℓp hp
      rcases mem_insert.mp hp with rfl | hp
      · obtain ⟨ℓ'', hℓ'', hd⟩ := hdom
        obtain ⟨hunm, hv⟩ := mem_filter.mp hℓ''
        exact ⟨ℓ'', mem_union.mpr (Or.inl hunm), hv, hd⟩
      · exact hm.pruned_dominated ℓp hp
    · simp only [hdom, ↓reduceIte]
      have h_surv : ∀ ℓd ∈ s.unmarked ∪ s.expanded,
          ∃ ℓs ∈ insert ℓ' (s.unmarked \
            (s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)).filter
              (fun ℓ'' ↦ I.DominatesStrict arcCost ℓ' ℓ'')) ∪ s.expanded,
            ℓs.vertex = ℓd.vertex ∧ I.DominatesNonStrict arcCost ℓs ℓd := by
        intro ℓd hd
        rcases mem_union.mp hd with hunm | hex
        · by_cases hrm : ℓd ∈ (s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)).filter
              (fun ℓ'' ↦ I.DominatesStrict arcCost ℓ' ℓ'')
          · obtain ⟨hf, hs⟩ := mem_filter.mp hrm
            exact ⟨ℓ', mem_union.mpr (Or.inl (mem_insert_self _ _)),
              (mem_filter.mp hf).2.symm, hs.1⟩
          · exact ⟨ℓd, mem_union.mpr (Or.inl (mem_insert_of_mem (mem_sdiff.mpr ⟨hunm, hrm⟩))),
              rfl, I.dominatesNonStrict_refl arcCost ℓd⟩
        · exact ⟨ℓd, mem_union.mpr (Or.inr hex), rfl, I.dominatesNonStrict_refl arcCost ℓd⟩
      intro ℓp hp
      rcases mem_union.mp hp with hp_old | hp_new
      · obtain ⟨ℓd, hd, hveq, hdom_d⟩ := hm.pruned_dominated ℓp hp_old
        obtain ⟨ℓs, hs, hveq', hdom_s⟩ := h_surv ℓd hd
        exact ⟨ℓs, hs, hveq'.trans hveq, I.dominatesNonStrict_trans arcCost hdom_s hdom_d⟩
      · obtain ⟨hf, hs⟩ := mem_filter.mp hp_new
        exact ⟨ℓ', mem_union.mpr (Or.inl (mem_insert_self _ _)),
          (mem_filter.mp hf).2.symm, hs.1⟩
  · by_cases hdom : ∃ ℓ'' ∈ s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex),
        I.DominatesNonStrict arcCost ℓ'' ℓ'
    · simp only [hdom, ↓reduceIte]; exact hm.active_ne_sink
    · simp only [hdom, ↓reduceIte]
      intro hne v hv
      split_ifs at hv with hns
      · rcases mem_insert.mp hv with rfl | hv'
        · exact hns
        · exact hm.active_ne_sink hne v hv'
      · exact hm.active_ne_sink hne v hv
  · by_cases hdom : ∃ ℓ'' ∈ s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex),
        I.DominatesNonStrict arcCost ℓ'' ℓ'
    · simp only [hdom, ↓reduceIte]; exact hm.expanded_ne_sink
    · simp only [hdom, ↓reduceIte]; exact hm.expanded_ne_sink

omit [Fintype V] [DecidableRel I.graph.Adj] in
private lemma foldl_insertBestLabel_preserves {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (xs : List (I.PathLabel k))
    (s : I.BestPathState k) (hm : I.MidBestInv arcCost s) (hnodup : xs.Nodup)
    (hfresh : ∀ x ∈ xs, x ∉ s.unmarked ∪ s.expanded ∪ s.pruned)
    (hfeas : ∀ x ∈ xs, I.IsLabelFeasible x)
    (hpar : ∀ x ∈ xs, ∀ p, I.parentLabel? x = some p → p ∈ s.expanded) :
    let res := xs.foldl (fun st ℓ' ↦ I.insertBestLabel arcCost ℓ' st) s
    I.MidBestInv arcCost res ∧
      res.expanded = s.expanded ∧
      (s.unmarked ∪ s.expanded ∪ s.pruned ⊆ res.unmarked ∪ res.expanded ∪ res.pruned) ∧
      (∀ x ∈ xs, x ∈ res.unmarked ∪ res.expanded ∪ res.pruned) := by
  induction xs generalizing s with
  | nil => exact ⟨hm, rfl, Subset.rfl, fun _ hx ↦ by simp at hx⟩
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have ha_fresh := hfresh a List.mem_cons_self
    have ha_feas := hfeas a List.mem_cons_self
    have ha_par := hpar a List.mem_cons_self
    have hm1 := I.insertBestLabel_preserves_mid arcCost hm ha_fresh ha_feas ha_par
    have htot := I.insertBestLabel_total_eq arcCost a s
    have hexp := I.insertBestLabel_expanded arcCost a s
    rw [List.nodup_cons] at hnodup
    have hfresh' : ∀ x ∈ xs,
        x ∉ (I.insertBestLabel arcCost a s).unmarked ∪
          (I.insertBestLabel arcCost a s).expanded ∪
          (I.insertBestLabel arcCost a s).pruned := by
      intro x hx hmem
      rw [htot, mem_insert] at hmem
      rcases hmem with rfl | hmem'
      · exact hnodup.1 hx
      · exact hfresh x (List.mem_cons_of_mem a hx) hmem'
    have hpar' : ∀ x ∈ xs, ∀ p, I.parentLabel? x = some p →
        p ∈ (I.insertBestLabel arcCost a s).expanded := by
      intro x hx p hp; rw [hexp]; exact hpar x (List.mem_cons_of_mem a hx) p hp
    obtain ⟨hm_res, hexp_res, hsub_res, hxs_res⟩ := ih (I.insertBestLabel arcCost a s) hm1
      hnodup.2 hfresh' (fun x hx ↦ hfeas x (List.mem_cons_of_mem a hx)) hpar'
    refine ⟨hm_res, hexp_res.trans hexp, ?_, ?_⟩
    · intro x hx; apply hsub_res; rw [htot]; exact mem_insert_of_mem hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · apply hsub_res; rw [htot]; exact mem_insert_self _ _
      · exact hxs_res x hx'

/-- Expanding any active node `u ∈ s.activeNodes` preserves `BestPathInv`. -/
lemma bestPathInv_expandBestPathStep {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    {s : I.BestPathState k} (hinv : I.BestPathInv arcCost s) {u : V} (hu : u ∈ s.activeNodes) :
    I.BestPathInv arcCost (I.expandBestPathStep arcCost u s) := by
  classical
  dsimp only [expandBestPathStep]
  set unmarkedAtU := s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u)
  set s₁ : I.BestPathState k :=
    { activeNodes := s.activeNodes.erase u
      unmarked := s.unmarked \ unmarkedAtU
      expanded := s.expanded ∪ unmarkedAtU
      pruned := s.pruned }
  set candidates := I.allPathsCandidates false unmarkedAtU
  have hs1_tot : s₁.unmarked ∪ s₁.expanded ∪ s₁.pruned = s.unmarked ∪ s.expanded ∪ s.pruned := by
    ext x; simp only [s₁, unmarkedAtU, mem_union, mem_sdiff, mem_filter]
    by_cases hxu : x ∈ s.unmarked ∧ x.vertex = u <;> simp [hxu]
  have hs1_ue : s₁.unmarked ∪ s₁.expanded = s.unmarked ∪ s.expanded := by
    ext x; simp only [s₁, unmarkedAtU, mem_union, mem_sdiff, mem_filter]
    by_cases hxu : x ∈ s.unmarked ∧ x.vertex = u <;> simp [hxu]
  have hm1 : I.MidBestInv arcCost s₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ℓ hℓ; rw [hs1_tot] at hℓ; exact hinv.all_feasible ℓ hℓ
    · rw [hs1_tot]; exact hinv.initial_mem
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_sdiff.mp hx1 with ⟨hx_unm, hx_notU⟩
      rcases mem_union.mp hx2 with hx_exp | hx_U
      · exact Finset.disjoint_left.mp hinv.unmarked_expanded_disjoint hx_unm hx_exp
      · exact hx_notU hx_U
    · intro v hv
      obtain ⟨hvu, hv'⟩ := mem_erase.mp hv
      obtain ⟨ℓ, hℓ, rfl⟩ := hinv.active_has_unmarked v hv'
      refine ⟨ℓ, mem_sdiff.mpr ⟨hℓ, fun hmem ↦ hvu (mem_filter.mp hmem).2⟩, rfl⟩
    · intro ℓ hℓ hns
      obtain ⟨hℓ_unm, hℓ_notU⟩ := mem_sdiff.mp hℓ
      refine mem_erase.mpr ⟨fun hvu ↦ hℓ_notU (mem_filter.mpr ⟨hℓ_unm, hvu⟩),
        hinv.unmarked_ne_sink ℓ hℓ_unm hns⟩
    · intro ℓp hp
      obtain ⟨ℓd, hd, hveq, hdom⟩ := hinv.pruned_dominated ℓp hp
      exact ⟨ℓd, hs1_ue ▸ hd, hveq, hdom⟩
    · intro hne v hv; exact hinv.active_ne_sink hne v (mem_erase.mp hv).2
    · intro hne ℓ hℓ
      rcases mem_union.mp hℓ with h_exp | h_U
      · exact hinv.expanded_ne_sink hne ℓ h_exp
      · rw [(mem_filter.mp h_U).2]; exact hinv.active_ne_sink hne u hu
    · intro ℓ' hℓ' p hp
      rw [hs1_tot] at hℓ'
      exact mem_union.mpr (Or.inl (hinv.parent_expanded ℓ' hℓ' p hp))
  have hfresh : ∀ x ∈ candidates.toList, x ∉ s₁.unmarked ∪ s₁.expanded ∪ s₁.pruned := by
    intro x hx hmem
    rw [hs1_tot] at hmem
    obtain ⟨ℓ, hℓ, v, e, hv, rfl, _⟩ :=
      (I.mem_allPathsCandidates_iff false unmarkedAtU x).mp (mem_toList.mp hx)
    have hpar :=
      hinv.parent_expanded (I.extendLabel ℓ e hv) hmem ℓ (I.parentLabel?_extendLabel ℓ e hv)
    exact Finset.disjoint_left.mp hinv.unmarked_expanded_disjoint (mem_filter.mp hℓ).1 hpar
  have hfeas : ∀ x ∈ candidates.toList, I.IsLabelFeasible x := by
    intro x hx
    obtain ⟨ℓ, _, v, e, hv, rfl, hf, _⟩ :=
      (I.mem_allPathsCandidates_iff false unmarkedAtU x).mp (mem_toList.mp hx)
    exact hf
  have hpar : ∀ x ∈ candidates.toList, ∀ p, I.parentLabel? x = some p → p ∈ s₁.expanded := by
    intro x hx p hp
    obtain ⟨ℓ, hℓ, v, e, hv, rfl, _⟩ :=
      (I.mem_allPathsCandidates_iff false unmarkedAtU x).mp (mem_toList.mp hx)
    rw [I.parentLabel?_extendLabel] at hp
    cases hp
    exact mem_union.mpr (Or.inr hℓ)
  obtain ⟨hm_res, hexp_res, hsub_res, hcand_res⟩ :=
    I.foldl_insertBestLabel_preserves arcCost candidates.toList s₁ hm1
      (Finset.nodup_toList candidates) hfresh hfeas hpar
  refine ⟨hm_res.all_feasible, hm_res.initial_mem, hm_res.unmarked_expanded_disjoint,
    hm_res.active_has_unmarked, hm_res.unmarked_ne_sink, ?_, hm_res.pruned_dominated,
    hm_res.active_ne_sink, hm_res.expanded_ne_sink, hm_res.parent_expanded⟩
  intro ℓ hℓ v e hv hfeas_ext
  rw [hexp_res] at hℓ
  rcases mem_union.mp hℓ with h_exp | h_U
  · apply hsub_res
    rw [hs1_tot]
    exact hinv.expanded_closed ℓ h_exp e hv hfeas_ext
  · apply hcand_res
    rw [mem_toList, I.mem_allPathsCandidates_iff]
    exact ⟨ℓ, h_U, v, e, hv, rfl, hfeas_ext, fun h ↦ by cases h⟩

/-- Every state reachable under `BestPathReachable` from `initialBestPathState k` preserves
`BestPathInv` whenever `0 ≤ limit k m`. -/
theorem bestPathReachable_preserves_inv {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (hlim : ∀ m : M, 0 ≤ I.limit k m) {s₂ : I.BestPathState k}
    (hr : I.BestPathReachable arcCost (I.initialBestPathState k) s₂) :
    I.BestPathInv arcCost s₂ := by
  suffices h : ∀ s₁ s₂, I.BestPathReachable arcCost s₁ s₂ →
      I.BestPathInv arcCost s₁ → I.BestPathInv arcCost s₂ from
    h (I.initialBestPathState k) s₂ hr (I.bestPathInv_initial arcCost hlim)
  intro s₁ s₂ hreach hinv₁
  induction hreach with
  | refl => exact hinv₁
  | step hu hstep _ ih =>
    subst hstep
    exact ih (I.bestPathInv_expandBestPathStep arcCost hinv₁ hu)

/-- Strict finite progress: expanding any active node strictly shrinks `allPathLabels k \ expanded`.
-/
lemma card_unexpanded_lt_expandBestPathStep {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) {s : I.BestPathState k}
    (hinv : I.BestPathInv arcCost s) {u : V} (hu : u ∈ s.activeNodes) :
    (I.allPathLabels k \ (I.expandBestPathStep arcCost u s).expanded).card <
      (I.allPathLabels k \ s.expanded).card := by
  classical
  have hexp_eq : (I.expandBestPathStep arcCost u s).expanded =
      s.expanded ∪ s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u) := by
    dsimp only [expandBestPathStep]
    have hfold : ∀ (xs : List (I.PathLabel k)) (st : I.BestPathState k),
        (xs.foldl (fun st ℓ' ↦ I.insertBestLabel arcCost ℓ' st) st).expanded = st.expanded := by
      intro xs
      induction xs with
      | nil => intro st; rfl
      | cons a xs ih =>
        intro st
        simp only [List.foldl_cons]
        exact (ih (I.insertBestLabel arcCost a st)).trans (I.insertBestLabel_expanded arcCost a st)
    exact hfold _ _
  obtain ⟨ℓ, hℓ_unm, hℓ_v⟩ := hinv.active_has_unmarked u hu
  have hℓ_notExp : ℓ ∉ s.expanded :=
    Finset.disjoint_left.mp hinv.unmarked_expanded_disjoint hℓ_unm
  have hℓ_U : ℓ ∈ s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u) := mem_filter.mpr ⟨hℓ_unm, hℓ_v⟩
  have hsub : I.allPathLabels k \ (I.expandBestPathStep arcCost u s).expanded ⊂
      I.allPathLabels k \ s.expanded := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨ℓ, mem_sdiff.mpr ⟨I.mem_allPathLabels k ℓ, hℓ_notExp⟩, fun h ↦ ?_⟩
      exact (mem_sdiff.mp h).2 (hexp_eq ▸ mem_union.mpr (Or.inr hℓ_U))
    · intro x hx
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hx_exp ↦ ?_⟩
      exact (mem_sdiff.mp hx).2 (hexp_eq ▸ mem_union.mpr (Or.inl hx_exp))
  exact Finset.card_lt_card hsub

/-- **Termination of dominance-pruned shortest-path labeling.** From any state satisfying
`BestPathInv`, there exists a reachable terminal state with `activeNodes = ∅`. -/
theorem exists_terminal_bestPathState {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    {s : I.BestPathState k} (hinv : I.BestPathInv arcCost s) :
    ∃ sTerm : I.BestPathState k,
      I.BestPathReachable arcCost s sTerm ∧ sTerm.activeNodes = ∅ := by
  classical
  have hwf : ∀ n : ℕ, ∀ s : I.BestPathState k,
      (I.allPathLabels k \ s.expanded).card = n →
      I.BestPathInv arcCost s →
      ∃ sTerm : I.BestPathState k,
        I.BestPathReachable arcCost s sTerm ∧ sTerm.activeNodes = ∅ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hn hinv_s
      by_cases hact : s.activeNodes.Nonempty
      · obtain ⟨u, hu⟩ := hact
        have hlt := I.card_unexpanded_lt_expandBestPathStep arcCost hinv_s hu
        rw [hn] at hlt
        obtain ⟨sTerm, hr, hterm⟩ := ih _ hlt (I.expandBestPathStep arcCost u s) rfl
          (I.bestPathInv_expandBestPathStep arcCost hinv_s hu)
        exact ⟨sTerm, BestPathReachable.step hu rfl hr, hterm⟩
      · exact ⟨s, BestPathReachable.refl s, Finset.not_nonempty_iff_eq_empty.mp hact⟩
  exact hwf _ s rfl hinv

/-- **Soundness of dominance-pruned shortest-path labeling.** Every unmarked label at `I.sink k` in
a reachable state yields a valid feasible simple `s^k`–`t^k` path in `I.feasiblePaths k`. -/
theorem bestPath_sound {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (hsound : I.source k ≠ I.sink k ∨ ∀ m : M, 0 ≤ I.limit k m)
    {s : I.BestPathState k} (hr : I.BestPathReachable arcCost (I.initialBestPathState k) s)
    {ℓ : I.PathLabel k} (hℓ : ℓ ∈ s.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k)) :
    I.IsPathFeasible k (I.toSimplePath ℓ (mem_filter.mp hℓ).2) := by
  classical
  have hall : ∀ s₁ s₂, I.BestPathReachable arcCost s₁ s₂ →
      (∀ x ∈ s₁.unmarked ∪ s₁.expanded ∪ s₁.pruned,
        x = I.initialLabel k ∨ I.IsLabelFeasible x) →
      ∀ x ∈ s₂.unmarked ∪ s₂.expanded ∪ s₂.pruned,
        x = I.initialLabel k ∨ I.IsLabelFeasible x := by
    intro s₁ s₂ hreach h₀
    induction hreach with
    | refl => exact h₀
    | @step a b c u _ hstep _ ih =>
      subst hstep
      refine ih fun x hx ↦ ?_
      dsimp only [expandBestPathStep] at hx
      set uAt := a.unmarked.filter (fun ℓ ↦ ℓ.vertex = u)
      set a₁ : I.BestPathState k :=
        { activeNodes := a.activeNodes.erase u
          unmarked := a.unmarked \ uAt
          expanded := a.expanded ∪ uAt
          pruned := a.pruned }
      have hfold : ∀ (xs : List (I.PathLabel k)) (st : I.BestPathState k),
          (∀ y ∈ st.unmarked ∪ st.expanded ∪ st.pruned,
            y = I.initialLabel k ∨ I.IsLabelFeasible y) →
          (∀ y ∈ xs, I.IsLabelFeasible y) →
          ∀ y ∈ (xs.foldl (fun st ℓ' ↦ I.insertBestLabel arcCost ℓ' st) st).unmarked ∪
            (xs.foldl (fun st ℓ' ↦ I.insertBestLabel arcCost ℓ' st) st).expanded ∪
            (xs.foldl (fun st ℓ' ↦ I.insertBestLabel arcCost ℓ' st) st).pruned,
            y = I.initialLabel k ∨ I.IsLabelFeasible y := by
        intro xs
        induction xs with
        | nil => intro st hst _; exact hst
        | cons z zs ih_zs =>
          intro st hst hzs
          simp only [List.foldl_cons]
          refine ih_zs (I.insertBestLabel arcCost z st) (fun y hy ↦ ?_)
            (fun y hy ↦ hzs y (List.mem_cons_of_mem _ hy))
          rw [I.insertBestLabel_total_eq, mem_insert] at hy
          rcases hy with rfl | hy'
          · exact Or.inr (hzs y List.mem_cons_self)
          · exact hst y hy'
      refine hfold _ a₁ (fun y hy ↦ h₀ y ?_) (fun y hy ↦ ?_) x hx
      · rcases mem_union.mp hy with hy_ue | hy_p
        · rcases mem_union.mp hy_ue with hy_u | hy_e
          · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mp hy_u).1)))
          · rcases mem_union.mp hy_e with hy_e0 | hy_uAt
            · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hy_e0)))
            · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mp hy_uAt).1)))
        · exact mem_union.mpr (Or.inr hy_p)
      · obtain ⟨_, _, _, _, _, rfl, hf, _⟩ :=
          (I.mem_allPathsCandidates_iff false uAt y).mp (mem_toList.mp hy)
        exact hf
  have hℓ_tot : ℓ ∈ s.unmarked ∪ s.expanded ∪ s.pruned :=
    mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mp hℓ).1)))
  have hdisj := hall (I.initialBestPathState k) s hr (fun x hx ↦ Or.inl (by
    simpa [initialBestPathState] using hx)) ℓ hℓ_tot
  rw [I.isPathFeasible_toSimplePath_iff ℓ (mem_filter.mp hℓ).2]
  rcases hdisj with rfl | hfeas
  · have hlim : ∀ m : M, 0 ≤ I.limit k m := by
      rcases hsound with hne | hlim
      · exact absurd (mem_filter.mp hℓ).2 hne
      · exact hlim
    intro m
    rw [labelUsage_initialLabel]
    exact hlim m
  · exact hfeas

omit [Fintype V] [DecidableRel I.graph.Adj] in
private lemma bestPathInv_prefix_mem {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    {s : I.BestPathState k} (hinv : I.BestPathInv arcCost s)
    {v w : V} (pre : TauCeti.ArrowWalk I.graph.AdjHom (I.source k) v)
    (suf : TauCeti.ArrowWalk I.graph.AdjHom v w) (hp : (pre.comp suf).IsPath)
    (hmem : (⟨w, ⟨pre.comp suf, hp⟩⟩ : I.PathLabel k) ∈ s.unmarked ∪ s.expanded ∪ s.pruned) :
    (⟨v, ⟨pre, hp.of_comp_left⟩⟩ : I.PathLabel k) ∈ s.unmarked ∪ s.expanded ∪ s.pruned := by
  induction suf with
  | nil => exact hmem
  | @cons z u suf₀ e ih =>
    have hpar : I.parentLabel? ⟨u, ⟨(pre.comp suf₀).cons e, hp⟩⟩ =
        some ⟨z, ⟨pre.comp suf₀, hp.of_cons⟩⟩ := rfl
    have hexp := hinv.parent_expanded ⟨u, ⟨(pre.comp suf₀).cons e, hp⟩⟩ hmem _ hpar
    exact ih hp.of_cons (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hexp))))

omit [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] in
private lemma walkCost_comp_left_le {c : TauCeti.Assignment I.graph.AdjHom ℝ} (hc : 0 ≤ c)
    {s u v : V} (pre : TauCeti.ArrowWalk I.graph.AdjHom s u)
    (suf : TauCeti.ArrowWalk I.graph.AdjHom u v) :
    TauCeti.walkCost c pre ≤ TauCeti.walkCost c (pre.comp suf) := by
  rw [TauCeti.walkCost_comp]
  exact le_add_of_nonneg_right (I.walkCost_nonneg_of_nonneg hc suf)

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- **Completeness and dominance optimality of dominance-pruned shortest-path labeling.** Under
nonnegative arc costs, nonnegative metric weights, and distinct terminals `I.source k ≠ I.sink k`,
every feasible simple `s^k`–`t^k` path `p` is non-strictly dominated by some unmarked sink label in
any terminal state satisfying `BestPathInv`. -/
theorem bestPath_complete_optimal {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (hc : 0 ≤ arcCost) (hw : ∀ m : M, 0 ≤ I.weight k m) (hne : I.source k ≠ I.sink k)
    {s : I.BestPathState k} (hinv : I.BestPathInv arcCost s) (hterm : s.activeNodes = ∅)
    (p : I.FeasiblePath k) :
    ∃ ℓ ∈ s.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k),
      I.labelCost arcCost ℓ ≤ TauCeti.walkCost arcCost p.1.1 ∧
      ∀ m : M, I.labelUsage k ℓ m ≤ TauCeti.walkCost (I.weight k m) p.1.1 := by
  have hsub : ∀ {v : V} (q : TauCeti.ArrowWalk I.graph.AdjHom (I.source k) v)
      (hq : q.IsPath) (suf : TauCeti.ArrowWalk I.graph.AdjHom v (I.sink k)),
      p.1.1 = TauCeti.ArrowWalk.comp q suf →
      ∃ ℓ ∈ s.unmarked ∪ s.expanded,
        ℓ.vertex = v ∧ I.DominatesNonStrict arcCost ℓ ⟨v, ⟨q, hq⟩⟩ := by
    intro v q
    induction q with
    | nil =>
      intro hq suf _
      rcases mem_union.mp hinv.initial_mem with hue | hp
      · exact ⟨I.initialLabel k, hue, rfl, le_rfl, fun _ ↦ le_rfl⟩
      · obtain ⟨ℓd, hd, hv, hdom⟩ := hinv.pruned_dominated (I.initialLabel k) hp
        exact ⟨ℓd, hd, hv, hdom⟩
    | @cons u v q₀ e ih =>
      intro hq suf hpq
      let q₀w : TauCeti.ArrowWalk I.graph.AdjHom (I.source k) u := q₀
      let e' : I.graph.AdjHom u v := e
      let q₁w : TauCeti.ArrowWalk I.graph.AdjHom (I.source k) v := TauCeti.ArrowWalk.cons q₀w e'
      let stepw : TauCeti.ArrowWalk I.graph.AdjHom u v :=
        TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil u) e'
      have hpq₀ : p.1.1 = TauCeti.ArrowWalk.comp q₀w (TauCeti.ArrowWalk.comp stepw suf) :=
        hpq.trans (@Quiver.Path.comp_assoc V ⟨I.graph.AdjHom⟩ _ _ _ _ q₀w stepw suf)
      obtain ⟨ℓ₀, hℓ₀_ue, hℓ₀_v, hdom₀⟩ :=
        ih hq.of_cons (TauCeti.ArrowWalk.comp stepw suf) hpq₀
      have hℓ_cand : ∃ ℓc ∈ s.unmarked ∪ s.expanded ∪ s.pruned,
          ℓc.vertex = v ∧ I.DominatesNonStrict arcCost ℓc ⟨v, ⟨q₁w, hq⟩⟩ := by
        by_cases hv_in : v ∈ ℓ₀.path.1.vertices
        · cases ℓ₀ with
          | mk u' p₀ =>
            cases p₀ with
            | mk w₀ hw₀ =>
              dsimp only at hℓ₀_v
              subst hℓ₀_v
              obtain ⟨pre, suf₀, hcomp⟩ :=
                @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨I.graph.AdjHom⟩ _ _ w₀ v hv_in
              subst hcomp
              have hpre_mem : (⟨v, ⟨pre, hw₀.of_comp_left⟩⟩ : I.PathLabel k) ∈
                  s.unmarked ∪ s.expanded ∪ s.pruned :=
                I.bestPathInv_prefix_mem arcCost hinv pre suf₀ hw₀
                  (mem_union.mpr (Or.inl hℓ₀_ue))
              refine ⟨⟨v, ⟨pre, hw₀.of_comp_left⟩⟩, hpre_mem, rfl, ?_, fun m ↦ ?_⟩
              · change TauCeti.walkCost arcCost pre ≤ TauCeti.walkCost arcCost q₁w
                calc TauCeti.walkCost arcCost pre
                    ≤ TauCeti.walkCost arcCost (TauCeti.ArrowWalk.comp pre suf₀) :=
                      I.walkCost_comp_left_le hc pre suf₀
                  _ ≤ TauCeti.walkCost arcCost q₀w := hdom₀.1
                  _ ≤ TauCeti.walkCost arcCost q₀w + arcCost e' :=
                      le_add_of_nonneg_right (hc _ _ e')
                  _ = TauCeti.walkCost arcCost q₁w := (TauCeti.walkCost_cons _ _ _).symm
              · change TauCeti.walkCost (I.weight k m) pre ≤
                    TauCeti.walkCost (I.weight k m) q₁w
                calc TauCeti.walkCost (I.weight k m) pre
                    ≤ TauCeti.walkCost (I.weight k m) (TauCeti.ArrowWalk.comp pre suf₀) :=
                      I.walkCost_comp_left_le (hw m) pre suf₀
                  _ ≤ TauCeti.walkCost (I.weight k m) q₀w := hdom₀.2 m
                  _ ≤ TauCeti.walkCost (I.weight k m) q₀w + I.weight k m e' :=
                      le_add_of_nonneg_right (hw m _ _ e')
                  _ = TauCeti.walkCost (I.weight k m) q₁w := (TauCeti.walkCost_cons _ _ _).symm
        · have hu_ne_sink : u ≠ I.sink k := by
            have harr : ⟨u, v, e'⟩ ∈ p.1.1.arrows := by
              rw [hpq, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]
              simp only [List.mem_append, List.mem_singleton]
              exact Or.inl (Or.inr rfl)
            exact p.1.2.fst_ne_of_mem_arrows harr
          have hℓ₀_exp : ℓ₀ ∈ s.expanded := by
            rcases mem_union.mp hℓ₀_ue with h_unm | h_exp
            · exfalso
              have hact := hinv.unmarked_ne_sink ℓ₀ h_unm (hℓ₀_v ▸ hu_ne_sink)
              rw [hterm] at hact
              exact Finset.notMem_empty _ hact
            · exact h_exp
          let he' : I.graph.AdjHom ℓ₀.vertex v := hℓ₀_v ▸ e
          have hce : arcCost he' = arcCost e' := by
            dsimp only [he', e']; cases hℓ₀_v; rfl
          have hwe : ∀ m : M, I.weight k m he' = I.weight k m e' := fun m ↦ by
            dsimp only [he', e']; cases hℓ₀_v; rfl
          have hfeas_ext : I.IsLabelFeasible (I.extendLabel ℓ₀ he' hv_in) := by
            intro m
            rw [I.labelUsage_extendLabel]
            have hstep_cost : I.labelUsage k ℓ₀ m + I.weight k m he' ≤
                TauCeti.walkCost (I.weight k m) q₁w := by
              change I.labelUsage k ℓ₀ m + I.weight k m he' ≤
                TauCeti.walkCost (I.weight k m) (TauCeti.ArrowWalk.cons q₀w e')
              rw [TauCeti.walkCost_cons, hwe m]
              exact add_le_add (hdom₀.2 m) le_rfl
            have hcomp_le : TauCeti.walkCost (I.weight k m) q₁w ≤
                TauCeti.walkCost (I.weight k m) p.1.1 := by
              rw [hpq]
              exact I.walkCost_comp_left_le (hw m) q₁w suf
            exact hstep_cost.trans (hcomp_le.trans (p.2 m))
          refine ⟨I.extendLabel ℓ₀ he' hv_in,
            hinv.expanded_closed ℓ₀ hℓ₀_exp he' hv_in hfeas_ext, rfl, ?_, fun m ↦ ?_⟩
          · rw [I.labelCost_extendLabel]
            change I.labelCost arcCost ℓ₀ + arcCost he' ≤
              TauCeti.walkCost arcCost (TauCeti.ArrowWalk.cons q₀w e')
            rw [TauCeti.walkCost_cons, hce]
            exact add_le_add hdom₀.1 le_rfl
          · rw [I.labelUsage_extendLabel]
            change I.labelUsage k ℓ₀ m + I.weight k m he' ≤
              TauCeti.walkCost (I.weight k m) (TauCeti.ArrowWalk.cons q₀w e')
            rw [TauCeti.walkCost_cons, hwe m]
            exact add_le_add (hdom₀.2 m) le_rfl
      obtain ⟨ℓc, hℓc_tot, hℓc_v, hdom_c⟩ := hℓ_cand
      rcases mem_union.mp hℓc_tot with h_ue | h_pruned
      · exact ⟨ℓc, h_ue, hℓc_v, hdom_c⟩
      · obtain ⟨ℓd, hℓd_ue, hℓd_v, hdom_d⟩ := hinv.pruned_dominated ℓc h_pruned
        exact ⟨ℓd, hℓd_ue, hℓd_v.trans hℓc_v, I.dominatesNonStrict_trans arcCost hdom_d hdom_c⟩
  obtain ⟨ℓ, hℓ_ue, hℓ_v, hdom⟩ :=
    hsub p.1.1 p.1.2 (TauCeti.ArrowWalk.nil (I.sink k)) rfl
  have hℓ_unm : ℓ ∈ s.unmarked := by
    rcases mem_union.mp hℓ_ue with h_unm | h_exp
    · exact h_unm
    · exact absurd hℓ_v (hinv.expanded_ne_sink hne ℓ h_exp)
  exact ⟨ℓ, mem_filter.mpr ⟨hℓ_unm, hℓ_v⟩, hdom.1, hdom.2⟩

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- **Optimal-path extraction for dominance-pruned shortest-path labeling.** In any terminal state
satisfying `BestPathInv` whenever `I.feasiblePaths k` is nonempty (with `0 ≤ arcCost`,
`0 ≤ weight k`, and `I.source k ≠ I.sink k`), the minimum-cost unmarked label at `I.sink k` yields
a feasible simple `s^k`–`t^k` path whose `arcCost`-weight is at most that of every path in
`I.feasiblePaths k`. -/
theorem exists_optimal_bestPath_label [Finite V] {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (hc : 0 ≤ arcCost)
    (hw : ∀ m : M, 0 ≤ I.weight k m) (hne : I.source k ≠ I.sink k) {s : I.BestPathState k}
    (hinv : I.BestPathInv arcCost s) (hterm : s.activeNodes = ∅)
    (hne_path : (I.feasiblePaths k).Nonempty) :
    ∃ (ℓ : I.PathLabel k) (hℓ : ℓ ∈ s.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k)),
      I.IsPathFeasible k (I.toSimplePath ℓ (mem_filter.mp hℓ).2) ∧
      ∀ p ∈ I.feasiblePaths k,
        I.labelCost arcCost ℓ ≤ TauCeti.walkCost arcCost p.1.1 := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne_path
  obtain ⟨ℓ₀, hℓ₀, _⟩ := I.bestPath_complete_optimal arcCost hc hw hne hinv hterm p₀
  have hne_sink : (s.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k)).Nonempty := ⟨ℓ₀, hℓ₀⟩
  obtain ⟨ℓ_opt, hℓ_opt, hmin⟩ :=
    (s.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k)).exists_min_image
      (I.labelCost arcCost) hne_sink
  refine ⟨ℓ_opt, hℓ_opt, ?_, fun p hp ↦ ?_⟩
  · exact (I.isPathFeasible_toSimplePath_iff ℓ_opt (mem_filter.mp hℓ_opt).2).mpr
      (hinv.all_feasible ℓ_opt (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inl (mem_filter.mp hℓ_opt).1)))))
  · obtain ⟨ℓp, hℓp, hcost_le, _⟩ :=
      I.bestPath_complete_optimal arcCost hc hw hne hinv hterm p
    exact (hmin ℓp hℓp).trans hcost_le

/-- **End-to-end correctness of dominance-pruned shortest-path labeling.** Starting from
`initialBestPathState k`, the algorithm terminates at a reachable state `sTerm` whose unmarked sink
labels are all feasible and contain a global minimum-cost feasible simple `s^k`–`t^k` path. -/
theorem bestPath_sound_and_optimal {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (hc : 0 ≤ arcCost) (hw : ∀ m : M, 0 ≤ I.weight k m) (hne : I.source k ≠ I.sink k)
    (hne_path : (I.feasiblePaths k).Nonempty) :
    ∃ sTerm : I.BestPathState k,
      I.BestPathReachable arcCost (I.initialBestPathState k) sTerm ∧
      sTerm.activeNodes = ∅ ∧
      (∀ (ℓ : I.PathLabel k) (hℓ : ℓ ∈ sTerm.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k)),
        I.IsPathFeasible k (I.toSimplePath ℓ (mem_filter.mp hℓ).2)) ∧
      ∃ (ℓ : I.PathLabel k) (hℓ : ℓ ∈ sTerm.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k)),
        I.IsPathFeasible k (I.toSimplePath ℓ (mem_filter.mp hℓ).2) ∧
        ∀ p ∈ I.feasiblePaths k,
          TauCeti.walkCost arcCost (I.toSimplePath ℓ (mem_filter.mp hℓ).2).1 ≤
            TauCeti.walkCost arcCost p.1.1 := by
  obtain ⟨p₀, hp₀⟩ := hne_path
  have hlim : ∀ m : M, 0 ≤ I.limit k m := fun m ↦
    (I.walkCost_nonneg_of_nonneg (hw m) p₀.1.1).trans (p₀.2 m)
  obtain ⟨sTerm, hr, hterm⟩ :=
    I.exists_terminal_bestPathState arcCost (I.bestPathInv_initial arcCost hlim)
  have hinv := I.bestPathReachable_preserves_inv arcCost hlim hr
  obtain ⟨ℓ_opt, hℓ_opt, hfeas_opt, hmin⟩ :=
    I.exists_optimal_bestPath_label arcCost hc hw hne hinv hterm ⟨p₀, hp₀⟩
  refine ⟨sTerm, hr, hterm, fun ℓ hℓ ↦ I.bestPath_sound arcCost (Or.inl hne) hr hℓ,
    ℓ_opt, hℓ_opt, hfeas_opt, fun p hp ↦ ?_⟩
  rw [I.labelCost_toSimplePath arcCost ℓ_opt (mem_filter.mp hℓ_opt).2]
  exact hmin p hp

end RepairedAlgorithm2

end NDSRInstance

section NonDegenerateWitness

/-- 4-vertex cyclic witness digraph (`0 → 3` shortcut, `0 → 1`, `0 → 2`, `1 ↔ 2` cycle, `1 → 3`,
`2 → 3`). -/
def witnessBestGraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Concrete cyclic 4-vertex NDSR instance witnessing dominance-pruned shortest-path labeling on an
infeasible shortcut, strict Pareto pruning, and sink ties. -/
def witnessBestInstance : NDSRInstance (Fin 4) Unit Unit where
  graph := witnessBestGraph
  source _ := 0
  sink _ := 3
  activationCost := 0
  flowCost _ u v _ :=
    if u = 0 ∧ v = 3 then 0
    else if u = 0 ∧ v = 2 then 2
    else if u = 1 ∧ v = 3 then 2
    else 1
  weight _ _ u v _ :=
    if u = 0 ∧ v = 3 then 4
    else if u = 1 ∧ v = 2 then 2
    else if u = 1 ∧ v = 3 then 2
    else if u = 2 ∧ v = 3 then 2
    else 1
  limit _ _ := 3

/-- Decidability of adjacency in `witnessBestInstance.graph`. -/
instance instDecidableWitnessBestAdj : DecidableRel witnessBestInstance.graph.Adj :=
  fun u v ↦ by dsimp [witnessBestInstance, witnessBestGraph]; infer_instance

private lemma witnessBest_flowCost_nonneg : 0 ≤ witnessBestInstance.flowCost () := by
  intro u v _
  dsimp [witnessBestInstance]
  split_ifs <;> norm_num

private lemma witnessBest_weight_nonneg : ∀ m : Unit, 0 ≤ witnessBestInstance.weight () m := by
  intro _ u v _
  dsimp [witnessBestInstance]
  split_ifs <;> norm_num

private lemma witnessBest_walkCost_ge_of_vertex {v : Fin 4}
    (q : TauCeti.ArrowWalk witnessBestInstance.graph.AdjHom (witnessBestInstance.source ()) v) :
    (if v = 1 then (1 : ℝ) else if v = 2 then 2 else 0) ≤
      TauCeti.walkCost (witnessBestInstance.flowCost ()) q := by
  induction q with
  | nil =>
    change (if (0 : Fin 4) = 1 then (1 : ℝ) else if (0 : Fin 4) = 2 then 2 else 0) ≤
      TauCeti.walkCost (witnessBestInstance.flowCost ())
        (TauCeti.ArrowWalk.nil (witnessBestInstance.source ()))
    rw [TauCeti.walkCost_nil]
    norm_num
  | @cons u v q₀ e ih =>
    rw [TauCeti.walkCost_cons]
    have hadj := e.down
    dsimp [witnessBestInstance, witnessBestGraph] at hadj
    fin_cases u <;> fin_cases v <;> dsimp only at hadj ⊢ <;> simp at hadj <;>
      dsimp [witnessBestInstance] at ih ⊢ <;> norm_num at ih ⊢ <;> linarith

private lemma witnessBest_feasiblePath_cost_ge_three (p : witnessBestInstance.FeasiblePath ()) :
    3 ≤ TauCeti.walkCost (witnessBestInstance.flowCost ()) p.1.1 := by
  cases hp : p.1.1 with
  | @cons u _ q e =>
    have hadj := e.down
    dsimp [witnessBestInstance, witnessBestGraph] at hadj
    have hq := witnessBest_walkCost_ge_of_vertex q
    rw [TauCeti.walkCost_cons]
    fin_cases u <;> dsimp only at hadj hq ⊢
    · exfalso
      have hlim := p.2 ()
      rw [hp, TauCeti.walkCost_cons] at hlim
      have hwn : 0 ≤ TauCeti.walkCost (witnessBestInstance.weight () ()) q :=
        witnessBestInstance.walkCost_nonneg_of_nonneg (witnessBest_weight_nonneg ()) q
      dsimp [witnessBestInstance] at hlim hwn
      linarith
    · have hfc13 : witnessBestInstance.flowCost () e = 2 := by dsimp [witnessBestInstance]
      rw [hfc13]
      norm_num at hq
      linarith
    · have hfc23 : witnessBestInstance.flowCost () e = 1 := by dsimp [witnessBestInstance]
      rw [hfc23]
      norm_num at hq
      linarith
    · simp at hadj

/-- **Non-degenerate `Fin 4` cyclic witness for dominance-pruned shortest-path labeling.**
On a 4-vertex cyclic network (`1 ↔ 2`) with a cheap but resource-infeasible shortcut (`0 → 3`),
strict Pareto dominance at vertex `2`, and an equal-cost equal-weight tie at `t = 3`, the
dominance-pruned labeling algorithm converges to a terminal state containing a feasible optimal
`0`–`3` path of minimum cost `3`. -/
theorem bestPath_witness_fin4 :
    ∃ (sTerm : witnessBestInstance.BestPathState ()),
      witnessBestInstance.BestPathReachable (witnessBestInstance.flowCost ())
        (witnessBestInstance.initialBestPathState ()) sTerm ∧
      sTerm.activeNodes = ∅ ∧
      ∃ (ℓ : witnessBestInstance.PathLabel ())
        (hℓ : ℓ ∈ sTerm.unmarked.filter (fun ℓ ↦ ℓ.vertex = witnessBestInstance.sink ())),
        witnessBestInstance.IsPathFeasible ()
          (witnessBestInstance.toSimplePath ℓ (mem_filter.mp hℓ).2) ∧
        TauCeti.walkCost (witnessBestInstance.flowCost ())
            (witnessBestInstance.toSimplePath ℓ (mem_filter.mp hℓ).2).1 = 3 ∧
        ∀ p ∈ witnessBestInstance.feasiblePaths (),
          3 ≤ TauCeti.walkCost (witnessBestInstance.flowCost ()) p.1.1 := by
  classical
  let e01 : witnessBestInstance.graph.AdjHom 0 1 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let e13 : witnessBestInstance.graph.AdjHom 1 3 :=
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
  let w013 : TauCeti.ArrowWalk witnessBestInstance.graph.AdjHom 0 3 :=
    ((TauCeti.ArrowWalk.nil 0).cons e01).cons e13
  have hw013_path : w013.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
    decide
  let p013 : TauCeti.SimplePath witnessBestInstance.graph.AdjHom 0 3 := ⟨w013, hw013_path⟩
  have hp013_feas : witnessBestInstance.IsPathFeasible () p013 := fun _ ↦ by
    change TauCeti.walkCost (witnessBestInstance.weight () ())
      (((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons e01).cons e13) ≤ 3
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
    dsimp [witnessBestInstance]
    norm_num
  let fp013 : witnessBestInstance.FeasiblePath () := ⟨p013, hp013_feas⟩
  have hfp013_mem : fp013 ∈ witnessBestInstance.feasiblePaths () :=
    witnessBestInstance.mem_feasiblePaths () fp013
  have hp013_cost : TauCeti.walkCost (witnessBestInstance.flowCost ()) fp013.1.1 = 3 := by
    change TauCeti.walkCost (witnessBestInstance.flowCost ())
      (((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons e01).cons e13) = 3
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
    dsimp [witnessBestInstance]
    norm_num
  obtain ⟨sTerm, hr, hterm, _, ℓ, hℓ, hfeas, hmin⟩ :=
    witnessBestInstance.bestPath_sound_and_optimal (witnessBestInstance.flowCost ())
      witnessBest_flowCost_nonneg witnessBest_weight_nonneg (by decide) ⟨fp013, hfp013_mem⟩
  have hle : TauCeti.walkCost (witnessBestInstance.flowCost ())
      (witnessBestInstance.toSimplePath ℓ (mem_filter.mp hℓ).2).1 ≤ 3 :=
    hp013_cost ▸ hmin fp013 hfp013_mem
  have hge : 3 ≤ TauCeti.walkCost (witnessBestInstance.flowCost ())
      (witnessBestInstance.toSimplePath ℓ (mem_filter.mp hℓ).2).1 :=
    witnessBest_feasiblePath_cost_ge_three ⟨_, hfeas⟩
  refine ⟨sTerm, hr, hterm, ℓ, hℓ, hfeas, le_antisymm hle hge, fun p _ ↦ ?_⟩
  exact witnessBest_feasiblePath_cost_ge_three p

end NonDegenerateWitness

end Papers.arxiv_2107_01101
