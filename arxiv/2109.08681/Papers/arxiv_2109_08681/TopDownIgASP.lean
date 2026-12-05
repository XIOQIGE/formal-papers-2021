module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Li, "Graph Based Answer Set
   Programming Solver Systems", arXiv:2109.08681, https://arxiv.org/abs/2109.08681, DOI:
   https://doi.org/10.4204/EPTCS.345.44. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2109_08681.ProgramDependencyGraph

/-!
# Top-Down Incremental Graph-Based Solver (igASP): Effective Edges, Cycles, and Model Merging

This module formalizes the core top-down incremental graph-based solver theory (`igASP`) —
effective edges, proof-branch cycle parity detection, partial-model merging, and forward
propagation — under standard Lean axioms, corresponding to Fang Li, *Graph Based Answer Set
Programming Solver Systems* (`arXiv:2109.08681v1`):

1. **Effective edges, conjunctive vs. disjunctive node dependencies, and benchmark proof tree**:
   `IsEffectiveEdge`, `effectiveSubgraph`, classical closure characterization
   `isClassicalModel_toUnaryProgram_iff_effectiveEdge`, conjunctive/disjunctive support
   characterization `isSupportedModel_toUnaryProgram_iff_conj_disj`, and the five-atom benchmark
   `program5` (`program5_open_satisfies_iff`, `isAnswerSet_program5_iff`).
2. **Proof-branch cycle detection and `False`-node parity criterion**:
   positive-cycle non-well-foundedness `isSupportedModel_posCycleTwo_univ_and_not_isAnswerSet`,
   backward-chaining presumed-value traces `PresumedTrace`, endpoint sign-parity formula
   `PresumedTrace.end_bool_eq`, and exact closed-cycle parity classification
   `PresumedTrace.cycle_parity_classification` (`PresumedTrace.end_eq_false_iff_odd`,
   `PresumedTrace.end_eq_true_iff_even`,
   `PresumedTrace.exists_presumedAt_false_iff_negStepCount_pos`,
   `PresumedTrace.forall_presumedAt_true_iff_negStepCount_eq_zero`), together with concrete
   positive and negative even 2-cycle trace witnesses (`posCycleTwoTrace`, `negCycleTwoTrace`,
   `cycle_trace_benchmarks`).
3. **Partial models, conjunctive and disjunctive merging, and forward propagation**:
   `PartialModel`, `PartialModel.Compatible`, `PartialModel.merge`, `PartialModel.Subsumes`,
   `PartialModel.Extends`; exact conjunctive merging `conjMerge` (`exists_extends_conjMerge_iff`,
   `conjMerge_paper_example`); intersection law `setOf_extends_merge_eq_inter`, degeneracy criterion
   `extends_merge_eq_union_iff_eq`, concrete acyclic counterexample `disjMerge_paper_counterexample`
   on `disjMergeProgram`, exact set-union disjunctive merging `disjMerge`
   (`exists_extends_disjMerge_iff`), and subsumption pruning (`setOf_extends_subset_of_subsumes`,
   `exists_extends_insert_of_subsumes`); and one-step / iterated forward propagation
   `forwardPropagateStep` (`extends_forwardPropagateStep`, `extends_iterate_forwardPropagateStep`,
   `forwardPropagateStep_paper_example`).

## Main declarations

- `Papers.arxiv_2109_08681.IsEffectiveEdge`, `Papers.arxiv_2109_08681.effectiveSubgraph`,
  `Papers.arxiv_2109_08681.isClassicalModel_toUnaryProgram_iff_effectiveEdge`,
  `Papers.arxiv_2109_08681.isSupportedModel_toUnaryProgram_iff_conj_disj`
- `Papers.arxiv_2109_08681.Prog5Atom`, `Papers.arxiv_2109_08681.program5`,
  `Papers.arxiv_2109_08681.program5_open_satisfies_iff`,
  `Papers.arxiv_2109_08681.isAnswerSet_program5_iff`
- `Papers.arxiv_2109_08681.isSupportedModel_posCycleTwo_univ_and_not_isAnswerSet`,
  `Papers.arxiv_2109_08681.PresumedTrace`, `Papers.arxiv_2109_08681.PresumedTrace.end_bool_eq`,
  `Papers.arxiv_2109_08681.PresumedTrace.exists_presumedAt_false_iff_negStepCount_pos`,
  `Papers.arxiv_2109_08681.PresumedTrace.cycle_parity_classification`,
  `Papers.arxiv_2109_08681.cycle_trace_benchmarks`
- `Papers.arxiv_2109_08681.PartialModel`, `Papers.arxiv_2109_08681.conjMerge`,
  `Papers.arxiv_2109_08681.exists_extends_conjMerge_iff`,
  `Papers.arxiv_2109_08681.extends_merge_eq_union_iff_eq`,
  `Papers.arxiv_2109_08681.disjMergeProgram`,
  `Papers.arxiv_2109_08681.disjMerge_paper_counterexample`,
  `Papers.arxiv_2109_08681.disjMerge`, `Papers.arxiv_2109_08681.exists_extends_disjMerge_iff`,
  `Papers.arxiv_2109_08681.forwardPropagateStep`,
  `Papers.arxiv_2109_08681.extends_forwardPropagateStep`,
  `Papers.arxiv_2109_08681.extends_iterate_forwardPropagateStep`

## Source correspondence

- `example.tex` (`arXiv:2109.08681v1`):
  - ``, `` (lines 279–299): `IsEffectiveEdge`,
    `effectiveSubgraph`, `isClassicalModel_toUnaryProgram_iff_effectiveEdge`,
    `isSupportedModel_toUnaryProgram_iff_conj_disj`, `Prog5Atom`, `program5`,
    `program5_open_satisfies_iff`, `isAnswerSet_program5_iff`.
  - `` (lines 300–308):
    `isSupportedModel_posCycleTwo_univ_and_not_isAnswerSet`, `PresumedTrace`,
    `PresumedTrace.end_bool_eq`, `PresumedTrace.end_eq_false_iff_odd`,
    `PresumedTrace.end_eq_true_iff_even`,
    `PresumedTrace.exists_presumedAt_false_iff_negStepCount_pos`,
    `PresumedTrace.forall_presumedAt_true_iff_negStepCount_eq_zero`,
    `PresumedTrace.cycle_parity_classification`, `posCycleTwoTrace`, `negCycleTwoTrace`,
    `cycle_trace_benchmarks`.
  - `` (lines 309–326): `PartialModel`, `conjMerge`,
    `exists_extends_conjMerge_iff`, `conjMerge_paper_example`, `setOf_extends_merge_eq_inter`,
    `extends_merge_eq_union_iff_eq`, `disjMergeProgram`, `disjMerge_paper_counterexample`,
    `disjMerge`, `exists_extends_disjMerge_iff`, `setOf_extends_subset_of_subsumes`,
    `exists_extends_insert_of_subsumes`, `forwardPropagateStep`, `extends_forwardPropagateStep`,
    `extends_iterate_forwardPropagateStep`, `forwardPropagateStep_paper_example`.

## Formalization Notes

- In `example.tex` (`arXiv:2109.08681v1`,
  ``, lines 320–321), the disjunctive model-merging procedure replaces
  two compatible partial models `μ₁` and `μ₂` (`p1` and `q1`) by their merged union
  `μ₁.merge μ₂`. Because total interpretations extending `μ₁.merge μ₂` form the *intersection*
  `{ M | μ₁.Extends M } ∩ { M | μ₂.Extends M }` (`setOf_extends_merge_eq_inter`), replacing `μ₁`
  and `μ₂` by `μ₁.merge μ₂` preserves the union `{ M | μ₁.Extends M } ∪ { M | μ₂.Extends M }` if
  and only if `μ₁ = μ₂` (`extends_merge_eq_union_iff_eq`). On the acyclic program
  `disjMergeProgram` realizing the example's sub-models (`p1Partial`, `p2Partial`, `q1Partial`),
  the unique answer set `{.a, .d, .p, .n}` projects to `{.a, .d}`, which extends `p1Partial` yet
  extends neither `p1Partial.merge q1Partial` nor `p2Partial` (`disjMerge_paper_counterexample`).
  Retaining both branches via set union `disjMerge` (with optional subsumption pruning when
  `μ₁.Subsumes μ₂`) is exact (`exists_extends_disjMerge_iff`, `setOf_extends_subset_of_subsumes`).
-/

@[expose] public section
namespace Papers.arxiv_2109_08681

/-! ### Section 1: Effective Edges, Conjunctive/Disjunctive Dependencies, and Program 5 -/
section EffectiveEdges

/-- A directed edge from `u` to `v` in a signed digraph `G` is effective under `M` when either
`G.pos.Adj u v` with `u ∈ M` (positive edge from a `True` node) or `G.neg.Adj u v` with `u ∉ M`
(negative edge from a `False` node). -/
def IsEffectiveEdge {V : Type*} (G : SignedDigraph V) (M : Set V) (u v : V) : Prop :=
  (G.pos.Adj u v ∧ u ∈ M) ∨ (G.neg.Adj u v ∧ u ∉ M)

/-- Definitional unfolding of `IsEffectiveEdge`. -/
lemma isEffectiveEdge_def {V : Type*} (G : SignedDigraph V) (M : Set V) (u v : V) :
    IsEffectiveEdge G M u v = ((G.pos.Adj u v ∧ u ∈ M) ∨ (G.neg.Adj u v ∧ u ∉ M)) := rfl

/-- Unfolding equivalence for `IsEffectiveEdge`. -/
@[simp, grind =] theorem isEffectiveEdge_iff {V : Type*} (G : SignedDigraph V) (M : Set V)
    (u v : V) :
    IsEffectiveEdge G M u v ↔ (G.pos.Adj u v ∧ u ∈ M) ∨ (G.neg.Adj u v ∧ u ∉ M) := .rfl

/-- Spanning subdigraph of `G.unionDigraph` consisting of the edges effective under `M`. -/
def effectiveSubgraph {V : Type*} (G : SignedDigraph V) (M : Set V) : Digraph V where
  Adj := IsEffectiveEdge G M

/-- Definitional unfolding of `effectiveSubgraph`. -/
lemma effectiveSubgraph_def {V : Type*} (G : SignedDigraph V) (M : Set V) :
    effectiveSubgraph G M = { Adj := IsEffectiveEdge G M } := rfl

/-- Adjacency in `effectiveSubgraph G M` is `IsEffectiveEdge G M`. -/
@[simp, grind =] theorem effectiveSubgraph_adj {V : Type*} (G : SignedDigraph V) (M : Set V)
    (u v : V) : (effectiveSubgraph G M).Adj u v ↔ IsEffectiveEdge G M u v := .rfl

/-- Every effective edge of `G` under `M` belongs to `G.unionDigraph`. -/
theorem effectiveSubgraph_le_unionDigraph {V : Type*} (G : SignedDigraph V) (M : Set V) :
    effectiveSubgraph G M ≤ G.unionDigraph := by
  rintro u v (⟨hpos, -⟩ | ⟨hneg, -⟩)
  · exact (SignedDigraph.unionDigraph_adj G u v).mpr (.inl hpos)
  · exact (SignedDigraph.unionDigraph_adj G u v).mpr (.inr hneg)

/-- Immediate consequence on `G.toUnaryProgram facts` holds at `v` iff `v ∈ facts` or `v` receives
an incoming effective edge under `M`. -/
theorem mem_immediateConsequence_toUnaryProgram_iff_effectiveEdge {V : Type*}
    (G : SignedDigraph V) (facts M : Set V) (v : V) :
    v ∈ immediateConsequence (G.toUnaryProgram facts) M ↔
      v ∈ facts ∨ ∃ u, IsEffectiveEdge G M u v := by
  rw [SignedDigraph.mem_immediateConsequence_toUnaryProgram_iff]
  refine ⟨?_, ?_⟩
  · rintro (hv | ⟨u, huM, hpos⟩ | ⟨u, huM, hneg⟩)
    · exact .inl hv
    · exact .inr ⟨u, .inl ⟨hpos, huM⟩⟩
    · exact .inr ⟨u, .inr ⟨hneg, huM⟩⟩
  · rintro (hv | ⟨u, ⟨hpos, huM⟩ | ⟨hneg, huM⟩⟩)
    · exact .inl hv
    · exact .inr (.inl ⟨u, huM, hpos⟩)
    · exact .inr (.inr ⟨u, huM, hneg⟩)

/-- Classical model characterization via effective edges: `M` is a classical model of
`G.toUnaryProgram facts` iff `facts ⊆ M` and every effective edge under `M` points to a `True`
node in `M`. -/
theorem isClassicalModel_toUnaryProgram_iff_effectiveEdge {V : Type*} (G : SignedDigraph V)
    (facts M : Set V) :
    IsClassicalModel (G.toUnaryProgram facts) M ↔
      facts ⊆ M ∧ ∀ u v, IsEffectiveEdge G M u v → v ∈ M := by
  rw [← immediateConsequence_subset_iff_isClassicalModel]
  constructor
  · intro h
    refine ⟨fun v hv ↦ h ((mem_immediateConsequence_toUnaryProgram_iff_effectiveEdge G facts M
      v).mpr (.inl hv)), fun u v heff ↦ h
      ((mem_immediateConsequence_toUnaryProgram_iff_effectiveEdge G facts M v).mpr
        (.inr ⟨u, heff⟩))⟩
  · rintro ⟨hf, heff⟩ v hv
    rcases (mem_immediateConsequence_toUnaryProgram_iff_effectiveEdge G facts M v).mp hv with
      hvf | ⟨u, huv⟩
    · exact hf hvf
    · exact heff u v huv

/-- Supported model characterization via conjunctive and disjunctive node dependencies: `M` is a
supported model of `G.toUnaryProgram facts` iff every `False` node `v ∉ M` lies outside `facts` and
has no incoming effective edge (conjunctive condition), and every `True` node `v ∈ M` either belongs
to `facts` or has at least one incoming effective edge (disjunctive condition). -/
theorem isSupportedModel_toUnaryProgram_iff_conj_disj {V : Type*} (G : SignedDigraph V)
    (facts M : Set V) :
    IsSupportedModel (G.toUnaryProgram facts) M ↔
      (∀ v, v ∉ M → v ∉ facts ∧ ∀ u, ¬ IsEffectiveEdge G M u v) ∧
        (∀ v, v ∈ M → v ∈ facts ∨ ∃ u, IsEffectiveEdge G M u v) := by
  rw [isSupportedModel_def, Set.ext_iff]
  constructor
  · intro h
    refine ⟨fun v hvM ↦ ?_, fun v hvM ↦
      (mem_immediateConsequence_toUnaryProgram_iff_effectiveEdge G facts M v).mp ((h v).mpr hvM)⟩
    have hnot : v ∉ immediateConsequence (G.toUnaryProgram facts) M := mt (h v).mp hvM
    rw [mem_immediateConsequence_toUnaryProgram_iff_effectiveEdge] at hnot
    exact ⟨fun hvf ↦ hnot (.inl hvf), fun u heff ↦ hnot (.inr ⟨u, heff⟩)⟩
  · rintro ⟨hfalse, htrue⟩ v
    rw [mem_immediateConsequence_toUnaryProgram_iff_effectiveEdge]
    refine ⟨fun hv ↦ by_contra fun hvM ↦ ?_, htrue v⟩
    rcases hv with hvf | ⟨u, heff⟩
    · exact (hfalse v hvM).1 hvf
    · exact (hfalse v hvM).2 u heff

/-- Five-atom propositional alphabet `{m, n, p, q, r}` for the incremental satisfiability example.
-/
inductive Prog5Atom : Type | m | n | p | q | r deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `Prog5Atom`. -/
instance instFintypeProg5Atom : Fintype Prog5Atom where
  elems := {.m, .n, .p, .q, .r}
  complete := by rintro (_ | _ | _ | _ | _) <;> simp

/-- Five-atom ASP program `m :- p. m :- not q. m :- r. :- not m. :- n.`. -/
def program5 : ASPProgram Prog5Atom where
  rules := {NormalRule.posUnary .p .m, NormalRule.negUnary .q .m, NormalRule.posUnary .r .m}
  constraints := {⟨∅, {.m}⟩, ⟨{.n}, ∅⟩}

/-- Definitional unfolding of `program5`. -/
lemma program5_def :
    program5 =
      { rules := {NormalRule.posUnary .p .m, NormalRule.negUnary .q .m, NormalRule.posUnary .r .m}
        constraints := {⟨∅, {.m}⟩, ⟨{.n}, ∅⟩} } := rfl

/-- In `program5`, `m` belongs to `immediateConsequence program5.rules M` iff `p ∈ M`, `q ∉ M`, or
`r ∈ M`. -/
theorem mem_immediateConsequence_program5_m_iff (M : Set Prog5Atom) :
    Prog5Atom.m ∈ immediateConsequence program5.rules M ↔
      Prog5Atom.p ∈ M ∨ Prog5Atom.q ∉ M ∨ Prog5Atom.r ∈ M := by
  rw [mem_immediateConsequence_iff]
  constructor
  · rintro ⟨r, hr, -, hbody⟩
    rcases hr with rfl | rfl | hr3
    · exact .inl ((NormalRule.satisfiesBody_posUnary Prog5Atom.p Prog5Atom.m M).mp hbody)
    · exact .inr (.inl ((NormalRule.satisfiesBody_negUnary Prog5Atom.q Prog5Atom.m M).mp hbody))
    · rcases Set.mem_singleton_iff.mp hr3 with rfl
      exact .inr (.inr ((NormalRule.satisfiesBody_posUnary Prog5Atom.r Prog5Atom.m M).mp hbody))
  · rintro (hp | hq | hr)
    · exact ⟨NormalRule.posUnary Prog5Atom.p Prog5Atom.m, .inl rfl, rfl,
        (NormalRule.satisfiesBody_posUnary Prog5Atom.p Prog5Atom.m M).mpr hp⟩
    · exact ⟨NormalRule.negUnary Prog5Atom.q Prog5Atom.m, .inr (.inl rfl), rfl,
        (NormalRule.satisfiesBody_negUnary Prog5Atom.q Prog5Atom.m M).mpr hq⟩
    · exact ⟨NormalRule.posUnary Prog5Atom.r Prog5Atom.m, .inr (.inr (Set.mem_singleton _)), rfl,
        (NormalRule.satisfiesBody_posUnary Prog5Atom.r Prog5Atom.m M).mpr hr⟩

/-- An interpretation `M` satisfies the integrity constraints `:- not m.` and `:- n.` of `program5`
iff `.m ∈ M ∧ .n ∉ M`. -/
theorem program5_constraints_hold_iff (M : Set Prog5Atom) :
    (∀ c ∈ program5.constraints, c.HoldsIn M) ↔ Prog5Atom.m ∈ M ∧ Prog5Atom.n ∉ M := by
  constructor
  · intro hc
    have hm : Prog5Atom.m ∈ M := by
      by_contra hnm
      exact hc ⟨∅, {Prog5Atom.m}⟩ (.inl rfl)
        ⟨Set.empty_subset M, Set.disjoint_singleton_left.mpr hnm⟩
    have hn : Prog5Atom.n ∉ M := fun hnM ↦
      hc ⟨{Prog5Atom.n}, ∅⟩ (.inr (Set.mem_singleton _))
        ⟨Set.singleton_subset_iff.mpr hnM, Set.disjoint_left.mpr fun _ h ↦ h.elim⟩
    exact ⟨hm, hn⟩
  · rintro ⟨hm, hn⟩ c (rfl | hc2)
    · rw [ConstraintRule.holdsIn_iff]; rintro ⟨-, hdisj⟩
      exact Set.disjoint_singleton_left.mp hdisj hm
    · rcases Set.mem_singleton_iff.mp hc2 with rfl
      rw [ConstraintRule.holdsIn_iff]; rintro ⟨hsub, -⟩
      exact hn (Set.singleton_subset_iff.mp hsub)

/-- Open proof-tree satisfiability for `program5`: an interpretation `M` satisfies the local
support equivalence for `.m` and the constraints of `program5` iff `.m ∈ M`, `.n ∉ M`, and at least
one of `.p ∈ M`, `.q ∉ M`, or `.r ∈ M` holds. -/
theorem program5_open_satisfies_iff (M : Set Prog5Atom) :
    ((Prog5Atom.m ∈ immediateConsequence program5.rules M ↔ Prog5Atom.m ∈ M) ∧
      ∀ c ∈ program5.constraints, c.HoldsIn M) ↔
      Prog5Atom.m ∈ M ∧ Prog5Atom.n ∉ M ∧
        (Prog5Atom.p ∈ M ∨ Prog5Atom.q ∉ M ∨ Prog5Atom.r ∈ M) := by
  rw [mem_immediateConsequence_program5_m_iff, program5_constraints_hold_iff]
  exact ⟨fun ⟨hiff, hm, hn⟩ ↦ ⟨hm, hn, hiff.mpr hm⟩,
    fun ⟨hm, hn, hdisj⟩ ↦ ⟨⟨fun _ ↦ hm, fun _ ↦ hdisj⟩, hm, hn⟩⟩

/-- Closed answer-set evaluation of `program5`: since `.p`, `.q`, `.r`, and `.n` have no defining
rules in `program5`, `{.m}` is the unique answer set of `program5`. -/
theorem isAnswerSet_program5_iff (M : Set Prog5Atom) :
    program5.IsAnswerSet M ↔ M = {Prog5Atom.m} := by
  rw [ASPProgram.isAnswerSet_iff, program5_constraints_hold_iff]
  constructor
  · rintro ⟨hAns, hm, -⟩
    have hsub : M ⊆ {Prog5Atom.m} := by
      rw [← hAns.isSupportedModel]
      rintro a ⟨r, (rfl | rfl | hr3), rfl, -⟩
      · exact Set.mem_singleton Prog5Atom.m
      · exact Set.mem_singleton Prog5Atom.m
      · rcases Set.mem_singleton_iff.mp hr3 with rfl; exact Set.mem_singleton Prog5Atom.m
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hm)
  · rintro rfl
    refine ⟨(isAnswerSet_iff_least _ _).mpr ⟨?_, fun X hX ↦ Set.singleton_subset_iff.mpr (hX ?_)⟩,
      Set.mem_singleton Prog5Atom.m, by simp⟩
    · rintro r (rfl | rfl | hr3) _
      · exact Set.mem_singleton Prog5Atom.m
      · exact Set.mem_singleton Prog5Atom.m
      · rcases Set.mem_singleton_iff.mp hr3 with rfl; exact Set.mem_singleton Prog5Atom.m
    · exact ⟨NormalRule.negUnary Prog5Atom.q Prog5Atom.m, .inr (.inl rfl), rfl, Set.empty_subset X,
        Set.disjoint_singleton_left.mpr (by simp)⟩

end EffectiveEdges

/-! ### Section 2: Proof-Branch Cycle Detection and False-Node Parity Criterion -/
section CycleDetection

/-- The universal set on `TwoAtom` equals `{.p, .q}`. -/
theorem twoAtom_univ_eq_pair : (Set.univ : Set TwoAtom) = {TwoAtom.p, TwoAtom.q} := by
  ext a; cases a <;> simp

/-- On the positive two-cycle `p :- q. q :- p.` (`Set.range posCycleTwoIndexed`), `Set.univ`
(`{.p, .q}`) is both a classical model and a supported model, yet is not an answer set. -/
theorem isSupportedModel_posCycleTwo_univ_and_not_isAnswerSet :
    IsClassicalModel (Set.range posCycleTwoIndexed) Set.univ ∧
      IsSupportedModel (Set.range posCycleTwoIndexed) Set.univ ∧
      ¬ IsAnswerSet (Set.range posCycleTwoIndexed) Set.univ := by
  have h0 : posCycleTwoIndexed 0 = NormalRule.posUnary TwoAtom.q TwoAtom.p := rfl
  have h1 : posCycleTwoIndexed 1 = NormalRule.posUnary TwoAtom.p TwoAtom.q := rfl
  have hsupp : IsSupportedModel (Set.range posCycleTwoIndexed) Set.univ := by
    rw [isSupportedModel_iff]
    intro a
    simp only [Set.mem_univ, iff_true]
    cases a
    · refine ⟨posCycleTwoIndexed 0, ⟨0, rfl⟩, ?_, ?_⟩
      · rw [h0]; rfl
      · rw [h0, NormalRule.satisfiesBody_posUnary]; exact Set.mem_univ TwoAtom.q
    · refine ⟨posCycleTwoIndexed 1, ⟨1, rfl⟩, ?_, ?_⟩
      · rw [h1]; rfl
      · rw [h1, NormalRule.satisfiesBody_posUnary]; exact Set.mem_univ TwoAtom.p
  refine ⟨hsupp.isClassicalModel, hsupp, fun hAns ↦ ?_⟩
  have hempty : (Set.univ : Set TwoAtom) = ∅ := (isAnswerSet_posCycleTwo_iff Set.univ).mp hAns
  have hp : TwoAtom.p ∈ (∅ : Set TwoAtom) := hempty ▸ Set.mem_univ TwoAtom.p
  exact hp

/-- Backward-chaining presumed-value trace in `G` from `(u₀, b₀)` to `(uₖ, bₖ)`: positive incoming
edges preserve the presumed Boolean value, whereas negative incoming edges negate it. -/
inductive PresumedTrace {V : Type*} (G : SignedDigraph V) :
    V → Bool → V → Bool → Type _ where
  /-- Zero-step trace starting and ending at `(u, b)`. -/
  | nil (u : V) (b : Bool) : PresumedTrace G u b u b
  /-- Backward step along a positive incoming edge `G.pos.Adj v u`, preserving `b`. -/
  | consPos {u v w : V} {b c : Bool} (hadj : G.pos.Adj v u)
      (rest : PresumedTrace G v b w c) : PresumedTrace G u b w c
  /-- Backward step along a negative incoming edge `G.neg.Adj v u`, negating `b` to `!b`. -/
  | consNeg {u v w : V} {b c : Bool} (hadj : G.neg.Adj v u)
      (rest : PresumedTrace G v (!b) w c) : PresumedTrace G u b w c

/-- Number of edge steps along a `PresumedTrace`. -/
def PresumedTrace.length {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} : PresumedTrace G u₀ b₀ uₖ bₖ → ℕ
  | .nil _ _ => 0
  | .consPos _ rest => rest.length + 1
  | .consNeg _ rest => rest.length + 1

/-- Length of `PresumedTrace.nil`. -/
@[simp, grind =] lemma PresumedTrace.length_nil {V : Type*} {G : SignedDigraph V}
    (u : V) (b : Bool) : (PresumedTrace.nil (G := G) u b).length = 0 := rfl

/-- Length of `PresumedTrace.consPos`. -/
@[simp, grind =] lemma PresumedTrace.length_consPos {V : Type*} {G : SignedDigraph V}
    {u v w : V} {b c : Bool} (h : G.pos.Adj v u) (rest : PresumedTrace G v b w c) :
    (PresumedTrace.consPos h rest).length = rest.length + 1 := rfl

/-- Length of `PresumedTrace.consNeg`. -/
@[simp, grind =] lemma PresumedTrace.length_consNeg {V : Type*} {G : SignedDigraph V}
    {u v w : V} {b c : Bool} (h : G.neg.Adj v u) (rest : PresumedTrace G v (!b) w c) :
    (PresumedTrace.consNeg h rest).length = rest.length + 1 := rfl

/-- Number of negative edges traversed along a `PresumedTrace`. -/
def PresumedTrace.negStepCount {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} : PresumedTrace G u₀ b₀ uₖ bₖ → ℕ
  | .nil _ _ => 0
  | .consPos _ rest => rest.negStepCount
  | .consNeg _ rest => rest.negStepCount + 1

/-- Negative step count of `PresumedTrace.nil`. -/
@[simp, grind =] lemma PresumedTrace.negStepCount_nil {V : Type*} {G : SignedDigraph V}
    (u : V) (b : Bool) : (PresumedTrace.nil (G := G) u b).negStepCount = 0 := rfl

/-- Negative step count of `PresumedTrace.consPos`. -/
@[simp, grind =] lemma PresumedTrace.negStepCount_consPos {V : Type*} {G : SignedDigraph V}
    {u v w : V} {b c : Bool} (h : G.pos.Adj v u) (rest : PresumedTrace G v b w c) :
    (PresumedTrace.consPos h rest).negStepCount = rest.negStepCount := rfl

/-- Negative step count of `PresumedTrace.consNeg`. -/
@[simp, grind =] lemma PresumedTrace.negStepCount_consNeg {V : Type*} {G : SignedDigraph V}
    {u v w : V} {b c : Bool} (h : G.neg.Adj v u) (rest : PresumedTrace G v (!b) w c) :
    (PresumedTrace.consNeg h rest).negStepCount = rest.negStepCount + 1 := rfl

/-- Vertex visited at step index `i` along `t` (clamped at `uₖ` beyond `t.length`). -/
def PresumedTrace.vertexAt {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} : PresumedTrace G u₀ b₀ uₖ bₖ → ℕ → V
  | .nil u _, _ => u
  | .consPos (u := u) _ _, 0 => u
  | .consPos _ rest, i + 1 => rest.vertexAt i
  | .consNeg (u := u) _ _, 0 => u
  | .consNeg _ rest, i + 1 => rest.vertexAt i

/-- Presumed Boolean value at step index `i` along `t` (clamped at `bₖ` beyond `t.length`). -/
def PresumedTrace.presumedAt {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} : PresumedTrace G u₀ b₀ uₖ bₖ → ℕ → Bool
  | .nil _ b, _ => b
  | .consPos (b := b) _ _, 0 => b
  | .consPos _ rest, i + 1 => rest.presumedAt i
  | .consNeg (b := b) _ _, 0 => b
  | .consNeg _ rest, i + 1 => rest.presumedAt i

/-- Initial vertex of a `PresumedTrace`. -/
@[simp] theorem PresumedTrace.vertexAt_zero {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ b₀ uₖ bₖ) :
    t.vertexAt 0 = u₀ := by cases t <;> rfl

/-- Initial presumed Boolean value of a `PresumedTrace`. -/
@[simp] theorem PresumedTrace.presumedAt_zero {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ b₀ uₖ bₖ) :
    t.presumedAt 0 = b₀ := by cases t <;> rfl

/-- Terminal vertex of a `PresumedTrace` at `t.length`. -/
@[simp] theorem PresumedTrace.vertexAt_length {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ b₀ uₖ bₖ) :
    t.vertexAt t.length = uₖ := by
  induction t with
  | nil => rfl
  | consPos _ _ ih => exact ih
  | consNeg _ _ ih => exact ih

/-- Terminal presumed Boolean value of a `PresumedTrace` at `t.length`. -/
@[simp] theorem PresumedTrace.presumedAt_length {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ b₀ uₖ bₖ) :
    t.presumedAt t.length = bₖ := by
  induction t with
  | nil => rfl
  | consPos _ _ ih => exact ih
  | consNeg _ _ ih => exact ih

/-- Every trace from `(u₀, b₀)` to `(uₖ, bₖ)` witnesses a forward walk `ReflTransGen` from `uₖ` to
`u₀` in `G.unionDigraph`. -/
theorem PresumedTrace.reflTransGen_unionDigraph {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ b₀ uₖ bₖ) :
    Relation.ReflTransGen G.unionDigraph.Adj uₖ u₀ := by
  induction t with
  | nil => exact .refl
  | consPos hadj _ ih => exact ih.tail ((SignedDigraph.unionDigraph_adj G _ _).mpr (.inl hadj))
  | consNeg hadj _ ih => exact ih.tail ((SignedDigraph.unionDigraph_adj G _ _).mpr (.inr hadj))

/-- A positive-length trace with `negStepCount = 0` from `(u₀, b₀)` to `(uₖ, bₖ)` witnesses a
nonempty forward positive walk `TransGen G.pos.Adj uₖ u₀`. -/
theorem PresumedTrace.transGen_pos_of_negStepCount_eq_zero {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ b₀ uₖ bₖ)
    (hlen : 0 < t.length) (hneg : t.negStepCount = 0) :
    Relation.TransGen G.pos.Adj uₖ u₀ := by
  induction t with
  | nil => exact (Nat.lt_irrefl 0 hlen).elim
  | consPos hadj rest ih =>
    cases rest with
    | nil => exact .single hadj
    | consPos _ _ => exact (ih (Nat.succ_pos _) hneg).tail hadj
    | consNeg _ _ => simp at hneg
  | consNeg _ _ _ => simp at hneg

/-- **Trace Sign-Parity Formula**: along any `PresumedTrace` from `(u₀, b₀)` to `(uₖ, bₖ)`,
`bₖ = if Odd t.negStepCount then !b₀ else b₀`. -/
theorem PresumedTrace.end_bool_eq {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {b₀ : Bool} {uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ b₀ uₖ bₖ) :
    bₖ = if Odd t.negStepCount then !b₀ else b₀ := by
  induction t with
  | nil => simp
  | consPos _ _ ih => exact ih
  | consNeg _ rest ih =>
    refine ih.trans ?_
    simp only [PresumedTrace.negStepCount_consNeg, Nat.odd_add_one]
    by_cases hodd : Odd rest.negStepCount <;> simp [hodd]

/-- Starting from a `True`-presumed node (`b₀ = true`), `bₖ = false` holds iff `Odd t.negStepCount`.
-/
theorem PresumedTrace.end_eq_false_iff_odd {V : Type*} {G : SignedDigraph V}
    {u₀ uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ true uₖ bₖ) :
    bₖ = false ↔ Odd t.negStepCount := by
  have h := t.end_bool_eq
  by_cases hodd : Odd t.negStepCount
  · simp only [hodd, ↓reduceIte, Bool.not_true] at h
    exact iff_of_true h hodd
  · simp only [hodd, ↓reduceIte] at h
    exact iff_of_false (by simp [h]) hodd

/-- Starting from a `True`-presumed node (`b₀ = true`), `bₖ = true` holds iff `Even t.negStepCount`.
-/
theorem PresumedTrace.end_eq_true_iff_even {V : Type*} {G : SignedDigraph V}
    {u₀ uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ true uₖ bₖ) :
    bₖ = true ↔ Even t.negStepCount := by
  rw [← Nat.not_odd_iff_even]
  have h := t.end_bool_eq
  by_cases hodd : Odd t.negStepCount
  · simp only [hodd, ↓reduceIte, Bool.not_true] at h
    exact iff_of_false (by simp [h]) (not_not.mpr hodd)
  · simp only [hodd, ↓reduceIte] at h
    exact iff_of_true h hodd

/-- **Intermediate `False`-Node Criterion**: along any trace starting from a `True`-presumed node
`(u₀, true)`, there exists a step `i ≤ t.length` with `t.presumedAt i = false` iff
`0 < t.negStepCount`. -/
theorem PresumedTrace.exists_presumedAt_false_iff_negStepCount_pos {V : Type*}
    {G : SignedDigraph V} {u₀ uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ true uₖ bₖ) :
    (∃ i, i ≤ t.length ∧ t.presumedAt i = false) ↔ 0 < t.negStepCount := by
  constructor
  · rintro ⟨i, hi, hfalse⟩
    by_contra hzero
    have hneg0 : t.negStepCount = 0 := Nat.eq_zero_of_not_pos hzero
    have hall : ∀ {u w : V} {b₀ c : Bool} (s : PresumedTrace G u b₀ w c),
        b₀ = true → s.negStepCount = 0 → ∀ j ≤ s.length, s.presumedAt j = true := by
      intro u w b₀ c s hb₀ hs j hj
      induction s generalizing j with
      | nil => exact hb₀
      | consPos _ rest ih =>
        cases j with
        | zero => exact hb₀
        | succ j' => exact ih hb₀ hs j' (Nat.le_of_succ_le_succ hj)
      | consNeg _ _ _ => simp at hs
    have htrue := hall t rfl hneg0 i hi
    rw [htrue] at hfalse
    nomatch hfalse
  · intro hpos
    have hex : ∀ {u w : V} {b₀ c : Bool} (s : PresumedTrace G u b₀ w c),
        b₀ = true → 0 < s.negStepCount → ∃ i, i ≤ s.length ∧ s.presumedAt i = false := by
      intro u w b₀ c s hb₀ hs
      induction s with
      | nil => exact (Nat.lt_irrefl 0 hs).elim
      | consPos _ rest ih =>
        obtain ⟨j, hj, hfj⟩ := ih hb₀ hs
        exact ⟨j + 1, Nat.succ_le_succ hj, hfj⟩
      | consNeg _ rest _ =>
        refine ⟨1, Nat.succ_le_succ (Nat.zero_le rest.length), ?_⟩
        change rest.presumedAt 0 = false
        rw [rest.presumedAt_zero, hb₀]
        rfl
    exact hex t rfl hpos

/-- All nodes on a `True`-started trace remain `True` iff `t.negStepCount = 0`. -/
theorem PresumedTrace.forall_presumedAt_true_iff_negStepCount_eq_zero {V : Type*}
    {G : SignedDigraph V} {u₀ uₖ : V} {bₖ : Bool} (t : PresumedTrace G u₀ true uₖ bₖ) :
    (∀ i, i ≤ t.length → t.presumedAt i = true) ↔ t.negStepCount = 0 := by
  have hiff := not_congr t.exists_presumedAt_false_iff_negStepCount_pos
  push Not at hiff
  simpa only [Bool.not_eq_false, Nat.le_zero] using hiff

/-- **Closed-Cycle Parity & `False`-Node Detection Theorem**: on any closed trace (`0 < t.length`)
from `(u₀, true)` back to `(u₀, bₖ)`:
1. `bₖ = false ↔ Odd t.negStepCount` (odd negative cycle);
2. when `bₖ = true` (`Even t.negStepCount`), an intermediate `False` node exists iff
   `0 < t.negStepCount` (negative even cycle);
3. all nodes on the branch are `True` iff `t.negStepCount = 0`, in which case `u₀` lies on a
   directed positive cycle `Relation.TransGen G.pos.Adj u₀ u₀`. -/
theorem PresumedTrace.cycle_parity_classification {V : Type*} {G : SignedDigraph V}
    {u₀ : V} {bₖ : Bool} (t : PresumedTrace G u₀ true u₀ bₖ) (hlen : 0 < t.length) :
    (bₖ = false ↔ Odd t.negStepCount) ∧
      (bₖ = true ↔ Even t.negStepCount) ∧
      (bₖ = true → ((∃ i, i ≤ t.length ∧ t.presumedAt i = false) ↔ 0 < t.negStepCount)) ∧
      ((∀ i, i ≤ t.length → t.presumedAt i = true) ↔ t.negStepCount = 0) ∧
      (t.negStepCount = 0 → Relation.TransGen G.pos.Adj u₀ u₀) :=
  ⟨t.end_eq_false_iff_odd, t.end_eq_true_iff_even,
    fun _ ↦ t.exists_presumedAt_false_iff_negStepCount_pos,
    t.forall_presumedAt_true_iff_negStepCount_eq_zero,
    t.transGen_pos_of_negStepCount_eq_zero hlen⟩

/-- Concrete closed positive 2-cycle trace on `depGraph (Set.range posCycleTwoIndexed)` starting and
ending at `(.p, true)` with `negStepCount = 0` and all nodes `true`. -/
def posCycleTwoTrace :
    PresumedTrace (depGraph (Set.range posCycleTwoIndexed)) TwoAtom.p true TwoAtom.p true :=
  .consPos ⟨posCycleTwoIndexed 0, ⟨0, rfl⟩, rfl, Set.mem_singleton TwoAtom.q⟩
    (.consPos ⟨posCycleTwoIndexed 1, ⟨1, rfl⟩, rfl, Set.mem_singleton TwoAtom.p⟩
      (.nil TwoAtom.p true))

/-- Concrete closed negative even 2-cycle trace on `p :- not q. q :- not p.` starting and ending at
`(.p, true)` with `negStepCount = 2` and intermediate `false` node at index `1`. -/
def negCycleTwoTrace :
    PresumedTrace
      (depGraph ({NormalRule.negUnary TwoAtom.q TwoAtom.p,
        NormalRule.negUnary TwoAtom.p TwoAtom.q} : Set (NormalRule TwoAtom)))
      TwoAtom.p true TwoAtom.p true :=
  .consNeg ⟨NormalRule.negUnary TwoAtom.q TwoAtom.p, .inl rfl, rfl, Set.mem_singleton TwoAtom.q⟩
    (.consNeg ⟨NormalRule.negUnary TwoAtom.p TwoAtom.q, .inr (Set.mem_singleton _), rfl,
        Set.mem_singleton TwoAtom.p⟩
      (.nil TwoAtom.p true))

/-- Verification of `posCycleTwoTrace` (`negStepCount = 0`, no `False` node) and `negCycleTwoTrace`
(`negStepCount = 2`, intermediate `False` node at index `1`). -/
theorem cycle_trace_benchmarks :
    posCycleTwoTrace.length = 2 ∧ posCycleTwoTrace.negStepCount = 0 ∧
      (∀ i ≤ posCycleTwoTrace.length, posCycleTwoTrace.presumedAt i = true) ∧
      negCycleTwoTrace.length = 2 ∧ negCycleTwoTrace.negStepCount = 2 ∧
      negCycleTwoTrace.presumedAt 1 = false :=
  ⟨rfl, rfl, posCycleTwoTrace.forall_presumedAt_true_iff_negStepCount_eq_zero.mpr rfl,
    rfl, rfl, by simp [negCycleTwoTrace, PresumedTrace.presumedAt]⟩

end CycleDetection

/-! ### Section 3: Partial Models, Conjunctive & Disjunctive Merging, and Forward Propagation -/
section PartialModelsAndPropagation

/-- Three-valued partial truth assignment `V → Option Bool` (`some true`, `some false`, `none`). -/
def PartialModel (V : Type*) : Type _ := V → Option Bool

/-- Two partial models `μ₁` and `μ₂` are compatible when they agree on every jointly assigned atom.
-/
def PartialModel.Compatible {V : Type*} (μ₁ μ₂ : PartialModel V) : Prop :=
  ∀ v b₁ b₂, μ₁ v = some b₁ → μ₂ v = some b₂ → b₁ = b₂

/-- Definitional unfolding of `PartialModel.Compatible`. -/
lemma PartialModel.compatible_def {V : Type*} (μ₁ μ₂ : PartialModel V) :
    μ₁.Compatible μ₂ = ∀ v b₁ b₂, μ₁ v = some b₁ → μ₂ v = some b₂ → b₁ = b₂ := rfl

/-- Unfolding equivalence for `PartialModel.Compatible`. -/
@[simp, grind =] theorem PartialModel.compatible_iff {V : Type*} (μ₁ μ₂ : PartialModel V) :
    μ₁.Compatible μ₂ ↔ ∀ v b₁ b₂, μ₁ v = some b₁ → μ₂ v = some b₂ → b₁ = b₂ := .rfl

/-- Compatibility of partial models is symmetric. -/
theorem PartialModel.Compatible.symm {V : Type*} {μ₁ μ₂ : PartialModel V}
    (h : μ₁.Compatible μ₂) : μ₂.Compatible μ₁ :=
  fun v b₁ b₂ h₁ h₂ ↦ (h v b₂ b₁ h₂ h₁).symm

/-- Pointwise merge of two partial models via `Option.or`. -/
def PartialModel.merge {V : Type*} (μ₁ μ₂ : PartialModel V) : PartialModel V :=
  fun v ↦ (μ₁ v).or (μ₂ v)

/-- Definitional unfolding of `PartialModel.merge`. -/
lemma PartialModel.merge_def {V : Type*} (μ₁ μ₂ : PartialModel V) :
    μ₁.merge μ₂ = fun v ↦ (μ₁ v).or (μ₂ v) := rfl

/-- Pointwise evaluation of `PartialModel.merge`. -/
@[simp, grind =] theorem PartialModel.merge_apply {V : Type*} (μ₁ μ₂ : PartialModel V) (v : V) :
    (μ₁.merge μ₂) v = (μ₁ v).or (μ₂ v) := rfl

/-- Merging a partial model with itself is idempotent. -/
@[simp] theorem PartialModel.merge_self {V : Type*} (μ : PartialModel V) : μ.merge μ = μ := by
  funext v
  rw [PartialModel.merge_apply]
  cases μ v <;> rfl

/-- Merging commutes on compatible partial models. -/
theorem PartialModel.merge_comm_of_compatible {V : Type*} {μ₁ μ₂ : PartialModel V}
    (h : μ₁.Compatible μ₂) : μ₁.merge μ₂ = μ₂.merge μ₁ := by
  funext v
  simp only [PartialModel.merge_apply]
  cases h₁ : μ₁ v with
  | none => cases μ₂ v <;> rfl
  | some b₁ =>
    cases h₂ : μ₂ v with
    | none => rfl
    | some b₂ =>
      have hb : b₁ = b₂ := h v b₁ b₂ h₁ h₂
      subst hb; rfl

/-- `μ₁.Subsumes μ₂` means `μ₁` is less specific than (a sub-assignment of) `μ₂`: every assignment
present in `μ₁` also holds in `μ₂`. -/
def PartialModel.Subsumes {V : Type*} (μ₁ μ₂ : PartialModel V) : Prop :=
  ∀ v b, μ₁ v = some b → μ₂ v = some b

/-- Definitional unfolding of `PartialModel.Subsumes`. -/
lemma PartialModel.subsumes_def {V : Type*} (μ₁ μ₂ : PartialModel V) :
    μ₁.Subsumes μ₂ = ∀ v b, μ₁ v = some b → μ₂ v = some b := rfl

/-- Unfolding equivalence for `PartialModel.Subsumes`. -/
@[simp, grind =] theorem PartialModel.subsumes_iff {V : Type*} (μ₁ μ₂ : PartialModel V) :
    μ₁.Subsumes μ₂ ↔ ∀ v b, μ₁ v = some b → μ₂ v = some b := .rfl

/-- Antisymmetry of `PartialModel.Subsumes`. -/
theorem PartialModel.Subsumes.antisymm {V : Type*} {μ₁ μ₂ : PartialModel V}
    (h₁₂ : μ₁.Subsumes μ₂) (h₂₁ : μ₂.Subsumes μ₁) : μ₁ = μ₂ := by
  funext v
  cases h₁ : μ₁ v with
  | none =>
    cases h₂ : μ₂ v with
    | none => rfl
    | some b => rw [h₂₁ v b h₂] at h₁; nomatch h₁
  | some b => exact (h₁₂ v b h₁).symm

/-- `μ₁` always subsumes `μ₁.merge μ₂`. -/
theorem PartialModel.subsumes_merge_left {V : Type*} (μ₁ μ₂ : PartialModel V) :
    μ₁.Subsumes (μ₁.merge μ₂) := by
  intro v b hv; simp [hv]

/-- A total interpretation `M : Set V` extends a partial model `μ` when every `some true` atom lies
in `M` and every `some false` atom lies outside `M`. -/
def PartialModel.Extends {V : Type*} (μ : PartialModel V) (M : Set V) : Prop :=
  ∀ v b, μ v = some b → (b = true → v ∈ M) ∧ (b = false → v ∉ M)

/-- Definitional unfolding of `PartialModel.Extends`. -/
lemma PartialModel.extends_def {V : Type*} (μ : PartialModel V) (M : Set V) :
    μ.Extends M = ∀ v b, μ v = some b → (b = true → v ∈ M) ∧ (b = false → v ∉ M) := rfl

/-- Unfolding equivalence for `PartialModel.Extends`. -/
@[simp, grind =] theorem PartialModel.extends_iff {V : Type*} (μ : PartialModel V) (M : Set V) :
    μ.Extends M ↔ ∀ v b, μ v = some b → (b = true → v ∈ M) ∧ (b = false → v ∉ M) := .rfl

/-- Any two partial models extended by a common total interpretation `M` are compatible. -/
theorem PartialModel.Compatible.of_extends {V : Type*} {μ₁ μ₂ : PartialModel V} {M : Set V}
    (h₁ : μ₁.Extends M) (h₂ : μ₂.Extends M) : μ₁.Compatible μ₂ := by
  intro v b₁ b₂ hb₁ hb₂
  cases b₁ <;> cases b₂
  · rfl
  · exact ((h₁ v false hb₁).2 rfl ((h₂ v true hb₂).1 rfl)).elim
  · exact ((h₂ v false hb₂).2 rfl ((h₁ v true hb₁).1 rfl)).elim
  · rfl

/-- If `M` extends both `μ₁` and `μ₂`, then `M` extends `μ₁.merge μ₂`. -/
theorem PartialModel.Extends.merge {V : Type*} {μ₁ μ₂ : PartialModel V} {M : Set V}
    (h₁ : μ₁.Extends M) (h₂ : μ₂.Extends M) : (μ₁.merge μ₂).Extends M := by
  intro v b hvb
  rw [PartialModel.merge_apply] at hvb
  cases hμ₁ : μ₁ v with
  | none => rw [hμ₁] at hvb; exact h₂ v b hvb
  | some b₁ =>
    rw [hμ₁] at hvb; injection hvb with hEq; subst hEq; exact h₁ v b₁ hμ₁

/-- On compatible partial models `μ₁` and `μ₂`, `M` extends `μ₁.merge μ₂` iff `M` extends both `μ₁`
and `μ₂`. -/
theorem PartialModel.extends_merge_iff_of_compatible {V : Type*} {μ₁ μ₂ : PartialModel V}
    (hcompat : μ₁.Compatible μ₂) (M : Set V) :
    (μ₁.merge μ₂).Extends M ↔ μ₁.Extends M ∧ μ₂.Extends M := by
  refine ⟨fun h ↦ ⟨fun v b hb ↦ h v b (by simp [hb]), fun v b hb ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.merge h₂⟩
  cases h₁ : μ₁ v with
  | none => exact h v b (by simp [h₁, hb])
  | some b₁ =>
    have heq : b₁ = b := hcompat v b₁ b h₁ hb
    subst heq; exact h v b₁ (by simp [h₁])

/-- **Merged Extension Intersection Law**: for compatible partial models `μ₁` and `μ₂`, the set of
total models extending `μ₁.merge μ₂` is the intersection of the extension sets of `μ₁` and `μ₂`. -/
theorem setOf_extends_merge_eq_inter {V : Type*} {μ₁ μ₂ : PartialModel V}
    (hcompat : μ₁.Compatible μ₂) :
    { M | (μ₁.merge μ₂).Extends M } = { M | μ₁.Extends M } ∩ { M | μ₂.Extends M } := by
  ext M; exact PartialModel.extends_merge_iff_of_compatible hcompat M

/-- **Subsumption Pruning Soundness**: if `μ₁.Subsumes μ₂`, every total model extending `μ₂` also
extends `μ₁`. -/
theorem setOf_extends_subset_of_subsumes {V : Type*} {μ₁ μ₂ : PartialModel V}
    (h : μ₁.Subsumes μ₂) : { M | μ₂.Extends M } ⊆ { M | μ₁.Extends M } :=
  fun _ hM v b hμ₁ ↦ hM v b (h v b hμ₁)

/-- Exact characterization of `Subsumes` by reverse inclusion of total extension sets. -/
theorem subsumes_iff_setOf_extends_subset {V : Type*} (μ₁ μ₂ : PartialModel V) :
    μ₁.Subsumes μ₂ ↔ { M | μ₂.Extends M } ⊆ { M | μ₁.Extends M } := by
  refine ⟨setOf_extends_subset_of_subsumes, fun hsub v b hμ₁ ↦ ?_⟩
  have hMfalse : μ₂.Extends { w | μ₂ w = some true } := by
    intro w bw hbw; refine ⟨fun hbt ↦ hbt ▸ hbw, fun hbf hw ↦ ?_⟩
    have hEq : some true = some false := hw.symm.trans (hbf ▸ hbw)
    nomatch hEq
  have hMtrue : μ₂.Extends { w | μ₂ w ≠ some false } := by
    intro w bw hbw; refine ⟨fun hbt hw ↦ ?_, fun hbf hw ↦ hw (hbf ▸ hbw)⟩
    have hEq : some false = some true := hw.symm.trans (hbt ▸ hbw)
    nomatch hEq
  cases b
  · have hnot : v ∉ { w | μ₂ w ≠ some false } := (hsub hMtrue v false hμ₁).2 rfl
    exact Classical.not_not.mp hnot
  · exact (hsub hMfalse v true hμ₁).1 rfl

/-- Two partial models have the same set of total extensions iff they are equal. -/
theorem setOf_extends_inj {V : Type*} (μ₁ μ₂ : PartialModel V) :
    { M | μ₁.Extends M } = { M | μ₂.Extends M } ↔ μ₁ = μ₂ :=
  ⟨fun h ↦ PartialModel.Subsumes.antisymm
      ((subsumes_iff_setOf_extends_subset μ₁ μ₂).mpr h.symm.le)
      ((subsumes_iff_setOf_extends_subset μ₂ μ₁).mpr h.le),
    fun h ↦ h ▸ rfl⟩

/-- **Disjunctive Union-Replacement Degeneracy Theorem**: replacing `μ₁` and `μ₂` by `μ₁.merge μ₂`
preserves the union `{ M | μ₁.Extends M } ∪ { M | μ₂.Extends M }` if and only if `μ₁ = μ₂`. -/
theorem extends_merge_eq_union_iff_eq {V : Type*} (μ₁ μ₂ : PartialModel V) :
    { M | (μ₁.merge μ₂).Extends M } = { M | μ₁.Extends M } ∪ { M | μ₂.Extends M } ↔ μ₁ = μ₂ := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by subst h; rw [PartialModel.merge_self, Set.union_self]⟩
  have hsub₁ : (μ₁.merge μ₂).Subsumes μ₁ :=
    (subsumes_iff_setOf_extends_subset (μ₁.merge μ₂) μ₁).mpr
      (Set.subset_union_left.trans hEq.symm.le)
  have hsub₂ : (μ₁.merge μ₂).Subsumes μ₂ :=
    (subsumes_iff_setOf_extends_subset (μ₁.merge μ₂) μ₂).mpr
      (Set.subset_union_right.trans hEq.symm.le)
  have hm_eq : μ₁ = μ₁.merge μ₂ :=
    PartialModel.Subsumes.antisymm (PartialModel.subsumes_merge_left μ₁ μ₂) hsub₁
  have h₁₂ : μ₁.Subsumes μ₂ := hm_eq ▸ hsub₂
  refine PartialModel.Subsumes.antisymm h₁₂ fun v b hμ₂ ↦ ?_
  cases h₁ : μ₁ v with
  | none =>
    have hm : (μ₁.merge μ₂) v = some b := by simp [h₁, hμ₂]
    rw [← hm_eq, h₁] at hm
    nomatch hm
  | some b₁ => exact (h₁₂ v b₁ h₁).symm.trans hμ₂

/-- Conjunctive merge of two candidate partial-model sets `S₁` and `S₂`, keeping pairwise compatible
merges `μ₁.merge μ₂`. -/
def conjMerge {V : Type*} (S₁ S₂ : Set (PartialModel V)) : Set (PartialModel V) :=
  { μ | ∃ μ₁ ∈ S₁, ∃ μ₂ ∈ S₂, μ₁.Compatible μ₂ ∧ μ = μ₁.merge μ₂ }

/-- Definitional unfolding of `conjMerge`. -/
lemma conjMerge_def {V : Type*} (S₁ S₂ : Set (PartialModel V)) :
    conjMerge S₁ S₂ = { μ | ∃ μ₁ ∈ S₁, ∃ μ₂ ∈ S₂, μ₁.Compatible μ₂ ∧ μ = μ₁.merge μ₂ } := rfl

/-- Membership characterization for `conjMerge`. -/
@[simp, grind =] theorem mem_conjMerge_iff {V : Type*} (S₁ S₂ : Set (PartialModel V))
    (μ : PartialModel V) :
    μ ∈ conjMerge S₁ S₂ ↔ ∃ μ₁ ∈ S₁, ∃ μ₂ ∈ S₂, μ₁.Compatible μ₂ ∧ μ = μ₁.merge μ₂ := .rfl

/-- **Exactness of Conjunctive Merging**: `M` extends some partial model in `conjMerge S₁ S₂` iff
`M` extends both some partial model in `S₁` and some partial model in `S₂`. -/
theorem exists_extends_conjMerge_iff {V : Type*} (S₁ S₂ : Set (PartialModel V)) (M : Set V) :
    (∃ μ ∈ conjMerge S₁ S₂, μ.Extends M) ↔
      (∃ μ₁ ∈ S₁, μ₁.Extends M) ∧ (∃ μ₂ ∈ S₂, μ₂.Extends M) := by
  constructor
  · rintro ⟨_, ⟨μ₁, h₁, μ₂, h₂, hcompat, rfl⟩, hExt⟩
    rcases (PartialModel.extends_merge_iff_of_compatible hcompat M).mp hExt with ⟨he₁, he₂⟩
    exact ⟨⟨μ₁, h₁, he₁⟩, ⟨μ₂, h₂, he₂⟩⟩
  · rintro ⟨⟨μ₁, h₁, he₁⟩, ⟨μ₂, h₂, he₂⟩⟩
    exact ⟨μ₁.merge μ₂, ⟨μ₁, h₁, μ₂, h₂, PartialModel.Compatible.of_extends he₁ he₂, rfl⟩,
      he₁.merge he₂⟩

/-- Exact set-union disjunctive merge of two candidate partial-model sets `S₁` and `S₂`. -/
def disjMerge {V : Type*} (S₁ S₂ : Set (PartialModel V)) : Set (PartialModel V) := S₁ ∪ S₂

/-- Definitional unfolding of `disjMerge`. -/
lemma disjMerge_def {V : Type*} (S₁ S₂ : Set (PartialModel V)) : disjMerge S₁ S₂ = S₁ ∪ S₂ := rfl

/-- Membership characterization for `disjMerge`. -/
@[simp, grind =] theorem mem_disjMerge_iff {V : Type*} (S₁ S₂ : Set (PartialModel V))
    (μ : PartialModel V) : μ ∈ disjMerge S₁ S₂ ↔ μ ∈ S₁ ∨ μ ∈ S₂ := .rfl

/-- **Exactness of Set-Union Disjunctive Merging**: `M` extends some partial model in
`disjMerge S₁ S₂` iff `M` extends some partial model in `S₁` or some partial model in `S₂`. -/
theorem exists_extends_disjMerge_iff {V : Type*} (S₁ S₂ : Set (PartialModel V)) (M : Set V) :
    (∃ μ ∈ disjMerge S₁ S₂, μ.Extends M) ↔
      (∃ μ₁ ∈ S₁, μ₁.Extends M) ∨ (∃ μ₂ ∈ S₂, μ₂.Extends M) := by
  simp only [mem_disjMerge_iff]
  exact ⟨fun ⟨μ, h, he⟩ ↦ h.elim (fun h₁ ↦ .inl ⟨μ, h₁, he⟩) (fun h₂ ↦ .inr ⟨μ, h₂, he⟩),
    fun h ↦ h.elim (fun ⟨μ, h₁, he⟩ ↦ ⟨μ, .inl h₁, he⟩) (fun ⟨μ, h₂, he⟩ ↦ ⟨μ, .inr h₂, he⟩)⟩

/-- Pruning a subsumed candidate `μ₂` when `μ₁ ∈ S` and `μ₁.Subsumes μ₂` preserves disjunctive
coverage identically. -/
theorem exists_extends_insert_of_subsumes {V : Type*} {S : Set (PartialModel V)}
    {μ₁ μ₂ : PartialModel V} (h₁ : μ₁ ∈ S) (hsub : μ₁.Subsumes μ₂) (M : Set V) :
    (∃ μ ∈ insert μ₂ S, μ.Extends M) ↔ ∃ μ ∈ S, μ.Extends M :=
  ⟨fun ⟨μ, hmem, hext⟩ ↦
    (Set.mem_insert_iff.mp hmem).elim
      (fun hEq ↦ ⟨μ₁, h₁, setOf_extends_subset_of_subsumes hsub (hEq ▸ hext)⟩)
      (fun hS ↦ ⟨μ, hS, hext⟩),
    fun ⟨μ, hS, hext⟩ ↦ ⟨μ, Set.mem_insert_of_mem μ₂ hS, hext⟩⟩

/-- Four-atom alphabet `{a, b, c, d}` for the model-merging and forward-propagation benchmarks. -/
inductive DisjMergeAtom : Type | a | b | c | d deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `DisjMergeAtom`. -/
instance instFintypeDisjMergeAtom : Fintype DisjMergeAtom where
  elems := {.a, .b, .c, .d}
  complete := by rintro (_ | _ | _ | _) <;> simp

/-- Candidate partial model `p1 = {a/True, d/True, b/False}`. -/
def p1Partial : PartialModel DisjMergeAtom
  | .a => some true | .b => some false | .c => none | .d => some true

/-- Candidate partial model `p2 = {a/False, b/True}`. -/
def p2Partial : PartialModel DisjMergeAtom
  | .a => some false | .b => some true | .c => none | .d => none

/-- Candidate partial model `q1 = {a/True, c/True, b/False}`. -/
def q1Partial : PartialModel DisjMergeAtom
  | .a => some true | .b => some false | .c => some true | .d => none

/-- Concrete verification of conjunctive merging on `{p1Partial, p2Partial}` and `{q1Partial}`:
`p1Partial` and `q1Partial` are compatible while `p2Partial` conflicts with `q1Partial`, yielding
`{p1Partial.merge q1Partial}` (`{a/True, b/False, c/True, d/True}`). -/
theorem conjMerge_paper_example :
    p1Partial.Compatible q1Partial ∧ ¬ p2Partial.Compatible q1Partial ∧
      conjMerge ({p1Partial, p2Partial} : Set (PartialModel DisjMergeAtom)) {q1Partial} =
        {p1Partial.merge q1Partial} := by
  have hcompat : p1Partial.Compatible q1Partial := by
    rintro (_ | _ | _ | _) b₁ b₂ h₁ h₂ <;> cases h₁ <;> cases h₂ <;> rfl
  have hincompat : ¬ p2Partial.Compatible q1Partial := fun h ↦ by
    have hEq := h DisjMergeAtom.a false true rfl rfl
    nomatch hEq
  refine ⟨hcompat, hincompat, Set.Subset.antisymm ?_ ?_⟩
  · rintro μ ⟨μ₁, (rfl | hp2), μ₂, hq1, hc, rfl⟩
    · rcases Set.mem_singleton_iff.mp hq1 with rfl; exact Set.mem_singleton _
    · rcases Set.mem_singleton_iff.mp hp2 with rfl
      rcases Set.mem_singleton_iff.mp hq1 with rfl
      exact (hincompat hc).elim
  · rintro _ rfl
    exact ⟨p1Partial, .inl rfl, q1Partial, Set.mem_singleton _, hcompat, rfl⟩

/-- Seven-atom alphabet `{a, b, c, d, p, q, n}` for the concrete disjunctive-merge ASP program. -/
inductive DisjProgAtom : Type | a | b | c | d | p | q | n deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `DisjProgAtom`. -/
instance instFintypeDisjProgAtom : Fintype DisjProgAtom where
  elems := {.a, .b, .c, .d, .p, .q, .n}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp

/-- Inclusion of the base atoms `{a, b, c, d}` into `DisjProgAtom`. -/
def DisjMergeAtom.toProg : DisjMergeAtom → DisjProgAtom
  | .a => .a | .b => .b | .c => .c | .d => .d

/-- Concrete acyclic ASP program `a. d. p :- a, d, not b. q :- a, c, not b. n :- p. n :- q.
:- not n.` realizing the disjunctive merge benchmark. -/
def disjMergeProgram : ASPProgram DisjProgAtom where
  rules := {NormalRule.fact .a, NormalRule.fact .d, ⟨.p, {.a, .d}, {.b}⟩,
    ⟨.q, {.a, .c}, {.b}⟩, NormalRule.posUnary .p .n, NormalRule.posUnary .q .n}
  constraints := {⟨∅, {.n}⟩}

private def disjProgRank : DisjProgAtom → ℕ
  | .a | .b | .c | .d => 0
  | .p | .q => 1
  | .n => 2

/-- `disjMergeProgram.rules` is tight (its positive dependency relation is strictly rank-increasing
and hence well-founded). -/
theorem isTight_disjMergeProgram : IsTight disjMergeProgram.rules := by
  refine Subrelation.wf (r := InvImage (· < ·) disjProgRank) ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  rintro u v ⟨r, hr, rfl, hu⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | hr6
  · cases hu
  · cases hu
  · rcases hu with rfl | hu'
    · change disjProgRank _ < disjProgRank _; decide
    · rcases Set.mem_singleton_iff.mp hu' with rfl
      change disjProgRank _ < disjProgRank _; decide
  · rcases hu with rfl | hu'
    · change disjProgRank _ < disjProgRank _; decide
    · rcases Set.mem_singleton_iff.mp hu' with rfl
      change disjProgRank _ < disjProgRank _; decide
  · rcases Set.mem_singleton_iff.mp hu with rfl
    change disjProgRank _ < disjProgRank _; decide
  · rcases Set.mem_singleton_iff.mp hr6 with rfl
    rcases Set.mem_singleton_iff.mp hu with rfl
    change disjProgRank _ < disjProgRank _; decide

/-- `disjMergeProgram` has `{.a, .d, .p, .n}` as its unique answer set. -/
theorem isAnswerSet_disjMergeProgram_iff (M : Set DisjProgAtom) :
    disjMergeProgram.IsAnswerSet M ↔
      M = {DisjProgAtom.a, DisjProgAtom.d, DisjProgAtom.p, DisjProgAtom.n} := by
  rw [ASPProgram.isAnswerSet_iff,
    isAnswerSet_iff_isSupportedModel_of_isTight isTight_disjMergeProgram, isSupportedModel_iff]
  constructor
  · rintro ⟨hsupp, -⟩
    have hnot_b : DisjProgAtom.b ∉ M := by
      intro hb; rcases (hsupp DisjProgAtom.b).mpr hb with ⟨r, hr, hhead, -⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl | hr6
      · cases hhead
      · cases hhead
      · cases hhead
      · cases hhead
      · cases hhead
      · rcases Set.mem_singleton_iff.mp hr6 with rfl; cases hhead
    have hnot_c : DisjProgAtom.c ∉ M := by
      intro hc; rcases (hsupp DisjProgAtom.c).mpr hc with ⟨r, hr, hhead, -⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl | hr6
      · cases hhead
      · cases hhead
      · cases hhead
      · cases hhead
      · cases hhead
      · rcases Set.mem_singleton_iff.mp hr6 with rfl; cases hhead
    have ha : DisjProgAtom.a ∈ M :=
      (hsupp DisjProgAtom.a).mp
        ⟨NormalRule.fact DisjProgAtom.a, .inl rfl, rfl,
          NormalRule.satisfiesBody_fact DisjProgAtom.a M⟩
    have hd : DisjProgAtom.d ∈ M :=
      (hsupp DisjProgAtom.d).mp
        ⟨NormalRule.fact DisjProgAtom.d, .inr (.inl rfl), rfl,
          NormalRule.satisfiesBody_fact DisjProgAtom.d M⟩
    have hp : DisjProgAtom.p ∈ M := (hsupp DisjProgAtom.p).mp
      ⟨⟨DisjProgAtom.p, {DisjProgAtom.a, DisjProgAtom.d}, {DisjProgAtom.b}⟩,
        .inr (.inr (.inl rfl)), rfl, by simp [Set.insert_subset_iff, ha, hd, hnot_b]⟩
    have hnot_q : DisjProgAtom.q ∉ M := by
      intro hq; rcases (hsupp DisjProgAtom.q).mpr hq with ⟨r, hr, hhead, hbody⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl | hr6
      · cases hhead
      · cases hhead
      · cases hhead
      · exact hnot_c (hbody.1 (.inr (Set.mem_singleton DisjProgAtom.c)))
      · cases hhead
      · rcases Set.mem_singleton_iff.mp hr6 with rfl; cases hhead
    have hn : DisjProgAtom.n ∈ M := (hsupp DisjProgAtom.n).mp
      ⟨NormalRule.posUnary DisjProgAtom.p DisjProgAtom.n,
        .inr (.inr (.inr (.inr (.inl rfl)))), rfl,
        (NormalRule.satisfiesBody_posUnary DisjProgAtom.p DisjProgAtom.n M).mpr hp⟩
    ext x
    cases x <;> simp [ha, hnot_b, hnot_c, hd, hp, hnot_q, hn]
  · rintro rfl
    refine ⟨fun x ↦ ?_, fun c hc ↦ ?_⟩
    · cases x
      · simp only [Set.mem_insert_iff, true_or, iff_true]
        exact ⟨NormalRule.fact DisjProgAtom.a, .inl rfl, rfl,
          NormalRule.satisfiesBody_fact DisjProgAtom.a _⟩
      · refine ⟨?_, fun h ↦ by simp at h⟩
        rintro ⟨r, hr, hhead, -⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl | hr6
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · rcases Set.mem_singleton_iff.mp hr6 with rfl; cases hhead
      · refine ⟨?_, fun h ↦ by simp at h⟩
        rintro ⟨r, hr, hhead, -⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl | hr6
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · rcases Set.mem_singleton_iff.mp hr6 with rfl; cases hhead
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, iff_true]
        exact ⟨NormalRule.fact DisjProgAtom.d, .inr (.inl rfl), rfl,
          NormalRule.satisfiesBody_fact DisjProgAtom.d _⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, iff_true]
        exact ⟨⟨DisjProgAtom.p, {DisjProgAtom.a, DisjProgAtom.d}, {DisjProgAtom.b}⟩,
          .inr (.inr (.inl rfl)), rfl, by simp [Set.insert_subset_iff]⟩
      · refine ⟨?_, fun h ↦ by simp at h⟩
        rintro ⟨r, hr, hhead, hbody⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl | hr6
        · cases hhead
        · cases hhead
        · cases hhead
        · have hc := hbody.1 (.inr (Set.mem_singleton DisjProgAtom.c)); simp at hc
        · cases hhead
        · rcases Set.mem_singleton_iff.mp hr6 with rfl; cases hhead
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]
        exact ⟨NormalRule.posUnary DisjProgAtom.p DisjProgAtom.n,
          .inr (.inr (.inr (.inr (.inl rfl)))), rfl,
          (NormalRule.satisfiesBody_posUnary DisjProgAtom.p DisjProgAtom.n _).mpr (by simp)⟩
    · rcases Set.mem_singleton_iff.mp hc with rfl
      rw [ConstraintRule.holdsIn_iff]; rintro ⟨-, hdisj⟩
      exact Set.disjoint_singleton_left.mp hdisj (by simp)

/-- **Disjunctive Merge Counterexample**: on `disjMergeProgram`, `p1Partial` and `q1Partial` are
compatible, the unique answer set is `{.a, .d, .p, .n}`, and its `{a, b, c, d}` projection `{.a,
.d}` extends `p1Partial` (and hence `disjMerge {p1Partial, p2Partial} {q1Partial}`), whereas `{.a,
.d}` extends neither `p1Partial.merge q1Partial` nor `p2Partial`. -/
theorem disjMerge_paper_counterexample :
    p1Partial.Compatible q1Partial ∧
      (∀ M, disjMergeProgram.IsAnswerSet M ↔
        M = {DisjProgAtom.a, DisjProgAtom.d, DisjProgAtom.p, DisjProgAtom.n}) ∧
      DisjMergeAtom.toProg ⁻¹'
        ({DisjProgAtom.a, DisjProgAtom.d, DisjProgAtom.p, DisjProgAtom.n} : Set DisjProgAtom) =
        {DisjMergeAtom.a, DisjMergeAtom.d} ∧
      p1Partial.Extends {DisjMergeAtom.a, DisjMergeAtom.d} ∧
      (∃ μ ∈ disjMerge ({p1Partial, p2Partial} : Set (PartialModel DisjMergeAtom)) {q1Partial},
        μ.Extends {DisjMergeAtom.a, DisjMergeAtom.d}) ∧
      ¬ (p1Partial.merge q1Partial).Extends {DisjMergeAtom.a, DisjMergeAtom.d} ∧
      ¬ p2Partial.Extends {DisjMergeAtom.a, DisjMergeAtom.d} := by
  have hproj : DisjMergeAtom.toProg ⁻¹'
      ({DisjProgAtom.a, DisjProgAtom.d, DisjProgAtom.p, DisjProgAtom.n} : Set DisjProgAtom) =
      {DisjMergeAtom.a, DisjMergeAtom.d} := by
    ext x; cases x <;> simp [DisjMergeAtom.toProg]
  have hp1 : p1Partial.Extends {DisjMergeAtom.a, DisjMergeAtom.d} := by
    rintro (_ | _ | _ | _) b hb <;> cases hb <;> simp
  refine ⟨conjMerge_paper_example.1, isAnswerSet_disjMergeProgram_iff, hproj, hp1,
    ⟨p1Partial, .inl (.inl rfl), hp1⟩, fun hm ↦ ?_, fun hp2 ↦ ?_⟩
  · have hc : DisjMergeAtom.c ∈ ({DisjMergeAtom.a, DisjMergeAtom.d} : Set DisjMergeAtom) :=
      (hm DisjMergeAtom.c true rfl).1 rfl
    simp at hc
  · have ha : DisjMergeAtom.a ∉ ({DisjMergeAtom.a, DisjMergeAtom.d} : Set DisjMergeAtom) :=
      (hp2 DisjMergeAtom.a false rfl).2 rfl
    simp at ha

/-- Partial-model body satisfaction: all positive body atoms are assigned `some true` and all
negative body atoms are assigned `some false` in `μ`. -/
def NormalRule.SatisfiesBodyPartial {Atom : Type*} (r : NormalRule Atom)
    (μ : PartialModel Atom) : Prop :=
  (∀ q ∈ r.posBody, μ q = some true) ∧ (∀ s ∈ r.negBody, μ s = some false)

/-- Definitional unfolding of `NormalRule.SatisfiesBodyPartial`. -/
lemma NormalRule.satisfiesBodyPartial_def {Atom : Type*} (r : NormalRule Atom)
    (μ : PartialModel Atom) :
    r.SatisfiesBodyPartial μ =
      ((∀ q ∈ r.posBody, μ q = some true) ∧ (∀ s ∈ r.negBody, μ s = some false)) := rfl

/-- Unfolding equivalence for `NormalRule.SatisfiesBodyPartial`. -/
@[simp, grind =] theorem NormalRule.satisfiesBodyPartial_iff {Atom : Type*} (r : NormalRule Atom)
    (μ : PartialModel Atom) :
    r.SatisfiesBodyPartial μ ↔
      (∀ q ∈ r.posBody, μ q = some true) ∧ (∀ s ∈ r.negBody, μ s = some false) := .rfl

/-- One-step forward propagation of a partial model `μ` under `P`: existing assignments of `μ` are
preserved, and any unassigned head atom `a` of a rule `r ∈ P` with `r.SatisfiesBodyPartial μ` is
assigned `some true`. -/
noncomputable def forwardPropagateStep {Atom : Type*} (P : Set (NormalRule Atom))
    (μ : PartialModel Atom) : PartialModel Atom :=
  fun a ↦
    match μ a with
    | some b => some b
    | none => by
        classical
        exact if ∃ r ∈ P, r.head = a ∧ r.SatisfiesBodyPartial μ then some true else none

/-- Existing `some b` assignments in `μ` are preserved by `forwardPropagateStep P μ`. -/
theorem forwardPropagateStep_eq_of_eq_some {Atom : Type*} (P : Set (NormalRule Atom))
    {μ : PartialModel Atom} {a : Atom} {b : Bool} (h : μ a = some b) :
    forwardPropagateStep P μ a = some b := by
  simp [forwardPropagateStep, h]

/-- On an unassigned atom `μ a = none`, `forwardPropagateStep P μ a = some true` iff some rule in
`P` with head `a` has its body satisfied in `μ`. -/
theorem forwardPropagateStep_eq_some_true_of_none {Atom : Type*} (P : Set (NormalRule Atom))
    {μ : PartialModel Atom} {a : Atom} (h : μ a = none) :
    forwardPropagateStep P μ a = some true ↔
      ∃ r ∈ P, r.head = a ∧ r.SatisfiesBodyPartial μ := by
  classical
  simp only [forwardPropagateStep, h]
  split_ifs with hr
  · exact ⟨fun _ ↦ hr, fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ (nomatch h'), fun h' ↦ (hr h').elim⟩

/-- `μ` always subsumes `forwardPropagateStep P μ`. -/
theorem subsumes_forwardPropagateStep {Atom : Type*} (P : Set (NormalRule Atom))
    (μ : PartialModel Atom) : μ.Subsumes (forwardPropagateStep P μ) :=
  fun _ _ h ↦ forwardPropagateStep_eq_of_eq_some P h

/-- **Soundness of Forward Propagation**: if `M` extends `μ` and `M` is a classical model of `P`,
then `M` extends `forwardPropagateStep P μ`. -/
theorem extends_forwardPropagateStep {Atom : Type*} {P : Set (NormalRule Atom)}
    {μ : PartialModel Atom} {M : Set Atom} (hExt : μ.Extends M) (hMod : IsClassicalModel P M) :
    (forwardPropagateStep P μ).Extends M := by
  classical
  intro a b hfa
  cases hμ : μ a with
  | some b₀ =>
    rw [forwardPropagateStep_eq_of_eq_some P hμ] at hfa
    injection hfa with hEq; subst hEq; exact hExt a b₀ hμ
  | none =>
    simp only [forwardPropagateStep, hμ] at hfa
    split_ifs at hfa with hr
    injection hfa with hEq; subst hEq
    rcases hr with ⟨r, hrP, rfl, hpos, hneg⟩
    have hbody : r.SatisfiesBody M :=
      ⟨fun q hq ↦ (hExt q true (hpos q hq)).1 rfl,
        Set.disjoint_left.mpr fun s hs ↦ (hExt s false (hneg s hs)).2 rfl⟩
    have hhead : r.head ∈ M := (isClassicalModel_iff P M).mp hMod r hrP hbody
    exact ⟨fun _ ↦ hhead, fun htf ↦ (nomatch htf)⟩

/-- **Iterated Forward Propagation Soundness**: for every `k : ℕ`, if `M` extends `μ` and `M` is a
classical model of `P`, then `M` extends `(forwardPropagateStep P)^[k] μ`. -/
theorem extends_iterate_forwardPropagateStep {Atom : Type*} {P : Set (NormalRule Atom)}
    {μ : PartialModel Atom} {M : Set Atom} (hExt : μ.Extends M) (hMod : IsClassicalModel P M)
    (k : ℕ) : ((forwardPropagateStep P)^[k] μ).Extends M := by
  induction k generalizing μ with
  | zero => exact hExt
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (extends_forwardPropagateStep hExt hMod)

/-- Initial partial model `{a/True, b/False}` for the forward-propagation example. -/
def fwdInitPartial : PartialModel DisjMergeAtom
  | .a => some true | .b => some false | .c => none | .d => none

/-- Two-rule program `{ c :- a., d :- not b. }` for the forward-propagation example. -/
def fwdExampleRules : Set (NormalRule DisjMergeAtom) :=
  {NormalRule.posUnary DisjMergeAtom.a DisjMergeAtom.c,
    NormalRule.negUnary DisjMergeAtom.b DisjMergeAtom.d}

/-- Concrete verification of forward propagation on `{a/True, b/False}` with `c :- a.` and
`d :- not b.`: one step infers `c = some true` and `d = some true`, reaching a propagation fixpoint.
-/
theorem forwardPropagateStep_paper_example :
    forwardPropagateStep fwdExampleRules fwdInitPartial .a = some true ∧
      forwardPropagateStep fwdExampleRules fwdInitPartial .b = some false ∧
      forwardPropagateStep fwdExampleRules fwdInitPartial .c = some true ∧
      forwardPropagateStep fwdExampleRules fwdInitPartial .d = some true ∧
      forwardPropagateStep fwdExampleRules
        (forwardPropagateStep fwdExampleRules fwdInitPartial) =
        forwardPropagateStep fwdExampleRules fwdInitPartial := by
  have hc : forwardPropagateStep fwdExampleRules fwdInitPartial .c = some true := by
    rw [forwardPropagateStep_eq_some_true_of_none fwdExampleRules rfl]
    exact ⟨NormalRule.posUnary DisjMergeAtom.a DisjMergeAtom.c, .inl rfl, rfl,
      ⟨fun _ hq ↦ (Set.mem_singleton_iff.mp hq) ▸ rfl, fun _ hs ↦ hs.elim⟩⟩
  have hd : forwardPropagateStep fwdExampleRules fwdInitPartial .d = some true := by
    rw [forwardPropagateStep_eq_some_true_of_none fwdExampleRules rfl]
    exact ⟨NormalRule.negUnary DisjMergeAtom.b DisjMergeAtom.d, .inr (Set.mem_singleton _), rfl,
      ⟨fun _ hq ↦ hq.elim, fun _ hs ↦ (Set.mem_singleton_iff.mp hs) ▸ rfl⟩⟩
  have ha : forwardPropagateStep fwdExampleRules fwdInitPartial .a = some true :=
    forwardPropagateStep_eq_of_eq_some fwdExampleRules rfl
  have hb : forwardPropagateStep fwdExampleRules fwdInitPartial .b = some false :=
    forwardPropagateStep_eq_of_eq_some fwdExampleRules rfl
  refine ⟨ha, hb, hc, hd, ?_⟩
  funext x
  cases x
  · exact (forwardPropagateStep_eq_of_eq_some fwdExampleRules ha).trans ha.symm
  · exact (forwardPropagateStep_eq_of_eq_some fwdExampleRules hb).trans hb.symm
  · exact (forwardPropagateStep_eq_of_eq_some fwdExampleRules hc).trans hc.symm
  · exact (forwardPropagateStep_eq_of_eq_some fwdExampleRules hd).trans hd.symm

end PartialModelsAndPropagation
end Papers.arxiv_2109_08681
