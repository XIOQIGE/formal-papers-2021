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

public import Papers.arxiv_2109_08681.BottomUpGrASP

/-!
# Propagation Rules, Edge-Removal Simplification, and Cycle Breaking in Virtual Nodes

This module formalizes truth-value propagation rules, edge-removal simplification on dependency
graphs, and cycle breaking inside strongly connected virtual nodes under standard Lean axioms,
corresponding to Fang Li, *Graph Based Answer Set Programming Solver Systems*
(`arXiv:2109.08681v1`):

1. **Signed propagation rules and failure-to-prove characterization**:
   general normal-rule body propagation (`mem_of_satisfiesBody_of_isClassicalModel`,
   `mem_of_satisfiesBody_of_isAnswerSet`), failure-to-prove characterization of `False` atoms in
   supported models and answer sets (`not_mem_iff_forall_not_satisfiesBody_of_isSupportedModel`,
   `not_mem_iff_forall_not_satisfiesBody_of_isAnswerSet`), and signed outgoing-edge propagation on
   `SignedDigraph.toUnaryProgram` (`propagate_pos_of_isClassicalModel`,
   `propagate_pos_of_isAnswerSet`, `propagate_neg_of_isClassicalModel`,
   `propagate_neg_of_isAnswerSet`, `not_mem_toUnaryProgram_iff_of_isSupportedModel`).
2. **Edge-removal simplification for `False` and `True` nodes**:
   - *`False` nodes*: removing positive outgoing rules/edges (`removePosOutRules`,
     `isAnswerSet_removePosOutRules_iff`, `SignedDigraph.removePosOutEdges`,
     `isAnswerSet_removePosOutEdges_iff`), inconsistency detection via retained incoming edges
     (`not_isAnswerSet_of_false_and_incoming_satisfied`,
     `not_isAnswerSet_toUnaryProgram_of_false_and_incoming`), and the concrete sharpness witness
     (`SignedDigraph.removeInEdges`, `removeIncomingEdges_falseNode_spurious_witness`).
   - *`True` nodes*: removing negative outgoing rules/edges (`removeNegOutRules`,
     `isAnswerSet_removeNegOutRules_iff`, `SignedDigraph.removeNegOutEdges`,
     `isAnswerSet_removeNegOutEdges_iff`), and removing all incoming edges together with all
     negative outgoing edges (`SignedDigraph.pruneTrueNode`,
     `isAnswerSet_pruneTrueNode_iff_of_mem_facts`, `isAnswerSet_pruneTrueNode_insert_of_mem`,
     `isAnswerSet_and_mem_iff_pruneTrueNode_insert`,
     `isAnswerSet_and_mem_iff_pruneTrueNode_of_neg_adj`).
3. **Cycle breaking inside strongly connected virtual nodes**:
   - *Positive-only root virtual nodes*: absence of internal negative arcs when an SCC has neither
     even-negative nor odd-negative simple cycles (`no_neg_internal_edge_of_no_neg_cycle_in_scc`),
     all-`False` assignment and rule-deletion invariance on positive-body root virtual nodes
     (`disjoint_carrier_of_positive_root_virtualNode`,
     `disjoint_carrier_of_no_neg_cycles_in_root_virtualNode`).
   - *Odd cycles and overlapping hybrid virtual nodes*: truth necessity on walks with a negative
     arc (`exists_mem_vertices_of_negCount_pos`, `exists_mem_vertices_of_isOddNegCycle`), and
     world selection on an overlapping odd-and-even-cycle virtual node (`OverlapSCCAtom`,
     `overlappingOddEvenProgram`, `isAnswerSet_overlappingOddEvenProgram_iff`,
     `overlappingOddEvenProgram_hybrid_cycles`).
   - *Non-overlapping hybrid virtual nodes and external-effective-edge theorem*: the 5-atom single
     virtual node `nonOverlappingOddEvenSCCProgram` (`HybridSCCAtom`,
     `nonOverlappingOddEvenSCCGraph`, `oddCycleHybrid`, `nonOverlappingOddEvenSCC_counterexample`)
     and the sharp induced-subdigraph theorem (`SignedDigraph.induce`,
     `exists_external_effective_edge_of_induced_unsatisfiable`,
     `exists_external_effective_edge_of_iso_isolatedOddCycle`).

## Main declarations

- `Papers.arxiv_2109_08681.mem_of_satisfiesBody_of_isClassicalModel`,
  `Papers.arxiv_2109_08681.not_mem_iff_forall_not_satisfiesBody_of_isSupportedModel`,
  `Papers.arxiv_2109_08681.propagate_pos_of_isClassicalModel`,
  `Papers.arxiv_2109_08681.propagate_pos_of_isAnswerSet`,
  `Papers.arxiv_2109_08681.propagate_neg_of_isClassicalModel`,
  `Papers.arxiv_2109_08681.propagate_neg_of_isAnswerSet`
- `Papers.arxiv_2109_08681.removePosOutRules`,
  `Papers.arxiv_2109_08681.isAnswerSet_removePosOutRules_iff`,
  `Papers.arxiv_2109_08681.SignedDigraph.removePosOutEdges`,
  `Papers.arxiv_2109_08681.isAnswerSet_removePosOutEdges_iff`,
  `Papers.arxiv_2109_08681.not_isAnswerSet_of_false_and_incoming_satisfied`,
  `Papers.arxiv_2109_08681.removeIncomingEdges_falseNode_spurious_witness`
- `Papers.arxiv_2109_08681.removeNegOutRules`,
  `Papers.arxiv_2109_08681.isAnswerSet_removeNegOutRules_iff`,
  `Papers.arxiv_2109_08681.SignedDigraph.removeNegOutEdges`,
  `Papers.arxiv_2109_08681.isAnswerSet_removeNegOutEdges_iff`,
  `Papers.arxiv_2109_08681.SignedDigraph.pruneTrueNode`,
  `Papers.arxiv_2109_08681.isAnswerSet_pruneTrueNode_iff_of_mem_facts`,
  `Papers.arxiv_2109_08681.isAnswerSet_pruneTrueNode_insert_of_mem`,
  `Papers.arxiv_2109_08681.isAnswerSet_and_mem_iff_pruneTrueNode_insert`,
  `Papers.arxiv_2109_08681.isAnswerSet_and_mem_iff_pruneTrueNode_of_neg_adj`
- `Papers.arxiv_2109_08681.no_neg_internal_edge_of_no_neg_cycle_in_scc`,
  `Papers.arxiv_2109_08681.disjoint_carrier_of_positive_root_virtualNode`,
  `Papers.arxiv_2109_08681.disjoint_carrier_of_no_neg_cycles_in_root_virtualNode`,
  `Papers.arxiv_2109_08681.exists_mem_vertices_of_negCount_pos`,
  `Papers.arxiv_2109_08681.exists_mem_vertices_of_isOddNegCycle`
- `Papers.arxiv_2109_08681.OverlapSCCAtom`,
  `Papers.arxiv_2109_08681.overlappingOddEvenProgram`,
  `Papers.arxiv_2109_08681.isAnswerSet_overlappingOddEvenProgram_iff`,
  `Papers.arxiv_2109_08681.HybridSCCAtom`,
  `Papers.arxiv_2109_08681.nonOverlappingOddEvenSCCGraph`,
  `Papers.arxiv_2109_08681.nonOverlappingOddEvenSCCProgram`,
  `Papers.arxiv_2109_08681.oddCycleHybrid`,
  `Papers.arxiv_2109_08681.nonOverlappingOddEvenSCC_counterexample`,
  `Papers.arxiv_2109_08681.SignedDigraph.induce`,
  `Papers.arxiv_2109_08681.exists_external_effective_edge_of_induced_unsatisfiable`

## Source correspondence

- `example.tex` (`arXiv:2109.08681v1`):
  - `` (lines 199–201): `mem_of_satisfiesBody_of_isClassicalModel`,
    `not_mem_iff_forall_not_satisfiesBody_of_isSupportedModel`,
    `propagate_pos_of_isClassicalModel`, `propagate_pos_of_isAnswerSet`,
    `propagate_neg_of_isClassicalModel`, `propagate_neg_of_isAnswerSet`.
  - `` (Corollary 1, lines 212–220): `removePosOutRules`,
    `SignedDigraph.removePosOutEdges`, `isAnswerSet_removePosOutEdges_iff`,
    `not_isAnswerSet_of_false_and_incoming_satisfied`,
    `removeIncomingEdges_falseNode_spurious_witness`, `removeNegOutRules`,
    `SignedDigraph.removeNegOutEdges`, `isAnswerSet_removeNegOutEdges_iff`,
    `SignedDigraph.pruneTrueNode`, `isAnswerSet_pruneTrueNode_iff_of_mem_facts`,
    `isAnswerSet_pruneTrueNode_insert_of_mem`,
    `isAnswerSet_and_mem_iff_pruneTrueNode_insert`,
    `isAnswerSet_and_mem_iff_pruneTrueNode_of_neg_adj`.
  - `` (lines 222–225): `no_neg_internal_edge_of_no_neg_cycle_in_scc`,
    `disjoint_carrier_of_positive_root_virtualNode`,
    `disjoint_carrier_of_no_neg_cycles_in_root_virtualNode`,
    `exists_mem_vertices_of_negCount_pos`, `exists_mem_vertices_of_isOddNegCycle`,
    `overlappingOddEvenProgram`, `isAnswerSet_overlappingOddEvenProgram_iff`,
    `nonOverlappingOddEvenSCCProgram`, `nonOverlappingOddEvenSCC_counterexample`,
    `exists_external_effective_edge_of_induced_unsatisfiable`.

## Formalization Notes

- In `example.tex` (`arXiv:2109.08681v1`,
  ``, lines 222–224), when analyzing a virtual node (strongly connected
  component) with hybrid cycles, the text states that in a virtual node the only way for an odd
  cycle to have a `True` node is by overlapping with an even cycle, and that when there is an odd
  cycle that does not overlap with any even cycle, no assignment is possible. Within a single
  strongly connected component, however, a simple odd-negative cycle and a vertex-disjoint simple
  even-negative cycle can belong to the same SCC via directed paths in both directions without
  sharing a vertex, allowing a truth assignment from the even cycle to propagate along an incoming
  arc into the odd cycle. In `nonOverlappingOddEvenSCC_counterexample`, the 5-atom loopless
  strongly connected unary program `nonOverlappingOddEvenSCCProgram` has a simple odd cycle on
  `{.c, .d, .e}` that is vertex-disjoint from every simple cycle with an even number of negative
  edges (all of which lie inside `{.a, .b}`), yet admits the unique answer set `{.a, .c, .e}` via
  the positive arc `.a ->+ .c` and return negative arc `.c ->- .a`. The sharp condition is given
  by `exists_external_effective_edge_of_induced_unsatisfiable`: whenever an induced subdigraph on
  `S` (such as a chordless odd signed cycle) admits no supported model on its own, any supported
  model or answer set `M` of `G.toUnaryProgram facts` must either contain a fact in `S` or admit an
  external incoming effective edge from `u ∉ S` to `x ∈ S` (`(G.pos.Adj u x ∧ u ∈ M)` or
  `(G.neg.Adj u x ∧ u ∉ M)`).
-/

@[expose] public section
namespace Papers.arxiv_2109_08681

/-! ### Section 1: Signed Propagation Rules and Failure-to-Prove Characterization -/
section SignedPropagationRules

/-- In any classical model `M` of a normal program `P`, if a rule `r ∈ P` has its body satisfied in
`M`, then `r.head ∈ M`. -/
theorem mem_of_satisfiesBody_of_isClassicalModel {Atom : Type*} {P : Set (NormalRule Atom)}
    {M : Set Atom} (hM : IsClassicalModel P M) {r : NormalRule Atom} (hr : r ∈ P)
    (hbody : r.SatisfiesBody M) : r.head ∈ M :=
  hM r hr hbody

/-- In any answer set `M` of a normal program `P`, if a rule `r ∈ P` has its body satisfied in `M`,
then `r.head ∈ M`. -/
theorem mem_of_satisfiesBody_of_isAnswerSet {Atom : Type*} {P : Set (NormalRule Atom)}
    {M : Set Atom} (hM : IsAnswerSet P M) {r : NormalRule Atom} (hr : r ∈ P)
    (hbody : r.SatisfiesBody M) : r.head ∈ M :=
  mem_of_satisfiesBody_of_isClassicalModel hM.isClassicalModel hr hbody

/-- Failure-to-prove characterization for supported models: an atom `v` is `False` (`v ∉ M`) in a
supported model `M` of `P` if and only if every rule in `P` with head `v` fails to have its body
satisfied in `M`. -/
theorem not_mem_iff_forall_not_satisfiesBody_of_isSupportedModel {Atom : Type*}
    {P : Set (NormalRule Atom)} {M : Set Atom} (hM : IsSupportedModel P M) (v : Atom) :
    v ∉ M ↔ ∀ r ∈ P, r.head = v → ¬ r.SatisfiesBody M := by
  rw [← (isSupportedModel_iff P M).mp hM v]
  push Not
  rfl

/-- Failure-to-prove characterization for answer sets: an atom `v` is `False` (`v ∉ M`) in an
answer set `M` of `P` if and only if every rule in `P` with head `v` fails to have its body
satisfied in `M`. -/
theorem not_mem_iff_forall_not_satisfiesBody_of_isAnswerSet {Atom : Type*}
    {P : Set (NormalRule Atom)} {M : Set Atom} (hM : IsAnswerSet P M) (v : Atom) :
    v ∉ M ↔ ∀ r ∈ P, r.head = v → ¬ r.SatisfiesBody M :=
  not_mem_iff_forall_not_satisfiesBody_of_isSupportedModel hM.isSupportedModel v

/-- Positive outgoing-edge propagation in classical models: if `u ∈ M` and `G.pos.Adj u v`, then
`v ∈ M` in any classical model `M` of `G.toUnaryProgram facts`. -/
theorem propagate_pos_of_isClassicalModel {V : Type*} {G : SignedDigraph V} {facts M : Set V}
    (hM : IsClassicalModel (G.toUnaryProgram facts) M) {u v : V} (hu : u ∈ M)
    (hadj : G.pos.Adj u v) : v ∈ M :=
  (NormalRule.holdsIn_posUnary u v M).mp
    (hM (NormalRule.posUnary u v) ((G.posUnary_mem_toUnaryProgram_iff facts u v).mpr hadj)) hu

/-- Positive outgoing-edge propagation in answer sets: if `u ∈ M` and `G.pos.Adj u v`, then
`v ∈ M` in any answer set `M` of `G.toUnaryProgram facts`. -/
theorem propagate_pos_of_isAnswerSet {V : Type*} {G : SignedDigraph V} {facts M : Set V}
    (hM : IsAnswerSet (G.toUnaryProgram facts) M) {u v : V} (hu : u ∈ M)
    (hadj : G.pos.Adj u v) : v ∈ M :=
  propagate_pos_of_isClassicalModel hM.isClassicalModel hu hadj

/-- Negative outgoing-edge propagation in classical models: if `u ∉ M` and `G.neg.Adj u v`, then
`v ∈ M` in any classical model `M` of `G.toUnaryProgram facts`. -/
theorem propagate_neg_of_isClassicalModel {V : Type*} {G : SignedDigraph V} {facts M : Set V}
    (hM : IsClassicalModel (G.toUnaryProgram facts) M) {u v : V} (hu : u ∉ M)
    (hadj : G.neg.Adj u v) : v ∈ M :=
  (NormalRule.holdsIn_negUnary u v M).mp
    (hM (NormalRule.negUnary u v) ((G.negUnary_mem_toUnaryProgram_iff facts u v).mpr hadj)) hu

/-- Negative outgoing-edge propagation in answer sets: if `u ∉ M` and `G.neg.Adj u v`, then
`v ∈ M` in any answer set `M` of `G.toUnaryProgram facts`. -/
theorem propagate_neg_of_isAnswerSet {V : Type*} {G : SignedDigraph V} {facts M : Set V}
    (hM : IsAnswerSet (G.toUnaryProgram facts) M) {u v : V} (hu : u ∉ M)
    (hadj : G.neg.Adj u v) : v ∈ M :=
  propagate_neg_of_isClassicalModel hM.isClassicalModel hu hadj

/-- Graph-level failure-to-prove characterization: in any supported model `M` of
`G.toUnaryProgram facts`, a vertex `v` is `False` (`v ∉ M`) if and only if `v ∉ facts`, every
positive predecessor of `v` is `False`, and every negative predecessor of `v` is `True`. -/
theorem not_mem_toUnaryProgram_iff_of_isSupportedModel {V : Type*} {G : SignedDigraph V}
    {facts M : Set V} (hM : IsSupportedModel (G.toUnaryProgram facts) M) (v : V) :
    v ∉ M ↔ v ∉ facts ∧ (∀ u : V, G.pos.Adj u v → u ∉ M) ∧ ∀ u : V, G.neg.Adj u v → u ∈ M := by
  have hmem : v ∈ M ↔ v ∈ immediateConsequence (G.toUnaryProgram facts) M :=
    (Set.ext_iff.mp hM v).symm
  rw [hmem, G.mem_immediateConsequence_toUnaryProgram_iff]
  grind

end SignedPropagationRules

/-! ### Section 2: Edge-Removal Simplification for False and True Nodes -/
section EdgeRemovalSimplification

/-- Normal-program simplification removing all rules in `P` where `v` appears in `posBody`. -/
def removePosOutRules {Atom : Type*} (P : Set (NormalRule Atom)) (v : Atom) :
    Set (NormalRule Atom) :=
  { r ∈ P | v ∉ r.posBody }
/-- Definitional unfolding of `removePosOutRules`. -/
lemma removePosOutRules_def {Atom : Type*} (P : Set (NormalRule Atom)) (v : Atom) :
    removePosOutRules P v = { r ∈ P | v ∉ r.posBody } := rfl
/-- Membership characterization for `removePosOutRules`. -/
@[simp, grind =] theorem mem_removePosOutRules_iff {Atom : Type*} (P : Set (NormalRule Atom))
    (v : Atom) (r : NormalRule Atom) :
    r ∈ removePosOutRules P v ↔ r ∈ P ∧ v ∉ r.posBody := .rfl

private lemma reductConsequence_removePosOutRules_eq_of_not_mem {Atom : Type*}
    (P : Set (NormalRule Atom)) {v : Atom} (M : Set Atom) {X : Set Atom} (hvX : v ∉ X) :
    reductConsequence (removePosOutRules P v) M X = reductConsequence P M X := by
  ext a; simp only [mem_reductConsequence_iff, mem_removePosOutRules_iff]
  exact ⟨fun ⟨r, ⟨hrP, _⟩, ha, hpos, hneg⟩ ↦ ⟨r, hrP, ha, hpos, hneg⟩,
    fun ⟨r, hrP, ha, hpos, hneg⟩ ↦ ⟨r, ⟨hrP, fun hv ↦ hvX (hpos hv)⟩, ha, hpos, hneg⟩⟩

private lemma leastReductModel_mono_program {Atom : Type*} {P₁ P₂ : Set (NormalRule Atom)}
    (hsub : P₁ ⊆ P₂) (M : Set Atom) :
    leastReductModel P₁ M ⊆ leastReductModel P₂ M :=
  leastReductModel_le fun _ ⟨r, hr₁, ha, hpos, hneg⟩ ↦
    (reductConsequence_leastReductModel P₂ M).le ⟨r, hsub hr₁, ha, hpos, hneg⟩

/-- Removing all rules in which a `False` atom `v` (`v ∉ M`) occurs positively in the body
preserves and reflects whether `M` is an answer set of `P`. -/
theorem isAnswerSet_removePosOutRules_iff {Atom : Type*} (P : Set (NormalRule Atom))
    {M : Set Atom} {v : Atom} (hv : v ∉ M) :
    IsAnswerSet (removePosOutRules P v) M ↔ IsAnswerSet P M := by
  have hsub : removePosOutRules P v ⊆ P := fun _ hr ↦ ((mem_removePosOutRules_iff P v _).mp hr).1
  have hle : leastReductModel (removePosOutRules P v) M ⊆ leastReductModel P M :=
    leastReductModel_mono_program hsub M
  rw [isAnswerSet_iff, isAnswerSet_iff]
  refine ⟨fun hL' ↦ ?_, fun hL ↦ ?_⟩
  · have hfix : reductConsequence P M M = M := by
      rw [← reductConsequence_removePosOutRules_eq_of_not_mem P M hv]
      have h := reductConsequence_leastReductModel (removePosOutRules P v) M; rwa [hL'] at h
    exact Set.Subset.antisymm (leastReductModel_le hfix.le) (hL'.symm.le.trans hle)
  · let L' := leastReductModel (removePosOutRules P v) M
    have hvL' : v ∉ L' := fun hv' ↦ hv (hL ▸ hle hv')
    have hfix' : reductConsequence P M L' = L' := by
      rw [← reductConsequence_removePosOutRules_eq_of_not_mem P M hvL']
      exact reductConsequence_leastReductModel (removePosOutRules P v) M
    exact Set.Subset.antisymm (hle.trans hL.le) (hL.symm.le.trans (leastReductModel_le hfix'.le))

/-- Signed digraph obtained by removing all positive outgoing arcs emanating from `v`. -/
def SignedDigraph.removePosOutEdges {V : Type*} (G : SignedDigraph V) (v : V) :
    SignedDigraph V where
  pos := { Adj := fun x y ↦ G.pos.Adj x y ∧ x ≠ v }
  neg := G.neg
/-- Definitional unfolding of `SignedDigraph.removePosOutEdges`. -/
lemma SignedDigraph.removePosOutEdges_def {V : Type*} (G : SignedDigraph V) (v : V) :
    G.removePosOutEdges v =
      { pos := { Adj := fun x y ↦ G.pos.Adj x y ∧ x ≠ v }, neg := G.neg } := rfl
/-- Positive adjacency in `G.removePosOutEdges v`. -/
@[simp, grind =] theorem SignedDigraph.removePosOutEdges_pos_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.removePosOutEdges v).pos.Adj x y ↔ G.pos.Adj x y ∧ x ≠ v := .rfl
/-- Negative adjacency in `G.removePosOutEdges v` is unchanged. -/
@[simp, grind =] theorem SignedDigraph.removePosOutEdges_neg_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.removePosOutEdges v).neg.Adj x y ↔ G.neg.Adj x y := .rfl

/-- `toUnaryProgram` commutes with removing positive outgoing edges from `v`. -/
theorem SignedDigraph.toUnaryProgram_removePosOutEdges {V : Type*} (G : SignedDigraph V) (v : V)
    (facts : Set V) :
    (G.removePosOutEdges v).toUnaryProgram facts =
      removePosOutRules (G.toUnaryProgram facts) v := by
  ext r
  simp only [SignedDigraph.mem_toUnaryProgram_iff, mem_removePosOutRules_iff,
    SignedDigraph.removePosOutEdges_pos_adj, SignedDigraph.removePosOutEdges_neg_adj]
  refine ⟨?_, ?_⟩
  · rintro (⟨f, hf, rfl⟩ | ⟨x, y, ⟨hxy, hne⟩, rfl⟩ | ⟨x, y, hxy, rfl⟩)
    · exact ⟨.inl ⟨f, hf, rfl⟩, by simp⟩
    · exact ⟨.inr (.inl ⟨x, y, hxy, rfl⟩), by simp [hne.symm]⟩
    · exact ⟨.inr (.inr ⟨x, y, hxy, rfl⟩), by simp⟩
  · rintro ⟨⟨f, hf, rfl⟩ | ⟨x, y, hxy, rfl⟩ | ⟨x, y, hxy, rfl⟩, hnot⟩
    · exact .inl ⟨f, hf, rfl⟩
    · simp only [NormalRule.posUnary_posBody, Set.mem_singleton_iff] at hnot
      exact .inr (.inl ⟨x, y, ⟨hxy, Ne.symm hnot⟩, rfl⟩)
    · exact .inr (.inr ⟨x, y, hxy, rfl⟩)

/-- For any interpretation `M` in which `v` is `False` (`v ∉ M`), removing all positive outgoing
edges from `v` preserves and reflects `IsAnswerSet` on `G.toUnaryProgram facts`. -/
theorem isAnswerSet_removePosOutEdges_iff {V : Type*} (G : SignedDigraph V) (facts : Set V)
    {M : Set V} {v : V} (hv : v ∉ M) :
    IsAnswerSet ((G.removePosOutEdges v).toUnaryProgram facts) M ↔
      IsAnswerSet (G.toUnaryProgram facts) M := by
  rw [G.toUnaryProgram_removePosOutEdges v facts, isAnswerSet_removePosOutRules_iff _ hv]

/-- Inconsistency detection at a `False` node: if `v ∉ M` yet some rule in `P` with head `v` has
its body satisfied in `M`, then `M` is neither a classical model nor an answer set of `P`. -/
theorem not_isAnswerSet_of_false_and_incoming_satisfied {Atom : Type*}
    {P : Set (NormalRule Atom)} {M : Set Atom} {v : Atom} (hv : v ∉ M)
    (hinc : ∃ r ∈ P, r.head = v ∧ r.SatisfiesBody M) :
    ¬ IsClassicalModel P M ∧ ¬ IsAnswerSet P M := by
  have hnc : ¬ IsClassicalModel P M := fun hM ↦
    let ⟨r, hrP, hhead, hsat⟩ := hinc; hv (hhead ▸ hM r hrP hsat)
  exact ⟨hnc, fun hAns ↦ hnc hAns.isClassicalModel⟩

/-- Signed-digraph specialization of inconsistency detection at a `False` node `v ∉ M`: if
`v ∈ facts` or an incoming positive or negative edge into `v` propagates `True` under `M`, then
`M` is neither a classical model nor an answer set of `G.toUnaryProgram facts`. -/
theorem not_isAnswerSet_toUnaryProgram_of_false_and_incoming {V : Type*} (G : SignedDigraph V)
    (facts : Set V) {M : Set V} {v : V} (hv : v ∉ M)
    (hinc : v ∈ facts ∨ (∃ u ∈ M, G.pos.Adj u v) ∨ ∃ u, u ∉ M ∧ G.neg.Adj u v) :
    ¬ IsClassicalModel (G.toUnaryProgram facts) M ∧
      ¬ IsAnswerSet (G.toUnaryProgram facts) M :=
  not_isAnswerSet_of_false_and_incoming_satisfied hv
    ((G.mem_immediateConsequence_toUnaryProgram_iff facts M v).mpr hinc)

/-- Signed digraph obtained by removing all incoming positive and negative arcs entering `v`. -/
def SignedDigraph.removeInEdges {V : Type*} (G : SignedDigraph V) (v : V) : SignedDigraph V where
  pos := { Adj := fun x y ↦ G.pos.Adj x y ∧ y ≠ v }
  neg := { Adj := fun x y ↦ G.neg.Adj x y ∧ y ≠ v }
/-- Definitional unfolding of `SignedDigraph.removeInEdges`. -/
lemma SignedDigraph.removeInEdges_def {V : Type*} (G : SignedDigraph V) (v : V) :
    G.removeInEdges v =
      { pos := { Adj := fun x y ↦ G.pos.Adj x y ∧ y ≠ v }
        neg := { Adj := fun x y ↦ G.neg.Adj x y ∧ y ≠ v } } := rfl
/-- Positive adjacency in `G.removeInEdges v`. -/
@[simp, grind =] theorem SignedDigraph.removeInEdges_pos_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.removeInEdges v).pos.Adj x y ↔ G.pos.Adj x y ∧ y ≠ v := .rfl
/-- Negative adjacency in `G.removeInEdges v`. -/
@[simp, grind =] theorem SignedDigraph.removeInEdges_neg_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.removeInEdges v).neg.Adj x y ↔ G.neg.Adj x y ∧ y ≠ v := .rfl

/-- Concrete sharpness witness on `TwoAtom` (`q., p :- q.`): incoming edges into a `False` node
`.p ∉ {.q}` cannot be removed, because `{.q}` is rejected as inconsistent when `.q ->+ .p` is
retained, whereas deleting incoming edges into `.p` turns `{.q}` into a spurious answer set. -/
theorem removeIncomingEdges_falseNode_spurious_witness :
    let G : SignedDigraph TwoAtom :=
      { pos := { Adj := fun x y ↦ x = .q ∧ y = .p }, neg := ⊥ }
    let facts : Set TwoAtom := {.q}
    TwoAtom.p ∉ ({.q} : Set TwoAtom) ∧
      ¬ IsAnswerSet (G.toUnaryProgram facts) {.q} ∧
      IsAnswerSet ((G.removeInEdges .p).toUnaryProgram facts) {.q} := by
  intro G facts
  refine ⟨by simp, (not_isAnswerSet_toUnaryProgram_of_false_and_incoming G facts (by simp)
    (.inr (.inl ⟨.q, Set.mem_singleton _, rfl, rfl⟩))).2, ?_⟩
  rw [isAnswerSet_iff_least]
  refine ⟨?_, fun X hX ↦ Set.singleton_subset_iff.mpr (hX ?_)⟩
  · rintro r (⟨f, hf, rfl⟩ | ⟨x, y, ⟨⟨rfl, rfl⟩, hne⟩, rfl⟩ | ⟨x, y, ⟨hbot, _⟩, rfl⟩)
    · rcases Set.mem_singleton_iff.mp hf with rfl
      exact (NormalRule.holdsIn_fact TwoAtom.q {TwoAtom.q}).mpr (Set.mem_singleton _)
    · exact (hne rfl).elim
    · exact hbot.elim
  · exact (SignedDigraph.mem_reductConsequence_toUnaryProgram_iff _ _ _ _ _).mpr
      (.inl (Set.mem_singleton _))

/-- Normal-program simplification removing all rules in `P` where `v` appears in `negBody`. -/
def removeNegOutRules {Atom : Type*} (P : Set (NormalRule Atom)) (v : Atom) :
    Set (NormalRule Atom) :=
  { r ∈ P | v ∉ r.negBody }
/-- Definitional unfolding of `removeNegOutRules`. -/
lemma removeNegOutRules_def {Atom : Type*} (P : Set (NormalRule Atom)) (v : Atom) :
    removeNegOutRules P v = { r ∈ P | v ∉ r.negBody } := rfl
/-- Membership characterization for `removeNegOutRules`. -/
@[simp, grind =] theorem mem_removeNegOutRules_iff {Atom : Type*} (P : Set (NormalRule Atom))
    (v : Atom) (r : NormalRule Atom) :
    r ∈ removeNegOutRules P v ↔ r ∈ P ∧ v ∉ r.negBody := .rfl

private lemma reductConsequence_removeNegOutRules_eq_of_mem {Atom : Type*}
    (P : Set (NormalRule Atom)) {M : Set Atom} {v : Atom} (hv : v ∈ M) :
    reductConsequence (removeNegOutRules P v) M = reductConsequence P M := by
  ext X a; simp only [mem_reductConsequence_iff, mem_removeNegOutRules_iff]
  exact ⟨fun ⟨r, ⟨hrP, _⟩, ha, hpos, hneg⟩ ↦ ⟨r, hrP, ha, hpos, hneg⟩,
    fun ⟨r, hrP, ha, hpos, hneg⟩ ↦
      ⟨r, ⟨hrP, fun hvN ↦ Set.disjoint_left.mp hneg hvN hv⟩, ha, hpos, hneg⟩⟩

/-- Removing all rules in which a `True` atom `v` (`v ∈ M`) occurs negatively in the body
leaves `leastReductModel` unchanged and therefore preserves and reflects `IsAnswerSet`. -/
theorem isAnswerSet_removeNegOutRules_iff {Atom : Type*} (P : Set (NormalRule Atom))
    {M : Set Atom} {v : Atom} (hv : v ∈ M) :
    IsAnswerSet (removeNegOutRules P v) M ↔ IsAnswerSet P M := by
  simp only [isAnswerSet_iff, leastReductModel_def,
    reductConsequence_removeNegOutRules_eq_of_mem P hv]

/-- Signed digraph obtained by removing all negative outgoing arcs emanating from `v`. -/
def SignedDigraph.removeNegOutEdges {V : Type*} (G : SignedDigraph V) (v : V) :
    SignedDigraph V where
  pos := G.pos
  neg := { Adj := fun x y ↦ G.neg.Adj x y ∧ x ≠ v }
/-- Definitional unfolding of `SignedDigraph.removeNegOutEdges`. -/
lemma SignedDigraph.removeNegOutEdges_def {V : Type*} (G : SignedDigraph V) (v : V) :
    G.removeNegOutEdges v =
      { pos := G.pos, neg := { Adj := fun x y ↦ G.neg.Adj x y ∧ x ≠ v } } := rfl
/-- Positive adjacency in `G.removeNegOutEdges v` is unchanged. -/
@[simp, grind =] theorem SignedDigraph.removeNegOutEdges_pos_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.removeNegOutEdges v).pos.Adj x y ↔ G.pos.Adj x y := .rfl
/-- Negative adjacency in `G.removeNegOutEdges v`. -/
@[simp, grind =] theorem SignedDigraph.removeNegOutEdges_neg_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.removeNegOutEdges v).neg.Adj x y ↔ G.neg.Adj x y ∧ x ≠ v := .rfl

/-- `toUnaryProgram` commutes with removing negative outgoing edges from `v`. -/
theorem SignedDigraph.toUnaryProgram_removeNegOutEdges {V : Type*} (G : SignedDigraph V) (v : V)
    (facts : Set V) :
    (G.removeNegOutEdges v).toUnaryProgram facts =
      removeNegOutRules (G.toUnaryProgram facts) v := by
  ext r
  simp only [SignedDigraph.mem_toUnaryProgram_iff, mem_removeNegOutRules_iff,
    SignedDigraph.removeNegOutEdges_pos_adj, SignedDigraph.removeNegOutEdges_neg_adj]
  refine ⟨?_, ?_⟩
  · rintro (⟨f, hf, rfl⟩ | ⟨x, y, hxy, rfl⟩ | ⟨x, y, ⟨hxy, hne⟩, rfl⟩)
    · exact ⟨.inl ⟨f, hf, rfl⟩, by simp⟩
    · exact ⟨.inr (.inl ⟨x, y, hxy, rfl⟩), by simp⟩
    · exact ⟨.inr (.inr ⟨x, y, hxy, rfl⟩), by simp [hne.symm]⟩
  · rintro ⟨⟨f, hf, rfl⟩ | ⟨x, y, hxy, rfl⟩ | ⟨x, y, hxy, rfl⟩, hnot⟩
    · exact .inl ⟨f, hf, rfl⟩
    · exact .inr (.inl ⟨x, y, hxy, rfl⟩)
    · simp only [NormalRule.negUnary_negBody, Set.mem_singleton_iff] at hnot
      exact .inr (.inr ⟨x, y, ⟨hxy, Ne.symm hnot⟩, rfl⟩)

/-- For any interpretation `M` in which `v` is `True` (`v ∈ M`), removing all negative outgoing
edges from `v` preserves and reflects `IsAnswerSet` on `G.toUnaryProgram facts`. -/
theorem isAnswerSet_removeNegOutEdges_iff {V : Type*} (G : SignedDigraph V) (facts : Set V)
    {M : Set V} {v : V} (hv : v ∈ M) :
    IsAnswerSet ((G.removeNegOutEdges v).toUnaryProgram facts) M ↔
      IsAnswerSet (G.toUnaryProgram facts) M := by
  rw [G.toUnaryProgram_removeNegOutEdges v facts, isAnswerSet_removeNegOutRules_iff _ hv]

/-- Signed digraph obtained by pruning a `True` node `v`: deleting all incoming positive and
negative edges into `v` together with all negative outgoing edges from `v`. -/
def SignedDigraph.pruneTrueNode {V : Type*} (G : SignedDigraph V) (v : V) : SignedDigraph V where
  pos := { Adj := fun x y ↦ G.pos.Adj x y ∧ y ≠ v }
  neg := { Adj := fun x y ↦ G.neg.Adj x y ∧ y ≠ v ∧ x ≠ v }
/-- Definitional unfolding of `SignedDigraph.pruneTrueNode`. -/
lemma SignedDigraph.pruneTrueNode_def {V : Type*} (G : SignedDigraph V) (v : V) :
    G.pruneTrueNode v =
      { pos := { Adj := fun x y ↦ G.pos.Adj x y ∧ y ≠ v }
        neg := { Adj := fun x y ↦ G.neg.Adj x y ∧ y ≠ v ∧ x ≠ v } } := rfl
/-- Positive adjacency in `G.pruneTrueNode v`. -/
@[simp, grind =] theorem SignedDigraph.pruneTrueNode_pos_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.pruneTrueNode v).pos.Adj x y ↔ G.pos.Adj x y ∧ y ≠ v := .rfl
/-- Negative adjacency in `G.pruneTrueNode v`. -/
@[simp, grind =] theorem SignedDigraph.pruneTrueNode_neg_adj {V : Type*} (G : SignedDigraph V)
    (v x y : V) : (G.pruneTrueNode v).neg.Adj x y ↔ G.neg.Adj x y ∧ y ≠ v ∧ x ≠ v := .rfl

private lemma reductConsequence_pruneTrueNode_insert_eq {V : Type*} (G : SignedDigraph V)
    (facts : Set V) {M : Set V} {v : V} (hvM : v ∈ M) (X : Set V) :
    reductConsequence ((G.pruneTrueNode v).toUnaryProgram (insert v facts)) M X =
      insert v (reductConsequence (G.toUnaryProgram facts) M X) := by
  ext a
  simp only [SignedDigraph.mem_reductConsequence_toUnaryProgram_iff, Set.mem_insert_iff,
    SignedDigraph.pruneTrueNode_pos_adj, SignedDigraph.pruneTrueNode_neg_adj]
  by_cases hav : a = v
  · subst hav; simp
  · simp only [hav, false_or, ne_eq, not_false_eq_true, true_and, and_true]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨u, huM, huv, -⟩; exact ⟨u, huM, huv⟩
    · rintro ⟨u, huM, huv⟩; exact ⟨u, huM, huv, fun h ↦ huM (h ▸ hvM)⟩

private lemma leastReductModel_pruneTrueNode_insert_eq_of_mem {V : Type*} (G : SignedDigraph V)
    (facts : Set V) {M : Set V} {v : V} (hvM : v ∈ M)
    (hvL : v ∈ leastReductModel (G.toUnaryProgram facts) M) :
    leastReductModel ((G.pruneTrueNode v).toUnaryProgram (insert v facts)) M =
      leastReductModel (G.toUnaryProgram facts) M := by
  let L := leastReductModel (G.toUnaryProgram facts) M
  let L' := leastReductModel ((G.pruneTrueNode v).toUnaryProgram (insert v facts)) M
  have hle₁ : L' ⊆ L := by
    refine leastReductModel_le ?_
    rw [reductConsequence_pruneTrueNode_insert_eq G facts hvM L,
      reductConsequence_leastReductModel, Set.insert_eq_of_mem hvL]
  have hle₂ : L ⊆ L' := by
    refine leastReductModel_le ?_
    have hfix' := reductConsequence_leastReductModel
      ((G.pruneTrueNode v).toUnaryProgram (insert v facts)) M
    change reductConsequence _ M L' = L' at hfix'
    rw [reductConsequence_pruneTrueNode_insert_eq G facts hvM L'] at hfix'
    exact (Set.subset_insert v _).trans hfix'.le
  exact Set.Subset.antisymm hle₁ hle₂

/-- When `v` is already fixed as `True` via `v ∈ facts`, pruning all incoming edges and negative
outgoing edges at `v` preserves and reflects `IsAnswerSet` unconditionally across **all**
interpretations `M : Set V`. -/
theorem isAnswerSet_pruneTrueNode_iff_of_mem_facts {V : Type*} (G : SignedDigraph V)
    {facts : Set V} {v : V} (hv : v ∈ facts) (M : Set V) :
    IsAnswerSet ((G.pruneTrueNode v).toUnaryProgram facts) M ↔
      IsAnswerSet (G.toUnaryProgram facts) M := by
  by_cases hvM : v ∈ M
  · have hvL : v ∈ leastReductModel (G.toUnaryProgram facts) M :=
      mem_leastReductModel_of_rule ((G.fact_mem_toUnaryProgram_iff facts v).mpr hv)
        (Set.empty_subset _) (Set.disjoint_left.mpr fun _ h ↦ h.elim)
    have hlfp := leastReductModel_pruneTrueNode_insert_eq_of_mem G facts hvM hvL
    rw [Set.insert_eq_of_mem hv] at hlfp
    rw [isAnswerSet_iff, isAnswerSet_iff, hlfp]
  · refine ⟨fun h' ↦ ?_, fun h ↦ ?_⟩
    · exact (hvM (mem_of_fact_mem_of_isAnswerSet
        (((G.pruneTrueNode v).fact_mem_toUnaryProgram_iff facts v).mpr hv) h')).elim
    · exact (hvM (mem_of_fact_mem_of_isAnswerSet
        ((G.fact_mem_toUnaryProgram_iff facts v).mpr hv) h)).elim

/-- Forward cycle-breaking soundness: if `M` is an answer set of `G.toUnaryProgram facts` with
`v ∈ M`, then `M` remains an answer set after fixing `v` as a fact (`insert v facts`) and pruning
all incoming edges into `v` and negative outgoing edges from `v`. -/
theorem isAnswerSet_pruneTrueNode_insert_of_mem {V : Type*} {G : SignedDigraph V}
    {facts M : Set V} (hAns : IsAnswerSet (G.toUnaryProgram facts) M) {v : V} (hvM : v ∈ M) :
    IsAnswerSet ((G.pruneTrueNode v).toUnaryProgram (insert v facts)) M := by
  rw [isAnswerSet_iff] at hAns ⊢
  have hvL : v ∈ leastReductModel (G.toUnaryProgram facts) M := hAns.symm ▸ hvM
  rw [leastReductModel_pruneTrueNode_insert_eq_of_mem G facts hvM hvL, hAns]

/-- Exact cycle-breaking characterization for assigning `v` as `True`: `M` is an answer set of
`G.toUnaryProgram facts` containing `v` if and only if `M` is an answer set of the pruned program
`(G.pruneTrueNode v).toUnaryProgram (insert v facts)` and `v` is founded in the original reduct
`leastReductModel (G.toUnaryProgram facts) M`. -/
theorem isAnswerSet_and_mem_iff_pruneTrueNode_insert {V : Type*} (G : SignedDigraph V)
    (facts M : Set V) (v : V) :
    IsAnswerSet (G.toUnaryProgram facts) M ∧ v ∈ M ↔
      IsAnswerSet ((G.pruneTrueNode v).toUnaryProgram (insert v facts)) M ∧
        v ∈ leastReductModel (G.toUnaryProgram facts) M := by
  constructor
  · rintro ⟨hAns, hvM⟩
    exact ⟨isAnswerSet_pruneTrueNode_insert_of_mem hAns hvM, hAns.symm ▸ hvM⟩
  · rintro ⟨hAns', hvL⟩
    have hvM : v ∈ M :=
      mem_of_fact_mem_of_isAnswerSet
        (((G.pruneTrueNode v).fact_mem_toUnaryProgram_iff (insert v facts) v).mpr
          (Set.mem_insert v facts))
        hAns'
    have hlfp := leastReductModel_pruneTrueNode_insert_eq_of_mem G facts hvM hvL
    rw [isAnswerSet_iff] at hAns' ⊢
    exact ⟨hlfp.symm.trans hAns', hvM⟩

/-- Breaking a negative cycle edge `u ->- v`: whenever `G.neg.Adj u v` and `u ∉ M`, `v` is
automatically founded in `leastReductModel (G.toUnaryProgram facts) M`, so `M` is an answer set of
`G.toUnaryProgram facts` with `v ∈ M` if and only if `M` is an answer set of
`(G.pruneTrueNode v).toUnaryProgram (insert v facts)`. -/
theorem isAnswerSet_and_mem_iff_pruneTrueNode_of_neg_adj {V : Type*} {G : SignedDigraph V}
    {facts M : Set V} {u v : V} (hadj : G.neg.Adj u v) (hu : u ∉ M) :
    IsAnswerSet (G.toUnaryProgram facts) M ∧ v ∈ M ↔
      IsAnswerSet ((G.pruneTrueNode v).toUnaryProgram (insert v facts)) M := by
  have hvL : v ∈ leastReductModel (G.toUnaryProgram facts) M :=
    mem_leastReductModel_of_rule ((G.negUnary_mem_toUnaryProgram_iff facts u v).mpr hadj)
      (Set.empty_subset _) (Set.disjoint_singleton_left.mpr hu)
  rw [isAnswerSet_and_mem_iff_pruneTrueNode_insert, and_iff_left hvL]

end EdgeRemovalSimplification

/-! ### Section 3: Cycle Breaking inside Virtual Nodes and Hybrid SCC Analysis -/
section VirtualNodeCycleBreaking

private lemma SignedWalk.exists_toArrowWalk_eq {V : Type*} {G : SignedDigraph V} {u v : V}
    (p : TauCeti.ArrowWalk G.unionDigraph.AdjHom u v) :
    ∃ w : SignedWalk G u v, w.toArrowWalk = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y q e ih =>
    obtain ⟨w₀, rfl⟩ := ih
    rcases (G.unionDigraph_adj x y).mp e.down with hpos | hneg
    · exact ⟨w₀.consPos hpos, rfl⟩
    · exact ⟨w₀.consNeg hneg, rfl⟩

/-- If a strongly connected component `C` of `G.unionDigraph` contains neither an even-negative
simple cycle nor an odd-negative simple cycle supported in `C.carrier`, then `C` contains no
internal negative edges (`∀ u ∈ C.carrier, ∀ v ∈ C.carrier, ¬ G.neg.Adj u v`). -/
theorem no_neg_internal_edge_of_no_neg_cycle_in_scc {V : Type*} {G : SignedDigraph V}
    {C : G.unionDigraph.SCC}
    (hNoNegCycle : ∀ (v : V) (w : SignedWalk G v v),
      (∀ x ∈ w.vertices, x ∈ C.carrier) → ¬ w.IsEvenNegCycle ∧ ¬ w.IsOddNegCycle) :
    ∀ u ∈ C.carrier, ∀ v ∈ C.carrier, ¬ G.neg.Adj u v := by
  intro u hu v hv huv
  have hvu : Relation.ReflTransGen G.unionDigraph.Adj v u :=
    Digraph.SCC.reflTransGen_of_mem_carrier hv hu
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvu
  obtain ⟨p', hp', -⟩ := p.exists_isPath_arrows_subset
  obtain ⟨w₀, hw₀⟩ := SignedWalk.exists_toArrowWalk_eq p'
  let c : SignedWalk G v v := w₀.consNeg huv
  have hc : c.IsCycle := by
    rw [SignedWalk.isCycle_iff_toArrowWalk]
    change (w₀.toArrowWalk.cons ⟨(G.unionDigraph_adj u v).mpr (.inr huv)⟩).IsCycle
    rw [hw₀]
    exact hp'.isCycle_cons _
  have hsupp : ∀ x ∈ c.vertices, x ∈ C.carrier := by
    intro x hx
    rw [SignedWalk.vertices_consNeg, SignedWalk.vertices_def, hw₀, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · obtain ⟨q₁, q₂, -⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.unionDigraph.AdjHom⟩ v u p' x hx'
      exact Digraph.SCC.mem_carrier_of_reflTransGen_between hv hu
        (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩)
        (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩)
    · exact hv
  have hpos_neg : 0 < c.negCount := Nat.succ_pos w₀.negCount
  rcases SignedWalk.cycle_trichotomy hc with ⟨hposCyc, -, -⟩ | ⟨-, hev, -⟩ | ⟨-, -, hodd⟩
  · exact (hposCyc.2 ▸ hpos_neg).false
  · exact (hNoNegCycle v c hsupp).1 hev
  · exact (hNoNegCycle v c hsupp).2 hodd

private lemma disjoint_and_sdiff_of_isSplittingSet_posBody_nonempty {Atom : Type*}
    {P : Set (NormalRule Atom)} {U : Set Atom} (hSplit : IsSplittingSet P U)
    (hPos : ∀ r ∈ P, r.head ∈ U → r.posBody.Nonempty) :
    (∀ M : Set Atom, IsAnswerSet P M → Disjoint U M) ∧
      ∀ M : Set Atom, IsAnswerSet (P \ { r ∈ P | r.head ∈ U }) M ↔ IsAnswerSet P M := by
  have hlfp_disj : ∀ M : Set Atom, Disjoint U (leastReductModel P M) := fun M ↦ by
    refine Set.subset_compl_iff_disjoint_left.mp (leastReductModel_le ?_)
    rintro a ⟨r, hrP, rfl, hposC, -⟩ haU
    obtain ⟨u, hu⟩ := hPos r hrP haU
    exact hposC hu ((hSplit r hrP haU).1 hu)
  refine ⟨fun M hM ↦ hM ▸ hlfp_disj M, fun M ↦ ?_⟩
  let P' := P \ { r ∈ P | r.head ∈ U }
  have hle : leastReductModel P' M ⊆ leastReductModel P M :=
    leastReductModel_mono_program Set.sdiff_subset M
  have hlfp_eq : leastReductModel P' M = leastReductModel P M := by
    refine Set.Subset.antisymm hle (leastReductModel_le ?_)
    have hL'_disj : leastReductModel P' M ⊆ Uᶜ := by
      rw [← reductConsequence_leastReductModel P' M]
      rintro a ⟨r, ⟨hrP, hnot⟩, rfl, -⟩ haU
      exact hnot ⟨hrP, haU⟩
    rintro a ⟨r, hrP, rfl, hposL', hneg⟩
    by_cases hrU : r.head ∈ U
    · obtain ⟨u, hu⟩ := hPos r hrP hrU
      exact (hL'_disj (hposL' hu) ((hSplit r hrP hrU).1 hu)).elim
    · exact mem_leastReductModel_of_rule ⟨hrP, fun h ↦ hrU h.2⟩ hposL' hneg
  rw [isAnswerSet_iff, isAnswerSet_iff, hlfp_eq]

/-- In any normal program `P`, if `C` is a root virtual node (`condensation.IsSource C`) and every
rule in `P` with head in `C.carrier` has a nonempty positive body, then every atom of `C.carrier`
is `False` (`Disjoint C.carrier M`) in every answer set `M` of `P`, and deleting all rules with
head in `C.carrier` preserves and reflects `IsAnswerSet`. -/
theorem disjoint_carrier_of_positive_root_virtualNode {Atom : Type*} {P : Set (NormalRule Atom)}
    {C : (depGraph P).unionDigraph.SCC}
    (hSource : (depGraph P).unionDigraph.condensation.IsSource C)
    (hPos : ∀ r ∈ P, r.head ∈ C.carrier → r.posBody.Nonempty) :
    (∀ M : Set Atom, IsAnswerSet P M → Disjoint C.carrier M) ∧
      ∀ M : Set Atom,
        IsAnswerSet (P \ { r ∈ P | r.head ∈ C.carrier }) M ↔ IsAnswerSet P M :=
  disjoint_and_sdiff_of_isSplittingSet_posBody_nonempty
    (isSplittingSet_of_isSource_condensation hSource) hPos

/-- On `G.toUnaryProgram facts`, if a root virtual node `C` (`condensation.IsSource C`) contains
no facts (`Disjoint C.carrier facts`) and admits neither an even-negative nor an odd-negative
simple cycle inside `C.carrier`, then all vertices of `C.carrier` are `False` in every answer set
and deleting `{ r ∈ G.toUnaryProgram facts | r.head ∈ C.carrier }` preserves `IsAnswerSet`. -/
theorem disjoint_carrier_of_no_neg_cycles_in_root_virtualNode {V : Type*} {G : SignedDigraph V}
    {facts : Set V} {C : G.unionDigraph.SCC} (hSource : G.unionDigraph.condensation.IsSource C)
    (hFacts : Disjoint C.carrier facts)
    (hNoNegCycle : ∀ (v : V) (w : SignedWalk G v v),
      (∀ x ∈ w.vertices, x ∈ C.carrier) → ¬ w.IsEvenNegCycle ∧ ¬ w.IsOddNegCycle) :
    (∀ M : Set V, IsAnswerSet (G.toUnaryProgram facts) M → Disjoint C.carrier M) ∧
      ∀ M : Set V,
        IsAnswerSet
            (G.toUnaryProgram facts \ { r ∈ G.toUnaryProgram facts | r.head ∈ C.carrier }) M ↔
          IsAnswerSet (G.toUnaryProgram facts) M := by
  have hNoNegEdge := no_neg_internal_edge_of_no_neg_cycle_in_scc hNoNegCycle
  have hSplit : IsSplittingSet (G.toUnaryProgram facts) C.carrier := by
    rw [isSplittingSet_iff_no_incoming_depGraph, G.depGraph_toUnaryProgram]
    intro u v hadj hvC
    by_contra huC
    exact hSource (G.unionDigraph.toSCC u) ⟨huC, u, v, rfl, hvC, hadj⟩
  refine disjoint_and_sdiff_of_isSplittingSet_posBody_nonempty hSplit ?_
  rintro r (⟨f, hf, rfl⟩ | ⟨u, v, _, rfl⟩ | ⟨u, v, huv, rfl⟩) hrC
  · exact (Set.disjoint_left.mp hFacts hrC hf).elim
  · exact ⟨u, Set.mem_singleton u⟩
  · have huC : u ∈ C.carrier :=
      (hSplit (NormalRule.negUnary u v)
        ((G.negUnary_mem_toUnaryProgram_iff facts u v).mpr huv) hrC).2 (Set.mem_singleton u)
    exact (hNoNegEdge u huC v hrC huv).elim

/-- Every signed directed walk `w` traversing at least one negative edge (`0 < w.negCount`) has at
least one vertex in `w.vertices` belonging to `M` whenever `M` is a classical model of
`G.toUnaryProgram facts`. -/
theorem exists_mem_vertices_of_negCount_pos {V : Type*} {G : SignedDigraph V} {facts M : Set V}
    (hM : IsClassicalModel (G.toUnaryProgram facts) M) {u v : V} (w : SignedWalk G u v)
    (hpos : 0 < w.negCount) : ∃ x ∈ w.vertices, x ∈ M := by
  induction w with
  | nil => exact (Nat.lt_irrefl 0 hpos).elim
  | consPos p h ih =>
    obtain ⟨x, hx, hxM⟩ := ih hpos
    exact ⟨x, by rw [SignedWalk.vertices_consPos]; exact List.mem_append_left _ hx, hxM⟩
  | @consNeg y z p h _ =>
    by_cases hyM : y ∈ M
    · refine ⟨y, ?_, hyM⟩
      rw [SignedWalk.vertices_consNeg]
      exact List.mem_append_left _
        (@Quiver.Path.end_mem_vertices V ⟨G.unionDigraph.AdjHom⟩ u y p.toArrowWalk)
    · refine ⟨z, ?_, propagate_neg_of_isClassicalModel hM hyM h⟩
      rw [SignedWalk.vertices_consNeg]
      exact List.mem_append_right _ (List.mem_singleton_self z)

/-- Truth necessity on odd-negative cycles: in any classical model `M` (and hence in any answer
set) of `G.toUnaryProgram facts`, every simple odd-negative cycle `w` contains at least one `True`
vertex (`∃ x ∈ w.vertices, x ∈ M`). -/
theorem exists_mem_vertices_of_isOddNegCycle {V : Type*} {G : SignedDigraph V} {facts M : Set V}
    (hM : IsClassicalModel (G.toUnaryProgram facts) M) {v : V} {w : SignedWalk G v v}
    (hw : w.IsOddNegCycle) : ∃ x ∈ w.vertices, x ∈ M := by
  have hne : w.negCount ≠ 0 := fun h0 ↦ Nat.not_odd_zero (h0 ▸ hw.2)
  exact exists_mem_vertices_of_negCount_pos hM w (Nat.pos_of_ne_zero hne)

/-- Answer-set specialization of `exists_mem_vertices_of_isOddNegCycle`: in every answer set `M` of
`G.toUnaryProgram facts`, every odd-negative cycle `w` contains at least one `True` vertex. -/
theorem exists_mem_vertices_of_isOddNegCycle_of_isAnswerSet {V : Type*} {G : SignedDigraph V}
    {facts M : Set V} (hM : IsAnswerSet (G.toUnaryProgram facts) M) {v : V}
    {w : SignedWalk G v v} (hw : w.IsOddNegCycle) : ∃ x ∈ w.vertices, x ∈ M :=
  exists_mem_vertices_of_isOddNegCycle hM.isClassicalModel hw

/-- Four-element atom alphabet `{p, q, r, s}` for the overlapping odd-and-even-cycle virtual-node
benchmark. -/
inductive OverlapSCCAtom : Type
  | p | q | r | s
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `OverlapSCCAtom`. -/
instance instFintypeOverlapSCCAtom : Fintype OverlapSCCAtom where
  elems := {.p, .q, .r, .s}
  complete := by rintro (_ | _ | _ | _) <;> simp

/-- Overlapping hybrid virtual-node program `p :- not q. q :- not p. r :- not p. s :- not r.
p :- not s.` over `OverlapSCCAtom`, combining an even cycle on `{.p, .q}` with an odd cycle on
`{.p, .r, .s}` at the shared vertex `.p`. -/
def overlappingOddEvenProgram : Set (NormalRule OverlapSCCAtom) :=
  {NormalRule.negUnary .q .p, NormalRule.negUnary .p .q, NormalRule.negUnary .p .r,
    NormalRule.negUnary .r .s, NormalRule.negUnary .s .p}

/-- Definitional unfolding of `overlappingOddEvenProgram`. -/
lemma overlappingOddEvenProgram_def :
    overlappingOddEvenProgram =
      {NormalRule.negUnary .q .p, NormalRule.negUnary .p .q, NormalRule.negUnary .p .r,
        NormalRule.negUnary .r .s, NormalRule.negUnary .s .p} := rfl

private lemma depGraph_overlappingOddEven_neg_adj (u v : OverlapSCCAtom) :
    (depGraph overlappingOddEvenProgram).neg.Adj u v ↔
      (u = .q ∧ v = .p) ∨ (u = .p ∧ v = .q) ∨ (u = .p ∧ v = .r) ∨
        (u = .r ∧ v = .s) ∨ (u = .s ∧ v = .p) := by
  simp only [depGraph_neg_adj, overlappingOddEvenProgram_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, NormalRule.negUnary_head,
    NormalRule.negUnary_negBody]
  grind

/-- `overlappingOddEvenProgram` is strongly connected as a single virtual node and contains both an
even-negative cycle on `{.p, .q}` and an odd-negative cycle on `{.p, .r, .s}` intersecting at
`{.p}`. -/
theorem overlappingOddEvenProgram_hybrid_cycles :
    (depGraph overlappingOddEvenProgram).unionDigraph.IsStronglyConnected ∧
      ∃ (wEven wOdd : SignedWalk (depGraph overlappingOddEvenProgram) .p .p),
        wEven.IsEvenNegCycle ∧ wOdd.IsOddNegCycle ∧
          { x | x ∈ wEven.vertices } = ({.p, .q} : Set OverlapSCCAtom) ∧
          { x | x ∈ wOdd.vertices } = ({.p, .r, .s} : Set OverlapSCCAtom) ∧
          { x | x ∈ wEven.vertices } ∩ { x | x ∈ wOdd.vertices } =
            ({.p} : Set OverlapSCCAtom) := by
  have hpq : (depGraph overlappingOddEvenProgram).neg.Adj .p .q :=
    (depGraph_overlappingOddEven_neg_adj .p .q).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have hqp : (depGraph overlappingOddEvenProgram).neg.Adj .q .p :=
    (depGraph_overlappingOddEven_neg_adj .q .p).mpr (.inl ⟨rfl, rfl⟩)
  have hpr : (depGraph overlappingOddEvenProgram).neg.Adj .p .r :=
    (depGraph_overlappingOddEven_neg_adj .p .r).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have hrs : (depGraph overlappingOddEvenProgram).neg.Adj .r .s :=
    (depGraph_overlappingOddEven_neg_adj .r .s).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  have hsp : (depGraph overlappingOddEvenProgram).neg.Adj .s .p :=
    (depGraph_overlappingOddEven_neg_adj .s .p).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  refine ⟨?_, ?_⟩
  · have hto_p : ∀ x : OverlapSCCAtom,
        Relation.ReflTransGen (depGraph overlappingOddEvenProgram).unionDigraph.Adj x .p := by
      rintro (_ | _ | _ | _)
      · exact .refl
      · exact Relation.ReflTransGen.single (.inr hqp)
      · exact (Relation.ReflTransGen.single (.inr hrs)).tail (.inr hsp)
      · exact Relation.ReflTransGen.single (.inr hsp)
    have hfrom_p : ∀ y : OverlapSCCAtom,
        Relation.ReflTransGen (depGraph overlappingOddEvenProgram).unionDigraph.Adj .p y := by
      rintro (_ | _ | _ | _)
      · exact .refl
      · exact Relation.ReflTransGen.single (.inr hpq)
      · exact Relation.ReflTransGen.single (.inr hpr)
      · exact (Relation.ReflTransGen.single (.inr hpr)).tail (.inr hrs)
    exact fun x y ↦ (hto_p x).trans (hfrom_p y)
  · let wEven : SignedWalk (depGraph overlappingOddEvenProgram) .p .p :=
      (SignedWalk.nil.consNeg hpq).consNeg hqp
    let wOdd : SignedWalk (depGraph overlappingOddEvenProgram) .p .p :=
      ((SignedWalk.nil.consNeg hpr).consNeg hrs).consNeg hsp
    have hvE : wEven.vertices = [.p, .q, .p] := by
      simp [wEven, SignedWalk.vertices_consNeg]
    have hvO : wOdd.vertices = [.p, .r, .s, .p] := by
      simp [wOdd, SignedWalk.vertices_consNeg]
    refine ⟨wEven, wOdd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SignedWalk.isEvenNegCycle_iff, SignedWalk.isCycle_iff, hvE]
      simp only [wEven, SignedWalk.length_consNeg, SignedWalk.length_nil,
        SignedWalk.negCount_consNeg, SignedWalk.negCount_nil]
      exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
    · rw [SignedWalk.isOddNegCycle_iff, SignedWalk.isCycle_iff, hvO]
      simp only [wOdd, SignedWalk.length_consNeg, SignedWalk.length_nil,
        SignedWalk.negCount_consNeg, SignedWalk.negCount_nil]
      exact ⟨⟨by decide, by decide⟩, by decide⟩
    · ext x; rw [Set.mem_ofPred_eq, hvE]; cases x <;> simp
    · ext x; rw [Set.mem_ofPred_eq, hvO]; cases x <;> simp
    · ext x; rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hvE, hvO]
      cases x <;> simp

/-- In `overlappingOddEvenProgram`, overlapping at `.p` selects the `.p = True` world of the even
cycle `{.p, .q}`, yielding `{.p, .s}` as the unique answer set. -/
theorem isAnswerSet_overlappingOddEvenProgram_iff (M : Set OverlapSCCAtom) :
    IsAnswerSet overlappingOddEvenProgram M ↔ M = {.p, .s} := by
  have hTight : IsTight overlappingOddEvenProgram := by
    rw [isTight_iff_isAcyclic_pos]
    intro v hv
    obtain ⟨_, hadj, -⟩ := Relation.TransGen.head'_iff.mp hv
    rw [depGraph_pos_adj, overlappingOddEvenProgram_def] at hadj
    rcases hadj with ⟨_, (rfl | rfl | rfl | rfl | rfl), -, hpos⟩ <;> simp at hpos
  rw [isAnswerSet_iff_isSupportedModel_of_isTight hTight, isSupportedModel_iff]
  have hiff : ∀ a : OverlapSCCAtom,
      (∃ r ∈ overlappingOddEvenProgram, r.head = a ∧ r.SatisfiesBody M) ↔
        match a with
        | .p => OverlapSCCAtom.q ∉ M ∨ OverlapSCCAtom.s ∉ M
        | .q => OverlapSCCAtom.p ∉ M
        | .r => OverlapSCCAtom.p ∉ M
        | .s => OverlapSCCAtom.r ∉ M := by
    intro a
    simp only [overlappingOddEvenProgram_def, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, NormalRule.negUnary_head, NormalRule.satisfiesBody_negUnary]
    cases a <;> simp
  constructor
  · intro h
    have hp := (hiff .p).symm.trans (h .p)
    have hq := (hiff .q).symm.trans (h .q)
    have hr := (hiff .r).symm.trans (h .r)
    have hs := (hiff .s).symm.trans (h .s)
    dsimp only at hp hq hr hs
    ext x
    cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false,
      false_or] <;> grind
  · rintro rfl a
    rw [hiff a]
    cases a <;> simp

/-- Five-element atom alphabet `{a, b, c, d, e}` for the single-SCC non-overlapping odd-and-even
cycle counterexample. -/
inductive HybridSCCAtom : Type
  | a | b | c | d | e
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `HybridSCCAtom`. -/
instance instFintypeHybridSCCAtom : Fintype HybridSCCAtom where
  elems := {.a, .b, .c, .d, .e}
  complete := by rintro (_ | _ | _ | _ | _) <;> simp

/-- Signed dependency graph on `HybridSCCAtom` with single positive arc `.a ->+ .c` and six
negative arcs `.a ->- .b`, `.b ->- .a`, `.c ->- .d`, `.d ->- .e`, `.e ->- .c`, and `.c ->- .a`. -/
def nonOverlappingOddEvenSCCGraph : SignedDigraph HybridSCCAtom where
  pos := { Adj := fun u v ↦ u = .a ∧ v = .c }
  neg := { Adj := fun u v ↦
    (u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a) ∨ (u = .c ∧ v = .d) ∨
      (u = .d ∧ v = .e) ∨ (u = .e ∧ v = .c) ∨ (u = .c ∧ v = .a) }

/-- Definitional unfolding of `nonOverlappingOddEvenSCCGraph`. -/
lemma nonOverlappingOddEvenSCCGraph_def :
    nonOverlappingOddEvenSCCGraph =
      { pos := { Adj := fun u v ↦ u = .a ∧ v = .c }
        neg := { Adj := fun u v ↦
          (u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a) ∨ (u = .c ∧ v = .d) ∨
            (u = .d ∧ v = .e) ∨ (u = .e ∧ v = .c) ∨ (u = .c ∧ v = .a) } } := rfl

/-- Positive adjacency in `nonOverlappingOddEvenSCCGraph`. -/
@[simp, grind =] theorem nonOverlappingOddEvenSCCGraph_pos_adj (u v : HybridSCCAtom) :
    nonOverlappingOddEvenSCCGraph.pos.Adj u v ↔ u = .a ∧ v = .c := .rfl

/-- Negative adjacency in `nonOverlappingOddEvenSCCGraph`. -/
@[simp, grind =] theorem nonOverlappingOddEvenSCCGraph_neg_adj (u v : HybridSCCAtom) :
    nonOverlappingOddEvenSCCGraph.neg.Adj u v ↔
      (u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a) ∨ (u = .c ∧ v = .d) ∨
        (u = .d ∧ v = .e) ∨ (u = .e ∧ v = .c) ∨ (u = .c ∧ v = .a) := .rfl

/-- Fact-free unary normal program associated to `nonOverlappingOddEvenSCCGraph`. -/
def nonOverlappingOddEvenSCCProgram : Set (NormalRule HybridSCCAtom) :=
  nonOverlappingOddEvenSCCGraph.toUnaryProgram ∅

/-- Definitional unfolding of `nonOverlappingOddEvenSCCProgram`. -/
lemma nonOverlappingOddEvenSCCProgram_def :
    nonOverlappingOddEvenSCCProgram = nonOverlappingOddEvenSCCGraph.toUnaryProgram ∅ := rfl

/-- Explicit simple odd-negative 3-cycle `.c ->- .d ->- .e ->- .c` inside
`nonOverlappingOddEvenSCCGraph`. -/
def oddCycleHybrid : SignedWalk nonOverlappingOddEvenSCCGraph .c .c :=
  ((SignedWalk.nil.consNeg (by simp : nonOverlappingOddEvenSCCGraph.neg.Adj .c .d)).consNeg
    (by simp : nonOverlappingOddEvenSCCGraph.neg.Adj .d .e)).consNeg
    (by simp : nonOverlappingOddEvenSCCGraph.neg.Adj .e .c)

private lemma signedWalk_toArrowWalk_nil {V : Type*} {G : SignedDigraph V} (u : V) :
    (SignedWalk.nil : SignedWalk G u u).toArrowWalk = TauCeti.ArrowWalk.nil u := rfl

private lemma signedWalk_toArrowWalk_consPos {V : Type*} {G : SignedDigraph V} {u x y : V}
    (q : SignedWalk G u x) (h : G.pos.Adj x y) :
    (q.consPos h).toArrowWalk =
      q.toArrowWalk.cons ⟨(G.unionDigraph_adj x y).mpr (.inl h)⟩ := rfl

private lemma signedWalk_toArrowWalk_consNeg {V : Type*} {G : SignedDigraph V} {u x y : V}
    (q : SignedWalk G u x) (h : G.neg.Adj x y) :
    (q.consNeg h).toArrowWalk =
      q.toArrowWalk.cons ⟨(G.unionDigraph_adj x y).mpr (.inr h)⟩ := rfl

private lemma hybrid_walk_length_eq_negCount_add_pos {u z : HybridSCCAtom}
    (w : SignedWalk nonOverlappingOddEvenSCCGraph u z) :
    w.length =
      w.negCount +
        (w.toArrowWalk.arrows.filter fun e ↦ decide (e.1 = .a ∧ e.2.1 = .c)).length := by
  induction w with
  | nil => rw [signedWalk_toArrowWalk_nil]; simp
  | @consPos x y q h ih =>
    rw [SignedWalk.length_consPos, SignedWalk.negCount_consPos, signedWalk_toArrowWalk_consPos]
    simp only [TauCeti.ArrowWalk.arrows_cons, List.filter_append, List.filter_cons, List.filter_nil,
      List.length_append]
    rcases (nonOverlappingOddEvenSCCGraph_pos_adj x y).mp h with ⟨rfl, rfl⟩
    simp only [and_self, decide_true, ↓reduceIte, List.length_singleton, ih]; omega
  | @consNeg x y q h ih =>
    rw [SignedWalk.length_consNeg, SignedWalk.negCount_consNeg, signedWalk_toArrowWalk_consNeg]
    simp only [TauCeti.ArrowWalk.arrows_cons, List.filter_append, List.filter_cons, List.filter_nil,
      List.length_append]
    have hnot : ¬ (x = .a ∧ y = .c) := by rintro ⟨rfl, rfl⟩; simp at h
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero, ih]
    omega

private lemma arrowWalk_map_source_append_end {V : Type*} {Q : V → V → Type*} {u z : V}
    (p : TauCeti.ArrowWalk Q u z) :
    p.arrows.map (fun e ↦ e.1) ++ [z] = p.vertices := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    dsimp only
    rw [← ih]

private lemma arrowWalk_cycle_source_nodup_and_mem {V : Type*} {Q : V → V → Type*} {v : V}
    {p : TauCeti.ArrowWalk Q v v} (hp : p.IsCycle) :
    (p.arrows.map fun e ↦ e.1).Nodup ∧
      (∀ x : V, x ∈ p.vertices ↔ x ∈ p.vertices.tail) ∧
      (∀ x : V, x ∈ p.vertices ↔ x ∈ p.arrows.map fun e ↦ e.1) := by
  rcases (TauCeti.ArrowWalk.isCycle_def p).mp hp with ⟨hpos, htail_nodup⟩
  cases p with
  | nil => exact (Nat.lt_irrefl 0 hpos).elim
  | @cons y _ q e =>
    change TauCeti.ArrowWalk Q v y at q
    change Q y v at e
    have hsrc : ((q.cons e).arrows.map fun x ↦ x.1) = q.vertices := by
      rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
        arrowWalk_map_source_append_end]
    have hne : q.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨Q⟩ v y q
    have hq_head : q.vertices = v :: q.vertices.tail := by
      conv_lhs => rw [← List.cons_head_tail hne]
      rw [@Quiver.Path.vertices_head_eq V ⟨Q⟩ v y q hne]
    have htail_eq : (q.cons e).vertices.tail = q.vertices.tail ++ [v] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne]
    rw [htail_eq, List.nodup_append] at htail_nodup
    have hq_nodup : q.vertices.Nodup := by
      rw [hq_head, List.nodup_cons]
      exact ⟨fun hv ↦ htail_nodup.2.2 v hv v (List.mem_singleton_self v) rfl, htail_nodup.1⟩
    refine ⟨hsrc ▸ hq_nodup, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, hq_head]
      simp only [List.cons_append, List.tail_cons, List.mem_cons, List.mem_append]
      grind
    · change x ∈ (q.cons e).vertices ↔ x ∈ (q.cons e).arrows.map fun a ↦ a.1
      rw [hsrc, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, hq_head]
      simp only [List.cons_append, List.mem_cons, List.mem_append]
      grind

private lemma eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnodup : (l.map f).Nodup) {x₁ x₂ : α} (h₁ : x₁ ∈ l) (h₂ : x₂ ∈ l) (hf : f x₁ = f x₂) :
    x₁ = x₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact (hnodup.1 (hf ▸ List.mem_map_of_mem h₂')).elim
    · exact (hnodup.1 (hf.symm ▸ List.mem_map_of_mem h₁')).elim
    · exact ih hnodup.2 h₁' h₂'

private lemma hybrid_cycle_even_negCount_subset_ab (v : HybridSCCAtom)
    (w : SignedWalk nonOverlappingOddEvenSCCGraph v v) (hw : w.IsCycle)
    (hEven : Even w.negCount) :
    ∀ x ∈ w.vertices, x = .a ∨ x = .b := by
  let G := nonOverlappingOddEvenSCCGraph
  let p := w.toArrowWalk
  have hp : p.IsCycle := (SignedWalk.isCycle_iff_toArrowWalk w).mp hw
  have hp_nodup_tail : p.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isCycle_def p).mp hp).2
  rcases arrowWalk_cycle_source_nodup_and_mem hp with ⟨hsrc_nodup, hmem_tail, hmem_src⟩
  have htgt_eq : (p.arrows.map fun e ↦ e.2.1) = p.vertices.tail := p.map_target_arrows
  have htgt_nodup : (p.arrows.map fun e ↦ e.2.1).Nodup := htgt_eq ▸ hp_nodup_tail
  let hasArc (x y : HybridSCCAtom) : Prop :=
    ∃ e : G.unionDigraph.AdjHom x y, ⟨x, y, e⟩ ∈ p.arrows
  have hAdj : ∀ {x y}, hasArc x y → G.unionDigraph.Adj x y := fun ⟨e, _⟩ ↦ e.down
  have hin : ∀ x, x ∈ p.vertices ↔ ∃ u, hasArc u x := fun x ↦ by
    rw [hmem_tail x, ← htgt_eq, List.mem_map]
    exact ⟨fun ⟨⟨u, y, e⟩, he, hy⟩ ↦ by subst hy; exact ⟨u, e, he⟩,
      fun ⟨u, e, he⟩ ↦ ⟨⟨u, x, e⟩, he, rfl⟩⟩
  have hout : ∀ x, x ∈ p.vertices ↔ ∃ y, hasArc x y := fun x ↦ by
    rw [hmem_src x, List.mem_map]
    exact ⟨fun ⟨⟨u, y, e⟩, he, hu⟩ ↦ by subst hu; exact ⟨y, e, he⟩,
      fun ⟨y, e, he⟩ ↦ ⟨⟨x, y, e⟩, he, rfl⟩⟩
  have huniq_in : ∀ {x₁ x₂ y}, hasArc x₁ y → hasArc x₂ y → x₁ = x₂ := by
    rintro x₁ x₂ y ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    exact congrArg Sigma.fst (eq_of_nodup_map htgt_nodup h₁ h₂ rfl)
  have huniq_out : ∀ {x y₁ y₂}, hasArc x y₁ → hasArc x y₂ → y₁ = y₂ := by
    rintro x y₁ y₂ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    exact congrArg (fun s ↦ s.2.1) (eq_of_nodup_map hsrc_nodup h₁ h₂ rfl)
  have hlen_eq := hybrid_walk_length_eq_negCount_add_pos w
  have hd_not : HybridSCCAtom.d ∉ p.vertices := by
    intro hd
    obtain ⟨u, hud⟩ := (hin .d).mp hd
    have huc : u = .c := by have h := hAdj hud; cases u <;> simp [G] at h; rfl
    subst huc
    obtain ⟨y, hdy⟩ := (hout .d).mp hd
    have hye : y = .e := by have h := hAdj hdy; cases y <;> simp [G] at h; rfl
    subst hye
    have he : HybridSCCAtom.e ∈ p.vertices := (hin .e).mpr ⟨.d, hdy⟩
    obtain ⟨z, hez⟩ := (hout .e).mp he
    have hzc : z = .c := by have h := hAdj hez; cases z <;> simp [G] at h; rfl
    subst hzc
    have hc : HybridSCCAtom.c ∈ p.vertices := (hin .c).mpr ⟨.e, hez⟩
    have hno_ac : ¬ hasArc .a .c := fun hac ↦ by cases huniq_in hac hez
    have hno_ca : ¬ hasArc .c .a := fun hca ↦ by cases huniq_out hca hud
    have hsub_cde : ∀ x ∈ p.vertices, x ∈ ({.c, .d, .e} : Set HybridSCCAtom) := by
      intro x hx
      by_contra hnot
      obtain ⟨p₁, p₂, hp_eq⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices HybridSCCAtom ⟨G.unionDigraph.AdjHom⟩ v v p
          .c hc
      obtain ⟨q₁, q₂, hq_eq⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices HybridSCCAtom ⟨G.unionDigraph.AdjHom⟩ v v p
          x hx
      obtain ⟨a₁, a₂, e, he_mem, ha₁, ha₂⟩ :=
        (TauCeti.ArrowWalk.comp (Q := G.unionDigraph.AdjHom) p₂
          q₁).exists_mem_arrows_source_mem_target_notMem
          (C := ({.c, .d, .e} : Set HybridSCCAtom)) (by simp) hnot
      have hadj_cross : G.unionDigraph.Adj a₁ a₂ := e.down
      have ha₁c : a₁ = .c ∧ a₂ = .a := by
        rcases ha₁ with rfl | rfl | rfl <;> cases a₂ <;> simp [G] at ha₂ hadj_cross ⊢
      rcases ha₁c with ⟨rfl, rfl⟩
      rw [TauCeti.ArrowWalk.arrows_comp, List.mem_append] at he_mem
      have he_p : ⟨.c, .a, e⟩ ∈ p.arrows := by
        rcases he_mem with hp₂ | hq₁
        · change p = TauCeti.ArrowWalk.comp (Q := G.unionDigraph.AdjHom) p₁ p₂ at hp_eq
          rw [hp_eq, TauCeti.ArrowWalk.arrows_comp]
          exact List.mem_append_right _ hp₂
        · change p = TauCeti.ArrowWalk.comp (Q := G.unionDigraph.AdjHom) q₁ q₂ at hq_eq
          rw [hq_eq, TauCeti.ArrowWalk.arrows_comp]
          exact List.mem_append_left _ hq₁
      exact hno_ca ⟨e, he_p⟩
    have htoFin : p.vertices.tail.toFinset = ({.c, .d, .e} : Finset HybridSCCAtom) := by
      ext x
      simp only [List.mem_toFinset, ← hmem_tail x, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ hsub_cde x hx, by rintro (rfl | rfl | rfl) <;> assumption⟩
    have hlen3 : w.length = 3 := by
      have hcard := congrArg Finset.card htoFin
      rw [List.toFinset_card_of_nodup hp_nodup_tail, ← htgt_eq, List.length_map, p.length_arrows,
        SignedWalk.length_toArrowWalk] at hcard
      exact hcard
    have hpos0 : (p.arrows.filter fun e ↦ decide (e.1 = .a ∧ e.2.1 = .c)) = [] := by
      rw [List.filter_eq_nil_iff]
      rintro ⟨x, y, e⟩ he hdec
      simp only [decide_eq_true_eq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      exact hno_ac ⟨e, he⟩
    have hneg3 : w.negCount = 3 := by
      rw [hlen3, hpos0, List.length_nil, add_zero] at hlen_eq
      exact hlen_eq.symm
    rw [hneg3] at hEven
    exact absurd hEven (by decide)
  have he_not : HybridSCCAtom.e ∉ p.vertices := by
    intro he
    obtain ⟨u, hue⟩ := (hin .e).mp he
    have hud : u = .d := by have h := hAdj hue; cases u <;> simp [G] at h; rfl
    subst hud
    exact hd_not ((hout .d).mpr ⟨.e, hue⟩)
  have hc_not : HybridSCCAtom.c ∉ p.vertices := by
    intro hc
    obtain ⟨u, huc⟩ := (hin .c).mp hc
    have hua : u = .a := by
      have h := hAdj huc
      cases u <;> simp [G] at h
      · rfl
      · exact (he_not ((hout .e).mpr ⟨.c, huc⟩)).elim
    subst hua
    obtain ⟨y, hcy⟩ := (hout .c).mp hc
    have hya : y = .a := by
      have h := hAdj hcy
      cases y <;> simp [G] at h
      · rfl
      · exact (hd_not ((hin .d).mpr ⟨.c, hcy⟩)).elim
    subst hya
    have ha : HybridSCCAtom.a ∈ p.vertices := (hout .a).mpr ⟨.c, huc⟩
    have hb_not : HybridSCCAtom.b ∉ p.vertices := by
      intro hb
      obtain ⟨z, hbz⟩ := (hout .b).mp hb
      have hza : z = .a := by have h := hAdj hbz; cases z <;> simp [G] at h; rfl
      subst hza
      cases huniq_in hbz hcy
    have htoFin : p.vertices.tail.toFinset = ({.a, .c} : Finset HybridSCCAtom) := by
      ext x
      simp only [List.mem_toFinset, ← hmem_tail x, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
      cases x
      · exact .inl rfl
      · exact (hb_not hx).elim
      · exact .inr rfl
      · exact (hd_not hx).elim
      · exact (he_not hx).elim
    have hlen2 : w.length = 2 := by
      have hcard := congrArg Finset.card htoFin
      rw [List.toFinset_card_of_nodup hp_nodup_tail, ← htgt_eq, List.length_map, p.length_arrows,
        SignedWalk.length_toArrowWalk] at hcard
      exact hcard
    have harr_len : p.arrows.length = 2 := by
      rw [p.length_arrows, SignedWalk.length_toArrowWalk, hlen2]
    rcases hp_arr : p.arrows with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩
    · simp [hp_arr] at harr_len
    · simp [hp_arr] at harr_len
    · rcases huc with ⟨eac, heac⟩
      rcases hcy with ⟨eca, heca⟩
      rw [hp_arr] at heac heca hlen_eq
      have hac12 : (e₁.1 = .a ∧ e₁.2.1 = .c) ∨ (e₂.1 = .a ∧ e₂.2.1 = .c) := by
        rcases List.mem_cons.mp heac with h1 | h2
        · exact .inl ⟨(congrArg Sigma.fst h1).symm, (congrArg (fun s ↦ s.2.1) h1).symm⟩
        · have h2' := List.mem_singleton.mp h2
          exact .inr ⟨(congrArg Sigma.fst h2').symm, (congrArg (fun s ↦ s.2.1) h2').symm⟩
      have hca12 : (e₁.1 = .c ∧ e₁.2.1 = .a) ∨ (e₂.1 = .c ∧ e₂.2.1 = .a) := by
        rcases List.mem_cons.mp heca with h1 | h2
        · exact .inl ⟨(congrArg Sigma.fst h1).symm, (congrArg (fun s ↦ s.2.1) h1).symm⟩
        · have h2' := List.mem_singleton.mp h2
          exact .inr ⟨(congrArg Sigma.fst h2').symm, (congrArg (fun s ↦ s.2.1) h2').symm⟩
      have hpos1 :
          ([e₁, e₂].filter fun e : Σ u' v', G.unionDigraph.AdjHom u' v' ↦
            decide (e.1 = .a ∧ e.2.1 = .c)).length = 1 := by
        rcases hac12 with ⟨ha1, hc1⟩ | ⟨ha2, hc2⟩ <;> rcases hca12 with ⟨hc1', ha1'⟩ | ⟨hc2', ha2'⟩
        · rw [ha1] at hc1'; cases hc1'
        · simp [ha1, hc1, hc2', ha2']
        · simp [ha2, hc2, hc1', ha1']
        · rw [ha2] at hc2'; cases hc2'
      rw [hlen2, hpos1] at hlen_eq
      have hneg1 : w.negCount = 1 := by omega
      rw [hneg1] at hEven
      exact absurd hEven (by decide)
    · simp [hp_arr] at harr_len
  intro x hx
  rw [SignedWalk.vertices_def] at hx
  cases x
  · exact .inl rfl
  · exact .inr rfl
  · exact (hc_not hx).elim
  · exact (hd_not hx).elim
  · exact (he_not hx).elim

/-- **Non-Overlapping Hybrid Virtual Node Counterexample**:
`nonOverlappingOddEvenSCCProgram` is a fact-free unary normal program whose signed dependency graph
`nonOverlappingOddEvenSCCGraph` is loopless and strongly connected (a single virtual node),
contains the simple odd-negative cycle `oddCycleHybrid` on `{.c, .d, .e}`, has **every** simple
cycle with an even number of negative edges (both even-negative and positive cycles) supported
strictly inside `{.a, .b}` (disjoint from `{.c, .d, .e}`), and yet is satisfiable with unique
answer set `{.a, .c, .e}`. -/
theorem nonOverlappingOddEvenSCC_counterexample :
    (depGraph nonOverlappingOddEvenSCCProgram = nonOverlappingOddEvenSCCGraph ∧
      ∀ x : HybridSCCAtom, NormalRule.fact x ∉ nonOverlappingOddEvenSCCProgram) ∧
    (∀ x : HybridSCCAtom, ¬ nonOverlappingOddEvenSCCGraph.unionDigraph.Adj x x) ∧
    nonOverlappingOddEvenSCCGraph.unionDigraph.IsStronglyConnected ∧
    (oddCycleHybrid.IsOddNegCycle ∧
      { x | x ∈ oddCycleHybrid.vertices } = ({.c, .d, .e} : Set HybridSCCAtom)) ∧
    (∀ (v : HybridSCCAtom) (w : SignedWalk nonOverlappingOddEvenSCCGraph v v),
      w.IsCycle → Even w.negCount →
        (∀ x ∈ w.vertices, x = .a ∨ x = .b) ∧
          Disjoint { x | x ∈ w.vertices } ({.c, .d, .e} : Set HybridSCCAtom)) ∧
    ∀ M : Set HybridSCCAtom, IsAnswerSet nonOverlappingOddEvenSCCProgram M ↔ M = {.a, .c, .e} := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [nonOverlappingOddEvenSCCProgram_def, SignedDigraph.depGraph_toUnaryProgram]
  · intro x
    rw [nonOverlappingOddEvenSCCProgram_def, SignedDigraph.fact_mem_toUnaryProgram_iff]
    exact Set.notMem_empty x
  · rintro (_ | _ | _ | _ | _) <;> simp
  · have hto_a : ∀ x : HybridSCCAtom,
        Relation.ReflTransGen nonOverlappingOddEvenSCCGraph.unionDigraph.Adj x .a := by
      rintro (_ | _ | _ | _ | _)
      · exact .refl
      · exact Relation.ReflTransGen.single (by simp)
      · exact Relation.ReflTransGen.single (by simp)
      · exact ((Relation.ReflTransGen.single
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .d .e)).tail
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .e .c)).tail
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .c .a)
      · exact (Relation.ReflTransGen.single
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .e .c)).tail
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .c .a)
    have hfrom_a : ∀ y : HybridSCCAtom,
        Relation.ReflTransGen nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .a y := by
      rintro (_ | _ | _ | _ | _)
      · exact .refl
      · exact Relation.ReflTransGen.single (by simp)
      · exact Relation.ReflTransGen.single (by simp)
      · exact (Relation.ReflTransGen.single
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .a .c)).tail
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .c .d)
      · exact ((Relation.ReflTransGen.single
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .a .c)).tail
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .c .d)).tail
          (by simp : nonOverlappingOddEvenSCCGraph.unionDigraph.Adj .d .e)
    exact fun x y ↦ (hto_a x).trans (hfrom_a y)
  · have hvO : oddCycleHybrid.vertices = [.c, .d, .e, .c] := by
      simp [oddCycleHybrid, SignedWalk.vertices_consNeg]
    rw [SignedWalk.isOddNegCycle_iff, SignedWalk.isCycle_iff, hvO]
    simp only [oddCycleHybrid, SignedWalk.length_consNeg, SignedWalk.length_nil,
      SignedWalk.negCount_consNeg, SignedWalk.negCount_nil]
    exact ⟨⟨by decide, by decide⟩, by decide⟩
  · have hvO : oddCycleHybrid.vertices = [.c, .d, .e, .c] := by
      simp [oddCycleHybrid, SignedWalk.vertices_consNeg]
    ext x; rw [Set.mem_ofPred_eq, hvO]; cases x <;> simp
  · intro v w hw hEven
    have hab := hybrid_cycle_even_negCount_subset_ab v w hw hEven
    refine ⟨hab, Set.disjoint_left.mpr fun x hx hcde ↦ ?_⟩
    rcases hab x hx with rfl | rfl <;> simp at hcde
  · intro M
    have hTight : IsTight nonOverlappingOddEvenSCCProgram := by
      rw [isTight_iff_isAcyclic_pos, nonOverlappingOddEvenSCCProgram_def,
        SignedDigraph.depGraph_toUnaryProgram]
      intro v hv
      obtain ⟨w, ⟨rfl, rfl⟩, hrest⟩ := Relation.TransGen.head'_iff.mp hv
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrest with hca | htr
      · cases hca
      · obtain ⟨_, ⟨hca, -⟩, -⟩ := Relation.TransGen.head'_iff.mp htr
        cases hca
    rw [isAnswerSet_iff_isSupportedModel_of_isTight hTight, isSupportedModel_def, Set.ext_iff]
    have himm : ∀ x : HybridSCCAtom,
        x ∈ immediateConsequence nonOverlappingOddEvenSCCProgram M ↔
          match x with
          | .a => HybridSCCAtom.b ∉ M ∨ HybridSCCAtom.c ∉ M
          | .b => HybridSCCAtom.a ∉ M
          | .c => HybridSCCAtom.a ∈ M ∨ HybridSCCAtom.e ∉ M
          | .d => HybridSCCAtom.c ∉ M
          | .e => HybridSCCAtom.d ∉ M := by
      intro x
      rw [nonOverlappingOddEvenSCCProgram_def,
        SignedDigraph.mem_immediateConsequence_toUnaryProgram_iff]
      cases x
      · simp; grind
      · simp
      · simp
      · simp
      · simp
    constructor
    · intro h
      have ha := (himm .a).symm.trans (h .a)
      have hb := (himm .b).symm.trans (h .b)
      have hc := (himm .c).symm.trans (h .c)
      have hd := (himm .d).symm.trans (h .d)
      have he := (himm .e).symm.trans (h .e)
      dsimp only at ha hb hc hd he
      ext x
      cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false,
        false_or] <;> grind
    · rintro rfl x
      rw [himm x]
      cases x <;> simp

/-- Induced signed subdigraph of `G` on `S : Set V`, restricting both positive and negative arcs
to `S`. -/
def SignedDigraph.induce {V : Type*} (G : SignedDigraph V) (S : Set V) : SignedDigraph S where
  pos := G.pos.induce S
  neg := G.neg.induce S
/-- Definitional unfolding of `SignedDigraph.induce`. -/
lemma SignedDigraph.induce_def {V : Type*} (G : SignedDigraph V) (S : Set V) :
    G.induce S = { pos := G.pos.induce S, neg := G.neg.induce S } := rfl
/-- Positive adjacency in `G.induce S`. -/
@[simp, grind =] theorem SignedDigraph.induce_pos_adj {V : Type*} (G : SignedDigraph V)
    (S : Set V) (u v : S) : (G.induce S).pos.Adj u v ↔ G.pos.Adj u.1 v.1 :=
  Digraph.induce_adj
/-- Negative adjacency in `G.induce S`. -/
@[simp, grind =] theorem SignedDigraph.induce_neg_adj {V : Type*} (G : SignedDigraph V)
    (S : Set V) (u v : S) : (G.induce S).neg.Adj u v ↔ G.neg.Adj u.1 v.1 :=
  Digraph.induce_adj
/-- Inducing a signed subdigraph commutes with `SignedDigraph.unionDigraph`. -/
theorem SignedDigraph.unionDigraph_induce {V : Type*} (G : SignedDigraph V) (S : Set V) :
    (G.induce S).unionDigraph = G.unionDigraph.induce S := by ext u v; simp

/-- **Sharp Repaired External-Effective-Edge Theorem**:
if the induced signed subdigraph `G.induce S` admits no supported model on
`(G.induce S).toUnaryProgram ∅` (in particular when `G.induce S` is a chordless odd-negative
signed cycle), then in every supported model `M` (and hence in every answer set `M`) of
`G.toUnaryProgram facts`, either `S` contains a fact (`(S ∩ facts).Nonempty`) or there exist an
external vertex `u ∉ S` and an internal vertex `x ∈ S` joined by an effective incoming arc
`(G.pos.Adj u x ∧ u ∈ M) ∨ (G.neg.Adj u x ∧ u ∉ M)`. -/
theorem exists_external_effective_edge_of_induced_unsatisfiable {V : Type*} {G : SignedDigraph V}
    {S facts M : Set V}
    (hUnsat : ∀ MS : Set S, ¬ IsSupportedModel ((G.induce S).toUnaryProgram ∅) MS)
    (hSupp : IsSupportedModel (G.toUnaryProgram facts) M) :
    (S ∩ facts).Nonempty ∨
      ∃ u ∉ S, ∃ x ∈ S, (G.pos.Adj u x ∧ u ∈ M) ∨ (G.neg.Adj u x ∧ u ∉ M) := by
  by_contra hContra; push Not at hContra; rcases hContra with ⟨hNoFact, hNoEdge⟩
  refine hUnsat (Subtype.val ⁻¹' M) ?_
  ext ⟨x, hxS⟩
  rw [SignedDigraph.mem_immediateConsequence_toUnaryProgram_iff]
  have hxM : x ∈ immediateConsequence (G.toUnaryProgram facts) M ↔ x ∈ M := Set.ext_iff.mp hSupp x
  rw [SignedDigraph.mem_immediateConsequence_toUnaryProgram_iff] at hxM
  have hxf : x ∉ facts := fun hf ↦ Set.not_nonempty_iff_eq_empty.mpr hNoFact ⟨x, hxS, hf⟩
  simp only [SignedDigraph.induce_pos_adj, SignedDigraph.induce_neg_adj, Set.mem_empty_iff_false,
    false_or, Subtype.exists, Set.mem_preimage]
  rw [← hxM]; simp only [hxf, false_or]
  refine or_congr ⟨fun ⟨u, _, huM, hux⟩ ↦ ⟨u, huM, hux⟩, fun ⟨u, huM, hux⟩ ↦ ?_⟩
    ⟨fun ⟨u, _, huM, hux⟩ ↦ ⟨u, huM, hux⟩, fun ⟨u, huM, hux⟩ ↦ ?_⟩
  · by_cases huS : u ∈ S
    · exact ⟨u, huS, huM, hux⟩
    · exact ((hNoEdge u huS x hxS).1 hux huM).elim
  · by_cases huS : u ∈ S
    · exact ⟨u, huS, huM, hux⟩
    · exact (huM ((hNoEdge u huS x hxS).2 hux)).elim

/-- Answer-set specialization of `exists_external_effective_edge_of_induced_unsatisfiable`. -/
theorem exists_external_effective_edge_of_induced_unsatisfiable_of_isAnswerSet {V : Type*}
    {G : SignedDigraph V} {S facts M : Set V}
    (hUnsat : ∀ MS : Set S, ¬ IsSupportedModel ((G.induce S).toUnaryProgram ∅) MS)
    (hAns : IsAnswerSet (G.toUnaryProgram facts) M) :
    (S ∩ facts).Nonempty ∨
      ∃ u ∉ S, ∃ x ∈ S, (G.pos.Adj u x ∧ u ∈ M) ∨ (G.neg.Adj u x ∧ u ∉ M) :=
  exists_external_effective_edge_of_induced_unsatisfiable hUnsat hAns.isSupportedModel

/-- Symmetric inverse of a signed-digraph isomorphism. -/
def SignedDigraph.Iso.symm {V W : Type*} {G : SignedDigraph V} {H : SignedDigraph W}
    (φ : G.Iso H) : H.Iso G where
  toEquiv := φ.toEquiv.symm
  map_pos {u v} := by
    simpa only [Equiv.apply_symm_apply] using
      (φ.map_pos (u := φ.toEquiv.symm u) (v := φ.toEquiv.symm v)).symm
  map_neg {u v} := by
    simpa only [Equiv.apply_symm_apply] using
      (φ.map_neg (u := φ.toEquiv.symm u) (v := φ.toEquiv.symm v)).symm

private lemma SignedDigraph.Iso.isSupportedModel_preimage {V W : Type*}
    {G : SignedDigraph V} {H : SignedDigraph W} (φ : G.Iso H) {M : Set W}
    (h : IsSupportedModel (H.toUnaryProgram ∅) M) :
    IsSupportedModel (G.toUnaryProgram ∅) (φ.toEquiv ⁻¹' M) := by
  simp only [isSupportedModel_def, Set.ext_iff,
    SignedDigraph.mem_immediateConsequence_toUnaryProgram_iff, Set.mem_empty_iff_false, false_or,
    Set.mem_preimage] at h ⊢
  intro v; rw [← h (φ.toEquiv v)]
  exact or_congr ⟨fun ⟨u, huM, huv⟩ ↦ ⟨φ.toEquiv u, huM, φ.map_pos.mp huv⟩,
      fun ⟨w, hwM, hwv⟩ ↦ ⟨φ.toEquiv.symm w, by simpa using hwM, φ.map_pos.mpr (by simpa)⟩⟩
    ⟨fun ⟨u, huM, huv⟩ ↦ ⟨φ.toEquiv u, huM, φ.map_neg.mp huv⟩,
      fun ⟨w, hwM, hwv⟩ ↦ ⟨φ.toEquiv.symm w, by simpa using hwM, φ.map_neg.mpr (by simpa)⟩⟩

/-- Signed-digraph isomorphisms preserve and reflect supported models of `toUnaryProgram ∅`. -/
theorem SignedDigraph.Iso.isSupportedModel_toUnaryProgram_empty_iff {V W : Type*}
    {G : SignedDigraph V} {H : SignedDigraph W} (φ : G.Iso H) (M : Set W) :
    IsSupportedModel (H.toUnaryProgram ∅) M ↔
      IsSupportedModel (G.toUnaryProgram ∅) (φ.toEquiv ⁻¹' M) := by
  refine ⟨φ.isSupportedModel_preimage, fun h ↦ ?_⟩
  have h' := φ.symm.isSupportedModel_preimage h
  have hpre : φ.symm.toEquiv ⁻¹' (φ.toEquiv ⁻¹' M) = M := by
    ext w; simp [SignedDigraph.Iso.symm]
  rwa [hpre] at h'

private lemma toUnaryProgram_depGraph_isolatedSignedCycle (n : ℕ) [NeZero n]
    (signs : Fin n → EdgeSign) :
    (depGraph (isolatedSignedCycleProgram n signs)).toUnaryProgram ∅ =
      isolatedSignedCycleProgram n signs := by
  ext r
  rw [SignedDigraph.mem_toUnaryProgram_iff, isolatedSignedCycleProgram_def]
  simp only [Set.mem_empty_iff_false, false_and, exists_false, false_or, depGraph_pos_adj,
    depGraph_neg_adj, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (⟨u, v, ⟨_, ⟨i, rfl⟩, rfl, hu⟩, rfl⟩ | ⟨u, v, ⟨_, ⟨i, rfl⟩, rfl, hu⟩, rfl⟩)
    · cases hs : signs i
      · rw [hs, EdgeSign.toUnaryRule_pos, NormalRule.posUnary_posBody,
          Set.mem_singleton_iff] at hu
        subst hu; exact ⟨u, by rw [hs]; rfl⟩
      · rw [hs, EdgeSign.toUnaryRule_neg, NormalRule.negUnary_posBody] at hu; exact hu.elim
    · cases hs : signs i
      · rw [hs, EdgeSign.toUnaryRule_pos, NormalRule.posUnary_negBody] at hu; exact hu.elim
      · rw [hs, EdgeSign.toUnaryRule_neg, NormalRule.negUnary_negBody,
          Set.mem_singleton_iff] at hu
        subst hu; exact ⟨u, by rw [hs]; rfl⟩
  · rintro ⟨i, rfl⟩
    cases hs : signs i
    · exact .inl ⟨i, i + 1, ⟨(signs i).toUnaryRule i (i + 1), ⟨i, rfl⟩, by simp, by simp [hs]⟩,
        by simp⟩
    · exact .inr ⟨i, i + 1, ⟨(signs i).toUnaryRule i (i + 1), ⟨i, rfl⟩, by simp, by simp [hs]⟩,
        by simp⟩

/-- Direct instantiation of `exists_external_effective_edge_of_induced_unsatisfiable` on any
chordless odd-negative signed `n`-cycle: if `G.induce S` is isomorphic to the dependency graph of
`isolatedSignedCycleProgram n signs` with an odd number of negative arcs, then every answer set
`M` of `G.toUnaryProgram facts` either has a fact in `S` or admits an external incoming effective
edge from `u ∉ S` into `x ∈ S`. -/
theorem exists_external_effective_edge_of_iso_isolatedOddCycle {V : Type*} {G : SignedDigraph V}
    {S facts M : Set V} {n : ℕ} [NeZero n] {signs : Fin n → EdgeSign}
    (hOdd : Odd (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card)
    (φ : (G.induce S).Iso (depGraph (isolatedSignedCycleProgram n signs)))
    (hAns : IsAnswerSet (G.toUnaryProgram facts) M) :
    (S ∩ facts).Nonempty ∨
      ∃ u ∉ S, ∃ x ∈ S, (G.pos.Adj u x ∧ u ∈ M) ∨ (G.neg.Adj u x ∧ u ∉ M) := by
  refine exists_external_effective_edge_of_induced_unsatisfiable_of_isAnswerSet
    (fun MS hSupp ↦ ?_) hAns
  have hSupp' := (φ.symm.isSupportedModel_toUnaryProgram_empty_iff MS).mp hSupp
  rw [toUnaryProgram_depGraph_isolatedSignedCycle] at hSupp'
  exact not_isSupportedModel_isolatedSignedCycle_of_odd n signs hOdd _ hSupp'

end VirtualNodeCycleBreaking

end Papers.arxiv_2109_08681
