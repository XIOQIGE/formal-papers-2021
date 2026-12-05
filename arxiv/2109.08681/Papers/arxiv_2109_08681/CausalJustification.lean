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

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2109_08681.TopDownIgASP

/-!
# Query Handling, Non-Constrained Program Conversions, and Causal Justification

This module formalizes query-driven ASP execution, non-constrained program conversions, and
well-founded causal justification under standard Lean axioms, corresponding to Fang Li, *Graph
Based Answer Set Programming Solver Systems* (`arXiv:2109.08681v1`):

1. **Query handling and non-constrained program conversions**:
   `ASPProgram.addPositiveQuery` (`isAnswerSet_addPositiveQuery_iff`,
   `braveEntails_iff_addPositiveQuery`), `ASPProgram.addNegativeQuery`
   (`isAnswerSet_addNegativeQuery_iff`), benchmark `queryExampleProgram`
   (`isAnswerSet_queryExampleProgram_iff`,
   `isAnswerSet_queryExampleProgram_addPositiveQuery_p_iff`),
   fact-negation constraints `ASPProgram.addFactConstraints` (`isAnswerSet_addFactConstraints_iff`),
   headless excluded-middle constraints `ASPProgram.addExcludedMiddleConstraints`
   (`isAnswerSet_addExcludedMiddleConstraints_iff`), constraint atom pushforward
   `ConstraintRule.map`, full CNR-DG auxiliary-node gadget `wccExcludedMiddleCNRProgram`
   (`isAnswerSet_wccExcludedMiddleCNRProgram_proj_iff`,
   `existsUnique_isAnswerSet_wccExcludedMiddleCNRProgram_of_isAnswerSet`), and maximum-in-degree
   weakly connected component representative selection `exists_max_inDegree_in_wcc`
   (`maxInDegreeWCCRep`, `isAnswerSet_wccExcludedMiddleCNRProgram_maxInDegree_iff`).
2. **Causal justification**:
   effective outgoing-edge soundness `effectiveSubgraph_target_mem_of_isAnswerSet`, incoming
   effective-edge support `exists_effectiveSubgraph_adj_of_mem_sdiff_facts`, recovery of the
   positive two-cycle unary program `depGraph_posCycleTwo_toUnaryProgram_empty`, insufficiency of
   bare effective-edge target checking on positive cycles
   `effectiveSubgraph_target_mem_not_sufficient_for_isAnswerSet`, well-founded causal justification
   `IsWellFoundedJustification` (`isAnswerSet_iff_wellFoundedJustification`), and graph-level
   justification subdigraphs `isAnswerSet_toUnaryProgram_iff_effectiveSubgraph_wellFounded`.

## Main declarations

- `Papers.arxiv_2109_08681.ASPProgram.addPositiveQuery`,
  `Papers.arxiv_2109_08681.ASPProgram.addNegativeQuery`,
  `Papers.arxiv_2109_08681.isAnswerSet_addPositiveQuery_iff`,
  `Papers.arxiv_2109_08681.braveEntails_iff_addPositiveQuery`,
  `Papers.arxiv_2109_08681.isAnswerSet_addNegativeQuery_iff`
- `Papers.arxiv_2109_08681.queryExampleProgram`,
  `Papers.arxiv_2109_08681.isAnswerSet_queryExampleProgram_iff`,
  `Papers.arxiv_2109_08681.isAnswerSet_queryExampleProgram_addPositiveQuery_p_iff`
- `Papers.arxiv_2109_08681.ASPProgram.addFactConstraints`,
  `Papers.arxiv_2109_08681.isAnswerSet_addFactConstraints_iff`,
  `Papers.arxiv_2109_08681.ASPProgram.addExcludedMiddleConstraints`,
  `Papers.arxiv_2109_08681.isAnswerSet_addExcludedMiddleConstraints_iff`,
  `Papers.arxiv_2109_08681.ConstraintRule.map`
- `Papers.arxiv_2109_08681.wccExcludedMiddleCNRProgram`,
  `Papers.arxiv_2109_08681.isAnswerSet_wccExcludedMiddleCNRProgram_proj_iff`,
  `Papers.arxiv_2109_08681.existsUnique_isAnswerSet_wccExcludedMiddleCNRProgram_of_isAnswerSet`,
  `Papers.arxiv_2109_08681.exists_max_inDegree_in_wcc`,
  `Papers.arxiv_2109_08681.maxInDegreeWCCRep`,
  `Papers.arxiv_2109_08681.isAnswerSet_wccExcludedMiddleCNRProgram_maxInDegree_iff`
- `Papers.arxiv_2109_08681.effectiveSubgraph_target_mem_of_isAnswerSet`,
  `Papers.arxiv_2109_08681.exists_effectiveSubgraph_adj_of_mem_sdiff_facts`,
  `Papers.arxiv_2109_08681.depGraph_posCycleTwo_toUnaryProgram_empty`,
  `Papers.arxiv_2109_08681.effectiveSubgraph_target_mem_not_sufficient_for_isAnswerSet`,
  `Papers.arxiv_2109_08681.IsWellFoundedJustification`,
  `Papers.arxiv_2109_08681.isAnswerSet_iff_wellFoundedJustification`,
  `Papers.arxiv_2109_08681.isAnswerSet_toUnaryProgram_iff_effectiveSubgraph_wellFounded`

## Source correspondence

- `example.tex` (`arXiv:2109.08681v1`):
  - `` (lines 327–338): `ASPProgram.addPositiveQuery`,
    `ASPProgram.addNegativeQuery`, `isAnswerSet_addPositiveQuery_iff`,
    `braveEntails_iff_addPositiveQuery`, `isAnswerSet_addNegativeQuery_iff`, `queryExampleProgram`,
    `isAnswerSet_queryExampleProgram_iff`, `isAnswerSet_queryExampleProgram_addPositiveQuery_p_iff`,
    `ASPProgram.addFactConstraints`, `isAnswerSet_addFactConstraints_iff`,
    `ASPProgram.addExcludedMiddleConstraints`, `isAnswerSet_addExcludedMiddleConstraints_iff`,
    `ConstraintRule.map`, `wccExcludedMiddleCNRProgram`,
    `isAnswerSet_wccExcludedMiddleCNRProgram_proj_iff`,
    `existsUnique_isAnswerSet_wccExcludedMiddleCNRProgram_of_isAnswerSet`,
    `exists_max_inDegree_in_wcc`, `maxInDegreeWCCRep`,
    `isAnswerSet_wccExcludedMiddleCNRProgram_maxInDegree_iff`.
  - `` (lines 342–345):
    `effectiveSubgraph_target_mem_of_isAnswerSet`,
    `exists_effectiveSubgraph_adj_of_mem_sdiff_facts`,
    `depGraph_posCycleTwo_toUnaryProgram_empty`,
    `effectiveSubgraph_target_mem_not_sufficient_for_isAnswerSet`,
    `IsWellFoundedJustification`, `isAnswerSet_iff_wellFoundedJustification`,
    `isAnswerSet_toUnaryProgram_iff_effectiveSubgraph_wellFounded`.

## Formalization Notes

- In `example.tex` (`arXiv:2109.08681v1`,
  ``, lines 344–345), the causal-justification check inspects the
  effective outgoing edges and concludes that if all their ending nodes are `True`, the answer set
  is justified. Checking only whether every effective outgoing edge ends at a `True` node holds in
  every classical and supported model (`isClassicalModel_toUnaryProgram_iff_effectiveEdge`),
  including non-well-founded positive-cycle models such as `Set.univ` on `p :- q. q :- p.`
  (`effectiveSubgraph_target_mem_not_sufficient_for_isAnswerSet`). Answer-set justification
  requires in addition a well-founded causal support relation or spanning justification subdigraph
  (`isAnswerSet_iff_wellFoundedJustification`,
  `isAnswerSet_toUnaryProgram_iff_effectiveSubgraph_wellFounded`).
-/

@[expose] public section
namespace Papers.arxiv_2109_08681

/-! ### Section 1: Query Handling and Non-Constrained Program Conversions -/
section QueriesAndConversions

/-- Append the negated query constraint `:- not q.` (`⟨∅, {q}⟩`) to `prog` to query `q/True`. -/
def ASPProgram.addPositiveQuery {Atom : Type*} (prog : ASPProgram Atom) (q : Atom) :
    ASPProgram Atom :=
  ⟨prog.rules, insert ⟨∅, {q}⟩ prog.constraints⟩

/-- Definitional unfolding of `ASPProgram.addPositiveQuery`. -/
lemma ASPProgram.addPositiveQuery_def {Atom : Type*} (prog : ASPProgram Atom) (q : Atom) :
    prog.addPositiveQuery q = ⟨prog.rules, insert ⟨∅, {q}⟩ prog.constraints⟩ := rfl

/-- Append the constraint `:- q.` (`⟨{q}, ∅⟩`) to `prog` to query `q/False` (`not q`). -/
def ASPProgram.addNegativeQuery {Atom : Type*} (prog : ASPProgram Atom) (q : Atom) :
    ASPProgram Atom :=
  ⟨prog.rules, insert ⟨{q}, ∅⟩ prog.constraints⟩

/-- Definitional unfolding of `ASPProgram.addNegativeQuery`. -/
lemma ASPProgram.addNegativeQuery_def {Atom : Type*} (prog : ASPProgram Atom) (q : Atom) :
    prog.addNegativeQuery q = ⟨prog.rules, insert ⟨{q}, ∅⟩ prog.constraints⟩ := rfl

/-- **Positive Query Soundness & Completeness**: `M` is an answer set of `prog.addPositiveQuery q`
iff `M` is an answer set of `prog` and `q ∈ M`. -/
@[grind =] theorem isAnswerSet_addPositiveQuery_iff {Atom : Type*} (prog : ASPProgram Atom)
    (q : Atom) (M : Set Atom) :
    (prog.addPositiveQuery q).IsAnswerSet M ↔ prog.IsAnswerSet M ∧ q ∈ M := by
  simp only [ASPProgram.isAnswerSet_iff, ASPProgram.addPositiveQuery_def, Set.mem_insert_iff,
    forall_eq_or_imp, ConstraintRule.holdsIn_iff, Set.empty_subset, true_and,
    Set.disjoint_singleton_left, Classical.not_not]
  exact ⟨fun ⟨hAns, hq, hCon⟩ ↦ ⟨⟨hAns, hCon⟩, hq⟩, fun ⟨⟨hAns, hCon⟩, hq⟩ ↦ ⟨hAns, hq, hCon⟩⟩

/-- **Brave Entailment Reduction**: `q` belongs to at least one answer set of `prog` iff
`prog.addPositiveQuery q` is satisfiable. -/
theorem braveEntails_iff_addPositiveQuery {Atom : Type*} (prog : ASPProgram Atom) (q : Atom) :
    (∃ M, prog.IsAnswerSet M ∧ q ∈ M) ↔ ∃ M, (prog.addPositiveQuery q).IsAnswerSet M :=
  exists_congr fun M ↦ (isAnswerSet_addPositiveQuery_iff prog q M).symm

/-- **Negative Query Soundness & Completeness**: `M` is an answer set of `prog.addNegativeQuery q`
iff `M` is an answer set of `prog` and `q ∉ M`. -/
@[grind =] theorem isAnswerSet_addNegativeQuery_iff {Atom : Type*} (prog : ASPProgram Atom)
    (q : Atom) (M : Set Atom) :
    (prog.addNegativeQuery q).IsAnswerSet M ↔ prog.IsAnswerSet M ∧ q ∉ M := by
  have hdisj : Disjoint (∅ : Set Atom) M := Set.disjoint_left.mpr fun _ h ↦ h.elim
  simp only [ASPProgram.isAnswerSet_iff, ASPProgram.addNegativeQuery_def, Set.mem_insert_iff,
    forall_eq_or_imp, ConstraintRule.holdsIn_iff, Set.singleton_subset_iff, hdisj, and_true]
  exact ⟨fun ⟨hAns, hq, hCon⟩ ↦ ⟨⟨hAns, hCon⟩, hq⟩, fun ⟨⟨hAns, hCon⟩, hq⟩ ↦ ⟨hAns, hq, hCon⟩⟩

/-- Benchmark query program `p :- not q. q :- not p. :- p, q.` over `TwoAtom`. -/
def queryExampleProgram : ASPProgram TwoAtom where
  rules := {NormalRule.negUnary TwoAtom.q TwoAtom.p, NormalRule.negUnary TwoAtom.p TwoAtom.q}
  constraints := {⟨{TwoAtom.p, TwoAtom.q}, ∅⟩}

/-- `queryExampleProgram` (`p :- not q. q :- not p. :- p, q.`) has exact answer sets `{.p}` and
`{.q}`. -/
theorem isAnswerSet_queryExampleProgram_iff (M : Set TwoAtom) :
    queryExampleProgram.IsAnswerSet M ↔ M = {TwoAtom.p} ∨ M = {TwoAtom.q} := by
  have hTight : IsTight queryExampleProgram.rules := by
    refine WellFounded.intro fun a ↦ Acc.intro a fun b hba ↦ ?_
    rcases (depGraph_pos_adj _ b a).mp hba with ⟨r, (rfl | hr2), -, hb⟩
    · cases hb
    · rcases Set.mem_singleton_iff.mp hr2 with rfl; cases hb
  rw [ASPProgram.isAnswerSet_iff, isAnswerSet_iff_isSupportedModel_of_isTight hTight,
    isSupportedModel_iff]
  constructor
  · rintro ⟨hsupp, -⟩
    have hpq : TwoAtom.p ∈ M ↔ TwoAtom.q ∉ M := by
      rw [← hsupp TwoAtom.p]; constructor
      · rintro ⟨r, (rfl | hr2), hhead, hbody⟩
        · exact (NormalRule.satisfiesBody_negUnary TwoAtom.q TwoAtom.p M).mp hbody
        · rcases Set.mem_singleton_iff.mp hr2 with rfl; cases hhead
      · exact fun hnq ↦ ⟨NormalRule.negUnary TwoAtom.q TwoAtom.p, .inl rfl, rfl,
          (NormalRule.satisfiesBody_negUnary TwoAtom.q TwoAtom.p M).mpr hnq⟩
    have hqp : TwoAtom.q ∈ M ↔ TwoAtom.p ∉ M := by
      rw [← hsupp TwoAtom.q]; constructor
      · rintro ⟨r, (rfl | hr2), hhead, hbody⟩
        · cases hhead
        · rcases Set.mem_singleton_iff.mp hr2 with rfl
          exact (NormalRule.satisfiesBody_negUnary TwoAtom.p TwoAtom.q M).mp hbody
      · exact fun hnp ↦ ⟨NormalRule.negUnary TwoAtom.p TwoAtom.q, .inr (Set.mem_singleton _), rfl,
          (NormalRule.satisfiesBody_negUnary TwoAtom.p TwoAtom.q M).mpr hnp⟩
    by_cases hp : TwoAtom.p ∈ M
    · left; have hnq := hpq.mp hp; ext x; cases x <;> simp [hp, hnq]
    · right; have hq := hqp.mpr hp; ext x; cases x <;> simp [hp, hq]
  · rintro (rfl | rfl)
    · refine ⟨fun a ↦ ?_, fun c hc ↦ ?_⟩
      · cases a
        · simp only [Set.mem_singleton_iff, iff_true]
          exact ⟨NormalRule.negUnary TwoAtom.q TwoAtom.p, .inl rfl, rfl,
            (NormalRule.satisfiesBody_negUnary TwoAtom.q TwoAtom.p _).mpr (by simp)⟩
        · refine ⟨?_, fun h ↦ by simp at h⟩
          rintro ⟨r, (rfl | hr2), hhead, hbody⟩
          · cases hhead
          · rcases Set.mem_singleton_iff.mp hr2 with rfl
            exact ((NormalRule.satisfiesBody_negUnary TwoAtom.p TwoAtom.q _).mp hbody
              (by simp)).elim
      · rcases Set.mem_singleton_iff.mp hc with rfl
        rw [ConstraintRule.holdsIn_iff]; rintro ⟨hsub, -⟩
        have hq : TwoAtom.q ∈ ({TwoAtom.p} : Set TwoAtom) :=
          hsub (.inr (Set.mem_singleton TwoAtom.q))
        simp at hq
    · refine ⟨fun a ↦ ?_, fun c hc ↦ ?_⟩
      · cases a
        · refine ⟨?_, fun h ↦ by simp at h⟩
          rintro ⟨r, (rfl | hr2), hhead, hbody⟩
          · exact ((NormalRule.satisfiesBody_negUnary TwoAtom.q TwoAtom.p _).mp hbody
              (by simp)).elim
          · rcases Set.mem_singleton_iff.mp hr2 with rfl; cases hhead
        · simp only [Set.mem_singleton_iff, iff_true]
          exact ⟨NormalRule.negUnary TwoAtom.p TwoAtom.q, .inr (Set.mem_singleton _), rfl,
            (NormalRule.satisfiesBody_negUnary TwoAtom.p TwoAtom.q _).mpr (by simp)⟩
      · rcases Set.mem_singleton_iff.mp hc with rfl
        rw [ConstraintRule.holdsIn_iff]; rintro ⟨hsub, -⟩
        have hp : TwoAtom.p ∈ ({TwoAtom.q} : Set TwoAtom) := hsub (.inl rfl)
        simp at hp

/-- Querying `.p` on `queryExampleProgram` yields `{.p}` as the unique answer set. -/
theorem isAnswerSet_queryExampleProgram_addPositiveQuery_p_iff (M : Set TwoAtom) :
    (queryExampleProgram.addPositiveQuery TwoAtom.p).IsAnswerSet M ↔ M = {TwoAtom.p} := by
  rw [isAnswerSet_addPositiveQuery_iff, isAnswerSet_queryExampleProgram_iff]
  refine ⟨?_, fun h ↦ by subst h; simp⟩
  rintro ⟨rfl | rfl, hp⟩
  · rfl
  · simp at hp

/-- Convert default facts of `prog` into headless constraints by adding `:- not f.` for every
`NormalRule.fact f ∈ prog.rules`. -/
def ASPProgram.addFactConstraints {Atom : Type*} (prog : ASPProgram Atom) : ASPProgram Atom :=
  ⟨prog.rules, prog.constraints ∪ { c | ∃ f, NormalRule.fact f ∈ prog.rules ∧ c = ⟨∅, {f}⟩ }⟩

/-- Definitional unfolding of `ASPProgram.addFactConstraints`. -/
lemma ASPProgram.addFactConstraints_def {Atom : Type*} (prog : ASPProgram Atom) :
    prog.addFactConstraints =
      ⟨prog.rules,
        prog.constraints ∪ { c | ∃ f, NormalRule.fact f ∈ prog.rules ∧ c = ⟨∅, {f}⟩ }⟩ := rfl

/-- **Fact-Constraint Equivalence**: adding `:- not f.` for every fact `f` in `prog.rules` preserves
answer sets identically. -/
@[grind =] theorem isAnswerSet_addFactConstraints_iff {Atom : Type*}
    (prog : ASPProgram Atom) (M : Set Atom) :
    prog.addFactConstraints.IsAnswerSet M ↔ prog.IsAnswerSet M := by
  simp only [ASPProgram.isAnswerSet_iff, ASPProgram.addFactConstraints_def, Set.mem_union]
  refine ⟨fun ⟨hAns, hCon⟩ ↦ ⟨hAns, fun c hc ↦ hCon c (.inl hc)⟩,
    fun ⟨hAns, hCon⟩ ↦ ⟨hAns, fun c hc ↦ ?_⟩⟩
  rcases hc with hc | ⟨f, hf, rfl⟩
  · exact hCon c hc
  · rw [ConstraintRule.holdsIn_iff]; rintro ⟨-, hdisj⟩
    exact Set.disjoint_singleton_left.mp hdisj (mem_of_fact_mem_of_isAnswerSet hf hAns)

/-- Add excluded-middle headless constraints `:- x, not x.` (`⟨{x}, {x}⟩`) for all `x ∈ S`. -/
def ASPProgram.addExcludedMiddleConstraints {Atom : Type*} (prog : ASPProgram Atom)
    (S : Set Atom) : ASPProgram Atom :=
  ⟨prog.rules, prog.constraints ∪ (fun x ↦ (⟨{x}, {x}⟩ : ConstraintRule Atom)) '' S⟩

/-- Definitional unfolding of `ASPProgram.addExcludedMiddleConstraints`. -/
lemma ASPProgram.addExcludedMiddleConstraints_def {Atom : Type*} (prog : ASPProgram Atom)
    (S : Set Atom) :
    prog.addExcludedMiddleConstraints S =
      ⟨prog.rules, prog.constraints ∪ (fun x ↦ (⟨{x}, {x}⟩ : ConstraintRule Atom)) '' S⟩ := rfl

/-- Adding excluded-middle headless constraints `:- x, not x.` for any `S : Set Atom` preserves
answer sets identically. -/
@[grind =] theorem isAnswerSet_addExcludedMiddleConstraints_iff {Atom : Type*}
    (prog : ASPProgram Atom) (S : Set Atom) (M : Set Atom) :
    (prog.addExcludedMiddleConstraints S).IsAnswerSet M ↔ prog.IsAnswerSet M := by
  simp only [ASPProgram.isAnswerSet_iff, ASPProgram.addExcludedMiddleConstraints_def, Set.mem_union,
    Set.mem_image]
  refine ⟨fun ⟨hAns, hCon⟩ ↦ ⟨hAns, fun c hc ↦ hCon c (.inl hc)⟩,
    fun ⟨hAns, hCon⟩ ↦ ⟨hAns, fun c hc ↦ ?_⟩⟩
  rcases hc with hc | ⟨x, -, rfl⟩
  · exact hCon c hc
  · rw [ConstraintRule.holdsIn_iff]; rintro ⟨hpos, hdisj⟩
    exact Set.disjoint_singleton_left.mp hdisj (Set.singleton_subset_iff.mp hpos)

/-- Push a headless integrity constraint forward along a map on atoms. -/
def ConstraintRule.map {Atom Atom' : Type*} (f : Atom → Atom') (c : ConstraintRule Atom) :
    ConstraintRule Atom' :=
  ⟨f '' c.posBody, f '' c.negBody⟩

/-- Full CNR-DG auxiliary-node excluded-middle gadget on `Atom ⊕ ι`: lifts `prog` along `Sum.inl`
and adds for each `i : ι` a fresh node `.inr i` with unary rules `(.inr i) :- (.inl (rep i)).` and
`(.inr i) :- not (.inl (rep i)).` together with the headless constraint `:- not (.inr i).`. -/
def wccExcludedMiddleCNRProgram {Atom ι : Type*} (prog : ASPProgram Atom) (rep : ι → Atom) :
    ASPProgram (Atom ⊕ ι) where
  rules := (NormalRule.map Sum.inl '' prog.rules) ∪
    { r | ∃ i : ι, r = NormalRule.posUnary (.inl (rep i)) (.inr i) ∨
                   r = NormalRule.negUnary (.inl (rep i)) (.inr i) }
  constraints := (ConstraintRule.map Sum.inl '' prog.constraints) ∪
    { c | ∃ i : ι, c = ⟨∅, {.inr i}⟩ }

/-- Definitional unfolding of `wccExcludedMiddleCNRProgram`. -/
lemma wccExcludedMiddleCNRProgram_def {Atom ι : Type*} (prog : ASPProgram Atom) (rep : ι → Atom) :
    wccExcludedMiddleCNRProgram prog rep =
      { rules := (NormalRule.map Sum.inl '' prog.rules) ∪
          { r | ∃ i : ι, r = NormalRule.posUnary (.inl (rep i)) (.inr i) ∨
                         r = NormalRule.negUnary (.inl (rep i)) (.inr i) }
        constraints := (ConstraintRule.map Sum.inl '' prog.constraints) ∪
          { c | ∃ i : ι, c = ⟨∅, {.inr i}⟩ } } := rfl

private lemma inl_mem_reduct_wccGadget_iff {Atom ι : Type*} (prog : ASPProgram Atom)
    (rep : ι → Atom) (M' X' : Set (Atom ⊕ ι)) (a : Atom) :
    Sum.inl a ∈ reductConsequence (wccExcludedMiddleCNRProgram prog rep).rules M' X' ↔
      a ∈ reductConsequence prog.rules (Sum.inl ⁻¹' M') (Sum.inl ⁻¹' X') := by
  simp only [mem_reductConsequence_iff, wccExcludedMiddleCNRProgram_def, Set.mem_union,
    Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, (⟨r, hr, rfl⟩ | ⟨i, rfl | rfl⟩), hhead, hpos, hneg⟩
    · change Sum.inl r.head = Sum.inl a at hhead
      injection hhead with hEq; subst hEq
      have hp : r.posBody ⊆ Sum.inl ⁻¹' X' := Set.image_subset_iff.mp hpos
      have hn : Disjoint r.negBody (Sum.inl ⁻¹' M') :=
        Set.disjoint_left.mpr fun x hx hxM ↦ Set.disjoint_left.mp hneg ⟨x, hx, rfl⟩ hxM
      exact ⟨r, hr, rfl, hp, hn⟩
    · nomatch hhead
    · nomatch hhead
  · rintro ⟨r, hr, rfl, hpos, hneg⟩
    refine ⟨r.map Sum.inl, .inl ⟨r, hr, rfl⟩, rfl, Set.image_subset_iff.mpr hpos, ?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxM
    exact Set.disjoint_left.mp hneg hx hxM

private lemma inr_mem_reduct_wccGadget_iff {Atom ι : Type*} (prog : ASPProgram Atom)
    (rep : ι → Atom) (M' X' : Set (Atom ⊕ ι)) (i : ι) :
    Sum.inr i ∈ reductConsequence (wccExcludedMiddleCNRProgram prog rep).rules M' X' ↔
      rep i ∈ Sum.inl ⁻¹' X' ∨ rep i ∉ Sum.inl ⁻¹' M' := by
  simp only [mem_reductConsequence_iff, wccExcludedMiddleCNRProgram_def, Set.mem_union,
    Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, (⟨r, -, rfl⟩ | ⟨j, rfl | rfl⟩), hhead, hpos, hneg⟩
    · nomatch hhead
    · change Sum.inr j = Sum.inr i at hhead
      injection hhead with hEq; subst hEq
      have hp : Sum.inl (rep j) ∈ X' := Set.singleton_subset_iff.mp hpos
      exact .inl hp
    · change Sum.inr j = Sum.inr i at hhead
      injection hhead with hEq; subst hEq
      have hn : Sum.inl (rep j) ∉ M' := Set.disjoint_singleton_left.mp hneg
      exact .inr hn
  · rintro (hX | hM)
    · exact ⟨NormalRule.posUnary (.inl (rep i)) (.inr i), .inr ⟨i, .inl rfl⟩, rfl,
        Set.singleton_subset_iff.mpr hX, Set.disjoint_left.mpr fun _ h ↦ h.elim⟩
    · exact ⟨NormalRule.negUnary (.inl (rep i)) (.inr i), .inr ⟨i, .inr rfl⟩, rfl,
        Set.empty_subset X', Set.disjoint_singleton_left.mpr hM⟩

private lemma leastReductModel_wccGadget_eq {Atom ι : Type*} (prog : ASPProgram Atom)
    (rep : ι → Atom) (M' : Set (Atom ⊕ ι)) :
    leastReductModel (wccExcludedMiddleCNRProgram prog rep).rules M' =
      { x | match x with
            | .inl a => a ∈ leastReductModel prog.rules (Sum.inl ⁻¹' M')
            | .inr i => rep i ∈ leastReductModel prog.rules (Sum.inl ⁻¹' M') ∨
                        rep i ∉ Sum.inl ⁻¹' M' } := by
  let L₀ := leastReductModel prog.rules (Sum.inl ⁻¹' M')
  let L' : Set (Atom ⊕ ι) :=
    { x | match x with | .inl a => a ∈ L₀ | .inr i => rep i ∈ L₀ ∨ rep i ∉ Sum.inl ⁻¹' M' }
  have hpreL' : reductConsequence (wccExcludedMiddleCNRProgram prog rep).rules M' L' ⊆ L' := by
    rintro (a | i) hx
    · rw [inl_mem_reduct_wccGadget_iff] at hx
      have hEq : Sum.inl ⁻¹' L' = L₀ := rfl
      rw [hEq, reductConsequence_leastReductModel] at hx; exact hx
    · rw [inr_mem_reduct_wccGadget_iff] at hx; exact hx
  refine Set.Subset.antisymm (leastReductModel_le hpreL') ?_
  have hsub₀ : L₀ ⊆ Sum.inl ⁻¹'
      leastReductModel (wccExcludedMiddleCNRProgram prog rep).rules M' := by
    refine leastReductModel_le fun a ha ↦ ?_
    rw [← inl_mem_reduct_wccGadget_iff prog rep M'] at ha
    exact (reductConsequence_leastReductModel _ _).le ha
  rintro (a | i) hx
  · exact hsub₀ hx
  · rw [← reductConsequence_leastReductModel, inr_mem_reduct_wccGadget_iff]
    exact hx.elim (fun hL ↦ .inl (hsub₀ hL)) .inr

private lemma isAnswerSet_wccGadget_iff {Atom ι : Type*} (prog : ASPProgram Atom)
    (rep : ι → Atom) (M' : Set (Atom ⊕ ι)) :
    (wccExcludedMiddleCNRProgram prog rep).IsAnswerSet M' ↔
      prog.IsAnswerSet (Sum.inl ⁻¹' M') ∧ ∀ i : ι, Sum.inr i ∈ M' := by
  rw [ASPProgram.isAnswerSet_iff, ASPProgram.isAnswerSet_iff, isAnswerSet_iff, isAnswerSet_iff,
    leastReductModel_wccGadget_eq]
  constructor
  · rintro ⟨hEq, hCon⟩
    have hinl : leastReductModel prog.rules (Sum.inl ⁻¹' M') = Sum.inl ⁻¹' M' := by
      ext a; exact Set.ext_iff.mp hEq (.inl a)
    have hinr : ∀ i : ι, Sum.inr i ∈ M' := by
      intro i
      have hiff := Set.ext_iff.mp hEq (.inr i)
      change (rep i ∈ leastReductModel prog.rules (Sum.inl ⁻¹' M') ∨
        rep i ∉ Sum.inl ⁻¹' M') ↔ Sum.inr i ∈ M' at hiff
      rw [hinl] at hiff
      exact hiff.mp (Classical.em _)
    refine ⟨⟨hinl, fun c hc ⟨hp, hn⟩ ↦ hCon (c.map Sum.inl) (.inl ⟨c, hc, rfl⟩)
      ⟨Set.image_subset_iff.mpr hp, ?_⟩⟩, hinr⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxM
    exact Set.disjoint_left.mp hn hx hxM
  · rintro ⟨⟨hinl, hCon⟩, hinr⟩
    refine ⟨?_, ?_⟩
    · ext (a | i)
      · exact Set.ext_iff.mp hinl a
      · change (rep i ∈ leastReductModel prog.rules (Sum.inl ⁻¹' M') ∨
          rep i ∉ Sum.inl ⁻¹' M') ↔ Sum.inr i ∈ M'
        rw [hinl]
        exact iff_of_true (Classical.em _) (hinr i)
    · rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · rw [ConstraintRule.holdsIn_iff]; rintro ⟨hp, hn⟩
        exact hCon c hc ⟨Set.image_subset_iff.mp hp,
          Set.disjoint_left.mpr fun x hx hxM ↦ Set.disjoint_left.mp hn ⟨x, hx, rfl⟩ hxM⟩
      · rw [ConstraintRule.holdsIn_iff]; rintro ⟨-, hn⟩
        exact Set.disjoint_singleton_left.mp hn (hinr i)

/-- **Unconditional Soundness & Completeness of `wccExcludedMiddleCNRProgram`**: for every ASP
program `prog` and representative family `rep : ι → Atom`, `M` is an answer set of `prog` iff `M`
is the `Sum.inl` preimage of an answer set of `wccExcludedMiddleCNRProgram prog rep`. -/
theorem isAnswerSet_wccExcludedMiddleCNRProgram_proj_iff {Atom ι : Type*}
    (prog : ASPProgram Atom) (rep : ι → Atom) (M : Set Atom) :
    (∃ M' : Set (Atom ⊕ ι), (wccExcludedMiddleCNRProgram prog rep).IsAnswerSet M' ∧
      Sum.inl ⁻¹' M' = M) ↔ prog.IsAnswerSet M := by
  constructor
  · rintro ⟨M', hM', rfl⟩; exact ((isAnswerSet_wccGadget_iff prog rep M').mp hM').1
  · intro hM
    let M' : Set (Atom ⊕ ι) := { x | match x with | .inl a => a ∈ M | .inr _ => True }
    exact ⟨M', (isAnswerSet_wccGadget_iff prog rep M').mpr ⟨hM, fun _ ↦ trivial⟩, rfl⟩

/-- Every answer set `M` of `prog` lifts to a unique answer set `M'` of
`wccExcludedMiddleCNRProgram prog rep` with `Sum.inl ⁻¹' M' = M`. -/
theorem existsUnique_isAnswerSet_wccExcludedMiddleCNRProgram_of_isAnswerSet {Atom ι : Type*}
    (prog : ASPProgram Atom) (rep : ι → Atom) {M : Set Atom} (hM : prog.IsAnswerSet M) :
    ∃! M' : Set (Atom ⊕ ι), (wccExcludedMiddleCNRProgram prog rep).IsAnswerSet M' ∧
      Sum.inl ⁻¹' M' = M := by
  let M₀ : Set (Atom ⊕ ι) := { x | match x with | .inl a => a ∈ M | .inr _ => True }
  refine ⟨M₀, ⟨(isAnswerSet_wccGadget_iff prog rep M₀).mpr ⟨hM, fun _ ↦ trivial⟩, rfl⟩, ?_⟩
  rintro M' ⟨hM', hpre⟩
  have hinr := ((isAnswerSet_wccGadget_iff prog rep M').mp hM').2
  ext (a | i)
  · exact Set.ext_iff.mp hpre a
  · exact iff_of_true (hinr i) trivial

/-- **Admissibility of Maximum-In-Degree WCC Representative Selection**: on any finite digraph `D`,
every weakly connected component `W : D.WCC` contains a vertex attaining the maximum in-degree
`D.inDegree` across `W.finset`. -/
theorem exists_max_inDegree_in_wcc {V : Type*} [Fintype V] (D : Digraph V) (W : D.WCC) :
    ∃ v ∈ W.finset, ∀ u ∈ W.finset, D.inDegree u ≤ D.inDegree v :=
  Finset.exists_max_image W.finset D.inDegree W.finset_nonempty

/-- Canonical maximum-in-degree representative in each weakly connected component `W : D.WCC`. -/
noncomputable def maxInDegreeWCCRep {V : Type*} [Fintype V] (D : Digraph V) (W : D.WCC) : V :=
  (exists_max_inDegree_in_wcc D W).choose

/-- `maxInDegreeWCCRep D W` belongs to `W.finset`. -/
theorem maxInDegreeWCCRep_mem_finset {V : Type*} [Fintype V] (D : Digraph V) (W : D.WCC) :
    maxInDegreeWCCRep D W ∈ W.finset :=
  (exists_max_inDegree_in_wcc D W).choose_spec.1

/-- `maxInDegreeWCCRep D W` maximizes `D.inDegree` over all `u ∈ W.finset`. -/
theorem inDegree_le_maxInDegreeWCCRep {V : Type*} [Fintype V] (D : Digraph V) (W : D.WCC)
    {u : V} (hu : u ∈ W.finset) : D.inDegree u ≤ D.inDegree (maxInDegreeWCCRep D W) :=
  (exists_max_inDegree_in_wcc D W).choose_spec.2 u hu

/-- Connecting the maximum-in-degree WCC representative of `(depGraph prog.rules).unionDigraph` via
`wccExcludedMiddleCNRProgram` preserves `prog.IsAnswerSet` identically. -/
theorem isAnswerSet_wccExcludedMiddleCNRProgram_maxInDegree_iff {Atom : Type*} [Fintype Atom]
    (prog : ASPProgram Atom) (M : Set Atom) :
    (∃ M', (wccExcludedMiddleCNRProgram prog
        (maxInDegreeWCCRep (depGraph prog.rules).unionDigraph)).IsAnswerSet M' ∧
      Sum.inl ⁻¹' M' = M) ↔ prog.IsAnswerSet M :=
  isAnswerSet_wccExcludedMiddleCNRProgram_proj_iff prog _ M

end QueriesAndConversions

/-! ### Section 2: Causal Justification -/
section CausalJustification

/-- **Effective Outgoing-Edge Soundness**: for every answer set `M` of `G.toUnaryProgram facts`,
every effective outgoing edge `(u, v)` (`(effectiveSubgraph G M).Adj u v`) ends at a `True` node
`v ∈ M`. -/
theorem effectiveSubgraph_target_mem_of_isAnswerSet {V : Type*} {G : SignedDigraph V}
    {facts M : Set V} (hM : IsAnswerSet (G.toUnaryProgram facts) M) {u v : V}
    (h : (effectiveSubgraph G M).Adj u v) : v ∈ M :=
  ((isClassicalModel_toUnaryProgram_iff_effectiveEdge G facts M).mp hM.isClassicalModel).2 u v h

/-- **Incoming Effective-Edge Support**: for every answer set `M` of `G.toUnaryProgram facts`,
every derived atom `v ∈ M \ facts` has at least one incoming effective edge in
`effectiveSubgraph G M`. -/
theorem exists_effectiveSubgraph_adj_of_mem_sdiff_facts {V : Type*} {G : SignedDigraph V}
    {facts M : Set V} (hM : IsAnswerSet (G.toUnaryProgram facts) M) {v : V}
    (hv : v ∈ M \ facts) : ∃ u : V, (effectiveSubgraph G M).Adj u v := by
  rcases ((isSupportedModel_toUnaryProgram_iff_conj_disj G facts M).mp hM.isSupportedModel).2
      v hv.1 with hvf | ⟨u, heff⟩
  · exact (hv.2 hvf).elim
  · exact ⟨u, heff⟩

/-- `(depGraph (Set.range posCycleTwoIndexed)).toUnaryProgram ∅` recovers
`Set.range posCycleTwoIndexed`. -/
theorem depGraph_posCycleTwo_toUnaryProgram_empty :
    (depGraph (Set.range posCycleTwoIndexed)).toUnaryProgram ∅ =
      Set.range posCycleTwoIndexed := by
  have h0 : posCycleTwoIndexed 0 = NormalRule.posUnary TwoAtom.q TwoAtom.p := rfl
  have h1 : posCycleTwoIndexed 1 = NormalRule.posUnary TwoAtom.p TwoAtom.q := rfl
  ext r
  rw [SignedDigraph.mem_toUnaryProgram_iff]
  simp only [Set.mem_empty_iff_false, false_and, exists_false, false_or]
  constructor
  · rintro (⟨u, v, ⟨_, ⟨i, rfl⟩, rfl, hu⟩, rfl⟩ | ⟨u, v, ⟨_, ⟨i, rfl⟩, rfl, hu⟩, rfl⟩)
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [h0] at hu ⊢; rcases Set.mem_singleton_iff.mp hu with rfl; exact ⟨0, h0.symm⟩
      · rw [h1] at hu ⊢; rcases Set.mem_singleton_iff.mp hu with rfl; exact ⟨1, h1.symm⟩
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [h0] at hu; cases hu
      · rw [h1] at hu; cases hu
  · rintro ⟨i, rfl⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact .inl ⟨TwoAtom.q, TwoAtom.p, ⟨posCycleTwoIndexed 0, ⟨0, rfl⟩, by rw [h0]; rfl,
        by rw [h0]; exact Set.mem_singleton TwoAtom.q⟩, h0⟩
    · exact .inl ⟨TwoAtom.p, TwoAtom.q, ⟨posCycleTwoIndexed 1, ⟨1, rfl⟩, by rw [h1]; rfl,
        by rw [h1]; exact Set.mem_singleton TwoAtom.p⟩, h1⟩

/-- Checking only that every effective outgoing edge ends in `M` (and even that every `v ∈ M` has an
incoming effective edge) characterizes classical/supported propagation rather than answer-set
well-foundedness, witnessed on `posCycleTwoIndexed` at `M = Set.univ`. -/
theorem effectiveSubgraph_target_mem_not_sufficient_for_isAnswerSet :
    (∀ u v, (effectiveSubgraph (depGraph (Set.range posCycleTwoIndexed)) Set.univ).Adj u v →
        v ∈ (Set.univ : Set TwoAtom)) ∧
      (∀ v ∈ (Set.univ : Set TwoAtom),
        ∃ u, (effectiveSubgraph (depGraph (Set.range posCycleTwoIndexed)) Set.univ).Adj u v) ∧
      ¬ IsAnswerSet
        ((depGraph (Set.range posCycleTwoIndexed)).toUnaryProgram ∅) Set.univ := by
  rcases isSupportedModel_posCycleTwo_univ_and_not_isAnswerSet with ⟨-, hsupp, hnotAns⟩
  rw [depGraph_posCycleTwo_toUnaryProgram_empty]
  have hsupp' : IsSupportedModel
      ((depGraph (Set.range posCycleTwoIndexed)).toUnaryProgram ∅) Set.univ := by
    rwa [depGraph_posCycleTwo_toUnaryProgram_empty]
  refine ⟨fun _ v _ ↦ Set.mem_univ v, fun v hv ↦ ?_, hnotAns⟩
  rcases ((isSupportedModel_toUnaryProgram_iff_conj_disj _ ∅ Set.univ).mp hsupp').2 v hv with
    hvf | ⟨u, heff⟩
  · cases hvf
  · exact ⟨u, heff⟩

/-- Well-founded causal justification for an interpretation `M` of a normal program `P`: there
exists a well-founded strict support relation `rel` on `Atom` such that every `a ∈ M` is supported
by some rule `r ∈ P` with `r.head = a`, `r.SatisfiesBody M`, and `∀ b ∈ r.posBody, rel b a`. -/
def IsWellFoundedJustification {Atom : Type*} (P : Set (NormalRule Atom)) (M : Set Atom) : Prop :=
  ∃ rel : Atom → Atom → Prop, WellFounded rel ∧
    ∀ a ∈ M, ∃ r ∈ P, r.head = a ∧ r.SatisfiesBody M ∧ ∀ b ∈ r.posBody, rel b a

/-- Definitional unfolding of `IsWellFoundedJustification`. -/
lemma isWellFoundedJustification_def {Atom : Type*} (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsWellFoundedJustification P M =
      ∃ rel : Atom → Atom → Prop, WellFounded rel ∧
        ∀ a ∈ M, ∃ r ∈ P, r.head = a ∧ r.SatisfiesBody M ∧ ∀ b ∈ r.posBody, rel b a := rfl

/-- Unfolding equivalence for `IsWellFoundedJustification`. -/
@[simp, grind =] theorem isWellFoundedJustification_iff {Atom : Type*} (P : Set (NormalRule Atom))
    (M : Set Atom) :
    IsWellFoundedJustification P M ↔
      ∃ rel : Atom → Atom → Prop, WellFounded rel ∧
        ∀ a ∈ M, ∃ r ∈ P, r.head = a ∧ r.SatisfiesBody M ∧ ∀ b ∈ r.posBody, rel b a := .rfl

@[ext] private structure JustificationTower (Atom : Type*) where
  carrier : Set Atom
  rel : Atom → Atom → Prop
  supp : ∀ ⦃x y : Atom⦄, rel x y → x ∈ carrier ∧ y ∈ carrier

private instance instPartialOrderJustificationTower {Atom : Type*} :
    PartialOrder (JustificationTower Atom) where
  le t₁ t₂ := t₁.carrier ⊆ t₂.carrier ∧ (∀ x y, t₁.rel x y → t₂.rel x y) ∧
    (∀ x y, y ∈ t₁.carrier → t₂.rel x y → x ∈ t₁.carrier ∧ t₁.rel x y)
  le_refl t := ⟨Set.Subset.rfl, fun _ _ h ↦ h, fun _ _ _ h ↦ ⟨(t.supp h).1, h⟩⟩
  le_trans t₁ t₂ t₃ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, fun x y h ↦ h₂₃.2.1 x y (h₁₂.2.1 x y h),
    fun x y hy₁ h₃ ↦ h₁₂.2.2 x y hy₁ (h₂₃.2.2 x y (h₁₂.1 hy₁) h₃).2⟩
  le_antisymm t₁ t₂ h₁₂ h₂₁ := JustificationTower.ext
    (Set.Subset.antisymm h₁₂.1 h₂₁.1)
    (funext₂ fun x y ↦ propext ⟨h₁₂.2.1 x y, h₂₁.2.1 x y⟩)

private def IsGoodTower {Atom : Type*} (P : Set (NormalRule Atom)) (M : Set Atom)
    (t : JustificationTower Atom) : Prop :=
  t.carrier ⊆ M ∧ WellFounded t.rel ∧
    ∀ a ∈ t.carrier, ∃ r ∈ P, r.head = a ∧ r.posBody ⊆ t.carrier ∧ Disjoint r.negBody M ∧
      ∀ b ∈ r.posBody, t.rel b a

private lemma acc_of_le_tower {Atom : Type*} {t₁ t₂ : JustificationTower Atom}
    (hle : t₁ ≤ t₂) (hwf₁ : WellFounded t₁.rel) {u : Atom} (hu : u ∈ t₁.carrier) :
    Acc t₂.rel u := by
  induction u using hwf₁.induction with
  | h u ih =>
    refine Acc.intro u fun x hxu ↦ ?_
    rcases hle.2.2 x u hu hxu with ⟨hx₁, hrel₁⟩
    exact ih x hrel₁ hx₁

/-- **Well-Founded Causal Justification Theorem**: `M` is an answer set of `P` if and only if `M`
is a classical model of `P` and admits a well-founded causal justification. -/
theorem isAnswerSet_iff_wellFoundedJustification {Atom : Type*} (P : Set (NormalRule Atom))
    (M : Set Atom) :
    IsAnswerSet P M ↔ IsClassicalModel P M ∧ IsWellFoundedJustification P M := by
  constructor
  · intro hAns
    refine ⟨hAns.isClassicalModel, ?_⟩
    let S : Set (JustificationTower Atom) := { t | IsGoodTower P M t }
    let botT : JustificationTower Atom := ⟨∅, fun _ _ ↦ False, fun _ _ h ↦ h.elim⟩
    have hbot : botT ∈ S := ⟨Set.empty_subset M,
      WellFounded.intro fun a ↦ Acc.intro a fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
    have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
      intro c hcS hch _ _
      let ub : JustificationTower Atom :=
        { carrier := ⋃ t ∈ c, t.carrier
          rel := fun x y ↦ ∃ t ∈ c, t.rel x y
          supp := fun x y ⟨t, htc, hxy⟩ ↦
            ⟨Set.mem_iUnion₂.mpr ⟨t, htc, (t.supp hxy).1⟩,
             Set.mem_iUnion₂.mpr ⟨t, htc, (t.supp hxy).2⟩⟩ }
      have hub_le : ∀ z ∈ c, z ≤ ub := by
        intro z hzc
        refine ⟨Set.subset_biUnion_of_mem hzc, fun x y h ↦ ⟨z, hzc, h⟩, fun x y hyz ⟨w, hwc, hw⟩ ↦
          ?_⟩
        rcases hch.total hzc hwc with hzw | hwz
        · exact hzw.2.2 x y hyz hw
        · exact ⟨hwz.1 (w.supp hw).1, hwz.2.1 x y hw⟩
      refine ⟨ub, ⟨Set.iUnion₂_subset fun t ht ↦ (hcS ht).1, WellFounded.intro fun z ↦ ?_, ?_⟩,
        hub_le⟩
      · by_cases hz : z ∈ ub.carrier
        · rcases Set.mem_iUnion₂.mp hz with ⟨t, htc, hzt⟩
          exact acc_of_le_tower (hub_le t htc) (hcS htc).2.1 hzt
        · exact Acc.intro z fun x hxz ↦ (hz (ub.supp hxz).2).elim
      · intro a ha
        rcases Set.mem_iUnion₂.mp ha with ⟨t, htc, hat⟩
        rcases (hcS htc).2.2 a hat with ⟨r, hrP, hhead, hpos, hneg, hrel⟩
        exact ⟨r, hrP, hhead, hpos.trans (hub_le t htc).1, hneg,
          fun b hb ↦ ⟨t, htc, hrel b hb⟩⟩
    obtain ⟨t, -, hmax⟩ := zorn_le_nonempty₀ S hchain botT hbot
    have htS : IsGoodTower P M t := hmax.prop
    have hM_sub : M ⊆ t.carrier := by
      by_contra hnot
      have hLM : leastReductModel P M = M := (isAnswerSet_iff P M).mp hAns
      have hnot_pre : ¬ (reductConsequence P M t.carrier ⊆ t.carrier) := fun hpre ↦
        hnot (hLM ▸ leastReductModel_le hpre)
      rcases Set.not_subset.mp hnot_pre with ⟨a, ha_red, ha_not⟩
      have hfixM : reductConsequence P M M = M := by
        have h := reductConsequence_leastReductModel P M
        rwa [hLM] at h
      have haM : a ∈ M := hfixM ▸ (reductConsequence P M).mono htS.1 ha_red
      rcases (mem_reductConsequence_iff P M t.carrier a).mp ha_red with
        ⟨r₀, hr₀P, hhead₀, hpos₀, hneg₀⟩
      let t' : JustificationTower Atom :=
        { carrier := insert a t.carrier
          rel := fun x y ↦ t.rel x y ∨ (y = a ∧ x ∈ t.carrier)
          supp := by
            rintro x y (hxy | ⟨rfl, hx⟩)
            · exact ⟨Set.mem_insert_of_mem a (t.supp hxy).1,
                Set.mem_insert_of_mem a (t.supp hxy).2⟩
            · exact ⟨Set.mem_insert_of_mem y hx, Set.mem_insert y _⟩ }
      have ht_le : t ≤ t' := ⟨Set.subset_insert a t.carrier, fun _ _ h ↦ .inl h, by
        rintro x y hy (hxy | ⟨rfl, -⟩)
        · exact ⟨(t.supp hxy).1, hxy⟩
        · exact (ha_not hy).elim⟩
      have hwf' : WellFounded t'.rel := WellFounded.intro fun z ↦ by
        by_cases hzt : z ∈ t.carrier
        · exact acc_of_le_tower ht_le htS.2.1 hzt
        · by_cases hza : z = a
          · subst hza
            refine Acc.intro z fun x hxz ↦ ?_
            rcases hxz with hxz | ⟨-, hxt⟩
            · exact (hzt (t.supp hxz).2).elim
            · exact acc_of_le_tower ht_le htS.2.1 hxt
          · refine Acc.intro z fun x hxz ↦ ?_
            rcases (t'.supp hxz).2 with rfl | hzt'
            · exact (hza rfl).elim
            · exact (hzt hzt').elim
      have ht'S : t' ∈ S := ⟨Set.insert_subset haM htS.1, hwf', by
        rintro u (hu | hut)
        · subst u
          exact ⟨r₀, hr₀P, hhead₀, hpos₀.trans (Set.subset_insert a t.carrier), hneg₀,
            fun b hb ↦ .inr ⟨rfl, hpos₀ hb⟩⟩
        · rcases htS.2.2 u hut with ⟨r, hrP, hhead, hpos, hneg, hrel⟩
          exact ⟨r, hrP, hhead, hpos.trans (Set.subset_insert a t.carrier), hneg,
            fun b hb ↦ .inl (hrel b hb)⟩⟩
      have hEq : t = t' := hmax.eq_of_le ht'S ht_le
      exact ha_not (hEq.symm ▸ Set.mem_insert a t.carrier)
    refine ⟨t.rel, htS.2.1, fun a haM ↦ ?_⟩
    rcases htS.2.2 a (hM_sub haM) with ⟨r, hrP, hhead, hpos, hneg, hrel⟩
    exact ⟨r, hrP, hhead, ⟨hpos.trans htS.1, hneg⟩, hrel⟩
  · rintro ⟨hClass, rel, hwf, hjust⟩
    have hle : leastReductModel P M ⊆ M :=
      leastReductModel_le
        ((reductConsequence_self_eq_immediateConsequence P M).le.trans
          ((immediateConsequence_subset_iff_isClassicalModel P M).mpr hClass))
    refine Set.Subset.antisymm hle fun a haM ↦ ?_
    induction a using hwf.induction with
    | h a ih =>
      rcases hjust a haM with ⟨r, hrP, rfl, ⟨hposM, hnegM⟩, hrel⟩
      exact mem_leastReductModel_of_rule hrP (fun b hb ↦ ih b (hrel b hb) (hposM hb)) hnegM

/-- **Graph-Level Causal Justification Forest Characterization**: on `G.toUnaryProgram facts`, `M`
is an answer set iff `facts ⊆ M`, every outgoing edge of `effectiveSubgraph G M` points into `M`,
and `effectiveSubgraph G M` contains a well-founded spanning justification subdigraph `D` giving an
incoming edge to every derived node `v ∈ M \ facts`. -/
theorem isAnswerSet_toUnaryProgram_iff_effectiveSubgraph_wellFounded {V : Type*}
    (G : SignedDigraph V) (facts M : Set V) :
    IsAnswerSet (G.toUnaryProgram facts) M ↔
      (facts ⊆ M ∧ ∀ u v, (effectiveSubgraph G M).Adj u v → v ∈ M) ∧
        (∃ D : Digraph V, D ≤ effectiveSubgraph G M ∧ WellFounded D.Adj ∧
          ∀ v ∈ M \ facts, ∃ u, D.Adj u v) := by
  rw [isAnswerSet_iff_wellFoundedJustification, isClassicalModel_toUnaryProgram_iff_effectiveEdge]
  refine and_congr_right fun ⟨_, hEffMem⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨rel, hwf, hjust⟩
    let D : Digraph V :=
      { Adj := fun u v ↦ (G.pos.Adj u v ∧ u ∈ M ∧ rel u v) ∨ (G.neg.Adj u v ∧ u ∉ M ∧ v ∈ M) }
    have hDle : D ≤ effectiveSubgraph G M := by
      rintro u v (⟨hp, hu, -⟩ | ⟨hn, hu, -⟩)
      · exact .inl ⟨hp, hu⟩
      · exact .inr ⟨hn, hu⟩
    have hwfD : WellFounded D.Adj := WellFounded.intro fun v ↦ by
      induction v using hwf.induction with
      | h v ih =>
        refine Acc.intro v fun u huv ↦ ?_
        rcases huv with ⟨-, -, hrel⟩ | ⟨-, huM, -⟩
        · exact ih u hrel
        · refine Acc.intro u fun w hwu ↦ (huM ?_).elim
          rcases hwu with ⟨hp, hw, -⟩ | ⟨-, -, huM'⟩
          · exact hEffMem w u (.inl ⟨hp, hw⟩)
          · exact huM'
    refine ⟨D, hDle, hwfD, fun v ⟨hvM, hvf⟩ ↦ ?_⟩
    rcases hjust v hvM with ⟨r, hr, rfl, hbody, hrel⟩
    rcases (SignedDigraph.mem_toUnaryProgram_iff G facts r).mp hr with
      ⟨f, hf, rfl⟩ | ⟨u, w, hp, rfl⟩ | ⟨u, w, hn, rfl⟩
    · exact (hvf hf).elim
    · exact ⟨u, .inl ⟨hp, (NormalRule.satisfiesBody_posUnary u w M).mp hbody,
        hrel u (Set.mem_singleton u)⟩⟩
    · exact ⟨u, .inr ⟨hn, (NormalRule.satisfiesBody_negUnary u w M).mp hbody, hvM⟩⟩
  · rintro ⟨D, hDle, hwfD, hspan⟩
    refine ⟨D.Adj, hwfD, fun v hvM ↦ ?_⟩
    by_cases hvf : v ∈ facts
    · exact ⟨NormalRule.fact v, (SignedDigraph.fact_mem_toUnaryProgram_iff G facts v).mpr hvf,
        rfl, NormalRule.satisfiesBody_fact v M, fun _ hb ↦ hb.elim⟩
    · rcases hspan v ⟨hvM, hvf⟩ with ⟨u, huv⟩
      rcases hDle huv with ⟨hp, huM⟩ | ⟨hn, huM⟩
      · exact ⟨NormalRule.posUnary u v,
          (SignedDigraph.posUnary_mem_toUnaryProgram_iff G facts u v).mpr hp, rfl,
          (NormalRule.satisfiesBody_posUnary u v M).mpr huM,
          fun b hb ↦ (Set.mem_singleton_iff.mp hb) ▸ huv⟩
      · exact ⟨NormalRule.negUnary u v,
          (SignedDigraph.negUnary_mem_toUnaryProgram_iff G facts u v).mpr hn, rfl,
          (NormalRule.satisfiesBody_negUnary u v M).mpr huM, fun _ hb ↦ hb.elim⟩

end CausalJustification
end Papers.arxiv_2109_08681
