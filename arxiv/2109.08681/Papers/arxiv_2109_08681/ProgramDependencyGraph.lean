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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Order.FixedPoint.ApproximationFixpoint.Stable

/-!
# Program Dependency Graphs, Conjunction Node Representation, and Constraint Encoding

This module formalizes propositional Answer Set Programming (ASP) semantics, signed dependency
graphs, Conjunction Node Representation (CNR) graphs, the CNR-to-dependency-graph transformation,
and constraint representations under standard Lean axioms, corresponding to Fang Li, *Graph Based
Answer Set Programming Solver Systems* (`arXiv:2109.08681v1`):

1. **Propositional normal ASP programs, Gelfond–Lifschitz semantics, and AFT bridge**:
   `NormalRule`, `ConstraintRule`, `ASPProgram`, `IsClassicalModel`, `immediateConsequence`,
   `IsSupportedModel`, `reductConsequence`, `leastReductModel`, `IsAnswerSet`,
   `ASPProgram.IsAnswerSet`, and `aftApproximator` (`isConsistentApproximator_aftApproximator`,
   `isSupportedModel_iff_aft`, `isAnswerSet_iff_aft`).
2. **Signed dependency graphs and unary graph programs**:
   `SignedDigraph`, `SignedDigraph.unionDigraph`, `SignedDigraph.Iso`, `depGraph`, and
   `SignedDigraph.toUnaryProgram` (`SignedDigraph.depGraph_toUnaryProgram`).
3. **CNR graphs, non-uniqueness of conventional dependency graphs, and CNR-to-DG transformation**:
   `program1` vs. `program2` (`depGraph_program1_eq_program2`, `isAnswerSet_program1_iff`,
   `isAnswerSet_program2_iff`), `cnrGraph_injective`, `not_nonempty_iso_cnrGraph_prog1_prog2`,
   `cnrTransformedProgram` (`depGraph_cnrTransformedProgram`,
   `cnrTransformedProgram_supportedModel_iff`, `cnrTransformedProgram_existsUnique_of_isAnswerSet`),
   Fages' theorem (`IsTight`, `isTight_iff_isAcyclic_pos`,
   `isAnswerSet_iff_isSupportedModel_of_isTight`), and tight answer-set equivalence
   (`cnrTransformedProgram_answerSet_iff_of_isTight`).
4. **Headed and headless constraint representations**:
   `encodeHeadlessConstraints`, `isAnswerSet_encodeHeadlessConstraints_iff`, and comparison of
   headed versus headless constraints (`program3`, `program4`,
   `isAnswerSet_insert_fact_program3_iff`, `not_isAnswerSet_program4_with_fact`).

## Main declarations

- `Papers.arxiv_2109_08681.NormalRule`, `Papers.arxiv_2109_08681.ConstraintRule`,
  `Papers.arxiv_2109_08681.ASPProgram`, `Papers.arxiv_2109_08681.IsClassicalModel`,
  `Papers.arxiv_2109_08681.immediateConsequence`, `Papers.arxiv_2109_08681.IsSupportedModel`,
  `Papers.arxiv_2109_08681.reductConsequence`, `Papers.arxiv_2109_08681.leastReductModel`,
  `Papers.arxiv_2109_08681.IsAnswerSet`, `Papers.arxiv_2109_08681.ASPProgram.IsAnswerSet`
- `Papers.arxiv_2109_08681.aftApproximator`,
  `Papers.arxiv_2109_08681.isConsistentApproximator_aftApproximator`,
  `Papers.arxiv_2109_08681.isSupportedModel_iff_aft`,
  `Papers.arxiv_2109_08681.isAnswerSet_iff_aft`
- `Papers.arxiv_2109_08681.SignedDigraph`, `Papers.arxiv_2109_08681.SignedDigraph.Iso`,
  `Papers.arxiv_2109_08681.depGraph`, `Papers.arxiv_2109_08681.SignedDigraph.toUnaryProgram`,
  `Papers.arxiv_2109_08681.SignedDigraph.depGraph_toUnaryProgram`
- `Papers.arxiv_2109_08681.cnrGraph`, `Papers.arxiv_2109_08681.cnrGraph_injective`,
  `Papers.arxiv_2109_08681.SignedDigraph.negateConjunctionNodes`,
  `Papers.arxiv_2109_08681.cnrTransformedProgram`,
  `Papers.arxiv_2109_08681.depGraph_cnrTransformedProgram`,
  `Papers.arxiv_2109_08681.cnrTransformedProgram_supportedModel_iff`,
  `Papers.arxiv_2109_08681.IsTight`,
  `Papers.arxiv_2109_08681.isAnswerSet_iff_isSupportedModel_of_isTight`,
  `Papers.arxiv_2109_08681.cnrTransformedProgram_answerSet_iff_of_isTight`
- `Papers.arxiv_2109_08681.cnr_positive_cycle_multi_counterexample`,
  `Papers.arxiv_2109_08681.cnr_positive_cycle_two_counterexample`,
  `Papers.arxiv_2109_08681.encodeHeadlessConstraints`,
  `Papers.arxiv_2109_08681.isAnswerSet_encodeHeadlessConstraints_iff`

## Source correspondence

- `example.tex` (`arXiv:2109.08681v1`):
  - ``, ``, ``, ``: `SignedDigraph`,
    `depGraph`, `SignedDigraph.toUnaryProgram`, `program1`, `program2`, `cnrGraph`,
    `cnrGraph_injective`, `not_nonempty_iso_cnrGraph_prog1_prog2`.
  - ``, ``: `SignedDigraph.negateConjunctionNodes`,
    `cnrTransformedProgram`, `depGraph_cnrTransformedProgram`, `fig3Program`,
    `isAnswerSet_fig3_iff`, `cnrTransformed_fig3_proj_iff`,
    `cnrTransformedProgram_supportedModel_iff`, `IsTight`,
    `cnrTransformedProgram_answerSet_iff_of_isTight`.
  - ``, ``: `encodeHeadlessConstraints`,
    `isAnswerSet_encodeHeadlessConstraints_iff`, `program3`, `program4`,
    `isAnswerSet_insert_fact_program3_iff`, `not_isAnswerSet_program4_with_fact`.

## Formalization Notes

- In `example.tex` (`arXiv:2109.08681v1`, ``,
  lines 125–130), negating all edges incident to each conjunction node rewrites a rule
  `h :- q_1, ..., q_m, not s_1, ..., not s_n.` into `h :- not C.`, `C :- not q_j.`, and `C :- s_k.`.
  Because positive body dependencies pass through double default negation (`q_j ->- C ->- h`), the
  projected answer sets of `cnrTransformedProgram` coincide unconditionally with the *supported
  models* of the original program (`cnrTransformedProgram_supportedModel_iff`), and with its
  *answer sets* when the program is tight (`cnrTransformedProgram_answerSet_iff_of_isTight`). On
  non-tight programs with positive cycles, `cnrTransformedProgram` admits additional self-supporting
  answer sets (`cnr_positive_cycle_multi_counterexample`, `cnr_positive_cycle_two_counterexample`).
-/

@[expose] public section
namespace Papers.arxiv_2109_08681

/-! ### Section 1: Propositional Normal ASP Programs, Gelfond–Lifschitz Semantics, and AFT -/
section NormalASPSemantics
variable {Atom : Type*}

/-- A propositional normal logic-programming rule `head :- posBody, not negBody.` over `Atom`. -/
@[ext] structure NormalRule (Atom : Type*) where
  /-- Head atom concluded when the body is satisfied. -/
  head : Atom
  /-- Positive body atoms required to belong to the model. -/
  posBody : Set Atom
  /-- Default-negated body atoms required to be disjoint from the model. -/
  negBody : Set Atom

/-- Fact rule `a.` with head `a` and empty positive and negative bodies. -/
def NormalRule.fact (a : Atom) : NormalRule Atom := ⟨a, ∅, ∅⟩
/-- Definitional unfolding of `NormalRule.fact`. -/
lemma NormalRule.fact_def (a : Atom) : NormalRule.fact a = ⟨a, ∅, ∅⟩ := rfl
/-- Head projection of `NormalRule.fact`. -/
@[simp, grind =] lemma NormalRule.fact_head (a : Atom) : (NormalRule.fact a).head = a := rfl
/-- Positive body projection of `NormalRule.fact`. -/
@[simp, grind =] lemma NormalRule.fact_posBody (a : Atom) : (NormalRule.fact a).posBody = ∅ := rfl
/-- Negative body projection of `NormalRule.fact`. -/
@[simp, grind =] lemma NormalRule.fact_negBody (a : Atom) : (NormalRule.fact a).negBody = ∅ := rfl

/-- Positive unary rule `v :- u.` corresponding to a positive directed edge `u ->+ v`. -/
def NormalRule.posUnary (u v : Atom) : NormalRule Atom := ⟨v, {u}, ∅⟩
/-- Definitional unfolding of `NormalRule.posUnary`. -/
lemma NormalRule.posUnary_def (u v : Atom) : NormalRule.posUnary u v = ⟨v, {u}, ∅⟩ := rfl
/-- Head projection of `NormalRule.posUnary`. -/
@[simp, grind =] lemma NormalRule.posUnary_head (u v : Atom) :
    (NormalRule.posUnary u v).head = v := rfl
/-- Positive body projection of `NormalRule.posUnary`. -/
@[simp, grind =] lemma NormalRule.posUnary_posBody (u v : Atom) :
    (NormalRule.posUnary u v).posBody = {u} := rfl
/-- Negative body projection of `NormalRule.posUnary`. -/
@[simp, grind =] lemma NormalRule.posUnary_negBody (u v : Atom) :
    (NormalRule.posUnary u v).negBody = ∅ := rfl

/-- Negative unary rule `v :- not u.` corresponding to a negative directed edge `u ->- v`. -/
def NormalRule.negUnary (u v : Atom) : NormalRule Atom := ⟨v, ∅, {u}⟩
/-- Definitional unfolding of `NormalRule.negUnary`. -/
lemma NormalRule.negUnary_def (u v : Atom) : NormalRule.negUnary u v = ⟨v, ∅, {u}⟩ := rfl
/-- Head projection of `NormalRule.negUnary`. -/
@[simp, grind =] lemma NormalRule.negUnary_head (u v : Atom) :
    (NormalRule.negUnary u v).head = v := rfl
/-- Positive body projection of `NormalRule.negUnary`. -/
@[simp, grind =] lemma NormalRule.negUnary_posBody (u v : Atom) :
    (NormalRule.negUnary u v).posBody = ∅ := rfl
/-- Negative body projection of `NormalRule.negUnary`. -/
@[simp, grind =] lemma NormalRule.negUnary_negBody (u v : Atom) :
    (NormalRule.negUnary u v).negBody = {u} := rfl

private lemma NormalRule.fact_inj {a b : Atom} : NormalRule.fact a = NormalRule.fact b ↔ a = b :=
  ⟨fun h ↦ congrArg NormalRule.head h, fun h ↦ h ▸ rfl⟩
private lemma NormalRule.posUnary_inj {u₁ v₁ u₂ v₂ : Atom} :
    NormalRule.posUnary u₁ v₁ = NormalRule.posUnary u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨Set.singleton_eq_singleton_iff.mp (congrArg NormalRule.posBody h),
    congrArg NormalRule.head h⟩, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
private lemma NormalRule.negUnary_inj {u₁ v₁ u₂ v₂ : Atom} :
    NormalRule.negUnary u₁ v₁ = NormalRule.negUnary u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨Set.singleton_eq_singleton_iff.mp (congrArg NormalRule.negBody h),
    congrArg NormalRule.head h⟩, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
private lemma NormalRule.fact_ne_posUnary (a u v : Atom) :
    NormalRule.fact a ≠ NormalRule.posUnary u v :=
  fun h ↦ Set.singleton_ne_empty u (congrArg NormalRule.posBody h).symm
private lemma NormalRule.fact_ne_negUnary (a u v : Atom) :
    NormalRule.fact a ≠ NormalRule.negUnary u v :=
  fun h ↦ Set.singleton_ne_empty u (congrArg NormalRule.negBody h).symm
private lemma NormalRule.posUnary_ne_negUnary (u₁ v₁ u₂ v₂ : Atom) :
    NormalRule.posUnary u₁ v₁ ≠ NormalRule.negUnary u₂ v₂ :=
  fun h ↦ Set.singleton_ne_empty u₁ (congrArg NormalRule.posBody h)

/-- Body satisfaction for `r` in `M`: `r.posBody ⊆ M` and `Disjoint r.negBody M`. -/
def NormalRule.SatisfiesBody (r : NormalRule Atom) (M : Set Atom) : Prop :=
  r.posBody ⊆ M ∧ Disjoint r.negBody M
/-- Definitional unfolding of `NormalRule.SatisfiesBody`. -/
lemma NormalRule.satisfiesBody_def (r : NormalRule Atom) (M : Set Atom) :
    r.SatisfiesBody M = (r.posBody ⊆ M ∧ Disjoint r.negBody M) := rfl
/-- Unfolding equivalence for `NormalRule.SatisfiesBody`. -/
@[simp, grind =] theorem NormalRule.satisfiesBody_iff (r : NormalRule Atom) (M : Set Atom) :
    r.SatisfiesBody M ↔ r.posBody ⊆ M ∧ Disjoint r.negBody M := .rfl
/-- Every interpretation satisfies the empty body of `NormalRule.fact`. -/
theorem NormalRule.satisfiesBody_fact (a : Atom) (M : Set Atom) :
    (NormalRule.fact a).SatisfiesBody M :=
  ⟨Set.empty_subset M, Set.disjoint_left.mpr fun _ h ↦ h.elim⟩
/-- Body satisfaction of `NormalRule.posUnary u v` holds iff `u ∈ M`. -/
@[grind =] theorem NormalRule.satisfiesBody_posUnary (u v : Atom) (M : Set Atom) :
    (NormalRule.posUnary u v).SatisfiesBody M ↔ u ∈ M :=
  ⟨fun h ↦ h.1 (Set.mem_singleton u),
    fun hu ↦ ⟨Set.singleton_subset_iff.mpr hu, Set.disjoint_left.mpr fun _ h ↦ h.elim⟩⟩
/-- Body satisfaction of `NormalRule.negUnary u v` holds iff `u ∉ M`. -/
@[grind =] theorem NormalRule.satisfiesBody_negUnary (u v : Atom) (M : Set Atom) :
    (NormalRule.negUnary u v).SatisfiesBody M ↔ u ∉ M :=
  ⟨fun h hu ↦ Set.disjoint_singleton_left.mp h.2 hu,
    fun hu ↦ ⟨Set.empty_subset M, Set.disjoint_singleton_left.mpr hu⟩⟩

/-- Classical satisfaction of a normal rule `r` in an interpretation `M`. -/
def NormalRule.HoldsIn (r : NormalRule Atom) (M : Set Atom) : Prop :=
  r.SatisfiesBody M → r.head ∈ M
/-- Definitional unfolding of `NormalRule.HoldsIn`. -/
lemma NormalRule.holdsIn_def (r : NormalRule Atom) (M : Set Atom) :
    r.HoldsIn M = (r.SatisfiesBody M → r.head ∈ M) := rfl
/-- Unfolding equivalence for `NormalRule.HoldsIn`. -/
@[simp, grind =] theorem NormalRule.holdsIn_iff (r : NormalRule Atom) (M : Set Atom) :
    r.HoldsIn M ↔ (r.SatisfiesBody M → r.head ∈ M) := .rfl
/-- A fact rule `a.` holds in `M` if and only if `a ∈ M`. -/
@[grind =] theorem NormalRule.holdsIn_fact (a : Atom) (M : Set Atom) :
    (NormalRule.fact a).HoldsIn M ↔ a ∈ M :=
  ⟨fun h ↦ h (satisfiesBody_fact a M), fun ha _ ↦ ha⟩
/-- A positive unary rule `v :- u.` holds in `M` if and only if `u ∈ M → v ∈ M`. -/
@[grind =] theorem NormalRule.holdsIn_posUnary (u v : Atom) (M : Set Atom) :
    (NormalRule.posUnary u v).HoldsIn M ↔ (u ∈ M → v ∈ M) :=
  ⟨fun h hu ↦ h ((satisfiesBody_posUnary u v M).mpr hu),
    fun h hbody ↦ h ((satisfiesBody_posUnary u v M).mp hbody)⟩
/-- A negative unary rule `v :- not u.` holds in `M` if and only if `u ∉ M → v ∈ M`. -/
@[grind =] theorem NormalRule.holdsIn_negUnary (u v : Atom) (M : Set Atom) :
    (NormalRule.negUnary u v).HoldsIn M ↔ (u ∉ M → v ∈ M) :=
  ⟨fun h hu ↦ h ((satisfiesBody_negUnary u v M).mpr hu),
    fun h hbody ↦ h ((satisfiesBody_negUnary u v M).mp hbody)⟩

/-- A headless integrity constraint `:- posBody, not negBody.` over `Atom`. -/
@[ext] structure ConstraintRule (Atom : Type*) where
  /-- Positive body atoms forbidden from simultaneously holding when `negBody` is absent. -/
  posBody : Set Atom
  /-- Default-negated body atoms in the constraint body. -/
  negBody : Set Atom

/-- Satisfaction of a headless constraint `c` in `M`: its body does not simultaneously hold. -/
def ConstraintRule.HoldsIn (c : ConstraintRule Atom) (M : Set Atom) : Prop :=
  ¬ (c.posBody ⊆ M ∧ Disjoint c.negBody M)
/-- Definitional unfolding of `ConstraintRule.HoldsIn`. -/
lemma ConstraintRule.holdsIn_def (c : ConstraintRule Atom) (M : Set Atom) :
    c.HoldsIn M = ¬ (c.posBody ⊆ M ∧ Disjoint c.negBody M) := rfl
/-- Simp characterization of `ConstraintRule.HoldsIn`. -/
@[simp, grind =] theorem ConstraintRule.holdsIn_iff (c : ConstraintRule Atom) (M : Set Atom) :
    c.HoldsIn M ↔ ¬ (c.posBody ⊆ M ∧ Disjoint c.negBody M) := .rfl

/-- A propositional ASP program combining normal rules and headless integrity constraints. -/
@[ext] structure ASPProgram (Atom : Type*) where
  /-- Normal rules `head :- posBody, not negBody.` of the program. -/
  rules : Set (NormalRule Atom)
  /-- Headless integrity constraints `:- posBody, not negBody.` of the program. -/
  constraints : Set (ConstraintRule Atom)

/-- An interpretation `M` is a classical model of `P` when every rule in `P` holds in `M`. -/
def IsClassicalModel (P : Set (NormalRule Atom)) (M : Set Atom) : Prop := ∀ r ∈ P, r.HoldsIn M
/-- Definitional unfolding of `IsClassicalModel`. -/
lemma isClassicalModel_def (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsClassicalModel P M = ∀ r ∈ P, r.HoldsIn M := rfl
/-- Unfolding equivalence for `IsClassicalModel`. -/
@[simp, grind =] theorem isClassicalModel_iff (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsClassicalModel P M ↔ ∀ r ∈ P, r.HoldsIn M := .rfl

/-- One-step non-monotonic immediate consequence operator $T_P(M)$ of a normal program `P`. -/
def immediateConsequence (P : Set (NormalRule Atom)) (M : Set Atom) : Set Atom :=
  { a | ∃ r ∈ P, r.head = a ∧ r.SatisfiesBody M }
/-- Definitional unfolding of `immediateConsequence`. -/
lemma immediateConsequence_def (P : Set (NormalRule Atom)) (M : Set Atom) :
    immediateConsequence P M = { a | ∃ r ∈ P, r.head = a ∧ r.SatisfiesBody M } := rfl
/-- Membership in `immediateConsequence P M`. -/
@[simp, grind =] theorem mem_immediateConsequence_iff (P : Set (NormalRule Atom)) (M : Set Atom)
    (a : Atom) : a ∈ immediateConsequence P M ↔ ∃ r ∈ P, r.head = a ∧ r.SatisfiesBody M := .rfl
/-- Pre-fixpoints of `immediateConsequence P` are precisely the classical models of `P`. -/
theorem immediateConsequence_subset_iff_isClassicalModel (P : Set (NormalRule Atom))
    (M : Set Atom) : immediateConsequence P M ⊆ M ↔ IsClassicalModel P M :=
  ⟨fun h r hrP hbody ↦ h ⟨r, hrP, rfl, hbody⟩,
    by rintro h _ ⟨r, hrP, rfl, hbody⟩; exact h r hrP hbody⟩

/-- An interpretation `M` is a supported model of `P` if `immediateConsequence P M = M`. -/
def IsSupportedModel (P : Set (NormalRule Atom)) (M : Set Atom) : Prop :=
  immediateConsequence P M = M
/-- Definitional unfolding of `IsSupportedModel`. -/
lemma isSupportedModel_def (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsSupportedModel P M = (immediateConsequence P M = M) := rfl
/-- Pointwise characterization of `IsSupportedModel`. -/
@[grind =] theorem isSupportedModel_iff (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsSupportedModel P M ↔ ∀ a : Atom, (∃ r ∈ P, r.head = a ∧ r.SatisfiesBody M) ↔ a ∈ M :=
  Set.ext_iff
/-- Every supported model of `P` is a classical model of `P`. -/
theorem IsSupportedModel.isClassicalModel {P : Set (NormalRule Atom)} {M : Set Atom}
    (h : IsSupportedModel P M) : IsClassicalModel P M :=
  (immediateConsequence_subset_iff_isClassicalModel P M).mp h.le

/-- Monotone Gelfond–Lifschitz reduct consequence operator $T_{P^M}$ relative to `M`. -/
def reductConsequence (P : Set (NormalRule Atom)) (M : Set Atom) : Set Atom →o Set Atom where
  toFun X := { a | ∃ r ∈ P, r.head = a ∧ r.posBody ⊆ X ∧ Disjoint r.negBody M }
  monotone' := by
    rintro X₁ X₂ hX _ ⟨r, hrP, rfl, hpos, hneg⟩; exact ⟨r, hrP, rfl, hpos.trans hX, hneg⟩
/-- Membership in `reductConsequence P M X`. -/
@[simp, grind =] theorem mem_reductConsequence_iff (P : Set (NormalRule Atom)) (M X : Set Atom)
    (a : Atom) :
    a ∈ reductConsequence P M X ↔
      ∃ r ∈ P, r.head = a ∧ r.posBody ⊆ X ∧ Disjoint r.negBody M := .rfl
private lemma reductConsequence_anti_right (P : Set (NormalRule Atom)) {M₁ M₂ : Set Atom}
    (hM : M₁ ⊆ M₂) (X : Set Atom) : reductConsequence P M₂ X ⊆ reductConsequence P M₁ X :=
  fun _ ⟨r, hrP, hhead, hpos, hneg⟩ ↦ ⟨r, hrP, hhead, hpos, hneg.mono_right hM⟩
/-- On the diagonal `X = M`, `reductConsequence P M M` agrees with `immediateConsequence P M`. -/
@[simp] theorem reductConsequence_self_eq_immediateConsequence (P : Set (NormalRule Atom))
    (M : Set Atom) : reductConsequence P M M = immediateConsequence P M := by
  ext a
  simp only [mem_reductConsequence_iff, mem_immediateConsequence_iff, NormalRule.satisfiesBody_iff]
private lemma reductConsequence_self_subset_iff_isClassicalModel (P : Set (NormalRule Atom))
    (M : Set Atom) : reductConsequence P M M ⊆ M ↔ IsClassicalModel P M := by
  rw [reductConsequence_self_eq_immediateConsequence,
    immediateConsequence_subset_iff_isClassicalModel]

/-- Least model $\mathrm{lfp}(T_{P^M})$ of the Gelfond–Lifschitz reduct $P^M$. -/
def leastReductModel (P : Set (NormalRule Atom)) (M : Set Atom) : Set Atom :=
  (reductConsequence P M).lfp
/-- Definitional unfolding of `leastReductModel`. -/
lemma leastReductModel_def (P : Set (NormalRule Atom)) (M : Set Atom) :
    leastReductModel P M = (reductConsequence P M).lfp := rfl
/-- `leastReductModel P M` is a fixpoint of `reductConsequence P M`. -/
@[simp] theorem reductConsequence_leastReductModel (P : Set (NormalRule Atom)) (M : Set Atom) :
    reductConsequence P M (leastReductModel P M) = leastReductModel P M :=
  (reductConsequence P M).map_lfp
/-- Every pre-fixpoint of `reductConsequence P M` contains `leastReductModel P M`. -/
theorem leastReductModel_le {P : Set (NormalRule Atom)} {M X : Set Atom}
    (hX : reductConsequence P M X ⊆ X) : leastReductModel P M ⊆ X :=
  (reductConsequence P M).lfp_le hX
/-- Closure of `leastReductModel P M` under applicable rules of the Gelfond–Lifschitz reduct. -/
theorem mem_leastReductModel_of_rule {P : Set (NormalRule Atom)} {M : Set Atom}
    {r : NormalRule Atom} (hr : r ∈ P) (hpos : r.posBody ⊆ leastReductModel P M)
    (hneg : Disjoint r.negBody M) : r.head ∈ leastReductModel P M := by
  rw [← reductConsequence_leastReductModel]; exact ⟨r, hr, rfl, hpos, hneg⟩

/-- Gelfond–Lifschitz answer-set (stable-model) predicate for a normal program `P`. -/
def IsAnswerSet (P : Set (NormalRule Atom)) (M : Set Atom) : Prop := leastReductModel P M = M
/-- Definitional unfolding of `IsAnswerSet`. -/
lemma isAnswerSet_def (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsAnswerSet P M = (leastReductModel P M = M) := rfl
/-- Unfolding equivalence for `IsAnswerSet`. -/
@[grind =] theorem isAnswerSet_iff (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsAnswerSet P M ↔ leastReductModel P M = M := .rfl

/-- Least pre-fixpoint characterization of `IsAnswerSet`. -/
theorem isAnswerSet_iff_least (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsAnswerSet P M ↔
      IsClassicalModel P M ∧ ∀ X : Set Atom, reductConsequence P M X ⊆ X → M ⊆ X := by
  rw [isAnswerSet_iff, ← reductConsequence_self_subset_iff_isClassicalModel]
  refine ⟨fun h ↦ ?_, fun ⟨hpre, hmin⟩ ↦ Set.Subset.antisymm (leastReductModel_le hpre)
    (hmin (leastReductModel P M) (reductConsequence_leastReductModel P M).le)⟩
  have hfix := reductConsequence_leastReductModel P M; rw [h] at hfix
  exact ⟨hfix.le, fun _ hX ↦ h ▸ leastReductModel_le hX⟩

/-- Every answer set of `P` is a supported model of `P`. -/
theorem IsAnswerSet.isSupportedModel {P : Set (NormalRule Atom)} {M : Set Atom}
    (h : IsAnswerSet P M) : IsSupportedModel P M := by
  have hfix := reductConsequence_leastReductModel P M
  rwa [h, reductConsequence_self_eq_immediateConsequence] at hfix
/-- Every answer set of `P` is a classical model of `P`. -/
theorem IsAnswerSet.isClassicalModel {P : Set (NormalRule Atom)} {M : Set Atom}
    (h : IsAnswerSet P M) : IsClassicalModel P M := h.isSupportedModel.isClassicalModel
/-- Every fact `NormalRule.fact a ∈ P` belongs to every answer set `M` of `P`. -/
theorem mem_of_fact_mem_of_isAnswerSet {P : Set (NormalRule Atom)} {M : Set Atom} {a : Atom}
    (hf : NormalRule.fact a ∈ P) (hM : IsAnswerSet P M) : a ∈ M :=
  (NormalRule.holdsIn_fact a M).mp (hM.isClassicalModel (NormalRule.fact a) hf)

/-- Answer-set semantics of a full ASP program `prog` with headless integrity constraints. -/
def ASPProgram.IsAnswerSet (prog : ASPProgram Atom) (M : Set Atom) : Prop :=
  Papers.arxiv_2109_08681.IsAnswerSet prog.rules M ∧ ∀ c ∈ prog.constraints, c.HoldsIn M
/-- Definitional unfolding of `ASPProgram.IsAnswerSet`. -/
lemma ASPProgram.isAnswerSet_def (prog : ASPProgram Atom) (M : Set Atom) :
    prog.IsAnswerSet M =
      (Papers.arxiv_2109_08681.IsAnswerSet prog.rules M ∧
        ∀ c ∈ prog.constraints, c.HoldsIn M) := rfl
/-- Simp characterization of `ASPProgram.IsAnswerSet`. -/
@[simp, grind =] theorem ASPProgram.isAnswerSet_iff (prog : ASPProgram Atom) (M : Set Atom) :
    prog.IsAnswerSet M ↔
      Papers.arxiv_2109_08681.IsAnswerSet prog.rules M ∧
        ∀ c ∈ prog.constraints, c.HoldsIn M := .rfl

open PaperLib

/-- Four-valued Fitting / Denecker–Marek–Truszczyński consistent approximator of `P`. -/
def aftApproximator (P : Set (NormalRule Atom)) :
    Order.ConsistentPair (Set Atom) →o Order.ConsistentPair (Set Atom) where
  toFun p := Order.ConsistentPair.mk'
    (reductConsequence P p.snd p.fst) (reductConsequence P p.fst p.snd)
    (by exact ((reductConsequence P p.snd).mono p.le_coord).trans
          (reductConsequence_anti_right P p.le_coord p.snd))
  monotone' p q hpq := by
    exact ⟨((reductConsequence P p.snd).mono hpq.1).trans
        (reductConsequence_anti_right P hpq.2 q.fst),
      ((reductConsequence P q.fst).mono hpq.2).trans
        (reductConsequence_anti_right P hpq.1 p.snd)⟩
/-- Lower coordinate of `aftApproximator P`. -/
@[simp, grind =] lemma fst_aftApproximator (P : Set (NormalRule Atom))
    (p : Order.ConsistentPair (Set Atom)) :
    (aftApproximator P p).fst = reductConsequence P p.snd p.fst := rfl
/-- Upper coordinate of `aftApproximator P`. -/
@[simp, grind =] lemma snd_aftApproximator (P : Set (NormalRule Atom))
    (p : Order.ConsistentPair (Set Atom)) :
    (aftApproximator P p).snd = reductConsequence P p.fst p.snd := rfl
/-- `aftApproximator P` consistently approximates `immediateConsequence P` on exact pairs. -/
theorem isConsistentApproximator_aftApproximator (P : Set (NormalRule Atom)) :
    Order.IsConsistentApproximator (aftApproximator P) (immediateConsequence P) := fun M ↦ by
  ext <;> simp only [fst_aftApproximator, snd_aftApproximator, Order.ConsistentPair.fst_exact,
    Order.ConsistentPair.snd_exact, reductConsequence_self_eq_immediateConsequence]
/-- Supported models of `P` coincide with exact AFT supported fixpoints of `aftApproximator P`. -/
theorem isSupportedModel_iff_aft (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsSupportedModel P M ↔
      Order.IsSupportedFixpoint (aftApproximator P) (Order.ConsistentPair.exact M) := by
  rw [Order.isSupportedFixpoint_iff, isConsistentApproximator_aftApproximator P M,
    Order.ConsistentPair.exact_inj, isSupportedModel_def]
/-- Answer sets of `P` coincide with exact AFT stable fixpoints of `aftApproximator P`. -/
theorem isAnswerSet_iff_aft (P : Set (NormalRule Atom)) (M : Set Atom) :
    IsAnswerSet P M ↔
      Order.IsStableFixpoint (aftApproximator P) (Order.ConsistentPair.exact M) := by
  rw [Order.isStableFixpoint_exact_iff (isConsistentApproximator_aftApproximator P) M]
  simp only [Order.ConsistentPair.lowerEval_def, fst_aftApproximator,
    Order.ConsistentPair.fst_mk', Order.ConsistentPair.snd_mk']
  refine ⟨fun h ↦ ⟨h.isSupportedModel, fun z _ hz ↦ ((isAnswerSet_iff_least P M).mp h).2 z hz⟩,
    fun ⟨hsupp, hmin⟩ ↦ (isAnswerSet_iff_least P M).mpr
      ⟨IsSupportedModel.isClassicalModel hsupp, fun X hX ↦ ?_⟩⟩
  have hself : reductConsequence P M M = M :=
    (reductConsequence_self_eq_immediateConsequence P M).trans hsupp
  have hpre : reductConsequence P M (X ∩ M) ⊆ X ∩ M :=
    Set.subset_inter (((reductConsequence P M).mono Set.inter_subset_left).trans hX)
      (((reductConsequence P M).mono Set.inter_subset_right).trans hself.le)
  exact (hmin (X ∩ M) Set.inter_subset_right hpre).trans Set.inter_subset_left

end NormalASPSemantics

/-! ### Section 2: Signed Dependency Graphs and Unary Graph Programs -/
section SignedDependencyGraphs

/-- Signed directed graph on `V` with positive (`pos`) and negative (`neg`) arc digraphs. -/
@[ext] structure SignedDigraph (V : Type*) where
  /-- Positive dependency subdigraph. -/
  pos : Digraph V
  /-- Negative dependency subdigraph. -/
  neg : Digraph V
/-- Underlying unsigned digraph combining positive and negative arcs of `G`. -/
def SignedDigraph.unionDigraph {V : Type*} (G : SignedDigraph V) : Digraph V := G.pos ⊔ G.neg
/-- Definitional unfolding of `SignedDigraph.unionDigraph`. -/
lemma SignedDigraph.unionDigraph_def {V : Type*} (G : SignedDigraph V) :
    G.unionDigraph = G.pos ⊔ G.neg := rfl
/-- Adjacency in `G.unionDigraph` is positive or negative adjacency in `G`. -/
@[simp, grind =] theorem SignedDigraph.unionDigraph_adj {V : Type*} (G : SignedDigraph V)
    (u v : V) : G.unionDigraph.Adj u v ↔ G.pos.Adj u v ∨ G.neg.Adj u v := .rfl

/-- Isomorphism between two signed directed graphs, preserving and reflecting both signs. -/
structure SignedDigraph.Iso {V W : Type*} (G : SignedDigraph V) (H : SignedDigraph W) where
  /-- Underlying vertex equivalence. -/
  toEquiv : V ≃ W
  /-- Preservation and reflection of positive arcs. -/
  map_pos : ∀ {u v : V}, G.pos.Adj u v ↔ H.pos.Adj (toEquiv u) (toEquiv v)
  /-- Preservation and reflection of negative arcs. -/
  map_neg : ∀ {u v : V}, G.neg.Adj u v ↔ H.neg.Adj (toEquiv u) (toEquiv v)

/-- Signed literal dependency graph of a normal program `P`. -/
def depGraph {Atom : Type*} (P : Set (NormalRule Atom)) : SignedDigraph Atom where
  pos := { Adj := fun p q ↦ ∃ r ∈ P, r.head = q ∧ p ∈ r.posBody }
  neg := { Adj := fun p q ↦ ∃ r ∈ P, r.head = q ∧ p ∈ r.negBody }
/-- Definitional unfolding of `depGraph`. -/
lemma depGraph_def {Atom : Type*} (P : Set (NormalRule Atom)) :
    depGraph P =
      { pos := { Adj := fun p q ↦ ∃ r ∈ P, r.head = q ∧ p ∈ r.posBody }
        neg := { Adj := fun p q ↦ ∃ r ∈ P, r.head = q ∧ p ∈ r.negBody } } := rfl
/-- Positive adjacency in `depGraph P`. -/
@[simp, grind =] theorem depGraph_pos_adj {Atom : Type*} (P : Set (NormalRule Atom))
    (p q : Atom) : (depGraph P).pos.Adj p q ↔ ∃ r ∈ P, r.head = q ∧ p ∈ r.posBody := .rfl
/-- Negative adjacency in `depGraph P`. -/
@[simp, grind =] theorem depGraph_neg_adj {Atom : Type*} (P : Set (NormalRule Atom))
    (p q : Atom) : (depGraph P).neg.Adj p q ↔ ∃ r ∈ P, r.head = q ∧ p ∈ r.negBody := .rfl
/-- Combined unsigned adjacency in `(depGraph P).unionDigraph`. -/
@[grind =] theorem depGraph_unionDigraph_adj {Atom : Type*} (P : Set (NormalRule Atom))
    (p q : Atom) :
    (depGraph P).unionDigraph.Adj p q ↔
      (∃ r ∈ P, r.head = q ∧ p ∈ r.posBody) ∨ (∃ r ∈ P, r.head = q ∧ p ∈ r.negBody) := .rfl

/-- Canonical unary normal program associated to a signed digraph `G` and fact set `facts`. -/
def SignedDigraph.toUnaryProgram {V : Type*} (G : SignedDigraph V) (facts : Set V) :
    Set (NormalRule V) :=
  { r | (∃ f ∈ facts, r = NormalRule.fact f) ∨
        (∃ u v, G.pos.Adj u v ∧ r = NormalRule.posUnary u v) ∨
        (∃ u v, G.neg.Adj u v ∧ r = NormalRule.negUnary u v) }
/-- Definitional unfolding of `SignedDigraph.toUnaryProgram`. -/
lemma SignedDigraph.toUnaryProgram_def {V : Type*} (G : SignedDigraph V) (facts : Set V) :
    G.toUnaryProgram facts =
      { r | (∃ f ∈ facts, r = NormalRule.fact f) ∨
            (∃ u v, G.pos.Adj u v ∧ r = NormalRule.posUnary u v) ∨
            (∃ u v, G.neg.Adj u v ∧ r = NormalRule.negUnary u v) } := rfl
/-- Membership characterization for `SignedDigraph.toUnaryProgram`. -/
@[grind =] theorem SignedDigraph.mem_toUnaryProgram_iff {V : Type*} (G : SignedDigraph V)
    (facts : Set V) (r : NormalRule V) :
    r ∈ G.toUnaryProgram facts ↔
      (∃ f ∈ facts, r = NormalRule.fact f) ∨
      (∃ u v, G.pos.Adj u v ∧ r = NormalRule.posUnary u v) ∨
      (∃ u v, G.neg.Adj u v ∧ r = NormalRule.negUnary u v) := .rfl
/-- `NormalRule.fact f` belongs to `G.toUnaryProgram facts` iff `f ∈ facts`. -/
@[simp, grind =] theorem SignedDigraph.fact_mem_toUnaryProgram_iff {V : Type*}
    (G : SignedDigraph V) (facts : Set V) (f : V) :
    NormalRule.fact f ∈ G.toUnaryProgram facts ↔ f ∈ facts := by
  refine ⟨?_, fun hf ↦ .inl ⟨f, hf, rfl⟩⟩
  rintro (⟨f', hf', heq⟩ | ⟨x, y, _, heq⟩ | ⟨x, y, _, heq⟩)
  · exact (NormalRule.fact_inj.mp heq) ▸ hf'
  · exact (NormalRule.fact_ne_posUnary f x y heq).elim
  · exact (NormalRule.fact_ne_negUnary f x y heq).elim
/-- `NormalRule.posUnary u v` belongs to `G.toUnaryProgram facts` iff `G.pos.Adj u v`. -/
@[simp, grind =] theorem SignedDigraph.posUnary_mem_toUnaryProgram_iff {V : Type*}
    (G : SignedDigraph V) (facts : Set V) (u v : V) :
    NormalRule.posUnary u v ∈ G.toUnaryProgram facts ↔ G.pos.Adj u v := by
  refine ⟨?_, fun huv ↦ .inr (.inl ⟨u, v, huv, rfl⟩)⟩
  rintro (⟨f, _, hf⟩ | ⟨x, y, hxy, heq⟩ | ⟨x, y, _, heq⟩)
  · exact (NormalRule.fact_ne_posUnary f u v hf.symm).elim
  · rcases NormalRule.posUnary_inj.mp heq with ⟨rfl, rfl⟩; exact hxy
  · exact (NormalRule.posUnary_ne_negUnary u v x y heq).elim
/-- `NormalRule.negUnary u v` belongs to `G.toUnaryProgram facts` iff `G.neg.Adj u v`. -/
@[simp, grind =] theorem SignedDigraph.negUnary_mem_toUnaryProgram_iff {V : Type*}
    (G : SignedDigraph V) (facts : Set V) (u v : V) :
    NormalRule.negUnary u v ∈ G.toUnaryProgram facts ↔ G.neg.Adj u v := by
  refine ⟨?_, fun huv ↦ .inr (.inr ⟨u, v, huv, rfl⟩)⟩
  rintro (⟨f, _, hf⟩ | ⟨x, y, _, heq⟩ | ⟨x, y, hxy, heq⟩)
  · exact (NormalRule.fact_ne_negUnary f u v hf.symm).elim
  · exact (NormalRule.posUnary_ne_negUnary x y u v heq.symm).elim
  · rcases NormalRule.negUnary_inj.mp heq with ⟨rfl, rfl⟩; exact hxy

/-- Reduct consequence on `G.toUnaryProgram facts` propagates truth from `facts`, along positive
edges from `X`, and along negative edges from `Mᶜ`. -/
@[grind =] theorem SignedDigraph.mem_reductConsequence_toUnaryProgram_iff {V : Type*}
    (G : SignedDigraph V) (facts M X : Set V) (v : V) :
    v ∈ reductConsequence (G.toUnaryProgram facts) M X ↔
      v ∈ facts ∨ (∃ u ∈ X, G.pos.Adj u v) ∨ (∃ u, u ∉ M ∧ G.neg.Adj u v) := by
  constructor
  · rintro ⟨r, (⟨f, hf, rfl⟩ | ⟨u, w, huw, rfl⟩ | ⟨u, w, huw, rfl⟩), rfl, hpos, hneg⟩
    · exact .inl hf
    · exact .inr (.inl ⟨u, Set.singleton_subset_iff.mp hpos, huw⟩)
    · exact .inr (.inr ⟨u, Set.disjoint_singleton_left.mp hneg, huw⟩)
  · rintro (hv | ⟨u, huX, huv⟩ | ⟨u, huM, huv⟩)
    · exact ⟨NormalRule.fact v, .inl ⟨v, hv, rfl⟩, rfl, Set.empty_subset X,
        Set.disjoint_left.mpr fun _ h ↦ h.elim⟩
    · exact ⟨NormalRule.posUnary u v, .inr (.inl ⟨u, v, huv, rfl⟩), rfl,
        Set.singleton_subset_iff.mpr huX, Set.disjoint_left.mpr fun _ h ↦ h.elim⟩
    · exact ⟨NormalRule.negUnary u v, .inr (.inr ⟨u, v, huv, rfl⟩), rfl,
        Set.empty_subset X, Set.disjoint_singleton_left.mpr huM⟩
/-- Immediate consequence on `G.toUnaryProgram facts` matches signed edge propagation. -/
@[grind =] theorem SignedDigraph.mem_immediateConsequence_toUnaryProgram_iff {V : Type*}
    (G : SignedDigraph V) (facts M : Set V) (v : V) :
    v ∈ immediateConsequence (G.toUnaryProgram facts) M ↔
      v ∈ facts ∨ (∃ u ∈ M, G.pos.Adj u v) ∨ (∃ u, u ∉ M ∧ G.neg.Adj u v) := by
  rw [← reductConsequence_self_eq_immediateConsequence, mem_reductConsequence_toUnaryProgram_iff]
/-- Every signed digraph `G` is recovered as `depGraph (G.toUnaryProgram facts)`. -/
@[simp, grind =] theorem SignedDigraph.depGraph_toUnaryProgram {V : Type*} (G : SignedDigraph V)
    (facts : Set V) : depGraph (G.toUnaryProgram facts) = G := by
  ext u v <;> [simp only [depGraph_pos_adj]; simp only [depGraph_neg_adj]] <;> constructor
  · rintro ⟨r, (⟨f, _, rfl⟩ | ⟨x, y, hxy, rfl⟩ | ⟨x, y, _, rfl⟩), rfl, hu⟩
    · cases hu
    · rcases Set.mem_singleton_iff.mp hu with rfl; exact hxy
    · cases hu
  · exact fun huv ↦
      ⟨NormalRule.posUnary u v, .inr (.inl ⟨u, v, huv, rfl⟩), rfl, Set.mem_singleton u⟩
  · rintro ⟨r, (⟨f, _, rfl⟩ | ⟨x, y, _, rfl⟩ | ⟨x, y, hxy, rfl⟩), rfl, hu⟩
    · cases hu
    · cases hu
    · rcases Set.mem_singleton_iff.mp hu with rfl; exact hxy
  · exact fun huv ↦
      ⟨NormalRule.negUnary u v, .inr (.inr ⟨u, v, huv, rfl⟩), rfl, Set.mem_singleton u⟩

end SignedDependencyGraphs

/-! ### Section 3: CNR Graphs, Non-Uniqueness of Conventional DG, and CNR-to-DG Transformation -/
section CNRTransformation

private lemma leastReductModel_eq_empty_of_no_empty_posBody {Atom : Type*}
    {P : Set (NormalRule Atom)} {M : Set Atom}
    (h : ∀ r ∈ P, r.posBody ⊆ ∅ → Disjoint r.negBody M → False) :
    leastReductModel P M = ∅ :=
  Set.Subset.antisymm (leastReductModel_le fun _ ⟨r, hr, _, hp, hn⟩ ↦ (h r hr hp hn).elim)
    (Set.empty_subset _)

/-- Three-element propositional atom alphabet `{p, q, r}` used in the paper's benchmark programs. -/
inductive ThreeAtom : Type | p | q | r deriving DecidableEq, Repr
/-- Explicit `Fintype` instance on `ThreeAtom`. -/
instance instFintypeThreeAtom : Fintype ThreeAtom where
  elems := {.p, .q, .r}
  complete := by rintro (_ | _ | _) <;> simp
private lemma card_threeAtom : Fintype.card ThreeAtom = 3 := rfl

/-- Single-rule normal program `{ p :- q, not r, not p. }`. -/
def program1 : Set (NormalRule ThreeAtom) := {⟨.p, {.q}, {.r, .p}⟩}
/-- Two-rule normal program `{ p :- q, not p., p :- not r. }`. -/
def program2 : Set (NormalRule ThreeAtom) := {⟨.p, {.q}, {.p}⟩, ⟨.p, ∅, {.r}⟩}
/-- `program1` and `program2` induce the exact same conventional signed dependency graph. -/
theorem depGraph_program1_eq_program2 : depGraph program1 = depGraph program2 := by
  ext u v
  · simp only [depGraph_pos_adj, program1, program2, Set.mem_singleton_iff, Set.mem_insert_iff,
      exists_eq_left, exists_eq_or_imp, Set.mem_empty_iff_false, and_false, or_false]
  · simp only [depGraph_neg_adj, program1, program2, Set.mem_singleton_iff, Set.mem_insert_iff,
      exists_eq_left, exists_eq_or_imp]; grind

/-- `program1` (`p :- q, not r, not p.`) has `∅` as its unique answer set. -/
@[simp] theorem isAnswerSet_program1_iff (M : Set ThreeAtom) :
    IsAnswerSet program1 M ↔ M = ∅ := by
  rw [isAnswerSet_iff, leastReductModel_eq_empty_of_no_empty_posBody, eq_comm]
  rintro _ rfl hpos -; exact hpos (Set.mem_singleton ThreeAtom.q)
/-- `program2` (`p :- q, not p.` and `p :- not r.`) has `{.p}` as its unique answer set. -/
@[simp] theorem isAnswerSet_program2_iff (M : Set ThreeAtom) :
    IsAnswerSet program2 M ↔ M = {.p} := by
  constructor
  · intro h
    have hsub : M ⊆ {.p} := by
      rw [← h.isSupportedModel]
      rintro a ⟨r, (rfl | rfl), rfl, -⟩ <;> exact Set.mem_singleton ThreeAtom.p
    have hr_notMem : ThreeAtom.r ∉ M := fun hrM ↦ by
      have := Set.mem_singleton_iff.mp (hsub hrM); cases this
    have hp_mem : ThreeAtom.p ∈ M := by
      rw [← h]
      exact mem_leastReductModel_of_rule (r := (⟨.p, ∅, {.r}⟩ : NormalRule ThreeAtom))
        (Or.inr (Set.mem_singleton _)) (Set.empty_subset _)
        (Set.disjoint_singleton_left.mpr hr_notMem)
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hp_mem)
  · rintro rfl
    rw [isAnswerSet_iff_least]
    refine ⟨?_, fun X hX ↦ Set.singleton_subset_iff.mpr (hX ?_)⟩
    · rintro r (rfl | rfl) <;> intro _ <;> exact Set.mem_singleton ThreeAtom.p
    · exact ⟨⟨.p, ∅, {.r}⟩, Or.inr (Set.mem_singleton _), rfl, Set.empty_subset X,
        Set.disjoint_singleton_left.mpr (by simp)⟩
/-- Conventional dependency graphs do not determine answer sets: `program1` and `program2` share
the same `depGraph` yet have distinct unique answer sets `∅` and `{.p}`. -/
theorem exists_programs_same_depGraph_ne_answerSets :
    depGraph program1 = depGraph program2 ∧ IsAnswerSet program1 ∅ ∧ ¬ IsAnswerSet program2 ∅ ∧
      IsAnswerSet program2 {.p} ∧ ¬ IsAnswerSet program1 {.p} := by
  refine ⟨depGraph_program1_eq_program2, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Conjunction Node Representation (CNR) signed digraph of `rules : ι → NormalRule Atom` on
`Atom ⊕ ι` (`.inl a` for literals and `.inr i` for conjunction nodes). -/
def cnrGraph {Atom ι : Type*} (rules : ι → NormalRule Atom) : SignedDigraph (Atom ⊕ ι) where
  pos := { Adj := fun u v ↦ match u, v with
            | .inl a, .inr i => a ∈ (rules i).posBody
            | .inr i, .inl b => (rules i).head = b
            | _, _ => False }
  neg := { Adj := fun u v ↦ match u, v with
            | .inl a, .inr i => a ∈ (rules i).negBody
            | _, _ => False }
/-- Positive edge from literal `.inl a` to conjunction node `.inr i` in `cnrGraph rules`. -/
@[simp, grind =] theorem cnrGraph_pos_adj_inl_inr {Atom ι : Type*} (rules : ι → NormalRule Atom)
    (a : Atom) (i : ι) : (cnrGraph rules).pos.Adj (.inl a) (.inr i) ↔ a ∈ (rules i).posBody := .rfl
/-- Positive edge from conjunction node `.inr i` to literal `.inl b` in `cnrGraph rules`. -/
@[simp, grind =] theorem cnrGraph_pos_adj_inr_inl {Atom ι : Type*} (rules : ι → NormalRule Atom)
    (i : ι) (b : Atom) : (cnrGraph rules).pos.Adj (.inr i) (.inl b) ↔ (rules i).head = b := .rfl
/-- Negative edge from literal `.inl a` to conjunction node `.inr i` in `cnrGraph rules`. -/
@[simp, grind =] theorem cnrGraph_neg_adj_inl_inr {Atom ι : Type*} (rules : ι → NormalRule Atom)
    (a : Atom) (i : ι) : (cnrGraph rules).neg.Adj (.inl a) (.inr i) ↔ a ∈ (rules i).negBody := .rfl
/-- `cnrGraph` is injective on indexed rule families: every rule's head, positive body, and
negative body are uniquely recovered from `cnrGraph rules`. -/
theorem cnrGraph_injective {Atom ι : Type*} :
    Function.Injective (cnrGraph (Atom := Atom) (ι := ι)) := by
  intro rules₁ rules₂ h; funext i; ext a
  · have hadj : (cnrGraph rules₁).pos.Adj (.inr i) (.inl (rules₁ i).head) := rfl
    rw [h] at hadj; exact hadj.symm
  · exact (congrArg (fun G ↦ G.pos.Adj (.inl a) (.inr i)) h).to_iff
  · exact (congrArg (fun G ↦ G.neg.Adj (.inl a) (.inr i)) h).to_iff

/-- Indexed 1-rule presentation of `program1`. -/
def prog1Indexed : Fin 1 → NormalRule ThreeAtom := fun _ ↦ ⟨.p, {.q}, {.r, .p}⟩
/-- Indexed 2-rule presentation of `program2`. -/
def prog2Indexed : Fin 2 → NormalRule ThreeAtom :=
  fun i ↦ if i = 0 then ⟨.p, {.q}, {.p}⟩ else ⟨.p, ∅, {.r}⟩
/-- The CNR graphs of `prog1Indexed` and `prog2Indexed` are non-isomorphic as signed digraphs. -/
theorem not_nonempty_iso_cnrGraph_prog1_prog2 :
    ¬ Nonempty (SignedDigraph.Iso (cnrGraph prog1Indexed) (cnrGraph prog2Indexed)) := by
  rintro ⟨φ⟩
  have hcard := Fintype.card_congr φ.toEquiv
  simp only [Fintype.card_sum, card_threeAtom, Fintype.card_fin] at hcard; omega

/-- Swap positive and negative signs on all edges incident to conjunction nodes `.inr i`. -/
def SignedDigraph.negateConjunctionNodes {Atom ι : Type*} (G : SignedDigraph (Atom ⊕ ι)) :
    SignedDigraph (Atom ⊕ ι) where
  pos := { Adj := fun u v ↦ match u, v with
            | .inl a, .inl b => G.pos.Adj (.inl a) (.inl b)
            | u, v => G.neg.Adj u v }
  neg := { Adj := fun u v ↦ match u, v with
            | .inl a, .inl b => G.neg.Adj (.inl a) (.inl b)
            | u, v => G.pos.Adj u v }
/-- Negating conjunction-incident edges twice recovers the original signed digraph. -/
@[simp] theorem SignedDigraph.negateConjunctionNodes_involutive {Atom ι : Type*}
    (G : SignedDigraph (Atom ⊕ ι)) :
    G.negateConjunctionNodes.negateConjunctionNodes = G := by
  ext u v <;> rcases u with a | i <;> rcases v with b | j <;> rfl

/-- Unary normal program obtained from `rules : ι → NormalRule Atom` by the CNR-to-DG De Morgan
transformation (`h_i :- not C_i.`, `C_i :- not q.` for `q ∈ posBody`, `C_i :- s.` for
`s ∈ negBody`). -/
def cnrTransformedProgram {Atom ι : Type*} (rules : ι → NormalRule Atom) :
    Set (NormalRule (Atom ⊕ ι)) :=
  { r | (∃ i : ι, r = NormalRule.negUnary (.inr i) (.inl (rules i).head)) ∨
        (∃ i : ι, ∃ q ∈ (rules i).posBody, r = NormalRule.negUnary (.inl q) (.inr i)) ∨
        (∃ i : ι, ∃ s ∈ (rules i).negBody, r = NormalRule.posUnary (.inl s) (.inr i)) }
/-- Definitional unfolding of `cnrTransformedProgram`. -/
lemma cnrTransformedProgram_def {Atom ι : Type*} (rules : ι → NormalRule Atom) :
    cnrTransformedProgram rules =
      { r | (∃ i : ι, r = NormalRule.negUnary (.inr i) (.inl (rules i).head)) ∨
            (∃ i : ι, ∃ q ∈ (rules i).posBody, r = NormalRule.negUnary (.inl q) (.inr i)) ∨
            (∃ i : ι, ∃ s ∈ (rules i).negBody, r = NormalRule.posUnary (.inl s) (.inr i)) } := rfl
/-- `cnrTransformedProgram rules` equals `((cnrGraph rules).negateConjunctionNodes).toUnaryProgram
∅`. -/
theorem cnrTransformedProgram_eq_toUnaryProgram {Atom ι : Type*} (rules : ι → NormalRule Atom) :
    cnrTransformedProgram rules = ((cnrGraph rules).negateConjunctionNodes).toUnaryProgram ∅ := by
  ext r
  simp only [cnrTransformedProgram_def, SignedDigraph.mem_toUnaryProgram_iff,
    Set.mem_empty_iff_false, false_and, exists_false, false_or, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, rfl⟩ | ⟨i, q, hq, rfl⟩ | ⟨i, s, hs, rfl⟩)
    · exact .inr ⟨.inr i, .inl (rules i).head, rfl, rfl⟩
    · exact .inr ⟨.inl q, .inr i, hq, rfl⟩
    · exact .inl ⟨.inl s, .inr i, hs, rfl⟩
  · rintro (⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · rcases u with s | i <;> rcases v with b | j <;> try cases huv
      exact .inr (.inr ⟨j, s, huv, rfl⟩)
    · rcases u with q | i <;> rcases v with b | j <;> try cases huv
      · exact .inr (.inl ⟨j, q, huv, rfl⟩)
      · exact .inl ⟨i, rfl⟩
/-- The literal dependency graph of `cnrTransformedProgram rules` equals
`(cnrGraph rules).negateConjunctionNodes`. -/
@[simp, grind =] theorem depGraph_cnrTransformedProgram {Atom ι : Type*}
    (rules : ι → NormalRule Atom) :
    depGraph (cnrTransformedProgram rules) = (cnrGraph rules).negateConjunctionNodes := by
  rw [cnrTransformedProgram_eq_toUnaryProgram, SignedDigraph.depGraph_toUnaryProgram]

private def cnrLiftModel {Atom ι : Type*} (rules : ι → NormalRule Atom) (M : Set Atom) :
    Set (Atom ⊕ ι) :=
  { x | match x with | .inl a => a ∈ M | .inr i => ¬ (rules i).SatisfiesBody M }

private lemma inl_mem_reductConsequence_cnrTransformed_iff {Atom ι : Type*}
    (rules : ι → NormalRule Atom) (M' X' : Set (Atom ⊕ ι)) (a : Atom) :
    Sum.inl a ∈ reductConsequence (cnrTransformedProgram rules) M' X' ↔
      ∃ i : ι, (rules i).head = a ∧ Sum.inr i ∉ M' := by
  rw [cnrTransformedProgram_eq_toUnaryProgram,
    SignedDigraph.mem_reductConsequence_toUnaryProgram_iff]
  simp only [Set.mem_empty_iff_false, false_or]
  refine ⟨?_, fun ⟨i, hi, hiM⟩ ↦ .inr ⟨.inr i, hiM, hi⟩⟩
  rintro (⟨s | i, _, huv⟩ | ⟨q | i, huM, huv⟩)
  · cases huv
  · cases huv
  · cases huv
  · exact ⟨i, huv, huM⟩

private lemma inr_mem_reductConsequence_cnrTransformed_iff {Atom ι : Type*}
    (rules : ι → NormalRule Atom) (M' X' : Set (Atom ⊕ ι)) (i : ι) :
    Sum.inr i ∈ reductConsequence (cnrTransformedProgram rules) M' X' ↔
      (∃ q ∈ (rules i).posBody, Sum.inl q ∉ M') ∨
        (∃ s ∈ (rules i).negBody, Sum.inl s ∈ X') := by
  rw [cnrTransformedProgram_eq_toUnaryProgram,
    SignedDigraph.mem_reductConsequence_toUnaryProgram_iff]
  simp only [Set.mem_empty_iff_false, false_or]
  refine ⟨?_, ?_⟩
  · rintro (⟨s | j, huX, huv⟩ | ⟨q | j, huM, huv⟩)
    · exact .inr ⟨s, huv, huX⟩
    · cases huv
    · exact .inl ⟨q, huv, huM⟩
    · cases huv
  · rintro (⟨q, hq, hqM⟩ | ⟨s, hs, hsX⟩)
    · exact .inr ⟨.inl q, hqM, hq⟩
    · exact .inl ⟨.inl s, hsX, hs⟩

private lemma leastReductModel_cnrTransformedProgram_eq {Atom ι : Type*}
    (rules : ι → NormalRule Atom) (M' : Set (Atom ⊕ ι)) :
    leastReductModel (cnrTransformedProgram rules) M' =
      reductConsequence (cnrTransformedProgram rules) M'
        (reductConsequence (cnrTransformedProgram rules) M' ∅) := by
  let f := reductConsequence (cnrTransformedProgram rules) M'
  have hf_two : f (f (f ∅)) = f (f ∅) := by
    ext (a | i) <;> simp only [f, inl_mem_reductConsequence_cnrTransformed_iff,
      inr_mem_reductConsequence_cnrTransformed_iff]
  refine Set.Subset.antisymm (leastReductModel_le hf_two.le) ?_
  have h1 : f ∅ ⊆ leastReductModel (cnrTransformedProgram rules) M' := by
    rw [← reductConsequence_leastReductModel]; exact f.mono (Set.empty_subset _)
  rw [← reductConsequence_leastReductModel]; exact f.mono h1

private lemma isAnswerSet_cnrTransformedProgram_iff {Atom ι : Type*} (rules : ι → NormalRule Atom)
    (M' : Set (Atom ⊕ ι)) :
    IsAnswerSet (cnrTransformedProgram rules) M' ↔
      IsSupportedModel (Set.range rules) (Sum.inl ⁻¹' M') ∧
        M' = cnrLiftModel rules (Sum.inl ⁻¹' M') := by
  classical
  let M : Set Atom := Sum.inl ⁻¹' M'
  have hnot_body (i : ι) :
      ((∃ q ∈ (rules i).posBody, q ∉ M) ∨ (∃ s ∈ (rules i).negBody, s ∈ M)) ↔
        ¬ (rules i).SatisfiesBody M := by
    rw [NormalRule.satisfiesBody_iff, not_and_or, Set.not_subset, Set.not_disjoint_iff]
  rw [isAnswerSet_iff, leastReductModel_cnrTransformedProgram_eq]
  constructor
  · intro hEq
    have hinl (a : Atom) : (∃ i : ι, (rules i).head = a ∧ Sum.inr i ∉ M') ↔ a ∈ M :=
      (inl_mem_reductConsequence_cnrTransformed_iff rules M' _ a).symm.trans
        (Set.ext_iff.mp hEq (Sum.inl a))
    have hinr (i : ι) : Sum.inr i ∈ M' ↔ ¬ (rules i).SatisfiesBody M := by
      have hi := Set.ext_iff.mp hEq (Sum.inr i)
      simp only [inr_mem_reductConsequence_cnrTransformed_iff,
        inl_mem_reductConsequence_cnrTransformed_iff] at hi
      exact hi.symm.trans ((or_congr Iff.rfl
        (exists_congr fun s ↦ and_congr_right fun _ ↦ hinl s)).trans (hnot_body i))
    refine ⟨(isSupportedModel_iff _ M).mpr fun a ↦ (iff_congr ?_ Iff.rfl).mpr (hinl a), ?_⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl, hsat⟩; exact ⟨i, rfl, fun hiM ↦ (hinr i).mp hiM hsat⟩
      · rintro ⟨i, rfl, hiM⟩
        exact ⟨rules i, ⟨i, rfl⟩, rfl, by_contra fun hnsat ↦ hiM ((hinr i).mpr hnsat)⟩
    · ext (a | i); exacts [.rfl, hinr i]
  · rintro ⟨hsupp, hM'⟩
    have hinr (i : ι) : Sum.inr i ∈ M' ↔ ¬ (rules i).SatisfiesBody M :=
      Set.ext_iff.mp hM' (Sum.inr i)
    have hinl (a : Atom) : (∃ i : ι, (rules i).head = a ∧ Sum.inr i ∉ M') ↔ a ∈ M := by
      rw [← (isSupportedModel_iff (Set.range rules) M).mp hsupp a]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl, hiM⟩
        exact ⟨rules i, ⟨i, rfl⟩, rfl, by_contra fun hnsat ↦ hiM ((hinr i).mpr hnsat)⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl, hsat⟩; exact ⟨i, rfl, fun hiM ↦ (hinr i).mp hiM hsat⟩
    ext (a | i)
    · simp only [inl_mem_reductConsequence_cnrTransformed_iff]; exact hinl a
    · simp only [inr_mem_reductConsequence_cnrTransformed_iff,
        inl_mem_reductConsequence_cnrTransformed_iff]
      exact (or_congr Iff.rfl (exists_congr fun s ↦ and_congr_right fun _ ↦ hinl s)).trans
        ((hnot_body i).trans (hinr i).symm)

/-- **Unconditional CNR-to-DG Supported-Model Equivalence**: `M` is a supported model of
`Set.range rules` iff `M` is the `Sum.inl` preimage of an answer set of `cnrTransformedProgram
rules`. -/
theorem cnrTransformedProgram_supportedModel_iff {Atom ι : Type*} (rules : ι → NormalRule Atom)
    (M : Set Atom) :
    IsSupportedModel (Set.range rules) M ↔
      ∃ M' : Set (Atom ⊕ ι), IsAnswerSet (cnrTransformedProgram rules) M' ∧
        Sum.inl ⁻¹' M' = M :=
  ⟨fun hsupp ↦ ⟨cnrLiftModel rules M,
      (isAnswerSet_cnrTransformedProgram_iff rules _).mpr ⟨hsupp, rfl⟩, rfl⟩,
    fun ⟨M', hM', hEq⟩ ↦ hEq ▸ ((isAnswerSet_cnrTransformedProgram_iff rules M').mp hM').1⟩

/-- **Unconditional Forward CNR-to-DG Soundness**: every answer set `M` of `Set.range rules` lifts
to a unique answer set `M'` of `cnrTransformedProgram rules` with `Sum.inl ⁻¹' M' = M`. -/
theorem cnrTransformedProgram_existsUnique_of_isAnswerSet {Atom ι : Type*}
    (rules : ι → NormalRule Atom) {M : Set Atom} (hM : IsAnswerSet (Set.range rules) M) :
    ∃! M' : Set (Atom ⊕ ι), IsAnswerSet (cnrTransformedProgram rules) M' ∧
      Sum.inl ⁻¹' M' = M :=
  ⟨cnrLiftModel rules M,
    ⟨(isAnswerSet_cnrTransformedProgram_iff rules _).mpr ⟨hM.isSupportedModel, rfl⟩, rfl⟩,
    fun M' ⟨hM', hEq⟩ ↦ hEq ▸ ((isAnswerSet_cnrTransformedProgram_iff rules M').mp hM').2⟩

/-- Single-rule normal program `{ p :- q, not r. }`. -/
def fig3Program : Set (NormalRule ThreeAtom) := {⟨.p, {.q}, {.r}⟩}
/-- Unit-indexed presentation of `fig3Program`. -/
def fig3Indexed : Unit → NormalRule ThreeAtom := fun _ ↦ ⟨.p, {.q}, {.r}⟩
/-- `fig3Program` (`p :- q, not r.`) has unique answer set `∅`. -/
@[simp] theorem isAnswerSet_fig3_iff (M : Set ThreeAtom) :
    IsAnswerSet fig3Program M ↔ M = ∅ := by
  rw [isAnswerSet_iff, leastReductModel_eq_empty_of_no_empty_posBody, eq_comm]
  rintro _ rfl hpos -; exact hpos (Set.mem_singleton ThreeAtom.q)
/-- Projected answer sets of `cnrTransformedProgram fig3Indexed` coincide uniquely with `∅`. -/
theorem cnrTransformed_fig3_proj_iff (M : Set ThreeAtom) :
    (∃ M', IsAnswerSet (cnrTransformedProgram fig3Indexed) M' ∧ Sum.inl ⁻¹' M' = M) ↔ M = ∅ := by
  have hrng : Set.range fig3Indexed = fig3Program := by
    ext r; simp [fig3Indexed, fig3Program, eq_comm]
  rw [← cnrTransformedProgram_supportedModel_iff, hrng]
  refine ⟨fun hsupp ↦ Set.eq_empty_iff_forall_notMem.mpr fun a haM ↦ ?_, fun hEq ↦ ?_⟩
  · rcases hsupp.symm ▸ haM with ⟨_, rfl, rfl, hpos, -⟩
    rcases hsupp.symm ▸ hpos (Set.mem_singleton ThreeAtom.q) with ⟨_, rfl, heq, -⟩; cases heq
  · subst hEq; ext a; simp [fig3Program]

/-- A normal program `P` is tight if its positive dependency relation `(depGraph P).pos.Adj` is
well-founded. -/
def IsTight {Atom : Type*} (P : Set (NormalRule Atom)) : Prop :=
  WellFounded (fun u v ↦ (depGraph P).pos.Adj u v)
/-- Definitional unfolding of `IsTight`. -/
lemma isTight_def {Atom : Type*} (P : Set (NormalRule Atom)) :
    IsTight P = WellFounded (fun u v ↦ (depGraph P).pos.Adj u v) := rfl
/-- Every tight normal program has an acyclic positive dependency digraph. -/
theorem IsTight.isAcyclic_pos {Atom : Type*} {P : Set (NormalRule Atom)} (h : IsTight P) :
    (depGraph P).pos.IsAcyclic := fun v hv ↦ by
  have hAcc : Acc (Relation.TransGen (depGraph P).pos.Adj) v := h.transGen.apply v
  induction hAcc with | intro x _ ih => exact ih x hv hv
/-- On a finite atom alphabet, `IsTight P` is equivalent to `(depGraph P).pos.IsAcyclic`. -/
theorem isTight_iff_isAcyclic_pos {Atom : Type*} [Finite Atom] {P : Set (NormalRule Atom)} :
    IsTight P ↔ (depGraph P).pos.IsAcyclic := by
  refine ⟨IsTight.isAcyclic_pos, fun h ↦ ?_⟩
  let R := Relation.TransGen (depGraph P).pos.Adj
  have : IsTrans Atom R := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl R := ⟨h⟩
  exact Subrelation.wf (fun hadj ↦ Relation.TransGen.single hadj)
    (Finite.wellFounded_of_trans_of_irrefl R)

/-- **Fages' Theorem**: on any tight normal program `P`, answer sets equal supported models. -/
theorem isAnswerSet_iff_isSupportedModel_of_isTight {Atom : Type*} {P : Set (NormalRule Atom)}
    (hTight : IsTight P) (M : Set Atom) :
    IsAnswerSet P M ↔ IsSupportedModel P M := by
  refine ⟨IsAnswerSet.isSupportedModel, fun hsupp ↦ ?_⟩
  have hle : leastReductModel P M ⊆ M :=
    leastReductModel_le ((reductConsequence_self_eq_immediateConsequence P M).trans hsupp).le
  refine Set.Subset.antisymm hle fun a haM ↦ ?_
  induction a using hTight.induction with
  | h a ih =>
    rcases (hsupp.symm ▸ haM : a ∈ immediateConsequence P M) with ⟨r, hrP, rfl, hpos, hneg⟩
    exact mem_leastReductModel_of_rule hrP (fun u hu ↦ ih u ⟨r, hrP, rfl, hu⟩ (hpos hu)) hneg

/-- **Repaired CNR-to-DG Answer-Set Equivalence**: when `Set.range rules` is tight, `M` is an
answer set of `Set.range rules` iff `M` is the `Sum.inl` preimage of an answer set of
`cnrTransformedProgram rules`. -/
theorem cnrTransformedProgram_answerSet_iff_of_isTight {Atom ι : Type*}
    {rules : ι → NormalRule Atom} (hTight : IsTight (Set.range rules)) (M : Set Atom) :
    IsAnswerSet (Set.range rules) M ↔
      ∃ M' : Set (Atom ⊕ ι), IsAnswerSet (cnrTransformedProgram rules) M' ∧
        Sum.inl ⁻¹' M' = M := by
  rw [isAnswerSet_iff_isSupportedModel_of_isTight hTight, cnrTransformedProgram_supportedModel_iff]

/-- Indexed 3-rule multi-literal positive-cycle program `{ r., p :- q, r., q :- p, r. }`. -/
def posCycleMultiIndexed : Fin 3 → NormalRule ThreeAtom
  | 0 => NormalRule.fact .r | 1 => ⟨.p, {.q, .r}, ∅⟩ | 2 => ⟨.q, {.p, .r}, ∅⟩
/-- `{ r., p :- q, r., q :- p, r. }` has `{.r}` as its unique answer set. -/
theorem isAnswerSet_posCycleMulti_iff (M : Set ThreeAtom) :
    IsAnswerSet (Set.range posCycleMultiIndexed) M ↔ M = {.r} := by
  have hlfp : leastReductModel (Set.range posCycleMultiIndexed) M = {.r} := by
    refine Set.Subset.antisymm (leastReductModel_le ?_) (Set.singleton_subset_iff.mpr
      (mem_leastReductModel_of_rule (r := posCycleMultiIndexed 0) ⟨0, rfl⟩
        (Set.empty_subset _) (Set.disjoint_left.mpr fun _ h ↦ h.elim)))
    rintro a ⟨_, ⟨i, rfl⟩, rfl, hpos, -⟩
    fin_cases i
    · exact Set.mem_singleton ThreeAtom.r
    · dsimp only [posCycleMultiIndexed] at hpos; have hq := hpos (Set.mem_insert _ _); simp at hq
    · dsimp only [posCycleMultiIndexed] at hpos; have hp := hpos (Set.mem_insert _ _); simp at hp
  rw [isAnswerSet_iff, hlfp, eq_comm]

/-- Multi-literal positive-cycle counterexample: `{ r., p :- q, r., q :- p, r. }` has unique
answer set `{.r}`, whereas `cnrTransformedProgram posCycleMultiIndexed` admits an answer set whose
`Sum.inl` preimage is `{.r, .p, .q}`. -/
theorem cnr_positive_cycle_multi_counterexample :
    (∀ M, IsAnswerSet (Set.range posCycleMultiIndexed) M ↔ M = {.r}) ∧
      (∃ M', IsAnswerSet (cnrTransformedProgram posCycleMultiIndexed) M' ∧
        Sum.inl ⁻¹' M' = ({.r, .p, .q} : Set ThreeAtom) ∧
        ¬ IsAnswerSet (Set.range posCycleMultiIndexed) ({.r, .p, .q} : Set ThreeAtom)) := by
  refine ⟨isAnswerSet_posCycleMulti_iff, ?_⟩
  have hsupp :
      IsSupportedModel (Set.range posCycleMultiIndexed) ({.r, .p, .q} : Set ThreeAtom) := by
    rw [isSupportedModel_iff]; intro a
    have ha_mem : a ∈ ({.r, .p, .q} : Set ThreeAtom) := by cases a <;> simp
    simp only [ha_mem, iff_true]
    cases a
    · exact ⟨posCycleMultiIndexed 1, ⟨1, rfl⟩, rfl, by simp [posCycleMultiIndexed,
        Set.insert_subset_iff]⟩
    · exact ⟨posCycleMultiIndexed 2, ⟨2, rfl⟩, rfl, by simp [posCycleMultiIndexed,
        Set.insert_subset_iff]⟩
    · exact ⟨posCycleMultiIndexed 0, ⟨0, rfl⟩, rfl, NormalRule.satisfiesBody_fact .r _⟩
  obtain ⟨M', hM', hpre⟩ :=
    (cnrTransformedProgram_supportedModel_iff posCycleMultiIndexed {.r, .p, .q}).mp hsupp
  refine ⟨M', hM', hpre, fun hAns ↦ ?_⟩
  have hp : ThreeAtom.p ∈ ({.r} : Set ThreeAtom) :=
    (isAnswerSet_posCycleMulti_iff _).mp hAns ▸ (by simp)
  simp at hp

/-- Two-element propositional atom alphabet `{p, q}` for the minimal 2-cycle counterexample. -/
inductive TwoAtom : Type | p | q deriving DecidableEq, Repr
/-- Explicit `Fintype` instance on `TwoAtom`. -/
instance instFintypeTwoAtom : Fintype TwoAtom where
  elems := {.p, .q}
  complete := by rintro (_ | _) <;> simp
/-- Indexed 2-rule positive-cycle program `{ p :- q., q :- p. }` over `TwoAtom`. -/
def posCycleTwoIndexed : Fin 2 → NormalRule TwoAtom
  | 0 => NormalRule.posUnary .q .p | 1 => NormalRule.posUnary .p .q
/-- `{ p :- q., q :- p. }` has `∅` as its unique answer set. -/
theorem isAnswerSet_posCycleTwo_iff (M : Set TwoAtom) :
    IsAnswerSet (Set.range posCycleTwoIndexed) M ↔ M = ∅ := by
  rw [isAnswerSet_iff, leastReductModel_eq_empty_of_no_empty_posBody, eq_comm]
  rintro _ ⟨i, rfl⟩ hpos -
  fin_cases i <;> dsimp only [posCycleTwoIndexed, NormalRule.posUnary_posBody] at hpos
  · exact hpos (Set.mem_singleton TwoAtom.q)
  · exact hpos (Set.mem_singleton TwoAtom.p)

/-- Two-atom positive-cycle counterexample: `{ p :- q., q :- p. }` has unique answer set `∅`,
whereas `cnrTransformedProgram posCycleTwoIndexed` admits an answer set projecting to `{.p, .q}`. -/
theorem cnr_positive_cycle_two_counterexample :
    (∀ M, IsAnswerSet (Set.range posCycleTwoIndexed) M ↔ M = ∅) ∧
      (∃ M', IsAnswerSet (cnrTransformedProgram posCycleTwoIndexed) M' ∧
        Sum.inl ⁻¹' M' = ({.p, .q} : Set TwoAtom) ∧
        ¬ IsAnswerSet (Set.range posCycleTwoIndexed) ({.p, .q} : Set TwoAtom)) := by
  refine ⟨isAnswerSet_posCycleTwo_iff, ?_⟩
  have hsupp : IsSupportedModel (Set.range posCycleTwoIndexed) ({.p, .q} : Set TwoAtom) := by
    rw [isSupportedModel_iff]; intro a
    have ha_mem : a ∈ ({.p, .q} : Set TwoAtom) := by cases a <;> simp
    simp only [ha_mem, iff_true]
    cases a
    · exact ⟨posCycleTwoIndexed 0, ⟨0, rfl⟩, rfl, by simp [posCycleTwoIndexed]⟩
    · exact ⟨posCycleTwoIndexed 1, ⟨1, rfl⟩, rfl, by simp [posCycleTwoIndexed]⟩
  obtain ⟨M', hM', hpre⟩ :=
    (cnrTransformedProgram_supportedModel_iff posCycleTwoIndexed {.p, .q}).mp hsupp
  exact ⟨M', hM', hpre, fun hAns ↦
    ((isAnswerSet_posCycleTwo_iff _).mp hAns ▸ Set.mem_insert TwoAtom.p {TwoAtom.q} :
      TwoAtom.p ∈ (∅ : Set TwoAtom))⟩

end CNRTransformation

/-! ### Section 4: Headed and Headless Constraint Representations -/
section ConstraintRepresentations
variable {Atom : Type*}

/-- Push a normal rule forward along a map on atoms. -/
def NormalRule.map {Atom' : Type*} (f : Atom → Atom') (r : NormalRule Atom) : NormalRule Atom' :=
  ⟨f r.head, f '' r.posBody, f '' r.negBody⟩
/-- Encode a headless constraint `c` as a normal rule on `Atom ⊕ Unit` with head `.inr ()`. -/
def ConstraintRule.toHeadedRule (c : ConstraintRule Atom) : NormalRule (Atom ⊕ Unit) :=
  ⟨.inr (), Sum.inl '' c.posBody, Sum.inl '' c.negBody⟩
/-- Encode a full ASP program `prog` as a normal program on `Atom ⊕ Unit` by lifting `prog.rules`
to `.inl` and sending each `c ∈ prog.constraints` to `c.toHeadedRule` with head `.inr ()`. -/
def encodeHeadlessConstraints (prog : ASPProgram Atom) : Set (NormalRule (Atom ⊕ Unit)) :=
  (NormalRule.map Sum.inl '' prog.rules) ∪ (ConstraintRule.toHeadedRule '' prog.constraints)

private lemma inl_mem_reductConsequence_encodeHeadless_iff (prog : ASPProgram Atom)
    (M' X' : Set (Atom ⊕ Unit)) (a : Atom) :
    Sum.inl a ∈ reductConsequence (encodeHeadlessConstraints prog) M' X' ↔
      a ∈ reductConsequence prog.rules (Sum.inl ⁻¹' M') (Sum.inl ⁻¹' X') := by
  simp only [mem_reductConsequence_iff, encodeHeadlessConstraints, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨_, (⟨r, hr, rfl⟩ | ⟨c, _, rfl⟩), hhead, hpos, hneg⟩
    · injection hhead with hEq; subst hEq
      rw [NormalRule.map, Set.image_subset_iff] at hpos
      rw [NormalRule.map, Set.disjoint_left] at hneg
      exact ⟨r, hr, rfl, hpos, Set.disjoint_left.mpr fun x hx hxM ↦ hneg ⟨x, hx, rfl⟩ hxM⟩
    · cases hhead
  · rintro ⟨r, hr, rfl, hpos, hneg⟩
    refine ⟨r.map Sum.inl, .inl ⟨r, hr, rfl⟩, rfl, Set.image_subset_iff.mpr hpos, ?_⟩
    rw [NormalRule.map, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxM; exact Set.disjoint_left.mp hneg hx hxM

private lemma inr_mem_reductConsequence_encodeHeadless_iff (prog : ASPProgram Atom)
    (M' X' : Set (Atom ⊕ Unit)) :
    Sum.inr () ∈ reductConsequence (encodeHeadlessConstraints prog) M' X' ↔
      ∃ c ∈ prog.constraints,
        c.posBody ⊆ Sum.inl ⁻¹' X' ∧ Disjoint c.negBody (Sum.inl ⁻¹' M') := by
  simp only [mem_reductConsequence_iff, encodeHeadlessConstraints, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨_, (⟨r, _, rfl⟩ | ⟨c, hc, rfl⟩), hhead, hpos, hneg⟩
    · cases hhead
    · rw [ConstraintRule.toHeadedRule, Set.image_subset_iff] at hpos
      rw [ConstraintRule.toHeadedRule, Set.disjoint_left] at hneg
      exact ⟨c, hc, hpos, Set.disjoint_left.mpr fun x hx hxM ↦ hneg ⟨x, hx, rfl⟩ hxM⟩
  · rintro ⟨c, hc, hpos, hneg⟩
    refine ⟨c.toHeadedRule, .inr ⟨c, hc, rfl⟩, rfl, Set.image_subset_iff.mpr hpos, ?_⟩
    rw [ConstraintRule.toHeadedRule, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxM; exact Set.disjoint_left.mp hneg hx hxM

/-- Exact soundness and completeness of headless constraint encoding: `M` is an answer set of
`prog` iff `encodeHeadlessConstraints prog` admits an answer set `M'` with `.inr () ∉ M'` and
`Sum.inl ⁻¹' M' = M`. -/
theorem isAnswerSet_encodeHeadlessConstraints_iff (prog : ASPProgram Atom) (M : Set Atom) :
    prog.IsAnswerSet M ↔
      ∃ M' : Set (Atom ⊕ Unit), IsAnswerSet (encodeHeadlessConstraints prog) M' ∧
        Sum.inr () ∉ M' ∧ Sum.inl ⁻¹' M' = M := by
  constructor
  · rintro ⟨hAns, hCon⟩
    have hpreM : Sum.inl ⁻¹' (Sum.inl '' M : Set (Atom ⊕ Unit)) = M :=
      Set.preimage_image_eq M Sum.inl_injective
    refine ⟨Sum.inl '' M, ?_, ?_, hpreM⟩
    · rw [isAnswerSet_iff_least, ← reductConsequence_self_subset_iff_isClassicalModel]
      refine ⟨?_, fun X' hX' ↦ ?_⟩
      · rintro (a | ⟨⟩) hx
        · rw [inl_mem_reductConsequence_encodeHeadless_iff, hpreM,
            reductConsequence_self_eq_immediateConsequence] at hx
          exact ⟨a, hAns.isSupportedModel.le hx, rfl⟩
        · rw [inr_mem_reductConsequence_encodeHeadless_iff, hpreM] at hx
          rcases hx with ⟨c, hc, hpos, hneg⟩; exact (hCon c hc ⟨hpos, hneg⟩).elim
      · have hsubX : reductConsequence prog.rules M (Sum.inl ⁻¹' X') ⊆ Sum.inl ⁻¹' X' := fun a ha ↦
          hX' ((inl_mem_reductConsequence_encodeHeadless_iff prog _ X' a).mpr (hpreM.symm ▸ ha))
        have hMX := ((isAnswerSet_iff_least prog.rules M).mp hAns).2 _ hsubX
        rintro _ ⟨a, haM, rfl⟩; exact hMX haM
    · rintro ⟨_, _, hEq⟩; cases hEq
  · rintro ⟨M', hAns', hnotInr, rfl⟩
    let M₀ : Set Atom := Sum.inl ⁻¹' M'
    have hfix' : reductConsequence (encodeHeadlessConstraints prog) M' M' = M' :=
      (reductConsequence_self_eq_immediateConsequence _ _).trans hAns'.isSupportedModel
    have hfixM : reductConsequence prog.rules M₀ M₀ = M₀ := by
      ext a; rw [← inl_mem_reductConsequence_encodeHeadless_iff, hfix']; rfl
    have hCon : ∀ c ∈ prog.constraints, c.HoldsIn M₀ := fun c hc ⟨hp, hn⟩ ↦ hnotInr
      (hfix' ▸ (inr_mem_reductConsequence_encodeHeadless_iff prog M' M').mpr ⟨c, hc, hp, hn⟩)
    refine ⟨?_, hCon⟩
    rw [isAnswerSet_iff_least, ← reductConsequence_self_subset_iff_isClassicalModel]
    refine ⟨hfixM.le, fun X hX ↦ ?_⟩
    let X' : Set (Atom ⊕ Unit) := Sum.inl '' (X ∩ M₀)
    have hpreX' : Sum.inl ⁻¹' X' = X ∩ M₀ := Set.preimage_image_eq _ Sum.inl_injective
    have hpre' : reductConsequence (encodeHeadlessConstraints prog) M' X' ⊆ X' := by
      rintro (a | ⟨⟩) hx
      · rw [inl_mem_reductConsequence_encodeHeadless_iff, hpreX'] at hx
        exact ⟨a, ⟨((reductConsequence prog.rules M₀).mono Set.inter_subset_left).trans hX hx,
          ((reductConsequence prog.rules M₀).mono Set.inter_subset_right).trans hfixM.le hx⟩, rfl⟩
      · rw [inr_mem_reductConsequence_encodeHeadless_iff, hpreX'] at hx
        rcases hx with ⟨c, hc, hp, hn⟩
        exact (hCon c hc ⟨hp.trans Set.inter_subset_right, hn⟩).elim
    intro a haM₀
    have haX' : a ∈ Sum.inl ⁻¹' X' := ((isAnswerSet_iff_least _ M').mp hAns').2 X' hpre' haM₀
    rw [hpreX'] at haX'; exact haX'.1

/-- Headed constraint program `{ p :- not q, not r, not p. }`. -/
def program3 : Set (NormalRule ThreeAtom) := {⟨.p, ∅, {.q, .r, .p}⟩}
/-- Headless constraint program `{ :- not q, not r. }` with no normal rules. -/
def program4 : ASPProgram ThreeAtom := ⟨∅, {⟨∅, {.q, .r}⟩}⟩

/-- Standalone `program3` (`p :- not q, not r, not p.`) is unsatisfiable. -/
@[simp] theorem not_isAnswerSet_program3 (M : Set ThreeAtom) : ¬ IsAnswerSet program3 M := by
  intro h
  have hfix : immediateConsequence program3 M = M := h.isSupportedModel
  have hsub : M ⊆ {.p} := by
    rw [← hfix]; rintro a ⟨_, rfl, rfl, -⟩; exact Set.mem_singleton ThreeAtom.p
  by_cases hp : ThreeAtom.p ∈ M
  · have hlfp : leastReductModel program3 M = ∅ :=
      leastReductModel_eq_empty_of_no_empty_posBody fun _ hr _ hneg ↦ by
        rcases Set.mem_singleton_iff.mp hr with rfl
        exact Set.disjoint_left.mp hneg (by simp) hp
    rw [isAnswerSet_iff, hlfp] at h; rw [← h] at hp; exact hp
  · have hempty : M = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      hp (Set.mem_singleton_iff.mp (hsub ha) ▸ ha)
    subst hempty
    have hp_mem : ThreeAtom.p ∈ (∅ : Set ThreeAtom) := by
      rw [← hfix]
      exact ⟨⟨.p, ∅, {.q, .r, .p}⟩, Set.mem_singleton _, rfl, Set.empty_subset _,
        Set.disjoint_right.mpr fun _ h' ↦ h'.elim⟩
    exact hp_mem

/-- Standalone `program4` (`:- not q, not r.`) is unsatisfiable. -/
theorem not_isAnswerSet_program4 (M : Set ThreeAtom) : ¬ program4.IsAnswerSet M := by
  rintro ⟨hAns, hCon⟩
  have hlfp : leastReductModel (∅ : Set (NormalRule ThreeAtom)) M = ∅ :=
    leastReductModel_eq_empty_of_no_empty_posBody fun _ hr _ _ ↦ hr
  have hM : M = ∅ := by rw [program4, isAnswerSet_iff, hlfp] at hAns; exact hAns.symm
  subst hM
  exact hCon ⟨∅, {.q, .r}⟩ (Set.mem_singleton _)
    ⟨Set.empty_subset _, Set.disjoint_right.mpr fun _ h ↦ h.elim⟩

/-- Adding `NormalRule.fact .p` to `program3` yields `{.p}` as the unique answer set. -/
@[simp] theorem isAnswerSet_insert_fact_program3_iff (M : Set ThreeAtom) :
    IsAnswerSet (insert (NormalRule.fact ThreeAtom.p) program3) M ↔ M = {.p} := by
  constructor
  · intro h
    have hp : ThreeAtom.p ∈ M := mem_of_fact_mem_of_isAnswerSet (Set.mem_insert _ _) h
    have hsub : M ⊆ {.p} := by
      rw [← h.isSupportedModel]
      rintro a ⟨r, (rfl | hr3), rfl, -⟩
      · exact Set.mem_singleton ThreeAtom.p
      · rcases Set.mem_singleton_iff.mp hr3 with rfl; exact Set.mem_singleton ThreeAtom.p
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hp)
  · rintro rfl
    rw [isAnswerSet_iff_least]
    refine ⟨?_, fun X hX ↦ Set.singleton_subset_iff.mpr (hX ?_)⟩
    · rintro r (rfl | hr3)
      · exact (NormalRule.holdsIn_fact ThreeAtom.p {ThreeAtom.p}).mpr
          (Set.mem_singleton ThreeAtom.p)
      · rcases Set.mem_singleton_iff.mp hr3 with rfl; exact fun _ ↦ Set.mem_singleton ThreeAtom.p
    · exact ⟨NormalRule.fact ThreeAtom.p, Set.mem_insert _ _, rfl, Set.empty_subset X,
        Set.disjoint_left.mpr fun _ h ↦ h.elim⟩

/-- Adding `NormalRule.fact .p` to the headless constraint `program4` leaves it unsatisfiable. -/
theorem not_isAnswerSet_program4_with_fact (M : Set ThreeAtom) :
    ¬ ({ program4 with rules := {NormalRule.fact ThreeAtom.p} } :
        ASPProgram ThreeAtom).IsAnswerSet M := by
  rintro ⟨hAns, hCon⟩
  have hlfp :
      leastReductModel ({NormalRule.fact ThreeAtom.p} : Set (NormalRule ThreeAtom)) M = {.p} := by
    refine Set.Subset.antisymm (leastReductModel_le ?_) (Set.singleton_subset_iff.mpr
      (mem_leastReductModel_of_rule (r := NormalRule.fact ThreeAtom.p) (Set.mem_singleton _)
        (Set.empty_subset _) (Set.disjoint_left.mpr fun _ h ↦ h.elim)))
    rintro a ⟨r, hr, rfl, -⟩
    rcases Set.mem_singleton_iff.mp hr with rfl; exact Set.mem_singleton ThreeAtom.p
  have hM : M = {.p} := by rw [isAnswerSet_iff, hlfp] at hAns; exact hAns.symm
  subst hM
  refine hCon ⟨∅, {.q, .r}⟩ (Set.mem_singleton _) ⟨Set.empty_subset _, ?_⟩
  rw [Set.disjoint_left]
  rintro a ha hp; rcases Set.mem_singleton_iff.mp hp with rfl; simp at ha

end ConstraintRepresentations
end Papers.arxiv_2109_08681
