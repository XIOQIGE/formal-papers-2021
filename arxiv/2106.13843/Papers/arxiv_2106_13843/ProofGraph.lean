module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cuconato, Jefferson de Barros Santos,
   Edward Hermann Haeusler, "A logical framework with a graph meta-language", arXiv:2106.13843,
   https://arxiv.org/abs/2106.13843. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2106_13843.LabeledPropertyGraph
public import Papers.arxiv_2106_13843.MinimalEmbedding
public import Papers.arxiv_2106_13843.RelativeFormulaRef

/-!
# Formula DAGs, Proof Graph Representation, and Figure 3 Example

Formalizes the graph backend proof representation of Section 2.4 (`sec:proof-representation`,
`main.tex:319-340`) and the concrete Natural Deduction proof example of Figure 3
(`main.tex:394-422`) of `arXiv:2106.13843` as concrete `LabeledPropertyGraph` instances over
canonical `Cslib.Logic.PL.Proposition` and `Cslib.Logic.PL.NaturalDeduction.Derivation`.

## Main definitions

* `Papers.arxiv_2106_13843.SubformulaClosed`: subformula-closure predicate on finite formula
  sets.
* `Papers.arxiv_2106_13843.GraphLabel`, `NDRuleName`, `PremiseRole`, `ProofPropKey`,
  `ProofPropVal`: label and key-value property vocabularies for GLF proof graphs.
* `Papers.arxiv_2106_13843.FormulaEdge`, `formulaDAG`: maximally shared directed acyclic
  formula graph as a `LabeledPropertyGraph` (`main.tex:325-332`).
* `Papers.arxiv_2106_13843.derivationSubformulas`, `DedNode`, `ProofEdge`,
  `proofGraphOfDerivation`: complete GLF proof graph combining the shared formula DAG with the
  upside-down deduction tree (`main.tex:334-340`).
* `Papers.arxiv_2106_13843.fig3Formula`, `fig3Derivation`: Figure 3's Natural Deduction proof
  of `((A ∧ B) → C) → (B → (A → C))` (`main.tex:398-412`).

## Main results

* `formulaDAG_isAcyclic`: every formula DAG is acyclic (`main.tex:326`).
* `formulaDAG_inEdges_empty_iff`: nullary (atomic/falsum) formula nodes are characterized by
  the absence of incoming formula-building edges (`main.tex:328`).
* `formulaDAG_node_eq_of_labels_and_inEdges`: a formula node is uniquely determined by its
  vertex label and ordered incoming formula edges.
* `proofGraph_isAcyclic`: every compiled GLF proof LPG is acyclic.
* `proofGraph_unique_derives_edge`: every deduction node has a unique outgoing `derives` edge
  pointing to its derived formula node (`main.tex:335`).
* `proofGraph_premise_count`: each deduction node's premise edge count matches its rule arity
  (`main.tex:336-337`).
* `fig3_derivable_ipl`, `fig3_derivable_cpl`, `fig3_subformula_sharing`, `fig3_impE_node_spec`:
  verified properties of Figure 3's proof and its compiled GLF proof graph (`main.tex:339`,
  `394-422`).
-/

public section

namespace Papers.arxiv_2106_13843

open Cslib.Logic.PL
open Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.InferenceSystem

section Vocabulary

universe u

/-- Rule names labeling deduction nodes in GLF proof graphs (`main.tex:336`). -/
inductive NDRuleName : Type where
  /-- Axiom leaf. -/
  | ax
  /-- Assumption leaf. -/
  | ass
  /-- Ex falso quodlibet (`⊥E`). -/
  | efq
  /-- Conjunction introduction (`∧I`). -/
  | andI
  /-- Left conjunction elimination (`∧E₁`). -/
  | andE₁
  /-- Right conjunction elimination (`∧E₂`). -/
  | andE₂
  /-- Left disjunction introduction (`∨I₁`). -/
  | orI₁
  /-- Right disjunction introduction (`∨I₂`). -/
  | orI₂
  /-- Disjunction elimination (`∨E`). -/
  | orE
  /-- Implication introduction (`→I`). -/
  | impI
  /-- Implication elimination (`→E`). -/
  | impE
  deriving DecidableEq

/-- Number of premises required by each Natural Deduction rule (`main.tex:337`). -/
@[expose]
def NDRuleName.arity : NDRuleName → ℕ
  | .ax => 0
  | .ass => 0
  | .efq => 1
  | .andI => 2
  | .andE₁ => 1
  | .andE₂ => 1
  | .orI₁ => 1
  | .orI₂ => 1
  | .orE => 3
  | .impI => 1
  | .impE => 2

/-- Premise-role edge labels connecting a rule deduction node to its child subproofs
(`main.tex:337`). -/
inductive PremiseRole : Type where
  /-- Single premise of a unary rule. -/
  | body
  /-- Left premise of conjunction introduction. -/
  | left
  /-- Right premise of conjunction introduction. -/
  | right
  /-- Major premise of an elimination rule (`→E` implication or `∨E` disjunction). -/
  | major
  /-- Minor premise of implication elimination (`→E` antecedent). -/
  | minor
  /-- Left case branch of disjunction elimination (`∨E`). -/
  | leftBranch
  /-- Right case branch of disjunction elimination (`∨E`). -/
  | rightBranch
  deriving DecidableEq

/-- Unified vertex/edge label alphabet `L` for GLF formula and proof LPGs
(`main.tex:327-338`). -/
inductive GraphLabel (Atom : Type u) : Type u where
  /-- Marker label for formula nodes. -/
  | formulaNode
  /-- Atomic formula label (`main.tex:327`). -/
  | atom (x : Atom)
  /-- Principal connective label for compound or falsum formula nodes (`main.tex:327`). -/
  | connective (c : Connective)
  /-- Marker label for deduction nodes. -/
  | deductionNode
  /-- Rule-name label for deduction nodes (`main.tex:336`). -/
  | rule (r : NDRuleName)
  /-- Formula-building edge label (from constituent subformula to compound formula). -/
  | formulaBuildEdge
  /-- Edge label from a deduction node to the formula node it derives (`main.tex:335`). -/
  | derivesEdge
  /-- Deduction premise edge labeled by its role in the rule definition (`main.tex:337`). -/
  | premiseEdge (role : PremiseRole)
  deriving DecidableEq

/-- Property keys `K` for GLF proof graphs. -/
inductive ProofPropKey : Type where
  /-- Operand index key on formula-building edges. -/
  | operandIdx
  deriving DecidableEq

/-- Property values `W` for GLF proof graphs. -/
inductive ProofPropVal : Type where
  /-- Operand index value (`first` or `second`). -/
  | operand (idx : OperandIdx)
  deriving DecidableEq

end Vocabulary

section FormulaDAG

universe u

/-- A finite set `S` of formulas is subformula-closed if every subformula of every `f ∈ S`
also belongs to `S`. -/
def SubformulaClosed {Atom : Type u} (S : Finset (Proposition Atom)) : Prop :=
  ∀ f ∈ S, ∀ g : Proposition Atom, IsSubformula g f → g ∈ S

/-- `subformulas f` is subformula-closed. -/
theorem subformulas_subformulaClosed {Atom : Type u} [DecidableEq Atom] (f : Proposition Atom) :
    SubformulaClosed (subformulas f) := by
  intro x hx g hgx
  exact mem_subformulas_iff.mpr (hgx.trans (mem_subformulas_iff.mp hx))

/-- The union of two subformula-closed sets is subformula-closed. -/
theorem SubformulaClosed.union {Atom : Type u} [DecidableEq Atom]
    {S₁ S₂ : Finset (Proposition Atom)} (h₁ : SubformulaClosed S₁) (h₂ : SubformulaClosed S₂) :
    SubformulaClosed (S₁ ∪ S₂) := by
  intro x hx g hgx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ (h₁ x h g hgx)
  · exact Finset.mem_union_right _ (h₂ x h g hgx)

/-- Vertex labels attached to a formula node: atomic formulas carry their atom label, while
compound/falsum formulas carry their principal connective (`main.tex:327`). -/
def formulaVertexLabels {Atom : Type u} : Proposition Atom → Set (GraphLabel Atom)
  | .atom x => {.formulaNode, .atom x}
  | .falsum => {.formulaNode, .connective .falsum}
  | .and _ _ => {.formulaNode, .connective .and}
  | .or _ _ => {.formulaNode, .connective .or}
  | .imp _ _ => {.formulaNode, .connective .imp}

/-- Directed formula-building edges in a formula DAG over `S`: each edge points from an
immediate operand `child` to a compound formula `parent` at position `idx` (`main.tex:328`). -/
@[ext]
structure FormulaEdge {Atom : Type u} (S : Finset (Proposition Atom)) where
  /-- Source subformula node. -/
  child : {f // f ∈ S}
  /-- Target compound formula node. -/
  parent : {f // f ∈ S}
  /-- Operand position (`first` or `second`). -/
  idx : OperandIdx
  /-- Proof that `child` is the `idx`-th immediate constituent of `parent`. -/
  operand_eq : operandAt idx parent.val = some child.val

/-- The maximally shared formula DAG on a finite formula set `S` represented as a
`LabeledPropertyGraph` (`main.tex:325-332`). -/
def formulaDAG {Atom : Type u} (S : Finset (Proposition Atom)) :
    LabeledPropertyGraph {f // f ∈ S} (FormulaEdge S)
      (GraphLabel Atom) ProofPropKey ProofPropVal where
  src e := e.child
  tgt e := e.parent
  vertexLabels v := formulaVertexLabels v.val
  edgeLabels _ := {.formulaBuildEdge}
  vertexProps _ := ∅
  edgeProps e := {(.operandIdx, .operand e.idx)}

/-- Every formula DAG is acyclic (`main.tex:326`). -/
theorem formulaDAG_isAcyclic {Atom : Type u} (S : Finset (Proposition Atom)) :
    (formulaDAG S).IsAcyclic := by
  apply LabeledPropertyGraph.isAcyclic_of_strictOrder (formulaDAG S) (fun v ↦ propSize v.val)
  intro e
  exact propSize_lt_of_operandAt e.operand_eq

/-- Atomic and falsum formula nodes are characterized by the absence of incoming
formula-building edges in a subformula-closed formula DAG (`main.tex:328`). -/
theorem formulaDAG_inEdges_empty_iff {Atom : Type u}
    {S : Finset (Proposition Atom)} (hS : SubformulaClosed S) (v : {f // f ∈ S}) :
    (formulaDAG S).inEdges v = ∅ ↔ (∃ x : Atom, v.val = .atom x) ∨ v.val = .falsum := by
  rcases v with ⟨f, hf⟩
  constructor
  · intro hemp
    cases f with
    | atom x => exact Or.inl ⟨x, rfl⟩
    | falsum => exact Or.inr rfl
    | and a b =>
      have ha : a ∈ S := hS (.and a b) hf a (.andLeft (.refl a))
      let e : FormulaEdge S := ⟨⟨a, ha⟩, ⟨.and a b, hf⟩, .first, rfl⟩
      have hmem : e ∈ (formulaDAG S).inEdges ⟨.and a b, hf⟩ :=
        (LabeledPropertyGraph.mem_inEdges_iff _ _ _).mpr rfl
      rw [hemp] at hmem
      exact False.elim hmem
    | or a b =>
      have ha : a ∈ S := hS (.or a b) hf a (.orLeft (.refl a))
      let e : FormulaEdge S := ⟨⟨a, ha⟩, ⟨.or a b, hf⟩, .first, rfl⟩
      have hmem : e ∈ (formulaDAG S).inEdges ⟨.or a b, hf⟩ :=
        (LabeledPropertyGraph.mem_inEdges_iff _ _ _).mpr rfl
      rw [hemp] at hmem
      exact False.elim hmem
    | imp a b =>
      have ha : a ∈ S := hS (.imp a b) hf a (.impLeft (.refl a))
      let e : FormulaEdge S := ⟨⟨a, ha⟩, ⟨.imp a b, hf⟩, .first, rfl⟩
      have hmem : e ∈ (formulaDAG S).inEdges ⟨.imp a b, hf⟩ :=
        (LabeledPropertyGraph.mem_inEdges_iff _ _ _).mpr rfl
      rw [hemp] at hmem
      exact False.elim hmem
  · intro hnull
    ext e
    simp only [LabeledPropertyGraph.mem_inEdges_iff, Set.mem_empty_iff_false, iff_false]
    intro htgt
    have hop := e.operand_eq
    have hval : e.parent.val = f := congrArg Subtype.val htgt
    rw [hval] at hop
    rcases hnull with ⟨x, rfl⟩ | rfl <;> simp at hop

/-- Faithful node determination in a subformula-closed formula DAG: two formula nodes with the
same vertex labels and matching incoming operand sources represent the exact same formula
(`main.tex:327-331`). -/
theorem formulaDAG_node_eq_of_labels_and_inEdges {Atom : Type u}
    {S : Finset (Proposition Atom)} (hS : SubformulaClosed S) (u v : {f // f ∈ S})
    (hlab : (formulaDAG S).vertexLabels u = (formulaDAG S).vertexLabels v)
    (hin : ∀ idx : OperandIdx, ∀ w : {f // f ∈ S},
      (∃ e : FormulaEdge S, e.parent = u ∧ e.idx = idx ∧ e.child = w) ↔
      (∃ e : FormulaEdge S, e.parent = v ∧ e.idx = idx ∧ e.child = w)) :
    u = v := by
  apply Subtype.ext
  rcases u with ⟨f, hf⟩
  rcases v with ⟨g, hg⟩
  dsimp only [formulaDAG] at hlab ⊢
  have hmem_of : ∀ {x : Proposition Atom} (hx : x ∈ S) (idx : OperandIdx)
      {c : Proposition Atom} (hc : operandAt idx x = some c),
      ∃ e : FormulaEdge S, e.parent = ⟨x, hx⟩ ∧ e.idx = idx ∧
        e.child = ⟨c, hS x hx c (isSubformula_of_operandAt hc)⟩ := by
    intro x hx idx c hc
    exact ⟨⟨⟨c, hS x hx c (isSubformula_of_operandAt hc)⟩, ⟨x, hx⟩, idx, hc⟩, rfl, rfl, rfl⟩
  cases f with
  | atom x =>
    have hx : GraphLabel.atom x ∈ formulaVertexLabels g :=
      hlab ▸ Set.mem_insert_of_mem _ rfl
    cases g with
    | atom y =>
      simp only [formulaVertexLabels, Set.mem_insert_iff, Set.mem_singleton_iff,
        GraphLabel.atom.injEq, reduceCtorEq, false_or] at hx
      exact congrArg Proposition.atom hx
    | falsum | and _ _ | or _ _ | imp _ _ =>
      simp [formulaVertexLabels] at hx
  | falsum =>
    have hf0 : GraphLabel.connective .falsum ∈ formulaVertexLabels g :=
      hlab ▸ Set.mem_insert_of_mem _ rfl
    cases g with
    | falsum => rfl
    | atom _ | and _ _ | or _ _ | imp _ _ => simp [formulaVertexLabels] at hf0
  | and a b =>
    have hand : GraphLabel.connective .and ∈ formulaVertexLabels g :=
      hlab ▸ Set.mem_insert_of_mem _ rfl
    cases g with
    | and a' b' =>
      rcases (hin .first ⟨a, hS _ hf a (.andLeft (.refl a))⟩).mp (hmem_of hf .first rfl) with
        ⟨e1, hp1, hi1, hc1⟩
      rcases (hin .second ⟨b, hS _ hf b (.andRight (.refl b))⟩).mp (hmem_of hf .second rfl) with
        ⟨e2, hp2, hi2, hc2⟩
      have hop1 := e1.operand_eq
      rw [hp1, hi1, hc1] at hop1
      have hop2 := e2.operand_eq
      rw [hp2, hi2, hc2] at hop2
      simp only [operandAt_first_and, operandAt_second_and, Option.some.injEq] at hop1 hop2
      rw [hop1, hop2]
    | atom _ | falsum | or _ _ | imp _ _ => simp [formulaVertexLabels] at hand
  | or a b =>
    have hor : GraphLabel.connective .or ∈ formulaVertexLabels g :=
      hlab ▸ Set.mem_insert_of_mem _ rfl
    cases g with
    | or a' b' =>
      rcases (hin .first ⟨a, hS _ hf a (.orLeft (.refl a))⟩).mp (hmem_of hf .first rfl) with
        ⟨e1, hp1, hi1, hc1⟩
      rcases (hin .second ⟨b, hS _ hf b (.orRight (.refl b))⟩).mp (hmem_of hf .second rfl) with
        ⟨e2, hp2, hi2, hc2⟩
      have hop1 := e1.operand_eq
      rw [hp1, hi1, hc1] at hop1
      have hop2 := e2.operand_eq
      rw [hp2, hi2, hc2] at hop2
      simp only [operandAt_first_or, operandAt_second_or, Option.some.injEq] at hop1 hop2
      rw [hop1, hop2]
    | atom _ | falsum | and _ _ | imp _ _ => simp [formulaVertexLabels] at hor
  | imp a b =>
    have himp : GraphLabel.connective .imp ∈ formulaVertexLabels g :=
      hlab ▸ Set.mem_insert_of_mem _ rfl
    cases g with
    | imp a' b' =>
      rcases (hin .first ⟨a, hS _ hf a (.impLeft (.refl a))⟩).mp (hmem_of hf .first rfl) with
        ⟨e1, hp1, hi1, hc1⟩
      rcases (hin .second ⟨b, hS _ hf b (.impRight (.refl b))⟩).mp (hmem_of hf .second rfl) with
        ⟨e2, hp2, hi2, hc2⟩
      have hop1 := e1.operand_eq
      rw [hp1, hi1, hc1] at hop1
      have hop2 := e2.operand_eq
      rw [hp2, hi2, hc2] at hop2
      simp only [operandAt_first_imp, operandAt_second_imp, Option.some.injEq] at hop1 hop2
      rw [hop1, hop2]
    | atom _ | falsum | and _ _ | or _ _ => simp [formulaVertexLabels] at himp

end FormulaDAG

section ProofGraph

universe u

/-- All subformulas of all formulas occurring in a Natural Deduction derivation `D`. -/
def derivationSubformulas {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → Finset (Proposition Atom)
  | .ax _ => subformulas A
  | .ass _ => subformulas A
  | .efq _ d => subformulas A ∪ derivationSubformulas d
  | .andI d₁ d₂ => subformulas A ∪ derivationSubformulas d₁ ∪ derivationSubformulas d₂
  | .andE₁ d => subformulas A ∪ derivationSubformulas d
  | .andE₂ d => subformulas A ∪ derivationSubformulas d
  | .orI₁ d => subformulas A ∪ derivationSubformulas d
  | .orI₂ d => subformulas A ∪ derivationSubformulas d
  | .orE d₁ d₂ d₃ =>
    subformulas A ∪ derivationSubformulas d₁ ∪ derivationSubformulas d₂ ∪ derivationSubformulas d₃
  | .impI _ d => subformulas A ∪ derivationSubformulas d
  | .impE d₁ d₂ => subformulas A ∪ derivationSubformulas d₁ ∪ derivationSubformulas d₂

/-- `derivationSubformulas D` is always subformula-closed. -/
theorem derivationSubformulas_subformulaClosed {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
    (D : Derivation T Γ A) : SubformulaClosed (derivationSubformulas D) := by
  induction D with
  | ax _ => exact subformulas_subformulaClosed _
  | ass _ => exact subformulas_subformulaClosed _
  | efq _ _ ih => exact (subformulas_subformulaClosed _).union ih
  | andI _ _ ih₁ ih₂ => exact ((subformulas_subformulaClosed _).union ih₁).union ih₂
  | andE₁ _ ih => exact (subformulas_subformulaClosed _).union ih
  | andE₂ _ ih => exact (subformulas_subformulaClosed _).union ih
  | orI₁ _ ih => exact (subformulas_subformulaClosed _).union ih
  | orI₂ _ ih => exact (subformulas_subformulaClosed _).union ih
  | orE _ _ _ ih₁ ih₂ ih₃ =>
    exact (((subformulas_subformulaClosed _).union ih₁).union ih₂).union ih₃
  | impI _ _ ih => exact (subformulas_subformulaClosed _).union ih
  | impE _ _ ih₁ ih₂ => exact ((subformulas_subformulaClosed _).union ih₁).union ih₂

/-- The conclusion `A` of `D` always belongs to `derivationSubformulas D`. -/
theorem conclusion_mem_derivationSubformulas {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
    (D : Derivation T Γ A) : A ∈ derivationSubformulas D := by
  cases D with
  | ax _ | ass _ => exact self_mem_subformulas _
  | efq _ _ | andE₁ _ | andE₂ _ | orI₁ _ | orI₂ _ | impI _ _ =>
    exact Finset.mem_union_left _ (self_mem_subformulas _)
  | andI _ _ | impE _ _ =>
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (self_mem_subformulas _))
  | orE _ _ _ =>
    exact Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (self_mem_subformulas _)))

/-- Deduction-tree nodes (rule applications and leaves) of a Natural Deduction derivation `D`
(`main.tex:334-339`). -/
inductive DedNode {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)} :
    ∀ {Γ : Ctx Atom} {A : Proposition Atom}, Derivation T Γ A → Type u where
  /-- Root deduction node of a derivation. -/
  | root {Γ : Ctx Atom} {A : Proposition Atom} (D : Derivation T Γ A) : DedNode D
  /-- Deduction node inside the premise of `efq`. -/
  | efqChild {Γ : Ctx Atom} {A : Proposition Atom} {d : Derivation T Γ ⊥} :
      DedNode d → DedNode (.efq A d)
  /-- Deduction node inside the left premise of `andI`. -/
  | andILeft {Γ : Ctx Atom} {A B : Proposition Atom}
      {d₁ : Derivation T Γ A} {d₂ : Derivation T Γ B} :
      DedNode d₁ → DedNode (.andI d₁ d₂)
  /-- Deduction node inside the right premise of `andI`. -/
  | andIRight {Γ : Ctx Atom} {A B : Proposition Atom}
      {d₁ : Derivation T Γ A} {d₂ : Derivation T Γ B} :
      DedNode d₂ → DedNode (.andI d₁ d₂)
  /-- Deduction node inside the premise of `andE₁`. -/
  | andE₁Child {Γ : Ctx Atom} {A B : Proposition Atom} {d : Derivation T Γ (.and A B)} :
      DedNode d → DedNode (.andE₁ d)
  /-- Deduction node inside the premise of `andE₂`. -/
  | andE₂Child {Γ : Ctx Atom} {A B : Proposition Atom} {d : Derivation T Γ (.and A B)} :
      DedNode d → DedNode (.andE₂ d)
  /-- Deduction node inside the premise of `orI₁`. -/
  | orI₁Child {Γ : Ctx Atom} {A B : Proposition Atom} {d : Derivation T Γ A} :
      DedNode d → DedNode (.orI₁ (B := B) d)
  /-- Deduction node inside the premise of `orI₂`. -/
  | orI₂Child {Γ : Ctx Atom} {A B : Proposition Atom} {d : Derivation T Γ B} :
      DedNode d → DedNode (.orI₂ (A := A) d)
  /-- Deduction node inside the major premise of `orE`. -/
  | orEMajor {Γ : Ctx Atom} {A B C : Proposition Atom}
      {d₁ : Derivation T Γ (.or A B)} {d₂ : Derivation T (insert A Γ) C}
      {d₃ : Derivation T (insert B Γ) C} :
      DedNode d₁ → DedNode (.orE d₁ d₂ d₃)
  /-- Deduction node inside the left case branch of `orE`. -/
  | orELeft {Γ : Ctx Atom} {A B C : Proposition Atom}
      {d₁ : Derivation T Γ (.or A B)} {d₂ : Derivation T (insert A Γ) C}
      {d₃ : Derivation T (insert B Γ) C} :
      DedNode d₂ → DedNode (.orE d₁ d₂ d₃)
  /-- Deduction node inside the right case branch of `orE`. -/
  | orERight {Γ : Ctx Atom} {A B C : Proposition Atom}
      {d₁ : Derivation T Γ (.or A B)} {d₂ : Derivation T (insert A Γ) C}
      {d₃ : Derivation T (insert B Γ) C} :
      DedNode d₃ → DedNode (.orE d₁ d₂ d₃)
  /-- Deduction node inside the body of `impI`. -/
  | impIChild {Γ : Ctx Atom} {A B : Proposition Atom} {d : Derivation T (insert A Γ) B} :
      DedNode d → DedNode (.impI Γ d)
  /-- Deduction node inside the major premise of `impE`. -/
  | impEMajor {Γ : Ctx Atom} {A B : Proposition Atom}
      {d₁ : Derivation T Γ (.imp A B)} {d₂ : Derivation T Γ A} :
      DedNode d₁ → DedNode (.impE d₁ d₂)
  /-- Deduction node inside the minor premise of `impE`. -/
  | impEMinor {Γ : Ctx Atom} {A B : Proposition Atom}
      {d₁ : Derivation T Γ (.imp A B)} {d₂ : Derivation T Γ A} :
      DedNode d₂ → DedNode (.impE d₁ d₂)

/-- Total number of deduction nodes (rule applications plus leaves) in `D`. -/
@[expose]
def dedNodeCount {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → ℕ
  | .ax _ => 1
  | .ass _ => 1
  | .efq _ d => 1 + dedNodeCount d
  | .andI d₁ d₂ => 1 + dedNodeCount d₁ + dedNodeCount d₂
  | .andE₁ d => 1 + dedNodeCount d
  | .andE₂ d => 1 + dedNodeCount d
  | .orI₁ d => 1 + dedNodeCount d
  | .orI₂ d => 1 + dedNodeCount d
  | .orE d₁ d₂ d₃ => 1 + dedNodeCount d₁ + dedNodeCount d₂ + dedNodeCount d₃
  | .impI _ d => 1 + dedNodeCount d
  | .impE d₁ d₂ => 1 + dedNodeCount d₁ + dedNodeCount d₂

/-- Depth of a deduction node from the root of the upside-down proof tree (`0` at the root). -/
@[expose]
def dedNodeDepth {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} {D : Derivation T Γ A} : DedNode D → ℕ
  | .root _ => 0
  | .efqChild n => 1 + dedNodeDepth n
  | .andILeft n => 1 + dedNodeDepth n
  | .andIRight n => 1 + dedNodeDepth n
  | .andE₁Child n => 1 + dedNodeDepth n
  | .andE₂Child n => 1 + dedNodeDepth n
  | .orI₁Child n => 1 + dedNodeDepth n
  | .orI₂Child n => 1 + dedNodeDepth n
  | .orEMajor n => 1 + dedNodeDepth n
  | .orELeft n => 1 + dedNodeDepth n
  | .orERight n => 1 + dedNodeDepth n
  | .impIChild n => 1 + dedNodeDepth n
  | .impEMajor n => 1 + dedNodeDepth n
  | .impEMinor n => 1 + dedNodeDepth n

/-- Maximum depth of any deduction node in `D`. -/
@[expose]
def dedMaxDepth {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → ℕ
  | .ax _ => 0
  | .ass _ => 0
  | .efq _ d => 1 + dedMaxDepth d
  | .andI d₁ d₂ => 1 + max (dedMaxDepth d₁) (dedMaxDepth d₂)
  | .andE₁ d => 1 + dedMaxDepth d
  | .andE₂ d => 1 + dedMaxDepth d
  | .orI₁ d => 1 + dedMaxDepth d
  | .orI₂ d => 1 + dedMaxDepth d
  | .orE d₁ d₂ d₃ => 1 + max (dedMaxDepth d₁) (max (dedMaxDepth d₂) (dedMaxDepth d₃))
  | .impI _ d => 1 + dedMaxDepth d
  | .impE d₁ d₂ => 1 + max (dedMaxDepth d₁) (dedMaxDepth d₂)

/-- Every deduction node has depth at most `dedMaxDepth D`. -/
theorem dedNodeDepth_le_dedMaxDepth {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
    {D : Derivation T Γ A} (n : DedNode D) : dedNodeDepth n ≤ dedMaxDepth D := by
  induction n with
  | root _ => exact Nat.zero_le _
  | efqChild _ ih | andE₁Child _ ih | andE₂Child _ ih | orI₁Child _ ih | orI₂Child _ ih
    | impIChild _ ih => exact Nat.add_le_add_left ih 1
  | andILeft _ ih | impEMajor _ ih =>
    exact Nat.add_le_add_left (ih.trans (le_max_left _ _)) 1
  | andIRight _ ih | impEMinor _ ih =>
    exact Nat.add_le_add_left (ih.trans (le_max_right _ _)) 1
  | orEMajor _ ih =>
    exact Nat.add_le_add_left (ih.trans (le_max_left _ _)) 1
  | orELeft _ ih =>
    exact Nat.add_le_add_left ((ih.trans (le_max_left _ _)).trans (le_max_right _ _)) 1
  | orERight _ ih =>
    exact Nat.add_le_add_left ((ih.trans (le_max_right _ _)).trans (le_max_right _ _)) 1

/-- The formula derived at deduction node `n` of `D` (`main.tex:335`). -/
@[expose]
def dedNodeFormula {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} {D : Derivation T Γ A} :
    DedNode D → Proposition Atom
  | @DedNode.root _ _ _ _ B _ => B
  | .efqChild n => dedNodeFormula n
  | .andILeft n => dedNodeFormula n
  | .andIRight n => dedNodeFormula n
  | .andE₁Child n => dedNodeFormula n
  | .andE₂Child n => dedNodeFormula n
  | .orI₁Child n => dedNodeFormula n
  | .orI₂Child n => dedNodeFormula n
  | .orEMajor n => dedNodeFormula n
  | .orELeft n => dedNodeFormula n
  | .orERight n => dedNodeFormula n
  | .impIChild n => dedNodeFormula n
  | .impEMajor n => dedNodeFormula n
  | .impEMinor n => dedNodeFormula n

/-- Every deduction node's derived formula belongs to `derivationSubformulas D`. -/
theorem dedNodeFormula_mem {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} {D : Derivation T Γ A} (n : DedNode D) :
    dedNodeFormula n ∈ derivationSubformulas D := by
  induction n with
  | root D => exact conclusion_mem_derivationSubformulas D
  | efqChild _ ih | andE₁Child _ ih | andE₂Child _ ih | orI₁Child _ ih | orI₂Child _ ih
    | impIChild _ ih => exact Finset.mem_union_right _ ih
  | andILeft _ ih | impEMajor _ ih =>
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ih)
  | andIRight _ ih | impEMinor _ ih => exact Finset.mem_union_right _ ih
  | orEMajor _ ih =>
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ih))
  | orELeft _ ih => exact Finset.mem_union_left _ (Finset.mem_union_right _ ih)
  | orERight _ ih => exact Finset.mem_union_right _ ih

/-- Root rule name of a derivation `D`. -/
@[expose]
def derivationRootRule {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → NDRuleName
  | .ax _ => .ax
  | .ass _ => .ass
  | .efq _ _ => .efq
  | .andI _ _ => .andI
  | .andE₁ _ => .andE₁
  | .andE₂ _ => .andE₂
  | .orI₁ _ => .orI₁
  | .orI₂ _ => .orI₂
  | .orE _ _ _ => .orE
  | .impI _ _ => .impI
  | .impE _ _ => .impE

/-- Rule-name label of deduction node `n` (`main.tex:336`). -/
@[expose]
def dedNodeRule {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} {D : Derivation T Γ A} : DedNode D → NDRuleName
  | .root D => derivationRootRule D
  | .efqChild n => dedNodeRule n
  | .andILeft n => dedNodeRule n
  | .andIRight n => dedNodeRule n
  | .andE₁Child n => dedNodeRule n
  | .andE₂Child n => dedNodeRule n
  | .orI₁Child n => dedNodeRule n
  | .orI₂Child n => dedNodeRule n
  | .orEMajor n => dedNodeRule n
  | .orELeft n => dedNodeRule n
  | .orERight n => dedNodeRule n
  | .impIChild n => dedNodeRule n
  | .impEMajor n => dedNodeRule n
  | .impEMinor n => dedNodeRule n

/-- Immediate outgoing premise edges from the root of a derivation `D`. -/
@[expose]
def derivationRootChildren {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : (D : Derivation T Γ A) →
      List (PremiseRole × DedNode D)
  | .ax _ => []
  | .ass _ => []
  | .efq _ d => [(.body, .efqChild (.root d))]
  | .andI d₁ d₂ => [(.left, .andILeft (.root d₁)), (.right, .andIRight (.root d₂))]
  | .andE₁ d => [(.body, .andE₁Child (.root d))]
  | .andE₂ d => [(.body, .andE₂Child (.root d))]
  | .orI₁ d => [(.body, .orI₁Child (.root d))]
  | .orI₂ d => [(.body, .orI₂Child (.root d))]
  | .orE d₁ d₂ d₃ =>
    [(.major, .orEMajor (.root d₁)),
     (.leftBranch, .orELeft (.root d₂)),
     (.rightBranch, .orERight (.root d₃))]
  | .impI _ d => [(.body, .impIChild (.root d))]
  | .impE d₁ d₂ => [(.major, .impEMajor (.root d₁)), (.minor, .impEMinor (.root d₂))]

/-- Ordered list of `(premiseRole, childRoot)` outgoing deduction edges from node `n`
(`main.tex:336-339`). -/
@[expose]
def dedNodeChildren {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} {D : Derivation T Γ A} :
    DedNode D → List (PremiseRole × DedNode D)
  | .root D => derivationRootChildren D
  | .efqChild n => (dedNodeChildren n).map (fun p ↦ (p.1, .efqChild p.2))
  | .andILeft n => (dedNodeChildren n).map (fun p ↦ (p.1, .andILeft p.2))
  | .andIRight n => (dedNodeChildren n).map (fun p ↦ (p.1, .andIRight p.2))
  | .andE₁Child n => (dedNodeChildren n).map (fun p ↦ (p.1, .andE₁Child p.2))
  | .andE₂Child n => (dedNodeChildren n).map (fun p ↦ (p.1, .andE₂Child p.2))
  | .orI₁Child n => (dedNodeChildren n).map (fun p ↦ (p.1, .orI₁Child p.2))
  | .orI₂Child n => (dedNodeChildren n).map (fun p ↦ (p.1, .orI₂Child p.2))
  | .orEMajor n => (dedNodeChildren n).map (fun p ↦ (p.1, .orEMajor p.2))
  | .orELeft n => (dedNodeChildren n).map (fun p ↦ (p.1, .orELeft p.2))
  | .orERight n => (dedNodeChildren n).map (fun p ↦ (p.1, .orERight p.2))
  | .impIChild n => (dedNodeChildren n).map (fun p ↦ (p.1, .impIChild p.2))
  | .impEMajor n => (dedNodeChildren n).map (fun p ↦ (p.1, .impEMajor p.2))
  | .impEMinor n => (dedNodeChildren n).map (fun p ↦ (p.1, .impEMinor p.2))

/-- Every child of a deduction node sits at strictly greater depth (`depth + 1`). -/
theorem dedNodeDepth_child {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} {D : Derivation T Γ A} (n : DedNode D)
    {p : PremiseRole × DedNode D} (hp : p ∈ dedNodeChildren n) :
    dedNodeDepth p.2 = dedNodeDepth n + 1 := by
  induction n with
  | root D =>
    cases D <;> simp only [dedNodeChildren, derivationRootChildren, List.not_mem_nil,
      List.mem_cons, or_false] at hp
    all_goals rcases hp with rfl | rfl | rfl <;> rfl
  | efqChild _ ih | andILeft _ ih | andIRight _ ih | andE₁Child _ ih | andE₂Child _ ih
    | orI₁Child _ ih | orI₂Child _ ih | orEMajor _ ih | orELeft _ ih | orERight _ ih
    | impIChild _ ih | impEMajor _ ih | impEMinor _ ih =>
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hq' := ih hq
    dsimp only [dedNodeDepth]
    omega

/-- The number of outgoing premise edges of every deduction node equals the arity of its rule
(`main.tex:336-337`). -/
theorem proofGraph_premise_count {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
    {D : Derivation T Γ A} (n : DedNode D) :
    (dedNodeChildren n).length = (dedNodeRule n).arity := by
  induction n with
  | root D => cases D <;> rfl
  | efqChild _ ih | andILeft _ ih | andIRight _ ih | andE₁Child _ ih | andE₂Child _ ih
    | orI₁Child _ ih | orI₂Child _ ih | orEMajor _ ih | orELeft _ ih | orERight _ ih
    | impIChild _ ih | impEMajor _ ih | impEMinor _ ih =>
    simpa only [dedNodeChildren, List.length_map, dedNodeRule] using ih

/-- Edges of the complete GLF proof graph for a derivation `D`: formula-building edges,
deduction-to-formula `derives` edges, and deduction-to-child `premise` edges
(`main.tex:325-339`). -/
inductive ProofEdge {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} (D : Derivation T Γ A) : Type u where
  /-- Constituent formula-building edge inside the shared formula DAG. -/
  | formula (e : FormulaEdge (derivationSubformulas D))
  /-- Edge from deduction node `n` to the formula node representing its derived formula. -/
  | derives (n : DedNode D)
  /-- Premise edge from deduction node `n` to its `i`-th child subproof root. -/
  | premise (n : DedNode D) (i : Fin (dedNodeChildren n).length)

/-- Complete GLF proof graph `proofGraphOfDerivation D` compiled as a `LabeledPropertyGraph`
combining formula nodes (`Sum.inl`) and deduction nodes (`Sum.inr`) (`main.tex:319-340`). -/
def proofGraphOfDerivation {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} (D : Derivation T Γ A) :
    LabeledPropertyGraph
      (Sum {f // f ∈ derivationSubformulas D} (DedNode D))
      (ProofEdge D) (GraphLabel Atom) ProofPropKey ProofPropVal where
  src
    | .formula e => .inl e.child
    | .derives n => .inr n
    | .premise n _ => .inr n
  tgt
    | .formula e => .inl e.parent
    | .derives n => .inl ⟨dedNodeFormula n, dedNodeFormula_mem n⟩
    | .premise n i => .inr ((dedNodeChildren n).get i).2
  vertexLabels
    | .inl f => formulaVertexLabels f.val
    | .inr n => {.deductionNode, .rule (dedNodeRule n)}
  edgeLabels
    | .formula _ => {.formulaBuildEdge}
    | .derives _ => {.derivesEdge}
    | .premise n i => {.premiseEdge ((dedNodeChildren n).get i).1}
  vertexProps _ := ∅
  edgeProps
    | .formula e => {(.operandIdx, .operand e.idx)}
    | .derives _ => ∅
    | .premise _ _ => ∅

/-- Every compiled GLF proof graph is acyclic. -/
theorem proofGraph_isAcyclic {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} (D : Derivation T Γ A) :
    (proofGraphOfDerivation D).IsAcyclic := by
  let M : ℕ := dedMaxDepth D + 1
  let rank : Sum {f // f ∈ derivationSubformulas D} (DedNode D) → ℕ
    | .inl f => M + propSize f.val
    | .inr n => dedNodeDepth n
  apply LabeledPropertyGraph.isAcyclic_of_strictOrder (proofGraphOfDerivation D) rank
  intro e
  cases e with
  | formula fe =>
    exact Nat.add_lt_add_left (propSize_lt_of_operandAt fe.operand_eq) M
  | derives n =>
    have hd : dedNodeDepth n ≤ dedMaxDepth D := dedNodeDepth_le_dedMaxDepth n
    have hp : 0 < propSize (dedNodeFormula n) := propSize_pos _
    dsimp only [proofGraphOfDerivation, rank, M]
    omega
  | premise n i =>
    have hmem : (dedNodeChildren n).get i ∈ dedNodeChildren n := List.get_mem _ i
    have hch := dedNodeDepth_child n hmem
    dsimp only [proofGraphOfDerivation, rank]
    omega

/-- Every deduction node has a unique outgoing `derives` edge pointing to its derived formula
node (`main.tex:335`). -/
theorem proofGraph_unique_derives_edge {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
    (D : Derivation T Γ A) (n : DedNode D) :
    ∃! e : ProofEdge D,
      (proofGraphOfDerivation D).src e = .inr n ∧
      GraphLabel.derivesEdge ∈ (proofGraphOfDerivation D).edgeLabels e ∧
      (proofGraphOfDerivation D).tgt e = .inl ⟨dedNodeFormula n, dedNodeFormula_mem n⟩ := by
  refine ⟨.derives n, ⟨rfl, Set.mem_singleton _, rfl⟩, ?_⟩
  intro e ⟨hsrc, hlab, _⟩
  cases e with
  | formula _ => simp [proofGraphOfDerivation] at hlab
  | premise _ _ => simp [proofGraphOfDerivation] at hlab
  | derives m =>
    simp only [proofGraphOfDerivation, Sum.inr.injEq] at hsrc
    subst hsrc
    rfl

/-- The root deduction node derives the derivation's conclusion `A`. -/
theorem proofGraph_root_derives {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom}
    (D : Derivation T Γ A) :
    dedNodeFormula (DedNode.root D) = A := rfl

end ProofGraph

section Figure3Example

universe u

/-- Formula proved in Figure 3 (`main.tex:398-420`):
`(A ∧ B → C) → (B → (A → C))`. -/
@[expose]
def fig3Formula {Atom : Type u} (a b c : Atom) : Proposition Atom :=
  .imp (.imp (.and (.atom a) (.atom b)) (.atom c))
    (.imp (.atom b) (.imp (.atom a) (.atom c)))

/-- Exact Natural Deduction proof tree of Figure 3 (`main.tex:398-412`) in intuitionistic
propositional Natural Deduction `Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)`. -/
@[expose]
def fig3Derivation {Atom : Type u} [DecidableEq Atom] (a b c : Atom) :
    Derivation (IPL Atom) ∅ (fig3Formula a b c) :=
  let pa : Proposition Atom := .atom a
  let pb : Proposition Atom := .atom b
  let pc : Proposition Atom := .atom c
  let pab : Proposition Atom := .and pa pb
  let pabc : Proposition Atom := .imp pab pc
  .impI ∅ <|
    .impI (insert pabc ∅) <|
      .impI (insert pb (insert pabc ∅)) <|
        .impE
          (.ass (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
          (.andI
            (.ass (Finset.mem_insert_self _ _))
            (.ass (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))

/-- Figure 3's formula is derivable in intuitionistic propositional Natural Deduction
`ND₁ (IPL Atom)`. -/
theorem fig3_derivable_ipl {Atom : Type u} [DecidableEq Atom] (a b c : Atom) :
    DerivableIn (ND₁ (IPL Atom)) (fig3Formula a b c) :=
  ⟨fig3Derivation a b c⟩

/-- Figure 3's formula is also derivable in classical propositional Natural Deduction
`ND₁ (CPL Atom)` by reusing the intuitionistic proof (Abstract, `main.tex:62`). -/
theorem fig3_derivable_cpl {Atom : Type u} [DecidableEq Atom] (a b c : Atom) :
    DerivableIn (ND₁ (CPL Atom)) (fig3Formula a b c) :=
  ipl_nd1_derivable_implies_cpl (fig3_derivable_ipl a b c)

/-- Concrete subformula-sharing verification on Figure 3 (`main.tex:331, 411`): for distinct
atoms `A = 0, B = 1, C = 2`, the parse tree has `11` nodes whereas the maximally shared formula
DAG has strictly fewer (`8`) vertices, and the proof tree has `8` deduction nodes. -/
theorem fig3_subformula_sharing :
    let φ : Proposition (Fin 3) := fig3Formula 0 1 2
    propSize φ = 11 ∧
    (subformulas φ).card = 8 ∧
    (subformulas φ).card < propSize φ ∧
    dedNodeCount (fig3Derivation (0 : Fin 3) 1 2) = 8 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Concrete verification of the `→E` deduction node described in Section 2.4 (`main.tex:339`)
for Figure 3's compiled proof graph: the node has rule label `.impE`, derives atom `C` (`2`),
has exactly 2 premise children (`.major` deriving `A ∧ B → C` via `.ass`, and `.minor` deriving
`A ∧ B` via `.andI`), and the full proof graph is acyclic. -/
theorem fig3_impE_node_spec :
    let D := fig3Derivation (0 : Fin 3) 1 2
    let nImpE : DedNode D := .impIChild (.impIChild (.impIChild (.root _)))
    (proofGraphOfDerivation D).IsAcyclic ∧
    dedNodeRule nImpE = .impE ∧
    dedNodeFormula nImpE = .atom 2 ∧
    (dedNodeChildren nImpE).length = 2 ∧
    ((dedNodeChildren nImpE).map (fun p ↦ (p.1, dedNodeRule p.2, dedNodeFormula p.2))) =
      [(.major, .ass, .imp (.and (.atom 0) (.atom 1)) (.atom 2)),
       (.minor, .andI, .and (.atom 0) (.atom 1))] := by
  refine ⟨proofGraph_isAcyclic _, rfl, rfl, rfl, rfl⟩

end Figure3Example

end Papers.arxiv_2106_13843
