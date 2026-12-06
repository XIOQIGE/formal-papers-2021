module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Pulkit Grover,
"A Minimal Intervention Definition of Reverse Engineering a Neural Circuit",
arXiv:2110.00889 (v1), https://arxiv.org/abs/2110.00889. Original paper copyright (c) 2021
Keerthana Gurushankar, Pulkit Grover, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Computability.Halting.RiceShapiro
public import Mathlib.Computability.Halting
public import Papers.arxiv_2110_00889.Defs
public import Papers.arxiv_2110_00889.Equivalence
public import Papers.arxiv_2110_00889.Summarization

/-!
# Rice's Theorem and Undecidability of Minimal-Intervention Reverse Engineering

This file formalizes Section 4 (Definition 6, Theorem 2, and Theorem 3) of Gurushankar and Grover
(`arXiv:2110.00889v1`) under standard Lean axioms (Appendix B alternative definitions live in
`Papers.arxiv_2110_00889.AlternativeRE`):

1. **Turing-recognizable languages and Rice's theorem**: Defines `codeAcceptedLanguage`,
   `IsTuringRecognizableLanguage`, `IsNontrivialLanguageSet`, `IsNontrivialPartrecSet`, and
   `ioBehaviorLanguage`, proving Rice's theorem (`rice_undecidable_of_isNontrivialPartrecSet`,
   `rice_undecidable_of_isNontrivialLanguageSet`).
2. **Undecidability of $(\mathcal{H}, L, M, Q)$-reverse engineering for $Q = 0$**: Defines
   `EncodedNatCircuit` source codes (`Primcodable`), `EncodedNatCircuit.IsTotal`,
   `EncodedNatCircuit.toCompCircuit`, `EncodedNatCircuit.intervenedLanguage`, and the computable
   3-node latched circuit compiler `compileCodeToEncodedCircuit`, proving directly on computable
   agents `A : EncodedNatCircuit → SummarizationMachine` with zero bridge hypotheses that when
   $\mathcal{H}$ contains a nontrivial language property $\mathcal{F}_p$, no computable agent
   reverse engineers every total single-output circuit (`e.outputs = [o.1]`)
   (`not_exists_computable_reverseEngineering_agent`,
   `not_exists_computable_isReverseEngineered_agent`,
   `not_exists_computable_isReverseEngineered_unbounded_agent`), witnessed on `H := fun () ↦ {∅}`
   (`not_exists_computable_reverseEngineering_agent_singleton_empty`) together with the classical
   non-vacuity witnesses `exists_noncomputable_reverseEngineering_agent_zero_budget` and
   `exists_noncomputable_reverseEngineering_agent` (for arbitrary intervention budget `L`).

## Main declarations

* `codeAcceptedLanguage`, `IsTuringRecognizableLanguage`, `IsNontrivialLanguageSet`,
  `IsNontrivialPartrecSet`, `ioBehaviorLanguage`, `isNontrivialLanguageSet_singleton_empty`.
* `rice_undecidable_of_isNontrivialPartrecSet`, `rice_undecidable_of_isNontrivialLanguageSet`.
* `EncodedNatCircuit`, `EncodedNatCircuit.IsTotal`, `EncodedNatCircuit.toCompCircuit`,
  `EncodedNatCircuit.intervenedLanguage`, `compileCodeToEncodedCircuit`,
  `computable_compileCodeToEncodedCircuit`, `isTotal_compileCodeToEncodedCircuit`,
  `numNodes_compileCodeToEncodedCircuit`, `stateAt_compileCodeToEncodedCircuit`,
  `intervenedLanguage_compileCodeToEncodedCircuit_of_card_eq_zero`,
  `intervenedLanguage_compileCodeToEncodedCircuit_empty`.
* `not_exists_computable_reverseEngineering_agent`,
  `not_exists_computable_isReverseEngineered_agent`,
  `not_exists_computable_isReverseEngineered_unbounded_agent`,
  `not_exists_computable_reverseEngineering_agent_singleton_empty`,
  `exists_noncomputable_reverseEngineering_agent_zero_budget`,
  `exists_noncomputable_reverseEngineering_agent`.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 4, Definition 6 (line 448): `codeAcceptedLanguage`, `IsTuringRecognizableLanguage`,
    `IsNontrivialLanguageSet`, `IsNontrivialPartrecSet`, `ioBehaviorLanguage`.
  * Section 4, Theorem 2 (line 457):
    `rice_undecidable_of_isNontrivialLanguageSet`, `rice_undecidable_of_isNontrivialPartrecSet`.
  * Section 4, Theorem 3 (lines 462–468): `EncodedNatCircuit`,
    `compileCodeToEncodedCircuit`, `not_exists_computable_reverseEngineering_agent`,
    `not_exists_computable_isReverseEngineered_agent`,
    `not_exists_computable_isReverseEngineered_unbounded_agent`,
    `exists_noncomputable_reverseEngineering_agent_zero_budget`,
    `exists_noncomputable_reverseEngineering_agent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00889

open Computability

/-! ### Turing-Recognizable Languages and Rice's Theorem -/

private lemma computablePred_of_bool {α : Type*} [Primcodable α] {p : α → Prop} {b : α → Bool}
    (hb : Computable b) (hiff : ∀ a, b a = true ↔ p a) : ComputablePred p :=
  ComputablePred.computable_iff.mpr ⟨b, hb, funext fun a ↦ propext (hiff a).symm⟩

/-- Language (set of natural-number inputs) accepted by a partial recursive code `c`, consisting of
all inputs `x : ℕ` on which `c.eval x` halts. -/
def codeAcceptedLanguage (c : Nat.Partrec.Code) : Set ℕ := {x : ℕ | (c.eval x).Dom}
theorem codeAcceptedLanguage_def (c : Nat.Partrec.Code) :
    codeAcceptedLanguage c = {x : ℕ | (c.eval x).Dom} := by rfl
@[simp, grind =] theorem mem_codeAcceptedLanguage_iff (c : Nat.Partrec.Code) (x : ℕ) :
    x ∈ codeAcceptedLanguage c ↔ (c.eval x).Dom := by rfl

/-- `codeAcceptedLanguage c` coincides with `Nat.Partrec.Code.domSet` over `ℕ`. -/
theorem codeAcceptedLanguage_eq_domSet (c : Nat.Partrec.Code) :
    codeAcceptedLanguage c = c.domSet (α := ℕ) := (Nat.Partrec.Code.domSet_nat c).symm

@[simp, grind =] theorem codeAcceptedLanguage_none :
    codeAcceptedLanguage Nat.Partrec.Code.none = ∅ := by ext x; simp
@[simp, grind =] theorem codeAcceptedLanguage_zero :
    codeAcceptedLanguage Nat.Partrec.Code.zero = Set.univ := by
  ext x; simp only [mem_codeAcceptedLanguage_iff, Set.mem_univ, iff_true]
  have h : Nat.Partrec.Code.zero.eval x = Part.some 0 := Nat.Partrec.Code.eval_const 0 x
  rw [h]; trivial

/-- Under any zero-cardinality intervention plan `Z`, `codeIntervenedLanguage c Z` equals
`codeAcceptedLanguage c` under standard Lean axioms. -/
theorem codeIntervenedLanguage_eq_codeAcceptedLanguage_of_card_eq_zero (c : Nat.Partrec.Code)
    {Z : InterventionPlan (codeToCompCircuit c).graph ℕ} (hZ : Z.card = 0) :
    codeIntervenedLanguage c Z = codeAcceptedLanguage c :=
  (codeIntervenedLanguage_of_card_eq_zero c hZ).trans (codeAcceptedLanguage_def c).symm

/-- Under the empty intervention plan, `codeIntervenedLanguage c ∅` equals
`codeAcceptedLanguage c` under standard Lean axioms. -/
theorem codeIntervenedLanguage_empty_eq_codeAcceptedLanguage (c : Nat.Partrec.Code) :
    codeIntervenedLanguage c ∅ = codeAcceptedLanguage c :=
  codeIntervenedLanguage_eq_codeAcceptedLanguage_of_card_eq_zero c InterventionPlan.card_empty

/-- A language `L : Set ℕ` is Turing-recognizable if membership in `L` is recursively enumerable
(`REPred (· ∈ L)`). -/
def IsTuringRecognizableLanguage (L : Set ℕ) : Prop := REPred (· ∈ L)
theorem isTuringRecognizableLanguage_def (L : Set ℕ) :
    IsTuringRecognizableLanguage L = REPred (· ∈ L) := by rfl
@[simp, grind =] theorem isTuringRecognizableLanguage_iff (L : Set ℕ) :
    IsTuringRecognizableLanguage L ↔ REPred (· ∈ L) := by rfl

/-- The accepted language of every partial recursive code `c` is Turing-recognizable under standard
Lean axioms. -/
theorem isTuringRecognizableLanguage_codeAcceptedLanguage (c : Nat.Partrec.Code) :
    IsTuringRecognizableLanguage (codeAcceptedLanguage c) := by
  rw [isTuringRecognizableLanguage_iff, codeAcceptedLanguage_eq_domSet]
  exact c.rePred_mem_domSet (α := ℕ)

/-- A language `L : Set ℕ` is Turing-recognizable iff it is `codeAcceptedLanguage c` for some
partial recursive code `c` under standard Lean axioms. -/
theorem isTuringRecognizableLanguage_iff_exists_code {L : Set ℕ} :
    IsTuringRecognizableLanguage L ↔ ∃ c : Nat.Partrec.Code, codeAcceptedLanguage c = L := by
  rw [isTuringRecognizableLanguage_iff, Nat.Partrec.Code.rePred_iff_exists_domSet (α := ℕ)]
  exact exists_congr fun c ↦ by rw [codeAcceptedLanguage_eq_domSet]

/-- The empty language `∅` is Turing-recognizable. -/
theorem isTuringRecognizableLanguage_empty : IsTuringRecognizableLanguage ∅ :=
  isTuringRecognizableLanguage_iff_exists_code.2 ⟨Nat.Partrec.Code.none, codeAcceptedLanguage_none⟩

/-- The universal language `Set.univ` is Turing-recognizable. -/
theorem isTuringRecognizableLanguage_univ : IsTuringRecognizableLanguage Set.univ :=
  isTuringRecognizableLanguage_iff_exists_code.2 ⟨Nat.Partrec.Code.zero, codeAcceptedLanguage_zero⟩

/-- A set of languages `S : Set (Set ℕ)` is nontrivial if it contains some Turing-recognizable
language and omits some Turing-recognizable language. -/
def IsNontrivialLanguageSet (S : Set (Set ℕ)) : Prop :=
  (∃ L, IsTuringRecognizableLanguage L ∧ L ∈ S) ∧ (∃ L, IsTuringRecognizableLanguage L ∧ L ∉ S)
theorem isNontrivialLanguageSet_def (S : Set (Set ℕ)) :
    IsNontrivialLanguageSet S =
      ((∃ L, IsTuringRecognizableLanguage L ∧ L ∈ S) ∧
        (∃ L, IsTuringRecognizableLanguage L ∧ L ∉ S)) := by rfl
@[grind =] theorem isNontrivialLanguageSet_iff (S : Set (Set ℕ)) :
    IsNontrivialLanguageSet S ↔
      (∃ L, IsTuringRecognizableLanguage L ∧ L ∈ S) ∧
        (∃ L, IsTuringRecognizableLanguage L ∧ L ∉ S) := by rfl

/-- The singleton `{∅}` containing only the empty language is a nontrivial set of languages under
standard Lean axioms. -/
theorem isNontrivialLanguageSet_singleton_empty :
    IsNontrivialLanguageSet ({∅} : Set (Set ℕ)) :=
  ⟨⟨∅, isTuringRecognizableLanguage_empty, rfl⟩,
    ⟨Set.univ, isTuringRecognizableLanguage_univ, by simp⟩⟩

/-- A set of partial functions `F : Set (ℕ →. ℕ)` is nontrivial on partial recursive functions if
it contains some partial recursive function and omits some partial recursive function. -/
def IsNontrivialPartrecSet (F : Set (ℕ →. ℕ)) : Prop :=
  (∃ f, Nat.Partrec f ∧ f ∈ F) ∧ (∃ g, Nat.Partrec g ∧ g ∉ F)
theorem isNontrivialPartrecSet_def (F : Set (ℕ →. ℕ)) :
    IsNontrivialPartrecSet F =
      ((∃ f, Nat.Partrec f ∧ f ∈ F) ∧ (∃ g, Nat.Partrec g ∧ g ∉ F)) := by rfl
@[grind =] theorem isNontrivialPartrecSet_iff (F : Set (ℕ →. ℕ)) :
    IsNontrivialPartrecSet F ↔
      (∃ f, Nat.Partrec f ∧ f ∈ F) ∧ (∃ g, Nat.Partrec g ∧ g ∉ F) := by rfl

/-- Reduction of an input-output partial function `f : ℕ →. ℕ` to a language by accepting precisely
those inputs on which `f` produces an output. -/
def ioBehaviorLanguage (f : ℕ →. ℕ) : Set ℕ := {x : ℕ | (f x).Dom}
theorem ioBehaviorLanguage_def (f : ℕ →. ℕ) : ioBehaviorLanguage f = {x : ℕ | (f x).Dom} := by rfl
@[simp, grind =] theorem mem_ioBehaviorLanguage_iff (f : ℕ →. ℕ) (x : ℕ) :
    x ∈ ioBehaviorLanguage f ↔ (f x).Dom := by rfl
@[simp, grind =] theorem ioBehaviorLanguage_eval (c : Nat.Partrec.Code) :
    ioBehaviorLanguage c.eval = codeAcceptedLanguage c := by rfl

/-- Pulling back a nontrivial set of languages along `ioBehaviorLanguage` yields a nontrivial set
of partial recursive functions under standard Lean axioms. -/
theorem isNontrivialPartrecSet_preimage_ioBehaviorLanguage {S : Set (Set ℕ)}
    (hS : IsNontrivialLanguageSet S) :
    IsNontrivialPartrecSet (ioBehaviorLanguage ⁻¹' S) := by
  rcases hS with ⟨⟨L₁, hL₁, hL₁S⟩, ⟨L₂, hL₂, hL₂S⟩⟩
  obtain ⟨c₁, rfl⟩ := isTuringRecognizableLanguage_iff_exists_code.1 hL₁
  obtain ⟨c₂, rfl⟩ := isTuringRecognizableLanguage_iff_exists_code.1 hL₂
  exact ⟨⟨c₁.eval, Nat.Partrec.Code.exists_code.2 ⟨c₁, rfl⟩, hL₁S⟩,
    ⟨c₂.eval, Nat.Partrec.Code.exists_code.2 ⟨c₂, rfl⟩, hL₂S⟩⟩

/-- Rice's theorem for partial recursive I/O behaviors: for any nontrivial set `F : Set (ℕ →. ℕ)`
of partial recursive functions, membership `c.eval ∈ F` is undecidable under standard Lean
axioms. -/
theorem rice_undecidable_of_isNontrivialPartrecSet {F : Set (ℕ →. ℕ)}
    (hF : IsNontrivialPartrecSet F) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code ↦ c.eval ∈ F) := by
  intro hcomp
  rcases hF with ⟨⟨f, hf, hfF⟩, ⟨g, hg, hgF⟩⟩
  obtain ⟨c₁, rfl⟩ := Nat.Partrec.Code.exists_code.1 hf
  obtain ⟨c₂, rfl⟩ := Nat.Partrec.Code.exists_code.1 hg
  have hcomp' : ComputablePred (· ∈ Nat.Partrec.Code.indexSet F) :=
    hcomp.of_eq fun _ ↦ Nat.Partrec.Code.mem_indexSet.symm
  rcases Nat.Partrec.Code.indexSet_eq_empty_or_univ_of_computablePred hcomp' with hempty | huniv
  · have hc₁ : c₁ ∈ Nat.Partrec.Code.indexSet F := Nat.Partrec.Code.mem_indexSet.2 hfF
    rw [hempty] at hc₁
    exact Set.notMem_empty c₁ hc₁
  · have hc₂ : c₂ ∈ Nat.Partrec.Code.indexSet F := by rw [huniv]; exact Set.mem_univ c₂
    exact hgF (Nat.Partrec.Code.mem_indexSet.1 hc₂)

/-- Rice's theorem for Turing-recognizable languages: for any nontrivial set of languages `S`, it is
undecidable whether `codeAcceptedLanguage c ∈ S` holds under standard Lean axioms. -/
theorem rice_undecidable_of_isNontrivialLanguageSet {S : Set (Set ℕ)}
    (hS : IsNontrivialLanguageSet S) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code ↦ codeAcceptedLanguage c ∈ S) :=
  rice_undecidable_of_isNontrivialPartrecSet (isNontrivialPartrecSet_preimage_ioBehaviorLanguage hS)

/-! ### Encoded Circuit Source Codes and Undecidability of Reverse Engineering -/

/-- Syntactic source-code description of a finite-node computational system over `ℕ`
(Definition 1, `ITCS_Submission.tex:329`), specifying `numNodes` (`V = Fin numNodes`), directed edge
list `edges`, initial stored values `initVals`, designated output node indices `outputs`, and
partial-recursive node transition codes `nodeCodes`. -/
@[ext]
structure EncodedNatCircuit where
  /-- Number of nodes $|\mathcal{V}|$ of the computational system (`V = Fin numNodes`). -/
  numNodes : ℕ
  /-- Directed edges `(u, v) ∈ edges` representing `u → v`. -/
  edges : List (ℕ × ℕ)
  /-- Initial stored values at time `t = 0` (defaulting to `0` out of bounds). -/
  initVals : List ℕ
  /-- Designated output node indices. -/
  outputs : List ℕ
  /-- Partial-recursive node transition codes evaluated on `encode (inNeighborStates, d)`. -/
  nodeCodes : List Nat.Partrec.Code

/-- Explicit equivalence between `EncodedNatCircuit` and nested product types for `Primcodable`. -/
def encodedNatCircuitEquiv :
    EncodedNatCircuit ≃
      ℕ × List (ℕ × ℕ) × List ℕ × List ℕ × List Nat.Partrec.Code where
  toFun e := (e.numNodes, e.edges, e.initVals, e.outputs, e.nodeCodes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableEncodedNatCircuit : Primcodable EncodedNatCircuit :=
  Primcodable.ofEquiv _ encodedNatCircuitEquiv

namespace EncodedNatCircuit

/-- Underlying directed graph on `Fin e.numNodes` with `Adj u v ↔ (u.1, v.1) ∈ e.edges`. -/
def graph (e : EncodedNatCircuit) : Digraph (Fin e.numNodes) where
  Adj u v := (u.1, v.1) ∈ e.edges

/-- Totality predicate asserting that every node's partial-recursive transition code in `e` halts
on all encoded `(inNeighborStates, d)` pairs. -/
def IsTotal (e : EncodedNatCircuit) : Prop :=
  ∀ (i : Fin e.numNodes) (nbrs : List (ℕ × ℕ)) (d : ℕ),
    ((e.nodeCodes.getD i.1 Nat.Partrec.Code.zero).eval (Encodable.encode (nbrs, d))).Dom

theorem isTotal_def (e : EncodedNatCircuit) :
    e.IsTotal =
      ∀ (i : Fin e.numNodes) (nbrs : List (ℕ × ℕ)) (d : ℕ),
        ((e.nodeCodes.getD i.1 Nat.Partrec.Code.zero).eval (Encodable.encode (nbrs, d))).Dom :=
  by rfl

@[grind =] theorem isTotal_iff (e : EncodedNatCircuit) :
    e.IsTotal ↔
      ∀ (i : Fin e.numNodes) (nbrs : List (ℕ × ℕ)) (d : ℕ),
        ((e.nodeCodes.getD i.1 Nat.Partrec.Code.zero).eval (Encodable.encode (nbrs, d))).Dom :=
  by rfl

/-- Realizes a total `EncodedNatCircuit` source code as a `CompCircuit (Fin e.numNodes) ℕ`. -/
noncomputable def toCompCircuit (e : EncodedNatCircuit) (he : e.IsTotal) :
    CompCircuit (Fin e.numNodes) ℕ where
  graph := e.graph
  init u := e.initVals.getD u.1 0
  nodeFun u st d :=
    ((e.nodeCodes.getD u.1 Nat.Partrec.Code.zero).eval
      (Encodable.encode (encodedInNeighborStates e.graph u st, d))).get
      (he u (encodedInNeighborStates e.graph u st) d)
  locality u s₁ s₂ _ h := by
    have hnbr : encodedInNeighborStates e.graph u s₁ = encodedInNeighborStates e.graph u s₂ :=
      encodedInNeighborStates_congr e.graph u h
    simp only [hnbr]
  outputNodes := {u | u.1 ∈ e.outputs}

@[simp, grind =] theorem toCompCircuit_graph (e : EncodedNatCircuit) (he : e.IsTotal) :
    (e.toCompCircuit he).graph = e.graph := by rfl

/-- Acceptance language of `e.toCompCircuit he` at node `o` under intervention plan `Z` on
zero-padded 1-symbol finite input strings `fun s _ ↦ [x].getD s 0`. -/
def intervenedLanguage (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes)
    (Z : InterventionPlan (e.toCompCircuit he).graph ℕ) : Set ℕ :=
  {x : ℕ | ∃ t : ℕ, (e.toCompCircuit he).stateAtIntervened Z (fun s _ ↦ [x].getD s 0) t o ≠ 0}

theorem intervenedLanguage_def (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes)
    (Z : InterventionPlan (e.toCompCircuit he).graph ℕ) :
    e.intervenedLanguage he o Z =
      {x : ℕ | ∃ t : ℕ,
        (e.toCompCircuit he).stateAtIntervened Z (fun s _ ↦ [x].getD s 0) t o ≠ 0} := by rfl

@[grind =] theorem mem_intervenedLanguage_iff (e : EncodedNatCircuit) (he : e.IsTotal)
    (o : Fin e.numNodes) (Z : InterventionPlan (e.toCompCircuit he).graph ℕ) (x : ℕ) :
    x ∈ e.intervenedLanguage he o Z ↔
      ∃ t : ℕ, (e.toCompCircuit he).stateAtIntervened Z (fun s _ ↦ [x].getD s 0) t o ≠ 0 :=
  by rfl

/-- Under any zero-cardinality intervention plan `Z`, `e.intervenedLanguage he o Z` coincides with
the unintervened language `e.intervenedLanguage he o ∅`. -/
theorem intervenedLanguage_of_card_eq_zero (e : EncodedNatCircuit) (he : e.IsTotal)
    (o : Fin e.numNodes) {Z : InterventionPlan (e.toCompCircuit he).graph ℕ} (hZ : Z.card = 0) :
    e.intervenedLanguage he o Z = e.intervenedLanguage he o ∅ := by
  ext x
  simp only [mem_intervenedLanguage_iff,
    (e.toCompCircuit he).stateAtIntervened_of_card_eq_zero hZ,
    (e.toCompCircuit he).stateAtIntervened_empty]

end EncodedNatCircuit

private def lookupNbrVal (key : ℕ) (nbrs : List (ℕ × ℕ)) : ℕ :=
  ((nbrs.find? fun p ↦ p.1 == key).map Prod.snd).getD 0

private lemma lookupNbrVal_eq_foldr (key : ℕ) (nbrs : List (ℕ × ℕ)) :
    lookupNbrVal key nbrs =
      nbrs.foldr (fun p acc ↦ if p.1 = key then p.2 else acc) 0 := by
  unfold lookupNbrVal
  induction nbrs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1 = key
    · simp [h]
    · simp [h, ih]

private lemma primrec_lookupNbrVal (key : ℕ) : _root_.Primrec (lookupNbrVal key) := by
  have hfold : _root_.Primrec fun nbrs : List (ℕ × ℕ) ↦
      nbrs.foldr (fun p acc ↦ if p.1 = key then p.2 else acc) (0 : ℕ) := by
    refine _root_.Primrec.list_foldr (f := fun nbrs : List (ℕ × ℕ) ↦ nbrs) (g := fun _ ↦ (0 : ℕ))
      (h := fun (_ : List (ℕ × ℕ)) (q : (ℕ × ℕ) × ℕ) ↦ if q.1.1 = key then q.1.2 else q.2)
      _root_.Primrec.id (_root_.Primrec.const (0 : ℕ)) ?_
    have hq11 : _root_.Primrec fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1 :=
      _root_.Primrec.fst.comp (_root_.Primrec.fst.comp _root_.Primrec.snd)
    have heq : _root_.Primrec fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) ↦ decide (q.2.1.1 = key) :=
      PrimrecPred.decide (PrimrecRel.comp _root_.Primrec.eq hq11 (_root_.Primrec.const key))
    exact (_root_.Primrec.cond heq
      (_root_.Primrec.snd.comp (_root_.Primrec.fst.comp _root_.Primrec.snd))
      (_root_.Primrec.snd.comp _root_.Primrec.snd)).of_eq fun ⟨_, ⟨p, acc⟩⟩ ↦ by
      change cond (decide (p.1 = key)) p.2 acc = if p.1 = key then p.2 else acc
      by_cases h : p.1 = key <;> simp [h]
  exact hfold.of_eq fun nbrs ↦ (lookupNbrVal_eq_foldr key nbrs).symm

private lemma lookupNbrVal_encodedInNeighborStates {n : ℕ} (G : Digraph (Fin n))
    {u v : Fin n} (hadj : G.Adj u v ∨ u = v) (st : Fin n → ℕ) :
    lookupNbrVal u.1 (encodedInNeighborStates G v st) = st u := by
  have hf := find?_encodedInNeighborStates_of_adj G hadj st
  have henc_u : Encodable.encode u = u.1 := rfl
  have henc_s : Encodable.encode (st u) = st u := rfl
  rw [henc_u, henc_s] at hf
  simp [lookupNbrVal, hf]

private def rawLatchedNode0 (m : ℕ) : ℕ :=
  ((Encodable.decode (α := List (ℕ × ℕ) × ℕ) m).map fun nd ↦ lookupNbrVal 0 nd.1 + 1).getD 0

private lemma partrec_rawLatchedNode0 :
    Nat.Partrec (fun m : ℕ ↦ Part.some (rawLatchedNode0 m)) := by
  have hfn : _root_.Primrec fun nd : List (ℕ × ℕ) × ℕ ↦ lookupNbrVal 0 nd.1 + 1 :=
    _root_.Primrec.succ.comp ((primrec_lookupNbrVal 0).comp _root_.Primrec.fst)
  have hraw : _root_.Primrec rawLatchedNode0 :=
    _root_.Primrec.option_getD.comp
      (_root_.Primrec.option_map _root_.Primrec.decode (hfn.comp _root_.Primrec.snd).to₂)
      (_root_.Primrec.const 0)
  exact Partrec.nat_iff.mp hraw.to_comp

private noncomputable def latchedNode0Code : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp partrec_rawLatchedNode0)

private lemma eval_latchedNode0Code (nbrs : List (ℕ × ℕ)) (d : ℕ) :
    latchedNode0Code.eval (Encodable.encode (nbrs, d)) = Part.some (lookupNbrVal 0 nbrs + 1) := by
  have hc := Classical.choose_spec (Nat.Partrec.Code.exists_code.mp partrec_rawLatchedNode0)
  rw [latchedNode0Code, congrFun hc (Encodable.encode (nbrs, d))]
  simp [rawLatchedNode0]

private def evalLatchedNode1 (nd : List (ℕ × ℕ) × ℕ) : ℕ :=
  if lookupNbrVal 0 nd.1 = 0 then nd.2 else lookupNbrVal 1 nd.1

private def rawLatchedNode1 (m : ℕ) : ℕ :=
  ((Encodable.decode (α := List (ℕ × ℕ) × ℕ) m).map evalLatchedNode1).getD 0

private lemma partrec_rawLatchedNode1 :
    Nat.Partrec (fun m : ℕ ↦ Part.some (rawLatchedNode1 m)) := by
  have hst0 : _root_.Primrec fun nd : List (ℕ × ℕ) × ℕ ↦ lookupNbrVal 0 nd.1 :=
    (primrec_lookupNbrVal 0).comp _root_.Primrec.fst
  have hst1 : _root_.Primrec fun nd : List (ℕ × ℕ) × ℕ ↦ lookupNbrVal 1 nd.1 :=
    (primrec_lookupNbrVal 1).comp _root_.Primrec.fst
  have hz : _root_.Primrec fun nd : List (ℕ × ℕ) × ℕ ↦ decide (lookupNbrVal 0 nd.1 = 0) :=
    PrimrecPred.decide (PrimrecRel.comp _root_.Primrec.eq hst0 (_root_.Primrec.const 0))
  have hfn : _root_.Primrec evalLatchedNode1 :=
    (_root_.Primrec.cond hz _root_.Primrec.snd hst1).of_eq fun nd ↦ by
      dsimp only [evalLatchedNode1]
      by_cases h : lookupNbrVal 0 nd.1 = 0 <;> simp [h]
  have hraw : _root_.Primrec rawLatchedNode1 :=
    _root_.Primrec.option_getD.comp
      (_root_.Primrec.option_map _root_.Primrec.decode (hfn.comp _root_.Primrec.snd).to₂)
      (_root_.Primrec.const 0)
  exact Partrec.nat_iff.mp hraw.to_comp

private noncomputable def latchedNode1Code : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp partrec_rawLatchedNode1)

private lemma eval_latchedNode1Code (nbrs : List (ℕ × ℕ)) (d : ℕ) :
    latchedNode1Code.eval (Encodable.encode (nbrs, d)) =
      Part.some (evalLatchedNode1 (nbrs, d)) := by
  have hc := Classical.choose_spec (Nat.Partrec.Code.exists_code.mp partrec_rawLatchedNode1)
  rw [latchedNode1Code, congrFun hc (Encodable.encode (nbrs, d))]
  simp [rawLatchedNode1]

private def evalLatchedNode2 (c : Nat.Partrec.Code) (nd : List (ℕ × ℕ) × ℕ) : ℕ :=
  let st0 := lookupNbrVal 0 nd.1
  let st1 := lookupNbrVal 1 nd.1
  if st0 = 0 then 0 else Option.casesOn (motive := fun _ ↦ ℕ) (c.evaln st0 st1) 0 (· + 1)

private def rawLatchedNode2 (m : ℕ) : ℕ :=
  let c := Denumerable.ofNat Nat.Partrec.Code m.unpair.1
  ((Encodable.decode (α := List (ℕ × ℕ) × ℕ) m.unpair.2).map (evalLatchedNode2 c)).getD 0

private lemma partrec_rawLatchedNode2 :
    Nat.Partrec (fun m : ℕ ↦ Part.some (rawLatchedNode2 m)) := by
  have hst0 : _root_.Primrec fun p : Nat.Partrec.Code × (List (ℕ × ℕ) × ℕ) ↦
      lookupNbrVal 0 p.2.1 :=
    (primrec_lookupNbrVal 0).comp (_root_.Primrec.fst.comp _root_.Primrec.snd)
  have hst1 : _root_.Primrec fun p : Nat.Partrec.Code × (List (ℕ × ℕ) × ℕ) ↦
      lookupNbrVal 1 p.2.1 :=
    (primrec_lookupNbrVal 1).comp (_root_.Primrec.fst.comp _root_.Primrec.snd)
  have hz : _root_.Primrec fun p : Nat.Partrec.Code × (List (ℕ × ℕ) × ℕ) ↦
      decide (lookupNbrVal 0 p.2.1 = 0) :=
    PrimrecPred.decide (PrimrecRel.comp _root_.Primrec.eq hst0 (_root_.Primrec.const 0))
  have hevaln : _root_.Primrec fun p : Nat.Partrec.Code × (List (ℕ × ℕ) × ℕ) ↦
      p.1.evaln (lookupNbrVal 0 p.2.1) (lookupNbrVal 1 p.2.1) :=
    Nat.Partrec.Code.primrec_evaln.comp ((hst0.pair _root_.Primrec.fst).pair hst1)
  have hcase : _root_.Primrec fun p : Nat.Partrec.Code × (List (ℕ × ℕ) × ℕ) ↦
      Option.casesOn (motive := fun _ ↦ ℕ)
        (p.1.evaln (lookupNbrVal 0 p.2.1) (lookupNbrVal 1 p.2.1)) 0 (· + 1) :=
    _root_.Primrec.option_casesOn hevaln (_root_.Primrec.const 0)
      (_root_.Primrec.succ.comp _root_.Primrec.snd).to₂
  have heval2 : Primrec₂ evalLatchedNode2 :=
    (_root_.Primrec.cond hz (_root_.Primrec.const 0) hcase).to₂.of_eq fun c nd ↦ by
      dsimp only [evalLatchedNode2]
      by_cases h : lookupNbrVal 0 nd.1 = 0 <;> simp [h]
  have hc : _root_.Primrec fun m : ℕ ↦ Denumerable.ofNat Nat.Partrec.Code m.unpair.1 :=
    (_root_.Primrec.ofNat Nat.Partrec.Code).comp (_root_.Primrec.fst.comp _root_.Primrec.unpair)
  have hdec : _root_.Primrec fun m : ℕ ↦ Encodable.decode (α := List (ℕ × ℕ) × ℕ) m.unpair.2 :=
    _root_.Primrec.decode.comp (_root_.Primrec.snd.comp _root_.Primrec.unpair)
  have hmap : _root_.Primrec fun m : ℕ ↦
      (Encodable.decode (α := List (ℕ × ℕ) × ℕ) m.unpair.2).map
        (evalLatchedNode2 (Denumerable.ofNat Nat.Partrec.Code m.unpair.1)) :=
    _root_.Primrec.option_map hdec (heval2.comp (hc.comp _root_.Primrec.fst) _root_.Primrec.snd).to₂
  have hraw : _root_.Primrec rawLatchedNode2 :=
    _root_.Primrec.option_getD.comp hmap (_root_.Primrec.const 0)
  exact Partrec.nat_iff.mp hraw.to_comp

private noncomputable def compileLatchedNode2Code (c : Nat.Partrec.Code) : Nat.Partrec.Code :=
  (Classical.choose (Nat.Partrec.Code.exists_code.mp partrec_rawLatchedNode2)).curry
    (Encodable.encode c)

private lemma primrec_compileLatchedNode2Code : _root_.Primrec compileLatchedNode2Code :=
  Nat.Partrec.Code.primrec₂_curry.comp (_root_.Primrec.const _) _root_.Primrec.encode

private lemma eval_compileLatchedNode2Code (c : Nat.Partrec.Code) (nbrs : List (ℕ × ℕ)) (d : ℕ) :
    (compileLatchedNode2Code c).eval (Encodable.encode (nbrs, d)) =
      Part.some (evalLatchedNode2 c (nbrs, d)) := by
  have hc₀ := Classical.choose_spec (Nat.Partrec.Code.exists_code.mp partrec_rawLatchedNode2)
  rw [compileLatchedNode2Code, Nat.Partrec.Code.eval_curry, hc₀]
  simp [rawLatchedNode2]

private def completeEdges3 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Computable circuit compiler mapping any partial-recursive Turing machine code
`c : Nat.Partrec.Code` to the 3-node input-latched `EncodedNatCircuit` source code realizing
`codeToCompCircuit c`. -/
noncomputable def compileCodeToEncodedCircuit (c : Nat.Partrec.Code) : EncodedNatCircuit where
  numNodes := 3
  edges := completeEdges3
  initVals := [0, 0, 0]
  outputs := [2]
  nodeCodes := [latchedNode0Code, latchedNode1Code, compileLatchedNode2Code c]

@[simp, grind =] theorem numNodes_compileCodeToEncodedCircuit (c : Nat.Partrec.Code) :
    (compileCodeToEncodedCircuit c).numNodes = 3 := by rfl

theorem two_lt_numNodes_compileCodeToEncodedCircuit (c : Nat.Partrec.Code) :
    2 < (compileCodeToEncodedCircuit c).numNodes := by
  rw [numNodes_compileCodeToEncodedCircuit]
  decide

@[simp, grind =] theorem outputs_compileCodeToEncodedCircuit (c : Nat.Partrec.Code) :
    (compileCodeToEncodedCircuit c).outputs = [2] := by rfl

/-- `compileCodeToEncodedCircuit` is primitive recursive. -/
theorem primrec_compileCodeToEncodedCircuit : Primrec compileCodeToEncodedCircuit := by
  have hcodes : _root_.Primrec fun c : Nat.Partrec.Code ↦
      [latchedNode0Code, latchedNode1Code, compileLatchedNode2Code c] :=
    _root_.Primrec.list_cons.comp (_root_.Primrec.const latchedNode0Code)
      (_root_.Primrec.list_cons.comp (_root_.Primrec.const latchedNode1Code)
        (_root_.Primrec.list_cons.comp primrec_compileLatchedNode2Code
          (_root_.Primrec.const ([] : List Nat.Partrec.Code))))
  have htuple : _root_.Primrec fun c : Nat.Partrec.Code ↦
      ((3 : ℕ), completeEdges3, ([0, 0, 0] : List ℕ), ([2] : List ℕ),
        [latchedNode0Code, latchedNode1Code, compileLatchedNode2Code c]) :=
    (_root_.Primrec.const 3).pair <|
      (_root_.Primrec.const completeEdges3).pair <|
        (_root_.Primrec.const ([0, 0, 0] : List ℕ)).pair <|
          (_root_.Primrec.const ([2] : List ℕ)).pair hcodes
  have hsymm : _root_.Primrec encodedNatCircuitEquiv.symm :=
    _root_.Primrec.encode_iff.mp _root_.Primrec.encode
  exact (hsymm.comp htuple).of_eq fun _ ↦ rfl

/-- `compileCodeToEncodedCircuit` is computable under standard Lean axioms. -/
theorem computable_compileCodeToEncodedCircuit : Computable compileCodeToEncodedCircuit :=
  primrec_compileCodeToEncodedCircuit.to_comp

/-- For every `c : Nat.Partrec.Code`, `compileCodeToEncodedCircuit c` defines total node
transitions across all 3 nodes. -/
theorem isTotal_compileCodeToEncodedCircuit (c : Nat.Partrec.Code) :
    (compileCodeToEncodedCircuit c).IsTotal := by
  intro i nbrs d
  have hi : i.1 < 3 := by simpa [compileCodeToEncodedCircuit] using i.2
  rcases i with ⟨_ | _ | _ | k, _⟩
  · change (latchedNode0Code.eval (Encodable.encode (nbrs, d))).Dom
    rw [eval_latchedNode0Code]; trivial
  · change (latchedNode1Code.eval (Encodable.encode (nbrs, d))).Dom
    rw [eval_latchedNode1Code]; trivial
  · change ((compileLatchedNode2Code c).eval (Encodable.encode (nbrs, d))).Dom
    rw [eval_compileLatchedNode2Code]; trivial
  · simp only at hi; omega

private lemma zero_lt_numNodes_compileCodeToEncodedCircuit (c : Nat.Partrec.Code) :
    0 < (compileCodeToEncodedCircuit c).numNodes := by
  rw [numNodes_compileCodeToEncodedCircuit]; decide

private lemma one_lt_numNodes_compileCodeToEncodedCircuit (c : Nat.Partrec.Code) :
    1 < (compileCodeToEncodedCircuit c).numNodes := by
  rw [numNodes_compileCodeToEncodedCircuit]; decide

/-- State-by-state simulation: under any per-node input stream `inp`, the realized circuit of
`compileCodeToEncodedCircuit c` tracks `codeToCompCircuit c` identically across all time steps and
nodes under standard Lean axioms. -/
theorem stateAt_compileCodeToEncodedCircuit (c : Nat.Partrec.Code)
    (inp : ℕ → Fin (compileCodeToEncodedCircuit c).numNodes → ℕ) :
    ∀ (t : ℕ) (i : Fin (compileCodeToEncodedCircuit c).numNodes),
      ((compileCodeToEncodedCircuit c).toCompCircuit
        (isTotal_compileCodeToEncodedCircuit c)).stateAt inp t i =
        (codeToCompCircuit c).stateAt
          (fun s j ↦ inp s ⟨j.1, (numNodes_compileCodeToEncodedCircuit c).symm ▸ j.2⟩) t
          ⟨i.1, (numNodes_compileCodeToEncodedCircuit c) ▸ i.2⟩
  | 0, i => by
    rw [CompCircuit.stateAt_zero, CompCircuit.stateAt_zero, codeToCompCircuit_init]
    change ([0, 0, 0] : List ℕ).getD i.1 0 = 0
    rcases i.1 with _ | _ | _ | _ <;> rfl
  | t + 1, i => by
    let e := compileCodeToEncodedCircuit c
    let he := isTotal_compileCodeToEncodedCircuit c
    let z0 : Fin e.numNodes := ⟨0, zero_lt_numNodes_compileCodeToEncodedCircuit c⟩
    let z1 : Fin e.numNodes := ⟨1, one_lt_numNodes_compileCodeToEncodedCircuit c⟩
    have hi : i.1 < 3 := (numNodes_compileCodeToEncodedCircuit c) ▸ i.2
    have hadj0 : e.graph.Adj z0 i := by
      change (0, i.1) ∈ completeEdges3
      rcases hx : i.1 with _ | _ | _ | k <;> first | decide | omega
    have hadj1 : e.graph.Adj z1 i := by
      change (1, i.1) ∈ completeEdges3
      rcases hx : i.1 with _ | _ | _ | k <;> first | decide | omega
    let stEnc := (e.toCompCircuit he).stateAt inp t
    let inpCode : ℕ → Fin 3 → ℕ :=
      fun s j ↦ inp s ⟨j.1, (numNodes_compileCodeToEncodedCircuit c).symm ▸ j.2⟩
    let stCode := (codeToCompCircuit c).stateAt inpCode t
    have hl0 : lookupNbrVal 0 (encodedInNeighborStates e.graph i stEnc) = stCode 0 := by
      rw [show (0 : ℕ) = z0.1 from rfl, lookupNbrVal_encodedInNeighborStates e.graph (Or.inl hadj0)]
      exact stateAt_compileCodeToEncodedCircuit c inp t z0
    have hl1 : lookupNbrVal 1 (encodedInNeighborStates e.graph i stEnc) = stCode 1 := by
      rw [show (1 : ℕ) = z1.1 from rfl, lookupNbrVal_encodedInNeighborStates e.graph (Or.inl hadj1)]
      exact stateAt_compileCodeToEncodedCircuit c inp t z1
    rw [CompCircuit.stateAt_succ, CompCircuit.stateAt_succ,
      CompCircuit.stepPerNode_apply, CompCircuit.stepPerNode_apply]
    change ((e.nodeCodes.getD i.1 Nat.Partrec.Code.zero).eval
      (Encodable.encode (encodedInNeighborStates e.graph i stEnc, inp t i))).get _ =
      (codeToCompCircuit c).nodeFun ⟨i.1, hi⟩ stCode (inpCode t ⟨i.1, hi⟩)
    have hcodes : e.nodeCodes = [latchedNode0Code, latchedNode1Code, compileLatchedNode2Code c] :=
      rfl
    have hinp_eq : inpCode t ⟨i.1, hi⟩ = inp t i := rfl
    rw [hinp_eq]
    rcases i with ⟨_ | _ | _ | k, _⟩
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, codeToCompCircuit_nodeFun_zero]
      apply Part.get_eq_of_mem
      simp only [hcodes, List.getD_cons_zero]
      rw [eval_latchedNode0Code, hl0]
      exact Part.mem_some _
    · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, codeToCompCircuit_nodeFun_one]
      apply Part.get_eq_of_mem
      simp only [hcodes, List.getD_cons_succ, List.getD_cons_zero]
      rw [eval_latchedNode1Code]
      dsimp only [evalLatchedNode1]
      rw [hl0, hl1]
      exact Part.mem_some _
    · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, codeToCompCircuit_nodeFun_two]
      apply Part.get_eq_of_mem
      simp only [hcodes, List.getD_cons_succ, List.getD_cons_zero]
      rw [eval_compileLatchedNode2Code]
      dsimp only [evalLatchedNode2]
      rw [hl0, hl1]
      exact Part.mem_some _
    · simp only at hi; omega

/-- Under any zero-cardinality intervention plan `Z`, the intervened language of
`compileCodeToEncodedCircuit c` at designated output node `2` equals `codeAcceptedLanguage c`
under standard Lean axioms. -/
theorem intervenedLanguage_compileCodeToEncodedCircuit_of_card_eq_zero (c : Nat.Partrec.Code)
    {Z : InterventionPlan ((compileCodeToEncodedCircuit c).toCompCircuit
      (isTotal_compileCodeToEncodedCircuit c)).graph ℕ} (hZ : Z.card = 0) :
    (compileCodeToEncodedCircuit c).intervenedLanguage
      (isTotal_compileCodeToEncodedCircuit c)
      ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩ Z = codeAcceptedLanguage c := by
  ext x
  rw [EncodedNatCircuit.mem_intervenedLanguage_iff, mem_codeAcceptedLanguage_iff]
  simp only [((compileCodeToEncodedCircuit c).toCompCircuit
    (isTotal_compileCodeToEncodedCircuit c)).stateAtIntervened_of_card_eq_zero hZ,
    stateAt_compileCodeToEncodedCircuit c (fun s _ ↦ [x].getD s 0)]
  change (∃ t : ℕ, (codeToCompCircuit c).stateAt (fun s _ ↦ [x].getD s 0) t 2 ≠ 0) ↔
    (c.eval x).Dom
  rw [← CompCircuit.hasNonzeroAt_iff, codeToCompCircuit_hasNonzeroAt_two_iff, List.getD_cons_zero]

/-- Under the empty intervention plan `∅`, `(compileCodeToEncodedCircuit c).intervenedLanguage` at
output node `2` equals `codeAcceptedLanguage c` under standard Lean axioms. -/
@[simp] theorem intervenedLanguage_compileCodeToEncodedCircuit_empty (c : Nat.Partrec.Code) :
    (compileCodeToEncodedCircuit c).intervenedLanguage
      (isTotal_compileCodeToEncodedCircuit c)
      ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩ ∅ = codeAcceptedLanguage c :=
  intervenedLanguage_compileCodeToEncodedCircuit_of_card_eq_zero c InterventionPlan.card_empty

private lemma decode_fin_eq_none_iff (n k : ℕ) :
    Encodable.decode (α := Fin n) k = none ↔ n ≤ k := by
  change ((some k).bind fun a ↦ if h : a < n then some ⟨a, h⟩ else none).bind
    (some ∘ (Fin.equivSubtype (n := n)).symm) = none ↔ n ≤ k
  by_cases hlt : k < n <;> simp [hlt]; omega

private def isZeroCardEncodedPlan (n : ℕ) (ep : EncodedPlan) : Bool :=
  ep.all fun entry ↦ decide (n ≤ entry.nodeCode)

private lemma card_toInterventionPlan_eq_zero_iff {n : ℕ} (G : Digraph (Fin n)) (ep : EncodedPlan) :
    (EncodedPlan.toInterventionPlan G ℕ ep).card = 0 ↔ isZeroCardEncodedPlan n ep = true := by
  rw [InterventionPlan.card_eq_zero_iff, EncodedPlan.sites_toInterventionPlan,
    isZeroCardEncodedPlan]
  simp only [List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff, Option.map_eq_none_iff,
    List.all_eq_true, decide_eq_true_eq]
  exact forall₂_congr fun (entry : EncodedSingleIntervention) _ ↦
    decode_fin_eq_none_iff n entry.nodeCode

private def isZeroCardStepOutput (n : ℕ) (out : ℕ) : Bool :=
  match Encodable.decode (α := SummarizationStep) out with
  | some (.inl (some ep)) => isZeroCardEncodedPlan n ep
  | _ => false

private lemma primrec_isZeroCardEncodedPlan (n : ℕ) : _root_.Primrec (isZeroCardEncodedPlan n) := by
  have hnode : _root_.Primrec EncodedSingleIntervention.nodeCode :=
    (_root_.Primrec.fst.comp primrec_encodedSingleInterventionEquiv).of_eq fun e ↦ by simp
  have hfold : _root_.Primrec fun ep : EncodedPlan ↦
      ep.foldr (fun entry acc ↦ decide (n ≤ entry.nodeCode) && acc) true := by
    refine _root_.Primrec.list_foldr (f := fun ep : EncodedPlan ↦ ep) (g := fun _ ↦ true)
      (h := fun (_ : EncodedPlan) (q : EncodedSingleIntervention × Bool) ↦
        decide (n ≤ q.1.nodeCode) && q.2)
      _root_.Primrec.id (_root_.Primrec.const true) ?_
    have hle : _root_.Primrec fun q : EncodedPlan × (EncodedSingleIntervention × Bool) ↦
        decide (n ≤ q.2.1.nodeCode) :=
      PrimrecPred.decide (PrimrecRel.comp _root_.Primrec.nat_le (_root_.Primrec.const n)
        (hnode.comp (_root_.Primrec.fst.comp _root_.Primrec.snd)))
    exact (_root_.Primrec.cond hle (_root_.Primrec.snd.comp _root_.Primrec.snd)
      (_root_.Primrec.const false)).of_eq fun ⟨_, ⟨entry, acc⟩⟩ ↦ by
      dsimp only; cases decide (n ≤ entry.nodeCode) <;> rfl
  refine hfold.of_eq fun ep ↦ ?_
  unfold isZeroCardEncodedPlan
  induction ep with
  | nil => rfl
  | cons entry rest ih => simp [List.all_cons, ih]

private lemma primrec_isZeroCardStepOutput (n : ℕ) : _root_.Primrec (isZeroCardStepOutput n) := by
  have hopt : _root_.Primrec fun optEp : Option EncodedPlan ↦
      Option.casesOn (motive := fun _ ↦ Bool) optEp false (isZeroCardEncodedPlan n) :=
    _root_.Primrec.option_casesOn _root_.Primrec.id (_root_.Primrec.const false)
      ((primrec_isZeroCardEncodedPlan n).comp _root_.Primrec.snd).to₂
  have hstep : _root_.Primrec fun s : SummarizationStep ↦
      Sum.casesOn (motive := fun _ ↦ Bool) s
        (fun optEp ↦ Option.casesOn (motive := fun _ ↦ Bool) optEp false (isZeroCardEncodedPlan n))
        (fun _ ↦ false) :=
    _root_.Primrec.sumCasesOn _root_.Primrec.id (hopt.comp _root_.Primrec.snd).to₂
      (_root_.Primrec.const false).to₂
  exact (_root_.Primrec.option_getD.comp
    (_root_.Primrec.option_map _root_.Primrec.decode (hstep.comp _root_.Primrec.snd).to₂)
    (_root_.Primrec.const false)).of_eq fun out ↦ by
    unfold isZeroCardStepOutput
    cases Encodable.decode (α := SummarizationStep) out with
    | none => rfl
    | some s => rcases s with (_ | ep) | _ <;> rfl

/-- Undecidability of minimal-intervention reverse engineering at $Q = 0$ (Theorem 3, $M = \infty$):
for any encodable target index space `P`, target family `H` containing a nontrivial language
property `H p`, intervention budget `L`, and oracle assignment `oracle`, there does not exist a
computable reverse-engineering agent `A : EncodedNatCircuit → SummarizationMachine` outputting a
valid zero-query `SummarizationMachine` for every total single-output `EncodedNatCircuit`
(`e.outputs = [o.1]`) under standard Lean axioms. -/
theorem not_exists_computable_reverseEngineering_agent {P : Type*} [Encodable P]
    {H : TargetFamily P (Set ℕ)} {p : P} (hHp : IsNontrivialLanguageSet (H p)) (L : ℕ)
    (oracle : ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (_ : Fin e.numNodes),
      InterventionOracle (e.toCompCircuit he).graph ℕ P) :
    ¬ ∃ A : EncodedNatCircuit → SummarizationMachine,
      Computable A ∧
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        IsMinimalReverseEngineered (e.intervenedLanguage he o) H L 0 (oracle e he o) (A e) := by
  rintro ⟨A, hA, hspec⟩
  let tm : Nat.Partrec.Code → SummarizationMachine := fun c ↦ A (compileCodeToEncodedCircuit c)
  have htm : Computable tm := hA.comp computable_compileCodeToEncodedCircuit
  have hprog : Computable fun c : Nat.Partrec.Code ↦ (tm c).prog :=
    ((_root_.Primrec.fst.comp primrec_summarizationMachineEquiv).of_eq fun m ↦ by simp).to_comp.comp
      htm
  have hadv : Computable fun c : Nat.Partrec.Code ↦ (tm c).advice :=
    ((_root_.Primrec.snd.comp primrec_summarizationMachineEquiv).of_eq fun m ↦ by simp).to_comp.comp
      htm
  let pCode : ℕ := Encodable.encode p
  let inpCode : Nat.Partrec.Code → ℕ := fun c ↦
    Encodable.encode ((tm c).advice, pCode, ([] : List Bool))
  have hinp : Computable inpCode :=
    Computable.encode.comp (hadv.pair (Computable.const (pCode, ([] : List Bool))))
  have hpart : Partrec fun c : Nat.Partrec.Code ↦
      Part.map (isZeroCardStepOutput 3) (((tm c).prog).eval (inpCode c)) :=
    Partrec.map (Nat.Partrec.Code.eval_part.comp hprog hinp)
      ((primrec_isZeroCardStepOutput 3).to_comp.comp Computable.snd).to₂
  have hhalted : ∀ c : Nat.Partrec.Code,
      ∃ out ∈ ((tm c).prog).eval (inpCode c),
        (isZeroCardStepOutput 3 out = true ↔ codeAcceptedLanguage c ∈ H p) := by
    intro c
    let e := compileCodeToEncodedCircuit c
    let he := isTotal_compileCodeToEncodedCircuit c
    let o : Fin e.numNodes := ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩
    have ho : e.outputs = [o.1] := rfl
    have hRE := hspec e he o ho
    have hREp := (isMinimalReverseEngineered_iff _ _ _ _ _ _).mp hRE p
    have hiff := evalWithOracle_eq_some_card_zero_iff_empty_mem hRE
      (fun Z hZ ↦ e.intervenedLanguage_of_card_eq_zero he o hZ) p
    rw [intervenedLanguage_compileCodeToEncodedCircuit_empty] at hiff
    have hex_opt : ∃ optZ : Option (InterventionPlan (e.toCompCircuit he).graph ℕ),
        (tm c).evalWithOracle (e.toCompCircuit he).graph (oracle e he o) 0 p =
          Part.some optZ := by
      by_cases hsol :
          ∃ Z : InterventionPlan (e.toCompCircuit he).graph ℕ,
            IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧ e.intervenedLanguage he o Z ∈ H p
      · obtain ⟨Z, hrun, -⟩ := hREp.1 hsol
        exact ⟨some Z, hrun⟩
      · exact ⟨none, hREp.2 hsol⟩
    obtain ⟨optZ, hrun⟩ := hex_opt
    have hmem_bind : optZ ∈
        (tm c).evalWithOracle (e.toCompCircuit he).graph (oracle e he o) 0 p := by
      rw [hrun]; exact Part.mem_some optZ
    rw [SummarizationMachine.evalWithOracle_zero, Part.mem_bind_iff] at hmem_bind
    obtain ⟨out, hout_mem, hdec_mem⟩ := hmem_bind
    refine ⟨out, hout_mem, ?_⟩
    cases hdec : Encodable.decode (α := SummarizationStep) out with
    | none =>
      rw [hdec] at hdec_mem
      dsimp only at hdec_mem
      exact (Part.notMem_none optZ hdec_mem).elim
    | some step =>
      cases step with
      | inr _ =>
        rw [hdec] at hdec_mem
        dsimp only at hdec_mem
        exact (Part.notMem_none optZ hdec_mem).elim
      | inl res =>
        rw [hdec] at hdec_mem
        dsimp only at hdec_mem
        rw [Part.mem_some_iff] at hdec_mem
        subst hdec_mem
        rw [← hiff, hrun]
        cases res with
        | none =>
          simp [isZeroCardStepOutput, hdec]
        | some ep =>
          simp only [isZeroCardStepOutput, hdec, Option.map_some, Part.some_inj, Option.some.injEq,
            exists_eq_left']
          have hn : isZeroCardEncodedPlan 3 ep = isZeroCardEncodedPlan e.numNodes ep :=
            congrFun (congrArg isZeroCardEncodedPlan
              (numNodes_compileCodeToEncodedCircuit c).symm) ep
          rw [hn]
          exact (card_toInterventionPlan_eq_zero_iff (e.toCompCircuit he).graph ep).symm
  classical
  let decideMem : Nat.Partrec.Code → Bool := fun c ↦ decide (codeAcceptedLanguage c ∈ H p)
  have hcomp_bool : Computable decideMem := by
    refine hpart.of_eq fun c ↦ ?_
    obtain ⟨out, hout_mem, hout_iff⟩ := hhalted c
    have heval_eq : ((tm c).prog).eval (inpCode c) = Part.some out :=
      Part.eq_some_iff.mpr hout_mem
    rw [heval_eq, Part.map_some]
    congr 1
    exact Bool.eq_iff_iff.mpr (hout_iff.trans (decide_eq_true_iff (p := _ ∈ H p)).symm)
  exact rice_undecidable_of_isNontrivialLanguageSet hHp
    (computablePred_of_bool hcomp_bool fun c ↦ decide_eq_true_iff)

/-- Undecidability of $(\mathcal{H}, L, M, 0)$-reverse engineering for any per-circuit description-
length budget assignment `M : EncodedNatCircuit → ℕ` under standard Lean axioms. -/
theorem not_exists_computable_isReverseEngineered_agent {P : Type*} [Encodable P]
    {H : TargetFamily P (Set ℕ)} {p : P} (hHp : IsNontrivialLanguageSet (H p)) (L : ℕ)
    (M : EncodedNatCircuit → ℕ)
    (oracle : ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (_ : Fin e.numNodes),
      InterventionOracle (e.toCompCircuit he).graph ℕ P) :
    ¬ ∃ A : EncodedNatCircuit → SummarizationMachine,
      Computable A ∧
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        IsReverseEngineered (e.intervenedLanguage he o) H L (M e) 0 (oracle e he o) (A e) := by
  rintro ⟨A, hA, hspec⟩
  exact not_exists_computable_reverseEngineering_agent hHp L oracle
    ⟨A, hA, fun e he o ho ↦ ((isReverseEngineered_iff _ _ _ _ _ _ _).mp (hspec e he o ho)).2⟩

/-- Undecidability of $(\mathcal{H}, L, M, 0)$-reverse engineering with unbounded description
length ($M = \infty$, formalized as `∃ M : ℕ, IsReverseEngineered ... L M 0 ...`) under standard
Lean axioms. -/
theorem not_exists_computable_isReverseEngineered_unbounded_agent {P : Type*} [Encodable P]
    {H : TargetFamily P (Set ℕ)} {p : P} (hHp : IsNontrivialLanguageSet (H p)) (L : ℕ)
    (oracle : ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (_ : Fin e.numNodes),
      InterventionOracle (e.toCompCircuit he).graph ℕ P) :
    ¬ ∃ A : EncodedNatCircuit → SummarizationMachine,
      Computable A ∧
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        ∃ M : ℕ,
          IsReverseEngineered (e.intervenedLanguage he o) H L M 0 (oracle e he o) (A e) := by
  rintro ⟨A, hA, hspec⟩
  refine not_exists_computable_reverseEngineering_agent hHp L oracle ⟨A, hA, fun e he o ho ↦ ?_⟩
  obtain ⟨M, hRE⟩ := hspec e he o ho
  exact ((isReverseEngineered_iff _ _ _ _ _ _ _).mp hRE).2

/-- Concrete non-vacuity instantiation of Theorem 3 on the singleton target family
`H := fun () ↦ {∅}` with ground-truth intervention oracle under standard Lean axioms. -/
theorem not_exists_computable_reverseEngineering_agent_singleton_empty (L : ℕ) :
    ¬ ∃ A : EncodedNatCircuit → SummarizationMachine,
      Computable A ∧
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        IsMinimalReverseEngineered (e.intervenedLanguage he o)
          (fun _ : Unit ↦ ({∅} : Set (Set ℕ))) L 0
          (trueInterventionOracle (e.intervenedLanguage he o)
            (fun _ : Unit ↦ ({∅} : Set (Set ℕ)))) (A e) :=
  fun ⟨A, hA, hspec⟩ ↦
    not_exists_computable_reverseEngineering_agent (P := Unit)
      (H := fun _ ↦ {∅}) (p := ()) isNontrivialLanguageSet_singleton_empty L _
      ⟨A, hA, fun e he o ho ↦ hspec e he o ho⟩

/-- Undecidability of $(\mathcal{H}, L, M, 0)$-reverse engineering under the canonical ground-truth
membership oracle `trueInterventionOracle` whenever $\mathcal{H}$ contains a nontrivial language
property $\mathcal{F}_p$, under standard Lean axioms. -/
theorem not_exists_computable_reverseEngineering_agent_trueOracle {P : Type*} [Encodable P]
    {H : TargetFamily P (Set ℕ)} {p : P} (hHp : IsNontrivialLanguageSet (H p)) (L : ℕ) :
    ¬ ∃ A : EncodedNatCircuit → SummarizationMachine,
      Computable A ∧
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        IsMinimalReverseEngineered (e.intervenedLanguage he o) H L 0
          (trueInterventionOracle (e.intervenedLanguage he o) H) (A e) :=
  not_exists_computable_reverseEngineering_agent hHp L
    (fun e he o ↦ trueInterventionOracle (e.intervenedLanguage he o) H)

/-- Non-vacuity witness for Theorem 3 showing `Computable A` is genuinely indispensable: without
the computability restriction, at budget `L = 0` and `H := fun () ↦ {∅}`, there exists a classical
agent `A : EncodedNatCircuit → SummarizationMachine` satisfying the single-output reverse
engineering specification for every total `EncodedNatCircuit` under standard Lean axioms. -/
theorem exists_noncomputable_reverseEngineering_agent_zero_budget
    (oracle : ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (_ : Fin e.numNodes),
      InterventionOracle (e.toCompCircuit he).graph ℕ Unit) :
    ∃ A : EncodedNatCircuit → SummarizationMachine,
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        IsMinimalReverseEngineered (e.intervenedLanguage he o)
          (fun _ : Unit ↦ ({∅} : Set (Set ℕ))) 0 0 (oracle e he o) (A e) := by
  classical
  let tmEmpty : SummarizationMachine :=
    ⟨SummarizationMachine.codeOfComputableStep (Computable.const (.inl (some []))), []⟩
  let tmNone : SummarizationMachine :=
    ⟨SummarizationMachine.codeOfComputableStep (Computable.const (.inl none)), []⟩
  let A : EncodedNatCircuit → SummarizationMachine := fun e ↦
    if ∃ (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] ∧ e.intervenedLanguage he o ∅ = ∅ then tmEmpty else tmNone
  refine ⟨A, ?_⟩
  intro e he o ho
  have hcond : (∃ (he' : e.IsTotal) (o' : Fin e.numNodes),
      e.outputs = [o'.1] ∧ e.intervenedLanguage he' o' ∅ = ∅) ↔
      e.intervenedLanguage he o ∅ = ∅ := by
    refine ⟨?_, fun h ↦ ⟨he, o, ho, h⟩⟩
    rintro ⟨he', o', ho', hlang⟩
    have ho_eq : o' = o := Fin.ext (List.cons.inj (ho'.symm.trans ho)).1
    subst ho_eq
    exact hlang
  rw [isMinimalReverseEngineered_iff]
  intro p
  by_cases hlang : e.intervenedLanguage he o ∅ = ∅
  · have hA : A e = tmEmpty := by
      dsimp only [A]
      split_ifs with hpos
      · rfl
      · exact False.elim (hpos (hcond.mpr hlang))
    rw [hA]
    let Z₀ := EncodedPlan.toInterventionPlan (e.toCompCircuit he).graph ℕ []
    have hZ₀_lang : e.intervenedLanguage he o Z₀ = ∅ := by
      rw [e.intervenedLanguage_of_card_eq_zero he o (by simp [Z₀])]
      exact hlang
    refine ⟨fun _ ↦ ?_,
      fun hno ↦ False.elim (hno ⟨Z₀, isEncodedInterventionPlan_toInterventionPlan _ _,
        by simp [Z₀], hZ₀_lang⟩)⟩
    refine ⟨Z₀, ?_, by simp [Z₀], ?_⟩
    · exact SummarizationMachine.evalWithOracle_zero_of_computableStep
        (e.toCompCircuit he).graph (oracle e he o)
        (Computable.const (.inl (some []))) [] p (some []) rfl
    · rw [isMinimalEncodedInterventionFor_iff]
      exact ⟨isEncodedInterventionPlan_toInterventionPlan _ _, hZ₀_lang, fun _ _ _ ↦ by simp [Z₀]⟩
  · have hA : A e = tmNone := by
      dsimp only [A]
      split_ifs with hpos
      · exact False.elim (hlang (hcond.mp hpos))
      · rfl
    rw [hA]
    have hno : ¬ ∃ Z : InterventionPlan (e.toCompCircuit he).graph ℕ,
        IsEncodedInterventionPlan Z ∧ Z.card ≤ 0 ∧
          e.intervenedLanguage he o Z ∈ ({∅} : Set (Set ℕ)) := by
      rintro ⟨Z, -, hZle, hZmem⟩
      have hZ0 : Z.card = 0 := Nat.eq_zero_of_le_zero hZle
      rw [e.intervenedLanguage_of_card_eq_zero he o hZ0] at hZmem
      exact hlang hZmem
    refine ⟨fun hex ↦ False.elim (hno hex), fun _ ↦ ?_⟩
    exact SummarizationMachine.evalWithOracle_zero_of_computableStep
      (e.toCompCircuit he).graph (oracle e he o)
      (Computable.const (.inl none)) [] p none rfl

/-- Strong non-vacuity witness for Theorem 3 showing `Computable A` is genuinely indispensable
for every intervention budget `L : ℕ` (including `L ≥ 1`, ruling out any realizability gap):
without the computability restriction, there exists a classical agent
`A : EncodedNatCircuit → SummarizationMachine` satisfying `IsMinimalReverseEngineered` for
`H := fun () ↦ {∅}` across all total single-output `EncodedNatCircuit`s under standard Lean
axioms. -/
theorem exists_noncomputable_reverseEngineering_agent (L : ℕ)
    (oracle : ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (_ : Fin e.numNodes),
      InterventionOracle (e.toCompCircuit he).graph ℕ Unit) :
    ∃ A : EncodedNatCircuit → SummarizationMachine,
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        IsMinimalReverseEngineered (e.intervenedLanguage he o)
          (fun _ : Unit ↦ ({∅} : Set (Set ℕ))) L 0 (oracle e he o) (A e) := by
  classical
  let HasCardSol (e : EncodedNatCircuit) (k : ℕ) : Prop :=
    ∃ (he : e.IsTotal) (o : Fin e.numNodes), e.outputs = [o.1] ∧
      ∃ ep : EncodedPlan,
        (EncodedPlan.toInterventionPlan e.graph ℕ ep).card = k ∧
        k ≤ L ∧
        e.intervenedLanguage he o (EncodedPlan.toInterventionPlan e.graph ℕ ep) = ∅
  let tmNone : SummarizationMachine :=
    ⟨SummarizationMachine.codeOfComputableStep (Computable.const (.inl none)), []⟩
  let A : EncodedNatCircuit → SummarizationMachine := fun e ↦
    if h : ∃ k : ℕ, HasCardSol e k then
      let ep := Classical.choose (Nat.find_spec h).choose_spec.choose_spec.2
      ⟨SummarizationMachine.codeOfComputableStep (Computable.const (.inl (some ep))), []⟩
    else tmNone
  refine ⟨A, fun e he o ho ↦ ?_⟩
  rw [isMinimalReverseEngineered_iff]
  intro p
  by_cases h : ∃ k : ℕ, HasCardSol e k
  · have hA : A e =
        ⟨SummarizationMachine.codeOfComputableStep
          (Computable.const (.inl (some
            (Classical.choose (Nat.find_spec h).choose_spec.choose_spec.2)))), []⟩ := by
      dsimp only [A]
      split_ifs
      rfl
    let hspec := Nat.find_spec h
    let o' := hspec.choose_spec.choose
    have ho' : e.outputs = [o'.1] := hspec.choose_spec.choose_spec.1
    let ep := Classical.choose hspec.choose_spec.choose_spec.2
    have hep_spec := Classical.choose_spec hspec.choose_spec.choose_spec.2
    have ho_eq : o' = o := Fin.ext (List.cons.inj (ho'.symm.trans ho)).1
    have hcard_ep : (EncodedPlan.toInterventionPlan e.graph ℕ ep).card = Nat.find h :=
      hep_spec.1
    have hk_le : Nat.find h ≤ L := hep_spec.2.1
    have hlang_ep :
        e.intervenedLanguage he o (EncodedPlan.toInterventionPlan e.graph ℕ ep) = ∅ := by
      have hlang' :
          e.intervenedLanguage hspec.choose o' (EncodedPlan.toInterventionPlan e.graph ℕ ep) =
            ∅ := hep_spec.2.2
      rwa [ho_eq] at hlang'
    let Z := EncodedPlan.toInterventionPlan (e.toCompCircuit he).graph ℕ ep
    have hZ_enc : IsEncodedInterventionPlan Z := isEncodedInterventionPlan_toInterventionPlan _ _
    have hZ_le : Z.card ≤ L := by simpa [Z] using hcard_ep ▸ hk_le
    refine ⟨fun _ ↦ ?_, fun hno ↦ False.elim (hno ⟨Z, hZ_enc, hZ_le, hlang_ep⟩)⟩
    refine ⟨Z, ?_, hZ_le, ?_⟩
    · rw [hA]
      exact SummarizationMachine.evalWithOracle_zero_of_computableStep
        (e.toCompCircuit he).graph (oracle e he o)
        (Computable.const (.inl (some ep))) [] p (some ep) rfl
    · rw [isMinimalEncodedInterventionFor_iff]
      refine ⟨hZ_enc, hlang_ep, ?_⟩
      intro Z' hZ'_enc hmem'
      obtain ⟨ep', rfl⟩ := (isEncodedInterventionPlan_iff Z').mp hZ'_enc
      by_cases hle' : (EncodedPlan.toInterventionPlan e.graph ℕ ep').card ≤ L
      · have hsol' : HasCardSol e (EncodedPlan.toInterventionPlan e.graph ℕ ep').card :=
          ⟨he, o, ho, ep', rfl, hle', hmem'⟩
        have hmin' : Nat.find h ≤ (EncodedPlan.toInterventionPlan e.graph ℕ ep').card :=
          Nat.find_min' h hsol'
        change (EncodedPlan.toInterventionPlan e.graph ℕ ep).card ≤
          (EncodedPlan.toInterventionPlan e.graph ℕ ep').card
        omega
      · change (EncodedPlan.toInterventionPlan e.graph ℕ ep).card ≤
          (EncodedPlan.toInterventionPlan e.graph ℕ ep').card
        omega
  · have hA : A e = tmNone := by
      dsimp only [A]
      split_ifs
      rfl
    have hno : ¬ ∃ Z : InterventionPlan (e.toCompCircuit he).graph ℕ,
        IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧
          e.intervenedLanguage he o Z ∈ ({∅} : Set (Set ℕ)) := by
      rintro ⟨Z, hZ_enc, hZle, hZmem⟩
      obtain ⟨ep, rfl⟩ := (isEncodedInterventionPlan_iff Z).mp hZ_enc
      exact h ⟨_, he, o, ho, ep, rfl, hZle, hZmem⟩
    refine ⟨fun hex ↦ False.elim (hno hex), fun _ ↦ ?_⟩
    rw [hA]
    exact SummarizationMachine.evalWithOracle_zero_of_computableStep
      (e.toCompCircuit he).graph (oracle e he o)
      (Computable.const (.inl none)) [] p none rfl

end Papers.arxiv_2110_00889
