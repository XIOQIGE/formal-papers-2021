module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Rolfini, "Semantics of
   Conjectures", arXiv:2110.08920 (v1), https://arxiv.org/abs/2110.08920. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08920.FormalModel
public import Papers.arxiv_2110_08920.SimpleInterpretation

/-!
# Blank Nodes, Nested Conjectures, and Cascading Collapses

Formalizes Sections 7 ("Blank Nodes") and 8 ("Further applications of conjectures") of
Alessio Rolfini, *Semantics of Conjectures* (`arXiv:2110.08920v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_08920.BlankAssignment`, `Papers.arxiv_2110_08920.evalSubjectWithBlank`,
  `Papers.arxiv_2110_08920.evalObjectWithBlank`, `Papers.arxiv_2110_08920.evalTripleWithBlank`,
  `Papers.arxiv_2110_08920.evalConjTripleWithBlank`,
  `Papers.arxiv_2110_08920.evalRDFGraphWithBlanks`,
  `Papers.arxiv_2110_08920.evalConjGraphWithBlanks`, and
  `Papers.arxiv_2110_08920.evalGroundGraph_iff_evalRDFGraphWithBlanks`: blank-node assignment
  semantics $[I + A]$ (Section 7.1).
- `Papers.arxiv_2110_08920.othelloInterp` and `Papers.arxiv_2110_08920.othelloInterp_isModel`:
  worked model verification for `:ArabWroteOthello` (Subsection 7.2).
- `Papers.arxiv_2110_08920.NestedConjecture`, `Papers.arxiv_2110_08920.nestedDepth`,
  `Papers.arxiv_2110_08920.evalNestedConj`, and
  `Papers.arxiv_2110_08920.evalNestedConj_subconjectures_true`: recursive truth semantics
  $[I + NESTEDCONJ]$ for arbitrarily nested conjectures (Subsection 8.1.1).
- `Papers.arxiv_2110_08920.nestedHamletInterp` and
  `Papers.arxiv_2110_08920.nestedHamletInterp_isModel`: worked model verification for
  `:conjecture01`–`:conjecture03` (Subsection 8.1.2).
- `Papers.arxiv_2110_08920.evalCascadingCollapseTriple`,
  `Papers.arxiv_2110_08920.evalCascadingCollapseGraph`, and
  `Papers.arxiv_2110_08920.cascadingCollapse_forces_effective`: cascading collapse semantics
  (Subsections 8.2–8.3).
- `Papers.arxiv_2110_08920.cascadingCollapseInterp` and
  `Papers.arxiv_2110_08920.cascadingCollapseInterp_isModel`: worked model verification for
  `:attribution01`–`:collapseOfcollapseOfAttribution01` (Subsection 8.3.1).

## Source correspondence

- `conj-semantics.tex`, Section 7 (lines 480–563) and Section 8
  (lines 567–1065).
-/

public section

namespace Papers.arxiv_2110_08920

universe u v w r

/-! ## Section 7: Blank Nodes (`[I + A]`) -/

/-- A blank-node assignment $A : \mathcal{B} \to IR$ mapping blank nodes into the resource
universe $IR$ (Subsection 7.1, line 508). -/
abbrev BlankAssignment (Blank : Type v) (IR : Type r) : Type (max v r) :=
  Blank → IR

/-- Evaluate an RDF subject $s \in \mathcal{I} \cup \mathcal{B}$ under the extended
interpretation $[I + A]$ (Subsection 7.1, lines 511–514):
- $[I + A](x) = IS(x)$ for an IRI $x$,
- $[I + A](x) = A(x)$ for a blank node $x$. -/
@[expose] def evalSubjectWithBlank {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir) : Subject IRI Blank → I.ir
  | Sum.inl i => I.is i
  | Sum.inr b => A b

@[simp]
theorem evalSubjectWithBlank_iri {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir) (i : IRI) :
    evalSubjectWithBlank I A (Sum.inl i) = I.is i :=
  rfl

@[simp]
theorem evalSubjectWithBlank_blank {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir) (b : Blank) :
    evalSubjectWithBlank I A (Sum.inr b) = A b :=
  rfl

/-- Evaluate an RDF object $o \in \mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$ under the
extended interpretation $[I + A]$ (Subsection 7.1, lines 511–514):
- $[I + A](x) = IS(x)$ for an IRI $x$,
- $[I + A](x) = A(x)$ for a blank node $x$,
- $[I + A](x) = IL(x)$ for a literal $x$. -/
@[expose] def evalObjectWithBlank {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir) : Object IRI Blank Literal → Option I.ir
  | Sum.inl i => some (I.is i)
  | Sum.inr (Sum.inl b) => some (A b)
  | Sum.inr (Sum.inr l) => I.il l

@[simp]
theorem evalObjectWithBlank_iri {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir) (i : IRI) :
    evalObjectWithBlank I A (Sum.inl i) = some (I.is i) :=
  rfl

@[simp]
theorem evalObjectWithBlank_blank {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir) (b : Blank) :
    evalObjectWithBlank I A (Sum.inr (Sum.inl b)) = some (A b) :=
  rfl

@[simp]
theorem evalObjectWithBlank_literal {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir) (l : Literal) :
    evalObjectWithBlank I A (Sum.inr (Sum.inr l)) = I.il l :=
  rfl

/-- Truth condition for an RDF triple $t = (s, p, o)$ with blank nodes under $[I + A]$:
$I(p) \in IP$ and $\langle [I + A](s), [I + A](o) \rangle \in IEXT(I(p))$
(Subsection 7.1, lines 510–519). -/
def evalTripleWithBlank {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir)
    (t : RDFTriple IRI Blank Literal) : Prop :=
  I.is t.predicate ∈ I.ip ∧
    ∃ oVal : I.ir, evalObjectWithBlank I A t.object = some oVal ∧
      (evalSubjectWithBlank I A t.subject, oVal) ∈ I.iext (I.is t.predicate)

@[simp]
theorem evalTripleWithBlank_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir)
    (t : RDFTriple IRI Blank Literal) :
    evalTripleWithBlank I A t ↔
      I.is t.predicate ∈ I.ip ∧
        ∃ oVal : I.ir, evalObjectWithBlank I A t.object = some oVal ∧
          (evalSubjectWithBlank I A t.subject, oVal) ∈ I.iext (I.is t.predicate) :=
  Iff.rfl

/-- Truth condition for a conjecture triple $t = (s, cp, o)$ with blank nodes under $[I + A]$:
$I(cp) \in IPC$, $\langle [I + A](s), [I + A](o) \rangle \in IEXTC(I(cp))$, and
$I(cp) \in CONJFORM(I(p))$ for some $I(p) \in IP$ (Subsection 7.1, lines 510–521). -/
def evalConjTripleWithBlank {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : ConjSimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir)
    (t : RDFTriple IRI Blank Literal) : Prop :=
  I.is t.predicate ∈ I.ipc ∧
    ∃ oVal : I.ir, evalObjectWithBlank I.toSimpleInterpretation A t.object = some oVal ∧
      I.memIEXTC (I.is t.predicate)
        (evalSubjectWithBlank I.toSimpleInterpretation A t.subject, oVal) ∧
      ∃ pRes ∈ I.ip, I.isConjForm (I.is t.predicate) pRes

@[simp]
theorem evalConjTripleWithBlank_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : ConjSimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir)
    (t : RDFTriple IRI Blank Literal) :
    evalConjTripleWithBlank I A t ↔
      I.is t.predicate ∈ I.ipc ∧
        ∃ oVal : I.ir, evalObjectWithBlank I.toSimpleInterpretation A t.object = some oVal ∧
          I.memIEXTC (I.is t.predicate)
            (evalSubjectWithBlank I.toSimpleInterpretation A t.subject, oVal) ∧
          ∃ pRes ∈ I.ip, I.isConjForm (I.is t.predicate) pRes :=
  Iff.rfl

/-- An RDF triple and a conjecture triple cannot simultaneously hold for the same predicate under
$[I + A]$, because $IP \cap IPC = \emptyset$. -/
theorem not_evalTripleWithBlank_and_evalConjTripleWithBlank
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : ConjSimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir)
    (t : RDFTriple IRI Blank Literal) :
    ¬ (evalTripleWithBlank I.toSimpleInterpretation A t ∧ evalConjTripleWithBlank I A t) := by
  rintro ⟨hg, hc⟩
  exact Set.disjoint_left.mp I.disjoint_ip_ipc hg.1 hc.1

/-- Truth condition for an RDF graph $G$ with blank nodes (Subsection 7.1, line 519):
$I(G) = \mathrm{true}$ iff there exists a blank-node assignment $A : \mathcal{B} \to IR$ such that
every triple $t \in G$ holds under $[I + A]$. -/
def evalRDFGraphWithBlanks {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (G : Set (RDFTriple IRI Blank Literal)) : Prop :=
  ∃ A : BlankAssignment Blank I.ir, ∀ t ∈ G, evalTripleWithBlank I A t

/-- Truth condition for a conjectural graph $G$ with blank nodes (Subsection 7.1, line 520):
$I(G) = \mathrm{true}$ iff there exists a blank-node assignment $A : \mathcal{B} \to IR$ such that
every conjecture triple $t \in G$ holds under $[I + A]$. -/
def evalConjGraphWithBlanks {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : ConjSimpleInterpretation.{u, w, r} IRI Literal)
    (G : Set (RDFTriple IRI Blank Literal)) : Prop :=
  ∃ A : BlankAssignment Blank I.ir, ∀ t ∈ G, evalConjTripleWithBlank I A t

/-- Embed a ground RDF triple (containing no blank nodes) into `RDFTriple IRI Blank Literal`. -/
@[expose] def GroundTriple.toRDFTriple {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (t : GroundTriple IRI Literal) : RDFTriple IRI Blank Literal where
  subject := Subject.ofIRI t.subject
  predicate := t.predicate
  object := match t.object with
    | Sum.inl i => Object.ofIRI i
    | Sum.inr l => Object.ofLiteral l

@[simp]
theorem GroundTriple.toRDFTriple_subject {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (t : GroundTriple IRI Literal) :
    (t.toRDFTriple : RDFTriple IRI Blank Literal).subject = Subject.ofIRI t.subject :=
  rfl

@[simp]
theorem GroundTriple.toRDFTriple_predicate {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (t : GroundTriple IRI Literal) :
    (t.toRDFTriple : RDFTriple IRI Blank Literal).predicate = t.predicate :=
  rfl

/-- Evaluating a ground triple embedded into `RDFTriple` under $[I + A]$ agrees with
`evalGroundTriple I t` for every blank-node assignment $A$. -/
theorem evalTripleWithBlank_toRDFTriple_iff
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir)
    (t : GroundTriple IRI Literal) :
    evalTripleWithBlank I A t.toRDFTriple ↔ evalGroundTriple I t := by
  cases hobj : t.object with
  | inl i =>
      simp [GroundTriple.toRDFTriple, hobj]
  | inr l =>
      simp [GroundTriple.toRDFTriple, hobj]

/-- Evaluating a ground conjecture triple embedded into `RDFTriple` under $[I + A]$ agrees with
`evalConjTriple I t` for every blank-node assignment $A$. -/
theorem evalConjTripleWithBlank_toRDFTriple_iff
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : ConjSimpleInterpretation.{u, w, r} IRI Literal)
    (A : BlankAssignment Blank I.ir)
    (t : GroundTriple IRI Literal) :
    evalConjTripleWithBlank I A t.toRDFTriple ↔ evalConjTriple I t := by
  cases hobj : t.object with
  | inl i =>
      simp [GroundTriple.toRDFTriple, hobj]
  | inr l =>
      simp [GroundTriple.toRDFTriple, hobj]

/-- Agreement on ground RDF graphs (Subsection 7.1, line 519): a ground RDF graph $G$ holds under
`evalGroundGraph I G` if and only if its embedding into `RDFTriple IRI Blank Literal` holds under
`evalRDFGraphWithBlanks I`. -/
theorem evalGroundGraph_iff_evalRDFGraphWithBlanks
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : SimpleInterpretation.{u, w, r} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) :
    evalGroundGraph I G ↔
      evalRDFGraphWithBlanks I (GroundTriple.toRDFTriple (Blank := Blank) '' G) := by
  rw [evalGroundGraph_iff]
  constructor
  · intro hG
    obtain ⟨r₀⟩ := I.nonempty_ir
    refine ⟨fun _ ↦ r₀, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (evalTripleWithBlank_toRDFTriple_iff I _ t).mpr (hG t ht)
  · rintro ⟨A, hA⟩ t ht
    exact (evalTripleWithBlank_toRDFTriple_iff I A t).mp (hA _ ⟨t, ht, rfl⟩)

/-- Agreement on ground conjectural graphs (Subsection 7.1, line 520): a ground conjectural graph
$G$ holds under `evalGroundConjGraph I G` if and only if its embedding holds under
`evalConjGraphWithBlanks I`. -/
theorem evalGroundConjGraph_iff_evalConjGraphWithBlanks
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (I : ConjSimpleInterpretation.{u, w, r} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) :
    evalGroundConjGraph I G ↔
      evalConjGraphWithBlanks I (GroundTriple.toRDFTriple (Blank := Blank) '' G) := by
  rw [evalGroundConjGraph_iff]
  constructor
  · intro hG
    obtain ⟨r₀⟩ := I.nonempty_ir
    refine ⟨fun _ ↦ r₀, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (evalConjTripleWithBlank_toRDFTriple_iff I _ t).mpr (hG t ht)
  · rintro ⟨A, hA⟩ t ht
    exact (evalConjTripleWithBlank_toRDFTriple_iff I A t).mp (hA _ ⟨t, ht, rfl⟩)

/-! ### Subsection 7.2 Worked Model Verification (`:ArabWroteOthello`) -/

/-- IRIs appearing in the `:ArabWroteOthello` example of Subsection 7.2 (lines 496–548). -/
inductive OthelloIRI : Type
  | arabWroteOthello
  | othello
  | conj002Creator
  | dcCreator
  | nationality
  | arab
  | isAConjecturalFormOf
  deriving DecidableEq

/-- Blank node `_:z` appearing in the `:ArabWroteOthello` example (lines 497–529). -/
inductive OthelloBlank : Type
  | z
  deriving DecidableEq

/-- Domain of resources $IR = \{awo, o, c, cc2, iacf, n, a, zz\}$ in Subsection 7.2
(line 534). -/
inductive OthelloRes : Type
  | awo
  | o
  | c
  | cc2
  | iacf
  | n
  | a
  | zz
  deriving DecidableEq

/-- The interpretation $I$ constructed in Subsection 7.2 (lines 534–554) for `:ArabWroteOthello`. -/
@[expose] def othelloInterp : ConjSimpleInterpretation OthelloIRI Empty where
  ir := OthelloRes
  nonempty_ir := ⟨OthelloRes.o⟩
  ip := {OthelloRes.c, OthelloRes.iacf, OthelloRes.n}
  iext r := match r with
    | OthelloRes.c => ∅
    | OthelloRes.iacf => {(OthelloRes.cc2, OthelloRes.c)}
    | OthelloRes.n => {(OthelloRes.zz, OthelloRes.a)}
    | _ => ∅
  is i := match i with
    | OthelloIRI.arabWroteOthello => OthelloRes.awo
    | OthelloIRI.othello => OthelloRes.o
    | OthelloIRI.conj002Creator => OthelloRes.cc2
    | OthelloIRI.dcCreator => OthelloRes.c
    | OthelloIRI.nationality => OthelloRes.n
    | OthelloIRI.arab => OthelloRes.a
    | OthelloIRI.isAConjecturalFormOf => OthelloRes.iacf
  il l := nomatch l
  ipc := {OthelloRes.cc2}
  disjoint_ip_ipc := by
    rw [Set.disjoint_left]
    intro x hx hxc
    rcases hxc with rfl
    rcases hx with h | h | h <;> cases h
  iextc _ := (OthelloRes.o, OthelloRes.zz)
  iextc_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ _
    rcases hx with rfl
    rcases hy with rfl
    rfl
  conjForm _ := ⟨OthelloRes.cc2, rfl⟩

/-- The blank-node assignment $A : \_:z \mapsto zz$ in Subsection 7.2 (line 529). -/
@[expose] def othelloBlankAssign : BlankAssignment OthelloBlank othelloInterp.ir
  | OthelloBlank.z => OthelloRes.zz

/-- The conjecture triple `:Othello conj002:creator _:z` (line 497). -/
@[expose] def othelloConjTriple : RDFTriple OthelloIRI OthelloBlank Empty :=
  ⟨Subject.ofIRI OthelloIRI.othello, OthelloIRI.conj002Creator,
    Object.ofBlank OthelloBlank.z⟩

/-- The conjectural-form triple `conj002:creator conj:isAConjecturalFormOf dc:creator`
(line 498). -/
@[expose] def othelloFormTriple : RDFTriple OthelloIRI OthelloBlank Empty :=
  ⟨Subject.ofIRI OthelloIRI.conj002Creator, OthelloIRI.isAConjecturalFormOf,
    Object.ofIRI OthelloIRI.dcCreator⟩

/-- The blank-node triple `_:z dbpedia-owl:nationality :Arab` (line 499). -/
@[expose] def othelloNationalityTriple : RDFTriple OthelloIRI OthelloBlank Empty :=
  ⟨Subject.ofBlank OthelloBlank.z, OthelloIRI.nationality,
    Object.ofIRI OthelloIRI.arab⟩

/-- The unasserted effective triple `:Othello dc:creator _:z`. -/
@[expose] def othelloEffectiveTriple : RDFTriple OthelloIRI OthelloBlank Empty :=
  ⟨Subject.ofIRI OthelloIRI.othello, OthelloIRI.dcCreator,
    Object.ofBlank OthelloBlank.z⟩

/-- Verification of Subsection 7.2 (lines 556–560): `[othelloInterp + othelloBlankAssign]`
satisfies all three clauses of `:ArabWroteOthello`, while $IEXT(c) = \emptyset$ so the
uncollapsed triple `:Othello dc:creator _:z` remains false. -/
theorem othelloInterp_isModel :
    evalConjTripleWithBlank othelloInterp othelloBlankAssign othelloConjTriple ∧
    evalTripleWithBlank othelloInterp.toSimpleInterpretation
      othelloBlankAssign othelloFormTriple ∧
    evalTripleWithBlank othelloInterp.toSimpleInterpretation
      othelloBlankAssign othelloNationalityTriple ∧
    othelloInterp.iext OthelloRes.c = ∅ ∧
    ¬ evalTripleWithBlank othelloInterp.toSimpleInterpretation
      othelloBlankAssign othelloEffectiveTriple := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [evalConjTripleWithBlank_iff]
    simp only [ConjSimpleInterpretation.memIEXTC_iff, ConjSimpleInterpretation.isConjForm_iff]
    refine ⟨rfl, OthelloRes.zz, rfl, ⟨rfl, rfl⟩,
      OthelloRes.c, Or.inl rfl, ⟨Or.inl rfl, rfl, rfl⟩⟩
  · rw [evalTripleWithBlank_iff]
    refine ⟨Or.inr (Or.inl rfl), OthelloRes.c, rfl, rfl⟩
  · rw [evalTripleWithBlank_iff]
    refine ⟨Or.inr (Or.inr rfl), OthelloRes.a, rfl, rfl⟩
  · rw [evalTripleWithBlank_iff]
    intro h
    obtain ⟨_, oVal, ho, hext⟩ := h
    cases ho
    exact hext

/-! ## Section 8.1: Nested Conjectures (`[I + NESTEDCONJ]`) -/

/-- Inductive syntax of nested conjectures (Subsections 8.1 and 8.1.1, lines 632–735):
- `base`: Level 0 ground conjecture $E_0 = (s_0, cp_0, o_0)$ named by `name`.
- `nestS`: $K^{th}$ Case S conjecture $E_k = (E_{k-1}, cp_k, o_k)$ with a lower-level conjecture
  as subject.
- `nestO`: $K^{th}$ Case O conjecture $E_k = (s_k, cp_k, E_{k-1})$ with a lower-level conjecture
  as object.
- `nestSO`: $K^{th}$ Case SO conjecture $E_k = (E_{(k-1)a}, cp_k, E_{(k-1)b})$ with lower-level
  conjectures as both subject and object. -/
inductive NestedConjecture (IRI : Type u) (Literal : Type v) : Type (max u v) where
  /-- Level 0 (Base Case): named conjecture $E_0 = (s_0, cp_0, o_0)$. -/
  | base (name : IRI) (subject : IRI) (predicate : IRI) (object : GroundTerm IRI Literal)
  /-- $K^{th}$ Case S: named conjecture $E_k = (E_{k-1}, cp_k, o_k)$ with conjecture subject. -/
  | nestS (name : IRI) (subConj : NestedConjecture IRI Literal) (predicate : IRI)
      (object : GroundTerm IRI Literal)
  /-- $K^{th}$ Case O: named conjecture $E_k = (s_k, cp_k, E_{k-1})$ with conjecture object. -/
  | nestO (name : IRI) (subject : IRI) (predicate : IRI)
      (objConj : NestedConjecture IRI Literal)
  /-- $K^{th}$ Case SO: named conjecture $E_k = (E_{(k-1)a}, cp_k, E_{(k-1)b})$ with
  conjectures as both subject and object. -/
  | nestSO (name : IRI) (subConj : NestedConjecture IRI Literal) (predicate : IRI)
      (objConj : NestedConjecture IRI Literal)

/-- The naming IRI $E.\mathrm{name} \in \mathcal{I}$ identifying a nested conjecture $E$ in $IR$. -/
@[expose] def NestedConjecture.name {IRI : Type u} {Literal : Type v} :
    NestedConjecture IRI Literal → IRI
  | .base n _ _ _ => n
  | .nestS n _ _ _ => n
  | .nestO n _ _ _ => n
  | .nestSO n _ _ _ => n

@[simp]
theorem NestedConjecture.name_base {IRI : Type u} {Literal : Type v}
    (n s cp : IRI) (o : GroundTerm IRI Literal) :
    (NestedConjecture.base n s cp o).name = n :=
  rfl

@[simp]
theorem NestedConjecture.name_nestS {IRI : Type u} {Literal : Type v}
    (n : IRI) (e : NestedConjecture IRI Literal) (cp : IRI) (o : GroundTerm IRI Literal) :
    (NestedConjecture.nestS n e cp o).name = n :=
  rfl

@[simp]
theorem NestedConjecture.name_nestO {IRI : Type u} {Literal : Type v}
    (n s cp : IRI) (e : NestedConjecture IRI Literal) :
    (NestedConjecture.nestO n s cp e).name = n :=
  rfl

@[simp]
theorem NestedConjecture.name_nestSO {IRI : Type u} {Literal : Type v}
    (n : IRI) (e₁ : NestedConjecture IRI Literal) (cp : IRI)
    (e₂ : NestedConjecture IRI Literal) :
    (NestedConjecture.nestSO n e₁ cp e₂).name = n :=
  rfl

/-- Nesting level ("stair" height, lines 608–648) of a nested conjecture: `0` at the base case
and `1 + max` of child levels at higher steps. -/
@[expose] def nestedDepth {IRI : Type u} {Literal : Type v} :
    NestedConjecture IRI Literal → ℕ
  | .base _ _ _ _ => 0
  | .nestS _ e _ _ => nestedDepth e + 1
  | .nestO _ _ _ e => nestedDepth e + 1
  | .nestSO _ e₁ _ e₂ => max (nestedDepth e₁) (nestedDepth e₂) + 1

@[simp]
theorem nestedDepth_base {IRI : Type u} {Literal : Type v}
    (n s cp : IRI) (o : GroundTerm IRI Literal) :
    nestedDepth (NestedConjecture.base n s cp o) = 0 :=
  rfl

@[simp]
theorem nestedDepth_nestS {IRI : Type u} {Literal : Type v}
    (n : IRI) (e : NestedConjecture IRI Literal) (cp : IRI) (o : GroundTerm IRI Literal) :
    nestedDepth (NestedConjecture.nestS n e cp o) = nestedDepth e + 1 :=
  rfl

@[simp]
theorem nestedDepth_nestO {IRI : Type u} {Literal : Type v}
    (n s cp : IRI) (e : NestedConjecture IRI Literal) :
    nestedDepth (NestedConjecture.nestO n s cp e) = nestedDepth e + 1 :=
  rfl

@[simp]
theorem nestedDepth_nestSO {IRI : Type u} {Literal : Type v}
    (n : IRI) (e₁ : NestedConjecture IRI Literal) (cp : IRI)
    (e₂ : NestedConjecture IRI Literal) :
    nestedDepth (NestedConjecture.nestSO n e₁ cp e₂) = max (nestedDepth e₁) (nestedDepth e₂) + 1 :=
  rfl

/-- Recursive truth evaluation $[I + NESTEDCONJ]$ of a nested conjecture
(Subsection 8.1.1, lines 659–734), climbing from the base level up through $K^{th}$ Case S,
$K^{th}$ Case O, and $K^{th}$ Case SO. -/
def evalNestedConj {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal) :
    NestedConjecture IRI Literal → Prop
  | .base _ s cp o =>
      I.is cp ∈ I.ipc ∧
        ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation o = some oVal ∧
          I.memIEXTC (I.is cp) (I.is s, oVal)
  | .nestS _ e cp o =>
      evalNestedConj I e ∧
        I.is cp ∈ I.ipc ∧
        ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation o = some oVal ∧
          I.memIEXTC (I.is cp) (I.is e.name, oVal)
  | .nestO _ s cp e =>
      evalNestedConj I e ∧
        I.is cp ∈ I.ipc ∧
        I.memIEXTC (I.is cp) (I.is s, I.is e.name)
  | .nestSO _ e₁ cp e₂ =>
      evalNestedConj I e₁ ∧
        evalNestedConj I e₂ ∧
        I.is cp ∈ I.ipc ∧
        I.memIEXTC (I.is cp) (I.is e₁.name, I.is e₂.name)

@[simp]
theorem evalNestedConj_base {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    (n s cp : IRI) (o : GroundTerm IRI Literal) :
    evalNestedConj I (.base n s cp o) ↔
      I.is cp ∈ I.ipc ∧
        ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation o = some oVal ∧
          I.memIEXTC (I.is cp) (I.is s, oVal) :=
  Iff.rfl

@[simp]
theorem evalNestedConj_nestS {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    (n : IRI) (e : NestedConjecture IRI Literal) (cp : IRI) (o : GroundTerm IRI Literal) :
    evalNestedConj I (.nestS n e cp o) ↔
      evalNestedConj I e ∧
        I.is cp ∈ I.ipc ∧
        ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation o = some oVal ∧
          I.memIEXTC (I.is cp) (I.is e.name, oVal) :=
  Iff.rfl

@[simp]
theorem evalNestedConj_nestO {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    (n s cp : IRI) (e : NestedConjecture IRI Literal) :
    evalNestedConj I (.nestO n s cp e) ↔
      evalNestedConj I e ∧
        I.is cp ∈ I.ipc ∧
        I.memIEXTC (I.is cp) (I.is s, I.is e.name) :=
  Iff.rfl

@[simp]
theorem evalNestedConj_nestSO {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    (n : IRI) (e₁ : NestedConjecture IRI Literal) (cp : IRI)
    (e₂ : NestedConjecture IRI Literal) :
    evalNestedConj I (.nestSO n e₁ cp e₂) ↔
      evalNestedConj I e₁ ∧
        evalNestedConj I e₂ ∧
        I.is cp ∈ I.ipc ∧
        I.memIEXTC (I.is cp) (I.is e₁.name, I.is e₂.name) :=
  Iff.rfl

/-- Reflexive-transitive sub-conjecture relation `IsSubconjecture e' e` stating that `e'` occurs
within the nested conjecture tree `e`. -/
inductive IsSubconjecture {IRI : Type u} {Literal : Type v} :
    NestedConjecture IRI Literal → NestedConjecture IRI Literal → Prop where
  /-- Every nested conjecture is a sub-conjecture of itself. -/
  | refl (e : NestedConjecture IRI Literal) : IsSubconjecture e e
  /-- Sub-conjectures of the subject conjecture in `nestS`. -/
  | nestS {e' e : NestedConjecture IRI Literal} (n cp : IRI)
      (o : GroundTerm IRI Literal) (h : IsSubconjecture e' e) :
      IsSubconjecture e' (.nestS n e cp o)
  /-- Sub-conjectures of the object conjecture in `nestO`. -/
  | nestO {e' e : NestedConjecture IRI Literal} (n s cp : IRI)
      (h : IsSubconjecture e' e) :
      IsSubconjecture e' (.nestO n s cp e)
  /-- Sub-conjectures of the left (subject) conjecture in `nestSO`. -/
  | nestSOLeft {e' e₁ : NestedConjecture IRI Literal} (n cp : IRI)
      (e₂ : NestedConjecture IRI Literal) (h : IsSubconjecture e' e₁) :
      IsSubconjecture e' (.nestSO n e₁ cp e₂)
  /-- Sub-conjectures of the right (object) conjecture in `nestSO`. -/
  | nestSORight {e' e₂ : NestedConjecture IRI Literal} (n : IRI)
      (e₁ : NestedConjecture IRI Literal) (cp : IRI) (h : IsSubconjecture e' e₂) :
      IsSubconjecture e' (.nestSO n e₁ cp e₂)

/-- Any sub-conjecture `e'` of `e` has nesting depth at most `nestedDepth e`. -/
theorem IsSubconjecture.nestedDepth_le {IRI : Type u} {Literal : Type v}
    {e' e : NestedConjecture IRI Literal} (hsub : IsSubconjecture e' e) :
    nestedDepth e' ≤ nestedDepth e := by
  induction hsub with
  | refl => exact le_rfl
  | nestS _ _ _ _ ih => exact Nat.le_succ_of_le ih
  | nestO _ _ _ _ ih => exact Nat.le_succ_of_le ih
  | nestSOLeft _ _ _ _ ih => exact Nat.le_succ_of_le (le_trans ih (le_max_left _ _))
  | nestSORight _ _ _ _ ih => exact Nat.le_succ_of_le (le_trans ih (le_max_right _ _))

/-- Inductive soundness of climbing the stair (Subsection 8.1.1, line 673): if a nested
conjecture `e` at level $k$ evaluates to `true` under $[I + NESTEDCONJ]$, then every nested
sub-conjecture `e'` inside `e` also evaluates to `true`. -/
theorem evalNestedConj_subconjectures_true {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    {e' e : NestedConjecture IRI Literal}
    (hsub : IsSubconjecture e' e) (he : evalNestedConj I e) :
    evalNestedConj I e' := by
  induction hsub with
  | refl => exact he
  | nestS _ _ _ _ ih => exact ih he.1
  | nestO _ _ _ _ ih => exact ih he.1
  | nestSOLeft _ _ _ _ ih => exact ih he.1
  | nestSORight _ _ _ _ ih => exact ih he.2.1

/-! ### Subsection 8.1.2 Worked Model Verification (`:conjecture01`–`:conjecture03`) -/

/-- IRIs appearing in the nested-conjecture example of Subsection 8.1.2 (lines 577–593,
751–765). -/
inductive NestedHamletIRI : Type
  | conjecture01
  | hamlet
  | conj004Creator
  | edwardDeVere
  | isAConjecturalFormOf
  | dcCreator
  | conjecture02
  | conj004WasAttributedTo
  | jThomasLooney
  | provWasAttributedTo
  | conjecture03
  | conj004WasInformedBy
  | provWasInformedBy
  | fabioVitali
  deriving DecidableEq

/-- Literal `<https://bit.ly/3wSH76A>` interpreted by $IL$ in Subsection 8.1.2 (line 763). -/
inductive NestedHamletLiteral : Type
  | url
  deriving DecidableEq

/-- Domain of resources $IR = \{c1, h, cc4, edv, iacf, c, c2, cwa4, jtl, pwa, c3, cwib4, http,
pwib, fv\}$ in Subsection 8.1.2 (line 743). -/
inductive NestedHamletRes : Type
  | c1
  | h
  | cc4
  | edv
  | iacf
  | c
  | c2
  | cwa4
  | jtl
  | pwa
  | c3
  | cwib4
  | http
  | pwib
  | fv
  deriving DecidableEq

/-- The interpretation $I$ constructed in Subsection 8.1.2 (lines 743–775) with `conjForm`
mapping `c ↦ cc4`, `pwa ↦ cwa4`, and `pwib ↦ cwib4`. -/
@[expose] def nestedHamletInterp :
    ConjSimpleInterpretation NestedHamletIRI NestedHamletLiteral where
  ir := NestedHamletRes
  nonempty_ir := ⟨NestedHamletRes.h⟩
  ip := {NestedHamletRes.c, NestedHamletRes.iacf, NestedHamletRes.pwa, NestedHamletRes.pwib}
  iext r := match r with
    | NestedHamletRes.iacf =>
        {(NestedHamletRes.cc4, NestedHamletRes.c),
         (NestedHamletRes.cwa4, NestedHamletRes.pwa),
         (NestedHamletRes.cwib4, NestedHamletRes.pwib)}
    | NestedHamletRes.pwa => {(NestedHamletRes.c3, NestedHamletRes.fv)}
    | _ => ∅
  is i := match i with
    | NestedHamletIRI.conjecture01 => NestedHamletRes.c1
    | NestedHamletIRI.hamlet => NestedHamletRes.h
    | NestedHamletIRI.conj004Creator => NestedHamletRes.cc4
    | NestedHamletIRI.edwardDeVere => NestedHamletRes.edv
    | NestedHamletIRI.isAConjecturalFormOf => NestedHamletRes.iacf
    | NestedHamletIRI.dcCreator => NestedHamletRes.c
    | NestedHamletIRI.conjecture02 => NestedHamletRes.c2
    | NestedHamletIRI.conj004WasAttributedTo => NestedHamletRes.cwa4
    | NestedHamletIRI.jThomasLooney => NestedHamletRes.jtl
    | NestedHamletIRI.provWasAttributedTo => NestedHamletRes.pwa
    | NestedHamletIRI.conjecture03 => NestedHamletRes.c3
    | NestedHamletIRI.conj004WasInformedBy => NestedHamletRes.cwib4
    | NestedHamletIRI.provWasInformedBy => NestedHamletRes.pwib
    | NestedHamletIRI.fabioVitali => NestedHamletRes.fv
  il l := match l with
    | NestedHamletLiteral.url => some NestedHamletRes.http
  ipc := {NestedHamletRes.cc4, NestedHamletRes.cwa4, NestedHamletRes.cwib4}
  disjoint_ip_ipc := by
    rw [Set.disjoint_left]
    intro x hx hxc
    rcases hxc with rfl | rfl | rfl <;> rcases hx with h | h | h | h <;> cases h
  iextc x := match x.1 with
    | NestedHamletRes.cc4 => (NestedHamletRes.h, NestedHamletRes.edv)
    | NestedHamletRes.cwa4 => (NestedHamletRes.c1, NestedHamletRes.jtl)
    | NestedHamletRes.cwib4 => (NestedHamletRes.c2, NestedHamletRes.http)
    | _ => (NestedHamletRes.h, NestedHamletRes.edv)
  iextc_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp at heq ⊢
  conjForm x := match x.1 with
    | NestedHamletRes.c => ⟨NestedHamletRes.cc4, Or.inl rfl⟩
    | NestedHamletRes.pwa => ⟨NestedHamletRes.cwa4, Or.inr (Or.inl rfl)⟩
    | NestedHamletRes.pwib => ⟨NestedHamletRes.cwib4, Or.inr (Or.inr rfl)⟩
    | _ => ⟨NestedHamletRes.cc4, Or.inl rfl⟩

/-- Level 0 conjecture `:conjecture01` (lines 577–580). -/
@[expose] def hamletNestedConj01 : NestedConjecture NestedHamletIRI NestedHamletLiteral :=
  .base NestedHamletIRI.conjecture01 NestedHamletIRI.hamlet
    NestedHamletIRI.conj004Creator (Sum.inl NestedHamletIRI.edwardDeVere)

/-- Level 1 conjecture `:conjecture02` having `:conjecture01` as subject (lines 582–585). -/
@[expose] def hamletNestedConj02 : NestedConjecture NestedHamletIRI NestedHamletLiteral :=
  .nestS NestedHamletIRI.conjecture02 hamletNestedConj01
    NestedHamletIRI.conj004WasAttributedTo (Sum.inl NestedHamletIRI.jThomasLooney)

/-- Level 2 conjecture `:conjecture03` having `:conjecture02` as subject (lines 587–590). -/
@[expose] def hamletNestedConj03 : NestedConjecture NestedHamletIRI NestedHamletLiteral :=
  .nestS NestedHamletIRI.conjecture03 hamletNestedConj02
    NestedHamletIRI.conj004WasInformedBy (Sum.inr NestedHamletLiteral.url)

/-- Outer ground attribution triple `:conjecture03 prov:wasAttributedTo :FabioVitali`
(line 592). -/
@[expose] def hamletOuterAttributionTriple :
    GroundTriple NestedHamletIRI NestedHamletLiteral :=
  ⟨NestedHamletIRI.conjecture03, NestedHamletIRI.provWasAttributedTo,
    Sum.inl NestedHamletIRI.fabioVitali⟩

/-- Conjectural-form declaration `conj004:creator conj:isAConjecturalFormOf dc:creator`
(line 579). -/
@[expose] def hamletFormTriple01 : GroundTriple NestedHamletIRI NestedHamletLiteral :=
  ⟨NestedHamletIRI.conj004Creator, NestedHamletIRI.isAConjecturalFormOf,
    Sum.inl NestedHamletIRI.dcCreator⟩

/-- Conjectural-form declaration
`conj004:wasAttributedTo conj:isAConjecturalFormOf prov:wasAttributedTo` (line 584). -/
@[expose] def hamletFormTriple02 : GroundTriple NestedHamletIRI NestedHamletLiteral :=
  ⟨NestedHamletIRI.conj004WasAttributedTo, NestedHamletIRI.isAConjecturalFormOf,
    Sum.inl NestedHamletIRI.provWasAttributedTo⟩

/-- Conjectural-form declaration
`conj004:wasInformedBy conj:isAConjecturalFormOf prov:wasInformedBy` (line 589). -/
@[expose] def hamletFormTriple03 : GroundTriple NestedHamletIRI NestedHamletLiteral :=
  ⟨NestedHamletIRI.conj004WasInformedBy, NestedHamletIRI.isAConjecturalFormOf,
    Sum.inl NestedHamletIRI.provWasInformedBy⟩

/-- Verification of Subsection 8.1.2 (lines 778–816): `nestedHamletInterp` satisfies all three
nested conjecture levels (`:conjecture01`, `:conjecture02`, `:conjecture03`), the three
`conj:isAConjecturalFormOf` declarations, and the outer attribution triple
`:conjecture03 prov:wasAttributedTo :FabioVitali`. -/
theorem nestedHamletInterp_isModel :
    evalNestedConj nestedHamletInterp hamletNestedConj01 ∧
    evalNestedConj nestedHamletInterp hamletNestedConj02 ∧
    evalNestedConj nestedHamletInterp hamletNestedConj03 ∧
    evalGroundTriple nestedHamletInterp.toSimpleInterpretation hamletOuterAttributionTriple ∧
    evalGroundTriple nestedHamletInterp.toSimpleInterpretation hamletFormTriple01 ∧
    evalGroundTriple nestedHamletInterp.toSimpleInterpretation hamletFormTriple02 ∧
    evalGroundTriple nestedHamletInterp.toSimpleInterpretation hamletFormTriple03 := by
  simp only [hamletNestedConj01, hamletNestedConj02, hamletNestedConj03,
    evalNestedConj_base, evalNestedConj_nestS,
    ConjSimpleInterpretation.memIEXTC_iff, evalGroundTriple_iff]
  have h1 : NestedHamletRes.cc4 ∈ nestedHamletInterp.ipc ∧
      ∃ oVal, evalGroundTerm nestedHamletInterp.toSimpleInterpretation
        (Sum.inl NestedHamletIRI.edwardDeVere) = some oVal ∧
        ∃ h, nestedHamletInterp.iextc ⟨NestedHamletRes.cc4, h⟩ =
          (NestedHamletRes.h, oVal) :=
    ⟨Or.inl rfl, NestedHamletRes.edv, rfl, ⟨Or.inl rfl, rfl⟩⟩
  have h2 : NestedHamletRes.cwa4 ∈ nestedHamletInterp.ipc ∧
      ∃ oVal, evalGroundTerm nestedHamletInterp.toSimpleInterpretation
        (Sum.inl NestedHamletIRI.jThomasLooney) = some oVal ∧
        ∃ h, nestedHamletInterp.iextc ⟨NestedHamletRes.cwa4, h⟩ =
          (NestedHamletRes.c1, oVal) :=
    ⟨Or.inr (Or.inl rfl), NestedHamletRes.jtl, rfl, ⟨Or.inr (Or.inl rfl), rfl⟩⟩
  have h3 : NestedHamletRes.cwib4 ∈ nestedHamletInterp.ipc ∧
      ∃ oVal, evalGroundTerm nestedHamletInterp.toSimpleInterpretation
        (Sum.inr NestedHamletLiteral.url) = some oVal ∧
        ∃ h, nestedHamletInterp.iextc ⟨NestedHamletRes.cwib4, h⟩ =
          (NestedHamletRes.c2, oVal) :=
    ⟨Or.inr (Or.inr rfl), NestedHamletRes.http, rfl, ⟨Or.inr (Or.inr rfl), rfl⟩⟩
  refine ⟨h1, ⟨h1, h2⟩, ⟨⟨h1, h2⟩, h3⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨Or.inr (Or.inr (Or.inl rfl)), NestedHamletRes.fv, rfl, rfl⟩
  · refine ⟨Or.inr (Or.inl rfl), NestedHamletRes.c, rfl, Or.inl rfl⟩
  · refine ⟨Or.inr (Or.inl rfl), NestedHamletRes.pwa, rfl, Or.inr (Or.inl rfl)⟩
  · refine ⟨Or.inr (Or.inl rfl), NestedHamletRes.pwib, rfl, Or.inr (Or.inr rfl)⟩

/-! ## Subsections 8.2–8.3: Conjecture of a Collapse & Cascading Collapses -/

/-- Semantic condition for cascading collapse of a single conjecture triple $E = (s, cp, o)$
by a collapse graph $E_{cg} = \{E_g\ \mathit{conj:collapses}\ E;\ s\ p\ o\ .\}$
(Subsection 8.3, lines 927–951):
1. $I(cp) \in IPC$,
2. $I(p) \in IP$,
3. $CONJFORM(I(p)) = I(cp)$,
4. $\langle I(s), I(o) \rangle \in IEXTC(I(cp))$,
5. $\langle I(s), I(o) \rangle \in IEXT(I(p))$,
6. $I(\mathit{conj:collapses}) \in IP$, and
7. $\langle I(E_g), I(E) \rangle \in IEXT(I(\mathit{conj:collapses}))$. -/
def evalCascadingCollapseTriple {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    (collapsesPred eGraph eConjIRI : IRI)
    (conjTriple : GroundTriple IRI Literal)
    (effPred : IRI) : Prop :=
  I.is conjTriple.predicate ∈ I.ipc ∧
    I.is effPred ∈ I.ip ∧
    I.isConjForm (I.is conjTriple.predicate) (I.is effPred) ∧
    (∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation conjTriple.object = some oVal ∧
      I.memIEXTC (I.is conjTriple.predicate) (I.is conjTriple.subject, oVal) ∧
      (I.is conjTriple.subject, oVal) ∈ I.iext (I.is effPred)) ∧
    I.is collapsesPred ∈ I.ip ∧
    (I.is eGraph, I.is eConjIRI) ∈ I.iext (I.is collapsesPred)

/-- Under `evalCascadingCollapseTriple`, the effective triple $(s, p, o)$ holds in $I$. -/
theorem evalCascadingCollapseTriple.evalEffectiveTriple {IRI : Type u} {Literal : Type v}
    {I : ConjSimpleInterpretation.{u, v, r} IRI Literal}
    {collapsesPred eGraph eConjIRI effPred : IRI}
    {conjTriple : GroundTriple IRI Literal}
    (h : evalCascadingCollapseTriple I collapsesPred eGraph eConjIRI conjTriple effPred) :
    evalGroundTriple I.toSimpleInterpretation
      ⟨conjTriple.subject, effPred, conjTriple.object⟩ := by
  rw [evalGroundTriple_iff]
  obtain ⟨_, hp_ip, _, ⟨oVal, ho, _, hext⟩, _, _⟩ := h
  exact ⟨hp_ip, oVal, ho, hext⟩

/-- Semantic condition for cascading collapse of a conjectural graph $E$ by a collapse graph
$E_{cg}$ containing effective triples $(s_k, p_k, o_k)$ and $E_g\ \mathit{conj:collapses}\ E$
(Subsection 8.3, lines 953–982):
- for every conjecture triple $t = (s_k, cp_k, o_k) \in E$ with effective predicate
  $p_k = \mathrm{effPredOf}\ t$: $I(cp_k) \in IPC$, $I(p_k) \in IP$,
  $CONJFORM(I(p_k)) = I(cp_k)$, $\langle I(s_k), I(o_k) \rangle \in IEXTC(I(cp_k))$, and
  $\langle I(s_k), I(o_k) \rangle \in IEXT(I(p_k))$;
- $I(\mathit{conj:collapses}) \in IP$ and
  $\langle I(E_g), I(E) \rangle \in IEXT(I(\mathit{conj:collapses}))$. -/
def evalCascadingCollapseGraph {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    (collapsesPred eGraph eConjIRI : IRI)
    (E : Set (GroundTriple IRI Literal))
    (effPredOf : GroundTriple IRI Literal → IRI) : Prop :=
  (∀ t ∈ E,
    I.is t.predicate ∈ I.ipc ∧
      I.is (effPredOf t) ∈ I.ip ∧
      I.isConjForm (I.is t.predicate) (I.is (effPredOf t)) ∧
      ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation t.object = some oVal ∧
        I.memIEXTC (I.is t.predicate) (I.is t.subject, oVal) ∧
        (I.is t.subject, oVal) ∈ I.iext (I.is (effPredOf t))) ∧
    I.is collapsesPred ∈ I.ip ∧
    (I.is eGraph, I.is eConjIRI) ∈ I.iext (I.is collapsesPred)

/-- A singleton conjectural graph $\{t\}$ satisfies `evalCascadingCollapseGraph` if and only if
`t` satisfies `evalCascadingCollapseTriple` (Subsection 8.3, lines 916 and 1032). -/
theorem evalCascadingCollapseGraph_singleton_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    (collapsesPred eGraph eConjIRI : IRI)
    (t : GroundTriple IRI Literal) (effPred : IRI) :
    evalCascadingCollapseGraph I collapsesPred eGraph eConjIRI {t} (fun _ ↦ effPred) ↔
      evalCascadingCollapseTriple I collapsesPred eGraph eConjIRI t effPred := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨c1, c2, c3, c4⟩ := h1 t rfl
    exact ⟨c1, c2, c3, c4, h2, h3⟩
  · rintro ⟨c1, c2, c3, c4, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rintro _ rfl
    exact ⟨c1, c2, c3, c4⟩

/-- Cascading collapse theorem (Subsections 8.2–8.3, lines 864–982): when an outer collapse
graph collapses a conjectural collapse graph `EOuter` containing a conjectural collapse triple
`⟨eInnerConjIRI, conjCollapsesPred, Sum.inl eInnerTargetIRI⟩` whose effective predicate is
`collapsesPred`, and the inner conjectural graph `EInner` is collapsed with effective-predicate
map `effInner`, both every outer effective triple in `EOuter` (including the effective inner
collapse link `⟨eInnerConjIRI, collapsesPred, Sum.inl eInnerTargetIRI⟩`) and every inner
effective triple in `EInner` hold as ground RDF triples in $I$. -/
theorem cascadingCollapse_forces_effective {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, r} IRI Literal)
    {collapsesPred eOuterGraph eOuterConjIRI eInnerConjIRI conjCollapsesPred
      eInnerTargetIRI : IRI}
    {EOuter EInner : Set (GroundTriple IRI Literal)}
    {effOuter effInner : GroundTriple IRI Literal → IRI}
    (hOuter : evalCascadingCollapseGraph I collapsesPred eOuterGraph eOuterConjIRI
      EOuter effOuter)
    (hLinkMem :
      (⟨eInnerConjIRI, conjCollapsesPred, Sum.inl eInnerTargetIRI⟩ :
        GroundTriple IRI Literal) ∈ EOuter)
    (hLinkEff :
      effOuter ⟨eInnerConjIRI, conjCollapsesPred, Sum.inl eInnerTargetIRI⟩ = collapsesPred)
    (hInner : evalCascadingCollapseGraph I collapsesPred eInnerConjIRI eInnerTargetIRI
      EInner effInner) :
    (∀ t ∈ EOuter,
      evalGroundTriple I.toSimpleInterpretation ⟨t.subject, effOuter t, t.object⟩) ∧
    evalGroundTriple I.toSimpleInterpretation
      ⟨eInnerConjIRI, collapsesPred, Sum.inl eInnerTargetIRI⟩ ∧
    (∀ t ∈ EInner,
      evalGroundTriple I.toSimpleInterpretation ⟨t.subject, effInner t, t.object⟩) := by
  simp only [evalGroundTriple_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, hp_ip, _, oVal, ho, _, hext⟩ := hOuter.1 t ht
    exact ⟨hp_ip, oVal, ho, hext⟩
  · obtain ⟨_, hp_ip, _, oVal, ho, _, hext⟩ := hOuter.1 _ hLinkMem
    rw [hLinkEff] at hp_ip hext
    exact ⟨hp_ip, oVal, ho, hext⟩
  · intro t ht
    obtain ⟨_, hp_ip, _, oVal, ho, _, hext⟩ := hInner.1 t ht
    exact ⟨hp_ip, oVal, ho, hext⟩

/-! ### Subsection 8.3.1 Worked Model Verification
(`:attribution01`–`:collapseOfcollapseOfAttribution01`) -/

/-- IRIs appearing in the cascading-collapse example of Subsection 8.3.1 (lines 830–903,
999–1013). -/
inductive CascadingIRI : Type
  | attribution01
  | hamlet
  | conj005Creator
  | williamShakespeare
  | isAConjecturalFormOf
  | dcCreator
  | collapseOfAttribution01
  | conj005WasAttributedTo
  | samuelJohnson
  | provWasAttributedTo
  | conj005Collapses
  | conjCollapses
  | provWasInformedBy
  | collapseOfcollapseOfAttribution01
  deriving DecidableEq

/-- Literal `<https://bit.ly/3qgakFT>` interpreted by $IL$ in Subsection 8.3.1 (line 1012). -/
inductive CascadingLiteral : Type
  | url
  deriving DecidableEq

/-- Domain of resources $IR = \{a1, h, cc5, ws, iacf, c, coa1, c5wat, sj, pwat, c5cl, cl, pwib,
url, ccoa1\}$ in Subsection 8.3.1 (line 991). -/
inductive CascadingRes : Type
  | a1
  | h
  | cc5
  | ws
  | iacf
  | c
  | coa1
  | c5wat
  | sj
  | pwat
  | c5cl
  | cl
  | pwib
  | url
  | ccoa1
  deriving DecidableEq

/-- The interpretation $I$ constructed in Subsection 8.3.1 (lines 991–1025) with
`(coa1, a1), (ccoa1, coa1) ∈ iext cl` and `conjForm` mapping `c ↦ cc5`, `pwat ↦ c5wat`, and
`cl ↦ c5cl`. -/
@[expose] def cascadingCollapseInterp :
    ConjSimpleInterpretation CascadingIRI CascadingLiteral where
  ir := CascadingRes
  nonempty_ir := ⟨CascadingRes.h⟩
  ip := {CascadingRes.c, CascadingRes.iacf, CascadingRes.pwat,
    CascadingRes.pwib, CascadingRes.cl}
  iext r := match r with
    | CascadingRes.c => {(CascadingRes.h, CascadingRes.ws)}
    | CascadingRes.iacf =>
        {(CascadingRes.cc5, CascadingRes.c),
         (CascadingRes.c5wat, CascadingRes.pwat),
         (CascadingRes.c5cl, CascadingRes.cl)}
    | CascadingRes.pwat => {(CascadingRes.a1, CascadingRes.sj)}
    | CascadingRes.cl =>
        {(CascadingRes.coa1, CascadingRes.a1),
         (CascadingRes.ccoa1, CascadingRes.coa1)}
    | CascadingRes.pwib => {(CascadingRes.coa1, CascadingRes.url)}
    | _ => ∅
  is i := match i with
    | CascadingIRI.attribution01 => CascadingRes.a1
    | CascadingIRI.hamlet => CascadingRes.h
    | CascadingIRI.conj005Creator => CascadingRes.cc5
    | CascadingIRI.williamShakespeare => CascadingRes.ws
    | CascadingIRI.isAConjecturalFormOf => CascadingRes.iacf
    | CascadingIRI.dcCreator => CascadingRes.c
    | CascadingIRI.collapseOfAttribution01 => CascadingRes.coa1
    | CascadingIRI.conj005WasAttributedTo => CascadingRes.c5wat
    | CascadingIRI.samuelJohnson => CascadingRes.sj
    | CascadingIRI.provWasAttributedTo => CascadingRes.pwat
    | CascadingIRI.conj005Collapses => CascadingRes.c5cl
    | CascadingIRI.conjCollapses => CascadingRes.cl
    | CascadingIRI.provWasInformedBy => CascadingRes.pwib
    | CascadingIRI.collapseOfcollapseOfAttribution01 => CascadingRes.ccoa1
  il l := match l with
    | CascadingLiteral.url => some CascadingRes.url
  ipc := {CascadingRes.cc5, CascadingRes.c5wat, CascadingRes.c5cl}
  disjoint_ip_ipc := by
    rw [Set.disjoint_left]
    intro x hx hxc
    rcases hxc with rfl | rfl | rfl <;> rcases hx with h | h | h | h | h <;> cases h
  iextc x := match x.1 with
    | CascadingRes.cc5 => (CascadingRes.h, CascadingRes.ws)
    | CascadingRes.c5wat => (CascadingRes.a1, CascadingRes.sj)
    | CascadingRes.c5cl => (CascadingRes.coa1, CascadingRes.a1)
    | _ => (CascadingRes.h, CascadingRes.ws)
  iextc_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp at heq ⊢
  conjForm x := match x.1 with
    | CascadingRes.c => ⟨CascadingRes.cc5, Or.inl rfl⟩
    | CascadingRes.pwat => ⟨CascadingRes.c5wat, Or.inr (Or.inl rfl)⟩
    | CascadingRes.cl => ⟨CascadingRes.c5cl, Or.inr (Or.inr rfl)⟩
    | _ => ⟨CascadingRes.cc5, Or.inl rfl⟩

/-- Conjecture triple `:Hamlet conj005:creator :WilliamShakespeare` in `:attribution01`
(line 881). -/
@[expose] def attribution01ConjTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.hamlet, CascadingIRI.conj005Creator, Sum.inl CascadingIRI.williamShakespeare⟩

/-- Conjectural-form triple `conj005:creator conj:isAConjecturalFormOf dc:creator` (line 882). -/
@[expose] def attribution01FormTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.conj005Creator, CascadingIRI.isAConjecturalFormOf, Sum.inl CascadingIRI.dcCreator⟩

/-- Conjecture triple `:attribution01 conj005:wasAttributedTo :SamuelJohnson` in
`:collapseOfAttribution01` (line 886). -/
@[expose] def collapseOfAttr01WasAttrTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.attribution01, CascadingIRI.conj005WasAttributedTo,
    Sum.inl CascadingIRI.samuelJohnson⟩

/-- Conjectural-form triple `conj005:wasAttributedTo conj:isAConjecturalFormOf
prov:wasAttributedTo` (line 887). -/
@[expose] def collapseOfAttr01WasAttrFormTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.conj005WasAttributedTo, CascadingIRI.isAConjecturalFormOf,
    Sum.inl CascadingIRI.provWasAttributedTo⟩

/-- Conjecture triple `:collapseOfAttribution01 conj005:collapses :attribution01` in
`:collapseOfAttribution01` (line 889). -/
@[expose] def collapseOfAttr01CollapsesTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.collapseOfAttribution01, CascadingIRI.conj005Collapses,
    Sum.inl CascadingIRI.attribution01⟩

/-- Conjectural-form triple `conj005:collapses conj:isAConjecturalFormOf conj:collapses`
(line 890). -/
@[expose] def collapseOfAttr01CollapsesFormTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.conj005Collapses, CascadingIRI.isAConjecturalFormOf,
    Sum.inl CascadingIRI.conjCollapses⟩

/-- Outer provenance triple `:collapseOfAttribution01 prov:wasInformedBy
<https://bit.ly/3qgakFT>` (line 892). -/
@[expose] def collapseOfAttr01InformedByTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.collapseOfAttribution01, CascadingIRI.provWasInformedBy,
    Sum.inr CascadingLiteral.url⟩

/-- Effective triple `:attribution01 prov:wasAttributedTo :SamuelJohnson` in
`:collapseOfcollapseOfAttribution01` (line 895). -/
@[expose] def collapseOfCollapseEffWasAttrTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.attribution01, CascadingIRI.provWasAttributedTo,
    Sum.inl CascadingIRI.samuelJohnson⟩

/-- Effective inner collapse triple `:collapseOfAttribution01 conj:collapses :attribution01` in
`:collapseOfcollapseOfAttribution01` (line 897). -/
@[expose] def collapseOfCollapseEffInnerCollTriple :
    GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.collapseOfAttribution01, CascadingIRI.conjCollapses,
    Sum.inl CascadingIRI.attribution01⟩

/-- Effective outer collapse triple `:collapseOfcollapseOfAttribution01 conj:collapses
:collapseOfAttribution01` in `:collapseOfcollapseOfAttribution01` (line 899). -/
@[expose] def collapseOfCollapseEffOuterCollTriple :
    GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.collapseOfcollapseOfAttribution01, CascadingIRI.conjCollapses,
    Sum.inl CascadingIRI.collapseOfAttribution01⟩

/-- Final effective triple `:Hamlet dc:creator :WilliamShakespeare` in
`:collapseOfcollapseOfAttribution01` (line 902). -/
@[expose] def collapseOfCollapseEffCreatorTriple : GroundTriple CascadingIRI CascadingLiteral :=
  ⟨CascadingIRI.hamlet, CascadingIRI.dcCreator, Sum.inl CascadingIRI.williamShakespeare⟩

/-- Effective-predicate map for the conjectural graph `:collapseOfAttribution01`. -/
@[expose] def collapseOfAttr01EffPred : GroundTriple CascadingIRI CascadingLiteral → CascadingIRI
  | ⟨_, CascadingIRI.conj005WasAttributedTo, _⟩ => CascadingIRI.provWasAttributedTo
  | ⟨_, CascadingIRI.conj005Collapses, _⟩ => CascadingIRI.conjCollapses
  | _ => CascadingIRI.dcCreator

/-- Verification of Subsection 8.3.1 (lines 1028–1065): `cascadingCollapseInterp` satisfies
both the triple-level cascading collapse of `:attribution01` and the graph-level cascading
collapse of `:collapseOfAttribution01`, together with all conjecture, conjectural-form,
provenance, and effective triples of the example. -/
theorem cascadingCollapseInterp_isModel :
    evalCascadingCollapseTriple cascadingCollapseInterp CascadingIRI.conjCollapses
      CascadingIRI.collapseOfAttribution01 CascadingIRI.attribution01
      attribution01ConjTriple CascadingIRI.dcCreator ∧
    evalCascadingCollapseGraph cascadingCollapseInterp CascadingIRI.conjCollapses
      CascadingIRI.collapseOfcollapseOfAttribution01 CascadingIRI.collapseOfAttribution01
      {collapseOfAttr01WasAttrTriple, collapseOfAttr01CollapsesTriple}
      collapseOfAttr01EffPred ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation attribution01FormTriple ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation
      collapseOfAttr01WasAttrFormTriple ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation
      collapseOfAttr01CollapsesFormTriple ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation
      collapseOfAttr01InformedByTriple ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation
      collapseOfCollapseEffWasAttrTriple ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation
      collapseOfCollapseEffInnerCollTriple ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation
      collapseOfCollapseEffOuterCollTriple ∧
    evalGroundTriple cascadingCollapseInterp.toSimpleInterpretation
      collapseOfCollapseEffCreatorTriple := by
  simp only [evalCascadingCollapseTriple, evalCascadingCollapseGraph,
    ConjSimpleInterpretation.isConjForm_iff, ConjSimpleInterpretation.memIEXTC_iff,
    evalGroundTriple_iff]
  have hInner : CascadingRes.cc5 ∈ cascadingCollapseInterp.ipc ∧
      CascadingRes.c ∈ cascadingCollapseInterp.ip ∧
      (∃ (hp : CascadingRes.c ∈ cascadingCollapseInterp.ip)
        (hcp : CascadingRes.cc5 ∈ cascadingCollapseInterp.ipc),
        cascadingCollapseInterp.conjForm ⟨CascadingRes.c, hp⟩ = ⟨CascadingRes.cc5, hcp⟩) ∧
      (∃ oVal, evalGroundTerm cascadingCollapseInterp.toSimpleInterpretation
        (Sum.inl CascadingIRI.williamShakespeare) = some oVal ∧
        (∃ h, cascadingCollapseInterp.iextc ⟨CascadingRes.cc5, h⟩ = (CascadingRes.h, oVal)) ∧
        (CascadingRes.h, oVal) ∈ cascadingCollapseInterp.iext CascadingRes.c) ∧
      CascadingRes.cl ∈ cascadingCollapseInterp.ip ∧
      (CascadingRes.coa1, CascadingRes.a1) ∈ cascadingCollapseInterp.iext CascadingRes.cl :=
    ⟨Or.inl rfl, Or.inl rfl,
      ⟨Or.inl rfl, Or.inl rfl, rfl⟩,
      ⟨CascadingRes.ws, rfl, ⟨Or.inl rfl, rfl⟩, rfl⟩,
      Or.inr (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl⟩
  have hOuter : (∀ t ∈ ({collapseOfAttr01WasAttrTriple,
      collapseOfAttr01CollapsesTriple} : Set (GroundTriple CascadingIRI CascadingLiteral)),
      cascadingCollapseInterp.is t.predicate ∈ cascadingCollapseInterp.ipc ∧
        cascadingCollapseInterp.is (collapseOfAttr01EffPred t) ∈ cascadingCollapseInterp.ip ∧
        (∃ (hp : cascadingCollapseInterp.is (collapseOfAttr01EffPred t) ∈
            cascadingCollapseInterp.ip)
          (hcp : cascadingCollapseInterp.is t.predicate ∈ cascadingCollapseInterp.ipc),
          cascadingCollapseInterp.conjForm
            ⟨cascadingCollapseInterp.is (collapseOfAttr01EffPred t), hp⟩ =
            ⟨cascadingCollapseInterp.is t.predicate, hcp⟩) ∧
        ∃ oVal, evalGroundTerm cascadingCollapseInterp.toSimpleInterpretation t.object =
          some oVal ∧
          (∃ h, cascadingCollapseInterp.iextc ⟨cascadingCollapseInterp.is t.predicate, h⟩ =
            (cascadingCollapseInterp.is t.subject, oVal)) ∧
          (cascadingCollapseInterp.is t.subject, oVal) ∈
            cascadingCollapseInterp.iext
              (cascadingCollapseInterp.is (collapseOfAttr01EffPred t))) ∧
      CascadingRes.cl ∈ cascadingCollapseInterp.ip ∧
      (CascadingRes.ccoa1, CascadingRes.coa1) ∈ cascadingCollapseInterp.iext CascadingRes.cl := by
    refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), Or.inr rfl⟩
    intro t ht
    rcases ht with rfl | rfl
    · refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl), rfl⟩,
        CascadingRes.sj, rfl, ⟨Or.inr (Or.inl rfl), rfl⟩, rfl⟩
    · refine ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), Or.inr (Or.inr rfl), rfl⟩,
        CascadingRes.a1, rfl, ⟨Or.inr (Or.inr rfl), rfl⟩, Or.inl rfl⟩
  refine ⟨hInner, hOuter, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Or.inr (Or.inl rfl), CascadingRes.c, rfl, Or.inl rfl⟩
  · refine ⟨Or.inr (Or.inl rfl), CascadingRes.pwat, rfl, Or.inr (Or.inl rfl)⟩
  · refine ⟨Or.inr (Or.inl rfl), CascadingRes.cl, rfl, Or.inr (Or.inr rfl)⟩
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), CascadingRes.url, rfl, rfl⟩
  · refine ⟨Or.inr (Or.inr (Or.inl rfl)), CascadingRes.sj, rfl, rfl⟩
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), CascadingRes.a1, rfl, Or.inl rfl⟩
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), CascadingRes.coa1, rfl, Or.inr rfl⟩
  · refine ⟨Or.inl rfl, CascadingRes.ws, rfl, rfl⟩

end Papers.arxiv_2110_08920
