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
# Collapse to Reality, Conjectural Graphs, and Collapse Graphs

Formalizes Sections 5 ("Collapse to reality", including Subsection 5.1 `[I + COLLAPSE]` and
Subsection 5.2 model verification) and 6 ("Conjectural Graphs and Collapse Graphs", including
Subsections 6.1 and 6.2) of Alessio Rolfini, *Semantics of Conjectures* (`arXiv:2110.08920v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_08920.CollapseTripleSet`: bundle of a conjecture triple $E = (s, cp, o)$,
  its collapsing triple $E_{cot} = (s, p, o)$, and the naming IRIs forming the collapse triple
  $(E_{cot}, \mathrm{collapses}, E)$ (Section 5).
- `Papers.arxiv_2110_08920.evalCollapseToReality`: truth conditions for `[I + COLLAPSE]`
  (Subsection 5.1, lines 325–348).
- `Papers.arxiv_2110_08920.evalCollapseToReality_implies_conj_and_effective`: collapse to
  reality entails both `evalConjTriple` on $E$ and `evalGroundTriple` on $E_{cot}$.
- `Papers.arxiv_2110_08920.shakespeareCollapseInterp` and
  `Papers.arxiv_2110_08920.shakespeareCollapseInterp_isModel`: model verification for the
  `:attr1` / `:attr1Cot` collapse bundle (Subsection 5.2, lines 350–388).
- `Papers.arxiv_2110_08920.ConjecturalGraph`,
  `Papers.arxiv_2110_08920.evalConjecturalGraph`, and
  `Papers.arxiv_2110_08920.deVereConjecturalGraph_isModel`: ground conjectural graph
  semantics and verification on `:deVereWroteHamlet` (Subsection 6.1, lines 407–439).
- `Papers.arxiv_2110_08920.CollapseGraph`, `Papers.arxiv_2110_08920.evalCollapseGraph`, and
  `Papers.arxiv_2110_08920.collapseToReality_to_collapseGraph`: collapse graph semantics and
  preservation of model satisfaction when merging $E_{cot}$ and the collapse triple into a
  collapse graph such as `:collapseOfattr1` (Section 5, lines 389–403; Subsection 6.2,
  lines 441–475).

## Source correspondence

- `conj-semantics.tex`, Section 5 (lines 262–405) and Section 6
  (lines 406–475).
-/

public section

namespace Papers.arxiv_2110_08920

universe u v w

/-! ### Section 5 & Subsection 5.1: Collapse to Reality (`[I + COLLAPSE]`) -/

/-- A collapse-to-reality triple bundle (Section 5, lines 269–305 and 325–335), pairing:
- the conjecture triple $E = (s, cp, o)$ named by `conjTripleName` (e.g., `:attr1`),
- the collapsing triple $E_{cot} = (s, p, o)$ named by `collapsingTripleName` (e.g.,
  `:attr1Cot`), and
- the collapse triple $(E_{cot}, \mathrm{collapses}, E)$. -/
@[ext]
structure CollapseTripleSet (IRI : Type u) (Literal : Type v) : Type (max u v) where
  /-- Common subject IRI $s$ of the conjecture triple and the collapsing triple. -/
  subject : IRI
  /-- Conjectural predicate IRI $cp$ of the conjecture triple $E = (s, cp, o)$. -/
  conjPred : IRI
  /-- Effective predicate IRI $p$ of the collapsing triple $E_{cot} = (s, p, o)$. -/
  effectivePred : IRI
  /-- Common ground object term $o \in \mathcal{I} \cup \mathcal{L}$. -/
  object : GroundTerm IRI Literal
  /-- IRI naming the conjecture triple $E$ in the RDF dataset (e.g., `:attr1`). -/
  conjTripleName : IRI
  /-- IRI naming the collapsing triple $E_{cot}$ in the RDF dataset (e.g., `:attr1Cot`). -/
  collapsingTripleName : IRI

/-- The conjecture triple $E = (s, cp, o)$ of a `CollapseTripleSet`. -/
@[expose] def CollapseTripleSet.conjectureTriple {IRI : Type u} {Literal : Type v}
    (bundle : CollapseTripleSet IRI Literal) : GroundTriple IRI Literal :=
  ⟨bundle.subject, bundle.conjPred, bundle.object⟩

/-- The collapsing triple $E_{cot} = (s, p, o)$ of a `CollapseTripleSet`. -/
@[expose] def CollapseTripleSet.collapsingTriple {IRI : Type u} {Literal : Type v}
    (bundle : CollapseTripleSet IRI Literal) : GroundTriple IRI Literal :=
  ⟨bundle.subject, bundle.effectivePred, bundle.object⟩

/-- The collapse triple $(E_{cot}, \mathrm{collapses}, E)$ of a `CollapseTripleSet` as a
ground RDF triple over the triple-naming IRIs. -/
@[expose] def CollapseTripleSet.collapseTriple {IRI : Type u} {Literal : Type v}
    (bundle : CollapseTripleSet IRI Literal) (collapsesIRI : IRI) :
    GroundTriple IRI Literal :=
  ⟨bundle.collapsingTripleName, collapsesIRI, Sum.inl bundle.conjTripleName⟩

/-- The underlying set-theoretic `CollapseMetaTriple` $((s, p, o), \mathrm{collapses},
(s, cp, o))$ associated with a `CollapseTripleSet` (Section 2, Eq. 3; Section 5, line 319). -/
def CollapseTripleSet.toCollapseMetaTriple {IRI : Type u} {Literal : Type v}
    (bundle : CollapseTripleSet IRI Literal) (collapsesIRI : IRI) :
    CollapseMetaTriple IRI Empty Literal :=
  mkCollapseMetaTriple (Subject.ofIRI bundle.subject) bundle.effectivePred bundle.conjPred
    (match bundle.object with
    | Sum.inl i => Object.ofIRI i
    | Sum.inr l => Object.ofLiteral l)
    collapsesIRI

/-- Semantic truth condition for `[I + COLLAPSE]` on a collapse bundle
`bundle = (E, E_{cot}, E_{collapse})` (Subsection 5.1, lines 325–348):
1. $I(cp) \in IPC$,
2. $I(p) \in IP$,
3. $CONJFORM(I(p)) = I(cp)$,
4. $\langle I(s), I(o) \rangle \in IEXTC(I(cp))$,
5. $\langle I(s), I(o) \rangle \in IEXT(I(p))$,
6. $collapses(I(s), I(p), I(o)) = (I(s), I(cp), I(o))$, and
7. the collapse triple $E_{collapse} = (E_{cot}, \mathrm{collapses}, E)$ holds in $I$, i.e.,
   $I(\mathrm{collapses}) \in IP$ and
   $\langle I(E_{cot}), I(E) \rangle \in IEXT(I(\mathrm{collapses}))$;
otherwise $I(E) = \mathrm{false}$, $I(E_{cot}) = \mathrm{false}$, and
$I(E_{collapse}) = \mathrm{false}$. -/
def evalCollapseToReality {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (collapsesIRI : IRI)
    (pconj : RDFTriple I.ir Empty Empty → Option (RDFTriple I.ir Empty Empty))
    (bundle : CollapseTripleSet IRI Literal) : Prop :=
  I.is bundle.conjPred ∈ I.ipc ∧
    I.is bundle.effectivePred ∈ I.ip ∧
    I.isConjForm (I.is bundle.conjPred) (I.is bundle.effectivePred) ∧
    (∃ oVal : I.ir,
      evalGroundTerm I.toSimpleInterpretation bundle.object = some oVal ∧
      I.memIEXTC (I.is bundle.conjPred) (I.is bundle.subject, oVal) ∧
      (I.is bundle.subject, oVal) ∈ I.iext (I.is bundle.effectivePred) ∧
      collapses pconj ⟨Subject.ofIRI (I.is bundle.subject), I.is bundle.effectivePred,
        Object.ofIRI oVal⟩ =
        some ⟨Subject.ofIRI (I.is bundle.subject), I.is bundle.conjPred,
          Object.ofIRI oVal⟩) ∧
    I.is collapsesIRI ∈ I.ip ∧
    (I.is bundle.collapsingTripleName, I.is bundle.conjTripleName) ∈
      I.iext (I.is collapsesIRI)

/-- Unfolding characterization of `evalCollapseToReality`. -/
@[simp]
theorem evalCollapseToReality_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (collapsesIRI : IRI)
    (pconj : RDFTriple I.ir Empty Empty → Option (RDFTriple I.ir Empty Empty))
    (bundle : CollapseTripleSet IRI Literal) :
    evalCollapseToReality I collapsesIRI pconj bundle ↔
      I.is bundle.conjPred ∈ I.ipc ∧
      I.is bundle.effectivePred ∈ I.ip ∧
      I.isConjForm (I.is bundle.conjPred) (I.is bundle.effectivePred) ∧
      (∃ oVal : I.ir,
        evalGroundTerm I.toSimpleInterpretation bundle.object = some oVal ∧
        I.memIEXTC (I.is bundle.conjPred) (I.is bundle.subject, oVal) ∧
        (I.is bundle.subject, oVal) ∈ I.iext (I.is bundle.effectivePred) ∧
        collapses pconj ⟨Subject.ofIRI (I.is bundle.subject), I.is bundle.effectivePred,
          Object.ofIRI oVal⟩ =
          some ⟨Subject.ofIRI (I.is bundle.subject), I.is bundle.conjPred,
            Object.ofIRI oVal⟩) ∧
      I.is collapsesIRI ∈ I.ip ∧
      (I.is bundle.collapsingTripleName, I.is bundle.conjTripleName) ∈
        I.iext (I.is collapsesIRI) :=
  Iff.rfl

/-- Collapse to reality implies both that the conjecture triple $E = (s, cp, o)$ evaluates to
`true` under `evalConjTriple` and that the collapsing triple $E_{cot} = (s, p, o)$ evaluates to
`true` under `evalGroundTriple` (Subsection 5.1, lines 339–345). -/
theorem evalCollapseToReality_implies_conj_and_effective {IRI : Type u} {Literal : Type v}
    {I : ConjSimpleInterpretation.{u, v, w} IRI Literal}
    {collapsesIRI : IRI}
    {pconj : RDFTriple I.ir Empty Empty → Option (RDFTriple I.ir Empty Empty)}
    {bundle : CollapseTripleSet IRI Literal}
    (h : evalCollapseToReality I collapsesIRI pconj bundle) :
    evalConjTriple I bundle.conjectureTriple ∧
      evalGroundTriple I.toSimpleInterpretation bundle.collapsingTriple := by
  obtain ⟨hcp_ipc, hp_ip, hform, ⟨oVal, ho, hextc, hext, _⟩, _⟩ := h
  rw [evalConjTriple_iff, evalGroundTriple_iff]
  refine ⟨?_, ?_⟩
  · exact ⟨hcp_ipc, oVal, ho, hextc, I.is bundle.effectivePred, hp_ip, hform⟩
  · exact ⟨hp_ip, oVal, ho, hext⟩

/-! ### Subsection 5.2: Worked Model Verification (`:attr1` / `:attr1Cot`) -/

/-- IRIs appearing in the worked collapse example of Section 5 and Subsection 5.2
(lines 281–293 and 360–367). -/
inductive ShakespeareIRI : Type
  | attr1
  | hamlet
  | conj003Creator
  | shakespeare
  | isAConjecturalFormOf
  | dcCreator
  | attr1Cot
  | collapses
  deriving DecidableEq

/-- Domain of resources $IR = \{a1, h, cc3, s, iacf, c, a1cot, cl\}$ in Subsection 5.2
(line 354). -/
inductive ShakespeareRes : Type
  | a1
  | h
  | cc3
  | s
  | iacf
  | c
  | a1cot
  | cl
  deriving DecidableEq

/-- The `[I + COLLAPSE]` interpretation constructed in Subsection 5.2 (lines 353–373), with
`(a1cot, a1) ∈ iext cl` so that `:attr1Cot conj:collapses :attr1` (line 291) is satisfied. -/
@[expose] def shakespeareCollapseInterp : ConjSimpleInterpretation ShakespeareIRI Empty where
  ir := ShakespeareRes
  nonempty_ir := ⟨ShakespeareRes.h⟩
  ip := {ShakespeareRes.iacf, ShakespeareRes.c, ShakespeareRes.cl}
  iext r := match r with
    | ShakespeareRes.iacf => {(ShakespeareRes.cc3, ShakespeareRes.c)}
    | ShakespeareRes.c => {(ShakespeareRes.h, ShakespeareRes.s)}
    | ShakespeareRes.cl => {(ShakespeareRes.a1cot, ShakespeareRes.a1)}
    | _ => ∅
  is i := match i with
    | ShakespeareIRI.attr1 => ShakespeareRes.a1
    | ShakespeareIRI.hamlet => ShakespeareRes.h
    | ShakespeareIRI.conj003Creator => ShakespeareRes.cc3
    | ShakespeareIRI.shakespeare => ShakespeareRes.s
    | ShakespeareIRI.isAConjecturalFormOf => ShakespeareRes.iacf
    | ShakespeareIRI.dcCreator => ShakespeareRes.c
    | ShakespeareIRI.attr1Cot => ShakespeareRes.a1cot
    | ShakespeareIRI.collapses => ShakespeareRes.cl
  il l := nomatch l
  ipc := {ShakespeareRes.cc3}
  disjoint_ip_ipc := by
    rw [Set.disjoint_left]
    intro x hx hxc
    rcases hxc with rfl
    rcases hx with h | h | h
    · cases h
    · cases h
    · cases h
  iextc _ := (ShakespeareRes.h, ShakespeareRes.s)
  iextc_injective := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ _
    rcases ha with rfl
    rcases hb with rfl
    rfl
  conjForm _ := ⟨ShakespeareRes.cc3, rfl⟩

/-- Semantic collapsing partial function for the Shakespeare model (Subsection 5.2, line 382),
mapping `(h, c, s)` to `(h, cc3, s)`. -/
@[expose] def shakespearePConj :
    RDFTriple shakespeareCollapseInterp.ir Empty Empty →
      Option (RDFTriple shakespeareCollapseInterp.ir Empty Empty)
  | ⟨Sum.inl ShakespeareRes.h, ShakespeareRes.c, Sum.inl ShakespeareRes.s⟩ =>
      some ⟨Subject.ofIRI ShakespeareRes.h, ShakespeareRes.cc3, Object.ofIRI ShakespeareRes.s⟩
  | _ => none

/-- The `:attr1` / `:attr1Cot` collapse bundle of Section 5 (lines 281–293). -/
@[expose] def shakespeareCollapseBundle : CollapseTripleSet ShakespeareIRI Empty where
  subject := ShakespeareIRI.hamlet
  conjPred := ShakespeareIRI.conj003Creator
  effectivePred := ShakespeareIRI.dcCreator
  object := Sum.inl ShakespeareIRI.shakespeare
  conjTripleName := ShakespeareIRI.attr1
  collapsingTripleName := ShakespeareIRI.attr1Cot

/-- Verification of Subsection 5.2 (lines 375–387): `shakespeareCollapseInterp` satisfies all
semantic conditions of `[I + COLLAPSE]` for the `:attr1` / `:attr1Cot` collapse bundle. -/
theorem shakespeareCollapseInterp_isModel :
    evalCollapseToReality shakespeareCollapseInterp ShakespeareIRI.collapses
      shakespearePConj shakespeareCollapseBundle := by
  simp only [evalCollapseToReality_iff, ConjSimpleInterpretation.isConjForm_iff,
    ConjSimpleInterpretation.memIEXTC_iff, collapses_eq_some_iff]
  refine ⟨rfl, Or.inr (Or.inl rfl), ⟨Or.inr (Or.inl rfl), rfl, rfl⟩,
    ⟨ShakespeareRes.s, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩,
    Or.inr (Or.inr rfl), rfl⟩

/-! ### Subsection 6.1: Conjectural Graphs -/

/-- A ground conjectural graph $G$ (Subsection 6.1, lines 408–413), composed of:
- ground conjecture triples $s\ cp\ o$ (`conjTriples`), and
- `conj:isAConjecturalFormOf` declaration pairs $(cp, p)$ representing triples
  $cp\ \mathrm{conj{:}isAConjecturalFormOf}\ p$ (`formTriples`). -/
@[ext]
structure ConjecturalGraph (IRI : Type u) (Literal : Type v) : Type (max u v) where
  /-- Ground conjecture triples $s\ cp\ o$ in the conjectural graph. -/
  conjTriples : Set (GroundTriple IRI Literal)
  /-- Pairs `(cp, p)` representing `cp conj:isAConjecturalFormOf p` triples in the graph. -/
  formTriples : Set (IRI × IRI)

/-- Truth condition for a ground conjectural graph $G$ under $I$
(Subsection 6.1, lines 414–438):
- Every conjecture triple $E = (s, cp, o) \in G$ satisfies `evalConjTriple I E` (so
  $I(cp) \in IPC$, $\langle I(s), I(o) \rangle \in IEXTC(I(cp))$, and
  $I(cp) \in CONJFORM(I(p))$ for some $I(p) \in IP$) and is unique in $G$ (its conjectural
  predicate $cp$ is used in at most one conjecture triple of $G$).
- Every `conj:isAConjecturalFormOf` triple $cp\ \mathrm{iacf}\ p$ in $G$ satisfies
  $I(cp) \in IPC$, $I(p) \in IP$, $I(cp) \in CONJFORM(I(p))$, $I(\mathrm{iacf}) \in IP$, and
  $\langle I(cp), I(p) \rangle \in IEXT(I(\mathrm{iacf}))$.
- $I(G) = \mathrm{true}$ iff every triple in $G$ evaluates to $\mathrm{true}$. -/
def evalConjecturalGraph {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (iacfIRI : IRI) (G : ConjecturalGraph IRI Literal) : Prop :=
  (∀ t ∈ G.conjTriples, evalConjTriple I t) ∧
    (∀ t₁ ∈ G.conjTriples, ∀ t₂ ∈ G.conjTriples, t₁.predicate = t₂.predicate → t₁ = t₂) ∧
    (∀ pair ∈ G.formTriples,
      I.is pair.1 ∈ I.ipc ∧
      I.is pair.2 ∈ I.ip ∧
      I.isConjForm (I.is pair.1) (I.is pair.2) ∧
      I.is iacfIRI ∈ I.ip ∧
      (I.is pair.1, I.is pair.2) ∈ I.iext (I.is iacfIRI))

/-- Unfolding characterization of `evalConjecturalGraph`. -/
@[simp]
theorem evalConjecturalGraph_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (iacfIRI : IRI) (G : ConjecturalGraph IRI Literal) :
    evalConjecturalGraph I iacfIRI G ↔
      (∀ t ∈ G.conjTriples, evalConjTriple I t) ∧
      (∀ t₁ ∈ G.conjTriples, ∀ t₂ ∈ G.conjTriples, t₁.predicate = t₂.predicate → t₁ = t₂) ∧
      (∀ pair ∈ G.formTriples,
        I.is pair.1 ∈ I.ipc ∧
        I.is pair.2 ∈ I.ip ∧
        I.isConjForm (I.is pair.1) (I.is pair.2) ∧
        I.is iacfIRI ∈ I.ip ∧
        (I.is pair.1, I.is pair.2) ∈ I.iext (I.is iacfIRI)) :=
  Iff.rfl

/-- The `:deVereWroteHamlet` conjectural graph from Subsection 4.1 (lines 229–234),
containing `:Hamlet conj001:creator :EdwardDeVere` and
`conj001:creator conj:isAConjecturalFormOf dc:creator`. -/
@[expose] def deVereConjecturalGraph : ConjecturalGraph DeVereIRI Empty where
  conjTriples := {deVereConjTriple}
  formTriples := {(DeVereIRI.conj001Creator, DeVereIRI.dcCreator)}

/-- Verification of Subsection 4.1's `:deVereWroteHamlet` graph under `evalConjecturalGraph`
(Subsection 6.1). -/
theorem deVereConjecturalGraph_isModel :
    evalConjecturalGraph deVereInterp DeVereIRI.isAConjecturalFormOf deVereConjecturalGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases ht with rfl
    exact deVereInterp_isModel.1
  · intro t₁ ht₁ t₂ ht₂ _
    rcases ht₁ with rfl
    rcases ht₂ with rfl
    rfl
  · intro pair hpair
    rcases hpair with rfl
    simp only [ConjSimpleInterpretation.isConjForm_iff]
    exact ⟨rfl, Or.inl rfl, ⟨Or.inl rfl, rfl, rfl⟩, Or.inr rfl, rfl⟩

/-! ### Subsection 6.2: Collapse Graphs -/

/-- A ground collapse graph $G$ (Subsection 6.2, lines 441–450), composed of:
- effective ground triples $s\ p\ o$ (`effectiveTriples`), and
- collapse triples $E_{collapse}\ \mathrm{conj{:}collapses}\ E_{conj}$ (`collapseTriples`). -/
@[ext]
structure CollapseGraph (IRI : Type u) (Literal : Type v) : Type (max u v) where
  /-- Effective ground triples $s\ p\ o$ in the collapse graph. -/
  effectiveTriples : Set (GroundTriple IRI Literal)
  /-- Collapse declaration triples $E_{collapse}\ \mathrm{conj{:}collapses}\ E_{conj}$. -/
  collapseTriples : Set (GroundTriple IRI Literal)

/-- Truth condition for a ground collapse graph $G$ relative to a conjecture triple
$E_{conj} = (s, cp, o)$ and collapse graph IRI $E_{collapse}$ (Subsection 6.2, lines 451–474):
- Every effective triple $E = (s', p, o') \in G$ evaluates to `true` under `evalGroundTriple`
  and satisfies $CONJFORM(I(p)) = I(cp)$ where $cp = E_{conj}.\mathrm{predicate}$.
- Every collapse triple $E \in G$ has subject $E_{collapse}$, predicate `collapsesIRI`,
  $I(\mathrm{collapses}) \in IP$, and $\langle I(E_{collapse}), I(E_{conj}) \rangle \in
  IEXT(I(\mathrm{collapses}))$.
- $I(G) = \mathrm{true}$ iff every triple in $G$ evaluates to $\mathrm{true}$. -/
def evalCollapseGraph {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (collapsesIRI : IRI)
    (E_conj : GroundTriple IRI Literal)
    (E_collapse : IRI)
    (G : CollapseGraph IRI Literal) : Prop :=
  (∀ t ∈ G.effectiveTriples,
    evalGroundTriple I.toSimpleInterpretation t ∧
      I.isConjForm (I.is E_conj.predicate) (I.is t.predicate)) ∧
    (∀ t ∈ G.collapseTriples,
      t.subject = E_collapse ∧
      t.predicate = collapsesIRI ∧
      I.is collapsesIRI ∈ I.ip ∧
      ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation t.object = some oVal ∧
        (I.is E_collapse, oVal) ∈ I.iext (I.is collapsesIRI))

/-- Unfolding characterization of `evalCollapseGraph`. -/
@[simp]
theorem evalCollapseGraph_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (collapsesIRI : IRI)
    (E_conj : GroundTriple IRI Literal)
    (E_collapse : IRI)
    (G : CollapseGraph IRI Literal) :
    evalCollapseGraph I collapsesIRI E_conj E_collapse G ↔
      (∀ t ∈ G.effectiveTriples,
        evalGroundTriple I.toSimpleInterpretation t ∧
          I.isConjForm (I.is E_conj.predicate) (I.is t.predicate)) ∧
      (∀ t ∈ G.collapseTriples,
        t.subject = E_collapse ∧
        t.predicate = collapsesIRI ∧
        I.is collapsesIRI ∈ I.ip ∧
        ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation t.object = some oVal ∧
          (I.is E_collapse, oVal) ∈ I.iext (I.is collapsesIRI)) :=
  Iff.rfl

/-- Merge the collapsing triple $E_{cot}$ and the collapse triple into a `CollapseGraph`
(Section 5, lines 389–403; Subsection 6.2). -/
@[expose] def CollapseTripleSet.toCollapseGraph {IRI : Type u} {Literal : Type v}
    (bundle : CollapseTripleSet IRI Literal) (collapsesIRI : IRI) :
    CollapseGraph IRI Literal where
  effectiveTriples := {bundle.collapsingTriple}
  collapseTriples := {bundle.collapseTriple collapsesIRI}

/-- Merging $E_{cot}$ and the collapse triple into a `CollapseGraph` preserves model satisfaction:
whenever `I` satisfies `[I + COLLAPSE]` on `bundle`, `I` satisfies `evalCollapseGraph` on
`bundle.toCollapseGraph collapsesIRI` (Section 5, lines 389–403; Subsection 6.2). -/
theorem collapseToReality_to_collapseGraph {IRI : Type u} {Literal : Type v}
    {I : ConjSimpleInterpretation.{u, v, w} IRI Literal}
    {collapsesIRI : IRI}
    {pconj : RDFTriple I.ir Empty Empty → Option (RDFTriple I.ir Empty Empty)}
    {bundle : CollapseTripleSet IRI Literal}
    (h : evalCollapseToReality I collapsesIRI pconj bundle) :
    evalCollapseGraph I collapsesIRI bundle.conjectureTriple
      bundle.collapsingTripleName (bundle.toCollapseGraph collapsesIRI) := by
  have heff : evalGroundTriple I.toSimpleInterpretation bundle.collapsingTriple :=
    (evalCollapseToReality_implies_conj_and_effective h).2
  obtain ⟨_, _, hform, _, hcl_ip, hcl_ext⟩ := h
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases ht with rfl
    exact ⟨heff, hform⟩
  · intro t ht
    rcases ht with rfl
    exact ⟨rfl, rfl, hcl_ip, I.is bundle.conjTripleName, rfl, hcl_ext⟩

/-- Conversely, if `I` satisfies `evalCollapseGraph` on `bundle.toCollapseGraph collapsesIRI`
together with `evalConjTriple` on `bundle.conjectureTriple` and the semantic collapsing relation
on `pconj`, then `I` satisfies `evalCollapseToReality` on `bundle` (Section 5, lines 389–403;
Subsection 6.2). -/
theorem collapseGraph_and_conj_to_collapseToReality {IRI : Type u} {Literal : Type v}
    {I : ConjSimpleInterpretation.{u, v, w} IRI Literal}
    {collapsesIRI : IRI}
    {pconj : RDFTriple I.ir Empty Empty → Option (RDFTriple I.ir Empty Empty)}
    {bundle : CollapseTripleSet IRI Literal}
    (hg : evalCollapseGraph I collapsesIRI bundle.conjectureTriple
      bundle.collapsingTripleName (bundle.toCollapseGraph collapsesIRI))
    (hc : evalConjTriple I bundle.conjectureTriple)
    (hpconj : ∀ oVal : I.ir,
      evalGroundTerm I.toSimpleInterpretation bundle.object = some oVal →
      collapses pconj ⟨Subject.ofIRI (I.is bundle.subject), I.is bundle.effectivePred,
        Object.ofIRI oVal⟩ =
        some ⟨Subject.ofIRI (I.is bundle.subject), I.is bundle.conjPred,
          Object.ofIRI oVal⟩) :
    evalCollapseToReality I collapsesIRI pconj bundle := by
  obtain ⟨heff_all, hcl_all⟩ := hg
  obtain ⟨heff, hform⟩ := heff_all bundle.collapsingTriple rfl
  obtain ⟨_, _, hcl_ip, oCl, hoCl, hcl_ext⟩ :=
    hcl_all (bundle.collapseTriple collapsesIRI) rfl
  rw [evalGroundTriple_iff] at heff
  rw [evalConjTriple_iff] at hc
  obtain ⟨hcp_ipc, oVal, ho, hextc, _⟩ := hc
  obtain ⟨hp_ip, oVal', ho', hext⟩ := heff
  have ho_eq : oVal' = oVal := Option.some.inj (ho'.symm.trans ho)
  subst oVal'
  have hoCl_eq : oCl = I.is bundle.conjTripleName := Option.some.inj hoCl.symm
  subst oCl
  exact ⟨hcp_ipc, hp_ip, hform, ⟨oVal, ho, hextc, hext, hpconj oVal ho⟩, hcl_ip, hcl_ext⟩

/-- Worked collapse graph verification for `:attr1` / `:attr1Cot` (corresponding to
`:collapseOfattr1` in Section 5, lines 389–403, and Subsection 6.2). -/
theorem shakespeareCollapseGraph_isModel :
    evalCollapseGraph shakespeareCollapseInterp ShakespeareIRI.collapses
      shakespeareCollapseBundle.conjectureTriple ShakespeareIRI.attr1Cot
      (shakespeareCollapseBundle.toCollapseGraph ShakespeareIRI.collapses) :=
  collapseToReality_to_collapseGraph shakespeareCollapseInterp_isModel

end Papers.arxiv_2110_08920
