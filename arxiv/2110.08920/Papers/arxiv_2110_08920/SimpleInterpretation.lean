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

public import Mathlib.Data.Set.Disjoint
public import Papers.arxiv_2110_08920.FormalModel
import Mathlib.Data.Set.Basic

/-!
# RDF Simple Interpretation with Conjectures and Model Verification

Formalizes Sections 3 ("RDF Simple interpretation and Conjectures") and 4 ("Conjectures",
including Subsection 4.1 "Model") of Alessio Rolfini, *Semantics of Conjectures*
(`arXiv:2110.08920v1`), as well as the schematic architecture in Figure 1
(`Interpretation1.png`).

## Main declarations

- `Papers.arxiv_2110_08920.SimpleInterpretation`: standard RDF 1.1 simple interpretation
  $I = (IR, IP, IEXT, IS, IL)$ (Section 3, items 1–5).
- `Papers.arxiv_2110_08920.ConjSimpleInterpretation`: extended simple interpretation with
  conjectures $I = (IR, IP, IPC, IEXT, IEXTC, CONJFORM, IS, IL)$ where $IPC \cap IP = \emptyset$,
  $IEXTC : IPC \to IR \times IR$ is injective, and $CONJFORM : IP \to IPC$ (Section 3).
- `Papers.arxiv_2110_08920.evalGroundTriple` and `Papers.arxiv_2110_08920.evalConjTriple`:
  truth conditions for ground RDF triples and conjecture triples (Section 4).
- `Papers.arxiv_2110_08920.SimpleEntails` and `Papers.arxiv_2110_08920.LogicallyEquivalent`:
  simple satisfaction, satisfiability, simple entailment, and logical equivalence (Subsection 4.1).
- `Papers.arxiv_2110_08920.deVereInterp` and `Papers.arxiv_2110_08920.deVereInterp_isModel`:
  worked model verification for `:deVereWroteHamlet` (Subsection 4.1).

## Source correspondence

- `conj-semantics.tex`, Section 3 (lines 146–192), Figure 1
  (`Interpretation1.png`), and Section 4 (lines 194–261).
-/

public section

namespace Papers.arxiv_2110_08920

universe u v w

/-- Standard RDF 1.1 simple interpretation $I = (IR, IP, IEXT, IS, IL)$ of a vocabulary
(Section 3, lines 148–156):
1. A non-empty set `ir` ($IR$) of resources.
2. A set `ip` ($IP \subseteq IR$) of properties.
3. A mapping `iext` ($IEXT : IR \to \mathcal{P}(IR \times IR)$) giving relational extensions.
4. A mapping `is` ($IS : \mathcal{I} \to IR$) interpreting IRIs.
5. A partial mapping `il` ($IL : \mathcal{L} \rightharpoonup IR$) interpreting literals. -/
structure SimpleInterpretation (IRI : Type u) (Literal : Type v) : Type (max u v (w + 1)) where
  /-- Universe $IR$ of resources. -/
  ir : Type w
  /-- Non-emptiness of $IR$. -/
  nonempty_ir : Nonempty ir
  /-- Set $IP \subseteq IR$ of properties. -/
  ip : Set ir
  /-- Extension mapping $IEXT$ assigning pairs $\langle x, y \rangle \in IR \times IR$. -/
  iext : ir → Set (ir × ir)
  /-- Denotation mapping $IS : \mathcal{I} \to IR$ for IRIs. -/
  is : IRI → ir
  /-- Partial denotation mapping $IL : \mathcal{L} \rightharpoonup IR$ for literals. -/
  il : Literal → Option ir

/-- Extended RDF simple interpretation with conjectures
$I = (IR, IP, IPC, IEXT, IEXTC, CONJFORM, IS, IL)$ (Section 3, lines 171–184, and Figure 1):
- `ipc` ($IPC \subseteq IR$) is the set of conjectural properties, disjoint from `ip`
  ($IPC \cap IP = \emptyset$).
- `iextc` ($IEXTC : IPC \to IR \times IR$) is an injective mapping assigning each conjectural
  property $cp \in IPC$ to the unique pair $\langle x, y \rangle \in IR \times IR$ for which $cp$
  is true.
- `conjForm` ($CONJFORM : IP \to IPC$) maps properties to their conjectural forms. -/
structure ConjSimpleInterpretation (IRI : Type u) (Literal : Type v) extends
    SimpleInterpretation.{u, v, w} IRI Literal where
  /-- Set $IPC \subseteq IR$ of conjectural properties. -/
  ipc : Set ir
  /-- Disjointness $IPC \cap IP = \emptyset$ (Section 3, item 3). -/
  disjoint_ip_ipc : Disjoint ip ipc
  /-- Injective extension mapping $IEXTC : IPC \to IR \times IR$ (Section 3, item 5). -/
  iextc : ipc → ir × ir
  /-- Injectivity of $IEXTC$: if $IEXTC(a) = IEXTC(b)$, then $a = b$. -/
  iextc_injective : Function.Injective iextc
  /-- Conjectural-form mapping $CONJFORM : IP \to IPC$ (Section 3, item 6). -/
  conjForm : ip → ipc

/-- Membership relation $\langle x, y \rangle \in IEXTC(r)$ for a resource $r \in IR$: holds iff
$r \in IPC$ and $IEXTC(r) = (x, y)$. -/
def ConjSimpleInterpretation.memIEXTC {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal) (r : I.ir) (pair : I.ir × I.ir) :
    Prop :=
  ∃ h : r ∈ I.ipc, I.iextc ⟨r, h⟩ = pair

@[simp]
theorem ConjSimpleInterpretation.memIEXTC_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal) (r : I.ir) (pair : I.ir × I.ir) :
    I.memIEXTC r pair ↔ ∃ h : r ∈ I.ipc, I.iextc ⟨r, h⟩ = pair :=
  Iff.rfl

/-- Uniqueness of the pair associated with a conjectural property under $IEXTC$. -/
theorem ConjSimpleInterpretation.memIEXTC_unique_pair {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal) {r : I.ir} {p₁ p₂ : I.ir × I.ir}
    (h₁ : I.memIEXTC r p₁) (h₂ : I.memIEXTC r p₂) :
    p₁ = p₂ := by
  obtain ⟨hr₁, heq₁⟩ := h₁
  obtain ⟨hr₂, heq₂⟩ := h₂
  exact heq₁.symm.trans heq₂

/-- Injectivity of $IEXTC$ expressed via `memIEXTC`: if $\langle x, y \rangle \in IEXTC(a)$ and
$\langle x, y \rangle \in IEXTC(b)$, then $a = b$ (Section 3, item 5). -/
theorem ConjSimpleInterpretation.memIEXTC_injective {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal) {a b : I.ir} {pair : I.ir × I.ir}
    (ha : I.memIEXTC a pair) (hb : I.memIEXTC b pair) :
    a = b := by
  obtain ⟨ha_ipc, heqa⟩ := ha
  obtain ⟨hb_ipc, heqb⟩ := hb
  have hinj := I.iextc_injective (heqa.trans heqb.symm)
  exact congrArg Subtype.val hinj

/-- Relation $I(cp) \in CONJFORM(I(p))$ / $CONJFORM(I(p)) = I(cp)$ between a property $p \in IP$
and its conjectural form $cp \in IPC$ (Section 3, item 6; Section 4, line 209). -/
def ConjSimpleInterpretation.isConjForm {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal) (cp p : I.ir) : Prop :=
  ∃ (hp : p ∈ I.ip) (hcp : cp ∈ I.ipc), I.conjForm ⟨p, hp⟩ = ⟨cp, hcp⟩

@[simp]
theorem ConjSimpleInterpretation.isConjForm_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal) (cp p : I.ir) :
    I.isConjForm cp p ↔ ∃ (hp : p ∈ I.ip) (hcp : cp ∈ I.ipc), I.conjForm ⟨p, hp⟩ = ⟨cp, hcp⟩ :=
  Iff.rfl

/-- A ground RDF term (an IRI or a literal, without blank nodes; Section 4). -/
abbrev GroundTerm (IRI : Type u) (Literal : Type v) : Type (max u v) :=
  IRI ⊕ Literal

/-- Ground RDF triple $(s, p, o)$ with no blank nodes (Section 4). -/
@[ext]
structure GroundTriple (IRI : Type u) (Literal : Type v) : Type (max u v) where
  /-- Subject IRI $s \in \mathcal{I}$. -/
  subject : IRI
  /-- Predicate IRI $p \in \mathcal{I}$. -/
  predicate : IRI
  /-- Object term $o \in \mathcal{I} \cup \mathcal{L}$. -/
  object : GroundTerm IRI Literal

/-- Evaluate a ground term $E$ under $I$:
- if $E$ is an IRI, $I(E) = IS(E)$;
- if $E$ is a literal, $I(E) = IL(E)$ (Section 4, lines 196–197). -/
@[expose] def evalGroundTerm {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal) :
    GroundTerm IRI Literal → Option I.ir
  | Sum.inl i => some (I.is i)
  | Sum.inr l => I.il l

@[simp]
theorem evalGroundTerm_iri {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal) (i : IRI) :
    evalGroundTerm I (Sum.inl i) = some (I.is i) := rfl

@[simp]
theorem evalGroundTerm_literal {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal) (l : Literal) :
    evalGroundTerm I (Sum.inr l) = I.il l := rfl

/-- Truth condition for a ground RDF triple $E = (s, p, o)$ (Section 4, lines 198–203):
$I(E) = \mathrm{true}$ iff $I(p) \in IP$ and $\langle I(s), I(o) \rangle \in IEXT(I(p))$. -/
def evalGroundTriple {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal)
    (t : GroundTriple IRI Literal) : Prop :=
  I.is t.predicate ∈ I.ip ∧
    ∃ oVal : I.ir, evalGroundTerm I t.object = some oVal ∧
      (I.is t.subject, oVal) ∈ I.iext (I.is t.predicate)

@[simp]
theorem evalGroundTriple_iff {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal)
    (t : GroundTriple IRI Literal) :
    evalGroundTriple I t ↔
      I.is t.predicate ∈ I.ip ∧
        ∃ oVal : I.ir, evalGroundTerm I t.object = some oVal ∧
          (I.is t.subject, oVal) ∈ I.iext (I.is t.predicate) :=
  Iff.rfl

/-- Truth condition for a ground conjecture triple $E = (s, cp, o)$ (Section 4, lines 204–211):
$I(E) = \mathrm{true}$ iff $I(cp) \in IPC$, $\langle I(s), I(o) \rangle \in IEXTC(I(cp))$, and
$I(cp) \in CONJFORM(I(p))$ for some $I(p) \in IP$. -/
def evalConjTriple {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (t : GroundTriple IRI Literal) : Prop :=
  I.is t.predicate ∈ I.ipc ∧
    ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation t.object = some oVal ∧
      I.memIEXTC (I.is t.predicate) (I.is t.subject, oVal) ∧
      ∃ pRes ∈ I.ip, I.isConjForm (I.is t.predicate) pRes

@[simp]
theorem evalConjTriple_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (t : GroundTriple IRI Literal) :
    evalConjTriple I t ↔
      I.is t.predicate ∈ I.ipc ∧
        ∃ oVal : I.ir, evalGroundTerm I.toSimpleInterpretation t.object = some oVal ∧
          I.memIEXTC (I.is t.predicate) (I.is t.subject, oVal) ∧
          ∃ pRes ∈ I.ip, I.isConjForm (I.is t.predicate) pRes :=
  Iff.rfl

/-- A ground RDF triple and a ground conjecture triple cannot simultaneously hold for the same
predicate under $I$, because $IP \cap IPC = \emptyset$. -/
theorem not_evalGroundTriple_and_evalConjTriple {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (t : GroundTriple IRI Literal) :
    ¬ (evalGroundTriple I.toSimpleInterpretation t ∧ evalConjTriple I t) := by
  rintro ⟨hg, hc⟩
  exact Set.disjoint_left.mp I.disjoint_ip_ipc hg.1 hc.1

/-- Truth condition for a ground RDF graph $G$: every triple $E' \in G$ evaluates to $\mathrm{true}$
(Section 4, line 212). -/
def evalGroundGraph {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) : Prop :=
  ∀ t ∈ G, evalGroundTriple I t

@[simp]
theorem evalGroundGraph_iff {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) :
    evalGroundGraph I G ↔ ∀ t ∈ G, evalGroundTriple I t :=
  Iff.rfl

/-- Truth condition for a ground conjectural graph $G$: every triple $E' \in G$ evaluates to
$\mathrm{true}$ (Section 4, line 213). -/
def evalGroundConjGraph {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) : Prop :=
  ∀ t ∈ G, evalConjTriple I t

@[simp]
theorem evalGroundConjGraph_iff {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) :
    evalGroundConjGraph I G ↔ ∀ t ∈ G, evalConjTriple I t :=
  Iff.rfl

/-- Simple satisfaction: interpretation $I$ is a model of (simply satisfies) graph $G$
(Subsection 4.1, lines 220–224). -/
def SimpleSatisfies {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) : Prop :=
  evalGroundGraph I G

@[simp]
theorem simpleSatisfies_iff {IRI : Type u} {Literal : Type v}
    (I : SimpleInterpretation.{u, v, w} IRI Literal)
    (G : Set (GroundTriple IRI Literal)) :
    SimpleSatisfies I G ↔ evalGroundGraph I G :=
  Iff.rfl

/-- Simple satisfiability: there exists a simple interpretation $I$ satisfying $G$
(Subsection 4.1, line 224). -/
def SimpleSatisfiable {IRI : Type u} {Literal : Type v}
    (G : Set (GroundTriple IRI Literal)) : Prop :=
  ∃ I : SimpleInterpretation.{u, v, w} IRI Literal, SimpleSatisfies I G

@[simp]
theorem simpleSatisfiable_iff {IRI : Type u} {Literal : Type v}
    (G : Set (GroundTriple IRI Literal)) :
    SimpleSatisfiable.{u, v, w} G ↔
      ∃ I : SimpleInterpretation.{u, v, w} IRI Literal, SimpleSatisfies I G :=
  Iff.rfl

/-- Simple entailment: graph $E$ simply entails graph $G$ when every simple interpretation
satisfying $E$ also satisfies $G$ (Subsection 4.1, line 224). -/
def SimpleEntails {IRI : Type u} {Literal : Type v}
    (E G : Set (GroundTriple IRI Literal)) : Prop :=
  ∀ I : SimpleInterpretation.{u, v, w} IRI Literal, SimpleSatisfies I E → SimpleSatisfies I G

@[simp]
theorem simpleEntails_iff {IRI : Type u} {Literal : Type v}
    (E G : Set (GroundTriple IRI Literal)) :
    SimpleEntails.{u, v, w} E G ↔
      ∀ I : SimpleInterpretation.{u, v, w} IRI Literal, SimpleSatisfies I E → SimpleSatisfies I G :=
  Iff.rfl

/-- Logical equivalence: graphs $G$ and $F$ each simply entail the other
(Subsection 4.1, line 224). -/
def LogicallyEquivalent {IRI : Type u} {Literal : Type v}
    (G F : Set (GroundTriple IRI Literal)) : Prop :=
  SimpleEntails.{u, v, w} G F ∧ SimpleEntails.{u, v, w} F G

@[simp]
theorem logicallyEquivalent_iff {IRI : Type u} {Literal : Type v}
    (G F : Set (GroundTriple IRI Literal)) :
    LogicallyEquivalent.{u, v, w} G F ↔
      SimpleEntails.{u, v, w} G F ∧ SimpleEntails.{u, v, w} F G :=
  Iff.rfl

theorem SimpleEntails.refl {IRI : Type u} {Literal : Type v}
    (G : Set (GroundTriple IRI Literal)) :
    SimpleEntails.{u, v, w} G G :=
  fun _ h ↦ h

theorem SimpleEntails.trans {IRI : Type u} {Literal : Type v}
    {E F G : Set (GroundTriple IRI Literal)}
    (h₁ : SimpleEntails.{u, v, w} E F) (h₂ : SimpleEntails.{u, v, w} F G) :
    SimpleEntails.{u, v, w} E G :=
  fun I hI ↦ h₂ I (h₁ I hI)

theorem SimpleEntails.of_subset {IRI : Type u} {Literal : Type v}
    {E G : Set (GroundTriple IRI Literal)} (hsub : G ⊆ E) :
    SimpleEntails.{u, v, w} E G :=
  fun _ hI t ht ↦ hI t (hsub ht)

/-! ### Subsection 4.1 Worked Model Verification (`:deVereWroteHamlet`) -/

/-- IRIs appearing in the worked example of Subsection 4.1 (lines 229–234). -/
inductive DeVereIRI : Type
  | deVereWroteHamlet
  | hamlet
  | conj001Creator
  | edwardDeVere
  | isAConjecturalFormOf
  | dcCreator
  deriving DecidableEq

/-- Domain of resources $IR = \{dVWH, h, c, cc1, e, iacf\}$ in Subsection 4.1 (line 238). -/
inductive DeVereRes : Type
  | dVWH
  | h
  | c
  | cc1
  | e
  | iacf
  deriving DecidableEq

/-- The interpretation $I$ constructed in Subsection 4.1 (lines 237–256) for the conjecture graph
`:deVereWroteHamlet`. -/
@[expose] def deVereInterp : ConjSimpleInterpretation DeVereIRI Empty where
  ir := DeVereRes
  nonempty_ir := ⟨DeVereRes.h⟩
  ip := {DeVereRes.c, DeVereRes.iacf}
  iext r := match r with
    | DeVereRes.c => ∅
    | DeVereRes.iacf => {(DeVereRes.cc1, DeVereRes.c)}
    | _ => ∅
  is i := match i with
    | DeVereIRI.deVereWroteHamlet => DeVereRes.dVWH
    | DeVereIRI.hamlet => DeVereRes.h
    | DeVereIRI.conj001Creator => DeVereRes.cc1
    | DeVereIRI.edwardDeVere => DeVereRes.e
    | DeVereIRI.isAConjecturalFormOf => DeVereRes.iacf
    | DeVereIRI.dcCreator => DeVereRes.c
  il l := nomatch l
  ipc := {DeVereRes.cc1}
  disjoint_ip_ipc := by
    rw [Set.disjoint_left]
    intro x hx hxc
    rcases hxc with rfl
    rcases hx with h | h
    · cases h
    · cases h
  iextc _ := (DeVereRes.h, DeVereRes.e)
  iextc_injective := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ _
    rcases ha with rfl
    rcases hb with rfl
    rfl
  conjForm _ := ⟨DeVereRes.cc1, rfl⟩

/-- The conjecture triple `:Hamlet conj001:creator :EdwardDeVere`. -/
@[expose] def deVereConjTriple : GroundTriple DeVereIRI Empty :=
  ⟨DeVereIRI.hamlet, DeVereIRI.conj001Creator, Sum.inl DeVereIRI.edwardDeVere⟩

/-- The conjectural-form declaration triple
`conj001:creator conj:isAConjecturalFormOf dc:creator`. -/
@[expose] def deVereFormTriple : GroundTriple DeVereIRI Empty :=
  ⟨DeVereIRI.conj001Creator, DeVereIRI.isAConjecturalFormOf, Sum.inl DeVereIRI.dcCreator⟩

/-- The unasserted ground triple `:Hamlet dc:creator :EdwardDeVere`. -/
@[expose] def deVereEffectiveTriple : GroundTriple DeVereIRI Empty :=
  ⟨DeVereIRI.hamlet, DeVereIRI.dcCreator, Sum.inl DeVereIRI.edwardDeVere⟩

/-- Verification of Subsection 4.1 (lines 258–260): `deVereInterp` satisfies both the
conjecture triple and the `conj:isAConjecturalFormOf` triple of `:deVereWroteHamlet`, while the
uncollapsed ground triple `:Hamlet dc:creator :EdwardDeVere` evaluates to `false` since
$IEXT(c) = \emptyset$. -/
theorem deVereInterp_isModel :
    evalConjTriple deVereInterp deVereConjTriple ∧
    evalGroundTriple deVereInterp.toSimpleInterpretation deVereFormTriple ∧
    ¬ evalGroundTriple deVereInterp.toSimpleInterpretation deVereEffectiveTriple := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, DeVereRes.e, rfl, ⟨rfl, rfl⟩,
      DeVereRes.c, Or.inl rfl, ⟨Or.inl rfl, rfl, rfl⟩⟩
  · refine ⟨Or.inr rfl, DeVereRes.c, rfl, rfl⟩
  · intro h
    obtain ⟨_, oVal, ho, hext⟩ := h
    cases ho
    exact hext

end Papers.arxiv_2110_08920
