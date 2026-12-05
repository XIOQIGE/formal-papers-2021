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

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Set-Theoretical Formal Model of Conjectures

Formalizes Section 2 ("Set-theoretical formal model") of Alessio Rolfini,
*Semantics of Conjectures* (`arXiv:2110.08920v1`), including RDF vocabularies and triples,
conjecturing functions, conjectural predicates and conjectural forms, uniqueness of triple
usage (Theorem 1), uniqueness of `conj` up to predicate renaming (Corollary 1), collapsing,
collapsed predicates, and collapse triples.

## Main declarations

- `Papers.arxiv_2110_08920.Subject` and `Papers.arxiv_2110_08920.Object`: disjoint unions
  modeling $\mathcal{I} \cup \mathcal{B}$ and $\mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$.
- `Papers.arxiv_2110_08920.RDFTriple`: elements of
  $\mathcal{T} = (\mathcal{I} \cup \mathcal{B}) \times \mathcal{I} \times
  (\mathcal{I} \cup \mathcal{B} \cup \mathcal{L})$.
- `Papers.arxiv_2110_08920.IsConjecturing`: conjecturing functions $conj : \mathcal{T} \to
  \mathcal{T}$ preserving subjects and objects with disjoint conjectural predicate usage.
- `Papers.arxiv_2110_08920.conjectural_predicate_unique_triple`: Theorem 1 (every conjectural
  predicate in the image of `conj` is used in a unique triple).
- `Papers.arxiv_2110_08920.conjecturing_unique_up_to_pred_renaming`: Corollary 1 (`conj` is
  unique up to renaming of conjectural predicates).
- `Papers.arxiv_2110_08920.collapses` and `Papers.arxiv_2110_08920.CollapseMetaTriple`:
  collapsing partial function and collapse triple $((s, p, o), \mathrm{collapse}, (s, p_{s,o}, o))$.

## Source correspondence

- `conj-semantics.tex`, Section 2 ("Set-theoretical formal model",
  lines 90–145), including Theorem 1 (lines 123–129) and Corollary 1 (lines 130–133).

## Formalization Notes

- Section 2, item 3 (line 110) states Disjointness as
  $\forall s_j, o_k,\ (s_j, p_{s,o}, o_k) \in \mathcal{T} \implies s = s_j \wedge o = o_k$.
  Because $\mathcal{T}$ is the full Cartesian product, this universal quantification over all of
  $\mathcal{T}$ is unsatisfiable whenever $|\mathcal{I} \cup \mathcal{B}| \ge 2$ or
  $|\mathcal{I} \cup \mathcal{B} \cup \mathcal{L}| \ge 2$ (proved in
  `not_exists_literal_conjecturing`). Restricting the quantification to triples in
  $\mathrm{range}(conj)$ (`IsConjecturing`) yields Theorem 1 and Corollary 1.
-/

public section

namespace Papers.arxiv_2110_08920

universe u v w

/-- An RDF subject in $\mathcal{I} \cup \mathcal{B}$, formed from disjoint sets of IRIs and
blank nodes. -/
abbrev Subject (IRI : Type u) (Blank : Type v) : Type (max u v) :=
  IRI ⊕ Blank

/-- An RDF object in $\mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$, formed from disjoint sets
of IRIs, blank nodes, and literals. -/
abbrev Object (IRI : Type u) (Blank : Type v) (Literal : Type w) : Type (max u v w) :=
  IRI ⊕ Blank ⊕ Literal

/-- Inject an IRI into the subject space $\mathcal{I} \cup \mathcal{B}$. -/
@[expose] def Subject.ofIRI {IRI : Type u} {Blank : Type v} (i : IRI) : Subject IRI Blank :=
  Sum.inl i

/-- Inject a blank node into the subject space $\mathcal{I} \cup \mathcal{B}$. -/
@[expose] def Subject.ofBlank {IRI : Type u} {Blank : Type v} (b : Blank) : Subject IRI Blank :=
  Sum.inr b

/-- Inject an IRI into the object space $\mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$. -/
@[expose] def Object.ofIRI {IRI : Type u} {Blank : Type v} {Literal : Type w} (i : IRI) :
    Object IRI Blank Literal :=
  Sum.inl i

/-- Inject a blank node into the object space $\mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$. -/
@[expose] def Object.ofBlank {IRI : Type u} {Blank : Type v} {Literal : Type w} (b : Blank) :
    Object IRI Blank Literal :=
  Sum.inr (Sum.inl b)

/-- Inject a literal into the object space $\mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$. -/
@[expose] def Object.ofLiteral {IRI : Type u} {Blank : Type v} {Literal : Type w} (l : Literal) :
    Object IRI Blank Literal :=
  Sum.inr (Sum.inr l)

@[simp]
theorem Subject.ofIRI_def {IRI : Type u} {Blank : Type v} (i : IRI) :
    (Subject.ofIRI i : Subject IRI Blank) = Sum.inl i := rfl

@[simp]
theorem Subject.ofBlank_def {IRI : Type u} {Blank : Type v} (b : Blank) :
    (Subject.ofBlank b : Subject IRI Blank) = Sum.inr b := rfl

@[simp]
theorem Object.ofIRI_def {IRI : Type u} {Blank : Type v} {Literal : Type w} (i : IRI) :
    (Object.ofIRI i : Object IRI Blank Literal) = Sum.inl i := rfl

@[simp]
theorem Object.ofBlank_def {IRI : Type u} {Blank : Type v} {Literal : Type w} (b : Blank) :
    (Object.ofBlank b : Object IRI Blank Literal) = Sum.inr (Sum.inl b) := rfl

@[simp]
theorem Object.ofLiteral_def {IRI : Type u} {Blank : Type v} {Literal : Type w} (l : Literal) :
    (Object.ofLiteral l : Object IRI Blank Literal) = Sum.inr (Sum.inr l) := rfl

/-- An RDF triple $(s, p, o) \in \mathcal{T} = (\mathcal{I} \cup \mathcal{B}) \times
\mathcal{I} \times (\mathcal{I} \cup \mathcal{B} \cup \mathcal{L})$ (Section 2). -/
@[ext]
structure RDFTriple (IRI : Type u) (Blank : Type v) (Literal : Type w) :
    Type (max u v w) where
  /-- The subject $s \in \mathcal{I} \cup \mathcal{B}$. -/
  subject : Subject IRI Blank
  /-- The predicate $p \in \mathcal{I}$. -/
  predicate : IRI
  /-- The object $o \in \mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$. -/
  object : Object IRI Blank Literal

/-- Domain and range sets $\mathcal{S}_p \subseteq \mathcal{I} \cup \mathcal{B}$ and
$\mathcal{O}_p \subseteq \mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$ for each predicate
$p \in \mathcal{I}$ (Section 2). -/
@[ext]
structure PredicateSignature (IRI : Type u) (Blank : Type v) (Literal : Type w) :
    Type (max u v w) where
  /-- Domain $\mathcal{S}_p \subseteq \mathcal{I} \cup \mathcal{B}$ of predicate $p$. -/
  domain : IRI → Set (Subject IRI Blank)
  /-- Range $\mathcal{O}_p \subseteq \mathcal{I} \cup \mathcal{B} \cup \mathcal{L}$ of $p$. -/
  range : IRI → Set (Object IRI Blank Literal)

/-- A triple $(s, p, o)$ respects a predicate signature when $s \in \mathcal{S}_p$ and
$o \in \mathcal{O}_p$. -/
def WellTypedTriple {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (sig : PredicateSignature IRI Blank Literal)
    (t : RDFTriple IRI Blank Literal) : Prop :=
  t.subject ∈ sig.domain t.predicate ∧ t.object ∈ sig.range t.predicate

@[simp]
theorem wellTypedTriple_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (sig : PredicateSignature IRI Blank Literal) (t : RDFTriple IRI Blank Literal) :
    WellTypedTriple sig t ↔
      t.subject ∈ sig.domain t.predicate ∧ t.object ∈ sig.range t.predicate :=
  Iff.rfl

/-- The literal universal disjointness condition of Section 2, item 3, quantifying over all
triples $(s_j, p_{s,o}, o_k) \in \mathcal{T}$ rather than over triples in $\mathrm{range}(conj)$.
-/
def HasLiteralUniversalDisjointness {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal) : Prop :=
  ∀ (t : RDFTriple IRI Blank Literal) (sⱼ : Subject IRI Blank)
    (oₖ : Object IRI Blank Literal),
    (RDFTriple.mk sⱼ (conj t).predicate oₖ) ∈ Set.univ →
      (conj t).subject = sⱼ ∧ (conj t).object = oₖ

/-- When $|\mathcal{I} \cup \mathcal{B}| \ge 2$ and $\mathcal{I}, \mathcal{L}$ are nonempty, no
conjecturing function can satisfy the literal $\mathcal{T}$-wide disjointness condition of
Section 2, item 3. -/
theorem not_exists_literal_conjecturing (IRI : Type u) (Blank : Type v) (Literal : Type w)
    [Nontrivial (Subject IRI Blank)] [Nonempty IRI] [Nonempty Literal] :
    ¬ ∃ conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal,
      HasLiteralUniversalDisjointness conj := by
  rintro ⟨conj, hconj⟩
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne (Subject IRI Blank)
  obtain ⟨p₀⟩ := ‹Nonempty IRI›
  obtain ⟨l₀⟩ := ‹Nonempty Literal›
  let t : RDFTriple IRI Blank Literal := ⟨s₁, p₀, Object.ofLiteral l₀⟩
  have h1 := (hconj t s₁ (Object.ofLiteral l₀) trivial).1
  have h2 := (hconj t s₂ (Object.ofLiteral l₀) trivial).1
  exact hne (h1.symm.trans h2)

/-- A conjecturing function $conj : \mathcal{T} \to \mathcal{T}$ (Section 2, repaired so that
disjointness applies to triples in $\mathrm{range}(conj)$):
1. Identity of subject: $(conj(s, p, o)).subject = s$.
2. Identity of object: $(conj(s, p, o)).object = o$.
3. Disjointness: any two triples in $\mathrm{range}(conj)$ with the same conjectural predicate
   have the same subject and object. -/
structure IsConjecturing {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal) : Prop where
  /-- Identity of subject: $s_1 = s$. -/
  subject_eq : ∀ t : RDFTriple IRI Blank Literal, (conj t).subject = t.subject
  /-- Identity of object: $o_1 = o$. -/
  object_eq : ∀ t : RDFTriple IRI Blank Literal, (conj t).object = t.object
  /-- Disjointness of conjectural predicates across triples produced by `conj`. -/
  disjoint_pred : ∀ t₁ t₂ : RDFTriple IRI Blank Literal,
    (conj t₁).predicate = (conj t₂).predicate →
      (conj t₁).subject = (conj t₂).subject ∧ (conj t₁).object = (conj t₂).object

/-- Every conjecturing function maps $(s, p, o)$ to $(s, (conj(s, p, o)).predicate, o)$. -/
theorem IsConjecturing.conj_eq_mk {IRI : Type u} {Blank : Type v} {Literal : Type w}
    {conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal}
    (hconj : IsConjecturing conj) (t : RDFTriple IRI Blank Literal) :
    conj t = ⟨t.subject, (conj t).predicate, t.object⟩ := by
  ext
  · exact hconj.subject_eq t
  · rfl
  · exact hconj.object_eq t

/-- The set $\mathcal{C}onj_p$ of conjectural predicates (weak predicates) of $p \in \mathcal{I}$
(Section 2, Eq. 2):
$\mathcal{C}onj_p = \{cp \in \mathcal{I} \mid \exists s \in \mathcal{S}_p, o \in \mathcal{O}_p,\
conj((s, p, o)) = (s, cp, o)\}$. -/
def conjecturalPredicates {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (sig : PredicateSignature IRI Blank Literal)
    (conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal)
    (p : IRI) : Set IRI :=
  {cp : IRI | ∃ (s : Subject IRI Blank) (o : Object IRI Blank Literal),
    s ∈ sig.domain p ∧ o ∈ sig.range p ∧ conj ⟨s, p, o⟩ = ⟨s, cp, o⟩}

@[simp]
theorem mem_conjecturalPredicates_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (sig : PredicateSignature IRI Blank Literal)
    (conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal)
    (p cp : IRI) :
    cp ∈ conjecturalPredicates sig conj p ↔
      ∃ (s : Subject IRI Blank) (o : Object IRI Blank Literal),
        s ∈ sig.domain p ∧ o ∈ sig.range p ∧ conj ⟨s, p, o⟩ = ⟨s, cp, o⟩ :=
  Iff.rfl

/-- Predicate $q$ is a conjectural form of $p$ (`IsConjecturalFormOf conj q p`) when there exist
$s, o$ with $conj((s, p, o)) = (s, q, o)$ (Section 2, "Conjectural Form"). -/
def IsConjecturalFormOf {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal)
    (q p : IRI) : Prop :=
  ∃ (s : Subject IRI Blank) (o : Object IRI Blank Literal), conj ⟨s, p, o⟩ = ⟨s, q, o⟩

@[simp]
theorem isConjecturalFormOf_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal) (q p : IRI) :
    IsConjecturalFormOf conj q p ↔
      ∃ (s : Subject IRI Blank) (o : Object IRI Blank Literal), conj ⟨s, p, o⟩ = ⟨s, q, o⟩ :=
  Iff.rfl

/-- Every predicate in $\mathcal{C}onj_p$ is a conjectural form of $p$. -/
theorem IsConjecturalFormOf.of_mem_conjecturalPredicates
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    {sig : PredicateSignature IRI Blank Literal}
    {conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal}
    {p q : IRI} (hq : q ∈ conjecturalPredicates sig conj p) :
    IsConjecturalFormOf conj q p := by
  obtain ⟨s, o, _, _, h⟩ := hq
  exact ⟨s, o, h⟩

/-- **Theorem 1** (Section 2): Every conjectural predicate produced by `conj` is used in one
triple only, and for every triple $(s, p, o) \in \mathcal{T}$, there exists a unique conjectural
predicate $p_{s,o}$ such that $conj((s, p, o)) = (s, p_{s,o}, o)$. -/
theorem conjectural_predicate_unique_triple
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    {conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal}
    (hconj : IsConjecturing conj) :
    (∀ cp : IRI, ∀ t₁ t₂ : RDFTriple IRI Blank Literal,
      (conj t₁).predicate = cp → (conj t₂).predicate = cp → conj t₁ = conj t₂) ∧
    (∀ t : RDFTriple IRI Blank Literal,
      ∃! cp : IRI, conj t = ⟨t.subject, cp, t.object⟩) := by
  refine ⟨?_, ?_⟩
  · intro cp t₁ t₂ h₁ h₂
    have hp : (conj t₁).predicate = (conj t₂).predicate := h₁.trans h₂.symm
    obtain ⟨hs, ho⟩ := hconj.disjoint_pred t₁ t₂ hp
    exact RDFTriple.ext hs hp ho
  · intro t
    refine ⟨(conj t).predicate, hconj.conj_eq_mk t, ?_⟩
    intro cp hcp
    exact (congrArg RDFTriple.predicate hcp).symm

/-- The set of all conjectural predicates occurring in the range of `conj`. -/
abbrev conjecturalPredRange {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (conj : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal) : Set IRI :=
  Set.range (fun t ↦ (conj t).predicate)

/-- Any two conjecturing functions agree on the subject and object of every conjectured triple,
and share the same predicate-coincidence partition on subjects and objects. -/
theorem conjecturing_unique_subject_object
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    {conj₁ conj₂ : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal}
    (h₁ : IsConjecturing conj₁) (h₂ : IsConjecturing conj₂) :
    (∀ t : RDFTriple IRI Blank Literal,
      (conj₁ t).subject = (conj₂ t).subject ∧ (conj₁ t).object = (conj₂ t).object) ∧
    (∀ t₁ t₂ : RDFTriple IRI Blank Literal,
      (conj₁ t₁).predicate = (conj₁ t₂).predicate →
        (conj₂ t₁).subject = (conj₂ t₂).subject ∧ (conj₂ t₁).object = (conj₂ t₂).object) := by
  refine ⟨fun t ↦ ⟨(h₁.subject_eq t).trans (h₂.subject_eq t).symm,
    (h₁.object_eq t).trans (h₂.object_eq t).symm⟩, ?_⟩
  intro t₁ t₂ hp
  obtain ⟨hs, ho⟩ := h₁.disjoint_pred t₁ t₂ hp
  refine ⟨?_, ?_⟩
  · rw [h₂.subject_eq, ← h₁.subject_eq t₁, hs, h₁.subject_eq, ← h₂.subject_eq]
  · rw [h₂.object_eq, ← h₁.object_eq t₁, ho, h₁.object_eq, ← h₂.object_eq]

/-- **Corollary 1** (Section 2): When two conjecturing functions `conj₁` and `conj₂` each
assign distinct conjectural predicates to distinct triples, `conj` is unique up to a bijection
renaming the conjectural predicates. -/
theorem conjecturing_unique_up_to_pred_renaming
    {IRI : Type u} {Blank : Type v} {Literal : Type w}
    {conj₁ conj₂ : RDFTriple IRI Blank Literal → RDFTriple IRI Blank Literal}
    (h₁ : IsConjecturing conj₁) (h₂ : IsConjecturing conj₂)
    (hinj₁ : Function.Injective (fun t ↦ (conj₁ t).predicate))
    (hinj₂ : Function.Injective (fun t ↦ (conj₂ t).predicate)) :
    ∃ σ : conjecturalPredRange conj₁ ≃ conjecturalPredRange conj₂,
      ∀ t : RDFTriple IRI Blank Literal,
        conj₂ t = ⟨(conj₁ t).subject,
          (σ ⟨(conj₁ t).predicate, (⟨t, rfl⟩ : (conj₁ t).predicate ∈ conjecturalPredRange conj₁)⟩ :
            IRI),
          (conj₁ t).object⟩ := by
  classical
  let toFun : conjecturalPredRange conj₁ → conjecturalPredRange conj₂ :=
    fun x ↦ ⟨(conj₂ (Classical.choose x.2)).predicate,
      (⟨Classical.choose x.2, rfl⟩ :
        (conj₂ (Classical.choose x.2)).predicate ∈ conjecturalPredRange conj₂)⟩
  let invFun : conjecturalPredRange conj₂ → conjecturalPredRange conj₁ :=
    fun y ↦ ⟨(conj₁ (Classical.choose y.2)).predicate,
      (⟨Classical.choose y.2, rfl⟩ :
        (conj₁ (Classical.choose y.2)).predicate ∈ conjecturalPredRange conj₁)⟩
  have hσ : ∀ t : RDFTriple IRI Blank Literal,
      (toFun ⟨(conj₁ t).predicate,
        (⟨t, rfl⟩ : (conj₁ t).predicate ∈ conjecturalPredRange conj₁)⟩ : IRI) =
        (conj₂ t).predicate := by
    intro t
    have ht : Classical.choose
        (⟨t, rfl⟩ : (conj₁ t).predicate ∈ conjecturalPredRange conj₁) = t :=
      hinj₁ (Classical.choose_spec
        (⟨t, rfl⟩ : (conj₁ t).predicate ∈ conjecturalPredRange conj₁))
    simp only [toFun, ht]
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · rintro ⟨cp₁, t, rfl⟩
    ext
    have h1 : (toFun ⟨(conj₁ t).predicate,
        (⟨t, rfl⟩ : (conj₁ t).predicate ∈ conjecturalPredRange conj₁)⟩ : IRI) =
        (conj₂ t).predicate :=
      hσ t
    have h2 : Classical.choose (toFun ⟨(conj₁ t).predicate,
        (⟨t, rfl⟩ : (conj₁ t).predicate ∈ conjecturalPredRange conj₁)⟩).2 = t := by
      apply hinj₂
      exact (Classical.choose_spec (toFun ⟨(conj₁ t).predicate,
        (⟨t, rfl⟩ : (conj₁ t).predicate ∈ conjecturalPredRange conj₁)⟩).2).trans h1
    simp only [invFun, h2]
  · rintro ⟨cp₂, t, rfl⟩
    ext
    have h1 : Classical.choose
        (⟨t, rfl⟩ : (conj₂ t).predicate ∈ conjecturalPredRange conj₂) = t :=
      hinj₂ (Classical.choose_spec
        (⟨t, rfl⟩ : (conj₂ t).predicate ∈ conjecturalPredRange conj₂))
    have h2 : (invFun ⟨(conj₂ t).predicate,
        (⟨t, rfl⟩ : (conj₂ t).predicate ∈ conjecturalPredRange conj₂)⟩ : IRI) =
        (conj₁ t).predicate := by
      simp only [invFun, h1]
    have h3 : Classical.choose (invFun ⟨(conj₂ t).predicate,
        (⟨t, rfl⟩ : (conj₂ t).predicate ∈ conjecturalPredRange conj₂)⟩).2 = t := by
      apply hinj₁
      exact (Classical.choose_spec (invFun ⟨(conj₂ t).predicate,
        (⟨t, rfl⟩ : (conj₂ t).predicate ∈ conjecturalPredRange conj₂)⟩).2).trans h2
    simp only [toFun, h3]
  · intro t
    ext
    · exact (h₂.subject_eq t).trans (h₁.subject_eq t).symm
    · exact (hσ t).symm
    · exact (h₂.object_eq t).trans (h₁.object_eq t).symm

/-- Collapsing partial function $collapses : \mathcal{T} \rightharpoonup \mathcal{T}$
(Section 2, "Collapsing"): `collapses pconj t = some t'` iff `pconj t = some t'`, and `none`
("undefined") otherwise. -/
def collapses {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (pconj : RDFTriple IRI Blank Literal → Option (RDFTriple IRI Blank Literal))
    (t : RDFTriple IRI Blank Literal) : Option (RDFTriple IRI Blank Literal) :=
  pconj t

@[simp]
theorem collapses_eq_some_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (pconj : RDFTriple IRI Blank Literal → Option (RDFTriple IRI Blank Literal))
    (t t' : RDFTriple IRI Blank Literal) :
    collapses pconj t = some t' ↔ pconj t = some t' :=
  Iff.rfl

@[simp]
theorem collapses_eq_none_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (pconj : RDFTriple IRI Blank Literal → Option (RDFTriple IRI Blank Literal))
    (t : RDFTriple IRI Blank Literal) :
    collapses pconj t = none ↔ pconj t = none :=
  Iff.rfl

/-- Predicate $p$ is the collapsed predicate of a conjectural predicate $cp$ on $(s, o)$ when
$collapses(s, p, o) = (s, cp, o)$ (Section 2, "Collapsed predicate"). -/
def IsCollapsedPredicateOf {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (pconj : RDFTriple IRI Blank Literal → Option (RDFTriple IRI Blank Literal))
    (s : Subject IRI Blank) (o : Object IRI Blank Literal) (p cp : IRI) : Prop :=
  collapses pconj ⟨s, p, o⟩ = some ⟨s, cp, o⟩

@[simp]
theorem isCollapsedPredicateOf_iff {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (pconj : RDFTriple IRI Blank Literal → Option (RDFTriple IRI Blank Literal))
    (s : Subject IRI Blank) (o : Object IRI Blank Literal) (p cp : IRI) :
    IsCollapsedPredicateOf pconj s o p cp ↔ pconj ⟨s, p, o⟩ = some ⟨s, cp, o⟩ :=
  Iff.rfl

/-- A collapse meta-triple $((s, p, o), \mathrm{collapse}, (s, p_{s,o}, o))$ recording the
collapse of a conjecture triple $(s, p_{s,o}, o)$ to its effective triple $(s, p, o)$
(Section 2, Eq. 3). -/
@[ext]
structure CollapseMetaTriple (IRI : Type u) (Blank : Type v) (Literal : Type w) :
    Type (max u v w) where
  /-- The effective triple $(s, p, o)$. -/
  effective : RDFTriple IRI Blank Literal
  /-- The collapse relation identifier. -/
  collapseRel : IRI
  /-- The conjecture triple $(s, p_{s,o}, o)$. -/
  conjecture : RDFTriple IRI Blank Literal

/-- Construct the canonical collapse meta-triple $((s, p, o), \mathrm{collapse}, (s, cp, o))$
from $(s, p, o)$ and its conjectural form $(s, cp, o)$. -/
def mkCollapseMetaTriple {IRI : Type u} {Blank : Type v} {Literal : Type w}
    (s : Subject IRI Blank) (p cp : IRI) (o : Object IRI Blank Literal) (collapseRel : IRI) :
    CollapseMetaTriple IRI Blank Literal :=
  ⟨⟨s, p, o⟩, collapseRel, ⟨s, cp, o⟩⟩

/-- Free IRI algebra generated from `BaseIRI` by minting fresh conjectural predicate IRIs
$p_{s,o}$ for triples $(s, p, o)$, closed under arbitrary nested conjecturing. -/
inductive MintedIRI (BaseIRI : Type u) (Blank : Type v) (Literal : Type w) :
    Type (max u v w) where
  /-- An original base IRI. -/
  | base : BaseIRI → MintedIRI BaseIRI Blank Literal
  /-- Minted conjectural predicate for `(IRI, p, IRI)`. -/
  | conjII : MintedIRI BaseIRI Blank Literal → MintedIRI BaseIRI Blank Literal →
      MintedIRI BaseIRI Blank Literal → MintedIRI BaseIRI Blank Literal
  /-- Minted conjectural predicate for `(IRI, p, Blank)`. -/
  | conjIB : MintedIRI BaseIRI Blank Literal → MintedIRI BaseIRI Blank Literal →
      Blank → MintedIRI BaseIRI Blank Literal
  /-- Minted conjectural predicate for `(IRI, p, Literal)`. -/
  | conjIL : MintedIRI BaseIRI Blank Literal → MintedIRI BaseIRI Blank Literal →
      Literal → MintedIRI BaseIRI Blank Literal
  /-- Minted conjectural predicate for `(Blank, p, IRI)`. -/
  | conjBI : Blank → MintedIRI BaseIRI Blank Literal →
      MintedIRI BaseIRI Blank Literal → MintedIRI BaseIRI Blank Literal
  /-- Minted conjectural predicate for `(Blank, p, Blank)`. -/
  | conjBB : Blank → MintedIRI BaseIRI Blank Literal →
      Blank → MintedIRI BaseIRI Blank Literal
  /-- Minted conjectural predicate for `(Blank, p, Literal)`. -/
  | conjBL : Blank → MintedIRI BaseIRI Blank Literal →
      Literal → MintedIRI BaseIRI Blank Literal

/-- Encode the `(subject, predicate, object)` of a triple over `MintedIRI` into a fresh
`MintedIRI` predicate. -/
def mintConjecturalPred {BaseIRI : Type u} {Blank : Type v} {Literal : Type w}
    (t : RDFTriple (MintedIRI BaseIRI Blank Literal) Blank Literal) :
    MintedIRI BaseIRI Blank Literal :=
  match t.subject, t.object with
  | Sum.inl s, Sum.inl o => MintedIRI.conjII s t.predicate o
  | Sum.inl s, Sum.inr (Sum.inl o) => MintedIRI.conjIB s t.predicate o
  | Sum.inl s, Sum.inr (Sum.inr o) => MintedIRI.conjIL s t.predicate o
  | Sum.inr s, Sum.inl o => MintedIRI.conjBI s t.predicate o
  | Sum.inr s, Sum.inr (Sum.inl o) => MintedIRI.conjBB s t.predicate o
  | Sum.inr s, Sum.inr (Sum.inr o) => MintedIRI.conjBL s t.predicate o

/-- Canonical IRI-minting conjecturing function on `MintedIRI BaseIRI Blank Literal`,
demonstrating that `IsConjecturing` is inhabited on infinite non-trivial vocabularies. -/
def canonicalConjecturing {BaseIRI : Type u} {Blank : Type v} {Literal : Type w}
    (t : RDFTriple (MintedIRI BaseIRI Blank Literal) Blank Literal) :
    RDFTriple (MintedIRI BaseIRI Blank Literal) Blank Literal :=
  ⟨t.subject, mintConjecturalPred t, t.object⟩

/-- The canonical IRI-minting function `canonicalConjecturing` satisfies `IsConjecturing`. -/
theorem isConjecturing_canonicalConjecturing {BaseIRI : Type u} {Blank : Type v}
    {Literal : Type w} :
    IsConjecturing (@canonicalConjecturing BaseIRI Blank Literal) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro t₁ t₂ hp
  rcases t₁ with ⟨s₁ | s₁, p₁, o₁ | o₁ | o₁⟩ <;>
    rcases t₂ with ⟨s₂ | s₂, p₂, o₂ | o₂ | o₂⟩ <;>
    simp [canonicalConjecturing, mintConjecturalPred] at hp
  all_goals simp [hp.1, hp.2]

end Papers.arxiv_2110_08920
