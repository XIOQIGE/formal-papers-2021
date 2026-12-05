module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12774.Defs

/-!
# Provenance-Preserving Normalization for $\mathcal{ELH}^r$

This module formalizes the polynomial-size provenance-preserving reduction from arbitrary
annotated $\mathcal{ELH}^r$ TBoxes (`AnnotatedTBox`, Section 2 of `arXiv:2108.12774`) to
annotated TBoxes in restricted normal form (`NormTBox`, Section 4 of `arXiv:2108.12774`).

## Main definitions

* `ConceptExpr.concepts`, `Axiom.concepts`, `AnnotatedTBox.concepts`: concept names occurring in
  expressions and TBoxes.
* `normalizeConcept`, `normalizeAxiom`, `normalizeTBoxFrom`, `normalizeTBox`: structural
  normalization introducing fresh concept names with neutral provenance annotation `1` (`none`).

## Main results

* `normEntails_normalizeTBox_iff`: normalization preserves commutative Trio provenance entailment
  for all atomic subsumption queries `(A₀ ⊑ B₀, m)`.
* `normEntailsLA_normalizeTBox_iff`: normalization preserves non-commutative left-absorbing
  provenance entailment for all atomic subsumption queries `(A₀ ⊑ B₀, m)`.
-/

public section

namespace Papers.arxiv_2108_12774

/-- Concept names occurring in a `ConceptExpr`. -/
@[expose] def ConceptExpr.concepts : ConceptExpr → List ℕ
  | .top => []
  | .name A => [A]
  | .and C₁ C₂ => C₁.concepts ++ C₂.concepts
  | .existsRole _ C => C.concepts

@[simp] theorem ConceptExpr.concepts_top : ConceptExpr.top.concepts = [] := rfl
@[simp] theorem ConceptExpr.concepts_name (A : ℕ) : (ConceptExpr.name A).concepts = [A] := rfl
@[simp] theorem ConceptExpr.concepts_and (C₁ C₂ : ConceptExpr) :
    (ConceptExpr.and C₁ C₂).concepts = C₁.concepts ++ C₂.concepts := rfl
@[simp] theorem ConceptExpr.concepts_existsRole (R : ℕ) (C : ConceptExpr) :
    (ConceptExpr.existsRole R C).concepts = C.concepts := rfl

/-- Concept names occurring in an `RhsExpr`. -/
@[expose] def RhsExpr.concepts : RhsExpr → List ℕ
  | .name A => [A]
  | .existsSome _ => []

@[simp] theorem RhsExpr.concepts_name (A : ℕ) : (RhsExpr.name A).concepts = [A] := rfl
@[simp] theorem RhsExpr.concepts_existsSome (R : ℕ) : (RhsExpr.existsSome R).concepts = [] := rfl

/-- Concept names occurring in an `Axiom`. -/
@[expose] def Axiom.concepts : Axiom → List ℕ
  | .gci C D => C.concepts ++ D.concepts
  | .ri _ _ => []
  | .rr _ A => [A]

@[simp] theorem Axiom.concepts_gci (C : ConceptExpr) (D : RhsExpr) :
    (Axiom.gci C D).concepts = C.concepts ++ D.concepts := rfl
@[simp] theorem Axiom.concepts_ri (R S : ℕ) : (Axiom.ri R S).concepts = [] := rfl
@[simp] theorem Axiom.concepts_rr (R A : ℕ) : (Axiom.rr R A).concepts = [A] := rfl

/-- All concept names occurring in an `AnnotatedTBox`. -/
@[expose] def AnnotatedTBox.concepts (T : AnnotatedTBox) : List ℕ :=
  T.flatMap fun p => p.1.concepts

@[simp] theorem AnnotatedTBox.concepts_nil : AnnotatedTBox.concepts [] = [] := rfl
@[simp] theorem AnnotatedTBox.concepts_cons (p : Axiom × Annotation) (T : AnnotatedTBox) :
    AnnotatedTBox.concepts (p :: T) = p.1.concepts ++ T.concepts := rfl

/-- Fresh concept name strictly larger than all concept names in `l`. -/
@[expose] def freshAbove (l : List ℕ) : ℕ :=
  l.foldl max 0 + 1

private theorem lt_foldl_max_add_one (init : ℕ) (l : List ℕ) :
    ∀ x ∈ l, x < l.foldl max init + 1 := by
  induction l generalizing init with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.foldl_cons]
    have hmono : ∀ (b : ℕ) (r : List ℕ), b ≤ r.foldl max b := by
      intro b r
      induction r generalizing b with
      | nil => exact le_rfl
      | cons c s ihs => exact le_trans (le_max_left b c) (ihs (max b c))
    rcases List.mem_cons.mp hx with rfl | ht
    · have := hmono (max init x) t
      omega
    · exact ih (max init a) x ht

theorem lt_freshAbove {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x < freshAbove l :=
  lt_foldl_max_add_one 0 l x hx

/-- Normalize a complex `ConceptExpr` into an `OptConcept` using fresh concept names starting at
`next`, returning `(optConcept, emittedNormAxioms, updatedNext)`. Every auxiliary axiom is
annotated with `1` (`none`). -/
@[expose] def normalizeConcept (next : ℕ) : ConceptExpr → OptConcept × NormTBox × ℕ
  | .top => (none, [], next)
  | .name A => (some A, [], next)
  | .and C₁ C₂ =>
      let (o₁, T₁, n₁) := normalizeConcept next C₁
      let (o₂, T₂, n₂) := normalizeConcept n₁ C₂
      (some n₂, T₁ ++ T₂ ++ [(.andSub o₁ o₂ n₂, none)], n₂ + 1)
  | .existsRole R C =>
      let (o, T₁, n₁) := normalizeConcept next C
      (some n₁, T₁ ++ [(.existsSub R o n₁, none)], n₁ + 1)

@[simp] theorem normalizeConcept_top (next : ℕ) :
    normalizeConcept next .top = (none, [], next) := rfl
@[simp] theorem normalizeConcept_name (next A : ℕ) :
    normalizeConcept next (.name A) = (some A, [], next) := rfl
@[simp] theorem normalizeConcept_and (next : ℕ) (C₁ C₂ : ConceptExpr) :
    normalizeConcept next (.and C₁ C₂) =
      let (o₁, T₁, n₁) := normalizeConcept next C₁
      let (o₂, T₂, n₂) := normalizeConcept n₁ C₂
      (some n₂, T₁ ++ T₂ ++ [(.andSub o₁ o₂ n₂, none)], n₂ + 1) := rfl
@[simp] theorem normalizeConcept_existsRole (next R : ℕ) (C : ConceptExpr) :
    normalizeConcept next (.existsRole R C) =
      let (o, T₁, n₁) := normalizeConcept next C
      (some n₁, T₁ ++ [(.existsSub R o n₁, none)], n₁ + 1) := rfl

/-- Normalize a single annotated general `Axiom` using fresh concept names starting at `next`,
returning `(emittedNormAxioms, updatedNext)`. -/
@[expose] def normalizeAxiom (next : ℕ) (p : Axiom × Annotation) : NormTBox × ℕ :=
  match p.1 with
  | .ri R S => ([(.roleSub R S, p.2)], next)
  | .rr R A => ([(.ranSub R A, p.2)], next)
  | .gci C (.name B) =>
      match C with
      | .top => ([(.subConcept none B, p.2)], next)
      | .name A => ([(.subConcept (some A) B, p.2)], next)
      | .and C₁ C₂ =>
          let (o₁, T₁, n₁) := normalizeConcept next C₁
          let (o₂, T₂, n₂) := normalizeConcept n₁ C₂
          (T₁ ++ T₂ ++ [(.andSub o₁ o₂ B, p.2)], n₂)
      | .existsRole R C₁ =>
          let (o, T₁, n₁) := normalizeConcept next C₁
          (T₁ ++ [(.existsSub R o B, p.2)], n₁)
  | .gci C (.existsSome R) =>
      match C with
      | .top => ([(.subExists none R, p.2)], next)
      | .name A => ([(.subExists (some A) R, p.2)], next)
      | .and C₁ C₂ =>
          let (o₁, T₁, n₁) := normalizeConcept next C₁
          let (o₂, T₂, n₂) := normalizeConcept n₁ C₂
          (T₁ ++ T₂ ++ [(.andSub o₁ o₂ n₂, p.2), (.subExists (some n₂) R, none)], n₂ + 1)
      | .existsRole S C₁ =>
          let (o, T₁, n₁) := normalizeConcept next C₁
          (T₁ ++ [(.existsSub S o n₁, p.2), (.subExists (some n₁) R, none)], n₁ + 1)

@[simp] theorem normalizeAxiom_ri (next R S : ℕ) (ann : Annotation) :
    normalizeAxiom next (.ri R S, ann) = ([(.roleSub R S, ann)], next) := rfl
@[simp] theorem normalizeAxiom_rr (next R A : ℕ) (ann : Annotation) :
    normalizeAxiom next (.rr R A, ann) = ([(.ranSub R A, ann)], next) := rfl
@[simp] theorem normalizeAxiom_gci_top_name (next B : ℕ) (ann : Annotation) :
    normalizeAxiom next (.gci .top (.name B), ann) = ([(.subConcept none B, ann)], next) := rfl
@[simp] theorem normalizeAxiom_gci_name_name (next A B : ℕ) (ann : Annotation) :
    normalizeAxiom next (.gci (.name A) (.name B), ann) =
      ([(.subConcept (some A) B, ann)], next) := rfl
@[simp] theorem normalizeAxiom_gci_and_name (next B : ℕ) (C₁ C₂ : ConceptExpr) (ann : Annotation) :
    normalizeAxiom next (.gci (.and C₁ C₂) (.name B), ann) =
      let (o₁, T₁, n₁) := normalizeConcept next C₁
      let (o₂, T₂, n₂) := normalizeConcept n₁ C₂
      (T₁ ++ T₂ ++ [(.andSub o₁ o₂ B, ann)], n₂) := rfl
@[simp] theorem normalizeAxiom_gci_exists_name (next R B : ℕ) (C₁ : ConceptExpr)
    (ann : Annotation) :
    normalizeAxiom next (.gci (.existsRole R C₁) (.name B), ann) =
      let (o, T₁, n₁) := normalizeConcept next C₁
      (T₁ ++ [(.existsSub R o B, ann)], n₁) := rfl
@[simp] theorem normalizeAxiom_gci_top_exists (next R : ℕ) (ann : Annotation) :
    normalizeAxiom next (.gci .top (.existsSome R), ann) = ([(.subExists none R, ann)], next) := rfl
@[simp] theorem normalizeAxiom_gci_name_exists (next A R : ℕ) (ann : Annotation) :
    normalizeAxiom next (.gci (.name A) (.existsSome R), ann) =
      ([(.subExists (some A) R, ann)], next) := rfl
@[simp] theorem normalizeAxiom_gci_and_exists (next R : ℕ) (C₁ C₂ : ConceptExpr)
    (ann : Annotation) :
    normalizeAxiom next (.gci (.and C₁ C₂) (.existsSome R), ann) =
      let (o₁, T₁, n₁) := normalizeConcept next C₁
      let (o₂, T₂, n₂) := normalizeConcept n₁ C₂
      (T₁ ++ T₂ ++ [(.andSub o₁ o₂ n₂, ann), (.subExists (some n₂) R, none)], n₂ + 1) := rfl
@[simp] theorem normalizeAxiom_gci_exists_exists (next S R : ℕ) (C₁ : ConceptExpr)
    (ann : Annotation) :
    normalizeAxiom next (.gci (.existsRole S C₁) (.existsSome R), ann) =
      let (o, T₁, n₁) := normalizeConcept next C₁
      (T₁ ++ [(.existsSub S o n₁, ann), (.subExists (some n₁) R, none)], n₁ + 1) := rfl

/-- Normalize an entire annotated TBox using fresh concept names starting at `next`. -/
@[expose] def normalizeTBoxFrom (next : ℕ) : AnnotatedTBox → NormTBox × ℕ
  | [] => ([], next)
  | p :: rest =>
      let (T₁, n₁) := normalizeAxiom next p
      let (T₂, n₂) := normalizeTBoxFrom n₁ rest
      (T₁ ++ T₂, n₂)

@[simp] theorem normalizeTBoxFrom_nil (next : ℕ) : normalizeTBoxFrom next [] = ([], next) := rfl
@[simp] theorem normalizeTBoxFrom_cons (next : ℕ) (p : Axiom × Annotation) (rest : AnnotatedTBox) :
    normalizeTBoxFrom next (p :: rest) =
      let (T₁, n₁) := normalizeAxiom next p
      let (T₂, n₂) := normalizeTBoxFrom n₁ rest
      (T₁ ++ T₂, n₂) := rfl

/-- Provenance-preserving normalization of an annotated $\mathcal{ELH}^r$ TBox with respect to a
query `(A₀, B₀)`. Fresh auxiliary concept names are chosen strictly above all concepts in
`T`, `A₀`, and `B₀`. -/
@[expose] def normalizeTBox (T : AnnotatedTBox) (A₀ B₀ : ℕ) : NormTBox :=
  (normalizeTBoxFrom (freshAbove (A₀ :: B₀ :: T.concepts)) T).1

theorem normalizeConcept_le_next (next : ℕ) (C : ConceptExpr) :
    next ≤ (normalizeConcept next C).2.2 := by
  induction C generalizing next with
  | top | name _ => exact le_rfl
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [normalizeConcept]
    exact le_trans (ih₁ next) (le_trans (ih₂ _) (Nat.le_succ _))
  | existsRole R C ih =>
    simp only [normalizeConcept]
    exact le_trans (ih next) (Nat.le_succ _)

theorem normalizeAxiom_le_next (next : ℕ) (p : Axiom × Annotation) :
    next ≤ (normalizeAxiom next p).2 := by
  rcases p with ⟨α, ann⟩
  cases α with
  | ri _ _ | rr _ _ => exact le_rfl
  | gci C D =>
    cases D with
    | name B =>
      cases C with
      | top | name _ => exact le_rfl
      | and C₁ C₂ =>
        simp only [normalizeAxiom]
        exact le_trans (normalizeConcept_le_next next C₁) (normalizeConcept_le_next _ C₂)
      | existsRole R C₁ =>
        simp only [normalizeAxiom]
        exact normalizeConcept_le_next next C₁
    | existsSome R =>
      cases C with
      | top | name _ => exact le_rfl
      | and C₁ C₂ =>
        simp only [normalizeAxiom]
        exact le_trans (normalizeConcept_le_next next C₁)
          (le_trans (normalizeConcept_le_next _ C₂) (Nat.le_succ _))
      | existsRole S C₁ =>
        simp only [normalizeAxiom]
        exact le_trans (normalizeConcept_le_next next C₁) (Nat.le_succ _)

theorem normalizeTBoxFrom_le_next (next : ℕ) (T : AnnotatedTBox) :
    next ≤ (normalizeTBoxFrom next T).2 := by
  induction T generalizing next with
  | nil => exact le_rfl
  | cons p rest ih =>
    simp only [normalizeTBoxFrom]
    exact le_trans (normalizeAxiom_le_next next p) (ih _)

private theorem evalConcept_update_ge {M : Type*} [Monoid M]
    (I : AnnotatedInterp M) (c' : ℕ → I.dom → I.monDom → Prop) (bound : ℕ)
    (hagree : ∀ A < bound, c' A = I.concept A) (C : ConceptExpr)
    (hC : ∀ A ∈ C.concepts, A < bound) (d : I.dom) (μ : I.monDom) :
    ({ I with concept := c' } : AnnotatedInterp M).evalConcept C d μ ↔ I.evalConcept C d μ := by
  induction C generalizing d μ with
  | top => simp
  | name A =>
    have hlt : A < bound := hC A List.mem_cons_self
    simp [hagree A hlt]
  | and C₁ C₂ ih₁ ih₂ =>
    rw [AnnotatedInterp.evalConcept_and_iff, AnnotatedInterp.evalConcept_and_iff]
    have h₁ : ∀ A ∈ C₁.concepts, A < bound := fun A hA => hC A (List.mem_append_left _ hA)
    have h₂ : ∀ A ∈ C₂.concepts, A < bound := fun A hA => hC A (List.mem_append_right _ hA)
    constructor
    · rintro ⟨m₁, m₂, hmul, hm₁, hm₂⟩
      exact ⟨m₁, m₂, hmul, (ih₁ h₁ _ _).mp hm₁, (ih₂ h₂ _ _).mp hm₂⟩
    · rintro ⟨m₁, m₂, hmul, hm₁, hm₂⟩
      exact ⟨m₁, m₂, hmul, (ih₁ h₁ _ _).mpr hm₁, (ih₂ h₂ _ _).mpr hm₂⟩
  | existsRole R C ih =>
    rw [AnnotatedInterp.evalConcept_existsRole_iff, AnnotatedInterp.evalConcept_existsRole_iff]
    constructor
    · rintro ⟨e, m₁, m₂, hmul, hr, hc⟩
      exact ⟨e, m₁, m₂, hmul, hr, (ih hC _ _).mp hc⟩
    · rintro ⟨e, m₁, m₂, hmul, hr, hc⟩
      exact ⟨e, m₁, m₂, hmul, hr, (ih hC _ _).mpr hc⟩

private theorem evalRhs_update_ge {M : Type*}
    (I : AnnotatedInterp M) (c' : ℕ → I.dom → I.monDom → Prop) (bound : ℕ)
    (hagree : ∀ A < bound, c' A = I.concept A) (D : RhsExpr)
    (hD : ∀ A ∈ D.concepts, A < bound) (d : I.dom) (μ : I.monDom) :
    ({ I with concept := c' } : AnnotatedInterp M).evalRhs D d μ ↔ I.evalRhs D d μ := by
  cases D with
  | name A =>
    have hlt : A < bound := hD A List.mem_cons_self
    simp [hagree A hlt]
  | existsSome R =>
    rw [AnnotatedInterp.evalRhs_existsSome_iff, AnnotatedInterp.evalRhs_existsSome_iff]

private theorem satisfies_update_ge {M : Type*} [Monoid M]
    (I : AnnotatedInterp M) (c' : ℕ → I.dom → I.monDom → Prop) (bound : ℕ)
    (hagree : ∀ A < bound, c' A = I.concept A) (α : Axiom)
    (hα : ∀ A ∈ α.concepts, A < bound) (m : M) :
    ({ I with concept := c' } : AnnotatedInterp M).Satisfies α m ↔ I.Satisfies α m := by
  cases α with
  | ri R S =>
    rw [AnnotatedInterp.satisfies_ri_iff, AnnotatedInterp.satisfies_ri_iff]
  | rr R A =>
    have hlt : A < bound := hα A List.mem_cons_self
    rw [AnnotatedInterp.satisfies_rr_iff, AnnotatedInterp.satisfies_rr_iff]
    simp only [AnnotatedInterp.evalRan_iff, hagree A hlt]
  | gci C D =>
    have hC : ∀ A ∈ C.concepts, A < bound := fun A hA => hα A (List.mem_append_left _ hA)
    have hD : ∀ A ∈ D.concepts, A < bound := fun A hA => hα A (List.mem_append_right _ hA)
    rw [AnnotatedInterp.satisfies_gci_iff, AnnotatedInterp.satisfies_gci_iff]
    constructor <;> intro h d n hc
    · exact (evalRhs_update_ge I c' bound hagree D hD d _).mp
        (h d n ((evalConcept_update_ge I c' bound hagree C hC d _).mpr hc))
    · exact (evalRhs_update_ge I c' bound hagree D hD d _).mpr
        (h d n ((evalConcept_update_ge I c' bound hagree C hC d _).mp hc))

private theorem models_of_mem {M : Type*} [Monoid M] {emb : Annotation → M}
    {I : AnnotatedInterp M} {T : NormTBox} (hmod : I.Models emb T.toTBox)
    {p : NormAxiom × Annotation} (hp : p ∈ T) :
    I.Satisfies p.1.toAxiom (emb p.2) :=
  (I.models_iff emb T.toTBox).mp hmod (p.1.toAxiom, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem models_append_left {M : Type*} [Monoid M] {emb : Annotation → M}
    {I : AnnotatedInterp M} {T₁ T₂ : NormTBox} (hmod : I.Models emb (T₁ ++ T₂).toTBox) :
    I.Models emb T₁.toTBox := by
  rw [AnnotatedInterp.models_iff]
  intro q hq
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  exact models_of_mem hmod (List.mem_append_left T₂ hp)

private theorem models_append_right {M : Type*} [Monoid M] {emb : Annotation → M}
    {I : AnnotatedInterp M} {T₁ T₂ : NormTBox} (hmod : I.Models emb (T₁ ++ T₂).toTBox) :
    I.Models emb T₂.toTBox := by
  rw [AnnotatedInterp.models_iff]
  intro q hq
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  exact models_of_mem hmod (List.mem_append_right T₁ hp)

private theorem normalizeConcept_sound {M : Type*} [Monoid M]
    {emb : Annotation → M} (hemb : emb none = 1)
    (I : AnnotatedInterp M) (next : ℕ) (C : ConceptExpr)
    (hmod : I.Models emb (normalizeConcept next C).2.1.toTBox) :
    ∀ d : I.dom, ∀ n : M,
      I.evalConcept C d (I.interpMon n) →
        I.evalConcept (normalizeConcept next C).1.toExpr d (I.interpMon n) := by
  induction C generalizing next with
  | top | name _ => intro _ _ h; exact h
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [normalizeConcept] at hmod ⊢
    have hmod₁ := models_append_left (models_append_left hmod)
    have hmod₂ := models_append_right (models_append_left hmod)
    have hax := models_of_mem hmod (List.mem_append_right _ List.mem_cons_self)
    rw [hemb, NormAxiom.toAxiom_andSub, AnnotatedInterp.satisfies_gci_iff] at hax
    intro d n hc
    rw [AnnotatedInterp.evalConcept_and_iff] at hc
    rcases hc with ⟨m₁, m₂, hmul, h₁, h₂⟩
    have h1' := ih₁ next hmod₁ d m₁ h₁
    have h2' := ih₂ (normalizeConcept next C₁).2.2 hmod₂ d m₂ h₂
    have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
    have hsat := hax d n ((I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, m₂, by rw [heq], h1', h2'⟩)
    simpa [mul_one] using hsat
  | existsRole R C ih =>
    simp only [normalizeConcept] at hmod ⊢
    have hmod₁ := models_append_left hmod
    have hax := models_of_mem hmod (List.mem_append_right _ List.mem_cons_self)
    rw [hemb, NormAxiom.toAxiom_existsSub, AnnotatedInterp.satisfies_gci_iff] at hax
    intro d n hc
    rw [AnnotatedInterp.evalConcept_existsRole_iff] at hc
    rcases hc with ⟨e, m₁, m₂, hmul, hr, hc⟩
    have hc' := ih next hmod₁ e m₂ hc
    have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
    have hsat := hax d n
      ((I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨e, m₁, m₂, by rw [heq], hr, hc'⟩)
    simpa [mul_one] using hsat

private theorem normalizeAxiom_sound {M : Type*} [Monoid M]
    {emb : Annotation → M} (hemb : emb none = 1)
    (I : AnnotatedInterp M) (next : ℕ) (p : Axiom × Annotation)
    (hmod : I.Models emb (normalizeAxiom next p).1.toTBox) :
    I.Satisfies p.1 (emb p.2) := by
  rcases p with ⟨α, ann⟩
  cases α with
  | ri R S =>
    exact models_of_mem hmod (p := (.roleSub R S, ann)) (by simp [normalizeAxiom])
  | rr R A =>
    exact models_of_mem hmod (p := (.ranSub R A, ann)) (by simp [normalizeAxiom])
  | gci C D =>
    cases D with
    | name B =>
      cases C with
      | top =>
        exact models_of_mem hmod (p := (.subConcept none B, ann)) (by simp [normalizeAxiom])
      | name A =>
        exact models_of_mem hmod (p := (.subConcept (some A) B, ann)) (by simp [normalizeAxiom])
      | and C₁ C₂ =>
        simp only [normalizeAxiom] at hmod
        have hmod₁ := models_append_left (models_append_left hmod)
        have hmod₂ := models_append_right (models_append_left hmod)
        have hax := models_of_mem hmod (List.mem_append_right _ List.mem_cons_self)
        rw [NormAxiom.toAxiom_andSub, AnnotatedInterp.satisfies_gci_iff] at hax
        rw [AnnotatedInterp.satisfies_gci_iff]
        intro d n hc
        rw [AnnotatedInterp.evalConcept_and_iff] at hc
        rcases hc with ⟨m₁, m₂, hmul, h₁, h₂⟩
        have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
        exact hax d n ((I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, m₂, by rw [heq],
          normalizeConcept_sound hemb I next C₁ hmod₁ d m₁ h₁,
          normalizeConcept_sound hemb I _ C₂ hmod₂ d m₂ h₂⟩)
      | existsRole R C₁ =>
        simp only [normalizeAxiom] at hmod
        have hmod₁ := models_append_left hmod
        have hax := models_of_mem hmod (List.mem_append_right _ List.mem_cons_self)
        rw [NormAxiom.toAxiom_existsSub, AnnotatedInterp.satisfies_gci_iff] at hax
        rw [AnnotatedInterp.satisfies_gci_iff]
        intro d n hc
        rw [AnnotatedInterp.evalConcept_existsRole_iff] at hc
        rcases hc with ⟨e, m₁, m₂, hmul, hr, hc⟩
        have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
        exact hax d n ((I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨e, m₁, m₂, by rw [heq], hr,
          normalizeConcept_sound hemb I next C₁ hmod₁ e m₂ hc⟩)
    | existsSome R =>
      cases C with
      | top =>
        exact models_of_mem hmod (p := (.subExists none R, ann)) (by simp [normalizeAxiom])
      | name A =>
        exact models_of_mem hmod (p := (.subExists (some A) R, ann)) (by simp [normalizeAxiom])
      | and C₁ C₂ =>
        simp only [normalizeAxiom] at hmod
        have hmod₁ := models_append_left (models_append_left hmod)
        have hmod₂ := models_append_right (models_append_left hmod)
        have hax₁ := models_of_mem hmod (List.mem_append_right _ List.mem_cons_self)
        have hax₂ := models_of_mem hmod
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [NormAxiom.toAxiom_andSub, AnnotatedInterp.satisfies_gci_iff] at hax₁
        rw [hemb, NormAxiom.toAxiom_subExists, AnnotatedInterp.satisfies_gci_iff] at hax₂
        rw [AnnotatedInterp.satisfies_gci_iff]
        intro d n hc
        rw [AnnotatedInterp.evalConcept_and_iff] at hc
        rcases hc with ⟨m₁, m₂, hmul, h₁, h₂⟩
        have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
        have hx := hax₁ d n ((I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, m₂, by rw [heq],
          normalizeConcept_sound hemb I next C₁ hmod₁ d m₁ h₁,
          normalizeConcept_sound hemb I _ C₂ hmod₂ d m₂ h₂⟩)
        simpa [mul_one] using hax₂ d (n * emb ann) (by simpa using hx)
      | existsRole S C₁ =>
        simp only [normalizeAxiom] at hmod
        have hmod₁ := models_append_left hmod
        have hax₁ := models_of_mem hmod (List.mem_append_right _ List.mem_cons_self)
        have hax₂ := models_of_mem hmod
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [NormAxiom.toAxiom_existsSub, AnnotatedInterp.satisfies_gci_iff] at hax₁
        rw [hemb, NormAxiom.toAxiom_subExists, AnnotatedInterp.satisfies_gci_iff] at hax₂
        rw [AnnotatedInterp.satisfies_gci_iff]
        intro d n hc
        rw [AnnotatedInterp.evalConcept_existsRole_iff] at hc
        rcases hc with ⟨e, m₁, m₂, hmul, hr, hc⟩
        have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
        have hx := hax₁ d n ((I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨e, m₁, m₂, by rw [heq],
          hr, normalizeConcept_sound hemb I next C₁ hmod₁ e m₂ hc⟩)
        simpa [mul_one] using hax₂ d (n * emb ann) (by simpa using hx)

private theorem normalizeTBoxFrom_sound {M : Type*} [Monoid M]
    {emb : Annotation → M} (hemb : emb none = 1)
    (I : AnnotatedInterp M) (next : ℕ) (T : AnnotatedTBox)
    (hmod : I.Models emb (normalizeTBoxFrom next T).1.toTBox) :
    I.Models emb T := by
  induction T generalizing next with
  | nil => rw [AnnotatedInterp.models_iff]; intro p hp; cases hp
  | cons p rest ih =>
    simp only [normalizeTBoxFrom] at hmod
    have h₁ := models_append_left hmod
    have h₂ := models_append_right hmod
    rw [AnnotatedInterp.models_iff]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact normalizeAxiom_sound hemb I next q h₁
    · exact (I.models_iff emb rest).mp (ih _ h₂) q hrest

private theorem normAxiom_concepts_lt_of_normalizeConcept (next : ℕ) (C : ConceptExpr)
    (hC : ∀ A ∈ C.concepts, A < next) :
    (∀ A ∈ (normalizeConcept next C).1.toExpr.concepts, A < (normalizeConcept next C).2.2) ∧
      ∀ p ∈ (normalizeConcept next C).2.1,
        ∀ A ∈ p.1.toAxiom.concepts, A < (normalizeConcept next C).2.2 := by
  induction C generalizing next with
  | top => simp [normalizeConcept]
  | name A =>
    simp only [normalizeConcept, OptConcept.toExpr_some, ConceptExpr.concepts, List.mem_singleton,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    intro x hx; subst hx; exact hC x List.mem_cons_self
  | and C₁ C₂ ih₁ ih₂ =>
    have hC₁ : ∀ A ∈ C₁.concepts, A < next := fun A hA => hC A (List.mem_append_left _ hA)
    have hle₁ := normalizeConcept_le_next next C₁
    have hC₂ : ∀ A ∈ C₂.concepts, A < (normalizeConcept next C₁).2.2 := fun A hA =>
      lt_of_lt_of_le (hC A (List.mem_append_right _ hA)) hle₁
    have hle₂ := normalizeConcept_le_next (normalizeConcept next C₁).2.2 C₂
    obtain ⟨ho₁, hT₁⟩ := ih₁ next hC₁
    obtain ⟨ho₂, hT₂⟩ := ih₂ (normalizeConcept next C₁).2.2 hC₂
    simp only [normalizeConcept, OptConcept.toExpr_some, ConceptExpr.concepts, List.mem_singleton]
    refine ⟨fun x hx => by subst hx; exact Nat.lt_succ_self _, fun p hp A hA => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · exact lt_of_lt_of_le (hT₁ p hp A hA) (le_trans hle₂ (Nat.le_succ _))
    · exact lt_of_lt_of_le (hT₂ p hp A hA) (Nat.le_succ _)
    · simp only [NormAxiom.toAxiom_andSub, Axiom.concepts, ConceptExpr.concepts, RhsExpr.concepts,
        List.mem_append, List.mem_singleton] at hA
      rcases hA with (hA | hA) | rfl
      · exact lt_of_lt_of_le (ho₁ A hA) (le_trans hle₂ (Nat.le_succ _))
      · exact lt_of_lt_of_le (ho₂ A hA) (Nat.le_succ _)
      · exact Nat.lt_succ_self _
  | existsRole R C ih =>
    obtain ⟨ho, hT⟩ := ih next hC
    simp only [normalizeConcept, OptConcept.toExpr_some, ConceptExpr.concepts, List.mem_singleton]
    refine ⟨fun x hx => by subst hx; exact Nat.lt_succ_self _, fun p hp A hA => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact lt_of_lt_of_le (hT p hp A hA) (Nat.le_succ _)
    · simp only [NormAxiom.toAxiom_existsSub, Axiom.concepts, ConceptExpr.concepts,
        RhsExpr.concepts, List.mem_append, List.mem_singleton] at hA
      rcases hA with hA | rfl
      · exact lt_of_lt_of_le (ho A hA) (Nat.le_succ _)
      · exact Nat.lt_succ_self _

private theorem normalizeConcept_extend {M : Type*} [Monoid M]
    {emb : Annotation → M} (hemb : emb none = 1)
    (C : ConceptExpr) :
    ∀ (I : AnnotatedInterp M) (next : ℕ),
      (∀ A ∈ C.concepts, A < next) →
      ∃ c' : ℕ → I.dom → I.monDom → Prop,
        (∀ A < next, c' A = I.concept A) ∧
        ({ I with concept := c' } : AnnotatedInterp M).Models emb
          (normalizeConcept next C).2.1.toTBox ∧
        (∀ d μ, ({ I with concept := c' } : AnnotatedInterp M).evalConcept
          (normalizeConcept next C).1.toExpr d μ ↔ I.evalConcept C d μ) := by
  induction C with
  | top =>
    intro I next _
    refine ⟨I.concept, fun _ _ => rfl, ?_, fun _ _ => Iff.rfl⟩
    rw [AnnotatedInterp.models_iff]; intro _ h; simp [normalizeConcept] at h
  | name A =>
    intro I next _
    refine ⟨I.concept, fun _ _ => rfl, ?_, fun _ _ => Iff.rfl⟩
    rw [AnnotatedInterp.models_iff]; intro _ h; simp [normalizeConcept] at h
  | and C₁ C₂ ih₁ ih₂ =>
    intro I next hC
    have hC₁ : ∀ A ∈ C₁.concepts, A < next := fun A hA => hC A (List.mem_append_left _ hA)
    have hC₂_orig : ∀ A ∈ C₂.concepts, A < next := fun A hA => hC A (List.mem_append_right _ hA)
    obtain ⟨c₁, hagr₁, hmod₁, heval₁⟩ := ih₁ I next hC₁
    let I₁ : AnnotatedInterp M := { I with concept := c₁ }
    let n₁ := (normalizeConcept next C₁).2.2
    have hle₁ : next ≤ n₁ := normalizeConcept_le_next next C₁
    have hC₂ : ∀ A ∈ C₂.concepts, A < n₁ := fun A hA => lt_of_lt_of_le (hC₂_orig A hA) hle₁
    obtain ⟨c₂, hagr₂, hmod₂, heval₂⟩ := ih₂ I₁ n₁ hC₂
    let I₂ : AnnotatedInterp M := { I with concept := c₂ }
    let n₂ := (normalizeConcept n₁ C₂).2.2
    have hle₂ : n₁ ≤ n₂ := normalizeConcept_le_next n₁ C₂
    let c' : ℕ → I.dom → I.monDom → Prop := fun A d μ =>
      if A = n₂ then I.evalConcept (.and C₁ C₂) d μ else c₂ A d μ
    let I' : AnnotatedInterp M := { I with concept := c' }
    have hagr_n2 : ∀ A < n₂, c' A = c₂ A := fun A hA => by
      funext d μ; simp [c', Nat.ne_of_lt hA]
    have hagr_n1 : ∀ A < n₁, c' A = c₁ A := fun A hA =>
      (hagr_n2 A (lt_of_lt_of_le hA hle₂)).trans (hagr₂ A hA)
    have hagr_base : ∀ A < next, c' A = I.concept A := fun A hA =>
      (hagr_n1 A (lt_of_lt_of_le hA hle₁)).trans (hagr₁ A hA)
    have hbd₁ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC₁
    have hbd₂ := normAxiom_concepts_lt_of_normalizeConcept n₁ C₂ hC₂
    refine ⟨c', hagr_base, ?_, ?_⟩
    · rw [AnnotatedInterp.models_iff]
      intro q hq
      simp only [normalizeConcept, NormTBox.toTBox_append, NormTBox.toTBox_cons,
        NormTBox.toTBox_nil, List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | hq) | rfl
      · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨p, hp, rfl⟩
        exact (satisfies_update_ge I₁ c' n₁ hagr_n1 p.1.toAxiom (hbd₁.2 p hp) _).mpr
          (models_of_mem hmod₁ hp)
      · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨p, hp, rfl⟩
        exact (satisfies_update_ge I₂ c' n₂ hagr_n2 p.1.toAxiom (hbd₂.2 p hp) _).mpr
          (models_of_mem hmod₂ hp)
      · rw [NormAxiom.toAxiom_andSub, AnnotatedInterp.satisfies_gci_iff]
        intro d n hc
        rw [AnnotatedInterp.evalConcept_and_iff] at hc
        rcases hc with ⟨m₁, m₂, hmul, hm₁, hm₂⟩
        have hm₁' : I.evalConcept C₁ d (I.interpMon m₁) :=
          (heval₁ d _).mp ((evalConcept_update_ge I₁ c' n₁ hagr_n1 _ hbd₁.1 d _).mp hm₁)
        have hm₂' : I.evalConcept C₂ d (I.interpMon m₂) :=
          (evalConcept_update_ge I c₁ next hagr₁ C₂ hC₂_orig d _).mp
            ((heval₂ d _).mp ((evalConcept_update_ge I₂ c' n₂ hagr_n2 _ hbd₂.1 d _).mp hm₂))
        have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
        rw [AnnotatedInterp.evalRhs_name]
        simp only [hemb, mul_one, c', n₂, n₁, ↓reduceIte]
        exact (I.evalConcept_and_iff C₁ C₂ d (I.interpMon n)).mpr ⟨m₁, m₂, by rw [heq], hm₁', hm₂'⟩
    · intro d μ
      simp [normalizeConcept, c', n₂, n₁]
  | existsRole R C ih =>
    intro I next hC
    obtain ⟨c₁, hagr₁, hmod₁, heval₁⟩ := ih I next hC
    let I₁ : AnnotatedInterp M := { I with concept := c₁ }
    let n₁ := (normalizeConcept next C).2.2
    have hle₁ : next ≤ n₁ := normalizeConcept_le_next next C
    let c' : ℕ → I.dom → I.monDom → Prop := fun A d μ =>
      if A = n₁ then I.evalConcept (.existsRole R C) d μ else c₁ A d μ
    have hagr_n1 : ∀ A < n₁, c' A = c₁ A := fun A hA => by
      funext d μ; simp [c', Nat.ne_of_lt hA]
    have hagr_base : ∀ A < next, c' A = I.concept A := fun A hA =>
      (hagr_n1 A (lt_of_lt_of_le hA hle₁)).trans (hagr₁ A hA)
    have hbd₁ := normAxiom_concepts_lt_of_normalizeConcept next C hC
    refine ⟨c', hagr_base, ?_, ?_⟩
    · rw [AnnotatedInterp.models_iff]
      intro q hq
      simp only [normalizeConcept, NormTBox.toTBox_append, NormTBox.toTBox_cons,
        NormTBox.toTBox_nil, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨p, hp, rfl⟩
        exact (satisfies_update_ge I₁ c' n₁ hagr_n1 p.1.toAxiom (hbd₁.2 p hp) _).mpr
          (models_of_mem hmod₁ hp)
      · rw [NormAxiom.toAxiom_existsSub, AnnotatedInterp.satisfies_gci_iff]
        intro d n hc
        rw [AnnotatedInterp.evalConcept_existsRole_iff] at hc
        rcases hc with ⟨e, m₁, m₂, hmul, hr, hc⟩
        have hc' : I.evalConcept C e (I.interpMon m₂) :=
          (heval₁ e _).mp ((evalConcept_update_ge I₁ c' n₁ hagr_n1 _ hbd₁.1 e _).mp hc)
        have heq : m₁ * m₂ = n := I.interpMon_inj hmul.symm
        rw [AnnotatedInterp.evalRhs_name]
        simp only [hemb, mul_one, c', n₁, ↓reduceIte]
        exact (I.evalConcept_existsRole_iff R C d (I.interpMon n)).mpr
          ⟨e, m₁, m₂, by rw [heq], hr, hc'⟩
    · intro d μ
      simp [normalizeConcept, c', n₁]

private theorem normAxiom_concepts_lt_of_normalizeAxiom (next : ℕ) (p : Axiom × Annotation)
    (hp : ∀ A ∈ p.1.concepts, A < next) :
    ∀ q ∈ (normalizeAxiom next p).1,
      ∀ A ∈ q.1.toAxiom.concepts, A < (normalizeAxiom next p).2 := by
  rcases p with ⟨α, ann⟩
  cases α with
  | ri R S =>
    intro q hq A hA
    simp only [normalizeAxiom, List.mem_singleton] at hq
    subst hq
    simp [Axiom.concepts] at hA
  | rr R B =>
    intro q hq A hA
    simp only [normalizeAxiom, List.mem_singleton] at hq
    subst hq
    simp only [NormAxiom.toAxiom_ranSub, Axiom.concepts, List.mem_singleton] at hA
    subst hA; exact hp A List.mem_cons_self
  | gci C D =>
    cases D with
    | name B =>
      have hB : B < next := hp B (List.mem_append_right _ List.mem_cons_self)
      have hC : ∀ A ∈ C.concepts, A < next := fun A hA => hp A (List.mem_append_left _ hA)
      cases C with
      | top =>
        intro q hq A hA; simp only [normalizeAxiom, List.mem_singleton] at hq; subst hq
        simp only [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_none, Axiom.concepts,
          ConceptExpr.concepts, RhsExpr.concepts, List.nil_append, List.mem_singleton] at hA
        subst hA; exact hB
      | name A₀ =>
        intro q hq A hA; simp only [normalizeAxiom, List.mem_singleton] at hq; subst hq
        simp only [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_some, Axiom.concepts,
          ConceptExpr.concepts, RhsExpr.concepts, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl
        · exact hC A List.mem_cons_self
        · exact hB
      | and C₁ C₂ =>
        have hC₁ : ∀ A ∈ C₁.concepts, A < next := fun A hA => hC A (List.mem_append_left _ hA)
        have hle₁ := normalizeConcept_le_next next C₁
        have hC₂ : ∀ A ∈ C₂.concepts, A < (normalizeConcept next C₁).2.2 := fun A hA =>
          lt_of_lt_of_le (hC A (List.mem_append_right _ hA)) hle₁
        have hle₂ := normalizeConcept_le_next (normalizeConcept next C₁).2.2 C₂
        obtain ⟨ho₁, hT₁⟩ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC₁
        obtain ⟨ho₂, hT₂⟩ := normAxiom_concepts_lt_of_normalizeConcept _ C₂ hC₂
        intro q hq A hA
        simp only [normalizeAxiom, List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | hq) | rfl
        · exact lt_of_lt_of_le (hT₁ q hq A hA) hle₂
        · exact hT₂ q hq A hA
        · simp only [NormAxiom.toAxiom_andSub, Axiom.concepts, ConceptExpr.concepts,
            RhsExpr.concepts, List.mem_append, List.mem_singleton] at hA
          rcases hA with (hA | hA) | rfl
          · exact lt_of_lt_of_le (ho₁ A hA) hle₂
          · exact ho₂ A hA
          · exact lt_of_lt_of_le hB (le_trans hle₁ hle₂)
      | existsRole R C₁ =>
        obtain ⟨ho₁, hT₁⟩ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC
        have hle₁ := normalizeConcept_le_next next C₁
        intro q hq A hA
        simp only [normalizeAxiom, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hT₁ q hq A hA
        · simp only [NormAxiom.toAxiom_existsSub, Axiom.concepts, ConceptExpr.concepts,
            RhsExpr.concepts, List.mem_append, List.mem_singleton] at hA
          rcases hA with hA | rfl
          · exact ho₁ A hA
          · exact lt_of_lt_of_le hB hle₁
    | existsSome R =>
      have hC : ∀ A ∈ C.concepts, A < next := fun A hA => hp A (List.mem_append_left _ hA)
      cases C with
      | top =>
        intro q hq A hA; simp only [normalizeAxiom, List.mem_singleton] at hq; subst hq
        simp [Axiom.concepts, ConceptExpr.concepts, RhsExpr.concepts] at hA
      | name A₀ =>
        intro q hq A hA; simp only [normalizeAxiom, List.mem_singleton] at hq; subst hq
        simp only [NormAxiom.toAxiom_subExists, OptConcept.toExpr_some, Axiom.concepts,
          ConceptExpr.concepts, RhsExpr.concepts, List.append_nil, List.mem_singleton] at hA
        subst hA; exact hC A List.mem_cons_self
      | and C₁ C₂ =>
        have hC₁ : ∀ A ∈ C₁.concepts, A < next := fun A hA => hC A (List.mem_append_left _ hA)
        have hle₁ := normalizeConcept_le_next next C₁
        have hC₂ : ∀ A ∈ C₂.concepts, A < (normalizeConcept next C₁).2.2 := fun A hA =>
          lt_of_lt_of_le (hC A (List.mem_append_right _ hA)) hle₁
        have hle₂ := normalizeConcept_le_next (normalizeConcept next C₁).2.2 C₂
        obtain ⟨ho₁, hT₁⟩ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC₁
        obtain ⟨ho₂, hT₂⟩ := normAxiom_concepts_lt_of_normalizeConcept _ C₂ hC₂
        intro q hq A hA
        simp only [normalizeAxiom, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with (hq | hq) | rfl | rfl
        · exact lt_of_lt_of_le (hT₁ q hq A hA) (le_trans hle₂ (Nat.le_succ _))
        · exact lt_of_lt_of_le (hT₂ q hq A hA) (Nat.le_succ _)
        · simp only [NormAxiom.toAxiom_andSub, Axiom.concepts, ConceptExpr.concepts,
            RhsExpr.concepts, List.mem_append, List.mem_singleton] at hA
          rcases hA with (hA | hA) | rfl
          · exact lt_of_lt_of_le (ho₁ A hA) (le_trans hle₂ (Nat.le_succ _))
          · exact lt_of_lt_of_le (ho₂ A hA) (Nat.le_succ _)
          · exact Nat.lt_succ_self _
        · simp only [NormAxiom.toAxiom_subExists, OptConcept.toExpr_some, Axiom.concepts,
            ConceptExpr.concepts, RhsExpr.concepts, List.append_nil, List.mem_singleton] at hA
          subst hA; exact Nat.lt_succ_self _
      | existsRole S C₁ =>
        obtain ⟨ho₁, hT₁⟩ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC
        intro q hq A hA
        simp only [normalizeAxiom, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with hq | rfl | rfl
        · exact lt_of_lt_of_le (hT₁ q hq A hA) (Nat.le_succ _)
        · simp only [NormAxiom.toAxiom_existsSub, Axiom.concepts, ConceptExpr.concepts,
            RhsExpr.concepts, List.mem_append, List.mem_singleton] at hA
          rcases hA with hA | rfl
          · exact lt_of_lt_of_le (ho₁ A hA) (Nat.le_succ _)
          · exact Nat.lt_succ_self _
        · simp only [NormAxiom.toAxiom_subExists, OptConcept.toExpr_some, Axiom.concepts,
            ConceptExpr.concepts, RhsExpr.concepts, List.append_nil, List.mem_singleton] at hA
          subst hA; exact Nat.lt_succ_self _

private theorem normalizeAxiom_extend {M : Type*} [Monoid M]
    {emb : Annotation → M} (hemb : emb none = 1)
    (I : AnnotatedInterp M) (next : ℕ) (p : Axiom × Annotation)
    (hp : ∀ A ∈ p.1.concepts, A < next) (hsat : I.Satisfies p.1 (emb p.2)) :
    ∃ c' : ℕ → I.dom → I.monDom → Prop,
      (∀ A < next, c' A = I.concept A) ∧
      ({ I with concept := c' } : AnnotatedInterp M).Models emb
        (normalizeAxiom next p).1.toTBox := by
  rcases p with ⟨α, ann⟩
  cases α with
  | ri R S =>
    refine ⟨I.concept, fun _ _ => rfl, ?_⟩
    rw [AnnotatedInterp.models_iff]; intro q hq
    simp only [normalizeAxiom, NormTBox.toTBox_cons, NormTBox.toTBox_nil, List.mem_singleton] at hq
    subst hq; exact hsat
  | rr R A =>
    refine ⟨I.concept, fun _ _ => rfl, ?_⟩
    rw [AnnotatedInterp.models_iff]; intro q hq
    simp only [normalizeAxiom, NormTBox.toTBox_cons, NormTBox.toTBox_nil, List.mem_singleton] at hq
    subst hq; exact hsat
  | gci C D =>
    cases D with
    | name B =>
      have hB : B < next := hp B (List.mem_append_right _ List.mem_cons_self)
      have hC : ∀ A ∈ C.concepts, A < next := fun A hA => hp A (List.mem_append_left _ hA)
      cases C with
      | top | name _ =>
        refine ⟨I.concept, fun _ _ => rfl, ?_⟩
        rw [AnnotatedInterp.models_iff]; intro q hq
        simp only [normalizeAxiom, NormTBox.toTBox_cons, NormTBox.toTBox_nil,
          List.mem_singleton] at hq
        subst hq; exact hsat
      | and C₁ C₂ =>
        have hC₁ : ∀ A ∈ C₁.concepts, A < next := fun A hA => hC A (List.mem_append_left _ hA)
        have hC₂_orig : ∀ A ∈ C₂.concepts, A < next := fun A hA =>
          hC A (List.mem_append_right _ hA)
        obtain ⟨c₁, hagr₁, hmod₁, heval₁⟩ := normalizeConcept_extend hemb C₁ I next hC₁
        let I₁ : AnnotatedInterp M := { I with concept := c₁ }
        let n₁ := (normalizeConcept next C₁).2.2
        have hle₁ : next ≤ n₁ := normalizeConcept_le_next next C₁
        have hC₂ : ∀ A ∈ C₂.concepts, A < n₁ := fun A hA => lt_of_lt_of_le (hC₂_orig A hA) hle₁
        obtain ⟨c₂, hagr₂, hmod₂, heval₂⟩ := normalizeConcept_extend hemb C₂ I₁ n₁ hC₂
        have hagr_base : ∀ A < next, c₂ A = I.concept A := fun A hA =>
          (hagr₂ A (lt_of_lt_of_le hA hle₁)).trans (hagr₁ A hA)
        have hbd₁ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC₁
        refine ⟨c₂, hagr_base, ?_⟩
        rw [AnnotatedInterp.models_iff]; intro q hq
        simp only [normalizeAxiom, NormTBox.toTBox_append, NormTBox.toTBox_cons,
          NormTBox.toTBox_nil, List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | hq) | rfl
        · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨r, hr, rfl⟩
          exact (satisfies_update_ge I₁ c₂ n₁ hagr₂ r.1.toAxiom (hbd₁.2 r hr) _).mpr
            (models_of_mem hmod₁ hr)
        · exact (AnnotatedInterp.models_iff _ _ _).mp hmod₂ _ hq
        · rw [NormAxiom.toAxiom_andSub, AnnotatedInterp.satisfies_gci_iff]
          intro d n hc
          rw [AnnotatedInterp.evalConcept_and_iff] at hc
          rcases hc with ⟨m₁, m₂, hmul, hm₁, hm₂⟩
          have hm₁' : I.evalConcept C₁ d (I.interpMon m₁) :=
            (heval₁ d _).mp ((evalConcept_update_ge I₁ c₂ n₁ hagr₂ _ hbd₁.1 d _).mp hm₁)
          have hm₂' : I.evalConcept C₂ d (I.interpMon m₂) :=
            (evalConcept_update_ge I c₁ next hagr₁ C₂ hC₂_orig d _).mp ((heval₂ d _).mp hm₂)
          rw [AnnotatedInterp.satisfies_gci_iff] at hsat
          have hres := hsat d n ((I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, m₂, hmul, hm₁', hm₂'⟩)
          rw [AnnotatedInterp.evalRhs_name] at hres ⊢
          change c₂ B d (I.interpMon (n * emb ann))
          rw [hagr_base B hB]
          exact hres
      | existsRole R C₁ =>
        obtain ⟨c₁, hagr₁, hmod₁, heval₁⟩ := normalizeConcept_extend hemb C₁ I next hC
        refine ⟨c₁, hagr₁, ?_⟩
        rw [AnnotatedInterp.models_iff]; intro q hq
        simp only [normalizeAxiom, NormTBox.toTBox_append, NormTBox.toTBox_cons,
          NormTBox.toTBox_nil, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact (AnnotatedInterp.models_iff _ _ _).mp hmod₁ _ hq
        · rw [NormAxiom.toAxiom_existsSub, AnnotatedInterp.satisfies_gci_iff]
          intro d n hc
          rw [AnnotatedInterp.evalConcept_existsRole_iff] at hc
          rcases hc with ⟨e, m₁, m₂, hmul, hr, hc⟩
          rw [AnnotatedInterp.satisfies_gci_iff] at hsat
          have hres := hsat d n
            ((I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨e, m₁, m₂, hmul, hr, (heval₁ e _).mp hc⟩)
          rw [AnnotatedInterp.evalRhs_name] at hres ⊢
          change c₁ B d (I.interpMon (n * emb ann))
          rw [hagr₁ B hB]
          exact hres
    | existsSome R =>
      have hC : ∀ A ∈ C.concepts, A < next := fun A hA => hp A (List.mem_append_left _ hA)
      cases C with
      | top | name _ =>
        refine ⟨I.concept, fun _ _ => rfl, ?_⟩
        rw [AnnotatedInterp.models_iff]; intro q hq
        simp only [normalizeAxiom, NormTBox.toTBox_cons, NormTBox.toTBox_nil,
          List.mem_singleton] at hq
        subst hq; exact hsat
      | and C₁ C₂ =>
        have hC₁ : ∀ A ∈ C₁.concepts, A < next := fun A hA => hC A (List.mem_append_left _ hA)
        have hC₂_orig : ∀ A ∈ C₂.concepts, A < next := fun A hA =>
          hC A (List.mem_append_right _ hA)
        obtain ⟨c₁, hagr₁, hmod₁, heval₁⟩ := normalizeConcept_extend hemb C₁ I next hC₁
        let I₁ : AnnotatedInterp M := { I with concept := c₁ }
        let n₁ := (normalizeConcept next C₁).2.2
        have hle₁ : next ≤ n₁ := normalizeConcept_le_next next C₁
        have hC₂ : ∀ A ∈ C₂.concepts, A < n₁ := fun A hA => lt_of_lt_of_le (hC₂_orig A hA) hle₁
        obtain ⟨c₂, hagr₂, hmod₂, heval₂⟩ := normalizeConcept_extend hemb C₂ I₁ n₁ hC₂
        let I₂ : AnnotatedInterp M := { I with concept := c₂ }
        let n₂ := (normalizeConcept n₁ C₂).2.2
        have hle₂ : n₁ ≤ n₂ := normalizeConcept_le_next n₁ C₂
        let c' : ℕ → I.dom → I.monDom → Prop := fun A d μ =>
          if A = n₂ then ∃ n : M, μ = I.interpMon (n * emb ann) ∧
            I.evalConcept (.and C₁ C₂) d (I.interpMon n)
          else c₂ A d μ
        have hagr_n2 : ∀ A < n₂, c' A = c₂ A := fun A hA => by
          funext d μ; simp [c', Nat.ne_of_lt hA]
        have hagr_n1 : ∀ A < n₁, c' A = c₁ A := fun A hA =>
          (hagr_n2 A (lt_of_lt_of_le hA hle₂)).trans (hagr₂ A hA)
        have hagr_base : ∀ A < next, c' A = I.concept A := fun A hA =>
          (hagr_n1 A (lt_of_lt_of_le hA hle₁)).trans (hagr₁ A hA)
        have hbd₁ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC₁
        have hbd₂ := normAxiom_concepts_lt_of_normalizeConcept n₁ C₂ hC₂
        refine ⟨c', hagr_base, ?_⟩
        rw [AnnotatedInterp.models_iff]; intro q hq
        simp only [normalizeAxiom, NormTBox.toTBox_append, NormTBox.toTBox_cons,
          NormTBox.toTBox_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with (hq | hq) | rfl | rfl
        · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨r, hr, rfl⟩
          exact (satisfies_update_ge I₁ c' n₁ hagr_n1 r.1.toAxiom (hbd₁.2 r hr) _).mpr
            (models_of_mem hmod₁ hr)
        · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨r, hr, rfl⟩
          exact (satisfies_update_ge I₂ c' n₂ hagr_n2 r.1.toAxiom (hbd₂.2 r hr) _).mpr
            (models_of_mem hmod₂ hr)
        · rw [NormAxiom.toAxiom_andSub, AnnotatedInterp.satisfies_gci_iff]
          intro d n hc
          rw [AnnotatedInterp.evalConcept_and_iff] at hc
          rcases hc with ⟨m₁, m₂, hmul, hm₁, hm₂⟩
          have hm₁' : I.evalConcept C₁ d (I.interpMon m₁) :=
            (heval₁ d _).mp ((evalConcept_update_ge I₁ c' n₁ hagr_n1 _ hbd₁.1 d _).mp hm₁)
          have hm₂' : I.evalConcept C₂ d (I.interpMon m₂) :=
            (evalConcept_update_ge I c₁ next hagr₁ C₂ hC₂_orig d _).mp
              ((heval₂ d _).mp ((evalConcept_update_ge I₂ c' n₂ hagr_n2 _ hbd₂.1 d _).mp hm₂))
          rw [AnnotatedInterp.evalRhs_name]
          simp only [c', n₂, n₁, ↓reduceIte]
          exact ⟨n, rfl, (I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, m₂, hmul, hm₁', hm₂'⟩⟩
        · rw [NormAxiom.toAxiom_subExists, OptConcept.toExpr_some,
            AnnotatedInterp.satisfies_gci_iff]
          intro d n hn
          rw [AnnotatedInterp.evalConcept_name] at hn
          simp only [c', n₂, n₁, ↓reduceIte] at hn
          rcases hn with ⟨n₀, heq, hc⟩
          have hmul : n = n₀ * emb ann := I.interpMon_inj heq
          rw [hemb, mul_one, hmul]
          rw [AnnotatedInterp.satisfies_gci_iff] at hsat
          have hres := hsat d n₀ hc
          rw [AnnotatedInterp.evalRhs_existsSome_iff] at hres ⊢
          exact hres
      | existsRole S C₁ =>
        obtain ⟨c₁, hagr₁, hmod₁, heval₁⟩ := normalizeConcept_extend hemb C₁ I next hC
        let I₁ : AnnotatedInterp M := { I with concept := c₁ }
        let n₁ := (normalizeConcept next C₁).2.2
        have hle₁ : next ≤ n₁ := normalizeConcept_le_next next C₁
        let c' : ℕ → I.dom → I.monDom → Prop := fun A d μ =>
          if A = n₁ then ∃ n : M, μ = I.interpMon (n * emb ann) ∧
            I.evalConcept (.existsRole S C₁) d (I.interpMon n)
          else c₁ A d μ
        have hagr_n1 : ∀ A < n₁, c' A = c₁ A := fun A hA => by
          funext d μ; simp [c', Nat.ne_of_lt hA]
        have hagr_base : ∀ A < next, c' A = I.concept A := fun A hA =>
          (hagr_n1 A (lt_of_lt_of_le hA hle₁)).trans (hagr₁ A hA)
        have hbd₁ := normAxiom_concepts_lt_of_normalizeConcept next C₁ hC
        refine ⟨c', hagr_base, ?_⟩
        rw [AnnotatedInterp.models_iff]; intro q hq
        simp only [normalizeAxiom, NormTBox.toTBox_append, NormTBox.toTBox_cons,
          NormTBox.toTBox_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with hq | rfl | rfl
        · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨r, hr, rfl⟩
          exact (satisfies_update_ge I₁ c' n₁ hagr_n1 r.1.toAxiom (hbd₁.2 r hr) _).mpr
            (models_of_mem hmod₁ hr)
        · rw [NormAxiom.toAxiom_existsSub, AnnotatedInterp.satisfies_gci_iff]
          intro d n hc
          rw [AnnotatedInterp.evalConcept_existsRole_iff] at hc
          rcases hc with ⟨e, m₁, m₂, hmul, hr, hc⟩
          have hc' : I.evalConcept C₁ e (I.interpMon m₂) :=
            (heval₁ e _).mp ((evalConcept_update_ge I₁ c' n₁ hagr_n1 _ hbd₁.1 e _).mp hc)
          rw [AnnotatedInterp.evalRhs_name]
          simp only [c', n₁, ↓reduceIte]
          exact ⟨n, rfl, (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨e, m₁, m₂, hmul, hr, hc'⟩⟩
        · rw [NormAxiom.toAxiom_subExists, OptConcept.toExpr_some,
            AnnotatedInterp.satisfies_gci_iff]
          intro d n hn
          rw [AnnotatedInterp.evalConcept_name] at hn
          simp only [c', n₁, ↓reduceIte] at hn
          rcases hn with ⟨n₀, heq, hc⟩
          have hmul : n = n₀ * emb ann := I.interpMon_inj heq
          rw [hemb, mul_one, hmul]
          rw [AnnotatedInterp.satisfies_gci_iff] at hsat
          have hres := hsat d n₀ hc
          rw [AnnotatedInterp.evalRhs_existsSome_iff] at hres ⊢
          exact hres

private theorem normalizeTBoxFrom_extend {M : Type*} [Monoid M]
    {emb : Annotation → M} (hemb : emb none = 1) (T : AnnotatedTBox) :
    ∀ (I : AnnotatedInterp M) (next : ℕ),
      (∀ p ∈ T, ∀ A ∈ p.1.concepts, A < next) →
      I.Models emb T →
      ∃ c' : ℕ → I.dom → I.monDom → Prop,
        (∀ A < next, c' A = I.concept A) ∧
        ({ I with concept := c' } : AnnotatedInterp M).Models emb
          (normalizeTBoxFrom next T).1.toTBox := by
  induction T with
  | nil =>
    intro I next _ _
    refine ⟨I.concept, fun _ _ => rfl, ?_⟩
    rw [AnnotatedInterp.models_iff]; intro _ h; simp [normalizeTBoxFrom] at h
  | cons p rest ih =>
    intro I next hlt hmod
    have hp_lt : ∀ A ∈ p.1.concepts, A < next := hlt p List.mem_cons_self
    have hp_sat : I.Satisfies p.1 (emb p.2) :=
      (I.models_iff emb (p :: rest)).mp hmod p List.mem_cons_self
    obtain ⟨c₁, hagr₁, hmod₁⟩ := normalizeAxiom_extend hemb I next p hp_lt hp_sat
    let I₁ : AnnotatedInterp M := { I with concept := c₁ }
    let n₁ := (normalizeAxiom next p).2
    have hle₁ : next ≤ n₁ := normalizeAxiom_le_next next p
    have hrest_lt : ∀ q ∈ rest, ∀ A ∈ q.1.concepts, A < n₁ := fun q hq A hA =>
      lt_of_lt_of_le (hlt q (List.mem_cons_of_mem p hq) A hA) hle₁
    have hrest_mod : I₁.Models emb rest := by
      rw [AnnotatedInterp.models_iff]
      intro q hq
      exact (satisfies_update_ge I c₁ next hagr₁ q.1
        (hlt q (List.mem_cons_of_mem p hq)) (emb q.2)).mpr
        ((I.models_iff emb (p :: rest)).mp hmod q (List.mem_cons_of_mem p hq))
    obtain ⟨c₂, hagr₂, hmod₂⟩ := ih I₁ n₁ hrest_lt hrest_mod
    have hagr_base : ∀ A < next, c₂ A = I.concept A := fun A hA =>
      (hagr₂ A (lt_of_lt_of_le hA hle₁)).trans (hagr₁ A hA)
    have hbd₁ := normAxiom_concepts_lt_of_normalizeAxiom next p hp_lt
    refine ⟨c₂, hagr_base, ?_⟩
    rw [AnnotatedInterp.models_iff]; intro q hq
    simp only [normalizeTBoxFrom, NormTBox.toTBox_append, List.mem_append] at hq
    rcases hq with hq | hq
    · rcases NormTBox.mem_toTBox_iff.mp hq with ⟨r, hr, rfl⟩
      exact (satisfies_update_ge I₁ c₂ n₁ hagr₂ r.1.toAxiom (hbd₁ r hr) _).mpr
        (models_of_mem hmod₁ hr)
    · exact (AnnotatedInterp.models_iff _ _ _).mp hmod₂ _ hq

private theorem entails_normalizeTBox_iff_general {M : Type} [Monoid M]
    (emb : Annotation → M) (hemb : emb none = 1)
    (T : AnnotatedTBox) (A₀ B₀ : ℕ) (m : M) :
    (∀ I : AnnotatedInterp.{0, 0, 0} M,
      I.Models emb (normalizeTBox T A₀ B₀).toTBox →
        I.Satisfies (.gci (.name A₀) (.name B₀)) m) ↔
    (∀ I : AnnotatedInterp.{0, 0, 0} M,
      I.Models emb T → I.Satisfies (.gci (.name A₀) (.name B₀)) m) := by
  let bound := freshAbove (A₀ :: B₀ :: T.concepts)
  have hA₀ : A₀ < bound := lt_freshAbove List.mem_cons_self
  have hB₀ : B₀ < bound := lt_freshAbove (List.mem_cons_of_mem _ List.mem_cons_self)
  have hT : ∀ p ∈ T, ∀ A ∈ p.1.concepts, A < bound := fun p hp A hA =>
    lt_freshAbove (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨p, hp, hA⟩)))
  constructor
  · intro hnorm I hmod
    obtain ⟨c', hagr, hmod'⟩ := normalizeTBoxFrom_extend hemb T I bound hT hmod
    have hsat' := hnorm { I with concept := c' } hmod'
    exact (satisfies_update_ge I c' bound hagr (.gci (.name A₀) (.name B₀))
      (fun A hA => by
        simp only [Axiom.concepts, ConceptExpr.concepts, RhsExpr.concepts, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl <;> assumption) m).mp hsat'
  · intro horig I hmod
    exact horig I (normalizeTBoxFrom_sound hemb I bound T hmod)

/-- Normalization preserves commutative Trio provenance entailment for every subsumption query
`(A₀ ⊑ B₀, m)`. -/
theorem normEntails_normalizeTBox_iff (T : AnnotatedTBox) (A₀ B₀ : ℕ) (m : TrioMonomial) :
    NormEntails (normalizeTBox T A₀ B₀) (.gci (.name A₀) (.name B₀)) m ↔
      Entails T (.gci (.name A₀) (.name B₀)) m := by
  rw [normEntails_iff, entails_iff, entails_iff]
  exact entails_normalizeTBox_iff_general Annotation.toTrioMon rfl T A₀ B₀ ⟨m⟩

/-- Normalization preserves non-commutative left-absorbing provenance entailment for every
subsumption query `(A₀ ⊑ B₀, m)`. -/
theorem normEntailsLA_normalizeTBox_iff (T : AnnotatedTBox) (A₀ B₀ : ℕ) (m : LeftAbsorbMonomial) :
    NormEntailsLA (normalizeTBox T A₀ B₀) (.gci (.name A₀) (.name B₀)) m ↔
      EntailsLA T (.gci (.name A₀) (.name B₀)) m := by
  rw [normEntailsLA_iff, entailsLA_iff, entailsLA_iff]
  exact entails_normalizeTBox_iff_general Annotation.toLA rfl T A₀ B₀ m

end Papers.arxiv_2108_12774
