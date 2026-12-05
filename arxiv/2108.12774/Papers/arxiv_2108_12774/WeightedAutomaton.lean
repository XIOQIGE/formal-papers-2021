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

public import Papers.arxiv_2108_12774.ARA
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted Tree Automaton and ARA for Commutative $\mathcal{ELH}^r$ Provenance

This module formalizes Section 4 (`main.tex:906-1135`) of `arXiv:2108.12774`: the 5-ary weighted
tree automaton $\mathcal{A}_{A_0 \sqsubseteq B_0}$ (Table 1) and Theorems 1–3 (`thm:aut:prov`,
`thm:behaviour`, `thm:ARAcorrect`). Examples 1–2 and the Section 4 source-note counterexamples
live in `Papers/arxiv_2108_12774/Section4Examples.lean`.

## Main definitions

* `conceptsOf`, `rolesOf`, `varsOf`: finite concept, role, and variable vocabularies of a
  normalized $\mathcal{ELH}^r$ TBox `T` and query `(A₀, B₀)`.
* `CommState`: finite state space $Q \cup \{\Box\}$ over `(C, R)`.
* `Table1Rule`: the 10-rule transition relation of Table 1 (`main.tex:939-952`), parameterized by
  whether the symmetric Rule 8 partner `(A ⊑ C, B ⊓ A ⊑ C, ⊤ ⊑ B, □, □, □)` is included.
* `elhrWTA`: the repaired 5-ary weighted tree automaton $\mathcal{A}_{A_0 \sqsubseteq B_0}$ over
  the language semiring `Language ℕ`, plus `elhrWTALiteral` and `elhrWTAAsym` for source-note
  counterexamples.
* `commFixpointBound`, `elhrARA`: the polynomial-size layered ARA
  $\mathfrak{A}^{A_0 \sqsubseteq B_0}$ (`main.tex:1073-1082`).

## Main results

* `thm_aut_prov`: Theorem 1 (`main.tex:994-998`) — soundness and completeness of `elhrWTA` for
  commutative Trio-semiring $\mathcal{ELH}^r$ provenance via a canonical model construction.
* `thm_behaviour`: Theorem 2 (`main.tex:1028-1031`) — the behaviour of `elhrWTA` equals
  `⋃ n, wtIter n (commInitState T A₀ B₀)`.
* `thm_ARAcorrect`: Theorem 3 (`main.tex:1084-1087`) — exact provenance characterization via the
  polynomial-size ARA `elhrARA`, together with `elhrARA_size_poly`.
-/

public section

namespace Papers.arxiv_2108_12774

/-! ### Finite Vocabularies of Normalized $\mathcal{ELH}^r$ TBoxes -/

/-- Concept names occurring in an optional concept `OptConcept`. -/
@[expose] def optConceptNames : OptConcept → Finset ℕ
  | none => ∅
  | some A => {A}

@[simp] theorem optConceptNames_none : optConceptNames none = ∅ := rfl
@[simp] theorem optConceptNames_some (A : ℕ) : optConceptNames (some A) = {A} := rfl

/-- Concept names occurring in a normalized $\mathcal{ELH}^r$ axiom. -/
@[expose] def normAxiomConcepts : NormAxiom → Finset ℕ
  | .subConcept lhs rhs => optConceptNames lhs ∪ {rhs}
  | .andSub lhs₁ lhs₂ rhs => optConceptNames lhs₁ ∪ optConceptNames lhs₂ ∪ {rhs}
  | .existsSub _ filler rhs => optConceptNames filler ∪ {rhs}
  | .subExists lhs _ => optConceptNames lhs
  | .roleSub _ _ => ∅
  | .ranSub _ rhs => {rhs}

@[simp] theorem normAxiomConcepts_subConcept (l : OptConcept) (r : ℕ) :
    normAxiomConcepts (.subConcept l r) = optConceptNames l ∪ {r} := rfl
@[simp] theorem normAxiomConcepts_andSub (l₁ l₂ : OptConcept) (r : ℕ) :
    normAxiomConcepts (.andSub l₁ l₂ r) = optConceptNames l₁ ∪ optConceptNames l₂ ∪ {r} := rfl
@[simp] theorem normAxiomConcepts_existsSub (s : ℕ) (f : OptConcept) (r : ℕ) :
    normAxiomConcepts (.existsSub s f r) = optConceptNames f ∪ {r} := rfl
@[simp] theorem normAxiomConcepts_subExists (l : OptConcept) (s : ℕ) :
    normAxiomConcepts (.subExists l s) = optConceptNames l := rfl
@[simp] theorem normAxiomConcepts_roleSub (r s : ℕ) :
    normAxiomConcepts (.roleSub r s) = ∅ := rfl
@[simp] theorem normAxiomConcepts_ranSub (s r : ℕ) :
    normAxiomConcepts (.ranSub s r) = {r} := rfl

/-- Role names occurring in a normalized $\mathcal{ELH}^r$ axiom. -/
@[expose] def normAxiomRoles : NormAxiom → Finset ℕ
  | .subConcept _ _ => ∅
  | .andSub _ _ _ => ∅
  | .existsSub r _ _ => {r}
  | .subExists _ r => {r}
  | .roleSub r s => {r, s}
  | .ranSub r _ => {r}

@[simp] theorem normAxiomRoles_subConcept (l : OptConcept) (c : ℕ) :
    normAxiomRoles (.subConcept l c) = ∅ := rfl
@[simp] theorem normAxiomRoles_andSub (l₁ l₂ : OptConcept) (c : ℕ) :
    normAxiomRoles (.andSub l₁ l₂ c) = ∅ := rfl
@[simp] theorem normAxiomRoles_existsSub (r : ℕ) (f : OptConcept) (c : ℕ) :
    normAxiomRoles (.existsSub r f c) = {r} := rfl
@[simp] theorem normAxiomRoles_subExists (l : OptConcept) (r : ℕ) :
    normAxiomRoles (.subExists l r) = {r} := rfl
@[simp] theorem normAxiomRoles_roleSub (r s : ℕ) : normAxiomRoles (.roleSub r s) = {r, s} := rfl
@[simp] theorem normAxiomRoles_ranSub (r a : ℕ) : normAxiomRoles (.ranSub r a) = {r} := rfl

/-- Provenance variables occurring in an annotation. -/
@[expose] def annotationVars : Annotation → Finset ℕ
  | none => ∅
  | some v => {v}

@[simp] theorem annotationVars_none : annotationVars none = ∅ := rfl
@[simp] theorem annotationVars_some (v : ℕ) : annotationVars (some v) = {v} := rfl

/-- Finite set of concept names appearing in `T`, together with the query concepts `A₀` and `B₀`. -/
@[expose] def conceptsOf : NormTBox → ℕ → ℕ → Finset ℕ
  | [], A₀, B₀ => {A₀, B₀}
  | p :: rest, A₀, B₀ => normAxiomConcepts p.1 ∪ conceptsOf rest A₀ B₀

@[simp] theorem conceptsOf_nil (A₀ B₀ : ℕ) : conceptsOf [] A₀ B₀ = {A₀, B₀} := rfl
@[simp] theorem conceptsOf_cons (p : NormAxiom × Annotation) (rest : NormTBox) (A₀ B₀ : ℕ) :
    conceptsOf (p :: rest) A₀ B₀ = normAxiomConcepts p.1 ∪ conceptsOf rest A₀ B₀ := rfl

/-- Finite set of role names appearing in `T`. -/
@[expose] def rolesOf : NormTBox → Finset ℕ
  | [] => ∅
  | p :: rest => normAxiomRoles p.1 ∪ rolesOf rest

@[simp] theorem rolesOf_nil : rolesOf [] = ∅ := rfl
@[simp] theorem rolesOf_cons (p : NormAxiom × Annotation) (rest : NormTBox) :
    rolesOf (p :: rest) = normAxiomRoles p.1 ∪ rolesOf rest := rfl

/-- Finite set of provenance variables appearing in `T`. -/
@[expose] def varsOf : NormTBox → Finset ℕ
  | [] => ∅
  | p :: rest => annotationVars p.2 ∪ varsOf rest

theorem mem_conceptsOf_left (T : NormTBox) (A₀ B₀ : ℕ) : A₀ ∈ conceptsOf T A₀ B₀ := by
  induction T with
  | nil => simp [conceptsOf]
  | cons p rest ih => exact Finset.mem_union_right _ ih

theorem mem_conceptsOf_right (T : NormTBox) (A₀ B₀ : ℕ) : B₀ ∈ conceptsOf T A₀ B₀ := by
  induction T with
  | nil => simp [conceptsOf]
  | cons p rest ih => exact Finset.mem_union_right _ ih

theorem normAxiomConcepts_subset_conceptsOf {T : NormTBox} {A₀ B₀ : ℕ}
    {p : NormAxiom × Annotation} (hp : p ∈ T) :
    normAxiomConcepts p.1 ⊆ conceptsOf T A₀ B₀ := by
  induction T with
  | nil => cases hp
  | cons q rest ih =>
    simp only [conceptsOf]
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Finset.subset_union_left
    · exact (ih hrest).trans Finset.subset_union_right

theorem normAxiomRoles_subset_rolesOf {T : NormTBox} {p : NormAxiom × Annotation} (hp : p ∈ T) :
    normAxiomRoles p.1 ⊆ rolesOf T := by
  induction T with
  | nil => cases hp
  | cons q rest ih =>
    simp only [rolesOf]
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Finset.subset_union_left
    · exact (ih hrest).trans Finset.subset_union_right

theorem annotationVars_subset_varsOf {T : NormTBox} {p : NormAxiom × Annotation} (hp : p ∈ T) :
    annotationVars p.2 ⊆ varsOf T := by
  induction T with
  | nil => cases hp
  | cons q rest ih =>
    simp only [varsOf]
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Finset.subset_union_left
    · exact (ih hrest).trans Finset.subset_union_right

theorem card_optConceptNames_le (X : OptConcept) : (optConceptNames X).card ≤ 1 := by
  cases X <;> simp [optConceptNames]

theorem card_normAxiomConcepts_le (ax : NormAxiom) : (normAxiomConcepts ax).card ≤ 3 := by
  cases ax with
  | subConcept l r =>
    have h1 := Finset.card_union_le (optConceptNames l) {r}
    have h2 := card_optConceptNames_le l
    simp only [normAxiomConcepts, Finset.card_singleton] at *
    omega
  | andSub l₁ l₂ r =>
    have h1 := Finset.card_union_le (optConceptNames l₁ ∪ optConceptNames l₂) {r}
    have h2 := Finset.card_union_le (optConceptNames l₁) (optConceptNames l₂)
    have h3 := card_optConceptNames_le l₁
    have h4 := card_optConceptNames_le l₂
    simp only [normAxiomConcepts, Finset.card_singleton] at *
    omega
  | existsSub _ f r =>
    have h1 := Finset.card_union_le (optConceptNames f) {r}
    have h2 := card_optConceptNames_le f
    simp only [normAxiomConcepts, Finset.card_singleton] at *
    omega
  | subExists l _ =>
    have h2 := card_optConceptNames_le l
    simp only [normAxiomConcepts] at *
    omega
  | roleSub _ _ => simp [normAxiomConcepts]
  | ranSub _ _ => simp [normAxiomConcepts]

theorem card_normAxiomRoles_le (ax : NormAxiom) : (normAxiomRoles ax).card ≤ 2 := by
  cases ax with
  | subConcept _ _ => simp [normAxiomRoles]
  | andSub _ _ _ => simp [normAxiomRoles]
  | existsSub _ _ _ => simp [normAxiomRoles]
  | subExists _ _ => simp [normAxiomRoles]
  | roleSub r s =>
    simpa [normAxiomRoles] using Finset.card_le_two (a := r) (b := s)
  | ranSub _ _ => simp [normAxiomRoles]

theorem card_conceptsOf_le (T : NormTBox) (A₀ B₀ : ℕ) :
    (conceptsOf T A₀ B₀).card ≤ 3 * T.length + 2 := by
  induction T with
  | nil =>
    have h := Finset.card_le_two (a := A₀) (b := B₀)
    simpa [conceptsOf] using h
  | cons p rest ih =>
    simp only [conceptsOf, List.length_cons]
    have h1 := Finset.card_union_le (normAxiomConcepts p.1) (conceptsOf rest A₀ B₀)
    have h2 := card_normAxiomConcepts_le p.1
    omega

theorem card_rolesOf_le (T : NormTBox) : (rolesOf T).card ≤ 2 * T.length := by
  induction T with
  | nil => simp [rolesOf]
  | cons p rest ih =>
    simp only [rolesOf, List.length_cons]
    have h1 := Finset.card_union_le (normAxiomRoles p.1) (rolesOf rest)
    have h2 := card_normAxiomRoles_le p.1
    omega

theorem card_varsOf_le (T : NormTBox) : (varsOf T).card ≤ T.length := by
  induction T with
  | nil => simp [varsOf]
  | cons p rest ih =>
    simp only [varsOf, List.length_cons]
    have h1 := Finset.card_union_le (annotationVars p.2) (varsOf rest)
    have h2 : (annotationVars p.2).card ≤ 1 := by
      cases p.2 <;> simp [annotationVars]
    omega

/-! ### Finite State Space $Q \cup \{\Box\}$ and Table 1 Transitions -/

/-- The finite state space $Q \cup \{\Box\}$ of $\mathcal{A}_{A_0 \sqsubseteq B_0}$ over concept
vocabulary `C` and role vocabulary `R` (`main.tex:924-927`). -/
inductive CommState (C R : Finset ℕ) where
  | box : CommState C R
  | subConcept (lhs rhs : Option C) : CommState C R
  | andSub (lhs₁ lhs₂ : Option C) (rhs : C) : CommState C R
  | existsSub (role : R) (filler : Option C) (rhs : C) : CommState C R
  | subExists (lhs : Option C) (role : R) : CommState C R
  | roleSub (sub sup : R) : CommState C R
  | ranSub (role : R) (rhs : C) : CommState C R
  deriving DecidableEq

/-- Flat sum-of-products encoding of `CommState C R` yielding `Fintype` and exact cardinality. -/
abbrev CommStateRepr (C R : Finset ℕ) :=
  Unit ⊕
  (Option C × Option C) ⊕
  (Option C × Option C × C) ⊕
  (R × Option C × C) ⊕
  (Option C × R) ⊕
  (R × R) ⊕
  (R × C)

/-- Equivalence between `CommState C R` and `CommStateRepr C R`. -/
def commStateEquiv (C R : Finset ℕ) : CommState C R ≃ CommStateRepr C R where
  toFun
    | .box => Sum.inl ()
    | .subConcept l r => Sum.inr (Sum.inl (l, r))
    | .andSub l₁ l₂ r => Sum.inr (Sum.inr (Sum.inl (l₁, l₂, r)))
    | .existsSub r f c => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, f, c))))
    | .subExists l r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, r)))))
    | .roleSub r s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, s))))))
    | .ranSub r c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, c))))))
  invFun
    | Sum.inl () => .box
    | Sum.inr (Sum.inl (l, r)) => .subConcept l r
    | Sum.inr (Sum.inr (Sum.inl (l₁, l₂, r))) => .andSub l₁ l₂ r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, f, c)))) => .existsSub r f c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, r))))) => .subExists l r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, s)))))) => .roleSub r s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, c)))))) => .ranSub r c
  left_inv q := by cases q <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance {C R : Finset ℕ} : Fintype (CommState C R) :=
  Fintype.ofEquiv (CommStateRepr C R) (commStateEquiv C R).symm

/-- Exact cardinality formula for `CommState C R`. -/
theorem card_commState (C R : Finset ℕ) :
    Fintype.card (CommState C R) =
      1 + (C.card + 1) * (C.card + 1) +
        (C.card + 1) * ((C.card + 1) * C.card) +
        R.card * ((C.card + 1) * C.card) +
        (C.card + 1) * R.card +
        R.card * R.card +
        R.card * C.card := by
  rw [Fintype.card_congr (commStateEquiv C R)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
    Fintype.card_unique]
  omega

/-- Coarse cubic upper bound on `|CommState C R|` in terms of `|C| + |R| + 1`. -/
theorem card_commState_le (C R : Finset ℕ) :
    Fintype.card (CommState C R) ≤ (C.card + R.card + 1) ^ 3 + 1 := by
  rw [card_commState]
  set c := C.card
  set r := R.card
  have hexp : (c + r + 1) ^ 3 =
      c * c * c + 3 * c * c * r + 3 * c * r * r + r * r * r +
      3 * c * c + 6 * c * r + 3 * r * r + 3 * c + 3 * r + 1 := by
    ring
  have h1 : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
  have h2 : (c + 1) * ((c + 1) * c) = c * c * c + 2 * c * c + c := by ring
  have h3 : r * ((c + 1) * c) = c * c * r + c * r := by ring
  have h4 : (c + 1) * r = c * r + r := by ring
  rw [hexp, h1, h2, h3, h4]
  nlinarith

/-- Forgetful projection from `Option C` to `OptConcept`. -/
@[expose] def optSubToConcept {C : Finset ℕ} : Option C → OptConcept
  | none => none
  | some A => some A.val

@[simp] theorem optSubToConcept_none {C : Finset ℕ} :
    optSubToConcept (none : Option C) = none := rfl
@[simp] theorem optSubToConcept_some {C : Finset ℕ} (A : C) :
    optSubToConcept (some A) = some A.val := rfl

/-- Project a `CommState C R` back to `Option NormAxiom` (`none` for `.box` and `X ⊑ ⊤`). -/
@[expose] def CommState.toNormAxiom? {C R : Finset ℕ} : CommState C R → Option NormAxiom
  | .box => none
  | .subConcept _ none => none
  | .subConcept lhs (some rhs) => some (.subConcept (optSubToConcept lhs) rhs.val)
  | .andSub l₁ l₂ rhs => some (.andSub (optSubToConcept l₁) (optSubToConcept l₂) rhs.val)
  | .existsSub r f rhs => some (.existsSub r.val (optSubToConcept f) rhs.val)
  | .subExists l r => some (.subExists (optSubToConcept l) r.val)
  | .roleSub r s => some (.roleSub r.val s.val)
  | .ranSub r a => some (.ranSub r.val a.val)

@[simp] theorem CommState.toNormAxiom?_box {C R : Finset ℕ} :
    (CommState.box : CommState C R).toNormAxiom? = none := rfl
@[simp] theorem CommState.toNormAxiom?_subConcept_none {C R : Finset ℕ} (l : Option C) :
    (CommState.subConcept l none : CommState C R).toNormAxiom? = none := rfl
@[simp] theorem CommState.toNormAxiom?_subConcept_some {C R : Finset ℕ} (l : Option C) (r : C) :
    (CommState.subConcept l (some r) : CommState C R).toNormAxiom? =
      some (.subConcept (optSubToConcept l) r.val) := rfl
@[simp] theorem CommState.toNormAxiom?_andSub {C R : Finset ℕ} (l₁ l₂ : Option C) (r : C) :
    (CommState.andSub l₁ l₂ r : CommState C R).toNormAxiom? =
      some (.andSub (optSubToConcept l₁) (optSubToConcept l₂) r.val) := rfl
@[simp] theorem CommState.toNormAxiom?_existsSub {C R : Finset ℕ} (s : R) (f : Option C) (r : C) :
    (CommState.existsSub s f r : CommState C R).toNormAxiom? =
      some (.existsSub s.val (optSubToConcept f) r.val) := rfl
@[simp] theorem CommState.toNormAxiom?_subExists {C R : Finset ℕ} (l : Option C) (s : R) :
    (CommState.subExists l s : CommState C R).toNormAxiom? =
      some (.subExists (optSubToConcept l) s.val) := rfl
@[simp] theorem CommState.toNormAxiom?_roleSub {C R : Finset ℕ} (r s : R) :
    (CommState.roleSub r s : CommState C R).toNormAxiom? = some (.roleSub r.val s.val) := rfl
@[simp] theorem CommState.toNormAxiom?_ranSub {C R : Finset ℕ} (r : R) (a : C) :
    (CommState.ranSub r a : CommState C R).toNormAxiom? = some (.ranSub r.val a.val) := rfl

/-- Helper lifting an optional concept whose name lies in `C` to `Option C`. -/
@[expose] def liftOptConcept {C : Finset ℕ} :
    (X : OptConcept) → optConceptNames X ⊆ C → Option C
  | none, _ => none
  | some A, h => some ⟨A, h (by simp [optConceptNames])⟩

theorem optSubToConcept_liftOptConcept {C : Finset ℕ} (X : OptConcept)
    (h : optConceptNames X ⊆ C) :
    optSubToConcept (liftOptConcept X h) = X := by
  cases X <;> rfl

/-- The 10-rule transition relation of Table 1 (`main.tex:939-952`). When `symm8 = true`, Rule 8
is symmetrized to include `(A ⊑ C, B ⊓ A ⊑ C, ⊤ ⊑ B, □, □, □)`. -/
inductive Table1Rule {C R : Finset ℕ} (symm8 : Bool) :
    CommState C R → (Fin 5 → CommState C R) → Prop where
  | r1 (r₁ r₂ r₃ : R) :
      Table1Rule symm8 (.roleSub r₁ r₃)
        ![.roleSub r₁ r₂, .roleSub r₂ r₃, .box, .box, .box]
  | r2 (r s : R) (a : C) :
      Table1Rule symm8 (.ranSub r a)
        ![.roleSub r s, .ranSub s a, .box, .box, .box]
  | r3 (a : Option C) (r s : R) :
      Table1Rule symm8 (.subExists a s)
        ![.subExists a r, .roleSub r s, .box, .box, .box]
  | r4 (a b c : Option C) :
      Table1Rule symm8 (.subConcept a c)
        ![.subConcept a b, .subConcept b c, .box, .box, .box]
  | r5 (a b : Option C) (r : R) :
      Table1Rule symm8 (.subExists a r)
        ![.subConcept a b, .subExists b r, .box, .box, .box]
  | r6 (a b₁ b₂ : Option C) (c : C) :
      Table1Rule symm8 (.subConcept a (some c))
        ![.subConcept a b₁, .subConcept a b₂, .andSub b₁ b₂ c, .box, .box]
  | r7 (r : R) (b₁ b₂ : C) (c₁ c₂ : Option C) (c : C) :
      Table1Rule symm8 (.ranSub r c)
        ![.ranSub r b₁, .ranSub r b₂, .subConcept (some b₁) c₁,
          .subConcept (some b₂) c₂, .andSub c₁ c₂ c]
  | r8l (a b : Option C) (c : C) :
      Table1Rule symm8 (.subConcept a (some c))
        ![.andSub a b c, .subConcept none b, .box, .box, .box]
  | r8r (h : symm8 = true) (a b : Option C) (c : C) :
      Table1Rule symm8 (.subConcept a (some c))
        ![.andSub b a c, .subConcept none b, .box, .box, .box]
  | r9 (a : Option C) (s r : R) (b : C) (c : Option C) (d : C) :
      Table1Rule symm8 (.subConcept a (some d))
        ![.subExists a s, .ranSub s b, .subConcept (some b) c,
          .roleSub s r, .existsSub r c d]
  | r10 (a b : Option C) (r : R) (c : C) :
      Table1Rule symm8 (.subConcept a (some c))
        ![.subExists a r, .subConcept none b, .existsSub r b c, .box, .box]

/-- Repaired tautology exit states (`X ⊑ X`, `R ⊑ R`, `□`), excluding unsound `A ⊑ ⊤`. -/
@[expose] def IsTautState {C R : Finset ℕ} : CommState C R → Prop
  | .box => True
  | .subConcept lhs rhs => lhs = rhs
  | .roleSub r s => r = s
  | _ => False

/-- Literal `main.tex:930` tautology exit states, additionally assigning `{ε}` to `A ⊑ ⊤`. -/
@[expose] def IsTautStateLiteral {C R : Finset ℕ} : CommState C R → Prop
  | .box => True
  | .subConcept lhs rhs => lhs = rhs ∨ rhs = none
  | .roleSub r s => r = s
  | _ => False

theorem isTautStateLiteral_subConcept_iff {C R : Finset ℕ} (lhs rhs : Option C) :
    IsTautStateLiteral (CommState.subConcept lhs rhs : CommState C R) ↔
      lhs = rhs ∨ rhs = none := Iff.rfl

/-- Initial state `A₀ ⊑ B₀` inside `CommState (conceptsOf T A₀ B₀) (rolesOf T)`. -/
@[expose] def commInitState (T : NormTBox) (A₀ B₀ : ℕ) :
    CommState (conceptsOf T A₀ B₀) (rolesOf T) :=
  .subConcept (some ⟨A₀, mem_conceptsOf_left T A₀ B₀⟩)
    (some ⟨B₀, mem_conceptsOf_right T A₀ B₀⟩)

/-- Exit weight language for a state `q` given TBox `T` and tautology predicate `isTaut`. -/
@[expose] def elhrExitWith (T : NormTBox) {C R : Finset ℕ}
    (isTaut : CommState C R → Prop) (q : CommState C R) : Language ℕ :=
  { w | (∃ ax ann, (ax, ann) ∈ T ∧ q.toNormAxiom? = some ax ∧ w = ann.toWord) ∨
        (w = [] ∧ isTaut q) }

/-- Parameterized 5-ary weighted tree automaton over `Language ℕ` for Table 1
(`main.tex:924-953`). -/
@[expose] def elhrWTAWith (T : NormTBox) (A₀ B₀ : ℕ) (symm8 : Bool)
    (isTaut : CommState (conceptsOf T A₀ B₀) (rolesOf T) → Prop) :
    WTA (CommState (conceptsOf T A₀ B₀) (rolesOf T)) (Language ℕ) 5 where
  trans q cs := { w | w = [] ∧ Table1Rule symm8 q cs }
  initial := {commInitState T A₀ B₀}
  exit := elhrExitWith T isTaut

/-- Repaired 5-ary weighted tree automaton $\mathcal{A}_{A_0 \sqsubseteq B_0}$ (Table 1 with
symmetric Rule 8 and sound tautology exit weights `X ⊑ X`, `R ⊑ R`, `□`). -/
@[expose] def elhrWTA (T : NormTBox) (A₀ B₀ : ℕ) :
    WTA (CommState (conceptsOf T A₀ B₀) (rolesOf T)) (Language ℕ) 5 :=
  elhrWTAWith T A₀ B₀ true IsTautState

/-- Literal `main.tex:930` automaton including the unsound exit weight `f(A ⊑ ⊤) = {ε}`. -/
@[expose] def elhrWTALiteral (T : NormTBox) (A₀ B₀ : ℕ) :
    WTA (CommState (conceptsOf T A₀ B₀) (rolesOf T)) (Language ℕ) 5 :=
  elhrWTAWith T A₀ B₀ false IsTautStateLiteral

/-- Variant with sound exit weights but literal asymmetric Rule 8 (`main.tex:948`). -/
@[expose] def elhrWTAAsym (T : NormTBox) (A₀ B₀ : ℕ) :
    WTA (CommState (conceptsOf T A₀ B₀) (rolesOf T)) (Language ℕ) 5 :=
  elhrWTAWith T A₀ B₀ false IsTautState

theorem elhrWTAWith_trans_eps (T : NormTBox) (A₀ B₀ : ℕ) (symm8 : Bool)
    (isTaut : CommState (conceptsOf T A₀ B₀) (rolesOf T) → Prop)
    (q : CommState (conceptsOf T A₀ B₀) (rolesOf T))
    (cs : Fin 5 → CommState (conceptsOf T A₀ B₀) (rolesOf T)) (w : List ℕ)
    (hw : w ∈ (elhrWTAWith T A₀ B₀ symm8 isTaut).trans q cs) : w = [] :=
  hw.1

theorem elhrWTAWith_exit_len (T : NormTBox) (A₀ B₀ : ℕ) (symm8 : Bool)
    (isTaut : CommState (conceptsOf T A₀ B₀) (rolesOf T) → Prop)
    (q : CommState (conceptsOf T A₀ B₀) (rolesOf T)) (w : List ℕ)
    (hw : w ∈ (elhrWTAWith T A₀ B₀ symm8 isTaut).exit q) : w.length ≤ 1 := by
  rcases hw with ⟨_, ann, _, _, rfl⟩ | ⟨rfl, _⟩
  · cases ann <;> simp
  · simp

theorem elhrWTAWith_exit_vars (T : NormTBox) (A₀ B₀ : ℕ) (symm8 : Bool)
    (isTaut : CommState (conceptsOf T A₀ B₀) (rolesOf T) → Prop)
    (q : CommState (conceptsOf T A₀ B₀) (rolesOf T)) (w : List ℕ)
    (hw : w ∈ (elhrWTAWith T A₀ B₀ symm8 isTaut).exit q) (a : ℕ) (ha : a ∈ w) :
    a ∈ varsOf T := by
  rcases hw with ⟨_, ann, hmem, _, rfl⟩ | ⟨rfl, _⟩
  · cases ann with
    | none => simp at ha
    | some v =>
      simp only [Annotation.toWord_some, List.mem_singleton] at ha
      subst ha
      exact annotationVars_subset_varsOf hmem (by simp [annotationVars])
  · cases ha

/-! ### Soundness of `elhrWTA` (Theorem 1, Forward Direction) -/

/-- Semantic soundness invariant for each state `q` of `elhrWTA T A₀ B₀` in a Trio model `I`. -/
def CommState.Sound {C R : Finset ℕ} (I : AnnotatedInterp TrioMon)
    (q : CommState C R) (w : TrioMon) : Prop :=
  match q with
  | .box => w = 1
  | .subConcept lhs rhs =>
      ∀ d : I.dom, ∀ n : TrioMon,
        I.evalConcept (optSubToConcept lhs).toExpr d (I.interpMon n) →
        I.evalConcept (optSubToConcept rhs).toExpr d (I.interpMon (n * w))
  | .andSub l₁ l₂ rhs =>
      I.Satisfies (.gci (.and (optSubToConcept l₁).toExpr (optSubToConcept l₂).toExpr)
        (.name rhs.val)) w
  | .existsSub r f rhs =>
      I.Satisfies (.gci (.existsRole r.val (optSubToConcept f).toExpr) (.name rhs.val)) w
  | .subExists lhs r =>
      I.Satisfies (.gci (optSubToConcept lhs).toExpr (.existsSome r.val)) w
  | .roleSub r s =>
      I.Satisfies (.ri r.val s.val) w
  | .ranSub r a =>
      I.Satisfies (.rr r.val a.val) w

private theorem commState_sound_exit {T : NormTBox} {A₀ B₀ : ℕ}
    {I : AnnotatedInterp TrioMon} (hI : I.Models Annotation.toTrioMon T.toTBox)
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {w : List ℕ}
    (hw : w ∈ (elhrWTA T A₀ B₀).exit q) :
    CommState.Sound I q (toTrioMon w) := by
  rw [I.models_iff] at hI
  rcases hw with ⟨ax, ann, hmem, hto, rfl⟩ | ⟨rfl, htaut⟩
  · have hsat : I.Satisfies ax.toAxiom ann.toTrioMon :=
      hI (ax.toAxiom, ann) (List.mem_map.mpr ⟨(ax, ann), hmem, rfl⟩)
    cases q with
    | box => simp [CommState.toNormAxiom?] at hto
    | subConcept lhs rhs =>
      cases rhs with
      | none => simp [CommState.toNormAxiom?] at hto
      | some c =>
        simp only [CommState.toNormAxiom?, Option.some.injEq] at hto
        subst hto
        intro d n hdn
        exact (I.evalConcept_name _ _ _).mpr
          ((I.evalRhs_name _ _ _).mp ((I.satisfies_gci_iff _ _ _).mp hsat d n hdn))
    | andSub l₁ l₂ c =>
      simp only [CommState.toNormAxiom?, Option.some.injEq] at hto; subst hto; exact hsat
    | existsSub r f c =>
      simp only [CommState.toNormAxiom?, Option.some.injEq] at hto; subst hto; exact hsat
    | subExists l r =>
      simp only [CommState.toNormAxiom?, Option.some.injEq] at hto; subst hto; exact hsat
    | roleSub r s =>
      simp only [CommState.toNormAxiom?, Option.some.injEq] at hto; subst hto; exact hsat
    | ranSub r a =>
      simp only [CommState.toNormAxiom?, Option.some.injEq] at hto; subst hto; exact hsat
  · cases q with
    | box => rfl
    | subConcept lhs rhs =>
      simp only [IsTautState] at htaut
      subst htaut
      intro d n hdn
      simpa using hdn
    | roleSub r s =>
      simp only [IsTautState] at htaut
      subst htaut
      rw [CommState.Sound, I.satisfies_ri_iff]
      intro d e n hde
      simpa using hde
    | andSub _ _ _ => cases htaut
    | existsSub _ _ _ => cases htaut
    | subExists _ _ => cases htaut
    | ranSub _ _ => cases htaut

private theorem commState_sound_rule {C R : Finset ℕ} {I : AnnotatedInterp TrioMon}
    {q : CommState C R} {cs : Fin 5 → CommState C R} (hrule : Table1Rule true q cs)
    {ms : Fin 5 → TrioMon} (hch : ∀ i : Fin 5, CommState.Sound I (cs i) (ms i)) :
    CommState.Sound I q (ms 0 * (ms 1 * (ms 2 * (ms 3 * ms 4)))) := by
  have hbox : ∀ i, cs i = .box → ms i = 1 := fun i hi => by
    have := hch i; rw [hi] at this; exact this
  cases hrule with
  | r1 r₁ r₂ r₃ =>
    have h0 := (I.satisfies_ri_iff _ _ _).mp (hch 0)
    have h1 := (I.satisfies_ri_iff _ _ _).mp (hch 1)
    have h2 : ms 2 = 1 := hbox 2 rfl
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    rw [CommState.Sound, I.satisfies_ri_iff]
    intro d e n hde
    rw [← mul_assoc]
    exact h1 d e (n * ms 0) (h0 d e n hde)
  | r2 r s a =>
    have h0 := (I.satisfies_ri_iff _ _ _).mp (hch 0)
    have h1 := (I.satisfies_rr_iff _ _ _).mp (hch 1)
    have h2 : ms 2 = 1 := hbox 2 rfl
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    rw [CommState.Sound, I.satisfies_rr_iff]
    intro e n he
    rw [I.evalRan_iff] at he
    rcases he with ⟨d, hde⟩
    rw [← mul_assoc]
    exact h1 e (n * ms 0) ((I.evalRan_iff _ _ _).mpr ⟨d, h0 d e n hde⟩)
  | r3 a r s =>
    have h0 := (I.satisfies_gci_iff _ _ _).mp (hch 0)
    have h1 := (I.satisfies_ri_iff _ _ _).mp (hch 1)
    have h2 : ms 2 = 1 := hbox 2 rfl
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    rw [CommState.Sound, I.satisfies_gci_iff]
    intro d n hd
    rcases (I.evalRhs_existsSome_iff _ _ _).mp (h0 d n hd) with ⟨e, hde⟩
    rw [← mul_assoc]
    exact (I.evalRhs_existsSome_iff _ _ _).mpr ⟨e, h1 d e (n * ms 0) hde⟩
  | r4 a b c =>
    have h0 := hch 0
    have h1 := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    intro d n hd
    rw [← mul_assoc]
    exact h1 d (n * ms 0) (h0 d n hd)
  | r5 a b r =>
    have h0 := hch 0
    have h1 := (I.satisfies_gci_iff _ _ _).mp (hch 1)
    have h2 : ms 2 = 1 := hbox 2 rfl
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    rw [CommState.Sound, I.satisfies_gci_iff]
    intro d n hd
    rw [← mul_assoc]
    exact h1 d (n * ms 0) (h0 d n hd)
  | r6 a b₁ b₂ c =>
    have h0 := hch 0
    have h1 := hch 1
    have h2 := (I.satisfies_gci_iff _ _ _).mp (hch 2)
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h3, h4, mul_one, mul_one]
    intro d n hd
    have hAnd : I.evalConcept (.and (optSubToConcept b₁).toExpr (optSubToConcept b₂).toExpr) d
        (I.interpMon ((n * ms 0) * (n * ms 1))) :=
      (I.evalConcept_and_iff _ _ _ _).mpr ⟨n * ms 0, n * ms 1, rfl, h0 d n hd, h1 d n hd⟩
    have hc := h2 d ((n * ms 0) * (n * ms 1)) hAnd
    have hEq : (n * ms 0) * (n * ms 1) * ms 2 = n * (ms 0 * (ms 1 * ms 2)) := by
      calc
        (n * ms 0) * (n * ms 1) * ms 2
            = (n * n) * (ms 0 * (ms 1 * ms 2)) := by ac_rfl
        _ = n * (ms 0 * (ms 1 * ms 2)) := by rw [TrioMon.mul_self]
    rw [hEq] at hc
    exact (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp hc)
  | r7 r b₁ b₂ c₁ c₂ c =>
    have h0 := (I.satisfies_rr_iff _ _ _).mp (hch 0)
    have h1 := (I.satisfies_rr_iff _ _ _).mp (hch 1)
    have h2 := hch 2
    have h3 := hch 3
    have h4 := (I.satisfies_gci_iff _ _ _).mp (hch 4)
    rw [CommState.Sound, I.satisfies_rr_iff]
    intro e n he
    have hb1 : I.evalConcept (.name b₁.val) e (I.interpMon (n * ms 0)) :=
      (I.evalConcept_name _ _ _).mpr (h0 e n he)
    have hb2 : I.evalConcept (.name b₂.val) e (I.interpMon (n * ms 1)) :=
      (I.evalConcept_name _ _ _).mpr (h1 e n he)
    have hc1 := h2 e (n * ms 0) hb1
    have hc2 := h3 e (n * ms 1) hb2
    have hAnd : I.evalConcept (.and (optSubToConcept c₁).toExpr (optSubToConcept c₂).toExpr) e
        (I.interpMon ((n * ms 0 * ms 2) * (n * ms 1 * ms 3))) :=
      (I.evalConcept_and_iff _ _ _ _).mpr ⟨n * ms 0 * ms 2, n * ms 1 * ms 3, rfl, hc1, hc2⟩
    have hc := h4 e _ hAnd
    have hEq : (n * ms 0 * ms 2) * (n * ms 1 * ms 3) * ms 4 =
        n * (ms 0 * (ms 1 * (ms 2 * (ms 3 * ms 4)))) := by
      calc
        (n * ms 0 * ms 2) * (n * ms 1 * ms 3) * ms 4
            = (n * n) * (ms 0 * (ms 1 * (ms 2 * (ms 3 * ms 4)))) := by ac_rfl
        _ = n * (ms 0 * (ms 1 * (ms 2 * (ms 3 * ms 4)))) := by rw [TrioMon.mul_self]
    rw [hEq] at hc
    exact (I.evalRhs_name _ _ _).mp hc
  | r8l a b c =>
    have h0 := (I.satisfies_gci_iff _ _ _).mp (hch 0)
    have h1 := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    intro d n hd
    have htop : I.evalConcept .top d (I.interpMon 1) := (I.evalConcept_top _ _).mpr rfl
    have hb := h1 d 1 htop
    rw [one_mul] at hb
    have hAnd : I.evalConcept (.and (optSubToConcept a).toExpr (optSubToConcept b).toExpr) d
        (I.interpMon (n * ms 1)) :=
      (I.evalConcept_and_iff _ _ _ _).mpr ⟨n, ms 1, rfl, hd, hb⟩
    have hc := h0 d (n * ms 1) hAnd
    have hEq : n * ms 1 * ms 0 = n * (ms 0 * ms 1) := by ac_rfl
    rw [hEq] at hc
    exact (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp hc)
  | r8r _ a b c =>
    have h0 := (I.satisfies_gci_iff _ _ _).mp (hch 0)
    have h1 := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    intro d n hd
    have htop : I.evalConcept .top d (I.interpMon 1) := (I.evalConcept_top _ _).mpr rfl
    have hb := h1 d 1 htop
    rw [one_mul] at hb
    have hAnd : I.evalConcept (.and (optSubToConcept b).toExpr (optSubToConcept a).toExpr) d
        (I.interpMon (ms 1 * n)) :=
      (I.evalConcept_and_iff _ _ _ _).mpr ⟨ms 1, n, rfl, hb, hd⟩
    have hc := h0 d (ms 1 * n) hAnd
    have hEq : ms 1 * n * ms 0 = n * (ms 0 * ms 1) := by ac_rfl
    rw [hEq] at hc
    exact (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp hc)
  | r9 a s r b c d =>
    have h0 := (I.satisfies_gci_iff _ _ _).mp (hch 0)
    have h1 := (I.satisfies_rr_iff _ _ _).mp (hch 1)
    have h2 := hch 2
    have h3 := (I.satisfies_ri_iff _ _ _).mp (hch 3)
    have h4 := (I.satisfies_gci_iff _ _ _).mp (hch 4)
    intro x n hx
    rcases (I.evalRhs_existsSome_iff _ _ _).mp (h0 x n hx) with ⟨y, hxy⟩
    have hxyR := h3 x y (n * ms 0) hxy
    have hyB : I.evalConcept (.name b.val) y (I.interpMon (n * ms 0 * ms 1)) :=
      (I.evalConcept_name _ _ _).mpr (h1 y (n * ms 0) ((I.evalRan_iff _ _ _).mpr ⟨x, hxy⟩))
    have hyC := h2 y (n * ms 0 * ms 1) hyB
    have hEx : I.evalConcept (.existsRole r.val (optSubToConcept c).toExpr) x
        (I.interpMon ((n * ms 0 * ms 3) * (n * ms 0 * ms 1 * ms 2))) :=
      (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨y, _, _, rfl, hxyR, hyC⟩
    have hD := h4 x _ hEx
    have hEq : (n * ms 0 * ms 3) * (n * ms 0 * ms 1 * ms 2) * ms 4 =
        n * (ms 0 * (ms 1 * (ms 2 * (ms 3 * ms 4)))) := by
      calc
        (n * ms 0 * ms 3) * (n * ms 0 * ms 1 * ms 2) * ms 4
            = (n * n) * (ms 0 * ms 0) * (ms 1 * (ms 2 * (ms 3 * ms 4))) := by ac_rfl
        _ = n * (ms 0 * (ms 1 * (ms 2 * (ms 3 * ms 4)))) := by
            rw [TrioMon.mul_self, TrioMon.mul_self, mul_assoc]
    rw [hEq] at hD
    exact (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp hD)
  | r10 a b r c =>
    have h0 := (I.satisfies_gci_iff _ _ _).mp (hch 0)
    have h1 := hch 1
    have h2 := (I.satisfies_gci_iff _ _ _).mp (hch 2)
    have h3 : ms 3 = 1 := hbox 3 rfl
    have h4 : ms 4 = 1 := hbox 4 rfl
    rw [h3, h4, mul_one, mul_one]
    intro x n hx
    rcases (I.evalRhs_existsSome_iff _ _ _).mp (h0 x n hx) with ⟨y, hxy⟩
    have htop : I.evalConcept .top y (I.interpMon 1) := (I.evalConcept_top _ _).mpr rfl
    have hyB := h1 y 1 htop
    rw [one_mul] at hyB
    have hEx : I.evalConcept (.existsRole r.val (optSubToConcept b).toExpr) x
        (I.interpMon ((n * ms 0) * ms 1)) :=
      (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨y, n * ms 0, ms 1, rfl, hxy, hyB⟩
    have hC := h2 x _ hEx
    have hEq : n * ms 0 * ms 1 * ms 2 = n * (ms 0 * (ms 1 * ms 2)) := by ac_rfl
    rw [hEq] at hC
    exact (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp hC)

/-- Soundness of every run of `elhrWTA T A₀ B₀` in any commutative Trio model `I` of `T`. -/
theorem elhrWTA_run_sound {T : NormTBox} {A₀ B₀ : ℕ}
    {I : AnnotatedInterp TrioMon} (hI : I.Models Annotation.toTrioMon T.toTBox)
    (ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5)
    {w : List ℕ} (hw : w ∈ (elhrWTA T A₀ B₀).runWeight ρ) :
    CommState.Sound I ρ.root (toTrioMon w) := by
  induction ρ generalizing w with
  | leaf q => exact commState_sound_exit hI hw
  | node q ch ih =>
    simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    rcases hu with ⟨rfl, hrule⟩
    rw [List.nil_append]
    rw [mem_finProd_language] at hv
    rcases hv with ⟨ws, hws, rfl⟩
    have hrep : toTrioMon (((List.finRange 5).map ws).flatten) =
        toTrioMon (ws 0) * (toTrioMon (ws 1) * (toTrioMon (ws 2) *
          (toTrioMon (ws 3) * toTrioMon (ws 4)))) := by
      have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
      rw [hfr]
      simp [toTrioMon_append]
    rw [hrep]
    exact commState_sound_rule hrule (fun i => ih i (hws i))

/-! ### Completeness of `elhrWTA` via Canonical Model (Theorem 1, Reverse Direction) -/

/-- Derivability relation `CommDerives T A₀ B₀ q m`: there exists a word `w` in the state weight
of `q` in `elhrWTA T A₀ B₀` whose Trio monoid element is `m`. -/
def CommDerives (T : NormTBox) (A₀ B₀ : ℕ)
    (q : CommState (conceptsOf T A₀ B₀) (rolesOf T)) (m : TrioMon) : Prop :=
  ∃ w ∈ (elhrWTA T A₀ B₀).stateWeight q, toTrioMon w = m

private theorem commDerives_exit {T : NormTBox} {A₀ B₀ : ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {w : List ℕ}
    (hw : w ∈ (elhrWTA T A₀ B₀).exit q) :
    CommDerives T A₀ B₀ q (toTrioMon w) :=
  ⟨w, (WTA.mem_stateWeight_iff _).mpr ⟨.leaf q, rfl, hw⟩, rfl⟩

private theorem commDerives_axiom {T : NormTBox} {A₀ B₀ : ℕ}
    {ax : NormAxiom} {ann : Annotation} (hmem : (ax, ann) ∈ T)
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} (hq : q.toNormAxiom? = some ax) :
    CommDerives T A₀ B₀ q ann.toTrioMon :=
  commDerives_exit (Or.inl ⟨ax, ann, hmem, hq, rfl⟩)

private theorem commDerives_taut {T : NormTBox} {A₀ B₀ : ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} (ht : IsTautState q) :
    CommDerives T A₀ B₀ q 1 :=
  commDerives_exit (Or.inr ⟨rfl, ht⟩)

private theorem commDerives_rule {T : NormTBox} {A₀ B₀ : ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)}
    {cs : Fin 5 → CommState (conceptsOf T A₀ B₀) (rolesOf T)}
    (hrule : Table1Rule true q cs) {ms : Fin 5 → TrioMon}
    (hch : ∀ i : Fin 5, CommDerives T A₀ B₀ (cs i) (ms i)) :
    CommDerives T A₀ B₀ q (ms 0 * (ms 1 * (ms 2 * (ms 3 * ms 4)))) := by
  choose ws hws hrep using hch
  choose ρs hroots hrun using fun i => (WTA.mem_stateWeight_iff _).mp (hws i)
  refine ⟨((List.finRange 5).map ws).flatten,
    (WTA.mem_stateWeight_iff _).mpr ⟨.node q ρs, rfl, ?_⟩, ?_⟩
  · simp only [WTA.runWeight_node]
    have htr : ([] : List ℕ) ∈ (elhrWTA T A₀ B₀).trans q (fun i => (ρs i).root) := by
      have hfn : (fun i => (ρs i).root) = cs := funext hroots
      rw [hfn]
      exact ⟨rfl, hrule⟩
    have hmul := Language.append_mem_mul htr
      (mem_finProd_language.mpr ⟨ws, hrun, rfl⟩)
    simpa using hmul
  · have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
    rw [hfr]
    simp [toTrioMon_append, hrep]

private theorem commDerives_vars_subset {T : NormTBox} {A₀ B₀ : ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {m : TrioMon}
    (hd : CommDerives T A₀ B₀ q m) :
    m.vars ⊆ varsOf T := by
  rcases hd with ⟨w, hw, rfl⟩
  obtain ⟨ρ, _, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
  have hrun_vars : ∀ (ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5) (u : List ℕ),
      u ∈ (elhrWTA T A₀ B₀).runWeight ρ → ∀ a ∈ u, a ∈ varsOf T := by
    intro ρ
    induction ρ with
    | leaf q₀ => intro u hu a ha; exact elhrWTAWith_exit_vars T A₀ B₀ true IsTautState q₀ u hu a ha
    | node q₀ ch ih =>
      intro u hu a ha
      simp only [WTA.runWeight_node] at hu
      rw [Language.mem_mul] at hu
      rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [hu₁.1, List.nil_append] at ha
      rw [mem_finProd_language] at hu₂
      rcases hu₂ with ⟨ws, hws, rfl⟩
      rw [List.mem_flatten] at ha
      rcases ha with ⟨wi, hwi, hawi⟩
      rcases List.mem_map.mp hwi with ⟨i, _, rfl⟩
      exact ih i (ws i) (hws i) a hawi
  intro a ha
  rw [toTrioMon_vars, mem_trioRep] at ha
  exact hrun_vars ρ w hrun a ha

/-- Convenience 2-premise rule helper (with 3 trailing `.box` children). -/
private theorem commDerives_rule2 {T : NormTBox} {A₀ B₀ : ℕ}
    {q q₁ q₂ : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {m₁ m₂ : TrioMon}
    (hrule : Table1Rule true q ![q₁, q₂, .box, .box, .box])
    (h1 : CommDerives T A₀ B₀ q₁ m₁) (h2 : CommDerives T A₀ B₀ q₂ m₂) :
    CommDerives T A₀ B₀ q (m₁ * m₂) := by
  have hb := commDerives_taut (T := T) (A₀ := A₀) (B₀ := B₀) (q := .box) trivial
  have h := commDerives_rule hrule (ms := ![m₁, m₂, 1, 1, 1]) (fun i => by
    fin_cases i <;> assumption)
  simpa [mul_one] using h

/-- Convenience 3-premise rule helper (with 2 trailing `.box` children). -/
private theorem commDerives_rule3 {T : NormTBox} {A₀ B₀ : ℕ}
    {q q₁ q₂ q₃ : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {m₁ m₂ m₃ : TrioMon}
    (hrule : Table1Rule true q ![q₁, q₂, q₃, .box, .box])
    (h1 : CommDerives T A₀ B₀ q₁ m₁) (h2 : CommDerives T A₀ B₀ q₂ m₂)
    (h3 : CommDerives T A₀ B₀ q₃ m₃) :
    CommDerives T A₀ B₀ q (m₁ * (m₂ * m₃)) := by
  have hb := commDerives_taut (T := T) (A₀ := A₀) (B₀ := B₀) (q := .box) trivial
  have h := commDerives_rule hrule (ms := ![m₁, m₂, m₃, 1, 1]) (fun i => by
    fin_cases i <;> assumption)
  simpa [mul_one] using h

/-- Canonical Trio model witnessing completeness of `elhrWTA T A₀ B₀` for query `(A₀, B₀)`.
The domain is `{d₀} ∪ {d_{S, k} | S ∈ rolesOf T, k ∈ TrioMon}`, parameterized by a fresh
marker variable `z`. -/
private def commCanonicalInterp (T : NormTBox) (A₀ B₀ z : ℕ) :
    AnnotatedInterp.{0, 0, 0} TrioMon where
  dom := Option (rolesOf T × TrioMon)
  nonempty_dom := ⟨none⟩
  monDom := TrioMon
  interpMon := id
  interpMon_inj := Function.injective_id
  concept A d μ :=
    if hA : A ∈ conceptsOf T A₀ B₀ then
      match d with
      | none =>
          (∃ w, μ = (⟨{z}⟩ : TrioMon) * w ∧
            CommDerives T A₀ B₀ (.subConcept (some ⟨A₀, mem_conceptsOf_left T A₀ B₀⟩)
              (some ⟨A, hA⟩)) w) ∨
          CommDerives T A₀ B₀ (.subConcept none (some ⟨A, hA⟩)) μ
      | some (S, k) =>
          (∃ (B : conceptsOf T A₀ B₀) (w₁ w₂ : TrioMon),
            μ = k * w₁ * w₂ ∧
            CommDerives T A₀ B₀ (.ranSub S B) w₁ ∧
            CommDerives T A₀ B₀ (.subConcept (some B) (some ⟨A, hA⟩)) w₂) ∨
          CommDerives T A₀ B₀ (.subConcept none (some ⟨A, hA⟩)) μ
    else False
  role R d e μ :=
    if hR : R ∈ rolesOf T then
      match d, e with
      | none, some (S, k) =>
          ∃ r : TrioMon, μ = k * r ∧
            CommDerives T A₀ B₀ (.roleSub S ⟨R, hR⟩) r ∧
            ((∃ u, k = (⟨{z}⟩ : TrioMon) * u ∧
              CommDerives T A₀ B₀ (.subExists (some ⟨A₀, mem_conceptsOf_left T A₀ B₀⟩) S) u) ∨
             CommDerives T A₀ B₀ (.subExists none S) k)
      | some (S₀, k₀), some (S, k) =>
          ∃ r : TrioMon, μ = k * r ∧
            CommDerives T A₀ B₀ (.roleSub S ⟨R, hR⟩) r ∧
            ((∃ (B : conceptsOf T A₀ B₀) (u₁ u₂ : TrioMon),
              k = k₀ * u₁ * u₂ ∧
              CommDerives T A₀ B₀ (.ranSub S₀ B) u₁ ∧
              CommDerives T A₀ B₀ (.subExists (some B) S) u₂) ∨
             CommDerives T A₀ B₀ (.subExists none S) k)
      | _, none => False
    else False

/-- Unified characterization of `evalConcept` on `Option (conceptsOf T A₀ B₀)` at `d₀` (`none`). -/
private theorem canonical_eval_root {T : NormTBox} {A₀ B₀ z : ℕ}
    (X : Option (conceptsOf T A₀ B₀)) (μ : TrioMon)
    (h : (commCanonicalInterp T A₀ B₀ z).evalConcept (optSubToConcept X).toExpr none μ) :
    (∃ w, μ = (⟨{z}⟩ : TrioMon) * w ∧
      CommDerives T A₀ B₀ (.subConcept (some ⟨A₀, mem_conceptsOf_left T A₀ B₀⟩) X) w) ∨
    CommDerives T A₀ B₀ (.subConcept none X) μ := by
  cases X with
  | none =>
    have h1 : μ = 1 := (AnnotatedInterp.evalConcept_top _ _ _).mp h
    right
    rw [h1]
    exact commDerives_taut rfl
  | some A =>
    have hA := (AnnotatedInterp.evalConcept_name _ _ _ _).mp h
    simp only [commCanonicalInterp, A.property, ↓reduceDIte] at hA
    exact hA

/-- Unified characterization of `evalConcept` on `Option (conceptsOf T A₀ B₀)` at `d_{S, k}`. -/
private theorem canonical_eval_node {T : NormTBox} {A₀ B₀ z : ℕ}
    (S : rolesOf T) (k : TrioMon) (X : Option (conceptsOf T A₀ B₀)) (μ : TrioMon)
    (h : (commCanonicalInterp T A₀ B₀ z).evalConcept (optSubToConcept X).toExpr (some (S, k)) μ) :
    (∃ (B : conceptsOf T A₀ B₀) (w₁ w₂ : TrioMon),
      μ = k * w₁ * w₂ ∧
      CommDerives T A₀ B₀ (.ranSub S B) w₁ ∧
      CommDerives T A₀ B₀ (.subConcept (some B) X) w₂) ∨
    CommDerives T A₀ B₀ (.subConcept none X) μ := by
  cases X with
  | none =>
    have h1 : μ = 1 := (AnnotatedInterp.evalConcept_top _ _ _).mp h
    right
    rw [h1]
    exact commDerives_taut rfl
  | some A =>
    have hA := (AnnotatedInterp.evalConcept_name _ _ _ _).mp h
    simp only [commCanonicalInterp, A.property, ↓reduceDIte] at hA
    exact hA

private theorem commCanonicalInterp_models (T : NormTBox) (A₀ B₀ z : ℕ) :
    (commCanonicalInterp T A₀ B₀ z).Models Annotation.toTrioMon T.toTBox := by
  let I := commCanonicalInterp T A₀ B₀ z
  set C := conceptsOf T A₀ B₀
  set R := rolesOf T
  let a₀ : C := ⟨A₀, mem_conceptsOf_left T A₀ B₀⟩
  let mz : TrioMon := ⟨{z}⟩
  rw [I.models_iff]
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨ax, ann⟩, hmem, rfl⟩
  dsimp only
  have hCsub : normAxiomConcepts ax ⊆ C :=
    normAxiomConcepts_subset_conceptsOf (A₀ := A₀) (B₀ := B₀) hmem
  have hRsub : normAxiomRoles ax ⊆ R := normAxiomRoles_subset_rolesOf hmem
  set v := ann.toTrioMon
  cases ax with
  | subConcept lhs rhs =>
    have hXsub : optConceptNames lhs ⊆ C := Finset.subset_union_left.trans hCsub
    have hrhs : rhs ∈ C := hCsub (Finset.mem_union_right _ (by simp))
    let X : Option C := liftOptConcept lhs hXsub
    let c : C := ⟨rhs, hrhs⟩
    have hXeq : optSubToConcept X = lhs := optSubToConcept_liftOptConcept lhs hXsub
    have hax : CommDerives T A₀ B₀ (.subConcept X (some c)) v :=
      commDerives_axiom hmem (by simp [CommState.toNormAxiom?, hXeq, c])
    rw [NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff]
    intro d n hd
    rw [← hXeq] at hd
    rw [I.evalRhs_name]
    cases d with
    | none =>
      dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rcases canonical_eval_root X n hd with ⟨w, rfl, hw⟩ | htop
      · left
        refine ⟨w * v, by ac_rfl, commDerives_rule2 (Table1Rule.r4 (some a₀) X (some c)) hw hax⟩
      · right
        exact commDerives_rule2 (Table1Rule.r4 none X (some c)) htop hax
    | some p =>
      rcases p with ⟨S₀, k₀⟩
      dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rcases canonical_eval_node S₀ k₀ X n hd with ⟨B, w₁, w₂, rfl, h1, h2⟩ | htop
      · left
        refine ⟨B, w₁, w₂ * v, by ac_rfl, h1,
          commDerives_rule2 (Table1Rule.r4 (some B) X (some c)) h2 hax⟩
      · right
        exact commDerives_rule2 (Table1Rule.r4 none X (some c)) htop hax
  | andSub lhs₁ lhs₂ rhs =>
    have hX1sub : optConceptNames lhs₁ ⊆ C :=
      (Finset.subset_union_left.trans Finset.subset_union_left).trans hCsub
    have hX2sub : optConceptNames lhs₂ ⊆ C :=
      (Finset.subset_union_right.trans Finset.subset_union_left).trans hCsub
    have hrhs : rhs ∈ C := hCsub (Finset.mem_union_right _ (by simp))
    let X₁ : Option C := liftOptConcept lhs₁ hX1sub
    let X₂ : Option C := liftOptConcept lhs₂ hX2sub
    let c : C := ⟨rhs, hrhs⟩
    have hX1eq : optSubToConcept X₁ = lhs₁ := optSubToConcept_liftOptConcept lhs₁ hX1sub
    have hX2eq : optSubToConcept X₂ = lhs₂ := optSubToConcept_liftOptConcept lhs₂ hX2sub
    have hax : CommDerives T A₀ B₀ (.andSub X₁ X₂ c) v :=
      commDerives_axiom hmem (by simp [CommState.toNormAxiom?, hX1eq, hX2eq, c])
    rw [NormAxiom.toAxiom_andSub, I.satisfies_gci_iff]
    intro d n hd
    rcases (I.evalConcept_and_iff _ _ _ _).mp hd with ⟨m₁, m₂, hmul, hm₁, hm₂⟩
    have hn : n = m₁ * m₂ := hmul
    subst hn
    rw [← hX1eq] at hm₁; rw [← hX2eq] at hm₂
    rw [I.evalRhs_name]
    cases d with
    | none =>
      dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rcases canonical_eval_root X₁ m₁ hm₁ with ⟨w₁, rfl, hw₁⟩ | h1
      · rcases canonical_eval_root X₂ m₂ hm₂ with ⟨w₂, rfl, hw₂⟩ | h2
        · left
          refine ⟨w₁ * (w₂ * v), ?_,
            commDerives_rule3 (Table1Rule.r6 (some a₀) X₁ X₂ c) hw₁ hw₂ hax⟩
          calc
            mz * w₁ * (mz * w₂) * v = (mz * mz) * (w₁ * (w₂ * v)) := by ac_rfl
            _ = mz * (w₁ * (w₂ * v)) := by rw [TrioMon.mul_self]
        · left
          have hstep := commDerives_rule2 (Table1Rule.r8l X₁ X₂ c) hax h2
          refine ⟨w₁ * (v * m₂), by ac_rfl,
            commDerives_rule2 (Table1Rule.r4 (some a₀) X₁ (some c)) hw₁ hstep⟩
      · rcases canonical_eval_root X₂ m₂ hm₂ with ⟨w₂, rfl, hw₂⟩ | h2
        · left
          have hstep := commDerives_rule2 (Table1Rule.r8r rfl X₂ X₁ c) hax h1
          refine ⟨w₂ * (v * m₁), by ac_rfl,
            commDerives_rule2 (Table1Rule.r4 (some a₀) X₂ (some c)) hw₂ hstep⟩
        · right
          have h := commDerives_rule3 (Table1Rule.r6 none X₁ X₂ c) h1 h2 hax
          simpa [mul_assoc] using h
    | some p =>
      rcases p with ⟨S₀, k₀⟩
      dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rcases canonical_eval_node S₀ k₀ X₁ m₁ hm₁ with ⟨B₁, w₁, u₁, rfl, hr₁, hs₁⟩ | h1
      · rcases canonical_eval_node S₀ k₀ X₂ m₂ hm₂ with ⟨B₂, w₂, u₂, rfl, hr₂, hs₂⟩ | h2
        · left
          have hran := commDerives_rule (Table1Rule.r7 S₀ B₁ B₂ X₁ X₂ c)
            (ms := ![w₁, w₂, u₁, u₂, v]) (fun i => by fin_cases i <;> assumption)
          refine ⟨c, w₁ * (w₂ * (u₁ * (u₂ * v))), 1, ?_, hran, commDerives_taut rfl⟩
          calc
            k₀ * w₁ * u₁ * (k₀ * w₂ * u₂) * v
                = (k₀ * k₀) * (w₁ * (w₂ * (u₁ * (u₂ * v)))) * 1 := by
                    rw [mul_one]; ac_rfl
            _ = k₀ * (w₁ * (w₂ * (u₁ * (u₂ * v)))) * 1 := by rw [TrioMon.mul_self]
        · left
          have hstep := commDerives_rule2 (Table1Rule.r8l X₁ X₂ c) hax h2
          refine ⟨B₁, w₁, u₁ * (v * m₂), by ac_rfl, hr₁,
            commDerives_rule2 (Table1Rule.r4 (some B₁) X₁ (some c)) hs₁ hstep⟩
      · rcases canonical_eval_node S₀ k₀ X₂ m₂ hm₂ with ⟨B₂, w₂, u₂, rfl, hr₂, hs₂⟩ | h2
        · left
          have hstep := commDerives_rule2 (Table1Rule.r8r rfl X₂ X₁ c) hax h1
          refine ⟨B₂, w₂, u₂ * (v * m₁), by ac_rfl, hr₂,
            commDerives_rule2 (Table1Rule.r4 (some B₂) X₂ (some c)) hs₂ hstep⟩
        · right
          have h := commDerives_rule3 (Table1Rule.r6 none X₁ X₂ c) h1 h2 hax
          simpa [mul_assoc] using h
  | existsSub role filler rhs =>
    have hrR : role ∈ R := hRsub (by simp [normAxiomRoles])
    have hfsub : optConceptNames filler ⊆ C := Finset.subset_union_left.trans hCsub
    have hrhs : rhs ∈ C := hCsub (Finset.mem_union_right _ (by simp))
    let rR : R := ⟨role, hrR⟩
    let X : Option C := liftOptConcept filler hfsub
    let c : C := ⟨rhs, hrhs⟩
    have hXeq : optSubToConcept X = filler := optSubToConcept_liftOptConcept filler hfsub
    have hax : CommDerives T A₀ B₀ (.existsSub rR X c) v :=
      commDerives_axiom hmem (by simp [CommState.toNormAxiom?, rR, hXeq, c])
    rw [NormAxiom.toAxiom_existsSub, I.satisfies_gci_iff]
    intro d n hd
    rcases (I.evalConcept_existsRole_iff _ _ _ _).mp hd with ⟨e, m₁, m₂, hmul, hedge, hfil⟩
    have hn : n = m₁ * m₂ := hmul
    subst hn
    rw [← hXeq] at hfil
    rw [I.evalRhs_name]
    cases e with
    | none =>
      dsimp only [I, commCanonicalInterp, id_eq] at hedge
      rw [dite_eq_left hrR] at hedge
      cases d <;> exact hedge.elim
    | some q =>
      rcases q with ⟨S, k⟩
      cases d with
      | none =>
        dsimp only [I, commCanonicalInterp, id_eq] at hedge; rw [dite_eq_left hrR] at hedge
        rcases hedge with ⟨r, rfl, hSR, hSedge⟩
        dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
        rcases canonical_eval_node S k X m₂ hfil with ⟨B, w₁, w₂, rfl, hSB, hBX⟩ | htop
        · rcases hSedge with ⟨u, rfl, haS⟩ | htS
          · left
            have h9 := commDerives_rule (Table1Rule.r9 (some a₀) S rR B X c)
              (ms := ![u, w₁, w₂, r, v]) (fun i => by fin_cases i <;> assumption)
            refine ⟨u * (w₁ * (w₂ * (r * v))), ?_, h9⟩
            calc
              mz * u * r * (mz * u * w₁ * w₂) * v
                  = (mz * mz) * (u * u) * (w₁ * (w₂ * (r * v))) := by ac_rfl
              _ = mz * (u * (w₁ * (w₂ * (r * v)))) := by
                  rw [TrioMon.mul_self, TrioMon.mul_self, mul_assoc]
          · right
            have h9 := commDerives_rule (Table1Rule.r9 none S rR B X c)
              (ms := ![k, w₁, w₂, r, v]) (fun i => by fin_cases i <;> assumption)
            have hEq : k * r * (k * w₁ * w₂) * v = k * (w₁ * (w₂ * (r * v))) := by
              calc
                k * r * (k * w₁ * w₂) * v
                    = (k * k) * (w₁ * (w₂ * (r * v))) := by ac_rfl
                _ = k * (w₁ * (w₂ * (r * v))) := by rw [TrioMon.mul_self]
            rwa [hEq]
        · rcases hSedge with ⟨u, rfl, haS⟩ | htS
          · left
            have h3 := commDerives_rule2 (Table1Rule.r3 (some a₀) S rR) haS hSR
            have h10 := commDerives_rule3 (Table1Rule.r10 (some a₀) X rR c) h3 htop hax
            refine ⟨u * r * (m₂ * v), by ac_rfl, h10⟩
          · right
            have h3 := commDerives_rule2 (Table1Rule.r3 none S rR) htS hSR
            have h10 := commDerives_rule3 (Table1Rule.r10 none X rR c) h3 htop hax
            have hEq : k * r * m₂ * v = k * r * (m₂ * v) := by ac_rfl
            rwa [hEq]
      | some p =>
        rcases p with ⟨S₀, k₀⟩
        dsimp only [I, commCanonicalInterp, id_eq] at hedge; rw [dite_eq_left hrR] at hedge
        rcases hedge with ⟨r, rfl, hSR, hSedge⟩
        dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
        rcases canonical_eval_node S k X m₂ hfil with ⟨B, w₁, w₂, rfl, hSB, hBX⟩ | htop
        · rcases hSedge with ⟨B₀', u₁, u₂, rfl, hS0B, hB0S⟩ | htS
          · left
            have h9 := commDerives_rule (Table1Rule.r9 (some B₀') S rR B X c)
              (ms := ![u₂, w₁, w₂, r, v]) (fun i => by fin_cases i <;> assumption)
            refine ⟨B₀', u₁, u₂ * (w₁ * (w₂ * (r * v))), ?_, hS0B, h9⟩
            calc
              k₀ * u₁ * u₂ * r * (k₀ * u₁ * u₂ * w₁ * w₂) * v
                  = (k₀ * k₀) * (u₁ * u₁) * (u₂ * u₂) * (w₁ * (w₂ * (r * v))) := by ac_rfl
              _ = k₀ * u₁ * (u₂ * (w₁ * (w₂ * (r * v)))) := by
                  rw [TrioMon.mul_self, TrioMon.mul_self, TrioMon.mul_self, mul_assoc]
          · right
            have h9 := commDerives_rule (Table1Rule.r9 none S rR B X c)
              (ms := ![k, w₁, w₂, r, v]) (fun i => by fin_cases i <;> assumption)
            have hEq : k * r * (k * w₁ * w₂) * v = k * (w₁ * (w₂ * (r * v))) := by
              calc
                k * r * (k * w₁ * w₂) * v
                    = (k * k) * (w₁ * (w₂ * (r * v))) := by ac_rfl
                _ = k * (w₁ * (w₂ * (r * v))) := by rw [TrioMon.mul_self]
            rwa [hEq]
        · rcases hSedge with ⟨B₀', u₁, u₂, rfl, hS0B, hB0S⟩ | htS
          · left
            have h3 := commDerives_rule2 (Table1Rule.r3 (some B₀') S rR) hB0S hSR
            have h10 := commDerives_rule3 (Table1Rule.r10 (some B₀') X rR c) h3 htop hax
            refine ⟨B₀', u₁, u₂ * r * (m₂ * v), by ac_rfl, hS0B, h10⟩
          · right
            have h3 := commDerives_rule2 (Table1Rule.r3 none S rR) htS hSR
            have h10 := commDerives_rule3 (Table1Rule.r10 none X rR c) h3 htop hax
            have hEq : k * r * m₂ * v = k * r * (m₂ * v) := by ac_rfl
            rwa [hEq]
  | subExists lhs role =>
    have hXsub : optConceptNames lhs ⊆ C := hCsub
    have hrR : role ∈ R := hRsub (by simp [normAxiomRoles])
    let X : Option C := liftOptConcept lhs hXsub
    let rR : R := ⟨role, hrR⟩
    have hXeq : optSubToConcept X = lhs := optSubToConcept_liftOptConcept lhs hXsub
    have hax : CommDerives T A₀ B₀ (.subExists X rR) v :=
      commDerives_axiom hmem (by simp [CommState.toNormAxiom?, hXeq, rR])
    rw [NormAxiom.toAxiom_subExists, I.satisfies_gci_iff]
    intro d n hd
    rw [← hXeq] at hd
    rw [I.evalRhs_existsSome_iff]
    refine ⟨some (rR, n * v), ?_⟩
    cases d with
    | none =>
      dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrR]
      refine ⟨1, (mul_one _).symm, commDerives_taut rfl, ?_⟩
      rcases canonical_eval_root X n hd with ⟨w, rfl, hw⟩ | htop
      · left
        exact ⟨w * v, by ac_rfl, commDerives_rule2 (Table1Rule.r5 (some a₀) X rR) hw hax⟩
      · right
        exact commDerives_rule2 (Table1Rule.r5 none X rR) htop hax
    | some p =>
      rcases p with ⟨S₀, k₀⟩
      dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left hrR]
      refine ⟨1, (mul_one _).symm, commDerives_taut rfl, ?_⟩
      rcases canonical_eval_node S₀ k₀ X n hd with ⟨B, w₁, w₂, rfl, hr1, hs2⟩ | htop
      · left
        exact ⟨B, w₁, w₂ * v, by ac_rfl, hr1,
          commDerives_rule2 (Table1Rule.r5 (some B) X rR) hs2 hax⟩
      · right
        exact commDerives_rule2 (Table1Rule.r5 none X rR) htop hax
  | roleSub r s =>
    have hrR : r ∈ R := hRsub (by simp [normAxiomRoles])
    have hsR : s ∈ R := hRsub (by simp [normAxiomRoles])
    let rR : R := ⟨r, hrR⟩
    let sR : R := ⟨s, hsR⟩
    have hax : CommDerives T A₀ B₀ (.roleSub rR sR) v :=
      commDerives_axiom hmem (by simp [CommState.toNormAxiom?, rR, sR])
    rw [NormAxiom.toAxiom_roleSub, I.satisfies_ri_iff]
    intro d e n hde
    cases e with
    | none =>
      dsimp only [I, commCanonicalInterp, id_eq] at hde
      rw [dite_eq_left hrR] at hde
      cases d <;> exact hde.elim
    | some q =>
      rcases q with ⟨S, k⟩
      cases d with
      | none =>
        dsimp only [I, commCanonicalInterp, id_eq] at hde ⊢
        rw [dite_eq_left hrR] at hde; rw [dite_eq_left hsR]
        rcases hde with ⟨w, rfl, hSr, hcond⟩
        exact ⟨w * v, by ac_rfl, commDerives_rule2 (Table1Rule.r1 S rR sR) hSr hax, hcond⟩
      | some p =>
        rcases p with ⟨S₀, k₀⟩
        dsimp only [I, commCanonicalInterp, id_eq] at hde ⊢
        rw [dite_eq_left hrR] at hde; rw [dite_eq_left hsR]
        rcases hde with ⟨w, rfl, hSr, hcond⟩
        exact ⟨w * v, by ac_rfl, commDerives_rule2 (Table1Rule.r1 S rR sR) hSr hax, hcond⟩
  | ranSub r a =>
    have hrR : r ∈ R := hRsub (by simp [normAxiomRoles])
    have haC : a ∈ C := hCsub (by simp [normAxiomConcepts])
    let rR : R := ⟨r, hrR⟩
    let aC : C := ⟨a, haC⟩
    have hax : CommDerives T A₀ B₀ (.ranSub rR aC) v :=
      commDerives_axiom hmem (by simp [CommState.toNormAxiom?, rR, aC])
    rw [NormAxiom.toAxiom_ranSub, I.satisfies_rr_iff]
    intro e n he
    rcases (I.evalRan_iff _ _ _).mp he with ⟨d, hde⟩
    cases e with
    | none =>
      dsimp only [I, commCanonicalInterp, id_eq] at hde
      rw [dite_eq_left hrR] at hde
      cases d <;> exact hde.elim
    | some q =>
      rcases q with ⟨S, k⟩
      have hSr : ∃ w, n = k * w ∧ CommDerives T A₀ B₀ (.roleSub S rR) w := by
        cases d with
        | none =>
          dsimp only [I, commCanonicalInterp, id_eq] at hde; rw [dite_eq_left hrR] at hde
          rcases hde with ⟨w, rfl, hSr, _⟩; exact ⟨w, rfl, hSr⟩
        | some p =>
          rcases p with ⟨S₀, k₀⟩
          dsimp only [I, commCanonicalInterp, id_eq] at hde; rw [dite_eq_left hrR] at hde
          rcases hde with ⟨w, rfl, hSr, _⟩; exact ⟨w, rfl, hSr⟩
      rcases hSr with ⟨w, rfl, hSr⟩
      dsimp only [I, commCanonicalInterp, id_eq]; rw [dite_eq_left haC]
      left
      refine ⟨aC, w * v, 1, by rw [mul_one]; ac_rfl,
        commDerives_rule2 (Table1Rule.r2 S rR aC) hSr hax, commDerives_taut rfl⟩

/-- Fresh-variable cancellation in `TrioMon`: if `z ∉ m.vars` and `z ∉ w.vars` and
`⟨{z}⟩ * m = ⟨{z}⟩ * w`, then `m = w`. -/
private theorem trio_cancel_fresh {z : ℕ} {m w : TrioMon}
    (hm : z ∉ m.vars) (hw : z ∉ w.vars)
    (heq : (⟨{z}⟩ : TrioMon) * m = (⟨{z}⟩ : TrioMon) * w) : m = w := by
  ext x
  have hx := congrArg (fun t : TrioMon => x ∈ t.vars) heq
  simp only [TrioMon.mul_vars, Finset.mem_union, Finset.mem_singleton] at hx
  by_cases hxz : x = z
  · subst hxz; exact ⟨fun h => (hm h).elim, fun h => (hw h).elim⟩
  · simpa [hxz] using hx

/-- Completeness of `elhrWTA T A₀ B₀`: every entailed Trio monomial `m` is derived by a run rooted
at `A₀ ⊑ B₀`. -/
theorem elhrWTA_complete (T : NormTBox) (A₀ B₀ : ℕ) (m : TrioMonomial)
    (hent : NormEntails T (.gci (.name A₀) (.name B₀)) m) :
    CommDerives T A₀ B₀ (commInitState T A₀ B₀) ⟨m⟩ := by
  let S : Finset ℕ := varsOf T ∪ m
  let z : ℕ := S.sup id + 1
  have hz_not_S : z ∉ S := by
    intro hmem
    have hle : z ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  have hz_T : z ∉ varsOf T := fun h => hz_not_S (Finset.mem_union_left _ h)
  have hz_m : z ∉ m := fun h => hz_not_S (Finset.mem_union_right _ h)
  let I := commCanonicalInterp T A₀ B₀ z
  have hmod : I.Models Annotation.toTrioMon T.toTBox := commCanonicalInterp_models T A₀ B₀ z
  have hsat := (I.satisfies_gci_iff _ _ _).mp
    ((entails_iff _ _ _).mp ((normEntails_iff _ _ _).mp hent) I hmod)
  have hA0 : I.evalConcept (.name A₀) none (I.interpMon ⟨{z}⟩) := by
    simp only [AnnotatedInterp.evalConcept_name, I, commCanonicalInterp,
      mem_conceptsOf_left T A₀ B₀, ↓reduceDIte]
    left
    exact ⟨1, (mul_one _).symm, commDerives_taut rfl⟩
  have hB0 := hsat none ⟨{z}⟩ hA0
  simp only [AnnotatedInterp.evalRhs_name, I, commCanonicalInterp,
    mem_conceptsOf_right T A₀ B₀, ↓reduceDIte] at hB0
  rcases hB0 with ⟨w, heq, hw⟩ | htop
  · have hzw : z ∉ w.vars := fun h => hz_T (commDerives_vars_subset hw h)
    have hmw : (⟨m⟩ : TrioMon) = w := trio_cancel_fresh hz_m hzw heq
    rwa [hmw]
  · have hz_in : z ∈ ((⟨{z}⟩ : TrioMon) * ⟨m⟩).vars := by
      simp [TrioMon.mul_vars]
    exact (hz_T (commDerives_vars_subset htop hz_in)).elim

/-! ### Theorems 1, 2, and 3 (`main.tex:994-1087`) -/

/-- **Theorem 1** (`thm:aut:prov`, `main.tex:994-998`): there exists a run `ρ` of
$\mathcal{A}_{A_0 \sqsubseteq B_0}$ with root $A_0 \sqsubseteq B_0$ and weight containing a word
`w` representing `m` (with `runWeight ρ ≠ ∅`, repairing the `≠ {ε}` typo) if and only if
$\mathcal{T} \models (A_0 \sqsubseteq B_0, m)$. -/
theorem thm_aut_prov (T : NormTBox) (A₀ B₀ : ℕ) (m : TrioMonomial) :
    (∃ ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5,
      ρ.root = commInitState T A₀ B₀ ∧
      ∃ w ∈ (elhrWTA T A₀ B₀).runWeight ρ, trioRep w = m) ↔
    NormEntails T (.gci (.name A₀) (.name B₀)) m := by
  constructor
  · rintro ⟨ρ, hroot, w, hw, rfl⟩
    rw [normEntails_iff, entails_iff]
    intro I hI
    have hsound := elhrWTA_run_sound hI ρ hw
    rw [hroot] at hsound
    rw [I.satisfies_gci_iff]
    intro d n hdn
    exact (I.evalRhs_name _ _ _).mpr ((I.evalConcept_name _ _ _).mp (hsound d n hdn))
  · intro hent
    obtain ⟨w, hw, hrep⟩ := elhrWTA_complete T A₀ B₀ m hent
    obtain ⟨ρ, hroot, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
    exact ⟨ρ, hroot, w, hrun, congrArg TrioMon.vars hrep⟩

/-- Singleton-weight refinement of Theorem 1: when `T` assigns at most one annotation to each
non-tautology axiom (and no non-unit annotation to tautologies), every non-empty run weight of
`elhrWTA T A₀ B₀` is a singleton `{w}`. -/
theorem elhrWTA_runWeight_subsingleton {T : NormTBox} {A₀ B₀ : ℕ}
    (huniq : ∀ ax a₁ a₂, (ax, a₁) ∈ T → (ax, a₂) ∈ T → a₁ = a₂)
    (hnotaut : ∀ ax ann, (ax, ann) ∈ T →
      ∀ q : CommState (conceptsOf T A₀ B₀) (rolesOf T),
        q.toNormAxiom? = some ax → IsTautState q → ann = none)
    (ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5)
    {w₁ w₂ : List ℕ}
    (hw₁ : w₁ ∈ (elhrWTA T A₀ B₀).runWeight ρ)
    (hw₂ : w₂ ∈ (elhrWTA T A₀ B₀).runWeight ρ) : w₁ = w₂ := by
  induction ρ generalizing w₁ w₂ with
  | leaf q =>
    rcases hw₁ with ⟨ax₁, ann₁, h1, hq1, rfl⟩ | ⟨rfl, ht1⟩
    · rcases hw₂ with ⟨ax₂, ann₂, h2, hq2, rfl⟩ | ⟨rfl, ht2⟩
      · have hax : ax₁ = ax₂ := Option.some.inj (hq1.symm.trans hq2)
        subst hax
        rw [huniq ax₁ ann₁ ann₂ h1 h2]
      · rw [hnotaut ax₁ ann₁ h1 q hq1 ht2]; rfl
    · rcases hw₂ with ⟨ax₂, ann₂, h2, hq2, rfl⟩ | ⟨rfl, _⟩
      · rw [hnotaut ax₂ ann₂ h2 q hq2 ht1]; rfl
      · rfl
  | node q ch ih =>
    simp only [WTA.runWeight_node] at hw₁ hw₂
    rw [Language.mem_mul] at hw₁ hw₂
    rcases hw₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases hw₂ with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    rw [hu₁.1, hu₂.1, List.nil_append, List.nil_append]
    rw [mem_finProd_language] at hv₁ hv₂
    rcases hv₁ with ⟨ws₁, hws₁, rfl⟩
    rcases hv₂ with ⟨ws₂, hws₂, rfl⟩
    congr 1
    apply List.map_congr_left
    intro i _
    exact ih i (hws₁ i) (hws₂ i)

/-- **Theorem 2** (`thm:behaviour`, `main.tex:1028-1031`): the behaviour of
$\mathcal{A}_{A_0 \sqsubseteq B_0}$ is the increasing union `⋃ n, wtIter n (A₀ ⊑ B₀)`. -/
theorem thm_behaviour (T : NormTBox) (A₀ B₀ : ℕ) :
    (elhrWTA T A₀ B₀).behaviour =
      ⨆ n : ℕ, (elhrWTA T A₀ B₀).wtIter n (commInitState T A₀ B₀) :=
  (elhrWTA T A₀ B₀).behaviour_eq_iSup_wtIter (commInitState T A₀ B₀) rfl

/-- Decidable indicator of internal (transition-head) states of `CommState C R`. -/
@[expose] def isInternalCommState {C R : Finset ℕ} : CommState C R → Bool
  | .subConcept _ _ | .subExists _ _ | .roleSub _ _ | .ranSub _ _ => true
  | .box | .andSub _ _ _ | .existsSub _ _ _ => false

/-- Set of internal (non-leaf-only) states of `elhrWTA T A₀ B₀`: every transition head lies in
this subset (`subConcept`, `subExists`, `roleSub`, `ranSub`). -/
def commInternalStates (T : NormTBox) (A₀ B₀ : ℕ) :
    Finset (CommState (conceptsOf T A₀ B₀) (rolesOf T)) :=
  Finset.univ.filter fun q => isInternalCommState q = true

private theorem commInternalStates_mem {T : NormTBox} {A₀ B₀ : ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)}
    {cs : Fin 5 → CommState (conceptsOf T A₀ B₀) (rolesOf T)}
    (h : [] ∈ (elhrWTA T A₀ B₀).trans q cs) :
    q ∈ commInternalStates T A₀ B₀ := by
  rw [commInternalStates, Finset.mem_filter]
  cases h.2 <;> exact ⟨Finset.mem_univ _, rfl⟩

/-- Explicit iteration bound `N = |Q_int| * (|varsOf T| + 1)` guaranteeing Trio-equivalence between
`wtIter N` and the full automaton behaviour (`main.tex:1058-1062`). -/
@[expose] def commFixpointBound (T : NormTBox) (A₀ B₀ : ℕ) : ℕ :=
  (commInternalStates T A₀ B₀).card * ((varsOf T).card + 1)

/-- Polynomial bound `commFixpointBound T A₀ B₀ ≤ ((5 * |T| + 3)^3 + 1) * (|T| + 1)` (in fact
$O(|T|^4)$, matching `main.tex:1061`). -/
theorem commFixpointBound_le (T : NormTBox) (A₀ B₀ : ℕ) :
    commFixpointBound T A₀ B₀ ≤ ((5 * T.length + 3) ^ 3 + 1) * (T.length + 1) := by
  have hQ : (commInternalStates T A₀ B₀).card ≤
      Fintype.card (CommState (conceptsOf T A₀ B₀) (rolesOf T)) :=
    Finset.card_le_univ _
  have hC := card_conceptsOf_le T A₀ B₀
  have hR := card_rolesOf_le T
  have hV := card_varsOf_le T
  have hcard := card_commState_le (conceptsOf T A₀ B₀) (rolesOf T)
  have hsum : (conceptsOf T A₀ B₀).card + (rolesOf T).card + 1 ≤ 5 * T.length + 3 := by omega
  have hpow : ((conceptsOf T A₀ B₀).card + (rolesOf T).card + 1) ^ 3 ≤ (5 * T.length + 3) ^ 3 :=
    Nat.pow_le_pow_left hsum 3
  have h1 : (commInternalStates T A₀ B₀).card ≤ (5 * T.length + 3) ^ 3 + 1 := by omega
  exact Nat.mul_le_mul h1 (Nat.add_le_add_right hV 1)

/-- The layered ARA $\mathfrak{A}^{A_0 \sqsubseteq B_0}$ representing all provenance monomials for
$A_0 \sqsubseteq B_0$ (`main.tex:1073-1082`). -/
@[expose] noncomputable def elhrARA (T : NormTBox) (A₀ B₀ : ℕ) :
    ARA ℕ (LayerIdx (CommState (conceptsOf T A₀ B₀) (rolesOf T))
      (commFixpointBound T A₀ B₀)) :=
  (elhrWTA T A₀ B₀).toARA (commFixpointBound T A₀ B₀) (commInitState T A₀ B₀)

/-- `elhrARA` accepts the exact `commFixpointBound`-th iteration of `elhrWTA`, which is
Trio-equivalent to the full behaviour. -/
theorem elhrARA_language_trioEquiv (T : NormTBox) (A₀ B₀ : ℕ) :
    TrioEquiv (elhrARA T A₀ B₀).language
      ((elhrWTA T A₀ B₀).stateWeight (commInitState T A₀ B₀)) := by
  have hlang : (elhrARA T A₀ B₀).language =
      (elhrWTA T A₀ B₀).wtIter (commFixpointBound T A₀ B₀) (commInitState T A₀ B₀) :=
    (elhrWTA T A₀ B₀).toARA_language
      (elhrWTAWith_trans_eps T A₀ B₀ true IsTautState)
      (elhrWTAWith_exit_len T A₀ B₀ true IsTautState)
      (commFixpointBound T A₀ B₀) (commInitState T A₀ B₀)
  rw [hlang]
  exact (elhrWTA T A₀ B₀).wtIter_trioEquiv_stateWeight (by omega)
    (commInternalStates T A₀ B₀) (varsOf T)
    (elhrWTAWith_trans_eps T A₀ B₀ true IsTautState)
    (fun _ _ h => commInternalStates_mem h)
    (elhrWTAWith_exit_vars T A₀ B₀ true IsTautState)
    (commInitState T A₀ B₀)

/-- **Theorem 3** (`thm:ARAcorrect`, `main.tex:1084-1087`): $\mathcal{T} \models (A_0 \sqsubseteq
B_0, m)$ if and only if there is a word $\omega \in \mathcal{L}(\mathfrak{A}^{A_0 \sqsubseteq B_0})$
such that $[\omega] = m$. -/
theorem thm_ARAcorrect (T : NormTBox) (A₀ B₀ : ℕ) (m : TrioMonomial) :
    NormEntails T (.gci (.name A₀) (.name B₀)) m ↔
      ∃ w ∈ (elhrARA T A₀ B₀).language, trioRep w = m := by
  have htrio := (trioEquiv_iff.mp (elhrARA_language_trioEquiv T A₀ B₀)) m
  rw [htrio, ← thm_aut_prov T A₀ B₀ m]
  constructor
  · rintro ⟨ρ, hroot, w, hw, hrep⟩
    exact ⟨w, (WTA.mem_stateWeight_iff _).mpr ⟨ρ, hroot, hw⟩, hrep⟩
  · rintro ⟨w, hw, hrep⟩
    obtain ⟨ρ, hroot, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
    exact ⟨ρ, hroot, w, hrun, hrep⟩

/-- Explicit polynomial size bound on `elhrARA T A₀ B₀` in `T.length` (`main.tex:1079-1082`). -/
theorem elhrARA_size_poly (T : NormTBox) (A₀ B₀ : ℕ) :
    (elhrARA T A₀ B₀).size ≤
      ((((5 * T.length + 3) ^ 3 + 1) * (T.length + 1)) *
        ((5 * T.length + 3) ^ 3 + 1) + 1) *
      (2 + ((5 * T.length + 3) ^ 3 + 1) ^ 5 * 6) := by
  have h1 := (elhrWTA T A₀ B₀).toARA_size_le (commFixpointBound T A₀ B₀) (commInitState T A₀ B₀)
  have hC := card_conceptsOf_le T A₀ B₀
  have hR := card_rolesOf_le T
  have hsum : (conceptsOf T A₀ B₀).card + (rolesOf T).card + 1 ≤ 5 * T.length + 3 := by omega
  have hQ : Fintype.card (CommState (conceptsOf T A₀ B₀) (rolesOf T)) ≤
      (5 * T.length + 3) ^ 3 + 1 :=
    (card_commState_le _ _).trans (Nat.add_le_add_right (Nat.pow_le_pow_left hsum 3) 1)
  have hN := commFixpointBound_le T A₀ B₀
  have hmul1 : commFixpointBound T A₀ B₀ *
      Fintype.card (CommState (conceptsOf T A₀ B₀) (rolesOf T)) + 1 ≤
      ((((5 * T.length + 3) ^ 3 + 1) * (T.length + 1)) *
        ((5 * T.length + 3) ^ 3 + 1) + 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul hN hQ) 1
  have hpow5 : Fintype.card (CommState (conceptsOf T A₀ B₀) (rolesOf T)) ^ 5 ≤
      ((5 * T.length + 3) ^ 3 + 1) ^ 5 :=
    Nat.pow_le_pow_left hQ 5
  have hmul2 : 2 + Fintype.card (CommState (conceptsOf T A₀ B₀) (rolesOf T)) ^ 5 * 6 ≤
      2 + ((5 * T.length + 3) ^ 3 + 1) ^ 5 * 6 :=
    Nat.add_le_add_left (Nat.mul_le_mul_right 6 hpow5) 2
  exact h1.trans (Nat.mul_le_mul hmul1 hmul2)

end Papers.arxiv_2108_12774
