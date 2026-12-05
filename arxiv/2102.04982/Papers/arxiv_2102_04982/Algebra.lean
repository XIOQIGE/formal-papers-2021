module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Witczak, "Negotiation sets: a
   general framework", arXiv:2102.04982, https://arxiv.org/abs/2102.04982. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04982.Basic

/-!
# Negotiation Sets: Algebraic Properties and Special Elements

This module formalizes the algebraic laws, counterexamples to distributivity and absorption,
and distinguished elements (empty, universal, half-empty, and point negotiation sets) for binary
minimalization (`⊙`) and relative maximalization (`⊕`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_04982.relativeMaximalization_self`,
  `Papers.arxiv_2102_04982.minimalization_self`,
  `Papers.arxiv_2102_04982.minimalization_comm`,
  `Papers.arxiv_2102_04982.relativeMaximalization_comm`,
  `Papers.arxiv_2102_04982.relativeMaximalization_minimalization_self`,
  `Papers.arxiv_2102_04982.minimalization_relativeMaximalization_absorption`,
  `Papers.arxiv_2102_04982.minimalization_assoc`,
  `Papers.arxiv_2102_04982.relativeMaximalization_assoc_eq`,
  `Papers.arxiv_2102_04982.relativeMaximalization_assoc`,
  `Papers.arxiv_2102_04982.algebraicProperties_hold`: idempotence, commutativity,
  `⊕⊙`-absorption, and associativity for `⊙` and `⊕`.
* `Papers.arxiv_2102_04982.not_forall_relativeMaximalization_minimalization_distrib`,
  `Papers.arxiv_2102_04982.not_forall_minimalization_relativeMaximalization_distrib`,
  `Papers.arxiv_2102_04982.not_forall_minimalization_relativeMaximalization_absorption`,
  `Papers.arxiv_2102_04982.algebraicProperties_fail`,
  `Papers.arxiv_2102_04982.distributivity_counterexample_one`,
  `Papers.arxiv_2102_04982.distributivity_counterexample_two`,
  `Papers.arxiv_2102_04982.absorption_counterexample`: universal refutations of both
  distributive laws and `⊙⊕`-absorption on every nonempty universe, together with the multi-element
  counterexamples from the paper.
* `Papers.arxiv_2102_04982.emptyN`, `Papers.arxiv_2102_04982.univN`,
  `Papers.arxiv_2102_04982.zeroone_laws`: empty and universal negotiation sets and their
  interaction with `⊙` and `⊕`.
* `Papers.arxiv_2102_04982.halfEmpty`, `Papers.arxiv_2102_04982.halfEmpty_laws`: the
  half-empty negotiation set `[∅, X]` acting as an absorbing element for `⊙` and an identity
  for `⊕`.
* `Papers.arxiv_2102_04982.pointHalf`, `Papers.arxiv_2102_04982.pointOne`,
  `Papers.arxiv_2102_04982.negotiationPoints_laws`: negotiation points and their binary `⊕` and
  `⊙` identities on distinct points.

## Source correspondence

Corresponds to Section 2.2 (algebraic properties holding and failing for `⊙` and `⊕`, empty and
universal negotiation sets, half-empty negotiation set, and negotiation points) of Tomasz Witczak,
*Negotiation sets: a general framework* (`arXiv:2102.04982`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04982

open scoped Papers.arxiv_2102_04982

/-! ### Algebraic laws holding for `⊙` and `⊕` -/

/-- Idempotence of binary relative maximalization: `A ⊕ A = A`. -/
@[simp]
theorem relativeMaximalization_self {X : Type*} (A : NegotiationSet X) :
    (A ⊕ A) = A := by
  ext x
  · simp only [relativeMaximalization_necessity, Set.union_self, Set.inter_self,
      Set.mem_inter_iff]
    exact ⟨And.left, fun h ↦ ⟨h, A.necessity_subset h⟩⟩
  · simp

/-- Idempotence of binary minimalization: `A ⊙ A = A`. -/
@[simp]
theorem minimalization_self {X : Type*} (A : NegotiationSet X) :
    A ⊙ A = A := by
  ext x <;> simp

/-- Commutativity of binary minimalization: `A ⊙ B = B ⊙ A`. -/
theorem minimalization_comm {X : Type*} (A B : NegotiationSet X) :
    A ⊙ B = B ⊙ A := by
  ext x <;> simp [and_comm, or_comm]

/-- Commutativity of binary relative maximalization: `A ⊕ B = B ⊕ A`. -/
theorem relativeMaximalization_comm {X : Type*} (A B : NegotiationSet X) :
    (A ⊕ B) = B ⊕ A := by
  ext x <;> simp [and_comm, or_comm]

/-- Left `⊕⊙`-absorption law: `A ⊕ (A ⊙ B) = A`. -/
@[simp]
theorem relativeMaximalization_minimalization_self {X : Type*} (A B : NegotiationSet X) :
    (A ⊕ (A ⊙ B)) = A := by
  ext x
  · have hA : x ∈ A.necessity → x ∈ A.admissibility := fun h ↦ A.necessity_subset h
    simp only [relativeMaximalization_necessity, minimalization_necessity,
      minimalization_admissibility, Set.mem_inter_iff, Set.mem_union]
    tauto
  · simp only [relativeMaximalization_admissibility, minimalization_admissibility,
      Set.mem_inter_iff, Set.mem_union]
    tauto

/-- Right `⊕⊙`-absorption law: `(A ⊙ B) ⊕ A = A`. -/
@[simp]
theorem minimalization_relativeMaximalization_absorption {X : Type*} (A B : NegotiationSet X) :
    ((A ⊙ B) ⊕ A) = A := by
  rw [relativeMaximalization_comm, relativeMaximalization_minimalization_self]

/-- Associativity of binary minimalization: `(A ⊙ B) ⊙ C = A ⊙ (B ⊙ C)`. -/
theorem minimalization_assoc {X : Type*} (A B C : NegotiationSet X) :
    (A ⊙ B) ⊙ C = A ⊙ (B ⊙ C) := by
  ext x <;> simp [and_assoc, or_assoc]

/-- Symmetric normal form for the three-fold relative maximalization `(A ⊕ B) ⊕ C`. -/
theorem relativeMaximalization_assoc_eq {X : Type*} (A B C : NegotiationSet X) :
    ((A ⊕ B) ⊕ C) =
      ⟨(A.necessity ∪ B.necessity ∪ C.necessity) ∩
         (A.admissibility ∩ B.admissibility ∩ C.admissibility),
       A.admissibility ∩ B.admissibility ∩ C.admissibility,
       Set.inter_subset_right⟩ := by
  ext x
  · simp only [relativeMaximalization_necessity, relativeMaximalization_admissibility,
      Set.mem_inter_iff, Set.mem_union]
    tauto
  · simp [and_assoc]

/-- Associativity of binary relative maximalization: `(A ⊕ B) ⊕ C = A ⊕ (B ⊕ C)`. -/
theorem relativeMaximalization_assoc {X : Type*} (A B C : NegotiationSet X) :
    ((A ⊕ B) ⊕ C) = A ⊕ (B ⊕ C) := by
  ext x
  · simp only [relativeMaximalization_necessity, relativeMaximalization_admissibility,
      Set.mem_inter_iff, Set.mem_union]
    tauto
  · simp [and_assoc]

/-- Summary of algebraic laws holding for `⊙` and `⊕`: idempotence, commutativity,
`⊕⊙`-absorption, and associativity. -/
theorem algebraicProperties_hold {X : Type*} (A B C : NegotiationSet X) :
    ((A ⊕ A) = A ∧ A ⊙ A = A) ∧
    (A ⊙ B = B ⊙ A ∧ (A ⊕ B) = B ⊕ A) ∧
    ((A ⊕ (A ⊙ B)) = A) ∧
    ((A ⊙ B) ⊙ C = A ⊙ (B ⊙ C) ∧ ((A ⊕ B) ⊕ C) = A ⊕ (B ⊕ C)) :=
  ⟨⟨relativeMaximalization_self A, minimalization_self A⟩,
   ⟨minimalization_comm A B, relativeMaximalization_comm A B⟩,
   relativeMaximalization_minimalization_self A B,
   ⟨minimalization_assoc A B C, relativeMaximalization_assoc A B C⟩⟩

/-! ### Failure of distributivity and `⊙⊕`-absorption -/

/-- Relative maximalization does not distribute over minimalization on any nonempty universe. -/
theorem not_forall_relativeMaximalization_minimalization_distrib
    {X : Type*} [Nonempty X] :
    ¬ ∀ A B C : NegotiationSet X, (A ⊕ (B ⊙ C)) = (A ⊕ B) ⊙ (A ⊕ C) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro h
  let A : NegotiationSet X := ⟨{x₀}, {x₀}, Set.Subset.rfl⟩
  let B : NegotiationSet X := ⟨∅, ∅, Set.Subset.rfl⟩
  let C : NegotiationSet X := ⟨∅, {x₀}, Set.empty_subset _⟩
  have heq := congrArg NegotiationSet.necessity (h A B C)
  have hx : x₀ ∈ (A ⊕ (B ⊙ C)).necessity := by simp [A, B, C]
  rw [heq] at hx
  simp [A, B] at hx

/-- Minimalization does not distribute over relative maximalization on any nonempty universe. -/
theorem not_forall_minimalization_relativeMaximalization_distrib
    {X : Type*} [Nonempty X] :
    ¬ ∀ A B C : NegotiationSet X, (A ⊙ (B ⊕ C)) = (A ⊙ B) ⊕ (A ⊙ C) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro h
  let A : NegotiationSet X := ⟨{x₀}, {x₀}, Set.Subset.rfl⟩
  let B : NegotiationSet X := ⟨∅, ∅, Set.Subset.rfl⟩
  have heq := congrArg NegotiationSet.necessity (h A B A)
  have hx : x₀ ∈ ((A ⊙ B) ⊕ (A ⊙ A)).necessity := by simp [A, B]
  rw [← heq] at hx
  simp [A, B] at hx

/-- The `⊙⊕`-absorption law `A ⊙ (A ⊕ B) = A` fails on every nonempty universe. -/
theorem not_forall_minimalization_relativeMaximalization_absorption
    {X : Type*} [Nonempty X] :
    ¬ ∀ A B : NegotiationSet X, (A ⊙ (A ⊕ B)) = A := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro h
  let A : NegotiationSet X := ⟨{x₀}, {x₀}, Set.Subset.rfl⟩
  let B : NegotiationSet X := ⟨∅, ∅, Set.Subset.rfl⟩
  have heq := congrArg NegotiationSet.necessity (h A B)
  have hx : x₀ ∈ A.necessity := by simp [A]
  rw [← heq] at hx
  simp [A, B] at hx

/-- Summary of algebraic laws failing for `⊙` and `⊕` on every nonempty universe: both
distributive laws and `⊙⊕`-absorption. -/
theorem algebraicProperties_fail {X : Type*} [Nonempty X] :
    (¬ ∀ A B C : NegotiationSet X, (A ⊕ (B ⊙ C)) = (A ⊕ B) ⊙ (A ⊕ C)) ∧
    (¬ ∀ A B C : NegotiationSet X, (A ⊙ (B ⊕ C)) = (A ⊙ B) ⊕ (A ⊙ C)) ∧
    (¬ ∀ A B : NegotiationSet X, (A ⊙ (A ⊕ B)) = A) :=
  ⟨not_forall_relativeMaximalization_minimalization_distrib,
   not_forall_minimalization_relativeMaximalization_distrib,
   not_forall_minimalization_relativeMaximalization_absorption⟩

/-- Five-element counterexample to `A ⊕ (B ⊙ C) = (A ⊕ B) ⊙ (A ⊕ C)` with `A = [{x}, {a, x}]`,
`B = [{b}, {b, d}]`, and `C = [{c}, {c, x}]`. -/
theorem distributivity_counterexample_one {X : Type*} {a b c d x : X}
    (h : [a, b, c, d, x].Nodup) :
    let A : NegotiationSet X := ⟨{x}, {a, x}, by simp⟩
    let B : NegotiationSet X := ⟨{b}, {b, d}, by simp⟩
    let C : NegotiationSet X := ⟨{c}, {c, x}, by simp⟩
    (A ⊕ (B ⊙ C)) ≠ (A ⊕ B) ⊙ (A ⊕ C) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  rcases h with ⟨⟨hab, hac, had, hax⟩, ⟨hbc, _, hbx⟩, _, hdx⟩
  intro A B C heq
  have hBC : B ⊙ C = ⟨∅, {b, c, d, x}, Set.empty_subset _⟩ := by
    ext z <;> simp [B, C] <;> grind
  have hLHS : (A ⊕ (B ⊙ C)) = ⟨{x}, {x}, Set.Subset.rfl⟩ := by
    rw [hBC]
    ext z <;> simp [A]; grind
  have hAB : (A ⊕ B) = ⟨∅, ∅, Set.Subset.rfl⟩ := by
    ext z <;> simp [A, B] <;> grind
  have hAC : (A ⊕ C) = ⟨{x}, {x}, Set.Subset.rfl⟩ := by
    ext z <;> simp [A, C] <;> grind
  have hRHS : (A ⊕ B) ⊙ (A ⊕ C) = ⟨∅, {x}, Set.empty_subset _⟩ := by
    rw [hAB, hAC]
    ext z <;> simp
  rw [hLHS, hRHS] at heq
  have hx : x ∈ (⟨{x}, {x}, Set.Subset.rfl⟩ : NegotiationSet X).necessity := rfl
  rw [heq] at hx
  exact hx

/-- Four-element counterexample to `A ⊙ (B ⊕ C) = (A ⊙ B) ⊕ (A ⊙ C)` with `A = [{a}, {a}]`,
`B = [{x}, {x, b}]`, and `C = [{x, a}, {x, a, c}]`. -/
theorem distributivity_counterexample_two {X : Type*} {a b c x : X}
    (h : [a, b, c, x].Nodup) :
    let A : NegotiationSet X := ⟨{a}, {a}, Set.Subset.rfl⟩
    let B : NegotiationSet X := ⟨{x}, {x, b}, by simp⟩
    let C : NegotiationSet X := ⟨{x, a}, {x, a, c}, by simp [Set.insert_subset_iff]⟩
    (A ⊙ (B ⊕ C)) ≠ (A ⊙ B) ⊕ (A ⊙ C) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  rcases h with ⟨⟨hab, _, hax⟩, ⟨hbc, hbx⟩, _⟩
  intro A B C heq
  have hAB : A ⊙ B = ⟨∅, {a, x, b}, Set.empty_subset _⟩ := by
    ext z <;> simp [A, B] <;> grind
  have hAC : A ⊙ C = ⟨{a}, {x, a, c}, by simp⟩ := by
    ext z <;> simp [A, C]
  have hRHS : ((A ⊙ B) ⊕ (A ⊙ C)) = ⟨{a}, {a, x}, by simp⟩ := by
    rw [hAB, hAC]
    ext z <;> simp; grind
  have hBC : (B ⊕ C) = ⟨{x}, {x}, Set.Subset.rfl⟩ := by
    ext z <;> simp [B, C] <;> grind
  have hLHS : A ⊙ (B ⊕ C) = ⟨∅, {a, x}, Set.empty_subset _⟩ := by
    rw [hBC]
    ext z <;> simp [A] <;> grind
  rw [hLHS, hRHS] at heq
  have ha : a ∈ (⟨{a}, {a, x}, by simp⟩ : NegotiationSet X).necessity := rfl
  rw [← heq] at ha
  exact ha

/-- Two-element counterexample to `A ⊙ (A ⊕ B) = A` with `A = [{x}, {x}]` and
`B = [{b}, {b}]`. -/
theorem absorption_counterexample {X : Type*} {b x : X} (hbx : b ≠ x) :
    let A : NegotiationSet X := ⟨{x}, {x}, Set.Subset.rfl⟩
    let B : NegotiationSet X := ⟨{b}, {b}, Set.Subset.rfl⟩
    (A ⊙ (A ⊕ B)) ≠ A := by
  intro A B heq
  have hAB : (A ⊕ B) = ⟨∅, ∅, Set.Subset.rfl⟩ := by
    ext z <;> simp [A, B, hbx.symm]
  have hLHS : A ⊙ (A ⊕ B) = ⟨∅, {x}, Set.empty_subset _⟩ := by
    rw [hAB]
    ext z <;> simp [A]
  rw [hLHS] at heq
  have hx : x ∈ A.necessity := rfl
  rw [← heq] at hx
  exact hx

/-! ### Empty and universal negotiation sets -/

/-- The empty negotiation set `∅_N = [∅, ∅]`. -/
def emptyN {X : Type*} : NegotiationSet X :=
  ⟨∅, ∅, Set.Subset.rfl⟩

/-- Necessity range of `emptyN`. -/
@[simp, grind =]
theorem emptyN_necessity {X : Type*} : (emptyN : NegotiationSet X).necessity = ∅ := rfl

/-- Admissibility range of `emptyN`. -/
@[simp, grind =]
theorem emptyN_admissibility {X : Type*} : (emptyN : NegotiationSet X).admissibility = ∅ := rfl

/-- `emptyN` coincides with the lattice bottom `⊥`. -/
theorem emptyN_eq_bot {X : Type*} : (emptyN : NegotiationSet X) = ⊥ := rfl

/-- The universal negotiation set `X_N = [X, X]`. -/
def univN {X : Type*} : NegotiationSet X :=
  ⟨Set.univ, Set.univ, Set.Subset.rfl⟩

/-- Necessity range of `univN`. -/
@[simp, grind =]
theorem univN_necessity {X : Type*} : (univN : NegotiationSet X).necessity = Set.univ := rfl

/-- Admissibility range of `univN`. -/
@[simp, grind =]
theorem univN_admissibility {X : Type*} :
    (univN : NegotiationSet X).admissibility = Set.univ := rfl

/-- `univN` coincides with the lattice top `⊤`. -/
theorem univN_eq_top {X : Type*} : (univN : NegotiationSet X) = ⊤ := rfl

/-- Minimalization with `univN` preserves necessity and expands admissibility to `Set.univ`. -/
theorem minimalization_univN {X : Type*} (A : NegotiationSet X) :
    A ⊙ univN = ⟨A.necessity, Set.univ, Set.subset_univ _⟩ := by
  ext x <;> simp

/-- Minimalization with `emptyN` empties necessity and preserves admissibility. -/
theorem minimalization_emptyN {X : Type*} (A : NegotiationSet X) :
    A ⊙ emptyN = ⟨∅, A.admissibility, Set.empty_subset _⟩ := by
  ext x <;> simp

/-- Relative maximalization with `univN` collapses both ranges to `A.admissibility`. -/
theorem relativeMaximalization_univN {X : Type*} (A : NegotiationSet X) :
    (A ⊕ univN) = ⟨A.admissibility, A.admissibility, Set.Subset.rfl⟩ := by
  ext x <;> simp

/-- Relative maximalization with `emptyN` yields `emptyN`. -/
theorem relativeMaximalization_emptyN {X : Type*} (A : NegotiationSet X) :
    (A ⊕ emptyN) = emptyN := by
  ext x <;> simp

/-- Combined identities for `emptyN` and `univN` under `⊙` and `⊕`. -/
theorem zeroone_laws {X : Type*} (A : NegotiationSet X) :
    (A ⊙ univN = ⟨A.necessity, Set.univ, Set.subset_univ _⟩) ∧
    (A ⊙ emptyN = ⟨∅, A.admissibility, Set.empty_subset _⟩) ∧
    ((A ⊕ univN) = ⟨A.admissibility, A.admissibility, Set.Subset.rfl⟩) ∧
    ((A ⊕ emptyN) = emptyN) :=
  ⟨minimalization_univN A, minimalization_emptyN A,
   relativeMaximalization_univN A, relativeMaximalization_emptyN A⟩

/-! ### The half-empty negotiation set -/

/-- The half-empty negotiation set `X_P = [∅, X]`. -/
def halfEmpty {X : Type*} : NegotiationSet X :=
  ⟨∅, Set.univ, Set.empty_subset _⟩

/-- Necessity range of `halfEmpty`. -/
@[simp, grind =]
theorem halfEmpty_necessity {X : Type*} : (halfEmpty : NegotiationSet X).necessity = ∅ := rfl

/-- Admissibility range of `halfEmpty`. -/
@[simp, grind =]
theorem halfEmpty_admissibility {X : Type*} :
    (halfEmpty : NegotiationSet X).admissibility = Set.univ := rfl

/-- Right absorption of `halfEmpty` under `⊙`: `A ⊙ halfEmpty = halfEmpty`. -/
@[simp]
theorem minimalization_halfEmpty {X : Type*} (A : NegotiationSet X) :
    A ⊙ halfEmpty = halfEmpty := by
  ext x <;> simp

/-- Left absorption of `halfEmpty` under `⊙`: `halfEmpty ⊙ A = halfEmpty`. -/
@[simp]
theorem halfEmpty_minimalization {X : Type*} (A : NegotiationSet X) :
    halfEmpty ⊙ A = halfEmpty := by
  rw [minimalization_comm, minimalization_halfEmpty]

/-- Right identity of `halfEmpty` under `⊕`: `A ⊕ halfEmpty = A`. -/
@[simp]
theorem relativeMaximalization_halfEmpty {X : Type*} (A : NegotiationSet X) :
    (A ⊕ halfEmpty) = A := by
  ext x
  · simp only [relativeMaximalization_necessity, halfEmpty_necessity, halfEmpty_admissibility,
      Set.union_empty, Set.inter_univ, Set.mem_inter_iff]
    exact ⟨And.left, fun h ↦ ⟨h, A.necessity_subset h⟩⟩
  · simp

/-- Left identity of `halfEmpty` under `⊕`: `halfEmpty ⊕ A = A`. -/
@[simp]
theorem halfEmpty_relativeMaximalization {X : Type*} (A : NegotiationSet X) :
    (halfEmpty ⊕ A) = A := by
  rw [relativeMaximalization_comm, relativeMaximalization_halfEmpty]

/-- Combined identities for the half-empty negotiation set `halfEmpty` under `⊙` and `⊕`. -/
theorem halfEmpty_laws {X : Type*} (A : NegotiationSet X) :
    (A ⊙ halfEmpty = halfEmpty) ∧ ((A ⊕ halfEmpty) = A) :=
  ⟨minimalization_halfEmpty A, relativeMaximalization_halfEmpty A⟩

/-! ### Negotiation points -/

/-- Half-admissible negotiation point `x_{0.5} = [∅, {x}]`. -/
def pointHalf {X : Type*} (x : X) : NegotiationSet X :=
  ⟨∅, {x}, Set.empty_subset _⟩

/-- Necessity range of `pointHalf x`. -/
@[simp, grind =]
theorem pointHalf_necessity {X : Type*} (x : X) : (pointHalf x).necessity = ∅ := rfl

/-- Admissibility range of `pointHalf x`. -/
@[simp, grind =]
theorem pointHalf_admissibility {X : Type*} (x : X) : (pointHalf x).admissibility = {x} := rfl

/-- Necessary negotiation point `x_1 = [{x}, {x}]`. -/
def pointOne {X : Type*} (x : X) : NegotiationSet X :=
  ⟨{x}, {x}, Set.Subset.rfl⟩

/-- Necessity range of `pointOne x`. -/
@[simp, grind =]
theorem pointOne_necessity {X : Type*} (x : X) : (pointOne x).necessity = {x} := rfl

/-- Admissibility range of `pointOne x`. -/
@[simp, grind =]
theorem pointOne_admissibility {X : Type*} (x : X) : (pointOne x).admissibility = {x} := rfl

/-- Relative maximalization of two distinct half-admissible points is `emptyN`. -/
theorem pointHalf_relativeMaximalization_pointHalf {X : Type*} {x y : X} (hxy : x ≠ y) :
    (pointHalf x ⊕ pointHalf y) = emptyN := by
  ext z <;> simp [hxy]

/-- Relative maximalization of distinct `pointHalf x` and `pointOne y` is `emptyN`. -/
theorem pointHalf_relativeMaximalization_pointOne {X : Type*} {x y : X} (hxy : x ≠ y) :
    (pointHalf x ⊕ pointOne y) = emptyN := by
  ext z <;> simp [hxy]

/-- Relative maximalization of distinct `pointOne x` and `pointHalf y` is `emptyN`. -/
theorem pointOne_relativeMaximalization_pointHalf {X : Type*} {x y : X} (hxy : x ≠ y) :
    (pointOne x ⊕ pointHalf y) = emptyN := by
  ext z <;> simp [hxy]

/-- Relative maximalization of two distinct necessary points is `emptyN`. -/
theorem pointOne_relativeMaximalization_pointOne {X : Type*} {x y : X} (hxy : x ≠ y) :
    (pointOne x ⊕ pointOne y) = emptyN := by
  ext z <;> simp [hxy]

/-- Minimalization of two half-admissible points yields `[∅, {x, y}]`. -/
theorem pointHalf_minimalization_pointHalf {X : Type*} (x y : X) :
    pointHalf x ⊙ pointHalf y = ⟨∅, {x, y}, Set.empty_subset _⟩ := by
  ext z <;> simp [or_comm]

/-- Minimalization of `pointHalf x` and `pointOne y` yields `[∅, {x, y}]`. -/
theorem pointHalf_minimalization_pointOne {X : Type*} (x y : X) :
    pointHalf x ⊙ pointOne y = ⟨∅, {x, y}, Set.empty_subset _⟩ := by
  ext z <;> simp [or_comm]

/-- Minimalization of `pointOne x` and `pointHalf y` yields `[∅, {x, y}]`. -/
theorem pointOne_minimalization_pointHalf {X : Type*} (x y : X) :
    pointOne x ⊙ pointHalf y = ⟨∅, {x, y}, Set.empty_subset _⟩ := by
  ext z <;> simp [or_comm]

/-- Minimalization of two distinct necessary points yields `[∅, {x, y}]`. -/
theorem pointOne_minimalization_pointOne {X : Type*} {x y : X} (hxy : x ≠ y) :
    pointOne x ⊙ pointOne y = ⟨∅, {x, y}, Set.empty_subset _⟩ := by
  ext z <;> simp [hxy, or_comm]

/-- Combined identities for distinct negotiation points under `⊕` and `⊙`. -/
theorem negotiationPoints_laws {X : Type*} {x y : X} (hxy : x ≠ y) :
    ((pointHalf x ⊕ pointHalf y) = emptyN ∧
     (pointHalf x ⊕ pointOne y) = emptyN ∧
     (pointOne x ⊕ pointHalf y) = emptyN ∧
     (pointOne x ⊕ pointOne y) = emptyN) ∧
    (pointHalf x ⊙ pointHalf y = ⟨∅, {x, y}, Set.empty_subset _⟩ ∧
     pointHalf x ⊙ pointOne y = ⟨∅, {x, y}, Set.empty_subset _⟩ ∧
     pointOne x ⊙ pointHalf y = ⟨∅, {x, y}, Set.empty_subset _⟩ ∧
     pointOne x ⊙ pointOne y = ⟨∅, {x, y}, Set.empty_subset _⟩) :=
  ⟨⟨pointHalf_relativeMaximalization_pointHalf hxy,
    pointHalf_relativeMaximalization_pointOne hxy,
    pointOne_relativeMaximalization_pointHalf hxy,
    pointOne_relativeMaximalization_pointOne hxy⟩,
   ⟨pointHalf_minimalization_pointHalf x y,
    pointHalf_minimalization_pointOne x y,
    pointOne_minimalization_pointHalf x y,
    pointOne_minimalization_pointOne hxy⟩⟩

end Papers.arxiv_2102_04982
