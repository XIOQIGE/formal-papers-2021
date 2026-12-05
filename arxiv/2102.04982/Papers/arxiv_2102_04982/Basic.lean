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

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

/-!
# Negotiation Sets: Basic Definitions, Operations, and De Morgan Inequalities

This module formalizes the foundational theory of negotiation sets (ordered pairs `[A¹, A²]` of
subsets of a universe `X` satisfying `A¹ ⊆ A²`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_04982.NegotiationSet`: negotiation sets on a type `X`, with extensionality
  and projection API.
* `Papers.arxiv_2102_04982.SubNecessity` (`⊆¹`), `Papers.arxiv_2102_04982.SubAdmissibility`
  (`⊆²`), `PartialOrder`, `Neg`, `SDiff`: inclusion, weaker componentwise inclusions,
  complement, and difference.
* `Papers.arxiv_2102_04982.iUnion`, `Papers.arxiv_2102_04982.iInter`,
  `Papers.arxiv_2102_04982.sUnion`, `Papers.arxiv_2102_04982.sInter`, `Lattice`,
  `BoundedOrder`: binary and generalized unions and intersections.
* `Papers.arxiv_2102_04982.iMinimalization`, `Papers.arxiv_2102_04982.minimalization` (`⊙`),
  `Papers.arxiv_2102_04982.iRelativeMaximalization`,
  `Papers.arxiv_2102_04982.relativeMaximalization` (`⊕`): generalized and binary minimalization
  and relative maximalization of necessities, together with `rawIMinimalizationPair` showing
  why nonemptiness of the index type is required for generalized minimalization.
* `Papers.arxiv_2102_04982.iMinimalization_subset_iUnion`,
  `Papers.arxiv_2102_04982.iInter_subset_iRelativeMaximalization`,
  `Papers.arxiv_2102_04982.deMorgan_iMinimalization_iRelativeMaximalization`: order bounds and
  weak De Morgan inclusions between minimalization and relative maximalization.

## Source correspondence

Corresponds to Section 2.1 (definitions of negotiation sets, set operations, minimalization,
relative maximalization, weaker inclusions, order comparison lemma, and multi-agent De Morgan
theorem) of Tomasz Witczak, *Negotiation sets: a general framework* (`arXiv:2102.04982`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04982

/-! ### Definition of negotiation sets -/

/-- A negotiation set on a universe `X` consists of a range of necessity `necessity` and a range
of admissibility `admissibility` such that `necessity ⊆ admissibility`. -/
@[ext]
structure NegotiationSet (X : Type*) where
  /-- The range of necessity (obligatory elements). -/
  necessity : Set X
  /-- The range of admissibility (allowable elements). -/
  admissibility : Set X
  /-- Every necessary element is admissible. -/
  necessity_subset : necessity ⊆ admissibility

namespace NegotiationSet

/-- Eta rule for `NegotiationSet`. -/
@[simp]
theorem eta {X : Type*} (A : NegotiationSet X) :
    ⟨A.necessity, A.admissibility, A.necessity_subset⟩ = A := rfl

/-- Projection of `necessity` from `NegotiationSet.mk`. -/
@[simp]
theorem mk_necessity {X : Type*} (n a : Set X) (h : n ⊆ a) :
    (⟨n, a, h⟩ : NegotiationSet X).necessity = n := rfl

/-- Projection of `admissibility` from `NegotiationSet.mk`. -/
@[simp]
theorem mk_admissibility {X : Type*} (n a : Set X) (h : n ⊆ a) :
    (⟨n, a, h⟩ : NegotiationSet X).admissibility = a := rfl

/-- Every element in the necessity range of a negotiation set belongs to its admissibility
range. -/
theorem mem_necessity_of_mem {X : Type*} {A : NegotiationSet X} {x : X}
    (hx : x ∈ A.necessity) : x ∈ A.admissibility :=
  A.necessity_subset hx

end NegotiationSet

/-! ### Inclusion, weaker inclusions, complement, and difference -/

/-- Componentwise inclusion on negotiation sets: `A ⊆ B` iff `A.necessity ⊆ B.necessity` and
`A.admissibility ⊆ B.admissibility`. -/
instance {X : Type*} : HasSubset (NegotiationSet X) where
  Subset A B := A.necessity ⊆ B.necessity ∧ A.admissibility ⊆ B.admissibility

/-- Definitional equality for inclusion of negotiation sets. -/
theorem subset_def {X : Type*} (A B : NegotiationSet X) :
    (A ⊆ B) = (A.necessity ⊆ B.necessity ∧ A.admissibility ⊆ B.admissibility) := rfl

/-- Characterization of inclusion of negotiation sets in terms of necessity and admissibility. -/
@[simp, grind =]
theorem subset_iff {X : Type*} (A B : NegotiationSet X) :
    A ⊆ B ↔ A.necessity ⊆ B.necessity ∧ A.admissibility ⊆ B.admissibility := Iff.rfl

/-- Partial order on negotiation sets induced by componentwise inclusion. -/
instance {X : Type*} : PartialOrder (NegotiationSet X) where
  le := (· ⊆ ·)
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ :=
    NegotiationSet.ext (Set.Subset.antisymm h₁.1 h₂.1) (Set.Subset.antisymm h₁.2 h₂.2)

/-- Characterization of `≤` on negotiation sets as `⊆`. -/
@[simp, grind =]
theorem le_iff_subset {X : Type*} (A B : NegotiationSet X) : A ≤ B ↔ A ⊆ B := Iff.rfl

/-- Weaker inclusion comparing necessity ranges: `A ⊆¹ B` iff `A.necessity ⊆ B.necessity`. -/
def SubNecessity {X : Type*} (A B : NegotiationSet X) : Prop :=
  A.necessity ⊆ B.necessity

/-- Infix notation `⊆¹` for inclusion of necessity ranges. -/
scoped infix:50 " ⊆¹ " => SubNecessity

/-- Characterization of `⊆¹` in terms of necessity ranges. -/
@[simp, grind =]
theorem subNecessity_def {X : Type*} (A B : NegotiationSet X) :
    (A ⊆¹ B) ↔ A.necessity ⊆ B.necessity := Iff.rfl

/-- Reflexivity of `⊆¹`. -/
@[refl]
theorem subNecessity_refl {X : Type*} (A : NegotiationSet X) : A ⊆¹ A :=
  Set.Subset.rfl

/-- Transitivity of `⊆¹`. -/
theorem subNecessity_trans {X : Type*} {A B C : NegotiationSet X}
    (h₁ : A ⊆¹ B) (h₂ : B ⊆¹ C) : A ⊆¹ C :=
  h₁.trans h₂

/-- Weaker inclusion comparing admissibility ranges: `A ⊆² B` iff
`A.admissibility ⊆ B.admissibility`. -/
def SubAdmissibility {X : Type*} (A B : NegotiationSet X) : Prop :=
  A.admissibility ⊆ B.admissibility

/-- Infix notation `⊆²` for inclusion of admissibility ranges. -/
scoped infix:50 " ⊆² " => SubAdmissibility

/-- Characterization of `⊆²` in terms of admissibility ranges. -/
@[simp, grind =]
theorem subAdmissibility_def {X : Type*} (A B : NegotiationSet X) :
    (A ⊆² B) ↔ A.admissibility ⊆ B.admissibility := Iff.rfl

/-- Reflexivity of `⊆²`. -/
@[refl]
theorem subAdmissibility_refl {X : Type*} (A : NegotiationSet X) : A ⊆² A :=
  Set.Subset.rfl

/-- Transitivity of `⊆²`. -/
theorem subAdmissibility_trans {X : Type*} {A B C : NegotiationSet X}
    (h₁ : A ⊆² B) (h₂ : B ⊆² C) : A ⊆² C :=
  h₁.trans h₂

/-- Full inclusion of negotiation sets is equivalent to the conjunction of `⊆¹` and `⊆²`. -/
theorem subset_iff_subNecessity_and_subAdmissibility {X : Type*} (A B : NegotiationSet X) :
    A ⊆ B ↔ (A ⊆¹ B) ∧ (A ⊆² B) := Iff.rfl

/-- Complement of a negotiation set: `-A = [A.admissibilityᶜ, A.necessityᶜ]`. -/
instance {X : Type*} : Neg (NegotiationSet X) where
  neg A := ⟨A.admissibilityᶜ, A.necessityᶜ, Set.compl_subset_compl.mpr A.necessity_subset⟩

/-- The necessity range of `-A` is the complement of `A.admissibility`. -/
@[simp, grind =]
theorem neg_necessity {X : Type*} (A : NegotiationSet X) :
    (-A).necessity = A.admissibilityᶜ := rfl

/-- The admissibility range of `-A` is the complement of `A.necessity`. -/
@[simp, grind =]
theorem neg_admissibility {X : Type*} (A : NegotiationSet X) :
    (-A).admissibility = A.necessityᶜ := rfl

/-- Double complement of a negotiation set. -/
@[simp, grind =]
theorem neg_neg {X : Type*} (A : NegotiationSet X) : -(-A) = A :=
  NegotiationSet.ext (compl_compl _) (compl_compl _)

/-- Complement reverses inclusion of negotiation sets. -/
theorem neg_subset_neg_iff {X : Type*} (A B : NegotiationSet X) :
    -A ⊆ -B ↔ B ⊆ A := by
  simp [subset_iff, and_comm]

/-- Complement swaps `⊆¹` and `⊆²`. -/
theorem neg_subNecessity_neg_iff {X : Type*} (A B : NegotiationSet X) :
    (-A ⊆¹ -B) ↔ (B ⊆² A) :=
  Set.compl_subset_compl

/-- Complement swaps `⊆²` and `⊆¹`. -/
theorem neg_subAdmissibility_neg_iff {X : Type*} (A B : NegotiationSet X) :
    (-A ⊆² -B) ↔ (B ⊆¹ A) :=
  Set.compl_subset_compl

/-- Difference of negotiation sets:
`A \ B = [A.necessity \ B.admissibility, A.admissibility \ B.necessity]`. -/
instance {X : Type*} : SDiff (NegotiationSet X) where
  sdiff A B :=
    ⟨A.necessity \ B.admissibility, A.admissibility \ B.necessity,
      Set.sdiff_subset_sdiff A.necessity_subset B.necessity_subset⟩

/-- The necessity range of `A \ B` is `A.necessity \ B.admissibility`. -/
@[simp, grind =]
theorem sdiff_necessity {X : Type*} (A B : NegotiationSet X) :
    (A \ B).necessity = A.necessity \ B.admissibility := rfl

/-- The admissibility range of `A \ B` is `A.admissibility \ B.necessity`. -/
@[simp, grind =]
theorem sdiff_admissibility {X : Type*} (A B : NegotiationSet X) :
    (A \ B).admissibility = A.admissibility \ B.necessity := rfl

/-! ### Generalized and binary unions and intersections -/

/-- Binary union of negotiation sets:
`A ∪ B = [A.necessity ∪ B.necessity, A.admissibility ∪ B.admissibility]`. -/
instance {X : Type*} : Union (NegotiationSet X) where
  union A B :=
    ⟨A.necessity ∪ B.necessity, A.admissibility ∪ B.admissibility,
      Set.union_subset_union A.necessity_subset B.necessity_subset⟩

/-- The necessity range of `A ∪ B` is `A.necessity ∪ B.necessity`. -/
@[simp, grind =]
theorem union_necessity {X : Type*} (A B : NegotiationSet X) :
    (A ∪ B).necessity = A.necessity ∪ B.necessity := rfl

/-- The admissibility range of `A ∪ B` is `A.admissibility ∪ B.admissibility`. -/
@[simp, grind =]
theorem union_admissibility {X : Type*} (A B : NegotiationSet X) :
    (A ∪ B).admissibility = A.admissibility ∪ B.admissibility := rfl

/-- Binary intersection of negotiation sets:
`A ∩ B = [A.necessity ∩ B.necessity, A.admissibility ∩ B.admissibility]`. -/
instance {X : Type*} : Inter (NegotiationSet X) where
  inter A B :=
    ⟨A.necessity ∩ B.necessity, A.admissibility ∩ B.admissibility,
      Set.inter_subset_inter A.necessity_subset B.necessity_subset⟩

/-- The necessity range of `A ∩ B` is `A.necessity ∩ B.necessity`. -/
@[simp, grind =]
theorem inter_necessity {X : Type*} (A B : NegotiationSet X) :
    (A ∩ B).necessity = A.necessity ∩ B.necessity := rfl

/-- The admissibility range of `A ∩ B` is `A.admissibility ∩ B.admissibility`. -/
@[simp, grind =]
theorem inter_admissibility {X : Type*} (A B : NegotiationSet X) :
    (A ∩ B).admissibility = A.admissibility ∩ B.admissibility := rfl

/-- Indexed union of a family of negotiation sets. -/
def iUnion {X J : Type*} (A : J → NegotiationSet X) : NegotiationSet X where
  necessity := ⋃ j, (A j).necessity
  admissibility := ⋃ j, (A j).admissibility
  necessity_subset := Set.iUnion_mono fun j ↦ (A j).necessity_subset

/-- The necessity range of `iUnion A` is `⋃ j, (A j).necessity`. -/
@[simp, grind =]
theorem iUnion_necessity {X J : Type*} (A : J → NegotiationSet X) :
    (iUnion A).necessity = ⋃ j, (A j).necessity := rfl

/-- The admissibility range of `iUnion A` is `⋃ j, (A j).admissibility`. -/
@[simp, grind =]
theorem iUnion_admissibility {X J : Type*} (A : J → NegotiationSet X) :
    (iUnion A).admissibility = ⋃ j, (A j).admissibility := rfl

/-- Indexed intersection of a family of negotiation sets. -/
def iInter {X J : Type*} (A : J → NegotiationSet X) : NegotiationSet X where
  necessity := ⋂ j, (A j).necessity
  admissibility := ⋂ j, (A j).admissibility
  necessity_subset := Set.iInter_mono fun j ↦ (A j).necessity_subset

/-- The necessity range of `iInter A` is `⋂ j, (A j).necessity`. -/
@[simp, grind =]
theorem iInter_necessity {X J : Type*} (A : J → NegotiationSet X) :
    (iInter A).necessity = ⋂ j, (A j).necessity := rfl

/-- The admissibility range of `iInter A` is `⋂ j, (A j).admissibility`. -/
@[simp, grind =]
theorem iInter_admissibility {X J : Type*} (A : J → NegotiationSet X) :
    (iInter A).admissibility = ⋂ j, (A j).admissibility := rfl

/-- Union of a set of negotiation sets. -/
def sUnion {X : Type*} (S : Set (NegotiationSet X)) : NegotiationSet X where
  necessity := ⋃ A ∈ S, A.necessity
  admissibility := ⋃ A ∈ S, A.admissibility
  necessity_subset := Set.iUnion₂_mono fun A _hA ↦ A.necessity_subset

/-- The necessity range of `sUnion S` is `⋃ A ∈ S, A.necessity`. -/
@[simp, grind =]
theorem sUnion_necessity {X : Type*} (S : Set (NegotiationSet X)) :
    (sUnion S).necessity = ⋃ A ∈ S, A.necessity := rfl

/-- The admissibility range of `sUnion S` is `⋃ A ∈ S, A.admissibility`. -/
@[simp, grind =]
theorem sUnion_admissibility {X : Type*} (S : Set (NegotiationSet X)) :
    (sUnion S).admissibility = ⋃ A ∈ S, A.admissibility := rfl

/-- Intersection of a set of negotiation sets. -/
def sInter {X : Type*} (S : Set (NegotiationSet X)) : NegotiationSet X where
  necessity := ⋂ A ∈ S, A.necessity
  admissibility := ⋂ A ∈ S, A.admissibility
  necessity_subset := Set.iInter₂_mono fun A _hA ↦ A.necessity_subset

/-- The necessity range of `sInter S` is `⋂ A ∈ S, A.necessity`. -/
@[simp, grind =]
theorem sInter_necessity {X : Type*} (S : Set (NegotiationSet X)) :
    (sInter S).necessity = ⋂ A ∈ S, A.necessity := rfl

/-- The admissibility range of `sInter S` is `⋂ A ∈ S, A.admissibility`. -/
@[simp, grind =]
theorem sInter_admissibility {X : Type*} (S : Set (NegotiationSet X)) :
    (sInter S).admissibility = ⋂ A ∈ S, A.admissibility := rfl

/-- Lattice structure on `NegotiationSet X` with `⊔ = (· ∪ ·)` and `⊓ = (· ∩ ·)`. -/
instance {X : Type*} : Lattice (NegotiationSet X) where
  sup := (· ∪ ·)
  le_sup_left _ _ := ⟨Set.subset_union_left, Set.subset_union_left⟩
  le_sup_right _ _ := ⟨Set.subset_union_right, Set.subset_union_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Set.union_subset h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩
  inf := (· ∩ ·)
  inf_le_left _ _ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩

/-- Bounded order structure on `NegotiationSet X` with `⊥ = [∅, ∅]` and `⊤ = [X, X]`. -/
instance {X : Type*} : BoundedOrder (NegotiationSet X) where
  top := ⟨Set.univ, Set.univ, Set.Subset.rfl⟩
  le_top _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  bot := ⟨∅, ∅, Set.Subset.rfl⟩
  bot_le _ := ⟨Set.empty_subset _, Set.empty_subset _⟩

/-- Lattice supremum of negotiation sets agrees with union. -/
@[simp, grind =]
theorem sup_eq_union {X : Type*} (A B : NegotiationSet X) : A ⊔ B = A ∪ B := rfl

/-- Lattice infimum of negotiation sets agrees with intersection. -/
@[simp, grind =]
theorem inf_eq_inter {X : Type*} (A B : NegotiationSet X) : A ⊓ B = A ∩ B := rfl

/-- Necessity range of `⊥`. -/
@[simp, grind =]
theorem bot_necessity {X : Type*} : (⊥ : NegotiationSet X).necessity = ∅ := rfl

/-- Admissibility range of `⊥`. -/
@[simp, grind =]
theorem bot_admissibility {X : Type*} : (⊥ : NegotiationSet X).admissibility = ∅ := rfl

/-- Necessity range of `⊤`. -/
@[simp, grind =]
theorem top_necessity {X : Type*} : (⊤ : NegotiationSet X).necessity = Set.univ := rfl

/-- Admissibility range of `⊤`. -/
@[simp, grind =]
theorem top_admissibility {X : Type*} : (⊤ : NegotiationSet X).admissibility = Set.univ := rfl

/-! ### Minimalization and relative maximalization -/

/-- Unchecked pair `(⋂ j, (A j).necessity, ⋃ j, (A j).admissibility)` underlying generalized
minimalization before restricting to nonempty index types. -/
def rawIMinimalizationPair {X J : Type*} (A : J → NegotiationSet X) : Set X × Set X :=
  (⋂ j, (A j).necessity, ⋃ j, (A j).admissibility)

/-- When `X` is nonempty and `J` is empty, `rawIMinimalizationPair A` fails the necessity
subset condition because `⋂ j : J, (A j).necessity = Set.univ` is not contained in
`⋃ j : J, (A j).admissibility = ∅`. -/
theorem rawIMinimalizationPair_not_subset_of_isEmpty {X J : Type*} [Nonempty X] [IsEmpty J]
    (A : J → NegotiationSet X) :
    ¬ ((rawIMinimalizationPair A).1 ⊆ (rawIMinimalizationPair A).2) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro h
  have hx1 : x ∈ (rawIMinimalizationPair A).1 := by simp [rawIMinimalizationPair]
  have hx2 : x ∈ (rawIMinimalizationPair A).2 := h hx1
  simp [rawIMinimalizationPair] at hx2

/-- Generalized minimalization (of necessities) for a nonempty indexed family of negotiation
sets: `iMinimalization A = [⋂ j, (A j).necessity, ⋃ j, (A j).admissibility]`. -/
def iMinimalization {X J : Type*} [Nonempty J] (A : J → NegotiationSet X) :
    NegotiationSet X where
  necessity := ⋂ j, (A j).necessity
  admissibility := ⋃ j, (A j).admissibility
  necessity_subset := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact (Set.iInter_subset (fun j ↦ (A j).necessity) j₀).trans
      ((A j₀).necessity_subset.trans (Set.subset_iUnion (fun j ↦ (A j).admissibility) j₀))

/-- The necessity range of `iMinimalization A` is `⋂ j, (A j).necessity`. -/
@[simp, grind =]
theorem iMinimalization_necessity {X J : Type*} [Nonempty J] (A : J → NegotiationSet X) :
    (iMinimalization A).necessity = ⋂ j, (A j).necessity := rfl

/-- The admissibility range of `iMinimalization A` is `⋃ j, (A j).admissibility`. -/
@[simp, grind =]
theorem iMinimalization_admissibility {X J : Type*} [Nonempty J] (A : J → NegotiationSet X) :
    (iMinimalization A).admissibility = ⋃ j, (A j).admissibility := rfl

/-- Generalized relative maximalization (of necessities) for an indexed family of negotiation
sets: `[(⋃ j, (A j).necessity) ∩ (⋂ j, (A j).admissibility), ⋂ j, (A j).admissibility]`. -/
def iRelativeMaximalization {X J : Type*} (A : J → NegotiationSet X) :
    NegotiationSet X where
  necessity := (⋃ j, (A j).necessity) ∩ (⋂ j, (A j).admissibility)
  admissibility := ⋂ j, (A j).admissibility
  necessity_subset := Set.inter_subset_right

/-- The necessity range of `iRelativeMaximalization A` is
`(⋃ j, (A j).necessity) ∩ (⋂ j, (A j).admissibility)`. -/
@[simp, grind =]
theorem iRelativeMaximalization_necessity {X J : Type*} (A : J → NegotiationSet X) :
    (iRelativeMaximalization A).necessity =
      (⋃ j, (A j).necessity) ∩ (⋂ j, (A j).admissibility) := rfl

/-- The admissibility range of `iRelativeMaximalization A` is `⋂ j, (A j).admissibility`. -/
@[simp, grind =]
theorem iRelativeMaximalization_admissibility {X J : Type*} (A : J → NegotiationSet X) :
    (iRelativeMaximalization A).admissibility = ⋂ j, (A j).admissibility := rfl

/-- Binary minimalization of necessities:
`A ⊙ B = [A.necessity ∩ B.necessity, A.admissibility ∪ B.admissibility]`. -/
def minimalization {X : Type*} (A B : NegotiationSet X) : NegotiationSet X where
  necessity := A.necessity ∩ B.necessity
  admissibility := A.admissibility ∪ B.admissibility
  necessity_subset :=
    Set.inter_subset_left.trans (A.necessity_subset.trans Set.subset_union_left)

/-- Infix notation `⊙` for binary minimalization of necessities. -/
scoped infixl:70 " ⊙ " => minimalization

/-- The necessity range of `A ⊙ B` is `A.necessity ∩ B.necessity`. -/
@[simp, grind =]
theorem minimalization_necessity {X : Type*} (A B : NegotiationSet X) :
    (A ⊙ B).necessity = A.necessity ∩ B.necessity := rfl

/-- The admissibility range of `A ⊙ B` is `A.admissibility ∪ B.admissibility`. -/
@[simp, grind =]
theorem minimalization_admissibility {X : Type*} (A B : NegotiationSet X) :
    (A ⊙ B).admissibility = A.admissibility ∪ B.admissibility := rfl

/-- Generalized minimalization over `Bool` coincides with binary `⊙`. -/
theorem iMinimalization_bool {X : Type*} (A B : NegotiationSet X) :
    iMinimalization (fun b : Bool ↦ cond b A B) = A ⊙ B := by
  ext x
  · simp [Bool.forall_bool, and_comm]
  · simp [Bool.exists_bool, or_comm]

/-- Binary relative maximalization of necessities:
`A ⊕ B = [(A.necessity ∪ B.necessity) ∩ (A.admissibility ∩ B.admissibility),`
`A.admissibility ∩ B.admissibility]`. -/
def relativeMaximalization {X : Type*} (A B : NegotiationSet X) : NegotiationSet X where
  necessity := (A.necessity ∪ B.necessity) ∩ (A.admissibility ∩ B.admissibility)
  admissibility := A.admissibility ∩ B.admissibility
  necessity_subset := Set.inter_subset_right

/-- Infix notation `⊕` for binary relative maximalization of necessities. -/
scoped infixl:65 (priority := high) " ⊕ " => relativeMaximalization

/-- The necessity range of `A ⊕ B` is
`(A.necessity ∪ B.necessity) ∩ (A.admissibility ∩ B.admissibility)`. -/
@[simp, grind =]
theorem relativeMaximalization_necessity {X : Type*} (A B : NegotiationSet X) :
    (A ⊕ B).necessity =
      (A.necessity ∪ B.necessity) ∩ (A.admissibility ∩ B.admissibility) := rfl

/-- The admissibility range of `A ⊕ B` is `A.admissibility ∩ B.admissibility`. -/
@[simp, grind =]
theorem relativeMaximalization_admissibility {X : Type*} (A B : NegotiationSet X) :
    (A ⊕ B).admissibility = A.admissibility ∩ B.admissibility := rfl

/-- Generalized relative maximalization over `Bool` coincides with binary `⊕`. -/
theorem iRelativeMaximalization_bool {X : Type*} (A B : NegotiationSet X) :
    iRelativeMaximalization (fun b : Bool ↦ cond b A B) = A ⊕ B := by
  ext x
  · simp [Bool.exists_bool, Bool.forall_bool, or_comm, and_comm]
  · simp [Bool.forall_bool, and_comm]

/-! ### Order comparison between lattice operations, minimalization, and maximalization -/

/-- Generalized minimalization of a nonempty family is contained in its generalized union. -/
theorem iMinimalization_subset_iUnion {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) :
    iMinimalization A ⊆ iUnion A := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨?_, Set.Subset.rfl⟩
  exact (Set.iInter_subset (fun j ↦ (A j).necessity) j₀).trans
    (Set.subset_iUnion (fun j ↦ (A j).necessity) j₀)

/-- Generalized union of a family bounded above by `B` is contained in `B`. -/
theorem iUnion_subset_of_forall_subset {X J : Type*} (A : J → NegotiationSet X)
    {B : NegotiationSet X} (h : ∀ j, A j ⊆ B) :
    iUnion A ⊆ B :=
  ⟨Set.iUnion_subset fun j ↦ (h j).1, Set.iUnion_subset fun j ↦ (h j).2⟩

/-- If every `A j ⊆ B` for a nonempty family, then `iMinimalization A ⊆ iUnion A ⊆ B`. -/
theorem iMinimalization_subset_iUnion_subset {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) {B : NegotiationSet X} (h : ∀ j, A j ⊆ B) :
    iMinimalization A ⊆ iUnion A ∧ iUnion A ⊆ B :=
  ⟨iMinimalization_subset_iUnion A, iUnion_subset_of_forall_subset A h⟩

/-- Generalized intersection of a family bounded below by `B` contains `B`. -/
theorem subset_iInter_of_forall_subset {X J : Type*} (A : J → NegotiationSet X)
    {B : NegotiationSet X} (h : ∀ j, B ⊆ A j) :
    B ⊆ iInter A :=
  ⟨Set.subset_iInter fun j ↦ (h j).1, Set.subset_iInter fun j ↦ (h j).2⟩

/-- Generalized intersection of a nonempty family is contained in its generalized relative
maximalization. -/
theorem iInter_subset_iRelativeMaximalization {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) :
    iInter A ⊆ iRelativeMaximalization A := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨Set.subset_inter ?_ ?_, Set.Subset.rfl⟩
  · exact (Set.iInter_subset (fun j ↦ (A j).necessity) j₀).trans
      (Set.subset_iUnion (fun j ↦ (A j).necessity) j₀)
  · exact Set.iInter_mono fun j ↦ (A j).necessity_subset

/-- If every `B ⊆ A j` for a nonempty family, then
`B ⊆ iInter A ⊆ iRelativeMaximalization A`. -/
theorem subset_iInter_subset_iRelativeMaximalization {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) {B : NegotiationSet X} (h : ∀ j, B ⊆ A j) :
    B ⊆ iInter A ∧ iInter A ⊆ iRelativeMaximalization A :=
  ⟨subset_iInter_of_forall_subset A h, iInter_subset_iRelativeMaximalization A⟩

/-- Binary minimalization is contained in binary union. -/
theorem minimalization_subset_union {X : Type*} (A B : NegotiationSet X) :
    A ⊙ B ⊆ A ∪ B :=
  ⟨Set.inter_subset_left.trans Set.subset_union_left, Set.Subset.rfl⟩

/-- Binary intersection is contained in binary relative maximalization. -/
theorem inter_subset_relativeMaximalization {X : Type*} (A B : NegotiationSet X) :
    A ∩ B ⊆ A ⊕ B :=
  ⟨Set.subset_inter (Set.inter_subset_left.trans Set.subset_union_left)
    (Set.inter_subset_inter A.necessity_subset B.necessity_subset), Set.Subset.rfl⟩

/-- Binary minimalization is monotone in both arguments. -/
theorem minimalization_mono {X : Type*} {A₁ A₂ B₁ B₂ : NegotiationSet X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : A₁ ⊙ B₁ ⊆ A₂ ⊙ B₂ :=
  ⟨Set.inter_subset_inter hA.1 hB.1, Set.union_subset_union hA.2 hB.2⟩

/-- Binary relative maximalization is monotone in both arguments. -/
theorem relativeMaximalization_mono {X : Type*} {A₁ A₂ B₁ B₂ : NegotiationSet X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : (A₁ ⊕ B₁) ⊆ (A₂ ⊕ B₂) :=
  ⟨Set.inter_subset_inter (Set.union_subset_union hA.1 hB.1)
    (Set.inter_subset_inter hA.2 hB.2), Set.inter_subset_inter hA.2 hB.2⟩

/-! ### Weak De Morgan inequalities between minimalization and relative maximalization -/

/-- First generalized De Morgan inclusion:
`-(iMinimalization A) ⊆¹ iRelativeMaximalization (fun j ↦ -(A j))`. -/
theorem neg_iMinimalization_subNecessity {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) :
    -(iMinimalization A) ⊆¹ iRelativeMaximalization (fun j ↦ -(A j)) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  intro x hx
  simp only [neg_necessity, iMinimalization_admissibility, Set.mem_compl_iff,
    Set.mem_iUnion, not_exists] at hx
  simp only [iRelativeMaximalization_necessity, neg_necessity, neg_admissibility,
    Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
  refine ⟨⟨j₀, hx j₀⟩, fun j hj ↦ hx j ((A j).necessity_subset hj)⟩

/-- Second generalized De Morgan inclusion:
`iRelativeMaximalization (fun j ↦ -(A j)) ⊆² -(iMinimalization A)`. -/
theorem iRelativeMaximalization_neg_subAdmissibility {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) :
    iRelativeMaximalization (fun j ↦ -(A j)) ⊆² -(iMinimalization A) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  intro x hx
  simp only [iRelativeMaximalization_admissibility, neg_admissibility,
    Set.mem_iInter, Set.mem_compl_iff] at hx
  simp only [neg_admissibility, iMinimalization_necessity, Set.mem_compl_iff,
    Set.mem_iInter, not_forall]
  exact ⟨j₀, hx j₀⟩

/-- Third generalized De Morgan inclusion:
`iMinimalization (fun j ↦ -(A j)) ⊆¹ -(iRelativeMaximalization A)`. -/
theorem iMinimalization_neg_subNecessity {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) :
    iMinimalization (fun j ↦ -(A j)) ⊆¹ -(iRelativeMaximalization A) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  intro x hx
  simp only [iMinimalization_necessity, neg_necessity, Set.mem_iInter,
    Set.mem_compl_iff] at hx
  simp only [neg_necessity, iRelativeMaximalization_admissibility, Set.mem_compl_iff,
    Set.mem_iInter, not_forall]
  exact ⟨j₀, hx j₀⟩

/-- Fourth generalized De Morgan inclusion:
`-(iRelativeMaximalization A) ⊆² iMinimalization (fun j ↦ -(A j))`. -/
theorem neg_iRelativeMaximalization_subAdmissibility {X J : Type*} [Nonempty J]
    (A : J → NegotiationSet X) :
    -(iRelativeMaximalization A) ⊆² iMinimalization (fun j ↦ -(A j)) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  intro x hx
  simp only [neg_admissibility, iRelativeMaximalization_necessity, Set.mem_compl_iff,
    Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, not_and_or, not_exists,
    not_forall] at hx
  simp only [iMinimalization_admissibility, neg_admissibility, Set.mem_iUnion,
    Set.mem_compl_iff]
  rcases hx with h₁ | ⟨k, hk⟩
  · exact ⟨j₀, h₁ j₀⟩
  · exact ⟨k, fun hmem ↦ hk ((A k).necessity_subset hmem)⟩

/-- Combined weak De Morgan inclusions for generalized minimalization and relative
maximalization. -/
theorem deMorgan_iMinimalization_iRelativeMaximalization
    {X J : Type*} [Nonempty J] (A : J → NegotiationSet X) :
    (-(iMinimalization A) ⊆¹ iRelativeMaximalization (fun j ↦ -(A j))) ∧
    (iRelativeMaximalization (fun j ↦ -(A j)) ⊆² -(iMinimalization A)) ∧
    (iMinimalization (fun j ↦ -(A j)) ⊆¹ -(iRelativeMaximalization A)) ∧
    (-(iRelativeMaximalization A) ⊆² iMinimalization (fun j ↦ -(A j))) :=
  ⟨neg_iMinimalization_subNecessity A,
   iRelativeMaximalization_neg_subAdmissibility A,
   iMinimalization_neg_subNecessity A,
   neg_iRelativeMaximalization_subAdmissibility A⟩

/-- First binary De Morgan inclusion: `-(A ⊙ B) ⊆¹ (-A) ⊕ (-B)`. -/
theorem neg_minimalization_subNecessity {X : Type*} (A B : NegotiationSet X) :
    -(A ⊙ B) ⊆¹ (-A) ⊕ (-B) := by
  intro x hx
  simp only [neg_necessity, minimalization_admissibility, Set.mem_compl_iff,
    Set.mem_union, not_or] at hx
  simp only [relativeMaximalization_necessity, neg_necessity, neg_admissibility,
    Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
  exact ⟨Or.inl hx.1, fun h ↦ hx.1 (A.necessity_subset h), fun h ↦ hx.2 (B.necessity_subset h)⟩

/-- Second binary De Morgan inclusion: `((-A) ⊕ (-B)) ⊆² -(A ⊙ B)`. -/
theorem relativeMaximalization_neg_subAdmissibility {X : Type*} (A B : NegotiationSet X) :
    ((-A) ⊕ (-B)) ⊆² -(A ⊙ B) := by
  intro x hx
  simp only [relativeMaximalization_admissibility, neg_admissibility,
    Set.mem_inter_iff, Set.mem_compl_iff] at hx
  simp only [neg_admissibility, minimalization_necessity, Set.mem_compl_iff,
    Set.mem_inter_iff, not_and]
  exact fun h _ ↦ hx.1 h

/-- Third binary De Morgan inclusion: `(-A) ⊙ (-B) ⊆¹ -(A ⊕ B)`. -/
theorem minimalization_neg_subNecessity {X : Type*} (A B : NegotiationSet X) :
    (-A) ⊙ (-B) ⊆¹ -(A ⊕ B) := by
  intro x hx
  simp only [minimalization_necessity, neg_necessity, Set.mem_inter_iff,
    Set.mem_compl_iff] at hx
  simp only [neg_necessity, relativeMaximalization_admissibility, Set.mem_compl_iff,
    Set.mem_inter_iff, not_and]
  exact fun h _ ↦ hx.1 h

/-- Fourth binary De Morgan inclusion: `-(A ⊕ B) ⊆² (-A) ⊙ (-B)`. -/
theorem neg_relativeMaximalization_subAdmissibility {X : Type*} (A B : NegotiationSet X) :
    -(A ⊕ B) ⊆² (-A) ⊙ (-B) := by
  intro x hx
  simp only [neg_admissibility, relativeMaximalization_necessity, Set.mem_compl_iff,
    Set.mem_inter_iff, Set.mem_union] at hx
  simp only [minimalization_admissibility, neg_admissibility, Set.mem_union,
    Set.mem_compl_iff]
  by_cases hA : x ∈ A.necessity
  · by_cases hB : x ∈ B.necessity
    · exact False.elim (hx ⟨Or.inl hA, A.necessity_subset hA, B.necessity_subset hB⟩)
    · exact Or.inr hB
  · exact Or.inl hA

/-- Combined weak De Morgan inclusions for binary minimalization and relative
maximalization. -/
theorem deMorgan_minimalization_relativeMaximalization
    {X : Type*} (A B : NegotiationSet X) :
    (-(A ⊙ B) ⊆¹ (-A) ⊕ (-B)) ∧
    (((-A) ⊕ (-B)) ⊆² -(A ⊙ B)) ∧
    ((-A) ⊙ (-B) ⊆¹ -(A ⊕ B)) ∧
    (-(A ⊕ B) ⊆² (-A) ⊙ (-B)) :=
  ⟨neg_minimalization_subNecessity A B,
   relativeMaximalization_neg_subAdmissibility A B,
   minimalization_neg_subNecessity A B,
   neg_relativeMaximalization_subAdmissibility A B⟩

end Papers.arxiv_2102_04982
