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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Order.Defs.Unbundled
public import Papers.arxiv_2102_04982.Basic

/-!
# Negotiation Sets: Contradictions, Consistency, and Conflict Resolution

This module formalizes strong and weak contradictions between universe elements, consistent
negotiation sets admitted to discussion (`IsDisc` / `disc`), closure of `disc` under relative
maximalization, absence of weak conflicts involving necessities under minimalization, the strong
conflict counterexample for minimalization, and conflict-resolution operators in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2102_04982.IsDisc`, `Papers.arxiv_2102_04982.disc`: consistency predicate and
  class of consistent negotiation sets with respect to strong and weak contradiction relations,
  together with `IsDisc.mono`, `isDisc_bot`, `isDisc_singleton_admissibility`, and
  `isDisc_singleton_necessity`.
* `Papers.arxiv_2102_04982.IsDisc.iRelativeMaximalization`,
  `Papers.arxiv_2102_04982.IsDisc.relativeMaximalization`,
  `Papers.arxiv_2102_04982.disc_closed_relativeMaximalization`: closure of `disc` under
  generalized (nonempty) and binary relative maximalization (`⊕`).
* `Papers.arxiv_2102_04982.IsDisc.minimalization_no_weak_conflict`,
  `Papers.arxiv_2102_04982.IsDisc.minimalization_no_weak_conflict_left`: preservation of the
  weak-contradiction condition under binary minimalization (`⊙`).
* `Papers.arxiv_2102_04982.contrex_strong_conflict`,
  `Papers.arxiv_2102_04982.contrex_strong_conflict_bool`: failure of `disc` closure under
  binary minimalization in the presence of a strong conflict, with an explicit witness on `Bool`.
* `Papers.arxiv_2102_04982.resolveByObjectOrder`,
  `Papers.arxiv_2102_04982.IsDisc.resolveByObjectOrder`,
  `Papers.arxiv_2102_04982.resolveByPriority`,
  `Papers.arxiv_2102_04982.IsDisc.resolveByPriority`: conflict-resolution operators via object
  preference and agent priority.
* `Papers.arxiv_2102_04982.cardNecessityLT`,
  `Papers.arxiv_2102_04982.not_trichotomous_cardNecessityLT_bool`: strict cardinality order on
  necessity ranges over finite universes, proved to be a non-trichotomous strict partial order.

## Source correspondence

Corresponds to Section 3 (contradictions, consistent negotiation sets, closure under `⊕`, weak
consistency under `⊙`, the strong conflict counterexample, and conflict-resolution strategies) of
Tomasz Witczak, *Negotiation sets: a general framework* (`arXiv:2102.04982`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04982

open scoped Papers.arxiv_2102_04982

/-! ### Consistent negotiation sets admitted to discussion -/

/-- A negotiation set `A` is consistent (`IsDisc strong weak A`, admitted to discussion) when:
1. no two elements of `A.admissibility` are strongly contradictory (`strong`), and
2. no two elements of `A.admissibility` are weakly contradictory (`weak`) with at least one
   belonging to `A.necessity`. -/
def IsDisc {X : Type*} (strong weak : X → X → Prop) (A : NegotiationSet X) : Prop :=
  (∀ x ∈ A.admissibility, ∀ y ∈ A.admissibility, ¬ strong x y) ∧
  (∀ x ∈ A.admissibility, ∀ y ∈ A.admissibility,
    weak x y → ¬ (x ∈ A.necessity ∨ y ∈ A.necessity))

/-- The class `disc strong weak` of consistent negotiation sets admitted to discussion. -/
def disc {X : Type*} (strong weak : X → X → Prop) : Set (NegotiationSet X) :=
  {A | IsDisc strong weak A}

/-- Membership in `disc strong weak` is equivalent to `IsDisc strong weak`. -/
@[simp, grind =]
theorem mem_disc_iff {X : Type*} (strong weak : X → X → Prop) (A : NegotiationSet X) :
    A ∈ disc strong weak ↔ IsDisc strong weak A :=
  Iff.rfl

/-- Characterization of `IsDisc strong weak A` in terms of admissibility and necessity ranges. -/
@[simp, grind =]
theorem isDisc_iff {X : Type*} (strong weak : X → X → Prop) (A : NegotiationSet X) :
    IsDisc strong weak A ↔
      (∀ x ∈ A.admissibility, ∀ y ∈ A.admissibility, ¬ strong x y) ∧
      (∀ x ∈ A.admissibility, ∀ y ∈ A.admissibility,
        weak x y → ¬ (x ∈ A.necessity ∨ y ∈ A.necessity)) :=
  Iff.rfl

/-- Consistency is downward closed under componentwise inclusion of negotiation sets. -/
theorem IsDisc.mono {X : Type*} {strong weak : X → X → Prop}
    {A B : NegotiationSet X} (hSub : A ⊆ B) (hB : IsDisc strong weak B) :
    IsDisc strong weak A := by
  have ⟨hSub1, hSub2⟩ := (subset_iff A B).mp hSub
  refine ⟨fun x hx y hy ↦ hB.1 x (hSub2 hx) y (hSub2 hy), ?_⟩
  intro x hx y hy hw hxy
  exact hB.2 x (hSub2 hx) y (hSub2 hy) hw
    (hxy.imp (fun h ↦ hSub1 h) (fun h ↦ hSub1 h))

/-- The bottom negotiation set `[∅, ∅]` is always consistent. -/
theorem isDisc_bot {X : Type*} (strong weak : X → X → Prop) :
    IsDisc strong weak (⊥ : NegotiationSet X) := by
  simp

/-- A negotiation point `[∅, {x}]` with empty necessity is consistent whenever `x` is not strongly
contradictory with itself. -/
theorem isDisc_singleton_admissibility {X : Type*} (strong weak : X → X → Prop)
    {x : X} (hx : ¬ strong x x) :
    IsDisc strong weak ⟨∅, {x}, Set.empty_subset _⟩ := by
  simp [hx]

/-- A crisp negotiation point `[{x}, {x}]` is consistent whenever `x` is neither strongly nor
weakly contradictory with itself. -/
theorem isDisc_singleton_necessity {X : Type*} (strong weak : X → X → Prop)
    {x : X} (hs : ¬ strong x x) (hw : ¬ weak x x) :
    IsDisc strong weak ⟨{x}, {x}, Set.Subset.rfl⟩ := by
  simp [hs, hw]

/-! ### Closure under relative maximalization and partial consistency under minimalization -/

/-- Generalized relative maximalization of a nonempty family of consistent negotiation sets is
consistent. -/
theorem IsDisc.iRelativeMaximalization {X J : Type*} [Nonempty J]
    {strong weak : X → X → Prop} {A : J → NegotiationSet X}
    (hA : ∀ j, IsDisc strong weak (A j)) :
    IsDisc strong weak (iRelativeMaximalization A) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    simp only [iRelativeMaximalization_admissibility, Set.mem_iInter] at hx hy
    exact (hA j₀).1 x (hx j₀) y (hy j₀)
  · intro x hx y hy hw hxy
    simp only [iRelativeMaximalization_admissibility, Set.mem_iInter] at hx hy
    simp only [iRelativeMaximalization_necessity, Set.mem_inter_iff, Set.mem_iUnion] at hxy
    rcases hxy with ⟨⟨j, hj⟩, _⟩ | ⟨⟨j, hj⟩, _⟩
    · exact (hA j).2 x (hx j) y (hy j) hw (Or.inl hj)
    · exact (hA j).2 x (hx j) y (hy j) hw (Or.inr hj)

/-- Binary relative maximalization of two consistent negotiation sets is consistent. -/
theorem IsDisc.relativeMaximalization {X : Type*} {strong weak : X → X → Prop}
    {A B : NegotiationSet X} (hA : IsDisc strong weak A) (hB : IsDisc strong weak B) :
    IsDisc strong weak (A ⊕ B) := by
  rw [← iRelativeMaximalization_bool A B]
  exact IsDisc.iRelativeMaximalization (fun b ↦ match b with | true => hA | false => hB)

/-- The class `disc strong weak` is closed under binary relative maximalization `⊕`. -/
theorem disc_closed_relativeMaximalization {X : Type*}
    (strong weak : X → X → Prop) {A B : NegotiationSet X}
    (hA : A ∈ disc strong weak) (hB : B ∈ disc strong weak) :
    (A ⊕ B : NegotiationSet X) ∈ disc strong weak :=
  IsDisc.relativeMaximalization hA hB

private theorem minimalization_no_weak_conflict_aux {X : Type*}
    {strong weak : X → X → Prop} {A B : NegotiationSet X}
    (hA : IsDisc strong weak A) (hB : IsDisc strong weak B) :
    ∀ x ∈ (A ⊙ B).admissibility, ∀ y ∈ (A ⊙ B).admissibility,
      weak x y → ¬ (x ∈ (A ⊙ B).necessity ∨ y ∈ (A ⊙ B).necessity) := by
  intro x hx y hy hw hxy
  simp only [minimalization_admissibility, Set.mem_union] at hx hy
  simp only [minimalization_necessity, Set.mem_inter_iff] at hxy
  rcases hxy with ⟨hxA, hxB⟩ | ⟨hyA, hyB⟩
  · rcases hy with hyA | hyB
    · exact hA.2 x (A.necessity_subset hxA) y hyA hw (Or.inl hxA)
    · exact hB.2 x (B.necessity_subset hxB) y hyB hw (Or.inl hxB)
  · rcases hx with hxA | hxB
    · exact hA.2 x hxA y (A.necessity_subset hyA) hw (Or.inr hyA)
    · exact hB.2 x hxB y (B.necessity_subset hyB) hw (Or.inr hyB)

/-- Binary minimalization `A ⊙ B` of two consistent negotiation sets satisfies the weak
contradiction requirement: no two admissible elements with one necessary are weakly
contradictory. -/
theorem IsDisc.minimalization_no_weak_conflict {X : Type*}
    (strong weak : X → X → Prop) {A B : NegotiationSet X}
    (hA : A ∈ disc strong weak) (hB : B ∈ disc strong weak) :
    ∀ x ∈ (A ⊙ B).admissibility, ∀ y ∈ (A ⊙ B).admissibility,
      weak x y → ¬ (x ∈ (A ⊙ B).necessity ∨ y ∈ (A ⊙ B).necessity) :=
  minimalization_no_weak_conflict_aux hA hB

/-- Left-necessity form of the weak-conflict condition under binary minimalization `A ⊙ B`: no
necessary element of `A ⊙ B` is weakly contradictory with any admissible element of `A ⊙ B`. -/
theorem IsDisc.minimalization_no_weak_conflict_left {X : Type*}
    {strong weak : X → X → Prop} {A B : NegotiationSet X}
    (hA : IsDisc strong weak A) (hB : IsDisc strong weak B) :
    ∀ x ∈ (A ⊙ B).necessity, ∀ y ∈ (A ⊙ B).admissibility, ¬ weak x y :=
  fun x hx y hy hw ↦
    minimalization_no_weak_conflict_aux hA hB x ((A ⊙ B).necessity_subset hx)
      y hy hw (Or.inl hx)

/-! ### Strong-conflict counterexample for minimalization -/

/-- Counterexample showing `disc` is not closed under binary minimalization `⊙`: if `strong a b`
holds under irreflexive `strong` and `weak`, then `[{a}, {a}]` and `[{b}, {b}]` both belong to
`disc strong weak`, whereas `[{a}, {a}] ⊙ [{b}, {b}] = [∅, {a, b}] ∉ disc strong weak`. -/
theorem contrex_strong_conflict {X : Type*}
    (strong weak : X → X → Prop) (hStrongIrrefl : Std.Irrefl strong)
    (hWeakIrrefl : Std.Irrefl weak) {a b : X} (hab : strong a b) :
    a ≠ b ∧
    (⟨{a}, {a}, Set.Subset.rfl⟩ : NegotiationSet X) ∈ disc strong weak ∧
    (⟨{b}, {b}, Set.Subset.rfl⟩ : NegotiationSet X) ∈ disc strong weak ∧
    ((⟨{a}, {a}, Set.Subset.rfl⟩ : NegotiationSet X) ⊙
      ⟨{b}, {b}, Set.Subset.rfl⟩) = ⟨∅, {a, b}, Set.empty_subset _⟩ ∧
    ((⟨{a}, {a}, Set.Subset.rfl⟩ : NegotiationSet X) ⊙
      ⟨{b}, {b}, Set.Subset.rfl⟩) ∉ disc strong weak := by
  have hne : a ≠ b := by
    rintro rfl
    exact hStrongIrrefl.irrefl a hab
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · exact isDisc_singleton_necessity strong weak
      (hStrongIrrefl.irrefl a) (hWeakIrrefl.irrefl a)
  · exact isDisc_singleton_necessity strong weak
      (hStrongIrrefl.irrefl b) (hWeakIrrefl.irrefl b)
  · ext x
    · simp only [minimalization_necessity, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hne
    · simp [minimalization_admissibility, or_comm]
  · intro hDisc
    exact hDisc.1 a (by simp) b (by simp) hab

/-- Concrete witness on `Bool` showing that the hypotheses of `contrex_strong_conflict` are
jointly inhabited. -/
theorem contrex_strong_conflict_bool :
    (true : Bool) ≠ false ∧
    (⟨{true}, {true}, Set.Subset.rfl⟩ : NegotiationSet Bool) ∈
      disc (· ≠ ·) (fun _ _ ↦ False) ∧
    (⟨{false}, {false}, Set.Subset.rfl⟩ : NegotiationSet Bool) ∈
      disc (· ≠ ·) (fun _ _ ↦ False) ∧
    ((⟨{true}, {true}, Set.Subset.rfl⟩ : NegotiationSet Bool) ⊙
      ⟨{false}, {false}, Set.Subset.rfl⟩) =
      ⟨∅, {true, false}, Set.empty_subset _⟩ ∧
    ((⟨{true}, {true}, Set.Subset.rfl⟩ : NegotiationSet Bool) ⊙
      ⟨{false}, {false}, Set.Subset.rfl⟩) ∉
      disc (· ≠ ·) (fun _ _ ↦ False) :=
  contrex_strong_conflict (· ≠ ·) (fun _ _ ↦ False)
    ⟨fun _ h ↦ h rfl⟩ ⟨fun _ h ↦ h⟩ (by decide)

/-! ### Conflict-resolution constructions for minimalization -/

/-- Conflict resolution for `A ⊙ B` using an inherent strict preference relation `gt` on objects:
preserves `(A ⊙ B).necessity` and retains in `(A ⊙ B).admissibility` those elements `x` not
strongly contradicted by any strictly preferred `y ∈ (A ⊙ B).admissibility`. -/
def resolveByObjectOrder {X : Type*} (strong gt : X → X → Prop)
    (A B : NegotiationSet X)
    (hA : ∀ x ∈ A.admissibility, ∀ y ∈ A.admissibility, ¬ strong x y)
    (hB : ∀ x ∈ B.admissibility, ∀ y ∈ B.admissibility, ¬ strong x y) :
    NegotiationSet X where
  necessity := (A ⊙ B).necessity
  admissibility :=
    {x ∈ (A ⊙ B).admissibility | ¬ ∃ y ∈ (A ⊙ B).admissibility, strong y x ∧ gt y x}
  necessity_subset := by
    intro x hx
    simp only [minimalization_necessity, Set.mem_inter_iff] at hx
    refine ⟨(A ⊙ B).necessity_subset hx, ?_⟩
    rintro ⟨y, hy, hstrong, _hgt⟩
    simp only [minimalization_admissibility, Set.mem_union] at hy
    rcases hy with hyA | hyB
    · exact hA y hyA x (A.necessity_subset hx.1) hstrong
    · exact hB y hyB x (B.necessity_subset hx.2) hstrong

/-- The necessity range of `resolveByObjectOrder strong gt A B hA hB` is `(A ⊙ B).necessity`. -/
@[simp, grind =]
theorem resolveByObjectOrder_necessity {X : Type*} (strong gt : X → X → Prop)
    (A B : NegotiationSet X)
    (hA : ∀ x ∈ A.admissibility, ∀ y ∈ A.admissibility, ¬ strong x y)
    (hB : ∀ x ∈ B.admissibility, ∀ y ∈ B.admissibility, ¬ strong x y) :
    (resolveByObjectOrder strong gt A B hA hB).necessity = (A ⊙ B).necessity :=
  rfl

/-- The admissibility range of `resolveByObjectOrder strong gt A B hA hB` consists of the elements
of `(A ⊙ B).admissibility` not dominated under `gt` by a strongly contradictory admissible
element. -/
@[simp, grind =]
theorem resolveByObjectOrder_admissibility {X : Type*} (strong gt : X → X → Prop)
    (A B : NegotiationSet X)
    (hA : ∀ x ∈ A.admissibility, ∀ y ∈ A.admissibility, ¬ strong x y)
    (hB : ∀ x ∈ B.admissibility, ∀ y ∈ B.admissibility, ¬ strong x y) :
    (resolveByObjectOrder strong gt A B hA hB).admissibility =
      {x ∈ (A ⊙ B).admissibility | ¬ ∃ y ∈ (A ⊙ B).admissibility, strong y x ∧ gt y x} :=
  rfl

/-- When `strong` is symmetric, `A, B ∈ disc strong weak`, and `gt` compares every strongly
contradictory pair, `resolveByObjectOrder strong gt A B hA.1 hB.1` belongs to `disc strong weak`. -/
theorem IsDisc.resolveByObjectOrder {X : Type*} {strong weak gt : X → X → Prop}
    (hSymm : Std.Symm strong) {A B : NegotiationSet X}
    (hA : A ∈ disc strong weak) (hB : B ∈ disc strong weak)
    (hTotal : ∀ {x y}, strong x y → gt x y ∨ gt y x) :
    resolveByObjectOrder strong gt A B hA.1 hB.1 ∈ disc strong weak := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [resolveByObjectOrder_admissibility, Set.mem_ofPred_eq, not_exists,
      not_and] at hx hy
    rcases hTotal hxy with hgt | hgt
    · exact hy.2 x hx.1 hxy hgt
    · exact hx.2 y hy.1 (hSymm.symm _ _ hxy) hgt
  · intro x hx y hy hw hxy
    simp only [resolveByObjectOrder_admissibility, Set.mem_ofPred_eq] at hx hy
    simp only [resolveByObjectOrder_necessity] at hxy
    exact minimalization_no_weak_conflict_aux hA hB x hx.1 y hy.1 hw hxy

/-- On crisp singletons `[{a}, {a}]` and `[{b}, {b}]` with `strong a b` and `gt a b`, object-order
resolution leaves `[∅, {a}]` whenever `strong` is irreflexive and `gt` is asymmetric. -/
theorem resolveByObjectOrder_singleton {X : Type*} (strong gt : X → X → Prop)
    (hStrongIrrefl : Std.Irrefl strong) (hgtAsymm : ∀ {x y}, gt x y → ¬ gt y x)
    {a b : X} (hab : strong a b) (hgt : gt a b) :
    resolveByObjectOrder strong gt
      ⟨{a}, {a}, Set.Subset.rfl⟩ ⟨{b}, {b}, Set.Subset.rfl⟩
      (by simp [hStrongIrrefl.irrefl a]) (by simp [hStrongIrrefl.irrefl b]) =
      ⟨∅, {a}, Set.empty_subset _⟩ := by
  have hne : a ≠ b := by
    rintro rfl
    exact hStrongIrrefl.irrefl a hab
  ext x
  · simp only [resolveByObjectOrder_necessity, minimalization_necessity,
      Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact hne
  · simp only [resolveByObjectOrder_admissibility, minimalization_admissibility,
      Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, not_exists, not_and]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · rfl
      · exact False.elim (hnot a (Or.inl rfl) hab hgt)
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro y (rfl | rfl) hsy hgy
      · exact hStrongIrrefl.irrefl y hsy
      · exact hgtAsymm hgt hgy

/-- Conflict resolution for `A ⊙ B` giving priority to `A` over `B`: preserves `(A ⊙ B).necessity`
and keeps `A.admissibility` together with those elements of `B.admissibility` not strongly
contradicted by any element of `A.admissibility`. -/
def resolveByPriority {X : Type*} (strong : X → X → Prop)
    (A B : NegotiationSet X) : NegotiationSet X where
  necessity := (A ⊙ B).necessity
  admissibility :=
    A.admissibility ∪ {y ∈ B.admissibility | ¬ ∃ x ∈ A.admissibility, strong x y}
  necessity_subset := by
    intro x hx
    simp only [minimalization_necessity, Set.mem_inter_iff] at hx
    exact Or.inl (A.necessity_subset hx.1)

/-- The necessity range of `resolveByPriority strong A B` is `(A ⊙ B).necessity`. -/
@[simp, grind =]
theorem resolveByPriority_necessity {X : Type*} (strong : X → X → Prop)
    (A B : NegotiationSet X) :
    (resolveByPriority strong A B).necessity = (A ⊙ B).necessity :=
  rfl

/-- The admissibility range of `resolveByPriority strong A B` is
`A.admissibility ∪ {y ∈ B.admissibility | ¬ ∃ x ∈ A.admissibility, strong x y}`. -/
@[simp, grind =]
theorem resolveByPriority_admissibility {X : Type*} (strong : X → X → Prop)
    (A B : NegotiationSet X) :
    (resolveByPriority strong A B).admissibility =
      A.admissibility ∪ {y ∈ B.admissibility | ¬ ∃ x ∈ A.admissibility, strong x y} :=
  rfl

/-- When `strong` is symmetric and `A, B ∈ disc strong weak`, `resolveByPriority strong A B`
belongs to `disc strong weak`. -/
theorem IsDisc.resolveByPriority {X : Type*} {strong weak : X → X → Prop}
    (hSymm : Std.Symm strong) {A B : NegotiationSet X}
    (hA : A ∈ disc strong weak) (hB : B ∈ disc strong weak) :
    resolveByPriority strong A B ∈ disc strong weak := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [resolveByPriority_admissibility, Set.mem_union, Set.mem_ofPred_eq,
      not_exists, not_and] at hx hy
    rcases hx with hxA | ⟨hxB, hxNo⟩ <;> rcases hy with hyA | ⟨hyB, hyNo⟩
    · exact hA.1 x hxA y hyA hxy
    · exact hyNo x hxA hxy
    · exact hxNo y hyA (hSymm.symm _ _ hxy)
    · exact hB.1 x hxB y hyB hxy
  · intro x hx y hy hw hxy
    simp only [resolveByPriority_admissibility, Set.mem_union, Set.mem_ofPred_eq] at hx hy
    simp only [resolveByPriority_necessity] at hxy
    have hxAB : x ∈ (A ⊙ B).admissibility := by
      rw [minimalization_admissibility]
      exact hx.imp id And.left
    have hyAB : y ∈ (A ⊙ B).admissibility := by
      rw [minimalization_admissibility]
      exact hy.imp id And.left
    exact minimalization_no_weak_conflict_aux hA hB x hxAB y hyAB hw hxy

/-- Concrete witness on `Bool` showing joint inhabitance of `IsDisc.resolveByObjectOrder` and
`IsDisc.resolveByPriority` on the `contrex` configuration. -/
theorem resolve_contrex_bool :
    let strong : Bool → Bool → Prop := (· ≠ ·)
    let weak : Bool → Bool → Prop := fun _ _ ↦ False
    let gt : Bool → Bool → Prop := fun x y ↦ x = true ∧ y = false
    let A : NegotiationSet Bool := ⟨{true}, {true}, Set.Subset.rfl⟩
    let B : NegotiationSet Bool := ⟨{false}, {false}, Set.Subset.rfl⟩
    (∃ hA : A ∈ disc strong weak, ∃ hB : B ∈ disc strong weak,
      resolveByObjectOrder strong gt A B hA.1 hB.1 ∈ disc strong weak ∧
      resolveByObjectOrder strong gt A B hA.1 hB.1 = ⟨∅, {true}, Set.empty_subset _⟩) ∧
    resolveByPriority strong A B ∈ disc strong weak := by
  intro strong weak gt A B
  have hSymm : Std.Symm strong := ⟨fun _ _ h ↦ h.symm⟩
  have hA : A ∈ disc strong weak := isDisc_singleton_necessity strong weak (by decide) (by decide)
  have hB : B ∈ disc strong weak := isDisc_singleton_necessity strong weak (by decide) (by decide)
  refine ⟨⟨hA, hB, ?_, ?_⟩, ?_⟩
  · exact IsDisc.resolveByObjectOrder hSymm hA hB (by decide)
  · exact resolveByObjectOrder_singleton strong gt
      ⟨fun _ h ↦ h rfl⟩ (by decide) (by decide) ⟨rfl, rfl⟩
  · exact IsDisc.resolveByPriority hSymm hA hB

/-! ### Cardinality comparison on necessity ranges -/

/-- Strict priority relation comparing finite necessity cardinalities: `cardNecessityLT A B` holds
when `A.necessity` has strictly fewer elements than `B.necessity`. -/
noncomputable def cardNecessityLT {X : Type*} [Fintype X]
    (A B : NegotiationSet X) : Prop := by
  classical
  exact A.necessity.toFinset.card < B.necessity.toFinset.card

/-- Characterization of `cardNecessityLT` whenever `Fintype` instances on `A.necessity` and
`B.necessity` are available. -/
@[simp]
theorem cardNecessityLT_iff {X : Type*} [Fintype X]
    (A B : NegotiationSet X) [Fintype A.necessity] [Fintype B.necessity] :
    cardNecessityLT A B ↔ A.necessity.toFinset.card < B.necessity.toFinset.card := by
  unfold cardNecessityLT
  convert Iff.rfl

/-- `cardNecessityLT` is irreflexive. -/
theorem cardNecessityLT_irrefl {X : Type*} [Fintype X]
    (A : NegotiationSet X) : ¬ cardNecessityLT A A := by
  classical
  exact Nat.lt_irrefl _

/-- `cardNecessityLT` is transitive. -/
theorem cardNecessityLT_trans {X : Type*} [Fintype X]
    {A B C : NegotiationSet X} (hAB : cardNecessityLT A B)
    (hBC : cardNecessityLT B C) : cardNecessityLT A C := by
  classical
  exact Nat.lt_trans hAB hBC

/-- `cardNecessityLT` defines a strict partial order on `NegotiationSet X`. -/
instance {X : Type*} [Fintype X] :
    IsStrictOrder (NegotiationSet X) cardNecessityLT where
  irrefl := cardNecessityLT_irrefl
  trans _ _ _ := cardNecessityLT_trans

/-- Explicit pair of distinct negotiation sets on `Bool` with equal necessity cardinality, showing
`cardNecessityLT` is not trichotomous. -/
theorem exists_not_comparable_cardNecessityLT_bool :
    ∃ A B : NegotiationSet Bool,
      ¬ cardNecessityLT A B ∧ A ≠ B ∧ ¬ cardNecessityLT B A := by
  refine ⟨⟨{true}, {true}, Set.Subset.rfl⟩, ⟨{false}, {false}, Set.Subset.rfl⟩, ?_, ?_, ?_⟩
  · classical
    simp [cardNecessityLT]
  · intro hEq
    have hmem : true ∈ (⟨{true}, {true}, Set.Subset.rfl⟩ : NegotiationSet Bool).necessity := rfl
    rw [hEq] at hmem
    simp at hmem
  · classical
    simp [cardNecessityLT]

/-- `cardNecessityLT` is not trichotomous (hence not total) on `NegotiationSet Bool`. -/
theorem not_trichotomous_cardNecessityLT_bool :
    ¬ Std.Trichotomous (cardNecessityLT (X := Bool)) := by
  intro hTri
  obtain ⟨A, B, hAB, hne, hBA⟩ := exists_not_comparable_cardNecessityLT_bool
  rcases hTri.rel_or_eq_or_rel_swap (a := A) (b := B) with h | h | h
  · exact hAB h
  · exact hne h
  · exact hBA h

/-- The reflexive closure of `cardNecessityLT` is not total (`Std.Total`) on
`NegotiationSet Bool`. -/
theorem not_total_le_cardNecessityLT_bool :
    ¬ Std.Total (fun A B : NegotiationSet Bool ↦ cardNecessityLT A B ∨ A = B) := by
  intro hTot
  obtain ⟨A, B, hAB, hne, hBA⟩ := exists_not_comparable_cardNecessityLT_bool
  rcases hTot.total A B with (h | h) | (h | h)
  · exact hAB h
  · exact hne h
  · exact hBA h
  · exact hne h.symm

end Papers.arxiv_2102_04982
