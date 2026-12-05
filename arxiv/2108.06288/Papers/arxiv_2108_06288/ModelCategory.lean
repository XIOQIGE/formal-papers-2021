module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Legatiuk, "Mathematical modelling by
   help of category theory: models and relations between them", arXiv:2108.06288 (v1),
   https://arxiv.org/abs/2108.06288. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Zorn

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lattice

/-!
# Categories of Mathematical Models and Complexity Order

This module formalizes the core categorical framework of Dmitrii Legatiuk,
*"Mathematical modelling by help of category theory: models and relations between them"*
(`arXiv:2108.06288` v1, Sections 2, 3, and 6, together with Appendix A via Mathlib).

Objects of a category of mathematical models are finite nonempty sets of physical modelling
assumptions (`AssumptionSet`), partially ordered by inclusion so that fewer assumptions correspond
to higher model complexity (`MoreComplex`). A `ModelCategory` specifies a collection of such
assumption sets sharing a common physical dimension, equipped with a formalization mapping into a
type of model instantiations; its object type `ModelCategory.Obj` inherits a canonical partial
order and hence a thin small category structure (`Preorder.smallCategory`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_06288`:

- `AssumptionSet`: finite nonempty set of physical assumptions, with `PartialOrder`
  by subset inclusion (`≤`), strict complexity order `AssumptionSet.MoreComplex` (`⊂`), and
  complexity equality `AssumptionSet.EqualComplexity` (`=`).
- `ModelCategory`: category of mathematical models sharing a physical dimension and
  equipped with a formalization mapping (Section 2, Definition 1), with
  object subtype `ModelCategory.Obj` and full subcategory restriction `ModelCategory.restrict`.
- `ModelCategory.IsTotallyOrdered`,
  `ModelCategory.isTotallyOrdered_iff_chain_and_top`: total vs. partial ordering of
  a category of mathematical models (Section 3, Definition 3).
- `ModelCategory.IsMostComplex`, `ModelCategory.IsSimplest`,
  `ModelCategory.isMostComplex_iff_nonempty_isInitial`,
  `ModelCategory.isSimplest_iff_nonempty_isTerminal`,
  `ModelCategory.existsUnique_mostComplex_and_simplest_of_isTotallyOrdered`:
  characterization and existence/uniqueness of the most complex (initial under inclusion) and
  simplest (terminal under inclusion) objects (Section 3, Corollary 1),
  together with the opposite-category dual characterizations for assumption-weakening orientation.
- `ModelCategory.partiallyOrdered_mostComplex_simplest_cases`,
  `ModelCategory.proposition_partiallyOrdered_realizability`: the four mutually
  exclusive extremal-object configurations for partially ordered categories and explicit finite
  constructions realizing all four cases (Section 3, Proposition 1).
- `ModelCategory.totallyOrdered_or_two_totallyOrdered_subcategories`: a category of
  mathematical models possessing both a most complex and a simplest object is either totally
  ordered or contains at least two distinct totally ordered subcategories containing both extrema
  (Section 3, Theorem 1).
- `ModelCategory.exists_nonempty_totallyOrdered_subcategory`,
  `ModelCategory.exists_maximal_totallyOrdered_subcategory`: every nonempty
  category of mathematical models contains a (maximal) totally ordered subcategory (Section 3,
  Theorem 2).
- `MathModel`: mathematical model as a triple of an assumption set, a model
  instantiation, and a formalization mapping (Section 6, Definition 5).

## Source correspondence

Compiled source: `Mathematics_Legatiuk.tex` (`arXiv:2108.06288` v1).

- Definition 1 (Section 2, lines 136–149):
  `AssumptionSet`, `ModelCategory`, `ModelCategory.Obj`, `ModelCategory.incl`.
- Definition 2 (Section 3, lines 170–172):
  `AssumptionSet.MoreComplex`, `AssumptionSet.EqualComplexity`,
  `AssumptionSet.moreComplex_iff_subset_not_subset`.
- Definition 3 (Section 3, lines 180–191):
  `ModelCategory.allAssumptions`, `ModelCategory.IsTotallyOrdered`,
  `ModelCategory.IsPartiallyOrderedOnly`, `ModelCategory.isTotallyOrdered_iff_chain_and_top`.
- Corollary 1 (Section 3, lines 193–200):
  `ModelCategory.IsMostComplex`, `ModelCategory.IsSimplest`,
  `ModelCategory.isMostComplex_iff_nonempty_isInitial`,
  `ModelCategory.isSimplest_iff_nonempty_isTerminal`,
  `ModelCategory.existsUnique_mostComplex_and_simplest_of_isTotallyOrdered`.
- Proposition 1 (Section 3, lines 202–285):
  `ModelCategory.partiallyOrdered_mostComplex_simplest_cases`,
  `ModelCategory.propCaseI`, `ModelCategory.propCaseII`,
  `ModelCategory.propCaseIII`, `ModelCategory.propCaseIV`,
  `ModelCategory.proposition_partiallyOrdered_realizability`.
- Theorem 1 (Section 3, lines 287–292):
  `ModelCategory.totallyOrdered_or_two_totallyOrdered_subcategories`.
- Theorem 2 (Section 3, lines 294–296):
  `ModelCategory.exists_nonempty_totallyOrdered_subcategory`,
  `ModelCategory.exists_maximal_totallyOrdered_subcategory`.
- Definition 5 (Section 6, lines 619–626):
  `MathModel`, `ModelCategory.toMathModel`.
- Appendix A (initial/terminal objects and subcategories):
  realized directly via Mathlib's `CategoryTheory.Category`, `CategoryTheory.Functor`,
  `CategoryTheory.NatTrans`, `CategoryTheory.Limits.IsInitial`, `CategoryTheory.Limits.IsTerminal`,
  and `ModelCategory.restrict`.

## Formalization notes

See `README.md#formalization-notes` for the arrow-orientation duality between Section 3
(inclusion orientation `⊆`, where the most complex object is initial and the simplest is terminal)
and Section 5 (weakening orientation `⊇`, where the simplest object is initial and the most
complex is terminal). Both dual orientations are proved explicitly below.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace Papers.arxiv_2108_06288

/-! ### 1. Assumption Sets and Complexity Order -/

/-- A finite nonempty set of physical modelling assumptions representing an object of a category
of mathematical models. -/
@[ext]
structure AssumptionSet (α : Type u) : Type u where
  /-- The underlying finite set of physical modelling assumptions. -/
  assumptions : Finset α
  /-- A mathematical model is defined by at least one physical assumption. -/
  nonempty : assumptions.Nonempty

namespace AssumptionSet

variable {α : Type u}

/-- Definitional projection for `AssumptionSet.assumptions`. -/
@[simp]
theorem mk_assumptions (s : Finset α) (hs : s.Nonempty) :
    (AssumptionSet.mk s hs).assumptions = s := rfl

/-- The cardinality of an assumption set is strictly positive. -/
theorem card_pos (A : AssumptionSet α) : 0 < A.assumptions.card :=
  A.nonempty.card_pos

/-- Partial order on assumption sets by subset inclusion: `A ≤ B` iff
`A.assumptions ⊆ B.assumptions`, reflecting that `A` imposes no more restrictions than `B`. -/
instance instPartialOrder : PartialOrder (AssumptionSet α) where
  le A B := A.assumptions ⊆ B.assumptions
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := AssumptionSet.ext (Finset.Subset.antisymm h₁ h₂)

/-- Inclusion characterization of `≤` on `AssumptionSet`. -/
@[simp, grind =]
theorem le_iff {A B : AssumptionSet α} : A ≤ B ↔ A.assumptions ⊆ B.assumptions := Iff.rfl

/-- Strict inclusion characterization of `<` on `AssumptionSet`. -/
@[simp, grind =]
theorem lt_iff {A B : AssumptionSet α} : A < B ↔ A.assumptions ⊂ B.assumptions := Iff.rfl

/-- Morphisms in the preorder category `AssumptionSet α` exist iff subset inclusion holds. -/
@[simp, grind =]
theorem nonempty_hom_iff {A B : AssumptionSet α} :
    Nonempty (A ⟶ B) ↔ A.assumptions ⊆ B.assumptions :=
  ⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩

/-- Model `A` has strictly higher complexity than model `B` iff `A.assumptions ⊂ B.assumptions`,
meaning `A` imposes strictly fewer physical restrictions than `B`. -/
def MoreComplex (A B : AssumptionSet α) : Prop :=
  A.assumptions ⊂ B.assumptions

/-- Definitional formula for `AssumptionSet.MoreComplex`. -/
theorem moreComplex_def (A B : AssumptionSet α) :
    MoreComplex A B = (A.assumptions ⊂ B.assumptions) := rfl

/-- `MoreComplex A B` holds iff `A.assumptions ⊆ B.assumptions` and
`¬ B.assumptions ⊆ A.assumptions`. -/
@[grind =]
theorem moreComplex_iff_subset_not_subset {A B : AssumptionSet α} :
    MoreComplex A B ↔ A.assumptions ⊆ B.assumptions ∧ ¬ B.assumptions ⊆ A.assumptions :=
  Finset.ssubset_iff_subset_ne.trans
    ⟨fun ⟨h, hne⟩ ↦ ⟨h, fun h' ↦ hne (Finset.Subset.antisymm h h')⟩,
     fun ⟨h, hn⟩ ↦ ⟨h, fun heq ↦ hn (heq ▸ Finset.Subset.refl _)⟩⟩

/-- `MoreComplex A B` is equivalent to `A < B` in the inclusion partial order. -/
@[simp, grind =]
theorem moreComplex_iff_lt {A B : AssumptionSet α} : MoreComplex A B ↔ A < B := Iff.rfl

/-- No assumption set is strictly more complex than itself. -/
theorem moreComplex_irrefl (A : AssumptionSet α) : ¬ MoreComplex A A :=
  lt_irrefl A

/-- Higher complexity is asymmetric. -/
theorem moreComplex_asymm {A B : AssumptionSet α} (h : MoreComplex A B) : ¬ MoreComplex B A :=
  lt_asymm h

/-- Higher complexity is transitive. -/
theorem moreComplex_trans {A B C : AssumptionSet α}
    (h₁ : MoreComplex A B) (h₂ : MoreComplex B C) : MoreComplex A C :=
  lt_trans h₁ h₂

/-- Two assumption sets have equal complexity iff their underlying sets of assumptions coincide. -/
def EqualComplexity (A B : AssumptionSet α) : Prop :=
  A.assumptions = B.assumptions

/-- Definitional formula for `AssumptionSet.EqualComplexity`. -/
theorem equalComplexity_def (A B : AssumptionSet α) :
    EqualComplexity A B = (A.assumptions = B.assumptions) := rfl

/-- Equal complexity is equivalent to equality of `AssumptionSet` values. -/
@[simp, grind =]
theorem equalComplexity_iff_eq {A B : AssumptionSet α} : EqualComplexity A B ↔ A = B :=
  ⟨AssumptionSet.ext, congrArg AssumptionSet.assumptions⟩

end AssumptionSet

/-! ### 2. Categories of Mathematical Models and Subcategories -/

/-- A category of mathematical models describing a physical phenomenon in a fixed physical
dimension. Its objects are finite nonempty assumption sets belonging to `objs`, ordered by
inclusion (inducing a thin small category structure via `Preorder.smallCategory`), together with
a formalization mapping `formalization` from each object to a model instantiation in `Mod`. -/
structure ModelCategory (α : Type u) (Mod : Type v) : Type (max u v) where
  /-- The common physical dimension in which all models of the category act. -/
  dimension : ℕ
  /-- The collection of assumption sets forming the objects of the category. -/
  objs : Set (AssumptionSet α)
  /-- The formalization mapping sending each assumption set to a mathematical model
  instantiation (not required to be injective). -/
  formalization : { A : AssumptionSet α // A ∈ objs } → Mod

namespace ModelCategory

variable {α : Type u} {Mod : Type v}

/-- The type of objects of a category of mathematical models `C`. Inherits `PartialOrder` from
`AssumptionSet α` and hence `SmallCategory` via `Preorder.smallCategory`. -/
abbrev Obj (C : ModelCategory α Mod) : Type u :=
  { A : AssumptionSet α // A ∈ C.objs }

/-- Inclusion characterization of `≤` on `C.Obj`. -/
@[simp, grind =]
theorem obj_le_iff {C : ModelCategory α Mod} {A B : C.Obj} :
    A ≤ B ↔ A.1.assumptions ⊆ B.1.assumptions := Iff.rfl

/-- Strict inclusion characterization of `<` on `C.Obj`. -/
@[simp, grind =]
theorem obj_lt_iff {C : ModelCategory α Mod} {A B : C.Obj} :
    A < B ↔ A.1.assumptions ⊂ B.1.assumptions := Iff.rfl

/-- Morphisms in `C.Obj` exist iff subset inclusion holds on the underlying assumption sets. -/
@[simp, grind =]
theorem obj_nonempty_hom_iff {C : ModelCategory α Mod} {A B : C.Obj} :
    Nonempty (A ⟶ B) ↔ A.1.assumptions ⊆ B.1.assumptions :=
  ⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩

/-- Canonical inclusion functor from `C.Obj` into the ambient category `AssumptionSet α`. -/
@[simps]
def incl (C : ModelCategory α Mod) : C.Obj ⥤ AssumptionSet α where
  obj A := A.1
  map f := homOfLE (leOfHom f)

/-- Definitional formula for `ModelCategory.incl`. -/
theorem incl_def (C : ModelCategory α Mod) :
    C.incl = { obj := Subtype.val, map := fun f ↦ homOfLE (leOfHom f) } := rfl

/-- The inclusion functor `C.incl` is full. -/
instance instFullIncl (C : ModelCategory α Mod) : C.incl.Full where
  map_surjective f := ⟨homOfLE (leOfHom f), rfl⟩

/-- The inclusion functor `C.incl` is faithful. -/
instance instFaithfulIncl (C : ModelCategory α Mod) : C.incl.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The full subcategory of a model category `C` spanned by a subset `S ⊆ C.objs`, inheriting the
physical dimension and restricted formalization mapping. -/
def restrict (C : ModelCategory α Mod) (S : Set (AssumptionSet α)) (hS : S ⊆ C.objs) :
    ModelCategory α Mod where
  dimension := C.dimension
  objs := S
  formalization A := C.formalization ⟨A.1, hS A.2⟩

/-- Definitional formula for `ModelCategory.restrict`. -/
theorem restrict_def (C : ModelCategory α Mod) (S : Set (AssumptionSet α)) (hS : S ⊆ C.objs) :
    C.restrict S hS =
      { dimension := C.dimension
        objs := S
        formalization := fun A ↦ C.formalization ⟨A.1, hS A.2⟩ } := rfl

/-- The dimension of a restricted subcategory equals the ambient dimension. -/
@[simp, grind =]
theorem restrict_dimension (C : ModelCategory α Mod) (S : Set (AssumptionSet α))
    (hS : S ⊆ C.objs) : (C.restrict S hS).dimension = C.dimension := rfl

/-- The objects of `C.restrict S hS` are precisely `S`. -/
@[simp, grind =]
theorem restrict_objs (C : ModelCategory α Mod) (S : Set (AssumptionSet α))
    (hS : S ⊆ C.objs) : (C.restrict S hS).objs = S := rfl

/-- The formalization mapping on `C.restrict S hS` agrees with `C.formalization`. -/
@[simp, grind =]
theorem restrict_formalization (C : ModelCategory α Mod) (S : Set (AssumptionSet α))
    (hS : S ⊆ C.objs) (A : (C.restrict S hS).Obj) :
    (C.restrict S hS).formalization A = C.formalization ⟨A.1, hS A.2⟩ := rfl

/-- The canonical subcategory inclusion functor `(C.restrict S hS).Obj ⥤ C.Obj`. -/
@[simps]
def restrictIncl (C : ModelCategory α Mod) (S : Set (AssumptionSet α)) (hS : S ⊆ C.objs) :
    (C.restrict S hS).Obj ⥤ C.Obj where
  obj A := ⟨A.1, hS A.2⟩
  map f := homOfLE (leOfHom f)

/-- Definitional formula for `ModelCategory.restrictIncl`. -/
theorem restrictIncl_def (C : ModelCategory α Mod) (S : Set (AssumptionSet α))
    (hS : S ⊆ C.objs) :
    C.restrictIncl S hS =
      { obj := fun A ↦ ⟨A.1, hS A.2⟩, map := fun f ↦ homOfLE (leOfHom f) } := rfl

/-- The subcategory inclusion `C.restrictIncl S hS` is full. -/
instance instFullRestrictIncl (C : ModelCategory α Mod) (S : Set (AssumptionSet α))
    (hS : S ⊆ C.objs) : (C.restrictIncl S hS).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), rfl⟩

/-- The subcategory inclusion `C.restrictIncl S hS` is faithful. -/
instance instFaithfulRestrictIncl (C : ModelCategory α Mod) (S : Set (AssumptionSet α))
    (hS : S ⊆ C.objs) : (C.restrictIncl S hS).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The union of all modelling assumptions appearing in the objects of `C`. -/
def allAssumptions (C : ModelCategory α Mod) : Set α :=
  ⋃ A ∈ C.objs, (A.assumptions : Set α)

/-- Definitional formula for `ModelCategory.allAssumptions`. -/
theorem allAssumptions_def (C : ModelCategory α Mod) :
    C.allAssumptions = ⋃ A ∈ C.objs, (A.assumptions : Set α) := rfl

/-- Membership in `C.allAssumptions`. -/
@[simp, grind =]
theorem mem_allAssumptions {C : ModelCategory α Mod} {x : α} :
    x ∈ C.allAssumptions ↔ ∃ A ∈ C.objs, x ∈ A.assumptions := by
  simp [allAssumptions]

/-- Every object's assumption set is contained in `C.allAssumptions`. -/
theorem assumptions_subset_allAssumptions {C : ModelCategory α Mod} (A : C.Obj) :
    (A.1.assumptions : Set α) ⊆ C.allAssumptions :=
  fun _ hx ↦ mem_allAssumptions.mpr ⟨A.1, A.2, hx⟩

/-! ### 3. Total vs. Partial Ordering and Extremal Objects -/

/-- A category of mathematical models `C` is totally ordered if every pair of objects is
comparable with respect to complexity (subset inclusion). -/
def IsTotallyOrdered (C : ModelCategory α Mod) : Prop :=
  ∀ A B : C.Obj, A ≤ B ∨ B ≤ A

/-- Definitional formula for `ModelCategory.IsTotallyOrdered`. -/
theorem isTotallyOrdered_def (C : ModelCategory α Mod) :
    C.IsTotallyOrdered = ∀ A B : C.Obj, A ≤ B ∨ B ≤ A := rfl

/-- A category of mathematical models is strictly (properly) partially ordered when it is not
totally ordered, i.e. it contains at least one pair of incomparable models. -/
def IsPartiallyOrderedOnly (C : ModelCategory α Mod) : Prop :=
  ¬ C.IsTotallyOrdered

/-- Definitional formula for `ModelCategory.IsPartiallyOrderedOnly`. -/
theorem isPartiallyOrderedOnly_def (C : ModelCategory α Mod) :
    C.IsPartiallyOrderedOnly = ¬ C.IsTotallyOrdered := rfl

/-- Incomparability witness characterization of `IsPartiallyOrderedOnly`. -/
theorem isPartiallyOrderedOnly_iff_exists_incomparable {C : ModelCategory α Mod} :
    C.IsPartiallyOrderedOnly ↔ ∃ A B : C.Obj, ¬ A ≤ B ∧ ¬ B ≤ A := by
  unfold IsPartiallyOrderedOnly IsTotallyOrdered
  push Not
  rfl

/-- Every subcategory of a totally ordered model category is totally ordered. -/
theorem IsTotallyOrdered.restrict {C : ModelCategory α Mod} (h : C.IsTotallyOrdered)
    (S : Set (AssumptionSet α)) (hS : S ⊆ C.objs) :
    (C.restrict S hS).IsTotallyOrdered :=
  fun A B ↦ h ⟨A.1, hS A.2⟩ ⟨B.1, hS B.2⟩

/-- `A` is the most complex object of `C` if `A ≤ B` (i.e., `A.assumptions ⊆ B.assumptions`) for
every object `B` of `C`. -/
def IsMostComplex (C : ModelCategory α Mod) (A : C.Obj) : Prop :=
  ∀ B : C.Obj, A ≤ B

/-- Definitional formula for `ModelCategory.IsMostComplex`. -/
theorem isMostComplex_def (C : ModelCategory α Mod) (A : C.Obj) :
    C.IsMostComplex A = ∀ B : C.Obj, A ≤ B := rfl

/-- `A` is the simplest object of `C` if `B ≤ A` (i.e., `B.assumptions ⊆ A.assumptions`) for every
object `B` of `C`. -/
def IsSimplest (C : ModelCategory α Mod) (A : C.Obj) : Prop :=
  ∀ B : C.Obj, B ≤ A

/-- Definitional formula for `ModelCategory.IsSimplest`. -/
theorem isSimplest_def (C : ModelCategory α Mod) (A : C.Obj) :
    C.IsSimplest A = ∀ B : C.Obj, B ≤ A := rfl

/-- Strict complexity characterization of `IsMostComplex`: `A` is most complex iff `A` has strictly
higher complexity than every other object `B ≠ A`. -/
theorem isMostComplex_iff_moreComplex_ne {C : ModelCategory α Mod} {A : C.Obj} :
    C.IsMostComplex A ↔ ∀ B : C.Obj, B ≠ A → AssumptionSet.MoreComplex A.1 B.1 := by
  refine ⟨fun h B hne ↦ lt_of_le_of_ne (h B)
    (fun heq ↦ hne (Subtype.ext (AssumptionSet.ext heq.symm))), fun h B ↦ ?_⟩
  by_cases hBA : B = A
  · subst hBA; exact le_rfl
  · exact le_of_lt (h B hBA)

/-- Union characterization of `IsSimplest`: `A` is simplest iff its assumption set equals the union
of all assumption sets in `C`. -/
theorem isSimplest_iff_eq_allAssumptions {C : ModelCategory α Mod} {A : C.Obj} :
    C.IsSimplest A ↔ (A.1.assumptions : Set α) = C.allAssumptions := by
  refine ⟨fun h ↦ Set.Subset.antisymm (assumptions_subset_allAssumptions A) (fun x hx ↦ ?_),
    fun h B x hx ↦ ?_⟩
  · obtain ⟨B, hB, hxB⟩ := mem_allAssumptions.mp hx
    exact h ⟨B, hB⟩ hxB
  · have hx' : x ∈ C.allAssumptions := mem_allAssumptions.mpr ⟨B.1, B.2, hx⟩
    rw [← h] at hx'
    exact hx'

/-- Uniqueness of the most complex object in any model category. -/
theorem IsMostComplex.unique {C : ModelCategory α Mod} {A₁ A₂ : C.Obj}
    (h₁ : C.IsMostComplex A₁) (h₂ : C.IsMostComplex A₂) : A₁ = A₂ :=
  le_antisymm (h₁ A₂) (h₂ A₁)

/-- Uniqueness of the simplest object in any model category. -/
theorem IsSimplest.unique {C : ModelCategory α Mod} {A₁ A₂ : C.Obj}
    (h₁ : C.IsSimplest A₁) (h₂ : C.IsSimplest A₂) : A₁ = A₂ :=
  le_antisymm (h₂ A₁) (h₁ A₂)

/-- Under the inclusion orientation `⊆`, an object `A` is most complex iff it is initial in `C.Obj`.
-/
theorem isMostComplex_iff_nonempty_isInitial {C : ModelCategory α Mod} {A : C.Obj} :
    C.IsMostComplex A ↔ Nonempty (Limits.IsInitial A) := by
  refine ⟨fun h ↦ ⟨Limits.IsInitial.ofUniqueHom (fun B ↦ homOfLE (h B))
    (fun _ _ ↦ Subsingleton.elim _ _)⟩, fun ⟨h⟩ B ↦ leOfHom (h.to B)⟩

/-- Under the inclusion orientation `⊆`, an object `A` is simplest iff it is terminal in `C.Obj`. -/
theorem isSimplest_iff_nonempty_isTerminal {C : ModelCategory α Mod} {A : C.Obj} :
    C.IsSimplest A ↔ Nonempty (Limits.IsTerminal A) := by
  refine ⟨fun h ↦ ⟨Limits.IsTerminal.ofUniqueHom (fun B ↦ homOfLE (h B))
    (fun _ _ ↦ Subsingleton.elim _ _)⟩, fun ⟨h⟩ B ↦ leOfHom (h.from B)⟩

/-- Under the dual assumption-weakening orientation `C.Objᵒᵖ` (arrows `B ⟶ A` when `A ⊆ B`),
`A` is simplest iff `Opposite.op A` is initial in `C.Objᵒᵖ`. -/
theorem isSimplest_iff_nonempty_isInitial_op {C : ModelCategory α Mod} {A : C.Obj} :
    C.IsSimplest A ↔ Nonempty (Limits.IsInitial (Opposite.op A)) := by
  refine ⟨fun h ↦ ⟨Limits.IsInitial.ofUniqueHom (fun B ↦ (homOfLE (h B.unop)).op)
    (fun _ m ↦ by cases m; exact congrArg Quiver.Hom.op (Subsingleton.elim _ _))⟩,
    fun ⟨h⟩ B ↦ leOfHom (h.to (Opposite.op B)).unop⟩

/-- Under the dual assumption-weakening orientation `C.Objᵒᵖ` (arrows `B ⟶ A` when `A ⊆ B`),
`A` is most complex iff `Opposite.op A` is terminal in `C.Objᵒᵖ`. -/
theorem isMostComplex_iff_nonempty_isTerminal_op {C : ModelCategory α Mod} {A : C.Obj} :
    C.IsMostComplex A ↔ Nonempty (Limits.IsTerminal (Opposite.op A)) := by
  refine ⟨fun h ↦ ⟨Limits.IsTerminal.ofUniqueHom (fun B ↦ (homOfLE (h B.unop)).op)
    (fun _ m ↦ by cases m; exact congrArg Quiver.Hom.op (Subsingleton.elim _ _))⟩,
    fun ⟨h⟩ B ↦ leOfHom (h.from (Opposite.op B)).unop⟩

/-- **Characterization of finite totally ordered model categories**
(`\label{Definition:partially_totally_categories}`): for a finite nonempty category `C` with
`n = Fintype.card C.Obj`, `C` is totally ordered iff its objects admit a strictly increasing chain
enumeration `e : Fin n ≃ C.Obj` (so `(e i).1.assumptions ⊂ (e j).1.assumptions` for `i < j`)
whose last element equals the union `C.allAssumptions` of all assumptions used in `C`. -/
theorem isTotallyOrdered_iff_chain_and_top {C : ModelCategory α Mod} [Fintype C.Obj]
    (hpos : 0 < Fintype.card C.Obj) :
    C.IsTotallyOrdered ↔
      ∃ e : Fin (Fintype.card C.Obj) ≃ C.Obj,
        (∀ i j, i < j → AssumptionSet.MoreComplex (e i).1 (e j).1) ∧
        ((e ⟨Fintype.card C.Obj - 1, Nat.sub_lt hpos Nat.one_pos⟩).1.assumptions : Set α) =
          C.allAssumptions := by
  classical
  refine ⟨fun hTot ↦ ?_, fun ⟨e, hstrict, _⟩ A B ↦ ?_⟩
  · let instLin : LinearOrder C.Obj :=
      { (inferInstance : PartialOrder C.Obj) with
        le_total := hTot
        toDecidableLE := Classical.decRel _ }
    let e₀ : Fin (Fintype.card C.Obj) ≃o ({ x : C.Obj // x ∈ (Finset.univ : Finset C.Obj) }) :=
      @Finset.orderIsoOfFin C.Obj instLin Finset.univ (Fintype.card C.Obj) Finset.card_univ
    let eUniv : ({ x : C.Obj // x ∈ (Finset.univ : Finset C.Obj) }) ≃o C.Obj :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let e : Fin (Fintype.card C.Obj) ≃o C.Obj := e₀.trans eUniv
    refine ⟨e.toEquiv, fun i j hij ↦ ?_, ?_⟩
    · exact @OrderIso.lt_iff_lt (Fin (Fintype.card C.Obj)) C.Obj _ instLin.toPreorder e i j |>.mpr
        hij
    · apply isSimplest_iff_eq_allAssumptions.mp
      intro B
      have hidx : e.symm B ≤ ⟨Fintype.card C.Obj - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
        Nat.le_sub_one_of_lt (e.symm B).2
      have hle : e (e.symm B) ≤ e ⟨Fintype.card C.Obj - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
        e.monotone hidx
      simpa using hle
  · have hmono : ∀ i j, i ≤ j → e i ≤ e j := fun i j hij ↦ by
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hstrict i j hlt)
      · exact le_rfl
    rcases le_total (e.symm A) (e.symm B) with h | h
    · left; simpa using hmono _ _ h
    · right; simpa using hmono _ _ h

/-- **Corollary 1** (`\label{Corollary:simplest_most_complex}`): in a finite nonempty totally
ordered category of mathematical models, there exist a unique most complex object and a unique
simplest object. -/
theorem existsUnique_mostComplex_and_simplest_of_isTotallyOrdered
    {C : ModelCategory α Mod} [Finite C.Obj] [Nonempty C.Obj] (hTot : C.IsTotallyOrdered) :
    (∃! A : C.Obj, C.IsMostComplex A) ∧ (∃! B : C.Obj, C.IsSimplest B) := by
  classical
  have : Fintype C.Obj := Fintype.ofFinite C.Obj
  let instLin : LinearOrder C.Obj :=
    { (inferInstance : PartialOrder C.Obj) with
      le_total := hTot
      toDecidableLE := Classical.decRel _ }
  have hne : (Finset.univ : Finset C.Obj).Nonempty := Finset.univ_nonempty
  obtain ⟨A, -, hAmin⟩ := @Finset.exists_min_image C.Obj C.Obj instLin Finset.univ id hne
  obtain ⟨B, -, hBmax⟩ := @Finset.exists_max_image C.Obj C.Obj instLin Finset.univ id hne
  have hA : C.IsMostComplex A := fun X ↦ hAmin X (Finset.mem_univ X)
  have hB : C.IsSimplest B := fun X ↦ hBmax X (Finset.mem_univ X)
  exact ⟨⟨A, hA, fun _ hX ↦ hX.unique hA⟩, ⟨B, hB, fun _ hX ↦ hX.unique hB⟩⟩

/-- In a finite nonempty totally ordered category of mathematical models, both categorical initial
and terminal objects exist (corresponding to the most complex and simplest objects, respectively).
-/
theorem hasInitial_and_hasTerminal_of_isTotallyOrdered
    {C : ModelCategory α Mod} [Finite C.Obj] [Nonempty C.Obj] (hTot : C.IsTotallyOrdered) :
    Limits.HasInitial C.Obj ∧ Limits.HasTerminal C.Obj := by
  obtain ⟨⟨A, hA, _⟩, ⟨B, hB, _⟩⟩ :=
    existsUnique_mostComplex_and_simplest_of_isTotallyOrdered hTot
  obtain ⟨hInit⟩ := isMostComplex_iff_nonempty_isInitial.mp hA
  obtain ⟨hTerm⟩ := isSimplest_iff_nonempty_isTerminal.mp hB
  exact ⟨hInit.hasInitial, hTerm.hasTerminal⟩

/-! ### 4. Proposition 1: Four Extremal Configurations for Partially Ordered Categories -/

/-- **Proposition 1 (exhaustiveness)** (`\label{Proposition:partially_simplest_complex}`): for any
category of mathematical models `C`, exactly one of the four extremal-object configurations holds:
(i) neither most complex nor simplest exists; (ii) most complex exists, simplest does not;
(iii) most complex does not exist, simplest exists; (iv) both exist simultaneously. -/
theorem partiallyOrdered_mostComplex_simplest_cases (C : ModelCategory α Mod) :
    ((¬ ∃ A : C.Obj, C.IsMostComplex A) ∧ (¬ ∃ B : C.Obj, C.IsSimplest B)) ∨
    ((∃ A : C.Obj, C.IsMostComplex A) ∧ (¬ ∃ B : C.Obj, C.IsSimplest B)) ∨
    ((¬ ∃ A : C.Obj, C.IsMostComplex A) ∧ (∃ B : C.Obj, C.IsSimplest B)) ∨
    ((∃ A : C.Obj, C.IsMostComplex A) ∧ (∃ B : C.Obj, C.IsSimplest B)) := by
  by_cases hM : ∃ A : C.Obj, C.IsMostComplex A <;> by_cases hS : ∃ B : C.Obj, C.IsSimplest B
  · exact Or.inr (Or.inr (Or.inr ⟨hM, hS⟩))
  · exact Or.inr (Or.inl ⟨hM, hS⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hM, hS⟩))
  · exact Or.inl ⟨hM, hS⟩

/-- Explicit finite 4-object model category realizing Proposition 1, Case (i):
objects `{0, 1, 2}`, `{0, 1, 3}`, `{0}`, `{1}`. Properly partially ordered, with neither a most
complex nor a simplest object. -/
def propCaseI : ModelCategory ℕ Unit where
  dimension := 1
  objs :=
    { ⟨{0, 1, 2}, by simp⟩,
      ⟨{0, 1, 3}, by simp⟩,
      ⟨{0}, by simp⟩,
      ⟨{1}, by simp⟩ }
  formalization _ := ()

/-- Explicit finite 3-object model category realizing Proposition 1, Case (ii):
objects `{0}`, `{0, 1}`, `{0, 2}`. Properly partially ordered, with most complex object `{0}`
and no simplest object. -/
def propCaseII : ModelCategory ℕ Unit where
  dimension := 1
  objs :=
    { ⟨{0}, by simp⟩,
      ⟨{0, 1}, by simp⟩,
      ⟨{0, 2}, by simp⟩ }
  formalization _ := ()

/-- Explicit finite 3-object model category realizing Proposition 1, Case (iii):
objects `{0}`, `{1}`, `{0, 1}`. Properly partially ordered, with no most complex object and
simplest object `{0, 1}`. -/
def propCaseIII : ModelCategory ℕ Unit where
  dimension := 1
  objs :=
    { ⟨{0}, by simp⟩,
      ⟨{1}, by simp⟩,
      ⟨{0, 1}, by simp⟩ }
  formalization _ := ()

/-- Explicit finite 6-object model category realizing Proposition 1, Case (iv):
objects `{0, 1, 2, 3}`, `{0, 1, 3}`, `{0, 1, 2}`, `{0, 3}`, `{0, 1}`, `{0}`. Properly partially
ordered, with both most complex object `{0}` and simplest object `{0, 1, 2, 3}`. -/
def propCaseIV : ModelCategory ℕ Unit where
  dimension := 1
  objs :=
    { ⟨{0, 1, 2, 3}, by simp⟩,
      ⟨{0, 1, 3}, by simp⟩,
      ⟨{0, 1, 2}, by simp⟩,
      ⟨{0, 3}, by simp⟩,
      ⟨{0, 1}, by simp⟩,
      ⟨{0}, by simp⟩ }
  formalization _ := ()

private theorem finite_propCaseI : Finite propCaseI.Obj := by
  have hfin : propCaseI.objs.Finite := by simp [propCaseI]
  exact hfin.to_subtype

private theorem finite_propCaseII : Finite propCaseII.Obj := by
  have hfin : propCaseII.objs.Finite := by simp [propCaseII]
  exact hfin.to_subtype

private theorem finite_propCaseIII : Finite propCaseIII.Obj := by
  have hfin : propCaseIII.objs.Finite := by simp [propCaseIII]
  exact hfin.to_subtype

private theorem finite_propCaseIV : Finite propCaseIV.Obj := by
  have hfin : propCaseIV.objs.Finite := by simp [propCaseIV]
  exact hfin.to_subtype

/-- Verification of Proposition 1, Case (i) on `propCaseI`. -/
theorem propCaseI_spec :
    propCaseI.IsPartiallyOrderedOnly ∧
      (¬ ∃ A : propCaseI.Obj, propCaseI.IsMostComplex A) ∧
      (¬ ∃ B : propCaseI.Obj, propCaseI.IsSimplest B) := by
  let a1 : propCaseI.Obj := ⟨⟨{0, 1, 2}, by simp⟩, by simp [propCaseI]⟩
  let a2 : propCaseI.Obj := ⟨⟨{0, 1, 3}, by simp⟩, by simp [propCaseI]⟩
  let a3 : propCaseI.Obj := ⟨⟨{0}, by simp⟩, by simp [propCaseI]⟩
  let a4 : propCaseI.Obj := ⟨⟨{1}, by simp⟩, by simp [propCaseI]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isPartiallyOrderedOnly_iff_exists_incomparable]
    refine ⟨a1, a2, ?_, ?_⟩
    · intro h; have : (2 : ℕ) ∈ ({0, 1, 3} : Finset ℕ) := h (by simp [a1]); simp at this
    · intro h; have : (3 : ℕ) ∈ ({0, 1, 2} : Finset ℕ) := h (by simp [a2]); simp at this
  · rintro ⟨A, hA⟩
    have hA3 : A.1.assumptions ⊆ {0} := hA a3
    have hA4 : A.1.assumptions ⊆ {1} := hA a4
    obtain ⟨x, hx⟩ := A.1.nonempty
    have hx0 : x = 0 := Finset.mem_singleton.mp (hA3 hx)
    have hx1 : x = 1 := Finset.mem_singleton.mp (hA4 hx)
    omega
  · rintro ⟨B, hB⟩
    have h2 : (2 : ℕ) ∈ B.1.assumptions := hB a1 (by simp [a1])
    have h3 : (3 : ℕ) ∈ B.1.assumptions := hB a2 (by simp [a2])
    have hBmem := B.2
    simp only [propCaseI, Set.mem_insert_iff, Set.mem_singleton_iff] at hBmem
    rcases hBmem with h | h | h | h <;> rw [h] at h2 h3 <;> simp at h2 h3

/-- Verification of Proposition 1, Case (ii) on `propCaseII`. -/
theorem propCaseII_spec :
    propCaseII.IsPartiallyOrderedOnly ∧
      (∃ A : propCaseII.Obj, propCaseII.IsMostComplex A) ∧
      (¬ ∃ B : propCaseII.Obj, propCaseII.IsSimplest B) := by
  let a1 : propCaseII.Obj := ⟨⟨{0}, by simp⟩, by simp [propCaseII]⟩
  let a2 : propCaseII.Obj := ⟨⟨{0, 1}, by simp⟩, by simp [propCaseII]⟩
  let a3 : propCaseII.Obj := ⟨⟨{0, 2}, by simp⟩, by simp [propCaseII]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isPartiallyOrderedOnly_iff_exists_incomparable]
    refine ⟨a2, a3, ?_, ?_⟩
    · intro h; have : (1 : ℕ) ∈ ({0, 2} : Finset ℕ) := h (by simp [a2]); simp at this
    · intro h; have : (2 : ℕ) ∈ ({0, 1} : Finset ℕ) := h (by simp [a3]); simp at this
  · refine ⟨a1, fun B ↦ ?_⟩
    rw [obj_le_iff]
    have hBmem := B.2
    simp only [propCaseII, Set.mem_insert_iff, Set.mem_singleton_iff] at hBmem
    rcases hBmem with h | h | h <;> rw [h] <;> intro x hx <;> simp [a1] at hx ⊢ <;> omega
  · rintro ⟨B, hB⟩
    have h1 : (1 : ℕ) ∈ B.1.assumptions := hB a2 (by simp [a2])
    have h2 : (2 : ℕ) ∈ B.1.assumptions := hB a3 (by simp [a3])
    have hBmem := B.2
    simp only [propCaseII, Set.mem_insert_iff, Set.mem_singleton_iff] at hBmem
    rcases hBmem with h | h | h <;> rw [h] at h1 h2 <;> simp at h1 h2

/-- Verification of Proposition 1, Case (iii) on `propCaseIII`. -/
theorem propCaseIII_spec :
    propCaseIII.IsPartiallyOrderedOnly ∧
      (¬ ∃ A : propCaseIII.Obj, propCaseIII.IsMostComplex A) ∧
      (∃ B : propCaseIII.Obj, propCaseIII.IsSimplest B) := by
  let a1 : propCaseIII.Obj := ⟨⟨{0}, by simp⟩, by simp [propCaseIII]⟩
  let a2 : propCaseIII.Obj := ⟨⟨{1}, by simp⟩, by simp [propCaseIII]⟩
  let a3 : propCaseIII.Obj := ⟨⟨{0, 1}, by simp⟩, by simp [propCaseIII]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isPartiallyOrderedOnly_iff_exists_incomparable]
    refine ⟨a1, a2, ?_, ?_⟩
    · intro h; have : (0 : ℕ) ∈ ({1} : Finset ℕ) := h (by simp [a1]); simp at this
    · intro h; have : (1 : ℕ) ∈ ({0} : Finset ℕ) := h (by simp [a2]); simp at this
  · rintro ⟨A, hA⟩
    obtain ⟨x, hx⟩ := A.1.nonempty
    have hx0 : x = 0 := Finset.mem_singleton.mp (hA a1 hx)
    have hx1 : x = 1 := Finset.mem_singleton.mp (hA a2 hx)
    omega
  · refine ⟨a3, fun B ↦ ?_⟩
    rw [obj_le_iff]
    have hBmem := B.2
    simp only [propCaseIII, Set.mem_insert_iff, Set.mem_singleton_iff] at hBmem
    rcases hBmem with h | h | h <;> rw [h] <;> intro x hx <;> simp [a3] at hx ⊢ <;> omega

/-- Verification of Proposition 1, Case (iv) on `propCaseIV`. -/
theorem propCaseIV_spec :
    propCaseIV.IsPartiallyOrderedOnly ∧
      (∃ A : propCaseIV.Obj, propCaseIV.IsMostComplex A) ∧
      (∃ B : propCaseIV.Obj, propCaseIV.IsSimplest B) := by
  let top : propCaseIV.Obj := ⟨⟨{0, 1, 2, 3}, by simp⟩, by simp [propCaseIV]⟩
  let b : propCaseIV.Obj := ⟨⟨{0, 1, 3}, by simp⟩, by simp [propCaseIV]⟩
  let c : propCaseIV.Obj := ⟨⟨{0, 1, 2}, by simp⟩, by simp [propCaseIV]⟩
  let bot : propCaseIV.Obj := ⟨⟨{0}, by simp⟩, by simp [propCaseIV]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isPartiallyOrderedOnly_iff_exists_incomparable]
    refine ⟨b, c, ?_, ?_⟩
    · intro h; have : (3 : ℕ) ∈ ({0, 1, 2} : Finset ℕ) := h (by simp [b]); simp at this
    · intro h; have : (2 : ℕ) ∈ ({0, 1, 3} : Finset ℕ) := h (by simp [c]); simp at this
  · refine ⟨bot, fun B ↦ ?_⟩
    rw [obj_le_iff]
    have hBmem := B.2
    simp only [propCaseIV, Set.mem_insert_iff, Set.mem_singleton_iff] at hBmem
    rcases hBmem with h | h | h | h | h | h <;>
      rw [h] <;> intro x hx <;> simp [bot] at hx ⊢ <;> omega
  · refine ⟨top, fun B ↦ ?_⟩
    rw [obj_le_iff]
    have hBmem := B.2
    simp only [propCaseIV, Set.mem_insert_iff, Set.mem_singleton_iff] at hBmem
    rcases hBmem with h | h | h | h | h | h <;>
      rw [h] <;> intro x hx <;> simp [top] at hx ⊢ <;> omega

/-- **Proposition 1 (realizability)** (`\label{Proposition:partially_simplest_complex}`): all four
extremal-object configurations (i)–(iv) are simultaneously realizable by finite nonempty strictly
partially ordered categories of mathematical models. -/
theorem proposition_partiallyOrdered_realizability :
    (∃ C : ModelCategory ℕ Unit, Finite C.Obj ∧ Nonempty C.Obj ∧ C.IsPartiallyOrderedOnly ∧
      (¬ ∃ A : C.Obj, C.IsMostComplex A) ∧ (¬ ∃ B : C.Obj, C.IsSimplest B)) ∧
    (∃ C : ModelCategory ℕ Unit, Finite C.Obj ∧ Nonempty C.Obj ∧ C.IsPartiallyOrderedOnly ∧
      (∃ A : C.Obj, C.IsMostComplex A) ∧ (¬ ∃ B : C.Obj, C.IsSimplest B)) ∧
    (∃ C : ModelCategory ℕ Unit, Finite C.Obj ∧ Nonempty C.Obj ∧ C.IsPartiallyOrderedOnly ∧
      (¬ ∃ A : C.Obj, C.IsMostComplex A) ∧ (∃ B : C.Obj, C.IsSimplest B)) ∧
    (∃ C : ModelCategory ℕ Unit, Finite C.Obj ∧ Nonempty C.Obj ∧ C.IsPartiallyOrderedOnly ∧
      (∃ A : C.Obj, C.IsMostComplex A) ∧ (∃ B : C.Obj, C.IsSimplest B)) := by
  have hI : Nonempty propCaseI.Obj := ⟨⟨⟨{0}, by simp⟩, by simp [propCaseI]⟩⟩
  have hII : Nonempty propCaseII.Obj := ⟨⟨⟨{0}, by simp⟩, by simp [propCaseII]⟩⟩
  have hIII : Nonempty propCaseIII.Obj := ⟨⟨⟨{0}, by simp⟩, by simp [propCaseIII]⟩⟩
  have hIV : Nonempty propCaseIV.Obj := ⟨⟨⟨{0}, by simp⟩, by simp [propCaseIV]⟩⟩
  exact ⟨⟨propCaseI, finite_propCaseI, hI, propCaseI_spec⟩,
    ⟨propCaseII, finite_propCaseII, hII, propCaseII_spec⟩,
    ⟨propCaseIII, finite_propCaseIII, hIII, propCaseIII_spec⟩,
    ⟨propCaseIV, finite_propCaseIV, hIV, propCaseIV_spec⟩⟩

/-! ### 5. Theorems 1 and 2: Totally Ordered Subcategories -/

private theorem restrict_triple_isTotallyOrdered {C : ModelCategory α Mod}
    {A₁ Z Aₙ : C.Obj} (hMin : C.IsMostComplex A₁) (hMax : C.IsSimplest Aₙ)
    (hS : ({A₁.1, Z.1, Aₙ.1} : Set (AssumptionSet α)) ⊆ C.objs) :
    (C.restrict {A₁.1, Z.1, Aₙ.1} hS).IsTotallyOrdered := by
  intro U V
  have hUmem := U.2
  have hVmem := V.2
  simp only [restrict_objs, Set.mem_insert_iff, Set.mem_singleton_iff] at hUmem hVmem
  rcases hUmem with hU | hU | hU <;> rcases hVmem with hV | hV | hV
  · left; rw [obj_le_iff, hU, hV]
  · left; rw [obj_le_iff, hU]; exact hMin ⟨V.1, hS V.2⟩
  · left; rw [obj_le_iff, hU]; exact hMin ⟨V.1, hS V.2⟩
  · right; rw [obj_le_iff, hV]; exact hMin ⟨U.1, hS U.2⟩
  · left; rw [obj_le_iff, hU, hV]
  · left; rw [obj_le_iff, hV]; exact hMax ⟨U.1, hS U.2⟩
  · right; rw [obj_le_iff, hV]; exact hMin ⟨U.1, hS U.2⟩
  · right; rw [obj_le_iff, hU]; exact hMax ⟨V.1, hS V.2⟩
  · left; rw [obj_le_iff, hU, hV]

/-- **Theorem 1** (`\label{Theorem:Partially_totally_ordered}`): if a category of mathematical
models `C` possesses both a most complex object `A₁` and a simplest object `Aₙ`, then `C` is
either totally ordered, or contains at least two distinct (and mutually incomparable) totally
ordered subcategories both containing `A₁` and `Aₙ`. -/
theorem totallyOrdered_or_two_totallyOrdered_subcategories
    {C : ModelCategory α Mod} {A₁ Aₙ : C.Obj}
    (hMin : C.IsMostComplex A₁) (hMax : C.IsSimplest Aₙ) :
    C.IsTotallyOrdered ∨
      ∃ (S₁ S₂ : Set (AssumptionSet α)) (h₁ : S₁ ⊆ C.objs) (h₂ : S₂ ⊆ C.objs),
        S₁ ≠ S₂ ∧
        A₁.1 ∈ S₁ ∧ Aₙ.1 ∈ S₁ ∧
        A₁.1 ∈ S₂ ∧ Aₙ.1 ∈ S₂ ∧
        (C.restrict S₁ h₁).IsTotallyOrdered ∧
        (C.restrict S₂ h₂).IsTotallyOrdered := by
  by_cases hTot : C.IsTotallyOrdered
  · exact Or.inl hTot
  · right
    obtain ⟨X, Y, hXY, hYX⟩ := isPartiallyOrderedOnly_iff_exists_incomparable.mp hTot
    let S₁ : Set (AssumptionSet α) := {A₁.1, X.1, Aₙ.1}
    let S₂ : Set (AssumptionSet α) := {A₁.1, Y.1, Aₙ.1}
    have h₁ : S₁ ⊆ C.objs := by
      rintro Z (rfl | rfl | rfl)
      · exact A₁.2
      · exact X.2
      · exact Aₙ.2
    have h₂ : S₂ ⊆ C.objs := by
      rintro Z (rfl | rfl | rfl)
      · exact A₁.2
      · exact Y.2
      · exact Aₙ.2
    have hne : S₁ ≠ S₂ := by
      intro heq
      have hXmem : X.1 ∈ S₂ := heq ▸ (by simp [S₁])
      rcases hXmem with hXA₁ | hXYeq | hXAₙ
      · exact hXY (show X.1.assumptions ⊆ Y.1.assumptions from hXA₁ ▸ hMin Y)
      · exact hXY (show X.1.assumptions ⊆ Y.1.assumptions from hXYeq ▸ Finset.Subset.refl _)
      · have hXAₙ' : X.1 = Aₙ.1 := Set.mem_singleton_iff.mp hXAₙ
        exact hYX (show Y.1.assumptions ⊆ X.1.assumptions from hXAₙ' ▸ hMax Y)
    exact ⟨S₁, S₂, h₁, h₂, hne, by simp [S₁], by simp [S₁], by simp [S₂], by simp [S₂],
      restrict_triple_isTotallyOrdered hMin hMax h₁,
      restrict_triple_isTotallyOrdered hMin hMax h₂⟩

/-- **Theorem 2** (Section 3, lines 294–296): every nonempty category of mathematical models
contains at least one nonempty totally ordered category of mathematical models as a subcategory.
-/
theorem exists_nonempty_totallyOrdered_subcategory (C : ModelCategory α Mod) [Nonempty C.Obj] :
    ∃ (S : Set (AssumptionSet α)) (hS : S ⊆ C.objs),
      S.Nonempty ∧ (C.restrict S hS).IsTotallyOrdered := by
  obtain ⟨A⟩ := ‹Nonempty C.Obj›
  refine ⟨{A.1}, Set.singleton_subset_iff.mpr A.2, Set.singleton_nonempty A.1, fun U V ↦ ?_⟩
  left
  have hU : U.1 = A.1 := Set.mem_singleton_iff.mp U.2
  have hV : V.1 = A.1 := Set.mem_singleton_iff.mp V.2
  exact le_of_eq (Subtype.ext (hU.trans hV.symm))

/-- Stronger form of Theorem 2 via Zorn's lemma: every nonempty category of mathematical models
contains a *maximal* nonempty totally ordered subcategory (in particular, if any two distinct
objects are comparable, any maximal totally ordered subcategory containing them has cardinality at
least 2). -/
theorem exists_maximal_totallyOrdered_subcategory (C : ModelCategory α Mod) [Nonempty C.Obj] :
    ∃ (S : Set (AssumptionSet α)) (hS : S ⊆ C.objs),
      S.Nonempty ∧ (C.restrict S hS).IsTotallyOrdered ∧
      ∀ (T : Set (AssumptionSet α)) (hT : T ⊆ C.objs),
        S ⊆ T → (C.restrict T hT).IsTotallyOrdered → T = S := by
  obtain ⟨A⟩ := ‹Nonempty C.Obj›
  let P : Set (Set (AssumptionSet α)) :=
    { S | ∃ hS : S ⊆ C.objs, A.1 ∈ S ∧ (C.restrict S hS).IsTotallyOrdered }
  have hA_mem : {A.1} ∈ P :=
    ⟨Set.singleton_subset_iff.mpr A.2, Set.mem_singleton A.1, fun U V ↦ by
      left
      exact le_of_eq (Subtype.ext ((Set.mem_singleton_iff.mp U.2).trans
        (Set.mem_singleton_iff.mp V.2).symm))⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hch
    by_cases hce : c.Nonempty
    · refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · intro X hX
        obtain ⟨s, hsc, hXs⟩ := Set.mem_sUnion.mp hX
        exact (hcP hsc).1 hXs
      · obtain ⟨s, hsc⟩ := hce
        exact Set.mem_sUnion.mpr ⟨s, hsc, (hcP hsc).2.1⟩
      · intro U V
        obtain ⟨s, hsc, hUs⟩ := Set.mem_sUnion.mp U.2
        obtain ⟨t, htc, hVt⟩ := Set.mem_sUnion.mp V.2
        rcases hch.total hsc htc with hst | hts
        · exact (hcP htc).2.2 ⟨U.1, hst hUs⟩ ⟨V.1, hVt⟩
        · exact (hcP hsc).2.2 ⟨U.1, hUs⟩ ⟨V.1, hts hVt⟩
    · refine ⟨{A.1}, hA_mem, fun s hs ↦ (hce ⟨s, hs⟩).elim⟩
  obtain ⟨S, hSP, hmax⟩ := zorn_subset P hchain
  obtain ⟨hS, hAS, hTotS⟩ := hSP
  refine ⟨S, hS, ⟨A.1, hAS⟩, hTotS, fun T hT hST hTotT ↦ ?_⟩
  have hTP : T ∈ P := ⟨hT, hST hAS, hTotT⟩
  exact Set.Subset.antisymm (hmax hTP hST) hST

end ModelCategory

/-! ### 6. Mathematical Models as Triples (Section 6, Definition 5) -/

/-- A mathematical model viewed as a triple `⟨assumptions, instantiation, formalization⟩`
(Section 6, Definition 5), where `formalization` maps the set of physical assumptions
into its mathematical model instantiation. -/
@[ext]
structure MathModel (α : Type u) (Mod : Type v) : Type (max u v) where
  /-- The finite nonempty set of physical assumptions of the model. -/
  assumptions : AssumptionSet α
  /-- The mathematical instantiation (e.g. equations or system) of the model. -/
  instantiation : Mod
  /-- The formalization mapping taking assumption sets to model instantiations. -/
  formalization : AssumptionSet α → Mod
  /-- Consistency witness that `formalization` sends `assumptions` to `instantiation`. -/
  formalization_eq : formalization assumptions = instantiation

namespace MathModel

variable {α : Type u} {Mod : Type v}

/-- Complexity comparison between two mathematical model triples, inherited from their underlying
assumption sets (Section 6, line 627). -/
def MoreComplex (M₁ M₂ : MathModel α Mod) : Prop :=
  AssumptionSet.MoreComplex M₁.assumptions M₂.assumptions

/-- Definitional formula for `MathModel.MoreComplex`. -/
theorem moreComplex_def (M₁ M₂ : MathModel α Mod) :
    MoreComplex M₁ M₂ = AssumptionSet.MoreComplex M₁.assumptions M₂.assumptions := rfl

/-- Complexity comparison between model triples reduces to strict subset inclusion of assumption
sets. -/
@[simp, grind =]
theorem moreComplex_iff (M₁ M₂ : MathModel α Mod) :
    MoreComplex M₁ M₂ ↔ M₁.assumptions.assumptions ⊂ M₂.assumptions.assumptions := Iff.rfl

/-- Equal complexity between two mathematical model triples. -/
def EqualComplexity (M₁ M₂ : MathModel α Mod) : Prop :=
  AssumptionSet.EqualComplexity M₁.assumptions M₂.assumptions

/-- Definitional formula for `MathModel.EqualComplexity`. -/
theorem equalComplexity_def (M₁ M₂ : MathModel α Mod) :
    EqualComplexity M₁ M₂ = AssumptionSet.EqualComplexity M₁.assumptions M₂.assumptions := rfl

/-- Equal complexity of model triples reduces to equality of their assumption sets. -/
@[simp, grind =]
theorem equalComplexity_iff (M₁ M₂ : MathModel α Mod) :
    EqualComplexity M₁ M₂ ↔ M₁.assumptions = M₂.assumptions :=
  AssumptionSet.equalComplexity_iff_eq

end MathModel

/-- Extract a `MathModel` triple from an object `A` of a `ModelCategory C`. -/
noncomputable def ModelCategory.toMathModel {α : Type u} {Mod : Type v}
    (C : ModelCategory α Mod) (A : C.Obj) : MathModel α Mod := by
  classical
  exact
    { assumptions := A.1
      instantiation := C.formalization A
      formalization := fun S ↦ if h : S ∈ C.objs then C.formalization ⟨S, h⟩ else C.formalization A
      formalization_eq := by simp [A.2] }

/-- The underlying assumption set of `C.toMathModel A` is `A.1`. -/
@[simp, grind =]
theorem ModelCategory.toMathModel_assumptions {α : Type u} {Mod : Type v}
    (C : ModelCategory α Mod) (A : C.Obj) :
    (C.toMathModel A).assumptions = A.1 := rfl

/-- The instantiation of `C.toMathModel A` is `C.formalization A`. -/
@[simp, grind =]
theorem ModelCategory.toMathModel_instantiation {α : Type u} {Mod : Type v}
    (C : ModelCategory α Mod) (A : C.Obj) :
    (C.toMathModel A).instantiation = C.formalization A := rfl

end Papers.arxiv_2108_06288
