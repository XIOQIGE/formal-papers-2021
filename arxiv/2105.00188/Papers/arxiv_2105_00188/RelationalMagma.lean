module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Iso
public import Papers.arxiv_2105_00188.Defs

/-!
# Relational Magmas, Multioperations, and Categorical Isomorphisms

Correspondence between ternary relational magmas `(X, R)` and multimagmas `(X, ⊙)` via
`x ∈ y ⊙ z ↔ R^x_{yz}`, relational associativity, locality, weak functionality, functionality,
units, relational semigroups and monoids, standard and bounded morphisms, and the mutually inverse
functors `ℱ` and `ℛ` establishing category isomorphisms for standard and bounded morphisms.

## Main declarations

- `Papers.arxiv_2105_00188.RelMagma`, `RelDefined`, `IsRelAssoc`, `IsRelLocal`,
  `IsWeaklyFunctional`, `IsFunctional`, `IsRelLeftUnit`, `IsRelRightUnit`, `IsRelTwoSidedUnit`,
  `RelSemigroup`, `UnitalRelMagma`, `RelMonoid`.
- `Papers.arxiv_2105_00188.IsRelMagmaHom`, `IsBoundedRelMagmaHom`.
- `Papers.arxiv_2105_00188.RelMagma.toMultimagma`, `Multimagma.toRelMagma`,
  `relMagmaEquivMultimagma`, `relSemigroupEquivMultisemigroup`, `relMonoidEquivMultimonoid`,
  `isRelAssoc_iff_isAssoc`, `isRelLocal_iff_isLocalMultimagma`,
  `isWeaklyFunctional_iff_isPartialOp`, `isFunctional_iff_isTotalSingleOp`.
- `Papers.arxiv_2105_00188.RelMagmaCat`, `BoundedRelMagmaCat`, `MultimagmaCat`,
  `BoundedMultimagmaCat`, `relToMultiFunctor`, `multiToRelFunctor`, `boundedRelToMultiFunctor`,
  `boundedMultiToRelFunctor`, `relMagmaCatIsoMultimagmaCat`,
  `boundedRelMagmaCatIsoBoundedMultimagmaCat`, `relMagmaCatEquivalence`,
  `boundedRelMagmaCatEquivalence`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`): Appendix A.2
  (`\label{A:two}`, Lemma `\ref{P:rel-multi-magma}`, lines 3245–3338).

## Formalization Notes

- Line 3264: "for all `x, y`" in weak functionality and functionality (`|{x | R^x_{yz}}| ≤ 1`
  and `= 1`) quantifies over `y, z` since `x` is bound inside `{x | R^x_{yz}}`.
- Line 3276: "there are `x, y ∈ X` such that `R^x_{yz}`, `u = f(y)` and `v = f(z)`" in boundedness
  quantifies over `y, z ∈ X` (matching line 3312 in the proof).
- Line 3304: `x ∈ y ⊙_X y` in `\ref{P:rel-multi-magma}` is a typo for `x ∈ y ⊙_X z`.
-/

public section

namespace Papers.arxiv_2105_00188

open CategoryTheory
open Multimagma (mcomp)

universe u v w

/-! ### 1. Ternary Relational Magmas, Units, and Morphisms -/

/-- A relational magma `(X, R)` is a type `X` equipped with a ternary relation
`rel : X → X → X → Prop`, where `rel x y z` represents `R^x_{yz}` (corresponding to `x ∈ y ⊙ z`). -/
class RelMagma (X : Type u) where
  /-- Ternary composition relation `R^x_{yz}`. -/ rel : X → X → X → Prop

section RelMagmaPredicates
variable {X : Type u} [RelMagma X]

/-- Relational definedness `D_{yz}` holds whenever `R^x_{yz}` holds for some `x : X`. -/
def RelDefined (y z : X) : Prop := ∃ x : X, RelMagma.rel x y z
lemma relDefined_def (y z : X) : RelDefined y z = ∃ x : X, RelMagma.rel x y z := by rfl
@[simp] lemma relDefined_iff {y z : X} : RelDefined y z ↔ ∃ x : X, RelMagma.rel x y z := by rfl

/-- Relational left unit `e`: `R^x_{ex}` for some `x` and `R^x_{ey} → x = y` for all `x, y`. -/
def IsRelLeftUnit (e : X) : Prop :=
  (∃ x : X, RelMagma.rel x e x) ∧ ∀ ⦃x y : X⦄, RelMagma.rel x e y → x = y
lemma isRelLeftUnit_def (e : X) : IsRelLeftUnit e =
    ((∃ x : X, RelMagma.rel x e x) ∧ ∀ ⦃x y : X⦄, RelMagma.rel x e y → x = y) := by rfl
@[simp] lemma isRelLeftUnit_iff {e : X} : IsRelLeftUnit e ↔
    (∃ x : X, RelMagma.rel x e x) ∧ ∀ ⦃x y : X⦄, RelMagma.rel x e y → x = y := by rfl

/-- Relational right unit `e`: `R^x_{xe}` for some `x` and `R^x_{ye} → x = y` for all `x, y`. -/
def IsRelRightUnit (e : X) : Prop :=
  (∃ x : X, RelMagma.rel x x e) ∧ ∀ ⦃x y : X⦄, RelMagma.rel x y e → x = y
lemma isRelRightUnit_def (e : X) : IsRelRightUnit e =
    ((∃ x : X, RelMagma.rel x x e) ∧ ∀ ⦃x y : X⦄, RelMagma.rel x y e → x = y) := by rfl
@[simp] lemma isRelRightUnit_iff {e : X} : IsRelRightUnit e ↔
    (∃ x : X, RelMagma.rel x x e) ∧ ∀ ⦃x y : X⦄, RelMagma.rel x y e → x = y := by rfl

/-- Relational two-sided unit `e`: simultaneously a relational left unit and right unit. -/
def IsRelTwoSidedUnit (e : X) : Prop := IsRelLeftUnit e ∧ IsRelRightUnit e
lemma isRelTwoSidedUnit_def (e : X) : IsRelTwoSidedUnit e = (IsRelLeftUnit e ∧ IsRelRightUnit e) :=
  by rfl
@[simp] lemma isRelTwoSidedUnit_iff {e : X} :
    IsRelTwoSidedUnit e ↔ IsRelLeftUnit e ∧ IsRelRightUnit e := by rfl
end RelMagmaPredicates

/-- Relational associativity: `(∃ v, R^u_{xv} ∧ R^v_{yz}) ↔ (∃ v, R^v_{xy} ∧ R^u_{vz})`. -/
def IsRelAssoc (X : Type u) [RelMagma X] : Prop :=
  ∀ u x y z : X,
    (∃ v : X, RelMagma.rel u x v ∧ RelMagma.rel v y z) ↔
      ∃ v : X, RelMagma.rel v x y ∧ RelMagma.rel u v z
lemma isRelAssoc_def (X : Type u) [RelMagma X] : IsRelAssoc X = ∀ u x y z : X,
    (∃ v : X, RelMagma.rel u x v ∧ RelMagma.rel v y z) ↔
      ∃ v : X, RelMagma.rel v x y ∧ RelMagma.rel u v z := by rfl
@[simp] lemma isRelAssoc_iff {X : Type u} [RelMagma X] : IsRelAssoc X ↔ ∀ u x y z : X,
    (∃ v : X, RelMagma.rel u x v ∧ RelMagma.rel v y z) ↔
      ∃ v : X, RelMagma.rel v x y ∧ RelMagma.rel u v z := by rfl

/-- Relational locality: `R^u_{xy} ∧ D_{yz} → D_{uz}` for all `u, x, y, z : X`. -/
def IsRelLocal (X : Type u) [RelMagma X] : Prop :=
  ∀ ⦃u x y z : X⦄, RelMagma.rel u x y → RelDefined y z → RelDefined u z
lemma isRelLocal_def (X : Type u) [RelMagma X] :
    IsRelLocal X = ∀ ⦃u x y z : X⦄, RelMagma.rel u x y → RelDefined y z → RelDefined u z := by rfl
@[simp] lemma isRelLocal_iff {X : Type u} [RelMagma X] :
    IsRelLocal X ↔ ∀ ⦃u x y z : X⦄, RelMagma.rel u x y → RelDefined y z → RelDefined u z := by rfl

/-- Weak functionality: for all `y, z : X`, `{x | R^x_{yz}}` has at most one element. -/
def IsWeaklyFunctional (X : Type u) [RelMagma X] : Prop :=
  ∀ y z : X, {x : X | RelMagma.rel x y z}.Subsingleton
lemma isWeaklyFunctional_def (X : Type u) [RelMagma X] :
    IsWeaklyFunctional X = ∀ y z : X, {x : X | RelMagma.rel x y z}.Subsingleton := by rfl
@[simp] lemma isWeaklyFunctional_iff {X : Type u} [RelMagma X] :
    IsWeaklyFunctional X ↔ ∀ y z : X, {x : X | RelMagma.rel x y z}.Subsingleton := by rfl

/-- Functionality: for all `y, z : X`, `{x | R^x_{yz}}` has a unique element (`∃! x, R^x_{yz}`). -/
def IsFunctional (X : Type u) [RelMagma X] : Prop := ∀ y z : X, ∃! x : X, RelMagma.rel x y z
lemma isFunctional_def (X : Type u) [RelMagma X] :
    IsFunctional X = ∀ y z : X, ∃! x : X, RelMagma.rel x y z := by rfl
@[simp] lemma isFunctional_iff {X : Type u} [RelMagma X] :
    IsFunctional X ↔ ∀ y z : X, ∃! x : X, RelMagma.rel x y z := by rfl

/-- Singleton characterization of functionality: `{w | R^w_{yz}} = {x}` for some `x`. -/
theorem isFunctional_iff_singleton {X : Type u} [RelMagma X] :
    IsFunctional X ↔ ∀ y z : X, ∃ x : X, {w : X | RelMagma.rel w y z} = {x} := by
  rw [isFunctional_iff]; refine ⟨fun h y z ↦ ?_, fun h y z ↦ ?_⟩
  · rcases h y z with ⟨x, hx, huniq⟩
    exact ⟨x, Set.Subset.antisymm (fun w hw ↦ Set.mem_singleton_iff.mpr (huniq w hw))
      (Set.singleton_subset_iff.mpr hx)⟩
  · rcases h y z with ⟨x, hx⟩
    exact ⟨x, (Set.ext_iff.mp hx x).mpr (Set.mem_singleton x),
      fun w hw ↦ Set.mem_singleton_iff.mp ((Set.ext_iff.mp hx w).mp hw)⟩

/-- Every functional relational magma is weakly functional. -/
theorem IsFunctional.isWeaklyFunctional {X : Type u} [RelMagma X] (h : IsFunctional X) :
    IsWeaklyFunctional X := by
  rw [isWeaklyFunctional_iff]; intro y z
  rcases (isFunctional_iff_singleton.mp h) y z with ⟨x, hx⟩
  rw [hx]; exact Set.subsingleton_singleton

/-- A relational semigroup is a relational magma whose ternary relation is associative. -/
class RelSemigroup (X : Type u) extends RelMagma X where
  /-- Associativity of the ternary relation. -/ rel_assoc : IsRelAssoc X
/-- A unital relational magma `(X, R, E)` equips a relational magma with a unit set `E` acting
as left and right units on every element. -/
class UnitalRelMagma (X : Type u) extends RelMagma X where
  /-- Distinguished set `E` of relational units. -/ units : Set X
  /-- Left unit action `{y | ∃ e ∈ E, R^y_{ex}} = {x}`. -/
  units_relLeft : ∀ x : X, {y : X | ∃ e ∈ units, rel y e x} = {x}
  /-- Right unit action `{y | ∃ e ∈ E, R^y_{xe}} = {x}`. -/
  relRight_units : ∀ x : X, {y : X | ∃ e ∈ units, rel y x e} = {x}
/-- A relational monoid `(X, R, E)` is an associative unital relational magma. -/
class RelMonoid (X : Type u) extends RelSemigroup X, UnitalRelMagma X

/-- Relational magma morphism `f : X → Y` satisfying `R^x_{yz} → S^{f(x)}_{f(y)f(z)}`. -/
def IsRelMagmaHom {X : Type u} {Y : Type v} [RelMagma X] [RelMagma Y] (f : X → Y) : Prop :=
  ∀ ⦃x y z : X⦄, RelMagma.rel x y z → RelMagma.rel (f x) (f y) (f z)
lemma isRelMagmaHom_def {X : Type u} {Y : Type v} [RelMagma X] [RelMagma Y] (f : X → Y) :
    IsRelMagmaHom f = ∀ ⦃x y z : X⦄, RelMagma.rel x y z → RelMagma.rel (f x) (f y) (f z) := by rfl
@[simp] lemma isRelMagmaHom_iff {X : Type u} {Y : Type v} [RelMagma X] [RelMagma Y] {f : X → Y} :
    IsRelMagmaHom f ↔ ∀ ⦃x y z : X⦄, RelMagma.rel x y z → RelMagma.rel (f x) (f y) (f z) := by rfl
/-- Bounded relational magma morphism: a relational magma morphism additionally satisfying
`S^{f(x)}_{uv} → ∃ y z : X, R^x_{yz} ∧ u = f(y) ∧ v = f(z)`. -/
def IsBoundedRelMagmaHom {X : Type u} {Y : Type v} [RelMagma X] [RelMagma Y] (f : X → Y) : Prop :=
  IsRelMagmaHom f ∧ ∀ ⦃x : X⦄ ⦃u v : Y⦄,
    RelMagma.rel (f x) u v → ∃ y z : X, RelMagma.rel x y z ∧ u = f y ∧ v = f z
lemma isBoundedRelMagmaHom_def {X : Type u} {Y : Type v} [RelMagma X] [RelMagma Y] (f : X → Y) :
    IsBoundedRelMagmaHom f = (IsRelMagmaHom f ∧ ∀ ⦃x : X⦄ ⦃u v : Y⦄,
      RelMagma.rel (f x) u v → ∃ y z : X, RelMagma.rel x y z ∧ u = f y ∧ v = f z) := by rfl
@[simp] lemma isBoundedRelMagmaHom_iff {X : Type u} {Y : Type v} [RelMagma X] [RelMagma Y]
    {f : X → Y} : IsBoundedRelMagmaHom f ↔ IsRelMagmaHom f ∧ ∀ ⦃x : X⦄ ⦃u v : Y⦄,
      RelMagma.rel (f x) u v → ∃ y z : X, RelMagma.rel x y z ∧ u = f y ∧ v = f z := by rfl

/-- Identity map is a relational magma morphism. -/
theorem IsRelMagmaHom.id (X : Type u) [RelMagma X] : IsRelMagmaHom (id : X → X) := by
  exact isRelMagmaHom_iff.mpr fun _ _ _ h ↦ h
/-- Composition of relational magma morphisms is a relational magma morphism. -/
theorem IsRelMagmaHom.comp {X : Type u} {Y : Type v} {Z : Type w} [RelMagma X] [RelMagma Y]
    [RelMagma Z] {g : Y → Z} {f : X → Y} (hg : IsRelMagmaHom g) (hf : IsRelMagmaHom f) :
    IsRelMagmaHom (g ∘ f) := by
  exact isRelMagmaHom_iff.mpr fun _ _ _ h ↦ isRelMagmaHom_iff.mp hg (isRelMagmaHom_iff.mp hf h)
/-- Identity map is a bounded relational magma morphism. -/
theorem IsBoundedRelMagmaHom.id (X : Type u) [RelMagma X] : IsBoundedRelMagmaHom (id : X → X) := by
  exact isBoundedRelMagmaHom_iff.mpr ⟨IsRelMagmaHom.id X, fun _ u v h ↦ ⟨u, v, h, rfl, rfl⟩⟩
/-- Composition of bounded relational magma morphisms is a bounded relational magma morphism. -/
theorem IsBoundedRelMagmaHom.comp {X : Type u} {Y : Type v} {Z : Type w} [RelMagma X] [RelMagma Y]
    [RelMagma Z] {g : Y → Z} {f : X → Y} (hg : IsBoundedRelMagmaHom g)
    (hf : IsBoundedRelMagmaHom f) : IsBoundedRelMagmaHom (g ∘ f) := by
  rcases isBoundedRelMagmaHom_iff.mp hg with ⟨hgm, hgb⟩
  rcases isBoundedRelMagmaHom_iff.mp hf with ⟨hfm, hfb⟩
  refine isBoundedRelMagmaHom_iff.mpr ⟨hgm.comp hfm, fun _ _ _ h ↦ ?_⟩
  rcases hgb h with ⟨_, _, hyz', rfl, rfl⟩; rcases hfb hyz' with ⟨y, z, hyz, rfl, rfl⟩
  exact ⟨y, z, hyz, rfl, rfl⟩
/-- Identity map is a multimagma morphism. -/
theorem IsMultimagmaHom.id (X : Type u) [Multimagma X] : IsMultimagmaHom (id : X → X) := by
  rw [isMultimagmaHom_iff]; intro x y; simp
/-- Composition of multimagma morphisms is a multimagma morphism. -/
theorem IsMultimagmaHom.comp {X : Type u} {Y : Type v} {Z : Type w} [Multimagma X] [Multimagma Y]
    [Multimagma Z] {g : Y → Z} {f : X → Y} (hg : IsMultimagmaHom g) (hf : IsMultimagmaHom f) :
    IsMultimagmaHom (g ∘ f) := by
  rw [isMultimagmaHom_iff] at hg hf ⊢
  intro x y; rw [Set.image_comp]; exact (Set.image_mono (hf x y)).trans (hg (f x) (f y))
/-- Identity map is a bounded multimagma morphism. -/
theorem IsBoundedMultimagmaHom.id (X : Type u) [Multimagma X] :
    IsBoundedMultimagmaHom (id : X → X) := by
  exact isBoundedMultimagmaHom_iff.mpr ⟨IsMultimagmaHom.id X, fun _ u v h ↦ ⟨u, v, h, rfl, rfl⟩⟩
/-- Composition of bounded multimagma morphisms is a bounded multimagma morphism. -/
theorem IsBoundedMultimagmaHom.comp {X : Type u} {Y : Type v} {Z : Type w} [Multimagma X]
    [Multimagma Y] [Multimagma Z] {g : Y → Z} {f : X → Y} (hg : IsBoundedMultimagmaHom g)
    (hf : IsBoundedMultimagmaHom f) : IsBoundedMultimagmaHom (g ∘ f) := by
  rcases isBoundedMultimagmaHom_iff.mp hg with ⟨hgm, hgb⟩
  rcases isBoundedMultimagmaHom_iff.mp hf with ⟨hfm, hfb⟩
  refine isBoundedMultimagmaHom_iff.mpr ⟨hgm.comp hfm, fun _ _ _ h ↦ ?_⟩
  rcases hgb h with ⟨_, _, hyz', rfl, rfl⟩; rcases hfb hyz' with ⟨y, z, hyz, rfl, rfl⟩
  exact ⟨y, z, hyz, rfl, rfl⟩

/-! ### 2. Bijective Correspondence Between Ternary Relations and Multioperations -/

/-- Translation `ℱ(R)` mapping `(X, R)` to the multimagma `y ⊙ z = {x | R^x_{yz}}`. -/
@[instance_reducible]
def RelMagma.toMultimagma (X : Type u) [RelMagma X] : Multimagma X where
  mcomp y z := {x : X | RelMagma.rel x y z}
/-- Translation `ℛ(⊙)` mapping `(X, ⊙)` to the relational magma `R^x_{yz} ↔ x ∈ y ⊙ z`. -/
@[instance_reducible]
def Multimagma.toRelMagma (X : Type u) [Multimagma X] : RelMagma X where
  rel x y z := x ∈ mcomp y z
/-- Membership in `RelMagma.toMultimagma` is equivalent to `RelMagma.rel`. -/
theorem RelMagma.mem_toMultimagma_iff {X : Type u} [RelMagma X] {x y z : X} :
    x ∈ @mcomp X (RelMagma.toMultimagma X) y z ↔ RelMagma.rel x y z := by rfl
/-- Relation in `Multimagma.toRelMagma` is equivalent to membership in `mcomp`. -/
theorem Multimagma.toRelMagma_rel_iff {X : Type u} [Multimagma X] {x y z : X} :
    @RelMagma.rel X (Multimagma.toRelMagma X) x y z ↔ x ∈ mcomp y z := by rfl
/-- Round-trip identity `ℛ(ℱ(R)) = R` on relational magma structures. -/
@[simp] theorem RelMagma.toMultimagma_toRelMagma {X : Type u} (R : RelMagma X) :
    @Multimagma.toRelMagma X (@RelMagma.toMultimagma X R) = R := by rfl
/-- Round-trip identity `ℱ(ℛ(M)) = M` on multimagma structures. -/
@[simp] theorem Multimagma.toRelMagma_toMultimagma {X : Type u} (M : Multimagma X) :
    @RelMagma.toMultimagma X (@Multimagma.toRelMagma X M) = M := by rfl
/-- Bijective equivalence between `RelMagma X` and `Multimagma X` on any carrier `X`. -/
def relMagmaEquivMultimagma (X : Type u) : RelMagma X ≃ Multimagma X :=
  ⟨fun R ↦ @RelMagma.toMultimagma X R, fun M ↦ @Multimagma.toRelMagma X M,
    RelMagma.toMultimagma_toRelMagma, Multimagma.toRelMagma_toMultimagma⟩

section PropertyTransfers
/-- Relational definedness `RelDefined y z` transfers to multimagma `Defined y z`. -/
theorem relDefined_iff_defined {X : Type u} [RelMagma X] {y z : X} :
    RelDefined y z ↔ @Defined X (RelMagma.toMultimagma X) y z := by
  rw [relDefined_iff, @defined_iff X (RelMagma.toMultimagma X)]; rfl
/-- Multimagma `Defined y z` transfers to relational definedness `RelDefined y z`. -/
theorem defined_iff_relDefined {X : Type u} [Multimagma X] {y z : X} :
    Defined y z ↔ @RelDefined X (Multimagma.toRelMagma X) y z := by
  rw [defined_iff, @relDefined_iff X (Multimagma.toRelMagma X)]; rfl
/-- Relational associativity `IsRelAssoc` transfers to `Hyperop.IsAssoc`. -/
theorem isRelAssoc_iff_isAssoc {X : Type u} [RelMagma X] :
    IsRelAssoc X ↔ Hyperop.IsAssoc (@mcomp X (RelMagma.toMultimagma X)) := by
  rw [isRelAssoc_iff, Hyperop.isAssoc_iff]
  refine ⟨fun h x y z ↦ Set.ext fun u ↦ ?_, fun h u x y z ↦ ?_⟩
  · simpa only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, RelMagma.mem_toMultimagma_iff,
      and_comm] using (h u x y z).symm
  · simpa only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, RelMagma.mem_toMultimagma_iff,
      and_comm] using (Set.ext_iff.mp (h x y z) u).symm
/-- `Hyperop.IsAssoc` transfers to relational associativity `IsRelAssoc`. -/
theorem isAssoc_iff_isRelAssoc {X : Type u} [Multimagma X] :
    Hyperop.IsAssoc (mcomp (X := X)) ↔ @IsRelAssoc X (Multimagma.toRelMagma X) := by
  exact (@isRelAssoc_iff_isAssoc X (Multimagma.toRelMagma X)).symm
/-- Relational locality `IsRelLocal` transfers to `IsLocalMultimagma`. -/
theorem isRelLocal_iff_isLocalMultimagma {X : Type u} [RelMagma X] :
    IsRelLocal X ↔ @IsLocalMultimagma X (RelMagma.toMultimagma X) := by
  rw [isRelLocal_iff, @isLocalMultimagma_iff X (RelMagma.toMultimagma X)]
  simp only [relDefined_iff_defined, RelMagma.mem_toMultimagma_iff]
/-- `IsLocalMultimagma` transfers to relational locality `IsRelLocal`. -/
theorem isLocalMultimagma_iff_isRelLocal {X : Type u} [Multimagma X] :
    IsLocalMultimagma X ↔ @IsRelLocal X (Multimagma.toRelMagma X) := by
  exact (@isRelLocal_iff_isLocalMultimagma X (Multimagma.toRelMagma X)).symm
/-- Weak functionality `IsWeaklyFunctional` transfers to partiality `IsPartialOp`. -/
theorem isWeaklyFunctional_iff_isPartialOp {X : Type u} [RelMagma X] :
    IsWeaklyFunctional X ↔ @IsPartialOp X (RelMagma.toMultimagma X) := by
  rw [isWeaklyFunctional_iff, @isPartialOp_iff X (RelMagma.toMultimagma X)]; rfl
/-- Partiality `IsPartialOp` transfers to weak functionality `IsWeaklyFunctional`. -/
theorem isPartialOp_iff_isWeaklyFunctional {X : Type u} [Multimagma X] :
    IsPartialOp X ↔ @IsWeaklyFunctional X (Multimagma.toRelMagma X) := by
  exact (@isWeaklyFunctional_iff_isPartialOp X (Multimagma.toRelMagma X)).symm
/-- Functionality `IsFunctional` transfers to totality `IsTotalSingleOp`. -/
theorem isFunctional_iff_isTotalSingleOp {X : Type u} [RelMagma X] :
    IsFunctional X ↔ @IsTotalSingleOp X (RelMagma.toMultimagma X) := by
  rw [isFunctional_iff_singleton, @isTotalSingleOp_iff X (RelMagma.toMultimagma X)]; rfl
/-- Totality `IsTotalSingleOp` transfers to functionality `IsFunctional`. -/
theorem isTotalSingleOp_iff_isFunctional {X : Type u} [Multimagma X] :
    IsTotalSingleOp X ↔ @IsFunctional X (Multimagma.toRelMagma X) := by
  exact (@isFunctional_iff_isTotalSingleOp X (Multimagma.toRelMagma X)).symm
/-- Relational left units transfer to multimagma left units. -/
theorem isRelLeftUnit_iff_isLeftUnit {X : Type u} [RelMagma X] {e : X} :
    IsRelLeftUnit e ↔ @IsLeftUnit X (RelMagma.toMultimagma X) e := by
  rw [isRelLeftUnit_iff, @isLeftUnit_iff X (RelMagma.toMultimagma X)]; rfl
/-- Multimagma left units transfer to relational left units. -/
theorem isLeftUnit_iff_isRelLeftUnit {X : Type u} [Multimagma X] {e : X} :
    IsLeftUnit e ↔ @IsRelLeftUnit X (Multimagma.toRelMagma X) e := by
  exact (@isRelLeftUnit_iff_isLeftUnit X (Multimagma.toRelMagma X) e).symm
/-- Relational right units transfer to multimagma right units. -/
theorem isRelRightUnit_iff_isRightUnit {X : Type u} [RelMagma X] {e : X} :
    IsRelRightUnit e ↔ @IsRightUnit X (RelMagma.toMultimagma X) e := by
  rw [isRelRightUnit_iff, @isRightUnit_iff X (RelMagma.toMultimagma X)]; rfl
/-- Multimagma right units transfer to relational right units. -/
theorem isRightUnit_iff_isRelRightUnit {X : Type u} [Multimagma X] {e : X} :
    IsRightUnit e ↔ @IsRelRightUnit X (Multimagma.toRelMagma X) e := by
  exact (@isRelRightUnit_iff_isRightUnit X (Multimagma.toRelMagma X) e).symm
/-- Relational two-sided units transfer to multimagma two-sided units. -/
theorem isRelTwoSidedUnit_iff_isTwoSidedUnit {X : Type u} [RelMagma X] {e : X} :
    IsRelTwoSidedUnit e ↔ @IsTwoSidedUnit X (RelMagma.toMultimagma X) e := by
  rw [isRelTwoSidedUnit_iff, @isTwoSidedUnit_iff X (RelMagma.toMultimagma X),
    isRelLeftUnit_iff_isLeftUnit, isRelRightUnit_iff_isRightUnit]
/-- Relational magma morphisms coincide with multimagma morphisms under `ℱ`. -/
theorem isRelMagmaHom_iff_isMultimagmaHom {X : Type u} {Y : Type v} [RelMagma X] [RelMagma Y]
    {f : X → Y} :
    IsRelMagmaHom f ↔ @IsMultimagmaHom X Y (RelMagma.toMultimagma X) (RelMagma.toMultimagma Y) f :=
  by
  rw [isRelMagmaHom_iff, @isMultimagmaHom_iff X Y (RelMagma.toMultimagma X)
    (RelMagma.toMultimagma Y)]
  exact ⟨fun hf _ _ _ ⟨_, hx, hfx⟩ ↦ hfx ▸ hf hx, fun hf x y z hx ↦ hf y z ⟨x, hx, rfl⟩⟩
/-- Multimagma morphisms coincide with relational magma morphisms under `ℛ`. -/
theorem isMultimagmaHom_iff_isRelMagmaHom {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y]
    {f : X → Y} :
    IsMultimagmaHom f ↔ @IsRelMagmaHom X Y (Multimagma.toRelMagma X) (Multimagma.toRelMagma Y) f :=
  by exact (@isRelMagmaHom_iff_isMultimagmaHom X Y (Multimagma.toRelMagma X)
    (Multimagma.toRelMagma Y) f).symm
/-- Bounded relational magma morphisms coincide with bounded multimagma morphisms under `ℱ`. -/
theorem isBoundedRelMagmaHom_iff_isBoundedMultimagmaHom {X : Type u} {Y : Type v} [RelMagma X]
    [RelMagma Y] {f : X → Y} : IsBoundedRelMagmaHom f ↔
      @IsBoundedMultimagmaHom X Y (RelMagma.toMultimagma X) (RelMagma.toMultimagma Y) f := by
  rw [isBoundedRelMagmaHom_iff, @isBoundedMultimagmaHom_iff X Y (RelMagma.toMultimagma X)
    (RelMagma.toMultimagma Y), isRelMagmaHom_iff_isMultimagmaHom]; rfl
/-- Bounded multimagma morphisms coincide with bounded relational magma morphisms under `ℛ`. -/
theorem isBoundedMultimagmaHom_iff_isBoundedRelMagmaHom {X : Type u} {Y : Type v} [Multimagma X]
    [Multimagma Y] {f : X → Y} : IsBoundedMultimagmaHom f ↔
      @IsBoundedRelMagmaHom X Y (Multimagma.toRelMagma X) (Multimagma.toRelMagma Y) f := by
  exact (@isBoundedRelMagmaHom_iff_isBoundedMultimagmaHom X Y (Multimagma.toRelMagma X)
    (Multimagma.toRelMagma Y) f).symm
end PropertyTransfers

/-- Equivalence between `RelSemigroup X` and `Multisemigroup X` structures on `X`. -/
def relSemigroupEquivMultisemigroup (X : Type u) : RelSemigroup X ≃ Multisemigroup X where
  toFun S := { toMultimagma := @RelMagma.toMultimagma X S.toRelMagma
               mcomp_assoc := (@isRelAssoc_iff_isAssoc X S.toRelMagma).mp S.rel_assoc }
  invFun M := { toRelMagma := @Multimagma.toRelMagma X M.toMultimagma
                rel_assoc := (@isAssoc_iff_isRelAssoc X M.toMultimagma).mp M.mcomp_assoc }
  left_inv S := by cases S; rfl
  right_inv M := by cases M; rfl

/-- Equivalence between `UnitalRelMagma X` and `UnitalMultimagma X` structures on `X`. -/
def unitalRelMagmaEquivUnitalMultimagma (X : Type u) :
    UnitalRelMagma X ≃ UnitalMultimagma X where
  toFun U := { toMultimagma := @RelMagma.toMultimagma X U.toRelMagma, units := U.units
               units_mcompLeft := fun x ↦ Set.ext fun y ↦ by
                 rw [@mem_mcompRight_iff X (@RelMagma.toMultimagma X U.toRelMagma)]
                 exact Set.ext_iff.mp (U.units_relLeft x) y
               mcompLeft_units := fun x ↦ Set.ext fun y ↦ by
                 rw [@mem_mcompLeft_iff X (@RelMagma.toMultimagma X U.toRelMagma)]
                 exact Set.ext_iff.mp (U.relRight_units x) y }
  invFun U := { toRelMagma := @Multimagma.toRelMagma X U.toMultimagma, units := U.units
                units_relLeft := fun x ↦ Set.ext fun y ↦ by
                  simpa [Multimagma.toRelMagma_rel_iff, ← mem_mcompRight_iff] using
                    Set.ext_iff.mp (U.units_mcompLeft x) y
                relRight_units := fun x ↦ Set.ext fun y ↦ by
                  simpa [Multimagma.toRelMagma_rel_iff, ← mem_mcompLeft_iff] using
                    Set.ext_iff.mp (U.mcompLeft_units x) y }
  left_inv U := by cases U; rfl
  right_inv U := by cases U; rfl

/-- Equivalence between `RelMonoid X` and `Multimonoid X` structures on `X`. -/
def relMonoidEquivMultimonoid (X : Type u) : RelMonoid X ≃ Multimonoid X where
  toFun M := { toMultisemigroup := relSemigroupEquivMultisemigroup X M.toRelSemigroup
               __ := unitalRelMagmaEquivUnitalMultimagma X M.toUnitalRelMagma }
  invFun M := { toRelSemigroup := (relSemigroupEquivMultisemigroup X).symm M.toMultisemigroup
                __ := (unitalRelMagmaEquivUnitalMultimagma X).symm M.toUnitalMultimagma }
  left_inv M := by cases M; cases ‹RelSemigroup X›; rfl
  right_inv M := by cases M; cases ‹Multisemigroup X›; rfl

/-! ### 3. Bundled Categories and Mutually Inverse Functors `ℱ` and `ℛ` -/

/-- Bundled category object of ternary relational magmas with standard relational morphisms. -/
structure RelMagmaCat : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Ternary relational magma structure on `carrier`. -/ str : RelMagma carrier
/-- Canonical `RelMagma` instance on `X.carrier` for `X : RelMagmaCat`. -/
instance RelMagmaCat.instRelMagma (X : RelMagmaCat.{u}) : RelMagma X.carrier := X.str
/-- Morphism of bundled relational magmas. -/
structure RelMagmaCat.Hom (X Y : RelMagmaCat.{u}) : Type u where
  /-- Underlying function on carriers. -/ hom : X.carrier → Y.carrier
  /-- Proof that `hom` preserves the ternary relation. -/ is_hom : IsRelMagmaHom hom
/-- Category instance on `RelMagmaCat.{u}`. -/
instance RelMagmaCat.instCategory : Category.{u} RelMagmaCat.{u} where
  Hom := RelMagmaCat.Hom
  id X := ⟨id, IsRelMagmaHom.id X.carrier⟩
  comp f g := ⟨g.hom ∘ f.hom, g.is_hom.comp f.is_hom⟩
@[ext] lemma RelMagmaCat.hom_ext {X Y : RelMagmaCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) :
    f = g := by cases f; cases g; cases h; rfl

/-- Bundled category object of ternary relational magmas with bounded relational morphisms. -/
structure BoundedRelMagmaCat : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Ternary relational magma structure on `carrier`. -/ str : RelMagma carrier
/-- Canonical `RelMagma` instance on `X.carrier` for `X : BoundedRelMagmaCat`. -/
instance BoundedRelMagmaCat.instRelMagma (X : BoundedRelMagmaCat.{u}) : RelMagma X.carrier := X.str
/-- Bounded morphism of bundled relational magmas. -/
structure BoundedRelMagmaCat.Hom (X Y : BoundedRelMagmaCat.{u}) : Type u where
  /-- Underlying function on carriers. -/ hom : X.carrier → Y.carrier
  /-- Proof that `hom` is a bounded relational magma morphism. -/
  is_bounded : IsBoundedRelMagmaHom hom
/-- Category instance on `BoundedRelMagmaCat.{u}`. -/
instance BoundedRelMagmaCat.instCategory : Category.{u} BoundedRelMagmaCat.{u} where
  Hom := BoundedRelMagmaCat.Hom
  id X := ⟨id, IsBoundedRelMagmaHom.id X.carrier⟩
  comp f g := ⟨g.hom ∘ f.hom, g.is_bounded.comp f.is_bounded⟩
@[ext] lemma BoundedRelMagmaCat.hom_ext {X Y : BoundedRelMagmaCat.{u}} {f g : X ⟶ Y}
    (h : f.hom = g.hom) : f = g := by cases f; cases g; cases h; rfl

/-- Bundled category object of multimagmas with standard multimagma morphisms. -/
structure MultimagmaCat : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Multimagma structure on `carrier`. -/ str : Multimagma carrier
/-- Canonical `Multimagma` instance on `X.carrier` for `X : MultimagmaCat`. -/
instance MultimagmaCat.instMultimagma (X : MultimagmaCat.{u}) : Multimagma X.carrier := X.str
/-- Morphism of bundled multimagmas. -/
structure MultimagmaCat.Hom (X Y : MultimagmaCat.{u}) : Type u where
  /-- Underlying function on carriers. -/ hom : X.carrier → Y.carrier
  /-- Proof that `hom` is a multimagma morphism. -/ is_hom : IsMultimagmaHom hom
/-- Category instance on `MultimagmaCat.{u}`. -/
instance MultimagmaCat.instCategory : Category.{u} MultimagmaCat.{u} where
  Hom := MultimagmaCat.Hom
  id X := ⟨id, IsMultimagmaHom.id X.carrier⟩
  comp f g := ⟨g.hom ∘ f.hom, g.is_hom.comp f.is_hom⟩
@[ext] lemma MultimagmaCat.hom_ext {X Y : MultimagmaCat.{u}} {f g : X ⟶ Y}
    (h : f.hom = g.hom) : f = g := by cases f; cases g; cases h; rfl

/-- Bundled category object of multimagmas with bounded multimagma morphisms. -/
structure BoundedMultimagmaCat : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Multimagma structure on `carrier`. -/ str : Multimagma carrier
/-- Canonical `Multimagma` instance on `X.carrier` for `X : BoundedMultimagmaCat`. -/
instance BoundedMultimagmaCat.instMultimagma (X : BoundedMultimagmaCat.{u}) :
    Multimagma X.carrier := X.str
/-- Bounded morphism of bundled multimagmas. -/
structure BoundedMultimagmaCat.Hom (X Y : BoundedMultimagmaCat.{u}) : Type u where
  /-- Underlying function on carriers. -/ hom : X.carrier → Y.carrier
  /-- Proof that `hom` is a bounded multimagma morphism. -/
  is_bounded : IsBoundedMultimagmaHom hom
/-- Category instance on `BoundedMultimagmaCat.{u}`. -/
instance BoundedMultimagmaCat.instCategory : Category.{u} BoundedMultimagmaCat.{u} where
  Hom := BoundedMultimagmaCat.Hom
  id X := ⟨id, IsBoundedMultimagmaHom.id X.carrier⟩
  comp f g := ⟨g.hom ∘ f.hom, g.is_bounded.comp f.is_bounded⟩
@[ext] lemma BoundedMultimagmaCat.hom_ext {X Y : BoundedMultimagmaCat.{u}} {f g : X ⟶ Y}
    (h : f.hom = g.hom) : f = g := by cases f; cases g; cases h; rfl

/-- Functor `ℱ : RelMagmaCat ⥤ MultimagmaCat` sending `(X, R)` to `(X, ℱ(R))` and `f` to `f`. -/
def relToMultiFunctor : RelMagmaCat.{u} ⥤ MultimagmaCat.{u} where
  obj X := { carrier := X.carrier, str := RelMagma.toMultimagma X.carrier }
  map f := ⟨f.hom, isRelMagmaHom_iff_isMultimagmaHom.mp f.is_hom⟩
/-- Functor `ℛ : MultimagmaCat ⥤ RelMagmaCat` sending `(X, ⊙)` to `(X, ℛ(⊙))` and `f` to `f`. -/
def multiToRelFunctor : MultimagmaCat.{u} ⥤ RelMagmaCat.{u} where
  obj X := { carrier := X.carrier, str := Multimagma.toRelMagma X.carrier }
  map f := ⟨f.hom, isMultimagmaHom_iff_isRelMagmaHom.mp f.is_hom⟩
/-- Functor `ℱ : BoundedRelMagmaCat ⥤ BoundedMultimagmaCat` on bounded morphisms. -/
def boundedRelToMultiFunctor : BoundedRelMagmaCat.{u} ⥤ BoundedMultimagmaCat.{u} where
  obj X := { carrier := X.carrier, str := RelMagma.toMultimagma X.carrier }
  map f := ⟨f.hom, isBoundedRelMagmaHom_iff_isBoundedMultimagmaHom.mp f.is_bounded⟩
/-- Functor `ℛ : BoundedMultimagmaCat ⥤ BoundedRelMagmaCat` on bounded morphisms. -/
def boundedMultiToRelFunctor : BoundedMultimagmaCat.{u} ⥤ BoundedRelMagmaCat.{u} where
  obj X := { carrier := X.carrier, str := Multimagma.toRelMagma X.carrier }
  map f := ⟨f.hom, isBoundedMultimagmaHom_iff_isBoundedRelMagmaHom.mp f.is_bounded⟩

/-- Strict functor identity `ℱ ⋙ ℛ = 𝟭 RelMagmaCat`. -/
@[simp] theorem relToMulti_comp_multiToRel :
    relToMultiFunctor.{u} ⋙ multiToRelFunctor.{u} = 𝟭 RelMagmaCat.{u} := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by ext; rfl)
/-- Strict functor identity `ℛ ⋙ ℱ = 𝟭 MultimagmaCat`. -/
@[simp] theorem multiToRel_comp_relToMulti :
    multiToRelFunctor.{u} ⋙ relToMultiFunctor.{u} = 𝟭 MultimagmaCat.{u} := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by ext; rfl)
/-- Strict functor identity `ℱ ⋙ ℛ = 𝟭 BoundedRelMagmaCat` for bounded morphisms. -/
@[simp] theorem boundedRelToMulti_comp_boundedMultiToRel :
    boundedRelToMultiFunctor.{u} ⋙ boundedMultiToRelFunctor.{u} = 𝟭 BoundedRelMagmaCat.{u} := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by ext; rfl)
/-- Strict functor identity `ℛ ⋙ ℱ = 𝟭 BoundedMultimagmaCat` for bounded morphisms. -/
@[simp] theorem boundedMultiToRel_comp_boundedRelToMulti :
    boundedMultiToRelFunctor.{u} ⋙ boundedRelToMultiFunctor.{u} =
      𝟭 BoundedMultimagmaCat.{u} := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by ext; rfl)

/-- Natural isomorphism `ℱ ⋙ ℛ ≅ 𝟭 RelMagmaCat`. -/
def relToMultiCompMultiToRelIso :
    relToMultiFunctor.{u} ⋙ multiToRelFunctor.{u} ≅ 𝟭 RelMagmaCat.{u} :=
  eqToIso relToMulti_comp_multiToRel
/-- Natural isomorphism `ℛ ⋙ ℱ ≅ 𝟭 MultimagmaCat`. -/
def multiToRelCompRelToMultiIso :
    multiToRelFunctor.{u} ⋙ relToMultiFunctor.{u} ≅ 𝟭 MultimagmaCat.{u} :=
  eqToIso multiToRel_comp_relToMulti
/-- Natural isomorphism `ℱ ⋙ ℛ ≅ 𝟭 BoundedRelMagmaCat` for bounded morphisms. -/
def boundedRelToMultiCompBoundedMultiToRelIso :
    boundedRelToMultiFunctor.{u} ⋙ boundedMultiToRelFunctor.{u} ≅ 𝟭 BoundedRelMagmaCat.{u} :=
  eqToIso boundedRelToMulti_comp_boundedMultiToRel
/-- Natural isomorphism `ℛ ⋙ ℱ ≅ 𝟭 BoundedMultimagmaCat` for bounded morphisms. -/
def boundedMultiToRelCompBoundedRelToMultiIso :
    boundedMultiToRelFunctor.{u} ⋙ boundedRelToMultiFunctor.{u} ≅ 𝟭 BoundedMultimagmaCat.{u} :=
  eqToIso boundedMultiToRel_comp_boundedRelToMulti

/-- Isomorphism of categories `RelMagmaCat ≅ MultimagmaCat` in `Cat`. -/
def relMagmaCatIsoMultimagmaCat : Cat.of RelMagmaCat.{u} ≅ Cat.of MultimagmaCat.{u} where
  hom := relToMultiFunctor.{u}.toCatHom; inv := multiToRelFunctor.{u}.toCatHom
  hom_inv_id := Cat.Hom.ext relToMulti_comp_multiToRel
  inv_hom_id := Cat.Hom.ext multiToRel_comp_relToMulti
/-- Isomorphism of categories `BoundedRelMagmaCat ≅ BoundedMultimagmaCat` in `Cat`. -/
def boundedRelMagmaCatIsoBoundedMultimagmaCat :
    Cat.of BoundedRelMagmaCat.{u} ≅ Cat.of BoundedMultimagmaCat.{u} where
  hom := boundedRelToMultiFunctor.{u}.toCatHom; inv := boundedMultiToRelFunctor.{u}.toCatHom
  hom_inv_id := Cat.Hom.ext boundedRelToMulti_comp_boundedMultiToRel
  inv_hom_id := Cat.Hom.ext boundedMultiToRel_comp_boundedRelToMulti
/-- Categorical equivalence `RelMagmaCat ≌ MultimagmaCat` induced by `ℱ` and `ℛ`. -/
def relMagmaCatEquivalence : RelMagmaCat.{u} ≌ MultimagmaCat.{u} :=
  Cat.equivOfIso relMagmaCatIsoMultimagmaCat
/-- Categorical equivalence `BoundedRelMagmaCat ≌ BoundedMultimagmaCat` induced by `ℱ` and `ℛ`. -/
def boundedRelMagmaCatEquivalence : BoundedRelMagmaCat.{u} ≌ BoundedMultimagmaCat.{u} :=
  Cat.equivOfIso boundedRelMagmaCatIsoBoundedMultimagmaCat
/-- Object-level bijection `RelMagmaCat.{u} ≃ MultimagmaCat.{u}`. -/
def relMagmaCatObjEquiv : RelMagmaCat.{u} ≃ MultimagmaCat.{u} :=
  ⟨relToMultiFunctor.{u}.obj, multiToRelFunctor.{u}.obj, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Hom-set bijection `(X ⟶ Y) ≃ (ℱ(X) ⟶ ℱ(Y))` in `RelMagmaCat` and `MultimagmaCat`. -/
def relMagmaCatHomEquiv (X Y : RelMagmaCat.{u}) :
    (X ⟶ Y) ≃ (relToMultiFunctor.obj X ⟶ relToMultiFunctor.obj Y) where
  toFun := relToMultiFunctor.map
  invFun g := ⟨g.hom, isRelMagmaHom_iff_isMultimagmaHom.mpr g.is_hom⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
/-- Object-level bijection `BoundedRelMagmaCat.{u} ≃ BoundedMultimagmaCat.{u}`. -/
def boundedRelMagmaCatObjEquiv : BoundedRelMagmaCat.{u} ≃ BoundedMultimagmaCat.{u} :=
  ⟨boundedRelToMultiFunctor.{u}.obj, boundedMultiToRelFunctor.{u}.obj, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Hom-set bijection `(X ⟶ Y) ≃ (ℱ(X) ⟶ ℱ(Y))` for bounded morphisms. -/
def boundedRelMagmaCatHomEquiv (X Y : BoundedRelMagmaCat.{u}) :
    (X ⟶ Y) ≃ (boundedRelToMultiFunctor.obj X ⟶ boundedRelToMultiFunctor.obj Y) where
  toFun := boundedRelToMultiFunctor.map
  invFun g := ⟨g.hom, isBoundedRelMagmaHom_iff_isBoundedMultimagmaHom.mpr g.is_bounded⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private inductive RelArrow : Type | one | arr | two

private def relArrowRel : RelArrow → RelArrow → RelArrow → Prop
  | .one, .one, .one => True
  | .arr, .one, .arr => True
  | .arr, .arr, .two => True
  | .two, .two, .two => True
  | _, _, _ => False

private lemma relArrowRel_assoc (u x y z : RelArrow) :
    (∃ v : RelArrow, relArrowRel u x v ∧ relArrowRel v y z) ↔
      ∃ v : RelArrow, relArrowRel v x y ∧ relArrowRel u v z := by
  cases u <;> cases x <;> cases y <;> cases z <;>
    exact ⟨fun ⟨v, h1, h2⟩ ↦ by
      cases v <;> first
        | exact False.elim h1 | exact False.elim h2
        | exact ⟨.one, trivial, trivial⟩ | exact ⟨.arr, trivial, trivial⟩
        | exact ⟨.two, trivial, trivial⟩,
      fun ⟨v, h1, h2⟩ ↦ by
      cases v <;> first
        | exact False.elim h1 | exact False.elim h2
        | exact ⟨.one, trivial, trivial⟩ | exact ⟨.arr, trivial, trivial⟩
        | exact ⟨.two, trivial, trivial⟩⟩

@[instance_reducible]
private def relArrowRM : RelMagma RelArrow where
  rel := relArrowRel

@[instance_reducible]
private def relArrowRS : RelSemigroup RelArrow where
  toRelMagma := relArrowRM
  rel_assoc := relArrowRel_assoc

@[instance_reducible]
private def relArrowUR : UnitalRelMagma RelArrow where
  toRelMagma := relArrowRM
  units := {.one, .two}
  units_relLeft x := Set.ext fun y ↦
    ⟨fun ⟨e, he, h⟩ ↦ by
      cases x <;> cases y <;> rcases he with rfl | rfl <;> first | rfl | exact False.elim h,
     fun hy ↦ by
      cases hy; cases x
      · exact ⟨.one, Or.inl rfl, trivial⟩
      · exact ⟨.one, Or.inl rfl, trivial⟩
      · exact ⟨.two, Or.inr rfl, trivial⟩⟩
  relRight_units x := Set.ext fun y ↦
    ⟨fun ⟨e, he, h⟩ ↦ by
      cases x <;> cases y <;> rcases he with rfl | rfl <;> first | rfl | exact False.elim h,
     fun hy ↦ by
      cases hy; cases x
      · exact ⟨.one, Or.inl rfl, trivial⟩
      · exact ⟨.two, Or.inr rfl, trivial⟩
      · exact ⟨.two, Or.inr rfl, trivial⟩⟩

@[instance_reducible]
private def relArrowMon : RelMonoid RelArrow where
  toRelSemigroup := relArrowRS
  __ := relArrowUR

private lemma relArrowRel_local :
    ∀ ⦃u x y z : RelArrow⦄, relArrowRel u x y →
      (∃ w, relArrowRel w y z) → ∃ v, relArrowRel v u z := by
  intro u x y z hu ⟨w, hw⟩
  cases u <;> cases x <;> cases y <;> cases z <;> cases w <;> first
    | exact False.elim hu | exact False.elim hw
    | exact ⟨.one, trivial⟩ | exact ⟨.arr, trivial⟩ | exact ⟨.two, trivial⟩

private lemma relArrowRel_weakFunc :
    ∀ y z : RelArrow, {x : RelArrow | relArrowRel x y z}.Subsingleton := by
  intro y z a ha b hb
  cases y <;> cases z <;> cases a <;> cases b <;> first
    | rfl | exact False.elim ha | exact False.elim hb

/-- Concrete non-degenerate `RelMonoid` and `RelMagmaCat` / `BoundedRelMagmaCat` witness on
`RelArrow` (walking arrow ternary relation), constructed directly via `RelMagma`, `RelSemigroup`,
`UnitalRelMagma`, and `RelMonoid`, with two distinct two-sided units `e₁ ≠ e₂`, non-commutative
relation, locality, weak functionality, and non-identity (bounded) endomorphisms. -/
theorem relMonoid_and_relMagmaCat_nondegenerate_witness :
    ∃ (X : Type) (rm : RelMonoid X),
      let C : RelMagmaCat.{0} := ⟨X, rm.toRelMagma⟩
      let B : BoundedRelMagmaCat.{0} := ⟨X, rm.toRelMagma⟩
      ∃ e₁ e₂ x y z : X,
        e₁ ≠ e₂ ∧
        @IsRelTwoSidedUnit X rm.toRelMagma e₁ ∧
        @IsRelTwoSidedUnit X rm.toRelMagma e₂ ∧
        rm.rel x y z ∧ ¬rm.rel x z y ∧
        @IsRelLocal X rm.toRelMagma ∧
        @IsWeaklyFunctional X rm.toRelMagma ∧
        (relMonoidEquivMultimonoid X).symm (relMonoidEquivMultimonoid X rm) = rm ∧
        (∃ f : C ⟶ C, f ≠ 𝟙 C) ∧
        (∃ g : B ⟶ B, g ≠ 𝟙 B) ∧
        multiToRelFunctor.obj (relToMultiFunctor.obj C) = C ∧
        boundedMultiToRelFunctor.obj (boundedRelToMultiFunctor.obj B) = B := by
  refine ⟨RelArrow, relArrowMon, .one, .two, .arr, .one, .arr, (by intro h; cases h),
    ⟨⟨⟨.one, trivial⟩, fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact False.elim h⟩,
      ⟨.one, trivial⟩, fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact False.elim h⟩,
    ⟨⟨⟨.two, trivial⟩, fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact False.elim h⟩,
      ⟨.two, trivial⟩, fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact False.elim h⟩,
    trivial, (by intro h; exact h), relArrowRel_local, relArrowRel_weakFunc,
    (relMonoidEquivMultimonoid RelArrow).left_inv relArrowMon, ?_, ?_, rfl, rfl⟩
  · refine ⟨⟨fun _ ↦ .one, fun _ _ _ _ ↦ trivial⟩, fun h ↦ ?_⟩
    have ht := congrArg (fun m ↦ m.hom .two) h
    cases ht
  · refine ⟨⟨fun _ ↦ .one, ⟨fun _ _ _ _ ↦ trivial, ?_⟩⟩, fun h ↦ ?_⟩
    · intro x u v huv
      cases u <;> cases v <;> first | exact False.elim huv | cases x
      · exact ⟨.one, .one, trivial, rfl, rfl⟩
      · exact ⟨.one, .arr, trivial, rfl, rfl⟩
      · exact ⟨.two, .two, trivial, rfl, rfl⟩
    · have ht := congrArg (fun m ↦ m.hom .two) h
      cases ht

end Papers.arxiv_2105_00188
