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

public import PaperLib.Algebra.Hyperstructure.Defs
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Algebraic Hierarchy for $\ell r$-Multisemigroups and Modal Quantales

This module defines the core algebraic hierarchies of Uli Fahrenberg, Christian Johnsen, Georg
Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal Convolution Algebras*
(`arXiv:2105.00188v1`), built on canonical `Mathlib` and `PaperLib` carriers
(`Hyperop.hopSet`, `Hyperop.hopLeft`, `Hyperop.hopRight`, `Hyperop.IsAssoc`,
`Hyperop.IsInclusionHom`, `IsQuantale`, `IdemSemiring`, and `CompleteLattice`).

## Main declarations

- `Papers.arxiv_2105_00188.Multimagma`, `UnitalMultimagma`, `Multisemigroup`, `Multimonoid`:
  multimagmas, unital multimagmas, multisemigroups, and multimonoids.
- `Papers.arxiv_2105_00188.LRMultimagma`, `LRMultisemigroup`, `LocalLRMultisemigroup`:
  $\ell r$-multimagmas, $\ell r$-multisemigroups, and local $\ell r$-multisemigroups.
- `Papers.arxiv_2105_00188.NonUnitalPrequantale`, `Prequantale`, `UnitalQuantale`,
  `DomainQuantale`, `CodomainQuantale`, `ModalPrequantale`, `WeaklyLocalModalQuantale`,
  `ModalQuantale`: prequantale, quantale, and modal quantale typeclasses.
- `Papers.arxiv_2105_00188.DomainSemiring`, `CodomainSemiring`, `ModalSemiring`: finitary modal
  semiring hierarchy.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 2 (`\label{S:relational-semigroups}`, lines 437–553) and Appendix A.1
    (`\label{A:one}`, lines 3115–3153).
  - Section 3 (`\label{S:lr-semigroups}`, lines 677–756, 863–866).
  - Section 4 (`\label{S:quantales}`, lines 945–969) and Section 5 (`\label{S:modal-quantales}`,
    lines 1191–1320).
  - Section 7 (`\label{S:conv-alg}`, lines 1818–1855) and Appendix A.1 (lines 3198–3240).

## Formalization Notes

See `Papers/arxiv_2105_00188/README.md` (`HasFiniteLRFibres` repairs finite-fibre finiteness in
Proposition `P:interchange-modal-semiring-correspondence`).
-/

public section

namespace Papers.arxiv_2105_00188

universe u v

/-! ### 1. Multimagmas, Multisemigroups, and Multimonoids -/

/-- A multimagma `(X, ⊙)` is a type `X` equipped with a binary multioperation
`mcomp : X → X → Set X`. -/
class Multimagma (X : Type u) where
  /-- Binary multioperation `x ⊙ y ⊆ X`. -/
  mcomp : X → X → Set X

section MultimagmaOps

variable {X : Type u} [Multimagma X]

/-- Definedness predicate `D_{xy} ↔ x ⊙ y ≠ ∅` for a multimagma composition. -/
def Defined (x y : X) : Prop :=
  (Multimagma.mcomp x y).Nonempty

lemma defined_def (x y : X) : Defined x y = (Multimagma.mcomp x y).Nonempty := by rfl

@[simp, grind =]
lemma defined_iff {x y : X} : Defined x y ↔ (Multimagma.mcomp x y).Nonempty := by rfl

/-- Setwise lifting `A ⊙ B = ⋃ x ∈ A, ⋃ y ∈ B, x ⊙ y` via `Hyperop.hopSet`. -/
def mcompSet (A B : Set X) : Set X :=
  Hyperop.hopSet Multimagma.mcomp A B

lemma mcompSet_def (A B : Set X) : mcompSet A B = Hyperop.hopSet Multimagma.mcomp A B := by rfl

@[simp, grind =]
lemma mem_mcompSet_iff {A B : Set X} {z : X} :
    z ∈ mcompSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ Multimagma.mcomp a b := by
  exact Hyperop.mem_hopSet_iff

/-- Left element-to-set lifting `x ⊙ B` via `Hyperop.hopLeft`. -/
def mcompLeft (x : X) (B : Set X) : Set X :=
  Hyperop.hopLeft Multimagma.mcomp x B

lemma mcompLeft_def (x : X) (B : Set X) :
    mcompLeft x B = Hyperop.hopLeft Multimagma.mcomp x B := by rfl

@[simp, grind =]
lemma mem_mcompLeft_iff {x z : X} {B : Set X} :
    z ∈ mcompLeft x B ↔ ∃ b ∈ B, z ∈ Multimagma.mcomp x b := by
  exact Hyperop.mem_hopLeft_iff

/-- Right set-to-element lifting `A ⊙ y` via `Hyperop.hopRight`. -/
def mcompRight (A : Set X) (y : X) : Set X :=
  Hyperop.hopRight Multimagma.mcomp A y

lemma mcompRight_def (A : Set X) (y : X) :
    mcompRight A y = Hyperop.hopRight Multimagma.mcomp A y := by rfl

@[simp, grind =]
lemma mem_mcompRight_iff {A : Set X} {y z : X} :
    z ∈ mcompRight A y ↔ ∃ a ∈ A, z ∈ Multimagma.mcomp a y := by
  exact Hyperop.mem_hopRight_iff

@[simp]
lemma mcompSet_empty_left (B : Set X) : mcompSet (∅ : Set X) B = ∅ := by
  exact Hyperop.hopSet_empty_left _ B

@[simp]
lemma mcompSet_empty_right (A : Set X) : mcompSet A (∅ : Set X) = ∅ := by
  exact Hyperop.hopSet_empty_right _ A

@[simp]
lemma mcompSet_singleton_left (x : X) (B : Set X) : mcompSet {x} B = mcompLeft x B := by
  exact Hyperop.hopSet_singleton_left _ x B

@[simp]
lemma mcompSet_singleton_right (A : Set X) (y : X) : mcompSet A {y} = mcompRight A y := by
  exact Hyperop.hopSet_singleton_right _ A y

@[simp]
lemma mcompLeft_empty (x : X) : mcompLeft x (∅ : Set X) = ∅ := by
  exact Hyperop.hopLeft_empty _ x

@[simp]
lemma mcompRight_empty (y : X) : mcompRight (∅ : Set X) y = ∅ := by
  exact Hyperop.hopRight_empty _ y

@[simp]
lemma mcompLeft_singleton (x y : X) : mcompLeft x {y} = Multimagma.mcomp x y := by
  exact Hyperop.hopLeft_singleton _ x y

@[simp]
lemma mcompRight_singleton (x y : X) : mcompRight {x} y = Multimagma.mcomp x y := by
  exact Hyperop.hopRight_singleton _ x y

lemma mcompSet_mono {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    mcompSet A₁ B₁ ⊆ mcompSet A₂ B₂ := by
  exact Hyperop.hopSet_mono hA hB

lemma mcompSet_union_left (A₁ A₂ B : Set X) :
    mcompSet (A₁ ∪ A₂) B = mcompSet A₁ B ∪ mcompSet A₂ B := by
  exact Hyperop.hopSet_union_left _ A₁ A₂ B

lemma mcompSet_union_right (A B₁ B₂ : Set X) :
    mcompSet A (B₁ ∪ B₂) = mcompSet A B₁ ∪ mcompSet A B₂ := by
  exact Hyperop.hopSet_union_right _ A B₁ B₂

/-- Left unit predicate: `∃ x, x ∈ e ⊙ x` and `∀ x y, x ∈ e ⊙ y → x = y`. -/
def IsLeftUnit (e : X) : Prop :=
  (∃ x : X, x ∈ Multimagma.mcomp e x) ∧ ∀ ⦃x y : X⦄, x ∈ Multimagma.mcomp e y → x = y

lemma isLeftUnit_def (e : X) :
    IsLeftUnit e =
      ((∃ x : X, x ∈ Multimagma.mcomp e x) ∧ ∀ ⦃x y : X⦄, x ∈ Multimagma.mcomp e y → x = y) := by
  rfl

@[simp]
lemma isLeftUnit_iff {e : X} :
    IsLeftUnit e ↔
      (∃ x : X, x ∈ Multimagma.mcomp e x) ∧ ∀ ⦃x y : X⦄, x ∈ Multimagma.mcomp e y → x = y := by
  rfl

/-- Right unit predicate: `∃ x, x ∈ x ⊙ e` and `∀ x y, x ∈ y ⊙ e → x = y`. -/
def IsRightUnit (e : X) : Prop :=
  (∃ x : X, x ∈ Multimagma.mcomp x e) ∧ ∀ ⦃x y : X⦄, x ∈ Multimagma.mcomp y e → x = y

lemma isRightUnit_def (e : X) :
    IsRightUnit e =
      ((∃ x : X, x ∈ Multimagma.mcomp x e) ∧ ∀ ⦃x y : X⦄, x ∈ Multimagma.mcomp y e → x = y) := by
  rfl

@[simp]
lemma isRightUnit_iff {e : X} :
    IsRightUnit e ↔
      (∃ x : X, x ∈ Multimagma.mcomp x e) ∧ ∀ ⦃x y : X⦄, x ∈ Multimagma.mcomp y e → x = y := by
  rfl

/-- Two-sided unit predicate: `e` is simultaneously a left unit and a right unit. -/
def IsTwoSidedUnit (e : X) : Prop :=
  IsLeftUnit e ∧ IsRightUnit e

lemma isTwoSidedUnit_def (e : X) : IsTwoSidedUnit e = (IsLeftUnit e ∧ IsRightUnit e) := by rfl

@[simp]
lemma isTwoSidedUnit_iff {e : X} : IsTwoSidedUnit e ↔ IsLeftUnit e ∧ IsRightUnit e := by rfl

end MultimagmaOps

/-- Multimagma locality: `u ∈ x ⊙ y ∧ D_{yz} → D_{uz}` for all `u, x, y, z : X`. -/
def IsLocalMultimagma (X : Type u) [Multimagma X] : Prop :=
  ∀ ⦃u x y z : X⦄, u ∈ Multimagma.mcomp x y → Defined y z → Defined u z

lemma isLocalMultimagma_def (X : Type u) [Multimagma X] :
    IsLocalMultimagma X = ∀ ⦃u x y z : X⦄, u ∈ Multimagma.mcomp x y → Defined y z → Defined u z :=
  by rfl

@[simp]
lemma isLocalMultimagma_iff {X : Type u} [Multimagma X] :
    IsLocalMultimagma X ↔
      ∀ ⦃u x y z : X⦄, u ∈ Multimagma.mcomp x y → Defined y z → Defined u z := by rfl

/-- Partiality of a multimagma: every product `x ⊙ y` has at most one element. -/
def IsPartialOp (X : Type u) [Multimagma X] : Prop :=
  ∀ x y : X, (Multimagma.mcomp x y).Subsingleton

lemma isPartialOp_def (X : Type u) [Multimagma X] :
    IsPartialOp X = ∀ x y : X, (Multimagma.mcomp x y).Subsingleton := by rfl

@[simp]
lemma isPartialOp_iff {X : Type u} [Multimagma X] :
    IsPartialOp X ↔ ∀ x y : X, (Multimagma.mcomp x y).Subsingleton := by rfl

/-- Totality (single-valuedness) of a multimagma: every product `x ⊙ y` is a singleton. -/
def IsTotalSingleOp (X : Type u) [Multimagma X] : Prop :=
  ∀ x y : X, ∃ z : X, Multimagma.mcomp x y = {z}

lemma isTotalSingleOp_def (X : Type u) [Multimagma X] :
    IsTotalSingleOp X = ∀ x y : X, ∃ z : X, Multimagma.mcomp x y = {z} := by rfl

@[simp]
lemma isTotalSingleOp_iff {X : Type u} [Multimagma X] :
    IsTotalSingleOp X ↔ ∀ x y : X, ∃ z : X, Multimagma.mcomp x y = {z} := by rfl

/-- Finite decomposability of a multimagma: for each `x : X`, `{(y, z) | x ∈ y ⊙ z}` is finite. -/
def IsFinitelyDecomposable (X : Type u) [Multimagma X] : Prop :=
  ∀ x : X, {p : X × X | x ∈ Multimagma.mcomp p.1 p.2}.Finite

lemma isFinitelyDecomposable_def (X : Type u) [Multimagma X] :
    IsFinitelyDecomposable X = ∀ x : X, {p : X × X | x ∈ Multimagma.mcomp p.1 p.2}.Finite := by rfl

@[simp]
lemma isFinitelyDecomposable_iff {X : Type u} [Multimagma X] :
    IsFinitelyDecomposable X ↔ ∀ x : X, {p : X × X | x ∈ Multimagma.mcomp p.1 p.2}.Finite := by rfl

/-- Finite decomposition finset `{(y, z) : X × X | x ∈ y ⊙ z}` associated to a finitely
decomposable multimagma. -/
noncomputable def decompFinset {X : Type u} [Multimagma X]
    (hfd : IsFinitelyDecomposable X) (x : X) : Finset (X × X) :=
  (hfd x).toFinset

@[simp]
lemma mem_decompFinset_iff {X : Type u} [Multimagma X] {hfd : IsFinitelyDecomposable X}
    {x : X} {p : X × X} :
    p ∈ decompFinset hfd x ↔ x ∈ Multimagma.mcomp p.1 p.2 := by
  simp [decompFinset]

/-- Multimagma morphism `f : X → Y` satisfying `f '' (x ⊙ y) ⊆ f(x) ⊙ f(y)`
(via `Hyperop.IsInclusionHom`). -/
def IsMultimagmaHom {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y] (f : X → Y) : Prop :=
  Hyperop.IsInclusionHom (Multimagma.mcomp (X := X)) (Multimagma.mcomp (X := Y)) f

lemma isMultimagmaHom_def {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y] (f : X → Y) :
    IsMultimagmaHom f =
      Hyperop.IsInclusionHom (Multimagma.mcomp (X := X)) (Multimagma.mcomp (X := Y)) f := by rfl

@[simp]
lemma isMultimagmaHom_iff {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y] {f : X → Y} :
    IsMultimagmaHom f ↔ ∀ x y : X, f '' Multimagma.mcomp x y ⊆ Multimagma.mcomp (f x) (f y) := by
  exact Hyperop.isInclusionHom_iff

/-- Bounded multimagma morphism (functional bisimulation): a multimagma morphism additionally
satisfying `f(x) ∈ u ⊙ v → ∃ y z, x ∈ y ⊙ z ∧ u = f(y) ∧ v = f(z)`. -/
def IsBoundedMultimagmaHom {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y]
    (f : X → Y) : Prop :=
  IsMultimagmaHom f ∧
    ∀ ⦃x : X⦄ ⦃u v : Y⦄,
      f x ∈ Multimagma.mcomp u v → ∃ y z : X, x ∈ Multimagma.mcomp y z ∧ u = f y ∧ v = f z

lemma isBoundedMultimagmaHom_def {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y]
    (f : X → Y) :
    IsBoundedMultimagmaHom f =
      (IsMultimagmaHom f ∧
        ∀ ⦃x : X⦄ ⦃u v : Y⦄,
          f x ∈ Multimagma.mcomp u v →
            ∃ y z : X, x ∈ Multimagma.mcomp y z ∧ u = f y ∧ v = f z) := by rfl

@[simp]
lemma isBoundedMultimagmaHom_iff {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y]
    {f : X → Y} :
    IsBoundedMultimagmaHom f ↔
      IsMultimagmaHom f ∧
        ∀ ⦃x : X⦄ ⦃u v : Y⦄,
          f x ∈ Multimagma.mcomp u v →
            ∃ y z : X, x ∈ Multimagma.mcomp y z ∧ u = f y ∧ v = f z := by rfl

/-- A unital multimagma `(X, ⊙, E)` is a multimagma equipped with a set `E ⊆ X` of units such
that `E ⊙ x = {x}` and `x ⊙ E = {x}` for every `x : X`. -/
class UnitalMultimagma (X : Type u) extends Multimagma X where
  /-- Distinguished set `E` of units. -/
  units : Set X
  /-- Left unit law `E ⊙ x = {x}`. -/
  units_mcompLeft : ∀ x : X, mcompRight units x = {x}
  /-- Right unit law `x ⊙ E = {x}`. -/
  mcompLeft_units : ∀ x : X, mcompLeft x units = {x}

/-- A multisemigroup is an associative multimagma (`Hyperop.IsAssoc Multimagma.mcomp`). -/
class Multisemigroup (X : Type u) extends Multimagma X where
  /-- Associativity `(x ⊙ y) ⊙ z = x ⊙ (y ⊙ z)` of the multioperation. -/
  mcomp_assoc : Hyperop.IsAssoc mcomp

/-- A multimonoid `(X, ⊙, E)` is an associative unital multimagma. -/
class Multimonoid (X : Type u) extends Multisemigroup X, UnitalMultimagma X

/-! ### 2. $\ell r$-Multimagmas and $\ell r$-Multisemigroups -/

/-- An $\ell r$-multimagma `(X, ⊙, ℓ, r)` is a multimagma equipped with source and target maps
`ℓ, r : X → X` satisfying `D_{xy} → r(x) = ℓ(y)`, `ℓ(x) ⊙ x = {x}`, and `x ⊙ r(x) = {x}`. -/
class LRMultimagma (X : Type u) extends Multimagma X where
  /-- Source (left unit) operation `ℓ : X → X`. -/
  leftMap : X → X
  /-- Target (right unit) operation `r : X → X`. -/
  rightMap : X → X
  /-- Definedness compatibility `D_{xy} → r(x) = ℓ(y)`. -/
  defined_imp_right_eq_left : ∀ ⦃x y : X⦄, Defined x y → rightMap x = leftMap y
  /-- Left absorption `ℓ(x) ⊙ x = {x}`. -/
  leftMap_mcomp_self : ∀ x : X, mcomp (leftMap x) x = {x}
  /-- Right absorption `x ⊙ r(x) = {x}`. -/
  self_mcomp_rightMap : ∀ x : X, mcomp x (rightMap x) = {x}

/-- Fixed-point set `X_ℓ = {x : X | ℓ(x) = x}`. -/
def leftUnits (X : Type u) [LRMultimagma X] : Set X :=
  {x : X | LRMultimagma.leftMap x = x}

lemma leftUnits_def (X : Type u) [LRMultimagma X] :
    leftUnits X = {x : X | LRMultimagma.leftMap x = x} := by rfl

@[simp, grind =]
lemma mem_leftUnits_iff {X : Type u} [LRMultimagma X] {x : X} :
    x ∈ leftUnits X ↔ LRMultimagma.leftMap x = x := by rfl

/-- Fixed-point set `X_r = {x : X | r(x) = x}`. -/
def rightUnits (X : Type u) [LRMultimagma X] : Set X :=
  {x : X | LRMultimagma.rightMap x = x}

lemma rightUnits_def (X : Type u) [LRMultimagma X] :
    rightUnits X = {x : X | LRMultimagma.rightMap x = x} := by rfl

@[simp, grind =]
lemma mem_rightUnits_iff {X : Type u} [LRMultimagma X] {x : X} :
    x ∈ rightUnits X ↔ LRMultimagma.rightMap x = x := by rfl

/-- Setwise source image `ℓ(A) = {ℓ(x) | x ∈ A}`. -/
def leftImage {X : Type u} [LRMultimagma X] (A : Set X) : Set X :=
  LRMultimagma.leftMap '' A

lemma leftImage_def {X : Type u} [LRMultimagma X] (A : Set X) :
    leftImage A = LRMultimagma.leftMap '' A := by rfl

@[simp, grind =]
lemma mem_leftImage_iff {X : Type u} [LRMultimagma X] {A : Set X} {y : X} :
    y ∈ leftImage A ↔ ∃ x ∈ A, LRMultimagma.leftMap x = y := by rfl

/-- Setwise target image `r(A) = {r(x) | x ∈ A}`. -/
def rightImage {X : Type u} [LRMultimagma X] (A : Set X) : Set X :=
  LRMultimagma.rightMap '' A

lemma rightImage_def {X : Type u} [LRMultimagma X] (A : Set X) :
    rightImage A = LRMultimagma.rightMap '' A := by rfl

@[simp, grind =]
lemma mem_rightImage_iff {X : Type u} [LRMultimagma X] {A : Set X} {y : X} :
    y ∈ rightImage A ↔ ∃ x ∈ A, LRMultimagma.rightMap x = y := by rfl

/-- $\ell r$-locality of an $\ell r$-multimagma: `r(x) = ℓ(y) → D_{xy}` for all `x, y : X`. -/
def IsLRLocal (X : Type u) [LRMultimagma X] : Prop :=
  ∀ ⦃x y : X⦄, LRMultimagma.rightMap x = LRMultimagma.leftMap y → Defined x y

lemma isLRLocal_def (X : Type u) [LRMultimagma X] :
    IsLRLocal X = ∀ ⦃x y : X⦄, LRMultimagma.rightMap x = LRMultimagma.leftMap y → Defined x y :=
  by rfl

@[simp]
lemma isLRLocal_iff {X : Type u} [LRMultimagma X] :
    IsLRLocal X ↔ ∀ ⦃x y : X⦄, LRMultimagma.rightMap x = LRMultimagma.leftMap y → Defined x y :=
  by rfl

/-- Finite $\ell r$-fibres predicate: for each `x : X`, both `{y | ℓ(y) = x}` and
`{y | r(y) = x}` are finite. -/
def HasFiniteLRFibres (X : Type u) [LRMultimagma X] : Prop :=
  (∀ x : X, {y : X | LRMultimagma.leftMap y = x}.Finite) ∧
    ∀ x : X, {y : X | LRMultimagma.rightMap y = x}.Finite

lemma hasFiniteLRFibres_def (X : Type u) [LRMultimagma X] :
    HasFiniteLRFibres X =
      ((∀ x : X, {y : X | LRMultimagma.leftMap y = x}.Finite) ∧
        ∀ x : X, {y : X | LRMultimagma.rightMap y = x}.Finite) := by rfl

@[simp]
lemma hasFiniteLRFibres_iff {X : Type u} [LRMultimagma X] :
    HasFiniteLRFibres X ↔
      (∀ x : X, {y : X | LRMultimagma.leftMap y = x}.Finite) ∧
        ∀ x : X, {y : X | LRMultimagma.rightMap y = x}.Finite := by rfl

/-- Finite left fibre `{y : X | ℓ(y) = x}` under `HasFiniteLRFibres X`. -/
noncomputable def leftFibreFinset {X : Type u} [LRMultimagma X]
    (hfib : HasFiniteLRFibres X) (x : X) : Finset X :=
  (hfib.1 x).toFinset

@[simp]
lemma mem_leftFibreFinset_iff {X : Type u} [LRMultimagma X] {hfib : HasFiniteLRFibres X}
    {x y : X} :
    y ∈ leftFibreFinset hfib x ↔ LRMultimagma.leftMap y = x := by
  simp [leftFibreFinset]

/-- Finite right fibre `{y : X | r(y) = x}` under `HasFiniteLRFibres X`. -/
noncomputable def rightFibreFinset {X : Type u} [LRMultimagma X]
    (hfib : HasFiniteLRFibres X) (x : X) : Finset X :=
  (hfib.2 x).toFinset

@[simp]
lemma mem_rightFibreFinset_iff {X : Type u} [LRMultimagma X] {hfib : HasFiniteLRFibres X}
    {x y : X} :
    y ∈ rightFibreFinset hfib x ↔ LRMultimagma.rightMap y = x := by
  simp [rightFibreFinset]

/-- Morphism of $\ell r$-multimagmas: a multimagma morphism commuting with `ℓ` and `r`. -/
def IsLRMultimagmaHom {X : Type u} {Y : Type v} [LRMultimagma X] [LRMultimagma Y]
    (f : X → Y) : Prop :=
  IsMultimagmaHom f ∧
    (∀ x : X, f (LRMultimagma.leftMap x) = LRMultimagma.leftMap (f x)) ∧
    ∀ x : X, f (LRMultimagma.rightMap x) = LRMultimagma.rightMap (f x)

lemma isLRMultimagmaHom_def {X : Type u} {Y : Type v} [LRMultimagma X] [LRMultimagma Y]
    (f : X → Y) :
    IsLRMultimagmaHom f =
      (IsMultimagmaHom f ∧
        (∀ x : X, f (LRMultimagma.leftMap x) = LRMultimagma.leftMap (f x)) ∧
        ∀ x : X, f (LRMultimagma.rightMap x) = LRMultimagma.rightMap (f x)) := by rfl

@[simp]
lemma isLRMultimagmaHom_iff {X : Type u} {Y : Type v} [LRMultimagma X] [LRMultimagma Y]
    {f : X → Y} :
    IsLRMultimagmaHom f ↔
      IsMultimagmaHom f ∧
        (∀ x : X, f (LRMultimagma.leftMap x) = LRMultimagma.leftMap (f x)) ∧
        ∀ x : X, f (LRMultimagma.rightMap x) = LRMultimagma.rightMap (f x) := by rfl

/-- An $\ell r$-multisemigroup is an associative $\ell r$-multimagma. -/
class LRMultisemigroup (X : Type u) extends LRMultimagma X, Multisemigroup X

/-- A local $\ell r$-multisemigroup is an $\ell r$-multisemigroup satisfying $\ell r$-locality
`r(x) = ℓ(y) → D_{xy}`. -/
class LocalLRMultisemigroup (X : Type u) extends LRMultisemigroup X where
  /-- $\ell r$-locality `r(x) = ℓ(y) → D_{xy}`. -/
  lr_local : IsLRLocal X

/-! ### 3. Quantales, Prequantales, and Modal Quantales -/

/-- A non-unital prequantale on a complete lattice `Q`: a binary multiplication distributing over
arbitrary suprema in both arguments. -/
class NonUnitalPrequantale (Q : Type u) [CompleteLattice Q] extends Mul Q where
  /-- Left distributivity over arbitrary suprema. -/
  mul_sSup_distrib : ∀ (x : Q) (s : Set Q), x * sSup s = ⨆ y ∈ s, x * y
  /-- Right distributivity over arbitrary suprema. -/
  sSup_mul_distrib : ∀ (s : Set Q) (y : Q), sSup s * y = ⨆ x ∈ s, x * y

/-- A (unital) prequantale `(Q, ≤, ·, 1)` on a complete lattice `Q`: a `MulOneClass` whose
multiplication distributes over arbitrary suprema in both arguments. -/
class Prequantale (Q : Type u) [CompleteLattice Q] extends MulOneClass Q where
  /-- Left distributivity over arbitrary suprema. -/
  mul_sSup_distrib : ∀ (x : Q) (s : Set Q), x * sSup s = ⨆ y ∈ s, x * y
  /-- Right distributivity over arbitrary suprema. -/
  sSup_mul_distrib : ∀ (s : Set Q) (y : Q), sSup s * y = ⨆ x ∈ s, x * y

/-- Every unital prequantale is a non-unital prequantale. -/
instance Prequantale.toNonUnitalPrequantale {Q : Type u} [CompleteLattice Q] [Prequantale Q] :
    NonUnitalPrequantale Q where
  mul_sSup_distrib := Prequantale.mul_sSup_distrib
  sSup_mul_distrib := Prequantale.sSup_mul_distrib

/-- A (unital) quantale `(Q, ≤, ·, 1)` on a complete lattice `Q`: a `Monoid` satisfying
`IsQuantale Q`. -/
class UnitalQuantale (Q : Type u) [CompleteLattice Q] extends Monoid Q, IsQuantale Q

/-- Every unital quantale is a unital prequantale. -/
instance UnitalQuantale.toPrequantale {Q : Type u} [CompleteLattice Q] [UnitalQuantale Q] :
    Prequantale Q where
  mul_sSup_distrib := IsQuantale.mul_sSup_distrib
  sSup_mul_distrib := IsQuantale.sSup_mul_distrib

section PrequantaleLemmas

variable {Q : Type u} [CompleteLattice Q]

/-- Left absorbing zero `⊥ * x = ⊥` in any non-unital prequantale. -/
@[simp]
lemma NonUnitalPrequantale.bot_mul [NonUnitalPrequantale Q] (x : Q) : (⊥ : Q) * x = ⊥ := by
  rw [← sSup_empty, NonUnitalPrequantale.sSup_mul_distrib]
  simp

/-- Right absorbing zero `x * ⊥ = ⊥` in any non-unital prequantale. -/
@[simp]
lemma NonUnitalPrequantale.mul_bot [NonUnitalPrequantale Q] (x : Q) : x * (⊥ : Q) = ⊥ := by
  rw [← sSup_empty, NonUnitalPrequantale.mul_sSup_distrib]
  simp

lemma NonUnitalPrequantale.mul_iSup_distrib [NonUnitalPrequantale Q] {ι : Sort*}
    (x : Q) (f : ι → Q) : x * (⨆ i, f i) = ⨆ i, x * f i := by
  rw [iSup, NonUnitalPrequantale.mul_sSup_distrib, iSup_range]

lemma NonUnitalPrequantale.iSup_mul_distrib [NonUnitalPrequantale Q] {ι : Sort*}
    (f : ι → Q) (x : Q) : (⨆ i, f i) * x = ⨆ i, f i * x := by
  rw [iSup, NonUnitalPrequantale.sSup_mul_distrib, iSup_range]

lemma NonUnitalPrequantale.mul_sup_distrib [NonUnitalPrequantale Q] (x y z : Q) :
    x * (y ⊔ z) = x * y ⊔ x * z := by
  rw [← sSup_pair, NonUnitalPrequantale.mul_sSup_distrib, iSup_pair]

lemma NonUnitalPrequantale.sup_mul_distrib [NonUnitalPrequantale Q] (x y z : Q) :
    (x ⊔ y) * z = x * z ⊔ y * z := by
  rw [← sSup_pair, NonUnitalPrequantale.sSup_mul_distrib, iSup_pair]

lemma NonUnitalPrequantale.mul_mono_left [NonUnitalPrequantale Q] {a b : Q} (h : a ≤ b) (c : Q) :
    a * c ≤ b * c := by
  have hab : a ⊔ b = b := sup_eq_right.mpr h
  calc
    a * c ≤ a * c ⊔ b * c := le_sup_left
    _ = (a ⊔ b) * c := (NonUnitalPrequantale.sup_mul_distrib a b c).symm
    _ = b * c := by rw [hab]

lemma NonUnitalPrequantale.mul_mono_right [NonUnitalPrequantale Q] (a : Q) {b c : Q} (h : b ≤ c) :
    a * b ≤ a * c := by
  have hbc : b ⊔ c = c := sup_eq_right.mpr h
  calc
    a * b ≤ a * b ⊔ a * c := le_sup_left
    _ = a * (b ⊔ c) := (NonUnitalPrequantale.mul_sup_distrib a b c).symm
    _ = a * c := by rw [hbc]

end PrequantaleLemmas

/-- Subidentities `Q_1 = {α : Q | α ≤ 1}` in a prequantale. -/
def subidentities (Q : Type u) [CompleteLattice Q] [Prequantale Q] : Set Q :=
  {a : Q | a ≤ 1}

lemma subidentities_def (Q : Type u) [CompleteLattice Q] [Prequantale Q] :
    subidentities Q = {a : Q | a ≤ 1} := by rfl

@[simp, grind =]
lemma mem_subidentities_iff {Q : Type u} [CompleteLattice Q] [Prequantale Q] {a : Q} :
    a ∈ subidentities Q ↔ a ≤ 1 := by rfl

/-- A finitary domain quantale `(Q, ≤, ·, 1, dom)` assuming only strictness `dom(⊥) = ⊥` and
binary sup preservation `dom(a ⊔ b) = dom(a) ⊔ dom(b)` (automatic `sSup`-preservation holds in
Boolean quantales, whereas general complete lattices require `dom_sSup`; see `README.md`). -/
class FinitaryDomainQuantale (Q : Type u) [CompleteLattice Q] extends UnitalQuantale Q where
  /-- Domain operator `dom : Q → Q`. -/
  dom : Q → Q
  /-- Domain absorption `a ≤ dom(a) * a`. -/
  le_dom_mul : ∀ a : Q, a ≤ dom a * a
  /-- Domain locality `dom(a * dom(b)) = dom(a * b)`. -/
  dom_mul_dom : ∀ a b : Q, dom (a * dom b) = dom (a * b)
  /-- Domain subidentity `dom(a) ≤ 1`. -/
  dom_le_one : ∀ a : Q, dom a ≤ 1
  /-- Domain strictness `dom(⊥) = ⊥`. -/
  dom_bot : dom ⊥ = ⊥
  /-- Binary sup preservation `dom(a ⊔ b) = dom(a) ⊔ dom(b)`. -/
  dom_sup : ∀ a b : Q, dom (a ⊔ b) = dom a ⊔ dom b

/-- A domain quantale `(Q, ≤, ·, 1, dom)` on a complete lattice `Q` with arbitrary supremum
preservation `dom(sSup s) = ⨆ a ∈ s, dom(a)`. -/
class DomainQuantale (Q : Type u) [CompleteLattice Q] extends UnitalQuantale Q where
  /-- Domain operator `dom : Q → Q`. -/
  dom : Q → Q
  /-- Domain absorption `a ≤ dom(a) * a`. -/
  le_dom_mul : ∀ a : Q, a ≤ dom a * a
  /-- Domain locality `dom(a * dom(b)) = dom(a * b)`. -/
  dom_mul_dom : ∀ a b : Q, dom (a * dom b) = dom (a * b)
  /-- Domain subidentity `dom(a) ≤ 1`. -/
  dom_le_one : ∀ a : Q, dom a ≤ 1
  /-- Arbitrary sup preservation `dom(sSup s) = ⨆ a ∈ s, dom(a)`. -/
  dom_sSup : ∀ s : Set Q, dom (sSup s) = ⨆ a ∈ s, dom a

/-- A codomain quantale `(Q, ≤, ·, 1, cod)` on a complete lattice `Q` with arbitrary supremum
preservation `cod(sSup s) = ⨆ a ∈ s, cod(a)`. -/
class CodomainQuantale (Q : Type u) [CompleteLattice Q] extends UnitalQuantale Q where
  /-- Codomain operator `cod : Q → Q`. -/
  cod : Q → Q
  /-- Codomain absorption `a ≤ a * cod(a)`. -/
  le_mul_cod : ∀ a : Q, a ≤ a * cod a
  /-- Codomain locality `cod(cod(a) * b) = cod(a * b)`. -/
  cod_cod_mul : ∀ a b : Q, cod (cod a * b) = cod (a * b)
  /-- Codomain subidentity `cod(a) ≤ 1`. -/
  cod_le_one : ∀ a : Q, cod a ≤ 1
  /-- Arbitrary sup preservation `cod(sSup s) = ⨆ a ∈ s, cod(a)`. -/
  cod_sSup : ∀ s : Set Q, cod (sSup s) = ⨆ a ∈ s, cod a

/-- A modal prequantale `(Q, ≤, ·, 1, dom, cod)`: a prequantale equipped with compatible domain
and codomain operations preserving arbitrary suprema and satisfying the export axioms. -/
class ModalPrequantale (Q : Type u) [CompleteLattice Q] extends Prequantale Q where
  /-- Domain operator `dom : Q → Q`. -/
  dom : Q → Q
  /-- Codomain operator `cod : Q → Q`. -/
  cod : Q → Q
  /-- Domain absorption `a ≤ dom(a) * a`. -/
  le_dom_mul : ∀ a : Q, a ≤ dom a * a
  /-- Domain export `dom(dom(a) * b) = dom(a) * dom(b)`. -/
  dom_export : ∀ a b : Q, dom (dom a * b) = dom a * dom b
  /-- Domain subidentity `dom(a) ≤ 1`. -/
  dom_le_one : ∀ a : Q, dom a ≤ 1
  /-- Domain arbitrary sup preservation `dom(sSup s) = ⨆ a ∈ s, dom(a)`. -/
  dom_sSup : ∀ s : Set Q, dom (sSup s) = ⨆ a ∈ s, dom a
  /-- Codomain absorption `a ≤ a * cod(a)`. -/
  le_mul_cod : ∀ a : Q, a ≤ a * cod a
  /-- Codomain export `cod(a * cod(b)) = cod(a) * cod(b)`. -/
  cod_export : ∀ a b : Q, cod (a * cod b) = cod a * cod b
  /-- Codomain subidentity `cod(a) ≤ 1`. -/
  cod_le_one : ∀ a : Q, cod a ≤ 1
  /-- Codomain arbitrary sup preservation `cod(sSup s) = ⨆ a ∈ s, cod(a)`. -/
  cod_sSup : ∀ s : Set Q, cod (sSup s) = ⨆ a ∈ s, cod a
  /-- Compatibility `dom(cod(a)) = cod(a)`. -/
  dom_cod : ∀ a : Q, dom (cod a) = cod a
  /-- Compatibility `cod(dom(a)) = dom(a)`. -/
  cod_dom : ∀ a : Q, cod (dom a) = dom a

section ModalPrequantaleDerived

variable {Q : Type u} [CompleteLattice Q]

@[simp]
lemma DomainQuantale.dom_bot [DomainQuantale Q] : DomainQuantale.dom (⊥ : Q) = ⊥ := by
  rw [← sSup_empty, DomainQuantale.dom_sSup]
  simp

lemma DomainQuantale.dom_sup [DomainQuantale Q] (a b : Q) :
    DomainQuantale.dom (a ⊔ b) = DomainQuantale.dom a ⊔ DomainQuantale.dom b := by
  rw [← sSup_pair, DomainQuantale.dom_sSup, iSup_pair]

lemma DomainQuantale.dom_iSup [DomainQuantale Q] {ι : Sort*} (f : ι → Q) :
    DomainQuantale.dom (⨆ i, f i) = ⨆ i, DomainQuantale.dom (f i) := by
  rw [iSup, DomainQuantale.dom_sSup, iSup_range]

/-- Every `DomainQuantale` satisfies the finitary domain quantale axioms. -/
instance DomainQuantale.toFinitaryDomainQuantale [DomainQuantale Q] :
    FinitaryDomainQuantale Q where
  dom := DomainQuantale.dom
  le_dom_mul := DomainQuantale.le_dom_mul
  dom_mul_dom := DomainQuantale.dom_mul_dom
  dom_le_one := DomainQuantale.dom_le_one
  dom_bot := DomainQuantale.dom_bot
  dom_sup := DomainQuantale.dom_sup

@[simp]
lemma CodomainQuantale.cod_bot [CodomainQuantale Q] : CodomainQuantale.cod (⊥ : Q) = ⊥ := by
  rw [← sSup_empty, CodomainQuantale.cod_sSup]
  simp

lemma CodomainQuantale.cod_sup [CodomainQuantale Q] (a b : Q) :
    CodomainQuantale.cod (a ⊔ b) = CodomainQuantale.cod a ⊔ CodomainQuantale.cod b := by
  rw [← sSup_pair, CodomainQuantale.cod_sSup, iSup_pair]

lemma CodomainQuantale.cod_iSup [CodomainQuantale Q] {ι : Sort*} (f : ι → Q) :
    CodomainQuantale.cod (⨆ i, f i) = ⨆ i, CodomainQuantale.cod (f i) := by
  rw [iSup, CodomainQuantale.cod_sSup, iSup_range]

@[simp]
lemma ModalPrequantale.dom_bot [ModalPrequantale Q] : ModalPrequantale.dom (⊥ : Q) = ⊥ := by
  rw [← sSup_empty, ModalPrequantale.dom_sSup]
  simp

lemma ModalPrequantale.dom_sup [ModalPrequantale Q] (a b : Q) :
    ModalPrequantale.dom (a ⊔ b) = ModalPrequantale.dom a ⊔ ModalPrequantale.dom b := by
  rw [← sSup_pair, ModalPrequantale.dom_sSup, iSup_pair]

lemma ModalPrequantale.dom_iSup [ModalPrequantale Q] {ι : Sort*} (f : ι → Q) :
    ModalPrequantale.dom (⨆ i, f i) = ⨆ i, ModalPrequantale.dom (f i) := by
  rw [iSup, ModalPrequantale.dom_sSup, iSup_range]

@[simp]
lemma ModalPrequantale.cod_bot [ModalPrequantale Q] : ModalPrequantale.cod (⊥ : Q) = ⊥ := by
  rw [← sSup_empty, ModalPrequantale.cod_sSup]
  simp

lemma ModalPrequantale.cod_sup [ModalPrequantale Q] (a b : Q) :
    ModalPrequantale.cod (a ⊔ b) = ModalPrequantale.cod a ⊔ ModalPrequantale.cod b := by
  rw [← sSup_pair, ModalPrequantale.cod_sSup, iSup_pair]

lemma ModalPrequantale.cod_iSup [ModalPrequantale Q] {ι : Sort*} (f : ι → Q) :
    ModalPrequantale.cod (⨆ i, f i) = ⨆ i, ModalPrequantale.cod (f i) := by
  rw [iSup, ModalPrequantale.cod_sSup, iSup_range]

end ModalPrequantaleDerived

/-- A weakly local modal quantale is a modal prequantale whose underlying multiplication is
associative (forming a unital quantale). -/
class WeaklyLocalModalQuantale (Q : Type u) [CompleteLattice Q] extends
    ModalPrequantale Q, UnitalQuantale Q

/-- A modal quantale `(Q, ≤, ·, 1, dom, cod)` is a weakly local modal quantale satisfying full
domain and codomain locality. -/
class ModalQuantale (Q : Type u) [CompleteLattice Q] extends WeaklyLocalModalQuantale Q where
  /-- Domain locality `dom(a * dom(b)) = dom(a * b)`. -/
  dom_locality : ∀ a b : Q, dom (a * dom b) = dom (a * b)
  /-- Codomain locality `cod(cod(a) * b) = cod(a * b)`. -/
  cod_locality : ∀ a b : Q, cod (cod a * b) = cod (a * b)

/-- Every modal quantale is a domain quantale. -/
instance ModalQuantale.toDomainQuantale {Q : Type u} [CompleteLattice Q] [ModalQuantale Q] :
    DomainQuantale Q where
  dom := ModalPrequantale.dom
  le_dom_mul := ModalPrequantale.le_dom_mul
  dom_mul_dom := ModalQuantale.dom_locality
  dom_le_one := ModalPrequantale.dom_le_one
  dom_sSup := ModalPrequantale.dom_sSup

/-- Every modal quantale is a codomain quantale. -/
instance ModalQuantale.toCodomainQuantale {Q : Type u} [CompleteLattice Q] [ModalQuantale Q] :
    CodomainQuantale Q where
  cod := ModalPrequantale.cod
  le_mul_cod := ModalPrequantale.le_mul_cod
  cod_cod_mul := ModalQuantale.cod_locality
  cod_le_one := ModalPrequantale.cod_le_one
  cod_sSup := ModalPrequantale.cod_sSup

/-- Set of domain elements `Q_dom = {a : Q | dom(a) = a}`. -/
def domElements (Q : Type u) [CompleteLattice Q] [ModalPrequantale Q] : Set Q :=
  {a : Q | ModalPrequantale.dom a = a}

lemma domElements_def (Q : Type u) [CompleteLattice Q] [ModalPrequantale Q] :
    domElements Q = {a : Q | ModalPrequantale.dom a = a} := by rfl

@[simp, grind =]
lemma mem_domElements_iff {Q : Type u} [CompleteLattice Q] [ModalPrequantale Q] {a : Q} :
    a ∈ domElements Q ↔ ModalPrequantale.dom a = a := by rfl

/-- Set of codomain elements `Q_cod = {a : Q | cod(a) = a}`. -/
def codElements (Q : Type u) [CompleteLattice Q] [ModalPrequantale Q] : Set Q :=
  {a : Q | ModalPrequantale.cod a = a}

lemma codElements_def (Q : Type u) [CompleteLattice Q] [ModalPrequantale Q] :
    codElements Q = {a : Q | ModalPrequantale.cod a = a} := by rfl

@[simp, grind =]
lemma mem_codElements_iff {Q : Type u} [CompleteLattice Q] [ModalPrequantale Q] {a : Q} :
    a ∈ codElements Q ↔ ModalPrequantale.cod a = a := by rfl

/-! ### 4. Domain Semirings and Modal Semirings -/

/-- A domain semiring `(S, +, ·, 0, 1, dom)` in the sense of Desharnais and Struth: a semiring
equipped with `dom : S → S` satisfying the domain axioms with respect to `x ≤ y ↔ x + y = y`. -/
class DomainSemiring (S : Type u) extends Semiring S where
  /-- Domain operator `dom : S → S`. -/
  dom : S → S
  /-- Domain absorption `a + dom(a) * a = dom(a) * a` (i.e. `a ≤ dom(a) * a`). -/
  add_dom_mul : ∀ a : S, a + dom a * a = dom a * a
  /-- Domain locality `dom(a * dom(b)) = dom(a * b)`. -/
  dom_mul_dom : ∀ a b : S, dom (a * dom b) = dom (a * b)
  /-- Domain subidentity `dom(a) + 1 = 1` (i.e. `dom(a) ≤ 1`). -/
  dom_add_one : ∀ a : S, dom a + 1 = 1
  /-- Domain strictness `dom(0) = 0`. -/
  dom_zero : dom 0 = 0
  /-- Finite additivity `dom(a + b) = dom(a) + dom(b)`. -/
  dom_add : ∀ a b : S, dom (a + b) = dom a + dom b

/-- A codomain semiring `(S, +, ·, 0, 1, cod)`: the multiplicative opposite of a domain semiring. -/
class CodomainSemiring (S : Type u) extends Semiring S where
  /-- Codomain operator `cod : S → S`. -/
  cod : S → S
  /-- Codomain absorption `a + a * cod(a) = a * cod(a)`. -/
  add_mul_cod : ∀ a : S, a + a * cod a = a * cod a
  /-- Codomain locality `cod(cod(a) * b) = cod(a * b)`. -/
  cod_cod_mul : ∀ a b : S, cod (cod a * b) = cod (a * b)
  /-- Codomain subidentity `cod(a) + 1 = 1`. -/
  cod_add_one : ∀ a : S, cod a + 1 = 1
  /-- Codomain strictness `cod(0) = 0`. -/
  cod_zero : cod 0 = 0
  /-- Finite additivity `cod(a + b) = cod(a) + cod(b)`. -/
  cod_add : ∀ a b : S, cod (a + b) = cod a + cod b

/-- A modal semiring `(S, +, ·, 0, 1, dom, cod)`: a domain and codomain semiring with compatible
`dom` and `cod` operators. -/
class ModalSemiring (S : Type u) extends DomainSemiring S, CodomainSemiring S where
  /-- Compatibility `dom(cod(a)) = cod(a)`. -/
  dom_cod : ∀ a : S, dom (cod a) = cod a
  /-- Compatibility `cod(dom(a)) = dom(a)`. -/
  cod_dom : ∀ a : S, cod (dom a) = dom a

end Papers.arxiv_2105_00188
