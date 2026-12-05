module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junche Yu, Dexue Zhang, "Continuous
   [0,1]-lattices and injective [0,1]-approach spaces", arXiv:2102.02939,
   https://arxiv.org/abs/2102.02939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Order.Category.Preord
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Quantale-Valued Orders, Weights, and Completeness

This module formalizes quantale-valued orders (`Q`-orders), residuation helpers including
`mul_le_iff_le_rightMulResiduation` and `one_le_rightMulResiduation_iff`, enriched adjunctions,
weights, the enriched Yoneda lemma, weighted suprema, complete `Q`-lattices, the presheaf
adjunction between `Q`-ordered sets and complete `Q`-lattices, closure of complete `Q`-lattices
under retracts, and tensors, cotensors, and completeness criteria over an arbitrary commutative
unital quantale `Q`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory
open scoped Quantale

universe u v w

/-! ### Residuation in a commutative unital quantale -/

section QuantaleHelpers

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The implication (residuation) operator `p → r` in a commutative quantale `Q`. -/
def qImp (p r : Q) : Q := p ⇨ᵣ r

omit [IsQuantale Q] in
theorem qImp_def (p r : Q) : qImp p r = p ⇨ᵣ r := by rfl

omit [IsQuantale Q] in
@[simp, grind =] theorem qImp_apply (p r : Q) : qImp p r = p ⇨ᵣ r := by rfl

theorem mul_le_iff_le_rightMulResiduation {p q r : Q} : p * q ≤ r ↔ q ≤ p ⇨ᵣ r :=
  Quantale.rightMulResiduation_le_iff_mul_le.symm

private theorem le_rightMulResiduation_iff_mul_le {p q r : Q} : q ≤ p ⇨ᵣ r ↔ p * q ≤ r :=
  Quantale.rightMulResiduation_le_iff_mul_le

private theorem mul_rightMulResiduation_le (p r : Q) : p * (p ⇨ᵣ r) ≤ r :=
  Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl

theorem one_rightMulResiduation (r : Q) : (1 : Q) ⇨ᵣ r = r :=
  le_antisymm (by simpa using mul_rightMulResiduation_le (1 : Q) r)
    (by rw [le_rightMulResiduation_iff_mul_le, one_mul])

theorem one_le_rightMulResiduation_iff {x y : Q} : (1 : Q) ≤ x ⇨ᵣ y ↔ x ≤ y := by
  rw [le_rightMulResiduation_iff_mul_le, mul_one]

theorem rightMulResiduation_self_ge_one (x : Q) : (1 : Q) ≤ x ⇨ᵣ x :=
  one_le_rightMulResiduation_iff.mpr le_rfl

private theorem rightMulResiduation_mono_right {p r₁ r₂ : Q} (h : r₁ ≤ r₂) :
    p ⇨ᵣ r₁ ≤ p ⇨ᵣ r₂ :=
  le_rightMulResiduation_iff_mul_le.mpr ((mul_rightMulResiduation_le p r₁).trans h)

private theorem rightMulResiduation_anti_left {p₁ p₂ r : Q} (h : p₁ ≤ p₂) :
    p₂ ⇨ᵣ r ≤ p₁ ⇨ᵣ r := by
  rw [le_rightMulResiduation_iff_mul_le]
  exact (mul_le_mul' h le_rfl).trans (mul_rightMulResiduation_le p₂ r)

theorem mul_rightMulResiduation (p q r : Q) : (p * q) ⇨ᵣ r = p ⇨ᵣ (q ⇨ᵣ r) := by
  apply le_antisymm
  · rw [le_rightMulResiduation_iff_mul_le, le_rightMulResiduation_iff_mul_le,
      ← mul_assoc, mul_comm q p]
    exact mul_rightMulResiduation_le (p * q) r
  · rw [le_rightMulResiduation_iff_mul_le, mul_comm p q, mul_assoc]
    exact (mul_le_mul' le_rfl (mul_rightMulResiduation_le p (q ⇨ᵣ r))).trans
      (mul_rightMulResiduation_le q r)

private theorem rightMulResiduation_swap (p q r : Q) : p ⇨ᵣ (q ⇨ᵣ r) = q ⇨ᵣ (p ⇨ᵣ r) := by
  rw [← mul_rightMulResiduation, mul_comm, mul_rightMulResiduation]

theorem rightMulResiduation_trans (x y z : Q) : (y ⇨ᵣ z) * (x ⇨ᵣ y) ≤ x ⇨ᵣ z := by
  rw [le_rightMulResiduation_iff_mul_le, mul_left_comm x (y ⇨ᵣ z) (x ⇨ᵣ y)]
  exact ((mul_le_mul' le_rfl (mul_rightMulResiduation_le x y)).trans_eq (mul_comm _ _)).trans
    (mul_rightMulResiduation_le y z)

private theorem iSup_mul_distrib_sort {ι : Sort*} (f : ι → Q) (x : Q) :
    (⨆ i, f i) * x = ⨆ i, f i * x := by
  apply le_antisymm
  · rw [iSup, IsQuantale.sSup_mul_distrib]
    exact iSup₂_le fun y hy ↦ by rcases hy with ⟨i, rfl⟩; exact le_iSup (fun j ↦ f j * x) i
  · exact iSup_le fun i ↦ mul_le_mul' (le_iSup f i) le_rfl

theorem rightMulResiduation_iInf {ι : Sort*} (p : Q) (f : ι → Q) :
    p ⇨ᵣ (⨅ i, f i) = ⨅ i, p ⇨ᵣ f i :=
  le_antisymm (le_iInf fun i ↦ rightMulResiduation_mono_right (iInf_le f i))
    (le_rightMulResiduation_iff_mul_le.mpr <|
      le_iInf fun i ↦ le_rightMulResiduation_iff_mul_le.mp (iInf_le (fun i ↦ p ⇨ᵣ f i) i))

theorem iSup_rightMulResiduation {ι : Sort*} (f : ι → Q) (r : Q) :
    (⨆ i, f i) ⇨ᵣ r = ⨅ i, f i ⇨ᵣ r := by
  refine le_antisymm (le_iInf fun i ↦ rightMulResiduation_anti_left (le_iSup f i)) ?_
  rw [le_rightMulResiduation_iff_mul_le, iSup_mul_distrib_sort]
  exact iSup_le fun i ↦ le_rightMulResiduation_iff_mul_le.mp (iInf_le (fun i ↦ f i ⇨ᵣ r) i)

end QuantaleHelpers

/-! ### Quantale-valued orders, underlying preorders, and separation -/

/-- A `Q`-valued order (`Q`-category) on a type `X`. -/
@[ext]
structure QOrder (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] (X : Type v) where
  /-- The enriched hom-value `X(x, y) ∈ Q`. -/
  hom : X → X → Q
  /-- Reflexivity: `k ≤ X(x, x)`. -/
  refl_ge_one' : ∀ x : X, (1 : Q) ≤ hom x x
  /-- Transitivity: `X(y, z) & X(x, y) ≤ X(x, z)`. -/
  trans_mul_le' : ∀ x y z : X, hom y z * hom x y ≤ hom x z

/-- The category `Q-Ord` of `Q`-ordered sets and `Q`-order-preserving maps. -/
structure QOrdCat (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] :
    Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- The `Q`-order structure on `carrier`. -/
  str : QOrder Q carrier

section QOrderBasic

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

instance instCoeFunQOrder : CoeFun (QOrder Q X) (fun _ ↦ X → X → Q) := ⟨QOrder.hom⟩

@[simp] theorem QOrder.mk_apply (hom : X → X → Q) (h₁ : ∀ x, (1 : Q) ≤ hom x x)
    (h₂ : ∀ x y z, hom y z * hom x y ≤ hom x z) (x y : X) :
    (QOrder.mk hom h₁ h₂ : QOrder Q X) x y = hom x y := by rfl

theorem QOrder.refl_ge_one (α : QOrder Q X) (x : X) : (1 : Q) ≤ α x x := α.refl_ge_one' x

theorem QOrder.trans_mul_le (α : QOrder Q X) (x y z : X) : α y z * α x y ≤ α x z :=
  α.trans_mul_le' x y z

/-- The opposite `Q`-order `αᵒᵖ(x, y) = α(y, x)`. -/
def QOrder.op (α : QOrder Q X) : QOrder Q X where
  hom x y := α y x
  refl_ge_one' := α.refl_ge_one
  trans_mul_le' x y z := (mul_comm (α z y) (α y x)).trans_le (α.trans_mul_le z y x)

theorem QOrder.op_def (α : QOrder Q X) :
    α.op = ⟨fun x y ↦ α y x, α.refl_ge_one, fun x y z ↦
      (mul_comm (α z y) (α y x)).trans_le (α.trans_mul_le z y x)⟩ := by rfl

@[simp, grind =] theorem QOrder.op_apply (α : QOrder Q X) (x y : X) : α.op x y = α y x := by rfl
@[simp, grind =] theorem QOrder.op_op (α : QOrder Q X) : α.op.op = α := by ext; simp

/-- A map `f : X → Y` preserves `Q`-order if `αX x y ≤ αY (f x) (f y)` for all `x, y`. -/
def IsQOrderPreserving (αX : QOrder Q X) (αY : QOrder Q Y) (f : X → Y) : Prop :=
  ∀ x y : X, αX x y ≤ αY (f x) (f y)

theorem isQOrderPreserving_def (αX : QOrder Q X) (αY : QOrder Q Y) (f : X → Y) :
    IsQOrderPreserving αX αY f = ∀ x y : X, αX x y ≤ αY (f x) (f y) := by rfl

@[grind =] theorem isQOrderPreserving_iff {αX : QOrder Q X} {αY : QOrder Q Y} {f : X → Y} :
    IsQOrderPreserving αX αY f ↔ ∀ x y : X, αX x y ≤ αY (f x) (f y) := by rfl

theorem IsQOrderPreserving.id (α : QOrder Q X) : IsQOrderPreserving α α _root_.id :=
  fun _ _ ↦ le_rfl

theorem IsQOrderPreserving.comp {Z : Type*} {αX : QOrder Q X} {αY : QOrder Q Y}
    {αZ : QOrder Q Z} {g : Y → Z} {f : X → Y}
    (hg : IsQOrderPreserving αY αZ g) (hf : IsQOrderPreserving αX αY f) :
    IsQOrderPreserving αX αZ (g ∘ f) :=
  fun x y ↦ (hf x y).trans (hg (f x) (f y))

@[simp] theorem isQOrderPreserving_op_iff {αX : QOrder Q X} {αY : QOrder Q Y} {f : X → Y} :
    IsQOrderPreserving αX.op αY.op f ↔ IsQOrderPreserving αX αY f :=
  ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Bundled `Q`-order-preserving morphism between `Q`-ordered sets. -/
@[ext]
structure QOrderHom (αX : QOrder Q X) (αY : QOrder Q Y) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- `Q`-order preservation property. -/
  map_rel' : IsQOrderPreserving αX αY toFun

instance instCoeFunQOrderHom {αX : QOrder Q X} {αY : QOrder Q Y} :
    CoeFun (QOrderHom αX αY) (fun _ ↦ X → Y) := ⟨QOrderHom.toFun⟩

@[simp] theorem QOrderHom.mk_apply {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (x : X) :
    (QOrderHom.mk f hf : QOrderHom αX αY) x = f x := by rfl

theorem QOrderHom.map_rel {αX : QOrder Q X} {αY : QOrder Q Y} (f : QOrderHom αX αY) :
    IsQOrderPreserving αX αY f := f.map_rel'

/-- Identity `Q`-order-preserving morphism. -/
def QOrderHom.id (α : QOrder Q X) : QOrderHom α α := ⟨_root_.id, IsQOrderPreserving.id α⟩

@[simp, grind =] theorem QOrderHom.id_apply (α : QOrder Q X) (x : X) : QOrderHom.id α x = x := by
  rfl

/-- Composition of `Q`-order-preserving morphisms. -/
def QOrderHom.comp {Z : Type*} {αX : QOrder Q X} {αY : QOrder Q Y} {αZ : QOrder Q Z}
    (g : QOrderHom αY αZ) (f : QOrderHom αX αY) : QOrderHom αX αZ :=
  ⟨g ∘ f, g.map_rel.comp f.map_rel⟩

@[simp, grind =] theorem QOrderHom.comp_apply {Z : Type*} {αX : QOrder Q X} {αY : QOrder Q Y}
    {αZ : QOrder Q Z} (g : QOrderHom αY αZ) (f : QOrderHom αX αY) (x : X) :
    (g.comp f) x = g (f x) := by rfl

instance instCoeSortQOrdCat : CoeSort (QOrdCat.{u, v} Q) (Type v) := ⟨QOrdCat.carrier⟩

/-- Bundle a `Q`-order on `X` as an object of `QOrdCat Q`. -/
@[expose] def QOrdCat.of (α : QOrder Q X) : QOrdCat.{u, v} Q := ⟨X, α⟩

@[simp] theorem QOrdCat.coe_of (α : QOrder Q X) : (QOrdCat.of α : Type v) = X := by rfl
@[simp] theorem QOrdCat.str_of (α : QOrder Q X) : (QOrdCat.of α).str = α := by rfl

instance instCategoryQOrdCat : Category.{v} (QOrdCat.{u, v} Q) where
  Hom X Y := QOrderHom X.str Y.str
  id X := QOrderHom.id X.str
  comp f g := g.comp f

@[simp] theorem QOrdCat.id_toFun (X : QOrdCat.{u, v} Q) (x : X) :
    (𝟙 X : X ⟶ X).toFun x = x := by rfl

@[simp] theorem QOrdCat.comp_toFun {X Y Z : QOrdCat.{u, v} Q} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := by rfl

@[ext] theorem QOrdCat.hom_ext {X Y : QOrdCat.{u, v} Q} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFun x = g.toFun x) : f = g := QOrderHom.ext (funext h)

/-- The underlying preorder relation `x ≤₀ y ↔ 1 ≤ α x y` of a `Q`-order. -/
def QOrder.le₀ (α : QOrder Q X) (x y : X) : Prop := (1 : Q) ≤ α x y

theorem QOrder.le₀_def (α : QOrder Q X) (x y : X) : α.le₀ x y = ((1 : Q) ≤ α x y) := by rfl

@[simp, grind =] theorem QOrder.le₀_iff {α : QOrder Q X} {x y : X} :
    α.le₀ x y ↔ (1 : Q) ≤ α x y := by rfl

/-- Two elements `x, y` of a `Q`-ordered set are isomorphic if `1 ≤ α x y ⊓ α y x`. -/
def QOrder.IsIsomorphic (α : QOrder Q X) (x y : X) : Prop := (1 : Q) ≤ α x y ⊓ α y x

theorem QOrder.isIsomorphic_def (α : QOrder Q X) (x y : X) :
    α.IsIsomorphic x y = ((1 : Q) ≤ α x y ⊓ α y x) := by rfl

@[simp, grind =] theorem QOrder.isIsomorphic_iff {α : QOrder Q X} {x y : X} :
    α.IsIsomorphic x y ↔ (1 : Q) ≤ α x y ∧ (1 : Q) ≤ α y x := le_inf_iff

/-- Type tag equipping `X` with the underlying classical preorder `X₀` of a `Q`-order `α`. -/
@[ext]
structure UnderlyingOrder (α : QOrder Q X) : Type v where
  /-- Wrap an element of `X` in `UnderlyingOrder α`. -/
  ofVal ::
  /-- Underlying element of `X`. -/
  val : X

@[simp] theorem UnderlyingOrder.val_ofVal (α : QOrder Q X) (x : X) :
    (UnderlyingOrder.ofVal (α := α) x).val = x := by rfl

@[simp] theorem UnderlyingOrder.ofVal_val (α : QOrder Q X) (x : UnderlyingOrder α) :
    UnderlyingOrder.ofVal x.val = x := by rfl

instance instPreorderUnderlyingOrder (α : QOrder Q X) : Preorder (UnderlyingOrder α) where
  le x y := (1 : Q) ≤ α x.val y.val
  le_refl x := α.refl_ge_one x.val
  le_trans x y z hxy hyz :=
    (mul_one (1 : Q)).symm.trans_le
      ((mul_le_mul' hyz hxy).trans (α.trans_mul_le x.val y.val z.val))

@[simp, grind =] theorem UnderlyingOrder.le_iff {α : QOrder Q X} {x y : UnderlyingOrder α} :
    x ≤ y ↔ (1 : Q) ≤ α x.val y.val := by rfl

@[grind =] theorem UnderlyingOrder.ofVal_le_ofVal {α : QOrder Q X} {x y : X} :
    UnderlyingOrder.ofVal (α := α) x ≤ UnderlyingOrder.ofVal y ↔ (1 : Q) ≤ α x y := by rfl

/-- A `Q`-order-preserving map induces an order-preserving map on underlying preorders. -/
def UnderlyingOrder.mapOrderHom {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) : UnderlyingOrder αX →o UnderlyingOrder αY where
  toFun x := ⟨f x.val⟩
  monotone' x y hxy :=
    UnderlyingOrder.le_iff.mpr ((UnderlyingOrder.le_iff.mp hxy).trans (hf x.val y.val))

@[simp, grind =] theorem UnderlyingOrder.mapOrderHom_apply_val {αX : QOrder Q X}
    {αY : QOrder Q Y} (f : X → Y) (hf : IsQOrderPreserving αX αY f) (x : UnderlyingOrder αX) :
    (UnderlyingOrder.mapOrderHom f hf x).val = f x.val := by rfl

/-- A `Q`-order is separated if isomorphic elements are equal. -/
def QOrder.IsSeparated (α : QOrder Q X) : Prop :=
  ∀ ⦃x y : X⦄, (1 : Q) ≤ α x y ⊓ α y x → x = y

theorem QOrder.isSeparated_def (α : QOrder Q X) :
    α.IsSeparated = ∀ ⦃x y : X⦄, (1 : Q) ≤ α x y ⊓ α y x → x = y := by rfl

theorem QOrder.isSeparated_iff {α : QOrder Q X} :
    α.IsSeparated ↔ ∀ ⦃x y : X⦄, (1 : Q) ≤ α x y → (1 : Q) ≤ α y x → x = y :=
  ⟨fun h _ _ hxy hyx ↦ h (le_inf hxy hyx), fun h _ _ hinf ↦ h (le_inf_iff.mp hinf).1
    (le_inf_iff.mp hinf).2⟩

@[simp] theorem QOrder.op_isSeparated_iff {α : QOrder Q X} : α.op.IsSeparated ↔ α.IsSeparated := by
  simp only [QOrder.isSeparated_iff, QOrder.op_apply]
  exact ⟨fun h x y hxy hyx ↦ h hyx hxy, fun h x y hyx hxy ↦ h hxy hyx⟩

theorem QOrder.isSeparated_iff_antisymm (α : QOrder Q X) :
    α.IsSeparated ↔ ∀ x y : UnderlyingOrder α, x ≤ y → y ≤ x → x = y := by
  rw [QOrder.isSeparated_iff]
  exact ⟨fun h x y hxy hyx ↦ UnderlyingOrder.ext (h hxy hyx),
    fun h x y hxy hyx ↦ congrArg UnderlyingOrder.val (h ⟨x⟩ ⟨y⟩ hxy hyx)⟩

/-- Equip `UnderlyingOrder α` with its `PartialOrder` when `α` is separated. -/
@[instance_reducible]
def UnderlyingOrder.partialOrderOfIsSeparated {α : QOrder Q X} (h : α.IsSeparated) :
    PartialOrder (UnderlyingOrder α) :=
  { instPreorderUnderlyingOrder α with
    le_antisymm := (QOrder.isSeparated_iff_antisymm α).mp h }

/-- Indexed product `∏ i, X i` of a family of `Q`-ordered sets. -/
def piQOrder {I : Type w} {X : I → Type v} (α : ∀ i : I, QOrder Q (X i)) :
    QOrder Q (∀ i : I, X i) where
  hom x y := ⨅ i : I, α i (x i) (y i)
  refl_ge_one' x := le_iInf fun i ↦ (α i).refl_ge_one (x i)
  trans_mul_le' x y z := le_iInf fun i ↦
    (mul_le_mul' (iInf_le _ i) (iInf_le _ i)).trans ((α i).trans_mul_le (x i) (y i) (z i))

theorem piQOrder_def {I : Type w} {X : I → Type v} (α : ∀ i : I, QOrder Q (X i)) :
    piQOrder α = ⟨fun x y ↦ ⨅ i : I, α i (x i) (y i),
      fun x ↦ le_iInf fun i ↦ (α i).refl_ge_one (x i),
      fun x y z ↦ le_iInf fun i ↦
        (mul_le_mul' (iInf_le _ i) (iInf_le _ i)).trans
          ((α i).trans_mul_le (x i) (y i) (z i))⟩ := by rfl

@[simp, grind =] theorem piQOrder_apply {I : Type w} {X : I → Type v}
    (α : ∀ i : I, QOrder Q (X i)) (x y : ∀ i, X i) :
    piQOrder α x y = ⨅ i : I, α i (x i) (y i) := by rfl

theorem piQOrder_isSeparated {I : Type w} {X : I → Type v} {α : ∀ i : I, QOrder Q (X i)}
    (h : ∀ i : I, (α i).IsSeparated) : (piQOrder α).IsSeparated := by
  rw [QOrder.isSeparated_iff]
  intro x y h₁ h₂
  funext i
  exact (QOrder.isSeparated_iff.mp (h i)) ((le_iInf_iff.mp h₁) i) ((le_iInf_iff.mp h₂) i)

end QOrderBasic

/-! ### Standard examples and the underlying-order adjunction -/

section ExamplesAndFunctors

variable (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The canonical left `Q`-order `α_L(x, y) = x ⇨ᵣ y` on `Q`. -/
def alphaL : QOrder Q Q where
  hom x y := x ⇨ᵣ y
  refl_ge_one' := rightMulResiduation_self_ge_one
  trans_mul_le' := rightMulResiduation_trans

theorem alphaL_def :
    alphaL Q = ⟨fun x y ↦ x ⇨ᵣ y, rightMulResiduation_self_ge_one, rightMulResiduation_trans⟩ := by
  rfl

@[simp, grind =] theorem alphaL_apply (x y : Q) : alphaL Q x y = x ⇨ᵣ y := by rfl

theorem alphaL_isSeparated : (alphaL Q).IsSeparated := by
  rw [QOrder.isSeparated_iff]
  exact fun _ _ hxy hyx ↦ le_antisymm (one_le_rightMulResiduation_iff.mp hxy)
    (one_le_rightMulResiduation_iff.mp hyx)

/-- The canonical right `Q`-order `α_R(x, y) = y ⇨ᵣ x` on `Q`, opposite to `α_L`. -/
def alphaR : QOrder Q Q := (alphaL Q).op

theorem alphaR_def : alphaR Q = (alphaL Q).op := by rfl
@[simp, grind =] theorem alphaR_apply (x y : Q) : alphaR Q x y = y ⇨ᵣ x := by rfl
@[simp] theorem alphaL_op : (alphaL Q).op = alphaR Q := by rfl
@[simp] theorem alphaR_op : (alphaR Q).op = alphaL Q := by ext; simp

theorem alphaR_isSeparated : (alphaR Q).IsSeparated :=
  QOrder.op_isSeparated_iff.mpr (alphaL_isSeparated Q)

/-- The underlying order of `(Q, α_L)` is order-isomorphic to `Q`. -/
def underlyingAlphaLIso : UnderlyingOrder (alphaL Q) ≃o Q where
  toFun x := x.val
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [one_le_rightMulResiduation_iff]

@[simp, grind =] theorem underlyingAlphaLIso_apply (x : UnderlyingOrder (alphaL Q)) :
    underlyingAlphaLIso Q x = x.val := by rfl

@[simp, grind =] theorem underlyingAlphaLIso_symm_apply (q : Q) :
    (underlyingAlphaLIso Q).symm q = ⟨q⟩ := by rfl

/-- The underlying order of `(Q, α_R)` is order-isomorphic to the order dual `Qᵒᵈ`. -/
def underlyingAlphaRIso : UnderlyingOrder (alphaR Q) ≃o Qᵒᵈ where
  toFun x := OrderDual.toDual x.val
  invFun q := ⟨OrderDual.ofDual q⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦ by
    change OrderDual.toDual a.val ≤ OrderDual.toDual b.val ↔ (1 : Q) ≤ alphaR Q a.val b.val
    rw [OrderDual.toDual_le_toDual, alphaR_apply, one_le_rightMulResiduation_iff]

@[simp, grind =] theorem underlyingAlphaRIso_apply (x : UnderlyingOrder (alphaR Q)) :
    underlyingAlphaRIso Q x = OrderDual.toDual x.val := by rfl

@[simp, grind =] theorem underlyingAlphaRIso_symm_apply (q : Qᵒᵈ) :
    (underlyingAlphaRIso Q).symm q = ⟨OrderDual.ofDual q⟩ := by rfl

/-- The fuzzy inclusion `Q`-order `sub_X(φ, ψ) = ⨅ x, φ x ⇨ᵣ ψ x` on `X → Q`. -/
def subOrder (X : Type v) : QOrder Q (X → Q) := piQOrder (fun _ : X ↦ alphaL Q)

theorem subOrder_def (X : Type v) : subOrder Q X = piQOrder (fun _ : X ↦ alphaL Q) := by rfl

@[simp, grind =] theorem subOrder_apply (X : Type v) (φ ψ : X → Q) :
    subOrder Q X φ ψ = ⨅ x : X, φ x ⇨ᵣ ψ x := by rfl

theorem subOrder_eq_piQOrder (X : Type v) : subOrder Q X = piQOrder (fun _ : X ↦ alphaL Q) := by
  rfl

theorem subOrder_isSeparated (X : Type v) : (subOrder Q X).IsSeparated :=
  piQOrder_isSeparated (fun _ ↦ alphaL_isSeparated Q)

theorem subOrder_unique_apply (X : Type v) [Unique X] (φ ψ : X → Q) :
    subOrder Q X φ ψ = alphaL Q (φ default) (ψ default) := by
  rw [subOrder_apply, alphaL_apply]
  exact le_antisymm (iInf_le _ default) (le_iInf fun x ↦ by rw [Unique.eq_default x])

/-- The underlying-order functor `ι : Q-Ord ⥤ Preord`. -/
def iotaFunctor : QOrdCat.{u, v} Q ⥤ Preord.{v} where
  obj X := Preord.of (UnderlyingOrder X.str)
  map f := Preord.ofHom (UnderlyingOrder.mapOrderHom f.toFun f.map_rel)
  map_id _ := Preord.ext fun _ ↦ rfl
  map_comp _ _ := Preord.ext fun _ ↦ rfl

/-- The free `Q`-order `ω(≤)` induced by a classical preorder on `P`. -/
noncomputable def omegaQOrder (P : Type v) [Preorder P] : QOrder Q P := by
  classical
  exact
    { hom := fun x y ↦ if x ≤ y then (1 : Q) else ⊥
      refl_ge_one' := fun _ ↦ by simp
      trans_mul_le' := fun x y z ↦ by
        split_ifs with h₁ h₂ h₃
        · simp
        · exact absurd (h₂.trans h₁) h₃
        all_goals simp }

@[simp] theorem omegaQOrder_apply_of_le {P : Type v} [Preorder P] {x y : P} (h : x ≤ y) :
    omegaQOrder Q P x y = (1 : Q) := by
  classical
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

@[simp] theorem omegaQOrder_apply_of_not_le {P : Type v} [Preorder P] {x y : P} (h : ¬ x ≤ y) :
    omegaQOrder Q P x y = ⊥ := by
  classical
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

theorem isQOrderPreserving_omegaQOrder_iff {P : Type v} [Preorder P] {Y : Type w}
    {αY : QOrder Q Y} {f : P → Y} :
    IsQOrderPreserving (omegaQOrder Q P) αY f ↔
      ∀ x y : P, x ≤ y → (1 : Q) ≤ αY (f x) (f y) := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf x y ↦ ?_⟩
  · simpa [omegaQOrder_apply_of_le Q hxy] using hf x y
  · by_cases hxy : x ≤ y
    · simpa [omegaQOrder_apply_of_le Q hxy] using hf x y hxy
    · simp [omegaQOrder_apply_of_not_le Q hxy]

/-- The free `Q`-order functor `ω : Preord ⥤ Q-Ord`, left adjoint to `ι`. -/
noncomputable def omegaFunctor : Preord.{v} ⥤ QOrdCat.{u, v} Q where
  obj P := ⟨P, omegaQOrder Q P⟩
  map f :=
    { toFun := f
      map_rel' := (isQOrderPreserving_omegaQOrder_iff Q).mpr fun _ _ hxy ↦ by
        rw [omegaQOrder_apply_of_le Q (f.hom.monotone hxy)] }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The adjunction `ω ⊣ ι` between classical preorders and `Q`-ordered sets. -/
noncomputable def omegaIotaAdjunction : omegaFunctor.{u, v} Q ⊣ iotaFunctor.{u, v} Q := by
  exact Adjunction.mkOfHomEquiv
    { homEquiv := fun P Y ↦
        { toFun := fun (f : QOrderHom (omegaQOrder Q P) Y.str) ↦
            Preord.ofHom (X := P) (Y := UnderlyingOrder Y.str)
              { toFun := fun x : P ↦ UnderlyingOrder.ofVal (α := Y.str) (f.toFun x)
                monotone' := (isQOrderPreserving_omegaQOrder_iff Q).mp f.map_rel }
          invFun := fun (g : P ⟶ Preord.of (UnderlyingOrder Y.str)) ↦
            ({ toFun := fun x : P ↦ (g.hom x).val
               map_rel' := (isQOrderPreserving_omegaQOrder_iff Q).mpr fun _ _ hxy ↦
                 UnderlyingOrder.le_iff.mp (g.hom.monotone hxy) } :
              QOrderHom (omegaQOrder Q P) Y.str)
          left_inv := fun _ ↦ QOrderHom.ext rfl
          right_inv := fun _ ↦ Preord.ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ QOrderHom.ext rfl
      homEquiv_naturality_right := fun _ _ ↦ Preord.ext fun _ ↦ rfl }

end ExamplesAndFunctors

/-! ### Enriched adjunctions -/

section EnrichedAdjunctions

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

/-- Enriched adjunction `f ⊣ g` between maps on `Q`-ordered sets: `αY (f x) y = αX x (g y)`. -/
def IsQAdjunction (αX : QOrder Q X) (αY : QOrder Q Y) (f : X → Y) (g : Y → X) : Prop :=
  ∀ x y, αY (f x) y = αX x (g y)

theorem isQAdjunction_def (αX : QOrder Q X) (αY : QOrder Q Y) (f : X → Y) (g : Y → X) :
    IsQAdjunction αX αY f g = ∀ x y, αY (f x) y = αX x (g y) := by rfl

@[grind =] theorem isQAdjunction_iff_eq {αX : QOrder Q X} {αY : QOrder Q Y} {f : X → Y}
    {g : Y → X} : IsQAdjunction αX αY f g ↔ ∀ x y, αY (f x) y = αX x (g y) := by rfl

@[simp] theorem isQAdjunction_op_iff {αX : QOrder Q X} {αY : QOrder Q Y} {f : X → Y} {g : Y → X} :
    IsQAdjunction αY.op αX.op g f ↔ IsQAdjunction αX αY f g :=
  ⟨fun h x y ↦ (h y x).symm, fun h y x ↦ (h x y).symm⟩

theorem IsQAdjunction.id (α : QOrder Q X) : IsQAdjunction α α _root_.id _root_.id :=
  fun _ _ ↦ rfl

theorem IsQAdjunction.comp {Z : Type*} {αX : QOrder Q X} {αY : QOrder Q Y} {αZ : QOrder Q Z}
    {f : X → Y} {g : Y → X} {f' : Y → Z} {g' : Z → Y}
    (h₁ : IsQAdjunction αX αY f g) (h₂ : IsQAdjunction αY αZ f' g') :
    IsQAdjunction αX αZ (f' ∘ f) (g ∘ g') :=
  fun x z ↦ (h₂ (f x) z).trans (h₁ x (g' z))

/-- Characterization of enriched adjunctions in terms of `Q`-order preservation and underlying
Galois connections. -/
theorem isQAdjunction_iff {αX : QOrder Q X} {αY : QOrder Q Y} {f : X → Y} {g : Y → X} :
    IsQAdjunction αX αY f g ↔
      IsQOrderPreserving αX αY f ∧ IsQOrderPreserving αY αX g ∧
        ∀ x y, (1 : Q) ≤ αY (f x) y ↔ (1 : Q) ≤ αX x (g y) := by
  constructor
  · intro h
    refine ⟨fun x₁ x₂ ↦ ?_, fun y₁ y₂ ↦ ?_, fun x y ↦ by rw [h x y]⟩
    · have hunit : (1 : Q) ≤ αX x₂ (g (f x₂)) := (h x₂ (f x₂)) ▸ αY.refl_ge_one (f x₂)
      rw [h x₁ (f x₂)]
      exact (one_mul (αX x₁ x₂)).symm.trans_le
        ((mul_le_mul' hunit le_rfl).trans (αX.trans_mul_le x₁ x₂ (g (f x₂))))
    · have hcounit : (1 : Q) ≤ αY (f (g y₁)) y₁ := (h (g y₁) y₁).symm ▸ αX.refl_ge_one (g y₁)
      rw [← h (g y₁) y₂]
      exact (mul_one (αY y₁ y₂)).symm.trans_le
        ((mul_le_mul' le_rfl hcounit).trans (αY.trans_mul_le (f (g y₁)) y₁ y₂))
  · rintro ⟨hf, hg, hgc⟩ x y
    apply le_antisymm
    · have hunit : (1 : Q) ≤ αX x (g (f x)) := (hgc x (f x)).mp (αY.refl_ge_one (f x))
      exact (mul_one (αY (f x) y)).symm.trans_le
        ((mul_le_mul' (hg (f x) y) hunit).trans (αX.trans_mul_le x (g (f x)) (g y)))
    · have hcounit : (1 : Q) ≤ αY (f (g y)) y := (hgc (g y) y).mpr (αX.refl_ge_one (g y))
      exact (one_mul (αX x (g y))).symm.trans_le
        ((mul_le_mul' hcounit (hf x (g y))).trans (αY.trans_mul_le (f x) (f (g y)) y))

theorem IsQAdjunction.left_isQOrderPreserving {αX : QOrder Q X} {αY : QOrder Q Y}
    {f : X → Y} {g : Y → X} (h : IsQAdjunction αX αY f g) : IsQOrderPreserving αX αY f :=
  (isQAdjunction_iff.mp h).1

theorem IsQAdjunction.right_isQOrderPreserving {αX : QOrder Q X} {αY : QOrder Q Y}
    {f : X → Y} {g : Y → X} (h : IsQAdjunction αX αY f g) : IsQOrderPreserving αY αX g :=
  (isQAdjunction_iff.mp h).2.1

theorem IsQAdjunction.galoisConnection {αX : QOrder Q X} {αY : QOrder Q Y}
    {f : X → Y} {g : Y → X} (h : IsQAdjunction αX αY f g) :
    GaloisConnection
      (fun x : UnderlyingOrder αX ↦ UnderlyingOrder.ofVal (α := αY) (f x.val))
      (fun y : UnderlyingOrder αY ↦ UnderlyingOrder.ofVal (α := αX) (g y.val)) :=
  fun x y ↦ (isQAdjunction_iff.mp h).2.2 x.val y.val

end EnrichedAdjunctions

/-! ### Weights, the Yoneda lemma, and weighted suprema -/

section WeightsAndYoneda

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

/-- A weight (lower fuzzy set) on a `Q`-ordered set `X` satisfies `φ y * α x y ≤ φ x`. -/
def IsWeight (α : QOrder Q X) (φ : X → Q) : Prop := ∀ x y : X, φ y * α x y ≤ φ x

theorem isWeight_def (α : QOrder Q X) (φ : X → Q) :
    IsWeight α φ = ∀ x y : X, φ y * α x y ≤ φ x := by rfl

@[simp, grind =] theorem isWeight_iff {α : QOrder Q X} {φ : X → Q} :
    IsWeight α φ ↔ ∀ x y : X, φ y * α x y ≤ φ x := by rfl

theorem isWeight_iff_isQOrderPreserving_alphaR {α : QOrder Q X} {φ : X → Q} :
    IsWeight α φ ↔ IsQOrderPreserving α (alphaR Q) φ := by
  simp only [isWeight_iff, isQOrderPreserving_iff, alphaR_apply,
    le_rightMulResiduation_iff_mul_le]

/-- Bundled weight (lower fuzzy set) of a `Q`-order `α`, forming the presheaf object `P X`. -/
@[ext]
structure Weight (α : QOrder Q X) : Type (max u v) where
  /-- Underlying membership map `X → Q`. -/
  toFun : X → Q
  /-- Weight action compatibility `φ y * α x y ≤ φ x`. -/
  isWeight' : IsWeight α toFun

instance instCoeFunWeight (α : QOrder Q X) : CoeFun (Weight α) (fun _ ↦ X → Q) := ⟨Weight.toFun⟩

@[simp] theorem Weight.mk_apply {α : QOrder Q X} (φ : X → Q) (hφ : IsWeight α φ) (x : X) :
    (Weight.mk φ hφ : Weight α) x = φ x := by rfl

theorem Weight.isWeight {α : QOrder Q X} (φ : Weight α) : IsWeight α φ := φ.isWeight'

theorem Weight.isQOrderPreserving_alphaR {α : QOrder Q X} (φ : Weight α) :
    IsQOrderPreserving α (alphaR Q) φ :=
  isWeight_iff_isQOrderPreserving_alphaR.mp φ.isWeight

/-- The fuzzy inclusion `Q`-order on `Weight α`. -/
def weightOrder (α : QOrder Q X) : QOrder Q (Weight α) where
  hom φ ψ := ⨅ x : X, φ x ⇨ᵣ ψ x
  refl_ge_one' φ := le_iInf fun x ↦ rightMulResiduation_self_ge_one (φ x)
  trans_mul_le' φ ψ χ := le_iInf fun x ↦
    (mul_le_mul' (iInf_le _ x) (iInf_le _ x)).trans (rightMulResiduation_trans (φ x) (ψ x) (χ x))

theorem weightOrder_def (α : QOrder Q X) :
    weightOrder α = ⟨fun φ ψ ↦ ⨅ x : X, φ x ⇨ᵣ ψ x,
      fun φ ↦ le_iInf fun x ↦ rightMulResiduation_self_ge_one (φ x),
      fun φ ψ χ ↦ le_iInf fun x ↦ (mul_le_mul' (iInf_le _ x) (iInf_le _ x)).trans
        (rightMulResiduation_trans (φ x) (ψ x) (χ x))⟩ := by rfl

@[grind =] theorem weightOrder_apply (α : QOrder Q X) (φ ψ : Weight α) :
    weightOrder α φ ψ = ⨅ x : X, φ x ⇨ᵣ ψ x := by rfl

theorem weightOrder_eq_subOrder (α : QOrder Q X) (φ ψ : Weight α) :
    weightOrder α φ ψ = subOrder Q X φ ψ := by rw [weightOrder_apply, subOrder_apply]

theorem weightOrder_isSeparated (α : QOrder Q X) : (weightOrder α).IsSeparated := by
  rw [QOrder.isSeparated_iff]
  intro φ ψ h₁ h₂
  rw [weightOrder_eq_subOrder] at h₁ h₂
  exact Weight.ext ((QOrder.isSeparated_iff.mp (subOrder_isSeparated Q X)) h₁ h₂)

/-- The representable weight `y_X(x) = α(-, x)` associated with `x : X`. -/
def yonedaWeight (α : QOrder Q X) (x : X) : Weight α :=
  ⟨fun z ↦ α z x, isWeight_iff.mpr fun z₁ z₂ ↦ α.trans_mul_le z₁ z₂ x⟩

theorem yonedaWeight_def (α : QOrder Q X) (x : X) :
    yonedaWeight α x = ⟨fun z ↦ α z x, isWeight_iff.mpr fun z₁ z₂ ↦ α.trans_mul_le z₁ z₂ x⟩ := by
  rfl

@[simp, grind =] theorem yonedaWeight_apply (α : QOrder Q X) (x z : X) :
    yonedaWeight α x z = α z x := by rfl

/-- The enriched Yoneda lemma for weights on a `Q`-ordered set. -/
@[simp, grind =] theorem weightOrder_yonedaWeight (α : QOrder Q X) (x : X) (φ : Weight α) :
    weightOrder α (yonedaWeight α x) φ = φ x := by
  rw [weightOrder_apply]
  apply le_antisymm
  · exact (iInf_le (fun z ↦ α z x ⇨ᵣ φ z) x).trans
      ((rightMulResiduation_anti_left (α.refl_ge_one x)).trans (one_rightMulResiduation (φ x)).le)
  · exact le_iInf fun z ↦ le_rightMulResiduation_iff_mul_le.mpr
      ((mul_comm (α z x) (φ x)).trans_le (isWeight_iff.mp φ.isWeight z x))

@[grind =] theorem weightOrder_yonedaWeight_yonedaWeight (α : QOrder Q X) (x y : X) :
    weightOrder α (yonedaWeight α x) (yonedaWeight α y) = α x y :=
  weightOrder_yonedaWeight α x (yonedaWeight α y)

theorem yonedaWeight_isQOrderPreserving (α : QOrder Q X) :
    IsQOrderPreserving α (weightOrder α) (yonedaWeight α) :=
  fun x y ↦ (weightOrder_yonedaWeight_yonedaWeight α x y).ge

theorem yonedaWeight_injective_of_isSeparated {α : QOrder Q X} (h : α.IsSeparated) :
    Function.Injective (yonedaWeight α) := fun x y hxy ↦
  QOrder.isSeparated_iff.mp h
    (by
      rw [← weightOrder_yonedaWeight_yonedaWeight α x y, hxy]
      exact (weightOrder α).refl_ge_one _)
    (by
      rw [← weightOrder_yonedaWeight_yonedaWeight α y x, hxy]
      exact (weightOrder α).refl_ge_one _)

/-- Forward weight map `f^→(φ)(y) = ⨆ x, φ x * αY y (f x)` induced by `f : X → Y`. -/
def weightMap {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (_hf : IsQOrderPreserving αX αY f) (φ : Weight αX) : Weight αY where
  toFun y := ⨆ x : X, φ x * αY y (f x)
  isWeight' := isWeight_iff.mpr fun y₁ y₂ ↦ by
    rw [iSup_mul_distrib_sort]
    refine iSup_le fun x ↦ ?_
    rw [mul_assoc]
    exact (mul_le_mul' le_rfl (αY.trans_mul_le y₁ y₂ (f x))).trans
      (le_iSup (fun x ↦ φ x * αY y₁ (f x)) x)

theorem weightMap_def {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (φ : Weight αX) (y : Y) :
    weightMap f hf φ y = ⨆ x : X, φ x * αY y (f x) := by rfl

@[simp, grind =] theorem weightMap_apply {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (φ : Weight αX) (y : Y) :
    weightMap f hf φ y = ⨆ x : X, φ x * αY y (f x) := by rfl

@[simp, grind =] theorem weightMap_yonedaWeight {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (x : X) :
    weightMap f hf (yonedaWeight αX x) = yonedaWeight αY (f x) := by
  ext y
  simp only [weightMap_apply, yonedaWeight_apply]
  refine le_antisymm (iSup_le fun z ↦ (mul_le_mul' (hf z x) le_rfl).trans
    (αY.trans_mul_le y (f z) (f x))) ?_
  exact (one_mul (αY y (f x))).symm.trans_le ((mul_le_mul' (αX.refl_ge_one x) le_rfl).trans
    (le_iSup (fun z ↦ αX z x * αY y (f z)) x))

@[simp] theorem weightMap_id {α : QOrder Q X} (φ : Weight α) :
    weightMap _root_.id (IsQOrderPreserving.id α) φ = φ := by
  ext y; simp only [weightMap_apply, id_eq]
  refine le_antisymm (iSup_le fun x ↦ isWeight_iff.mp φ.isWeight y x) ?_
  exact (mul_one (φ y)).symm.trans_le ((mul_le_mul' le_rfl (α.refl_ge_one y)).trans
    (le_iSup (fun x : X ↦ φ x * α y x) y))

theorem weightMap_comp {Z : Type*} {αX : QOrder Q X} {αY : QOrder Q Y} {αZ : QOrder Q Z}
    {f : X → Y} {g : Y → Z} (hf : IsQOrderPreserving αX αY f) (hg : IsQOrderPreserving αY αZ g)
    (φ : Weight αX) :
    weightMap (g ∘ f) (hg.comp hf) φ = weightMap g hg (weightMap f hf φ) := by
  ext z; simp only [weightMap_apply, Function.comp_apply]
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    calc φ x * αZ z (g (f x))
        = (φ x * 1) * αZ z (g (f x)) := by rw [mul_one]
      _ ≤ (φ x * αY (f x) (f x)) * αZ z (g (f x)) :=
          mul_le_mul' (mul_le_mul' le_rfl (αY.refl_ge_one (f x))) le_rfl
      _ ≤ (⨆ x', φ x' * αY (f x) (f x')) * αZ z (g (f x)) :=
          mul_le_mul' (le_iSup (fun x' ↦ φ x' * αY (f x) (f x')) x) le_rfl
      _ ≤ ⨆ y : Y, (⨆ x', φ x' * αY y (f x')) * αZ z (g y) :=
          le_iSup (fun y : Y ↦ (⨆ x', φ x' * αY y (f x')) * αZ z (g y)) (f x)
  · refine iSup_le fun y ↦ ?_
    rw [iSup_mul_distrib_sort]
    refine iSup_le fun x ↦ ?_
    rw [mul_assoc]
    exact (mul_le_mul' le_rfl ((mul_le_mul' (hg y (f x)) le_rfl).trans
      (αZ.trans_mul_le z (g y) (g (f x))))).trans
      (le_iSup (fun x' ↦ φ x' * αZ z (g (f x'))) x)

/-- Backward weight map `f^←(ψ)(x) = ψ (f x)` induced by a `Q`-order-preserving map `f`. -/
def weightPullback {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (ψ : Weight αY) : Weight αX :=
  ⟨fun x ↦ ψ (f x), isWeight_iff.mpr fun x₁ x₂ ↦
    (mul_le_mul' le_rfl (hf x₁ x₂)).trans (isWeight_iff.mp ψ.isWeight (f x₁) (f x₂))⟩

theorem weightPullback_def {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (ψ : Weight αY) (x : X) :
    weightPullback f hf ψ x = ψ (f x) := by rfl

@[simp, grind =] theorem weightPullback_apply {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (ψ : Weight αY) (x : X) :
    weightPullback f hf ψ x = ψ (f x) := by rfl

/-- The enriched adjunction `f^→ ⊣ f^←` between weight `Q`-orders induced by `f : X → Y`. -/
theorem weightMap_weightPullback_isQAdjunction {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) :
    IsQAdjunction (weightOrder αX) (weightOrder αY) (weightMap f hf) (weightPullback f hf) := by
  intro φ ψ
  simp only [weightOrder_apply, weightMap_apply, weightPullback_apply, iSup_rightMulResiduation,
    mul_rightMulResiduation]
  rw [iInf_comm]
  refine iInf_congr fun x ↦ ?_
  rw [← rightMulResiduation_iInf]
  exact congrArg (φ x ⇨ᵣ ·) (weightOrder_yonedaWeight αY (f x) ψ)

theorem weightMap_isQOrderPreserving {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) :
    IsQOrderPreserving (weightOrder αX) (weightOrder αY) (weightMap f hf) :=
  (weightMap_weightPullback_isQAdjunction f hf).left_isQOrderPreserving

theorem weightPullback_isQOrderPreserving {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) :
    IsQOrderPreserving (weightOrder αY) (weightOrder αX) (weightPullback f hf) :=
  (weightMap_weightPullback_isQAdjunction f hf).right_isQOrderPreserving

/-- An element `a : X` is a weighted supremum of `φ : Weight α` if
`α a y = P X(φ, y_X(y))` for all `y : X`. -/
def IsWeightedSup (α : QOrder Q X) (φ : Weight α) (a : X) : Prop :=
  ∀ y : X, α a y = weightOrder α φ (yonedaWeight α y)

theorem isWeightedSup_def (α : QOrder Q X) (φ : Weight α) (a : X) :
    IsWeightedSup α φ a = ∀ y : X, α a y = weightOrder α φ (yonedaWeight α y) := by rfl
@[simp, grind =] theorem isWeightedSup_iff {α : QOrder Q X} {φ : Weight α} {a : X} :
    IsWeightedSup α φ a ↔ ∀ y : X, α a y = weightOrder α φ (yonedaWeight α y) := by rfl

theorem isWeightedSup_yonedaWeight (α : QOrder Q X) (x : X) :
    IsWeightedSup α (yonedaWeight α x) x :=
  fun y ↦ (weightOrder_yonedaWeight_yonedaWeight α x y).symm

theorem IsWeightedSup.le_hom {α : QOrder Q X} {φ : Weight α} {a : X}
    (ha : IsWeightedSup α φ a) (z : X) : φ z ≤ α z a := by
  have h1 : (1 : Q) ≤ weightOrder α φ (yonedaWeight α a) := (ha a) ▸ α.refl_ge_one a
  rw [weightOrder_apply] at h1
  exact one_le_rightMulResiduation_iff.mp ((le_iInf_iff.mp h1) z)

theorem IsWeightedSup.isIsomorphic {α : QOrder Q X} {φ : Weight α} {a b : X}
    (ha : IsWeightedSup α φ a) (hb : IsWeightedSup α φ b) : α.IsIsomorphic a b := by
  rw [QOrder.isIsomorphic_iff, ha b, ← hb b, hb a, ← ha a]
  exact ⟨α.refl_ge_one b, α.refl_ge_one a⟩

theorem IsWeightedSup.unique {α : QOrder Q X} (hsep : α.IsSeparated) {φ : Weight α} {a b : X}
    (ha : IsWeightedSup α φ a) (hb : IsWeightedSup α φ b) : a = b :=
  hsep (ha.isIsomorphic hb)

/-- A `Q`-ordered set is cocomplete if every weight admits a weighted supremum. -/
def IsQCocomplete (α : QOrder Q X) : Prop := ∀ φ : Weight α, ∃ a : X, IsWeightedSup α φ a

theorem isQCocomplete_def (α : QOrder Q X) :
    IsQCocomplete α = ∀ φ : Weight α, ∃ a : X, IsWeightedSup α φ a := by rfl

theorem isQCocomplete_iff_exists_leftAdjoint_yonedaWeight (α : QOrder Q X) :
    IsQCocomplete α ↔ ∃ s : Weight α → X, IsQAdjunction (weightOrder α) α s (yonedaWeight α) :=
  ⟨fun h ↦ ⟨fun φ ↦ Classical.choose (h φ), fun φ y ↦ Classical.choose_spec (h φ) y⟩,
    fun ⟨s, hs⟩ φ ↦ ⟨s φ, fun y ↦ hs φ y⟩⟩

/-- Chosen weighted supremum of a weight `φ` in a cocomplete `Q`-order `α`. -/
noncomputable def weightedSup (α : QOrder Q X) (h : IsQCocomplete α) (φ : Weight α) : X :=
  Classical.choose (h φ)

theorem weightedSup_isWeightedSup (α : QOrder Q X) (h : IsQCocomplete α) (φ : Weight α) :
    IsWeightedSup α φ (weightedSup α h φ) := Classical.choose_spec (h φ)

@[simp, grind =] theorem weightedSup_hom (α : QOrder Q X) (h : IsQCocomplete α) (φ : Weight α)
    (y : X) : α (weightedSup α h φ) y = weightOrder α φ (yonedaWeight α y) :=
  weightedSup_isWeightedSup α h φ y

theorem weightedSup_isQAdjunction (α : QOrder Q X) (h : IsQCocomplete α) :
    IsQAdjunction (weightOrder α) α (weightedSup α h) (yonedaWeight α) :=
  fun φ y ↦ weightedSup_hom α h φ y

theorem IsWeightedSup.eq_weightedSup {α : QOrder Q X} (hsep : α.IsSeparated)
    (h : IsQCocomplete α) {φ : Weight α} {a : X} (ha : IsWeightedSup α φ a) :
    a = weightedSup α h φ :=
  ha.unique hsep (weightedSup_isWeightedSup α h φ)

@[simp] theorem weightedSup_yonedaWeight {α : QOrder Q X} (hsep : α.IsSeparated)
    (h : IsQCocomplete α) (x : X) : weightedSup α h (yonedaWeight α x) = x :=
  ((isWeightedSup_yonedaWeight α x).eq_weightedSup hsep h).symm

/-- Weighted supremum formula in `(Q, α_L)` for forward images along `ψ : X → (Q, α_L)`. -/
theorem isWeightedSup_alphaL_weightMap {α : QOrder Q X} {ψ : X → Q}
    (hψ : IsQOrderPreserving α (alphaL Q) ψ) (μ : Weight α) :
    IsWeightedSup (alphaL Q) (weightMap ψ hψ μ) (⨆ x : X, μ x * ψ x) := by
  intro y
  rw [weightMap_weightPullback_isQAdjunction ψ hψ]
  simp [alphaL_apply, weightOrder_apply, iSup_rightMulResiduation, mul_rightMulResiduation]

/-- Weighted supremum formula in `(Q, α_R)` for forward images along a weight `φ : Weight α`. -/
theorem isWeightedSup_alphaR_weightMap {α : QOrder Q X} (φ μ : Weight α) :
    IsWeightedSup (alphaR Q) (weightMap φ φ.isQOrderPreserving_alphaR μ)
      (subOrder Q X μ φ) := by
  intro y
  rw [weightMap_weightPullback_isQAdjunction φ φ.isQOrderPreserving_alphaR]
  simp only [alphaR_apply, subOrder_apply, weightOrder_apply, weightPullback_apply,
    yonedaWeight_apply, rightMulResiduation_iInf]
  exact iInf_congr fun x ↦ rightMulResiduation_swap y (μ x) (φ x)

theorem alphaL_isQCocomplete : IsQCocomplete (alphaL Q) := fun μ ↦
  ⟨⨆ x : Q, μ x * x, by
    simpa [weightMap_id] using isWeightedSup_alphaL_weightMap (IsQOrderPreserving.id (alphaL Q)) μ⟩

end WeightsAndYoneda

/-! ### Complete `Q`-lattices, the presheaf monad, and retracts -/

section CompletenessBasic

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

/-- A `Q`-ordered set is complete if its opposite `α.op` is cocomplete. -/
def IsQComplete (α : QOrder Q X) : Prop := IsQCocomplete α.op

theorem isQComplete_def (α : QOrder Q X) : IsQComplete α = IsQCocomplete α.op := by rfl

/-- A `Q`-ordered set is cocomplete if and only if it is complete. -/
theorem isQCocomplete_iff_isQComplete (α : QOrder Q X) :
    IsQCocomplete α ↔ IsQComplete α := by
  suffices ∀ {β : QOrder Q X}, IsQCocomplete β → IsQCocomplete β.op from
    ⟨this, fun h ↦ α.op_op ▸ this h⟩
  intro β hβ ψ
  let φ : Weight β :=
    { toFun := fun z ↦ weightOrder β.op ψ (yonedaWeight β.op z)
      isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ by
        simp only [weightOrder_apply, yonedaWeight_apply, QOrder.op_apply]
        refine le_iInf fun y ↦ le_rightMulResiduation_iff_mul_le.mpr ?_
        rw [← mul_assoc]
        exact (mul_le_mul' ((mul_le_mul' le_rfl (iInf_le (fun w ↦ ψ w ⇨ᵣ β z₂ w) y)).trans
          (mul_rightMulResiduation_le _ _)) le_rfl).trans (β.trans_mul_le z₁ z₂ y) }
  obtain ⟨a, ha⟩ := hβ φ
  refine ⟨a, isWeightedSup_iff.mpr fun x ↦ le_antisymm ?_ (ha.le_hom x)⟩
  simp only [weightOrder_apply, yonedaWeight_apply, QOrder.op_apply]
  refine le_iInf fun y ↦ le_rightMulResiduation_iff_mul_le.mpr ?_
  have hψa : ψ y ≤ β a y := by
    rw [ha y, weightOrder_apply]
    refine le_iInf fun z ↦ le_rightMulResiduation_iff_mul_le.mpr ?_
    rw [yonedaWeight_apply, mul_comm]
    exact le_rightMulResiduation_iff_mul_le.mp (iInf_le (fun w ↦ ψ w ⇨ᵣ β z w) y)
  exact (mul_le_mul' hψa le_rfl).trans (β.trans_mul_le x a y)

/-- A `Q`-ordered set is a complete `Q`-lattice if it is separated and complete. -/
def IsCompleteQLattice (α : QOrder Q X) : Prop := α.IsSeparated ∧ IsQComplete α

theorem isCompleteQLattice_def (α : QOrder Q X) :
    IsCompleteQLattice α = (α.IsSeparated ∧ IsQComplete α) := by rfl

theorem IsCompleteQLattice.isSeparated {α : QOrder Q X} (h : IsCompleteQLattice α) :
    α.IsSeparated := h.1

theorem IsCompleteQLattice.isQComplete {α : QOrder Q X} (h : IsCompleteQLattice α) :
    IsQComplete α := h.2

theorem IsCompleteQLattice.isQCocomplete {α : QOrder Q X} (h : IsCompleteQLattice α) :
    IsQCocomplete α := (isQCocomplete_iff_isQComplete α).mpr h.2

theorem isCompleteQLattice_iff_isQCocomplete (α : QOrder Q X) :
    IsCompleteQLattice α ↔ α.IsSeparated ∧ IsQCocomplete α :=
  and_congr_right' (isQCocomplete_iff_isQComplete α).symm

@[simp] theorem isCompleteQLattice_op_iff (α : QOrder Q X) :
    IsCompleteQLattice α.op ↔ IsCompleteQLattice α := by
  rw [isCompleteQLattice_def, QOrder.op_isSeparated_iff, isQComplete_def, QOrder.op_op,
    ← isCompleteQLattice_iff_isQCocomplete]

/-- A `Q`-order-preserving map `f : X → Y` preserves weighted suprema if it maps every weighted
supremum of `φ` to a weighted supremum of `f^→(φ)`. -/
def PreservesWeightedSup (αX : QOrder Q X) (αY : QOrder Q Y) (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) : Prop :=
  ∀ (φ : Weight αX) (a : X), IsWeightedSup αX φ a → IsWeightedSup αY (weightMap f hf φ) (f a)

theorem preservesWeightedSup_def (αX : QOrder Q X) (αY : QOrder Q Y) (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) :
    PreservesWeightedSup αX αY f hf = ∀ (φ : Weight αX) (a : X),
      IsWeightedSup αX φ a → IsWeightedSup αY (weightMap f hf φ) (f a) := by rfl

/-- Between cocomplete `Q`-ordered sets, a `Q`-order-preserving map is a left adjoint if and only
if it preserves weighted suprema. -/
theorem exists_rightAdjoint_iff_preservesWeightedSup {αX : QOrder Q X} {αY : QOrder Q Y}
    (hX : IsQCocomplete αX) {f : X → Y} (hf : IsQOrderPreserving αX αY f) :
    (∃ g : Y → X, IsQAdjunction αX αY f g) ↔ PreservesWeightedSup αX αY f hf := by
  constructor
  · rintro ⟨g, hfg⟩ φ a ha y
    have hpull : weightPullback f hf (yonedaWeight αY y) = yonedaWeight αX (g y) := by
      ext z; simp [hfg z y]
    rw [hfg a y, ha (g y), weightMap_weightPullback_isQAdjunction f hf, hpull]
  · intro hpres
    let ψ : Y → Weight αX := fun y ↦ weightPullback f hf (yonedaWeight αY y)
    refine ⟨fun y ↦ weightedSup αX hX (ψ y), fun x y ↦ le_antisymm ?_ ?_⟩
    · simpa [ψ] using (weightedSup_isWeightedSup αX hX (ψ y)).le_hom x
    · have hsup := hpres (ψ y) (weightedSup αX hX (ψ y)) (weightedSup_isWeightedSup αX hX (ψ y))
      have hcounit : (1 : Q) ≤ αY (f (weightedSup αX hX (ψ y))) y := by
        rw [hsup y, weightMap_weightPullback_isQAdjunction f hf]
        exact (weightOrder αX).refl_ge_one (ψ y)
      exact (hf x _).trans ((one_mul _).symm.trans_le
        ((mul_le_mul' hcounit le_rfl).trans (αY.trans_mul_le (f x) _ y)))

theorem preservesWeightedSup_iff_map_weightedSup {αX : QOrder Q X} {αY : QOrder Q Y}
    (hX : IsCompleteQLattice αX) (hY : IsCompleteQLattice αY) {f : X → Y}
    (hf : IsQOrderPreserving αX αY f) :
    PreservesWeightedSup αX αY f hf ↔
      ∀ φ : Weight αX, f (weightedSup αX hX.isQCocomplete φ) =
        weightedSup αY hY.isQCocomplete (weightMap f hf φ) :=
  ⟨fun h φ ↦ (h φ _ (weightedSup_isWeightedSup αX hX.isQCocomplete φ)).eq_weightedSup
      hY.isSeparated hY.isQCocomplete,
    fun h φ a ha ↦ by
      rw [ha.eq_weightedSup hX.isSeparated hX.isQCocomplete, h φ]
      exact weightedSup_isWeightedSup αY hY.isQCocomplete (weightMap f hf φ)⟩

/-- Multiplication `m_X = y_X^← : P(P X) → P X` of the presheaf monad `P`. -/
def yonedaPullback (α : QOrder Q X) : Weight (weightOrder α) → Weight α :=
  weightPullback (yonedaWeight α) (yonedaWeight_isQOrderPreserving α)

theorem yonedaPullback_def (α : QOrder Q X) (Φ : Weight (weightOrder α)) :
    yonedaPullback α Φ = weightPullback (yonedaWeight α) (yonedaWeight_isQOrderPreserving α) Φ := by
  rfl

@[simp, grind =] theorem yonedaPullback_apply (α : QOrder Q X) (Φ : Weight (weightOrder α))
    (x : X) : yonedaPullback α Φ x = Φ (yonedaWeight α x) := by rfl

theorem yonedaPullback_apply_eq_iSup (α : QOrder Q X) (Φ : Weight (weightOrder α)) (x : X) :
    yonedaPullback α Φ x = ⨆ φ : Weight α, Φ φ * φ x := by
  rw [yonedaPullback_apply]
  refine le_antisymm ?_ (iSup_le fun φ ↦ ?_)
  · exact (mul_one (Φ (yonedaWeight α x))).symm.trans_le
      ((mul_le_mul' le_rfl (α.refl_ge_one x)).trans
        (le_iSup (fun φ : Weight α ↦ Φ φ * φ x) (yonedaWeight α x)))
  · have h := isWeight_iff.mp Φ.isWeight (yonedaWeight α x) φ
    rwa [weightOrder_yonedaWeight] at h

theorem isWeightedSup_weightOrder_yonedaPullback (α : QOrder Q X) (Φ : Weight (weightOrder α)) :
    IsWeightedSup (weightOrder α) Φ (yonedaPullback α Φ) := by
  intro ψ
  rw [weightOrder_apply, weightOrder_apply]
  simp_rw [yonedaPullback_apply_eq_iSup, yonedaWeight_apply, iSup_rightMulResiduation,
    mul_rightMulResiduation]
  rw [iInf_comm]
  exact iInf_congr fun φ ↦ (rightMulResiduation_iInf (Φ φ) (fun x ↦ φ x ⇨ᵣ ψ x)).symm

/-- For every `Q`-ordered set `X`, `P X = Weight α` is a complete `Q`-lattice. -/
theorem weightOrder_isCompleteQLattice (α : QOrder Q X) :
    IsCompleteQLattice (weightOrder α) :=
  (isCompleteQLattice_iff_isQCocomplete (weightOrder α)).mpr
    ⟨weightOrder_isSeparated α, fun Φ ↦ ⟨yonedaPullback α Φ,
      isWeightedSup_weightOrder_yonedaPullback α Φ⟩⟩

/-- Bundled left adjoint morphism between `Q`-ordered sets (morphisms of `Q-Sup`). -/
@[ext]
structure QSupHom (αX : QOrder Q X) (αY : QOrder Q Y) where
  /-- Underlying map `X → Y`. -/
  toFun : X → Y
  /-- Existence of an enriched right adjoint `Y → X`. -/
  hasRightAdjoint' : ∃ g : Y → X, IsQAdjunction αX αY toFun g

instance instCoeFunQSupHom {αX : QOrder Q X} {αY : QOrder Q Y} :
    CoeFun (QSupHom αX αY) (fun _ ↦ X → Y) := ⟨QSupHom.toFun⟩

@[simp] theorem QSupHom.mk_apply {αX : QOrder Q X} {αY : QOrder Q Y} (f : X → Y)
    (hf : ∃ g, IsQAdjunction αX αY f g) (x : X) :
    (QSupHom.mk f hf : QSupHom αX αY) x = f x := by rfl

theorem QSupHom.hasRightAdjoint {αX : QOrder Q X} {αY : QOrder Q Y} (f : QSupHom αX αY) :
    ∃ g : Y → X, IsQAdjunction αX αY f g := f.hasRightAdjoint'

theorem QSupHom.map_rel {αX : QOrder Q X} {αY : QOrder Q Y} (f : QSupHom αX αY) :
    IsQOrderPreserving αX αY f :=
  let ⟨_, hg⟩ := f.hasRightAdjoint; hg.left_isQOrderPreserving

/-- Underlying `QOrderHom` of a left adjoint morphism `QSupHom`. -/
def QSupHom.toQOrderHom {αX : QOrder Q X} {αY : QOrder Q Y} (f : QSupHom αX αY) :
    QOrderHom αX αY := ⟨f, f.map_rel⟩

@[simp] theorem QSupHom.coe_toQOrderHom {αX : QOrder Q X} {αY : QOrder Q Y}
    (f : QSupHom αX αY) : (f.toQOrderHom : X → Y) = f := by rfl

/-- Identity morphism in `Q-Sup`. -/
def QSupHom.id (α : QOrder Q X) : QSupHom α α :=
  ⟨_root_.id, ⟨_root_.id, IsQAdjunction.id α⟩⟩

/-- Composition of left adjoint morphisms in `Q-Sup`. -/
def QSupHom.comp {Z : Type*} {αX : QOrder Q X} {αY : QOrder Q Y} {αZ : QOrder Q Z}
    (g : QSupHom αY αZ) (f : QSupHom αX αY) : QSupHom αX αZ :=
  ⟨g ∘ f, let ⟨f', hf'⟩ := f.hasRightAdjoint; let ⟨g', hg'⟩ := g.hasRightAdjoint
    ⟨f' ∘ g', hf'.comp hg'⟩⟩

/-- Every retract of a complete `Q`-lattice in `Q-Ord` is a complete `Q`-lattice. -/
theorem retract_isCompleteQLattice {αX : QOrder Q X} {αY : QOrder Q Y}
    (hY : IsCompleteQLattice αY) {s : X → Y} {r : Y → X}
    (hs : IsQOrderPreserving αX αY s) (hr : IsQOrderPreserving αY αX r)
    (hrs : ∀ x : X, r (s x) = x) : IsCompleteQLattice αX := by
  have hiso : ∀ x₁ x₂ : X, αY (s x₁) (s x₂) = αX x₁ x₂ := fun x₁ x₂ ↦
    le_antisymm (by simpa [hrs x₁, hrs x₂] using hr (s x₁) (s x₂)) (hs x₁ x₂)
  have hsep : αX.IsSeparated := by
    rw [QOrder.isSeparated_iff]
    intro x₁ x₂ h₁ h₂
    rw [← hrs x₁, ← hrs x₂]
    exact congrArg r (QOrder.isSeparated_iff.mp hY.isSeparated
      (hiso x₁ x₂ ▸ h₁) (hiso x₂ x₁ ▸ h₂))
  refine (isCompleteQLattice_iff_isQCocomplete αX).mpr ⟨hsep, fun φ ↦ ?_⟩
  obtain ⟨b, hb⟩ := hY.isQCocomplete (weightMap s hs φ)
  have hpull : ∀ x : X, weightPullback s hs (yonedaWeight αY (s x)) = yonedaWeight αX x :=
    fun x ↦ by ext z; simp [hiso z x]
  have hbs : ∀ x : X, αY b (s x) = weightOrder αX φ (yonedaWeight αX x) := fun x ↦ by
    rw [hb (s x), weightMap_weightPullback_isQAdjunction s hs, hpull x]
  refine ⟨r b, fun x ↦ le_antisymm ?_ (by rw [← hbs x]; simpa [hrs x] using hr b (s x))⟩
  have hunit : (1 : Q) ≤ αY b (s (r b)) := by
    rw [hbs (r b), weightOrder_apply]
    refine le_iInf fun z ↦ one_le_rightMulResiduation_iff.mpr ?_
    calc φ z = φ z * 1 := (mul_one _).symm
      _ ≤ φ z * αY (s z) (s z) := mul_le_mul' le_rfl (αY.refl_ge_one (s z))
      _ ≤ weightMap s hs φ (s z) := by
          rw [weightMap_apply]
          exact le_iSup (fun u ↦ φ u * αY (s z) (s u)) z
      _ ≤ αY (s z) b := hb.le_hom (s z)
      _ ≤ αX (r (s z)) (r b) := hr (s z) b
      _ = αX z (r b) := by rw [hrs z]
  rw [← hiso (r b) x, ← hbs x]
  exact (mul_one _).symm.trans_le
    ((mul_le_mul' le_rfl hunit).trans (αY.trans_mul_le b (s (r b)) (s x)))

end CompletenessBasic

/-- The category `Q-Sup` of complete `Q`-lattices and left adjoint maps. -/
structure QSupCat (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] :
    Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- The `Q`-order structure on `carrier`. -/
  str : QOrder Q carrier
  /-- Completeness and separation of `str`. -/
  isComplete' : IsCompleteQLattice str

section QSupCatBasic

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

instance instCoeSortQSupCat : CoeSort (QSupCat.{u, v} Q) (Type v) := ⟨QSupCat.carrier⟩

theorem QSupCat.isComplete (L : QSupCat.{u, v} Q) : IsCompleteQLattice L.str := L.isComplete'

instance instCategoryQSupCat : Category.{v} (QSupCat.{u, v} Q) where
  Hom X Y := QSupHom X.str Y.str
  id X := QSupHom.id X.str
  comp f g := g.comp f

@[ext] theorem QSupCat.hom_ext {X Y : QSupCat.{u, v} Q} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFun x = g.toFun x) : f = g := QSupHom.ext (funext h)

end QSupCatBasic

section QSupCategory

variable (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

theorem alphaL_isCompleteQLattice : IsCompleteQLattice (alphaL Q) :=
  (isCompleteQLattice_iff_isQCocomplete (alphaL Q)).mpr
    ⟨alphaL_isSeparated Q, alphaL_isQCocomplete⟩

theorem alphaR_isCompleteQLattice : IsCompleteQLattice (alphaR Q) :=
  (isCompleteQLattice_op_iff (alphaL Q)).mpr (alphaL_isCompleteQLattice Q)

/-- Forgetful functor `U : Q-Sup ⥤ Q-Ord`. -/
def forgetQSup : QSupCat.{u, v} Q ⥤ QOrdCat.{u, v} Q where
  obj L := ⟨L.carrier, L.str⟩
  map f := f.toQOrderHom
  map_id _ := by apply QOrderHom.ext; rfl
  map_comp _ _ := by apply QOrderHom.ext; rfl

/-- Presheaf (weight) functor `P : Q-Ord ⥤ Q-Sup` sending `X` to `Weight X.str`. -/
def weightFunctor : QOrdCat.{u, max u v} Q ⥤ QSupCat.{u, max u v} Q where
  obj X := ⟨Weight X.str, weightOrder X.str, weightOrder_isCompleteQLattice X.str⟩
  map f :=
    { toFun := weightMap f.toFun f.map_rel
      hasRightAdjoint' := ⟨weightPullback f.toFun f.map_rel,
        weightMap_weightPullback_isQAdjunction f.toFun f.map_rel⟩ }
  map_id X := by apply QSupHom.ext; funext φ; exact weightMap_id φ
  map_comp f g := by apply QSupHom.ext; funext φ; exact weightMap_comp f.map_rel g.map_rel φ

/-- The adjunction `P ⊣ U` between `QOrdCat` and `QSupCat`. -/
noncomputable def weightAdjunction : weightFunctor.{u, v} Q ⊣ forgetQSup.{u, max u v} Q := by
  exact Adjunction.mkOfHomEquiv
    { homEquiv := fun X L ↦
        { toFun := fun (F : QSupHom (weightOrder X.str) L.str) ↦
            ({ toFun := fun x ↦ F.toFun (yonedaWeight X.str x)
               map_rel' := F.map_rel.comp (yonedaWeight_isQOrderPreserving X.str) } :
              QOrderHom X.str L.str)
          invFun := fun (f : QOrderHom X.str L.str) ↦
            ({ toFun := fun φ ↦
                 weightedSup L.str L.isComplete.isQCocomplete (weightMap f.toFun f.map_rel φ)
               hasRightAdjoint' := ⟨fun y ↦ weightPullback f.toFun f.map_rel (yonedaWeight L.str y),
                 fun φ y ↦ (weightedSup_hom L.str L.isComplete.isQCocomplete _ y).trans
                   (weightMap_weightPullback_isQAdjunction f.toFun f.map_rel φ
                     (yonedaWeight L.str y))⟩ } :
              QSupHom (weightOrder X.str) L.str)
          left_inv := fun (F : QSupHom (weightOrder X.str) L.str) ↦ by
            obtain ⟨F', hF'⟩ := F.hasRightAdjoint
            apply QSupHom.ext; funext φ; symm
            apply IsWeightedSup.eq_weightedSup L.isComplete.isSeparated L.isComplete.isQCocomplete
            intro y
            rw [weightMap_weightPullback_isQAdjunction]
            have hpull : weightPullback (fun x ↦ F.toFun (yonedaWeight X.str x))
                (F.map_rel.comp (yonedaWeight_isQOrderPreserving X.str))
                (yonedaWeight L.str y) = F' y := by
              ext x
              simp only [weightPullback_apply, yonedaWeight_apply]
              rw [hF' (yonedaWeight X.str x) y, weightOrder_yonedaWeight]
            rw [hpull, ← hF' φ y]
          right_inv := fun (f : QOrderHom X.str L.str) ↦ by
            apply QOrderHom.ext; funext x
            change weightedSup L.str L.isComplete.isQCocomplete
              (weightMap f.toFun f.map_rel (yonedaWeight X.str x)) = f.toFun x
            rw [weightMap_yonedaWeight, weightedSup_yonedaWeight L.isComplete.isSeparated] }
      homEquiv_naturality_left_symm := fun {X' X L} (h : QOrderHom X'.str X.str)
          (g : QOrderHom X.str L.str) ↦ by
        apply QSupHom.ext; funext (φ : Weight X'.str)
        exact congrArg (weightedSup L.str L.isComplete.isQCocomplete)
          (weightMap_comp h.map_rel g.map_rel φ)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

end QSupCategory

/-! ### Cotensors, tensors, underlying complete lattices, and completeness criteria -/

section TensorsAndCotensors

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

/-- An element `c : X` is a cotensor `p ↣ y` of `p : Q` and `y : X` if
`α x c = p ⇨ᵣ α x y` for all `x : X`. -/
def IsCotensor (α : QOrder Q X) (p : Q) (y c : X) : Prop := ∀ x : X, α x c = p ⇨ᵣ α x y

theorem isCotensor_def (α : QOrder Q X) (p : Q) (y c : X) :
    IsCotensor α p y c = ∀ x : X, α x c = p ⇨ᵣ α x y := by rfl

@[grind =] theorem isCotensor_iff {α : QOrder Q X} {p : Q} {y c : X} :
    IsCotensor α p y c ↔ ∀ x : X, α x c = p ⇨ᵣ α x y := by rfl

/-- An element `t : X` is a tensor `p ⊗ x` of `p : Q` and `x : X` if
`α t y = p ⇨ᵣ α x y` for all `y : X`. -/
def IsTensor (α : QOrder Q X) (p : Q) (x t : X) : Prop := ∀ y : X, α t y = p ⇨ᵣ α x y

theorem isTensor_def (α : QOrder Q X) (p : Q) (x t : X) :
    IsTensor α p x t = ∀ y : X, α t y = p ⇨ᵣ α x y := by rfl

@[grind =] theorem isTensor_iff {α : QOrder Q X} {p : Q} {x t : X} :
    IsTensor α p x t ↔ ∀ y : X, α t y = p ⇨ᵣ α x y := by rfl

@[simp] theorem isTensor_op_iff {α : QOrder Q X} {p : Q} {y c : X} :
    IsTensor α.op p y c ↔ IsCotensor α p y c := by rfl

@[simp] theorem isCotensor_op_iff {α : QOrder Q X} {p : Q} {x t : X} :
    IsCotensor α.op p x t ↔ IsTensor α p x t := by rfl

theorem exists_isTensor_of_isQCocomplete {α : QOrder Q X} (h : IsQCocomplete α) (p : Q) (x : X) :
    ∃ t : X, IsTensor α p x t := by
  let φ : Weight α := ⟨fun z ↦ p * α z x, isWeight_iff.mpr fun z₁ z₂ ↦ by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (α.trans_mul_le z₁ z₂ x)⟩
  obtain ⟨t, ht⟩ := h φ
  refine ⟨t, isTensor_iff.mpr fun y ↦ ?_⟩
  rw [ht y, weightOrder_apply]
  simp only [φ, yonedaWeight_apply, mul_rightMulResiduation, ← rightMulResiduation_iInf]
  exact congrArg (p ⇨ᵣ ·)
    ((weightOrder_apply α (yonedaWeight α x) (yonedaWeight α y)).symm.trans
      (weightOrder_yonedaWeight_yonedaWeight α x y))

theorem exists_isCotensor_of_isQComplete {α : QOrder Q X} (h : IsQComplete α) (p : Q) (y : X) :
    ∃ c : X, IsCotensor α p y c :=
  exists_isTensor_of_isQCocomplete h p y

/-- Chosen tensor `p ⊗ x` in a complete `Q`-lattice. -/
noncomputable def qTensor (α : QOrder Q X) (h : IsCompleteQLattice α) (p : Q) (x : X) : X :=
  Classical.choose (exists_isTensor_of_isQCocomplete h.isQCocomplete p x)

theorem qTensor_isTensor (α : QOrder Q X) (h : IsCompleteQLattice α) (p : Q) (x : X) :
    IsTensor α p x (qTensor α h p x) :=
  Classical.choose_spec (exists_isTensor_of_isQCocomplete h.isQCocomplete p x)

@[simp, grind =] theorem qTensor_spec (α : QOrder Q X) (h : IsCompleteQLattice α) (p : Q)
    (x y : X) : α (qTensor α h p x) y = p ⇨ᵣ α x y :=
  isTensor_iff.mp (qTensor_isTensor α h p x) y

theorem IsTensor.eq_qTensor {α : QOrder Q X} (h : IsCompleteQLattice α) {p : Q} {x t : X}
    (ht : IsTensor α p x t) : t = qTensor α h p x :=
  QOrder.isSeparated_iff.mp h.isSeparated
    (by rw [isTensor_iff.mp ht (qTensor α h p x), ← qTensor_spec α h p x]; exact α.refl_ge_one _)
    (by rw [qTensor_spec α h p x, ← isTensor_iff.mp ht t]; exact α.refl_ge_one _)

/-- Chosen cotensor `p ↣ y` in a complete `Q`-lattice. -/
noncomputable def qCotensor (α : QOrder Q X) (h : IsCompleteQLattice α) (p : Q) (y : X) : X :=
  Classical.choose (exists_isCotensor_of_isQComplete h.isQComplete p y)

theorem qCotensor_isCotensor (α : QOrder Q X) (h : IsCompleteQLattice α) (p : Q) (y : X) :
    IsCotensor α p y (qCotensor α h p y) :=
  Classical.choose_spec (exists_isCotensor_of_isQComplete h.isQComplete p y)

@[simp, grind =] theorem qCotensor_spec (α : QOrder Q X) (h : IsCompleteQLattice α) (p : Q)
    (x y : X) : α x (qCotensor α h p y) = p ⇨ᵣ α x y :=
  isCotensor_iff.mp (qCotensor_isCotensor α h p y) x

theorem IsCotensor.eq_qCotensor {α : QOrder Q X} (h : IsCompleteQLattice α) {p : Q} {y c : X}
    (hc : IsCotensor α p y c) : c = qCotensor α h p y :=
  IsTensor.eq_qTensor ((isCompleteQLattice_op_iff α).mpr h) hc

/-- Every right adjoint preserves cotensors. -/
theorem IsQAdjunction.isCotensor_right {αX : QOrder Q X} {αY : QOrder Q Y}
    {f : X → Y} {g : Y → X} (hfg : IsQAdjunction αX αY f g) {p : Q} {y c : Y}
    (hc : IsCotensor αY p y c) : IsCotensor αX p (g y) (g c) :=
  isCotensor_iff.mpr fun x ↦
    (hfg x c).symm.trans ((isCotensor_iff.mp hc (f x)).trans (congrArg (p ⇨ᵣ ·) (hfg x y)))

theorem IsQAdjunction.map_qCotensor {αX : QOrder Q X} {αY : QOrder Q Y}
    (hX : IsCompleteQLattice αX) (hY : IsCompleteQLattice αY) {f : X → Y} {g : Y → X}
    (hfg : IsQAdjunction αX αY f g) (p : Q) (y : Y) :
    g (qCotensor αY hY p y) = qCotensor αX hX p (g y) :=
  (hfg.isCotensor_right (qCotensor_isCotensor αY hY p y)).eq_qCotensor hX

/-- Every left adjoint preserves tensors. -/
theorem IsQAdjunction.isTensor_left {αX : QOrder Q X} {αY : QOrder Q Y}
    {f : X → Y} {g : Y → X} (hfg : IsQAdjunction αX αY f g) {p : Q} {x t : X}
    (ht : IsTensor αX p x t) : IsTensor αY p (f x) (f t) :=
  (isQAdjunction_op_iff.mpr hfg).isCotensor_right ht

theorem IsQAdjunction.map_qTensor {αX : QOrder Q X} {αY : QOrder Q Y}
    (hX : IsCompleteQLattice αX) (hY : IsCompleteQLattice αY) {f : X → Y} {g : Y → X}
    (hfg : IsQAdjunction αX αY f g) (p : Q) (x : X) :
    f (qTensor αX hX p x) = qTensor αY hY p (f x) :=
  (hfg.isTensor_left (qTensor_isTensor αX hX p x)).eq_qTensor hY

/-- In any `Q`-order with all cotensors, an underlying join `a` of `S` satisfies
`α a y = ⨅ s ∈ S, α s y`. -/
theorem hom_eq_biInf_of_isLUB_of_cotensors {α : QOrder Q X}
    (hcot : ∀ (p : Q) (y : X), ∃ c : X, IsCotensor α p y c) {S : Set X} {a : X}
    (ha : ∀ z : X, (1 : Q) ≤ α a z ↔ ∀ s ∈ S, (1 : Q) ≤ α s z) (y : X) :
    α a y = ⨅ s ∈ S, α s y := by
  have hiff : ∀ p : Q, p ≤ α a y ↔ p ≤ ⨅ s ∈ S, α s y := fun p ↦ by
    obtain ⟨c, hc⟩ := hcot p y
    rw [← one_le_rightMulResiduation_iff, ← isCotensor_iff.mp hc a, ha c]
    simp_rw [isCotensor_iff.mp hc, one_le_rightMulResiduation_iff]
    simp only [le_iInf_iff]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- In any `Q`-order with all tensors, an underlying meet `b` of `S` satisfies
`α x b = ⨅ s ∈ S, α x s`. -/
theorem hom_eq_biInf_of_isGLB_of_tensors {α : QOrder Q X}
    (htens : ∀ (p : Q) (x : X), ∃ t : X, IsTensor α p x t) {S : Set X} {b : X}
    (hb : ∀ z : X, (1 : Q) ≤ α z b ↔ ∀ s ∈ S, (1 : Q) ≤ α z s) (x : X) :
    α x b = ⨅ s ∈ S, α x s :=
  hom_eq_biInf_of_isLUB_of_cotensors (α := α.op) htens hb x

/-- Chosen classical join in `X` of a subset `S : Set X` in a complete `Q`-lattice. -/
noncomputable def qSetSup (α : QOrder Q X) (h : IsCompleteQLattice α) (S : Set X) : X :=
  weightedSup α h.isQCocomplete
    { toFun := fun z ↦ ⨆ s ∈ S, α z s
      isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ by
        rw [iSup_mul_distrib_sort]
        refine iSup_le fun s ↦ ?_
        rw [iSup_mul_distrib_sort]
        exact iSup_le fun hs ↦ (α.trans_mul_le z₁ z₂ s).trans (le_biSup (α z₁) hs) }

@[simp, grind =] theorem hom_qSetSup (α : QOrder Q X) (h : IsCompleteQLattice α) (S : Set X)
    (y : X) : α (qSetSup α h S) y = ⨅ s ∈ S, α s y := by
  rw [qSetSup, weightedSup_hom, weightOrder_apply]
  simp only [yonedaWeight_apply, iSup_rightMulResiduation]
  rw [iInf_comm]
  refine iInf_congr fun s ↦ ?_
  rw [iInf_comm]
  exact iInf_congr fun _ ↦
    (weightOrder_apply α (yonedaWeight α s) (yonedaWeight α y)).symm.trans
      (weightOrder_yonedaWeight_yonedaWeight α s y)

/-- Chosen classical meet in `X` of a subset `S : Set X` in a complete `Q`-lattice. -/
noncomputable def qSetInf (α : QOrder Q X) (h : IsCompleteQLattice α) (S : Set X) : X :=
  qSetSup α.op ((isCompleteQLattice_op_iff α).mpr h) S

@[simp, grind =] theorem hom_qSetInf (α : QOrder Q X) (h : IsCompleteQLattice α) (x : X)
    (S : Set X) : α x (qSetInf α h S) = ⨅ s ∈ S, α x s :=
  hom_qSetSup α.op ((isCompleteQLattice_op_iff α).mpr h) S x

/-- The underlying preorder `UnderlyingOrder α` of a complete `Q`-lattice is a `CompleteLattice`. -/
@[instance_reducible]
noncomputable def UnderlyingOrder.completeLatticeOfIsCompleteQLattice {α : QOrder Q X}
    (h : IsCompleteQLattice α) : CompleteLattice (UnderlyingOrder α) := by
  let supS : Set (UnderlyingOrder α) → UnderlyingOrder α :=
    fun S ↦ ⟨qSetSup α h (UnderlyingOrder.val '' S)⟩
  let infS : Set (UnderlyingOrder α) → UnderlyingOrder α :=
    fun S ↦ ⟨qSetInf α h (UnderlyingOrder.val '' S)⟩
  have hsup_iff : ∀ (S : Set (UnderlyingOrder α)) (y : UnderlyingOrder α),
      supS S ≤ y ↔ ∀ s ∈ S, s ≤ y := fun S y ↦ by simp [supS, hom_qSetSup, le_iInf_iff]
  have hinf_iff : ∀ (S : Set (UnderlyingOrder α)) (x : UnderlyingOrder α),
      x ≤ infS S ↔ ∀ s ∈ S, x ≤ s := fun S x ↦ by simp [infS, hom_qSetInf, le_iInf_iff]
  exact
    { UnderlyingOrder.partialOrderOfIsSeparated h.isSeparated with
      sSup := supS, sInf := infS
      sup := fun x y ↦ supS {x, y}, inf := fun x y ↦ infS {x, y}
      top := infS ∅, bot := supS ∅
      isLUB_sSup := fun S ↦
        ⟨fun s hs ↦ (hsup_iff S (supS S)).mp le_rfl s hs, fun y hy ↦ (hsup_iff S y).mpr hy⟩
      isGLB_sInf := fun S ↦
        ⟨fun s hs ↦ (hinf_iff S (infS S)).mp le_rfl s hs, fun x hx ↦ (hinf_iff S x).mpr hx⟩
      le_sup_left := fun x y ↦ (hsup_iff {x, y} (supS {x, y})).mp le_rfl x (by simp)
      le_sup_right := fun x y ↦ (hsup_iff {x, y} (supS {x, y})).mp le_rfl y (by simp)
      sup_le := fun x y z hxz hyz ↦ (hsup_iff {x, y} z).mpr (by rintro _ (rfl | rfl) <;> assumption)
      inf_le_left := fun x y ↦ (hinf_iff {x, y} (infS {x, y})).mp le_rfl x (by simp)
      inf_le_right := fun x y ↦ (hinf_iff {x, y} (infS {x, y})).mp le_rfl y (by simp)
      le_inf := fun x y z hxy hxz ↦ (hinf_iff {y, z} x).mpr (by rintro _ (rfl | rfl) <;> assumption)
      le_top := fun x ↦ (hinf_iff ∅ x).mpr (by simp)
      bot_le := fun x ↦ (hsup_iff ∅ x).mpr (by simp) }

theorem UnderlyingOrder.hom_sSup_eq_biInf {α : QOrder Q X} (h : IsCompleteQLattice α)
    (S : Set (UnderlyingOrder α)) (y : UnderlyingOrder α) :
    let _inst := UnderlyingOrder.completeLatticeOfIsCompleteQLattice h
    α (sSup S).val y.val = ⨅ s ∈ S, α s.val y.val := by
  change α (qSetSup α h (UnderlyingOrder.val '' S)) y.val = ⨅ s ∈ S, α s.val y.val
  rw [hom_qSetSup]
  refine le_antisymm
    (le_iInf₂ fun s hs ↦ iInf₂_le s.val (Set.mem_image_of_mem UnderlyingOrder.val hs)) ?_
  exact le_iInf₂ fun v hv ↦ by rcases hv with ⟨s, hs, rfl⟩; exact iInf₂_le s hs

theorem UnderlyingOrder.hom_sInf_eq_biInf {α : QOrder Q X} (h : IsCompleteQLattice α)
    (x : UnderlyingOrder α) (S : Set (UnderlyingOrder α)) :
    let _inst := UnderlyingOrder.completeLatticeOfIsCompleteQLattice h
    α x.val (sInf S).val = ⨅ s ∈ S, α x.val s.val := by
  change α x.val (qSetInf α h (UnderlyingOrder.val '' S)) = ⨅ s ∈ S, α x.val s.val
  rw [hom_qSetInf]
  refine le_antisymm
    (le_iInf₂ fun s hs ↦ iInf₂_le s.val (Set.mem_image_of_mem UnderlyingOrder.val hs)) ?_
  exact le_iInf₂ fun v hv ↦ by rcases hv with ⟨s, hs, rfl⟩; exact iInf₂_le s hs

/-- A map between complete `Q`-lattices preserves `Q`-order if and only if it is monotone on the
underlying orders and satisfies `f(p ↣ x) ≤₀ p ↣ f(x)` for all `p` and `x`. -/
theorem isQOrderPreserving_iff_monotone_and_qCotensor {αX : QOrder Q X} {αY : QOrder Q Y}
    (hX : IsCompleteQLattice αX) (hY : IsCompleteQLattice αY) {f : X → Y} :
    IsQOrderPreserving αX αY f ↔
      (∀ x₁ x₂ : X, (1 : Q) ≤ αX x₁ x₂ → (1 : Q) ≤ αY (f x₁) (f x₂)) ∧
        ∀ (p : Q) (x : X), (1 : Q) ≤ αY (f (qCotensor αX hX p x)) (qCotensor αY hY p (f x)) := by
  constructor
  · intro hf
    refine ⟨fun x₁ x₂ h12 ↦ h12.trans (hf x₁ x₂), fun p x ↦ ?_⟩
    rw [qCotensor_spec, one_le_rightMulResiduation_iff]
    exact (one_le_rightMulResiduation_iff.mp
      ((qCotensor_spec αX hX p (qCotensor αX hX p x) x) ▸ αX.refl_ge_one _)).trans (hf _ x)
  · rintro ⟨hmono, hcot⟩ x₁ x₂
    let p := αX x₁ x₂
    have hf₁ : (1 : Q) ≤ αY (f x₁) (f (qCotensor αX hX p x₂)) :=
      hmono _ _ ((qCotensor_spec αX hX p x₁ x₂).symm ▸ rightMulResiduation_self_ge_one p)
    have hf₁₂ : (1 : Q) ≤ αY (f x₁) (qCotensor αY hY p (f x₂)) :=
      (mul_one 1).symm.trans_le
        ((mul_le_mul' (hcot p x₂) hf₁).trans (αY.trans_mul_le _ _ _))
    rwa [qCotensor_spec, one_le_rightMulResiduation_iff] at hf₁₂

/-- A separated `Q`-order whose underlying preorder admits arbitrary joins and which has all
tensors and cotensors is a complete `Q`-lattice. -/
theorem isCompleteQLattice_of_sSup_and_tensors_cotensors {α : QOrder Q X}
    (hsep : α.IsSeparated)
    (hsup : ∀ S : Set X, ∃ a : X, ∀ z : X, (1 : Q) ≤ α a z ↔ ∀ s ∈ S, (1 : Q) ≤ α s z)
    (htens : ∀ (p : Q) (x : X), ∃ t : X, IsTensor α p x t)
    (hcot : ∀ (p : Q) (y : X), ∃ c : X, IsCotensor α p y c) :
    IsCompleteQLattice α := by
  refine (isCompleteQLattice_iff_isQCocomplete α).mpr ⟨hsep, fun φ ↦ ?_⟩
  let t : X → X := fun x ↦ Classical.choose (htens (φ x) x)
  have ht : ∀ x y : X, α (t x) y = φ x ⇨ᵣ α x y :=
    fun x y ↦ isTensor_iff.mp (Classical.choose_spec (htens (φ x) x)) y
  obtain ⟨a, ha⟩ := hsup (Set.range t)
  refine ⟨a, isWeightedSup_iff.mpr fun y ↦ ?_⟩
  rw [hom_eq_biInf_of_isLUB_of_cotensors hcot ha y, weightOrder_apply]
  refine le_antisymm (le_iInf fun x ↦ (iInf₂_le (t x) (Set.mem_range_self x)).trans (ht x y).le) ?_
  exact le_iInf₂ fun v hv ↦ by
    rcases hv with ⟨x, rfl⟩
    exact (iInf_le (fun z ↦ φ z ⇨ᵣ α z y) x).trans_eq (ht x y).symm

/-- A separated `Q`-order whose `UnderlyingOrder` is a `CompleteLattice` and which has all tensors
and cotensors is a complete `Q`-lattice. -/
theorem isCompleteQLattice_of_completeLattice_and_tensors_cotensors {α : QOrder Q X}
    (hsep : α.IsSeparated)
    (hcl : CompleteLattice (UnderlyingOrder α))
    (hle : hcl.toPreorder = instPreorderUnderlyingOrder α)
    (htens : ∀ (p : Q) (x : X), ∃ t : X, IsTensor α p x t)
    (hcot : ∀ (p : Q) (y : X), ∃ c : X, IsCotensor α p y c) :
    IsCompleteQLattice α := by
  refine isCompleteQLattice_of_sSup_and_tensors_cotensors hsep (fun S ↦ ?_) htens hcot
  let S' : Set (UnderlyingOrder α) := UnderlyingOrder.ofVal '' S
  refine ⟨(@sSup (UnderlyingOrder α) hcl.toSupSet S').val, fun z ↦ ?_⟩
  have hiff : ∀ u v : UnderlyingOrder α, @LE.le _ hcl.toLE u v ↔ (1 : Q) ≤ α u.val v.val := by
    intro u v
    have hpre : @LE.le _ hcl.toPreorder.toLE u v ↔ (1 : Q) ≤ α u.val v.val := by rw [hle]; rfl
    exact hpre
  rw [← hiff _ ⟨z⟩]
  exact ⟨fun hz s hs ↦ (hiff ⟨s⟩ ⟨z⟩).mp
      (@le_trans _ hcl.toPreorder _ _ _
        ((hcl.isLUB_sSup S').1 (Set.mem_image_of_mem _ hs)) hz),
    fun hz ↦ (hcl.isLUB_sSup S').2 fun u ⟨s, hs, hu⟩ ↦ hu ▸ (hiff ⟨s⟩ ⟨z⟩).mpr (hz s hs)⟩

/-- Completeness criterion: a `Q`-order is a complete `Q`-lattice if and only if it is separated,
its underlying order admits arbitrary joins, and all tensors and cotensors exist. -/
theorem isCompleteQLattice_iff_sSup_and_tensors_cotensors (α : QOrder Q X) :
    IsCompleteQLattice α ↔
      α.IsSeparated ∧
        (∀ S : Set X, ∃ a : X, ∀ z : X, (1 : Q) ≤ α a z ↔ ∀ s ∈ S, (1 : Q) ≤ α s z) ∧
        (∀ (p : Q) (x : X), ∃ t : X, IsTensor α p x t) ∧
        (∀ (p : Q) (y : X), ∃ c : X, IsCotensor α p y c) := by
  refine ⟨fun h ↦ ⟨h.isSeparated, fun S ↦ ⟨qSetSup α h S, fun z ↦ ?_⟩,
    exists_isTensor_of_isQCocomplete h.isQCocomplete,
    exists_isCotensor_of_isQComplete h.isQComplete⟩,
    fun ⟨hsep, hsup, htens, hcot⟩ ↦
      isCompleteQLattice_of_sSup_and_tensors_cotensors hsep hsup htens hcot⟩
  simp only [hom_qSetSup, le_iInf_iff]

end TensorsAndCotensors

end Papers.arxiv_2102_02939
