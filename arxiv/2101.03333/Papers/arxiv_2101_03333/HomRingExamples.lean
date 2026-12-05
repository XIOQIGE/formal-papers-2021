module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_03333.HomRingBridge

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hom-Ring Homomorphisms, Subrings, Centers, and Examples

Formalization of the remaining portions of Section 6.1 and Section 6.2 of Basdouri, Chouaibi,
Makhlouf, and Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2516–2600).

## Main declarations

- `WeakHomRingHom`, `HomRingHomType1`, `HomRingHomType2`, `HomRingEquivType1`,
  `HomRingEquivType2`, `CompatRingType1.toTwistHomRingType1Equiv`: Hom-ring homomorphisms,
  isomorphisms, and the canonical isomorphism `A ≃ᵣ₁ (CompatRingType1 A)_{α, α}`.
- `HomSubringType1`, `HomSubringType2`, `HomRingType1.center`, `HomRingType2.twistedCenter`:
  Hom-subrings and centers (`Z(A)` and `Z'(A)`).
- `EndComp`, `endComp_homRingType1_iff`, `ZMod3NegHomGroup`, `zmod3Neg_endComp_twist_mul_ne`,
  `zmod3Neg_end_mul_eq_zero`, `CompatEndIdHomRing`, `CompatEndAlphaHomRing`: endomorphism
  Hom-ring obstruction (`α_{End}` vs `∘`) and conjugation-repaired Hom-rings.
- `mvPolyEnd`, `MvPolyHomRing`, `mvPolyHomRing_add_eq_sum`, `mvPolyHomRing_mul_eq_sum`,
  `groupRingEnd`, `TwistedGroupHomRing`, `twistedGroupHomRing_single_ops`: polynomial and
  twisted group-ring Hom-rings.

## Source correspondence

- Section 6.1 (lines 2516–2569): `WeakHomRingHom`, `HomRingHomType1`, `HomRingHomType2`,
  `HomRingEquivType1`, `HomRingEquivType2`, `HomSubringType1`, `HomSubringType2`,
  `HomRingType1.center`, `HomRingType2.twistedCenter`.
- Section 6.2 (lines 2570–2600): `EndComp`, `endComp_homRingType1_iff`, `CompatEndIdHomRing`,
  `CompatEndAlphaHomRing`, `mvPolyEnd`, `MvPolyHomRing`, `groupRingEnd`, `TwistedGroupHomRing`.

## Formalization notes

- Section 6.2 Proposition (lines 2571–2581) claims `End(A)` with pointwise `+`, `∘`,
  `α_{End}(f) = α_A ∘ f`, and `β = id` is a Hom-ring of type (1) for every regular abelian
  Hom-group `A`. Since `f` commutes with `α_A`, `(α_{End} f ∘ α_{End} g)(x) = α_A^2(f(g(x)))`
  whereas `α_{End}(f ∘ g)(x) = α_A(f(g(x)))`. On `ZMod3NegHomGroup`, `α_{End}(id ∘ id) ≠
  α_{End}(id) ∘ α_{End}(id)` (`zmod3Neg_endComp_twist_mul_ne`), and any `HomRingType1` product
  extending `End(ZMod3NegHomGroup)` vanishes identically (`zmod3Neg_end_mul_eq_zero`). Repair:
  `EndComp A` is a Hom-ring of type (1) iff `α_A = id` (`endComp_homRingType1_iff`); conjugating
  `AddMonoid.End (RegularCompatAddGroup A)` by `α'` yields valid unitary Hom-rings
  `CompatEndIdHomRing A` and `CompatEndAlphaHomRing A`.
- Section 6.2 (lines 2583–2598): polynomial Hom-rings `MvPolyHomRing α p` and twisted group-rings
  `TwistedGroupHomRing K α` require `α` to be a ring endomorphism preserving the base ring and a
  group homomorphism `G →* G`, with `(g * h)` rather than `a_g b_g` in the twisted group product.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

section HomomorphismsSubringsCenters

/-- A weak homomorphism between Hom-rings preserves addition and multiplication. -/
@[ext]
structure WeakHomRingHom (A : Type u) (B : Type v) [Add A] [Mul A] [Add B] [Mul B] where
  /-- Underlying function. -/
  toFun : A → B
  /-- Preservation of addition. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y

instance {A : Type u} {B : Type v} [Add A] [Mul A] [Add B] [Mul B] :
    FunLike (WeakHomRingHom A B) A B where
  coe := WeakHomRingHom.toFun; coe_injective f g h := by cases f; cases g; congr

/-- A homomorphism of unitary Hom-rings of type (1) preserves `0`, `1`, `+`, `*`, `α`, and `β`. -/
@[ext]
structure HomRingHomType1 (A : Type u) (B : Type v)
    [UnitaryHomRingType1 A] [UnitaryHomRingType1 B] where
  /-- Underlying function. -/
  toFun : A → B
  /-- Preservation of `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of `+`. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Preservation of `*`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Intertwining of `α`. -/
  map_twist' : ∀ x : A, toFun (AddHomGroup.twist x) = AddHomGroup.twist (toFun x)
  /-- Intertwining of `β`. -/
  map_mulTwist' : ∀ x : A, toFun (HomRingType1.mulTwist x) = HomRingType1.mulTwist (toFun x)

/-- A homomorphism of unitary Hom-rings of type (2) preserves `0`, `1`, `+`, `*`, `α`, and `β`. -/
@[ext]
structure HomRingHomType2 (A : Type u) (B : Type v)
    [UnitaryHomRingType2 A] [UnitaryHomRingType2 B] where
  /-- Underlying function. -/
  toFun : A → B
  /-- Preservation of `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of `+`. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Preservation of `*`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Intertwining of `α`. -/
  map_twist' : ∀ x : A, toFun (AddHomGroup.twist x) = AddHomGroup.twist (toFun x)
  /-- Intertwining of `β`. -/
  map_mulTwist' : ∀ x : A, toFun (HomRingType2.mulTwist x) = HomRingType2.mulTwist (toFun x)

@[inherit_doc] scoped infixr:25 " →ᵣ₁ " => HomRingHomType1
@[inherit_doc] scoped infixr:25 " →ᵣ₂ " => HomRingHomType2

namespace HomRingHomType1
/-- Identity Hom-ring homomorphism of type (1). -/
@[expose] def id (A : Type u) [UnitaryHomRingType1 A] : A →ᵣ₁ A :=
  ⟨_root_.id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
section Basic
variable {A : Type u} {B : Type v} {C : Type w}
  [UnitaryHomRingType1 A] [UnitaryHomRingType1 B] [UnitaryHomRingType1 C]
instance : FunLike (A →ᵣ₁ B) A B where
  coe := HomRingHomType1.toFun; coe_injective f g h := by cases f; cases g; congr
@[simp] theorem map_zero (f : A →ᵣ₁ B) : f 0 = 0 := f.map_zero'
@[simp] theorem map_one (f : A →ᵣ₁ B) : f 1 = 1 := f.map_one'
@[simp] theorem map_add (f : A →ᵣ₁ B) (x y : A) : f (x + y) = f x + f y := f.map_add' x y
@[simp] theorem map_mul (f : A →ᵣ₁ B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y
@[simp] theorem map_twist (f : A →ᵣ₁ B) (x : A) :
    f (AddHomGroup.twist x) = AddHomGroup.twist (f x) := f.map_twist' x
@[simp] theorem map_mulTwist (f : A →ᵣ₁ B) (x : A) :
    f (HomRingType1.mulTwist x) = HomRingType1.mulTwist (f x) := f.map_mulTwist' x
/-- Underlying additive Hom-group homomorphism of a `HomRingHomType1`. -/
@[expose] def toAddHomGroupHom (f : A →ᵣ₁ B) : A →ₐₕ B := ⟨f, f.map_add, f.map_twist⟩
/-- Underlying weak Hom-ring homomorphism of a `HomRingHomType1`. -/
@[expose] def toWeakHomRingHom (f : A →ᵣ₁ B) : WeakHomRingHom A B := ⟨f, f.map_add, f.map_mul⟩
/-- Composition of Hom-ring homomorphisms of type (1). -/
@[expose] def comp (g : B →ᵣ₁ C) (f : A →ᵣ₁ B) : A →ᵣ₁ C :=
  ⟨fun x => g (f x), by simp, by simp, fun _ _ => by simp, fun _ _ => by simp,
    fun _ => by simp, fun _ => by simp⟩
end Basic
end HomRingHomType1

namespace HomRingHomType2
variable {A : Type u} {B : Type v} [UnitaryHomRingType2 A] [UnitaryHomRingType2 B]
instance : FunLike (A →ᵣ₂ B) A B where
  coe := HomRingHomType2.toFun; coe_injective f g h := by cases f; cases g; congr
@[simp] theorem map_zero (f : A →ᵣ₂ B) : f 0 = 0 := f.map_zero'
@[simp] theorem map_one (f : A →ᵣ₂ B) : f 1 = 1 := f.map_one'
@[simp] theorem map_add (f : A →ᵣ₂ B) (x y : A) : f (x + y) = f x + f y := f.map_add' x y
@[simp] theorem map_mul (f : A →ᵣ₂ B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y
@[simp] theorem map_twist (f : A →ᵣ₂ B) (x : A) :
    f (AddHomGroup.twist x) = AddHomGroup.twist (f x) := f.map_twist' x
@[simp] theorem map_mulTwist (f : A →ᵣ₂ B) (x : A) :
    f (HomRingType2.mulTwist x) = HomRingType2.mulTwist (f x) := f.map_mulTwist' x
/-- Underlying weak Hom-ring homomorphism of a `HomRingHomType2`. -/
@[expose] def toWeakHomRingHom (f : A →ᵣ₂ B) : WeakHomRingHom A B := ⟨f, f.map_add, f.map_mul⟩
end HomRingHomType2

/-- Isomorphism of unitary Hom-rings of type (1). -/
structure HomRingEquivType1 (A : Type u) (B : Type v)
    [UnitaryHomRingType1 A] [UnitaryHomRingType1 B] extends A ≃ B where
  /-- Forward map preserves `0`. -/
  map_zero' : toFun 0 = 0
  /-- Forward map preserves `1`. -/
  map_one' : toFun 1 = 1
  /-- Forward map preserves addition. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Forward map preserves multiplication. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Forward map intertwines `α`. -/
  map_twist' : ∀ x : A, toFun (AddHomGroup.twist x) = AddHomGroup.twist (toFun x)
  /-- Forward map intertwines `β`. -/
  map_mulTwist' : ∀ x : A, toFun (HomRingType1.mulTwist x) = HomRingType1.mulTwist (toFun x)

/-- Isomorphism of unitary Hom-rings of type (2). -/
structure HomRingEquivType2 (A : Type u) (B : Type v)
    [UnitaryHomRingType2 A] [UnitaryHomRingType2 B] extends A ≃ B where
  /-- Forward map preserves `0`. -/
  map_zero' : toFun 0 = 0
  /-- Forward map preserves `1`. -/
  map_one' : toFun 1 = 1
  /-- Forward map preserves addition. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Forward map preserves multiplication. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Forward map intertwines `α`. -/
  map_twist' : ∀ x : A, toFun (AddHomGroup.twist x) = AddHomGroup.twist (toFun x)
  /-- Forward map intertwines `β`. -/
  map_mulTwist' : ∀ x : A, toFun (HomRingType2.mulTwist x) = HomRingType2.mulTwist (toFun x)

@[inherit_doc] scoped infixl:25 " ≃ᵣ₁ " => HomRingEquivType1
@[inherit_doc] scoped infixl:25 " ≃ᵣ₂ " => HomRingEquivType2

namespace HomRingEquivType1
variable {A : Type u} {B : Type v} [UnitaryHomRingType1 A] [UnitaryHomRingType1 B]
instance : EquivLike (A ≃ᵣ₁ B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁ with | mk f₁ _ _ _ _ _ _ => cases e₂ with | mk f₂ _ _ _ _ _ _ =>
    cases f₁; cases f₂; cases h₁; cases h₂; rfl
/-- View a Hom-ring isomorphism of type (1) as a Hom-ring homomorphism. -/
@[expose] def toHomRingHomType1 (e : A ≃ᵣ₁ B) : A →ᵣ₁ B :=
  ⟨e.toFun, e.map_zero', e.map_one', e.map_add', e.map_mul', e.map_twist', e.map_mulTwist'⟩
/-- Construct a Hom-ring isomorphism of type (1) from a bijective homomorphism. -/
noncomputable def ofBijective (f : A →ᵣ₁ B) (hf : Bijective f) : A ≃ᵣ₁ B :=
  { Equiv.ofBijective f hf with
    map_zero' := f.map_zero', map_one' := f.map_one', map_add' := f.map_add',
    map_mul' := f.map_mul', map_twist' := f.map_twist', map_mulTwist' := f.map_mulTwist' }
/-- Inverse of a Hom-ring isomorphism of type (1). -/
def symm (e : A ≃ᵣ₁ B) : B ≃ᵣ₁ A where
  toEquiv := e.toEquiv.symm
  map_zero' := e.toEquiv.injective (by
    change e.toFun (e.invFun 0) = e.toFun 0; rw [e.right_inv, e.map_zero'])
  map_one' := e.toEquiv.injective (by
    change e.toFun (e.invFun 1) = e.toFun 1; rw [e.right_inv, e.map_one'])
  map_add' x y := e.toEquiv.injective (by
    change e.toFun (e.invFun (x + y)) = e.toFun (e.invFun x + e.invFun y)
    rw [e.map_add', e.right_inv, e.right_inv, e.right_inv])
  map_mul' x y := e.toEquiv.injective (by
    change e.toFun (e.invFun (x * y)) = e.toFun (e.invFun x * e.invFun y)
    rw [e.map_mul', e.right_inv, e.right_inv, e.right_inv])
  map_twist' x := e.toEquiv.injective (by
    change e.toFun (e.invFun (AddHomGroup.twist x)) = e.toFun (AddHomGroup.twist (e.invFun x))
    rw [e.map_twist', e.right_inv, e.right_inv])
  map_mulTwist' x := e.toEquiv.injective (by
    change e.toFun (e.invFun (HomRingType1.mulTwist x)) =
      e.toFun (HomRingType1.mulTwist (e.invFun x))
    rw [e.map_mulTwist', e.right_inv, e.right_inv])
end HomRingEquivType1

/-- Every unitary regular `α`-Hom-ring of type (1) is canonically isomorphic to the twist
Hom-ring of its compatible ring `CompatRingType1 A` along `alphaRingEquiv A`. -/
@[expose] noncomputable def CompatRingType1.toTwistHomRingType1Equiv (A : Type u)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A] :
    A ≃ᵣ₁ TwistHomRingType1
      (CompatRingType1.alphaRingEquiv A).toRingHom
      (CompatRingType1.alphaRingEquiv A).toRingHom where
  toFun a := ⟨⟨a⟩⟩; invFun x := x.val.val; left_inv _ := rfl
  right_inv x := by cases x with | mk u => cases u; rfl
  map_zero' := rfl; map_one' := rfl
  map_add' x y := by
    apply TwistHomRingType1.ext; apply CompatRingType1.ext
    change x + y = AddHomGroup.twist ((AddHomGroup.twistEquiv A).symm (x + y))
    rw [AddHomGroup.twist_twistEquiv_symm]
  map_mul' x y := by
    apply TwistHomRingType1.ext; apply CompatRingType1.ext
    change x * y = AddHomGroup.twist ((HomRingType1.mulTwistEquiv A).symm (x * y))
    rw [← HomRingType1.mulTwist_eq_twist_apply, HomRingType1.mulTwist_mulTwistEquiv_symm]
  map_twist' _ := rfl
  map_mulTwist' x := by
    apply TwistHomRingType1.ext; apply CompatRingType1.ext
    exact HomRingType1.mulTwist_eq_twist_apply x

/-- A Hom-subring of a unitary Hom-ring of type (1). -/
structure HomSubringType1 (A : Type u) [UnitaryHomRingType1 A] extends AddHomSubgroup A where
  /-- Closure under `1`. -/
  one_mem' : (1 : A) ∈ carrier
  /-- Closure under multiplication. -/
  mul_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier

/-- A Hom-subring of a unitary Hom-ring of type (2). -/
structure HomSubringType2 (A : Type u) [UnitaryHomRingType2 A] extends AddHomSubgroup A where
  /-- Closure under `1`. -/
  one_mem' : (1 : A) ∈ carrier
  /-- Closure under multiplication. -/
  mul_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier

namespace HomSubringType1
variable {A : Type u} [UnitaryHomRingType1 A]
instance : SetLike (HomSubringType1 A) A where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    cases S₁ with | mk g₁ _ _ => cases S₂ with | mk g₂ _ _ => cases g₁; cases g₂; cases h; rfl
@[ext] theorem ext {S₁ S₂ : HomSubringType1 A} (h : ∀ x : A, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
theorem zero_mem (S : HomSubringType1 A) : (0 : A) ∈ S := S.zero_mem'
theorem one_mem (S : HomSubringType1 A) : (1 : A) ∈ S := S.one_mem'
theorem add_mem {S : HomSubringType1 A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  S.add_mem' ha hb
theorem neg_mem {S : HomSubringType1 A} {a : A} (ha : a ∈ S) : -a ∈ S := S.neg_mem' ha
theorem mul_mem {S : HomSubringType1 A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S :=
  S.mul_mem' ha hb
/-- Every Hom-subring of type (1) is closed under `α`. -/
theorem twist_mem {S : HomSubringType1 A} {a : A} (ha : a ∈ S) : AddHomGroup.twist a ∈ S :=
  S.toAddHomSubgroup.twist_mem ha
/-- Every Hom-subring of type (1) is closed under `β`. -/
theorem mulTwist_mem {S : HomSubringType1 A} {a : A} (ha : a ∈ S) :
    HomRingType1.mulTwist a ∈ S := by
  rw [← HomRingType1.one_mul_eq]; exact S.mul_mem S.one_mem ha

instance (S : HomSubringType1 A) : Add S := ⟨fun x y => ⟨x.1 + y.1, S.add_mem x.2 y.2⟩⟩
instance (S : HomSubringType1 A) : Zero S := ⟨⟨0, S.zero_mem⟩⟩
instance (S : HomSubringType1 A) : Neg S := ⟨fun x => ⟨-x.1, S.neg_mem x.2⟩⟩
instance (S : HomSubringType1 A) : One S := ⟨⟨1, S.one_mem⟩⟩
instance (S : HomSubringType1 A) : Mul S := ⟨fun x y => ⟨x.1 * y.1, S.mul_mem x.2 y.2⟩⟩
instance (S : HomSubringType1 A) : AddHomGroup S := S.toAddHomSubgroup.instAddHomGroup
instance instUnitaryHomRingType1 (S : HomSubringType1 A) : UnitaryHomRingType1 S where
  add_comm _ _ := Subtype.ext (AddHomGroup.add_comm_eq _ _)
  mulTwist x := ⟨HomRingType1.mulTwist x.1, S.mulTwist_mem x.2⟩
  mulTwist_add _ _ := Subtype.ext (HomRingType1.mulTwist_add_eq _ _)
  twist_comm_mulTwist _ := Subtype.ext (HomRingType1.twist_comm_mulTwist_eq _)
  twist_mul _ _ := Subtype.ext (HomRingType1.twist_mul_eq _ _)
  mulTwist_mul _ _ := Subtype.ext (HomRingType1.mulTwist_mul_eq _ _)
  mul_hom_assoc _ _ _ := Subtype.ext (HomRingType1.mul_hom_assoc_eq _ _ _)
  left_hom_distrib _ _ _ := Subtype.ext (HomRingType1.left_hom_distrib_eq _ _ _)
  right_hom_distrib _ _ _ := Subtype.ext (HomRingType1.right_hom_distrib_eq _ _ _)
  mul_one_hom _ := Subtype.ext (HomRingType1.mul_one_eq _)
  one_mul_hom _ := Subtype.ext (HomRingType1.one_mul_eq _)
  twist_one := Subtype.ext HomRingType1.twist_one_eq
  mulTwist_one := Subtype.ext HomRingType1.mulTwist_one_eq
/-- Canonical inclusion homomorphism `S →ᵣ₁ A` of a Hom-subring of type (1). -/
@[expose] def subtype (S : HomSubringType1 A) : S →ᵣ₁ A :=
  ⟨Subtype.val, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
@[simp] theorem subtype_apply {S : HomSubringType1 A} (x : S) : S.subtype x = x.1 := rfl
end HomSubringType1

namespace HomSubringType2
variable {A : Type u} [UnitaryHomRingType2 A]
instance : SetLike (HomSubringType2 A) A where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    cases S₁ with | mk g₁ _ _ => cases S₂ with | mk g₂ _ _ => cases g₁; cases g₂; cases h; rfl
@[ext] theorem ext {S₁ S₂ : HomSubringType2 A} (h : ∀ x : A, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
theorem zero_mem (S : HomSubringType2 A) : (0 : A) ∈ S := S.zero_mem'
theorem one_mem (S : HomSubringType2 A) : (1 : A) ∈ S := S.one_mem'
theorem add_mem {S : HomSubringType2 A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  S.add_mem' ha hb
theorem neg_mem {S : HomSubringType2 A} {a : A} (ha : a ∈ S) : -a ∈ S := S.neg_mem' ha
theorem mul_mem {S : HomSubringType2 A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S :=
  S.mul_mem' ha hb
/-- Every Hom-subring of type (2) is closed under `α`. -/
theorem twist_mem {S : HomSubringType2 A} {a : A} (ha : a ∈ S) : AddHomGroup.twist a ∈ S :=
  S.toAddHomSubgroup.twist_mem ha
/-- Every Hom-subring of type (2) is closed under `β`. -/
theorem mulTwist_mem {S : HomSubringType2 A} {a : A} (ha : a ∈ S) :
    HomRingType2.mulTwist a ∈ S := by
  rw [← HomRingType2.mul_one_eq]; exact S.mul_mem ha S.one_mem

instance (S : HomSubringType2 A) : Add S := ⟨fun x y => ⟨x.1 + y.1, S.add_mem x.2 y.2⟩⟩
instance (S : HomSubringType2 A) : Zero S := ⟨⟨0, S.zero_mem⟩⟩
instance (S : HomSubringType2 A) : Neg S := ⟨fun x => ⟨-x.1, S.neg_mem x.2⟩⟩
instance (S : HomSubringType2 A) : One S := ⟨⟨1, S.one_mem⟩⟩
instance (S : HomSubringType2 A) : Mul S := ⟨fun x y => ⟨x.1 * y.1, S.mul_mem x.2 y.2⟩⟩
instance (S : HomSubringType2 A) : AddHomGroup S := S.toAddHomSubgroup.instAddHomGroup
instance instUnitaryHomRingType2 (S : HomSubringType2 A) : UnitaryHomRingType2 S where
  add_comm _ _ := Subtype.ext (AddHomGroup.add_comm_eq _ _)
  mulTwist x := ⟨HomRingType2.mulTwist x.1, S.mulTwist_mem x.2⟩
  mulTwist_add _ _ := Subtype.ext (HomRingType2.mulTwist_add_eq _ _)
  twist_comm_mulTwist _ := Subtype.ext (HomRingType2.twist_comm_mulTwist_eq _)
  twist_mul _ _ := Subtype.ext (HomRingType2.twist_mul_eq _ _)
  mulTwist_mul _ _ := Subtype.ext (HomRingType2.mulTwist_mul_eq _ _)
  mul_hom_assoc2 x y z := by
    have ht : ∀ (n : ℕ) (u : S), (((AddHomGroup.twist : S → S)^[n] u : S) : A) =
        AddHomGroup.twist^[n] u.1 := fun n u => by
      induction n generalizing u with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', AddHomSubgroup.coe_twist, ih,
            Function.iterate_succ_apply']
    let stepM : S → S := fun w => ⟨HomRingType2.mulTwist w.1, S.mulTwist_mem w.2⟩
    have hm : ∀ (n : ℕ) (u : S), ((stepM^[n] u : S) : A) = HomRingType2.mulTwist^[n] u.1 :=
      fun n u => by
        induction n generalizing u with
        | zero => rfl
        | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact congrArg HomRingType2.mulTwist (ih u)
    apply Subtype.ext
    change HomRingType2.mulTwist (((AddHomGroup.twist : S → S)^[2] x : S) : A) *
        (HomRingType2.mulTwist (AddHomGroup.twist y.1) * ((stepM^[2] z : S) : A)) =
      ((((AddHomGroup.twist : S → S)^[2] x : S) : A) *
        HomRingType2.mulTwist (AddHomGroup.twist y.1)) *
          ((stepM^[2] ⟨AddHomGroup.twist z.1, S.twist_mem z.2⟩ : S) : A)
    rw [ht 2 x, hm 2 z, hm 2 ⟨AddHomGroup.twist z.1, S.twist_mem z.2⟩]
    exact HomRingType2.mul_hom_assoc2 x.1 y.1 z.1
  left_hom_distrib2 _ _ _ := Subtype.ext (HomRingType2.left_hom_distrib2 _ _ _)
  right_hom_distrib2 _ _ _ := Subtype.ext (HomRingType2.right_hom_distrib2 _ _ _)
  mul_one_hom2 _ := Subtype.ext (HomRingType2.mul_one_eq _)
  one_mul_hom2 _ := Subtype.ext (HomRingType2.one_mul_eq _)
  twist_one2 := Subtype.ext HomRingType2.twist_one_eq
  mulTwist_one2 := Subtype.ext HomRingType2.mulTwist_one_eq
/-- Canonical inclusion homomorphism `S →ᵣ₂ A` of a Hom-subring of type (2). -/
@[expose] def subtype (S : HomSubringType2 A) : S →ᵣ₂ A :=
  ⟨Subtype.val, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
@[simp] theorem subtype_apply {S : HomSubringType2 A} (x : S) : S.subtype x = x.1 := rfl
end HomSubringType2

/-- The center `Z(A)` of a unitary regular Hom-ring of type (1) is a Hom-subring of `A`. -/
def HomRingType1.center (A : Type u) [UnitaryHomRingType1 A] [IsRegularHomRingType1 A] :
    HomSubringType1 A where
  carrier := {x : A | ∀ a : A, x * a = a * x}
  zero_mem' _ := by simp
  one_mem' _ := by simp
  add_mem' {x y} hx hy a := by
    let u := (AddHomGroup.twistEquiv A).symm a
    calc (x + y) * a = (x + y) * AddHomGroup.twist u := by simp [u]
    _ = x * u + y * u := HomRingType1.right_hom_distrib_eq u x y
    _ = u * x + u * y := by rw [hx u, hy u]
    _ = AddHomGroup.twist u * (x + y) := (HomRingType1.left_hom_distrib_eq u x y).symm
    _ = a * (x + y) := by simp [u]
  neg_mem' {x} hx a := by rw [HomRingType1.neg_mul, hx a, ← HomRingType1.mul_neg]
  mul_mem' {x y} hx hy a := by
    let u := (HomRingType1.mulTwistEquiv A).symm a
    calc (x * y) * a = (x * y) * HomRingType1.mulTwist u := by simp [u]
    _ = HomRingType1.mulTwist x * (y * u) := (HomRingType1.mul_hom_assoc_eq x y u).symm
    _ = HomRingType1.mulTwist x * (u * y) := by rw [hy u]
    _ = (x * u) * HomRingType1.mulTwist y := HomRingType1.mul_hom_assoc_eq x u y
    _ = (u * x) * HomRingType1.mulTwist y := by rw [hx u]
    _ = HomRingType1.mulTwist u * (x * y) := (HomRingType1.mul_hom_assoc_eq u x y).symm
    _ = a * (x * y) := by simp [u]

@[simp] theorem HomRingType1.mem_center {A : Type u}
    [UnitaryHomRingType1 A] [IsRegularHomRingType1 A] {x : A} :
    x ∈ HomRingType1.center A ↔ ∀ a : A, x * a = a * x := Iff.rfl

/-- The twisted center `Z'(A) = {x : A | ∀ a, x * β a = α a * x}` of a unitary regular Hom-ring
of type (2) is a Hom-subring of `A`. -/
def HomRingType2.twistedCenter (A : Type u) [UnitaryHomRingType2 A] [IsRegularHomRingType2 A] :
    HomSubringType2 A where
  carrier := {x : A | ∀ a : A, x * HomRingType2.mulTwist a = AddHomGroup.twist a * x}
  zero_mem' _ := by simp
  one_mem' _ := by simp [HomRingType2.twist_comm_mulTwist_eq]
  add_mem' {x y} hx hy a := by
    let a₀ := (AddHomGroup.twistEquiv A).symm a
    have hβ : HomRingType2.mulTwist a = AddHomGroup.twist (HomRingType2.mulTwist a₀) := by
      rw [HomRingType2.twist_comm_mulTwist_eq, AddHomGroup.twist_twistEquiv_symm]
    calc (x + y) * HomRingType2.mulTwist a
        = (x + y) * AddHomGroup.twist (HomRingType2.mulTwist a₀) := by rw [hβ]
    _ = x * HomRingType2.mulTwist a₀ + y * HomRingType2.mulTwist a₀ :=
          (HomRingType2.lemma_ring2 (HomRingType2.mulTwist a₀) x y).2.2.2
    _ = AddHomGroup.twist a₀ * x + AddHomGroup.twist a₀ * y := by rw [hx a₀, hy a₀]
    _ = a * x + a * y := by simp [a₀]
    _ = AddHomGroup.twist a * (x + y) := (HomRingType2.lemma_ring2 a x y).2.2.1.symm
  neg_mem' {x} hx a := by rw [HomRingType2.neg_mul, hx a, ← HomRingType2.mul_neg]
  mul_mem' {x y} hx hy a := by
    let a₀ := (AddHomGroup.twistEquiv A).symm a
    let b₀ := (HomRingType2.mulTwistEquiv A).symm a
    calc (x * y) * HomRingType2.mulTwist a
        = HomRingType2.mulTwist x * (y * HomRingType2.mulTwist a₀) :=
          (HomRingType2.lemma_ring2 x y a).2.1
    _ = HomRingType2.mulTwist x * (AddHomGroup.twist a₀ * y) := by rw [hy a₀]
    _ = HomRingType2.mulTwist x * (a * y) := by simp [a₀]
    _ = (x * a) * AddHomGroup.twist y := (HomRingType2.lemma_ring2 x a y).1
    _ = (x * HomRingType2.mulTwist b₀) * AddHomGroup.twist y := by simp [b₀]
    _ = (AddHomGroup.twist b₀ * x) * AddHomGroup.twist y := by rw [hx b₀]
    _ = HomRingType2.mulTwist (AddHomGroup.twist b₀) * (x * y) :=
          (HomRingType2.lemma_ring2 (AddHomGroup.twist b₀) x y).1.symm
    _ = AddHomGroup.twist (HomRingType2.mulTwist b₀) * (x * y) := by
          rw [HomRingType2.twist_comm_mulTwist_eq]
    _ = AddHomGroup.twist a * (x * y) := by simp [b₀]

@[simp] theorem HomRingType2.mem_twistedCenter {A : Type u}
    [UnitaryHomRingType2 A] [IsRegularHomRingType2 A] {x : A} :
    x ∈ HomRingType2.twistedCenter A ↔
      ∀ a : A, x * HomRingType2.mulTwist a = AddHomGroup.twist a * x := Iff.rfl

end HomomorphismsSubringsCenters

section Examples

/-- Wrapper equipping `A →ₐₕ A` with its canonical pointwise additive Hom-group structure
(`α_{End} f = α_A ∘ f`) together with untwisted composition `f * g = f.comp g` and `1 = id`. -/
@[ext]
structure EndComp (A : Type u) [AddHomGroup A] where
  /-- Underlying additive Hom-group endomorphism. -/
  toHom : A →ₐₕ A

namespace EndComp
instance instZero {A : Type u} [AddHomGroup A] : Zero (EndComp A) := ⟨⟨0⟩⟩
instance instMul {A : Type u} [AddHomGroup A] : Mul (EndComp A) :=
  ⟨fun f g => ⟨f.toHom.comp g.toHom⟩⟩
instance instOne {A : Type u} [AddHomGroup A] : One (EndComp A) := ⟨⟨AddHomGroupHom.id A⟩⟩
@[simp] theorem toHom_zero {A : Type u} [AddHomGroup A] : (0 : EndComp A).toHom = 0 := rfl
@[simp] theorem toHom_mul {A : Type u} [AddHomGroup A] (f g : EndComp A) :
    (f * g).toHom = f.toHom.comp g.toHom := rfl
@[simp] theorem toHom_one {A : Type u} [AddHomGroup A] :
    (1 : EndComp A).toHom = AddHomGroupHom.id A := rfl
section RegularComm
variable {A : Type u} [AddHomGroup A] [IsRegularAddHomGroup A] [IsAddCommHomGroup A]
instance instAdd : Add (EndComp A) := ⟨fun f g => ⟨f.toHom + g.toHom⟩⟩
instance instNeg : Neg (EndComp A) := ⟨fun f => ⟨-f.toHom⟩⟩
instance instAddHomGroup : AddHomGroup (EndComp A) where
  twist f := ⟨AddHomGroup.twist f.toHom⟩
  add_hom_assoc _ _ _ := EndComp.ext (AddHomGroup.add_hom_assoc_eq _ _ _)
  map_add _ _ := EndComp.ext (AddHomGroup.map_add_twist _ _)
  add_zero _ := EndComp.ext (AddHomGroup.add_zero_eq _)
  zero_add _ := EndComp.ext (AddHomGroup.zero_add_eq _)
  map_zero := EndComp.ext AddHomGroup.map_zero_twist
  add_neg_rev _ _ := EndComp.ext (AddHomGroup.add_neg_rev_eq _ _)
  exists_neg_index _ :=
    ⟨0, EndComp.ext (AddHomGroup.add_neg_self _), EndComp.ext (AddHomGroup.neg_add_self _)⟩
instance : IsAddCommHomGroup (EndComp A) :=
  ⟨fun _ _ => EndComp.ext (AddHomGroup.add_comm_eq _ _)⟩
instance : IsRegularAddHomGroup (EndComp A) where
  bijective_twist :=
    ⟨fun _ _ h => EndComp.ext (AddHomGroup.twist_injective (congrArg EndComp.toHom h)),
      fun f => let ⟨g, hg⟩ := AddHomGroup.twist_surjective (G := A →ₐₕ A) f.toHom
        ⟨⟨g⟩, EndComp.ext hg⟩⟩
@[simp] theorem toHom_add (f g : EndComp A) : (f + g).toHom = f.toHom + g.toHom := rfl
@[simp] theorem toHom_neg (f : EndComp A) : (-f).toHom = -f.toHom := rfl
@[simp] theorem toHom_twist (f : EndComp A) :
    (AddHomGroup.twist f).toHom = AddHomGroup.twist f.toHom := rfl
end RegularComm
end EndComp

/-- Characterization of untwisted endomorphism composition: `EndComp A` admits a `HomRingType1`
structure (for any `β`, and in particular `β = id`) iff `α_A = id`. -/
theorem endComp_homRingType1_iff (A : Type u)
    [AddHomGroup A] [IsRegularAddHomGroup A] [IsAddCommHomGroup A] :
    (∃ h : HomRingType1 (EndComp A),
        h.toAddHomGroup = EndComp.instAddHomGroup ∧ h.toMul = EndComp.instMul) ↔
      ∀ x : A, AddHomGroup.twist x = x := by
  constructor
  · rintro ⟨h, hadd, hmul⟩ x
    have htm := @HomRingType1.twist_mul_eq _ h 1 1
    have htw1 : @AddHomGroup.twist (EndComp A) h.toAddHomGroup
        (@HMul.hMul _ _ _ (@instHMul _ h.toMul) (1 : EndComp A) (1 : EndComp A)) =
        AddHomGroup.twist ((1 : EndComp A) * 1) := by rw [hadd, hmul]
    have htw2 : @HMul.hMul _ _ _ (@instHMul _ h.toMul)
        (@AddHomGroup.twist (EndComp A) h.toAddHomGroup (1 : EndComp A))
        (@AddHomGroup.twist (EndComp A) h.toAddHomGroup (1 : EndComp A)) =
        AddHomGroup.twist (1 : EndComp A) * AddHomGroup.twist (1 : EndComp A) := by rw [hadd, hmul]
    rw [htw1, htw2] at htm
    have hx := DFunLike.congr_fun (congrArg EndComp.toHom htm) x
    simp only [EndComp.toHom_twist, EndComp.toHom_mul, EndComp.toHom_one,
      AddHomGroupHom.twist_apply, AddHomGroupHom.comp_apply, AddHomGroupHom.id_apply] at hx
    exact AddHomGroup.twist_injective hx.symm
  · intro hid
    refine ⟨{
      toAddHomGroup := EndComp.instAddHomGroup, toMul := EndComp.instMul
      add_comm := AddHomGroup.add_comm_eq, mulTwist := _root_.id
      mulTwist_add := fun _ _ => rfl, twist_comm_mulTwist := fun _ => rfl
      twist_mul := fun _ _ => EndComp.ext (DFunLike.ext _ _ fun x => by simp [hid])
      mulTwist_mul := fun _ _ => rfl
      mul_hom_assoc := fun _ _ _ => EndComp.ext (DFunLike.ext _ _ fun _ => rfl)
      left_hom_distrib := fun _ _ _ => EndComp.ext (DFunLike.ext _ _ fun x => by simp [hid])
      right_hom_distrib := fun _ _ _ =>
        EndComp.ext (DFunLike.ext _ _ fun x => by simp [hid]) }, rfl, rfl⟩

/-- The 3-element regular abelian Hom-group on `ZMod 3` twisted by negation `x ↦ -x`. -/
abbrev ZMod3NegHomGroup : Type := AddTwistHomGroup (-AddMonoidHom.id (ZMod 3))

instance : IsRegularAddHomGroup ZMod3NegHomGroup :=
  AddTwistHomGroup.isRegular_iff.mpr
    ⟨fun _ _ h => neg_injective (by simpa using h), fun b => ⟨-b, by simp⟩⟩

/-- Counterexample on `ZMod3NegHomGroup`: `α_{End}(id ∘ id) ≠ α_{End}(id) ∘ α_{End}(id)`, so
`EndComp ZMod3NegHomGroup` admits no `HomRingType1` structure. -/
theorem zmod3Neg_endComp_twist_mul_ne :
    AddHomGroup.twist ((1 : EndComp ZMod3NegHomGroup) * 1) ≠
      AddHomGroup.twist (1 : EndComp ZMod3NegHomGroup) *
        AddHomGroup.twist (1 : EndComp ZMod3NegHomGroup) ∧
      ¬ ∃ h : HomRingType1 (EndComp ZMod3NegHomGroup),
        h.toAddHomGroup = EndComp.instAddHomGroup ∧ h.toMul = EndComp.instMul := by
  refine ⟨fun h => ?_, ?_⟩
  · have hx := congrArg AddTwistHomGroup.val
      (DFunLike.congr_fun (congrArg EndComp.toHom h) ⟨(1 : ZMod 3)⟩)
    simp only [EndComp.toHom_twist, EndComp.toHom_mul, EndComp.toHom_one,
      AddHomGroupHom.twist_apply, AddHomGroupHom.comp_apply, AddHomGroupHom.id_apply,
      AddTwistHomGroup.val_twist, AddMonoidHom.neg_apply, AddMonoidHom.id_apply, neg_neg] at hx
    revert hx; decide
  · rw [endComp_homRingType1_iff]; intro hall
    have h1 := congrArg AddTwistHomGroup.val (hall ⟨(1 : ZMod 3)⟩)
    simp only [AddTwistHomGroup.val_twist, AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at h1
    revert h1; decide

/-- Stronger obstruction on `ZMod3NegHomGroup →ₐₕ ZMod3NegHomGroup`: any `HomRingType1`
multiplication extending the canonical `AddHomGroup` vanishes identically (`f * g = 0`). -/
theorem zmod3Neg_end_mul_eq_zero
    (instM : Mul (ZMod3NegHomGroup →ₐₕ ZMod3NegHomGroup))
    (h : HomRingType1 (ZMod3NegHomGroup →ₐₕ ZMod3NegHomGroup))
    (hadd : h.toAddHomGroup = AddHomGroupHom.instAddHomGroup) (hmul : h.toMul = instM)
    (f g : ZMod3NegHomGroup →ₐₕ ZMod3NegHomGroup) :
    @HMul.hMul _ _ _ (@instHMul _ instM) f g = 0 := by
  let htw_eq : ∀ u, @AddHomGroup.twist _ h.toAddHomGroup u = AddHomGroup.twist u :=
    fun u => by rw [hadd]
  let hneg_eq : ∀ u, @Neg.neg _ (@AddHomGroup.toNeg _ h.toAddHomGroup) u = -u :=
    fun u => by rw [hadd]
  let hmul_eq : ∀ u v, @HMul.hMul _ _ _ (@instHMul _ h.toMul) u v =
      @HMul.hMul _ _ _ (@instHMul _ instM) u v := fun u v => by rw [hmul]
  have hreg : @IsRegularAddHomGroup (ZMod3NegHomGroup →ₐₕ ZMod3NegHomGroup) h.toAddHomGroup := by
    rw [hadd]; infer_instance
  have htw_neg : ∀ u : ZMod3NegHomGroup →ₐₕ ZMod3NegHomGroup, AddHomGroup.twist u = -u :=
    fun u => DFunLike.ext _ _ fun ⟨_⟩ => rfl
  have htm : AddHomGroup.twist (@HMul.hMul _ _ _ (@instHMul _ instM) f g) =
      @HMul.hMul _ _ _ (@instHMul _ instM) (AddHomGroup.twist f) (AddHomGroup.twist g) := by
    simpa [htw_eq, hmul_eq] using @HomRingType1.twist_mul_eq _ h f g
  have hnm : @HMul.hMul _ _ _ (@instHMul _ instM) (-f) (-g) =
      -(@HMul.hMul _ _ _ (@instHMul _ instM) f (-g)) := by
    simpa [hneg_eq, hmul_eq] using @HomRingType1.neg_mul _ h hreg f (-g)
  have hmn : @HMul.hMul _ _ _ (@instHMul _ instM) f (-g) =
      -(@HMul.hMul _ _ _ (@instHMul _ instM) f g) := by
    simpa [hneg_eq, hmul_eq] using @HomRingType1.mul_neg _ h hreg f g
  have hfg : -(@HMul.hMul _ _ _ (@instHMul _ instM) f g) =
      @HMul.hMul _ _ _ (@instHMul _ instM) f g := by
    calc -(@HMul.hMul _ _ _ (@instHMul _ instM) f g)
        = AddHomGroup.twist (@HMul.hMul _ _ _ (@instHMul _ instM) f g) := (htw_neg _).symm
    _ = @HMul.hMul _ _ _ (@instHMul _ instM) (AddHomGroup.twist f) (AddHomGroup.twist g) := htm
    _ = @HMul.hMul _ _ _ (@instHMul _ instM) (-f) (-g) := by rw [htw_neg f, htw_neg g]
    _ = -(@HMul.hMul _ _ _ (@instHMul _ instM) f (-g)) := hnm
    _ = -(-(@HMul.hMul _ _ _ (@instHMul _ instM) f g)) := by rw [hmn]
    _ = @HMul.hMul _ _ _ (@instHMul _ instM) f g :=
          DFunLike.ext _ _ fun ⟨_⟩ => by ext; exact neg_neg _
  ext ⟨x⟩
  have hv : -(((@HMul.hMul _ _ _ (@instHMul _ instM) f g) ⟨x⟩).val) =
      (((@HMul.hMul _ _ _ (@instHMul _ instM) f g) ⟨x⟩).val) :=
    congrArg AddTwistHomGroup.val (DFunLike.congr_fun hfg ⟨x⟩)
  have h0 : ∀ c : ZMod 3, -c = c → c = 0 := by decide
  exact h0 _ hv

/-- Conjugation automorphism `f ↦ α' ∘ f ∘ α'⁻¹` on `AddMonoid.End (RegularCompatAddGroup A)`. -/
@[expose] noncomputable def RegularCompatAddGroup.conjEndRingEquiv (A : Type u)
    [AddHomGroup A] [IsRegularAddHomGroup A] [IsAddCommHomGroup A] :
    AddMonoid.End (RegularCompatAddGroup A) ≃+* AddMonoid.End (RegularCompatAddGroup A) where
  toFun f := (RegularCompatAddGroup.twistAddEquiv A).toAddMonoidHom.comp
    (f.comp (RegularCompatAddGroup.twistAddEquiv A).symm.toAddMonoidHom)
  invFun f := (RegularCompatAddGroup.twistAddEquiv A).symm.toAddMonoidHom.comp
    (f.comp (RegularCompatAddGroup.twistAddEquiv A).toAddMonoidHom)
  left_inv f := AddMonoidHom.ext fun x => by
    let αe := RegularCompatAddGroup.twistAddEquiv A
    change αe.symm (αe (f (αe.symm (αe x)))) = f x
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  right_inv f := AddMonoidHom.ext fun x => by
    let αe := RegularCompatAddGroup.twistAddEquiv A
    change αe (αe.symm (f (αe (αe.symm x)))) = f x
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  map_mul' f g := AddMonoidHom.ext fun x => by
    let αe := RegularCompatAddGroup.twistAddEquiv A
    change αe (f (g (αe.symm x))) = αe (f (αe.symm (αe (g (αe.symm x)))))
    rw [AddEquiv.symm_apply_apply]
  map_add' f g := AddMonoidHom.ext fun x => by
    let αe := RegularCompatAddGroup.twistAddEquiv A
    change αe (f (αe.symm x) + g (αe.symm x)) = αe (f (αe.symm x)) + αe (g (αe.symm x))
    exact map_add _ _ _

/-- Conjugation-repaired unitary regular Hom-ring of type (1) with `β = id` and untwisted
composition `f * g = f ∘ g` for any regular abelian Hom-group `A`. -/
noncomputable abbrev CompatEndIdHomRing (A : Type u)
    [AddHomGroup A] [IsRegularAddHomGroup A] [IsAddCommHomGroup A] : Type u :=
  TwistHomRingType1 (RegularCompatAddGroup.conjEndRingEquiv A).toRingHom
    (RingHom.id (AddMonoid.End (RegularCompatAddGroup A)))

/-- Conjugation-repaired unitary regular `α`-Hom-ring of type (1) of endomorphisms of any regular
abelian Hom-group `A`. -/
noncomputable abbrev CompatEndAlphaHomRing (A : Type u)
    [AddHomGroup A] [IsRegularAddHomGroup A] [IsAddCommHomGroup A] : Type u :=
  TwistHomRingType1 (RegularCompatAddGroup.conjEndRingEquiv A).toRingHom
    (RegularCompatAddGroup.conjEndRingEquiv A).toRingHom

/-- Ring endomorphism `α̃` of `MvPolynomial (Fin n) R` sending `C a ↦ C (α a)` and `X i ↦ p i`. -/
@[expose] noncomputable def mvPolyEnd {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp α) p

@[simp] theorem mvPolyEnd_C {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R) (a : R) :
    mvPolyEnd α p (MvPolynomial.C a) = MvPolynomial.C (α a) := by simp [mvPolyEnd]
@[simp] theorem mvPolyEnd_X {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    mvPolyEnd α p (MvPolynomial.X i) = p i := by simp [mvPolyEnd]

/-- Uniqueness of `mvPolyEnd α p` from its action on constants and indeterminates. -/
theorem mvPolyEnd_unique {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R)
    (φ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)
    (hC : ∀ a : R, φ (MvPolynomial.C a) = MvPolynomial.C (α a))
    (hX : ∀ i : Fin n, φ (MvPolynomial.X i) = p i) : φ = mvPolyEnd α p :=
  MvPolynomial.ringHom_ext (fun a => by rw [hC a, mvPolyEnd_C])
    (fun i => by rw [hX i, mvPolyEnd_X])

/-- The polynomial `α`-Hom-ring of type (1) `R_{α̃}` on `MvPolynomial (Fin n) R`. -/
noncomputable abbrev MvPolyHomRing {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R) : Type u :=
  TwistHomRingType1 (mvPolyEnd α p) (mvPolyEnd α p)

/-- Explicit monomial-sum formula `α̃(P) = ∑_m α(a_m) p₁^{m₁} ⋯ pₙ^{mₙ}`. -/
theorem mvPolyEnd_eq_sum {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin n) R) :
    mvPolyEnd α p P =
      ∑ m ∈ P.support, MvPolynomial.C (α (P.coeff m)) * ∏ i : Fin n, (p i) ^ (m i) := by
  change MvPolynomial.eval₂ (MvPolynomial.C.comp α) p P = _
  rw [MvPolynomial.eval₂_eq_eval_map]
  let φ : R →+* MvPolynomial (Fin n) R := MvPolynomial.C.comp α
  rw [MvPolynomial.eval_eq' (R := MvPolynomial (Fin n) R) (σ := Fin n) p (MvPolynomial.map φ P)]
  have hsub : (MvPolynomial.map φ P).support ⊆ P.support := by
    intro m hm; rw [← MvPolynomial.finsupp_support_eq_support, Finsupp.mem_support_iff] at hm ⊢
    intro hc; apply hm; rw [MvPolynomial.coeff_map, hc, map_zero]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ => ?_; rw [MvPolynomial.coeff_map]; rfl
  · intro m _ hm; rw [← MvPolynomial.finsupp_support_eq_support, Finsupp.notMem_support_iff] at hm
    rw [hm, zero_mul]

/-- Explicit monomial-sum formula for twisted addition `P +̂ Q` in `MvPolyHomRing α p`. -/
theorem mvPolyHomRing_add_eq_sum {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R) (P Q : MvPolyHomRing α p) :
    (P + Q).val = ∑ m ∈ P.val.support ∪ Q.val.support,
        MvPolynomial.C (α (P.val.coeff m + Q.val.coeff m)) * ∏ i : Fin n, (p i) ^ (m i) := by
  change mvPolyEnd α p (P.val + Q.val) = _
  rw [mvPolyEnd_eq_sum]
  have hsub : (P.val + Q.val).support ⊆ P.val.support ∪ Q.val.support := by
    intro m hm; by_contra hnot
    rw [Finset.mem_union, not_or, ← MvPolynomial.finsupp_support_eq_support,
      ← MvPolynomial.finsupp_support_eq_support, Finsupp.notMem_support_iff,
      Finsupp.notMem_support_iff] at hnot
    rw [← MvPolynomial.finsupp_support_eq_support, Finsupp.mem_support_iff] at hm
    apply hm; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hnot.1, hnot.2, add_zero]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ => ?_; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  · intro m _ hm; rw [← MvPolynomial.finsupp_support_eq_support, Finsupp.notMem_support_iff] at hm
    rw [hm, map_zero, map_zero, zero_mul]

/-- Explicit monomial-sum formula for twisted multiplication `P ·̂ Q` in `MvPolyHomRing α p`. -/
theorem mvPolyHomRing_mul_eq_sum {R : Type u} [CommRing R] {n : ℕ}
    (α : R →+* R) (p : Fin n → MvPolynomial (Fin n) R) (P Q : MvPolyHomRing α p) :
    (P * Q).val = ∑ m ∈ P.val.support, ∑ l ∈ Q.val.support,
        MvPolynomial.C (α (P.val.coeff m) * α (Q.val.coeff l)) *
          ∏ i : Fin n, (p i) ^ ((m + l) i) := by
  change mvPolyEnd α p (P.val * Q.val) = _
  rw [map_mul, mvPolyEnd_eq_sum α p P.val, mvPolyEnd_eq_sum α p Q.val, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Finsupp.add_apply]

/-- The ring endomorphism of `MonoidAlgebra K G` extending `α : G →* G`. -/
@[expose] noncomputable def groupRingEnd (K : Type u) [Ring K] {G : Type v} [Group G]
    (α : G →* G) : MonoidAlgebra K G →+* MonoidAlgebra K G :=
  MonoidAlgebra.mapDomainRingHom K α

/-- The twisted group-ring `(K[G], +̂, ·̂, α̃)` as a unitary `α`-Hom-ring of type (1). -/
noncomputable abbrev TwistedGroupHomRing (K : Type u) [Ring K] {G : Type v} [Group G]
    (α : G →* G) : Type (max u v) :=
  TwistHomRingType1 (groupRingEnd K α) (groupRingEnd K α)

@[simp] theorem groupRingEnd_single (K : Type u) [Ring K] {G : Type v} [Group G]
    (α : G →* G) (g : G) (a : K) :
    groupRingEnd K α (MonoidAlgebra.single g a) = MonoidAlgebra.single (α g) a := by
  simp [groupRingEnd]

/-- Explicit basis formulas for twisted addition and multiplication on `MonoidAlgebra.single`. -/
theorem twistedGroupHomRing_single_ops (K : Type u) [Ring K] {G : Type v} [Group G]
    (α : G →* G) (g h : G) (a b : K) :
    ((⟨MonoidAlgebra.single g a⟩ : TwistedGroupHomRing K α) + ⟨MonoidAlgebra.single g b⟩).val =
        MonoidAlgebra.single (α g) (a + b) ∧
      ((⟨MonoidAlgebra.single g a⟩ : TwistedGroupHomRing K α) * ⟨MonoidAlgebra.single h b⟩).val =
        MonoidAlgebra.single (α (g * h)) (a * b) :=
  ⟨by change groupRingEnd K α (MonoidAlgebra.single g a + MonoidAlgebra.single g b) = _
      rw [← MonoidAlgebra.single_add, groupRingEnd_single],
   by change groupRingEnd K α (MonoidAlgebra.single g a * MonoidAlgebra.single h b) = _
      rw [MonoidAlgebra.single_mul_single, groupRingEnd_single]⟩

end Examples
end Papers.arxiv_2101_03333
end
