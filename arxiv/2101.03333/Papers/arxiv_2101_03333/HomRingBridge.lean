module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2101_03333.HomRingDefs

/-!
# Twist Rings, Compatible Rings, and Zero/Negation Laws for Hom-Rings

Formalization of the twist-ring and compatible-ring constructions (Propositions 6.11–6.14) and
Proposition 6.15 in Section 6.1 of Basdouri, Chouaibi, Makhlouf, and Peyghan, *Free Hom-groups,
Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`).

## Main declarations

- `TwistHomRingType1`, `CompatRingType1`, `CompatRingType1.alphaRingEquiv`,
  `CompatRingType1.betaRingEquiv`: twist and compatible ring constructions for Hom-rings of
  type (1) (Propositions 6.11–6.12).
- `TwistHomRingType2`, `CompatRingType2`: twist and compatible ring constructions for Hom-rings
  of type (2) (Propositions 6.13–6.14).
- `HomRingType1.zero_mul`, `HomRingType1.mul_zero`, `HomRingType1.neg_mul`,
  `HomRingType1.mul_neg`, `HomRingType1.zero_and_neg_mul_props`, `HomRingType2.zero_mul`,
  `HomRingType2.mul_zero`, `HomRingType2.neg_mul`, `HomRingType2.mul_neg`,
  `HomRingType2.zero_and_neg_mul_props`: zero annihilation and additive-inverse linearity
  (Proposition 6.15).

## Source correspondence

- Section 6.1 (Propositions 6.11–6.15): `TwistHomRingType1`, `CompatRingType1`,
  `TwistHomRingType2`, `CompatRingType2`, `HomRingType1.zero_and_neg_mul_props`, and
  `HomRingType2.zero_and_neg_mul_props` (Proposition 6.15).

## Formalization Notes

- None for this slice. Note that Proposition 6.15 holds for every regular Hom-ring of
  type (1) or (2), without requiring a multiplicative identity.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

/-- The twist Hom-ring of type (1) `R_{α, β}`: `x +̃ y = α (x + y)`, `x *̃ y = β (x * y)`. -/
@[ext]
structure TwistHomRingType1 {R : Type u} {F₁ : Type v} {F₂ : Type w}
    [FunLike F₁ R R] [FunLike F₂ R R] (α : F₁) (β : F₂) : Type u where
  /-- Underlying ring element. -/
  val : R

namespace TwistHomRingType1
section Ops
variable {R : Type u} {F₁ : Type v} {F₂ : Type w}
  [FunLike F₁ R R] [FunLike F₂ R R] {α : F₁} {β : F₂}
instance [Add R] : Add (TwistHomRingType1 α β) := ⟨fun x y => ⟨α (x.val + y.val)⟩⟩
instance [Zero R] : Zero (TwistHomRingType1 α β) := ⟨⟨0⟩⟩
instance [Neg R] : Neg (TwistHomRingType1 α β) := ⟨fun x => ⟨-x.val⟩⟩
instance [Mul R] : Mul (TwistHomRingType1 α β) := ⟨fun x y => ⟨β (x.val * y.val)⟩⟩
instance [One R] : One (TwistHomRingType1 α β) := ⟨⟨1⟩⟩
@[simp] theorem val_add [Add R] (x y : TwistHomRingType1 α β) :
    (x + y).val = α (x.val + y.val) := rfl
@[simp] theorem val_zero [Zero R] : (0 : TwistHomRingType1 α β).val = 0 := rfl
@[simp] theorem val_neg [Neg R] (x : TwistHomRingType1 α β) : (-x).val = -x.val := rfl
@[simp] theorem val_mul [Mul R] (x y : TwistHomRingType1 α β) :
    (x * y).val = β (x.val * y.val) := rfl
@[simp] theorem val_one [One R] : (1 : TwistHomRingType1 α β).val = 1 := rfl
instance [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R] :
    AddHomGroup (TwistHomRingType1 α β) where
  twist x := ⟨α x.val⟩; add_hom_assoc _ _ _ := by ext; simp [map_add, add_assoc]
  map_add _ _ := by ext; simp [map_add]
  add_zero _ := by ext; simp
  zero_add _ := by ext; simp
  map_zero := by ext; simp
  add_neg_rev _ _ := by ext; simp [neg_add_rev]
  exists_neg_index _ := ⟨0, by ext; simp, by ext; simp⟩
@[simp] theorem val_twist [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R]
    (x : TwistHomRingType1 α β) : (AddHomGroup.twist x).val = α x.val := rfl
instance [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R] :
    IsAddCommHomGroup (TwistHomRingType1 α β) := ⟨fun _ _ => by ext; simp [add_comm]⟩

/-- Construct `HomRingType1 (TwistHomRingType1 α β)` from commuting non-unital endomorphisms. -/
@[instance_reducible, expose]
def instHomRingType1OfCommute [NonUnitalRing R]
    [NonUnitalRingHomClass F₁ R R] [NonUnitalRingHomClass F₂ R R]
    (hcomm : ∀ r : R, α (β r) = β (α r)) : HomRingType1 (TwistHomRingType1 α β) where
  add_comm := AddHomGroup.add_comm_eq; mulTwist x := ⟨β x.val⟩
  mulTwist_add _ _ := by ext; simp [hcomm, map_add]
  twist_comm_mulTwist x := by ext; exact hcomm x.val
  twist_mul _ _ := by ext; simp [hcomm, map_mul]
  mulTwist_mul _ _ := by ext; simp [map_mul]
  mul_hom_assoc _ _ _ := by ext; simp [map_mul, mul_assoc]
  left_hom_distrib _ _ _ := by ext; simp [← hcomm, ← map_mul, left_distrib, map_add]
  right_hom_distrib _ _ _ := by ext; simp [← hcomm, ← map_mul, right_distrib, map_add]

/-- Construct `UnitaryHomRingType1 (TwistHomRingType1 α β)` from commuting ring endomorphisms. -/
@[instance_reducible, expose]
def instUnitaryHomRingType1OfCommute [Ring R] [RingHomClass F₁ R R] [RingHomClass F₂ R R]
    (hcomm : ∀ r : R, α (β r) = β (α r)) : UnitaryHomRingType1 (TwistHomRingType1 α β) :=
  { instHomRingType1OfCommute hcomm with
    mul_one_hom := fun x => by ext; change β (x.val * 1) = β x.val; rw [mul_one]
    one_mul_hom := fun x => by ext; change β (1 * x.val) = β x.val; rw [one_mul]
    twist_one := by ext; exact map_one α
    mulTwist_one := by ext; exact map_one β }

instance [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R] [NonUnitalRingHomClass F₂ R R]
    [hcomm : Fact (Function.Commute (α : R → R) (β : R → R))] :
    HomRingType1 (TwistHomRingType1 α β) := instHomRingType1OfCommute hcomm.out
instance [Ring R] [RingHomClass F₁ R R] [RingHomClass F₂ R R]
    [hcomm : Fact (Function.Commute (α : R → R) (β : R → R))] :
    UnitaryHomRingType1 (TwistHomRingType1 α β) := instUnitaryHomRingType1OfCommute hcomm.out
end Ops

instance {R : Type u} {F : Type v} [NonUnitalRing R] [FunLike F R R]
    [NonUnitalRingHomClass F R R] (α : F) : HomRingType1 (TwistHomRingType1 α α) :=
  instHomRingType1OfCommute (fun _ => rfl)
@[simp] theorem val_mulTwist_self {R : Type u} {F : Type v} [NonUnitalRing R] [FunLike F R R]
    [NonUnitalRingHomClass F R R] (α : F) (x : TwistHomRingType1 α α) :
    (HomRingType1.mulTwist x).val = α x.val := rfl
instance {R : Type u} {F : Type v} [NonUnitalRing R] [FunLike F R R]
    [NonUnitalRingHomClass F R R] (α : F) : IsAlphaHomRingType1 (TwistHomRingType1 α α) :=
  ⟨fun _ => rfl⟩
instance {R : Type u} {F : Type v} [Ring R] [FunLike F R R] [RingHomClass F R R] (α : F) :
    UnitaryHomRingType1 (TwistHomRingType1 α α) := instUnitaryHomRingType1OfCommute (fun _ => rfl)
instance {R : Type u} {F : Type v} [Ring R] [FunLike F R R] [RingHomClass F R R] (α : F) :
    UnitaryHomRingType1 (TwistHomRingType1 α (RingHom.id R)) :=
  instUnitaryHomRingType1OfCommute (fun _ => rfl)
@[simp] theorem val_mulTwist_id {R : Type u} {F : Type v} [Ring R] [FunLike F R R]
    [RingHomClass F R R] (α : F) (x : TwistHomRingType1 α (RingHom.id R)) :
    (HomRingType1.mulTwist x).val = x.val := rfl
instance {R : Type u} {F₁ : Type v} {F₂ : Type w} [NonUnitalCommRing R]
    [FunLike F₁ R R] [FunLike F₂ R R] (α : F₁) (β : F₂) :
    IsCommHomRing (TwistHomRingType1 α β) := ⟨fun _ _ => by ext; simp [mul_comm]⟩

theorem isRegular_self_iff {R : Type u} {F : Type v} [NonUnitalRing R] [FunLike F R R]
    [NonUnitalRingHomClass F R R] (α : F) :
    IsRegularHomRingType1 (TwistHomRingType1 α α) ↔ Bijective α := by
  refine ⟨fun h => ⟨fun a b hab => congrArg TwistHomRingType1.val
      (h.bijective_twist.injective (by ext; exact hab :
        AddHomGroup.twist (⟨a⟩ : TwistHomRingType1 α α) = AddHomGroup.twist ⟨b⟩)),
    fun b => let ⟨⟨a⟩, ha⟩ := h.bijective_twist.surjective ⟨b⟩
      ⟨a, congrArg TwistHomRingType1.val ha⟩⟩, fun hbij => ?_⟩
  have hb : Bijective (fun x : TwistHomRingType1 α α => (⟨α x.val⟩ : TwistHomRingType1 α α)) :=
    ⟨fun _ _ h => by ext; exact hbij.injective (congrArg TwistHomRingType1.val h),
      fun ⟨b⟩ => let ⟨a, ha⟩ := hbij.surjective b; ⟨⟨a⟩, by ext; exact ha⟩⟩
  exact ⟨hb, hb⟩

instance {R : Type u} {E : Type v} [NonUnitalRing R] [EquivLike E R R]
    [NonUnitalRingHomClass E R R] (e : E) : IsRegularHomRingType1 (TwistHomRingType1 e e) :=
  (isRegular_self_iff e).mpr (EquivLike.bijective e)
instance {R : Type u} [Ring R] (e : R ≃+* R) :
    IsRegularHomRingType1 (TwistHomRingType1 e.toRingHom e.toRingHom) :=
  (isRegular_self_iff e.toRingHom).mpr e.bijective
instance {R : Type u} [Ring R] :
    IsRegularHomRingType1 (TwistHomRingType1 (RingHom.id R) (RingHom.id R)) :=
  (isRegular_self_iff (RingHom.id R)).mpr Function.bijective_id
instance {R : Type u} [Ring R] (e : R ≃+* R) :
    IsRegularHomRingType1 (TwistHomRingType1 e.toRingHom (RingHom.id R)) where
  bijective_twist := ⟨fun _ _ h => by ext; exact e.injective (congrArg TwistHomRingType1.val h),
    fun ⟨b⟩ => ⟨⟨e.symm b⟩, by ext; change e (e.symm b) = b; exact e.apply_symm_apply b⟩⟩
  bijective_mulTwist :=
    ⟨fun _ _ h => by ext; exact congrArg TwistHomRingType1.val h, fun b => ⟨b, by ext; rfl⟩⟩
end TwistHomRingType1

/-- The compatible ordinary ring `(A, +', ·', 0)` of a regular Hom-ring of type (1). -/
@[ext]
structure CompatRingType1 (A : Type u) where
  /-- Underlying Hom-ring element. -/
  val : A

namespace CompatRingType1
/-- Canonical bijection `CompatRingType1 A ≃ A`. -/
@[expose] def equiv {A : Type u} : CompatRingType1 A ≃ A :=
  ⟨CompatRingType1.val, CompatRingType1.mk, fun _ => rfl, fun _ => rfl⟩
@[simp] theorem equiv_apply {A : Type u} (x : CompatRingType1 A) : equiv x = x.val := rfl
@[simp] theorem equiv_symm_apply {A : Type u} (a : A) : equiv.symm a = ⟨a⟩ := rfl
instance {A : Type u} [Zero A] : Zero (CompatRingType1 A) := ⟨⟨0⟩⟩
instance {A : Type u} [Neg A] : Neg (CompatRingType1 A) := ⟨fun x => ⟨-x.val⟩⟩
instance {A : Type u} [One A] : One (CompatRingType1 A) := ⟨⟨1⟩⟩
@[simp] theorem val_zero {A : Type u} [Zero A] : (0 : CompatRingType1 A).val = 0 := rfl
@[simp] theorem val_neg {A : Type u} [Neg A] (x : CompatRingType1 A) : (-x).val = -x.val := rfl
@[simp] theorem val_one {A : Type u} [One A] : (1 : CompatRingType1 A).val = 1 := rfl

section NonUnital
variable {A : Type u} [HomRingType1 A] [IsRegularHomRingType1 A]
@[instance_reducible] noncomputable instance instAdd : Add (CompatRingType1 A) :=
  ⟨fun x y => ⟨(AddHomGroup.twistEquiv A).symm (x.val + y.val)⟩⟩
@[instance_reducible] noncomputable instance instMul : Mul (CompatRingType1 A) :=
  ⟨fun x y => ⟨(HomRingType1.mulTwistEquiv A).symm (x.val * y.val)⟩⟩
theorem val_add_def (x y : CompatRingType1 A) :
    (x + y).val = (AddHomGroup.twistEquiv A).symm (x.val + y.val) := rfl
theorem val_mul_def (x y : CompatRingType1 A) :
    (x * y).val = (HomRingType1.mulTwistEquiv A).symm (x.val * y.val) := rfl
@[simp] theorem val_add (x y : CompatRingType1 A) : (x + y).val =
    (AddHomGroup.twistEquiv A).symm x.val + (AddHomGroup.twistEquiv A).symm y.val :=
  AddHomGroup.twistEquiv_symm_add x.val y.val
@[simp] theorem val_mul (x y : CompatRingType1 A) : (x * y).val =
    (HomRingType1.mulTwistEquiv A).symm x.val * (HomRingType1.mulTwistEquiv A).symm y.val :=
  HomRingType1.mulTwistEquiv_symm_mul x.val y.val

@[instance_reducible]
noncomputable instance instAddCommGroup : AddCommGroup (CompatRingType1 A) where
  add_assoc _ _ _ := by
    ext; apply AddHomGroup.iterate_twist_injective 2
    simpa [Function.iterate_succ_apply'] using (AddHomGroup.add_hom_assoc_eq _ _ _).symm
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; apply AddHomGroup.twist_injective; simp [AddHomGroup.add_comm_eq]
  nsmul := nsmulRec; zsmul := zsmulRec

theorem left_distrib_eq (a b c : CompatRingType1 A) : a * (b + c) = a * b + a * c := by
  ext; apply AddHomGroup.twist_injective; apply HomRingType1.mulTwist_injective
  calc HomRingType1.mulTwist (AddHomGroup.twist (a * (b + c)).val)
      = a.val * b.val + a.val * c.val := by
        rw [← HomRingType1.twist_comm_mulTwist_eq, val_mul_def,
          HomRingType1.mulTwist_mulTwistEquiv_symm, HomRingType1.twist_mul_eq, val_add_def,
          AddHomGroup.twist_twistEquiv_symm, HomRingType1.left_hom_distrib_eq]
  _ = HomRingType1.mulTwist (AddHomGroup.twist (a * b + a * c).val) := by
        rw [val_add_def, AddHomGroup.twist_twistEquiv_symm, HomRingType1.mulTwist_add_eq,
          val_mul_def, val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm,
          HomRingType1.mulTwist_mulTwistEquiv_symm]

theorem right_distrib_eq (a b c : CompatRingType1 A) : (a + b) * c = a * c + b * c := by
  ext; apply AddHomGroup.twist_injective; apply HomRingType1.mulTwist_injective
  calc HomRingType1.mulTwist (AddHomGroup.twist ((a + b) * c).val)
      = a.val * c.val + b.val * c.val := by
        rw [← HomRingType1.twist_comm_mulTwist_eq, val_mul_def,
          HomRingType1.mulTwist_mulTwistEquiv_symm, HomRingType1.twist_mul_eq, val_add_def,
          AddHomGroup.twist_twistEquiv_symm, HomRingType1.right_hom_distrib_eq]
  _ = HomRingType1.mulTwist (AddHomGroup.twist (a * c + b * c).val) := by
        rw [val_add_def, AddHomGroup.twist_twistEquiv_symm, HomRingType1.mulTwist_add_eq,
          val_mul_def, val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm,
          HomRingType1.mulTwist_mulTwistEquiv_symm]

theorem mul_assoc_eq (a b c : CompatRingType1 A) : a * b * c = a * (b * c) := by
  ext; apply HomRingType1.mulTwist_injective; apply HomRingType1.mulTwist_injective
  simp only [val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm, HomRingType1.mulTwist_mul_eq]
  exact (HomRingType1.mul_hom_assoc_eq a.val b.val c.val).symm

theorem zero_mul_eq (a : CompatRingType1 A) : (0 : CompatRingType1 A) * a = 0 :=
  add_left_cancel (a := (0 : CompatRingType1 A) * a)
    (by have h := right_distrib_eq (0 : CompatRingType1 A) 0 a; simpa using h.symm)

theorem mul_zero_eq (a : CompatRingType1 A) : a * (0 : CompatRingType1 A) = 0 :=
  add_left_cancel (a := a * (0 : CompatRingType1 A))
    (by have h := left_distrib_eq a (0 : CompatRingType1 A) 0; simpa using h.symm)

@[instance_reducible]
noncomputable instance instNonUnitalRing : NonUnitalRing (CompatRingType1 A) where
  mul := instMul.mul; mul_assoc := mul_assoc_eq; left_distrib := left_distrib_eq
  right_distrib := right_distrib_eq; zero_mul := zero_mul_eq; mul_zero := mul_zero_eq

noncomputable instance instNonUnitalCommRing [IsCommHomRing A] :
    NonUnitalCommRing (CompatRingType1 A) where
  mul_comm a b := by
    ext; apply HomRingType1.mulTwist_injective
    simp only [val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm, IsCommHomRing.mul_comm]
end NonUnital

@[instance_reducible]
noncomputable instance instRing {A : Type u}
    [UnitaryHomRingType1 A] [IsRegularHomRingType1 A] : Ring (CompatRingType1 A) where
  mul := instMul.mul; mul_assoc := mul_assoc_eq; left_distrib := left_distrib_eq
  right_distrib := right_distrib_eq; zero_mul := zero_mul_eq; mul_zero := mul_zero_eq; one := 1
  one_mul a := by
    ext; change (HomRingType1.mulTwistEquiv A).symm ((1 : A) * a.val) = a.val
    rw [HomRingType1.one_mul_eq, HomRingType1.mulTwistEquiv_symm_mulTwist]
  mul_one a := by
    ext; change (HomRingType1.mulTwistEquiv A).symm (a.val * (1 : A)) = a.val
    rw [HomRingType1.mul_one_eq, HomRingType1.mulTwistEquiv_symm_mulTwist]

noncomputable instance instCommRing {A : Type u}
    [UnitaryHomRingType1 A] [IsRegularHomRingType1 A] [IsCommHomRing A] :
    CommRing (CompatRingType1 A) where
  mul_comm a b := by
    ext; apply HomRingType1.mulTwist_injective
    simp only [val_mul_def, HomRingType1.mulTwist_mulTwistEquiv_symm, IsCommHomRing.mul_comm]

/-- The additive twist `α` induces a ring automorphism of `CompatRingType1 A`. -/
@[expose] noncomputable def alphaRingEquiv (A : Type u)
    [UnitaryHomRingType1 A] [IsRegularHomRingType1 A] :
    CompatRingType1 A ≃+* CompatRingType1 A where
  toFun x := ⟨AddHomGroup.twist x.val⟩; invFun x := ⟨(AddHomGroup.twistEquiv A).symm x.val⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by
    ext; change AddHomGroup.twist ((HomRingType1.mulTwistEquiv A).symm (x.val * y.val)) =
      (HomRingType1.mulTwistEquiv A).symm (AddHomGroup.twist x.val * AddHomGroup.twist y.val)
    rw [HomRingType1.twist_mulTwistEquiv_symm, HomRingType1.twist_mul_eq]
  map_add' x y := by
    ext
    have h := AddHomGroup.map_add_twist ((AddHomGroup.twistEquiv A).symm x.val)
      ((AddHomGroup.twistEquiv A).symm y.val)
    change AddHomGroup.twist ((AddHomGroup.twistEquiv A).symm (x.val + y.val)) =
      (AddHomGroup.twistEquiv A).symm (AddHomGroup.twist x.val + AddHomGroup.twist y.val)
    rw [AddHomGroup.twistEquiv_symm_add, h, AddHomGroup.twist_twistEquiv_symm,
      AddHomGroup.twist_twistEquiv_symm, AddHomGroup.twistEquiv_symm_add,
      AddHomGroup.twistEquiv_symm_twist, AddHomGroup.twistEquiv_symm_twist]

/-- The multiplicative twist `β` induces a ring automorphism of `CompatRingType1 A`. -/
@[expose] noncomputable def betaRingEquiv (A : Type u)
    [UnitaryHomRingType1 A] [IsRegularHomRingType1 A] :
    CompatRingType1 A ≃+* CompatRingType1 A where
  toFun x := ⟨HomRingType1.mulTwist x.val⟩
  invFun x := ⟨(HomRingType1.mulTwistEquiv A).symm x.val⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by
    ext
    have h := HomRingType1.mulTwist_mul_eq ((HomRingType1.mulTwistEquiv A).symm x.val)
      ((HomRingType1.mulTwistEquiv A).symm y.val)
    change HomRingType1.mulTwist ((HomRingType1.mulTwistEquiv A).symm (x.val * y.val)) =
      (HomRingType1.mulTwistEquiv A).symm
        (HomRingType1.mulTwist x.val * HomRingType1.mulTwist y.val)
    rw [HomRingType1.mulTwistEquiv_symm_mul, h, HomRingType1.mulTwist_mulTwistEquiv_symm,
      HomRingType1.mulTwist_mulTwistEquiv_symm, HomRingType1.mulTwistEquiv_symm_mul,
      HomRingType1.mulTwistEquiv_symm_mulTwist, HomRingType1.mulTwistEquiv_symm_mulTwist]
  map_add' x y := by
    ext; change HomRingType1.mulTwist ((AddHomGroup.twistEquiv A).symm (x.val + y.val)) =
      (AddHomGroup.twistEquiv A).symm (HomRingType1.mulTwist x.val + HomRingType1.mulTwist y.val)
    rw [HomRingType1.mulTwist_twistEquiv_symm, HomRingType1.mulTwist_add_eq]

section EquivSimp
variable {A : Type u} [UnitaryHomRingType1 A] [IsRegularHomRingType1 A]
@[simp] theorem alphaRingEquiv_apply (x : CompatRingType1 A) :
    alphaRingEquiv A x = ⟨AddHomGroup.twist x.val⟩ := rfl
@[simp] theorem alphaRingEquiv_symm_apply (x : CompatRingType1 A) :
    (alphaRingEquiv A).symm x = ⟨(AddHomGroup.twistEquiv A).symm x.val⟩ := rfl
theorem val_alphaRingEquiv (x : CompatRingType1 A) :
    (alphaRingEquiv A x).val = AddHomGroup.twist x.val := rfl
theorem val_alphaRingEquiv_symm (x : CompatRingType1 A) :
    ((alphaRingEquiv A).symm x).val = (AddHomGroup.twistEquiv A).symm x.val := rfl
@[simp] theorem betaRingEquiv_apply (x : CompatRingType1 A) :
    betaRingEquiv A x = ⟨HomRingType1.mulTwist x.val⟩ := rfl
@[simp] theorem betaRingEquiv_symm_apply (x : CompatRingType1 A) :
    (betaRingEquiv A).symm x = ⟨(HomRingType1.mulTwistEquiv A).symm x.val⟩ := rfl
end EquivSimp
end CompatRingType1

/-- The twist Hom-ring of type (2) `R_{α, β}`: `x +̃ y = α (x + y)`, `x *̃ y = β x * α y`. -/
@[ext]
structure TwistHomRingType2 {R : Type u} {F₁ : Type v} {F₂ : Type w}
    [FunLike F₁ R R] [FunLike F₂ R R] (α : F₁) (β : F₂) : Type u where
  /-- Underlying ring element. -/
  val : R

namespace TwistHomRingType2
section Ops
variable {R : Type u} {F₁ : Type v} {F₂ : Type w}
  [FunLike F₁ R R] [FunLike F₂ R R] {α : F₁} {β : F₂}
instance [Add R] : Add (TwistHomRingType2 α β) := ⟨fun x y => ⟨α (x.val + y.val)⟩⟩
instance [Zero R] : Zero (TwistHomRingType2 α β) := ⟨⟨0⟩⟩
instance [Neg R] : Neg (TwistHomRingType2 α β) := ⟨fun x => ⟨-x.val⟩⟩
instance [Mul R] : Mul (TwistHomRingType2 α β) := ⟨fun x y => ⟨β x.val * α y.val⟩⟩
instance [One R] : One (TwistHomRingType2 α β) := ⟨⟨1⟩⟩
@[simp] theorem val_add [Add R] (x y : TwistHomRingType2 α β) :
    (x + y).val = α (x.val + y.val) := rfl
@[simp] theorem val_zero [Zero R] : (0 : TwistHomRingType2 α β).val = 0 := rfl
@[simp] theorem val_neg [Neg R] (x : TwistHomRingType2 α β) : (-x).val = -x.val := rfl
@[simp] theorem val_mul [Mul R] (x y : TwistHomRingType2 α β) :
    (x * y).val = β x.val * α y.val := rfl
@[simp] theorem val_one [One R] : (1 : TwistHomRingType2 α β).val = 1 := rfl
instance [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R] :
    AddHomGroup (TwistHomRingType2 α β) where
  twist x := ⟨α x.val⟩; add_hom_assoc _ _ _ := by ext; simp [map_add, add_assoc]
  map_add _ _ := by ext; simp [map_add]
  add_zero _ := by ext; simp
  zero_add _ := by ext; simp
  map_zero := by ext; simp
  add_neg_rev _ _ := by ext; simp [neg_add_rev]
  exists_neg_index _ := ⟨0, by ext; simp, by ext; simp⟩
@[simp] theorem val_twist [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R]
    (x : TwistHomRingType2 α β) : (AddHomGroup.twist x).val = α x.val := rfl
instance [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R] :
    IsAddCommHomGroup (TwistHomRingType2 α β) := ⟨fun _ _ => by ext; simp [add_comm]⟩

/-- Construct `HomRingType2 (TwistHomRingType2 α β)` from commuting non-unital endomorphisms. -/
@[instance_reducible, expose]
def instHomRingType2OfCommute [NonUnitalRing R]
    [NonUnitalRingHomClass F₁ R R] [NonUnitalRingHomClass F₂ R R]
    (hcomm : ∀ r : R, α (β r) = β (α r)) : HomRingType2 (TwistHomRingType2 α β) where
  add_comm := AddHomGroup.add_comm_eq; mulTwist x := ⟨β x.val⟩
  mulTwist_add _ _ := by ext; simp [hcomm, map_add]
  twist_comm_mulTwist x := by ext; exact hcomm x.val
  twist_mul _ _ := by ext; simp [hcomm, map_mul]
  mulTwist_mul _ _ := by ext; simp [hcomm, map_mul]
  mul_hom_assoc2 x y z := by
    ext; change β (β (α (α x.val))) * α (β (β (α y.val)) * α (β (β z.val))) =
      β (β (α (α x.val)) * α (β (α y.val))) * α (β (β (α z.val)))
    simp only [map_mul, hcomm, mul_assoc]
  left_hom_distrib2 x y z := by
    ext; change β (α (α x.val)) * α (β (α (y.val + z.val))) =
      α (β (α x.val) * α (β y.val) + β (α x.val) * α (β z.val))
    simp only [map_add, map_mul, hcomm, left_distrib]
  right_hom_distrib2 x y z := by
    ext; change β (α (α (y.val + z.val))) * α (α (β x.val)) =
      α (β (α y.val) * α (β x.val) + β (α z.val) * α (β x.val))
    simp only [map_add, map_mul, hcomm, right_distrib]

/-- Construct `UnitaryHomRingType2 (TwistHomRingType2 α β)` from commuting ring endomorphisms. -/
@[instance_reducible, expose]
def instUnitaryHomRingType2OfCommute [Ring R] [RingHomClass F₁ R R] [RingHomClass F₂ R R]
    (hcomm : ∀ r : R, α (β r) = β (α r)) : UnitaryHomRingType2 (TwistHomRingType2 α β) :=
  { instHomRingType2OfCommute hcomm with
    mul_one_hom2 := fun x => by ext; change β x.val * α 1 = β x.val; rw [map_one, mul_one]
    one_mul_hom2 := fun x => by ext; change β 1 * α x.val = α x.val; rw [map_one, one_mul]
    twist_one2 := by ext; exact map_one α
    mulTwist_one2 := by ext; exact map_one β }

instance [NonUnitalRing R] [NonUnitalRingHomClass F₁ R R] [NonUnitalRingHomClass F₂ R R]
    [hcomm : Fact (Function.Commute (α : R → R) (β : R → R))] :
    HomRingType2 (TwistHomRingType2 α β) := instHomRingType2OfCommute hcomm.out
instance [Ring R] [RingHomClass F₁ R R] [RingHomClass F₂ R R]
    [hcomm : Fact (Function.Commute (α : R → R) (β : R → R))] :
    UnitaryHomRingType2 (TwistHomRingType2 α β) := instUnitaryHomRingType2OfCommute hcomm.out
end Ops

instance {R : Type u} {F : Type v} [NonUnitalRing R] [FunLike F R R]
    [NonUnitalRingHomClass F R R] (α : F) : HomRingType2 (TwistHomRingType2 α α) :=
  instHomRingType2OfCommute (fun _ => rfl)
instance {R : Type u} {F : Type v} [NonUnitalRing R] [FunLike F R R]
    [NonUnitalRingHomClass F R R] (α : F) : IsAlphaHomRingType2 (TwistHomRingType2 α α) :=
  ⟨fun _ => rfl⟩
instance {R : Type u} {F : Type v} [Ring R] [FunLike F R R] [RingHomClass F R R] (α : F) :
    UnitaryHomRingType2 (TwistHomRingType2 α α) := instUnitaryHomRingType2OfCommute (fun _ => rfl)

theorem isRegular_self_iff {R : Type u} {F : Type v} [NonUnitalRing R] [FunLike F R R]
    [NonUnitalRingHomClass F R R] (α : F) :
    IsRegularHomRingType2 (TwistHomRingType2 α α) ↔ Bijective α := by
  refine ⟨fun h => ⟨fun a b hab => congrArg TwistHomRingType2.val
      (h.bijective_twist.injective (by ext; exact hab :
        AddHomGroup.twist (⟨a⟩ : TwistHomRingType2 α α) = AddHomGroup.twist ⟨b⟩)),
    fun b => let ⟨⟨a⟩, ha⟩ := h.bijective_twist.surjective ⟨b⟩
      ⟨a, congrArg TwistHomRingType2.val ha⟩⟩, fun hbij => ?_⟩
  have hb : Bijective (fun x : TwistHomRingType2 α α => (⟨α x.val⟩ : TwistHomRingType2 α α)) :=
    ⟨fun _ _ h => by ext; exact hbij.injective (congrArg TwistHomRingType2.val h),
      fun ⟨b⟩ => let ⟨a, ha⟩ := hbij.surjective b; ⟨⟨a⟩, by ext; exact ha⟩⟩
  exact ⟨hb, hb⟩

instance {R : Type u} {E : Type v} [NonUnitalRing R] [EquivLike E R R]
    [NonUnitalRingHomClass E R R] (e : E) : IsRegularHomRingType2 (TwistHomRingType2 e e) :=
  (isRegular_self_iff e).mpr (EquivLike.bijective e)
instance {R : Type u} [Ring R] (e : R ≃+* R) :
    IsRegularHomRingType2 (TwistHomRingType2 e.toRingHom e.toRingHom) :=
  (isRegular_self_iff e.toRingHom).mpr e.bijective
instance {R : Type u} [Ring R] :
    IsRegularHomRingType2 (TwistHomRingType2 (RingHom.id R) (RingHom.id R)) :=
  (isRegular_self_iff (RingHom.id R)).mpr Function.bijective_id
end TwistHomRingType2

/-- The compatible ordinary ring `(A, +', ·', 0)` of a regular Hom-ring of type (2). -/
@[ext]
structure CompatRingType2 (A : Type u) where
  /-- Underlying Hom-ring element. -/
  val : A

namespace CompatRingType2
instance {A : Type u} [Zero A] : Zero (CompatRingType2 A) := ⟨⟨0⟩⟩
instance {A : Type u} [Neg A] : Neg (CompatRingType2 A) := ⟨fun x => ⟨-x.val⟩⟩
instance {A : Type u} [One A] : One (CompatRingType2 A) := ⟨⟨1⟩⟩
@[simp] theorem val_zero {A : Type u} [Zero A] : (0 : CompatRingType2 A).val = 0 := rfl
@[simp] theorem val_neg {A : Type u} [Neg A] (x : CompatRingType2 A) : (-x).val = -x.val := rfl
@[simp] theorem val_one {A : Type u} [One A] : (1 : CompatRingType2 A).val = 1 := rfl

section NonUnital
variable {A : Type u} [HomRingType2 A] [IsRegularHomRingType2 A]
@[instance_reducible] noncomputable instance instAdd : Add (CompatRingType2 A) :=
  ⟨fun x y => ⟨(AddHomGroup.twistEquiv A).symm (x.val + y.val)⟩⟩
@[instance_reducible] noncomputable instance instMul : Mul (CompatRingType2 A) :=
  ⟨fun x y => ⟨(HomRingType2.mulTwistEquiv A).symm x.val *
    (AddHomGroup.twistEquiv A).symm y.val⟩⟩
theorem val_add_def (x y : CompatRingType2 A) :
    (x + y).val = (AddHomGroup.twistEquiv A).symm (x.val + y.val) := rfl
theorem val_mul_def (x y : CompatRingType2 A) :
    (x * y).val = (HomRingType2.mulTwistEquiv A).symm x.val *
      (AddHomGroup.twistEquiv A).symm y.val := rfl
@[simp] theorem val_add (x y : CompatRingType2 A) : (x + y).val =
    (AddHomGroup.twistEquiv A).symm x.val + (AddHomGroup.twistEquiv A).symm y.val :=
  AddHomGroup.twistEquiv_symm_add x.val y.val
@[simp] theorem val_mul (x y : CompatRingType2 A) : (x * y).val =
    (HomRingType2.mulTwistEquiv A).symm x.val * (AddHomGroup.twistEquiv A).symm y.val := rfl

@[instance_reducible]
noncomputable instance instAddCommGroup : AddCommGroup (CompatRingType2 A) where
  add_assoc _ _ _ := by
    ext; apply AddHomGroup.iterate_twist_injective 2
    simpa [Function.iterate_succ_apply'] using (AddHomGroup.add_hom_assoc_eq _ _ _).symm
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; apply AddHomGroup.twist_injective; simp [AddHomGroup.add_comm_eq]
  nsmul := nsmulRec; zsmul := zsmulRec

theorem left_distrib_eq (a b c : CompatRingType2 A) : a * (b + c) = a * b + a * c := by
  ext; let u := (AddHomGroup.twistEquiv A).symm ((HomRingType2.mulTwistEquiv A).symm a.val)
  let v := (AddHomGroup.twistEquiv A).symm ((AddHomGroup.twistEquiv A).symm b.val)
  let w := (AddHomGroup.twistEquiv A).symm ((AddHomGroup.twistEquiv A).symm c.val)
  calc (a * (b + c)).val = AddHomGroup.twist u * (v + w) := by simp [u, v, w]
  _ = u * v + u * w := (HomRingType2.lemma_ring2 u v w).2.2.1
  _ = (a * b + a * c).val := by simp [u, v, w, HomRingType2.twistEquiv_symm_mulTwistEquiv_symm]

theorem right_distrib_eq (a b c : CompatRingType2 A) : (a + b) * c = a * c + b * c := by
  ext; let u := (AddHomGroup.twistEquiv A).symm ((AddHomGroup.twistEquiv A).symm c.val)
  let v := (HomRingType2.mulTwistEquiv A).symm ((AddHomGroup.twistEquiv A).symm a.val)
  let w := (HomRingType2.mulTwistEquiv A).symm ((AddHomGroup.twistEquiv A).symm b.val)
  calc ((a + b) * c).val = (v + w) * AddHomGroup.twist u := by simp [u, v, w]
  _ = v * u + w * u := (HomRingType2.lemma_ring2 u v w).2.2.2
  _ = (a * c + b * c).val := by simp [u, v, w, HomRingType2.twistEquiv_symm_mulTwistEquiv_symm]

theorem mul_assoc_eq (a b c : CompatRingType2 A) : a * b * c = a * (b * c) := by
  ext; let u := (HomRingType2.mulTwistEquiv A).symm ((HomRingType2.mulTwistEquiv A).symm a.val)
  let v := (HomRingType2.mulTwistEquiv A).symm ((AddHomGroup.twistEquiv A).symm b.val)
  let w := (AddHomGroup.twistEquiv A).symm ((AddHomGroup.twistEquiv A).symm c.val)
  have hv : (AddHomGroup.twistEquiv A).symm ((HomRingType2.mulTwistEquiv A).symm b.val) = v :=
    HomRingType2.twistEquiv_symm_mulTwistEquiv_symm b.val
  calc ((a * b) * c).val = (u * v) * AddHomGroup.twist w := by simp [u, v, w]
  _ = HomRingType2.mulTwist u * (v * w) := (HomRingType2.lemma_ring2 u v w).1.symm
  _ = (a * (b * c)).val := by
        simp only [val_mul, HomRingType2.twistEquiv_symm_mul, hv, u, w,
          HomRingType2.mulTwist_mulTwistEquiv_symm]

theorem zero_mul_eq (a : CompatRingType2 A) : (0 : CompatRingType2 A) * a = 0 :=
  add_left_cancel (a := (0 : CompatRingType2 A) * a)
    (by have h := right_distrib_eq (0 : CompatRingType2 A) 0 a; simpa using h.symm)

theorem mul_zero_eq (a : CompatRingType2 A) : a * (0 : CompatRingType2 A) = 0 :=
  add_left_cancel (a := a * (0 : CompatRingType2 A))
    (by have h := left_distrib_eq a (0 : CompatRingType2 A) 0; simpa using h.symm)

@[instance_reducible]
noncomputable instance instNonUnitalRing : NonUnitalRing (CompatRingType2 A) where
  mul := instMul.mul; mul_assoc := mul_assoc_eq; left_distrib := left_distrib_eq
  right_distrib := right_distrib_eq; zero_mul := zero_mul_eq; mul_zero := mul_zero_eq
end NonUnital

@[instance_reducible]
noncomputable instance instRing {A : Type u}
    [UnitaryHomRingType2 A] [IsRegularHomRingType2 A] : Ring (CompatRingType2 A) where
  mul := instMul.mul; mul_assoc := mul_assoc_eq; left_distrib := left_distrib_eq
  right_distrib := right_distrib_eq; zero_mul := zero_mul_eq; mul_zero := mul_zero_eq; one := 1
  one_mul a := by
    ext; change (HomRingType2.mulTwistEquiv A).symm (1 : A) *
      (AddHomGroup.twistEquiv A).symm a.val = a.val
    rw [HomRingType2.mulTwistEquiv_symm_one, HomRingType2.one_mul_eq,
      AddHomGroup.twist_twistEquiv_symm]
  mul_one a := by
    ext; change (HomRingType2.mulTwistEquiv A).symm a.val *
      (AddHomGroup.twistEquiv A).symm (1 : A) = a.val
    rw [HomRingType2.twistEquiv_symm_one, HomRingType2.mul_one_eq,
      HomRingType2.mulTwist_mulTwistEquiv_symm]
end CompatRingType2

section ZeroAndNegProperties
namespace HomRingType1
variable {A : Type u} [HomRingType1 A] [IsRegularAddHomGroup A]
@[simp] theorem zero_mul (a : A) : (0 : A) * a = 0 := by
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  have h1 : (0 : A) * AddHomGroup.twist a₀ = 0 * a₀ + 0 * a₀ := by
    rw [← right_hom_distrib_eq a₀ 0 0, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  have h2 : (0 : A) * AddHomGroup.twist a₀ = 0 * a₀ + 0 := by
    rw [AddHomGroup.add_zero_eq, twist_mul_eq, AddHomGroup.map_zero_twist]
  have hx : (0 : A) * a₀ = 0 := AddHomGroup.add_left_cancel (h1.symm.trans h2)
  rw [← AddHomGroup.twist_twistEquiv_symm a]; change 0 * AddHomGroup.twist a₀ = 0
  rw [h2, hx, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
@[simp] theorem mul_zero (a : A) : a * (0 : A) = 0 := by
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  have h1 : AddHomGroup.twist a₀ * (0 : A) = a₀ * 0 + a₀ * 0 := by
    rw [← left_hom_distrib_eq a₀ 0 0, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  have h2 : AddHomGroup.twist a₀ * (0 : A) = a₀ * 0 + 0 := by
    rw [AddHomGroup.add_zero_eq, twist_mul_eq, AddHomGroup.map_zero_twist]
  have hx : a₀ * (0 : A) = 0 := AddHomGroup.add_left_cancel (h1.symm.trans h2)
  rw [← AddHomGroup.twist_twistEquiv_symm a]; change AddHomGroup.twist a₀ * 0 = 0
  rw [h2, hx, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
@[simp] theorem neg_mul (a b : A) : (-a) * b = -(a * b) := by
  let b₀ := (AddHomGroup.twistEquiv A).symm b
  apply AddHomGroup.eq_neg_of_add_eq_zero
  calc a * b + (-a) * b = a * AddHomGroup.twist b₀ + (-a) * AddHomGroup.twist b₀ := by simp [b₀]
  _ = (a + -a) * AddHomGroup.twist (AddHomGroup.twist b₀) :=
        (right_hom_distrib_eq (AddHomGroup.twist b₀) a (-a)).symm
  _ = 0 := by simp
@[simp] theorem mul_neg (a b : A) : a * (-b) = -(a * b) := by
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  apply AddHomGroup.eq_neg_of_add_eq_zero
  calc a * b + a * (-b) = AddHomGroup.twist a₀ * b + AddHomGroup.twist a₀ * (-b) := by simp [a₀]
  _ = AddHomGroup.twist (AddHomGroup.twist a₀) * (b + -b) :=
        (left_hom_distrib_eq (AddHomGroup.twist a₀) b (-b)).symm
  _ = 0 := by simp
@[simp] theorem mulTwist_neg (a : A) : mulTwist (-a) = -(mulTwist a) :=
  (mulTwistAddHom A).map_neg a
/-- Zero-annihilation and negation-linearity in any regular Hom-ring of type (1). -/
theorem zero_and_neg_mul_props (a b : A) : (a * 0 = 0 ∧ 0 * a = 0) ∧
    ((-a) * b = -(a * b) ∧ a * (-b) = -(a * b) ∧
      AddHomGroup.twist (-a) = -AddHomGroup.twist a) :=
  ⟨⟨mul_zero a, zero_mul a⟩, neg_mul a b, mul_neg a b, AddHomGroup.twist_neg a⟩
end HomRingType1

namespace HomRingType2
variable {A : Type u} [HomRingType2 A] [IsRegularHomRingType2 A]
@[simp] theorem zero_mul (a : A) : (0 : A) * a = 0 := by
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  have h1 : (0 : A) * AddHomGroup.twist a₀ = 0 * a₀ + 0 * a₀ := by
    rw [← (lemma_ring2 a₀ 0 0).2.2.2, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  have h2 : (0 : A) * AddHomGroup.twist a₀ = 0 * a₀ + 0 := by
    rw [AddHomGroup.add_zero_eq, twist_mul_eq, AddHomGroup.map_zero_twist]
  have hx : (0 : A) * a₀ = 0 := AddHomGroup.add_left_cancel (h1.symm.trans h2)
  rw [← AddHomGroup.twist_twistEquiv_symm a]; change 0 * AddHomGroup.twist a₀ = 0
  rw [h2, hx, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
@[simp] theorem mul_zero (a : A) : a * (0 : A) = 0 := by
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  have h1 : AddHomGroup.twist a₀ * (0 : A) = a₀ * 0 + a₀ * 0 := by
    rw [← (lemma_ring2 a₀ 0 0).2.2.1, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  have h2 : AddHomGroup.twist a₀ * (0 : A) = a₀ * 0 + 0 := by
    rw [AddHomGroup.add_zero_eq, twist_mul_eq, AddHomGroup.map_zero_twist]
  have hx : a₀ * (0 : A) = 0 := AddHomGroup.add_left_cancel (h1.symm.trans h2)
  rw [← AddHomGroup.twist_twistEquiv_symm a]; change AddHomGroup.twist a₀ * 0 = 0
  rw [h2, hx, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
@[simp] theorem neg_mul (a b : A) : (-a) * b = -(a * b) := by
  let b₀ := (AddHomGroup.twistEquiv A).symm b
  apply AddHomGroup.eq_neg_of_add_eq_zero
  calc a * b + (-a) * b = a * AddHomGroup.twist b₀ + (-a) * AddHomGroup.twist b₀ := by simp [b₀]
  _ = (a + -a) * AddHomGroup.twist (AddHomGroup.twist b₀) :=
        ((lemma_ring2 (AddHomGroup.twist b₀) a (-a)).2.2.2).symm
  _ = 0 := by simp
@[simp] theorem mul_neg (a b : A) : a * (-b) = -(a * b) := by
  let a₀ := (AddHomGroup.twistEquiv A).symm a
  apply AddHomGroup.eq_neg_of_add_eq_zero
  calc a * b + a * (-b) = AddHomGroup.twist a₀ * b + AddHomGroup.twist a₀ * (-b) := by simp [a₀]
  _ = AddHomGroup.twist (AddHomGroup.twist a₀) * (b + -b) :=
        ((lemma_ring2 (AddHomGroup.twist a₀) b (-b)).2.2.1).symm
  _ = 0 := by simp
/-- Zero-annihilation and negation-linearity in any regular Hom-ring of type (2). -/
theorem zero_and_neg_mul_props (a b : A) : (a * 0 = 0 ∧ 0 * a = 0) ∧
    ((-a) * b = -(a * b) ∧ a * (-b) = -(a * b) ∧
      AddHomGroup.twist (-a) = -AddHomGroup.twist a) :=
  ⟨⟨mul_zero a, zero_mul a⟩, neg_mul a b, mul_neg a b, AddHomGroup.twist_neg a⟩
end HomRingType2
end ZeroAndNegProperties

end Papers.arxiv_2101_03333

end
