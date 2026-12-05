module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2101_03333.HomGroupHom

/-!
# Hom-Rings of Types (1) and (2): Definitions and Equivalence

Formalization of the definitions, characterizations, and equivalence of regular `α`-Hom-rings
of types (1) and (2) in Section 6.1 of Basdouri, Chouaibi, Makhlouf, and Peyghan,
*Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2336–2457).

## Main declarations

- `IsCommHomRing`, `HomRingType1`, `UnitaryHomRingType1`, `IsAlphaHomRingType1`,
  `IsRegularHomRingType1`: Hom-rings of type (1), unitality, `α`-Hom-rings, and regularity.
- `HomRingType1.mulTwist_end_and_mul_of_unitary_axioms`, `UnitaryHomRingType1.ofAxioms`,
  `HomRingType1.gohrFregier_of_twist_eq_id`: minimal unitary axiomatization and Gohr–Frégier
  specialization at `α = id`.
- `HomRingType2`, `UnitaryHomRingType2`, `IsAlphaHomRingType2`, `IsRegularHomRingType2`:
  Hom-rings of type (2) and regularity.
- `HomRingType1.lemma_ring1`, `HomRingType2.lemma_ring2`, `HomRingType1.toHomRingType2OfAlpha`,
  `HomRingType2.toHomRingType1OfRegularAlpha`, `regularAlphaHomRingType1_iff_type2`:
  fundamental identities (Lemma 6.8, Lemma 6.9) and equivalence of regular
  `α`-Hom-rings of types (1) and (2) (Proposition 6.10).

## Source correspondence

- Section 6.1: `HomRingType1`, `HomRingType1.gohrFregier_of_twist_eq_id`,
  `UnitaryHomRingType1.ofAxioms` (Proposition 6.3), `HomRingType2`, `IsAlphaHomRingType2`,
  `HomRingType1.lemma_ring1` (Lemma 6.8), `HomRingType2.lemma_ring2` (Lemma 6.9), and
  `regularAlphaHomRingType1_iff_type2` (Proposition 6.10).

## Formalization Notes

- None for this slice.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

/-- Commutativity of multiplication (`x * y = y * x`). -/
class IsCommHomRing (A : Type u) [Mul A] : Prop where
  /-- Multiplication is commutative. -/
  mul_comm : ∀ x y : A, x * y = y * x

/-- A Hom-ring of type (1) `(A, +, ·, 0, α, β)`. -/
class HomRingType1 (A : Type u) extends AddHomGroup A, Mul A where
  /-- Addition is commutative. -/
  add_comm : ∀ x y : A, x + y = y + x
  /-- Multiplicative twist map `β : A → A`. -/
  mulTwist : A → A
  /-- `β` preserves addition. -/
  mulTwist_add : ∀ x y : A, mulTwist (x + y) = mulTwist x + mulTwist y
  /-- `α` and `β` commute. -/
  twist_comm_mulTwist : ∀ x : A, AddHomGroup.twist (mulTwist x) = mulTwist (AddHomGroup.twist x)
  /-- `α` preserves multiplication. -/
  twist_mul : ∀ x y : A, AddHomGroup.twist (x * y) = AddHomGroup.twist x * AddHomGroup.twist y
  /-- `β` preserves multiplication. -/
  mulTwist_mul : ∀ x y : A, mulTwist (x * y) = mulTwist x * mulTwist y
  /-- `β`-Hom-associativity: `β x * (y * z) = (x * y) * β z`. -/
  mul_hom_assoc : ∀ x y z : A, mulTwist x * (y * z) = (x * y) * mulTwist z
  /-- Left `α`-Hom-distributivity: `α x * (y + z) = x * y + x * z`. -/
  left_hom_distrib : ∀ x y z : A, AddHomGroup.twist x * (y + z) = x * y + x * z
  /-- Right `α`-Hom-distributivity: `(y + z) * α x = y * x + z * x`. -/
  right_hom_distrib : ∀ x y z : A, (y + z) * AddHomGroup.twist x = y * x + z * x

instance {A : Type u} [HomRingType1 A] : IsAddCommHomGroup A := ⟨HomRingType1.add_comm⟩

/-- A unitary Hom-ring of type (1) (`x * 1 = β x`, `1 * x = β x`, `α 1 = 1`, `β 1 = 1`). -/
class UnitaryHomRingType1 (A : Type u) extends HomRingType1 A, One A where
  /-- Right Hom-unitarity. -/
  mul_one_hom : ∀ x : A, x * 1 = HomRingType1.mulTwist x
  /-- Left Hom-unitarity. -/
  one_mul_hom : ∀ x : A, 1 * x = HomRingType1.mulTwist x
  /-- `α` fixes `1`. -/
  twist_one : AddHomGroup.twist (1 : A) = 1
  /-- `β` fixes `1`. -/
  mulTwist_one : HomRingType1.mulTwist (1 : A) = 1

/-- Mixin asserting `β = α` in a Hom-ring of type (1). -/
class IsAlphaHomRingType1 (A : Type u) [HomRingType1 A] : Prop where
  /-- `β = α`. -/
  mulTwist_eq_twist : ∀ x : A, HomRingType1.mulTwist x = AddHomGroup.twist x

/-- Mixin asserting `α` and `β` are bijective in a Hom-ring of type (1). -/
class IsRegularHomRingType1 (A : Type u) [HomRingType1 A] : Prop where
  /-- Bijectivity of `α`. -/
  bijective_twist : Bijective (AddHomGroup.twist (G := A))
  /-- Bijectivity of `β`. -/
  bijective_mulTwist : Bijective (HomRingType1.mulTwist (A := A))

instance {A : Type u} [HomRingType1 A] [IsRegularHomRingType1 A] : IsRegularAddHomGroup A :=
  ⟨IsRegularHomRingType1.bijective_twist⟩

/-- A Hom-ring of type (2) `(A, +, ·, 0, α, β)`. -/
class HomRingType2 (A : Type u) extends AddHomGroup A, Mul A where
  /-- Addition is commutative. -/
  add_comm : ∀ x y : A, x + y = y + x
  /-- Multiplicative twist map `β : A → A`. -/
  mulTwist : A → A
  /-- `β` preserves addition. -/
  mulTwist_add : ∀ x y : A, mulTwist (x + y) = mulTwist x + mulTwist y
  /-- `α` and `β` commute. -/
  twist_comm_mulTwist : ∀ x : A, AddHomGroup.twist (mulTwist x) = mulTwist (AddHomGroup.twist x)
  /-- `α` preserves multiplication. -/
  twist_mul : ∀ x y : A, AddHomGroup.twist (x * y) = AddHomGroup.twist x * AddHomGroup.twist y
  /-- `β` preserves multiplication. -/
  mulTwist_mul : ∀ x y : A, mulTwist (x * y) = mulTwist x * mulTwist y
  /-- Type-(2) Hom-associativity. -/
  mul_hom_assoc2 : ∀ x y z : A,
    mulTwist (AddHomGroup.twist^[2] x) * (mulTwist (AddHomGroup.twist y) * mulTwist^[2] z) =
      (AddHomGroup.twist^[2] x * mulTwist (AddHomGroup.twist y)) *
        mulTwist^[2] (AddHomGroup.twist z)
  /-- Type-(2) left Hom-distributivity. -/
  left_hom_distrib2 : ∀ x y z : A, AddHomGroup.twist^[2] x * mulTwist (y + z) =
    AddHomGroup.twist x * mulTwist y + AddHomGroup.twist x * mulTwist z
  /-- Type-(2) right Hom-distributivity. -/
  right_hom_distrib2 : ∀ x y z : A, AddHomGroup.twist (y + z) * AddHomGroup.twist (mulTwist x) =
    AddHomGroup.twist y * mulTwist x + AddHomGroup.twist z * mulTwist x

instance {A : Type u} [HomRingType2 A] : IsAddCommHomGroup A := ⟨HomRingType2.add_comm⟩

/-- A unitary Hom-ring of type (2) (`x * 1 = β x`, `1 * x = α x`, `α 1 = 1`, `β 1 = 1`). -/
class UnitaryHomRingType2 (A : Type u) extends HomRingType2 A, One A where
  /-- Right Hom-unitarity. -/
  mul_one_hom2 : ∀ x : A, x * 1 = HomRingType2.mulTwist x
  /-- Left Hom-unitarity. -/
  one_mul_hom2 : ∀ x : A, 1 * x = AddHomGroup.twist x
  /-- `α` fixes `1`. -/
  twist_one2 : AddHomGroup.twist (1 : A) = 1
  /-- `β` fixes `1`. -/
  mulTwist_one2 : HomRingType2.mulTwist (1 : A) = 1

/-- Mixin asserting `β = α` in a Hom-ring of type (2). -/
class IsAlphaHomRingType2 (A : Type u) [HomRingType2 A] : Prop where
  /-- `β = α`. -/
  mulTwist_eq_twist : ∀ x : A, HomRingType2.mulTwist x = AddHomGroup.twist x

/-- Mixin asserting `α` and `β` are bijective in a Hom-ring of type (2). -/
class IsRegularHomRingType2 (A : Type u) [HomRingType2 A] : Prop where
  /-- Bijectivity of `α`. -/
  bijective_twist : Bijective (AddHomGroup.twist (G := A))
  /-- Bijectivity of `β`. -/
  bijective_mulTwist : Bijective (HomRingType2.mulTwist (A := A))

instance {A : Type u} [HomRingType2 A] [IsRegularHomRingType2 A] : IsRegularAddHomGroup A :=
  ⟨IsRegularHomRingType2.bijective_twist⟩

namespace HomRingType1
/-- `mulTwist` packaged as an additive Hom-group endomorphism `A →ₐₕ A`. -/
@[expose] def mulTwistAddHom (A : Type u) [HomRingType1 A] : A →ₐₕ A :=
  ⟨mulTwist, HomRingType1.mulTwist_add, fun x => (HomRingType1.twist_comm_mulTwist x).symm⟩

section Basic
variable {A : Type u} [HomRingType1 A]
@[simp] theorem mulTwist_add_eq (x y : A) : mulTwist (x + y) = mulTwist x + mulTwist y :=
  HomRingType1.mulTwist_add x y
theorem twist_comm_mulTwist_eq (x : A) :
    AddHomGroup.twist (mulTwist x) = mulTwist (AddHomGroup.twist x) :=
  HomRingType1.twist_comm_mulTwist x
@[simp] theorem twist_mul_eq (x y : A) :
    AddHomGroup.twist (x * y) = AddHomGroup.twist x * AddHomGroup.twist y :=
  HomRingType1.twist_mul x y
@[simp] theorem mulTwist_mul_eq (x y : A) : mulTwist (x * y) = mulTwist x * mulTwist y :=
  HomRingType1.mulTwist_mul x y
theorem mul_hom_assoc_eq (x y z : A) : mulTwist x * (y * z) = (x * y) * mulTwist z :=
  HomRingType1.mul_hom_assoc x y z
theorem left_hom_distrib_eq (x y z : A) : AddHomGroup.twist x * (y + z) = x * y + x * z :=
  HomRingType1.left_hom_distrib x y z
theorem right_hom_distrib_eq (x y z : A) : (y + z) * AddHomGroup.twist x = y * x + z * x :=
  HomRingType1.right_hom_distrib x y z
@[simp] theorem mulTwistAddHom_apply (x : A) : mulTwistAddHom A x = mulTwist x := rfl
@[simp] theorem mulTwist_zero : mulTwist (0 : A) = 0 := (mulTwistAddHom A).map_zero
@[simp] theorem mulTwist_eq_twist_apply [IsAlphaHomRingType1 A] (x : A) :
    mulTwist x = AddHomGroup.twist x := IsAlphaHomRingType1.mulTwist_eq_twist x
theorem mul_hom_assoc_alpha [IsAlphaHomRingType1 A] (x y z : A) :
    AddHomGroup.twist x * (y * z) = (x * y) * AddHomGroup.twist z := by
  simpa using mul_hom_assoc_eq x y z

/-- When `α = id`, a Hom-ring of type (1) satisfies the Gohr–Frégier Hom-ring axioms. -/
theorem gohrFregier_of_twist_eq_id (hid : ∀ x : A, AddHomGroup.twist x = x) :
    (∀ x y z : A, x + (y + z) = (x + y) + z) ∧ (∀ x : A, x + 0 = x ∧ 0 + x = x) ∧
      (∀ x y z : A, x * (y + z) = x * y + x * z) ∧ (∀ x y z : A, (y + z) * x = y * x + z * x) ∧
      (∀ x y : A, mulTwist (x + y) = mulTwist x + mulTwist y) ∧
      (∀ x y z : A, mulTwist x * (y * z) = (x * y) * mulTwist z) :=
  ⟨fun x y z => by simpa [hid] using AddHomGroup.add_hom_assoc_eq x y z,
    fun _ => ⟨by simp [hid], by simp [hid]⟩,
    fun x y z => by simpa [hid] using left_hom_distrib_eq x y z,
    fun x y z => by simpa [hid] using right_hom_distrib_eq x y z, mulTwist_add_eq, mul_hom_assoc_eq⟩
end Basic

@[simp] theorem mul_one_eq {A : Type u} [UnitaryHomRingType1 A] (x : A) : x * 1 = mulTwist x :=
  UnitaryHomRingType1.mul_one_hom x
@[simp] theorem one_mul_eq {A : Type u} [UnitaryHomRingType1 A] (x : A) : 1 * x = mulTwist x :=
  UnitaryHomRingType1.one_mul_hom x
@[simp] theorem twist_one_eq {A : Type u} [UnitaryHomRingType1 A] :
    AddHomGroup.twist (1 : A) = 1 := UnitaryHomRingType1.twist_one
@[simp] theorem mulTwist_one_eq {A : Type u} [UnitaryHomRingType1 A] : mulTwist (1 : A) = 1 :=
  UnitaryHomRingType1.mulTwist_one

/-- From unitary Hom-ring axioms with `α` multiplicative, `β`-Hom-associativity, and either left
or right `α`-Hom-distributivity, `β` is an endomorphism of `(A, +, 0, α)` and multiplicative. -/
theorem mulTwist_end_and_mul_of_unitary_axioms {A : Type u}
    [AddHomGroup A] [Mul A] [One A] (β : A → A)
    (htwist_mul : ∀ x y : A, AddHomGroup.twist (x * y) = AddHomGroup.twist x * AddHomGroup.twist y)
    (hassoc : ∀ x y z : A, β x * (y * z) = (x * y) * β z)
    (hdistrib : (∀ x y z : A, AddHomGroup.twist x * (y + z) = x * y + x * z) ∨
      (∀ x y z : A, (y + z) * AddHomGroup.twist x = y * x + z * x))
    (hmul_one : ∀ x : A, x * 1 = β x) (hone_mul : ∀ x : A, 1 * x = β x)
    (htwist_one : AddHomGroup.twist (1 : A) = 1) (hβ_one : β 1 = 1) :
    (∀ x y : A, β (x + y) = β x + β y) ∧
      (∀ x : A, AddHomGroup.twist (β x) = β (AddHomGroup.twist x)) ∧
      (∀ x y : A, β (x * y) = β x * β y) := by
  refine ⟨?_, fun x => ?_, fun x y => ?_⟩
  · rcases hdistrib with hleft | hright
    · intro x y; rw [← hone_mul (x + y), ← htwist_one, hleft 1 x y, hone_mul, hone_mul]
    · intro x y; rw [← hmul_one (x + y), ← htwist_one, hright 1 x y, hmul_one, hmul_one]
  · rw [← hone_mul x, htwist_mul, htwist_one, hone_mul]
  · rw [← hmul_one (x * y), ← hβ_one, ← hassoc, hmul_one]

/-- Equivalence `A ≃ A` induced by `mulTwist` in a regular Hom-ring of type (1). -/
@[expose] noncomputable def mulTwistEquiv (A : Type u)
    [HomRingType1 A] [IsRegularHomRingType1 A] : A ≃ A :=
  Equiv.ofBijective mulTwist IsRegularHomRingType1.bijective_mulTwist

section Regular
variable {A : Type u} [HomRingType1 A] [IsRegularHomRingType1 A]
theorem mulTwist_injective : Injective (mulTwist (A := A)) :=
  IsRegularHomRingType1.bijective_mulTwist.injective
@[simp] theorem mulTwistEquiv_apply (x : A) : mulTwistEquiv A x = mulTwist x := rfl
@[simp] theorem mulTwist_mulTwistEquiv_symm (x : A) : mulTwist ((mulTwistEquiv A).symm x) = x :=
  (mulTwistEquiv A).apply_symm_apply x
@[simp] theorem mulTwistEquiv_symm_mulTwist (x : A) : (mulTwistEquiv A).symm (mulTwist x) = x :=
  (mulTwistEquiv A).symm_apply_apply x
@[simp] theorem mulTwistEquiv_symm_zero : (mulTwistEquiv A).symm (0 : A) = 0 :=
  mulTwist_injective (by simp)
@[simp] theorem mulTwistEquiv_symm_add (x y : A) :
    (mulTwistEquiv A).symm (x + y) = (mulTwistEquiv A).symm x + (mulTwistEquiv A).symm y :=
  mulTwist_injective (by simp)
@[simp] theorem mulTwistEquiv_symm_mul (x y : A) :
    (mulTwistEquiv A).symm (x * y) = (mulTwistEquiv A).symm x * (mulTwistEquiv A).symm y :=
  mulTwist_injective (by simp)
@[simp] theorem twistEquiv_symm_mul (x y : A) : (AddHomGroup.twistEquiv A).symm (x * y) =
    (AddHomGroup.twistEquiv A).symm x * (AddHomGroup.twistEquiv A).symm y :=
  AddHomGroup.twist_injective (by simp)
theorem twist_mulTwistEquiv_symm (x : A) :
    AddHomGroup.twist ((mulTwistEquiv A).symm x) = (mulTwistEquiv A).symm (AddHomGroup.twist x) :=
  mulTwist_injective (by rw [← twist_comm_mulTwist_eq, mulTwist_mulTwistEquiv_symm,
    mulTwist_mulTwistEquiv_symm])
theorem mulTwist_twistEquiv_symm (x : A) :
    mulTwist ((AddHomGroup.twistEquiv A).symm x) = (AddHomGroup.twistEquiv A).symm (mulTwist x) :=
  AddHomGroup.twist_injective (by rw [twist_comm_mulTwist_eq, AddHomGroup.twist_twistEquiv_symm,
    AddHomGroup.twist_twistEquiv_symm])
@[simp] theorem mulTwistEquiv_symm_one {B : Type u}
    [UnitaryHomRingType1 B] [IsRegularHomRingType1 B] : (mulTwistEquiv B).symm (1 : B) = 1 :=
  mulTwist_injective (by simp)
end Regular
end HomRingType1

/-- Construct a `UnitaryHomRingType1` from `twist_mul`, `MK1`–`MK5` without extra `β` axioms. -/
@[instance_reducible, expose]
def UnitaryHomRingType1.ofAxioms {A : Type u}
    [AddHomGroup A] [IsAddCommHomGroup A] [Mul A] [One A] (β : A → A)
    (twist_mul : ∀ x y : A, AddHomGroup.twist (x * y) = AddHomGroup.twist x * AddHomGroup.twist y)
    (mul_hom_assoc : ∀ x y z : A, β x * (y * z) = (x * y) * β z)
    (left_hom_distrib : ∀ x y z : A, AddHomGroup.twist x * (y + z) = x * y + x * z)
    (right_hom_distrib : ∀ x y z : A, (y + z) * AddHomGroup.twist x = y * x + z * x)
    (mul_one_hom : ∀ x : A, x * 1 = β x) (one_mul_hom : ∀ x : A, 1 * x = β x)
    (twist_one : AddHomGroup.twist (1 : A) = 1) (mulTwist_one : β 1 = 1) :
    UnitaryHomRingType1 A :=
  let h := HomRingType1.mulTwist_end_and_mul_of_unitary_axioms β twist_mul mul_hom_assoc
    (Or.inl left_hom_distrib) mul_one_hom one_mul_hom twist_one mulTwist_one
  { add_comm := AddHomGroup.add_comm_eq, mulTwist := β, mulTwist_add := h.1
    twist_comm_mulTwist := h.2.1, twist_mul := twist_mul, mulTwist_mul := h.2.2
    mul_hom_assoc := mul_hom_assoc, left_hom_distrib := left_hom_distrib
    right_hom_distrib := right_hom_distrib, mul_one_hom := mul_one_hom
    one_mul_hom := one_mul_hom, twist_one := twist_one, mulTwist_one := mulTwist_one }

namespace HomRingType2
/-- `mulTwist` packaged as an additive Hom-group endomorphism `A →ₐₕ A`. -/
@[expose] def mulTwistAddHom (A : Type u) [HomRingType2 A] : A →ₐₕ A :=
  ⟨mulTwist, HomRingType2.mulTwist_add, fun x => (HomRingType2.twist_comm_mulTwist x).symm⟩

section Basic
variable {A : Type u} [HomRingType2 A]
@[simp] theorem mulTwist_add_eq (x y : A) : mulTwist (x + y) = mulTwist x + mulTwist y :=
  HomRingType2.mulTwist_add x y
theorem twist_comm_mulTwist_eq (x : A) :
    AddHomGroup.twist (mulTwist x) = mulTwist (AddHomGroup.twist x) :=
  HomRingType2.twist_comm_mulTwist x
@[simp] theorem twist_mul_eq (x y : A) :
    AddHomGroup.twist (x * y) = AddHomGroup.twist x * AddHomGroup.twist y :=
  HomRingType2.twist_mul x y
@[simp] theorem mulTwist_mul_eq (x y : A) : mulTwist (x * y) = mulTwist x * mulTwist y :=
  HomRingType2.mulTwist_mul x y
@[simp] theorem mulTwist_zero : mulTwist (0 : A) = 0 := (mulTwistAddHom A).map_zero
@[simp] theorem mulTwist_eq_twist_apply [IsAlphaHomRingType2 A] (x : A) :
    mulTwist x = AddHomGroup.twist x := IsAlphaHomRingType2.mulTwist_eq_twist x
end Basic

@[simp] theorem mul_one_eq {A : Type u} [UnitaryHomRingType2 A] (x : A) : x * 1 = mulTwist x :=
  UnitaryHomRingType2.mul_one_hom2 x
@[simp] theorem one_mul_eq {A : Type u} [UnitaryHomRingType2 A] (x : A) :
    1 * x = AddHomGroup.twist x := UnitaryHomRingType2.one_mul_hom2 x
@[simp] theorem twist_one_eq {A : Type u} [UnitaryHomRingType2 A] :
    AddHomGroup.twist (1 : A) = 1 := UnitaryHomRingType2.twist_one2
@[simp] theorem mulTwist_one_eq {A : Type u} [UnitaryHomRingType2 A] : mulTwist (1 : A) = 1 :=
  UnitaryHomRingType2.mulTwist_one2

/-- Equivalence `A ≃ A` induced by `mulTwist` in a regular Hom-ring of type (2). -/
@[expose] noncomputable def mulTwistEquiv (A : Type u)
    [HomRingType2 A] [IsRegularHomRingType2 A] : A ≃ A :=
  Equiv.ofBijective mulTwist IsRegularHomRingType2.bijective_mulTwist

section Regular
variable {A : Type u} [HomRingType2 A] [IsRegularHomRingType2 A]
theorem mulTwist_injective : Injective (mulTwist (A := A)) :=
  IsRegularHomRingType2.bijective_mulTwist.injective
@[simp] theorem mulTwistEquiv_apply (x : A) : mulTwistEquiv A x = mulTwist x := rfl
@[simp] theorem mulTwist_mulTwistEquiv_symm (x : A) : mulTwist ((mulTwistEquiv A).symm x) = x :=
  (mulTwistEquiv A).apply_symm_apply x
@[simp] theorem mulTwistEquiv_symm_mulTwist (x : A) : (mulTwistEquiv A).symm (mulTwist x) = x :=
  (mulTwistEquiv A).symm_apply_apply x
@[simp] theorem mulTwistEquiv_symm_zero : (mulTwistEquiv A).symm (0 : A) = 0 :=
  mulTwist_injective (by simp)
@[simp] theorem mulTwistEquiv_symm_add (x y : A) :
    (mulTwistEquiv A).symm (x + y) = (mulTwistEquiv A).symm x + (mulTwistEquiv A).symm y :=
  mulTwist_injective (by simp)
@[simp] theorem mulTwistEquiv_symm_mul (x y : A) :
    (mulTwistEquiv A).symm (x * y) = (mulTwistEquiv A).symm x * (mulTwistEquiv A).symm y :=
  mulTwist_injective (by simp)
@[simp] theorem twistEquiv_symm_mul (x y : A) : (AddHomGroup.twistEquiv A).symm (x * y) =
    (AddHomGroup.twistEquiv A).symm x * (AddHomGroup.twistEquiv A).symm y :=
  AddHomGroup.twist_injective (by simp)
theorem twist_mulTwistEquiv_symm (x : A) :
    AddHomGroup.twist ((mulTwistEquiv A).symm x) = (mulTwistEquiv A).symm (AddHomGroup.twist x) :=
  mulTwist_injective (by rw [← twist_comm_mulTwist_eq, mulTwist_mulTwistEquiv_symm,
    mulTwist_mulTwistEquiv_symm])
theorem twistEquiv_symm_mulTwistEquiv_symm (x : A) :
    (AddHomGroup.twistEquiv A).symm ((mulTwistEquiv A).symm x) =
      (mulTwistEquiv A).symm ((AddHomGroup.twistEquiv A).symm x) :=
  AddHomGroup.twist_injective (by rw [AddHomGroup.twist_twistEquiv_symm,
    twist_mulTwistEquiv_symm, AddHomGroup.twist_twistEquiv_symm])
@[simp] theorem mulTwistEquiv_symm_one {B : Type u}
    [UnitaryHomRingType2 B] [IsRegularHomRingType2 B] : (mulTwistEquiv B).symm (1 : B) = 1 :=
  mulTwist_injective (by simp)
@[simp] theorem twistEquiv_symm_one {B : Type u} [UnitaryHomRingType2 B] [IsRegularHomRingType2 B] :
    (AddHomGroup.twistEquiv B).symm (1 : B) = 1 := AddHomGroup.twist_injective (by simp)
end Regular
end HomRingType2

/-- Combined four identities for any Hom-ring of type (1). -/
theorem HomRingType1.lemma_ring1 {A : Type u} [HomRingType1 A] (x y z : A) :
    (mulTwist (AddHomGroup.twist^[2] x) * (mulTwist (AddHomGroup.twist y) * mulTwist^[2] z) =
        AddHomGroup.twist (AddHomGroup.twist x * mulTwist y) * mulTwist^[3] z) ∧
      ((AddHomGroup.twist^[2] x * mulTwist (AddHomGroup.twist y)) *
          mulTwist^[2] (AddHomGroup.twist z) =
        mulTwist (AddHomGroup.twist (AddHomGroup.twist x * (y * z)))) ∧
      (AddHomGroup.twist^[2] x * mulTwist (y + z) =
        AddHomGroup.twist x * mulTwist y + AddHomGroup.twist x * mulTwist z) ∧
      (AddHomGroup.twist (y + z) * AddHomGroup.twist (mulTwist x) =
        AddHomGroup.twist y * mulTwist x + AddHomGroup.twist z * mulTwist x) :=
  ⟨by rw [mul_hom_assoc_eq, ← twist_comm_mulTwist_eq y]; simp [Function.iterate_succ_apply'],
   by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, twist_mul_eq,
        mulTwist_mul_eq]; exact (mul_hom_assoc_eq _ _ _).symm,
   by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, mulTwist_add_eq]
      exact left_hom_distrib_eq _ _ _,
   by rw [AddHomGroup.map_add_twist]; exact right_hom_distrib_eq _ _ _⟩

/-- Combined four identities for any regular Hom-ring of type (2). -/
theorem HomRingType2.lemma_ring2 {A : Type u} [HomRingType2 A] [IsRegularHomRingType2 A]
    (x y z : A) :
    (mulTwist x * (y * z) = (x * y) * AddHomGroup.twist z) ∧
      ((x * y) * mulTwist z =
        mulTwist x * (y * mulTwist ((AddHomGroup.twistEquiv A).symm z))) ∧
      (AddHomGroup.twist x * (y + z) = x * y + x * z) ∧
      ((y + z) * AddHomGroup.twist x = y * x + z * x) := by
  have h1 : ∀ a b c : A, mulTwist a * (b * c) = (a * b) * AddHomGroup.twist c := fun a b c => by
    let u := (AddHomGroup.twistEquiv A).symm ((AddHomGroup.twistEquiv A).symm a)
    let v := (AddHomGroup.twistEquiv A).symm ((mulTwistEquiv A).symm b)
    let w := (mulTwistEquiv A).symm ((mulTwistEquiv A).symm c)
    have hu : AddHomGroup.twist^[2] u = a := by simp [u, Function.iterate_succ_apply']
    have hv : mulTwist (AddHomGroup.twist v) = b := by simp [v]
    have hw : mulTwist^[2] w = c := by simp [w, Function.iterate_succ_apply']
    have hwa : mulTwist^[2] (AddHomGroup.twist w) = AddHomGroup.twist c := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [← twist_comm_mulTwist_eq, ← twist_comm_mulTwist_eq]
      simpa [Function.iterate_succ_apply'] using congrArg AddHomGroup.twist hw
    have h := HomRingType2.mul_hom_assoc2 u v w; rw [hu, hv, hw, hwa] at h; exact h
  refine ⟨h1 x y z, ?_, ?_, ?_⟩
  · calc (x * y) * mulTwist z
        = (x * y) * AddHomGroup.twist (mulTwist ((AddHomGroup.twistEquiv A).symm z)) := by
          rw [twist_comm_mulTwist_eq, AddHomGroup.twist_twistEquiv_symm]
    _ = mulTwist x * (y * mulTwist ((AddHomGroup.twistEquiv A).symm z)) := (h1 _ _ _).symm
  · simpa [Function.iterate_succ_apply', mulTwist_add_eq] using
      HomRingType2.left_hom_distrib2 ((AddHomGroup.twistEquiv A).symm x)
        ((mulTwistEquiv A).symm y) ((mulTwistEquiv A).symm z)
  · simpa [AddHomGroup.map_add_twist] using
      HomRingType2.right_hom_distrib2 ((mulTwistEquiv A).symm x)
        ((AddHomGroup.twistEquiv A).symm y) ((AddHomGroup.twistEquiv A).symm z)

/-- Every `α`-Hom-ring of type (1) is canonically a Hom-ring of type (2). -/
@[instance_reducible, expose]
def HomRingType1.toHomRingType2OfAlpha (A : Type u) [HomRingType1 A] [IsAlphaHomRingType1 A] :
    HomRingType2 A where
  add_comm := AddHomGroup.add_comm_eq; mulTwist := HomRingType1.mulTwist
  mulTwist_add := HomRingType1.mulTwist_add_eq
  twist_comm_mulTwist := HomRingType1.twist_comm_mulTwist_eq
  twist_mul := HomRingType1.twist_mul_eq; mulTwist_mul := HomRingType1.mulTwist_mul_eq
  mul_hom_assoc2 x y z := by
    have h := HomRingType1.lemma_ring1 x y z; rw [h.1, h.2.1]
    simp only [HomRingType1.mulTwist_eq_twist_apply, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    rw [HomRingType1.mul_hom_assoc_alpha]; simp [HomRingType1.twist_mul_eq]
  left_hom_distrib2 x y z := (HomRingType1.lemma_ring1 x y z).2.2.1
  right_hom_distrib2 x y z := (HomRingType1.lemma_ring1 x y z).2.2.2

/-- Unitary `α`-Hom-ring of type (1) viewed as a unitary Hom-ring of type (2). -/
@[instance_reducible, expose]
def UnitaryHomRingType1.toUnitaryHomRingType2OfAlpha (A : Type u)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] : UnitaryHomRingType2 A :=
  { HomRingType1.toHomRingType2OfAlpha A with
    mul_one_hom2 := HomRingType1.mul_one_eq
    one_mul_hom2 := fun x =>
      (HomRingType1.one_mul_eq x).trans (HomRingType1.mulTwist_eq_twist_apply x)
    twist_one2 := HomRingType1.twist_one_eq, mulTwist_one2 := HomRingType1.mulTwist_one_eq }

/-- Every regular `α`-Hom-ring of type (2) is canonically a Hom-ring of type (1). -/
@[instance_reducible, expose]
def HomRingType2.toHomRingType1OfRegularAlpha (A : Type u)
    [HomRingType2 A] [IsAlphaHomRingType2 A] [IsRegularHomRingType2 A] : HomRingType1 A where
  add_comm := AddHomGroup.add_comm_eq; mulTwist := HomRingType2.mulTwist
  mulTwist_add := HomRingType2.mulTwist_add_eq
  twist_comm_mulTwist := HomRingType2.twist_comm_mulTwist_eq
  twist_mul := HomRingType2.twist_mul_eq; mulTwist_mul := HomRingType2.mulTwist_mul_eq
  mul_hom_assoc x y z := by
    rw [(HomRingType2.lemma_ring2 x y z).1, HomRingType2.mulTwist_eq_twist_apply z]
  left_hom_distrib x y z := (HomRingType2.lemma_ring2 x y z).2.2.1
  right_hom_distrib x y z := (HomRingType2.lemma_ring2 x y z).2.2.2

/-- Unitary regular `α`-Hom-ring of type (2) viewed as a unitary Hom-ring of type (1). -/
@[instance_reducible, expose]
def UnitaryHomRingType2.toUnitaryHomRingType1OfRegularAlpha (A : Type u)
    [UnitaryHomRingType2 A] [IsAlphaHomRingType2 A] [IsRegularHomRingType2 A] :
    UnitaryHomRingType1 A :=
  { HomRingType2.toHomRingType1OfRegularAlpha A with
    mul_one_hom := HomRingType2.mul_one_eq
    one_mul_hom := fun x =>
      (HomRingType2.one_mul_eq x).trans (HomRingType2.mulTwist_eq_twist_apply x).symm
    twist_one := HomRingType2.twist_one_eq, mulTwist_one := HomRingType2.mulTwist_one_eq }

/-- Equivalence of regular `α`-Hom-ring structures of types (1) and (2) on a regular abelian
Hom-group `(A, +, 0, α)` with multiplication `*`. -/
theorem regularAlphaHomRingType1_iff_type2 (A : Type u)
    [instAdd : AddHomGroup A] [IsRegularAddHomGroup A] [instMul : Mul A] :
    (∃ h : HomRingType1 A,
        h.toAddHomGroup = instAdd ∧ h.toMul = instMul ∧ h.mulTwist = AddHomGroup.twist) ↔
      (∃ h : HomRingType2 A,
        h.toAddHomGroup = instAdd ∧ h.toMul = instMul ∧ h.mulTwist = AddHomGroup.twist) := by
  constructor
  · rintro ⟨h1, hadd, hmul, htw⟩
    let instA1 : @IsAlphaHomRingType1 A h1 := ⟨fun x => by rw [hadd]; exact congrFun htw x⟩
    exact ⟨@HomRingType1.toHomRingType2OfAlpha A h1 instA1, hadd, hmul, htw⟩
  · rintro ⟨h2, hadd, hmul, htw⟩
    let instA2 : @IsAlphaHomRingType2 A h2 := ⟨fun x => by rw [hadd]; exact congrFun htw x⟩
    let instR2 : @IsRegularHomRingType2 A h2 :=
      ⟨by rw [hadd]; exact IsRegularAddHomGroup.bijective_twist,
        by rw [htw]; exact IsRegularAddHomGroup.bijective_twist⟩
    exact ⟨@HomRingType2.toHomRingType1OfRegularAlpha A h2 instA2 instR2, hadd, hmul, htw⟩

end Papers.arxiv_2101_03333

end
