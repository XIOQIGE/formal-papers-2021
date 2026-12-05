module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2101_03333.CommutatorSimple

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensor Product of Regular Hom-Groups

Formalization of Section 5 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and Esmael
Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2203–2334).

## Main declarations

- `HomGroupBilinear`: Hom-bilinear maps `f : A → B → C` from two multiplicative Hom-groups into
  a (not necessarily commutative) additive Hom-group (`HL(A, B; C)`), with specialization
  `HomGroupBilinear.equivBihomOfTwistEqId` at `α_A = α_B = α_C = id`.
- `HomGroupBilinear.map_one_left`, `HomGroupBilinear.map_one_right` (Lemma 5.3),
  `HomGroupBilinear.map_inv_left`, `HomGroupBilinear.map_inv_right` (Corollary 5.4),
  `HomGroupBilinear.image_comm` (Lemma 5.5), `HomGroupBilinear.map_commutator_left`,
  `HomGroupBilinear.commutatorSubgroup_le_leftAnnSubgroup` (Lemma 5.6): vanishing on units,
  inversion linearity, commutativity of the image, and vanishing on `[A, A]` and `[B, B]`.
- `HomGroupTensorProduct`, `HomGroupTensorProduct.tmap`, `HomGroupTensorProduct.lift`,
  `HomGroupTensorProduct.hom_ext`, `HomGroupTensorProduct.existsUnique_lift`,
  `HomGroupTensorProduct.unique_equiv`: existence and universal property of the tensor product
  `A ⊗ B` of two regular Hom-groups (for possibly non-commutative regular targets `C`), and
  uniqueness up to unique isomorphism (Proposition 5.8).
- `HomGroupTensorProduct.symmEquiv`: symmetry isomorphism `A ⊗ B ≃ₐₕ B ⊗ A` (Lemma 5.9).
- `propL2329_counterexample`, `HomGroupTensorProduct.abelianizationBilinearEquiv`,
  `HomGroupTensorProduct.abelianizationEquiv`: counterexample to `A ⊗ B ≅ A^{ab} × B^{ab}`
  (Proposition 5.10) and sharp repairs `HL(A, B; C) ≃ HL(A^{ab}, B^{ab}; C)`,
  `A ⊗ B ≃ₐₕ A^{ab} ⊗ B^{ab}`, and `isAddCommHomGroup_of_universal`.

## Source correspondence

- Section 5: `HomGroupBilinear`, `equivBihomOfTwistEqId`, Lemma 5.3, Corollary 5.4, Lemma 5.5,
  Lemma 5.6, `HomGroupTensorProduct`, `unique_equiv` (Proposition 5.8), `symmEquiv` (Lemma 5.9),
  `propL2329_counterexample` (Proposition 5.10), `abelianizationEquiv`.

## Formalization Notes

- Proof of Lemma 5.5: prints `+` in place of `*` inside the multiplicative
  Hom-groups `A` and `B`; the theorem itself holds verbatim (even without regularity of `A`, `B`).
- Proof of Lemma 5.6: skips applying Lemma 5.5 when negating sums in the
  possibly non-commutative codomain `C`; using Lemma 5.5, single commutators map to `0` and
  closure of the kernels `{a | ∀ b, f a b = 0}` and `{b | ∀ a, f a b = 0}` as Hom-subgroups
  yields containment of `[A, A]` and `[B, B]`.
- Proposition 5.10 claims `A ⊗ B ≅ A^{ab} × B^{ab}` for all regular Hom-groups
  `A, B`. On `A = (ZMod 2)_{id}` and `B = (ZMod 3)_{id}`, `A ⊗ B` is trivial while
  `A^{ab} × B^{ab}` has cardinality `6` (`propL2329_counterexample`). The sharp repair proved by
  the source argument is `HL(A, B; C) ≃ HL(A^{ab}, B^{ab}; C)`, `A ⊗ B ≃ₐₕ A^{ab} ⊗ B^{ab}`,
  and commutativity of `A ⊗ B`.
-/

public section

namespace Papers.arxiv_2101_03333

open Function
open scoped TensorProduct

universe u v w

/-! ### Section 5.1: Hom-Bilinear Maps and Basic Lemmas -/

section HomGroupBilinearDefs

/-- A Hom-bilinear map `f : A → B → C` from multiplicative Hom-groups `(A, α_A)` and `(B, α_B)`
into a (not necessarily commutative) additive Hom-group `(C, α_C)` (`main.tex:2204`). -/
@[ext]
structure HomGroupBilinear (A : Type u) (B : Type v) (C : Type w)
    [HomGroup A] [HomGroup B] [AddHomGroup C] where
  /-- Underlying curried map `A → B → C`. -/
  toFun : A → B → C
  /-- Left Hom-multiplicativity: `f (a₁ * a₂) (α_B b) = f a₁ b + f a₂ b`. -/
  map_mul_left' : ∀ (a₁ a₂ : A) (b : B),
    toFun (a₁ * a₂) (HomGroup.twist b) = toFun a₁ b + toFun a₂ b
  /-- Right Hom-multiplicativity: `f (α_A a) (b₁ * b₂) = f a b₁ + f a b₂`. -/
  map_mul_right' : ∀ (a : A) (b₁ b₂ : B),
    toFun (HomGroup.twist a) (b₁ * b₂) = toFun a b₁ + toFun a b₂
  /-- Twist compatibility: `f (α_A a) (α_B b) = α_C (f a b)`. -/
  map_twist' : ∀ (a : A) (b : B),
    toFun (HomGroup.twist a) (HomGroup.twist b) = AddHomGroup.twist (toFun a b)

namespace HomGroupBilinear

section Basic

variable {A : Type u} {B : Type v} {C : Type w} {D : Type*}
  [HomGroup A] [HomGroup B] [AddHomGroup C] [AddHomGroup D]

instance : FunLike (HomGroupBilinear A B C) A (B → C) where
  coe := HomGroupBilinear.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : A → B → C)
    (hl : ∀ a₁ a₂ b, f (a₁ * a₂) (HomGroup.twist b) = f a₁ b + f a₂ b)
    (hr : ∀ a b₁ b₂, f (HomGroup.twist a) (b₁ * b₂) = f a b₁ + f a b₂)
    (ht : ∀ a b, f (HomGroup.twist a) (HomGroup.twist b) = AddHomGroup.twist (f a b)) :
    ((⟨f, hl, hr, ht⟩ : HomGroupBilinear A B C) : A → B → C) = f := rfl

@[simp]
theorem map_mul_left (f : HomGroupBilinear A B C) (a₁ a₂ : A) (b : B) :
    f (a₁ * a₂) (HomGroup.twist b) = f a₁ b + f a₂ b :=
  f.map_mul_left' a₁ a₂ b

@[simp]
theorem map_mul_right (f : HomGroupBilinear A B C) (a : A) (b₁ b₂ : B) :
    f (HomGroup.twist a) (b₁ * b₂) = f a b₁ + f a b₂ :=
  f.map_mul_right' a b₁ b₂

@[simp]
theorem map_twist (f : HomGroupBilinear A B C) (a : A) (b : B) :
    f (HomGroup.twist a) (HomGroup.twist b) = AddHomGroup.twist (f a b) :=
  f.map_twist' a b

/-- Post-composition of a Hom-bilinear map with an additive Hom-group homomorphism. -/
@[expose] def compAddHom (g : C →ₐₕ D) (f : HomGroupBilinear A B C) : HomGroupBilinear A B D where
  toFun a b := g (f a b)
  map_mul_left' a₁ a₂ b := by rw [f.map_mul_left, g.map_add]
  map_mul_right' a b₁ b₂ := by rw [f.map_mul_right, g.map_add]
  map_twist' a b := by rw [f.map_twist, g.map_twist]

@[simp]
theorem compAddHom_apply (g : C →ₐₕ D) (f : HomGroupBilinear A B C) (a : A) (b : B) :
    compAddHom g f a b = g (f a b) := rfl

/-- Pre-composition of a Hom-bilinear map with Hom-group homomorphisms in both arguments. -/
@[expose] def compHom {A' : Type*} {B' : Type*} [HomGroup A'] [HomGroup B']
    (φ : A' →ₕ A) (ψ : B' →ₕ B) (f : HomGroupBilinear A B C) : HomGroupBilinear A' B' C where
  toFun a b := f (φ a) (ψ b)
  map_mul_left' a₁ a₂ b := by rw [φ.map_mul, ψ.map_twist, f.map_mul_left]
  map_mul_right' a b₁ b₂ := by rw [φ.map_twist, ψ.map_mul, f.map_mul_right]
  map_twist' a b := by rw [φ.map_twist, ψ.map_twist, f.map_twist]

@[simp]
theorem compHom_apply {A' : Type*} {B' : Type*} [HomGroup A'] [HomGroup B']
    (φ : A' →ₕ A) (ψ : B' →ₕ B) (f : HomGroupBilinear A B C) (a : A') (b : B') :
    compHom φ ψ f a b = f (φ a) (ψ b) := rfl

/-- Remark (`main.tex:2213`): when `α_A = α_B = α_C = id`, `HomGroupBilinear A B C` reduces
to ordinary bihomomorphisms `f : A → B → C`. -/
def equivBihomOfTwistEqId
    (hA : ∀ a : A, HomGroup.twist a = a)
    (hB : ∀ b : B, HomGroup.twist b = b)
    (hC : ∀ c : C, AddHomGroup.twist c = c) :
    HomGroupBilinear A B C ≃
      {f : A → B → C // (∀ a₁ a₂ b, f (a₁ * a₂) b = f a₁ b + f a₂ b) ∧
        (∀ a b₁ b₂, f a (b₁ * b₂) = f a b₁ + f a b₂)} where
  toFun f := ⟨f,
    fun a₁ a₂ b => by simpa [hB] using f.map_mul_left a₁ a₂ b,
    fun a b₁ b₂ => by simpa [hA] using f.map_mul_right a b₁ b₂⟩
  invFun f :=
    { toFun := f.1
      map_mul_left' := fun a₁ a₂ b => by simpa [hB] using f.2.1 a₁ a₂ b
      map_mul_right' := fun a b₁ b₂ => by simpa [hA] using f.2.2 a b₁ b₂
      map_twist' := fun a b => by simp [hA, hB, hC] }
  left_inv f := by ext a b; rfl
  right_inv f := by ext a b; rfl

end Basic

section RegularTarget

variable {A : Type u} {B : Type v} {C : Type w}
  [HomGroup A] [HomGroup B] [AddHomGroup C] [IsRegularAddHomGroup C]

/-- Lemma `\label{TT1}` (left part): `f 1 b = 0` for regular target `C`. -/
@[simp]
theorem map_one_left (f : HomGroupBilinear A B C) (b : B) : f 1 b = 0 := by
  have hdup : AddHomGroup.twist (f 1 b) = f 1 b + f 1 b := by
    calc AddHomGroup.twist (f 1 b)
        = f (HomGroup.twist 1) (HomGroup.twist b) := (f.map_twist 1 b).symm
      _ = f ((1 : A) * 1) (HomGroup.twist b) := by rw [HomGroup.one_mul_eq (1 : A)]
      _ = f 1 b + f 1 b := f.map_mul_left 1 1 b
  have hzero : (0 : C) = AddHomGroup.twist^[2] (f 1 b) := by
    calc (0 : C) = AddHomGroup.twist (-(f 1 b) + f 1 b) := by
          rw [AddHomGroup.neg_add_self, AddHomGroup.map_zero_twist]
      _ = AddHomGroup.twist (-(f 1 b)) + AddHomGroup.twist (f 1 b) :=
          AddHomGroup.map_add_twist _ _
      _ = AddHomGroup.twist (-(f 1 b)) + (f 1 b + f 1 b) := by rw [hdup]
      _ = (-(f 1 b) + f 1 b) + AddHomGroup.twist (f 1 b) :=
          AddHomGroup.add_hom_assoc_eq _ _ _
      _ = (0 : C) + AddHomGroup.twist (f 1 b) := by rw [AddHomGroup.neg_add_self]
      _ = AddHomGroup.twist^[2] (f 1 b) := by
          rw [AddHomGroup.zero_add_eq, Function.iterate_succ_apply', Function.iterate_one]
  exact (AddHomGroup.iterate_twist_injective 2
    (hzero.symm.trans (AddHomGroup.iterate_twist_zero 2).symm))

/-- Lemma `\label{TT1}` (right part): `f a 1 = 0` for regular target `C`. -/
@[simp]
theorem map_one_right (f : HomGroupBilinear A B C) (a : A) : f a 1 = 0 := by
  have hdup : AddHomGroup.twist (f a 1) = f a 1 + f a 1 := by
    calc AddHomGroup.twist (f a 1)
        = f (HomGroup.twist a) (HomGroup.twist 1) := (f.map_twist a 1).symm
      _ = f (HomGroup.twist a) ((1 : B) * 1) := by rw [HomGroup.one_mul_eq (1 : B)]
      _ = f a 1 + f a 1 := f.map_mul_right a 1 1
  have hzero : (0 : C) = AddHomGroup.twist^[2] (f a 1) := by
    calc (0 : C) = AddHomGroup.twist (-(f a 1) + f a 1) := by
          rw [AddHomGroup.neg_add_self, AddHomGroup.map_zero_twist]
      _ = AddHomGroup.twist (-(f a 1)) + AddHomGroup.twist (f a 1) :=
          AddHomGroup.map_add_twist _ _
      _ = AddHomGroup.twist (-(f a 1)) + (f a 1 + f a 1) := by rw [hdup]
      _ = (-(f a 1) + f a 1) + AddHomGroup.twist (f a 1) :=
          AddHomGroup.add_hom_assoc_eq _ _ _
      _ = (0 : C) + AddHomGroup.twist (f a 1) := by rw [AddHomGroup.neg_add_self]
      _ = AddHomGroup.twist^[2] (f a 1) := by
          rw [AddHomGroup.zero_add_eq, Function.iterate_succ_apply', Function.iterate_one]
  exact (AddHomGroup.iterate_twist_injective 2
    (hzero.symm.trans (AddHomGroup.iterate_twist_zero 2).symm))

/-- Lemma `\label{T1}` (`main.tex:2240`): `f a₁ b₂ + f a₂ b₁ = f a₂ b₁ + f a₁ b₂` in any
regular (possibly non-commutative) additive Hom-group `C`. -/
theorem image_comm (f : HomGroupBilinear A B C) (a₁ a₂ : A) (b₁ b₂ : B) :
    f a₁ b₂ + f a₂ b₁ = f a₂ b₁ + f a₁ b₂ := by
  have hL : f (HomGroup.twist^[2] (a₁ * a₂)) (HomGroup.twist^[2] (b₁ * b₂)) =
      AddHomGroup.twist ((f a₁ b₁ + f a₂ b₁) + (f a₁ b₂ + f a₂ b₂)) := by
    calc f (HomGroup.twist^[2] (a₁ * a₂)) (HomGroup.twist^[2] (b₁ * b₂))
        = f (HomGroup.twist (HomGroup.twist (a₁ * a₂)))
            (HomGroup.twist (HomGroup.twist b₁) * HomGroup.twist (HomGroup.twist b₂)) := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
            HomGroup.map_mul_twist]
      _ = f (HomGroup.twist (a₁ * a₂)) (HomGroup.twist (HomGroup.twist b₁)) +
            f (HomGroup.twist (a₁ * a₂)) (HomGroup.twist (HomGroup.twist b₂)) :=
          f.map_mul_right (HomGroup.twist (a₁ * a₂))
            (HomGroup.twist (HomGroup.twist b₁)) (HomGroup.twist (HomGroup.twist b₂))
      _ = (f (HomGroup.twist a₁) (HomGroup.twist b₁) +
              f (HomGroup.twist a₂) (HomGroup.twist b₁)) +
            (f (HomGroup.twist a₁) (HomGroup.twist b₂) +
              f (HomGroup.twist a₂) (HomGroup.twist b₂)) := by
          rw [HomGroup.map_mul_twist, f.map_mul_left, f.map_mul_left]
      _ = AddHomGroup.twist ((f a₁ b₁ + f a₂ b₁) + (f a₁ b₂ + f a₂ b₂)) := by
          simp only [f.map_twist, ← AddHomGroup.map_add_twist]
  have hR : f (HomGroup.twist^[2] (a₁ * a₂)) (HomGroup.twist^[2] (b₁ * b₂)) =
      AddHomGroup.twist ((f a₁ b₁ + f a₁ b₂) + (f a₂ b₁ + f a₂ b₂)) := by
    calc f (HomGroup.twist^[2] (a₁ * a₂)) (HomGroup.twist^[2] (b₁ * b₂))
        = f (HomGroup.twist (HomGroup.twist a₁) * HomGroup.twist (HomGroup.twist a₂))
            (HomGroup.twist (HomGroup.twist (b₁ * b₂))) := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
            HomGroup.map_mul_twist]
      _ = f (HomGroup.twist (HomGroup.twist a₁)) (HomGroup.twist (b₁ * b₂)) +
            f (HomGroup.twist (HomGroup.twist a₂)) (HomGroup.twist (b₁ * b₂)) :=
          f.map_mul_left (HomGroup.twist (HomGroup.twist a₁))
            (HomGroup.twist (HomGroup.twist a₂)) (HomGroup.twist (b₁ * b₂))
      _ = (f (HomGroup.twist a₁) (HomGroup.twist b₁) +
              f (HomGroup.twist a₁) (HomGroup.twist b₂)) +
            (f (HomGroup.twist a₂) (HomGroup.twist b₁) +
              f (HomGroup.twist a₂) (HomGroup.twist b₂)) := by
          rw [HomGroup.map_mul_twist, f.map_mul_right, f.map_mul_right]
      _ = AddHomGroup.twist ((f a₁ b₁ + f a₁ b₂) + (f a₂ b₁ + f a₂ b₂)) := by
          simp only [f.map_twist, ← AddHomGroup.map_add_twist]
  exact (AddHomGroup.add_comm_of_interchange
    (AddHomGroup.twist_injective (hL.symm.trans hR))).symm

/-- Every pair of elements in the image of a Hom-bilinear map commutes (`main.tex:2243`). -/
theorem image_comm' (f : HomGroupBilinear A B C) (a₁ a₂ : A) (b₁ b₂ : B) :
    f a₁ b₁ + f a₂ b₂ = f a₂ b₂ + f a₁ b₁ :=
  f.image_comm a₁ a₂ b₂ b₁

end RegularTarget

section RegularAll

variable {A : Type u} {B : Type v} {C : Type w}
  [HomGroup A] [IsRegularHomGroup A]
  [HomGroup B] [IsRegularHomGroup B]
  [AddHomGroup C] [IsRegularAddHomGroup C]

/-- Corollary (`main.tex:2235`): `f a⁻¹ b = -(f a b)` for regular `A`, `B`, `C`. -/
@[simp]
theorem map_inv_left (f : HomGroupBilinear A B C) (a : A) (b : B) :
    f a⁻¹ b = -(f a b) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  let b₀ := (HomGroup.twistEquiv B).symm b
  have hb : HomGroup.twist b₀ = b := HomGroup.twist_twistEquiv_symm b
  rw [← hb, ← f.map_mul_left, HomGroup.mul_inv_self]
  exact f.map_one_left _

/-- Corollary (`main.tex:2235`): `f a b⁻¹ = -(f a b)` for regular `A`, `B`, `C`. -/
@[simp]
theorem map_inv_right (f : HomGroupBilinear A B C) (a : A) (b : B) :
    f a b⁻¹ = -(f a b) := by
  apply AddHomGroup.eq_neg_of_add_eq_zero
  let a₀ := (HomGroup.twistEquiv A).symm a
  have ha : HomGroup.twist a₀ = a := HomGroup.twist_twistEquiv_symm a
  rw [← ha, ← f.map_mul_right, HomGroup.mul_inv_self]
  exact f.map_one_right _

/-- Commutators in `A` lie in the left kernel of `f` (`\label{TT2}` on single commutators). -/
@[simp]
theorem map_commutator_left (f : HomGroupBilinear A B C) (a₁ a₂ : A) (b : B) :
    f (HomGroup.commutator a₁ a₂) b = 0 := by
  let b₂ := (HomGroup.twistEquiv B).symm^[2] b
  have hb₂ : HomGroup.twist (HomGroup.twist b₂) = b := by
    simp [b₂, Function.iterate_succ_apply']
  rw [HomGroup.commutator_def, ← hb₂, f.map_mul_left, f.map_mul_left, f.map_mul_left,
    f.map_inv_left, f.map_inv_left, ← AddHomGroup.add_neg_rev_eq,
    f.image_comm' a₂ a₁ b₂ b₂, AddHomGroup.neg_add_self]

/-- Commutators in `B` lie in the right kernel of `f` (`\label{TT2}` on single commutators). -/
@[simp]
theorem map_commutator_right (f : HomGroupBilinear A B C) (a : A) (b₁ b₂ : B) :
    f a (HomGroup.commutator b₁ b₂) = 0 := by
  let a₂ := (HomGroup.twistEquiv A).symm^[2] a
  have ha₂ : HomGroup.twist (HomGroup.twist a₂) = a := by
    simp [a₂, Function.iterate_succ_apply']
  rw [HomGroup.commutator_def, ← ha₂, f.map_mul_right, f.map_mul_right, f.map_mul_right,
    f.map_inv_right, f.map_inv_right, ← AddHomGroup.add_neg_rev_eq,
    f.image_comm' a₂ a₂ b₂ b₁, AddHomGroup.neg_add_self]

/-- The Hom-subgroup `{a : A | ∀ b : B, f a b = 0}` of `A`. -/
def leftAnnSubgroup (f : HomGroupBilinear A B C) : HomSubgroup A where
  carrier := {a : A | ∀ b : B, f a b = 0}
  one_mem' b := f.map_one_left b
  mul_mem' {a₁ a₂} ha₁ ha₂ b := by
    let b₀ := (HomGroup.twistEquiv B).symm b
    rw [← HomGroup.twist_twistEquiv_symm b, f.map_mul_left, ha₁ b₀, ha₂ b₀, AddHomGroup.add_zero_eq,
      AddHomGroup.map_zero_twist]
  inv_mem' {a} ha b := by rw [f.map_inv_left, ha b, AddHomGroup.neg_zero]

/-- The Hom-subgroup `{b : B | ∀ a : A, f a b = 0}` of `B`. -/
def rightAnnSubgroup (f : HomGroupBilinear A B C) : HomSubgroup B where
  carrier := {b : B | ∀ a : A, f a b = 0}
  one_mem' a := f.map_one_right a
  mul_mem' {b₁ b₂} hb₁ hb₂ a := by
    let a₀ := (HomGroup.twistEquiv A).symm a
    rw [← HomGroup.twist_twistEquiv_symm a, f.map_mul_right, hb₁ a₀, hb₂ a₀,
      AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
  inv_mem' {b} hb a := by rw [f.map_inv_right, hb a, AddHomGroup.neg_zero]

/-- Lemma `\label{TT2}` (1): `[A, A]` is contained in `{a : A | ∀ b, f a b = 0}` (and hence in
`{a : A | f a b = 0}` for every `b : B`). -/
theorem commutatorSubgroup_le_leftAnnSubgroup (f : HomGroupBilinear A B C) :
    HomGroup.commutatorSubgroup A ≤ f.leftAnnSubgroup := by
  rw [HomGroup.commutatorSubgroup_le_iff]
  intro a₁ a₂ b
  exact f.map_commutator_left a₁ a₂ b

/-- Lemma `\label{TT2}` (2): `[B, B]` is contained in `{b : B | ∀ a, f a b = 0}` (and hence in
`{b : B | f a b = 0}` for every `a : A`). -/
theorem commutatorSubgroup_le_rightAnnSubgroup (f : HomGroupBilinear A B C) :
    HomGroup.commutatorSubgroup B ≤ f.rightAnnSubgroup := by
  rw [HomGroup.commutatorSubgroup_le_iff]
  intro b₁ b₂ a
  exact f.map_commutator_right a b₁ b₂

theorem map_eq_zero_of_mem_commutatorSubgroup_left (f : HomGroupBilinear A B C) {a : A}
    (ha : a ∈ HomGroup.commutatorSubgroup A) (b : B) : f a b = 0 :=
  f.commutatorSubgroup_le_leftAnnSubgroup ha b

theorem map_eq_zero_of_mem_commutatorSubgroup_right (f : HomGroupBilinear A B C) (a : A) {b : B}
    (hb : b ∈ HomGroup.commutatorSubgroup B) : f a b = 0 :=
  f.commutatorSubgroup_le_rightAnnSubgroup hb a

theorem commutatorSubgroup_subset_ker_left (f : HomGroupBilinear A B C) (b : B) :
    (HomGroup.commutatorSubgroup A : Set A) ⊆ {a : A | f a b = 0} :=
  fun _ ha => f.map_eq_zero_of_mem_commutatorSubgroup_left ha b

theorem commutatorSubgroup_subset_ker_right (f : HomGroupBilinear A B C) (a : A) :
    (HomGroup.commutatorSubgroup B : Set B) ⊆ {b : B | f a b = 0} :=
  fun _ hb => f.map_eq_zero_of_mem_commutatorSubgroup_right a hb

end RegularAll

end HomGroupBilinear

end HomGroupBilinearDefs

/-! ### Section 5.2: Construction, Universal Property, and Uniqueness of `A ⊗ B` -/

section HomGroupTensorProductSection

namespace HomGroupTensorProduct

/-- Twist automorphism on `Additive (RegularCompatGroup (Abelianization G))`. -/
@[expose] noncomputable def compatAbTwistEquiv (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    Additive (RegularCompatGroup (Group.Abelianization G)) ≃ₗ[ℤ]
      Additive (RegularCompatGroup (Group.Abelianization G)) where
  toFun x := Additive.ofMul
    (RegularCompatGroup.twistMulEquiv (Group.Abelianization G) (Additive.toMul x))
  invFun x := Additive.ofMul
    ((RegularCompatGroup.twistMulEquiv (Group.Abelianization G)).symm (Additive.toMul x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [map_mul]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    let f : Additive (RegularCompatGroup (Group.Abelianization G)) →+
        Additive (RegularCompatGroup (Group.Abelianization G)) :=
      { toFun := fun z => Additive.ofMul
          (RegularCompatGroup.twistMulEquiv (Group.Abelianization G) (Additive.toMul z))
        map_zero' := by simp
        map_add' := fun a b => by simp [map_mul] }
    exact f.map_zsmul r x

@[simp]
theorem compatAbTwistEquiv_apply {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    (x : Additive (RegularCompatGroup (Group.Abelianization G))) :
    compatAbTwistEquiv G x =
      Additive.ofMul (RegularCompatGroup.twistMulEquiv (Group.Abelianization G) (Additive.toMul x))
        :=
  rfl

@[simp]
theorem compatAbTwistEquiv_symm_apply {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    (x : Additive (RegularCompatGroup (Group.Abelianization G))) :
    (compatAbTwistEquiv G).symm x =
      Additive.ofMul
        ((RegularCompatGroup.twistMulEquiv (Group.Abelianization G)).symm (Additive.toMul x)) := rfl

/-- Tensor-product twist automorphism `α_A^{ab} ⊗ α_B^{ab}`. -/
noncomputable def twistTensor (A : Type u) (B : Type v)
    [HomGroup A] [IsRegularHomGroup A] [HomGroup B] [IsRegularHomGroup B] :
    (Additive (RegularCompatGroup (Group.Abelianization A)) ⊗[ℤ]
        Additive (RegularCompatGroup (Group.Abelianization B))) ≃ₗ[ℤ]
      (Additive (RegularCompatGroup (Group.Abelianization A)) ⊗[ℤ]
        Additive (RegularCompatGroup (Group.Abelianization B))) :=
  TensorProduct.congr (compatAbTwistEquiv A) (compatAbTwistEquiv B)

theorem twistTensor_tmul {A : Type u} {B : Type v}
    [HomGroup A] [IsRegularHomGroup A] [HomGroup B] [IsRegularHomGroup B]
    (a : Additive (RegularCompatGroup (Group.Abelianization A)))
    (b : Additive (RegularCompatGroup (Group.Abelianization B))) :
    twistTensor A B (a ⊗ₜ[ℤ] b) = compatAbTwistEquiv A a ⊗ₜ[ℤ] compatAbTwistEquiv B b :=
  TensorProduct.congr_tmul _ _ a b

theorem twistTensor_symm_tmul {A : Type u} {B : Type v}
    [HomGroup A] [IsRegularHomGroup A] [HomGroup B] [IsRegularHomGroup B]
    (a : Additive (RegularCompatGroup (Group.Abelianization A)))
    (b : Additive (RegularCompatGroup (Group.Abelianization B))) :
    (twistTensor A B).symm (a ⊗ₜ[ℤ] b) =
      (compatAbTwistEquiv A).symm a ⊗ₜ[ℤ] (compatAbTwistEquiv B).symm b :=
  TensorProduct.congr_symm_tmul _ _ a b

end HomGroupTensorProduct

/-- The tensor product `A ⊗ B` of two regular Hom-groups `A` and `B`, realized on
`Additive (RegularCompatGroup (Abelianization A)) ⊗[ℤ]
Additive (RegularCompatGroup (Abelianization B))` twisted by `α_A^{ab} ⊗ α_B^{ab}`
(`main.tex:2287`). -/
@[ext]
structure HomGroupTensorProduct (A : Type u) (B : Type v)
    [HomGroup A] [IsRegularHomGroup A] [HomGroup B] [IsRegularHomGroup B] :
    Type (max u v) where
  /-- Underlying element of the twisted compatible `ℤ`-tensor product. -/
  val : Additive (RegularCompatGroup (Group.Abelianization A)) ⊗[ℤ]
    Additive (RegularCompatGroup (Group.Abelianization B))

namespace HomGroupTensorProduct

section Structure

variable {A : Type u} {B : Type v}
  [HomGroup A] [IsRegularHomGroup A] [HomGroup B] [IsRegularHomGroup B]

noncomputable instance : Add (HomGroupTensorProduct A B) :=
  ⟨fun x y => ⟨twistTensor A B (x.val + y.val)⟩⟩

noncomputable instance : Zero (HomGroupTensorProduct A B) := ⟨⟨0⟩⟩
noncomputable instance : Neg (HomGroupTensorProduct A B) := ⟨fun x => ⟨-x.val⟩⟩

theorem val_add (x y : HomGroupTensorProduct A B) :
    (x + y).val = twistTensor A B (x.val + y.val) := rfl

theorem val_zero : (0 : HomGroupTensorProduct A B).val = 0 := rfl
theorem val_neg (x : HomGroupTensorProduct A B) : (-x).val = -x.val := rfl

noncomputable instance : AddHomGroup (HomGroupTensorProduct A B) where
  twist x := ⟨twistTensor A B x.val⟩
  add_hom_assoc a b c := by ext; simp only [val_add, map_add, add_assoc]
  map_add a b := by ext; simp only [val_add, map_add]
  add_zero a := by ext; simp only [val_add, val_zero, add_zero]
  zero_add a := by ext; simp only [val_add, val_zero, zero_add]
  map_zero := by ext; exact map_zero (twistTensor A B)
  add_neg_rev a b := by
    ext; rw [val_neg, val_add, val_add, val_neg, val_neg, ← map_neg (twistTensor A B), neg_add_rev]
  exists_neg_index a := ⟨0, by ext; simp [val_add, val_neg, val_zero],
    by ext; simp [val_add, val_neg, val_zero]⟩

theorem val_twist (x : HomGroupTensorProduct A B) :
    (AddHomGroup.twist x).val = twistTensor A B x.val := rfl

noncomputable instance : IsAddCommHomGroup (HomGroupTensorProduct A B) where
  add_comm a b := by ext; simp [val_add, add_comm]

noncomputable instance : IsRegularAddHomGroup (HomGroupTensorProduct A B) where
  bijective_twist :=
    ⟨fun x y h => by ext; exact (twistTensor A B).injective (congrArg HomGroupTensorProduct.val h),
     fun y => let ⟨z, hz⟩ := (twistTensor A B).surjective y.val; ⟨⟨z⟩, by ext; exact hz⟩⟩

end Structure

/-- Canonical Hom-bilinear map `θ : A × B → A ⊗ B` (`main.tex:2290`). -/
noncomputable def tmap (A : Type u) (B : Type v)
    [HomGroup A] [IsRegularHomGroup A] [HomGroup B] [IsRegularHomGroup B] :
    HomGroupBilinear A B (HomGroupTensorProduct A B) where
  toFun a b :=
    ⟨Additive.ofMul
        (⟨Group.Abelianization.mk A a⟩ : RegularCompatGroup (Group.Abelianization A)) ⊗ₜ[ℤ]
      Additive.ofMul
        (⟨Group.Abelianization.mk B b⟩ : RegularCompatGroup (Group.Abelianization B))⟩
  map_mul_left' a₁ a₂ b := by
    ext
    rw [val_add, ← TensorProduct.add_tmul, twistTensor_tmul]
    refine congrArg₂ (· ⊗ₜ[ℤ] ·) ?_ ?_
    · simp only [compatAbTwistEquiv_apply, toMul_add, toMul_ofMul]
      apply congrArg Additive.ofMul; ext
      rw [RegularCompatGroup.val_twistMulEquiv, ← RegularCompatGroup.hom_mul_eq]
      exact ((Group.Abelianization.mk A).map_mul a₁ a₂).symm
    · simp only [compatAbTwistEquiv_apply, toMul_ofMul]
      apply congrArg Additive.ofMul; ext
      rw [RegularCompatGroup.val_twistMulEquiv]
      exact ((Group.Abelianization.mk B).map_twist b).symm
  map_mul_right' a b₁ b₂ := by
    ext
    rw [val_add, ← TensorProduct.tmul_add, twistTensor_tmul]
    refine congrArg₂ (· ⊗ₜ[ℤ] ·) ?_ ?_
    · simp only [compatAbTwistEquiv_apply, toMul_ofMul]
      apply congrArg Additive.ofMul; ext
      rw [RegularCompatGroup.val_twistMulEquiv]
      exact ((Group.Abelianization.mk A).map_twist a).symm
    · simp only [compatAbTwistEquiv_apply, toMul_add, toMul_ofMul]
      apply congrArg Additive.ofMul; ext
      rw [RegularCompatGroup.val_twistMulEquiv, ← RegularCompatGroup.hom_mul_eq]
      exact ((Group.Abelianization.mk B).map_mul b₁ b₂).symm
  map_twist' a b := by
    ext
    rw [val_twist, twistTensor_tmul]
    refine congrArg₂ (· ⊗ₜ[ℤ] ·) ?_ ?_
    · simp only [compatAbTwistEquiv_apply, toMul_ofMul]
      apply congrArg Additive.ofMul; ext
      rw [RegularCompatGroup.val_twistMulEquiv]
      exact ((Group.Abelianization.mk A).map_twist a).symm
    · simp only [compatAbTwistEquiv_apply, toMul_ofMul]
      apply congrArg Additive.ofMul; ext
      rw [RegularCompatGroup.val_twistMulEquiv]
      exact ((Group.Abelianization.mk B).map_twist b).symm

section UniversalProperty

variable {A : Type u} {B : Type v} {C : Type*}
  [HomGroup A] [IsRegularHomGroup A]
  [HomGroup B] [IsRegularHomGroup B]
  [AddHomGroup C]

section FactorThroughAb

variable [IsRegularAddHomGroup C]

private lemma map_eq_of_ab_mk_eq_left (f : HomGroupBilinear A B C)
    {a₁ a₂ : A} (h : Group.Abelianization.mk A a₁ = Group.Abelianization.mk A a₂) (b : B) :
    f a₁ b = f a₂ b := by
  have hm : a₁⁻¹ * a₂ ∈ HomGroup.commutatorSubgroup A := by
    change QuotientHomGroup.mk (HomGroup.commutatorSubgroup A) a₁ =
      QuotientHomGroup.mk (HomGroup.commutatorSubgroup A) a₂ at h
    exact QuotientHomGroup.mk_eq_mk_iff.mp h
  let k : A := (HomGroup.twistEquiv A).symm (a₁⁻¹ * a₂)
  have hk : k ∈ HomGroup.commutatorSubgroup A :=
    (HomGroup.commutatorSubgroup_isTwistSurjective A).twistEquiv_symm_mem hm
  have hmul : a₁ * k = HomGroup.twist a₂ := by
    have heq : (⟨a₁⟩ : RegularCompatGroup A) * ⟨k⟩ = ⟨a₂⟩ := by
      have hk' : (⟨k⟩ : RegularCompatGroup A) = (⟨a₁⟩ : RegularCompatGroup A)⁻¹ * ⟨a₂⟩ := by
        ext; rfl
      rw [hk', mul_inv_cancel_left]
    have h1 := RegularCompatGroup.hom_mul_eq (⟨a₁⟩ : RegularCompatGroup A) ⟨k⟩
    rw [heq] at h1
    exact h1
  apply AddHomGroup.twist_injective
  calc AddHomGroup.twist (f a₁ b) = f a₁ b + 0 := (AddHomGroup.add_zero_eq _).symm
    _ = f a₁ b + f k b := by rw [f.map_eq_zero_of_mem_commutatorSubgroup_left hk b]
    _ = f (a₁ * k) (HomGroup.twist b) := (f.map_mul_left a₁ k b).symm
    _ = f (HomGroup.twist a₂) (HomGroup.twist b) := by rw [hmul]
    _ = AddHomGroup.twist (f a₂ b) := f.map_twist a₂ b

private lemma map_eq_of_ab_mk_eq_right (f : HomGroupBilinear A B C)
    (a : A) {b₁ b₂ : B} (h : Group.Abelianization.mk B b₁ = Group.Abelianization.mk B b₂) :
    f a b₁ = f a b₂ := by
  have hm : b₁⁻¹ * b₂ ∈ HomGroup.commutatorSubgroup B := by
    change QuotientHomGroup.mk (HomGroup.commutatorSubgroup B) b₁ =
      QuotientHomGroup.mk (HomGroup.commutatorSubgroup B) b₂ at h
    exact QuotientHomGroup.mk_eq_mk_iff.mp h
  let k : B := (HomGroup.twistEquiv B).symm (b₁⁻¹ * b₂)
  have hk : k ∈ HomGroup.commutatorSubgroup B :=
    (HomGroup.commutatorSubgroup_isTwistSurjective B).twistEquiv_symm_mem hm
  have hmul : b₁ * k = HomGroup.twist b₂ := by
    have heq : (⟨b₁⟩ : RegularCompatGroup B) * ⟨k⟩ = ⟨b₂⟩ := by
      have hk' : (⟨k⟩ : RegularCompatGroup B) = (⟨b₁⟩ : RegularCompatGroup B)⁻¹ * ⟨b₂⟩ := by
        ext; rfl
      rw [hk', mul_inv_cancel_left]
    have h1 := RegularCompatGroup.hom_mul_eq (⟨b₁⟩ : RegularCompatGroup B) ⟨k⟩
    rw [heq] at h1
    exact h1
  apply AddHomGroup.twist_injective
  calc AddHomGroup.twist (f a b₁) = f a b₁ + 0 := (AddHomGroup.add_zero_eq _).symm
    _ = f a b₁ + f a k := by rw [f.map_eq_zero_of_mem_commutatorSubgroup_right a hk]
    _ = f (HomGroup.twist a) (b₁ * k) := (f.map_mul_right a b₁ k).symm
    _ = f (HomGroup.twist a) (HomGroup.twist b₂) := by rw [hmul]
    _ = AddHomGroup.twist (f a b₂) := f.map_twist a b₂

/-- Descend a Hom-bilinear map `f : A × B → C` (into any regular `C`) to `A^{ab} × B^{ab} → C`. -/
noncomputable def toAbBilin (f : HomGroupBilinear A B C) :
    HomGroupBilinear (Group.Abelianization A) (Group.Abelianization B) C where
  toFun p q :=
    f (Function.surjInv (Group.Abelianization.mk_surjective A) p)
      (Function.surjInv (Group.Abelianization.mk_surjective B) q)
  map_mul_left' p₁ p₂ q := by
    let sA := Function.surjInv (Group.Abelianization.mk_surjective A)
    let sB := Function.surjInv (Group.Abelianization.mk_surjective B)
    have hA : ∀ p, Group.Abelianization.mk A (sA p) = p :=
      Function.surjInv_eq (Group.Abelianization.mk_surjective A)
    have hB : ∀ q, Group.Abelianization.mk B (sB q) = q :=
      Function.surjInv_eq (Group.Abelianization.mk_surjective B)
    have hp : Group.Abelianization.mk A (sA (p₁ * p₂)) =
      Group.Abelianization.mk A (sA p₁ * sA p₂) := by
      rw [hA, (Group.Abelianization.mk A).map_mul, hA, hA]
    have hq : Group.Abelianization.mk B (sB (HomGroup.twist q)) =
        Group.Abelianization.mk B (HomGroup.twist (sB q)) := by
      rw [hB, (Group.Abelianization.mk B).map_twist, hB]
    rw [map_eq_of_ab_mk_eq_left f hp, map_eq_of_ab_mk_eq_right f _ hq, f.map_mul_left]
  map_mul_right' p q₁ q₂ := by
    let sA := Function.surjInv (Group.Abelianization.mk_surjective A)
    let sB := Function.surjInv (Group.Abelianization.mk_surjective B)
    have hA : ∀ p, Group.Abelianization.mk A (sA p) = p :=
      Function.surjInv_eq (Group.Abelianization.mk_surjective A)
    have hB : ∀ q, Group.Abelianization.mk B (sB q) = q :=
      Function.surjInv_eq (Group.Abelianization.mk_surjective B)
    have hp : Group.Abelianization.mk A (sA (HomGroup.twist p)) =
        Group.Abelianization.mk A (HomGroup.twist (sA p)) := by
      rw [hA, (Group.Abelianization.mk A).map_twist, hA]
    have hq : Group.Abelianization.mk B (sB (q₁ * q₂)) =
      Group.Abelianization.mk B (sB q₁ * sB q₂) := by
      rw [hB, (Group.Abelianization.mk B).map_mul, hB, hB]
    rw [map_eq_of_ab_mk_eq_left f hp, map_eq_of_ab_mk_eq_right f _ hq, f.map_mul_right]
  map_twist' p q := by
    let sA := Function.surjInv (Group.Abelianization.mk_surjective A)
    let sB := Function.surjInv (Group.Abelianization.mk_surjective B)
    have hA : ∀ p, Group.Abelianization.mk A (sA p) = p :=
      Function.surjInv_eq (Group.Abelianization.mk_surjective A)
    have hB : ∀ q, Group.Abelianization.mk B (sB q) = q :=
      Function.surjInv_eq (Group.Abelianization.mk_surjective B)
    have hp : Group.Abelianization.mk A (sA (HomGroup.twist p)) =
        Group.Abelianization.mk A (HomGroup.twist (sA p)) := by
      rw [hA, (Group.Abelianization.mk A).map_twist, hA]
    have hq : Group.Abelianization.mk B (sB (HomGroup.twist q)) =
        Group.Abelianization.mk B (HomGroup.twist (sB q)) := by
      rw [hB, (Group.Abelianization.mk B).map_twist, hB]
    rw [map_eq_of_ab_mk_eq_left f hp, map_eq_of_ab_mk_eq_right f _ hq, f.map_twist]

@[simp]
theorem toAbBilin_mk (f : HomGroupBilinear A B C) (a : A) (b : B) :
    toAbBilin f (Group.Abelianization.mk A a) (Group.Abelianization.mk B b) = f a b := by
  have ha : Group.Abelianization.mk A
      (Function.surjInv (Group.Abelianization.mk_surjective A) (Group.Abelianization.mk A a)) =
      Group.Abelianization.mk A a := Function.surjInv_eq (Group.Abelianization.mk_surjective A) _
  have hb : Group.Abelianization.mk B
      (Function.surjInv (Group.Abelianization.mk_surjective B) (Group.Abelianization.mk B b)) =
      Group.Abelianization.mk B b := Function.surjInv_eq (Group.Abelianization.mk_surjective B) _
  exact (map_eq_of_ab_mk_eq_left f ha _).trans (map_eq_of_ab_mk_eq_right f a hb)

private noncomputable def imageSubgroup (f : HomGroupBilinear A B C) :
    AddSubgroup (RegularCompatAddGroup C) :=
  AddSubgroup.closure (Set.range fun p : A × B => (⟨f p.1 p.2⟩ : RegularCompatAddGroup C))

omit [IsRegularHomGroup A] [IsRegularHomGroup B] in
private lemma imageSubgroup_comm (f : HomGroupBilinear A B C) :
    ∀ x y : imageSubgroup f, x + y = y + x := by
  have hgen : ∀ x ∈ imageSubgroup f, ∀ y ∈ imageSubgroup f, x + y = y + x := by
    have hleft : ∀ a : A, ∀ b : B, ∀ y ∈ imageSubgroup f,
        (⟨f a b⟩ : RegularCompatAddGroup C) + y = y + ⟨f a b⟩ := by
      intro a b y hy
      let H : AddSubgroup (RegularCompatAddGroup C) :=
        { carrier := {y : RegularCompatAddGroup C | (⟨f a b⟩ : RegularCompatAddGroup C) + y =
            y + ⟨f a b⟩}
          zero_mem' := by simp
          add_mem' := fun {u v} hu hv => by
            change _ + (u + v) = (u + v) + _
            rw [← add_assoc, hu, add_assoc, hv, ← add_assoc]
          neg_mem' := fun {u} hu => by
            change _ + -u = -u + _
            rw [eq_neg_add_iff_add_eq, ← add_assoc, ← hu, add_assoc, add_neg_cancel, add_zero] }
      have hle : imageSubgroup f ≤ H := by
        rw [imageSubgroup, AddSubgroup.closure_le]
        rintro _ ⟨⟨a', b'⟩, rfl⟩
        change (⟨f a b⟩ : RegularCompatAddGroup C) + ⟨f a' b'⟩ = ⟨f a' b'⟩ + ⟨f a b⟩
        ext
        apply AddHomGroup.twist_injective
        rw [← RegularCompatAddGroup.hom_add_eq, ← RegularCompatAddGroup.hom_add_eq]
        exact f.image_comm' a a' b b'
      exact hle hy
    intro x hx y hy
    let K : AddSubgroup (RegularCompatAddGroup C) :=
      { carrier := {x : RegularCompatAddGroup C | x + y = y + x}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv => by
          change (u + v) + y = y + (u + v)
          rw [add_assoc, hv, ← add_assoc, hu, add_assoc]
        neg_mem' := fun {u} hu => by
          change -u + y = y + -u
          rw [neg_add_eq_iff_eq_add, ← add_assoc, hu, add_assoc, add_neg_cancel, add_zero] }
    have hle : imageSubgroup f ≤ K := by
      rw [imageSubgroup, AddSubgroup.closure_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      change (⟨f a b⟩ : RegularCompatAddGroup C) + y = y + ⟨f a b⟩
      exact hleft a b y hy
    exact hle hx
  intro x y
  exact Subtype.ext (hgen x.1 x.2 y.1 y.2)

private lemma mem_imageSubgroup_toAb (f : HomGroupBilinear A B C)
    (p : Group.Abelianization A) (q : Group.Abelianization B) :
    (⟨toAbBilin f p q⟩ : RegularCompatAddGroup C) ∈ imageSubgroup f :=
  AddSubgroup.subset_closure ⟨⟨_, _⟩, rfl⟩

private structure BilinImage (f : HomGroupBilinear A B C) where
  val : imageSubgroup f

private noncomputable instance (f : HomGroupBilinear A B C) : AddCommGroup (BilinImage f) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  add_assoc x y z := congrArg BilinImage.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg BilinImage.mk (zero_add x.val)
  add_zero x := congrArg BilinImage.mk (add_zero x.val)
  neg_add_cancel x := congrArg BilinImage.mk (neg_add_cancel x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg BilinImage.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg BilinImage.mk (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg BilinImage.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg BilinImage.mk (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg BilinImage.mk (negSucc_zsmul x.val n)
  add_comm x y := congrArg BilinImage.mk (imageSubgroup_comm f x.val y.val)

private noncomputable def compatBihom (f : HomGroupBilinear A B C) :
    Additive (RegularCompatGroup (Group.Abelianization A)) →+
      Additive (RegularCompatGroup (Group.Abelianization B)) →+ BilinImage f where
  toFun a :=
    { toFun := fun b =>
        ⟨⟨⟨toAbBilin f (Additive.toMul a).val (Additive.toMul b).val⟩,
          mem_imageSubgroup_toAb f _ _⟩⟩
      map_zero' := congrArg BilinImage.mk <| Subtype.ext <| by
        ext; exact (toAbBilin f).map_one_right _
      map_add' := fun b₁ b₂ => congrArg BilinImage.mk <| Subtype.ext <| by
        ext; apply AddHomGroup.twist_injective
        change AddHomGroup.twist (toAbBilin f _ (Additive.toMul (b₁ + b₂)).val) =
          AddHomGroup.twist
            ((⟨toAbBilin f (Additive.toMul a).val (Additive.toMul b₁).val⟩ :
                RegularCompatAddGroup C) +
              ⟨toAbBilin f (Additive.toMul a).val (Additive.toMul b₂).val⟩).val
        rw [← RegularCompatAddGroup.hom_add_eq, ← (toAbBilin f).map_twist,
          toMul_add, RegularCompatGroup.val_mul_def,
          HomGroup.twist_twistEquiv_symm, (toAbBilin f).map_mul_right] }
  map_zero' := AddMonoidHom.ext fun _ => congrArg BilinImage.mk <| Subtype.ext <| by
    ext; exact (toAbBilin f).map_one_left _
  map_add' a₁ a₂ := AddMonoidHom.ext fun b => congrArg BilinImage.mk <| Subtype.ext <| by
    ext; apply AddHomGroup.twist_injective
    change AddHomGroup.twist (toAbBilin f (Additive.toMul (a₁ + a₂)).val _) =
      AddHomGroup.twist
        ((⟨toAbBilin f (Additive.toMul a₁).val (Additive.toMul b).val⟩ :
            RegularCompatAddGroup C) +
          ⟨toAbBilin f (Additive.toMul a₂).val (Additive.toMul b).val⟩).val
    rw [← RegularCompatAddGroup.hom_add_eq, ← (toAbBilin f).map_twist,
      toMul_add, RegularCompatGroup.val_mul_def,
      HomGroup.twist_twistEquiv_symm, (toAbBilin f).map_mul_left]

private noncomputable def bilinImageToCompat (f : HomGroupBilinear A B C) :
    BilinImage f →+ RegularCompatAddGroup C where
  toFun x := x.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def compatLiftMap (f : HomGroupBilinear A B C) :
    (Additive (RegularCompatGroup (Group.Abelianization A)) ⊗[ℤ]
        Additive (RegularCompatGroup (Group.Abelianization B))) →+ RegularCompatAddGroup C :=
  let φ := TensorProduct.liftAddHom (compatBihom f) fun (r : ℤ) m n => by
    have h1 : compatBihom f (r • m) n = r • compatBihom f m n := by
      rw [AddMonoidHom.map_zsmul]; rfl
    have h2 : compatBihom f m (r • n) = r • compatBihom f m n :=
      AddMonoidHom.map_zsmul (compatBihom f m) r n
    exact h1.trans h2.symm
  (bilinImageToCompat f).comp φ

private lemma compatLiftMap_tmul (f : HomGroupBilinear A B C)
    (a : Additive (RegularCompatGroup (Group.Abelianization A)))
    (b : Additive (RegularCompatGroup (Group.Abelianization B))) :
    compatLiftMap f (a ⊗ₜ[ℤ] b) = ⟨toAbBilin f (Additive.toMul a).val (Additive.toMul b).val⟩ :=
  congrArg (fun x : BilinImage f => x.val.1) (TensorProduct.liftAddHom_tmul _ _ a b)

private lemma compatLiftMap_twist (f : HomGroupBilinear A B C)
    (z : Additive (RegularCompatGroup (Group.Abelianization A)) ⊗[ℤ]
      Additive (RegularCompatGroup (Group.Abelianization B))) :
    compatLiftMap f (twistTensor A B z) =
      RegularCompatAddGroup.twistAddEquiv C (compatLiftMap f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [twistTensor_tmul, compatLiftMap_tmul, compatLiftMap_tmul]
    ext
    simp only [compatAbTwistEquiv_apply, toMul_ofMul, RegularCompatGroup.val_twistMulEquiv,
      RegularCompatAddGroup.val_twistAddEquiv]
    exact (toAbBilin f).map_twist _ _
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

/-- Universal property of `HomGroupTensorProduct A B`: every Hom-bilinear map `f : A × B → C`
into a (possibly non-commutative) regular additive Hom-group `C` descends to a canonical
Hom-group homomorphism `A ⊗ B →ₐₕ C`. -/
noncomputable def lift (f : HomGroupBilinear A B C) : HomGroupTensorProduct A B →ₐₕ C where
  toFun x := (compatLiftMap f x.val).val
  map_add' x y := by
    change (compatLiftMap f (x + y).val).val =
      (compatLiftMap f x.val).val + (compatLiftMap f y.val).val
    rw [val_add, compatLiftMap_twist, map_add]
    exact (RegularCompatAddGroup.hom_add_eq _ _).symm
  map_twist' x := by
    rw [val_twist, compatLiftMap_twist, RegularCompatAddGroup.val_twistAddEquiv]

@[simp]
theorem lift_tmap (f : HomGroupBilinear A B C) (a : A) (b : B) :
    lift f (tmap A B a b) = f a b := by
  change (compatLiftMap f (Additive.ofMul ⟨Group.Abelianization.mk A a⟩ ⊗ₜ[ℤ]
    Additive.ofMul ⟨Group.Abelianization.mk B b⟩)).val = f a b
  rw [compatLiftMap_tmul]
  exact toAbBilin_mk f a b

end FactorThroughAb

/-- Uniqueness of Hom-group homomorphisms out of `HomGroupTensorProduct A B` determined on
`tmap A B a b` (even for non-regular, non-commutative `C`). -/
theorem hom_ext {g h : HomGroupTensorProduct A B →ₐₕ C}
    (H : ∀ a b, g (tmap A B a b) = h (tmap A B a b)) : g = h := by
  ext x
  cases x with
  | mk z =>
    let invT := (twistTensor A B).symm
    suffices hiter : ∀ (w : Additive (RegularCompatGroup (Group.Abelianization A)) ⊗[ℤ]
        Additive (RegularCompatGroup (Group.Abelianization B))) (k : ℕ),
        g ⟨invT^[k] w⟩ = h ⟨invT^[k] w⟩ from hiter z 0
    intro w₀
    induction w₀ using TensorProduct.inductionOn with
    | tmul a b =>
      intro k
      have htm : invT^[k] (a ⊗ₜ[ℤ] b) =
          Additive.ofMul (⟨(HomGroup.twistEquiv (Group.Abelianization A)).symm^[k]
            (Additive.toMul a).val⟩ : RegularCompatGroup (Group.Abelianization A)) ⊗ₜ[ℤ]
          Additive.ofMul (⟨(HomGroup.twistEquiv (Group.Abelianization B)).symm^[k]
            (Additive.toMul b).val⟩ : RegularCompatGroup (Group.Abelianization B)) := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, show invT = (twistTensor A B).symm from rfl,
            twistTensor_symm_tmul]
          congr 1
          · rw [compatAbTwistEquiv_symm_apply]
            apply congrArg Additive.ofMul; ext
            simp [Function.iterate_succ_apply']
          · rw [compatAbTwistEquiv_symm_apply]
            apply congrArg Additive.ofMul; ext
            simp [Function.iterate_succ_apply']
      rw [htm]
      obtain ⟨a₀, ha₀⟩ := Group.Abelianization.mk_surjective A
        ((HomGroup.twistEquiv (Group.Abelianization A)).symm^[k] (Additive.toMul a).val)
      obtain ⟨b₀, hb₀⟩ := Group.Abelianization.mk_surjective B
        ((HomGroup.twistEquiv (Group.Abelianization B)).symm^[k] (Additive.toMul b).val)
      rw [← ha₀, ← hb₀]
      exact H a₀ b₀
    | add u v ihu ihv =>
      intro k
      have hiter_add : ∀ w₁ w₂, invT^[k] (w₁ + w₂) = invT^[k] w₁ + invT^[k] w₂ := by
        induction k with
        | zero => intros; rfl
        | succ k ih => intro w₁ w₂; simp only [Function.iterate_succ_apply', ih, map_add]
      have hadd : invT^[k] (u + v) = twistTensor A B (invT^[k + 1] u + invT^[k + 1] v) := by
        rw [hiter_add, map_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
          (twistTensor A B).apply_symm_apply, (twistTensor A B).apply_symm_apply]
      have hq : (⟨twistTensor A B (invT^[k + 1] u + invT^[k + 1] v)⟩ :
          HomGroupTensorProduct A B) = ⟨invT^[k + 1] u⟩ + ⟨invT^[k + 1] v⟩ := by
        ext; rfl
      rw [hadd, hq, g.map_add, h.map_add, ihu (k + 1), ihv (k + 1)]

/-- Universal property (`main.tex:2287`): existence and uniqueness of the lifted Hom-group
homomorphism `A ⊗ B →ₐₕ C` for any regular additive Hom-group `C`. -/
theorem existsUnique_lift [IsRegularAddHomGroup C] (f : HomGroupBilinear A B C) :
    ∃! g : HomGroupTensorProduct A B →ₐₕ C, ∀ a b, g (tmap A B a b) = f a b :=
  ⟨lift f, lift_tmap f, fun _ hg => hom_ext fun a b => by rw [hg, lift_tmap]⟩

/-- Equivalence `HomGroupBilinear A B C ≃ (HomGroupTensorProduct A B →ₐₕ C)` for regular `C`. -/
noncomputable def liftEquiv [IsRegularAddHomGroup C] :
    HomGroupBilinear A B C ≃ (HomGroupTensorProduct A B →ₐₕ C) where
  toFun := lift
  invFun g := (tmap A B).compAddHom g
  left_inv f := by ext a b; exact lift_tmap f a b
  right_inv g := hom_ext fun a b => lift_tmap ((tmap A B).compAddHom g) a b

/-- Uniqueness up to unique isomorphism given the universal maps into/out of `T`. -/
theorem unique_equiv_of_univ {T : Type*}
    [AddHomGroup T] [IsRegularAddHomGroup T]
    (τ : HomGroupBilinear A B T)
    (h_to : ∃ g : T →ₐₕ HomGroupTensorProduct A B, ∀ a b, g (τ a b) = tmap A B a b)
    (h_id : ∀ g : T →ₐₕ T, (∀ a b, g (τ a b) = τ a b) → g = AddHomGroupHom.id T) :
    ∃! e : HomGroupTensorProduct A B ≃ₐₕ T, ∀ a b, e (tmap A B a b) = τ a b := by
  obtain ⟨g, hg⟩ := h_to
  let f : HomGroupTensorProduct A B →ₐₕ T := lift τ
  have hgf : g.comp f = AddHomGroupHom.id (HomGroupTensorProduct A B) :=
    hom_ext fun a b => by simp [f, hg]
  have hfg : f.comp g = AddHomGroupHom.id T := h_id (f.comp g) fun a b => by simp [f, hg]
  let e : HomGroupTensorProduct A B ≃ₐₕ T :=
    ⟨f, g, fun x => DFunLike.congr_fun hgf x, fun y => DFunLike.congr_fun hfg y,
      f.map_add, f.map_twist⟩
  refine ⟨e, fun a b => lift_tmap τ a b, fun e' he' => ?_⟩
  apply AddHomGroupEquiv.ext
  exact fun x => DFunLike.congr_fun
    (hom_ext fun a b => by
      change e'.toAddHomGroupHom (tmap A B a b) = e.toAddHomGroupHom (tmap A B a b)
      exact (he' a b).trans (lift_tmap τ a b).symm) x

/-- Proposition (`main.tex:2296`): any regular realization `(T, τ)` satisfying the universal
property of Definition `2287` is uniquely isomorphic to `HomGroupTensorProduct A B` (and hence is
automatically abelian). -/
theorem unique_equiv {T : Type (max u v)}
    [AddHomGroup T] [IsRegularAddHomGroup T]
    (τ : HomGroupBilinear A B T)
    (hτ : ∀ (C : Type (max u v)) [AddHomGroup C] [IsRegularAddHomGroup C]
      (f : HomGroupBilinear A B C), ∃! g : T →ₐₕ C, ∀ a b, g (τ a b) = f a b) :
    ∃! e : HomGroupTensorProduct A B ≃ₐₕ T, ∀ a b, e (tmap A B a b) = τ a b := by
  obtain ⟨g, hg, _⟩ := hτ (HomGroupTensorProduct A B) (tmap A B)
  refine unique_equiv_of_univ τ ⟨g, hg⟩ fun φ hφ => ?_
  obtain ⟨_, _, hu⟩ := hτ T τ
  exact (hu φ hφ).trans (hu (AddHomGroupHom.id T) (fun _ _ => rfl)).symm

/-- Every realization `(T, τ)` satisfying the universal property of `A ⊗ B` is abelian. -/
theorem isAddCommHomGroup_of_universal {T : Type (max u v)}
    [AddHomGroup T] [IsRegularAddHomGroup T]
    (τ : HomGroupBilinear A B T)
    (hτ : ∀ (C : Type (max u v)) [AddHomGroup C] [IsRegularAddHomGroup C]
      (f : HomGroupBilinear A B C), ∃! g : T →ₐₕ C, ∀ a b, g (τ a b) = f a b) :
    IsAddCommHomGroup T := by
  obtain ⟨e, -, -⟩ := unique_equiv τ hτ
  refine ⟨fun x y => ?_⟩
  have h : x = e (e.symm x) ∧ y = e (e.symm y) := ⟨(e.apply_symm_apply x).symm,
    (e.apply_symm_apply y).symm⟩
  rw [h.1, h.2, ← e.map_add, ← e.map_add, AddHomGroup.add_comm_eq (e.symm x) (e.symm y)]

end UniversalProperty

section SymmetryAndErrata

variable (A : Type u) (B : Type v)
  [HomGroup A] [IsRegularHomGroup A] [HomGroup B] [IsRegularHomGroup B]

private noncomputable def swapToRight :
    HomGroupBilinear A B (HomGroupTensorProduct B A) where
  toFun a b := tmap B A b a
  map_mul_left' a₁ a₂ b := (tmap B A).map_mul_right b a₁ a₂
  map_mul_right' a b₁ b₂ := (tmap B A).map_mul_left b₁ b₂ a
  map_twist' a b := (tmap B A).map_twist b a

private lemma swapToRight_apply (a : A) (b : B) :
    swapToRight A B a b = tmap B A b a := rfl

/-- Lemma (`main.tex:2299`): symmetry isomorphism `A ⊗ B ≃ₐₕ B ⊗ A` via the universal property
diagram (`main.tex:2316–2325`). -/
noncomputable def symmEquiv :
    HomGroupTensorProduct A B ≃ₐₕ HomGroupTensorProduct B A :=
  let f' : HomGroupTensorProduct A B →ₐₕ HomGroupTensorProduct B A := lift (swapToRight A B)
  let g' : HomGroupTensorProduct B A →ₐₕ HomGroupTensorProduct A B := lift (swapToRight B A)
  have hgf : g'.comp f' = AddHomGroupHom.id (HomGroupTensorProduct A B) :=
    hom_ext fun a b => by simp [f', g', swapToRight_apply]
  have hfg : f'.comp g' = AddHomGroupHom.id (HomGroupTensorProduct B A) :=
    hom_ext fun b a => by simp [f', g', swapToRight_apply]
  ⟨f', g', fun x => DFunLike.congr_fun hgf x, fun y => DFunLike.congr_fun hfg y,
    f'.map_add, f'.map_twist⟩

@[simp]
theorem symmEquiv_tmap (a : A) (b : B) :
    symmEquiv A B (tmap A B a b) = tmap B A b a := by
  change lift (swapToRight A B) (tmap A B a b) = tmap B A b a
  exact lift_tmap (swapToRight A B) a b

@[simp]
theorem symmEquiv_symm_tmap (b : B) (a : A) :
    (symmEquiv A B).symm (tmap B A b a) = tmap A B a b := by
  apply EquivLike.injective (symmEquiv A B)
  simp

/-- Sharp repair 1 of Proposition (`main.tex:2329`): `HL(A, B; C) ≃ HL(A^{ab}, B^{ab}; C)`
for any regular additive Hom-group `C` (`main.tex:2332–2334`). -/
noncomputable def abelianizationBilinearEquiv {C : Type*} [AddHomGroup C] [IsRegularAddHomGroup C] :
    HomGroupBilinear A B C ≃ HomGroupBilinear (Group.Abelianization A)
      (Group.Abelianization B) C where
  toFun := toAbBilin
  invFun g := g.compHom (Group.Abelianization.mk A) (Group.Abelianization.mk B)
  left_inv f := by ext a b; exact toAbBilin_mk f a b
  right_inv g := by
    ext p q
    obtain ⟨a, rfl⟩ := Group.Abelianization.mk_surjective A p
    obtain ⟨b, rfl⟩ := Group.Abelianization.mk_surjective B q
    exact toAbBilin_mk (g.compHom (Group.Abelianization.mk A) (Group.Abelianization.mk B)) a b

/-- Sharp repair 2 of Proposition (`main.tex:2329`): `A ⊗ B ≃ₐₕ A^{ab} ⊗ B^{ab}`. -/
noncomputable def abelianizationEquiv :
    HomGroupTensorProduct A B ≃ₐₕ HomGroupTensorProduct (Group.Abelianization A)
      (Group.Abelianization B) :=
  let f : HomGroupTensorProduct A B →ₐₕ
      HomGroupTensorProduct (Group.Abelianization A) (Group.Abelianization B) :=
    lift ((tmap (Group.Abelianization A) (Group.Abelianization B)).compHom
      (Group.Abelianization.mk A) (Group.Abelianization.mk B))
  let g : HomGroupTensorProduct (Group.Abelianization A) (Group.Abelianization B) →ₐₕ
      HomGroupTensorProduct A B :=
    lift (toAbBilin (tmap A B))
  have hgf : g.comp f = AddHomGroupHom.id (HomGroupTensorProduct A B) :=
    hom_ext fun a b => by simp [f, g]
  have hfg : f.comp g =
      AddHomGroupHom.id (HomGroupTensorProduct (Group.Abelianization A) (Group.Abelianization B)) :=
    hom_ext fun p q => by
      obtain ⟨a, rfl⟩ := Group.Abelianization.mk_surjective A p
      obtain ⟨b, rfl⟩ := Group.Abelianization.mk_surjective B q
      simp [f, g]
  ⟨f, g, fun x => DFunLike.congr_fun hgf x, fun y => DFunLike.congr_fun hfg y,
    f.map_add, f.map_twist⟩

@[simp]
theorem abelianizationEquiv_tmap (a : A) (b : B) :
    abelianizationEquiv A B (tmap A B a b) =
      tmap (Group.Abelianization A) (Group.Abelianization B) (Group.Abelianization.mk A a)
        (Group.Abelianization.mk B b) :=
  lift_tmap ((tmap (Group.Abelianization A) (Group.Abelianization B)).compHom
    (Group.Abelianization.mk A) (Group.Abelianization.mk B)) a b

end SymmetryAndErrata

end HomGroupTensorProduct

section PropL2329Counterexample

private lemma subsingleton_zmod2_tensor_zmod3 :
    let A := TwistHomGroup (MonoidHom.id (Multiplicative (ZMod 2)))
    let B := TwistHomGroup (MonoidHom.id (Multiplicative (ZMod 3)))
    let _ : IsRegularHomGroup A := TwistHomGroup.isRegular_iff.mpr bijective_id
    let _ : IsRegularHomGroup B := TwistHomGroup.isRegular_iff.mpr bijective_id
    Subsingleton (HomGroupTensorProduct A B) := by
  intro A B _ _
  let φ := HomGroupTensorProduct.tmap A B
  have h2 : ∀ (a : A) (b : B), φ a b + φ a b = 0 := fun a b => by
    have hmul : (a * a : A) = 1 := by
      ext; apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd a.val + Multiplicative.toAdd a.val = 0
      generalize Multiplicative.toAdd a.val = x; revert x; decide
    have h1 : φ (a * a) (HomGroup.twist b) = φ a b + φ a b := φ.map_mul_left a a b
    rw [hmul, φ.map_one_left] at h1
    exact h1.symm
  have h3 : ∀ (a : A) (b : B), φ a b + (φ a b + φ a b) = 0 := fun a b => by
    have hmul : ((b * b) * b : B) = 1 := by
      ext; apply Multiplicative.toAdd.injective
      change (Multiplicative.toAdd b.val + Multiplicative.toAdd b.val) +
        Multiplicative.toAdd b.val = 0
      generalize Multiplicative.toAdd b.val = x; revert x; decide
    have htw : HomGroup.twist (a : A) = a := by ext; rfl
    have htwb : HomGroup.twist (b : B) = b := by ext; rfl
    have hbb : φ a (b * b) = φ a b + φ a b := by
      simpa [htw] using φ.map_mul_right a b b
    have h3' : φ a ((b * b) * b) = φ a (b * b) + φ a b := by
      simpa [htw] using φ.map_mul_right a (b * b) b
    rw [hmul, φ.map_one_right, hbb] at h3'
    calc φ a b + (φ a b + φ a b) = (φ a b + φ a b) + φ a b := by
          rw [AddHomGroup.add_comm_eq]
      _ = 0 := h3'.symm
  have hzero : ∀ (a : A) (b : B), φ a b = 0 := fun a b => by
    have h := h3 a b
    rw [h2 a b, AddHomGroup.add_zero_eq] at h
    have htw : AddHomGroup.twist (φ a b) = φ a b := by
      rw [← φ.map_twist]; rfl
    rwa [htw] at h
  have hid_eq : AddHomGroupHom.id (HomGroupTensorProduct A B) = 0 :=
    HomGroupTensorProduct.hom_ext fun a b => by
      change φ a b = 0
      exact hzero a b
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := DFunLike.congr_fun hid_eq x
  have hy : y = 0 := DFunLike.congr_fun hid_eq y
  exact hx.trans hy.symm

/-- Counterexample to Proposition (`main.tex:2329–2334`): on the finite regular abelian
Hom-groups `A = (ZMod 2)_{id}` and `B = (ZMod 3)_{id}`, every universal tensor product `(T, τ)` is a
subsingleton (`card = 1`), whereas `A^{ab} × B^{ab}` is nontrivial (`card = 6`), so there is not
even a bijection `T ≃ A^{ab} × B^{ab}`. -/
theorem propL2329_counterexample :
    let A := TwistHomGroup (MonoidHom.id (Multiplicative (ZMod 2)))
    let B := TwistHomGroup (MonoidHom.id (Multiplicative (ZMod 3)))
    let _ : IsRegularHomGroup A := TwistHomGroup.isRegular_iff.mpr bijective_id
    let _ : IsRegularHomGroup B := TwistHomGroup.isRegular_iff.mpr bijective_id
    (∀ (T : Type) [AddHomGroup T] [IsRegularAddHomGroup T] (τ : HomGroupBilinear A B T),
      (∀ (C : Type) [AddHomGroup C] [IsRegularAddHomGroup C] (f : HomGroupBilinear A B C),
        ∃! g : T →ₐₕ C, ∀ a b, g (τ a b) = f a b) →
      Subsingleton T ∧ ¬ Nonempty (T ≃ Group.Abelianization A × Group.Abelianization B)) := by
  intro A B _ _ T _ _ τ hτ
  have hsub : Subsingleton (HomGroupTensorProduct A B) := subsingleton_zmod2_tensor_zmod3
  obtain ⟨e, -, -⟩ := HomGroupTensorProduct.unique_equiv τ hτ
  have hsubT : Subsingleton T :=
    ⟨fun x y => EquivLike.injective e.symm (hsub.elim _ _)⟩
  have hnt : Nontrivial (Group.Abelianization A × Group.Abelianization B) := by
    let x₀ : A := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩
    have hcommA : HomGroup.commutatorSubgroup A = ⊥ :=
      HomGroup.isCommHomGroup_iff_commutatorSubgroup_eq_bot.mp inferInstance
    have hne : Group.Abelianization.mk A x₀ ≠ 1 := by
      intro h
      have hm : x₀ ∈ HomGroup.commutatorSubgroup A := Group.Abelianization.mk_eq_one_iff.mp h
      rw [hcommA, HomSubgroup.mem_bot] at hm
      have hv := congrArg (fun u : A => Multiplicative.toAdd u.val) hm
      revert hv; decide
    exact ⟨⟨(Group.Abelianization.mk A x₀, 1), (1, 1), fun h => hne (congrArg Prod.fst h)⟩⟩
  refine ⟨hsubT, ?_⟩
  rintro ⟨φ⟩
  obtain ⟨p, q, hpq⟩ := hnt.exists_pair_ne
  exact hpq (φ.symm.injective (hsubT.elim _ _))

end PropL2329Counterexample

end HomGroupTensorProductSection

end Papers.arxiv_2101_03333

end
