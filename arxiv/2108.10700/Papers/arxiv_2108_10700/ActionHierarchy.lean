module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wieser, "Scalar actions in Lean's
   mathlib", arXiv:2108.10700 (v1), https://arxiv.org/abs/2108.10700. Original paper copyright (c)
   2021 by the paper's authors ("Copyright (c) by the paper's authors. Use permitted under
   Creative Commons License Attribution 4.0 International (CC BY 4.0)."), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Matrix.Basis

/-!
# Scalar Action Typeclass Hierarchy and Elementary Actions

This module formalizes, under standard Lean axioms, the typeclass mechanism, the scalar-action
and multiplicative typeclass hierarchies, and the elementary left-multiplication and repeated
addition/subtraction scalar actions from Sections 1 and 2 of Eric Wieser, *Scalar actions in
Lean's mathlib* (`arXiv:2108.10700v1`).

## Main declarations

### Typeclass consumption and instance chaining
* `Papers.arxiv_2108_10700.mul_assoc₂`: four-fold reassociation `a * (b * (c * d)) =
  ((a * b) * c) * d` in an arbitrary `Semigroup`.
* `Papers.arxiv_2108_10700.Opposite`: wrapper carrier equipping any type with reversed
  multiplication `(a * b).x = b.x * a.x`, together with `Mul`, `One`, `Semigroup`, and `Monoid`
  instances, projection lemmas `Opposite.mul_def`, `Opposite.mul_x`, `Opposite.one_def`,
  `Opposite.one_x`, `Opposite.pow_x`, and the bundled multiplicative equivalence
  `Opposite.mulEquivMulOpposite` (`Opposite.mulEquivMulOpposite_def`,
  `Opposite.mulEquivMulOpposite_apply`, `Opposite.mulEquivMulOpposite_symm_apply`).
* `Papers.arxiv_2108_10700.exists_perm_opposite_mul_ne` and
  `Papers.arxiv_2108_10700.exists_matrix_opposite_mul_ne`: concrete non-commutative witnesses in
  `Equiv.Perm (Fin 3)` and `Matrix (Fin 2) (Fin 2) ℤ` where multiplication in `Opposite` strictly
  differs from multiplication in the base monoid.

### Scalar-action hierarchy, left-multiplication actions, and strict separations
* Internal hierarchy diamond and projection compatibility theorems:
  `Papers.arxiv_2108_10700.mulActionWithZero_toSMulWithZero_toSMul_eq`,
  `Papers.arxiv_2108_10700.module_toMulActionWithZero_toMulAction_eq`,
  `Papers.arxiv_2108_10700.algebra_toModule_toSMul_eq`,
  `Papers.arxiv_2108_10700.mulSemiringAction_toDistribMulAction_laws`,
  `Papers.arxiv_2108_10700.monoidWithZero_toMulZeroClass_toMul_eq_toMonoid_toMul`, and
  `Papers.arxiv_2108_10700.commSemiring_toSemiring_toMonoidWithZero_toMul_eq`.
* Definitional (`rfl`) commutation of every left-multiplication square:
  `Papers.arxiv_2108_10700.leftMul_smulWithZero_toSMul_eq`,
  `Papers.arxiv_2108_10700.leftMul_mulAction_toSMul_eq`,
  `Papers.arxiv_2108_10700.leftMul_mulActionWithZero_toMulAction_eq`,
  `Papers.arxiv_2108_10700.leftMul_mulActionWithZero_toSMulWithZero_eq`,
  `Papers.arxiv_2108_10700.leftMul_module_toDistribMulAction_toMulAction_eq`,
  `Papers.arxiv_2108_10700.leftMul_module_toMulActionWithZero_eq`,
  `Papers.arxiv_2108_10700.leftMul_algebraId_toModule_eq`,
  `Papers.arxiv_2108_10700.leftMul_algebraId_toSMul_eq`, and pointwise compatibility
  `Papers.arxiv_2108_10700.leftMul_hierarchy_smul_eq_mul`.
* Strictness of the scalar-action hierarchy implications:
  `Papers.arxiv_2108_10700.exists_smul_not_one_smul_and_not_zero_smul`,
  `Papers.arxiv_2108_10700.exists_mulAction_not_distrib_add`,
  `Papers.arxiv_2108_10700.exists_smulWithZero_not_mul_smul`,
  `Papers.arxiv_2108_10700.exists_distribMulAction_not_smul_mul`, and
  `Papers.arxiv_2108_10700.exists_semiring_self_module_not_central`.

### Repeated addition and subtraction (`ℕ`- and `ℤ`-actions and algebras)
* `Papers.arxiv_2108_10700.recNatSMul` (`recNatSMul_zero`, `recNatSMul_succ`, `recNatSMul_one`,
  `recNatSMul_add`), `Papers.arxiv_2108_10700.nsmul_eq_recNatSMul`, and uniqueness
  `Papers.arxiv_2108_10700.module_nat_smul_eq_recNatSMul`.
* Integer action characterizations `Papers.arxiv_2108_10700.zsmul_ofNat_eq_recNatSMul`,
  `Papers.arxiv_2108_10700.zsmul_negSucc_eq_neg_recNatSMul`,
  `Papers.arxiv_2108_10700.zsmul_sub_one_eq`, `Papers.arxiv_2108_10700.zsmul_sub_eq`,
  `Papers.arxiv_2108_10700.zsmul_natCast_sub_natCast_eq_recNatSMul_sub`, and uniqueness
  `Papers.arxiv_2108_10700.module_int_smul_eq_zsmul`.
* Promotion to `Algebra ℕ α` and `Algebra ℤ α`:
  `Papers.arxiv_2108_10700.natAlgebra_toModule_eq`,
  `Papers.arxiv_2108_10700.natAlgebra_smul_eq_nsmul_and_cast_mul`,
  `Papers.arxiv_2108_10700.intAlgebra_toModule_eq`, and
  `Papers.arxiv_2108_10700.intAlgebra_smul_eq_zsmul_and_cast_mul`.

## Source correspondence

* `arXiv:2108.10700v1`, Section 1.1 (Typeclasses): `mul_assoc₂`, `Opposite`,
  `Semigroup (Opposite T)`, `Monoid (Opposite T)`, `Opposite.mulEquivMulOpposite`,
  `exists_perm_opposite_mul_ne`, and `exists_matrix_opposite_mul_ne`.
* `arXiv:2108.10700v1`, Section 1.2 (The `has_scalar` typeclass), Figure 1
  (Hierarchy of scalar action typeclasses), Section 2 (Elementary actions), and Section 2.1
  (Left multiplication): internal diamond equalities across all 9 scalar-action edges and 6
  multiplicative edges, definitional commutation across all 6 left-multiplication action edges, and
  the 5 strict separation theorems.
* `arXiv:2108.10700v1`, Section 2.2 (Repeated addition and subtraction): `recNatSMul`,
  `nsmul_eq_recNatSMul`, `zsmul_ofNat_eq_recNatSMul`, `zsmul_negSucc_eq_neg_recNatSMul`,
  `zsmul_sub_eq`, `natAlgebra_smul_eq_nsmul_and_cast_mul`, and
  `intAlgebra_smul_eq_zsmul_and_cast_mul`.
-/

public section

namespace Papers.arxiv_2108_10700

/-! ### Typeclass consumption and instance chaining -/

/-- Four-fold associativity in a semigroup, reassociating `a * (b * (c * d))` to the fully
left-associated product `((a * b) * c) * d`. -/
theorem mul_assoc₂ {G : Type*} [Semigroup G] (a b c d : G) :
    a * (b * (c * d)) = ((a * b) * c) * d := by
  rw [← mul_assoc, ← mul_assoc]

/-- One-field wrapper carrier equipping a type `α` with the opposite multiplication
`(a * b).x = b.x * a.x`. -/
@[ext]
structure Opposite (α : Type*) where
  /-- The underlying element of `α` wrapped in `Opposite α`. -/
  x : α

namespace Opposite

/-- Reversed multiplication on `Opposite T`, multiplying the underlying elements in opposite
order. -/
instance {T : Type*} [Mul T] : Mul (Opposite T) where
  mul a b := ⟨b.x * a.x⟩

/-- Definitional unfolding of multiplication on `Opposite T`. -/
theorem mul_def {T : Type*} [Mul T] (a b : Opposite T) :
    a * b = ⟨b.x * a.x⟩ :=
  rfl

/-- Underlying element of a product in `Opposite T`. -/
@[simp, grind =]
theorem mul_x {T : Type*} [Mul T] (a b : Opposite T) :
    (a * b).x = b.x * a.x :=
  rfl

/-- Multiplicative identity on `Opposite T`, inherited from `T`. -/
instance {T : Type*} [One T] : One (Opposite T) where
  one := ⟨1⟩

/-- Definitional unfolding of the multiplicative identity on `Opposite T`. -/
theorem one_def {T : Type*} [One T] :
    (1 : Opposite T) = ⟨1⟩ :=
  rfl

/-- Underlying element of `1` in `Opposite T`. -/
@[simp, grind =]
theorem one_x {T : Type*} [One T] :
    (1 : Opposite T).x = 1 :=
  rfl

/-- Chained semigroup instance on `Opposite T`: reversed multiplication remains associative
because `(c * b) * a = c * (b * a)` in `T`. -/
instance {T : Type*} [Semigroup T] : Semigroup (Opposite T) where
  mul_assoc a b c := Opposite.ext (mul_assoc c.x b.x a.x).symm

/-- Chained monoid instance on `Opposite T` extending the reversed semigroup structure with the
two-sided identity `⟨1⟩`. -/
instance {T : Type*} [Monoid T] : Monoid (Opposite T) where
  one_mul a := Opposite.ext (mul_one a.x)
  mul_one a := Opposite.ext (one_mul a.x)

/-- Natural-number powers in `Opposite T` agree on underlying elements with powers in `T`, since a
single element commutes with its own powers. -/
@[simp, grind =]
theorem pow_x {T : Type*} [Monoid T] (a : Opposite T) (n : ℕ) :
    (a ^ n).x = a.x ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [pow_succ, mul_x, ih, pow_succ']

/-- Canonical multiplicative equivalence identifying `Opposite T` with Mathlib's multiplicative
opposite `Tᵐᵒᵖ`. -/
@[expose]
def mulEquivMulOpposite {T : Type*} [Mul T] : Opposite T ≃* Tᵐᵒᵖ where
  toFun a := MulOpposite.op a.x
  invFun a := ⟨MulOpposite.unop a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional constructor characterization of `Opposite.mulEquivMulOpposite`. -/
theorem mulEquivMulOpposite_def {T : Type*} [Mul T] :
    (mulEquivMulOpposite (T := T) : Opposite T ≃* Tᵐᵒᵖ) =
      { toFun := fun a => MulOpposite.op a.x
        invFun := fun a => ⟨MulOpposite.unop a⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl } :=
  rfl

/-- Forward evaluation of `Opposite.mulEquivMulOpposite`. -/
@[simp, grind =]
theorem mulEquivMulOpposite_apply {T : Type*} [Mul T] (a : Opposite T) :
    mulEquivMulOpposite a = MulOpposite.op a.x :=
  rfl

/-- Inverse evaluation of `Opposite.mulEquivMulOpposite`. -/
@[simp, grind =]
theorem mulEquivMulOpposite_symm_apply {T : Type*} [Mul T] (a : Tᵐᵒᵖ) :
    mulEquivMulOpposite.symm a = ⟨MulOpposite.unop a⟩ :=
  rfl

end Opposite

/-- Concrete non-commutativity witness in the symmetric group `Equiv.Perm (Fin 3)` showing that
multiplication in `Opposite (Equiv.Perm (Fin 3))` strictly differs from multiplication in
`Equiv.Perm (Fin 3)`. -/
theorem exists_perm_opposite_mul_ne :
    ∃ a b : Equiv.Perm (Fin 3),
      (Opposite.mk a * Opposite.mk b).x ≠ (Opposite.mk a).x * (Opposite.mk b).x := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨a, b, ?_⟩
  intro h
  have h0 : (b * a) 0 = (a * b) 0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert h0
  decide

/-- Elementary `2 × 2` integer matrix witnesses `E₀₁` and `E₁₀` do not commute. -/
private theorem single_01_mul_single_10_ne :
    (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) *
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)) ≠
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) *
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp at h00

/-- Concrete non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℤ` showing that multiplication in
`Opposite (Matrix (Fin 2) (Fin 2) ℤ)` strictly differs from ordinary matrix multiplication. -/
theorem exists_matrix_opposite_mul_ne :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℤ,
      (Opposite.mk a * Opposite.mk b).x ≠ (Opposite.mk a).x * (Opposite.mk b).x :=
  ⟨Matrix.single (0 : Fin 2) (1 : Fin 2) 1, Matrix.single (1 : Fin 2) (0 : Fin 2) 1,
    single_01_mul_single_10_ne⟩

/-! ### Scalar-action and multiplicative typeclass hierarchies -/

/-- In the scalar-action hierarchy, forgetting from `MulActionWithZero M α` to `SMul M α` through
`MulAction M α` is definitionally equal to forgetting through `SMulWithZero M α`. -/
theorem mulActionWithZero_toSMulWithZero_toSMul_eq (M α : Type*) [MonoidWithZero M] [Zero α]
    [MulActionWithZero M α] :
    ((MulActionWithZero.toSMulWithZero M α).toSMul : SMul M α) =
      MulActionWithZero.toMulAction.toSMul :=
  rfl

/-- In the scalar-action hierarchy, forgetting from `Module R A` to `MulAction R A` through
`MulActionWithZero R A` is definitionally equal to forgetting through `DistribMulAction R A`. -/
theorem module_toMulActionWithZero_toMulAction_eq (R A : Type*) [Semiring R] [AddCommMonoid A]
    [Module R A] :
    ((Module.toMulActionWithZero (R := R) (M := A)).toMulAction : MulAction R A) =
      Module.toDistribMulAction.toMulAction :=
  rfl

/-- In the scalar-action hierarchy, the `SMul R A` projection induced from `Algebra R A` via
`Algebra.toModule`, `Module.toDistribMulAction`, and `DistribMulAction.toMulAction` is
definitionally equal to `Algebra.toSMul`. -/
theorem algebra_toModule_toSMul_eq (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    ((Algebra.toModule (R := R) (A := A)).toDistribMulAction.toMulAction.toSMul : SMul R A) =
      Algebra.toSMul :=
  rfl

/-- Extending `DistribMulAction M R` to `MulSemiringAction M R` preserves the underlying
`DistribMulAction` definitionally while adding multiplicative distributivity and unitality. -/
theorem mulSemiringAction_toDistribMulAction_laws {M R : Type*} [Monoid M] [Semiring R]
    [MulSemiringAction M R] (g : M) (x y : R) :
    ((MulSemiringAction.toDistribMulAction (M := M) (R := R)).toMulAction.toSMul : SMul M R) =
        (inferInstance : SMul M R) ∧
      g • (x + y) = g • x + g • y ∧
      g • (x * y) = g • x * g • y ∧
      g • (1 : R) = 1 :=
  ⟨rfl, smul_add g x y, smul_mul' g x y, smul_one g⟩

/-- In the multiplicative hierarchy, forgetting from `MonoidWithZero M₀` to `Mul M₀` through
`MulZeroClass M₀` is definitionally equal to forgetting through `Monoid M₀`. -/
theorem monoidWithZero_toMulZeroClass_toMul_eq_toMonoid_toMul (M₀ : Type*)
    [MonoidWithZero M₀] :
    (MonoidWithZero.toMulZeroOneClass.toMulZeroClass.toMul : Mul M₀) =
      MonoidWithZero.toMonoid.toMul :=
  rfl

/-- Across the top chain of the multiplicative hierarchy, forgetting `CommSemiring R` through
`Semiring R` and `MonoidWithZero R` down to `Mul R` agrees definitionally along both lower branches
(`MulZeroClass` and `Monoid`). -/
theorem commSemiring_toSemiring_toMonoidWithZero_toMul_eq (R : Type*) [CommSemiring R] :
    (CommSemiring.toSemiring.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toMul : Mul R) =
      CommSemiring.toSemiring.toMonoidWithZero.toMonoid.toMul :=
  rfl

/-! ### Left-multiplication scalar actions and definitional square commutation -/

/-- Definitional commutation of the bottom-left square (`MulZeroClass` to `Mul` and `SMulWithZero`
to `SMul`): the `SMul` underlying `MulZeroClass.toSMulWithZero` is definitionally `instSMulOfMul`.
-/
theorem leftMul_smulWithZero_toSMul_eq (M₀ : Type*) [MulZeroClass M₀] :
    ((MulZeroClass.toSMulWithZero M₀).toSMul : SMul M₀ M₀) = instSMulOfMul :=
  rfl

/-- Definitional commutation of the bottom-right square (`Monoid` to `Mul` and `MulAction` to
`SMul`): the `SMul` underlying `Monoid.toMulAction` is definitionally `instSMulOfMul`. -/
theorem leftMul_mulAction_toSMul_eq (M : Type*) [Monoid M] :
    ((Monoid.toMulAction M).toSMul : SMul M M) = instSMulOfMul :=
  rfl

/-- Definitional commutation of the `MonoidWithZero`–`Monoid` left-multiplication square:
forgetting `MonoidWithZero.toMulActionWithZero` to `MulAction` yields `Monoid.toMulAction` by
`rfl`. -/
theorem leftMul_mulActionWithZero_toMulAction_eq (M₀ : Type*) [MonoidWithZero M₀] :
    ((MonoidWithZero.toMulActionWithZero M₀).toMulAction : MulAction M₀ M₀) =
      Monoid.toMulAction M₀ :=
  rfl

/-- Definitional commutation of the `MonoidWithZero`–`MulZeroClass` left-multiplication square:
forgetting `MonoidWithZero.toMulActionWithZero` to `SMulWithZero` yields
`MulZeroClass.toSMulWithZero` by `rfl`. -/
theorem leftMul_mulActionWithZero_toSMulWithZero_eq (M₀ : Type*) [MonoidWithZero M₀] :
    (@MulActionWithZero.toSMulWithZero M₀ M₀ _ _
        (MonoidWithZero.toMulActionWithZero M₀) : SMulWithZero M₀ M₀) =
      MulZeroClass.toSMulWithZero M₀ :=
  rfl

/-- Definitional commutation of the `Semiring`–`Monoid` left-multiplication path: forgetting
`Semiring.toModule` through `DistribMulAction` to `MulAction` yields `Monoid.toMulAction` by
`rfl`. -/
theorem leftMul_module_toDistribMulAction_toMulAction_eq (R : Type*) [Semiring R] :
    ((Semiring.toModule (R := R)).toDistribMulAction.toMulAction : MulAction R R) =
      Monoid.toMulAction R :=
  rfl

/-- Definitional commutation of the `Semiring`–`MonoidWithZero` left-multiplication square:
forgetting `Semiring.toModule` to `MulActionWithZero` yields `MonoidWithZero.toMulActionWithZero`
by `rfl`. -/
theorem leftMul_module_toMulActionWithZero_eq (R : Type*) [Semiring R] :
    (@Module.toMulActionWithZero R R _ _ Semiring.toModule : MulActionWithZero R R) =
      MonoidWithZero.toMulActionWithZero R :=
  rfl

/-- Definitional commutation of the top `CommSemiring`–`Semiring` left-multiplication square:
forgetting `Algebra.id R` via `Algebra.toModule` yields `Semiring.toModule` by `rfl`. -/
theorem leftMul_algebraId_toModule_eq (R : Type*) [CommSemiring R] :
    (@Algebra.toModule R R _ _ (Algebra.id R) : Module R R) = Semiring.toModule :=
  rfl

/-- Full vertical composite commutation from `CommSemiring R` down to `SMul R R`: forgetting
`Algebra.id R` through `Module`, `DistribMulAction`, and `MulAction` recovers `instSMulOfMul`
definitionally. -/
theorem leftMul_algebraId_toSMul_eq (R : Type*) [CommSemiring R] :
    ((@Algebra.toModule R R _ _ (Algebra.id R)).toDistribMulAction.toMulAction.toSMul :
        SMul R R) = instSMulOfMul :=
  rfl

/-- Pointwise left-multiplication agreement `a • b = a * b` across all six left-multiplication
instances (`instSMulOfMul`, `MulZeroClass.toSMulWithZero`, `Monoid.toMulAction`,
`MonoidWithZero.toMulActionWithZero`, `Semiring.toModule`, and `Algebra.id`). -/
theorem leftMul_hierarchy_smul_eq_mul {R : Type*} [CommSemiring R] (a b : R) :
    @SMul.smul R R instSMulOfMul a b = a * b ∧
      @SMul.smul R R (MulZeroClass.toSMulWithZero R).toSMul a b = a * b ∧
      @SMul.smul R R (Monoid.toMulAction R).toSMul a b = a * b ∧
      @SMul.smul R R (MonoidWithZero.toMulActionWithZero R).toSMul a b = a * b ∧
      @SMul.smul R R (Semiring.toModule (R := R)).toSMul a b = a * b ∧
      @SMul.smul R R (Algebra.id R).toSMul a b = a * b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Strictness of the scalar-action typeclass hierarchy -/

/-- Strict separation of `SMul` from both `MulAction` and `SMulWithZero`: there exists a concrete
`SMul ℕ ℕ` (namely the constant operation `(r, a) ↦ 1`) that fails both `1 • a = a` and
`0 • a = 0`, so it lifts to neither `MulAction ℕ ℕ` nor `SMulWithZero ℕ ℕ`. -/
theorem exists_smul_not_one_smul_and_not_zero_smul :
    ∃ s : SMul ℕ ℕ,
      (¬ ∀ a : ℕ, @SMul.smul ℕ ℕ s 1 a = a) ∧
      (¬ ∀ a : ℕ, @SMul.smul ℕ ℕ s 0 a = 0) ∧
      (¬ ∃ m : MulAction ℕ ℕ, m.toSMul = s) ∧
      (¬ ∃ z : SMulWithZero ℕ ℕ, z.toSMul = s) := by
  let s : SMul ℕ ℕ := ⟨fun _ _ => 1⟩
  have h1 : ¬ ∀ a : ℕ, @SMul.smul ℕ ℕ s 1 a = a := fun h => by
    have h0 : (1 : ℕ) = 0 := h 0
    omega
  have hz : ¬ ∀ a : ℕ, @SMul.smul ℕ ℕ s 0 a = 0 := fun h => by
    have h0' : (1 : ℕ) = 0 := h 0
    omega
  refine ⟨s, h1, hz, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    apply h1
    intro a
    rw [← hm]
    exact m.one_smul a
  · rintro ⟨z, hz'⟩
    apply hz
    intro a
    rw [← hz']
    exact z.zero_smul a

/-- Strict separation of `MulAction` from `DistribMulAction`: the power action `(r, x) ↦ x ^ r` of
the multiplicative monoid `ℕ` on the additive monoid `ℕ` is a genuine `MulAction ℕ ℕ`, yet fails
`r • (x + y) = r • x + r • y` (for example at `r = 2, x = 1, y = 1`) and therefore admits no
`DistribMulAction ℕ ℕ` extension. -/
theorem exists_mulAction_not_distrib_add :
    ∃ m : MulAction ℕ ℕ,
      (¬ ∀ r x y : ℕ,
        @SMul.smul ℕ ℕ m.toSMul r (x + y) =
          @SMul.smul ℕ ℕ m.toSMul r x + @SMul.smul ℕ ℕ m.toSMul r y) ∧
      (¬ ∃ d : DistribMulAction ℕ ℕ, d.toMulAction = m) := by
  let m : MulAction ℕ ℕ :=
    { smul := fun r x => x ^ r
      one_smul := pow_one
      mul_smul := fun r s x => by
        change x ^ (r * s) = (x ^ s) ^ r
        rw [mul_comm, pow_mul] }
  have hnot :
      ¬ ∀ r x y : ℕ,
        @SMul.smul ℕ ℕ m.toSMul r (x + y) =
          @SMul.smul ℕ ℕ m.toSMul r x + @SMul.smul ℕ ℕ m.toSMul r y := by
    intro h
    have h2 : (1 + 1) ^ 2 = 1 ^ 2 + 1 ^ 2 := h 2 1 1
    omega
  refine ⟨m, hnot, ?_⟩
  rintro ⟨d, hd⟩
  apply hnot
  have hsmul : d.toMulAction.toSMul = m.toSMul :=
    congrArg (fun a : MulAction ℕ ℕ => a.toSMul) hd
  intro r x y
  rw [← hsmul]
  exact d.smul_add r x y

/-- Strict separation of `SMulWithZero` from `MulAction` and `MulActionWithZero`: there exists a
concrete `SMulWithZero ℕ ℕ` satisfying `0 • a = 0`, `r • 0 = 0`, and even `1 • a = a`, that fails
multiplicative associativity `(x * y) • a = x • (y • a)` and hence admits no `MulActionWithZero`
structure. -/
theorem exists_smulWithZero_not_mul_smul :
    ∃ z : SMulWithZero ℕ ℕ,
      (∀ a : ℕ, @SMul.smul ℕ ℕ z.toSMul 0 a = 0) ∧
      (∀ r : ℕ, @SMul.smul ℕ ℕ z.toSMul r 0 = 0) ∧
      (¬ ∀ x y a : ℕ,
        @SMul.smul ℕ ℕ z.toSMul (x * y) a =
          @SMul.smul ℕ ℕ z.toSMul x (@SMul.smul ℕ ℕ z.toSMul y a)) ∧
      (¬ ∃ m : MulActionWithZero ℕ ℕ,
        @MulActionWithZero.toSMulWithZero ℕ ℕ _ _ m = z) := by
  let z : SMulWithZero ℕ ℕ :=
    { smul := fun r a => if r = 0 ∨ a = 0 then 0 else r + a - 1
      smul_zero := fun r => by
        change (if r = 0 ∨ 0 = 0 then 0 else r + 0 - 1) = 0
        simp
      zero_smul := fun a => by
        change (if 0 = 0 ∨ a = 0 then 0 else 0 + a - 1) = 0
        simp }
  have hnot :
      ¬ ∀ x y a : ℕ,
        @SMul.smul ℕ ℕ z.toSMul (x * y) a =
          @SMul.smul ℕ ℕ z.toSMul x (@SMul.smul ℕ ℕ z.toSMul y a) := by
    intro h
    have h221 :
        (if 2 * 2 = 0 ∨ 1 = 0 then 0 else 2 * 2 + 1 - 1) =
          (if 2 = 0 ∨ (if 2 = 0 ∨ 1 = 0 then 0 else 2 + 1 - 1) = 0 then 0
           else 2 + (if 2 = 0 ∨ 1 = 0 then 0 else 2 + 1 - 1) - 1) := h 2 2 1
    simp at h221
  refine ⟨z, z.zero_smul, z.smul_zero, hnot, ?_⟩
  rintro ⟨m, hm⟩
  apply hnot
  have hsmul : m.toSMul = z.toSMul :=
    congrArg (fun a : SMulWithZero ℕ ℕ => a.toSMul) hm
  intro x y a
  rw [← hsmul]
  exact m.mul_smul x y a

/-- Strict separation of `DistribMulAction` from `MulSemiringAction`: the canonical action of the
unit group `ℤˣ` on the ring `ℤ` via `u • x = (u : ℤ) * x` is a `DistribMulAction ℤˣ ℤ`, yet fails
multiplicative compatibility `u • (x * y) = (u • x) * (u • y)` at `u = -1, x = 1, y = 1`, so no
`MulSemiringAction ℤˣ ℤ` extends it. -/
theorem exists_distribMulAction_not_smul_mul :
    (∀ (u : ℤˣ) (x : ℤ), u • x = (u : ℤ) * x) ∧
      (∃ u : ℤˣ, (u : ℤ) = -1 ∧ u • ((1 : ℤ) * 1) ≠ (u • (1 : ℤ)) * (u • (1 : ℤ))) ∧
      (¬ ∃ m : MulSemiringAction ℤˣ ℤ,
        m.toDistribMulAction = (inferInstance : DistribMulAction ℤˣ ℤ)) := by
  have hact : ∀ (u : ℤˣ) (x : ℤ), u • x = (u : ℤ) * x := fun u x => Units.smul_def u x
  let negOneUnit : ℤˣ := ⟨-1, -1, by decide, by decide⟩
  have hne : negOneUnit • ((1 : ℤ) * 1) ≠ (negOneUnit • (1 : ℤ)) * (negOneUnit • (1 : ℤ)) := by
    rw [hact, hact]
    decide
  refine ⟨hact, ⟨negOneUnit, rfl, hne⟩, ?_⟩
  rintro ⟨m, hm⟩
  have hmul :
      @SMul.smul ℤˣ ℤ m.toSMul negOneUnit ((1 : ℤ) * 1) =
        @SMul.smul ℤˣ ℤ m.toSMul negOneUnit 1 * @SMul.smul ℤˣ ℤ m.toSMul negOneUnit 1 :=
    @MulSemiringAction.smul_mul ℤˣ ℤ _ _ m negOneUnit 1 1
  have hsmul : m.toSMul = (inferInstance : SMul ℤˣ ℤ) :=
    congrArg (fun d : DistribMulAction ℤˣ ℤ => d.toMulAction.toSMul) hm
  rw [hsmul] at hmul
  exact hne hmul

/-- On the non-commutative semiring `R = Matrix (Fin 2) (Fin 2) ℤ`, `Semiring.toModule` provides a
self-module `Module R R` via left multiplication `r • x = r * x`, yet `∃ r x : R, r * x ≠ x * r`,
explaining why `Algebra.id` requires `CommSemiring` rather than `Semiring`. -/
theorem exists_semiring_self_module_not_central :
    (∀ r x : Matrix (Fin 2) (Fin 2) ℤ, r • x = r * x) ∧
      ∃ r x : Matrix (Fin 2) (Fin 2) ℤ, r * x ≠ x * r :=
  ⟨fun _ _ => rfl,
    ⟨Matrix.single (1 : Fin 2) (0 : Fin 2) 1, Matrix.single (0 : Fin 2) (1 : Fin 2) 1,
      single_01_mul_single_10_ne⟩⟩

/-! ### Repeated addition and subtraction (`ℕ`- and `ℤ`-actions and algebras) -/

/-- Explicit primitive-recursive repeated addition on any `AddZeroClass`, mapping `(0, x) ↦ 0` and
`(n + 1, x) ↦ recNatSMul n x + x`. -/
@[expose]
def recNatSMul {α : Type*} [AddZeroClass α] : ℕ → α → α
  | 0, _ => 0
  | n + 1, x => recNatSMul n x + x

/-- Base step of `recNatSMul`: zero copies of `x` evaluate to `0`. -/
@[simp, grind =]
theorem recNatSMul_zero {α : Type*} [AddZeroClass α] (x : α) :
    recNatSMul 0 x = 0 :=
  rfl

/-- Successor step of `recNatSMul`: `n + 1` copies of `x` equal `n` copies plus `x`. -/
@[simp, grind =]
theorem recNatSMul_succ {α : Type*} [AddZeroClass α] (n : ℕ) (x : α) :
    recNatSMul (n + 1) x = recNatSMul n x + x :=
  rfl

/-- One copy of `x` under `recNatSMul` equals `x`. -/
theorem recNatSMul_one {α : Type*} [AddZeroClass α] (x : α) :
    recNatSMul 1 x = x :=
  zero_add x

/-- Additivity of `recNatSMul` in the natural-number scalar on an `AddMonoid`. -/
theorem recNatSMul_add {α : Type*} [AddMonoid α] (m n : ℕ) (x : α) :
    recNatSMul (m + n) x = recNatSMul m x + recNatSMul n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, recNatSMul_succ, ih, recNatSMul_succ, add_assoc]

/-- On any commutative additive monoid `α`, the canonical `Module ℕ α` scalar action `(n : ℕ) • x`
coincides with primitive-recursive repeated addition `recNatSMul n x`. -/
theorem nsmul_eq_recNatSMul {α : Type*} [AddCommMonoid α] (n : ℕ) (x : α) :
    (n : ℕ) • x = recNatSMul n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, recNatSMul_succ]

/-- Every `Module ℕ α` structure on a commutative additive monoid `α` is uniquely forced by the
module axioms to act via `recNatSMul`. -/
theorem module_nat_smul_eq_recNatSMul {α : Type*} [AddCommMonoid α] (m : Module ℕ α) (n : ℕ)
    (x : α) :
    @SMul.smul ℕ α m.toSMul n x = recNatSMul n x := by
  induction n with
  | zero =>
    have hzero := @Module.zero_smul ℕ α _ _ m x
    change @SMul.smul ℕ α m.toSMul 0 x = 0 at hzero
    rw [hzero, recNatSMul_zero]
  | succ n ih =>
    have hadd := @Module.add_smul ℕ α _ _ m n 1 x
    have hone := @MulAction.one_smul ℕ α _ m.toDistribMulAction.toMulAction x
    change @SMul.smul ℕ α m.toSMul (n + 1) x =
      @SMul.smul ℕ α m.toSMul n x + @SMul.smul ℕ α m.toSMul 1 x at hadd
    change @SMul.smul ℕ α m.toSMul 1 x = x at hone
    rw [hadd, ih, hone, recNatSMul_succ]

/-- Nonnegative integer scalar multiplication on a commutative additive group coincides with
`recNatSMul`. -/
theorem zsmul_ofNat_eq_recNatSMul {α : Type*} [AddCommGroup α] (n : ℕ) (x : α) :
    (n : ℤ) • x = recNatSMul n x := by
  rw [natCast_zsmul, nsmul_eq_recNatSMul]

/-- Negative integer scalar multiplication `Int.negSucc n • x` on a commutative additive group
equals the additive inverse of `recNatSMul (n + 1) x`. -/
theorem zsmul_negSucc_eq_neg_recNatSMul {α : Type*} [AddCommGroup α] (n : ℕ) (x : α) :
    Int.negSucc n • x = -recNatSMul (n + 1) x := by
  rw [negSucc_zsmul, nsmul_eq_recNatSMul]

/-- Backward unit-step subtraction rule `(z - 1) • x = z • x - x` for the canonical `ℤ`-module
action on a commutative additive group. -/
theorem zsmul_sub_one_eq {α : Type*} [AddCommGroup α] (z : ℤ) (x : α) :
    (z - 1) • x = z • x - x := by
  rw [sub_smul, one_smul]

/-- Integer difference rule `(a - b) • x = a • x - b • x` for the canonical `ℤ`-module action on a
commutative additive group. -/
theorem zsmul_sub_eq {α : Type*} [AddCommGroup α] (a b : ℤ) (x : α) :
    (a - b) • x = a • x - b • x :=
  sub_smul a b x

/-- Scalar multiplication by the difference `(m : ℤ) - (n : ℤ)` of two natural numbers equals the
difference `recNatSMul m x - recNatSMul n x` of repeated additions. -/
theorem zsmul_natCast_sub_natCast_eq_recNatSMul_sub {α : Type*} [AddCommGroup α] (m n : ℕ)
    (x : α) :
    ((m : ℤ) - (n : ℤ)) • x = recNatSMul m x - recNatSMul n x := by
  rw [zsmul_sub_eq, zsmul_ofNat_eq_recNatSMul, zsmul_ofNat_eq_recNatSMul]

/-- Every `Module ℤ α` structure on a commutative additive group `α` agrees with the canonical
repeated-addition/subtraction action `z • x`. -/
theorem module_int_smul_eq_zsmul {α : Type*} [AddCommGroup α] (m : Module ℤ α) (z : ℤ) (x : α) :
    @SMul.smul ℤ α m.toSMul z x = z • x := by
  have hm : m = AddCommGroup.toIntModule α := Subsingleton.elim _ _
  rw [hm]
  rfl

/-- Promoting a `Semiring α` to `Algebra ℕ α` (`Semiring.toNatAlgebra`) recovers the canonical
`Module ℕ α` structure definitionally via `Algebra.toModule`. -/
theorem natAlgebra_toModule_eq (α : Type*) [Semiring α] :
    (@Algebra.toModule ℕ α _ _ Semiring.toNatAlgebra : Module ℕ α) =
      AddCommMonoid.toNatModule :=
  rfl

/-- On any `Semiring α`, the `Algebra ℕ α` scalar action coincides definitionally with `(n : ℕ) • x`
and equals both repeated addition `recNatSMul n x` and left multiplication by `(n : α)` (i.e.,
`algebraMap ℕ α n * x`). -/
theorem natAlgebra_smul_eq_nsmul_and_cast_mul {α : Type*} [Semiring α] (n : ℕ) (x : α) :
    @SMul.smul ℕ α (Semiring.toNatAlgebra (R := α)).toSMul n x = (n : ℕ) • x ∧
      (n : ℕ) • x = recNatSMul n x ∧
      (n : ℕ) • x = (n : α) * x ∧
      algebraMap ℕ α n * x = (n : α) * x :=
  ⟨rfl, nsmul_eq_recNatSMul n x, nsmul_eq_mul n x, rfl⟩

/-- Promoting a `Ring α` to `Algebra ℤ α` (`Ring.toIntAlgebra`) recovers the canonical `Module ℤ α`
structure definitionally via `Algebra.toModule`. -/
theorem intAlgebra_toModule_eq (α : Type*) [Ring α] :
    (@Algebra.toModule ℤ α _ _ (Ring.toIntAlgebra α) : Module ℤ α) =
      AddCommGroup.toIntModule α :=
  rfl

/-- On any `Ring α`, the `Algebra ℤ α` scalar action coincides definitionally with `(z : ℤ) • x`
and equals left multiplication by `(z : α)` (i.e., `algebraMap ℤ α z * x`), matching repeated
addition and subtraction via `zsmul_ofNat_eq_recNatSMul` and `zsmul_negSucc_eq_neg_recNatSMul`. -/
theorem intAlgebra_smul_eq_zsmul_and_cast_mul {α : Type*} [Ring α] (z : ℤ) (x : α) :
    @SMul.smul ℤ α (Ring.toIntAlgebra α).toSMul z x = z • x ∧
      z • x = (z : α) * x ∧
      algebraMap ℤ α z * x = (z : α) * x :=
  ⟨rfl, zsmul_eq_mul x z, rfl⟩

end Papers.arxiv_2108_10700
