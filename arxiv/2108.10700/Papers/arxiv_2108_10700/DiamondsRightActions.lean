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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice

import Mathlib.GroupTheory.Perm.Fin

/-!
# Typeclass Diamonds, Subbimodules, and Right Scalar Actions

This module formalizes Section 5 (Diamonds and Figure 2) and Section 6 (Future work, Subsections 6.1
and 6.2) of Eric Wieser, *Scalar actions in Lean's mathlib*, `arXiv:2108.10700v1`, under standard
Lean axioms.

## Main declarations

* **Section 5 & Figure 2 (`ℕ`- and `ℤ`-module diamonds)**:
  * `Papers.arxiv_2108_10700.natModuleAddMonoidHomRed`,
    `Papers.arxiv_2108_10700.natModuleAddMonoidHomGreen`,
    `Papers.arxiv_2108_10700.natModuleAddMonoidHom_red_eq_green`: the two intermediate
    `Module ℕ (A →+ B)` resolution paths in Figure 2 and their definitional equality (`rfl`).
  * `Papers.arxiv_2108_10700.natModulePiAddMonoidHomRed`,
    `Papers.arxiv_2108_10700.natModulePiAddMonoidHomGreen`,
    `Papers.arxiv_2108_10700.natModulePiAddMonoidHomBlue`: the red, green, and blue typeclass
    resolution paths to `Module ℕ (ι → A →+ B)` depicted in Figure 2.
  * `Papers.arxiv_2108_10700.module_nat_smul_unique`,
    `Papers.arxiv_2108_10700.module_nat_subsingleton`,
    `Papers.arxiv_2108_10700.uniqueModuleNat`,
    `Papers.arxiv_2108_10700.module_int_subsingleton`,
    `Papers.arxiv_2108_10700.uniqueModuleInt`: explicit inductive pointwise uniqueness and
    propositional uniqueness (`Subsingleton` and `Unique`) of `Module ℕ M` and `Module ℤ M`.
  * `Papers.arxiv_2108_10700.natModulePiAddMonoidHom_red_eq_green`,
    `Papers.arxiv_2108_10700.natModulePiAddMonoidHom_green_eq_blue`,
    `Papers.arxiv_2108_10700.natModulePiAddMonoidHom_red_eq_blue`,
    `Papers.arxiv_2108_10700.natModulePiAddMonoidHom_eq_inferInstance`: definitional (`rfl`)
    coincidence of all three Figure 2 paths via the `nsmul` data field of `AddCommMonoid`.
  * `Papers.arxiv_2108_10700.finset_sum_const_piAddMonoidHom_red`,
    `Papers.arxiv_2108_10700.finset_sum_const_piAddMonoidHom_green`,
    `Papers.arxiv_2108_10700.finset_sum_const_piAddMonoidHom_blue`,
    `Papers.arxiv_2108_10700.finset_sum_const_int_prod_witness`: direct definitional
    compatibility of `∑ _x ∈ s, c = s.card • c` with all three Figure 2 paths and a non-trivial
    evaluation on `Fin 2 → ℤ →+ ℤ × ℤ`.
* **Subsection 6.1 (Opposite right actions, `Subbimodule`, and `TwoSidedIdeal`)**:
  * `Papers.arxiv_2108_10700.op_smul_eq_mul_rfl`,
    `Papers.arxiv_2108_10700.right_smul_op_smul_eq_mul`,
    `Papers.arxiv_2108_10700.oppositeSMulWithZero`,
    `Papers.arxiv_2108_10700.oppositeMulAction`,
    `Papers.arxiv_2108_10700.oppositeMulActionWithZero`,
    `Papers.arxiv_2108_10700.oppositeDistribMulAction`,
    `Papers.arxiv_2108_10700.oppositeModule`,
    `Papers.arxiv_2108_10700.oppositeModule_smul_rfl`: opposite right-multiplication actions
    across the scalar-action hierarchy and right-action associativity `(b <• a₁) <• a₂ =
    b <• (a₁ * a₂)`.
  * `Papers.arxiv_2108_10700.Subbimodule` (with `SetLike`, `PartialOrder`, `Subbimodule.ext`,
    `Subbimodule.mem_toSubmodule`, `Subbimodule.mem_mk`, `Subbimodule.coe_toSubmodule`,
    `Subbimodule.toSubmodule_injective`, `Subbimodule.toSubmodule_inj`, `Subbimodule.zero_mem`,
    `Subbimodule.add_mem`, `Subbimodule.neg_mem`, `Subbimodule.left_smul_mem`,
    `Subbimodule.right_op_smul_mem`, `Subbimodule.toOppositeSubmodule`,
    `Subbimodule.mem_toOppositeSubmodule`, `Subbimodule.mem_bot`, `Subbimodule.mem_top`,
    `Subbimodule.mem_inf`, `Subbimodule.mem_sInf`, and `CompleteLattice`): `(R, S)`-subbimodules
    of `[Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]`.
  * `Papers.arxiv_2108_10700.subbimoduleOrderIsoTwoSidedIdeal`,
    `Papers.arxiv_2108_10700.subbimoduleOrderIsoTwoSidedIdeal_def`,
    `Papers.arxiv_2108_10700.mem_subbimoduleOrderIsoTwoSidedIdeal`,
    `Papers.arxiv_2108_10700.mem_subbimoduleOrderIsoTwoSidedIdeal_symm`: canonical order
    isomorphism `Subbimodule R R R ≃o TwoSidedIdeal R` over any (not necessarily commutative)
    `Ring R`.
  * `Papers.arxiv_2108_10700.evenMatrixSubbimodule`,
    `Papers.arxiv_2108_10700.mem_evenMatrixSubbimodule`,
    `Papers.arxiv_2108_10700.evenMatrixSubbimodule_bot_lt_and_lt_top`,
    `Papers.arxiv_2108_10700.firstColZeroLeftSubmodule`,
    `Papers.arxiv_2108_10700.mem_firstColZeroLeftSubmodule`,
    `Papers.arxiv_2108_10700.exists_leftSubmodule_not_right_op_smul_mem`: non-trivial proper
    subbimodule of the non-commutative ring `Matrix (Fin 2) (Fin 2) ℤ` and strict separation
    between `Submodule R R` (left ideals) and `Subbimodule R R R` (two-sided ideals).
* **Subsection 6.1 (Mixed right-left associativity analysis and `IsRightLeftScalarTower`)**:
  * `Papers.arxiv_2108_10700.literalRightSMul`,
    `Papers.arxiv_2108_10700.literalRightSMul_apply`,
    `Papers.arxiv_2108_10700.forall_literalRightSMul_assoc_iff_comm`,
    `Papers.arxiv_2108_10700.exists_perm_literalRightSMul_assoc_ne`,
    `Papers.arxiv_2108_10700.exists_matrix_literalRightSMul_assoc_ne`: exact commutativity
    characterization and non-commutative monoid counterexamples (`Equiv.Perm (Fin 3)` and
    `Matrix (Fin 2) (Fin 2) ℤ`) for the literal inline definition of `a <• b` as `op a • b`.
  * `Papers.arxiv_2108_10700.IsRightLeftScalarTower`,
    `Papers.arxiv_2108_10700.op_smul_smul_assoc`,
    `Papers.arxiv_2108_10700.right_left_smul_assoc`,
    `Papers.arxiv_2108_10700.instMulActionSubmonoidMop`,
    `Papers.arxiv_2108_10700.submonoid_op_smul_def`,
    `Papers.arxiv_2108_10700.instIsRightLeftScalarTowerSelf`,
    `Papers.arxiv_2108_10700.instIsRightLeftScalarTowerSubmonoid`,
    `Papers.arxiv_2108_10700.instIsRightLeftScalarTowerPi`,
    `Papers.arxiv_2108_10700.right_left_smul_pi_monoid`,
    `Papers.arxiv_2108_10700.upperTriangularMatrixSubmonoid`,
    `Papers.arxiv_2108_10700.mem_upperTriangularMatrixSubmonoid`,
    `Papers.arxiv_2108_10700.upperTriangularMatrixSubmonoid_noncomm_proper_witness`: repaired
    mixed right-left associativity typeclass `(a <• b) •> c = a •> (b •> c)` under standard
    `RightActions`, instantiated across all three families `(M, M, M)`, `(M, S, M)` for
    `S : Submonoid M`, and `(M, N, ι → α)`, together with a joint non-commutative inhabitation
    witness on `Matrix (Fin 2) (Fin 2) ℤ`.
* **Subsection 6.2 (Further diamond definitional alignment for `ℕ`-, `ℤ`-, and `ℚ`-algebras)**:
  * `Papers.arxiv_2108_10700.algebra_nat_subsingleton`,
    `Papers.arxiv_2108_10700.uniqueAlgebraNat`,
    `Papers.arxiv_2108_10700.algebra_int_subsingleton`,
    `Papers.arxiv_2108_10700.uniqueAlgebraInt`,
    `Papers.arxiv_2108_10700.algebra_rat_subsingleton`,
    `Papers.arxiv_2108_10700.uniqueAlgebraRat`: propositional uniqueness (`Subsingleton` and
    `Unique`) of `Algebra ℕ R`, `Algebra ℤ R`, and `Algebra ℚ R`.
  * `Papers.arxiv_2108_10700.isEmpty_algebra_rat_of_charP`,
    `Papers.arxiv_2108_10700.isEmpty_algebra_rat_zmod_two`: characteristic-zero sharpness showing
    that positive-characteristic division rings such as `ZMod 2` admit no `ℚ`-algebra structure.
  * `Papers.arxiv_2108_10700.natAlgebra_algebraMap_eq_natCast_rfl`,
    `Papers.arxiv_2108_10700.intAlgebra_algebraMap_eq_intCast_rfl`,
    `Papers.arxiv_2108_10700.ratAlgebra_algebraMap_eq_ratCast_rfl`,
    `Papers.arxiv_2108_10700.natAlgebra_pi_rfl`,
    `Papers.arxiv_2108_10700.intAlgebra_pi_rfl`: definitional (`rfl`) alignment achieved in
    Lean 4 via embedded `Semiring.natCast`, `Ring.intCast`, and `DivisionRing.ratCast` fields.

## Source correspondence

* Figure 2 (`main.tex` lines 256–284, `main-dot2tex-fig2.tex`) and
  Section 5 (Diamonds, `main.tex` lines 420–441): `natModuleAddMonoidHomRed`,
  `natModuleAddMonoidHomGreen`, `natModulePiAddMonoidHomRed`, `natModulePiAddMonoidHomGreen`,
  `natModulePiAddMonoidHomBlue`, `module_nat_smul_unique`, `module_nat_subsingleton`,
  `module_int_subsingleton`, `natModulePiAddMonoidHom_red_eq_green`,
  `natModulePiAddMonoidHom_green_eq_blue`, `natModulePiAddMonoidHom_red_eq_blue`, and
  `finset_sum_const_piAddMonoidHom_red`. Note that the Figure 2 caption (`main.tex` line 283)
  writes `module ℕ (A →+ B)` in prose where the bottom sink of the diagram and the code example on
  line 425 have `module ℕ (ι → A →+ B)`; both the two-path diamond at `Module ℕ (A →+ B)` and the
  three-path diamond at `Module ℕ (ι → A →+ B)` are formalized here.
* Section 6, Subsection 6.1 (Right actions, `main.tex` lines 445–472): `op_smul_eq_mul_rfl`,
  `right_smul_op_smul_eq_mul`, `Subbimodule`, `subbimoduleOrderIsoTwoSidedIdeal`,
  `evenMatrixSubbimodule`, `exists_leftSubmodule_not_right_op_smul_mem`, `literalRightSMul`,
  `forall_literalRightSMul_assoc_iff_comm`, `IsRightLeftScalarTower`, `right_left_smul_assoc`,
  `instIsRightLeftScalarTowerSelf`, `instIsRightLeftScalarTowerSubmonoid`, and
  `instIsRightLeftScalarTowerPi`.
* Section 6, Subsection 6.2 (Further diamond definitional alignment, `main.tex` lines 473–476):
  `algebra_nat_subsingleton`, `uniqueAlgebraNat`, `algebra_int_subsingleton`, `uniqueAlgebraInt`,
  `algebra_rat_subsingleton`, `uniqueAlgebraRat`, `isEmpty_algebra_rat_of_charP`,
  `isEmpty_algebra_rat_zmod_two`, `natAlgebra_pi_rfl`, `intAlgebra_pi_rfl`, and
  `ratAlgebra_algebraMap_eq_ratCast_rfl`.

## Formalization notes

* In `arXiv:2108.10700v1`, Subsection 6.1 (`main.tex` line 467), the inline notation summary
  introduces `a <• b` as shorthand for `op a • b` (which evaluates to `b * a` by `op_smul_eq_mul`
  on line 456) and then writes `(a <• b) •> c = a •> (b •> c)` for non-commutative monoids on
  line 468. Under the literal macro `a <• b := MulOpposite.op a • b`, the left-hand side reduces
  to `(b * a) * c` whereas the right-hand side reduces to `a * (b * c)`, so the identity holds for
  all `a, b, c : M` in a monoid `M` if and only if `M` is commutative
  (`forall_literalRightSMul_assoc_iff_comm`), with explicit counterexamples on `Equiv.Perm (Fin 3)`
  (`exists_perm_literalRightSMul_assoc_ne`) and `Matrix (Fin 2) (Fin 2) ℤ`
  (`exists_matrix_literalRightSMul_assoc_ne`). Using Mathlib's `RightActions` convention
  `a <• b := MulOpposite.op b • a` (`= a * b`), the identity `(a <• b) •> c = a •> (b •> c)` holds
  for all three non-commutative monoid families listed on line 468 (`IsRightLeftScalarTower`).
-/

public section

namespace Papers.arxiv_2108_10700

/-!
## Typeclass Diamonds for Natural and Integer Module Actions
-/

section Diamonds

/-- Red-path intermediate resolution of `Module ℕ (A →+ B)` via `AddCommMonoid B → Module ℕ B →
Module ℕ (A →+ B)`. -/
@[expose, instance_reducible]
def natModuleAddMonoidHomRed {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    Module ℕ (A →+ B) :=
  let modB : Module ℕ B := AddCommMonoid.toNatModule
  @AddMonoidHom.instModule ℕ A B _ _ inferInstance modB

/-- Green-path intermediate resolution of `Module ℕ (A →+ B)` via `AddCommMonoid B →
AddCommMonoid (A →+ B) → Module ℕ (A →+ B)`. -/
@[expose, instance_reducible]
def natModuleAddMonoidHomGreen {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    Module ℕ (A →+ B) :=
  @AddCommMonoid.toNatModule (A →+ B) inferInstance

/-- The two resolution paths to `Module ℕ (A →+ B)` are definitionally equal. -/
theorem natModuleAddMonoidHom_red_eq_green {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    natModuleAddMonoidHomRed (A := A) (B := B) = natModuleAddMonoidHomGreen :=
  rfl

/-- Red resolution path to `Module ℕ (ι → A →+ B)`:
`AddCommMonoid B → Module ℕ B → Module ℕ (A →+ B) → Module ℕ (ι → A →+ B)`. -/
@[expose, instance_reducible]
def natModulePiAddMonoidHomRed {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    Module ℕ (ι → A →+ B) :=
  let modB : Module ℕ B := AddCommMonoid.toNatModule
  let addAB : AddCommMonoid (A →+ B) := inferInstance
  let modAB : Module ℕ (A →+ B) := @AddMonoidHom.instModule ℕ A B _ _ inferInstance modB
  @Pi.Function.module ι ℕ (A →+ B) _ addAB modAB

/-- Green resolution path to `Module ℕ (ι → A →+ B)`:
`AddCommMonoid B → AddCommMonoid (A →+ B) → Module ℕ (A →+ B) → Module ℕ (ι → A →+ B)`. -/
@[expose, instance_reducible]
def natModulePiAddMonoidHomGreen {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    Module ℕ (ι → A →+ B) :=
  let addAB : AddCommMonoid (A →+ B) := inferInstance
  let modAB : Module ℕ (A →+ B) := @AddCommMonoid.toNatModule (A →+ B) addAB
  @Pi.Function.module ι ℕ (A →+ B) _ addAB modAB

/-- Blue resolution path to `Module ℕ (ι → A →+ B)`:
`AddCommMonoid B → AddCommMonoid (A →+ B) → AddCommMonoid (ι → A →+ B) → Module ℕ (ι → A →+ B)`. -/
@[expose, instance_reducible]
def natModulePiAddMonoidHomBlue {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    Module ℕ (ι → A →+ B) :=
  let addAB : AddCommMonoid (A →+ B) := inferInstance
  let addiAB : AddCommMonoid (ι → A →+ B) := @Pi.addCommMonoid ι (fun _ => A →+ B) (fun _ => addAB)
  @AddCommMonoid.toNatModule (ι → A →+ B) addiAB

/-- Any two `ℕ`-module structures `P, Q : Module ℕ M` on an `AddCommMonoid M` agree pointwise on
scalar multiplication, proved directly by induction on `n : ℕ`. -/
theorem module_nat_smul_unique {M : Type*} [AddCommMonoid M] (P Q : Module ℕ M) (n : ℕ) (x : M) :
    @SMul.smul ℕ M P.toSMul n x = @SMul.smul ℕ M Q.toSMul n x := by
  induction n with
  | zero =>
    exact (P.zero_smul x).trans (Q.zero_smul x).symm
  | succ n ih =>
    have hP : @SMul.smul ℕ M P.toSMul (n + 1) x = @SMul.smul ℕ M P.toSMul n x + x :=
      (P.add_smul n 1 x).trans (congrArg (@SMul.smul ℕ M P.toSMul n x + ·) (P.one_smul x))
    have hQ : @SMul.smul ℕ M Q.toSMul (n + 1) x = @SMul.smul ℕ M Q.toSMul n x + x :=
      (Q.add_smul n 1 x).trans (congrArg (@SMul.smul ℕ M Q.toSMul n x + ·) (Q.one_smul x))
    rw [hP, hQ, ih]

/-- Propositional uniqueness of `Module ℕ M` on any `AddCommMonoid M`. -/
theorem module_nat_subsingleton (M : Type*) [AddCommMonoid M] : Subsingleton (Module ℕ M) :=
  AddCommMonoid.uniqueNatModule.instSubsingleton

/-- Canonical `Unique (Module ℕ M)` witness on any `AddCommMonoid M`. -/
@[instance_reducible]
def uniqueModuleNat (M : Type*) [AddCommMonoid M] : Unique (Module ℕ M) :=
  AddCommMonoid.uniqueNatModule

/-- Propositional uniqueness of `Module ℤ M` on any `AddCommGroup M`. -/
theorem module_int_subsingleton (M : Type*) [AddCommGroup M] : Subsingleton (Module ℤ M) :=
  AddCommGroup.uniqueIntModule.instSubsingleton

/-- Canonical `Unique (Module ℤ M)` witness on any `AddCommGroup M`. -/
@[instance_reducible]
def uniqueModuleInt (M : Type*) [AddCommGroup M] : Unique (Module ℤ M) :=
  AddCommGroup.uniqueIntModule

/-- The red and green resolution paths to `Module ℕ (ι → A →+ B)` are definitionally equal. -/
theorem natModulePiAddMonoidHom_red_eq_green {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    natModulePiAddMonoidHomRed (ι := ι) (A := A) (B := B) = natModulePiAddMonoidHomGreen :=
  rfl

/-- The green and blue resolution paths to `Module ℕ (ι → A →+ B)` are definitionally equal. -/
theorem natModulePiAddMonoidHom_green_eq_blue {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    natModulePiAddMonoidHomGreen (ι := ι) (A := A) (B := B) = natModulePiAddMonoidHomBlue :=
  rfl

/-- The red and blue resolution paths to `Module ℕ (ι → A →+ B)` are definitionally equal. -/
theorem natModulePiAddMonoidHom_red_eq_blue {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] :
    natModulePiAddMonoidHomRed (ι := ι) (A := A) (B := B) = natModulePiAddMonoidHomBlue :=
  rfl

/-- Default typeclass synthesis for `Module ℕ (ι → A →+ B)` is definitionally equal to all three
explicit paths. -/
theorem natModulePiAddMonoidHom_eq_inferInstance {ι A B : Type*}
    [AddCommMonoid A] [AddCommMonoid B] :
    (inferInstance : Module ℕ (ι → A →+ B)) = natModulePiAddMonoidHomRed :=
  rfl

/-- Constant finite sums `∑ _x ∈ s, c = s.card • c` unify definitionally with the derived red-path
`ℕ`-action on `ι → A →+ B` without propositional instance transport. -/
theorem finset_sum_const_piAddMonoidHom_red {ι α A B : Type*}
    [AddCommMonoid A] [AddCommMonoid B] (s : Finset α) (c : ι → A →+ B) :
    ∑ _x ∈ s, c = @SMul.smul ℕ (ι → A →+ B) natModulePiAddMonoidHomRed.toSMul s.card c :=
  Finset.sum_const (s := s) c

/-- Constant finite sums `∑ _x ∈ s, c = s.card • c` unify definitionally with the derived
green-path `ℕ`-action on `ι → A →+ B` without propositional instance transport. -/
theorem finset_sum_const_piAddMonoidHom_green {ι α A B : Type*}
    [AddCommMonoid A] [AddCommMonoid B] (s : Finset α) (c : ι → A →+ B) :
    ∑ _x ∈ s, c = @SMul.smul ℕ (ι → A →+ B) natModulePiAddMonoidHomGreen.toSMul s.card c :=
  Finset.sum_const (s := s) c

/-- Constant finite sums `∑ _x ∈ s, c = s.card • c` unify definitionally with the natural
blue-path `ℕ`-action on `ι → A →+ B`. -/
theorem finset_sum_const_piAddMonoidHom_blue {ι α A B : Type*}
    [AddCommMonoid A] [AddCommMonoid B] (s : Finset α) (c : ι → A →+ B) :
    ∑ _x ∈ s, c = @SMul.smul ℕ (ι → A →+ B) natModulePiAddMonoidHomBlue.toSMul s.card c :=
  Finset.sum_const (s := s) c

/-- Concrete non-trivial evaluation of the diamond-aligned constant-sum identity on
`ι = Fin 2`, `A = ℤ`, and `B = ℤ × ℤ`. -/
theorem finset_sum_const_int_prod_witness :
    ∃ (c : Fin 2 → ℤ →+ ℤ × ℤ),
      c ≠ 0 ∧
      (∑ _x ∈ (Finset.univ : Finset (Fin 3)), c) =
        @SMul.smul ℕ (Fin 2 → ℤ →+ ℤ × ℤ) natModulePiAddMonoidHomRed.toSMul 3 c ∧
      (∑ _x ∈ (Finset.univ : Finset (Fin 3)), c) 0 1 = (3, -3) := by
  let f : ℤ →+ ℤ × ℤ :=
    { toFun := fun z => (z, -z)
      map_zero' := by simp
      map_add' := fun x y => by ext <;> simp [add_comm] }
  refine ⟨fun _ => f, ?_, ?_, ?_⟩
  · intro h
    have h0 : (fun _ : Fin 2 => f) 0 1 = 0 := by rw [h]; rfl
    have h1 : (1 : ℤ) = 0 := congrArg Prod.fst h0
    exact one_ne_zero h1
  · simpa using finset_sum_const_piAddMonoidHom_red (Finset.univ : Finset (Fin 3)) (fun _ => f)
  · simp [f]

end Diamonds

/-!
## Opposite Right Actions, Subbimodules, and Two-Sided Ideals
-/

section OppositeRightActions

open scoped RightActions

/-- Right multiplication on a monoid `α` is definitionally `MulOpposite.op a • b = b * a`. -/
theorem op_smul_eq_mul_rfl {α : Type*} [Monoid α] (a b : α) :
    MulOpposite.op a • b = b * a :=
  rfl

/-- Right-action associativity `(b <• a₁) <• a₂ = b <• (a₁ * a₂)` for any right `MulAction` via
`αᵐᵒᵖ`. -/
theorem right_smul_op_smul_eq_mul {α β : Type*} [Monoid α] [MulAction αᵐᵒᵖ β]
    (b : β) (a₁ a₂ : α) :
    (b <• a₁) <• a₂ = b <• (a₁ * a₂) :=
  op_smul_op_smul b a₁ a₂

/-- Right-multiplication `SMulWithZero αᵐᵒᵖ α` structure on any `MulZeroClass α`. -/
@[instance_reducible]
def oppositeSMulWithZero (α : Type*) [MulZeroClass α] : SMulWithZero αᵐᵒᵖ α :=
  MulZeroClass.toOppositeSMulWithZero α

/-- Right-multiplication `MulAction αᵐᵒᵖ α` structure on any `Monoid α`. -/
@[instance_reducible]
def oppositeMulAction (α : Type*) [Monoid α] : MulAction αᵐᵒᵖ α :=
  Monoid.toOppositeMulAction

/-- Right-multiplication `MulActionWithZero αᵐᵒᵖ α` structure on any `MonoidWithZero α`. -/
@[instance_reducible]
def oppositeMulActionWithZero (α : Type*) [MonoidWithZero α] : MulActionWithZero αᵐᵒᵖ α :=
  MonoidWithZero.toOppositeMulActionWithZero α

/-- Right-multiplication `DistribMulAction αᵐᵒᵖ α` structure on any `Semiring α`. -/
@[instance_reducible]
def oppositeDistribMulAction (α : Type*) [Semiring α] : DistribMulAction αᵐᵒᵖ α :=
  inferInstance

/-- Right-multiplication `Module αᵐᵒᵖ α` structure on any `Semiring α`. -/
@[instance_reducible]
def oppositeModule (α : Type*) [Semiring α] : Module αᵐᵒᵖ α :=
  Semiring.toOppositeModule

/-- The right-module action on a semiring `α` is definitionally right multiplication `b * a`. -/
theorem oppositeModule_smul_rfl {α : Type*} [Semiring α] (a b : α) :
    (b <• a) = b * a :=
  rfl

end OppositeRightActions

section Subbimodule

/-- An `(R, S)`-subbimodule of an `(R, S)`-bimodule `M` (modeled via `[Module R M]`,
`[Module Sᵐᵒᵖ M]`, and `[SMulCommClass R Sᵐᵒᵖ M]`) is an `R`-submodule closed under the right
`S`-action `MulOpposite.op s • x`. -/
structure Subbimodule (R S M : Type*) [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M] extends Submodule R M where
  /-- Closure of the underlying carrier under right scalar multiplication by `S` via `Sᵐᵒᵖ`. -/
  op_smul_mem' : ∀ (s : S) {x : M}, x ∈ carrier → MulOpposite.op s • x ∈ carrier

namespace Subbimodule

section Semiring

variable {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

instance instSetLike : SetLike (Subbimodule R S M) M where
  coe p := p.carrier
  coe_injective p q h := by
    cases p
    cases q
    congr
    exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (Subbimodule R S M) :=
  .ofSetLike (Subbimodule R S M)

/-- Two `(R, S)`-subbimodules are equal if and only if they have the same elements. -/
@[ext]
theorem ext {p q : Subbimodule R S M} (h : ∀ x, x ∈ p ↔ x ∈ q) : p = q :=
  SetLike.ext h

/-- Membership in `p.toSubmodule` coincides with membership in `p`. -/
@[simp, grind =]
theorem mem_toSubmodule (p : Subbimodule R S M) (x : M) : x ∈ p.toSubmodule ↔ x ∈ p :=
  Iff.rfl

/-- Membership in a `Subbimodule.mk` constructor reduces to membership in the underlying
`Submodule`. -/
@[simp, grind =]
theorem mem_mk (p : Submodule R M) (hp : ∀ (s : S) {x : M}, x ∈ p.carrier →
    MulOpposite.op s • x ∈ p.carrier) (x : M) :
    x ∈ (⟨p, hp⟩ : Subbimodule R S M) ↔ x ∈ p :=
  Iff.rfl

/-- Coercing `p.toSubmodule` to `Set M` agrees definitionally with coercing `p`. -/
@[simp, grind =]
theorem coe_toSubmodule (p : Subbimodule R S M) : (p.toSubmodule : Set M) = (p : Set M) :=
  rfl

/-- Forgetting the right-action closure to `Submodule R M` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (Subbimodule.toSubmodule : Subbimodule R S M → Submodule R M) :=
  fun _ _ h => SetLike.coe_injective (congrArg (SetLike.coe : Submodule R M → Set M) h)

/-- Two `(R, S)`-subbimodules have equal underlying `R`-submodules if and only if they are equal. -/
@[simp, grind =]
theorem toSubmodule_inj {p q : Subbimodule R S M} : p.toSubmodule = q.toSubmodule ↔ p = q :=
  toSubmodule_injective.eq_iff

/-- Every `(R, S)`-subbimodule contains `0`. -/
theorem zero_mem (p : Subbimodule R S M) : (0 : M) ∈ p :=
  p.toSubmodule.zero_mem

/-- Every `(R, S)`-subbimodule is closed under addition. -/
theorem add_mem (p : Subbimodule R S M) {x y : M} (hx : x ∈ p) (hy : y ∈ p) : x + y ∈ p :=
  p.toSubmodule.add_mem hx hy

/-- Every `(R, S)`-subbimodule is closed under left scalar multiplication by `R`. -/
theorem left_smul_mem (p : Subbimodule R S M) (r : R) {x : M} (hx : x ∈ p) : r • x ∈ p :=
  p.toSubmodule.smul_mem r hx

/-- Every `(R, S)`-subbimodule is closed under right scalar multiplication by `S` via `Sᵐᵒᵖ`. -/
theorem right_op_smul_mem (p : Subbimodule R S M) (s : S) {x : M} (hx : x ∈ p) :
    MulOpposite.op s • x ∈ p :=
  p.op_smul_mem' s hx

instance instAddSubmonoidClass : AddSubmonoidClass (Subbimodule R S M) M where
  zero_mem := zero_mem
  add_mem {p} _ _ hx hy := p.add_mem hx hy

/-- Forget the left `R`-action on an `(R, S)`-subbimodule, viewing it as an `Sᵐᵒᵖ`-submodule. -/
def toOppositeSubmodule (p : Subbimodule R S M) : Submodule Sᵐᵒᵖ M where
  carrier := p
  zero_mem' := p.zero_mem
  add_mem' hx hy := p.add_mem hx hy
  smul_mem' s {_} hx := MulOpposite.op_unop s ▸ p.right_op_smul_mem s.unop hx

/-- Membership in `p.toOppositeSubmodule` coincides with membership in `p`. -/
@[simp, grind =]
theorem mem_toOppositeSubmodule (p : Subbimodule R S M) (x : M) :
    x ∈ p.toOppositeSubmodule ↔ x ∈ p :=
  Iff.rfl

instance instBot : Bot (Subbimodule R S M) where
  bot :=
    { toSubmodule := ⊥
      op_smul_mem' := fun s {x} hx => by
        change x ∈ (⊥ : Submodule R M) at hx
        rw [Submodule.mem_bot] at hx
        subst hx
        change MulOpposite.op s • (0 : M) ∈ (⊥ : Submodule R M)
        simp }

instance instTop : Top (Subbimodule R S M) where
  top :=
    { toSubmodule := ⊤
      op_smul_mem' := fun _ _ _ => trivial }

/-- Membership in the bottom `(R, S)`-subbimodule `{0}`. -/
@[simp, grind =]
theorem mem_bot {x : M} : x ∈ (⊥ : Subbimodule R S M) ↔ x = 0 :=
  Submodule.mem_bot R

/-- Every element of `M` belongs to the top `(R, S)`-subbimodule `⊤`. -/
@[simp]
theorem mem_top {x : M} : x ∈ (⊤ : Subbimodule R S M) :=
  trivial

instance instOrderBot : OrderBot (Subbimodule R S M) where
  bot_le p x hx := by
    rw [mem_bot] at hx
    subst hx
    exact p.zero_mem

instance instOrderTop : OrderTop (Subbimodule R S M) where
  le_top _ _ _ := trivial

instance instInfSet : InfSet (Subbimodule R S M) where
  sInf S :=
    { carrier := ⋂ p ∈ S, (p : Set M)
      zero_mem' := Set.mem_biInter fun p _ => p.zero_mem
      add_mem' := fun hx hy =>
        Set.mem_biInter fun p hp =>
          p.add_mem (Set.mem_iInter₂.mp hx p hp) (Set.mem_iInter₂.mp hy p hp)
      smul_mem' := fun r {_} hx =>
        Set.mem_biInter fun p hp => p.left_smul_mem r (Set.mem_iInter₂.mp hx p hp)
      op_smul_mem' := fun s {_} hx =>
        Set.mem_biInter fun p hp => p.right_op_smul_mem s (Set.mem_iInter₂.mp hx p hp) }

instance instMin : Min (Subbimodule R S M) where
  min p q :=
    { carrier := (p : Set M) ∩ (q : Set M)
      zero_mem' := ⟨p.zero_mem, q.zero_mem⟩
      add_mem' := fun hx hy => ⟨p.add_mem hx.1 hy.1, q.add_mem hx.2 hy.2⟩
      smul_mem' := fun r {_} hx => ⟨p.left_smul_mem r hx.1, q.left_smul_mem r hx.2⟩
      op_smul_mem' := fun s {_} hx => ⟨p.right_op_smul_mem s hx.1, q.right_op_smul_mem s hx.2⟩ }

private theorem isGLB_sInf_aux (S : Set (Subbimodule R S M)) : IsGLB S (sInf S) :=
  IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

instance instCompleteLattice : CompleteLattice (Subbimodule R S M) where
  sup a b := sInf {x | a ≤ x ∧ b ≤ x}
  le_sup_left _ _ := Set.subset_iInter₂ fun _ ⟨h, _⟩ => h
  le_sup_right _ _ := Set.subset_iInter₂ fun _ ⟨_, h⟩ => h
  sup_le _ _ _ h₁ h₂ := Set.biInter_subset_of_mem ⟨h₁, h₂⟩
  inf := (· ⊓ ·)
  le_inf _ _ _ := Set.subset_inter
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  sSup S := sInf {u | ∀ s ∈ S, s ≤ u}
  isLUB_sSup _ := by exact isGLB_upperBounds.mp (isGLB_sInf_aux _)
  isGLB_sInf _ := by exact isGLB_sInf_aux _

/-- Membership in a binary infimum `p ⊓ q` of `(R, S)`-subbimodules. -/
@[simp, grind =]
theorem mem_inf {p q : Subbimodule R S M} {x : M} : x ∈ p ⊓ q ↔ x ∈ p ∧ x ∈ q :=
  Iff.rfl

/-- Membership in an arbitrary infimum `sInf S` of `(R, S)`-subbimodules. -/
@[simp, grind =]
theorem mem_sInf {S : Set (Subbimodule R S M)} {x : M} : x ∈ sInf S ↔ ∀ p ∈ S, x ∈ p :=
  Set.mem_iInter₂

instance instInhabited : Inhabited (Subbimodule R S M) :=
  ⟨⊥⟩

end Semiring

section Ring

variable {R S M : Type*} [Ring R] [Semiring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

/-- Over a ring `R`, every `(R, S)`-subbimodule is closed under negation. -/
theorem neg_mem (p : Subbimodule R S M) {x : M} (hx : x ∈ p) : -x ∈ p :=
  p.toSubmodule.neg_mem hx

end Ring

end Subbimodule

/-- Canonical order isomorphism `Subbimodule R R R ≃o TwoSidedIdeal R` over any (not necessarily
commutative) ring `R`. -/
@[expose]
def subbimoduleOrderIsoTwoSidedIdeal (R : Type*) [Ring R] :
    Subbimodule R R R ≃o TwoSidedIdeal R where
  toFun p :=
    TwoSidedIdeal.mk' (p : Set R) p.zero_mem
      (fun hx hy => p.add_mem hx hy)
      (fun hx => p.neg_mem hx)
      (fun {x _} hy => p.left_smul_mem x hy)
      (fun {_ y} hx => p.right_op_smul_mem y hx)
  invFun I :=
    { carrier := (I : Set R)
      zero_mem' := I.zero_mem
      add_mem' := fun hx hy => I.add_mem hx hy
      smul_mem' := fun r {x} hx => I.mul_mem_left r x hx
      op_smul_mem' := fun s {x} hx => I.mul_mem_right x s hx }
  left_inv p := by ext x; simp
  right_inv I := by ext x; simp
  map_rel_iff' {p q} := by
    rw [TwoSidedIdeal.le_iff]
    dsimp
    rw [TwoSidedIdeal.coe_mk', TwoSidedIdeal.coe_mk']
    exact Iff.rfl

/-- Explicit unfolding of `subbimoduleOrderIsoTwoSidedIdeal` via `TwoSidedIdeal.mk'`. -/
theorem subbimoduleOrderIsoTwoSidedIdeal_def (R : Type*) [Ring R] (p : Subbimodule R R R) :
    subbimoduleOrderIsoTwoSidedIdeal R p =
      TwoSidedIdeal.mk' (p : Set R) p.zero_mem
        (fun hx hy => p.add_mem hx hy)
        (fun hx => p.neg_mem hx)
        (fun {x _} hy => p.left_smul_mem x hy)
        (fun {_ y} hx => p.right_op_smul_mem y hx) :=
  rfl

/-- `subbimoduleOrderIsoTwoSidedIdeal` preserves element membership. -/
@[simp, grind =]
theorem mem_subbimoduleOrderIsoTwoSidedIdeal {R : Type*} [Ring R]
    (p : Subbimodule R R R) (x : R) :
    x ∈ subbimoduleOrderIsoTwoSidedIdeal R p ↔ x ∈ p := by
  rw [subbimoduleOrderIsoTwoSidedIdeal_def, TwoSidedIdeal.mem_mk']
  exact Iff.rfl

/-- The inverse `(subbimoduleOrderIsoTwoSidedIdeal R).symm` preserves element membership. -/
@[simp, grind =]
theorem mem_subbimoduleOrderIsoTwoSidedIdeal_symm {R : Type*} [Ring R]
    (I : TwoSidedIdeal R) (x : R) :
    x ∈ (subbimoduleOrderIsoTwoSidedIdeal R).symm I ↔ x ∈ I := by
  rw [← mem_subbimoduleOrderIsoTwoSidedIdeal (R := R), OrderIso.apply_symm_apply]

private def mat2Int (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- The `(R, R)`-subbimodule of `2 × 2` integer matrices with all entries divisible by `2`. -/
def evenMatrixSubbimodule :
    Subbimodule (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
      (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | ∀ i j, (2 : ℤ) ∣ A i j}
  zero_mem' _ _ := dvd_zero 2
  add_mem' hA hB i j := dvd_add (hA i j) (hB i j)
  smul_mem' M {A} hA i j := by
    change (2 : ℤ) ∣ (M * A) i j
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hA k j) (M i k)
  op_smul_mem' N {A} hA i j := by
    change (2 : ℤ) ∣ (A * N) i j
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA i k) (N k j)

/-- Characterization of membership in `evenMatrixSubbimodule`. -/
@[simp, grind =]
theorem mem_evenMatrixSubbimodule (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ∈ evenMatrixSubbimodule ↔ ∀ i j, (2 : ℤ) ∣ A i j :=
  Iff.rfl

/-- `evenMatrixSubbimodule` is a strictly non-zero, strictly proper two-sided subbimodule of the
non-commutative ring `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem evenMatrixSubbimodule_bot_lt_and_lt_top :
    ⊥ < evenMatrixSubbimodule ∧ evenMatrixSubbimodule < ⊤ := by
  constructor
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : mat2Int 2 0 0 0 ∈ evenMatrixSubbimodule := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    rw [hbot, Subbimodule.mem_bot] at hmem
    have h20 : mat2Int 2 0 0 0 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hmem
    exact (by decide : mat2Int 2 0 0 0 0 0 ≠ (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h20
  · rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ evenMatrixSubbimodule := by
      rw [htop]
      exact Subbimodule.mem_top
    have h21 : (2 : ℤ) ∣ 1 := by
      simpa using hmem 0 0
    exact (by decide : ¬ ((2 : ℤ) ∣ 1)) h21

/-- Left `Submodule` of `Matrix (Fin 2) (Fin 2) ℤ` consisting of matrices whose second column
(`j = 1`) vanishes identically. -/
def firstColZeroLeftSubmodule :
    Submodule (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | ∀ i, A i 1 = 0}
  zero_mem' _ := rfl
  add_mem' hA hB i := by simp [hA i, hB i]
  smul_mem' M {A} hA i := by
    change (M * A) i 1 = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by simp [hA k]

/-- Characterization of membership in `firstColZeroLeftSubmodule`. -/
@[simp, grind =]
theorem mem_firstColZeroLeftSubmodule (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ∈ firstColZeroLeftSubmodule ↔ ∀ i, A i 1 = 0 :=
  Iff.rfl

/-- Over `R = Matrix (Fin 2) (Fin 2) ℤ`, there exists a left ideal `L : Submodule R R` that is not
closed under the opposite right action of `Rᵐᵒᵖ`, strictly separating `Submodule R R` from
`Subbimodule R R R`. -/
theorem exists_leftSubmodule_not_right_op_smul_mem :
    ∃ (L : Submodule (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))
      (X S : Matrix (Fin 2) (Fin 2) ℤ),
      X ∈ L ∧ MulOpposite.op S • X ∉ L := by
  refine ⟨firstColZeroLeftSubmodule, mat2Int 1 0 0 0, mat2Int 0 1 0 0, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro hmem
    have h01 : (mat2Int 1 0 0 0 * mat2Int 0 1 0 0) 0 1 = 0 := hmem 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h01
    exact (by decide :
      mat2Int 1 0 0 0 0 0 * mat2Int 0 1 0 0 0 1 +
        mat2Int 1 0 0 0 0 1 * mat2Int 0 1 0 0 1 1 ≠ 0) h01

end Subbimodule

/-!
## Mixed Right-Left Associativity: Source Discrepancy and Repaired Scalar Tower
-/

section RightLeftScalarTower

/-- The literal right-action macro `a <• b := MulOpposite.op a • b` written inline in the source
discussion of mixed right-left associativity (evaluating to `b * a` on a monoid rather than
`a * b`). -/
@[expose]
def literalRightSMul {α β : Type*} [SMul αᵐᵒᵖ β] (a : α) (b : β) : β :=
  MulOpposite.op a • b

/-- Unfolding lemma for `literalRightSMul`. -/
@[simp, grind =]
theorem literalRightSMul_apply {α β : Type*} [SMul αᵐᵒᵖ β] (a : α) (b : β) :
    literalRightSMul a b = MulOpposite.op a • b :=
  rfl

/-- On any monoid `M`, the literal identity `literalRightSMul a b • c = a • (b • c)` holds for all
`a, b, c : M` if and only if `M` is commutative. -/
theorem forall_literalRightSMul_assoc_iff_comm {M : Type*} [Monoid M] :
    (∀ a b c : M, literalRightSMul a b • c = a • (b • c)) ↔ ∀ a b : M, a * b = b * a := by
  constructor
  · intro h a b
    have h1 := h b a 1
    simpa [literalRightSMul, smul_eq_mul] using h1
  · intro hcomm a b c
    change (b * a) * c = a * (b * c)
    rw [hcomm b a, mul_assoc]

/-- Concrete counterexample on the non-commutative permutation group `Equiv.Perm (Fin 3)` showing
that `literalRightSMul a b • c = a • (b • c)` fails. -/
theorem exists_perm_literalRightSMul_assoc_ne :
    ∃ a b c : Equiv.Perm (Fin 3), literalRightSMul a b • c ≠ a • (b • c) := by
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨σ₁, σ₂, 1, ?_⟩
  intro h
  have h0 : (literalRightSMul σ₁ σ₂ • (1 : Equiv.Perm (Fin 3))) 0 =
      (σ₁ • (σ₂ • (1 : Equiv.Perm (Fin 3)))) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  exact (by decide : (literalRightSMul σ₁ σ₂ • (1 : Equiv.Perm (Fin 3))) 0 ≠
    (σ₁ • (σ₂ • (1 : Equiv.Perm (Fin 3)))) 0) h0

/-- Concrete counterexample on the non-commutative matrix monoid `Matrix (Fin 2) (Fin 2) ℤ`
showing that `literalRightSMul a b • c = a • (b • c)` fails. -/
theorem exists_matrix_literalRightSMul_assoc_ne :
    ∃ a b c : Matrix (Fin 2) (Fin 2) ℤ, literalRightSMul a b • c ≠ a • (b • c) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := mat2Int 0 1 0 0
  let B : Matrix (Fin 2) (Fin 2) ℤ := mat2Int 0 0 1 0
  refine ⟨A, B, 1, ?_⟩
  intro h
  have hmat : (B * A) * (1 : Matrix (Fin 2) (Fin 2) ℤ) =
      A * (B * (1 : Matrix (Fin 2) (Fin 2) ℤ)) := h
  have h00 : (B * A) 0 0 = (A * B) 0 0 := by
    simpa only [mul_one] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hmat
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  exact (by decide : B 0 0 * A 0 0 + B 0 1 * A 1 0 ≠ A 0 0 * B 0 0 + A 0 1 * B 1 0) h00

/-- Compatibility typeclass expressing mixed right-left scalar associativity
`(MulOpposite.op b • a) • c = a • (b • c)`, i.e., `(a <• b) •> c = a •> (b •> c)` under
`RightActions` where `a <• b = MulOpposite.op b • a`. -/
class IsRightLeftScalarTower (M N α : Type*) [SMul Nᵐᵒᵖ M] [SMul N α] [SMul M α] : Prop where
  /-- A right `N`-action on `M` followed by a left `M`-action on `α` associates with the left
  `N`-action on `α`. -/
  op_smul_smul : ∀ (a : M) (b : N) (c : α), (MulOpposite.op b • a) • c = a • (b • c)

/-- Mixed right-left associativity `(MulOpposite.op b • a) • c = a • (b • c)`. -/
theorem op_smul_smul_assoc {M N α : Type*} [SMul Nᵐᵒᵖ M] [SMul N α] [SMul M α]
    [IsRightLeftScalarTower M N α] (a : M) (b : N) (c : α) :
    (MulOpposite.op b • a) • c = a • (b • c) :=
  IsRightLeftScalarTower.op_smul_smul a b c

section ScopedNotation

open scoped RightActions

/-- Mixed right-left associativity written in `RightActions` notation:
`(a <• b) •> c = a •> (b •> c)`. -/
theorem right_left_smul_assoc {M N α : Type*} [SMul Nᵐᵒᵖ M] [SMul N α] [SMul M α]
    [IsRightLeftScalarTower M N α] (a : M) (b : N) (c : α) :
    (a <• b) •> c = a •> (b •> c) :=
  IsRightLeftScalarTower.op_smul_smul a b c

end ScopedNotation

/-- Induced right action of a submonoid `S : Submonoid M` on any `α` carrying `[MulAction Mᵐᵒᵖ α]`,
pulled back along `S.mopMulEquivOp : Sᵐᵒᵖ ≃* S.op`. -/
scoped instance instMulActionSubmonoidMop {M α : Type*} [Monoid M] [MulAction Mᵐᵒᵖ α]
    (S : Submonoid M) : MulAction Sᵐᵒᵖ α :=
  MulAction.compHom α S.mopMulEquivOp.toMonoidHom

/-- Right scalar multiplication by `b : S` for `S : Submonoid M` reduces to right scalar
multiplication by `(b : M)`. -/
@[simp, grind =]
theorem submonoid_op_smul_def {M α : Type*} [Monoid M] [MulAction Mᵐᵒᵖ α]
    {S : Submonoid M} (b : S) (a : α) :
    MulOpposite.op b • a = MulOpposite.op (b : M) • a :=
  rfl

/-- First mixed-associativity family: `(M, M, M)` for any (possibly non-commutative) semigroup `M`
(and hence any `Monoid M`). -/
instance instIsRightLeftScalarTowerSelf {M : Type*} [Semigroup M] :
    IsRightLeftScalarTower M M M where
  op_smul_smul a b c := mul_assoc a b c

/-- Second mixed-associativity family: `(M, S, M)` where `M` is a monoid and `S : Submonoid M` is
any submonoid acting on `M` from the right on the first factor and from the left on the third. -/
instance instIsRightLeftScalarTowerSubmonoid {M : Type*} [Monoid M] (S : Submonoid M) :
    IsRightLeftScalarTower M S M where
  op_smul_smul a b c := mul_assoc a (b : M) c

/-- Third mixed-associativity family: coordinatewise propagation `(M, N, ι → α)` from
`IsRightLeftScalarTower M N α` (recovering `(M, M, ι → M)` for any `[Monoid M]`). -/
instance instIsRightLeftScalarTowerPi {ι M N α : Type*} [SMul Nᵐᵒᵖ M] [SMul N α] [SMul M α]
    [IsRightLeftScalarTower M N α] : IsRightLeftScalarTower M N (ι → α) where
  op_smul_smul a b c := funext fun i => op_smul_smul_assoc a b (c i)

section CoordinateVectorExample

open scoped RightActions

/-- Coordinate-vector specialization `(a <• b) •> c = a •> (b •> c)` for `[Monoid M]`,
`a b : M`, and `c : ι → M`. -/
theorem right_left_smul_pi_monoid {ι M : Type*} [Monoid M] (a b : M) (c : ι → M) :
    (a <• b) •> c = a •> (b •> c) :=
  right_left_smul_assoc a b c

end CoordinateVectorExample

/-- The submonoid of upper-triangular `2 × 2` integer matrices (`A 1 0 = 0`). -/
def upperTriangularMatrixSubmonoid : Submonoid (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | A 1 0 = 0}
  one_mem' := Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    simp

/-- Membership characterization for `upperTriangularMatrixSubmonoid`. -/
@[simp, grind =]
theorem mem_upperTriangularMatrixSubmonoid (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ∈ upperTriangularMatrixSubmonoid ↔ A 1 0 = 0 :=
  Iff.rfl

/-- Joint non-commutative intended-domain witness on `M = Matrix (Fin 2) (Fin 2) ℤ`,
`S = upperTriangularMatrixSubmonoid`, and `ι = Fin 3`: `S` is a proper non-trivial
non-commutative submonoid (`S ≠ ⊥`, `S ≠ ⊤`, `∃ x y : S, x * y ≠ y * x`), and all three
`IsRightLeftScalarTower` families (`(M, M, M)`, `(M, S, M)`, and `(M, M, Fin 3 → M)`) hold
simultaneously. -/
theorem upperTriangularMatrixSubmonoid_noncomm_proper_witness :
    upperTriangularMatrixSubmonoid ≠ ⊥ ∧
    upperTriangularMatrixSubmonoid ≠ ⊤ ∧
    (∃ x y : upperTriangularMatrixSubmonoid, x * y ≠ y * x) ∧
    IsRightLeftScalarTower (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
      (Matrix (Fin 2) (Fin 2) ℤ) ∧
    IsRightLeftScalarTower (Matrix (Fin 2) (Fin 2) ℤ) upperTriangularMatrixSubmonoid
      (Matrix (Fin 2) (Fin 2) ℤ) ∧
    IsRightLeftScalarTower (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
      (Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) := by
  let X : Matrix (Fin 2) (Fin 2) ℤ := mat2Int 2 0 0 1
  let Y : Matrix (Fin 2) (Fin 2) ℤ := mat2Int 1 1 0 1
  have hX : X ∈ upperTriangularMatrixSubmonoid := rfl
  have hY : Y ∈ upperTriangularMatrixSubmonoid := rfl
  refine ⟨?_, ?_, ?_, inferInstance, inferInstance, inferInstance⟩
  · intro hbot
    have hX1 : X ∈ (⊥ : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) := hbot ▸ hX
    rw [Submonoid.mem_bot] at hX1
    have h00 : X 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) hX1
    rw [Matrix.one_apply_eq] at h00
    exact (by decide : X 0 0 ≠ 1) h00
  · intro htop
    have hZ : mat2Int 0 0 1 0 ∈ upperTriangularMatrixSubmonoid := by
      rw [htop]
      exact Submonoid.mem_top _
    exact one_ne_zero hZ
  · refine ⟨⟨X, hX⟩, ⟨Y, hY⟩, ?_⟩
    intro hcomm
    have hval : X * Y = Y * X := congrArg Subtype.val hcomm
    have h01 : (X * Y) 0 1 = (Y * X) 0 1 :=
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 1) hval
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    exact (by decide : X 0 0 * Y 0 1 + X 0 1 * Y 1 1 ≠ Y 0 0 * X 0 1 + Y 0 1 * X 1 1) h01

end RightLeftScalarTower

/-!
## Further Diamond Definitional Alignment for Prime-Ring Algebras
-/

section FurtherAlgebraAlignment

/-- Every semiring `R` has at most one `ℕ`-algebra structure. -/
theorem algebra_nat_subsingleton (R : Type*) [Semiring R] : Subsingleton (Algebra ℕ R) :=
  inferInstance

/-- Canonical `Unique (Algebra ℕ R)` structure on any `Semiring R`. -/
@[instance_reducible]
def uniqueAlgebraNat (R : Type*) [Semiring R] : Unique (Algebra ℕ R) where
  default := Semiring.toNatAlgebra
  uniq a := Subsingleton.elim a _

/-- Every ring `R` has at most one `ℤ`-algebra structure. -/
theorem algebra_int_subsingleton (R : Type*) [Ring R] : Subsingleton (Algebra ℤ R) :=
  inferInstance

/-- Canonical `Unique (Algebra ℤ R)` structure on any `Ring R`. -/
@[instance_reducible]
def uniqueAlgebraInt (R : Type*) [Ring R] : Unique (Algebra ℤ R) where
  default := Ring.toIntAlgebra R
  uniq a := Subsingleton.elim a _

/-- Every semiring `R` has at most one `ℚ`-algebra structure. -/
theorem algebra_rat_subsingleton (R : Type*) [Semiring R] : Subsingleton (Algebra ℚ R) :=
  inferInstance

/-- Canonical `Unique (Algebra ℚ R)` structure on any characteristic-zero `DivisionRing R`. -/
@[instance_reducible]
def uniqueAlgebraRat (R : Type*) [DivisionRing R] [CharZero R] : Unique (Algebra ℚ R) where
  default := DivisionRing.toRatAlgebra
  uniq a := Subsingleton.elim a _

/-- Characteristic-zero sharpness: no division ring of positive characteristic `p ≠ 0` admits a
`ℚ`-algebra structure. -/
theorem isEmpty_algebra_rat_of_charP {R : Type*} [DivisionRing R] {p : ℕ} [CharP R p]
    (hp : p ≠ 0) : IsEmpty (Algebra ℚ R) := by
  refine ⟨fun inst => ?_⟩
  let f : ℚ →+* R := @algebraMap ℚ R _ _ inst
  have hcast : f (p : ℚ) = 0 := by
    rw [map_natCast, CharP.cast_eq_zero R p]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = f 1 := f.map_one.symm
      _ = f ((p : ℚ) * (p : ℚ)⁻¹) := by rw [mul_inv_cancel₀ hpq]
      _ = f (p : ℚ) * f (p : ℚ)⁻¹ := f.map_mul _ _
      _ = 0 := by rw [hcast, zero_mul]
  exact one_ne_zero h1

/-- Concrete positive-characteristic sharpness witness: the finite field `ZMod 2` admits no
`ℚ`-algebra structure. -/
theorem isEmpty_algebra_rat_zmod_two : IsEmpty (Algebra ℚ (ZMod 2)) :=
  isEmpty_algebra_rat_of_charP (p := 2) (by decide)

/-- In Lean 4, `algebraMap ℕ R` is definitionally `Nat.cast` via `Semiring.natCast`. -/
theorem natAlgebra_algebraMap_eq_natCast_rfl {R : Type*} [Semiring R] (n : ℕ) :
    algebraMap ℕ R n = (n : R) :=
  rfl

/-- In Lean 4, `algebraMap ℤ R` is definitionally `Int.cast` via `Ring.intCast`. -/
theorem intAlgebra_algebraMap_eq_intCast_rfl {R : Type*} [Ring R] (z : ℤ) :
    algebraMap ℤ R z = (z : R) :=
  rfl

/-- In Lean 4, `algebraMap ℚ R` on a characteristic-zero division ring is definitionally
`Rat.cast` via `DivisionRing.ratCast`. -/
theorem ratAlgebra_algebraMap_eq_ratCast_rfl {R : Type*} [DivisionRing R] [CharZero R] (q : ℚ) :
    algebraMap ℚ R q = (q : R) :=
  rfl

/-- Definitional alignment (`rfl`) of `Semiring.toNatAlgebra` and `Pi.algebra` on `ι → R`,
achieved in Lean 4 via the embedded `Semiring.natCast` data field. -/
theorem natAlgebra_pi_rfl {ι R : Type*} [Semiring R] :
    (Semiring.toNatAlgebra : Algebra ℕ (ι → R)) = Pi.algebra _ _ :=
  rfl

/-- Definitional alignment (`rfl`) of `Ring.toIntAlgebra` and `Pi.algebra` on `ι → R`, achieved
in Lean 4 via the embedded `Ring.intCast` data field. -/
theorem intAlgebra_pi_rfl {ι R : Type*} [Ring R] :
    Ring.toIntAlgebra (ι → R) = Pi.algebra _ _ :=
  rfl

end FurtherAlgebraAlignment

end Papers.arxiv_2108_10700
