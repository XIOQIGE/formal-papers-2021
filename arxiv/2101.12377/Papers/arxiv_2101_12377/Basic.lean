module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mafoya Landry Dassoundo, Sergei Silvestrov,
   "Nearly associative and nearly Hom-associative algebras and bialgebras", arXiv:2101.12377,
   https://arxiv.org/abs/2101.12377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped NonUnitalAlgEquiv

/-!
# Nearly Associative Algebras: Basic Definitions, Examples, and Lie-Admissibility

Formalization under standard Lean axioms of Section 2 (`\label{section1}`) of
Mafoya Landry Dassoundo and Sergei Silvestrov, *Nearly associative and nearly Hom-associative
algebras and bialgebras* (`arXiv:2101.12377`).

We formalize nearly associative magmas, rings, and bilinear multiplications satisfying
$x \cdot (y \cdot z) = (z \cdot x) \cdot y$, two-dimensional structure-constants examples, a
five-dimensional non-associative and non-commutative nearly associative algebra, general diagonal
(evolution) algebras with a sharp basis criterion for nearly associativity and analysis of the
three-dimensional tables, Lie-admissibility and the underlying commutator Lie algebra
$\mathcal{G}(A)$, left and right multiplication operator identities, and anti-flexible
(center-symmetric) algebras.

## Main declarations

- `IsNearlyAssociative`, `IsNearlyAssociative.mul_mul`, `IsNearlyAssociativeBilin`,
  `isNearlyAssociativeBilin_mul_iff`, `isNearlyAssociative_iff_basis`
- `FiveDimNonAssocAlg`, `fiveDimNonAssocAlg_not_mul_assoc`, `fiveDimNonAssocAlg_not_mul_comm`
- `twoDimExample1`, `twoDimExample2`
- `mul_comm_of_basis_mul_eq_zero`, `isNearlyAssociative_iff_of_basis_mul_eq_zero`,
  `DiagonalThreeDimAlg`, `threeDimTable1`, `threeDimTable2`, `threeDimTable3`,
  `not_isNearlyAssociative_threeDimTable1`, `not_isNearlyAssociative_threeDimTable2`,
  `not_isNearlyAssociative_threeDimTable3`, `validThreeDimExample`
- `IsNearlyAssociative.associator_cyclic_sum_eq_zero`, `IsNearlyAssociative.jacobi_commutator`,
  `IsNearlyAssociative.toLieAdmissibleRing`, `IsNearlyAssociative.toLieAdmissibleAlgebra`,
  `UnderlyingLie`
- `leftMulOp`, `rightMulOp`, `IsNearlyAssociative.leftMulOp_comp_leftMulOp`,
  `IsNearlyAssociative.leftMulOp_comp_rightMulOp`, `IsNearlyAssociative.rightMulOp_comp_leftMulOp`
- `IsAntiFlexible`, `isAntiFlexible_iff_associator_symm`, `IsAntiFlexible.toLieAdmissibleRing`,
  `IsAntiFlexible.toLieAdmissibleAlgebra`, `IsNearlyAssociative.isAntiFlexible_of_mul_comm`,
  `ThreeDimAntiFlexibleAlg`

## Source correspondence

- Section 2 (`\label{section1}`, lines 605–726 of `main.tex`):
  - Definition 2.1 (`\label{eq_identity}`, lines 611–616): `IsNearlyAssociative`,
    `IsNearlyAssociativeBilin`, `isNearlyAssociativeBilin_mul_iff`.
  - Example 2.2 (lines 617–628): `twoDimExample1`, `instIsNearlyAssociativeTwoDimExample1`,
    `twoDimExample2`, `instIsNearlyAssociativeTwoDimExample2`.
  - Example 2.3 (lines 629–654): `DiagonalThreeDimAlg`, `threeDimTable1`, `threeDimTable2`,
    `threeDimTable3`, `not_isNearlyAssociative_threeDimTable1`,
    `not_isNearlyAssociative_threeDimTable2`, `not_isNearlyAssociative_threeDimTable3`,
    `isNearlyAssociative_iff_of_basis_mul_eq_zero`, `DiagonalThreeDimAlg.isNearlyAssociative_iff`,
    `validThreeDimExample`.
  - Definition 2.4 & line 667 (lines 656–667): Mathlib's `LieAdmissibleRing` and
    `LieAdmissibleAlgebra`, `UnderlyingLie`, `IsAntiFlexible.toLieAdmissibleRing`.
  - Proposition 2.5 (`\label{prop_Lie_adm}`, lines 669–685):
    `IsNearlyAssociative.jacobi_commutator`, `IsNearlyAssociative.toLieAdmissibleRing`,
    `IsNearlyAssociative.toLieAdmissibleAlgebra`, `UnderlyingLie.instLieRing`,
    `UnderlyingLie.instLieAlgebra`.
  - Remark 2.6 (lines 687–698): `leftMulOp`, `rightMulOp`,
    `IsNearlyAssociative.leftMulOp_comp_leftMulOp`,
    `IsNearlyAssociative.leftMulOp_comp_rightMulOp`,
    `IsNearlyAssociative.rightMulOp_comp_leftMulOp`.
  - Definition 2.7 (`\label{eq_associative}`, `\label{eq_associative_ass}`, lines 699–711):
    `IsAntiFlexible`, `isAntiFlexible_iff_associator_symm`.
  - Proposition 2.8 (lines 713–725): `IsNearlyAssociative.isAntiFlexible_of_mul_comm`,
    `instIsAntiFlexibleOfCommNearlyAssoc`.

## Formalization notes

- In Example 2.3 (`main.tex`, lines 629–654 of `arXiv:2101.12377`), none of the three
  three-dimensional diagonal multiplication tables satisfies $x \cdot (y \cdot z) =
  (z \cdot x) \cdot y$ over a field of characteristic zero: taking $(x, y, z) = (e_1, e_2, e_1)$
  gives $e_1 \cdot (e_2 \cdot e_1) = 0$, whereas $(e_1 \cdot e_1) \cdot e_2 = e_2 \cdot e_2 \neq 0$
  in all three tables (`not_isNearlyAssociative_threeDimTable1`,
  `not_isNearlyAssociative_threeDimTable2`, `not_isNearlyAssociative_threeDimTable3`). By
  `isNearlyAssociative_iff_of_basis_mul_eq_zero`, an algebra with basis $(b_i)$ satisfying
  $b_i \cdot b_j = 0$ for $i \neq j$ is nearly associative if and only if
  $(b_i \cdot b_i) \cdot b_j = 0$ and $b_j \cdot (b_i \cdot b_i) = 0$ for all $i \neq j$, as
  illustrated by `validThreeDimExample`.
-/

@[expose] public section

namespace Papers.arxiv_2101_12377

/-! ### 1. Nearly associative magmas, rings, and bilinear maps -/

/-- A magma `(A, *)` is nearly associative if `x * (y * z) = (z * x) * y` for all `x, y, z : A`. -/
class IsNearlyAssociative (A : Type*) [Mul A] : Prop where
  /-- Defining identity `x * (y * z) = (z * x) * y` of a nearly associative multiplication. -/
  nearly_assoc : ∀ x y z : A, x * (y * z) = (z * x) * y

section Mul
variable {A B : Type*} [Mul A] [Mul B]

@[simp, grind =] theorem isNearlyAssociative_iff :
    IsNearlyAssociative A ↔ ∀ x y z : A, x * (y * z) = (z * x) * y :=
  ⟨fun h ↦ h.nearly_assoc, fun h ↦ ⟨h⟩⟩

/-- In a nearly associative magma, `x * (y * z) = (z * x) * y`. -/
theorem IsNearlyAssociative.mul_mul [IsNearlyAssociative A] (x y z : A) :
    x * (y * z) = (z * x) * y := IsNearlyAssociative.nearly_assoc x y z

/-- Nearly associativity is invariant under multiplicative equivalence. -/
theorem isNearlyAssociative_mulEquiv_congr (e : A ≃* B) :
    IsNearlyAssociative A ↔ IsNearlyAssociative B := by
  simp only [isNearlyAssociative_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ e.injective ?_⟩
  · simpa only [map_mul, MulEquiv.apply_symm_apply] using
      congrArg e (h (e.symm x) (e.symm y) (e.symm z))
  · simpa only [map_mul] using h (e x) (e y) (e z)

end Mul

/-- Nearly associativity is invariant under non-unital algebra equivalence. -/
theorem isNearlyAssociative_algEquiv_congr {R A B : Type*}
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B]
    (e : A ≃ₙₐ[R] B) : IsNearlyAssociative A ↔ IsNearlyAssociative B :=
  isNearlyAssociative_mulEquiv_congr e.toMulEquiv

/-- Every commutative semigroup is nearly associative. -/
instance instIsNearlyAssociativeOfCommSemigroup {A : Type*} [CommSemigroup A] :
    IsNearlyAssociative A where
  nearly_assoc x y z := by
    rw [← mul_assoc, mul_comm (x * y) z, ← mul_assoc, mul_comm z x, mul_assoc]

section Bilin
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- An `R`-bilinear multiplication `μ : A →ₗ[R] A →ₗ[R] A` is nearly associative if
`μ x (μ y z) = μ (μ z x) y` for all `x, y, z : A`. -/
def IsNearlyAssociativeBilin (μ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y z : A, μ x (μ y z) = μ (μ z x) y

/-- Definitional unfolding of `IsNearlyAssociativeBilin`. -/
theorem isNearlyAssociativeBilin_def (μ : A →ₗ[R] A →ₗ[R] A) :
    IsNearlyAssociativeBilin μ = (∀ x y z : A, μ x (μ y z) = μ (μ z x) y) := rfl

@[simp, grind =] theorem isNearlyAssociativeBilin_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    IsNearlyAssociativeBilin μ ↔ ∀ x y z : A, μ x (μ y z) = μ (μ z x) y := Iff.rfl

end Bilin

section BasisCriterion
variable {R A ι : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- For a non-unital `R`-algebra `A`, the bilinear multiplication map `LinearMap.mul R A` is nearly
associative if and only if `A` satisfies `IsNearlyAssociative`. -/
theorem isNearlyAssociativeBilin_mul_iff :
    IsNearlyAssociativeBilin (LinearMap.mul R A) ↔ IsNearlyAssociative A := by
  simp only [isNearlyAssociativeBilin_iff, isNearlyAssociative_iff, LinearMap.mul_apply']

/-- A non-unital `R`-algebra equipped with an `R`-basis `b` is nearly associative if and only if
`b i * (b j * b k) = (b k * b i) * b j` holds on all basis triples. -/
theorem isNearlyAssociative_iff_basis (b : Module.Basis ι R A) :
    IsNearlyAssociative A ↔ ∀ i j k : ι, b i * (b j * b k) = (b k * b i) * b j := by
  refine ⟨fun _ i j k ↦ IsNearlyAssociative.mul_mul (b i) (b j) (b k), fun hb ↦ ⟨fun x y z ↦ ?_⟩⟩
  let μ := LinearMap.mul R A
  have h₁ : ∀ i j : ι, (μ (b i)).comp (μ (b j)) = (μ.flip (b j)).comp (μ.flip (b i)) :=
    fun i j ↦ b.ext fun k ↦ hb i j k
  have h₂ : ∀ (i : ι) (w : A), (μ (b i)).comp (μ.flip w) = μ (w * b i) :=
    fun i w ↦ b.ext fun j ↦ DFunLike.congr_fun (h₁ i j) w
  have h₃ : ∀ v w : A, μ.flip (v * w) = (μ.flip v).comp (μ w) :=
    fun v w ↦ b.ext fun i ↦ DFunLike.congr_fun (h₂ i w) v
  exact DFunLike.congr_fun (h₃ y z) x

end BasisCriterion

/-! ### 2. Five-dimensional non-associative, non-commutative nearly associative algebra -/

/-- Five-dimensional algebra carrier over `R` with basis `(e₀, e₁, e₂, e₃, e₄)` and nonzero basis
products `e₀ * e₁ = e₂`, `e₂ * e₀ = e₃`, `e₀ * e₀ = e₄`, `e₁ * e₄ = e₃`. -/
@[ext]
structure FiveDimNonAssocAlg (R : Type*) where
  /-- Coordinate vector with respect to the standard basis of `R⁵`. -/
  coords : Fin 5 → R

namespace FiveDimNonAssocAlg

section CommRing
variable {R : Type*} [CommRing R]

/-- Zero element of `FiveDimNonAssocAlg R`. -/
instance instZero : Zero (FiveDimNonAssocAlg R) := ⟨⟨0⟩⟩
/-- Addition on `FiveDimNonAssocAlg R`. -/
instance instAdd : Add (FiveDimNonAssocAlg R) := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
/-- Negation on `FiveDimNonAssocAlg R`. -/
instance instNeg : Neg (FiveDimNonAssocAlg R) := ⟨fun u ↦ ⟨-u.coords⟩⟩
/-- Subtraction on `FiveDimNonAssocAlg R`. -/
instance instSub : Sub (FiveDimNonAssocAlg R) := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
/-- Scalar multiplication by `R` on `FiveDimNonAssocAlg R`. -/
instance instSMul : SMul R (FiveDimNonAssocAlg R) := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
/-- Bilinear multiplication on `FiveDimNonAssocAlg R` defined by `e₀ * e₁ = e₂`, `e₂ * e₀ = e₃`,
`e₀ * e₀ = e₄`, and `e₁ * e₄ = e₃`. -/
instance instMul : Mul (FiveDimNonAssocAlg R) :=
  ⟨fun u v ↦ ⟨![0, 0, u.coords 0 * v.coords 1,
    u.coords 2 * v.coords 0 + u.coords 1 * v.coords 4, u.coords 0 * v.coords 0]⟩⟩

@[simp, grind =] theorem zero_coords (i : Fin 5) : (0 : FiveDimNonAssocAlg R).coords i = 0 := rfl
@[simp, grind =] theorem add_coords (u v : FiveDimNonAssocAlg R) (i : Fin 5) :
    (u + v).coords i = u.coords i + v.coords i := rfl
@[simp, grind =] theorem neg_coords (u : FiveDimNonAssocAlg R) (i : Fin 5) :
    (-u).coords i = -u.coords i := rfl
@[simp, grind =] theorem sub_coords (u v : FiveDimNonAssocAlg R) (i : Fin 5) :
    (u - v).coords i = u.coords i - v.coords i := rfl
@[simp, grind =] theorem smul_coords (r : R) (u : FiveDimNonAssocAlg R) (i : Fin 5) :
    (r • u).coords i = r * u.coords i := rfl
@[simp, grind =] theorem mul_coords_zero (u v : FiveDimNonAssocAlg R) :
    (u * v).coords 0 = 0 := rfl
@[simp, grind =] theorem mul_coords_one (u v : FiveDimNonAssocAlg R) :
    (u * v).coords 1 = 0 := rfl
@[simp, grind =] theorem mul_coords_two (u v : FiveDimNonAssocAlg R) :
    (u * v).coords 2 = u.coords 0 * v.coords 1 := rfl
@[simp, grind =] theorem mul_coords_three (u v : FiveDimNonAssocAlg R) :
    (u * v).coords 3 = u.coords 2 * v.coords 0 + u.coords 1 * v.coords 4 := rfl
@[simp, grind =] theorem mul_coords_four (u v : FiveDimNonAssocAlg R) :
    (u * v).coords 4 = u.coords 0 * v.coords 0 := rfl

/-- Non-unital non-associative ring structure on `FiveDimNonAssocAlg R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (FiveDimNonAssocAlg R) where
  add_assoc _ _ _ := (by ext i; exact add_assoc _ _ _)
  zero_add _ := (by ext i; exact zero_add _); add_zero _ := (by ext i; exact add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec; add_comm _ _ := (by ext i; exact add_comm _ _)
  neg_add_cancel _ := (by ext i; exact neg_add_cancel _)
  sub_eq_add_neg _ _ := (by ext i; exact sub_eq_add_neg _ _)
  left_distrib _ _ _ := (by ext i; fin_cases i <;> simp <;> ring)
  right_distrib _ _ _ := (by ext i; fin_cases i <;> simp <;> ring)
  zero_mul _ := (by ext i; fin_cases i <;> simp); mul_zero _ := (by ext i; fin_cases i <;> simp)

/-- `R`-module structure on `FiveDimNonAssocAlg R`. -/
instance instModule : Module R (FiveDimNonAssocAlg R) where
  one_smul _ := (by ext i; exact one_mul _); mul_smul _ _ _ := (by ext i; exact mul_assoc _ _ _)
  smul_zero _ := (by ext i; exact mul_zero _); smul_add _ _ _ := (by ext i; exact mul_add _ _ _)
  add_smul _ _ _ := (by ext i; exact add_mul _ _ _); zero_smul _ := (by ext i; exact zero_mul _)

/-- Left scalar associativity on `FiveDimNonAssocAlg R`. -/
instance instIsScalarTower : IsScalarTower R (FiveDimNonAssocAlg R) (FiveDimNonAssocAlg R) where
  smul_assoc _ _ _ := by ext i; fin_cases i <;> simp <;> ring
/-- Right scalar commutativity on `FiveDimNonAssocAlg R`. -/
instance instSMulCommClass : SMulCommClass R (FiveDimNonAssocAlg R) (FiveDimNonAssocAlg R) where
  smul_comm _ _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- Standard basis element `eᵢ` of `FiveDimNonAssocAlg R`. -/
def basisVec (i : Fin 5) : FiveDimNonAssocAlg R := ⟨fun j ↦ if j = i then 1 else 0⟩

@[simp, grind =] theorem basisVec_coords (i j : Fin 5) :
    (basisVec i : FiveDimNonAssocAlg R).coords j = if j = i then 1 else 0 := rfl

/-- Standard `R`-basis of `FiveDimNonAssocAlg R`. -/
noncomputable def stdBasis : Module.Basis (Fin 5) R (FiveDimNonAssocAlg R) :=
  Module.Basis.ofEquivFun
    { toFun := coords, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- `FiveDimNonAssocAlg R` is nearly associative over every commutative ring `R`. -/
instance instIsNearlyAssociative : IsNearlyAssociative (FiveDimNonAssocAlg R) where
  nearly_assoc x y z := by ext i; (fin_cases i <;> simp); ring

end CommRing

/-- Over any field `F`, `FiveDimNonAssocAlg F` has dimension `5`. -/
theorem finrank_eq_five (F : Type*) [Field F] :
    Module.finrank F (FiveDimNonAssocAlg F) = 5 := by
  rw [Module.finrank_eq_card_basis (stdBasis (R := F)), Fintype.card_fin]

end FiveDimNonAssocAlg

/-- Over any nontrivial commutative ring `R`, `FiveDimNonAssocAlg R` is not associative. -/
theorem fiveDimNonAssocAlg_not_mul_assoc {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∀ x y z : FiveDimNonAssocAlg R, (x * y) * z = x * (y * z) := by
  intro hassoc
  have h := congrArg (fun u ↦ u.coords 3)
    (hassoc (FiveDimNonAssocAlg.basisVec 0) (FiveDimNonAssocAlg.basisVec 1)
      (FiveDimNonAssocAlg.basisVec 0))
  simp at h

/-- Over any nontrivial commutative ring `R`, `FiveDimNonAssocAlg R` is not commutative. -/
theorem fiveDimNonAssocAlg_not_mul_comm {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∀ x y : FiveDimNonAssocAlg R, x * y = y * x := by
  intro hcomm
  have h := congrArg (fun u ↦ u.coords 2)
    (hcomm (FiveDimNonAssocAlg.basisVec 0) (FiveDimNonAssocAlg.basisVec 1))
  simp at h

/-! ### 3. Two-dimensional examples -/

/-- Structure-constants matrix of the two-dimensional nearly associative algebra with
`e₁ * e₁ = e₁ + e₂` and all other basis products equal to `0`. -/
def twoDimExample1 (R : Type*) [Zero R] [One R] : TwoDimAlgebra.StructMatrix R :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0⟩

section TwoDimExample1
variable {R : Type*}

@[simp, grind =] theorem twoDimExample1_α₁ [Zero R] [One R] : (twoDimExample1 R).α₁ = 1 := rfl
@[simp, grind =] theorem twoDimExample1_α₂ [Zero R] [One R] : (twoDimExample1 R).α₂ = 0 := rfl
@[simp, grind =] theorem twoDimExample1_α₃ [Zero R] [One R] : (twoDimExample1 R).α₃ = 0 := rfl
@[simp, grind =] theorem twoDimExample1_α₄ [Zero R] [One R] : (twoDimExample1 R).α₄ = 0 := rfl
@[simp, grind =] theorem twoDimExample1_β₁ [Zero R] [One R] : (twoDimExample1 R).β₁ = 1 := rfl
@[simp, grind =] theorem twoDimExample1_β₂ [Zero R] [One R] : (twoDimExample1 R).β₂ = 0 := rfl
@[simp, grind =] theorem twoDimExample1_β₃ [Zero R] [One R] : (twoDimExample1 R).β₃ = 0 := rfl
@[simp, grind =] theorem twoDimExample1_β₄ [Zero R] [One R] : (twoDimExample1 R).β₄ = 0 := rfl

section CommRing
variable [CommRing R]

/-- In `(twoDimExample1 R).Alg`, `e₁ * e₁ = e₁ + e₂`. -/
theorem twoDimExample1_e₁_mul_e₁ :
    (twoDimExample1 R).e₁ * (twoDimExample1 R).e₁ =
      (twoDimExample1 R).e₁ + (twoDimExample1 R).e₂ := by ext <;> simp
/-- In `(twoDimExample1 R).Alg`, `e₁ * e₂ = 0`. -/
theorem twoDimExample1_e₁_mul_e₂ :
    (twoDimExample1 R).e₁ * (twoDimExample1 R).e₂ = 0 := by ext <;> simp
/-- In `(twoDimExample1 R).Alg`, `e₂ * e₁ = 0`. -/
theorem twoDimExample1_e₂_mul_e₁ :
    (twoDimExample1 R).e₂ * (twoDimExample1 R).e₁ = 0 := by ext <;> simp
/-- In `(twoDimExample1 R).Alg`, `e₂ * e₂ = 0`. -/
theorem twoDimExample1_e₂_mul_e₂ :
    (twoDimExample1 R).e₂ * (twoDimExample1 R).e₂ = 0 := by ext <;> simp
/-- The two-dimensional algebra `(twoDimExample1 R).Alg` is nearly associative. -/
instance instIsNearlyAssociativeTwoDimExample1 : IsNearlyAssociative (twoDimExample1 R).Alg where
  nearly_assoc x y z := by ext <;> simp <;> ring

end CommRing
end TwoDimExample1

/-- Structure-constants matrix of the two-dimensional nearly associative algebra with
`e₁ * e₁ = e₂`, `e₁ * e₂ = e₁ = e₂ * e₁`, and `e₂ * e₂ = e₂`. -/
def twoDimExample2 (R : Type*) [Zero R] [One R] : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 1, 1, 0, 1, 0, 0, 1⟩

section TwoDimExample2
variable {R : Type*}

@[simp, grind =] theorem twoDimExample2_α₁ [Zero R] [One R] : (twoDimExample2 R).α₁ = 0 := rfl
@[simp, grind =] theorem twoDimExample2_α₂ [Zero R] [One R] : (twoDimExample2 R).α₂ = 1 := rfl
@[simp, grind =] theorem twoDimExample2_α₃ [Zero R] [One R] : (twoDimExample2 R).α₃ = 1 := rfl
@[simp, grind =] theorem twoDimExample2_α₄ [Zero R] [One R] : (twoDimExample2 R).α₄ = 0 := rfl
@[simp, grind =] theorem twoDimExample2_β₁ [Zero R] [One R] : (twoDimExample2 R).β₁ = 1 := rfl
@[simp, grind =] theorem twoDimExample2_β₂ [Zero R] [One R] : (twoDimExample2 R).β₂ = 0 := rfl
@[simp, grind =] theorem twoDimExample2_β₃ [Zero R] [One R] : (twoDimExample2 R).β₃ = 0 := rfl
@[simp, grind =] theorem twoDimExample2_β₄ [Zero R] [One R] : (twoDimExample2 R).β₄ = 1 := rfl

section CommRing
variable [CommRing R]

/-- In `(twoDimExample2 R).Alg`, `e₁ * e₁ = e₂`. -/
theorem twoDimExample2_e₁_mul_e₁ :
    (twoDimExample2 R).e₁ * (twoDimExample2 R).e₁ = (twoDimExample2 R).e₂ := by ext <;> simp
/-- In `(twoDimExample2 R).Alg`, `e₁ * e₂ = e₁`. -/
theorem twoDimExample2_e₁_mul_e₂ :
    (twoDimExample2 R).e₁ * (twoDimExample2 R).e₂ = (twoDimExample2 R).e₁ := by ext <;> simp
/-- In `(twoDimExample2 R).Alg`, `e₂ * e₁ = e₁`. -/
theorem twoDimExample2_e₂_mul_e₁ :
    (twoDimExample2 R).e₂ * (twoDimExample2 R).e₁ = (twoDimExample2 R).e₁ := by ext <;> simp
/-- In `(twoDimExample2 R).Alg`, `e₂ * e₂ = e₂`. -/
theorem twoDimExample2_e₂_mul_e₂ :
    (twoDimExample2 R).e₂ * (twoDimExample2 R).e₂ = (twoDimExample2 R).e₂ := by ext <;> simp
/-- The two-dimensional algebra `(twoDimExample2 R).Alg` is nearly associative. -/
instance instIsNearlyAssociativeTwoDimExample2 : IsNearlyAssociative (twoDimExample2 R).Alg where
  nearly_assoc x y z := by ext <;> simp <;> ring

end CommRing
end TwoDimExample2

/-! ### 4. Diagonal algebras, three-dimensional tables, and sharp characterization -/

section DiagonalBasis
variable {R A ι : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Any non-unital `R`-algebra possessing a basis `b` whose distinct basis vectors annihilate one
another (`b i * b j = 0` for `i ≠ j`) is commutative. -/
theorem mul_comm_of_basis_mul_eq_zero (b : Module.Basis ι R A)
    (hdiag : ∀ i j : ι, i ≠ j → b i * b j = 0) (x y : A) : x * y = y * x := by
  classical
  let μ := LinearMap.mul R A
  have h₁ : ∀ i : ι, μ (b i) = μ.flip (b i) := fun i ↦ b.ext fun j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · change b i * b j = b j * b i
      rw [hdiag i j hij, hdiag j i (Ne.symm hij)]
  have h₂ : μ.flip y = μ y := b.ext fun i ↦ DFunLike.congr_fun (h₁ i) y
  exact DFunLike.congr_fun h₂ x

/-- Sharp characterization of nearly associativity for diagonal (evolution) algebras: if `b` is an
`R`-basis of `A` satisfying `b i * b j = 0` for all `i ≠ j`, then `A` is nearly associative if and
only if `(b i * b i) * b j = 0` and `b j * (b i * b i) = 0` for all `i ≠ j`. -/
theorem isNearlyAssociative_iff_of_basis_mul_eq_zero (b : Module.Basis ι R A)
    (hdiag : ∀ i j : ι, i ≠ j → b i * b j = 0) :
    IsNearlyAssociative A ↔
      ∀ i j : ι, i ≠ j → (b i * b i) * b j = 0 ∧ b j * (b i * b i) = 0 := by
  classical
  rw [isNearlyAssociative_iff_basis b]
  refine ⟨fun h i j hij ↦ ⟨?_, ?_⟩, fun h i j k ↦ ?_⟩
  · have h₁ := h i j i
    rw [hdiag j i (Ne.symm hij), mul_zero] at h₁
    exact h₁.symm
  · have h₂ := h j i i
    rw [hdiag i j hij, zero_mul] at h₂
    exact h₂
  · by_cases hjk : j = k
    · subst hjk
      by_cases hij : i = j
      · subst hij
        exact mul_comm_of_basis_mul_eq_zero b hdiag (b i) (b i * b i)
      · rw [(h j i (Ne.symm hij)).2, hdiag j i (Ne.symm hij), zero_mul]
    · rw [hdiag j k hjk, mul_zero]
      by_cases hki : k = i
      · subst hki
        exact ((h k j (Ne.symm hjk)).1).symm
      · rw [hdiag k i hki, zero_mul]

end DiagonalBasis

/-- Three-dimensional diagonal (evolution) algebra carrier over `R` with basis `(e₁, e₂, e₃)`,
diagonal products `eᵢ * eᵢ = ∑ k, rᵢ k • eₖ`, and `eᵢ * eⱼ = 0` for `i ≠ j`. -/
@[ext]
structure DiagonalThreeDimAlg (R : Type*) (r₁ r₂ r₃ : Fin 3 → R) where
  /-- Coordinate vector with respect to the standard basis `(e₁, e₂, e₃)`. -/
  coords : Fin 3 → R

namespace DiagonalThreeDimAlg

section ZeroOne
variable {R : Type*} [Zero R] [One R] (r₁ r₂ r₃ : Fin 3 → R)

/-- First standard basis vector `e₁ = (1, 0, 0)` of `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
def e₁ : DiagonalThreeDimAlg R r₁ r₂ r₃ := ⟨![1, 0, 0]⟩
/-- Second standard basis vector `e₂ = (0, 1, 0)` of `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
def e₂ : DiagonalThreeDimAlg R r₁ r₂ r₃ := ⟨![0, 1, 0]⟩
/-- Third standard basis vector `e₃ = (0, 0, 1)` of `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
def e₃ : DiagonalThreeDimAlg R r₁ r₂ r₃ := ⟨![0, 0, 1]⟩

end ZeroOne

section CommRing
variable {R : Type*} [CommRing R] {r₁ r₂ r₃ : Fin 3 → R}

/-- Zero element of `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instZero : Zero (DiagonalThreeDimAlg R r₁ r₂ r₃) := ⟨⟨0⟩⟩
/-- Addition on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instAdd : Add (DiagonalThreeDimAlg R r₁ r₂ r₃) := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
/-- Negation on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instNeg : Neg (DiagonalThreeDimAlg R r₁ r₂ r₃) := ⟨fun u ↦ ⟨-u.coords⟩⟩
/-- Subtraction on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instSub : Sub (DiagonalThreeDimAlg R r₁ r₂ r₃) := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
/-- Scalar multiplication by `R` on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instSMul : SMul R (DiagonalThreeDimAlg R r₁ r₂ r₃) := ⟨fun c u ↦ ⟨c • u.coords⟩⟩
/-- Diagonal bilinear multiplication on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instMul : Mul (DiagonalThreeDimAlg R r₁ r₂ r₃) :=
  ⟨fun u v ↦ ⟨fun k ↦
    r₁ k * (u.coords 0 * v.coords 0) + r₂ k * (u.coords 1 * v.coords 1) +
      r₃ k * (u.coords 2 * v.coords 2)⟩⟩

@[simp, grind =] theorem zero_coords (k : Fin 3) :
    (0 : DiagonalThreeDimAlg R r₁ r₂ r₃).coords k = 0 := rfl
@[simp, grind =] theorem add_coords (u v : DiagonalThreeDimAlg R r₁ r₂ r₃) (k : Fin 3) :
    (u + v).coords k = u.coords k + v.coords k := rfl
@[simp, grind =] theorem neg_coords (u : DiagonalThreeDimAlg R r₁ r₂ r₃) (k : Fin 3) :
    (-u).coords k = -u.coords k := rfl
@[simp, grind =] theorem sub_coords (u v : DiagonalThreeDimAlg R r₁ r₂ r₃) (k : Fin 3) :
    (u - v).coords k = u.coords k - v.coords k := rfl
@[simp, grind =] theorem smul_coords (c : R) (u : DiagonalThreeDimAlg R r₁ r₂ r₃) (k : Fin 3) :
    (c • u).coords k = c * u.coords k := rfl
@[simp, grind =] theorem mul_coords (u v : DiagonalThreeDimAlg R r₁ r₂ r₃) (k : Fin 3) :
    (u * v).coords k = r₁ k * (u.coords 0 * v.coords 0) +
      r₂ k * (u.coords 1 * v.coords 1) + r₃ k * (u.coords 2 * v.coords 2) := rfl

/-- Commutative non-unital non-associative ring structure on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instNonUnitalNonAssocCommRing :
    NonUnitalNonAssocCommRing (DiagonalThreeDimAlg R r₁ r₂ r₃) where
  add_assoc _ _ _ := (by ext k; exact add_assoc _ _ _)
  zero_add _ := (by ext k; exact zero_add _); add_zero _ := (by ext k; exact add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec; add_comm _ _ := (by ext k; exact add_comm _ _)
  neg_add_cancel _ := (by ext k; exact neg_add_cancel _)
  sub_eq_add_neg _ _ := (by ext k; exact sub_eq_add_neg _ _)
  left_distrib _ _ _ := (by ext k; simp; ring); right_distrib _ _ _ := (by ext k; simp; ring)
  zero_mul _ := (by ext k; simp); mul_zero _ := (by ext k; simp)
  mul_comm _ _ := (by ext k; simp; ring)

/-- `R`-module structure on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instModule : Module R (DiagonalThreeDimAlg R r₁ r₂ r₃) where
  one_smul _ := (by ext k; exact one_mul _); mul_smul _ _ _ := (by ext k; exact mul_assoc _ _ _)
  smul_zero _ := (by ext k; exact mul_zero _); smul_add _ _ _ := (by ext k; exact mul_add _ _ _)
  add_smul _ _ _ := (by ext k; exact add_mul _ _ _); zero_smul _ := (by ext k; exact zero_mul _)

/-- Left scalar associativity on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instIsScalarTower :
    IsScalarTower R (DiagonalThreeDimAlg R r₁ r₂ r₃) (DiagonalThreeDimAlg R r₁ r₂ r₃) where
  smul_assoc _ _ _ := by ext k; simp; ring

/-- Right scalar commutativity on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
instance instSMulCommClass :
    SMulCommClass R (DiagonalThreeDimAlg R r₁ r₂ r₃) (DiagonalThreeDimAlg R r₁ r₂ r₃) where
  smul_comm _ _ _ := by ext k; simp; ring

/-- Standard `R`-basis `(e₁, e₂, e₃)` of `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
noncomputable def stdBasis : Module.Basis (Fin 3) R (DiagonalThreeDimAlg R r₁ r₂ r₃) :=
  Module.Basis.ofEquivFun
    { toFun := coords, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem stdBasis_zero :
    (stdBasis : Module.Basis (Fin 3) R (DiagonalThreeDimAlg R r₁ r₂ r₃)) 0 = e₁ r₁ r₂ r₃ := by
  ext k; fin_cases k <;> simp [stdBasis, e₁, Module.Basis.ofEquivFun]
@[simp, grind =] theorem stdBasis_one :
    (stdBasis : Module.Basis (Fin 3) R (DiagonalThreeDimAlg R r₁ r₂ r₃)) 1 = e₂ r₁ r₂ r₃ := by
  ext k; fin_cases k <;> simp [stdBasis, e₂, Module.Basis.ofEquivFun]
@[simp, grind =] theorem stdBasis_two :
    (stdBasis : Module.Basis (Fin 3) R (DiagonalThreeDimAlg R r₁ r₂ r₃)) 2 = e₃ r₁ r₂ r₃ := by
  ext k; fin_cases k <;> simp [stdBasis, e₃, Module.Basis.ofEquivFun]

/-- Distinct standard basis vectors in `DiagonalThreeDimAlg R r₁ r₂ r₃` multiply to `0`. -/
theorem stdBasis_mul_of_ne {i j : Fin 3} (hij : i ≠ j) :
    (stdBasis i : DiagonalThreeDimAlg R r₁ r₂ r₃) * stdBasis j = 0 := by
  fin_cases i <;> fin_cases j <;> (try contradiction) <;> ext k <;> simp [e₁, e₂, e₃]
/-- Formula for `e₁ * e₁` in `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
theorem e₁_mul_e₁ : e₁ r₁ r₂ r₃ * e₁ r₁ r₂ r₃ =
    r₁ 0 • e₁ r₁ r₂ r₃ + r₁ 1 • e₂ r₁ r₂ r₃ + r₁ 2 • e₃ r₁ r₂ r₃ := by
  ext k; fin_cases k <;> simp [e₁, e₂, e₃]
/-- Formula for `e₂ * e₂` in `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
theorem e₂_mul_e₂ : e₂ r₁ r₂ r₃ * e₂ r₁ r₂ r₃ =
    r₂ 0 • e₁ r₁ r₂ r₃ + r₂ 1 • e₂ r₁ r₂ r₃ + r₂ 2 • e₃ r₁ r₂ r₃ := by
  ext k; fin_cases k <;> simp [e₁, e₂, e₃]
/-- Formula for `e₃ * e₃` in `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
theorem e₃_mul_e₃ : e₃ r₁ r₂ r₃ * e₃ r₁ r₂ r₃ =
    r₃ 0 • e₁ r₁ r₂ r₃ + r₃ 1 • e₂ r₁ r₂ r₃ + r₃ 2 • e₃ r₁ r₂ r₃ := by
  ext k; fin_cases k <;> simp [e₁, e₂, e₃]

/-- Sharp basis characterization of nearly associativity on `DiagonalThreeDimAlg R r₁ r₂ r₃`. -/
theorem isNearlyAssociative_iff :
    IsNearlyAssociative (DiagonalThreeDimAlg R r₁ r₂ r₃) ↔
      ∀ i j : Fin 3, i ≠ j →
        ((stdBasis i : DiagonalThreeDimAlg R r₁ r₂ r₃) * stdBasis i) * stdBasis j = 0 ∧
          stdBasis j * ((stdBasis i : DiagonalThreeDimAlg R r₁ r₂ r₃) * stdBasis i) = 0 :=
  isNearlyAssociative_iff_of_basis_mul_eq_zero stdBasis fun _ _ h ↦ stdBasis_mul_of_ne h

end CommRing

/-- Every `DiagonalThreeDimAlg F r₁ r₂ r₃` over a field `F` has dimension `3`. -/
theorem finrank_eq_three (F : Type*) [Field F] (r₁ r₂ r₃ : Fin 3 → F) :
    Module.finrank F (DiagonalThreeDimAlg F r₁ r₂ r₃) = 3 := by
  rw [Module.finrank_eq_card_basis (stdBasis (R := F)), Fintype.card_fin]

end DiagonalThreeDimAlg

/-- First three-dimensional diagonal algebra table, defined by `e₁ * e₁ = e₂ + e₃`,
`e₂ * e₂ = e₁ + e₂ - e₃`, `e₃ * e₃ = -e₁ + e₂`, and `eᵢ * eⱼ = 0` for `i ≠ j`. -/
abbrev threeDimTable1 (R : Type*) [CommRing R] : Type _ :=
  DiagonalThreeDimAlg R ![0, 1, 1] ![1, 1, -1] ![-1, 1, 0]
/-- Second three-dimensional diagonal algebra table, defined by `e₁ * e₁ = e₂ - e₃`,
`e₂ * e₂ = e₂ + e₃`, `e₃ * e₃ = e₁ - e₂ + e₃`, and `eᵢ * eⱼ = 0` for `i ≠ j`. -/
abbrev threeDimTable2 (R : Type*) [CommRing R] : Type _ :=
  DiagonalThreeDimAlg R ![0, 1, -1] ![0, 1, 1] ![1, -1, 1]
/-- Third three-dimensional diagonal algebra table, defined by `e₁ * e₁ = e₁ + e₂ + e₃`,
`e₂ * e₂ = e₁ + e₃`, `e₃ * e₃ = e₁ + e₂`, and `eᵢ * eⱼ = 0` for `i ≠ j`. -/
abbrev threeDimTable3 (R : Type*) [CommRing R] : Type _ :=
  DiagonalThreeDimAlg R ![1, 1, 1] ![1, 0, 1] ![1, 1, 0]

/-- Over any nontrivial commutative ring `R`, `threeDimTable1 R` is not nearly associative. -/
theorem not_isNearlyAssociative_threeDimTable1_of_nontrivial {R : Type*} [CommRing R]
    [Nontrivial R] : ¬ IsNearlyAssociative (threeDimTable1 R) := by
  intro h
  let u₁ : threeDimTable1 R := DiagonalThreeDimAlg.e₁ ![0, 1, 1] ![1, 1, -1] ![-1, 1, 0]
  let u₂ : threeDimTable1 R := DiagonalThreeDimAlg.e₂ ![0, 1, 1] ![1, 1, -1] ![-1, 1, 0]
  have h0 := congrArg (fun w ↦ w.coords 0) (IsNearlyAssociative.mul_mul u₁ u₂ u₁)
  simp [u₁, u₂, DiagonalThreeDimAlg.e₁, DiagonalThreeDimAlg.e₂] at h0
/-- Over any field `K`, the three-dimensional algebra `threeDimTable1 K` is not
nearly associative (`e₁ * (e₂ * e₁) = 0 ≠ e₁ + e₂ - e₃ = (e₁ * e₁) * e₂`). -/
theorem not_isNearlyAssociative_threeDimTable1 (K : Type*) [Field K] :
    ¬ IsNearlyAssociative (threeDimTable1 K) :=
  not_isNearlyAssociative_threeDimTable1_of_nontrivial
/-- Over any nontrivial commutative ring `R`, `threeDimTable2 R` is not nearly associative. -/
theorem not_isNearlyAssociative_threeDimTable2_of_nontrivial {R : Type*} [CommRing R]
    [Nontrivial R] : ¬ IsNearlyAssociative (threeDimTable2 R) := by
  intro h
  let u₁ : threeDimTable2 R := DiagonalThreeDimAlg.e₁ ![0, 1, -1] ![0, 1, 1] ![1, -1, 1]
  let u₂ : threeDimTable2 R := DiagonalThreeDimAlg.e₂ ![0, 1, -1] ![0, 1, 1] ![1, -1, 1]
  have h1 := congrArg (fun w ↦ w.coords 1) (IsNearlyAssociative.mul_mul u₁ u₂ u₁)
  simp [u₁, u₂, DiagonalThreeDimAlg.e₁, DiagonalThreeDimAlg.e₂] at h1
/-- Over any field `K`, the three-dimensional algebra `threeDimTable2 K` is not
nearly associative (`e₁ * (e₂ * e₁) = 0 ≠ e₂ + e₃ = (e₁ * e₁) * e₂`). -/
theorem not_isNearlyAssociative_threeDimTable2 (K : Type*) [Field K] :
    ¬ IsNearlyAssociative (threeDimTable2 K) :=
  not_isNearlyAssociative_threeDimTable2_of_nontrivial

/-- Over any nontrivial commutative ring `R`, `threeDimTable3 R` is not nearly associative. -/
theorem not_isNearlyAssociative_threeDimTable3_of_nontrivial {R : Type*} [CommRing R]
    [Nontrivial R] : ¬ IsNearlyAssociative (threeDimTable3 R) := by
  intro h
  let u₁ : threeDimTable3 R := DiagonalThreeDimAlg.e₁ ![1, 1, 1] ![1, 0, 1] ![1, 1, 0]
  let u₂ : threeDimTable3 R := DiagonalThreeDimAlg.e₂ ![1, 1, 1] ![1, 0, 1] ![1, 1, 0]
  have h0 := congrArg (fun w ↦ w.coords 0) (IsNearlyAssociative.mul_mul u₁ u₂ u₁)
  simp [u₁, u₂, DiagonalThreeDimAlg.e₁, DiagonalThreeDimAlg.e₂] at h0

/-- Over any field `K`, the three-dimensional algebra `threeDimTable3 K` is not
nearly associative (`e₁ * (e₂ * e₁) = 0 ≠ e₁ + e₃ = (e₁ * e₁) * e₂`). -/
theorem not_isNearlyAssociative_threeDimTable3 (K : Type*) [Field K] :
    ¬ IsNearlyAssociative (threeDimTable3 K) :=
  not_isNearlyAssociative_threeDimTable3_of_nontrivial

/-- Genuine three-dimensional diagonal nearly associative algebra over `R` with nonzero
multiplication `e₁ * e₁ = e₂ + e₃`, `e₂ * e₂ = 0`, `e₃ * e₃ = 0`, and `eᵢ * eⱼ = 0` for `i ≠ j`. -/
abbrev validThreeDimExample (R : Type*) [CommRing R] : Type _ :=
  DiagonalThreeDimAlg R ![0, 1, 1] ![0, 0, 0] ![0, 0, 0]

/-- `validThreeDimExample R` is nearly associative over every commutative ring `R`. -/
instance instIsNearlyAssociativeValidThreeDimExample {R : Type*} [CommRing R] :
    IsNearlyAssociative (validThreeDimExample R) where
  nearly_assoc x y z := by ext k; fin_cases k <;> simp

/-- Over any nontrivial commutative ring `R`, `validThreeDimExample R` has nonzero
multiplication. -/
theorem isNonZeroMul_validThreeDimExample {R : Type*} [CommRing R] [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (validThreeDimExample R) := by
  let u₁ : validThreeDimExample R := DiagonalThreeDimAlg.e₁ ![0, 1, 1] ![0, 0, 0] ![0, 0, 0]
  refine ⟨u₁, u₁, fun h ↦ ?_⟩
  have h1 := congrArg (fun w ↦ w.coords 1) h
  simp [u₁, DiagonalThreeDimAlg.e₁] at h1

/-! ### 5. Lie-admissibility and the underlying commutator Lie algebra -/

section LieAdmissible
variable {A : Type*} [inst : NonUnitalNonAssocRing A] [IsNearlyAssociative A]

/-- In any nearly associative ring, the cyclic sum of the associator vanishes identically:
`associator x y z + associator z x y + associator y z x = 0`. -/
theorem IsNearlyAssociative.associator_cyclic_sum_eq_zero (x y z : A) :
    associator x y z + associator z x y + associator y z x = 0 := by
  simp only [associator_apply, IsNearlyAssociative.mul_mul x y z,
    IsNearlyAssociative.mul_mul z x y, IsNearlyAssociative.mul_mul y z x]
  abel

/-- Explicit cyclic Jacobi identity for the commutator bracket `[u, v] = u * v - v * u` in a
nearly associative ring. -/
theorem IsNearlyAssociative.jacobi_commutator (x y z : A) :
    (x * (y * z - z * y) - (y * z - z * y) * x) +
      (y * (z * x - x * z) - (z * x - x * z) * y) +
      (z * (x * y - y * x) - (x * y - y * x) * z) = 0 := by
  simp only [mul_sub, sub_mul, IsNearlyAssociative.mul_mul x y z,
    IsNearlyAssociative.mul_mul x z y, IsNearlyAssociative.mul_mul y z x,
    IsNearlyAssociative.mul_mul y x z, IsNearlyAssociative.mul_mul z x y,
    IsNearlyAssociative.mul_mul z y x]
  abel

/-- Every nearly associative non-unital ring is a `LieAdmissibleRing`. -/
abbrev IsNearlyAssociative.toLieAdmissibleRing : LieAdmissibleRing A :=
  { inst with
    assoc_def x y z := by
      rw [IsNearlyAssociative.associator_cyclic_sum_eq_zero x y z,
        IsNearlyAssociative.associator_cyclic_sum_eq_zero y x z] }

end LieAdmissible

section LieAdmissibleAlgebra
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [IsNearlyAssociative A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

attribute [local instance] IsNearlyAssociative.toLieAdmissibleRing

/-- Every nearly associative `R`-algebra is a `LieAdmissibleAlgebra`. -/
abbrev IsNearlyAssociative.toLieAdmissibleAlgebra : LieAdmissibleAlgebra R A where

end LieAdmissibleAlgebra

/-- Underlying Lie carrier `𝒢(A)` of a non-unital ring or algebra `A`, equipped with the commutator
bracket `⁅x, y⁆ = x * y - y * x` without creating `LieRing` instance diamonds on `A`. -/
@[ext]
structure UnderlyingLie (A : Type*) where
  /-- Construct an element of `UnderlyingLie A` from `A`. -/
  ofAlg ::
  /-- Underlying element of `A`. -/
  val : A

namespace UnderlyingLie

/-- Scalar multiplication by `M` on `UnderlyingLie A`. -/
instance instSMul {M A : Type*} [SMul M A] : SMul M (UnderlyingLie A) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp, grind =] theorem smul_val {M A : Type*} [SMul M A] (r : M) (x : UnderlyingLie A) :
    (r • x).val = r • x.val := rfl

section AddCommGroup
variable {A : Type*} [AddCommGroup A]

/-- Zero element of `UnderlyingLie A`. -/
instance instZero : Zero (UnderlyingLie A) := ⟨⟨0⟩⟩
/-- Addition on `UnderlyingLie A`. -/
instance instAdd : Add (UnderlyingLie A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `UnderlyingLie A`. -/
instance instNeg : Neg (UnderlyingLie A) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `UnderlyingLie A`. -/
instance instSub : Sub (UnderlyingLie A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : UnderlyingLie A).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : UnderlyingLie A) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : UnderlyingLie A) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : UnderlyingLie A) : (x - y).val = x.val - y.val := rfl

/-- Additive commutative group structure on `UnderlyingLie A`. -/
instance instAddCommGroup : AddCommGroup (UnderlyingLie A) where
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _)
  zero_add _ := (by ext; exact zero_add _); add_zero _ := (by ext; exact add_zero _)
  nsmul n x := ⟨n • x.val⟩; nsmul_zero _ := (by ext; exact zero_nsmul _)
  nsmul_succ _ _ := (by ext; exact succ_nsmul _ _)
  zsmul z x := ⟨z • x.val⟩; zsmul_zero' _ := (by ext; exact zero_zsmul _)
  zsmul_succ' _ _ := (by ext; exact SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := (by ext; exact SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := (by ext; exact add_comm _ _)
  neg_add_cancel _ := (by ext; exact neg_add_cancel _)
  sub_eq_add_neg _ _ := (by ext; exact sub_eq_add_neg _ _)

/-- `R`-module structure on `UnderlyingLie A`. -/
instance instModule {R : Type*} [Semiring R] [Module R A] : Module R (UnderlyingLie A) where
  one_smul _ := (by ext; exact one_smul _ _); mul_smul _ _ _ := (by ext; exact mul_smul _ _ _)
  smul_zero _ := (by ext; exact smul_zero _); smul_add _ _ _ := (by ext; exact smul_add _ _ _)
  add_smul _ _ _ := (by ext; exact add_smul _ _ _); zero_smul _ := (by ext; exact zero_smul _ _)

end AddCommGroup

/-- Canonical `R`-linear equivalence between `A` and `UnderlyingLie A`. -/
def toLinearEquiv (R A : Type*) [Semiring R] [AddCommGroup A] [Module R A] :
    A ≃ₗ[R] UnderlyingLie A where
  toFun := ofAlg; invFun := val; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toLinearEquiv_apply (R A : Type*) [Semiring R] [AddCommGroup A]
    [Module R A] (x : A) : toLinearEquiv R A x = ofAlg x := rfl
@[simp, grind =] theorem toLinearEquiv_symm_apply (R A : Type*) [Semiring R] [AddCommGroup A]
    [Module R A] (x : UnderlyingLie A) : (toLinearEquiv R A).symm x = x.val := rfl

section Bracket
variable {A : Type*} [NonUnitalNonAssocRing A]

/-- Commutator bracket `⁅x, y⁆ = x * y - y * x` on `UnderlyingLie A`. -/
instance instBracket : Bracket (UnderlyingLie A) (UnderlyingLie A) :=
  ⟨fun x y ↦ ⟨x.val * y.val - y.val * x.val⟩⟩

@[simp, grind =]
theorem bracket_val (x y : UnderlyingLie A) : ⁅x, y⁆.val = x.val * y.val - y.val * x.val := rfl

/-- For any nearly associative ring `A`, `UnderlyingLie A` is a `LieRing` under the commutator
bracket `⁅x, y⁆ = x * y - y * x`. -/
instance instLieRing [IsNearlyAssociative A] : LieRing (UnderlyingLie A) where
  add_lie x y z := by ext; simp [add_mul, mul_add]; abel
  lie_add x y z := by ext; simp [add_mul, mul_add]; abel
  lie_self x := by ext; simp
  leibniz_lie x y z := by
    ext
    simp only [bracket_val, add_val, mul_sub, sub_mul,
      IsNearlyAssociative.mul_mul x.val y.val z.val, IsNearlyAssociative.mul_mul x.val z.val y.val,
      IsNearlyAssociative.mul_mul y.val z.val x.val, IsNearlyAssociative.mul_mul y.val x.val z.val,
      IsNearlyAssociative.mul_mul z.val x.val y.val, IsNearlyAssociative.mul_mul z.val y.val x.val]
    abel

/-- For any nearly associative `R`-algebra `A`, `UnderlyingLie A` is a `LieAlgebra` over `R`. -/
instance instLieAlgebra {R : Type*} [CommRing R] [IsNearlyAssociative A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    LieAlgebra R (UnderlyingLie A) where
  lie_smul r x y := by ext; simp [mul_smul_comm, smul_mul_assoc, smul_sub]

end Bracket
end UnderlyingLie

/-- Over any nontrivial commutative ring `R`, the underlying commutator Lie algebra
`UnderlyingLie (FiveDimNonAssocAlg R)` is non-abelian. -/
theorem underlyingLie_fiveDimNonAssocAlg_nonabelian {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ x y : UnderlyingLie (FiveDimNonAssocAlg R), ⁅x, y⁆ ≠ 0 := by
  refine ⟨⟨FiveDimNonAssocAlg.basisVec 0⟩, ⟨FiveDimNonAssocAlg.basisVec 1⟩, fun h ↦ ?_⟩
  have h2 := congrArg (fun u ↦ u.val.coords 2) h
  simp at h2

/-! ### 6. Left and right multiplication operator identities -/

section MulOps
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left multiplication operator `L : A →ₗ[R] Module.End R A`, sending `x` to `z ↦ x * z`. -/
def leftMulOp : A →ₗ[R] Module.End R A := LinearMap.mul R A

/-- Right multiplication operator `R : A →ₗ[R] Module.End R A`, sending `y` to `z ↦ z * y`. -/
def rightMulOp : A →ₗ[R] Module.End R A := (LinearMap.mul R A).flip

/-- Definitional unfolding of `leftMulOp`. -/
theorem leftMulOp_def : leftMulOp R A = LinearMap.mul R A := rfl
/-- Definitional unfolding of `rightMulOp`. -/
theorem rightMulOp_def : rightMulOp R A = (LinearMap.mul R A).flip := rfl

@[simp, grind =] theorem leftMulOp_apply (x z : A) : leftMulOp R A x z = x * z := rfl
@[simp, grind =] theorem rightMulOp_apply (y z : A) : rightMulOp R A y z = z * y := rfl

/-- A non-unital `R`-algebra `A` is nearly associative if and only if
`L(x) ∘ L(y) = R(y) ∘ R(x)` for all `x, y : A`. -/
theorem isNearlyAssociative_iff_leftMulOp_comp_leftMulOp :
    IsNearlyAssociative A ↔
      ∀ x y : A, (leftMulOp R A x).comp (leftMulOp R A y) =
        (rightMulOp R A y).comp (rightMulOp R A x) := by
  simp only [isNearlyAssociative_iff, LinearMap.ext_iff, LinearMap.comp_apply,
    leftMulOp_apply, rightMulOp_apply]

section NearlyAssocOps
variable {R A} [IsNearlyAssociative A]

/-- In a nearly associative `R`-algebra, `L(x) ∘ L(y) = R(y) ∘ R(x)`. -/
theorem IsNearlyAssociative.leftMulOp_comp_leftMulOp (x y : A) :
    (leftMulOp R A x).comp (leftMulOp R A y) = (rightMulOp R A y).comp (rightMulOp R A x) := by
  ext z; exact IsNearlyAssociative.mul_mul x y z

/-- In a nearly associative `R`-algebra, `L(x) ∘ R(y) = L(y * x)`. -/
theorem IsNearlyAssociative.leftMulOp_comp_rightMulOp (x y : A) :
    (leftMulOp R A x).comp (rightMulOp R A y) = leftMulOp R A (y * x) := by
  ext z; exact IsNearlyAssociative.mul_mul x z y

/-- In a nearly associative `R`-algebra, `R(x) ∘ L(y) = R(x * y)`. -/
theorem IsNearlyAssociative.rightMulOp_comp_leftMulOp (x y : A) :
    (rightMulOp R A x).comp (leftMulOp R A y) = rightMulOp R A (x * y) := by
  ext z; exact (IsNearlyAssociative.mul_mul z x y).symm

end NearlyAssocOps
end MulOps

/-! ### 7. Anti-flexible (center-symmetric) algebras -/

/-- A non-unital non-associative ring `A` is anti-flexible (center-symmetric) if
`(x * y) * z - (z * y) * x = x * (y * z) - z * (y * x)` for all `x, y, z : A`. -/
class IsAntiFlexible (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- Defining identity `(x * y) * z - (z * y) * x = x * (y * z) - z * (y * x)` of an
  anti-flexible ring. -/
  anti_flexible : ∀ x y z : A, (x * y) * z - (z * y) * x = x * (y * z) - z * (y * x)

section AntiFlexible
variable {A : Type*} [inst : NonUnitalNonAssocRing A]

@[simp, grind =] theorem isAntiFlexible_iff :
    IsAntiFlexible A ↔ ∀ x y z : A, (x * y) * z - (z * y) * x = x * (y * z) - z * (y * x) :=
  ⟨fun h ↦ h.anti_flexible, fun h ↦ ⟨h⟩⟩

/-- Defining identity `(x * y) * z - (z * y) * x = x * (y * z) - z * (y * x)` in an anti-flexible
ring. -/
theorem IsAntiFlexible.mul_sub_mul [IsAntiFlexible A] (x y z : A) :
    (x * y) * z - (z * y) * x = x * (y * z) - z * (y * x) :=
  IsAntiFlexible.anti_flexible x y z

/-- A non-unital non-associative ring is anti-flexible if and only if its associator is
center-symmetric: `associator x y z = associator z y x` for all `x, y, z`. -/
theorem isAntiFlexible_iff_associator_symm :
    IsAntiFlexible A ↔ ∀ x y z : A, associator x y z = associator z y x := by
  have hsub (x y z : A) :
      (x * y) * z - (z * y) * x - (x * (y * z) - z * (y * x)) =
        associator x y z - associator z y x := by
    simp only [associator_apply]; abel
  rw [isAntiFlexible_iff]
  exact forall₃_congr fun x y z ↦ by
    rw [← sub_eq_zero (a := (x * y) * z - (z * y) * x), hsub, sub_eq_zero]

/-- Center-symmetry `associator x y z = associator z y x` in an anti-flexible ring. -/
theorem IsAntiFlexible.associator_symm [IsAntiFlexible A] (x y z : A) :
    associator x y z = associator z y x :=
  isAntiFlexible_iff_associator_symm.mp ‹_› x y z

/-- Every anti-flexible non-unital ring is Lie-admissible. -/
abbrev IsAntiFlexible.toLieAdmissibleRing [IsAntiFlexible A] : LieAdmissibleRing A :=
  { inst with
    assoc_def x y z := by
      rw [IsAntiFlexible.associator_symm x y z, IsAntiFlexible.associator_symm z x y,
        IsAntiFlexible.associator_symm y z x]
      abel }

end AntiFlexible

section AntiFlexibleAlgebra
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [IsAntiFlexible A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

attribute [local instance] IsAntiFlexible.toLieAdmissibleRing

/-- Every anti-flexible `R`-algebra is a `LieAdmissibleAlgebra`. -/
abbrev IsAntiFlexible.toLieAdmissibleAlgebra : LieAdmissibleAlgebra R A where

end AntiFlexibleAlgebra

/-- Every associative non-unital ring is anti-flexible. -/
instance instIsAntiFlexibleOfNonUnitalRing {A : Type*} [NonUnitalRing A] : IsAntiFlexible A :=
  isAntiFlexible_iff_associator_symm.mpr fun x y z ↦ by simp

/-- Every commutative nearly associative magma is associative. -/
theorem IsNearlyAssociative.mul_assoc_of_mul_comm {A : Type*} [Mul A] [IsNearlyAssociative A]
    (hcomm : ∀ x y : A, x * y = y * x) (x y z : A) : (x * y) * z = x * (y * z) := by
  rw [hcomm (x * y) z, IsNearlyAssociative.mul_mul z x y, hcomm (y * z) x]

/-- Every non-unital nearly associative ring with commutative multiplication is anti-flexible. -/
theorem IsNearlyAssociative.isAntiFlexible_of_mul_comm {A : Type*} [NonUnitalNonAssocRing A]
    [IsNearlyAssociative A] (hcomm : ∀ x y : A, x * y = y * x) : IsAntiFlexible A := by
  rw [isAntiFlexible_iff_associator_symm]
  intro x y z
  simp only [associator_apply, IsNearlyAssociative.mul_assoc_of_mul_comm hcomm, sub_self]

/-- Every commutative nearly associative non-unital ring is anti-flexible. -/
instance instIsAntiFlexibleOfCommNearlyAssoc {A : Type*} [NonUnitalNonAssocCommRing A]
    [IsNearlyAssociative A] : IsAntiFlexible A :=
  IsNearlyAssociative.isAntiFlexible_of_mul_comm mul_comm

/-! ### 8. Non-associative anti-flexible algebra witness -/

/-- Three-dimensional algebra carrier over `R` with basis `(e₀, e₁, e₂)` and nonzero basis products
`e₀ * e₀ = e₁` and `e₁ * e₀ = e₂`, witnessing a genuinely non-associative and non-nearly-associative
anti-flexible algebra. -/
@[ext]
structure ThreeDimAntiFlexibleAlg (R : Type*) where
  /-- Coordinate vector with respect to the standard basis of `R³`. -/
  coords : Fin 3 → R

namespace ThreeDimAntiFlexibleAlg

section CommRing
variable {R : Type*} [CommRing R]

/-- Zero element of `ThreeDimAntiFlexibleAlg R`. -/
instance instZero : Zero (ThreeDimAntiFlexibleAlg R) := ⟨⟨0⟩⟩
/-- Addition on `ThreeDimAntiFlexibleAlg R`. -/
instance instAdd : Add (ThreeDimAntiFlexibleAlg R) := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
/-- Negation on `ThreeDimAntiFlexibleAlg R`. -/
instance instNeg : Neg (ThreeDimAntiFlexibleAlg R) := ⟨fun u ↦ ⟨-u.coords⟩⟩
/-- Subtraction on `ThreeDimAntiFlexibleAlg R`. -/
instance instSub : Sub (ThreeDimAntiFlexibleAlg R) := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
/-- Bilinear multiplication on `ThreeDimAntiFlexibleAlg R` defined by `e₀ * e₀ = e₁` and
`e₁ * e₀ = e₂`. -/
instance instMul : Mul (ThreeDimAntiFlexibleAlg R) :=
  ⟨fun u v ↦ ⟨![0, u.coords 0 * v.coords 0, u.coords 1 * v.coords 0]⟩⟩

@[simp, grind =] theorem zero_coords (k : Fin 3) :
    (0 : ThreeDimAntiFlexibleAlg R).coords k = 0 := rfl
@[simp, grind =] theorem add_coords (u v : ThreeDimAntiFlexibleAlg R) (k : Fin 3) :
    (u + v).coords k = u.coords k + v.coords k := rfl
@[simp, grind =] theorem neg_coords (u : ThreeDimAntiFlexibleAlg R) (k : Fin 3) :
    (-u).coords k = -u.coords k := rfl
@[simp, grind =] theorem sub_coords (u v : ThreeDimAntiFlexibleAlg R) (k : Fin 3) :
    (u - v).coords k = u.coords k - v.coords k := rfl
@[simp, grind =] theorem mul_coords_zero (u v : ThreeDimAntiFlexibleAlg R) :
    (u * v).coords 0 = 0 := rfl
@[simp, grind =] theorem mul_coords_one (u v : ThreeDimAntiFlexibleAlg R) :
    (u * v).coords 1 = u.coords 0 * v.coords 0 := rfl
@[simp, grind =] theorem mul_coords_two (u v : ThreeDimAntiFlexibleAlg R) :
    (u * v).coords 2 = u.coords 1 * v.coords 0 := rfl

/-- Non-unital non-associative ring structure on `ThreeDimAntiFlexibleAlg R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (ThreeDimAntiFlexibleAlg R) where
  add_assoc _ _ _ := (by ext k; exact add_assoc _ _ _)
  zero_add _ := (by ext k; exact zero_add _); add_zero _ := (by ext k; exact add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec; add_comm _ _ := (by ext k; exact add_comm _ _)
  neg_add_cancel _ := (by ext k; exact neg_add_cancel _)
  sub_eq_add_neg _ _ := (by ext k; exact sub_eq_add_neg _ _)
  left_distrib _ _ _ := (by ext k; fin_cases k <;> simp <;> ring)
  right_distrib _ _ _ := (by ext k; fin_cases k <;> simp <;> ring)
  zero_mul _ := (by ext k; fin_cases k <;> simp); mul_zero _ := (by ext k; fin_cases k <;> simp)

/-- `ThreeDimAntiFlexibleAlg R` is anti-flexible over every commutative ring `R`. -/
instance instIsAntiFlexible : IsAntiFlexible (ThreeDimAntiFlexibleAlg R) where
  anti_flexible x y z := by ext k; (fin_cases k <;> simp); ring

end CommRing
end ThreeDimAntiFlexibleAlg

/-- Over any nontrivial commutative ring `R`, `ThreeDimAntiFlexibleAlg R` is neither associative nor
nearly associative. -/
theorem threeDimAntiFlexibleAlg_not_assoc_and_not_nearlyAssoc {R : Type*} [CommRing R]
    [Nontrivial R] :
    (¬ ∀ x y z : ThreeDimAntiFlexibleAlg R, (x * y) * z = x * (y * z)) ∧
      ¬ IsNearlyAssociative (ThreeDimAntiFlexibleAlg R) := by
  let u₀ : ThreeDimAntiFlexibleAlg R := ⟨![1, 0, 0]⟩
  refine ⟨fun ha ↦ ?_, fun hna ↦ ?_⟩
  · have h := congrArg (fun w ↦ w.coords 2) (ha u₀ u₀ u₀)
    simp [u₀] at h
  · have h := congrArg (fun w ↦ w.coords 2) (IsNearlyAssociative.mul_mul u₀ u₀ u₀)
    simp [u₀] at h

end Papers.arxiv_2101_12377
