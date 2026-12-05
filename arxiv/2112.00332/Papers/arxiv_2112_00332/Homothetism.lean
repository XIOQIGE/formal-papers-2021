module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Brzeziński, "Homothetic Rota-Baxter systems and Dyck^m-algebras", arXiv:2112.00332 (v1),
https://arxiv.org/abs/2112.00332v1. Original paper copyright (c) 2021 Tomasz Brzeziński, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Basis

import Mathlib.Tactic.NormNum

/-!
# Double Operators, Multiplier Algebras, Double Homothetisms, and Corona Algebras

This module formalizes double operators, bimultiplications (bitranslations / multipliers), double
homothetisms (self-permutable bimultiplications), inner homothetisms, corona algebras, and scalar
rescaling homothetisms from Subsection 2.2 (lines 160–194) of Tomasz
Brzeziński, *Homothetic Rota-Baxter systems and Dyck$^m$-algebras* (`arXiv:2112.00332v1`).

For an $R$-module $A$, a double operator $\sigma = (\vec{\sigma}, \overleftarrow{\sigma})$ is a
pair of $R$-linear endomorphisms acting from the left ($a \mapsto \sigma a$) and from the right
($a \mapsto a \sigma$), with composition acting covariantly on `leftOp` and contravariantly on
`rightOp` so that `DoubleOperator R A` is isomorphic as a unital $R$-algebra to
$\mathrm{End}_R(A) \times \mathrm{End}_R(A)^{\mathrm{op}}$. On an $R$-algebra $A$, the
bimultiplication axioms $\sigma(ab) = (\sigma a)b$, $(ab)\sigma = a(b\sigma)$, and
$a(\sigma b) = (a\sigma)b$ cut out a unital $R$-subalgebra `Bimultiplication R A` (the multiplier
algebra). Adding the self-permutability condition $(\sigma a)\sigma = \sigma(a\sigma)$ yields
`DoubleHomothetism R A`, whose middle product $a \sigma b$ and sandwich operator $\sigma a \sigma$
satisfy the bracket-omission identities. When $A$ is associative, inner homothetisms $\bar{s}$ form
a two-sided ideal `Bimultiplication.innerIdeal R A` whose quotient is `CoronaAlgebra R A`.

## Main declarations

- `DoubleOperator`, `DoubleOperator.algEquivEndProdOp`: pairs $(\vec{\sigma},
  \overleftarrow{\sigma})$ of $R$-linear endomorphisms of $A$ equipped with `Semiring`, `Ring`,
  `Module R`, `Algebra R`, and `DoubleOperator R A ≃ₐ[R] (A →ₗ[R] A) × (A →ₗ[R] A)ᵐᵒᵖ`.
- `IsBimultiplication`, `Bimultiplication`, `DoubleOperator.bimultiplicationSubalgebra`,
  `Bimultiplication.middleMul`: unbundled predicate and bundled multiplier algebra of $A$, its
  embedding as a unital $R$-subalgebra of `DoubleOperator R A`, and $(a, b) \mapsto (a\sigma)b$.
- `IsDoubleHomothetism`, `isDoubleHomothetism_iff_commute`, `DoubleHomothetism`,
  `DoubleHomothetism.middleMul`, `DoubleHomothetism.sandwichOp`: double homothetisms characterized
  by commutativity of `leftOp` and `rightOp` in `Module.End R A`, the sandwich operator
  $a \mapsto \sigma a \sigma$, and the bracket-omission associativity identities.
- `isBimultiplication_inner`, `isDoubleHomothetism_inner`, `Bimultiplication.inner`,
  `DoubleHomothetism.inner`, `Bimultiplication.mul_inner`, `Bimultiplication.inner_mul`,
  `Bimultiplication.innerIdeal`, `CoronaAlgebra`, `CoronaAlgebra.mkAlgHom`,
  `CoronaAlgebra.mkAlgHom_eq_zero_iff`: inner homothetisms $s \mapsto \bar{s}$, two-sided ideal
  absorption in the multiplier algebra, and the quotient corona $R$-algebra.
- `DoubleHomothetism.scalar`, `DoubleHomothetism.scalar_eq_inner_algebraMap`,
  `Bimultiplication.leftOp_one_eq_rightOp_one`, `Bimultiplication.eq_inner_leftOp_one`,
  `Bimultiplication.isDoubleHomothetism_of_unital`, `Bimultiplication.algEquivOfUnital`,
  `CoronaAlgebra.instSubsingletonOfUnital`: scalar rescaling homothetisms and unital collapse.
- `DoubleHomothetism.matTwoE00_leftOp_ne_rightOp`, `ZeroMulPair`,
  `ZeroMulPair.instNontrivialCoronaAlgebra`,
  `ZeroMulPair.exists_bimultiplication_not_isDoubleHomothetism`,
  `ZeroMulPair.exists_doubleHomothetism_mul_not_isDoubleHomothetism`,
  `ZeroMulPair.exists_doubleHomothetism_add_not_isDoubleHomothetism`: noncommutative
  $M_2(\mathbb{Q})$ and non-unital $\mathbb{Q}$-algebra witnesses.

## Source correspondence

- `main.tex` (`arXiv:2112.00332v1`), Subsection 2.2 (lines 160–194):
  - Double operators (lines 162–166): `DoubleOperator`, `DoubleOperator.algEquivEndProdOp`.
  - Bimultiplications / multiplier algebra (Eq. (7), lines 168–174 & 184):
    `IsBimultiplication`, `Bimultiplication`, `DoubleOperator.bimultiplicationSubalgebra`,
    `Bimultiplication.algEquivSubalgebra`, `Bimultiplication.middleMul`.
  - Double homothetisms and bracket-omission identities (Eq. (8), lines 177–185):
    `IsDoubleHomothetism`, `isDoubleHomothetism_iff_commute`, `DoubleHomothetism`,
    `DoubleHomothetism.middleMul`, `DoubleHomothetism.sandwichOp`,
    `DoubleHomothetism.leftOp_middleMul`, `DoubleHomothetism.rightOp_middleMul`,
    `DoubleHomothetism.middleMul_assoc`, `DoubleHomothetism.sandwichOp_mul_eq`,
    `DoubleHomothetism.mul_sandwichOp_eq`, `DoubleHomothetism.middleMul_leftOp_left`,
    `DoubleHomothetism.middleMul_rightOp_right`, `DoubleHomothetism.middleMul_leftOp_right`,
    `DoubleHomothetism.middleMul_rightOp_left`.
  - Inner homothetisms, ideal in the multiplier algebra, and corona algebra (lines 186–191):
    `isBimultiplication_inner`, `isDoubleHomothetism_inner`, `Bimultiplication.inner`,
    `DoubleHomothetism.inner`, `Bimultiplication.mul_inner`, `Bimultiplication.inner_mul`,
    `Bimultiplication.innerIdeal`, `CoronaAlgebra`, `CoronaAlgebra.mkAlgHom`,
    `CoronaAlgebra.mkAlgHom_eq_zero_iff`.
  - Scalar rescaling homothetisms and unital algebras (line 193): `DoubleHomothetism.scalar`,
    `DoubleHomothetism.scalar_eq_inner_algebraMap`, `Bimultiplication.algEquivOfUnital`,
    `Bimultiplication.isDoubleHomothetism_of_unital`, `CoronaAlgebra.instSubsingletonOfUnital`.

See `README.md` for paper-wide formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_2112_00332

/-! ### 1. Double operators and endomorphism-opposite decomposition -/

/-- A double operator $\sigma = (\vec{\sigma}, \overleftarrow{\sigma})$ on an $R$-module $A$,
consisting of `leftOp` ($a \mapsto \sigma a$) and `rightOp` ($a \mapsto a \sigma$). -/
@[ext]
structure DoubleOperator (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] where
  /-- Left $R$-linear operator $\vec{\sigma} : a \mapsto \sigma a$ on $A$. -/
  leftOp : A →ₗ[R] A
  /-- Right $R$-linear operator $\overleftarrow{\sigma} : a \mapsto a \sigma$ on $A$. -/
  rightOp : A →ₗ[R] A

namespace DoubleOperator

section Semiring
variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- Underlying pair in `(A →ₗ[R] A) × (A →ₗ[R] A)ᵐᵒᵖ` associated to a double operator. -/
def toProdOp (σ : DoubleOperator R A) : (A →ₗ[R] A) × (A →ₗ[R] A)ᵐᵒᵖ :=
  (σ.leftOp, MulOpposite.op σ.rightOp)

lemma toProdOp_injective : Function.Injective (toProdOp (R := R) (A := A))
  | ⟨_, _⟩, ⟨_, _⟩, h => by
    injection h with h₁ h₂; exact DoubleOperator.ext h₁ (MulOpposite.op_injective h₂)

/-- The zero double operator $(0, 0)$. -/
instance instZero : Zero (DoubleOperator R A) := ⟨⟨0, 0⟩⟩
/-- Default `Inhabited` instance on `DoubleOperator R A` given by $(0, 0)$. -/
instance instInhabited : Inhabited (DoubleOperator R A) := ⟨0⟩
/-- The identity double operator $(\mathrm{id}_A, \mathrm{id}_A)$. -/
instance instOne : One (DoubleOperator R A) := ⟨⟨LinearMap.id, LinearMap.id⟩⟩
/-- Componentwise addition of double operators. -/
instance instAdd : Add (DoubleOperator R A) :=
  ⟨fun σ τ ↦ ⟨σ.leftOp + τ.leftOp, σ.rightOp + τ.rightOp⟩⟩
/-- Composition product of double operators (`leftOp` covariant, `rightOp` contravariant). -/
instance instMul : Mul (DoubleOperator R A) :=
  ⟨fun σ τ ↦ ⟨σ.leftOp.comp τ.leftOp, τ.rightOp.comp σ.rightOp⟩⟩
/-- Pointwise scalar action on double operators from any scalar action on `A →ₗ[R] A`. -/
instance instSMul {S : Type*} [SMul S (A →ₗ[R] A)] : SMul S (DoubleOperator R A) :=
  ⟨fun c σ ↦ ⟨c • σ.leftOp, c • σ.rightOp⟩⟩
/-- Natural-number power on `DoubleOperator R A` matching `(A →ₗ[R] A) × (A →ₗ[R] A)ᵐᵒᵖ`. -/
instance instPowNat : Pow (DoubleOperator R A) ℕ :=
  ⟨fun σ n ↦ ⟨σ.leftOp ^ n, MulOpposite.unop (MulOpposite.op σ.rightOp ^ n)⟩⟩
/-- Canonical `NatCast` on `DoubleOperator R A`. -/
instance instNatCast : NatCast (DoubleOperator R A) := ⟨fun n ↦ ⟨(n : A →ₗ[R] A), (n : A →ₗ[R] A)⟩⟩

@[simp, grind =] lemma zero_leftOp : (0 : DoubleOperator R A).leftOp = 0 := rfl
@[simp, grind =] lemma zero_rightOp : (0 : DoubleOperator R A).rightOp = 0 := rfl
@[simp, grind =] lemma one_leftOp : (1 : DoubleOperator R A).leftOp = LinearMap.id := rfl
@[simp, grind =] lemma one_rightOp : (1 : DoubleOperator R A).rightOp = LinearMap.id := rfl
@[simp, grind =] lemma add_leftOp (σ τ : DoubleOperator R A) :
    (σ + τ).leftOp = σ.leftOp + τ.leftOp := rfl
@[simp, grind =] lemma add_rightOp (σ τ : DoubleOperator R A) :
    (σ + τ).rightOp = σ.rightOp + τ.rightOp := rfl
@[simp, grind =] lemma mul_leftOp (σ τ : DoubleOperator R A) :
    (σ * τ).leftOp = σ.leftOp.comp τ.leftOp := rfl
@[simp, grind =] lemma mul_rightOp (σ τ : DoubleOperator R A) :
    (σ * τ).rightOp = τ.rightOp.comp σ.rightOp := rfl
@[simp, grind =] lemma smul_leftOp {S : Type*} [SMul S (A →ₗ[R] A)] (c : S)
    (σ : DoubleOperator R A) : (c • σ).leftOp = c • σ.leftOp := rfl
@[simp, grind =] lemma smul_rightOp {S : Type*} [SMul S (A →ₗ[R] A)] (c : S)
    (σ : DoubleOperator R A) : (c • σ).rightOp = c • σ.rightOp := rfl

/-- Additive commutative monoid structure on `DoubleOperator R A`. -/
instance instAddCommMonoid : AddCommMonoid (DoubleOperator R A) :=
  toProdOp_injective.addCommMonoid toProdOp rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Unital associative semiring structure on `DoubleOperator R A`. -/
instance instSemiring : Semiring (DoubleOperator R A) :=
  toProdOp_injective.semiring toProdOp rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
end Semiring

section AddCommGroup
variable {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]

/-- Componentwise negation of double operators. -/
instance instNeg : Neg (DoubleOperator R A) := ⟨fun σ ↦ ⟨-σ.leftOp, -σ.rightOp⟩⟩
/-- Componentwise subtraction of double operators. -/
instance instSub : Sub (DoubleOperator R A) :=
  ⟨fun σ τ ↦ ⟨σ.leftOp - τ.leftOp, σ.rightOp - τ.rightOp⟩⟩
/-- Canonical `IntCast` on `DoubleOperator R A`. -/
instance instIntCast : IntCast (DoubleOperator R A) := ⟨fun z ↦ ⟨(z : A →ₗ[R] A), (z : A →ₗ[R] A)⟩⟩

@[simp, grind =] lemma neg_leftOp (σ : DoubleOperator R A) : (-σ).leftOp = -σ.leftOp := rfl
@[simp, grind =] lemma neg_rightOp (σ : DoubleOperator R A) : (-σ).rightOp = -σ.rightOp := rfl
@[simp, grind =] lemma sub_leftOp (σ τ : DoubleOperator R A) :
    (σ - τ).leftOp = σ.leftOp - τ.leftOp := rfl
@[simp, grind =] lemma sub_rightOp (σ τ : DoubleOperator R A) :
    (σ - τ).rightOp = σ.rightOp - τ.rightOp := rfl

/-- Additive commutative group structure on `DoubleOperator R A` when $A$ is an additive group. -/
instance instAddCommGroup : AddCommGroup (DoubleOperator R A) :=
  toProdOp_injective.addCommGroup toProdOp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Unital associative ring structure on `DoubleOperator R A` when $A$ is an additive group. -/
instance instRing : Ring (DoubleOperator R A) :=
  toProdOp_injective.ring toProdOp rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
end AddCommGroup

section CommSemiring
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- $R$-module structure on `DoubleOperator R A` over a commutative semiring $R$. -/
instance instModule : Module R (DoubleOperator R A) :=
  toProdOp_injective.module R ⟨⟨toProdOp, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Unital $R$-algebra structure on `DoubleOperator R A` over a commutative semiring $R$. -/
instance instAlgebra : Algebra R (DoubleOperator R A) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : DoubleOperator R A)
      map_one' := one_smul R 1
      map_mul' := fun r s ↦ by
        ext a
        · exact mul_smul r s a
        · exact (mul_comm r s ▸ mul_smul s r a : (r * s) • a = s • r • a)
      map_zero' := zero_smul R 1
      map_add' := fun r s ↦ add_smul r s 1 }
  commutes' r σ :=
    DoubleOperator.ext (LinearMap.ext fun a ↦ (σ.leftOp.map_smul r a).symm)
      (LinearMap.ext fun a ↦ σ.rightOp.map_smul r a)
  smul_def' r σ :=
    DoubleOperator.ext rfl (LinearMap.ext fun a ↦ (σ.rightOp.map_smul r a).symm)

@[simp, grind =] lemma algebraMap_leftOp (r : R) :
    (algebraMap R (DoubleOperator R A) r).leftOp = r • LinearMap.id := rfl
@[simp, grind =] lemma algebraMap_rightOp (r : R) :
    (algebraMap R (DoubleOperator R A) r).rightOp = r • LinearMap.id := rfl

/-- Canonical $R$-algebra isomorphism `DoubleOperator R A ≃ₐ[R] (A →ₗ[R] A) × (A →ₗ[R] A)ᵐᵒᵖ`. -/
def algEquivEndProdOp : DoubleOperator R A ≃ₐ[R] (A →ₗ[R] A) × (A →ₗ[R] A)ᵐᵒᵖ where
  toFun := toProdOp
  invFun p := ⟨p.1, MulOpposite.unop p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =] lemma algEquivEndProdOp_apply (σ : DoubleOperator R A) :
    algEquivEndProdOp σ = (σ.leftOp, MulOpposite.op σ.rightOp) := rfl
@[simp, grind =] lemma algEquivEndProdOp_symm_apply (p : (A →ₗ[R] A) × (A →ₗ[R] A)ᵐᵒᵖ) :
    algEquivEndProdOp.symm p = ⟨p.1, MulOpposite.unop p.2⟩ := rfl
end CommSemiring

end DoubleOperator

/-! ### 2. Bimultiplications, the multiplier algebra, and middle multiplication -/

section IsBimultiplication
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A pair of $R$-linear operators `(leftOp, rightOp)` on an $R$-algebra $A$ is a
*bimultiplication* (or *bitranslation* / *multiplier*) if `leftOp (a * b) = leftOp a * b`,
`rightOp (a * b) = a * rightOp b`, and `a * leftOp b = rightOp a * b` for all $a, b \in A$. -/
def IsBimultiplication (leftOp rightOp : A →ₗ[R] A) : Prop :=
  (∀ a b : A, leftOp (a * b) = leftOp a * b) ∧
    (∀ a b : A, rightOp (a * b) = a * rightOp b) ∧
    (∀ a b : A, a * leftOp b = rightOp a * b)

lemma isBimultiplication_def (leftOp rightOp : A →ₗ[R] A) :
    IsBimultiplication leftOp rightOp =
      ((∀ a b : A, leftOp (a * b) = leftOp a * b) ∧
        (∀ a b : A, rightOp (a * b) = a * rightOp b) ∧
        (∀ a b : A, a * leftOp b = rightOp a * b)) := rfl

@[simp, grind =] lemma isBimultiplication_iff {leftOp rightOp : A →ₗ[R] A} :
    IsBimultiplication leftOp rightOp ↔
      (∀ a b : A, leftOp (a * b) = leftOp a * b) ∧
        (∀ a b : A, rightOp (a * b) = a * rightOp b) ∧
        (∀ a b : A, a * leftOp b = rightOp a * b) := Iff.rfl

/-- The zero operators $(0, 0)$ form a bimultiplication on $A$. -/
theorem isBimultiplication_zero : IsBimultiplication (0 : A →ₗ[R] A) 0 :=
  ⟨fun _ _ ↦ (zero_mul _).symm, fun _ _ ↦ (mul_zero _).symm,
   fun _ _ ↦ (mul_zero _).trans (zero_mul _).symm⟩

/-- The identity operators $(\mathrm{id}_A, \mathrm{id}_A)$ form a bimultiplication on $A$. -/
theorem isBimultiplication_id : IsBimultiplication (LinearMap.id : A →ₗ[R] A) LinearMap.id :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

namespace IsBimultiplication

lemma leftOp_mul {l r : A →ₗ[R] A} (h : IsBimultiplication l r) (a b : A) : l (a * b) = l a * b :=
  h.1 a b
lemma rightOp_mul {l r : A →ₗ[R] A} (h : IsBimultiplication l r) (a b : A) : r (a * b) = a * r b :=
  h.2.1 a b
lemma mul_leftOp_eq_rightOp_mul {l r : A →ₗ[R] A} (h : IsBimultiplication l r) (a b : A) :
    a * l b = r a * b := h.2.2 a b

/-- Sum of two bimultiplications is a bimultiplication. -/
theorem add {l₁ r₁ l₂ r₂ : A →ₗ[R] A} (h₁ : IsBimultiplication l₁ r₁)
    (h₂ : IsBimultiplication l₂ r₂) : IsBimultiplication (l₁ + l₂) (r₁ + r₂) :=
  ⟨fun a b ↦ by simp only [LinearMap.add_apply, h₁.leftOp_mul, h₂.leftOp_mul, add_mul],
   fun a b ↦ by simp only [LinearMap.add_apply, h₁.rightOp_mul, h₂.rightOp_mul, mul_add],
   fun a b ↦ by simp only [LinearMap.add_apply, mul_add, add_mul, h₁.mul_leftOp_eq_rightOp_mul,
     h₂.mul_leftOp_eq_rightOp_mul]⟩

/-- Double-operator composition `(l₁ ∘ l₂, r₂ ∘ r₁)` preserves `IsBimultiplication`. -/
theorem comp {l₁ r₁ l₂ r₂ : A →ₗ[R] A} (h₁ : IsBimultiplication l₁ r₁)
    (h₂ : IsBimultiplication l₂ r₂) : IsBimultiplication (l₁.comp l₂) (r₂.comp r₁) :=
  ⟨fun a b ↦ by simp only [LinearMap.comp_apply, h₂.leftOp_mul, h₁.leftOp_mul],
   fun a b ↦ by simp only [LinearMap.comp_apply, h₁.rightOp_mul, h₂.rightOp_mul],
   fun a b ↦ by simp only [LinearMap.comp_apply, h₁.mul_leftOp_eq_rightOp_mul,
     h₂.mul_leftOp_eq_rightOp_mul]⟩

lemma nsmul (n : ℕ) {l r : A →ₗ[R] A} (h : IsBimultiplication l r) :
    IsBimultiplication (n • l) (n • r) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact isBimultiplication_zero
  | succ _ ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

end IsBimultiplication
end IsBimultiplication

section IsBimultiplicationRing
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

namespace IsBimultiplication

/-- Negation of a bimultiplication is a bimultiplication. -/
theorem neg {l r : A →ₗ[R] A} (h : IsBimultiplication l r) : IsBimultiplication (-l) (-r) :=
  ⟨fun a b ↦ by simp only [LinearMap.neg_apply, h.leftOp_mul, neg_mul],
   fun a b ↦ by simp only [LinearMap.neg_apply, h.rightOp_mul, mul_neg],
   fun a b ↦ by simp only [LinearMap.neg_apply, mul_neg, neg_mul, h.mul_leftOp_eq_rightOp_mul]⟩

/-- Difference of two bimultiplications is a bimultiplication. -/
theorem sub {l₁ r₁ l₂ r₂ : A →ₗ[R] A} (h₁ : IsBimultiplication l₁ r₁)
    (h₂ : IsBimultiplication l₂ r₂) : IsBimultiplication (l₁ - l₂) (r₁ - r₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

lemma zsmul (z : ℤ) {l r : A →ₗ[R] A} (h : IsBimultiplication l r) :
    IsBimultiplication (z • l) (z • r) := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul]; exact h.nsmul n
  | negSucc n => rw [negSucc_zsmul, negSucc_zsmul]; exact (h.nsmul (n + 1)).neg

end IsBimultiplication
end IsBimultiplicationRing

section IsBimultiplicationSMul
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Scaling a bimultiplication by $c \in R$ preserves `IsBimultiplication`. -/
theorem IsBimultiplication.smul (c : R) {l r : A →ₗ[R] A} (h : IsBimultiplication l r) :
    IsBimultiplication (c • l) (c • r) :=
  ⟨fun a b ↦ by simp only [LinearMap.smul_apply, h.leftOp_mul, smul_mul_assoc],
   fun a b ↦ by simp only [LinearMap.smul_apply, h.rightOp_mul, mul_smul_comm],
   fun a b ↦ by simp only [LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc,
     h.mul_leftOp_eq_rightOp_mul]⟩
end IsBimultiplicationSMul

/-- Bundled bimultiplication (bitranslation / multiplier) on an $R$-algebra $A$. -/
@[ext]
structure Bimultiplication (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] extends DoubleOperator R A where
  /-- Left operator is right $A$-linear: $\sigma(ab) = (\sigma a)b$. -/
  leftOp_mul' : ∀ a b : A, leftOp (a * b) = leftOp a * b
  /-- Right operator is left $A$-linear: $(ab)\sigma = a(b\sigma)$. -/
  rightOp_mul' : ∀ a b : A, rightOp (a * b) = a * rightOp b
  /-- Compatibility between left and right actions: $a(\sigma b) = (a\sigma)b$. -/
  mul_leftOp_eq_rightOp_mul' : ∀ a b : A, a * leftOp b = rightOp a * b

namespace Bimultiplication

section Semiring
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

lemma toDoubleOperator_injective : Function.Injective (toDoubleOperator (R := R) (A := A))
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

lemma leftOp_mul (σ : Bimultiplication R A) (a b : A) :
    σ.leftOp (a * b) = σ.leftOp a * b := σ.leftOp_mul' a b
lemma rightOp_mul (σ : Bimultiplication R A) (a b : A) :
    σ.rightOp (a * b) = a * σ.rightOp b := σ.rightOp_mul' a b
lemma mul_leftOp_eq_rightOp_mul (σ : Bimultiplication R A) (a b : A) :
    a * σ.leftOp b = σ.rightOp a * b := σ.mul_leftOp_eq_rightOp_mul' a b

/-- Every bundled `Bimultiplication` satisfies `IsBimultiplication`. -/
theorem isBimultiplication (σ : Bimultiplication R A) :
    IsBimultiplication σ.leftOp σ.rightOp :=
  ⟨σ.leftOp_mul', σ.rightOp_mul', σ.mul_leftOp_eq_rightOp_mul'⟩

/-- Construct a bundled `Bimultiplication` from $R$-linear maps satisfying `IsBimultiplication`. -/
def ofIsBimultiplication (leftOp rightOp : A →ₗ[R] A) (h : IsBimultiplication leftOp rightOp) :
    Bimultiplication R A := ⟨⟨leftOp, rightOp⟩, h.1, h.2.1, h.2.2⟩

lemma ofIsBimultiplication_def (l r : A →ₗ[R] A) (h : IsBimultiplication l r) :
    ofIsBimultiplication l r h = ⟨⟨l, r⟩, h.1, h.2.1, h.2.2⟩ := rfl

@[simp, grind =] lemma ofIsBimultiplication_leftOp (l r : A →ₗ[R] A) (h : IsBimultiplication l r) :
    (ofIsBimultiplication l r h).leftOp = l := rfl
@[simp, grind =] lemma ofIsBimultiplication_rightOp (l r : A →ₗ[R] A) (h : IsBimultiplication l r) :
    (ofIsBimultiplication l r h).rightOp = r := rfl

lemma isBimultiplication_pow (σ : Bimultiplication R A) (n : ℕ) :
    IsBimultiplication ((σ.toDoubleOperator ^ n).leftOp) ((σ.toDoubleOperator ^ n).rightOp) := by
  induction n with
  | zero => exact isBimultiplication_id
  | succ k ih => rw [pow_succ]; exact ih.comp σ.isBimultiplication

/-- The zero bimultiplication $(0, 0)$. -/
instance instZero : Zero (Bimultiplication R A) :=
  ⟨ofIsBimultiplication 0 0 isBimultiplication_zero⟩
/-- Default `Inhabited` instance on `Bimultiplication R A` given by $(0, 0)$. -/
instance instInhabited : Inhabited (Bimultiplication R A) := ⟨0⟩
/-- The identity bimultiplication $(\mathrm{id}_A, \mathrm{id}_A)$. -/
instance instOne : One (Bimultiplication R A) :=
  ⟨ofIsBimultiplication LinearMap.id LinearMap.id isBimultiplication_id⟩
/-- Pointwise addition of bimultiplications. -/
instance instAdd : Add (Bimultiplication R A) :=
  ⟨fun σ τ ↦ ofIsBimultiplication (σ.leftOp + τ.leftOp) (σ.rightOp + τ.rightOp)
    (σ.isBimultiplication.add τ.isBimultiplication)⟩
/-- Composition multiplication in the multiplier algebra `Bimultiplication R A`. -/
instance instMul : Mul (Bimultiplication R A) :=
  ⟨fun σ τ ↦ ofIsBimultiplication (σ.leftOp.comp τ.leftOp) (τ.rightOp.comp σ.rightOp)
    (σ.isBimultiplication.comp τ.isBimultiplication)⟩
/-- Natural-number scalar action on `Bimultiplication R A`. -/
instance instSMulNat : SMul ℕ (Bimultiplication R A) :=
  ⟨fun n σ ↦ ofIsBimultiplication (n • σ.leftOp) (n • σ.rightOp) (σ.isBimultiplication.nsmul n)⟩
/-- Natural-number power on `Bimultiplication R A`. -/
instance instPowNat : Pow (Bimultiplication R A) ℕ :=
  ⟨fun σ n ↦ ofIsBimultiplication ((σ.toDoubleOperator ^ n).leftOp)
    ((σ.toDoubleOperator ^ n).rightOp) (isBimultiplication_pow σ n)⟩
/-- Canonical `NatCast` on `Bimultiplication R A`. -/
instance instNatCast : NatCast (Bimultiplication R A) :=
  ⟨fun n ↦ ofIsBimultiplication (n • LinearMap.id) (n • LinearMap.id)
    (isBimultiplication_id.nsmul n)⟩

@[simp, grind =] lemma zero_leftOp : (0 : Bimultiplication R A).leftOp = 0 := rfl
@[simp, grind =] lemma zero_rightOp : (0 : Bimultiplication R A).rightOp = 0 := rfl
@[simp, grind =] lemma one_leftOp : (1 : Bimultiplication R A).leftOp = LinearMap.id := rfl
@[simp, grind =] lemma one_rightOp : (1 : Bimultiplication R A).rightOp = LinearMap.id := rfl
@[simp, grind =] lemma add_leftOp (σ τ : Bimultiplication R A) :
    (σ + τ).leftOp = σ.leftOp + τ.leftOp := rfl
@[simp, grind =] lemma add_rightOp (σ τ : Bimultiplication R A) :
    (σ + τ).rightOp = σ.rightOp + τ.rightOp := rfl
@[simp, grind =] lemma mul_leftOp (σ τ : Bimultiplication R A) :
    (σ * τ).leftOp = σ.leftOp.comp τ.leftOp := rfl
@[simp, grind =] lemma mul_rightOp (σ τ : Bimultiplication R A) :
    (σ * τ).rightOp = τ.rightOp.comp σ.rightOp := rfl

/-- Additive commutative monoid structure on `Bimultiplication R A`. -/
instance instAddCommMonoid : AddCommMonoid (Bimultiplication R A) :=
  toDoubleOperator_injective.addCommMonoid toDoubleOperator rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Unital associative semiring structure on the multiplier algebra `Bimultiplication R A`. -/
instance instSemiring : Semiring (Bimultiplication R A) :=
  toDoubleOperator_injective.semiring toDoubleOperator rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
end Semiring

section Ring
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- Negation of a bundled bimultiplication. -/
instance instNeg : Neg (Bimultiplication R A) :=
  ⟨fun σ ↦ ofIsBimultiplication (-σ.leftOp) (-σ.rightOp) σ.isBimultiplication.neg⟩
/-- Subtraction of bundled bimultiplications. -/
instance instSub : Sub (Bimultiplication R A) :=
  ⟨fun σ τ ↦ ofIsBimultiplication (σ.leftOp - τ.leftOp) (σ.rightOp - τ.rightOp)
    (σ.isBimultiplication.sub τ.isBimultiplication)⟩
/-- Integer scalar action on `Bimultiplication R A`. -/
instance instSMulInt : SMul ℤ (Bimultiplication R A) :=
  ⟨fun z σ ↦ ofIsBimultiplication (z • σ.leftOp) (z • σ.rightOp) (σ.isBimultiplication.zsmul z)⟩
/-- Canonical `IntCast` on `Bimultiplication R A`. -/
instance instIntCast : IntCast (Bimultiplication R A) :=
  ⟨fun z ↦ ofIsBimultiplication (z • LinearMap.id) (z • LinearMap.id)
    (isBimultiplication_id.zsmul z)⟩

@[simp, grind =] lemma neg_leftOp (σ : Bimultiplication R A) : (-σ).leftOp = -σ.leftOp := rfl
@[simp, grind =] lemma neg_rightOp (σ : Bimultiplication R A) : (-σ).rightOp = -σ.rightOp := rfl
@[simp, grind =] lemma sub_leftOp (σ τ : Bimultiplication R A) :
    (σ - τ).leftOp = σ.leftOp - τ.leftOp := rfl
@[simp, grind =] lemma sub_rightOp (σ τ : Bimultiplication R A) :
    (σ - τ).rightOp = σ.rightOp - τ.rightOp := rfl

/-- Additive commutative group structure on `Bimultiplication R A`. -/
instance instAddCommGroup : AddCommGroup (Bimultiplication R A) :=
  toDoubleOperator_injective.addCommGroup toDoubleOperator rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Unital associative ring structure on the multiplier algebra `Bimultiplication R A`. -/
instance instRing : Ring (Bimultiplication R A) :=
  toDoubleOperator_injective.ring toDoubleOperator rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
end Ring

section Algebra
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Scalar multiplication by $R$ on the multiplier algebra `Bimultiplication R A`. -/
instance instSMul : SMul R (Bimultiplication R A) :=
  ⟨fun c σ ↦ ofIsBimultiplication (c • σ.leftOp) (c • σ.rightOp) (σ.isBimultiplication.smul c)⟩

@[simp, grind =] lemma smul_leftOp (c : R) (σ : Bimultiplication R A) :
    (c • σ).leftOp = c • σ.leftOp := rfl
@[simp, grind =] lemma smul_rightOp (c : R) (σ : Bimultiplication R A) :
    (c • σ).rightOp = c • σ.rightOp := rfl

/-- $R$-module structure on the multiplier algebra `Bimultiplication R A`. -/
instance instModule : Module R (Bimultiplication R A) :=
  toDoubleOperator_injective.module R ⟨⟨toDoubleOperator, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Unital $R$-algebra structure on the multiplier algebra `Bimultiplication R A`. -/
instance instAlgebra : Algebra R (Bimultiplication R A) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : Bimultiplication R A)
      map_one' := one_smul R 1
      map_mul' := fun r s ↦ by
        ext a
        · exact mul_smul r s a
        · exact (mul_comm r s ▸ mul_smul s r a : (r * s) • a = s • r • a)
      map_zero' := zero_smul R 1
      map_add' := fun r s ↦ add_smul r s 1 }
  commutes' r σ :=
    Bimultiplication.ext (LinearMap.ext fun a ↦ (σ.leftOp.map_smul r a).symm)
      (LinearMap.ext fun a ↦ σ.rightOp.map_smul r a)
  smul_def' r σ :=
    Bimultiplication.ext rfl (LinearMap.ext fun a ↦ (σ.rightOp.map_smul r a).symm)

@[simp, grind =] lemma algebraMap_leftOp (r : R) :
    (algebraMap R (Bimultiplication R A) r).leftOp = r • LinearMap.id := rfl
@[simp, grind =] lemma algebraMap_rightOp (r : R) :
    (algebraMap R (Bimultiplication R A) r).rightOp = r • LinearMap.id := rfl
end Algebra

end Bimultiplication

namespace DoubleOperator
section Subalgebra
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The multiplier algebra realized as the unital $R$-subalgebra of `DoubleOperator R A` cut out
by `IsBimultiplication`. -/
def bimultiplicationSubalgebra : Subalgebra R (DoubleOperator R A) where
  carrier := {σ : DoubleOperator R A | IsBimultiplication σ.leftOp σ.rightOp}
  mul_mem' hσ hτ := hσ.comp hτ
  one_mem' := isBimultiplication_id
  add_mem' hσ hτ := hσ.add hτ
  zero_mem' := isBimultiplication_zero
  algebraMap_mem' r := isBimultiplication_id.smul r

@[simp, grind =] lemma mem_bimultiplicationSubalgebra_iff {σ : DoubleOperator R A} :
    σ ∈ bimultiplicationSubalgebra ↔ IsBimultiplication σ.leftOp σ.rightOp := Iff.rfl
end Subalgebra
end DoubleOperator

namespace Bimultiplication

section AlgEquivSubalgebra
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Canonical $R$-algebra isomorphism between `Bimultiplication R A` and
`DoubleOperator.bimultiplicationSubalgebra`. -/
def algEquivSubalgebra :
    Bimultiplication R A ≃ₐ[R] DoubleOperator.bimultiplicationSubalgebra (R := R) (A := A) where
  toFun σ := ⟨σ.toDoubleOperator, σ.isBimultiplication⟩
  invFun σ := ofIsBimultiplication σ.1.leftOp σ.1.rightOp σ.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =] lemma coe_algEquivSubalgebra_apply (σ : Bimultiplication R A) :
    (algEquivSubalgebra σ : DoubleOperator R A) = σ.toDoubleOperator := rfl
end AlgEquivSubalgebra

section MiddleMul
variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- $R$-bilinear middle product $(a, b) \mapsto a \sigma b := (a \sigma) b = a (\sigma b)$ induced
by a bimultiplication $\sigma$ on an associative $R$-algebra $A$. -/
def middleMul (σ : Bimultiplication R A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ σ.rightOp a * b)
    (fun a₁ a₂ b ↦ by rw [map_add, add_mul])
    (fun c a b ↦ by rw [map_smul, smul_mul_assoc])
    (fun a b₁ b₂ ↦ mul_add (σ.rightOp a) b₁ b₂)
    (fun c a b ↦ mul_smul_comm c (σ.rightOp a) b)

@[simp, grind =] lemma middleMul_apply (σ : Bimultiplication R A) (a b : A) :
    σ.middleMul a b = σ.rightOp a * b := rfl

/-- Left-operator presentation $a \sigma b = a (\sigma b)$ of `Bimultiplication.middleMul`. -/
theorem middleMul_eq_mul_leftOp (σ : Bimultiplication R A) (a b : A) :
    σ.middleMul a b = a * σ.leftOp b := (σ.mul_leftOp_eq_rightOp_mul a b).symm

/-- Left $A$-associativity $a (b \sigma c) = (a b) \sigma c$ for `Bimultiplication.middleMul`. -/
theorem mul_middleMul (σ : Bimultiplication R A) (a b c : A) :
    a * σ.middleMul b c = σ.middleMul (a * b) c := by
  rw [σ.middleMul_eq_mul_leftOp b c, σ.middleMul_eq_mul_leftOp (a * b) c, mul_assoc]

/-- Right $A$-associativity $(a \sigma b) c = a \sigma (b c)$ for `Bimultiplication.middleMul`. -/
theorem middleMul_mul (σ : Bimultiplication R A) (a b c : A) :
    σ.middleMul a b * c = σ.middleMul a (b * c) := by simp only [middleMul_apply, mul_assoc]

/-- Associativity $a \sigma (b \sigma c) = (a \sigma b) \sigma c$ of
`Bimultiplication.middleMul`. -/
theorem middleMul_assoc (σ : Bimultiplication R A) (a b c : A) :
    σ.middleMul a (σ.middleMul b c) = σ.middleMul (σ.middleMul a b) c := by
  calc σ.middleMul a (σ.middleMul b c)
      = σ.rightOp a * (b * σ.leftOp c) := by rw [middleMul_apply, σ.middleMul_eq_mul_leftOp b c]
    _ = (σ.rightOp a * b) * σ.leftOp c := (mul_assoc _ _ _).symm
    _ = σ.middleMul (σ.middleMul a b) c := (σ.middleMul_eq_mul_leftOp (σ.middleMul a b) c).symm

/-- Middle compatibility $a \sigma (\sigma b) = (a \sigma) \sigma b$. -/
theorem middleMul_leftOp_right_eq_middleMul_rightOp_left (σ : Bimultiplication R A) (a b : A) :
    σ.middleMul a (σ.leftOp b) = σ.middleMul (σ.rightOp a) b := by
  simp only [middleMul_apply, σ.mul_leftOp_eq_rightOp_mul]
end MiddleMul

end Bimultiplication

/-! ### 3. Double homothetisms, sandwich operators, and bracket-omission identities -/

section IsDoubleHomothetism
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A pair of $R$-linear operators `(leftOp, rightOp)` on $A$ is a *double homothetism* (or
*self-permutable bimultiplication*) if it is a bimultiplication and satisfies
`rightOp (leftOp a) = leftOp (rightOp a)` for all $a \in A$. -/
def IsDoubleHomothetism (leftOp rightOp : A →ₗ[R] A) : Prop :=
  IsBimultiplication leftOp rightOp ∧ ∀ a : A, rightOp (leftOp a) = leftOp (rightOp a)

lemma isDoubleHomothetism_def (leftOp rightOp : A →ₗ[R] A) :
    IsDoubleHomothetism leftOp rightOp =
      (IsBimultiplication leftOp rightOp ∧ ∀ a : A, rightOp (leftOp a) = leftOp (rightOp a)) := rfl

@[simp, grind =] lemma isDoubleHomothetism_iff {leftOp rightOp : A →ₗ[R] A} :
    IsDoubleHomothetism leftOp rightOp ↔
      IsBimultiplication leftOp rightOp ∧ ∀ a : A, rightOp (leftOp a) = leftOp (rightOp a) :=
  Iff.rfl

/-- `(leftOp, rightOp)` is a double homothetism iff it is a bimultiplication whose components
commute in `Module.End R A`. -/
theorem isDoubleHomothetism_iff_commute {leftOp rightOp : A →ₗ[R] A} :
    IsDoubleHomothetism leftOp rightOp ↔
      IsBimultiplication leftOp rightOp ∧ Commute leftOp rightOp := by
  rw [isDoubleHomothetism_iff, commute_iff_eq, LinearMap.ext_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm

/-- The zero operators $(0, 0)$ form a double homothetism on $A$. -/
theorem isDoubleHomothetism_zero : IsDoubleHomothetism (0 : A →ₗ[R] A) 0 :=
  ⟨isBimultiplication_zero, fun _ ↦ rfl⟩

/-- The identity operators $(\mathrm{id}_A, \mathrm{id}_A)$ form a double homothetism on $A$. -/
theorem isDoubleHomothetism_id : IsDoubleHomothetism (LinearMap.id : A →ₗ[R] A) LinearMap.id :=
  ⟨isBimultiplication_id, fun _ ↦ rfl⟩

namespace IsDoubleHomothetism

lemma isBimultiplication {l r : A →ₗ[R] A} (h : IsDoubleHomothetism l r) :
    IsBimultiplication l r := h.1
lemma rightOp_leftOp {l r : A →ₗ[R] A} (h : IsDoubleHomothetism l r) (a : A) :
    r (l a) = l (r a) := h.2 a

/-- The left and right endomorphisms of a double homothetism commute in `Module.End R A`. -/
theorem commute {l r : A →ₗ[R] A} (h : IsDoubleHomothetism l r) : Commute l r :=
  (isDoubleHomothetism_iff_commute.mp h).2

end IsDoubleHomothetism
end IsDoubleHomothetism

section IsDoubleHomothetismRing
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- Negation of a double homothetism is a double homothetism. -/
theorem IsDoubleHomothetism.neg {l r : A →ₗ[R] A} (h : IsDoubleHomothetism l r) :
    IsDoubleHomothetism (-l) (-r) :=
  ⟨h.1.neg, fun a ↦ by simp only [LinearMap.neg_apply, map_neg, neg_neg, h.rightOp_leftOp]⟩
end IsDoubleHomothetismRing

section IsDoubleHomothetismSMul
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Scaling a double homothetism by $c \in R$ preserves `IsDoubleHomothetism`. -/
theorem IsDoubleHomothetism.smul (c : R) {l r : A →ₗ[R] A} (h : IsDoubleHomothetism l r) :
    IsDoubleHomothetism (c • l) (c • r) :=
  ⟨h.1.smul c, fun a ↦ by simp only [LinearMap.smul_apply, map_smul, h.rightOp_leftOp]⟩
end IsDoubleHomothetismSMul

/-- Bundled double homothetism (self-permutable bimultiplication) on an $R$-algebra $A$. -/
@[ext]
structure DoubleHomothetism (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] extends Bimultiplication R A where
  /-- Self-permutability identity $(\sigma a)\sigma = \sigma(a\sigma)$. -/
  rightOp_leftOp' : ∀ a : A, rightOp (leftOp a) = leftOp (rightOp a)

namespace DoubleHomothetism

section Base
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

lemma toBimultiplication_injective : Function.Injective (toBimultiplication (R := R) (A := A))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

lemma rightOp_leftOp (σ : DoubleHomothetism R A) (a : A) :
    σ.rightOp (σ.leftOp a) = σ.leftOp (σ.rightOp a) := σ.rightOp_leftOp' a

/-- Every bundled `DoubleHomothetism` satisfies `IsDoubleHomothetism`. -/
theorem isDoubleHomothetism (σ : DoubleHomothetism R A) :
    IsDoubleHomothetism σ.leftOp σ.rightOp := ⟨σ.isBimultiplication, σ.rightOp_leftOp'⟩

/-- The left and right endomorphisms of a `DoubleHomothetism` commute in `Module.End R A`. -/
theorem commute_leftOp_rightOp (σ : DoubleHomothetism R A) :
    Commute σ.leftOp σ.rightOp := σ.isDoubleHomothetism.commute

/-- Construct a bundled `DoubleHomothetism` from $R$-linear maps satisfying
`IsDoubleHomothetism`. -/
def ofIsDoubleHomothetism (leftOp rightOp : A →ₗ[R] A)
    (h : IsDoubleHomothetism leftOp rightOp) : DoubleHomothetism R A :=
  ⟨Bimultiplication.ofIsBimultiplication leftOp rightOp h.1, h.2⟩

lemma ofIsDoubleHomothetism_def (l r : A →ₗ[R] A) (h : IsDoubleHomothetism l r) :
    ofIsDoubleHomothetism l r h = ⟨Bimultiplication.ofIsBimultiplication l r h.1, h.2⟩ := rfl

@[simp, grind =] lemma ofIsDoubleHomothetism_leftOp (l r : A →ₗ[R] A)
    (h : IsDoubleHomothetism l r) : (ofIsDoubleHomothetism l r h).leftOp = l := rfl
@[simp, grind =] lemma ofIsDoubleHomothetism_rightOp (l r : A →ₗ[R] A)
    (h : IsDoubleHomothetism l r) : (ofIsDoubleHomothetism l r h).rightOp = r := rfl

/-- The zero double homothetism $(0, 0)$. -/
instance instZero : Zero (DoubleHomothetism R A) :=
  ⟨ofIsDoubleHomothetism 0 0 isDoubleHomothetism_zero⟩
/-- Default `Inhabited` instance on `DoubleHomothetism R A` given by $(0, 0)$. -/
instance instInhabited : Inhabited (DoubleHomothetism R A) := ⟨0⟩
/-- The identity double homothetism $(\mathrm{id}_A, \mathrm{id}_A)$. -/
instance instOne : One (DoubleHomothetism R A) :=
  ⟨ofIsDoubleHomothetism LinearMap.id LinearMap.id isDoubleHomothetism_id⟩

@[simp, grind =] lemma zero_leftOp : (0 : DoubleHomothetism R A).leftOp = 0 := rfl
@[simp, grind =] lemma zero_rightOp : (0 : DoubleHomothetism R A).rightOp = 0 := rfl
@[simp, grind =] lemma one_leftOp : (1 : DoubleHomothetism R A).leftOp = LinearMap.id := rfl
@[simp, grind =] lemma one_rightOp : (1 : DoubleHomothetism R A).rightOp = LinearMap.id := rfl

/-- Sandwich operator $a \mapsto \sigma a \sigma := (\sigma a)\sigma = \sigma(a\sigma)$. -/
def sandwichOp (σ : DoubleHomothetism R A) : A →ₗ[R] A := σ.rightOp.comp σ.leftOp

lemma sandwichOp_def (σ : DoubleHomothetism R A) : σ.sandwichOp = σ.rightOp.comp σ.leftOp := rfl

@[simp, grind =] lemma sandwichOp_apply (σ : DoubleHomothetism R A) (a : A) :
    σ.sandwichOp a = σ.rightOp (σ.leftOp a) := rfl

/-- Equivalent presentation $\sigma a \sigma = \sigma(a\sigma)$ of
`DoubleHomothetism.sandwichOp`. -/
theorem sandwichOp_eq_leftOp_rightOp (σ : DoubleHomothetism R A) (a : A) :
    σ.sandwichOp a = σ.leftOp (σ.rightOp a) := σ.rightOp_leftOp a
end Base

section Neg
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- Negation of a bundled double homothetism. -/
instance instNeg : Neg (DoubleHomothetism R A) :=
  ⟨fun σ ↦ ofIsDoubleHomothetism (-σ.leftOp) (-σ.rightOp) σ.isDoubleHomothetism.neg⟩
/-- Involutive negation on `DoubleHomothetism R A`. -/
instance instInvolutiveNeg : InvolutiveNeg (DoubleHomothetism R A) :=
  ⟨fun σ ↦ DoubleHomothetism.ext (neg_neg σ.leftOp) (neg_neg σ.rightOp)⟩

@[simp, grind =] lemma neg_leftOp (σ : DoubleHomothetism R A) : (-σ).leftOp = -σ.leftOp := rfl
@[simp, grind =] lemma neg_rightOp (σ : DoubleHomothetism R A) : (-σ).rightOp = -σ.rightOp := rfl
end Neg

section MulAction
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Scalar multiplication by $R$ on `DoubleHomothetism R A`. -/
instance instSMul : SMul R (DoubleHomothetism R A) :=
  ⟨fun c σ ↦ ofIsDoubleHomothetism (c • σ.leftOp) (c • σ.rightOp) (σ.isDoubleHomothetism.smul c)⟩

@[simp, grind =] lemma smul_leftOp (c : R) (σ : DoubleHomothetism R A) :
    (c • σ).leftOp = c • σ.leftOp := rfl
@[simp, grind =] lemma smul_rightOp (c : R) (σ : DoubleHomothetism R A) :
    (c • σ).rightOp = c • σ.rightOp := rfl

/-- Multiplicative scalar action with zero of $R$ on `DoubleHomothetism R A`. -/
instance instMulActionWithZero : MulActionWithZero R (DoubleHomothetism R A) where
  one_smul σ := DoubleHomothetism.ext (one_smul R σ.leftOp) (one_smul R σ.rightOp)
  mul_smul c₁ c₂ σ := DoubleHomothetism.ext (mul_smul c₁ c₂ σ.leftOp) (mul_smul c₁ c₂ σ.rightOp)
  smul_zero c := DoubleHomothetism.ext (smul_zero c) (smul_zero c)
  zero_smul σ := DoubleHomothetism.ext (zero_smul R σ.leftOp) (zero_smul R σ.rightOp)
end MulAction

section BracketOmission
variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- $R$-bilinear middle product $(a, b) \mapsto a \sigma b := (a\sigma)b = a(\sigma b)$ of a
double homothetism $\sigma$. -/
def middleMul (σ : DoubleHomothetism R A) : A →ₗ[R] A →ₗ[R] A := σ.toBimultiplication.middleMul

lemma middleMul_def (σ : DoubleHomothetism R A) : σ.middleMul = σ.toBimultiplication.middleMul :=
  rfl

@[simp, grind =] lemma middleMul_apply (σ : DoubleHomothetism R A) (a b : A) :
    σ.middleMul a b = σ.rightOp a * b := rfl

/-- Left-operator presentation $a \sigma b = a(\sigma b)$ of `DoubleHomothetism.middleMul`. -/
theorem middleMul_eq_mul_leftOp (σ : DoubleHomothetism R A) (a b : A) :
    σ.middleMul a b = a * σ.leftOp b := σ.toBimultiplication.middleMul_eq_mul_leftOp a b

/-- Left $A$-associativity $a (b \sigma c) = (a b) \sigma c$ for `DoubleHomothetism.middleMul`. -/
theorem mul_middleMul (σ : DoubleHomothetism R A) (a b c : A) :
    a * σ.middleMul b c = σ.middleMul (a * b) c := σ.toBimultiplication.mul_middleMul a b c

/-- Right $A$-associativity $(a \sigma b) c = a \sigma (b c)$ for `DoubleHomothetism.middleMul`. -/
theorem middleMul_mul (σ : DoubleHomothetism R A) (a b c : A) :
    σ.middleMul a b * c = σ.middleMul a (b * c) := σ.toBimultiplication.middleMul_mul a b c

/-- Bracket-omission identity $\sigma(a \sigma b) = (\sigma a) \sigma b$. -/
theorem leftOp_middleMul (σ : DoubleHomothetism R A) (a b : A) :
    σ.leftOp (σ.middleMul a b) = σ.middleMul (σ.leftOp a) b :=
  (σ.leftOp_mul (σ.rightOp a) b).trans (congrArg (· * b) (σ.rightOp_leftOp a).symm)

/-- Bracket-omission identity $(a \sigma b)\sigma = a \sigma (b \sigma)$. -/
theorem rightOp_middleMul (σ : DoubleHomothetism R A) (a b : A) :
    σ.rightOp (σ.middleMul a b) = σ.middleMul a (σ.rightOp b) := by
  rw [σ.middleMul_eq_mul_leftOp, σ.rightOp_mul, σ.rightOp_leftOp, ← σ.middleMul_eq_mul_leftOp]

/-- Bracket-omission associativity $a \sigma (b \sigma c) = (a \sigma b) \sigma c$. -/
theorem middleMul_assoc (σ : DoubleHomothetism R A) (a b c : A) :
    σ.middleMul a (σ.middleMul b c) = σ.middleMul (σ.middleMul a b) c :=
  σ.toBimultiplication.middleMul_assoc a b c

/-- Bracket-omission identity $(\sigma a \sigma) b = \sigma (a \sigma b)$. -/
theorem sandwichOp_mul_eq (σ : DoubleHomothetism R A) (a b : A) :
    σ.sandwichOp a * b = σ.leftOp (σ.middleMul a b) := by
  rw [σ.sandwichOp_eq_leftOp_rightOp, ← σ.leftOp_mul, middleMul_apply]

/-- Bracket-omission identity $a (\sigma b \sigma) = (a \sigma b)\sigma$. -/
theorem mul_sandwichOp_eq (σ : DoubleHomothetism R A) (a b : A) :
    a * σ.sandwichOp b = σ.rightOp (σ.middleMul a b) := by
  rw [sandwichOp_apply, ← σ.rightOp_mul, ← σ.middleMul_eq_mul_leftOp]

/-- Bracket-omission identity $(\sigma a) \sigma b = (\sigma a \sigma) b$. -/
theorem middleMul_leftOp_left (σ : DoubleHomothetism R A) (a b : A) :
    σ.middleMul (σ.leftOp a) b = σ.sandwichOp a * b := rfl

/-- Bracket-omission identity $a \sigma (b \sigma) = a (\sigma b \sigma)$. -/
theorem middleMul_rightOp_right (σ : DoubleHomothetism R A) (a b : A) :
    σ.middleMul a (σ.rightOp b) = a * σ.sandwichOp b := by
  rw [σ.middleMul_eq_mul_leftOp, σ.sandwichOp_eq_leftOp_rightOp]

/-- Double-$\sigma$ middle identity $a \sigma (\sigma b) = a (\sigma (\sigma b))$. -/
theorem middleMul_leftOp_right (σ : DoubleHomothetism R A) (a b : A) :
    σ.middleMul a (σ.leftOp b) = a * σ.leftOp (σ.leftOp b) :=
  σ.middleMul_eq_mul_leftOp a (σ.leftOp b)

/-- Double-$\sigma$ middle identity $(a \sigma) \sigma b = ((a \sigma) \sigma) b$. -/
theorem middleMul_rightOp_left (σ : DoubleHomothetism R A) (a b : A) :
    σ.middleMul (σ.rightOp a) b = σ.rightOp (σ.rightOp a) * b := rfl

/-- Bracket-omission identity $a \sigma (\sigma b) = (a \sigma) \sigma b$. -/
theorem middleMul_leftOp_right_eq_middleMul_rightOp_left (σ : DoubleHomothetism R A) (a b : A) :
    σ.middleMul a (σ.leftOp b) = σ.middleMul (σ.rightOp a) b :=
  σ.toBimultiplication.middleMul_leftOp_right_eq_middleMul_rightOp_left a b
end BracketOmission

end DoubleHomothetism

/-! ### 4. Inner homothetisms, the inner ideal, and the corona algebra -/

section InnerPredicates
variable {R A : Type*} [Semiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left and right multiplication by $s \in A$ on an associative $R$-algebra forms a
bimultiplication. -/
theorem isBimultiplication_inner (s : A) :
    IsBimultiplication (LinearMap.mulLeft R s) (LinearMap.mulRight R s) :=
  ⟨fun a b ↦ (mul_assoc s a b).symm, fun a b ↦ mul_assoc a b s, fun a b ↦ (mul_assoc a s b).symm⟩

/-- Left and right multiplication by $s \in A$ on an associative $R$-algebra forms a double
homothetism. -/
theorem isDoubleHomothetism_inner (s : A) :
    IsDoubleHomothetism (LinearMap.mulLeft R s) (LinearMap.mulRight R s) :=
  ⟨isBimultiplication_inner s, fun a ↦ mul_assoc s a s⟩
end InnerPredicates

section InnerHomothetisms
variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

namespace Bimultiplication

/-- Non-unital $R$-algebra homomorphism $s \mapsto \bar{s} = (a \mapsto sa, a \mapsto as)$. -/
def inner : A →ₙₐ[R] Bimultiplication R A where
  toFun s := ofIsBimultiplication (LinearMap.mulLeft R s) (LinearMap.mulRight R s)
    (isBimultiplication_inner s)
  map_smul' c s :=
    Bimultiplication.ext (LinearMap.ext fun a ↦ smul_mul_assoc c s a)
      (LinearMap.ext fun a ↦ mul_smul_comm c a s)
  map_zero' :=
    Bimultiplication.ext (LinearMap.ext zero_mul) (LinearMap.ext mul_zero)
  map_add' s t :=
    Bimultiplication.ext (LinearMap.ext (add_mul s t)) (LinearMap.ext fun a ↦ mul_add a s t)
  map_mul' s t :=
    Bimultiplication.ext (LinearMap.ext (mul_assoc s t))
      (LinearMap.ext fun a ↦ (mul_assoc a s t).symm)

lemma inner_leftOp (s : A) : (inner (R := R) s).leftOp = LinearMap.mulLeft R s := rfl
lemma inner_rightOp (s : A) : (inner (R := R) s).rightOp = LinearMap.mulRight R s := rfl
@[simp, grind =] lemma inner_leftOp_apply (s a : A) : (inner (R := R) s).leftOp a = s * a := rfl
@[simp, grind =] lemma inner_rightOp_apply (s a : A) : (inner (R := R) s).rightOp a = a * s := rfl
@[grind =] lemma inner_middleMul_apply (s a b : A) :
    (inner (R := R) s).middleMul a b = a * s * b := rfl

/-- Left ideal absorption $\sigma \cdot \bar{s} = \overline{\sigma s}$ in `Bimultiplication R A`. -/
theorem mul_inner (σ : Bimultiplication R A) (s : A) : σ * inner s = inner (σ.leftOp s) :=
  Bimultiplication.ext (LinearMap.ext (σ.leftOp_mul s))
    (LinearMap.ext fun a ↦ (σ.mul_leftOp_eq_rightOp_mul a s).symm)

/-- Right ideal absorption $\bar{s} \cdot \sigma = \overline{s \sigma}$ in
`Bimultiplication R A`. -/
theorem inner_mul (s : A) (σ : Bimultiplication R A) : inner s * σ = inner (σ.rightOp s) :=
  Bimultiplication.ext (LinearMap.ext (σ.mul_leftOp_eq_rightOp_mul s))
    (LinearMap.ext fun a ↦ σ.rightOp_mul a s)

end Bimultiplication

namespace DoubleHomothetism

/-- Inner double homothetism $\bar{s} = (a \mapsto sa, a \mapsto as)$ induced by $s \in A$. -/
def inner (s : A) : DoubleHomothetism R A :=
  ofIsDoubleHomothetism (LinearMap.mulLeft R s) (LinearMap.mulRight R s)
    (isDoubleHomothetism_inner s)

lemma inner_def (s : A) :
    inner (R := R) s = ofIsDoubleHomothetism (LinearMap.mulLeft R s) (LinearMap.mulRight R s)
      (isDoubleHomothetism_inner s) := rfl

@[grind =] lemma inner_toBimultiplication (s : A) :
    (inner (R := R) s).toBimultiplication = Bimultiplication.inner s := rfl
lemma inner_leftOp (s : A) : (inner (R := R) s).leftOp = LinearMap.mulLeft R s := rfl
lemma inner_rightOp (s : A) : (inner (R := R) s).rightOp = LinearMap.mulRight R s := rfl
@[simp, grind =] lemma inner_leftOp_apply (s a : A) : (inner (R := R) s).leftOp a = s * a := rfl
@[simp, grind =] lemma inner_rightOp_apply (s a : A) : (inner (R := R) s).rightOp a = a * s := rfl
@[grind =] lemma inner_middleMul_apply (s a b : A) :
    (inner (R := R) s).middleMul a b = a * s * b := rfl
@[grind =] lemma inner_sandwichOp_apply (s a : A) :
    (inner (R := R) s).sandwichOp a = s * a * s := rfl
@[simp, grind =] lemma inner_zero : inner (R := R) (0 : A) = 0 :=
  DoubleHomothetism.ext (LinearMap.ext zero_mul) (LinearMap.ext mul_zero)
@[simp, grind =] lemma inner_smul (c : R) (s : A) : inner (R := R) (c • s) = c • inner s :=
  DoubleHomothetism.ext (LinearMap.ext fun a ↦ smul_mul_assoc c s a)
    (LinearMap.ext fun a ↦ mul_smul_comm c a s)

end DoubleHomothetism
end InnerHomothetisms

/-- Two-sided ideal of inner homothetisms $\{\bar{s} \mid s \in A\}$ inside the multiplier algebra
`Bimultiplication R A`. -/
noncomputable def Bimultiplication.innerIdeal (R A : Type*) [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    TwoSidedIdeal (Bimultiplication R A) :=
  TwoSidedIdeal.mk' (Set.range (Bimultiplication.inner (R := R) (A := A)))
    ⟨0, map_zero _⟩
    (by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, map_add _ s t⟩)
    (by rintro _ ⟨s, rfl⟩; exact ⟨-s, map_neg _ s⟩)
    (by rintro σ _ ⟨s, rfl⟩; exact ⟨σ.leftOp s, (Bimultiplication.mul_inner σ s).symm⟩)
    (by rintro _ τ ⟨s, rfl⟩; exact ⟨τ.rightOp s, (Bimultiplication.inner_mul s τ).symm⟩)

/-- Algebraic corona algebra $\Omega(A) / \overline{A}$ of an associative $R$-algebra $A$, defined
as the quotient of `Bimultiplication R A` by `Bimultiplication.innerIdeal R A`. -/
@[ext]
structure CoronaAlgebra (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] where
  /-- Construct a corona algebra element from a congruence class modulo inner homothetisms. -/
  ofQuot ::
  /-- Underlying quotient element in `(Bimultiplication.innerIdeal R A).ringCon.Quotient`. -/
  toQuot : (Bimultiplication.innerIdeal R A).ringCon.Quotient

section InnerIdealAndCorona
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

@[simp, grind =] lemma DoubleHomothetism.inner_neg (s : A) :
    DoubleHomothetism.inner (R := R) (-s) = -DoubleHomothetism.inner s :=
  DoubleHomothetism.ext (LinearMap.ext (neg_mul s)) (LinearMap.ext fun a ↦ mul_neg a s)

namespace Bimultiplication

@[simp, grind =] lemma mem_innerIdeal_iff {σ : Bimultiplication R A} :
    σ ∈ innerIdeal R A ↔ ∃ s : A, inner s = σ :=
  TwoSidedIdeal.mem_mk' (Set.range (inner (R := R) (A := A))) _ _ _ _ _ σ

/-- `Bimultiplication.innerIdeal R A` is closed under $R$-scalar multiplication. -/
theorem smul_mem_innerIdeal (c : R) {σ : Bimultiplication R A} (hσ : σ ∈ innerIdeal R A) :
    c • σ ∈ innerIdeal R A := by
  rcases mem_innerIdeal_iff.mp hσ with ⟨s, rfl⟩
  exact mem_innerIdeal_iff.mpr ⟨c • s, map_smul inner c s⟩

end Bimultiplication

namespace CoronaAlgebra

lemma toQuot_injective : Function.Injective (toQuot (R := R) (A := A))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Zero element of `CoronaAlgebra R A`. -/
noncomputable instance instZero : Zero (CoronaAlgebra R A) := ⟨⟨0⟩⟩
/-- Default `Inhabited` instance on `CoronaAlgebra R A` given by `0`. -/
noncomputable instance instInhabited : Inhabited (CoronaAlgebra R A) := ⟨0⟩
/-- Multiplicative identity of `CoronaAlgebra R A`. -/
noncomputable instance instOne : One (CoronaAlgebra R A) := ⟨⟨1⟩⟩
/-- Addition on `CoronaAlgebra R A`. -/
noncomputable instance instAdd : Add (CoronaAlgebra R A) := ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
/-- Multiplication on `CoronaAlgebra R A`. -/
noncomputable instance instMul : Mul (CoronaAlgebra R A) := ⟨fun x y ↦ ⟨x.toQuot * y.toQuot⟩⟩
/-- Negation on `CoronaAlgebra R A`. -/
noncomputable instance instNeg : Neg (CoronaAlgebra R A) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
/-- Subtraction on `CoronaAlgebra R A`. -/
noncomputable instance instSub : Sub (CoronaAlgebra R A) := ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
/-- Scalar action on `CoronaAlgebra R A` inherited from `(innerIdeal R A).ringCon.Quotient`. -/
noncomputable instance instSMul {S : Type*}
    [SMul S (Bimultiplication.innerIdeal R A).ringCon.Quotient] :
    SMul S (CoronaAlgebra R A) := ⟨fun c x ↦ ⟨c • x.toQuot⟩⟩
/-- Natural-number power on `CoronaAlgebra R A`. -/
noncomputable instance instPowNat : Pow (CoronaAlgebra R A) ℕ := ⟨fun x n ↦ ⟨x.toQuot ^ n⟩⟩
/-- Canonical `NatCast` on `CoronaAlgebra R A`. -/
noncomputable instance instNatCast : NatCast (CoronaAlgebra R A) := ⟨fun n ↦ ⟨n⟩⟩
/-- Canonical `IntCast` on `CoronaAlgebra R A`. -/
noncomputable instance instIntCast : IntCast (CoronaAlgebra R A) := ⟨fun z ↦ ⟨z⟩⟩

/-- Unital associative ring structure on `CoronaAlgebra R A`. -/
noncomputable instance instRing : Ring (CoronaAlgebra R A) :=
  toQuot_injective.ring toQuot rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- $R$-module structure on `CoronaAlgebra R A`. -/
noncomputable instance instModule : Module R (CoronaAlgebra R A) :=
  toQuot_injective.module R ⟨⟨toQuot, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Unital $R$-algebra structure on the corona algebra `CoronaAlgebra R A`. -/
noncomputable instance instAlgebra : Algebra R (CoronaAlgebra R A) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R _ r⟩
      map_one' := CoronaAlgebra.ext (map_one _)
      map_mul' := fun r s ↦ CoronaAlgebra.ext (map_mul _ r s)
      map_zero' := CoronaAlgebra.ext (map_zero _)
      map_add' := fun r s ↦ CoronaAlgebra.ext (map_add _ r s) }
  commutes' r x := CoronaAlgebra.ext (Algebra.commutes r x.toQuot)
  smul_def' r x := CoronaAlgebra.ext (Algebra.smul_def r x.toQuot)

/-- Canonical surjective $R$-algebra quotient map onto `CoronaAlgebra R A`. -/
noncomputable def mkAlgHom : Bimultiplication R A →ₐ[R] CoronaAlgebra R A where
  toFun σ := ⟨(Bimultiplication.innerIdeal R A).ringCon.mkₐ R σ⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The quotient homomorphism `CoronaAlgebra.mkAlgHom` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom (R := R) (A := A)) := fun x ↦ by
  obtain ⟨σ, hσ⟩ := (Bimultiplication.innerIdeal R A).ringCon.mkₐ_surjective (α := R) x.toQuot
  exact ⟨σ, CoronaAlgebra.ext hσ⟩

/-- Quotient induction principle for `CoronaAlgebra R A`. -/
@[elab_as_elim]
theorem induction_on {motive : CoronaAlgebra R A → Prop} (x : CoronaAlgebra R A)
    (h : ∀ σ : Bimultiplication R A, motive (mkAlgHom σ)) : motive x := by
  obtain ⟨σ, rfl⟩ := mkAlgHom_surjective x; exact h σ

/-- Two bimultiplications have equal images in `CoronaAlgebra R A` iff their difference is inner. -/
theorem mkAlgHom_eq_iff (σ τ : Bimultiplication R A) :
    mkAlgHom σ = mkAlgHom τ ↔ ∃ s : A, Bimultiplication.inner s = σ - τ :=
  (CoronaAlgebra.ext_iff.trans Quotient.eq'').trans
    ((TwoSidedIdeal.rel_iff _ σ τ).trans Bimultiplication.mem_innerIdeal_iff)

/-- A bimultiplication maps to `0` in `CoronaAlgebra R A` if and only if it is inner. -/
@[grind =] theorem mkAlgHom_eq_zero_iff (σ : Bimultiplication R A) :
    mkAlgHom σ = 0 ↔ ∃ s : A, Bimultiplication.inner s = σ := by
  rw [← map_zero (mkAlgHom (R := R) (A := A)), mkAlgHom_eq_iff, sub_zero]

/-- Every inner bimultiplication maps to `0` in `CoronaAlgebra R A`. -/
@[simp, grind =] theorem mkAlgHom_inner (s : A) :
    mkAlgHom (Bimultiplication.inner (R := R) s) = 0 := (mkAlgHom_eq_zero_iff _).mpr ⟨s, rfl⟩

end CoronaAlgebra
end InnerIdealAndCorona

/-! ### 5. Scalar rescaling homothetisms and unital characterization -/

section ScalarHomothetisms
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Scalar rescaling `(lam • id, lam • id)` by $\lambda \in R$ is a bimultiplication. -/
theorem isBimultiplication_smul_id (lam : R) :
    IsBimultiplication (lam • (LinearMap.id : A →ₗ[R] A)) (lam • LinearMap.id) :=
  isBimultiplication_id.smul lam

/-- Scalar rescaling `(lam • id, lam • id)` by $\lambda \in R$ is a double homothetism. -/
theorem isDoubleHomothetism_smul_id (lam : R) :
    IsDoubleHomothetism (lam • (LinearMap.id : A →ₗ[R] A)) (lam • LinearMap.id) :=
  isDoubleHomothetism_id.smul lam

namespace DoubleHomothetism

/-- Scalar rescaling double homothetism $\lambda \mapsto (\lambda\,\mathrm{id}_A,
\lambda\,\mathrm{id}_A)$ for $\lambda \in R$. -/
def scalar (lam : R) : DoubleHomothetism R A :=
  ofIsDoubleHomothetism (lam • LinearMap.id) (lam • LinearMap.id) (isDoubleHomothetism_smul_id lam)

lemma scalar_def (lam : R) :
    scalar (A := A) lam = ofIsDoubleHomothetism (lam • LinearMap.id) (lam • LinearMap.id)
      (isDoubleHomothetism_smul_id lam) := rfl

@[grind =] lemma scalar_toBimultiplication (lam : R) :
    (scalar (A := A) lam).toBimultiplication = algebraMap R (Bimultiplication R A) lam := rfl
lemma scalar_leftOp (lam : R) : (scalar (A := A) lam).leftOp = lam • LinearMap.id := rfl
lemma scalar_rightOp (lam : R) : (scalar (A := A) lam).rightOp = lam • LinearMap.id := rfl
@[simp, grind =] lemma scalar_leftOp_apply (lam : R) (a : A) :
    (scalar (A := A) lam).leftOp a = lam • a := rfl
@[simp, grind =] lemma scalar_rightOp_apply (lam : R) (a : A) :
    (scalar (A := A) lam).rightOp a = lam • a := rfl
@[grind =] lemma scalar_sandwichOp_apply (lam : R) (a : A) :
    (scalar (A := A) lam).sandwichOp a = (lam * lam) • a := (mul_smul lam lam a).symm
@[simp, grind =] lemma scalar_zero : scalar (A := A) (0 : R) = 0 := by
  ext a <;> exact zero_smul R a
@[simp, grind =] lemma scalar_one : scalar (A := A) (1 : R) = 1 := by
  ext a <;> exact one_smul R a
@[grind =] lemma scalar_smul (c lam : R) : scalar (A := A) (c • lam) = c • scalar lam := by
  ext a <;> exact mul_smul c lam a

end DoubleHomothetism
end ScalarHomothetisms

section ScalarMiddleMul
variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

@[grind =] lemma DoubleHomothetism.scalar_middleMul_apply (lam : R) (a b : A) :
    (DoubleHomothetism.scalar (A := A) lam).middleMul a b = lam • (a * b) := smul_mul_assoc lam a b
end ScalarMiddleMul

section ScalarRing
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

@[simp, grind =] lemma DoubleHomothetism.scalar_neg (lam : R) :
    DoubleHomothetism.scalar (A := A) (-lam) = -DoubleHomothetism.scalar lam := by
  ext a <;> exact neg_smul lam a
end ScalarRing

section UnitalSemiring
variable {R A : Type*} [Semiring R] [Semiring A] [Module R A]

/-- On a unital associative $R$-algebra $A$, every bimultiplication agrees at $1 \in A$:
$\sigma(1) = 1\sigma$. -/
theorem Bimultiplication.leftOp_one_eq_rightOp_one (σ : Bimultiplication R A) :
    σ.leftOp 1 = σ.rightOp 1 :=
  (one_mul _).symm.trans ((σ.mul_leftOp_eq_rightOp_mul 1 1).trans (mul_one _))

/-- On a unital associative $R$-algebra $A$, every bimultiplication is automatically a double
homothetism (self-permutable). -/
theorem IsBimultiplication.isDoubleHomothetism_of_unital {leftOp rightOp : A →ₗ[R] A}
    (h : IsBimultiplication leftOp rightOp) : IsDoubleHomothetism leftOp rightOp := by
  refine ⟨h, fun a ↦ ?_⟩
  have h1 : leftOp 1 = rightOp 1 :=
    (one_mul _).symm.trans ((h.mul_leftOp_eq_rightOp_mul 1 1).trans (mul_one _))
  have hl : ∀ x : A, leftOp x = leftOp 1 * x := fun x ↦ by
    simpa only [one_mul] using h.leftOp_mul 1 x
  have hr : ∀ x : A, rightOp x = x * leftOp 1 := fun x ↦ by
    rw [h1]; simpa only [mul_one] using h.rightOp_mul x 1
  rw [hl a, hr (leftOp 1 * a), hr a, hl (a * leftOp 1), mul_assoc]

/-- Every bundled `Bimultiplication` on a unital associative $R$-algebra is self-permutable. -/
theorem Bimultiplication.isDoubleHomothetism_of_unital (σ : Bimultiplication R A) :
    IsDoubleHomothetism σ.leftOp σ.rightOp := σ.isBimultiplication.isDoubleHomothetism_of_unital

/-- On a unital associative $R$-algebra $A$, `DoubleHomothetism R A` and `Bimultiplication R A`
coincide via `toBimultiplication`. -/
def DoubleHomothetism.equivBimultiplicationOfUnital :
    DoubleHomothetism R A ≃ Bimultiplication R A where
  toFun := DoubleHomothetism.toBimultiplication
  invFun σ := ⟨σ, σ.isDoubleHomothetism_of_unital.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma DoubleHomothetism.equivBimultiplicationOfUnital_apply
    (σ : DoubleHomothetism R A) :
    DoubleHomothetism.equivBimultiplicationOfUnital σ = σ.toBimultiplication := rfl
end UnitalSemiring

section UnitalAlgebra
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- On a unital associative $R$-algebra $A$, the scalar rescaling homothetism by $\lambda \in R$
coincides with the inner homothetism $\overline{\lambda 1_A}$. -/
theorem DoubleHomothetism.scalar_eq_inner_algebraMap (lam : R) :
    DoubleHomothetism.scalar (A := A) lam = DoubleHomothetism.inner (algebraMap R A lam) := by
  ext a
  · exact Algebra.smul_def lam a
  · exact (Algebra.smul_def lam a).trans (Algebra.commutes lam a)

@[simp, grind =] lemma Bimultiplication.inner_one : Bimultiplication.inner (R := R) (1 : A) = 1 :=
  Bimultiplication.ext (LinearMap.ext one_mul) (LinearMap.ext mul_one)
@[simp, grind =] lemma DoubleHomothetism.inner_one : DoubleHomothetism.inner (R := R) (1 : A) = 1 :=
  DoubleHomothetism.ext (LinearMap.ext one_mul) (LinearMap.ext mul_one)

/-- On a unital associative $R$-algebra $A$, every bimultiplication $\sigma$ equals the inner
bimultiplication $\overline{\sigma(1)}$. -/
theorem Bimultiplication.eq_inner_leftOp_one (σ : Bimultiplication R A) :
    σ = Bimultiplication.inner (σ.leftOp 1) := by
  ext a
  · exact (congrArg σ.leftOp (one_mul a).symm).trans (σ.leftOp_mul 1 a)
  · exact (congrArg σ.rightOp (mul_one a).symm).trans
      ((σ.rightOp_mul a 1).trans (congrArg (a * ·) σ.leftOp_one_eq_rightOp_one.symm))

/-- Canonical unital $R$-algebra isomorphism identifying a unital associative $R$-algebra $A$ with
its multiplier algebra `Bimultiplication R A` via $s \mapsto \bar{s}$. -/
def Bimultiplication.algEquivOfUnital : A ≃ₐ[R] Bimultiplication R A where
  toFun := Bimultiplication.inner
  invFun σ := σ.leftOp 1
  left_inv := mul_one
  right_inv σ := (Bimultiplication.eq_inner_leftOp_one σ).symm
  map_mul' := map_mul Bimultiplication.inner
  map_add' := map_add Bimultiplication.inner
  commutes' r := by
    ext a
    · exact (Algebra.smul_def r a).symm
    · exact (Algebra.commutes r a).symm.trans (Algebra.smul_def r a).symm

@[simp, grind =] lemma Bimultiplication.algEquivOfUnital_apply (s : A) :
    Bimultiplication.algEquivOfUnital (R := R) s = Bimultiplication.inner s := rfl
@[simp, grind =] lemma Bimultiplication.algEquivOfUnital_symm_apply (σ : Bimultiplication R A) :
    (Bimultiplication.algEquivOfUnital (R := R) (A := A)).symm σ = σ.leftOp 1 := rfl
end UnitalAlgebra

section UnitalCorona
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- On a unital associative $R$-algebra $A$, every bimultiplication is inner, so the corona algebra
`CoronaAlgebra R A` is trivial (`Subsingleton`). -/
instance CoronaAlgebra.instSubsingletonOfUnital : Subsingleton (CoronaAlgebra R A) :=
  ⟨fun x y ↦ by
    induction x using CoronaAlgebra.induction_on with | h σ =>
    induction y using CoronaAlgebra.induction_on with | h τ =>
    rw [σ.eq_inner_leftOp_one, τ.eq_inner_leftOp_one, mkAlgHom_inner, mkAlgHom_inner]⟩
end UnitalCorona

/-! ### 6. Noncommutative matrix and non-unital corona witnesses over $\mathbb{Q}$ -/

section NoncommutativeMatrixWitness

/-- Inner double homothetism $\overline{E_{00}}$ on $M_2(\mathbb{Q})$ induced by
`Matrix.single 0 0 1`. -/
def DoubleHomothetism.matTwoE00 : DoubleHomothetism ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  DoubleHomothetism.inner (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))

/-- On the noncommutative unital algebra $M_2(\mathbb{Q})$, the inner double homothetism
$\overline{E_{00}}$ has distinct left and right operators (`leftOp ≠ rightOp`). -/
theorem DoubleHomothetism.matTwoE00_leftOp_ne_rightOp :
    (DoubleHomothetism.inner (R := ℚ)
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))).leftOp ≠
    (DoubleHomothetism.inner (R := ℚ)
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))).rightOp := by
  intro h
  have hne10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h01 := congrFun (congrFun
    (LinearMap.congr_fun h (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) 0) 1
  simp only [DoubleHomothetism.inner_leftOp_apply, DoubleHomothetism.inner_rightOp_apply,
    Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ hne10,
    Matrix.single_apply, and_self, ↓reduceIte, Matrix.zero_apply] at h01
  norm_num at h01

/-- On $M_2(\mathbb{Q})$, $\overline{E_{00}}$ is not a scalar rescaling homothetism for any
$\lambda \in \mathbb{Q}$. -/
theorem DoubleHomothetism.matTwoE00_ne_scalar (lam : ℚ) :
    DoubleHomothetism.inner (R := ℚ) (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) ≠
      DoubleHomothetism.scalar lam := by
  intro h
  apply DoubleHomothetism.matTwoE00_leftOp_ne_rightOp
  rw [h, DoubleHomothetism.scalar_leftOp, DoubleHomothetism.scalar_rightOp]

end NoncommutativeMatrixWitness

/-- Two-dimensional carrier $R \oplus R$ equipped with componentwise module operations and
identically zero multiplication $a \cdot b = 0$. -/
@[ext]
structure ZeroMulPair (R : Type*) where
  /-- Underlying pair in $R \times R$. -/
  val : R × R

namespace ZeroMulPair

lemma val_injective {R : Type*} : Function.Injective (val (R := R))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Componentwise scalar multiplication on `ZeroMulPair R`. -/
instance instSMul {S R : Type*} [SMul S (R × R)] : SMul S (ZeroMulPair R) :=
  ⟨fun c x ↦ ⟨c • x.val⟩⟩

section AlgebraStructure
variable {R : Type*} [CommRing R]

/-- Zero element $(0, 0)$ of `ZeroMulPair R`. -/
instance instZero : Zero (ZeroMulPair R) := ⟨⟨0⟩⟩
/-- Default `Inhabited` instance on `ZeroMulPair R` given by $(0, 0)$. -/
instance instInhabited : Inhabited (ZeroMulPair R) := ⟨0⟩
/-- Componentwise addition on `ZeroMulPair R`. -/
instance instAdd : Add (ZeroMulPair R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Componentwise negation on `ZeroMulPair R`. -/
instance instNeg : Neg (ZeroMulPair R) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Componentwise subtraction on `ZeroMulPair R`. -/
instance instSub : Sub (ZeroMulPair R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Identically zero multiplication $x \cdot y = 0$ on `ZeroMulPair R`. -/
instance instMul : Mul (ZeroMulPair R) := ⟨fun _ _ ↦ 0⟩

@[simp, grind =] lemma zero_val : (0 : ZeroMulPair R).val = 0 := rfl
@[simp, grind =] lemma add_val (x y : ZeroMulPair R) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] lemma mul_eq_zero (x y : ZeroMulPair R) : x * y = 0 := rfl

/-- Additive commutative group structure on `ZeroMulPair R`. -/
instance instAddCommGroup : AddCommGroup (ZeroMulPair R) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital commutative associative ring structure on `ZeroMulPair R` with zero product. -/
instance instNonUnitalCommRing : NonUnitalCommRing (ZeroMulPair R) where
  __ := instAddCommGroup
  __ := instMul
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl

/-- $R$-module structure on `ZeroMulPair R`. -/
instance instModule : Module R (ZeroMulPair R) :=
  val_injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
/-- Trivial scalar-tower compatibility on `ZeroMulPair R`. -/
instance instIsScalarTower : IsScalarTower R (ZeroMulPair R) (ZeroMulPair R) :=
  ⟨fun c _ _ ↦ (smul_zero c).symm⟩
/-- Trivial scalar-commutativity compatibility on `ZeroMulPair R`. -/
instance instSMulCommClass : SMulCommClass R (ZeroMulPair R) (ZeroMulPair R) :=
  ⟨fun c _ _ ↦ smul_zero c⟩

/-- Linear equivalence between `ZeroMulPair R` and `R × R`. -/
def linearEquivProd : ZeroMulPair R ≃ₗ[R] R × R where
  toFun := val
  invFun p := ⟨p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every pair `(f, g)` of $R$-linear endomorphisms of `ZeroMulPair R` is a bimultiplication. -/
theorem isBimultiplication_of_linearMap (f g : ZeroMulPair R →ₗ[R] ZeroMulPair R) :
    IsBimultiplication f g :=
  ⟨fun _ _ ↦ by simp only [mul_eq_zero, map_zero],
   fun _ _ ↦ by simp only [mul_eq_zero, map_zero],
   fun _ _ ↦ by simp only [mul_eq_zero]⟩

/-- Every inner bimultiplication on `ZeroMulPair R` is zero. -/
@[simp, grind =] theorem bimultiplication_inner_eq_zero (s : ZeroMulPair R) :
    Bimultiplication.inner (R := R) s = 0 := by
  ext a <;> simp only [Bimultiplication.inner_leftOp_apply, Bimultiplication.inner_rightOp_apply,
    mul_eq_zero, Bimultiplication.zero_leftOp, Bimultiplication.zero_rightOp, LinearMap.zero_apply]
end AlgebraStructure

section RatWitnesses

/-- First-coordinate projection `(x, y) ↦ (x, 0)` on `ZeroMulPair ℚ`. -/
def fstProjLin : ZeroMulPair ℚ →ₗ[ℚ] ZeroMulPair ℚ :=
  linearEquivProd.symm.toLinearMap.comp
    (((LinearMap.fst ℚ ℚ ℚ).prod 0).comp linearEquivProd.toLinearMap)

/-- Off-diagonal shear `(x, y) ↦ (y, 0)` on `ZeroMulPair ℚ`. -/
def sndToFstLin : ZeroMulPair ℚ →ₗ[ℚ] ZeroMulPair ℚ :=
  linearEquivProd.symm.toLinearMap.comp
    (((LinearMap.snd ℚ ℚ ℚ).prod 0).comp linearEquivProd.toLinearMap)

/-- Coordinate swap `(x, y) ↦ (y, x)` on `ZeroMulPair ℚ`. -/
def swapLin : ZeroMulPair ℚ →ₗ[ℚ] ZeroMulPair ℚ :=
  linearEquivProd.symm.toLinearMap.comp
    (((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)).comp linearEquivProd.toLinearMap)

/-- In the corona algebra of `ZeroMulPair ℚ`, `1 ≠ 0` because `(id, id)` is not inner. -/
theorem coronaAlgebra_one_ne_zero : (1 : CoronaAlgebra ℚ (ZeroMulPair ℚ)) ≠ 0 := by
  intro h10
  have hmem : ∃ s : ZeroMulPair ℚ, Bimultiplication.inner s = (1 : Bimultiplication ℚ _) := by
    rwa [← map_one (CoronaAlgebra.mkAlgHom (R := ℚ) (A := ZeroMulPair ℚ)),
      CoronaAlgebra.mkAlgHom_eq_zero_iff] at h10
  rcases hmem with ⟨s, hs⟩
  rw [bimultiplication_inner_eq_zero] at hs
  exact zero_ne_one
    (congrArg (fun σ : Bimultiplication ℚ (ZeroMulPair ℚ) ↦ (σ.leftOp ⟨(1, 0)⟩).val.1) hs)

/-- The corona algebra `CoronaAlgebra ℚ (ZeroMulPair ℚ)` is nontrivial (`1 ≠ 0`). -/
instance instNontrivialCoronaAlgebra : Nontrivial (CoronaAlgebra ℚ (ZeroMulPair ℚ)) :=
  ⟨⟨1, 0, coronaAlgebra_one_ne_zero⟩⟩

/-- `(fstProjLin, sndToFstLin)` is a bimultiplication on `ZeroMulPair ℚ` that fails
`IsDoubleHomothetism`. -/
theorem exists_bimultiplication_not_isDoubleHomothetism :
    ∃ σ : Bimultiplication ℚ (ZeroMulPair ℚ), ¬ IsDoubleHomothetism σ.leftOp σ.rightOp :=
  ⟨Bimultiplication.ofIsBimultiplication fstProjLin sndToFstLin
    (isBimultiplication_of_linearMap fstProjLin sndToFstLin),
   fun h ↦ zero_ne_one (congrArg (fun z : ZeroMulPair ℚ ↦ z.val.1) (h.rightOp_leftOp ⟨(0, 1)⟩))⟩

/-- Double homothetisms are not closed under composition in `Bimultiplication`: `(fstProjLin,
fstProjLin)` and `(swapLin, swapLin)` are double homothetisms on `ZeroMulPair ℚ` whose product in
the multiplier algebra fails `IsDoubleHomothetism`. -/
theorem exists_doubleHomothetism_mul_not_isDoubleHomothetism :
    ∃ σ τ : DoubleHomothetism ℚ (ZeroMulPair ℚ),
      ¬ IsDoubleHomothetism (σ.toBimultiplication * τ.toBimultiplication).leftOp
          (σ.toBimultiplication * τ.toBimultiplication).rightOp :=
  ⟨DoubleHomothetism.ofIsDoubleHomothetism fstProjLin fstProjLin
      ⟨isBimultiplication_of_linearMap fstProjLin fstProjLin, fun _ ↦ rfl⟩,
   DoubleHomothetism.ofIsDoubleHomothetism swapLin swapLin
      ⟨isBimultiplication_of_linearMap swapLin swapLin, fun _ ↦ rfl⟩,
   fun h ↦ zero_ne_one (congrArg (fun z : ZeroMulPair ℚ ↦ z.val.1) (h.rightOp_leftOp ⟨(1, 0)⟩))⟩

/-- Double homothetisms are not closed under addition in `Bimultiplication`: `(fstProjLin, 0)` and
`(0, sndToFstLin)` are double homothetisms on `ZeroMulPair ℚ` whose sum in the multiplier algebra
fails `IsDoubleHomothetism`. -/
theorem exists_doubleHomothetism_add_not_isDoubleHomothetism :
    ∃ σ τ : DoubleHomothetism ℚ (ZeroMulPair ℚ),
      ¬ IsDoubleHomothetism (σ.toBimultiplication + τ.toBimultiplication).leftOp
          (σ.toBimultiplication + τ.toBimultiplication).rightOp := by
  refine ⟨DoubleHomothetism.ofIsDoubleHomothetism fstProjLin 0
      ⟨isBimultiplication_of_linearMap fstProjLin 0,
       fun _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩,
    DoubleHomothetism.ofIsDoubleHomothetism 0 sndToFstLin
      ⟨isBimultiplication_of_linearMap 0 sndToFstLin,
       fun _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩, fun h ↦ ?_⟩
  have h01 : (((0 : ZeroMulPair ℚ →ₗ[ℚ] ZeroMulPair ℚ) + sndToFstLin)
      ((fstProjLin + 0) ⟨(0, 1)⟩)).val.1 =
    ((fstProjLin + 0)
      (((0 : ZeroMulPair ℚ →ₗ[ℚ] ZeroMulPair ℚ) + sndToFstLin) ⟨(0, 1)⟩)).val.1 :=
    congrArg (fun z : ZeroMulPair ℚ ↦ z.val.1) (h.rightOp_leftOp ⟨(0, 1)⟩)
  rw [zero_add, add_zero] at h01
  exact zero_ne_one h01

end RatWitnesses

end ZeroMulPair

end Papers.arxiv_2112_00332
