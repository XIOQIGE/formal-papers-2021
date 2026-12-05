module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Brzeziński, "Homothetic Rota-Baxter systems and Dyck^m-algebras", arXiv:2112.00332 (v1),
https://arxiv.org/abs/2112.00332v1. Original paper copyright (c) 2021 Tomasz Brzeziński, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.RingTheory.RotaBaxter.Splitting
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Tactic.NormNum

/-!
# Generalized Rota–Baxter Operators, Rota–Baxter Systems, and Dendriform Splittings

This module formalizes Section 1 and Subsection 2.1 of
Tomasz Brzeziński, *Homothetic Rota-Baxter systems and Dyck$^m$-algebras* (`arXiv:2112.00332v1`),
developing generalized Rota–Baxter operators of weights $(\alpha, \beta)$ in the sense of
Martinez–Reyes–Ronco, Rota–Baxter systems $(A, R, S)$, Das's characterization via associative
Nijenhuis operators on $A \oplus A \oplus A$, the affine-shift embedding of generalized
Rota–Baxter operators into Rota–Baxter systems, the induced Loday dendriform algebras, the weights
$(3, 2)$ specialization, the real/complex quadratic obstruction when the base field is not
algebraically closed, and noncommutative matrix witnesses on $M_2(\mathbb{Q})$.

## Main declarations

- `IsGenRotaBaxterOperator`, `GenRotaBaxterOperator`,
  `isGenRotaBaxterOperator_zero_right_iff`,
  `GenRotaBaxterOperator.equivRotaBaxterOperatorZeroRight`: generalized Rota–Baxter operators of
  weights $(\alpha, \beta)$ satisfying
  $\bar{R}(a)\bar{R}(b) = \bar{R}(\bar{R}(a)b + a\bar{R}(b) + \alpha ab) + \beta ab$, scalar
  homogeneity, and canonical equivalence at $\beta = 0$ with `RotaBaxterOperator`.
- `IsRotaBaxterSystem`, `RotaBaxterSystem`: Rota–Baxter systems $(A, R, S)$ satisfying
  $R(a)R(b) = R(R(a)b + aS(b))$ and $S(a)S(b) = S(R(a)b + aS(b))$.
- `IsNijenhuisOp`, `RotaBaxterSystem.NijenhuisTriple`, `RotaBaxterSystem.nijenhuisMatrixOp`,
  `isRotaBaxterSystem_iff_isNijenhuisOp`: associative Nijenhuis operator predicate, associative
  semidirect-extension ring structure on $A \oplus A \oplus A$ with product $(aa', bb', ac' + cb')$,
  block operator $N(a, b, c) = (P(c), Q(c), 0)$, and exact equivalence with `IsNijenhuisOp`.
- `RotaBaxterSystem.literalTripleMul`, `RotaBaxterSystem.literalTripleMul_not_distrib_rat`,
  `RotaBaxterSystem.literalTripleMul_not_assoc_rat`,
  `RotaBaxterSystem.literalTripleMul_not_nijenhuis_rat`: literal displayed formula
  $(ab, a'b', ac' + cb')$ and counterexamples over $\mathbb{Q}$.
- `IsRotaBaxterOperator.isRotaBaxterSystem_add_smul_id`, `RotaBaxterOperator.toRotaBaxterSystem`,
  `IsGenRotaBaxterOperator.isRotaBaxterSystem`, `GenRotaBaxterOperator.toRotaBaxterSystem`,
  `isRotaBaxterSystem_add_smul_id_iff_isGenRotaBaxterOperator`: affine-shift embeddings of weighted
  and generalized Rota–Baxter operators into Rota–Baxter systems.
- `IsRotaBaxterSystem.dendriformAlgebra`, `RotaBaxterSystem.dendriformAlgebra`,
  `RotaBaxterSystem.fstAssocMulHom`, `RotaBaxterSystem.sndAssocMulHom`,
  `IsGenRotaBaxterOperator.dendriformAlgebra`, `GenRotaBaxterOperator.dendriformAlgebra`:
  induced dendriform structures $a \prec b = a S(b)$, $a \succ b = R(a) b$ and associative total
  multiplication homomorphisms.
- `IsGenRotaBaxterOperator.isRotaBaxterSystem_three_two`,
  `not_exists_real_add_zero_mul_one`, `isGenRotaBaxterOperator_real_complexI`,
  `RotaBaxterSystem.matTwoSystem`, `GenRotaBaxterOperator.matTwoThreeTwo`: weights $(3, 2)$
  specialization, real/complex non-solvability witness, and noncommutative $M_2(\mathbb{Q})$
  realizations.

## Source correspondence

- `main.tex` (`arXiv:2112.00332v1`):
  - Section 1, Eqs. (1) and (2) (lines 84–95): `IsGenRotaBaxterOperator`,
    `isGenRotaBaxterOperator_zero_right_iff`, `IsGenRotaBaxterOperator.smul`,
    `GenRotaBaxterOperator`, `GenRotaBaxterOperator.equivRotaBaxterOperatorZeroRight`.
  - Subsection 2.1, Eqs. (3a)–(3b) (lines 107–113): `IsRotaBaxterSystem`, `RotaBaxterSystem`.
  - Subsection 2.1, Eq. (4) and Nijenhuis matrix characterization on $B = A \oplus A \oplus A$
    (lines 114–139): `IsNijenhuisOp`, `RotaBaxterSystem.NijenhuisTriple`,
    `RotaBaxterSystem.nijenhuisMatrixOp`, `isRotaBaxterSystem_iff_isNijenhuisOp`.
  - Subsection 2.1, weight-$\lambda$ Rota–Baxter system $(R, R + \lambda\,\mathrm{id})$ (line 141):
    `IsRotaBaxterOperator.isRotaBaxterSystem_add_smul_id`,
    `RotaBaxterOperator.toRotaBaxterSystem`.
  - Subsection 2.1, Lemma 1, Eqs. (5) and (6) (lines 143–153):
    `IsGenRotaBaxterOperator.isRotaBaxterSystem`, `GenRotaBaxterOperator.toRotaBaxterSystem`,
    `isRotaBaxterSystem_add_smul_id_iff_isGenRotaBaxterOperator`.
  - Subsection 2.1, associated dendriform algebras (lines 154–155):
    `IsRotaBaxterSystem.isDendriformPair`, `IsRotaBaxterSystem.dendriformAlgebra`,
    `RotaBaxterSystem.dendriformAlgebra`, `RotaBaxterSystem.fstAssocMulHom`,
    `RotaBaxterSystem.sndAssocMulHom`, `IsGenRotaBaxterOperator.dendriformAlgebra`,
    `GenRotaBaxterOperator.dendriformAlgebra`.
  - Subsection 2.1, non-algebraically-closed base field remark and weights $(3, 2)$ specialization
    (lines 156–157): `IsGenRotaBaxterOperator.isRotaBaxterSystem_three_two`,
    `GenRotaBaxterOperator.toRotaBaxterSystemThreeTwo`, `not_exists_real_add_zero_mul_one`,
    `isGenRotaBaxterOperator_real_complexI`, `genRotaBaxterOperatorRealComplexI`.

## Implementation notes

`RotaBaxterSystem.NijenhuisTriple` uses Das's associative semidirect-extension product
$(a, b, c)(a', b', c') = (aa', bb', ac' + cb')$ on $A \oplus A \oplus A$, under which
`isRotaBaxterSystem_iff_isNijenhuisOp` holds unconditionally; `RotaBaxterSystem.literalTripleMul`
and its $\mathbb{Q}$-witnesses record the behavior of the transposed formula $(ab, a'b', ac' + cb')$
printed in Subsection 2.1. See `README.md` for full formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_2112_00332

/-! ### 1. Generalized Rota–Baxter operators of weights $(\alpha, \beta)$ -/

section GenRotaBaxterOperators

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]

/-- Let $R$ be a commutative semiring, $A$ a (not necessarily unital) associative $R$-algebra, and
$\alpha, \beta \in R$ scalar weights. An $R$-linear map $P : A \to_R A$ is a generalized
Rota–Baxter operator of weights $(\alpha, \beta)$ if
$P(a) P(b) = P(P(a) b + a P(b) + \alpha \cdot (a b)) + \beta \cdot (a b)$ for all $a, b \in A$. -/
def IsGenRotaBaxterOperator (α β : R) (P : A →ₗ[R] A) : Prop :=
  ∀ a b : A, P a * P b = P (P a * b + a * P b + α • (a * b)) + β • (a * b)

lemma isGenRotaBaxterOperator_def (α β : R) (P : A →ₗ[R] A) :
    IsGenRotaBaxterOperator α β P =
      ∀ a b : A, P a * P b = P (P a * b + a * P b + α • (a * b)) + β • (a * b) := rfl

/-- Definitional characterization of `IsGenRotaBaxterOperator`. -/
@[simp, grind =]
lemma isGenRotaBaxterOperator_iff {α β : R} {P : A →ₗ[R] A} :
    IsGenRotaBaxterOperator α β P ↔
      ∀ a b : A, P a * P b = P (P a * b + a * P b + α • (a * b)) + β • (a * b) := Iff.rfl

/-- A generalized Rota–Baxter operator of weights $(\alpha, 0)$ is equivalently an ordinary
Rota–Baxter operator of weight $\alpha$. -/
@[grind =]
theorem isGenRotaBaxterOperator_zero_right_iff (α : R) (P : A →ₗ[R] A) :
    IsGenRotaBaxterOperator α (0 : R) P ↔ IsRotaBaxterOperator α P := by
  simp only [isGenRotaBaxterOperator_iff, isRotaBaxterOperator_iff, zero_smul, add_zero]

/-- The zero $R$-linear map is a generalized Rota–Baxter operator of weights $(\alpha, 0)$ for
every $\alpha \in R$. -/
lemma isGenRotaBaxterOperator_zero_zero (α : R) :
    IsGenRotaBaxterOperator α (0 : R) (0 : A →ₗ[R] A) :=
  (isGenRotaBaxterOperator_zero_right_iff α 0).mpr (isRotaBaxterOperator_zero α)

namespace IsGenRotaBaxterOperator

/-- Pointwise generalized Rota–Baxter identity
$P(a) P(b) = P(P(a) b + a P(b) + \alpha \cdot (a b)) + \beta \cdot (a b)$. -/
lemma map_mul_map {α β : R} {P : A →ₗ[R] A} (hP : IsGenRotaBaxterOperator α β P) (a b : A) :
    P a * P b = P (P a * b + a * P b + α • (a * b)) + β • (a * b) := hP a b

/-- Scaling a generalized Rota–Baxter operator $P$ of weights $(\alpha, \beta)$ by $c \in R$
yields a generalized Rota–Baxter operator $c \cdot P$ of weights $(c \alpha, c^2 \beta)$. -/
theorem smul [IsScalarTower R A A] [SMulCommClass R A A] {α β : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (c : R) :
    IsGenRotaBaxterOperator (c * α) (c ^ 2 * β) (c • P) := by
  intro a b
  simp only [LinearMap.smul_apply]
  calc (c • P a) * (c • P b)
      = c • (c • (P a * P b)) := by rw [smul_mul_assoc, mul_smul_comm]
    _ = c • (c • (P (P a * b + a * P b + α • (a * b)) + β • (a * b))) := by rw [hP.map_mul_map a b]
    _ = c • P (c • (P a * b + a * P b + α • (a * b))) + (c * (c * β)) • (a * b) := by
        rw [smul_add, smul_add, ← map_smul, mul_smul, mul_smul]
    _ = c • P ((c • P a) * b + a * (c • P b) + (c * α) • (a * b)) + (c ^ 2 * β) • (a * b) := by
        rw [sq, mul_assoc]; congr 2
        simp only [smul_add, smul_mul_assoc, mul_smul_comm, mul_smul]

end IsGenRotaBaxterOperator

end GenRotaBaxterOperators

section BundledGenRotaBaxterOperators

/-- Bundled generalized Rota–Baxter operator of weights $(\alpha, \beta)$ on a (not necessarily
unital) associative $R$-algebra $A$: an $R$-linear endomorphism $P : A \to_R A$ satisfying
$P(a) P(b) = P(P(a) b + a P(b) + \alpha \cdot (a b)) + \beta \cdot (a b)$ for all $a, b \in A$. -/
structure GenRotaBaxterOperator {R : Type*} (α β : R) (A : Type*)
    [CommSemiring R] [NonUnitalSemiring A] [Module R A] extends A →ₗ[R] A where
  /-- The generalized Rota–Baxter identity of weights $(\alpha, \beta)$. -/
  map_mul_map' : ∀ a b : A,
    toFun a * toFun b = toFun (toFun a * b + a * toFun b + α • (a * b)) + β • (a * b)

namespace GenRotaBaxterOperator

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A] {α β : R}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : GenRotaBaxterOperator α β A → A →ₗ[R] A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for bundled generalized Rota–Baxter operators. -/
instance instFunLike : FunLike (GenRotaBaxterOperator α β A) A A where
  coe P := P.toFun
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congr_fun h))

/-- `LinearMapClass` instance for bundled generalized Rota–Baxter operators over $R$. -/
instance instLinearMapClass : LinearMapClass (GenRotaBaxterOperator α β A) R A A where
  map_add P := P.map_add'
  map_smulₛₗ P := P.map_smul'

/-- Coercion of a bundled generalized Rota–Baxter operator to its underlying $R$-linear map. -/
instance instCoeOutLinearMap : CoeOut (GenRotaBaxterOperator α β A) (A →ₗ[R] A) where
  coe := toLinearMap

/-- Two bundled generalized Rota–Baxter operators of weights $(\alpha, \beta)$ are equal if they
agree pointwise on $A$. -/
@[ext]
theorem ext {P Q : GenRotaBaxterOperator α β A} (h : ∀ a : A, P a = Q a) : P = Q :=
  DFunLike.ext P Q h

@[simp, grind =] lemma coe_toLinearMap (P : GenRotaBaxterOperator α β A) : ⇑P.toLinearMap = ⇑P :=
  rfl
@[simp, grind =]
lemma toLinearMap_apply (P : GenRotaBaxterOperator α β A) (a : A) : P.toLinearMap a = P a := rfl
@[simp, grind =]
lemma mk_apply (f : A →ₗ[R] A) (hf : IsGenRotaBaxterOperator α β f) (a : A) :
    (⟨f, hf⟩ : GenRotaBaxterOperator α β A) a = f a := rfl

lemma map_mul_map (P : GenRotaBaxterOperator α β A) (a b : A) :
    P a * P b = P (P a * b + a * P b + α • (a * b)) + β • (a * b) := P.map_mul_map' a b

/-- Every bundled `GenRotaBaxterOperator` satisfies `IsGenRotaBaxterOperator` on its underlying
linear map. -/
theorem isGenRotaBaxterOperator (P : GenRotaBaxterOperator α β A) :
    IsGenRotaBaxterOperator α β P.toLinearMap := P.map_mul_map'

/-- Construct a bundled `GenRotaBaxterOperator` from an $R$-linear map satisfying
`IsGenRotaBaxterOperator`. -/
def ofIsGenRotaBaxterOperator (P : A →ₗ[R] A) (hP : IsGenRotaBaxterOperator α β P) :
    GenRotaBaxterOperator α β A := ⟨P, hP⟩

lemma ofIsGenRotaBaxterOperator_def (P : A →ₗ[R] A) (hP : IsGenRotaBaxterOperator α β P) :
    ofIsGenRotaBaxterOperator P hP = ⟨P, hP⟩ := rfl
@[simp, grind =]
lemma ofIsGenRotaBaxterOperator_apply (P : A →ₗ[R] A) (hP : IsGenRotaBaxterOperator α β P) (a : A) :
    ofIsGenRotaBaxterOperator P hP a = P a := rfl
@[simp, grind =]
lemma toLinearMap_ofIsGenRotaBaxterOperator (P : A →ₗ[R] A) (hP : IsGenRotaBaxterOperator α β P) :
    (ofIsGenRotaBaxterOperator P hP).toLinearMap = P := rfl

/-- The zero generalized Rota–Baxter operator of weights $(\alpha, 0)$ on $A$. -/
instance instZeroZeroRight : Zero (GenRotaBaxterOperator α (0 : R) A) where
  zero := ⟨0, isGenRotaBaxterOperator_zero_zero α⟩

@[simp, grind =] lemma zero_apply (a : A) : (0 : GenRotaBaxterOperator α (0 : R) A) a = 0 := rfl
@[simp, grind =]
lemma toLinearMap_zero : (0 : GenRotaBaxterOperator α (0 : R) A).toLinearMap = 0 := rfl

/-- Scaling a bundled generalized Rota–Baxter operator of weights $(\alpha, \beta)$ by $c \in R$
yields a bundled generalized Rota–Baxter operator of weights $(c \alpha, c^2 \beta)$. -/
def smul [IsScalarTower R A A] [SMulCommClass R A A] (c : R) (P : GenRotaBaxterOperator α β A) :
    GenRotaBaxterOperator (c * α) (c ^ 2 * β) A :=
  ⟨c • P.toLinearMap, P.isGenRotaBaxterOperator.smul c⟩

lemma smul_def [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    (P : GenRotaBaxterOperator α β A) :
    P.smul c = ⟨c • P.toLinearMap, P.isGenRotaBaxterOperator.smul c⟩ := rfl
@[simp, grind =]
lemma smul_apply [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    (P : GenRotaBaxterOperator α β A) (a : A) : P.smul c a = c • P a := rfl
@[simp, grind =]
lemma toLinearMap_smul [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    (P : GenRotaBaxterOperator α β A) : (P.smul c).toLinearMap = c • P.toLinearMap := rfl

/-- Canonical equivalence between generalized Rota–Baxter operators of weights $(\alpha, 0)$ and
ordinary Rota–Baxter operators of weight $\alpha$. -/
def equivRotaBaxterOperatorZeroRight :
    GenRotaBaxterOperator α (0 : R) A ≃ RotaBaxterOperator α A where
  toFun P := ⟨P.toLinearMap, (isGenRotaBaxterOperator_zero_right_iff α P.toLinearMap).mp P.2⟩
  invFun P := ⟨P.toLinearMap, (isGenRotaBaxterOperator_zero_right_iff α P.toLinearMap).mpr P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivRotaBaxterOperatorZeroRight_def :
    (equivRotaBaxterOperatorZeroRight :
      GenRotaBaxterOperator α (0 : R) A ≃ RotaBaxterOperator α A) =
      ⟨fun P ↦ ⟨P.toLinearMap, (isGenRotaBaxterOperator_zero_right_iff α P.toLinearMap).mp P.2⟩,
       fun P ↦ ⟨P.toLinearMap, (isGenRotaBaxterOperator_zero_right_iff α P.toLinearMap).mpr P.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =]
lemma equivRotaBaxterOperatorZeroRight_apply (P : GenRotaBaxterOperator α (0 : R) A) (a : A) :
    equivRotaBaxterOperatorZeroRight P a = P a := rfl
@[simp, grind =]
lemma equivRotaBaxterOperatorZeroRight_toLinearMap (P : GenRotaBaxterOperator α (0 : R) A) :
    (equivRotaBaxterOperatorZeroRight P).toLinearMap = P.toLinearMap := rfl
@[simp, grind =]
lemma equivRotaBaxterOperatorZeroRight_symm_apply (P : RotaBaxterOperator α A) (a : A) :
    equivRotaBaxterOperatorZeroRight.symm P a = P a := rfl
@[simp, grind =]
lemma equivRotaBaxterOperatorZeroRight_symm_toLinearMap (P : RotaBaxterOperator α A) :
    (equivRotaBaxterOperatorZeroRight.symm P).toLinearMap = P.toLinearMap := rfl

end GenRotaBaxterOperator

end BundledGenRotaBaxterOperators

/-! ### 2. Rota–Baxter systems -/

section RotaBaxterSystemsBase

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- Two $R$-linear endomorphisms $P, Q : A \to_R A$ form a Rota–Baxter system on $A$ if
$P(a) P(b) = P(P(a) b + a Q(b))$ and $Q(a) Q(b) = Q(P(a) b + a Q(b))$ for all $a, b \in A$. -/
def IsRotaBaxterSystem (P Q : A →ₗ[R] A) : Prop :=
  (∀ a b : A, P a * P b = P (P a * b + a * Q b)) ∧
    (∀ a b : A, Q a * Q b = Q (P a * b + a * Q b))

lemma isRotaBaxterSystem_def (P Q : A →ₗ[R] A) :
    IsRotaBaxterSystem P Q =
      ((∀ a b : A, P a * P b = P (P a * b + a * Q b)) ∧
        (∀ a b : A, Q a * Q b = Q (P a * b + a * Q b))) := rfl

/-- Definitional characterization of `IsRotaBaxterSystem`. -/
@[simp, grind =]
lemma isRotaBaxterSystem_iff {P Q : A →ₗ[R] A} :
    IsRotaBaxterSystem P Q ↔
      (∀ a b : A, P a * P b = P (P a * b + a * Q b)) ∧
        (∀ a b : A, Q a * Q b = Q (P a * b + a * Q b)) := Iff.rfl

namespace IsRotaBaxterSystem

/-- First Rota–Baxter system identity $P(a) P(b) = P(P(a) b + a Q(b))$. -/
lemma map_left {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (a b : A) :
    P a * P b = P (P a * b + a * Q b) := h.1 a b

/-- Second Rota–Baxter system identity $Q(a) Q(b) = Q(P(a) b + a Q(b))$. -/
lemma map_right {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (a b : A) :
    Q a * Q b = Q (P a * b + a * Q b) := h.2 a b

end IsRotaBaxterSystem

/-- The pair of zero endomorphisms $(0, 0)$ forms a Rota–Baxter system on $A$. -/
theorem isRotaBaxterSystem_zero : IsRotaBaxterSystem (0 : A →ₗ[R] A) (0 : A →ₗ[R] A) :=
  ⟨fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul],
   fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul]⟩

/-- The pair $(\mathrm{id}_A, 0)$ forms a Rota–Baxter system on $A$. -/
theorem isRotaBaxterSystem_id_zero : IsRotaBaxterSystem (LinearMap.id : A →ₗ[R] A) 0 :=
  ⟨fun _ _ ↦ by simp only [LinearMap.id_apply, LinearMap.zero_apply, mul_zero, add_zero],
   fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul]⟩

/-- The pair $(0, \mathrm{id}_A)$ forms a Rota–Baxter system on $A$. -/
theorem isRotaBaxterSystem_zero_id : IsRotaBaxterSystem (0 : A →ₗ[R] A) LinearMap.id :=
  ⟨fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul],
   fun _ _ ↦ by simp only [LinearMap.id_apply, LinearMap.zero_apply, zero_mul, zero_add]⟩

end RotaBaxterSystemsBase

section BundledRotaBaxterSystems

/-- Bundled Rota–Baxter system on an $R$-algebra $A$, consisting of a pair of $R$-linear operators
`fstOp` ($R$) and `sndOp` ($S$) satisfying $R(a) R(b) = R(R(a) b + a S(b))$ and
$S(a) S(b) = S(R(a) b + a S(b))$. -/
@[ext]
structure RotaBaxterSystem (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] where
  /-- The first operator $R : A \to_R A$ of the Rota–Baxter system. -/
  fstOp : A →ₗ[R] A
  /-- The second operator $S : A \to_R A$ of the Rota–Baxter system. -/
  sndOp : A →ₗ[R] A
  /-- First Rota–Baxter system identity $R(a) R(b) = R(R(a) b + a S(b))$. -/
  fstOp_mul_fstOp' : ∀ a b : A, fstOp a * fstOp b = fstOp (fstOp a * b + a * sndOp b)
  /-- Second Rota–Baxter system identity $S(a) S(b) = S(R(a) b + a S(b))$. -/
  sndOp_mul_sndOp' : ∀ a b : A, sndOp a * sndOp b = sndOp (fstOp a * b + a * sndOp b)

namespace RotaBaxterSystem

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

lemma fstOp_mul_fstOp (S : RotaBaxterSystem R A) (a b : A) :
    S.fstOp a * S.fstOp b = S.fstOp (S.fstOp a * b + a * S.sndOp b) := S.fstOp_mul_fstOp' a b

lemma sndOp_mul_sndOp (S : RotaBaxterSystem R A) (a b : A) :
    S.sndOp a * S.sndOp b = S.sndOp (S.fstOp a * b + a * S.sndOp b) := S.sndOp_mul_sndOp' a b

/-- Every bundled `RotaBaxterSystem` satisfies `IsRotaBaxterSystem` on `(S.fstOp, S.sndOp)`. -/
theorem isRotaBaxterSystem (S : RotaBaxterSystem R A) :
    IsRotaBaxterSystem S.fstOp S.sndOp := ⟨S.fstOp_mul_fstOp', S.sndOp_mul_sndOp'⟩

/-- Construct a bundled `RotaBaxterSystem` from two $R$-linear maps satisfying
`IsRotaBaxterSystem`. -/
def ofIsRotaBaxterSystem (P Q : A →ₗ[R] A) (h : IsRotaBaxterSystem P Q) :
    RotaBaxterSystem R A := ⟨P, Q, h.1, h.2⟩

lemma ofIsRotaBaxterSystem_def (P Q : A →ₗ[R] A) (h : IsRotaBaxterSystem P Q) :
    ofIsRotaBaxterSystem P Q h = ⟨P, Q, h.1, h.2⟩ := rfl
@[simp, grind =]
lemma ofIsRotaBaxterSystem_fstOp (P Q : A →ₗ[R] A) (h : IsRotaBaxterSystem P Q) :
    (ofIsRotaBaxterSystem P Q h).fstOp = P := rfl
@[simp, grind =]
lemma ofIsRotaBaxterSystem_sndOp (P Q : A →ₗ[R] A) (h : IsRotaBaxterSystem P Q) :
    (ofIsRotaBaxterSystem P Q h).sndOp = Q := rfl

/-- The trivial Rota–Baxter system $(0, 0)$ on $A$. -/
instance instZero : Zero (RotaBaxterSystem R A) where
  zero := ofIsRotaBaxterSystem 0 0 isRotaBaxterSystem_zero

/-- Default `Inhabited` instance on `RotaBaxterSystem R A` given by $(0, 0)$. -/
instance instInhabited : Inhabited (RotaBaxterSystem R A) := ⟨0⟩

@[simp, grind =] lemma zero_fstOp : (0 : RotaBaxterSystem R A).fstOp = 0 := rfl
@[simp, grind =] lemma zero_sndOp : (0 : RotaBaxterSystem R A).sndOp = 0 := rfl

end RotaBaxterSystem

end BundledRotaBaxterSystems

section RotaBaxterSystemsScaling

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- Scaling both operators of a Rota–Baxter system $(P, Q)$ by $c \in R$ yields a Rota–Baxter
system $(c \cdot P, c \cdot Q)$. -/
theorem IsRotaBaxterSystem.smul [IsScalarTower R A A] [SMulCommClass R A A]
    {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (c : R) :
    IsRotaBaxterSystem (c • P) (c • Q) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [LinearMap.smul_apply]
    calc (c • P a) * (c • P b) = c • (c • (P a * P b)) := by rw [smul_mul_assoc, mul_smul_comm]
      _ = c • P ((c • P a) * b + a * (c • Q b)) := by
          rw [h.map_left a b, ← map_smul, smul_add, smul_mul_assoc, mul_smul_comm]
  · simp only [LinearMap.smul_apply]
    calc (c • Q a) * (c • Q b) = c • (c • (Q a * Q b)) := by rw [smul_mul_assoc, mul_smul_comm]
      _ = c • Q ((c • P a) * b + a * (c • Q b)) := by
          rw [h.map_right a b, ← map_smul, smul_add, smul_mul_assoc, mul_smul_comm]

namespace RotaBaxterSystem

/-- Scalar action of $R$ on `RotaBaxterSystem R A` scaling both operators simultaneously. -/
instance instMulAction [IsScalarTower R A A] [SMulCommClass R A A] :
    MulAction R (RotaBaxterSystem R A) where
  smul c S := ofIsRotaBaxterSystem (c • S.fstOp) (c • S.sndOp) (S.isRotaBaxterSystem.smul c)
  one_smul S := RotaBaxterSystem.ext (one_smul R S.fstOp) (one_smul R S.sndOp)
  mul_smul c₁ c₂ S := RotaBaxterSystem.ext (mul_smul c₁ c₂ S.fstOp) (mul_smul c₁ c₂ S.sndOp)

@[simp, grind =]
lemma smul_fstOp [IsScalarTower R A A] [SMulCommClass R A A]
    (c : R) (S : RotaBaxterSystem R A) : (c • S).fstOp = c • S.fstOp := rfl
@[simp, grind =]
lemma smul_sndOp [IsScalarTower R A A] [SMulCommClass R A A]
    (c : R) (S : RotaBaxterSystem R A) : (c • S).sndOp = c • S.sndOp := rfl

end RotaBaxterSystem

end RotaBaxterSystemsScaling

section RotaBaxterSystemDiagonal

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]

/-- A diagonal pair $(P, P)$ is a Rota–Baxter system if and only if $P$ is a Rota–Baxter operator
of weight $0$. -/
@[grind =]
theorem isRotaBaxterSystem_self_iff (P : A →ₗ[R] A) :
    IsRotaBaxterSystem P P ↔ IsRotaBaxterOperator (0 : R) P := by
  rw [isRotaBaxterSystem_iff, isRotaBaxterOperator_zero_weight_iff, and_self_iff]

end RotaBaxterSystemDiagonal

/-! ### 3. Das's Nijenhuis operator characterization on $B = A \oplus A \oplus A$ -/

section NijenhuisOperator

variable {R B : Type*} [Semiring R] [NonUnitalNonAssocRing B] [Module R B]

/-- An $R$-linear endomorphism $N : B \to_R B$ on a (not necessarily unital or associative)
$R$-ring $B$ is an associative Nijenhuis operator (Eq. (4)) if
$N(x) N(y) = N(N(x) y + x N(y) - N(x y))$ for all $x, y \in B$. -/
def IsNijenhuisOp (N : B →ₗ[R] B) : Prop :=
  ∀ x y : B, N x * N y = N (N x * y + x * N y - N (x * y))

lemma isNijenhuisOp_def (N : B →ₗ[R] B) :
    IsNijenhuisOp N = ∀ x y : B, N x * N y = N (N x * y + x * N y - N (x * y)) := rfl

/-- Definitional characterization of `IsNijenhuisOp`. -/
@[simp, grind =]
lemma isNijenhuisOp_iff {N : B →ₗ[R] B} :
    IsNijenhuisOp N ↔ ∀ x y : B, N x * N y = N (N x * y + x * N y - N (x * y)) := Iff.rfl

end NijenhuisOperator

namespace RotaBaxterSystem

/-- Carrier for the three-fold direct sum $B = A \oplus A \oplus A$ equipped with Das's
semidirect-extension multiplication $(a, b, c)(a', b', c') = (aa', bb', ac' + cb')$, on which
block operators $N(a, b, c) = (P(c), Q(c), 0)$ characterize Rota–Baxter systems $(P, Q)$. -/
@[ext]
structure NijenhuisTriple (A : Type*) where
  /-- First direct-sum component $a \in A$. -/
  fst : A
  /-- Second direct-sum component $b \in A$. -/
  snd : A
  /-- Third (bimodule) direct-sum component $c \in A$. -/
  trd : A

namespace NijenhuisTriple

section BasicOps

variable {A : Type*}

/-- Zero element $(0, 0, 0)$ of `NijenhuisTriple A`. -/
instance instZero [Zero A] : Zero (NijenhuisTriple A) := ⟨⟨0, 0, 0⟩⟩
/-- Default `Inhabited` instance on `NijenhuisTriple A` given by $(0, 0, 0)$. -/
instance instInhabited [Zero A] : Inhabited (NijenhuisTriple A) := ⟨0⟩
/-- Componentwise addition on `NijenhuisTriple A`. -/
instance instAdd [Add A] : Add (NijenhuisTriple A) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd, x.trd + y.trd⟩⟩
/-- Componentwise negation on `NijenhuisTriple A`. -/
instance instNeg [Neg A] : Neg (NijenhuisTriple A) := ⟨fun x ↦ ⟨-x.fst, -x.snd, -x.trd⟩⟩
/-- Componentwise subtraction on `NijenhuisTriple A`. -/
instance instSub [Sub A] : Sub (NijenhuisTriple A) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd, x.trd - y.trd⟩⟩
/-- Componentwise scalar multiplication on `NijenhuisTriple A`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (NijenhuisTriple A) :=
  ⟨fun s x ↦ ⟨s • x.fst, s • x.snd, s • x.trd⟩⟩

@[simp, grind =] lemma zero_fst [Zero A] : (0 : NijenhuisTriple A).fst = 0 := rfl
@[simp, grind =] lemma zero_snd [Zero A] : (0 : NijenhuisTriple A).snd = 0 := rfl
@[simp, grind =] lemma zero_trd [Zero A] : (0 : NijenhuisTriple A).trd = 0 := rfl
@[simp, grind =] lemma add_fst [Add A] (x y : NijenhuisTriple A) : (x + y).fst = x.fst + y.fst :=
  rfl
@[simp, grind =] lemma add_snd [Add A] (x y : NijenhuisTriple A) : (x + y).snd = x.snd + y.snd :=
  rfl
@[simp, grind =] lemma add_trd [Add A] (x y : NijenhuisTriple A) : (x + y).trd = x.trd + y.trd :=
  rfl
@[simp, grind =] lemma neg_fst [Neg A] (x : NijenhuisTriple A) : (-x).fst = -x.fst := rfl
@[simp, grind =] lemma neg_snd [Neg A] (x : NijenhuisTriple A) : (-x).snd = -x.snd := rfl
@[simp, grind =] lemma neg_trd [Neg A] (x : NijenhuisTriple A) : (-x).trd = -x.trd := rfl
@[simp, grind =] lemma sub_fst [Sub A] (x y : NijenhuisTriple A) : (x - y).fst = x.fst - y.fst :=
  rfl
@[simp, grind =] lemma sub_snd [Sub A] (x y : NijenhuisTriple A) : (x - y).snd = x.snd - y.snd :=
  rfl
@[simp, grind =] lemma sub_trd [Sub A] (x y : NijenhuisTriple A) : (x - y).trd = x.trd - y.trd :=
  rfl
@[simp, grind =]
lemma smul_fst {S : Type*} [SMul S A] (s : S) (x : NijenhuisTriple A) : (s • x).fst = s • x.fst :=
  rfl
@[simp, grind =]
lemma smul_snd {S : Type*} [SMul S A] (s : S) (x : NijenhuisTriple A) : (s • x).snd = s • x.snd :=
  rfl
@[simp, grind =]
lemma smul_trd {S : Type*} [SMul S A] (s : S) (x : NijenhuisTriple A) : (s • x).trd = s • x.trd :=
  rfl

end BasicOps

section AddCommGroupAndModule

variable {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]

/-- Componentwise additive commutative group structure on `NijenhuisTriple A`. -/
instance instAddCommGroup : AddCommGroup (NijenhuisTriple A) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := Sub.sub
  nsmul := (· • ·)
  zsmul := (· • ·)
  add_assoc x y z := NijenhuisTriple.ext
    (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd) (add_assoc x.trd y.trd z.trd)
  zero_add x := NijenhuisTriple.ext (zero_add x.fst) (zero_add x.snd) (zero_add x.trd)
  add_zero x := NijenhuisTriple.ext (add_zero x.fst) (add_zero x.snd) (add_zero x.trd)
  add_comm x y := NijenhuisTriple.ext
    (add_comm x.fst y.fst) (add_comm x.snd y.snd) (add_comm x.trd y.trd)
  neg_add_cancel x := NijenhuisTriple.ext
    (neg_add_cancel x.fst) (neg_add_cancel x.snd) (neg_add_cancel x.trd)
  sub_eq_add_neg x y := NijenhuisTriple.ext
    (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd) (sub_eq_add_neg x.trd y.trd)
  nsmul_zero x := NijenhuisTriple.ext (zero_nsmul x.fst) (zero_nsmul x.snd) (zero_nsmul x.trd)
  nsmul_succ n x := NijenhuisTriple.ext
    (succ_nsmul x.fst n) (succ_nsmul x.snd n) (succ_nsmul x.trd n)
  zsmul_zero' x := NijenhuisTriple.ext (zero_zsmul x.fst) (zero_zsmul x.snd) (zero_zsmul x.trd)
  zsmul_succ' n x := NijenhuisTriple.ext (SubNegMonoid.zsmul_succ' n x.fst)
    (SubNegMonoid.zsmul_succ' n x.snd) (SubNegMonoid.zsmul_succ' n x.trd)
  zsmul_neg' n x := NijenhuisTriple.ext (SubNegMonoid.zsmul_neg' n x.fst)
    (SubNegMonoid.zsmul_neg' n x.snd) (SubNegMonoid.zsmul_neg' n x.trd)

/-- Componentwise $R$-module structure on `NijenhuisTriple A`. -/
instance instModule : Module R (NijenhuisTriple A) where
  smul := (· • ·)
  one_smul x := NijenhuisTriple.ext (one_smul R x.fst) (one_smul R x.snd) (one_smul R x.trd)
  mul_smul r s x := NijenhuisTriple.ext
    (mul_smul r s x.fst) (mul_smul r s x.snd) (mul_smul r s x.trd)
  smul_zero r := NijenhuisTriple.ext (smul_zero r) (smul_zero r) (smul_zero r)
  smul_add r x y := NijenhuisTriple.ext
    (smul_add r x.fst y.fst) (smul_add r x.snd y.snd) (smul_add r x.trd y.trd)
  add_smul r s x := NijenhuisTriple.ext
    (add_smul r s x.fst) (add_smul r s x.snd) (add_smul r s x.trd)
  zero_smul x := NijenhuisTriple.ext (zero_smul R x.fst) (zero_smul R x.snd) (zero_smul R x.trd)

end AddCommGroupAndModule

section NonUnitalRing

variable {R A : Type*} [Semiring R] [NonUnitalRing A] [Module R A]

/-- Repaired Das multiplication $(a, b, c)(a', b', c') = (aa', bb', ac' + cb')$ on
`NijenhuisTriple A`. -/
instance instMul : Mul (NijenhuisTriple A) where
  mul x y := ⟨x.fst * y.fst, x.snd * y.snd, x.fst * y.trd + x.trd * y.snd⟩

@[simp, grind =] lemma mul_fst (x y : NijenhuisTriple A) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] lemma mul_snd (x y : NijenhuisTriple A) : (x * y).snd = x.snd * y.snd := rfl
@[simp, grind =]
lemma mul_trd (x y : NijenhuisTriple A) : (x * y).trd = x.fst * y.trd + x.trd * y.snd := rfl

/-- Associative non-unital ring structure on `NijenhuisTriple A` under Das's product
$(aa', bb', ac' + cb')$. -/
instance instNonUnitalRing : NonUnitalRing (NijenhuisTriple A) where
  __ := instAddCommGroup
  mul := (· * ·)
  left_distrib x y z := NijenhuisTriple.ext
    (mul_add x.fst y.fst z.fst) (mul_add x.snd y.snd z.snd)
    (by simp only [mul_trd, add_snd, add_trd, mul_add]; abel)
  right_distrib x y z := NijenhuisTriple.ext
    (add_mul x.fst y.fst z.fst) (add_mul x.snd y.snd z.snd)
    (by simp only [mul_trd, add_fst, add_trd, add_mul]; abel)
  zero_mul x := NijenhuisTriple.ext (zero_mul x.fst) (zero_mul x.snd)
    (by simp only [mul_trd, zero_fst, zero_trd, zero_mul, add_zero])
  mul_zero x := NijenhuisTriple.ext (mul_zero x.fst) (mul_zero x.snd)
    (by simp only [mul_trd, zero_snd, zero_trd, mul_zero, add_zero])
  mul_assoc x y z := NijenhuisTriple.ext
    (mul_assoc x.fst y.fst z.fst) (mul_assoc x.snd y.snd z.snd)
    (by simp only [mul_trd, mul_fst, mul_snd, mul_add, add_mul, mul_assoc, add_assoc])

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` on `NijenhuisTriple A`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (NijenhuisTriple A) (NijenhuisTriple A) where
  smul_assoc r x y := NijenhuisTriple.ext
    (smul_mul_assoc r x.fst y.fst) (smul_mul_assoc r x.snd y.snd)
    (by simp only [smul_eq_mul, mul_trd, smul_fst, smul_trd, smul_mul_assoc, smul_add])

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on `NijenhuisTriple A`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (NijenhuisTriple A) (NijenhuisTriple A) where
  smul_comm r x y := NijenhuisTriple.ext
    (mul_smul_comm r x.fst y.fst).symm (mul_smul_comm r x.snd y.snd).symm
    (by simp only [smul_eq_mul, mul_trd, smul_snd, smul_trd, smul_add, mul_smul_comm])

end NonUnitalRing

section UnitalRingAndAlgebra

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Multiplicative identity $(1, 1, 0)$ of `NijenhuisTriple A` for a unital ring $A$. -/
instance instOne : One (NijenhuisTriple A) := ⟨⟨1, 1, 0⟩⟩
/-- Canonical `NatCast` $n \mapsto (n, n, 0)$ on `NijenhuisTriple A`. -/
instance instNatCast : NatCast (NijenhuisTriple A) := ⟨fun n ↦ ⟨n, n, 0⟩⟩
/-- Canonical `IntCast` $z \mapsto (z, z, 0)$ on `NijenhuisTriple A`. -/
instance instIntCast : IntCast (NijenhuisTriple A) := ⟨fun z ↦ ⟨z, z, 0⟩⟩

@[simp, grind =] lemma one_fst : (1 : NijenhuisTriple A).fst = 1 := rfl
@[simp, grind =] lemma one_snd : (1 : NijenhuisTriple A).snd = 1 := rfl
@[simp, grind =] lemma one_trd : (1 : NijenhuisTriple A).trd = 0 := rfl

/-- Associative unital ring structure on `NijenhuisTriple A` with identity $(1, 1, 0)$. -/
instance instRing : Ring (NijenhuisTriple A) where
  __ := instNonUnitalRing
  one := 1
  natCast := Nat.cast
  intCast := Int.cast
  one_mul x := NijenhuisTriple.ext (one_mul x.fst) (one_mul x.snd)
    (by change 1 * x.trd + 0 * x.snd = x.trd; rw [one_mul, zero_mul, add_zero])
  mul_one x := NijenhuisTriple.ext (mul_one x.fst) (mul_one x.snd)
    (by change x.fst * 0 + x.trd * 1 = x.trd; rw [mul_zero, mul_one, zero_add])
  natCast_zero := NijenhuisTriple.ext Nat.cast_zero Nat.cast_zero rfl
  natCast_succ n := NijenhuisTriple.ext (Nat.cast_succ n) (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := NijenhuisTriple.ext (Int.cast_natCast n) (Int.cast_natCast n) rfl
  intCast_negSucc n := NijenhuisTriple.ext (Int.cast_negSucc n) (Int.cast_negSucc n) neg_zero.symm

/-- Canonical $R$-algebra structure on `NijenhuisTriple A` with structure map
$r \mapsto (\mathrm{algebraMap}(r), \mathrm{algebraMap}(r), 0)$. -/
instance instAlgebra : Algebra R (NijenhuisTriple A) where
  smul := (· • ·)
  algebraMap :=
    { toFun r := ⟨algebraMap R A r, algebraMap R A r, 0⟩
      map_one' := NijenhuisTriple.ext (map_one _) (map_one _) rfl
      map_mul' r s := NijenhuisTriple.ext (map_mul _ r s) (map_mul _ r s)
        (by change (0 : A) = algebraMap R A r * 0 + 0 * algebraMap R A s
            rw [mul_zero, zero_mul, add_zero])
      map_zero' := NijenhuisTriple.ext (map_zero _) (map_zero _) rfl
      map_add' r s := NijenhuisTriple.ext (map_add _ r s) (map_add _ r s) (add_zero 0).symm }
  commutes' r x := NijenhuisTriple.ext (Algebra.commutes r x.fst) (Algebra.commutes r x.snd)
    (by change algebraMap R A r * x.trd + 0 * x.snd = x.fst * 0 + x.trd * algebraMap R A r
        rw [zero_mul, mul_zero, add_zero, zero_add, Algebra.commutes])
  smul_def' r x := NijenhuisTriple.ext (Algebra.smul_def r x.fst) (Algebra.smul_def r x.snd)
    (by change r • x.trd = algebraMap R A r * x.trd + 0 * x.snd
        rw [zero_mul, add_zero, Algebra.smul_def])

@[simp, grind =]
lemma algebraMap_fst (r : R) : (algebraMap R (NijenhuisTriple A) r).fst = algebraMap R A r := rfl
@[simp, grind =]
lemma algebraMap_snd (r : R) : (algebraMap R (NijenhuisTriple A) r).snd = algebraMap R A r := rfl
@[simp, grind =]
lemma algebraMap_trd (r : R) : (algebraMap R (NijenhuisTriple A) r).trd = 0 := rfl

end UnitalRingAndAlgebra

end NijenhuisTriple

section NijenhuisCharacterization

variable {R A : Type*} [Semiring R] [NonUnitalRing A] [Module R A]

/-- Block-matrix linear operator $N(a, b, c) = (P(c), Q(c), 0)$ on `NijenhuisTriple A`
corresponding to $N = \begin{pmatrix} 0 & 0 & P \\ 0 & 0 & Q \\ 0 & 0 & 0 \end{pmatrix}$. -/
def nijenhuisMatrixOp (P Q : A →ₗ[R] A) : NijenhuisTriple A →ₗ[R] NijenhuisTriple A where
  toFun x := ⟨P x.trd, Q x.trd, 0⟩
  map_add' x y := NijenhuisTriple.ext (map_add P x.trd y.trd) (map_add Q x.trd y.trd)
    (add_zero 0).symm
  map_smul' r x := NijenhuisTriple.ext (map_smul P r x.trd) (map_smul Q r x.trd)
    (smul_zero r).symm

lemma nijenhuisMatrixOp_def (P Q : A →ₗ[R] A) :
    nijenhuisMatrixOp P Q =
      { toFun := fun x ↦ ⟨P x.trd, Q x.trd, 0⟩
        map_add' := fun x y ↦ NijenhuisTriple.ext (map_add P x.trd y.trd)
          (map_add Q x.trd y.trd) (add_zero 0).symm
        map_smul' := fun r x ↦ NijenhuisTriple.ext (map_smul P r x.trd)
          (map_smul Q r x.trd) (smul_zero r).symm } := rfl
@[simp, grind =]
lemma nijenhuisMatrixOp_apply (P Q : A →ₗ[R] A) (x : NijenhuisTriple A) :
    nijenhuisMatrixOp P Q x = ⟨P x.trd, Q x.trd, 0⟩ := rfl
@[simp, grind =]
lemma nijenhuisMatrixOp_fst (P Q : A →ₗ[R] A) (x : NijenhuisTriple A) :
    (nijenhuisMatrixOp P Q x).fst = P x.trd := rfl
@[simp, grind =]
lemma nijenhuisMatrixOp_snd (P Q : A →ₗ[R] A) (x : NijenhuisTriple A) :
    (nijenhuisMatrixOp P Q x).snd = Q x.trd := rfl
@[simp, grind =]
lemma nijenhuisMatrixOp_trd (P Q : A →ₗ[R] A) (x : NijenhuisTriple A) :
    (nijenhuisMatrixOp P Q x).trd = 0 := rfl

/-- The block operator `nijenhuisMatrixOp` of any bundled `RotaBaxterSystem` is an associative
Nijenhuis operator on `NijenhuisTriple A`. -/
theorem isNijenhuisOp_nijenhuisMatrixOp (S : RotaBaxterSystem R A) :
    IsNijenhuisOp (nijenhuisMatrixOp S.fstOp S.sndOp) := by
  rw [isNijenhuisOp_iff]
  intro x y
  ext
  · simp only [NijenhuisTriple.mul_fst, nijenhuisMatrixOp_fst, NijenhuisTriple.sub_trd,
      NijenhuisTriple.add_trd, NijenhuisTriple.mul_trd, nijenhuisMatrixOp_trd, zero_mul, mul_zero,
      add_zero, zero_add, nijenhuisMatrixOp_snd, sub_zero, S.fstOp_mul_fstOp]
  · simp only [NijenhuisTriple.mul_snd, nijenhuisMatrixOp_snd, NijenhuisTriple.sub_trd,
      NijenhuisTriple.add_trd, NijenhuisTriple.mul_trd, nijenhuisMatrixOp_fst,
      nijenhuisMatrixOp_trd, zero_mul, mul_zero, add_zero, zero_add, sub_zero, S.sndOp_mul_sndOp]
  · simp only [NijenhuisTriple.mul_trd, nijenhuisMatrixOp_trd, mul_zero, zero_mul, add_zero]

end NijenhuisCharacterization

end RotaBaxterSystem

section NijenhuisEquivalence

variable {R A : Type*} [Semiring R] [NonUnitalRing A] [Module R A]

/-- Das's characterization: a pair of $R$-linear endomorphisms $(P, Q)$ on an associative
non-unital $R$-ring $A$ forms a Rota–Baxter system if and only if the block operator
`RotaBaxterSystem.nijenhuisMatrixOp P Q` is an associative Nijenhuis operator on
`RotaBaxterSystem.NijenhuisTriple A`. -/
theorem isRotaBaxterSystem_iff_isNijenhuisOp (P Q : A →ₗ[R] A) :
    IsRotaBaxterSystem P Q ↔ IsNijenhuisOp (RotaBaxterSystem.nijenhuisMatrixOp P Q) := by
  refine ⟨fun h ↦ (RotaBaxterSystem.ofIsRotaBaxterSystem P Q h).isNijenhuisOp_nijenhuisMatrixOp,
    fun hN ↦ ?_⟩
  rw [isNijenhuisOp_iff] at hN
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have h := congrArg RotaBaxterSystem.NijenhuisTriple.fst (hN ⟨0, 0, a⟩ ⟨0, 0, b⟩)
    simpa only [RotaBaxterSystem.NijenhuisTriple.mul_fst,
      RotaBaxterSystem.nijenhuisMatrixOp_fst, RotaBaxterSystem.NijenhuisTriple.sub_trd,
      RotaBaxterSystem.NijenhuisTriple.add_trd, RotaBaxterSystem.NijenhuisTriple.mul_trd,
      RotaBaxterSystem.nijenhuisMatrixOp_trd, zero_mul, add_zero, zero_add,
      RotaBaxterSystem.nijenhuisMatrixOp_snd, sub_zero] using h
  · have h := congrArg RotaBaxterSystem.NijenhuisTriple.snd (hN ⟨0, 0, a⟩ ⟨0, 0, b⟩)
    simpa only [RotaBaxterSystem.NijenhuisTriple.mul_snd,
      RotaBaxterSystem.nijenhuisMatrixOp_snd, RotaBaxterSystem.NijenhuisTriple.sub_trd,
      RotaBaxterSystem.NijenhuisTriple.add_trd, RotaBaxterSystem.NijenhuisTriple.mul_trd,
      RotaBaxterSystem.nijenhuisMatrixOp_fst, RotaBaxterSystem.nijenhuisMatrixOp_trd, zero_mul,
      add_zero, zero_add, sub_zero] using h

end NijenhuisEquivalence

/-! ### 3b. Literal displayed product formula and counterexamples over $\mathbb{Q}$ -/

namespace RotaBaxterSystem

/-- The literal displayed triple formula $(ab, a'b', ac' + cb')$ on `NijenhuisTriple A`,
contrasting with the repaired associative product $(aa', bb', ac' + cb')$. -/
def literalTripleMul {A : Type*} [NonUnitalRing A] (x y : NijenhuisTriple A) :
    NijenhuisTriple A :=
  ⟨x.fst * x.snd, y.fst * y.snd, x.fst * y.trd + x.trd * y.snd⟩

lemma literalTripleMul_def {A : Type*} [NonUnitalRing A] (x y : NijenhuisTriple A) :
    literalTripleMul x y = ⟨x.fst * x.snd, y.fst * y.snd, x.fst * y.trd + x.trd * y.snd⟩ := rfl
@[simp, grind =]
lemma literalTripleMul_fst {A : Type*} [NonUnitalRing A] (x y : NijenhuisTriple A) :
    (literalTripleMul x y).fst = x.fst * x.snd := rfl
@[simp, grind =]
lemma literalTripleMul_snd {A : Type*} [NonUnitalRing A] (x y : NijenhuisTriple A) :
    (literalTripleMul x y).snd = y.fst * y.snd := rfl
@[simp, grind =]
lemma literalTripleMul_trd {A : Type*} [NonUnitalRing A] (x y : NijenhuisTriple A) :
    (literalTripleMul x y).trd = x.fst * y.trd + x.trd * y.snd := rfl

/-- Over $\mathbb{Q}$, the literal displayed formula `literalTripleMul` fails left distributivity
over addition on `NijenhuisTriple ℚ`. -/
theorem literalTripleMul_not_distrib_rat :
    ∃ x y z : NijenhuisTriple ℚ,
      literalTripleMul x (y + z) ≠ literalTripleMul x y + literalTripleMul x z := by
  refine ⟨⟨1, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h ↦ ?_⟩
  have h1 := congrArg NijenhuisTriple.fst h
  norm_num [literalTripleMul] at h1

/-- Over $\mathbb{Q}$, the literal displayed formula `literalTripleMul` fails associativity on
`NijenhuisTriple ℚ`. -/
theorem literalTripleMul_not_assoc_rat :
    ∃ x y z : NijenhuisTriple ℚ,
      literalTripleMul (literalTripleMul x y) z ≠ literalTripleMul x (literalTripleMul y z) := by
  refine ⟨⟨1, 1, 0⟩, ⟨2, 1, 0⟩, ⟨1, 0, 0⟩, fun h ↦ ?_⟩
  have h1 := congrArg NijenhuisTriple.fst h
  norm_num [literalTripleMul] at h1

/-- Over $\mathbb{Q}$, $(\mathrm{id}_{\mathbb{Q}}, 0)$ is a genuine Rota–Baxter system, yet its
block operator $N = \mathrm{nijenhuisMatrixOp}\;\mathrm{id}_{\mathbb{Q}}\;0$ fails the Nijenhuis
identity under `literalTripleMul`. -/
theorem literalTripleMul_not_nijenhuis_rat :
    IsRotaBaxterSystem (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 ∧
      ∃ x y : NijenhuisTriple ℚ,
        let N := nijenhuisMatrixOp (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0
        literalTripleMul (N x) (N y) ≠
          N (literalTripleMul (N x) y + literalTripleMul x (N y) - N (literalTripleMul x y)) := by
  refine ⟨isRotaBaxterSystem_id_zero, ⟨0, 0, 1⟩, ⟨0, 0, 1⟩, fun h ↦ ?_⟩
  have h1 := congrArg NijenhuisTriple.fst h
  norm_num [literalTripleMul] at h1

end RotaBaxterSystem

/-! ### 4 & 5. Weighted and generalized Rota–Baxter operators to Rota–Baxter systems -/

section AffineShiftSystems

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- If $P : A \to_R A$ is a generalized Rota–Baxter operator of weights $(\alpha, \beta)$ and
$\alpha = \lambda + \mu$, $\beta = \lambda \mu$, then $(P + \lambda\,\mathrm{id}_A,
P + \mu\,\mathrm{id}_A)$ is a Rota–Baxter system on $A$. -/
theorem IsGenRotaBaxterOperator.isRotaBaxterSystem {α β lam mu : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (hα : α = lam + mu) (hβ : β = lam * mu) :
    IsRotaBaxterSystem (P + lam • LinearMap.id) (P + mu • LinearMap.id) := by
  subst hα hβ
  have hinner : ∀ a b : A,
      (P a + lam • a) * b + a * (P b + mu • b) = P a * b + a * P b + (lam + mu) • (a * b) :=
    fun a b ↦ by simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_smul]; abel
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hinner a b]
    calc (P a + lam • a) * (P b + lam • b)
        = P a * P b + (lam • (P a * b) + lam • (a * P b) + (lam * lam) • (a * b)) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_smul]; abel
      _ = P (P a * b + a * P b + (lam + mu) • (a * b)) +
            lam • (P a * b + a * P b + (lam + mu) • (a * b)) := by
            rw [hP.map_mul_map a b]
            simp only [smul_add, add_smul, mul_smul]; abel
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hinner a b]
    calc (P a + mu • a) * (P b + mu • b)
        = P a * P b + (mu • (P a * b) + mu • (a * P b) + (mu * mu) • (a * b)) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_smul]; abel
      _ = P (P a * b + a * P b + (lam + mu) • (a * b)) +
            mu • (P a * b + a * P b + (lam + mu) • (a * b)) := by
            rw [hP.map_mul_map a b]
            simp only [smul_add, add_smul, mul_comm lam mu, mul_smul]; abel

/-- If $P : A \to_R A$ is a Rota–Baxter operator of weight $\lambda$, then
$(P, P + \lambda\,\mathrm{id}_A)$ is a Rota–Baxter system on $A$. -/
theorem IsRotaBaxterOperator.isRotaBaxterSystem_add_smul_id {lam : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator lam P) :
    IsRotaBaxterSystem P (P + lam • LinearMap.id) := by
  have hgen : IsGenRotaBaxterOperator lam (0 : R) P :=
    (isGenRotaBaxterOperator_zero_right_iff lam P).mpr hP
  simpa only [zero_smul, add_zero] using
    hgen.isRotaBaxterSystem (lam := 0) (mu := lam) (zero_add lam).symm (zero_mul lam).symm

/-- Bundled `RotaBaxterSystem` $(P, P + \lambda\,\mathrm{id}_A)$ associated to a bundled
Rota–Baxter operator $P$ of weight $\lambda$. -/
def RotaBaxterOperator.toRotaBaxterSystem {lam : R} (P : RotaBaxterOperator lam A) :
    RotaBaxterSystem R A :=
  RotaBaxterSystem.ofIsRotaBaxterSystem P.toLinearMap (P.toLinearMap + lam • LinearMap.id)
    (IsRotaBaxterOperator.isRotaBaxterSystem_add_smul_id P.isRotaBaxterOperator)

lemma RotaBaxterOperator.toRotaBaxterSystem_def {lam : R} (P : RotaBaxterOperator lam A) :
    RotaBaxterOperator.toRotaBaxterSystem P =
      RotaBaxterSystem.ofIsRotaBaxterSystem P.toLinearMap (P.toLinearMap + lam • LinearMap.id)
        (IsRotaBaxterOperator.isRotaBaxterSystem_add_smul_id P.isRotaBaxterOperator) := rfl
@[simp, grind =]
lemma RotaBaxterOperator.toRotaBaxterSystem_fstOp {lam : R} (P : RotaBaxterOperator lam A) :
    (RotaBaxterOperator.toRotaBaxterSystem P).fstOp = P.toLinearMap := rfl
@[simp, grind =]
lemma RotaBaxterOperator.toRotaBaxterSystem_sndOp {lam : R} (P : RotaBaxterOperator lam A) :
    (RotaBaxterOperator.toRotaBaxterSystem P).sndOp = P.toLinearMap + lam • LinearMap.id := rfl

/-- Bundled `RotaBaxterSystem` $(P + \lambda\,\mathrm{id}_A, P + \mu\,\mathrm{id}_A)$ associated
to a bundled generalized Rota–Baxter operator $P$ of weights $(\alpha, \beta)$ with
$\alpha = \lambda + \mu$ and $\beta = \lambda \mu$. -/
def GenRotaBaxterOperator.toRotaBaxterSystem {α β : R} (P : GenRotaBaxterOperator α β A)
    (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) : RotaBaxterSystem R A :=
  RotaBaxterSystem.ofIsRotaBaxterSystem
    (P.toLinearMap + lam • LinearMap.id) (P.toLinearMap + mu • LinearMap.id)
    (P.isGenRotaBaxterOperator.isRotaBaxterSystem hα hβ)

lemma GenRotaBaxterOperator.toRotaBaxterSystem_def {α β : R} (P : GenRotaBaxterOperator α β A)
    (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    P.toRotaBaxterSystem lam mu hα hβ =
      RotaBaxterSystem.ofIsRotaBaxterSystem
        (P.toLinearMap + lam • LinearMap.id) (P.toLinearMap + mu • LinearMap.id)
        (P.isGenRotaBaxterOperator.isRotaBaxterSystem hα hβ) := rfl
@[simp, grind =]
lemma GenRotaBaxterOperator.toRotaBaxterSystem_fstOp {α β : R} (P : GenRotaBaxterOperator α β A)
    (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    (P.toRotaBaxterSystem lam mu hα hβ).fstOp = P.toLinearMap + lam • LinearMap.id := rfl
@[simp, grind =]
lemma GenRotaBaxterOperator.toRotaBaxterSystem_sndOp {α β : R} (P : GenRotaBaxterOperator α β A)
    (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    (P.toRotaBaxterSystem lam mu hα hβ).sndOp = P.toLinearMap + mu • LinearMap.id := rfl

end AffineShiftSystems

section AffineShiftConverse

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Over a commutative ring $R$ and associative non-unital $R$-ring $A$, the shifted pair
$(P + \lambda\,\mathrm{id}_A, P + \mu\,\mathrm{id}_A)$ is a Rota–Baxter system if and only if $P$
is a generalized Rota–Baxter operator of weights $(\lambda + \mu, \lambda \mu)$. -/
theorem isRotaBaxterSystem_add_smul_id_iff_isGenRotaBaxterOperator (lam mu : R) (P : A →ₗ[R] A) :
    IsRotaBaxterSystem (P + lam • LinearMap.id) (P + mu • LinearMap.id) ↔
      IsGenRotaBaxterOperator (lam + mu) (lam * mu) P := by
  refine ⟨fun h a b ↦ ?_, fun hP ↦ hP.isRotaBaxterSystem rfl rfl⟩
  have hl := h.map_left a b
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hl
  have hinner : (P a + lam • a) * b + a * (P b + mu • b) =
      P a * b + a * P b + (lam + mu) • (a * b) :=
    by simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_smul]; abel
  rw [hinner] at hl
  have hexp :
      P a * P b + (lam • (P a * b) + lam • (a * P b) + (lam * lam) • (a * b)) =
        (P (P a * b + a * P b + (lam + mu) • (a * b)) + (lam * mu) • (a * b)) +
          (lam • (P a * b) + lam • (a * P b) + (lam * lam) • (a * b)) := by
    calc P a * P b + (lam • (P a * b) + lam • (a * P b) + (lam * lam) • (a * b))
        = (P a + lam • a) * (P b + lam • b) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_smul]; abel
      _ = P (P a * b + a * P b + (lam + mu) • (a * b)) +
            lam • (P a * b + a * P b + (lam + mu) • (a * b)) := hl
      _ = (P (P a * b + a * P b + (lam + mu) • (a * b)) + (lam * mu) • (a * b)) +
            (lam • (P a * b) + lam • (a * P b) + (lam * lam) • (a * b)) := by
            simp only [smul_add, add_smul, mul_smul]; abel
  exact add_right_cancel hexp

end AffineShiftConverse

/-! ### 6. Associated dendriform algebras -/

section RotaBaxterSystemDendriform

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

namespace IsRotaBaxterSystem

/-- Brzeziński's dendriform splitting theorem: if $(P, Q)$ is a Rota–Baxter system on an
associative $R$-algebra $A$, then $a \prec b = a Q(b)$ and $a \succ b = P(a) b$ satisfy Loday's
three dendriform identities. -/
theorem isDendriformPair {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) :
    IsDendriformPair (RotaBaxter.dendriformPrec Q) (RotaBaxter.dendriformSucc P) := by
  rw [isDendriformPair_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.dendriformSucc_apply, mul_assoc,
      h.map_right y z, add_comm (P y * z) (y * Q z)]
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.dendriformSucc_apply, mul_assoc]
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.dendriformSucc_apply, ← mul_assoc,
      h.map_left x y, add_comm (P x * y) (x * Q y)]

/-- Bundled `DendriformAlgebra` on $A$ induced by a Rota–Baxter system $(P, Q)$, with
$a \prec b = a Q(b)$ and $a \succ b = P(a) b$. -/
def dendriformAlgebra {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) : DendriformAlgebra R A :=
  DendriformAlgebra.ofIsDendriformPair
    (RotaBaxter.dendriformPrec Q) (RotaBaxter.dendriformSucc P) h.isDendriformPair

lemma dendriformAlgebra_def {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) :
    h.dendriformAlgebra =
      DendriformAlgebra.ofIsDendriformPair
        (RotaBaxter.dendriformPrec Q) (RotaBaxter.dendriformSucc P) h.isDendriformPair := rfl
@[simp, grind =]
lemma dendriformAlgebra_prec_apply {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (a b : A) :
    h.dendriformAlgebra.prec a b = a * Q b := rfl
@[simp, grind =]
lemma dendriformAlgebra_succ_apply {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (a b : A) :
    h.dendriformAlgebra.succ a b = P a * b := rfl
@[grind =]
lemma dendriformAlgebra_totalMul_apply {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (a b : A) :
    h.dendriformAlgebra.totalMul a b = a * Q b + P a * b := rfl

/-- The first operator $P$ of a Rota–Baxter system $(P, Q)$ intertwines the total dendriform
multiplication $a *_S b = a Q(b) + P(a) b$ with multiplication in $A$. -/
theorem left_map_totalMul {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (a b : A) :
    P (h.dendriformAlgebra.totalMul a b) = P a * P b := by
  rw [dendriformAlgebra_totalMul_apply, add_comm (a * Q b) (P a * b), ← h.map_left a b]

/-- The second operator $Q$ of a Rota–Baxter system $(P, Q)$ intertwines the total dendriform
multiplication $a *_S b = a Q(b) + P(a) b$ with multiplication in $A$. -/
theorem right_map_totalMul {P Q : A →ₗ[R] A} (h : IsRotaBaxterSystem P Q) (a b : A) :
    Q (h.dendriformAlgebra.totalMul a b) = Q a * Q b := by
  rw [dendriformAlgebra_totalMul_apply, add_comm (a * Q b) (P a * b), ← h.map_right a b]

end IsRotaBaxterSystem

namespace RotaBaxterSystem

/-- Bundled `DendriformAlgebra` on $A$ associated to a `RotaBaxterSystem` $S = (R, S)$, with
$a \prec b = a S(b)$ and $a \succ b = R(a) b$. -/
def dendriformAlgebra (S : RotaBaxterSystem R A) : DendriformAlgebra R A :=
  S.isRotaBaxterSystem.dendriformAlgebra

lemma dendriformAlgebra_def (S : RotaBaxterSystem R A) :
    S.dendriformAlgebra = S.isRotaBaxterSystem.dendriformAlgebra := rfl
@[simp, grind =]
lemma dendriformAlgebra_prec_apply (S : RotaBaxterSystem R A) (a b : A) :
    S.dendriformAlgebra.prec a b = a * S.sndOp b := rfl
@[simp, grind =]
lemma dendriformAlgebra_succ_apply (S : RotaBaxterSystem R A) (a b : A) :
    S.dendriformAlgebra.succ a b = S.fstOp a * b := rfl

/-- The zero Rota–Baxter system $(0, 0)$ induces the zero dendriform algebra on $A$. -/
@[simp, grind =]
theorem zero_dendriformAlgebra : (0 : RotaBaxterSystem R A).dendriformAlgebra = 0 := by
  ext a b <;>
    simp only [dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply, zero_fstOp, zero_sndOp,
      LinearMap.zero_apply, mul_zero, zero_mul, DendriformAlgebra.zero_prec,
      DendriformAlgebra.zero_succ]

/-- Evaluation of the associative total dendriform product
$a *_S b = a S(b) + R(a) b$ of a `RotaBaxterSystem`. -/
@[grind =]
theorem totalMul_apply (S : RotaBaxterSystem R A) (a b : A) :
    S.dendriformAlgebra.totalMul a b = a * S.sndOp b + S.fstOp a * b := rfl

/-- The first operator `S.fstOp` maps the total dendriform product to multiplication in $A$. -/
theorem fstOp_map_totalMul (S : RotaBaxterSystem R A) (a b : A) :
    S.fstOp (S.dendriformAlgebra.totalMul a b) = S.fstOp a * S.fstOp b :=
  S.isRotaBaxterSystem.left_map_totalMul a b

/-- The second operator `S.sndOp` maps the total dendriform product to multiplication in $A$. -/
theorem sndOp_map_totalMul (S : RotaBaxterSystem R A) (a b : A) :
    S.sndOp (S.dendriformAlgebra.totalMul a b) = S.sndOp a * S.sndOp b :=
  S.isRotaBaxterSystem.right_map_totalMul a b

/-- Non-unital ring homomorphism `S.dendriformAlgebra.Assoc →ₙ+* A` induced by `S.fstOp`. -/
def fstAssocMulHom (S : RotaBaxterSystem R A) : S.dendriformAlgebra.Assoc →ₙ+* A where
  toFun x := S.fstOp x.val
  map_mul' x y := S.fstOp_map_totalMul x.val y.val
  map_zero' := map_zero S.fstOp
  map_add' x y := map_add S.fstOp x.val y.val

lemma fstAssocMulHom_def (S : RotaBaxterSystem R A) :
    S.fstAssocMulHom =
      ⟨⟨fun x ↦ S.fstOp x.val, fun x y ↦ S.fstOp_map_totalMul x.val y.val⟩,
        map_zero S.fstOp, fun x y ↦ map_add S.fstOp x.val y.val⟩ := rfl
@[simp, grind =]
lemma fstAssocMulHom_apply (S : RotaBaxterSystem R A) (x : S.dendriformAlgebra.Assoc) :
    S.fstAssocMulHom x = S.fstOp x.val := rfl

/-- Non-unital ring homomorphism `S.dendriformAlgebra.Assoc →ₙ+* A` induced by `S.sndOp`. -/
def sndAssocMulHom (S : RotaBaxterSystem R A) : S.dendriformAlgebra.Assoc →ₙ+* A where
  toFun x := S.sndOp x.val
  map_mul' x y := S.sndOp_map_totalMul x.val y.val
  map_zero' := map_zero S.sndOp
  map_add' x y := map_add S.sndOp x.val y.val

lemma sndAssocMulHom_def (S : RotaBaxterSystem R A) :
    S.sndAssocMulHom =
      ⟨⟨fun x ↦ S.sndOp x.val, fun x y ↦ S.sndOp_map_totalMul x.val y.val⟩,
        map_zero S.sndOp, fun x y ↦ map_add S.sndOp x.val y.val⟩ := rfl
@[simp, grind =]
lemma sndAssocMulHom_apply (S : RotaBaxterSystem R A) (x : S.dendriformAlgebra.Assoc) :
    S.sndAssocMulHom x = S.sndOp x.val := rfl

end RotaBaxterSystem

/-- For any bundled Rota–Baxter operator $P$ of weight $\lambda$, the dendriform algebra of its
associated Rota–Baxter system $(P, P + \lambda\,\mathrm{id}_A)$ coincides with Ebrahimi-Fard's
weighted dendriform algebra `P.dendriformAlgebra`. -/
@[simp, grind =]
theorem RotaBaxterOperator.toRotaBaxterSystem_dendriformAlgebra {lam : R}
    (P : RotaBaxterOperator lam A) :
    (RotaBaxterOperator.toRotaBaxterSystem P).dendriformAlgebra = P.dendriformAlgebra := by
  ext a b
  · simp only [RotaBaxterSystem.dendriformAlgebra_prec_apply, toRotaBaxterSystem_sndOp,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      RotaBaxterOperator.toLinearMap_apply,
      mul_add, mul_smul_comm, RotaBaxterOperator.dendriformAlgebra_prec_apply]
  · rfl

/-- Dendriform algebra on $A$ associated to a generalized Rota–Baxter operator $P$ of weights
$(\alpha, \beta)$ via a factorization $\alpha = \lambda + \mu$, $\beta = \lambda \mu$, with
$a \prec b = a P(b) + \mu \cdot (a b)$ and $a \succ b = P(a) b + \lambda \cdot (a b)$. -/
def IsGenRotaBaxterOperator.dendriformAlgebra {α β : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) : DendriformAlgebra R A :=
  (hP.isRotaBaxterSystem hα hβ).dendriformAlgebra

lemma IsGenRotaBaxterOperator.dendriformAlgebra_def {α β : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) :
    hP.dendriformAlgebra lam mu hα hβ = (hP.isRotaBaxterSystem hα hβ).dendriformAlgebra := rfl
@[simp, grind =]
lemma IsGenRotaBaxterOperator.dendriformAlgebra_prec_apply {α β : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) (a b : A) :
    (hP.dendriformAlgebra lam mu hα hβ).prec a b = a * P b + mu • (a * b) := by
  simp only [dendriformAlgebra_def, IsRotaBaxterSystem.dendriformAlgebra_prec_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, mul_add, mul_smul_comm]
@[simp, grind =]
lemma IsGenRotaBaxterOperator.dendriformAlgebra_succ_apply {α β : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) (a b : A) :
    (hP.dendriformAlgebra lam mu hα hβ).succ a b = P a * b + lam • (a * b) := by
  simp only [dendriformAlgebra_def, IsRotaBaxterSystem.dendriformAlgebra_succ_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_mul, smul_mul_assoc]

/-- The total multiplication of `IsGenRotaBaxterOperator.dendriformAlgebra` equals
$P(a) b + a P(b) + \alpha \cdot (a b)$, depending only on $\alpha$. -/
@[grind =]
theorem IsGenRotaBaxterOperator.dendriformAlgebra_totalMul_apply {α β : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) (a b : A) :
    (hP.dendriformAlgebra lam mu hα hβ).totalMul a b = P a * b + a * P b + α • (a * b) := by
  rw [DendriformAlgebra.totalMul_apply, dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply,
    hα, add_smul]
  abel

/-- Dendriform algebra on $A$ associated to a bundled `GenRotaBaxterOperator` of weights
$(\alpha, \beta)$ via $\alpha = \lambda + \mu$, $\beta = \lambda \mu$. -/
def GenRotaBaxterOperator.dendriformAlgebra {α β : R} (P : GenRotaBaxterOperator α β A)
    (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) : DendriformAlgebra R A :=
  (P.toRotaBaxterSystem lam mu hα hβ).dendriformAlgebra

lemma GenRotaBaxterOperator.dendriformAlgebra_def {α β : R} (P : GenRotaBaxterOperator α β A)
    (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    P.dendriformAlgebra lam mu hα hβ = (P.toRotaBaxterSystem lam mu hα hβ).dendriformAlgebra := rfl
@[simp, grind =]
lemma GenRotaBaxterOperator.dendriformAlgebra_prec_apply {α β : R}
    (P : GenRotaBaxterOperator α β A) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) (a b : A) :
    (P.dendriformAlgebra lam mu hα hβ).prec a b = a * P b + mu • (a * b) :=
  P.isGenRotaBaxterOperator.dendriformAlgebra_prec_apply lam mu hα hβ a b
@[simp, grind =]
lemma GenRotaBaxterOperator.dendriformAlgebra_succ_apply {α β : R}
    (P : GenRotaBaxterOperator α β A) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) (a b : A) :
    (P.dendriformAlgebra lam mu hα hβ).succ a b = P a * b + lam • (a * b) :=
  P.isGenRotaBaxterOperator.dendriformAlgebra_succ_apply lam mu hα hβ a b
@[grind =]
theorem GenRotaBaxterOperator.dendriformAlgebra_totalMul_apply {α β : R}
    (P : GenRotaBaxterOperator α β A) (lam mu : R)
    (hα : α = lam + mu) (hβ : β = lam * mu) (a b : A) :
    (P.dendriformAlgebra lam mu hα hβ).totalMul a b = P a * b + a * P b + α • (a * b) :=
  P.isGenRotaBaxterOperator.dendriformAlgebra_totalMul_apply lam mu hα hβ a b

end RotaBaxterSystemDendriform

/-! ### 7. Weights $(3, 2)$ specialization, quadratic obstruction over $\mathbb{R}$, and
noncommutative matrix witnesses -/

section ThreeTwoSpecialization

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Every generalized Rota–Baxter operator $P : A \to_R A$ of weights $(3, 2)$ induces a
Rota–Baxter system $(P + \mathrm{id}_A, P + 2\,\mathrm{id}_A)$ via $\lambda = 1$ and $\mu = 2$. -/
theorem IsGenRotaBaxterOperator.isRotaBaxterSystem_three_two {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator (3 : R) (2 : R) P) :
    IsRotaBaxterSystem (P + LinearMap.id) (P + (2 : R) • LinearMap.id) := by
  simpa only [one_smul] using
    hP.isRotaBaxterSystem (lam := (1 : R)) (mu := (2 : R)) (by ring) (by ring)

/-- Bundled `RotaBaxterSystem` $(P + \mathrm{id}_A, P + 2\,\mathrm{id}_A)$ associated to a
generalized Rota–Baxter operator of weights $(3, 2)$. -/
def GenRotaBaxterOperator.toRotaBaxterSystemThreeTwo
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) : RotaBaxterSystem R A :=
  RotaBaxterSystem.ofIsRotaBaxterSystem
    (P.toLinearMap + LinearMap.id) (P.toLinearMap + (2 : R) • LinearMap.id)
    P.isGenRotaBaxterOperator.isRotaBaxterSystem_three_two

lemma GenRotaBaxterOperator.toRotaBaxterSystemThreeTwo_def
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) :
    P.toRotaBaxterSystemThreeTwo =
      RotaBaxterSystem.ofIsRotaBaxterSystem
        (P.toLinearMap + LinearMap.id) (P.toLinearMap + (2 : R) • LinearMap.id)
        P.isGenRotaBaxterOperator.isRotaBaxterSystem_three_two := rfl
@[simp, grind =]
lemma GenRotaBaxterOperator.toRotaBaxterSystemThreeTwo_fstOp
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) :
    P.toRotaBaxterSystemThreeTwo.fstOp = P.toLinearMap + LinearMap.id := rfl
@[simp, grind =]
lemma GenRotaBaxterOperator.toRotaBaxterSystemThreeTwo_sndOp
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) :
    P.toRotaBaxterSystemThreeTwo.sndOp = P.toLinearMap + (2 : R) • LinearMap.id := rfl

/-- Dendriform algebra on $A$ induced by a generalized Rota–Baxter operator of weights $(3, 2)$ via
$(P + \mathrm{id}_A, P + 2\,\mathrm{id}_A)$. -/
def GenRotaBaxterOperator.dendriformAlgebraThreeTwo
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) : DendriformAlgebra R A :=
  P.toRotaBaxterSystemThreeTwo.dendriformAlgebra

lemma GenRotaBaxterOperator.dendriformAlgebraThreeTwo_def
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) :
    P.dendriformAlgebraThreeTwo = P.toRotaBaxterSystemThreeTwo.dendriformAlgebra := rfl
@[simp, grind =]
lemma GenRotaBaxterOperator.dendriformAlgebraThreeTwo_prec_apply
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) (a b : A) :
    P.dendriformAlgebraThreeTwo.prec a b = a * P b + (2 : R) • (a * b) := by
  simp only [dendriformAlgebraThreeTwo_def, RotaBaxterSystem.dendriformAlgebra_prec_apply,
    toRotaBaxterSystemThreeTwo_sndOp, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, toLinearMap_apply, mul_add, mul_smul_comm]
@[simp, grind =]
lemma GenRotaBaxterOperator.dendriformAlgebraThreeTwo_succ_apply
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) (a b : A) :
    P.dendriformAlgebraThreeTwo.succ a b = P a * b + a * b := by
  simp only [dendriformAlgebraThreeTwo_def, RotaBaxterSystem.dendriformAlgebra_succ_apply,
    toRotaBaxterSystemThreeTwo_fstOp, LinearMap.add_apply, LinearMap.id_apply, toLinearMap_apply,
    add_mul]

end ThreeTwoSpecialization

section RealComplexObstruction

/-- Over the non-algebraically-closed field $\mathbb{R}$, the Vieta system $0 = \lambda + \mu$,
$1 = \lambda \mu$ for weights $(\alpha, \beta) = (0, 1)$ has no real solutions. -/
theorem not_exists_real_add_zero_mul_one :
    ¬ ∃ lam mu : ℝ, (0 : ℝ) = lam + mu ∧ (1 : ℝ) = lam * mu := by
  rintro ⟨lam, mu, hsum, hmul⟩
  have hmu : mu = -lam := eq_neg_of_add_eq_zero_right hsum.symm
  rw [hmu, mul_neg] at hmul
  have hsq : lam * lam = -1 := neg_eq_iff_eq_neg.mp hmul.symm
  have hnn : (0 : ℝ) ≤ lam * lam := mul_self_nonneg lam
  rw [hsq] at hnn
  exact absurd hnn (by norm_num)

/-- Viewing $\mathbb{C}$ as an associative $\mathbb{R}$-algebra, left multiplication by $i$
($z \mapsto i z$) is a genuine generalized Rota–Baxter operator of weights $(0, 1)$ over
$\mathbb{R}$ even though $0 = \lambda + \mu$, $1 = \lambda \mu$ has no solutions in $\mathbb{R}$. -/
theorem isGenRotaBaxterOperator_real_complexI :
    IsGenRotaBaxterOperator (0 : ℝ) (1 : ℝ) (Complex.I • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) := by
  intro a b
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, zero_smul, add_zero, one_smul]
  calc (Complex.I * a) * (Complex.I * b)
      = (Complex.I * Complex.I) * (a * b) := by ring
    _ = -(a * b) := by rw [Complex.I_mul_I, neg_one_mul]
    _ = 2 * (Complex.I * Complex.I) * (a * b) + a * b := by rw [Complex.I_mul_I]; ring
    _ = Complex.I * (Complex.I * a * b + a * (Complex.I * b)) + a * b := by ring

/-- Bundled generalized Rota–Baxter operator $z \mapsto i z$ of weights $(0, 1)$ on $\mathbb{C}$
over $\mathbb{R}$. -/
def genRotaBaxterOperatorRealComplexI : GenRotaBaxterOperator (0 : ℝ) (1 : ℝ) ℂ :=
  GenRotaBaxterOperator.ofIsGenRotaBaxterOperator
    (Complex.I • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) isGenRotaBaxterOperator_real_complexI

lemma genRotaBaxterOperatorRealComplexI_def :
    genRotaBaxterOperatorRealComplexI =
      GenRotaBaxterOperator.ofIsGenRotaBaxterOperator
        (Complex.I • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) isGenRotaBaxterOperator_real_complexI := rfl
@[simp, grind =]
lemma genRotaBaxterOperatorRealComplexI_apply (z : ℂ) :
    genRotaBaxterOperatorRealComplexI z = Complex.I * z := rfl

/-- The real generalized Rota–Baxter operator `genRotaBaxterOperatorRealComplexI` is nonzero at
$1 \in \mathbb{C}$. -/
theorem genRotaBaxterOperatorRealComplexI_one_ne_zero :
    genRotaBaxterOperatorRealComplexI 1 ≠ 0 := by
  rw [genRotaBaxterOperatorRealComplexI_apply, mul_one]
  exact Complex.I_ne_zero

end RealComplexObstruction

section NoncommutativeMatrixWitness

namespace RotaBaxterSystem

/-- Left multiplication by $-E_{00}$ on $M_2(\mathbb{Q})$, a noncommutative linear endomorphism
$X \mapsto -E_{00} X$. -/
def matTwoNegE00MulLeft : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  LinearMap.mulLeft ℚ (-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))

lemma matTwoNegE00MulLeft_def :
    matTwoNegE00MulLeft =
      LinearMap.mulLeft ℚ (-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) := rfl
@[simp, grind =]
lemma matTwoNegE00MulLeft_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    matTwoNegE00MulLeft X = -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * X := rfl

private lemma e00_mul_e00 :
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) *
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) := by
  rw [Matrix.single_mul_single_same, one_mul]

/-- Left multiplication $X \mapsto -E_{00} X$ on $M_2(\mathbb{Q})$ is a Rota–Baxter operator of
weight $1$. -/
theorem isRotaBaxterOperator_matTwoNegE00MulLeft :
    IsRotaBaxterOperator (1 : ℚ) matTwoNegE00MulLeft := by
  intro X Y
  simp only [matTwoNegE00MulLeft_apply, one_smul, neg_mul, mul_neg, mul_add]
  have he2 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) *
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * (X * Y)) =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * (X * Y) := by
    rw [← mul_assoc, e00_mul_e00]
  simp only [mul_assoc, neg_neg, he2]
  abel

/-- Bundled weight-$1$ Rota–Baxter operator $X \mapsto -E_{00} X$ on the noncommutative algebra
$M_2(\mathbb{Q})$. -/
def matTwoWeightOneOp : RotaBaxterOperator (1 : ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
  RotaBaxterOperator.ofIsRotaBaxterOperator matTwoNegE00MulLeft
    isRotaBaxterOperator_matTwoNegE00MulLeft

lemma matTwoWeightOneOp_def :
    matTwoWeightOneOp =
      RotaBaxterOperator.ofIsRotaBaxterOperator matTwoNegE00MulLeft
        isRotaBaxterOperator_matTwoNegE00MulLeft := rfl
@[simp, grind =]
lemma matTwoWeightOneOp_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    matTwoWeightOneOp X = -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * X := rfl

/-- Concrete noncommutative Rota–Baxter system on $M_2(\mathbb{Q})$ with
`fstOp` $X \mapsto -E_{00} X$ and `sndOp` $X \mapsto -E_{00} X + X = (I - E_{00}) X$. -/
def matTwoSystem : RotaBaxterSystem ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  RotaBaxterOperator.toRotaBaxterSystem matTwoWeightOneOp

lemma matTwoSystem_def :
    matTwoSystem = RotaBaxterOperator.toRotaBaxterSystem matTwoWeightOneOp := rfl
@[simp, grind =]
lemma matTwoSystem_fstOp_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    matTwoSystem.fstOp X = -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * X := rfl
@[simp, grind =]
lemma matTwoSystem_sndOp_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    matTwoSystem.sndOp X = -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * X + X := by
  simp only [matTwoSystem_def, RotaBaxterOperator.toRotaBaxterSystem_sndOp, LinearMap.add_apply,
    one_smul, LinearMap.id_apply, RotaBaxterOperator.toLinearMap_apply, matTwoWeightOneOp_apply]

/-- The two operators of `matTwoSystem` on $M_2(\mathbb{Q})$ are distinct (`fstOp ≠ sndOp`). -/
theorem matTwoSystem_fstOp_ne_sndOp : matTwoSystem.fstOp ≠ matTwoSystem.sndOp := by
  intro h
  have h00 := congrFun (congrFun (LinearMap.congr_fun h 1) 0) 0
  simp only [matTwoSystem_fstOp_apply, matTwoSystem_sndOp_apply, mul_one, Matrix.add_apply,
    Matrix.neg_apply, Matrix.single_apply, and_self, ↓reduceIte, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- The induced left dendriform operation $\prec$ of `matTwoSystem` on $M_2(\mathbb{Q})$ is
noncommutative. -/
theorem matTwoSystem_dendriform_prec_not_comm :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ,
      matTwoSystem.dendriformAlgebra.prec X Y ≠ matTwoSystem.dendriformAlgebra.prec Y X := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
  have hne01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h00 := congrFun (congrFun h 0) 0
  simp only [dendriformAlgebra_prec_apply, matTwoSystem_sndOp_apply, neg_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ hne01, Matrix.single_mul_single_same, one_mul, neg_zero,
    zero_add, neg_add_cancel, mul_zero, Matrix.single_apply, and_self, ↓reduceIte,
    Matrix.zero_apply] at h00
  norm_num at h00

/-- The induced right dendriform operation $\succ$ of `matTwoSystem` on $M_2(\mathbb{Q})$ is
noncommutative. -/
theorem matTwoSystem_dendriform_succ_not_comm :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ,
      matTwoSystem.dendriformAlgebra.succ X Y ≠ matTwoSystem.dendriformAlgebra.succ Y X := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
  have hne01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h00 := congrFun (congrFun h 0) 0
  simp only [dendriformAlgebra_succ_apply, matTwoSystem_fstOp_apply, neg_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne01, one_mul, neg_zero,
    zero_mul, Matrix.neg_apply, Matrix.single_apply, and_self, ↓reduceIte,
    Matrix.zero_apply] at h00
  norm_num at h00

/-- The total associative dendriform multiplication `totalMul` of `matTwoSystem` on
$M_2(\mathbb{Q})$ is noncommutative. -/
theorem matTwoSystem_dendriform_totalMul_not_comm :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ,
      matTwoSystem.dendriformAlgebra.totalMul X Y ≠
        matTwoSystem.dendriformAlgebra.totalMul Y X := by
  refine ⟨Matrix.single 0 0 1, Matrix.single 0 1 1, fun h ↦ ?_⟩
  have hne10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h01 := congrFun (congrFun h 0) 1
  simp only [totalMul_apply, matTwoSystem_sndOp_apply, matTwoSystem_fstOp_apply, neg_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne10, one_mul,
    neg_add_cancel, mul_zero, zero_add, neg_zero, Matrix.neg_apply, Matrix.single_apply, and_self,
    ↓reduceIte, Matrix.zero_apply] at h01
  norm_num at h01

/-- The shifted operator $X \mapsto -E_{00} X - X$ on $M_2(\mathbb{Q})$ is a generalized
Rota–Baxter operator of weights $(3, 2)$. -/
theorem isGenRotaBaxterOperator_matTwoThreeTwo :
    IsGenRotaBaxterOperator (3 : ℚ) (2 : ℚ) (matTwoNegE00MulLeft - LinearMap.id) := by
  have h32 : IsGenRotaBaxterOperator ((1 : ℚ) + 2) ((1 : ℚ) * 2)
      (matTwoNegE00MulLeft - LinearMap.id) := by
    rw [← isRotaBaxterSystem_add_smul_id_iff_isGenRotaBaxterOperator]
    have h1 : matTwoNegE00MulLeft - LinearMap.id + (1 : ℚ) • LinearMap.id =
        matTwoNegE00MulLeft := by
      rw [one_smul, sub_add_cancel]
    have h2 : matTwoNegE00MulLeft - LinearMap.id + (2 : ℚ) • LinearMap.id =
        matTwoNegE00MulLeft + (1 : ℚ) • LinearMap.id := by
      ext X i j
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, one_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [h1, h2]
    exact IsRotaBaxterOperator.isRotaBaxterSystem_add_smul_id
      isRotaBaxterOperator_matTwoNegE00MulLeft
  have h3 : (1 : ℚ) + 2 = 3 := by norm_num
  have h2 : (1 : ℚ) * 2 = 2 := by norm_num
  rwa [h3, h2] at h32

end RotaBaxterSystem

/-- Concrete generalized Rota–Baxter operator $X \mapsto -E_{00} X - X$ of weights $(3, 2)$ on the
noncommutative matrix algebra $M_2(\mathbb{Q})$. -/
def GenRotaBaxterOperator.matTwoThreeTwo :
    GenRotaBaxterOperator (3 : ℚ) (2 : ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
  GenRotaBaxterOperator.ofIsGenRotaBaxterOperator
    (RotaBaxterSystem.matTwoNegE00MulLeft - LinearMap.id)
    RotaBaxterSystem.isGenRotaBaxterOperator_matTwoThreeTwo

lemma GenRotaBaxterOperator.matTwoThreeTwo_def :
    matTwoThreeTwo =
      GenRotaBaxterOperator.ofIsGenRotaBaxterOperator
        (RotaBaxterSystem.matTwoNegE00MulLeft - LinearMap.id)
        RotaBaxterSystem.isGenRotaBaxterOperator_matTwoThreeTwo := rfl
@[simp, grind =]
lemma GenRotaBaxterOperator.matTwoThreeTwo_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    matTwoThreeTwo X = -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * X - X := rfl

/-- Applying `toRotaBaxterSystemThreeTwo` to `GenRotaBaxterOperator.matTwoThreeTwo` recovers the
noncommutative Rota–Baxter system `RotaBaxterSystem.matTwoSystem` on $M_2(\mathbb{Q})$. -/
@[simp, grind =]
theorem GenRotaBaxterOperator.toRotaBaxterSystemThreeTwo_matTwoThreeTwo :
    matTwoThreeTwo.toRotaBaxterSystemThreeTwo = RotaBaxterSystem.matTwoSystem := by
  ext X i j
  · simp only [toRotaBaxterSystemThreeTwo_fstOp, LinearMap.add_apply, LinearMap.id_apply,
      toLinearMap_apply, matTwoThreeTwo_apply, sub_add_cancel,
      RotaBaxterSystem.matTwoSystem_fstOp_apply]
  · simp only [toRotaBaxterSystemThreeTwo_sndOp, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, toLinearMap_apply, matTwoThreeTwo_apply,
      RotaBaxterSystem.matTwoSystem_sndOp_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring

end NoncommutativeMatrixWitness

end Papers.arxiv_2112_00332
