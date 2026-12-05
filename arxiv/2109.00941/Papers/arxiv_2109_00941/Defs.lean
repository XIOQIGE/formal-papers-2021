/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Rowen, Yoav Segev, "Axes in
   non-associative algebras", arXiv:2109.00941, https://arxiv.org/abs/2109.00941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Foundations for Axes in Non-Associative Algebras

Core definitions, eigenspace decompositions, explicit polynomial projection operators, and the
Vandermonde orbit decomposition for left, right, and two-sided primitive axes in non-associative,
not necessarily unital or commutative algebras over a field `F`.

## Main declarations

- `leftMul`, `rightMul`: left and right multiplication endomorphisms $L_a(x) = ax$ and
  $R_a(x) = xa$.
- `leftEigenspace`, `rightEigenspace`, `eigenspace₂`, `symmEigenspace`: left, right, simultaneous
  two-sided $(\lambda, \delta)$-eigenspaces $A_{\lambda, \delta}(a)$, and Albert's symmetric
  Jordan eigenspaces $\mathring{A}_\lambda(a) = \{x \in A \mid ax + xa = 2\lambda x\}$.
- `IsFlexibleElem`, `commutative_isFlexible`: elementwise flexibility and flexibility of every
  commutative magma.
- `IsLeftAxis`, `IsPrimitiveLeftAxis`, `LeftBasicFusionRule`, `LeftInvolutoryFusionRule`,
  `IsPrimitiveLeftAxisOfType`, `IsRightAxis`, `IsPrimitiveRightAxis`, `RightBasicFusionRule`,
  `RightInvolutoryFusionRule`, `IsPrimitiveRightAxisOfType`, `IsPrimitiveAxisOfType`,
  `IsJordanTypeAxis`: left, right, two-sided, and Jordan-type primitive axes with involutory
  fusion rules.
- `axisCompOneOne`, `axisCompZeroZero`, `axisCompZeroDel`, `axisCompLamZero`, `axisCompLamDel`,
  `axisCoeff`, `eq_axis_decomp`, `axis_decomp_unique`: explicit polynomial projectors and unique
  five-part decomposition
  $x = \alpha_x a + x_{0,0} + x_{0,\delta} + x_{\lambda,0} + x_{\lambda,\delta}$ for a two-sided
  primitive axis of type $(\lambda, \delta)$.
- `leftOrbitSubspace`, `leftOrbitSubspace_eq_iSup`: Vandermonde decomposition
  $V_a(y) = \sum_{i=0}^{m-1} F L_a^i y = \bigoplus_{j=1}^m F y_j$.

## Source correspondence

- `main.tex` (`arXiv:2109.00941`):
  - Section 1 (`ll. 318–346`): `leftMul`, `rightMul`, `leftEigenspace`, `rightEigenspace`,
    `eigenspace₂`
  - Definitions 1.1 (`\label{defs main20}`, Eq. `\label{flex1}`): `IsFlexible` (imported from
    `PaperLib.Algebra.NonAssociative.Alternative`), `IsPowerAssociative` (imported from
    `PaperLib.Algebra.NonAssoc.PowerAssociative.Basic`), `commutative_isFlexible`
  - Definitions 1.2 (`\label{defs main3}`, Eq. `\label{eq decomposition}`): `IsLeftAxis`,
    `IsPrimitiveLeftAxis`, `LeftBasicFusionRule`, `LeftInvolutoryFusionRule`,
    `IsPrimitiveLeftAxisOfType`, `IsRightAxis`, `IsPrimitiveRightAxis`, `RightBasicFusionRule`,
    `RightInvolutoryFusionRule`, `IsPrimitiveRightAxisOfType`, `IsPrimitiveAxisOfType`,
    `IsJordanTypeAxis`, `eq_axis_decomp`, `axis_decomp_unique`
  - Equation: `symmEigenspace`
  - Proposition 2.1: `leftOrbitSubspace`,
    `leftOrbitSubspace_eq_iSup`
  - Section 2.1 (`l. 692`): `IsFlexibleElem`

## Formalization Notes

- In Definition 1.2(2)(ii) (`\label{defs main3}`, `main.tex` l. 442), the source writes
  $B A_\lambda = A_\lambda B \subseteq A_\lambda$, whereas $B A_\lambda \ne A_\lambda B$ in
  non-commutative algebras (for example Examples 2.2(i)–(ii)). `LeftBasicFusionRule` uses the
  intended inclusions $B A_\mu \subseteq A_\mu$ and $A_\mu B \subseteq A_\mu$ (matching
  Definition 1.2(3)(ii)); a compiling disproof of $B A_\lambda = A_\lambda B$ is recorded in
  `Papers/arxiv_2109_00941/ErrataCounterexamplesPart1.lean`.
-/

public section

namespace Papers.arxiv_2109_00941

open scoped BigOperators Pointwise

section OperatorsAndEigenspaces

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- Left multiplication operator $L_a(x) = a \cdot x$ as an `F`-linear endomorphism of `A`. -/
abbrev leftMul (a : A) : Module.End F A := LinearMap.mulLeft F a

/-- Right multiplication operator $R_a(x) = x \cdot a$ as an `F`-linear endomorphism of `A`. -/
abbrev rightMul (a : A) : Module.End F A := LinearMap.mulRight F a

/-- Left $\lambda$-eigenspace $A_\lambda(L_a) = \{v \in A \mid a \cdot v = \lambda v\}$. -/
abbrev leftEigenspace (a : A) (μ : F) : Submodule F A :=
  Module.End.eigenspace (leftMul F a) μ

/-- Right $\delta$-eigenspace $A_\delta(R_a) = \{v \in A \mid v \cdot a = \delta v\}$. -/
abbrev rightEigenspace (a : A) (ν : F) : Submodule F A :=
  Module.End.eigenspace (rightMul F a) ν

/-- Simultaneous two-sided $(\mu, \nu)$-eigenspace
$A_{\mu, \nu}(a) = A_\mu(L_a) \sqcap A_\nu(R_a)$. -/
def eigenspace₂ (a : A) (μ ν : F) : Submodule F A :=
  leftEigenspace F a μ ⊓ rightEigenspace F a ν

/-- Symmetric Jordan eigenspace
$\mathring{A}_\lambda(a) = \{x \in A \mid a x + x a = 2\lambda x\}$. -/
def symmEigenspace (a : A) (μ : F) : Submodule F A :=
  Module.End.eigenspace (leftMul F a + rightMul F a) (2 * μ)

variable {F}

/-- Membership in `eigenspace₂ F a μ ν` means `a * x = μ • x` and `x * a = ν • x`. -/
@[simp, grind =]
theorem mem_eigenspace₂_iff {a x : A} {μ ν : F} :
    x ∈ eigenspace₂ F a μ ν ↔ a * x = μ • x ∧ x * a = ν • x := by
  simp [eigenspace₂]

/-- Membership in `symmEigenspace F a μ` means `a * x + x * a = (2 * μ) • x`. -/
@[simp, grind =]
theorem mem_symmEigenspace_iff {a x : A} {μ : F} :
    x ∈ symmEigenspace F a μ ↔ a * x + x * a = (2 * μ) • x := by
  simp [symmEigenspace]

/-- Every element of `eigenspace₂ F a μ μ` belongs to `symmEigenspace F a μ`. -/
theorem eigenspace₂_le_symmEigenspace (a : A) (μ : F) :
    eigenspace₂ F a μ μ ≤ symmEigenspace F a μ := by
  intro x hx
  rw [mem_eigenspace₂_iff] at hx
  rw [mem_symmEigenspace_iff, hx.1, hx.2, ← add_smul, two_mul]

end OperatorsAndEigenspaces

section FlexibilityDefinitions

/-- An element `a` in a magma `A` is *flexible* if `(a * x) * a = a * (x * a)` and
`(x * a) * x = x * (a * x)` for all `x : A`. -/
def IsFlexibleElem {A : Type*} [Mul A] (a : A) : Prop :=
  (∀ x : A, (a * x) * a = a * (x * a)) ∧ (∀ x : A, (x * a) * x = x * (a * x))

/-- Unfolding characterization of `IsFlexibleElem`. -/
@[simp, grind =]
theorem isFlexibleElem_iff {A : Type*} [Mul A] (a : A) :
    IsFlexibleElem a ↔
      (∀ x : A, (a * x) * a = a * (x * a)) ∧ (∀ x : A, (x * a) * x = x * (a * x)) :=
  Iff.rfl

/-- Every commutative magma is flexible (`(x * y) * x = x * (y * x)`). -/
theorem commutative_isFlexible (A : Type*) [CommMagma A] : IsFlexible A :=
  inferInstance

/-- In a flexible magma, every element is flexible in the sense of `IsFlexibleElem`. -/
theorem IsFlexible.isFlexibleElem {A : Type*} [Mul A] [IsFlexible A] (a : A) :
    IsFlexibleElem a :=
  ⟨fun x ↦ IsFlexible.flexible a x, fun x ↦ IsFlexible.flexible x a⟩

end FlexibilityDefinitions

section AxisDefinitions

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- A left axis of type `s : Finset F` is an idempotent `a : A` whose left multiplication
operator `L_a` is annihilated by $t(t - 1)\prod_{\mu \in s} (t - \mu)$ with `0, 1 ∉ s`. -/
structure IsLeftAxis (a : A) (s : Finset F) : Prop where
  /-- `a` is an idempotent (`a * a = a`). -/
  idempotent : IsIdempotentElem a
  /-- None of the auxiliary eigenvalues in `s` equals `0` or `1`. -/
  ne_zero_one : ∀ μ ∈ s, μ ≠ 0 ∧ μ ≠ 1
  /-- `L_a` satisfies the split separable polynomial $t(t - 1)\prod_{\mu \in s}(t - \mu)$. -/
  annihilates :
    Polynomial.aeval (leftMul F a)
      (Polynomial.X * (Polynomial.X - 1) * ∏ μ ∈ s, (Polynomial.X - Polynomial.C μ)) = 0

/-- A left axis `a` is *primitive* if its left `1`-eigenspace equals `F ∙ a`. -/
def IsPrimitiveLeftAxis (a : A) (s : Finset F) : Prop :=
  IsLeftAxis F a s ∧ leftEigenspace F a 1 = Submodule.span F {a}

/-- The left `0`-plus-`1` subspace $B_L(a) = A_1(L_a) \sqcup A_0(L_a)$. -/
@[expose] def leftZeroOneSubspace (a : A) : Submodule F A :=
  leftEigenspace F a 1 ⊔ leftEigenspace F a 0

omit [IsScalarTower F A A] in
/-- Definitional unfolding of `leftZeroOneSubspace`. -/
theorem leftZeroOneSubspace_def (a : A) :
    leftZeroOneSubspace F a = leftEigenspace F a 1 ⊔ leftEigenspace F a 0 :=
  rfl

/-- Left basic fusion rules for a left axis `a` of type `s`:
(i) $B_L(a)$ is closed under multiplication;
(ii) $B_L(a) A_\mu(L_a) \subseteq A_\mu(L_a)$ and $A_\mu(L_a) B_L(a) \subseteq A_\mu(L_a)$ for
each $\mu \in s$;
(iii) for each $\mu \in s$ there exists $\mu' \in s$ with
$A_\mu(L_a) A_{\mu'}(L_a) \subseteq B_L(a)$. -/
structure LeftBasicFusionRule (a : A) (s : Finset F) : Prop where
  /-- $B_L(a) = A_1(L_a) \sqcup A_0(L_a)$ is closed under multiplication. -/
  mul_mem_zeroOne : ∀ ⦃x y : A⦄,
    x ∈ leftZeroOneSubspace F a → y ∈ leftZeroOneSubspace F a → x * y ∈ leftZeroOneSubspace F a
  /-- Left multiplication by $B_L(a)$ preserves $A_\mu(L_a)$. -/
  zeroOne_mul_eigenspace : ∀ μ ∈ s, ∀ ⦃b v : A⦄,
    b ∈ leftZeroOneSubspace F a → v ∈ leftEigenspace F a μ → b * v ∈ leftEigenspace F a μ
  /-- Right multiplication by $B_L(a)$ preserves $A_\mu(L_a)$. -/
  eigenspace_mul_zeroOne : ∀ μ ∈ s, ∀ ⦃v b : A⦄,
    v ∈ leftEigenspace F a μ → b ∈ leftZeroOneSubspace F a → v * b ∈ leftEigenspace F a μ
  /-- Every $\mu \in s$ has a partner $\mu' \in s$ with
  $A_\mu(L_a) A_{\mu'}(L_a) \subseteq B_L(a)$. -/
  exists_partner : ∀ μ ∈ s, ∃ μ' ∈ s, ∀ ⦃u v : A⦄,
    u ∈ leftEigenspace F a μ → v ∈ leftEigenspace F a μ' → u * v ∈ leftZeroOneSubspace F a

/-- Left involutory fusion rules: left basic fusion rules together with
$A_\mu(L_a)^2 \subseteq B_L(a)$ for every $\mu \in s$. -/
structure LeftInvolutoryFusionRule (a : A) (s : Finset F) : Prop extends
    LeftBasicFusionRule F a s where
  /-- For every $\mu \in s$, $A_\mu(L_a) A_\mu(L_a) \subseteq B_L(a)$. -/
  eigenspace_mul_self : ∀ μ ∈ s, ∀ ⦃u v : A⦄,
    u ∈ leftEigenspace F a μ → v ∈ leftEigenspace F a μ → u * v ∈ leftZeroOneSubspace F a

/-- A primitive left axis `a` of single type `λ` (`λ ∉ {0, 1}`) satisfying the left involutory
fusion rules: `(L_a - λ)(L_a - 1)L_a = 0`, `A_1(L_a) = F ∙ a`, and the `ℤ₂`-grading fusion laws
between $B_L(a) = F a \sqcup A_0(L_a)$ and $A_\lambda(L_a)$. -/
structure IsPrimitiveLeftAxisOfType (a : A) (lam : F) : Prop where
  /-- `a` is an idempotent (`a * a = a`). -/
  idempotent : IsIdempotentElem a
  /-- `λ ≠ 0`. -/
  ne_zero : lam ≠ 0
  /-- `λ ≠ 1`. -/
  ne_one : lam ≠ 1
  /-- `(L_a - λ)(L_a - 1)L_a = 0`. -/
  poly_annihilates :
    (leftMul F a - lam • 1) * (leftMul F a - 1) * leftMul F a = 0
  /-- Primitivity: $A_1(L_a) = F \cdot a$. -/
  primitive : leftEigenspace F a 1 = Submodule.span F {a}
  /-- $B_L(a) = A_1(L_a) \sqcup A_0(L_a)$ is closed under multiplication. -/
  mul_mem_zeroOne : ∀ ⦃x y : A⦄,
    x ∈ leftZeroOneSubspace F a → y ∈ leftZeroOneSubspace F a → x * y ∈ leftZeroOneSubspace F a
  /-- $B_L(a) A_\lambda(L_a) \subseteq A_\lambda(L_a)$. -/
  zeroOne_mul_eigenspace : ∀ ⦃b v : A⦄,
    b ∈ leftZeroOneSubspace F a → v ∈ leftEigenspace F a lam → b * v ∈ leftEigenspace F a lam
  /-- $A_\lambda(L_a) B_L(a) \subseteq A_\lambda(L_a)$. -/
  eigenspace_mul_zeroOne : ∀ ⦃v b : A⦄,
    v ∈ leftEigenspace F a lam → b ∈ leftZeroOneSubspace F a → v * b ∈ leftEigenspace F a lam
  /-- $A_\lambda(L_a) A_\lambda(L_a) \subseteq B_L(a)$. -/
  eigenspace_mul_self : ∀ ⦃u v : A⦄,
    u ∈ leftEigenspace F a lam → v ∈ leftEigenspace F a lam → u * v ∈ leftZeroOneSubspace F a

/-- A right axis of type `s : Finset F` is an idempotent `a : A` whose right multiplication
operator `R_a` is annihilated by $t(t - 1)\prod_{\delta \in s}(t - \delta)$ with `0, 1 ∉ s`. -/
structure IsRightAxis (a : A) (s : Finset F) : Prop where
  /-- `a` is an idempotent (`a * a = a`). -/
  idempotent : IsIdempotentElem a
  /-- None of the auxiliary eigenvalues in `s` equals `0` or `1`. -/
  ne_zero_one : ∀ δ ∈ s, δ ≠ 0 ∧ δ ≠ 1
  /-- `R_a` satisfies the split separable polynomial $t(t - 1)\prod_{\delta \in s}(t - \delta)$. -/
  annihilates :
    Polynomial.aeval (rightMul F a)
      (Polynomial.X * (Polynomial.X - 1) * ∏ δ ∈ s, (Polynomial.X - Polynomial.C δ)) = 0

/-- A right axis `a` is *primitive* if its right `1`-eigenspace equals `F ∙ a`. -/
def IsPrimitiveRightAxis (a : A) (s : Finset F) : Prop :=
  IsRightAxis F a s ∧ rightEigenspace F a 1 = Submodule.span F {a}

/-- The right `0`-plus-`1` subspace $B_R(a) = A_1(R_a) \sqcup A_0(R_a)$. -/
@[expose] def rightZeroOneSubspace (a : A) : Submodule F A :=
  rightEigenspace F a 1 ⊔ rightEigenspace F a 0

omit [SMulCommClass F A A] in
/-- Definitional unfolding of `rightZeroOneSubspace`. -/
theorem rightZeroOneSubspace_def (a : A) :
    rightZeroOneSubspace F a = rightEigenspace F a 1 ⊔ rightEigenspace F a 0 :=
  rfl

/-- Right basic fusion rules for a right axis `a` of type `s`. -/
structure RightBasicFusionRule (a : A) (s : Finset F) : Prop where
  /-- $B_R(a) = A_1(R_a) \sqcup A_0(R_a)$ is closed under multiplication. -/
  mul_mem_zeroOne : ∀ ⦃x y : A⦄,
    x ∈ rightZeroOneSubspace F a → y ∈ rightZeroOneSubspace F a → x * y ∈ rightZeroOneSubspace F a
  /-- Left multiplication by $B_R(a)$ preserves $A_\delta(R_a)$. -/
  zeroOne_mul_eigenspace : ∀ δ ∈ s, ∀ ⦃b v : A⦄,
    b ∈ rightZeroOneSubspace F a → v ∈ rightEigenspace F a δ → b * v ∈ rightEigenspace F a δ
  /-- Right multiplication by $B_R(a)$ preserves $A_\delta(R_a)$. -/
  eigenspace_mul_zeroOne : ∀ δ ∈ s, ∀ ⦃v b : A⦄,
    v ∈ rightEigenspace F a δ → b ∈ rightZeroOneSubspace F a → v * b ∈ rightEigenspace F a δ
  /-- Every $\delta \in s$ has a partner $\delta' \in s$ with
  $A_\delta(R_a) A_{\delta'}(R_a) \subseteq B_R(a)$. -/
  exists_partner : ∀ δ ∈ s, ∃ δ' ∈ s, ∀ ⦃u v : A⦄,
    u ∈ rightEigenspace F a δ → v ∈ rightEigenspace F a δ' → u * v ∈ rightZeroOneSubspace F a

/-- Right involutory fusion rules: right basic fusion rules together with
$A_\delta(R_a)^2 \subseteq B_R(a)$ for every $\delta \in s$. -/
structure RightInvolutoryFusionRule (a : A) (s : Finset F) : Prop extends
    RightBasicFusionRule F a s where
  /-- For every $\delta \in s$, $A_\delta(R_a) A_\delta(R_a) \subseteq B_R(a)$. -/
  eigenspace_mul_self : ∀ δ ∈ s, ∀ ⦃u v : A⦄,
    u ∈ rightEigenspace F a δ → v ∈ rightEigenspace F a δ → u * v ∈ rightZeroOneSubspace F a

/-- A primitive right axis `a` of single type `δ` (`δ ∉ {0, 1}`) satisfying the right involutory
fusion rules. -/
structure IsPrimitiveRightAxisOfType (a : A) (del : F) : Prop where
  /-- `a` is an idempotent (`a * a = a`). -/
  idempotent : IsIdempotentElem a
  /-- `δ ≠ 0`. -/
  ne_zero : del ≠ 0
  /-- `δ ≠ 1`. -/
  ne_one : del ≠ 1
  /-- `(R_a - δ)(R_a - 1)R_a = 0`. -/
  poly_annihilates :
    (rightMul F a - del • 1) * (rightMul F a - 1) * rightMul F a = 0
  /-- Primitivity: $A_1(R_a) = F \cdot a$. -/
  primitive : rightEigenspace F a 1 = Submodule.span F {a}
  /-- $B_R(a) = A_1(R_a) \sqcup A_0(R_a)$ is closed under multiplication. -/
  mul_mem_zeroOne : ∀ ⦃x y : A⦄,
    x ∈ rightZeroOneSubspace F a → y ∈ rightZeroOneSubspace F a → x * y ∈ rightZeroOneSubspace F a
  /-- $B_R(a) A_\delta(R_a) \subseteq A_\delta(R_a)$. -/
  zeroOne_mul_eigenspace : ∀ ⦃b v : A⦄,
    b ∈ rightZeroOneSubspace F a → v ∈ rightEigenspace F a del → b * v ∈ rightEigenspace F a del
  /-- $A_\delta(R_a) B_R(a) \subseteq A_\delta(R_a)$. -/
  eigenspace_mul_zeroOne : ∀ ⦃v b : A⦄,
    v ∈ rightEigenspace F a del → b ∈ rightZeroOneSubspace F a → v * b ∈ rightEigenspace F a del
  /-- $A_\delta(R_a) A_\delta(R_a) \subseteq B_R(a)$. -/
  eigenspace_mul_self : ∀ ⦃u v : A⦄,
    u ∈ rightEigenspace F a del → v ∈ rightEigenspace F a del → u * v ∈ rightZeroOneSubspace F a

/-- A two-sided primitive axis `a` of type `(λ, δ)` is simultaneously a primitive left axis of
type `λ` and a primitive right axis of type `δ` such that $L_a$ and $R_a$ commute. -/
structure IsPrimitiveAxisOfType (a : A) (lam del : F) : Prop where
  /-- `a` is a primitive left axis of type `λ` with left involutory fusion rules. -/
  left : IsPrimitiveLeftAxisOfType F a lam
  /-- `a` is a primitive right axis of type `δ` with right involutory fusion rules. -/
  right : IsPrimitiveRightAxisOfType F a del
  /-- Left and right multiplication by `a` commute: `(a * x) * a = a * (x * a)`. -/
  commute_mul : Commute (leftMul F a) (rightMul F a)

/-- A primitive axis `a` of type `(λ, δ)` is of *Jordan type* `(λ, δ)` if
$A_{\lambda, 0}(a) = 0$ and $A_{0, \delta}(a) = 0$. -/
structure IsJordanTypeAxis (a : A) (lam del : F) : Prop extends
    IsPrimitiveAxisOfType F a lam del where
  /-- The off-diagonal $(\lambda, 0)$-eigenspace vanishes. -/
  eigenspace_lam_zero_eq_bot : eigenspace₂ F a lam 0 = ⊥
  /-- The off-diagonal $(0, \delta)$-eigenspace vanishes. -/
  eigenspace_zero_del_eq_bot : eigenspace₂ F a 0 del = ⊥

variable {F}

omit [IsScalarTower F A A] in
/-- Equivalence between `IsPrimitiveLeftAxisOfType F a lam` and `IsPrimitiveLeftAxis F a {lam}`
equipped with `LeftInvolutoryFusionRule F a {lam}`. -/
theorem isPrimitiveLeftAxisOfType_iff_singleton {a : A} {lam : F} :
    IsPrimitiveLeftAxisOfType F a lam ↔
      IsPrimitiveLeftAxis F a {lam} ∧ LeftInvolutoryFusionRule F a {lam} := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨hax, hprim⟩, hfus⟩ ↦ ?_⟩
  · refine ⟨⟨⟨h.idempotent, by simp [h.ne_zero, h.ne_one], ?_⟩, h.primitive⟩,
      ⟨⟨h.mul_mem_zeroOne, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩, fun μ hμ ↦ ?_⟩⟩
    · simp only [Finset.prod_singleton, map_mul, map_sub, Polynomial.aeval_X,
        map_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have hcomm : Commute (leftMul F a) (leftMul F a - 1) :=
        Commute.sub_right (Commute.refl _) (Commute.one_right _)
      have hcomm2 : Commute (leftMul F a) (leftMul F a - lam • 1) :=
        Commute.sub_right (Commute.refl _) (Commute.smul_right (Commute.one_right _) _)
      calc
        leftMul F a * ((leftMul F a - 1) * (leftMul F a - lam • 1))
            = (leftMul F a * (leftMul F a - 1)) * (leftMul F a - lam • 1) := by rw [← mul_assoc]
        _ = ((leftMul F a - 1) * leftMul F a) * (leftMul F a - lam • 1) := by rw [hcomm.eq]
        _ = (leftMul F a - 1) * (leftMul F a * (leftMul F a - lam • 1)) := by rw [mul_assoc]
        _ = (leftMul F a - 1) * ((leftMul F a - lam • 1) * leftMul F a) := by rw [hcomm2.eq]
        _ = ((leftMul F a - 1) * (leftMul F a - lam • 1)) * leftMul F a := by rw [← mul_assoc]
        _ = ((leftMul F a - lam • 1) * (leftMul F a - 1)) * leftMul F a := by
              rw [(Commute.sub_left (Commute.sub_right (Commute.refl _) (Commute.smul_right
                (Commute.one_right _) _)) (Commute.sub_right (Commute.one_left _)
                (Commute.smul_right (Commute.refl _) _))).eq]
        _ = 0 := h.poly_annihilates
    · rcases Finset.mem_singleton.mp hμ with rfl; exact h.zeroOne_mul_eigenspace
    · rcases Finset.mem_singleton.mp hμ with rfl; exact h.eigenspace_mul_zeroOne
    · rcases Finset.mem_singleton.mp hμ with rfl
      exact ⟨μ, Finset.mem_singleton_self _, h.eigenspace_mul_self⟩
    · rcases Finset.mem_singleton.mp hμ with rfl; exact h.eigenspace_mul_self
  · obtain ⟨h0, h1⟩ := hax.ne_zero_one lam (Finset.mem_singleton_self _)
    refine ⟨hax.idempotent, h0, h1, ?_, hprim, hfus.mul_mem_zeroOne,
      hfus.zeroOne_mul_eigenspace lam (Finset.mem_singleton_self _),
      hfus.eigenspace_mul_zeroOne lam (Finset.mem_singleton_self _),
      hfus.eigenspace_mul_self lam (Finset.mem_singleton_self _)⟩
    have hann := hax.annihilates
    simp only [Finset.prod_singleton, map_mul, map_sub, Polynomial.aeval_X,
      map_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hann
    have hcomm : Commute (leftMul F a) (leftMul F a - 1) :=
      Commute.sub_right (Commute.refl _) (Commute.one_right _)
    have hcomm2 : Commute (leftMul F a) (leftMul F a - lam • 1) :=
      Commute.sub_right (Commute.refl _) (Commute.smul_right (Commute.one_right _) _)
    calc
      (leftMul F a - lam • 1) * (leftMul F a - 1) * leftMul F a
          = (leftMul F a - 1) * (leftMul F a - lam • 1) * leftMul F a := by
            rw [(Commute.sub_left (Commute.sub_right (Commute.refl _) (Commute.smul_right
              (Commute.one_right _) _)) (Commute.sub_right (Commute.one_left _)
              (Commute.smul_right (Commute.refl _) _))).eq]
      _ = (leftMul F a - 1) * ((leftMul F a - lam • 1) * leftMul F a) := by rw [mul_assoc]
      _ = (leftMul F a - 1) * (leftMul F a * (leftMul F a - lam • 1)) := by rw [← hcomm2.eq]
      _ = ((leftMul F a - 1) * leftMul F a) * (leftMul F a - lam • 1) := by rw [← mul_assoc]
      _ = (leftMul F a * (leftMul F a - 1)) * (leftMul F a - lam • 1) := by rw [← hcomm.eq]
      _ = leftMul F a * ((leftMul F a - 1) * (leftMul F a - lam • 1)) := by rw [mul_assoc]
      _ = 0 := hann

omit [SMulCommClass F A A] in
/-- Equivalence between `IsPrimitiveRightAxisOfType F a del` and `IsPrimitiveRightAxis F a {del}`
equipped with `RightInvolutoryFusionRule F a {del}`. -/
theorem isPrimitiveRightAxisOfType_iff_singleton {a : A} {del : F} :
    IsPrimitiveRightAxisOfType F a del ↔
      IsPrimitiveRightAxis F a {del} ∧ RightInvolutoryFusionRule F a {del} := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨hax, hprim⟩, hfus⟩ ↦ ?_⟩
  · refine ⟨⟨⟨h.idempotent, by simp [h.ne_zero, h.ne_one], ?_⟩, h.primitive⟩,
      ⟨⟨h.mul_mem_zeroOne, fun δ hδ ↦ ?_, fun δ hδ ↦ ?_, fun δ hδ ↦ ?_⟩, fun δ hδ ↦ ?_⟩⟩
    · simp only [Finset.prod_singleton, map_mul, map_sub, Polynomial.aeval_X,
        map_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have hcomm : Commute (rightMul F a) (rightMul F a - 1) :=
        Commute.sub_right (Commute.refl _) (Commute.one_right _)
      have hcomm2 : Commute (rightMul F a) (rightMul F a - del • 1) :=
        Commute.sub_right (Commute.refl _) (Commute.smul_right (Commute.one_right _) _)
      calc
        rightMul F a * ((rightMul F a - 1) * (rightMul F a - del • 1))
            = (rightMul F a * (rightMul F a - 1)) * (rightMul F a - del • 1) := by rw [← mul_assoc]
        _ = ((rightMul F a - 1) * rightMul F a) * (rightMul F a - del • 1) := by rw [hcomm.eq]
        _ = (rightMul F a - 1) * (rightMul F a * (rightMul F a - del • 1)) := by rw [mul_assoc]
        _ = (rightMul F a - 1) * ((rightMul F a - del • 1) * rightMul F a) := by rw [hcomm2.eq]
        _ = ((rightMul F a - 1) * (rightMul F a - del • 1)) * rightMul F a := by rw [← mul_assoc]
        _ = ((rightMul F a - del • 1) * (rightMul F a - 1)) * rightMul F a := by
              rw [(Commute.sub_left (Commute.sub_right (Commute.refl _) (Commute.smul_right
                (Commute.one_right _) _)) (Commute.sub_right (Commute.one_left _)
                (Commute.smul_right (Commute.refl _) _))).eq]
        _ = 0 := h.poly_annihilates
    · rcases Finset.mem_singleton.mp hδ with rfl; exact h.zeroOne_mul_eigenspace
    · rcases Finset.mem_singleton.mp hδ with rfl; exact h.eigenspace_mul_zeroOne
    · rcases Finset.mem_singleton.mp hδ with rfl
      exact ⟨δ, Finset.mem_singleton_self _, h.eigenspace_mul_self⟩
    · rcases Finset.mem_singleton.mp hδ with rfl; exact h.eigenspace_mul_self
  · obtain ⟨h0, h1⟩ := hax.ne_zero_one del (Finset.mem_singleton_self _)
    refine ⟨hax.idempotent, h0, h1, ?_, hprim, hfus.mul_mem_zeroOne,
      hfus.zeroOne_mul_eigenspace del (Finset.mem_singleton_self _),
      hfus.eigenspace_mul_zeroOne del (Finset.mem_singleton_self _),
      hfus.eigenspace_mul_self del (Finset.mem_singleton_self _)⟩
    have hann := hax.annihilates
    simp only [Finset.prod_singleton, map_mul, map_sub, Polynomial.aeval_X,
      map_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hann
    have hcomm : Commute (rightMul F a) (rightMul F a - 1) :=
      Commute.sub_right (Commute.refl _) (Commute.one_right _)
    have hcomm2 : Commute (rightMul F a) (rightMul F a - del • 1) :=
      Commute.sub_right (Commute.refl _) (Commute.smul_right (Commute.one_right _) _)
    calc
      (rightMul F a - del • 1) * (rightMul F a - 1) * rightMul F a
          = (rightMul F a - 1) * (rightMul F a - del • 1) * rightMul F a := by
            rw [(Commute.sub_left (Commute.sub_right (Commute.refl _) (Commute.smul_right
              (Commute.one_right _) _)) (Commute.sub_right (Commute.one_left _)
              (Commute.smul_right (Commute.refl _) _))).eq]
      _ = (rightMul F a - 1) * ((rightMul F a - del • 1) * rightMul F a) := by rw [mul_assoc]
      _ = (rightMul F a - 1) * (rightMul F a * (rightMul F a - del • 1)) := by rw [← hcomm2.eq]
      _ = ((rightMul F a - 1) * rightMul F a) * (rightMul F a - del • 1) := by rw [← mul_assoc]
      _ = (rightMul F a * (rightMul F a - 1)) * (rightMul F a - del • 1) := by rw [← hcomm.eq]
      _ = rightMul F a * ((rightMul F a - 1) * (rightMul F a - del • 1)) := by rw [mul_assoc]
      _ = 0 := hann

end AxisDefinitions

section ExplicitProjectors

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- Explicit $A_{1,1}(a)$-component $(1 - \lambda)^{-1}(a(ax) - \lambda ax)$ of $x \in A$. -/
noncomputable def axisCompOneOne (a : A) (lam : F) (x : A) : A :=
  (1 - lam)⁻¹ • (a * (a * x) - lam • (a * x))

/-- Explicit left $A_\lambda(L_a)$-component $\lambda^{-1}(ax - \text{axisCompOneOne}(x))$. -/
noncomputable def axisLeftCompLam (a : A) (lam : F) (x : A) : A :=
  lam⁻¹ • (a * x - axisCompOneOne F a lam x)

/-- Explicit left $A_0(L_a)$-component
$x - \text{axisCompOneOne}(x) - \text{axisLeftCompLam}(x)$. -/
noncomputable def axisLeftCompZero (a : A) (lam : F) (x : A) : A :=
  x - axisCompOneOne F a lam x - axisLeftCompLam F a lam x

/-- Explicit right $A_\delta(R_a)$-component $\delta^{-1}(xa - \text{axisCompOneOne}(x))$. -/
noncomputable def axisRightCompDel (a : A) (lam del : F) (x : A) : A :=
  del⁻¹ • (x * a - axisCompOneOne F a lam x)

/-- Explicit right $A_0(R_a)$-component
$x - \text{axisCompOneOne}(x) - \text{axisRightCompDel}(x)$. -/
noncomputable def axisRightCompZero (a : A) (lam del : F) (x : A) : A :=
  x - axisCompOneOne F a lam x - axisRightCompDel F a lam del x

/-- Explicit $A_{\lambda,\delta}(a)$-component
$(\lambda\delta)^{-1}((ax)a - \text{axisCompOneOne}(x))$. -/
noncomputable def axisCompLamDel (a : A) (lam del : F) (x : A) : A :=
  (lam * del)⁻¹ • ((a * x) * a - axisCompOneOne F a lam x)

/-- Explicit $A_{\lambda,0}(a)$-component
$\text{axisLeftCompLam}(x) - \text{axisCompLamDel}(x)$. -/
noncomputable def axisCompLamZero (a : A) (lam del : F) (x : A) : A :=
  axisLeftCompLam F a lam x - axisCompLamDel F a lam del x

/-- Explicit $A_{0,\delta}(a)$-component
$\text{axisRightCompDel}(x) - \text{axisCompLamDel}(x)$. -/
noncomputable def axisCompZeroDel (a : A) (lam del : F) (x : A) : A :=
  axisRightCompDel F a lam del x - axisCompLamDel F a lam del x

/-- Explicit $A_{0,0}(a)$-component
$x - \text{axisCompOneOne}(x) - \text{axisCompZeroDel}(x) - \text{axisCompLamZero}(x) -
\text{axisCompLamDel}(x)$. -/
noncomputable def axisCompZeroZero (a : A) (lam del : F) (x : A) : A :=
  x - axisCompOneOne F a lam x - axisCompZeroDel F a lam del x -
    axisCompLamZero F a lam del x - axisCompLamDel F a lam del x

/-- Scalar coefficient $\alpha_x \in F$ such that $\alpha_x a = \text{axisCompOneOne}(x)$
(defined as `0` when `a = 0`). -/
noncomputable def axisCoeff (a : A) (lam : F) (x : A) : F :=
  @dite _ (∃ c : F, c • a = axisCompOneOne F a lam x) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

variable {F}

omit [IsScalarTower F A A] in
/-- For a primitive left axis `a` of type `λ`, `axisCompOneOne F a lam x` lies in `F ∙ a`. -/
theorem axisCompOneOne_mem_span {a : A} {lam : F} (ha : IsPrimitiveLeftAxisOfType F a lam)
    (x : A) : axisCompOneOne F a lam x ∈ Submodule.span F {a} := by
  rw [← ha.primitive, Module.End.mem_eigenspace_iff, one_smul]
  dsimp only [axisCompOneOne, leftMul, LinearMap.mulLeft_apply]
  have hpoly : a * (a * (a * x)) - (lam + 1) • (a * (a * x)) + lam • (a * x) = 0 := by
    have h0 := LinearMap.congr_fun ha.poly_annihilates x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.zero_apply, leftMul, LinearMap.mulLeft_apply] at h0
    calc
      a * (a * (a * x)) - (lam + 1) • (a * (a * x)) + lam • (a * x)
          = (a * (a * (a * x)) - a * (a * x)) - lam • (a * (a * x) - a * x) := by module
      _ = 0 := by
            simpa only [mul_sub, mul_smul_comm] using h0
  rw [mul_smul_comm, mul_sub, mul_smul_comm]
  have hdiff : a * (a * (a * x)) - lam • (a * (a * x)) = a * (a * x) - lam • (a * x) := by
    calc
      a * (a * (a * x)) - lam • (a * (a * x))
          = (a * (a * (a * x)) - (lam + 1) • (a * (a * x)) + lam • (a * x)) +
              (a * (a * x) - lam • (a * x)) := by module
      _ = a * (a * x) - lam • (a * x) := by rw [hpoly, zero_add]
  rw [hdiff]

omit [IsScalarTower F A A] in
/-- Fundamental identity `axisCoeff F a lam x • a = axisCompOneOne F a lam x`. -/
@[simp, grind =]
theorem axisCoeff_smul {a : A} {lam : F} (ha : IsPrimitiveLeftAxisOfType F a lam) (x : A) :
    axisCoeff F a lam x • a = axisCompOneOne F a lam x := by
  classical
  have hex : ∃ c : F, c • a = axisCompOneOne F a lam x :=
    Submodule.mem_span_singleton.mp (axisCompOneOne_mem_span ha x)
  dsimp only [axisCoeff]
  split_ifs
  exact Classical.choose_spec hex

omit [IsScalarTower F A A] in
/-- `axisLeftCompLam F a lam x` belongs to $A_\lambda(L_a)$. -/
theorem axisLeftCompLam_mem {a : A} {lam : F} (ha : IsPrimitiveLeftAxisOfType F a lam) (x : A) :
    axisLeftCompLam F a lam x ∈ leftEigenspace F a lam := by
  rw [Module.End.mem_eigenspace_iff]
  dsimp only [axisLeftCompLam, leftMul, LinearMap.mulLeft_apply]
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr ha.ne_one.symm
  have ha1 : a * axisCompOneOne F a lam x = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha x
    rw [← ha.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  rw [mul_smul_comm, mul_sub, ha1]
  have h11 : (1 - lam) • axisCompOneOne F a lam x = a * (a * x) - lam • (a * x) := by
    dsimp only [axisCompOneOne]
    rw [smul_smul, mul_inv_cancel₀ h1m, one_smul]
  have hdiff :
      a * (a * x) - axisCompOneOne F a lam x = lam • (a * x - axisCompOneOne F a lam x) := by
    calc
      a * (a * x) - axisCompOneOne F a lam x
          = (a * (a * x) - lam • (a * x)) - (1 - lam) • axisCompOneOne F a lam x +
              lam • (a * x - axisCompOneOne F a lam x) := by module
      _ = lam • (a * x - axisCompOneOne F a lam x) := by rw [h11, sub_self, zero_add]
  rw [hdiff, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne_zero, mul_inv_cancel₀ ha.ne_zero]

omit [IsScalarTower F A A] in
/-- `axisLeftCompZero F a lam x` belongs to $A_0(L_a)$. -/
theorem axisLeftCompZero_mem {a : A} {lam : F} (ha : IsPrimitiveLeftAxisOfType F a lam) (x : A) :
    axisLeftCompZero F a lam x ∈ leftEigenspace F a 0 := by
  rw [Module.End.mem_eigenspace_iff, zero_smul]
  dsimp only [axisLeftCompZero, leftMul, LinearMap.mulLeft_apply]
  have ha1 : a * axisCompOneOne F a lam x = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha x
    rw [← ha.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  have halam : a * axisLeftCompLam F a lam x = lam • axisLeftCompLam F a lam x :=
    (Module.End.mem_eigenspace_iff).mp (axisLeftCompLam_mem ha x)
  have hlam_eq : lam • axisLeftCompLam F a lam x = a * x - axisCompOneOne F a lam x := by
    dsimp only [axisLeftCompLam]
    rw [smul_smul, mul_inv_cancel₀ ha.ne_zero, one_smul]
  rw [mul_sub, mul_sub, ha1, halam, hlam_eq]
  abel

omit [IsScalarTower F A A] in
/-- Left three-part decomposition $x = \alpha_x a + x_0 + x_\lambda$. -/
theorem eq_left_axis_decomp {a : A} {lam : F} (ha : IsPrimitiveLeftAxisOfType F a lam) (x : A) :
    x = axisCoeff F a lam x • a + axisLeftCompZero F a lam x + axisLeftCompLam F a lam x := by
  rw [axisCoeff_smul ha x]
  dsimp only [axisLeftCompZero]
  abel

/-- For a two-sided primitive axis `a` of type `(λ, δ)`, `axisCompOneOne F a lam x` equals
`(1 - δ)⁻¹ • ((x * a) * a - δ • (x * a))`. -/
theorem axisCompOneOne_eq_right {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) : axisCompOneOne F a lam x = (1 - del)⁻¹ • ((x * a) * a - del • (x * a)) := by
  have hx := eq_left_axis_decomp ha.left x
  have h1 : axisCompOneOne F a lam x * a = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha.left x
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← hc, smul_mul_assoc, ha.left.idempotent]
  have hx_mul_a : x * a = axisCompOneOne F a lam x +
      axisLeftCompZero F a lam x * a + axisLeftCompLam F a lam x * a := by
    conv_lhs => rw [hx, axisCoeff_smul ha.left x]
    rw [add_mul, add_mul, h1]
  have h0_ann :
      (axisLeftCompZero F a lam x * a) * a - del • (axisLeftCompZero F a lam x * a) = 0 := by
    have hr := LinearMap.congr_fun ha.right.poly_annihilates (axisLeftCompZero F a lam x)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.zero_apply, rightMul, LinearMap.mulRight_apply,
      sub_mul, smul_mul_assoc] at hr
    have ha0 : a * axisLeftCompZero F a lam x = 0 := by
      have hm := (Module.End.mem_eigenspace_iff).mp (axisLeftCompZero_mem ha.left x)
      simpa using hm
    have hcomm : a * (axisLeftCompZero F a lam x * a) = (a * axisLeftCompZero F a lam x) * a := by
      have hc0 := LinearMap.congr_fun ha.commute_mul (axisLeftCompZero F a lam x)
      simpa only [mul_apply_eq_comp, leftMul, rightMul,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hc0
    have hcomm2 : a * ((axisLeftCompZero F a lam x * a) * a) =
        ((a * axisLeftCompZero F a lam x) * a) * a := by
      have hc1 := LinearMap.congr_fun ha.commute_mul (axisLeftCompZero F a lam x * a)
      simp only [mul_apply_eq_comp, leftMul, rightMul,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hc1
      rw [hc1, hcomm]
    set w := (axisLeftCompZero F a lam x * a) * a - del • (axisLeftCompZero F a lam x * a)
    have hw_a : w * a = w := by
      have hsub : w * a - w = 0 := by
        dsimp only [w]
        calc
          ((axisLeftCompZero F a lam x * a) * a - del • (axisLeftCompZero F a lam x * a)) * a -
              ((axisLeftCompZero F a lam x * a) * a - del • (axisLeftCompZero F a lam x * a))
              = (((axisLeftCompZero F a lam x * a) * a) * a -
                  (axisLeftCompZero F a lam x * a) * a) -
                del • ((axisLeftCompZero F a lam x * a) * a -
                  axisLeftCompZero F a lam x * a) := by
                rw [sub_mul, smul_mul_assoc]; module
          _ = 0 := hr
      exact sub_eq_zero.mp hsub
    have hw_r1 : w ∈ rightEigenspace F a 1 :=
      (Module.End.mem_eigenspace_iff).mpr (by simpa using hw_a)
    rw [ha.right.primitive, Submodule.mem_span_singleton] at hw_r1
    obtain ⟨c, hc⟩ := hw_r1
    have h_l_zero : a * w = 0 := by
      dsimp only [w]
      rw [mul_sub, mul_smul_comm, hcomm2, hcomm, ha0, zero_mul, zero_mul, smul_zero, sub_self]
    rw [← hc, mul_smul_comm, ha.left.idempotent] at h_l_zero
    rw [← hc, h_l_zero]
  have hlam_ann :
      (axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a) = 0 := by
    have hr := LinearMap.congr_fun ha.right.poly_annihilates (axisLeftCompLam F a lam x)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.zero_apply, rightMul, LinearMap.mulRight_apply,
      sub_mul, smul_mul_assoc] at hr
    have ha_mem : a ∈ leftZeroOneSubspace F a :=
      Submodule.mem_sup_left (by rw [ha.left.primitive]; exact Submodule.subset_span rfl)
    have hlam_mem : axisLeftCompLam F a lam x ∈ leftEigenspace F a lam :=
      axisLeftCompLam_mem ha.left x
    have h_in_lam : (axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a) ∈
        leftEigenspace F a lam :=
      Submodule.sub_mem _
        (ha.left.eigenspace_mul_zeroOne (ha.left.eigenspace_mul_zeroOne hlam_mem ha_mem) ha_mem)
        (Submodule.smul_mem _ _ (ha.left.eigenspace_mul_zeroOne hlam_mem ha_mem))
    set w := (axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a)
    have hw_a : w * a = w := by
      have hsub : w * a - w = 0 := by
        dsimp only [w]
        calc
          ((axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a)) * a -
              ((axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a))
              = (((axisLeftCompLam F a lam x * a) * a) * a - (axisLeftCompLam F a lam x * a) * a) -
                  del • ((axisLeftCompLam F a lam x * a) * a - axisLeftCompLam F a lam x * a) := by
                rw [sub_mul, smul_mul_assoc]; module
          _ = 0 := hr
      exact sub_eq_zero.mp hsub
    have hw_r1 : w ∈ rightEigenspace F a 1 :=
      (Module.End.mem_eigenspace_iff).mpr (by simpa using hw_a)
    rw [ha.right.primitive, Submodule.mem_span_singleton] at hw_r1
    obtain ⟨c, hc⟩ := hw_r1
    rw [← hc] at h_in_lam ⊢
    have h_l1 : a * (c • a) = c • a := by rw [mul_smul_comm, ha.left.idempotent]
    have h_llam : a * (c • a) = lam • (c • a) := (Module.End.mem_eigenspace_iff).mp h_in_lam
    have h1lam : (1 - lam) • (c • a) = 0 := by
      calc
        (1 - lam) • (c • a) = a * (c • a) - lam • (c • a) := by rw [h_l1]; module
        _ = 0 := sub_eq_zero.mpr h_llam
    exact (smul_eq_zero.mp h1lam).resolve_left (sub_ne_zero.mpr ha.left.ne_one.symm)
  have hxaa : (x * a) * a - del • (x * a) = (1 - del) • axisCompOneOne F a lam x := by
    rw [hx_mul_a]
    simp only [add_mul, smul_add]
    calc
      axisCompOneOne F a lam x * a + axisLeftCompZero F a lam x * a * a +
            axisLeftCompLam F a lam x * a * a -
          (del • axisCompOneOne F a lam x + del • (axisLeftCompZero F a lam x * a) +
            del • (axisLeftCompLam F a lam x * a))
          = (1 - del) • axisCompOneOne F a lam x +
              (axisLeftCompZero F a lam x * a * a - del • (axisLeftCompZero F a lam x * a)) +
              (axisLeftCompLam F a lam x * a * a - del • (axisLeftCompLam F a lam x * a)) := by
            rw [h1]; module
      _ = (1 - del) • axisCompOneOne F a lam x := by rw [h0_ann, hlam_ann, add_zero, add_zero]
  rw [hxaa, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha.right.ne_one.symm), one_smul]

/-- `axisRightCompDel F a lam del x` belongs to $A_\delta(R_a)$. -/
theorem axisRightCompDel_mem {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) : axisRightCompDel F a lam del x ∈ rightEigenspace F a del := by
  rw [Module.End.mem_eigenspace_iff]
  dsimp only [axisRightCompDel, rightMul, LinearMap.mulRight_apply]
  have h1d : 1 - del ≠ 0 := sub_ne_zero.mpr ha.right.ne_one.symm
  have ha1 : axisCompOneOne F a lam x * a = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha.left x
    rw [← ha.right.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  rw [smul_mul_assoc, sub_mul, ha1]
  have h11 : (1 - del) • axisCompOneOne F a lam x = (x * a) * a - del • (x * a) := by
    rw [axisCompOneOne_eq_right ha x, smul_smul, mul_inv_cancel₀ h1d, one_smul]
  have hdiff :
      (x * a) * a - axisCompOneOne F a lam x = del • (x * a - axisCompOneOne F a lam x) := by
    calc
      (x * a) * a - axisCompOneOne F a lam x
          = ((x * a) * a - del • (x * a)) - (1 - del) • axisCompOneOne F a lam x +
              del • (x * a - axisCompOneOne F a lam x) := by module
      _ = del • (x * a - axisCompOneOne F a lam x) := by rw [h11, sub_self, zero_add]
  rw [hdiff, smul_smul, smul_smul,
    inv_mul_cancel₀ ha.right.ne_zero, mul_inv_cancel₀ ha.right.ne_zero]

/-- `axisRightCompZero F a lam del x` belongs to $A_0(R_a)$. -/
theorem axisRightCompZero_mem {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) : axisRightCompZero F a lam del x ∈ rightEigenspace F a 0 := by
  rw [Module.End.mem_eigenspace_iff, zero_smul]
  dsimp only [axisRightCompZero, rightMul, LinearMap.mulRight_apply]
  have ha1 : axisCompOneOne F a lam x * a = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha.left x
    rw [← ha.right.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  have hadel : axisRightCompDel F a lam del x * a = del • axisRightCompDel F a lam del x :=
    (Module.End.mem_eigenspace_iff).mp (axisRightCompDel_mem ha x)
  have hdel_eq : del • axisRightCompDel F a lam del x = x * a - axisCompOneOne F a lam x := by
    dsimp only [axisRightCompDel]
    rw [smul_smul, mul_inv_cancel₀ ha.right.ne_zero, one_smul]
  rw [sub_mul, sub_mul, ha1, hadel, hdel_eq]
  abel

/-- `axisCompLamDel F a lam del x` belongs to $A_{\lambda, \delta}(a)$. -/
theorem axisCompLamDel_mem {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) : axisCompLamDel F a lam del x ∈ eigenspace₂ F a lam del := by
  have ha1_l : a * axisCompOneOne F a lam x = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha.left x
    rw [← ha.left.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  have ha1_r : axisCompOneOne F a lam x * a = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha.left x
    rw [← ha.right.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  have hlam_eq : axisCompLamDel F a lam del x = del⁻¹ • (axisLeftCompLam F a lam x * a) := by
    dsimp only [axisCompLamDel, axisLeftCompLam]
    rw [smul_mul_assoc, sub_mul, ha1_r, smul_smul, mul_inv_rev, mul_comm del⁻¹ lam⁻¹]
  have hdel_eq : axisCompLamDel F a lam del x = lam⁻¹ • (a * axisRightCompDel F a lam del x) := by
    dsimp only [axisCompLamDel, axisRightCompDel]
    have hcomm_x : (a * x) * a = a * (x * a) := by
      have hc := (LinearMap.congr_fun ha.commute_mul x).symm
      simpa only [mul_apply_eq_comp, leftMul, rightMul,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hc
    rw [mul_smul_comm, mul_sub, ha1_l, hcomm_x, smul_smul, mul_inv_rev, mul_comm del⁻¹ lam⁻¹]
  rw [mem_eigenspace₂_iff]
  refine ⟨?_, ?_⟩
  · rw [hdel_eq, mul_smul_comm]
    have hcomm_r : a * (a * axisRightCompDel F a lam del x) =
        lam • (a * axisRightCompDel F a lam del x) := by
      have h0 := LinearMap.congr_fun ha.left.poly_annihilates (axisRightCompDel F a lam del x)
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, LinearMap.zero_apply, leftMul, LinearMap.mulLeft_apply,
        mul_sub] at h0
      have ha_mem : a ∈ rightZeroOneSubspace F a :=
        Submodule.mem_sup_left (by rw [ha.right.primitive]; exact Submodule.subset_span rfl)
      have h_in_del : a * (a * axisRightCompDel F a lam del x) -
          lam • (a * axisRightCompDel F a lam del x) ∈ rightEigenspace F a del :=
        Submodule.sub_mem _
          (ha.right.zeroOne_mul_eigenspace ha_mem
            (ha.right.zeroOne_mul_eigenspace ha_mem (axisRightCompDel_mem ha x)))
          (Submodule.smul_mem _ _
            (ha.right.zeroOne_mul_eigenspace ha_mem (axisRightCompDel_mem ha x)))
      set w := a * (a * axisRightCompDel F a lam del x) - lam • (a * axisRightCompDel F a lam del x)
      have hw_l1 : w ∈ leftEigenspace F a 1 := by
        rw [Module.End.mem_eigenspace_iff, one_smul]
        have hsub : a * w - w = 0 := by
          dsimp only [w]
          rw [mul_sub, mul_smul_comm]
          exact h0
        exact sub_eq_zero.mp hsub
      rw [ha.left.primitive, Submodule.mem_span_singleton] at hw_l1
      obtain ⟨c, hc⟩ := hw_l1
      have h_r1 : (c • a) * a = c • a := by rw [smul_mul_assoc, ha.left.idempotent]
      have h_rdel : (c • a) * a = del • (c • a) := by
        rw [hc]; exact (Module.End.mem_eigenspace_iff).mp h_in_del
      have h1del : (1 - del) • (c • a) = 0 := by
        calc
          (1 - del) • (c • a) = (c • a) * a - del • (c • a) := by rw [h_r1]; module
          _ = 0 := sub_eq_zero.mpr h_rdel
      have hc0 := (smul_eq_zero.mp h1del).resolve_left (sub_ne_zero.mpr ha.right.ne_one.symm)
      rw [hc] at hc0
      exact sub_eq_zero.mp hc0
    rw [hcomm_r, smul_comm]
  · rw [hlam_eq, smul_mul_assoc]
    have hpoly := LinearMap.congr_fun ha.right.poly_annihilates (axisLeftCompLam F a lam x)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.zero_apply, rightMul, LinearMap.mulRight_apply,
      sub_mul, smul_mul_assoc] at hpoly
    have ha_mem : a ∈ leftZeroOneSubspace F a :=
      Submodule.mem_sup_left (by rw [ha.left.primitive]; exact Submodule.subset_span rfl)
    have h_in_lam : (axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a) ∈
        leftEigenspace F a lam :=
      Submodule.sub_mem _
        (ha.left.eigenspace_mul_zeroOne
          (ha.left.eigenspace_mul_zeroOne (axisLeftCompLam_mem ha.left x) ha_mem) ha_mem)
        (Submodule.smul_mem _ _
          (ha.left.eigenspace_mul_zeroOne (axisLeftCompLam_mem ha.left x) ha_mem))
    set w := (axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a)
    have hw_r1 : w ∈ rightEigenspace F a 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      have hsub : w * a - w = 0 := by
        dsimp only [w]
        calc
          ((axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a)) * a -
              ((axisLeftCompLam F a lam x * a) * a - del • (axisLeftCompLam F a lam x * a))
              = (((axisLeftCompLam F a lam x * a) * a) * a - (axisLeftCompLam F a lam x * a) * a) -
                  del • ((axisLeftCompLam F a lam x * a) * a - axisLeftCompLam F a lam x * a) := by
                rw [sub_mul, smul_mul_assoc]; module
          _ = 0 := hpoly
      exact sub_eq_zero.mp hsub
    rw [ha.right.primitive, Submodule.mem_span_singleton] at hw_r1
    obtain ⟨c, hc⟩ := hw_r1
    have h_l1 : a * (c • a) = c • a := by rw [mul_smul_comm, ha.left.idempotent]
    have h_llam : a * (c • a) = lam • (c • a) := by
      rw [hc]; exact (Module.End.mem_eigenspace_iff).mp h_in_lam
    have h1lam : (1 - lam) • (c • a) = 0 := by
      calc
        (1 - lam) • (c • a) = a * (c • a) - lam • (c • a) := by rw [h_l1]; module
        _ = 0 := sub_eq_zero.mpr h_llam
    have hc0 := (smul_eq_zero.mp h1lam).resolve_left (sub_ne_zero.mpr ha.left.ne_one.symm)
    rw [hc] at hc0
    rw [sub_eq_zero.mp hc0, smul_comm]

/-- `axisCompLamZero F a lam del x` belongs to $A_{\lambda, 0}(a)$. -/
theorem axisCompLamZero_mem {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) : axisCompLamZero F a lam del x ∈ eigenspace₂ F a lam 0 := by
  rw [mem_eigenspace₂_iff]
  have h1 : a * axisLeftCompLam F a lam x = lam • axisLeftCompLam F a lam x :=
    (Module.End.mem_eigenspace_iff).mp (axisLeftCompLam_mem ha.left x)
  obtain ⟨h2l, h2r⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha x)
  have ha1_r : axisCompOneOne F a lam x * a = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha.left x
    rw [← ha.right.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  have hL_mul_a : axisLeftCompLam F a lam x * a = del • axisCompLamDel F a lam del x := by
    have hlam_eq : axisCompLamDel F a lam del x = del⁻¹ • (axisLeftCompLam F a lam x * a) := by
      dsimp only [axisCompLamDel, axisLeftCompLam]
      rw [smul_mul_assoc, sub_mul, ha1_r, smul_smul, mul_inv_rev, mul_comm del⁻¹ lam⁻¹]
    rw [hlam_eq, smul_smul, mul_inv_cancel₀ ha.right.ne_zero, one_smul]
  refine ⟨?_, ?_⟩
  · dsimp only [axisCompLamZero]
    rw [mul_sub, h1, h2l, smul_sub]
  · dsimp only [axisCompLamZero]
    rw [sub_mul, hL_mul_a, h2r, sub_self, zero_smul]

/-- `axisCompZeroDel F a lam del x` belongs to $A_{0, \delta}(a)$. -/
theorem axisCompZeroDel_mem {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) : axisCompZeroDel F a lam del x ∈ eigenspace₂ F a 0 del := by
  rw [mem_eigenspace₂_iff]
  have h1 : axisRightCompDel F a lam del x * a = del • axisRightCompDel F a lam del x :=
    (Module.End.mem_eigenspace_iff).mp (axisRightCompDel_mem ha x)
  obtain ⟨h2l, h2r⟩ := mem_eigenspace₂_iff.mp (axisCompLamDel_mem ha x)
  have ha1_l : a * axisCompOneOne F a lam x = axisCompOneOne F a lam x := by
    have hmem := axisCompOneOne_mem_span ha.left x
    rw [← ha.left.primitive, Module.End.mem_eigenspace_iff, one_smul] at hmem
    exact hmem
  have ha_mul_R : a * axisRightCompDel F a lam del x = lam • axisCompLamDel F a lam del x := by
    have hdel_eq : axisCompLamDel F a lam del x = lam⁻¹ • (a * axisRightCompDel F a lam del x) := by
      dsimp only [axisCompLamDel, axisRightCompDel]
      have hcomm_x : (a * x) * a = a * (x * a) := by
        have hc := (LinearMap.congr_fun ha.commute_mul x).symm
        simpa only [mul_apply_eq_comp, leftMul, rightMul,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hc
      rw [mul_smul_comm, mul_sub, ha1_l, hcomm_x, smul_smul, mul_inv_rev, mul_comm del⁻¹ lam⁻¹]
    rw [hdel_eq, smul_smul, mul_inv_cancel₀ ha.left.ne_zero, one_smul]
  refine ⟨?_, ?_⟩
  · dsimp only [axisCompZeroDel]
    rw [mul_sub, ha_mul_R, h2l, sub_self, zero_smul]
  · dsimp only [axisCompZeroDel]
    rw [sub_mul, h1, h2r, smul_sub]

/-- `axisCompZeroZero F a lam del x` belongs to $A_{0, 0}(a)$. -/
theorem axisCompZeroZero_mem {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    (x : A) : axisCompZeroZero F a lam del x ∈ eigenspace₂ F a 0 0 := by
  have h_eq : axisCompZeroZero F a lam del x =
      axisLeftCompZero F a lam x - axisCompZeroDel F a lam del x := by
    dsimp only [axisCompZeroZero, axisLeftCompZero, axisCompLamZero]
    abel
  have h_eq_r : axisCompZeroZero F a lam del x =
      axisRightCompZero F a lam del x - axisCompLamZero F a lam del x := by
    dsimp only [axisCompZeroZero, axisRightCompZero, axisCompZeroDel]
    abel
  have h1 : a * axisLeftCompZero F a lam x = (0 : F) • axisLeftCompZero F a lam x :=
    (Module.End.mem_eigenspace_iff).mp (axisLeftCompZero_mem ha.left x)
  have h2 : axisRightCompZero F a lam del x * a = (0 : F) • axisRightCompZero F a lam del x :=
    (Module.End.mem_eigenspace_iff).mp (axisRightCompZero_mem ha x)
  rw [mem_eigenspace₂_iff]
  refine ⟨?_, ?_⟩
  · rw [h_eq, mul_sub, h1, (mem_eigenspace₂_iff.mp (axisCompZeroDel_mem ha x)).1]
    module
  · rw [h_eq_r, sub_mul, h2, (mem_eigenspace₂_iff.mp (axisCompLamZero_mem ha x)).2]
    module

/-- Equation (1.2): two-sided five-part decomposition
$x = \alpha_x a + x_{0,0} + x_{0,\delta} + x_{\lambda,0} + x_{\lambda,\delta}$ for a primitive
axis `a` of type `(λ, δ)`. -/
theorem eq_axis_decomp {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del) (x : A) :
    x = axisCoeff F a lam x • a + axisCompZeroZero F a lam del x + axisCompZeroDel F a lam del x +
      axisCompLamZero F a lam del x + axisCompLamDel F a lam del x := by
  rw [axisCoeff_smul ha.left x]
  dsimp only [axisCompZeroZero]
  abel

/-- Uniqueness of the two-sided five-part decomposition
$x = c \cdot a + u_{0,0} + u_{0,\delta} + u_{\lambda,0} + u_{\lambda,\delta}$. -/
theorem axis_decomp_unique {a x : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del)
    {c : F} {u00 u0d uL0 uLd : A}
    (hu00 : u00 ∈ eigenspace₂ F a 0 0) (hu0d : u0d ∈ eigenspace₂ F a 0 del)
    (huL0 : uL0 ∈ eigenspace₂ F a lam 0) (huLd : uLd ∈ eigenspace₂ F a lam del)
    (hx : x = c • a + u00 + u0d + uL0 + uLd) :
    c • a = axisCoeff F a lam x • a ∧
    u00 = axisCompZeroZero F a lam del x ∧
    u0d = axisCompZeroDel F a lam del x ∧
    uL0 = axisCompLamZero F a lam del x ∧
    uLd = axisCompLamDel F a lam del x := by
  rw [axisCoeff_smul ha.left x]
  have h1 := mem_eigenspace₂_iff.mp hu00
  have h2 := mem_eigenspace₂_iff.mp hu0d
  have h3 := mem_eigenspace₂_iff.mp huL0
  have h4 := mem_eigenspace₂_iff.mp huLd
  have hax : a * x = c • a + lam • (uL0 + uLd) := by
    rw [hx, mul_add, mul_add, mul_add, mul_add, mul_smul_comm, ha.left.idempotent,
      h1.1, h2.1, h3.1, h4.1]
    module
  have haax : a * (a * x) = c • a + (lam * lam) • (uL0 + uLd) := by
    rw [hax, mul_add, mul_smul_comm, ha.left.idempotent, mul_smul_comm, mul_add, h3.1, h4.1]
    module
  have hc : axisCompOneOne F a lam x = c • a := by
    dsimp only [axisCompOneOne]
    rw [haax, hax]
    have hdiff : (c • a + (lam * lam) • (uL0 + uLd)) - lam • (c • a + lam • (uL0 + uLd)) =
        (1 - lam) • (c • a) := by
      module
    rw [hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha.left.ne_one.symm), one_smul]
  have haxa : (a * x) * a = c • a + (lam * del) • uLd := by
    rw [hax, add_mul, smul_mul_assoc, ha.left.idempotent, smul_mul_assoc, add_mul, h3.2, h4.2]
    module
  have hLd : axisCompLamDel F a lam del x = uLd := by
    dsimp only [axisCompLamDel]
    rw [haxa, hc, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero ha.left.ne_zero ha.right.ne_zero), one_smul]
  have hL : axisLeftCompLam F a lam x = uL0 + uLd := by
    dsimp only [axisLeftCompLam]
    rw [hax, hc, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.left.ne_zero, one_smul]
  have hL0 : axisCompLamZero F a lam del x = uL0 := by
    dsimp only [axisCompLamZero]
    rw [hL, hLd, add_sub_cancel_right]
  have hxa : x * a = c • a + del • (u0d + uLd) := by
    rw [hx, add_mul, add_mul, add_mul, add_mul, smul_mul_assoc, ha.left.idempotent,
      h1.2, h2.2, h3.2, h4.2]
    module
  have hrdel : axisRightCompDel F a lam del x = u0d + uLd := by
    dsimp only [axisRightCompDel]
    rw [hxa, hc, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.right.ne_zero, one_smul]
  have h0d : axisCompZeroDel F a lam del x = u0d := by
    dsimp only [axisCompZeroDel]
    rw [hrdel, hLd, add_sub_cancel_right]
  have h00 : axisCompZeroZero F a lam del x = u00 := by
    dsimp only [axisCompZeroZero]
    rw [hc, h0d, hL0, hLd, hx]
    abel
  exact ⟨hc.symm, h00.symm, h0d.symm, hL0.symm, hLd.symm⟩

/-- For an axis of Jordan type `(λ, δ)`, every $x \in A$ decomposes as
$x = \alpha_x a + x_{0,0} + x_{\lambda,\delta}$. -/
theorem eq_jordan_axis_decomp {a : A} {lam del : F} (ha : IsJordanTypeAxis F a lam del) (x : A) :
    x = axisCoeff F a lam x • a + axisCompZeroZero F a lam del x +
      axisCompLamDel F a lam del x := by
  have h0d : axisCompZeroDel F a lam del x = 0 := by
    have hm := axisCompZeroDel_mem ha.toIsPrimitiveAxisOfType x
    rwa [ha.eigenspace_zero_del_eq_bot, Submodule.mem_bot] at hm
  have hL0 : axisCompLamZero F a lam del x = 0 := by
    have hm := axisCompLamZero_mem ha.toIsPrimitiveAxisOfType x
    rwa [ha.eigenspace_lam_zero_eq_bot, Submodule.mem_bot] at hm
  calc
    x = axisCoeff F a lam x • a + axisCompZeroZero F a lam del x + axisCompZeroDel F a lam del x +
          axisCompLamZero F a lam del x + axisCompLamDel F a lam del x :=
        eq_axis_decomp ha.toIsPrimitiveAxisOfType x
    _ = axisCoeff F a lam x • a + axisCompZeroZero F a lam del x +
          axisCompLamDel F a lam del x := by
        rw [h0d, hL0]; abel

end ExplicitProjectors

section Proposition21

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A]

/-- The $L_a$-orbit subspace $V_a(y) = \sum_{i=0}^{m-1} F L_a^i y$ of length $m$. -/
def leftOrbitSubspace (a : A) (m : ℕ) (y : A) : Submodule F A :=
  ⨆ i : Fin m, Submodule.span F {((leftMul F a) ^ (i : ℕ)) y}

variable {F}

/-- **Proposition 2.1**: If $y = \sum_{j=1}^m y_j$ is a sum of $L_a$-eigenvectors
$y_j \in A_{\mu_j}(L_a)$ with pairwise distinct eigenvalues $\mu_1, \dots, \mu_m \in F$, then
$V_a(y) = \sum_{i=0}^{m-1} F L_a^i y$ equals $\bigsqcup_{j=1}^m F y_j$. -/
theorem leftOrbitSubspace_eq_iSup {a y : A} {m : ℕ} {μ : Fin m → F} {v : Fin m → A}
    (hμ : Function.Injective μ)
    (hv : ∀ j, v j ∈ leftEigenspace F a (μ j))
    (hy : y = ∑ j : Fin m, v j) :
    leftOrbitSubspace F a m y = ⨆ j : Fin m, Submodule.span F {v j} := by
  have hpow : ∀ (k : ℕ) (j : Fin m), ((leftMul F a) ^ k) (v j) = μ j ^ k • v j := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      have hj := (Module.End.mem_eigenspace_iff).mp (hv j)
      rw [hj, smul_smul, pow_succ]
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    rw [Submodule.span_singleton_le_iff_mem, hy, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [hpow (i : ℕ) j]
    exact Submodule.mem_iSup_of_mem j
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · refine iSup_le fun j ↦ ?_
    rw [Submodule.span_singleton_le_iff_mem]
    let V : Matrix (Fin m) (Fin m) F := (Matrix.vandermonde μ).transpose
    have hV_unit : IsUnit V.det := by
      dsimp only [V]
      rw [Matrix.det_transpose]
      exact Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hμ)
    have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV_unit
    have hvj : v j = ∑ i : Fin m, (V⁻¹ j i) • (((leftMul F a) ^ (i : ℕ)) y) := by
      have hexp : ∑ i : Fin m, (V⁻¹ j i) • (((leftMul F a) ^ (i : ℕ)) y) =
          ∑ k : Fin m, (∑ i : Fin m, V⁻¹ j i * V i k) • v k := by
        simp_rw [hy, map_sum, hpow, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_smul]
        refine congrArg (· • v k) (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp [V, Matrix.vandermonde_apply]
      rw [hexp]
      have hdelta : ∀ k : Fin m, (∑ i : Fin m, V⁻¹ j i * V i k) = if j = k then 1 else 0 := by
        intro k
        have h := congrFun (congrFun hV_inv j) k
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp_rw [hdelta, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hvj]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

end Proposition21

end Papers.arxiv_2109_00941

end
