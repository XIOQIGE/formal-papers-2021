module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongfang Zhang and Changjing Li, "Nonlinear mixed Jordan triple *-derivations on *-algebras",
arXiv:2112.04103, https://arxiv.org/abs/2112.04103. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic

/-!
# Nonlinear Mixed Jordan Triple $*$-Derivations: Definitions and Basic Properties

This module formalizes the binary products, derivation predicates, Peirce decomposition
identities, inner $*$-derivation constructors, and concrete $2 \times 2$ complex matrix witnesses
underlying the characterization of nonlinear mixed Jordan triple $*$-derivations on unital
$*$-algebras.

For elements $a, b$ of a $*$-algebra, the skew Lie product is $[a, b]_* = a b - b a^*$ and the
Jordan $*$-product is $a \bullet b = a b + b a^*$. A (not necessarily linear or additive) map
$\Phi : A \to A$ is a nonlinear mixed Jordan triple $*$-derivation if
$$\Phi([a \bullet b, c]_*) =
  [\Phi(a) \bullet b, c]_* + [a \bullet \Phi(b), c]_* + [a \bullet b, \Phi(c)]_*$$
for all $a, b, c \in A$.

## Main declarations

* `StarAlgebra.skewLieProd`: the skew Lie product $[a, b]_* = a b - b a^*$.
* `StarAlgebra.jordanStarProd`: the Jordan $*$-product $a \bullet b = a b + b a^*$.
* `StarAlgebra.IsAdditiveDerivation`: predicate for additive derivations on a ring.
* `StarAlgebra.IsAdditiveStarDerivation`: predicate for additive $*$-derivations on a $*$-ring.
* `StarAlgebra.IsLinearStarDerivation`: predicate for $R$-linear $*$-derivations on a $*$-ring.
* `StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation`: predicate for nonlinear mixed Jordan
  triple $*$-derivations on a $*$-ring.
* `StarAlgebra.IsAdditiveStarDerivation.isNonlinearMixedJordanTripleStarDerivation`: every
  additive $*$-derivation is a nonlinear mixed Jordan triple $*$-derivation.
* `StarAlgebra.innerDerivation_isAdditiveDerivation`,
  `StarAlgebra.innerDerivation_isAdditiveStarDerivation`,
  `StarAlgebra.innerDerivation_isLinearStarDerivation`: inner derivation constructors for
  $a \mapsto a t - t a$ with $t + t^* = 0$.
* `StarAlgebra.peirce_decomp`, `StarAlgebra.eq_zero_of_peirce_eq_zero`: two-sided Peirce
  decomposition and vanishing criterion with respect to $p$ and $1 - p$.
* `StarAlgebra.isStarProjection_diagonal_one_zero`,
  `StarAlgebra.eq_zero_of_mul_diagonal_one_zero_eq_zero`,
  `StarAlgebra.eq_zero_of_mul_one_sub_diagonal_one_zero_eq_zero`,
  `StarAlgebra.isLinearStarDerivation_inner_diagI`,
  `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_inner_diagI`,
  `StarAlgebra.not_isNonlinearMixedJordanTripleStarDerivation_id`: concrete non-vacuity and
  sharpness witnesses on $M_2(\mathbb{C})$.

## Source correspondence

* `main.tex`, Section 1 (lines 62--96): definitions of the skew
  Lie product $[A, B]_*$, the Jordan $*$-product $A \bullet B$, additive derivations, additive
  $*$-derivations, and nonlinear mixed Jordan triple $*$-derivations.
* `main.tex`, Section 2 (lines 108--127): sufficiency direction of
  the main equivalence, Peirce decomposition $A = \sum_{j,k=1}^2 P_j A P_k$, and $\Phi(0) = 0$.
* `main.tex`, Section 3 (lines 470--490): linear $*$-derivations
  and inner $*$-derivations $A \mapsto A T - T A$ with $T + T^* = 0$.

## Formalization Notes

None.
-/

@[expose] public section

namespace StarAlgebra

/-! ### Skew Lie product and Jordan $*$-product -/

section RawProducts

variable {A : Type*}

/-- The skew Lie product $[a, b]_* = a b - b a^*$ on a type equipped with multiplication,
subtraction, and a star operation. -/
def skewLieProd [Mul A] [Sub A] [Star A] (a b : A) : A :=
  a * b - b * star a

/-- Definitional unfolding of `StarAlgebra.skewLieProd`. -/
lemma skewLieProd_def [Mul A] [Sub A] [Star A] (a b : A) :
    skewLieProd a b = a * b - b * star a :=
  rfl

@[grind =]
lemma skewLieProd_apply [Mul A] [Sub A] [Star A] (a b : A) :
    skewLieProd a b = a * b - b * star a :=
  rfl

/-- The Jordan $*$-product $a \bullet b = a b + b a^*$ on a type equipped with multiplication,
addition, and a star operation. -/
def jordanStarProd [Mul A] [Add A] [Star A] (a b : A) : A :=
  a * b + b * star a

/-- Definitional unfolding of `StarAlgebra.jordanStarProd`. -/
lemma jordanStarProd_def [Mul A] [Add A] [Star A] (a b : A) :
    jordanStarProd a b = a * b + b * star a :=
  rfl

@[grind =]
lemma jordanStarProd_apply [Mul A] [Add A] [Star A] (a b : A) :
    jordanStarProd a b = a * b + b * star a :=
  rfl

end RawProducts

section NonUnitalAlgebraic

variable {A : Type*}

@[simp, grind =]
lemma jordanStarProd_zero_left [NonUnitalNonAssocSemiring A] [StarAddMonoid A] (b : A) :
    jordanStarProd 0 b = 0 := by
  simp [jordanStarProd_def]

@[simp, grind =]
lemma jordanStarProd_zero_right [NonUnitalNonAssocSemiring A] [Star A] (a : A) :
    jordanStarProd a 0 = 0 := by
  simp [jordanStarProd_def]

@[grind =]
lemma jordanStarProd_add_left [NonUnitalNonAssocSemiring A] [StarAddMonoid A] (a b c : A) :
    jordanStarProd (a + b) c = jordanStarProd a c + jordanStarProd b c := by
  simp only [jordanStarProd_def, add_mul, star_add, mul_add]
  abel

@[grind =]
lemma jordanStarProd_add_right [NonUnitalNonAssocSemiring A] [Star A] (a b c : A) :
    jordanStarProd a (b + c) = jordanStarProd a b + jordanStarProd a c := by
  simp only [jordanStarProd_def, mul_add, add_mul]
  abel

@[simp, grind =]
lemma skewLieProd_zero_left [NonUnitalNonAssocRing A] [StarAddMonoid A] (b : A) :
    skewLieProd 0 b = 0 := by
  simp [skewLieProd_def]

@[simp, grind =]
lemma skewLieProd_zero_right [NonUnitalNonAssocRing A] [Star A] (a : A) :
    skewLieProd a 0 = 0 := by
  simp [skewLieProd_def]

@[grind =]
lemma skewLieProd_add_left [NonUnitalNonAssocRing A] [StarAddMonoid A] (a b c : A) :
    skewLieProd (a + b) c = skewLieProd a c + skewLieProd b c := by
  simp only [skewLieProd_def, add_mul, star_add, mul_add]
  abel

@[grind =]
lemma skewLieProd_add_right [NonUnitalNonAssocRing A] [Star A] (a b c : A) :
    skewLieProd a (b + c) = skewLieProd a b + skewLieProd a c := by
  simp only [skewLieProd_def, mul_add, add_mul]
  abel

@[grind =]
lemma skewLieProd_sub_left [NonUnitalNonAssocRing A] [StarAddMonoid A] (a b c : A) :
    skewLieProd (a - b) c = skewLieProd a c - skewLieProd b c := by
  simp only [skewLieProd_def, sub_mul, star_sub, mul_sub]
  abel

@[grind =]
lemma skewLieProd_sub_right [NonUnitalNonAssocRing A] [Star A] (a b c : A) :
    skewLieProd a (b - c) = skewLieProd a b - skewLieProd a c := by
  simp only [skewLieProd_def, mul_sub, sub_mul]
  abel

@[simp, grind =]
lemma skewLieProd_neg_left [NonUnitalNonAssocRing A] [StarAddMonoid A] (a b : A) :
    skewLieProd (-a) b = -skewLieProd a b := by
  simp only [skewLieProd_def, neg_mul, star_neg, mul_neg]
  abel

@[simp, grind =]
lemma skewLieProd_neg_right [NonUnitalNonAssocRing A] [Star A] (a b : A) :
    skewLieProd a (-b) = -skewLieProd a b := by
  simp only [skewLieProd_def, mul_neg, neg_mul]
  abel

@[grind =]
lemma jordanStarProd_sub_left [NonUnitalNonAssocRing A] [StarAddMonoid A] (a b c : A) :
    jordanStarProd (a - b) c = jordanStarProd a c - jordanStarProd b c := by
  simp only [jordanStarProd_def, sub_mul, star_sub, mul_sub]
  abel

@[grind =]
lemma jordanStarProd_sub_right [NonUnitalNonAssocRing A] [Star A] (a b c : A) :
    jordanStarProd a (b - c) = jordanStarProd a b - jordanStarProd a c := by
  simp only [jordanStarProd_def, mul_sub, sub_mul]
  abel

@[simp, grind =]
lemma jordanStarProd_neg_left [NonUnitalNonAssocRing A] [StarAddMonoid A] (a b : A) :
    jordanStarProd (-a) b = -jordanStarProd a b := by
  simp only [jordanStarProd_def, neg_mul, star_neg, mul_neg]
  abel

@[simp, grind =]
lemma jordanStarProd_neg_right [NonUnitalNonAssocRing A] [Star A] (a b : A) :
    jordanStarProd a (-b) = -jordanStarProd a b := by
  simp only [jordanStarProd_def, mul_neg, neg_mul]
  abel

/-- Adjoint identity $(a \bullet b)^* = a \bullet b^*$ in a non-unital $*$-semiring. -/
lemma star_jordanStarProd [NonUnitalNonAssocSemiring A] [StarRing A] (a b : A) :
    star (jordanStarProd a b) = jordanStarProd a (star b) := by
  simp [jordanStarProd_def, add_comm]

/-- Adjoint identity $[a, b]_*^* = -[a, b^*]_*$ on a non-unital non-associative $*$-ring. -/
lemma star_skewLieProd [NonUnitalNonAssocRing A] [StarRing A] (a b : A) :
    star (skewLieProd a b) = -skewLieProd a (star b) := by
  simp only [skewLieProd_def, star_sub, star_mul, star_star]
  abel

lemma jordanStarProd_nsmul_left [NonUnitalNonAssocSemiring A] [StarAddMonoid A]
    (n : ℕ) (a b : A) : jordanStarProd (n • a) b = n • jordanStarProd a b := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, jordanStarProd_add_left, ih, succ_nsmul]

lemma jordanStarProd_nsmul_right [NonUnitalNonAssocSemiring A] [Star A]
    (n : ℕ) (a b : A) : jordanStarProd a (n • b) = n • jordanStarProd a b := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, jordanStarProd_add_right, ih, succ_nsmul]

lemma skewLieProd_nsmul_left [NonUnitalNonAssocRing A] [StarAddMonoid A]
    (n : ℕ) (a b : A) : skewLieProd (n • a) b = n • skewLieProd a b := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, skewLieProd_add_left, ih, succ_nsmul]

lemma skewLieProd_nsmul_right [NonUnitalNonAssocRing A] [Star A]
    (n : ℕ) (a b : A) : skewLieProd a (n • b) = n • skewLieProd a b := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, skewLieProd_add_right, ih, succ_nsmul]

lemma jordanStarProd_zsmul_left [NonUnitalNonAssocRing A] [StarAddMonoid A]
    (n : ℤ) (a b : A) : jordanStarProd (n • a) b = n • jordanStarProd a b := by
  cases n with
  | ofNat k => simp [jordanStarProd_nsmul_left]
  | negSucc k => simp [jordanStarProd_nsmul_left]

lemma jordanStarProd_zsmul_right [NonUnitalNonAssocRing A] [Star A]
    (n : ℤ) (a b : A) : jordanStarProd a (n • b) = n • jordanStarProd a b := by
  cases n with
  | ofNat k => simp [jordanStarProd_nsmul_right]
  | negSucc k => simp [jordanStarProd_nsmul_right]

lemma skewLieProd_zsmul_left [NonUnitalNonAssocRing A] [StarAddMonoid A]
    (n : ℤ) (a b : A) : skewLieProd (n • a) b = n • skewLieProd a b := by
  cases n with
  | ofNat k => simp [skewLieProd_nsmul_left]
  | negSucc k => simp [skewLieProd_nsmul_left]

lemma skewLieProd_zsmul_right [NonUnitalNonAssocRing A] [Star A]
    (n : ℤ) (a b : A) : skewLieProd a (n • b) = n • skewLieProd a b := by
  cases n with
  | ofNat k => simp [skewLieProd_nsmul_right]
  | negSucc k => simp [skewLieProd_nsmul_right]

end NonUnitalAlgebraic

section UnitalAndScalarAlgebraic

variable {A : Type*}

@[simp, grind =]
lemma skewLieProd_one_left [NonAssocRing A] [StarRing A] (b : A) :
    skewLieProd 1 b = 0 := by
  simp [skewLieProd_def]

@[grind =]
lemma skewLieProd_one_right [NonAssocRing A] [Star A] (a : A) :
    skewLieProd a 1 = a - star a := by
  simp [skewLieProd_def]

@[grind =]
lemma jordanStarProd_one_left [NonAssocSemiring A] [StarRing A] (b : A) :
    jordanStarProd 1 b = b + b := by
  simp [jordanStarProd_def]

/-- In a $*$-semiring, the Jordan $*$-product $1 \bullet b$ equals $2 b$. -/
lemma jordanStarProd_one_left_eq_two_mul [Semiring A] [StarRing A] (b : A) :
    jordanStarProd 1 b = 2 * b := by
  rw [jordanStarProd_one_left, two_mul]

@[grind =]
lemma jordanStarProd_one_right [NonAssocSemiring A] [Star A] (a : A) :
    jordanStarProd a 1 = a + star a := by
  simp [jordanStarProd_def]

lemma skewLieProd_two_mul_left [Ring A] [StarAddMonoid A] (a b : A) :
    skewLieProd (2 * a) b = 2 * skewLieProd a b := by
  rw [two_mul, skewLieProd_add_left, two_mul]

lemma skewLieProd_two_mul_right [Ring A] [Star A] (a b : A) :
    skewLieProd a (2 * b) = 2 * skewLieProd a b := by
  rw [two_mul, skewLieProd_add_right, two_mul]

lemma jordanStarProd_two_mul_left [Semiring A] [StarAddMonoid A] (a b : A) :
    jordanStarProd (2 * a) b = 2 * jordanStarProd a b := by
  rw [two_mul, jordanStarProd_add_left, two_mul]

lemma jordanStarProd_two_mul_right [Semiring A] [Star A] (a b : A) :
    jordanStarProd a (2 * b) = 2 * jordanStarProd a b := by
  rw [two_mul, jordanStarProd_add_right, two_mul]

/-- Right scalar homogeneity of `skewLieProd` over an algebra. -/
@[grind =]
lemma skewLieProd_smul_right {R : Type*} [CommSemiring R] [Ring A] [Star A] [Algebra R A]
    (r : R) (a b : A) : skewLieProd a (r • b) = r • skewLieProd a b := by
  simp [skewLieProd_def, smul_sub]

/-- Left scalar expansion of `skewLieProd` over a $*$-algebra. -/
lemma skewLieProd_smul_left {R : Type*} [CommSemiring R] [Star R] [Ring A] [Star A]
    [Algebra R A] [StarModule R A] (r : R) (a b : A) :
    skewLieProd (r • a) b = r • (a * b) - star r • (b * star a) := by
  simp [skewLieProd_def]

/-- Left scalar homogeneity of `skewLieProd` for self-adjoint scalars. -/
lemma skewLieProd_smul_left_of_isSelfAdjoint {R : Type*} [CommSemiring R] [Star R] [Ring A]
    [Star A] [Algebra R A] [StarModule R A] {r : R} (hr : IsSelfAdjoint r) (a b : A) :
    skewLieProd (r • a) b = r • skewLieProd a b := by
  rw [skewLieProd_smul_left, hr.star_eq, ← smul_sub, skewLieProd_def]

/-- Right scalar homogeneity of `jordanStarProd` over an algebra. -/
@[grind =]
lemma jordanStarProd_smul_right {R : Type*} [CommSemiring R] [Semiring A] [Star A] [Algebra R A]
    (r : R) (a b : A) : jordanStarProd a (r • b) = r • jordanStarProd a b := by
  simp [jordanStarProd_def, smul_add]

/-- Left scalar expansion of `jordanStarProd` over a $*$-algebra. -/
lemma jordanStarProd_smul_left {R : Type*} [CommSemiring R] [Star R] [Semiring A] [Star A]
    [Algebra R A] [StarModule R A] (r : R) (a b : A) :
    jordanStarProd (r • a) b = r • (a * b) + star r • (b * star a) := by
  simp [jordanStarProd_def]

/-- Left scalar homogeneity of `jordanStarProd` for self-adjoint scalars. -/
lemma jordanStarProd_smul_left_of_isSelfAdjoint {R : Type*} [CommSemiring R] [Star R] [Semiring A]
    [Star A] [Algebra R A] [StarModule R A] {r : R} (hr : IsSelfAdjoint r) (a b : A) :
    jordanStarProd (r • a) b = r • jordanStarProd a b := by
  rw [jordanStarProd_smul_left, hr.star_eq, ← smul_add, jordanStarProd_def]

/-- On a complex $*$-algebra, multiplying the left factor of `skewLieProd` by $i$ converts the
skew Lie product into $i$ times the Jordan $*$-product: $[i a, b]_* = i (a \bullet b)$. -/
@[grind =]
lemma skewLieProd_I_smul_left [Ring A] [Star A] [Algebra ℂ A] [StarModule ℂ A] (a b : A) :
    skewLieProd (Complex.I • a) b = Complex.I • jordanStarProd a b := by
  rw [skewLieProd_smul_left, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add,
    ← smul_add, jordanStarProd_def]

/-- On a complex $*$-algebra, multiplying the left factor of `jordanStarProd` by $i$ converts the
Jordan $*$-product into $i$ times the skew Lie product: $(i a) \bullet b = i [a, b]_*$. -/
@[grind =]
lemma jordanStarProd_I_smul_left [Ring A] [Star A] [Algebra ℂ A] [StarModule ℂ A] (a b : A) :
    jordanStarProd (Complex.I • a) b = Complex.I • skewLieProd a b := by
  rw [jordanStarProd_smul_left, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg,
    ← smul_sub, skewLieProd_def]

/-- On a complex $*$-algebra, $\frac{1}{2} 1 \bullet b = b$. -/
@[simp, grind =]
lemma jordanStarProd_inv_two_smul_one_left [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (b : A) : jordanStarProd ((2 : ℂ)⁻¹ • (1 : A)) b = b := by
  have hself : IsSelfAdjoint ((2 : ℂ)⁻¹) := by
    rw [IsSelfAdjoint, Complex.star_def, map_inv₀, map_ofNat]
  rw [jordanStarProd_smul_left_of_isSelfAdjoint hself, jordanStarProd_one_left, ← two_smul ℂ b,
    smul_smul]
  norm_num

end UnitalAndScalarAlgebraic

/-! ### Derivation predicates and basic properties -/

section Derivations

/-- A map $\Phi : A \to A$ on a ring is an additive derivation if it is additive and satisfies
the Leibniz rule $\Phi(a b) = \Phi(a) b + a \Phi(b)$ for all $a, b \in A$. -/
def IsAdditiveDerivation {A : Type*} [Ring A] (Φ : A → A) : Prop :=
  (∀ a b : A, Φ (a + b) = Φ a + Φ b) ∧ ∀ a b : A, Φ (a * b) = Φ a * b + a * Φ b

/-- Definitional unfolding of `StarAlgebra.IsAdditiveDerivation`. -/
lemma isAdditiveDerivation_def {A : Type*} [Ring A] (Φ : A → A) :
    IsAdditiveDerivation Φ =
      ((∀ a b : A, Φ (a + b) = Φ a + Φ b) ∧ ∀ a b : A, Φ (a * b) = Φ a * b + a * Φ b) :=
  rfl

@[simp, grind =]
lemma isAdditiveDerivation_iff {A : Type*} [Ring A] (Φ : A → A) :
    IsAdditiveDerivation Φ ↔
      (∀ a b : A, Φ (a + b) = Φ a + Φ b) ∧ ∀ a b : A, Φ (a * b) = Φ a * b + a * Φ b :=
  Iff.rfl

/-- A map $\Phi : A \to A$ on a $*$-ring is an additive $*$-derivation if it is an additive
derivation and preserves the involution: $\Phi(a^*) = \Phi(a)^*$ for all $a \in A$. -/
def IsAdditiveStarDerivation {A : Type*} [Ring A] [StarRing A] (Φ : A → A) : Prop :=
  IsAdditiveDerivation Φ ∧ ∀ a : A, Φ (star a) = star (Φ a)

/-- Definitional unfolding of `StarAlgebra.IsAdditiveStarDerivation`. -/
lemma isAdditiveStarDerivation_def {A : Type*} [Ring A] [StarRing A] (Φ : A → A) :
    IsAdditiveStarDerivation Φ =
      (IsAdditiveDerivation Φ ∧ ∀ a : A, Φ (star a) = star (Φ a)) :=
  rfl

@[simp, grind =]
lemma isAdditiveStarDerivation_iff {A : Type*} [Ring A] [StarRing A] (Φ : A → A) :
    IsAdditiveStarDerivation Φ ↔
      IsAdditiveDerivation Φ ∧ ∀ a : A, Φ (star a) = star (Φ a) :=
  Iff.rfl

/-- Expanded characterization of `StarAlgebra.IsAdditiveStarDerivation` in terms of additivity,
the Leibniz rule, and star preservation. -/
lemma isAdditiveStarDerivation_iff' {A : Type*} [Ring A] [StarRing A] (Φ : A → A) :
    IsAdditiveStarDerivation Φ ↔
      (∀ a b : A, Φ (a + b) = Φ a + Φ b) ∧
        (∀ a b : A, Φ (a * b) = Φ a * b + a * Φ b) ∧
        ∀ a : A, Φ (star a) = star (Φ a) := by
  rw [isAdditiveStarDerivation_iff, isAdditiveDerivation_iff, and_assoc]

/-- A map $\Phi : A \to A$ on a $*$-ring equipped with an $R$-module structure is an $R$-linear
$*$-derivation if it is an additive $*$-derivation and commutes with $R$-scalar multiplication. -/
def IsLinearStarDerivation (R : Type*) {A : Type*} [Semiring R] [Ring A] [StarRing A]
    [Module R A] (Φ : A → A) : Prop :=
  IsAdditiveStarDerivation Φ ∧ ∀ (r : R) (a : A), Φ (r • a) = r • Φ a

/-- Definitional unfolding of `StarAlgebra.IsLinearStarDerivation`. -/
lemma isLinearStarDerivation_def (R : Type*) {A : Type*} [Semiring R] [Ring A] [StarRing A]
    [Module R A] (Φ : A → A) :
    IsLinearStarDerivation R Φ =
      (IsAdditiveStarDerivation Φ ∧ ∀ (r : R) (a : A), Φ (r • a) = r • Φ a) :=
  rfl

@[simp, grind =]
lemma isLinearStarDerivation_iff (R : Type*) {A : Type*} [Semiring R] [Ring A] [StarRing A]
    [Module R A] (Φ : A → A) :
    IsLinearStarDerivation R Φ ↔
      IsAdditiveStarDerivation Φ ∧ ∀ (r : R) (a : A), Φ (r • a) = r • Φ a :=
  Iff.rfl

/-- Expanded characterization of `StarAlgebra.IsLinearStarDerivation`. -/
lemma isLinearStarDerivation_iff' (R : Type*) {A : Type*} [Semiring R] [Ring A] [StarRing A]
    [Module R A] (Φ : A → A) :
    IsLinearStarDerivation R Φ ↔
      (∀ a b : A, Φ (a + b) = Φ a + Φ b) ∧
        (∀ a b : A, Φ (a * b) = Φ a * b + a * Φ b) ∧
        (∀ a : A, Φ (star a) = star (Φ a)) ∧
        ∀ (r : R) (a : A), Φ (r • a) = r • Φ a := by
  rw [isLinearStarDerivation_iff, isAdditiveStarDerivation_iff', and_assoc, and_assoc]

/-- A (not necessarily linear or additive) map $\Phi : A \to A$ on a $*$-ring is a nonlinear
mixed Jordan triple $*$-derivation if
$\Phi([a \bullet b, c]_*) =
  [\Phi(a) \bullet b, c]_* + [a \bullet \Phi(b), c]_* + [a \bullet b, \Phi(c)]_*$
for all $a, b, c \in A$. -/
def IsNonlinearMixedJordanTripleStarDerivation {A : Type*} [Ring A] [StarRing A]
    (Φ : A → A) : Prop :=
  ∀ a b c : A,
    Φ (skewLieProd (jordanStarProd a b) c) =
      skewLieProd (jordanStarProd (Φ a) b) c +
        skewLieProd (jordanStarProd a (Φ b)) c +
        skewLieProd (jordanStarProd a b) (Φ c)

/-- Definitional unfolding of `StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation`. -/
lemma isNonlinearMixedJordanTripleStarDerivation_def {A : Type*} [Ring A] [StarRing A]
    (Φ : A → A) :
    IsNonlinearMixedJordanTripleStarDerivation Φ =
      ∀ a b c : A,
        Φ (skewLieProd (jordanStarProd a b) c) =
          skewLieProd (jordanStarProd (Φ a) b) c +
            skewLieProd (jordanStarProd a (Φ b)) c +
            skewLieProd (jordanStarProd a b) (Φ c) :=
  rfl

@[simp, grind =]
lemma isNonlinearMixedJordanTripleStarDerivation_iff {A : Type*} [Ring A] [StarRing A]
    (Φ : A → A) :
    IsNonlinearMixedJordanTripleStarDerivation Φ ↔
      ∀ a b c : A,
        Φ (skewLieProd (jordanStarProd a b) c) =
          skewLieProd (jordanStarProd (Φ a) b) c +
            skewLieProd (jordanStarProd a (Φ b)) c +
            skewLieProd (jordanStarProd a b) (Φ c) :=
  Iff.rfl

namespace IsAdditiveDerivation

variable {A : Type*} [Ring A] {Φ Ψ : A → A}

lemma map_add (h : IsAdditiveDerivation Φ) (a b : A) : Φ (a + b) = Φ a + Φ b :=
  h.1 a b

lemma map_mul (h : IsAdditiveDerivation Φ) (a b : A) : Φ (a * b) = Φ a * b + a * Φ b :=
  h.2 a b

lemma map_zero (h : IsAdditiveDerivation Φ) : Φ 0 = 0 := by
  have h0 : Φ 0 + Φ 0 = Φ 0 + 0 := by
    rw [← h.map_add, add_zero, add_zero]
  exact add_left_cancel h0

/-- Bundle an additive derivation as an `AddMonoidHom`. -/
def toAddMonoidHom (h : IsAdditiveDerivation Φ) : A →+ A where
  toFun := Φ
  map_zero' := h.map_zero
  map_add' := h.map_add

@[simp, grind =]
lemma toAddMonoidHom_apply (h : IsAdditiveDerivation Φ) (a : A) :
    h.toAddMonoidHom a = Φ a :=
  rfl

lemma map_neg (h : IsAdditiveDerivation Φ) (a : A) : Φ (-a) = -Φ a :=
  h.toAddMonoidHom.map_neg a

lemma map_sub (h : IsAdditiveDerivation Φ) (a b : A) : Φ (a - b) = Φ a - Φ b :=
  h.toAddMonoidHom.map_sub a b

lemma map_nsmul (h : IsAdditiveDerivation Φ) (n : ℕ) (a : A) : Φ (n • a) = n • Φ a :=
  h.toAddMonoidHom.map_nsmul n a

lemma map_zsmul (h : IsAdditiveDerivation Φ) (n : ℤ) (a : A) : Φ (n • a) = n • Φ a :=
  h.toAddMonoidHom.map_zsmul n a

/-- Every additive derivation on a unital ring vanishes at $1$. -/
lemma map_one (h : IsAdditiveDerivation Φ) : Φ 1 = 0 := by
  have h1 : Φ 1 + Φ 1 = Φ 1 + 0 := by
    simpa using (h.map_mul 1 1).symm
  exact add_left_cancel h1

/-- The sum of two additive derivations is an additive derivation. -/
lemma add (hΦ : IsAdditiveDerivation Φ) (hΨ : IsAdditiveDerivation Ψ) :
    IsAdditiveDerivation (fun a ↦ Φ a + Ψ a) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · dsimp only
    rw [hΦ.map_add, hΨ.map_add]
    abel
  · dsimp only
    rw [hΦ.map_mul, hΨ.map_mul, add_mul, mul_add]
    abel

/-- The negation of an additive derivation is an additive derivation. -/
lemma neg (hΦ : IsAdditiveDerivation Φ) : IsAdditiveDerivation (fun a ↦ -Φ a) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · dsimp only
    rw [hΦ.map_add]
    abel
  · dsimp only
    rw [hΦ.map_mul, neg_mul, mul_neg]
    abel

/-- The difference of two additive derivations is an additive derivation. -/
lemma sub (hΦ : IsAdditiveDerivation Φ) (hΨ : IsAdditiveDerivation Ψ) :
    IsAdditiveDerivation (fun a ↦ Φ a - Ψ a) := by
  simpa [sub_eq_add_neg] using hΦ.add hΨ.neg

end IsAdditiveDerivation

namespace IsAdditiveStarDerivation

variable {A : Type*} [Ring A] [StarRing A] {Φ Ψ : A → A}

lemma isAdditiveDerivation (h : IsAdditiveStarDerivation Φ) : IsAdditiveDerivation Φ :=
  h.1

lemma map_star (h : IsAdditiveStarDerivation Φ) (a : A) : Φ (star a) = star (Φ a) :=
  h.2 a

lemma map_add (h : IsAdditiveStarDerivation Φ) (a b : A) : Φ (a + b) = Φ a + Φ b :=
  h.isAdditiveDerivation.map_add a b

lemma map_mul (h : IsAdditiveStarDerivation Φ) (a b : A) : Φ (a * b) = Φ a * b + a * Φ b :=
  h.isAdditiveDerivation.map_mul a b

lemma map_zero (h : IsAdditiveStarDerivation Φ) : Φ 0 = 0 :=
  h.isAdditiveDerivation.map_zero

lemma map_neg (h : IsAdditiveStarDerivation Φ) (a : A) : Φ (-a) = -Φ a :=
  h.isAdditiveDerivation.map_neg a

lemma map_sub (h : IsAdditiveStarDerivation Φ) (a b : A) : Φ (a - b) = Φ a - Φ b :=
  h.isAdditiveDerivation.map_sub a b

lemma map_one (h : IsAdditiveStarDerivation Φ) : Φ 1 = 0 :=
  h.isAdditiveDerivation.map_one

lemma map_nsmul (h : IsAdditiveStarDerivation Φ) (n : ℕ) (a : A) : Φ (n • a) = n • Φ a :=
  h.isAdditiveDerivation.map_nsmul n a

lemma map_zsmul (h : IsAdditiveStarDerivation Φ) (n : ℤ) (a : A) : Φ (n • a) = n • Φ a :=
  h.isAdditiveDerivation.map_zsmul n a

/-- Every additive $*$-derivation satisfies the derivation rule for `skewLieProd`. -/
lemma map_skewLieProd (h : IsAdditiveStarDerivation Φ) (a b : A) :
    Φ (skewLieProd a b) = skewLieProd (Φ a) b + skewLieProd a (Φ b) := by
  rw [skewLieProd_def, h.map_sub, h.map_mul, h.map_mul, h.map_star, skewLieProd_def,
    skewLieProd_def]
  abel

/-- Every additive $*$-derivation satisfies the derivation rule for `jordanStarProd`. -/
lemma map_jordanStarProd (h : IsAdditiveStarDerivation Φ) (a b : A) :
    Φ (jordanStarProd a b) = jordanStarProd (Φ a) b + jordanStarProd a (Φ b) := by
  rw [jordanStarProd_def, h.map_add, h.map_mul, h.map_mul, h.map_star, jordanStarProd_def,
    jordanStarProd_def]
  abel

/-- Every additive $*$-derivation on a $*$-ring is a nonlinear mixed Jordan triple
$*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation (h : IsAdditiveStarDerivation Φ) :
    IsNonlinearMixedJordanTripleStarDerivation Φ := by
  intro a b c
  rw [h.map_skewLieProd, h.map_jordanStarProd, skewLieProd_add_left]

/-- The sum of two additive $*$-derivations is an additive $*$-derivation. -/
lemma add (hΦ : IsAdditiveStarDerivation Φ) (hΨ : IsAdditiveStarDerivation Ψ) :
    IsAdditiveStarDerivation (fun a ↦ Φ a + Ψ a) :=
  ⟨hΦ.isAdditiveDerivation.add hΨ.isAdditiveDerivation,
    fun a ↦ by dsimp only; rw [hΦ.map_star, hΨ.map_star, star_add]⟩

/-- The negation of an additive $*$-derivation is an additive $*$-derivation. -/
lemma neg (hΦ : IsAdditiveStarDerivation Φ) : IsAdditiveStarDerivation (fun a ↦ -Φ a) :=
  ⟨hΦ.isAdditiveDerivation.neg, fun a ↦ by dsimp only; rw [hΦ.map_star, star_neg]⟩

/-- The difference of two additive $*$-derivations is an additive $*$-derivation. -/
lemma sub (hΦ : IsAdditiveStarDerivation Φ) (hΨ : IsAdditiveStarDerivation Ψ) :
    IsAdditiveStarDerivation (fun a ↦ Φ a - Ψ a) :=
  ⟨hΦ.isAdditiveDerivation.sub hΨ.isAdditiveDerivation,
    fun a ↦ by dsimp only; rw [hΦ.map_star, hΨ.map_star, star_sub]⟩

end IsAdditiveStarDerivation

namespace IsLinearStarDerivation

variable {R : Type*} {A : Type*} [Semiring R] [Ring A] [StarRing A] [Module R A] {Φ : A → A}

lemma isAdditiveStarDerivation (h : IsLinearStarDerivation R Φ) : IsAdditiveStarDerivation Φ :=
  h.1

lemma isAdditiveDerivation (h : IsLinearStarDerivation R Φ) : IsAdditiveDerivation Φ :=
  h.isAdditiveStarDerivation.isAdditiveDerivation

lemma map_smul (h : IsLinearStarDerivation R Φ) (r : R) (a : A) : Φ (r • a) = r • Φ a :=
  h.2 r a

lemma map_star (h : IsLinearStarDerivation R Φ) (a : A) : Φ (star a) = star (Φ a) :=
  h.isAdditiveStarDerivation.map_star a

lemma map_add (h : IsLinearStarDerivation R Φ) (a b : A) : Φ (a + b) = Φ a + Φ b :=
  h.isAdditiveDerivation.map_add a b

lemma map_mul (h : IsLinearStarDerivation R Φ) (a b : A) : Φ (a * b) = Φ a * b + a * Φ b :=
  h.isAdditiveDerivation.map_mul a b

lemma map_zero (h : IsLinearStarDerivation R Φ) : Φ 0 = 0 :=
  h.isAdditiveDerivation.map_zero

lemma map_neg (h : IsLinearStarDerivation R Φ) (a : A) : Φ (-a) = -Φ a :=
  h.isAdditiveDerivation.map_neg a

lemma map_sub (h : IsLinearStarDerivation R Φ) (a b : A) : Φ (a - b) = Φ a - Φ b :=
  h.isAdditiveDerivation.map_sub a b

lemma map_one (h : IsLinearStarDerivation R Φ) : Φ 1 = 0 :=
  h.isAdditiveDerivation.map_one

lemma map_nsmul (h : IsLinearStarDerivation R Φ) (n : ℕ) (a : A) : Φ (n • a) = n • Φ a :=
  h.isAdditiveDerivation.map_nsmul n a

lemma map_zsmul (h : IsLinearStarDerivation R Φ) (n : ℤ) (a : A) : Φ (n • a) = n • Φ a :=
  h.isAdditiveDerivation.map_zsmul n a

/-- Bundle an $R$-linear $*$-derivation as an $R$-linear map. -/
def toLinearMap (h : IsLinearStarDerivation R Φ) : A →ₗ[R] A where
  toFun := Φ
  map_add' := h.map_add
  map_smul' := h.map_smul

@[simp, grind =]
lemma toLinearMap_apply (h : IsLinearStarDerivation R Φ) (a : A) :
    h.toLinearMap a = Φ a :=
  rfl

/-- Every $R$-linear $*$-derivation is a nonlinear mixed Jordan triple $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation (h : IsLinearStarDerivation R Φ) :
    IsNonlinearMixedJordanTripleStarDerivation Φ :=
  h.isAdditiveStarDerivation.isNonlinearMixedJordanTripleStarDerivation

end IsLinearStarDerivation

namespace IsNonlinearMixedJordanTripleStarDerivation

variable {A : Type*} [Ring A] [StarRing A] {Φ : A → A}

lemma map_triple (h : IsNonlinearMixedJordanTripleStarDerivation Φ) (a b c : A) :
    Φ (skewLieProd (jordanStarProd a b) c) =
      skewLieProd (jordanStarProd (Φ a) b) c +
        skewLieProd (jordanStarProd a (Φ b)) c +
        skewLieProd (jordanStarProd a b) (Φ c) :=
  h a b c

/-- Every nonlinear mixed Jordan triple $*$-derivation maps $0$ to $0$. -/
lemma map_zero (h : IsNonlinearMixedJordanTripleStarDerivation Φ) : Φ 0 = 0 := by
  simpa using h 0 0 0

end IsNonlinearMixedJordanTripleStarDerivation

end Derivations

/-! ### Inner $*$-derivation constructors -/

section InnerDerivations

/-- For any element $t$ of a ring $A$, the commutator map $a \mapsto a t - t a$ is an additive
derivation. -/
theorem innerDerivation_isAdditiveDerivation {A : Type*} [Ring A] (t : A) :
    IsAdditiveDerivation (fun a ↦ a * t - t * a) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [add_mul, mul_add]
    abel
  · simp only [sub_mul, mul_sub, mul_assoc]
    abel

/-- For any skew-adjoint element $t$ of a $*$-ring $A$ ($t + t^* = 0$), the inner derivation
$a \mapsto a t - t a$ is an additive $*$-derivation. -/
theorem innerDerivation_isAdditiveStarDerivation {A : Type*} [Ring A] [StarRing A] (t : A)
    (ht : t + star t = 0) : IsAdditiveStarDerivation (fun a ↦ a * t - t * a) := by
  have hstar : star t = -t := eq_neg_of_add_eq_zero_right ht
  refine ⟨innerDerivation_isAdditiveDerivation t, fun a ↦ ?_⟩
  simp only [star_sub, star_mul, hstar, neg_mul, mul_neg]
  abel

/-- Over any commutative semiring $R$, for a skew-adjoint element $t$ of an $R$-algebra $A$ with
involution ($t + t^* = 0$), the inner derivation $a \mapsto a t - t a$ is an $R$-linear
$*$-derivation. -/
theorem innerDerivation_isLinearStarDerivation_of_algebra (R : Type*) {A : Type*}
    [CommSemiring R] [Ring A] [StarRing A] [Algebra R A] (t : A) (ht : t + star t = 0) :
    IsLinearStarDerivation R (fun a ↦ a * t - t * a) := by
  refine ⟨innerDerivation_isAdditiveStarDerivation t ht, fun r a ↦ ?_⟩
  simp [smul_sub]

/-- For any skew-adjoint element $t$ of a complex $*$-algebra $A$ ($t + t^* = 0$), the inner
derivation $a \mapsto a t - t a$ is a $\mathbb{C}$-linear $*$-derivation. -/
theorem innerDerivation_isLinearStarDerivation {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (t : A) (ht : t + star t = 0) : IsLinearStarDerivation ℂ (fun a ↦ a * t - t * a) :=
  innerDerivation_isLinearStarDerivation_of_algebra ℂ t ht

end InnerDerivations

/-! ### Peirce decomposition and orthogonal $*$-projection identities -/

section PeirceDecomposition

/-- Two-sided Peirce decomposition of an element $x$ in a ring with respect to $p$ and $1 - p$:
$x = p x p + p x (1 - p) + (1 - p) x p + (1 - p) x (1 - p)$. -/
theorem peirce_decomp {A : Type*} [Ring A] (p x : A) :
    x = p * x * p + p * x * (1 - p) + (1 - p) * x * p + (1 - p) * x * (1 - p) := by
  have h1 : p * x * p + p * x * (1 - p) = p * x := by
    rw [← mul_add, add_sub_cancel, mul_one]
  have h2 : (1 - p) * x * p + (1 - p) * x * (1 - p) = (1 - p) * x := by
    rw [← mul_add, add_sub_cancel, mul_one]
  rw [add_assoc (p * x * p + p * x * (1 - p)), h1, h2, ← add_mul, add_sub_cancel, one_mul]

/-- An element $x$ of a ring vanishes if all four of its Peirce components with respect to $p$
and $1 - p$ vanish. -/
theorem eq_zero_of_peirce_eq_zero {A : Type*} [Ring A] {p x : A}
    (h11 : p * x * p = 0) (h12 : p * x * (1 - p) = 0)
    (h21 : (1 - p) * x * p = 0) (h22 : (1 - p) * x * (1 - p) = 0) :
    x = 0 := by
  rw [peirce_decomp p x, h11, h12, h21, h22]
  simp

section StarProjectionLemmas

variable {A : Type*} [Ring A]

@[grind =]
lemma mul_starProjection_mul_self [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    x * p * p = x * p := by
  rw [mul_assoc, hp.isIdempotentElem]

@[grind =]
lemma starProjection_mul_self_mul [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    p * (p * x) = p * x := by
  rw [← mul_assoc, hp.isIdempotentElem]

@[grind =]
lemma mul_starProjection_mul_one_sub [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    x * p * (1 - p) = 0 := by
  rw [mul_assoc, hp.mul_one_sub_self, mul_zero]

@[grind =]
lemma mul_one_sub_mul_starProjection [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    x * (1 - p) * p = 0 := by
  rw [mul_assoc, hp.one_sub_mul_self, mul_zero]

@[grind =]
lemma starProjection_mul_one_sub_mul [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    p * ((1 - p) * x) = 0 := by
  rw [← mul_assoc, hp.mul_one_sub_self, zero_mul]

@[grind =]
lemma one_sub_mul_starProjection_mul [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    (1 - p) * (p * x) = 0 := by
  rw [← mul_assoc, hp.one_sub_mul_self, zero_mul]

@[grind =]
lemma mul_one_sub_mul_one_sub [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    x * (1 - p) * (1 - p) = x * (1 - p) := by
  rw [mul_assoc, hp.isIdempotentElem.one_sub]

@[grind =]
lemma one_sub_mul_one_sub_mul [Star A] {p : A} (hp : IsStarProjection p) (x : A) :
    (1 - p) * ((1 - p) * x) = (1 - p) * x := by
  rw [← mul_assoc, hp.isIdempotentElem.one_sub]

/-- Orthogonality of $*$-projections in a $*$-ring is symmetric: $p q = 0$ implies $q p = 0$. -/
lemma starProjection_mul_eq_zero_symm [StarRing A] {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = 0) : q * p = 0 := by
  calc
    q * p = star q * star p := by rw [hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
    _ = star (p * q) := (star_mul p q).symm
    _ = 0 := by rw [hpq, star_zero]

/-- Adjoint of a Peirce corner: $(p x q)^* = q x^* p$ for $*$-projections $p, q$. -/
@[grind =]
lemma star_starProjection_mul_starProjection [StarRing A] {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (x : A) : star (p * x * q) = q * star x * p := by
  rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]

/-- For a $*$-projection $p$, $p \bullet p = 2 p$. -/
@[grind =]
lemma jordanStarProd_self_of_isStarProjection [Star A] {p : A} (hp : IsStarProjection p) :
    jordanStarProd p p = 2 * p := by
  rw [jordanStarProd_def, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem, two_mul]

/-- For a $*$-projection $p$, $[p, p]_* = 0$. -/
@[grind =]
lemma skewLieProd_self_of_isStarProjection [Star A] {p : A} (hp : IsStarProjection p) :
    skewLieProd p p = 0 := by
  rw [skewLieProd_def, hp.isSelfAdjoint.star_eq, sub_self]

/-- For orthogonal $*$-projections $p, q$ ($p q = 0$), $p \bullet q = 0$. -/
lemma jordanStarProd_of_isStarProjection_orthogonal [StarRing A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    jordanStarProd p q = 0 := by
  rw [jordanStarProd_def, hp.isSelfAdjoint.star_eq, hpq,
    starProjection_mul_eq_zero_symm hp hq hpq, add_zero]

/-- For orthogonal $*$-projections $p, q$ ($p q = 0$), $[p, q]_* = 0$. -/
lemma skewLieProd_of_isStarProjection_orthogonal [StarRing A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    skewLieProd p q = 0 := by
  rw [skewLieProd_def, hp.isSelfAdjoint.star_eq, hpq,
    starProjection_mul_eq_zero_symm hp hq hpq, sub_zero]

end StarProjectionLemmas

end PeirceDecomposition

/-! ### Concrete witnesses and sharpness checks on $M_2(\mathbb{C})$ -/

section ConcreteMatrixWitnesses

/-- The diagonal matrix $\mathrm{diag}(1, 0) \in M_2(\mathbb{C})$ is a $*$-projection. -/
theorem isStarProjection_diagonal_one_zero :
    IsStarProjection (Matrix.diagonal (![1, 0] : Fin 2 → ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    fin_cases i <;> simp

/-- The projection $\mathrm{diag}(1, 0) \in M_2(\mathbb{C})$ is nonzero. -/
theorem diagonal_one_zero_ne_zero :
    (Matrix.diagonal (![1, 0] : Fin 2 → ℂ)) ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00

/-- The projection $\mathrm{diag}(1, 0) \in M_2(\mathbb{C})$ is distinct from the identity. -/
theorem diagonal_one_zero_ne_one :
    (Matrix.diagonal (![1, 0] : Fin 2 → ℂ)) ≠ 1 := by
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  simp at h11

/-- The projection $P = \mathrm{diag}(1, 0) \in M_2(\mathbb{C})$ satisfies the faithfulness
condition $X M_2(\mathbb{C}) P = 0 \implies X = 0$. -/
theorem eq_zero_of_mul_diagonal_one_zero_eq_zero {x : Matrix (Fin 2) (Fin 2) ℂ}
    (hx : ∀ a : Matrix (Fin 2) (Fin 2) ℂ, x * a * Matrix.diagonal ![1, 0] = 0) :
    x = 0 := by
  ext i j
  have h := congr_fun (congr_fun (hx (Matrix.single j 0 1)) i) 0
  fin_cases j <;> simpa [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.single] using h

/-- The complementary projection $I - P = I - \mathrm{diag}(1, 0) \in M_2(\mathbb{C})$ satisfies
the faithfulness condition $X M_2(\mathbb{C}) (I - P) = 0 \implies X = 0$. -/
theorem eq_zero_of_mul_one_sub_diagonal_one_zero_eq_zero {x : Matrix (Fin 2) (Fin 2) ℂ}
    (hx : ∀ a : Matrix (Fin 2) (Fin 2) ℂ, x * a * (1 - Matrix.diagonal ![1, 0]) = 0) :
    x = 0 := by
  ext i j
  have h := congr_fun (congr_fun (hx (Matrix.single j 1 1)) i) 1
  fin_cases j <;> simpa [Matrix.mul_apply, Matrix.single, Fin.sum_univ_two] using h

/-- The diagonal matrix $T = \mathrm{diag}(i, -i) \in M_2(\mathbb{C})$ is skew-adjoint
($T + T^* = 0$). -/
theorem diagonal_I_neg_I_add_star :
    (Matrix.diagonal ![Complex.I, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      star (Matrix.diagonal ![Complex.I, -Complex.I]) = 0 := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The inner derivation $A \mapsto A T - T A$ with $T = \mathrm{diag}(i, -i)$ on
$M_2(\mathbb{C})$ is a $\mathbb{C}$-linear $*$-derivation. -/
theorem isLinearStarDerivation_inner_diagI :
    IsLinearStarDerivation ℂ (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦
      A * Matrix.diagonal ![Complex.I, -Complex.I] -
        Matrix.diagonal ![Complex.I, -Complex.I] * A) :=
  innerDerivation_isLinearStarDerivation _ diagonal_I_neg_I_add_star

/-- The inner derivation $A \mapsto A T - T A$ with $T = \mathrm{diag}(i, -i)$ on
$M_2(\mathbb{C})$ is a nonlinear mixed Jordan triple $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation_inner_diagI :
    IsNonlinearMixedJordanTripleStarDerivation (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦
      A * Matrix.diagonal ![Complex.I, -Complex.I] -
        Matrix.diagonal ![Complex.I, -Complex.I] * A) :=
  isLinearStarDerivation_inner_diagI.isNonlinearMixedJordanTripleStarDerivation

/-- The inner derivation $A \mapsto A T - T A$ with $T = \mathrm{diag}(i, -i)$ on
$M_2(\mathbb{C})$ is nonzero. -/
theorem inner_diagI_ne_zero :
    (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦
      A * Matrix.diagonal ![Complex.I, -Complex.I] -
        Matrix.diagonal ![Complex.I, -Complex.I] * A) ≠ 0 := by
  intro h
  have h01 : (-Complex.I - Complex.I : ℂ) = 0 := by
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single] using
      congr_fun (congr_fun (congr_fun h (Matrix.single 0 1 1)) 0) 1
  have hI : (-Complex.I - Complex.I : ℂ) ≠ 0 := by
    rw [sub_eq_add_neg, ← neg_add, ← two_mul, neg_ne_zero]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact hI h01

/-- Negative benchmark check: the identity map on $M_2(\mathbb{C})$ is not a nonlinear mixed
Jordan triple $*$-derivation. -/
theorem not_isNonlinearMixedJordanTripleStarDerivation_id :
    ¬ IsNonlinearMixedJordanTripleStarDerivation
      (id : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h1 := h 1 (Complex.I • 1) 1
  have h00 := congr_fun (congr_fun h1 0) 0
  simp [skewLieProd_def, jordanStarProd_def] at h00
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  ring_nf at h00
  exact hI (mul_eq_zero.mp h00 |>.resolve_right (by norm_num))

end ConcreteMatrixWitnesses

end StarAlgebra
