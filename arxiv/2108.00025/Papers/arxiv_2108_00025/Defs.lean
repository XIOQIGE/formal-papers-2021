module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruth Nascimento Ferreira, Bruno Leonardo
   Macedo Ferreira, Henrique Guzzo Junior, Bruno Tadeu Costa, "$*$-Lie-type maps on
   $C^*$-algebras", arXiv:2108.00025, https://arxiv.org/abs/2108.00025. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Tactic.Abel

/-!
# $*$-Jordan and $*$-Lie Products, $*$-Lie Polynomials, and Peirce Decompositions

Foundational algebraic definitions and identities for $*$-Jordan and $*$-Lie products, iterated
$*$-Lie polynomials $p_{n_*}$, multiplicative $*$-Lie $n$-maps, $*$-additive maps, $*$-algebra
isomorphisms, nontrivial $*$-projections, and two-by-two Peirce decompositions $A = \bigoplus_{j,k}
A_{jk}$ with $A_{jk} = P_j A P_k$, formalizing Section 1 and the opening preliminaries of Section 2
(`lines 67–126`) of Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo Junior,
and Bruno Tadeu Costa, *$*$-Lie-type maps on $C^*$-algebras* (`arXiv:2108.00025`, `main.tex`).

## Main declarations

* `StarRing.starJordan`, `StarRing.starLie`: the $*$-Jordan product $x \bullet y = x y + y x^*$
  and $*$-Lie product $[x, y]_* = x y - y x^*$ on a ring with involution, together with their
  biadditivity, involution, and unit-evaluation identities.
* `StarRing.starLiePoly`, `StarRing.starLieTuple`: the recursive sequence of $*$-Lie polynomials
  $p_{n_*}(x_1, \dots, x_n)$ (`starLiePoly`) and repeated-tail tuples $(a, b, c, \dots, c)$
  (`starLieTuple`), with slotwise additivity and closed-form evaluations against $1$, $i a$, and
  self-adjoint elements $p$.
* `StarRing.IsMulStarLieMap`, `StarRing.IsStarAdditive`, `StarRing.IsStarAlgIso`,
  `StarRing.IsStarAlgIso.toStarAlgEquiv`, `StarAlgEquiv.isStarAlgIso`,
  `StarRing.isStarAlgIso_iff_exists_starAlgEquiv`, `StarRing.IsStarAlgIso.isMulStarLieMap`:
  predicates for multiplicative $*$-Lie $n$-maps, $*$-additive maps, and unbundled $*$-algebra
  isomorphisms, together with equivalence to `StarAlgEquiv` and preservation of $p_{n_*}$.
* `StarRing.IsNontrivialStarProjection`, `StarRing.peirceProj`, `StarRing.peirceProj_mem_triple`,
  `StarRing.one_mem_triple`, `StarRing.peirceComp`, `StarRing.peirceSet`: nontrivial symmetric
  projections $P_1, P_2 = 1 - P_1$, Peirce components $P_j x P_k$, Peirce subspaces $A_{jk}$,
  involution reversal $*(A_{jk}) \subseteq A_{kj}$ (`StarRing.star_mem_peirceSet`,
  `StarRing.star_image_peirceSet_subset`), four-block decomposition `StarRing.eq_sum_peirceComp`,
  and closed-form evaluations of $p_{n_*}$ on Peirce blocks for $n \ge 3$.

## Source correspondence

* `main.tex`, Section 1 (`lines 68–97`):
  - `line 68`: `StarRing.starJordan`, `StarRing.starLie`.
  - `lines 75–84`: `StarRing.starLiePoly`, `StarRing.IsMulStarLieMap`.
  - `lines 94–97`: `StarRing.IsNontrivialStarProjection`, `StarRing.peirceProj`,
    `StarRing.peirceComp`, `StarRing.peirceSet`, `StarRing.eq_sum_peirceComp`.
* `main.tex`, Section 2 (`lines 103–126`):
  - `lines 113–115`: `StarRing.starLieTuple`, `StarRing.IsStarAdditive`, `StarRing.IsStarAlgIso`.
  - Claim 2.1 (`\label{claim1}`, `lines 120–125`): `StarRing.star_mem_peirceSet`,
    `StarRing.star_image_peirceSet_subset`.

-/

public section

namespace Papers.arxiv_2108_00025

namespace StarRing

/-! ### 1. $*$-Jordan and $*$-Lie products -/

section NonUnitalNonAssocRingStar

variable {R : Type*} [NonUnitalNonAssocRing R] [Star R]

/-- The $*$-Jordan product $x \bullet y = x y + y x^*$ on a non-unital non-associative ring
equipped with a `star` operation. -/
def starJordan (x y : R) : R := x * y + y * star x

theorem starJordan_def (x y : R) : starJordan x y = x * y + y * star x := by rfl

@[simp]
theorem starJordan_zero_right (x : R) : starJordan x 0 = 0 := by simp [starJordan]

@[simp]
theorem starJordan_add_right (x y₁ y₂ : R) :
    starJordan x (y₁ + y₂) = starJordan x y₁ + starJordan x y₂ := by
  simp only [starJordan, mul_add, add_mul]; abel

@[simp]
theorem starJordan_neg_right (x y : R) : starJordan x (-y) = -starJordan x y := by
  simp only [starJordan, mul_neg, neg_mul]; abel

@[simp]
theorem starJordan_sub_right (x y₁ y₂ : R) :
    starJordan x (y₁ - y₂) = starJordan x y₁ - starJordan x y₂ := by
  simp only [starJordan, mul_sub, sub_mul]; abel

/-- The $*$-Lie product $[x, y]_* = x y - y x^*$ on a non-unital non-associative ring equipped
with a `star` operation. -/
def starLie (x y : R) : R := x * y - y * star x

theorem starLie_def (x y : R) : starLie x y = x * y - y * star x := by rfl

@[simp]
theorem starLie_zero_right (x : R) : starLie x 0 = 0 := by simp [starLie]

@[simp]
theorem starLie_add_right (x y₁ y₂ : R) :
    starLie x (y₁ + y₂) = starLie x y₁ + starLie x y₂ := by
  simp only [starLie, mul_add, add_mul]; abel

@[simp]
theorem starLie_neg_right (x y : R) : starLie x (-y) = -starLie x y := by
  simp only [starLie, mul_neg, neg_mul]; abel

@[simp]
theorem starLie_sub_right (x y₁ y₂ : R) :
    starLie x (y₁ - y₂) = starLie x y₁ - starLie x y₂ := by
  simp only [starLie, mul_sub, sub_mul]; abel

/-- The $*$-Lie product of a self-adjoint element with itself vanishes. -/
theorem starLie_self_of_isSelfAdjoint {x : R} (hx : IsSelfAdjoint x) : starLie x x = 0 := by
  rw [starLie, hx.star_eq, sub_self]

end NonUnitalNonAssocRingStar

section NonUnitalNonAssocRingStarAddMonoid

variable {R : Type*} [NonUnitalNonAssocRing R] [StarAddMonoid R]

@[simp]
theorem starJordan_zero_left (y : R) : starJordan 0 y = 0 := by simp [starJordan]

@[simp]
theorem starJordan_add_left (x₁ x₂ y : R) :
    starJordan (x₁ + x₂) y = starJordan x₁ y + starJordan x₂ y := by
  simp only [starJordan, add_mul, StarAddMonoid.star_add, mul_add]; abel

@[simp]
theorem starJordan_neg_left (x y : R) : starJordan (-x) y = -starJordan x y := by
  simp only [starJordan, neg_mul, star_neg, mul_neg]; abel

@[simp]
theorem starJordan_sub_left (x₁ x₂ y : R) :
    starJordan (x₁ - x₂) y = starJordan x₁ y - starJordan x₂ y := by
  simp only [starJordan, sub_mul, star_sub, mul_sub]; abel

@[simp]
theorem starLie_zero_left (y : R) : starLie 0 y = 0 := by simp [starLie]

@[simp]
theorem starLie_add_left (x₁ x₂ y : R) :
    starLie (x₁ + x₂) y = starLie x₁ y + starLie x₂ y := by
  simp only [starLie, add_mul, StarAddMonoid.star_add, mul_add]; abel

@[simp]
theorem starLie_neg_left (x y : R) : starLie (-x) y = -starLie x y := by
  simp only [starLie, neg_mul, star_neg, mul_neg]; abel

@[simp]
theorem starLie_sub_left (x₁ x₂ y : R) :
    starLie (x₁ - x₂) y = starLie x₁ y - starLie x₂ y := by
  simp only [starLie, sub_mul, star_sub, mul_sub]; abel

end NonUnitalNonAssocRingStarAddMonoid

section NonUnitalNonAssocRingStarRing

variable {R : Type*} [NonUnitalNonAssocRing R] [StarRing R]

/-- The involution of a $*$-Lie product satisfies $([x, y]_*)^* = y^* x^* - x y^*$. -/
theorem star_starLie (x y : R) : star (starLie x y) = star y * star x - x * star y := by
  simp [starLie]

/-- Whenever $y$ is self-adjoint, $[x, y]_*$ is skew-adjoint: $([x, y]_*)^* = -[x, y]_*$. -/
theorem star_starLie_of_isSelfAdjoint_right {x y : R} (hy : IsSelfAdjoint y) :
    star (starLie x y) = -starLie x y := by
  rw [star_starLie, hy.star_eq, starLie, neg_sub]

end NonUnitalNonAssocRingStarRing

section NonAssocRingStar

variable {R : Type*} [NonAssocRing R] [Star R]

/-- Evaluating the $*$-Lie product against $1$ in the second argument yields $x - x^*$. -/
theorem starLie_one_right (x : R) : starLie x 1 = x - star x := by simp [starLie]

/-- Evaluating $[x, 1]_*$ on a skew-adjoint element $x^* = -x$ doubles $x$. -/
theorem starLie_one_right_of_star_eq_neg {x : R} (hx : star x = -x) :
    starLie x 1 = (2 : ℕ) • x := by
  rw [starLie_one_right, hx, sub_neg_eq_add, two_nsmul]

end NonAssocRingStar

/-! ### 2. Sequence of $*$-Lie polynomials and repeated-tail tuples -/

section StarLiePoly

variable {R : Type*} [NonUnitalNonAssocRing R] [Star R]

/-- The sequence of $*$-Lie polynomials $p_{n_*}(x_0, \dots, x_{n-1})$, defined by $p_{0_*} = 0$,
$p_{1_*}(x_0) = x_0$, and $p_{(n+2)_*}(x_0, \dots, x_{n+1}) =
[p_{(n+1)_*}(x_0, \dots, x_n), x_{n+1}]_*$. -/
def starLiePoly : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 0
  | 1, x => x 0
  | n + 2, x => starLie (starLiePoly (n + 1) (Fin.init x)) (x (Fin.last (n + 1)))

@[simp, grind =]
theorem starLiePoly_zero (x : Fin 0 → R) : starLiePoly 0 x = 0 := by rfl

@[simp, grind =]
theorem starLiePoly_one (x : Fin 1 → R) : starLiePoly 1 x = x 0 := by rfl

/-- Explicit binary form $p_{2_*}(x_0, x_1) = [x_0, x_1]_*$. -/
@[grind =]
theorem starLiePoly_two (x : Fin 2 → R) : starLiePoly 2 x = starLie (x 0) (x 1) := by rfl

/-- Explicit ternary form $p_{3_*}(x_0, x_1, x_2) = [[x_0, x_1]_*, x_2]_*$. -/
@[grind =]
theorem starLiePoly_three (x : Fin 3 → R) :
    starLiePoly 3 x = starLie (starLie (x 0) (x 1)) (x 2) := by rfl

@[simp, grind =]
theorem starLiePoly_add_two (n : ℕ) (x : Fin (n + 2) → R) :
    starLiePoly (n + 2) x = starLie (starLiePoly (n + 1) (Fin.init x)) (x (Fin.last (n + 1))) := by
  rfl

end StarLiePoly

section StarLieTuple

/-- The $n$-tuple $(a, b, c, \dots, c) : \mathrm{Fin}\, n \to \alpha$ taking value $a$ at index $0$,
$b$ at index $1$, and $c$ at every index $i \ge 2$. -/
def starLieTuple {α : Type*} (n : ℕ) (a b c : α) : Fin n → α :=
  fun i ↦ if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else c

theorem starLieTuple_def {α : Type*} (n : ℕ) (a b c : α) :
    starLieTuple n a b c =
      fun (i : Fin n) ↦ if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else c := by rfl

@[simp, grind =]
theorem comp_starLieTuple {α β : Type*} (f : α → β) (n : ℕ) (a b c : α) :
    f ∘ starLieTuple n a b c = starLieTuple n (f a) (f b) (f c) := by
  ext i; dsimp [starLieTuple]; split_ifs <;> rfl

/-- Dropping the final entry of `starLieTuple (n + 1) a b c` yields `starLieTuple n a b c`. -/
@[simp, grind =]
theorem finInit_starLieTuple {α : Type*} (n : ℕ) (a b c : α) :
    Fin.init (starLieTuple (n + 1) a b c) = starLieTuple n a b c := by
  ext i; simp [Fin.init, starLieTuple]

/-- For $2 \le n$, the final entry of `starLieTuple (n + 1) a b c` is $c$. -/
theorem starLieTuple_last {α : Type*} {n : ℕ} (hn : 2 ≤ n) (a b c : α) :
    starLieTuple (n + 1) a b c (Fin.last n) = c := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [starLieTuple, h0, h1]

end StarLieTuple

section StarLiePolyTupleBasic

variable {R : Type*} [NonUnitalNonAssocRing R] [Star R]

/-- Explicit binary evaluation $p_{2_*}(a, b) = [a, b]_*$ on `starLieTuple 2 a b c`. -/
@[grind =]
theorem starLiePoly_starLieTuple_two (a b c : R) :
    starLiePoly 2 (starLieTuple 2 a b c) = starLie a b := by rfl

/-- One-step recursion $p_{(n+1)_*}(a, b, c, \dots, c) = [p_{n_*}(a, b, c, \dots, c), c]_*$ for
$2 \le n$. -/
theorem starLiePoly_starLieTuple_succ {n : ℕ} (hn : 2 ≤ n) (a b c : R) :
    starLiePoly (n + 1) (starLieTuple (n + 1) a b c) =
      starLie (starLiePoly n (starLieTuple n a b c)) c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change starLiePoly ((m + 1) + 2) (starLieTuple ((m + 2) + 1) a b c) = _
  rw [starLiePoly_add_two, finInit_starLieTuple, starLieTuple_last hn]

end StarLiePolyTupleBasic

section StarLiePolyTupleAdditive

variable {R : Type*} [NonUnitalNonAssocRing R] [StarAddMonoid R]

/-- Additivity of $p_{n_*}(a, b, c, \dots, c)$ in the first argument for $2 \le n$. -/
theorem starLiePoly_starLieTuple_add_left {n : ℕ} (hn : 2 ≤ n) (a₁ a₂ b c : R) :
    starLiePoly n (starLieTuple n (a₁ + a₂) b c) =
      starLiePoly n (starLieTuple n a₁ b c) + starLiePoly n (starLieTuple n a₂ b c) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [starLiePoly_starLieTuple_two, starLiePoly_starLieTuple_two, starLiePoly_starLieTuple_two,
      starLie_add_left]
  | succ k hk ih =>
    rw [starLiePoly_starLieTuple_succ hk, starLiePoly_starLieTuple_succ hk,
      starLiePoly_starLieTuple_succ hk, ih, starLie_add_left]

/-- Additivity of $p_{n_*}(a, b, c, \dots, c)$ in the second argument for $2 \le n$. -/
theorem starLiePoly_starLieTuple_add_right {n : ℕ} (hn : 2 ≤ n) (a b₁ b₂ c : R) :
    starLiePoly n (starLieTuple n a (b₁ + b₂) c) =
      starLiePoly n (starLieTuple n a b₁ c) + starLiePoly n (starLieTuple n a b₂ c) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [starLiePoly_starLieTuple_two, starLiePoly_starLieTuple_two, starLiePoly_starLieTuple_two,
      starLie_add_right]
  | succ k hk ih =>
    rw [starLiePoly_starLieTuple_succ hk, starLiePoly_starLieTuple_succ hk,
      starLiePoly_starLieTuple_succ hk, ih, starLie_add_left]

@[simp]
theorem starLiePoly_starLieTuple_zero_left {n : ℕ} (hn : 2 ≤ n) (b c : R) :
    starLiePoly n (starLieTuple n 0 b c) = 0 := by
  induction n, hn using Nat.le_induction with
  | base => rw [starLiePoly_starLieTuple_two, starLie_zero_left]
  | succ k hk ih => rw [starLiePoly_starLieTuple_succ hk, ih, starLie_zero_left]

@[simp]
theorem starLiePoly_starLieTuple_zero_right {n : ℕ} (hn : 2 ≤ n) (a c : R) :
    starLiePoly n (starLieTuple n a 0 c) = 0 := by
  induction n, hn using Nat.le_induction with
  | base => rw [starLiePoly_starLieTuple_two, starLie_zero_right]
  | succ k hk ih => rw [starLiePoly_starLieTuple_succ hk, ih, starLie_zero_left]

/-- Negation in the first argument of $p_{n_*}(a, b, c, \dots, c)$ for $2 \le n$. -/
theorem starLiePoly_starLieTuple_neg_left {n : ℕ} (hn : 2 ≤ n) (a b c : R) :
    starLiePoly n (starLieTuple n (-a) b c) = -starLiePoly n (starLieTuple n a b c) := by
  induction n, hn using Nat.le_induction with
  | base => rw [starLiePoly_starLieTuple_two, starLiePoly_starLieTuple_two, starLie_neg_left]
  | succ k hk ih =>
    rw [starLiePoly_starLieTuple_succ hk, starLiePoly_starLieTuple_succ hk, ih, starLie_neg_left]

/-- Negation in the second argument of $p_{n_*}(a, b, c, \dots, c)$ for $2 \le n$. -/
theorem starLiePoly_starLieTuple_neg_right {n : ℕ} (hn : 2 ≤ n) (a b c : R) :
    starLiePoly n (starLieTuple n a (-b) c) = -starLiePoly n (starLieTuple n a b c) := by
  induction n, hn using Nat.le_induction with
  | base => rw [starLiePoly_starLieTuple_two, starLiePoly_starLieTuple_two, starLie_neg_right]
  | succ k hk ih =>
    rw [starLiePoly_starLieTuple_succ hk, starLiePoly_starLieTuple_succ hk, ih, starLie_neg_left]

/-- Subtraction in the first argument of $p_{n_*}(a, b, c, \dots, c)$ for $2 \le n$. -/
theorem starLiePoly_starLieTuple_sub_left {n : ℕ} (hn : 2 ≤ n) (a₁ a₂ b c : R) :
    starLiePoly n (starLieTuple n (a₁ - a₂) b c) =
      starLiePoly n (starLieTuple n a₁ b c) - starLiePoly n (starLieTuple n a₂ b c) := by
  rw [sub_eq_add_neg, starLiePoly_starLieTuple_add_left hn, starLiePoly_starLieTuple_neg_left hn,
    ← sub_eq_add_neg]

/-- Subtraction in the second argument of $p_{n_*}(a, b, c, \dots, c)$ for $2 \le n$. -/
theorem starLiePoly_starLieTuple_sub_right {n : ℕ} (hn : 2 ≤ n) (a b₁ b₂ c : R) :
    starLiePoly n (starLieTuple n a (b₁ - b₂) c) =
      starLiePoly n (starLieTuple n a b₁ c) - starLiePoly n (starLieTuple n a b₂ c) := by
  rw [sub_eq_add_neg, starLiePoly_starLieTuple_add_right hn, starLiePoly_starLieTuple_neg_right hn,
    ← sub_eq_add_neg]

end StarLiePolyTupleAdditive

section ClosedFormEvaluationsRing

variable {R : Type*} [Ring R] [StarRing R]

private lemma starLiePoly_starLieTuple_tail_one_of_isSelfAdjoint {n : ℕ} (hn : 2 ≤ n) (a : R)
    {p : R} (hp : IsSelfAdjoint p) :
    starLiePoly n (starLieTuple n a p 1) = (2 ^ (n - 2)) • starLie a p := by
  induction n, hn using Nat.le_induction with
  | base => rw [starLiePoly_starLieTuple_two, Nat.sub_self, pow_zero, one_nsmul]
  | succ k hk ih =>
    have hskew : star ((2 ^ (k - 2)) • starLie a p) = -((2 ^ (k - 2)) • starLie a p) := by
      rw [star_nsmul, star_starLie_of_isSelfAdjoint_right hp, smul_neg]
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [starLiePoly_starLieTuple_succ hk, ih, starLie_one_right_of_star_eq_neg hskew,
      ← mul_nsmul', hsub, pow_succ, mul_comm]

/-- Closed-form evaluation $p_{n_*}(a, 1, \dots, 1) = 2^{n-2}(a - a^*)$ for $2 \le n$. -/
theorem starLiePoly_starLieTuple_one {n : ℕ} (hn : 2 ≤ n) (a : R) :
    starLiePoly n (starLieTuple n a 1 1) = (2 ^ (n - 2)) • (a - star a) := by
  rw [starLiePoly_starLieTuple_tail_one_of_isSelfAdjoint hn a (.one R), starLie_one_right]

/-- Closed-form evaluation $p_{n_*}(a, p, 1, \dots, 1) = 2^{n-2}(a p - p a^*)$ for a self-adjoint
element $p$ and $2 \le n$. -/
theorem starLiePoly_starLieTuple_proj_one {n : ℕ} (hn : 2 ≤ n) (a : R) {p : R}
    (hp : IsSelfAdjoint p) :
    starLiePoly n (starLieTuple n a p 1) = (2 ^ (n - 2)) • (a * p - p * star a) := by
  rw [starLiePoly_starLieTuple_tail_one_of_isSelfAdjoint hn a hp, starLie_def]

end ClosedFormEvaluationsRing

section ClosedFormEvaluationsComplex

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

private lemma star_I_eq_neg_I : star (Complex.I : ℂ) = -Complex.I := by simp

/-- Closed-form evaluation $p_{n_*}(i a, 1, \dots, 1) = 2^{n-2} i (a + a^*)$ in a complex
$*$-algebra for $2 \le n$. -/
theorem starLiePoly_starLieTuple_I_smul_one {n : ℕ} (hn : 2 ≤ n) (a : R) :
    starLiePoly n (starLieTuple n (Complex.I • a) 1 1) =
      ((2 ^ (n - 2) : ℂ) * Complex.I) • (a + star a) := by
  rw [starLiePoly_starLieTuple_one hn, star_smul, star_I_eq_neg_I, neg_smul, sub_neg_eq_add,
    ← smul_add, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast; rfl

/-- Closed-form evaluation $p_{n_*}(i a, p, 1, \dots, 1) = 2^{n-2} i (a p + p a^*)$ for a
self-adjoint element $p$ in a complex $*$-algebra and $2 \le n$. -/
theorem starLiePoly_starLieTuple_I_smul_proj_one {n : ℕ} (hn : 2 ≤ n) (a : R) {p : R}
    (hp : IsSelfAdjoint p) :
    starLiePoly n (starLieTuple n (Complex.I • a) p 1) =
      ((2 ^ (n - 2) : ℂ) * Complex.I) • (a * p + p * star a) := by
  rw [starLiePoly_starLieTuple_proj_one hn (Complex.I • a) hp, smul_mul_assoc, star_smul,
    star_I_eq_neg_I, mul_smul_comm, neg_smul, sub_neg_eq_add, ← smul_add,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast; rfl

/-- Closed-form evaluation $p_{n_*}(i p, p, 1, \dots, 1) = 2^{n-1} i p^2$ for a self-adjoint
element $p$ in a complex $*$-algebra and $2 \le n$. -/
theorem starLiePoly_starLieTuple_I_smul_self_of_isSelfAdjoint {n : ℕ} (hn : 2 ≤ n) {p : R}
    (hp : IsSelfAdjoint p) :
    starLiePoly n (starLieTuple n (Complex.I • p) p 1) =
      ((2 ^ (n - 1) : ℂ) * Complex.I) • (p * p) := by
  have hsub : n - 1 = (n - 2) + 1 := by omega
  rw [starLiePoly_starLieTuple_I_smul_proj_one hn p hp, hp.star_eq, ← two_nsmul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hsub, pow_succ]
  congr 1; ring

end ClosedFormEvaluationsComplex

/-! ### 3. Multiplicative $*$-Lie $n$-maps, $*$-additive maps, and $*$-algebra isomorphisms -/

section IsMulStarLieMap

variable {R R' : Type*} [NonUnitalNonAssocRing R] [Star R] [NonUnitalNonAssocRing R'] [Star R']

/-- A map $\varphi : R \to R'$ is a multiplicative $*$-Lie $n$-map if it preserves the $n$-ary
$*$-Lie polynomial $p_{n_*}$ on all $n$-tuples. -/
def IsMulStarLieMap (n : ℕ) (φ : R → R') : Prop :=
  ∀ x : Fin n → R, φ (starLiePoly n x) = starLiePoly n (φ ∘ x)

theorem isMulStarLieMap_def (n : ℕ) (φ : R → R') :
    IsMulStarLieMap n φ = ∀ x : Fin n → R, φ (starLiePoly n x) = starLiePoly n (φ ∘ x) := by rfl

@[simp, grind =]
theorem isMulStarLieMap_iff {n : ℕ} {φ : R → R'} :
    IsMulStarLieMap n φ ↔ ∀ x : Fin n → R, φ (starLiePoly n x) = starLiePoly n (φ ∘ x) := Iff.rfl

/-- A multiplicative $*$-Lie $n$-map commutes with evaluation on repeated-tail tuples. -/
theorem IsMulStarLieMap.apply_starLieTuple {n : ℕ} {φ : R → R'} (hφ : IsMulStarLieMap n φ)
    (a b c : R) :
    φ (starLiePoly n (starLieTuple n a b c)) =
      starLiePoly n (starLieTuple n (φ a) (φ b) (φ c)) := by
  simpa only [comp_starLieTuple] using hφ (starLieTuple n a b c)

end IsMulStarLieMap

section IsStarAdditiveBasic

variable {R R' : Type*} [Add R] [Star R] [Add R'] [Star R']

/-- A map $\varphi : R \to R'$ is $*$-additive if it preserves both addition and the `star`
operation. -/
def IsStarAdditive (φ : R → R') : Prop :=
  (∀ a b : R, φ (a + b) = φ a + φ b) ∧ (∀ a : R, φ (star a) = star (φ a))

theorem isStarAdditive_def (φ : R → R') :
    IsStarAdditive φ =
      ((∀ a b : R, φ (a + b) = φ a + φ b) ∧ (∀ a : R, φ (star a) = star (φ a))) := by rfl

@[simp, grind =]
theorem isStarAdditive_iff {φ : R → R'} :
    IsStarAdditive φ ↔
      (∀ a b : R, φ (a + b) = φ a + φ b) ∧ (∀ a : R, φ (star a) = star (φ a)) := Iff.rfl

/-- A $*$-additive map preserves addition. -/
theorem IsStarAdditive.map_add {φ : R → R'} (hφ : IsStarAdditive φ) (a b : R) :
    φ (a + b) = φ a + φ b := hφ.1 a b

/-- A $*$-additive map commutes with the `star` operation. -/
theorem IsStarAdditive.map_star {φ : R → R'} (hφ : IsStarAdditive φ) (a : R) :
    φ (star a) = star (φ a) := hφ.2 a

end IsStarAdditiveBasic

section IsStarAdditiveGroup

variable {R R' : Type*} [AddCommGroup R] [Star R] [AddCommGroup R'] [Star R']

/-- A $*$-additive map between additive commutative groups maps $0$ to $0$. -/
theorem IsStarAdditive.map_zero {φ : R → R'} (hφ : IsStarAdditive φ) : φ 0 = 0 :=
  (AddMonoidHom.mk' φ hφ.map_add).map_zero

/-- A $*$-additive map between additive commutative groups commutes with negation. -/
theorem IsStarAdditive.map_neg {φ : R → R'} (hφ : IsStarAdditive φ) (a : R) : φ (-a) = -φ a :=
  (AddMonoidHom.mk' φ hφ.map_add).map_neg a

/-- A $*$-additive map between additive commutative groups preserves subtraction. -/
theorem IsStarAdditive.map_sub {φ : R → R'} (hφ : IsStarAdditive φ) (a b : R) :
    φ (a - b) = φ a - φ b :=
  (AddMonoidHom.mk' φ hφ.map_add).map_sub a b

/-- A $*$-additive map between additive commutative groups commutes with natural scalar
multiples. -/
theorem IsStarAdditive.map_nsmul {φ : R → R'} (hφ : IsStarAdditive φ) (n : ℕ) (a : R) :
    φ (n • a) = n • φ a :=
  _root_.map_nsmul (AddMonoidHom.mk' φ hφ.map_add) n a

end IsStarAdditiveGroup

section IsStarAlgIsoBasic

/-- A map $\varphi : A \to A'$ is a $\mathbb{k}$-linear $*$-algebra isomorphism if it is bijective
and preserves addition, multiplication, scalar multiplication, and the `star` operation. -/
def IsStarAlgIso (𝕜 : Type*) {A A' : Type*} [Semiring 𝕜]
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    [NonUnitalNonAssocSemiring A'] [Module 𝕜 A'] [Star A'] (φ : A → A') : Prop :=
  Function.Bijective φ ∧ (∀ a b : A, φ (a + b) = φ a + φ b) ∧
    (∀ a b : A, φ (a * b) = φ a * φ b) ∧ (∀ (c : 𝕜) (a : A), φ (c • a) = c • φ a) ∧
    (∀ a : A, φ (star a) = star (φ a))

theorem isStarAlgIso_def (𝕜 : Type*) {A A' : Type*} [Semiring 𝕜]
    [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    [NonUnitalNonAssocSemiring A'] [Module 𝕜 A'] [Star A'] (φ : A → A') :
    IsStarAlgIso 𝕜 φ =
      (Function.Bijective φ ∧ (∀ a b : A, φ (a + b) = φ a + φ b) ∧
        (∀ a b : A, φ (a * b) = φ a * φ b) ∧ (∀ (c : 𝕜) (a : A), φ (c • a) = c • φ a) ∧
        (∀ a : A, φ (star a) = star (φ a))) := by rfl

variable {𝕜 A A' : Type*} [Semiring 𝕜]
  [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NonUnitalNonAssocSemiring A'] [Module 𝕜 A'] [Star A']

@[simp, grind =]
theorem isStarAlgIso_iff {φ : A → A'} :
    IsStarAlgIso 𝕜 φ ↔
      Function.Bijective φ ∧ (∀ a b : A, φ (a + b) = φ a + φ b) ∧
        (∀ a b : A, φ (a * b) = φ a * φ b) ∧ (∀ (c : 𝕜) (a : A), φ (c • a) = c • φ a) ∧
        (∀ a : A, φ (star a) = star (φ a)) := Iff.rfl

/-- A $\mathbb{k}$-linear $*$-algebra isomorphism is bijective. -/
theorem IsStarAlgIso.bijective {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) : Function.Bijective φ := hφ.1

/-- A $\mathbb{k}$-linear $*$-algebra isomorphism preserves addition. -/
theorem IsStarAlgIso.map_add {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) (a b : A) :
    φ (a + b) = φ a + φ b := hφ.2.1 a b

/-- A $\mathbb{k}$-linear $*$-algebra isomorphism preserves multiplication. -/
theorem IsStarAlgIso.map_mul {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) (a b : A) :
    φ (a * b) = φ a * φ b := hφ.2.2.1 a b

/-- A $\mathbb{k}$-linear $*$-algebra isomorphism commutes with scalar multiplication. -/
theorem IsStarAlgIso.map_smul {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) (c : 𝕜) (a : A) :
    φ (c • a) = c • φ a := hφ.2.2.2.1 c a

/-- A $\mathbb{k}$-linear $*$-algebra isomorphism commutes with the `star` operation. -/
theorem IsStarAlgIso.map_star {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) (a : A) :
    φ (star a) = star (φ a) := hφ.2.2.2.2 a

/-- Every $\mathbb{k}$-linear $*$-algebra isomorphism is $*$-additive. -/
theorem IsStarAlgIso.isStarAdditive {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) : IsStarAdditive φ :=
  ⟨hφ.map_add, hφ.map_star⟩

/-- Every $\mathbb{k}$-linear $*$-algebra isomorphism maps $0$ to $0$. -/
theorem IsStarAlgIso.map_zero {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) : φ 0 = 0 := by
  calc
    φ 0 = φ ((0 : 𝕜) • (0 : A)) := by rw [zero_smul]
    _ = (0 : 𝕜) • φ 0 := hφ.map_smul 0 0
    _ = 0 := zero_smul 𝕜 (φ 0)

/-- Upgrade a map satisfying `IsStarAlgIso 𝕜 φ` to a bundled `StarAlgEquiv`. -/
noncomputable def IsStarAlgIso.toStarAlgEquiv {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) :
    A ≃⋆ₐ[𝕜] A' :=
  let f : A →⋆ₙₐ[𝕜] A' :=
    { toFun := φ
      map_smul' := hφ.map_smul
      map_zero' := hφ.map_zero
      map_add' := hφ.map_add
      map_mul' := hφ.map_mul
      map_star' := hφ.map_star }
  StarAlgEquiv.ofBijective f hφ.bijective

@[simp]
theorem IsStarAlgIso.toStarAlgEquiv_apply {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) (a : A) :
    hφ.toStarAlgEquiv a = φ a := by rfl

/-- Every bundled `StarAlgEquiv` satisfies `IsStarAlgIso`. -/
theorem starAlgEquiv_isStarAlgIso (e : A ≃⋆ₐ[𝕜] A') : IsStarAlgIso 𝕜 e :=
  ⟨EquivLike.bijective e, map_add e, map_mul e, map_smul e, map_star e⟩

/-- A map satisfies `IsStarAlgIso 𝕜 φ` if and only if it is the underlying map of a bundled
`StarAlgEquiv`. -/
theorem isStarAlgIso_iff_exists_starAlgEquiv {φ : A → A'} :
    IsStarAlgIso 𝕜 φ ↔ ∃ e : A ≃⋆ₐ[𝕜] A', (e : A → A') = φ :=
  ⟨fun hφ ↦ ⟨hφ.toStarAlgEquiv, by ext a; exact hφ.toStarAlgEquiv_apply a⟩,
    fun ⟨e, he⟩ ↦ he ▸ starAlgEquiv_isStarAlgIso e⟩

end IsStarAlgIsoBasic

section IsStarAlgIsoUnital

variable {𝕜 A A' : Type*} [Semiring 𝕜]
  [Semiring A] [Module 𝕜 A] [Star A]
  [Semiring A'] [Module 𝕜 A'] [Star A']

/-- A bijective multiplicative map between unital semirings preserves the multiplicative identity;
in particular, every `IsStarAlgIso` between unital semirings is unital. -/
theorem IsStarAlgIso.map_one {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) : φ 1 = 1 := by
  obtain ⟨e, he⟩ := hφ.bijective.2 1
  calc
    φ 1 = φ 1 * 1 := (mul_one (φ 1)).symm
    _ = φ 1 * φ e := by rw [← he]
    _ = φ (1 * e) := (hφ.map_mul 1 e).symm
    _ = φ e := by rw [one_mul]
    _ = 1 := he

end IsStarAlgIsoUnital

section IsStarAlgIsoLie

variable {𝕜 A A' : Type*} [Semiring 𝕜]
  [NonUnitalNonAssocRing A] [Module 𝕜 A] [Star A]
  [NonUnitalNonAssocRing A'] [Module 𝕜 A'] [Star A']

/-- Every $\mathbb{k}$-linear $*$-algebra isomorphism preserves the $*$-Lie product. -/
theorem IsStarAlgIso.map_starLie {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) (a b : A) :
    φ (starLie a b) = starLie (φ a) (φ b) := by
  rw [starLie_def, starLie_def, hφ.isStarAdditive.map_sub, hφ.map_mul, hφ.map_mul, hφ.map_star]

/-- Every $\mathbb{k}$-linear $*$-algebra isomorphism is a multiplicative $*$-Lie $n$-map for
every $n \in \mathbb{N}$. -/
theorem IsStarAlgIso.isMulStarLieMap {φ : A → A'} (hφ : IsStarAlgIso 𝕜 φ) (n : ℕ) :
    IsMulStarLieMap n φ := by
  intro x
  induction n with
  | zero => exact hφ.map_zero
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      rw [starLiePoly_add_two, starLiePoly_add_two, hφ.map_starLie, ih (Fin.init x)]
      rfl

end IsStarAlgIsoLie

/-! ### 4. Nontrivial $*$-projections and Peirce decomposition -/

section NontrivialStarProjection

variable {A : Type*} [Ring A] [Star A]

/-- An element $P_1 \in A$ is a nontrivial $*$-projection if it is a self-adjoint idempotent
satisfying $P_1 \ne 0$ and $1 - P_1 \ne 0$. -/
def IsNontrivialStarProjection (P₁ : A) : Prop :=
  IsStarProjection P₁ ∧ P₁ ≠ 0 ∧ 1 - P₁ ≠ 0

theorem isNontrivialStarProjection_def (P₁ : A) :
    IsNontrivialStarProjection P₁ = (IsStarProjection P₁ ∧ P₁ ≠ 0 ∧ 1 - P₁ ≠ 0) := by rfl

@[simp, grind =]
theorem isNontrivialStarProjection_iff {P₁ : A} :
    IsNontrivialStarProjection P₁ ↔ IsStarProjection P₁ ∧ P₁ ≠ 0 ∧ 1 - P₁ ≠ 0 := Iff.rfl

/-- A nontrivial $*$-projection is a $*$-projection. -/
theorem IsNontrivialStarProjection.isStarProjection {P₁ : A}
    (hP₁ : IsNontrivialStarProjection P₁) : IsStarProjection P₁ := hP₁.1

/-- A nontrivial $*$-projection is nonzero. -/
theorem IsNontrivialStarProjection.ne_zero {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁) :
    P₁ ≠ 0 := hP₁.2.1

/-- The complementary projection $1 - P_1$ of a nontrivial $*$-projection is nonzero. -/
theorem IsNontrivialStarProjection.one_sub_ne_zero {P₁ : A}
    (hP₁ : IsNontrivialStarProjection P₁) : 1 - P₁ ≠ 0 := hP₁.2.2

/-- A nontrivial $*$-projection is distinct from $1$. -/
theorem IsNontrivialStarProjection.ne_one {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁) :
    P₁ ≠ 1 := by
  rintro rfl; exact hP₁.one_sub_ne_zero (sub_self 1)

/-- Any ring admitting a nontrivial $*$-projection is nontrivial. -/
theorem IsNontrivialStarProjection.nontrivial {P₁ : A}
    (hP₁ : IsNontrivialStarProjection P₁) : Nontrivial A :=
  ⟨⟨P₁, 0, hP₁.ne_zero⟩⟩

end NontrivialStarProjection

section PeirceProjRing

variable {A : Type*} [Ring A]

/-- The complementary pair of Peirce projections $P_0 = P_1$ and $P_1 = 1 - P_1$ indexed by
$\mathrm{Fin}\, 2$. -/
def peirceProj (P₁ : A) (j : Fin 2) : A := if j = 0 then P₁ else 1 - P₁

theorem peirceProj_def (P₁ : A) (j : Fin 2) :
    peirceProj P₁ j = if j = 0 then P₁ else 1 - P₁ := by rfl

@[simp]
theorem peirceProj_zero (P₁ : A) : peirceProj P₁ 0 = P₁ := by rfl

@[simp]
theorem peirceProj_one (P₁ : A) : peirceProj P₁ 1 = 1 - P₁ := by rfl

/-- The two complementary Peirce projections sum to $1$. -/
theorem peirceProj_zero_add_one (P₁ : A) : peirceProj P₁ 0 + peirceProj P₁ 1 = 1 := by
  simp only [peirceProj_zero, peirceProj_one, add_sub_cancel]

/-- For distinct indices $j \ne k$ in $\mathrm{Fin}\, 2$, the Peirce projections sum to $1$. -/
theorem peirceProj_add_of_ne (P₁ : A) {j k : Fin 2} (hjk : j ≠ k) :
    peirceProj P₁ j + peirceProj P₁ k = 1 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact peirceProj_zero_add_one P₁
  · rw [add_comm]; exact peirceProj_zero_add_one P₁
  · exact absurd rfl hjk

/-- Both Peirce projections belong to the generating triple $\{P_1, 1 - P_1, 1\}$. -/
theorem peirceProj_mem_triple (P₁ : A) (j : Fin 2) :
    peirceProj P₁ j ∈ ({P₁, 1 - P₁, 1} : Set A) := by
  fin_cases j <;> simp

/-- The identity element belongs to the generating triple $\{P_1, 1 - P_1, 1\}$. -/
theorem one_mem_triple (P₁ : A) : (1 : A) ∈ ({P₁, 1 - P₁, 1} : Set A) := by simp

/-- The $(j, k)$-Peirce component $P_j x P_k$ of an element $x \in A$. -/
def peirceComp (P₁ : A) (j k : Fin 2) (x : A) : A :=
  peirceProj P₁ j * x * peirceProj P₁ k

theorem peirceComp_def (P₁ : A) (j k : Fin 2) (x : A) :
    peirceComp P₁ j k x = peirceProj P₁ j * x * peirceProj P₁ k := by rfl

/-- The $(j, k)$-Peirce subspace $A_{jk} = P_j A P_k$ as a subset of $A$. -/
def peirceSet (P₁ : A) (j k : Fin 2) : Set A :=
  {x : A | ∃ a : A, peirceProj P₁ j * a * peirceProj P₁ k = x}

theorem peirceSet_def (P₁ : A) (j k : Fin 2) :
    peirceSet P₁ j k = {x : A | ∃ a : A, peirceProj P₁ j * a * peirceProj P₁ k = x} := by rfl

/-- Every $(j, k)$-Peirce component $P_j x P_k$ belongs to $A_{jk}$. -/
@[simp]
theorem peirceComp_mem_peirceSet (P₁ : A) (j k : Fin 2) (x : A) :
    peirceComp P₁ j k x ∈ peirceSet P₁ j k := ⟨x, rfl⟩

@[simp]
theorem zero_mem_peirceSet (P₁ : A) (j k : Fin 2) : (0 : A) ∈ peirceSet P₁ j k :=
  ⟨0, by simp⟩

/-- Each Peirce subspace $A_{jk}$ is closed under addition. -/
theorem add_mem_peirceSet {P₁ : A} {j k : Fin 2} {x y : A}
    (hx : x ∈ peirceSet P₁ j k) (hy : y ∈ peirceSet P₁ j k) :
    x + y ∈ peirceSet P₁ j k := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, by simp [mul_add, add_mul]⟩

/-- Each Peirce subspace $A_{jk}$ is closed under negation. -/
theorem neg_mem_peirceSet {P₁ : A} {j k : Fin 2} {x : A} (hx : x ∈ peirceSet P₁ j k) :
    -x ∈ peirceSet P₁ j k := by
  rcases hx with ⟨a, rfl⟩; exact ⟨-a, by simp⟩

/-- Each Peirce subspace $A_{jk}$ is closed under subtraction. -/
theorem sub_mem_peirceSet {P₁ : A} {j k : Fin 2} {x y : A}
    (hx : x ∈ peirceSet P₁ j k) (hy : y ∈ peirceSet P₁ j k) :
    x - y ∈ peirceSet P₁ j k := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨a - b, by simp [mul_sub, sub_mul]⟩

/-- Multiplication maps $A_{jk} \times A_{kl}$ into $A_{jl}$. -/
theorem mul_mem_peirceSet {P₁ : A} {j k l : Fin 2} {x y : A}
    (hx : x ∈ peirceSet P₁ j k) (hy : y ∈ peirceSet P₁ k l) :
    x * y ∈ peirceSet P₁ j l := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨a * peirceProj P₁ k * peirceProj P₁ k * b, by simp only [mul_assoc]⟩

/-- Every element $x \in A$ decomposes as the sum of its four Peirce components. -/
theorem eq_sum_peirceComp (P₁ : A) (x : A) :
    x = peirceComp P₁ 0 0 x + peirceComp P₁ 0 1 x + peirceComp P₁ 1 0 x + peirceComp P₁ 1 1 x := by
  have h01 : peirceProj P₁ 0 + peirceProj P₁ 1 = 1 := peirceProj_zero_add_one P₁
  calc
    x = 1 * x * 1 := by simp
    _ = (peirceProj P₁ 0 + peirceProj P₁ 1) * x * (peirceProj P₁ 0 + peirceProj P₁ 1) := by
      rw [h01]
    _ = peirceComp P₁ 0 0 x + peirceComp P₁ 0 1 x + peirceComp P₁ 1 0 x +
        peirceComp P₁ 1 1 x := by
      simp only [peirceComp, add_mul, mul_add]; abel

end PeirceProjRing

section PeirceProjComplex

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Each Peirce subspace $A_{jk}$ in a complex algebra is closed under complex scalar
multiplication. -/
theorem smul_mem_peirceSet {P₁ : A} {j k : Fin 2} (c : ℂ) {x : A}
    (hx : x ∈ peirceSet P₁ j k) : c • x ∈ peirceSet P₁ j k := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨c • a, by rw [mul_smul_comm, smul_mul_assoc]⟩

end PeirceProjComplex

section PeirceStarProjection

variable {A : Type*} [Ring A] [Star A]

/-- Both Peirce projections of a nontrivial $*$-projection are nonzero. -/
theorem peirceProj_ne_zero {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁) (j : Fin 2) :
    peirceProj P₁ j ≠ 0 := by
  fin_cases j
  · exact hP₁.ne_zero
  · exact hP₁.one_sub_ne_zero

/-- Each Peirce projection associated with a $*$-projection is idempotent. -/
theorem peirceProj_mul_self {P₁ : A} (hP₁ : IsStarProjection P₁) (j : Fin 2) :
    peirceProj P₁ j * peirceProj P₁ j = peirceProj P₁ j := by
  fin_cases j
  · exact hP₁.isIdempotentElem.eq
  · exact hP₁.isIdempotentElem.one_sub.eq

/-- Distinct Peirce projections associated with a $*$-projection are mutually orthogonal. -/
theorem peirceProj_mul_of_ne {P₁ : A} (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k) :
    peirceProj P₁ j * peirceProj P₁ k = 0 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact hP₁.mul_one_sub_self
  · exact hP₁.one_sub_mul_self
  · exact absurd rfl hjk

@[simp, grind =]
theorem mem_peirceSet_iff {P₁ : A} (hP₁ : IsStarProjection P₁) {j k : Fin 2} {x : A} :
    x ∈ peirceSet P₁ j k ↔ peirceProj P₁ j * x * peirceProj P₁ k = x := by
  constructor
  · rintro ⟨a, rfl⟩
    calc
      peirceProj P₁ j * (peirceProj P₁ j * a * peirceProj P₁ k) * peirceProj P₁ k =
          (peirceProj P₁ j * peirceProj P₁ j) * a * (peirceProj P₁ k * peirceProj P₁ k) := by
        simp only [mul_assoc]
      _ = peirceProj P₁ j * a * peirceProj P₁ k := by
        rw [peirceProj_mul_self hP₁ j, peirceProj_mul_self hP₁ k]
  · exact fun hx ↦ ⟨x, hx⟩

/-- Every Peirce projection belongs to its own diagonal Peirce subspace $A_{jj}$. -/
theorem peirceProj_mem_peirceSet {P₁ : A} (hP₁ : IsStarProjection P₁) (j : Fin 2) :
    peirceProj P₁ j ∈ peirceSet P₁ j j := by
  rw [mem_peirceSet_iff hP₁, peirceProj_mul_self hP₁, peirceProj_mul_self hP₁]

/-- Taking the $(j, k)$-Peirce component fixes elements of $A_{jk}$. -/
theorem peirceComp_of_mem_peirceSet {P₁ : A} (hP₁ : IsStarProjection P₁) {j k : Fin 2} {x : A}
    (hx : x ∈ peirceSet P₁ j k) : peirceComp P₁ j k x = x :=
  (mem_peirceSet_iff hP₁).mp hx

/-- Left multiplication by $P_j$ fixes elements of $A_{jk}$. -/
theorem peirceProj_mul_of_mem_peirceSet_eq_self {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} {x : A} (hx : x ∈ peirceSet P₁ j k) : peirceProj P₁ j * x = x := by
  rcases hx with ⟨a, rfl⟩
  rw [← mul_assoc, ← mul_assoc, peirceProj_mul_self hP₁ j]

/-- Left multiplication by $P_j$ annihilates elements of $A_{kl}$ whenever $j \ne k$. -/
theorem peirceProj_mul_of_mem_peirceSet_of_ne {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k l : Fin 2} (hjk : j ≠ k) {x : A} (hx : x ∈ peirceSet P₁ k l) :
    peirceProj P₁ j * x = 0 := by
  rcases hx with ⟨a, rfl⟩
  rw [← mul_assoc, ← mul_assoc, peirceProj_mul_of_ne hP₁ hjk, zero_mul, zero_mul]

/-- Right multiplication by $P_k$ fixes elements of $A_{jk}$. -/
theorem mul_peirceProj_of_mem_peirceSet_eq_self {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} {x : A} (hx : x ∈ peirceSet P₁ j k) : x * peirceProj P₁ k = x := by
  rcases hx with ⟨a, rfl⟩
  rw [mul_assoc, peirceProj_mul_self hP₁ k]

/-- Right multiplication by $P_l$ annihilates elements of $A_{jk}$ whenever $k \ne l$. -/
theorem mul_peirceProj_of_mem_peirceSet_of_ne {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k l : Fin 2} (hkl : k ≠ l) {x : A} (hx : x ∈ peirceSet P₁ j k) :
    x * peirceProj P₁ l = 0 := by
  rcases hx with ⟨a, rfl⟩
  rw [mul_assoc, peirceProj_mul_of_ne hP₁ hkl, mul_zero]

/-- Products across mismatched Peirce indices vanish: if $x \in A_{jk}$, $y \in A_{lm}$, and
$k \ne l$, then $x y = 0$. -/
theorem mul_eq_zero_of_mem_peirceSet_of_ne {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k l m : Fin 2} (hkl : k ≠ l) {x y : A}
    (hx : x ∈ peirceSet P₁ j k) (hy : y ∈ peirceSet P₁ l m) : x * y = 0 := by
  rw [← mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hx, mul_assoc,
    peirceProj_mul_of_mem_peirceSet_of_ne hP₁ hkl hy, mul_zero]

end PeirceStarProjection

section PeirceStarRing

variable {A : Type*} [Ring A] [StarRing A]

/-- If $P_1$ is a nontrivial $*$-projection, then so is $1 - P_1$. -/
theorem IsNontrivialStarProjection.one_sub {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁) :
    IsNontrivialStarProjection (1 - P₁) :=
  ⟨hP₁.isStarProjection.one_sub, hP₁.one_sub_ne_zero,
    by simpa only [sub_sub_cancel] using hP₁.ne_zero⟩

/-- Both Peirce projections associated with a $*$-projection $P_1$ are $*$-projections. -/
theorem isStarProjection_peirceProj {P₁ : A} (hP₁ : IsStarProjection P₁) (j : Fin 2) :
    IsStarProjection (peirceProj P₁ j) := by
  fin_cases j
  · exact hP₁
  · exact hP₁.one_sub

/-- The `star` operation maps the $(j, k)$-Peirce subspace $A_{jk}$ into $A_{kj}$. -/
theorem star_mem_peirceSet {P₁ : A} {j k : Fin 2} {x : A} (hP₁ : IsStarProjection P₁)
    (hx : x ∈ peirceSet P₁ j k) : star x ∈ peirceSet P₁ k j := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨star a, ?_⟩
  rw [star_mul, star_mul, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq,
    (isStarProjection_peirceProj hP₁ k).isSelfAdjoint.star_eq, mul_assoc]

/-- Set-image form of Peirce involution reversal: $*(A_{jk}) \subseteq A_{kj}$. -/
theorem star_image_peirceSet_subset {P₁ : A} (hP₁ : IsStarProjection P₁) (j k : Fin 2) :
    star '' peirceSet P₁ j k ⊆ peirceSet P₁ k j := by
  rintro _ ⟨x, hx, rfl⟩
  exact star_mem_peirceSet hP₁ hx

private lemma starLie_peirceProj_of_mem_offDiag_same {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} {c : A} (hc : c ∈ peirceSet P₁ k j) :
    starLie c (peirceProj P₁ j) = c - star c := by
  have hsc : star c ∈ peirceSet P₁ j k := star_mem_peirceSet hP₁ hc
  rw [starLie_def, mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hc,
    peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hsc]

private lemma starLie_peirceProj_of_mem_offDiag_diff {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {c : A} (hc : c ∈ peirceSet P₁ j k) :
    starLie c (peirceProj P₁ j) = 0 := by
  have hsc : star c ∈ peirceSet P₁ k j := star_mem_peirceSet hP₁ hc
  rw [starLie_def, mul_peirceProj_of_mem_peirceSet_of_ne hP₁ hjk.symm hc,
    peirceProj_mul_of_mem_peirceSet_of_ne hP₁ hjk hsc, sub_zero]

private lemma starLie_sub_star_peirceProj_idempotent {P₁ : A} (hP₁ : IsStarProjection P₁)
    {j k : Fin 2} (hjk : j ≠ k) {c : A} (hc : c ∈ peirceSet P₁ k j) :
    starLie (c - star c) (peirceProj P₁ j) = c - star c := by
  rw [starLie_sub_left, starLie_peirceProj_of_mem_offDiag_same hP₁ hc,
    starLie_peirceProj_of_mem_offDiag_diff hP₁ hjk (star_mem_peirceSet hP₁ hc), sub_zero]

/-- For $3 \le n$ and $j \ne k$, evaluating $p_{n_*}(P_j, x, P_j, \dots, P_j)$ extracts
$-P_k x P_j + (P_k x P_j)^*$. -/
theorem starLiePoly_starLieTuple_peirceProj_self {P₁ : A} {n : ℕ} (hn : 3 ≤ n)
    (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k) (x : A) :
    starLiePoly n (starLieTuple n (peirceProj P₁ j) x (peirceProj P₁ j)) =
      -peirceComp P₁ k j x + star (peirceComp P₁ k j x) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : 2 ≤ 2 := le_rfl
    have hsum : peirceProj P₁ j + peirceProj P₁ k = 1 := peirceProj_add_of_ne P₁ hjk
    have hstep2 : starLie (peirceProj P₁ j) x = peirceComp P₁ j k x - peirceComp P₁ k j x := by
      calc
        starLie (peirceProj P₁ j) x =
            peirceProj P₁ j * x * 1 - 1 * x * peirceProj P₁ j := by
          rw [starLie_def, (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq, mul_one,
            one_mul]
        _ = peirceProj P₁ j * x * (peirceProj P₁ j + peirceProj P₁ k) -
              (peirceProj P₁ j + peirceProj P₁ k) * x * peirceProj P₁ j := by rw [hsum]
        _ = peirceComp P₁ j k x - peirceComp P₁ k j x := by
          simp only [peirceComp, mul_add, add_mul]; abel
    rw [starLiePoly_starLieTuple_succ h2, starLiePoly_starLieTuple_two, hstep2, starLie_sub_left,
      starLie_peirceProj_of_mem_offDiag_diff hP₁ hjk (peirceComp_mem_peirceSet P₁ j k x),
      starLie_peirceProj_of_mem_offDiag_same hP₁ (peirceComp_mem_peirceSet P₁ k j x),
      zero_sub, neg_sub, sub_eq_neg_add, add_comm]
  | succ m hm ih =>
    have hm2 : 2 ≤ m := by omega
    have hneg : -peirceComp P₁ k j x ∈ peirceSet P₁ k j :=
      neg_mem_peirceSet (peirceComp_mem_peirceSet P₁ k j x)
    have heq : -peirceComp P₁ k j x + star (peirceComp P₁ k j x) =
        (-peirceComp P₁ k j x) - star (-peirceComp P₁ k j x) := by rw [star_neg, sub_neg_eq_add]
    rw [starLiePoly_starLieTuple_succ hm2, ih, heq,
      starLie_sub_star_peirceProj_idempotent hP₁ hjk hneg]

/-- For $3 \le n$, $j \ne k$, and $d \in A_{kj}$, evaluating $p_{n_*}(d, x, P_j, \dots, P_j)$
extracts $d (P_j x P_j) - (d (P_j x P_j))^*$. -/
theorem starLiePoly_starLieTuple_offDiag_peirceProj {P₁ : A} {n : ℕ} (hn : 3 ≤ n)
    (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k) {d : A} (hd : d ∈ peirceSet P₁ k j)
    (x : A) :
    starLiePoly n (starLieTuple n d x (peirceProj P₁ j)) =
      d * peirceComp P₁ j j x - star (d * peirceComp P₁ j j x) := by
  have hprod : d * peirceComp P₁ j j x ∈ peirceSet P₁ k j :=
    mul_mem_peirceSet hd (peirceComp_mem_peirceSet P₁ j j x)
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : 2 ≤ 2 := le_rfl
    have hsd : star d ∈ peirceSet P₁ j k := star_mem_peirceSet hP₁ hd
    have h1 : d * x * peirceProj P₁ j = d * peirceComp P₁ j j x := by
      calc
        d * x * peirceProj P₁ j = (d * peirceProj P₁ j) * x * peirceProj P₁ j := by
          rw [mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hd]
        _ = d * peirceComp P₁ j j x := by simp only [peirceComp, mul_assoc]
    have h2' : x * star d * peirceProj P₁ j = 0 := by
      rw [mul_assoc, mul_peirceProj_of_mem_peirceSet_of_ne hP₁ hjk.symm hsd, mul_zero]
    have h3 : peirceProj P₁ j * star (d * x) = star (d * peirceComp P₁ j j x) := by
      calc
        peirceProj P₁ j * star (d * x) = peirceProj P₁ j * star x * (peirceProj P₁ j * star d) := by
          rw [star_mul, peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hsd, mul_assoc]
        _ = (peirceProj P₁ j * star x * peirceProj P₁ j) * star d := by simp only [mul_assoc]
        _ = star (d * peirceComp P₁ j j x) := by
          simp only [peirceComp, star_mul,
            (isStarProjection_peirceProj hP₁ j).isSelfAdjoint.star_eq, mul_assoc]
    have h4 : peirceProj P₁ j * star (x * star d) = 0 := by
      rw [star_mul, star_star, ← mul_assoc, peirceProj_mul_of_mem_peirceSet_of_ne hP₁ hjk hd,
        zero_mul]
    rw [starLiePoly_starLieTuple_succ h2, starLiePoly_starLieTuple_two, starLie_def, starLie_def,
      sub_mul, star_sub, mul_sub, h1, h2', h3, h4, sub_zero, sub_zero]
  | succ m hm ih =>
    have hm2 : 2 ≤ m := by omega
    rw [starLiePoly_starLieTuple_succ hm2, ih,
      starLie_sub_star_peirceProj_idempotent hP₁ hjk hprod]

/-- For $3 \le n$, $j \ne k$, $a \in A_{jk}$, and $b \in A_{kk}$, evaluating
$p_{n_*}(a, b, P_k, \dots, P_k)$ yields $a b - (a b)^*$. -/
theorem starLiePoly_starLieTuple_offDiag_mul_diag {P₁ : A} {n : ℕ} (hn : 3 ≤ n)
    (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ k k) :
    starLiePoly n (starLieTuple n a b (peirceProj P₁ k)) = a * b - star (a * b) := by
  rw [starLiePoly_starLieTuple_offDiag_peirceProj hn hP₁ hjk.symm ha b,
    peirceComp_of_mem_peirceSet hP₁ hb]

/-- For $3 \le n$, $j \ne k$, $a \in A_{jj}$, and $b \in A_{jk}$, evaluating
$p_{n_*}(a, b, P_k, \dots, P_k)$ yields $a b - (a b)^*$. -/
theorem starLiePoly_starLieTuple_diag_mul_offDiag {P₁ : A} {n : ℕ} (hn : 3 ≤ n)
    (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j j) (hb : b ∈ peirceSet P₁ j k) :
    starLiePoly n (starLieTuple n a b (peirceProj P₁ k)) = a * b - star (a * b) := by
  have hab : a * b ∈ peirceSet P₁ j k := mul_mem_peirceSet ha hb
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : 2 ≤ 2 := le_rfl
    have hbsa : b * star a = 0 :=
      mul_eq_zero_of_mem_peirceSet_of_ne hP₁ hjk.symm hb (star_mem_peirceSet hP₁ ha)
    have hlie : starLie a b = a * b := by rw [starLie_def, hbsa, sub_zero]
    rw [starLiePoly_starLieTuple_succ h2, starLiePoly_starLieTuple_two, hlie,
      starLie_peirceProj_of_mem_offDiag_same hP₁ hab]
  | succ m hm ih =>
    have hm2 : 2 ≤ m := by omega
    rw [starLiePoly_starLieTuple_succ hm2, ih,
      starLie_sub_star_peirceProj_idempotent hP₁ hjk.symm hab]

/-- For $j \ne k$, $a \in A_{jk}$, and $b \in A_{kj}$, the binary $*$-Lie product $[a, b]_*$
reduces to $a b$. -/
theorem starLie_offDiag_mul_offDiag {P₁ : A} (hP₁ : IsStarProjection P₁) {j k : Fin 2}
    (hjk : j ≠ k) {a b : A} (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ k j) :
    starLie a b = a * b := by
  rw [starLie_def, mul_eq_zero_of_mem_peirceSet_of_ne hP₁ hjk hb (star_mem_peirceSet hP₁ ha),
    sub_zero]

/-- For $3 \le n$, $j \ne k$, $a \in A_{jk}$, and $b \in A_{kj}$, evaluating
$p_{n_*}(a, b, P_j, \dots, P_j)$ yields $2^{n-3}(a b - (a b)^*)$. -/
theorem starLiePoly_starLieTuple_offDiag_mul_offDiag {P₁ : A} {n : ℕ} (hn : 3 ≤ n)
    (hP₁ : IsStarProjection P₁) {j k : Fin 2} (hjk : j ≠ k) {a b : A}
    (ha : a ∈ peirceSet P₁ j k) (hb : b ∈ peirceSet P₁ k j) :
    starLiePoly n (starLieTuple n a b (peirceProj P₁ j)) =
      (2 ^ (n - 3)) • (a * b - star (a * b)) := by
  have hab : a * b ∈ peirceSet P₁ j j := mul_mem_peirceSet ha hb
  have hsab : star (a * b) ∈ peirceSet P₁ j j := star_mem_peirceSet hP₁ hab
  have hstep : starLie (a * b - star (a * b)) (peirceProj P₁ j) =
      (2 : ℕ) • (a * b - star (a * b)) := by
    rw [starLie_def, sub_mul, star_sub, star_star, mul_sub,
      mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hab,
      mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hsab,
      peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hsab,
      peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hab, two_nsmul]
    abel
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : 2 ≤ 2 := le_rfl
    rw [starLiePoly_starLieTuple_succ h2, starLiePoly_starLieTuple_two,
      starLie_offDiag_mul_offDiag hP₁ hjk ha hb, starLie_def,
      mul_peirceProj_of_mem_peirceSet_eq_self hP₁ hab,
      peirceProj_mul_of_mem_peirceSet_eq_self hP₁ hsab, Nat.sub_self, pow_zero, one_nsmul]
  | succ m hm ih =>
    have hm2 : 2 ≤ m := by omega
    have hsub : m + 1 - 3 = (m - 3) + 1 := by omega
    have hnsmul : ∀ (r : ℕ) (u v : A), starLie (r • u) v = r • starLie u v := by
      intro r u v
      induction r with
      | zero => simp
      | succ r ihr => rw [succ_nsmul, starLie_add_left, ihr, ← succ_nsmul]
    rw [starLiePoly_starLieTuple_succ hm2, ih, hnsmul, hstep, ← mul_nsmul', hsub, pow_succ,
      mul_comm]

end PeirceStarRing

end StarRing

end Papers.arxiv_2108_00025
