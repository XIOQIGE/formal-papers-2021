module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munesh Kumari, Jagmohan Tanti, "On the role
   of the Fibonacci matrix as key in modified ECC", arXiv:2112.11013 (v1),
   https://arxiv.org/abs/2112.11013. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.MultinacciMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Preliminaries: Elliptic Curves over $\mathbb{F}_p$ and Generalized Fibonacci Matrices

This module formalizes the preliminary definitions and algebraic properties from Section 2 of
Munesh Kumari and Jagmohan Tanti, *"On the role of the Fibonacci matrix as key in modified ECC"*
(`arXiv:2112.11013v1`), recalling the reusable bidirectional multinacci sequence and matrix theory
from `PaperLib.Algebra.LinearRecurrence.MultinacciMatrix`.

## Main declarations

* `Papers.arxiv_2112_11013.ellipticCurve`: the short Weierstrass curve
  $E_{\mathbb{F}_p}(a, b) : y^2 = x^3 + ax + b$ over $\mathbb{F}_p = \mathrm{ZMod}\ p$.
* `Papers.arxiv_2112_11013.equation_ellipticCurve_iff`: characterization of affine points on
  $E_{\mathbb{F}_p}(a, b)$ by $y^2 = x^3 + ax + b$.
* `Papers.arxiv_2112_11013.discr_ellipticCurve`,
  `Papers.arxiv_2112_11013.isElliptic_ellipticCurve`,
  `Papers.arxiv_2112_11013.not_isElliptic_zmod_two`: discriminant formula
  $\Delta = -16(4a^3 + 27b^2)$, nonsingularity for primes $p \ne 2$ with $4a^3 + 27b^2 \ne 0$,
  and counterexample at $p = 2$ showing why $p \ne 2$ is necessary.
* `Papers.arxiv_2112_11013.ellipticCurvePointEquiv`: equivalence between the group of points on
  $E_{\mathbb{F}_p}(a, b)$ and affine solutions $(x, y) \in \mathbb{F}_p^2$ to
  $y^2 = x^3 + ax + b$ together with the point at infinity $\mathcal{O}$.
* `Papers.arxiv_2112_11013.negY_ellipticCurve`,
  `Papers.arxiv_2112_11013.neg_some_ellipticCurve`: point negation $-(x, y) = (x, -y)$ in the
  additive abelian group $E_{\mathbb{F}_p}(a, b)$.
* `Papers.arxiv_2112_11013.fibInitMatrix`, `Papers.arxiv_2112_11013.fibInitMatrixInv`,
  `Papers.arxiv_2112_11013.fibInitGL`, `Papers.arxiv_2112_11013.det_fibInitMatrix`: the initial
  $n \times n$ generalized Fibonacci matrix $F_n$, its explicit two-sided inverse, its unit in
  $\mathrm{GL}_n(R)$, and its determinant $(-1)^{n-1}$.
* `Papers.arxiv_2112_11013.multinacci`: the bidirectional generalized Fibonacci (multinacci)
  sequence $(t_k)_{k \in \mathbb{Z}}$ of order $n$, together with initial conditions, forward and
  backward recurrences, uniqueness, and $n = 2$ (Fibonacci) and $n = 3$ (tribonacci)
  specializations.
* `Papers.arxiv_2112_11013.genFibMatrix`: the generalized Fibonacci matrix $F_n^k$ of order $n$
  for $k \in \mathbb{Z}$, column formulas, $n = 2$ specialization, identification with the integer
  matrix power $(F_n)^k$ in $\mathrm{GL}_n(R)$, group exponent laws, direct inverse
  $(F_n^k)^{-1} = F_n^{-k}$, and determinant $\det(F_n^k) = (-1)^{|k|(n-1)}$.

## Source correspondence

* Section 2.1, Definition 2.1 and Eq. (2.1): `ellipticCurve`,
  `equation_ellipticCurve_iff`, `discr_ellipticCurve`, `isElliptic_ellipticCurve`,
  `not_isElliptic_zmod_two`, `ellipticCurvePointEquiv`, `negY_ellipticCurve`,
  `neg_some_ellipticCurve`.
* Section 2.2, Definition 2.2, Eq. (2.2)–(2.3) (`\label{n^{th}term}`): `multinacci`,
  `multinacci_of_lt_pred`, `multinacci_pred`, `multinacci_add_order`, `multinacci_neg_recurrence`,
  `multinacci_unique`, `multinacci_two_natCast`, `multinacci_three_zero`, `multinacci_three_one`,
  `multinacci_three_two`, `multinacci_three_add_three`.
* Section 2.2, Eqs. (2.4)–(2.6) (): `fibInitMatrix`,
  `fibInitMatrixInv`, `fibInitGL`, `det_fibInitMatrix`, `genFibMatrix`, `genFibMatrix_col_zero`,
  `genFibMatrix_col_one`, `genFibMatrix_col_last`, `genFibMatrix_two`,
  `genFibMatrix_eq_fibInitGL_zpow`, `genFibMatrix_zero`, `genFibMatrix_one`,
  `genFibMatrix_natCast`, `genFibMatrix_add`, `genFibMatrix_mul_neg`, `genFibMatrix_neg_mul`,
  `inv_genFibMatrix`, `det_genFibMatrix`, `det_genFibMatrix_natCast`, `isUnit_det_genFibMatrix`,
  `det_genFibMatrix_ne_zero`.

## Formalization Notes

* Section 2.1, Definition 2.1 (`MuneshECC20.tex:72-78`): omits the condition $p \ne 2$; at $p = 2$,
  $(a, b) = (0, 1)$ satisfies $4a^3 + 27b^2 \ne 0$ in $\mathbb{F}_2$ while $y^2 = x^3 + 1$ has
  discriminant $0$ and singular point $(0, 1)$ (`not_isElliptic_zmod_two`). See
  `README.md#formalization-notes`.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2112_11013

/-! ## Section 2.1: Elliptic Curves over $\mathbb{F}_p$ -/

/-- The short Weierstrass curve $E_{\mathbb{F}_p}(a, b)$ over $\mathbb{F}_p = \mathrm{ZMod}\ p$
defined by the equation $y^2 = x^3 + ax + b$, with Weierstrass coefficients
$a_1 = a_2 = a_3 = 0$, $a_4 = a$, and $a_6 = b$. -/
@[expose]
def ellipticCurve {p : ℕ} (a b : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- Defining equation for `ellipticCurve`. -/
theorem ellipticCurve_def {p : ℕ} (a b : ZMod p) :
    ellipticCurve a b = ⟨0, 0, 0, a, b⟩ := by
  rfl

/-- The coefficient $a_1$ of `ellipticCurve a b` is $0$. -/
@[simp, grind =]
theorem ellipticCurve_a₁ {p : ℕ} (a b : ZMod p) : (ellipticCurve a b).a₁ = 0 := by
  rfl

/-- The coefficient $a_2$ of `ellipticCurve a b` is $0$. -/
@[simp, grind =]
theorem ellipticCurve_a₂ {p : ℕ} (a b : ZMod p) : (ellipticCurve a b).a₂ = 0 := by
  rfl

/-- The coefficient $a_3$ of `ellipticCurve a b` is $0$. -/
@[simp, grind =]
theorem ellipticCurve_a₃ {p : ℕ} (a b : ZMod p) : (ellipticCurve a b).a₃ = 0 := by
  rfl

/-- The coefficient $a_4$ of `ellipticCurve a b` is $a$. -/
@[simp, grind =]
theorem ellipticCurve_a₄ {p : ℕ} (a b : ZMod p) : (ellipticCurve a b).a₄ = a := by
  rfl

/-- The coefficient $a_6$ of `ellipticCurve a b` is $b$. -/
@[simp, grind =]
theorem ellipticCurve_a₆ {p : ℕ} (a b : ZMod p) : (ellipticCurve a b).a₆ = b := by
  rfl

/-- A pair $(x, y) \in \mathbb{F}_p^2$ satisfies the affine Weierstrass equation of
$E_{\mathbb{F}_p}(a, b)$ if and only if $y^2 = x^3 + ax + b$. -/
@[simp, grind =]
theorem equation_ellipticCurve_iff {p : ℕ} (a b x y : ZMod p) :
    (ellipticCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp

/-- The discriminant $\Delta$ of the short Weierstrass curve $E_{\mathbb{F}_p}(a, b)$ equals
$-16(4a^3 + 27b^2)$. -/
theorem discr_ellipticCurve {p : ℕ} (a b : ZMod p) :
    (ellipticCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ellipticCurve_a₁, ellipticCurve_a₂, ellipticCurve_a₃, ellipticCurve_a₄,
    ellipticCurve_a₆]
  ring

/-- Counterexample showing why $p \ne 2$ is necessary in Section 2.1, Definition 2.1: over
$\mathbb{F}_2$, the parameters $(a, b) = (0, 1)$ satisfy $4a^3 + 27b^2 \ne 0$, yet the short
Weierstrass curve $y^2 = x^3 + 1$ has vanishing discriminant and is singular at $(0, 1)$. -/
theorem not_isElliptic_zmod_two :
    Nat.Prime 2 ∧
      4 * (0 : ZMod 2) ^ 3 + 27 * (1 : ZMod 2) ^ 2 ≠ 0 ∧
      ¬ (ellipticCurve (0 : ZMod 2) 1).IsElliptic ∧
      (ellipticCurve (0 : ZMod 2) 1).Equation 0 1 ∧
      ¬ (ellipticCurve (0 : ZMod 2) 1).Nonsingular 0 1 := by
  refine ⟨Nat.prime_two, by decide, ?_, by rw [equation_ellipticCurve_iff]; decide, ?_⟩
  · rw [WeierstrassCurve.isElliptic_iff, discr_ellipticCurve]
    have h0 : (-16 : ZMod 2) * (4 * (0 : ZMod 2) ^ 3 + 27 * (1 : ZMod 2) ^ 2) = 0 := by decide
    rw [h0]
    exact not_isUnit_zero
  · rw [WeierstrassCurve.Affine.nonsingular_iff]
    rintro ⟨_, hdx | hdy⟩
    · exact hdx (by simp)
    · exact hdy (by decide)

/-- For an odd prime $p \ne 2$ and parameters $a, b \in \mathbb{F}_p$ satisfying
$4a^3 + 27b^2 \ne 0$, the curve $E_{\mathbb{F}_p}(a, b)$ is a nonsingular elliptic curve. -/
theorem isElliptic_ellipticCurve {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (ellipticCurve a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, discr_ellipticCurve, isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ hΔ
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
    · exact (Fact.out : Nat.Prime 1).ne_one rfl
    · exact hp2 rfl
  have h16 : (-16 : ZMod p) = -(2 : ZMod p) ^ 4 := by ring
  rw [h16, neg_ne_zero]
  exact pow_ne_zero 4 h2

/-- When $p \ne 2$ is prime and $4a^3 + 27b^2 \ne 0$ in $\mathbb{F}_p$, a point $(x, y)$ on
$E_{\mathbb{F}_p}(a, b)$ is nonsingular if and only if $y^2 = x^3 + ax + b$. -/
theorem nonsingular_ellipticCurve_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x y : ZMod p) :
    (ellipticCurve a b).Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  let _ : (ellipticCurve a b).IsElliptic := isElliptic_ellipticCurve hp2 hΔ
  rw [← (ellipticCurve a b).equation_iff_nonsingular, equation_ellipticCurve_iff]

/-- Equivalence between the rational points of the elliptic curve $E_{\mathbb{F}_p}(a, b)$ and
the affine solutions $\{(x, y) \in \mathbb{F}_p^2 \mid y^2 = x^3 + ax + b\}$ adjoined with a single
point at infinity $\mathcal{O}$ (`0` / `none`). -/
@[expose]
def ellipticCurvePointEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (ellipticCurve a b).Point ≃
      WithZero {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b} :=
  let _ : (ellipticCurve a b).IsElliptic := isElliptic_ellipticCurve hp2 hΔ
  (ellipticCurve a b).pointEquiv.trans
    (Equiv.subtypeEquivProp (by
      ext xy
      exact equation_ellipticCurve_iff a b xy.1 xy.2)).optionCongr

/-- Under `ellipticCurvePointEquiv`, the identity element $0 = \mathcal{O}$ (the point at infinity)
maps to `0` (`none`). -/
@[simp]
theorem ellipticCurvePointEquiv_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ellipticCurvePointEquiv hp2 hΔ 0 = 0 := by
  rfl

/-- Under `ellipticCurvePointEquiv`, the constructor `.zero` (the point at infinity $\mathcal{O}$)
maps to `none`. -/
@[simp]
theorem ellipticCurvePointEquiv_pointZero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ellipticCurvePointEquiv hp2 hΔ .zero = none := by
  rfl

/-- Under `ellipticCurvePointEquiv`, a nonsingular affine point `.some x y h` maps to the pair
$(x, y)$ satisfying $y^2 = x^3 + ax + b$. -/
@[simp]
theorem ellipticCurvePointEquiv_some {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x y : ZMod p)
    (h : (ellipticCurve a b).Nonsingular x y) :
    ellipticCurvePointEquiv hp2 hΔ (.some x y h) =
      .some ⟨⟨x, y⟩, (equation_ellipticCurve_iff a b x y).mp h.1⟩ := by
  rfl

/-- Under `ellipticCurvePointEquiv.symm`, `0` (`none`) maps to the point at infinity
$0 = \mathcal{O}$. -/
@[simp]
theorem ellipticCurvePointEquiv_symm_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (ellipticCurvePointEquiv hp2 hΔ).symm 0 = 0 := by
  rfl

/-- Under `ellipticCurvePointEquiv.symm`, an affine solution $(x, y)$ to $y^2 = x^3 + ax + b$ maps
to the corresponding affine point on $E_{\mathbb{F}_p}(a, b)$. -/
@[simp]
theorem ellipticCurvePointEquiv_symm_some {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x y : ZMod p)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    (ellipticCurvePointEquiv hp2 hΔ).symm (.some ⟨⟨x, y⟩, h⟩) =
      .some x y ((nonsingular_ellipticCurve_iff hp2 hΔ x y).mpr h) := by
  rfl

/-- On $E_{\mathbb{F}_p}(a, b)$, the negated $y$-coordinate `negY x y` is simply $-y$. -/
@[grind =]
theorem negY_ellipticCurve {p : ℕ} (a b x y : ZMod p) :
    (ellipticCurve a b).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

/-- Negating the $y$-coordinate preserves nonsingularity on $E_{\mathbb{F}_p}(a, b)$. -/
theorem nonsingular_neg_ellipticCurve {p : ℕ} {a b x y : ZMod p} :
    (ellipticCurve a b).Nonsingular x (-y) ↔ (ellipticCurve a b).Nonsingular x y := by
  simpa only [negY_ellipticCurve] using (ellipticCurve a b).nonsingular_neg x y

/-- In the additive abelian group of points on $E_{\mathbb{F}_p}(a, b)$, the inverse (negation) of
an affine point $P = (x, y)$ is $-P = (x, -y)$. -/
theorem neg_some_ellipticCurve {p : ℕ} {a b x y : ZMod p}
    (h : (ellipticCurve a b).Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y) (nonsingular_neg_ellipticCurve.mpr h) := by
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨rfl, negY_ellipticCurve a b x y⟩

/-! ## Section 2.2: Generalized Fibonacci (Multinacci) Sequence and Matrix $F_n^k$ -/

/-- The initial generalized Fibonacci matrix $F_n$ of order $n$ over a commutative ring $R$. -/
abbrev fibInitMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  LinearRecurrence.multinacciInitMatrix n R

/-- The explicit inverse matrix $F_n^{-1}$ of `fibInitMatrix n R`. -/
abbrev fibInitMatrixInv (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  LinearRecurrence.multinacciInitMatrixInv n R

/-- The initial generalized Fibonacci matrix $F_n$ bundled in $\mathrm{GL}_n(R)$. -/
abbrev fibInitGL (n : ℕ) (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin n) R :=
  LinearRecurrence.multinacciInitGL n R

/-- Right-inverse identity $F_n F_n^{-1} = I_n$. -/
theorem fibInitMatrix_mul_fibInitMatrixInv (n : ℕ) (R : Type*) [CommRing R] :
    fibInitMatrix n R * fibInitMatrixInv n R = 1 :=
  LinearRecurrence.multinacciInitMatrix_mul_inv n R

/-- Left-inverse identity $F_n^{-1} F_n = I_n$. -/
theorem fibInitMatrixInv_mul_fibInitMatrix (n : ℕ) (R : Type*) [CommRing R] :
    fibInitMatrixInv n R * fibInitMatrix n R = 1 :=
  LinearRecurrence.multinacciInitMatrixInv_mul n R

/-- For $n > 0$, the determinant of the initial generalized Fibonacci matrix $F_n$ is
$\det(F_n) = (-1)^{n-1}$. -/
theorem det_fibInitMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    (fibInitMatrix n R).det = (-1 : R) ^ (n - 1) :=
  LinearRecurrence.det_multinacciInitMatrix hn R

/-- The bidirectional generalized Fibonacci (multinacci) sequence $(t_k)_{k \in \mathbb{Z}}$ of
order $n$. -/
abbrev multinacci (n : ℕ) (k : ℤ) : ℤ :=
  LinearRecurrence.multinacci n k

/-- Initial conditions $t_0 = t_1 = \dots = t_{n-2} = 0$ for the generalized Fibonacci sequence of
order $n$. -/
theorem multinacci_of_lt_pred {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    multinacci n (i : ℤ) = 0 :=
  LinearRecurrence.multinacci_of_lt_pred hi

/-- Initial condition $t_{n-1} = 1$ for the generalized Fibonacci sequence of positive order $n$. -/
theorem multinacci_pred {n : ℕ} (hn : 0 < n) :
    multinacci n ((n : ℤ) - 1) = 1 :=
  LinearRecurrence.multinacci_pred hn

/-- Forward recurrence relation $t_{k+n} = \sum_{j=0}^{n-1} t_{k+j}$ for all $k \in \mathbb{Z}$. -/
theorem multinacci_add_order {n : ℕ} (hn : 0 < n) (k : ℤ) :
    multinacci n (k + (n : ℤ)) = ∑ j : Fin n, multinacci n (k + (j : ℤ)) :=
  LinearRecurrence.multinacci_add_order hn k

/-- Backward recurrence relation $t_{-k} = t_{-k+n} - \sum_{j=1}^{n-1} t_{-k+j}$. -/
theorem multinacci_neg_recurrence {n : ℕ} (hn : 0 < n) (k : ℤ) :
    multinacci n (-k) =
      multinacci n (-k + (n : ℤ)) - ∑ j ∈ Finset.Ico 1 n, multinacci n (-k + (j : ℤ)) :=
  LinearRecurrence.multinacci_neg_recurrence hn k

/-- Bidirectional uniqueness of the order-$n$ multinacci sequence. -/
theorem multinacci_unique {n : ℕ} (hn : 0 < n) {s : ℤ → ℤ}
    (hinit0 : ∀ i : ℕ, i + 1 < n → s (i : ℤ) = 0)
    (hinit1 : s ((n : ℤ) - 1) = 1)
    (hrec : ∀ k : ℤ, s (k + (n : ℤ)) = ∑ j : Fin n, s (k + (j : ℤ))) :
    ∀ k : ℤ, s k = multinacci n k :=
  LinearRecurrence.multinacci_unique hn hinit0 hinit1 hrec

/-- For $n = 2$, the non-negative terms coincide with `Nat.fib k`. -/
theorem multinacci_two_natCast (k : ℕ) :
    multinacci 2 (k : ℤ) = (Nat.fib k : ℤ) :=
  LinearRecurrence.multinacci_two_natCast k

/-- First initial value $t_0 = 0$ of the tribonacci sequence ($n = 3$). -/
theorem multinacci_three_zero : multinacci 3 0 = 0 :=
  LinearRecurrence.multinacci_three_zero

/-- Second initial value $t_1 = 0$ of the tribonacci sequence ($n = 3$). -/
theorem multinacci_three_one : multinacci 3 1 = 0 :=
  LinearRecurrence.multinacci_three_one

/-- Third initial value $t_2 = 1$ of the tribonacci sequence ($n = 3$). -/
theorem multinacci_three_two : multinacci 3 2 = 1 :=
  LinearRecurrence.multinacci_three_two

/-- Tribonacci recurrence $t_{k+3} = t_k + t_{k+1} + t_{k+2}$ for $n = 3$. -/
theorem multinacci_three_add_three (k : ℤ) :
    multinacci 3 (k + 3) = multinacci 3 k + multinacci 3 (k + 1) + multinacci 3 (k + 2) :=
  LinearRecurrence.multinacci_three_add_three k

/-- The generalized Fibonacci (multinacci) matrix $F_n^k$ of order $n$ and exponent
$k \in \mathbb{Z}$ over a commutative ring $R$. -/
abbrev genFibMatrix (n : ℕ) (R : Type*) [CommRing R] (k : ℤ) : Matrix (Fin n) (Fin n) R :=
  LinearRecurrence.multinacciMatrix n R k

/-- Ring homomorphisms map `genFibMatrix n R k` to `genFibMatrix n S k`. -/
theorem map_genFibMatrix (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℤ) :
    (genFibMatrix n R k).map f = genFibMatrix n S k :=
  LinearRecurrence.map_multinacciMatrix n f k

/-- First column ($j = 0$) of $F_n^k$: $(F_n^k)_{i, 0} = t_{k + n - 1 - i}$. -/
theorem genFibMatrix_col_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) (i : Fin n) :
    genFibMatrix n R k i ⟨0, hn⟩ = (multinacci n (k + (n : ℤ) - 1 - (i : ℤ)) : R) :=
  LinearRecurrence.multinacciMatrix_col_zero hn R k i

/-- Second column ($j = 1$) of $F_n^k$ for $n > 1$:
$(F_n^k)_{i, 1} = \sum_{m=1}^{n-1} t_{k - m + n - 1 - i}$. -/
theorem genFibMatrix_col_one {n : ℕ} (hn : 1 < n) (R : Type*) [CommRing R] (k : ℤ) (i : Fin n) :
    genFibMatrix n R k i ⟨1, hn⟩ =
      ∑ m ∈ Finset.Icc 1 (n - 1), (multinacci n (k - (m : ℤ) + (n : ℤ) - 1 - (i : ℤ)) : R) :=
  LinearRecurrence.multinacciMatrix_col_one hn R k i

/-- Last column ($j = n - 1$) of $F_n^k$: $(F_n^k)_{i, n-1} = t_{k + n - 2 - i}$. -/
theorem genFibMatrix_col_last {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) (i : Fin n) :
    genFibMatrix n R k i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      (multinacci n (k + (n : ℤ) - 2 - (i : ℤ)) : R) :=
  LinearRecurrence.multinacciMatrix_col_last hn R k i

/-- Multiplying `genFibMatrix n R k` on the left by `fibInitMatrix n R` shifts $k$ to $k + 1$. -/
theorem fibInitMatrix_mul_genFibMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    fibInitMatrix n R * genFibMatrix n R k = genFibMatrix n R (k + 1) :=
  LinearRecurrence.multinacciInitMatrix_mul_multinacciMatrix hn R k

/-- At $k = 0$, $F_n^0 = I_n$. -/
theorem genFibMatrix_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    genFibMatrix n R 0 = 1 :=
  LinearRecurrence.multinacciMatrix_zero hn R

/-- For every $k \in \mathbb{Z}$, $F_n^k$ equals the $k$-th integer power of `fibInitGL n R`. -/
theorem genFibMatrix_eq_fibInitGL_zpow {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    genFibMatrix n R k = ((fibInitGL n R ^ k).1) :=
  LinearRecurrence.multinacciMatrix_eq_multinacciInitGL_zpow hn R k

/-- At $k = 1$, $F_n^1 = F_n$. -/
theorem genFibMatrix_one {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    genFibMatrix n R 1 = fibInitMatrix n R :=
  LinearRecurrence.multinacciMatrix_one hn R

/-- For $k \in \mathbb{N}$, $F_n^k = (F_n)^k$. -/
theorem genFibMatrix_natCast {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℕ) :
    genFibMatrix n R (k : ℤ) = fibInitMatrix n R ^ k :=
  LinearRecurrence.multinacciMatrix_natCast hn R k

/-- Exponent addition law $F_n^{k+l} = F_n^k F_n^l$ for $k, l \in \mathbb{Z}$. -/
theorem genFibMatrix_add {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k l : ℤ) :
    genFibMatrix n R (k + l) = genFibMatrix n R k * genFibMatrix n R l :=
  LinearRecurrence.multinacciMatrix_add hn R k l

/-- Right-inverse identity $F_n^k F_n^{-k} = I_n$. -/
theorem genFibMatrix_mul_neg {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    genFibMatrix n R k * genFibMatrix n R (-k) = 1 :=
  LinearRecurrence.multinacciMatrix_mul_neg hn R k

/-- Left-inverse identity $F_n^{-k} F_n^k = I_n$. -/
theorem genFibMatrix_neg_mul {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    genFibMatrix n R (-k) * genFibMatrix n R k = 1 :=
  LinearRecurrence.multinacciMatrix_neg_mul hn R k

/-- Direct inversion $(F_n^k)^{-1} = F_n^{-k}$. -/
theorem inv_genFibMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    (genFibMatrix n R k)⁻¹ = genFibMatrix n R (-k) :=
  LinearRecurrence.inv_multinacciMatrix hn R k

/-- For $n > 0$ and $k \in \mathbb{N}$, $\det(F_n^k) = (-1)^{k(n-1)}$. -/
theorem det_genFibMatrix_natCast {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℕ) :
    (genFibMatrix n R (k : ℤ)).det = (-1 : R) ^ (k * (n - 1)) :=
  LinearRecurrence.det_multinacciMatrix_natCast hn R k

/-- For $n > 0$ and $k \in \mathbb{Z}$, $\det(F_n^k) = (-1)^{|k|(n-1)}$. -/
theorem det_genFibMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    (genFibMatrix n R k).det = (-1 : R) ^ (k.natAbs * (n - 1)) :=
  LinearRecurrence.det_multinacciMatrix hn R k

/-- The determinant of $F_n^k$ is a unit in $R$ for all $n > 0$ and $k \in \mathbb{Z}$. -/
theorem isUnit_det_genFibMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    IsUnit (genFibMatrix n R k).det :=
  LinearRecurrence.isUnit_det_multinacciMatrix hn R k

/-- Over any nontrivial commutative ring $R$, $\det(F_n^k) \ne 0$ for all $n > 0$ and
$k \in \mathbb{Z}$. -/
theorem det_genFibMatrix_ne_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] [Nontrivial R]
    (k : ℤ) :
    (genFibMatrix n R k).det ≠ 0 :=
  LinearRecurrence.det_multinacciMatrix_ne_zero hn R k

/-- For $n = 2$, $F_2^k = \begin{bmatrix} t_{k+1} & t_k \\ t_k & t_{k-1} \end{bmatrix}$. -/
theorem genFibMatrix_two (R : Type*) [CommRing R] (k : ℤ) :
    genFibMatrix 2 R k =
      Matrix.of ![![(multinacci 2 (k + 1) : R), (multinacci 2 k : R)],
                  ![(multinacci 2 k : R), (multinacci 2 (k - 1) : R)]] :=
  LinearRecurrence.multinacciMatrix_two R k

end Papers.arxiv_2112_11013
