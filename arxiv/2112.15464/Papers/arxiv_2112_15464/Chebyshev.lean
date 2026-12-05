module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Genki Shibukawa, "An explicit formula of powers of the 2x2 quantum matrices and its applications",
arXiv:2112.15464 (v1), https://arxiv.org/abs/2112.15464. Original paper copyright (c) 2021 Genki
Shibukawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Chebyshev

import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Bivariate Chebyshev Polynomials of the Second Kind and Classical $2 \times 2$ Matrix Powers

This module formalizes the bivariate Chebyshev polynomials of the second kind $f_n(x, y)$ over an
arbitrary associative ring $A$, their three-term recurrence when $x$ and $y$ commute, their
specialization at $y = 1$ to the rescaled Chebyshev polynomials of the second kind
`Polynomial.Chebyshev.S`, and the classical explicit formula for positive integer powers of a
$2 \times 2$ matrix over a commutative ring in terms of its trace and determinant
(Genki Shibukawa, *An explicit formula of powers of the $2\times 2$ quantum matrices and its
applications*, `arXiv:2112.15464v1`, Section 1).

## Main declarations

* `Polynomial.Chebyshev.bivariateChebyshev`: the bivariate Chebyshev polynomial of the second kind
  $f_k(x, y)$ in an arbitrary associative ring $A$, equal to $0$ for $k < 0$ and to
  $\sum_{l=0}^{\lfloor k/2 \rfloor} (-1)^l \binom{k - l}{l} x^{k - 2l} y^l$ for $k \ge 0$.
* `Polynomial.Chebyshev.bivariateChebyshev_neg_one`,
  `Polynomial.Chebyshev.bivariateChebyshev_of_lt_zero`,
  `Polynomial.Chebyshev.bivariateChebyshev_natCast`,
  `Polynomial.Chebyshev.bivariateChebyshev_zero`,
  `Polynomial.Chebyshev.bivariateChebyshev_one`,
  `Polynomial.Chebyshev.bivariateChebyshev_two`,
  `Polynomial.Chebyshev.bivariateChebyshev_three`: boundary and low-degree evaluations.
* `Polynomial.Chebyshev.map_bivariateChebyshev`,
  `Commute.bivariateChebyshev_right`, `Commute.bivariateChebyshev_left`: preservation under ring
  homomorphisms and commutation with elements commuting with both arguments.
* `Polynomial.Chebyshev.bivariateChebyshev_add_one_left`,
  `Polynomial.Chebyshev.bivariateChebyshev_add_one_right`: the three-term recurrence
  $f_{n+1}(x, y) = x f_n(x, y) - y f_{n-1}(x, y) = f_n(x, y) x - f_{n-1}(x, y) y$ for commuting
  elements $x, y$ in a ring.
* `Polynomial.Chebyshev.bivariateChebyshev_one_right_eq_eval_S`,
  `Polynomial.Chebyshev.eval_S_natCast_eq_sum`: specialization $f_k(x, 1) = S_k(x)$ for $k \ge -1$
  and the explicit binomial sum expansion of `Polynomial.Chebyshev.S`.
* `Matrix.pow_fin_two_eq_smul_sub_smul_one`, `Matrix.pow_fin_two_eq_bivariateChebyshev`,
  `Matrix.pow_fin_two_apply_zero_zero`, `Matrix.pow_fin_two_apply_zero_one`,
  `Matrix.pow_fin_two_apply_one_zero`, `Matrix.pow_fin_two_apply_one_one`: explicit formulas for
  $M^n$ ($n \ge 1$) of any $2 \times 2$ matrix $M$ over a commutative ring.
* `Matrix.fibonacciMatrix`, `Matrix.fibonacciMatrix_pow_four`: concrete verification on the
  $2 \times 2$ integer Fibonacci matrix at $n = 4$.

## Source correspondence

* Section 1, Definition of $f_n(x, y)$ (`main.tex` lines 74–80 and 169–175):
  `Polynomial.Chebyshev.bivariateChebyshev`, `Polynomial.Chebyshev.bivariateChebyshev_def`,
  `Polynomial.Chebyshev.bivariateChebyshev_neg_one`,
  `Polynomial.Chebyshev.bivariateChebyshev_natCast`.
* Section 1, Rescaled Chebyshev polynomial of the second kind (`main.tex` lines 82–85, where the
  paper writes $U_n(x) := \sum_{l=0}^{\lfloor n/2 \rfloor} (-1)^l \binom{n-l}{l} x^{n-2l}$,
  corresponding to `Polynomial.Chebyshev.S` in Mathlib):
  `Polynomial.Chebyshev.bivariateChebyshev_one_right_eq_eval_S`,
  `Polynomial.Chebyshev.eval_S_natCast_eq_sum`.
* Section 1, `\label{eq:rec of f}` (`main.tex` line 89):
  `Polynomial.Chebyshev.bivariateChebyshev_add_one_left`,
  `Polynomial.Chebyshev.bivariateChebyshev_add_one_right`.
* Section 1, `\label{eq:powers origin}` (`main.tex` lines 64–71):
  `Matrix.pow_fin_two_eq_bivariateChebyshev`, `Matrix.pow_fin_two_eq_smul_sub_smul_one`,
  `Matrix.pow_fin_two_apply_zero_zero`, `Matrix.pow_fin_two_apply_zero_one`,
  `Matrix.pow_fin_two_apply_one_zero`, `Matrix.pow_fin_two_apply_one_one`.
-/

public section

namespace Papers.arxiv_2112_15464

namespace Polynomial.Chebyshev

section Ring

variable {A : Type*} [Ring A]

/-- The bivariate Chebyshev polynomial of the second kind $f_k(x, y)$ in an associative ring $A$,
equal to $0$ when $k < 0$ and to
$\sum_{l=0}^{\lfloor k/2 \rfloor} (-1)^l \binom{k - l}{l} x^{k - 2l} y^l$ when $0 \le k$. -/
def bivariateChebyshev (x y : A) (k : ℤ) : A :=
  if k < 0 then 0
  else
    ∑ l ∈ Finset.range (k.toNat / 2 + 1),
      (-1 : ℤ) ^ l • ((k.toNat - l).choose l • (x ^ (k.toNat - 2 * l) * y ^ l))

/-- Defining unfolding equation for `Polynomial.Chebyshev.bivariateChebyshev`. -/
theorem bivariateChebyshev_def (x y : A) (k : ℤ) :
    bivariateChebyshev x y k =
      if k < 0 then 0
      else
        ∑ l ∈ Finset.range (k.toNat / 2 + 1),
          (-1 : ℤ) ^ l • ((k.toNat - l).choose l • (x ^ (k.toNat - 2 * l) * y ^ l)) := by
  rfl

/-- For every negative integer index $k < 0$, $f_k(x, y) = 0$. -/
theorem bivariateChebyshev_of_lt_zero {k : ℤ} (hk : k < 0) (x y : A) :
    bivariateChebyshev x y k = 0 := by
  rw [bivariateChebyshev_def]
  simp [hk]

/-- Boundary value $f_{-1}(x, y) = 0$. -/
@[simp, grind =]
theorem bivariateChebyshev_neg_one (x y : A) :
    bivariateChebyshev x y (-1) = 0 :=
  bivariateChebyshev_of_lt_zero (by decide) x y

/-- Explicit binomial sum formula for $f_n(x, y)$ at a natural number index $n$. -/
@[simp, grind =]
theorem bivariateChebyshev_natCast (x y : A) (n : ℕ) :
    bivariateChebyshev x y (n : ℤ) =
      ∑ l ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ l • ((n - l).choose l • (x ^ (n - 2 * l) * y ^ l)) := by
  rw [bivariateChebyshev_def]
  simp

/-- For a nonnegative integer $k \ge 0$, $f_k(x, y) = f_{k.\mathrm{toNat}}(x, y)$. -/
theorem bivariateChebyshev_of_nonneg {k : ℤ} (hk : 0 ≤ k) (x y : A) :
    bivariateChebyshev x y k = bivariateChebyshev x y k.toNat := by
  rw [bivariateChebyshev_def, bivariateChebyshev_natCast]
  simp [not_lt.mpr hk]

/-- Evaluation at degree $0$: $f_0(x, y) = 1$. -/
@[simp, grind =]
theorem bivariateChebyshev_zero (x y : A) :
    bivariateChebyshev x y 0 = 1 := by
  simpa using bivariateChebyshev_natCast x y 0

/-- Evaluation at degree $1$: $f_1(x, y) = x$. -/
@[simp, grind =]
theorem bivariateChebyshev_one (x y : A) :
    bivariateChebyshev x y 1 = x := by
  simpa using bivariateChebyshev_natCast x y 1

/-- Evaluation at degree $2$: $f_2(x, y) = x^2 - y$. -/
theorem bivariateChebyshev_two (x y : A) :
    bivariateChebyshev x y 2 = x ^ 2 - y := by
  have h := bivariateChebyshev_natCast x y 2
  norm_num [Finset.sum_range_succ, sub_eq_add_neg] at h ⊢
  exact h

/-- Evaluation at degree $3$: $f_3(x, y) = x^3 - 2 \cdot (x y)$. -/
theorem bivariateChebyshev_three (x y : A) :
    bivariateChebyshev x y 3 = x ^ 3 - (2 : ℕ) • (x * y) := by
  have h := bivariateChebyshev_natCast x y 3
  norm_num [Finset.sum_range_succ, sub_eq_add_neg] at h ⊢
  exact h

end Ring

section Map

variable {F A B : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]

/-- Any ring homomorphism preserves `Polynomial.Chebyshev.bivariateChebyshev`. -/
@[simp, grind =]
theorem map_bivariateChebyshev (f : F) (x y : A) (k : ℤ) :
    f (bivariateChebyshev x y k) = bivariateChebyshev (f x) (f y) k := by
  rw [bivariateChebyshev_def, bivariateChebyshev_def]
  split_ifs
  · exact map_zero f
  · simp only [map_sum, map_zsmul, map_nsmul, map_mul, map_pow]

end Map

end Polynomial.Chebyshev

namespace Commute

section Ring

variable {A : Type*} [Ring A] {x y z : A}

/-- If $z$ commutes with both $x$ and $y$, then $z$ commutes with $f_k(x, y)$ on the right. -/
theorem bivariateChebyshev_right (hx : Commute z x) (hy : Commute z y) (k : ℤ) :
    Commute z (Polynomial.Chebyshev.bivariateChebyshev x y k) := by
  rw [Polynomial.Chebyshev.bivariateChebyshev_def]
  split_ifs
  · exact Commute.zero_right z
  · refine Commute.sum_right _ _ _ fun l _ ↦ ?_
    have hxy_l : z * (x ^ (k.toNat - 2 * l) * y ^ l) = (x ^ (k.toNat - 2 * l) * y ^ l) * z :=
      ((hx.pow_right _).mul_right (hy.pow_right _)).eq
    change z * _ = _ * z
    rw [mul_smul_comm, mul_smul_comm, hxy_l, smul_mul_assoc, smul_mul_assoc]

/-- If both $x$ and $y$ commute with $z$, then $f_k(x, y)$ commutes with $z$ on the left. -/
theorem bivariateChebyshev_left (hx : Commute x z) (hy : Commute y z) (k : ℤ) :
    Commute (Polynomial.Chebyshev.bivariateChebyshev x y k) z :=
  (bivariateChebyshev_right hx.symm hy.symm k).symm

end Ring

end Commute

namespace Polynomial.Chebyshev

section Recurrence

variable {A : Type*} [Ring A]

private lemma bivariateChebyshev_natCast_eq_sum_range (x y : A) {n K : ℕ}
    (hK : n / 2 + 1 ≤ K) :
    bivariateChebyshev x y (n : ℤ) =
      ∑ l ∈ Finset.range K,
        (-1 : ℤ) ^ l • ((n - l).choose l • (x ^ (n - 2 * l) * y ^ l)) := by
  rw [bivariateChebyshev_natCast]
  refine Finset.sum_subset (Finset.range_mono hK) fun l hl hln ↦ ?_
  have hlt : n - l < l := by
    rw [Finset.mem_range, not_lt] at hln
    omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma mul_left_bivariateChebyshev_term (x y : A) (m l : ℕ) :
    x * ((-1 : ℤ) ^ l • ((m + 1 - l).choose l • (x ^ (m + 1 - 2 * l) * y ^ l))) =
      (-1 : ℤ) ^ l • ((m + 1 - l).choose l • (x ^ (m + 2 - 2 * l) * y ^ l)) := by
  by_cases hl : 2 * l ≤ m + 1
  · have hexp : m + 2 - 2 * l = (m + 1 - 2 * l) + 1 := by omega
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_succ', hexp]
  · have hlt : m + 1 - l < l := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma neg_mul_left_bivariateChebyshev_term {x y : A} (hxy : Commute x y) (m l : ℕ) :
    -(y * ((-1 : ℤ) ^ l • ((m - l).choose l • (x ^ (m - 2 * l) * y ^ l)))) =
      (-1 : ℤ) ^ (l + 1) • ((m - l).choose l • (x ^ (m + 2 - 2 * (l + 1)) * y ^ (l + 1))) := by
  have hexp : m - 2 * l = m + 2 - 2 * (l + 1) := by omega
  have hmul : y * (x ^ (m - 2 * l) * y ^ l) = x ^ (m + 2 - 2 * (l + 1)) * y ^ (l + 1) := by
    rw [← mul_assoc, (hxy.symm.pow_right _).eq, mul_assoc, ← pow_succ', hexp]
  have hsign : (-1 : ℤ) ^ (l + 1) = -((-1 : ℤ) ^ l) := by
    rw [pow_succ', neg_one_mul]
  rw [mul_smul_comm, mul_smul_comm, hmul, hsign, neg_zsmul]

private lemma choose_recurrence_total (m l : ℕ) :
    (m + 2 - (l + 1)).choose (l + 1) =
      (m + 1 - (l + 1)).choose (l + 1) + (m - l).choose l := by
  have h1 : m + 2 - (l + 1) = m + 1 - l := by omega
  have h2 : m + 1 - (l + 1) = m - l := by omega
  rw [h1, h2]
  by_cases hlm : l ≤ m
  · have hsucc : m + 1 - l = (m - l) + 1 := by omega
    rw [hsucc, Nat.choose_succ_succ, add_comm]
  · have hz1 : m + 1 - l = 0 := by omega
    have hz2 : m - l = 0 := by omega
    have hlpos : 0 < l := by omega
    rw [hz1, hz2, Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt hlpos]

/-- Left three-term recurrence for bivariate Chebyshev polynomials of the second kind: if $x$ and
$y$ commute in $A$, then $f_{n+1}(x, y) = x f_n(x, y) - y f_{n-1}(x, y)$ for all $n \in \mathbb{N}$.
-/
theorem bivariateChebyshev_add_one_left {x y : A} (hxy : Commute x y) (n : ℕ) :
    bivariateChebyshev x y ((n : ℤ) + 1) =
      x * bivariateChebyshev x y n - y * bivariateChebyshev x y ((n : ℤ) - 1) := by
  rcases n with _ | m
  · simp
  · have h1 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [h1, h2,
      bivariateChebyshev_natCast_eq_sum_range x y (K := m + 3) (by omega),
      bivariateChebyshev_natCast_eq_sum_range x y (K := m + 3) (by omega),
      bivariateChebyshev_natCast_eq_sum_range x y (K := m + 2) (by omega),
      Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp_rw [mul_left_bivariateChebyshev_term, neg_mul_left_bivariateChebyshev_term hxy]
    rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 2)]
    have hzero :
        (-1 : ℤ) ^ 0 • ((m + 2 - 0).choose 0 • (x ^ (m + 2 - 2 * 0) * y ^ 0)) =
          (-1 : ℤ) ^ 0 • ((m + 1 - 0).choose 0 • (x ^ (m + 2 - 2 * 0) * y ^ 0)) := by
      simp
    rw [hzero, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [choose_recurrence_total, add_nsmul, zsmul_add]

/-- Right three-term recurrence for bivariate Chebyshev polynomials of the second kind: if $x$ and
$y$ commute in $A$, then $f_{n+1}(x, y) = f_n(x, y) x - f_{n-1}(x, y) y$ for all $n \in \mathbb{N}$.
-/
theorem bivariateChebyshev_add_one_right {x y : A} (hxy : Commute x y) (n : ℕ) :
    bivariateChebyshev x y ((n : ℤ) + 1) =
      bivariateChebyshev x y n * x - bivariateChebyshev x y ((n : ℤ) - 1) * y := by
  rw [bivariateChebyshev_add_one_left hxy n,
    (Papers.arxiv_2112_15464.Commute.bivariateChebyshev_right (Commute.refl x) hxy n).eq,
    (Papers.arxiv_2112_15464.Commute.bivariateChebyshev_right hxy.symm (Commute.refl y)
      ((n : ℤ) - 1)).eq]

end Recurrence

section CommRing

open _root_.Polynomial.Chebyshev

variable {R : Type*} [CommRing R]

private lemma bivariateChebyshev_one_right_sub_one_eq_eval_S (x : R) (m : ℕ) :
    bivariateChebyshev x 1 ((m : ℤ) - 1) = (S R ((m : ℤ) - 1)).eval x := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 =>
    have hidx : ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 := by push_cast; ring
    have hidx1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [hidx1] at ih2
    rw [hidx, bivariateChebyshev_add_one_left (Commute.one_right x) m, one_mul, ih1, ih2,
      S_add_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

/-- Specializing $f_k(x, y)$ at $y = 1$ over a commutative ring $R$ recovers the evaluation of
Mathlib's rescaled Chebyshev polynomial of the second kind `Polynomial.Chebyshev.S R k` at $x$ for
every integer $k \ge -1$ (the bound $-1 \le k$ is sharp since $f_{-2}(x, 1) = 0$ while
$S_{-2}(x) = -1$). -/
theorem bivariateChebyshev_one_right_eq_eval_S {k : ℤ} (hk : -1 ≤ k) (x : R) :
    bivariateChebyshev x 1 k = (S R k).eval x := by
  have hk_eq : k = (((k + 1).toNat : ℕ) : ℤ) - 1 := by omega
  rw [hk_eq]
  exact bivariateChebyshev_one_right_sub_one_eq_eval_S x (k + 1).toNat

/-- Explicit binomial sum formula for the evaluation of `Polynomial.Chebyshev.S R n` at $x \in R$:
$S_n(x) = \sum_{l=0}^{\lfloor n/2 \rfloor} (-1)^l \binom{n - l}{l} x^{n - 2l}$. -/
theorem eval_S_natCast_eq_sum (x : R) (n : ℕ) :
    (S R n).eval x =
      ∑ l ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ l * ((n - l).choose l : R) * x ^ (n - 2 * l) := by
  rw [← bivariateChebyshev_one_right_eq_eval_S (by omega : (-1 : ℤ) ≤ n) x,
    bivariateChebyshev_natCast]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [zsmul_eq_mul, mul_assoc]

end CommRing

end Polynomial.Chebyshev

namespace Matrix

section CommRing

variable {R : Type*} [CommRing R]

private lemma pow_succ_fin_two_eq_smul_sub_smul_one (M : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    M ^ (m + 1) =
      Polynomial.Chebyshev.bivariateChebyshev M.trace M.det m • M -
        (M.det * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((m : ℤ) - 1)) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, ← sq,
      Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two,
      smul_sub, smul_smul, smul_smul, smul_mul_assoc, one_mul]
    have hrec :=
      Polynomial.Chebyshev.bivariateChebyshev_add_one_right (Commute.all M.trace M.det) m
    have hidx : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
    rw [hidx, hcast, hrec, mul_comm M.det,
      mul_comm (Polynomial.Chebyshev.bivariateChebyshev M.trace M.det m) M.det]
    module

/-- Coordinate-free Chebyshev power formula for a $2 \times 2$ matrix $M$ over a commutative ring:
for every integer $n \ge 1$,
$M^n = f_{n-1}(\mathrm{tr}\,M, \det M) \cdot M -
  (\det M \cdot f_{n-2}(\mathrm{tr}\,M, \det M)) I_2$. -/
theorem pow_fin_two_eq_smul_sub_smul_one (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    M ^ n =
      Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1) • M -
        (M.det * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 2)) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  have h2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; ring
  rw [h1, h2]
  exact pow_succ_fin_two_eq_smul_sub_smul_one M m

/-- The $(0, 0)$ entry of $M^n$ ($n \ge 1$) for a $2 \times 2$ matrix $M$ over a commutative ring.
-/
theorem pow_fin_two_apply_zero_zero (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 0 0 =
      M 0 0 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1) -
        M.det * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 2) := by
  rw [pow_fin_two_eq_smul_sub_smul_one M hn]
  simp [mul_comm]

/-- The $(0, 1)$ entry of $M^n$ ($n \ge 1$) for a $2 \times 2$ matrix $M$ over a commutative ring.
-/
theorem pow_fin_two_apply_zero_one (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 0 1 =
      M 0 1 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1) := by
  rw [pow_fin_two_eq_smul_sub_smul_one M hn]
  simp [mul_comm]

/-- The $(1, 0)$ entry of $M^n$ ($n \ge 1$) for a $2 \times 2$ matrix $M$ over a commutative ring.
-/
theorem pow_fin_two_apply_one_zero (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 1 0 =
      M 1 0 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1) := by
  rw [pow_fin_two_eq_smul_sub_smul_one M hn]
  simp [mul_comm]

/-- The $(1, 1)$ entry of $M^n$ ($n \ge 1$) for a $2 \times 2$ matrix $M$ over a commutative ring.
-/
theorem pow_fin_two_apply_one_one (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 1 1 =
      M 1 1 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1) -
        M.det * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 2) := by
  rw [pow_fin_two_eq_smul_sub_smul_one M hn]
  simp [mul_comm]

/-- Explicit matrix entry formula for positive integer powers $M^n$ ($n \ge 1$) of a $2 \times 2$
matrix $M$ over a commutative ring in terms of `Polynomial.Chebyshev.bivariateChebyshev`,
$\mathrm{tr}\,M$, and $\det M$. -/
theorem pow_fin_two_eq_bivariateChebyshev (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    M ^ n =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then
            M 0 0 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1) -
              M.det * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 2)
          else
            M 0 1 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1))
        else
          (if j = 0 then
            M 1 0 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1)
          else
            M 1 1 * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 1) -
              M.det * Polynomial.Chebyshev.bivariateChebyshev M.trace M.det ((n : ℤ) - 2)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using pow_fin_two_apply_zero_zero M hn
  · simpa using pow_fin_two_apply_zero_one M hn
  · simpa using pow_fin_two_apply_one_zero M hn
  · simpa using pow_fin_two_apply_one_one M hn

end CommRing

/-! ### Concrete verification on the $2 \times 2$ integer Fibonacci matrix -/

/-- The $2 \times 2$ integer Fibonacci matrix $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$,
having trace $1$ and determinant $-1$. -/
def fibonacciMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 0

/-- Concrete check of `Matrix.pow_fin_two_eq_bivariateChebyshev` at $n = 4$:
$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}^4 = \begin{pmatrix} 5 & 3 \\ 3 & 2 \end{pmatrix}$. -/
theorem fibonacciMatrix_pow_four :
    fibonacciMatrix ^ 4 =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 5 else 3) else (if j = 0 then 3 else 2) := by
  rw [pow_fin_two_eq_bivariateChebyshev fibonacciMatrix (by decide : 1 ≤ 4)]
  have htr : fibonacciMatrix.trace = 1 := by
    simp [fibonacciMatrix, Matrix.trace_fin_two]
  have hdet : fibonacciMatrix.det = -1 := by
    simp [fibonacciMatrix, Matrix.det_fin_two]
  have h4 : ((4 : ℕ) : ℤ) - 1 = 3 := by decide
  have h4' : ((4 : ℕ) : ℤ) - 2 = 2 := by decide
  rw [htr, hdet, h4, h4', Polynomial.Chebyshev.bivariateChebyshev_three,
    Polynomial.Chebyshev.bivariateChebyshev_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fibonacciMatrix]

end Matrix

end Papers.arxiv_2112_15464
