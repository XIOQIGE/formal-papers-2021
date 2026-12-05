module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Kraus, Annika Moucha, and Oliver Roth,
   "A sharp Bernstein-type inequality and application to the Carleson embedding theorem with matrix
   weights", arXiv:2110.10730 (v1), https://arxiv.org/abs/2110.10730v1. Original paper copyright (c)
   2021 Daniela Kraus, Annika Moucha, and Oliver Roth, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
   or copyright holders is implied. See README.md. -/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Extremal Chebyshev Polynomials on the Positive Real Ray

This module constructs and analyzes the extremal polynomial family $p_n$ for the Bernstein-type
inequality on the positive real axis established by Kraus, Moucha, and Roth (`arXiv:2110.10730v1`),
together with the exact square factorization, root structure, and positive dyadic sum decomposition
of the even-index extremal polynomials $p_{2d}$.

1. **Extremal polynomial construction and closed-form evaluations**: defines the numerator
   polynomial `Polynomial.chebyshevPosRayNumRealPoly`, proves divisibility by $X$, defines
   `Polynomial.chebyshevPosRayRealPoly` and `Polynomial.chebyshevPosRayPoly`, and establishes both
   the rational Chebyshev identity away from $0$ and $-1$ and the inverse-cosine representation on
   $(0, \infty)$.
2. **Sharpness and admissibility for the Bernstein-type inequality**: verifies that $p_n$ has
   degree strictly less than $n$ (for $n \ge 1$), is real and nonnegative on $[0, \infty)$,
   satisfies $|p_n(s)| \le s^{-1}(1 + s)^n$ for all $s > 0$, and attains $p_n(0) = n^2$.
3. **Even-index square structure, double positive roots, and positive-sum rigidity**: proves the
   Chebyshev identity $1 - T_{2d} = 2(1 - X^2) U_{d - 1}^2$, deduces $p_{2d} = h_d^2$ where $h_d$
   is `Polynomial.chebyshevEvenHalfPoly`, establishes exact degree $2(d - 1)$ and the classification
   of all roots of $p_{2d}$ as positive real double roots, and proves positive-sum rigidity for
   both finite sums and countable dyadic cube sums over `TauCeti.dyadicCube`.

## Main declarations

* Extremal polynomial family and evaluation formulas:
  `Polynomial.chebyshevPosRayNumRealPoly`, `Polynomial.chebyshevPosRayRealPoly`,
  `Polynomial.chebyshevPosRayPoly`, `Polynomial.eval_chebyshevPosRayRealPoly_of_ne_zero`,
  `Polynomial.eval_chebyshevPosRayPoly_of_ne_zero`, `Polynomial.eval_T_real_eq_cos_arccos`,
  `Polynomial.eval_chebyshevPosRayRealPoly_pos_arccos`,
  `Polynomial.eval_chebyshevPosRayPoly_pos_real_arccos`.
* Admissibility and equality attainment:
  `Polynomial.coeff_chebyshevPosRayPoly_eq_zero_of_ge`,
  `Polynomial.eval_zero_chebyshevPosRayPoly`, `Polynomial.norm_eval_zero_chebyshevPosRayPoly`,
  `Polynomial.eval_chebyshevPosRayPoly_nonneg`, `Polynomial.norm_eval_chebyshevPosRayPoly_le`.
* Even-index factorization, exact degree, and root classification:
  `Polynomial.one_sub_T_two_mul_eq`, `Polynomial.chebyshevEvenHalfRealPoly`,
  `Polynomial.chebyshevEvenHalfPoly`, `Polynomial.chebyshevPosRayRealPoly_two_mul_eq_sq`,
  `Polynomial.chebyshevPosRayPoly_two_mul_eq_sq`,
  `Polynomial.degree_chebyshevPosRayPoly_two_mul`,
  `Polynomial.roots_chebyshevPosRayPoly_two_mul`,
  `Polynomial.card_roots_chebyshevPosRayPoly_two_mul`,
  `Polynomial.isRoot_chebyshevPosRayPoly_two_mul_iff`,
  `Polynomial.isRoot_chebyshevPosRayPoly_two_mul_pos_real_double`.
* Positive-sum rigidity and dyadic normalization counterexample:
  `Polynomial.exists_nonneg_multiple_of_finset_sum_eq_chebyshevPosRayPoly`,
  `Polynomial.finset_sum_eq_chebyshevPosRayPoly_iff`,
  `Polynomial.exists_nonneg_multiple_of_dyadic_tsum_eq_chebyshevPosRayPoly`,
  `Polynomial.dyadic_tsum_eq_chebyshevPosRayPoly_iff`,
  `Polynomial.eq_chebyshevPosRayPoly_of_dyadic_tsum_iff`,
  `Polynomial.exists_dyadic_sum_multiple_ne_chebyshevPosRayPoly`.

## Source correspondence

* `main.tex` (`arXiv:2110.10730v1`):
  - `\label{eq:chebyshev}` and equality case of `\label{lem:1}` (lines 312–326, 399–401):
    `Polynomial.chebyshevPosRayPoly`, `Polynomial.eval_chebyshevPosRayPoly_of_ne_zero`,
    `Polynomial.eval_chebyshevPosRayPoly_pos_real_arccos`,
    `Polynomial.eval_chebyshevPosRayPoly_nonneg`, `Polynomial.norm_eval_chebyshevPosRayPoly_le`,
    `Polynomial.eval_zero_chebyshevPosRayPoly`, `Polynomial.norm_eval_zero_chebyshevPosRayPoly`.
  - Section 3 (lines 425–436): `Polynomial.degree_chebyshevPosRayPoly_two_mul`,
    `Polynomial.isRoot_chebyshevPosRayPoly_two_mul_pos_real_double`,
    `Polynomial.exists_nonneg_multiple_of_dyadic_tsum_eq_chebyshevPosRayPoly`,
    `Polynomial.dyadic_tsum_eq_chebyshevPosRayPoly_iff`,
    `Polynomial.eq_chebyshevPosRayPoly_of_dyadic_tsum_iff`.

## Formalization Notes

* In Section 3 of `arXiv:2110.10730v1` (`main.tex`, line 431), the displayed equivalence
  $p(s) = p_{2d}(s) \Longleftrightarrow \forall_{I \in \mathcal{D}} \exists_{c(I) \ge 0}\,
  p_I |I| = c(I) p_{2d}$ holds in the forward implication (`main.tex`, line 432), whereas the
  reverse implication requires the scalar weights $c(I)$ to be summable with total sum
  $\sum_{I \in \mathcal{D}} c(I) = 1$; otherwise $p$ can be any nonnegative scalar multiple of
  $p_{2d}$ (such as $\frac{1}{2} p_{2d}$, formalized in
  `Polynomial.exists_dyadic_sum_multiple_ne_chebyshevPosRayPoly`). Both the one-way implication used
  by the authors and the sharp normalized equivalence are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2110_10730

open Polynomial

namespace Polynomial

open MeasureTheory Polynomial.Chebyshev
open scoped Polynomial ComplexOrder

/-! ### Section 1: Extremal Polynomial Construction and Closed-Form Evaluations -/

/-- The degree-at-most-`n` real numerator polynomial $q_n(X) = X p_n(X)$ obtained by homogenizing
$\frac{1}{2}(1 - T_n((1 - X) / (1 + X)))$ with $(1 + X)^n$. -/
noncomputable def chebyshevPosRayNumRealPoly (n : ℕ) : ℝ[X] :=
  C (1 / 2 : ℝ) *
    ((X + 1) ^ n -
      ∑ k ∈ Finset.range (n + 1), C ((T ℝ n).coeff k) * (1 - X) ^ k * (1 + X) ^ (n - k))

theorem chebyshevPosRayNumRealPoly_def (n : ℕ) :
    chebyshevPosRayNumRealPoly n =
      C (1 / 2 : ℝ) *
        ((X + 1) ^ n -
          ∑ k ∈ Finset.range (n + 1), C ((T ℝ n).coeff k) * (1 - X) ^ k * (1 + X) ^ (n - k)) :=
  rfl

private lemma sum_coeff_T_real_eq_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (T ℝ n).coeff k = 1 := by
  have hdeg : (T ℝ n).natDegree < n + 1 := by
    rw [natDegree_T, Int.natAbs_natCast]
    omega
  have heval := eval_eq_sum_range' hdeg (1 : ℝ)
  simpa [T_eval_one] using heval.symm

@[simp, grind =]
theorem eval_zero_chebyshevPosRayNumRealPoly (n : ℕ) :
    (chebyshevPosRayNumRealPoly n).eval 0 = 0 := by
  simp [chebyshevPosRayNumRealPoly_def, eval_finsetSum, sum_coeff_T_real_eq_one]

/-- The monomial `X` divides `chebyshevPosRayNumRealPoly n` for every `n : ℕ`. -/
theorem X_dvd_chebyshevPosRayNumRealPoly (n : ℕ) :
    X ∣ chebyshevPosRayNumRealPoly n := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_zero_chebyshevPosRayNumRealPoly]

/-- The real extremal polynomial $p_n \in \mathbb{R}[X]$ on $[0, \infty)$, defined as the exact
quotient of `chebyshevPosRayNumRealPoly n` by $X$. -/
noncomputable def chebyshevPosRayRealPoly (n : ℕ) : ℝ[X] :=
  (chebyshevPosRayNumRealPoly n).divX

theorem chebyshevPosRayRealPoly_def (n : ℕ) :
    chebyshevPosRayRealPoly n = (chebyshevPosRayNumRealPoly n).divX :=
  rfl

/-- Multiplying `chebyshevPosRayRealPoly n` by `X` recovers `chebyshevPosRayNumRealPoly n`. -/
theorem X_mul_chebyshevPosRayRealPoly (n : ℕ) :
    X * chebyshevPosRayRealPoly n = chebyshevPosRayNumRealPoly n := by
  have h0 : (chebyshevPosRayNumRealPoly n).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_zero_chebyshevPosRayNumRealPoly]
  calc
    X * chebyshevPosRayRealPoly n
      = X * (chebyshevPosRayNumRealPoly n).divX + C ((chebyshevPosRayNumRealPoly n).coeff 0) := by
          simp [chebyshevPosRayRealPoly_def, h0]
    _ = chebyshevPosRayNumRealPoly n := X_mul_divX_add _

/-- The complex extremal polynomial $p_n \in \mathbb{C}[X]$ on the nonnegative real ray, obtained
by scalar extension of `chebyshevPosRayRealPoly n` along $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
noncomputable def chebyshevPosRayPoly (n : ℕ) : ℂ[X] :=
  (chebyshevPosRayRealPoly n).map (algebraMap ℝ ℂ)

theorem chebyshevPosRayPoly_def (n : ℕ) :
    chebyshevPosRayPoly n = (chebyshevPosRayRealPoly n).map (algebraMap ℝ ℂ) :=
  rfl

private lemma eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

@[simp, grind =]
theorem eval_chebyshevPosRayPoly_ofReal (n : ℕ) (x : ℝ) :
    (chebyshevPosRayPoly n).eval (x : ℂ) = (((chebyshevPosRayRealPoly n).eval x : ℝ) : ℂ) := by
  rw [chebyshevPosRayPoly_def]
  exact eval_map_ofReal (chebyshevPosRayRealPoly n) x

@[simp, grind =]
theorem coeff_chebyshevPosRayPoly (n j : ℕ) :
    (chebyshevPosRayPoly n).coeff j = (((chebyshevPosRayRealPoly n).coeff j : ℝ) : ℂ) := by
  simp [chebyshevPosRayPoly_def]

private lemma homogenize_poly_sum {K : Type*} [Field K] (P : K[X]) {m : ℕ}
    (hdeg : P.natDegree < m + 1) {z : K} (h1z : 1 + z ≠ 0) :
    ∑ k ∈ Finset.range (m + 1), P.coeff k * (1 - z) ^ k * (1 + z) ^ (m - k) =
      (1 + z) ^ m * P.eval ((1 - z) / (1 + z)) := by
  rw [eval_eq_sum_range' hdeg ((1 - z) / (1 + z)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (1 + z) ^ m = (1 + z) ^ k * (1 + z) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hzk : (1 + z) ^ k ≠ 0 := pow_ne_zero k h1z
  rw [div_pow, hpow]
  field_simp [hzk]

/-- Closed-form rational evaluation of `chebyshevPosRayRealPoly n` at any `x : ℝ` with `x ≠ 0` and
`1 + x ≠ 0`. -/
theorem eval_chebyshevPosRayRealPoly_of_ne_zero (n : ℕ) {x : ℝ} (hx : x ≠ 0) (h1x : 1 + x ≠ 0) :
    (chebyshevPosRayRealPoly n).eval x =
      (1 / 2 : ℝ) * ((x + 1) ^ n / x) * (1 - (T ℝ n).eval ((1 - x) / (1 + x))) := by
  have hmul := congrArg (eval x) (X_mul_chebyshevPosRayRealPoly n)
  rw [eval_mul, eval_X, chebyshevPosRayNumRealPoly_def] at hmul
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one,
    eval_finsetSum] at hmul
  have hdeg : (T ℝ n).natDegree < n + 1 := by
    rw [natDegree_T, Int.natAbs_natCast]
    omega
  have hsum := homogenize_poly_sum (T ℝ n) hdeg h1x
  rw [hsum, show (1 + x) ^ n = (x + 1) ^ n by ring] at hmul
  apply mul_left_cancel₀ hx
  rw [hmul]
  field_simp [hx]

/-- Closed-form rational evaluation of `chebyshevPosRayPoly n` at any `z : ℂ` with `z ≠ 0` and
`1 + z ≠ 0`. -/
theorem eval_chebyshevPosRayPoly_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) (h1z : 1 + z ≠ 0) :
    (chebyshevPosRayPoly n).eval z =
      (1 / 2 : ℂ) * ((z + 1) ^ n / z) * (1 - (T ℂ n).eval ((1 - z) / (1 + z))) := by
  have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (X_mul_chebyshevPosRayRealPoly n)
  rw [Polynomial.map_mul, map_X, ← chebyshevPosRayPoly_def, chebyshevPosRayNumRealPoly_def] at hmap
  have hcoeff : ∀ k, algebraMap ℝ ℂ ((T ℝ n).coeff k) = (T ℂ n).coeff k := fun k ↦ by
    rw [← coeff_map, map_T]
  have heval := congrArg (eval z) hmap
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, map_X, Polynomial.map_one, Polynomial.map_sum, hcoeff, eval_mul, eval_X,
    eval_C, eval_sub, eval_pow, eval_add, eval_one, eval_finsetSum] at heval
  have hdeg : (T ℂ n).natDegree < n + 1 := by
    rw [natDegree_T, Int.natAbs_natCast]
    omega
  have hsum := homogenize_poly_sum (T ℂ n) hdeg h1z
  have hhalf : algebraMap ℝ ℂ (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, hsum, show (1 + z) ^ n = (z + 1) ^ n by ring] at heval
  apply mul_left_cancel₀ hz
  rw [heval]
  field_simp [hz]

/-- Trigonometric inverse-cosine representation $T_n(x) = \cos(n \arccos x)$ for $x \in [-1, 1]$. -/
theorem eval_T_real_eq_cos_arccos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ n).eval x = Real.cos ((n : ℝ) * Real.arccos x) := by
  nth_rw 1 [← Real.cos_arccos hx.1 hx.2]
  rw [T_real_cos]
  simp

private lemma cayley_mem_Icc_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    (1 - s) / (1 + s) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < 1 + s := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- Trigonometric `arccos` representation of `chebyshevPosRayRealPoly n` on $(0, \infty)$. -/
theorem eval_chebyshevPosRayRealPoly_pos_arccos (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (chebyshevPosRayRealPoly n).eval s =
      (1 / 2 : ℝ) * ((s + 1) ^ n / s) *
        (1 - Real.cos ((n : ℝ) * Real.arccos ((1 - s) / (1 + s)))) := by
  rw [eval_chebyshevPosRayRealPoly_of_ne_zero n hs.ne' (by linarith),
    eval_T_real_eq_cos_arccos n (cayley_mem_Icc_of_nonneg hs.le)]

/-- Trigonometric `arccos` representation of `chebyshevPosRayPoly n` on the positive real ray
$(0, \infty)$. -/
theorem eval_chebyshevPosRayPoly_pos_real_arccos (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (chebyshevPosRayPoly n).eval (s : ℂ) =
      (((1 / 2 : ℝ) * ((s + 1) ^ n / s) *
        (1 - Real.cos ((n : ℝ) * Real.arccos ((1 - s) / (1 + s)))) : ℝ) : ℂ) := by
  rw [eval_chebyshevPosRayPoly_ofReal, eval_chebyshevPosRayRealPoly_pos_arccos n hs]

/-! ### Section 2: Admissibility and Sharpness at the Origin -/

private lemma natDegree_one_sub_X_pow_le (k : ℕ) : ((1 - X : ℝ[X]) ^ k).natDegree ≤ k :=
  (natDegree_pow_le).trans (by
    have h : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left k h).trans (Nat.mul_one k).le)

private lemma natDegree_one_add_X_pow_le (k : ℕ) : ((1 + X : ℝ[X]) ^ k).natDegree ≤ k :=
  (natDegree_pow_le).trans (by
    have h : (1 + X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left k h).trans (Nat.mul_one k).le)

private lemma natDegree_chebyshevPosRayNumRealPoly_le (n : ℕ) :
    (chebyshevPosRayNumRealPoly n).natDegree ≤ n := by
  rw [chebyshevPosRayNumRealPoly_def]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
  · have h : (X + 1 : ℝ[X]) = 1 + X := add_comm X 1
    rw [h]
    exact natDegree_one_add_X_pow_le n
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    exact (Nat.add_le_add (natDegree_one_sub_X_pow_le k)
      (natDegree_one_add_X_pow_le (n - k))).trans (by omega)

/-- All coefficients of `chebyshevPosRayRealPoly n` in degrees `j ≥ n` vanish. -/
theorem coeff_chebyshevPosRayRealPoly_eq_zero_of_ge (n : ℕ) {j : ℕ} (hj : n ≤ j) :
    (chebyshevPosRayRealPoly n).coeff j = 0 := by
  rw [chebyshevPosRayRealPoly_def, coeff_divX]
  exact coeff_eq_zero_of_natDegree_lt
    ((natDegree_chebyshevPosRayNumRealPoly_le n).trans_lt (by omega))

/-- All coefficients of `chebyshevPosRayPoly n` in degrees `j ≥ n` vanish, so `X * p_n` has degree
at most `n`. -/
theorem coeff_chebyshevPosRayPoly_eq_zero_of_ge (n : ℕ) {j : ℕ} (hj : n ≤ j) :
    (chebyshevPosRayPoly n).coeff j = 0 := by
  rw [coeff_chebyshevPosRayPoly, coeff_chebyshevPosRayRealPoly_eq_zero_of_ge n hj,
    Complex.ofReal_zero]

private lemma eval_zero_derivative_one_add_X_pow (m : ℕ) :
    (derivative ((1 + X : ℝ[X]) ^ m)).eval 0 = (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, derivative_mul]
    simp [ih]

private lemma eval_zero_derivative_one_sub_X_pow (m : ℕ) :
    (derivative ((1 - X : ℝ[X]) ^ m)).eval 0 = -(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, derivative_mul]
    simp [ih, add_comm]

private lemma sum_mul_coeff_T_real_eq_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T ℝ n).coeff k = (n : ℝ) ^ 2 := by
  have hdeg : (T ℝ n).natDegree < n + 1 := by
    rw [natDegree_T, Int.natAbs_natCast]
    omega
  have hsum_eq : T ℝ n = ∑ k ∈ Finset.range (n + 1), C ((T ℝ n).coeff k) * X ^ k := by
    ext j
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j < n + 1
    · simp [hj]
    · have hj' : (T ℝ n).natDegree < j := lt_of_lt_of_le hdeg (Nat.le_of_not_lt hj)
      simp [hj, coeff_eq_zero_of_natDegree_lt hj']
  have hder := congrArg (fun p : ℝ[X] ↦ (derivative p).eval 1) hsum_eq
  rw [derivative_T_eval_one, Int.cast_natCast, derivative_sum, eval_finsetSum] at hder
  refine Eq.trans ?_ hder.symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_mul, eval_C, eval_pow,
      eval_X, one_pow, mul_one, mul_comm]

@[simp, grind =]
theorem eval_zero_chebyshevPosRayRealPoly (n : ℕ) :
    (chebyshevPosRayRealPoly n).eval 0 = (n : ℝ) ^ 2 := by
  have hder := congrArg (fun p : ℝ[X] ↦ (derivative p).eval 0) (X_mul_chebyshevPosRayRealPoly n)
  rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero] at hder
  rw [hder, chebyshevPosRayNumRealPoly_def, derivative_C_mul, eval_mul, eval_C, derivative_sub,
    eval_sub]
  have h1 : (derivative ((X + 1 : ℝ[X]) ^ n)).eval 0 = (n : ℝ) := by
    rw [show (X + 1 : ℝ[X]) = 1 + X from add_comm X 1]
    exact eval_zero_derivative_one_add_X_pow n
  rw [h1, derivative_sum, eval_finsetSum]
  have hterm :
      ∑ k ∈ Finset.range (n + 1),
          (derivative (C ((T ℝ n).coeff k) * (1 - X) ^ k * (1 + X) ^ (n - k))).eval 0 =
        ∑ k ∈ Finset.range (n + 1),
          ((T ℝ n).coeff k * ((n : ℝ) - 2 * (k : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, derivative_C_mul, eval_mul, eval_C, derivative_mul, eval_add, eval_mul, eval_mul,
      eval_zero_derivative_one_sub_X_pow, eval_zero_derivative_one_add_X_pow,
      Nat.cast_sub hk_le]
    simp only [eval_pow, eval_sub, eval_add, eval_one, eval_X, sub_zero, add_zero, one_pow, mul_one,
      one_mul]
    ring
  rw [hterm]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (T ℝ n).coeff k * ((n : ℝ) - 2 * (k : ℝ)) =
        (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (T ℝ n).coeff k) -
          2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T ℝ n).coeff k := by
    calc
      ∑ k ∈ Finset.range (n + 1), (T ℝ n).coeff k * ((n : ℝ) - 2 * (k : ℝ))
        = ∑ k ∈ Finset.range (n + 1),
            ((n : ℝ) * (T ℝ n).coeff k - 2 * ((k : ℝ) * (T ℝ n).coeff k)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (T ℝ n).coeff k) -
            2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T ℝ n).coeff k := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit, sum_coeff_T_real_eq_one, sum_mul_coeff_T_real_eq_sq]
  ring

/-- The extremal polynomial `chebyshevPosRayPoly n` evaluates to $n^2$ at the origin. -/
@[simp, grind =]
theorem eval_zero_chebyshevPosRayPoly (n : ℕ) :
    (chebyshevPosRayPoly n).eval 0 = (n : ℂ) ^ 2 := by
  have h := eval_chebyshevPosRayPoly_ofReal n 0
  simpa using h

/-- Norm of `chebyshevPosRayPoly n` at the origin: $\|p_n(0)\| = n^2$. -/
@[grind =]
theorem norm_eval_zero_chebyshevPosRayPoly (n : ℕ) :
    ‖(chebyshevPosRayPoly n).eval 0‖ = (n : ℝ) ^ 2 := by
  rw [eval_zero_chebyshevPosRayPoly, norm_pow, Complex.norm_natCast]

/-- `chebyshevPosRayRealPoly n` is nonnegative on $[0, \infty)$. -/
theorem eval_chebyshevPosRayRealPoly_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (chebyshevPosRayRealPoly n).eval s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [eval_zero_chebyshevPosRayRealPoly]
    exact sq_nonneg _
  · rw [eval_chebyshevPosRayRealPoly_of_ne_zero n hs_pos.ne' (by linarith)]
    have hT := (eval_T_real_mem_Icc n (cayley_mem_Icc_of_nonneg hs)).2
    have h1 : 0 ≤ 1 - (T ℝ n).eval ((1 - s) / (1 + s)) := sub_nonneg.mpr hT
    have h2 : 0 ≤ (1 / 2 : ℝ) * ((s + 1) ^ n / s) := by positivity
    exact mul_nonneg h2 h1

private lemma complex_ofReal_nonneg {r : ℝ} : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  simp [Complex.nonneg_iff]

/-- `chebyshevPosRayPoly n` is real and nonnegative (in the `ComplexOrder` sense) at every point
`s ≥ 0` on the nonnegative real ray. -/
theorem eval_chebyshevPosRayPoly_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (chebyshevPosRayPoly n).eval (s : ℂ) := by
  rw [eval_chebyshevPosRayPoly_ofReal, complex_ofReal_nonneg]
  exact eval_chebyshevPosRayRealPoly_nonneg n hs

/-- Real growth bound $|p_n(s)| \le s^{-1}(1 + s)^n$ for every $s > 0$. -/
theorem abs_eval_chebyshevPosRayRealPoly_le (n : ℕ) {s : ℝ} (hs : 0 < s) :
    |(chebyshevPosRayRealPoly n).eval s| ≤ s⁻¹ * (1 + s) ^ n := by
  rw [abs_of_nonneg (eval_chebyshevPosRayRealPoly_nonneg n hs.le),
    eval_chebyshevPosRayRealPoly_of_ne_zero n hs.ne' (by linarith)]
  have hT := (eval_T_real_mem_Icc n (cayley_mem_Icc_of_nonneg hs.le)).1
  have hle2 : 1 - (T ℝ n).eval ((1 - s) / (1 + s)) ≤ 2 := by linarith
  have hpos : 0 ≤ (1 / 2 : ℝ) * ((s + 1) ^ n / s) := by positivity
  calc
    (1 / 2 : ℝ) * ((s + 1) ^ n / s) * (1 - (T ℝ n).eval ((1 - s) / (1 + s)))
      ≤ (1 / 2 : ℝ) * ((s + 1) ^ n / s) * 2 := mul_le_mul_of_nonneg_left hle2 hpos
    _ = s⁻¹ * (1 + s) ^ n := by
      rw [div_eq_mul_inv, add_comm s 1]
      ring

/-- Complex growth bound $\|p_n(s)\| \le s^{-1}(1 + s)^n$ for every $s > 0$. -/
theorem norm_eval_chebyshevPosRayPoly_le (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ‖(chebyshevPosRayPoly n).eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n := by
  rw [eval_chebyshevPosRayPoly_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_eval_chebyshevPosRayRealPoly_le n hs

/-! ### Section 3: Even-Index Square Factorization, Exact Degree, and Double Positive Roots -/

private lemma pell_chebyshev_nat (R : Type*) [CommRing R] (d : ℕ) :
    T R d ^ 2 + (1 - X ^ 2) * U R ((d : ℤ) - 1) ^ 2 = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hT := T_eq_X_mul_T_sub_pol_U R ((d : ℤ) - 1)
    have hU := U_eq_X_mul_U_add_T R ((d : ℤ) - 1)
    have hidx1 : (d : ℤ) - 1 + 2 = ((d + 1 : ℕ) : ℤ) := by omega
    have hidx2 : (d : ℤ) - 1 + 1 = (d : ℤ) := by omega
    rw [hidx1, hidx2] at hT
    rw [hidx2] at hU
    have hidx3 : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
    rw [hidx3, hT, hU]
    linear_combination ih

/-- Double-index Chebyshev polynomial identity $1 - T_{2d}(X) = 2(1 - X^2) U_{d - 1}(X)^2$ in
$\mathbb{R}[X]$. -/
theorem one_sub_T_two_mul_eq (d : ℕ) :
    (1 : ℝ[X]) - T ℝ (2 * (d : ℤ)) = 2 * (1 - X ^ 2) * U ℝ ((d : ℤ) - 1) ^ 2 := by
  have hmul : T ℝ (2 * (d : ℤ)) = 2 * T ℝ d ^ 2 - 1 := by
    rw [T_mul, T_two]
    simp [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  have hpell := pell_chebyshev_nat ℝ d
  linear_combination -hmul - 2 * hpell

/-- Half-degree real polynomial $h_d \in \mathbb{R}[X]$ whose square equals the even-index extremal
polynomial $p_{2d} = \mathrm{chebyshevPosRayRealPoly}(2d)$. -/
noncomputable def chebyshevEvenHalfRealPoly (d : ℕ) : ℝ[X] :=
  2 * ∑ k ∈ Finset.range d,
    C ((U ℝ ((d : ℤ) - 1)).coeff k) * (1 - X) ^ k * (1 + X) ^ (d - 1 - k)

theorem chebyshevEvenHalfRealPoly_def (d : ℕ) :
    chebyshevEvenHalfRealPoly d =
      2 * ∑ k ∈ Finset.range d,
        C ((U ℝ ((d : ℤ) - 1)).coeff k) * (1 - X) ^ k * (1 + X) ^ (d - 1 - k) :=
  rfl

/-- Half-degree complex polynomial $h_d \in \mathbb{C}[X]$ whose square equals
`chebyshevPosRayPoly (2 * d)`. -/
noncomputable def chebyshevEvenHalfPoly (d : ℕ) : ℂ[X] :=
  (chebyshevEvenHalfRealPoly d).map (algebraMap ℝ ℂ)

theorem chebyshevEvenHalfPoly_def (d : ℕ) :
    chebyshevEvenHalfPoly d = (chebyshevEvenHalfRealPoly d).map (algebraMap ℝ ℂ) :=
  rfl

private lemma eval_chebyshevEvenHalfRealPoly_of_ne_neg_one {d : ℕ} (hd : 0 < d) {x : ℝ}
    (h1x : 1 + x ≠ 0) :
    (chebyshevEvenHalfRealPoly d).eval x =
      2 * (1 + x) ^ (d - 1) * (U ℝ ((d : ℤ) - 1)).eval ((1 - x) / (1 + x)) := by
  have hrange : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  have hidx : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  have hdeg : (U ℝ ((d : ℤ) - 1)).natDegree < (d - 1) + 1 := by
    rw [hidx, natDegree_U_natCast]
    omega
  rw [chebyshevEvenHalfRealPoly_def, hrange]
  simp only [eval_mul, eval_ofNat, eval_finsetSum, eval_C, eval_pow, eval_sub, eval_add, eval_one,
    eval_X]
  rw [← hrange]
  have hsum := homogenize_poly_sum (U ℝ ((d : ℤ) - 1)) hdeg h1x
  rw [← hrange] at hsum
  rw [hsum, mul_assoc]

/-- Exact square factorization `chebyshevPosRayRealPoly (2 * d) = chebyshevEvenHalfRealPoly d ^ 2`
in $\mathbb{R}[X]$. -/
theorem chebyshevPosRayRealPoly_two_mul_eq_sq (d : ℕ) :
    chebyshevPosRayRealPoly (2 * d) = chebyshevEvenHalfRealPoly d ^ 2 := by
  cases d with
  | zero =>
    refine eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono fun s hs ↦ ?_)
    have hs_pos : 0 < s := hs
    change (chebyshevPosRayRealPoly (2 * 0)).eval s = (chebyshevEvenHalfRealPoly 0 ^ 2).eval s
    rw [Nat.mul_zero, eval_chebyshevPosRayRealPoly_of_ne_zero 0 hs_pos.ne' (by linarith)]
    simp [chebyshevEvenHalfRealPoly_def]
  | succ m =>
    have hd : 0 < m + 1 := Nat.succ_pos m
    refine eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono fun s hs ↦ ?_)
    have hs_pos : 0 < s := hs
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have h1s : 1 + s ≠ 0 := by linarith
    change (chebyshevPosRayRealPoly (2 * (m + 1))).eval s =
      (chebyshevEvenHalfRealPoly (m + 1) ^ 2).eval s
    rw [eval_chebyshevPosRayRealPoly_of_ne_zero (2 * (m + 1)) hs_ne h1s, eval_pow,
      eval_chebyshevEvenHalfRealPoly_of_ne_neg_one hd h1s]
    have hT := congrArg (eval ((1 - s) / (1 + s))) (one_sub_T_two_mul_eq (m + 1))
    simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_pow, eval_X] at hT
    have hcast : ((2 * (m + 1) : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, hT]
    have hexp : 2 * (m + 1) = 2 + (m + m) := by ring
    simp only [Nat.add_sub_cancel]
    rw [hexp, pow_add, pow_add, show (s + 1 : ℝ) = 1 + s from add_comm s 1]
    have hpow_ne : ((1 + s) ^ m : ℝ) ≠ 0 := pow_ne_zero m h1s
    field_simp [hs_ne, h1s, hpow_ne]
    ring

/-- Exact square factorization `chebyshevPosRayPoly (2 * d) = chebyshevEvenHalfPoly d ^ 2` in
$\mathbb{C}[X]$. -/
theorem chebyshevPosRayPoly_two_mul_eq_sq (d : ℕ) :
    chebyshevPosRayPoly (2 * d) = chebyshevEvenHalfPoly d ^ 2 := by
  rw [chebyshevPosRayPoly_def, chebyshevPosRayRealPoly_two_mul_eq_sq, Polynomial.map_pow,
    ← chebyshevEvenHalfPoly_def]

private lemma degree_chebyshevEvenHalfRealPoly_le {d : ℕ} (hd : 0 < d) :
    (chebyshevEvenHalfRealPoly d).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro j hj
  have hj' : d - 1 < j := WithBot.coe_lt_coe.mp hj
  rw [chebyshevEvenHalfRealPoly_def, ← C_ofNat, coeff_C_mul, finsetSum_coeff]
  suffices ∑ k ∈ Finset.range d,
      (C ((U ℝ ((d : ℤ) - 1)).coeff k) * (1 - X) ^ k * (1 + X) ^ (d - 1 - k)).coeff j = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ coeff_eq_zero_of_natDegree_lt ?_
  have hk_lt : k < d := Finset.mem_range.mp hk
  rw [mul_assoc]
  have hle :
      (C ((U ℝ ((d : ℤ) - 1)).coeff k) * ((1 - X) ^ k * (1 + X) ^ (d - 1 - k))).natDegree ≤
        d - 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans
      ((Nat.add_le_add (natDegree_one_sub_X_pow_le k)
        (natDegree_one_add_X_pow_le (d - 1 - k))).trans (by omega)))
  exact hle.trans_lt hj'

private lemma coeff_one_sub_X_pow_mul_one_add_X_pow (k m : ℕ) :
    (((1 - X : ℝ[X]) ^ k) * ((1 + X : ℝ[X]) ^ m)).coeff (k + m) = (-1 : ℝ) ^ k := by
  have h1 : (1 - X : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) * (X - C 1) ^ k := by
    calc
      (1 - X : ℝ[X]) ^ k = ((-1 : ℝ[X]) * (X - 1)) ^ k := by ring_nf
      _ = (-1 : ℝ[X]) ^ k * (X - 1) ^ k := mul_pow _ _ _
      _ = C ((-1 : ℝ) ^ k) * (X - C 1) ^ k := by simp
  have h2 : (1 + X : ℝ[X]) ^ m = (X + C 1) ^ m := by simp [add_comm]
  have hmon : ((X - C (1 : ℝ)) ^ k * (X + C (1 : ℝ)) ^ m).Monic :=
    ((monic_X_sub_C 1).pow k).mul ((monic_X_add_C 1).pow m)
  have hnd : ((X - C (1 : ℝ)) ^ k * (X + C (1 : ℝ)) ^ m).natDegree = k + m := by
    rw [((monic_X_sub_C (1 : ℝ)).pow k).natDegree_mul ((monic_X_add_C (1 : ℝ)).pow m),
      (monic_X_sub_C (1 : ℝ)).natDegree_pow k,
      (monic_X_add_C (1 : ℝ)).natDegree_pow m,
      natDegree_X_sub_C, natDegree_X_add_C, mul_one, mul_one]
  rw [h1, h2, mul_assoc, coeff_C_mul, ← hnd, ← leadingCoeff, hmon.leadingCoeff, mul_one]

/-- For `0 < d`, the degree-`(d - 1)` coefficient of `chebyshevEvenHalfRealPoly d` equals
`2 * U_{d - 1}(-1)`. -/
theorem coeff_chebyshevEvenHalfRealPoly_pred {d : ℕ} (hd : 0 < d) :
    (chebyshevEvenHalfRealPoly d).coeff (d - 1) =
      2 * (U ℝ ((d : ℤ) - 1)).eval (-1) := by
  rw [chebyshevEvenHalfRealPoly_def, ← C_ofNat, coeff_C_mul, finsetSum_coeff]
  congr 1
  have hidx : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  have hdeg : (U ℝ ((d : ℤ) - 1)).natDegree < (d - 1) + 1 := by
    rw [hidx, natDegree_U_natCast]
    omega
  have heval := eval_eq_sum_range' hdeg (-1 : ℝ)
  rw [Nat.sub_add_cancel hd] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < d := Finset.mem_range.mp hk
  have hk_add : k + (d - 1 - k) = d - 1 := by omega
  have hcoeff := coeff_one_sub_X_pow_mul_one_add_X_pow k (d - 1 - k)
  rw [hk_add] at hcoeff
  rw [mul_assoc, coeff_C_mul, hcoeff]

/-- For `0 < d`, the degree-`(d - 1)` coefficient of `chebyshevEvenHalfRealPoly d` is nonzero. -/
theorem coeff_chebyshevEvenHalfRealPoly_pred_ne_zero {d : ℕ} (hd : 0 < d) :
    (chebyshevEvenHalfRealPoly d).coeff (d - 1) ≠ 0 := by
  rw [coeff_chebyshevEvenHalfRealPoly_pred hd, U_eval_neg_one]
  have h1 : (((d : ℤ) - 1 : ℤ) : ℝ) + 1 = (d : ℝ) := by push_cast; ring
  rw [h1]
  refine mul_ne_zero two_ne_zero (mul_ne_zero ?_ (Nat.cast_ne_zero.mpr hd.ne'))
  exact (IsUnit.map (Int.castRingHom ℝ) ((d : ℤ) - 1).negOnePow.isUnit).ne_zero

/-- Exact degree of `chebyshevEvenHalfRealPoly d` for `0 < d`: `d - 1`. -/
theorem degree_chebyshevEvenHalfRealPoly {d : ℕ} (hd : 0 < d) :
    (chebyshevEvenHalfRealPoly d).degree = ((d - 1 : ℕ) : WithBot ℕ) :=
  le_antisymm (degree_chebyshevEvenHalfRealPoly_le hd)
    (le_degree_of_ne_zero (coeff_chebyshevEvenHalfRealPoly_pred_ne_zero hd))

/-- Exact degree of `chebyshevEvenHalfPoly d` for `0 < d`: `d - 1`. -/
theorem degree_chebyshevEvenHalfPoly {d : ℕ} (hd : 0 < d) :
    (chebyshevEvenHalfPoly d).degree = ((d - 1 : ℕ) : WithBot ℕ) := by
  rw [chebyshevEvenHalfPoly_def, degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    degree_chebyshevEvenHalfRealPoly hd]

/-- Exact degree of `chebyshevPosRayRealPoly (2 * d)` for `0 < d`: `2 * (d - 1)`. -/
theorem degree_chebyshevPosRayRealPoly_two_mul {d : ℕ} (hd : 0 < d) :
    (chebyshevPosRayRealPoly (2 * d)).degree = ((2 * (d - 1) : ℕ) : WithBot ℕ) := by
  rw [chebyshevPosRayRealPoly_two_mul_eq_sq, degree_pow, degree_chebyshevEvenHalfRealPoly hd]
  rfl

/-- Exact degree of `chebyshevPosRayPoly (2 * d)` for `0 < d`: `2 * (d - 1)`. -/
theorem degree_chebyshevPosRayPoly_two_mul {d : ℕ} (hd : 0 < d) :
    (chebyshevPosRayPoly (2 * d)).degree = ((2 * (d - 1) : ℕ) : WithBot ℕ) := by
  rw [chebyshevPosRayPoly_two_mul_eq_sq, degree_pow, degree_chebyshevEvenHalfPoly hd]
  rfl

/-- Every coefficient of `chebyshevPosRayPoly (2 * d)` above degree `2 * (d - 1)` vanishes when
`0 < d`. -/
theorem coeff_chebyshevPosRayPoly_two_mul_eq_zero_of_gt {d j : ℕ} (hd : 0 < d)
    (hj : 2 * (d - 1) < j) :
    (chebyshevPosRayPoly (2 * d)).coeff j = 0 := by
  refine coeff_eq_zero_of_degree_lt ?_
  rw [degree_chebyshevPosRayPoly_two_mul hd]
  exact WithBot.coe_lt_coe.mpr hj

private noncomputable def chebyshevPosRayRootReal (d k : ℕ) : ℝ :=
  (1 - Real.cos ((k : ℝ) * Real.pi / d)) / (1 + Real.cos ((k : ℝ) * Real.pi / d))

private lemma cos_node_mem_Ioo {d k : ℕ} (hk : k ∈ Finset.Ico 1 d) :
    Real.cos ((k : ℝ) * Real.pi / d) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hkd : k < d := (Finset.mem_Ico.mp hk).2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hangle_pos : 0 < (k : ℝ) * Real.pi / d := by positivity
  have hangle_lt : (k : ℝ) * Real.pi / d < Real.pi := by
    rw [div_lt_iff₀ hd_pos]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkd) Real.pi_pos]
  refine ⟨?_, ?_⟩
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hangle_pos.le le_rfl hangle_lt
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hangle_lt.le hangle_pos

private lemma chebyshevPosRayRootReal_pos {d k : ℕ} (hk : k ∈ Finset.Ico 1 d) :
    0 < chebyshevPosRayRootReal d k := by
  have hc := cos_node_mem_Ioo hk
  rw [chebyshevPosRayRootReal]
  exact div_pos (by linarith [hc.2]) (by linarith [hc.1])

private lemma cayley_involution {x : ℝ} (h1x : 1 + x ≠ 0) :
    (1 - (1 - x) / (1 + x)) / (1 + (1 - x) / (1 + x)) = x := by
  have hsum : 1 + (1 - x) / (1 + x) = 2 / (1 + x) := by
    field_simp [h1x]
    ring
  have hsum_ne : 1 + (1 - x) / (1 + x) ≠ 0 := by
    rw [hsum]
    exact div_ne_zero two_ne_zero h1x
  field_simp [h1x, hsum_ne]
  ring

private lemma injOn_chebyshevPosRayRootReal (d : ℕ) :
    Set.InjOn (chebyshevPosRayRootReal d) (Finset.Ico 1 d : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have hc₁ := cos_node_mem_Ioo hk₁
  have hc₂ := cos_node_mem_Ioo hk₂
  have hcos_eq :
      Real.cos ((k₁ : ℝ) * Real.pi / d) = Real.cos ((k₂ : ℝ) * Real.pi / d) := by
    have h1 := cayley_involution (x := Real.cos ((k₁ : ℝ) * Real.pi / d)) (by linarith [hc₁.1])
    have h2 := cayley_involution (x := Real.cos ((k₂ : ℝ) * Real.pi / d)) (by linarith [hc₂.1])
    have heq' :
        (1 - chebyshevPosRayRootReal d k₁) / (1 + chebyshevPosRayRootReal d k₁) =
          (1 - chebyshevPosRayRootReal d k₂) / (1 + chebyshevPosRayRootReal d k₂) :=
      congrArg (fun r : ℝ ↦ (1 - r) / (1 + r)) heq
    exact h1.symm.trans (heq'.trans h2)
  have hk₁_lt : k₁ < d := (Finset.mem_Ico.mp hk₁).2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hmem : ∀ {k : ℕ}, k ∈ (Finset.Ico 1 d : Set ℕ) →
      (k : ℝ) * Real.pi / d ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro k hk
    have hkd : k < d := (Finset.mem_Ico.mp hk).2
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hd_pos]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkd.le) Real.pi_pos.le]
  have hang := Real.injOn_cos (hmem hk₁) (hmem hk₂) hcos_eq
  have hmul : (k₁ : ℝ) * Real.pi = (k₂ : ℝ) * Real.pi := by
    have h := congrArg (· * (d : ℝ)) hang
    simpa [div_mul_cancel₀ _ hd_pos.ne'] using h
  exact Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmul)

private lemma isRoot_chebyshevEvenHalfRealPoly_node {d k : ℕ} (hk : k ∈ Finset.Ico 1 d) :
    (chebyshevEvenHalfRealPoly d).IsRoot (chebyshevPosRayRootReal d k) := by
  have hk_lt : k < d := (Finset.mem_Ico.mp hk).2
  have hd : 0 < d := by omega
  have hr_pos := chebyshevPosRayRootReal_pos hk
  have hc := cos_node_mem_Ioo hk
  rw [IsRoot.def, eval_chebyshevEvenHalfRealPoly_of_ne_neg_one hd (by linarith)]
  have hcay :
      (1 - chebyshevPosRayRootReal d k) / (1 + chebyshevPosRayRootReal d k) =
        Real.cos ((k : ℝ) * Real.pi / d) :=
    cayley_involution (by linarith [hc.1])
  rw [hcay]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hkd : k < d := (Finset.mem_Ico.mp hk).2
  have hsin_pos : 0 < Real.sin ((k : ℝ) * Real.pi / d) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hd_pos]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkd) Real.pi_pos]
  have hU : (U ℝ ((d : ℤ) - 1)).eval (Real.cos ((k : ℝ) * Real.pi / d)) = 0 := by
    have hmul := U_real_cos ((k : ℝ) * Real.pi / d) ((d : ℤ) - 1)
    have hrhs : Real.sin ((((d : ℤ) - 1 : ℤ) + 1) * ((k : ℝ) * Real.pi / d)) = 0 := by
      have harg : ((((d : ℤ) - 1 : ℤ) + 1) * ((k : ℝ) * Real.pi / d)) = (k : ℝ) * Real.pi := by
        push_cast
        field_simp [hd_pos.ne']
        ring
      rw [harg]
      exact Real.sin_nat_mul_pi k
    rw [hrhs] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hsin_pos.ne'
  rw [hU, mul_zero]

private lemma roots_chebyshevEvenHalfRealPoly {d : ℕ} (hd : 0 < d) :
    (chebyshevEvenHalfRealPoly d).roots =
      ((Finset.Ico 1 d).image (chebyshevPosRayRootReal d)).val := by
  refine roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact isRoot_chebyshevEvenHalfRealPoly_node hk
  · rw [Finset.card_image_of_injOn (injOn_chebyshevPosRayRootReal d), Nat.card_Ico,
      degree_chebyshevEvenHalfRealPoly hd]

/-- Exact root multiset of `chebyshevEvenHalfPoly d` over `ℂ` for `0 < d`: `d - 1` simple positive
real roots `(1 - cos(kπ/d)) / (1 + cos(kπ/d))` for `1 ≤ k < d`. -/
theorem roots_chebyshevEvenHalfPoly {d : ℕ} (hd : 0 < d) :
    (chebyshevEvenHalfPoly d).roots =
      ((Finset.Ico 1 d).image (fun k : ℕ ↦
        ((1 - Real.cos ((k : ℝ) * Real.pi / d)) /
          (1 + Real.cos ((k : ℝ) * Real.pi / d)) : ℂ))).val := by
  have hinj : Set.InjOn
      (fun k : ℕ ↦
        ((1 - Real.cos ((k : ℝ) * Real.pi / d)) /
          (1 + Real.cos ((k : ℝ) * Real.pi / d)) : ℂ))
      (Finset.Ico 1 d : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hcast :
        (((chebyshevPosRayRootReal d k₁ : ℝ) : ℂ)) =
          (((chebyshevPosRayRootReal d k₂ : ℝ) : ℂ)) := by
      simpa [chebyshevPosRayRootReal] using heq
    exact injOn_chebyshevPosRayRootReal d hk₁ hk₂ (Complex.ofReal_injective hcast)
  refine roots_eq_of_degree_eq_card (fun z hz ↦ ?_) ?_
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hreal := isRoot_chebyshevEvenHalfRealPoly_node hk
    have hcast :
        ((1 - Real.cos ((k : ℝ) * Real.pi / d)) /
          (1 + Real.cos ((k : ℝ) * Real.pi / d)) : ℂ) =
        ((chebyshevPosRayRootReal d k : ℝ) : ℂ) := by
      simp [chebyshevPosRayRootReal]
    change (chebyshevEvenHalfPoly d).eval _ = 0
    rw [hcast, chebyshevEvenHalfPoly_def, eval_map_ofReal, hreal.eq_zero, Complex.ofReal_zero]
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, degree_chebyshevEvenHalfPoly hd]

/-- Exact root multiset of `chebyshevPosRayPoly (2 * d)` over `ℂ` for `0 < d`: twice the `(d - 1)`
distinct positive real roots `(1 - cos(kπ/d)) / (1 + cos(kπ/d))` for `1 ≤ k < d`. -/
theorem roots_chebyshevPosRayPoly_two_mul {d : ℕ} (hd : 0 < d) :
    (chebyshevPosRayPoly (2 * d)).roots =
      2 • ((Finset.Ico 1 d).image (fun k : ℕ ↦
        ((1 - Real.cos ((k : ℝ) * Real.pi / d)) /
          (1 + Real.cos ((k : ℝ) * Real.pi / d)) : ℂ))).val := by
  rw [chebyshevPosRayPoly_two_mul_eq_sq, roots_pow, roots_chebyshevEvenHalfPoly hd]

/-- For `0 < d`, `chebyshevPosRayPoly (2 * d)` has `2 * (d - 1)` complex roots counted with
multiplicity. -/
theorem card_roots_chebyshevPosRayPoly_two_mul {d : ℕ} (hd : 0 < d) :
    Multiset.card (chebyshevPosRayPoly (2 * d)).roots = 2 * (d - 1) := by
  have hinj : Set.InjOn
      (fun k : ℕ ↦
        ((1 - Real.cos ((k : ℝ) * Real.pi / d)) /
          (1 + Real.cos ((k : ℝ) * Real.pi / d)) : ℂ))
      (Finset.Ico 1 d : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hcast :
        (((chebyshevPosRayRootReal d k₁ : ℝ) : ℂ)) =
          (((chebyshevPosRayRootReal d k₂ : ℝ) : ℂ)) := by
      simpa [chebyshevPosRayRootReal] using heq
    exact injOn_chebyshevPosRayRootReal d hk₁ hk₂ (Complex.ofReal_injective hcast)
  rw [roots_chebyshevPosRayPoly_two_mul hd, Multiset.card_nsmul, ← Finset.card_def,
    Finset.card_image_of_injOn hinj, Nat.card_Ico]

private lemma chebyshevPosRayPoly_two_mul_ne_zero {d : ℕ} (hd : 0 < d) :
    chebyshevPosRayPoly (2 * d) ≠ 0 := by
  intro h0
  have hdeg := degree_chebyshevPosRayPoly_two_mul hd
  rw [h0, degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

/-- Characterization of the complex roots of `chebyshevPosRayPoly (2 * d)` for `0 < d`: they are
precisely `(1 - cos(kπ/d)) / (1 + cos(kπ/d))` for `k ∈ Finset.Ico 1 d`. -/
theorem isRoot_chebyshevPosRayPoly_two_mul_iff {d : ℕ} (hd : 0 < d) {z : ℂ} :
    (chebyshevPosRayPoly (2 * d)).IsRoot z ↔
      ∃ k ∈ Finset.Ico 1 d,
        z = ((1 - Real.cos ((k : ℝ) * Real.pi / d)) /
          (1 + Real.cos ((k : ℝ) * Real.pi / d)) : ℂ) := by
  rw [← mem_roots (chebyshevPosRayPoly_two_mul_ne_zero hd), roots_chebyshevPosRayPoly_two_mul hd,
    Multiset.mem_nsmul, Finset.mem_val, Finset.mem_image]
  constructor
  · rintro ⟨_, k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨two_ne_zero, k, hk, rfl⟩

/-- Every complex root `z` of `chebyshevPosRayPoly (2 * d)` (`0 < d`) lies on the open positive real
ray (`z.im = 0` and `0 < z.re`) and has exact multiplicity `2`. -/
theorem isRoot_chebyshevPosRayPoly_two_mul_pos_real_double {d : ℕ} (hd : 0 < d) {z : ℂ}
    (hz : (chebyshevPosRayPoly (2 * d)).IsRoot z) :
    z.im = 0 ∧ 0 < z.re ∧ rootMultiplicity z (chebyshevPosRayPoly (2 * d)) = 2 := by
  obtain ⟨k, hk, hz_eq⟩ := (isRoot_chebyshevPosRayPoly_two_mul_iff hd).mp hz
  have hcast :
      z = ((chebyshevPosRayRootReal d k : ℝ) : ℂ) := by
    simpa [chebyshevPosRayRootReal] using hz_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast, Complex.ofReal_im]
  · rw [hcast, Complex.ofReal_re]
    exact chebyshevPosRayRootReal_pos hk
  · rw [← count_roots, roots_chebyshevPosRayPoly_two_mul hd, Multiset.count_nsmul]
    set S := (Finset.Ico 1 d).image (fun m : ℕ ↦
      ((1 - Real.cos ((m : ℝ) * Real.pi / d)) /
        (1 + Real.cos ((m : ℝ) * Real.pi / d)) : ℂ))
    have hmem : z ∈ S.val := Finset.mem_val.mpr (Finset.mem_image.mpr ⟨k, hk, hz_eq.symm⟩)
    rw [Multiset.count_eq_one_of_mem S.nodup hmem, mul_one]

/-! ### Section 4: Positive-Sum Rigidity and Dyadic Normalization Counterexample -/

private lemma complex_nonneg_re_im {z : ℂ} (hz : 0 ≤ z) : 0 ≤ z.re ∧ z.im = 0 := by
  have h := (Complex.nonneg_iff.mp hz)
  exact ⟨h.1, h.2.symm⟩

private lemma poly_eq_map_real_of_nonneg_on_Ici {m : ℕ} {q : ℂ[X]}
    (hdeg : ∀ j > m, q.coeff j = 0) (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval (t : ℂ)) :
    ∃ qr : ℝ[X], q = qr.map (algebraMap ℝ ℂ) ∧
      (∀ j > m, qr.coeff j = 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ qr.eval t) := by
  let qr : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (q.coeff j).re * X ^ j
  let qi : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (q.coeff j).im * X ^ j
  have hq_decomp :
      q = qr.map (algebraMap ℝ ℂ) + C Complex.I * qi.map (algebraMap ℝ ℂ) := by
    ext j
    simp only [qr, qi, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_X,
      Polynomial.map_pow, coeff_add, coeff_C_mul, finsetSum_coeff, Complex.coe_algebraMap]
    by_cases hj : j < m + 1
    · simp [hj, Complex.re_add_im, mul_comm Complex.I]
    · have hj_gt : m < j := by omega
      simp [hj, hdeg j hj_gt]
  have hqi_zero : qi = 0 := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Ici_infinite (0 : ℝ)).mono fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := ht
    change qi.eval t = (0 : ℝ[X]).eval t
    rw [eval_zero]
    have him := (complex_nonneg_re_im (hnonneg t ht0)).2
    have heval := congrArg (fun p : ℂ[X] ↦ (p.eval (t : ℂ)).im) hq_decomp
    rw [eval_add, eval_mul, eval_C, eval_map_ofReal, eval_map_ofReal, Complex.add_im,
      Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      Complex.ofReal_re, zero_add] at heval
    exact heval.symm.trans him
  rw [hqi_zero, Polynomial.map_zero, mul_zero, add_zero] at hq_decomp
  refine ⟨qr, hq_decomp, ?_, ?_⟩
  · intro j hj
    have hcoeff : ((qr.coeff j : ℝ) : ℂ) = q.coeff j := by
      rw [hq_decomp, coeff_map, Complex.coe_algebraMap]
    exact Complex.ofReal_eq_zero.mp (hcoeff.trans (hdeg j hj))
  · intro t ht
    have hre := (complex_nonneg_re_im (hnonneg t ht)).1
    have heval : q.eval (t : ℂ) = ((qr.eval t : ℝ) : ℂ) := by
      rw [hq_decomp, eval_map_ofReal]
    simpa [heval] using hre

private lemma sq_X_sub_C_dvd_of_isRoot_and_nonneg {qr : ℝ[X]} {r : ℝ} (hr : 0 < r)
    (hroot : qr.IsRoot r) (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ qr.eval t) :
    (X - C r) ^ 2 ∣ qr := by
  obtain ⟨g, hqr⟩ := dvd_iff_isRoot.mpr hroot
  have hloc : IsLocalMin (fun t : ℝ ↦ qr.eval t) r := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    simpa [hroot.eq_zero] using hnonneg t ht0
  have hderiv0 : (derivative qr).eval r = 0 := by
    rw [← qr.deriv]
    exact hloc.deriv_eq_zero
  have hg_root : g.IsRoot r := by
    have hd := congrArg (fun p : ℝ[X] ↦ (derivative p).eval r) hqr
    rw [hderiv0, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul] at hd
    simpa [IsRoot.def] using hd.symm
  obtain ⟨h, hg⟩ := dvd_iff_isRoot.mpr hg_root
  exact ⟨h, by rw [hqr, hg, sq, mul_assoc]⟩

private lemma chebyshevEvenHalfRealPoly_eq_C_mul_prod {d : ℕ} (hd : 0 < d) :
    chebyshevEvenHalfRealPoly d =
      C (chebyshevEvenHalfRealPoly d).leadingCoeff *
        ∏ r ∈ (Finset.Ico 1 d).image (chebyshevPosRayRootReal d), (X - C r) := by
  let S := (Finset.Ico 1 d).image (chebyshevPosRayRootReal d)
  have hdvd : (∏ r ∈ S, (X - C r)) ∣ chebyshevEvenHalfRealPoly d := by
    refine Finset.prod_dvd_of_coprime ?_ fun r hr ↦ dvd_iff_isRoot.mpr ?_
    · intro x _ y _ hxy
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      exact isRoot_chebyshevEvenHalfRealPoly_node hk
  obtain ⟨u, hu⟩ := hdvd
  have hS_card : S.card = d - 1 := by
    rw [Finset.card_image_of_injOn (injOn_chebyshevPosRayRootReal d), Nat.card_Ico]
  have hprod_mon : (∏ r ∈ S, (X - C r : ℝ[X])).Monic :=
    monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r
  have hprod_deg : (∏ r ∈ S, (X - C r : ℝ[X])).degree = ((d - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_prod_of_monic _ _ (fun r _ ↦ monic_X_sub_C r)]
    simp [degree_X_sub_C, hS_card]
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, mul_zero] at hu
    have hdeg := degree_chebyshevEvenHalfRealPoly hd
    rw [hu, degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  have hu_deg : u.degree = 0 := by
    have hdeg := degree_chebyshevEvenHalfRealPoly hd
    rw [hu, degree_mul, hprod_deg] at hdeg
    cases hud : u.degree with
    | bot => exact absurd (degree_eq_bot.mp hud) hu_ne
    | coe m =>
      rw [hud, Nat.cast_withBot, ← WithBot.coe_add] at hdeg
      have hm : d - 1 + m = d - 1 := WithBot.coe_inj.mp hdeg
      have hm0 : m = 0 := by omega
      simp [hm0]
  rw [eq_C_of_degree_eq_zero hu_deg] at hu
  have hlc := congrArg leadingCoeff hu
  rw [leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul, leadingCoeff_C] at hlc
  conv_lhs => rw [hu]
  rw [← hlc, mul_comm]

private lemma nonneg_multiple_of_vanishing_at_pos_roots {d : ℕ} (hd : 0 < d) {q : ℂ[X]}
    (hdeg : ∀ j > 2 * (d - 1), q.coeff j = 0)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval (t : ℂ))
    (hroots : ∀ r : ℝ, 0 < r → (chebyshevPosRayPoly (2 * d)).IsRoot (r : ℂ) →
      q.eval (r : ℂ) = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ q = C (c : ℂ) * chebyshevPosRayPoly (2 * d) := by
  obtain ⟨qr, hq_eq, hqr_deg, hqr_nonneg⟩ := poly_eq_map_real_of_nonneg_on_Ici hdeg hnonneg
  let S := (Finset.Ico 1 d).image (chebyshevPosRayRootReal d)
  have hprod_dvd : (∏ r ∈ S, (X - C r) ^ 2) ∣ qr := by
    refine Finset.prod_dvd_of_coprime ?_ fun r hr ↦ ?_
    · intro x _ y _ hxy
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit).pow
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      have hr_pos := chebyshevPosRayRootReal_pos hk
      have hisRootC : (chebyshevPosRayPoly (2 * d)).IsRoot (chebyshevPosRayRootReal d k : ℂ) := by
        rw [isRoot_chebyshevPosRayPoly_two_mul_iff hd]
        exact ⟨k, hk, by simp [chebyshevPosRayRootReal]⟩
      have hq0 := hroots _ hr_pos hisRootC
      rw [hq_eq, eval_map_ofReal, Complex.ofReal_eq_zero] at hq0
      exact sq_X_sub_C_dvd_of_isRoot_and_nonneg hr_pos hq0 hqr_nonneg
  have hp2d_eq :
      chebyshevPosRayRealPoly (2 * d) =
        C ((chebyshevEvenHalfRealPoly d).leadingCoeff ^ 2) * ∏ r ∈ S, (X - C r) ^ 2 := by
    rw [chebyshevPosRayRealPoly_two_mul_eq_sq]
    nth_rw 1 [chebyshevEvenHalfRealPoly_eq_C_mul_prod hd]
    rw [mul_pow, ← map_pow, Finset.prod_pow]
  have hlc_ne : (chebyshevEvenHalfRealPoly d).leadingCoeff ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (leadingCoeff_ne_zero.mpr fun h0 ↦ ?_)
    have hdeg' := degree_chebyshevEvenHalfRealPoly hd
    rw [h0, degree_zero] at hdeg'
    exact WithBot.bot_ne_coe hdeg'
  obtain ⟨g, hqr_prod⟩ := hprod_dvd
  have hqr_div : chebyshevPosRayRealPoly (2 * d) ∣ qr := by
    refine ⟨C (((chebyshevEvenHalfRealPoly d).leadingCoeff ^ 2)⁻¹) * g, ?_⟩
    rw [hqr_prod, hp2d_eq]
    calc
      (∏ r ∈ S, (X - C r) ^ 2) * g
        = C (((chebyshevEvenHalfRealPoly d).leadingCoeff ^ 2) *
            ((chebyshevEvenHalfRealPoly d).leadingCoeff ^ 2)⁻¹) *
            ((∏ r ∈ S, (X - C r) ^ 2) * g) := by
              rw [mul_inv_cancel₀ hlc_ne, map_one, one_mul]
      _ = (C ((chebyshevEvenHalfRealPoly d).leadingCoeff ^ 2) * ∏ r ∈ S, (X - C r) ^ 2) *
            (C (((chebyshevEvenHalfRealPoly d).leadingCoeff ^ 2)⁻¹) * g) := by
              rw [map_mul]
              ring
  obtain ⟨h, hqr_mul⟩ := hqr_div
  by_cases h0 : h = 0
  · refine ⟨0, le_rfl, ?_⟩
    rw [h0, mul_zero] at hqr_mul
    simp [hq_eq, hqr_mul]
  · have hqr_deg_le : qr.degree ≤ ((2 * (d - 1) : ℕ) : WithBot ℕ) := by
      rw [degree_le_iff_coeff_zero]
      intro j hj
      exact hqr_deg j (WithBot.coe_lt_coe.mp hj)
    have hh_deg : h.degree = 0 := by
      rw [hqr_mul, degree_mul, degree_chebyshevPosRayRealPoly_two_mul hd] at hqr_deg_le
      cases hhd : h.degree with
      | bot => exact absurd (degree_eq_bot.mp hhd) h0
      | coe m =>
        rw [hhd, Nat.cast_withBot, ← WithBot.coe_add] at hqr_deg_le
        have hm : 2 * (d - 1) + m ≤ 2 * (d - 1) := WithBot.coe_le_coe.mp hqr_deg_le
        have hm0 : m = 0 := by omega
        simp [hm0]
    let c := h.coeff 0
    have hh_eq : h = C c := eq_C_of_degree_eq_zero hh_deg
    rw [hh_eq, mul_comm] at hqr_mul
    have hc_nonneg : 0 ≤ c := by
      have heval0 := hqr_nonneg 0 le_rfl
      rw [hqr_mul, eval_mul, eval_C, eval_zero_chebyshevPosRayRealPoly] at heval0
      have hpos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) ^ 2 := by
        have h2d : 0 < 2 * d := by omega
        positivity
      exact nonneg_of_mul_nonneg_left heval0 hpos
    refine ⟨c, hc_nonneg, ?_⟩
    rw [hq_eq, hqr_mul, Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap,
      ← chebyshevPosRayPoly_def]

/-- Finite positive-sum rigidity for `chebyshevPosRayPoly (2 * d)` (`0 < d`): if a positively
weighted finite sum of polynomials of degree at most `2 * (d - 1)` that are nonnegative on
`[0, ∞)` equals `chebyshevPosRayPoly (2 * d)`, then every weighted summand is a nonnegative real
multiple of `chebyshevPosRayPoly (2 * d)`. -/
theorem exists_nonneg_multiple_of_finset_sum_eq_chebyshevPosRayPoly {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} {pFam : ι → ℂ[X]} {d : ℕ} (hd : 0 < d)
    (hw : ∀ i ∈ s, 0 < w i)
    (hdeg : ∀ i ∈ s, ∀ j > 2 * (d - 1), (pFam i).coeff j = 0)
    (hnonneg : ∀ i ∈ s, ∀ t : ℝ, 0 ≤ t → 0 ≤ (pFam i).eval (t : ℂ))
    (hsum : ∑ i ∈ s, C (w i : ℂ) * pFam i = chebyshevPosRayPoly (2 * d)) :
    ∀ i ∈ s, ∃ c : ℝ, 0 ≤ c ∧
      C (w i : ℂ) * pFam i = C (c : ℂ) * chebyshevPosRayPoly (2 * d) := by
  intro i hi
  refine nonneg_multiple_of_vanishing_at_pos_roots hd ?_ ?_ ?_
  · intro j hj
    rw [coeff_C_mul, hdeg i hi j hj, mul_zero]
  · intro t ht
    rw [eval_mul, eval_C]
    exact mul_nonneg (complex_ofReal_nonneg.mpr (hw i hi).le) (hnonneg i hi t ht)
  · intro r hr hroot
    have heval := congrArg (fun p : ℂ[X] ↦ (p.eval (r : ℂ)).re) hsum
    rw [hroot.eq_zero, Complex.zero_re, eval_finsetSum, Complex.re_sum] at heval
    have hterm_nonneg : ∀ k ∈ s, 0 ≤ ((C (w k : ℂ) * pFam k).eval (r : ℂ)).re := fun k hk ↦ by
      rw [eval_mul, eval_C]
      exact (complex_nonneg_re_im
        (mul_nonneg (complex_ofReal_nonneg.mpr (hw k hk).le) (hnonneg k hk r hr.le))).1
    have hre0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp heval i hi
    have him0 : ((C (w i : ℂ) * pFam i).eval (r : ℂ)).im = 0 := by
      rw [eval_mul, eval_C]
      exact (complex_nonneg_re_im
        (mul_nonneg (complex_ofReal_nonneg.mpr (hw i hi).le) (hnonneg i hi r hr.le))).2
    exact Complex.ext hre0 him0

/-- Sharp finite positive-sum equivalence for `chebyshevPosRayPoly (2 * d)` (`0 < d`), including the
normalization condition `∑ i ∈ s, c i = 1`. -/
theorem finset_sum_eq_chebyshevPosRayPoly_iff {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} {pFam : ι → ℂ[X]} {d : ℕ} (hd : 0 < d)
    (hw : ∀ i ∈ s, 0 < w i)
    (hdeg : ∀ i ∈ s, ∀ j > 2 * (d - 1), (pFam i).coeff j = 0)
    (hnonneg : ∀ i ∈ s, ∀ t : ℝ, 0 ≤ t → 0 ≤ (pFam i).eval (t : ℂ)) :
    ∑ i ∈ s, C (w i : ℂ) * pFam i = chebyshevPosRayPoly (2 * d) ↔
      ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ (∑ i ∈ s, c i) = 1 ∧
        ∀ i ∈ s, C (w i : ℂ) * pFam i = C (c i : ℂ) * chebyshevPosRayPoly (2 * d) := by
  classical
  constructor
  · intro hsum
    have hex :=
      exists_nonneg_multiple_of_finset_sum_eq_chebyshevPosRayPoly s hd hw hdeg hnonneg hsum
    let c : ι → ℝ := fun i ↦ if hi : i ∈ s then (hex i hi).choose else 0
    have hc_nonneg : ∀ i ∈ s, 0 ≤ c i := fun i hi ↦ by
      simpa [c, hi] using (hex i hi).choose_spec.1
    have hc_eq : ∀ i ∈ s, C (w i : ℂ) * pFam i = C (c i : ℂ) * chebyshevPosRayPoly (2 * d) :=
      fun i hi ↦ by simpa [c, hi] using (hex i hi).choose_spec.2
    have hsum_c : ∑ i ∈ s, c i = 1 := by
      have hpoly :
          (∑ i ∈ s, C (c i : ℂ) * chebyshevPosRayPoly (2 * d)) = chebyshevPosRayPoly (2 * d) := by
        rw [← Finset.sum_congr rfl hc_eq, hsum]
      rw [← Finset.sum_mul] at hpoly
      have heval0 := congrArg (eval 0) hpoly
      rw [eval_mul, eval_finsetSum, eval_zero_chebyshevPosRayPoly] at heval0
      simp only [eval_C] at heval0
      have hne : ((2 * d : ℕ) : ℂ) ^ 2 ≠ 0 := by
        exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
      have hsum_cast : (∑ i ∈ s, (c i : ℂ)) = 1 :=
        mul_right_cancel₀ hne (heval0.trans (one_mul _).symm)
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hsum_cast)
    exact ⟨c, hc_nonneg, hsum_c, hc_eq⟩
  · rintro ⟨c, _, hc_sum, hc_eq⟩
    rw [Finset.sum_congr rfl hc_eq, ← Finset.sum_mul, ← map_sum, ← Complex.ofReal_sum, hc_sum,
      Complex.ofReal_one, map_one, one_mul]

private lemma volume_real_dyadicCube_pos {κ : Type*} [Fintype κ] (I : ℤ × (κ → ℤ)) :
    0 < volume.real (TauCeti.dyadicCube I.1 I.2) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos (TauCeti.volume_dyadicCube_pos I.1 I.2).ne'
    (TauCeti.volume_dyadicCube_ne_top I.1 I.2)

/-- Countable dyadic positive-sum rigidity: if a family `pFam` of complex polynomials of degree at
most `2 * (d - 1)` (`0 < d`), nonnegative on `[0, ∞)`, satisfies
$\sum_{I \in \mathcal{D}} p_I(t) |I| = p_{2d}(t)$ for all $t \ge 0$ across the family
$\mathcal{D} = \mathbb{Z} \times (\kappa \to \mathbb{Z})$ of dyadic cubes in $\mathbb{R}^\kappa$,
then for every dyadic cube $I$ there exists $c \ge 0$ such that $p_I |I| = c p_{2d}$. -/
theorem exists_nonneg_multiple_of_dyadic_tsum_eq_chebyshevPosRayPoly {κ : Type*} [Fintype κ]
    {pFam : ℤ × (κ → ℤ) → ℂ[X]} {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ I : ℤ × (κ → ℤ), ∀ j > 2 * (d - 1), (pFam I).coeff j = 0)
    (hnonneg : ∀ I : ℤ × (κ → ℤ), ∀ t : ℝ, 0 ≤ t → 0 ≤ (pFam I).eval (t : ℂ))
    (hsummable : ∀ t : ℝ, 0 ≤ t →
      Summable (fun I : ℤ × (κ → ℤ) ↦
        (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)))
    (hsum : ∀ t : ℝ, 0 ≤ t →
      (∑' I : ℤ × (κ → ℤ),
        (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)) =
        (chebyshevPosRayPoly (2 * d)).eval (t : ℂ)) :
    ∀ I : ℤ × (κ → ℤ), ∃ c : ℝ, 0 ≤ c ∧
      C (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) * pFam I =
        C (c : ℂ) * chebyshevPosRayPoly (2 * d) := by
  intro I
  have hw_pos := volume_real_dyadicCube_pos I
  refine nonneg_multiple_of_vanishing_at_pos_roots hd ?_ ?_ ?_
  · intro j hj
    rw [coeff_C_mul, hdeg I j hj, mul_zero]
  · intro t ht
    rw [eval_mul, eval_C]
    exact mul_nonneg (complex_ofReal_nonneg.mpr hw_pos.le) (hnonneg I t ht)
  · intro r hr hroot
    have hsum_re : Summable (fun J : ℤ × (κ → ℤ) ↦
        ((pFam J).eval (r : ℂ) * (volume.real (TauCeti.dyadicCube J.1 J.2) : ℂ)).re) :=
      Complex.reCLM.summable (hsummable r hr.le)
    have htsum_re :
        (∑' J : ℤ × (κ → ℤ),
          ((pFam J).eval (r : ℂ) * (volume.real (TauCeti.dyadicCube J.1 J.2) : ℂ)).re) = 0 := by
      have h1 := congrArg Complex.re (hsum r hr.le)
      rw [hroot.eq_zero, Complex.zero_re] at h1
      have h2 := Complex.reCLM.map_tsum (hsummable r hr.le)
      exact h2.symm.trans h1
    have hterm_nonneg : ∀ J : ℤ × (κ → ℤ),
        0 ≤ ((pFam J).eval (r : ℂ) * (volume.real (TauCeti.dyadicCube J.1 J.2) : ℂ)).re :=
      fun J ↦ (complex_nonneg_re_im
        (mul_nonneg (hnonneg J r hr.le)
          (complex_ofReal_nonneg.mpr (volume_real_dyadicCube_pos J).le))).1
    have hre0 : ((pFam I).eval (r : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)).re = 0 :=
      le_antisymm
        ((hsum_re.le_tsum I fun J _ ↦ hterm_nonneg J).trans (le_of_eq htsum_re))
        (hterm_nonneg I)
    have him0 : ((pFam I).eval (r : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)).im = 0 :=
      (complex_nonneg_re_im
        (mul_nonneg (hnonneg I r hr.le) (complex_ofReal_nonneg.mpr hw_pos.le))).2
    have hprod0 : (pFam I).eval (r : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) = 0 :=
      Complex.ext hre0 him0
    rw [eval_mul, eval_C, mul_comm]
    exact hprod0

/-- Sharp countable dyadic positive-sum equivalence: for a family `pFam` of polynomials of degree at
most `2 * (d - 1)` (`0 < d`) that are nonnegative on `[0, ∞)`, the dyadic series
$\sum_{I \in \mathcal{D}} p_I(t) |I|$ converges to $p_{2d}(t)$ for all $t \ge 0$ if and only if
there exists a summable nonnegative scalar family $c : \mathcal{D} \to \mathbb{R}$ with
$\sum_{I \in \mathcal{D}} c(I) = 1$ and $|I| p_I = c(I) p_{2d}$ for every dyadic cube $I$. -/
theorem dyadic_tsum_eq_chebyshevPosRayPoly_iff {κ : Type*} [Fintype κ]
    {pFam : ℤ × (κ → ℤ) → ℂ[X]} {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ I : ℤ × (κ → ℤ), ∀ j > 2 * (d - 1), (pFam I).coeff j = 0)
    (hnonneg : ∀ I : ℤ × (κ → ℤ), ∀ t : ℝ, 0 ≤ t → 0 ≤ (pFam I).eval (t : ℂ)) :
    (∀ t : ℝ, 0 ≤ t →
      Summable (fun I : ℤ × (κ → ℤ) ↦
        (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)) ∧
      (∑' I : ℤ × (κ → ℤ),
        (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)) =
        (chebyshevPosRayPoly (2 * d)).eval (t : ℂ)) ↔
      ∃ c : ℤ × (κ → ℤ) → ℝ, (∀ I, 0 ≤ c I) ∧ Summable c ∧ (∑' I, c I) = 1 ∧
        ∀ I, C (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) * pFam I =
          C (c I : ℂ) * chebyshevPosRayPoly (2 * d) := by
  constructor
  · intro hall
    have hsummable : ∀ t : ℝ, 0 ≤ t →
        Summable (fun I : ℤ × (κ → ℤ) ↦
          (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)) :=
      fun t ht ↦ (hall t ht).1
    have hsum : ∀ t : ℝ, 0 ≤ t →
        (∑' I : ℤ × (κ → ℤ),
          (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)) =
          (chebyshevPosRayPoly (2 * d)).eval (t : ℂ) :=
      fun t ht ↦ (hall t ht).2
    have hex := exists_nonneg_multiple_of_dyadic_tsum_eq_chebyshevPosRayPoly hd hdeg hnonneg
      hsummable hsum
    let c : ℤ × (κ → ℤ) → ℝ := fun I ↦ (hex I).choose
    have hc_nonneg : ∀ I, 0 ≤ c I := fun I ↦ (hex I).choose_spec.1
    have hc_eq : ∀ I, C (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) * pFam I =
        C (c I : ℂ) * chebyshevPosRayPoly (2 * d) := fun I ↦ (hex I).choose_spec.2
    have hne : ((2 * d : ℕ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have hterm0 : ∀ I : ℤ × (κ → ℤ),
        (pFam I).eval 0 * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) =
          (c I : ℂ) * (((2 * d : ℕ) : ℂ) ^ 2) := fun I ↦ by
      have heval := congrArg (eval 0) (hc_eq I)
      rw [eval_mul, eval_C, eval_mul, eval_C, eval_zero_chebyshevPosRayPoly, mul_comm] at heval
      exact heval
    have hsum_cC : Summable (fun I : ℤ × (κ → ℤ) ↦ (c I : ℂ)) := by
      have hs0 := (hsummable 0 le_rfl).mul_right ((((2 * d : ℕ) : ℂ) ^ 2)⁻¹)
      rw [Complex.ofReal_zero] at hs0
      refine hs0.congr fun I ↦ ?_
      rw [hterm0 I, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hsum_c : Summable c := Complex.summable_ofReal.mp hsum_cC
    have htsum_c : (∑' I, c I) = 1 := by
      have ht0 := hsum 0 le_rfl
      rw [Complex.ofReal_zero] at ht0
      simp_rw [hterm0] at ht0
      rw [eval_zero_chebyshevPosRayPoly, tsum_mul_right] at ht0
      have hcC_one : (∑' I, (c I : ℂ)) = 1 :=
        mul_right_cancel₀ hne (ht0.trans (one_mul _).symm)
      rw [← Complex.ofReal_tsum] at hcC_one
      exact_mod_cast hcC_one
    exact ⟨c, hc_nonneg, hsum_c, htsum_c, hc_eq⟩
  · rintro ⟨c, _, hsum_c, htsum_c, hc_eq⟩ t ht
    have hterm : ∀ I : ℤ × (κ → ℤ),
        (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) =
          (c I : ℂ) * (chebyshevPosRayPoly (2 * d)).eval (t : ℂ) := fun I ↦ by
      have heval := congrArg (eval (t : ℂ)) (hc_eq I)
      rw [eval_mul, eval_C, eval_mul, eval_C, mul_comm] at heval
      exact heval
    simp_rw [hterm]
    have hsum_cC : Summable (fun I : ℤ × (κ → ℤ) ↦ (c I : ℂ)) :=
      Complex.summable_ofReal.mpr hsum_c
    refine ⟨hsum_cC.mul_right _, ?_⟩
    rw [tsum_mul_right, ← Complex.ofReal_tsum, htsum_c, Complex.ofReal_one, one_mul]

/-- Polynomial-level formulation of the sharp countable dyadic decomposition: for any polynomial
`p : ℂ[X]` represented on `[0, ∞)` by a convergent dyadic series `p(t) = ∑' I, p_I(t) |I|` with
`deg p_I ≤ 2(d - 1)` (`0 < d`) and `p_I(t) ≥ 0` on `[0, ∞)`, one has
`p = chebyshevPosRayPoly (2 * d)` if and only if there exists a summable nonnegative scalar family
`c` with `∑' I, c I = 1` and `C |I| * p_I = C (c I) * chebyshevPosRayPoly (2 * d)` for all `I`. -/
theorem eq_chebyshevPosRayPoly_of_dyadic_tsum_iff {κ : Type*} [Fintype κ]
    {p : ℂ[X]} {pFam : ℤ × (κ → ℤ) → ℂ[X]} {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ I : ℤ × (κ → ℤ), ∀ j > 2 * (d - 1), (pFam I).coeff j = 0)
    (hnonneg : ∀ I : ℤ × (κ → ℤ), ∀ t : ℝ, 0 ≤ t → 0 ≤ (pFam I).eval (t : ℂ))
    (hsummable : ∀ t : ℝ, 0 ≤ t →
      Summable (fun I : ℤ × (κ → ℤ) ↦
        (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)))
    (hp : ∀ t : ℝ, 0 ≤ t →
      p.eval (t : ℂ) = ∑' I : ℤ × (κ → ℤ),
        (pFam I).eval (t : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)) :
    p = chebyshevPosRayPoly (2 * d) ↔
      ∃ c : ℤ × (κ → ℤ) → ℝ, (∀ I, 0 ≤ c I) ∧ Summable c ∧ (∑' I, c I) = 1 ∧
        ∀ I, C (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) * pFam I =
          C (c I : ℂ) * chebyshevPosRayPoly (2 * d) := by
  rw [← dyadic_tsum_eq_chebyshevPosRayPoly_iff hd hdeg hnonneg]
  constructor
  · intro hp_eq t ht
    refine ⟨hsummable t ht, ?_⟩
    rw [← hp t ht, hp_eq]
  · intro hall
    have hinj : Function.Injective (fun t : ℝ ↦ (t : ℂ)) := Complex.ofReal_injective
    refine eq_of_infinite_eval_eq _ _
      (((Set.Ici_infinite (0 : ℝ)).image hinj.injOn).mono ?_)
    rintro z ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht
    change p.eval (t : ℂ) = (chebyshevPosRayPoly (2 * d)).eval (t : ℂ)
    rw [hp t ht0, (hall t ht0).2]

/-- Existence of a polynomial $p$ and dyadic family $p_I$ on standard dyadic intervals
$\mathcal{D} = \mathbb{Z} \times (\mathrm{Fin}\, 1 \to \mathbb{Z})$ in $\mathbb{R}^1$ with Lebesgue
measure $|I| = \mathrm{volume.real}(\mathrm{dyadicCube}\, I.1\, I.2)$ for any $d > 0$ such that
$p$ and $p_I$ have degree at most $2(d - 1)$ and are nonnegative on $[0, \infty)$, $p$ satisfies
$\|p(s)\| \le s^{-1}(1 + s)^{2d}$ for all $s > 0$ and $p(s) = \sum_{I \in \mathcal{D}} p_I(s) |I|$
for all $s \in \mathbb{R}$, and every weighted summand satisfies $|I| p_I = c_I p_{2d}$ with
$c_I \ge 0$, yet $p \neq p_{2d}$ and $p(0) \neq p_{2d}(0)$ (when $\sum_{I \in \mathcal{D}} c_I \neq
1$). -/
theorem exists_dyadic_sum_multiple_ne_chebyshevPosRayPoly {d : ℕ} (hd : 0 < d) :
    ∃ (p : ℂ[X]) (pFam : ℤ × (Fin 1 → ℤ) → ℂ[X]),
      (∀ j > 2 * (d - 1), p.coeff j = 0) ∧
      (∀ I, ∀ j > 2 * (d - 1), (pFam I).coeff j = 0) ∧
      (∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval (s : ℂ)) ∧
      (∀ I, ∀ s : ℝ, 0 ≤ s → 0 ≤ (pFam I).eval (s : ℂ)) ∧
      (∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ (2 * d)) ∧
      (∀ z : ℂ, Summable (fun I : ℤ × (Fin 1 → ℤ) ↦
        (pFam I).eval z * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ))) ∧
      (∀ s : ℝ, p.eval (s : ℂ) = ∑' I : ℤ × (Fin 1 → ℤ),
        (pFam I).eval (s : ℂ) * (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ)) ∧
      (∀ I : ℤ × (Fin 1 → ℤ), ∃ c : ℝ, 0 ≤ c ∧
        C (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) * pFam I =
          C (c : ℂ) * chebyshevPosRayPoly (2 * d)) ∧
      p ≠ chebyshevPosRayPoly (2 * d) ∧
      p.eval 0 ≠ (chebyshevPosRayPoly (2 * d)).eval 0 := by
  classical
  let I₀ : ℤ × (Fin 1 → ℤ) := (0, 0)
  let p : ℂ[X] := C (1 / 2 : ℂ) * chebyshevPosRayPoly (2 * d)
  let pFam : ℤ × (Fin 1 → ℤ) → ℂ[X] := fun I ↦ if I = I₀ then p else 0
  have hvol₀ : volume.real (TauCeti.dyadicCube I₀.1 I₀.2) = 1 := by
    simp [I₀, Measure.real, TauCeti.volume_dyadicCube]
  have hp_deg : ∀ j > 2 * (d - 1), p.coeff j = 0 := fun j hj ↦ by
    rw [coeff_C_mul, coeff_chebyshevPosRayPoly_two_mul_eq_zero_of_gt hd hj, mul_zero]
  have hp_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval (s : ℂ) := fun s hs ↦ by
    rw [eval_mul, eval_C]
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by simp
    exact mul_nonneg hhalf (eval_chebyshevPosRayPoly_nonneg (2 * d) hs)
  refine ⟨p, pFam, hp_deg, ?_, hp_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I j hj
    by_cases hI : I = I₀ <;> simp [pFam, hI, hp_deg j hj]
  · intro I s hs
    by_cases hI : I = I₀ <;> simp [pFam, hI, hp_nonneg s hs]
  · intro s hs
    rw [eval_mul, eval_C, norm_mul]
    have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hnorm_half]
    have hbound := norm_eval_chebyshevPosRayPoly_le (2 * d) hs
    have hpos : 0 ≤ s⁻¹ * (1 + s) ^ (2 * d) := by positivity
    linarith
  · intro z
    refine summable_of_ne_finset_zero (s := {I₀}) fun I hI ↦ ?_
    have hne : I ≠ I₀ := Finset.notMem_singleton.mp hI
    simp [pFam, hne]
  · intro s
    rw [tsum_eq_single I₀]
    · simp [pFam, hvol₀]
    · intro I hne
      simp [pFam, hne]
  · intro I
    by_cases hI : I = I₀
    · refine ⟨1 / 2, by norm_num, ?_⟩
      subst hI
      simp [pFam, p, hvol₀]
    · exact ⟨0, le_rfl, by simp [pFam, hI]⟩
  · intro heq
    have heval := congrArg (eval 0) heq
    rw [eval_mul, eval_C, eval_zero_chebyshevPosRayPoly] at heval
    have hne : ((2 * d : ℕ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have hhalf_eq : (1 / 2 : ℂ) = 1 :=
      mul_right_cancel₀ hne (heval.trans (one_mul _).symm)
    norm_num at hhalf_eq
  · rw [eval_mul, eval_C, eval_zero_chebyshevPosRayPoly]
    intro heval
    have hne : ((2 * d : ℕ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have hhalf_eq : (1 / 2 : ℂ) = 1 :=
      mul_right_cancel₀ hne (heval.trans (one_mul _).symm)
    norm_num at hhalf_eq

end Polynomial

end Papers.arxiv_2110_10730
