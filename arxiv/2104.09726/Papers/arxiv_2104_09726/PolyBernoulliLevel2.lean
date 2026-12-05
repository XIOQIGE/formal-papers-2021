module

public import Papers.arxiv_2104_09726.StirlingExpressions
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Poly-Bernoulli Numbers with Level $2$: Algebraic Theory and Expressions

This module formalizes the formal generating series definition, odd-index vanishing, small-index
values, explicit Stirling and multinomial expressions, and classical Bernoulli recurrence for the
poly-Bernoulli numbers with level $2$ from Sections 3 and 4 of Takao Komatsu, *Stirling numbers
with level $2$ and poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726`).

## Main declarations

- `polylogLevel2QuotSeries`, `polylogLevel2Series`,
  `polyBernoulliLevel2EGF`, `twoTanHalfSeries`,
  `polyBernoulliLevel2EGF_sub_one`: formal generating series for $\mathrm{Li}_{2, k}$,
  $\mathfrak{B}_n^{(k)}$, and $2\tan(X/2)$, together with their differential recurrence.
- `polyBernoulliLevel2`, `polyBernoulliLevel2_two_mul_add_one`, `polyBernoulliLevel2_two_mul`,
  `polyBernoulliLevel2_two_mul_eq_sum_multinomial`, `polyBernoulliLevel2_sub_one_eq`:
  definition of $\mathfrak{B}_n^{(k)}$, odd-index vanishing, explicit level-$2$ Stirling formula
  (Theorem `th1`), multinomial formula (Theorem `th:exp`), classical Bernoulli recurrence
  (Theorem `th:relation-bbb`), and exact evaluations for $0 \le 2n \le 10$ (including the corrected
  $-1209600/9^k$ term in $\mathfrak{B}_{10}^{(k)}$).
- `exists_polyBernoulliLevel2_witness`: concrete non-vacuity and nontriviality witness.

## Source correspondence

- `main.tex`, Section 3 (lines 320–330): formal definitions of
  $\mathrm{Li}_{2,k}(z)$ and $\mathfrak{B}_n^{(k)}$, and odd-index vanishing.
- `main.tex`, Section 4 (lines 380–485): explicit table of
  $\mathfrak{B}_{2n}^{(k)}$ ($0 \le 2n \le 10$), Theorem `th1`, Theorem `th:exp`, and Theorem
  `th:relation-bbb`.

## Formalization Notes

- Section 4 (line 389) prints $-32659200 / 9^k$ in the formula for $\mathfrak{B}_{10}^{(k)}$;
  the exact value verified in `polyBernoulliLevel2_ten_right` has $-1209600 / 9^k$, and the
  printed formula is disproved for all $k \in \mathbb{Z}$ in `polyBernoulliLevel2_ten_ne_printed`.
-/

@[expose] public section

open Finset PowerSeries
open scoped Topology PowerSeries

namespace Papers.arxiv_2104_09726

/-! ### Formal level-2 polylogarithm, tangent, and poly-Bernoulli generating series -/

section PolyBernoulliSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Quotient polylogarithm series with level $2$,
$\frac{\mathrm{Li}_{2, k}(X)}{X} = \sum_{m=0}^{\infty} \frac{X^{2m}}{(2m + 1)^k}
\in R\llbracket X \rrbracket$. -/
def polylogLevel2QuotSeries (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n % 2 = 0 then algebraMap ℚ R (((n + 1 : ℚ) ^ k)⁻¹) else 0

/-- Unfolding identity for `polylogLevel2QuotSeries`. -/
theorem polylogLevel2QuotSeries_def (k : ℤ) :
    polylogLevel2QuotSeries R k =
      PowerSeries.mk fun n ↦
        if n % 2 = 0 then algebraMap ℚ R (((n + 1 : ℚ) ^ k)⁻¹) else 0 :=
  rfl

@[simp, grind =]
theorem coeff_polylogLevel2QuotSeries (k : ℤ) (n : ℕ) :
    coeff n (polylogLevel2QuotSeries R k) =
      if n % 2 = 0 then algebraMap ℚ R (((n + 1 : ℚ) ^ k)⁻¹) else 0 :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_polylogLevel2QuotSeries (k : ℤ) :
    constantCoeff (polylogLevel2QuotSeries R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_polylogLevel2QuotSeries]
  simp

@[simp]
theorem map_polylogLevel2QuotSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (k : ℤ) :
    PowerSeries.map f (polylogLevel2QuotSeries R k) = polylogLevel2QuotSeries S k := by
  ext n
  rw [coeff_map, coeff_polylogLevel2QuotSeries, coeff_polylogLevel2QuotSeries]
  split_ifs <;> simp

/-- Formal polylogarithm series with level $2$ (Section 3, line 322):
$\mathrm{Li}_{2, k}(X) = \sum_{m=0}^{\infty} \frac{X^{2m + 1}}{(2m + 1)^k}
\in R\llbracket X \rrbracket$. -/
noncomputable def polylogLevel2Series (k : ℤ) : R⟦X⟧ :=
  PowerSeries.X * polylogLevel2QuotSeries R k

/-- Unfolding identity for `polylogLevel2Series`. -/
theorem polylogLevel2Series_def (k : ℤ) :
    polylogLevel2Series R k = PowerSeries.X * polylogLevel2QuotSeries R k :=
  rfl

@[simp, grind =]
theorem coeff_polylogLevel2Series (k : ℤ) (n : ℕ) :
    coeff n (polylogLevel2Series R k) =
      if n % 2 = 1 then algebraMap ℚ R (((n : ℚ) ^ k)⁻¹) else 0 := by
  rw [polylogLevel2Series_def]
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_polylogLevel2QuotSeries]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 = 1 := by omega
      rw [ite_eq_left hn, ite_eq_left hn1]
      push_cast; rfl
    · have hn1 : (n + 1) % 2 ≠ 1 := by omega
      rw [ite_eq_right hn, ite_eq_right hn1]

@[simp]
theorem map_polylogLevel2Series {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    PowerSeries.map f (polylogLevel2Series R k) = polylogLevel2Series S k := by
  rw [polylogLevel2Series_def, polylogLevel2Series_def, map_mul, map_X,
    map_polylogLevel2QuotSeries]

private lemma X_mul_derivative_polylogLevel2Series (k : ℤ) :
    (PowerSeries.X : R⟦X⟧) * d⁄dX (polylogLevel2Series R k) = polylogLevel2Series R (k - 1) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_polylogLevel2Series, coeff_polylogLevel2Series]
    split_ifs with h
    · rw [← map_one (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) n,
        ← map_add (algebraMap ℚ R), ← map_mul (algebraMap ℚ R)]
      congr 1
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_add_one, zpow_sub₀ hn1, zpow_one]
      field_simp [hn1]
    · rw [zero_mul]

/-- `twoSinHalfSeries R` satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_twoSinHalfSeries : HasSubst (twoSinHalfSeries R) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_twoSinHalfSeries R)

/-- Formal exponential generating series of poly-Bernoulli numbers with level $2$
(Section 3, line 327):
$\frac{\mathrm{Li}_{2, k}(2\sin(X/2))}{2\sin(X/2)} = \sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)}
\frac{X^n}{n!} \in R\llbracket X \rrbracket$. -/
noncomputable def polyBernoulliLevel2EGF (k : ℤ) : R⟦X⟧ :=
  (polylogLevel2QuotSeries R k).subst (twoSinHalfSeries R)

/-- Unfolding identity for `polyBernoulliLevel2EGF`. -/
theorem polyBernoulliLevel2EGF_def (k : ℤ) :
    polyBernoulliLevel2EGF R k = (polylogLevel2QuotSeries R k).subst (twoSinHalfSeries R) :=
  rfl

private lemma coeff_twoSinHalfSeries_pow_zero_of_lt {A : Type*} [CommRing A] [Algebra ℚ A]
    (d r : ℕ) (hr : r < d) :
    coeff r ((twoSinHalfSeries A) ^ d) = 0 := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · have hp2' : constantCoeff (twoSinHalfSeries A) = 0 := constantCoeff_twoSinHalfSeries A
      rw [hp2, coeff_zero_eq_constantCoeff_apply, hp2', mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

/-- Ring homomorphisms of commutative $\mathbb{Q}$-algebras preserve `polyBernoulliLevel2EGF`. -/
@[simp]
theorem map_polyBernoulliLevel2EGF {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    PowerSeries.map f (polyBernoulliLevel2EGF R k) = polyBernoulliLevel2EGF S k := by
  ext n
  rw [coeff_map, polyBernoulliLevel2EGF_def, polyBernoulliLevel2EGF_def,
    coeff_subst' (hasSubst_twoSinHalfSeries R), coeff_subst' (hasSubst_twoSinHalfSeries S)]
  have hfinR :
      (Function.support fun d : ℕ ↦
        coeff d (polylogLevel2QuotSeries R k) • coeff n ((twoSinHalfSeries R) ^ d)) ⊆
        Finset.range (n + 1) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    apply hd
    rw [coeff_twoSinHalfSeries_pow_zero_of_lt d n (by omega), smul_zero]
  have hfinS :
      (Function.support fun d : ℕ ↦
        coeff d (polylogLevel2QuotSeries S k) • coeff n ((twoSinHalfSeries S) ^ d)) ⊆
        Finset.range (n + 1) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    apply hd
    rw [coeff_twoSinHalfSeries_pow_zero_of_lt d n (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hfinR, finsum_eq_sum_of_support_subset _ hfinS, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← coeff_map f, map_polylogLevel2QuotSeries,
    ← coeff_map f, map_pow, map_twoSinHalfSeries]

/-- Multiplication identity $2\sin(X/2) \cdot \mathrm{EGF}(\mathfrak{B}^{(k)}) =
\mathrm{Li}_{2, k}(2\sin(X/2))$ in $R\llbracket X \rrbracket$. -/
theorem twoSinHalfSeries_mul_polyBernoulliLevel2EGF (k : ℤ) :
    twoSinHalfSeries R * polyBernoulliLevel2EGF R k =
      (polylogLevel2Series R k).subst (twoSinHalfSeries R) := by
  rw [polyBernoulliLevel2EGF_def, polylogLevel2Series_def,
    subst_mul (hasSubst_twoSinHalfSeries R), subst_X (hasSubst_twoSinHalfSeries R)]

/-- Formal power series for $2 \tan(X / 2)$ over any commutative $\mathbb{Q}$-algebra $R$:
$\sum_{m=0}^{\infty} \frac{4((-1)^{m+1} - (-4)^{m+1}) B_{2m+2}}{(2m + 2)!} X^{2m + 1}$. -/
def twoTanHalfSeries : R⟦X⟧ :=
  PowerSeries.mk fun r ↦
    if r % 2 = 1 then
      algebraMap ℚ R (4 * ((-1 : ℚ) ^ ((r + 1) / 2) - (-4 : ℚ) ^ ((r + 1) / 2)) *
        _root_.bernoulli (r + 1) / ((r + 1).factorial : ℚ))
    else 0

/-- Unfolding identity for `twoTanHalfSeries`. -/
theorem twoTanHalfSeries_def :
    twoTanHalfSeries R =
      PowerSeries.mk fun r ↦
        if r % 2 = 1 then
          algebraMap ℚ R (4 * ((-1 : ℚ) ^ ((r + 1) / 2) - (-4 : ℚ) ^ ((r + 1) / 2)) *
            _root_.bernoulli (r + 1) / ((r + 1).factorial : ℚ))
        else 0 :=
  rfl

@[simp, grind =]
theorem coeff_twoTanHalfSeries (r : ℕ) :
    coeff r (twoTanHalfSeries R) =
      if r % 2 = 1 then
        algebraMap ℚ R (4 * ((-1 : ℚ) ^ ((r + 1) / 2) - (-4 : ℚ) ^ ((r + 1) / 2)) *
          _root_.bernoulli (r + 1) / ((r + 1).factorial : ℚ))
      else 0 :=
  coeff_mk _ _

@[simp]
theorem map_twoTanHalfSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (twoTanHalfSeries R) = twoTanHalfSeries S := by
  ext r
  rw [coeff_map, coeff_twoTanHalfSeries, coeff_twoTanHalfSeries]
  split_ifs <;> simp

private lemma deriv_twoSinHalfSeries_eq_rescale_cosh_complex :
    d⁄dX (twoSinHalfSeries ℂ) = PowerSeries.rescale (Complex.I / 2) (PowerSeries.cosh ℂ) := by
  ext n
  rw [coeff_derivative, coeff_twoSinHalfSeries, coeff_rescale, coeff_cosh]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd : (m + m + 1) % 2 = 1 := by omega
    have heven : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_left hodd, ite_eq_left heven, show (m + m + 1) / 2 = m by omega,
      show m + m + 1 - 1 = 2 * m by omega, ← two_mul, Nat.factorial_succ (2 * m)]
    simp only [eq_ratCast]
    have hI2 : (Complex.I / 2) ^ (2 * m) = (-1 : ℂ) ^ m / (2 : ℂ) ^ (2 * m) := by
      rw [div_pow, pow_mul, Complex.I_sq]
    rw [hI2]
    push_cast
    have hfac : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m : (2 * (m : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    have hpow : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hfac, h2m, hpow]
  · have hne : (2 * m + 1 + 1) % 2 ≠ 1 := by omega
    have hne_ev : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    rw [ite_eq_right hne, ite_eq_right hne_ev, zero_mul, mul_zero]

private lemma twoSinHalfSeries_eq_rescale_sinh_complex :
    twoSinHalfSeries ℂ =
      PowerSeries.C (-2 * Complex.I) *
        PowerSeries.rescale (Complex.I / 2) (PowerSeries.sinh ℂ) := by
  ext n
  rw [coeff_twoSinHalfSeries, coeff_C_mul, coeff_rescale, coeff_sinh]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hne : (m + m) % 2 ≠ 1 := by omega
    have hne_odd : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    rw [ite_eq_right hne, ite_eq_right hne_odd, mul_zero, mul_zero]
  · have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hodd' : Odd (2 * m + 1) := odd_two_mul_add_one m
    rw [ite_eq_left hodd, ite_eq_left hodd', show (2 * m + 1) / 2 = m by omega,
      Nat.add_sub_cancel]
    simp only [eq_ratCast]
    have hI2 : (Complex.I / 2) ^ (2 * m + 1) =
        Complex.I * (-1 : ℂ) ^ m / (2 : ℂ) ^ (2 * m + 1) := by
      rw [div_pow, pow_succ', pow_mul, Complex.I_sq]
    rw [hI2]
    push_cast
    have hfac : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow1 : (2 : ℂ) ^ (2 * m + 1) = 2 * (2 : ℂ) ^ (2 * m) := by rw [pow_succ']
    rw [hpow1]
    field_simp [hfac, hpow]
    rw [Complex.I_sq]
    norm_num

private lemma twoTanHalfSeries_eq_rescale_rescaledBernoulli_complex :
    twoTanHalfSeries ℂ =
      PowerSeries.C (2 * Complex.I) *
        PowerSeries.rescale (Complex.I / 2) (PowerSeries.rescaledBernoulli ℂ) := by
  ext r
  rw [coeff_twoTanHalfSeries, coeff_C_mul, coeff_rescale, coeff_rescaledBernoulli]
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hne : (m + m) % 2 ≠ 1 := by omega
    have hne_odd : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    rw [ite_eq_right hne, ite_eq_right hne_odd, mul_zero, mul_zero]
  · have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hodd' : Odd (2 * m + 1) := odd_two_mul_add_one m
    rw [ite_eq_left hodd, ite_eq_left hodd', show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    simp only [eq_ratCast]
    have hI2 : (Complex.I / 2) ^ (2 * m + 1) =
        Complex.I * (-1 : ℂ) ^ m / (2 : ℂ) ^ (2 * m + 1) := by
      rw [div_pow, pow_succ', pow_mul, Complex.I_sq]
    have hm4pow : (-4 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * (4 : ℂ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    have h16pow : (16 : ℂ) ^ (m + 1) = (4 : ℂ) ^ (m + 1) * (4 : ℂ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    have h4pow : (4 : ℂ) ^ (m + 1) = (2 : ℂ) ^ (2 * (m + 1)) := by rw [pow_mul]; norm_num
    push_cast
    rw [hI2, hm4pow, h16pow, h4pow]
    have hfac : ((2 * (m + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : ℂ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2' : (2 : ℂ) ^ (2 * (m + 1)) = 2 * (2 : ℂ) ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    rw [h2', pow_succ' (-1 : ℂ) m]
    field_simp [hfac, h2]
    rw [Complex.I_sq]
    ring

/-- Formal trigonometric identity $(2 \sin(X/2))' \cdot (2 \tan(X/2)) = 2 \sin(X/2)$
in $R\llbracket X \rrbracket$. -/
theorem deriv_twoSinHalfSeries_mul_twoTanHalfSeries :
    d⁄dX (twoSinHalfSeries R) * twoTanHalfSeries R = twoSinHalfSeries R := by
  suffices hQ : d⁄dX (twoSinHalfSeries ℚ) * twoTanHalfSeries ℚ = twoSinHalfSeries ℚ by
    have hmap := congrArg (PowerSeries.map (algebraMap ℚ R)) hQ
    have hderiv_map : PowerSeries.map (algebraMap ℚ R) (d⁄dX (twoSinHalfSeries ℚ)) =
        d⁄dX (twoSinHalfSeries R) := by
      ext n
      rw [coeff_map, coeff_derivative, coeff_derivative, coeff_twoSinHalfSeries,
        coeff_twoSinHalfSeries]
      split_ifs <;> simp
    rw [map_mul, hderiv_map, map_twoTanHalfSeries, map_twoSinHalfSeries] at hmap
    exact hmap
  have hC : d⁄dX (twoSinHalfSeries ℂ) * twoTanHalfSeries ℂ = twoSinHalfSeries ℂ := by
    rw [deriv_twoSinHalfSeries_eq_rescale_cosh_complex,
      twoTanHalfSeries_eq_rescale_rescaledBernoulli_complex,
      twoSinHalfSeries_eq_rescale_sinh_complex]
    have hres := congrArg (PowerSeries.rescale (Complex.I / 2))
      (PowerSeries.cosh_mul_rescaledBernoulli ℂ)
    rw [map_mul, map_neg] at hres
    calc PowerSeries.rescale (Complex.I / 2) (PowerSeries.cosh ℂ) *
            (PowerSeries.C (2 * Complex.I) *
              PowerSeries.rescale (Complex.I / 2) (PowerSeries.rescaledBernoulli ℂ))
        = PowerSeries.C (2 * Complex.I) *
            (PowerSeries.rescale (Complex.I / 2) (PowerSeries.cosh ℂ) *
              PowerSeries.rescale (Complex.I / 2) (PowerSeries.rescaledBernoulli ℂ)) := by ring
      _ = PowerSeries.C (2 * Complex.I) *
            (-PowerSeries.rescale (Complex.I / 2) (PowerSeries.sinh ℂ)) := by rw [hres]
      _ = PowerSeries.C (-2 * Complex.I) *
            PowerSeries.rescale (Complex.I / 2) (PowerSeries.sinh ℂ) := by
          rw [show (-2 * Complex.I : ℂ) = -(2 * Complex.I) by ring, map_neg, mul_neg, neg_mul]
  ext n
  apply Rat.cast_injective (α := ℂ)
  have hderiv_mapC : PowerSeries.map (algebraMap ℚ ℂ) (d⁄dX (twoSinHalfSeries ℚ)) =
      d⁄dX (twoSinHalfSeries ℂ) := by
    ext r
    rw [coeff_map, coeff_derivative, coeff_derivative, coeff_twoSinHalfSeries,
      coeff_twoSinHalfSeries]
    split_ifs <;> simp
  have hc := congrArg (coeff n) hC
  rw [← hderiv_mapC, ← map_twoTanHalfSeries (R := ℚ) (S := ℂ) (algebraMap ℚ ℂ),
    ← map_mul, coeff_map, eq_ratCast] at hc
  have hcR := congrArg (coeff n)
    (map_twoSinHalfSeries (R := ℚ) (S := ℂ) (algebraMap ℚ ℂ))
  rw [coeff_map, eq_ratCast] at hcR
  exact hc.trans hcR.symm

/-- Formal recurrence identity for the poly-Bernoulli generating series with level $2$:
$\mathrm{EGF}(\mathfrak{B}^{(k - 1)}) = \mathrm{EGF}(\mathfrak{B}^{(k)}) +
2\tan(X/2) \cdot \frac{d}{dX}\mathrm{EGF}(\mathfrak{B}^{(k)})$. -/
theorem polyBernoulliLevel2EGF_sub_one (k : ℤ) :
    polyBernoulliLevel2EGF R (k - 1) =
      polyBernoulliLevel2EGF R k + twoTanHalfSeries R * d⁄dX (polyBernoulliLevel2EGF R k) := by
  suffices hQ :
      polyBernoulliLevel2EGF ℚ (k - 1) =
        polyBernoulliLevel2EGF ℚ k + twoTanHalfSeries ℚ * d⁄dX (polyBernoulliLevel2EGF ℚ k) by
    have hmap := congrArg (PowerSeries.map (algebraMap ℚ R)) hQ
    have hderiv_map :
        PowerSeries.map (algebraMap ℚ R) (d⁄dX (polyBernoulliLevel2EGF ℚ k)) =
          d⁄dX (polyBernoulliLevel2EGF R k) := by
      ext n
      rw [coeff_map, coeff_derivative, coeff_derivative, map_mul,
        ← coeff_map (algebraMap ℚ R), map_polyBernoulliLevel2EGF]
      simp
    rw [map_polyBernoulliLevel2EGF, map_add, map_polyBernoulliLevel2EGF, map_mul,
      map_twoTanHalfSeries, hderiv_map] at hmap
    exact hmap
  have hs := hasSubst_twoSinHalfSeries ℚ
  have hdiff := congrArg d⁄dX (twoSinHalfSeries_mul_polyBernoulliLevel2EGF ℚ k)
  rw [Derivation.leibniz, derivative_subst hs, smul_eq_mul, smul_eq_mul] at hdiff
  have hrel :
      twoSinHalfSeries ℚ * ((d⁄dX (polylogLevel2Series ℚ k)).subst (twoSinHalfSeries ℚ)) =
        twoSinHalfSeries ℚ * polyBernoulliLevel2EGF ℚ (k - 1) := by
    calc twoSinHalfSeries ℚ * ((d⁄dX (polylogLevel2Series ℚ k)).subst (twoSinHalfSeries ℚ))
        = (PowerSeries.X * d⁄dX (polylogLevel2Series ℚ k)).subst (twoSinHalfSeries ℚ) := by
          rw [subst_mul hs, subst_X hs]
      _ = (polylogLevel2Series ℚ (k - 1)).subst (twoSinHalfSeries ℚ) := by
          rw [X_mul_derivative_polylogLevel2Series]
      _ = twoSinHalfSeries ℚ * polyBernoulliLevel2EGF ℚ (k - 1) :=
          (twoSinHalfSeries_mul_polyBernoulliLevel2EGF ℚ (k - 1)).symm
  have hcancel_sin : ∀ f g : ℚ⟦X⟧,
      twoSinHalfSeries ℚ * f = twoSinHalfSeries ℚ * g → f = g := by
    intro f g hfg
    let U : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ coeff (n + 1) (twoSinHalfSeries ℚ)
    have hsin : twoSinHalfSeries ℚ = PowerSeries.X * U := by
      ext r
      cases r with
      | zero => simp [coeff_zero_X_mul]
      | succ r => simp [coeff_succ_X_mul, U]
    have hU : IsUnit U := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
      simp [U]
    have hX : PowerSeries.X * (U * f) = PowerSeries.X * (U * g) := by
      calc PowerSeries.X * (U * f) = twoSinHalfSeries ℚ * f := by rw [hsin, mul_assoc]
        _ = twoSinHalfSeries ℚ * g := hfg
        _ = PowerSeries.X * (U * g) := by rw [hsin, mul_assoc]
    have hUf : U * f = U * g := by
      ext r
      have hc := congrArg (coeff (r + 1)) hX
      simpa only [coeff_succ_X_mul] using hc
    exact hU.mul_left_cancel hUf
  have hderiv_sub :
      (d⁄dX (polylogLevel2Series ℚ k)).subst (twoSinHalfSeries ℚ) =
        polyBernoulliLevel2EGF ℚ (k - 1) :=
    hcancel_sin _ _ hrel
  rw [hderiv_sub] at hdiff
  have hcos_unit : IsUnit (d⁄dX (twoSinHalfSeries ℚ)) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative,
      coeff_twoSinHalfSeries]
    norm_num
  have hprod :
      d⁄dX (twoSinHalfSeries ℚ) * polyBernoulliLevel2EGF ℚ (k - 1) =
        d⁄dX (twoSinHalfSeries ℚ) *
          (polyBernoulliLevel2EGF ℚ k +
            twoTanHalfSeries ℚ * d⁄dX (polyBernoulliLevel2EGF ℚ k)) := by
    calc d⁄dX (twoSinHalfSeries ℚ) * polyBernoulliLevel2EGF ℚ (k - 1)
        = polyBernoulliLevel2EGF ℚ (k - 1) * d⁄dX (twoSinHalfSeries ℚ) := mul_comm _ _
      _ = twoSinHalfSeries ℚ * d⁄dX (polyBernoulliLevel2EGF ℚ k) +
            polyBernoulliLevel2EGF ℚ k * d⁄dX (twoSinHalfSeries ℚ) := hdiff.symm
      _ = d⁄dX (twoSinHalfSeries ℚ) * polyBernoulliLevel2EGF ℚ k +
            (d⁄dX (twoSinHalfSeries ℚ) * twoTanHalfSeries ℚ) *
              d⁄dX (polyBernoulliLevel2EGF ℚ k) := by
          rw [deriv_twoSinHalfSeries_mul_twoTanHalfSeries, mul_comm (polyBernoulliLevel2EGF ℚ k),
            add_comm]
      _ = d⁄dX (twoSinHalfSeries ℚ) *
            (polyBernoulliLevel2EGF ℚ k +
              twoTanHalfSeries ℚ * d⁄dX (polyBernoulliLevel2EGF ℚ k)) := by ring
  exact hcos_unit.mul_left_cancel hprod

end PolyBernoulliSeries

/-! ### Poly-Bernoulli numbers with level $2$: definitions, Section 4 formulas, and values -/

/-- Poly-Bernoulli numbers with level $2$, $\mathfrak{B}_n^{(k)} \in \mathbb{Q}$, defined by the
generating series $\frac{\mathrm{Li}_{2, k}(2\sin(X/2))}{2\sin(X/2)} = \sum_{n=0}^{\infty}
\mathfrak{B}_n^{(k)} \frac{X^n}{n!}$ (Section 3, line 327). -/
noncomputable def polyBernoulliLevel2 (k : ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (polyBernoulliLevel2EGF ℚ k)

/-- Unfolding identity for `polyBernoulliLevel2`. -/
theorem polyBernoulliLevel2_def (k : ℤ) (n : ℕ) :
    polyBernoulliLevel2 k n =
      (n.factorial : ℚ) * PowerSeries.coeff n (polyBernoulliLevel2EGF ℚ k) :=
  rfl

/-- Coefficient extraction for `polyBernoulliLevel2EGF R k` over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem coeff_polyBernoulliLevel2EGF (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (polyBernoulliLevel2EGF R k) =
      algebraMap ℚ R (polyBernoulliLevel2 k n / (n.factorial : ℚ)) := by
  have hmap := congrArg (PowerSeries.coeff n)
    (map_polyBernoulliLevel2EGF (R := ℚ) (S := R) (algebraMap ℚ R) k)
  rw [PowerSeries.coeff_map] at hmap
  rw [← hmap, polyBernoulliLevel2_def]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  congr 1
  field_simp [hfac]

/-- Odd-indexed poly-Bernoulli numbers with level $2$ vanish: $\mathfrak{B}_{2n + 1}^{(k)} = 0$
(Section 3, line 330). -/
@[simp]
theorem polyBernoulliLevel2_two_mul_add_one (k : ℤ) (n : ℕ) :
    polyBernoulliLevel2 k (2 * n + 1) = 0 := by
  rw [polyBernoulliLevel2_def, polyBernoulliLevel2EGF_def,
    PowerSeries.coeff_subst' (hasSubst_twoSinHalfSeries ℚ)]
  have h0 : ∀ d : ℕ, PowerSeries.coeff d (polylogLevel2QuotSeries ℚ k) •
      PowerSeries.coeff (2 * n + 1) ((twoSinHalfSeries ℚ) ^ d) = 0 := by
    intro d
    rw [coeff_polylogLevel2QuotSeries]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := Nat.even_iff.mpr hd
      rw [← two_mul, twoSinHalfSeries_pow_two_mul, PowerSeries.coeff_mk,
        ite_eq_right (by omega), smul_zero]
    · rw [zero_smul]
  rw [finsum_eq_zero_of_forall_eq_zero h0, mul_zero]

/-- Explicit level-$2$ Stirling expression for $\mathfrak{B}_{2n}^{(k)}$ (Theorem `th1`, line 402):
for every $n \in \mathbb{N}$ and $k \in \mathbb{Z}$,
$\mathfrak{B}_{2n}^{(k)} = \sum_{m=0}^n \genfrac{\{}{\}}{0pt}{}{n}{m}_2
\frac{(-1)^{n - m} (2m)!}{(2m + 1)^k}$. -/
theorem polyBernoulliLevel2_two_mul (k : ℤ) (n : ℕ) :
    polyBernoulliLevel2 k (2 * n) =
      ∑ m ∈ Finset.range (n + 1),
        (stirlingSecondLevel 2 n m : ℚ) * (-1 : ℚ) ^ (n - m) *
          ((2 * m).factorial : ℚ) / ((2 * m + 1 : ℚ) ^ k) := by
  rw [polyBernoulliLevel2_def, polyBernoulliLevel2EGF_def,
    PowerSeries.coeff_subst' (hasSubst_twoSinHalfSeries ℚ)]
  have hfin :
      (fun d : ℕ ↦ PowerSeries.coeff d (polylogLevel2QuotSeries ℚ k) •
          PowerSeries.coeff (2 * n) ((twoSinHalfSeries ℚ) ^ d)) =
        fun d : ℕ ↦ if ∃ m ∈ Finset.range (n + 1), d = 2 * m then
          (stirlingSecondLevel 2 n (d / 2) : ℚ) * (-1 : ℚ) ^ (n - d / 2) *
            ((2 * (d / 2)).factorial : ℚ) / (((2 * n).factorial : ℚ) * ((d + 1 : ℚ) ^ k))
        else 0 := by
    ext d
    rw [coeff_polylogLevel2QuotSeries]
    by_cases hd1 : d % 2 = 0
    · rw [ite_eq_left hd1]
      by_cases hd2 : ∃ m ∈ Finset.range (n + 1), d = 2 * m
      · obtain ⟨m, hm, rfl⟩ := hd2
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [ite_eq_left ⟨m, hm, rfl⟩, twoSinHalfSeries_pow_two_mul,
          PowerSeries.coeff_mk,
          ite_eq_left (⟨by omega, by omega⟩ : (2 * n) % 2 = 0 ∧ 2 * m ≤ 2 * n),
          show (2 * n) / 2 = n by omega, show (2 * m) / 2 = m by omega, smul_eq_mul]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        push_cast
        ring
      · rw [ite_eq_right hd2]
        obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
        have hlt : n < m := by
          by_contra hle
          exact hd2 ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
        rw [twoSinHalfSeries_pow_two_mul, PowerSeries.coeff_mk,
          ite_eq_right (by omega : ¬ ((2 * n) % 2 = 0 ∧ 2 * m ≤ 2 * n)), smul_zero]
    · rw [ite_eq_right hd1, zero_smul]
      symm
      rw [ite_eq_right]
      intro ⟨m, _, hdm⟩
      omega
  have hsupp :
      Function.support (fun d : ℕ ↦ if ∃ m ∈ Finset.range (n + 1), d = 2 * m then
        (stirlingSecondLevel 2 n (d / 2) : ℚ) * (-1 : ℚ) ^ (n - d / 2) *
          ((2 * (d / 2)).factorial : ℚ) / (((2 * n).factorial : ℚ) * ((d + 1 : ℚ) ^ k))
      else 0) ⊆ (Finset.range (n + 1)).image (2 * ·) := by
    intro d hd
    rw [Function.mem_support] at hd
    by_contra hnot
    apply hd
    rw [ite_eq_right]
    intro ⟨m, hm, hdm⟩
    exact hnot (Finset.mem_image.mpr ⟨m, hm, hdm.symm⟩)
  rw [hfin, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [ite_eq_left ⟨m, hm, rfl⟩, show (2 * m) / 2 = m by omega]
  have hfac0 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hfac0]

/-- Zeroth poly-Bernoulli number with level $2$: $\mathfrak{B}_0^{(k)} = 1$. -/
@[simp]
theorem polyBernoulliLevel2_zero_right (k : ℤ) : polyBernoulliLevel2 k 0 = 1 := by
  rw [show (0 : ℕ) = 2 * 0 by rfl, polyBernoulliLevel2_two_mul]
  simp

private lemma stirlingSecondLevel_two_eval_small :
    stirlingSecondLevel 2 1 1 = 1 ∧
    stirlingSecondLevel 2 2 1 = 1 ∧
    stirlingSecondLevel 2 2 2 = 1 ∧
    stirlingSecondLevel 2 3 1 = 1 ∧
    stirlingSecondLevel 2 3 2 = 5 ∧
    stirlingSecondLevel 2 3 3 = 1 ∧
    stirlingSecondLevel 2 4 1 = 1 ∧
    stirlingSecondLevel 2 4 2 = 21 ∧
    stirlingSecondLevel 2 4 3 = 14 ∧
    stirlingSecondLevel 2 4 4 = 1 ∧
    stirlingSecondLevel 2 5 1 = 1 ∧
    stirlingSecondLevel 2 5 2 = 85 ∧
    stirlingSecondLevel 2 5 3 = 147 ∧
    stirlingSecondLevel 2 5 4 = 30 ∧
    stirlingSecondLevel 2 5 5 = 1 := by
  decide

/-- Explicit formula at $2n = 2$ (Section 4, line 385): $\mathfrak{B}_2^{(k)} = \frac{2}{3^k}$. -/
theorem polyBernoulliLevel2_two_right (k : ℤ) :
    polyBernoulliLevel2 k 2 = 2 / (3 : ℚ) ^ k := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, polyBernoulliLevel2_two_mul,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [stirlingSecondLevel_succ_zero, stirlingSecondLevel_self]
  norm_num [Nat.factorial]

/-- Explicit formula at $2n = 4$ (Section 4, line 386):
$\mathfrak{B}_4^{(k)} = -\frac{2}{3^k} + \frac{24}{5^k}$. -/
theorem polyBernoulliLevel2_four_right (k : ℤ) :
    polyBernoulliLevel2 k 4 = -2 / (3 : ℚ) ^ k + 24 / (5 : ℚ) ^ k := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, polyBernoulliLevel2_two_mul]
  simp only [Finset.sum_range_succ, stirlingSecondLevel_succ_zero]
  rw [stirlingSecondLevel_two_eval_small.2.1, stirlingSecondLevel_two_eval_small.2.2.1]
  norm_num [Nat.factorial]

/-- Explicit formula at $2n = 6$ (Section 4, line 387):
$\mathfrak{B}_6^{(k)} = \frac{2}{3^k} - \frac{120}{5^k} + \frac{720}{7^k}$. -/
theorem polyBernoulliLevel2_six_right (k : ℤ) :
    polyBernoulliLevel2 k 6 = 2 / (3 : ℚ) ^ k - 120 / (5 : ℚ) ^ k + 720 / (7 : ℚ) ^ k := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, polyBernoulliLevel2_two_mul]
  simp only [Finset.sum_range_succ, stirlingSecondLevel_succ_zero]
  rw [stirlingSecondLevel_two_eval_small.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.1]
  norm_num [Nat.factorial]
  ring

/-- Explicit formula at $2n = 8$ (Section 4, line 388):
$\mathfrak{B}_8^{(k)} = -\frac{2}{3^k} + \frac{504}{5^k} - \frac{10080}{7^k} +
\frac{40320}{9^k}$. -/
theorem polyBernoulliLevel2_eight_right (k : ℤ) :
    polyBernoulliLevel2 k 8 =
      -2 / (3 : ℚ) ^ k + 504 / (5 : ℚ) ^ k - 10080 / (7 : ℚ) ^ k + 40320 / (9 : ℚ) ^ k := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, polyBernoulliLevel2_two_mul]
  simp only [Finset.sum_range_succ, stirlingSecondLevel_succ_zero]
  rw [stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.2.2.1]
  norm_num [Nat.factorial]
  ring

/-- Corrected explicit formula at $2n = 10$ (Section 4, line 389, where the source prints
$-32659200 / 9^k$):
$\mathfrak{B}_{10}^{(k)} = \frac{2}{3^k} - \frac{2040}{5^k} + \frac{105840}{7^k} -
\frac{1209600}{9^k} + \frac{3628800}{11^k}$. -/
theorem polyBernoulliLevel2_ten_right (k : ℤ) :
    polyBernoulliLevel2 k 10 =
      2 / (3 : ℚ) ^ k - 2040 / (5 : ℚ) ^ k + 105840 / (7 : ℚ) ^ k -
        1209600 / (9 : ℚ) ^ k + 3628800 / (11 : ℚ) ^ k := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, polyBernoulliLevel2_two_mul]
  simp only [Finset.sum_range_succ, stirlingSecondLevel_succ_zero]
  rw [stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.2.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    stirlingSecondLevel_two_eval_small.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  norm_num [Nat.factorial]
  ring

/-- Counterexample showing Section 4 (line 389) misprints the coefficient of $9^{-k}$ in
$\mathfrak{B}_{10}^{(k)}$ as $-32659200$: for every $k \in \mathbb{Z}$, $\mathfrak{B}_{10}^{(k)}$
differs from the printed expression. -/
theorem polyBernoulliLevel2_ten_ne_printed (k : ℤ) :
    polyBernoulliLevel2 k 10 ≠
      2 / (3 : ℚ) ^ k - 2040 / (5 : ℚ) ^ k + 105840 / (7 : ℚ) ^ k -
        32659200 / (9 : ℚ) ^ k + 3628800 / (11 : ℚ) ^ k := by
  rw [polyBernoulliLevel2_ten_right]
  intro heq
  have h9 : (9 : ℚ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  have hdiff : (31449600 : ℚ) / (9 : ℚ) ^ k = 0 := by
    calc (31449600 : ℚ) / (9 : ℚ) ^ k
        = (2 / (3 : ℚ) ^ k - 2040 / (5 : ℚ) ^ k + 105840 / (7 : ℚ) ^ k -
            1209600 / (9 : ℚ) ^ k + 3628800 / (11 : ℚ) ^ k) -
          (2 / (3 : ℚ) ^ k - 2040 / (5 : ℚ) ^ k + 105840 / (7 : ℚ) ^ k -
            32659200 / (9 : ℚ) ^ k + 3628800 / (11 : ℚ) ^ k) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  exact div_ne_zero (by norm_num) h9 hdiff

private lemma coeff_pow_eq_sum_antidiagonalTuple {R : Type*} [CommRing R]
    (M d : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff d (f ^ M) =
      ∑ t ∈ Finset.Nat.antidiagonalTuple M d, ∏ j : Fin M, PowerSeries.coeff (t j) f := by
  induction M generalizing d with
  | zero =>
    cases d with
    | zero => simp
    | succ d => simp [PowerSeries.coeff_one]
  | succ M ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    have hdisj :
        (Finset.antidiagonal d : Set (ℕ × ℕ)).PairwiseDisjoint fun ni ↦
          (Finset.Nat.antidiagonalTuple M ni.2).map
            ⟨Fin.cons (α := fun _ ↦ ℕ) ni.1,
              Fin.cons_right_injective (α := fun _ ↦ ℕ) ni.1⟩ := by
      rintro ⟨a, b⟩ hab ⟨c, e⟩ hce hne
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at hab hce
      simp only [Finset.disjoint_left, Finset.mem_map, Function.Embedding.coeFn_mk,
        not_exists, not_and]
      rintro x ⟨t₁, _, h1⟩ t₂ _ h2
      have ha : a = x 0 := by simpa only [Fin.cons_zero] using congrFun h1 0
      have hc : c = x 0 := by simpa only [Fin.cons_zero] using congrFun h2 0
      have h0 : a = c := ha.trans hc.symm
      have h12 : b = e := by omega
      exact hne (Prod.ext h0 h12)
    have hsplit :
        Finset.Nat.antidiagonalTuple (M + 1) d =
          (Finset.antidiagonal d).disjiUnion
            (fun ni ↦ (Finset.Nat.antidiagonalTuple M ni.2).map
              ⟨Fin.cons (α := fun _ ↦ ℕ) ni.1,
                Fin.cons_right_injective (α := fun _ ↦ ℕ) ni.1⟩) hdisj := by
      ext x
      simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_disjiUnion, Finset.mem_antidiagonal,
        Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists]
      constructor
      · intro hx
        refine ⟨x 0, ∑ j : Fin M, x j.succ, ?_, fun j ↦ x j.succ, rfl, ?_⟩
        · rw [Fin.sum_univ_succ] at hx; exact hx
        · exact Fin.cons_self_tail x
      · rintro ⟨a, b, hab, t, ht, rfl⟩
        rw [Fin.sum_univ_succ]
        simpa [ht] using hab
    rw [hsplit, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_map, ih p.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp

private lemma coeff_twoSinHalfSeries_pow_two_mul_eq_multinomial (m n : ℕ) :
    PowerSeries.coeff (2 * n) ((twoSinHalfSeries ℚ) ^ (2 * m)) =
      if m ≤ n then
        (∑ i ∈ Finset.Nat.antidiagonalTuple (2 * m) (n - m),
          (-1 / 4 : ℚ) ^ (n - m) *
            (Nat.multinomial Finset.univ (fun j : Fin (2 * m) ↦ 2 * i j + 1) : ℚ)) /
          ((2 * n).factorial : ℚ)
      else 0 := by
  rw [coeff_pow_eq_sum_antidiagonalTuple]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn]
    let S := (Finset.Nat.antidiagonalTuple (2 * m) (2 * n)).filter
      fun t : Fin (2 * m) → ℕ ↦ ∀ j : Fin (2 * m), t j % 2 = 1
    have hfilt :
        ∑ t ∈ Finset.Nat.antidiagonalTuple (2 * m) (2 * n),
            ∏ j : Fin (2 * m), PowerSeries.coeff (t j) (twoSinHalfSeries ℚ) =
          ∑ t ∈ S,
            ∏ j : Fin (2 * m), PowerSeries.coeff (t j) (twoSinHalfSeries ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Nat.antidiagonalTuple (2 * m) (2 * n))
        (fun t ↦ ∀ j : Fin (2 * m), t j % 2 = 1)]
      have h0 :
          ∑ t ∈ (Finset.Nat.antidiagonalTuple (2 * m) (2 * n)).filter
              (fun t ↦ ¬ ∀ j : Fin (2 * m), t j % 2 = 1),
              ∏ j : Fin (2 * m), PowerSeries.coeff (t j) (twoSinHalfSeries ℚ) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        obtain ⟨j, hj⟩ := not_forall.mp (Finset.mem_filter.mp ht).2
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [coeff_twoSinHalfSeries, ite_eq_right hj]
      rw [h0, add_zero]
    rw [hfilt, Finset.sum_div]
    refine Finset.sum_nbij' (fun t j ↦ t j / 2) (fun i j ↦ 2 * i j + 1) ?_ ?_ ?_ ?_ fun t ht ↦ ?_
    · intro t ht
      obtain ⟨ht_sum, ht_odd⟩ := Finset.mem_filter.mp ht
      rw [Finset.Nat.mem_antidiagonalTuple] at ht_sum ⊢
      have h2sum : 2 * (∑ j : Fin (2 * m), t j / 2) + 2 * m = 2 * n := by
        calc 2 * (∑ j : Fin (2 * m), t j / 2) + 2 * m
            = ∑ j : Fin (2 * m), (2 * (t j / 2) + 1) := by
                rw [Finset.mul_sum, Finset.sum_add_distrib]
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ = ∑ j : Fin (2 * m), t j := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have := ht_odd j
                omega
          _ = 2 * n := ht_sum
      omega
    · intro i hi
      rw [Finset.Nat.mem_antidiagonalTuple] at hi
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun j ↦ by dsimp only; omega⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hi]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    · intro t ht
      ext j
      dsimp only
      have := (Finset.mem_filter.mp ht).2 j
      omega
    · intro i _
      ext j
      dsimp only
      omega
    · obtain ⟨ht_sum, ht_odd⟩ := Finset.mem_filter.mp ht
      rw [Finset.Nat.mem_antidiagonalTuple] at ht_sum
      have hi_sum : ∑ j : Fin (2 * m), t j / 2 = n - m := by
        have h2 : ∑ j : Fin (2 * m), (2 * (t j / 2) + 1) = ∑ j : Fin (2 * m), t j :=
          Finset.sum_congr rfl fun j _ ↦ by have := ht_odd j; omega
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at h2
        omega
      have hsum_t : ∑ j ∈ Finset.univ, (2 * (t j / 2) + 1) = 2 * n := by
        rw [← ht_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := ht_odd j
        omega
      have hmult := Nat.multinomial_spec Finset.univ (fun j : Fin (2 * m) ↦ 2 * (t j / 2) + 1)
      rw [hsum_t] at hmult
      have hmultQ :
          (Nat.multinomial Finset.univ (fun j : Fin (2 * m) ↦ 2 * (t j / 2) + 1) : ℚ) /
              ((2 * n).factorial : ℚ) =
            (∏ j : Fin (2 * m), ((2 * (t j / 2) + 1).factorial : ℚ))⁻¹ := by
        have h1 : (∏ j : Fin (2 * m), ((2 * (t j / 2) + 1).factorial : ℚ)) *
            (Nat.multinomial Finset.univ (fun j : Fin (2 * m) ↦ 2 * (t j / 2) + 1) : ℚ) =
            ((2 * n).factorial : ℚ) := by exact_mod_cast hmult
        have hprod_ne : (∏ j : Fin (2 * m), ((2 * (t j / 2) + 1).factorial : ℚ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_ne : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hprod_ne, hfac_ne]
        linarith
      have hterm :
          ∏ j : Fin (2 * m), PowerSeries.coeff (t j) (twoSinHalfSeries ℚ) =
            (-1 : ℚ) ^ (∑ j : Fin (2 * m), t j / 2) /
              ((2 : ℚ) ^ (2 * ∑ j : Fin (2 * m), t j / 2) *
                ∏ j : Fin (2 * m), ((2 * (t j / 2) + 1).factorial : ℚ)) := by
        have hprod :
            ∏ j : Fin (2 * m), PowerSeries.coeff (t j) (twoSinHalfSeries ℚ) =
              ∏ j : Fin (2 * m),
                ((-1 : ℚ) ^ (t j / 2) /
                  ((2 : ℚ) ^ (2 * (t j / 2)) * ((2 * (t j / 2) + 1).factorial : ℚ))) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hj_eq : t j = 2 * (t j / 2) + 1 := by have := ht_odd j; omega
          rw [coeff_twoSinHalfSeries, ite_eq_left (ht_odd j),
            Algebra.algebraMap_self, RingHom.id_apply]
          conv_lhs => rw [hj_eq]
          rw [show (2 * (t j / 2) + 1) / 2 = t j / 2 by omega, Nat.add_sub_cancel]
          ring
        rw [hprod, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      rw [hterm, hi_sum]
      dsimp only
      rw [mul_div_assoc, hmultQ]
      have h4pow : (-1 / 4 : ℚ) ^ (n - m) = (-1 : ℚ) ^ (n - m) / (2 : ℚ) ^ (2 * (n - m)) := by
        rw [div_pow, show (4 : ℚ) ^ (n - m) = (2 : ℚ) ^ (2 * (n - m)) by
          rw [pow_mul]; norm_num]
      rw [h4pow]
      ring
  · rw [ite_eq_right hmn]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.Nat.mem_antidiagonalTuple] at ht
    by_cases hall : ∀ j : Fin (2 * m), t j % 2 = 1
    · exfalso
      have hge : 2 * m ≤ ∑ j : Fin (2 * m), t j := by
        calc 2 * m = ∑ _j : Fin (2 * m), 1 := by simp
          _ ≤ ∑ j : Fin (2 * m), t j := Finset.sum_le_sum fun j _ ↦ by
            have := hall j; omega
      omega
    · obtain ⟨j, hj⟩ := not_forall.mp hall
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [coeff_twoSinHalfSeries, ite_eq_right hj]

/-- Explicit multinomial expression for $\mathfrak{B}_{2n}^{(k)}$ without Stirling numbers
(Theorem `th:exp`, line 427): for all $n \in \mathbb{N}$ and $k \in \mathbb{Z}$,
$\mathfrak{B}_{2n}^{(k)} = \sum_{m=0}^n \frac{1}{(2m + 1)^k}
\sum_{i_1 + \cdots + i_{2m} = n - m} \left(-\frac{1}{4}\right)^{n - m}
\binom{2n}{2i_1 + 1, \dots, 2i_{2m} + 1}$. -/
theorem polyBernoulliLevel2_two_mul_eq_sum_multinomial (k : ℤ) (n : ℕ) :
    polyBernoulliLevel2 k (2 * n) =
      ∑ m ∈ Finset.range (n + 1),
        (1 / ((2 * m + 1 : ℚ) ^ k)) *
          ∑ i ∈ Finset.Nat.antidiagonalTuple (2 * m) (n - m),
            (-1 / 4 : ℚ) ^ (n - m) *
              (Nat.multinomial Finset.univ (fun j : Fin (2 * m) ↦ 2 * i j + 1) : ℚ) := by
  rw [polyBernoulliLevel2_def, polyBernoulliLevel2EGF_def,
    PowerSeries.coeff_subst' (hasSubst_twoSinHalfSeries ℚ)]
  have hfin :
      (fun d : ℕ ↦ PowerSeries.coeff d (polylogLevel2QuotSeries ℚ k) •
          PowerSeries.coeff (2 * n) ((twoSinHalfSeries ℚ) ^ d)) =
        fun d : ℕ ↦ if ∃ m ∈ Finset.range (n + 1), d = 2 * m then
          (1 / ((d + 1 : ℚ) ^ k)) *
            ((∑ i ∈ Finset.Nat.antidiagonalTuple d (n - d / 2),
              (-1 / 4 : ℚ) ^ (n - d / 2) *
                (Nat.multinomial Finset.univ (fun j : Fin d ↦ 2 * i j + 1) : ℚ)) /
              ((2 * n).factorial : ℚ))
        else 0 := by
    ext d
    rw [coeff_polylogLevel2QuotSeries]
    by_cases hd1 : d % 2 = 0
    · rw [ite_eq_left hd1]
      by_cases hd2 : ∃ m ∈ Finset.range (n + 1), d = 2 * m
      · obtain ⟨m, hm, rfl⟩ := hd2
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [ite_eq_left ⟨m, hm, rfl⟩, coeff_twoSinHalfSeries_pow_two_mul_eq_multinomial,
          ite_eq_left hmn, show (2 * m) / 2 = m by omega, smul_eq_mul]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
      · rw [ite_eq_right hd2]
        obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
        have hlt : ¬ m ≤ n := fun hle ↦ hd2 ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
        rw [coeff_twoSinHalfSeries_pow_two_mul_eq_multinomial, ite_eq_right hlt, smul_zero]
    · rw [ite_eq_right hd1, zero_smul]
      symm
      rw [ite_eq_right]
      intro ⟨m, _, hdm⟩
      omega
  have hsupp :
      Function.support (fun d : ℕ ↦ if ∃ m ∈ Finset.range (n + 1), d = 2 * m then
        (1 / ((d + 1 : ℚ) ^ k)) *
          ((∑ i ∈ Finset.Nat.antidiagonalTuple d (n - d / 2),
            (-1 / 4 : ℚ) ^ (n - d / 2) *
              (Nat.multinomial Finset.univ (fun j : Fin d ↦ 2 * i j + 1) : ℚ)) /
            ((2 * n).factorial : ℚ))
      else 0) ⊆ (Finset.range (n + 1)).image (2 * ·) := by
    intro d hd
    rw [Function.mem_support] at hd
    by_contra hnot
    apply hd
    rw [ite_eq_right]
    intro ⟨m, hm, hdm⟩
    exact hnot (Finset.mem_image.mpr ⟨m, hm, hdm.symm⟩)
  rw [hfin, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [ite_eq_left ⟨m, hm, rfl⟩, show (2 * m) / 2 = m by omega]
  have hfac0 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hfac0]

/-- Recurrence relation expressing $\mathfrak{B}_{2n}^{(k - 1)}$ in terms of
$\mathfrak{B}_{2n}^{(k)}$ and classical Bernoulli numbers (Theorem `th:relation-bbb`, line 458):
for all $n \in \mathbb{N}$ and $k \in \mathbb{Z}$,
$\mathfrak{B}_{2n}^{(k - 1)} = \mathfrak{B}_{2n}^{(k)} + (2n)! \sum_{m=0}^{n-1}
\frac{4\bigl((-1)^{n - m} - (-4)^{n - m}\bigr) B_{2n - 2m} \mathfrak{B}_{2m + 2}^{(k)}}
{(2n - 2m)! (2m + 1)!}$. -/
theorem polyBernoulliLevel2_sub_one_eq (k : ℤ) (n : ℕ) :
    polyBernoulliLevel2 (k - 1) (2 * n) =
      polyBernoulliLevel2 k (2 * n) +
        ((2 * n).factorial : ℚ) *
          ∑ m ∈ Finset.range n,
            4 * ((-1 : ℚ) ^ (n - m) - (-4 : ℚ) ^ (n - m)) *
              _root_.bernoulli (2 * n - 2 * m) * polyBernoulliLevel2 k (2 * m + 2) /
              (((2 * n - 2 * m).factorial : ℚ) * ((2 * m + 1).factorial : ℚ)) := by
  have hc := congrArg (PowerSeries.coeff (2 * n)) (polyBernoulliLevel2EGF_sub_one ℚ k)
  rw [map_add, coeff_polyBernoulliLevel2EGF, coeff_polyBernoulliLevel2EGF,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
  have hprod_sum :
      ∑ r ∈ Finset.range (2 * n + 1),
          PowerSeries.coeff r (twoTanHalfSeries ℚ) *
            PowerSeries.coeff (2 * n - r) (d⁄dX (polyBernoulliLevel2EGF ℚ k)) =
        ∑ m ∈ Finset.range n,
          4 * ((-1 : ℚ) ^ (n - m) - (-4 : ℚ) ^ (n - m)) *
            _root_.bernoulli (2 * n - 2 * m) * polyBernoulliLevel2 k (2 * m + 2) /
            (((2 * n - 2 * m).factorial : ℚ) * ((2 * m + 1).factorial : ℚ)) := by
    have hfilt :
        ∑ r ∈ Finset.range (2 * n + 1),
            PowerSeries.coeff r (twoTanHalfSeries ℚ) *
              PowerSeries.coeff (2 * n - r) (d⁄dX (polyBernoulliLevel2EGF ℚ k)) =
          ∑ r ∈ (Finset.range (2 * n + 1)).filter (fun r ↦ r % 2 = 1),
            PowerSeries.coeff r (twoTanHalfSeries ℚ) *
              PowerSeries.coeff (2 * n - r) (d⁄dX (polyBernoulliLevel2EGF ℚ k)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * n + 1)) (fun r ↦ r % 2 = 1)]
      have h0 :
          ∑ r ∈ (Finset.range (2 * n + 1)).filter (fun r ↦ ¬ r % 2 = 1),
              PowerSeries.coeff r (twoTanHalfSeries ℚ) *
                PowerSeries.coeff (2 * n - r) (d⁄dX (polyBernoulliLevel2EGF ℚ k)) =
            0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [coeff_twoTanHalfSeries, ite_eq_right (Finset.mem_filter.mp hr).2, zero_mul]
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun r ↦ n - (r + 1) / 2) (fun m ↦ 2 * (n - m) - 1)
      ?_ ?_ ?_ ?_ fun r hr ↦ ?_
    · intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hr1 ⊢
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hr1
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      omega
    · obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hr1
      set m : ℕ := n - (r + 1) / 2
      have hm_eq : n - m = (r + 1) / 2 := by omega
      have h2nm_eq : 2 * n - 2 * m = r + 1 := by omega
      have h2nr_eq : 2 * n - r = 2 * m + 1 := by omega
      have h2nr1_eq : (2 * n - r) + 1 = 2 * m + 2 := by omega
      rw [coeff_twoTanHalfSeries, ite_eq_left hr2, PowerSeries.coeff_derivative,
        coeff_polyBernoulliLevel2EGF, h2nr1_eq, h2nr_eq, ← hm_eq, ← h2nm_eq]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hfac1 : ((2 * m + 2).factorial : ℚ) =
          ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 1).factorial : ℚ) := by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      have h2m2 : ((2 * m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hmfac : ((2 * m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnfac : ((2 * n - 2 * m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac1]
      push_cast
      field_simp [h2m2, hmfac, hnfac]
      ring
  rw [hprod_sum] at hc
  have hfac0 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul := congrArg (((2 * n).factorial : ℚ) * ·) hc
  rw [mul_add, mul_div_cancel₀ _ hfac0, mul_div_cancel₀ _ hfac0] at hmul
  exact hmul

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for poly-Bernoulli numbers with level $2$, their explicit evaluations,
and the corrected coefficient at $\mathfrak{B}_{10}^{(k)}$. -/
theorem exists_polyBernoulliLevel2_witness :
    Nontrivial ℚ ∧
      polyBernoulliLevel2 1 0 = 1 ∧
      polyBernoulliLevel2 1 1 = 0 ∧
      polyBernoulliLevel2 1 2 = (2 : ℚ) / 3 ∧
      polyBernoulliLevel2 1 4 = (62 : ℚ) / 15 ∧
      polyBernoulliLevel2 1 10 ≠
        2 / (3 : ℚ) ^ (1 : ℤ) - 2040 / (5 : ℚ) ^ (1 : ℤ) + 105840 / (7 : ℚ) ^ (1 : ℤ) -
          32659200 / (9 : ℚ) ^ (1 : ℤ) + 3628800 / (11 : ℚ) ^ (1 : ℤ) := by
  refine ⟨inferInstance, polyBernoulliLevel2_zero_right 1,
    polyBernoulliLevel2_two_mul_add_one 1 0, ?_, ?_, ?_⟩
  · rw [polyBernoulliLevel2_two_right]
    norm_num
  · rw [polyBernoulliLevel2_four_right]
    norm_num
  · rw [polyBernoulliLevel2_ten_right]
    norm_num


end Papers.arxiv_2104_09726
