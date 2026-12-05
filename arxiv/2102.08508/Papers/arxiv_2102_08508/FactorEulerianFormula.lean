module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.FactorEulerianGF

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Closed-Form Generating Function of Factor Eulerian Numbers and Zhang's Worpitzky Series

This module formalizes Remark 2.3 (Zhang's Worpitzky rational generating function for
$A_n^{\langle l \rangle}(x)$) and Theorem 3.2 (`\label{D2}`) in Section 3.1 of Tongyuan Zhao,
Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08508».refinedWorpitzkySeries`,
  `Papers.«arxiv-2102.08508».toPowerSeries_refinedEulerianPoly`,
  `Papers.«arxiv-2102.08508».toPowerSeries_refinedEulerianPoly_mul_inv`: Remark 2.3, expressing
  $A_n^{\langle l \rangle}(x) / (1 - x)^n = \delta_{l,1} + \sum_{j=1}^\infty j^{l-1}
  (j + 1)^{n - l} x^j$ for $1 \le l \le n$ (noting `main.tex` lines 386–388 prints dummy-variable
  typos $1 \le j \le n$ and $\sum_{i=1}^\infty$).
* `Papers.«arxiv-2102.08508».factorEulerianGF_eq_subst`: Theorem 3.2 (`\label{D2}`), first
  display $E(t, x, y) = t x^2 y (A(t, x + x y) + 1) \hat{U}(t, x, y) + t (1 - t) x^2 y A(t, x, y)$.
* `Papers.«arxiv-2102.08508».sq_t_sub_exp_mul_factorEulerianGF`,
  `Papers.«arxiv-2102.08508».factorEulerianGF_eq_div`: Theorem 3.2 (`\label{D2}`), closed-form
  display in cleared-denominator and field-inverse forms.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 2, lines 383–390, and
  Section 3.1, lines 514–571): Remark 2.3 and Theorem 3.2 (`\label{D2}`).
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries
open scoped Polynomial PowerSeries

/-! ### 1. Remark 2.3: Worpitzky Series for $A_n^{\langle l \rangle}(x) / (1 - x)^n$ -/

section Remark23

/-- Formal power series $\delta_{l,1} + \sum_{j=1}^\infty j^{l - 1} (j + 1)^{n - l} x^j$ in
`PowerSeries R`. -/
noncomputable def refinedWorpitzkySeries (R : Type*) [Semiring R] (n l : ℕ) : PowerSeries R :=
  PowerSeries.mk fun j ↦
    if j = 0 then (if l = 1 then 1 else 0)
    else (j : R) ^ (l - 1) * ((j : R) + 1) ^ (n - l)

theorem refinedWorpitzkySeries_def (R : Type*) [Semiring R] (n l : ℕ) :
    refinedWorpitzkySeries R n l =
      PowerSeries.mk (fun j ↦
        if j = 0 then (if l = 1 then 1 else 0)
        else (j : R) ^ (l - 1) * ((j : R) + 1) ^ (n - l)) := by rfl

@[simp, grind =]
theorem coeff_refinedWorpitzkySeries (R : Type*) [Semiring R] (n l j : ℕ) :
    PowerSeries.coeff j (refinedWorpitzkySeries R n l) =
      if j = 0 then (if l = 1 then 1 else 0)
      else (j : R) ^ (l - 1) * ((j : R) + 1) ^ (n - l) :=
  PowerSeries.coeff_mk j _

private noncomputable def worpitzkyBaseSeries (R : Type*) [Semiring R] (m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun j ↦ ((j : R) + 1) ^ m

private lemma coeff_worpitzkyBaseSeries (R : Type*) [Semiring R] (m j : ℕ) :
    PowerSeries.coeff j (worpitzkyBaseSeries R m) = ((j : R) + 1) ^ m :=
  PowerSeries.coeff_mk j _

private lemma refinedWorpitzkySeries_one_right (R : Type*) [Semiring R] (n : ℕ) :
    refinedWorpitzkySeries R n 1 = worpitzkyBaseSeries R (n - 1) := by
  ext j
  rw [coeff_refinedWorpitzkySeries, coeff_worpitzkyBaseSeries]
  rcases j with _ | k <;> simp

private lemma coeff_ps_X_mul_zero {R : Type*} [Semiring R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have h0 : p.1 = 0 := by have := Finset.mem_antidiagonal.mp hp; omega
  rw [h0, PowerSeries.coeff_zero_X, zero_mul]

private lemma coeff_ps_X_mul_succ {R : Type*} [Semiring R] (f : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, k)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hsum := Finset.mem_antidiagonal.mp hab
    have ha : a ≠ 1 := fun ha1 ↦ hne (Prod.ext ha1 (by omega))
    rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

private lemma worpitzkyBaseSeries_succ (R : Type*) [CommRing R] (m : ℕ) :
    worpitzkyBaseSeries R (m + 1) =
      worpitzkyBaseSeries R m +
        PowerSeries.X * PowerSeries.derivative (worpitzkyBaseSeries R m) := by
  ext j
  rw [map_add, coeff_worpitzkyBaseSeries, coeff_worpitzkyBaseSeries]
  rcases j with _ | k
  · rw [coeff_ps_X_mul_zero]; simp
  · rw [coeff_ps_X_mul_succ, PowerSeries.coeff_derivative, coeff_worpitzkyBaseSeries]
    push_cast
    ring

private lemma one_sub_X_pow_mul_worpitzkyBaseSeries (R : Type*) [CommRing R] (m : ℕ) :
    (1 - PowerSeries.X) ^ (m + 1) * worpitzkyBaseSeries R m =
      (descentGenPoly R m).toPowerSeries := by
  induction m with
  | zero =>
    ext j
    rw [pow_one, sub_mul, one_mul, map_sub, coeff_worpitzkyBaseSeries, descentGenPoly_zero,
      show (1 : R[X]).toPowerSeries = 1 from Polynomial.coe_one, PowerSeries.coeff_one]
    rcases j with _ | k
    · rw [coeff_ps_X_mul_zero]; simp
    · rw [coeff_ps_X_mul_succ, coeff_worpitzkyBaseSeries]
      simp
  | succ m ih =>
    have hpow_succ : (1 - PowerSeries.X : PowerSeries R) ^ (m + 2) =
        (1 - PowerSeries.X) * (1 - PowerSeries.X) ^ (m + 1) := by ring
    have hpow1 : (1 - PowerSeries.X : PowerSeries R) ^ (m + 1) =
        (1 - PowerSeries.X) * (1 - PowerSeries.X) ^ m := pow_succ' _ m
    have hderiv_pow : PowerSeries.derivative ((1 - PowerSeries.X : PowerSeries R) ^ (m + 1)) =
        -((m + 1 : ℕ) : PowerSeries R) * (1 - PowerSeries.X) ^ m := by
      rw [PowerSeries.derivative_pow, map_sub, Derivation.map_one_eq_zero,
        PowerSeries.derivative_X, zero_sub]
      simp only [Nat.add_sub_cancel, mul_neg, mul_one, neg_mul]
    have hderiv_E : PowerSeries.derivative ((descentGenPoly R m).toPowerSeries) =
        -((m + 1 : ℕ) : PowerSeries R) * (1 - PowerSeries.X) ^ m * worpitzkyBaseSeries R m +
          (1 - PowerSeries.X) ^ (m + 1) *
            PowerSeries.derivative (worpitzkyBaseSeries R m) := by
      rw [← ih, Derivation.leibniz, hderiv_pow, smul_eq_mul, smul_eq_mul]
      ring
    have hmul_deriv : PowerSeries.X * (1 - PowerSeries.X) *
        PowerSeries.derivative ((descentGenPoly R m).toPowerSeries) =
        (1 - PowerSeries.X) ^ (m + 2) * worpitzkyBaseSeries R (m + 1) -
          (1 + PowerSeries.C (m : R) * PowerSeries.X) * (descentGenPoly R m).toPowerSeries := by
      rw [hderiv_E, worpitzkyBaseSeries_succ, hpow_succ, ← ih, map_natCast, hpow1]
      push_cast
      ring
    rw [descentGenPoly_succ]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [map_add, map_mul, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, ← PowerSeries.derivative_coe (descentGenPoly R m)]
    rw [hmul_deriv]
    ring

private lemma refinedEulerianPoly_one_right (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    refinedEulerianPoly R n 1 = descentGenPoly R (n - 1) := by
  ext d
  rw [coeff_refinedEulerianPoly, coeff_descentGenPoly]
  have h1 := refinedEulerian_one_right (n := (n : ℤ)) (by omega) (d : ℤ)
  rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega] at h1
  exact congr_arg (Nat.cast (R := R)) h1

private lemma refinedEulerianPoly_succ_third (R : Type*) [CommRing R] {n l : ℕ}
    (hn : 2 ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n - 1) :
    refinedEulerianPoly R n (l + 1) =
      refinedEulerianPoly R n l + (Polynomial.X - 1) * refinedEulerianPoly R (n - 1) l := by
  ext d
  rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub]
  have hn1_eq : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rcases d with _ | k
  · rw [Polynomial.coeff_X_mul_zero]
    simp only [coeff_refinedEulerianPoly, Nat.cast_zero, zero_sub]
    have hrec := congr_arg (Int.cast (R := R))
      (refinedEulerian_succ_third (n := (n : ℤ)) (d := 0) (j := (l : ℤ))
        (by omega) (by omega) (by omega) le_rfl (by omega))
    rw [show (0 : ℤ) - 1 = -1 by ring,
      refinedEulerian_eq_zero_of_not_bounds (d := -1) (by omega),
      Nat.cast_zero, add_zero, hn1_eq] at hrec
    simp only [Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hrec ⊢
    rw [hrec]
    ring
  · rw [Polynomial.coeff_X_mul]
    simp only [coeff_refinedEulerianPoly]
    by_cases hkn : k + 1 ≤ n - 1
    · have hrec := congr_arg (Int.cast (R := R))
        (refinedEulerian_succ_third (n := (n : ℤ)) (d := ((k + 1 : ℕ) : ℤ)) (j := (l : ℤ))
          (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, hn1_eq] at hrec
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hrec ⊢
      rw [hrec]
      ring
    · rw [refinedEulerian_eq_zero_of_not_bounds (n := (n : ℤ)) (d := ((k + 1 : ℕ) : ℤ))
          (j := ((l + 1 : ℕ) : ℤ)) (by omega),
        refinedEulerian_eq_zero_of_not_bounds (n := (n : ℤ)) (d := ((k + 1 : ℕ) : ℤ))
          (j := (l : ℤ)) (by omega),
        refinedEulerian_eq_zero_of_not_bounds (n := ((n - 1 : ℕ) : ℤ)) (d := ((k + 1 : ℕ) : ℤ))
          (j := (l : ℤ)) (by omega),
        refinedEulerian_eq_zero_of_not_bounds (n := ((n - 1 : ℕ) : ℤ)) (d := (k : ℤ))
          (j := (l : ℤ)) (by omega)]
      simp

/-- Worpitzky series identity in cleared-denominator form: for $1 \le l \le n$ over any
commutative ring $R$,
$$A_n^{\langle l \rangle}(x) = (1 - x)^n \left( \delta_{l,1} +
  \sum_{j=1}^\infty j^{l-1} (j + 1)^{n - l} x^j \right).$$ -/
theorem toPowerSeries_refinedEulerianPoly (R : Type*) [CommRing R] {n l : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (refinedEulerianPoly R n l).toPowerSeries =
      (1 - PowerSeries.X) ^ n * refinedWorpitzkySeries R n l := by
  induction l generalizing n with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · have hn1 : 1 ≤ n := by omega
      rw [zero_add, refinedEulerianPoly_one_right R hn1, refinedWorpitzkySeries_one_right R n,
        ← one_sub_X_pow_mul_worpitzkyBaseSeries R (n - 1), Nat.sub_add_cancel hn1]
    · have hn2 : 2 ≤ n := by omega
      have hr1 : 1 ≤ r := by omega
      rw [refinedEulerianPoly_succ_third R hn2 hr1 (by omega)]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [map_add, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_one,
        @ih n hr1 (by omega), @ih (n - 1) hr1 (by omega)]
      have hw : refinedWorpitzkySeries R n (r + 1) =
          refinedWorpitzkySeries R n r - refinedWorpitzkySeries R (n - 1) r := by
        ext j
        rw [map_sub, coeff_refinedWorpitzkySeries, coeff_refinedWorpitzkySeries,
          coeff_refinedWorpitzkySeries]
        rcases j with _ | k
        · simp [hr0]
        · have hsub1 : n - r = (n - (r + 1)) + 1 := by omega
          have hsub2 : n - 1 - r = n - (r + 1) := by omega
          have hr_eq : r = (r - 1) + 1 := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hsub1, hsub2, pow_succ]
          have hj : ((k + 1 : ℕ) : R) ^ r =
              ((k + 1 : ℕ) : R) ^ (r - 1) * ((k + 1 : ℕ) : R) := by
            conv_lhs => rw [hr_eq, pow_succ]
          rw [hj]
          ring
      have hpow : (1 - PowerSeries.X : PowerSeries R) ^ n =
          (1 - PowerSeries.X) * (1 - PowerSeries.X) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hw, hpow]
      ring

/-- Worpitzky series identity in field-inverse form: for $1 \le l \le n$ over any field $K$,
$$A_n^{\langle l \rangle}(x) \cdot ((1 - x)^n)^{-1} = \delta_{l,1} +
  \sum_{j=1}^\infty j^{l-1} (j + 1)^{n - l} x^j.$$ -/
theorem toPowerSeries_refinedEulerianPoly_mul_inv (K : Type*) [Field K] {n l : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (refinedEulerianPoly K n l).toPowerSeries * ((1 - PowerSeries.X) ^ n)⁻¹ =
      refinedWorpitzkySeries K n l := by
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
    toPowerSeries_refinedEulerianPoly K hl1 hln, mul_comm]

end Remark23

/-! ### 2. Theorem 3.2 (`\label{D2}`): Formula for $E(t, x, y)$ -/

section Theorem32

private lemma coeff_X0_mul_one_sub_X0_mul_X1_sq_X2 {R : Type*} [CommRing R] (d n j : ℕ)
    (F : MvPowerSeries (Fin 3) R) :
    coeff (fin3 d n j) (X 0 * (1 - X 0) * X 1 ^ 2 * X 2 * F) =
      (if 1 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j then coeff (fin3 (d - 1) (n - 2) (j - 1)) F else 0) -
        (if 2 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j then coeff (fin3 (d - 2) (n - 2) (j - 1)) F else 0) := by
  have hmon1 : (X 0 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) R) = monomial (fin3 1 2 1) 1 := by
    rw [X_pow_eq, show (X 0 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 0 1) 1 from rfl,
      show (X 2 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 2 1) 1 from rfl,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  have hmon2 : (X 0 ^ 2 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) R) = monomial (fin3 2 2 1) 1 := by
    rw [X_pow_eq, X_pow_eq,
      show (X 2 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 2 1) 1 from rfl,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  rw [show X 0 * (1 - X 0) * X 1 ^ 2 * X 2 * F =
      (X 0 * X 1 ^ 2 * X 2) * F - (X 0 ^ 2 * X 1 ^ 2 * X 2) * F by ring,
    map_sub, hmon1, hmon2, coeff_monomial_mul, coeff_monomial_mul]
  have hle1 : fin3 1 2 1 ≤ fin3 d n j ↔ 1 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j :=
    ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
      fun ⟨hd, hn, hj⟩ s ↦ by fin_cases s <;> simp [hd, hn, hj]⟩
  have hle2 : fin3 2 2 1 ≤ fin3 d n j ↔ 2 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j :=
    ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
      fun ⟨hd, hn, hj⟩ s ↦ by fin_cases s <;> simp [hd, hn, hj]⟩
  have hsub1 : fin3 d n j - fin3 1 2 1 = fin3 (d - 1) (n - 2) (j - 1) := by
    ext s; fin_cases s <;> simp
  have hsub2 : fin3 d n j - fin3 2 2 1 = fin3 (d - 2) (n - 2) (j - 1) := by
    ext s; fin_cases s <;> simp
  rw [hsub1, hsub2]
  congr 1
  · by_cases h : 1 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j
    · rw [ite_eq_left_iff.mpr fun h' ↦ (h' (hle1.mpr h)).elim,
        ite_eq_left_iff.mpr fun h' ↦ (h' h).elim, one_mul]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hle1.mp h') h,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
  · by_cases h : 2 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j
    · rw [ite_eq_left_iff.mpr fun h' ↦ (h' (hle2.mpr h)).elim,
        ite_eq_left_iff.mpr fun h' ↦ (h' h).elim, one_mul]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hle2.mp h') h,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma coeff_X0_X1_sq_X2_mul {R : Type*} [CommRing R] (d n j : ℕ)
    (F : MvPowerSeries (Fin 3) R) :
    coeff (fin3 d n j) (X 0 * X 1 ^ 2 * X 2 * F) =
      if 1 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j then coeff (fin3 (d - 1) (n - 2) (j - 1)) F else 0 := by
  have hmon : (X 0 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) R) = monomial (fin3 1 2 1) 1 := by
    rw [X_pow_eq, show (X 0 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 0 1) 1 from rfl,
      show (X 2 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 2 1) 1 from rfl,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  rw [hmon, coeff_monomial_mul]
  have hle : fin3 1 2 1 ≤ fin3 d n j ↔ 1 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j :=
    ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
      fun ⟨hd, hn, hj⟩ s ↦ by fin_cases s <;> simp [hd, hn, hj]⟩
  have hsub : fin3 d n j - fin3 1 2 1 = fin3 (d - 1) (n - 2) (j - 1) := by
    ext s; fin_cases s <;> simp
  rw [hsub]
  by_cases h : 1 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' (hle.mpr h)).elim,
      ite_eq_left_iff.mpr fun h' ↦ (h' h).elim, one_mul]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hle.mp h') h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma coeff_subst_substTXAddXY_fin3 {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R)
    (d n j : ℕ) :
    coeff (fin3 d n j) (subst (substTXAddXY R) F) = (n.choose j : R) * coeff (fin2 d n) F := by
  rw [coeff_subst (hasSubst_substTXAddXY R)]
  have hprod : ∀ m : Fin 2 →₀ ℕ,
      (m.prod fun s e ↦ substTXAddXY R s ^ e) =
        (X 0 : MvPowerSeries (Fin 3) R) ^ (m 0) * (X 1 + X 1 * X 2) ^ (m 1) := fun m ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  have hcoeff : ∀ m : Fin 2 →₀ ℕ,
      coeff (fin3 d n j) ((X 0 : MvPowerSeries (Fin 3) R) ^ (m 0) * (X 1 + X 1 * X 2) ^ (m 1)) =
        if m = fin2 d n then (n.choose j : R) else 0 := fun m ↦ by
    have hpow : (X 0 : MvPowerSeries (Fin 3) R) ^ (m 0) * (X 1 + X 1 * X 2) ^ (m 1) =
        ∑ r ∈ Finset.range (m 1 + 1),
          MvPowerSeries.C ((m 1).choose r : R) * monomial (fin3 (m 0) (m 1) r) 1 := by
      have hxy : (X 1 + X 1 * X 2 : MvPowerSeries (Fin 3) R) ^ (m 1) =
          X 1 ^ (m 1) * (X 2 + 1) ^ (m 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [hxy, ← mul_assoc, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, ← mul_assoc,
        mul_comm _ (((m 1).choose r : ℕ) : MvPowerSeries (Fin 3) R),
        ← map_natCast (MvPowerSeries.C (R := R)), ← mul_assoc, X_pow_eq, X_pow_eq, X_pow_eq,
        mul_assoc (MvPowerSeries.C ((m 1).choose r : R)),
        monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
      apply congr_arg (MvPowerSeries.C ((m 1).choose r : R) * ·)
      apply congr_arg (monomial · (1 : R))
      ext s; fin_cases s <;> simp
    rw [hpow, map_sum]
    simp only [coeff_C_mul, coeff_monomial, fin3_inj, mul_ite, mul_one, mul_zero]
    by_cases hm : m = fin2 d n
    · subst hm
      simp only [fin2_apply_zero, fin2_apply_one, true_and, ↓reduceIte]
      by_cases hj : j ≤ n
      · rw [Finset.sum_eq_single j (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr)
          (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        rw [Finset.mem_range] at hr; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ (hm ?_).elim
      rw [eq_fin2 m, h.1, h.2.1]
  rw [finsum_eq_single _ (fin2 d n)]
  · rw [hprod, hcoeff, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul, mul_comm]
  · intro m hm
    rw [hprod, hcoeff, ite_eq_right_iff.mpr fun h ↦ absurd h hm, smul_zero]

private lemma choose_div_factorial_D2 {n j l u : ℕ}
    (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n - 2) (hul : u < min (j - 1) l) :
    ((n - 2 - l).choose (j - 2 - u) : ℚ) /
        ((n - 2 - l).factorial * ((u.factorial * (l - 1 - u).factorial : ℕ) : ℚ)) =
      (((j - 2).choose u : ℚ) * ((n - j - 1).choose (l - 1 - u) : ℚ)) /
        (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ) := by
  by_cases hle : j - 2 - u ≤ n - 2 - l
  · have hu : u ≤ j - 2 := by omega
    have hlu : l - 1 - u ≤ n - j - 1 := by omega
    have hrem : (n - 2 - l) - (j - 2 - u) = (n - j - 1) - (l - 1 - u) := by omega
    rw [Nat.cast_choose ℚ hle, Nat.cast_choose ℚ hu, Nat.cast_choose ℚ hlu, hrem]
    push_cast
    have fnz (k : ℕ) : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have f1 := fnz (n - 2 - l); have f2 := fnz u; have f3 := fnz (l - 1 - u)
    have f4 := fnz (j - 2); have f5 := fnz (n - j - 1); have f6 := fnz (j - 2 - u)
    have f7 := fnz ((n - j - 1) - (l - 1 - u))
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle),
      Nat.choose_eq_zero_of_lt (by omega : n - j - 1 < l - 1 - u)]
    simp

private lemma coeff_term1_antidiag (d n j : ℕ) (hd : 1 ≤ d) (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) :
    coeff (fin3 (d - 1) (n - 2) (j - 1))
        (subst (substTXAddXY ℚ) (eulerianFullGF ℚ) * hatSymmRefinedGF ℚ) =
      (∑ l ∈ Finset.Icc 1 (n - 2), ∑ k ∈ Finset.range (l + 1),
        ∑ u ∈ Finset.range (min (j - 1) l),
          (((j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
            eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
            symmRefinedEulerian l k (u + 1) : ℤ) : ℚ)) /
        (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ) := by
  rw [coeff_mul]
  let S := (Finset.antidiagonal (fin3 (d - 1) (n - 2) (j - 1))).filter
    fun p ↦ 1 ≤ p.2 2 ∧ p.2 2 ≤ p.2 1 ∧ p.2 0 ≤ p.2 1
  have hsub : ∑ p ∈ Finset.antidiagonal (fin3 (d - 1) (n - 2) (j - 1)),
      coeff p.1 (subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) * coeff p.2 (hatSymmRefinedGF ℚ) =
      ∑ p ∈ S,
        coeff p.1 (subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) * coeff p.2 (hatSymmRefinedGF ℚ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    rw [eq_fin3 p.2, coeff_hatSymmRefinedGF]
    by_cases hv : 1 ≤ p.2 2 ∧ p.2 2 ≤ p.2 1
    · have hgt : p.2 1 < p.2 0 := by
        by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hp, hv.1, hv.2, not_lt.mp hle⟩)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim,
        symmRefinedEulerian_eq_zero_of_not_bounds (by omega)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, mul_zero]
  rw [hsub]
  let T := (Finset.Icc 1 (n - 2)).sigma fun l ↦
    (Finset.range (min (d - 1) l + 1)).sigma fun k ↦
      Finset.range (min (j - 1) l)
  have hT_bij : ∑ p ∈ S,
      coeff p.1 (subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) * coeff p.2 (hatSymmRefinedGF ℚ) =
      ∑ x ∈ T,
        (((j - 2).choose x.2.2 * (n - j - 1).choose (x.1 - 1 - x.2.2) *
          eulerianSeq ((n : ℤ) - x.1 - 2) ((d : ℤ) - x.2.1 - 1) *
          symmRefinedEulerian x.1 x.2.1 (x.2.2 + 1) : ℤ) : ℚ) /
          (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2 1, ⟨p.2 0, p.2 2 - 1⟩⟩) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hanti, hv1, hvl, hkl⟩ := Finset.mem_filter.mp hp
      have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 0
      have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 1
      have h2 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 2
      simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two] at h0 h1 h2
      simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · intro p hp q hq heq
      obtain ⟨hpA, hp1, _, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqA, hq1, _, _⟩ := Finset.mem_filter.mp hq
      have hp_fst : p.2 1 = q.2 1 := congr_arg Sigma.fst heq
      have hsnd : (⟨p.2 0, p.2 2 - 1⟩ : Σ _ : ℕ, ℕ) = ⟨q.2 0, q.2 2 - 1⟩ :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have h20 : p.2 0 = q.2 0 := congr_arg Sigma.fst hsnd
      have h22 : p.2 2 - 1 = q.2 2 - 1 := eq_of_heq (Sigma.mk.inj_iff.mp hsnd).2
      have hp0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpA) 0
      have hp1' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpA) 1
      have hp2' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpA) 2
      have hq0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hqA) 0
      have hq1' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hqA) 1
      have hq2' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hqA) 2
      simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two]
        at hp0 hp1' hp2' hq0 hq1' hq2'
      exact Prod.ext
        (by rw [eq_fin3 p.1, eq_fin3 q.1, fin3_inj]; exact ⟨by omega, by omega, by omega⟩)
        (by rw [eq_fin3 p.2, eq_fin3 q.2, fin3_inj]; exact ⟨by omega, by omega, by omega⟩)
    · rintro ⟨l, ⟨k, u⟩⟩ hx
      simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
      obtain ⟨⟨hl1, hln⟩, hkd, hul⟩ := hx
      let p₁ := fin3 (d - 1 - k) (n - 2 - l) (j - 2 - u)
      let p₂ := fin3 k l (u + 1)
      refine ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ?_⟩, ?_⟩
      · rw [fin3_add]; congr 1 <;> omega
      · simp only [p₂, fin3_apply_zero, fin3_apply_one, fin3_apply_two]
        exact ⟨by omega, by omega, by omega⟩
      · refine Sigma.ext (by simp [p₂]) (heq_of_eq ?_)
        exact Sigma.ext (by simp [p₂]) (heq_of_eq (by simp [p₂]))
    · intro p hp
      obtain ⟨hanti, hv1, hvl, hkl⟩ := Finset.mem_filter.mp hp
      have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 0
      have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 1
      have h2 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 2
      simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two] at h0 h1 h2
      let l := p.2 1; let k := p.2 0; let u := p.2 2 - 1
      have hlt_u : u < min (j - 1) l := by omega
      have hln : l ≤ n - 2 := by omega
      have hl1 : 1 ≤ l := by omega
      conv_lhs => rw [eq_fin3 p.1, eq_fin3 p.2]
      rw [coeff_subst_substTXAddXY_fin3, coeff_eulerianFullGF, coeff_hatSymmRefinedGF,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hv1, hvl⟩).elim,
        Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
      have hchoose := choose_div_factorial_D2 hj2 hjn hl1 hln hlt_u
      have hp1_1 : p.1 1 = n - 2 - l := by omega
      have hp1_0 : p.1 0 = d - 1 - k := by omega
      have hp1_2 : p.1 2 = j - 2 - u := by omega
      have hp2_2_1 : p.2 2 - 1 = u := by omega
      have hp2_1_2 : p.2 1 - p.2 2 = l - 1 - u := by omega
      have heul_eq : eulerianSeq ((n - 2 - l : ℕ) : ℤ) ((d - 1 - k : ℕ) : ℤ) =
          eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) := by
        congr 1 <;> omega
      have hsym_eq : symmRefinedEulerian l k (u + 1 : ℕ) =
          symmRefinedEulerian l k ((u : ℤ) + 1) := by
        congr 1
      rw [hp1_1, hp1_0, hp1_2, hp2_2_1, hp2_1_2,
        show p.2 1 = l from rfl, show p.2 0 = k from rfl,
        show p.2 2 = u + 1 by omega, heul_eq, hsym_eq]
      dsimp only
      calc ((n - 2 - l).choose (j - 2 - u) : ℚ) *
            ((eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) : ℚ) /
              ((n - 2 - l).factorial : ℚ)) *
            ((symmRefinedEulerian l k ((u : ℤ) + 1) : ℚ) /
              (((u.factorial * (l - 1 - u).factorial : ℕ) : ℚ)))
          = (((n - 2 - l).choose (j - 2 - u) : ℚ) /
              ((n - 2 - l).factorial * ((u.factorial * (l - 1 - u).factorial : ℕ) : ℚ))) *
              ((eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) : ℚ) *
                (symmRefinedEulerian l k ((u : ℤ) + 1) : ℚ)) := by push_cast; ring
        _ = ((((j - 2).choose u : ℚ) * ((n - j - 1).choose (l - 1 - u) : ℚ)) /
              (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ)) *
              ((eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) : ℚ) *
                (symmRefinedEulerian l k ((u : ℤ) + 1) : ℚ)) := by rw [hchoose]
        _ = _ := by push_cast; ring
  rw [hT_bij, Finset.sum_sigma, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_sigma, Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : min (d - 1) l + 1 ≤ l + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by simp only [Nat.cast_mul]; ring
  · intro k hk hnot
    rw [Finset.mem_range] at hk hnot
    rw [Finset.sum_eq_zero, zero_mul]
    intro u _
    rw [eulerianSeq_eq_zero_of_lt_zero_right _ (by omega : (d : ℤ) - k - 1 < 0)]
    simp

private lemma coeff_factorEulerianGF_rhs_zero {d n j : ℕ}
    (h : ¬ (1 ≤ d ∧ 3 ≤ n ∧ d ≤ n - 1 ∧ 2 ≤ j ∧ j + 1 ≤ n)) :
    coeff (fin3 d n j)
        (X 0 * X 1 ^ 2 * X 2 * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) * hatSymmRefinedGF ℚ +
          X 0 * (1 - X 0) * X 1 ^ 2 * X 2 * refinedEulerianGF ℚ) = 0 := by
  rw [map_add, mul_assoc (X 0 * X 1 ^ 2 * X 2), coeff_X0_X1_sq_X2_mul,
    coeff_X0_mul_one_sub_X0_mul_X1_sq_X2]
  by_cases hdn : 1 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j
  · have hd1 : 1 ≤ d := hdn.1
    have hterm2_1 : 2 ≤ d → coeff (fin3 (d - 2) (n - 2) (j - 1)) (refinedEulerianGF ℚ) = 0 := by
      intro hd2; rw [coeff_refinedEulerianGF]
      split_ifs with hb
      · have hzero : ¬ (3 ≤ n ∧ d ≤ n - 1 ∧ 2 ≤ j ∧ j + 1 ≤ n) := fun h' ↦ h ⟨hd1, h'⟩
        by_cases hbd : 3 ≤ n ∧ 2 ≤ j ∧ j + 1 ≤ n
        · rw [refinedEulerian_eq_zero_of_not_bounds (by omega)]; simp
        · omega
      · rfl
    have hterm2_0 : coeff (fin3 (d - 1) (n - 2) (j - 1)) (refinedEulerianGF ℚ) = 0 := by
      rw [coeff_refinedEulerianGF]
      split_ifs with hb
      · have hzero : ¬ (3 ≤ n ∧ d ≤ n - 1 ∧ 2 ≤ j ∧ j + 1 ≤ n) := fun h' ↦ h ⟨hd1, h'⟩
        by_cases hbd : 3 ≤ n ∧ 2 ≤ j ∧ j + 1 ≤ n
        · rw [refinedEulerian_eq_zero_of_not_bounds (by omega)]; simp
        · omega
      · rfl
    have hterm1 : coeff (fin3 (d - 1) (n - 2) (j - 1))
        (subst (substTXAddXY ℚ) (eulerianFullGF ℚ) * hatSymmRefinedGF ℚ) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_contra hne
      have hp1 := left_ne_zero_of_mul hne
      have hp2 := right_ne_zero_of_mul hne
      rw [eq_fin3 p.1, coeff_subst_substTXAddXY_fin3, coeff_eulerianFullGF] at hp1
      rw [eq_fin3 p.2, coeff_hatSymmRefinedGF] at hp2
      split_ifs at hp2 with hv
      · have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
        have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
        have h2 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 2
        simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two] at h0 h1 h2
        have hp2_le : p.2 0 ≤ p.2 1 := by
          by_contra hgt
          rw [symmRefinedEulerian_eq_zero_of_not_bounds (by omega)] at hp2
          simp at hp2
        have hp1_c : p.1 2 ≤ p.1 1 := by
          by_contra hgt; rw [Nat.choose_eq_zero_of_lt (not_le.mp hgt)] at hp1; simp at hp1
        have hp1_0 : p.1 0 ≤ p.1 1 := by
          rcases eq_or_ne (p.1 1) 0 with hz | hpos
          · by_contra hgt
            rw [hz, Nat.cast_zero, eulerianSeq_zero_of_ne_zero (by omega)] at hp1; simp at hp1
          · by_contra hgt
            rw [eulerianSeq_eq_zero_of_le (by omega) (by omega)] at hp1; simp at hp1
        have h' : 3 ≤ n ∧ d ≤ n - 1 ∧ 2 ≤ j ∧ j + 1 ≤ n := ⟨by omega, by omega, by omega, by omega⟩
        exact h ⟨hd1, h'⟩
      · exact hp2 rfl
    rw [ite_eq_left_iff.mpr fun h' ↦ (h' hdn).elim, ite_eq_left_iff.mpr fun h' ↦ (h' hdn).elim,
      hterm1, hterm2_0]
    split_ifs with hd2
    · rw [hterm2_1 hd2.1]; simp
    · simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hdn,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hdn,
      ite_eq_right_iff.mpr fun h' ↦ absurd ⟨Nat.le_of_succ_le h'.1, h'.2⟩ hdn]
    simp

private lemma factorEulerian_zero_middle {n j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) : factorEulerian n 0 j = 0 := by
  have h := factorEulerian_eq_sum_min (n := n) (d := 0) (j := j)
    (by omega) (by omega) (by omega) le_rfl (by omega)
  have hzero : (∑ l ∈ Finset.Icc 1 (n - 2), ∑ k ∈ Finset.range (l + 1),
      ∑ u ∈ Finset.range (min (j - 1) l),
        ((j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
          eulerianSeq ((n : ℤ) - l - 2) ((0 : ℤ) - k - 1) *
          symmRefinedEulerian l k (u + 1) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun u _ ↦ ?_
    rw [eulerianSeq_eq_zero_of_lt_zero_right _ (by omega)]; simp
  simp only [Int.toNat_natCast, hzero, zero_add] at h
  rw [refinedEulerian_eq_zero_of_not_bounds (by omega),
    refinedEulerian_eq_zero_of_not_bounds (by omega)] at h
  omega

private lemma factorEulerianGF_eq_subst_rat :
    factorEulerianGF ℚ =
      X 0 * X 1 ^ 2 * X 2 * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) * hatSymmRefinedGF ℚ +
        X 0 * (1 - X 0) * X 1 ^ 2 * X 2 * refinedEulerianGF ℚ := by
  ext m
  rw [eq_fin3 m]
  set d := m 0; set n := m 1; set j := m 2
  by_cases hbd : 1 ≤ d ∧ 3 ≤ n ∧ d ≤ n - 1 ∧ 2 ≤ j ∧ j + 1 ≤ n
  · obtain ⟨hd1, hn3, hdn, hj2, hjn⟩ := hbd
    rw [coeff_factorEulerianGF, ite_eq_left_iff.mpr fun h ↦ (h ⟨hj2, hjn⟩).elim,
      Algebra.algebraMap_self, RingHom.id_apply,
      map_add, mul_assoc (X 0 * X 1 ^ 2 * X 2), coeff_X0_X1_sq_X2_mul,
      coeff_X0_mul_one_sub_X0_mul_X1_sq_X2,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hd1, by omega, by omega⟩).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hd1, by omega, by omega⟩).elim,
      coeff_term1_antidiag d n j hd1 hn3 hj2 hjn]
    have hsum := congr_arg (Int.cast (R := ℚ))
      (factorEulerian_eq_sum_min (n := n) (d := d) (j := j)
        (by omega) (by omega) (by omega) (by omega) (by omega))
    simp only [Int.toNat_natCast, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_sum] at hsum
    have hterm2_0 : coeff (fin3 (d - 1) (n - 2) (j - 1)) (refinedEulerianGF ℚ) =
        (refinedEulerian ((n : ℤ) - 2) ((d : ℤ) - 1) ((j : ℤ) - 1) : ℚ) /
          (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ) := by
      rw [coeff_refinedEulerianGF, ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim,
        Algebra.algebraMap_self, RingHom.id_apply]
      have hn_eq : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      have hd_eq : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      have hj_eq : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rw [hn_eq, hd_eq, hj_eq, show j - 1 - 1 = j - 2 by omega,
        show n - 2 - (j - 1) = n - j - 1 by omega, mul_comm]
    have hterm2_1 :
        (if 2 ≤ d ∧ 2 ≤ n ∧ 1 ≤ j then coeff (fin3 (d - 2) (n - 2) (j - 1)) (refinedEulerianGF ℚ)
          else 0) =
        (refinedEulerian ((n : ℤ) - 2) ((d : ℤ) - 2) ((j : ℤ) - 1) : ℚ) /
          (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ) := by
      by_cases hd2 : 2 ≤ d
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hd2, by omega, by omega⟩).elim,
          coeff_refinedEulerianGF, ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim,
          Algebra.algebraMap_self, RingHom.id_apply]
        have hn_eq : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
        have hd_eq : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
        have hj_eq : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hn_eq, hd_eq, hj_eq, show j - 1 - 1 = j - 2 by omega,
          show n - 2 - (j - 1) = n - j - 1 by omega, mul_comm]
      · have hd_eq1 : d = 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, hd_eq1]
        rw [show ((1 : ℕ) : ℤ) - 2 = -1 by ring,
          refinedEulerian_eq_zero_of_not_bounds (by omega), Nat.cast_zero, zero_div]
    rw [hterm2_0, hterm2_1]
    rw [hsum]
    ring
  · rw [coeff_factorEulerianGF_rhs_zero hbd, coeff_factorEulerianGF]
    split_ifs with hb
    · rcases eq_or_ne d 0 with hd0 | hd0
      · rw [hd0, show ((0 : ℕ) : ℤ) = 0 from rfl,
          factorEulerian_zero_middle (by omega) hb.1 hb.2]
        simp
      · rw [factorEulerian_eq_zero_of_not_bounds (by omega)]; simp
    · rfl

private lemma map_algebraMap_hatSymmRefinedGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (hatSymmRefinedGF ℚ) = hatSymmRefinedGF R := by
  ext m; rw [eq_fin3 m, coeff_map, coeff_hatSymmRefinedGF, coeff_hatSymmRefinedGF]
  split_ifs <;> simp

private lemma map_algebraMap_refinedEulerianGF' (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (refinedEulerianGF ℚ) = refinedEulerianGF R := by
  ext m; rw [eq_fin3 m, coeff_map, coeff_refinedEulerianGF, coeff_refinedEulerianGF]
  split_ifs <;> simp

private lemma map_algebraMap_factorEulerianGF' (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (factorEulerianGF ℚ) = factorEulerianGF R := by
  ext m; rw [eq_fin3 m, coeff_map, coeff_factorEulerianGF, coeff_factorEulerianGF]
  split_ifs <;> simp

private lemma map_algebraMap_subst_eulerianFullGF' (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) =
      subst (substTXAddXY R) (eulerianFullGF R) := by
  ext m
  rw [eq_fin3 m, coeff_map, coeff_subst_substTXAddXY_fin3, coeff_subst_substTXAddXY_fin3,
    coeff_eulerianFullGF, coeff_eulerianFullGF]
  simp

/-- Substitution identity for $E(t, x, y)$ over any $\mathbb{Q}$-algebra:
$$E(t, x, y) = t x^2 y (A(t, x + x y) + 1) \hat{U}(t, x, y) + t (1 - t) x^2 y A(t, x, y).$$ -/
theorem factorEulerianGF_eq_subst (R : Type*) [CommRing R] [Algebra ℚ R] :
    factorEulerianGF R =
      X 0 * X 1 ^ 2 * X 2 * subst (substTXAddXY R) (eulerianFullGF R) * hatSymmRefinedGF R +
        X 0 * (1 - X 0) * X 1 ^ 2 * X 2 * refinedEulerianGF R := by
  have h := congr_arg (MvPowerSeries.map (algebraMap ℚ R)) factorEulerianGF_eq_subst_rat
  simpa only [map_add, map_mul, map_sub, map_one, map_pow, map_X,
    map_algebraMap_factorEulerianGF', map_algebraMap_subst_eulerianFullGF',
    map_algebraMap_hatSymmRefinedGF, map_algebraMap_refinedEulerianGF'] using h

/-- Cleared-denominator closed form for $E(t, x, y)$ over any $\mathbb{Q}$-algebra:
$$(t - e^{(t - 1) x (y + 1)})^2 E(t, x, y) = t (t - 1)^2 x^3 y^2 e^{(t - 1) x}
  (e^{2 (t - 1) x y} + 1).$$ -/
theorem sq_t_sub_exp_mul_factorEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    (X 0 - expTSubOneXAddXY R) ^ 2 * factorEulerianGF R =
      X 0 * (X 0 - 1) ^ 2 * X 1 ^ 3 * X 2 ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1) := by
  let D : MvPowerSeries (Fin 3) R := X 0 - expTSubOneXAddXY R
  let E0 : MvPowerSeries (Fin 3) R := formalExp ((X 0 - 1) * X 1)
  let Ey : MvPowerSeries (Fin 3) R := expTSubOneXY R
  have h1 := t_sub_expTSubOneXAddXY_mul_subst_eulerianFullGF R
  have h2 := t_sub_exp_mul_hatSymmRefinedGF R
  have h3 := t_sub_exp_mul_refinedEulerianGF R
  have hE1 : expTSubOneXAddXY R = E0 * Ey := expTSubOneXAddXY_eq_mul R
  have hE2 : Ey ^ 2 = formalExp (2 * (X 0 - 1) * X 1 * X 2) := expTSubOneXY_sq R
  calc D ^ 2 * factorEulerianGF R
      = X 0 * X 1 ^ 2 * X 2 * (D * subst (substTXAddXY R) (eulerianFullGF R)) *
          (D * hatSymmRefinedGF R) +
        X 0 * (1 - X 0) * X 1 ^ 2 * X 2 * D * (D * refinedEulerianGF R) := by
          rw [factorEulerianGF_eq_subst R]; ring
    _ = X 0 * X 1 ^ 2 * X 2 * (X 0 - 1) *
          ((X 0 - 1) * X 1 * X 2 * (X 0 * Ey + E0)) +
        X 0 * (1 - X 0) * X 1 ^ 2 * X 2 * (X 0 - E0 * Ey) *
          ((X 0 - 1) * X 1 * X 2 * Ey) := by
          rw [h1, h2, h3]; dsimp only [D]; rw [hE1]
    _ = X 0 * (X 0 - 1) ^ 2 * X 1 ^ 3 * X 2 ^ 2 * E0 * (Ey ^ 2 + 1) := by ring
    _ = X 0 * (X 0 - 1) ^ 2 * X 1 ^ 3 * X 2 ^ 2 * formalExp ((X 0 - 1) * X 1) *
          (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1) := by rw [← hE2]

/-- Closed-form rational expression for $E(t, x, y)$ over any characteristic-zero field:
$$E(t, x, y) = \frac{t (t - 1)^2 x^3 y^2 e^{(t - 1) x} (e^{2 (t - 1) x y} + 1)}
  {(t - e^{(t - 1) x (y + 1)})^2}.$$ -/
theorem factorEulerianGF_eq_div (K : Type*) [Field K] [CharZero K] :
    factorEulerianGF K =
      (X 0 * (X 0 - 1) ^ 2 * X 1 ^ 3 * X 2 ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) *
        ((X 0 - expTSubOneXAddXY K) ^ 2)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact sq_t_sub_exp_mul_factorEulerianGF K

end Theorem32

end Papers.arxiv_2102_08508

end
