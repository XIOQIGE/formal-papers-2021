module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2103_13307.KolbergQuatuor

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Rational Representation (9) and Seriality of Kolberg's Quatuor

This module continues `Papers.arxiv_2103_13307.KolbergQuatuor` and formalizes under standard
Lean axioms the rational representation `(9)` and serial-quatuor certificate for Kolberg's quatuor
($y \ne 0$) from `Le quatuor de Kolberg` in Labib Haddad, *"Des critères de transcendance inspirés
par un texte de Kolberg daté de 1962"* (`arXiv:2103.13307v1`, lines 505–546):

1. **Polynomial families $P_m$ and $Q_{m+1}$**: `kolbergPolyP m` $\in \mathbb{Q}[y][u]$ (exact
   degree $m$, positive integer leading coefficient) and `kolbergPolyQ m` $\in \mathbb{Q}(y)[t]$
   (exact degree $m$).
2. **Rational functions $R_k$ and specializations**: `kolbergRatFunc k` $\in \mathbb{Q}(y)(t)$,
   rational specializations `kolbergRatFuncAt k r` $\in \mathbb{Q}(t)$, explicit values at
   $k = 1, 0, -1$, and non-vanishing away from poles.
3. **Equation `(9)` and seriality**: complex and real formulas `kolbergTComplex_neg_nat_comp`,
   `kolbergTComplex_succ_nat_comp`, `kolbergTComplex_comp_eq_exp_mul_evalRatFunc`,
   `kolbergF_neg_nat`, `kolbergF_succ_nat`, `kolbergF_eq_rpow_mul_evalRatFunc`, closed forms
   `kolbergF_zero`, `kolbergF_neg_one`, `kolbergF_two`, `kolbergF_three`, and seriality
   `isSerialQuatuorWith_kolberg`, `isSerialQuatuor_kolberg`.

## Main declarations

* `kolbergPolyP`, `kolbergPolyP_zero`, `kolbergPolyP_succ`, `kolbergPolyP_natDegree_and_coeff`,
  `natDegree_kolbergPolyP`: polynomials $P_m(u, y)$ for $k = -m \le 0$.
* `kolbergPolyQ`, `kolbergPolyQ_zero`, `kolbergPolyQ_succ`, `natDegree_kolbergPolyQ`:
  rational-coefficient polynomials $Q_{m+1}(t, y)$ for $k = m + 1 \ge 1$.
* `kolbergRatFunc`, `kolbergRatFunc_of_pos`, `kolbergRatFunc_neg_nat`, `kolbergRatFuncAt`,
  `eval_kolbergRatFuncAt_neg_nat`, `eval_kolbergRatFuncAt_succ_nat`, `kolbergRatFuncAt_one`,
  `kolbergRatFuncAt_zero`, `kolbergRatFuncAt_neg_one`, `kolbergRatFuncAt_ne_zero`: rational
  functions $R_k(t, y)$ and $R_k(t, r)$.
* `kolbergTComplex_neg_nat_comp`, `kolbergTComplex_succ_nat_comp`,
  `kolbergTComplex_comp_eq_exp_mul_evalRatFunc`, `kolbergF_neg_nat`, `kolbergF_succ_nat`,
  `kolbergF_eq_rpow_mul_evalRatFunc`, `kolbergF_zero`, `kolbergF_neg_one`, `kolbergF_two`,
  `kolbergF_three`: equation `(9)` and explicit closed forms.
* `isSerialQuatuorWith_kolberg`, `isSerialQuatuor_kolberg`: serial quatuor certificates on
  $[0, e^{-1})$ and $[0, \eta)$ for every $0 < \eta < 1$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`, lines 505–546):
  `kolbergPolyP`, `natDegree_kolbergPolyP`, `kolbergPolyQ`, `natDegree_kolbergPolyQ`,
  `kolbergRatFunc`, `kolbergRatFuncAt`, `kolbergTComplex_neg_nat_comp`,
  `kolbergTComplex_succ_nat_comp`, `kolbergTComplex_comp_eq_exp_mul_evalRatFunc`,
  `kolbergF_neg_nat`, `kolbergF_succ_nat`, `kolbergF_eq_rpow_mul_evalRatFunc`, `kolbergF_zero`,
  `kolbergF_neg_one`, `kolbergF_two`, `kolbergF_three`, `isSerialQuatuorWith_kolberg`,
  `isSerialQuatuor_kolberg`.

## Formalization notes

None. Because `Real.IsQuatuorOn` requires strict `η < 1`, `isSerialQuatuorWith_kolberg` is
parameterized over every `0 < η < 1` (covering `[0, 1)`).
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped _root_.Polynomial Topology

section RationalRepresentation

private lemma one_sub_ratFuncX_ne_zero (K : Type*) [Field K] :
    (1 - (RatFunc.X : RatFunc K)) ≠ 0 := by
  rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_sub]
  exact RatFunc.algebraMap_ne_zero fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this

private lemma rat_add_nat_ne_zero_of_poles {k : ℤ} {r : ℚ} (hr0 : r ≠ 0)
    (hr_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ)) :
    ∀ j : ℕ, j ≤ (k - 1).toNat → r + (j : ℚ) ≠ 0 := fun j hj ↦ by
  cases j with
  | zero => simpa using hr0
  | succ i => intro h; exact hr_poles (i + 1) (by omega) (by omega) (eq_neg_of_add_eq_zero_left h)

/-- Polynomial $P_m(u, y) \in \mathbb{Q}[y][u]$ of exact degree $m$ in $u = (1 - t)^{-1}$
representing $F_{-m}(t, y) = t^y (1 - t)^{-(m+1)} P_m((1 - t)^{-1}, y)$ for $k = -m \le 0$. -/
noncomputable def kolbergPolyP : ℕ → Polynomial (Polynomial ℚ)
  | 0 => 1
  | m + 1 =>
    (Polynomial.C ((m + 1 : ℕ) : Polynomial ℚ) * Polynomial.X +
      Polynomial.C (Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ))) * kolbergPolyP m +
      (Polynomial.X ^ 2 - Polynomial.X) * (kolbergPolyP m).derivative

/-- Base case $P_0(u, y) = 1$. -/
@[simp]
theorem kolbergPolyP_zero : kolbergPolyP 0 = 1 := by rfl

/-- Recurrence relation for `kolbergPolyP`. -/
theorem kolbergPolyP_succ (m : ℕ) :
    kolbergPolyP (m + 1) =
      (Polynomial.C ((m + 1 : ℕ) : Polynomial ℚ) * Polynomial.X +
        Polynomial.C (Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ))) * kolbergPolyP m +
        (Polynomial.X ^ 2 - Polynomial.X) * (kolbergPolyP m).derivative := by
  rfl

/-- Exact degree `m` and positive integer leading coefficient of `kolbergPolyP m`. -/
theorem kolbergPolyP_natDegree_and_coeff (m : ℕ) :
    (kolbergPolyP m).natDegree = m ∧
      ∃ c : ℕ, 0 < c ∧ (kolbergPolyP m).coeff m = Polynomial.C (c : ℚ) := by
  induction m with
  | zero => exact ⟨by simp, 1, zero_lt_one, by simp⟩
  | succ m ih =>
    obtain ⟨hdeg, c, hc_pos, hcoeff⟩ := ih
    have hP_gt : ∀ d, m < d → (kolbergPolyP m).coeff d = 0 := fun d hd ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hd)
    have hX2 : (Polynomial.X ^ 2 * (kolbergPolyP m).derivative).coeff (m + 1) =
        (m : Polynomial ℚ) * (kolbergPolyP m).coeff m := by
      rw [Polynomial.coeff_X_pow_mul']
      cases m with
      | zero => simp
      | succ j =>
        rw [ite_eq_left (by omega : 2 ≤ j + 2), show j + 2 - 2 = j by omega,
          Polynomial.coeff_derivative]; push_cast; ring
    have hcoeff_s : (kolbergPolyP (m + 1)).coeff (m + 1) =
        Polynomial.C (((2 * m + 1) * c : ℕ) : ℚ) := by
      rw [kolbergPolyP_succ, Polynomial.coeff_add, add_mul, sub_mul, Polynomial.coeff_add,
        Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, hP_gt (m + 1) (Nat.lt_succ_self m), mul_zero, add_zero,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hP_gt (m + 1) (Nat.lt_succ_self m),
        zero_mul, sub_zero, hX2, hcoeff]
      simp only [← map_natCast Polynomial.C, ← Polynomial.C_mul, ← Polynomial.C_add]
      congr 1; push_cast; ring
    have hne : (kolbergPolyP (m + 1)).coeff (m + 1) ≠ 0 := by
      rw [hcoeff_s]
      exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) hc_pos).ne')
    have hle : (kolbergPolyP (m + 1)).natDegree ≤ m + 1 := by
      rw [kolbergPolyP_succ]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have hA : (Polynomial.C ((m + 1 : ℕ) : Polynomial ℚ) * Polynomial.X +
            Polynomial.C (Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ))).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
              (by rw [Polynomial.natDegree_C]; exact zero_le_one))
        exact Polynomial.natDegree_mul_le.trans (by omega)
      · cases m with
        | zero => simp
        | succ j =>
          have hB : (Polynomial.X ^ 2 - Polynomial.X : Polynomial (Polynomial ℚ)).natDegree ≤ 2 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
          have hPd : (kolbergPolyP (j + 1)).derivative.natDegree ≤ j := by
            have := Polynomial.natDegree_derivative_le (kolbergPolyP (j + 1)); omega
          exact Polynomial.natDegree_mul_le.trans (by omega)
    exact ⟨le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne),
      (2 * m + 1) * c, Nat.mul_pos (by omega) hc_pos, hcoeff_s⟩

/-- Exact degree of `kolbergPolyP m`: $\deg_u P_m(u, y) = m$. -/
theorem natDegree_kolbergPolyP (m : ℕ) : (kolbergPolyP m).natDegree = m :=
  (kolbergPolyP_natDegree_and_coeff m).1

private noncomputable def kolbergPolyQOver {K : Type*} [Field K] (y : K) : ℕ → Polynomial K
  | 0 => Polynomial.C y⁻¹
  | m + 1 =>
    let p := (1 - Polynomial.X) * kolbergPolyQOver y m
    ∑ j ∈ Finset.range (m + 2), Polynomial.monomial j (p.coeff j / (y + (j : K)))

private lemma coeff_kolbergPolyQOver_succ {K : Type*} [Field K] (y : K) (m j : ℕ) :
    (kolbergPolyQOver y (m + 1)).coeff j =
      if j < m + 2 then (((1 - Polynomial.X) * kolbergPolyQOver y m).coeff j) / (y + (j : K))
      else 0 := by
  change (∑ i ∈ Finset.range (m + 2),
    Polynomial.monomial i
      (((1 - Polynomial.X) * kolbergPolyQOver y m).coeff i / (y + (i : K)))).coeff j = _
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < m + 2
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_monomial]; simp
    · intro i _ hij
      have : j ≠ i := hij.symm
      rw [Polynomial.coeff_monomial]; simp [*]
    · intro h
      exact absurd (Finset.mem_range.mpr hj) h
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
    have : j ≠ i := hij.symm
    rw [Polynomial.coeff_monomial]; simp [*]

private lemma map_kolbergPolyQOver {K L : Type*} [Field K] [Field L] (f : K →+* L) (y : K)
    (m : ℕ) : (kolbergPolyQOver y m).map f = kolbergPolyQOver (f y) m := by
  induction m with
  | zero => simp [kolbergPolyQOver]
  | succ m ih =>
    ext j; rw [Polynomial.coeff_map, coeff_kolbergPolyQOver_succ, coeff_kolbergPolyQOver_succ]
    split_ifs
    · rw [map_div₀, map_add, map_natCast, ← Polynomial.coeff_map, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, ih]
    · simp

private lemma kolbergPolyQOver_natDegree_and_coeff {K : Type*} [Field K] {y : K} (m : ℕ)
    (hy : ∀ j : ℕ, j ≤ m → y + (j : K) ≠ 0) :
    (kolbergPolyQOver y m).natDegree = m ∧ (kolbergPolyQOver y m).coeff m ≠ 0 := by
  induction m with
  | zero =>
    exact ⟨by simp [kolbergPolyQOver],
      by simp [kolbergPolyQOver, inv_ne_zero (by simpa using hy 0 le_rfl)]⟩
  | succ m ih =>
    obtain ⟨hdeg, hcm⟩ := ih (fun j hj ↦ hy j (hj.trans (Nat.le_succ m)))
    have hcoeff_m1 : (kolbergPolyQOver y (m + 1)).coeff (m + 1) ≠ 0 := by
      have h0 : (kolbergPolyQOver y m).coeff (m + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_kolbergPolyQOver_succ, ite_eq_left (Nat.lt_succ_self _), sub_mul, one_mul,
        Polynomial.coeff_sub, Polynomial.coeff_X_mul, h0, zero_sub]
      exact div_ne_zero (neg_ne_zero.mpr hcm) (hy (m + 1) le_rfl)
    have hle : (kolbergPolyQOver y (m + 1)).natDegree ≤ m + 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
        rw [coeff_kolbergPolyQOver_succ, ite_eq_right (by omega)]
    exact ⟨le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_m1), hcoeff_m1⟩

private lemma kolbergPolyQOver_ode {K : Type*} [Field K] {y : K} (m : ℕ)
    (hy : ∀ j : ℕ, j ≤ m + 1 → y + (j : K) ≠ 0) :
    Polynomial.X * (kolbergPolyQOver y (m + 1)).derivative +
      Polynomial.C y * kolbergPolyQOver y (m + 1) =
      (1 - Polynomial.X) * kolbergPolyQOver y m := by
  have hdeg := (kolbergPolyQOver_natDegree_and_coeff m
    (fun j hj ↦ hy j (hj.trans (Nat.le_succ m)))).1
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have hXd : (Polynomial.X * (kolbergPolyQOver y (m + 1)).derivative).coeff j =
      (j : K) * (kolbergPolyQOver y (m + 1)).coeff j := by
    cases j with
    | zero => simp
    | succ i => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [hXd, ← add_mul, add_comm, coeff_kolbergPolyQOver_succ]
  split_ifs with hj
  · exact mul_div_cancel₀ _ (hy j (by omega))
  · rw [mul_zero]; symm
    have h1X : (1 - Polynomial.X : Polynomial K).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_mul_le.trans_lt (by omega))

/-- Rational-coefficient polynomial $Q_{m+1}(t, y) \in \mathbb{Q}(y)[t]$ of exact degree $m$
representing $F_{m+1}(t, y) = t^y Q_{m+1}(t, y)$ for $k = m + 1 \ge 1$. -/
noncomputable def kolbergPolyQ (m : ℕ) : Polynomial (RatFunc ℚ) :=
  kolbergPolyQOver (RatFunc.X : RatFunc ℚ) m

/-- Base case $Q_1(t, y) = y^{-1}$. -/
@[simp]
theorem kolbergPolyQ_zero : kolbergPolyQ 0 = Polynomial.C (RatFunc.X : RatFunc ℚ)⁻¹ := by rfl

/-- Recurrence relation for `kolbergPolyQ`. -/
theorem kolbergPolyQ_succ (m : ℕ) :
    kolbergPolyQ (m + 1) =
      ∑ j ∈ Finset.range (m + 2),
        Polynomial.monomial j
          (((1 - Polynomial.X) * kolbergPolyQ m).coeff j / (RatFunc.X + (j : RatFunc ℚ))) := by
  rfl

/-- Exact degree of `kolbergPolyQ m`: $\deg_t Q_{m+1}(t, y) = m$. -/
theorem natDegree_kolbergPolyQ (m : ℕ) : (kolbergPolyQ m).natDegree = m := by
  refine (kolbergPolyQOver_natDegree_and_coeff (y := (RatFunc.X : RatFunc ℚ)) m fun j _ ↦ ?_).1
  rw [show (RatFunc.X : RatFunc ℚ) + (j : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + Polynomial.C (j : ℚ)) by
    simp [RatFunc.algebraMap_X]]
  exact RatFunc.algebraMap_ne_zero fun h0 ↦ by
    have := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h0; simp at this

private lemma eval_ratFunc_div_of_ne_zero.{u} {K L : Type u} [Field K] [Field L] (f : K →+* L)
    {a : L} {P Q : Polynomial K} (hQ : Q.eval₂ f a ≠ 0) :
    (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).denom.eval₂ f a ≠ 0 ∧
      RatFunc.eval f a (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
        P.eval₂ f a / Q.eval₂ f a := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  exact ⟨fun h ↦ hQ (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a
      ((RatFunc.denom_dvd hQ0).mpr ⟨P, rfl⟩) h),
    ratFunc_eval_div_algebraMap f P Q hQ⟩

private lemma eval_ratFunc_neg {K : Type} [Field K] (f : ℚ →+* K) {a : K} {c : RatFunc ℚ}
    (hc : c.denom.eval₂ f a ≠ 0) :
    (-c).denom.eval₂ f a ≠ 0 ∧ RatFunc.eval f a (-c) = -RatFunc.eval f a c := by
  have h : -c = algebraMap ℚ[X] (RatFunc ℚ) (-c.num) / algebraMap ℚ[X] (RatFunc ℚ) c.denom := by
    rw [map_neg, neg_div, RatFunc.num_div_denom]
  obtain ⟨hd, he⟩ := eval_ratFunc_div_of_ne_zero f (P := -c.num) hc
  exact ⟨h ▸ hd, by rw [h, he, Polynomial.eval₂_neg, neg_div, ← RatFunc.eval]⟩

private lemma eval_coeff_kolbergPolyQ {K : Type} [Field K] (f : ℚ →+* K) (m j : ℕ) {y : K}
    (hy : ∀ i : ℕ, i ≤ m → y + (i : K) ≠ 0) :
    ((kolbergPolyQ m).coeff j).denom.eval₂ f y ≠ 0 ∧
      RatFunc.eval f y ((kolbergPolyQ m).coeff j) = (kolbergPolyQOver y m).coeff j := by
  induction m generalizing j with
  | zero =>
    by_cases hj : j = 0
    · subst hj
      have hX : (RatFunc.X : RatFunc ℚ)⁻¹ =
          algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
        rw [map_one, one_div, RatFunc.algebraMap_X]
      obtain ⟨hd, he⟩ := eval_ratFunc_div_of_ne_zero f (P := 1) (Q := Polynomial.X)
        (by simpa using hy 0 le_rfl)
      rw [kolbergPolyQ, kolbergPolyQOver, Polynomial.coeff_C_zero, hX]
      exact ⟨hd, by simpa [kolbergPolyQOver, one_div] using he⟩
    · simp [kolbergPolyQ, kolbergPolyQOver, Polynomial.coeff_C_of_ne_zero hj]
  | succ m ih =>
    have ih' := fun l ↦ ih l (fun i hi ↦ hy i (hi.trans (Nat.le_succ m)))
    rw [kolbergPolyQ, coeff_kolbergPolyQOver_succ, coeff_kolbergPolyQOver_succ]
    split_ifs with hj
    · set a : RatFunc ℚ := ((1 - Polynomial.X) * kolbergPolyQ m).coeff j
      have ha : a.denom.eval₂ f y ≠ 0 ∧
          RatFunc.eval f y a = ((1 - Polynomial.X) * kolbergPolyQOver y m).coeff j := by
        cases j with
        | zero => simpa [a, sub_mul, one_mul] using ih' 0
        | succ i =>
          have h1 := ih' (i + 1)
          obtain ⟨hd2, he2⟩ := eval_ratFunc_neg f (ih' i).1
          have hsub : a = (kolbergPolyQ m).coeff (i + 1) + -((kolbergPolyQ m).coeff i) := by
            dsimp [a]; rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
              sub_eq_add_neg]
          refine ⟨fun h0 ↦ mul_ne_zero h1.1 hd2 ?_, ?_⟩
          · rw [← Polynomial.eval₂_mul]
            exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f y
              (RatFunc.denom_add_dvd _ _) (hsub ▸ h0)
          · rw [hsub, RatFunc.eval_add f y h1.1 hd2, h1.2, he2, (ih' i).2, sub_mul, one_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul, sub_eq_add_neg]
      have hdiv : ((1 - Polynomial.X) * kolbergPolyQOver (RatFunc.X : RatFunc ℚ) m).coeff j /
          (RatFunc.X + (j : RatFunc ℚ)) =
          algebraMap ℚ[X] (RatFunc ℚ) a.num /
            algebraMap ℚ[X] (RatFunc ℚ) (a.denom * (Polynomial.X + Polynomial.C (j : ℚ))) := by
        change a / (RatFunc.X + (j : RatFunc ℚ)) = _
        rw [map_mul, ← div_div, RatFunc.num_div_denom]; simp [RatFunc.algebraMap_X]
      obtain ⟨hden, hev⟩ := eval_ratFunc_div_of_ne_zero f (a := y)
        (P := a.num) (Q := a.denom * (Polynomial.X + Polynomial.C (j : ℚ)))
        (by simpa using mul_ne_zero ha.1 (hy j (by omega)))
      exact ⟨hdiv ▸ hden, by rw [hdiv, hev, Polynomial.eval₂_mul, Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_natCast, ← div_div, ← RatFunc.eval, ha.2]⟩
    · simp

private lemma kolbergPolyQ_sum_eq_eval {K : Type} [Field K] (f : ℚ →+* K) (m : ℕ) {y : K}
    (hy : ∀ j : ℕ, j ≤ m → y + (j : K) ≠ 0) (t : K) :
    (kolbergPolyQ m).sum (fun j c ↦ RatFunc.eval f y c * t ^ j) =
      (kolbergPolyQOver y m).eval t := by
  have hdegQ := natDegree_kolbergPolyQ m
  have hdegO := (kolbergPolyQOver_natDegree_and_coeff m hy).1
  rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by omega), Polynomial.sum_def,
    Finset.sum_subset (s₂ := Finset.range (m + 1))
      (fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hdegQ ▸ Polynomial.le_natDegree_of_mem_supp j hj)))
      (fun j _ hj ↦ by simp [Polynomial.notMem_support_iff.mp hj])]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(eval_coeff_kolbergPolyQ f m j hy).2]

private lemma continuousAt_kolbergPolyQOver_eval (m : ℕ) (t : ℂ) {y₀ : ℂ}
    (hy₀ : ∀ j : ℕ, j ≤ m → y₀ + (j : ℂ) ≠ 0) :
    ContinuousAt (fun y : ℂ ↦ (kolbergPolyQOver y m).eval t) y₀ := by
  have hcoeff : ∀ j : ℕ, ContinuousAt (fun y : ℂ ↦ (kolbergPolyQOver y m).coeff j) y₀ := by
    induction m with
    | zero =>
      intro j; by_cases hj : j = 0
      · subst hj
        have hy0 : y₀ ≠ 0 := by simpa using hy₀ 0 le_rfl
        simpa [kolbergPolyQOver] using continuousAt_inv₀ hy0
      · simpa [kolbergPolyQOver, Polynomial.coeff_C_of_ne_zero hj] using continuousAt_const
    | succ m ih =>
      intro j; have ih' := ih (fun i hi ↦ hy₀ i (hi.trans (Nat.le_succ m)))
      simp_rw [coeff_kolbergPolyQOver_succ]; split_ifs with hj
      · have hnum :
            ContinuousAt (fun y : ℂ ↦ ((1 - Polynomial.X) * kolbergPolyQOver y m).coeff j) y₀ := by
          cases j with
          | zero => simpa only [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
              sub_zero] using ih' 0
          | succ i =>
            simp_rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
            exact (ih' (i + 1)).sub (ih' i)
        exact hnum.div (continuousAt_id.add continuousAt_const) (hy₀ j (by omega))
      · exact continuousAt_const
  have heq : (fun y : ℂ ↦ (kolbergPolyQOver y m).eval t) =
      fun y : ℂ ↦ ∑ j ∈ Finset.range (m + 1), (kolbergPolyQOver y m).coeff j * t ^ j := by
    ext y; rw [Polynomial.eval_eq_sum_range' (n := m + 1)]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    cases m with
    | zero => exact Polynomial.coeff_C_of_ne_zero (by omega)
    | succ m' => rw [coeff_kolbergPolyQOver_succ, ite_eq_right (by omega)]
  rw [heq]; exact tendsto_finsetSum _ fun j _ ↦ (hcoeff j).mul continuousAt_const

private lemma kolbergTComplex_neg_nat_comp_aux (m : ℕ) (y : ℂ) {t : ℂ} (ht : t ∈ treeDomain) :
    kolbergTComplex (-(m : ℤ)) (t * Complex.exp (-t)) y =
      Complex.exp (y * t) * (1 - t) ^ (-((m : ℤ) + 1)) *
        Polynomial.eval₂ (Polynomial.aeval y).toRingHom (1 - t)⁻¹ (kolbergPolyP m) := by
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := (mem_treeDomain_iff.mp ht).1; rw [← h, norm_one] at this; exact lt_irrefl _ this
  induction m generalizing y t with
  | zero =>
    have hne : ∀ y' : ℂ, (∀ n : ℕ, y' + (n : ℂ) ≠ 0) →
        kolbergTComplex 0 (t * Complex.exp (-t)) y' = Complex.exp (y' * t) / (1 - t) := by
      intro y' hy'
      have hy0 : y' ≠ 0 := by simpa using hy' 0
      have h5 := div_mul_deriv_kolbergTComplex_comp 0 (y := y') ht (fun n _ ↦ hy' n)
      have hev : (fun z : ℂ ↦ kolbergTComplex 1 (z * Complex.exp (-z)) y') =ᶠ[𝓝 t]
          fun z : ℂ ↦ Complex.exp (y' * z) / y' :=
        Filter.eventually_of_mem (isOpen_treeDomain.mem_nhds ht) fun z hz ↦ by
          obtain ⟨hz1, hzx⟩ := mem_treeDomain_iff.mp hz
          exact kolbergTComplex_one_comp hy0 hz1 hzx
      have hd2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (y' * z) / y') (Complex.exp (y' * t)) t :=
        (((hasDerivAt_id' t).const_mul y').cexp.div_const y').congr_deriv (by field_simp [hy0])
      obtain ⟨ht1', htx'⟩ := mem_treeDomain_iff.mp ht
      rw [zero_add, hev.deriv_eq, hd2.deriv, kolbergTComplex_one_comp hy0 ht1' htx'] at h5
      rw [← h5]; field_simp [ht1, hy0]; ring
    simpa [div_eq_mul_inv] using eq_of_continuousAt_of_forall_add_nat_ne_zero
      (analyticOnNhd_kolbergTComplex_y 0 (mem_treeDomain_iff.mp ht).2 y
        (fun n hn ↦ by omega)).continuousAt
      (by fun_prop : ContinuousAt (fun y' : ℂ ↦ Complex.exp (y' * t) / (1 - t)) y) hne
  | succ m ih =>
    have h5 := div_mul_deriv_kolbergTComplex_comp (-((m + 1 : ℕ) : ℤ)) (y := y) ht
      (fun n hn ↦ by omega)
    rw [show (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) by omega] at h5
    set Pm : Polynomial ℂ := (kolbergPolyP m).map (Polynomial.aeval y).toRingHom
    have hev : (fun z : ℂ ↦ kolbergTComplex (-(m : ℤ)) (z * Complex.exp (-z)) y) =ᶠ[𝓝 t]
        fun z : ℂ ↦ Complex.exp (y * z) * ((1 - z)⁻¹) ^ (m + 1) * Pm.eval (1 - z)⁻¹ := by
      filter_upwards [isOpen_treeDomain.mem_nhds ht] with z hz
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := (mem_treeDomain_iff.mp hz).1; rw [← h, norm_one] at this; exact lt_irrefl _ this
      rw [ih y hz hz1, Polynomial.eval_map, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, inv_pow]
    have hu : HasDerivAt (fun z : ℂ ↦ (1 - z)⁻¹) (((1 - t)⁻¹) ^ 2) t :=
      (((hasDerivAt_const t (1 : ℂ)).fun_sub (hasDerivAt_id' t)).inv ht1).congr_deriv
        (by field_simp [ht1]; norm_num)
    have hup : HasDerivAt (fun z : ℂ ↦ ((1 - z)⁻¹) ^ (m + 1))
        ((m + 1 : ℂ) * ((1 - t)⁻¹) ^ m * ((1 - t)⁻¹) ^ 2) t :=
      (hu.pow (m + 1)).congr_deriv (by simp [Nat.cast_add, Nat.cast_one])
    have hPe : HasDerivAt (fun z : ℂ ↦ Pm.eval (1 - z)⁻¹)
        (Pm.derivative.eval (1 - t)⁻¹ * ((1 - t)⁻¹) ^ 2) t := by
      have hpa : HasDerivAt (fun x : ℂ ↦ Pm.eval x) (Pm.derivative.eval (1 - t)⁻¹) (1 - t)⁻¹ := by
        simpa [Polynomial.aeval_def] using Pm.hasDerivAt_aeval (1 - t)⁻¹
      exact hpa.comp t hu
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (y * z)) (y * Complex.exp (y * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul y).cexp
    rw [← h5, hev.deriv_eq, ((hexp.fun_mul hup).fun_mul hPe).deriv, ih y ht ht1, kolbergPolyP_succ]
    dsimp only [Pm]
    simp only [Polynomial.eval_map, Polynomial.derivative_map, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_natCast, Polynomial.aeval_X]
    have hz1 : (1 - t) ^ (-((m : ℤ) + 1)) = ((1 - t)⁻¹) ^ (m + 1) := by
      rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
    have hz2 : (1 - t) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) = ((1 - t)⁻¹) ^ (m + 2) := by
      rw [show -(((m + 1 : ℕ) : ℤ) + 1) = -((m + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        inv_pow]
    set u : ℂ := (1 - t)⁻¹
    have ht_eq : t = 1 - u⁻¹ := by simp [u]
    have hu0 : u ≠ 0 := inv_ne_zero ht1
    rw [hz1, hz2, ht_eq, show u ^ (m + 2) = u ^ m * u ^ 2 by rw [← pow_add],
      show u ^ (m + 1) = u ^ m * u from pow_succ u m]
    push_cast
    field_simp [hu0, ht1]
    ring

/-- **Complex rational identity for $k = -m \le 0$**:
$T_{-m}(t e^{-t}, y) = e^{yt} (1 - t)^{-(m+1)} P_m((1 - t)^{-1}, y)$. -/
theorem kolbergTComplex_neg_nat_comp (m : ℕ) (y : ℂ) {t : ℂ} (ht1 : ‖t‖ < 1)
    (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    kolbergTComplex (-(m : ℤ)) (t * Complex.exp (-t)) y =
      Complex.exp (y * t) * (1 - t) ^ (-((m : ℤ) + 1)) *
        Polynomial.eval₂ (Polynomial.aeval y).toRingHom (1 - t)⁻¹ (kolbergPolyP m) :=
  kolbergTComplex_neg_nat_comp_aux m y (mem_treeDomain_iff.mpr ⟨ht1, htx⟩)

private lemma iteratedDeriv_id_mul_deriv_zero {Φ : ℂ → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ z * deriv Φ z) 0 = (n : ℂ) * iteratedDeriv n Φ 0 := by
  have hid : ContDiffAt ℂ n (fun z : ℂ ↦ z) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid hΦ.deriv.contDiffAt]
  cases n with
  | zero => simp
  | succ m =>
    have hterm : ∀ i ∈ Finset.range (m + 2),
        ((m + 1).choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z) 0 *
          iteratedDeriv (m + 1 - i) (deriv Φ) 0 =
        if i = 1 then ((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) Φ 0 else 0 := fun i _ ↦ by
      rw [show (fun z : ℂ ↦ z) = fun z : ℂ ↦ z ^ 1 by ext z; simp, iteratedDeriv_fun_pow_zero]
      split_ifs with hi1
      · subst hi1; simp [← iteratedDeriv_succ']
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (by omega))]

private lemma kolbergTComplex_succ_nat_comp_over (m : ℕ) {y : ℂ}
    (hy : ∀ j : ℕ, j ≤ m → y + (j : ℂ) ≠ 0) {t : ℂ} (ht : t ∈ treeDomain) :
    kolbergTComplex ((m : ℤ) + 1) (t * Complex.exp (-t)) y =
      Complex.exp (y * t) * (kolbergPolyQOver y m).eval t := by
  induction m generalizing y t with
  | zero =>
    obtain ⟨ht1, htx⟩ := mem_treeDomain_iff.mp ht
    simpa [kolbergPolyQOver, div_eq_mul_inv] using
      kolbergTComplex_one_comp (by simpa using hy 0 le_rfl) ht1 htx
  | succ m ih =>
    refine eq_of_continuousAt_of_forall_add_nat_ne_zero
      (analyticOnNhd_kolbergTComplex_y (((m + 1 : ℕ) : ℤ) + 1) (mem_treeDomain_iff.mp ht).2 y
        (fun n hn ↦ hy n (by omega))).continuousAt
      ((Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousAt.mul
        (continuousAt_kolbergPolyQOver_eval (m + 1) t hy)) fun y' hy' ↦ ?_
    let G : ℂ → ℂ := fun u ↦ kolbergTComplex (((m + 1 : ℕ) : ℤ) + 1) (u * Complex.exp (-u)) y'
    let Φ : ℂ → ℂ := fun w ↦ Complex.exp (-y' * w) * G w - (kolbergPolyQOver y' (m + 1)).eval w
    have hΦ_an : AnalyticOnNhd ℂ Φ treeDomain := fun w hw ↦
      (((analyticAt_const.mul analyticAt_id).cexp').mul
        (AnalyticAt.comp (g := fun u : ℂ ↦ kolbergTComplex (((m + 1 : ℕ) : ℤ) + 1) u y')
          (f := fun u : ℂ ↦ u * Complex.exp (-u))
          (analyticOnNhd_kolbergTComplex_x _ y' (w * Complex.exp (-w))
            (by simpa [Metric.mem_ball, dist_zero_right] using (mem_treeDomain_iff.mp hw).2))
          (by fun_prop))).sub
        (AnalyticOnNhd.eval_polynomial (kolbergPolyQOver y' (m + 1)) w trivial)
    have hΦ_ode : ∀ w ∈ treeDomain, w * deriv Φ w + y' * Φ w = 0 := fun w hw ↦ by
      have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := (mem_treeDomain_iff.mp hw).1; rw [← h, norm_one] at this; exact lt_irrefl _ this
      have h5 := div_mul_deriv_kolbergTComplex_comp ((m : ℤ) + 1) (y := y') hw (fun n _ ↦ hy' n)
      rw [show ((m : ℤ) + 1) + 1 = ((m + 1 : ℕ) : ℤ) + 1 by omega, ih (fun j _ ↦ hy' j) hw] at h5
      have hdG := (hasDerivAt_comp_mul_exp_neg
        (f := fun u : ℂ ↦ kolbergTComplex (((m + 1 : ℕ) : ℤ) + 1) u y')
        (analyticOnNhd_kolbergTComplex_x _ y' (w * Complex.exp (-w))
          (by simpa [Metric.mem_ball, dist_zero_right] using
            (mem_treeDomain_iff.mp hw).2)).differentiableAt).differentiableAt.hasDerivAt
      have hdE : HasDerivAt (fun u : ℂ ↦ Complex.exp (-y' * u))
          (-y' * Complex.exp (-y' * w)) w := by
        simpa [mul_comm] using ((hasDerivAt_id' w).const_mul (-y')).cexp
      have hdΦ := (hdE.fun_mul hdG).fun_sub ((kolbergPolyQOver y' (m + 1)).hasDerivAt_aeval w)
      have hP_ode := congrArg (Polynomial.eval w) (kolbergPolyQOver_ode m (fun j _ ↦ hy' j))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C] at hP_ode
      have hemul : Complex.exp (-y' * w) * Complex.exp (y' * w) = 1 := by
        rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      have h5' : w * deriv G w + y' * (1 - w) * G w =
          (1 - w) * (Complex.exp (y' * w) * (kolbergPolyQOver y' m).eval w) := by
        rw [← h5]; field_simp [hw1]; ring
      have hΦ_deriv : deriv Φ w = -y' * Complex.exp (-y' * w) * G w +
          Complex.exp (-y' * w) * deriv G w - (kolbergPolyQOver y' (m + 1)).derivative.eval w := by
        have hΦ_eq : Φ = fun i : ℂ ↦ Complex.exp (-y' * i) *
            kolbergTComplex (((m + 1 : ℕ) : ℤ) + 1) (i * Complex.exp (-i)) y' -
            Polynomial.aeval i (kolbergPolyQOver y' (m + 1)) := by
          ext i; simp [Φ, G, Polynomial.aeval_def]
        rw [hΦ_eq, hdΦ.deriv]; simp [G, Polynomial.aeval_def]
      rw [hΦ_deriv]; dsimp only [Φ]
      calc w * (-y' * Complex.exp (-y' * w) * G w + Complex.exp (-y' * w) * deriv G w -
            (kolbergPolyQOver y' (m + 1)).derivative.eval w) +
          y' * (Complex.exp (-y' * w) * G w - (kolbergPolyQOver y' (m + 1)).eval w)
          = Complex.exp (-y' * w) * (w * deriv G w + y' * (1 - w) * G w) -
              (w * (kolbergPolyQOver y' (m + 1)).derivative.eval w +
                y' * (kolbergPolyQOver y' (m + 1)).eval w) := by ring
        _ = (Complex.exp (-y' * w) * Complex.exp (y' * w)) *
              ((1 - w) * (kolbergPolyQOver y' m).eval w) -
              (1 - w) * (kolbergPolyQOver y' m).eval w := by rw [h5', hP_ode]; ring
        _ = 0 := by rw [hemul, one_mul, sub_self]
    have hΦ0 : ∀ n : ℕ, iteratedDeriv n Φ 0 = 0 := fun n ↦ by
      have hev0 : (fun w : ℂ ↦ w * deriv Φ w + y' * Φ w) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) :=
        Filter.eventually_of_mem (isOpen_treeDomain.mem_nhds zero_mem_treeDomain) hΦ_ode
      have h0 : iteratedDeriv n (fun w : ℂ ↦ w * deriv Φ w + y' * Φ w) 0 = 0 := by
        rw [hev0.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero]
      have hΦ_at := hΦ_an 0 zero_mem_treeDomain
      rw [iteratedDeriv_fun_add (contDiffAt_fun_id.mul hΦ_at.deriv.contDiffAt)
          (contDiffAt_const.mul hΦ_at.contDiffAt),
        iteratedDeriv_id_mul_deriv_zero hΦ_at n, iteratedDeriv_const_mul_field y' Φ,
        ← add_mul, add_comm] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by simpa [add_comm] using hy' n)
    have hev_zero : Φ =ᶠ[𝓝 0] 0 := by
      obtain ⟨r, hr⟩ := (hΦ_an 0 zero_mem_treeDomain).hasFPowerSeriesAt
      filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with w hw
      have hsum := hr.hasSum hw
      rw [zero_add] at hsum
      rw [← hsum.tsum_eq]
      simp [hΦ0]
    have hΦt := sub_eq_zero.mp (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hΦ_an isPreconnected_treeDomain zero_mem_treeDomain hev_zero ht)
    have hcancel : Complex.exp (y' * t) * Complex.exp (-y' * t) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    change G t = Complex.exp (y' * t) * Polynomial.eval t (kolbergPolyQOver y' (m + 1))
    rw [← hΦt, ← mul_assoc, hcancel, one_mul]

/-- **Complex rational identity for $k = m + 1 \ge 1$**:
$T_{m+1}(t e^{-t}, y) = e^{yt} \sum_{j=0}^{m} Q_{m+1, j}(y) t^j$ for
$y \notin \{0, -1, \dots, -m\}$. -/
theorem kolbergTComplex_succ_nat_comp (m : ℕ) {y : ℂ} (hy : ∀ j : ℕ, j ≤ m → y + (j : ℂ) ≠ 0)
    {t : ℂ} (ht1 : ‖t‖ < 1) (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    kolbergTComplex ((m : ℤ) + 1) (t * Complex.exp (-t)) y =
      Complex.exp (y * t) *
        (kolbergPolyQ m).sum (fun j c ↦ RatFunc.eval (algebraMap ℚ ℂ) y c * t ^ j) := by
  rw [kolbergTComplex_succ_nat_comp_over m hy (mem_treeDomain_iff.mpr ⟨ht1, htx⟩),
    kolbergPolyQ_sum_eq_eval (algebraMap ℚ ℂ) m hy t]

/-- Two-variable rational function $R_k(t, y) \in \mathbb{Q}(y)(t)$ in Haddad's equation `(9)`. -/
noncomputable def kolbergRatFunc (k : ℤ) : RatFunc (RatFunc ℚ) :=
  if 1 ≤ k then
    algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (kolbergPolyQ (k - 1).toNat)
  else
    let m : ℕ := (-k).toNat
    algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ))
      (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) ((kolbergPolyP m).coeff j)) *
          (1 - Polynomial.X) ^ (m - j)) /
      algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) ((1 - Polynomial.X) ^ (2 * m + 1))

/-- Formula for `kolbergRatFunc k` when $k \ge 1$. -/
theorem kolbergRatFunc_of_pos {k : ℤ} (hk : 1 ≤ k) :
    kolbergRatFunc k =
      algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (kolbergPolyQ (k - 1).toNat) := by
  simp [kolbergRatFunc, hk]

/-- Formula for `kolbergRatFunc (-m)` when $k = -m \le 0$. -/
theorem kolbergRatFunc_neg_nat (m : ℕ) :
    kolbergRatFunc (-(m : ℤ)) =
      (1 - (RatFunc.X : RatFunc (RatFunc ℚ))) ^ (-((m : ℤ) + 1)) *
        (kolbergPolyP m).eval₂ (RatFunc.C.comp (algebraMap ℚ[X] (RatFunc ℚ)))
          (1 - (RatFunc.X : RatFunc (RatFunc ℚ)))⁻¹ := by
  have hk : ¬ (1 : ℤ) ≤ -(m : ℤ) := by omega
  have h1X := one_sub_ratFuncX_ne_zero (RatFunc ℚ)
  simp only [kolbergRatFunc, ite_eq_right hk, neg_neg, Int.toNat_natCast, map_sum, map_mul,
    map_pow, map_sub, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [Polynomial.eval₂_eq_sum_range' _ (n := m + 1)
      (by rw [natDegree_kolbergPolyP]; exact Nat.lt_succ_self m),
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : (1 - (RatFunc.X : RatFunc (RatFunc ℚ))) ^ (m - j) /
      (1 - (RatFunc.X : RatFunc (RatFunc ℚ))) ^ (2 * m + 1) =
      (1 - (RatFunc.X : RatFunc (RatFunc ℚ))) ^ (-((m : ℤ) + 1)) *
        ((1 - (RatFunc.X : RatFunc (RatFunc ℚ)))⁻¹) ^ j := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ h1X, inv_pow, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ h1X]; congr 1; omega
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [mul_div_assoc, hexp]; ring

/-- Specialized rational function $R_k(t, r) \in \mathbb{Q}(t)$ at a rational parameter $r$. -/
noncomputable def kolbergRatFuncAt (k : ℤ) (r : ℚ) : RatFunc ℚ :=
  if 1 ≤ k then
    algebraMap ℚ[X] (RatFunc ℚ) (kolbergPolyQOver r (k - 1).toNat)
  else
    let m : ℕ := (-k).toNat
    algebraMap ℚ[X] (RatFunc ℚ)
      (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (((kolbergPolyP m).coeff j).eval r) * (1 - Polynomial.X) ^ (m - j)) /
      algebraMap ℚ[X] (RatFunc ℚ) ((1 - Polynomial.X) ^ (2 * m + 1))

/-- Evaluation of `kolbergRatFuncAt (-m) r` at any $t \ne 1$ in a field $K$ via `f : ℚ →+* K`. -/
theorem eval_kolbergRatFuncAt_neg_nat {K : Type} [Field K] (f : ℚ →+* K) (m : ℕ) (r : ℚ) {t : K}
    (ht : 1 - t ≠ 0) :
    RatFunc.eval f t (kolbergRatFuncAt (-(m : ℤ)) r) =
      (1 - t) ^ (-((m : ℤ) + 1)) *
        Polynomial.eval₂ ((Polynomial.evalRingHom (f r)).comp (Polynomial.mapRingHom f))
          (1 - t)⁻¹ (kolbergPolyP m) := by
  have hk : ¬ (1 : ℤ) ≤ -(m : ℤ) := by omega
  simp only [kolbergRatFuncAt, ite_eq_right hk, neg_neg, Int.toNat_natCast]
  rw [ratFunc_eval_div_algebraMap f _ _ (by
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
      exact pow_ne_zero _ ht),
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_eq_sum_range' _ (n := m + 1)
      (by rw [natDegree_kolbergPolyP]; exact Nat.lt_succ_self m),
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply,
    Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, Polynomial.eval_map]
  have hcoeff : f (((kolbergPolyP m).coeff j).eval r) =
      ((kolbergPolyP m).coeff j).eval₂ f (f r) := by
    rw [← Polynomial.eval₂_id (p := (kolbergPolyP m).coeff j), Polynomial.hom_eval₂,
      RingHom.comp_id]
  have hexp : (1 - t) ^ (m - j) / (1 - t) ^ (2 * m + 1) =
      (1 - t) ^ (-((m : ℤ) + 1)) * ((1 - t)⁻¹) ^ j := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ht, inv_pow, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ ht]; congr 1; omega
  rw [hcoeff, mul_div_assoc, hexp]; ring

/-- Evaluation of `kolbergRatFuncAt (m + 1) r` at any $t \in K$ via `f : ℚ →+* K`. -/
theorem eval_kolbergRatFuncAt_succ_nat {K : Type} [Field K] (f : ℚ →+* K) (m : ℕ) {r : ℚ}
    (hr : ∀ j : ℕ, j ≤ m → r + (j : ℚ) ≠ 0) (t : K) :
    RatFunc.eval f t (kolbergRatFuncAt ((m : ℤ) + 1) r) =
      (kolbergPolyQ m).sum (fun j c ↦ RatFunc.eval f (f r) c * t ^ j) := by
  have hk : (1 : ℤ) ≤ (m : ℤ) + 1 := by omega
  have htoNat : (((m : ℤ) + 1) - 1).toNat = m := by omega
  simp only [kolbergRatFuncAt, ite_eq_left hk, htoNat, RatFunc.eval_algebraMap,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hfr : ∀ j : ℕ, j ≤ m → f r + (j : K) ≠ 0 := fun j hj ↦ by
    simpa only [map_add, map_natCast] using (map_ne_zero f).mpr (hr j hj)
  rw [← Polynomial.eval_map, map_kolbergPolyQOver, kolbergPolyQ_sum_eq_eval f m hfr t]

/-- Explicit value $R_1(t, r) = r^{-1}$. -/
theorem kolbergRatFuncAt_one (r : ℚ) : kolbergRatFuncAt 1 r = RatFunc.C r⁻¹ := by
  simp [kolbergRatFuncAt, kolbergPolyQOver, RatFunc.algebraMap_C]

/-- Explicit value $R_0(t, r) = (1 - t)^{-1}$. -/
theorem kolbergRatFuncAt_zero (r : ℚ) : kolbergRatFuncAt 0 r = (1 - RatFunc.X)⁻¹ := by
  simp [kolbergRatFuncAt, RatFunc.algebraMap_X]

/-- Explicit value $R_{-1}(t, r) = (1 - t)^{-2} (r - 1 + (1 - t)^{-1})$. -/
theorem kolbergRatFuncAt_neg_one (r : ℚ) :
    kolbergRatFuncAt (-1) r =
      (1 - RatFunc.X) ^ (-2 : ℤ) * (RatFunc.C (r - 1) + (1 - RatFunc.X)⁻¹) := by
  have h1X := one_sub_ratFuncX_ne_zero ℚ
  have hP1 : kolbergPolyP 1 = Polynomial.X + Polynomial.C (Polynomial.X - 1) := by
    simp [kolbergPolyP]
  have hc0 : (kolbergPolyP 1).coeff 0 = Polynomial.X - 1 := by simp [hP1]
  have hc1 : (kolbergPolyP 1).coeff 1 = 1 := by
    rw [hP1, Polynomial.coeff_add, Polynomial.coeff_X_one,
      Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero]
  simp only [kolbergRatFuncAt, ite_eq_right (by omega : ¬ (1 : ℤ) ≤ -1), neg_neg, Int.toNat_one,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc0, hc1,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, map_add, map_mul, map_pow,
    map_sub, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X, Nat.sub_zero, pow_one,
    Nat.sub_self, pow_zero, mul_one]
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
  field_simp [h1X]; ring

/-- Non-vanishing of `kolbergRatFuncAt k r` away from poles. -/
theorem kolbergRatFuncAt_ne_zero (k : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ)) :
    kolbergRatFuncAt k r ≠ 0 := by
  by_cases hk : 1 ≤ k
  · simp only [kolbergRatFuncAt, ite_eq_left hk]
    refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
    have hc := (kolbergPolyQOver_natDegree_and_coeff (k - 1).toNat
      (rat_add_nat_ne_zero_of_poles hr0 hr_poles)).2
    rw [h0, Polynomial.coeff_zero] at hc; exact hc rfl
  · simp only [kolbergRatFuncAt, ite_eq_right hk]
    set m : ℕ := (-k).toNat
    refine div_ne_zero (RatFunc.algebraMap_ne_zero fun h0 ↦ ?_)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero _ fun h0 ↦ by
        have := congrArg (Polynomial.eval 0) h0; simp at this))
    have hev1 := congrArg (Polynomial.eval 1) h0
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_self, Polynomial.eval_zero] at hev1
    rw [Finset.sum_eq_single m] at hev1
    · obtain ⟨_, c, hc_pos, hcm⟩ := kolbergPolyP_natDegree_and_coeff m
      simp [hcm, hc_pos.ne'] at hev1
    · intro j hj hjm
      have hmj : m - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [hmj]
    · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- **Key complex equation `(9)` for Kolberg's theorem**: for $k \in \mathbb{Z}$, rational
$r \ne 0$ avoiding $\{-1, \dots, -(k - 1)\}$, and $t \in \mathbb{C}$ with $\|t\| < 1$,
$\|t e^{-t}\| < e^{-1}$, $T_k(t e^{-t}, r) = e^{rt} R_k(t, r)$. -/
theorem kolbergTComplex_comp_eq_exp_mul_evalRatFunc (k : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ))
    {t : ℂ} (ht1 : ‖t‖ < 1) (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    kolbergTComplex k (t * Complex.exp (-t)) (r : ℂ) =
      Complex.exp ((r : ℂ) * t) * RatFunc.eval (algebraMap ℚ ℂ) t (kolbergRatFuncAt k r) := by
  by_cases hk : 1 ≤ k
  · set m : ℕ := (k - 1).toNat
    have hr : ∀ j : ℕ, j ≤ m → r + (j : ℚ) ≠ 0 := rat_add_nat_ne_zero_of_poles hr0 hr_poles
    have hrC : ∀ j : ℕ, j ≤ m → (r : ℂ) + (j : ℂ) ≠ 0 := fun j hj ↦ by
      simpa using (algebraMap ℚ ℂ).injective.ne (hr j hj)
    rw [show k = (m : ℤ) + 1 by omega, kolbergTComplex_succ_nat_comp m hrC ht1 htx,
      eval_kolbergRatFuncAt_succ_nat (algebraMap ℚ ℂ) m hr t]; rfl
  · set m : ℕ := (-k).toNat
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at ht1; exact lt_irrefl _ ht1
    rw [show k = -(m : ℤ) by omega, kolbergTComplex_neg_nat_comp m (r : ℂ) ht1 htx,
      eval_kolbergRatFuncAt_neg_nat (algebraMap ℚ ℂ) m r h1t, mul_assoc]
    congr 2
    rw [show (Polynomial.evalRingHom (algebraMap ℚ ℂ r)).comp
        (Polynomial.mapRingHom (algebraMap ℚ ℂ)) = (Polynomial.aeval (r : ℂ)).toRingHom by
      ext <;> simp]

/-- **Real equation `(9)` for $k = -m \le 0$**: for $t \in (0, 1)$ and $y \in \mathbb{R}$,
$F_{-m}(t, y) = t^y (1 - t)^{-(m+1)} P_m((1 - t)^{-1}, y)$. -/
theorem kolbergF_neg_nat (m : ℕ) (y : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    kolbergF (-(m : ℤ)) t y =
      t ^ y * (1 - t) ^ (-((m : ℤ) + 1)) *
        Polynomial.eval₂ (Polynomial.aeval y).toRingHom (1 - t)⁻¹ (kolbergPolyP m) := by
  obtain ⟨ht1C, htx⟩ := mem_treeDomain_iff.mp (ofReal_mem_treeDomain ht0.le ht1)
  have hC := kolbergTComplex_neg_nat_comp m (y : ℂ) ht1C htx
  have hev :
      ((Polynomial.eval₂ (Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom (1 - t)⁻¹
          (kolbergPolyP m) : ℝ) : ℂ) =
        Polynomial.eval₂ (Polynomial.aeval (y : ℂ)).toRingHom (1 - (t : ℂ))⁻¹
          (kolbergPolyP m) := by
    rw [← Complex.coe_algebraMap, Polynomial.hom_eval₂]
    have hc : (algebraMap ℝ ℂ).comp (Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom =
        (Polynomial.aeval (y : ℂ)).toRingHom := by ext <;> simp
    rw [hc]; simp
  simpa [mul_assoc] using kolbergF_eq_of_kolbergTComplex
    (c := (1 - t) ^ (-((m : ℤ) + 1)) *
      Polynomial.eval₂ (Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom (1 - t)⁻¹
        (kolbergPolyP m)) ht0 (by rw [hC, mul_assoc, ← hev]; push_cast; rfl)

/-- **Real equation `(9)` for $k = m + 1 \ge 1$**: for $t \in (0, 1)$ and
$y \in \mathbb{R} \setminus \{0, -1, \dots, -m\}$, $F_{m+1}(t, y) = t^y Q_{m+1}(t, y)$. -/
theorem kolbergF_succ_nat (m : ℕ) {y : ℝ} (hy : ∀ j : ℕ, j ≤ m → y + (j : ℝ) ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    kolbergF ((m : ℤ) + 1) t y =
      t ^ y * (kolbergPolyQ m).sum (fun j c ↦ RatFunc.eval (algebraMap ℚ ℝ) y c * t ^ j) := by
  have hyC : ∀ j : ℕ, j ≤ m → (y : ℂ) + (j : ℂ) ≠ 0 := fun j hj h0 ↦
    hy j hj (Complex.ofReal_injective (by simpa using h0))
  obtain ⟨ht1C, htx⟩ := mem_treeDomain_iff.mp (ofReal_mem_treeDomain ht0.le ht1)
  have hC := kolbergTComplex_succ_nat_comp m hyC ht1C htx
  refine kolbergF_eq_of_kolbergTComplex ht0 ?_
  rw [hC, kolbergPolyQ_sum_eq_eval (algebraMap ℚ ℝ) m hy t,
    kolbergPolyQ_sum_eq_eval (algebraMap ℚ ℂ) m hyC (t : ℂ),
    show (y : ℂ) = Complex.ofRealHom y from rfl, ← map_kolbergPolyQOver Complex.ofRealHom y m,
    Polynomial.eval_map, ← Complex.ofRealHom_eq_coe (Polynomial.eval t (kolbergPolyQOver y m)),
    ← Polynomial.eval₂_id (p := kolbergPolyQOver y m), Polynomial.hom_eval₂, RingHom.comp_id,
    Complex.ofRealHom_eq_coe]
  rfl

/-- **Real equation `(9)` with `kolbergRatFuncAt`**: for $r \in \mathbb{Q} \setminus \{0\}$
avoiding $\{-1, \dots, -(k - 1)\}$ and $t \in (0, 1)$, $F_k(t, r) = t^r R_k(t, r)$. -/
theorem kolbergF_eq_rpow_mul_evalRatFunc (k : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ)) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    kolbergF k t (r : ℝ) =
      t ^ (r : ℝ) * RatFunc.eval (algebraMap ℚ ℝ) t (kolbergRatFuncAt k r) := by
  by_cases hk : 1 ≤ k
  · set m : ℕ := (k - 1).toNat
    have hr : ∀ j : ℕ, j ≤ m → r + (j : ℚ) ≠ 0 := rat_add_nat_ne_zero_of_poles hr0 hr_poles
    have hrR : ∀ j : ℕ, j ≤ m → (r : ℝ) + (j : ℝ) ≠ 0 := fun j hj ↦ by
      simpa using (algebraMap ℚ ℝ).injective.ne (hr j hj)
    rw [show k = (m : ℤ) + 1 by omega, kolbergF_succ_nat m hrR ht0 ht1,
      eval_kolbergRatFuncAt_succ_nat (algebraMap ℚ ℝ) m hr t]; rfl
  · set m : ℕ := (-k).toNat
    rw [show k = -(m : ℤ) by omega, kolbergF_neg_nat m (r : ℝ) ht0 ht1,
      eval_kolbergRatFuncAt_neg_nat (algebraMap ℚ ℝ) m r (sub_ne_zero.mpr ht1.ne'), mul_assoc]
    congr 2
    rw [show (Polynomial.evalRingHom (algebraMap ℚ ℝ r)).comp
        (Polynomial.mapRingHom (algebraMap ℚ ℝ)) = (Polynomial.aeval (r : ℝ)).toRingHom by
      ext <;> simp]

/-- Explicit formula $F_0(t, y) = \frac{t^y}{1 - t}$ for $t \in (0, 1)$. -/
theorem kolbergF_zero (y : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    kolbergF 0 t y = t ^ y / (1 - t) := by
  simpa [div_eq_mul_inv] using kolbergF_neg_nat 0 y ht0 ht1

/-- Explicit formula $F_{-1}(t, y) = \frac{t^y}{(1 - t)^2} (y - 1 + \frac{1}{1 - t})$ for
$t \in (0, 1)$. -/
theorem kolbergF_neg_one (y : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    kolbergF (-1) t y = (t ^ y / (1 - t) ^ 2) * (y - 1 + 1 / (1 - t)) := by
  have h := kolbergF_neg_nat 1 y ht0 ht1
  have hP1 : kolbergPolyP 1 = Polynomial.X + Polynomial.C (Polynomial.X - 1) := by
    simp [kolbergPolyP]
  rw [hP1, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  simp only [Nat.cast_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    Polynomial.aeval_X, map_one] at h
  rw [h, show -((1 : ℤ) + 1) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]; ring

private lemma kolbergPolyQOver_one (y : ℝ) :
    kolbergPolyQOver y 1 =
      Polynomial.C (y⁻¹ / y) + Polynomial.C (-y⁻¹ / (y + 1)) * Polynomial.X := by
  ext j
  rw [coeff_kolbergPolyQOver_succ, kolbergPolyQOver, sub_mul, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  rcases j with _ | _ | j
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]
  · simp

/-- Explicit formula $F_2(t, y) = \frac{t^y}{y} (\frac{1}{y} - \frac{t}{y + 1})$ for
$t \in (0, 1)$ and $y \ne 0, -1$. -/
theorem kolbergF_two {y t : ℝ} (hy0 : y ≠ 0) (hy1 : y ≠ -1) (ht0 : 0 < t) (ht1 : t < 1) :
    kolbergF 2 t y = (t ^ y / y) * (1 / y - t / (y + 1)) := by
  have hy1' : y + 1 ≠ 0 := fun h ↦ hy1 (by linarith)
  have hy : ∀ j : ℕ, j ≤ 1 → y + (j : ℝ) ≠ 0 := fun j hj ↦ by
    match j with | 0 => simpa using hy0 | 1 => simpa using hy1'
  have h := kolbergF_succ_nat 1 hy ht0 ht1
  rw [kolbergPolyQ_sum_eq_eval (algebraMap ℚ ℝ) 1 hy t] at h
  rw [show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 from rfl, h, kolbergPolyQOver_one]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hy0, hy1']; ring

private lemma kolbergPolyQOver_two (y : ℝ) :
    kolbergPolyQOver y 2 =
      Polynomial.C ((y⁻¹ / y) / y) +
        Polynomial.C ((-y⁻¹ / (y + 1) - y⁻¹ / y) / (y + 1)) * Polynomial.X +
        Polynomial.C (-(-y⁻¹ / (y + 1)) / (y + 2)) * Polynomial.X ^ 2 := by
  let a : ℝ := y⁻¹ / y
  let b : ℝ := -y⁻¹ / (y + 1)
  have hp : (1 - Polynomial.X) * kolbergPolyQOver y 1 =
      Polynomial.C a + Polynomial.C (b - a) * Polynomial.X - Polynomial.C b * Polynomial.X ^ 2 := by
    rw [kolbergPolyQOver_one]; simp only [a, b, map_sub]; ring
  ext j
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [coeff_kolbergPolyQOver_succ, hp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  match j with
  | 0 => simp [a]
  | 1 => simp [a, b]
  | 2 => simp [b]
  | j + 3 =>
    have hlt : ¬ j + 3 < 1 + 2 := by omega
    have h0 : j + 3 ≠ 0 := by omega
    have h1 : j + 3 ≠ 1 := by omega
    have h2 : j + 3 ≠ 2 := by omega
    simp only [hlt, h0, h1, h2, ↓reduceIte, add_zero]

/-- Explicit formula
$F_3(t, y) = \frac{t^y}{y}(\frac{1}{y^2} - (\frac{1}{y} + \frac{1}{y + 1})\frac{t}{y + 1} +
\frac{t^2}{(y + 1)(y + 2)})$ for $t \in (0, 1)$ and $y \ne 0, -1, -2$. -/
theorem kolbergF_three {y t : ℝ} (hy0 : y ≠ 0) (hy1 : y ≠ -1) (hy2 : y ≠ -2)
    (ht0 : 0 < t) (ht1 : t < 1) :
    kolbergF 3 t y =
      (t ^ y / y) * (1 / y ^ 2 - (1 / y + 1 / (y + 1)) * (t / (y + 1)) +
        t ^ 2 / ((y + 1) * (y + 2))) := by
  have hy1' : y + 1 ≠ 0 := fun h ↦ hy1 (by linarith)
  have hy2' : y + 2 ≠ 0 := fun h ↦ hy2 (by linarith)
  have hy : ∀ j : ℕ, j ≤ 2 → y + (j : ℝ) ≠ 0 := fun j hj ↦ by
    match j with
    | 0 => simpa using hy0 | 1 => simpa using hy1' | 2 => simpa using hy2'
  have h := kolbergF_succ_nat 2 hy ht0 ht1
  rw [kolbergPolyQ_sum_eq_eval (algebraMap ℚ ℝ) 2 hy t] at h
  rw [show (3 : ℤ) = ((2 : ℕ) : ℤ) + 1 from rfl, h, kolbergPolyQOver_two]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  field_simp [hy0, hy1', hy2']
  ring

/-- **Serial quatuor certificate for Kolberg's quatuor**: for every $y \in \mathbb{R} \setminus
\mathbb{Z}_{\le 0}$ and every $\eta \in (0, 1)$, Kolberg's four-tuple is a serial quatuor on
$[0, e^{-1})$ and $[0, \eta)$ with $u_{k,n} = (y + n)^{n-k}$ and
$v_k = \mathrm{assocForwardCoeff}(u_k)$. -/
theorem isSerialQuatuorWith_kolberg {y η : ℝ} (hy : ∀ n : ℕ, y + (n : ℝ) ≠ 0)
    (hη0 : 0 < η) (hη1 : η < 1) :
    Real.IsSerialQuatuorWith y (Real.exp 1)⁻¹ η
      (fun k t ↦ kolbergF k t y) (fun k t ↦ kolbergG k t y)
      (fun k x ↦ kolbergT k x y) (fun k x ↦ kolbergK k x y)
      (fun k n ↦ (y + (n : ℝ)) ^ ((n : ℤ) - k))
      (fun k ↦ PowerSeries.assocForwardCoeff (fun n ↦ (y + (n : ℝ)) ^ ((n : ℤ) - k))) := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  have hyC : ∀ n : ℕ, (y : ℂ) + (n : ℂ) ≠ 0 := fun n h0 ↦
    hy n (Complex.ofReal_injective (by simpa using h0))
  have hquat : Real.IsQuatuorOn y (Real.exp 1)⁻¹ η
      (fun k t ↦ kolbergF k t y) (fun k t ↦ kolbergG k t y)
      (fun k x ↦ kolbergT k x y) (fun k x ↦ kolbergK k x y) := by
    refine Real.IsQuatuorOn.of_derivWithin_H (inv_pos.mpr (Real.exp_pos 1)) hη0 hη1
      (fun t ht ↦ Real.mul_exp_neg_lt_exp_neg_one ht.1 (ht.2.trans hη1))
      (fun k x hx ↦ (hasDerivAt_kolbergT_real k
        (by rw [abs_of_nonneg hx.1]; exact hx.2)).differentiableAt.differentiableWithinAt)
      (fun _ _ _ ↦ kolbergK_def _ _ _) (fun h0 ↦ False.elim (hy0 h0))
      (fun _ _ _ ↦ kolbergG_def _ _ _) (fun _ _ _ ↦ kolbergF_def _ _ _)
      (fun h0 ↦ False.elim (hy0 h0)) fun k x hx ↦ ?_
    have habs : |x| < (Real.exp 1)⁻¹ := by rw [abs_of_nonneg hx.1]; exact hx.2
    rw [(hasDerivAt_kolbergT_real (k + 1) habs).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico 0 (Real.exp 1)⁻¹ x hx),
      ← (hasDerivAt_kolbergT_real (k + 1) habs).deriv]
    exact mul_deriv_kolbergT_succ_add k habs (fun n _ ↦ hy n)
  rw [Real.IsSerialQuatuorWith_def]
  refine ⟨hquat,
    fun k x hx ↦ by
      rw [kolbergT_def]
      exact (summable_kolbergTerm k y (by rw [abs_of_nonneg hx.1]; exact hx.2)).hasSum,
    fun k t ht ↦ ?_⟩
  let g : ℂ → ℂ := fun z ↦
    if 1 ≤ k then Complex.exp ((y : ℂ) * z) * (kolbergPolyQOver (y : ℂ) (k - 1).toNat).eval z
    else let m : ℕ := (-k).toNat
      Complex.exp ((y : ℂ) * z) * (1 - z) ^ (-((m : ℤ) + 1)) *
        Polynomial.eval₂ (Polynomial.aeval (y : ℂ)).toRingHom (1 - z)⁻¹ (kolbergPolyP m)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    by_cases hk : 1 ≤ k
    · simp only [g, ite_eq_left hk]
      exact ((Complex.differentiable_exp.comp
        ((differentiable_const _).mul differentiable_id)).mul
        (kolbergPolyQOver (y : ℂ) (k - 1).toNat).differentiable_aeval).differentiableOn
    · simp only [g, ite_eq_right hk]
      set m : ℕ := (-k).toNat
      have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        rw [← sub_eq_zero.mp h0, norm_one] at hz; exact lt_irrefl _ hz
      have hP : DifferentiableOn ℂ (fun z : ℂ ↦
          Polynomial.eval₂ (Polynomial.aeval (y : ℂ)).toRingHom (1 - z)⁻¹ (kolbergPolyP m))
          (Metric.ball 0 1) := by
        simp_rw [← Polynomial.eval_map]
        exact ((kolbergPolyP m).map (Polynomial.aeval (y : ℂ)).toRingHom).differentiable_aeval
          |>.comp_differentiableOn (((differentiableOn_const 1).sub differentiableOn_id).inv h1z)
      exact ((Complex.differentiable_exp.comp
        ((differentiable_const _).mul differentiable_id)).differentiableOn.mul
        (((differentiableOn_const 1).sub differentiableOn_id).zpow (Or.inl h1z))).mul hP
  have hg_eq_T : ∀ z ∈ treeDomain, g z = kolbergTComplex k (z * Complex.exp (-z)) (y : ℂ) := by
    intro z hz; by_cases hk : 1 ≤ k
    · simp only [g, ite_eq_left hk]; conv_rhs => rw [show k = (((k - 1).toNat : ℤ) + 1) by omega]
      exact (kolbergTComplex_succ_nat_comp_over (k - 1).toNat (fun j _ ↦ hyC j) hz).symm
    · simp only [g, ite_eq_right hk]; conv_rhs => rw [show k = -((-k).toNat : ℤ) by omega]
      exact (kolbergTComplex_neg_nat_comp_aux (-k).toNat (y : ℂ) hz).symm
  let uR : ℕ → ℝ := fun n ↦ (y + (n : ℝ)) ^ ((n : ℤ) - k)
  let uC : ℕ → ℂ := fun n ↦ ((uR n : ℝ) : ℂ)
  have huC_eq : ∀ n : ℕ, uC n = ((y : ℂ) + (n : ℂ)) ^ ((n : ℤ) - k) := fun n ↦ by
    simp only [uC, uR]; push_cast; rfl
  let p := FormalMultilinearSeries.ofScalars ℂ
    (fun n : ℕ ↦ PowerSeries.assocForwardCoeff uC n / (n.factorial : ℂ))
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖z‖ * Real.exp ‖z‖) 0 := by fun_prop
  have hlt0 : (fun z : ℂ ↦ ‖z‖ * Real.exp ‖z‖) 0 < (Real.exp 1)⁻¹ := by simp [Real.exp_pos]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hcont.eventually (gt_mem_nhds hlt0)).and
      (isOpen_treeDomain.mem_nhds zero_mem_treeDomain))
  have hfw_at : ∀ z : ℂ, ‖z‖ < δ →
      HasSum (fun n : ℕ ↦ PowerSeries.assocForwardCoeff uC n * z ^ n / (n.factorial : ℂ))
        (g z) := fun z hz ↦ by
    obtain ⟨hb, hd⟩ := hδ (by simpa [dist_zero_right] using hz)
    have hsu := (summable_norm_kolbergTerm_complex k (y : ℂ)
      (mul_nonneg (norm_nonneg z) (Real.exp_pos _).le) hb).congr fun n ↦ by rw [← huC_eq]
    have hfw := (Complex.hasSum_assocForwardCoeff_of_summable_mul_exp hsu).2
    rwa [show (∑' n : ℕ, uC n * (z * Complex.exp (-z)) ^ n / (n.factorial : ℂ)) = g z by
      rw [hg_eq_T z hd, kolbergTComplex_def]; exact tsum_congr fun n ↦ by rw [huC_eq]] at hfw
  let δ_nn : NNReal := ⟨δ / 2, by linarith⟩
  have hδ_nn_coe : (δ_nn : ℝ) = δ / 2 := rfl
  have hp_rad : (δ_nn : ENNReal) ≤ p.radius := by
    have ht0 := (hfw_at (δ_nn : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, hδ_nn_coe, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos)).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht0
    refine p.le_radius_of_tendsto (l := 0) (ht0.congr fun n ↦ ?_)
    simp only [p, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg δ_nn.coe_nonneg, Complex.norm_natCast]
    ring
  have hp_ball : HasFPowerSeriesOnBall g p 0 (δ_nn : ENNReal) :=
    ⟨hp_rad, ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (half_pos hδ_pos)), fun {z} hz ↦ by
      have hz_lt : ‖z‖ < δ := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hz
        exact (NNReal.coe_lt_coe.mpr hz).trans (half_lt_self hδ_pos)
      simpa only [zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        div_mul_eq_mul_div] using hfw_at z hz_lt⟩
  let R_nn : NNReal := ⟨η, hη0.le⟩
  have hR_nn_coe : (R_nn : ℝ) = η := rfl
  have hps := DifferentiableOn.hasFPowerSeriesOnBall
    (hg_diff.mono (Metric.closedBall_subset_ball (show (R_nn : ℝ) < 1 from hη1)))
    (NNReal.coe_pos.mp hη0)
  rw [hps.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_ball.hasFPowerSeriesAt] at hps
  have hhasC := hps.hasSum (y := (t : ℂ)) (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
    change ‖(t : ℂ)‖ < (R_nn : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hR_nn_coe]
    exact ht.2)
  have hgt : g (t : ℂ) = (kolbergG k t y : ℂ) := by
    rw [hg_eq_T (t : ℂ) (ofReal_mem_treeDomain ht.1 (ht.2.trans hη1)),
      kolbergG_def, ← kolbergTComplex_ofReal]
    simp [Complex.ofReal_exp]
  rw [zero_add, hgt] at hhasC
  have hhasC' : HasSum (fun n : ℕ ↦
      ((PowerSeries.assocForwardCoeff uR n * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ))
      (kolbergG k t y : ℂ) := hhasC.congr_fun fun n ↦ by
    have hmap : ((PowerSeries.assocForwardCoeff uR n : ℝ) : ℂ) =
        PowerSeries.assocForwardCoeff uC n := by
      simpa [Complex.ofRealHom_eq_coe, Function.comp_def] using
        PowerSeries.map_assocForwardCoeff Complex.ofRealHom uR n
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hmap]; ring
  exact Complex.hasSum_ofReal.mp hhasC'

/-- Existential serial quatuor certificate for Kolberg's quatuor at every
$y \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$. -/
theorem isSerialQuatuor_kolberg {y : ℝ} (hy : ∀ n : ℕ, y + (n : ℝ) ≠ 0) :
    Real.IsSerialQuatuor y
      (fun k t ↦ kolbergF k t y) (fun k t ↦ kolbergG k t y)
      (fun k x ↦ kolbergT k x y) (fun k x ↦ kolbergK k x y) :=
  Real.isSerialQuatuor_iff.mpr
    ⟨(Real.exp 1)⁻¹, 1 / 2, _, _, isSerialQuatuorWith_kolberg hy (by norm_num) (by norm_num)⟩

end RationalRepresentation

end Papers.arxiv_2103_13307
