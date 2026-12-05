module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Analysis of
   Bell based Euler polynomials and thier application", arXiv:2104.09129,
   https://arxiv.org/abs/2104.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import Mathlib.Combinatorics.Enumerative.Bell

import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bell-Based Euler Polynomials, Formal Generating Series, and Correlation Identities

This module formalizes the formal-algebraic foundations of Sections 2 and 3 of Nabiullah Khan and
Saddam Husain, *Analysis of Bell Based Euler polynomial and their Application* (`arXiv:2104.09129`),
over arbitrary commutative $\mathbb{Q}$-algebras $R$:

* Bivariate Bell polynomials $\mathcal{B}_n(x; y)$, Touchard/Bell polynomials
  $\mathcal{B}_n(y)$, and Bell numbers $\mathcal{B}_n$;
* Higher-order Euler polynomials $\mathcal{E}_n^{(\alpha)}(x)$ and numbers
  $\mathcal{E}_n^{(\alpha)}$ for arbitrary $\alpha \in R$;
* Stirling polynomials of the second kind $\mathcal{S}_2(n, k; x)$ (with the corrected
  generating factor $(e^t - 1)^k / k!$) and Stirling numbers $\mathcal{S}_2(n, k)$;
* Bell-based Euler polynomials ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y)$ and numbers
  ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}$, their formal exponential generating series,
  monicity/degree and translation properties, specializations at $x = 0$, $y = 0$, $\alpha = 1$,
  $\alpha = 0$, and the three correlation theorems.

## Main declarations

- `Papers.arxiv_2104_09129.bivariateBellPoly`, `Papers.arxiv_2104_09129.bivariateBell`,
  `Papers.arxiv_2104_09129.bivariateBell_egf`: bivariate Bell polynomials and their formal EGF
- `Papers.arxiv_2104_09129.eulerBaseSeries`,
  `Papers.arxiv_2104_09129.exp_add_one_mul_derivative_eulerBaseSeries`: formal generating series
  $(2 / (e^t + 1))^\alpha$ and its formal ODE
- `Papers.arxiv_2104_09129.higherOrderEulerNumber`,
  `Papers.arxiv_2104_09129.higherOrderEulerPoly`,
  `Papers.arxiv_2104_09129.higherOrderEuler`,
  `Papers.arxiv_2104_09129.higherOrderEuler_egf`: higher-order Euler polynomials and numbers
- `Papers.arxiv_2104_09129.stirlingSecondPoly`,
  `Papers.arxiv_2104_09129.stirlingSecondPolyEval`,
  `Papers.arxiv_2104_09129.stirlingSecondPolyEval_egf`: Stirling polynomials of the second kind
- `Papers.arxiv_2104_09129.bellBasedEulerSeries`,
  `Papers.arxiv_2104_09129.bellBasedEulerZero`,
  `Papers.arxiv_2104_09129.bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.bellBasedEuler`,
  `Papers.arxiv_2104_09129.bellBasedEulerNumber`,
  `Papers.arxiv_2104_09129.bellBasedEuler_egf`: Bell-based Euler polynomials and numbers
- `Papers.arxiv_2104_09129.bellBasedEuler_eq_sum_higherOrderEuler_touchard`,
  `Papers.arxiv_2104_09129.bellBasedEuler_eq_sum_higherOrderEulerNumber_bivariateBell`,
  `Papers.arxiv_2104_09129.bellBasedEuler_eq_sum_bellBasedEuler_zero`: correlation theorems

## Source correspondence

- `main.tex` (`\label{2.1}`–`\label{2.7}`,
  `\label{3.1}`–`\label{3.5}`)

## Formalization notes

- Eqs. (2.6)–(2.7) print $((e^t - 1) / k!)^k$ instead of $(e^t - 1)^k / k!$; `stirlingSecondPoly`
  and `stirlingSecondPolyEval_egf` use $(e^t - 1)^k / k!$.
- Eq. (3.5) omits the $\mathcal{B}$ subscript on the right-hand side (`\mathcal{E}_k^{(\alpha)}(y)`
  instead of `{}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(y)`); formalized in repaired form as
  `bellBasedEuler_eq_sum_bellBasedEuler_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09129

open Finset
open scoped Polynomial PowerSeries

section FormalPreliminaries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_mul_choose_rat (n k : ℕ) (hk : k ≤ n) :
    (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) =
      (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [hn0, hk0, hnk0]
  linarith

private lemma coeff_egf_mul_rescale_exp (a : ℕ → R) (x : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.egf a * PowerSeries.rescale x (PowerSeries.exp R)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ k ∈ range (n + 1), (n.choose k : R) * a k * x ^ (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_egf, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hrat := congrArg (algebraMap ℚ R) (inv_factorial_mul_choose_rat n k hle)
  simp only [← one_div, map_mul, map_natCast] at hrat
  linear_combination -a k * x ^ (n - k) * hrat

private lemma coeff_egf_mul_egf (a b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.egf a * PowerSeries.egf b) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ k ∈ range (n + 1), (n.choose k : R) * a k * b (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf]
  have hrat := congrArg (algebraMap ℚ R) (inv_factorial_mul_choose_rat n k hle)
  simp only [← one_div, map_mul, map_natCast] at hrat
  linear_combination -a k * b (n - k) * hrat

private lemma expGenSeries_const_eq (y : R) :
    PowerSeries.expGenSeries (fun _ ↦ y) =
      PowerSeries.C y * (PowerSeries.exp R - 1) := by
  ext n
  cases n with
  | zero => simp [PowerSeries.constantCoeff_exp]
  | succ n =>
    rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_exp, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), sub_zero, one_div, mul_comm]

private lemma completeBellSeries_const_eq_egf (y : R) :
    PowerSeries.completeBellSeries (fun _ : ℕ ↦ y) =
      PowerSeries.egf (fun k ↦ Combinatorics.touchardBellPoly k y) := by
  ext k
  rw [PowerSeries.coeff_completeBellSeries, PowerSeries.coeff_egf, one_div,
    Combinatorics.completeBellPoly_const_eq_touchardBellPoly]

private lemma egf_cancel_factorial (a : ℕ → R) (b : ℕ → R) (n : ℕ)
    (h : PowerSeries.egf a = PowerSeries.egf b) : a n = b n :=
  congrFun (PowerSeries.egf_injective h) n

end FormalPreliminaries

/-! ### Bivariate Bell polynomials and Bell numbers (Section 2) -/

section BivariateBellSemiring

variable {R : Type*} [CommSemiring R]

/-- The $n$-th bivariate Bell polynomial $\mathcal{B}_n(X; y) \in R[X]$ in the first variable
over a commutative semiring $R$. -/
noncomputable def bivariateBellPoly (n : ℕ) (y : R) : R[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : R) * Combinatorics.touchardBellPoly k y)

/-- Definitional expansion of `bivariateBellPoly`. -/
theorem bivariateBellPoly_def (n : ℕ) (y : R) :
    bivariateBellPoly n y =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : R) * Combinatorics.touchardBellPoly k y) :=
  rfl

/-- Evaluation of `bivariateBellPoly n y` at `x : R`. -/
noncomputable def bivariateBell (n : ℕ) (x y : R) : R :=
  (bivariateBellPoly n y).eval x

/-- Definitional formula for `bivariateBell`. -/
theorem bivariateBell_def (n : ℕ) (x y : R) :
    bivariateBell n x y = (bivariateBellPoly n y).eval x := rfl

/-- Explicit binomial sum for `bivariateBell n x y`:
$\mathcal{B}_n(x; y) = \sum_{k=0}^n \binom{n}{k} \mathcal{B}_k(y) x^{n-k}$. -/
@[grind =]
theorem bivariateBell_eq_sum (n : ℕ) (x y : R) :
    bivariateBell n x y =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * Combinatorics.touchardBellPoly k y * x ^ (n - k) := by
  rw [bivariateBell_def, bivariateBellPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- At `n = 0`, `bivariateBellPoly 0 y = 1`. -/
@[simp, grind =]
theorem bivariateBellPoly_zero (y : R) : bivariateBellPoly 0 y = 1 := by
  simp [bivariateBellPoly_def]

/-- At `n = 0`, `bivariateBell 0 x y = 1`. -/
@[simp, grind =]
theorem bivariateBell_zero (x y : R) : bivariateBell 0 x y = 1 := by
  simp [bivariateBell_eq_sum]

/-- Ring homomorphisms intertwine `bivariateBell`. -/
@[simp]
theorem map_bivariateBell {S : Type*} [CommSemiring S] (f : R →+* S) (n : ℕ)
    (x y : R) : f (bivariateBell n x y) = bivariateBell n (f x) (f y) := by
  simp [bivariateBell_eq_sum, map_sum, Combinatorics.map_touchardBellPoly]

/-- At `x = 0`, `bivariateBell n 0 y` reduces to the Touchard/classical Bell polynomial
$\mathcal{B}_n(y)$. -/
@[simp, grind =]
theorem bivariateBell_zero_left (n : ℕ) (y : R) :
    bivariateBell n 0 y = Combinatorics.touchardBellPoly n y := by
  rw [bivariateBell_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hz : ∑ k ∈ range n,
      (n.choose k : R) * Combinatorics.touchardBellPoly k y * (0 : R) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

end BivariateBellSemiring

section FormalAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- At `x = 0, y = 1`, `bivariateBell n 0 1` equals the combinatorial Bell number `Nat.bell n`. -/
@[grind =]
theorem bivariateBell_zero_one (n : ℕ) :
    bivariateBell n (0 : R) 1 = (Nat.bell n : R) := by
  rw [bivariateBell_zero_left]
  have hnat : ∀ m : ℕ, Combinatorics.touchardBellPoly m (1 : ℚ) = (Nat.bell m : ℚ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
          Combinatorics.completeBellPoly_succ_eq_sum_choose, Nat.bell_succ,
          show Finset.Iic m = Finset.range (m + 1) from by ext; simp,
          Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        have hmj : m - j < m + 1 := by omega
        rw [mul_one, Combinatorics.completeBellPoly_const_eq_touchardBellPoly, ih (m - j) hmj]
        push_cast; rfl
  have hq := congrArg (algebraMap ℚ R) (hnat n)
  rw [Combinatorics.map_touchardBellPoly, map_one, map_natCast] at hq
  exact hq

/-- Formal exponential generating series for bivariate Bell polynomials:
$\sum_{n \ge 0} \mathcal{B}_n(x; y) \frac{t^n}{n!} = e^{xt} \exp(y(e^t - 1))$. -/
theorem bivariateBell_egf (x y : R) :
    PowerSeries.rescale x (PowerSeries.exp R) *
        (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) =
      PowerSeries.egf (fun n ↦ bivariateBell n x y) := by
  rw [← expGenSeries_const_eq, PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
    completeBellSeries_const_eq_egf, mul_comm]
  ext n
  rw [coeff_egf_mul_rescale_exp, PowerSeries.coeff_egf, bivariateBell_eq_sum]

end FormalAlgebra

/-! ### Formal generating series for `(2 / (exp t + 1))^α` and higher-order Euler polynomials -/

section EulerBaseSeries

private lemma half_mul_two_eq_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    (2 : R⟦X⟧) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := R)) 2, ← map_mul,
    ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

private lemma constantCoeff_half_exp_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R - 1)) = 0 := by
  simp [PowerSeries.constantCoeff_exp]

private lemma hasSubst_half_exp_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.HasSubst
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R - 1)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_half_exp_sub_one R)

/-- Formal exponential generating series $\left(\frac{2}{e^t + 1}\right)^\alpha$ over a commutative
$\mathbb{Q}$-algebra $R$, defined as $(1 + \frac{1}{2}(e^t - 1))^{-\alpha}$. -/
noncomputable def eulerBaseSeries (R : Type*) [CommRing R] [Algebra ℚ R] (α : R) : R⟦X⟧ :=
  PowerSeries.oneAddPow (-α)
    (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R - 1))

/-- Definitional formula for `eulerBaseSeries`. -/
theorem eulerBaseSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (α : R) :
    eulerBaseSeries R α =
      PowerSeries.oneAddPow (-α)
        (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R - 1)) := rfl

/-- Constant term of `eulerBaseSeries R α` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_eulerBaseSeries (R : Type*) [CommRing R] [Algebra ℚ R] (α : R) :
    PowerSeries.constantCoeff (eulerBaseSeries R α) = 1 :=
  PowerSeries.constantCoeff_oneAddPow (-α) (constantCoeff_half_exp_sub_one R)

/-- Order-zero specialization `eulerBaseSeries R 0 = 1`. -/
@[simp, grind =]
theorem eulerBaseSeries_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    eulerBaseSeries R 0 = 1 := by
  rw [eulerBaseSeries_def, neg_zero, PowerSeries.oneAddPow_zero (hasSubst_half_exp_sub_one R)]

/-- Additivity in the order parameter:
`eulerBaseSeries R (α + β) = eulerBaseSeries R α * eulerBaseSeries R β`. -/
@[simp, grind =]
theorem eulerBaseSeries_add (R : Type*) [CommRing R] [Algebra ℚ R] (α β : R) :
    eulerBaseSeries R (α + β) = eulerBaseSeries R α * eulerBaseSeries R β := by
  rw [eulerBaseSeries_def, eulerBaseSeries_def, eulerBaseSeries_def, neg_add,
    PowerSeries.oneAddPow_add (-α) (-β) (hasSubst_half_exp_sub_one R)]

/-- Ring homomorphisms commute with `eulerBaseSeries`. -/
@[simp]
theorem map_eulerBaseSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (α : R) :
    PowerSeries.map f (eulerBaseSeries R α) = eulerBaseSeries S (f α) := by
  rw [eulerBaseSeries_def, eulerBaseSeries_def,
    PowerSeries.map_oneAddPow f (-α) (hasSubst_half_exp_sub_one R), map_neg, map_mul,
    PowerSeries.map_C, RingHom.map_rat_algebraMap, map_sub, PowerSeries.map_exp, map_one]

/-- At order `-1`, `eulerBaseSeries R (-1) = 1 / 2 * (exp R + 1)`. -/
@[simp]
theorem eulerBaseSeries_neg_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    eulerBaseSeries R (-1) =
      PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R + 1) := by
  rw [eulerBaseSeries_def, neg_neg, PowerSeries.oneAddPow_one (hasSubst_half_exp_sub_one R)]
  have hhalf := half_mul_two_eq_one R
  linear_combination -(1 : R⟦X⟧) * hhalf

/-- At order `1`, `eulerBaseSeries R 1 = PowerSeries.eulerPoly (0 : R)`. -/
@[simp]
theorem eulerBaseSeries_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    eulerBaseSeries R 1 = PowerSeries.eulerPoly (0 : R) := by
  have hu : IsUnit (PowerSeries.exp R + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
      one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)
  apply hu.mul_left_cancel
  have hprod : (PowerSeries.exp R + 1) * eulerBaseSeries R 1 = 2 := by
    have hmul : eulerBaseSeries R (-1) * eulerBaseSeries R 1 = 1 := by
      rw [← eulerBaseSeries_add, neg_add_cancel, eulerBaseSeries_zero]
    rw [eulerBaseSeries_neg_one] at hmul
    have htwo := congrArg (fun p : R⟦X⟧ ↦ (2 : R⟦X⟧) * p) hmul
    linear_combination htwo - (PowerSeries.exp R + 1) * eulerBaseSeries R 1 * half_mul_two_eq_one R
  exact hprod.trans (PowerSeries.exp_add_one_mul_eulerPoly_zero R).symm

/-- At nonnegative integer order `α : ℕ`, `eulerBaseSeries R α = (PowerSeries.eulerPoly 0) ^ α`. -/
@[simp]
theorem eulerBaseSeries_natCast (R : Type*) [CommRing R] [Algebra ℚ R] (α : ℕ) :
    eulerBaseSeries R (α : R) = PowerSeries.eulerPoly (0 : R) ^ α := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Nat.cast_add, Nat.cast_one, eulerBaseSeries_add, ih, eulerBaseSeries_one, pow_succ]

/-- Formal ODE satisfied by `eulerBaseSeries R α`:
`(exp R + 1) * d⁄dX (eulerBaseSeries R α) = -C α * exp R * eulerBaseSeries R α`. -/
theorem exp_add_one_mul_derivative_eulerBaseSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (α : R) :
    (PowerSeries.exp R + 1) * PowerSeries.derivative (R := R) (eulerBaseSeries R α) =
      -PowerSeries.C α * PowerSeries.exp R * eulerBaseSeries R α := by
  let u : R⟦X⟧ := PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R - 1)
  have hu : PowerSeries.HasSubst u := hasSubst_half_exp_sub_one R
  have hode := PowerSeries.derivative_oneAddPow (-α) hu
  have hdu : PowerSeries.derivative (R := R) u =
      PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.exp R := by
    dsimp [u]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero,
      add_zero, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
  have hhalf := half_mul_two_eq_one R
  have h1u : PowerSeries.exp R + 1 = 2 * (1 + u) := by
    dsimp [u]
    linear_combination -(PowerSeries.exp R - 1) * hhalf
  rw [eulerBaseSeries_def]
  change (PowerSeries.exp R + 1) * d⁄dX (PowerSeries.oneAddPow (-α) u) =
    -PowerSeries.C α * PowerSeries.exp R * PowerSeries.oneAddPow (-α) u
  have hmul2 := congrArg (fun p : R⟦X⟧ ↦ (2 : R⟦X⟧) * p) hode
  rw [hdu, map_neg] at hmul2
  calc
    (PowerSeries.exp R + 1) * d⁄dX (PowerSeries.oneAddPow (-α) u)
      = 2 * ((1 + u) * d⁄dX (PowerSeries.oneAddPow (-α) u)) := by rw [h1u, mul_assoc]
    _ = 2 * (-PowerSeries.C α * PowerSeries.oneAddPow (-α) u *
          (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.exp R)) := hmul2
    _ = (-PowerSeries.C α * PowerSeries.exp R * PowerSeries.oneAddPow (-α) u) *
          (2 * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ))) := by ring
    _ = -PowerSeries.C α * PowerSeries.exp R * PowerSeries.oneAddPow (-α) u := by
        rw [hhalf, mul_one]

/-- Uniqueness for the formal ODE satisfied by `eulerBaseSeries R α`. -/
theorem eq_zero_of_exp_add_one_mul_deriv_eq (R : Type*) [CommRing R] [Algebra ℚ R]
    {F : R⟦X⟧} (α : R)
    (hode : (PowerSeries.exp R + 1) * PowerSeries.derivative (R := R) F =
      -PowerSeries.C α * PowerSeries.exp R * F)
    (hc : PowerSeries.constantCoeff F = 0) : F = 0 := by
  have hu : IsUnit (PowerSeries.constantCoeff (PowerSeries.exp R + 1)) := by
    rw [map_add, PowerSeries.constantCoeff_exp, map_one, one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)
  refine PowerSeries.eq_of_mul_derivative_eq_linear
    (U := PowerSeries.exp R + 1) (P := -PowerSeries.C α * PowerSeries.exp R) (R := 0)
    hu (by simp [hc]) ?_ (by simp)
  simpa only [add_zero] using hode

end EulerBaseSeries

section FormalAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th higher-order Euler number $\mathcal{E}_n^{(\alpha)} \in R$ of order $\alpha \in R$,
given by $n!\, [X^n] (2 / (e^X + 1))^\alpha$. -/
noncomputable def higherOrderEulerNumber (α : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (eulerBaseSeries R α)

/-- Definitional formula for `higherOrderEulerNumber`. -/
theorem higherOrderEulerNumber_def (α : R) (n : ℕ) :
    higherOrderEulerNumber α n =
      (n.factorial : R) * PowerSeries.coeff n (eulerBaseSeries R α) := rfl

/-- The $n$-th higher-order Euler polynomial $\mathcal{E}_n^{(\alpha)}(X) \in R[X]$ of order
$\alpha \in R$. -/
noncomputable def higherOrderEulerPoly (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : R) * higherOrderEulerNumber α k)

/-- Definitional formula for `higherOrderEulerPoly`. -/
theorem higherOrderEulerPoly_def (α : R) (n : ℕ) :
    higherOrderEulerPoly α n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : R) * higherOrderEulerNumber α k) := rfl

/-- Evaluation of `higherOrderEulerPoly α n` at `x : R`, representing $\mathcal{E}_n^{(\alpha)}(x)$.
-/
noncomputable def higherOrderEuler (α : R) (n : ℕ) (x : R) : R :=
  (higherOrderEulerPoly α n).eval x

/-- Definitional formula for `higherOrderEuler`. -/
theorem higherOrderEuler_def (α : R) (n : ℕ) (x : R) :
    higherOrderEuler α n x = (higherOrderEulerPoly α n).eval x := rfl

/-- Explicit binomial sum for `higherOrderEuler α n x`. -/
@[grind =]
theorem higherOrderEuler_eq_sum (α : R) (n : ℕ) (x : R) :
    higherOrderEuler α n x =
      ∑ k ∈ range (n + 1), (n.choose k : R) * higherOrderEulerNumber α k * x ^ (n - k) := by
  rw [higherOrderEuler_def, higherOrderEulerPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- At `x = 0`, `higherOrderEuler α n 0` equals `higherOrderEulerNumber α n`. -/
@[simp, grind =]
theorem higherOrderEuler_zero (α : R) (n : ℕ) :
    higherOrderEuler α n 0 = higherOrderEulerNumber α n := by
  rw [higherOrderEuler_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hz : ∑ k ∈ range n,
      (n.choose k : R) * higherOrderEulerNumber α k * (0 : R) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

/-- Ring homomorphisms commute with `higherOrderEulerNumber`. -/
@[simp]
theorem map_higherOrderEulerNumber {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α : R) (n : ℕ) :
    f (higherOrderEulerNumber α n) = higherOrderEulerNumber (f α) n := by
  rw [higherOrderEulerNumber_def, higherOrderEulerNumber_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, map_eulerBaseSeries]

/-- Ring homomorphisms commute with `higherOrderEuler`. -/
@[simp]
theorem map_higherOrderEuler {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α : R) (n : ℕ) (x : R) :
    f (higherOrderEuler α n x) = higherOrderEuler (f α) n (f x) := by
  simp [higherOrderEuler_eq_sum, map_sum]

/-- Formal exponential generating series for higher-order Euler polynomials:
$\sum_{n \ge 0} \mathcal{E}_n^{(\alpha)}(x) \frac{t^n}{n!} =
e^{xt} \left(\frac{2}{e^t + 1}\right)^\alpha$. -/
theorem higherOrderEuler_egf (α x : R) :
    eulerBaseSeries R α * PowerSeries.rescale x (PowerSeries.exp R) =
      PowerSeries.egf (fun n ↦ higherOrderEuler α n x) := by
  have h0 : eulerBaseSeries R α = PowerSeries.egf (fun k ↦ higherOrderEulerNumber α k) := by
    ext k
    rw [PowerSeries.coeff_egf, higherOrderEulerNumber_def, ← mul_assoc,
      ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]
  rw [h0]
  ext n
  rw [coeff_egf_mul_rescale_exp, PowerSeries.coeff_egf, higherOrderEuler_eq_sum]

/-- At `α = 1`, `higherOrderEuler 1 n x` coincides with the classical Euler polynomial
`Polynomial.aeval x (Polynomial.euler n)`. -/
@[simp]
theorem higherOrderEuler_one (n : ℕ) (x : R) :
    higherOrderEuler (1 : R) n x = Polynomial.aeval x (Polynomial.euler n) := by
  have hps : eulerBaseSeries R 1 * PowerSeries.rescale x (PowerSeries.exp R) =
      PowerSeries.eulerPoly x := by
    rw [eulerBaseSeries_one, ← PowerSeries.eulerPoly_eq_eulerPoly_zero_mul_rescale_exp]
  rw [higherOrderEuler_egf] at hps
  have h2 : PowerSeries.eulerPoly x =
      PowerSeries.egf (fun k ↦ Polynomial.aeval x (Polynomial.euler k)) := by
    ext k
    rw [PowerSeries.coeff_eulerPoly, PowerSeries.coeff_egf, Algebra.smul_def, one_div]
  exact egf_cancel_factorial _ _ n (hps.trans h2)

/-- At `α = 1`, `higherOrderEulerNumber 1 n` equals `Polynomial.aeval 0 (Polynomial.euler n)`. -/
@[simp]
theorem higherOrderEulerNumber_one (n : ℕ) :
    higherOrderEulerNumber (1 : R) n = Polynomial.aeval (0 : R) (Polynomial.euler n) := by
  rw [← higherOrderEuler_zero, higherOrderEuler_one]

/-- At `α = 0`, `higherOrderEuler 0 n x = x ^ n`. -/
@[simp]
theorem higherOrderEuler_zero_left (n : ℕ) (x : R) :
    higherOrderEuler (0 : R) n x = x ^ n := by
  have hps := higherOrderEuler_egf (0 : R) x
  rw [eulerBaseSeries_zero, one_mul] at hps
  have h2 : PowerSeries.rescale x (PowerSeries.exp R) =
      PowerSeries.egf (fun k ↦ x ^ k) := by
    ext k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_egf, mul_comm]
  exact egf_cancel_factorial _ _ n (hps.symm.trans h2)

end FormalAlgebra

/-! ### Second-kind Stirling polynomials and numbers (Section 2, corrected Eqs. (2.6)–(2.7)) -/

section StirlingPolySemiring

variable {R : Type*} [CommSemiring R]

/-- The $n$-th second-kind Stirling polynomial $\mathcal{S}_2(n, k; X) \in R[X]$, defined via the
exponential generating relation
$\sum_{n \ge 0} \mathcal{S}_2(n, k; x) \frac{t^n}{n!} = \frac{(e^t - 1)^k}{k!} e^{tx}$. -/
noncomputable def stirlingSecondPoly (n k : ℕ) : R[X] :=
  ∑ j ∈ range (n + 1),
    Polynomial.monomial (n - j) ((n.choose j : R) * (Nat.stirlingSecond j k : R))

/-- Definitional formula for `stirlingSecondPoly`. -/
theorem stirlingSecondPoly_def (n k : ℕ) :
    stirlingSecondPoly (R := R) n k =
      ∑ j ∈ range (n + 1),
        Polynomial.monomial (n - j) ((n.choose j : R) * (Nat.stirlingSecond j k : R)) := rfl

/-- Evaluation of `stirlingSecondPoly n k` at `x : R`. -/
noncomputable def stirlingSecondPolyEval (n k : ℕ) (x : R) : R :=
  (stirlingSecondPoly (R := R) n k).eval x

/-- Explicit binomial sum for `stirlingSecondPolyEval`. -/
@[grind =]
theorem stirlingSecondPolyEval_eq_sum (n k : ℕ) (x : R) :
    stirlingSecondPolyEval n k x =
      ∑ j ∈ range (n + 1), (n.choose j : R) * (Nat.stirlingSecond j k : R) * x ^ (n - j) := by
  rw [stirlingSecondPolyEval, stirlingSecondPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- At `x = 0`, `stirlingSecondPolyEval n k 0` recovers `Nat.stirlingSecond n k`. -/
@[simp, grind =]
theorem stirlingSecondPolyEval_zero (n k : ℕ) :
    stirlingSecondPolyEval n k (0 : R) = (Nat.stirlingSecond n k : R) := by
  rw [stirlingSecondPolyEval_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hz : ∑ j ∈ range n,
      (n.choose j : R) * (Nat.stirlingSecond j k : R) * (0 : R) ^ (n - j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)), mul_zero]
  rw [hz, zero_add]

end StirlingPolySemiring

section BellBasedEuler

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series for `stirlingSecondPolyEval n k x`:
$\frac{(e^t - 1)^k}{k!} e^{xt} = \sum_{n \ge 0} \mathcal{S}_2(n, k; x) \frac{t^n}{n!}$. -/
theorem stirlingSecondPolyEval_egf (k : ℕ) (x : R) :
    PowerSeries.stirlingSecondPow R k * PowerSeries.rescale x (PowerSeries.exp R) =
      PowerSeries.egf (fun n ↦ stirlingSecondPolyEval n k x) := by
  have hst : PowerSeries.stirlingSecondPow R k =
      PowerSeries.egf (fun j ↦ (Nat.stirlingSecond j k : R)) := by
    ext j
    rw [PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_egf, div_eq_inv_mul,
      one_div, map_mul, map_natCast, mul_comm]
  rw [hst]
  ext n
  rw [coeff_egf_mul_rescale_exp, PowerSeries.coeff_egf, stirlingSecondPolyEval_eq_sum]

/-! ### Bell-based Euler polynomials and numbers (Section 3) -/

/-- Formal exponential generating series of the Bell-based Euler polynomials of order $\alpha$:
$\left(\frac{2}{e^t + 1}\right)^\alpha e^{xt + y(e^t - 1)} \in R\llbracket X \rrbracket$. -/
noncomputable def bellBasedEulerSeries (α x y : R) : R⟦X⟧ :=
  eulerBaseSeries R α * PowerSeries.rescale x (PowerSeries.exp R) *
    (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1))

/-- Definitional formula for `bellBasedEulerSeries`. -/
theorem bellBasedEulerSeries_def (α x y : R) :
    bellBasedEulerSeries α x y =
      eulerBaseSeries R α * PowerSeries.rescale x (PowerSeries.exp R) *
        (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) := rfl

/-- Multiplicative factorization of `bellBasedEulerSeries`:
$G^{(\alpha)}(x, y; t) = G^{(\alpha)}(0, y; t)\, e^{xt}$. -/
theorem bellBasedEulerSeries_eq_zero_mul_rescale_exp (α x y : R) :
    bellBasedEulerSeries α x y =
      bellBasedEulerSeries α 0 y * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [bellBasedEulerSeries_def, bellBasedEulerSeries_def, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one]
  ring

/-- Multiplicative order-and-variable addition identity for `bellBasedEulerSeries`. -/
theorem bellBasedEulerSeries_add (α₁ α₂ x₁ x₂ y₁ y₂ : R) :
    bellBasedEulerSeries (α₁ + α₂) (x₁ + x₂) (y₁ + y₂) =
      bellBasedEulerSeries α₁ x₁ y₁ * bellBasedEulerSeries α₂ x₂ y₂ := by
  have hc (y : R) : PowerSeries.constantCoeff
      (PowerSeries.C y * (PowerSeries.exp R - 1)) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  have hsub :
      (PowerSeries.exp R).subst (PowerSeries.C (y₁ + y₂) * (PowerSeries.exp R - 1)) =
        (PowerSeries.exp R).subst (PowerSeries.C y₁ * (PowerSeries.exp R - 1)) *
          (PowerSeries.exp R).subst (PowerSeries.C y₂ * (PowerSeries.exp R - 1)) := by
    have hadd : PowerSeries.C (y₁ + y₂) * (PowerSeries.exp R - 1) =
        PowerSeries.C y₁ * (PowerSeries.exp R - 1) +
          PowerSeries.C y₂ * (PowerSeries.exp R - 1) := by
      rw [map_add, add_mul]
    rw [hadd, ← PowerSeries.logOf_inj
      (PowerSeries.constantCoeff_subst_exp (by simp [hc y₁, hc y₂]))
      (by simp [PowerSeries.constantCoeff_subst_exp (hc y₁),
        PowerSeries.constantCoeff_subst_exp (hc y₂)]),
      PowerSeries.logOf_mul (PowerSeries.constantCoeff_subst_exp (hc y₁))
        (PowerSeries.constantCoeff_subst_exp (hc y₂)),
      PowerSeries.logOf_subst_exp (hc y₁), PowerSeries.logOf_subst_exp (hc y₂),
      PowerSeries.logOf_subst_exp (by simp [hc y₁, hc y₂])]
  rw [bellBasedEulerSeries_def, bellBasedEulerSeries_def, bellBasedEulerSeries_def,
    eulerBaseSeries_add, ← PowerSeries.exp_mul_exp_eq_exp_add, hsub]
  ring

/-- Constant term of `bellBasedEulerSeries α x y` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_bellBasedEulerSeries (α x y : R) :
    PowerSeries.constantCoeff (bellBasedEulerSeries α x y) = 1 := by
  have hc : PowerSeries.constantCoeff (PowerSeries.C y * (PowerSeries.exp R - 1)) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  rw [bellBasedEulerSeries_def, map_mul, map_mul, constantCoeff_eulerBaseSeries,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, mul_one,
    PowerSeries.constantCoeff_subst_exp hc, one_mul, one_mul]

/-- Ring homomorphisms commute with `bellBasedEulerSeries`. -/
@[simp]
theorem map_bellBasedEulerSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α x y : R) :
    PowerSeries.map f (bellBasedEulerSeries α x y) =
      bellBasedEulerSeries (f α) (f x) (f y) := by
  rw [bellBasedEulerSeries_def, bellBasedEulerSeries_def, map_mul, map_mul,
    map_eulerBaseSeries, ← expGenSeries_const_eq, ← expGenSeries_const_eq,
    PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
    PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries, PowerSeries.map_completeBellSeries]
  congr 2
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp, map_mul, map_pow, RingHom.map_rat_algebraMap]

/-- Bell-based Euler polynomial evaluated at `x = 0`:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(y) = n!\, [X^n] G^{(\alpha)}(0, y; X)$. -/
noncomputable def bellBasedEulerZero (α y : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (bellBasedEulerSeries α (0 : R) y)

/-- Definitional formula for `bellBasedEulerZero`. -/
theorem bellBasedEulerZero_def (α y : R) (n : ℕ) :
    bellBasedEulerZero α y n =
      (n.factorial : R) * PowerSeries.coeff n (bellBasedEulerSeries α (0 : R) y) := rfl

/-- The $n$-th Bell-based Euler polynomial ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(X; y) \in
R[X]$ of order $\alpha$ and second parameter $y$. -/
noncomputable def bellBasedEulerPoly (α y : R) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : R) * bellBasedEulerZero α y k)

/-- Definitional formula for `bellBasedEulerPoly`. -/
theorem bellBasedEulerPoly_def (α y : R) (n : ℕ) :
    bellBasedEulerPoly α y n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : R) * bellBasedEulerZero α y k) := rfl

/-- The Bell-based Euler polynomial evaluated at `(x, y)`:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y)$. -/
noncomputable def bellBasedEuler (α : R) (n : ℕ) (x y : R) : R :=
  (bellBasedEulerPoly α y n).eval x

/-- Definitional formula for `bellBasedEuler`. -/
theorem bellBasedEuler_def (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y = (bellBasedEulerPoly α y n).eval x := rfl

/-- The $n$-th Bell-based Euler number of order $\alpha$, defined by specializing `x = 0, y = 1`:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)} := {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(0; 1)$. -/
noncomputable def bellBasedEulerNumber (α : R) (n : ℕ) : R :=
  bellBasedEuler α n 0 1

/-- Definitional formula for `bellBasedEulerNumber`. -/
theorem bellBasedEulerNumber_def (α : R) (n : ℕ) :
    bellBasedEulerNumber α n = bellBasedEuler α n 0 1 := rfl

/-- Explicit binomial sum for `bellBasedEuler α n x y`:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
\sum_{k=0}^n \binom{n}{k} {}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(0; y) x^{n-k}$. -/
@[grind =]
theorem bellBasedEuler_eq_sum (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      ∑ k ∈ range (n + 1), (n.choose k : R) * bellBasedEulerZero α y k * x ^ (n - k) := by
  rw [bellBasedEuler_def, bellBasedEulerPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- At `x = 0`, `bellBasedEuler α n 0 y` equals `bellBasedEulerZero α y n`. -/
@[simp, grind =]
theorem bellBasedEuler_zero_left (α : R) (n : ℕ) (y : R) :
    bellBasedEuler α n 0 y = bellBasedEulerZero α y n := by
  rw [bellBasedEuler_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hz : ∑ k ∈ range n,
      (n.choose k : R) * bellBasedEulerZero α y k * (0 : R) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

/-- At `n = 0`, `bellBasedEulerZero α y 0 = 1`. -/
@[simp, grind =]
theorem bellBasedEulerZero_zero (α y : R) : bellBasedEulerZero α y 0 = 1 := by
  rw [bellBasedEulerZero_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_bellBasedEulerSeries]

/-- At `n = 0`, `bellBasedEulerPoly α y 0 = 1`. -/
@[simp, grind =]
theorem bellBasedEulerPoly_zero (α y : R) : bellBasedEulerPoly α y 0 = 1 := by
  simp [bellBasedEulerPoly_def]

/-- At `n = 0`, `bellBasedEuler α 0 x y = 1`. -/
@[simp, grind =]
theorem bellBasedEuler_zero (α x y : R) : bellBasedEuler α 0 x y = 1 := by
  simp [bellBasedEuler_eq_sum]

/-- Ring homomorphisms commute with `bellBasedEulerZero`. -/
@[simp]
theorem map_bellBasedEulerZero {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α y : R) (n : ℕ) :
    f (bellBasedEulerZero α y n) = bellBasedEulerZero (f α) (f y) n := by
  rw [bellBasedEulerZero_def, bellBasedEulerZero_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, map_bellBasedEulerSeries, map_zero]

/-- Ring homomorphisms commute with `bellBasedEulerPoly`. -/
@[simp]
theorem map_bellBasedEulerPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α y : R) (n : ℕ) :
    (bellBasedEulerPoly α y n).map f = bellBasedEulerPoly (f α) (f y) n := by
  rw [bellBasedEulerPoly_def, bellBasedEulerPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, map_mul, map_natCast, map_bellBasedEulerZero]

/-- Ring homomorphisms commute with `bellBasedEuler`. -/
@[simp]
theorem map_bellBasedEuler {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α : R) (n : ℕ) (x y : R) :
    f (bellBasedEuler α n x y) = bellBasedEuler (f α) n (f x) (f y) := by
  simp [bellBasedEuler_eq_sum, map_sum]

/-- Formal exponential generating series identity for Bell-based Euler polynomials:
$\left(\frac{2}{e^t + 1}\right)^\alpha e^{xt + y(e^t - 1)} =
\sum_{n \ge 0} {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) \frac{t^n}{n!}$. -/
theorem bellBasedEuler_egf (α x y : R) :
    bellBasedEulerSeries α x y =
      PowerSeries.egf (fun n ↦ bellBasedEuler α n x y) := by
  have h0 : bellBasedEulerSeries α 0 y =
      PowerSeries.egf (fun k ↦ bellBasedEulerZero α y k) := by
    ext k
    rw [PowerSeries.coeff_egf, bellBasedEulerZero_def, ← mul_assoc,
      ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]
  rw [bellBasedEulerSeries_eq_zero_mul_rescale_exp, h0]
  ext n
  rw [coeff_egf_mul_rescale_exp, PowerSeries.coeff_egf, bellBasedEuler_eq_sum]

/-- Coefficient extraction for `bellBasedEulerSeries α x y`. -/
@[simp]
theorem coeff_bellBasedEulerSeries (α x y : R) (n : ℕ) :
    PowerSeries.coeff n (bellBasedEulerSeries α x y) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * bellBasedEuler α n x y := by
  rw [bellBasedEuler_egf, PowerSeries.coeff_egf]

/-- Factorial-scaled coefficient formula for `bellBasedEuler`. -/
theorem bellBasedEuler_eq_factorial_mul_coeff (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      (n.factorial : R) * PowerSeries.coeff n (bellBasedEulerSeries α x y) := by
  rw [coeff_bellBasedEulerSeries, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Reflected monomial expansion of `bellBasedEulerPoly`:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(X; y) =
\sum_{i=0}^n \binom{n}{i} {}_{\mathcal{B}}\mathcal{E}_{n-i}^{(\alpha)}(0; y) X^i$. -/
theorem bellBasedEulerPoly_eq_sum_monomial (α y : R) (n : ℕ) :
    bellBasedEulerPoly α y n =
      ∑ i ∈ range (n + 1),
        Polynomial.monomial i ((n.choose i : R) * bellBasedEulerZero α y (n - i)) := by
  rw [← Finset.sum_range_reflect, Nat.add_succ_sub_one, add_zero, bellBasedEulerPoly_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.choose_symm hle, Nat.sub_sub_self hle]

/-- Coefficient of $X^i$ in `bellBasedEulerPoly α y n`. -/
theorem coeff_bellBasedEulerPoly (α y : R) (n i : ℕ) :
    (bellBasedEulerPoly α y n).coeff i =
      if i ≤ n then (n.choose i : R) * bellBasedEulerZero α y (n - i) else 0 := by
  rw [bellBasedEulerPoly_eq_sum_monomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hi
  · rw [Finset.sum_ite_eq' (range (n + 1)) i]
    simp [Nat.lt_succ_iff.mpr hi]
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hji ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact absurd (hji ▸ hjn) hi

/-- Degree of `bellBasedEulerPoly α y n` over any nontrivial $\mathbb{Q}$-algebra $R$. -/
@[simp]
theorem natDegree_bellBasedEulerPoly [Nontrivial R] (α y : R) (n : ℕ) :
    (bellBasedEulerPoly α y n).natDegree = n := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_) ?_
  · rw [coeff_bellBasedEulerPoly, ite_eq_right (Nat.not_le.mpr hm)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_bellBasedEulerPoly, ite_eq_left le_rfl, Nat.choose_self, Nat.sub_self,
      bellBasedEulerZero_zero, Nat.cast_one, mul_one]
    exact one_ne_zero

/-- `bellBasedEulerPoly α y n` is monic of degree `n`. -/
theorem bellBasedEulerPoly_monic (α y : R) (n : ℕ) : (bellBasedEulerPoly α y n).Monic := by
  by_cases htriv : Subsingleton R
  · exact Polynomial.monic_of_subsingleton _
  · rw [not_subsingleton_iff_nontrivial] at htriv
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_bellBasedEulerPoly,
      coeff_bellBasedEulerPoly, ite_eq_left le_rfl, Nat.choose_self, Nat.sub_self,
      bellBasedEulerZero_zero, Nat.cast_one, mul_one]

/-- Formal polynomial identity: evaluating `bellBasedEulerPoly α y n` at `X + C z` shifts via the
Appell binomial expansion. -/
theorem bellBasedEulerPoly_comp_X_add_C (α y : R) (n : ℕ) (z : R) :
    (bellBasedEulerPoly α y n).comp (Polynomial.X + Polynomial.C z) =
      ∑ k ∈ range (n + 1),
        Polynomial.C ((n.choose k : R) * z ^ (n - k)) * bellBasedEulerPoly α y k := by
  have hps :
      bellBasedEulerSeries (Polynomial.C α) (Polynomial.X + Polynomial.C z) (Polynomial.C y) =
        bellBasedEulerSeries (Polynomial.C α) Polynomial.X (Polynomial.C y) *
          PowerSeries.rescale (Polynomial.C z) (PowerSeries.exp R[X]) := by
    rw [bellBasedEulerSeries_eq_zero_mul_rescale_exp,
      bellBasedEulerSeries_eq_zero_mul_rescale_exp (Polynomial.C α) Polynomial.X (Polynomial.C y),
      mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add]
  have hR : bellBasedEulerSeries (Polynomial.C α) Polynomial.X (Polynomial.C y) *
        PowerSeries.rescale (Polynomial.C z) (PowerSeries.exp R[X]) =
      PowerSeries.egf (fun m ↦ ∑ k ∈ range (m + 1),
        (m.choose k : R[X]) * bellBasedEuler (Polynomial.C α) k Polynomial.X (Polynomial.C y) *
          Polynomial.C z ^ (m - k)) := by
    rw [bellBasedEuler_egf]
    ext m
    rw [coeff_egf_mul_rescale_exp, PowerSeries.coeff_egf]
  rw [bellBasedEuler_egf] at hps
  have hid := egf_cancel_factorial _ _ n (hps.trans hR)
  have hLHS : bellBasedEuler (Polynomial.C α) n (Polynomial.X + Polynomial.C z) (Polynomial.C y) =
      (bellBasedEulerPoly α y n).comp (Polynomial.X + Polynomial.C z) := by
    rw [bellBasedEuler_def, ← map_bellBasedEulerPoly Polynomial.C, Polynomial.eval_map]
    rfl
  have hRHS : ∀ k : ℕ, bellBasedEuler (Polynomial.C α) k Polynomial.X (Polynomial.C y) =
      bellBasedEulerPoly α y k := fun k ↦ by
    rw [bellBasedEuler_def, ← map_bellBasedEulerPoly Polynomial.C, Polynomial.eval_map,
      Polynomial.eval₂_C_X]
  rw [hLHS] at hid
  rw [hid]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hRHS k, ← Polynomial.C_eq_natCast, map_mul, map_pow]
  ring

/-! ### Special Cases 1, 2, 3 and Correlation Theorems (Section 3) -/

/-- Univariate specialization at `x = 0`: `bellBasedEuler α n 0 y` is the univariate Bell-based
Euler polynomial ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(y)$ with EGF
$\left(\frac{2}{e^t + 1}\right)^\alpha e^{y(e^t - 1)}$. -/
theorem bellBasedEulerZero_egf (α y : R) :
    eulerBaseSeries R α * (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) =
      PowerSeries.egf (fun n ↦ bellBasedEulerZero α y n) := by
  have h := bellBasedEuler_egf α (0 : R) y
  rw [bellBasedEulerSeries_def, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp,
    map_one, mul_one] at h
  exact h.trans
    (by ext n; rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf, bellBasedEuler_zero_left])

/-- Specialization at `y = 0`: `bellBasedEuler α n x 0` reduces to the higher-order Euler
polynomial $\mathcal{E}_n^{(\alpha)}(x)$. -/
@[simp]
theorem bellBasedEuler_zero_right (α : R) (n : ℕ) (x : R) :
    bellBasedEuler α n x 0 = higherOrderEuler α n x := by
  have hps : bellBasedEulerSeries α x 0 =
      eulerBaseSeries R α * PowerSeries.rescale x (PowerSeries.exp R) := by
    rw [bellBasedEulerSeries_def, map_zero, zero_mul, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp]
    simp
  rw [bellBasedEuler_egf, higherOrderEuler_egf] at hps
  exact egf_cancel_factorial _ _ n hps

/-- Specialization at `y = 0, α = 1`: `bellBasedEuler 1 n x 0` reduces to the classical Euler
polynomial $\mathcal{E}_n(x)$. -/
theorem bellBasedEuler_one_zero_right (n : ℕ) (x : R) :
    bellBasedEuler (1 : R) n x 0 = Polynomial.aeval x (Polynomial.euler n) := by
  rw [bellBasedEuler_zero_right, higherOrderEuler_one]

/-- At `α = 0`, `bellBasedEuler 0 n x y` reduces to the bivariate Bell polynomial
$\mathcal{B}_n(x; y)$. -/
@[simp]
theorem bellBasedEuler_zero_order (n : ℕ) (x y : R) :
    bellBasedEuler (0 : R) n x y = bivariateBell n x y := by
  have hps : bellBasedEulerSeries (0 : R) x y =
      PowerSeries.rescale x (PowerSeries.exp R) *
        (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) := by
    rw [bellBasedEulerSeries_def, eulerBaseSeries_zero, one_mul]
  rw [bellBasedEuler_egf, bivariateBell_egf] at hps
  exact egf_cancel_factorial _ _ n hps

private lemma bellBasedEuler_eq_of_egf_mul (α : R) (n : ℕ) (x y : R) {A B : ℕ → R}
    (h : bellBasedEulerSeries α x y = PowerSeries.egf A * PowerSeries.egf B) :
    bellBasedEuler α n x y = ∑ k ∈ range (n + 1), (n.choose k : R) * A k * B (n - k) := by
  rw [bellBasedEuler_egf] at h
  have hR : PowerSeries.egf A * PowerSeries.egf B =
      PowerSeries.egf (fun m ↦ ∑ k ∈ range (m + 1), (m.choose k : R) * A k * B (m - k)) := by
    ext m; rw [coeff_egf_mul_egf, PowerSeries.coeff_egf]
  exact egf_cancel_factorial _ _ n (h.trans hR)

/-- Convolution correlation formula expressing ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y)$ via
higher-order Euler polynomials and Touchard Bell polynomials:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
\sum_{k=0}^n \binom{n}{k} \mathcal{E}_k^{(\alpha)}(x) \mathcal{B}_{n-k}(y)$. -/
theorem bellBasedEuler_eq_sum_higherOrderEuler_touchard (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * higherOrderEuler α k x * Combinatorics.touchardBellPoly (n - k) y := by
  exact @bellBasedEuler_eq_of_egf_mul R _ _ α n x y
    (fun k ↦ higherOrderEuler α k x) (fun k ↦ Combinatorics.touchardBellPoly k y) <| by
      rw [← higherOrderEuler_egf, bellBasedEulerSeries_def, ← expGenSeries_const_eq,
        PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries, completeBellSeries_const_eq_egf]

/-- Convolution correlation formula expressing ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y)$ via
higher-order Euler numbers and bivariate Bell polynomials:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
\sum_{k=0}^n \binom{n}{k} \mathcal{E}_k^{(\alpha)} \mathcal{B}_{n-k}(x; y)$. -/
theorem bellBasedEuler_eq_sum_higherOrderEulerNumber_bivariateBell (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * higherOrderEulerNumber α k * bivariateBell (n - k) x y := by
  have h0 : PowerSeries.egf (fun k ↦ higherOrderEulerNumber α k) =
      PowerSeries.egf (fun k ↦ higherOrderEuler α k 0) := by
    ext k; rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf, higherOrderEuler_zero]
  exact @bellBasedEuler_eq_of_egf_mul R _ _ α n x y
    (fun k ↦ higherOrderEulerNumber α k) (fun k ↦ bivariateBell k x y) <| by
      rw [h0, ← higherOrderEuler_egf α 0, ← bivariateBell_egf, PowerSeries.rescale_zero_apply,
        PowerSeries.constantCoeff_exp, map_one, mul_one, bellBasedEulerSeries_def]
      ring

/-- Correlation expansion of ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y)$ in powers of $x$ and
$x = 0$ evaluations:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
\sum_{k=0}^n \binom{n}{k} {}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(0; y)\, x^{n-k}$. -/
theorem bellBasedEuler_eq_sum_bellBasedEuler_zero (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * bellBasedEuler α k 0 y * x ^ (n - k) := by
  rw [bellBasedEuler_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bellBasedEuler_zero_left]

end BellBasedEuler

end Papers.arxiv_2104_09129
