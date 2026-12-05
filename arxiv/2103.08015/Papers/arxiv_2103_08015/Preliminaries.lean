module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy,
   "Chebyshev-Fibonacci polynomial relations using generating functions", arXiv:2103.08015v1,
   https://arxiv.org/abs/2103.08015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Preliminaries on Chebyshev, Fibonacci, and Balancing Polynomials

This module establishes the foundational algebraic identities, complex Binet formulas, explicit
binomial sum expansions, even/odd-index three-term recurrences, and balancing / Lucas-balancing
polynomial bridges used throughout the formalization of Robert Frontczak and Taras Goy,
*Chebyshev-Fibonacci polynomial relations using generating functions* (`arXiv:2103.08015v1`).

## Main declarations

* `ChebyshevFibonacci.complex_sqrt_sq`: squaring identity `(Complex.sqrt z) ^ 2 = z`.
* `ChebyshevFibonacci.alpha`, `ChebyshevFibonacci.beta`, `ChebyshevFibonacci.rho`,
  `ChebyshevFibonacci.sigma`: characteristic roots `x ± √(x ^ 2 - 1)` and `(x ± √(x ^ 2 + 4)) / 2`,
  with unfolding lemmas `alpha_def`, `beta_def`, `rho_def`, `sigma_def` and algebraic root
  identities (`alpha_add_beta`, `alpha_sub_beta`, `alpha_mul_beta`, `alpha_sq_add_beta_sq`,
  `alpha_sq_sub_beta_sq`, `alpha_sq`, `beta_sq`, `alpha_ne_zero`, `beta_ne_zero`, `rho_add_sigma`,
  `rho_sub_sigma`, `rho_mul_sigma`, `rho_sq_add_sigma_sq`, `rho_sq_sub_sigma_sq`, `rho_sq`,
  `sigma_sq`, `rho_ne_zero`, `sigma_ne_zero`).
* `ChebyshevFibonacci.two_mul_eval_chebyshevT_eq`, `ChebyshevFibonacci.eval_chebyshevT_eq_binet`,
  `ChebyshevFibonacci.two_mul_sqrt_mul_eval_chebyshevU_eq`,
  `ChebyshevFibonacci.eval_chebyshevU_eq_binet`,
  `ChebyshevFibonacci.sqrt_mul_eval_fibonacciPoly_eq`,
  `ChebyshevFibonacci.eval_fibonacciPoly_eq_binet`: complex Binet formulas for Chebyshev and
  Fibonacci polynomials.
* `Polynomial.chebyshevT_eq_sum_choose`, `Polynomial.chebyshevU_eq_sum_choose`,
  `Polynomial.fibonacciPoly_eq_sum_range`: explicit binomial sum expansions over commutative rings
  (respectively semirings).
* `Polynomial.chebyshevT_two_mul_add_four`, `Polynomial.chebyshevT_two_mul_add_five`,
  `Polynomial.chebyshevU_two_mul_add_four`, `Polynomial.chebyshevU_two_mul_add_five`,
  `Polynomial.fibonacciPoly_two_mul_add_four`, `Polynomial.fibonacciPoly_two_mul_add_five`:
  even- and odd-index three-term recurrences.
* `Polynomial.balancingPoly`, `Polynomial.lucasBalancingPoly`: balancing and Lucas-balancing
  polynomials over a commutative ring, with base lemmas, homomorphism compatibility
  (`Polynomial.map_balancingPoly`, `Polynomial.map_lucasBalancingPoly`), and Chebyshev composition
  identities (`Polynomial.balancingPoly_succ_eq_chebyshevU_comp`,
  `Polynomial.balancingPoly_eq_chebyshevU_comp`,
  `Polynomial.lucasBalancingPoly_eq_chebyshevT_comp`).

## Source correspondence

* `main.tex` Section 1 (``, ``, and lines
  81–96): `ChebyshevFibonacci.alpha`, `ChebyshevFibonacci.beta`, `ChebyshevFibonacci.rho`,
  `ChebyshevFibonacci.sigma`, `ChebyshevFibonacci.two_mul_eval_chebyshevT_eq`,
  `ChebyshevFibonacci.eval_chebyshevT_eq_binet`,
  `ChebyshevFibonacci.two_mul_sqrt_mul_eval_chebyshevU_eq`,
  `ChebyshevFibonacci.eval_chebyshevU_eq_binet`,
  `ChebyshevFibonacci.sqrt_mul_eval_fibonacciPoly_eq`,
  `ChebyshevFibonacci.eval_fibonacciPoly_eq_binet`, `Polynomial.chebyshevT_eq_sum_choose`,
  `Polynomial.chebyshevU_eq_sum_choose`, `Polynomial.fibonacciPoly_eq_sum_range`.
* `main.tex` Section 2 (even/odd recurrences behind ``,
  ``, ``, ``, ``, ``):
  `Polynomial.chebyshevT_two_mul_add_four`, `Polynomial.chebyshevT_two_mul_add_five`,
  `Polynomial.chebyshevU_two_mul_add_four`, `Polynomial.chebyshevU_two_mul_add_five`,
  `Polynomial.fibonacciPoly_two_mul_add_four`, `Polynomial.fibonacciPoly_two_mul_add_five`.
* `main.tex` Section 3 (lines 262–267 and ``):
  `Polynomial.balancingPoly`, `Polynomial.lucasBalancingPoly`,
  `Polynomial.balancingPoly_succ_eq_chebyshevU_comp`,
  `Polynomial.balancingPoly_eq_chebyshevU_comp`,
  `Polynomial.lucasBalancingPoly_eq_chebyshevT_comp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_08015

namespace ChebyshevFibonacci

/-! ### Complex square root and characteristic roots -/

/-- Squaring the principal complex square root `Complex.sqrt z` recovers `z`. -/
theorem complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  apply hz
  rw [← complex_sqrt_sq z, h]
  norm_num

/-- The characteristic root `x + √(x ^ 2 - 1)` associated with the Chebyshev recurrence. -/
noncomputable def alpha (x : ℂ) : ℂ := x + Complex.sqrt (x ^ 2 - 1)

/-- Unfolding lemma for `ChebyshevFibonacci.alpha`. -/
theorem alpha_def (x : ℂ) : alpha x = x + Complex.sqrt (x ^ 2 - 1) := rfl

/-- The conjugate characteristic root `x - √(x ^ 2 - 1)` associated with the Chebyshev
recurrence. -/
noncomputable def beta (x : ℂ) : ℂ := x - Complex.sqrt (x ^ 2 - 1)

/-- Unfolding lemma for `ChebyshevFibonacci.beta`. -/
theorem beta_def (x : ℂ) : beta x = x - Complex.sqrt (x ^ 2 - 1) := rfl

/-- The characteristic root `(x + √(x ^ 2 + 4)) / 2` associated with the Fibonacci polynomial
recurrence. -/
noncomputable def rho (x : ℂ) : ℂ := (x + Complex.sqrt (x ^ 2 + 4)) / 2

/-- Unfolding lemma for `ChebyshevFibonacci.rho`. -/
theorem rho_def (x : ℂ) : rho x = (x + Complex.sqrt (x ^ 2 + 4)) / 2 := rfl

/-- The conjugate characteristic root `(x - √(x ^ 2 + 4)) / 2` associated with the Fibonacci
polynomial recurrence. -/
noncomputable def sigma (x : ℂ) : ℂ := (x - Complex.sqrt (x ^ 2 + 4)) / 2

/-- Unfolding lemma for `ChebyshevFibonacci.sigma`. -/
theorem sigma_def (x : ℂ) : sigma x = (x - Complex.sqrt (x ^ 2 + 4)) / 2 := rfl

/-- Sum of the Chebyshev characteristic roots `alpha x + beta x = 2 * x`. -/
@[simp]
theorem alpha_add_beta (x : ℂ) : alpha x + beta x = 2 * x := by
  rw [alpha_def, beta_def]
  ring

/-- Difference of the Chebyshev characteristic roots `alpha x - beta x = 2 * √(x ^ 2 - 1)`. -/
@[simp]
theorem alpha_sub_beta (x : ℂ) : alpha x - beta x = 2 * Complex.sqrt (x ^ 2 - 1) := by
  rw [alpha_def, beta_def]
  ring

/-- Product of the Chebyshev characteristic roots `alpha x * beta x = 1`. -/
@[simp]
theorem alpha_mul_beta (x : ℂ) : alpha x * beta x = 1 := by
  rw [alpha_def, beta_def]
  linear_combination -complex_sqrt_sq (x ^ 2 - 1)

/-- Sum of squares of the Chebyshev characteristic roots `alpha x ^ 2 + beta x ^ 2 = 4 * x ^ 2 - 2`.
-/
theorem alpha_sq_add_beta_sq (x : ℂ) : alpha x ^ 2 + beta x ^ 2 = 4 * x ^ 2 - 2 := by
  rw [alpha_def, beta_def]
  linear_combination 2 * complex_sqrt_sq (x ^ 2 - 1)

/-- Difference of squares of the Chebyshev characteristic roots. -/
theorem alpha_sq_sub_beta_sq (x : ℂ) :
    alpha x ^ 2 - beta x ^ 2 = 4 * x * Complex.sqrt (x ^ 2 - 1) := by
  rw [alpha_def, beta_def]
  ring

/-- Quadratic relation satisfied by `alpha x`: `alpha x ^ 2 = 2 * x * alpha x - 1`. -/
theorem alpha_sq (x : ℂ) : alpha x ^ 2 = 2 * x * alpha x - 1 := by
  rw [alpha_def]
  linear_combination complex_sqrt_sq (x ^ 2 - 1)

/-- Quadratic relation satisfied by `beta x`: `beta x ^ 2 = 2 * x * beta x - 1`. -/
theorem beta_sq (x : ℂ) : beta x ^ 2 = 2 * x * beta x - 1 := by
  rw [beta_def]
  linear_combination complex_sqrt_sq (x ^ 2 - 1)

/-- The Chebyshev characteristic root `alpha x` is always nonzero. -/
@[simp]
theorem alpha_ne_zero (x : ℂ) : alpha x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (alpha_mul_beta x)

/-- The Chebyshev characteristic root `beta x` is always nonzero. -/
@[simp]
theorem beta_ne_zero (x : ℂ) : beta x ≠ 0 :=
  right_ne_zero_of_mul_eq_one (alpha_mul_beta x)

/-- Sum of the Fibonacci characteristic roots `rho x + sigma x = x`. -/
@[simp]
theorem rho_add_sigma (x : ℂ) : rho x + sigma x = x := by
  rw [rho_def, sigma_def]
  ring

/-- Difference of the Fibonacci characteristic roots `rho x - sigma x = √(x ^ 2 + 4)`. -/
@[simp]
theorem rho_sub_sigma (x : ℂ) : rho x - sigma x = Complex.sqrt (x ^ 2 + 4) := by
  rw [rho_def, sigma_def]
  ring

/-- Product of the Fibonacci characteristic roots `rho x * sigma x = -1`. -/
@[simp]
theorem rho_mul_sigma (x : ℂ) : rho x * sigma x = -1 := by
  rw [rho_def, sigma_def]
  linear_combination -(complex_sqrt_sq (x ^ 2 + 4)) / 4

/-- Sum of squares of the Fibonacci characteristic roots `rho x ^ 2 + sigma x ^ 2 = x ^ 2 + 2`. -/
theorem rho_sq_add_sigma_sq (x : ℂ) : rho x ^ 2 + sigma x ^ 2 = x ^ 2 + 2 := by
  rw [rho_def, sigma_def]
  linear_combination (complex_sqrt_sq (x ^ 2 + 4)) / 2

/-- Difference of squares of the Fibonacci characteristic roots. -/
theorem rho_sq_sub_sigma_sq (x : ℂ) :
    rho x ^ 2 - sigma x ^ 2 = x * Complex.sqrt (x ^ 2 + 4) := by
  rw [rho_def, sigma_def]
  ring

/-- Quadratic relation satisfied by `rho x`: `rho x ^ 2 = x * rho x + 1`. -/
theorem rho_sq (x : ℂ) : rho x ^ 2 = x * rho x + 1 := by
  rw [rho_def]
  linear_combination (complex_sqrt_sq (x ^ 2 + 4)) / 4

/-- Quadratic relation satisfied by `sigma x`: `sigma x ^ 2 = x * sigma x + 1`. -/
theorem sigma_sq (x : ℂ) : sigma x ^ 2 = x * sigma x + 1 := by
  rw [sigma_def]
  linear_combination (complex_sqrt_sq (x ^ 2 + 4)) / 4

/-- The Fibonacci characteristic root `rho x` is always nonzero. -/
@[simp]
theorem rho_ne_zero (x : ℂ) : rho x ≠ 0 := by
  intro h
  have hm := rho_mul_sigma x
  rw [h, zero_mul] at hm
  norm_num at hm

/-- The Fibonacci characteristic root `sigma x` is always nonzero. -/
@[simp]
theorem sigma_ne_zero (x : ℂ) : sigma x ≠ 0 := by
  intro h
  have hm := rho_mul_sigma x
  rw [h, mul_zero] at hm
  norm_num at hm

/-! ### Complex Binet formulas -/

/-- Cleared-denominator complex Binet identity for Chebyshev polynomials of the first kind. -/
theorem two_mul_eval_chebyshevT_eq (x : ℂ) (n : ℕ) :
    2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x = alpha x ^ n + beta x ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
    norm_num
  | one => simp [alpha_add_beta]
  | more n ih0 ih1 =>
    push_cast at ih1 ⊢
    rw [Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    linear_combination (norm := ring)
      2 * x * ih1 - ih0 - alpha x ^ n * alpha_sq x - beta x ^ n * beta_sq x

/-- Complex Binet formula for Chebyshev polynomials of the first kind. -/
theorem eval_chebyshevT_eq_binet (x : ℂ) (n : ℕ) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x = (alpha x ^ n + beta x ^ n) / 2 := by
  rw [← two_mul_eval_chebyshevT_eq]
  ring

/-- Cleared-denominator complex Binet identity for Chebyshev polynomials of the second kind. -/
theorem two_mul_sqrt_mul_eval_chebyshevU_eq (x : ℂ) (n : ℕ) :
    2 * Complex.sqrt (x ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x =
      alpha x ^ (n + 1) - beta x ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [alpha_sub_beta]
  | one =>
    simp [alpha_sq_sub_beta_sq]
    ring
  | more n ih0 ih1 =>
    push_cast at ih1 ⊢
    rw [Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    linear_combination (norm := ring)
      2 * x * ih1 - ih0 - alpha x ^ (n + 1) * alpha_sq x + beta x ^ (n + 1) * beta_sq x

/-- Complex Binet formula for Chebyshev polynomials of the second kind away from `x = ±1`. -/
theorem eval_chebyshevU_eq_binet {x : ℂ} (hx : x ^ 2 - 1 ≠ 0) (n : ℕ) :
    (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x =
      (alpha x ^ (n + 1) - beta x ^ (n + 1)) / (2 * Complex.sqrt (x ^ 2 - 1)) := by
  have hden : 2 * Complex.sqrt (x ^ 2 - 1) ≠ 0 :=
    mul_ne_zero two_ne_zero (complex_sqrt_ne_zero hx)
  rw [← two_mul_sqrt_mul_eval_chebyshevU_eq, mul_div_cancel_left₀ _ hden]

/-- Cleared-denominator complex Binet identity for Fibonacci polynomials. -/
theorem sqrt_mul_eval_fibonacciPoly_eq (x : ℂ) (n : ℕ) :
    Complex.sqrt (x ^ 2 + 4) * (Polynomial.fibonacciPoly ℂ n).eval x =
      rho x ^ n - sigma x ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rho_sub_sigma]
  | more n ih0 ih1 =>
    rw [Polynomial.fibonacciPoly_add_two, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X]
    linear_combination (norm := ring)
      x * ih1 + ih0 - rho x ^ n * rho_sq x + sigma x ^ n * sigma_sq x

/-- Complex Binet formula for Fibonacci polynomials away from `x ^ 2 + 4 = 0`. -/
theorem eval_fibonacciPoly_eq_binet {x : ℂ} (hx : x ^ 2 + 4 ≠ 0) (n : ℕ) :
    (Polynomial.fibonacciPoly ℂ n).eval x =
      (rho x ^ n - sigma x ^ n) / Complex.sqrt (x ^ 2 + 4) := by
  have hden : Complex.sqrt (x ^ 2 + 4) ≠ 0 := complex_sqrt_ne_zero hx
  rw [← sqrt_mul_eval_fibonacciPoly_eq, mul_div_cancel_left₀ _ hden]

end ChebyshevFibonacci

namespace Polynomial

open _root_.Polynomial

/-! ### Explicit binomial sum formulas -/

private lemma sum_range_succ_eq_sum_even {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (hodd : ∀ k, f (2 * k + 1) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j = ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hdiv1 : (n + 1) / 2 = m := by omega
      have hdiv2 : n / 2 = m - 1 := by omega
      have hm_pos : 1 ≤ m := by omega
      rw [hdiv1, show n / 2 + 1 = m from by omega, Finset.sum_range_succ]
      congr 1
      rw [show n + 1 = 2 * m from by omega]
    · have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hdiv, show n + 1 = 2 * m + 1 from hm, hodd m, add_zero]

private lemma sum_range_add_two_eq_sum_odd {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (heven : ∀ k, f (2 * k) = 0) :
    ∑ j ∈ Finset.range (n + 2), f j = ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k + 1) := by
  rw [Finset.sum_range_succ', show f 0 = 0 from heven 0, add_zero]
  exact sum_range_succ_eq_sum_even n (fun j ↦ f (j + 1)) fun k ↦ by
    simpa [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega] using heven (k + 1)

private lemma chebyshevT_int_eq_sum_choose (n : ℕ) :
    Chebyshev.T ℤ (n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C (n.choose (2 * k) : ℤ) * (X ^ 2 - 1) ^ k * X ^ (n - 2 * k) := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_univ.mono fun x _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Chebyshev.map_T, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_one, map_natCast (Int.castRingHom ℂ), eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_sub, eval_X, eval_one]
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [ChebyshevFibonacci.two_mul_eval_chebyshevT_eq, ChebyshevFibonacci.alpha_def,
    ChebyshevFibonacci.beta_def]
  set s : ℂ := Complex.sqrt (x ^ 2 - 1)
  have hs : s ^ 2 = x ^ 2 - 1 := ChebyshevFibonacci.complex_sqrt_sq (x ^ 2 - 1)
  have hα : (x + s) ^ n = ∑ j ∈ Finset.range (n + 1), s ^ j * x ^ (n - j) * (n.choose j : ℂ) := by
    rw [add_comm, add_pow]
  have hβ : (x - s) ^ n =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * s ^ j * x ^ (n - j) * (n.choose j : ℂ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hα, hβ, ← Finset.sum_add_distrib]
  have hcomb :
      ∑ j ∈ Finset.range (n + 1),
        (s ^ j * x ^ (n - j) * (n.choose j : ℂ) +
          (-1 : ℂ) ^ j * s ^ j * x ^ (n - j) * (n.choose j : ℂ)) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          2 * ((n.choose (2 * k) : ℂ) * (x ^ 2 - 1) ^ k * x ^ (n - 2 * k)) := by
    rw [sum_range_succ_eq_sum_even n _ fun k ↦ by
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
      ring]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [pow_mul, neg_one_sq, one_pow, hs]
    ring
  rw [hcomb, ← Finset.mul_sum]

/-- Explicit binomial sum expansion for Chebyshev polynomials of the first kind over any
commutative ring. -/
theorem chebyshevT_eq_sum_choose (R : Type*) [CommRing R] (n : ℕ) :
    Chebyshev.T R (n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C (n.choose (2 * k) : R) * (X ^ 2 - 1) ^ k * X ^ (n - 2 * k) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (chebyshevT_int_eq_sum_choose n)
  simpa only [Chebyshev.map_T, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_natCast (Int.castRingHom R)] using h

private lemma chebyshevU_int_eq_sum_choose (n : ℕ) :
    Chebyshev.U ℤ (n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C ((n + 1).choose (2 * k + 1) : ℤ) * (X ^ 2 - 1) ^ k * X ^ (n - 2 * k) := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ (m : ℂ) + 2)
    fun a b hab ↦ ?_).mono ?_
  · exact Nat.cast_injective (add_right_cancel hab)
  · rintro _ ⟨m, rfl⟩
    set x : ℂ := (m : ℂ) + 2
    have hx : x ^ 2 - 1 ≠ 0 := by
      have hnat : x ^ 2 - 1 = ((m ^ 2 + 4 * m + 3 : ℕ) : ℂ) := by
        simp only [x]
        push_cast
        ring
      rw [hnat]
      exact Nat.cast_ne_zero.mpr (by omega)
    simp only [Set.mem_ofPred_eq, Chebyshev.map_U, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_one, map_natCast (Int.castRingHom ℂ), eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_sub, eval_X, eval_one]
    set s : ℂ := Complex.sqrt (x ^ 2 - 1)
    have hs : s ^ 2 = x ^ 2 - 1 := ChebyshevFibonacci.complex_sqrt_sq (x ^ 2 - 1)
    have hs_ne : s ≠ 0 := by
      intro h0
      apply hx
      rw [← hs, h0]
      norm_num
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hs_ne)
    rw [ChebyshevFibonacci.two_mul_sqrt_mul_eval_chebyshevU_eq, ChebyshevFibonacci.alpha_def,
      ChebyshevFibonacci.beta_def]
    have hα : (x + s) ^ (n + 1) =
        ∑ j ∈ Finset.range (n + 2), s ^ j * x ^ (n + 1 - j) * ((n + 1).choose j : ℂ) := by
      rw [add_comm, add_pow]
    have hβ : (x - s) ^ (n + 1) =
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℂ) ^ j * s ^ j * x ^ (n + 1 - j) * ((n + 1).choose j : ℂ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hα, hβ, ← Finset.sum_sub_distrib]
    have hcomb :
        ∑ j ∈ Finset.range (n + 2),
          (s ^ j * x ^ (n + 1 - j) * ((n + 1).choose j : ℂ) -
            (-1 : ℂ) ^ j * s ^ j * x ^ (n + 1 - j) * ((n + 1).choose j : ℂ)) =
          ∑ k ∈ Finset.range (n / 2 + 1),
            (2 * s) * (((n + 1).choose (2 * k + 1) : ℂ) * (x ^ 2 - 1) ^ k * x ^ (n - 2 * k)) := by
      rw [sum_range_add_two_eq_sum_odd n _ fun k ↦ by
        simp only [pow_mul, neg_one_sq, one_pow]
        ring]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, hs]
      rw [show n + 1 - (2 * k + 1) = n - 2 * k from by omega]
      ring
    rw [hcomb, ← Finset.mul_sum]

/-- Explicit binomial sum expansion for Chebyshev polynomials of the second kind over any
commutative ring. -/
theorem chebyshevU_eq_sum_choose (R : Type*) [CommRing R] (n : ℕ) :
    Chebyshev.U R (n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C ((n + 1).choose (2 * k + 1) : R) * (X ^ 2 - 1) ^ k * X ^ (n - 2 * k) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (chebyshevU_int_eq_sum_choose n)
  simpa only [Chebyshev.map_U, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_natCast (Int.castRingHom R)] using h

/-- Explicit binomial sum expansion for `fibonacciPoly R n` when `1 ≤ n`. -/
theorem fibonacciPoly_eq_sum_range (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R n =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        C ((n - k - 1).choose k : R) * X ^ (n - 2 * k - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [fibonacciPoly_succ_eq_sum]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show m + 1 - k - 1 = m - k from by omega, show m + 1 - 2 * k - 1 = m - 2 * k from by omega]

/-! ### Even- and odd-index three-term recurrences -/

section CommRing

variable (R : Type*) [CommRing R]

private lemma chebyshevT_add_four (k : ℕ) :
    Chebyshev.T R (k + 4 : ℕ) =
      (4 * X ^ 2 - 2) * Chebyshev.T R (k + 2 : ℕ) - Chebyshev.T R (k : ℕ) := by
  have h1 := Chebyshev.T_add_two R ((k : ℤ) + 2)
  have h2 := Chebyshev.T_add_two R ((k : ℤ) + 1)
  have h3 := Chebyshev.T_add_two R (k : ℤ)
  rw [show ((k + 4 : ℕ) : ℤ) = (k : ℤ) + 4 from by omega,
    show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 from by omega]
  rw [show (k : ℤ) + 2 + 2 = (k : ℤ) + 4 from by ring,
    show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 from by ring] at h1
  rw [show (k : ℤ) + 1 + 2 = (k : ℤ) + 3 from by ring,
    show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 from by ring] at h2
  linear_combination h1 + 2 * X * h2 + h3

/-- Three-term recurrence for even-index Chebyshev polynomials of the first kind. -/
theorem chebyshevT_two_mul_add_four (n : ℕ) :
    Chebyshev.T R (2 * (n + 2) : ℕ) =
      (4 * X ^ 2 - 2) * Chebyshev.T R (2 * (n + 1) : ℕ) - Chebyshev.T R (2 * n : ℕ) := by
  simpa only [show 2 * (n + 2) = 2 * n + 4 from by omega,
    show 2 * (n + 1) = 2 * n + 2 from by omega] using chebyshevT_add_four R (2 * n)

/-- Three-term recurrence for odd-index Chebyshev polynomials of the first kind. -/
theorem chebyshevT_two_mul_add_five (n : ℕ) :
    Chebyshev.T R (2 * (n + 2) + 1 : ℕ) =
      (4 * X ^ 2 - 2) * Chebyshev.T R (2 * (n + 1) + 1 : ℕ) - Chebyshev.T R (2 * n + 1 : ℕ) := by
  simpa only [show 2 * (n + 2) + 1 = (2 * n + 1) + 4 from by omega,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 2 from by omega] using
      chebyshevT_add_four R (2 * n + 1)

private lemma chebyshevU_add_four (k : ℕ) :
    Chebyshev.U R (k + 4 : ℕ) =
      (4 * X ^ 2 - 2) * Chebyshev.U R (k + 2 : ℕ) - Chebyshev.U R (k : ℕ) := by
  have h1 := Chebyshev.U_add_two R ((k : ℤ) + 2)
  have h2 := Chebyshev.U_add_two R ((k : ℤ) + 1)
  have h3 := Chebyshev.U_add_two R (k : ℤ)
  rw [show ((k + 4 : ℕ) : ℤ) = (k : ℤ) + 4 from by omega,
    show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 from by omega]
  rw [show (k : ℤ) + 2 + 2 = (k : ℤ) + 4 from by ring,
    show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 from by ring] at h1
  rw [show (k : ℤ) + 1 + 2 = (k : ℤ) + 3 from by ring,
    show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 from by ring] at h2
  linear_combination h1 + 2 * X * h2 + h3

/-- Three-term recurrence for even-index Chebyshev polynomials of the second kind. -/
theorem chebyshevU_two_mul_add_four (n : ℕ) :
    Chebyshev.U R (2 * (n + 2) : ℕ) =
      (4 * X ^ 2 - 2) * Chebyshev.U R (2 * (n + 1) : ℕ) - Chebyshev.U R (2 * n : ℕ) := by
  simpa only [show 2 * (n + 2) = 2 * n + 4 from by omega,
    show 2 * (n + 1) = 2 * n + 2 from by omega] using chebyshevU_add_four R (2 * n)

/-- Three-term recurrence for odd-index Chebyshev polynomials of the second kind. -/
theorem chebyshevU_two_mul_add_five (n : ℕ) :
    Chebyshev.U R (2 * (n + 2) + 1 : ℕ) =
      (4 * X ^ 2 - 2) * Chebyshev.U R (2 * (n + 1) + 1 : ℕ) - Chebyshev.U R (2 * n + 1 : ℕ) := by
  simpa only [show 2 * (n + 2) + 1 = (2 * n + 1) + 4 from by omega,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 2 from by omega] using
      chebyshevU_add_four R (2 * n + 1)

private lemma fibonacciPoly_add_four (k : ℕ) :
    fibonacciPoly R (k + 4) = (X ^ 2 + 2) * fibonacciPoly R (k + 2) - fibonacciPoly R k := by
  have h1 := fibonacciPoly_add_two R (k + 2)
  have h2 := fibonacciPoly_add_two R (k + 1)
  have h3 := fibonacciPoly_add_two R k
  linear_combination h1 + X * h2 - h3

/-- Three-term recurrence for even-index Fibonacci polynomials. -/
theorem fibonacciPoly_two_mul_add_four (n : ℕ) :
    fibonacciPoly R (2 * (n + 2)) =
      (X ^ 2 + 2) * fibonacciPoly R (2 * (n + 1)) - fibonacciPoly R (2 * n) := by
  simpa only [show 2 * (n + 2) = 2 * n + 4 from by omega,
    show 2 * (n + 1) = 2 * n + 2 from by omega] using fibonacciPoly_add_four R (2 * n)

/-- Three-term recurrence for odd-index Fibonacci polynomials. -/
theorem fibonacciPoly_two_mul_add_five (n : ℕ) :
    fibonacciPoly R (2 * (n + 2) + 1) =
      (X ^ 2 + 2) * fibonacciPoly R (2 * (n + 1) + 1) - fibonacciPoly R (2 * n + 1) := by
  simpa only [show 2 * (n + 2) + 1 = (2 * n + 1) + 4 from by omega,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 2 from by omega] using
      fibonacciPoly_add_four R (2 * n + 1)

/-! ### Balancing and Lucas-balancing polynomials -/

/-- The sequence of balancing polynomials `B_n(X) ∈ R[X]` over a commutative ring `R`, defined
recursively by `B_0(X) = 0`, `B_1(X) = 1`, and `B_{n+2}(X) = 6 * X * B_{n+1}(X) - B_n(X)`. -/
noncomputable def balancingPoly : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * X * balancingPoly (n + 1) - balancingPoly n

/-- Unfolding lemma for `Polynomial.balancingPoly`. -/
theorem balancingPoly_def (n : ℕ) :
    balancingPoly R n = match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => 6 * X * balancingPoly R (k + 1) - balancingPoly R k := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- The zeroth balancing polynomial is `0`. -/
@[simp, grind =]
theorem balancingPoly_zero : balancingPoly R 0 = 0 := rfl

/-- The first balancing polynomial is `1`. -/
@[simp, grind =]
theorem balancingPoly_one : balancingPoly R 1 = 1 := rfl

/-- Three-term recurrence `B_{n+2}(X) = 6 * X * B_{n+1}(X) - B_n(X)` for balancing polynomials. -/
@[simp, grind =]
theorem balancingPoly_add_two (n : ℕ) :
    balancingPoly R (n + 2) = 6 * X * balancingPoly R (n + 1) - balancingPoly R n := rfl

/-- The second balancing polynomial is `6 * X`. -/
theorem balancingPoly_two : balancingPoly R 2 = 6 * X := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, balancingPoly_add_two, balancingPoly_one,
    balancingPoly_zero, mul_one, sub_zero]

/-- The sequence of Lucas-balancing polynomials `C_n(X) ∈ R[X]` over a commutative ring `R`,
defined recursively by `C_0(X) = 1`, `C_1(X) = 3 * X`, and
`C_{n+2}(X) = 6 * X * C_{n+1}(X) - C_n(X)`. -/
noncomputable def lucasBalancingPoly : ℕ → R[X]
  | 0 => 1
  | 1 => 3 * X
  | n + 2 => 6 * X * lucasBalancingPoly (n + 1) - lucasBalancingPoly n

/-- Unfolding lemma for `Polynomial.lucasBalancingPoly`. -/
theorem lucasBalancingPoly_def (n : ℕ) :
    lucasBalancingPoly R n = match n with
      | 0 => 1
      | 1 => 3 * X
      | k + 2 => 6 * X * lucasBalancingPoly R (k + 1) - lucasBalancingPoly R k := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- The zeroth Lucas-balancing polynomial is `1`. -/
@[simp, grind =]
theorem lucasBalancingPoly_zero : lucasBalancingPoly R 0 = 1 := rfl

/-- The first Lucas-balancing polynomial is `3 * X`. -/
@[simp, grind =]
theorem lucasBalancingPoly_one : lucasBalancingPoly R 1 = 3 * X := rfl

/-- Three-term recurrence `C_{n+2}(X) = 6 * X * C_{n+1}(X) - C_n(X)` for Lucas-balancing
polynomials. -/
@[simp, grind =]
theorem lucasBalancingPoly_add_two (n : ℕ) :
    lucasBalancingPoly R (n + 2) =
      6 * X * lucasBalancingPoly R (n + 1) - lucasBalancingPoly R n := rfl

/-- The second Lucas-balancing polynomial is `18 * X ^ 2 - 1`. -/
theorem lucasBalancingPoly_two : lucasBalancingPoly R 2 = 18 * X ^ 2 - 1 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, lucasBalancingPoly_add_two, lucasBalancingPoly_one,
    lucasBalancingPoly_zero]
  ring

end CommRing

/-- Mapping coefficients along a ring homomorphism preserves balancing polynomials. -/
@[simp]
theorem map_balancingPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (balancingPoly R n).map f = balancingPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1]

/-- Mapping coefficients along a ring homomorphism preserves Lucas-balancing polynomials. -/
@[simp]
theorem map_lucasBalancingPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (lucasBalancingPoly R n).map f = lucasBalancingPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1]

section CommRing

variable (R : Type*) [CommRing R]

/-- Bridge expressing `balancingPoly R (n + 1)` as `Chebyshev.U R n` evaluated at `3 * X`. -/
theorem balancingPoly_succ_eq_chebyshevU_comp (n : ℕ) :
    balancingPoly R (n + 1) = (Chebyshev.U R (n : ℤ)).comp (3 * X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, balancingPoly_two]
    simp only [Nat.cast_one, Chebyshev.U_one, mul_comp, ofNat_comp, X_comp]
    ring
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, balancingPoly_add_two]
    push_cast at ih1 ⊢
    rw [Chebyshev.U_add_two, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, ← ih0, ← ih1]
    ring

/-- Bridge expressing `balancingPoly R n` as `Chebyshev.U R (n - 1)` evaluated at `3 * X` for
`1 ≤ n`. -/
theorem balancingPoly_eq_chebyshevU_comp {n : ℕ} (hn : 1 ≤ n) :
    balancingPoly R n = (Chebyshev.U R ((n : ℤ) - 1)).comp (3 * X) := by
  cases n with
  | zero => omega
  | succ m => simpa using balancingPoly_succ_eq_chebyshevU_comp R m

/-- Bridge expressing `lucasBalancingPoly R n` as `Chebyshev.T R n` evaluated at `3 * X`. -/
theorem lucasBalancingPoly_eq_chebyshevT_comp (n : ℕ) :
    lucasBalancingPoly R n = (Chebyshev.T R (n : ℤ)).comp (3 * X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasBalancingPoly_add_two]
    push_cast at ih1 ⊢
    rw [Chebyshev.T_add_two, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, ← ih0, ← ih1]
    ring

end CommRing

/-! ### Concrete non-vacuity checks -/

section Examples

example : (Chebyshev.T ℂ (2 : ℤ)).eval (2 : ℂ) = 7 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, ChebyshevFibonacci.eval_chebyshevT_eq_binet,
    ChebyshevFibonacci.alpha_def, ChebyshevFibonacci.beta_def]
  have hsq : Complex.sqrt ((2 : ℂ) ^ 2 - 1) ^ 2 = 3 := by
    rw [ChebyshevFibonacci.complex_sqrt_sq]
    norm_num
  linear_combination hsq

example : Chebyshev.T ℤ (3 : ℤ) = 4 * X ^ 3 - 3 * X := by
  rw [show (3 : ℤ) = (3 : ℕ) from rfl, chebyshevT_eq_sum_choose]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

example : Chebyshev.U ℤ (2 : ℤ) = 4 * X ^ 2 - 1 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, chebyshevU_eq_sum_choose]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

example : (Chebyshev.U ℂ (2 : ℤ)).eval (2 : ℂ) = 15 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, ChebyshevFibonacci.eval_chebyshevU_eq_binet (by norm_num)]
  set s : ℂ := Complex.sqrt ((2 : ℂ) ^ 2 - 1)
  have hs_sq : s ^ 2 = 3 := by
    dsimp [s]
    rw [ChebyshevFibonacci.complex_sqrt_sq]
    norm_num
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0] at hs_sq
    norm_num at hs_sq
  rw [ChebyshevFibonacci.alpha_def, ChebyshevFibonacci.beta_def]
  change ((2 + s) ^ 3 - (2 - s) ^ 3) / (2 * s) = 15
  have hnum : (2 + s) ^ 3 - (2 - s) ^ 3 = 30 * s := by
    linear_combination 2 * s * hs_sq
  rw [hnum]
  field_simp [hs_ne]
  norm_num

example : fibonacciPoly ℤ 4 = X ^ 3 + 2 * X := by
  rw [fibonacciPoly_eq_sum_range ℤ (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

example : (fibonacciPoly ℂ 3).eval (1 : ℂ) = 2 := by
  rw [ChebyshevFibonacci.eval_fibonacciPoly_eq_binet (by norm_num)]
  set s : ℂ := Complex.sqrt ((1 : ℂ) ^ 2 + 4)
  have hs_sq : s ^ 2 = 5 := by
    dsimp [s]
    rw [ChebyshevFibonacci.complex_sqrt_sq]
    norm_num
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0] at hs_sq
    norm_num at hs_sq
  rw [ChebyshevFibonacci.rho_def, ChebyshevFibonacci.sigma_def]
  change (((1 + s) / 2) ^ 3 - ((1 - s) / 2) ^ 3) / s = 2
  have hnum : ((1 + s) / 2) ^ 3 - ((1 - s) / 2) ^ 3 = 2 * s := by
    linear_combination s * hs_sq / 4
  rw [hnum]
  field_simp [hs_ne]

example : balancingPoly ℤ 3 = 36 * X ^ 2 - 1 := by
  rw [balancingPoly_eq_chebyshevU_comp ℤ (by omega)]
  norm_num
  rw [Chebyshev.U_two, sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  ring

example : lucasBalancingPoly ℤ 2 = 18 * X ^ 2 - 1 := by
  rw [lucasBalancingPoly_eq_chebyshevT_comp]
  rw [show (2 : ℕ) = (2 : ℤ) from rfl, Chebyshev.T_two, sub_comp, mul_comp, pow_comp,
    ofNat_comp, X_comp, one_comp]
  ring

end Examples

end Polynomial

end Papers.arxiv_2103_08015
