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

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import Papers.arxiv_2103_08015.Preliminaries

/-!
# Specializations of Chebyshev and Fibonacci Polynomials

This module formalizes the Section 5 specializations connecting Chebyshev polynomials
`Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.U`, and Fibonacci polynomials
`Polynomial.fibonacciPoly` to `Nat.fib` and `Nat.lucas` at the arguments `x = 3 / 2`,
`x = Complex.I / 2`, `x = Real.sqrt 5 / 2`, `x = -Real.sqrt 5`, and `x = 4`, together with the
bridge `ChebyshevFibonacci.lucasV_one_neg_one_eq_lucas` and the multi-step `Nat.fib` /
`Nat.lucas` recurrence identities used in their proofs (`arXiv:2103.08015v1`).

## Main declarations

* `ChebyshevFibonacci.lucasV_one_neg_one_eq_lucas`: identification of
  `LinearRecurrence.lucasV 1 (-1)` with `Nat.lucas`.
* `ChebyshevFibonacci.fib_add_four`, `ChebyshevFibonacci.lucas_add_four`,
  `ChebyshevFibonacci.fib_add_six`, `ChebyshevFibonacci.lucas_add_six`,
  `ChebyshevFibonacci.fib_three_mul_add_six`, `ChebyshevFibonacci.lucas_three_mul_add_six`,
  `ChebyshevFibonacci.fib_add_eight`, `ChebyshevFibonacci.lucas_add_eight`,
  `ChebyshevFibonacci.fib_add_twelve`, `ChebyshevFibonacci.lucas_add_twelve`: multi-step recurrence
  identities for `Nat.fib` and `Nat.lucas`.
* `ChebyshevFibonacci.eval_chebyshevT_three_halves`,
  `ChebyshevFibonacci.eval_chebyshevU_three_halves`,
  `ChebyshevFibonacci.eval_fibonacciPoly_three_halves`,
  `ChebyshevFibonacci.eval_fibonacciPoly_three_halves_two_mul`,
  `ChebyshevFibonacci.eval_fibonacciPoly_three_halves_two_mul_add_one`: specializations at `3 / 2`.
* `ChebyshevFibonacci.eval_chebyshevT_I_div_two`, `ChebyshevFibonacci.eval_chebyshevU_I_div_two`:
  specializations at `Complex.I / 2`.
* `ChebyshevFibonacci.eval_chebyshevT_two_mul_sqrt_five_div_two`,
  `ChebyshevFibonacci.eval_chebyshevU_two_mul_sqrt_five_div_two`,
  `ChebyshevFibonacci.eval_chebyshevT_two_mul_add_one_sqrt_five_div_two`,
  `ChebyshevFibonacci.eval_chebyshevU_two_mul_add_one_sqrt_five_div_two`: specializations at
  `Real.sqrt 5 / 2`.
* `ChebyshevFibonacci.eval_chebyshevT_neg_sqrt_five_two_mul`,
  `ChebyshevFibonacci.eval_chebyshevT_neg_sqrt_five_two_mul_add_one`,
  `ChebyshevFibonacci.eval_chebyshevT_neg_sqrt_five`,
  `ChebyshevFibonacci.eval_chebyshevU_neg_sqrt_five_two_mul`,
  `ChebyshevFibonacci.eval_chebyshevU_neg_sqrt_five_two_mul_add_one`,
  `ChebyshevFibonacci.eval_chebyshevU_neg_sqrt_five`,
  `ChebyshevFibonacci.eval_fibonacciPoly_neg_sqrt_five_two_mul`,
  `ChebyshevFibonacci.eval_fibonacciPoly_neg_sqrt_five_two_mul_add_one`,
  `ChebyshevFibonacci.eval_fibonacciPoly_neg_sqrt_five`: specializations at `-Real.sqrt 5`.
* `ChebyshevFibonacci.two_mul_eval_fibonacciPoly_four`, `ChebyshevFibonacci.two_dvd_fib_three_mul`,
  `ChebyshevFibonacci.eval_fibonacciPoly_four`, `ChebyshevFibonacci.eval_fibonacciPoly_four_int`,
  `ChebyshevFibonacci.eval_chebyshevT_four`, `ChebyshevFibonacci.eval_chebyshevU_four`:
  specializations and binomial sum formulas at `4`.

## Source correspondence

* `main.tex` Section 5:
  * `` (line 421): `ChebyshevFibonacci.eval_chebyshevT_three_halves`,
    `ChebyshevFibonacci.eval_chebyshevU_three_halves` (with `x = 3 / 2` Fibonacci polynomial
    evaluations `ChebyshevFibonacci.eval_fibonacciPoly_three_halves`,
    `ChebyshevFibonacci.eval_fibonacciPoly_three_halves_two_mul`,
    `ChebyshevFibonacci.eval_fibonacciPoly_three_halves_two_mul_add_one` used for Corollary 9).
  * `` (line 422): `ChebyshevFibonacci.eval_chebyshevT_I_div_two`,
    `ChebyshevFibonacci.eval_chebyshevU_I_div_two`.
  * `` (line 425): `ChebyshevFibonacci.eval_chebyshevT_two_mul_sqrt_five_div_two`,
    `ChebyshevFibonacci.eval_chebyshevU_two_mul_sqrt_five_div_two`.
  * `` (line 426):
    `ChebyshevFibonacci.eval_chebyshevT_two_mul_add_one_sqrt_five_div_two`,
    `ChebyshevFibonacci.eval_chebyshevU_two_mul_add_one_sqrt_five_div_two`.
  * Lines 447–468 (`x = -\sqrt{5}`): `ChebyshevFibonacci.eval_chebyshevT_neg_sqrt_five`,
    `ChebyshevFibonacci.eval_chebyshevT_neg_sqrt_five_two_mul`,
    `ChebyshevFibonacci.eval_chebyshevT_neg_sqrt_five_two_mul_add_one`,
    `ChebyshevFibonacci.eval_chebyshevU_neg_sqrt_five`,
    `ChebyshevFibonacci.eval_chebyshevU_neg_sqrt_five_two_mul`,
    `ChebyshevFibonacci.eval_chebyshevU_neg_sqrt_five_two_mul_add_one`,
    `ChebyshevFibonacci.eval_fibonacciPoly_neg_sqrt_five`,
    `ChebyshevFibonacci.eval_fibonacciPoly_neg_sqrt_five_two_mul`,
    `ChebyshevFibonacci.eval_fibonacciPoly_neg_sqrt_five_two_mul_add_one`.
  * Lines 482 and 491–492 (`x = 4`): `ChebyshevFibonacci.two_mul_eval_fibonacciPoly_four`,
    `ChebyshevFibonacci.two_dvd_fib_three_mul`, `ChebyshevFibonacci.eval_fibonacciPoly_four`,
    `ChebyshevFibonacci.eval_fibonacciPoly_four_int`, `ChebyshevFibonacci.eval_chebyshevT_four`,
    `ChebyshevFibonacci.eval_chebyshevU_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_08015

namespace ChebyshevFibonacci

/-! ### Lucas–Fibonacci bridge and recurrence step identities -/

private lemma eq_of_orderTwo {R : Type*} [CommRing R] (p q : R) (u v : ℕ → R)
    (hu : ∀ n, u (n + 2) = p * u (n + 1) - q * u n)
    (hv : ∀ n, v (n + 2) = p * v (n + 1) - q * v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℕ) : u n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 => rw [hu n, hv n, ih0, ih1]

private lemma seq_add_four {a : ℕ → ℕ} (h : ∀ k, a (k + 2) = a k + a (k + 1)) (k : ℕ) :
    a (k + 4) + a k = 3 * a (k + 2) := by
  have h1 : a (k + 4) = a (k + 2) + a (k + 3) := h (k + 2)
  have h2 : a (k + 3) = a (k + 1) + a (k + 2) := h (k + 1)
  have h3 : a (k + 2) = a k + a (k + 1) := h k
  omega

private lemma seq_add_six {a : ℕ → ℕ} (h : ∀ k, a (k + 2) = a k + a (k + 1)) (k : ℕ) :
    a (k + 6) = 4 * a (k + 3) + a k := by
  have h1 : a (k + 6) = a (k + 4) + a (k + 5) := h (k + 4)
  have h2 : a (k + 5) = a (k + 3) + a (k + 4) := h (k + 3)
  have h3 : a (k + 4) = a (k + 2) + a (k + 3) := h (k + 2)
  have h4 : a (k + 3) = a (k + 1) + a (k + 2) := h (k + 1)
  have h5 : a (k + 2) = a k + a (k + 1) := h k
  omega

private lemma seq_add_eight {a : ℕ → ℕ} (h : ∀ k, a (k + 2) = a k + a (k + 1)) (k : ℕ) :
    a (k + 8) + a k = 7 * a (k + 4) := by
  have h1 : a (k + 8) + a (k + 4) = 3 * a (k + 6) := seq_add_four h (k + 4)
  have h2 : a (k + 6) + a (k + 2) = 3 * a (k + 4) := seq_add_four h (k + 2)
  have h3 : a (k + 4) + a k = 3 * a (k + 2) := seq_add_four h k
  omega

private lemma seq_add_twelve {a : ℕ → ℕ} (h : ∀ k, a (k + 2) = a k + a (k + 1)) (k : ℕ) :
    a (k + 12) + a k = 18 * a (k + 6) := by
  have h1 : a (k + 12) = 4 * a (k + 9) + a (k + 6) := seq_add_six h (k + 6)
  have h2 : a (k + 9) = 4 * a (k + 6) + a (k + 3) := seq_add_six h (k + 3)
  have h3 : a (k + 6) = 4 * a (k + 3) + a k := seq_add_six h k
  omega

/-- At `(p, q) = (1, -1)`, the Lucas sequence `LinearRecurrence.lucasV 1 (-1)` coincides with
`Nat.lucas` cast into `R`. -/
theorem lucasV_one_neg_one_eq_lucas {R : Type*} [CommRing R] (n : ℕ) :
    LinearRecurrence.lucasV (1 : R) (-1) n = (Nat.lucas n : R) := by
  refine eq_of_orderTwo (1 : R) (-1) (LinearRecurrence.lucasV (1 : R) (-1))
    (fun k ↦ (Nat.lucas k : R)) (LinearRecurrence.lucasV_add_two 1 (-1)) (fun k ↦ ?_)
    (by simp) (by simp) n
  rw [Nat.lucas_add_two]
  push_cast
  ring

/-- Step-`4` linear recurrence for `Nat.fib`: `fib (k + 4) + fib k = 3 * fib (k + 2)`. -/
theorem fib_add_four (k : ℕ) : Nat.fib (k + 4) + Nat.fib k = 3 * Nat.fib (k + 2) :=
  seq_add_four (fun _ ↦ Nat.fib_add_two) k

/-- Step-`4` linear recurrence for `Nat.lucas`: `lucas (k + 4) + lucas k = 3 * lucas (k + 2)`. -/
theorem lucas_add_four (k : ℕ) : Nat.lucas (k + 4) + Nat.lucas k = 3 * Nat.lucas (k + 2) :=
  seq_add_four Nat.lucas_add_two k

/-- Step-`6` linear recurrence for `Nat.fib`: `fib (k + 6) = 4 * fib (k + 3) + fib k`. -/
theorem fib_add_six (k : ℕ) : Nat.fib (k + 6) = 4 * Nat.fib (k + 3) + Nat.fib k :=
  seq_add_six (fun _ ↦ Nat.fib_add_two) k

/-- Step-`6` linear recurrence for `Nat.lucas`: `lucas (k + 6) = 4 * lucas (k + 3) + lucas k`. -/
theorem lucas_add_six (k : ℕ) : Nat.lucas (k + 6) = 4 * Nat.lucas (k + 3) + Nat.lucas k :=
  seq_add_six Nat.lucas_add_two k

/-- Step-`6` recurrence for `Nat.fib` at multiples of `3`. -/
theorem fib_three_mul_add_six (n : ℕ) :
    Nat.fib (3 * (n + 2)) = 4 * Nat.fib (3 * (n + 1)) + Nat.fib (3 * n) := by
  simpa only [show 3 * (n + 2) = 3 * n + 6 by omega,
    show 3 * (n + 1) = 3 * n + 3 by omega] using fib_add_six (3 * n)

/-- Step-`6` recurrence for `Nat.lucas` at multiples of `3`. -/
theorem lucas_three_mul_add_six (n : ℕ) :
    Nat.lucas (3 * (n + 2)) = 4 * Nat.lucas (3 * (n + 1)) + Nat.lucas (3 * n) := by
  simpa only [show 3 * (n + 2) = 3 * n + 6 by omega,
    show 3 * (n + 1) = 3 * n + 3 by omega] using lucas_add_six (3 * n)

/-- Step-`8` linear recurrence for `Nat.fib`: `fib (k + 8) + fib k = 7 * fib (k + 4)`. -/
theorem fib_add_eight (k : ℕ) : Nat.fib (k + 8) + Nat.fib k = 7 * Nat.fib (k + 4) :=
  seq_add_eight (fun _ ↦ Nat.fib_add_two) k

/-- Step-`8` linear recurrence for `Nat.lucas`: `lucas (k + 8) + lucas k = 7 * lucas (k + 4)`. -/
theorem lucas_add_eight (k : ℕ) : Nat.lucas (k + 8) + Nat.lucas k = 7 * Nat.lucas (k + 4) :=
  seq_add_eight Nat.lucas_add_two k

/-- Step-`12` linear recurrence for `Nat.fib`: `fib (k + 12) + fib k = 18 * fib (k + 6)`. -/
theorem fib_add_twelve (k : ℕ) : Nat.fib (k + 12) + Nat.fib k = 18 * Nat.fib (k + 6) :=
  seq_add_twelve (fun _ ↦ Nat.fib_add_two) k

/-- Step-`12` linear recurrence for `Nat.lucas`: `lucas (k + 12) + lucas k = 18 * lucas (k + 6)`.
-/
theorem lucas_add_twelve (k : ℕ) : Nat.lucas (k + 12) + Nat.lucas k = 18 * Nat.lucas (k + 6) :=
  seq_add_twelve Nat.lucas_add_two k

private lemma lucas_three : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

private lemma lucas_four : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three]

private lemma lucas_six : Nat.lucas 6 = 18 := by
  rw [show (6 : ℕ) = 0 + 6 from rfl, lucas_add_six 0, Nat.lucas_zero, lucas_three]

private lemma lucas_nine : Nat.lucas 9 = 76 := by
  rw [show (9 : ℕ) = 3 + 6 from rfl, lucas_add_six 3, lucas_six, lucas_three]

private lemma eval_chebyshevT_add_two {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.Chebyshev.T R ((n + 2 : ℕ) : ℤ)).eval x =
      2 * x * (Polynomial.Chebyshev.T R ((n + 1 : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.T R (n : ℤ)).eval x := by
  push_cast
  rw [Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

private lemma eval_chebyshevU_add_two {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.Chebyshev.U R ((n + 2 : ℕ) : ℤ)).eval x =
      2 * x * (Polynomial.Chebyshev.U R ((n + 1 : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.U R (n : ℤ)).eval x := by
  push_cast
  rw [Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

private lemma eval_fibonacciPoly_add_two {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.fibonacciPoly R (n + 2)).eval x =
      x * (Polynomial.fibonacciPoly R (n + 1)).eval x -
        (-1) * (Polynomial.fibonacciPoly R n).eval x := by
  rw [Polynomial.fibonacciPoly_add_two, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private lemma eval_chebyshevT_two_mul_add_four {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.Chebyshev.T R ((2 * (n + 2) : ℕ) : ℤ)).eval x =
      (4 * x ^ 2 - 2) * (Polynomial.Chebyshev.T R ((2 * (n + 1) : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.T R ((2 * n : ℕ) : ℤ)).eval x := by
  rw [Polynomial.chebyshevT_two_mul_add_four]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X]

private lemma eval_chebyshevT_two_mul_add_five {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.Chebyshev.T R ((2 * (n + 2) + 1 : ℕ) : ℤ)).eval x =
      (4 * x ^ 2 - 2) * (Polynomial.Chebyshev.T R ((2 * (n + 1) + 1 : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.T R ((2 * n + 1 : ℕ) : ℤ)).eval x := by
  rw [Polynomial.chebyshevT_two_mul_add_five]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X]

private lemma eval_chebyshevU_two_mul_add_four {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.Chebyshev.U R ((2 * (n + 2) : ℕ) : ℤ)).eval x =
      (4 * x ^ 2 - 2) * (Polynomial.Chebyshev.U R ((2 * (n + 1) : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.U R ((2 * n : ℕ) : ℤ)).eval x := by
  rw [Polynomial.chebyshevU_two_mul_add_four]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X]

private lemma eval_chebyshevU_two_mul_add_five {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.Chebyshev.U R ((2 * (n + 2) + 1 : ℕ) : ℤ)).eval x =
      (4 * x ^ 2 - 2) * (Polynomial.Chebyshev.U R ((2 * (n + 1) + 1 : ℕ) : ℤ)).eval x -
        (Polynomial.Chebyshev.U R ((2 * n + 1 : ℕ) : ℤ)).eval x := by
  rw [Polynomial.chebyshevU_two_mul_add_five]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X]

private lemma eval_fibonacciPoly_two_mul_add_four {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.fibonacciPoly R (2 * (n + 2))).eval x =
      (x ^ 2 + 2) * (Polynomial.fibonacciPoly R (2 * (n + 1))).eval x -
        (Polynomial.fibonacciPoly R (2 * n)).eval x := by
  rw [Polynomial.fibonacciPoly_two_mul_add_four]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X]

private lemma eval_fibonacciPoly_two_mul_add_five {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.fibonacciPoly R (2 * (n + 2) + 1)).eval x =
      (x ^ 2 + 2) * (Polynomial.fibonacciPoly R (2 * (n + 1) + 1)).eval x -
        (Polynomial.fibonacciPoly R (2 * n + 1)).eval x := by
  rw [Polynomial.fibonacciPoly_two_mul_add_five]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X]

/-! ### Evaluations at `x = 3 / 2` -/

private lemma fib_add_four_cast {R : Type*} [CommRing R] (r n : ℕ) :
    (Nat.fib (2 * (n + 2) + r) : R) =
      3 * (Nat.fib (2 * (n + 1) + r) : R) - (Nat.fib (2 * n + r) : R) := by
  have h := congrArg (Nat.cast (R := R)) (fib_add_four (2 * n + r))
  push_cast at h
  rw [show 2 * (n + 2) + r = 2 * n + r + 4 by omega,
    show 2 * (n + 1) + r = 2 * n + r + 2 by omega]
  linear_combination h

private lemma lucas_add_four_cast {R : Type*} [CommRing R] (r n : ℕ) :
    (Nat.lucas (2 * (n + 2) + r) : R) =
      3 * (Nat.lucas (2 * (n + 1) + r) : R) - (Nat.lucas (2 * n + r) : R) := by
  have h := congrArg (Nat.cast (R := R)) (lucas_add_four (2 * n + r))
  push_cast at h
  rw [show 2 * (n + 2) + r = 2 * n + r + 4 by omega,
    show 2 * (n + 1) + r = 2 * n + r + 2 by omega]
  linear_combination h

/-- Evaluation of the Chebyshev polynomial `T_n` at `3 / 2` over any field of characteristic zero:
`T_n(3 / 2) = L_{2n} / 2`. -/
theorem eval_chebyshevT_three_halves (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Polynomial.Chebyshev.T K (n : ℤ)).eval (3 / 2 : K) = (Nat.lucas (2 * n) : K) / 2 := by
  refine eq_of_orderTwo (3 : K) 1
    (fun k ↦ (Polynomial.Chebyshev.T K (k : ℤ)).eval (3 / 2 : K))
    (fun k ↦ (Nat.lucas (2 * k) : K) / 2) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ n
  · rw [eval_chebyshevT_add_two]
    ring
  · have hl := lucas_add_four_cast (R := K) 0 k
    simp only [add_zero] at hl
    rw [hl]
    ring
  · simp
  · simp

/-- Evaluation of the Chebyshev polynomial `U_n` at `3 / 2` over any field of characteristic zero:
`U_n(3 / 2) = F_{2n + 2}`. -/
theorem eval_chebyshevU_three_halves (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Polynomial.Chebyshev.U K (n : ℤ)).eval (3 / 2 : K) = (Nat.fib (2 * n + 2) : K) := by
  refine eq_of_orderTwo (3 : K) 1
    (fun k ↦ (Polynomial.Chebyshev.U K (k : ℤ)).eval (3 / 2 : K))
    (fun k ↦ (Nat.fib (2 * k + 2) : K)) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ n
  · rw [eval_chebyshevU_add_two]
    ring
  · rw [fib_add_four_cast (R := K) 2 k]
    ring
  · simp
  · simp [show Nat.fib 4 = 3 by decide]
    norm_num

/-- Closed-form evaluation of the Fibonacci polynomial `F_n` at `3 / 2` over any field of
characteristic zero: `F_n(3 / 2) = (2 / 5) * (2 ^ n - (-1 / 2) ^ n)`. -/
theorem eval_fibonacciPoly_three_halves (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Polynomial.fibonacciPoly K n).eval (3 / 2 : K) =
      (2 / 5 : K) * ((2 : K) ^ n - (-(1 / 2 : K)) ^ n) := by
  refine eq_of_orderTwo (3 / 2 : K) (-1)
    (fun k ↦ (Polynomial.fibonacciPoly K k).eval (3 / 2 : K))
    (fun k ↦ (2 / 5 : K) * ((2 : K) ^ k - (-(1 / 2 : K)) ^ k))
    (eval_fibonacciPoly_add_two (3 / 2 : K)) (fun k ↦ ?_) (by simp) (by simp; norm_num) n
  ring

/-- Even-index specialization of `eval_fibonacciPoly_three_halves`:
`F_{2m}(3 / 2) = (2 / 5) * (4 ^ m - (4 ^ m)⁻¹)`. -/
theorem eval_fibonacciPoly_three_halves_two_mul (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (Polynomial.fibonacciPoly K (2 * m)).eval (3 / 2 : K) =
      (2 / 5 : K) * ((4 : K) ^ m - ((4 : K) ^ m)⁻¹) := by
  rw [eval_fibonacciPoly_three_halves, pow_mul, pow_mul]
  have h1 : (2 : K) ^ 2 = 4 := by norm_num
  have h2 : (-(1 / 2 : K)) ^ 2 = (4 : K)⁻¹ := by norm_num
  rw [h1, h2, inv_pow]

/-- Odd-index specialization of `eval_fibonacciPoly_three_halves`:
`F_{2m + 1}(3 / 2) = (2 / 5) * (2 * 4 ^ m + (4 ^ m)⁻¹ / 2)`. -/
theorem eval_fibonacciPoly_three_halves_two_mul_add_one (K : Type*) [Field K] [CharZero K]
    (m : ℕ) :
    (Polynomial.fibonacciPoly K (2 * m + 1)).eval (3 / 2 : K) =
      (2 / 5 : K) * (2 * (4 : K) ^ m + ((4 : K) ^ m)⁻¹ / 2) := by
  rw [eval_fibonacciPoly_three_halves, pow_succ, pow_succ, pow_mul, pow_mul]
  have h1 : (2 : K) ^ 2 = 4 := by norm_num
  have h2 : (-(1 / 2 : K)) ^ 2 = (4 : K)⁻¹ := by norm_num
  rw [h1, h2, inv_pow]
  ring

/-! ### Evaluations at `x = Complex.I / 2` -/

/-- Evaluation of the Chebyshev polynomial `T_n` at `i / 2` in `ℂ`:
`T_n(i / 2) = (i ^ n / 2) * L_n`. -/
theorem eval_chebyshevT_I_div_two (n : ℕ) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (Complex.I / 2) =
      Complex.I ^ n / 2 * (Nat.lucas n : ℂ) := by
  refine eq_of_orderTwo Complex.I 1
    (fun k ↦ (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (Complex.I / 2))
    (fun k ↦ Complex.I ^ k / 2 * (Nat.lucas k : ℂ)) (fun k ↦ ?_) (fun k ↦ ?_)
    (by simp) (by simp) n
  · rw [eval_chebyshevT_add_two]
    ring
  · rw [Nat.lucas_add_two]
    push_cast
    linear_combination (Complex.I ^ k * (Nat.lucas k : ℂ) / 2) * Complex.I_sq

/-- Evaluation of the Chebyshev polynomial `U_n` at `i / 2` in `ℂ`:
`U_n(i / 2) = i ^ n * F_{n + 1}`. -/
theorem eval_chebyshevU_I_div_two (n : ℕ) :
    (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (Complex.I / 2) =
      Complex.I ^ n * (Nat.fib (n + 1) : ℂ) := by
  refine eq_of_orderTwo Complex.I 1
    (fun k ↦ (Polynomial.Chebyshev.U ℂ (k : ℤ)).eval (Complex.I / 2))
    (fun k ↦ Complex.I ^ k * (Nat.fib (k + 1) : ℂ)) (fun k ↦ ?_) (fun k ↦ ?_)
    (by simp) (by simp; ring) n
  · rw [eval_chebyshevU_add_two]
    ring
  · rw [Nat.fib_add_two]
    push_cast
    linear_combination (Complex.I ^ k * (Nat.fib (k + 1) : ℂ)) * Complex.I_sq

/-! ### Evaluations at `x = Real.sqrt 5 / 2` -/

private lemma four_mul_sq_sqrt_five_div_two_sub_two :
    4 * (Real.sqrt 5 / 2) ^ 2 - 2 = 3 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  linear_combination hs

/-- Even-index evaluation of the Chebyshev polynomial `T_{2n}` at `√5 / 2` in `ℝ`:
`T_{2n}(√5 / 2) = L_{2n} / 2`. -/
theorem eval_chebyshevT_two_mul_sqrt_five_div_two (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) =
      (Nat.lucas (2 * n) : ℝ) / 2 := by
  refine eq_of_orderTwo (3 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (Real.sqrt 5 / 2))
    (fun k ↦ (Nat.lucas (2 * k) : ℝ) / 2) (fun k ↦ ?_) (fun k ↦ ?_) (by simp) ?_ n
  · rw [eval_chebyshevT_two_mul_add_four, four_mul_sq_sqrt_five_div_two_sub_two, one_mul]
  · have hl := lucas_add_four_cast (R := ℝ) 0 k
    simp only [add_zero] at hl
    rw [hl]
    ring
  · simp only [mul_one, Nat.cast_ofNat, Polynomial.Chebyshev.T_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.lucas_two]
    linear_combination (1 / 2 : ℝ) * Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)

/-- Even-index evaluation of the Chebyshev polynomial `U_{2n}` at `√5 / 2` in `ℝ`:
`U_{2n}(√5 / 2) = L_{2n + 1}`. -/
theorem eval_chebyshevU_two_mul_sqrt_five_div_two (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ ((2 * n : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) =
      (Nat.lucas (2 * n + 1) : ℝ) := by
  refine eq_of_orderTwo (3 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.U ℝ ((2 * k : ℕ) : ℤ)).eval (Real.sqrt 5 / 2))
    (fun k ↦ (Nat.lucas (2 * k + 1) : ℝ)) (fun k ↦ ?_) (fun k ↦ ?_) (by simp) ?_ n
  · rw [eval_chebyshevU_two_mul_add_four, four_mul_sq_sqrt_five_div_two_sub_two, one_mul]
  · rw [lucas_add_four_cast (R := ℝ) 1 k]
    ring
  · rw [show 2 * 1 + 1 = 3 from rfl, lucas_three]
    simp only [mul_one, Nat.cast_ofNat, Polynomial.Chebyshev.U_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)

/-- Odd-index evaluation of the Chebyshev polynomial `T_{2n + 1}` at `√5 / 2` in `ℝ`:
`T_{2n + 1}(√5 / 2) = (√5 / 2) * F_{2n + 1}`. -/
theorem eval_chebyshevT_two_mul_add_one_sqrt_five_div_two (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) =
      Real.sqrt 5 / 2 * (Nat.fib (2 * n + 1) : ℝ) := by
  refine eq_of_orderTwo (3 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2))
    (fun k ↦ Real.sqrt 5 / 2 * (Nat.fib (2 * k + 1) : ℝ))
    (fun k ↦ ?_) (fun k ↦ ?_) (by simp) ?_ n
  · rw [eval_chebyshevT_two_mul_add_five, four_mul_sq_sqrt_five_div_two_sub_two, one_mul]
  · rw [fib_add_four_cast (R := ℝ) 1 k]
    ring
  · have hT3 : (Polynomial.Chebyshev.T ℝ ((2 * 1 + 1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) =
        Real.sqrt 5 * ((Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2)) -
          (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) := by
      have h := eval_chebyshevT_add_two (Real.sqrt 5 / 2) 1 (R := ℝ)
      linear_combination h
    rw [hT3, eval_chebyshevT_two_mul_sqrt_five_div_two 1, show 2 * 1 + 1 = 3 from rfl,
      show Nat.fib 3 = 2 by decide]
    simp
    ring

/-- Odd-index evaluation of the Chebyshev polynomial `U_{2n + 1}` at `√5 / 2` in `ℝ`:
`U_{2n + 1}(√5 / 2) = √5 * F_{2n + 2}`. -/
theorem eval_chebyshevU_two_mul_add_one_sqrt_five_div_two (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ ((2 * n + 1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) =
      Real.sqrt 5 * (Nat.fib (2 * n + 2) : ℝ) := by
  refine eq_of_orderTwo (3 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.U ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2))
    (fun k ↦ Real.sqrt 5 * (Nat.fib (2 * k + 2) : ℝ))
    (fun k ↦ ?_) (fun k ↦ ?_) (by simp; ring) ?_ n
  · rw [eval_chebyshevU_two_mul_add_five, four_mul_sq_sqrt_five_div_two_sub_two, one_mul]
  · rw [fib_add_four_cast (R := ℝ) 2 k]
    ring
  · have hU3 : (Polynomial.Chebyshev.U ℝ ((2 * 1 + 1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) =
        Real.sqrt 5 * ((Polynomial.Chebyshev.U ℝ ((2 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2)) -
          (Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ)).eval (Real.sqrt 5 / 2) := by
      have h := eval_chebyshevU_add_two (Real.sqrt 5 / 2) 1 (R := ℝ)
      linear_combination h
    rw [hU3, eval_chebyshevU_two_mul_sqrt_five_div_two 1, show 2 * 1 + 1 = 3 from rfl, lucas_three,
      show Nat.fib (2 * 1 + 2) = 3 by decide]
    simp
    ring

/-! ### Evaluations at `x = -Real.sqrt 5` -/

private lemma four_mul_sq_neg_sqrt_five_sub_two :
    4 * (-Real.sqrt 5) ^ 2 - 2 = 18 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  linear_combination 4 * hs

private lemma sq_neg_sqrt_five_add_two : (-Real.sqrt 5) ^ 2 + 2 = 7 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  linear_combination hs

private lemma fib_add_twelve_cast {R : Type*} [CommRing R] (r n : ℕ) :
    (Nat.fib (6 * (n + 2) + r) : R) =
      18 * (Nat.fib (6 * (n + 1) + r) : R) - (Nat.fib (6 * n + r) : R) := by
  have h := congrArg (Nat.cast (R := R)) (fib_add_twelve (6 * n + r))
  push_cast at h
  rw [show 6 * (n + 2) + r = 6 * n + r + 12 by omega,
    show 6 * (n + 1) + r = 6 * n + r + 6 by omega]
  linear_combination h

private lemma lucas_add_twelve_cast {R : Type*} [CommRing R] (r n : ℕ) :
    (Nat.lucas (6 * (n + 2) + r) : R) =
      18 * (Nat.lucas (6 * (n + 1) + r) : R) - (Nat.lucas (6 * n + r) : R) := by
  have h := congrArg (Nat.cast (R := R)) (lucas_add_twelve (6 * n + r))
  push_cast at h
  rw [show 6 * (n + 2) + r = 6 * n + r + 12 by omega,
    show 6 * (n + 1) + r = 6 * n + r + 6 by omega]
  linear_combination h

private lemma fib_add_eight_cast {R : Type*} [CommRing R] (r n : ℕ) :
    (Nat.fib (4 * (n + 2) + r) : R) =
      7 * (Nat.fib (4 * (n + 1) + r) : R) - (Nat.fib (4 * n + r) : R) := by
  have h := congrArg (Nat.cast (R := R)) (fib_add_eight (4 * n + r))
  push_cast at h
  rw [show 4 * (n + 2) + r = 4 * n + r + 8 by omega,
    show 4 * (n + 1) + r = 4 * n + r + 4 by omega]
  linear_combination h

private lemma lucas_add_eight_cast {R : Type*} [CommRing R] (r n : ℕ) :
    (Nat.lucas (4 * (n + 2) + r) : R) =
      7 * (Nat.lucas (4 * (n + 1) + r) : R) - (Nat.lucas (4 * n + r) : R) := by
  have h := congrArg (Nat.cast (R := R)) (lucas_add_eight (4 * n + r))
  push_cast at h
  rw [show 4 * (n + 2) + r = 4 * n + r + 8 by omega,
    show 4 * (n + 1) + r = 4 * n + r + 4 by omega]
  linear_combination h

/-- Even-index evaluation of the Chebyshev polynomial `T_{2m}` at `-√5` in `ℝ`:
`T_{2m}(-√5) = L_{6m} / 2`. -/
theorem eval_chebyshevT_neg_sqrt_five_two_mul (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval (-Real.sqrt 5) =
      (Nat.lucas (6 * m) : ℝ) / 2 := by
  refine eq_of_orderTwo (18 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (-Real.sqrt 5))
    (fun k ↦ (Nat.lucas (6 * k) : ℝ) / 2) (fun k ↦ ?_) (fun k ↦ ?_) (by simp) ?_ m
  · rw [eval_chebyshevT_two_mul_add_four, four_mul_sq_neg_sqrt_five_sub_two, one_mul]
  · have hl := lucas_add_twelve_cast (R := ℝ) 0 k
    simp only [add_zero] at hl
    rw [hl]
    ring
  · simp only [mul_one, Nat.cast_ofNat, Polynomial.Chebyshev.T_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, lucas_six]
    linear_combination 2 * Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)

/-- Odd-index evaluation of the Chebyshev polynomial `T_{2m + 1}` at `-√5` in `ℝ`:
`T_{2m + 1}(-√5) = -(√5 / 2) * F_{6m + 3}`. -/
theorem eval_chebyshevT_neg_sqrt_five_two_mul_add_one (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval (-Real.sqrt 5) =
      -(Real.sqrt 5 / 2) * (Nat.fib (6 * m + 3) : ℝ) := by
  refine eq_of_orderTwo (18 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (-Real.sqrt 5))
    (fun k ↦ -(Real.sqrt 5 / 2) * (Nat.fib (6 * k + 3) : ℝ))
    (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ m
  · rw [eval_chebyshevT_two_mul_add_five, four_mul_sq_neg_sqrt_five_sub_two, one_mul]
  · rw [fib_add_twelve_cast (R := ℝ) 3 k]
    ring
  · simp [show Nat.fib 3 = 2 by decide]
  · have hT3 : (Polynomial.Chebyshev.T ℝ ((2 * 1 + 1 : ℕ) : ℤ)).eval (-Real.sqrt 5) =
        (-2 * Real.sqrt 5) * ((Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval (-Real.sqrt 5)) -
          (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval (-Real.sqrt 5) := by
      have h := eval_chebyshevT_add_two (-Real.sqrt 5) 1 (R := ℝ)
      linear_combination h
    rw [hT3, eval_chebyshevT_neg_sqrt_five_two_mul 1, show 6 * 1 = 6 by rfl, lucas_six,
      show Nat.fib (6 * 1 + 3) = 34 by decide]
    simp
    ring

/-- Piecewise evaluation of the Chebyshev polynomial `T_n` at `-√5` in `ℝ`:
`L_{3n} / 2` for even `n`, and `-(√5 / 2) * F_{3n}` for odd `n`. -/
theorem eval_chebyshevT_neg_sqrt_five (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (-Real.sqrt 5) =
      if Even n then (Nat.lucas (3 * n) : ℝ) / 2
      else -(Real.sqrt 5 / 2) * (Nat.fib (3 * n) : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte, eval_chebyshevT_neg_sqrt_five_two_mul,
      show 3 * (2 * m) = 6 * m by omega]
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte,
      eval_chebyshevT_neg_sqrt_five_two_mul_add_one, show 3 * (2 * m + 1) = 6 * m + 3 by omega]

/-- Even-index evaluation of the Chebyshev polynomial `U_{2m}` at `-√5` in `ℝ`:
`U_{2m}(-√5) = L_{6m + 3} / 4`. -/
theorem eval_chebyshevU_neg_sqrt_five_two_mul (m : ℕ) :
    (Polynomial.Chebyshev.U ℝ ((2 * m : ℕ) : ℤ)).eval (-Real.sqrt 5) =
      (Nat.lucas (6 * m + 3) : ℝ) / 4 := by
  refine eq_of_orderTwo (18 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.U ℝ ((2 * k : ℕ) : ℤ)).eval (-Real.sqrt 5))
    (fun k ↦ (Nat.lucas (6 * k + 3) : ℝ) / 4) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ m
  · rw [eval_chebyshevU_two_mul_add_four, four_mul_sq_neg_sqrt_five_sub_two, one_mul]
  · rw [lucas_add_twelve_cast (R := ℝ) 3 k]
    ring
  · rw [show 6 * 0 + 3 = 3 from rfl, lucas_three]
    simp
  · rw [show 6 * 1 + 3 = 9 from rfl, lucas_nine]
    simp only [mul_one, Nat.cast_ofNat, Polynomial.Chebyshev.U_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    linear_combination 4 * Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)

/-- Odd-index evaluation of the Chebyshev polynomial `U_{2m + 1}` at `-√5` in `ℝ`:
`U_{2m + 1}(-√5) = -(√5 / 4) * F_{6m + 6}`. -/
theorem eval_chebyshevU_neg_sqrt_five_two_mul_add_one (m : ℕ) :
    (Polynomial.Chebyshev.U ℝ ((2 * m + 1 : ℕ) : ℤ)).eval (-Real.sqrt 5) =
      -(Real.sqrt 5 / 4) * (Nat.fib (6 * m + 6) : ℝ) := by
  refine eq_of_orderTwo (18 : ℝ) 1
    (fun k ↦ (Polynomial.Chebyshev.U ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (-Real.sqrt 5))
    (fun k ↦ -(Real.sqrt 5 / 4) * (Nat.fib (6 * k + 6) : ℝ))
    (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ m
  · rw [eval_chebyshevU_two_mul_add_five, four_mul_sq_neg_sqrt_five_sub_two, one_mul]
  · rw [fib_add_twelve_cast (R := ℝ) 6 k]
    ring
  · simp [show Nat.fib 6 = 8 by decide]
    ring
  · have hU3 : (Polynomial.Chebyshev.U ℝ ((2 * 1 + 1 : ℕ) : ℤ)).eval (-Real.sqrt 5) =
        (-2 * Real.sqrt 5) * ((Polynomial.Chebyshev.U ℝ ((2 : ℕ) : ℤ)).eval (-Real.sqrt 5)) -
          (Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ)).eval (-Real.sqrt 5) := by
      have h := eval_chebyshevU_add_two (-Real.sqrt 5) 1 (R := ℝ)
      linear_combination h
    rw [hU3, eval_chebyshevU_neg_sqrt_five_two_mul 1, show 6 * 1 + 3 = 9 from rfl, lucas_nine,
      show Nat.fib (6 * 1 + 6) = 144 by decide]
    simp
    ring

/-- Piecewise evaluation of the Chebyshev polynomial `U_n` at `-√5` in `ℝ`:
`L_{3n + 3} / 4` for even `n`, and `-(√5 / 4) * F_{3n + 3}` for odd `n`. -/
theorem eval_chebyshevU_neg_sqrt_five (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (-Real.sqrt 5) =
      if Even n then (Nat.lucas (3 * n + 3) : ℝ) / 4
      else -(Real.sqrt 5 / 4) * (Nat.fib (3 * n + 3) : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte, eval_chebyshevU_neg_sqrt_five_two_mul,
      show 3 * (2 * m) + 3 = 6 * m + 3 by omega]
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte,
      eval_chebyshevU_neg_sqrt_five_two_mul_add_one, show 3 * (2 * m + 1) + 3 = 6 * m + 6 by omega]

/-- Even-index evaluation of the Fibonacci polynomial `F_{2m}` at `-√5` in `ℝ`:
`F_{2m}(-√5) = -(√5 / 3) * F_{4m}`. -/
theorem eval_fibonacciPoly_neg_sqrt_five_two_mul (m : ℕ) :
    (Polynomial.fibonacciPoly ℝ (2 * m)).eval (-Real.sqrt 5) =
      -(Real.sqrt 5 / 3) * (Nat.fib (4 * m) : ℝ) := by
  refine eq_of_orderTwo (7 : ℝ) 1
    (fun k ↦ (Polynomial.fibonacciPoly ℝ (2 * k)).eval (-Real.sqrt 5))
    (fun k ↦ -(Real.sqrt 5 / 3) * (Nat.fib (4 * k) : ℝ))
    (fun k ↦ ?_) (fun k ↦ ?_) (by simp) ?_ m
  · rw [eval_fibonacciPoly_two_mul_add_four, sq_neg_sqrt_five_add_two, one_mul]
  · have hf := fib_add_eight_cast (R := ℝ) 0 k
    simp only [add_zero] at hf
    rw [hf]
    ring
  · rw [show 2 * 1 = 2 from rfl, Polynomial.fibonacciPoly_two, show 4 * 1 = 4 from rfl,
      show Nat.fib 4 = 3 by decide]
    simp

/-- Odd-index evaluation of the Fibonacci polynomial `F_{2m + 1}` at `-√5` in `ℝ`:
`F_{2m + 1}(-√5) = L_{4m + 2} / 3`. -/
theorem eval_fibonacciPoly_neg_sqrt_five_two_mul_add_one (m : ℕ) :
    (Polynomial.fibonacciPoly ℝ (2 * m + 1)).eval (-Real.sqrt 5) =
      (Nat.lucas (4 * m + 2) : ℝ) / 3 := by
  refine eq_of_orderTwo (7 : ℝ) 1
    (fun k ↦ (Polynomial.fibonacciPoly ℝ (2 * k + 1)).eval (-Real.sqrt 5))
    (fun k ↦ (Nat.lucas (4 * k + 2) : ℝ) / 3) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ m
  · rw [eval_fibonacciPoly_two_mul_add_five, sq_neg_sqrt_five_add_two, one_mul]
  · rw [lucas_add_eight_cast (R := ℝ) 2 k]
    ring
  · rw [show 4 * 0 + 2 = 2 from rfl, Nat.lucas_two]
    simp
  · rw [show 2 * 1 + 1 = 3 from rfl, Polynomial.fibonacciPoly_three,
      show 4 * 1 + 2 = 6 from rfl, lucas_six]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)

/-- Piecewise evaluation of the Fibonacci polynomial `F_n` at `-√5` in `ℝ`:
`-(√5 / 3) * F_{2n}` for even `n`, and `L_{2n} / 3` for odd `n`. -/
theorem eval_fibonacciPoly_neg_sqrt_five (n : ℕ) :
    (Polynomial.fibonacciPoly ℝ n).eval (-Real.sqrt 5) =
      if Even n then -(Real.sqrt 5 / 3) * (Nat.fib (2 * n) : ℝ)
      else (Nat.lucas (2 * n) : ℝ) / 3 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte, eval_fibonacciPoly_neg_sqrt_five_two_mul,
      show 2 * (2 * m) = 4 * m by omega]
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte,
      eval_fibonacciPoly_neg_sqrt_five_two_mul_add_one, show 2 * (2 * m + 1) = 4 * m + 2 by omega]

/-! ### Evaluations at `x = 4` -/

/-- Cleared-denominator identity for the Fibonacci polynomial at `4` over any commutative ring `R`:
`2 * F_n(4) = F_{3n}`. -/
theorem two_mul_eval_fibonacciPoly_four (R : Type*) [CommRing R] (n : ℕ) :
    2 * (Polynomial.fibonacciPoly R n).eval 4 = (Nat.fib (3 * n) : R) := by
  refine eq_of_orderTwo (4 : R) (-1)
    (fun k ↦ 2 * (Polynomial.fibonacciPoly R k).eval 4)
    (fun k ↦ (Nat.fib (3 * k) : R)) (fun k ↦ ?_) (fun k ↦ ?_) (by simp)
    (by simp [show Nat.fib 3 = 2 by decide]) n
  · rw [eval_fibonacciPoly_add_two]
    ring
  · have hf := congrArg (Nat.cast (R := R)) (fib_three_mul_add_six k)
    push_cast at hf
    rw [hf]
    ring

/-- Every Fibonacci number with index divisible by `3` is even. -/
theorem two_dvd_fib_three_mul (n : ℕ) : 2 ∣ Nat.fib (3 * n) :=
  Int.natCast_dvd_natCast.mp
    ⟨(Polynomial.fibonacciPoly ℤ n).eval 4, (two_mul_eval_fibonacciPoly_four ℤ n).symm⟩

/-- Evaluation of the Fibonacci polynomial `F_n` at `4` over any field of characteristic zero:
`F_n(4) = F_{3n} / 2`. -/
theorem eval_fibonacciPoly_four (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Polynomial.fibonacciPoly K n).eval (4 : K) = (Nat.fib (3 * n) : K) / 2 := by
  rw [eq_div_iff (two_ne_zero' K), mul_comm, two_mul_eval_fibonacciPoly_four K n]

/-- Integer evaluation of the Fibonacci polynomial `F_n` at `4`: `F_n(4) = F_{3n} / 2`. -/
theorem eval_fibonacciPoly_four_int (n : ℕ) :
    (Polynomial.fibonacciPoly ℤ n).eval 4 = (Nat.fib (3 * n) / 2 : ℤ) := by
  have hdvd : (2 : ℤ) ∣ (Nat.fib (3 * n) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (two_dvd_fib_three_mul n)
  apply mul_left_cancel₀ (two_ne_zero' ℤ)
  rw [two_mul_eval_fibonacciPoly_four ℤ n, Int.mul_ediv_cancel' hdvd]

private lemma four_pow_mul_fifteen_div_sixteen_pow (K : Type*) [Field K] [CharZero K]
    {n j : ℕ} (hj : 2 * j ≤ n) (c : K) :
    c * ((4 : K) ^ 2 - 1) ^ j * (4 : K) ^ (n - 2 * j) =
      (4 : K) ^ n * (c * (15 / 16 : K) ^ j) := by
  have h15 : (4 : K) ^ 2 - 1 = 16 * (15 / 16 : K) := by norm_num
  have hpow : (4 : K) ^ n = (4 : K) ^ (n - 2 * j) * (16 : K) ^ j := by
    rw [show (16 : K) = (4 : K) ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel hj]
  rw [h15, mul_pow, hpow]
  ring

/-- Binomial sum evaluation of the Chebyshev polynomial `T_n` at `4` over any field of
characteristic zero: `T_n(4) = 4 ^ n * ∑ j ∈ range (n / 2 + 1), n.choose (2 * j) * (15 / 16) ^ j`.
-/
theorem eval_chebyshevT_four (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Polynomial.Chebyshev.T K (n : ℤ)).eval (4 : K) =
      (4 : K) ^ n * ∑ j ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * j) : K) * (15 / 16 : K) ^ j := by
  rw [Polynomial.chebyshevT_eq_sum_choose, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  exact four_pow_mul_fifteen_div_sixteen_pow K (by omega) _

/-- Binomial sum evaluation of the Chebyshev polynomial `U_n` at `4` over any field of
characteristic zero:
`U_n(4) = 4 ^ n * ∑ j ∈ range (n / 2 + 1), (n + 1).choose (2 * j + 1) * (15 / 16) ^ j`. -/
theorem eval_chebyshevU_four (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Polynomial.Chebyshev.U K (n : ℤ)).eval (4 : K) =
      (4 : K) ^ n * ∑ j ∈ Finset.range (n / 2 + 1),
        ((n + 1).choose (2 * j + 1) : K) * (15 / 16 : K) ^ j := by
  rw [Polynomial.chebyshevU_eq_sum_choose, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  exact four_pow_mul_fifteen_div_sixteen_pow K (by omega) _

/-! ### Concrete small-`n` sanity checks -/

section Examples

example : (Polynomial.Chebyshev.T ℚ (2 : ℤ)).eval (3 / 2 : ℚ) = 7 / 2 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, eval_chebyshevT_three_halves]
  norm_num [lucas_four]

example : (Polynomial.Chebyshev.U ℚ (2 : ℤ)).eval (3 / 2 : ℚ) = 8 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, eval_chebyshevU_three_halves]
  norm_num [show Nat.fib 6 = 8 by decide]

example : (Polynomial.fibonacciPoly ℚ 3).eval (3 / 2 : ℚ) = 13 / 4 := by
  rw [eval_fibonacciPoly_three_halves_two_mul_add_one ℚ 1]
  norm_num

example : (Polynomial.Chebyshev.T ℂ (3 : ℤ)).eval (Complex.I / 2) = -(2 * Complex.I) := by
  rw [show (3 : ℤ) = (3 : ℕ) from rfl, eval_chebyshevT_I_div_two]
  rw [lucas_three, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]
  norm_num
  ring

example : (Polynomial.Chebyshev.U ℂ (2 : ℤ)).eval (Complex.I / 2) = -2 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, eval_chebyshevU_I_div_two]
  rw [show Nat.fib 3 = 2 by decide, Complex.I_sq]
  norm_num

example : (Polynomial.Chebyshev.T ℝ (3 : ℤ)).eval (Real.sqrt 5 / 2) = Real.sqrt 5 := by
  rw [show (3 : ℤ) = ((2 * 1 + 1 : ℕ) : ℤ) from rfl,
    eval_chebyshevT_two_mul_add_one_sqrt_five_div_two]
  norm_num [show Nat.fib 3 = 2 by decide]

example : (Polynomial.Chebyshev.T ℝ (3 : ℤ)).eval (-Real.sqrt 5) = -(17 * Real.sqrt 5) := by
  rw [show (3 : ℤ) = (3 : ℕ) from rfl, eval_chebyshevT_neg_sqrt_five]
  norm_num [show ¬ Even 3 by decide, show Nat.fib 9 = 34 by decide]
  ring

example : (Polynomial.fibonacciPoly ℝ 4).eval (-Real.sqrt 5) = -(7 * Real.sqrt 5) := by
  rw [eval_fibonacciPoly_neg_sqrt_five]
  norm_num [show Even 4 by decide, show Nat.fib 8 = 21 by decide]
  ring

example : (Polynomial.fibonacciPoly ℤ 4).eval 4 = 72 := by
  rw [eval_fibonacciPoly_four_int]
  norm_num [show Nat.fib 12 = 144 by decide]

example : (Polynomial.Chebyshev.T ℚ (3 : ℤ)).eval (4 : ℚ) = 244 := by
  rw [show (3 : ℤ) = (3 : ℕ) from rfl, eval_chebyshevT_four]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

example : (Polynomial.Chebyshev.U ℚ (2 : ℤ)).eval (4 : ℚ) = 63 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, eval_chebyshevU_four]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

example : LinearRecurrence.lucasV (1 : ℤ) (-1) 4 = 7 := by
  rw [lucasV_one_neg_one_eq_lucas, lucas_four]
  norm_num

end Examples

end ChebyshevFibonacci

end Papers.arxiv_2103_08015
