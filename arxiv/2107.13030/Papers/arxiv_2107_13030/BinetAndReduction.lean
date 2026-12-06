module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "One level summations for
   powers of Fibonacci and Lucas polynomials", arXiv:2107.13030 (v1),
   https://arxiv.org/abs/2107.13030. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Recurrence Reductions, Characteristic Roots, Binet Forms, and Single-Sum Expansions

This module formalizes the general initial-value decomposition and two-parameter scaling reduction
at the end of Section 1 together with the characteristic roots, Binet representations, and
polynomial/evaluated single-sum binomial expansions of `F_n(x)` and `L_n(x)` from the opening of
Section 2 of Helmut Prodinger, *One level summations for powers of Fibonacci and Lucas polynomials*
(`arXiv:2107.13030v1`).

## Main declarations

* Initial conditions, two-parameter substitution, and concrete recurrence witnesses:
  `Papers.arxiv_2107_13030.two_mul_sol_eq_eval_fibonacciPoly_add_lucasPoly`,
  `Papers.arxiv_2107_13030.sol_eq_eval_fibonacciPoly_add_lucasPoly`,
  `Papers.arxiv_2107_13030.sol_twoParam_iff_scaled_oneParam`,
  `Papers.arxiv_2107_13030.lucasU_neg_eq_pow_mul_eval_fibonacciPoly`,
  `Papers.arxiv_2107_13030.lucasV_neg_eq_pow_mul_eval_lucasPoly`,
  `Papers.arxiv_2107_13030.pell_add_two_eq_eval_fibonacciPoly_add_lucasPoly`,
  `Papers.arxiv_2107_13030.lucasUV_six_neg_nine_eq_three_pow_pell`.
* Characteristic roots and Binet formulas:
  `Papers.arxiv_2107_13030.fibonacciRootPos`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_def`,
  `Papers.arxiv_2107_13030.fibonacciRootNeg`,
  `Papers.arxiv_2107_13030.fibonacciRootNeg_def`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_sq`,
  `Papers.arxiv_2107_13030.fibonacciRootNeg_sq`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_add_fibonacciRootNeg`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_mul_fibonacciRootNeg`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_ne_fibonacciRootNeg`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_sub_sq`,
  `Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg_ne_sqrt_sq_add_one`,
  `Papers.arxiv_2107_13030.sub_mul_eval_fibonacciPoly_add`,
  `Papers.arxiv_2107_13030.eval_lucasPoly_add`,
  `Papers.arxiv_2107_13030.eval_fibonacciPoly_eq_binet`,
  `Papers.arxiv_2107_13030.eval_lucasPoly_eq_binet`.
* Single-sum binomial expansions of `F_n` and `L_n` and rational-function denominator nonvanishing:
  `Papers.arxiv_2107_13030.fibonacciPoly_eq_sum`,
  `Papers.arxiv_2107_13030.eval_fibonacciPoly_eq_sum`,
  `Papers.arxiv_2107_13030.coeff_lucasPoly_succ`,
  `Papers.arxiv_2107_13030.coeff_lucasPoly_sub_two_mul`,
  `Papers.arxiv_2107_13030.lucasPoly_eq_sum`,
  `Papers.arxiv_2107_13030.lucasPoly_eq_sum_div`,
  `Papers.arxiv_2107_13030.eval_lucasPoly_eq_sum_div`,
  `Papers.arxiv_2107_13030.eval_lucasPoly_four_one_half`,
  `Papers.arxiv_2107_13030.ratFunc_X_sq_add_four_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2107.13030v1`, lines 132–163):
  * Lines 132–145: `Papers.arxiv_2107_13030.two_mul_sol_eq_eval_fibonacciPoly_add_lucasPoly`,
    `Papers.arxiv_2107_13030.sol_eq_eval_fibonacciPoly_add_lucasPoly`,
    `Papers.arxiv_2107_13030.sol_twoParam_iff_scaled_oneParam`,
    `Papers.arxiv_2107_13030.lucasU_neg_eq_pow_mul_eval_fibonacciPoly`,
    `Papers.arxiv_2107_13030.lucasV_neg_eq_pow_mul_eval_lucasPoly`,
    `Papers.arxiv_2107_13030.pell_add_two_eq_eval_fibonacciPoly_add_lucasPoly`,
    `Papers.arxiv_2107_13030.lucasUV_six_neg_nine_eq_three_pow_pell`.
  * Lines 149–157: `Papers.arxiv_2107_13030.fibonacciRootPos`,
    `Papers.arxiv_2107_13030.fibonacciRootNeg`,
    `Papers.arxiv_2107_13030.fibonacciRootPos_sq`,
    `Papers.arxiv_2107_13030.fibonacciRootNeg_sq`,
    `Papers.arxiv_2107_13030.fibonacciRootPos_add_fibonacciRootNeg`,
    `Papers.arxiv_2107_13030.fibonacciRootPos_mul_fibonacciRootNeg`,
    `Papers.arxiv_2107_13030.fibonacciRootPos_sub_sq`,
    `Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg`,
    `Papers.arxiv_2107_13030.fibonacciRootPos_ne_fibonacciRootNeg`,
    `Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg_ne_sqrt_sq_add_one`,
    `Papers.arxiv_2107_13030.sub_mul_eval_fibonacciPoly_add`,
    `Papers.arxiv_2107_13030.eval_lucasPoly_add`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_eq_binet`,
    `Papers.arxiv_2107_13030.eval_lucasPoly_eq_binet`.
  * Lines 158–163: `Papers.arxiv_2107_13030.fibonacciPoly_eq_sum`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_eq_sum`,
    `Papers.arxiv_2107_13030.coeff_lucasPoly_succ`,
    `Papers.arxiv_2107_13030.coeff_lucasPoly_sub_two_mul`,
    `Papers.arxiv_2107_13030.lucasPoly_eq_sum`,
    `Papers.arxiv_2107_13030.lucasPoly_eq_sum_div`,
    `Papers.arxiv_2107_13030.eval_lucasPoly_eq_sum_div`,
    `Papers.arxiv_2107_13030.eval_lucasPoly_four_one_half`.

## Formalization notes

One typographical statement discrepancy in `main.tex`
(`arXiv:2107.13030v1`, Section 2, line 157): from line 151 (`α, β = (x ± √(x^2 + 4)) / 2`), the
root difference is `√(x^2 + 4)` (`Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg`,
used in Theorem 1 and subsequent denominators) rather than `√(x^2 + 1)`
(`Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg_ne_sqrt_sq_add_one`).
-/

@[expose] public section

namespace Papers.arxiv_2107_13030

open Polynomial
open scoped Polynomial

/-! ### Arbitrary initial conditions and two-parameter recurrence reduction -/

section InitialConditions

/-- Over any commutative ring `R`, twice any solution `f : ℕ → R` of the recurrence
`f (n + 2) = x * f (n + 1) + f n` decomposes into evaluations of `fibonacciPoly R n` and
`lucasPoly R n` at `x` with coefficients `2 * f 1 - x * f 0` and `f 0`. -/
theorem two_mul_sol_eq_eval_fibonacciPoly_add_lucasPoly {R : Type*} [CommRing R] {x : R}
    {f : ℕ → R} (hf : ∀ n, f (n + 2) = x * f (n + 1) + f n) (n : ℕ) :
    2 * f n = (2 * f 1 - x * f 0) * (fibonacciPoly R n).eval x + f 0 * (lucasPoly R n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [fibonacciPoly_zero, eval_zero, mul_zero, zero_add, lucasPoly_zero, eval_ofNat]
    ring
  | one =>
    simp only [fibonacciPoly_one, eval_one, mul_one, lucasPoly_one, eval_X]
    ring
  | more n ih0 ih1 =>
    have hstep : 2 * f (n + 2) = x * (2 * f (n + 1)) + 2 * f n := by
      rw [hf n]
      ring
    rw [hstep, ih1, ih0, fibonacciPoly_add_two, lucasPoly_add_two, eval_add, eval_mul, eval_X,
      eval_add, eval_mul, eval_X]
    ring

/-- Over a field `K` in which `2 ≠ 0`, every solution `f : ℕ → K` of
`f (n + 2) = x * f (n + 1) + f n` is a linear combination of `(fibonacciPoly K n).eval x` and
`(lucasPoly K n).eval x`. -/
theorem sol_eq_eval_fibonacciPoly_add_lucasPoly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x : K}
    {f : ℕ → K} (hf : ∀ n, f (n + 2) = x * f (n + 1) + f n) (n : ℕ) :
    f n = ((2 * f 1 - x * f 0) / 2) * (fibonacciPoly K n).eval x +
      (f 0 / 2) * (lucasPoly K n).eval x := by
  apply mul_left_cancel₀ h2
  rw [two_mul_sol_eq_eval_fibonacciPoly_add_lucasPoly hf n, mul_add, ← mul_assoc, ← mul_assoc,
    mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]

/-- Over a field `K`, given `c ≠ 0` with `c ^ 2 = y`, a sequence `f : ℕ → K` satisfies the
two-parameter recurrence `f (n + 2) = x * f (n + 1) + y * f n` if and only if the scaled sequence
`n ↦ c⁻¹ ^ n * f n` satisfies the one-parameter recurrence with parameter `x / c`. -/
theorem sol_twoParam_iff_scaled_oneParam {K : Type*} [Field K] {x y c : K} (hc : c ≠ 0)
    (hcy : c ^ 2 = y) {f : ℕ → K} :
    (∀ n, f (n + 2) = x * f (n + 1) + y * f n) ↔
      ∀ n, c⁻¹ ^ (n + 2) * f (n + 2) = (x / c) * (c⁻¹ ^ (n + 1) * f (n + 1)) + c⁻¹ ^ n * f n := by
  refine forall_congr' fun n ↦ ?_
  rw [← mul_right_inj' (pow_ne_zero (n + 2) (inv_ne_zero hc)), ← hcy]
  have hrhs : c⁻¹ ^ (n + 2) * (x * f (n + 1) + c ^ 2 * f n) =
      (x / c) * (c⁻¹ ^ (n + 1) * f (n + 1)) + c⁻¹ ^ n * f n := by
    calc
      c⁻¹ ^ (n + 2) * (x * f (n + 1) + c ^ 2 * f n)
        = (x * c⁻¹) * (c⁻¹ ^ (n + 1) * f (n + 1)) + (c⁻¹ * c) ^ 2 * (c⁻¹ ^ n * f n) := by
          rw [pow_succ, pow_succ]
          ring
      _ = (x / c) * (c⁻¹ ^ (n + 1) * f (n + 1)) + c⁻¹ ^ n * f n := by
          rw [inv_mul_cancel₀ hc, div_eq_mul_inv, one_pow, one_mul]
  rw [hrhs]

private lemma eq_of_oneParam_rec {R : Type*} [Semiring R] {a : R} (u v : ℕ → R)
    (hu : ∀ n, u (n + 2) = a * u (n + 1) + u n) (hv : ∀ n, v (n + 2) = a * v (n + 1) + v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ n, u n = v n := fun n ↦ by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 => rw [hu n, hv n, ih0, ih1]

/-- Over a field `K`, if `c ≠ 0` and `c ^ 2 = y`, the shifted Lucas sequence
`LinearRecurrence.lucasU x (-y) (n + 1)` equals `c ^ n * (fibonacciPoly K (n + 1)).eval (x / c)`. -/
theorem lucasU_neg_eq_pow_mul_eval_fibonacciPoly {K : Type*} [Field K] {x y c : K} (hc : c ≠ 0)
    (hcy : c ^ 2 = y) (n : ℕ) :
    LinearRecurrence.lucasU x (-y) (n + 1) = c ^ n * (fibonacciPoly K (n + 1)).eval (x / c) := by
  have hrec : ∀ k, LinearRecurrence.lucasU x (-y) (k + 2) =
      x * LinearRecurrence.lucasU x (-y) (k + 1) + y * LinearRecurrence.lucasU x (-y) k :=
    fun k ↦ by
      rw [LinearRecurrence.lucasU_add_two]
      ring
  have hscaled := (sol_twoParam_iff_scaled_oneParam hc hcy).mp hrec
  have hrhs : ∀ k, c⁻¹ * (fibonacciPoly K (k + 2)).eval (x / c) =
      (x / c) * (c⁻¹ * (fibonacciPoly K (k + 1)).eval (x / c)) +
        c⁻¹ * (fibonacciPoly K k).eval (x / c) := fun k ↦ by
    rw [fibonacciPoly_add_two, eval_add, eval_mul, eval_X]
    ring
  have heq := eq_of_oneParam_rec (fun k ↦ c⁻¹ ^ k * LinearRecurrence.lucasU x (-y) k)
    (fun k ↦ c⁻¹ * (fibonacciPoly K k).eval (x / c)) hscaled hrhs (by simp) (by simp) (n + 1)
  have hmul := congrArg (c ^ (n + 1) * ·) heq
  have h1 : c ^ (n + 1) * (c⁻¹ ^ (n + 1) * LinearRecurrence.lucasU x (-y) (n + 1)) =
      LinearRecurrence.lucasU x (-y) (n + 1) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
  have h2 : c ^ (n + 1) * (c⁻¹ * (fibonacciPoly K (n + 1)).eval (x / c)) =
      c ^ n * (fibonacciPoly K (n + 1)).eval (x / c) := by
    rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hc]
  rwa [h1, h2] at hmul

/-- Over a field `K`, if `c ≠ 0` and `c ^ 2 = y`, the companion Lucas sequence
`LinearRecurrence.lucasV x (-y) n` equals `c ^ n * (lucasPoly K n).eval (x / c)`. -/
theorem lucasV_neg_eq_pow_mul_eval_lucasPoly {K : Type*} [Field K] {x y c : K} (hc : c ≠ 0)
    (hcy : c ^ 2 = y) (n : ℕ) :
    LinearRecurrence.lucasV x (-y) n = c ^ n * (lucasPoly K n).eval (x / c) := by
  have hrec : ∀ k, LinearRecurrence.lucasV x (-y) (k + 2) =
      x * LinearRecurrence.lucasV x (-y) (k + 1) + y * LinearRecurrence.lucasV x (-y) k :=
    fun k ↦ by
      rw [LinearRecurrence.lucasV_add_two]
      ring
  have hscaled := (sol_twoParam_iff_scaled_oneParam hc hcy).mp hrec
  have hrhs : ∀ k, (lucasPoly K (k + 2)).eval (x / c) =
      (x / c) * (lucasPoly K (k + 1)).eval (x / c) + (lucasPoly K k).eval (x / c) := fun k ↦ by
    rw [lucasPoly_add_two, eval_add, eval_mul, eval_X]
  have heq := eq_of_oneParam_rec (fun k ↦ c⁻¹ ^ k * LinearRecurrence.lucasV x (-y) k)
    (fun k ↦ (lucasPoly K k).eval (x / c)) hscaled hrhs (by simp)
    (by simp [div_eq_mul_inv, mul_comm]) n
  have hmul := congrArg (c ^ n * ·) heq
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul] at hmul

/-- Non-vacuity witness instantiating `sol_eq_eval_fibonacciPoly_add_lucasPoly` on the shifted Pell
sequence `n ↦ (Nat.pell (n + 2) : ℚ)` with non-standard initial values `(2, 5)` at `x = 2`. -/
theorem pell_add_two_eq_eval_fibonacciPoly_add_lucasPoly (n : ℕ) :
    (Nat.pell (n + 2) : ℚ) = 3 * (fibonacciPoly ℚ n).eval 2 + (lucasPoly ℚ n).eval 2 := by
  let u : ℕ → ℚ := fun k ↦ (Nat.pell (k + 2) : ℚ)
  have hf : ∀ k : ℕ, u (k + 2) = 2 * u (k + 1) + u k := by
    intro k
    dsimp only [u]
    rw [show k + 2 + 2 = (k + 2) + 2 from rfl, show k + 1 + 2 = (k + 2) + 1 by omega,
      Nat.pell_add_two]
    push_cast
    ring
  have hsol :=
    sol_eq_eval_fibonacciPoly_add_lucasPoly (K := ℚ) (by norm_num) (x := 2) (f := u) hf n
  dsimp only [u] at hsol
  rw [show 0 + 2 = 2 from rfl, show 1 + 2 = 3 from rfl, Nat.pell_two, Nat.pell_three] at hsol
  rw [hsol]
  ring

/-- Non-vacuity witness instantiating `lucasU_neg_eq_pow_mul_eval_fibonacciPoly` and
`lucasV_neg_eq_pow_mul_eval_lucasPoly` at `K = ℚ, x = 6, y = 9, c = 3` (`3 ≠ 0`, `3 ^ 2 = 9`). -/
theorem lucasUV_six_neg_nine_eq_three_pow_pell (n : ℕ) :
    LinearRecurrence.lucasU (6 : ℚ) (-9) (n + 1) = 3 ^ n * (Nat.pell (n + 1) : ℚ) ∧
      LinearRecurrence.lucasV (6 : ℚ) (-9) n = 3 ^ n * (Nat.pellLucas n : ℚ) := by
  have hc : (3 : ℚ) ≠ 0 := by norm_num
  have hcy : (3 : ℚ) ^ 2 = 9 := by norm_num
  have hdiv : (6 : ℚ) / 3 = 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [lucasU_neg_eq_pow_mul_eval_fibonacciPoly hc hcy n, hdiv, eval_two_fibonacciPoly]
  · rw [lucasV_neg_eq_pow_mul_eval_lucasPoly hc hcy n, hdiv, eval_two_lucasPoly]

end InitialConditions

/-! ### Characteristic roots and Binet formulas -/

section Binet

/-- The positive characteristic root `(x + √(x^2 + 4)) / 2` of `λ^2 = x * λ + 1` for `x : ℝ`. -/
noncomputable def fibonacciRootPos (x : ℝ) : ℝ := (x + Real.sqrt (x ^ 2 + 4)) / 2

/-- Explicit formula for `Papers.arxiv_2107_13030.fibonacciRootPos`. -/
theorem fibonacciRootPos_def (x : ℝ) : fibonacciRootPos x = (x + Real.sqrt (x ^ 2 + 4)) / 2 := by
  rfl

/-- The negative characteristic root `(x - √(x^2 + 4)) / 2` of `λ^2 = x * λ + 1` for `x : ℝ`. -/
noncomputable def fibonacciRootNeg (x : ℝ) : ℝ := (x - Real.sqrt (x ^ 2 + 4)) / 2

/-- Explicit formula for `Papers.arxiv_2107_13030.fibonacciRootNeg`. -/
theorem fibonacciRootNeg_def (x : ℝ) : fibonacciRootNeg x = (x - Real.sqrt (x ^ 2 + 4)) / 2 := by
  rfl

/-- `fibonacciRootPos x` satisfies the characteristic equation `α ^ 2 = x * α + 1`. -/
theorem fibonacciRootPos_sq (x : ℝ) : fibonacciRootPos x ^ 2 = x * fibonacciRootPos x + 1 := by
  have hsq : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [fibonacciRootPos_def]
  linear_combination hsq / 4

/-- `fibonacciRootNeg x` satisfies the characteristic equation `β ^ 2 = x * β + 1`. -/
theorem fibonacciRootNeg_sq (x : ℝ) : fibonacciRootNeg x ^ 2 = x * fibonacciRootNeg x + 1 := by
  have hsq : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [fibonacciRootNeg_def]
  linear_combination hsq / 4

/-- Vieta sum identity `fibonacciRootPos x + fibonacciRootNeg x = x`. -/
@[simp, grind =]
theorem fibonacciRootPos_add_fibonacciRootNeg (x : ℝ) :
    fibonacciRootPos x + fibonacciRootNeg x = x := by
  rw [fibonacciRootPos_def, fibonacciRootNeg_def]
  ring

/-- Vieta product identity `fibonacciRootPos x * fibonacciRootNeg x = -1`. -/
@[simp, grind =]
theorem fibonacciRootPos_mul_fibonacciRootNeg (x : ℝ) :
    fibonacciRootPos x * fibonacciRootNeg x = -1 := by
  have hsq : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [fibonacciRootPos_def, fibonacciRootNeg_def]
  linear_combination -hsq / 4

/-- Root difference `fibonacciRootPos x - fibonacciRootNeg x = √(x ^ 2 + 4)`. -/
@[simp, grind =]
theorem fibonacciRootPos_sub_fibonacciRootNeg (x : ℝ) :
    fibonacciRootPos x - fibonacciRootNeg x = Real.sqrt (x ^ 2 + 4) := by
  rw [fibonacciRootPos_def, fibonacciRootNeg_def]
  ring

/-- For every `x : ℝ`, the roots `fibonacciRootPos x` and `fibonacciRootNeg x` are distinct. -/
theorem fibonacciRootPos_ne_fibonacciRootNeg (x : ℝ) :
    fibonacciRootPos x ≠ fibonacciRootNeg x := by
  rw [← sub_ne_zero, fibonacciRootPos_sub_fibonacciRootNeg]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Squared root difference `(fibonacciRootPos x - fibonacciRootNeg x) ^ 2 = x ^ 2 + 4`. -/
theorem fibonacciRootPos_sub_sq (x : ℝ) :
    (fibonacciRootPos x - fibonacciRootNeg x) ^ 2 = x ^ 2 + 4 := by
  rw [fibonacciRootPos_sub_fibonacciRootNeg, Real.sq_sqrt (by positivity)]

/-- For every `x : ℝ`, `fibonacciRootPos x - fibonacciRootNeg x` is unequal to `√(x ^ 2 + 1)`. -/
theorem fibonacciRootPos_sub_fibonacciRootNeg_ne_sqrt_sq_add_one (x : ℝ) :
    fibonacciRootPos x - fibonacciRootNeg x ≠ Real.sqrt (x ^ 2 + 1) := by
  rw [fibonacciRootPos_sub_fibonacciRootNeg]
  exact (Real.sqrt_lt_sqrt (by positivity) (by linarith)).ne'

/-- Division-free commutative-ring Binet identity for Fibonacci polynomials: if `α * β = -1` in a
commutative ring `A`, then `(α - β) * F_n(α + β) = α ^ n - β ^ n`. -/
theorem sub_mul_eval_fibonacciPoly_add {A : Type*} [CommRing A] {α β : A} (hαβ : α * β = -1)
    (n : ℕ) : (α - β) * (fibonacciPoly A n).eval (α + β) = α ^ n - β ^ n := by
  rw [eval_fibonacciPoly_eq_lucasU, ← hαβ]
  exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n

/-- Commutative-ring Binet identity for companion Lucas polynomials: if `α * β = -1` in a
commutative ring `A`, then `L_n(α + β) = α ^ n + β ^ n`. -/
theorem eval_lucasPoly_add {A : Type*} [CommRing A] {α β : A} (hαβ : α * β = -1) (n : ℕ) :
    (lucasPoly A n).eval (α + β) = α ^ n + β ^ n := by
  rw [eval_lucasPoly_eq_lucasV, ← hαβ]
  exact LinearRecurrence.lucasV_eq_add_pow α β n

/-- Real Binet formula `(fibonacciPoly ℝ n).eval x = (α ^ n - β ^ n) / (α - β)`. -/
theorem eval_fibonacciPoly_eq_binet (x : ℝ) (n : ℕ) :
    (fibonacciPoly ℝ n).eval x =
      (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) /
        (fibonacciRootPos x - fibonacciRootNeg x) := by
  have hne := sub_ne_zero.mpr (fibonacciRootPos_ne_fibonacciRootNeg x)
  have h := sub_mul_eval_fibonacciPoly_add (fibonacciRootPos_mul_fibonacciRootNeg x) n
  rw [fibonacciRootPos_add_fibonacciRootNeg] at h
  rw [eq_div_iff hne, mul_comm, h]

/-- Real Binet formula `(lucasPoly ℝ n).eval x = α ^ n + β ^ n`. -/
theorem eval_lucasPoly_eq_binet (x : ℝ) (n : ℕ) :
    (lucasPoly ℝ n).eval x = fibonacciRootPos x ^ n + fibonacciRootNeg x ^ n := by
  have h := eval_lucasPoly_add (fibonacciRootPos_mul_fibonacciRootNeg x) n
  rwa [fibonacciRootPos_add_fibonacciRootNeg] at h

end Binet

/-! ### Explicit single-sum binomial expansions of `F_n(x)` and `L_n(x)` -/

section SingleSumExpansions

/-- Unshifted single-sum binomial expansion of `F_n(X)` for `1 ≤ n` over any semiring `R`. -/
theorem fibonacciPoly_eq_sum (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R n =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        C ((n - 1 - k).choose k : R) * X ^ (n - 1 - 2 * k) := by
  cases n with
  | zero => omega
  | succ m => simpa only [Nat.add_sub_cancel] using fibonacciPoly_succ_eq_sum R m

/-- Pointwise single-sum binomial evaluation of `F_n(x)` over any semiring `R` for `1 ≤ n`. -/
theorem eval_fibonacciPoly_eq_sum {R : Type*} [Semiring R] (x : R) {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciPoly R n).eval x =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1), ((n - 1 - k).choose k : R) * x ^ (n - 1 - 2 * k) := by
  rw [fibonacciPoly_eq_sum R hn, eval_finsetSum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [eval_C_mul, eval_X_pow]

private lemma sub_pos_of_le_div_two {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2) : 0 < n - k := by
  omega

private lemma sub_mul_choose_add_choose_pred {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    (n - k) * ((n - k).choose k + (n - k - 1).choose (k - 1)) = n * (n - k).choose k := by
  have hm : n - k - 1 + 1 = n - k := by omega
  have hj : k - 1 + 1 = k := by omega
  have habs := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
  rw [hm, hj] at habs
  calc
    (n - k) * ((n - k).choose k + (n - k - 1).choose (k - 1))
      = (n - k) * (n - k).choose k + (n - k) * (n - k - 1).choose (k - 1) := mul_add _ _ _
    _ = (n - k) * (n - k).choose k + (n - k).choose k * k := by rw [habs]
    _ = (n - k + k) * (n - k).choose k := by ring
    _ = n * (n - k).choose k := by rw [Nat.sub_add_cancel (by omega)]

private lemma sub_dvd_mul_choose_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2) :
    (n - k) ∣ n * (n - k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_zero_or_pos k with rfl | hkpos
  · simp
  · exact ⟨_, (sub_mul_choose_add_choose_pred hkpos (by omega)).symm⟩

private lemma choose_add_choose_pred_eq_div {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    (n - k).choose k + (n - k - 1).choose (k - 1) = (n * (n - k).choose k) / (n - k) := by
  have hpos : 0 < n - k := by omega
  exact Nat.eq_div_of_mul_eq_right hpos.ne' (sub_mul_choose_add_choose_pred hk1 hk2)

/-- Explicit coefficient formula for `L_{n + 1}(X)` over any semiring `R`: the coefficient of
`X ^ k` equals `((n + 1) * ((n + 1 + k) / 2).choose ((n + 1 - k) / 2)) / ((n + 1 + k) / 2)` cast to
`R` when `k ≤ n + 1` and `n + 1 - k` is even, and `0` otherwise. -/
theorem coeff_lucasPoly_succ (R : Type*) [Semiring R] (n k : ℕ) :
    (lucasPoly R (n + 1)).coeff k =
      if k ≤ n + 1 ∧ (n + 1 - k) % 2 = 0 then
        ((((n + 1) * ((n + 1 + k) / 2).choose ((n + 1 - k) / 2)) /
          ((n + 1 + k) / 2) : ℕ) : R)
      else 0 := by
  cases n with
  | zero =>
    rw [zero_add, lucasPoly_one, coeff_X]
    split_ifs with h1 h2
    · subst h1
      simp
    · omega
    · omega
    · rfl
  | succ m =>
    rw [lucasPoly_succ, add_comm (fibonacciPoly R (m + 1)), coeff_add,
      show m + 1 + 2 = (m + 2) + 1 from rfl, coeff_fibonacciPoly_succ R (m + 2) k,
      coeff_fibonacciPoly_succ R m k]
    split_ifs with h1 h2 hcond
    · rw [← Nat.cast_add]
      congr 1
      set N := m + 2
      set j := (N - k) / 2
      have h2j : 2 * j ≤ N := by omega
      have hjpos : 1 ≤ j := by omega
      have hr1 : (N + k) / 2 = N - j := by omega
      have hr2 : (m + k) / 2 = N - j - 1 := by omega
      have hj2 : (m - k) / 2 = j - 1 := by omega
      rw [hr1, hr2, hj2]
      exact choose_add_choose_pred_eq_div hjpos h2j
    · have hk_eq : k = m + 2 := by omega
      subst hk_eq
      have hsub : m + 1 + 1 - (m + 2) = 0 := by omega
      have hadd : (m + 1 + 1 + (m + 2)) / 2 = m + 2 := by omega
      rw [hsub, hadd, Nat.zero_div, Nat.choose_zero_right, mul_one,
        show m + 1 + 1 = m + 2 from rfl, Nat.div_self (by omega)]
      simp
    · omega
    · exact zero_add 0

/-- For `1 ≤ n` and `2 * k ≤ n`, the coefficient of `X ^ (n - 2 * k)` in `L_n(X)` over any semiring
`R` is the exact natural-number quotient `(n * (n - k).choose k) / (n - k)` cast to `R`. -/
theorem coeff_lucasPoly_sub_two_mul (R : Type*) [Semiring R] {n k : ℕ} (hn : 1 ≤ n)
    (hk : 2 * k ≤ n) :
    (lucasPoly R n).coeff (n - 2 * k) = (((n * (n - k).choose k) / (n - k) : ℕ) : R) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coeff_lucasPoly_succ]
    split_ifs with hcond
    · have h1 : (m + 1 + (m + 1 - 2 * k)) / 2 = m + 1 - k := by omega
      have h2 : (m + 1 - (m + 1 - 2 * k)) / 2 = k := by omega
      rw [h1, h2]
    · omega

/-- Division-free single-sum binomial expansion of the companion Lucas polynomial `L_n(X)` for
`1 ≤ n` over any semiring `R`. -/
theorem lucasPoly_eq_sum (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    lucasPoly R n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C (((n * (n - k).choose k) / (n - k) : ℕ) : R) * X ^ (n - 2 * k) := by
  cases n with
  | zero => omega
  | succ m =>
    ext d
    rw [coeff_lucasPoly_succ, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs with hcond
    · symm
      rw [Finset.sum_eq_single ((m + 1 - d) / 2)]
      · split_ifs with hd
        · have h1 : m + 1 - (m + 1 - d) / 2 = (m + 1 + d) / 2 := by omega
          rw [h1]
        · omega
      · intro k hk hne
        rw [Finset.mem_range] at hk
        split_ifs with hd
        · omega
        · rfl
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_range]
        omega
    · symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      split_ifs with hd
      · omega
      · rfl

/-- Over any characteristic-zero division semiring `K`, for `1 ≤ n`, the companion Lucas polynomial
`L_n(X)` expands as
`∑ k ∈ Finset.range (n / 2 + 1), C ((n / (n - k)) * (n - k).choose k) * X ^ (n - 2 * k)`. -/
theorem lucasPoly_eq_sum_div {K : Type*} [DivisionSemiring K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    lucasPoly K n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C (((n : K) / (n - k : K)) * ((n - k).choose k : K)) * X ^ (n - 2 * k) := by
  rw [lucasPoly_eq_sum K hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ n / 2 := by omega
  have hpos : 0 < n - k := sub_pos_of_le_div_two hn hle
  have hdvd : (n - k) ∣ n * (n - k).choose k := sub_dvd_mul_choose_sub hn hle
  congr 1
  congr 1
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hpos.ne'), Nat.cast_mul, div_eq_mul_inv,
    div_eq_mul_inv, mul_assoc, mul_assoc]
  congr 1
  have hcomm : Commute (n - k : K) ((n - k).choose k : K) := by
    simp only [Commute, SemiconjBy, ← Nat.cast_mul, mul_comm]
  exact hcomm.inv_left₀.symm

/-- Pointwise single-sum binomial evaluation of `L_n(x)` over any characteristic-zero division
semiring `K` for `1 ≤ n`. -/
theorem eval_lucasPoly_eq_sum_div {K : Type*} [DivisionSemiring K] [CharZero K] (x : K) {n : ℕ}
    (hn : 1 ≤ n) :
    (lucasPoly K n).eval x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((n : K) / (n - k : K)) * ((n - k).choose k : K) * x ^ (n - 2 * k) := by
  rw [lucasPoly_eq_sum_div hn, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_C_mul, eval_X_pow]

/-- Concrete rational evaluation witness exercising `eval_lucasPoly_eq_sum_div` at `n = 4` and
`x = 1 / 2` (`(1 / 2) ^ 4 + 4 * (1 / 2) ^ 2 + 2 = 49 / 16`). -/
theorem eval_lucasPoly_four_one_half :
    (lucasPoly ℚ 4).eval (1 / 2) = 49 / 16 := by
  rw [eval_lucasPoly_eq_sum_div (1 / 2 : ℚ) (by decide : 1 ≤ 4)]
  norm_num [Finset.sum_range_succ]

/-- Over any field `K`, the rational function `RatFunc.X ^ 2 + 4` is nonzero in `RatFunc K`. -/
theorem ratFunc_X_sq_add_four_ne_zero (K : Type*) [Field K] :
    (RatFunc.X ^ 2 + 4 : RatFunc K) ≠ 0 := by
  have hpoly : (X ^ 2 + 4 : K[X]) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : K[X] ↦ p.coeff 2) h
    rw [show (4 : K[X]) = C 4 from rfl] at hc
    simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C, OfNat.ofNat_ne_zero, add_zero,
      coeff_zero] at hc
    exact one_ne_zero hc
  have hmap : algebraMap K[X] (RatFunc K) (X ^ 2 + 4) = RatFunc.X ^ 2 + 4 := by
    simp only [map_add, map_pow, RatFunc.algebraMap_X, map_ofNat]
  rw [← hmap]
  exact RatFunc.algebraMap_ne_zero hpoly

end SingleSumExpansions

end Papers.arxiv_2107_13030

end
