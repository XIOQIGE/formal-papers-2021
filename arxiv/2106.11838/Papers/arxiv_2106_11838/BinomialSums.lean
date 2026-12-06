module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Some Weighted
   Generalized Fibonacci Number Summation Identities, Part 2", arXiv:2106.11838,
   https://arxiv.org/abs/2106.11838. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11838.Identities
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Generalized Fibonacci Summations with Binomial Coefficients (Derivation and `x = 1`)

This module formalizes under standard Lean axioms the binomial-weighted generalized Fibonacci
summation derivation identities and all 18 quadratic binomial summation identities with `x = 1`
from M. J. Kronenburg's paper *Some Weighted Generalized Fibonacci Number Summation Identities,
Part 2* (`arXiv:2106.11838`).

## Main declarations

* `Papers.arxiv_2106_11838.kronDelta`: the Kronecker delta on `ℕ`, with definitional and
  equality/disequality simplification lemmas.
* Derivation identities: `five_mul_mul_shift_self`, `mul_shift_self_eq_fifth`,
  `mul_shift_eq_fifth`, `mul_shift_self_printed_H_seed_counterexample`,
  `sum_choose_genFib_add_two_mul_ring`, `sum_choose_genFib_add_two_mul`,
  `sum_choose_neg_one_pow`, `sum_choose_neg_one_pow_mul_nat`, `sum_choose_neg_one_pow_mul_sq`,
  `sum_choose_eq_two_pow`, `sum_choose_mul_nat_ring`, `sum_choose_mul_nat`,
  `sum_choose_mul_sq_ring`, `sum_choose_mul_sq`.
* All 18 quadratic binomial summation identities for `x = 1` (`sum_choose_mul_add_add` through
  `sum_choose_mul_sq_mul_add_two_mul_sub_two`).

## Source correspondence

From `main.tex`:
* Section 8 ("Derivation of the Quadratic Summation Identities with Binomial Coefficients",
  lines 643–705): repaired self-product identity (line 654), linear binomial Fibonacci sum
  (line 662), alternating binomial moments (lines 666–683), and plain binomial moments
  (lines 686–702).
* Section 13 ("List of Quadratic Examples with Binomial Coefficients", lines 1440–1580): all 18
  quadratic binomial identities with `x = 1`.

## Formalization Notes

* Section 8 (line 654 of `main.tex`, `arXiv:2106.11838`) writes
  `G_{p+k}G_{q+k}` on the left-hand side while using seeds `H_0, H_1` on the right-hand side. The
  statement holds for `G_{p+k}H_{q+k}` with `H_0, H_1`, or for `G_{p+k}G_{q+k}` with `G_0, G_1`;
  when `H ≠ G` (e.g. `G = F`, `H = L` at `p = 1, q = 0, k = 0`), the printed formula evaluates
  `0 = 2`. See `mul_shift_self_eq_fifth`, `mul_shift_eq_fifth`, and
  `mul_shift_self_printed_H_seed_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2106_11838

/-! ### Kronecker Delta -/

/-- The Kronecker delta on `ℕ`: `1` if `n = m` and `0` otherwise. -/
def kronDelta {R : Type*} [Zero R] [One R] (n m : ℕ) : R :=
  if n = m then 1 else 0

/-- Definitional unfolding of `kronDelta`. -/
theorem kronDelta_def {R : Type*} [Zero R] [One R] (n m : ℕ) :
    kronDelta (R := R) n m = if n = m then 1 else 0 := rfl

/-- Diagonal evaluation `kronDelta n n = 1`. -/
@[simp, grind =]
theorem kronDelta_self {R : Type*} [Zero R] [One R] (n : ℕ) :
    kronDelta (R := R) n n = 1 := by simp [kronDelta_def]

/-- Off-diagonal evaluation `kronDelta n m = 0` when `n ≠ m`. -/
theorem kronDelta_of_ne {R : Type*} [Zero R] [One R] {n m : ℕ} (h : n ≠ m) :
    kronDelta (R := R) n m = 0 := by simp [kronDelta_def, h]

/-- Symmetry of the Kronecker delta: `kronDelta n m = kronDelta m n`. -/
theorem kronDelta_comm {R : Type*} [Zero R] [One R] (n m : ℕ) :
    kronDelta (R := R) n m = kronDelta (R := R) m n := by simp only [kronDelta_def, eq_comm]

/-! ### Private Binomial, Power, and Generalized Fibonacci Shift Helpers -/

private theorem kronDelta_succ_succ {R : Type*} [Zero R] [One R] (n m : ℕ) :
    kronDelta (R := R) (n + 1) (m + 1) = kronDelta (R := R) n m := by simp [kronDelta_def]

private theorem kronDelta_succ_zero {R : Type*} [Zero R] [One R] (n : ℕ) :
    kronDelta (R := R) (n + 1) 0 = 0 := by simp [kronDelta_def]

private theorem mul_kronDelta_zero {R : Type*} [CommRing R] (c : ℕ → R) (m : ℕ) :
    c m * kronDelta (R := R) m 0 = c 0 * kronDelta (R := R) m 0 := by
  rcases eq_or_ne m 0 with rfl | hm; · rfl
  · simp [kronDelta_of_ne hm]

private theorem neg_one_pow_mul_self {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num

private theorem neg_one_zpow_natCast {K : Type*} [DivisionRing K] (n : ℕ) :
    (-1 : K) ^ (n : ℤ) = (-1 : K) ^ n := zpow_natCast (-1 : K) n

private theorem neg_one_zpow_add {K : Type*} [DivisionRing K] (a b : ℤ) :
    (-1 : K) ^ (a + b) = (-1 : K) ^ a * (-1 : K) ^ b := zpow_add₀ (by norm_num) a b

private theorem neg_one_zpow_sub {K : Type*} [DivisionRing K] (a b : ℤ) :
    (-1 : K) ^ (a - b) = (-1 : K) ^ a * (-1 : K) ^ b := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg, inv_one]

private theorem neg_one_zpow_two_mul {K : Type*} [DivisionRing K] (a : ℤ) :
    (-1 : K) ^ (2 * a) = 1 := by rw [zpow_mul, zpow_two]; norm_num

private theorem sum_choose_succ_eq {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : R) * f k =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * f k) +
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * f (k + 1) := by
  rw [Finset.sum_range_succ']
  have hsplit : ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : R) * f (k + 1) =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * f (k + 1)) +
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : R) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ n k]; push_cast; ring
  have htail : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * f k =
      (Nat.choose (n + 1) 0 : R) * f 0 +
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : R) * f (k + 1) := by
    conv_lhs => rw [Finset.sum_range_succ']
    rw [show ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : R) * f (k + 1) =
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : R) * f (k + 1) by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm (f 0)]
  rw [hsplit, htail]; ring

private theorem sum_choose_succ_mul {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : R) * (k : R) * f k =
      ((n + 1 : ℕ) : R) * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * f (k + 1) := by
  rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hr := congrArg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq n k)
  push_cast at hr ⊢; linear_combination -f (k + 1) * hr

private theorem sum_choose_add_two_mul_sq {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * (k : R) ^ 2 * f k =
      ((n + 2 : ℕ) : R) * ((n + 1 : ℕ) : R) *
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * f (k + 2)) +
      ((n + 2 : ℕ) : R) * (∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : R) * f (k + 1)) := by
  rw [show ∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * (k : R) ^ 2 * f k =
      (∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * (k : R) * (((k : R) - 1) * f k)) +
        ∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * (k : R) * f k by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring,
    sum_choose_succ_mul (n + 1) (fun k ↦ ((k : R) - 1) * f k), sum_choose_succ_mul (n + 1) f,
    show ∑ k ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) k : R) * ((((k + 1 : ℕ) : R) - 1) * f (k + 1)) =
      ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : R) * (k : R) * f (k + 1) by
      refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring,
    sum_choose_succ_mul n (fun k ↦ f (k + 1))]
  push_cast; ring

private theorem sum_choose_add_three_mul_cube {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range (n + 4), (Nat.choose (n + 3) k : R) * (k : R) ^ 3 * f k =
      ((n + 3 : ℕ) : R) * ((n + 2 : ℕ) : R) * ((n + 1 : ℕ) : R) *
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * f (k + 3)) +
      3 * ((n + 3 : ℕ) : R) * ((n + 2 : ℕ) : R) *
        (∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : R) * f (k + 2)) +
      ((n + 3 : ℕ) : R) * (∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * f (k + 1)) := by
  rw [show ∑ k ∈ Finset.range (n + 4), (Nat.choose (n + 3) k : R) * (k : R) ^ 3 * f k =
      ∑ k ∈ Finset.range (n + 4), (Nat.choose (n + 3) k : R) * (k : R) * ((k : R) ^ 2 * f k) by
      refine Finset.sum_congr rfl fun k _ ↦ by ring,
    sum_choose_succ_mul (n + 2) (fun k ↦ (k : R) ^ 2 * f k),
    show ∑ k ∈ Finset.range (n + 3),
        (Nat.choose (n + 2) k : R) * (((k + 1 : ℕ) : R) ^ 2 * f (k + 1)) =
      (∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * (k : R) ^ 2 * f (k + 1)) +
      2 * (∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * (k : R) * f (k + 1)) +
      (∑ k ∈ Finset.range (n + 3), (Nat.choose (n + 2) k : R) * f (k + 1)) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring,
    sum_choose_add_two_mul_sq n (fun k ↦ f (k + 1)),
    sum_choose_succ_mul (n + 1) (fun k ↦ f (k + 1))]
  ring

/-! ### Linear Generalized Fibonacci Binomial Helpers -/

private theorem sum_choose_mul_pow_eq {R : Type*} [CommRing R] (n : ℕ) (r : R) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * r ^ k = (1 + r) ^ n := by
  have h := (add_pow r 1 n).symm; simp only [one_pow, mul_one, add_comm r 1] at h
  rw [← h]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private theorem sum_choose_one_step {R : Type*} [CommRing R] (f : ℤ → R) (x c : R) (s t : ℤ)
    (hstep : ∀ m : ℤ, f m + x * f (m + s) = c * f (m + t)) :
    ∀ (n : ℕ) (a : ℤ),
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * x ^ k * f (a + s * (k : ℤ)) =
        c ^ n * f (a + t * (n : ℤ))
  | 0, a => by simp
  | n + 1, a => by
    have hre : ∀ (m : ℕ) (b : ℤ),
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : R) * x ^ k * f (b + s * (k : ℤ)) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : R) * (x ^ k * f (b + s * (k : ℤ))) :=
      fun m b ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h0 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (x ^ k * f (a + s * (k : ℤ))) =
        c ^ n * f (a + t * (n : ℤ)) := by
      rw [← hre n a]; exact sum_choose_one_step f x c s t hstep n a
    have h1 : ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : R) * (x ^ (k + 1) * f (a + s * ((k + 1 : ℕ) : ℤ))) =
        x * (c ^ n * f ((a + s) + t * (n : ℤ))) := by
      rw [show ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : R) * (x ^ (k + 1) * f (a + s * ((k + 1 : ℕ) : ℤ))) =
          x * ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : R) * x ^ k * f ((a + s) + s * (k : ℤ)) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
          rw [pow_succ, show a + s * ((k + 1 : ℕ) : ℤ) = (a + s) + s * (k : ℤ) by push_cast; ring]
          ring, sum_choose_one_step f x c s t hstep n (a + s)]
    rw [hre (n + 1) a, sum_choose_succ_eq, h0, h1, pow_succ',
      show (a + s) + t * (n : ℤ) = (a + t * (n : ℤ)) + s by ring,
      show a + t * ((n + 1 : ℕ) : ℤ) = (a + t * (n : ℤ)) + t by push_cast; ring]
    linear_combination c ^ n * hstep (a + t * (n : ℤ))

private theorem sum_choose_two_step {R : Type*} [CommRing R] (f : ℤ → R) (x : R) (t : ℤ)
    (hx : x ^ 2 = 1)
    (hstep : ∀ m : ℤ, f m + 2 * x * f (m + 2 * t) + f (m + 4 * t) = 5 * f (m + 2 * t))
    (h1eq : ∀ a : ℤ, f a + x * f (a + 2 * t) = x * (f (a + t + 1) + f (a + t - 1)))
    (h0eq : ∀ a : ℤ, f a = f (a + 1) - f (a - 1)) :
    ∀ (n : ℕ) (a : ℤ),
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * x ^ k * f (a + 2 * t * (k : ℤ)) =
        x ^ n * (5 : R) ^ (n / 2) *
          (f (a + t * (n : ℤ) + 1) - (-1 : R) ^ n * f (a + t * (n : ℤ) - 1))
  | 0, a => by simp [h0eq a]
  | 1, a => by simp [Finset.sum_range_succ, h1eq a]
  | n + 2, a => by
    have hr : ∀ (m : ℕ) (b : ℤ),
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : R) * x ^ k * f (b + 2 * t * (k : ℤ)) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : R) * (x ^ k * f (b + 2 * t * (k : ℤ))) :=
      fun m b ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hcomb : ∑ k ∈ Finset.range (n + 3),
          (Nat.choose (n + 2) k : R) * x ^ k * f (a + 2 * t * (k : ℤ)) =
        5 * ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : R) * x ^ k * f ((a + 2 * t) + 2 * t * (k : ℤ)) := by
      rw [hr (n + 2) a, sum_choose_succ_eq (R := R) (n + 1), sum_choose_succ_eq (R := R) n,
        sum_choose_succ_eq (R := R) n, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h5 := hstep (a + 2 * t * (k : ℤ))
      rw [show a + 2 * t * ((k + 1 : ℕ) : ℤ) = a + 2 * t * (k : ℤ) + 2 * t by push_cast; ring,
        show a + 2 * t * ((k + 1 + 1 : ℕ) : ℤ) = a + 2 * t * (k : ℤ) + 4 * t by push_cast; ring,
        show (a + 2 * t) + 2 * t * (k : ℤ) = a + 2 * t * (k : ℤ) + 2 * t by ring,
        pow_add x k 2, hx, mul_one, pow_succ' x k]
      linear_combination (Nat.choose n k : R) * x ^ k * h5
    rw [hcomb, sum_choose_two_step f x t hx hstep h1eq h0eq n (a + 2 * t),
      show (n + 2) / 2 = n / 2 + 1 by omega, show x ^ (n + 2) = x ^ n by rw [pow_add, hx, mul_one],
      show (-1 : R) ^ (n + 2) = (-1 : R) ^ n by rw [pow_add]; norm_num, pow_succ' (5 : R) (n / 2),
      show a + t * ((n + 2 : ℕ) : ℤ) + 1 = a + 2 * t + t * (n : ℤ) + 1 by push_cast; ring,
      show a + t * ((n + 2 : ℕ) : ℤ) - 1 = a + 2 * t + t * (n : ℤ) - 1 by push_cast; ring]; ring

private theorem sum_choose_neg_one_pow_genFib_const {R : Type*} [CommRing R]
    (a : ℤ) (G : ℤ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (-1 : R) ^ k * G a =
      kronDelta (R := R) n 0 * G a := by
  have h := sum_choose_one_step (fun _ ↦ G a) (-1 : R) 0 0 0 (fun _ ↦ by ring) n 0
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · simpa [zero_pow hn, kronDelta_of_ne hn] using h

private theorem sum_choose_genFib_add_two_aux {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * G (a + 2 * (k : ℤ)) =
      (5 : R) ^ (n / 2) * (G (a + (n : ℤ) + 1) - (-1 : R) ^ n * G (a + (n : ℤ) - 1)) := by
  have h := sum_choose_two_step G 1 1 (by norm_num)
    (fun m ↦ by
      have h5 := hG.sub_two_add_two_mul_add_add_two (m + 2)
      rw [show m + 2 - 2 = m by omega, show m + 2 + 2 = m + 4 by omega] at h5
      simpa [mul_one] using h5)
    (fun b ↦ by rw [show b + 2 * 1 = b + 2 by omega, show b + 1 + 1 = b + 2 by omega,
      show b + 1 - 1 = b by omega]; ring) (fun b ↦ by rw [hG.apply_sub_one b]; ring) n a
  simpa only [one_pow, one_mul, mul_one, show (2 : ℤ) * 1 = 2 by rfl] using h

/-! ### Section 8: Derivation of Quadratic Summation Identities with Binomial Coefficients -/

/-- Division-free shifted self-product expansion `5 * G (p + k) * G (q + k)`. -/
theorem five_mul_mul_shift_self {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (p q k : ℤ) :
    5 * (G (p + k) * G (q + k)) =
      ((3 * G 0 - G 1) * G (p + q + 2 * k) + (2 * G 1 - G 0) * G (p + q + 2 * k + 1)) +
        ((q.negOnePow : ℤ) : R) *
          ((2 * G 0 + G 1) * G (p - q) - (2 * G 1 - G 0) * G (p - q + 1)) *
            ((k.negOnePow : ℤ) : R) := by
  have h := hG.five_mul_mul_swap hG (p + k) (q + k)
  rw [show p + k + (q + k) = p + q + 2 * k by omega, show p + k - (q + k) = p - q by omega,
    Int.negOnePow_add, Units.val_mul, Int.cast_mul] at h; rw [h]; ring

/-- Repaired shifted self-product decomposition expressing `G (p + k) * G (q + k)` in terms of
`G 0` and `G 1`. -/
theorem mul_shift_self_eq_fifth {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (p q k : ℤ) :
    G (p + k) * G (q + k) = 1 / 5 *
      (((3 * G 0 - G 1) * G (p + q + 2 * k) + (2 * G 1 - G 0) * G (p + q + 2 * k + 1)) +
        (-1 : K) ^ q * ((2 * G 0 + G 1) * G (p - q) - (2 * G 1 - G 0) * G (p - q + 1)) *
          (-1 : K) ^ k) := by
  have h := five_mul_mul_shift_self hG p q k; simp only [Int.cast_negOnePow K] at h
  field_simp; linear_combination h

/-- General shifted two-sequence product decomposition expressing `G (p + k) * H (q + k)` in
terms of `H 0` and `H 1`. -/
theorem mul_shift_eq_fifth {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q k : ℤ) :
    G (p + k) * H (q + k) = 1 / 5 *
      (((3 * H 0 - H 1) * G (p + q + 2 * k) + (2 * H 1 - H 0) * G (p + q + 2 * k + 1)) +
        (-1 : K) ^ q * ((2 * H 0 + H 1) * G (p - q) - (2 * H 1 - H 0) * G (p - q + 1)) *
          (-1 : K) ^ k) := by
  have h := hG.mul_eq_fifth_swap hH (p + k) (q + k)
  rw [show p + k + (q + k) = p + q + 2 * k by omega, show p + k - (q + k) = p - q by omega,
    neg_one_zpow_add] at h; rw [h]; ring

/-- Counterexample showing that using `H 0, H 1` instead of `G 0, G 1` on the right-hand side
of the shifted self-product formula for `G (p + k) * G (q + k)` fails when `H ≠ G` (with
`G = Int.fib`, `H = Int.lucas` over `ℚ` at `p = 1, q = 0, k = 0`, giving `0 ≠ 2`). -/
theorem mul_shift_self_printed_H_seed_counterexample :
    ∃ (G H : ℤ → ℚ) (p q k : ℤ), IsGenFib G ∧ IsGenFib H ∧
      G (p + k) * G (q + k) ≠ 1 / 5 *
        (((3 * H 0 - H 1) * G (p + q + 2 * k) + (2 * H 1 - H 0) * G (p + q + 2 * k + 1)) +
          (-1 : ℚ) ^ q * ((2 * H 0 + H 1) * G (p - q) - (2 * H 1 - H 0) * G (p - q + 1)) *
            (-1 : ℚ) ^ k) := by
  refine ⟨fun n ↦ (Int.fib n : ℚ), fun n ↦ (Int.lucas n : ℚ), 1, 0, 0,
    isGenFib_int_fib, isGenFib_int_lucas, ?_⟩; norm_num

/-- Division-free linear binomial Fibonacci summation with step `2` over any commutative ring. -/
theorem sum_choose_genFib_add_two_mul_ring {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * G (a + 2 * (k : ℤ)) =
      (5 : R) ^ (n / 2) * (G (a + (n : ℤ) + 1) - (-1 : R) ^ n * G (a + (n : ℤ) - 1)) :=
  sum_choose_genFib_add_two_aux hG n a

/-- Linear binomial Fibonacci summation with step `2` over a field. -/
theorem sum_choose_genFib_add_two_mul {K : Type*} [Field K] {G : ℤ → K}
    (hG : IsGenFib G) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * G (p + q + 2 * (k : ℤ)) =
      (5 : K) ^ ((n : ℤ) / 2) *
        (G (p + q + (n : ℤ) + 1) - (-1 : K) ^ n * G (p + q + (n : ℤ) - 1)) := by
  have h := sum_choose_genFib_add_two_mul_ring hG (p + q) n
  have hdiv : ((n : ℤ) / 2) = ((n / 2 : ℕ) : ℤ) := by omega
  rwa [hdiv, zpow_natCast]

/-- Alternating binomial sum `∑ k, C(n, k) * (-1)^k = kronDelta n 0`. -/
theorem sum_choose_neg_one_pow {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (-1 : R) ^ k =
      kronDelta (R := R) n 0 := by
  simpa only [mul_one] using sum_choose_neg_one_pow_genFib_const (R := R) 0 (fun _ ↦ 1) n

private theorem sum_choose_neg_one_pow_shift {R : Type*} [CommRing R] (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (-1 : R) ^ (k + j) =
      (-1 : R) ^ j * kronDelta (R := R) n 0 := by
  rw [← sum_choose_neg_one_pow (R := R) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring

/-- First alternating binomial moment `∑ k, C(n, k) * (-1)^k * k = -kronDelta n 1`. -/
theorem sum_choose_neg_one_pow_mul_nat {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (-1 : R) ^ k * (k : R) =
      -kronDelta (R := R) n 1 := by
  rcases n with _ | m; · simp [kronDelta_def]
  · rw [show ∑ k ∈ Finset.range (m + 2), (Nat.choose (m + 1) k : R) * (-1 : R) ^ k * (k : R) =
        ∑ k ∈ Finset.range (m + 2), (Nat.choose (m + 1) k : R) * (k : R) * (-1 : R) ^ k by
      refine Finset.sum_congr rfl fun k _ ↦ by ring,
      sum_choose_succ_mul m (fun k ↦ (-1 : R) ^ k), sum_choose_neg_one_pow_shift m 1, pow_one]
    have hk := mul_kronDelta_zero (fun i ↦ ((i + 1 : ℕ) : R)) m
    rw [kronDelta_succ_succ]; linear_combination -hk

/-- Second alternating binomial moment
`∑ k, C(n, k) * (-1)^k * k^2 = -kronDelta n 1 + 2 * kronDelta n 2`. -/
theorem sum_choose_neg_one_pow_mul_sq {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (-1 : R) ^ k * (k : R) ^ 2 =
      -kronDelta (R := R) n 1 + 2 * kronDelta (R := R) n 2 := by
  rcases n with _ | _ | m; · simp [kronDelta_def]
  · simp [Finset.sum_range_succ, kronDelta_def]
  · rw [show ∑ k ∈ Finset.range (m + 3), (Nat.choose (m + 2) k : R) * (-1 : R) ^ k * (k : R) ^ 2 =
        ∑ k ∈ Finset.range (m + 3), (Nat.choose (m + 2) k : R) * (k : R) ^ 2 * (-1 : R) ^ k by
      refine Finset.sum_congr rfl fun k _ ↦ by ring,
      sum_choose_add_two_mul_sq m (fun k ↦ (-1 : R) ^ k), sum_choose_neg_one_pow_shift m 2,
      sum_choose_neg_one_pow_shift (m + 1) 1, kronDelta_succ_zero, mul_zero, mul_zero, add_zero,
      show (-1 : R) ^ 2 = 1 by norm_num,
      show kronDelta (R := R) (m + 2) 1 = 0 by rw [kronDelta_succ_succ, kronDelta_succ_zero],
      show kronDelta (R := R) (m + 2) 2 = kronDelta (R := R) m 0 by
        rw [kronDelta_succ_succ, kronDelta_succ_succ]]
    have hk := mul_kronDelta_zero (fun i ↦ ((i + 2 : ℕ) : R) * ((i + 1 : ℕ) : R)) m
    linear_combination hk

/-- Plain binomial sum `∑ k, C(n, k) = 2 ^ n`. -/
theorem sum_choose_eq_two_pow {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) = (2 : R) ^ n := by
  have h := sum_choose_mul_pow_eq (R := R) n 1; simp only [one_pow, mul_one] at h; rw [h]; norm_num

/-- Division-free first binomial moment `∑ k, C(n, k) * k = n * 2 ^ (n - 1)` for `1 ≤ n`. -/
theorem sum_choose_mul_nat_ring {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (k : R) = (n : R) * (2 : R) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  simpa only [mul_one, sum_choose_eq_two_pow] using sum_choose_succ_mul m (fun _ ↦ (1 : R))

/-- First binomial moment `∑ k, C(n, k) * k = n * 2 ^ (n - 1)` over a field. -/
theorem sum_choose_mul_nat {K : Type*} [Field K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (k : K) =
      (n : K) * (2 : K) ^ ((n : ℤ) - 1) := by
  rcases n with _ | m; · simp
  · have h := sum_choose_mul_nat_ring (R := K) (Nat.succ_pos m); rw [Nat.add_one_sub_one] at h
    rwa [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; omega, zpow_natCast]

/-- Division-free second binomial moment `∑ k, C(n, k) * k^2 = n * (n + 1) * 2 ^ (n - 2)` for
`2 ≤ n`. -/
theorem sum_choose_mul_sq_ring {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (k : R) ^ 2 =
      (n : R) * ((n : R) + 1) * (2 : R) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  have h := sum_choose_add_two_mul_sq m (fun _ ↦ (1 : R))
  simp only [mul_one, sum_choose_eq_two_pow] at h; rw [h, pow_succ]; push_cast; ring

/-- Second binomial moment `∑ k, C(n, k) * k^2 = n * (n + 1) * 2 ^ (n - 2)` over a
characteristic-zero field. -/
theorem sum_choose_mul_sq {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (k : K) ^ 2 =
      (n : K) * ((n : K) + 1) * (2 : K) ^ ((n : ℤ) - 2) := by
  rcases n with _ | _ | m; · simp
  · simp [Finset.sum_range_succ, show (1 : ℤ) - 2 = -1 by norm_num]; field_simp; norm_num
  · have h := sum_choose_mul_sq_ring (R := K) (by omega : 2 ≤ m + 2); rw [Nat.add_sub_cancel] at h
    rwa [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; omega, zpow_natCast]

private theorem sum_choose_neg_one_pow_mul_cube {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (-1 : R) ^ k * (k : R) ^ 3 =
      6 * kronDelta (R := R) n 2 - kronDelta (R := R) n 1 - 6 * kronDelta (R := R) n 3 := by
  rcases n with _ | _ | _ | m; · simp [kronDelta_def]
  · simp [Finset.sum_range_succ, kronDelta_def]
  · simp [Finset.sum_range_succ, kronDelta_def]; norm_num
  · rw [show ∑ k ∈ Finset.range (m + 4), (Nat.choose (m + 3) k : R) * (-1 : R) ^ k * (k : R) ^ 3 =
        ∑ k ∈ Finset.range (m + 4), (Nat.choose (m + 3) k : R) * (k : R) ^ 3 * (-1 : R) ^ k by
      refine Finset.sum_congr rfl fun k _ ↦ by ring,
      sum_choose_add_three_mul_cube m (fun k ↦ (-1 : R) ^ k), sum_choose_neg_one_pow_shift m 3,
      sum_choose_neg_one_pow_shift (m + 1) 2, sum_choose_neg_one_pow_shift (m + 2) 1,
      show (-1 : R) ^ 3 = -1 by norm_num,
      show kronDelta (R := R) (m + 3) 2 = 0 by
        rw [kronDelta_succ_succ, kronDelta_succ_succ, kronDelta_succ_zero],
      show kronDelta (R := R) (m + 3) 1 = 0 by rw [kronDelta_succ_succ, kronDelta_succ_zero],
      show kronDelta (R := R) (m + 3) 3 = kronDelta (R := R) m 0 by
        rw [kronDelta_succ_succ, kronDelta_succ_succ, kronDelta_succ_succ]]
    simp only [kronDelta_succ_zero, mul_zero, add_zero]
    have hk := mul_kronDelta_zero
      (fun i ↦ ((i + 3 : ℕ) : R) * ((i + 2 : ℕ) : R) * ((i + 1 : ℕ) : R)) m
    linear_combination -hk

private theorem sum_choose_mul_pow_assoc {R : Type*} [CommRing R] (n p : ℕ) (x : R)
    (f : ℤ → R) (a s : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * (k : R) ^ p * x ^ k * f (a + s * (k : ℤ)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * (k : R) ^ p * (x ^ k * f (a + s * (k : ℤ))) :=
  Finset.sum_congr rfl fun k _ ↦ by ring

private theorem sum_choose_shift_pow {R : Type*} [CommRing R] (n j : ℕ) (x : R)
    (f : ℤ → R) (a s : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * (x ^ (k + j) * f (a + s * ((k + j : ℕ) : ℤ))) =
      x ^ j * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * x ^ k * f ((a + j * s) + s * (k : ℤ)) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add, show a + s * ((k + j : ℕ) : ℤ) = (a + j * s) + s * (k : ℤ) by push_cast; ring]; ring

private theorem sum_choose_mul_nat_one_step {K : Type*} [Field K] (f : ℤ → K)
    (x c : K) (s t : ℤ)
    (hstep : ∀ m : ℤ, f m + x * f (m + s) = c * f (m + t)) (n : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (k : K) * x ^ k * f (a + s * (k : ℤ)) =
      (n : K) * x * c ^ ((n : ℤ) - 1) * f (a + s + t * ((n : ℤ) - 1)) := by
  rcases n with _ | m; · simp
  · have h := sum_choose_mul_pow_assoc (R := K) (m + 1) 1 x f a s
    simp only [pow_one] at h
    rw [h, sum_choose_succ_mul m (fun k ↦ x ^ k * f (a + s * (k : ℤ))),
      sum_choose_shift_pow m 1 x f a s, Int.ofNat_one, one_mul,
      sum_choose_one_step f x c s t hstep m (a + s),
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; omega, zpow_natCast]
    ring

private theorem sum_choose_mul_sq_one_step {K : Type*} [Field K] (f : ℤ → K)
    (x c : K) (hc : c ≠ 0) (s t : ℤ)
    (hstep : ∀ m : ℤ, f m + x * f (m + s) = c * f (m + t)) (n : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * x ^ k * f (a + s * (k : ℤ)) =
      (n : K) * c ^ ((n : ℤ) - 2) *
        (((n : K) - 1) * x ^ 2 * f (a + 2 * s + t * ((n : ℤ) - 2)) +
          x * c * f (a + s + t * ((n : ℤ) - 1))) := by
  rcases n with _ | _ | m; · simp
  · simp [Finset.sum_range_succ]; field_simp
  · rw [sum_choose_mul_pow_assoc (m + 2) 2 x f a s,
      sum_choose_add_two_mul_sq m (fun k ↦ x ^ k * f (a + s * (k : ℤ))),
      sum_choose_shift_pow m 2 x f a s, sum_choose_shift_pow (m + 1) 1 x f a s, Int.ofNat_one,
      one_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, sum_choose_one_step f x c s t hstep m (a + 2 * s),
      sum_choose_one_step f x c s t hstep (m + 1) (a + s),
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; omega,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; omega, zpow_natCast,
      pow_succ' c m, show ((m + 2 : ℕ) : K) - 1 = ((m + 1 : ℕ) : K) by push_cast; ring]
    ring

private theorem sum_choose_mul_cube_one_step {K : Type*} [Field K] (f : ℤ → K)
    (x c : K) (hc : c ≠ 0) (s t : ℤ)
    (hstep : ∀ m : ℤ, f m + x * f (m + s) = c * f (m + t)) (n : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 3 * x ^ k * f (a + s * (k : ℤ)) =
      (n : K) * c ^ ((n : ℤ) - 3) *
        (((n : K) - 1) * ((n : K) - 2) * x ^ 3 * f (a + 3 * s + t * ((n : ℤ) - 3)) +
          3 * ((n : K) - 1) * x ^ 2 * c * f (a + 2 * s + t * ((n : ℤ) - 2)) +
          x * c ^ 2 * f (a + s + t * ((n : ℤ) - 1))) := by
  rcases n with _ | _ | _ | m; · simp
  · simp [Finset.sum_range_succ]; field_simp
  · simp only [zero_add, Nat.reduceAdd, Nat.cast_ofNat, Int.reduceSub, zpow_neg, zpow_ofNat,
      pow_one, sub_self, mul_zero, zero_mul, mul_neg, mul_one, add_zero, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.choose_self,
      Nat.choose_one_right, one_mul, mul_one]
    have hs := hstep (a + s)
    rw [show a + 2 * s = a + s + s by ring, show a + s * 2 = a + s + s by ring]
    field_simp; linear_combination 2 * x * hs
  · rw [sum_choose_mul_pow_assoc (m + 3) 3 x f a s,
      sum_choose_add_three_mul_cube m (fun k ↦ x ^ k * f (a + s * (k : ℤ))),
      sum_choose_shift_pow m 3 x f a s, sum_choose_shift_pow (m + 1) 2 x f a s,
      sum_choose_shift_pow (m + 2) 1 x f a s, Int.ofNat_one, one_mul, show ((2 : ℕ) : ℤ) = 2 by rfl,
      show ((3 : ℕ) : ℤ) = 3 by rfl, sum_choose_one_step f x c s t hstep m (a + 3 * s),
      sum_choose_one_step f x c s t hstep (m + 1) (a + 2 * s),
      sum_choose_one_step f x c s t hstep (m + 2) (a + s),
      show ((m + 3 : ℕ) : ℤ) - 3 = (m : ℤ) by push_cast; omega,
      show ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) by push_cast; omega,
      show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by push_cast; omega, zpow_natCast,
      pow_succ' c m, show c ^ (m + 2) = c ^ 2 * c ^ m by rw [pow_add]; ring,
      show ((m + 3 : ℕ) : K) - 1 = ((m + 2 : ℕ) : K) by push_cast; ring,
      show ((m + 3 : ℕ) : K) - 2 = ((m + 1 : ℕ) : K) by push_cast; ring]
    ring

private theorem sum_choose_mul_nat_two_step {K : Type*} [Field K] (f : ℤ → K) (x : K) (t : ℤ)
    (hx : x ^ 2 = 1)
    (hstep : ∀ m : ℤ, f m + 2 * x * f (m + 2 * t) + f (m + 4 * t) = 5 * f (m + 2 * t))
    (h1eq : ∀ a : ℤ, f a + x * f (a + 2 * t) = x * (f (a + t + 1) + f (a + t - 1)))
    (h0eq : ∀ a : ℤ, f a = f (a + 1) - f (a - 1)) (n : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (k : K) * x ^ k *
        f (a + 2 * t * (k : ℤ)) =
      x ^ n * (5 : K) ^ (((n : ℤ) - 1) / 2) * (n : K) *
        (f (a + t * (n : ℤ) + t + 1) + (-1 : K) ^ n * f (a + t * (n : ℤ) + t - 1)) := by
  rcases n with _ | m; · simp
  · have h := sum_choose_mul_pow_assoc (R := K) (m + 1) 1 x f a (2 * t)
    simp only [pow_one] at h
    rw [h, sum_choose_succ_mul m (fun k ↦ x ^ k * f (a + 2 * t * (k : ℤ))),
      sum_choose_shift_pow m 1 x f a (2 * t), Int.ofNat_one, one_mul,
      sum_choose_two_step f x t hx hstep h1eq h0eq m (a + 2 * t),
      show (((m + 1 : ℕ) : ℤ) - 1) / 2 = ((m / 2 : ℕ) : ℤ) by omega, zpow_natCast,
      pow_succ' x m, pow_succ' (-1 : K) m,
      show a + 2 * t + t * (m : ℤ) + 1 = a + t * ((m + 1 : ℕ) : ℤ) + t + 1 by push_cast; ring,
      show a + 2 * t + t * (m : ℤ) - 1 = a + t * ((m + 1 : ℕ) : ℤ) + t - 1 by push_cast; ring]
    ring

private theorem sum_choose_mul_sq_two_step {K : Type*} [Field K] (f : ℤ → K) (x : K) (t : ℤ)
    (hx : x ^ 2 = 1)
    (hstep : ∀ m : ℤ, f m + 2 * x * f (m + 2 * t) + f (m + 4 * t) = 5 * f (m + 2 * t))
    (h1eq : ∀ a : ℤ, f a + x * f (a + 2 * t) = x * (f (a + t + 1) + f (a + t - 1)))
    (h0eq : ∀ a : ℤ, f a = f (a + 1) - f (a - 1)) (n : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (k : K) ^ 2 * x ^ k *
        f (a + 2 * t * (k : ℤ)) =
      x ^ n * (5 : K) ^ (((n : ℤ) - 1) / 2) * (n : K) *
          (f (a + t * (n : ℤ) + t + 1) + (-1 : K) ^ n * f (a + t * (n : ℤ) + t - 1)) +
        x ^ n * (5 : K) ^ ((n : ℤ) / 2 - 1) * (n : K) * ((n : K) - 1) *
          (f (a + t * (n : ℤ) + 2 * t + 1) - (-1 : K) ^ n * f (a + t * (n : ℤ) + 2 * t - 1)) := by
  rcases n with _ | _ | m; · simp
  · have h0 := h0eq (a + 2 * t)
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, Nat.choose_self, one_pow, one_mul,
      pow_one, sub_self, mul_one]
    rw [show a + t + t + 1 = a + 2 * t + 1 by ring, show a + t + t - 1 = a + 2 * t - 1 by ring,
      show (0 : ℤ) / 2 = 0 by norm_num, zpow_zero]; linear_combination x * h0
  · rw [sum_choose_mul_pow_assoc (m + 2) 2 x f a (2 * t),
      sum_choose_add_two_mul_sq m (fun k ↦ x ^ k * f (a + 2 * t * (k : ℤ))),
      sum_choose_shift_pow m 2 x f a (2 * t), sum_choose_shift_pow (m + 1) 1 x f a (2 * t),
      Int.ofNat_one, one_mul, show ((2 : ℕ) : ℤ) * (2 * t) = 4 * t by ring,
      sum_choose_two_step f x t hx hstep h1eq h0eq m (a + 4 * t),
      sum_choose_two_step f x t hx hstep h1eq h0eq (m + 1) (a + 2 * t),
      show (((m + 2 : ℕ) : ℤ) - 1) / 2 = (((m + 1) / 2 : ℕ) : ℤ) by omega,
      show ((m + 2 : ℕ) : ℤ) / 2 - 1 = ((m / 2 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast,
      show (-1 : K) ^ (m + 2) = (-1 : K) ^ m by rw [pow_add]; norm_num, pow_succ' (-1 : K) m,
      show a + 4 * t + t * (m : ℤ) + 1 = a + t * ((m + 2 : ℕ) : ℤ) + 2 * t + 1 by push_cast; ring,
      show a + 4 * t + t * (m : ℤ) - 1 = a + t * ((m + 2 : ℕ) : ℤ) + 2 * t - 1 by push_cast; ring,
      show a + 2 * t + t * ((m + 1 : ℕ) : ℤ) + 1 = a + t * ((m + 2 : ℕ) : ℤ) + t + 1 by
        push_cast; ring,
      show a + 2 * t + t * ((m + 1 : ℕ) : ℤ) - 1 = a + t * ((m + 2 : ℕ) : ℤ) + t - 1 by
        push_cast; ring,
      show ((m + 2 : ℕ) : K) - 1 = ((m + 1 : ℕ) : K) by push_cast; ring]
    rcases sq_eq_one_iff.mp hx with rfl | rfl <;> ring

private theorem sum_choose_mul_cube_two_step {K : Type*} [Field K] [CharZero K]
    (f : ℤ → K) (x : K) (t : ℤ) (hx : x ^ 2 = 1)
    (hstep : ∀ m : ℤ, f m + 2 * x * f (m + 2 * t) + f (m + 4 * t) = 5 * f (m + 2 * t))
    (h1eq : ∀ a : ℤ, f a + x * f (a + 2 * t) = x * (f (a + t + 1) + f (a + t - 1)))
    (h0eq : ∀ a : ℤ, f a = f (a + 1) - f (a - 1)) (n : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (k : K) ^ 3 * x ^ k *
        f (a + 2 * t * (k : ℤ)) =
      x ^ n * (5 : K) ^ (((n : ℤ) - 1) / 2 - 1) * (n : K) *
          (5 * (f (a + t * (n : ℤ) + t + 1) + (-1 : K) ^ n * f (a + t * (n : ℤ) + t - 1)) +
            ((n : K) - 1) * ((n : K) - 2) *
              (f (a + t * (n : ℤ) + 3 * t + 1) +
                (-1 : K) ^ n * f (a + t * (n : ℤ) + 3 * t - 1))) +
        x ^ n * (5 : K) ^ ((n : ℤ) / 2 - 1) * 3 * (n : K) * ((n : K) - 1) *
          (f (a + t * (n : ℤ) + 2 * t + 1) - (-1 : K) ^ n * f (a + t * (n : ℤ) + 2 * t - 1)) := by
  rcases n with _ | _ | _ | m; · simp
  · have h0 := h0eq (a + 2 * t)
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, Nat.choose_self, one_pow, one_mul,
      pow_one, sub_self, mul_one]
    rw [show a + t + t + 1 = a + 2 * t + 1 by ring, show a + t + t - 1 = a + 2 * t - 1 by ring,
      show (0 : ℤ) / 2 - 1 = -1 by norm_num, zpow_neg_one]; linear_combination x * h0
  · simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, Nat.choose_self, Nat.choose_one_right,
      Nat.cast_ofNat, pow_one, one_mul, mul_one]
    have h1 := h1eq (a + 2 * t); have h0 := h0eq (a + 4 * t)
    rw [show a + 2 * t + 2 * t = a + 4 * t by ring, show a + 2 * t + t + 1 = a + 3 * t + 1 by ring,
      show a + 2 * t + t - 1 = a + 3 * t - 1 by ring] at h1
    rw [show a + t * 2 + t + 1 = a + 3 * t + 1 by ring,
      show a + t * 2 + t - 1 = a + 3 * t - 1 by ring,
      show a + t * 2 + 2 * t + 1 = a + 4 * t + 1 by ring,
      show a + t * 2 + 2 * t - 1 = a + 4 * t - 1 by ring, show a + 2 * t * 2 = a + 4 * t by ring]
    rcases sq_eq_one_iff.mp hx with rfl | rfl
    · norm_num at h1 ⊢; linear_combination 2 * h1 + 6 * h0
    · norm_num at h1 ⊢; linear_combination -2 * h1 + 6 * h0
  · rw [sum_choose_mul_pow_assoc (m + 3) 3 x f a (2 * t),
      sum_choose_add_three_mul_cube m (fun k ↦ x ^ k * f (a + 2 * t * (k : ℤ))),
      sum_choose_shift_pow m 3 x f a (2 * t), sum_choose_shift_pow (m + 1) 2 x f a (2 * t),
      sum_choose_shift_pow (m + 2) 1 x f a (2 * t), Int.ofNat_one, one_mul,
      show ((2 : ℕ) : ℤ) * (2 * t) = 4 * t by ring, show ((3 : ℕ) : ℤ) * (2 * t) = 6 * t by ring,
      sum_choose_two_step f x t hx hstep h1eq h0eq m (a + 6 * t),
      sum_choose_two_step f x t hx hstep h1eq h0eq (m + 1) (a + 4 * t),
      sum_choose_two_step f x t hx hstep h1eq h0eq (m + 2) (a + 2 * t),
      show (((m + 3 : ℕ) : ℤ) - 1) / 2 - 1 = ((m / 2 : ℕ) : ℤ) by omega,
      show ((m + 3 : ℕ) : ℤ) / 2 - 1 = (((m + 1) / 2 : ℕ) : ℤ) by omega,
      show (m + 2) / 2 = m / 2 + 1 by omega, zpow_natCast, zpow_natCast, pow_succ' (5 : K) (m / 2),
      show (-1 : K) ^ (m + 3) = -(-1 : K) ^ m by rw [pow_add]; norm_num,
      show (-1 : K) ^ (m + 2) = (-1 : K) ^ m by rw [pow_add]; norm_num, pow_succ' (-1 : K) m,
      show a + 6 * t + t * (m : ℤ) + 1 = a + t * ((m + 3 : ℕ) : ℤ) + 3 * t + 1 by push_cast; ring,
      show a + 6 * t + t * (m : ℤ) - 1 = a + t * ((m + 3 : ℕ) : ℤ) + 3 * t - 1 by push_cast; ring,
      show a + 4 * t + t * ((m + 1 : ℕ) : ℤ) + 1 = a + t * ((m + 3 : ℕ) : ℤ) + 2 * t + 1 by
        push_cast; ring,
      show a + 4 * t + t * ((m + 1 : ℕ) : ℤ) - 1 = a + t * ((m + 3 : ℕ) : ℤ) + 2 * t - 1 by
        push_cast; ring,
      show a + 2 * t + t * ((m + 2 : ℕ) : ℤ) + 1 = a + t * ((m + 3 : ℕ) : ℤ) + t + 1 by
        push_cast; ring,
      show a + 2 * t + t * ((m + 2 : ℕ) : ℤ) - 1 = a + t * ((m + 3 : ℕ) : ℤ) + t - 1 by
        push_cast; ring,
      show ((m + 3 : ℕ) : K) - 1 = ((m + 2 : ℕ) : K) by push_cast; ring,
      show ((m + 3 : ℕ) : K) - 2 = ((m + 1 : ℕ) : K) by push_cast; ring]
    rcases sq_eq_one_iff.mp hx with rfl | rfl <;> ring

private theorem sum_choose_neg_one_pow_mul_const {R : Type*} [CommRing R] (w : ℕ → R) (c : R)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * w k * (-1 : R) ^ k * c =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (-1 : R) ^ k * w k) * c := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem five_mul_sum_choose_quad_split_w {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q b d : ℤ) (x : K) (w : ℕ → K) (n : ℕ) :
    5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * w k * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)) =
      (3 * H 0 - H 1) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * w k * x ^ k * G (p + q + (b + d) * (k : ℤ)) +
      (2 * H 1 - H 0) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * w k * x ^ k * G (p + q + 1 + (b + d) * (k : ℤ)) +
      (-1 : K) ^ q * (2 * H 0 + H 1) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * w k * ((-1 : K) ^ d * x) ^ k * G (p - q + (b - d) * (k : ℤ)) -
      (-1 : K) ^ q * (2 * H 1 - H 0) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * w k * ((-1 : K) ^ d * x) ^ k *
          G (p - q + 1 + (b - d) * (k : ℤ)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod := hG.five_mul_mul_swap hH (p + b * (k : ℤ)) (q + d * (k : ℤ))
  simp only [Int.cast_negOnePow K] at hprod
  rw [show p + b * (k : ℤ) + (q + d * (k : ℤ)) = p + q + (b + d) * (k : ℤ) by ring,
    show p + q + (b + d) * (k : ℤ) + 1 = p + q + 1 + (b + d) * (k : ℤ) by ring,
    show p + b * (k : ℤ) - (q + d * (k : ℤ)) = p - q + (b - d) * (k : ℤ) by ring,
    show p - q + (b - d) * (k : ℤ) + 1 = p - q + 1 + (b - d) * (k : ℤ) by ring,
    neg_one_zpow_add, zpow_mul, zpow_natCast] at hprod
  rw [show 5 * ((Nat.choose n k : K) * w k * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ))) =
      (Nat.choose n k : K) * w k * x ^ k * (5 * (G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)))) by
    ring, hprod, mul_pow]; ring

private theorem step_zero {R : Type*} [CommRing R] (G : ℤ → R) (m : ℤ) :
    G m + (1 : R) * G (m + 0) = 2 * G (m + 0) := by simp; ring

private theorem step_one {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (1 : R) * G (m + 1) = 1 * G (m + 2) := by
  rw [one_mul, one_mul, add_comm, hG.apply_add_two m]

private theorem step_one_neg {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (-1 : R) * G (m + 1) = (-1 : R) * G (m - 1) := by
  have h := hG.apply_add_two (m - 1)
  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at h; linear_combination -h

private theorem step_two_neg {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (-1 : R) * G (m + 2) = (-1 : R) * G (m + 1) := by
  have h := hG.apply_add_two m; linear_combination -h

private theorem step_three {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (1 : R) * G (m + 3) = 2 * G (m + 2) := by
  have h1 := hG.apply_add_two m; have h2 := hG.apply_add_two (m + 1)
  rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h2
  linear_combination h2 - h1

private theorem step_three_neg {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (-1 : R) * G (m + 3) = (-2 : R) * G (m + 1) := by
  have h1 := hG.apply_add_two m; have h2 := hG.apply_add_two (m + 1)
  rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h2
  linear_combination -h1 - h2

private theorem step_four {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (1 : R) * G (m + 4) = 3 * G (m + 2) := by
  have h2 := step_three hG (m + 1); have h3 := hG.apply_add_two (m + 1)
  rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega] at h2
  rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h3
  have h0 := hG.apply_add_two m; linear_combination h2 + 2 * h3 - h0

private theorem two_step_prodsec1_shift {K : Type*} [CommRing K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) (j : ℤ) (s : K) :
    (3 * H 0 - H 1) * (G (p + q + (n : ℤ) + j + 1) + s * G (p + q + (n : ℤ) + j - 1)) +
      (2 * H 1 - H 0) * (G (p + q + 1 + (n : ℤ) + j + 1) +
        s * G (p + q + 1 + (n : ℤ) + j - 1)) =
      2 * G (p + (n : ℤ)) * (H (q + (j + 1)) + s * H (q + (j - 1))) +
        G (p + (n : ℤ) - 1) * (H (q + j) + s * H (q + (j - 2))) +
        G (p + (n : ℤ) + 1) * (H (q + (j + 2)) + s * H (q + j)) := by
  have hp := hG.prodsec1 hH (p + n) (q + j + 1); have hm := hG.prodsec1 hH (p + n) (q + j - 1)
  rw [show p + (n : ℤ) + (q + j + 1) = p + q + (n : ℤ) + j + 1 by omega,
    show p + q + (n : ℤ) + j + 1 + 1 = p + q + 1 + (n : ℤ) + j + 1 by omega,
    show q + j + 1 - 1 = q + j by omega, show q + j + 1 + 1 = q + (j + 2) by omega,
    show q + j + 1 = q + (j + 1) by omega] at hp
  rw [show p + (n : ℤ) + (q + j - 1) = p + q + (n : ℤ) + j - 1 by omega,
    show p + q + (n : ℤ) + j - 1 + 1 = p + q + 1 + (n : ℤ) + j - 1 by omega,
    show q + j - 1 - 1 = q + (j - 2) by omega, show q + j - 1 + 1 = q + j by omega,
    show q + j - 1 = q + (j - 1) by omega] at hm
  linear_combination hp + s * hm

private theorem sum_choose_two_step_genFib_one {K : Type*} [Field K] {G : ℤ → K}
    (hG : IsGenFib G) (w : ℕ → K) (n : ℕ) (a : ℤ) :
    ((∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * w k * (1 : K) ^ k * G (a + 2 * 1 * (k : ℤ))) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * w k * G (a + 2 * (k : ℤ))) ∧
    ((∀ m : ℤ, G m + 2 * (1 : K) * G (m + 2 * 1) + G (m + 4 * 1) = 5 * G (m + 2 * 1)) ∧
      (∀ b : ℤ, G b + 1 * G (b + 2 * 1) = 1 * (G (b + 1 + 1) + G (b + 1 - 1))) ∧
      (∀ b : ℤ, G b = G (b + 1) - G (b - 1))) := by
  refine ⟨Finset.sum_congr rfl fun k _ ↦ by simp, fun m ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · have h5 := hG.sub_two_add_two_mul_add_add_two (m + 2)
    rw [show m + 2 - 2 = m by omega, show m + 2 + 2 = m + 4 by omega] at h5
    simpa [mul_one] using h5
  · rw [show b + 2 * 1 = b + 2 by omega, show b + 1 + 1 = b + 2 by omega,
      show b + 1 - 1 = b by omega]; ring
  · rw [hG.apply_sub_one b]; ring

/-! ### Section 13: Quadratic Binomial Summation Identities (x = 1) -/

/-- Quadratic binomial summation `∑ C(n, k) G_{p+k} H_{q+k}` (`x = 1`, weight `1`). -/
theorem sum_choose_mul_add_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * ((5 : K) ^ ((n : ℤ) / 2) *
          (2 * G (p + (n : ℤ)) * (H (q + 1) - (-1 : K) ^ n * H (q - 1)) +
            G (p + (n : ℤ) - 1) * (H q - (-1 : K) ^ n * H (q - 2)) +
            G (p + (n : ℤ) + 1) * (H (q + 2) - (-1 : K) ^ n * H q)) +
        kronDelta n 0 * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_quad_split_w hG hH p q 1 1 1 (fun _ ↦ 1) n
  simp only [one_pow, one_mul, mul_one, show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num] at hl
  rw [hl, sum_choose_genFib_add_two_aux hG n (p + q),
    sum_choose_genFib_add_two_aux hG n (p + q + 1),
    sum_choose_neg_one_pow_genFib_const (p - q) G n,
    sum_choose_neg_one_pow_genFib_const (p - q + 1) G n,
    show (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) by omega, zpow_natCast,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  have hp := two_step_prodsec1_shift hG hH p q n 0 (-(-1 : K) ^ n)
  simp only [add_zero, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
    show (0 : ℤ) - 2 = -2 by rfl, show (0 : ℤ) + 2 = 2 by rfl,
    show ∀ u : ℤ, u + -1 = u - 1 by intro; ring,
    show ∀ u : ℤ, u + -2 = u - 2 by intro; ring] at hp
  linear_combination (5 : K) ^ (n / 2) * hp + kronDelta (R := K) n 0 * hG.prodsec2 hH p q

/-- Quadratic binomial summation `∑ C(n, k) k G_{p+k} H_{q+k}` (`x = 1`, weight `k`). -/
theorem sum_choose_mul_nat_mul_add_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * ((5 : K) ^ (((n : ℤ) - 1) / 2) * (n : K) *
          (2 * G (p + (n : ℤ)) * (H (q + 2) + (-1 : K) ^ n * H q) +
            G (p + (n : ℤ) - 1) * (H (q + 1) + (-1 : K) ^ n * H (q - 1)) +
            G (p + (n : ℤ) + 1) * (H (q + 3) + (-1 : K) ^ n * H (q + 1))) -
        kronDelta n 1 * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_quad_split_w hG hH p q 1 1 1 (fun k ↦ (k : K)) n
  simp only [one_pow, one_mul, mul_one, show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num] at hl
  have h2 := sum_choose_two_step_genFib_one hG (fun k ↦ (k : K)) n
  have hs1 := sum_choose_mul_nat_two_step G 1 1 (by norm_num) (h2 (p + q)).2.1
    (h2 (p + q)).2.2.1 (h2 (p + q)).2.2.2 n (p + q)
  have hs2 := sum_choose_mul_nat_two_step G 1 1 (by norm_num) (h2 (p + q + 1)).2.1
    (h2 (p + q + 1)).2.2.1 (h2 (p + q + 1)).2.2.2 n (p + q + 1)
  rw [(h2 (p + q)).1] at hs1; rw [(h2 (p + q + 1)).1] at hs2
  simp only [one_pow, one_mul] at hs1 hs2
  rw [hl, hs1, hs2, sum_choose_neg_one_pow_mul_const, sum_choose_neg_one_pow_mul_nat,
    sum_choose_neg_one_pow_mul_const, sum_choose_neg_one_pow_mul_nat,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  have hp := two_step_prodsec1_shift hG hH p q n 1 ((-1 : K) ^ n)
  simp only [show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl, add_zero,
    show (1 : ℤ) - 2 = -1 by rfl, show (1 : ℤ) + 2 = 3 by rfl,
    show ∀ u : ℤ, u + -1 = u - 1 by intro; ring] at hp
  linear_combination (5 : K) ^ (((n : ℤ) - 1) / 2) * (n : K) * hp -
    kronDelta (R := K) n 1 * hG.prodsec2 hH p q

/-- Quadratic binomial summation `∑ C(n, k) k^2 G_{p+k} H_{q+k}` (`x = 1`, weight `k^2`). -/
theorem sum_choose_mul_sq_mul_add_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * ((5 : K) ^ (((n : ℤ) - 1) / 2) * (n : K) *
          (2 * G (p + (n : ℤ)) * (H (q + 2) + (-1 : K) ^ n * H q) +
            G (p + (n : ℤ) - 1) * (H (q + 1) + (-1 : K) ^ n * H (q - 1)) +
            G (p + (n : ℤ) + 1) * (H (q + 3) + (-1 : K) ^ n * H (q + 1))) +
        (5 : K) ^ ((n : ℤ) / 2 - 1) * (n : K) * ((n : K) - 1) *
          (2 * G (p + (n : ℤ)) * (H (q + 3) - (-1 : K) ^ n * H (q + 1)) +
            G (p + (n : ℤ) - 1) * (H (q + 2) - (-1 : K) ^ n * H q) +
            G (p + (n : ℤ) + 1) * (H (q + 4) - (-1 : K) ^ n * H (q + 2))) +
        (2 * kronDelta n 2 - kronDelta n 1) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_quad_split_w hG hH p q 1 1 1 (fun k ↦ (k : K) ^ 2) n
  simp only [one_pow, one_mul, mul_one, show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num] at hl
  have h2 := sum_choose_two_step_genFib_one hG (fun k ↦ (k : K) ^ 2) n
  have hs1 := sum_choose_mul_sq_two_step G 1 1 (by norm_num) (h2 (p + q)).2.1
    (h2 (p + q)).2.2.1 (h2 (p + q)).2.2.2 n (p + q)
  have hs2 := sum_choose_mul_sq_two_step G 1 1 (by norm_num) (h2 (p + q + 1)).2.1
    (h2 (p + q + 1)).2.2.1 (h2 (p + q + 1)).2.2.2 n (p + q + 1)
  rw [(h2 (p + q)).1] at hs1; rw [(h2 (p + q + 1)).1] at hs2
  simp only [one_pow, one_mul, show (2 : ℤ) * 1 = 2 by rfl] at hs1 hs2
  rw [hl, hs1, hs2, sum_choose_neg_one_pow_mul_const, sum_choose_neg_one_pow_mul_sq,
    sum_choose_neg_one_pow_mul_const, sum_choose_neg_one_pow_mul_sq,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  have hp1 := two_step_prodsec1_shift hG hH p q n 1 ((-1 : K) ^ n)
  have hp2 := two_step_prodsec1_shift hG hH p q n 2 (-(-1 : K) ^ n)
  simp only [show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl, add_zero,
    show (1 : ℤ) - 2 = -1 by rfl, show (1 : ℤ) + 2 = 3 by rfl,
    show ∀ u : ℤ, u + -1 = u - 1 by intro; ring] at hp1
  simp only [show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) - 1 = 1 by rfl,
    show (2 : ℤ) - 2 = 0 by rfl, add_zero, show (2 : ℤ) + 2 = 4 by rfl] at hp2
  linear_combination (5 : K) ^ (((n : ℤ) - 1) / 2) * (n : K) * hp1 +
    (5 : K) ^ ((n : ℤ) / 2 - 1) * (n : K) * ((n : K) - 1) * hp2 +
    (2 * kronDelta (R := K) n 2 - kronDelta (R := K) n 1) * hG.prodsec2 hH p q

/-- Quadratic binomial summation `∑ C(n, k) k^3 G_{p+k} H_{q+k}` (`x = 1`, weight `k^3`). -/
theorem sum_choose_mul_cube_mul_add_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 3 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * ((5 : K) ^ (((n : ℤ) - 1) / 2 - 1) * (n : K) *
          (5 * (2 * G (p + (n : ℤ)) * (H (q + 2) + (-1 : K) ^ n * H q) +
              G (p + (n : ℤ) - 1) * (H (q + 1) + (-1 : K) ^ n * H (q - 1)) +
              G (p + (n : ℤ) + 1) * (H (q + 3) + (-1 : K) ^ n * H (q + 1))) +
            ((n : K) - 1) * ((n : K) - 2) *
              (2 * G (p + (n : ℤ)) * (H (q + 4) + (-1 : K) ^ n * H (q + 2)) +
                G (p + (n : ℤ) - 1) * (H (q + 3) + (-1 : K) ^ n * H (q + 1)) +
                G (p + (n : ℤ) + 1) * (H (q + 5) + (-1 : K) ^ n * H (q + 3)))) +
        (5 : K) ^ ((n : ℤ) / 2 - 1) * 3 * (n : K) * ((n : K) - 1) *
          (2 * G (p + (n : ℤ)) * (H (q + 3) - (-1 : K) ^ n * H (q + 1)) +
            G (p + (n : ℤ) - 1) * (H (q + 2) - (-1 : K) ^ n * H q) +
            G (p + (n : ℤ) + 1) * (H (q + 4) - (-1 : K) ^ n * H (q + 2))) +
        (6 * kronDelta n 2 - kronDelta n 1 - 6 * kronDelta n 3) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_quad_split_w hG hH p q 1 1 1 (fun k ↦ (k : K) ^ 3) n
  simp only [one_pow, one_mul, mul_one, show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num] at hl
  have h2 := sum_choose_two_step_genFib_one hG (fun k ↦ (k : K) ^ 3) n
  have hs1 := sum_choose_mul_cube_two_step G 1 1 (by norm_num) (h2 (p + q)).2.1
    (h2 (p + q)).2.2.1 (h2 (p + q)).2.2.2 n (p + q)
  have hs2 := sum_choose_mul_cube_two_step G 1 1 (by norm_num) (h2 (p + q + 1)).2.1
    (h2 (p + q + 1)).2.2.1 (h2 (p + q + 1)).2.2.2 n (p + q + 1)
  rw [(h2 (p + q)).1] at hs1; rw [(h2 (p + q + 1)).1] at hs2
  simp only [one_pow, one_mul, show (2 : ℤ) * 1 = 2 by rfl, show (3 : ℤ) * 1 = 3 by rfl] at hs1 hs2
  rw [hl, hs1, hs2, sum_choose_neg_one_pow_mul_const, sum_choose_neg_one_pow_mul_cube,
    sum_choose_neg_one_pow_mul_const, sum_choose_neg_one_pow_mul_cube,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  have hp1 := two_step_prodsec1_shift hG hH p q n 1 ((-1 : K) ^ n)
  have hp2 := two_step_prodsec1_shift hG hH p q n 2 (-(-1 : K) ^ n)
  have hp3 := two_step_prodsec1_shift hG hH p q n 3 ((-1 : K) ^ n)
  simp only [Int.reduceAdd, Int.reduceSub, add_zero,
    show ∀ u : ℤ, u + -1 = u - 1 by intro; ring] at hp1 hp2 hp3
  linear_combination (5 : K) ^ (((n : ℤ) - 1) / 2 - 1) * (n : K) *
      (5 * hp1 + ((n : K) - 1) * ((n : K) - 2) * hp3) +
    (5 : K) ^ ((n : ℤ) / 2 - 1) * 3 * (n : K) * ((n : K) - 1) * hp2 +
    (6 * kronDelta (R := K) n 2 - kronDelta (R := K) n 1 - 6 * kronDelta (R := K) n 3) *
      hG.prodsec2 hH p q

private theorem quad_one_one_deg0 {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q b d : ℤ) (x c₁ c₂ : K) (t₁ t₂ : ℤ)
    (h₁ : ∀ m : ℤ, G m + x * G (m + (b + d)) = c₁ * G (m + t₁))
    (h₂ : ∀ m : ℤ, G m + ((-1 : K) ^ d * x) * G (m + (b - d)) = c₂ * G (m + t₂))
    (n : ℕ) (u₁ v₁ u₂ v₂ : ℤ) (hu₁ : u₁ + v₁ = p + q + t₁ * (n : ℤ))
    (hu₂ : u₂ - v₂ = p - q + t₂ * (n : ℤ)) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)) =
      1 / 5 * (c₁ ^ n * (2 * G u₁ * H v₁ + G (u₁ - 1) * H (v₁ - 1) +
          G (u₁ + 1) * H (v₁ + 1)) +
        (-1 : K) ^ (q - v₂) * c₂ ^ n * (3 * G u₂ * H v₂ -
          G (u₂ - 1) * H (v₂ - 1) - G (u₂ + 1) * H (v₂ + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_quad_split_w hG hH p q b d x (fun _ ↦ 1) n
  simp only [mul_one] at hl
  rw [hl, sum_choose_one_step G x c₁ (b + d) t₁ h₁ n (p + q),
    sum_choose_one_step G x c₁ (b + d) t₁ h₁ n (p + q + 1),
    sum_choose_one_step G ((-1 : K) ^ d * x) c₂ (b - d) t₂ h₂ n (p - q),
    sum_choose_one_step G ((-1 : K) ^ d * x) c₂ (b - d) t₂ h₂ n (p - q + 1)]
  have hs₁ := hG.prodsec1 hH u₁ v₁; have hs₂ := hG.prodsec2 hH u₂ v₂
  rw [hu₁] at hs₁; rw [hu₂] at hs₂
  rw [show p + q + 1 + t₁ * (n : ℤ) = p + q + t₁ * (n : ℤ) + 1 by omega,
    show p - q + 1 + t₂ * (n : ℤ) = p - q + t₂ * (n : ℤ) + 1 by omega,
    show (-1 : K) ^ q = (-1 : K) ^ (q - v₂) * (-1 : K) ^ v₂ by
      rw [← neg_one_zpow_add, sub_add_cancel],
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination c₁ ^ n * hs₁ + (-1 : K) ^ (q - v₂) * c₂ ^ n * hs₂

private theorem quad_one_one_deg1 {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q b d : ℤ) (x c₁ c₂ : K)
    (t₁ t₂ : ℤ) (h₁ : ∀ m : ℤ, G m + x * G (m + (b + d)) = c₁ * G (m + t₁))
    (h₂ : ∀ m : ℤ, G m + ((-1 : K) ^ d * x) * G (m + (b - d)) = c₂ * G (m + t₂))
    (n : ℕ) (u₁ v₁ u₂ v₂ : ℤ) (hu₁ : u₁ + v₁ = p + q + (b + d) + t₁ * ((n : ℤ) - 1))
    (hu₂ : u₂ - v₂ = p - q + (b - d) + t₂ * ((n : ℤ) - 1)) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)) =
      1 / 5 * (n : K) * (x * c₁ ^ ((n : ℤ) - 1) * (2 * G u₁ * H v₁ + G (u₁ - 1) * H (v₁ - 1) +
          G (u₁ + 1) * H (v₁ + 1)) +
        (-1 : K) ^ (d + q - v₂) * x * c₂ ^ ((n : ℤ) - 1) * (3 * G u₂ * H v₂ -
          G (u₂ - 1) * H (v₂ - 1) - G (u₂ + 1) * H (v₂ + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  rw [five_mul_sum_choose_quad_split_w hG hH p q b d x (fun k ↦ (k : K)) n,
    sum_choose_mul_nat_one_step G x c₁ (b + d) t₁ h₁ n (p + q),
    sum_choose_mul_nat_one_step G x c₁ (b + d) t₁ h₁ n (p + q + 1),
    sum_choose_mul_nat_one_step G ((-1 : K) ^ d * x) c₂ (b - d) t₂ h₂ n (p - q),
    sum_choose_mul_nat_one_step G ((-1 : K) ^ d * x) c₂ (b - d) t₂ h₂ n (p - q + 1)]
  have hs₁ := hG.prodsec1 hH u₁ v₁; have hs₂ := hG.prodsec2 hH u₂ v₂
  rw [hu₁] at hs₁; rw [hu₂] at hs₂
  rw [show p + q + 1 + (b + d) + t₁ * ((n : ℤ) - 1) =
      p + q + (b + d) + t₁ * ((n : ℤ) - 1) + 1 by omega,
    show p - q + 1 + (b - d) + t₂ * ((n : ℤ) - 1) =
      p - q + (b - d) + t₂ * ((n : ℤ) - 1) + 1 by omega,
    ← mul_assoc (5 : K) ((1 / 5) * (n : K)), ← mul_assoc (5 : K) (1 / 5),
    mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  have hs₂' := congrArg ((-1 : K) ^ (d + q - v₂) * ·) hs₂
  rw [← mul_assoc ((-1 : K) ^ (d + q - v₂)), ← neg_one_zpow_add,
    show d + q - v₂ + v₂ = d + q by omega, neg_one_zpow_add] at hs₂'
  linear_combination (n : K) * (x * c₁ ^ ((n : ℤ) - 1) * hs₁ + x * c₂ ^ ((n : ℤ) - 1) * hs₂')

private theorem quad_one_one_deg2 {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q b d : ℤ) (x c₁ c₂ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (t₁ t₂ : ℤ) (h₁ : ∀ m : ℤ, G m + x * G (m + (b + d)) = c₁ * G (m + t₁))
    (h₂ : ∀ m : ℤ, G m + ((-1 : K) ^ d * x) * G (m + (b - d)) = c₂ * G (m + t₂)) (n : ℕ)
    (u₂ v₂ u₁ v₁ w₂ z₂ w₁ z₁ : ℤ)
    (hu₂ : u₂ + v₂ = p + q + 2 * (b + d) + t₁ * ((n : ℤ) - 2))
    (hu₁ : u₁ + v₁ = p + q + (b + d) + t₁ * ((n : ℤ) - 1))
    (hw₂ : w₂ - z₂ = p - q + 2 * (b - d) + t₂ * ((n : ℤ) - 2))
    (hw₁ : w₁ - z₁ = p - q + (b - d) + t₂ * ((n : ℤ) - 1))
    (s₂ s₁ : K) (hs₂ : (-1 : K) ^ (q + z₂) = s₂) (hs₁ : (-1 : K) ^ (q + d + z₁) = s₁) :
    5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)) =
      (n : K) * c₁ ^ ((n : ℤ) - 2) *
          (((n : K) - 1) * x ^ 2 * (2 * G u₂ * H v₂ + G (u₂ - 1) * H (v₂ - 1) +
              G (u₂ + 1) * H (v₂ + 1)) +
            x * c₁ * (2 * G u₁ * H v₁ + G (u₁ - 1) * H (v₁ - 1) + G (u₁ + 1) * H (v₁ + 1))) +
        (n : K) * c₂ ^ ((n : ℤ) - 2) *
          (((n : K) - 1) * x ^ 2 * s₂ * (3 * G w₂ * H z₂ -
              G (w₂ - 1) * H (z₂ - 1) - G (w₂ + 1) * H (z₂ + 1)) +
            x * c₂ * s₁ *
              (3 * G w₁ * H z₁ - G (w₁ - 1) * H (z₁ - 1) - G (w₁ + 1) * H (z₁ + 1))) := by
  have hd2 : ((-1 : K) ^ d) ^ 2 = 1 := by
    rw [sq, ← neg_one_zpow_add, ← two_mul, neg_one_zpow_two_mul]
  rw [five_mul_sum_choose_quad_split_w hG hH p q b d x (fun k ↦ (k : K) ^ 2) n,
    sum_choose_mul_sq_one_step G x c₁ hc₁ (b + d) t₁ h₁ n (p + q),
    sum_choose_mul_sq_one_step G x c₁ hc₁ (b + d) t₁ h₁ n (p + q + 1),
    sum_choose_mul_sq_one_step G ((-1 : K) ^ d * x) c₂ hc₂ (b - d) t₂ h₂ n (p - q),
    sum_choose_mul_sq_one_step G ((-1 : K) ^ d * x) c₂ hc₂ (b - d) t₂ h₂ n (p - q + 1),
    mul_pow, hd2, one_mul, show p + q + 1 + 2 * (b + d) + t₁ * ((n : ℤ) - 2) =
      p + q + 2 * (b + d) + t₁ * ((n : ℤ) - 2) + 1 by omega,
    show p + q + 1 + (b + d) + t₁ * ((n : ℤ) - 1) =
      p + q + (b + d) + t₁ * ((n : ℤ) - 1) + 1 by omega,
    show p - q + 1 + 2 * (b - d) + t₂ * ((n : ℤ) - 2) =
      p - q + 2 * (b - d) + t₂ * ((n : ℤ) - 2) + 1 by omega,
    show p - q + 1 + (b - d) + t₂ * ((n : ℤ) - 1) =
      p - q + (b - d) + t₂ * ((n : ℤ) - 1) + 1 by omega]
  have hp2 := hG.prodsec1 hH u₂ v₂; have hp1 := hG.prodsec1 hH u₁ v₁
  have hq2 := hG.prodsec2 hH w₂ z₂; have hq1 := hG.prodsec2 hH w₁ z₁
  rw [hu₂] at hp2; rw [hu₁] at hp1; rw [hw₂] at hq2; rw [hw₁] at hq1
  have hz2 := congrArg ((-1 : K) ^ (q + z₂) * ·) hq2
  have hz1 := congrArg ((-1 : K) ^ (q + d + z₁) * ·) hq1
  rw [← mul_assoc ((-1 : K) ^ (q + z₂)), ← neg_one_zpow_add,
    show q + z₂ + z₂ = q + 2 * z₂ by omega, neg_one_zpow_add, neg_one_zpow_two_mul,
    mul_one, hs₂] at hz2
  rw [← mul_assoc ((-1 : K) ^ (q + d + z₁)), ← neg_one_zpow_add,
    show q + d + z₁ + z₁ = q + d + 2 * z₁ by omega, neg_one_zpow_add, neg_one_zpow_two_mul,
    mul_one, neg_one_zpow_add, hs₁] at hz1
  linear_combination (n : K) * c₁ ^ ((n : ℤ) - 2) * (((n : K) - 1) * x ^ 2 * hp2 + x * c₁ * hp1) +
    (n : K) * c₂ ^ ((n : ℤ) - 2) * (((n : K) - 1) * x ^ 2 * hz2 + x * c₂ * hz1)

private theorem quad_one_one_deg3 {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q b d : ℤ) (x c₁ c₂ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (t₁ t₂ : ℤ) (h₁ : ∀ m : ℤ, G m + x * G (m + (b + d)) = c₁ * G (m + t₁))
    (h₂ : ∀ m : ℤ, G m + ((-1 : K) ^ d * x) * G (m + (b - d)) = c₂ * G (m + t₂)) (n : ℕ)
    (u₃ v₃ u₂ v₂ u₁ v₁ w₃ z₃ w₂ z₂ w₁ z₁ : ℤ)
    (hu₃ : u₃ + v₃ = p + q + 3 * (b + d) + t₁ * ((n : ℤ) - 3))
    (hu₂ : u₂ + v₂ = p + q + 2 * (b + d) + t₁ * ((n : ℤ) - 2))
    (hu₁ : u₁ + v₁ = p + q + (b + d) + t₁ * ((n : ℤ) - 1))
    (hw₃ : w₃ - z₃ = p - q + 3 * (b - d) + t₂ * ((n : ℤ) - 3))
    (hw₂ : w₂ - z₂ = p - q + 2 * (b - d) + t₂ * ((n : ℤ) - 2))
    (hw₁ : w₁ - z₁ = p - q + (b - d) + t₂ * ((n : ℤ) - 1))
    (s₃ s₂ s₁ : K) (hs₃ : (-1 : K) ^ (q + d + z₃) = s₃)
    (hs₂ : (-1 : K) ^ (q + z₂) = s₂) (hs₁ : (-1 : K) ^ (q + d + z₁) = s₁) :
    5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 3 * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)) =
      (n : K) * c₁ ^ ((n : ℤ) - 3) *
          (((n : K) - 1) * ((n : K) - 2) * x ^ 3 *
              (2 * G u₃ * H v₃ + G (u₃ - 1) * H (v₃ - 1) + G (u₃ + 1) * H (v₃ + 1)) +
            3 * ((n : K) - 1) * x ^ 2 * c₁ *
              (2 * G u₂ * H v₂ + G (u₂ - 1) * H (v₂ - 1) + G (u₂ + 1) * H (v₂ + 1)) +
            x * c₁ ^ 2 * (2 * G u₁ * H v₁ + G (u₁ - 1) * H (v₁ - 1) + G (u₁ + 1) * H (v₁ + 1))) +
        (n : K) * c₂ ^ ((n : ℤ) - 3) *
          (((n : K) - 1) * ((n : K) - 2) * x ^ 3 * s₃ *
              (3 * G w₃ * H z₃ - G (w₃ - 1) * H (z₃ - 1) - G (w₃ + 1) * H (z₃ + 1)) +
            3 * ((n : K) - 1) * x ^ 2 * c₂ * s₂ *
              (3 * G w₂ * H z₂ - G (w₂ - 1) * H (z₂ - 1) - G (w₂ + 1) * H (z₂ + 1)) +
            x * c₂ ^ 2 * s₁ *
              (3 * G w₁ * H z₁ - G (w₁ - 1) * H (z₁ - 1) - G (w₁ + 1) * H (z₁ + 1))) := by
  have hd2 : ((-1 : K) ^ d) ^ 2 = 1 := by
    rw [sq, ← neg_one_zpow_add, ← two_mul, neg_one_zpow_two_mul]
  have hd3 : ((-1 : K) ^ d) ^ 3 = (-1 : K) ^ d := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hd2, one_mul]
  rw [five_mul_sum_choose_quad_split_w hG hH p q b d x (fun k ↦ (k : K) ^ 3) n,
    sum_choose_mul_cube_one_step G x c₁ hc₁ (b + d) t₁ h₁ n (p + q),
    sum_choose_mul_cube_one_step G x c₁ hc₁ (b + d) t₁ h₁ n (p + q + 1),
    sum_choose_mul_cube_one_step G ((-1 : K) ^ d * x) c₂ hc₂ (b - d) t₂ h₂ n (p - q),
    sum_choose_mul_cube_one_step G ((-1 : K) ^ d * x) c₂ hc₂ (b - d) t₂ h₂ n (p - q + 1),
    mul_pow, mul_pow, hd2, hd3, one_mul, show p + q + 1 + 3 * (b + d) + t₁ * ((n : ℤ) - 3) =
      p + q + 3 * (b + d) + t₁ * ((n : ℤ) - 3) + 1 by omega,
    show p + q + 1 + 2 * (b + d) + t₁ * ((n : ℤ) - 2) =
      p + q + 2 * (b + d) + t₁ * ((n : ℤ) - 2) + 1 by omega,
    show p + q + 1 + (b + d) + t₁ * ((n : ℤ) - 1) =
      p + q + (b + d) + t₁ * ((n : ℤ) - 1) + 1 by omega,
    show p - q + 1 + 3 * (b - d) + t₂ * ((n : ℤ) - 3) =
      p - q + 3 * (b - d) + t₂ * ((n : ℤ) - 3) + 1 by omega,
    show p - q + 1 + 2 * (b - d) + t₂ * ((n : ℤ) - 2) =
      p - q + 2 * (b - d) + t₂ * ((n : ℤ) - 2) + 1 by omega,
    show p - q + 1 + (b - d) + t₂ * ((n : ℤ) - 1) =
      p - q + (b - d) + t₂ * ((n : ℤ) - 1) + 1 by omega]
  have hp3 := hG.prodsec1 hH u₃ v₃; have hp2 := hG.prodsec1 hH u₂ v₂
  have hp1 := hG.prodsec1 hH u₁ v₁; have hq3 := hG.prodsec2 hH w₃ z₃
  have hq2 := hG.prodsec2 hH w₂ z₂; have hq1 := hG.prodsec2 hH w₁ z₁
  rw [hu₃] at hp3; rw [hu₂] at hp2; rw [hu₁] at hp1
  rw [hw₃] at hq3; rw [hw₂] at hq2; rw [hw₁] at hq1
  have hz3 := congrArg ((-1 : K) ^ (q + d + z₃) * ·) hq3
  have hz2 := congrArg ((-1 : K) ^ (q + z₂) * ·) hq2
  have hz1 := congrArg ((-1 : K) ^ (q + d + z₁) * ·) hq1
  rw [← mul_assoc ((-1 : K) ^ (q + d + z₃)), ← neg_one_zpow_add,
    show q + d + z₃ + z₃ = q + d + 2 * z₃ by omega, neg_one_zpow_add, neg_one_zpow_two_mul,
    mul_one, neg_one_zpow_add, hs₃] at hz3
  rw [← mul_assoc ((-1 : K) ^ (q + z₂)), ← neg_one_zpow_add,
    show q + z₂ + z₂ = q + 2 * z₂ by omega, neg_one_zpow_add, neg_one_zpow_two_mul,
    mul_one, hs₂] at hz2
  rw [← mul_assoc ((-1 : K) ^ (q + d + z₁)), ← neg_one_zpow_add,
    show q + d + z₁ + z₁ = q + d + 2 * z₁ by omega, neg_one_zpow_add, neg_one_zpow_two_mul,
    mul_one, neg_one_zpow_add, hs₁] at hz1
  linear_combination (n : K) * c₁ ^ ((n : ℤ) - 3) * (((n : K) - 1) * ((n : K) - 2) * x ^ 3 * hp3 +
      3 * ((n : K) - 1) * x ^ 2 * c₁ * hp2 + x * c₁ ^ 2 * hp1) +
    (n : K) * c₂ ^ ((n : ℤ) - 3) * (((n : K) - 1) * ((n : K) - 2) * x ^ 3 * hz3 +
      3 * ((n : K) - 1) * x ^ 2 * c₂ * hz2 + x * c₂ ^ 2 * hz1)

private theorem neg_one_zpow_eq_of_even_add {K : Type*} [DivisionRing K] {b a q : ℤ}
    (h : b = 2 * q + a) : (-1 : K) ^ b = (-1 : K) ^ a := by
  subst h; rw [neg_one_zpow_add, neg_one_zpow_two_mul, one_mul]

private theorem quadQ_add_two {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (w z : ℤ) :
    (3 * G w * H z - G (w - 1) * H (z - 1) - G (w + 1) * H (z + 1)) +
      (3 * G (w + 1) * H z - G w * H (z - 1) - G (w + 2) * H (z + 1)) =
      3 * G (w + 2) * H z - G (w + 1) * H (z - 1) - G (w + 3) * H (z + 1) := by
  have h0 := hG.apply_add_two (w - 1); have h1 := hG.apply_add_two w
  have h2 := hG.apply_add_two (w + 1)
  rw [show w - 1 + 1 = w by omega, show w - 1 + 2 = w + 1 by omega] at h0
  rw [show w + 1 + 1 = w + 2 by omega, show w + 1 + 2 = w + 3 by omega] at h2
  linear_combination -H z * (3 * h1) + H (z - 1) * h0 + H (z + 1) * h2

private theorem quadP_step_three {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (u v : ℤ) :
    (2 * G u * H v + G (u - 1) * H (v - 1) + G (u + 1) * H (v + 1)) +
      (2 * G (u + 3) * H v + G (u + 2) * H (v - 1) + G (u + 4) * H (v + 1)) =
      2 * (2 * G (u + 2) * H v + G (u + 1) * H (v - 1) + G (u + 3) * H (v + 1)) := by
  have h0 := step_three hG (u - 1); have h1 := step_three hG u; have h2 := step_three hG (u + 1)
  rw [show u - 1 + 3 = u + 2 by omega, show u - 1 + 2 = u + 1 by omega] at h0
  rw [show u + 1 + 3 = u + 4 by omega, show u + 1 + 2 = u + 3 by omega] at h2
  linear_combination H v * (2 * h1) + H (v - 1) * h0 + H (v + 1) * h2

private theorem quadQ_step_four {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (w z : ℤ) :
    (3 * G w * H z - G (w - 1) * H (z - 1) - G (w + 1) * H (z + 1)) +
      (3 * G (w + 4) * H z - G (w + 3) * H (z - 1) - G (w + 5) * H (z + 1)) =
      3 * (3 * G (w + 2) * H z - G (w + 1) * H (z - 1) - G (w + 3) * H (z + 1)) := by
  have h0 := step_four hG (w - 1); have h1 := step_four hG w; have h2 := step_four hG (w + 1)
  rw [show w - 1 + 4 = w + 3 by omega, show w - 1 + 2 = w + 1 by omega] at h0
  rw [show w + 1 + 4 = w + 5 by omega, show w + 1 + 2 = w + 3 by omega] at h2
  linear_combination H z * (3 * h1) - H (z - 1) * h0 - H (z + 1) * h2

private theorem quadP_diag_step_four {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (u v : ℤ) :
    (2 * G u * H v + G (u - 1) * H (v - 1) + G (u + 1) * H (v + 1)) +
      (2 * G (u + 2) * H (v + 2) + G (u + 1) * H (v + 1) + G (u + 3) * H (v + 3)) =
      3 * (2 * G (u + 1) * H (v + 1) + G u * H v + G (u + 2) * H (v + 2)) := by
  have hp0 := hG.prodsec1 hH u v; have hp1 := hG.prodsec1 hH (u + 1) (v + 1)
  have hp2 := hG.prodsec1 hH (u + 2) (v + 2)
  have h0 := step_four hG (u + v); have h1 := step_four hG (u + v + 1)
  rw [show u + 1 + (v + 1) = u + v + 2 by omega, show u + v + 2 + 1 = u + v + 3 by omega,
    show u + 1 - 1 = u by omega, show v + 1 - 1 = v by omega,
    show u + 1 + 1 = u + 2 by omega, show v + 1 + 1 = v + 2 by omega] at hp1
  rw [show u + 2 + (v + 2) = u + v + 4 by omega, show u + v + 4 + 1 = u + v + 5 by omega,
    show u + 2 - 1 = u + 1 by omega, show v + 2 - 1 = v + 1 by omega,
    show u + 2 + 1 = u + 3 by omega, show v + 2 + 1 = v + 3 by omega] at hp2
  rw [show u + v + 1 + 4 = u + v + 5 by omega, show u + v + 1 + 2 = u + v + 3 by omega] at h1
  linear_combination -hp0 - hp2 + 3 * hp1 + (3 * H 0 - H 1) * h0 + (2 * H 1 - H 0) * h1

/-- Quadratic binomial summation `∑ C(n, k) G_{p+2k} H_{q+k}` (`x = 1`, weight `1`). -/
theorem sum_choose_mul_add_two_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) +
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        3 * G p * H (q + (n : ℤ)) - G (p - 1) * H (q + (n : ℤ) - 1) -
        G (p + 1) * H (q + (n : ℤ) + 1)) := by
  have h := quad_one_one_deg0 hG hH p q 2 1 1 2 (-1) 2 (-1) (step_three hG)
    (by simpa [zpow_one, sub_eq_add_neg] using step_one_neg hG) n (p + n) (q + n) p (q + n)
    (by omega) (by omega)
  simp only [one_pow, one_mul, mul_one, show q - (q + (n : ℤ)) = -(n : ℤ) by omega,
    zpow_neg, zpow_natCast] at h
  rw [inv_mul_cancel₀ (pow_ne_zero n (by norm_num))] at h; rw [h]; ring

/-- Quadratic binomial summation `∑ C(n, k) k G_{p+2k} H_{q+k}` (`x = 1`, weight `k`). -/
theorem sum_choose_mul_nat_mul_add_two_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * (n : K) * ((2 : K) ^ ((n : ℤ) - 1) *
          (2 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ)) +
            G (p + (n : ℤ)) * H (q + (n : ℤ) - 1) +
            G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 1)) +
        3 * G (p + 2) * H (q + (n : ℤ)) - G (p + 1) * H (q + (n : ℤ) - 1) -
        G (p + 3) * H (q + (n : ℤ) + 1)) := by
  have h := quad_one_one_deg1 hG hH p q 2 1 1 2 (-1) 2 (-1)
    (step_three hG) (by simpa [zpow_one, sub_eq_add_neg] using step_one_neg hG) n
    (p + n + 1) (q + n) (p + 2) (q + n) (by omega) (by omega)
  simp only [one_pow, one_mul, mul_one, show (1 + q - (q + (n : ℤ))) = 1 - (n : ℤ) by omega,
    show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega,
    show p + (n : ℤ) + 1 - 1 = p + (n : ℤ) by omega,
    show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by omega] at h
  rw [show (-1 : K) ^ (1 - (n : ℤ)) * (-1 : K) ^ ((n : ℤ) - 1) = 1 by
    rw [← neg_one_zpow_add, show (1 - (n : ℤ)) + ((n : ℤ) - 1) = 0 by omega, zpow_zero],
    one_mul] at h
  rw [h]; ring

/-- Quadratic binomial summation `∑ C(n, k) k^2 G_{p+2k} H_{q+k}` (`x = 1`, weight `k^2`). -/
theorem sum_choose_mul_sq_mul_add_two_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * (n : K) * ((2 : K) ^ ((n : ℤ) - 2) * ((n : K) *
            (2 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ)) +
              G (p + (n : ℤ) + 1) * H (q + (n : ℤ) - 1) +
              G (p + (n : ℤ) + 3) * H (q + (n : ℤ) + 1)) +
          2 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) - 2) * H (q + (n : ℤ) - 1) +
          G (p + (n : ℤ)) * H (q + (n : ℤ) + 1)) +
        (n : K) * (3 * G (p + 4) * H (q + (n : ℤ)) - G (p + 3) * H (q + (n : ℤ) - 1) -
          G (p + 5) * H (q + (n : ℤ) + 1)) -
        3 * G (p + 3) * H (q + (n : ℤ)) + G (p + 2) * H (q + (n : ℤ) - 1) +
        G (p + 4) * H (q + (n : ℤ) + 1)) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have h := quad_one_one_deg2 hG hH p q 2 1 1 2 (-1) (by norm_num) (by norm_num) 2 (-1)
    (step_three hG) (by simpa [zpow_one, sub_eq_add_neg] using step_one_neg hG) n
    (p + n + 2) (q + n) (p + n + 1) (q + n) (p + 4) (q + n) (p + 2) (q + n)
    (by omega) (by omega) (by omega) (by omega) ((-1 : K) ^ n) (-(-1 : K) ^ n)
    (by simpa using neg_one_zpow_eq_of_even_add (K := K) (q := q) (a := n) (by omega))
    (by rw [neg_one_zpow_eq_of_even_add (q := q) (a := (n : ℤ) + 1) (by omega),
      neg_one_zpow_add, neg_one_zpow_natCast]; norm_num)
  have hs := quadP_step_three hG (H := H) (p + (n : ℤ) - 1) (q + (n : ℤ))
  have hq := quadQ_add_two hG (H := H) (p + 2) (q + (n : ℤ))
  rw [show p + (n : ℤ) - 1 - 1 = p + (n : ℤ) - 2 by omega,
    show p + (n : ℤ) - 1 + 1 = p + (n : ℤ) by omega,
    show p + (n : ℤ) - 1 + 3 = p + (n : ℤ) + 2 by omega,
    show p + (n : ℤ) - 1 + 2 = p + (n : ℤ) + 1 by omega,
    show p + (n : ℤ) - 1 + 4 = p + (n : ℤ) + 3 by omega] at hs
  rw [show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega,
    show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega] at hq
  simp only [one_pow, one_mul, mul_one, show (-1 : K) ^ ((n : ℤ) - 2) = (-1 : K) ^ n by
      rw [neg_one_zpow_sub, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, neg_one_zpow_natCast, mul_one],
    show p + 4 - 1 = p + 3 by omega, show p + 4 + 1 = p + 5 by omega,
    show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega,
    show p + (n : ℤ) + 2 - 1 = p + (n : ℤ) + 1 by omega,
    show p + (n : ℤ) + 2 + 1 = p + (n : ℤ) + 3 by omega,
    show p + (n : ℤ) + 1 - 1 = p + (n : ℤ) by omega,
    show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by omega] at h
  rw [h, ← mul_assoc (5 : K) ((1 / 5) * (n : K)), ← mul_assoc (5 : K) (1 / 5),
    mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination -(n : K) * (2 : K) ^ ((n : ℤ) - 2) * hs + (n : K) * hq +
    (n : K) * (((n : K) - 1) * (3 * G (p + 4) * H (q + (n : ℤ)) -
        G (p + 3) * H (q + (n : ℤ) - 1) - G (p + 5) * H (q + (n : ℤ) + 1)) +
      (3 * G (p + 2) * H (q + (n : ℤ)) - G (p + 1) * H (q + (n : ℤ) - 1) -
        G (p + 3) * H (q + (n : ℤ) + 1))) * neg_one_pow_mul_self (R := K) n

/-- Quadratic binomial summation `∑ C(n, k) G_{p+2k} H_{q+2k}` (`x = 1`, weight `1`). -/
theorem sum_choose_mul_add_two_mul_add_two {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 5 * ((3 : K) ^ n * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) +
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        (2 : K) ^ n * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  have h := quad_one_one_deg0 hG hH p q 2 2 1 3 2 2 0 (step_four hG)
    (by simpa [zpow_two] using step_zero G) n (p + n) (q + n) p q (by omega) (by omega)
  simpa using h

/-- Quadratic binomial summation `∑ C(n, k) k G_{p+2k} H_{q+2k}` (`x = 1`, weight `k`). -/
theorem sum_choose_mul_nat_mul_add_two_mul_add_two {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 5 * (n : K) * ((3 : K) ^ ((n : ℤ) - 1) *
          (2 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) +
            G (p + (n : ℤ)) * H (q + (n : ℤ)) +
            G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2)) +
        (2 : K) ^ ((n : ℤ) - 1) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  have h := quad_one_one_deg1 hG hH p q 2 2 1 3 2 2 0 (step_four hG)
    (by simpa [zpow_two] using step_zero G) n (p + n + 1) (q + n + 1) p q (by omega) (by omega)
  simpa [show (2 : ℤ) + q - q = 2 by omega,
    show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by omega,
    show q + (n : ℤ) + 1 + 1 = q + (n : ℤ) + 2 by omega] using h

/-- Quadratic binomial summation `∑ C(n, k) k^2 G_{p+2k} H_{q+2k}` (`x = 1`, weight `k^2`). -/
theorem sum_choose_mul_sq_mul_add_two_mul_add_two {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 5 * (n : K) * ((3 : K) ^ ((n : ℤ) - 2) * ((n : K) *
            (2 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2) +
              G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) +
              G (p + (n : ℤ) + 3) * H (q + (n : ℤ) + 3)) +
          2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) +
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        (2 : K) ^ ((n : ℤ) - 2) * ((n : K) + 1) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have h := quad_one_one_deg2 hG hH p q 2 2 1 3 2 (by norm_num) (by norm_num) 2 0 (step_four hG)
    (by simpa [zpow_two] using step_zero G) n (p + n + 2) (q + n + 2) (p + n + 1) (q + n + 1)
    p q p q (by omega) (by omega) (by omega) (by omega) 1 1
    (by simpa using neg_one_zpow_eq_of_even_add (K := K) (q := q) (a := 0) (by omega))
    (by simpa using neg_one_zpow_eq_of_even_add (K := K) (q := q + 1) (a := 0) (by omega))
  have hp := quadP_diag_step_four hG hH (p + (n : ℤ)) (q + (n : ℤ))
  simp only [one_pow, one_mul, mul_one, show p + (n : ℤ) + 2 - 1 = p + (n : ℤ) + 1 by omega,
    show q + (n : ℤ) + 2 - 1 = q + (n : ℤ) + 1 by omega,
    show p + (n : ℤ) + 2 + 1 = p + (n : ℤ) + 3 by omega,
    show q + (n : ℤ) + 2 + 1 = q + (n : ℤ) + 3 by omega,
    show p + (n : ℤ) + 1 - 1 = p + (n : ℤ) by omega,
    show q + (n : ℤ) + 1 - 1 = q + (n : ℤ) by omega,
    show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by omega,
    show q + (n : ℤ) + 1 + 1 = q + (n : ℤ) + 2 by omega] at h hp
  rw [h, ← mul_assoc (5 : K) ((1 / 5) * (n : K)), ← mul_assoc (5 : K) (1 / 5),
    mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination -(n : K) * (3 : K) ^ ((n : ℤ) - 2) * hp

/-- Quadratic binomial summation `∑ C(n, k) G_{p+k} H_{q-k}` (`x = 1`, weight `1`). -/
theorem sum_choose_mul_add_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        3 * G p * H (q - (n : ℤ)) - G (p - 1) * H (q - (n : ℤ) - 1) -
        G (p + 1) * H (q - (n : ℤ) + 1)) := by
  have h := quad_one_one_deg0 hG hH p q 1 (-1) 1 2 (-1) 0 1 (by simpa using step_zero G)
    (by simpa [zpow_neg_one] using step_two_neg hG) n p q p (q - n) (by omega) (by omega)
  have hre : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + 1 * (k : ℤ)) * H (q + (-1) * (k : ℤ)) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [sub_eq_add_neg]
  simp only [one_pow, mul_one, show q - (q - (n : ℤ)) = (n : ℤ) by omega, zpow_natCast] at h
  rw [neg_one_pow_mul_self] at h; rw [hre, h]; ring

/-- Quadratic binomial summation `∑ C(n, k) k G_{p+k} H_{q-k}` (`x = 1`, weight `k`). -/
theorem sum_choose_mul_nat_mul_add_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (n : K) * ((2 : K) ^ ((n : ℤ) - 1) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        3 * G (p + 1) * H (q - (n : ℤ)) - G p * H (q - (n : ℤ) - 1) -
        G (p + 2) * H (q - (n : ℤ) + 1)) := by
  have h := quad_one_one_deg1 hG hH p q 1 (-1) 1 2 (-1) 0 1
    (by simpa using step_zero G) (by simpa [zpow_neg_one] using step_two_neg hG) n
    p q (p + 1) (q - n) (by omega) (by omega)
  have hre : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * G (p + (k : ℤ)) * H (q + (-1) * (k : ℤ)) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [sub_eq_add_neg]
  simp only [one_pow, one_mul, mul_one, show (-1 : ℤ) + q - (q - (n : ℤ)) = (n : ℤ) - 1 by omega,
    show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] at h
  rw [show (-1 : K) ^ ((n : ℤ) - 1) * (-1 : K) ^ ((n : ℤ) - 1) = 1 by
    rw [← neg_one_zpow_add, ← two_mul, neg_one_zpow_two_mul]] at h; rw [hre, h]; ring

/-- Quadratic binomial summation `∑ C(n, k) k^2 G_{p+k} H_{q-k}` (`x = 1`, weight `k^2`). -/
theorem sum_choose_mul_sq_mul_add_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (n : K) * ((2 : K) ^ ((n : ℤ) - 2) * ((n : K) + 1) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        (n : K) * (3 * G (p + 2) * H (q - (n : ℤ)) - G (p + 1) * H (q - (n : ℤ) - 1) -
          G (p + 3) * H (q - (n : ℤ) + 1)) -
        3 * G p * H (q - (n : ℤ)) + G (p - 1) * H (q - (n : ℤ) - 1) +
        G (p + 1) * H (q - (n : ℤ) + 1)) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have h := quad_one_one_deg2 hG hH p q 1 (-1) 1 2 (-1) (by norm_num) (by norm_num) 0 1
    (by simpa using step_zero G) (by simpa [zpow_neg_one] using step_two_neg hG) n
    p q p q (p + 2) (q - n) (p + 1) (q - n) (by omega) (by omega) (by omega) (by omega)
    ((-1 : K) ^ n) (-(-1 : K) ^ n)
    (by simpa using neg_one_zpow_eq_of_even_add (K := K) (q := q - n) (a := n) (by omega))
    (by rw [neg_one_zpow_eq_of_even_add (q := q - n - 1) (a := (n : ℤ) + 1) (by omega),
      neg_one_zpow_add, neg_one_zpow_natCast]; norm_num)
  have hq := quadQ_add_two hG (H := H) p (q - (n : ℤ))
  have hre : 5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q + (-1) * (k : ℤ)) :=
    congrArg (5 * ·) (Finset.sum_congr rfl fun k _ ↦ by simp [sub_eq_add_neg])
  simp only [one_pow, one_mul, mul_one, show (-1 : K) ^ ((n : ℤ) - 2) = (-1 : K) ^ n by
      rw [neg_one_zpow_sub, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, neg_one_zpow_natCast, mul_one],
    show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega,
    show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] at h hq
  rw [hre, h, ← mul_assoc (5 : K) ((1 / 5) * (n : K)), ← mul_assoc (5 : K) (1 / 5),
    mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (n : K) * hq + (n : K) * (((n : K) - 1) * (3 * G (p + 2) * H (q - (n : ℤ)) -
      G (p + 1) * H (q - (n : ℤ) - 1) - G (p + 3) * H (q - (n : ℤ) + 1)) +
    (3 * G (p + 1) * H (q - (n : ℤ)) - G p * H (q - (n : ℤ) - 1) -
      G (p + 2) * H (q - (n : ℤ) + 1))) * neg_one_pow_mul_self (R := K) n

/-- Quadratic binomial summation `∑ C(n, k) k^3 G_{p+k} H_{q-k}` (`x = 1`, weight `k^3`). -/
theorem sum_choose_mul_cube_mul_add_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 3 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (n : K) * ((2 : K) ^ ((n : ℤ) - 3) * (n : K) * ((n : K) + 3) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        (n : K) ^ 2 * (3 * G (p + 3) * H (q - (n : ℤ)) - G (p + 2) * H (q - (n : ℤ) - 1) -
          G (p + 4) * H (q - (n : ℤ) + 1)) -
        (3 * (n : K) - 2) * (3 * G (p + 1) * H (q - (n : ℤ)) - G p * H (q - (n : ℤ) - 1) -
          G (p + 2) * H (q - (n : ℤ) + 1)) -
        3 * G p * H (q - (n : ℤ)) + G (p - 1) * H (q - (n : ℤ) - 1) +
        G (p + 1) * H (q - (n : ℤ) + 1)) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hs3 : (-1 : K) ^ (q + (-1 : ℤ) + (q - (n : ℤ))) = -(-1 : K) ^ n := by
    rw [neg_one_zpow_eq_of_even_add (q := q - n - 1) (a := (n : ℤ) + 1) (by omega),
      neg_one_zpow_add, neg_one_zpow_natCast]; norm_num
  have h := quad_one_one_deg3 hG hH p q 1 (-1) 1 2 (-1) (by norm_num) (by norm_num) 0 1
    (by simpa using step_zero G) (by simpa [zpow_neg_one] using step_two_neg hG) n
    p q p q p q (p + 3) (q - n) (p + 2) (q - n) (p + 1) (q - n)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (-(-1 : K) ^ n) ((-1 : K) ^ n) (-(-1 : K) ^ n) hs3
    (by simpa using neg_one_zpow_eq_of_even_add (K := K) (q := q - n) (a := n) (by omega)) hs3
  have hq0 := quadQ_add_two hG (H := H) p (q - (n : ℤ))
  have hq1 := quadQ_add_two hG (H := H) (p + 1) (q - (n : ℤ))
  rw [show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega] at hq1
  have hre : 5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 3 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 3 * G (p + (k : ℤ)) * H (q + (-1) * (k : ℤ)) :=
    congrArg (5 * ·) (Finset.sum_congr rfl fun k _ ↦ by simp [sub_eq_add_neg])
  simp only [one_pow, one_mul, mul_one, show (-1 : K) ^ ((n : ℤ) - 3) = -(-1 : K) ^ n by
      rw [neg_one_zpow_sub, show (-1 : K) ^ (3 : ℤ) = -1 by norm_num, neg_one_zpow_natCast]; ring,
    show p + 3 - 1 = p + 2 by omega, show p + 3 + 1 = p + 4 by omega,
    show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega,
    show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] at h hq0 hq1
  rw [hre, h, ← mul_assoc (5 : K) ((1 / 5) * (n : K)), ← mul_assoc (5 : K) (1 / 5),
    mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (n : K) * ((3 * (n : K) - 2) * hq1 + hq0) +
    (n : K) * ((((n : K) - 1) * ((n : K) - 2) * (3 * G (p + 3) * H (q - (n : ℤ)) -
          G (p + 2) * H (q - (n : ℤ) - 1) - G (p + 4) * H (q - (n : ℤ) + 1)) +
        3 * ((n : K) - 1) * (3 * G (p + 2) * H (q - (n : ℤ)) -
          G (p + 1) * H (q - (n : ℤ) - 1) - G (p + 3) * H (q - (n : ℤ) + 1)) +
        (3 * G (p + 1) * H (q - (n : ℤ)) - G p * H (q - (n : ℤ) - 1) -
          G (p + 2) * H (q - (n : ℤ) + 1)))) * neg_one_pow_mul_self (R := K) n

/-- Quadratic binomial summation `∑ C(n, k) G_{p+2k} H_{q-k}` (`x = 1`, weight `1`). -/
theorem sum_choose_mul_add_two_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + 2 * (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) +
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) +
        (2 : K) ^ n * (3 * G p * H (q - (n : ℤ)) - G (p - 1) * H (q - (n : ℤ) - 1) -
          G (p + 1) * H (q - (n : ℤ) + 1))) := by
  have h := quad_one_one_deg0 hG hH p q 2 (-1) 1 1 (-2) 2 1 (by simpa using step_one hG)
    (by simpa [zpow_neg_one] using step_three_neg hG) n (p + n) (q + n) p (q - n)
    (by omega) (by omega)
  have hre : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + 2 * (k : ℤ)) * H (q - (k : ℤ)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + 2 * (k : ℤ)) * H (q + (-1) * (k : ℤ)) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [sub_eq_add_neg]
  simp only [one_pow, one_mul, mul_one, show q - (q - (n : ℤ)) = (n : ℤ) by omega, zpow_natCast,
    show (-2 : K) ^ n = (-1 : K) ^ n * (2 : K) ^ n by rw [← mul_pow]; norm_num,
    ← mul_assoc ((-1 : K) ^ n), neg_one_pow_mul_self] at h
  rw [hre, h]

/-- Quadratic binomial summation `∑ C(n, k) G_{p+2k} H_{q-2k}` (`x = 1`, weight `1`). -/
theorem sum_choose_mul_add_two_mul_sub_two {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        (3 : K) ^ n * (3 * G (p + 2 * (n : ℤ)) * H q -
          G (p + 2 * (n : ℤ) - 1) * H (q - 1) - G (p + 2 * (n : ℤ) + 1) * H (q + 1))) := by
  have h := quad_one_one_deg0 hG hH p q 2 (-2) 1 2 3 0 2 (by simpa using step_zero G)
    (by simpa [show (-1 : K) ^ (-2 : ℤ) = 1 by norm_num] using step_four hG) n
    p q (p + 2 * n) q (by omega) (by omega)
  simpa [sub_eq_add_neg, add_assoc] using h

/-- Quadratic binomial summation `∑ C(n, k) k G_{p+2k} H_{q-2k}` (`x = 1`, weight `k`). -/
theorem sum_choose_mul_nat_mul_add_two_mul_sub_two {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 5 * (n : K) * ((2 : K) ^ ((n : ℤ) - 1) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        (3 : K) ^ ((n : ℤ) - 1) * (3 * G (p + 2 * (n : ℤ) + 2) * H q -
          G (p + 2 * (n : ℤ) + 1) * H (q - 1) - G (p + 2 * (n : ℤ) + 3) * H (q + 1))) := by
  have h := quad_one_one_deg1 hG hH p q 2 (-2) 1 2 3 0 2
    (by simpa using step_zero G)
    (by simpa [show (-1 : K) ^ (-2 : ℤ) = 1 by norm_num] using step_four hG) n
    p q (p + 2 * n + 2) q (by omega) (by omega)
  simpa [sub_eq_add_neg, show (-2 : ℤ) + q - q = -2 by omega, add_assoc] using h

/-- Quadratic binomial summation `∑ C(n, k) k^2 G_{p+2k} H_{q-2k}` (`x = 1`, weight `k^2`). -/
theorem sum_choose_mul_sq_mul_add_two_mul_sub_two {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 5 * (n : K) * ((2 : K) ^ ((n : ℤ) - 2) * ((n : K) + 1) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        (3 : K) ^ ((n : ℤ) - 2) * ((n : K) * (3 * G (p + 2 * (n : ℤ) + 4) * H q -
            G (p + 2 * (n : ℤ) + 3) * H (q - 1) - G (p + 2 * (n : ℤ) + 5) * H (q + 1)) +
          3 * G (p + 2 * (n : ℤ)) * H q - G (p + 2 * (n : ℤ) - 1) * H (q - 1) -
          G (p + 2 * (n : ℤ) + 1) * H (q + 1))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have h := quad_one_one_deg2 hG hH p q 2 (-2) 1 2 3 (by norm_num) (by norm_num) 0 2
    (by simpa using step_zero G)
    (by simpa [show (-1 : K) ^ (-2 : ℤ) = 1 by norm_num] using step_four hG) n
    p q p q (p + 2 * n + 4) q (p + 2 * n + 2) q (by omega) (by omega) (by omega) (by omega) 1 1
    (by simpa using neg_one_zpow_eq_of_even_add (K := K) (q := q) (a := 0) (by omega))
    (by simpa using neg_one_zpow_eq_of_even_add (K := K) (q := q - 1) (a := 0) (by omega))
  have hq := quadQ_step_four hG (H := H) (p + 2 * (n : ℤ)) q
  have hre : 5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q + (-2) * (k : ℤ)) :=
    congrArg (5 * ·) (Finset.sum_congr rfl fun k _ ↦ by simp [sub_eq_add_neg])
  simp only [one_pow, one_mul, mul_one, show p + 2 * (n : ℤ) + 4 - 1 = p + 2 * (n : ℤ) + 3 by omega,
    show p + 2 * (n : ℤ) + 4 + 1 = p + 2 * (n : ℤ) + 5 by omega,
    show p + 2 * (n : ℤ) + 2 - 1 = p + 2 * (n : ℤ) + 1 by omega,
    show p + 2 * (n : ℤ) + 2 + 1 = p + 2 * (n : ℤ) + 3 by omega] at h hq
  rw [hre, h, ← mul_assoc (5 : K) ((1 / 5) * (n : K)), ← mul_assoc (5 : K) (1 / 5),
    mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination -(n : K) * (3 : K) ^ ((n : ℤ) - 2) * hq

end Papers.arxiv_2106_11838
