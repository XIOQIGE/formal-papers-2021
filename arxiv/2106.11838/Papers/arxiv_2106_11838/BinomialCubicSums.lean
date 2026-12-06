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
public import Papers.arxiv_2106_11838.BinomialSums
public import Papers.arxiv_2106_11838.BinomialAltSums
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic Generalized Fibonacci Binomial Summations

This module formalizes under standard Lean axioms all 6 cubic binomial-weighted generalized
Fibonacci summation identities from M. J. Kronenburg's paper *Some Weighted Generalized Fibonacci
Number Summation Identities, Part 2* (`arXiv:2106.11838`), together with a concrete specialization
over `ℚ` on `Int.fib` and `Int.lucas`.

## Main declarations

* All 6 cubic binomial summation identities: `sum_choose_cubic_add_add_add`,
  `sum_choose_neg_one_pow_cubic_add_add_add`, `sum_choose_cubic_add_add_sub`,
  `sum_choose_neg_one_pow_cubic_add_add_sub`, `sum_choose_cubic_add_sub_sub`, and
  `sum_choose_neg_one_pow_cubic_add_sub_sub`.
* Concrete specialization over `ℚ`: `sum_choose_cubic_add_add_add_fib_lucas`.

## Source correspondence

From `main.tex`:
* Section 14 ("List of Cubic Examples with Binomial Coefficients", lines 1686–1735): all 6 cubic
  binomial summation identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_11838

/-! ### Private Binomial, Recurrence-Window, and Cubic Splitting Helpers -/

private theorem neg_one_zpow_natCast {K : Type*} [DivisionRing K] (n : ℕ) :
    (-1 : K) ^ (n : ℤ) = (-1 : K) ^ n := zpow_natCast (-1 : K) n

private theorem neg_one_zpow_add {K : Type*} [DivisionRing K] (a b : ℤ) :
    (-1 : K) ^ (a + b) = (-1 : K) ^ a * (-1 : K) ^ b := zpow_add₀ (by norm_num) a b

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

private theorem step_one {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (1 : R) * G (m + 1) = 1 * G (m + 2) := by
  rw [one_mul, one_mul, add_comm, hG.apply_add_two m]

private theorem step_one_neg {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G m + (-1 : R) * G (m + 1) = (-1 : R) * G (m - 1) := by
  have h := hG.apply_add_two (m - 1)
  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at h; linear_combination -h

private theorem genFib_window {R : Type*} [CommRing R] {F : ℤ → R} (hF : IsGenFib F) (m : ℤ) :
    F (m + 1) = F m + F (m - 1) ∧ F (m + 2) = F (m + 1) + F m ∧ F (m - 2) = F m - F (m - 1) := by
  have h1 := hF.apply_add_two (m - 1)
  have h2 := hF.apply_add_two m
  have h3 := hF.apply_add_two (m - 2)
  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at h1
  rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega] at h3
  exact ⟨h1, h2, by linear_combination -h3⟩

private theorem cubic_split_P_add {K : Type*} [CommRing K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq) (u v w : ℤ) :
    (3 * H 0 - H 1) * (2 * G (u + v) * Kseq w + G (u + v - 1) * Kseq (w - 1) +
        G (u + v + 1) * Kseq (w + 1)) +
      (2 * H 1 - H 0) * (2 * G (u + v + 1) * Kseq w + G (u + v) * Kseq (w - 1) +
        G (u + v + 2) * Kseq (w + 1)) =
      5 * (G u * H v * Kseq w + G (u + 1) * H (v + 1) * Kseq (w + 1) -
        G (u - 1) * H (v - 1) * Kseq (w - 1)) := by
  have hp0 := hG.prodsec1 hH u v; have hpm := hG.prodsec1 hH u (v - 1)
  have hpp := hG.prodsec1 hH u (v + 1)
  rw [show u + (v - 1) = u + v - 1 by omega, show u + v - 1 + 1 = u + v by omega,
    show v - 1 - 1 = v - 2 by omega, show v - 1 + 1 = v by omega] at hpm
  rw [show u + (v + 1) = u + v + 1 by omega, show u + v + 1 + 1 = u + v + 2 by omega,
    show v + 1 - 1 = v by omega, show v + 1 + 1 = v + 2 by omega] at hpp
  have h1 : (3 * H 0 - H 1) * (2 * G (u + v) * Kseq w + G (u + v - 1) * Kseq (w - 1) +
        G (u + v + 1) * Kseq (w + 1)) +
      (2 * H 1 - H 0) * (2 * G (u + v + 1) * Kseq w + G (u + v) * Kseq (w - 1) +
        G (u + v + 2) * Kseq (w + 1)) =
      2 * (2 * G u * H v + G (u - 1) * H (v - 1) + G (u + 1) * H (v + 1)) * Kseq w +
        (2 * G u * H (v - 1) + G (u - 1) * H (v - 2) + G (u + 1) * H v) * Kseq (w - 1) +
        (2 * G u * H (v + 1) + G (u - 1) * H v + G (u + 1) * H (v + 2)) * Kseq (w + 1) := by
    linear_combination 2 * Kseq w * hp0 + Kseq (w - 1) * hpm + Kseq (w + 1) * hpp
  rcases genFib_window hG u with ⟨hg1, -, -⟩
  rcases genFib_window hH v with ⟨hh1, hh2, hhm⟩
  rcases genFib_window hK w with ⟨hk1, -, -⟩
  rw [h1, hg1, hh2, hh1, hhm, hk1]; ring

private theorem cubic_split_P_sub {K : Type*} [CommRing K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq) (u v w : ℤ) :
    (3 * H 0 - H 1) * (3 * G (u + v) * Kseq w - G (u + v - 1) * Kseq (w - 1) -
        G (u + v + 1) * Kseq (w + 1)) +
      (2 * H 1 - H 0) * (3 * G (u + v + 1) * Kseq w - G (u + v) * Kseq (w - 1) -
        G (u + v + 2) * Kseq (w + 1)) =
      5 * (G u * H v * Kseq w + G (u - 1) * H (v - 1) * Kseq (w + 1) -
        G (u + 1) * H (v + 1) * Kseq (w - 1)) := by
  have hp0 := hG.prodsec1 hH u v; have hpm := hG.prodsec1 hH u (v - 1)
  have hpp := hG.prodsec1 hH u (v + 1)
  rw [show u + (v - 1) = u + v - 1 by omega, show u + v - 1 + 1 = u + v by omega,
    show v - 1 - 1 = v - 2 by omega, show v - 1 + 1 = v by omega] at hpm
  rw [show u + (v + 1) = u + v + 1 by omega, show u + v + 1 + 1 = u + v + 2 by omega,
    show v + 1 - 1 = v by omega, show v + 1 + 1 = v + 2 by omega] at hpp
  have h1 : (3 * H 0 - H 1) * (3 * G (u + v) * Kseq w - G (u + v - 1) * Kseq (w - 1) -
        G (u + v + 1) * Kseq (w + 1)) +
      (2 * H 1 - H 0) * (3 * G (u + v + 1) * Kseq w - G (u + v) * Kseq (w - 1) -
        G (u + v + 2) * Kseq (w + 1)) =
      3 * (2 * G u * H v + G (u - 1) * H (v - 1) + G (u + 1) * H (v + 1)) * Kseq w -
        (2 * G u * H (v - 1) + G (u - 1) * H (v - 2) + G (u + 1) * H v) * Kseq (w - 1) -
        (2 * G u * H (v + 1) + G (u - 1) * H v + G (u + 1) * H (v + 2)) * Kseq (w + 1) := by
    linear_combination 3 * Kseq w * hp0 - Kseq (w - 1) * hpm - Kseq (w + 1) * hpp
  rcases genFib_window hG u with ⟨hg1, -, -⟩
  rcases genFib_window hH v with ⟨hh1, hh2, hhm⟩
  rcases genFib_window hK w with ⟨hk1, -, -⟩
  rw [h1, hg1, hh2, hh1, hhm, hk1]; ring

private theorem cubic_split_Q_add {K : Type*} [Field K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq) (u v w : ℤ) :
    (-1 : K) ^ v * ((2 * H 0 + H 1) * (3 * G (u - v) * Kseq w -
          G (u - v - 1) * Kseq (w - 1) - G (u - v + 1) * Kseq (w + 1)) -
        (2 * H 1 - H 0) * (3 * G (u - v + 1) * Kseq w - G (u - v) * Kseq (w - 1) -
          G (u - v + 2) * Kseq (w + 1))) =
      5 * (G u * H v * Kseq w + G (u + 1) * H (v - 1) * Kseq (w - 1) -
        G (u - 1) * H (v + 1) * Kseq (w + 1)) := by
  have hq0 := hG.prodsec2 hH u v; have hqm := hG.prodsec2 hH (u - 1) v
  have hqp := hG.prodsec2 hH (u + 1) v
  rw [show u - 1 - v = u - v - 1 by omega, show u - v - 1 + 1 = u - v by omega,
    show u - 1 - 1 = u - 2 by omega, show u - 1 + 1 = u by omega] at hqm
  rw [show u + 1 - v = u - v + 1 by omega, show u - v + 1 + 1 = u - v + 2 by omega,
    show u + 1 - 1 = u by omega, show u + 1 + 1 = u + 2 by omega] at hqp
  have h1 : (-1 : K) ^ v * ((2 * H 0 + H 1) * (3 * G (u - v) * Kseq w -
          G (u - v - 1) * Kseq (w - 1) - G (u - v + 1) * Kseq (w + 1)) -
        (2 * H 1 - H 0) * (3 * G (u - v + 1) * Kseq w - G (u - v) * Kseq (w - 1) -
          G (u - v + 2) * Kseq (w + 1))) =
      3 * (3 * G u * H v - G (u - 1) * H (v - 1) - G (u + 1) * H (v + 1)) * Kseq w -
        (3 * G (u - 1) * H v - G (u - 2) * H (v - 1) - G u * H (v + 1)) * Kseq (w - 1) -
        (3 * G (u + 1) * H v - G u * H (v - 1) - G (u + 2) * H (v + 1)) * Kseq (w + 1) := by
    linear_combination 3 * Kseq w * hq0 - Kseq (w - 1) * hqm - Kseq (w + 1) * hqp
  rcases genFib_window hG u with ⟨hg1, hg2, hgm⟩
  rcases genFib_window hH v with ⟨hh1, -, -⟩
  rcases genFib_window hK w with ⟨hk1, -, -⟩
  rw [h1, hg2, hg1, hgm, hh1, hk1]; ring

private theorem cubic_split_Q_sub_v {K : Type*} [Field K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq) (u v w : ℤ) :
    (-1 : K) ^ v * ((2 * H 0 + H 1) * (2 * G (u - v) * Kseq w +
          G (u - v - 1) * Kseq (w - 1) + G (u - v + 1) * Kseq (w + 1)) -
        (2 * H 1 - H 0) * (2 * G (u - v + 1) * Kseq w + G (u - v) * Kseq (w - 1) +
          G (u - v + 2) * Kseq (w + 1))) =
      5 * (G u * H v * Kseq w + G (u - 1) * H (v + 1) * Kseq (w - 1) -
        G (u + 1) * H (v - 1) * Kseq (w + 1)) := by
  have hq0 := hG.prodsec2 hH u v; have hqp := hG.prodsec2 hH u (v + 1)
  have hqm := hG.prodsec2 hH u (v - 1)
  rw [show u - (v + 1) = u - v - 1 by omega, show u - v - 1 + 1 = u - v by omega,
    show v + 1 - 1 = v by omega, show v + 1 + 1 = v + 2 by omega,
    zpow_add₀ (by norm_num), zpow_one, mul_neg_one] at hqp
  rw [show u - (v - 1) = u - v + 1 by omega, show u - v + 1 + 1 = u - v + 2 by omega,
    show v - 1 - 1 = v - 2 by omega, show v - 1 + 1 = v by omega,
    zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one] at hqm
  have h1 : (-1 : K) ^ v * ((2 * H 0 + H 1) * (2 * G (u - v) * Kseq w +
          G (u - v - 1) * Kseq (w - 1) + G (u - v + 1) * Kseq (w + 1)) -
        (2 * H 1 - H 0) * (2 * G (u - v + 1) * Kseq w + G (u - v) * Kseq (w - 1) +
          G (u - v + 2) * Kseq (w + 1))) =
      2 * (3 * G u * H v - G (u - 1) * H (v - 1) - G (u + 1) * H (v + 1)) * Kseq w -
        (3 * G u * H (v + 1) - G (u - 1) * H v - G (u + 1) * H (v + 2)) * Kseq (w - 1) -
        (3 * G u * H (v - 1) - G (u - 1) * H (v - 2) - G (u + 1) * H v) * Kseq (w + 1) := by
    linear_combination 2 * Kseq w * hq0 - Kseq (w - 1) * hqp - Kseq (w + 1) * hqm
  rcases genFib_window hG u with ⟨hg1, -, -⟩
  rcases genFib_window hH v with ⟨hh1, hh2, hhm⟩
  rcases genFib_window hK w with ⟨hk1, -, -⟩
  rw [h1, hg1, hh2, hh1, hhm, hk1]; ring

private theorem sum_choose_alt_const_mul_add {K : Type*} [Field K] {Kseq : ℤ → K}
    (hK : IsGenFib Kseq) (c : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (-1 : K) ^ k * c * Kseq (r + (k : ℤ)) =
      c * ((-1 : K) ^ n * Kseq (r - (n : ℤ))) := by
  have hs := sum_choose_one_step Kseq (-1 : K) (-1 : K) 1 (-1) (step_one_neg hK) n r
  rw [show ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (-1 : K) ^ k * c * Kseq (r + (k : ℤ)) =
      c * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (-1 : K) ^ k * Kseq (r + 1 * (k : ℤ)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [one_mul]; ring, hs]
  rw [show r + (-1 : ℤ) * (n : ℤ) = r - (n : ℤ) by ring]

private theorem sum_choose_const_mul_add {K : Type*} [Field K] {Kseq : ℤ → K}
    (hK : IsGenFib Kseq) (c : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * c * Kseq (r + (k : ℤ)) =
      c * Kseq (r + 2 * (n : ℤ)) := by
  have hs := sum_choose_one_step Kseq 1 1 1 2 (step_one hK) n r
  simp only [one_pow, mul_one, one_mul] at hs
  rw [show ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * c * Kseq (r + (k : ℤ)) =
      c * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * Kseq (r + (k : ℤ)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring, hs]

private theorem sum_choose_alt_const_mul_sub {K : Type*} [Field K] {Kseq : ℤ → K}
    (hK : IsGenFib Kseq) (c : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * (-1 : K) ^ k * c * Kseq (r - (k : ℤ)) =
      c * Kseq (r - 2 * (n : ℤ)) := by
  have hk2 : ∀ m : ℤ, Kseq m + (-1 : K) * Kseq (m + (-1)) = 1 * Kseq (m + (-2)) := fun m ↦ by
    have hh := hK.apply_add_two (m - 2)
    rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega] at hh
    rw [show m + (-1 : ℤ) = m - 1 by ring, show m + (-2 : ℤ) = m - 2 by ring, one_mul]
    linear_combination hh
  have hs := sum_choose_one_step Kseq (-1 : K) 1 (-1) (-2) hk2 n r
  simp only [one_pow, one_mul] at hs
  rw [show ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (-1 : K) ^ k * c * Kseq (r - (k : ℤ)) =
      c * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (-1 : K) ^ k * Kseq (r + (-1) * (k : ℤ)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
      rw [show r + (-1) * (k : ℤ) = r - (k : ℤ) by ring]; ring, hs]
  rw [show r + (-2 : ℤ) * (n : ℤ) = r - 2 * (n : ℤ) by ring]

private theorem sum_choose_const_mul_sub {K : Type*} [Field K] {Kseq : ℤ → K}
    (hK : IsGenFib Kseq) (c : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * c * Kseq (r - (k : ℤ)) =
      c * Kseq (r + (n : ℤ)) := by
  have hk2 : ∀ m : ℤ, Kseq m + (1 : K) * Kseq (m + (-1)) = 1 * Kseq (m + 1) := fun m ↦ by
    have hh := hK.apply_add_two (m - 1)
    rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hh
    rw [show m + (-1 : ℤ) = m - 1 by ring]; linear_combination -hh
  have hs := sum_choose_one_step Kseq 1 1 (-1) 1 hk2 n r
  simp only [one_pow, mul_one, one_mul] at hs
  rw [show ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * c * Kseq (r - (k : ℤ)) =
      c * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) * Kseq (r + (-1) * (k : ℤ)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
      rw [show r + (-1) * (k : ℤ) = r - (k : ℤ) by ring]; ring, hs]

private theorem five_mul_sum_choose_cubic_split {K : Type*} [Field K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q r b d c : ℤ) (x : K) (n : ℕ) :
    5 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)) *
          Kseq (r + c * (k : ℤ)) =
      (3 * H 0 - H 1) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * x ^ k * G (p + q + (b + d) * (k : ℤ)) * Kseq (r + c * (k : ℤ)) +
      (2 * H 1 - H 0) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * x ^ k * G (p + q + 1 + (b + d) * (k : ℤ)) *
          Kseq (r + c * (k : ℤ)) +
      (-1 : K) ^ q * (2 * H 0 + H 1) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * ((-1 : K) ^ d * x) ^ k *
          G (p - q + (b - d) * (k : ℤ)) * Kseq (r + c * (k : ℤ)) -
      (-1 : K) ^ q * (2 * H 1 - H 0) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * ((-1 : K) ^ d * x) ^ k *
          G (p - q + 1 + (b - d) * (k : ℤ)) * Kseq (r + c * (k : ℤ)) := by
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
  rw [show 5 * ((Nat.choose n k : K) * x ^ k * G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)) *
        Kseq (r + c * (k : ℤ))) =
      (Nat.choose n k : K) * x ^ k * (5 * (G (p + b * (k : ℤ)) * H (q + d * (k : ℤ)))) *
        Kseq (r + c * (k : ℤ)) by ring, hprod, mul_pow]; ring

/-! ### Section 14: Cubic Binomial Summation Identities -/

/-- Cubic binomial summation `∑ C(n, k) G_{p+k} H_{q+k} K_{r+k}`. -/
theorem sum_choose_cubic_add_add_add {K : Type*} [Field K] [CharZero K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq) (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) * Kseq (r + (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (G p * H (q + (n : ℤ)) * Kseq (r + (n : ℤ)) +
          G (p + 1) * H (q + (n : ℤ) + 1) * Kseq (r + (n : ℤ) + 1) -
          G (p - 1) * H (q + (n : ℤ) - 1) * Kseq (r + (n : ℤ) - 1)) +
        (G p * H q * Kseq (r + (n : ℤ)) + G (p - 1) * H (q - 1) * Kseq (r + (n : ℤ) + 1) -
          G (p + 1) * H (q + 1) * Kseq (r + (n : ℤ) - 1)) +
        (-1 : K) ^ n * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) *
          Kseq (r - (n : ℤ))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_cubic_split hG hH (Kseq := Kseq) p q r 1 1 1 1 n
  simp only [one_pow, mul_one, one_mul, show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num] at hl
  have ha0 := sum_choose_mul_add_two_mul_add hG hK (p + q) r n
  have ha1 := sum_choose_mul_add_two_mul_add hG hK (p + q + 1) r n
  have hp1 := cubic_split_P_add hG hH hK p (q + (n : ℤ)) (r + (n : ℤ))
  have hp2 := cubic_split_P_sub hG hH hK p q (r + (n : ℤ))
  have hq := hG.prodsec2 hH p q
  simp only [show p + (q + (n : ℤ)) = p + q + (n : ℤ) by omega,
    show p + q + 1 + (n : ℤ) = p + q + (n : ℤ) + 1 by omega,
    show p + q + (n : ℤ) + 1 - 1 = p + q + (n : ℤ) by omega,
    show p + q + (n : ℤ) + 1 + 1 = p + q + (n : ℤ) + 2 by omega,
    show p + q + 1 - 1 = p + q by omega,
    show p + q + 1 + 1 = p + q + 2 by omega] at hp1 hp2 ha1
  rw [hl, ha0, ha1, sum_choose_alt_const_mul_add hK, sum_choose_alt_const_mul_add hK,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (1 / 5 : K) * ((2 : K) ^ n * hp1 + hp2) +
    (-1 : K) ^ n * Kseq (r - (n : ℤ)) * hq

/-- Alternating cubic binomial summation `∑ C(n, k) (-1)^k G_{p+k} H_{q+k} K_{r+k}`. -/
theorem sum_choose_neg_one_pow_cubic_add_add_add {K : Type*} [Field K] [CharZero K]
    {G H Kseq : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (-1 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) *
          Kseq (r + (k : ℤ)) =
      1 / 5 * ((-1 : K) ^ n * (2 : K) ^ n * (G p * H (q + (n : ℤ)) * Kseq r +
          G (p + 1) * H (q + (n : ℤ) + 1) * Kseq (r + 1) -
          G (p - 1) * H (q + (n : ℤ) - 1) * Kseq (r - 1)) +
        (G p * H (q + 2 * (n : ℤ)) * Kseq r +
          G (p - 1) * H (q + 2 * (n : ℤ) - 1) * Kseq (r + 1) -
          G (p + 1) * H (q + 2 * (n : ℤ) + 1) * Kseq (r - 1)) +
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) *
          Kseq (r + 2 * (n : ℤ))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_cubic_split hG hH (Kseq := Kseq) p q r 1 1 1 (-1 : K) n
  simp only [show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num, mul_neg_one, neg_neg, one_pow, mul_one,
    one_mul] at hl
  have ha0 := sum_choose_neg_one_pow_mul_add_two_mul_add hG hK (p + q) r n
  have ha1 := sum_choose_neg_one_pow_mul_add_two_mul_add hG hK (p + q + 1) r n
  have hp1 := cubic_split_P_add hG hH hK p (q + (n : ℤ)) r
  have hp2 := cubic_split_P_sub hG hH hK p (q + 2 * (n : ℤ)) r
  have hq := hG.prodsec2 hH p q
  simp only [show p + (q + (n : ℤ)) = p + q + (n : ℤ) by omega,
    show p + (q + 2 * (n : ℤ)) = p + q + 2 * (n : ℤ) by omega,
    show p + q + 1 + (n : ℤ) = p + q + (n : ℤ) + 1 by omega,
    show p + q + (n : ℤ) + 1 - 1 = p + q + (n : ℤ) by omega,
    show p + q + (n : ℤ) + 1 + 1 = p + q + (n : ℤ) + 2 by omega,
    show p + q + 1 + 2 * (n : ℤ) = p + q + 2 * (n : ℤ) + 1 by omega,
    show p + q + 2 * (n : ℤ) + 1 - 1 = p + q + 2 * (n : ℤ) by omega,
    show p + q + 2 * (n : ℤ) + 1 + 1 = p + q + 2 * (n : ℤ) + 2 by omega] at hp1 hp2 ha1
  rw [hl, ha0, ha1, sum_choose_const_mul_add hK, sum_choose_const_mul_add hK,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (1 / 5 : K) * ((-1 : K) ^ n * (2 : K) ^ n * hp1 + hp2) +
    Kseq (r + 2 * (n : ℤ)) * hq

/-- Cubic binomial summation `∑ C(n, k) G_{p+k} H_{q+k} K_{r-k}`. -/
theorem sum_choose_cubic_add_add_sub {K : Type*} [Field K] [CharZero K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq) (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) * Kseq (r - (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (G p * H q * Kseq (r - (n : ℤ)) +
          G (p - 1) * H (q - 1) * Kseq (r - (n : ℤ) + 1) -
          G (p + 1) * H (q + 1) * Kseq (r - (n : ℤ) - 1)) +
        (G p * H (q + (n : ℤ)) * Kseq (r + (n : ℤ)) +
          G (p + 1) * H (q + (n : ℤ) + 1) * Kseq (r + (n : ℤ) + 1) -
          G (p - 1) * H (q + (n : ℤ) - 1) * Kseq (r + (n : ℤ) - 1)) +
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) *
          Kseq (r - 2 * (n : ℤ))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_cubic_split hG hH (Kseq := Kseq) p q r 1 1 (-1) 1 n
  simp only [one_pow, one_mul, show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num, mul_one,
    show ∀ k : ℕ, r + (-1 : ℤ) * (k : ℤ) = r - (k : ℤ) by intro; ring] at hl
  have ha0 := sum_choose_mul_add_two_mul_sub hG hK (p + q) r n
  have ha1 := sum_choose_mul_add_two_mul_sub hG hK (p + q + 1) r n
  have hp1 := cubic_split_P_add hG hH hK p (q + (n : ℤ)) (r + (n : ℤ))
  have hp2 := cubic_split_P_sub hG hH hK p q (r - (n : ℤ))
  have hq := hG.prodsec2 hH p q
  simp only [show p + (q + (n : ℤ)) = p + q + (n : ℤ) by omega,
    show p + q + 1 + (n : ℤ) = p + q + (n : ℤ) + 1 by omega,
    show p + q + (n : ℤ) + 1 - 1 = p + q + (n : ℤ) by omega,
    show p + q + (n : ℤ) + 1 + 1 = p + q + (n : ℤ) + 2 by omega,
    show p + q + 1 - 1 = p + q by omega,
    show p + q + 1 + 1 = p + q + 2 by omega] at hp1 hp2 ha1
  rw [hl, ha0, ha1, sum_choose_alt_const_mul_sub hK, sum_choose_alt_const_mul_sub hK,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (1 / 5 : K) * ((2 : K) ^ n * hp2 + hp1) + Kseq (r - 2 * (n : ℤ)) * hq

/-- Alternating cubic binomial summation `∑ C(n, k) (-1)^k G_{p+k} H_{q+k} K_{r-k}`. -/
theorem sum_choose_neg_one_pow_cubic_add_add_sub {K : Type*} [Field K] [CharZero K]
    {G H Kseq : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (-1 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) *
          Kseq (r - (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (G (p + (n : ℤ)) * H (q + (n : ℤ)) * Kseq r +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) * Kseq (r + 1) -
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) * Kseq (r - 1)) +
        (-1 : K) ^ n * (G p * H (q - (n : ℤ)) * Kseq r +
          G (p + 1) * H (q - (n : ℤ) + 1) * Kseq (r + 1) -
          G (p - 1) * H (q - (n : ℤ) - 1) * Kseq (r - 1)) +
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) *
          Kseq (r + (n : ℤ))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_cubic_split hG hH (Kseq := Kseq) p q r 1 1 (-1) (-1 : K) n
  simp only [show (1 : ℤ) + 1 = 2 by rfl, sub_self, zero_mul, add_zero,
    show (-1 : K) ^ (1 : ℤ) = -1 by norm_num, mul_neg_one, neg_neg, one_pow, mul_one, one_mul,
    show ∀ k : ℕ, r + (-1 : ℤ) * (k : ℤ) = r - (k : ℤ) by intro; ring] at hl
  have ha0 := sum_choose_neg_one_pow_mul_add_two_mul_sub hG hK (p + q) r n
  have ha1 := sum_choose_neg_one_pow_mul_add_two_mul_sub hG hK (p + q + 1) r n
  have hp1 := cubic_split_P_add hG hH hK p (q - (n : ℤ)) r
  have hp2 := cubic_split_P_sub hG hH hK (p + (n : ℤ)) (q + (n : ℤ)) r
  have hq := hG.prodsec2 hH p q
  simp only [show p + (q - (n : ℤ)) = p + q - (n : ℤ) by omega,
    show p + q + 1 - (n : ℤ) = p + q - (n : ℤ) + 1 by omega,
    show p + q - (n : ℤ) + 1 - 1 = p + q - (n : ℤ) by omega,
    show p + q - (n : ℤ) + 1 + 1 = p + q - (n : ℤ) + 2 by omega,
    show p + (n : ℤ) + (q + (n : ℤ)) = p + q + 2 * (n : ℤ) by omega,
    show p + q + 1 + 2 * (n : ℤ) = p + q + 2 * (n : ℤ) + 1 by omega,
    show p + q + 2 * (n : ℤ) + 1 - 1 = p + q + 2 * (n : ℤ) by omega,
    show p + q + 2 * (n : ℤ) + 1 + 1 = p + q + 2 * (n : ℤ) + 2 by omega] at hp1 hp2 ha1
  rw [hl, ha0, ha1, sum_choose_const_mul_sub hK, sum_choose_const_mul_sub hK,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (1 / 5 : K) * ((2 : K) ^ n * hp2 + (-1 : K) ^ n * hp1) +
    Kseq (r + (n : ℤ)) * hq

/-- Cubic binomial summation `∑ C(n, k) G_{p+k} H_{q-k} K_{r-k}`. -/
theorem sum_choose_cubic_add_sub_sub {K : Type*} [Field K] [CharZero K] {G H Kseq : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq) (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * G (p + (k : ℤ)) * H (q - (k : ℤ)) * Kseq (r - (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (G (p + 2 * (n : ℤ)) * H q * Kseq r +
          G (p + 2 * (n : ℤ) + 1) * H (q - 1) * Kseq (r - 1) -
          G (p + 2 * (n : ℤ) - 1) * H (q + 1) * Kseq (r + 1)) +
        (G p * H (q + (n : ℤ)) * Kseq r +
          G (p - 1) * H (q + (n : ℤ) + 1) * Kseq (r - 1) -
          G (p + 1) * H (q + (n : ℤ) - 1) * Kseq (r + 1)) +
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) * Kseq (r + (n : ℤ))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_cubic_split hG hH (Kseq := Kseq) p q r 1 (-1) (-1) 1 n
  simp only [one_pow, one_mul, add_neg_cancel, zero_mul, add_zero, sub_neg_eq_add,
    show (1 : ℤ) + 1 = 2 by rfl, show (-1 : K) ^ (-1 : ℤ) = -1 by norm_num, mul_one,
    show ∀ k : ℕ, r + (-1 : ℤ) * (k : ℤ) = r - (k : ℤ) by intro; ring,
    show ∀ k : ℕ, q + (-1 : ℤ) * (k : ℤ) = q - (k : ℤ) by intro; ring] at hl
  have ha0 := sum_choose_neg_one_pow_mul_add_two_mul_sub hG hK (p - q) r n
  have ha1 := sum_choose_neg_one_pow_mul_add_two_mul_sub hG hK (p - q + 1) r n
  have hq1 := cubic_split_Q_add hG hH hK (p + 2 * (n : ℤ)) q r
  have hq2 := cubic_split_Q_sub_v hG hH hK p (q + (n : ℤ)) r
  have hp := hG.prodsec1 hH p q
  rw [show (-1 : K) ^ (q + (n : ℤ)) = (-1 : K) ^ q * (-1 : K) ^ n by
    rw [neg_one_zpow_add, neg_one_zpow_natCast]] at hq2
  simp only [show p + 2 * (n : ℤ) - q = p - q + 2 * (n : ℤ) by omega,
    show p - q + 1 + 2 * (n : ℤ) = p - q + 2 * (n : ℤ) + 1 by omega,
    show p - q + 2 * (n : ℤ) + 1 - 1 = p - q + 2 * (n : ℤ) by omega,
    show p - q + 2 * (n : ℤ) + 1 + 1 = p - q + 2 * (n : ℤ) + 2 by omega,
    show p - (q + (n : ℤ)) = p - q - (n : ℤ) by omega,
    show p - q + 1 - (n : ℤ) = p - q - (n : ℤ) + 1 by omega,
    show p - q - (n : ℤ) + 1 - 1 = p - q - (n : ℤ) by omega,
    show p - q - (n : ℤ) + 1 + 1 = p - q - (n : ℤ) + 2 by omega] at hq1 hq2 ha1
  rw [hl, ha0, ha1, sum_choose_const_mul_sub hK, sum_choose_const_mul_sub hK,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (1 / 5 : K) * ((2 : K) ^ n * hq1 + hq2) + Kseq (r + (n : ℤ)) * hp

/-- Alternating cubic binomial summation `∑ C(n, k) (-1)^k G_{p+k} H_{q-k} K_{r-k}`. -/
theorem sum_choose_neg_one_pow_cubic_add_sub_sub {K : Type*} [Field K] [CharZero K]
    {G H Kseq : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib Kseq)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : K) * (-1 : K) ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) *
          Kseq (r - (k : ℤ)) =
      1 / 5 * ((2 : K) ^ n * (G p * H q * Kseq (r - (n : ℤ)) +
          G (p + 1) * H (q - 1) * Kseq (r - (n : ℤ) - 1) -
          G (p - 1) * H (q + 1) * Kseq (r - (n : ℤ) + 1)) +
        (G (p + (n : ℤ)) * H q * Kseq (r + (n : ℤ)) +
          G (p + (n : ℤ) - 1) * H (q + 1) * Kseq (r + (n : ℤ) - 1) -
          G (p + (n : ℤ) + 1) * H (q - 1) * Kseq (r + (n : ℤ) + 1)) +
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) *
          Kseq (r - 2 * (n : ℤ))) := by
  apply mul_left_cancel₀ (by norm_num : (5 : K) ≠ 0)
  have hl := five_mul_sum_choose_cubic_split hG hH (Kseq := Kseq) p q r 1 (-1) (-1) (-1 : K) n
  simp only [add_neg_cancel, zero_mul, add_zero, sub_neg_eq_add, show (1 : ℤ) + 1 = 2 by rfl,
    show (-1 : K) ^ (-1 : ℤ) = -1 by norm_num, mul_neg_one, neg_neg, one_pow, mul_one, one_mul,
    show ∀ k : ℕ, r + (-1 : ℤ) * (k : ℤ) = r - (k : ℤ) by intro; ring,
    show ∀ k : ℕ, q + (-1 : ℤ) * (k : ℤ) = q - (k : ℤ) by intro; ring] at hl
  have ha0 := sum_choose_mul_add_two_mul_sub hG hK (p - q) r n
  have ha1 := sum_choose_mul_add_two_mul_sub hG hK (p - q + 1) r n
  have hq1 := cubic_split_Q_add hG hH hK p q (r - (n : ℤ))
  have hq2 : (-1 : K) ^ q * ((2 * H 0 + H 1) * (2 * G (p - q + (n : ℤ)) * Kseq (r + (n : ℤ)) +
          G (p - q + (n : ℤ) - 1) * Kseq (r + (n : ℤ) - 1) +
          G (p - q + (n : ℤ) + 1) * Kseq (r + (n : ℤ) + 1)) -
        (2 * H 1 - H 0) * (2 * G (p - q + (n : ℤ) + 1) * Kseq (r + (n : ℤ)) +
          G (p - q + (n : ℤ)) * Kseq (r + (n : ℤ) - 1) +
          G (p - q + (n : ℤ) + 2) * Kseq (r + (n : ℤ) + 1))) =
      5 * (G (p + (n : ℤ)) * H q * Kseq (r + (n : ℤ)) +
        G (p + (n : ℤ) - 1) * H (q + 1) * Kseq (r + (n : ℤ) - 1) -
        G (p + (n : ℤ) + 1) * H (q - 1) * Kseq (r + (n : ℤ) + 1)) := by
    have ha := hG.prodsec2 hH (p + (n : ℤ)) q; have hm := hG.prodsec2 hH (p + (n : ℤ) - 1) q
    have hp' := hG.prodsec2 hH (p + (n : ℤ) + 1) q
    rw [show p + (n : ℤ) - q = p - q + (n : ℤ) by omega] at ha
    rw [show p + (n : ℤ) - 1 - q = p - q + (n : ℤ) - 1 by omega,
      show p - q + (n : ℤ) - 1 + 1 = p - q + (n : ℤ) by omega,
      show p + (n : ℤ) - 1 - 1 = p + (n : ℤ) - 2 by omega,
      show p + (n : ℤ) - 1 + 1 = p + (n : ℤ) by omega] at hm
    rw [show p + (n : ℤ) + 1 - q = p - q + (n : ℤ) + 1 by omega,
      show p - q + (n : ℤ) + 1 + 1 = p - q + (n : ℤ) + 2 by omega,
      show p + (n : ℤ) + 1 - 1 = p + (n : ℤ) by omega,
      show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by omega] at hp'
    have hL2 : (-1 : K) ^ q * ((2 * H 0 + H 1) * (2 * G (p - q + (n : ℤ)) * Kseq (r + (n : ℤ)) +
            G (p - q + (n : ℤ) - 1) * Kseq (r + (n : ℤ) - 1) +
            G (p - q + (n : ℤ) + 1) * Kseq (r + (n : ℤ) + 1)) -
          (2 * H 1 - H 0) * (2 * G (p - q + (n : ℤ) + 1) * Kseq (r + (n : ℤ)) +
            G (p - q + (n : ℤ)) * Kseq (r + (n : ℤ) - 1) +
            G (p - q + (n : ℤ) + 2) * Kseq (r + (n : ℤ) + 1))) =
        2 * (3 * G (p + (n : ℤ)) * H q - G (p + (n : ℤ) - 1) * H (q - 1) -
            G (p + (n : ℤ) + 1) * H (q + 1)) * Kseq (r + (n : ℤ)) +
          (3 * G (p + (n : ℤ) - 1) * H q - G (p + (n : ℤ) - 2) * H (q - 1) -
            G (p + (n : ℤ)) * H (q + 1)) * Kseq (r + (n : ℤ) - 1) +
          (3 * G (p + (n : ℤ) + 1) * H q - G (p + (n : ℤ)) * H (q - 1) -
            G (p + (n : ℤ) + 2) * H (q + 1)) * Kseq (r + (n : ℤ) + 1) := by
      linear_combination 2 * Kseq (r + (n : ℤ)) * ha + Kseq (r + (n : ℤ) - 1) * hm +
        Kseq (r + (n : ℤ) + 1) * hp'
    rcases genFib_window hG (p + (n : ℤ)) with ⟨hg1, hg2, hgm⟩
    rcases genFib_window hH q with ⟨hh1, -, -⟩
    rcases genFib_window hK (r + (n : ℤ)) with ⟨hk1, -, -⟩
    rw [hL2, hg2, hg1, hgm, hh1, hk1]; ring
  have hp := hG.prodsec1 hH p q
  simp only [show p - q + 1 + (n : ℤ) = p - q + (n : ℤ) + 1 by omega,
    show p - q + (n : ℤ) + 1 - 1 = p - q + (n : ℤ) by omega,
    show p - q + (n : ℤ) + 1 + 1 = p - q + (n : ℤ) + 2 by omega,
    show p - q + 1 - 1 = p - q by omega,
    show p - q + 1 + 1 = p - q + 2 by omega] at ha1
  rw [hl, ha0, ha1, sum_choose_alt_const_mul_sub hK, sum_choose_alt_const_mul_sub hK,
    ← mul_assoc (5 : K) (1 / 5), mul_one_div_cancel (by norm_num : (5 : K) ≠ 0), one_mul]
  linear_combination (1 / 5 : K) * ((2 : K) ^ n * hq1 + hq2) + Kseq (r - 2 * (n : ℤ)) * hp

/-- Concrete non-vacuous specialization over `ℚ` of `sum_choose_cubic_add_add_add` to
`Int.fib` and `Int.lucas`: `∑ C(n, k) F_k L_{k+1} F_{k+2}`. -/
theorem sum_choose_cubic_add_add_add_fib_lucas (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * (Int.fib (k : ℤ) : ℚ) * (Int.lucas (1 + (k : ℤ)) : ℚ) *
          (Int.fib (2 + (k : ℤ)) : ℚ) =
      1 / 5 * ((2 : ℚ) ^ n * ((Int.lucas (2 + (n : ℤ)) : ℚ) * (Int.fib (3 + (n : ℤ)) : ℚ) -
          (Int.lucas (n : ℤ) : ℚ) * (Int.fib (1 + (n : ℤ)) : ℚ)) +
        (2 * (Int.fib (3 + (n : ℤ)) : ℚ) - 3 * (Int.fib (1 + (n : ℤ)) : ℚ)) -
        5 * (-1 : ℚ) ^ n * (Int.fib (2 - (n : ℤ)) : ℚ)) := by
  have h := sum_choose_cubic_add_add_add (K := ℚ) isGenFib_int_fib isGenFib_int_lucas
    isGenFib_int_fib 0 1 2 n
  have hL : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * (Int.fib (0 + (k : ℤ)) : ℚ) * (Int.lucas (1 + (k : ℤ)) : ℚ) *
          (Int.fib (2 + (k : ℤ)) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * (Int.fib (k : ℤ) : ℚ) * (Int.lucas (1 + (k : ℤ)) : ℚ) *
          (Int.fib (2 + (k : ℤ)) : ℚ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [zero_add]
  have hfm1 : Int.fib (-1 : ℤ) = 1 := by decide
  have hln2 : Int.lucas 2 = 3 := Int.lucas_two
  rw [← hL, h]
  simp only [zero_add, zero_sub, Int.fib_zero, Int.cast_zero, zero_mul, Int.fib_one, Int.cast_one,
    one_mul, Int.lucas_zero, Int.lucas_one, hln2, hfm1,
    show (1 : ℤ) + (n : ℤ) - 1 = (n : ℤ) by omega,
    show (2 : ℤ) + (n : ℤ) - 1 = 1 + (n : ℤ) by omega,
    show (1 : ℤ) + (n : ℤ) + 1 = 2 + (n : ℤ) by omega,
    show (2 : ℤ) + (n : ℤ) + 1 = 3 + (n : ℤ) by omega,
    show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl]
  push_cast; ring

end Papers.arxiv_2106_11838
