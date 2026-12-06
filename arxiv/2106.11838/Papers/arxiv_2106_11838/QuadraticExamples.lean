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
public import Mathlib.Data.Rat.Cast.CharZero

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Generalized Fibonacci Summation Examples

This module formalizes under standard Lean axioms all 74 quadratic generalized Fibonacci
summation examples from Section 11 ("List of Quadratic Examples") of M. J. Kronenburg's paper
*Some Weighted Generalized Fibonacci Number Summation Identities, Part 2* (`arXiv:2106.11838`).

## Main declarations

* Group 1 (`x = 1`, `b > 0`, `d > 0`, 14 identities): `sum_genFib_add_mul_add` through
  `sum_genFib_add_five_mul_mul_add_five_mul`.
* Group 2 (`x = 1`, `b > 0`, `d < 0`, 14 identities): `sum_genFib_add_mul_sub` through
  `sum_genFib_add_five_mul_mul_sub_five_mul`.
* Group 3 (`x = -1`, `b > 0`, `d > 0`, 14 identities): `sum_alt_genFib_add_mul_add` through
  `sum_alt_genFib_add_five_mul_mul_add_five_mul`.
* Group 4 (`x = -1`, `b > 0`, `d < 0`, 14 identities): `sum_alt_genFib_add_mul_sub` through
  `sum_alt_genFib_add_five_mul_mul_sub_five_mul`.
* Exponentially weighted examples (`x ∈ {2, 3, 1/2, 1/3, -2, -3, -1/2, -1/3}`, 18 identities):
  `sum_two_pow_genFib_add_mul_add` through `sum_alt_inv_three_pow_genFib_add_mul_add`.
* Non-vacuity specialization over `ℚ` on `Int.fib` and `Int.lucas`:
  `sum_cube_mul_fib_add_mul_lucas_sub` and `sum_cube_mul_fib_add_mul_lucas_sub_eval`.

## Source correspondence

From `main.tex` (`arXiv:2106.11838`, Section 11, lines 834–1326):
* Lines 834–913: 14 identities for `x = 1, b > 0, d > 0` (including ``).
* Lines 915–1005: 14 identities for `x = 1, b > 0, d < 0` (including ``).
* Lines 1007–1104: 14 identities for `x = -1, b > 0, d > 0` (including ``).
* Lines 1106–1196: 14 identities for `x = -1, b > 0, d < 0`.
* Lines 1198–1231: 5 identities for `x = 2`.
* Lines 1233–1238: 1 identity for `x = 3`.
* Lines 1240–1273: 5 identities for `x = 1 / 2`.
* Lines 1275–1280: 1 identity for `x = 1 / 3`.
* Lines 1282–1295: 2 identities for `x = -2`.
* Lines 1297–1303: 1 identity for `x = -3`.
* Lines 1305–1318: 2 identities for `x = -1 / 2`.
* Lines 1320–1326: 1 identity for `x = -1 / 3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_11838

/-! ### Private recurrence-offset, invariance, and power-step helpers -/

private theorem gf_shift_pos {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G)
    (m k a b : ℤ) (ha : Int.fib (k - 1) = a) (hb : Int.fib k = b) :
    G (m + k) = (a : R) * G m + (b : R) * G (m + 1) := by
  have h := hG.apply_add m k; rw [ha, hb] at h; rw [h]; ring

private theorem gf_m2 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + -2) = 2 * G m - G (m + 1) := by
  simpa [sub_eq_add_neg] using gf_shift_pos hG m (-2) 2 (-1) (by decide) (by decide)
private theorem gf_m1 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + -1) = -G m + G (m + 1) := by
  simpa [sub_eq_add_neg] using gf_shift_pos hG m (-1) (-1) 1 (by decide) (by decide)
private theorem gf_p2 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 2) = G m + G (m + 1) := by
  simpa using gf_shift_pos hG m 2 1 1 (by decide) (by decide)

private theorem inv_add_add_step {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (k : ℕ) :
    3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1) =
      (-1 : R) ^ k * (3 * G (p + k) * H (q + k) -
        G (p + k - 1) * H (q + k - 1) - G (p + k + 1) * H (q + k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, pow_succ, show p + ((k + 1 : ℕ) : ℤ) - 1 = p + k by omega,
      show q + ((k + 1 : ℕ) : ℤ) - 1 = q + k by omega,
      show p + ((k + 1 : ℕ) : ℤ) + 1 = (p + k) + 2 by omega,
      show q + ((k + 1 : ℕ) : ℤ) + 1 = (q + k) + 2 by omega,
      show p + ((k + 1 : ℕ) : ℤ) = (p + k) + 1 by omega,
      show q + ((k + 1 : ℕ) : ℤ) = (q + k) + 1 by omega]
    rw [show p + k - 1 = (p + k) + -1 by omega, show q + k - 1 = (q + k) + -1 by omega,
      gf_m1 hG, gf_m1 hH, gf_p2 hG, gf_p2 hH]
    ring

private theorem inv_add_add_one {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1) =
      (-1 : R) ^ n * (3 * G (p + n) * H (q + n) -
        G (p + n - 1) * H (q + n - 1) - G (p + n + 1) * H (q + n + 1)) :=
  inv_add_add_step hG hH p q n

private theorem inv_add_add_two {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1) =
      3 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) -
        G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ) - 1) -
        G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1) := by
  have h := inv_add_add_step hG hH p q (2 * n)
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
  simpa [Nat.cast_mul] using h

private theorem inv_add_add_three {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1) =
      (-1 : R) ^ n * (3 * G (p + 3 * (n : ℤ)) * H (q + 3 * (n : ℤ)) -
        G (p + 3 * (n : ℤ) - 1) * H (q + 3 * (n : ℤ) - 1) -
        G (p + 3 * (n : ℤ) + 1) * H (q + 3 * (n : ℤ) + 1)) := by
  have h := inv_add_add_step hG hH p q (3 * n)
  rw [pow_mul, show (-1 : R) ^ 3 = -1 by ring] at h
  simpa [Nat.cast_mul] using h

private theorem inv_add_add_four {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1) =
      3 * G (p + 4 * (n : ℤ)) * H (q + 4 * (n : ℤ)) -
        G (p + 4 * (n : ℤ) - 1) * H (q + 4 * (n : ℤ) - 1) -
        G (p + 4 * (n : ℤ) + 1) * H (q + 4 * (n : ℤ) + 1) := by
  have h := inv_add_add_step hG hH p q (4 * n)
  rw [pow_mul, show (-1 : R) ^ 4 = 1 by ring, one_pow, one_mul] at h
  simpa [Nat.cast_mul] using h

private theorem inv_add_add_five {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1) =
      (-1 : R) ^ n * (3 * G (p + 5 * (n : ℤ)) * H (q + 5 * (n : ℤ)) -
        G (p + 5 * (n : ℤ) - 1) * H (q + 5 * (n : ℤ) - 1) -
        G (p + 5 * (n : ℤ) + 1) * H (q + 5 * (n : ℤ) + 1)) := by
  have h := inv_add_add_step hG hH p q (5 * n)
  rw [pow_mul, show (-1 : R) ^ 5 = -1 by ring] at h
  simpa [Nat.cast_mul] using h

private theorem inv_add_sub_step {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (k : ℕ) :
    2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1) =
      2 * G (p + k) * H (q - k) +
        G (p + k - 1) * H (q - k - 1) + G (p + k + 1) * H (q - k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, show p + ((k + 1 : ℕ) : ℤ) - 1 = p + k by omega,
      show p + ((k + 1 : ℕ) : ℤ) + 1 = (p + k) + 2 by omega,
      show p + ((k + 1 : ℕ) : ℤ) = (p + k) + 1 by omega,
      show q - ((k + 1 : ℕ) : ℤ) - 1 = (q - k) + -2 by omega,
      show q - ((k + 1 : ℕ) : ℤ) + 1 = q - k by omega,
      show q - ((k + 1 : ℕ) : ℤ) = (q - k) + -1 by omega]
    rw [show p + k - 1 = (p + k) + -1 by omega, show q - k - 1 = (q - k) + -1 by omega,
      gf_m1 hG, gf_m1 hH, gf_m2 hH, gf_p2 hG]
    ring

private theorem inv_add_sub_one {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1) =
      2 * G (p + (n : ℤ)) * H (q - (n : ℤ)) +
        G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) +
        G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1) :=
  inv_add_sub_step hG hH p q n

private theorem inv_add_sub_two {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1) =
      2 * G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ)) +
        G (p + 2 * (n : ℤ) - 1) * H (q - 2 * (n : ℤ) - 1) +
        G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ) + 1) := by
  simpa [Nat.cast_mul] using inv_add_sub_step hG hH p q (2 * n)

private theorem inv_add_sub_three {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1) =
      2 * G (p + 3 * (n : ℤ)) * H (q - 3 * (n : ℤ)) +
        G (p + 3 * (n : ℤ) - 1) * H (q - 3 * (n : ℤ) - 1) +
        G (p + 3 * (n : ℤ) + 1) * H (q - 3 * (n : ℤ) + 1) := by
  simpa [Nat.cast_mul] using inv_add_sub_step hG hH p q (3 * n)

private theorem inv_add_sub_four {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1) =
      2 * G (p + 4 * (n : ℤ)) * H (q - 4 * (n : ℤ)) +
        G (p + 4 * (n : ℤ) - 1) * H (q - 4 * (n : ℤ) - 1) +
        G (p + 4 * (n : ℤ) + 1) * H (q - 4 * (n : ℤ) + 1) := by
  simpa [Nat.cast_mul] using inv_add_sub_step hG hH p q (4 * n)

private theorem inv_add_sub_five {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1) =
      2 * G (p + 5 * (n : ℤ)) * H (q - 5 * (n : ℤ)) +
        G (p + 5 * (n : ℤ) - 1) * H (q - 5 * (n : ℤ) - 1) +
        G (p + 5 * (n : ℤ) + 1) * H (q - 5 * (n : ℤ) + 1) := by
  simpa [Nat.cast_mul] using inv_add_sub_step hG hH p q (5 * n)

private theorem add_nat_succ (p : ℤ) (n : ℕ) :
    p + ((n + 1 : ℕ) : ℤ) = (p + (n : ℤ)) + 1 := by push_cast; ring
private theorem sub_nat_succ (q : ℤ) (n : ℕ) :
    q - ((n + 1 : ℕ) : ℤ) = (q - (n : ℤ)) - 1 := by push_cast; ring
private theorem add_mul_succ (p b : ℤ) (n : ℕ) :
    p + b * ((n + 1 : ℕ) : ℤ) = (p + b * (n : ℤ)) + b := by push_cast; ring
private theorem sub_mul_succ (q d : ℤ) (n : ℕ) :
    q - d * ((n + 1 : ℕ) : ℤ) = (q - d * (n : ℤ)) - d := by push_cast; ring

private theorem zpow_neg_nat_succ {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (n : ℕ) :
    a ^ (-((n + 1 : ℕ) : ℤ)) = a⁻¹ * a ^ (-(n : ℤ)) := by
  rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, zpow_add₀ ha, zpow_neg_one]

private theorem gf_rec {P : ℕ → Prop} (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n :=
  Nat.rec h0 hs n

private def gfBasis {R : Type*} [CommRing R] (a b : R) (k : ℤ) : R :=
  (Int.fib (k - 1) : R) * a + (Int.fib k : R) * b

private theorem gf_pair {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (m r : ℤ) :
    ∃ u v : R × R,
      G = (fun t => gfBasis u.1 u.2 (t - m)) ∧ H = (fun t => gfBasis v.1 v.2 (t - r)) := by
  refine ⟨(G m, G (m + 1)), (H r, H (r + 1)), ?_, ?_⟩
  · funext t; have h := hG.apply_add m (t - m); rw [add_sub_cancel] at h; rw [h, gfBasis]; ring
  · funext t; have h := hH.apply_add r (t - r); rw [add_sub_cancel] at h; rw [h, gfBasis]; ring

private theorem gfBasis_eq {R : Type*} [CommRing R] (a b : R) (k c d : ℤ)
    (hc : Int.fib (k - 1) = c) (hd : Int.fib k = d) :
    gfBasis a b k = (c : R) * a + (d : R) * b := by
  rw [gfBasis, hc, hd]

@[local simp] private theorem gfBasis_sub_sub_self {R : Type*} [CommRing R] (a b : R) (m c : ℤ) :
    gfBasis a b (m - c - m) = gfBasis a b (-c) := by rw [show m - c - m = -c by omega]
@[local simp] private theorem gfBasis_add_add_sub {R : Type*} [CommRing R] (a b : R) (m c d : ℤ) :
    gfBasis a b (m + c + d - m) = gfBasis a b (c + d) := by rw [show m + c + d - m = c + d by omega]
@[local simp] private theorem gfBasis_add_sub_sub {R : Type*} [CommRing R] (a b : R) (m c d : ℤ) :
    gfBasis a b (m + c - d - m) = gfBasis a b (c - d) := by rw [show m + c - d - m = c - d by omega]
@[local simp] private theorem gfBasis_sub_add_sub {R : Type*} [CommRing R] (a b : R) (m c d : ℤ) :
    gfBasis a b (m - c + d - m) = gfBasis a b (d - c) := by rw [show m - c + d - m = d - c by omega]
@[local simp] private theorem gfBasis_sub_sub_sub {R : Type*} [CommRing R] (a b : R) (m c d : ℤ) :
    gfBasis a b (m - c - d - m) = gfBasis a b (-c - d) := by
  rw [show m - c - d - m = -c - d by omega]

@[local simp] private theorem gfBasis_m10 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-10) = 89 * a - 55 * b := by
  simpa [sub_eq_add_neg] using gfBasis_eq a b (-10) 89 (-55) (by decide) (by decide)
@[local simp] private theorem gfBasis_m9 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-9) = -55 * a + 34 * b := by
  simpa using gfBasis_eq a b (-9) (-55) 34 (by decide) (by decide)
@[local simp] private theorem gfBasis_m8 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-8) = 34 * a - 21 * b := by
  simpa [sub_eq_add_neg] using gfBasis_eq a b (-8) 34 (-21) (by decide) (by decide)
@[local simp] private theorem gfBasis_m7 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-7) = -21 * a + 13 * b := by
  simpa using gfBasis_eq a b (-7) (-21) 13 (by decide) (by decide)
@[local simp] private theorem gfBasis_m6 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-6) = 13 * a - 8 * b := by
  simpa [sub_eq_add_neg] using gfBasis_eq a b (-6) 13 (-8) (by decide) (by decide)
@[local simp] private theorem gfBasis_m5 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-5) = -8 * a + 5 * b := by
  simpa using gfBasis_eq a b (-5) (-8) 5 (by decide) (by decide)
@[local simp] private theorem gfBasis_m4 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-4) = 5 * a - 3 * b := by
  simpa [sub_eq_add_neg] using gfBasis_eq a b (-4) 5 (-3) (by decide) (by decide)
@[local simp] private theorem gfBasis_m3 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-3) = -3 * a + 2 * b := by
  simpa using gfBasis_eq a b (-3) (-3) 2 (by decide) (by decide)
@[local simp] private theorem gfBasis_m2 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-2) = 2 * a - b := by
  simpa [sub_eq_add_neg] using gfBasis_eq a b (-2) 2 (-1) (by decide) (by decide)
@[local simp] private theorem gfBasis_m1 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b (-1) = -a + b := by
  simpa using gfBasis_eq a b (-1) (-1) 1 (by decide) (by decide)
@[local simp] private theorem gfBasis_0 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 0 = a := by
  simpa using gfBasis_eq a b 0 1 0 (by decide) (by decide)
@[local simp] private theorem gfBasis_1 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 1 = b := by
  simpa using gfBasis_eq a b 1 0 1 (by decide) (by decide)
@[local simp] private theorem gfBasis_p2 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 2 = a + b := by
  simpa using gfBasis_eq a b 2 1 1 (by decide) (by decide)
@[local simp] private theorem gfBasis_p3 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 3 = a + 2 * b := by
  simpa using gfBasis_eq a b 3 1 2 (by decide) (by decide)
@[local simp] private theorem gfBasis_p4 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 4 = 2 * a + 3 * b := by
  simpa using gfBasis_eq a b 4 2 3 (by decide) (by decide)
@[local simp] private theorem gfBasis_p5 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 5 = 3 * a + 5 * b := by
  simpa using gfBasis_eq a b 5 3 5 (by decide) (by decide)
@[local simp] private theorem gfBasis_p6 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 6 = 5 * a + 8 * b := by
  simpa using gfBasis_eq a b 6 5 8 (by decide) (by decide)
@[local simp] private theorem gfBasis_p7 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 7 = 8 * a + 13 * b := by
  simpa using gfBasis_eq a b 7 8 13 (by decide) (by decide)
@[local simp] private theorem gfBasis_p8 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 8 = 13 * a + 21 * b := by
  simpa using gfBasis_eq a b 8 13 21 (by decide) (by decide)
@[local simp] private theorem gfBasis_p9 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 9 = 21 * a + 34 * b := by
  simpa using gfBasis_eq a b 9 21 34 (by decide) (by decide)
@[local simp] private theorem gfBasis_p10 {R : Type*} [CommRing R] (a b : R) :
    gfBasis a b 10 = 34 * a + 55 * b := by
  simpa using gfBasis_eq a b 10 34 55 (by decide) (by decide)

/-! ### Group 1: Examples with `x = 1`, `b > 0`, and `d > 0` -/

/-- Unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) +
        G (p + (n : ℤ) + 1) * H (q + (n : ℤ)) - G (p - 1) * H q - G p * H (q - 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Linear-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (n : K) * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) +
        G (p + (n : ℤ) + 1) * H (q + (n : ℤ))) -
      1 / 4 * (G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 2) -
        G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 2) -
        G (p + 1) * H (q + 2) + G (p - 1) * H (q - 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Quadratic-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_sq_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 2 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (n : K) ^ 2 * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) +
        G (p + (n : ℤ) + 1) * H (q + (n : ℤ))) -
      1 / 2 * (n : K) * (G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 2) -
        G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 2)) +
      G (p + (n : ℤ)) * H (q + (n : ℤ) - 1) + G (p + (n : ℤ) + 1) * H (q + (n : ℤ)) -
      G p * H (q - 1) - G (p + 1) * H q := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Cubic-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_cube_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 3 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (n : K) ^ 3 * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) +
        G (p + (n : ℤ) + 1) * H (q + (n : ℤ))) -
      3 / 4 * (n : K) ^ 2 * (G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 2) -
        G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 2)) +
      3 * (n : K) * (G (p + (n : ℤ)) * H (q + (n : ℤ) - 1) +
        G (p + (n : ℤ) + 1) * H (q + (n : ℤ))) -
      1 / 8 * (23 * (G (p + (n : ℤ)) * H (q + (n : ℤ)) - G p * H q) +
        11 * (G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) +
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) -
          G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Unweighted `b = 2, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_two_mul_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (G (p + 2 * (n : ℤ) + 1) * H (q + (n : ℤ)) +
        G (p + 2 * (n : ℤ) - 1) * H (q + (n : ℤ) + 1) + G p * H q - G (p - 1) * H (q + 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + n); simp; field_simp; ring

/-- Linear-weighted `b = 2, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_mul_genFib_add_two_mul_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (n : K) * (G (p + 2 * (n : ℤ) + 1) * H (q + (n : ℤ)) +
        G (p + 2 * (n : ℤ) - 1) * H (q + (n : ℤ) + 1)) -
      1 / 4 * (3 * (G (p + 2 * (n : ℤ) - 2) * H (q + (n : ℤ) + 1) - G (p - 2) * H (q + 1)) -
        G (p + 2 * (n : ℤ) - 3) * H (q + (n : ℤ)) + G (p - 3) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + n); simp; field_simp; ring

/-- Quadratic-weighted `b = 2, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_sq_mul_genFib_add_two_mul_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (n : K) ^ 2 * (G (p + 2 * (n : ℤ) + 1) * H (q + (n : ℤ)) +
        G (p + 2 * (n : ℤ) - 1) * H (q + (n : ℤ) + 1)) -
      1 / 2 * (n : K) * (3 * G (p + 2 * (n : ℤ) - 2) * H (q + (n : ℤ) + 1) -
        G (p + 2 * (n : ℤ) - 3) * H (q + (n : ℤ))) +
      1 / 4 * (3 * (G (p + 2 * (n : ℤ) - 3) * H (q + (n : ℤ) + 3) - G (p - 3) * H (q + 3)) -
        G (p + 2 * (n : ℤ) - 4) * H (q + (n : ℤ) + 2) + G (p - 4) * H (q + 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + n); simp; field_simp; ring

/-- Unweighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 5 * (G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) + 1) +
        G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 2) +
        (n : K) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
        6 * G p * H q - G (p + 2) * H (q + 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_two hG hH p q n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp; field_simp; ring

/-- Linear-weighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_mul_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 5 * (n : K) * (G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) + 1) +
        G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 2)) -
      1 / 25 * (2 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) +
        G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ) - 1) +
        G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1) -
        2 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
      1 / 10 * (n : K) * ((n : K) + 1) *
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_two hG hH p q n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp; field_simp; ring

/-- Quadratic-weighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_sq_mul_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 5 * (n : K) ^ 2 * (G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) + 1) +
        G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 2)) -
      1 / 25 * (2 * (n : K) * (2 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) +
          G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ) - 1) +
          G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1)) -
        3 * (G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ)) +
          G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) + 1) - G (p - 1) * H q - G p * H (q + 1))) +
      1 / 30 * (n : K) * ((n : K) + 1) * (2 * (n : K) + 1) *
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, inv_add_add_two hG hH p q n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp; field_simp; ring

/-- Unweighted `b = 3, d = 1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_three_mul_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 3 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * (G (p + 3 * (n : ℤ)) * H (q + (n : ℤ) + 1) +
        G (p + 3 * (n : ℤ) + 3) * H (q + (n : ℤ)) - G p * H (q - 1) - G (p - 3) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q + n); simp; field_simp; ring

/-- Unweighted `b = 3, d = 3` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_three_mul_mul_add_three_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 3 * (k : ℤ)) * H (q + 3 * (k : ℤ)) =
      1 / 4 * (G (p + 3 * (n : ℤ)) * H (q + 3 * (n : ℤ) + 1) +
        G (p + 3 * (n : ℤ) + 2) * H (q + 3 * (n : ℤ)) + G p * H (q - 2) - G (p - 1) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q + 3 * n)
    simp; field_simp; ring

/-- Unweighted `b = 4, d = 4` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_four_mul_mul_add_four_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 4 * (k : ℤ)) * H (q + 4 * (k : ℤ)) =
      1 / 15 * (G (p + 4 * (n : ℤ) + 2) * H (q + 4 * (n : ℤ) + 1) +
        G (p + 4 * (n : ℤ) + 3) * H (q + 4 * (n : ℤ) + 2) +
        3 * (n : K) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
        12 * G p * H q - 5 * G (p + 1) * H (q + 1) + 2 * G (p - 1) * H (q - 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_four hG hH p q n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 4 * n) (q + 4 * n)
    simp; field_simp; ring

/-- Unweighted `b = 5, d = 5` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_five_mul_mul_add_five_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 5 * (k : ℤ)) * H (q + 5 * (k : ℤ)) =
      1 / 22 * (G (p + 5 * (n : ℤ)) * H (q + 5 * (n : ℤ) + 5) +
        G (p + 5 * (n : ℤ) + 5) * H (q + 5 * (n : ℤ)) - G p * H (q - 5) - G (p - 5) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 5 * n) (q + 5 * n)
    simp; field_simp; ring

/-! ### Group 2: Examples with `x = 1`, `b > 0`, and `d < 0` -/

/-- Unweighted `b = 1, d = -1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (G (p + (n : ℤ)) * H (q - (n : ℤ)) - G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1) +
        (n : K) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        4 * G p * H q + G (p + 1) * H (q - 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_one hG hH p q n, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp; field_simp; ring

/-- Linear-weighted `b = 1, d = -1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_mul_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (n : K) * (G (p + (n : ℤ)) * H (q - (n : ℤ)) -
        G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) +
      1 / 25 * (3 * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
        G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) - G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1) -
        3 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
      1 / 10 * (n : K) * ((n : K) + 1) *
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_one hG hH p q n, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp; field_simp; ring

/-- Quadratic-weighted `b = 1, d = -1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_sq_mul_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 2 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (n : K) ^ 2 * (G (p + (n : ℤ)) * H (q - (n : ℤ)) -
        G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) +
      1 / 25 * (2 * (n : K) * (3 * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
          G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) -
          G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1)) +
        G (p + (n : ℤ)) * H (q - (n : ℤ) - 1) - G (p + (n : ℤ) - 1) * H (q - (n : ℤ)) -
        G p * H (q - 1) + G (p - 1) * H q) +
      1 / 30 * (n : K) * ((n : K) + 1) * (2 * (n : K) + 1) *
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, inv_add_sub_one hG hH p q n, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp; field_simp; ring

/-- Cubic-weighted `b = 1, d = -1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_cube_mul_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 3 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (n : K) ^ 3 * (G (p + (n : ℤ)) * H (q - (n : ℤ)) -
        G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) +
      3 / 25 * (n : K) * ((n : K) * (3 * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
          G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) -
          G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1)) +
        G (p + (n : ℤ)) * H (q - (n : ℤ) - 1) - G (p + (n : ℤ) - 1) * H (q - (n : ℤ))) -
      1 / 125 * (3 * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
        G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) - G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1) -
        3 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
      1 / 20 * (n : K) ^ 2 * ((n : K) + 1) ^ 2 *
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_one hG hH p q n, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp; field_simp; ring

/-- Unweighted `b = 2, d = -1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_two_mul_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 2 * (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 2 * (G (p + 2 * (n : ℤ) + 2) * H (q - (n : ℤ)) +
        G (p + 2 * (n : ℤ) + 1) * H (q - (n : ℤ) + 1) -
        G (p - 1) * H q - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - n); simp; field_simp; ring

/-- Unweighted `b = 1, d = -2` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_mul_sub_two_mul {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 2 * (G (p + (n : ℤ)) * H (q - 2 * (n : ℤ)) -
        G (p + (n : ℤ) + 2) * H (q - 2 * (n : ℤ) + 1) + G p * H q + G (p + 2) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - 2 * n); simp; field_simp; ring

/-- Unweighted `b = 2, d = -2` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_two_mul_mul_sub_two_mul {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 5 * (G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ)) -
        G (p + 2 * (n : ℤ) + 2) * H (q - 2 * (n : ℤ) - 1) +
        (n : K) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        6 * G p * H q - G (p + 2) * H (q - 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_two hG hH p q n, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - 2 * n)
    simp; field_simp; ring

/-- Linear-weighted `b = 2, d = -2` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_mul_genFib_add_two_mul_mul_sub_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 5 * (n : K) * (G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ)) -
        G (p + 2 * (n : ℤ) + 2) * H (q - 2 * (n : ℤ) - 1)) -
      1 / 25 * (3 * G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ)) -
        G (p + 2 * (n : ℤ) - 1) * H (q - 2 * (n : ℤ) - 1) -
        G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ) + 1) -
        3 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
      1 / 10 * (n : K) * ((n : K) + 1) *
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_two hG hH p q n, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - 2 * n)
    simp; field_simp; ring

/-- Quadratic-weighted `b = 2, d = -2` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_sq_mul_genFib_add_two_mul_mul_sub_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 5 * (n : K) ^ 2 * (G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ)) -
        G (p + 2 * (n : ℤ) + 2) * H (q - 2 * (n : ℤ) - 1)) -
      1 / 25 * (2 * (n : K) * (3 * G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ)) -
          G (p + 2 * (n : ℤ) - 1) * H (q - 2 * (n : ℤ) - 1) -
          G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ) + 1)) -
        3 * (G (p + 2 * (n : ℤ) - 1) * H (q - 2 * (n : ℤ)) -
          G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ) - 1) - G (p - 1) * H q + G p * H (q - 1))) +
      1 / 30 * (n : K) * ((n : K) + 1) * (2 * (n : K) + 1) *
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, inv_add_sub_two hG hH p q n, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - 2 * n)
    simp; field_simp; ring

/-- Unweighted `b = 3, d = -1` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_three_mul_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 3 * (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 3 * (G (p + 3 * (n : ℤ) + 3) * H (q - (n : ℤ)) +
        G (p + 3 * (n : ℤ)) * H (q - (n : ℤ) - 1) - G (p - 3) * H q - G p * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q - n); simp; field_simp; ring

/-- Unweighted `b = 1, d = -3` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_mul_sub_three_mul {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + (k : ℤ)) * H (q - 3 * (k : ℤ)) =
      -1 / 3 * (G (p + (n : ℤ) + 1) * H (q - 3 * (n : ℤ)) +
        G (p + (n : ℤ)) * H (q - 3 * (n : ℤ) - 3) - G p * H (q + 3) - G (p - 1) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - 3 * n); simp; field_simp; ring

/-- Unweighted `b = 3, d = -3` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_three_mul_mul_sub_three_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 3 * (k : ℤ)) * H (q - 3 * (k : ℤ)) =
      1 / 10 * (G (p + 3 * (n : ℤ) + 2) * H (q - 3 * (n : ℤ)) -
        G (p + 3 * (n : ℤ) + 3) * H (q - 3 * (n : ℤ) - 1) +
        2 * (n : K) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        8 * G p * H q + 3 * G (p + 1) * H (q - 1) - G (p - 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_three hG hH p q n, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q - 3 * n)
    simp; field_simp; ring

/-- Unweighted `b = 4, d = -4` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_four_mul_mul_sub_four_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 4 * (k : ℤ)) * H (q - 4 * (k : ℤ)) =
      1 / 15 * (G (p + 4 * (n : ℤ) + 3) * H (q - 4 * (n : ℤ)) -
        G (p + 4 * (n : ℤ) + 4) * H (q - 4 * (n : ℤ) - 1) +
        3 * (n : K) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        12 * G p * H q + 5 * G (p + 1) * H (q - 1) - 2 * G (p - 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_four hG hH p q n, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 4 * n) (q - 4 * n)
    simp; field_simp; ring

/-- Unweighted `b = 5, d = -5` quadratic generalized Fibonacci sum at `x = 1`. -/
theorem sum_genFib_add_five_mul_mul_sub_five_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + 5 * (k : ℤ)) * H (q - 5 * (k : ℤ)) =
      1 / 25 * (G (p + 5 * (n : ℤ) + 4) * H (q - 5 * (n : ℤ)) -
        G (p + 5 * (n : ℤ) + 5) * H (q - 5 * (n : ℤ) - 1) +
        5 * (n : K) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        20 * G p * H q + 8 * G (p + 1) * H (q - 1) - 3 * G (p - 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_sub_five hG hH p q n, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 5 * n) (q - 5 * n)
    simp; field_simp; ring

/-! ### Group 3: Examples with `x = -1`, `b > 0`, and `d > 0` -/

/-- Alternating unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * ((-1 : K) ^ n * (G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        (n : K) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
        4 * G p * H q - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_one hG hH p q n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating linear-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * (k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * (-1 : K) ^ n * (n : K) *
        (G (p + (n : ℤ)) * H (q + (n : ℤ)) + G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
      1 / 25 * ((-1 : K) ^ n * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) + G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) -
        2 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
      1 / 10 * (n : K) * ((n : K) + 1) *
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_one hG hH p q n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating quadratic-weighted `b = 1, d = 1` sum at `x = -1`. -/
theorem sum_alt_sq_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * (-1 : K) ^ n * (n : K) ^ 2 *
        (G (p + (n : ℤ)) * H (q + (n : ℤ)) + G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
      1 / 25 * ((-1 : K) ^ n * (2 * (n : K) * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
            G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) +
            G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) -
          G (p + (n : ℤ)) * H (q + (n : ℤ) - 1) - G (p + (n : ℤ) + 1) * H (q + (n : ℤ))) +
        G p * H (q - 1) + G (p + 1) * H q) +
      1 / 30 * (n : K) * ((n : K) + 1) * (2 * (n : K) + 1) *
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_one hG hH p q n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating cubic-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_cube_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) ^ 3 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * (-1 : K) ^ n * (n : K) ^ 3 *
        (G (p + (n : ℤ)) * H (q + (n : ℤ)) + G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
      3 / 25 * (-1 : K) ^ n * (n : K) *
        ((n : K) * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
            G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) +
            G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) -
          G (p + (n : ℤ)) * H (q + (n : ℤ) - 1) - G (p + (n : ℤ) + 1) * H (q + (n : ℤ))) -
      1 / 125 * ((-1 : K) ^ n * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) + G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) -
        2 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
      1 / 20 * (n : K) ^ 2 * ((n : K) + 1) ^ 2 *
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_one hG hH p q n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 2, d = 1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_two_mul_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * ((-1 : K) ^ n * (G (p + 2 * (n : ℤ) + 3) * H (q + (n : ℤ)) -
          G (p + 2 * (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        G (p + 1) * H (q - 1) - G (p - 1) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating linear-weighted `b = 2, d = 1` sum at `x = -1`. -/
theorem sum_alt_mul_genFib_add_two_mul_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (-1 : K) ^ n * (n : K) *
        (G (p + 2 * (n : ℤ) + 3) * H (q + (n : ℤ)) -
          G (p + 2 * (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
      1 / 4 * ((-1 : K) ^ n * (3 * G (p + 2 * (n : ℤ) + 2) * H (q + (n : ℤ) - 1) -
          G (p + 2 * (n : ℤ) + 3) * H (q + (n : ℤ))) -
        3 * G (p + 2) * H (q - 1) + G (p + 3) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating quadratic-weighted `b = 2, d = 1` sum at `x = -1`. -/
theorem sum_alt_sq_mul_genFib_add_two_mul_mul_add {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 2 * (-1 : K) ^ n * (n : K) *
        ((n : K) * (G (p + 2 * (n : ℤ) + 3) * H (q + (n : ℤ)) -
            G (p + 2 * (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
          3 * G (p + 2 * (n : ℤ) + 2) * H (q + (n : ℤ) - 1) -
          G (p + 2 * (n : ℤ) + 3) * H (q + (n : ℤ))) -
      1 / 4 * ((-1 : K) ^ n * (3 * G (p + 2 * (n : ℤ) + 3) * H (q + (n : ℤ) - 3) -
          G (p + 2 * (n : ℤ) + 4) * H (q + (n : ℤ) - 2)) -
        3 * G (p + 3) * H (q - 3) + G (p + 4) * H (q - 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 6 * ((-1 : K) ^ n * (G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) + 2) +
          G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ))) + G p * H (q - 2) + G (p - 2) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating linear-weighted `b = 2, d = 2` sum at `x = -1`. -/
theorem sum_alt_mul_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 6 * (-1 : K) ^ n * (n : K) * (G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) + 2) +
        G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ))) +
      1 / 36 * ((-1 : K) ^ n * (7 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) -
          G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ) - 1) -
          G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1)) -
        7 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating quadratic-weighted `b = 2, d = 2` sum at `x = -1`. -/
theorem sum_alt_sq_mul_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 6 * (-1 : K) ^ n * (n : K) ^ 2 * (G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) + 2) +
        G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ))) +
      1 / 18 * (-1 : K) ^ n * (n : K) * (7 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) -
        G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ) - 1) -
        G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1)) -
      1 / 27 * ((-1 : K) ^ n * (G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ) - 1) +
          G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ))) - G p * H (q - 1) - G (p + 1) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 3, d = 1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_three_mul_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 3 * (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 3 * ((-1 : K) ^ n * (G (p + 3 * (n : ℤ) + 3) * H (q + (n : ℤ)) -
          G (p + 3 * (n : ℤ)) * H (q + (n : ℤ) + 1)) + G p * H (q - 1) - G (p - 3) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 3, d = 3` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_three_mul_mul_add_three_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 3 * (k : ℤ)) * H (q + 3 * (k : ℤ)) =
      1 / 10 * (-1 : K) ^ n * (G (p + 3 * (n : ℤ) + 1) * H (q + 3 * (n : ℤ) + 1) +
        G (p + 3 * (n : ℤ) + 2) * H (q + 3 * (n : ℤ) + 2)) +
      1 / 5 * (n : K) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
      1 / 10 * (5 * G p * H q - 3 * G p * H (q - 1) - G (p - 1) * H (q + 3)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_three hG hH p q n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q + 3 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 4, d = 4` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_four_mul_mul_add_four_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 4 * (k : ℤ)) * H (q + 4 * (k : ℤ)) =
      1 / 14 * ((-1 : K) ^ n * (G (p + 4 * (n : ℤ)) * H (q + 4 * (n : ℤ) + 4) +
          G (p + 4 * (n : ℤ) + 4) * H (q + 4 * (n : ℤ))) + G p * H (q - 4) + G (p - 4) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 4 * n) (q + 4 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 5, d = 5` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_five_mul_mul_add_five_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 5 * (k : ℤ)) * H (q + 5 * (k : ℤ)) =
      1 / 25 * (-1 : K) ^ n * (G (p + 5 * (n : ℤ) + 2) * H (q + 5 * (n : ℤ) + 2) +
        G (p + 5 * (n : ℤ) + 3) * H (q + 5 * (n : ℤ) + 3)) +
      1 / 5 * (n : K) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
      1 / 25 * (12 * G p * H q - 8 * G p * H (q - 1) - G (p - 1) * H (q + 5)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, inv_add_add_five hG hH p q n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 5 * n) (q + 5 * n)
    simp [pow_add]; field_simp; ring

/-! ### Group 4: Examples with `x = -1`, `b > 0`, and `d < 0` -/

/-- Alternating unweighted `b = 1, d = -1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 2 * ((-1 : K) ^ n * (G (p + (n : ℤ) + 1) * H (q - (n : ℤ)) -
          G (p + (n : ℤ)) * H (q - (n : ℤ) - 1)) - G (p - 1) * H q + G p * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp [pow_add]; field_simp; ring

/-- Alternating linear-weighted `b = 1, d = -1` sum at `x = -1`. -/
theorem sum_alt_mul_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * (k : K) * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 2 * (-1 : K) ^ n * (n : K) *
        (G (p + (n : ℤ) + 1) * H (q - (n : ℤ)) - G (p + (n : ℤ)) * H (q - (n : ℤ) - 1)) -
      1 / 4 * ((-1 : K) ^ n * (2 * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
          G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) -
          G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1)) -
        2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp [pow_add]; field_simp; ring

/-- Alternating quadratic-weighted `b = 1, d = -1` sum at `x = -1`. -/
theorem sum_alt_sq_mul_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 2 * (-1 : K) ^ n * (n : K) *
        ((n : K) * (G (p + (n : ℤ) + 1) * H (q - (n : ℤ)) -
            G (p + (n : ℤ)) * H (q - (n : ℤ) - 1)) -
          2 * G (p + (n : ℤ)) * H (q - (n : ℤ)) + G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) +
          G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1)) +
      (-1 : K) ^ n * (G (p + (n : ℤ) - 1) * H (q - (n : ℤ)) -
        G (p + (n : ℤ)) * H (q - (n : ℤ) - 1)) -
      G (p - 1) * H q + G p * H (q - 1) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp [pow_add]; field_simp; ring

/-- Alternating cubic-weighted `b = 1, d = -1` sum at `x = -1`. -/
theorem sum_alt_cube_mul_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) ^ 3 * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 2 * (-1 : K) ^ n * (n : K) ^ 3 *
        (G (p + (n : ℤ) + 1) * H (q - (n : ℤ)) - G (p + (n : ℤ)) * H (q - (n : ℤ) - 1)) -
      3 / 4 * (-1 : K) ^ n * (n : K) ^ 2 * (2 * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
        G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) - G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1)) +
      3 * (-1 : K) ^ n * (n : K) *
        (G (p + (n : ℤ) - 1) * H (q - (n : ℤ)) - G (p + (n : ℤ)) * H (q - (n : ℤ) - 1)) -
      1 / 8 * ((-1 : K) ^ n * (34 * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
          11 * G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) -
          11 * G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1)) -
        34 * G p * H q + 11 * G (p - 1) * H (q - 1) + 11 * G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 2, d = -1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_two_mul_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 2 * (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 2 * ((-1 : K) ^ n * (G (p + 2 * (n : ℤ) + 1) * H (q - (n : ℤ)) -
          G (p + 2 * (n : ℤ) - 1) * H (q - (n : ℤ) - 1)) +
        G (p - 2) * H q + G (p - 1) * H (q - 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 1, d = -2` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_mul_sub_two_mul {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 2 * ((-1 : K) ^ n * (G (p + (n : ℤ)) * H (q - 2 * (n : ℤ)) -
          G (p + (n : ℤ) - 2) * H (q - 2 * (n : ℤ) - 1)) + G p * H q + G (p - 2) * H (q - 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - 2 * n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 2, d = -2` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_two_mul_mul_sub_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 6 * ((-1 : K) ^ n * (G (p + 2 * (n : ℤ) + 2) * H (q - 2 * (n : ℤ)) +
          G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ) - 2)) + G p * H (q + 2) + G (p - 2) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating linear-weighted `b = 2, d = -2` sum at `x = -1`. -/
theorem sum_alt_mul_genFib_add_two_mul_mul_sub_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 6 * (-1 : K) ^ n * (n : K) * (G (p + 2 * (n : ℤ) + 2) * H (q - 2 * (n : ℤ)) +
        G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ) - 2)) +
      1 / 36 * ((-1 : K) ^ n * (6 * G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ)) +
          G (p + 2 * (n : ℤ) - 1) * H (q - 2 * (n : ℤ) - 1) +
          G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ) + 1)) -
        6 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating quadratic-weighted `b = 2, d = -2` sum at `x = -1`. -/
theorem sum_alt_sq_mul_genFib_add_two_mul_mul_sub_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (k : K) ^ 2 * G (p + 2 * (k : ℤ)) * H (q - 2 * (k : ℤ)) =
      1 / 6 * (-1 : K) ^ n * (n : K) ^ 2 * (G (p + 2 * (n : ℤ) + 2) * H (q - 2 * (n : ℤ)) +
        G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ) - 2)) +
      1 / 18 * (-1 : K) ^ n * (n : K) * (6 * G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ)) +
        G (p + 2 * (n : ℤ) - 1) * H (q - 2 * (n : ℤ) - 1) +
        G (p + 2 * (n : ℤ) + 1) * H (q - 2 * (n : ℤ) + 1)) -
      1 / 27 * ((-1 : K) ^ n * (G (p + 2 * (n : ℤ) - 1) * H (q - 2 * (n : ℤ)) -
          G (p + 2 * (n : ℤ)) * H (q - 2 * (n : ℤ) - 1)) - G (p - 1) * H q + G p * H (q - 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q - 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 3, d = -1` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_three_mul_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 3 * (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * ((-1 : K) ^ n * (G (p + 3 * (n : ℤ) + 3) * H (q - (n : ℤ)) -
          G (p + 3 * (n : ℤ)) * H (q - (n : ℤ) - 1)) + G p * H (q + 1) - G (p - 3) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q - n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 1, d = -3` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_mul_sub_three_mul {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + (k : ℤ)) * H (q - 3 * (k : ℤ)) =
      1 / 5 * ((-1 : K) ^ n * (G (p + (n : ℤ) + 1) * H (q - 3 * (n : ℤ)) -
          G (p + (n : ℤ)) * H (q - 3 * (n : ℤ) - 3)) + G p * H (q + 3) - G (p - 1) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - 3 * n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 3, d = -3` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_three_mul_mul_sub_three_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 3 * (k : ℤ)) * H (q - 3 * (k : ℤ)) =
      1 / 4 * ((-1 : K) ^ n * (G (p + 3 * (n : ℤ) + 1) * H (q - 3 * (n : ℤ)) +
          G (p + 3 * (n : ℤ)) * H (q - 3 * (n : ℤ) - 2)) + G p * H (q + 1) + G (p - 2) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 3 * n) (q - 3 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 4, d = -4` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_four_mul_mul_sub_four_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 4 * (k : ℤ)) * H (q - 4 * (k : ℤ)) =
      1 / 14 * ((-1 : K) ^ n * (G (p + 4 * (n : ℤ) + 4) * H (q - 4 * (n : ℤ)) +
          G (p + 4 * (n : ℤ)) * H (q - 4 * (n : ℤ) - 4)) + G p * H (q + 4) + G (p - 4) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 4 * n) (q - 4 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 5, d = -5` quadratic generalized Fibonacci sum at `x = -1`. -/
theorem sum_alt_genFib_add_five_mul_mul_sub_five_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + 5 * (k : ℤ)) * H (q - 5 * (k : ℤ)) =
      1 / 22 * ((-1 : K) ^ n * (G (p + 5 * (n : ℤ) + 5) * H (q - 5 * (n : ℤ)) -
          G (p + 5 * (n : ℤ)) * H (q - 5 * (n : ℤ) - 5)) + G p * H (q + 5) - G (p - 5) * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, sub_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 5 * n) (q - 5 * n)
    simp [pow_add]; field_simp; ring

/-! ### Exponentially Weighted Examples (`x ∈ {2, 3, 1/2, 1/3, -2, -3, -1/2, -1/3}`) -/

/-- Unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 2`. -/
theorem sum_two_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 3 * ((2 : K) ^ (n + 1) * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) +
          G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 2)) -
        G (p - 1) * H q - G (p - 2) * H (q - 3)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Linear-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 2`. -/
theorem sum_two_pow_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 : K) ^ k * (k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 3 * (2 : K) ^ (n + 1) * (n : K) * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) +
        G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 2)) +
      2 / 9 * ((2 : K) ^ n * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
          6 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) -
          7 * G (p + (n : ℤ) - 2) * H (q + (n : ℤ) - 2)) -
        2 * G p * H q + 6 * G (p - 1) * H (q - 1) + 7 * G (p - 2) * H (q - 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Quadratic-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 2`. -/
theorem sum_two_pow_sq_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (2 : K) ^ k * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 3 * (2 : K) ^ (n + 1) * (n : K) ^ 2 * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) +
        G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 2)) +
      1 / 9 * (2 : K) ^ (n + 2) * (n : K) * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
        6 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) -
        7 * G (p + (n : ℤ) - 2) * H (q + (n : ℤ) - 2)) +
      2 / 27 * ((2 : K) ^ n * (70 * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
          102 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) -
          173 * G (p + (n : ℤ) - 2) * H (q + (n : ℤ) - 2)) -
        70 * G p * H q + 102 * G (p - 1) * H (q - 1) + 173 * G (p - 2) * H (q - 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Unweighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = 2`. -/
theorem sum_two_pow_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 : K) ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 3 * ((2 : K) ^ (n + 1) * (2 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) -
          G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ) - 1)) +
        2 * G (p - 1) * H (q - 1) - G p * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp [pow_add]; field_simp; ring

/-- Unweighted `b = 1, d = -1` quadratic generalized Fibonacci sum at `x = 2`. -/
theorem sum_two_pow_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 : K) ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 11 * ((2 : K) ^ (n + 1) * (6 * G (p + (n : ℤ)) * H (q - (n : ℤ)) +
          2 * G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 1) +
          G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 2)) -
        G p * H q - 4 * G (p - 1) * H (q - 1) - 2 * G (p + 1) * H (q + 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp [pow_add]; field_simp; ring

/-- Unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 3`. -/
theorem sum_three_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (3 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 4 * ((3 : K) ^ (n + 1) * (G (p + (n : ℤ)) * H (q + (n : ℤ) + 1) -
          G (p + (n : ℤ) - 2) * H (q + (n : ℤ) - 3)) -
        G (p - 1) * H q + G (p - 3) * H (q - 4)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1/2`. -/
theorem sum_inv_two_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 : K) ^ (-(k : ℤ)) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 3 * ((2 : K) ^ (-(n : ℤ)) * (2 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2) -
          G (p + (n : ℤ)) * H (q + (n : ℤ))) -
        2 * (2 * G (p + 1) * H (q + 1) - G (p - 1) * H (q - 1))) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (2 : K) ≠ 0) n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Linear-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1/2`. -/
theorem sum_inv_two_pow_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (2 : K) ^ (-(k : ℤ)) * (k : K) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 3 * (2 : K) ^ (-(n : ℤ)) * (n : K) *
        (2 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2) - G (p + (n : ℤ)) * H (q + (n : ℤ))) +
      2 / 9 * ((2 : K) ^ (-(n : ℤ)) * (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
          6 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) -
          7 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2)) -
        2 * G p * H q + 6 * G (p + 1) * H (q + 1) + 7 * G (p + 2) * H (q + 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (2 : K) ≠ 0) n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Quadratic-weighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1/2`. -/
theorem sum_inv_two_pow_sq_mul_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (2 : K) ^ (-(k : ℤ)) * (k : K) ^ 2 * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 3 * (2 : K) ^ (-(n : ℤ)) * (n : K) ^ 2 *
        (2 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2) - G (p + (n : ℤ)) * H (q + (n : ℤ))) +
      4 / 9 * (2 : K) ^ (-(n : ℤ)) * (n : K) *
        (2 * G (p + (n : ℤ)) * H (q + (n : ℤ)) - 6 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) -
          7 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2)) -
      2 / 27 * ((2 : K) ^ (-(n : ℤ)) * (70 * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
          102 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) -
          173 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2)) -
        70 * G p * H q + 102 * G (p + 1) * H (q + 1) + 173 * G (p + 2) * H (q + 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (2 : K) ≠ 0) n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Unweighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = 1/2`. -/
theorem sum_inv_two_pow_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (2 : K) ^ (-(k : ℤ)) * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 3 * ((2 : K) ^ (-(n : ℤ)) * (2 * G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1) -
          G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ))) +
        4 * G p * H q - 2 * G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (2 : K) ≠ 0) n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp; field_simp; ring

/-- Unweighted `b = 1, d = -1` quadratic generalized Fibonacci sum at `x = 1/2`. -/
theorem sum_inv_two_pow_genFib_add_mul_sub {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 : K) ^ (-(k : ℤ)) * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      -1 / 11 * ((2 : K) ^ (-(n : ℤ)) * (G (p + (n : ℤ)) * H (q - (n : ℤ)) +
          4 * G (p + (n : ℤ) + 1) * H (q - (n : ℤ) + 1) -
          2 * G (p + (n : ℤ) - 1) * H (q - (n : ℤ) - 2)) -
        12 * G p * H q - 4 * G (p + 1) * H (q + 1) + 2 * G (p - 1) * H (q - 2)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (2 : K) ≠ 0) n, add_nat_succ, sub_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q - n); simp; field_simp; ring

/-- Unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = 1/3`. -/
theorem sum_inv_three_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (3 : K) ^ (-(k : ℤ)) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 4 * ((3 : K) ^ (-(n : ℤ)) * (G (p + (n : ℤ) + 1) * H (q + (n : ℤ)) -
          G (p + (n : ℤ) + 3) * H (q + (n : ℤ) + 4)) -
        3 * (G p * H (q - 1) - G (p + 2) * H (q + 3))) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (3 : K) ≠ 0) n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp; field_simp; ring

/-- Alternating unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = -2`. -/
theorem sum_alt_two_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * (2 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 11 * ((-1 : K) ^ n * (2 : K) ^ (n + 1) * (8 * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
          2 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) -
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        8 * G (p - 1) * H (q - 1) - 2 * G (p - 2) * H (q - 2) - G p * H q) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = -2`. -/
theorem sum_alt_two_pow_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (2 : K) ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 57 * ((-1 : K) ^ n * (2 : K) ^ (n + 1) *
          (18 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) -
            5 * G (p + 2 * (n : ℤ) - 1) * H (q + 2 * (n : ℤ) - 1) +
            4 * G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1)) +
        21 * G p * H q + 10 * G (p - 1) * H (q - 1) - 8 * G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = -3`. -/
theorem sum_alt_three_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * (3 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 76 * ((-1 : K) ^ n * (3 : K) ^ (n + 1) * (18 * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
          14 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) +
          6 * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2)) +
        18 * G (p - 1) * H (q - 1) - 14 * G p * H q + 6 * G (p + 1) * H (q + 1)) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = -1/2`. -/
theorem sum_alt_inv_two_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (2 : K) ^ (-(k : ℤ)) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 11 * ((-1 : K) ^ n * (2 : K) ^ (-(n : ℤ)) *
          (4 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) +
            2 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) -
            5 * G (p + (n : ℤ)) * H (q + (n : ℤ))) +
        2 * (4 * G p * H q + 2 * G (p - 2) * H (q - 2) - 5 * G (p - 1) * H (q - 1))) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (2 : K) ≠ 0) n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 2, d = 2` quadratic generalized Fibonacci sum at `x = -1/2`. -/
theorem sum_alt_inv_two_pow_genFib_add_two_mul_mul_add_two_mul {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (2 : K) ^ (-(k : ℤ)) * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) =
      1 / 57 * ((-1 : K) ^ n * (2 : K) ^ (-(n : ℤ)) *
          (5 * G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) +
            8 * G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ) + 2) -
            6 * G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1)) +
        2 * (5 * G (p - 2) * H (q - 2) + 8 * G p * H q - 6 * G (p - 1) * H (q - 1))) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (2 : K) ≠ 0) n, add_mul_succ, add_mul_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + 2 * n) (q + 2 * n)
    simp [pow_add]; field_simp; ring

/-- Alternating unweighted `b = 1, d = 1` quadratic generalized Fibonacci sum at `x = -1/3`. -/
theorem sum_alt_inv_three_pow_genFib_add_mul_add {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (3 : K) ^ (-(k : ℤ)) * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 38 * ((-1 : K) ^ n * (3 : K) ^ (-(n : ℤ)) *
          (9 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) +
            3 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) -
            7 * G (p + (n : ℤ)) * H (q + (n : ℤ))) +
        3 * (9 * G p * H q + 3 * G (p - 2) * H (q - 2) - 7 * G (p - 1) * H (q - 1))) := by
  revert n; refine gf_rec ?_ (fun n ih ↦ ?_)
  · obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH p q; simp; field_simp; ring
  · rw [Finset.sum_range_succ, ih,
      zpow_neg_nat_succ (by norm_num : (3 : K) ≠ 0) n, add_nat_succ, add_nat_succ]
    obtain ⟨_, _, rfl, rfl⟩ := gf_pair hG hH (p + n) (q + n); simp [pow_add]; field_simp; ring

/-! ### Non-vacuity specialization on `Int.fib` and `Int.lucas` over `ℚ` -/

/-- Unconditional rational specialization of the cubic-weighted `b = 1, d = -1` identity to
`Int.fib` and `Int.lucas` over `ℚ`. -/
theorem sum_cube_mul_fib_add_mul_lucas_sub (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ 3 * (Int.fib (p + (k : ℤ)) : ℚ) *
        (Int.lucas (q - (k : ℤ)) : ℚ) =
      1 / 5 * (n : ℚ) ^ 3 * ((Int.fib (p + (n : ℤ)) : ℚ) * (Int.lucas (q - (n : ℤ)) : ℚ) -
        (Int.fib (p + (n : ℤ) + 1) : ℚ) * (Int.lucas (q - (n : ℤ) - 1) : ℚ)) +
      3 / 25 * (n : ℚ) * ((n : ℚ) * (3 * (Int.fib (p + (n : ℤ)) : ℚ) *
            (Int.lucas (q - (n : ℤ)) : ℚ) -
          (Int.fib (p + (n : ℤ) - 1) : ℚ) * (Int.lucas (q - (n : ℤ) - 1) : ℚ) -
          (Int.fib (p + (n : ℤ) + 1) : ℚ) * (Int.lucas (q - (n : ℤ) + 1) : ℚ)) +
        (Int.fib (p + (n : ℤ)) : ℚ) * (Int.lucas (q - (n : ℤ) - 1) : ℚ) -
        (Int.fib (p + (n : ℤ) - 1) : ℚ) * (Int.lucas (q - (n : ℤ)) : ℚ)) -
      1 / 125 * (3 * (Int.fib (p + (n : ℤ)) : ℚ) * (Int.lucas (q - (n : ℤ)) : ℚ) -
        (Int.fib (p + (n : ℤ) - 1) : ℚ) * (Int.lucas (q - (n : ℤ) - 1) : ℚ) -
        (Int.fib (p + (n : ℤ) + 1) : ℚ) * (Int.lucas (q - (n : ℤ) + 1) : ℚ) -
        3 * (Int.fib p : ℚ) * (Int.lucas q : ℚ) +
        (Int.fib (p - 1) : ℚ) * (Int.lucas (q - 1) : ℚ) +
        (Int.fib (p + 1) : ℚ) * (Int.lucas (q + 1) : ℚ)) +
      1 / 20 * (n : ℚ) ^ 2 * ((n : ℚ) + 1) ^ 2 *
        (2 * (Int.fib p : ℚ) * (Int.lucas q : ℚ) +
          (Int.fib (p - 1) : ℚ) * (Int.lucas (q - 1) : ℚ) +
          (Int.fib (p + 1) : ℚ) * (Int.lucas (q + 1) : ℚ)) :=
  sum_cube_mul_genFib_add_mul_sub (isGenFib_int_fib (R := ℚ)) (isGenFib_int_lucas (R := ℚ)) p q n

/-- Concrete numerical benchmark verifying `sum_cube_mul_fib_add_mul_lucas_sub` at
`p = 1, q = 2, n = 3`. -/
theorem sum_cube_mul_fib_add_mul_lucas_sub_eval :
    ∑ k ∈ Finset.range 4,
        (k : ℚ) ^ 3 * (Int.fib (1 + (k : ℤ)) : ℚ) * (Int.lucas (2 - (k : ℤ)) : ℚ) = -48 := by
  have hf : Int.fib (-2) = -1 ∧ Int.fib (-1) = 1 ∧ Int.fib 0 = 0 ∧ Int.fib 1 = 1 ∧
      Int.fib 2 = 1 ∧ Int.fib 3 = 2 ∧ Int.fib 4 = 3 ∧ Int.fib 5 = 5 := by decide
  rw [show (4 : ℕ) = 3 + 1 by rfl, sum_cube_mul_fib_add_mul_lucas_sub 1 2 3]
  simp only [Int.lucas_eq_two_mul_fib_add_one_sub_fib, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  norm_num [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2]

end Papers.arxiv_2106_11838
