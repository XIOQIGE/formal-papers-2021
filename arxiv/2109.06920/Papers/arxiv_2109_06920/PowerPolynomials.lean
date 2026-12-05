module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Biquaternion Power Map, Bivariate Power Polynomials, and Chebyshev Formulas

Section 4 (`\label{secpower}`, lines 629--678) of A. Altavilla and S. Mongodi, *Slice regular
functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`): complex quadratic forms
`vecSq` ($\underline{z}^2$) and `quadNormSq` ($N(z)^2$) on `Fin 4 → ℂ`, bivariate power
polynomials `p0Poly` ($p_0^k$) and `p1Poly` ($p_1^{k-1}$), general algebra expansion, Pell identity,
homogeneity and special-locus evaluations, the biquaternion power map `biquatPow` and coordinate map
`sigmaMap` ($\sigma_k$), and Chebyshev polynomial representations `p0Poly_eq_pow_mul_chebyshev_T`
and `p1Poly_eq_pow_mul_chebyshev_U`.

## Main declarations

* `Papers.«arxiv-2109.06920».vecSq`, `Papers.«arxiv-2109.06920».quadNormSq`: complex quadratic
  vector norm $\underline{z}^2 = z_1^2 + z_2^2 + z_3^2$ and norm square
  $N(z)^2 = z_0^2 + z_1^2 + z_2^2 + z_3^2$ on `Fin 4 → ℂ`.
* `Papers.«arxiv-2109.06920».p0Poly`, `Papers.«arxiv-2109.06920».p1Poly`: bivariate polynomials
  $p_0^k(x, s)$ and $p_1^{k-1}(x, s)$ over any commutative ring `R`, with
  `add_pow_eq_p0Poly_add_p1Poly_mul`, `p0Poly_sq_add_mul_p1Poly_sq`, homogeneity, and Chebyshev
  identities `p0Poly_eq_pow_mul_chebyshev_T`, `p1Poly_eq_pow_mul_chebyshev_U`.
* `Papers.«arxiv-2109.06920».biquatPow`, `Papers.«arxiv-2109.06920».sigmaMap`,
  `Papers.«arxiv-2109.06920».coords_pow_eq_sigmaMap`,
  `Papers.«arxiv-2109.06920».quadNormSq_sigmaMap`, `Papers.«arxiv-2109.06920».sigmaMap_smul`,
  `Papers.«arxiv-2109.06920».sigmaMap_star`: coordinate power map $\sigma_k$ and its algebraic
  properties.

## Source correspondence

`main.tex` (Section 4, `\label{secpower}`, lines 629--678).
Source discrepancies: None.
-/

@[expose] public section

open scoped Polynomial Quaternion

namespace Papers.arxiv_2109_06920

/-! ### 1. Quadratic forms and bivariate power polynomials `p0Poly`, `p1Poly` -/

section BivariatePolynomials

/-- The complexified vector norm square $\underline{z}^2 = z_1^2 + z_2^2 + z_3^2$. -/
def vecSq (z : Fin 4 → ℂ) : ℂ :=
  z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2

/-- Definitional unfolding of `vecSq`. -/
theorem vecSq_def (z : Fin 4 → ℂ) : vecSq z = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 :=
  rfl

@[simp, grind =]
theorem vecSq_smul (c : ℂ) (z : Fin 4 → ℂ) : vecSq (c • z) = c ^ 2 * vecSq z := by
  simp only [vecSq_def, Pi.smul_apply, smul_eq_mul]
  ring

@[simp, grind =]
theorem vecSq_star (z : Fin 4 → ℂ) : vecSq (star z) = star (vecSq z) := by
  simp only [vecSq_def, Pi.star_apply, star_pow, star_add]

/-- The biquaternion quadratic norm square $N(z)^2 = z_0^2 + z_1^2 + z_2^2 + z_3^2$. -/
def quadNormSq (z : Fin 4 → ℂ) : ℂ :=
  z 0 ^ 2 + vecSq z

/-- Definitional unfolding of `quadNormSq`. -/
theorem quadNormSq_def (z : Fin 4 → ℂ) : quadNormSq z = z 0 ^ 2 + vecSq z :=
  rfl

@[simp, grind =]
theorem quadNormSq_smul (c : ℂ) (z : Fin 4 → ℂ) : quadNormSq (c • z) = c ^ 2 * quadNormSq z := by
  simp only [quadNormSq_def, vecSq_smul, Pi.smul_apply, smul_eq_mul]
  ring

@[simp, grind =]
theorem quadNormSq_star (z : Fin 4 → ℂ) : quadNormSq (star z) = star (quadNormSq z) := by
  simp only [quadNormSq_def, vecSq_star, Pi.star_apply, star_pow, star_add]

section CommRing

variable {R : Type*} [CommRing R]

mutual
/-- The scalar bivariate power polynomial $p_0^k(x, s)$ satisfying
$(x + I y)^k = p_0^k(x, y^2) + I y \, p_1^{k-1}(x, y^2)$ when $I^2 = -1$. -/
def p0Poly : ℕ → R → R → R
  | 0, _, _ => 1
  | k + 1, x, s => x * p0Poly k x s - s * p1Poly k x s

/-- The vector bivariate power polynomial $p_1^{k-1}(x, s)$ (with value `0` at `k = 0`)
satisfying $(x + I y)^k = p_0^k(x, y^2) + I y \, p_1^{k-1}(x, y^2)$ when $I^2 = -1$. -/
def p1Poly : ℕ → R → R → R
  | 0, _, _ => 0
  | k + 1, x, s => p0Poly k x s + x * p1Poly k x s
end

@[simp, grind =]
theorem p0Poly_zero (x s : R) : p0Poly 0 x s = 1 :=
  rfl

@[simp, grind =]
theorem p1Poly_zero (x s : R) : p1Poly 0 x s = 0 :=
  rfl

@[simp, grind =]
theorem p0Poly_succ (k : ℕ) (x s : R) :
    p0Poly (k + 1) x s = x * p0Poly k x s - s * p1Poly k x s :=
  rfl

@[simp, grind =]
theorem p1Poly_succ (k : ℕ) (x s : R) :
    p1Poly (k + 1) x s = p0Poly k x s + x * p1Poly k x s :=
  rfl

/-- Evaluation of `p0Poly 1`: $p_0^1(x, s) = x$. -/
@[grind =]
theorem p0Poly_one (x s : R) : p0Poly 1 x s = x := by
  simp [p0Poly_succ]

/-- Evaluation of `p1Poly 1`: $p_1^0(x, s) = 1$. -/
@[grind =]
theorem p1Poly_one (x s : R) : p1Poly 1 x s = 1 := by
  simp [p1Poly_succ]

/-- Evaluation of `p0Poly 2`: $p_0^2(x, s) = x^2 - s$. -/
@[grind =]
theorem p0Poly_two (x s : R) : p0Poly 2 x s = x ^ 2 - s := by
  simp [p0Poly_succ, sq]

/-- Evaluation of `p1Poly 2`: $p_1^1(x, s) = 2 x$. -/
@[grind =]
theorem p1Poly_two (x s : R) : p1Poly 2 x s = 2 * x := by
  simp [p1Poly_succ]
  ring

/-- Evaluation of `p0Poly 3`: $p_0^3(x, s) = x^3 - 3 x s$. -/
@[grind =]
theorem p0Poly_three (x s : R) : p0Poly 3 x s = x ^ 3 - 3 * x * s := by
  simp [p0Poly_succ]
  ring

/-- Evaluation of `p1Poly 3`: $p_1^2(x, s) = 3 x^2 - s$. -/
@[grind =]
theorem p1Poly_three (x s : R) : p1Poly 3 x s = 3 * x ^ 2 - s := by
  simp [p1Poly_succ]
  ring

private lemma map_p01Poly {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (x s : R) :
    f (p0Poly k x s) = p0Poly k (f x) (f s) ∧
      f (p1Poly k x s) = p1Poly k (f x) (f s) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih.1, ih.2]

/-- Ring homomorphisms commute with `p0Poly`. -/
@[simp, grind =]
theorem map_p0Poly {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (x s : R) :
    f (p0Poly k x s) = p0Poly k (f x) (f s) :=
  (map_p01Poly f k x s).1

/-- Ring homomorphisms commute with `p1Poly`. -/
@[simp, grind =]
theorem map_p1Poly {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (x s : R) :
    f (p1Poly k x s) = p1Poly k (f x) (f s) :=
  (map_p01Poly f k x s).2

/-- General algebra power formula: if `v : A` satisfies `v ^ 2 = -algebraMap R A s`, then
`(algebraMap R A x + v) ^ k = algebraMap R A (p0Poly k x s) + algebraMap R A (p1Poly k x s) * v`.
-/
theorem add_pow_eq_p0Poly_add_p1Poly_mul {A : Type*} [Ring A] [Algebra R A]
    {x s : R} {v : A} (hv : v ^ 2 = -algebraMap R A s) (k : ℕ) :
    (algebraMap R A x + v) ^ k =
      algebraMap R A (p0Poly k x s) + algebraMap R A (p1Poly k x s) * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, p0Poly_succ, p1Poly_succ]
    simp only [map_sub, map_add, map_mul]
    have h0x : algebraMap R A (p0Poly k x s) * algebraMap R A x =
        algebraMap R A x * algebraMap R A (p0Poly k x s) := by
      rw [← map_mul, mul_comm, map_mul]
    have h1v : algebraMap R A (p1Poly k x s) * v * algebraMap R A x =
        algebraMap R A x * algebraMap R A (p1Poly k x s) * v := by
      rw [mul_assoc, (Algebra.commutes x v).symm, ← mul_assoc, ← map_mul, mul_comm _ x, map_mul]
    have h1s : algebraMap R A (p1Poly k x s) * v * v =
        -(algebraMap R A s * algebraMap R A (p1Poly k x s)) := by
      rw [mul_assoc, ← sq, hv, mul_neg, ← map_mul, mul_comm _ s, map_mul]
    calc
      (algebraMap R A (p0Poly k x s) + algebraMap R A (p1Poly k x s) * v) *
          (algebraMap R A x + v)
        = algebraMap R A (p0Poly k x s) * algebraMap R A x +
            algebraMap R A (p0Poly k x s) * v +
            algebraMap R A (p1Poly k x s) * v * algebraMap R A x +
            algebraMap R A (p1Poly k x s) * v * v := by
          simp only [mul_add, add_mul, mul_assoc]
          abel
      _ = algebraMap R A x * algebraMap R A (p0Poly k x s) -
            algebraMap R A s * algebraMap R A (p1Poly k x s) +
            (algebraMap R A (p0Poly k x s) + algebraMap R A x * algebraMap R A (p1Poly k x s)) *
              v := by
          rw [h0x, h1v, h1s]
          simp only [add_mul, sub_eq_add_neg]
          abel

/-- Quadratic identity $(p_0^k(x, s))^2 + s (p_1^{k-1}(x, s))^2 = (x^2 + s)^k$. -/
theorem p0Poly_sq_add_mul_p1Poly_sq (k : ℕ) (x s : R) :
    p0Poly k x s ^ 2 + s * p1Poly k x s ^ 2 = (x ^ 2 + s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [p0Poly_succ, p1Poly_succ, pow_succ _ k]
    calc
      (x * p0Poly k x s - s * p1Poly k x s) ^ 2 + s * (p0Poly k x s + x * p1Poly k x s) ^ 2
        = (p0Poly k x s ^ 2 + s * p1Poly k x s ^ 2) * (x ^ 2 + s) := by ring
      _ = (x ^ 2 + s) ^ k * (x ^ 2 + s) := by rw [ih]

private lemma p01Poly_mul_sq_aux (k : ℕ) (c x s : R) :
    p0Poly k (c * x) (c ^ 2 * s) = c ^ k * p0Poly k x s ∧
      (1 ≤ k → p1Poly k (c * x) (c ^ 2 * s) = c ^ (k - 1) * p1Poly k x s) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      obtain ⟨ih0, ih1⟩ := ih
      have hih1 := ih1 hn1
      have hc1 : c * c ^ (n - 1) = c ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      have hc2 : c ^ 2 * c ^ (n - 1) = c ^ (n + 1) := by
        rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
      constructor
      · rw [p0Poly_succ, p0Poly_succ, ih0, hih1]
        calc
          c * x * (c ^ n * p0Poly n x s) - c ^ 2 * s * (c ^ (n - 1) * p1Poly n x s)
            = (c * c ^ n) * (x * p0Poly n x s) -
                (c ^ 2 * c ^ (n - 1)) * (s * p1Poly n x s) := by ring
          _ = c ^ (n + 1) * (x * p0Poly n x s - s * p1Poly n x s) := by
            rw [← pow_succ', hc2]; ring
      · intro _
        rw [p1Poly_succ, p1Poly_succ, ih0, hih1, Nat.add_sub_cancel]
        calc
          c ^ n * p0Poly n x s + c * x * (c ^ (n - 1) * p1Poly n x s)
            = c ^ n * p0Poly n x s + (c * c ^ (n - 1)) * (x * p1Poly n x s) := by ring
          _ = c ^ n * (p0Poly n x s + x * p1Poly n x s) := by rw [hc1]; ring

/-- Homogeneity of `p0Poly`: $p_0^k(c x, c^2 s) = c^k p_0^k(x, s)$. -/
theorem p0Poly_mul_sq (k : ℕ) (c x s : R) :
    p0Poly k (c * x) (c ^ 2 * s) = c ^ k * p0Poly k x s :=
  (p01Poly_mul_sq_aux k c x s).1

/-- Homogeneity of `p1Poly`: for `1 ≤ k`, $p_1^{k-1}(c x, c^2 s) = c^{k-1} p_1^{k-1}(x, s)$. -/
theorem p1Poly_mul_sq {k : ℕ} (hk : 1 ≤ k) (c x s : R) :
    p1Poly k (c * x) (c ^ 2 * s) = c ^ (k - 1) * p1Poly k x s :=
  (p01Poly_mul_sq_aux k c x s).2 hk

/-- Specialization of `p0Poly` to $s = 0$: $p_0^k(x, 0) = x^k$. -/
@[simp]
theorem p0Poly_zero_right (k : ℕ) (x : R) : p0Poly k x 0 = x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, pow_succ']

/-- Specialization of `p1Poly` to $s = 0$: for `1 ≤ k`, $p_1^{k-1}(x, 0) = k x^{k-1}$. -/
@[simp]
theorem p1Poly_zero_right {k : ℕ} (hk : 1 ≤ k) (x : R) :
    p1Poly k x 0 = (k : R) * x ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      rw [p1Poly_succ, p0Poly_zero_right, ih hn1, Nat.add_sub_cancel]
      have hpow : x * ((n : R) * x ^ (n - 1)) = (n : R) * x ^ n := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn1]
      rw [hpow, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem p01Poly_zero_left_aux (k : ℕ) (s : R) :
    (Even k → p0Poly k 0 s = (-s) ^ (k / 2) ∧ p1Poly k 0 s = 0) ∧
      (Odd k → p0Poly k 0 s = 0 ∧ p1Poly k 0 s = (-s) ^ (k / 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro hk
      have hk_odd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hk)
      obtain ⟨h0, h1⟩ := ih.2 hk_odd
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by
        rcases hk_odd with ⟨m, rfl⟩
        omega
      refine ⟨?_, ?_⟩
      · rw [p0Poly_succ, h1, zero_mul, zero_sub, neg_mul_eq_neg_mul, ← pow_succ', hdiv]
      · rw [p1Poly_succ, h0, h1, zero_mul, add_zero]
    · intro hk
      have hk_even : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hk)
      obtain ⟨h0, h1⟩ := ih.1 hk_even
      have hdiv : (k + 1) / 2 = k / 2 := by
        rcases hk_even with ⟨m, rfl⟩
        omega
      refine ⟨?_, ?_⟩
      · rw [p0Poly_succ, h1, mul_zero, zero_mul, sub_zero]
      · rw [p1Poly_succ, h0, h1, mul_zero, add_zero, hdiv]

/-- Value of `p0Poly` at $x = 0$ for odd $k$: $p_0^k(0, s) = 0$. -/
theorem p0Poly_zero_left_odd {k : ℕ} (hk : Odd k) (s : R) : p0Poly k 0 s = 0 :=
  ((p01Poly_zero_left_aux k s).2 hk).1

/-- Value of `p1Poly` at $x = 0$ for odd $k$: $p_1^{k-1}(0, s) = (-s)^{k/2}$. -/
theorem p1Poly_zero_left_odd {k : ℕ} (hk : Odd k) (s : R) :
    p1Poly k 0 s = (-s) ^ (k / 2) :=
  ((p01Poly_zero_left_aux k s).2 hk).2

/-- Value of `p0Poly` at $x = 0$ for even $k$: $p_0^k(0, s) = (-s)^{k/2}$. -/
theorem p0Poly_zero_left_even {k : ℕ} (hk : Even k) (s : R) :
    p0Poly k 0 s = (-s) ^ (k / 2) :=
  ((p01Poly_zero_left_aux k s).1 hk).1

/-- Value of `p1Poly` at $x = 0$ for even $k$: $p_1^{k-1}(0, s) = 0$. -/
theorem p1Poly_zero_left_even {k : ℕ} (hk : Even k) (s : R) : p1Poly k 0 s = 0 :=
  ((p01Poly_zero_left_aux k s).1 hk).2

private theorem p01Poly_neg_sq_aux {k : ℕ} (hk : 1 ≤ k) (x : R) :
    p0Poly k x (-x ^ 2) = 2 ^ (k - 1) * x ^ k ∧
      p1Poly k x (-x ^ 2) = 2 ^ (k - 1) * x ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨ih0, ih1⟩ := ih (Nat.pos_of_ne_zero hn)
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      rw [Nat.add_sub_cancel]
      refine ⟨?_, ?_⟩
      · rw [p0Poly_succ, ih0, ih1, sub_eq_add_neg, neg_mul, neg_neg]
        have h1 : x * (2 ^ (n - 1) * x ^ n) = 2 ^ (n - 1) * x ^ (n + 1) := by
          rw [mul_left_comm, ← pow_succ']
        have h2 : x ^ 2 * (2 ^ (n - 1) * x ^ (n - 1)) = 2 ^ (n - 1) * x ^ (n + 1) := by
          rw [mul_left_comm, ← pow_add, show 2 + (n - 1) = n + 1 by omega]
        rw [h1, h2, ← two_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn1]
      · rw [p1Poly_succ, ih0, ih1]
        have h2 : x * (2 ^ (n - 1) * x ^ (n - 1)) = 2 ^ (n - 1) * x ^ n := by
          rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn1]
        rw [h2, ← two_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn1]

/-- Evaluation along the null-norm cone $s = -x^2$: for `1 ≤ k`,
$p_0^k(x, -x^2) = 2^{k-1} x^k$. -/
theorem p0Poly_neg_sq {k : ℕ} (hk : 1 ≤ k) (x : R) :
    p0Poly k x (-x ^ 2) = 2 ^ (k - 1) * x ^ k :=
  (p01Poly_neg_sq_aux hk x).1

/-- Evaluation along the null-norm cone $s = -x^2$: for `1 ≤ k`,
$p_1^{k-1}(x, -x^2) = 2^{k-1} x^{k-1}$. -/
theorem p1Poly_neg_sq {k : ℕ} (hk : 1 ≤ k) (x : R) :
    p1Poly k x (-x ^ 2) = 2 ^ (k - 1) * x ^ (k - 1) :=
  (p01Poly_neg_sq_aux hk x).2

end CommRing

end BivariatePolynomials

/-! ### 2. Biquaternion $k$-th power map $\sigma_k$ and Chebyshev representation -/

section PowerMapAndChebyshev

/-- The $k$-th power map $w \mapsto w^k$ on complexified quaternions `ℍ[ℂ]`. -/
def biquatPow (k : ℕ) (w : ℍ[ℂ]) : ℍ[ℂ] :=
  w ^ k

/-- Definitional unfolding of `biquatPow`. -/
theorem biquatPow_def (k : ℕ) (w : ℍ[ℂ]) : biquatPow k w = w ^ k :=
  rfl

@[simp, grind =]
theorem biquatPow_zero (w : ℍ[ℂ]) : biquatPow 0 w = 1 :=
  pow_zero w

/-- First power evaluation: `biquatPow 1 w = w`. -/
@[grind =]
theorem biquatPow_one (w : ℍ[ℂ]) : biquatPow 1 w = w :=
  pow_one w

@[simp, grind =]
theorem biquatPow_succ (k : ℕ) (w : ℍ[ℂ]) : biquatPow (k + 1) w = biquatPow k w * w :=
  pow_succ w k

/-- Coordinate $k$-th power map $\sigma_k : (\mathrm{Fin}\ 4 \to \mathbb{C}) \to
(\mathrm{Fin}\ 4 \to \mathbb{C})$ given by
$\sigma_k(z_0, z_1, z_2, z_3) = (p_0^k(z_0, \underline{z}^2), z_1 p_1^{k-1}(z_0, \underline{z}^2),
z_2 p_1^{k-1}(z_0, \underline{z}^2), z_3 p_1^{k-1}(z_0, \underline{z}^2))$. -/
def sigmaMap (k : ℕ) (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![p0Poly k (z 0) (vecSq z), z 1 * p1Poly k (z 0) (vecSq z),
    z 2 * p1Poly k (z 0) (vecSq z), z 3 * p1Poly k (z 0) (vecSq z)]

/-- Definitional unfolding of `sigmaMap`. -/
theorem sigmaMap_def (k : ℕ) (z : Fin 4 → ℂ) :
    sigmaMap k z = ![p0Poly k (z 0) (vecSq z), z 1 * p1Poly k (z 0) (vecSq z),
      z 2 * p1Poly k (z 0) (vecSq z), z 3 * p1Poly k (z 0) (vecSq z)] :=
  rfl

@[simp, grind =]
theorem sigmaMap_zero_coord (k : ℕ) (z : Fin 4 → ℂ) :
    sigmaMap k z 0 = p0Poly k (z 0) (vecSq z) :=
  rfl

@[simp, grind =]
theorem sigmaMap_one_coord (k : ℕ) (z : Fin 4 → ℂ) :
    sigmaMap k z 1 = z 1 * p1Poly k (z 0) (vecSq z) :=
  rfl

@[simp, grind =]
theorem sigmaMap_two_coord (k : ℕ) (z : Fin 4 → ℂ) :
    sigmaMap k z 2 = z 2 * p1Poly k (z 0) (vecSq z) :=
  rfl

@[simp, grind =]
theorem sigmaMap_three_coord (k : ℕ) (z : Fin 4 → ℂ) :
    sigmaMap k z 3 = z 3 * p1Poly k (z 0) (vecSq z) :=
  rfl

private theorem biquat_pow_coords_aux (k : ℕ) (z : Fin 4 → ℂ) :
    (⟨z 0, z 1, z 2, z 3⟩ : ℍ[ℂ]) ^ k =
      ⟨sigmaMap k z 0, sigmaMap k z 1, sigmaMap k z 2, sigmaMap k z 3⟩ := by
  let q : ℍ[ℂ] := ⟨z 0, z 1, z 2, z 3⟩
  let v : ℍ[ℂ] := q.im
  have hv_sq : v ^ 2 = -algebraMap ℂ ℍ[ℂ] (vecSq z) := by
    rw [Quaternion.im_sq, Quaternion.algebraMap_def]
    congr 1
    simp only [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im,
      Quaternion.imK_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rfl
  have hq : q = algebraMap ℂ ℍ[ℂ] (z 0) + v := by
    rw [Quaternion.algebraMap_def]
    exact (Quaternion.re_add_im q).symm
  have hpow := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℂ) (A := ℍ[ℂ]) (x := z 0) hv_sq k
  rw [← hq] at hpow
  rw [hpow, Quaternion.algebraMap_def]
  ext <;> simp [v, q] <;> ring

/-- Coordinate representation of `w ^ k` in `ℍ[ℂ]` via `sigmaMap`. -/
theorem coords_pow_eq_sigmaMap (k : ℕ) (w : ℍ[ℂ]) :
    ![(w ^ k).re, (w ^ k).imI, (w ^ k).imJ, (w ^ k).imK] =
      sigmaMap k ![w.re, w.imI, w.imJ, w.imK] := by
  have h := biquat_pow_coords_aux k ![w.re, w.imI, w.imJ, w.imK]
  change w ^ k = ⟨sigmaMap k ![w.re, w.imI, w.imJ, w.imK] 0,
    sigmaMap k ![w.re, w.imI, w.imJ, w.imK] 1,
    sigmaMap k ![w.re, w.imI, w.imJ, w.imK] 2,
    sigmaMap k ![w.re, w.imI, w.imJ, w.imK] 3⟩ at h
  ext i
  fin_cases i <;> simp [h]

/-- Reconstructed biquaternion power identity from `sigmaMap`. -/
theorem mk_sigmaMap_eq_pow (k : ℕ) (z : Fin 4 → ℂ) :
    (⟨sigmaMap k z 0, sigmaMap k z 1, sigmaMap k z 2, sigmaMap k z 3⟩ : ℍ[ℂ]) =
      (⟨z 0, z 1, z 2, z 3⟩ : ℍ[ℂ]) ^ k :=
  (biquat_pow_coords_aux k z).symm

/-- Vector quadratic norm of $\sigma_k(z)$:
$\underline{\sigma_k(z)}^2 = [p_1^{k-1}(z_0, \underline{z}^2)]^2 \underline{z}^2$. -/
theorem vecSq_sigmaMap (k : ℕ) (z : Fin 4 → ℂ) :
    vecSq (sigmaMap k z) = p1Poly k (z 0) (vecSq z) ^ 2 * vecSq z := by
  simp only [vecSq_def, sigmaMap_one_coord, sigmaMap_two_coord, sigmaMap_three_coord]
  ring

/-- Quadratic norm square of $\sigma_k(z)$ is multiplicative: $N(\sigma_k(z))^2 = (N(z)^2)^k$. -/
theorem quadNormSq_sigmaMap (k : ℕ) (z : Fin 4 → ℂ) :
    quadNormSq (sigmaMap k z) = quadNormSq z ^ k := by
  rw [quadNormSq_def, sigmaMap_zero_coord, vecSq_sigmaMap, mul_comm (p1Poly k (z 0) (vecSq z) ^ 2),
    p0Poly_sq_add_mul_p1Poly_sq, quadNormSq_def]

/-- Homogeneity of $\sigma_k$: $\sigma_k(c \cdot z) = c^k \cdot \sigma_k(z)$. -/
theorem sigmaMap_smul (k : ℕ) (c : ℂ) (z : Fin 4 → ℂ) :
    sigmaMap k (c • z) = c ^ k • sigmaMap k z := by
  rcases eq_or_ne k 0 with rfl | hk
  · ext i
    fin_cases i <;> simp [sigmaMap_def]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hc : c * c ^ (k - 1) = c ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    ext i
    fin_cases i
    · change sigmaMap k (c • z) 0 = (c ^ k • sigmaMap k z) 0
      simp only [sigmaMap_zero_coord, Pi.smul_apply, smul_eq_mul, vecSq_smul, p0Poly_mul_sq]
    · change sigmaMap k (c • z) 1 = (c ^ k • sigmaMap k z) 1
      simp only [sigmaMap_one_coord, Pi.smul_apply, smul_eq_mul, vecSq_smul, p1Poly_mul_sq hk1]
      calc
        c * z 1 * (c ^ (k - 1) * p1Poly k (z 0) (vecSq z))
          = (c * c ^ (k - 1)) * (z 1 * p1Poly k (z 0) (vecSq z)) := by ring
        _ = c ^ k * (z 1 * p1Poly k (z 0) (vecSq z)) := by rw [hc]
    · change sigmaMap k (c • z) 2 = (c ^ k • sigmaMap k z) 2
      simp only [sigmaMap_two_coord, Pi.smul_apply, smul_eq_mul, vecSq_smul, p1Poly_mul_sq hk1]
      calc
        c * z 2 * (c ^ (k - 1) * p1Poly k (z 0) (vecSq z))
          = (c * c ^ (k - 1)) * (z 2 * p1Poly k (z 0) (vecSq z)) := by ring
        _ = c ^ k * (z 2 * p1Poly k (z 0) (vecSq z)) := by rw [hc]
    · change sigmaMap k (c • z) 3 = (c ^ k • sigmaMap k z) 3
      simp only [sigmaMap_three_coord, Pi.smul_apply, smul_eq_mul, vecSq_smul, p1Poly_mul_sq hk1]
      calc
        c * z 3 * (c ^ (k - 1) * p1Poly k (z 0) (vecSq z))
          = (c * c ^ (k - 1)) * (z 3 * p1Poly k (z 0) (vecSq z)) := by ring
        _ = c ^ k * (z 3 * p1Poly k (z 0) (vecSq z)) := by rw [hc]

/-- Componentwise complex conjugation commutes with $\sigma_k$. -/
theorem sigmaMap_star (k : ℕ) (z : Fin 4 → ℂ) :
    sigmaMap k (star z) = star (sigmaMap k z) := by
  ext i
  fin_cases i <;>
    simp [sigmaMap_def, vecSq_star, map_p0Poly (starRingEnd ℂ), map_p1Poly (starRingEnd ℂ)]

private lemma p01Poly_chebyshev_aux (k : ℕ) {x s N : ℂ} (hN : N ≠ 0) (hNsq : N ^ 2 = x ^ 2 + s) :
    p0Poly k x s = N ^ k * (Polynomial.Chebyshev.T ℂ k).eval (x / N) ∧
      (1 ≤ k →
        p1Poly k x s = N ^ (k - 1) * (Polynomial.Chebyshev.U ℂ (k - 1 : ℕ)).eval (x / N)) := by
  have hs : s = N ^ 2 * (1 - (x / N) ^ 2) := by
    field_simp
    linear_combination -hNsq
  induction k with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [mul_div_cancel₀ _ hN]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      obtain ⟨ih0, ih1⟩ := ih
      have hih1 := ih1 hn1
      have hN1 : N * N ^ (n - 1) = N ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      have hN2 : N ^ 2 * N ^ (n - 1) = N ^ (n + 1) := by
        rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
      have hT : Polynomial.Chebyshev.T ℂ (n + 1 : ℕ) =
          Polynomial.X * Polynomial.Chebyshev.T ℂ n -
            (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.U ℂ (n - 1 : ℕ) := by
        have h := Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U ℂ ((n - 1 : ℕ) : ℤ)
        have h1 : ((n - 1 : ℕ) : ℤ) + 2 = (n + 1 : ℕ) := by omega
        have h2' : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℕ) := by omega
        rwa [h1, h2'] at h
      have hU : Polynomial.Chebyshev.U ℂ (n : ℕ) =
          Polynomial.X * Polynomial.Chebyshev.U ℂ (n - 1 : ℕ) +
            Polynomial.Chebyshev.T ℂ n := by
        have h := Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℂ ((n - 1 : ℕ) : ℤ)
        have h1 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℕ) := by omega
        rwa [h1] at h
      constructor
      · rw [p0Poly_succ, ih0, hih1, hs, hT]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_pow, Nat.cast_sub hn1, Nat.cast_one]
        have hxN : N * (x / N) = x := mul_div_cancel₀ x hN
        have hlhs : x * (N ^ n * (Polynomial.Chebyshev.T ℂ n).eval (x / N)) =
            N ^ (n + 1) * ((x / N) * (Polynomial.Chebyshev.T ℂ n).eval (x / N)) := by
          calc
            x * (N ^ n * (Polynomial.Chebyshev.T ℂ n).eval (x / N))
              = (N * (x / N)) * (N ^ n * (Polynomial.Chebyshev.T ℂ n).eval (x / N)) := by
                rw [hxN]
            _ = (N ^ n * N) * ((x / N) * (Polynomial.Chebyshev.T ℂ n).eval (x / N)) := by ring
            _ = N ^ (n + 1) * ((x / N) * (Polynomial.Chebyshev.T ℂ n).eval (x / N)) := by
                rw [← pow_succ]
        have hrhs : N ^ 2 * (1 - (x / N) ^ 2) *
              (N ^ (n - 1) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) =
            N ^ (n + 1) * ((1 - (x / N) ^ 2) *
              (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) := by
          calc
            N ^ 2 * (1 - (x / N) ^ 2) *
                (N ^ (n - 1) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N))
              = (N ^ 2 * N ^ (n - 1)) * ((1 - (x / N) ^ 2) *
                  (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) := by ring
            _ = N ^ (n + 1) * ((1 - (x / N) ^ 2) *
                  (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) := by rw [hN2]
        rw [hlhs, hrhs, ← mul_sub]
      · intro _
        rw [p1Poly_succ, ih0, hih1, Nat.add_sub_cancel, hU]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Nat.cast_sub hn1, Nat.cast_one]
        have hxN : N * (x / N) = x := mul_div_cancel₀ x hN
        have hterm : x * (N ^ (n - 1) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) =
            N ^ n * ((x / N) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) := by
          calc
            x * (N ^ (n - 1) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N))
              = (N * (x / N)) *
                  (N ^ (n - 1) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) := by
                rw [hxN]
            _ = (N * N ^ (n - 1)) *
                  ((x / N) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) := by ring
            _ = N ^ n * ((x / N) * (Polynomial.Chebyshev.U ℂ (↑n - 1)).eval (x / N)) := by
                rw [hN1]
        rw [hterm, ← mul_add, add_comm]

/-- Chebyshev representation of $p_0^k$: if $N \ne 0$ and $N^2 = x^2 + s$, then
$p_0^k(x, s) = N^k T_k(x / N)$. -/
theorem p0Poly_eq_pow_mul_chebyshev_T (k : ℕ) {x s N : ℂ} (hN : N ≠ 0) (hNsq : N ^ 2 = x ^ 2 + s) :
    p0Poly k x s = N ^ k * (Polynomial.Chebyshev.T ℂ k).eval (x / N) :=
  (p01Poly_chebyshev_aux k hN hNsq).1

/-- Chebyshev representation of $p_1^{k-1}$: for `1 ≤ k`, if $N \ne 0$ and $N^2 = x^2 + s$,
then $p_1^{k-1}(x, s) = N^{k-1} U_{k-1}(x / N)$. -/
theorem p1Poly_eq_pow_mul_chebyshev_U {k : ℕ} (hk : 1 ≤ k) {x s N : ℂ}
    (hN : N ≠ 0) (hNsq : N ^ 2 = x ^ 2 + s) :
    p1Poly k x s = N ^ (k - 1) * (Polynomial.Chebyshev.U ℂ (k - 1 : ℕ)).eval (x / N) :=
  (p01Poly_chebyshev_aux k hN hNsq).2 hk

end PowerMapAndChebyshev

end Papers.arxiv_2109_06920
