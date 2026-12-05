module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Papers.arxiv_2110_11643.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Moments for Symmetric Beta Polynomials: Bernoulli and Legendre Expansions

This module formalizes the first part of Section 6 of Óscar Ciaurri, *Fractional moments*
(`arXiv:2110.11643`), introducing the symmetric beta polynomials $f_m(x) = x^m(1 - x)^m$
($m \ge 1$) and establishing their alternating binomial-ratio sums (Lemma 6,
`\label{lem:fm-sums}`), their expansion in Bernoulli polynomials $B_j(x)$ (Lemma 7,
`\label{Lem:expan-Berno}`), the derivative expansion (`\eqref{eq:derivatives}`), and the
Bernoulli polynomial representation of shifted Legendre polynomials
$\mathcal{P}_m(x) = P_m(2x - 1)$.

## Main declarations

- `Papers.«arxiv-2110.11643».symmBetaFun`, `Papers.«arxiv-2110.11643».symmBetaFun_def`,
  `Papers.«arxiv-2110.11643».symmBetaFun_zero`,
  `Papers.«arxiv-2110.11643».symmBetaFun_eval_one_sub`,
  `Papers.«arxiv-2110.11643».contDiff_symmBetaFun`: the symmetric beta polynomial
  $f_m(x) = x^m(1 - x)^m$ and its basic symmetry and smoothness properties.
- `Papers.«arxiv-2110.11643».sum_neg_one_pow_choose_div`,
  `Papers.«arxiv-2110.11643».sum_neg_one_pow_choose_mul_choose_eq_zero`,
  `Papers.«arxiv-2110.11643».sum_neg_one_pow_choose_mul_choose_eq`: alternating binomial-ratio
  identities for $f_m$.
- `Papers.«arxiv-2110.11643».symmBetaFun_eq_sum_bernoulliFun`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun_factorial`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun`: Bernoulli polynomial
  expansion of $f_m(x)$ and its $k$-th derivative ($1 \le k \le 2m$).
- `Papers.«arxiv-2110.11643».legendre_eval_two_mul_sub_one_eq_rodrigues`,
  `Papers.«arxiv-2110.11643».legendre_eval_two_mul_sub_one_eq_sum_bernoulliFun`: Rodrigues'
  formula and Bernoulli polynomial expansion for shifted Legendre polynomials $P_m(2x - 1)$.

## Source correspondence

- `main.tex`, Section 6 (lines 486–599):
  - Line 488 ($f_m(x) = x^m(1 - x)^m$): `symmBetaFun`, `symmBetaFun_def`, `symmBetaFun_zero`,
    `symmBetaFun_eval_one_sub`, `contDiff_symmBetaFun`.
  - Lemma 6 (`\label{lem:fm-sums}`, `\eqref{eq:j0}`–`\eqref{eq:jm+1-2m}`, lines 494–511):
    `sum_neg_one_pow_choose_div`, `sum_neg_one_pow_choose_mul_choose_eq_zero`,
    `sum_neg_one_pow_choose_mul_choose_eq`.
  - Lemma 7 (`\label{Lem:expan-Berno}`, lines 557–563): `symmBetaFun_eq_sum_bernoulliFun`.
  - Remark 4 (`\eqref{eq:derivatives}`, lines 577–585):
    `iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun_factorial`,
    `iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun`.
  - Remark 5 (lines 587–598): `legendre_eval_two_mul_sub_one_eq_rodrigues`,
    `legendre_eval_two_mul_sub_one_eq_sum_bernoulliFun`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2110_11643

/-! ### Shared arithmetic helpers -/

private lemma factorial_cast_eq_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [Nat.add_comm 1 k, Nat.factorial_succ, Nat.cast_add]

private lemma neg_one_pow_two_mul (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by
  rw [pow_mul]; norm_num

/-! ### Definition and basic properties of $f_m(x) = x^m(1 - x)^m$ -/

/-- The symmetric beta polynomial $f_m(x) = x^m(1 - x)^m$. -/
def symmBetaFun (m : ℕ) (x : ℝ) : ℝ :=
  x ^ m * (1 - x) ^ m

/-- Definitional unfolding of `symmBetaFun`. -/
theorem symmBetaFun_def (m : ℕ) (x : ℝ) :
    symmBetaFun m x = x ^ m * (1 - x) ^ m := rfl

/-- At $m = 0$, $f_0(x) = 1$. -/
@[simp, grind =]
theorem symmBetaFun_zero (x : ℝ) : symmBetaFun 0 x = 1 := by
  simp [symmBetaFun_def]

/-- Reflection symmetry $f_m(1 - x) = f_m(x)$. -/
theorem symmBetaFun_eval_one_sub (m : ℕ) (x : ℝ) :
    symmBetaFun m (1 - x) = symmBetaFun m x := by
  simp only [symmBetaFun_def, sub_sub_cancel]; ring

/-- Smoothness of $f_m$ on $\mathbb{R}$. -/
theorem contDiff_symmBetaFun (m : ℕ) : ContDiff ℝ ⊤ (symmBetaFun m) := by
  unfold symmBetaFun; fun_prop

private lemma symmBetaFun_eq_sum_pow (m : ℕ) (x : ℝ) :
    symmBetaFun m x =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * x ^ (m + k) := by
  rw [symmBetaFun_def, sub_eq_add_neg, add_comm 1 (-x), add_pow (-x) 1 m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow x k, one_pow, mul_one, pow_add]; ring

/-! ### Alternating binomial-ratio sums (Lemma 6) -/

/-- First alternating binomial sum for $f_m$:
$$\sum_{k=0}^m \frac{(-1)^k}{m + k + 1}\binom{m}{k} = \frac{1}{(2m + 1)\binom{2m}{m}}.$$ -/
theorem sum_neg_one_pow_choose_div (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) =
      1 / ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) := by
  have hint_expand : (∫ x in (0 : ℝ)..1, symmBetaFun m x) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) := by
    simp_rw [symmBetaFun_eq_sum_pow]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero (m + k)), sub_zero]
    push_cast; ring
  have hint_beta : (∫ x in (0 : ℝ)..1, symmBetaFun m x) =
      ProbabilityTheory.beta ((m : ℝ) + 1) ((m : ℝ) + 1) := by
    simpa [symmBetaFun_def] using TauCeti.integral_rpow_mul_one_sub_rpow
      (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  have hbeta_val : ProbabilityTheory.beta ((m : ℝ) + 1) ((m : ℝ) + 1) =
      (m.factorial : ℝ) * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ) := by
    dsimp [ProbabilityTheory.beta]
    have hg1 : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
      simpa using Real.Gamma_nat_eq_factorial m
    have hg2 : Real.Gamma ((m : ℝ) + 1 + ((m : ℝ) + 1)) = ((2 * m + 1).factorial : ℝ) := by
      have harg : (m : ℝ) + 1 + ((m : ℝ) + 1) = ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [harg]
      simpa using Real.Gamma_nat_eq_factorial (2 * m + 1)
    rw [hg1, hg2]
  rw [← hint_expand, hint_beta, hbeta_val, factorial_cast_eq_mul_pred (by omega : 1 ≤ 2 * m + 1)]
  have hchoose : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
      ((2 * m).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at h
    exact_mod_cast h
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m1_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : ((2 * m).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
  rw [Nat.add_sub_cancel, ← hchoose]
  push_cast
  field_simp [hmf_ne, h2m1_ne, hch_ne]

private lemma sum_neg_one_pow_choose_mul_choose_coeff (m r : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose r : ℝ)) =
      if r < m then 0 else (-1 : ℝ) ^ m * (m.choose (r - m) : ℝ) := by
  have hpoly : ((1 + X : ℝ[X]) ^ m * (1 - (1 + X : ℝ[X])) ^ m) =
      C ((-1 : ℝ) ^ m) * X ^ m * (1 + X : ℝ[X]) ^ m := by
    have h1 : (1 - (1 + X : ℝ[X])) = -X := by ring
    rw [h1, neg_pow, map_pow, map_neg, map_one]; ring
  have hlhs : (((1 + X : ℝ[X]) ^ m * (1 - (1 + X : ℝ[X])) ^ m).coeff r) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose r : ℝ) := by
    have h1 : (1 - (1 + X : ℝ[X])) ^ m =
        ∑ k ∈ Finset.range (m + 1), C ((-1 : ℝ) ^ k * (m.choose k : ℝ)) * (1 + X : ℝ[X]) ^ k := by
      rw [sub_eq_add_neg, add_comm 1 (-(1 + X : ℝ[X])), add_pow (-(1 + X : ℝ[X])) 1 m]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_pow (1 + X : ℝ[X]) k, one_pow, mul_one, map_mul, map_pow, map_neg, map_one,
        map_natCast]
      ring
    have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
        (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    rw [h1, Finset.mul_sum, hcoeff_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (1 + X : ℝ[X]) ^ m * (C ((-1 : ℝ) ^ k * (m.choose k : ℝ)) * (1 + X : ℝ[X]) ^ k) =
        C ((-1 : ℝ) ^ k * (m.choose k : ℝ)) * (1 + X : ℝ[X]) ^ (m + k) := by
      rw [pow_add]; ring
    rw [hmul, coeff_C_mul, add_comm (1 : ℝ[X]) X, coeff_X_add_one_pow]
  have hrhs : ((C ((-1 : ℝ) ^ m) * X ^ m * (1 + X : ℝ[X]) ^ m).coeff r) =
      if r < m then 0 else (-1 : ℝ) ^ m * (m.choose (r - m) : ℝ) := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hmr hrm hrm
    · omega
    · rw [add_comm (1 : ℝ[X]) X, coeff_X_add_one_pow]
    · simp
    · omega
  rw [← hlhs, hpoly, hrhs]

private lemma choose_div_add_one_eq {n j : ℕ} (hj : 1 ≤ j) :
    ((n + 1).choose j : ℝ) / ((n : ℝ) + 1) = (n.choose (j - 1) : ℝ) / (j : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 r, Nat.add_sub_cancel]
  have h1 : (n + 1).choose (r + 1) * (r + 1) =
      n.choose r * (r + 1) + n.choose (r + 1) * (r + 1) := by
    rw [Nat.choose_succ_succ, add_mul]
  rw [Nat.choose_succ_right_eq n r] at h1
  have h2 : (n + 1).choose (r + 1) * (r + 1) = n.choose r * (n + 1) := by
    by_cases hnr : r ≤ n
    · have hsum : (r + 1) + (n - r) = n + 1 := by omega
      calc (n + 1).choose (r + 1) * (r + 1)
          = n.choose r * (r + 1) + n.choose r * (n - r) := h1
        _ = n.choose r * ((r + 1) + (n - r)) := by ring
        _ = n.choose r * (n + 1) := by rw [hsum]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < r)] at h1 ⊢
      simpa using h1
  have hreal : ((n + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (n.choose r : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn1, hr1]; linarith

/-- Second alternating binomial sum for $f_m$: for $1 \le j \le m$,
$$\sum_{k=0}^m \frac{(-1)^k}{m + k + 1}\binom{m}{k}\binom{m + k + 1}{j} = 0.$$ -/
theorem sum_neg_one_pow_choose_mul_choose_eq_zero {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) * ((m + k + 1).choose j : ℝ) =
      0 := by
  have hrew : (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) * ((m + k + 1).choose j : ℝ)) =
      (1 / (j : ℝ)) * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd := choose_div_add_one_eq (n := m + k) hj1
    push_cast at hd
    calc (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
          ((m + k + 1).choose j : ℝ)
        = (-1 : ℝ) ^ k * (m.choose k : ℝ) *
            (((m + k + 1).choose j : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) := by ring
      _ = 1 / (j : ℝ) * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ)) := by
          rw [hd]; ring
  rw [hrew, sum_neg_one_pow_choose_mul_choose_coeff, ite_eq_left (by omega : j - 1 < m), mul_zero]

/-- Third alternating binomial sum for $f_m$: for $m + 1 \le j \le 2m$,
$$\sum_{k=j-m}^m \frac{(-1)^k}{m + k + 1}\binom{m}{k}\binom{m + k + 1}{j} =
  \frac{(-1)^m(1 + (-1)^j)}{j}\binom{m}{j - m - 1}.$$ -/
theorem sum_neg_one_pow_choose_mul_choose_eq {m j : ℕ} (hjm1 : m + 1 ≤ j) (hj2m : j ≤ 2 * m) :
    ∑ k ∈ Finset.Icc (j - m) m,
      (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) * ((m + k + 1).choose j : ℝ) =
      (-1 : ℝ) ^ m * (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) := by
  have hj1 : 1 ≤ j := by omega
  have hfull := sum_neg_one_pow_choose_mul_choose_coeff m (j - 1)
  rw [ite_eq_right (by omega : ¬(j - 1 < m)), show j - 1 - m = j - m - 1 by omega] at hfull
  have hsplit : (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ)) =
      (-1 : ℝ) ^ (j - m - 1) * (m.choose (j - m - 1) : ℝ) +
        ∑ k ∈ Finset.Icc (j - m) m,
          (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ) := by
    have hrange : Finset.range (m + 1) =
        insert (j - m - 1) (Finset.range (j - m - 1) ∪ Finset.Icc (j - m) m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hnotmem : (j - m - 1) ∉ Finset.range (j - m - 1) ∪ Finset.Icc (j - m) m := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (j - m - 1)) (Finset.Icc (j - m) m) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
    have hlow : ∑ k ∈ Finset.range (j - m - 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : m + k < j - 1)]; simp
    rw [hrange, Finset.sum_insert hnotmem, Finset.sum_union hdisj, hlow, zero_add,
      show m + (j - m - 1) = j - 1 by omega, Nat.choose_self]; ring
  have hsign : (-1 : ℝ) ^ m - (-1 : ℝ) ^ (j - m - 1) = (-1 : ℝ) ^ m * (1 + (-1 : ℝ) ^ j) := by
    have h1 : (-1 : ℝ) ^ (j - m - 1) * (-1 : ℝ) ^ (2 * m) = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ j) := by
      rw [← pow_add, ← pow_add, show j - m - 1 + 2 * m = (m + j) - 1 by omega]
      calc (-1 : ℝ) ^ (m + j - 1)
          = -((-1 : ℝ) ^ ((m + j - 1) + 1)) := by rw [pow_succ]; ring
        _ = -((-1 : ℝ) ^ (m + j)) := by rw [show (m + j - 1) + 1 = m + j by omega]
    rw [neg_one_pow_two_mul, mul_one] at h1; linarith
  have htail : (∑ k ∈ Finset.Icc (j - m) m,
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ)) =
      (-1 : ℝ) ^ m * (1 + (-1 : ℝ) ^ j) * (m.choose (j - m - 1) : ℝ) := by
    calc _ = ((-1 : ℝ) ^ m - (-1 : ℝ) ^ (j - m - 1)) * (m.choose (j - m - 1) : ℝ) := by linarith
      _ = (-1 : ℝ) ^ m * (1 + (-1 : ℝ) ^ j) * (m.choose (j - m - 1) : ℝ) := by rw [hsign]
  have hrew : (∑ k ∈ Finset.Icc (j - m) m,
      (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) * ((m + k + 1).choose j : ℝ)) =
      (1 / (j : ℝ)) * ∑ k ∈ Finset.Icc (j - m) m,
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd := choose_div_add_one_eq (n := m + k) hj1
    push_cast at hd
    calc (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
          ((m + k + 1).choose j : ℝ)
        = (-1 : ℝ) ^ k * (m.choose k : ℝ) *
            (((m + k + 1).choose j : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) := by ring
      _ = 1 / (j : ℝ) * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose (j - 1) : ℝ)) := by
          rw [hd]; ring
  rw [hrew, htail]; ring

/-! ### Bernoulli polynomial expansion and derivatives (Lemma 7 and Remark 4) -/

private lemma pow_eq_sum_bernoulliFun (n : ℕ) (x : ℝ) :
    x ^ n =
      (1 / ((n : ℝ) + 1)) *
        ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * bernoulliFun j x := by
  have h1 := bernoulliFun_add (n + 1) x 1
  have h2 := bernoulliFun_add_one (n + 1) x
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    one_mul, one_mul] at h1
  simp only [Nat.add_sub_cancel, one_pow, mul_one, Nat.cast_add, Nat.cast_one] at h1 h2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; linarith

/-- Expansion of $f_m(x) = x^m(1 - x)^m$ in Bernoulli polynomials ($m \ge 1$):
$$f_m(x) = \frac{1}{(2m + 1)\binom{2m}{m}} +
  (-1)^m \sum_{j=m+1}^{2m} \frac{1 + (-1)^j}{j}\binom{m}{j - m - 1} B_j(x).$$ -/
theorem symmBetaFun_eq_sum_bernoulliFun {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    symmBetaFun m x =
      1 / ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) +
        (-1 : ℝ) ^ m *
          ∑ j ∈ Finset.Icc (m + 1) (2 * m),
            (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) * bernoulliFun j x := by
  have hdouble : (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * x ^ (m + k)) =
      ∑ j ∈ Finset.range (2 * m + 1),
        bernoulliFun j x *
          ∑ k ∈ Finset.range (m + 1),
            if j ≤ m + k then
              (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
                ((m + k + 1).choose j : ℝ)
            else 0 := by
    have h1 : (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * x ^ (m + k)) =
        ∑ k ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (2 * m + 1),
            bernoulliFun j x *
              if j ≤ m + k then
                (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
                  ((m + k + 1).choose j : ℝ)
              else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [pow_eq_sum_bernoulliFun (m + k) x]
      have hsub : (∑ j ∈ Finset.range (m + k + 1),
          ((m + k + 1).choose j : ℝ) * bernoulliFun j x) =
          ∑ j ∈ Finset.range (2 * m + 1),
            if j ≤ m + k then ((m + k + 1).choose j : ℝ) * bernoulliFun j x else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hsub, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> push_cast <;> ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hsplit_range : (∑ j ∈ Finset.range (2 * m + 1),
      bernoulliFun j x *
        ∑ k ∈ Finset.range (m + 1),
          if j ≤ m + k then
            (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
              ((m + k + 1).choose j : ℝ)
          else 0) =
      (bernoulliFun 0 x *
        ∑ k ∈ Finset.range (m + 1),
          if 0 ≤ m + k then
            (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
              ((m + k + 1).choose 0 : ℝ)
          else 0) +
      (∑ j ∈ Finset.Icc 1 m,
        bernoulliFun j x *
          ∑ k ∈ Finset.range (m + 1),
            if j ≤ m + k then
              (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
                ((m + k + 1).choose j : ℝ)
            else 0) +
      (∑ j ∈ Finset.Icc (m + 1) (2 * m),
        bernoulliFun j x *
          ∑ k ∈ Finset.range (m + 1),
            if j ≤ m + k then
              (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
                ((m + k + 1).choose j : ℝ)
            else 0) := by
    have hdisj1 : Disjoint {0} (Finset.Icc 1 m) := by simp
    have hdisj2 : Disjoint ({0} ∪ Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2; omega
    have hunion : Finset.range (2 * m + 1) =
        ({0} ∪ Finset.Icc 1 m) ∪ Finset.Icc (m + 1) (2 * m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  rw [symmBetaFun_eq_sum_pow, hdouble, hsplit_range]
  have hterm0 : (bernoulliFun 0 x *
      ∑ k ∈ Finset.range (m + 1),
        if 0 ≤ m + k then
          (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
            ((m + k + 1).choose 0 : ℝ)
        else 0) = 1 / ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) := by
    simp only [bernoulliFun_zero, one_mul, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
    exact sum_neg_one_pow_choose_div m
  have hterm1 : (∑ j ∈ Finset.Icc 1 m,
      bernoulliFun j x *
        ∑ k ∈ Finset.range (m + 1),
          if j ≤ m + k then
            (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
              ((m + k + 1).choose j : ℝ)
          else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hinner : (∑ k ∈ Finset.range (m + 1),
        if j ≤ m + k then
          (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
            ((m + k + 1).choose j : ℝ)
        else 0) =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
            ((m + k + 1).choose j : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ ite_eq_left (by omega)
    rw [hinner, sum_neg_one_pow_choose_mul_choose_eq_zero hj.1 hj.2, mul_zero]
  have hterm2 : (∑ j ∈ Finset.Icc (m + 1) (2 * m),
      bernoulliFun j x *
        ∑ k ∈ Finset.range (m + 1),
          if j ≤ m + k then
            (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
              ((m + k + 1).choose j : ℝ)
          else 0) =
      (-1 : ℝ) ^ m *
        ∑ j ∈ Finset.Icc (m + 1) (2 * m),
          (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) * bernoulliFun j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hinner : (∑ k ∈ Finset.range (m + 1),
        if j ≤ m + k then
          (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
            ((m + k + 1).choose j : ℝ)
        else 0) =
        ∑ k ∈ Finset.Icc (j - m) m,
          (-1 : ℝ) ^ k / ((m : ℝ) + (k : ℝ) + 1) * (m.choose k : ℝ) *
            ((m + k + 1).choose j : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hinner, sum_neg_one_pow_choose_mul_choose_eq hj.1 hj.2]; ring
  rw [hterm0, hterm1, hterm2, add_zero]

/-- Derivative of $f_m(x)$ in factorial form for $1 \le k \le 2m$:
$$f_m^{(k)}(x) = (-1)^m \sum_{j=\max\{k, m + 1\}}^{2m}
  \frac{1 + (-1)^j}{j}\binom{m}{j - m - 1}\frac{j!}{(j - k)!} B_{j - k}(x).$$ -/
theorem iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun_factorial {m k : ℕ}
    (hk1 : 1 ≤ k) (hk2m : k ≤ 2 * m) (x : ℝ) :
    iteratedDeriv k (symmBetaFun m) x =
      (-1 : ℝ) ^ m *
        ∑ j ∈ Finset.Icc (max k (m + 1)) (2 * m),
          (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) *
            ((j.factorial : ℝ) / ((j - k).factorial : ℝ)) * bernoulliFun (j - k) x := by
  have hm : 1 ≤ m := by omega
  have hfn : symmBetaFun m = fun y : ℝ ↦
      1 / ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) +
        (-1 : ℝ) ^ m *
          ∑ j ∈ Finset.Icc (m + 1) (2 * m),
            (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) * bernoulliFun j y :=
    _root_.funext (symmBetaFun_eq_sum_bernoulliFun hm)
  have hterm_cd : ∀ j : ℕ, ContDiff ℝ (k : ℕ∞) fun y : ℝ ↦
      (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) * bernoulliFun j y := fun j ↦
    contDiff_const.mul ((contDiff_bernoulliFun j).of_le le_top)
  have hsum_cd : ContDiff ℝ (k : ℕ∞) fun y : ℝ ↦
      ∑ j ∈ Finset.Icc (m + 1) (2 * m),
        (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) * bernoulliFun j y :=
    ContDiff.sum fun j _ ↦ hterm_cd j
  rw [hfn, iteratedDeriv_const_add (by omega : 0 < k),
    iteratedDeriv_const_mul _ hsum_cd.contDiffAt,
    iteratedDeriv_fun_sum fun j _ ↦ (hterm_cd j).contDiffAt]
  congr 1
  have hfilter : (∑ j ∈ Finset.Icc (m + 1) (2 * m),
      iteratedDeriv k (fun y : ℝ ↦
        (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) * bernoulliFun j y) x) =
      ∑ j ∈ Finset.Icc (m + 1) (2 * m),
        if k ≤ j then
          (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) *
            ((j.factorial : ℝ) / ((j - k).factorial : ℝ)) * bernoulliFun (j - k) x
        else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul _ ((contDiff_bernoulliFun j).of_le le_top).contDiffAt]
    split_ifs with hkj
    · rw [iteratedDeriv_bernoulliFun hkj x]; ring
    · rw [iteratedDeriv_bernoulliFun_eq_zero_of_lt (by omega : j < k) x, mul_zero]
  rw [hfilter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

/-- Derivative of $f_m(x)$ in binomial form for $1 \le k \le 2m$:
$$f_m^{(k)}(x) = (-1)^m k! \sum_{j=\max\{k, m + 1\}}^{2m}
  \frac{1 + (-1)^j}{j}\binom{m}{j - m - 1}\binom{j}{k} B_{j - k}(x).$$ -/
theorem iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun {m k : ℕ}
    (hk1 : 1 ≤ k) (hk2m : k ≤ 2 * m) (x : ℝ) :
    iteratedDeriv k (symmBetaFun m) x =
      (-1 : ℝ) ^ m * (k.factorial : ℝ) *
        ∑ j ∈ Finset.Icc (max k (m + 1)) (2 * m),
          (1 + (-1 : ℝ) ^ j) / (j : ℝ) * (m.choose (j - m - 1) : ℝ) *
            (j.choose k : ℝ) * bernoulliFun (j - k) x := by
  rw [iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun_factorial hk1 hk2m x, mul_assoc,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hkj : k ≤ j := le_trans (le_max_left k (m + 1)) hj.1
  have hch :
      (j.choose k : ℝ) * (k.factorial : ℝ) * ((j - k).factorial : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
  have hjkf_ne : ((j - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hch]
  field_simp [hjkf_ne]

/-! ### Shifted Legendre polynomials (Remark 5) -/

private lemma eval_iterate_derivative_eq_iteratedDeriv (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    ((derivative^[k]) p).eval x = iteratedDeriv k (fun y ↦ p.eval y) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ, ← _root_.funext ih]
    exact ((derivative^[k] p).hasDerivAt x).deriv.symm

private lemma map_iterate_derivative (p : ℤ[X]) (k : ℕ) :
    ((derivative^[k]) p).map (Int.castRingHom ℝ) =
      (derivative^[k]) (p.map (Int.castRingHom ℝ)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ← Polynomial.derivative_map, ih]

/-- Rodrigues' formula for the shifted Legendre polynomial $\mathcal{P}_m(x) = P_m(2x - 1)$:
$$P_m(2x - 1) = \frac{(-1)^m}{m!} f_m^{(m)}(x).$$ -/
theorem legendre_eval_two_mul_sub_one_eq_rodrigues (m : ℕ) (x : ℝ) :
    (Polynomial.legendre m).eval (2 * x - 1) =
      (-1 : ℝ) ^ m / (m.factorial : ℝ) * iteratedDeriv m (symmBetaFun m) x := by
  rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two]
  have hx : (2 * x - 1 + 1) / 2 = x := by ring
  rw [hx, Polynomial.aeval_def, ← Polynomial.eval_map]
  have hrod := Polynomial.factorial_mul_shiftedLegendre_eq m
  have hmap := congr_arg (Polynomial.map (Int.castRingHom ℝ)) hrod
  rw [Polynomial.map_mul, map_iterate_derivative] at hmap
  have heval := congr_arg (Polynomial.eval x) hmap
  simp only [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.map_natCast,
    Polynomial.eval_natCast] at heval
  rw [eval_iterate_derivative_eq_iteratedDeriv] at heval
  have hfn : (fun y : ℝ ↦
      (((X ^ m * (1 - (X : ℤ[X])) ^ m).map (Int.castRingHom ℝ)).eval y)) = symmBetaFun m := by
    exact _root_.funext fun y ↦ by simp [symmBetaFun_def]
  rw [hfn] at heval
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have heval' : (Polynomial.shiftedLegendre m).eval₂ (Int.castRingHom ℝ) x =
      iteratedDeriv m (symmBetaFun m) x / (m.factorial : ℝ) := by
    rw [eq_div_iff hmf_ne, mul_comm]
    exact heval
  rw [Polynomial.eval_map]
  change (-1 : ℝ) ^ m * (Polynomial.shiftedLegendre m).eval₂ (Int.castRingHom ℝ) x =
    (-1 : ℝ) ^ m / (m.factorial : ℝ) * iteratedDeriv m (symmBetaFun m) x
  rw [heval']
  ring

/-- Bernoulli polynomial expansion of the shifted Legendre polynomial $P_m(2x - 1)$ for $m \ge 1$:
$$P_m(2x - 1) = \sum_{j=1}^m (1 + (-1)^{m + j})
  \frac{(m + j - 1)!}{j!\,(j - 1)!\,(m - j + 1)!} B_j(x).$$ -/
theorem legendre_eval_two_mul_sub_one_eq_sum_bernoulliFun {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (Polynomial.legendre m).eval (2 * x - 1) =
      ∑ j ∈ Finset.Icc 1 m,
        (1 + (-1 : ℝ) ^ (m + j)) *
          (((m + j - 1).factorial : ℝ) /
            ((j.factorial : ℝ) * ((j - 1).factorial : ℝ) * ((m - j + 1).factorial : ℝ))) *
          bernoulliFun j x := by
  rw [legendre_eval_two_mul_sub_one_eq_rodrigues m x,
    iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun_factorial hm (by omega : m ≤ 2 * m) x,
    Nat.max_eq_right (Nat.le_succ m)]
  have hsign : (-1 : ℝ) ^ m / (m.factorial : ℝ) * ((-1 : ℝ) ^ m *
      ∑ i ∈ Finset.Icc (m + 1) (2 * m),
        (1 + (-1 : ℝ) ^ i) / (i : ℝ) * (m.choose (i - m - 1) : ℝ) *
          ((i.factorial : ℝ) / ((i - m).factorial : ℝ)) * bernoulliFun (i - m) x) =
      ∑ i ∈ Finset.Icc (m + 1) (2 * m),
        (1 / (m.factorial : ℝ)) *
          ((1 + (-1 : ℝ) ^ i) / (i : ℝ) * (m.choose (i - m - 1) : ℝ) *
            ((i.factorial : ℝ) / ((i - m).factorial : ℝ)) * bernoulliFun (i - m) x) := by
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, neg_one_pow_two_mul]
    calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((1 / (m.factorial : ℝ)) *
            ∑ i ∈ Finset.Icc (m + 1) (2 * m),
              (1 + (-1 : ℝ) ^ i) / (i : ℝ) * (m.choose (i - m - 1) : ℝ) *
                ((i.factorial : ℝ) / ((i - m).factorial : ℝ)) * bernoulliFun (i - m) x) := by ring
      _ = _ := by rw [hsq, one_mul, Finset.mul_sum]
  rw [hsign]
  refine Finset.sum_bij (fun i _ ↦ i - m) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi
    set j := i - m
    have hi_eq : m + j = i := by omega
    rw [show i - m - 1 = j - 1 by omega, ← hi_eq]
    have hch : (m.choose (j - 1) : ℝ) * ((j - 1).factorial : ℝ) *
        ((m - j + 1).factorial : ℝ) = (m.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ m)
      rw [show m - (j - 1) = m - j + 1 by omega] at h; exact_mod_cast h
    have hfac_mj : ((m + j).factorial : ℝ) =
        ((m + j : ℕ) : ℝ) * ((m + j - 1).factorial : ℝ) :=
      factorial_cast_eq_mul_pred (by omega : 1 ≤ m + j)
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmj_ne : ((m + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj1f_ne : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmj1f_ne : ((m - j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmc_ne : (m.choose (j - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : j - 1 ≤ m)).ne'
    rw [← hch, hfac_mj]; field_simp [hmf_ne, hmj_ne, hjf_ne, hj1f_ne, hmj1f_ne, hmc_ne]

end Papers.arxiv_2110_11643
