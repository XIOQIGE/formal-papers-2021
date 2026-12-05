module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Faulhaber's Formula, Odd
   Bernoulli Numbers, and the Method of Partial Sums", arXiv:2106.14607 (v1),
   https://arxiv.org/abs/2106.14607. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14607.PowerSums

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial-Sum Recurrences for Power Sums and the He–Ricci Recurrence

This module formalizes the general partial-sum recurrences for $S_m(n)$ and $S_m(X)$ without
assuming the vanishing of odd Bernoulli numbers, proves the He–Ricci quadratic recurrence for
Bernoulli polynomials $B_m(X)$, and establishes their exact equivalence via the shift
$X \mapsto X + 1$.

## Main declarations

* `Papers.arxiv_2106_14607.powerSum_recurrence_even_add_two` and
  `Papers.arxiv_2106_14607.powerSum_recurrence_odd_add_three`: the even and odd partial-sum
  recurrences for $S_{2m+2}(n)$ and $S_{2m+3}(n)$ without odd-Bernoulli vanishing.
* `Papers.arxiv_2106_14607.powerSum_recurrence`: the unified recurrence for $S_m(n)$ ($m \ge 2$).
* `Papers.arxiv_2106_14607.powerSumPoly_recurrence`: the polynomial recurrence for $S_m(X)$
  ($m \ge 2$).
* `Papers.arxiv_2106_14607.bernoulli_quadratic_sum`: the quadratic Bernoulli-number identity
  $\sum_{j=0}^m \binom{m}{j} B_j B_{m-j} = (1 - m) B_m - m B_{m-1}$ for $m \ge 2$.
* `Papers.arxiv_2106_14607.he_ricci_bernoulliPoly_recurrence`: the He–Ricci recurrence for
  $B_m(X)$ ($m \ge 1$).
* `Papers.arxiv_2106_14607.he_ricci_iff_powerSumPoly_recurrence`: the algebraic equivalence
  between the He–Ricci Bernoulli-polynomial recurrence and the partial-sum recurrence for $S_m(X)$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2106.14607v1`, Section 4.2):
* Even and odd recurrences without $B_{2m+1} = 0$: unlabelled displays (`main.tex:471`,
  `main.tex:477`).
* Unified recurrence for $S_m$ and polynomial generalization $S_m(x)$: unlabelled display
  (`main.tex:481`) and display `(23)` (`main.tex:487`).
* He–Ricci recurrence and equivalence with `(23)`: display `(22)` (`main.tex:459`) and closing
  remark (`main.tex:489-491`).

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2106_14607

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (d : ℕ) :
    (∑ r ∈ Icc 1 d, f r) = ∑ i ∈ range d, f (i + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le d)), Finset.sum_range_succ, ih]

/-- General partial-sum recurrence for $S_{d+1}(n)$ ($d \ge 1$) without assuming odd Bernoulli
numbers vanish:
$$S_{d+1}(n) = \frac{1}{d+2}\left((d+1)\left(n + \frac{1}{2}\right) S_d(n) -
  \sum_{r=1}^{d-1} \binom{d+1}{r} B_{d+1-r} S_r(n)\right).$$ -/
theorem powerSum_recurrence_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    powerSum (d + 1) n =
      (1 / ((d : ℚ) + 2)) *
        (((d : ℚ) + 1) * ((n : ℚ) + 1 / 2) * powerSum d n -
          ∑ r ∈ Icc 1 (d - 1), (((d + 1).choose r : ℚ) * _root_.bernoulli (d + 1 - r)) *
            powerSum r n) := by
  have hps := powerSum_add_sum_powerSum n d
  have hdouble :
      (∑ k ∈ Icc 1 n, powerSum d k) =
        (1 / ((d : ℚ) + 1)) *
          ∑ j ∈ range (d + 1),
            (-1 : ℚ) ^ j * ((d + 1).choose j : ℚ) * _root_.bernoulli j *
              powerSum (d + 1 - j) n := by
    simp_rw [powerSum_eq_bernoulli_sum d, Finset.mul_sum, powerSum_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hsplit :
      (∑ j ∈ range (d' + 2),
        (-1 : ℚ) ^ j * ((d' + 2).choose j : ℚ) * _root_.bernoulli j *
          powerSum (d' + 2 - j) n) =
      powerSum (d' + 2) n + ((d' : ℚ) + 2) * (1 / 2 : ℚ) * powerSum (d' + 1) n +
        ∑ r ∈ Icc 1 d', (((d' + 2).choose r : ℚ) * _root_.bernoulli (d' + 2 - r)) *
          powerSum r n := by
    rw [sum_range_succ', sum_range_succ']
    simp only [Nat.choose_zero_right, _root_.bernoulli_zero, pow_zero, Nat.sub_zero]
    have hterm1 :
        (-1 : ℚ) ^ 1 * ((d' + 2).choose 1 : ℚ) * _root_.bernoulli 1 *
          powerSum (d' + 2 - 1) n =
        ((d' : ℚ) + 2) * (1 / 2 : ℚ) * powerSum (d' + 1) n := by
      rw [Nat.choose_one_right, _root_.bernoulli_one, show d' + 2 - 1 = d' + 1 by omega]
      push_cast
      ring
    have htail :
        (∑ i ∈ range d',
          (-1 : ℚ) ^ (i + 2) * ((d' + 2).choose (i + 2) : ℚ) * _root_.bernoulli (i + 2) *
            powerSum (d' + 2 - (i + 2)) n) =
        ∑ r ∈ Icc 1 d', (((d' + 2).choose r : ℚ) * _root_.bernoulli (d' + 2 - r)) *
          powerSum r n := by
      rw [← sum_range_reflect, sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < d' := mem_range.mp hi
      have hidx1 : d' + 2 - (d' - 1 - i + 2) = i + 1 := by omega
      have hidx2 : d' - 1 - i + 2 = d' + 2 - (i + 1) := by omega
      have hsymm : (d' + 2).choose (d' - 1 - i + 2) = (d' + 2).choose (i + 1) := by
        rw [← Nat.choose_symm (by omega : d' - 1 - i + 2 ≤ d' + 2), hidx1]
      rw [hidx1, hsymm, hidx2]
      rcases Nat.even_or_odd (d' + 2 - (i + 1)) with heven | hodd
      · rw [heven.neg_one_pow, one_mul]
      · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega)]
        simp
    rw [hterm1, htail]
    push_cast
    ring
  have hd1_ne : ((d' : ℚ) + 2) ≠ 0 := by positivity
  have hd2_ne : ((d' : ℚ) + 3) ≠ 0 := by positivity
  rw [hdouble, hsplit] at hps
  push_cast at hps ⊢
  field_simp at hps ⊢
  linarith

/-- Partial-sum recurrence for even exponents $2m + 2$ ($m \ge 0$) without assuming odd Bernoulli
numbers vanish. -/
theorem powerSum_recurrence_even_add_two (m n : ℕ) :
    powerSum (2 * m + 2) n =
      (1 / (2 * (m : ℚ) + 3)) *
        ((2 * (m : ℚ) + 2) * ((n : ℚ) + 1 / 2) * powerSum (2 * m + 1) n -
          ∑ r ∈ Icc 1 (2 * m), (((2 * m + 2).choose r : ℚ) * _root_.bernoulli (2 * m + 2 - r)) *
            powerSum r n) := by
  have h := powerSum_recurrence_succ (d := 2 * m + 1) (by omega) n
  have hlhs : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hlhs, hsub] at h
  rw [h]
  push_cast
  ring

/-- Partial-sum recurrence for odd exponents $2m + 3$ ($m \ge 0$) without assuming odd Bernoulli
numbers vanish. -/
theorem powerSum_recurrence_odd_add_three (m n : ℕ) :
    powerSum (2 * m + 3) n =
      (1 / (2 * (m : ℚ) + 4)) *
        ((2 * (m : ℚ) + 3) * ((n : ℚ) + 1 / 2) * powerSum (2 * m + 2) n -
          ∑ r ∈ Icc 1 (2 * m + 1),
            (((2 * m + 3).choose r : ℚ) * _root_.bernoulli (2 * m + 3 - r)) * powerSum r n) := by
  have h := powerSum_recurrence_succ (d := 2 * m + 2) (by omega) n
  have hlhs : 2 * m + 2 + 1 = 2 * m + 3 := by omega
  have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  rw [hlhs, hsub] at h
  rw [h]
  push_cast
  ring

/-- Unified partial-sum recurrence for $S_m(n)$ ($m \ge 2$):
$$S_m(n) = \frac{1}{m+1}\left(m\left(n + \frac{1}{2}\right) S_{m-1}(n) -
  \sum_{r=1}^{m-2} \binom{m}{r} B_{m-r} S_r(n)\right).$$ -/
theorem powerSum_recurrence {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    powerSum m n =
      (1 / ((m : ℚ) + 1)) *
        ((m : ℚ) * ((n : ℚ) + 1 / 2) * powerSum (m - 1) n -
          ∑ r ∈ Icc 1 (m - 2), ((m.choose r : ℚ) * _root_.bernoulli (m - r)) * powerSum r n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := powerSum_recurrence_succ (d := d) (by omega) n
  have hsub1 : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  have hsub2 : d + 1 - 2 = d - 1 := by omega
  rw [hsub1, hsub2]
  rw [h]
  push_cast
  ring

/-- Polynomial recurrence for $S_m(X) \in \mathbb{Q}[X]$ ($m \ge 2$):
$$S_m(X) = \frac{1}{m+1}\left(m\left(X + \frac{1}{2}\right) S_{m-1}(X) -
  \sum_{r=1}^{m-2} \binom{m}{r} B_{m-r} S_r(X)\right).$$ -/
theorem powerSumPoly_recurrence {m : ℕ} (hm : 2 ≤ m) :
    powerSumPoly m =
      C ((1 : ℚ) / (m + 1)) *
        (C (m : ℚ) * (X + C (1 / 2 : ℚ)) * powerSumPoly (m - 1) -
          ∑ r ∈ Icc 1 (m - 2),
            C ((m.choose r : ℚ) * _root_.bernoulli (m - r)) * powerSumPoly r) := by
  apply poly_eq_of_eval_natCast_eq
  intro n
  simp only [eval_natCast_powerSumPoly, eval_mul, eval_C, eval_sub, eval_add, eval_X,
    eval_finsetSum]
  exact powerSum_recurrence hm n

/-- Evaluation of `powerSumPoly_recurrence` at any rational point $x \in \mathbb{Q}$ ($m \ge 2$).
-/
theorem eval_powerSumPoly_recurrence {m : ℕ} (hm : 2 ≤ m) (x : ℚ) :
    (powerSumPoly m).eval x =
      (1 / ((m : ℚ) + 1)) *
        ((m : ℚ) * (x + 1 / 2) * (powerSumPoly (m - 1)).eval x -
          ∑ r ∈ Icc 1 (m - 2),
            ((m.choose r : ℚ) * _root_.bernoulli (m - r)) * (powerSumPoly r).eval x) := by
  have h := congr_arg (Polynomial.eval x) (powerSumPoly_recurrence hm)
  simpa [eval_finsetSum] using h

/-- Quadratic Bernoulli-number identity (Euler's identity): for all $m \ge 2$,
$$\sum_{j=0}^m \binom{m}{j} B_j B_{m-j} = (1 - m) B_m - m B_{m-1}.$$ -/
theorem bernoulli_quadratic_sum {m : ℕ} (hm : 2 ≤ m) :
    (∑ j ∈ range (m + 1), (m.choose j : ℚ) * _root_.bernoulli j * _root_.bernoulli (m - j)) =
      (1 - (m : ℚ)) * _root_.bernoulli m - (m : ℚ) * _root_.bernoulli (m - 1) := by
  let f := bernoulliPowerSeries ℚ
  have hf : f * (PowerSeries.exp ℚ - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hf_exp : f * PowerSeries.exp ℚ = f + PowerSeries.X := by
    calc
      f * PowerSeries.exp ℚ = f * (PowerSeries.exp ℚ - 1) + f := by ring
      _ = f + PowerSeries.X := by rw [hf]; ring
  have hderiv_mul : PowerSeries.derivative (f * (PowerSeries.exp ℚ - 1)) = 1 := by
    rw [hf, PowerSeries.derivative_X]
  have hderiv_exp : PowerSeries.derivative (PowerSeries.exp ℚ - 1) = PowerSeries.exp ℚ := by
    rw [map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
  rw [Derivation.leibniz, hderiv_exp, smul_eq_mul, smul_eq_mul] at hderiv_mul
  have hmul_f : (PowerSeries.derivative f * (PowerSeries.exp ℚ - 1) + f * PowerSeries.exp ℚ) * f =
      f := by
    calc
      (PowerSeries.derivative f * (PowerSeries.exp ℚ - 1) + f * PowerSeries.exp ℚ) * f
        = (f * PowerSeries.exp ℚ + (PowerSeries.exp ℚ - 1) * PowerSeries.derivative f) * f := by
            ring
      _ = 1 * f := by rw [hderiv_mul]
      _ = f := one_mul f
  have hps_id : PowerSeries.derivative f * PowerSeries.X + f * f + PowerSeries.X * f = f := by
    calc
      PowerSeries.derivative f * PowerSeries.X + f * f + PowerSeries.X * f
        = PowerSeries.derivative f * (f * (PowerSeries.exp ℚ - 1)) + f * (f + PowerSeries.X) := by
            rw [← hf]
            ring
      _ = (PowerSeries.derivative f * (PowerSeries.exp ℚ - 1) + f * PowerSeries.exp ℚ) * f := by
            rw [hf_exp]
            ring
      _ = f := hmul_f
  have hcoeff := congr_arg (PowerSeries.coeff m) hps_id
  obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst hm_eq
  simp only [Nat.succ_eq_add_one] at hcoeff ⊢
  have hfact : ∀ k : ℕ, (Nat.factorial k : ℚ) ≠ 0 :=
    fun k ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hc1 : PowerSeries.coeff (m' + 1) (PowerSeries.derivative f * PowerSeries.X) =
      ((m' + 1 : ℕ) : ℚ) * (_root_.bernoulli (m' + 1) / (Nat.factorial (m' + 1) : ℚ)) := by
    rw [mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp [f, bernoulliPowerSeries]
    ring
  have hc2 : PowerSeries.coeff (m' + 1) (PowerSeries.X * f) =
      _root_.bernoulli m' / (Nat.factorial m' : ℚ) := by
    rw [PowerSeries.coeff_succ_X_mul]
    simp [f, bernoulliPowerSeries]
  have hc3 : PowerSeries.coeff (m' + 1) (f * f) =
      (∑ j ∈ range (m' + 2),
        ((m' + 1).choose j : ℚ) * _root_.bernoulli j * _root_.bernoulli (m' + 1 - j)) /
        (Nat.factorial (m' + 1) : ℚ) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m' + 1 := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [f, bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self]
    rw [Nat.choose_eq_factorial_div_factorial hj_le,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj_le)
        (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero j)
          (Nat.factorial_ne_zero (m' + 1 - j))))]
    push_cast
    dsimp only [id_eq]
    have hfj : (Nat.factorial j : ℚ) ≠ 0 := hfact j
    have hfmj : (Nat.factorial (m' + 1 - j) : ℚ) ≠ 0 := hfact (m' + 1 - j)
    have hfm : (Nat.factorial (m' + 1) : ℚ) ≠ 0 := hfact (m' + 1)
    field_simp
  have hc4 : PowerSeries.coeff (m' + 1) f =
      _root_.bernoulli (m' + 1) / (Nat.factorial (m' + 1) : ℚ) := by
    simp [f, bernoulliPowerSeries]
  rw [map_add, map_add, hc1, hc2, hc3, hc4] at hcoeff
  have hfm' : (Nat.factorial m' : ℚ) ≠ 0 := hfact m'
  have hfact_succ : (Nat.factorial (m' + 1) : ℚ) = ((m' : ℚ) + 1) * (Nat.factorial m' : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfact_succ] at hcoeff
  have hden : ((m' : ℚ) + 1) * (Nat.factorial m' : ℚ) ≠ 0 := mul_ne_zero (by positivity) hfm'
  field_simp at hcoeff
  rw [Nat.add_sub_cancel]
  push_cast at hcoeff ⊢
  linear_combination hcoeff

private lemma he_ricci_of_powerSumPoly_step {d : ℕ} (hd2 : 2 ≤ d)
    (hrec : powerSumPoly d =
      C ((1 : ℚ) / (d + 1)) *
        (C (d : ℚ) * (X + C (1 / 2 : ℚ)) * powerSumPoly (d - 1) -
          ∑ r ∈ Icc 1 (d - 2),
            C ((d.choose r : ℚ) * _root_.bernoulli (d - r)) * powerSumPoly r)) :
    Polynomial.bernoulli (d + 1) =
      (X - C (1 / 2 : ℚ)) * Polynomial.bernoulli d -
        C ((1 : ℚ) / (d + 1)) *
          ∑ r ∈ range d,
            C (((d + 1).choose r : ℚ) * _root_.bernoulli (d + 1 - r)) * Polynomial.bernoulli r := by
  have hquad := bernoulli_quadratic_sum (m := d + 1) (by omega)
  rw [sum_range_succ, Nat.choose_self, Nat.sub_self, _root_.bernoulli_zero,
    Nat.add_sub_cancel] at hquad
  apply poly_eq_of_eval_natCast_eq
  intro n
  have heval_step :
      (Polynomial.bernoulli (d + 1)).eval (n : ℚ) =
        ((n : ℚ) - 1 / 2) * (Polynomial.bernoulli d).eval (n : ℚ) -
          (1 / ((d : ℚ) + 1)) *
            ∑ r ∈ range d,
              (((d + 1).choose r : ℚ) * _root_.bernoulli (d + 1 - r)) *
                (Polynomial.bernoulli r).eval (n : ℚ) := by
    let x : ℚ := (n : ℚ) - 1
    have hx1 : x + 1 = (n : ℚ) := by simp [x]
    have hrec_x := congr_arg (Polynomial.eval x) hrec
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_finsetSum] at hrec_x
    have hsub_d : (powerSumPoly d).eval x =
        (1 / ((d : ℚ) + 1)) *
          ((Polynomial.bernoulli (d + 1)).eval (n : ℚ) - _root_.bernoulli (d + 1)) := by
      have h0 := congr_arg (Polynomial.eval x)
        (powerSumPoly_eq_bernoulliPoly_sub (m := d) (by omega))
      simpa [hx1] using h0
    have hsub_d1 : (powerSumPoly (d - 1)).eval x =
        (1 / (d : ℚ)) *
          ((Polynomial.bernoulli d).eval (n : ℚ) - _root_.bernoulli d) := by
      have h0 := congr_arg (Polynomial.eval x)
        (powerSumPoly_eq_bernoulliPoly_sub (m := d - 1) (by omega))
      have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel (by omega : 1 ≤ d)
      rw [hd_sub, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel] at h0
      simpa [hx1] using h0
    have hsum_Icc :
        (∑ r ∈ Icc 1 (d - 2), ((d.choose r : ℚ) * _root_.bernoulli (d - r)) *
          (powerSumPoly r).eval x) =
        (1 / ((d : ℚ) + 1)) *
          ∑ r ∈ Icc 1 (d - 2),
            (((d + 1).choose (r + 1) : ℚ) * _root_.bernoulli (d + 1 - (r + 1))) *
              ((Polynomial.bernoulli (r + 1)).eval (n : ℚ) - _root_.bernoulli (r + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      have h0 := congr_arg (Polynomial.eval x) (powerSumPoly_eq_bernoulliPoly_sub hr1)
      simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one, hx1] at h0
      rw [h0]
      have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
      have hr_ne : ((r : ℚ) + 1) ≠ 0 := by positivity
      have hc : ((d : ℚ) + 1) * (d.choose r : ℚ) =
          ((d + 1).choose (r + 1) : ℚ) * ((r : ℚ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq d r
      have hsub_idx : d + 1 - (r + 1) = d - r := by omega
      rw [hsub_idx]
      field_simp
      linear_combination hc * (_root_.bernoulli (d - r) *
        ((Polynomial.bernoulli (r + 1)).eval (n : ℚ) - _root_.bernoulli (r + 1)))
    obtain ⟨d'', hd_eq1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    subst hd_eq1
    obtain ⟨d''', hd_eq2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d'' ≠ 0)
    subst hd_eq2
    have hrange_eval :
        (∑ r ∈ range (d''' + 2),
          (((d''' + 3).choose r : ℚ) * _root_.bernoulli (d''' + 3 - r)) *
            (Polynomial.bernoulli r).eval (n : ℚ)) =
        _root_.bernoulli (d''' + 3) +
          (((d''' : ℚ) + 3) * _root_.bernoulli (d''' + 2)) * ((n : ℚ) - 1 / 2) +
          ∑ r ∈ Icc 1 d''',
            (((d''' + 3).choose (r + 1) : ℚ) * _root_.bernoulli (d''' + 3 - (r + 1))) *
              (Polynomial.bernoulli (r + 1)).eval (n : ℚ) := by
      rw [sum_range_succ', sum_range_succ']
      simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Polynomial.bernoulli_zero,
        Polynomial.bernoulli_one, eval_one, eval_sub, eval_X, eval_C, Nat.sub_zero]
      rw [sum_Icc_one_eq_sum_range]
      push_cast
      have hsum_shift :
          (∑ x ∈ range d''',
            ((d''' + 3).choose (x + 1 + 1) : ℚ) *
              _root_.bernoulli (d''' + 1 - x) *
              (Polynomial.bernoulli (x + 1 + 1)).eval (n : ℚ)) =
          ∑ i ∈ range d''',
            ((d''' + 3).choose (i + 1 + 1) : ℚ) *
              _root_.bernoulli (d''' + 3 - (i + 1 + 1)) *
              (Polynomial.bernoulli (i + 1 + 1)).eval (n : ℚ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : d''' + 1 - i = d''' + 3 - (i + 1 + 1) := by omega
        rw [h1]
      rw [hsum_shift]
      ring
    have hconst_eval :
        (∑ r ∈ Icc 1 d''',
          (((d''' + 3).choose (r + 1) : ℚ) * _root_.bernoulli (d''' + 3 - (r + 1))) *
            _root_.bernoulli (r + 1)) =
        -((d''' : ℚ) + 3) * _root_.bernoulli (d''' + 3) - _root_.bernoulli (d''' + 3) := by
      rw [sum_range_succ', sum_range_succ', sum_range_succ] at hquad
      simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, _root_.bernoulli_zero,
        _root_.bernoulli_one, Nat.sub_zero] at hquad
      have hchoose_penult : (d'''.succ.succ + 1).choose (d''' + 1 + 1) = d''' + 3 := by
        have h1 : d'''.succ.succ + 1 = d''' + 3 := rfl
        have h2 : d''' + 3 - (d''' + 1 + 1) = 1 := by omega
        rw [h1, ← Nat.choose_symm (by omega : d''' + 1 + 1 ≤ d''' + 3), h2, Nat.choose_one_right]
      have hsub_penult : d'''.succ.succ + 1 - (d''' + 1 + 1) = 1 := by omega
      rw [hchoose_penult, hsub_penult, _root_.bernoulli_one] at hquad
      rw [sum_Icc_one_eq_sum_range]
      have hsum_eq :
          (∑ x ∈ range d''',
            ((d''' + 3).choose (x + 1 + 1) : ℚ) *
              _root_.bernoulli (d''' + 3 - (x + 1 + 1)) * _root_.bernoulli (x + 1 + 1)) =
          ∑ k ∈ range d''',
            ((d'''.succ.succ + 1).choose (k + 1 + 1) : ℚ) *
              _root_.bernoulli (k + 1 + 1) * _root_.bernoulli (d''' + 1 - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : d''' + 3 - (k + 1 + 1) = d''' + 1 - k := by omega
        rw [h1]
        ring
      rw [hsum_eq]
      have hb2 : d''' + 1 + 1 = d''' + 2 := by omega
      have hb3 : d'''.succ.succ + 1 = d''' + 3 := rfl
      have hb2' : d'''.succ.succ = d''' + 2 := rfl
      rw [hb2, hb3, hb2'] at hquad
      rw [hb3]
      have hsum_alpha :
          (∑ k ∈ range d''', ((d''' + 3).choose (k + 1 + 1) : ℚ) *
            _root_.bernoulli (k + 1 + 1) * _root_.bernoulli (d''' + 1 - k)) =
          ∑ x ∈ range d''', ((d''' + 3).choose (x + 1 + 1) : ℚ) *
            _root_.bernoulli (x + 1 + 1) * _root_.bernoulli (d''' + 1 - x) := rfl
      rw [hsum_alpha]
      push_cast at hquad ⊢
      linarith
    have hsum_split :
        (∑ r ∈ Icc 1 d''',
          (((d''' + 3).choose (r + 1) : ℚ) * _root_.bernoulli (d''' + 3 - (r + 1))) *
            ((Polynomial.bernoulli (r + 1)).eval (n : ℚ) - _root_.bernoulli (r + 1))) =
        (∑ r ∈ Icc 1 d''',
          (((d''' + 3).choose (r + 1) : ℚ) * _root_.bernoulli (d''' + 3 - (r + 1))) *
            (Polynomial.bernoulli (r + 1)).eval (n : ℚ)) -
        (∑ r ∈ Icc 1 d''',
          (((d''' + 3).choose (r + 1) : ℚ) * _root_.bernoulli (d''' + 3 - (r + 1))) *
            _root_.bernoulli (r + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ mul_sub _ _ _
    have hsub2 : d'''.succ.succ - 2 = d''' := rfl
    have hadd3 : d'''.succ.succ + 1 = d''' + 3 := rfl
    rw [hsub2, hadd3] at hsum_Icc
    rw [hsub2] at hrec_x
    rw [hsub_d, hsub_d1, hsum_Icc, hsum_split, hconst_eval] at hrec_x
    rw [hrange_eval]
    have hx_half : x + 1 / 2 = (n : ℚ) - 1 / 2 := by simp [x]; ring
    rw [hx_half] at hrec_x
    have hd1_ne : ((d''' : ℚ) + 3) ≠ 0 := by positivity
    have hd_ne : ((d''' : ℚ) + 2) ≠ 0 := by positivity
    push_cast at hrec_x ⊢
    field_simp at hrec_x ⊢
    linear_combination hrec_x
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum]
  exact heval_step

/-- **He–Ricci recurrence** for Bernoulli polynomials: for all $m \ge 1$,
$$B_m(X) = \left(X - \frac{1}{2}\right) B_{m-1}(X) -
  \frac{1}{m} \sum_{r=0}^{m-2} \binom{m}{r} B_{m-r} B_r(X).$$ -/
theorem he_ricci_bernoulliPoly_recurrence {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.bernoulli m =
      (X - C (1 / 2 : ℚ)) * Polynomial.bernoulli (m - 1) -
        C ((1 : ℚ) / m) *
          ∑ r ∈ range (m - 1),
            C ((m.choose r : ℚ) * _root_.bernoulli (m - r)) * Polynomial.bernoulli r := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.sub_self, range_zero, sum_empty, mul_zero, sub_zero,
      Polynomial.bernoulli_one, Polynomial.bernoulli_zero, mul_one]
    congr 1
    norm_num
  · by_cases hm2 : m = 2
    · subst hm2
      apply poly_eq_of_eval_natCast_eq
      intro n
      simp only [show 2 - 1 = 1 by rfl, show 2 - 0 = 2 by rfl, range_one, sum_singleton,
        Nat.choose_zero_right, Polynomial.bernoulli_def, sum_range_succ, range_zero, sum_empty,
        zero_add, _root_.bernoulli_one, _root_.bernoulli_two,
        eval_sub, eval_mul, eval_add, eval_X, eval_C, eval_monomial]
      norm_num
      ring
    · obtain ⟨d, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [Nat.succ_eq_add_one] at hm_eq
      have hd2 : 2 ≤ d := by omega
      subst hm_eq
      simpa using he_ricci_of_powerSumPoly_step hd2 (powerSumPoly_recurrence hd2)

/-- Evaluation of the He–Ricci recurrence at any rational point $x \in \mathbb{Q}$ ($m \ge 1$). -/
theorem he_ricci_bernoulliPoly_eval {m : ℕ} (hm : 1 ≤ m) (x : ℚ) :
    (Polynomial.bernoulli m).eval x =
      (x - 1 / 2) * (Polynomial.bernoulli (m - 1)).eval x -
        (1 / (m : ℚ)) *
          ∑ r ∈ range (m - 1),
            ((m.choose r : ℚ) * _root_.bernoulli (m - r)) * (Polynomial.bernoulli r).eval x := by
  have h := congr_arg (Polynomial.eval x) (he_ricci_bernoulliPoly_recurrence hm)
  simpa [eval_finsetSum] using h

/-- Equivalence between the He–Ricci recurrence for Bernoulli polynomials (for all $m \ge 1$)
and the partial-sum recurrence for power-sum polynomials $S_m(X)$ (for all $m \ge 2$). -/
theorem he_ricci_iff_powerSumPoly_recurrence :
    (∀ m : ℕ, 1 ≤ m →
      Polynomial.bernoulli m =
        (X - C (1 / 2 : ℚ)) * Polynomial.bernoulli (m - 1) -
          C ((1 : ℚ) / m) *
            ∑ r ∈ range (m - 1),
              C ((m.choose r : ℚ) * _root_.bernoulli (m - r)) * Polynomial.bernoulli r) ↔
    (∀ m : ℕ, 2 ≤ m →
      powerSumPoly m =
        C ((1 : ℚ) / (m + 1)) *
          (C (m : ℚ) * (X + C (1 / 2 : ℚ)) * powerSumPoly (m - 1) -
            ∑ r ∈ Icc 1 (m - 2),
              C ((m.choose r : ℚ) * _root_.bernoulli (m - r)) * powerSumPoly r)) :=
  ⟨fun hHR m hm ↦ by
     let _ := hHR (m + 1) (by omega)
     exact powerSumPoly_recurrence hm,
   fun hPS m hm ↦ by
     by_cases hm1 : m = 1
     · subst hm1
       exact he_ricci_bernoulliPoly_recurrence (le_refl 1)
     · by_cases hm2 : m = 2
       · subst hm2
         exact he_ricci_bernoulliPoly_recurrence (by omega)
       · obtain ⟨d, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
         rw [Nat.succ_eq_add_one] at hm_eq
         have hd2 : 2 ≤ d := by omega
         subst hm_eq
         simpa using he_ricci_of_powerSumPoly_step hd2 (hPS d hd2)⟩

end Papers.arxiv_2106_14607
