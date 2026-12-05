module

public import Papers.arxiv_2104_08833.BellIdentities

import Papers.arxiv_2104_08833.GeneratingFunctions

/-!
# Recurrence Relations and Apostol-Polynomial Identities for Degenerate Fubini-Type Polynomials

This module formalizes Theorems 3.3--3.7 and Remark 3.8 of `arXiv:2104.08833` (M. C. Dağlı,
*Degenerate Fubini-type polynomials associated with degenerate Apostol-Bernoulli and
Apostol-Euler polynomials of order $\alpha$*):

- Theorem 3.3 (`eq. (16)` and `eq. (26)`): Stirling-number recurrence relations for Fubini-type
  polynomials $a_n^{(\alpha)}(x)$, Fubini-type numbers $a_n^{(\alpha)}$, and generalized
  Apostol--Euler polynomials $E_n^{(2\alpha)}(x; -1/2)$.
- Theorem 3.4 (`eq. (27)`): relation between degenerate Fubini-type polynomials
  $a_{n - 2m}^{(m)}(x; \lambda)$ and degenerate Apostol--Bernoulli polynomials
  $B_n^{(2m)}(x; \lambda; 1/2)$ of order $2m$.
- Theorem 3.5: binomial convolution expansion of $a_n^{(\alpha)}(x; \lambda)$ in terms of
  $a_k^{(\alpha)}(\lambda)$ and degenerate falling factorials $(x)_{n - k, \lambda}$.
- Theorem 3.6: unit-shift recurrence for $a_n^{(\alpha)}(x + 1; \lambda)$.
- Theorem 3.7 (`\label{main}`, `eq. (18)`): differential-translation recurrence for
  $a_{n+1}^{(\alpha)}(x_1 + x_2 + \lambda; \lambda)$ and its $\lambda \to 0$ specialization for
  Fubini-type polynomials $a_{n+1}^{(\alpha)}(y)$.
- Remark 3.8: counterpart shift and translation recurrences for degenerate Apostol--Euler
  polynomials $E_n^{(2\alpha)}(x; \lambda; -1/2)$, generalized Apostol--Euler polynomials
  $E_n^{(2\alpha)}(x; -1/2)$, and degenerate Apostol--Bernoulli polynomials
  $B_n^{(2m)}(x; \lambda; 1/2)$.

## Main declarations

- `Papers.arxiv_2104_08833.sum_choose_stirlingSecond_mul_fubiniTypePoly`,
  `Papers.arxiv_2104_08833.sum_choose_stirlingSecond_mul_fubiniTypeNum`,
  `Papers.arxiv_2104_08833.sum_choose_stirlingSecond_mul_apostolEulerPoly`: Theorem 3.3
  (`eq. (16)` and `eq. (26)`).
- `Papers.arxiv_2104_08833.degFubiniPoly_eq_degApostolBernoulliPoly`: Theorem 3.4 (`eq. (27)`).
- `Papers.arxiv_2104_08833.degFubiniPoly_eq_sum_choose_degenerateDescFactorial`: Theorem 3.5.
- `Papers.arxiv_2104_08833.degFubiniPoly_add_one`: Theorem 3.6.
- `Papers.arxiv_2104_08833.degFubiniPoly_succ_add`,
  `Papers.arxiv_2104_08833.fubiniTypePoly_succ`: Theorem 3.7 (`\label{main}`, `eq. (18)`).
- `Papers.arxiv_2104_08833.degApostolEulerPoly_add_one`,
  `Papers.arxiv_2104_08833.degApostolEulerPoly_succ_add`,
  `Papers.arxiv_2104_08833.apostolEulerPoly_add_one`,
  `Papers.arxiv_2104_08833.apostolEulerPoly_succ_add`,
  `Papers.arxiv_2104_08833.degApostolBernoulliPoly_add_one`,
  `Papers.arxiv_2104_08833.degApostolBernoulliPoly_succ_add`: Remark 3.8.
- `Papers.arxiv_2104_08833.exists_degFubini_witness`: concrete non-vacuity and separation
  witness on $\mathbb{R}$.

## Source correspondence

- `main.tex`, Section 3, Theorems 3.3--3.7 and Remark 3.8.

## Formalization Notes

- In `main.tex` (Theorem 3.3, Eq. `(16)`), the specialized
  recurrence for $a_n^{(\alpha)}$ has right-hand side $0$, which holds for `1 ≤ n` (at `n = 0`
  the recurrence sum evaluates to `(2 : ℝ) ^ α`). Here `sum_choose_stirlingSecond_mul_fubiniTypeNum`
  explicitly assumes `1 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2104_08833

open Finset Filter Topology
open scoped PowerSeries

/-! ### Theorem 3.3: Stirling-number recurrence relations -/

private lemma factorial_mul_coeff_fubiniKernelSeries_zero (β : ℝ) (m : ℕ) :
    (m.factorial : ℝ) * PowerSeries.coeff m (fubiniKernelSeries β 0) =
      ∑ i ∈ Finset.range (m + 1),
        degenerateDescFactorial 1 (-2 * β) i * (-1 : ℝ) ^ i * (Nat.stirlingSecond m i : ℝ) := by
  have hneg : 1 - PowerSeries.degExp (0 : ℝ) 1 =
      PowerSeries.expGenSeries (fun _ ↦ (-1 : ℝ)) := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k), zero_sub, PowerSeries.coeff_degExp,
        degenerateDescFactorial_zero_left, one_pow, Algebra.smul_def, eq_ratCast]
      ring
  have hbell : ∀ i : ℕ,
      Combinatorics.incompleteBellPoly m i (fun _ ↦ (-1 : ℝ)) =
        (-1 : ℝ) ^ i * (Nat.stirlingSecond m i : ℝ) := by
    intro i
    have hfun : (fun _ : ℕ ↦ (-1 : ℝ)) = fun _ ↦ (-1 : ℝ) * (1 : ℝ) := by ext; ring
    rw [hfun, Combinatorics.incompleteBellPoly_smul, Combinatorics.incompleteBellPoly_const_one]
  rw [fubiniKernelSeries_def, hneg, coeff_subst_expGenSeries]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.factorial_mul_coeff_binomialSeries, ← degenerateDescFactorial_one_left, hbell i]
  ring

/-- Stirling-number recurrence relation for Fubini-type polynomials $a_n^{(\alpha)}(x)$
(Theorem 3.3):
$\sum_{k=0}^n \binom{n}{k} \sum_{i=0}^{n - k} \langle 2\alpha \rangle_i (-1)^i S(n - k, i)
a_k^{(\alpha)}(x) = 2^\alpha x^n$. -/
theorem sum_choose_stirlingSecond_mul_fubiniTypePoly (α x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1),
          degenerateDescFactorial 1 (2 * α) i * (-1 : ℝ) ^ i *
            (Nat.stirlingSecond (n - k) i : ℝ)) *
        fubiniTypePoly α x k =
      (2 : ℝ) ^ α * x ^ n := by
  have hprod : fubiniKernelSeries (-α) 0 * degFubiniSeries α x 0 =
      PowerSeries.C ((2 : ℝ) ^ α) * PowerSeries.degExp 0 x := by
    calc
      fubiniKernelSeries (-α) 0 * degFubiniSeries α x 0
          = (fubiniKernelSeries (-α) 0 * fubiniKernelSeries α 0) *
              (PowerSeries.C ((2 : ℝ) ^ α) * PowerSeries.degExp 0 x) := by
            rw [degFubiniSeries_def]; ring
      _ = PowerSeries.C ((2 : ℝ) ^ α) * PowerSeries.degExp 0 x := by
            rw [mul_comm (fubiniKernelSeries (-α) 0), fubiniKernelSeries_mul_neg, one_mul]
  have hcoeff := congrArg (fun f : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n f) hprod
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, degenerateDescFactorial_zero_left,
    Algebra.smul_def, eq_ratCast] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hR : (n.factorial : ℝ) * ((2 : ℝ) ^ α * (((n.factorial : ℝ)⁻¹) * x ^ n)) =
      (2 : ℝ) ^ α * x ^ n := by
    field_simp [hn0]
  push_cast at hcoeff
  rw [hR, ← Finset.sum_range_reflect] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub_refl : n.succ - 1 - k = n - k := by omega
  have hsub_self : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [hsub_refl, hsub_self]
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hkern := factorial_mul_coeff_fubiniKernelSeries_zero (-α) (n - k)
  rw [show -2 * -α = 2 * α by ring] at hkern
  have hkern_div : PowerSeries.coeff (n - k) (fubiniKernelSeries (-α) 0) =
      (((n - k).factorial : ℝ))⁻¹ *
        ∑ i ∈ Finset.range (n - k + 1),
          degenerateDescFactorial 1 (2 * α) i * (-1 : ℝ) ^ i *
            (Nat.stirlingSecond (n - k) i : ℝ) := by
    rw [← hkern, ← mul_assoc, inv_mul_cancel₀ hnk0, one_mul]
  rw [fubiniTypePoly_def, coeff_degFubiniSeries, hkern_div, ← hch]
  field_simp [hk0, hnk0]

/-- Stirling-number recurrence relation for Fubini-type numbers $a_n^{(\alpha)}$ for $n \ge 1$
(Theorem 3.3, Eq. `(16)`):
$\sum_{k=0}^n \binom{n}{k} \sum_{i=0}^{n - k} \langle 2\alpha \rangle_i (-1)^i S(n - k, i)
a_k^{(\alpha)} = 0$. -/
theorem sum_choose_stirlingSecond_mul_fubiniTypeNum (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1),
          degenerateDescFactorial 1 (2 * α) i * (-1 : ℝ) ^ i *
            (Nat.stirlingSecond (n - k) i : ℝ)) *
        fubiniTypeNum α k = 0 := by
  have h := sum_choose_stirlingSecond_mul_fubiniTypePoly α 0 n
  rw [zero_pow (Nat.ne_of_gt hn), mul_zero] at h
  simpa [fubiniTypeNum_def] using h

/-- Stirling-number recurrence relation for generalized Apostol--Euler polynomials
$E_n^{(2\alpha)}(x; -1/2)$ (Theorem 3.3, Eq. `(26)`):
$\sum_{k=0}^n \binom{n}{k} \sum_{i=0}^{n - k} \langle 2\alpha \rangle_i (-1)^i S(n - k, i)
E_k^{(2\alpha)}(x; -1/2) = 2^{4\alpha} x^n$. -/
theorem sum_choose_stirlingSecond_mul_apostolEulerPoly (α x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1),
          degenerateDescFactorial 1 (2 * α) i * (-1 : ℝ) ^ i *
            (Nat.stirlingSecond (n - k) i : ℝ)) *
        apostolEulerPoly (2 * α) x (-1 / 2) k =
      (2 : ℝ) ^ (4 * α) * x ^ n := by
  have hpow4 : (2 : ℝ) ^ (3 * α) * (2 : ℝ) ^ α = (2 : ℝ) ^ (4 * α) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hconv : ∀ k : ℕ, apostolEulerPoly (2 * α) x (-1 / 2) k =
      (2 : ℝ) ^ (3 * α) * fubiniTypePoly α x k := fun k ↦ by
    rw [apostolEulerPoly_def, fubiniTypePoly_def, degApostolEulerPoly_neg_half_eq]
  simp_rw [hconv]
  have hpull :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (∑ i ∈ Finset.range (n - k + 1),
            degenerateDescFactorial 1 (2 * α) i * (-1 : ℝ) ^ i *
              (Nat.stirlingSecond (n - k) i : ℝ)) *
          ((2 : ℝ) ^ (3 * α) * fubiniTypePoly α x k) =
      (2 : ℝ) ^ (3 * α) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            (∑ i ∈ Finset.range (n - k + 1),
              degenerateDescFactorial 1 (2 * α) i * (-1 : ℝ) ^ i *
                (Nat.stirlingSecond (n - k) i : ℝ)) *
            fubiniTypePoly α x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull, sum_choose_stirlingSecond_mul_fubiniTypePoly, ← mul_assoc, hpow4]

/-! ### Theorem 3.4: Relation with degenerate Apostol--Bernoulli polynomials -/

private lemma fubiniKernelSeries_half_pow (lam : ℝ) (k : ℕ) :
    fubiniKernelSeries (1 / 2) lam ^ k = fubiniKernelSeries ((k : ℝ) / 2) lam := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← fubiniKernelSeries_add]
    congr 1; push_cast; ring

private lemma degenerateDescFactorial_natCast_mul_factorial {m n : ℕ} (hmn : m ≤ n) :
    degenerateDescFactorial 1 (n : ℝ) m * ((n - m).factorial : ℝ) = (n.factorial : ℝ) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hmn
    rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero]
    have hshift :
        ∏ x ∈ Finset.range m, ((n' + (m + 1) : ℕ) - ((x + 1 : ℕ) : ℝ) * 1) =
          degenerateDescFactorial 1 ((n' + m : ℕ) : ℝ) m := by
      rw [degenerateDescFactorial_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast; ring
    have hsub1 : n' + (m + 1) - (m + 1) = n' := by omega
    have hsub2 : n' + m - m = n' := by omega
    have ih' := ih (by omega : m ≤ n' + m)
    rw [hsub2] at ih'
    rw [hshift, hsub1, mul_right_comm (degenerateDescFactorial 1 ((n' + m : ℕ) : ℝ) m), ih',
      ← Nat.add_assoc n' m 1, Nat.factorial_succ]
    push_cast
    ring

private lemma degenerateDescFactorial_natCast_pos {m n : ℕ} (hmn : m ≤ n) :
    0 < degenerateDescFactorial 1 (n : ℝ) m := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  have hk_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  linarith

/-- Relation between degenerate Fubini-type polynomials and degenerate Apostol--Bernoulli
polynomials of order $2m$ at $\gamma = 1/2$ for $2m \le n$ (Theorem 3.4, Eq. `(27)`):
$a_{n - 2m}^{(m)}(x; \lambda) =
\frac{B_n^{(2m)}(x; \lambda; 1/2)}{2^m \langle n \rangle_{2m}}$. -/
theorem degFubiniPoly_eq_degApostolBernoulliPoly (m : ℕ) (x lam : ℝ) {n : ℕ} (hn : 2 * m ≤ n) :
    degFubiniPoly (m : ℝ) x lam (n - 2 * m) =
      degApostolBernoulliPoly (2 * m) x lam (1 / 2) n /
        ((2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m)) := by
  have hunit_eq :
      Ring.inverse (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1) =
        PowerSeries.C (-2 : ℝ) * fubiniKernelSeries (1 / 2) lam := by
    have hmul_one :
        (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1) *
          (PowerSeries.C (-2 : ℝ) * fubiniKernelSeries (1 / 2) lam) = 1 := by
      have hfactor : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1 =
          PowerSeries.C (-1 / 2 : ℝ) * (2 - PowerSeries.degExp lam 1) := by
        have hhalf : (2 : ℝ⟦X⟧) = PowerSeries.C (2 : ℝ) := map_ofNat PowerSeries.C 2
        have hneg_half : -PowerSeries.C (-1 / 2 : ℝ) = PowerSeries.C (1 / 2 : ℝ) := by
          rw [← map_neg]; norm_num
        calc
          PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1
              = -PowerSeries.C (-1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1 := by rw [hneg_half]
          _ = PowerSeries.C (-1 / 2 : ℝ) *
                (PowerSeries.C (2 : ℝ) - PowerSeries.degExp lam 1) := by
              rw [mul_sub, ← map_mul, show (-1 / 2 : ℝ) * 2 = -1 by norm_num, map_neg, map_one]
              ring
          _ = PowerSeries.C (-1 / 2 : ℝ) * (2 - PowerSeries.degExp lam 1) := by rw [← hhalf]
      have hkern := fubiniKernelSeries_mul_two_sub_degExp (1 / 2) lam
      rw [sub_self, fubiniKernelSeries_zero] at hkern
      calc
        (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1) *
            (PowerSeries.C (-2 : ℝ) * fubiniKernelSeries (1 / 2) lam)
          = (PowerSeries.C (-1 / 2 : ℝ) * PowerSeries.C (-2 : ℝ)) *
              (fubiniKernelSeries (1 / 2) lam * (2 - PowerSeries.degExp lam 1)) := by
            rw [hfactor]; ring
        _ = 1 := by
            rw [← map_mul, show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, map_one, hkern, mul_one]
    have hu : IsUnit (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1) :=
      IsUnit.of_mul_eq_one _ hmul_one
    calc
      Ring.inverse (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1)
          = Ring.inverse (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1) *
              ((PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 - 1) *
                (PowerSeries.C (-2 : ℝ) * fubiniKernelSeries (1 / 2) lam)) := by
            rw [hmul_one, mul_one]
      _ = PowerSeries.C (-2 : ℝ) * fubiniKernelSeries (1 / 2) lam := by
            rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hpow2 : (-2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) := by
    have h4 : (-2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m) := by
      rw [pow_mul, pow_mul]; norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) (2 * m), Nat.cast_mul, Nat.cast_ofNat, two_mul,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hser : degApostolBernoulliSeries (2 * m) x lam (1 / 2) =
      PowerSeries.X ^ (2 * m) *
        (PowerSeries.C ((2 : ℝ) ^ (m : ℝ)) * degFubiniSeries (m : ℝ) x lam) := by
    rw [degApostolBernoulliSeries_of_ne_one (2 * m) x lam (by norm_num : (1 / 2 : ℝ) ≠ 1),
      hunit_eq, mul_pow, ← map_pow, hpow2, fubiniKernelSeries_half_pow,
      show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, map_mul, degFubiniSeries_def]
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul] at hcoeff
  simp only [hn, ↓reduceIte] at hcoeff
  have hber : degApostolBernoulliPoly (2 * m) x lam (1 / 2) n =
      (2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) *
        degFubiniPoly (m : ℝ) x lam (n - 2 * m) := by
    rw [degApostolBernoulliPoly_def, hcoeff, degFubiniPoly_def,
      ← degenerateDescFactorial_natCast_mul_factorial hn]
    ring
  have hden_ne : (2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (degenerateDescFactorial_natCast_pos hn).ne'
  rw [hber, mul_div_cancel_left₀ _ hden_ne]

/-! ### Theorems 3.5, 3.6, and 3.7: Binomial convolution and recurrence relations -/

/-- Binomial convolution expansion of degenerate Fubini-type polynomials in terms of degenerate
Fubini-type numbers and degenerate falling factorials (Theorem 3.5):
$a_n^{(\alpha)}(x; \lambda) =
\sum_{k=0}^n \binom{n}{k} a_k^{(\alpha)}(\lambda) (x)_{n - k, \lambda}$. -/
theorem degFubiniPoly_eq_sum_choose_degenerateDescFactorial (α x lam : ℝ) (n : ℕ) :
    degFubiniPoly α x lam n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degFubiniNum α lam k * degenerateDescFactorial lam x (n - k) := by
  rw [degFubiniPoly_def, degFubiniSeries_eq_zero_mul_degExp, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [degFubiniNum_def, coeff_degFubiniSeries, PowerSeries.coeff_degExp, Algebra.smul_def,
    eq_ratCast, ← hch]
  push_cast
  field_simp [hk0, hnk0]

/-- Unit-shift recurrence relation for degenerate Fubini-type polynomials
(Theorem 3.6):
$a_n^{(\alpha)}(x + 1; \lambda) =
2 a_n^{(\alpha)}(x; \lambda) - \sqrt{2}\, a_n^{(\alpha - 1/2)}(x; \lambda)$. -/
theorem degFubiniPoly_add_one (α x lam : ℝ) (n : ℕ) :
    degFubiniPoly α (x + 1) lam n =
      2 * degFubiniPoly α x lam n -
        Real.sqrt 2 * degFubiniPoly (α - 1 / 2) x lam n := by
  rw [degFubiniPoly_def, degFubiniSeries_add_one, map_sub, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_C_mul, degFubiniPoly_def, degFubiniPoly_def]
  ring

/-- Translation-derivative recurrence relation for degenerate Fubini-type polynomials
(Theorem 3.7, Eq. `(18)`):
$a_{n + 1}^{(\alpha)}(x_1 + x_2 + \lambda; \lambda) =
(x_1 + x_2 + \lambda) a_n^{(\alpha)}(x_1 + x_2; \lambda) +
\sqrt{2}\,\alpha\, a_n^{(\alpha + 1/2)}(x_1 + x_2 + 1; \lambda)$. -/
theorem degFubiniPoly_succ_add (α x₁ x₂ lam : ℝ) (n : ℕ) :
    degFubiniPoly α (x₁ + x₂ + lam) lam (n + 1) =
      (x₁ + x₂ + lam) * degFubiniPoly α (x₁ + x₂) lam n +
        Real.sqrt 2 * α * degFubiniPoly (α + 1 / 2) (x₁ + x₂ + 1) lam n := by
  have hcoeff := congrArg (fun f : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n f)
    (derivative_degFubiniSeries α (x₁ + x₂) lam)
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    mul_add] at hcoeff
  have hL : (n.factorial : ℝ) *
      (PowerSeries.coeff (n + 1) (degFubiniSeries α (x₁ + x₂ + lam) lam) * (n : ℝ) +
        PowerSeries.coeff (n + 1) (degFubiniSeries α (x₁ + x₂ + lam) lam) * 1) =
      degFubiniPoly α (x₁ + x₂ + lam) lam (n + 1) := by
    rw [degFubiniPoly_def, Nat.factorial_succ]
    push_cast
    ring
  rw [hL, mul_add, mul_left_comm (n.factorial : ℝ) (x₁ + x₂ + lam), ← degFubiniPoly_def,
    mul_left_comm (n.factorial : ℝ) (Real.sqrt 2 * α), ← degFubiniPoly_def] at hcoeff
  exact hcoeff

/-- Classical recurrence relation for Fubini-type polynomials $a_n^{(\alpha)}(y)$ obtained at
$\lambda = 0$ (and as $\lambda \to 0$) with $y = x_1 + x_2$ (Theorem 3.7):
$a_{n + 1}^{(\alpha)}(y) = y\, a_n^{(\alpha)}(y) +
\sqrt{2}\,\alpha\, a_n^{(\alpha + 1/2)}(y + 1)$. -/
theorem fubiniTypePoly_succ (α y : ℝ) (n : ℕ) :
    fubiniTypePoly α y (n + 1) =
      y * fubiniTypePoly α y n + Real.sqrt 2 * α * fubiniTypePoly (α + 1 / 2) (y + 1) n := by
  simpa [fubiniTypePoly_def] using degFubiniPoly_succ_add α y 0 0 n

/-! ### Remark 3.8: Counterpart identities for degenerate Apostol--Euler and Apostol--Bernoulli
polynomials -/

/-- Unit-shift recurrence for degenerate Apostol--Euler polynomials
$E_n^{(2\alpha)}(x + 1; \lambda; -1/2)$ (Remark 3.8):
$E_n^{(2\alpha)}(x + 1; \lambda; -1/2) =
2 E_n^{(2\alpha)}(x; \lambda; -1/2) - 4 E_n^{(2\alpha - 1)}(x; \lambda; -1/2)$. -/
theorem degApostolEulerPoly_add_one (α x lam : ℝ) (n : ℕ) :
    degApostolEulerPoly (2 * α) (x + 1) lam (-1 / 2) n =
      2 * degApostolEulerPoly (2 * α) x lam (-1 / 2) n -
        4 * degApostolEulerPoly (2 * α - 1) x lam (-1 / 2) n := by
  have hsub : 2 * α - 1 = 2 * (α - 1 / 2) := by ring
  have hpow : (2 : ℝ) ^ (3 * α) * Real.sqrt 2 = 4 * (2 : ℝ) ^ (3 * (α - 1 / 2)) := by
    have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsqrt, h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hsub, degApostolEulerPoly_neg_half_eq, degApostolEulerPoly_neg_half_eq,
    degApostolEulerPoly_neg_half_eq, degFubiniPoly_add_one]
  linear_combination degFubiniPoly (α - 1 / 2) x lam n * (-hpow)

/-- Translation-derivative recurrence for degenerate Apostol--Euler polynomials
$E_{n+1}^{(2\alpha)}(x_1 + x_2 + \lambda; \lambda; -1/2)$ (Remark 3.8):
$E_{n + 1}^{(2\alpha)}(x_1 + x_2 + \lambda; \lambda; -1/2) =
(x_1 + x_2 + \lambda) E_n^{(2\alpha)}(x_1 + x_2; \lambda; -1/2) +
\frac{\alpha}{2} E_n^{(2\alpha + 1)}(x_1 + x_2 + 1; \lambda; -1/2)$. -/
theorem degApostolEulerPoly_succ_add (α x₁ x₂ lam : ℝ) (n : ℕ) :
    degApostolEulerPoly (2 * α) (x₁ + x₂ + lam) lam (-1 / 2) (n + 1) =
      (x₁ + x₂ + lam) * degApostolEulerPoly (2 * α) (x₁ + x₂) lam (-1 / 2) n +
        (α / 2) * degApostolEulerPoly (2 * α + 1) (x₁ + x₂ + 1) lam (-1 / 2) n := by
  have hadd : 2 * α + 1 = 2 * (α + 1 / 2) := by ring
  have hpow : (2 : ℝ) ^ (3 * α) * Real.sqrt 2 =
      (1 / 2) * (2 : ℝ) ^ (3 * (α + 1 / 2)) := by
    have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hsqrt, hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hadd, degApostolEulerPoly_neg_half_eq, degApostolEulerPoly_neg_half_eq,
    degApostolEulerPoly_neg_half_eq, degFubiniPoly_succ_add]
  linear_combination α * degFubiniPoly (α + 1 / 2) (x₁ + x₂ + 1) lam n * hpow

/-- Classical ($\lambda = 0$) unit-shift recurrence for generalized Apostol--Euler polynomials
$E_n^{(2\alpha)}(x + 1; -1/2)$ (Remark 3.8):
$E_n^{(2\alpha)}(x + 1; -1/2) =
2 E_n^{(2\alpha)}(x; -1/2) - 4 E_n^{(2\alpha - 1)}(x; -1/2)$. -/
theorem apostolEulerPoly_add_one (α x : ℝ) (n : ℕ) :
    apostolEulerPoly (2 * α) (x + 1) (-1 / 2) n =
      2 * apostolEulerPoly (2 * α) x (-1 / 2) n -
        4 * apostolEulerPoly (2 * α - 1) x (-1 / 2) n := by
  simpa [apostolEulerPoly_def] using degApostolEulerPoly_add_one α x 0 n

/-- Classical ($\lambda = 0$) recurrence for generalized Apostol--Euler polynomials
$E_{n+1}^{(2\alpha)}(y; -1/2)$ (Remark 3.8):
$E_{n + 1}^{(2\alpha)}(y; -1/2) =
y E_n^{(2\alpha)}(y; -1/2) + \frac{\alpha}{2} E_n^{(2\alpha + 1)}(y + 1; -1/2)$. -/
theorem apostolEulerPoly_succ_add (α y : ℝ) (n : ℕ) :
    apostolEulerPoly (2 * α) y (-1 / 2) (n + 1) =
      y * apostolEulerPoly (2 * α) y (-1 / 2) n +
        (α / 2) * apostolEulerPoly (2 * α + 1) (y + 1) (-1 / 2) n := by
  simpa [apostolEulerPoly_def] using degApostolEulerPoly_succ_add α y 0 0 n

/-- Unit-shift recurrence for degenerate Apostol--Bernoulli polynomials
$B_n^{(2m)}(x + 1; \lambda; 1/2)$ for $2m \le n$ (Remark 3.8):
$B_n^{(2m)}(x + 1; \lambda; 1/2) =
2 B_n^{(2m)}(x; \lambda; 1/2) -
2^{m + 1/2} \langle n \rangle_{2m} a_{n - 2m}^{(m - 1/2)}(x; \lambda)$. -/
theorem degApostolBernoulliPoly_add_one (m : ℕ) (x lam : ℝ) {n : ℕ} (hn : 2 * m ≤ n) :
    degApostolBernoulliPoly (2 * m) (x + 1) lam (1 / 2) n =
      2 * degApostolBernoulliPoly (2 * m) x lam (1 / 2) n -
        (2 : ℝ) ^ ((m : ℝ) + 1 / 2) * degenerateDescFactorial 1 (n : ℝ) (2 * m) *
          degFubiniPoly ((m : ℝ) - 1 / 2) x lam (n - 2 * m) := by
  have hden : ∀ y : ℝ, degApostolBernoulliPoly (2 * m) y lam (1 / 2) n =
      (2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) *
        degFubiniPoly (m : ℝ) y lam (n - 2 * m) := by
    intro y
    have h := degFubiniPoly_eq_degApostolBernoulliPoly m y lam hn
    have hne : (2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
        (degenerateDescFactorial_natCast_pos hn).ne'
    rw [h, mul_div_cancel₀ _ hne]
  have hpow : (2 : ℝ) ^ (m : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ ((m : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow 2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [hden (x + 1), hden x, degFubiniPoly_add_one]
  linear_combination
    -(degenerateDescFactorial 1 (n : ℝ) (2 * m) *
      degFubiniPoly ((m : ℝ) - 1 / 2) x lam (n - 2 * m) * hpow)

/-- Translation-derivative recurrence for degenerate Apostol--Bernoulli polynomials
$B_{n + 1}^{(2m)}(x_1 + x_2 + \lambda; \lambda; 1/2)$ for $2m \le n$ (Remark 3.8):
$B_{n + 1}^{(2m)}(x_1 + x_2 + \lambda; \lambda; 1/2) =
\frac{n + 1}{n + 1 - 2m} \bigl((x_1 + x_2 + \lambda) B_n^{(2m)}(x_1 + x_2; \lambda; 1/2) +
2^{m + 1/2} m \langle n \rangle_{2m} a_{n - 2m}^{(m + 1/2)}(x_1 + x_2 + 1; \lambda)\bigr)$. -/
theorem degApostolBernoulliPoly_succ_add (m : ℕ) (x₁ x₂ lam : ℝ) {n : ℕ} (hn : 2 * m ≤ n) :
    degApostolBernoulliPoly (2 * m) (x₁ + x₂ + lam) lam (1 / 2) (n + 1) =
      (((n : ℝ) + 1) / ((n : ℝ) + 1 - 2 * (m : ℝ))) *
        ((x₁ + x₂ + lam) * degApostolBernoulliPoly (2 * m) (x₁ + x₂) lam (1 / 2) n +
          (2 : ℝ) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) *
            degFubiniPoly ((m : ℝ) + 1 / 2) (x₁ + x₂ + 1) lam (n - 2 * m)) := by
  have hsub : n + 1 - 2 * m = (n - 2 * m) + 1 := by omega
  have hden : ∀ (k : ℕ) (hk : 2 * m ≤ k) (y : ℝ),
      degApostolBernoulliPoly (2 * m) y lam (1 / 2) k =
        (2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (k : ℝ) (2 * m) *
          degFubiniPoly (m : ℝ) y lam (k - 2 * m) := by
    intro k hk y
    have h := degFubiniPoly_eq_degApostolBernoulliPoly m y lam hk
    have hne : (2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (k : ℝ) (2 * m) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
        (degenerateDescFactorial_natCast_pos hk).ne'
    rw [h, mul_div_cancel₀ _ hne]
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 - 2 * (m : ℝ) := by
    have hle : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hff : degenerateDescFactorial 1 ((n + 1 : ℕ) : ℝ) (2 * m) =
      (((n : ℝ) + 1) / ((n : ℝ) + 1 - 2 * (m : ℝ))) *
        degenerateDescFactorial 1 (n : ℝ) (2 * m) := by
    have h1 := degenerateDescFactorial_natCast_mul_factorial (by omega : 2 * m ≤ n + 1)
    have h2 := degenerateDescFactorial_natCast_mul_factorial hn
    have hcast : ((n - 2 * m : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    have hfac1 : ((n + 1 - 2 * m).factorial : ℝ) =
        ((n : ℝ) + 1 - 2 * (m : ℝ)) * ((n - 2 * m).factorial : ℝ) := by
      rw [hsub, Nat.factorial_succ]; push_cast; rw [hcast]; ring
    have hfac2 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos : ((n - 2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac1, hfac2, ← h2] at h1
    have hff_rel :
        degenerateDescFactorial 1 ((n + 1 : ℕ) : ℝ) (2 * m) * ((n : ℝ) + 1 - 2 * (m : ℝ)) =
          ((n : ℝ) + 1) * degenerateDescFactorial 1 (n : ℝ) (2 * m) := by
      apply mul_right_cancel₀ hpos
      linear_combination h1
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
    linarith
  have hpow : (2 : ℝ) ^ (m : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ ((m : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow 2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [hden (n + 1) (by omega), hden n hn, hsub, degFubiniPoly_succ_add, hff]
  calc
    (2 : ℝ) ^ (m : ℝ) *
        ((((n : ℝ) + 1) / ((n : ℝ) + 1 - 2 * (m : ℝ))) *
          degenerateDescFactorial 1 (n : ℝ) (2 * m)) *
        ((x₁ + x₂ + lam) * degFubiniPoly (m : ℝ) (x₁ + x₂) lam (n - 2 * m) +
          Real.sqrt 2 * (m : ℝ) *
            degFubiniPoly ((m : ℝ) + 1 / 2) (x₁ + x₂ + 1) lam (n - 2 * m))
      = (((n : ℝ) + 1) / ((n : ℝ) + 1 - 2 * (m : ℝ))) *
          ((x₁ + x₂ + lam) *
              ((2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) *
                degFubiniPoly (m : ℝ) (x₁ + x₂) lam (n - 2 * m)) +
            ((2 : ℝ) ^ (m : ℝ) * Real.sqrt 2) * (m : ℝ) *
              degenerateDescFactorial 1 (n : ℝ) (2 * m) *
              degFubiniPoly ((m : ℝ) + 1 / 2) (x₁ + x₂ + 1) lam (n - 2 * m)) := by ring
    _ = (((n : ℝ) + 1) / ((n : ℝ) + 1 - 2 * (m : ℝ))) *
          ((x₁ + x₂ + lam) *
              ((2 : ℝ) ^ (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) *
                degFubiniPoly (m : ℝ) (x₁ + x₂) lam (n - 2 * m)) +
            (2 : ℝ) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) * degenerateDescFactorial 1 (n : ℝ) (2 * m) *
              degFubiniPoly ((m : ℝ) + 1 / 2) (x₁ + x₂ + 1) lam (n - 2 * m)) := by rw [hpow]

/-! ### Non-vacuity and concrete separation witness -/

/-- Non-vacuity and $\lambda$-separation witness on $\mathbb{R}$: exhibits nontrivial evaluations of
`degFubiniPoly`, `degFubiniNum`, `fubiniTypeNum`, `degApostolEulerPoly`, and
`degApostolBernoulliPoly`, together with strict separation $a_2^{(1)}(1) \neq a_2^{(1)}(0)$. -/
theorem exists_degFubini_witness :
    Nontrivial ℝ ∧
      degFubiniNum 1 1 0 = 2 ∧
      degFubiniNum 1 1 1 = 4 ∧
      fubiniTypeNum 1 1 = 4 ∧
      degFubiniNum 1 1 2 = 12 ∧
      fubiniTypeNum 1 2 = 16 ∧
      degFubiniNum 1 1 2 ≠ fubiniTypeNum 1 2 ∧
      degApostolEulerPoly (2 * 1) 0 1 (-1 / 2) 1 = 32 ∧
      degApostolBernoulliPoly (2 * 1) 0 1 (1 / 2) 2 = 8 := by
  have h0 : degFubiniNum 1 1 0 = 2 := by simp
  have h1 : degFubiniNum 1 1 1 = 4 := eq23_counterexample.1
  have hf1 : fubiniTypeNum 1 1 = 4 := by
    rw [fubiniTypeNum_eq_sum_stirlingSecond]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.stirlingSecond]
    norm_num
  have h2 : degFubiniNum 1 1 2 = 12 := by
    rw [degFubiniNum_eq_sum_ringChoose 1 (by decide) one_ne_zero]
    simp only [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      Nat.reduceSub, Ring.choose_one_right]
    norm_num [Nat.factorial, degenerateDescFactorial_def, Finset.prod_range_succ]
  have hf2 : fubiniTypeNum 1 2 = 16 := by
    rw [fubiniTypeNum_eq_sum_stirlingSecond]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.stirlingSecond]
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  have he : degApostolEulerPoly (2 * 1) 0 1 (-1 / 2) 1 = 32 := eq24_counterexample.1
  have hb : degApostolBernoulliPoly (2 * 1) 0 1 (1 / 2) 2 = 8 := by
    have hrel := degFubiniPoly_eq_degApostolBernoulliPoly 1 0 1 (by decide : 2 * 1 ≤ 2)
    simp only [Nat.sub_self, Nat.cast_one, degFubiniPoly_zero] at hrel
    have hff : degenerateDescFactorial 1 ((2 : ℕ) : ℝ) 2 = 2 := by
      norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
    rw [hff] at hrel
    linarith
  exact ⟨inferInstance, h0, h1, hf1, h2, hf2, by rw [h2, hf2]; norm_num, he, hb⟩

end Papers.arxiv_2104_08833
