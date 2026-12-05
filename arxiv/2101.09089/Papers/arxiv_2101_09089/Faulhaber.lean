module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Recurrent Sums and
   Partition Identities", arXiv:2101.09089 (v1), https://arxiv.org/abs/2101.09089, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.167-199. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2101_09089.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_09089.Reduction

/-!
# Recurrent Faulhaber Formula

This module formalizes Section 4.5.1 ("Recurrent Faulhaber Formula") of Roudy El Haddad,
*Recurrent Sums and Partition Identities* (`arXiv:2101.09089v1`): Faulhaber's formula for power
sums over Bernoulli numbers of the first kind, the recurrent Faulhaber formula expressing
equal-sequence recurrent sums of $N^p$ via integer partitions and Bernoulli numbers, its
specialization to $p = 1$, and the particular cases and worked examples for $m = 2$ and $m = 3$.

## Main declarations

- `Papers.arxiv_2101_09089.faulhaber_formula`,
  `Papers.arxiv_2101_09089.faulhaber_formula_div`: Faulhaber's formula in both division-free
  form (valid for all $n, p \in \mathbb{N}$) and factored $B_j / n^j$ form (for $1 \le n$).
- `Papers.arxiv_2101_09089.recurrent_faulhaber_powerSum`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_bernoulli`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_bernoulli_div`: the recurrent Faulhaber formula
  expressing $\hat{R}_{m, 1, n}(N \mapsto N^p)$ in terms of power sums and Bernoulli numbers.
- `Papers.arxiv_2101_09089.recurrent_faulhaber_one_powerSum`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_one_bernoulli`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_one_bernoulli_div`: specialization to $p = 1$.
- `Papers.arxiv_2101_09089.recurrent_faulhaber_two_powerSum`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_two_bernoulli`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_two_bernoulli_div`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_two_one`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_two_two`: order-2 formulas and closed forms for
  $p = 1$ and $p = 2$.
- `Papers.arxiv_2101_09089.recurrent_faulhaber_three_powerSum`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_three_one`,
  `Papers.arxiv_2101_09089.recurrent_faulhaber_three_one_factored`: order-3 power-sum formula
  and closed forms for $p = 1$.

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`):
  - Section 4.5.1, Faulhaber's formula Eq. (L1282–1285)
  - Theorem 4.3 (``, L1292–1305)
  - Corollary 4.3 (``, L1307–1317)
  - Particular case $m = 2$ (L1320–1328) and Examples 4.6–4.7 ($p = 1$ L1329–1335, $p = 2$
    L1336–1342)
  - Particular case $m = 3$ (L1343–1349, with $a_N = N^p$) and Example 4.8 ($p = 1$, L1350–1357)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09089

/-! ### Faulhaber's formula -/

/-- Faulhaber's formula for power sums over a field of characteristic zero, expressed in
division-free polynomial form in $n$ using Bernoulli numbers of the first kind ($B_1 = -1/2$):
$\sum_{N=1}^n N^p = \frac{1}{p+1} \sum_{j=0}^p (-1)^j \binom{p+1}{j} B_j n^{p+1-j}$. -/
theorem faulhaber_formula {R : Type*} [Field R] [CharZero R] (n p : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) =
      (1 / ((p : R) + 1)) *
        ∑ j ∈ Finset.range (p + 1),
          (-1 : R) ^ j * ((p + 1).choose j : R) * (bernoulli j : R) * (n : R) ^ (p + 1 - j) := by
  have hq := congrArg (Rat.castHom R) (sum_Ico_pow n p)
  simp only [map_sum, map_div₀, map_mul, map_pow, map_add, map_natCast, map_one,
    Rat.coe_castHom] at hq
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp
  rw [hIcc, hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bernoulli'_eq_bernoulli, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  ring

/-- Factored form of Faulhaber's formula for $n \ge 1$:
$\sum_{N=1}^n N^p = \frac{n^{p+1}}{p+1} \sum_{j=0}^p (-1)^j \binom{p+1}{j} \frac{B_j}{n^j}$. -/
theorem faulhaber_formula_div {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) =
      ((n : R) ^ (p + 1) / ((p : R) + 1)) *
        ∑ j ∈ Finset.range (p + 1),
          (-1 : R) ^ j * ((p + 1).choose j : R) * ((bernoulli j : R) / (n : R) ^ j) := by
  rw [faulhaber_formula n p,
    show (n : R) ^ (p + 1) / ((p : R) + 1) = (1 / ((p : R) + 1)) * (n : R) ^ (p + 1) by ring,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  have hnR : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ p + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
  have hpow : (n : R) ^ (p + 1) = (n : R) ^ (p + 1 - j) * (n : R) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjle]
  have hnj : (n : R) ^ j ≠ 0 := pow_ne_zero j hnR
  calc
    (-1 : R) ^ j * ((p + 1).choose j : R) * (bernoulli j : R) * (n : R) ^ (p + 1 - j)
      = (-1 : R) ^ j * ((p + 1).choose j : R) * (bernoulli j : R) * (n : R) ^ (p + 1 - j) *
          ((n : R) ^ j / (n : R) ^ j) := by rw [div_self hnj, mul_one]
    _ = (n : R) ^ (p + 1 - j) * (n : R) ^ j *
          ((-1 : R) ^ j * ((p + 1).choose j : R) * ((bernoulli j : R) / (n : R) ^ j)) := by ring
    _ = (n : R) ^ (p + 1) *
          ((-1 : R) ^ j * ((p + 1).choose j : R) * ((bernoulli j : R) / (n : R) ^ j)) := by
        rw [← hpow]

/-! ### Recurrent Faulhaber formula -/

/-- Power-sum partition representation of the equal-sequence recurrent sum of $N^p$:
$\sum_{N_m=1}^n \cdots \sum_{N_1=1}^{N_2} N_m^p \cdots N_1^p =
\sum_{q \vdash m} \prod_{i=1}^m \frac{1}{y_i!\, i^{y_i}} (\sum_{N=1}^n N^{ip})^{y_i}$. -/
theorem recurrent_faulhaber_powerSum {R : Type*} [Field R] [CharZero R] (m n p : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ p) m 1 n =
      ∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : R) * (i : R) ^ q.parts.count i)) *
            (∑ N ∈ Finset.Icc 1 n, (N : R) ^ (i * p)) ^ q.parts.count i := by
  rw [reduction_theorem_one (fun N : ℕ ↦ (N : R) ^ p) m n]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hsum : (∑ N ∈ Finset.Icc 1 n, ((N : R) ^ p) ^ i) =
      ∑ N ∈ Finset.Icc 1 n, (N : R) ^ (i * p) :=
    Finset.sum_congr rfl fun N _ ↦ by rw [← pow_mul, mul_comm]
  rw [hsum, mul_pow, one_div_pow, ← mul_assoc, one_div_mul_one_div]

/-- Recurrent Faulhaber formula in division-free polynomial form, valid for all
$m, n, p \in \mathbb{N}$: each power sum $\sum_{N=1}^n N^{ip}$ in the partition expansion is
evaluated via Faulhaber's formula with Bernoulli numbers of the first kind. -/
theorem recurrent_faulhaber_bernoulli {R : Type*} [Field R] [CharZero R] (m n p : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ p) m 1 n =
      ∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : R) * (i : R) ^ q.parts.count i)) *
            ((1 / ((i * p : R) + 1)) *
              ∑ j ∈ Finset.range (i * p + 1),
                (-1 : R) ^ j * ((i * p + 1).choose j : R) *
                  (bernoulli j : R) * (n : R) ^ (i * p + 1 - j)) ^ q.parts.count i := by
  rw [recurrent_faulhaber_powerSum m n p]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [faulhaber_formula n (i * p), Nat.cast_mul]

/-- Recurrent Faulhaber formula in factored $B_j / n^j$ form for $n \ge 1$. -/
theorem recurrent_faulhaber_bernoulli_div {R : Type*} [Field R] [CharZero R]
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ p) m 1 n =
      ∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : R) * (i : R) ^ q.parts.count i)) *
            (((n : R) ^ (i * p + 1) / ((i * p : R) + 1)) *
              ∑ j ∈ Finset.range (i * p + 1),
                (-1 : R) ^ j * ((i * p + 1).choose j : R) *
                  ((bernoulli j : R) / (n : R) ^ j)) ^ q.parts.count i := by
  rw [recurrent_faulhaber_powerSum m n p]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [faulhaber_formula_div hn (i * p), Nat.cast_mul]

/-! ### Specialization to `p = 1` -/

/-- Power-sum partition representation of the equal-sequence recurrent sum of $N$ ($p = 1$):
$\sum_{N_m=1}^n \cdots \sum_{N_1=1}^{N_2} N_m \cdots N_1 =
\sum_{q \vdash m} \prod_{i=1}^m \frac{1}{y_i!\, i^{y_i}} (\sum_{N=1}^n N^i)^{y_i}$. -/
theorem recurrent_faulhaber_one_powerSum {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R)) m 1 n =
      ∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : R) * (i : R) ^ q.parts.count i)) *
            (∑ N ∈ Finset.Icc 1 n, (N : R) ^ i) ^ q.parts.count i := by
  have h := recurrent_faulhaber_powerSum (R := R) m n 1
  simp only [pow_one, mul_one] at h
  exact h

/-- Specialization of the division-free recurrent Faulhaber formula to $p = 1$, valid for all
$m, n \in \mathbb{N}$. -/
theorem recurrent_faulhaber_one_bernoulli {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R)) m 1 n =
      ∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : R) * (i : R) ^ q.parts.count i)) *
            ((1 / ((i : R) + 1)) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : R) ^ j * ((i + 1).choose j : R) *
                  (bernoulli j : R) * (n : R) ^ (i + 1 - j)) ^ q.parts.count i := by
  rw [recurrent_faulhaber_one_powerSum m n]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [faulhaber_formula n i]

/-- Specialization of the factored $B_j / n^j$ recurrent Faulhaber formula to $p = 1$, for
$n \ge 1$. -/
theorem recurrent_faulhaber_one_bernoulli_div {R : Type*} [Field R] [CharZero R]
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R)) m 1 n =
      ∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : R) * (i : R) ^ q.parts.count i)) *
            (((n : R) ^ (i + 1) / ((i : R) + 1)) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : R) ^ j * ((i + 1).choose j : R) *
                  ((bernoulli j : R) / (n : R) ^ j)) ^ q.parts.count i := by
  rw [recurrent_faulhaber_one_powerSum m n]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [faulhaber_formula_div hn i]

/-! ### Low-order power sums via Faulhaber's formula -/

private theorem bernoulli_three : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private theorem sum_Icc_pow_one {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R)) = (n : R) * ((n : R) + 1) / 2 := by
  have h := faulhaber_formula (R := R) n 1
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one] at h
  rw [h]
  norm_num [Nat.choose]
  ring

private theorem sum_Icc_pow_two {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ 2) =
      (n : R) * ((n : R) + 1) * (2 * (n : R) + 1) / 6 := by
  have h := faulhaber_formula (R := R) n 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two] at h
  rw [h]
  norm_num [Nat.choose]
  ring

private theorem sum_Icc_pow_three {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ 3) = (n : R) ^ 2 * ((n : R) + 1) ^ 2 / 4 := by
  have h := faulhaber_formula (R := R) n 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three] at h
  rw [h]
  norm_num [Nat.choose]
  ring

private theorem sum_Icc_pow_four {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ 4) =
      (n : R) * ((n : R) + 1) * (2 * (n : R) + 1) *
        (3 * (n : R) ^ 2 + 3 * (n : R) - 1) / 30 := by
  have h := faulhaber_formula (R := R) n 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, bernoulli_four] at h
  rw [h]
  norm_num [Nat.choose]
  ring

/-! ### Particular cases and examples for `m = 2` and `m = 3` -/

/-- Order-2 power-sum formula for equal-sequence recurrent sums of $N^p$:
$\sum_{N_2=1}^n \sum_{N_1=1}^{N_2} N_2^p N_1^p =
\frac{1}{2} (\sum_{N=1}^n N^p)^2 + \frac{1}{2} \sum_{N=1}^n N^{2p}$. -/
theorem recurrent_faulhaber_two_powerSum {R : Type*} [Field R] [CharZero R] (n p : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ p) 2 1 n =
      (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) ^ 2 +
        (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ (2 * p)) := by
  rw [sameRecurrentSum_two_reduction (fun N : ℕ ↦ (N : R) ^ p) 1 n]
  congr 2
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [← pow_mul, mul_comm]

/-- Order-2 recurrent Faulhaber formula in division-free polynomial form, valid for all
$n, p \in \mathbb{N}$. -/
theorem recurrent_faulhaber_two_bernoulli {R : Type*} [Field R] [CharZero R] (n p : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ p) 2 1 n =
      (1 / 2 : R) *
        (((1 / ((p : R) + 1)) *
          ∑ j ∈ Finset.range (p + 1),
            (-1 : R) ^ j * ((p + 1).choose j : R) *
              (bernoulli j : R) * (n : R) ^ (p + 1 - j)) ^ 2 +
          ((1 / (2 * (p : R) + 1)) *
            ∑ j ∈ Finset.range (2 * p + 1),
              (-1 : R) ^ j * ((2 * p + 1).choose j : R) *
                (bernoulli j : R) * (n : R) ^ (2 * p + 1 - j))) := by
  rw [recurrent_faulhaber_two_powerSum n p, faulhaber_formula n p, faulhaber_formula n (2 * p),
    Nat.cast_mul, Nat.cast_ofNat, ← mul_add]

/-- Order-2 recurrent Faulhaber formula in factored $B_j / n^j$ form for $n \ge 1$. -/
theorem recurrent_faulhaber_two_bernoulli_div {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ p) 2 1 n =
      (1 / 2 : R) *
        ((((n : R) ^ (p + 1) / ((p : R) + 1)) *
          ∑ j ∈ Finset.range (p + 1),
            (-1 : R) ^ j * ((p + 1).choose j : R) *
              ((bernoulli j : R) / (n : R) ^ j)) ^ 2 +
          (((n : R) ^ (2 * p + 1) / (2 * (p : R) + 1)) *
            ∑ j ∈ Finset.range (2 * p + 1),
              (-1 : R) ^ j * ((2 * p + 1).choose j : R) *
                ((bernoulli j : R) / (n : R) ^ j))) := by
  rw [recurrent_faulhaber_two_powerSum n p, faulhaber_formula_div hn p,
    faulhaber_formula_div hn (2 * p), Nat.cast_mul, Nat.cast_ofNat, ← mul_add]

/-- Closed form for the order-2 recurrent sum of $N$ ($m = 2, p = 1$):
$\sum_{N_2=1}^n \sum_{N_1=1}^{N_2} N_2 N_1 = \frac{n(n+1)(n+2)(3n+1)}{24}$. -/
theorem recurrent_faulhaber_two_one {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R)) 2 1 n =
      (n : R) * ((n : R) + 1) * ((n : R) + 2) * (3 * (n : R) + 1) / 24 := by
  have h := recurrent_faulhaber_two_powerSum (R := R) n 1
  simp only [pow_one, mul_one] at h
  rw [h, sum_Icc_pow_one, sum_Icc_pow_two]
  ring

/-- Closed form for the order-2 recurrent sum of $N^2$ ($m = 2, p = 2$):
$\sum_{N_2=1}^n \sum_{N_1=1}^{N_2} N_2^2 N_1^2 =
\frac{n(n+1)(n+2)(2n+1)(2n+3)(5n-1)}{360}$. -/
theorem recurrent_faulhaber_two_two {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ 2) 2 1 n =
      (n : R) * ((n : R) + 1) * ((n : R) + 2) * (2 * (n : R) + 1) *
        (2 * (n : R) + 3) * (5 * (n : R) - 1) / 360 := by
  rw [recurrent_faulhaber_two_powerSum n 2, show 2 * 2 = 4 by decide,
    sum_Icc_pow_two, sum_Icc_pow_four]
  ring

/-- Order-3 power-sum formula for equal-sequence recurrent sums of $N^p$:
$\sum_{N_3=1}^n \sum_{N_2=1}^{N_3} \sum_{N_1=1}^{N_2} N_3^p N_2^p N_1^p =
\frac{1}{6} (\sum_{N=1}^n N^p)^3 +
\frac{1}{2} (\sum_{N=1}^n N^p) (\sum_{N=1}^n N^{2p}) +
\frac{1}{3} \sum_{N=1}^n N^{3p}$. -/
theorem recurrent_faulhaber_three_powerSum {R : Type*} [Field R] [CharZero R] (n p : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R) ^ p) 3 1 n =
      (1 / 6 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) ^ 3 +
        (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) *
          (∑ N ∈ Finset.Icc 1 n, (N : R) ^ (2 * p)) +
        (1 / 3 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ (3 * p)) := by
  rw [sameRecurrentSum_three_reduction (fun N : ℕ ↦ (N : R) ^ p) 1 n]
  have h2 : (∑ N ∈ Finset.Icc 1 n, ((N : R) ^ p) ^ 2) =
      ∑ N ∈ Finset.Icc 1 n, (N : R) ^ (2 * p) :=
    Finset.sum_congr rfl fun N _ ↦ by rw [← pow_mul, mul_comm]
  have h3 : (∑ N ∈ Finset.Icc 1 n, ((N : R) ^ p) ^ 3) =
      ∑ N ∈ Finset.Icc 1 n, (N : R) ^ (3 * p) :=
    Finset.sum_congr rfl fun N _ ↦ by rw [← pow_mul, mul_comm]
  rw [h2, h3]

/-- Closed form for the order-3 recurrent sum of $N$ ($m = 3, p = 1$):
$\sum_{N_3=1}^n \sum_{N_2=1}^{N_3} \sum_{N_1=1}^{N_2} N_3 N_2 N_1 =
\frac{n^2(n+1)^2(n+2)(n+3)}{48}$. -/
theorem recurrent_faulhaber_three_one {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R)) 3 1 n =
      (n : R) ^ 2 * ((n : R) + 1) ^ 2 * ((n : R) + 2) * ((n : R) + 3) / 48 := by
  have h := recurrent_faulhaber_three_powerSum (R := R) n 1
  simp only [pow_one, mul_one] at h
  rw [h, sum_Icc_pow_one, sum_Icc_pow_two, sum_Icc_pow_three]
  ring

/-- Factored form of the order-3 recurrent sum of $N$ ($m = 3, p = 1$):
$\sum_{N_3=1}^n \sum_{N_2=1}^{N_3} \sum_{N_1=1}^{N_2} N_3 N_2 N_1 =
(\sum_{N=1}^n N) \frac{n(n+1)(n+2)(n+3)}{4!}$. -/
theorem recurrent_faulhaber_three_one_factored {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (N : R)) 3 1 n =
      (∑ N ∈ Finset.Icc 1 n, (N : R)) *
        ((n : R) * ((n : R) + 1) * ((n : R) + 2) * ((n : R) + 3) / ((4).factorial : R)) := by
  rw [recurrent_faulhaber_three_one, sum_Icc_pow_one]
  norm_num [Nat.factorial]
  ring

end Papers.arxiv_2101_09089
