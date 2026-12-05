module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2102_00821.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2102_00821.Reduction
import Papers.arxiv_2102_00821.Variation

/-!
# Multiple Power Sums, Bernoulli Numbers, and Stirling Numbers

This module formalizes Section 5.1 of Roudy El Haddad, *Multiple Sums and Partition Identities*
(`arXiv:2102.00821v1`), all proved unconditionally under standard Lean axioms.

Combining the symmetric multiple-sum reduction theorem with Faulhaber's Bernoulli-number power-sum
formula, we obtain the partition-sum expression for multiple power sums
$\sum_{1 \le N_1 < \cdots < N_m \le n} N_m^p \cdots N_1^p$. Specializing to $p = 1$ via Vieta's
formula on the rising Pochhammer polynomial yields the partition-sum and Bernoulli-sum
representations of unsigned Stirling numbers of the first kind
$\genfrac{[}{]}{0pt}{}{n+1}{n-m+1}$, followed by the explicit low-order polynomial evaluations for
$m = 2$ ($p = 1, 2$) and $m = 3$ ($p = 1$) and a concrete rational witness.

## Main declarations

- **Faulhaber power-sum formulas**: `Papers.arxiv_2102_00821.sum_Icc_pow_eq_bernoulli`,
  `Papers.arxiv_2102_00821.sum_Icc_pow_eq_bernoulli_div`.
- **Multiple power sum reduction**:
  `Papers.arxiv_2102_00821.multiplePowerSum_eq_sum_partitions`,
  `Papers.arxiv_2102_00821.multiplePowerSum_eq_sum_partitions_bernoulli`,
  `Papers.arxiv_2102_00821.multiplePowerSum_eq_sum_partitions_bernoulli_unfactored`.
- **Stirling bridge & Corollary**: `Papers.arxiv_2102_00821.ascPochhammer_eq_X_mul_prod_Icc`,
  `Papers.arxiv_2102_00821.symmMultipleSum_eq_sum_powersetCard`,
  `Papers.arxiv_2102_00821.symmMultipleSum_one_nat_eq_stirlingFirst`,
  `Papers.arxiv_2102_00821.symmMultipleSum_one_nat_eq_stirlingFirst_of_le`,
  `Papers.arxiv_2102_00821.symmMultipleSum_zero_nat_eq_stirlingFirst`,
  `Papers.arxiv_2102_00821.stirlingFirst_succ_eq_sum_partitions`,
  `Papers.arxiv_2102_00821.stirlingFirst_succ_eq_sum_partitions_of_le`,
  `Papers.arxiv_2102_00821.stirlingFirst_succ_eq_sum_partitions_bernoulli`,
  `Papers.arxiv_2102_00821.stirlingFirst_succ_eq_sum_partitions_bernoulli_unfactored`.
- **Special cases & witness**: `Papers.arxiv_2102_00821.multiplePowerSum_two`,
  `Papers.arxiv_2102_00821.multiplePowerSum_two_bernoulli`,
  `Papers.arxiv_2102_00821.multiplePowerSum_two_pow_one`,
  `Papers.arxiv_2102_00821.multiplePowerSum_two_pow_one_eq_sum_mul`,
  `Papers.arxiv_2102_00821.multiplePowerSum_two_pow_two`,
  `Papers.arxiv_2102_00821.multiplePowerSum_three`,
  `Papers.arxiv_2102_00821.multiplePowerSum_three_pow_one`,
  `Papers.arxiv_2102_00821.multiplePowerSum_three_pow_one_eq_sum_sq_mul`,
  `Papers.arxiv_2102_00821.multiplePowerSum_rat_witness`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`),
Section 5.1 (`lines 1202–1295`):

- Faulhaber formula (`line 1205`): `sum_Icc_pow_eq_bernoulli`, `sum_Icc_pow_eq_bernoulli_div`.
- Theorem 5.1 (`lines 1214–1224`): `multiplePowerSum_eq_sum_partitions`,
  `multiplePowerSum_eq_sum_partitions_bernoulli`,
  `multiplePowerSum_eq_sum_partitions_bernoulli_unfactored`.
- Corollary 5.1 (`lines 1229–1252`): `symmMultipleSum_one_nat_eq_stirlingFirst*`,
  `symmMultipleSum_zero_nat_eq_stirlingFirst`, `stirlingFirst_succ_eq_sum_partitions*`.
- Special cases & examples (`lines 1254–1295`): `multiplePowerSum_two*`,
  `multiplePowerSum_three*`.

## Formalization Notes

None in Section 5.1 (`lines 1202–1295`). Note that in Corollary 5.1, the paper's notation
${n+1 \brack n-m+1}$ equals `Nat.stirlingFirst (n + 1) (n - m + 1)` when `m ≤ n`, whereas for
arbitrary `m n : ℕ` (including `m > n`) the untruncated lower index is `n + 1 - m`; both forms
are proved explicitly.
-/

public section

namespace Papers.arxiv_2102_00821

open scoped Finset Nat
open Polynomial

/-! ### Faulhaber's formula over characteristic-zero fields -/

/-- Faulhaber's formula for $\sum_{N=1}^{n} N^p$ over any field of characteristic zero in terms of
Bernoulli numbers of the first kind. -/
theorem sum_Icc_pow_eq_bernoulli {R : Type*} [Field R] [CharZero R] (n p : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) =
      (1 / ((p + 1 : ℕ) : R)) *
        ∑ j ∈ Finset.range (p + 1),
          (-1 : R) ^ j * ((p + 1).choose j : R) * (bernoulli j : R) * (n : R) ^ (p + 1 - j) := by
  have hrat :
      (∑ N ∈ Finset.Icc 1 n, (N : ℚ) ^ p) =
        (1 / ((p + 1 : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (p + 1),
            (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * bernoulli j * (n : ℚ) ^ (p + 1 - j) := by
    have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, sum_Ico_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bernoulli'_eq_bernoulli j, Nat.cast_succ]
    ring
  have hcast := congrArg (Rat.castHom R) hrat
  simp only [map_sum, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast,
    Rat.coe_castHom] at hcast
  exact hcast

/-- Factored form of Faulhaber's formula when $1 \le n$, factoring out $n^{p+1} / (p + 1)$ so no
division by $0^j$ occurs. -/
theorem sum_Icc_pow_eq_bernoulli_div {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (p : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) =
      ((n : R) ^ (p + 1) / ((p + 1 : ℕ) : R)) *
        ∑ j ∈ Finset.range (p + 1),
          (-1 : R) ^ j * ((p + 1).choose j : R) * ((bernoulli j : R) / (n : R) ^ j) := by
  rw [sum_Icc_pow_eq_bernoulli, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ p + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
  have hn0 : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : ((p + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hpow : (n : R) ^ (p + 1) = (n : R) ^ (p + 1 - j) * (n : R) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjle]
  calc
    (1 / ((p + 1 : ℕ) : R)) *
        ((-1 : R) ^ j * ((p + 1).choose j : R) * (bernoulli j : R) * (n : R) ^ (p + 1 - j))
        = ((n : R) ^ (p + 1 - j) * (n : R) ^ j / ((p + 1 : ℕ) : R)) *
            ((-1 : R) ^ j * ((p + 1).choose j : R) * ((bernoulli j : R) / (n : R) ^ j)) := by
      field_simp [hn0, hp0]
    _ = ((n : R) ^ (p + 1) / ((p + 1 : ℕ) : R)) *
          ((-1 : R) ^ j * ((p + 1).choose j : R) * ((bernoulli j : R) / (n : R) ^ j)) := by
      rw [← hpow]

/-! ### Multiple power sum reduction theorems -/

/-- Partition-sum expression for multiple power sums
$\sum_{1 \le N_1 < \cdots < N_m \le n} N_m^p \cdots N_1^p$ over any field of characteristic
zero. -/
theorem multiplePowerSum_eq_sum_partitions {R : Type*} [Field R] [CharZero R] (m n p : ℕ) :
    symmMultipleSum m 1 n (fun N ↦ (N : R) ^ p) =
      (-1 : R) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ q.parts.count i /
              (((q.parts.count i)! : R) * (i : R) ^ q.parts.count i)) *
            (∑ N ∈ Finset.Icc 1 n, (N : R) ^ (i * p)) ^ q.parts.count i := by
  rw [symmMultipleSum_one_eq_sum_partitions]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hsum : (∑ N ∈ Finset.Icc 1 n, ((N : R) ^ p) ^ i) =
      ∑ N ∈ Finset.Icc 1 n, (N : R) ^ (i * p) :=
    Finset.sum_congr rfl fun N _ ↦ by rw [← pow_mul, mul_comm p i]
  rw [hsum, div_pow]
  ring

/-- Bernoulli-Faulhaber partition-sum formula for multiple power sums under $m \le n$, ensuring
$1 \le n$ whenever $1 \le m$ so $B_j / n^j$ avoids division by zero. -/
theorem multiplePowerSum_eq_sum_partitions_bernoulli {R : Type*} [Field R] [CharZero R]
    {m n : ℕ} (hmn : m ≤ n) (p : ℕ) :
    symmMultipleSum m 1 n (fun N ↦ (N : R) ^ p) =
      (-1 : R) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ q.parts.count i /
              (((q.parts.count i)! : R) * (i : R) ^ q.parts.count i)) *
            (((n : R) ^ (i * p + 1) / ((i * p + 1 : ℕ) : R)) *
              ∑ j ∈ Finset.range (i * p + 1),
                (-1 : R) ^ j * ((i * p + 1).choose j : R) *
                  ((bernoulli j : R) / (n : R) ^ j)) ^ q.parts.count i := by
  rw [multiplePowerSum_eq_sum_partitions]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  have hin : 1 ≤ n := (Finset.mem_Icc.mp hi).1.trans ((Finset.mem_Icc.mp hi).2.trans hmn)
  rw [sum_Icc_pow_eq_bernoulli_div hin (i * p)]

/-- Unfactored Bernoulli-Faulhaber partition-sum formula for multiple power sums, valid for all
$m, n, p \in \mathbb{N}$ without requiring $m \le n$. -/
theorem multiplePowerSum_eq_sum_partitions_bernoulli_unfactored {R : Type*} [Field R] [CharZero R]
    (m n p : ℕ) :
    symmMultipleSum m 1 n (fun N ↦ (N : R) ^ p) =
      (-1 : R) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ q.parts.count i /
              (((q.parts.count i)! : R) * (i : R) ^ q.parts.count i)) *
            ((1 / ((i * p + 1 : ℕ) : R)) *
              ∑ j ∈ Finset.range (i * p + 1),
                (-1 : R) ^ j * ((i * p + 1).choose j : R) *
                  (bernoulli j : R) * (n : R) ^ (i * p + 1 - j)) ^ q.parts.count i := by
  rw [multiplePowerSum_eq_sum_partitions]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sum_Icc_pow_eq_bernoulli n (i * p)]

/-! ### Unsigned Stirling numbers of the first kind via Vieta's formula -/

/-- Rising Pochhammer polynomial factorization
$X^{\overline{n+1}} = X \prod_{k=1}^{n} (X + k)$ over any commutative semiring. -/
theorem ascPochhammer_eq_X_mul_prod_Icc (R : Type*) [CommSemiring R] (n : ℕ) :
    ascPochhammer R (n + 1) = X * ∏ k ∈ Finset.Icc 1 n, (X + C (k : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih]
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp), C_eq_natCast]
    ring

/-- Over any commutative semiring, `symmMultipleSum m q n a` equals the elementary symmetric
sum over all `m`-element subsets of `[q, n]`. -/
theorem symmMultipleSum_eq_sum_powersetCard {R : Type*} [CommSemiring R] (m q n : ℕ)
    (a : ℕ → R) :
    symmMultipleSum m q n a = ∑ t ∈ (Finset.Icc q n).powersetCard m, ∏ i ∈ t, a i := by
  by_cases hqn : n < q
  · rw [Finset.Icc_eq_empty_of_lt hqn]
    cases m with
    | zero => simp
    | succ m =>
      rw [symmMultipleSum_eq_zero_of_lt (by omega) (by omega),
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hqn)
    clear hqn
    induction t generalizing m with
    | zero =>
      rw [Nat.add_zero, Finset.Icc_self]
      rcases m with _ | _ | m
      · simp
      · simp [symmMultipleSum_one_eq_sum, Finset.powersetCard_one]
      · rw [symmMultipleSum_eq_zero_of_lt (by omega) (by omega),
          Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
    | succ t ih =>
      cases m with
      | zero => simp
      | succ m =>
        have hstep : q + (t + 1) = (q + t) + 1 := by omega
        have hins : Finset.Icc q (q + t + 1) = insert (q + t + 1) (Finset.Icc q (q + t)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : q + t + 1 ∉ Finset.Icc q (q + t) := by simp
        have hdisj : Disjoint ((Finset.Icc q (q + t)).powersetCard (m + 1))
            (((Finset.Icc q (q + t)).powersetCard m).image (insert (q + t + 1))) := by
          rw [Finset.disjoint_left]
          intro u hu himg
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp himg
          exact hnot ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_insert_self _ _))
        have hinj : Set.InjOn (insert (q + t + 1))
            ((Finset.Icc q (q + t)).powersetCard m : Set (Finset ℕ)) := by
          intro v₁ hv₁ v₂ hv₂ heq
          have hv1 : q + t + 1 ∉ v₁ := fun h ↦ hnot ((Finset.mem_powersetCard.mp hv₁).1 h)
          have hv2 : q + t + 1 ∉ v₂ := fun h ↦ hnot ((Finset.mem_powersetCard.mp hv₂).1 h)
          simpa [hv1, hv2] using congrArg (Finset.erase · (q + t + 1)) heq
        rw [hstep, symmMultipleSum_succ_right (by omega) (by omega), Nat.add_sub_cancel,
          ih (m + 1), ih m, hins, Finset.powersetCard_succ_insert hnot, Finset.sum_union hdisj,
          Finset.sum_image hinj, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hnv : q + t + 1 ∉ v := fun h ↦ hnot ((Finset.mem_powersetCard.mp hv).1 h)
        rw [Finset.prod_insert hnv]

/-- Bridge identity connecting the symmetric multiple sum of natural numbers on `[1, n]` to
unsigned Stirling numbers of the first kind:
$\sum_{1 \le N_1 < \cdots < N_m \le n} N_m \cdots N_1 = \genfrac{[}{]}{0pt}{}{n+1}{n+1-m}$. -/
theorem symmMultipleSum_one_nat_eq_stirlingFirst {R : Type*} [CommSemiring R] (m n : ℕ) :
    symmMultipleSum m 1 n (fun N ↦ (N : R)) = (Nat.stirlingFirst (n + 1) (n + 1 - m) : R) := by
  by_cases hmn : m ≤ n
  · have hcoeff : (Nat.stirlingFirst (n + 1) (n + 1 - m) : R) =
        (∏ k ∈ Finset.Icc 1 n, (X + C (k : R))).coeff (n - m) := by
      rw [← coeff_ascPochhammer R (n + 1) (n + 1 - m), ascPochhammer_eq_X_mul_prod_Icc,
        show n + 1 - m = (n - m) + 1 by omega, coeff_X_mul]
    have hcard : #(Finset.Icc 1 n) = n := by simp
    have hvieta := Finset.prod_X_add_C_coeff (Finset.Icc 1 n) (fun k ↦ (k : R))
      (show n - m ≤ #(Finset.Icc 1 n) by rw [hcard]; omega)
    rw [hcard, show n - (n - m) = m by omega] at hvieta
    rw [symmMultipleSum_eq_sum_powersetCard, hcoeff, hvieta]
  · have hlt : n < m := Nat.lt_of_not_ge hmn
    have hsub : n + 1 - m = 0 := by omega
    rw [hsub, Nat.stirlingFirst_succ_zero, Nat.cast_zero,
      symmMultipleSum_eq_zero_of_lt (by omega) (by omega)]

/-- Specialization of `symmMultipleSum_one_nat_eq_stirlingFirst` for $m \le n$, written with
lower index `n - m + 1`. -/
theorem symmMultipleSum_one_nat_eq_stirlingFirst_of_le {R : Type*} [CommSemiring R] {m n : ℕ}
    (hmn : m ≤ n) :
    symmMultipleSum m 1 n (fun N ↦ (N : R)) = (Nat.stirlingFirst (n + 1) (n - m + 1) : R) := by
  rw [symmMultipleSum_one_nat_eq_stirlingFirst, show n + 1 - m = n - m + 1 by omega]

/-- Bridge identity over `[0, n - 1]` for $1 \le n$:
$\sum_{0 \le N_1 < \cdots < N_m \le n-1} N_m \cdots N_1 = \genfrac{[}{]}{0pt}{}{n}{n-m}$. -/
theorem symmMultipleSum_zero_nat_eq_stirlingFirst {R : Type*} [CommSemiring R] (m : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    symmMultipleSum m 0 (n - 1) (fun N ↦ (N : R)) = (Nat.stirlingFirst n (n - m) : R) := by
  cases m with
  | zero => simp [Nat.stirlingFirst_self]
  | succ m =>
    have hins : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 (n - 1) := by simp
    have hdisj : Disjoint ((Finset.Icc 1 (n - 1)).powersetCard (m + 1))
        (((Finset.Icc 1 (n - 1)).powersetCard m).image (insert 0)) := by
      rw [Finset.disjoint_left]
      intro u hu himg
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp himg
      exact hnot ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_insert_self _ _))
    have hzero :
        (∑ t ∈ ((Finset.Icc 1 (n - 1)).powersetCard m).image (insert 0), ∏ i ∈ t, (i : R)) =
          0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.prod_eq_zero (Finset.mem_insert_self 0 v) (Nat.cast_zero)
    rw [symmMultipleSum_eq_sum_powersetCard, hins, Finset.powersetCard_succ_insert hnot,
      Finset.sum_union hdisj, hzero, add_zero, ← symmMultipleSum_eq_sum_powersetCard,
      symmMultipleSum_one_nat_eq_stirlingFirst, show n - 1 + 1 = n by omega]

/-- Partition power-sum formula for unsigned Stirling numbers of the first kind
$\genfrac{[}{]}{0pt}{}{n+1}{n+1-m}$ over any field of characteristic zero, valid for all
$m, n \in \mathbb{N}$. -/
theorem stirlingFirst_succ_eq_sum_partitions {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    (Nat.stirlingFirst (n + 1) (n + 1 - m) : R) =
      (-1 : R) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ q.parts.count i /
              (((q.parts.count i)! : R) * (i : R) ^ q.parts.count i)) *
            (∑ N ∈ Finset.Icc 1 n, (N : R) ^ i) ^ q.parts.count i := by
  rw [← symmMultipleSum_one_nat_eq_stirlingFirst]
  simpa using multiplePowerSum_eq_sum_partitions (R := R) m n 1

/-- Partition power-sum formula for unsigned Stirling numbers of the first kind under $m \le n$,
written with lower index `n - m + 1`. -/
theorem stirlingFirst_succ_eq_sum_partitions_of_le {R : Type*} [Field R] [CharZero R]
    {m n : ℕ} (hmn : m ≤ n) :
    (Nat.stirlingFirst (n + 1) (n - m + 1) : R) =
      (-1 : R) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ q.parts.count i /
              (((q.parts.count i)! : R) * (i : R) ^ q.parts.count i)) *
            (∑ N ∈ Finset.Icc 1 n, (N : R) ^ i) ^ q.parts.count i := by
  rw [show n - m + 1 = n + 1 - m by omega]
  exact stirlingFirst_succ_eq_sum_partitions m n

/-- Partition-Bernoulli formula for unsigned Stirling numbers of the first kind
$\genfrac{[}{]}{0pt}{}{n+1}{n-m+1}$ under $m \le n$, using factored $B_j / n^j$ terms. -/
theorem stirlingFirst_succ_eq_sum_partitions_bernoulli {R : Type*} [Field R] [CharZero R]
    {m n : ℕ} (hmn : m ≤ n) :
    (Nat.stirlingFirst (n + 1) (n - m + 1) : R) =
      (-1 : R) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ q.parts.count i /
              (((q.parts.count i)! : R) * (i : R) ^ q.parts.count i)) *
            (((n : R) ^ (i + 1) / ((i + 1 : ℕ) : R)) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : R) ^ j * ((i + 1).choose j : R) *
                  ((bernoulli j : R) / (n : R) ^ j)) ^ q.parts.count i := by
  rw [← symmMultipleSum_one_nat_eq_stirlingFirst_of_le hmn]
  simpa using multiplePowerSum_eq_sum_partitions_bernoulli (R := R) hmn 1

/-- Unfactored partition-Bernoulli formula for unsigned Stirling numbers of the first kind
$\genfrac{[}{]}{0pt}{}{n+1}{n+1-m}$, valid for all $m, n \in \mathbb{N}$ without requiring
$m \le n$. -/
theorem stirlingFirst_succ_eq_sum_partitions_bernoulli_unfactored {R : Type*} [Field R]
    [CharZero R] (m n : ℕ) :
    (Nat.stirlingFirst (n + 1) (n + 1 - m) : R) =
      (-1 : R) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ q.parts.count i /
              (((q.parts.count i)! : R) * (i : R) ^ q.parts.count i)) *
            ((1 / ((i + 1 : ℕ) : R)) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : R) ^ j * ((i + 1).choose j : R) *
                  (bernoulli j : R) * (n : R) ^ (i + 1 - j)) ^ q.parts.count i := by
  rw [← symmMultipleSum_one_nat_eq_stirlingFirst]
  simpa using multiplePowerSum_eq_sum_partitions_bernoulli_unfactored (R := R) m n 1

/-! ### Low-order Faulhaber evaluations and multiple power sum special cases -/

private theorem bernoulli_three_eq_zero : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli, (by decide : Even 4).neg_one_pow, one_mul, bernoulli'_four]

private theorem sum_Icc_pow_one {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R)) = (n : R) * ((n : R) + 1) / 2 := by
  have h := sum_Icc_pow_eq_bernoulli (R := R) n 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one] at h
  norm_num at h
  rw [h]; ring

private theorem sum_Icc_pow_two {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ 2) =
      (n : R) * ((n : R) + 1) * (2 * (n : R) + 1) / 6 := by
  have h := sum_Icc_pow_eq_bernoulli (R := R) n 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two] at h
  norm_num at h
  rw [h]; ring

private theorem sum_Icc_pow_three {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ 3) = (n : R) ^ 2 * ((n : R) + 1) ^ 2 / 4 := by
  have h := sum_Icc_pow_eq_bernoulli (R := R) n 3
  have hc42 : (4 : ℕ).choose 2 = 6 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero, hc42] at h
  norm_num at h
  rw [h]; ring

private theorem sum_Icc_pow_four {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (∑ N ∈ Finset.Icc 1 n, (N : R) ^ 4) =
      (n : R) * ((n : R) + 1) * (2 * (n : R) + 1) *
        (3 * (n : R) ^ 2 + 3 * (n : R) - 1) / 30 := by
  have h := sum_Icc_pow_eq_bernoulli (R := R) n 4
  have hc42 : (5 : ℕ).choose 2 = 10 := by decide
  have hc43 : (5 : ℕ).choose 3 = 10 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero, bernoulli_four_eq,
    hc42, hc43] at h
  norm_num at h
  rw [h]; ring

/-- Order-two multiple power sum reduction
$\sum_{1 \le N_1 < N_2 \le n} N_2^p N_1^p = \frac{1}{2}(\sum_{N=1}^n N^p)^2 -
\frac{1}{2}\sum_{N=1}^n N^{2p}$. -/
theorem multiplePowerSum_two {R : Type*} [Field R] [CharZero R] (n p : ℕ) :
    symmMultipleSum 2 1 n (fun N ↦ (N : R) ^ p) =
      (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) ^ 2 -
        (1 / 2 : R) * ∑ N ∈ Finset.Icc 1 n, (N : R) ^ (2 * p) := by
  simpa [← pow_mul, mul_comm p 2] using symmMultipleSum_two_one (R := R) n (fun N ↦ (N : R) ^ p)

/-- Order-two multiple power sum expressed via Faulhaber's Bernoulli formula when $1 \le n$. -/
theorem multiplePowerSum_two_bernoulli {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (p : ℕ) :
    symmMultipleSum 2 1 n (fun N ↦ (N : R) ^ p) =
      (1 / 2 : R) *
        ((((n : R) ^ (p + 1) / ((p + 1 : ℕ) : R)) *
            ∑ j ∈ Finset.range (p + 1),
              (-1 : R) ^ j * ((p + 1).choose j : R) *
                ((bernoulli j : R) / (n : R) ^ j)) ^ 2 -
          ((n : R) ^ (2 * p + 1) / ((2 * p + 1 : ℕ) : R)) *
            ∑ j ∈ Finset.range (2 * p + 1),
              (-1 : R) ^ j * ((2 * p + 1).choose j : R) *
                ((bernoulli j : R) / (n : R) ^ j)) := by
  rw [multiplePowerSum_two, sum_Icc_pow_eq_bernoulli_div hn p,
    sum_Icc_pow_eq_bernoulli_div hn (2 * p)]
  ring

/-- Order-two multiple sum of consecutive integers ($m = 2, p = 1$):
$\sum_{1 \le N_1 < N_2 \le n} N_2 N_1 = \frac{n(n - 1)(n + 1)(3n + 2)}{24}$. -/
theorem multiplePowerSum_two_pow_one {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    symmMultipleSum 2 1 n (fun N ↦ (N : R)) =
      (n : R) * ((n : R) - 1) * ((n : R) + 1) * (3 * (n : R) + 2) / 24 := by
  have h := multiplePowerSum_two (R := R) n 1
  simp only [pow_one, mul_one] at h
  rw [h, sum_Icc_pow_one, sum_Icc_pow_two]
  ring

/-- Factored form of the order-two multiple sum of consecutive integers:
$\sum_{1 \le N_1 < N_2 \le n} N_2 N_1 = \bigl(\sum_{N=1}^n N\bigr) \frac{(n - 1)(3n + 2)}{12}$. -/
theorem multiplePowerSum_two_pow_one_eq_sum_mul {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    symmMultipleSum 2 1 n (fun N ↦ (N : R)) =
      (∑ N ∈ Finset.Icc 1 n, (N : R)) * (((n : R) - 1) * (3 * (n : R) + 2) / 12) := by
  rw [multiplePowerSum_two_pow_one, sum_Icc_pow_one]
  ring

/-- Order-two multiple sum of squares ($m = 2, p = 2$):
$\sum_{1 \le N_1 < N_2 \le n} N_2^2 N_1^2 =
\frac{n(n - 1)(n + 1)(2n - 1)(2n + 1)(5n + 6)}{360}$. -/
theorem multiplePowerSum_two_pow_two {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    symmMultipleSum 2 1 n (fun N ↦ (N : R) ^ 2) =
      (n : R) * ((n : R) - 1) * ((n : R) + 1) * (2 * (n : R) - 1) * (2 * (n : R) + 1) *
        (5 * (n : R) + 6) / 360 := by
  have h := multiplePowerSum_two (R := R) n 2
  rw [h, show 2 * 2 = 4 by rfl, sum_Icc_pow_two, sum_Icc_pow_four]
  ring

/-- Order-three multiple power sum reduction
$\sum_{1 \le N_1 < N_2 < N_3 \le n} N_3^p N_2^p N_1^p = \frac{1}{6}(\sum_{N=1}^n N^p)^3 -
\frac{1}{2}(\sum_{N=1}^n N^p)(\sum_{N=1}^n N^{2p}) + \frac{1}{3}\sum_{N=1}^n N^{3p}$. -/
theorem multiplePowerSum_three {R : Type*} [Field R] [CharZero R] (n p : ℕ) :
    symmMultipleSum 3 1 n (fun N ↦ (N : R) ^ p) =
      (1 / 6 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) ^ 3 -
        (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, (N : R) ^ p) *
          (∑ N ∈ Finset.Icc 1 n, (N : R) ^ (2 * p)) +
        (1 / 3 : R) * ∑ N ∈ Finset.Icc 1 n, (N : R) ^ (3 * p) := by
  simpa [← pow_mul, mul_comm p] using symmMultipleSum_three_one (R := R) n (fun N ↦ (N : R) ^ p)

/-- Order-three multiple sum of consecutive integers ($m = 3, p = 1$):
$\sum_{1 \le N_1 < N_2 < N_3 \le n} N_3 N_2 N_1 =
\frac{(n - 2)(n - 1)n^2(n + 1)^2}{48}$. -/
theorem multiplePowerSum_three_pow_one {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    symmMultipleSum 3 1 n (fun N ↦ (N : R)) =
      ((n : R) - 2) * ((n : R) - 1) * (n : R) ^ 2 * ((n : R) + 1) ^ 2 / 48 := by
  have h := multiplePowerSum_three (R := R) n 1
  simp only [pow_one, mul_one] at h
  rw [h, sum_Icc_pow_one, sum_Icc_pow_two, sum_Icc_pow_three]
  ring

/-- Factored form of the order-three multiple sum of consecutive integers:
$\sum_{1 \le N_1 < N_2 < N_3 \le n} N_3 N_2 N_1 =
\bigl(\sum_{N=1}^n N\bigr)^2 \frac{(n - 1)(n - 2)}{12}$. -/
theorem multiplePowerSum_three_pow_one_eq_sum_sq_mul {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    symmMultipleSum 3 1 n (fun N ↦ (N : R)) =
      (∑ N ∈ Finset.Icc 1 n, (N : R)) ^ 2 * (((n : R) - 1) * ((n : R) - 2) / 12) := by
  rw [multiplePowerSum_three_pow_one, sum_Icc_pow_one]
  ring

/-! ### Concrete non-vacuity witness over the rationals -/

/-- Concrete evaluation witness on $\mathbb{Q}$ verifying the multiple sum of squares at
$m = 2, p = 2, n = 4$ (value $273$) against both its closed polynomial and Bernoulli-partition
forms, and verifying the Stirling–Bernoulli partition identity at $n = 5, m = 3$
($\genfrac{[}{]}{0pt}{}{6}{3} = 225$). -/
theorem multiplePowerSum_rat_witness :
    symmMultipleSum 2 1 4 (fun N ↦ (N : ℚ) ^ 2) = 273 ∧
      ((4 : ℚ) * ((4 : ℚ) - 1) * ((4 : ℚ) + 1) * (2 * (4 : ℚ) - 1) * (2 * (4 : ℚ) + 1) *
        (5 * (4 : ℚ) + 6) / 360 = 273) ∧
      (-1 : ℚ) ^ 2 * ∑ q : (2 : ℕ).Partition,
        ∏ i ∈ Finset.Icc 1 2,
          ((-1 : ℚ) ^ q.parts.count i /
              (((q.parts.count i)! : ℚ) * (i : ℚ) ^ q.parts.count i)) *
            (((4 : ℚ) ^ (i * 2 + 1) / ((i * 2 + 1 : ℕ) : ℚ)) *
              ∑ j ∈ Finset.range (i * 2 + 1),
                (-1 : ℚ) ^ j * ((i * 2 + 1).choose j : ℚ) *
                  ((bernoulli j : ℚ) / (4 : ℚ) ^ j)) ^ q.parts.count i = 273 ∧
      (Nat.stirlingFirst (5 + 1) (5 - 3 + 1) : ℚ) = 225 ∧
      symmMultipleSum 3 1 5 (fun N ↦ (N : ℚ)) = 225 ∧
      (-1 : ℚ) ^ 3 * ∑ q : (3 : ℕ).Partition,
        ∏ i ∈ Finset.Icc 1 3,
          ((-1 : ℚ) ^ q.parts.count i /
              (((q.parts.count i)! : ℚ) * (i : ℚ) ^ q.parts.count i)) *
            (((5 : ℚ) ^ (i + 1) / ((i + 1 : ℕ) : ℚ)) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : ℚ) ^ j * ((i + 1).choose j : ℚ) *
                  ((bernoulli j : ℚ) / (5 : ℚ) ^ j)) ^ q.parts.count i = 225 := by
  have hIcc24 : Finset.Icc 2 4 = {2, 3, 4} := by decide
  have hIcc13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hmps : symmMultipleSum 2 1 4 (fun N ↦ (N : ℚ) ^ 2) = 273 := by
    rw [symmMultipleSum_succ, hIcc24]
    norm_num [Finset.sum_insert, symmMultipleSum_succ, symmMultipleSum_zero]
    rw [hIcc12, hIcc13]
    norm_num [Finset.sum_insert]
  have hber2 := multiplePowerSum_eq_sum_partitions_bernoulli (R := ℚ) (by omega : 2 ≤ 4) 2
  simp only [Rat.cast_id, Nat.cast_ofNat] at hber2
  have hstirl : (Nat.stirlingFirst (5 + 1) (5 - 3 + 1) : ℚ) = 225 := by
    norm_num [show Nat.stirlingFirst 6 3 = 225 by decide]
  have hIcc35 : Finset.Icc 3 5 = {3, 4, 5} := by decide
  have hIcc23 : Finset.Icc 2 3 = {2, 3} := by decide
  have hmps3 : symmMultipleSum 3 1 5 (fun N ↦ (N : ℚ)) = 225 := by
    rw [symmMultipleSum_succ, hIcc35]
    norm_num [Finset.sum_insert, symmMultipleSum_succ, symmMultipleSum_zero]
    rw [hIcc23, hIcc24]
    norm_num [Finset.sum_insert]
    rw [hIcc12, hIcc13]
    norm_num [Finset.sum_insert]
  have hber3 := stirlingFirst_succ_eq_sum_partitions_bernoulli (R := ℚ) (by omega : 3 ≤ 5)
  simp only [Rat.cast_id, Nat.cast_ofNat] at hber3
  refine ⟨hmps, by norm_num, ?_, hstirl, hmps3, ?_⟩
  · rw [← hber2, hmps]
  · rw [← hber3, hstirl]

end Papers.arxiv_2102_00821

end
