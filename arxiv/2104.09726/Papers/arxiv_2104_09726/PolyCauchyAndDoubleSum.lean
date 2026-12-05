module

public import Papers.arxiv_2104_09726.PolyCauchyLevel2
public import Papers.arxiv_2104_09726.PolyBernoulliLevel2

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Poly-Cauchy and Poly-Bernoulli Relations and the Level-2 Double Summation Formula

This module formalizes Sections 5 and 6 of Takao Komatsu, *Stirling numbers with level $2$ and
poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726`), establishing the reciprocal linear
relations between $\mathfrak{C}_{2n}^{(k)}$ and $\mathfrak{B}_{2n}^{(k)}$, the inverse Stirling
identities, nonnegativity of $\mathfrak{B}_n^{(k)}$ for $k \le 0$, and the corrected analytic
double summation formula on its sharp domain of convergence.

## Main declarations

- `polyCauchyLevel2_two_mul_eq_sum_polyBernoulliLevel2`: Theorem `th:pc2-pb2`, expressing
  $\mathfrak{C}_{2n}^{(k)}$ in terms of $\mathfrak{B}_{2l}^{(k)}$ for $n \ge 1$.
- `polyBernoulliLevel2_two_mul_eq_sum_polyCauchyLevel2`: Theorem `th:pb2-pc2`, expressing
  $\mathfrak{B}_{2n}^{(k)}$ in terms of $\mathfrak{C}_{2l}^{(k)}$ for $n \ge 1$.
- `sum_stirlingFirstLevel_mul_polyBernoulliLevel2`,
  `sum_stirlingSecondLevel_mul_polyCauchyLevel2`: Theorem `th:330` (`b-sum` and `c-sum`),
  generalized to all $n \in \mathbb{N}$.
- `polyBernoulliLevel2_nonneg_of_nonpos`: nonnegativity $\mathfrak{B}_n^{(k)} \ge 0$ for all
  $k \le 0$ and $n \in \mathbb{N}$.
- `doubleSumDenom_pos`, `doubleSumRHS_eq_half_exp_add`,
  `hasSum_polyBernoulliLevel2_neg_two_mul_right`,
  `hasSum_polyBernoulliLevel2_neg_two_mul_double`,
  `hasSum_polyBernoulliLevel2_neg_two_mul_iterated`,
  `tsum_tsum_polyBernoulliLevel2_neg_two_mul`,
  `tsum_tsum_polyBernoulliLevel2_neg_two_mul_swap`: corrected Theorem `th:doublesum` on the sharp
  domain $|x| < \pi / 3$ and $2 e^{|y|} |\sin(x / 2)| < 1$.
- `exists_polyCauchyAndDoubleSum_witness`: concrete evaluations and counterexample separating the
  corrected formula from the printed version at $(x, y) = (\pi / 4, 0)$.

## Source correspondence

- `main.tex`, Section 5 (lines 488–595): Theorem `th:pc2-pb2`,
  Theorem `th:pb2-pc2`, and Theorem `th:330` (`b-sum`, `c-sum`).
- `main.tex`, Section 6 (lines 598–625): corrected Theorem
  `th:doublesum`.

## Formalization Notes

- Section 6 (line 608) prints
  $\frac{\cos x \cosh y}{2(1-\cos x)(1-\cosh 2y) + \cos^2 x}$
  because line 620 expands $(2 \sin(x / 2))^2$ as $1 - \cos x$ instead of $2(1 - \cos x)$.
  The corrected formula is
  $\frac{(2\cos x - 1)\cosh y}{4(1-\cos x)(1-\cosh(2y)) + (2\cos x - 1)^2}$,
  which equals the double series on the sharp convergence domain $|x| < \pi / 3$ and
  $2 e^{|y|} |\sin(x / 2)| < 1$; the printed formula fails at $(x, y) = (\pi / 4, 0)$
  (`polyBernoulliLevel2_neg_two_mul_ne_printed`).
-/

@[expose] public section

open Finset PowerSeries
open scoped Topology PowerSeries

namespace Papers.arxiv_2104_09726

/-! ### Section 5: Reciprocal relations with poly-Cauchy numbers with level 2 -/

private lemma sum_range_sum_range_swap {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → ℕ → R) :
    ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (l + 1), f l j =
      ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.Icc j m, f l j := by
  have h1 :
      ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (l + 1), f l j =
        ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), if j ≤ l then f l j else 0 := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hfilt : (Finset.range (m + 1)).filter (· ≤ l) = Finset.range (l + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hfilt]
  have h2 :
      ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.Icc j m, f l j =
        ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1), if j ≤ l then f l j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt : (Finset.range (m + 1)).filter (j ≤ ·) = Finset.Icc j m := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilt]
  rw [h1, h2, Finset.sum_comm]

private lemma sum_Icc_stirlingFirstLevel_mul_stirlingSecondLevel_rat {s : ℕ} (hs : 1 ≤ s)
    (m j : ℕ) :
    ∑ l ∈ Finset.Icc j m,
        (-1 : ℚ) ^ (l - j) * (stirlingFirstLevel s m l : ℚ) *
          (stirlingSecondLevel s l j : ℚ) =
      if m = j then 1 else 0 := by
  have hQ := congrArg (Int.cast (R := ℚ))
    (sum_stirlingFirstLevel_mul_stirlingSecondLevel_eq_ite hs m j)
  push_cast at hQ; simpa using hQ

private lemma sum_Icc_stirlingSecondLevel_mul_stirlingFirstLevel_rat {s : ℕ} (hs : 1 ≤ s)
    (m j : ℕ) :
    ∑ l ∈ Finset.Icc j m,
        (-1 : ℚ) ^ (l - j) * (stirlingSecondLevel s m l : ℚ) *
          (stirlingFirstLevel s l j : ℚ) =
      if m = j then 1 else 0 := by
  have hQ := congrArg (Int.cast (R := ℚ))
    (sum_stirlingSecondLevel_mul_stirlingFirstLevel_eq_ite hs m j)
  push_cast at hQ; simpa using hQ

private lemma sum_Icc_one_eq_sum_range_of_zero {R : Type*} [AddCommMonoid R] {n : ℕ}
    (hn : 1 ≤ n) {f : ℕ → R} (hf0 : f 0 = 0) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ m ∈ Finset.range (n + 1), f m := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), hf0, zero_add]

/-- Theorem `th:pc2-pb2` (`main.tex`, lines 492–498):
for $n \ge 1$ and $k \in \mathbb{Z}$,
$\mathfrak{C}_{2n}^{(k)} = \sum_{m=1}^n \sum_{l=1}^m \frac{(-4)^{n-m}}{(2m)!}
\genfrac{[}{]}{0pt}{}{n}{m}_2 \genfrac{[}{]}{0pt}{}{m}{l}_2 \mathfrak{B}_{2l}^{(k)}$. -/
theorem polyCauchyLevel2_two_mul_eq_sum_polyBernoulliLevel2 (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    polyCauchyLevel2 k (2 * n) =
      ∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 m,
        (-4 : ℚ) ^ (n - m) / ((2 * m).factorial : ℚ) *
          (stirlingFirstLevel 2 n m : ℚ) * (stirlingFirstLevel 2 m l : ℚ) *
          polyBernoulliLevel2 k (2 * l) := by
  have hinner : ∀ m ∈ Finset.Icc 1 n,
      ∑ l ∈ Finset.Icc 1 m,
          (-4 : ℚ) ^ (n - m) / ((2 * m).factorial : ℚ) *
            (stirlingFirstLevel 2 n m : ℚ) * (stirlingFirstLevel 2 m l : ℚ) *
            polyBernoulliLevel2 k (2 * l) =
        (stirlingFirstLevel 2 n m : ℚ) * (-4 : ℚ) ^ (n - m) / ((2 * m + 1 : ℚ) ^ k) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hfactor :
        ∑ l ∈ Finset.Icc 1 m, (-4 : ℚ) ^ (n - m) / ((2 * m).factorial : ℚ) *
            (stirlingFirstLevel 2 n m : ℚ) * (stirlingFirstLevel 2 m l : ℚ) *
            polyBernoulliLevel2 k (2 * l) =
          ((-4 : ℚ) ^ (n - m) / ((2 * m).factorial : ℚ) * (stirlingFirstLevel 2 n m : ℚ)) *
            ∑ l ∈ Finset.Icc 1 m,
              (stirlingFirstLevel 2 m l : ℚ) * polyBernoulliLevel2 k (2 * l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hl0 : (stirlingFirstLevel 2 m 0 : ℚ) * polyBernoulliLevel2 k (2 * 0) = 0 := by
      rw [show m = (m - 1) + 1 by omega, stirlingFirstLevel_succ_zero, Nat.cast_zero, zero_mul]
    have hexpand :
        ∑ l ∈ Finset.range (m + 1),
            (stirlingFirstLevel 2 m l : ℚ) * polyBernoulliLevel2 k (2 * l) =
          ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (l + 1),
            (stirlingFirstLevel 2 m l : ℚ) * (stirlingSecondLevel 2 l j : ℚ) *
              (-1 : ℚ) ^ (l - j) * ((2 * j).factorial : ℚ) / ((2 * j + 1 : ℚ) ^ k) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [polyBernoulliLevel2_two_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have horth : ∀ j ∈ Finset.range (m + 1),
        ∑ l ∈ Finset.Icc j m,
            (stirlingFirstLevel 2 m l : ℚ) * (stirlingSecondLevel 2 l j : ℚ) *
              (-1 : ℚ) ^ (l - j) * ((2 * j).factorial : ℚ) / ((2 * j + 1 : ℚ) ^ k) =
          if m = j then ((2 * m).factorial : ℚ) / ((2 * m + 1 : ℚ) ^ k) else 0 := by
      intro j _
      have hrew :
          ∑ l ∈ Finset.Icc j m,
              (stirlingFirstLevel 2 m l : ℚ) * (stirlingSecondLevel 2 l j : ℚ) *
                (-1 : ℚ) ^ (l - j) * ((2 * j).factorial : ℚ) / ((2 * j + 1 : ℚ) ^ k) =
            (∑ l ∈ Finset.Icc j m, (-1 : ℚ) ^ (l - j) * (stirlingFirstLevel 2 m l : ℚ) *
                (stirlingSecondLevel 2 l j : ℚ)) *
              (((2 * j).factorial : ℚ) / ((2 * j + 1 : ℚ) ^ k)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hrew, sum_Icc_stirlingFirstLevel_mul_stirlingSecondLevel_rat (by decide : 1 ≤ 2)]
      split_ifs with hmj <;> simp_all
    rw [hfactor, sum_Icc_one_eq_sum_range_of_zero hm1 hl0, hexpand, sum_range_sum_range_swap,
      Finset.sum_congr rfl horth]
    simp only [Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ↓reduceIte]
    have hfac : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
  rw [Finset.sum_congr rfl hinner]
  have hm0 :
      (stirlingFirstLevel 2 n 0 : ℚ) * (-4 : ℚ) ^ (n - 0) / ((2 * 0 + 1 : ℚ) ^ k) = 0 := by
    rw [show n = (n - 1) + 1 by omega, stirlingFirstLevel_succ_zero, Nat.cast_zero, zero_mul,
      zero_div]
  rw [sum_Icc_one_eq_sum_range_of_zero hn hm0, polyCauchyLevel2_two_mul]

/-- Theorem `th:pb2-pc2` (`main.tex`, lines 533–539):
for $n \ge 1$ and $k \in \mathbb{Z}$,
$\mathfrak{B}_{2n}^{(k)} = \sum_{m=1}^n \sum_{l=1}^m (-1)^{n-m} 4^{m-l} (2m)!
\genfrac{\{}{\}}{0pt}{}{n}{m}_2 \genfrac{\{}{\}}{0pt}{}{m}{l}_2 \mathfrak{C}_{2l}^{(k)}$. -/
theorem polyBernoulliLevel2_two_mul_eq_sum_polyCauchyLevel2 (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    polyBernoulliLevel2 k (2 * n) =
      ∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ (n - m) * (4 : ℚ) ^ (m - l) * ((2 * m).factorial : ℚ) *
          (stirlingSecondLevel 2 n m : ℚ) * (stirlingSecondLevel 2 m l : ℚ) *
          polyCauchyLevel2 k (2 * l) := by
  have hinner : ∀ m ∈ Finset.Icc 1 n,
      ∑ l ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ (n - m) * (4 : ℚ) ^ (m - l) * ((2 * m).factorial : ℚ) *
            (stirlingSecondLevel 2 n m : ℚ) * (stirlingSecondLevel 2 m l : ℚ) *
            polyCauchyLevel2 k (2 * l) =
        (stirlingSecondLevel 2 n m : ℚ) * (-1 : ℚ) ^ (n - m) *
          ((2 * m).factorial : ℚ) / ((2 * m + 1 : ℚ) ^ k) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hfactor :
        ∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (n - m) * (4 : ℚ) ^ (m - l) * ((2 * m).factorial : ℚ) *
            (stirlingSecondLevel 2 n m : ℚ) * (stirlingSecondLevel 2 m l : ℚ) *
            polyCauchyLevel2 k (2 * l) =
          ((-1 : ℚ) ^ (n - m) * ((2 * m).factorial : ℚ) * (stirlingSecondLevel 2 n m : ℚ)) *
            ∑ l ∈ Finset.Icc 1 m, (4 : ℚ) ^ (m - l) * (stirlingSecondLevel 2 m l : ℚ) *
              polyCauchyLevel2 k (2 * l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hl0 : (4 : ℚ) ^ (m - 0) * (stirlingSecondLevel 2 m 0 : ℚ) *
        polyCauchyLevel2 k (2 * 0) = 0 := by
      rw [show m = (m - 1) + 1 by omega, stirlingSecondLevel_succ_zero, Nat.cast_zero,
        mul_zero, zero_mul]
    have hexpand :
        ∑ l ∈ Finset.range (m + 1), (4 : ℚ) ^ (m - l) * (stirlingSecondLevel 2 m l : ℚ) *
            polyCauchyLevel2 k (2 * l) =
          ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (l + 1),
            (4 : ℚ) ^ (m - l) * (stirlingSecondLevel 2 m l : ℚ) *
              ((stirlingFirstLevel 2 l j : ℚ) * (-4 : ℚ) ^ (l - j) /
                ((2 * j + 1 : ℚ) ^ k)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [polyCauchyLevel2_two_mul, Finset.mul_sum]
    have horth : ∀ j ∈ Finset.range (m + 1),
        ∑ l ∈ Finset.Icc j m,
            (4 : ℚ) ^ (m - l) * (stirlingSecondLevel 2 m l : ℚ) *
              ((stirlingFirstLevel 2 l j : ℚ) * (-4 : ℚ) ^ (l - j) /
                ((2 * j + 1 : ℚ) ^ k)) =
          if m = j then 1 / ((2 * m + 1 : ℚ) ^ k) else 0 := by
      intro j _
      have hrew :
          ∑ l ∈ Finset.Icc j m,
              (4 : ℚ) ^ (m - l) * (stirlingSecondLevel 2 m l : ℚ) *
                ((stirlingFirstLevel 2 l j : ℚ) * (-4 : ℚ) ^ (l - j) /
                  ((2 * j + 1 : ℚ) ^ k)) =
            (∑ l ∈ Finset.Icc j m, (-1 : ℚ) ^ (l - j) * (stirlingSecondLevel 2 m l : ℚ) *
                (stirlingFirstLevel 2 l j : ℚ)) *
              ((4 : ℚ) ^ (m - j) / ((2 * j + 1 : ℚ) ^ k)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        obtain ⟨hjl, hlm⟩ := Finset.mem_Icc.mp hl
        have hpow : (4 : ℚ) ^ (m - l) * (-4 : ℚ) ^ (l - j) =
            (-1 : ℚ) ^ (l - j) * (4 : ℚ) ^ (m - j) := by
          rw [show (-4 : ℚ) = (-1 : ℚ) * 4 by norm_num, mul_pow]
          calc (4 : ℚ) ^ (m - l) * ((-1 : ℚ) ^ (l - j) * (4 : ℚ) ^ (l - j))
              = (-1 : ℚ) ^ (l - j) * ((4 : ℚ) ^ (m - l) * (4 : ℚ) ^ (l - j)) := by ring
            _ = (-1 : ℚ) ^ (l - j) * (4 : ℚ) ^ (m - j) := by
                rw [← pow_add, show (m - l) + (l - j) = m - j by omega]
        calc (4 : ℚ) ^ (m - l) * (stirlingSecondLevel 2 m l : ℚ) *
                ((stirlingFirstLevel 2 l j : ℚ) * (-4 : ℚ) ^ (l - j) / ((2 * j + 1 : ℚ) ^ k))
            = ((4 : ℚ) ^ (m - l) * (-4 : ℚ) ^ (l - j)) *
                ((stirlingSecondLevel 2 m l : ℚ) * (stirlingFirstLevel 2 l j : ℚ) /
                  ((2 * j + 1 : ℚ) ^ k)) := by ring
          _ = _ := by rw [hpow]; ring
      rw [hrew, sum_Icc_stirlingSecondLevel_mul_stirlingFirstLevel_rat (by decide : 1 ≤ 2)]
      split_ifs with hmj <;> simp_all
    rw [hfactor, sum_Icc_one_eq_sum_range_of_zero hm1 hl0, hexpand, sum_range_sum_range_swap,
      Finset.sum_congr rfl horth]
    simp only [Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hinner]
  have hm0 : (stirlingSecondLevel 2 n 0 : ℚ) * (-1 : ℚ) ^ (n - 0) * ((2 * 0).factorial : ℚ) /
      ((2 * 0 + 1 : ℚ) ^ k) = 0 := by
    rw [show n = (n - 1) + 1 by omega, stirlingSecondLevel_succ_zero, Nat.cast_zero, zero_mul,
      zero_mul, zero_div]
  rw [sum_Icc_one_eq_sum_range_of_zero hn hm0, polyBernoulliLevel2_two_mul]

/-- Theorem `th:330`, `b-sum` (`main.tex`, line 565, generalized to
all $n \in \mathbb{N}$):
$\frac{1}{(2n)!} \sum_{m=0}^n \genfrac{[}{]}{0pt}{}{n}{m}_2 \mathfrak{B}_{2m}^{(k)} =
\frac{1}{(2n + 1)^k}$. -/
theorem sum_stirlingFirstLevel_mul_polyBernoulliLevel2 (k : ℤ) (n : ℕ) :
    (1 / ((2 * n).factorial : ℚ)) *
        ∑ m ∈ Finset.range (n + 1),
          (stirlingFirstLevel 2 n m : ℚ) * polyBernoulliLevel2 k (2 * m) =
      1 / ((2 * n + 1 : ℚ) ^ k) := by
  have hexpand :
      ∑ m ∈ Finset.range (n + 1),
          (stirlingFirstLevel 2 n m : ℚ) * polyBernoulliLevel2 k (2 * m) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          (stirlingFirstLevel 2 n m : ℚ) * (stirlingSecondLevel 2 m l : ℚ) *
            (-1 : ℚ) ^ (m - l) * ((2 * l).factorial : ℚ) / ((2 * l + 1 : ℚ) ^ k) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [polyBernoulliLevel2_two_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexpand, sum_range_sum_range_swap]
  have horth : ∀ l ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.Icc l n,
          (stirlingFirstLevel 2 n m : ℚ) * (stirlingSecondLevel 2 m l : ℚ) *
            (-1 : ℚ) ^ (m - l) * ((2 * l).factorial : ℚ) / ((2 * l + 1 : ℚ) ^ k) =
        if n = l then ((2 * n).factorial : ℚ) / ((2 * n + 1 : ℚ) ^ k) else 0 := by
    intro l _
    have hrew :
        ∑ m ∈ Finset.Icc l n,
            (stirlingFirstLevel 2 n m : ℚ) * (stirlingSecondLevel 2 m l : ℚ) *
              (-1 : ℚ) ^ (m - l) * ((2 * l).factorial : ℚ) / ((2 * l + 1 : ℚ) ^ k) =
          (∑ m ∈ Finset.Icc l n, (-1 : ℚ) ^ (m - l) * (stirlingFirstLevel 2 n m : ℚ) *
              (stirlingSecondLevel 2 m l : ℚ)) *
            (((2 * l).factorial : ℚ) / ((2 * l + 1 : ℚ) ^ k)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hrew, sum_Icc_stirlingFirstLevel_mul_stirlingSecondLevel_rat (by decide : 1 ≤ 2)]
    split_ifs with hnl <;> simp_all
  rw [Finset.sum_congr rfl horth]
  simp only [Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ↓reduceIte]
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

/-- Theorem `th:330`, `c-sum` (`main.tex`, line 567, generalized to
all $n \in \mathbb{N}$):
$\sum_{m=0}^n \genfrac{\{}{\}}{0pt}{}{n}{m}_2 4^{n - m} \mathfrak{C}_{2m}^{(k)} =
\frac{1}{(2n + 1)^k}$. -/
theorem sum_stirlingSecondLevel_mul_polyCauchyLevel2 (k : ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        (stirlingSecondLevel 2 n m : ℚ) * (4 : ℚ) ^ (n - m) *
          polyCauchyLevel2 k (2 * m) =
      1 / ((2 * n + 1 : ℚ) ^ k) := by
  have hexpand :
      ∑ m ∈ Finset.range (n + 1),
          (stirlingSecondLevel 2 n m : ℚ) * (4 : ℚ) ^ (n - m) * polyCauchyLevel2 k (2 * m) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          (stirlingSecondLevel 2 n m : ℚ) * (4 : ℚ) ^ (n - m) *
            ((stirlingFirstLevel 2 m l : ℚ) * (-4 : ℚ) ^ (m - l) /
              ((2 * l + 1 : ℚ) ^ k)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [polyCauchyLevel2_two_mul, Finset.mul_sum]
  rw [hexpand, sum_range_sum_range_swap]
  have horth : ∀ l ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.Icc l n,
          (stirlingSecondLevel 2 n m : ℚ) * (4 : ℚ) ^ (n - m) *
            ((stirlingFirstLevel 2 m l : ℚ) * (-4 : ℚ) ^ (m - l) /
              ((2 * l + 1 : ℚ) ^ k)) =
        if n = l then 1 / ((2 * n + 1 : ℚ) ^ k) else 0 := by
    intro l _
    have hrew :
        ∑ m ∈ Finset.Icc l n,
            (stirlingSecondLevel 2 n m : ℚ) * (4 : ℚ) ^ (n - m) *
              ((stirlingFirstLevel 2 m l : ℚ) * (-4 : ℚ) ^ (m - l) /
                ((2 * l + 1 : ℚ) ^ k)) =
          (∑ m ∈ Finset.Icc l n, (-1 : ℚ) ^ (m - l) * (stirlingSecondLevel 2 n m : ℚ) *
              (stirlingFirstLevel 2 m l : ℚ)) *
            ((4 : ℚ) ^ (n - l) / ((2 * l + 1 : ℚ) ^ k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hlm, hmn⟩ := Finset.mem_Icc.mp hm
      have hpow : (4 : ℚ) ^ (n - m) * (-4 : ℚ) ^ (m - l) =
          (-1 : ℚ) ^ (m - l) * (4 : ℚ) ^ (n - l) := by
        rw [show (-4 : ℚ) = (-1 : ℚ) * 4 by norm_num, mul_pow]
        calc (4 : ℚ) ^ (n - m) * ((-1 : ℚ) ^ (m - l) * (4 : ℚ) ^ (m - l))
            = (-1 : ℚ) ^ (m - l) * ((4 : ℚ) ^ (n - m) * (4 : ℚ) ^ (m - l)) := by ring
          _ = (-1 : ℚ) ^ (m - l) * (4 : ℚ) ^ (n - l) := by
              rw [← pow_add, show (n - m) + (m - l) = n - l by omega]
      calc (stirlingSecondLevel 2 n m : ℚ) * (4 : ℚ) ^ (n - m) *
              ((stirlingFirstLevel 2 m l : ℚ) * (-4 : ℚ) ^ (m - l) / ((2 * l + 1 : ℚ) ^ k))
          = ((4 : ℚ) ^ (n - m) * (-4 : ℚ) ^ (m - l)) *
              ((stirlingSecondLevel 2 n m : ℚ) * (stirlingFirstLevel 2 m l : ℚ) /
                ((2 * l + 1 : ℚ) ^ k)) := by ring
        _ = _ := by rw [hpow]; ring
    rw [hrew, sum_Icc_stirlingSecondLevel_mul_stirlingFirstLevel_rat (by decide : 1 ≤ 2)]
    split_ifs with hnl <;> simp_all
  rw [Finset.sum_congr rfl horth]
  simp

/-! ### Nonnegativity of poly-Bernoulli numbers with level 2 for nonpositive upper index -/

private noncomputable def tanODEcoeff (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 =>
    ((if n = 0 then (1 : ℝ) else 0) +
      ∑ i : Fin (n + 1), tanODEcoeff a i.1 * tanODEcoeff a (n - i.1)) / ((n + 1 : ℕ) : ℝ)
decreasing_by all_goals (have hi := i.isLt; omega)

private lemma tanODEcoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ tanODEcoeff a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [tanODEcoeff] using ha
    | succ n =>
      rw [tanODEcoeff]
      refine div_nonneg (add_nonneg (by split_ifs <;> norm_num) ?_) (by positivity)
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (ih i.1 i.isLt) (ih (n - i.1) (by have := i.isLt; omega))

private noncomputable def tanODE (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (tanODEcoeff a)

private lemma constantCoeff_tanODE (a : ℝ) : PowerSeries.constantCoeff (tanODE a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tanODE, PowerSeries.coeff_mk, tanODEcoeff]

private lemma deriv_tanODE (a : ℝ) : d⁄dX (tanODE a) = 1 + (tanODE a) ^ 2 := by
  ext n
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_one, sq, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, tanODE, PowerSeries.coeff_mk, tanODEcoeff]
  have hsum :
      ∑ i : Fin (n + 1), tanODEcoeff a i.1 * tanODEcoeff a (n - i.1) =
        ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (PowerSeries.mk (tanODEcoeff a)) *
            PowerSeries.coeff (n - i) (PowerSeries.mk (tanODEcoeff a)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [PowerSeries.coeff_mk]
  rw [hsum]; push_cast
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn0]

private lemma deriv_rescale (c : ℝ) (f : PowerSeries ℝ) :
    d⁄dX (PowerSeries.rescale c f) = c • PowerSeries.rescale c (d⁄dX f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, smul_eq_mul, pow_succ']
  ring

private lemma smul_powerSeries_eq (r : ℝ) (f : PowerSeries ℝ) : r • f = PowerSeries.C r * f := by
  rw [Algebra.smul_def, PowerSeries.C_eq_algebraMap]

private lemma evalNegHom_C (r : ℝ) :
    PowerSeries.evalNegHom (PowerSeries.C r) = PowerSeries.C r := by
  ext n; cases n <;> simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

private lemma eq_of_deriv_eq_smul_one_add_sq {c : ℝ} {f g : PowerSeries ℝ}
    (hcc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g)
    (hf : d⁄dX f = c • (1 + f ^ 2)) (hg : d⁄dX g = c • (1 + g ^ 2)) :
    f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      have hfn := congrArg (PowerSeries.coeff n) hf
      have hgn := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_one,
        sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_eq_mul]
        at hfn hgn
      have hsum :
          ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) f =
            ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i g * PowerSeries.coeff (n - i) g := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih i (by omega), ih (n - i) (by omega)]
      push_cast at hfn hgn
      exact mul_right_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0) (by rw [hfn, hgn, hsum])

private lemma deriv_half_twoSinHalfSeries :
    d⁄dX ((1 / 2 : ℝ) • twoSinHalfSeries ℝ) =
      (1 / 2 : ℝ) • (d⁄dX (twoSinHalfSeries ℝ)) := by
  rw [Derivation.map_smul]

private lemma deriv_deriv_twoSinHalfSeries :
    d⁄dX (d⁄dX (twoSinHalfSeries ℝ)) =
      (-1 / 2 : ℝ) • ((1 / 2 : ℝ) • twoSinHalfSeries ℝ) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, coeff_twoSinHalfSeries, coeff_twoSinHalfSeries]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m + 1 + 1) % 2 ≠ 1 := by omega
    have h2 : (m + m) % 2 ≠ 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, zero_mul, zero_mul, smul_eq_mul, smul_eq_mul, mul_zero,
      mul_zero]
  · have h1 : (2 * m + 1 + 1 + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [ite_eq_left h1, ite_eq_left h2, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 + 1 + 1 - 1 = 2 * m + 2 by omega,
      show 2 * m + 1 - 1 = 2 * m by omega]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, smul_eq_mul]; push_cast
    have hfac : ((2 * m + 3).factorial : ℝ) =
        ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ (2 * m + 2),
        Nat.factorial_succ (2 * m + 1)]
      push_cast; ring
    have h2pow : (2 : ℝ) ^ (2 * m + 2) = 4 * (2 : ℝ) ^ (2 * m) := by
      rw [pow_add]; norm_num; ring
    rw [show 2 * m + 1 + 1 + 1 = 2 * m + 3 by omega, hfac, h2pow, pow_succ']
    have hfac0 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2p0 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    have hn1 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hfac0, h2p0, hn1, hn2]; ring

private lemma cosHalf_sq_add_sinHalf_sq :
    (d⁄dX (twoSinHalfSeries ℝ)) ^ 2 +
        ((1 / 2 : ℝ) • twoSinHalfSeries ℝ) ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · rw [map_add, PowerSeries.derivative_pow, PowerSeries.derivative_pow, show 2 - 1 = 1 by rfl,
      pow_one, pow_one, PowerSeries.derivative_one, deriv_deriv_twoSinHalfSeries,
      deriv_half_twoSinHalfSeries]
    simp only [smul_powerSeries_eq]
    rw [show PowerSeries.C (-1 / 2 : ℝ) = -PowerSeries.C (1 / 2 : ℝ) by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, map_neg]]
    ring
  · rw [map_add, map_pow, map_pow, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative, coeff_twoSinHalfSeries,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      coeff_twoSinHalfSeries]
    norm_num

private lemma deriv_mul_inv_eq_of_system {A B : PowerSeries ℝ} (hB : IsUnit B)
    (hA' : d⁄dX A = (1 / 2 : ℝ) • B) (hB' : d⁄dX B = (-1 / 2 : ℝ) • A) :
    d⁄dX (A * (hB.unit⁻¹).val) = (1 / 2 : ℝ) • (1 + (A * (hB.unit⁻¹).val) ^ 2) := by
  let u := hB.unit
  have hu : u.val = B := hB.unit_spec
  have hinv_deriv : u.val * d⁄dX (u⁻¹).val = (1 / 2 : ℝ) • (A * (u⁻¹).val) := by
    rw [PowerSeries.derivative_inv u, hu, hB']; simp only [smul_powerSeries_eq]
    rw [show PowerSeries.C (-1 / 2 : ℝ) = -PowerSeries.C (1 / 2 : ℝ) by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, map_neg]]
    calc B * (-(u⁻¹).val ^ 2 * (-PowerSeries.C (1 / 2 : ℝ) * A))
        = PowerSeries.C (1 / 2 : ℝ) * (A * ((B * (u⁻¹).val) * (u⁻¹).val)) := by ring
      _ = PowerSeries.C (1 / 2 : ℝ) * (A * (u⁻¹).val) := by rw [← hu, Units.mul_inv, one_mul]
  have hprod :
      B * d⁄dX (A * (u⁻¹).val) = B * ((1 / 2 : ℝ) • (1 + (A * (u⁻¹).val) ^ 2)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, hA', mul_left_comm B A,
      ← mul_assoc B (u⁻¹).val, ← hu, Units.mul_inv, one_mul, hinv_deriv]
    simp only [smul_powerSeries_eq]
    calc A * (PowerSeries.C (1 / 2 : ℝ) * (A * (u⁻¹).val)) + PowerSeries.C (1 / 2 : ℝ) * u.val
        = PowerSeries.C (1 / 2 : ℝ) * (u.val + A ^ 2 * (u⁻¹).val) := by ring
      _ = PowerSeries.C (1 / 2 : ℝ) * (u.val + (u.val * (u⁻¹).val) * A ^ 2 * (u⁻¹).val) := by
          rw [Units.mul_inv, one_mul]
      _ = u.val * (PowerSeries.C (1 / 2 : ℝ) * (1 + (A * (u⁻¹).val) ^ 2)) := by ring
  exact hB.mul_left_cancel hprod

private lemma twoTanHalfSeries_eq_smul_tanODE :
    twoTanHalfSeries ℝ = (2 : ℝ) • PowerSeries.rescale (1 / 2 : ℝ) (tanODE 0) := by
  let S : PowerSeries ℝ := (1 / 2 : ℝ) • twoSinHalfSeries ℝ
  let C : PowerSeries ℝ := d⁄dX (twoSinHalfSeries ℝ)
  have hC_unit : IsUnit C := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative, coeff_twoSinHalfSeries]
    norm_num
  let V : PowerSeries ℝ := S * (hC_unit.unit⁻¹).val
  have hV_ode : d⁄dX V = (1 / 2 : ℝ) • (1 + V ^ 2) :=
    deriv_mul_inv_eq_of_system hC_unit deriv_half_twoSinHalfSeries deriv_deriv_twoSinHalfSeries
  have hR_ode :
      d⁄dX (PowerSeries.rescale (1 / 2 : ℝ) (tanODE 0)) =
        (1 / 2 : ℝ) • (1 + (PowerSeries.rescale (1 / 2 : ℝ) (tanODE 0)) ^ 2) := by
    rw [deriv_rescale, deriv_tanODE, map_add, map_one, map_pow]
  have hV_cc :
      PowerSeries.constantCoeff V =
        PowerSeries.constantCoeff (PowerSeries.rescale (1 / 2 : ℝ) (tanODE 0)) := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      coeff_twoSinHalfSeries]
    simp only [one_div, Nat.zero_mod, smul_eq_mul]; norm_num
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tanODE]
  have hVR : V = PowerSeries.rescale (1 / 2 : ℝ) (tanODE 0) :=
    eq_of_deriv_eq_smul_one_add_sq hV_cc hV_ode hR_ode
  have hmul : C * twoTanHalfSeries ℝ = C * ((2 : ℝ) • V) := by
    calc C * twoTanHalfSeries ℝ
        = twoSinHalfSeries ℝ :=
          deriv_twoSinHalfSeries_mul_twoTanHalfSeries ℝ
      _ = (2 : ℝ) • S := by dsimp only [S]; rw [smul_smul]; norm_num
      _ = (2 : ℝ) • (S * (hC_unit.unit.val * (hC_unit.unit⁻¹).val)) := by
          rw [Units.mul_inv, mul_one]
      _ = C * ((2 : ℝ) • V) := by
          simp only [V, smul_powerSeries_eq, hC_unit.unit_spec]; ring
  rw [← hVR]; exact hC_unit.mul_left_cancel hmul

private lemma polyBernoulliLevel2EGF_zero_eq_smul :
    polyBernoulliLevel2EGF ℝ 0 =
      (1 / (2 * √3) : ℝ) •
        (PowerSeries.rescale (1 / 2 : ℝ) (tanODE (√3)) +
          PowerSeries.evalNegHom (PowerSeries.rescale (1 / 2 : ℝ) (tanODE (√3)))) := by
  let S : PowerSeries ℝ := (1 / 2 : ℝ) • twoSinHalfSeries ℝ
  let C : PowerSeries ℝ := d⁄dX (twoSinHalfSeries ℝ)
  let A1 : PowerSeries ℝ := (√3 / 2 : ℝ) • C + (1 / 2 : ℝ) • S
  let B1 : PowerSeries ℝ := (1 / 2 : ℝ) • C - (√3 / 2 : ℝ) • S
  have hC_cc : PowerSeries.constantCoeff C = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
      coeff_twoSinHalfSeries]
    norm_num
  have hS_cc : PowerSeries.constantCoeff S = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      coeff_twoSinHalfSeries]
    norm_num
  have hB_cc : PowerSeries.constantCoeff B1 = 1 / 2 := by
    simp only [B1, smul_powerSeries_eq, map_sub, map_mul, PowerSeries.constantCoeff_C, hC_cc,
      hS_cc]
    norm_num
  have hB_unit : IsUnit B1 := by rw [PowerSeries.isUnit_iff_constantCoeff, hB_cc]; norm_num
  have hC_neg_half : PowerSeries.C (-1 / 2 : ℝ) = -PowerSeries.C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, map_neg]
  have hA' : d⁄dX A1 = (1 / 2 : ℝ) • B1 := by
    dsimp only [A1, B1, S, C]
    rw [map_add, Derivation.map_smul, Derivation.map_smul, deriv_deriv_twoSinHalfSeries,
      deriv_half_twoSinHalfSeries]
    simp only [smul_powerSeries_eq, hC_neg_half]; ring
  have hB' : d⁄dX B1 = (-1 / 2 : ℝ) • A1 := by
    dsimp only [A1, B1, S, C]
    rw [map_sub, Derivation.map_smul, Derivation.map_smul, deriv_deriv_twoSinHalfSeries,
      deriv_half_twoSinHalfSeries]
    simp only [smul_powerSeries_eq, hC_neg_half]; ring
  let W1 : PowerSeries ℝ := A1 * (hB_unit.unit⁻¹).val
  have hW_ode : d⁄dX W1 = (1 / 2 : ℝ) • (1 + W1 ^ 2) :=
    deriv_mul_inv_eq_of_system hB_unit hA' hB'
  have hR_ode :
      d⁄dX (PowerSeries.rescale (1 / 2 : ℝ) (tanODE (√3))) =
        (1 / 2 : ℝ) • (1 + (PowerSeries.rescale (1 / 2 : ℝ) (tanODE (√3))) ^ 2) := by
    rw [deriv_rescale, deriv_tanODE, map_add, map_one, map_pow]
  have hW_cc :
      PowerSeries.constantCoeff W1 =
        PowerSeries.constantCoeff (PowerSeries.rescale (1 / 2 : ℝ) (tanODE (√3))) := by
    have hAcc : PowerSeries.constantCoeff A1 = √3 / 2 := by
      simp only [A1, smul_powerSeries_eq, map_add, map_mul, PowerSeries.constantCoeff_C, hC_cc,
        hS_cc]
      norm_num
    have hinv_cc : PowerSeries.constantCoeff (hB_unit.unit⁻¹).val = 2 := by
      have hm := congrArg PowerSeries.constantCoeff hB_unit.unit.mul_inv
      rw [map_mul, map_one, hB_unit.unit_spec, hB_cc] at hm; linarith
    rw [map_mul, hAcc, hinv_cc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_tanODE]
    ring
  have hWR : W1 = PowerSeries.rescale (1 / 2 : ℝ) (tanODE (√3)) :=
    eq_of_deriv_eq_smul_one_add_sq hW_cc hW_ode hR_ode
  let W2 : PowerSeries ℝ := PowerSeries.evalNegHom W1
  let A2 : PowerSeries ℝ := PowerSeries.evalNegHom A1
  let B2 : PowerSeries ℝ := PowerSeries.evalNegHom B1
  have hBW1 : B1 * W1 = A1 := by
    dsimp only [W1]
    calc B1 * (A1 * (hB_unit.unit⁻¹).val)
        = A1 * (hB_unit.unit.val * (hB_unit.unit⁻¹).val) := by rw [hB_unit.unit_spec]; ring
      _ = A1 := by rw [Units.mul_inv, mul_one]
  have hBW2 : B2 * W2 = A2 := by simpa only [map_mul] using congrArg PowerSeries.evalNegHom hBW1
  have hC_neg : PowerSeries.evalNegHom C = C := by
    ext n
    rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_derivative,
      coeff_twoSinHalfSeries]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, Even.neg_one_pow (even_two_mul m), one_mul]
    · rw [ite_eq_right (by omega : (2 * m + 1 + 1) % 2 ≠ 1), zero_mul, mul_zero]
  have hS_neg : PowerSeries.evalNegHom S = -S := by
    ext n
    rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_smul,
      coeff_twoSinHalfSeries]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [ite_eq_right (by omega : (m + m) % 2 ≠ 1), smul_eq_mul, mul_zero, mul_zero, neg_zero]
    · rw [Odd.neg_one_pow (odd_two_mul_add_one m)]; ring
  have hA2_eq : A2 = (√3 / 2 : ℝ) • C - (1 / 2 : ℝ) • S := by
    simp only [A2, A1, smul_powerSeries_eq, map_add, map_mul, evalNegHom_C, hC_neg, hS_neg]; ring
  have hB2_eq : B2 = (1 / 2 : ℝ) • C + (√3 / 2 : ℝ) • S := by
    simp only [B2, B1, smul_powerSeries_eq, map_sub, map_mul, evalNegHom_C, hC_neg, hS_neg]; ring
  have hcs := cosHalf_sq_add_sinHalf_sq
  have hnum : B1 * B2 * (W1 + W2) = (√3 / 2 : ℝ) • (1 : PowerSeries ℝ) := by
    have hcsum : PowerSeries.C (√3 / 2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) +
        PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (√3 / 2 : ℝ) = PowerSeries.C (√3 / 2 : ℝ) := by
      rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
    calc B1 * B2 * (W1 + W2)
        = A1 * B2 + B1 * A2 := by rw [← hBW1, ← hBW2]; ring
      _ = (√3 / 2 : ℝ) • (C ^ 2 + S ^ 2) := by
          rw [hA2_eq, hB2_eq]; simp only [A1, B1, smul_powerSeries_eq]
          calc (PowerSeries.C (√3 / 2) * C + PowerSeries.C (1 / 2) * S) *
                  (PowerSeries.C (1 / 2) * C + PowerSeries.C (√3 / 2) * S) +
                (PowerSeries.C (1 / 2) * C - PowerSeries.C (√3 / 2) * S) *
                  (PowerSeries.C (√3 / 2) * C - PowerSeries.C (1 / 2) * S)
              = (PowerSeries.C (√3 / 2) * PowerSeries.C (1 / 2) +
                    PowerSeries.C (1 / 2) * PowerSeries.C (√3 / 2)) * (C ^ 2 + S ^ 2) := by ring
            _ = PowerSeries.C (√3 / 2) * (C ^ 2 + S ^ 2) := by rw [hcsum]
      _ = (√3 / 2 : ℝ) • (1 : PowerSeries ℝ) := by rw [hcs]
  have hden : B1 * B2 = (1 / 4 : ℝ) • (1 - (twoSinHalfSeries ℝ) ^ 2) := by
    rw [hB2_eq]; simp only [B1, smul_powerSeries_eq]
    have h2S : twoSinHalfSeries ℝ = PowerSeries.C 2 * S := by
      simp only [S, smul_powerSeries_eq, ← mul_assoc, ← map_mul]; norm_num
    have h1_sub : 1 - (PowerSeries.C 2 * S) ^ 2 = C ^ 2 - PowerSeries.C 3 * S ^ 2 := by
      have hc41 : PowerSeries.C (4 : ℝ) - 1 = PowerSeries.C 3 := by
        rw [← map_one PowerSeries.C, ← map_sub]; norm_num
      rw [mul_pow, ← map_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      calc 1 - PowerSeries.C 4 * S ^ 2
          = (C ^ 2 + S ^ 2) - PowerSeries.C 4 * S ^ 2 := by rw [hcs]
        _ = C ^ 2 - (PowerSeries.C 4 - 1) * S ^ 2 := by ring
        _ = C ^ 2 - PowerSeries.C 3 * S ^ 2 := by rw [hc41]
    have hc14 : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) =
        PowerSeries.C (1 / 4 : ℝ) := by rw [← map_mul]; norm_num
    have hc34 : PowerSeries.C (√3 / 2 : ℝ) * PowerSeries.C (√3 / 2 : ℝ) =
        PowerSeries.C (1 / 4 : ℝ) * PowerSeries.C 3 := by
      rw [← map_mul, ← map_mul]; congr 1
      calc (√3 / 2) * (√3 / 2) = (√3) ^ 2 / 4 := by ring
        _ = (1 / 4) * 3 := by rw [Real.sq_sqrt (by norm_num)]; ring
    rw [h2S, h1_sub]
    calc (PowerSeries.C (1 / 2) * C - PowerSeries.C (√3 / 2) * S) *
            (PowerSeries.C (1 / 2) * C + PowerSeries.C (√3 / 2) * S)
        = (PowerSeries.C (1 / 2) * PowerSeries.C (1 / 2)) * C ^ 2 -
            (PowerSeries.C (√3 / 2) * PowerSeries.C (√3 / 2)) * S ^ 2 := by ring
      _ = PowerSeries.C (1 / 4) * (C ^ 2 - PowerSeries.C 3 * S ^ 2) := by rw [hc14, hc34]; ring
  have hprod1 :
      (1 - (twoSinHalfSeries ℝ) ^ 2) * ((1 / (2 * √3) : ℝ) • (W1 + W2)) = 1 := by
    have h3ne : (√3 : ℝ) ≠ 0 := by positivity
    calc (1 - (twoSinHalfSeries ℝ) ^ 2) * ((1 / (2 * √3) : ℝ) • (W1 + W2))
        = (4 / (2 * √3) : ℝ) •
            (((1 / 4 : ℝ) • (1 - (twoSinHalfSeries ℝ) ^ 2)) * (W1 + W2)) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; field_simp
      _ = (4 / (2 * √3) : ℝ) • ((√3 / 2 : ℝ) • (1 : PowerSeries ℝ)) := by rw [← hden, hnum]
      _ = 1 := by
          rw [smul_smul, show (4 / (2 * √3) : ℝ) * (√3 / 2) = 1 by field_simp [h3ne]; ring,
            one_smul]
  have hquot :
      (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2) * polylogLevel2QuotSeries ℝ 0 = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [ite_eq_left (by omega : 2 ≤ n + 2), show n + 2 - 2 = n by omega,
        ite_eq_right (by omega : n + 2 ≠ 0), coeff_polylogLevel2QuotSeries,
        coeff_polylogLevel2QuotSeries, show (n + 2) % 2 = n % 2 by omega]
      split_ifs <;> simp
  have hs := hasSubst_twoSinHalfSeries ℝ
  have hsubst := congrArg (PowerSeries.substAlgHom hs) hquot
  rw [map_mul, map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs,
    ← polyBernoulliLevel2EGF_def] at hsubst
  have hunit1 : IsUnit (1 - (twoSinHalfSeries ℝ) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
      constantCoeff_twoSinHalfSeries, zero_pow two_ne_zero, sub_zero]
    exact isUnit_one
  rw [← hWR]; exact hunit1.mul_left_cancel (hsubst.trans hprod1.symm)

private lemma coeff_polyBernoulliLevel2EGF_nonneg (m r : ℕ) :
    0 ≤ PowerSeries.coeff r (polyBernoulliLevel2EGF ℝ (-(m : ℤ))) := by
  induction m generalizing r with
  | zero =>
    rw [Nat.cast_zero, neg_zero, polyBernoulliLevel2EGF_zero_eq_smul, PowerSeries.coeff_smul,
      map_add, PowerSeries.evalNegHom, smul_eq_mul]
    simp_rw [PowerSeries.coeff_rescale]
    rw [show (1 / 2 : ℝ) ^ r * PowerSeries.coeff r (tanODE (√3)) +
        (-1 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r * PowerSeries.coeff r (tanODE (√3))) =
        (1 + (-1 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r * PowerSeries.coeff r (tanODE (√3))) by ring]
    refine mul_nonneg (by positivity) (mul_nonneg ?_ (mul_nonneg (by positivity) ?_))
    · rcases Nat.even_or_odd r with hev | hod
      · rw [hev.neg_one_pow]; norm_num
      · rw [hod.neg_one_pow]; norm_num
    · rw [tanODE, PowerSeries.coeff_mk]; exact tanODEcoeff_nonneg (Real.sqrt_nonneg 3) r
  | succ m ih =>
    have hrec := polyBernoulliLevel2EGF_sub_one ℝ (-(m : ℤ))
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega] at hrec
    rw [hrec, map_add, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine add_nonneg (ih r) (Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_)
    · rw [twoTanHalfSeries_eq_smul_tanODE, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
        tanODE, PowerSeries.coeff_mk, smul_eq_mul]
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (tanODEcoeff_nonneg le_rfl i))
    · rw [PowerSeries.coeff_derivative]; exact mul_nonneg (ih (r - i + 1)) (by positivity)

/-- Nonnegativity of poly-Bernoulli numbers with level $2$ at nonpositive upper index:
for all $k \in \mathbb{Z}$ with $k \le 0$ and all $n \in \mathbb{N}$,
$\mathfrak{B}_n^{(k)} \ge 0$. -/
theorem polyBernoulliLevel2_nonneg_of_nonpos {k : ℤ} (hk : k ≤ 0) (n : ℕ) :
    0 ≤ polyBernoulliLevel2 k n := by
  have hk_eq : k = -(k.natAbs : ℤ) := by omega
  rw [hk_eq]
  have hR : 0 ≤ ((polyBernoulliLevel2 (-(k.natAbs : ℤ)) n : ℚ) : ℝ) := by
    have hc := coeff_polyBernoulliLevel2EGF_nonneg k.natAbs n
    rw [coeff_polyBernoulliLevel2EGF, Algebra.algebraMap_eq_smul_one,
      Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_natCast] at hc
    exact (div_nonneg_iff.mp hc).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le_of_gt (by positivity : (0 : ℝ) < (n.factorial : ℝ))))
  exact_mod_cast hR

/-! ### Section 6: Corrected double summation formula (`th:doublesum`) -/

private lemma two_mul_one_sub_cos (x : ℝ) : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (x / 2)
  have h2 := Real.cos_sq_add_sin_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  linarith

private lemma doubleSumDenom_eq_mul (x y : ℝ) :
    4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2 =
      (1 - 2 * Real.exp (2 * y) * (1 - Real.cos x)) *
        (1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x)) := by
  rw [Real.cosh_eq, show -(2 * y) = -2 * y by ring]
  have hexp : Real.exp (2 * y) * Real.exp (-2 * y) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -4 * (1 - Real.cos x) ^ 2 * hexp

/-- Under the geometric condition $2 e^{|y|} |\sin(x / 2)| < 1$, the denominator of the corrected
double summation formula (Theorem `th:doublesum`, line 608) is strictly positive. -/
theorem doubleSumDenom_pos {x y : ℝ} (hxy : 2 * Real.exp |y| * |Real.sin (x / 2)| < 1) :
    0 < 4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2 := by
  have hsq : 4 * Real.exp (2 * |y|) * Real.sin (x / 2) ^ 2 < 1 := by
    have hpow := pow_lt_one₀ (by positivity : 0 ≤ 2 * Real.exp |y| * |Real.sin (x / 2)|) hxy
      two_ne_zero
    rw [mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul] at hpow
    simpa [show ((2 : ℕ) : ℝ) * |y| = 2 * |y| by norm_num] using by linarith
  have hle1 : Real.exp (2 * y) ≤ Real.exp (2 * |y|) :=
    Real.exp_le_exp.mpr (by nlinarith [le_abs_self y])
  have hle2 : Real.exp (-2 * y) ≤ Real.exp (2 * |y|) :=
    Real.exp_le_exp.mpr (by nlinarith [neg_le_abs y])
  have hsin2 := two_mul_one_sub_cos x
  have hpos1 : 0 < 1 - 2 * Real.exp (2 * y) * (1 - Real.cos x) := by
    rw [show 2 * Real.exp (2 * y) * (1 - Real.cos x) =
      Real.exp (2 * y) * (2 * (1 - Real.cos x)) by ring, hsin2]
    nlinarith [sq_nonneg (Real.sin (x / 2))]
  have hpos2 : 0 < 1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x) := by
    rw [show 2 * Real.exp (-2 * y) * (1 - Real.cos x) =
      Real.exp (-2 * y) * (2 * (1 - Real.cos x)) by ring, hsin2]
    nlinarith [sq_nonneg (Real.sin (x / 2))]
  rw [doubleSumDenom_eq_mul]; exact mul_pos hpos1 hpos2

/-- Algebraic identity between the two forms of the corrected right-hand side of Theorem
`th:doublesum` (lines 608 and 620, with $(2\sin(x/2))^2 = 2(1 - \cos x)$). -/
theorem doubleSumRHS_eq_half_exp_add (x y : ℝ)
    (h1 : 1 - 2 * Real.exp (2 * y) * (1 - Real.cos x) ≠ 0)
    (h2 : 1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x) ≠ 0) :
    (2 * Real.cos x - 1) * Real.cosh y /
        (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2) =
      (1 / 2 : ℝ) *
        (Real.exp y / (1 - 2 * Real.exp (2 * y) * (1 - Real.cos x)) +
          Real.exp (-y) / (1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x))) := by
  have hexp1 : Real.exp y * Real.exp (-2 * y) = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp3 : Real.exp (-y) * Real.exp (2 * y) = Real.exp y := by
    rw [← Real.exp_add]; congr 1; ring
  have hnum : (2 * Real.cos x - 1) * ((Real.exp y + Real.exp (-y)) / 2) =
      (1 / 2 : ℝ) * (Real.exp y * (1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x)) +
        (1 - 2 * Real.exp (2 * y) * (1 - Real.cos x)) * Real.exp (-y)) := by
    linear_combination (1 - Real.cos x) * (hexp1 + hexp3)
  rw [doubleSumDenom_eq_mul, Real.cosh_eq, div_add_div _ _ h1 h2, hnum, mul_div_assoc']

private noncomputable def doubleSumInner (y : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    (stirlingSecondLevel 2 n m : ℝ) * (-1 : ℝ) ^ (n - m) * ((2 * m).factorial : ℝ) *
      Real.cosh ((2 * m + 1 : ℝ) * y)

/-- Unconditional inner $k$-summation formula for $\mathfrak{B}_{2n}^{(-2k)}$ at every
$n \in \mathbb{N}$ and $y \in \mathbb{R}$:
$\sum_{k=0}^\infty \mathfrak{B}_{2n}^{(-2k)} \frac{y^{2k}}{(2k)!} =
\sum_{m=0}^n \genfrac{\{}{\}}{0pt}{}{n}{m}_2 (-1)^{n-m} (2m)! \cosh((2m + 1) y)$. -/
theorem hasSum_polyBernoulliLevel2_neg_two_mul_right (n : ℕ) (y : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
          (y ^ (2 * k) / ((2 * k).factorial : ℝ)))
      (∑ m ∈ Finset.range (n + 1),
        (stirlingSecondLevel 2 n m : ℝ) * (-1 : ℝ) ^ (n - m) * ((2 * m).factorial : ℝ) *
          Real.cosh ((2 * m + 1 : ℝ) * y)) := by
  have hm_sum : ∀ m ∈ Finset.range (n + 1),
      HasSum
        (fun k : ℕ ↦
          (stirlingSecondLevel 2 n m : ℝ) * (-1 : ℝ) ^ (n - m) * ((2 * m).factorial : ℝ) *
            ((2 * m + 1 : ℝ) * y) ^ (2 * k) / ((2 * k).factorial : ℝ))
        ((stirlingSecondLevel 2 n m : ℝ) * (-1 : ℝ) ^ (n - m) * ((2 * m).factorial : ℝ) *
          Real.cosh ((2 * m + 1 : ℝ) * y)) := fun m _ ↦
    ((Real.hasSum_cosh ((2 * m + 1 : ℝ) * y)).mul_left
      ((stirlingSecondLevel 2 n m : ℝ) * (-1 : ℝ) ^ (n - m) *
        ((2 * m).factorial : ℝ))).congr_fun fun k ↦ by ring
  refine (hasSum_sum hm_sum).congr_fun fun k ↦ ?_
  rw [polyBernoulliLevel2_two_mul]; push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (-2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_inv_eq_mul,
    mul_pow]
  ring

private noncomputable def doubleSumComplexRHS (y : ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (Complex.exp (y : ℂ) / (1 - Complex.exp (2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2) +
      Complex.exp (-(y : ℂ)) / (1 - Complex.exp (-2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2))

private lemma doubleSumComplexRHS_ofReal {x y : ℝ}
    (h1 : 1 - 2 * Real.exp (2 * y) * (1 - Real.cos x) ≠ 0)
    (h2 : 1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x) ≠ 0) :
    (doubleSumComplexRHS y (x : ℂ)).re =
      (2 * Real.cos x - 1) * Real.cosh y /
        (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2) := by
  have hsin2 : (2 * Real.sin (x / 2)) ^ 2 = 2 * (1 - Real.cos x) := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← two_mul_one_sub_cos x]
  have hcast :
      doubleSumComplexRHS y (x : ℂ) =
        (((1 / 2 : ℝ) *
          (Real.exp y / (1 - 2 * Real.exp (2 * y) * (1 - Real.cos x)) +
            Real.exp (-y) / (1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x))) : ℝ) : ℂ) := by
    dsimp only [doubleSumComplexRHS]
    rw [show (2 * Complex.sin ((x : ℂ) / 2)) ^ 2 = (((2 * Real.sin (x / 2)) ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, hsin2]
    push_cast; ring
  rw [hcast, Complex.ofReal_re, ← doubleSumRHS_eq_half_exp_add x y h1 h2]

private lemma norm_hasSum_two_mul_sin_half_pow_two_mul (m : ℕ) (z : ℂ) :
    HasSum
      (fun j : ℕ ↦
        ‖(-1 : ℂ) ^ j * ((2 * m).factorial : ℂ) / ((2 * (j + m)).factorial : ℂ) *
            (stirlingSecondLevel 2 (j + m) m : ℂ) * z ^ (2 * (j + m))‖)
      ((2 * Real.sinh (‖z‖ / 2)) ^ (2 * m)) := by
  have hC := complex_hasSum_two_mul_sin_half_pow_two_mul m (Complex.I * (‖z‖ : ℂ))
  have hsinI : Complex.sin (Complex.I * (‖z‖ : ℂ) / 2) = Complex.I * (Real.sinh (‖z‖ / 2) : ℂ) := by
    rw [show Complex.I * (‖z‖ : ℂ) / 2 = ((‖z‖ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sin_mul_I, mul_comm]
    push_cast; rfl
  have hlim :
      (-1 : ℂ) ^ m * (2 * Complex.sin (Complex.I * (‖z‖ : ℂ) / 2)) ^ (2 * m) =
        (((2 * Real.sinh (‖z‖ / 2)) ^ (2 * m) : ℝ) : ℂ) := by
    rw [hsinI, show 2 * (Complex.I * (Real.sinh (‖z‖ / 2) : ℂ)) =
        Complex.I * ((2 * Real.sinh (‖z‖ / 2) : ℝ) : ℂ) by push_cast; ring,
      mul_pow, pow_mul Complex.I 2 m, Complex.I_sq, ← mul_assoc, ← mul_pow, neg_mul, one_mul,
      neg_neg, one_pow, one_mul]
    push_cast; rfl
  have hC' := Complex.hasSum_re (hC.mul_left ((-1 : ℂ) ^ m))
  rw [hlim, Complex.ofReal_re] at hC'
  refine hC'.congr_fun fun j ↦ ?_
  have hpowI :
      (-1 : ℂ) ^ m * ((-1 : ℂ) ^ j * ((2 * m).factorial : ℂ) / ((2 * (j + m)).factorial : ℂ) *
          (stirlingSecondLevel 2 (j + m) m : ℂ) * (Complex.I * (‖z‖ : ℂ)) ^ (2 * (j + m))) =
        ((((2 * m).factorial : ℝ) / ((2 * (j + m)).factorial : ℝ) *
            (stirlingSecondLevel 2 (j + m) m : ℝ) * ‖z‖ ^ (2 * (j + m)) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul Complex.I 2 (j + m), Complex.I_sq]
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j + m) = 1 := by
      rw [← pow_add, ← pow_add, show m + j + (j + m) = 2 * (m + j) by omega,
        pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ m *
            ((-1 : ℂ) ^ j * ((2 * m).factorial : ℂ) / ((2 * (j + m)).factorial : ℂ) *
              (stirlingSecondLevel 2 (j + m) m : ℂ) *
              ((-1 : ℂ) ^ (j + m) * (‖z‖ : ℂ) ^ (2 * (j + m))))
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j + m)) *
            (((2 * m).factorial : ℂ) / ((2 * (j + m)).factorial : ℂ) *
              (stirlingSecondLevel 2 (j + m) m : ℂ) * (‖z‖ : ℂ) ^ (2 * (j + m))) := by ring
      _ = _ := by rw [hsign, one_mul]; push_cast; rfl
  rw [hpowI, Complex.ofReal_re]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]

private lemma norm_two_mul_sin_half_le (z : ℂ) :
    ‖2 * Complex.sin (z / 2)‖ ≤ 2 * Real.sinh (‖z‖ / 2) := by
  have h1 := complex_hasSum_two_mul_sin_half_pow_two_mul 1 z
  have h2 := norm_hasSum_two_mul_sin_half_pow_two_mul 1 z
  have hnorm_sq : ‖(2 * Complex.sin (z / 2)) ^ 2‖ ≤ (2 * Real.sinh (‖z‖ / 2)) ^ 2 := by
    rw [← h1.tsum_eq, ← h2.tsum_eq]; exact norm_tsum_le_tsum_norm h2.summable
  rw [norm_pow] at hnorm_sq
  have hle : 0 ≤ 2 * Real.sinh (‖z‖ / 2) :=
    mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by positivity))
  nlinarith [norm_nonneg (2 * Complex.sin (z / 2))]

private lemma norm_exp_mul_two_sin_sq_lt_one {y t : ℝ} (ht : |t| ≤ |y|) {z : ℂ}
    (hz : 2 * Real.exp |y| * Real.sinh (‖z‖ / 2) < 1) :
    ‖Complex.exp (2 * (t : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2‖ < 1 := by
  rw [norm_mul, norm_pow, show (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp, Complex.ofReal_re]
  have h1 : Real.exp (2 * t) ≤ (Real.exp |y|) ^ 2 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith [le_abs_self t, ht])
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_two_mul_sin_half_le z) 2
  have h4 : (2 * Real.exp |y| * Real.sinh (‖z‖ / 2)) ^ 2 < 1 :=
    pow_lt_one₀ (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity)))
      hz two_ne_zero
  calc Real.exp (2 * t) * ‖2 * Complex.sin (z / 2)‖ ^ 2
      ≤ (Real.exp |y|) ^ 2 * (2 * Real.sinh (‖z‖ / 2)) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    _ = (2 * Real.exp |y| * Real.sinh (‖z‖ / 2)) ^ 2 := by ring
    _ < 1 := h4

private lemma hasSum_doubleSumInner_complex {y : ℝ} {z : ℂ}
    (hz : 2 * Real.exp |y| * Real.sinh (‖z‖ / 2) < 1) :
    HasSum
      (fun n : ℕ ↦ (doubleSumInner y n : ℂ) * (z ^ (2 * n) / ((2 * n).factorial : ℂ)))
      (doubleSumComplexRHS y z) := by
  let h (m j : ℕ) : ℂ :=
    (-1 : ℂ) ^ j * ((2 * m).factorial : ℂ) / ((2 * (j + m)).factorial : ℂ) *
      (stirlingSecondLevel 2 (j + m) m : ℂ) * z ^ (2 * (j + m)) *
      Complex.cosh ((2 * m + 1 : ℂ) * (y : ℂ))
  have hcosh_eq : ∀ m : ℕ,
      Complex.cosh ((2 * m + 1 : ℂ) * (y : ℂ)) = ((Real.cosh ((2 * m + 1 : ℝ) * y) : ℝ) : ℂ) :=
    fun m ↦ by push_cast; rfl
  have hcosh_le : ∀ m : ℕ,
      Real.cosh ((2 * m + 1 : ℝ) * y) ≤ Real.exp |y| * (Real.exp |y|) ^ (2 * m) := fun m ↦ by
    have h2m : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
    have h1 : Real.exp ((2 * (m : ℝ) + 1) * y) ≤ Real.exp ((2 * (m : ℝ) + 1) * |y|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self y) h2m)
    have h2 : Real.exp (-((2 * (m : ℝ) + 1) * y)) ≤ Real.exp ((2 * (m : ℝ) + 1) * |y|) :=
      Real.exp_le_exp.mpr (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs y) h2m)
    have hpow : Real.exp ((2 * (m : ℝ) + 1) * |y|) = Real.exp |y| * (Real.exp |y|) ^ (2 * m) := by
      rw [add_mul, one_mul, Real.exp_add, ← Real.exp_nat_mul]; push_cast; ring
    rw [Real.cosh_eq, ← hpow]; linarith
  have hnorm_eq : ∀ m j : ℕ, ‖h m j‖ =
      ‖(-1 : ℂ) ^ j * ((2 * m).factorial : ℂ) / ((2 * (j + m)).factorial : ℂ) *
          (stirlingSecondLevel 2 (j + m) m : ℂ) * z ^ (2 * (j + m))‖ *
        Real.cosh ((2 * m + 1 : ℝ) * y) := fun m j ↦ by
    dsimp only [h]
    rw [norm_mul, hcosh_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  have hrow_norm : ∀ m : ℕ, Summable (fun j : ℕ ↦ ‖h m j‖) := fun m ↦
    ((norm_hasSum_two_mul_sin_half_pow_two_mul m z).summable.mul_right
      (Real.cosh ((2 * m + 1 : ℝ) * y))).congr fun j ↦ (hnorm_eq m j).symm
  have htsum_row : Summable (fun m : ℕ ↦ ∑' j : ℕ, ‖h m j‖) := by
    have hr : ‖(2 * Real.exp |y| * Real.sinh (‖z‖ / 2)) ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_lt_one₀ (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity)))
        hz two_ne_zero
    refine ((summable_geometric_of_norm_lt_one hr).mul_left (Real.exp |y|)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hm_sum : HasSum (fun j : ℕ ↦ ‖h m j‖)
        ((2 * Real.sinh (‖z‖ / 2)) ^ (2 * m) * Real.cosh ((2 * m + 1 : ℝ) * y)) :=
      ((norm_hasSum_two_mul_sin_half_pow_two_mul m z).mul_right
        (Real.cosh ((2 * m + 1 : ℝ) * y))).congr_fun fun j ↦ hnorm_eq m j
    rw [hm_sum.tsum_eq, show Real.exp |y| * ((2 * Real.exp |y| * Real.sinh (‖z‖ / 2)) ^ 2) ^ m =
        (2 * Real.sinh (‖z‖ / 2)) ^ (2 * m) * (Real.exp |y| * (Real.exp |y|) ^ (2 * m)) by
      rw [← pow_mul, mul_pow, mul_pow, mul_comm 2 m]; ring]
    exact mul_le_mul_of_nonneg_left (hcosh_le m)
      (pow_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by positivity))) _)
  have hprod_summ : Summable (Function.uncurry h) :=
    ((summable_prod_of_nonneg (f := fun p ↦ ‖Function.uncurry h p‖) (fun _ ↦ norm_nonneg _)).mpr
      ⟨hrow_norm, htsum_row⟩).of_norm
  have hsum_rows :
      HasSum (fun m : ℕ ↦ (2 * Complex.sin (z / 2)) ^ (2 * m) *
          Complex.cosh ((2 * m + 1 : ℂ) * (y : ℂ))) (doubleSumComplexRHS y z) := by
    have hbd2 : ‖Complex.exp (-2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2‖ < 1 := by
      have h0 := norm_exp_mul_two_sin_sq_lt_one (t := -y) (by rw [abs_neg]) hz
      rwa [show 2 * ((-y : ℝ) : ℂ) = -2 * (y : ℂ) by push_cast; ring] at h0
    have hg1 := (hasSum_geometric_of_norm_lt_one
      (norm_exp_mul_two_sin_sq_lt_one (le_refl _) hz)).mul_left (Complex.exp (y : ℂ))
    have hg2 := (hasSum_geometric_of_norm_lt_one hbd2).mul_left (Complex.exp (-(y : ℂ)))
    have hcomb := (hg1.add hg2).mul_left (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) *
        (Complex.exp (y : ℂ) * (1 - Complex.exp (2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2)⁻¹ +
          Complex.exp (-(y : ℂ)) *
            (1 - Complex.exp (-2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2)⁻¹) =
        doubleSumComplexRHS y z by simp only [doubleSumComplexRHS, div_eq_mul_inv]] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    have hex2 : -((2 * (m : ℂ) + 1) * (y : ℂ)) = -(y : ℂ) + (m : ℂ) * (-2 * (y : ℂ)) := by ring
    have hex1 : (2 * (m : ℂ) + 1) * (y : ℂ) = (y : ℂ) + (m : ℂ) * (2 * (y : ℂ)) := by ring
    rw [Complex.cosh, hex2, hex1, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_nat_mul]
    have hp1 : (Complex.exp (2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2) ^ m =
        Complex.exp (2 * (y : ℂ)) ^ m * (2 * Complex.sin (z / 2)) ^ (2 * m) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 m]
    have hp2 : (Complex.exp (-2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2) ^ m =
        Complex.exp (-2 * (y : ℂ)) ^ m * (2 * Complex.sin (z / 2)) ^ (2 * m) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 m]
    rw [hp1, hp2]; ring
  have hjoint_m : HasSum (Function.uncurry h) (doubleSumComplexRHS y z) := by
    have hrow : ∀ m : ℕ, HasSum (fun j : ℕ ↦ h m j)
        ((2 * Complex.sin (z / 2)) ^ (2 * m) * Complex.cosh ((2 * m + 1 : ℂ) * (y : ℂ))) :=
      fun m ↦ (complex_hasSum_two_mul_sin_half_pow_two_mul m z).mul_right _
    have htsum_eq : ∑' p : ℕ × ℕ, Function.uncurry h p = doubleSumComplexRHS y z := by
      rw [hprod_summ.tsum_prod]; exact (hsum_rows.congr_fun fun m ↦ by
        dsimp only [Function.uncurry]; exact (hrow m).tsum_eq).tsum_eq
    rw [← htsum_eq]; exact hprod_summ.hasSum
  let Φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 + p.1, p.1)
  have hΦ_inj : Function.Injective Φ := fun ⟨a, b⟩ ⟨c, d⟩ heq ↦ by
    simp only [Φ, Prod.mk.injEq] at heq; exact Prod.ext heq.2 (by omega)
  let g (n m : ℕ) : ℂ := if m ≤ n then h m (n - m) else 0
  have hg_sum : HasSum (Function.uncurry g) (doubleSumComplexRHS y z) := by
    rw [← hΦ_inj.hasSum_iff fun p hp ↦ ?_]
    · refine hjoint_m.congr_fun fun p ↦ ?_
      dsimp only [Function.comp_def, Function.uncurry, Φ, g]
      rw [ite_eq_left (Nat.le_add_left p.1 p.2), Nat.add_sub_cancel_right]
    · rcases p with ⟨n, m⟩
      dsimp only [Function.uncurry, g]
      split_ifs with hmn
      · exfalso; apply hp; exact ⟨(m, n - m), by simp [Φ, hmn]⟩
      · rfl
  have hg_row : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ g n m)
        ((doubleSumInner y n : ℂ) * (z ^ (2 * n) / ((2 * n).factorial : ℂ))) := fun n ↦ by
    have hfin : ∑ m ∈ Finset.range (n + 1), g n m =
        (doubleSumInner y n : ℂ) * (z ^ (2 * n) / ((2 * n).factorial : ℂ)) := by
      dsimp only [doubleSumInner]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [g, h]; rw [ite_eq_left hmn, Nat.sub_add_cancel hmn]; ring
    rw [← hfin]; exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      have hnm : ¬ m ≤ n := by rw [Finset.mem_range] at hm; omega
      simp [g, hnm]
  have hg_prod :
      HasSum (fun n : ℕ ↦ (doubleSumInner y n : ℂ) * (z ^ (2 * n) / ((2 * n).factorial : ℂ)))
        (∑' b : ℕ, ∑' c : ℕ, Function.uncurry g (b, c)) :=
    hg_sum.summable.prod.hasSum.congr_fun fun n ↦ by
      dsimp only [Function.uncurry]; exact (hg_row n).tsum_eq.symm
  rwa [← hg_sum.summable.tsum_prod, hg_sum.tsum_eq] at hg_prod

private lemma abs_sin_eq_sin_abs {u : ℝ} (hu : |u| ≤ Real.pi) :
    |Real.sin u| = Real.sin |u| := by
  rcases le_total 0 u with hnn | hnp
  · rw [abs_of_nonneg hnn] at hu ⊢
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hu)
  · rw [abs_of_nonpos hnp] at hu ⊢
    rw [← abs_neg (Real.sin u), ← Real.sin_neg]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hnp) hu)

private lemma abs_sin_lt_of_abs_lt_arcsin {u a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hu : |u| < Real.arcsin a) : |Real.sin u| < a := by
  have hlt_pi2 : Real.arcsin a < Real.pi / 2 := by
    simpa using Real.arcsin_lt_arcsin (by linarith) (show a < 1 by linarith) le_rfl
  rw [abs_sin_eq_sin_abs (hu.le.trans (hlt_pi2.le.trans (by linarith [Real.pi_pos])))]
  have hmono := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [abs_nonneg u, Real.pi_pos]) hlt_pi2.le hu
  rwa [Real.sin_arcsin (by linarith) (by linarith)] at hmono

private lemma doubleSumComplexRHS_differentiableOn {y : ℝ} {R : ℝ}
    (hR : R < 2 * Real.arcsin (Real.exp (-|y|) / 2)) :
    DifferentiableOn ℂ (doubleSumComplexRHS y) (Metric.closedBall 0 R) := by
  have hexp_pos : 0 < Real.exp (-|y|) / 2 := by positivity
  have hexp_le : Real.exp (-|y|) / 2 ≤ 1 / 2 := by
    have : Real.exp (-|y|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg y))
    linarith
  have hR_bound : 2 * Real.arcsin (Real.exp (-|y|) / 2) ≤ Real.pi / 3 := by
    have hle := Real.arcsin_le_arcsin hexp_le
    have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 :=
      Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have hdenom_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      1 - Complex.exp (2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2 ≠ 0 ∧
      1 - Complex.exp (-2 * (y : ℂ)) * (2 * Complex.sin (z / 2)) ^ 2 ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ < 2 * Real.arcsin (Real.exp (-|y|) / 2) :=
      (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz : ‖z‖ ≤ R).trans_lt hR
    set w : ℂ := z / 2
    have hwn : ‖w‖ < Real.arcsin (Real.exp (-|y|) / 2) := by
      dsimp only [w]; rw [norm_div, Complex.norm_ofNat]; linarith
    have hw_pi6 : ‖w‖ < Real.pi / 6 := hwn.trans_le (by linarith)
    have hsin_im : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [Complex.sin_add, Complex.add_im, Complex.mul_im, Complex.mul_im,
        Complex.cos_mul_I, Complex.sin_mul_I, Complex.mul_im, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        add_zero, zero_mul, mul_one, zero_add]
    have hsin_ne : ∀ t : ℝ, |t| ≤ |y| →
        1 - Complex.exp (2 * (t : ℂ)) * (2 * Complex.sin w) ^ 2 ≠ 0 := by
      intro t ht hzero
      have hsq_eq : (Complex.sin w) ^ 2 = ((((1 / 4 : ℝ) * Real.exp (-2 * t)) : ℝ) : ℂ) := by
        have h1 : Complex.exp (2 * (t : ℂ)) * (4 * (Complex.sin w) ^ 2) = 1 := by
          linear_combination -hzero + Complex.exp (2 * (t : ℂ)) * (by ring :
            (2 * Complex.sin w) ^ 2 = 4 * (Complex.sin w) ^ 2)
        have hexp_inv : Complex.exp (2 * (t : ℂ)) * Complex.exp (-2 * (t : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        have h2 : (Complex.sin w) ^ 2 = (1 / 4 : ℂ) * Complex.exp (-2 * (t : ℂ)) := by
          calc (Complex.sin w) ^ 2
              = (1 / 4 : ℂ) * ((Complex.exp (-2 * (t : ℂ)) * Complex.exp (2 * (t : ℂ))) *
                  (4 * (Complex.sin w) ^ 2)) := by
                rw [mul_comm (Complex.exp (-2 * (t : ℂ))), hexp_inv, one_mul]; ring
            _ = (1 / 4 : ℂ) * (Complex.exp (-2 * (t : ℂ)) *
                  (Complex.exp (2 * (t : ℂ)) * (4 * (Complex.sin w) ^ 2))) := by ring
            _ = (1 / 4 : ℂ) * Complex.exp (-2 * (t : ℂ)) := by rw [h1, mul_one]
        rw [h2]; push_cast; rfl
      have hpos_r : (0 : ℝ) < (1 / 4 : ℝ) * Real.exp (-2 * t) := by positivity
      have him0 : (Complex.sin w).im = 0 := by
        have hsq_im := congrArg Complex.im hsq_eq
        have hsq_re := congrArg Complex.re hsq_eq
        rw [sq, Complex.mul_im, Complex.ofReal_im] at hsq_im
        rw [sq, Complex.mul_re, Complex.ofReal_re] at hsq_re
        rcases mul_eq_zero.mp (show (Complex.sin w).re * (Complex.sin w).im = 0 by linarith) with
          hre | him
        · exfalso; rw [hre] at hsq_re; nlinarith [sq_nonneg (Complex.sin w).im]
        · exact him
      rw [hsin_im] at him0
      have hcos_pos : 0 < Real.cos w.re := Real.cos_pos_of_mem_Ioo (abs_lt.mp
        ((Complex.abs_re_le_norm w).trans_lt (hw_pi6.trans (by linarith [Real.pi_pos]))))
      have hwim0 : w.im = 0 :=
        Real.sinh_eq_zero.mp ((mul_eq_zero.mp him0).resolve_left hcos_pos.ne')
      have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim0])
      rw [hw_real, ← Complex.ofReal_sin, ← Complex.ofReal_pow] at hsq_eq
      have hsq_real := congrArg Complex.re hsq_eq
      rw [Complex.ofReal_re, Complex.ofReal_re] at hsq_real
      have habs_sin : |Real.sin w.re| = Real.exp (-t) / 2 := by
        refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp ?_
        rw [sq_abs, hsq_real, div_pow, ← Real.exp_nat_mul]; norm_num; ring
      have hsin_lt := abs_sin_lt_of_abs_lt_arcsin hexp_pos.le hexp_le
        ((Complex.abs_re_le_norm w).trans_lt hwn)
      have hexp_ge : Real.exp (-|y|) / 2 ≤ Real.exp (-t) / 2 := by gcongr; linarith [le_abs_self t]
      linarith
    exact ⟨hsin_ne y (le_refl _), by simpa [neg_mul] using hsin_ne (-y) (by rw [abs_neg])⟩
  intro z hz
  have hsin : DifferentiableAt ℂ (fun u : ℂ ↦ 2 * Complex.sin (u / 2)) z :=
    (Complex.differentiable_sin.differentiableAt.comp z
      (differentiableAt_id.div_const (2 : ℂ))).const_mul (2 : ℂ)
  refine ((((differentiableAt_const (Complex.exp (y : ℂ))).div
    ((hsin.pow 2).const_mul (Complex.exp (2 * (y : ℂ))) |>.const_sub 1)
    (hdenom_ne z hz).1).add
    ((differentiableAt_const (Complex.exp (-(y : ℂ)))).div
    ((hsin.pow 2).const_mul (Complex.exp (-2 * (y : ℂ))) |>.const_sub 1)
    (hdenom_ne z hz).2)) |>.const_mul (1 / 2 : ℂ)).differentiableWithinAt

private lemma hasSum_ofScalars_even {c_even : ℕ → ℂ} {w s : ℂ}
    (hs : HasSum (fun n : ℕ ↦ c_even n * w ^ (2 * n)) s) :
    HasSum (fun r : ℕ ↦
      FormalMultilinearSeries.ofScalars ℂ
        (fun k ↦ if k % 2 = 0 then c_even (k / 2) else 0) r (fun _ ↦ w)) s := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    dsimp only at hab; omega
  rw [← hinj.hasSum_iff fun r hr ↦ ?_]
  · refine hs.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ite_eq_left (by omega : (2 * n) % 2 = 0), show (2 * n) / 2 = n by omega]
  · rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; apply hr; exact ⟨m, by dsimp only; omega⟩
    · rw [FormalMultilinearSeries.ofScalars_apply_eq, ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0),
        zero_smul]

private lemma hasSum_doubleSumInner_real {x y : ℝ}
    (hx : |x| < Real.pi / 3) (hxy : 2 * Real.exp |y| * |Real.sin (x / 2)| < 1) :
    HasSum
      (fun n : ℕ ↦ doubleSumInner y n * (x ^ (2 * n) / ((2 * n).factorial : ℝ)))
      ((2 * Real.cos x - 1) * Real.cosh y /
        (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2)) := by
  let a := Real.exp (-|y|) / 2
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / 2 := by
    have : Real.exp (-|y|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg y))
    dsimp only [a]; linarith
  let r_y : ℝ := 2 * Real.arsinh a
  let R_y : ℝ := 2 * Real.arcsin a
  have hry_pos : 0 < r_y := by dsimp only [r_y]; linarith [Real.arsinh_pos_iff.mpr ha_pos]
  have hx_lt_Ry : |x| < R_y := by
    have hx2_le : |x / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.pi_pos]
    have hx2_eq : |x / 2| = Real.arcsin |Real.sin (x / 2)| := by
      rw [abs_sin_eq_sin_abs (hx2_le.trans (by linarith [Real.pi_pos])),
        Real.arcsin_sin (by linarith [abs_nonneg (x / 2), Real.pi_pos]) hx2_le]
    have hsin_lt_a : |Real.sin (x / 2)| < a := by
      dsimp only [a]
      calc |Real.sin (x / 2)| < 1 / (2 * Real.exp |y|) :=
            (lt_div_iff₀ (by positivity)).mpr (by linarith)
        _ = Real.exp (-|y|) / 2 := by rw [Real.exp_neg]; ring
    have harc_lt := Real.arcsin_lt_arcsin (by linarith [abs_nonneg (Real.sin (x / 2))]) hsin_lt_a
      (ha_le.trans (by norm_num))
    rw [← hx2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at harc_lt
    dsimp only [R_y]; linarith
  let c_even : ℕ → ℂ := fun n ↦ (doubleSumInner y n : ℂ) / ((2 * n).factorial : ℂ)
  let c : ℕ → ℂ := fun k ↦ if k % 2 = 0 then c_even (k / 2) else 0
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let r₀ : NNReal := ⟨r_y / 2, by linarith⟩
  have hr₀_pos : 0 < r₀ := by change (0 : ℝ) < r_y / 2; linarith
  have hr₀_lt : (r₀ : ℝ) < r_y := by change r_y / 2 < r_y; linarith
  have hz_cond : ∀ w : ℂ, ‖w‖ < r_y → 2 * Real.exp |y| * Real.sinh (‖w‖ / 2) < 1 := by
    intro w hw
    have hs := Real.sinh_strictMono (by dsimp only [r_y] at hw; linarith : ‖w‖ / 2 < Real.arsinh a)
    rw [Real.sinh_arsinh] at hs
    have hcalc : 2 * Real.exp |y| * a = 1 := by
      dsimp only [a]; rw [Real.exp_neg]
      have : Real.exp |y| ≠ 0 := (Real.exp_pos _).ne'; field_simp [this]
    nlinarith [Real.exp_pos |y|]
  have hinner_nn : ∀ n : ℕ, 0 ≤ doubleSumInner y n := fun n ↦ by
    have hsum : HasSum (fun k : ℕ ↦ (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
        (y ^ (2 * k) / ((2 * k).factorial : ℝ))) (doubleSumInner y n) :=
      hasSum_polyBernoulliLevel2_neg_two_mul_right n y
    rw [← hsum.tsum_eq]
    refine tsum_nonneg fun k ↦ mul_nonneg ?_ (div_nonneg ?_ (Nat.cast_nonneg _))
    · exact_mod_cast polyBernoulliLevel2_nonneg_of_nonpos (by omega) (2 * n)
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg y) k
  have hF_r₀ : HasSum (fun r : ℕ ↦ p r (fun _ ↦ (r₀ : ℂ))) (doubleSumComplexRHS y (r₀ : ℂ)) :=
    hasSum_ofScalars_even ((hasSum_doubleSumInner_complex
      (hz_cond (r₀ : ℂ) (by simpa using hr₀_lt))).congr_fun fun n ↦ by dsimp only [c_even]; ring)
  have hp_summ_r₀ : Summable (fun r : ℕ ↦ ‖p r‖ * (r₀ : ℝ) ^ r) := by
    refine (Complex.hasSum_re hF_r₀).summable.congr fun r ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      FormalMultilinearSeries.ofScalars_norm]
    dsimp only [c, c_even]
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, ite_eq_left (by omega : (2 * m) % 2 = 0), show (2 * m) / 2 = m by omega,
        norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
        abs_of_nonneg (hinner_nn m), ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    · rw [ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0), norm_zero, zero_mul, zero_mul,
        Complex.zero_re]
  have hp_ball_r₀ : HasFPowerSeriesOnBall (doubleSumComplexRHS y) p 0 r₀ :=
    { r_le := p.le_radius_of_summable_norm hp_summ_r₀
      r_pos := ENNReal.coe_pos.mpr hr₀_pos
      hasSum := fun {w} hw ↦ by
        rw [zero_add]; exact hasSum_ofScalars_even ((hasSum_doubleSumInner_complex
          (hz_cond w ((by simpa [Metric.mem_eball] using hw : ‖w‖ < (r₀ : ℝ)).trans
            hr₀_lt))).congr_fun fun n ↦ by dsimp only [c_even]; ring) }
  obtain ⟨R', hxR', hR'_lt⟩ := exists_between hx_lt_Ry
  let Rnn : NNReal := ⟨R', ((abs_nonneg x).trans_lt hxR').le⟩
  have hRnn_pos : 0 < Rnn := (abs_nonneg x).trans_lt hxR'
  have hp_ball_Rnn : HasFPowerSeriesOnBall (doubleSumComplexRHS y) p 0 Rnn :=
    hp_ball_r₀.exchange_radius ((doubleSumComplexRHS_differentiableOn hR'_lt).hasFPowerSeriesOnBall
      hRnn_pos)
  have hx_mem : (x : ℂ) ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
      Complex.norm_real, Real.norm_eq_abs]
    exact hxR'
  have hx_re := Complex.hasSum_re (hp_ball_Rnn.hasSum hx_mem)
  rw [zero_add] at hx_re
  have hden := doubleSumDenom_pos hxy
  rw [doubleSumDenom_eq_mul] at hden
  have h1 : 1 - 2 * Real.exp (2 * y) * (1 - Real.cos x) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hden; exact lt_irrefl 0 hden
  have h2 : 1 - 2 * Real.exp (-2 * y) * (1 - Real.cos x) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hden; exact lt_irrefl 0 hden
  rw [doubleSumComplexRHS_ofReal h1 h2] at hx_re
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    dsimp only at hab; omega
  have hx_even :
      HasSum (fun n : ℕ ↦ (p (2 * n) (fun _ ↦ (x : ℂ))).re)
        ((2 * Real.cos x - 1) * Real.cosh y /
          (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2)) := by
    refine (hinj.hasSum_iff fun r hr ↦ ?_).mpr hx_re
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; apply hr; exact ⟨m, by dsimp only; omega⟩
    · dsimp only [p, c]
      rw [FormalMultilinearSeries.ofScalars_apply_eq,
        ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0), zero_smul, Complex.zero_re]
  refine hx_even.congr_fun fun n ↦ ?_
  dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  dsimp only [c, c_even]
  rw [ite_eq_left (by omega : (2 * n) % 2 = 0), show (2 * n) / 2 = n by omega,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- Corrected Theorem `th:doublesum` (`main.tex`, line 608), joint
`HasSum` over $\mathbb{N} \times \mathbb{N}$ on the sharp convergence domain $|x| < \pi / 3$ and
$2 e^{|y|} |\sin(x / 2)| < 1$:
$\sum_{(n, k) \in \mathbb{N} \times \mathbb{N}} \mathfrak{B}_{2n}^{(-2k)} \frac{x^{2n}}{(2n)!}
\frac{y^{2k}}{(2k)!} = \frac{(2\cos x - 1)\cosh y}
{4(1 - \cos x)(1 - \cosh(2y)) + (2\cos x - 1)^2}$. -/
theorem hasSum_polyBernoulliLevel2_neg_two_mul_double {x y : ℝ}
    (hx : |x| < Real.pi / 3) (hxy : 2 * Real.exp |y| * |Real.sin (x / 2)| < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        (polyBernoulliLevel2 (-2 * (p.2 : ℤ)) (2 * p.1) : ℝ) *
          (x ^ (2 * p.1) / ((2 * p.1).factorial : ℝ)) *
          (y ^ (2 * p.2) / ((2 * p.2).factorial : ℝ)))
      ((2 * Real.cos x - 1) * Real.cosh y /
        (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2)) := by
  let a (n k : ℕ) : ℝ :=
    (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
      (x ^ (2 * n) / ((2 * n).factorial : ℝ)) *
      (y ^ (2 * k) / ((2 * k).factorial : ℝ))
  have ha_nn : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry a p := fun ⟨n, k⟩ ↦ by
    refine mul_nonneg (mul_nonneg ?_ (div_nonneg ?_ (Nat.cast_nonneg _)))
      (div_nonneg ?_ (Nat.cast_nonneg _))
    · exact_mod_cast polyBernoulliLevel2_nonneg_of_nonpos (by omega) (2 * n)
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg y) k
  have hrow : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ a n k) (doubleSumInner y n * (x ^ (2 * n) / ((2 * n).factorial : ℝ))) :=
    fun n ↦ ((hasSum_polyBernoulliLevel2_neg_two_mul_right n y).mul_right
      (x ^ (2 * n) / ((2 * n).factorial : ℝ))).congr_fun fun k ↦ by dsimp only [a]; ring
  have houter := hasSum_doubleSumInner_real hx hxy
  have hprod_summ : Summable (Function.uncurry a) :=
    (summable_prod_of_nonneg (f := Function.uncurry a) ha_nn).mpr
      ⟨fun n ↦ (hrow n).summable, houter.summable.congr fun n ↦ (hrow n).tsum_eq.symm⟩
  have htsum :
      ∑' p : ℕ × ℕ, Function.uncurry a p =
        (2 * Real.cos x - 1) * Real.cosh y /
          (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2) := by
    rw [hprod_summ.tsum_prod]; dsimp only [Function.uncurry]
    exact (houter.congr_fun fun n ↦ (hrow n).tsum_eq).tsum_eq
  rw [← htsum]; exact hprod_summ.hasSum

/-- Corrected Theorem `th:doublesum`, iterated `HasSum` form: for $|x| < \pi / 3$ and
$2 e^{|y|} |\sin(x / 2)| < 1$,
$\sum_{n=0}^\infty \left(\sum_{k=0}^\infty \mathfrak{B}_{2n}^{(-2k)} \frac{y^{2k}}{(2k)!}\right)
\frac{x^{2n}}{(2n)!} = \frac{(2\cos x - 1)\cosh y}
{4(1 - \cos x)(1 - \cosh(2y)) + (2\cos x - 1)^2}$. -/
theorem hasSum_polyBernoulliLevel2_neg_two_mul_iterated {x y : ℝ}
    (hx : |x| < Real.pi / 3) (hxy : 2 * Real.exp |y| * |Real.sin (x / 2)| < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑' k : ℕ,
          (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
            (y ^ (2 * k) / ((2 * k).factorial : ℝ))) *
          (x ^ (2 * n) / ((2 * n).factorial : ℝ)))
      ((2 * Real.cos x - 1) * Real.cosh y /
        (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2)) := by
  refine (hasSum_doubleSumInner_real hx hxy).congr_fun fun n ↦ ?_
  rw [(hasSum_polyBernoulliLevel2_neg_two_mul_right n y).tsum_eq]; rfl

/-- Corrected Theorem `th:doublesum`, iterated `tsum` form on the sharp domain $|x| < \pi / 3$
and $2 e^{|y|} |\sin(x / 2)| < 1$. -/
theorem tsum_tsum_polyBernoulliLevel2_neg_two_mul {x y : ℝ}
    (hx : |x| < Real.pi / 3) (hxy : 2 * Real.exp |y| * |Real.sin (x / 2)| < 1) :
    ∑' n : ℕ, ∑' k : ℕ,
        (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
          (x ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          (y ^ (2 * k) / ((2 * k).factorial : ℝ)) =
      (2 * Real.cos x - 1) * Real.cosh y /
        (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2) := by
  have hprod := (hasSum_polyBernoulliLevel2_neg_two_mul_double hx hxy).summable
  rw [← hprod.tsum_prod]
  exact (hasSum_polyBernoulliLevel2_neg_two_mul_double hx hxy).tsum_eq

/-- Corrected Theorem `th:doublesum`, swapped iterated `tsum` form on the sharp domain
$|x| < \pi / 3$ and $2 e^{|y|} |\sin(x / 2)| < 1$. -/
theorem tsum_tsum_polyBernoulliLevel2_neg_two_mul_swap {x y : ℝ}
    (hx : |x| < Real.pi / 3) (hxy : 2 * Real.exp |y| * |Real.sin (x / 2)| < 1) :
    ∑' k : ℕ, ∑' n : ℕ,
        (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
          (x ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          (y ^ (2 * k) / ((2 * k).factorial : ℝ)) =
      (2 * Real.cos x - 1) * Real.cosh y /
        (4 * (1 - Real.cos x) * (1 - Real.cosh (2 * y)) + (2 * Real.cos x - 1) ^ 2) := by
  have hprod := (hasSum_polyBernoulliLevel2_neg_two_mul_double hx hxy).summable
  rw [hprod.tsum_comm]
  exact tsum_tsum_polyBernoulliLevel2_neg_two_mul hx hxy

/-! ### Non-vacuity and erratum witness -/

private lemma doubleSum_hyp_pi_div_four :
    |Real.pi / 4| < Real.pi / 3 ∧
      2 * Real.exp |(0 : ℝ)| * |Real.sin (Real.pi / 4 / 2)| < 1 := by
  refine ⟨by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos], ?_⟩
  have hsin2 := two_mul_one_sub_cos (Real.pi / 4)
  have hsq2 : (1 : ℝ) < √2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin_sq : 4 * Real.sin (Real.pi / 8) ^ 2 < 1 := by
    rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring, Real.cos_pi_div_four] at hsin2; linarith
  have hsin_lt : 2 * |Real.sin (Real.pi / 8)| < 1 := by
    have h1 : (2 * |Real.sin (Real.pi / 8)|) ^ 2 < 1 := by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq_abs]; exact hsin_sq
    nlinarith [abs_nonneg (Real.sin (Real.pi / 8))]
  simpa [show Real.pi / 4 / 2 = Real.pi / 8 by ring] using hsin_lt

/-- Counterexample showing the printed Section 6 formula (line 608) fails at $(x, y) = (\pi / 4, 0)$
due to expanding $(2\sin(x/2))^2$ as $1 - \cos x$ instead of $2(1 - \cos x)$: the double sum
evaluates to $1 / (\sqrt{2} - 1) \ne \sqrt{2}$. -/
theorem polyBernoulliLevel2_neg_two_mul_ne_printed :
    (∑' n : ℕ, ∑' k : ℕ,
        (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
          ((Real.pi / 4) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          ((0 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ))) ≠
      Real.cos (Real.pi / 4) * Real.cosh 0 /
        (2 * (1 - Real.cos (Real.pi / 4)) * (1 - Real.cosh (2 * 0)) +
          (Real.cos (Real.pi / 4)) ^ 2) := by
  obtain ⟨hx, hxy⟩ := doubleSum_hyp_pi_div_four
  rw [tsum_tsum_polyBernoulliLevel2_neg_two_mul hx hxy, Real.cos_pi_div_four]
  simp only [mul_zero, Real.cosh_zero, sub_self, zero_add, mul_one]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne1 : √2 - 1 ≠ 0 := fun h0 ↦ by have : √2 = 1 := sub_eq_zero.mp h0; nlinarith
  have hne2 : √2 ≠ 0 := by positivity
  intro heq
  have hc1 : (2 * (√2 / 2) - 1) / (2 * (√2 / 2) - 1) ^ 2 = (√2 - 1)⁻¹ := by
    field_simp [hne1]
  have hc2 : (√2 / 2) / (√2 / 2) ^ 2 = √2 := by
    field_simp [hne2]; rw [hsq2]
  rw [hc1, hc2] at heq
  have hm : 1 = (√2 - 1) * √2 := by
    calc (1 : ℝ) = (√2 - 1) * (√2 - 1)⁻¹ := (mul_inv_cancel₀ hne1).symm
      _ = (√2 - 1) * √2 := by rw [heq]
  nlinarith

/-- Non-vacuity and erratum witness verifying Sections 5 and 6 at concrete values ($n = 2, k = 1$,
$(x, y) = (0, 1)$, and $(x, y) = (\pi / 4, 0)$ where the corrected `th:doublesum` value
$1 / (\sqrt{2} - 1)$ strictly differs from the printed expression $\sqrt{2}$). -/
theorem exists_polyCauchyAndDoubleSum_witness :
    Nontrivial ℝ ∧
      (∑ m ∈ Finset.Icc 1 2, ∑ l ∈ Finset.Icc 1 m,
          (-4 : ℚ) ^ (2 - m) / ((2 * m).factorial : ℚ) *
            (stirlingFirstLevel 2 2 m : ℚ) * (stirlingFirstLevel 2 m l : ℚ) *
            polyBernoulliLevel2 1 (2 * l) = -17 / 15) ∧
      (∑ m ∈ Finset.Icc 1 2, ∑ l ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ (2 - m) * (4 : ℚ) ^ (m - l) * ((2 * m).factorial : ℚ) *
            (stirlingSecondLevel 2 2 m : ℚ) * (stirlingSecondLevel 2 m l : ℚ) *
            polyCauchyLevel2 1 (2 * l) = 62 / 15) ∧
      ((1 / ((2 * 2).factorial : ℚ)) *
          ∑ m ∈ Finset.range 3,
            (stirlingFirstLevel 2 2 m : ℚ) * polyBernoulliLevel2 1 (2 * m) =
        1 / (5 : ℚ)) ∧
      (∑ m ∈ Finset.range 3,
          (stirlingSecondLevel 2 2 m : ℚ) * (4 : ℚ) ^ (2 - m) *
            polyCauchyLevel2 1 (2 * m) =
        1 / (5 : ℚ)) ∧
      (∑' n : ℕ, ∑' k : ℕ,
          (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
            ((0 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            ((1 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
        Real.cosh 1) ∧
      (∑' n : ℕ, ∑' k : ℕ,
          (polyBernoulliLevel2 (-2 * (k : ℤ)) (2 * n) : ℝ) *
            ((Real.pi / 4) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            ((0 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ)) ≠
        Real.cos (Real.pi / 4) * Real.cosh 0 /
          (2 * (1 - Real.cos (Real.pi / 4)) * (1 - Real.cosh (2 * 0)) +
            (Real.cos (Real.pi / 4)) ^ 2)) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, polyBernoulliLevel2_neg_two_mul_ne_printed⟩
  · rw [← polyCauchyLevel2_two_mul_eq_sum_polyBernoulliLevel2 1 (by decide),
      show (2 * 2 : ℕ) = 2 * 2 by rfl, polyCauchyLevel2_two_mul, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [stirlingFirstLevel_succ_zero, stirlingFirstLevel_self]
    have h21 : stirlingFirstLevel 2 2 1 = 1 := by decide
    rw [h21]; norm_num
  · rw [← polyBernoulliLevel2_two_mul_eq_sum_polyCauchyLevel2 1 (by decide),
      show (2 * 2 : ℕ) = 4 by rfl, polyBernoulliLevel2_four_right]
    norm_num
  · have h := sum_stirlingFirstLevel_mul_polyBernoulliLevel2 1 2; norm_num at h; exact h
  · have h := sum_stirlingSecondLevel_mul_polyCauchyLevel2 1 2; norm_num at h; exact h
  · have hsum := tsum_tsum_polyBernoulliLevel2_neg_two_mul (x := (0 : ℝ)) (y := (1 : ℝ))
      (by simp [Real.pi_pos]) (by simp)
    have hrhs :
        (2 * Real.cos 0 - 1) * Real.cosh 1 /
            (4 * (1 - Real.cos 0) * (1 - Real.cosh (2 * 1)) + (2 * Real.cos 0 - 1) ^ 2) =
          Real.cosh 1 := by
      simp only [Real.cos_zero]; ring
    exact hsum.trans hrhs

end Papers.arxiv_2104_09726
