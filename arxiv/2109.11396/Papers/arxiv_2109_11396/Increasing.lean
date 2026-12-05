module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. P. Glasby and G. R. Paseman, "On the maximum of the weighted binomial sum
2^{-r} \sum_{i=0}^r \binom{m}{i}", arXiv:2109.11396, https://arxiv.org/abs/2109.11396
(published in The Electronic Journal of Combinatorics, 2022-04-01,
https://doi.org/10.37236/10751). Original paper copyright (c) 2021-2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2109_11396.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Positivity
import Papers.arxiv_2109_11396.Unimodality

/-!
# Weighted Binomial Sums: Monotonicity on the Increasing Range and Floor Tables

This module formalizes the exact floor table for $f_m(r) = 2^{-r} \sum_{i=0}^r \binom{m}{i}$
($6 \le m \le 15$), the small-parameter exception cases where the maximum occurs at $r_0 - 1$ or
ties at $m = 1$, the proof that $f_m(0) < f_m(1) < \cdots < f_m(r_0)$ for all
$m \notin \{0, 1, 3, 6, 9, 12\}$, and the upper bound $\sum_{i=0}^s \binom{3s}{i} / \binom{3s}{s}
< \frac{2s}{s + 1} < 2$ for $s > 4$.

## Main declarations

* `Papers.arxiv_2109_11396.natFloor_weightedBinomSum_eq`,
  `Papers.arxiv_2109_11396.intFloor_weightedBinomSum_eq`: exact formulas for
  $\lfloor f_m(r) \rfloor$ as integer division $s_m(r) / 2^r$.
* `Papers.arxiv_2109_11396.table_data_floors`: exact list of integer parts
  $\lfloor f_m(r) \rfloor$ for $0 \le r \le m$ and $6 \le m \le 15$.
* `Papers.arxiv_2109_11396.weightedBinomSum_rZero_lt_pred_of_mem`,
  `Papers.arxiv_2109_11396.weightedBinomSum_one_tie`: small-parameter cases
  $m \in \{0, 3, 6, 9, 12\}$ and the tie $f_1(0) = f_1(1) = 1$.
* `Papers.arxiv_2109_11396.binomPrefixSum_three_mul_lt_choose_succ`: the strict binomial prefix
  inequality $s_{3s}(s) < \binom{3s}{s+1}$ for $s > 4$.
* `Papers.arxiv_2109_11396.weightedBinomSum_rZero_sub_one_lt_rZero`,
  `Papers.arxiv_2109_11396.weightedBinomSum_strictMonoOn_rZero`: strict increase
  $f_m(r_0 - 1) < f_m(r_0)$ and $f_m(0) < f_m(1) < \cdots < f_m(r_0)$ for all
  $m \notin \{0, 1, 3, 6, 9, 12\}$.
* `Papers.arxiv_2109_11396.choose_three_mul_succ_eq`,
  `Papers.arxiv_2109_11396.binomPrefixSum_three_mul_div_choose_lt`,
  `Papers.arxiv_2109_11396.binomPrefixSum_three_mul_div_choose_lt_two`: asymptotic upper bound
  $s_{3s}(s) / \binom{3s}{s} < 2s / (s + 1) < 2$ for $s > 4$.

## Source correspondence

Formalizes Section 2 small-parameter claims, Table 1 ($6 \le m \le 15$), Section 3 Theorem 6, and
the upper-bound half of Remark 7 of S. P. Glasby and G. R. Paseman, arXiv:2109.11396v2
(2022-04-01 EJC source).
-/

public section

namespace Papers.arxiv_2109_11396

section FloorTable

/-- The natural-number floor of $f_m(r)$ equals the integer quotient
$\left(\sum_{i=0}^r \binom{m}{i}\right) / 2^r$. -/
theorem natFloor_weightedBinomSum_eq (m r : ℕ) :
    Nat.floor (weightedBinomSum m r) = binomPrefixSum m r / 2 ^ r := by
  rw [weightedBinomSum_def]
  have hpow : (2 : ℝ) ^ r = ((2 ^ r : ℕ) : ℝ) := by norm_cast
  rw [hpow, Nat.floor_div_eq_div]

/-- The integer floor of $f_m(r)$ equals the cast of the integer quotient
$\left(\sum_{i=0}^r \binom{m}{i}\right) / 2^r$. -/
theorem intFloor_weightedBinomSum_eq (m r : ℕ) :
    Int.floor (weightedBinomSum m r) = ((binomPrefixSum m r / 2 ^ r : ℕ) : ℤ) := by
  rw [← natFloor_weightedBinomSum_eq, Int.natCast_floor_eq_floor (weightedBinomSum_pos m r).le]

/-- Exact integer parts $\lfloor f_m(r) \rfloor$ for $0 \le r \le m$ and $6 \le m \le 15$. -/
theorem table_data_floors :
    (List.range 7).map (fun r ↦ Nat.floor (weightedBinomSum 6 r)) =
      [1, 3, 5, 5, 3, 1, 1] ∧
    (List.range 8).map (fun r ↦ Nat.floor (weightedBinomSum 7 r)) =
      [1, 4, 7, 8, 6, 3, 1, 1] ∧
    (List.range 9).map (fun r ↦ Nat.floor (weightedBinomSum 8 r)) =
      [1, 4, 9, 11, 10, 6, 3, 1, 1] ∧
    (List.range 10).map (fun r ↦ Nat.floor (weightedBinomSum 9 r)) =
      [1, 5, 11, 16, 16, 11, 7, 3, 1, 1] ∧
    (List.range 11).map (fun r ↦ Nat.floor (weightedBinomSum 10 r)) =
      [1, 5, 14, 22, 24, 19, 13, 7, 3, 1, 1] ∧
    (List.range 12).map (fun r ↦ Nat.floor (weightedBinomSum 11 r)) =
      [1, 6, 16, 29, 35, 32, 23, 14, 7, 3, 1, 1] ∧
    (List.range 13).map (fun r ↦ Nat.floor (weightedBinomSum 12 r)) =
      [1, 6, 19, 37, 49, 49, 39, 25, 14, 7, 3, 1, 1] ∧
    (List.range 14).map (fun r ↦ Nat.floor (weightedBinomSum 13 r)) =
      [1, 7, 23, 47, 68, 74, 64, 45, 27, 15, 7, 3, 1, 1] ∧
    (List.range 15).map (fun r ↦ Nat.floor (weightedBinomSum 14 r)) =
      [1, 7, 26, 58, 91, 108, 101, 77, 50, 29, 15, 7, 3, 1, 1] ∧
    (List.range 16).map (fun r ↦ Nat.floor (weightedBinomSum 15 r)) =
      [1, 8, 30, 72, 121, 154, 155, 128, 89, 54, 30, 15, 7, 3, 1, 1] := by
  simp only [natFloor_weightedBinomSum_eq, binomPrefixSum_def]
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

end FloorTable

section SmallCases

/-- For $m \in \{0, 3, 6, 9, 12\}$, the weighted binomial sum decreases at the last step
$f_m(r_0) < f_m(r_0 - 1)$. -/
theorem weightedBinomSum_rZero_lt_pred_of_mem {m : ℕ}
    (hm : m ∈ ({0, 3, 6, 9, 12} : Finset ℕ)) :
    weightedBinomSum m (rZero m) < weightedBinomSum m (rZero m - 1) := by
  rcases table_rZero_values with
    ⟨h0, -, -, h3, -, -, h6, -, -, h9, -, -, h12⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · linarith [h0.1, h0.2]
  · linarith [h3.1, h3.2]
  · linarith [h6.1, h6.2]
  · linarith [h9.1, h9.2]
  · linarith [h12.1, h12.2]

/-- At $m = 1$, the maximum value $1$ is attained at both $r = 0$ and $r = 1$. -/
theorem weightedBinomSum_one_tie :
    weightedBinomSum 1 0 = 1 ∧ weightedBinomSum 1 1 = 1 :=
  ⟨weightedBinomSum_zero 1, weightedBinomSum_self 1⟩

end SmallCases

section IncreasingRange

private lemma lt_of_natFloor_lt {a b : ℝ} (h : Nat.floor a < Nat.floor b) : a < b :=
  lt_of_not_ge fun hba ↦ absurd h (not_lt.mpr (Nat.floor_mono hba))

private lemma floor_lt_of_row {m r k₁ k₂ : ℕ} {row : List ℕ} (hr : r < m)
    (hrow : (List.range (m + 1)).map (fun j ↦ Nat.floor (weightedBinomSum m j)) = row)
    (h1 : row[r]? = some k₁) (h2 : row[r + 1]? = some k₂) (hk : k₁ < k₂) :
    weightedBinomSum m r < weightedBinomSum m (r + 1) := by
  have hfl1 : Nat.floor (weightedBinomSum m r) = k₁ := by
    have hget := congrArg (fun l ↦ l[r]?) hrow
    rw [h1] at hget
    simpa [show r < m + 1 by omega] using hget
  have hfl2 : Nat.floor (weightedBinomSum m (r + 1)) = k₂ := by
    have hget := congrArg (fun l ↦ l[r + 1]?) hrow
    rw [h2] at hget
    simpa [show r + 1 < m + 1 by omega] using hget
  exact lt_of_natFloor_lt (by omega)

private lemma ratioX_three_mul_lt_half {t k : ℕ} (ht : 6 ≤ t) (hk4 : 4 ≤ k) (hkt : k ≤ t) :
    ratioX (3 * t) t k < 1 / 2 := by
  have h4 : ratioX (3 * t) t 4 < 1 / 2 := by
    rw [ratioX_def]
    have hden : (0 : ℝ) < (3 * (t : ℝ)) - t + 4 := by
      have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    push_cast
    rw [div_lt_div_iff₀ hden (by norm_num)]
    linarith
  rcases eq_or_lt_of_le hk4 with rfl | h4k
  · exact h4
  · exact (ratioX_strictAnti h4k hkt (by omega)).trans h4

private lemma tailSumS_three_mul_lt_two {t : ℕ} (ht : 6 ≤ t) :
    tailSumS (3 * t) t 3 < 2 := by
  have hbound : ∀ d : ℕ, d ≤ t - 3 →
      0 < tailSumS (3 * t) t (t - d) ∧ tailSumS (3 * t) t (t - d) < 2 := by
    intro d hd
    induction d with
    | zero =>
      rw [Nat.sub_zero, tailSumS_self]
      norm_num
    | succ d ih =>
      have ih' := ih (by omega)
      have hlt : t - (d + 1) < t := by omega
      have hsucc : t - (d + 1) + 1 = t - d := by omega
      rw [tailSumS_recurrence hlt, hsucc]
      have hx_pos : 0 < ratioX (3 * t) t (t - d) := ratioX_pos (by omega) (by omega)
      have hx_lt : ratioX (3 * t) t (t - d) < 1 / 2 :=
        ratioX_three_mul_lt_half ht (by omega) (by omega)
      have hmul_pos : 0 < ratioX (3 * t) t (t - d) * tailSumS (3 * t) t (t - d) :=
        mul_pos hx_pos ih'.1
      have hmul_lt : ratioX (3 * t) t (t - d) * tailSumS (3 * t) t (t - d) < 1 := by
        nlinarith [ih'.1, ih'.2]
      exact ⟨by linarith, by linarith⟩
  have h3 := hbound (t - 3) le_rfl
  have hsub : t - (t - 3) = 3 := by omega
  rw [hsub] at h3
  exact h3.2

private lemma one_add_ratioX_three_mul_le_inv_zero {t : ℕ} (ht : 6 ≤ t) :
    1 + ratioX (3 * t) t 1 * (1 + ratioX (3 * t) t 2 * (1 + 2 * ratioX (3 * t) t 3)) ≤
      (ratioX (3 * t) t 0)⁻¹ := by
  have hx0 : (ratioX (3 * t) t 0)⁻¹ = (2 * (t : ℝ)) / ((t : ℝ) + 1) := by
    rw [ratioX_def, inv_div]
    push_cast
    ring
  have hx1 : ratioX (3 * t) t 1 = (t : ℝ) / (2 * (t : ℝ) + 1) := by
    rw [ratioX_def]
    push_cast
    ring
  have hx2 : ratioX (3 * t) t 2 = ((t : ℝ) - 1) / (2 * (t : ℝ) + 2) := by
    rw [ratioX_def]
    push_cast
    ring
  have hx3 : ratioX (3 * t) t 3 = ((t : ℝ) - 2) / (2 * (t : ℝ) + 3) := by
    rw [ratioX_def]
    push_cast
    ring
  rw [hx0, hx1, hx2, hx3, ← sub_nonneg]
  have hdiff : (2 * (t : ℝ)) / ((t : ℝ) + 1) -
      (1 + (t : ℝ) / (2 * (t : ℝ) + 1) *
        (1 + ((t : ℝ) - 1) / (2 * (t : ℝ) + 2) *
          (1 + 2 * (((t : ℝ) - 2) / (2 * (t : ℝ) + 3))))) =
      ((3 * (t : ℝ) + 1) * ((t : ℝ) - 6)) /
        ((2 * (t : ℝ) + 1) * (2 * (t : ℝ) + 2) * (2 * (t : ℝ) + 3)) := by
    field_simp
    ring
  rw [hdiff]
  have ht6 : (0 : ℝ) ≤ (t : ℝ) - 6 := by
    have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  positivity

/-- For all $s > 4$, the binomial prefix sum satisfies $\sum_{i=0}^s \binom{3s}{i} <
\binom{3s}{s+1}$. -/
theorem binomPrefixSum_three_mul_lt_choose_succ {s : ℕ} (hs : 4 < s) :
    binomPrefixSum (3 * s) s < (3 * s).choose (s + 1) := by
  rcases eq_or_lt_of_le (by omega : 5 ≤ s) with rfl | hs5
  · rw [← weightedBinomSum_lt_succ_iff,
      show (3 * 5 : ℕ) = 15 from rfl, show (5 + 1 : ℕ) = 6 from rfl]
    exact floor_lt_of_row (by omega) table_data_floors.2.2.2.2.2.2.2.2.2 rfl rfl (by omega)
  · have hs6 : 6 ≤ s := hs5
    rw [binomPrefixSum_lt_iff_tailSumS_lt (by omega)]
    have hx1 : 0 < ratioX (3 * s) s 1 := ratioX_pos (by omega) (by omega)
    have hx2 : 0 < ratioX (3 * s) s 2 := ratioX_pos (by omega) (by omega)
    have hx3 : 0 < ratioX (3 * s) s 3 := ratioX_pos (by omega) (by omega)
    have hS3 : tailSumS (3 * s) s 3 < 2 := tailSumS_three_mul_lt_two hs6
    have hS2 : tailSumS (3 * s) s 2 < 1 + 2 * ratioX (3 * s) s 3 := by
      rw [tailSumS_recurrence (by omega : 2 < s)]
      nlinarith
    have hS1 : tailSumS (3 * s) s 1 < 1 + ratioX (3 * s) s 2 * (1 + 2 * ratioX (3 * s) s 3) := by
      rw [tailSumS_recurrence (by omega : 1 < s)]
      nlinarith
    have hS0 : tailSumS (3 * s) s 0 <
        1 + ratioX (3 * s) s 1 * (1 + ratioX (3 * s) s 2 * (1 + 2 * ratioX (3 * s) s 3)) := by
      rw [tailSumS_recurrence (by omega : 0 < s)]
      nlinarith
    exact hS0.trans_le (one_add_ratioX_three_mul_le_inv_zero hs6)

/-- For $m \notin \{0, 1, 3, 6, 9, 12\}$, the weighted binomial sum strictly increases at the final
step up to $r_0$: $f_m(r_0 - 1) < f_m(r_0)$. -/
theorem weightedBinomSum_rZero_sub_one_lt_rZero {m : ℕ}
    (hm : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ)) :
    weightedBinomSum m (rZero m - 1) < weightedBinomSum m (rZero m) := by
  by_cases hm15 : m < 15
  · have hnot : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 6 ∧ m ≠ 9 ∧ m ≠ 12 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases table_rZero_values with
      ⟨-, -, h2, -, h4, h5, -, h7, h8, -, h10, h11, -⟩
    have hm_cases : m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 11 ∨
        m = 13 ∨ m = 14 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [h2.1, h2.2]
    · linarith [h4.1, h4.2]
    · linarith [h5.1, h5.2]
    · linarith [h7.1, h7.2]
    · linarith [h8.1, h8.2]
    · linarith [h10.1, h10.2]
    · linarith [h11.1, h11.2]
    · have hr : rZero 13 = 5 := rZero_three_mul_add_one 4
      rw [hr]
      exact floor_lt_of_row (by omega) table_data_floors.2.2.2.2.2.2.2.1 rfl rfl (by omega)
    · have hr : rZero 14 = 5 := rZero_three_mul_add_two 4
      rw [hr]
      exact floor_lt_of_row (by omega) table_data_floors.2.2.2.2.2.2.2.2.1 rfl rfl (by omega)
  · set t := m / 3
    have ht : 4 < t := by omega
    have hbase : binomPrefixSum (3 * t) t < (3 * t).choose (t + 1) :=
      binomPrefixSum_three_mul_lt_choose_succ ht
    have hq : m = 3 * t ∨ m = 3 * t + 1 ∨ m = 3 * t + 2 := by omega
    rcases hq with hm_eq | hm_eq | hm_eq
    · rw [hm_eq, rZero_three_mul, Nat.add_sub_cancel, weightedBinomSum_lt_succ_iff]
      exact hbase
    · rw [hm_eq, rZero_three_mul_add_one, Nat.add_sub_cancel, weightedBinomSum_lt_succ_iff]
      exact binomPrefixSum_lt_choose_succ_of_le (by omega) hbase.le
    · have h1 := binomPrefixSum_lt_choose_succ_of_le (by omega : t < 3 * t) hbase.le
      rw [hm_eq, rZero_three_mul_add_two, Nat.add_sub_cancel, weightedBinomSum_lt_succ_iff]
      exact binomPrefixSum_lt_choose_succ_of_le (by omega) h1.le

/-- For $m \notin \{0, 1, 3, 6, 9, 12\}$, $f_m$ is strictly increasing on $\{0, 1, \dots, r_0\}$. -/
theorem weightedBinomSum_strictMonoOn_rZero {m : ℕ}
    (hm : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ)) :
    StrictMonoOn (weightedBinomSum m) (Set.Icc 0 (rZero m)) := by
  intro a ha b hb hab
  have hmono := (weightedBinomSum_strictMonoOn_rZero_sub_one m).monotoneOn
  have hstep := weightedBinomSum_rZero_sub_one_lt_rZero hm
  have hrpos : 0 < rZero m := rZero_pos m
  have ha' : a ≤ rZero m - 1 := by
    have : b ≤ rZero m := hb.2
    omega
  rcases eq_or_lt_of_le hb.2 with rfl | hblt
  · exact (hmono ⟨ha.1, ha'⟩ ⟨Nat.zero_le _, le_rfl⟩ ha').trans_lt hstep
  · exact weightedBinomSum_strictMonoOn_rZero_sub_one m
      ⟨ha.1, ha'⟩ ⟨hb.1, by omega⟩ hab

/-- Exact ratio identity $\binom{3s}{s+1} = \frac{2s}{s+1}\binom{3s}{s}$ for $s > 0$. -/
theorem choose_three_mul_succ_eq {s : ℕ} (hs : 0 < s) :
    ((3 * s).choose (s + 1) : ℝ) = (2 * (s : ℝ) / ((s : ℝ) + 1)) * ((3 * s).choose s : ℝ) := by
  have hlt : s < 3 * s := by omega
  rw [choose_succ_eq_inv_ratioX_zero_mul hlt]
  congr 1
  rw [ratioX_def, inv_div]
  push_cast
  ring

/-- For all $s > 4$, the normalized binomial prefix sum satisfies
$\frac{1}{\binom{3s}{s}} \sum_{i=0}^s \binom{3s}{i} < \frac{2s}{s+1}$. -/
theorem binomPrefixSum_three_mul_div_choose_lt {s : ℕ} (hs : 4 < s) :
    (binomPrefixSum (3 * s) s : ℝ) / ((3 * s).choose s : ℝ) <
      2 * (s : ℝ) / ((s : ℝ) + 1) := by
  have hlt_real : (binomPrefixSum (3 * s) s : ℝ) < ((3 * s).choose (s + 1) : ℝ) :=
    Nat.cast_lt.mpr (binomPrefixSum_three_mul_lt_choose_succ hs)
  have hs0 : 0 < s := by omega
  rw [choose_three_mul_succ_eq hs0] at hlt_real
  have hpos : (0 : ℝ) < ((3 * s).choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact (div_lt_iff₀ hpos).mpr hlt_real

/-- For all $s > 4$, the normalized binomial prefix sum satisfies
$\frac{1}{\binom{3s}{s}} \sum_{i=0}^s \binom{3s}{i} < 2$. -/
theorem binomPrefixSum_three_mul_div_choose_lt_two {s : ℕ} (hs : 4 < s) :
    (binomPrefixSum (3 * s) s : ℝ) / ((3 * s).choose s : ℝ) < 2 := by
  have h1 := binomPrefixSum_three_mul_div_choose_lt hs
  have h2 : 2 * (s : ℝ) / ((s : ℝ) + 1) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact h1.trans h2

end IncreasingRange

end Papers.arxiv_2109_11396
