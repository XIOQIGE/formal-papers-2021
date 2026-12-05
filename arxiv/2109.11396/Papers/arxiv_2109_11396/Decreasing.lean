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

public import Papers.arxiv_2109_11396.Basic

import Papers.arxiv_2109_11396.PolynomialCoeff
import Papers.arxiv_2109_11396.Unimodality

/-!
# Weighted Binomial Sums: Decreasing Tail Analysis

This module proves that the weighted binomial sum $f_m(r) = 2^{-r} \sum_{i=0}^r \binom{m}{i}$
strictly decreases on $\{r_0(m), r_0(m) + 1, \dots, m\}$ for every $m \ge 2$, where
$r_0(m) = \lfloor m / 3 \rfloor + 1$.

The proof first establishes the tail binomial sum lower bound for $m = 3 r - 1$ by iterating the
inverse backward ratios $X_k^{-1}$ to express the iterated tail threshold as the rational function
$A_{j-2}(r) / B_{j-2}(r)$ and applying the polynomial sign bounds for $A_i(r)$ and $B_i(r)$. It
then combines the resulting step-down $f_m(r_0 + 1) < f_m(r_0)$ with unimodality of $f_m$.

## Main declarations

* `Papers.arxiv_2109_11396.sum_Icc_sub_gt_choose_succ`: lower bound
  $\binom{3r-1}{r+1} < \sum_{i=r-j}^r \binom{3r-1}{i}$ for $j \ge 4$ and
  $j \le r \le \binom{j+2}{2}$.
* `Papers.arxiv_2109_11396.choose_three_mul_pred_succ_lt_binomPrefixSum`: prefix-sum bound
  $\binom{3 r_0 - 1}{r_0 + 1} < s_{3 r_0 - 1}(r_0)$ for every $r_0 \ge 1$.
* `Papers.arxiv_2109_11396.weightedBinomSum_rZero_succ_lt`: strict decrease
  $f_m(r_0(m) + 1) < f_m(r_0(m))$ for $m \ge 2$.
* `Papers.arxiv_2109_11396.weightedBinomSum_strictAntiOn_rZero`: strict antitonicity of $f_m$
  on $\{r_0(m), \dots, m\}$ for $m \ge 2$.

## Source correspondence

Formalizes Section 4 decreasing-tail results of S. P. Glasby and G. R. Paseman,
arXiv:2109.11396v2 (2022-04-01 EJC source):
* Lemma 10: `sum_Icc_sub_gt_choose_succ`.
* Proof of Theorem 8 ($m = 3 r_0 - 1$ prefix inequality):
  `choose_three_mul_pred_succ_lt_binomPrefixSum`.
* Theorem 8: `weightedBinomSum_rZero_succ_lt` and
  `weightedBinomSum_strictAntiOn_rZero` (together with `weightedBinomSum_self` from `Basic.lean`).
-/

public section

namespace Papers.arxiv_2109_11396

section IteratedRatios

private noncomputable def iterRatioU (m r : ℕ) : ℕ → ℝ
  | 0 => (ratioX m r 0)⁻¹ - 1
  | k + 1 => (ratioX m r (k + 1))⁻¹ * iterRatioU m r k - 1

private noncomputable def partialTailT (m r k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc k j, ∏ l ∈ Finset.Icc (k + 1) i, ratioX m r l

private lemma partialTailT_zero (m r j : ℕ) :
    partialTailT m r 0 j = headSumT m r j := by
  rw [partialTailT, headSumT_def]
  have hset : Finset.Icc 0 j = Finset.range (j + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hset]

private lemma partialTailT_self (m r j : ℕ) : partialTailT m r j j = 1 := by
  rw [partialTailT, Finset.Icc_self, Finset.sum_singleton]
  have h : Finset.Icc (j + 1) j = ∅ := Finset.Icc_eq_empty (by omega)
  rw [h, Finset.prod_empty]

private lemma partialTailT_step {m r k j : ℕ} (hk : k < j) :
    partialTailT m r k j = 1 + ratioX m r (k + 1) * partialTailT m r (k + 1) j := by
  rw [partialTailT, partialTailT]
  have hIcc : Finset.Icc k j = insert k (Finset.Icc (k + 1) j) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hempty : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.prod_empty, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hki : k + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hprod : Finset.Icc (k + 1) i = insert (k + 1) (Finset.Icc (k + 1 + 1) i) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hprod, Finset.prod_insert (by simp)]

private lemma inv_ratioX_zero_lt_headSumT_iff_iterRatioU_step {m r j k : ℕ}
    (hkj : k < j) (hj : j ≤ r) (hr : r < m) :
    (ratioX m r 0)⁻¹ < headSumT m r j ↔
      iterRatioU m r k < ratioX m r (k + 1) * partialTailT m r (k + 1) j := by
  induction k with
  | zero =>
    rw [← partialTailT_zero, partialTailT_step hkj, iterRatioU]
    constructor <;> intro h <;> linarith
  | succ k ih =>
    have hkj' : k < j := Nat.lt_of_succ_lt hkj
    rw [ih hkj', partialTailT_step hkj, iterRatioU]
    have hxpos : 0 < ratioX m r (k + 1) := ratioX_pos (by omega) hr
    have hinvpos : 0 < (ratioX m r (k + 1))⁻¹ := inv_pos.mpr hxpos
    constructor
    · intro h
      have hmul : (ratioX m r (k + 1))⁻¹ * iterRatioU m r k <
          (ratioX m r (k + 1))⁻¹ *
            (ratioX m r (k + 1) * (1 + ratioX m r (k + 1 + 1) * partialTailT m r (k + 1 + 1) j)) :=
        mul_lt_mul_of_pos_left h hinvpos
      rw [inv_mul_cancel_left₀ hxpos.ne'] at hmul
      linarith
    · intro h
      have h1 : (ratioX m r (k + 1))⁻¹ * iterRatioU m r k <
          1 + ratioX m r (k + 1 + 1) * partialTailT m r (k + 1 + 1) j := by
        linarith
      have hmul : ratioX m r (k + 1) * ((ratioX m r (k + 1))⁻¹ * iterRatioU m r k) <
          ratioX m r (k + 1) * (1 + ratioX m r (k + 1 + 1) * partialTailT m r (k + 1 + 1) j) :=
        mul_lt_mul_of_pos_left h1 hxpos
      rwa [mul_inv_cancel_left₀ hxpos.ne'] at hmul

private lemma inv_ratioX_zero_lt_headSumT_iff_iterRatioU_lt {m r j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ r) (hr : r < m) :
    (ratioX m r 0)⁻¹ < headSumT m r j ↔ iterRatioU m r (j - 1) < ratioX m r j := by
  have hk : j - 1 < j := by omega
  have h := inv_ratioX_zero_lt_headSumT_iff_iterRatioU_step hk hj hr
  have hk1 : j - 1 + 1 = j := by omega
  rwa [hk1, partialTailT_self, mul_one] at h

private lemma ratioX_three_mul_pred {r k : ℕ} (hr : 1 ≤ r) :
    ratioX (3 * r - 1) r k = ((r : ℝ) - k + 1) / (2 * (r : ℝ) + k - 1) := by
  rw [ratioX_def]
  have h1 : 1 ≤ 3 * r := by omega
  rw [Nat.cast_sub h1]
  push_cast
  ring

private lemma iterRatioU_three_mul_pred_three {r : ℕ} (hr : 4 ≤ r) :
    iterRatioU (3 * r - 1) r 3 =
      (((polyA 2).eval (r : ℤ) : ℤ) : ℝ) / (((polyB 2).eval (r : ℤ) : ℤ) : ℝ) := by
  have hr1 : 1 ≤ r := by omega
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : (r : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (r : ℝ) ≠ 0 := by linarith
  have h3 : (r : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (r : ℝ) - 2 ≠ 0 := by linarith
  have hu0 : iterRatioU (3 * r - 1) r 0 = ((r : ℝ) - 2) / ((r : ℝ) + 1) := by
    rw [iterRatioU, ratioX_three_mul_pred hr1, Nat.cast_zero, inv_div]
    have hden : (r : ℝ) - 0 + 1 = (r : ℝ) + 1 := by ring
    rw [hden, div_sub_one h1]
    congr 1
    ring
  have hu1 : iterRatioU (3 * r - 1) r 1 = ((r : ℝ) - 5) / ((r : ℝ) + 1) := by
    rw [iterRatioU, hu0, ratioX_three_mul_pred hr1, Nat.cast_one, inv_div, div_mul_div_comm]
    have hsub1 : (r : ℝ) - 1 + 1 = (r : ℝ) := by ring
    rw [hsub1, div_sub_one (mul_ne_zero h2 h1), div_eq_div_iff (mul_ne_zero h2 h1) h1]
    ring
  have hu2 : iterRatioU (3 * r - 1) r 2 =
      ((r : ℝ) ^ 2 - 9 * (r : ℝ) - 4) / (((r : ℝ) - 1) * ((r : ℝ) + 1)) := by
    rw [iterRatioU, hu1, ratioX_three_mul_pred hr1, inv_div, div_mul_div_comm]
    push_cast
    have hsub2 : (r : ℝ) - 2 + 1 = (r : ℝ) - 1 := by ring
    rw [hsub2, div_sub_one (mul_ne_zero h3 h1),
      div_eq_div_iff (mul_ne_zero h3 h1) (mul_ne_zero h3 h1)]
    ring
  rw [iterRatioU, hu2, ratioX_three_mul_pred hr1, inv_div, div_mul_div_comm,
    polyA_eval_two, polyB_eval_two]
  push_cast
  have hsub3 : (r : ℝ) - 3 + 1 = (r : ℝ) - 2 := by ring
  have hB2 : (r : ℝ) ^ 2 - 3 * (r : ℝ) + 2 ≠ 0 := by nlinarith
  rw [hsub3, div_sub_one (mul_ne_zero h4 (mul_ne_zero h3 h1)),
    div_eq_div_iff (mul_ne_zero h4 (mul_ne_zero h3 h1)) hB2]
  ring

private lemma iterRatioU_three_mul_pred_eq {i r : ℕ} (hi : 2 ≤ i) (hr : i + 2 ≤ r) :
    iterRatioU (3 * r - 1) r (i + 1) =
      (((polyA i).eval (r : ℤ) : ℤ) : ℝ) / (((polyB i).eval (r : ℤ) : ℤ) : ℝ) := by
  induction i, hi using Nat.le_induction with
  | base => exact iterRatioU_three_mul_pred_three hr
  | succ i hi ih =>
    have hr1 : 1 ≤ r := by omega
    have hprev : i + 2 ≤ r := by omega
    rw [iterRatioU, ih hprev, ratioX_three_mul_pred hr1, inv_div, div_mul_div_comm,
      polyA_eval_succ hi (r : ℤ), polyB_eval_succ i (r : ℤ)]
    push_cast
    have hB_pos : (0 : ℝ) < (((polyB i).eval (r : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast polyB_eval_nat_pos (by omega : i + 1 ≤ r)
    have hr_cast : ((i : ℝ) + 3) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsub_eq : (r : ℝ) - ((i : ℝ) + 1 + 1) + 1 = (r : ℝ) - ((i : ℝ) + 1) := by ring
    have hsub_ne : (r : ℝ) - ((i : ℝ) + 1) ≠ 0 := by linarith
    have hden_ne : ((r : ℝ) - ((i : ℝ) + 1)) * (((polyB i).eval (r : ℤ) : ℤ) : ℝ) ≠ 0 :=
      mul_ne_zero hsub_ne hB_pos.ne'
    rw [hsub_eq, div_sub_one hden_ne, div_eq_div_iff hden_ne hden_ne]
    ring

end IteratedRatios

section MainTheorems

/-- For natural numbers $j \ge 4$ and $r$ with $j \le r \le \binom{j+2}{2}$, the tail binomial sum
satisfies $\binom{3r-1}{r+1} < \sum_{i=r-j}^r \binom{3r-1}{i}$. -/
theorem sum_Icc_sub_gt_choose_succ {j r : ℕ} (hj : 4 ≤ j) (hr1 : j ≤ r)
    (hr2 : r ≤ (j + 2).choose 2) :
    (3 * r - 1).choose (r + 1) < ∑ i ∈ Finset.Icc (r - j) r, (3 * r - 1).choose i := by
  have hrm : r < 3 * r - 1 := by omega
  rw [← sum_choose_sub_eq_sum_Icc hr1, sum_choose_sub_gt_iff_headSumT_gt hr1 hrm,
    inv_ratioX_zero_lt_headSumT_iff_iterRatioU_lt (by omega) hr1 hrm]
  have hij : j - 2 + 1 = j - 1 := by omega
  have hr_ge : j - 2 + 2 ≤ r := by omega
  have hr_le : r ≤ (j - 2 + 4).choose 2 := by
    have hadd : j - 2 + 4 = j + 2 := by omega
    rwa [hadd]
  have hU : iterRatioU (3 * r - 1) r (j - 1) =
      (((polyA (j - 2)).eval (r : ℤ) : ℤ) : ℝ) /
        (((polyB (j - 2)).eval (r : ℤ) : ℤ) : ℝ) := by
    rw [← hij]
    exact iterRatioU_three_mul_pred_eq (by omega) hr_ge
  have hA_neg : (((polyA (j - 2)).eval (r : ℤ) : ℤ) : ℝ) < 0 := by
    exact_mod_cast polyA_eval_nat_neg (by omega) hr_le
  have hB_pos : (0 : ℝ) < (((polyB (j - 2)).eval (r : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast polyB_eval_nat_pos (by omega : j - 2 + 1 ≤ r)
  have hU_neg : iterRatioU (3 * r - 1) r (j - 1) < 0 := by
    rw [hU]
    exact div_neg_of_neg_of_pos hA_neg hB_pos
  have hX_pos : 0 < ratioX (3 * r - 1) r j := ratioX_pos hr1 hrm
  exact hU_neg.trans hX_pos

/-- For every natural number $r_0 \ge 1$,
$\binom{3 r_0 - 1}{r_0 + 1} < s_{3 r_0 - 1}(r_0)$. -/
theorem choose_three_mul_pred_succ_lt_binomPrefixSum (r0 : ℕ) (hr0 : 1 ≤ r0) :
    (3 * r0 - 1).choose (r0 + 1) < binomPrefixSum (3 * r0 - 1) r0 := by
  by_cases hr4 : 4 ≤ r0
  · have hr_le : r0 ≤ (r0 + 2).choose 2 := by
      have hsub : r0 + 2 - 1 = r0 + 1 := by omega
      rw [Nat.choose_two_right, hsub, Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    have hgt := sum_Icc_sub_gt_choose_succ hr4 le_rfl hr_le
    have hsum : ∑ i ∈ Finset.Icc (r0 - r0) r0, (3 * r0 - 1).choose i =
        binomPrefixSum (3 * r0 - 1) r0 := by
      rw [Nat.sub_self, binomPrefixSum_def]
      congr 1
      ext k
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rwa [hsum] at hgt
  · have hcases : r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [binomPrefixSum_succ, binomPrefixSum_zero]
      decide
    · rw [binomPrefixSum_succ, binomPrefixSum_succ, binomPrefixSum_zero]
      decide
    · rw [binomPrefixSum_succ, binomPrefixSum_succ, binomPrefixSum_succ, binomPrefixSum_zero]
      decide

/-- For every $m \ge 2$, the weighted binomial sum strictly decreases one step past $r_0(m)$:
$f_m(r_0(m) + 1) < f_m(r_0(m))$. -/
theorem weightedBinomSum_rZero_succ_lt {m : ℕ} (hm : 2 ≤ m) :
    weightedBinomSum m (rZero m + 1) < weightedBinomSum m (rZero m) := by
  rw [weightedBinomSum_succ_lt_iff]
  set r0 := rZero m
  have hr0_pos : 1 ≤ r0 := rZero_pos m
  have hbase : (3 * r0 - 1).choose (r0 + 1) < binomPrefixSum (3 * r0 - 1) r0 :=
    choose_three_mul_pred_succ_lt_binomPrefixSum r0 hr0_pos
  have hm_cases : m = 3 * r0 - 1 ∨ m = 3 * r0 - 2 ∨ m = 3 * r0 - 3 := by
    change m = 3 * rZero m - 1 ∨ m = 3 * rZero m - 2 ∨ m = 3 * rZero m - 3
    rw [rZero_def]
    omega
  rcases hm_cases with hm1 | hm2 | hm3
  · rwa [hm1]
  · rw [hm2]
    have hlt1 : r0 < 3 * r0 - 1 := by omega
    have h1 := choose_succ_lt_binomPrefixSum_pred_of_le hlt1 hbase.le
    have hsub : 3 * r0 - 1 - 1 = 3 * r0 - 2 := by omega
    rwa [hsub] at h1
  · rw [hm3]
    have hlt1 : r0 < 3 * r0 - 1 := by omega
    have h1 := choose_succ_lt_binomPrefixSum_pred_of_le hlt1 hbase.le
    have hsub1 : 3 * r0 - 1 - 1 = 3 * r0 - 2 := by omega
    rw [hsub1] at h1
    have hlt2 : r0 < 3 * r0 - 2 := by omega
    have h2 := choose_succ_lt_binomPrefixSum_pred_of_le hlt2 h1.le
    have hsub2 : 3 * r0 - 2 - 1 = 3 * r0 - 3 := by omega
    rwa [hsub2] at h2

/-- For every $m \ge 2$, the weighted binomial sum $f_m$ is strictly decreasing on
$\{r_0(m), r_0(m) + 1, \dots, m\}$. -/
theorem weightedBinomSum_strictAntiOn_rZero {m : ℕ} (hm : 2 ≤ m) :
    StrictAntiOn (weightedBinomSum m) (Set.Icc (rZero m) m) := by
  have hstep : weightedBinomSum m (rZero m + 1) < weightedBinomSum m (rZero m) :=
    weightedBinomSum_rZero_succ_lt hm
  obtain ⟨rStar, _, _, _, _, hmono, hanti⟩ := weightedBinomSum_unimodal_exists hm
  have hr_le : rStar ≤ rZero m := by
    by_contra hlt
    have hr_lt : rZero m < rStar := Nat.lt_of_not_ge hlt
    have hlt_val : weightedBinomSum m (rZero m) < weightedBinomSum m (rZero m + 1) :=
      hmono ⟨Nat.zero_le _, hr_lt.le⟩ ⟨Nat.zero_le _, hr_lt⟩ (Nat.lt_succ_self _)
    linarith
  have hanti_succ : StrictAntiOn (weightedBinomSum m) (Set.Icc (rZero m + 1) m) :=
    hanti.mono (Set.Icc_subset_Icc_left (by omega))
  intro a ha b hb hab
  have hbm : b ≤ m := hb.2
  rcases eq_or_lt_of_le ha.1 with rfl | hlt_a
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt_b
    · exact hstep
    · have hb_mem : b ∈ Set.Icc (rZero m + 1) m := ⟨hlt_b.le, hbm⟩
      have hs_mem : rZero m + 1 ∈ Set.Icc (rZero m + 1) m := ⟨le_rfl, by omega⟩
      exact (hanti_succ hs_mem hb_mem hlt_b).trans hstep
  · have ha_mem : a ∈ Set.Icc (rZero m + 1) m := ⟨hlt_a, ha.2⟩
    have hb_mem : b ∈ Set.Icc (rZero m + 1) m := ⟨by omega, hbm⟩
    exact hanti_succ ha_mem hb_mem hab

end MainTheorems

end Papers.arxiv_2109_11396
