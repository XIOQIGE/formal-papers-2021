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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weighted Binomial Sums: Basic Definitions and Core Ratio API

This module defines the weighted binomial sum $f_m(r) = 2^{-r} \sum_{i=0}^r \binom{m}{i}$, its
candidate maximizing index $r_0 = \lfloor m / 3 \rfloor + 1$, the binomial prefix sums and their
ratios, and the auxiliary ratio products $X_i$, $S_j$, and $T_j$, together with their core API and
recurrences.

## Main declarations

* `Papers.arxiv_2109_11396.rZero`: candidate maximizing index $r_0 = \lfloor m/3 \rfloor + 1$.
* `Papers.arxiv_2109_11396.binomPrefixSum`: prefix sum $s_m(r) = \sum_{i=0}^r \binom{m}{i}$.
* `Papers.arxiv_2109_11396.weightedBinomSum`: weighted sum $f_m(r) = 2^{-r} s_m(r)$.
* `Papers.arxiv_2109_11396.prefixRatio`: consecutive prefix-sum ratio
  $t_m(r) = s_m(r+1) / s_m(r)$.
* `Papers.arxiv_2109_11396.chooseRatio`: consecutive binomial ratio
  $c_m(r) = \binom{m}{r+1} / \binom{m}{r}$.
* `Papers.arxiv_2109_11396.ratioX`, `Papers.arxiv_2109_11396.tailSumS`,
  `Papers.arxiv_2109_11396.headSumT`: backward ratio sequence $X_i$ and partial sums $S_j$ and
  $T_j$.

## Source correspondence

Formalizes Section 1 definitions and Section 2 (definitions in Lemma 4, Eqs. (3), (4), (5)) of
S. P. Glasby and G. R. Paseman, arXiv:2109.11396v2 (2022-04-01 EJC source).
-/

public section

namespace Papers.arxiv_2109_11396

section Definitions

/-- Candidate maximizing index $r_0(m) = \lfloor m / 3 \rfloor + 1$ for the weighted binomial
sum. -/
def rZero (m : ℕ) : ℕ :=
  m / 3 + 1

/-- Prefix sum of the first $r + 1$ binomial coefficients in row $m$:
$s_m(r) = \sum_{i=0}^r \binom{m}{i}$. -/
def binomPrefixSum (m r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), m.choose i

/-- Weighted binomial sum $f_m(r) = 2^{-r} \sum_{i=0}^r \binom{m}{i}$. -/
noncomputable def weightedBinomSum (m r : ℕ) : ℝ :=
  (binomPrefixSum m r : ℝ) / (2 : ℝ) ^ r

/-- Ratio of consecutive binomial prefix sums $t_m(r) = s_m(r + 1) / s_m(r)$. -/
noncomputable def prefixRatio (m r : ℕ) : ℝ :=
  (binomPrefixSum m (r + 1) : ℝ) / (binomPrefixSum m r : ℝ)

/-- Ratio of consecutive binomial coefficients $c_m(r) = \binom{m}{r + 1} / \binom{m}{r}$. -/
noncomputable def chooseRatio (m r : ℕ) : ℝ :=
  (m.choose (r + 1) : ℝ) / (m.choose r : ℝ)

/-- Backward binomial ratio $X_i = (r - i + 1) / (m - r + i)$ for fixed $m$ and $r$. -/
noncomputable def ratioX (m r i : ℕ) : ℝ :=
  ((r : ℝ) - i + 1) / ((m : ℝ) - r + i)

/-- Tail sum $S_j = \sum_{i=j}^r \prod_{k=j+1}^i X_k$ of products of consecutive ratios $X_k$. -/
noncomputable def tailSumS (m r j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc j r, ∏ k ∈ Finset.Icc (j + 1) i, ratioX m r k

/-- Head sum $T_j = \sum_{i=0}^j \prod_{k=1}^i X_k$ of products of consecutive ratios $X_k$. -/
noncomputable def headSumT (m r j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), ∏ k ∈ Finset.Icc 1 i, ratioX m r k

end Definitions

section RZeroAPI

theorem rZero_def (m : ℕ) : rZero m = m / 3 + 1 := by rfl

/-- Positivity of $r_0(m) = \lfloor m / 3 \rfloor + 1$ for all $m \in \mathbb{N}$. -/
theorem rZero_pos (m : ℕ) : 0 < rZero m := by
  rw [rZero_def]
  omega

/-- Upper bound $r_0(m) \le m$ for all $m \ge 1$. -/
theorem rZero_le_self {m : ℕ} (hm : 1 ≤ m) : rZero m ≤ m := by
  rw [rZero_def]
  omega

/-- Strict upper bound $r_0(m) < m$ for all $m \ge 2$. -/
theorem rZero_lt_self {m : ℕ} (hm : 2 ≤ m) : rZero m < m := by
  rw [rZero_def]
  omega

/-- Remainder bounds $1 \le 3 r_0(m) - m \le 3$ for all $m \in \mathbb{N}$. -/
theorem three_mul_rZero_sub_bounds (m : ℕ) :
    1 ≤ 3 * rZero m - m ∧ 3 * rZero m - m ≤ 3 := by
  rw [rZero_def]
  omega

/-- Exact value $r_0(3t) = t + 1$. -/
theorem rZero_three_mul (t : ℕ) : rZero (3 * t) = t + 1 := by
  rw [rZero_def]
  omega

/-- Exact value $r_0(3t + 1) = t + 1$. -/
theorem rZero_three_mul_add_one (t : ℕ) : rZero (3 * t + 1) = t + 1 := by
  rw [rZero_def]
  omega

/-- Exact value $r_0(3t + 2) = t + 1$. -/
theorem rZero_three_mul_add_two (t : ℕ) : rZero (3 * t + 2) = t + 1 := by
  rw [rZero_def]
  omega

end RZeroAPI

section BinomPrefixSumAPI

theorem binomPrefixSum_def (m r : ℕ) :
    binomPrefixSum m r = ∑ i ∈ Finset.range (r + 1), m.choose i := by rfl

@[simp, grind =]
theorem binomPrefixSum_zero (m : ℕ) : binomPrefixSum m 0 = 1 := by
  rw [binomPrefixSum_def]
  simp

/-- One-step recurrence $s_m(r + 1) = s_m(r) + \binom{m}{r + 1}$. -/
theorem binomPrefixSum_succ (m r : ℕ) :
    binomPrefixSum m (r + 1) = binomPrefixSum m r + m.choose (r + 1) := by
  rw [binomPrefixSum_def, binomPrefixSum_def, Finset.sum_range_succ]

/-- Positivity of $s_m(r)$ for all $m, r \in \mathbb{N}$. -/
theorem binomPrefixSum_pos (m r : ℕ) : 0 < binomPrefixSum m r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [binomPrefixSum_succ]
    omega

@[simp, grind =]
theorem binomPrefixSum_self (m : ℕ) : binomPrefixSum m m = 2 ^ m := by
  rw [binomPrefixSum_def]
  exact Nat.sum_range_choose m

@[simp, grind =]
theorem binomPrefixSum_succ_self (m : ℕ) : binomPrefixSum m (m + 1) = 2 ^ m := by
  rw [binomPrefixSum_succ, binomPrefixSum_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
    add_zero]

end BinomPrefixSumAPI

section WeightedBinomSumAPI

theorem weightedBinomSum_def (m r : ℕ) :
    weightedBinomSum m r = (binomPrefixSum m r : ℝ) / (2 : ℝ) ^ r := by rfl

/-- Sum expression $f_m(r) = 2^{-r} \sum_{i=0}^r \binom{m}{i}$. -/
theorem weightedBinomSum_eq_sum (m r : ℕ) :
    weightedBinomSum m r = ((2 : ℝ) ^ r)⁻¹ * ∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ) := by
  rw [weightedBinomSum_def, binomPrefixSum_def, div_eq_inv_mul, Nat.cast_sum]

@[simp, grind =]
theorem weightedBinomSum_zero (m : ℕ) : weightedBinomSum m 0 = 1 := by
  rw [weightedBinomSum_def, binomPrefixSum_zero]
  simp

@[simp, grind =]
theorem weightedBinomSum_self (m : ℕ) : weightedBinomSum m m = 1 := by
  rw [weightedBinomSum_def, binomPrefixSum_self]
  have hpow : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  simp [hpow]

/-- Strict positivity of $f_m(r)$ for all $m, r \in \mathbb{N}$. -/
theorem weightedBinomSum_pos (m r : ℕ) : 0 < weightedBinomSum m r := by
  rw [weightedBinomSum_def]
  have h1 : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  positivity

end WeightedBinomSumAPI

section PrefixRatioAPI

theorem prefixRatio_def (m r : ℕ) :
    prefixRatio m r = (binomPrefixSum m (r + 1) : ℝ) / (binomPrefixSum m r : ℝ) := by rfl

@[simp, grind =]
theorem prefixRatio_zero (m : ℕ) : prefixRatio m 0 = (m : ℝ) + 1 := by
  rw [prefixRatio_def, binomPrefixSum_succ, binomPrefixSum_zero, Nat.choose_one_right]
  push_cast
  ring

@[simp, grind =]
theorem prefixRatio_self (m : ℕ) : prefixRatio m m = 1 := by
  rw [prefixRatio_def, binomPrefixSum_succ_self, binomPrefixSum_self]
  have hpow : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  simp [hpow]

/-- Strict positivity of $t_m(r) = s_m(r + 1) / s_m(r)$ for all $m, r \in \mathbb{N}$. -/
theorem prefixRatio_pos (m r : ℕ) : 0 < prefixRatio m r := by
  rw [prefixRatio_def]
  have h1 : (0 : ℝ) < (binomPrefixSum m (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (binomPrefixSum_pos m (r + 1))
  have h2 : (0 : ℝ) < (binomPrefixSum m r : ℝ) :=
    Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  exact div_pos h1 h2

theorem two_lt_prefixRatio_iff (m r : ℕ) :
    2 < prefixRatio m r ↔ weightedBinomSum m r < weightedBinomSum m (r + 1) := by
  rw [prefixRatio_def, weightedBinomSum_def, weightedBinomSum_def]
  have hs : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  rw [lt_div_iff₀ hs, div_lt_div_iff₀ hp hp1, pow_succ]
  constructor <;> intro h <;> nlinarith

theorem prefixRatio_lt_two_iff (m r : ℕ) :
    prefixRatio m r < 2 ↔ weightedBinomSum m (r + 1) < weightedBinomSum m r := by
  rw [prefixRatio_def, weightedBinomSum_def, weightedBinomSum_def]
  have hs : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  rw [div_lt_iff₀ hs, div_lt_div_iff₀ hp1 hp, pow_succ]
  constructor <;> intro h <;> nlinarith

theorem prefixRatio_le_two_iff (m r : ℕ) :
    prefixRatio m r ≤ 2 ↔ weightedBinomSum m (r + 1) ≤ weightedBinomSum m r := by
  rw [prefixRatio_def, weightedBinomSum_def, weightedBinomSum_def]
  have hs : (0 : ℝ) < (binomPrefixSum m r : ℝ) := Nat.cast_pos.mpr (binomPrefixSum_pos m r)
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  rw [div_le_iff₀ hs, div_le_div_iff₀ hp1 hp, pow_succ]
  constructor <;> intro h <;> nlinarith

end PrefixRatioAPI

section ChooseRatioAPI

private lemma add_one_mul_choose_succ (m r : ℕ) :
    (r + 1) * m.choose (r + 1) = (m - r) * m.choose r := by
  have h := Nat.choose_succ_right_eq m r
  linarith

theorem chooseRatio_def (m r : ℕ) :
    chooseRatio m r = (m.choose (r + 1) : ℝ) / (m.choose r : ℝ) := by rfl

/-- Explicit rational formula for consecutive binomial ratios:
$c_m(r) = (m - r) / (r + 1)$ whenever $r \le m$. -/
theorem chooseRatio_eq_sub_div {m r : ℕ} (hr : r ≤ m) :
    chooseRatio m r = ((m : ℝ) - r) / ((r : ℝ) + 1) := by
  rw [chooseRatio_def]
  have hpos : (0 : ℝ) < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [div_eq_div_iff hpos.ne' hr1.ne']
  have hnat := add_one_mul_choose_succ m r
  have hcast : ((r + 1 : ℕ) : ℝ) * (m.choose (r + 1) : ℝ) =
      ((m - r : ℕ) : ℝ) * (m.choose r : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hr] at hcast
  linarith

@[simp, grind =]
theorem chooseRatio_zero (m : ℕ) : chooseRatio m 0 = m := by
  rw [chooseRatio_def]
  simp

@[simp, grind =]
theorem chooseRatio_self (m : ℕ) : chooseRatio m m = 0 := by
  rw [chooseRatio_def, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  simp

/-- Strict decrease of consecutive binomial ratios: $c_m(r + 1) < c_m(r)$ for $r < m$. -/
theorem chooseRatio_succ_lt {m r : ℕ} (hr : r < m) :
    chooseRatio m (r + 1) < chooseRatio m r := by
  rw [chooseRatio_eq_sub_div hr, chooseRatio_eq_sub_div hr.le]
  have h1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  push_cast
  nlinarith

end ChooseRatioAPI

section RatioXAndSumsAPI

theorem ratioX_def (m r i : ℕ) :
    ratioX m r i = ((r : ℝ) - i + 1) / ((m : ℝ) - r + i) := by rfl

/-- Positivity of $X_i$ when $i \le r < m$. -/
theorem ratioX_pos {m r i : ℕ} (hi : i ≤ r) (hr : r < m) : 0 < ratioX m r i := by
  rw [ratioX_def]
  have hnum : (0 : ℝ) < (r : ℝ) - i + 1 := by
    have : (i : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hi
    linarith
  have hden : (0 : ℝ) < (m : ℝ) - r + i := by
    have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  exact div_pos hnum hden

/-- Strict decrease of $X_i$ in $i$: $X_j < X_i$ for $i < j \le r < m$. -/
theorem ratioX_strictAnti {m r i j : ℕ} (hij : i < j) (hj : j ≤ r) (hr : r < m) :
    ratioX m r j < ratioX m r i := by
  rw [ratioX_def, ratioX_def]
  have hdi : (0 : ℝ) < (m : ℝ) - r + i := by
    have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hdj : (0 : ℝ) < (m : ℝ) - r + j := by
    have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  rw [div_lt_div_iff₀ hdj hdi]
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hjm : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hj.trans hr.le)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- One-step backward ratio identity $\binom{m}{r - i} = X_i \binom{m}{r - i + 1}$. -/
theorem choose_sub_eq_ratioX_mul {m r i : ℕ} (hi : i ≤ r) (hr : r < m) :
    (m.choose (r - i) : ℝ) = ratioX m r i * (m.choose (r - i + 1) : ℝ) := by
  rw [ratioX_def]
  have hden : (0 : ℝ) < (m : ℝ) - r + i := by
    have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
  have hnat := add_one_mul_choose_succ m (r - i)
  have hcast : ((r - i + 1 : ℕ) : ℝ) * (m.choose (r - i + 1) : ℝ) =
      ((m - (r - i) : ℕ) : ℝ) * (m.choose (r - i) : ℝ) := by
    exact_mod_cast hnat
  have h1 : ((r - i + 1 : ℕ) : ℝ) = (r : ℝ) - i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hi]
  have h2 : ((m - (r - i) : ℕ) : ℝ) = (m : ℝ) - r + i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hi]
    ring
  rw [h1, h2] at hcast
  linarith

/-- Iterated product identity $\binom{m}{r - i} = \left(\prod_{k=1}^i X_k\right) \binom{m}{r}$. -/
theorem choose_sub_eq_prod_ratioX_mul {m r i : ℕ} (hi : i ≤ r) (hr : r < m) :
    (m.choose (r - i) : ℝ) = (∏ k ∈ Finset.Icc 1 i, ratioX m r k) * (m.choose r : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i ≤ r := by omega
    have hsub : r - (i + 1) + 1 = r - i := by omega
    rw [choose_sub_eq_ratioX_mul hi hr, hsub, ih hi', ← mul_assoc]
    congr 1
    have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp)]

/-- Forward step identity $\binom{m}{r + 1} = X_0^{-1} \binom{m}{r}$ for $r < m$. -/
theorem choose_succ_eq_inv_ratioX_zero_mul {m r : ℕ} (hr : r < m) :
    (m.choose (r + 1) : ℝ) = (ratioX m r 0)⁻¹ * (m.choose r : ℝ) := by
  have h0 := choose_sub_eq_ratioX_mul (m := m) (r := r) (i := 0) (Nat.zero_le r) hr
  have hpos := ratioX_pos (m := m) (r := r) (i := 0) (Nat.zero_le r) hr
  rw [Nat.sub_zero] at h0
  rw [h0, inv_mul_cancel_left₀ hpos.ne']

theorem tailSumS_def (m r j : ℕ) :
    tailSumS m r j = ∑ i ∈ Finset.Icc j r, ∏ k ∈ Finset.Icc (j + 1) i, ratioX m r k := by rfl

@[simp, grind =]
theorem tailSumS_self (m r : ℕ) : tailSumS m r r = 1 := by
  rw [tailSumS_def, Finset.Icc_self, Finset.sum_singleton]
  have h : Finset.Icc (r + 1) r = ∅ := Finset.Icc_eq_empty (by omega)
  rw [h, Finset.prod_empty]

/-- Backward recurrence $S_j = 1 + X_{j+1} S_{j+1}$ for $j < r$. -/
theorem tailSumS_recurrence {m r j : ℕ} (hj : j < r) :
    tailSumS m r j = 1 + ratioX m r (j + 1) * tailSumS m r (j + 1) := by
  rw [tailSumS_def, tailSumS_def]
  have hIcc : Finset.Icc j r = insert j (Finset.Icc (j + 1) r) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hempty : Finset.Icc (j + 1) j = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.prod_empty, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hij : j + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hprod : Finset.Icc (j + 1) i = insert (j + 1) (Finset.Icc (j + 2) i) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hprod, Finset.prod_insert (by simp)]

theorem headSumT_def (m r j : ℕ) :
    headSumT m r j = ∑ i ∈ Finset.range (j + 1), ∏ k ∈ Finset.Icc 1 i, ratioX m r k := by rfl

@[simp, grind =]
theorem headSumT_zero (m r : ℕ) : headSumT m r 0 = 1 := by
  rw [headSumT_def]
  simp

/-- One-step recurrence for the head sum $T_{j+1}$. -/
theorem headSumT_succ (m r j : ℕ) :
    headSumT m r (j + 1) = headSumT m r j + ∏ k ∈ Finset.Icc 1 (j + 1), ratioX m r k := by
  rw [headSumT_def, headSumT_def, Finset.sum_range_succ]

/-- Identity equating the full tail sum $S_0$ with the full head sum $T_r$. -/
theorem tailSumS_zero_eq_headSumT (m r : ℕ) : tailSumS m r 0 = headSumT m r r := by
  rw [tailSumS_def, headSumT_def]
  have hset : Finset.Icc 0 r = Finset.range (r + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hset]

end RatioXAndSumsAPI

end Papers.arxiv_2109_11396
