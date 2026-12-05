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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2109_11396.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2109_11396.Bounds
import Papers.arxiv_2109_11396.Decreasing
import Papers.arxiv_2109_11396.Increasing
import Papers.arxiv_2109_11396.Unimodality

/-!
# Weighted Binomial Sums: Main Maximizer and Asymptotic Bounds

This module assembles the monotonicity and analytic bounds for the weighted binomial sum
$f_m(r) = 2^{-r} \sum_{i=0}^r \binom{m}{i}$ with $r_0(m) = \lfloor m / 3 \rfloor + 1$:

1. **Global maximality and uniqueness**: for $m \notin \{0, 3, 6, 9, 12\}$, the maximum of
   $f_m(r)$ over $0 \le r \le m$ occurs at $r_0(m)$ (uniquely for $m \ne 1$, while $f_1(0) =
   f_1(1) = 1$), and for $m \in \{0, 3, 6, 9, 12\}$ the unique maximum occurs at $r_0(m) - 1$.
2. **Prefix-sum asymptotic at $m = 3s$**: $\lim_{s \to \infty}
   \left(\sum_{i=0}^s \binom{3s}{i}\right) / \binom{3s}{s} = 2$.
3. **Optimal bounds and asymptotics for $f_m(r_0)$**: explicit two-sided bounds in terms of
   $\binom{m}{r_0}$, the strict upper bound $f_m(r_0) < \frac{3}{\sqrt{\pi m}} (3/2)^m$, and the
   limit $\lim_{m \to \infty} f_m(r_0) \sqrt{m} (2/3)^m = 3 / \sqrt{\pi}$.

## Main declarations

* `Papers.arxiv_2109_11396.weightedBinomSum_le_rZero`: maximality $f_m(r) \le
  f_m(r_0)$ for $0 \le r \le m$ and $m \notin \{0, 3, 6, 9, 12\}$.
* `Papers.arxiv_2109_11396.weightedBinomSum_lt_rZero_of_ne`: strict uniqueness
  $f_m(r) < f_m(r_0)$ for $0 \le r \le m$, $r \ne r_0$, and $m \notin \{0, 1, 3, 6, 9, 12\}$.
* `Papers.arxiv_2109_11396.weightedBinomSum_le_rZero_sub_one_of_mem`,
  `Papers.arxiv_2109_11396.weightedBinomSum_lt_rZero_sub_one_of_mem`: unique maximality
  at $r_0 - 1$ for $m \in \{0, 3, 6, 9, 12\}$.
* `Papers.arxiv_2109_11396.max_weightedBinomSum_eq_rZero`: exact maximum identity
  $\max_{0 \le r \le m} f_m(r) = f_m(r_0)$ for $m \notin \{0, 3, 6, 9, 12\}$.
* `Papers.arxiv_2109_11396.binomPrefixSum_three_mul_div_choose_gt`,
  `Papers.arxiv_2109_11396.tendsto_binomPrefixSum_three_mul_div_choose`: lower bound
  and limit $\sum_{i=0}^s \binom{3s}{i} / \binom{3s}{s} \to 2$.
* `Papers.arxiv_2109_11396.weightedBinomSum_rZero_bounds`,
  `Papers.arxiv_2109_11396.weightedBinomSum_rZero_lt_three_div_sqrt`,
  `Papers.arxiv_2109_11396.tendsto_weightedBinomSum_rZero_mul_sqrt_mul_pow`,
  `Papers.arxiv_2109_11396.weightedBinomSum_rZero_optimal_bounds`: explicit two-sided
  bounds, strict asymptotic upper bound, and exact limit for $f_m(r_0)$.

## Source correspondence

Formalizes Section 1 Theorems 1 and 2, Section 2 uniqueness/exceptional-maximizer claims,
Section 3 Remark 7 lower bound and limit, and Section 5 assembly of S. P. Glasby and
G. R. Paseman, arXiv:2109.11396v2 (2022-04-01 EJC source):
* Theorem 1: `weightedBinomSum_le_rZero`, `weightedBinomSum_lt_rZero_of_ne`,
  `max_weightedBinomSum_eq_rZero`, `weightedBinomSum_le_rZero_sub_one_of_mem`,
  `weightedBinomSum_lt_rZero_sub_one_of_mem`, `weightedBinomSum_one_tie`.
* Remark 7: `binomPrefixSum_three_mul_div_choose_gt`,
  `tendsto_binomPrefixSum_three_mul_div_choose`.
* Theorem 2: `weightedBinomSum_rZero_bounds` (Eq. (1)),
  `weightedBinomSum_rZero_lt_three_div_sqrt` and
  `tendsto_weightedBinomSum_rZero_mul_sqrt_mul_pow` (Eq. (2)), combined in
  `weightedBinomSum_rZero_optimal_bounds`.

See `Papers/arxiv_2109_11396/Bounds.lean` and `README.md#formalization-notes` for the
intermediate inequality in the source proof of Theorem 2.
-/

public section

namespace Papers.arxiv_2109_11396

open Filter
open scoped Topology

section MaximizerTheorems

/-- For $m \notin \{0, 1, 3, 6, 9, 12\}$, $r_0(m)$ is the unique maximizer of $f_m(r)$ on
$0 \le r \le m$: every $r \ne r_0(m)$ with $r \le m$ satisfies $f_m(r) < f_m(r_0(m))$. -/
theorem weightedBinomSum_lt_rZero_of_ne {m r : ℕ}
    (hm : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ)) (hr : r ≤ m) (hne : r ≠ rZero m) :
    weightedBinomSum m r < weightedBinomSum m (rZero m) := by
  have hm2 : 2 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    omega
  have hr0_le : rZero m ≤ m := rZero_le_self (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact weightedBinomSum_strictMonoOn_rZero hm ⟨Nat.zero_le _, hlt.le⟩
      ⟨Nat.zero_le _, le_rfl⟩ hlt
  · exact weightedBinomSum_strictAntiOn_rZero hm2 ⟨le_rfl, hr0_le⟩ ⟨hgt.le, hr⟩ hgt

/-- For $m \notin \{0, 3, 6, 9, 12\}$, the weighted binomial sum $f_m(r)$ on $0 \le r \le m$ is
maximized at $r_0(m) = \lfloor m / 3 \rfloor + 1$. -/
theorem weightedBinomSum_le_rZero {m r : ℕ}
    (hm : m ∉ ({0, 3, 6, 9, 12} : Finset ℕ)) (hr : r ≤ m) :
    weightedBinomSum m r ≤ weightedBinomSum m (rZero m) := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [rZero_three_mul_add_one 0, zero_add]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · linarith [weightedBinomSum_one_tie.1, weightedBinomSum_one_tie.2]
    · exact le_rfl
  · have hm' : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm ⊢
      exact ⟨hm.1, hm1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    rcases eq_or_ne r (rZero m) with rfl | hne
    · exact le_rfl
    · exact (weightedBinomSum_lt_rZero_of_ne hm' hr hne).le

/-- For $m \notin \{0, 3, 6, 9, 12\}$, the maximum value of $f_m(r)$ on $0 \le r \le m$ equals
$f_m(r_0(m))$. -/
theorem max_weightedBinomSum_eq_rZero {m : ℕ} (hm : m ∉ ({0, 3, 6, 9, 12} : Finset ℕ)) :
    (Finset.Icc 0 m).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le m)) (weightedBinomSum m) =
      weightedBinomSum m (rZero m) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro r hr
    exact weightedBinomSum_le_rZero hm (Finset.mem_Icc.mp hr).2
  · have hr0_le : rZero m ≤ m := by
      have hm0 : m ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        exact hm.1
      exact rZero_le_self (Nat.pos_of_ne_zero hm0)
    exact Finset.le_sup' (weightedBinomSum m) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hr0_le⟩)

/-- For $m \in \{0, 3, 6, 9, 12\}$, $r_0(m) - 1$ is the unique maximizer of $f_m(r)$ on
$0 \le r \le m$: every $r \ne r_0(m) - 1$ with $r \le m$ satisfies $f_m(r) < f_m(r_0(m) - 1)$. -/
theorem weightedBinomSum_lt_rZero_sub_one_of_mem {m r : ℕ}
    (hm : m ∈ ({0, 3, 6, 9, 12} : Finset ℕ)) (hr : r ≤ m) (hne : r ≠ rZero m - 1) :
    weightedBinomSum m r < weightedBinomSum m (rZero m - 1) := by
  have hm0 : m = 0 ∨ 2 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  rcases hm0 with rfl | hm2
  · have hr0 : rZero 0 - 1 = 0 := by rw [rZero_three_mul 0]
    omega
  · have hlt_step := weightedBinomSum_rZero_lt_pred_of_mem hm
    have hr0_le : rZero m ≤ m := rZero_le_self (by omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact weightedBinomSum_strictMonoOn_rZero_sub_one m ⟨Nat.zero_le _, hlt.le⟩
        ⟨Nat.zero_le _, le_rfl⟩ hlt
    · have hge : rZero m ≤ r := by omega
      rcases eq_or_lt_of_le hge with rfl | hgt'
      · exact hlt_step
      · exact (weightedBinomSum_strictAntiOn_rZero hm2 ⟨le_rfl, hr0_le⟩ ⟨hge, hr⟩ hgt').trans
          hlt_step

/-- For $m \in \{0, 3, 6, 9, 12\}$, $f_m(r)$ on $0 \le r \le m$ is maximized at $r_0(m) - 1$. -/
theorem weightedBinomSum_le_rZero_sub_one_of_mem {m r : ℕ}
    (hm : m ∈ ({0, 3, 6, 9, 12} : Finset ℕ)) (hr : r ≤ m) :
    weightedBinomSum m r ≤ weightedBinomSum m (rZero m - 1) := by
  rcases eq_or_ne r (rZero m - 1) with rfl | hne
  · exact le_rfl
  · exact (weightedBinomSum_lt_rZero_sub_one_of_mem hm hr hne).le

end MaximizerTheorems

section ThreeMulRemark

/-- For every $s \ge 1$, the decreasing step $f_{3s}(s + 1) > f_{3s}(s + 2)$ implies the strict
lower bound $\frac{1}{\binom{3s}{s}} \sum_{i=0}^s \binom{3s}{i} >
\frac{2s(s - 3)}{(s + 1)(s + 2)}$. -/
theorem binomPrefixSum_three_mul_div_choose_gt {s : ℕ} (hs : 1 ≤ s) :
    (2 * (s : ℝ) * ((s : ℝ) - 3)) / (((s : ℝ) + 1) * ((s : ℝ) + 2)) <
      (binomPrefixSum (3 * s) s : ℝ) / ((3 * s).choose s : ℝ) := by
  have hm : 2 ≤ 3 * s := by omega
  have hdec := weightedBinomSum_rZero_succ_lt hm
  rw [rZero_three_mul, weightedBinomSum_succ_lt_iff] at hdec
  have hsucc : binomPrefixSum (3 * s) (s + 1) =
      binomPrefixSum (3 * s) s + (3 * s).choose (s + 1) :=
    binomPrefixSum_succ (3 * s) s
  rw [hsucc] at hdec
  have hch1 : ((3 * s).choose (s + 1) : ℝ) =
      (2 * (s : ℝ) / ((s : ℝ) + 1)) * ((3 * s).choose s : ℝ) := choose_three_mul_succ_eq hs
  have hnat2 : (s + 2) * (3 * s).choose (s + 2) = (2 * s - 1) * (3 * s).choose (s + 1) := by
    have h := Nat.choose_succ_right_eq (3 * s) (s + 1)
    have hsub : 3 * s - (s + 1) = 2 * s - 1 := by omega
    rw [hsub] at h
    linarith
  have hcast2 : ((s : ℝ) + 2) * ((3 * s).choose (s + 2) : ℝ) =
      (2 * (s : ℝ) - 1) * ((3 * s).choose (s + 1) : ℝ) := by
    have h' : ((s + 2 : ℕ) : ℝ) * ((3 * s).choose (s + 2) : ℝ) =
        ((2 * s - 1 : ℕ) : ℝ) * ((3 * s).choose (s + 1) : ℝ) := by exact_mod_cast hnat2
    rwa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2 * s),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'
  have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hch2 : ((3 * s).choose (s + 2) : ℝ) =
      ((2 * (s : ℝ) - 1) / ((s : ℝ) + 2)) * ((3 * s).choose (s + 1) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hs2.ne', mul_comm ((3 * s).choose (s + 2) : ℝ), hcast2]
  have hpos_ch : (0 : ℝ) < ((3 * s).choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdecR : ((3 * s).choose (s + 2) : ℝ) <
      (binomPrefixSum (3 * s) s : ℝ) + ((3 * s).choose (s + 1) : ℝ) := by
    exact_mod_cast hdec
  rw [hch2, hch1] at hdecR
  have hsimp : ((2 * (s : ℝ) - 1) / ((s : ℝ) + 2) - 1) * (2 * (s : ℝ) / ((s : ℝ) + 1)) =
      (2 * (s : ℝ) * ((s : ℝ) - 3)) / (((s : ℝ) + 1) * ((s : ℝ) + 2)) := by
    field_simp [hs1.ne', hs2.ne']
    ring
  rw [lt_div_iff₀ hpos_ch, ← hsimp]
  linarith

/-- Limit of the normalized binomial prefix sum at $m = 3s$:
$\lim_{s \to \infty} \frac{1}{\binom{3s}{s}} \sum_{i=0}^s \binom{3s}{i} = 2$. -/
theorem tendsto_binomPrefixSum_three_mul_div_choose :
    Tendsto (fun s : ℕ ↦ (binomPrefixSum (3 * s) s : ℝ) / ((3 * s).choose s : ℝ))
      atTop (𝓝 2) := by
  have hden1 : Tendsto (fun s : ℕ ↦ (s : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hden2 : Tendsto (fun s : ℕ ↦ (s : ℝ) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hlo : Tendsto (fun s : ℕ ↦
      (2 * (s : ℝ) * ((s : ℝ) - 3)) / (((s : ℝ) + 1) * ((s : ℝ) + 2))) atTop (𝓝 2) := by
    have h1 : Tendsto (fun s : ℕ ↦ (s : ℝ) / ((s : ℝ) + 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun s : ℕ ↦ (1 : ℝ) - 1 / ((s : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden1)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards with s
      field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]
      ring
    have h2 : Tendsto (fun s : ℕ ↦ ((s : ℝ) - 3) / ((s : ℝ) + 2)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun s : ℕ ↦ (1 : ℝ) - 5 / ((s : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden2)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards with s
      field_simp [(by positivity : (s : ℝ) + 2 ≠ 0)]
      ring
    have hprod := (tendsto_const_nhds (x := (2 : ℝ))).mul (h1.mul h2)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards with s
    have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
    have hs2 : (s : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hs1, hs2]
  have hhi : Tendsto (fun s : ℕ ↦ 2 * (s : ℝ) / ((s : ℝ) + 1)) atTop (𝓝 2) := by
    have hsub : Tendsto (fun s : ℕ ↦ (2 : ℝ) - 2 / ((s : ℝ) + 1)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden1)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards with s
    field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    exact (binomPrefixSum_three_mul_div_choose_gt hs).le
  · filter_upwards [eventually_ge_atTop 5] with s hs
    exact (binomPrefixSum_three_mul_div_choose_lt (by omega : 4 < s)).le

end ThreeMulRemark

section OptimalBounds

/-- Explicit two-sided bounds for $f_m(r_0)$ when $m \notin \{0, 1, 3, 6, 9, 12\}$:
$\frac{1}{2^{\lfloor m/3 \rfloor}} \left(1 - \frac{k + 2}{2(r_0 + 1)}\right) \binom{m}{r_0} <
f_m(r_0) < \frac{1}{2^{\lfloor m/3 \rfloor}} \binom{m}{r_0}$, where $r_0 = \lfloor m/3 \rfloor + 1$
and $k = 3 r_0 - m$. -/
theorem weightedBinomSum_rZero_bounds {m : ℕ} (hm : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ)) :
    let r0 := rZero m
    let k := 3 * r0 - m
    (1 / (2 : ℝ) ^ (m / 3)) * (1 - ((k : ℝ) + 2) / (2 * ((r0 : ℝ) + 1))) *
        (m.choose r0 : ℝ) <
      weightedBinomSum m r0 ∧
    weightedBinomSum m r0 < (1 / (2 : ℝ) ^ (m / 3)) * (m.choose r0 : ℝ) := by
  have hm2 : 2 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    omega
  exact ⟨lower_bound_of_weightedBinomSum_succ_lt (weightedBinomSum_rZero_succ_lt hm2),
    weightedBinomSum_rZero_lt_of_lt (weightedBinomSum_rZero_sub_one_lt_rZero hm)⟩

/-- Strict asymptotic upper bound for $m \notin \{0, 1, 3, 6, 9, 12\}$:
$f_m(r_0) < \frac{3}{\sqrt{\pi m}} (3/2)^m$. -/
theorem weightedBinomSum_rZero_lt_three_div_sqrt {m : ℕ}
    (hm : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ)) :
    weightedBinomSum m (rZero m) < (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m := by
  have hm1 : 1 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    omega
  have h1 := (weightedBinomSum_rZero_bounds hm).2
  rw [inv_two_pow_div_three_eq_two_div_two_pow_rZero] at h1
  exact h1.trans (two_div_two_pow_mul_choose_lt hm1)

/-- Exact asymptotic limit for the weighted binomial sum at $r_0(m)$:
$\lim_{m \to \infty} f_m(r_0) \sqrt{m} (2/3)^m = 3 / \sqrt{\pi}$. -/
theorem tendsto_weightedBinomSum_rZero_mul_sqrt_mul_pow :
    Tendsto (fun m : ℕ ↦ weightedBinomSum m (rZero m) * Real.sqrt m * (2 / 3 : ℝ) ^ m)
      atTop (𝓝 (3 / Real.sqrt Real.pi)) := by
  have hlo := tendsto_choose_rZero_succ_div_two_pow_mul_sqrt_mul_pow
  have hhi : Tendsto (fun _ : ℕ ↦ 3 / Real.sqrt Real.pi) atTop (𝓝 (3 / Real.sqrt Real.pi)) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hdec := weightedBinomSum_rZero_succ_lt hm
    rw [weightedBinomSum_succ_lt_iff] at hdec
    have hdecR : (m.choose (rZero m + 1) : ℝ) < (binomPrefixSum m (rZero m) : ℝ) := by
      exact_mod_cast hdec
    have hle : (m.choose (rZero m + 1) : ℝ) / (2 : ℝ) ^ rZero m ≤ weightedBinomSum m (rZero m) := by
      rw [weightedBinomSum_def]
      exact (div_lt_div_of_pos_right hdecR (by positivity)).le
    have hnonneg : 0 ≤ Real.sqrt m * (2 / 3 : ℝ) ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hle hnonneg]
  · filter_upwards [eventually_ge_atTop 13] with m hm
    have hm_not : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h1 := (weightedBinomSum_rZero_bounds hm_not).2
    rw [inv_two_pow_div_three_eq_two_div_two_pow_rZero] at h1
    have hnonneg : 0 ≤ Real.sqrt m * (2 / 3 : ℝ) ^ m := by positivity
    have h2 : weightedBinomSum m (rZero m) * Real.sqrt m * (2 / 3 : ℝ) ^ m ≤
        ((2 / (2 : ℝ) ^ rZero m) * (m.choose (rZero m) : ℝ)) * Real.sqrt m * (2 / 3 : ℝ) ^ m := by
      have hm_le := mul_le_mul_of_nonneg_right h1.le hnonneg
      linarith
    exact h2.trans (two_div_two_pow_mul_choose_mul_sqrt_mul_pow_lt (by omega)).le

/-- Combined optimal two-sided bounds and asymptotic limit for $f_m(r_0)$. -/
theorem weightedBinomSum_rZero_optimal_bounds {m : ℕ}
    (hm : m ∉ ({0, 1, 3, 6, 9, 12} : Finset ℕ)) :
    let r0 := rZero m
    let k := 3 * r0 - m
    ((1 / (2 : ℝ) ^ (m / 3)) * (1 - ((k : ℝ) + 2) / (2 * ((r0 : ℝ) + 1))) *
        (m.choose r0 : ℝ) <
      weightedBinomSum m r0 ∧
    weightedBinomSum m r0 < (1 / (2 : ℝ) ^ (m / 3)) * (m.choose r0 : ℝ)) ∧
    weightedBinomSum m r0 < (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m ∧
    Tendsto (fun n : ℕ ↦ weightedBinomSum n (rZero n) * Real.sqrt n * (2 / 3 : ℝ) ^ n)
      atTop (𝓝 (3 / Real.sqrt Real.pi)) :=
  ⟨weightedBinomSum_rZero_bounds hm,
    weightedBinomSum_rZero_lt_three_div_sqrt hm,
    tendsto_weightedBinomSum_rZero_mul_sqrt_mul_pow⟩

end OptimalBounds

end Papers.arxiv_2109_11396
