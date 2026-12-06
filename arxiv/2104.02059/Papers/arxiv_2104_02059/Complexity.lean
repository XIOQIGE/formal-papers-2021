module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav M. Pawar, Amir Leshem, "Distributed
   Deep Reinforcement Learning for Collaborative Spectrum Sharing", arXiv:2104.02059 (v1),
   https://arxiv.org/abs/2104.02059. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02059.D3RL
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Complexity Bounds for D3RL

This module proves real-valued upper and lower bounds and `Asymptotics.IsBigO` /
`Asymptotics.IsTheta` characterizations linking the discrete `ℕ` leading-order operation-count
models `topMSelectionComplexity`, `d3rlStepComplexity`, and `d3rlTrainingComplexity` (defined in
`Papers/arxiv_2104_02059/D3RL.lean`) to the asymptotic Big-O expressions in Section IV-E and
Equation (13) (`main.tex:286–297`) of `arXiv:2104.02059v1`:

- `topMSelectionComplexity_le_real`, `real_mul_log_le_topMSelectionComplexity`,
  `topMSelectionComplexity_isBigO`, `topMSelectionComplexity_isTheta`,
  `topMSelectionComplexity_isBigO_prod`: $O(K \log M)$ and $\Theta(K \log M)$ characterizations for
  top-$M$ channel selection (`main.tex:287`).
- `d3rlStepComplexity_le_real`, `d3rlStepComplexity_isBigO_prod`:
  $O(K n + (N_L - 1) n^2 + K \log M)$ per-step bound (`main.tex:289–297`, Equation (13)).
- `d3rlTrainingComplexity_isBigO_prod`:
  $O(R E T (K n + (N_L - 1) n^2 + K \log M))$ total training phase bound (`main.tex:294–297`).
-/

public section

namespace Papers.arxiv_2104_02059

section AsymptoticComplexity

private lemma one_le_one_div_log_two : (1 : ℝ) ≤ 1 / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    simpa using Real.log_lt_log (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  exact (one_le_div hlog2_pos).mpr hlog2_lt.le

/-- Exact real-valued upper bound linking `topMSelectionComplexity K M` to $K \ln M$ for
$M \ge 1$: $K \lfloor \log_2 M \rfloor \le (\ln 2)^{-1} K \ln M$. -/
theorem topMSelectionComplexity_le_real (K : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (topMSelectionComplexity K M : ℝ) ≤ (1 / Real.log 2) * ((K : ℝ) * Real.log (M : ℝ)) := by
  rw [topMSelectionComplexity_def]
  push_cast
  have hpow : (2 : ℝ) ^ Nat.log2 M ≤ (M : ℝ) := by
    exact_mod_cast (by rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega))
  have hlog_pow : (Nat.log2 M : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hlog_le : (Nat.log2 M : ℝ) ≤ (1 / Real.log 2) * Real.log (M : ℝ) := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog_pow
  calc
    (K : ℝ) * (Nat.log2 M : ℝ) ≤ (K : ℝ) * ((1 / Real.log 2) * Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg K)
    _ = (1 / Real.log 2) * ((K : ℝ) * Real.log (M : ℝ)) := by ring

/-- Lower bound linking $K \ln M$ to `topMSelectionComplexity K M` for $M \ge 2$:
$K \ln M \le (2 \ln 2) \cdot K \lfloor \log_2 M \rfloor$. -/
theorem real_mul_log_le_topMSelectionComplexity (K : ℕ) {M : ℕ} (hM : 2 ≤ M) :
    (K : ℝ) * Real.log (M : ℝ) ≤ (2 * Real.log 2) * (topMSelectionComplexity K M : ℝ) := by
  rw [topMSelectionComplexity_def]
  push_cast
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : (M : ℝ) < (2 : ℝ) ^ (Nat.log2 M + 1) := by
    exact_mod_cast (by rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) M)
  have hlog_lt : Real.log (M : ℝ) < ((Nat.log2 M + 1 : ℕ) : ℝ) * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hlt
  have h1_le : 1 ≤ Nat.log2 M := (Nat.le_log2 (by omega)).mpr hM
  have hadd_le : ((Nat.log2 M + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log2 M : ℝ) := by
    exact_mod_cast (by omega : Nat.log2 M + 1 ≤ 2 * Nat.log2 M)
  have hlog_le : Real.log (M : ℝ) ≤ (2 * Real.log 2) * (Nat.log2 M : ℝ) := by
    calc
      Real.log (M : ℝ) ≤ ((Nat.log2 M + 1 : ℕ) : ℝ) * Real.log 2 := hlog_lt.le
      _ ≤ (2 * (Nat.log2 M : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hadd_le hlog2_pos.le
      _ = (2 * Real.log 2) * (Nat.log2 M : ℝ) := by ring
  calc
    (K : ℝ) * Real.log (M : ℝ) ≤ (K : ℝ) * ((2 * Real.log 2) * (Nat.log2 M : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg K)
    _ = (2 * Real.log 2) * ((K : ℝ) * (Nat.log2 M : ℝ)) := by ring

/-- **Asymptotic $O(K \log M)$ bound (`main.tex:287`)**: for every $K$, `topMSelectionComplexity K`
is $O(K \ln M)$ as $M \to \infty$. -/
theorem topMSelectionComplexity_isBigO (K : ℕ) :
    (fun M : ℕ ↦ (topMSelectionComplexity K M : ℝ)) =O[Filter.atTop]
      (fun M : ℕ ↦ (K : ℝ) * Real.log (M : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg K) hlogM)]
  exact topMSelectionComplexity_le_real K hM

/-- **Asymptotic $\Theta(K \log M)$ equivalence (`main.tex:287`)**: for every $K$,
`topMSelectionComplexity K` is $\Theta(K \ln M)$ as $M \to \infty$. -/
theorem topMSelectionComplexity_isTheta (K : ℕ) :
    (fun M : ℕ ↦ (topMSelectionComplexity K M : ℝ)) =Θ[Filter.atTop]
      (fun M : ℕ ↦ (K : ℝ) * Real.log (M : ℝ)) := by
  refine (topMSelectionComplexity_isBigO K).antisymm ?_
  refine Asymptotics.IsBigO.of_bound (2 * Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg K) hlogM),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact real_mul_log_le_topMSelectionComplexity K hM

/-- Joint asymptotic $O(K \log M)$ bound over $(K, M) \to \infty$. -/
theorem topMSelectionComplexity_isBigO_prod :
    (fun p : ℕ × ℕ ↦ (topMSelectionComplexity p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * Real.log (p.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (0, 1)] with p hp
  have hlogM : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg p.1) hlogM)]
  exact topMSelectionComplexity_le_real p.1 hp.2

/-- Real-valued bound linking `d3rlStepComplexity` to $K n + (N_L - 1) n^2 + K \ln M$ for
$N_L \ge 1$ and $M \ge 1$. -/
theorem d3rlStepComplexity_le_real (K : ℕ) {M N_L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N_L) (n : ℕ) :
    (d3rlStepComplexity K M N_L n : ℝ) ≤
      (1 / Real.log 2) *
        ((K : ℝ) * n + ((N_L : ℝ) - 1) * (n : ℝ) ^ 2 + (K : ℝ) * Real.log (M : ℝ)) := by
  rw [d3rlStepComplexity_def, dqnStepComplexity_def]
  push_cast [Nat.cast_sub hN]
  have hN1 : (0 : ℝ) ≤ (N_L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  have hdqn : 0 ≤ (K : ℝ) * n + ((N_L : ℝ) - 1) * (n : ℝ) ^ 2 := by positivity
  calc
    (K : ℝ) * n + ((N_L : ℝ) - 1) * (n : ℝ) ^ 2 + (topMSelectionComplexity K M : ℝ)
      ≤ (1 / Real.log 2) * ((K : ℝ) * n + ((N_L : ℝ) - 1) * (n : ℝ) ^ 2) +
          (1 / Real.log 2) * ((K : ℝ) * Real.log (M : ℝ)) :=
        add_le_add (le_mul_of_one_le_left hdqn one_le_one_div_log_two)
          (topMSelectionComplexity_le_real K hM)
    _ = (1 / Real.log 2) *
          ((K : ℝ) * n + ((N_L : ℝ) - 1) * (n : ℝ) ^ 2 + (K : ℝ) * Real.log (M : ℝ)) := by ring

/-- **Joint asymptotic $O(K n + (N_L - 1) n^2 + K \log M)$ bound** for per-step D3RL complexity
over $(K, M, N_L, n) \to \infty$ (`main.tex:287–297`, Equation (13)). -/
theorem d3rlStepComplexity_isBigO_prod :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (d3rlStepComplexity p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ × ℕ ↦
        (p.1 : ℝ) * p.2.2.2 + ((p.2.2.1 : ℝ) - 1) * (p.2.2.2 : ℝ) ^ 2 +
          (p.1 : ℝ) * Real.log (p.2.1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (0, 1, 1, 0)] with p hp
  have hlogM : 0 ≤ Real.log (p.2.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.1)
  have hN1 : (0 : ℝ) ≤ (p.2.2.1 : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.2.2.1)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact d3rlStepComplexity_le_real p.1 hp.2.1 hp.2.2.1 p.2.2.2

/-- **Joint asymptotic $O(R E T (K n + (N_L - 1) n^2 + K \log M))$ bound** for total training
complexity over $(R, E, T, K, M, N_L, n) \to \infty$ (`main.tex:295–297`). -/
theorem d3rlTrainingComplexity_isBigO_prod :
    (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↦
        (d3rlTrainingComplexity p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↦
        (p.1 : ℝ) * p.2.1 * p.2.2.1 *
          ((p.2.2.2.1 : ℝ) * p.2.2.2.2.2.2 +
            ((p.2.2.2.2.2.1 : ℝ) - 1) * (p.2.2.2.2.2.2 : ℝ) ^ 2 +
            (p.2.2.2.1 : ℝ) * Real.log (p.2.2.2.2.1 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (1 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (0, 0, 0, 0, 1, 1, 0)] with p hp
  have hlogM : 0 ≤ Real.log (p.2.2.2.2.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.2.2.2.2.1)
  have hN1 : (0 : ℝ) ≤ (p.2.2.2.2.2.1 : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hp.2.2.2.2.2.1)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  rw [d3rlTrainingComplexity_eq_mul_d3rlStepComplexity]
  push_cast
  calc
    (p.1 : ℝ) * p.2.1 * p.2.2.1 *
        (d3rlStepComplexity p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 : ℝ)
      ≤ (p.1 : ℝ) * p.2.1 * p.2.2.1 * ((1 / Real.log 2) *
          ((p.2.2.2.1 : ℝ) * p.2.2.2.2.2.2 +
            ((p.2.2.2.2.2.1 : ℝ) - 1) * (p.2.2.2.2.2.2 : ℝ) ^ 2 +
            (p.2.2.2.1 : ℝ) * Real.log (p.2.2.2.2.1 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (d3rlStepComplexity_le_real _ hp.2.2.2.2.1 hp.2.2.2.2.2.1 _) (by positivity)
    _ = (1 / Real.log 2) * ((p.1 : ℝ) * p.2.1 * p.2.2.1 *
          ((p.2.2.2.1 : ℝ) * p.2.2.2.2.2.2 +
            ((p.2.2.2.2.2.1 : ℝ) - 1) * (p.2.2.2.2.2.2 : ℝ) ^ 2 +
            (p.2.2.2.1 : ℝ) * Real.log (p.2.2.2.2.1 : ℝ))) := by ring

end AsymptoticComplexity

end Papers.arxiv_2104_02059
