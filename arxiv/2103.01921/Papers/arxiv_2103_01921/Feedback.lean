module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cohen, Guillaume Thiran, Homa
   Esfahanizadeh, Muriel Médard, "Stream Distributed Coded Computing", arXiv:2103.01921 (v1),
   https://arxiv.org/abs/2103.01921. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2103_01921.SystemModel
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Sum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Stream Distributed Coded Computing: Feedback-Based Tracking and Posteriori Reinforcement

Formalization of Section 5 (``, ``,
``, ``, and Algorithm 2 ``) of Cohen, Thiran,
Esfahanizadeh, and Médard, *Stream Distributed Coded Computing* (`arXiv:2103.01921v1`), under
standard Lean axioms.

## Main declarations

- **Adaptive EWMA moment estimators**: `ewmaStep`, `ewmaSeq`, `ewmaConst`,
  `ewmaSeq_inv_step_eq_avg`, `ewmaSeq_inv_step_sq_eq_avg`, `ewmaConst_add_eq`,
  `ewmaConst_eq_sum`, `ewmaConst_weights_sum_eq_one`, `ewmaConst_const`,
  `ewmaConst_add_const_signal`, `integral_ewmaConst`, `integral_ewmaConst_of_init_eq`,
  `tendsto_integral_ewmaConst`, `printedBatchEwma`, `printedBatchEwma_weights_lt_one`,
  `printedBatchEwma_ne_ewmaConst_witness`.
- **Full-job moment scaling and Gamma task/service model**: `jobMeanFromTask`,
  `jobSecondMomentFromTasks`, `jobSecondMomentProportional`,
  `integral_sum_tasks_eq_jobMeanFromTask`,
  `integral_sq_sum_tasks_eq_jobSecondMomentFromTasks`,
  `jobSecondMomentFromTasks_le_proportional`, `purged_task_sum_le_unpurged`,
  `purged_jobMean_le_unpurged`, `printedJobMeanFromTask`, `printedJobSecondFromTask`,
  `printedJobMeanFromTask_ne_jobMeanFromTask`,
  `printedJobMeanFromTask_ne_jobMeanFromTask_witness`, `gammaTaskLaw`, `gammaWorkerServiceLaw`,
  `gammaWorkerNode`, `hasLaw_sum_gammaTaskLaw`, `hasLaw_sum_range_gammaTaskLaw`,
  `integral_gammaTaskLaw`, `integral_sq_gammaTaskLaw`, `integral_gammaWorkerServiceLaw`,
  `integral_gammaWorkerServiceLaw_eq_mul_one`, `integral_sq_gammaWorkerServiceLaw`,
  `jobMoments_from_gammaTaskLaw_eq_fullJob`, `gammaWorkerServiceLaw_relError_le`,
  `gammaWorkerServiceLaw_relError_fullJob_le`,
  `tendsto_gammaWorkerServiceLaw_secondMoment_ratio`,
  `tendsto_gammaWorkerServiceLaw_secondMoment_fullJob_ratio`.
- **Posteriori job reinforcement and Algorithm 2**: `expectedJobCompRate`,
  `realizedJobCompRate`, `realizedJobCompRate_le_expectedJobCompRate`,
  `realizedJobCompRate_lt_expectedJobCompRate`, `tendsto_expected_sub_realized_of_halted`,
  `backupWorkers`, `disjoint_backupWorkers_active`, `backupWorkers_anti`,
  `exists_optimal_backup_subset`, `optimal_backup_subset_nonneg`, `optimal_backup_subset_pos`,
  `reinforceBudget`, `reinforceTaskBudget`, `reinforceTaskCount`, `sum_reinforceTask_unrounded_eq`,
  `sum_reinforceTaskCount_bounds`, `sum_reinforceTask_normalized_unrounded_eq`,
  `sum_reinforceTaskCount_normalized_bounds`, `printedReinforceBudget_ne_taskBudget_witness`,
  `repairedRateDeficit`, `printedRateDeficit`, `repairedRateDeficit_update`,
  `repairedRateDeficit_update_bounds`, `feedbackCumRate`, `repairedRateDeficit_cumRate_eq`,
  `repairedRateDeficit_cumRate_nonneg`, `printedRateDeficit_update`,
  `printedRateDeficit_amplification_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2103.01921v1`, lines 540–633):
- **Section 5.1 (``, lines 545–578)**:
  One-step EWMA recurrences (`ewmaStep`, `ewmaSeq`, `ewmaConst`), uniform sample-average
  specialization at $\alpha = \beta = 1/l$ (`ewmaSeq_inv_step_eq_avg`,
  `ewmaSeq_inv_step_sq_eq_avg`), $\Lambda$-step batch unrolling (`ewmaConst_add_eq`),
  expectation unbiasedness (`integral_ewmaConst`, `tendsto_integral_ewmaConst`), full-job moment
  scaling (`jobMeanFromTask`, `jobSecondMomentFromTasks`, `jobSecondMomentProportional`),
  Example `` (`gammaTaskLaw`, `gammaWorkerServiceLaw`,
  `hasLaw_sum_gammaTaskLaw`, `integral_gammaTaskLaw`, `integral_gammaWorkerServiceLaw`,
  `integral_sq_gammaWorkerServiceLaw`, `gammaWorkerServiceLaw_relError_le`,
  `tendsto_gammaWorkerServiceLaw_secondMoment_ratio`), and the unpurged upper-bound remark
  (`purged_task_sum_le_unpurged`, `purged_jobMean_le_unpurged`).
- **Section 5.2 (``, Algorithm 2 ``, lines 580–633)**:
  Expected and realized job computation rates (`expectedJobCompRate`, `realizedJobCompRate`,
  `realizedJobCompRate_le_expectedJobCompRate`, `tendsto_expected_sub_realized_of_halted`),
  backup worker set (`backupWorkers`, `disjoint_backupWorkers_active`, `backupWorkers_anti`),
  subset-sum backup selection (`exists_optimal_backup_subset`, `optimal_backup_subset_pos`),
  reinforcement budget and ceiling task allocation (`reinforceBudget`, `reinforceTaskBudget`,
  `reinforceTaskCount`, `sum_reinforceTask_unrounded_eq`, `sum_reinforceTaskCount_bounds`,
  `sum_reinforceTask_normalized_unrounded_eq`, `sum_reinforceTaskCount_normalized_bounds`), and
  Algorithm 2 deficit tracking (`repairedRateDeficit`, `repairedRateDeficit_update_bounds`,
  `repairedRateDeficit_cumRate_nonneg`).

## Formalization Notes

In `arXiv:2103.01921v1`, Section 5 contains four compiled-source discrepancies:
1. **Batch EWMA weights (lines 558–559)**: the $\Lambda$-step display prints
   $(1-\alpha)^{\Lambda-i}\alpha^i$ (missing binomial coefficients $\binom{\Lambda}{i}$ and
   reversing the exponent of $(1-\alpha)$) instead of the true unrolled geometric weights
   $(1-\alpha)^{i-1}\alpha$. For $\Lambda \ge 2$ and $0 < \alpha < 1$, the printed weights sum to
   strictly less than $1$ (`printedBatchEwma_weights_lt_one`,
   `printedBatchEwma_ne_ewmaConst_witness`).
2. **Task-to-job moment scaling in Equation (4) (line 564)**: prints
   $E[T_p] = E_P(l)/(K\Omega)$ and $E[T_p^2] \simeq S_P(l)/(K^2\Omega^2)$, dividing by $K\Omega$
   and $K^2\Omega^2$ rather than multiplying by $K\Omega$ and $(K\Omega)^2$, which contradicts
   Example 3 (line 571) whenever $K\Omega \ne 1$
   (`printedJobMeanFromTask_ne_jobMeanFromTask_witness`).
3. **Reinforcement task budget scaling (lines 602–603 and 626–627)**: defines
   $M_j \triangleq \max\{(K(\Omega - 1) - \mathcal{A}_j(l))\mu_N^j, 0\}$ (multiplying the
   remaining supportive task count by $\mu_N^j$) while describing $M_j$ as the number of
   reinforcing tasks and assigning $\lceil M_j / (\mu_N^j E_l[T_p]) \rceil$ tasks per worker,
   whose unrounded sum equals $(K(\Omega - 1) - \mathcal{A}_j(l))\mu_N^j$ rather than
   $K(\Omega - 1) - \mathcal{A}_j(l)$ whenever $\mu_N^j \ne 1$
   (`printedReinforceBudget_ne_taskBudget_witness`).
4. **Algorithm 2 deficit update sign (lines 597 and 615)**: prints
   $\mu_{\Delta(j)} = \mu_E^j(l) + \mu_{FB}^j - \mu_R^j(l)$ with $+\mu_{FB}^j$ instead of
   $-\mu_{FB}^j$, so the feedback update $\mu_{FB}^j := \mu_{FB}^j + \mu_N^j$ increases
   $\mu_{\Delta(j)}$ by $+\mu_N^j$ instead of reducing the remaining deficit
   (`printedRateDeficit_amplification_witness`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_01921

/-! ### Section 5.1: Adaptive EWMA Moment Estimators -/

section AdaptiveEWMA

/-- One-step exponentially weighted moving average (EWMA) update `(1 - α) * prev + α * sample`. -/
def ewmaStep (α prev sample : ℝ) : ℝ :=
  (1 - α) * prev + α * sample

lemma ewmaStep_def (α prev sample : ℝ) :
    ewmaStep α prev sample = (1 - α) * prev + α * sample := rfl

/-- Time-varying EWMA sequence `E_p(l)` starting from `init` at `l = 0` with step sizes `α(l)`
and observations `u(l)`. -/
def ewmaSeq (α : ℕ → ℝ) (init : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => init
  | l + 1 => ewmaStep (α (l + 1)) (ewmaSeq α init u l) (u (l + 1))

@[simp]
lemma ewmaSeq_zero (α : ℕ → ℝ) (init : ℝ) (u : ℕ → ℝ) :
    ewmaSeq α init u 0 = init := rfl

@[simp]
lemma ewmaSeq_succ (α : ℕ → ℝ) (init : ℝ) (u : ℕ → ℝ) (l : ℕ) :
    ewmaSeq α init u (l + 1) = ewmaStep (α (l + 1)) (ewmaSeq α init u l) (u (l + 1)) := rfl

/-- Constant-gain EWMA sequence with fixed forgetting factor `α`. -/
def ewmaConst (α init : ℝ) (u : ℕ → ℝ) (l : ℕ) : ℝ :=
  ewmaSeq (fun _ => α) init u l

lemma ewmaConst_def (α init : ℝ) (u : ℕ → ℝ) (l : ℕ) :
    ewmaConst α init u l = ewmaSeq (fun _ => α) init u l := rfl

@[simp]
lemma ewmaConst_zero (α init : ℝ) (u : ℕ → ℝ) :
    ewmaConst α init u 0 = init := rfl

@[simp]
lemma ewmaConst_succ (α init : ℝ) (u : ℕ → ℝ) (l : ℕ) :
    ewmaConst α init u (l + 1) = ewmaStep α (ewmaConst α init u l) (u (l + 1)) := rfl

/-- When `α(k) = 1 / k`, the EWMA first-moment estimator at step `l ≥ 1` equals the unweighted
arithmetic mean `(1 / l) * ∑_{k=1}^l u(k)` regardless of the initial estimate `e₀`. -/
theorem ewmaSeq_inv_step_eq_avg (e₀ : ℝ) (u : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ewmaSeq (fun k => 1 / (k : ℝ)) e₀ u l = (∑ k ∈ Finset.range l, u (k + 1)) / l := by
  induction l with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [ewmaStep_def]
    · have hn1 : 1 ≤ n := hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ewmaSeq_succ, ih hn1, ewmaStep_def, Finset.sum_range_succ]
      push_cast
      field_simp [hn_ne, hn1_ne]
      ring

/-- Second-moment specialization: when `β(k) = 1 / k`, the EWMA second-moment estimator at step
`l ≥ 1` equals the sample second moment `(1 / l) * ∑_{k=1}^l u(k)^2`. -/
theorem ewmaSeq_inv_step_sq_eq_avg (s₀ : ℝ) (u : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ewmaSeq (fun k => 1 / (k : ℝ)) s₀ (fun k => u k ^ 2) l =
      (∑ k ∈ Finset.range l, u (k + 1) ^ 2) / l :=
  ewmaSeq_inv_step_eq_avg s₀ (fun k => u k ^ 2) hl

/-- Exact `Λ`-step batch unrolling of the constant-gain EWMA recurrence from step `m` to
`m + Λ`. -/
theorem ewmaConst_add_eq (α e₀ : ℝ) (u : ℕ → ℝ) (m Λ : ℕ) :
    ewmaConst α e₀ u (m + Λ) =
      (1 - α) ^ Λ * ewmaConst α e₀ u m +
        ∑ i ∈ Finset.range Λ, (1 - α) ^ i * α * u (m + Λ - i) := by
  induction Λ with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ewmaConst_succ, ewmaStep_def, ih, Finset.sum_range_succ',
      mul_add, Finset.mul_sum]
    have hsum :
        ∑ x ∈ Finset.range k, (1 - α) * ((1 - α) ^ x * α * u (m + k - x)) =
          ∑ x ∈ Finset.range k, (1 - α) ^ (x + 1) * α * u (m + (k + 1) - (x + 1)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hidx : m + (k + 1) - (x + 1) = m + k - x := by omega
      rw [hidx, pow_succ']
      ring
    rw [hsum]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_assoc, pow_succ']
    ring

/-- Closed-form unrolling of `ewmaConst α e₀ u l` from `l = 0`. -/
theorem ewmaConst_eq_sum (α e₀ : ℝ) (u : ℕ → ℝ) (l : ℕ) :
    ewmaConst α e₀ u l =
      (1 - α) ^ l * e₀ + ∑ i ∈ Finset.range l, (1 - α) ^ i * α * u (l - i) := by
  simpa using ewmaConst_add_eq α e₀ u 0 l

/-- The geometric EWMA weights `(1 - α)^l` and `(1 - α)^i * α` (`0 ≤ i < l`) sum identically to
`1` for every `α : ℝ` and `l : ℕ`. -/
theorem ewmaConst_weights_sum_eq_one (α : ℝ) (l : ℕ) :
    (1 - α) ^ l + ∑ i ∈ Finset.range l, (1 - α) ^ i * α = 1 := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hstep : (1 - α) ^ (n + 1) + (1 - α) ^ n * α = (1 - α) ^ n := by
      rw [pow_succ]
      ring
    calc
      (1 - α) ^ (n + 1) + ∑ x ∈ Finset.range n, (1 - α) ^ x * α + (1 - α) ^ n * α =
          ((1 - α) ^ (n + 1) + (1 - α) ^ n * α) + ∑ x ∈ Finset.range n, (1 - α) ^ x * α := by
        ring
      _ = (1 - α) ^ n + ∑ x ∈ Finset.range n, (1 - α) ^ x * α := by rw [hstep]
      _ = 1 := ih

/-- Constant-signal invariance: `ewmaConst α c (fun _ => c) l = c`. -/
theorem ewmaConst_const (α c : ℝ) (l : ℕ) :
    ewmaConst α c (fun _ => c) l = c := by
  rw [ewmaConst_eq_sum]
  have hsum :
      ∑ i ∈ Finset.range l, (1 - α) ^ i * α * c =
        (∑ i ∈ Finset.range l, (1 - α) ^ i * α) * c := by
    rw [Finset.sum_mul]
  rw [hsum]
  calc
    (1 - α) ^ l * c + (∑ i ∈ Finset.range l, (1 - α) ^ i * α) * c =
        ((1 - α) ^ l + ∑ i ∈ Finset.range l, (1 - α) ^ i * α) * c := by ring
    _ = 1 * c := by rw [ewmaConst_weights_sum_eq_one]
    _ = c := one_mul c

/-- Batch constant-signal invariance over `Λ` steps from `m` to `m + Λ`. -/
theorem ewmaConst_add_const_signal (α e₀ c : ℝ) (u : ℕ → ℝ) (m Λ : ℕ)
    (hprev : ewmaConst α e₀ u m = c) (hu : ∀ i ∈ Finset.range Λ, u (m + Λ - i) = c) :
    ewmaConst α e₀ u (m + Λ) = c := by
  rw [ewmaConst_add_eq, hprev]
  have hsum :
      ∑ i ∈ Finset.range Λ, (1 - α) ^ i * α * u (m + Λ - i) =
        (∑ i ∈ Finset.range Λ, (1 - α) ^ i * α) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [hu i hi]
  rw [hsum]
  calc
    (1 - α) ^ Λ * c + (∑ i ∈ Finset.range Λ, (1 - α) ^ i * α) * c =
        ((1 - α) ^ Λ + ∑ i ∈ Finset.range Λ, (1 - α) ^ i * α) * c := by ring
    _ = 1 * c := by rw [ewmaConst_weights_sum_eq_one]
    _ = c := one_mul c

/-- Expectation of `ewmaConst` when task realizations `U k` (`1 ≤ k ≤ l`) have common mean `μ`. -/
theorem integral_ewmaConst {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] (α e₀ μ : ℝ) (U : ℕ → Ω₀ → ℝ) (l : ℕ)
    (hint : ∀ k ∈ Finset.Icc 1 l, Integrable (U k) P)
    (hmean : ∀ k ∈ Finset.Icc 1 l, ∫ ω, U k ω ∂P = μ) :
    ∫ ω, ewmaConst α e₀ (fun k => U k ω) l ∂P = μ + (1 - α) ^ l * (e₀ - μ) := by
  have hfun :
      (fun ω => ewmaConst α e₀ (fun k => U k ω) l) =
        fun ω => (1 - α) ^ l * e₀ + ∑ i ∈ Finset.range l, (1 - α) ^ i * α * U (l - i) ω := by
    ext ω
    exact ewmaConst_eq_sum α e₀ (fun k => U k ω) l
  have hmem : ∀ i ∈ Finset.range l, l - i ∈ Finset.Icc 1 l := fun i hi => by
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  have hint_term :
      ∀ i ∈ Finset.range l, Integrable (fun ω => (1 - α) ^ i * α * U (l - i) ω) P :=
    fun i hi => (hint (l - i) (hmem i hi)).const_mul _
  rw [hfun, integral_add (integrable_const _) (integrable_finsetSum _ hint_term),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ hint_term]
  have hsum :
      ∑ i ∈ Finset.range l, ∫ ω, (1 - α) ^ i * α * U (l - i) ω ∂P =
        (∑ i ∈ Finset.range l, (1 - α) ^ i * α) * μ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_const_mul, hmean (l - i) (hmem i hi)]
  rw [hsum]
  have hw := ewmaConst_weights_sum_eq_one α l
  linear_combination μ * hw

/-- Exact unbiasedness of `ewmaConst` when initialized at the true task mean `e₀ = μ`. -/
theorem integral_ewmaConst_of_init_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] (α μ : ℝ) (U : ℕ → Ω₀ → ℝ) (l : ℕ)
    (hint : ∀ k ∈ Finset.Icc 1 l, Integrable (U k) P)
    (hmean : ∀ k ∈ Finset.Icc 1 l, ∫ ω, U k ω ∂P = μ) :
    ∫ ω, ewmaConst α μ (fun k => U k ω) l ∂P = μ := by
  rw [integral_ewmaConst P α μ μ U l hint hmean]
  ring

/-- Asymptotic unbiasedness of `ewmaConst` for any initial value `e₀` when `0 < α < 2`. -/
theorem tendsto_integral_ewmaConst {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2) (e₀ μ : ℝ)
    (U : ℕ → Ω₀ → ℝ) (hint : ∀ k, 1 ≤ k → Integrable (U k) P)
    (hmean : ∀ k, 1 ≤ k → ∫ ω, U k ω ∂P = μ) :
    Tendsto (fun l => ∫ ω, ewmaConst α e₀ (fun k => U k ω) l ∂P) atTop (𝓝 μ) := by
  have heq :
      (fun l => ∫ ω, ewmaConst α e₀ (fun k => U k ω) l ∂P) =
        fun l => μ + (1 - α) ^ l * (e₀ - μ) := by
    ext l
    exact integral_ewmaConst P α e₀ μ U l
      (fun k hk => hint k (Finset.mem_Icc.mp hk).1)
      (fun k hk => hmean k (Finset.mem_Icc.mp hk).1)
  rw [heq]
  have habs : |1 - α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const _)

/-- Literally printed `Λ`-step batch EWMA display (lines 558–559) with weights
`(1 - α)^(Λ - i) * α^i`. -/
def printedBatchEwma (α prev : ℝ) (u : ℕ → ℝ) (l Λ : ℕ) : ℝ :=
  (1 - α) ^ Λ * prev + ∑ i ∈ Finset.Icc 1 Λ, (1 - α) ^ (Λ - i) * α ^ i * u (l - i + 1)

lemma printedBatchEwma_def (α prev : ℝ) (u : ℕ → ℝ) (l Λ : ℕ) :
    printedBatchEwma α prev u l Λ =
      (1 - α) ^ Λ * prev + ∑ i ∈ Finset.Icc 1 Λ, (1 - α) ^ (Λ - i) * α ^ i * u (l - i + 1) :=
  rfl

/-- For `Λ ≥ 2` and `0 < α < 1`, the weights of `printedBatchEwma` miss the binomial coefficients
`Nat.choose Λ i` (`2 ≤ Λ = Nat.choose Λ 1`) and sum to strictly less than `1`. -/
theorem printedBatchEwma_weights_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {Λ : ℕ}
    (hΛ : 2 ≤ Λ) :
    (1 - α) ^ Λ + ∑ i ∈ Finset.Icc 1 Λ, (1 - α) ^ (Λ - i) * α ^ i < 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hbinom :
      (1 - α) ^ Λ + ∑ j ∈ Finset.range Λ,
        (Nat.choose Λ (j + 1) : ℝ) * (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) = 1 := by
    have hpow := add_pow α (1 - α) Λ
    rw [add_sub_cancel, one_pow, Finset.sum_range_succ'] at hpow
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one] at hpow
    calc
      (1 - α) ^ Λ + ∑ j ∈ Finset.range Λ,
          (Nat.choose Λ (j + 1) : ℝ) * (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) =
          (∑ j ∈ Finset.range Λ,
            α ^ (j + 1) * (1 - α) ^ (Λ - (j + 1)) * (Nat.choose Λ (j + 1) : ℝ)) +
            (1 - α) ^ Λ := by
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = 1 := hpow.symm
  have hIcc : Finset.Icc 1 Λ = Finset.Ico 1 (Λ + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hreindex :
      ∑ i ∈ Finset.Icc 1 Λ, (1 - α) ^ (Λ - i) * α ^ i =
        ∑ j ∈ Finset.range Λ, (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_comm 1 j]
  have hsum_lt :
      ∑ j ∈ Finset.range Λ, (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) <
        ∑ j ∈ Finset.range Λ,
          (Nat.choose Λ (j + 1) : ℝ) * (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) := by
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hj_le : j + 1 ≤ Λ := by
        rw [Finset.mem_range] at hj
        omega
      have hchoose : (1 : ℝ) ≤ (Nat.choose Λ (j + 1) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hj_le).ne'
      have hpos : 0 < (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) := by positivity
      calc
        (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) =
            1 * ((1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1)) := (one_mul _).symm
        _ ≤ (Nat.choose Λ (j + 1) : ℝ) * ((1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1)) :=
            mul_le_mul_of_nonneg_right hchoose hpos.le
        _ = (Nat.choose Λ (j + 1) : ℝ) * (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) := by ring
    · have hchoose : (1 : ℝ) < (Nat.choose Λ 1 : ℝ) := by
        rw [Nat.choose_one_right]
        exact_mod_cast hΛ
      have hpos : 0 < (1 - α) ^ (Λ - 1) * α ^ 1 := by positivity
      calc
        (1 - α) ^ (Λ - 1) * α ^ 1 = 1 * ((1 - α) ^ (Λ - 1) * α ^ 1) := (one_mul _).symm
        _ < (Nat.choose Λ 1 : ℝ) * ((1 - α) ^ (Λ - 1) * α ^ 1) :=
            mul_lt_mul_of_pos_right hchoose hpos
        _ = (Nat.choose Λ 1 : ℝ) * (1 - α) ^ (Λ - 1) * α ^ 1 := by ring
  calc
    (1 - α) ^ Λ + ∑ i ∈ Finset.Icc 1 Λ, (1 - α) ^ (Λ - i) * α ^ i =
        (1 - α) ^ Λ + ∑ j ∈ Finset.range Λ, (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) := by
      rw [hreindex]
    _ < (1 - α) ^ Λ + ∑ j ∈ Finset.range Λ,
          (Nat.choose Λ (j + 1) : ℝ) * (1 - α) ^ (Λ - (j + 1)) * α ^ (j + 1) :=
      add_lt_add_right hsum_lt _
    _ = 1 := hbinom

/-- Concrete witness (`Λ = 2`, `α = 1/2`, constant input `1`) separating `printedBatchEwma`
(`3/4`) from `ewmaConst` (`1`). -/
theorem printedBatchEwma_ne_ewmaConst_witness :
    printedBatchEwma (1 / 2) 1 (fun _ => 1) 2 2 = 3 / 4 ∧
      ewmaConst (1 / 2) 1 (fun _ => 1) (0 + 2) = 1 ∧
      printedBatchEwma (1 / 2) 1 (fun _ => 1) 2 2 ≠ ewmaConst (1 / 2) 1 (fun _ => 1) (0 + 2) := by
  have hprinted : printedBatchEwma (1 / 2) 1 (fun _ => 1) 2 2 = 3 / 4 := by
    rw [printedBatchEwma_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    simp
    norm_num
  have htrue : ewmaConst (1 / 2) 1 (fun _ => 1) (0 + 2) = 1 :=
    ewmaConst_const (1 / 2) 1 2
  refine ⟨hprinted, htrue, ?_⟩
  rw [hprinted, htrue]
  norm_num

end AdaptiveEWMA

/-! ### Section 5.1: Full-Job Moment Scaling and Gamma Task/Job Model -/

section MomentsAndGamma

/-- Full-job mean service time `K * Ω * E[U_p]` from task mean `taskMean` across `K * Ω` tasks. -/
def jobMeanFromTask (K : ℕ) (Ω taskMean : ℝ) : ℝ :=
  (K : ℝ) * Ω * taskMean

lemma jobMeanFromTask_def (K : ℕ) (Ω taskMean : ℝ) :
    jobMeanFromTask K Ω taskMean = (K : ℝ) * Ω * taskMean := rfl

/-- Exact full-job second moment `K * Ω * E[U_p^2] + K * Ω * (K * Ω - 1) * E[U_p]^2` for `K * Ω`
independent identically distributed tasks. -/
def jobSecondMomentFromTasks (K : ℕ) (Ω taskMean taskSecond : ℝ) : ℝ :=
  (K : ℝ) * Ω * taskSecond + ((K : ℝ) * Ω) * ((K : ℝ) * Ω - 1) * taskMean ^ 2

lemma jobSecondMomentFromTasks_def (K : ℕ) (Ω taskMean taskSecond : ℝ) :
    jobSecondMomentFromTasks K Ω taskMean taskSecond =
      (K : ℝ) * Ω * taskSecond + ((K : ℝ) * Ω) * ((K : ℝ) * Ω - 1) * taskMean ^ 2 := rfl

/-- Proportional second-moment scaling `(K * Ω)^2 * E[U_p^2]`. -/
def jobSecondMomentProportional (K : ℕ) (Ω taskSecond : ℝ) : ℝ :=
  ((K : ℝ) * Ω) ^ 2 * taskSecond

lemma jobSecondMomentProportional_def (K : ℕ) (Ω taskSecond : ℝ) :
    jobSecondMomentProportional K Ω taskSecond = ((K : ℝ) * Ω) ^ 2 * taskSecond := rfl

/-- The expectation of a sum of `s.card` tasks with common mean `taskMean` agrees with
`jobMeanFromTask K Ω taskMean` when `(s.card : ℝ) = K * Ω`. -/
theorem integral_sum_tasks_eq_jobMeanFromTask {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) {s : Finset ι} {U : ι → Ω₀ → ℝ} {taskMean : ℝ}
    (hint : ∀ i ∈ s, Integrable (U i) P)
    (hmean : ∀ i ∈ s, ∫ ω, U i ω ∂P = taskMean)
    (K : ℕ) (Ω : ℝ) (hcard : (s.card : ℝ) = (K : ℝ) * Ω) :
    ∫ ω, (∑ i ∈ s, U i ω) ∂P = jobMeanFromTask K Ω taskMean := by
  rw [integral_finsetSum s hint, Finset.sum_congr rfl hmean, Finset.sum_const, nsmul_eq_mul,
    hcard, jobMeanFromTask_def]

/-- The second moment of a sum of `s.card` pairwise independent `L²` tasks with common mean
`taskMean` and second moment `taskSecond` agrees with `jobSecondMomentFromTasks` when
`(s.card : ℝ) = K * Ω`. -/
theorem integral_sq_sum_tasks_eq_jobSecondMomentFromTasks {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {s : Finset ι} {U : ι → Ω₀ → ℝ}
    {taskMean taskSecond : ℝ} (hL2 : ∀ i ∈ s, MemLp (U i) 2 P)
    (hindep : Set.Pairwise ↑s fun i j => U i ⟂ᵢ[P] U j)
    (hmean : ∀ i ∈ s, ∫ ω, U i ω ∂P = taskMean)
    (hsec : ∀ i ∈ s, ∫ ω, U i ω ^ 2 ∂P = taskSecond)
    (K : ℕ) (Ω : ℝ) (hcard : (s.card : ℝ) = (K : ℝ) * Ω) :
    ∫ ω, (∑ i ∈ s, U i ω) ^ 2 ∂P = jobSecondMomentFromTasks K Ω taskMean taskSecond := by
  let S : Ω₀ → ℝ := fun ω => ∑ i ∈ s, U i ω
  have hS_eq : S = ∑ i ∈ s, U i := funext fun ω => (Finset.sum_apply ω s U).symm
  have hS_L2 : MemLp S 2 P := by
    rw [hS_eq]
    exact memLp_finsetSum' s hL2
  have hS_mean : ∫ ω, S ω ∂P = (s.card : ℝ) * taskMean := by
    rw [integral_finsetSum s (fun i hi => (hL2 i hi).integrable one_le_two),
      Finset.sum_congr rfl hmean, Finset.sum_const, nsmul_eq_mul]
  have hvar_sum : variance S P = ∑ i ∈ s, variance (U i) P := by
    rw [hS_eq]
    exact IndepFun.variance_sum hL2 hindep
  have hvar_each : ∀ i ∈ s, variance (U i) P = taskSecond - taskMean ^ 2 := fun i hi => by
    rw [variance_eq_sub (hL2 i hi)]
    simp only [Pi.pow_apply]
    rw [hsec i hi, hmean i hi]
  have hvar_S := variance_eq_sub hS_L2
  simp only [Pi.pow_apply] at hvar_S
  rw [hvar_sum, Finset.sum_congr rfl hvar_each, Finset.sum_const, nsmul_eq_mul, hS_mean] at hvar_S
  have hsec_S : ∫ ω, S ω ^ 2 ∂P =
      (s.card : ℝ) * taskSecond + (s.card : ℝ) * ((s.card : ℝ) - 1) * taskMean ^ 2 := by
    linear_combination -hvar_S
  rw [hsec_S, hcard, jobSecondMomentFromTasks_def]

/-- When `K ≥ 1`, `Ω ≥ 1`, and `taskMean ^ 2 ≤ taskSecond`, the exact independent-sum second
moment is bounded above by the proportional scaling `(K * Ω)^2 * taskSecond`. -/
theorem jobSecondMomentFromTasks_le_proportional {K : ℕ} (hK : 1 ≤ K) {Ω : ℝ} (hΩ : 1 ≤ Ω)
    {taskMean taskSecond : ℝ} (hvar : taskMean ^ 2 ≤ taskSecond) :
    jobSecondMomentFromTasks K Ω taskMean taskSecond ≤
      jobSecondMomentProportional K Ω taskSecond := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKΩ : 1 ≤ (K : ℝ) * Ω := by nlinarith
  rw [jobSecondMomentFromTasks_def, jobSecondMomentProportional_def]
  have hnonneg : 0 ≤ ((K : ℝ) * Ω) * ((K : ℝ) * Ω - 1) * (taskSecond - taskMean ^ 2) := by
    have : 0 ≤ (K : ℝ) * Ω := by linarith
    have : 0 ≤ (K : ℝ) * Ω - 1 := sub_nonneg.mpr hKΩ
    have : 0 ≤ taskSecond - taskMean ^ 2 := sub_nonneg.mpr hvar
    positivity
  linarith

/-- Purging upper bound (line 577): executing a subset `s₁ ⊆ s₂` of nonnegative tasks takes at
most the total time of `s₂`. -/
theorem purged_task_sum_le_unpurged {ι : Type*} {s₁ s₂ : Finset ι} (hsub : s₁ ⊆ s₂)
    {u : ι → ℝ} (hu : ∀ i ∈ s₂, 0 ≤ u i) :
    ∑ i ∈ s₁, u i ≤ ∑ i ∈ s₂, u i :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hu i hi

/-- Mean purged-job service time (`K` critical tasks) is bounded above by the unpurged `K * Ω`
job mean when `Ω ≥ 1` and `taskMean ≥ 0`. -/
theorem purged_jobMean_le_unpurged {K : ℕ} {Ω taskMean : ℝ} (hΩ : 1 ≤ Ω) (hmean : 0 ≤ taskMean) :
    (K : ℝ) * taskMean ≤ jobMeanFromTask K Ω taskMean := by
  rw [jobMeanFromTask_def]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [mul_nonneg hK hmean]

/-- Literally printed Equation (4) first moment (line 564), dividing by `K * Ω`. -/
noncomputable def printedJobMeanFromTask (K : ℕ) (Ω e : ℝ) : ℝ :=
  e / ((K : ℝ) * Ω)

lemma printedJobMeanFromTask_def (K : ℕ) (Ω e : ℝ) :
    printedJobMeanFromTask K Ω e = e / ((K : ℝ) * Ω) := rfl

/-- Literally printed Equation (4) second moment (line 564), dividing by `K^2 * Ω^2`. -/
noncomputable def printedJobSecondFromTask (K : ℕ) (Ω s : ℝ) : ℝ :=
  s / ((K : ℝ) ^ 2 * Ω ^ 2)

lemma printedJobSecondFromTask_def (K : ℕ) (Ω s : ℝ) :
    printedJobSecondFromTask K Ω s = s / ((K : ℝ) ^ 2 * Ω ^ 2) := rfl

/-- Exponential task service time distribution `U_p ~ Exp(K * Ω * μTilde / C)` in Example 3
(``, line 569). -/
noncomputable def gammaTaskLaw (K : ℕ) (Ω μTilde C : ℝ) : Measure ℝ :=
  expMeasure ((K : ℝ) * Ω * μTilde / C)

lemma gammaTaskLaw_def (K : ℕ) (Ω μTilde C : ℝ) :
    gammaTaskLaw K Ω μTilde C = expMeasure ((K : ℝ) * Ω * μTilde / C) := rfl

/-- Gamma service time distribution `T_p(φ) ~ Gamma(K * Ω * φ, K * Ω * μTilde / C)` for executing
load fraction `φ` of a job (``, line 569). -/
noncomputable def gammaWorkerServiceLaw (K : ℕ) (Ω μTilde C φ : ℝ) : Measure ℝ :=
  gammaMeasure ((K : ℝ) * Ω * φ) ((K : ℝ) * Ω * μTilde / C)

lemma gammaWorkerServiceLaw_def (K : ℕ) (Ω μTilde C φ : ℝ) :
    gammaWorkerServiceLaw K Ω μTilde C φ =
      gammaMeasure ((K : ℝ) * Ω * φ) ((K : ℝ) * Ω * μTilde / C) := rfl

/-- Worker node whose full-job service distribution is `gammaWorkerServiceLaw K Ω μTilde C 1`
and whose communication rate is `c`. -/
noncomputable def gammaWorkerNode (K : ℕ) (Ω μTilde C c : ℝ) : WorkerNode where
  commRate := c
  serviceLaw := gammaWorkerServiceLaw K Ω μTilde C 1

lemma gammaWorkerNode_def (K : ℕ) (Ω μTilde C c : ℝ) :
    gammaWorkerNode K Ω μTilde C c =
      ⟨c, gammaWorkerServiceLaw K Ω μTilde C 1⟩ := rfl

private lemma gamma_rate_pos {K : ℕ} (hK : 0 < K) {Ω μTilde C : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) :
    0 < (K : ℝ) * Ω * μTilde / C := by
  have : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  positivity

private lemma gamma_shape_pos {K : ℕ} (hK : 0 < K) {Ω φ : ℝ} (hΩ : 0 < Ω) (hφ : 0 < φ) :
    0 < (K : ℝ) * Ω * φ := by
  have : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  positivity

lemma isProbabilityMeasure_gammaTaskLaw {K : ℕ} (hK : 0 < K) {Ω μTilde C : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) :
    IsProbabilityMeasure (gammaTaskLaw K Ω μTilde C) :=
  isProbabilityMeasure_expMeasure (gamma_rate_pos hK hΩ hμ hC)

lemma isProbabilityMeasure_gammaWorkerServiceLaw {K : ℕ} (hK : 0 < K) {Ω μTilde C φ : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) (hφ : 0 < φ) :
    IsProbabilityMeasure (gammaWorkerServiceLaw K Ω μTilde C φ) :=
  isProbabilityMeasure_gammaMeasure (gamma_shape_pos hK hΩ hφ) (gamma_rate_pos hK hΩ hμ hC)

/-- Sum of `s.card` (`s` nonempty) independent exponential tasks with law `gammaTaskLaw` follows
`gammaMeasure s.card (K * Ω * μTilde / C)`. -/
theorem hasLaw_sum_gammaTaskLaw {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {U : ι → Ω₀ → ℝ} {s : Finset ι} (hindep : iIndepFun U P) (hs : s.Nonempty)
    {K : ℕ} (hK : 0 < K) {Ω μTilde C : ℝ} (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C)
    (hlaw : ∀ i ∈ s, HasLaw (U i) (gammaTaskLaw K Ω μTilde C) P) :
    HasLaw (fun ω => ∑ i ∈ s, U i ω) (gammaMeasure (s.card : ℝ) ((K : ℝ) * Ω * μTilde / C)) P := by
  have hr := gamma_rate_pos hK hΩ hμ hC
  have hlaw' : ∀ i ∈ s, HasLaw (U i) (gammaMeasure 1 ((K : ℝ) * Ω * μTilde / C)) P :=
    fun i hi => hlaw i hi
  have h := hindep.hasLaw_sum_gammaMeasure hr hs (fun _ _ => zero_lt_one) hlaw'
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Sum of `m > 0` independent exponential tasks `U 0, ..., U (m - 1)` with law `gammaTaskLaw`
follows `gammaMeasure m (K * Ω * μTilde / C)`. -/
theorem hasLaw_sum_range_gammaTaskLaw {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {U : ℕ → Ω₀ → ℝ} {m : ℕ} (hm : 0 < m) (hindep : iIndepFun U P)
    {K : ℕ} (hK : 0 < K) {Ω μTilde C : ℝ} (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C)
    (hlaw : ∀ i < m, HasLaw (U i) (gammaTaskLaw K Ω μTilde C) P) :
    HasLaw (fun ω => ∑ i ∈ Finset.range m, U i ω)
      (gammaMeasure (m : ℝ) ((K : ℝ) * Ω * μTilde / C)) P := by
  have h := hasLaw_sum_gammaTaskLaw hindep (Finset.nonempty_range_iff.mpr hm.ne')
    hK hΩ hμ hC (fun i hi => hlaw i (Finset.mem_range.mp hi))
  simpa only [Finset.card_range] using h

/-- Mean task service time `E[U_p] = C / (K * Ω * μTilde)` in Example 3. -/
theorem integral_gammaTaskLaw {K : ℕ} (hK : 0 < K) {Ω μTilde C : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) :
    ∫ x, x ∂(gammaTaskLaw K Ω μTilde C) = C / ((K : ℝ) * Ω * μTilde) := by
  rw [gammaTaskLaw_def, integral_id_expMeasure (gamma_rate_pos hK hΩ hμ hC), inv_div]

/-- Second moment of a single exponential task `E[U_p^2] = 2 * C^2 / (K * Ω * μTilde)^2`. -/
theorem integral_sq_gammaTaskLaw {K : ℕ} (hK : 0 < K) {Ω μTilde C : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) :
    ∫ x, x ^ 2 ∂(gammaTaskLaw K Ω μTilde C) = 2 * C ^ 2 / ((K : ℝ) * Ω * μTilde) ^ 2 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [gammaTaskLaw_def, integral_sq_expMeasure (gamma_rate_pos hK hΩ hμ hC)]
  field_simp [hK_ne, hΩ.ne', hμ.ne', hC.ne']

/-- First moment `E[T_p(φ_p)] = φ_p * (C / μTilde)` of the Gamma worker service time (line 571). -/
theorem integral_gammaWorkerServiceLaw {K : ℕ} (hK : 0 < K) {Ω μTilde C φ : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) (hφ : 0 < φ) :
    ∫ x, x ∂(gammaWorkerServiceLaw K Ω μTilde C φ) = φ * (C / μTilde) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [gammaWorkerServiceLaw_def,
    integral_id_gammaMeasure (gamma_shape_pos hK hΩ hφ) (gamma_rate_pos hK hΩ hμ hC)]
  field_simp [hK_ne, hΩ.ne', hμ.ne', hC.ne']

/-- Scaling identity `E[T_p(φ_p)] = φ_p * E[T_p(1)]` in Example 3 (line 571). -/
theorem integral_gammaWorkerServiceLaw_eq_mul_one {K : ℕ} (hK : 0 < K) {Ω μTilde C φ : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) (hφ : 0 < φ) :
    ∫ x, x ∂(gammaWorkerServiceLaw K Ω μTilde C φ) =
      φ * ∫ x, x ∂(gammaWorkerServiceLaw K Ω μTilde C 1) := by
  rw [integral_gammaWorkerServiceLaw hK hΩ hμ hC hφ,
    integral_gammaWorkerServiceLaw hK hΩ hμ hC zero_lt_one, one_mul]

/-- Second moment `E[T_p(φ_p)^2] = φ_p * (φ_p + 1 / (K * Ω)) * (C^2 / μTilde^2)` of the Gamma
worker service time (line 571). -/
theorem integral_sq_gammaWorkerServiceLaw {K : ℕ} (hK : 0 < K) {Ω μTilde C φ : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) (hφ : 0 < φ) :
    ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw K Ω μTilde C φ) =
      φ * (φ + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [gammaWorkerServiceLaw_def,
    integral_sq_gammaMeasure (gamma_shape_pos hK hΩ hφ) (gamma_rate_pos hK hΩ hμ hC)]
  field_simp [hK_ne, hΩ.ne', hμ.ne', hC.ne']

/-- Exact consistency of `jobMeanFromTask` and `jobSecondMomentFromTasks` with the full-job
Gamma law `gammaWorkerServiceLaw K Ω μTilde C 1` in Example 3. -/
theorem jobMoments_from_gammaTaskLaw_eq_fullJob {K : ℕ} (hK : 0 < K) {Ω μTilde C : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) :
    jobMeanFromTask K Ω (∫ x, x ∂(gammaTaskLaw K Ω μTilde C)) =
        ∫ x, x ∂(gammaWorkerServiceLaw K Ω μTilde C 1) ∧
      jobSecondMomentFromTasks K Ω (∫ x, x ∂(gammaTaskLaw K Ω μTilde C))
          (∫ x, x ^ 2 ∂(gammaTaskLaw K Ω μTilde C)) =
        ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw K Ω μTilde C 1) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [integral_gammaTaskLaw hK hΩ hμ hC, integral_sq_gammaTaskLaw hK hΩ hμ hC,
    integral_gammaWorkerServiceLaw hK hΩ hμ hC zero_lt_one,
    integral_sq_gammaWorkerServiceLaw hK hΩ hμ hC zero_lt_one,
    jobMeanFromTask_def, jobSecondMomentFromTasks_def]
  constructor
  · field_simp [hK_ne, hΩ.ne', hμ.ne']
  · field_simp [hK_ne, hΩ.ne', hμ.ne']
    ring

/-- For any nonzero task mean `e` with `K * Ω > 0` and `K * Ω ≠ 1`, `printedJobMeanFromTask`
disagrees with `jobMeanFromTask`. -/
theorem printedJobMeanFromTask_ne_jobMeanFromTask {K : ℕ} (hK : 0 < K) {Ω e : ℝ}
    (hΩ : 0 < Ω) (he : e ≠ 0) (hne : (K : ℝ) * Ω ≠ 1) :
    printedJobMeanFromTask K Ω e ≠ jobMeanFromTask K Ω e := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKΩ_pos : 0 < (K : ℝ) * Ω := mul_pos hK_pos hΩ
  rw [printedJobMeanFromTask_def, jobMeanFromTask_def]
  intro heq
  have hmul : e = ((K : ℝ) * Ω) ^ 2 * e := by
    have h := (div_eq_iff hKΩ_pos.ne').mp heq
    linarith [show (K : ℝ) * Ω * e * ((K : ℝ) * Ω) = ((K : ℝ) * Ω) ^ 2 * e by ring]
  have hsq : ((K : ℝ) * Ω) ^ 2 = 1 := by
    have : (((K : ℝ) * Ω) ^ 2 - 1) * e = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact absurd h2 he
  have h1 : ((K : ℝ) * Ω - 1) * ((K : ℝ) * Ω + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h1 with hsub | hadd
  · exact hne (sub_eq_zero.mp hsub)
  · linarith

/-- Concrete Example 3 witness (`K = 2`, `Ω = 3/2`, `μTilde = 1`, `C = 6`) showing that
`printedJobMeanFromTask` (`2/3`) contradicts `E[T_p(1)] = 6` (`jobMeanFromTask = 6`) and
`printedJobSecondFromTask` (`8/9`) contradicts `E[T_p(1)^2] = 48`
(`jobSecondMomentFromTasks = 48`). -/
theorem printedJobMeanFromTask_ne_jobMeanFromTask_witness :
    let e := ∫ x, x ∂(gammaTaskLaw 2 (3 / 2) 1 6)
    let s := ∫ x, x ^ 2 ∂(gammaTaskLaw 2 (3 / 2) 1 6)
    e = 2 ∧
      jobMeanFromTask 2 (3 / 2) e = 6 ∧
      ∫ x, x ∂(gammaWorkerServiceLaw 2 (3 / 2) 1 6 1) = 6 ∧
      printedJobMeanFromTask 2 (3 / 2) e = 2 / 3 ∧
      printedJobMeanFromTask 2 (3 / 2) e ≠ jobMeanFromTask 2 (3 / 2) e ∧
      s = 8 ∧
      jobSecondMomentFromTasks 2 (3 / 2) e s = 48 ∧
      ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw 2 (3 / 2) 1 6 1) = 48 ∧
      printedJobSecondFromTask 2 (3 / 2) s = 8 / 9 ∧
      printedJobSecondFromTask 2 (3 / 2) s ≠ jobSecondMomentFromTasks 2 (3 / 2) e s := by
  intro e s
  have he : e = 2 := by
    dsimp [e]
    rw [integral_gammaTaskLaw (by norm_num : 0 < 2) (by norm_num) one_pos (by norm_num)]
    norm_num
  have hjob : jobMeanFromTask 2 (3 / 2) e = 6 := by
    rw [he, jobMeanFromTask_def]
    norm_num
  have hgamma : ∫ x, x ∂(gammaWorkerServiceLaw 2 (3 / 2) 1 6 1) = 6 := by
    rw [integral_gammaWorkerServiceLaw (by norm_num : 0 < 2) (by norm_num) one_pos (by norm_num)
      one_pos]
    norm_num
  have hprinted : printedJobMeanFromTask 2 (3 / 2) e = 2 / 3 := by
    rw [he, printedJobMeanFromTask_def]
    norm_num
  have hs : s = 8 := by
    dsimp [s]
    rw [integral_sq_gammaTaskLaw (by norm_num : 0 < 2) (by norm_num) one_pos (by norm_num)]
    norm_num
  have hjob2 : jobSecondMomentFromTasks 2 (3 / 2) e s = 48 := by
    rw [he, hs, jobSecondMomentFromTasks_def]
    norm_num
  have hgamma2 : ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw 2 (3 / 2) 1 6 1) = 48 := by
    rw [integral_sq_gammaWorkerServiceLaw (by norm_num : 0 < 2) (by norm_num) one_pos
      (by norm_num) one_pos]
    norm_num
  have hprinted2 : printedJobSecondFromTask 2 (3 / 2) s = 8 / 9 := by
    rw [hs, printedJobSecondFromTask_def]
    norm_num
  refine ⟨he, hjob, hgamma, hprinted, ?_, hs, hjob2, hgamma2, hprinted2, ?_⟩
  · rw [hprinted, hjob]
    norm_num
  · rw [hprinted2, hjob2]
    norm_num

/-- Relative error of `E[T_p(φ)^2]` against `φ^2 * (C^2 / μTilde^2)` is at most
`1 / (K * Ω * φLo)` whenever `0 < φLo ≤ φ` (line 573). -/
theorem gammaWorkerServiceLaw_relError_le {K : ℕ} (hK : 0 < K) {Ω μTilde C φ φLo : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) (hφLo : 0 < φLo) (hφ : φLo ≤ φ) :
    |∫ x, x ^ 2 ∂(gammaWorkerServiceLaw K Ω μTilde C φ) - φ ^ 2 * (C ^ 2 / μTilde ^ 2)| /
        (φ ^ 2 * (C ^ 2 / μTilde ^ 2)) ≤
      1 / ((K : ℝ) * Ω * φLo) := by
  have hφ_pos : 0 < φ := lt_of_lt_of_le hφLo hφ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbase_pos : 0 < φ ^ 2 * (C ^ 2 / μTilde ^ 2) := by positivity
  have hKΩ_pos : 0 < (K : ℝ) * Ω := by positivity
  rw [integral_sq_gammaWorkerServiceLaw hK hΩ hμ hC hφ_pos]
  have hdiff :
      φ * (φ + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2) - φ ^ 2 * (C ^ 2 / μTilde ^ 2) =
        (φ ^ 2 * (C ^ 2 / μTilde ^ 2)) * (1 / ((K : ℝ) * Ω * φ)) := by
    field_simp [hφ_pos.ne', hK_pos.ne', hΩ.ne', hμ.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos hbase_pos, mul_div_cancel_left₀ _ hbase_pos.ne',
    abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left hφ hKΩ_pos.le)

/-- Relative error of `E[T_p(φ)^2]` against `φ^2 * E[T_p(1)^2]` is at most `1 / (K * Ω * φLo)`
whenever `0 < φLo ≤ φ` and `φLo ≤ 1` (line 571). -/
theorem gammaWorkerServiceLaw_relError_fullJob_le {K : ℕ} (hK : 0 < K) {Ω μTilde C φ φLo : ℝ}
    (hΩ : 0 < Ω) (hμ : 0 < μTilde) (hC : 0 < C) (hφLo : 0 < φLo) (hφLo_le : φLo ≤ 1)
    (hφ : φLo ≤ φ) :
    |∫ x, x ^ 2 ∂(gammaWorkerServiceLaw K Ω μTilde C φ) -
          φ ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw K Ω μTilde C 1)| /
        (φ ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw K Ω μTilde C 1)) ≤
      1 / ((K : ℝ) * Ω * φLo) := by
  have hφ_pos : 0 < φ := lt_of_lt_of_le hφLo hφ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKΩ_pos : 0 < (K : ℝ) * Ω := by positivity
  rw [integral_sq_gammaWorkerServiceLaw hK hΩ hμ hC hφ_pos,
    integral_sq_gammaWorkerServiceLaw hK hΩ hμ hC zero_lt_one]
  have hdenom_pos : 0 < φ ^ 2 * (1 * (1 + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2)) := by
    positivity
  have hquot :
      |φ * (φ + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2) -
          φ ^ 2 * (1 * (1 + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2))| /
        (φ ^ 2 * (1 * (1 + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2))) =
      |1 - φ| / (φ * ((K : ℝ) * Ω + 1)) := by
    have hnum :
        φ * (φ + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2) -
          φ ^ 2 * (1 * (1 + 1 / ((K : ℝ) * Ω)) * (C ^ 2 / μTilde ^ 2)) =
        (φ * (C ^ 2 / μTilde ^ 2) / ((K : ℝ) * Ω)) * (1 - φ) := by
      field_simp [hK_pos.ne', hΩ.ne', hμ.ne']
      ring
    have hfac_pos : 0 < φ * (C ^ 2 / μTilde ^ 2) / ((K : ℝ) * Ω) := by positivity
    rw [hnum, abs_mul, abs_of_pos hfac_pos]
    field_simp [hφ_pos.ne', hK_pos.ne', hΩ.ne', hμ.ne', hC.ne',
      (by positivity : (K : ℝ) * Ω + 1 ≠ 0)]
  rw [hquot]
  rcases le_or_gt φ 1 with hφ1 | hφ1
  · have habs : |1 - φ| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hφ1)]
      linarith
    have hden_ge : (K : ℝ) * Ω * φLo ≤ φ * ((K : ℝ) * Ω + 1) := by
      have : (K : ℝ) * Ω * φLo ≤ φ * ((K : ℝ) * Ω) := by
        calc
          (K : ℝ) * Ω * φLo ≤ (K : ℝ) * Ω * φ := mul_le_mul_of_nonneg_left hφ hKΩ_pos.le
          _ = φ * ((K : ℝ) * Ω) := by ring
      nlinarith
    calc
      |1 - φ| / (φ * ((K : ℝ) * Ω + 1)) ≤ 1 / (φ * ((K : ℝ) * Ω + 1)) :=
        div_le_div_of_nonneg_right habs (by positivity)
      _ ≤ 1 / ((K : ℝ) * Ω * φLo) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
  · have habs : |1 - φ| ≤ φ := by
      rw [abs_of_neg (sub_neg.mpr hφ1)]
      linarith
    have hden_ge : (K : ℝ) * Ω * φLo ≤ (K : ℝ) * Ω + 1 := by
      have : (K : ℝ) * Ω * φLo ≤ (K : ℝ) * Ω * 1 :=
        mul_le_mul_of_nonneg_left hφLo_le hKΩ_pos.le
      linarith
    calc
      |1 - φ| / (φ * ((K : ℝ) * Ω + 1)) ≤ φ / (φ * ((K : ℝ) * Ω + 1)) :=
        div_le_div_of_nonneg_right habs (by positivity)
      _ = 1 / ((K : ℝ) * Ω + 1) := by
        rw [div_mul_eq_div_div, div_self hφ_pos.ne']
      _ ≤ 1 / ((K : ℝ) * Ω * φLo) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge

/-- Convergence of `E[T_p(φ)^2] / (φ^2 * (C^2 / μTilde^2))` to `1` as `K * Ω * φLo → ∞`. -/
theorem tendsto_gammaWorkerServiceLaw_secondMoment_ratio {ι : Type*} {l : Filter ι}
    {K : ι → ℕ} {Ω φ φLo : ι → ℝ} {μTilde C : ℝ} (hμ : 0 < μTilde) (hC : 0 < C)
    (hK : ∀ᶠ n in l, 0 < K n) (hΩ : ∀ᶠ n in l, 0 < Ω n)
    (hφLo : ∀ᶠ n in l, 0 < φLo n) (hφ : ∀ᶠ n in l, φLo n ≤ φ n)
    (htend : Tendsto (fun n => (K n : ℝ) * Ω n * φLo n) l atTop) :
    Tendsto
      (fun n => (∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n))) /
        (φ n ^ 2 * (C ^ 2 / μTilde ^ 2)))
      l (𝓝 1) := by
  have hzero : Tendsto (fun n => 1 / ((K n : ℝ) * Ω n * φLo n)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop htend
  have hlo :
      (fun _ : ι => (1 : ℝ)) ≤ᶠ[l]
        fun n => (∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n))) /
          (φ n ^ 2 * (C ^ 2 / μTilde ^ 2)) := by
    filter_upwards [hK, hΩ, hφLo, hφ] with n hKn hΩn hφLon hφn
    have hφ_pos : 0 < φ n := lt_of_lt_of_le hφLon hφn
    have hKn_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr hKn
    rw [integral_sq_gammaWorkerServiceLaw hKn hΩn hμ hC hφ_pos]
    have hbase_pos : 0 < φ n ^ 2 * (C ^ 2 / μTilde ^ 2) := by positivity
    rw [le_div_iff₀ hbase_pos, one_mul]
    have hmul : φ n ^ 2 ≤ φ n * (φ n + 1 / ((K n : ℝ) * Ω n)) := by
      have : 0 ≤ φ n * (1 / ((K n : ℝ) * Ω n)) := by positivity
      linarith [show φ n * (φ n + 1 / ((K n : ℝ) * Ω n)) =
        φ n ^ 2 + φ n * (1 / ((K n : ℝ) * Ω n)) by ring]
    exact mul_le_mul_of_nonneg_right hmul (by positivity)
  have hhi :
      (fun n => (∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n))) /
          (φ n ^ 2 * (C ^ 2 / μTilde ^ 2))) ≤ᶠ[l]
        fun n => 1 + 1 / ((K n : ℝ) * Ω n * φLo n) := by
    filter_upwards [hK, hΩ, hφLo, hφ] with n hKn hΩn hφLon hφn
    have hφ_pos : 0 < φ n := lt_of_lt_of_le hφLon hφn
    have hbase_pos : 0 < φ n ^ 2 * (C ^ 2 / μTilde ^ 2) := by positivity
    have herr := gammaWorkerServiceLaw_relError_le hKn hΩn hμ hC hφLon hφn
    have habs :
        |∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n)) -
            φ n ^ 2 * (C ^ 2 / μTilde ^ 2)| ≤
          (1 / ((K n : ℝ) * Ω n * φLo n)) * (φ n ^ 2 * (C ^ 2 / μTilde ^ 2)) :=
      (div_le_iff₀ hbase_pos).mp herr
    have hsub := (abs_le.mp habs).2
    rw [div_le_iff₀ hbase_pos]
    linarith
  have hlim_hi :
      Tendsto (fun n => 1 + 1 / ((K n : ℝ) * Ω n * φLo n)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- Convergence of `E[T_p(φ)^2] / (φ^2 * E[T_p(1)^2])` to `1` as `K * Ω * φLo → ∞` when
`0 < φLo ≤ φ` and `φLo ≤ 1`. -/
theorem tendsto_gammaWorkerServiceLaw_secondMoment_fullJob_ratio {ι : Type*} {l : Filter ι}
    {K : ι → ℕ} {Ω φ φLo : ι → ℝ} {μTilde C : ℝ} (hμ : 0 < μTilde) (hC : 0 < C)
    (hK : ∀ᶠ n in l, 0 < K n) (hΩ : ∀ᶠ n in l, 0 < Ω n)
    (hφLo : ∀ᶠ n in l, 0 < φLo n) (hφLo_le : ∀ᶠ n in l, φLo n ≤ 1)
    (hφ : ∀ᶠ n in l, φLo n ≤ φ n)
    (htend : Tendsto (fun n => (K n : ℝ) * Ω n * φLo n) l atTop) :
    Tendsto
      (fun n => (∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n))) /
        (φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1)))
      l (𝓝 1) := by
  have hzero : Tendsto (fun n => 1 / ((K n : ℝ) * Ω n * φLo n)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop htend
  have hlo :
      (fun n => 1 - 1 / ((K n : ℝ) * Ω n * φLo n)) ≤ᶠ[l]
        fun n => (∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n))) /
          (φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1)) := by
    filter_upwards [hK, hΩ, hφLo, hφLo_le, hφ] with n hKn hΩn hφLon hφLo_len hφn
    have hφ_pos : 0 < φ n := lt_of_lt_of_le hφLon hφn
    have hKn_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr hKn
    have hbase_pos :
        0 < φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1) := by
      rw [integral_sq_gammaWorkerServiceLaw hKn hΩn hμ hC zero_lt_one]
      positivity
    have herr := gammaWorkerServiceLaw_relError_fullJob_le hKn hΩn hμ hC hφLon hφLo_len hφn
    have habs :
        |∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n)) -
            φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1)| ≤
          (1 / ((K n : ℝ) * Ω n * φLo n)) *
            (φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1)) :=
      (div_le_iff₀ hbase_pos).mp herr
    have hsub := (abs_le.mp habs).1
    rw [le_div_iff₀ hbase_pos]
    linarith
  have hhi :
      (fun n => (∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n))) /
          (φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1))) ≤ᶠ[l]
        fun n => 1 + 1 / ((K n : ℝ) * Ω n * φLo n) := by
    filter_upwards [hK, hΩ, hφLo, hφLo_le, hφ] with n hKn hΩn hφLon hφLo_len hφn
    have hφ_pos : 0 < φ n := lt_of_lt_of_le hφLon hφn
    have hKn_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr hKn
    have hbase_pos :
        0 < φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1) := by
      rw [integral_sq_gammaWorkerServiceLaw hKn hΩn hμ hC zero_lt_one]
      positivity
    have herr := gammaWorkerServiceLaw_relError_fullJob_le hKn hΩn hμ hC hφLon hφLo_len hφn
    have habs :
        |∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C (φ n)) -
            φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1)| ≤
          (1 / ((K n : ℝ) * Ω n * φLo n)) *
            (φ n ^ 2 * ∫ x, x ^ 2 ∂(gammaWorkerServiceLaw (K n) (Ω n) μTilde C 1)) :=
      (div_le_iff₀ hbase_pos).mp herr
    have hsub := (abs_le.mp habs).2
    rw [div_le_iff₀ hbase_pos]
    linarith
  have hlim_lo :
      Tendsto (fun n => 1 - 1 / ((K n : ℝ) * Ω n * φLo n)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero
  have hlim_hi :
      Tendsto (fun n => 1 + 1 / ((K n : ℝ) * Ω n * φLo n)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo hhi

end MomentsAndGamma

/-! ### Section 5.2: Posteriori Job Reinforcement and Algorithm 2 -/

section FeedbackReinforcement

/-- Expected job computation rate `μ_E^j(l) = (1 / |P(l,j)|) * ∑_{p ∈ P(l,j)} φ_p / E_{l_j}[T_p]`
(line 586). -/
noncomputable def expectedJobCompRate {ι : Type*} (active : Finset ι) (φ estInit : ι → ℝ) : ℝ :=
  (∑ p ∈ active, φ p / estInit p) / active.card

lemma expectedJobCompRate_def {ι : Type*} (active : Finset ι) (φ estInit : ι → ℝ) :
    expectedJobCompRate active φ estInit = (∑ p ∈ active, φ p / estInit p) / active.card := rfl

/-- Realized job computation rate `μ_R^j(l) = (1 / |P(l,j)|) * ∑_{p ∈ P(l,j)} φ_p / E_l[T_p]`
(line 586). -/
noncomputable def realizedJobCompRate {ι : Type*} (active : Finset ι) (φ estCurr : ι → ℝ) : ℝ :=
  (∑ p ∈ active, φ p / estCurr p) / active.card

lemma realizedJobCompRate_def {ι : Type*} (active : Finset ι) (φ estCurr : ι → ℝ) :
    realizedJobCompRate active φ estCurr = (∑ p ∈ active, φ p / estCurr p) / active.card := rfl

/-- Slowdown monotonicity: when estimated service times increase (`E_{l_j}[T_p] ≤ E_l[T_p]`) and
`φ_p ≥ 0`, the realized computation rate is at most the expected computation rate. -/
theorem realizedJobCompRate_le_expectedJobCompRate {ι : Type*} (active : Finset ι)
    (φ estInit estCurr : ι → ℝ) (hφ : ∀ p ∈ active, 0 ≤ φ p)
    (hinit : ∀ p ∈ active, 0 < estInit p) (hslow : ∀ p ∈ active, estInit p ≤ estCurr p) :
    realizedJobCompRate active φ estCurr ≤ expectedJobCompRate active φ estInit := by
  rw [realizedJobCompRate_def, expectedJobCompRate_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => ?_) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_left (hφ p hp) (hinit p hp) (hslow p hp)

/-- Strict slowdown inequality: if at least one active worker with `φ_p > 0` strictly slows
down (`E_{l_j}[T_p] < E_l[T_p]`), then `μ_R^j(l) < μ_E^j(l)`. -/
theorem realizedJobCompRate_lt_expectedJobCompRate {ι : Type*} {active : Finset ι}
    (φ estInit estCurr : ι → ℝ) (hφ : ∀ p ∈ active, 0 ≤ φ p)
    (hinit : ∀ p ∈ active, 0 < estInit p) (hslow : ∀ p ∈ active, estInit p ≤ estCurr p)
    (hstrict : ∃ p ∈ active, 0 < φ p ∧ estInit p < estCurr p) :
    realizedJobCompRate active φ estCurr < expectedJobCompRate active φ estInit := by
  obtain ⟨p₀, hp₀, hφ₀, hlt₀⟩ := hstrict
  have hne : active.Nonempty := ⟨p₀, hp₀⟩
  have hcard : (0 : ℝ) < active.card := Nat.cast_pos.mpr hne.card_pos
  rw [realizedJobCompRate_def, expectedJobCompRate_def]
  refine div_lt_div_of_pos_right ?_ hcard
  refine Finset.sum_lt_sum (fun p hp =>
    div_le_div_of_nonneg_left (hφ p hp) (hinit p hp) (hslow p hp))
    ⟨p₀, hp₀, div_lt_div_of_pos_left hφ₀ (hinit p₀ hp₀) hlt₀⟩

/-- Asymptotic halting-worker missing-rate formula (line 632): as the halted workers' estimated
service times `E_l[T_p] → ∞`, `μ_E^j(l) - μ_R^j(l)` converges to the halted workers' expected
rate share `(1 / |P(l,j)|) * ∑_{p ∈ active \ healthy} φ_p / E_{l_j}[T_p]`. -/
theorem tendsto_expected_sub_realized_of_halted {ι α : Type*} [DecidableEq ι] {l : Filter α}
    {active healthy : Finset ι} (hsub : healthy ⊆ active) (φ estInit : ι → ℝ)
    (estCurr : α → ι → ℝ) (hhealthy : ∀ p ∈ healthy, ∀ n, estCurr n p = estInit p)
    (hhalted : ∀ p ∈ active \ healthy, Tendsto (fun n => estCurr n p) l atTop) :
    Tendsto
      (fun n => expectedJobCompRate active φ estInit - realizedJobCompRate active φ (estCurr n))
      l (𝓝 ((∑ p ∈ active \ healthy, φ p / estInit p) / active.card)) := by
  have hunion : healthy ∪ active \ healthy = active := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint healthy (active \ healthy) := Finset.disjoint_sdiff
  have heq :
      (fun n => expectedJobCompRate active φ estInit - realizedJobCompRate active φ (estCurr n)) =
        fun n =>
          ((∑ p ∈ active \ healthy, φ p / estInit p) -
            ∑ p ∈ active \ healthy, φ p / estCurr n p) / active.card := by
    ext n
    have hsum_init :
        ∑ p ∈ active, φ p / estInit p =
          (∑ p ∈ healthy, φ p / estInit p) + ∑ p ∈ active \ healthy, φ p / estInit p := by
      conv_lhs => rw [← hunion]
      exact Finset.sum_union hdisj
    have hsum_curr :
        ∑ p ∈ active, φ p / estCurr n p =
          (∑ p ∈ healthy, φ p / estInit p) + ∑ p ∈ active \ healthy, φ p / estCurr n p := by
      have hsplit :
          ∑ p ∈ active, φ p / estCurr n p =
            (∑ p ∈ healthy, φ p / estCurr n p) + ∑ p ∈ active \ healthy, φ p / estCurr n p := by
        conv_lhs => rw [← hunion]
        exact Finset.sum_union hdisj
      rw [hsplit]
      congr 1
      exact Finset.sum_congr rfl fun p hp => by rw [hhealthy p hp n]
    rw [expectedJobCompRate_def, realizedJobCompRate_def, hsum_init, hsum_curr, ← sub_div]
    ring
  rw [heq]
  have hsum_zero :
      Tendsto (fun n => ∑ p ∈ active \ healthy, φ p / estCurr n p) l (𝓝 0) := by
    suffices ∀ s : Finset ι, (∀ p ∈ s, Tendsto (fun n => φ p / estCurr n p) l (𝓝 0)) →
        Tendsto (fun n => ∑ p ∈ s, φ p / estCurr n p) l (𝓝 0) from
      this (active \ healthy) fun p hp => tendsto_const_nhds.div_atTop (hhalted p hp)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hs a (Finset.mem_insert_self a s)).add
        (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
  simpa using (tendsto_const_nhds.sub hsum_zero).div_const (active.card : ℝ)

/-- Candidate backup worker set `P_j^c = P \ ⋃_{k=1}^j P(l, k)` available for posteriori
reinforcement of job `j` (line 619). -/
def backupWorkers {ι : Type*} [DecidableEq ι] (P : Finset ι) (active : ℕ → Finset ι)
    (j : ℕ) : Finset ι :=
  P \ (Finset.Icc 1 j).biUnion active

lemma backupWorkers_def {ι : Type*} [DecidableEq ι] (P : Finset ι) (active : ℕ → Finset ι)
    (j : ℕ) :
    backupWorkers P active j = P \ (Finset.Icc 1 j).biUnion active := rfl

@[simp]
lemma backupWorkers_zero {ι : Type*} [DecidableEq ι] (P : Finset ι) (active : ℕ → Finset ι) :
    backupWorkers P active 0 = P := by
  simp [backupWorkers_def]

lemma mem_backupWorkers_iff {ι : Type*} [DecidableEq ι] (P : Finset ι) (active : ℕ → Finset ι)
    (j : ℕ) (p : ι) :
    p ∈ backupWorkers P active j ↔ p ∈ P ∧ ∀ k ∈ Finset.Icc 1 j, p ∉ active k := by
  simp [backupWorkers_def]

lemma backupWorkers_succ {ι : Type*} [DecidableEq ι] (P : Finset ι) (active : ℕ → Finset ι)
    (j : ℕ) :
    backupWorkers P active (j + 1) = backupWorkers P active j \ active (j + 1) := by
  ext p
  simp only [mem_backupWorkers_iff, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hall⟩
    exact ⟨⟨hp, fun k hk => hall k ⟨hk.1, Nat.le_succ_of_le hk.2⟩⟩,
      hall (j + 1) ⟨Nat.succ_pos j, le_rfl⟩⟩
  · rintro ⟨⟨hp, hall⟩, hnot⟩
    refine ⟨hp, fun k hk => ?_⟩
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · exact hnot
    · exact hall k ⟨hk.1, Nat.lt_succ_iff.mp hlt⟩

/-- Backup workers `P_j^c` are disjoint from every active worker set `P(l, k)` for `1 ≤ k ≤ j`. -/
theorem disjoint_backupWorkers_active {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (active : ℕ → Finset ι) {j k : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    Disjoint (backupWorkers P active j) (active k) := by
  rw [Finset.disjoint_left]
  intro p hp hpk
  exact (mem_backupWorkers_iff P active j p).mp hp |>.2 k (Finset.mem_Icc.mpr ⟨hk1, hkj⟩) hpk

/-- The backup worker pool `P_j^c` shrinks monotonically as the job index `j` increases. -/
theorem backupWorkers_anti {ι : Type*} [DecidableEq ι] (P : Finset ι) (active : ℕ → Finset ι) :
    Antitone (backupWorkers P active) := by
  intro j₁ j₂ hj p hp
  rw [mem_backupWorkers_iff] at hp ⊢
  exact ⟨hp.1, fun k hk => hp.2 k (Finset.Icc_subset_Icc_right hj hk)⟩

/-- Unconditional existence of an optimal subset `P_j ⊆ P^c` maximizing `∑_{p ∈ P_j} rate(p)`
subject to `∑_{p ∈ P_j} rate(p) ≤ μ_Δ` whenever `0 ≤ μ_Δ` (lines 601 and 622). -/
theorem exists_optimal_backup_subset {ι : Type*} (Pc : Finset ι) (rate : ι → ℝ) {μDelta : ℝ}
    (hμ : 0 ≤ μDelta) :
    ∃ Pj ⊆ Pc, ∑ p ∈ Pj, rate p ≤ μDelta ∧
      ∀ Ps ⊆ Pc, ∑ p ∈ Ps, rate p ≤ μDelta → ∑ p ∈ Ps, rate p ≤ ∑ p ∈ Pj, rate p := by
  classical
  let feas : Finset (Finset ι) := Pc.powerset.filter (fun Ps => ∑ p ∈ Ps, rate p ≤ μDelta)
  have hempty : ∅ ∈ feas := by
    simp [feas, hμ]
  obtain ⟨Pj, hPj_mem, hPj_max⟩ :=
    Finset.exists_max_image feas (fun Ps => ∑ p ∈ Ps, rate p) ⟨∅, hempty⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hPj_mem
  refine ⟨Pj, hPj_mem.1, hPj_mem.2, fun Ps hPs_sub hPs_le => ?_⟩
  exact hPj_max Ps (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPs_sub, hPs_le⟩)

/-- Any optimal backup subset achieves nonnegative aggregate rate `0 ≤ μ_N^j` when `0 ≤ μ_Δ`. -/
theorem optimal_backup_subset_nonneg {ι : Type*} {Pc Pj : Finset ι} {rate : ι → ℝ} {μDelta : ℝ}
    (hmax : ∀ Ps ⊆ Pc, ∑ p ∈ Ps, rate p ≤ μDelta → ∑ p ∈ Ps, rate p ≤ ∑ p ∈ Pj, rate p)
    (hμ : 0 ≤ μDelta) :
    0 ≤ ∑ p ∈ Pj, rate p := by
  simpa using hmax ∅ (Finset.empty_subset Pc) (by simpa using hμ)

/-- If at least one backup worker `p ∈ P^c` has `0 < rate(p) ≤ μ_Δ`, any optimal backup subset
achieves strictly positive aggregate rate `0 < μ_N^j`. -/
theorem optimal_backup_subset_pos {ι : Type*} {Pc Pj : Finset ι} {rate : ι → ℝ} {μDelta : ℝ}
    (hmax : ∀ Ps ⊆ Pc, ∑ p ∈ Ps, rate p ≤ μDelta → ∑ p ∈ Ps, rate p ≤ ∑ p ∈ Pj, rate p)
    {p : ι} (hp : p ∈ Pc) (hrate_pos : 0 < rate p) (hrate_le : rate p ≤ μDelta) :
    0 < ∑ q ∈ Pj, rate q := by
  have hsingle := hmax {p} (Finset.singleton_subset_iff.mpr hp) (by simpa using hrate_le)
  rw [Finset.sum_singleton] at hsingle
  exact lt_of_lt_of_le hrate_pos hsingle

/-- Printed reinforcement parameter `M_j = max{(K * (Ω - 1) - A_j) * μ_N, 0}` (lines 602, 626). -/
def reinforceBudget (K : ℕ) (Ω A_j μN : ℝ) : ℝ :=
  max (((K : ℝ) * (Ω - 1) - A_j) * μN) 0

lemma reinforceBudget_def (K : ℕ) (Ω A_j μN : ℝ) :
    reinforceBudget K Ω A_j μN = max (((K : ℝ) * (Ω - 1) - A_j) * μN) 0 := rfl

/-- Dimensionless supportive-task reinforcement count `max{K * (Ω - 1) - A_j, 0}`. -/
def reinforceTaskBudget (K : ℕ) (Ω A_j : ℝ) : ℝ :=
  max ((K : ℝ) * (Ω - 1) - A_j) 0

lemma reinforceTaskBudget_def (K : ℕ) (Ω A_j : ℝ) :
    reinforceTaskBudget K Ω A_j = max ((K : ℝ) * (Ω - 1) - A_j) 0 := rfl

/-- Integer task assignment `⌈M_j / (μ_N * E_l[T_p])⌉` to backup worker `p` (line 603). -/
noncomputable def reinforceTaskCount (M_j μN estT : ℝ) : ℕ :=
  ⌈M_j / (μN * estT)⌉₊

lemma reinforceTaskCount_def (M_j μN estT : ℝ) :
    reinforceTaskCount M_j μN estT = ⌈M_j / (μN * estT)⌉₊ := rfl

/-- Exact unrounded sum of `reinforceBudget K Ω A_j μN / (μN * estT p)` across `P_j`, which
evaluates to `((K : ℝ) * (Ω - 1) - A_j) * μN` because `μN` cancels inside each summand and
reappears upon summing `1 / estT p`. -/
theorem sum_reinforceTask_unrounded_eq {ι : Type*} {Pj : Finset ι} {estT : ι → ℝ}
    {K : ℕ} {Ω A_j μN : ℝ} (hA : A_j ≤ (K : ℝ) * (Ω - 1)) (hμN_pos : 0 < μN)
    (hμN_eq : μN = ∑ p ∈ Pj, (1 / estT p)) (hestT : ∀ p ∈ Pj, 0 < estT p) :
    ∑ p ∈ Pj, reinforceBudget K Ω A_j μN / (μN * estT p) =
      ((K : ℝ) * (Ω - 1) - A_j) * μN := by
  have hnonneg : 0 ≤ ((K : ℝ) * (Ω - 1) - A_j) * μN :=
    mul_nonneg (sub_nonneg.mpr hA) hμN_pos.le
  rw [reinforceBudget_def, max_eq_left hnonneg]
  have hterm :
      ∀ p ∈ Pj, ((K : ℝ) * (Ω - 1) - A_j) * μN / (μN * estT p) =
        ((K : ℝ) * (Ω - 1) - A_j) * (1 / estT p) := fun p hp => by
    have hp_pos := hestT p hp
    field_simp [hμN_pos.ne', hp_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hμN_eq]

/-- Integer ceiling bounds for `reinforceTaskCount` with `M_j = reinforceBudget K Ω A_j μN`. -/
theorem sum_reinforceTaskCount_bounds {ι : Type*} {Pj : Finset ι} {estT : ι → ℝ}
    {K : ℕ} {Ω A_j μN : ℝ} (hA : A_j ≤ (K : ℝ) * (Ω - 1)) (hμN_pos : 0 < μN)
    (hμN_eq : μN = ∑ p ∈ Pj, (1 / estT p)) (hestT : ∀ p ∈ Pj, 0 < estT p) :
    ((K : ℝ) * (Ω - 1) - A_j) * μN ≤
        ∑ p ∈ Pj, (reinforceTaskCount (reinforceBudget K Ω A_j μN) μN (estT p) : ℝ) ∧
      ∑ p ∈ Pj, (reinforceTaskCount (reinforceBudget K Ω A_j μN) μN (estT p) : ℝ) <
        ((K : ℝ) * (Ω - 1) - A_j) * μN + Pj.card := by
  have hPj_ne : Pj.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hμN_eq
    linarith
  have hM_nonneg : 0 ≤ reinforceBudget K Ω A_j μN := le_max_right _ _
  have hunrounded := sum_reinforceTask_unrounded_eq hA hμN_pos hμN_eq hestT
  constructor
  · rw [← hunrounded]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [reinforceTaskCount_def]
    exact Nat.le_ceil _
  · have hlt :
        ∑ p ∈ Pj, (reinforceTaskCount (reinforceBudget K Ω A_j μN) μN (estT p) : ℝ) <
          ∑ p ∈ Pj, (reinforceBudget K Ω A_j μN / (μN * estT p) + 1) := by
      refine Finset.sum_lt_sum_of_nonempty hPj_ne fun p hp => ?_
      rw [reinforceTaskCount_def]
      have hp_pos := hestT p hp
      exact Nat.ceil_lt_add_one (div_nonneg hM_nonneg (mul_nonneg hμN_pos.le hp_pos.le))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hunrounded] at hlt
    exact hlt

/-- Exact fractional task conservation under the normalized task budget `reinforceTaskBudget`:
the unrounded assignments sum identically to `(K : ℝ) * (Ω - 1) - A_j`. -/
theorem sum_reinforceTask_normalized_unrounded_eq {ι : Type*} {Pj : Finset ι} {estT : ι → ℝ}
    {K : ℕ} {Ω A_j μN : ℝ} (hA : A_j ≤ (K : ℝ) * (Ω - 1)) (hμN_pos : 0 < μN)
    (hμN_eq : μN = ∑ p ∈ Pj, (1 / estT p)) (hestT : ∀ p ∈ Pj, 0 < estT p) :
    ∑ p ∈ Pj, reinforceTaskBudget K Ω A_j / (μN * estT p) =
      (K : ℝ) * (Ω - 1) - A_j := by
  have hnonneg : 0 ≤ (K : ℝ) * (Ω - 1) - A_j := sub_nonneg.mpr hA
  rw [reinforceTaskBudget_def, max_eq_left hnonneg]
  have hterm :
      ∀ p ∈ Pj, ((K : ℝ) * (Ω - 1) - A_j) / (μN * estT p) =
        (((K : ℝ) * (Ω - 1) - A_j) / μN) * (1 / estT p) := fun p hp => by
    have hp_pos := hestT p hp
    field_simp [hμN_pos.ne', hp_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hμN_eq]
  field_simp [hμN_pos.ne']

/-- Integer ceiling bounds under `reinforceTaskBudget`: the total assigned tasks lie in
`[K * (Ω - 1) - A_j, K * (Ω - 1) - A_j + |P_j|)`. -/
theorem sum_reinforceTaskCount_normalized_bounds {ι : Type*} {Pj : Finset ι} {estT : ι → ℝ}
    {K : ℕ} {Ω A_j μN : ℝ} (hA : A_j ≤ (K : ℝ) * (Ω - 1)) (hμN_pos : 0 < μN)
    (hμN_eq : μN = ∑ p ∈ Pj, (1 / estT p)) (hestT : ∀ p ∈ Pj, 0 < estT p) :
    (K : ℝ) * (Ω - 1) - A_j ≤
        ∑ p ∈ Pj, (reinforceTaskCount (reinforceTaskBudget K Ω A_j) μN (estT p) : ℝ) ∧
      ∑ p ∈ Pj, (reinforceTaskCount (reinforceTaskBudget K Ω A_j) μN (estT p) : ℝ) <
        (K : ℝ) * (Ω - 1) - A_j + Pj.card := by
  have hPj_ne : Pj.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hμN_eq
    linarith
  have hM_nonneg : 0 ≤ reinforceTaskBudget K Ω A_j := le_max_right _ _
  have hunrounded := sum_reinforceTask_normalized_unrounded_eq hA hμN_pos hμN_eq hestT
  constructor
  · rw [← hunrounded]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [reinforceTaskCount_def]
    exact Nat.le_ceil _
  · have hlt :
        ∑ p ∈ Pj, (reinforceTaskCount (reinforceTaskBudget K Ω A_j) μN (estT p) : ℝ) <
          ∑ p ∈ Pj, (reinforceTaskBudget K Ω A_j / (μN * estT p) + 1) := by
      refine Finset.sum_lt_sum_of_nonempty hPj_ne fun p hp => ?_
      rw [reinforceTaskCount_def]
      have hp_pos := hestT p hp
      exact Nat.ceil_lt_add_one (div_nonneg hM_nonneg (mul_nonneg hμN_pos.le hp_pos.le))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hunrounded] at hlt
    exact hlt

/-- Concrete witness (`K = 2`, `Ω = 2`, `A_j = 1`, backup worker with `E_l[T_p] = 1/2` so
`μ_N^j = 2`) showing that `reinforceBudget` yields `2` reinforcing tasks instead of the
remaining supportive task count `K * (Ω - 1) - A_j = 1`. -/
theorem printedReinforceBudget_ne_taskBudget_witness :
    let Pj : Finset (Fin 1) := Finset.univ
    let estT : Fin 1 → ℝ := fun _ => 1 / 2
    let μN : ℝ := ∑ p ∈ Pj, (1 / estT p)
    μN = 2 ∧
      ∑ p ∈ Pj, reinforceBudget 2 2 1 μN / (μN * estT p) = 2 ∧
      ∑ p ∈ Pj, reinforceTaskBudget 2 2 1 / (μN * estT p) = 1 ∧
      (∑ p ∈ Pj, reinforceBudget 2 2 1 μN / (μN * estT p)) ≠ (2 : ℝ) * (2 - 1) - 1 := by
  intro Pj estT μN
  have hμN_def : μN = ∑ p ∈ Pj, (1 / estT p) := rfl
  have hμN : μN = 2 := by
    simp [μN, Pj, estT]
  have hμN_pos : 0 < μN := by
    rw [hμN]
    norm_num
  have hprinted : ∑ p ∈ Pj, reinforceBudget 2 2 1 μN / (μN * estT p) = 2 := by
    rw [sum_reinforceTask_unrounded_eq (by norm_num) hμN_pos hμN_def
      (fun _ _ => by simp [estT]), hμN]
    norm_num
  have hnorm : ∑ p ∈ Pj, reinforceTaskBudget 2 2 1 / (μN * estT p) = 1 := by
    rw [sum_reinforceTask_normalized_unrounded_eq (by norm_num) hμN_pos hμN_def
      (fun _ _ => by simp [estT])]
    norm_num
  refine ⟨hμN, hprinted, hnorm, ?_⟩
  rw [hprinted]
  norm_num

/-- Repaired Algorithm 2 computation-rate deficit `μ_E^j(l) - μ_R^j(l) - μ_FB^j`, subtracting
the already-compensated feedback rate `μ_FB^j`. -/
def repairedRateDeficit (μE μR μFB : ℝ) : ℝ :=
  μE - μR - μFB

lemma repairedRateDeficit_def (μE μR μFB : ℝ) :
    repairedRateDeficit μE μR μFB = μE - μR - μFB := rfl

/-- Literally printed Algorithm 2 computation-rate deficit `μ_E^j(l) + μ_FB^j - μ_R^j(l)` (lines
597 and 615). -/
def printedRateDeficit (μE μR μFB : ℝ) : ℝ :=
  μE + μFB - μR

lemma printedRateDeficit_def (μE μR μFB : ℝ) :
    printedRateDeficit μE μR μFB = μE + μFB - μR := rfl

/-- Updating `μ_FB := μ_FB + μ_N` reduces `repairedRateDeficit` by `μ_N`. -/
theorem repairedRateDeficit_update (μE μR μFB μN : ℝ) :
    repairedRateDeficit μE μR (μFB + μN) = repairedRateDeficit μE μR μFB - μN := by
  rw [repairedRateDeficit_def, repairedRateDeficit_def]
  ring

/-- When `0 ≤ μ_N ≤ repairedRateDeficit μE μR μFB`, the updated deficit remains nonnegative and
monotonically decreases toward `0`. -/
theorem repairedRateDeficit_update_bounds {μE μR μFB μN : ℝ}
    (hμN_nonneg : 0 ≤ μN) (hμN_le : μN ≤ repairedRateDeficit μE μR μFB) :
    0 ≤ repairedRateDeficit μE μR (μFB + μN) ∧
      repairedRateDeficit μE μR (μFB + μN) ≤ repairedRateDeficit μE μR μFB := by
  rw [repairedRateDeficit_update]
  exact ⟨sub_nonneg.mpr hμN_le, sub_le_self _ hμN_nonneg⟩

/-- Cumulative feedback rate `μ_FB^(t)` after `t` rounds of Algorithm 2 starting from `0`. -/
def feedbackCumRate (inc : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => feedbackCumRate inc t + inc t

@[simp]
lemma feedbackCumRate_zero (inc : ℕ → ℝ) :
    feedbackCumRate inc 0 = 0 := rfl

@[simp]
lemma feedbackCumRate_succ (inc : ℕ → ℝ) (t : ℕ) :
    feedbackCumRate inc (t + 1) = feedbackCumRate inc t + inc t := rfl

/-- Exact multi-round invariant for `repairedRateDeficit`: after `t` feedback updates, the
remaining deficit equals `(μ_E - μ_R) - ∑_{s < t} inc(s)`. -/
theorem repairedRateDeficit_cumRate_eq (μE μR : ℝ) (inc : ℕ → ℝ) (t : ℕ) :
    repairedRateDeficit μE μR (feedbackCumRate inc t) =
      (μE - μR) - ∑ s ∈ Finset.range t, inc s := by
  induction t with
  | zero => simp [repairedRateDeficit_def]
  | succ k ih =>
    rw [feedbackCumRate_succ, repairedRateDeficit_update, ih, Finset.sum_range_succ]
    ring

/-- Multi-round nonnegativity invariant: if `μ_R ≤ μ_E` and each step chooses `0 ≤ inc(t)`
bounded by the current `repairedRateDeficit`, the deficit stays nonnegative at every round `t`. -/
theorem repairedRateDeficit_cumRate_nonneg {μE μR : ℝ} {inc : ℕ → ℝ} (hinit : μR ≤ μE)
    (hstep : ∀ t, 0 ≤ inc t ∧ inc t ≤ repairedRateDeficit μE μR (feedbackCumRate inc t))
    (t : ℕ) :
    0 ≤ repairedRateDeficit μE μR (feedbackCumRate inc t) := by
  induction t with
  | zero =>
    rw [feedbackCumRate_zero, repairedRateDeficit_def]
    linarith
  | succ k ih =>
    rw [feedbackCumRate_succ]
    exact (repairedRateDeficit_update_bounds (hstep k).1 (hstep k).2).1

/-- Updating `μ_FB := μ_FB + μ_N` increases `printedRateDeficit` by `+μ_N` instead of decreasing
it. -/
theorem printedRateDeficit_update (μE μR μFB μN : ℝ) :
    printedRateDeficit μE μR (μFB + μN) = printedRateDeficit μE μR μFB + μN := by
  rw [printedRateDeficit_def, printedRateDeficit_def]
  ring

/-- Concrete witness on active straggler workers (`μ_E = 3/2`, `μ_R = 5/8`) and a backup worker
(`μ_N = 1/2 ≤ 7/8`) showing that updating `μ_FB := 0 + 1/2` decreases `repairedRateDeficit`
from `7/8` to `3/8`, whereas `printedRateDeficit` increases from `7/8` to `11/8`. -/
theorem printedRateDeficit_amplification_witness :
    let active : Finset (Fin 2) := Finset.univ
    let φ : Fin 2 → ℝ := fun _ => 1 / 2
    let estInit : Fin 2 → ℝ := fun p => if p = 0 then 1 / 4 else 1 / 2
    let estCurr : Fin 2 → ℝ := fun p => if p = 0 then 1 / 2 else 2
    let μE := expectedJobCompRate active φ estInit
    let μR := realizedJobCompRate active φ estCurr
    let μN : ℝ := 1 / 2
    μE = 3 / 2 ∧ μR = 5 / 8 ∧
      0 ≤ μN ∧ μN ≤ repairedRateDeficit μE μR 0 ∧
      repairedRateDeficit μE μR (0 + μN) = 3 / 8 ∧
      repairedRateDeficit μE μR (0 + μN) < repairedRateDeficit μE μR 0 ∧
      printedRateDeficit μE μR (0 + μN) = 11 / 8 ∧
      printedRateDeficit μE μR 0 < printedRateDeficit μE μR (0 + μN) := by
  intro active φ estInit estCurr μE μR μN
  have hμE : μE = 3 / 2 := by
    simp [μE, expectedJobCompRate_def, active, φ, estInit, Fin.sum_univ_two]
    norm_num
  have hμR : μR = 5 / 8 := by
    simp [μR, realizedJobCompRate_def, active, φ, estCurr, Fin.sum_univ_two]
    norm_num
  have hrep0 : repairedRateDeficit μE μR 0 = 7 / 8 := by
    rw [repairedRateDeficit_def, hμE, hμR]
    norm_num
  have hrep1 : repairedRateDeficit μE μR (0 + μN) = 3 / 8 := by
    rw [repairedRateDeficit_def, hμE, hμR]
    norm_num [μN]
  have hpri0 : printedRateDeficit μE μR 0 = 7 / 8 := by
    rw [printedRateDeficit_def, hμE, hμR]
    norm_num
  have hpri1 : printedRateDeficit μE μR (0 + μN) = 11 / 8 := by
    rw [printedRateDeficit_def, hμE, hμR]
    norm_num [μN]
  refine ⟨hμE, hμR, by norm_num [μN], ?_, hrep1, ?_, hpri1, ?_⟩
  · rw [hrep0]; norm_num [μN]
  · rw [hrep0, hrep1]; norm_num
  · rw [hpri0, hpri1]; norm_num

end FeedbackReinforcement

end Papers.arxiv_2103_01921
