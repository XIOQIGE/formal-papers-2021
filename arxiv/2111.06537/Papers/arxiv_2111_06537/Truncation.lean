module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Astudillo, Daniel R. Jiang, Maximilian
   Balandat, Eytan Bakshy, Peter I. Frazier, "Multi-Step Budgeted Bayesian Optimization with
   Unknown Evaluation Costs", arXiv:2111.06537 (v1), https://arxiv.org/abs/2111.06537. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_06537.MDP
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Policy Value Functions, Look-Ahead Truncation, and Random-Horizon Convergence

This module formalizes the MDP policy value function $V^\pi(\mathcal{D}_0)$, optimal value
function $V^*(\mathcal{D}_0)$, $N$-step truncated value functions $V_N^\pi(\mathcal{D}_0)$ and
$V_N(\mathcal{D}_0)$, and convergence $\lim_{N \to \infty} V_N(\mathcal{D}_0) = V^*(\mathcal{D}_0)$
under both uniform and per-realization positive cost lower bounds from Sections 3.1 and 3.3 of
Astudillo, Jiang, Balandat, Bakshy, and Frazier, *Multi-Step Budgeted Bayesian Optimization with
Unknown Evaluation Costs* (`arXiv:2111.06537v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_06537.BOInstance.policyValue` and
  `Papers.arxiv_2111_06537.BOInstance.optimalValue`: value functions $V^\pi(\mathcal{D}_0)$ and
  $V^*(\mathcal{D}_0) = \sup_{\pi \in \Pi} V^\pi(\mathcal{D}_0)$ (Equation (1)).
- `Papers.arxiv_2111_06537.BOInstance.truncatedPolicyValue` and
  `Papers.arxiv_2111_06537.BOInstance.truncatedOptimalValue`: $N$-step truncated value functions
  $V_N^\pi(\mathcal{D}_0)$ and $V_N(\mathcal{D}_0)$ (Equation (3)).
- `Papers.arxiv_2111_06537.BOInstance.optimalValue_eq_iSup_integral_tsum`: infinite-series
  telescoping representation (Equation (2)).
- `Papers.arxiv_2111_06537.BOInstance.tendsto_truncatedPolicyValue_of_pointwise` and
  `Papers.arxiv_2111_06537.BOInstance.tendsto_truncatedOptimalValue_of_pointwise`: genuine
  random-horizon truncation convergence $\lim_{N \to \infty} V_N(\mathcal{D}_0) =
  V^*(\mathcal{D}_0)$ via dominated convergence when each cost realization $c_\omega$ admits a
  realization-dependent positive lower bound $c_{\min}(\omega) > 0$.
- `Papers.arxiv_2111_06537.BOInstance.tendsto_truncatedPolicyValue` and
  `Papers.arxiv_2111_06537.BOInstance.tendsto_truncatedOptimalValue`: uniform-cost-lower-bound
  specialization.
- `Papers.arxiv_2111_06537.benchmarkBOInstance` and
  `Papers.arxiv_2111_06537.logNormalCostBOInstance`: concrete deterministic and log-normal
  unbounded-horizon non-vacuity witnesses.

## Source correspondence

- Section 3.1 (``): `BOInstance.policyValue`, `BOInstance.optimalValue`.
- Section 3.3 (``, ``):
  `BOInstance.policyValue_eq_ite_integral_tsum`, `BOInstance.optimalValue_eq_iSup_integral_tsum`,
  `BOInstance.truncatedPolicyValue`, `BOInstance.truncatedOptimalValue`,
  `BOInstance.tendsto_truncatedPolicyValue_of_pointwise`,
  `BOInstance.tendsto_truncatedOptimalValue_of_pointwise`,
  `BOInstance.tendsto_truncatedOptimalValue`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_06537

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology

/-! ### Value Functions and Truncated Value Functions -/

/-- The policy value function $V^\pi(\mathcal{D}_0) = \mathbb{E}^\pi[u(\mathcal{D}_{N_B}) -
u(\mathcal{D}_0) \mid \mathcal{D}_0]$ when $s(\mathcal{D}_0) \le B$, and $0$ otherwise. -/
noncomputable def BOInstance.policyValue {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) : ℝ :=
  if datasetCost P.initData ≤ P.budget then
    ∫ ω, (datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
      datasetUtility P.initData) ∂P.prior
  else 0

/-- Unfolding definition of `BOInstance.policyValue`. -/
theorem BOInstance.policyValue_def {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) :
    P.policyValue π =
      if datasetCost P.initData ≤ P.budget then
        ∫ ω, (datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
          datasetUtility P.initData) ∂P.prior
      else 0 := by rfl

/-- The optimal value function $V^*(\mathcal{D}_0) = \sup_{\pi \in \Pi} V^\pi(\mathcal{D}_0)$. -/
noncomputable def BOInstance.optimalValue {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) : ℝ := ⨆ π : Policy X, P.policyValue π

/-- Unfolding definition of `BOInstance.optimalValue`. -/
theorem BOInstance.optimalValue_def {X Ω : Type*} [MeasurableSpace Ω] (P : BOInstance X Ω) :
    P.optimalValue = ⨆ π : Policy X, P.policyValue π := by rfl

/-- The $N$-step truncated policy value function $V_N^\pi(\mathcal{D}_0) =
\mathbb{E}^\pi\bigl[\sum_{n=1}^N r(\mathcal{D}_{n-1}, \mathcal{D}_n)
\mathbf{1}\{s(\mathcal{D}_n) \le B\} \mid \mathcal{D}_0\bigr]$ when $s(\mathcal{D}_0) \le B$,
and $0$ otherwise (Section 3.3, Equation (3)). -/
noncomputable def BOInstance.truncatedPolicyValue {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (N : ℕ) (π : Policy X) : ℝ :=
  if datasetCost P.initData ≤ P.budget then
    ∫ ω, (∑ n ∈ Finset.range N,
      if datasetCost (P.trajectory π ω (n + 1)) ≤ P.budget then
        stepReward (P.trajectory π ω n) (P.trajectory π ω (n + 1))
      else 0) ∂P.prior
  else 0

/-- Unfolding definition of `BOInstance.truncatedPolicyValue`. -/
theorem BOInstance.truncatedPolicyValue_def {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (N : ℕ) (π : Policy X) :
    P.truncatedPolicyValue N π =
      if datasetCost P.initData ≤ P.budget then
        ∫ ω, (∑ n ∈ Finset.range N,
          if datasetCost (P.trajectory π ω (n + 1)) ≤ P.budget then
            stepReward (P.trajectory π ω n) (P.trajectory π ω (n + 1))
          else 0) ∂P.prior
      else 0 := by rfl

/-- The $N$-step truncated optimal value function
$V_N(\mathcal{D}_0) = \sup_{\pi \in \Pi} V_N^\pi(\mathcal{D}_0)$. -/
noncomputable def BOInstance.truncatedOptimalValue {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (N : ℕ) : ℝ := ⨆ π : Policy X, P.truncatedPolicyValue N π

/-- Unfolding definition of `BOInstance.truncatedOptimalValue`. -/
theorem BOInstance.truncatedOptimalValue_def {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (N : ℕ) :
    P.truncatedOptimalValue N = ⨆ π : Policy X, P.truncatedPolicyValue N π := by rfl

/-- When $s(\mathcal{D}_0) > B$, `P.policyValue π = 0` for every policy $\pi$. -/
theorem BOInstance.policyValue_of_budget_lt {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hB : P.budget < datasetCost P.initData) (π : Policy X) :
    P.policyValue π = 0 := by
  unfold BOInstance.policyValue
  have hnot : ¬(datasetCost P.initData ≤ P.budget) := not_le_of_gt hB
  simp [hnot]

/-- When $s(\mathcal{D}_0) > B$, the optimal value function vanishes. -/
theorem BOInstance.optimalValue_of_budget_lt {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hB : P.budget < datasetCost P.initData) : P.optimalValue = 0 := by
  unfold BOInstance.optimalValue; simp [P.policyValue_of_budget_lt hB]

/-- When $s(\mathcal{D}_0) > B$, `P.truncatedPolicyValue N π = 0` for every $N$ and $\pi$. -/
theorem BOInstance.truncatedPolicyValue_of_budget_lt {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hB : P.budget < datasetCost P.initData) (N : ℕ) (π : Policy X) :
    P.truncatedPolicyValue N π = 0 := by
  unfold BOInstance.truncatedPolicyValue
  have hnot : ¬(datasetCost P.initData ≤ P.budget) := not_le_of_gt hB
  simp [hnot]

/-- When $s(\mathcal{D}_0) > B$, the $N$-step truncated optimal value function vanishes. -/
theorem BOInstance.truncatedOptimalValue_of_budget_lt {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hB : P.budget < datasetCost P.initData) (N : ℕ) :
    P.truncatedOptimalValue N = 0 := by
  unfold BOInstance.truncatedOptimalValue; simp [P.truncatedPolicyValue_of_budget_lt hB N]

/-- At look-ahead horizon $N = 0$, the truncated policy value function vanishes. -/
@[simp, grind =] theorem BOInstance.truncatedPolicyValue_zero {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) : P.truncatedPolicyValue 0 π = 0 := by
  simp [BOInstance.truncatedPolicyValue]

/-- At look-ahead horizon $N = 0$, the truncated optimal value function vanishes. -/
@[simp, grind =] theorem BOInstance.truncatedOptimalValue_zero {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) : P.truncatedOptimalValue 0 = 0 := by
  simp [BOInstance.truncatedOptimalValue]

/-- Infinite-series telescoping representation of the policy value function. -/
theorem BOInstance.policyValue_eq_ite_integral_tsum {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) :
    P.policyValue π =
      if datasetCost P.initData ≤ P.budget then
        ∫ ω, (∑' n : ℕ,
          if n + 1 ≤ P.trajStoppingTime π ω then
            stepReward (P.trajectory π ω n) (P.trajectory π ω (n + 1))
          else 0) ∂P.prior
      else 0 := by
  unfold BOInstance.policyValue
  split_ifs with hB
  · refine integral_congr_ae (ae_of_all _ (fun ω ↦ ?_))
    dsimp only; rw [BOInstance.trajStoppingTime_def, ← P.trajectory_zero π ω]
    exact (tsum_ite_stepReward P.budget (P.trajectory π ω)).symm
  · rfl

/-- Infinite-series telescoping decomposition of the optimal value function:
$V^*(\mathcal{D}_0) = \sup_{\pi \in \Pi} \mathbb{E}^\pi\bigl[\sum_{n=1}^{\infty}
r(\mathcal{D}_{n-1}, \mathcal{D}_n) \mathbf{1}\{n \le N_B\} \mid \mathcal{D}_0\bigr]$. -/
theorem BOInstance.optimalValue_eq_iSup_integral_tsum {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hB : datasetCost P.initData ≤ P.budget) :
    P.optimalValue =
      ⨆ π : Policy X,
        ∫ ω, (∑' n : ℕ,
          if n + 1 ≤ P.trajStoppingTime π ω then
            stepReward (P.trajectory π ω n) (P.trajectory π ω (n + 1))
          else 0) ∂P.prior := by
  unfold BOInstance.optimalValue
  refine iSup_congr (fun π ↦ ?_)
  rw [P.policyValue_eq_ite_integral_tsum π, ite_eq_left_iff.mpr (fun h ↦ (h hB).elim)]

/-- If $\mathcal{D}_0$ is nonempty, $V^\pi(\mathcal{D}_0) \ge 0$ for every policy $\pi$. -/
theorem BOInstance.policyValue_nonneg {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) (π : Policy X) : 0 ≤ P.policyValue π := by
  unfold BOInstance.policyValue
  split_ifs with hB
  · exact integral_nonneg (fun ω ↦ sub_nonneg.mpr (P.initData_utility_le_trajectory hinit π ω _))
  · exact le_rfl

/-- If $\mathcal{D}_0$ is nonempty, $V_N^\pi(\mathcal{D}_0) \ge 0$ for every $N$ and $\pi$. -/
theorem BOInstance.truncatedPolicyValue_nonneg {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) (N : ℕ) (π : Policy X) :
    0 ≤ P.truncatedPolicyValue N π := by
  unfold BOInstance.truncatedPolicyValue
  split_ifs with hB
  · refine integral_nonneg fun ω ↦ Finset.sum_nonneg fun n _ ↦ ?_
    split_ifs
    · rw [stepReward_def]
      exact sub_nonneg.mpr (P.datasetUtility_trajectory_mono hinit π ω (Nat.le_succ n))
    · exact le_rfl
  · exact le_rfl

/-- Every policy value is bounded above by $V^*(\mathcal{D}_0)$ when policy values are bounded. -/
theorem BOInstance.le_optimalValue {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hbdd : BddAbove (Set.range P.policyValue)) (π : Policy X) :
    P.policyValue π ≤ P.optimalValue := le_ciSup hbdd π

/-- Every $N$-step truncated policy value is bounded above by $V_N(\mathcal{D}_0)$ when bounded. -/
theorem BOInstance.le_truncatedOptimalValue {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {N : ℕ}
    (hbdd : BddAbove (Set.range (P.truncatedPolicyValue N))) (π : Policy X) :
    P.truncatedPolicyValue N π ≤ P.truncatedOptimalValue N := le_ciSup hbdd π

/-! ### Per-Realization Cost Lower Bounds and Random-Horizon Convergence (Section 3.3) -/

/-- Under a per-realization positive lower bound $c_{\min}(\omega) > 0$ on evaluation costs,
$N_B(\pi, \omega) \le \lfloor (B - s(\mathcal{D}_0)) / c_{\min}(\omega) \rfloor$ for each
$\omega \in \Omega$ and policy $\pi$. -/
theorem BOInstance.trajStoppingTime_le_floor_of_pointwise {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) (π : Policy X) (ω : Ω) :
    P.trajStoppingTime π ω ≤ Nat.floor ((P.budget - datasetCost P.initData) / c_min ω) := by
  rw [BOInstance.trajStoppingTime_def]
  have h := stoppingTime_le_floor_of_step_cost_ge
    (B := P.budget) (D := P.trajectory π ω)
    (obs := fun k ↦ P.obsAt ω (π k (P.trajectory π ω k))) (hc ω)
    (fun k ↦ P.trajectory_succ π ω k)
    (fun k ↦ by rw [BOInstance.obsAt_cost]; exact hmin ω _)
  rw [BOInstance.trajectory_zero] at h; exact h

/-- Under a per-realization positive lower bound $c_{\min}(\omega) > 0$ and $s(\mathcal{D}_0) \le
B$, $k \le N_B(\pi, \omega) \leftrightarrow s(\mathcal{D}_k) \le B$. -/
theorem BOInstance.le_trajStoppingTime_iff_datasetCost_le_of_pointwise {X Ω : Type*}
    [MeasurableSpace Ω] {P : BOInstance X Ω} {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) (hB : datasetCost P.initData ≤ P.budget)
    (π : Policy X) (ω : Ω) (k : ℕ) :
    k ≤ P.trajStoppingTime π ω ↔ datasetCost (P.trajectory π ω k) ≤ P.budget := by
  rw [BOInstance.trajStoppingTime_def]
  refine le_stoppingTime_iff_datasetCost_le
    (by rw [BOInstance.trajectory_zero]; exact hB) ?_ (P.datasetCost_trajectory_mono π ω) k
  exact bddAbove_budgetFeasibleSteps_of_step_cost_ge
    (obs := fun n ↦ P.obsAt ω (π n (P.trajectory π ω n))) (hc ω)
    (fun n ↦ P.trajectory_succ π ω n)
    (fun n ↦ by rw [BOInstance.obsAt_cost]; exact hmin ω _)

/-- Under a per-realization positive lower bound $c_{\min}(\omega) > 0$ on evaluation costs, the
$N$-step truncated policy value function telescopes to the expected utility gain at the stopped
horizon $\min(N, N_B)$. -/
theorem BOInstance.truncatedPolicyValue_eq_ite_integral_min {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) (N : ℕ) (π : Policy X) :
    P.truncatedPolicyValue N π =
      if datasetCost P.initData ≤ P.budget then
        ∫ ω, (datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
          datasetUtility P.initData) ∂P.prior
      else 0 := by
  unfold BOInstance.truncatedPolicyValue
  split_ifs with hB
  · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hsum : (∑ n ∈ Finset.range N,
        if datasetCost (P.trajectory π ω (n + 1)) ≤ P.budget then
          stepReward (P.trajectory π ω n) (P.trajectory π ω (n + 1))
        else 0) =
      ∑ n ∈ Finset.range N,
        if n + 1 ≤ P.trajStoppingTime π ω then
          stepReward (P.trajectory π ω n) (P.trajectory π ω (n + 1))
        else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [P.le_trajStoppingTime_iff_datasetCost_le_of_pointwise hc hmin hB π ω (n + 1)]
    rw [hsum, BOInstance.trajStoppingTime_def, ← P.trajectory_zero π ω]
    exact sum_range_ite_stepReward P.budget (P.trajectory π ω) N
  · rfl

/-- Under a per-realization positive cost lower bound $c_{\min}(\omega) > 0$, the $N$-step
truncated policy value is bounded above by the full policy value $V^\pi(\mathcal{D}_0)$. -/
theorem BOInstance.truncatedPolicyValue_le_policyValue {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) (N : ℕ) (π : Policy X)
    (hmeas : AEStronglyMeasurable
      (fun ω ↦ datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
        datasetUtility P.initData) P.prior)
    (hint : Integrable
      (fun ω ↦ datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
        datasetUtility P.initData) P.prior) :
    P.truncatedPolicyValue N π ≤ P.policyValue π := by
  rw [P.truncatedPolicyValue_eq_ite_integral_min hc hmin, P.policyValue_def]
  split_ifs with hB
  · have hle : ∀ ω,
        datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
          datasetUtility P.initData ≤
        datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
          datasetUtility P.initData := fun ω ↦
      sub_le_sub_right (P.datasetUtility_trajectory_mono hinit π ω (Nat.min_le_right _ _)) _
    have hintN : Integrable
        (fun ω ↦ datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
          datasetUtility P.initData) P.prior := by
      refine hint.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (P.initData_utility_le_trajectory hinit π ω _))]
      exact hle ω
    exact integral_mono hintN hint hle
  · exact le_rfl

/-- Monotonicity of $N \mapsto V_N^\pi(\mathcal{D}_0)$ for a nonempty initial dataset, pointwise
positive cost lower bound $c_{\min}(\omega) > 0$, and integrable terminal utility gain. -/
theorem BOInstance.truncatedPolicyValue_mono {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) (π : Policy X)
    (hmeas : ∀ N, AEStronglyMeasurable
      (fun ω ↦ datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
        datasetUtility P.initData) P.prior)
    (hint : Integrable
      (fun ω ↦ datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
        datasetUtility P.initData) P.prior) :
    Monotone (fun N ↦ P.truncatedPolicyValue N π) := by
  intro N M hNM
  dsimp only
  rw [P.truncatedPolicyValue_eq_ite_integral_min hc hmin,
    P.truncatedPolicyValue_eq_ite_integral_min hc hmin]
  split_ifs with hB
  · have hintK : ∀ K, Integrable
        (fun ω ↦ datasetUtility (P.trajectory π ω (min K (P.trajStoppingTime π ω))) -
          datasetUtility P.initData) P.prior := fun K ↦ by
      refine hint.mono' (hmeas K) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (P.initData_utility_le_trajectory hinit π ω _))]
      exact sub_le_sub_right (P.datasetUtility_trajectory_mono hinit π ω (Nat.min_le_right _ _)) _
    refine integral_mono (hintK N) (hintK M) fun ω ↦ ?_
    exact sub_le_sub_right
      (P.datasetUtility_trajectory_mono hinit π ω (min_le_min_right _ hNM)) _
  · exact le_rfl

/-- **Random-Horizon Truncation Convergence for a Fixed Policy** (Section 3.3): when each cost
realization $c_\omega$ admits a positive lower bound $c_{\min}(\omega) > 0$ over $\mathbb{X}$ (as
in continuous log-normal GP costs on compact domains), $V_N^\pi(\mathcal{D}_0) \to
V^\pi(\mathcal{D}_0)$ as $N \to \infty$ via dominated convergence. -/
theorem BOInstance.tendsto_truncatedPolicyValue_of_pointwise {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) (π : Policy X)
    (hmeas : ∀ N, AEStronglyMeasurable
      (fun ω ↦ datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
        datasetUtility P.initData) P.prior)
    (hint : Integrable
      (fun ω ↦ datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
        datasetUtility P.initData) P.prior) :
    Tendsto (fun N ↦ P.truncatedPolicyValue N π) atTop (nhds (P.policyValue π)) := by
  simp_rw [P.truncatedPolicyValue_eq_ite_integral_min hc hmin]
  rw [P.policyValue_def]
  split_ifs with hB
  · refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
        datasetUtility P.initData) hmeas hint ?_ ?_
    · intro N
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (P.initData_utility_le_trajectory hinit π ω _))]
      exact sub_le_sub_right (P.datasetUtility_trajectory_mono hinit π ω (Nat.min_le_right _ _)) _
    · refine ae_of_all _ fun ω ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      exact ⟨P.trajStoppingTime π ω, fun N hN ↦ by rw [Nat.min_eq_right hN]⟩
  · exact tendsto_const_nhds

/-- Helper lemma: if a family of real sequences $f(N, i)$ is bounded above by $g(i)$, converges
pointwise $f(N, i) \to g(i)$ as $N \to \infty$, and $\sup_i g(i)$ is finite, then
$\sup_i f(N, i) \to \sup_i g(i)$ as $N \to \infty$. -/
private lemma tendsto_ciSup_of_le_of_tendsto {ι : Type*} [Nonempty ι]
    {f : ℕ → ι → ℝ} {g : ι → ℝ} (hbdd : BddAbove (Set.range g))
    (hle : ∀ N i, f N i ≤ g i) (hlim : ∀ i, Tendsto (fun N ↦ f N i) atTop (nhds (g i))) :
    Tendsto (fun N ↦ ⨆ i : ι, f N i) atTop (nhds (⨆ i : ι, g i)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (show (⨆ i : ι, g i) - ε / 2 < ⨆ i : ι, g i by linarith)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hlim i₀)) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hbddN : BddAbove (Set.range (f N)) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨i, rfl⟩; exact (hle N i).trans (hM ⟨i, rfl⟩)⟩
  have hupper : (⨆ i : ι, f N i) ≤ ⨆ i : ι, g i :=
    ciSup_le fun i ↦ (hle N i).trans (le_ciSup hbdd i)
  have hdist := hN₀ N hN
  rw [Real.dist_eq, abs_lt] at hdist
  have hlower : (⨆ i : ι, g i) - ε < ⨆ i : ι, f N i := by
    have h1 : f N i₀ ≤ ⨆ i : ι, f N i := le_ciSup hbddN i₀
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Random-Horizon Truncation Convergence for Optimal Value** (Section 3.3): when each cost
realization $c_\omega$ admits a positive lower bound $c_{\min}(\omega) > 0$ over $\mathbb{X}$ and
the optimal value $V^*(\mathcal{D}_0)$ is finite,
$\lim_{N \to \infty} V_N(\mathcal{D}_0) = V^*(\mathcal{D}_0)$. -/
theorem BOInstance.tendsto_truncatedOptimalValue_of_pointwise {X Ω : Type*} [MeasurableSpace Ω]
    [Nonempty X] {P : BOInstance X Ω} (hinit : P.initData ≠ []) {c_min : Ω → ℝ}
    (hc : ∀ ω, 0 < c_min ω) (hmin : ∀ ω x, c_min ω ≤ P.cost ω x)
    (hbdd : BddAbove (Set.range P.policyValue))
    (hmeas : ∀ (π : Policy X) (N : ℕ), AEStronglyMeasurable
      (fun ω ↦ datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
        datasetUtility P.initData) P.prior)
    (hint : ∀ π : Policy X, Integrable
      (fun ω ↦ datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
        datasetUtility P.initData) P.prior) :
    Tendsto P.truncatedOptimalValue atTop (nhds P.optimalValue) :=
  tendsto_ciSup_of_le_of_tendsto hbdd
    (fun N π ↦ P.truncatedPolicyValue_le_policyValue hinit hc hmin N π (hmeas π N) (hint π))
    (fun π ↦ P.tendsto_truncatedPolicyValue_of_pointwise hinit hc hmin π (hmeas π) (hint π))

/-! ### Uniform Cost Lower Bound Specialization -/

/-- Under a uniform positive lower bound $c_{\min} > 0$ on evaluation costs, $N_B(\pi, \omega) \le
\lfloor (B - s(\mathcal{D}_0)) / c_{\min} \rfloor$ for all $\pi$ and $\omega$. -/
theorem BOInstance.trajStoppingTime_le_floor {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : ℝ} (hc : 0 < c_min)
    (hmin : ∀ ω x, c_min ≤ P.cost ω x) (π : Policy X) (ω : Ω) :
    P.trajStoppingTime π ω ≤ Nat.floor ((P.budget - datasetCost P.initData) / c_min) :=
  P.trajStoppingTime_le_floor_of_pointwise (c_min := fun _ ↦ c_min) (fun _ ↦ hc) hmin π ω

/-- Under a uniform positive lower bound $c_{\min} > 0$ on evaluation costs and $s(\mathcal{D}_0)
\le B$, $k \le N_B(\pi, \omega) \leftrightarrow s(\mathcal{D}_k) \le B$. -/
theorem BOInstance.le_trajStoppingTime_iff_datasetCost_le {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : ℝ} (hc : 0 < c_min)
    (hmin : ∀ ω x, c_min ≤ P.cost ω x) (hB : datasetCost P.initData ≤ P.budget)
    (π : Policy X) (ω : Ω) (k : ℕ) :
    k ≤ P.trajStoppingTime π ω ↔ datasetCost (P.trajectory π ω k) ≤ P.budget :=
  P.le_trajStoppingTime_iff_datasetCost_le_of_pointwise (c_min := fun _ ↦ c_min)
    (fun _ ↦ hc) hmin hB π ω k

/-- Under a uniform lower bound $c_{\min} > 0$ on costs, for all $N \ge \lfloor (B -
s(\mathcal{D}_0)) / c_{\min} \rfloor$, $V_N^\pi(\mathcal{D}_0) = V^\pi(\mathcal{D}_0)$. -/
theorem BOInstance.truncatedPolicyValue_eq_policyValue_of_ge_floor {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : ℝ} (hc : 0 < c_min) (hmin : ∀ ω x, c_min ≤ P.cost ω x) {N : ℕ}
    (hN : Nat.floor ((P.budget - datasetCost P.initData) / c_min) ≤ N) (π : Policy X) :
    P.truncatedPolicyValue N π = P.policyValue π := by
  rw [P.truncatedPolicyValue_eq_ite_integral_min (c_min := fun _ ↦ c_min) (fun _ ↦ hc) hmin,
    P.policyValue_def]
  split_ifs with hB
  · refine integral_congr_ae (ae_of_all _ (fun ω ↦ ?_))
    dsimp only; rw [Nat.min_eq_right (le_trans (P.trajStoppingTime_le_floor hc hmin π ω) hN)]
  · rfl

/-- Under a uniform lower bound $c_{\min} > 0$ on costs, for all $N \ge \lfloor (B -
s(\mathcal{D}_0)) / c_{\min} \rfloor$, $V_N(\mathcal{D}_0) = V^*(\mathcal{D}_0)$. -/
theorem BOInstance.truncatedOptimalValue_eq_optimalValue_of_ge_floor
    {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : ℝ} (hc : 0 < c_min) (hmin : ∀ ω x, c_min ≤ P.cost ω x) {N : ℕ}
    (hN : Nat.floor ((P.budget - datasetCost P.initData) / c_min) ≤ N) :
    P.truncatedOptimalValue N = P.optimalValue := by
  unfold BOInstance.truncatedOptimalValue BOInstance.optimalValue
  exact iSup_congr (fun π ↦ P.truncatedPolicyValue_eq_policyValue_of_ge_floor hc hmin hN π)

/-- Under a uniform positive lower bound $c_{\min} > 0$ on evaluation costs,
$\lim_{N \to \infty} V_N^\pi(\mathcal{D}_0) = V^\pi(\mathcal{D}_0)$. -/
theorem BOInstance.tendsto_truncatedPolicyValue {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : ℝ} (hc : 0 < c_min)
    (hmin : ∀ ω x, c_min ≤ P.cost ω x) (π : Policy X) :
    Tendsto (fun N ↦ P.truncatedPolicyValue N π) atTop (nhds (P.policyValue π)) := by
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  exact ⟨Nat.floor ((P.budget - datasetCost P.initData) / c_min),
    fun N hN ↦ (P.truncatedPolicyValue_eq_policyValue_of_ge_floor hc hmin hN π).symm⟩

/-- Under a uniform positive lower bound $c_{\min} > 0$ on evaluation costs,
$\lim_{N \to \infty} V_N(\mathcal{D}_0) = V^*(\mathcal{D}_0)$. -/
theorem BOInstance.tendsto_truncatedOptimalValue {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} {c_min : ℝ} (hc : 0 < c_min) (hmin : ∀ ω x, c_min ≤ P.cost ω x) :
    Tendsto P.truncatedOptimalValue atTop (nhds P.optimalValue) := by
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  exact ⟨Nat.floor ((P.budget - datasetCost P.initData) / c_min),
    fun N hN ↦ (P.truncatedOptimalValue_eq_optimalValue_of_ge_floor hc hmin hN).symm⟩

/-! ### Concrete Non-Vacuity Witnesses (Deterministic and Log-Normal Unbounded Horizon) -/

/-- Initial observation at point `0 : Fin 2` with objective value `1` and evaluation cost `1`. -/
def benchmarkInitObs : Observation (Fin 2) where
  point := 0
  objective := 1
  cost := 1
  cost_pos := by norm_num

/-- Concrete two-point Bayesian optimization instance on `Fin 2` with initial dataset
$\mathcal{D}_0 = [(0, 1, 1)]$, budget $B = 2$, $f(0) = 1$, $f(1) = 4$, and unit costs. -/
noncomputable def benchmarkBOInstance : BOInstance (Fin 2) Unit where
  prior := Measure.dirac ()
  obj := fun _ x ↦ if x = 0 then 1 else 4
  cost := fun _ _ ↦ 1
  cost_pos := fun _ _ ↦ by norm_num
  budget := 2
  initData := [benchmarkInitObs]

/-- Policy on `Fin 2` that always queries point `1`. -/
def queryOnePolicy : Policy (Fin 2) := fun _ _ ↦ 1

/-- The cumulative cost at step $n$ for `benchmarkBOInstance` under any policy $\pi$ is $n + 1$. -/
theorem benchmarkBOInstance_datasetCost_trajectory (π : Policy (Fin 2)) (n : ℕ) :
    datasetCost (benchmarkBOInstance.trajectory π () n) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [benchmarkBOInstance, benchmarkInitObs]
  | succ n ih =>
    rw [BOInstance.trajectory_succ, datasetCost_append, ih, datasetCost_singleton,
      BOInstance.obsAt_cost]
    dsimp [benchmarkBOInstance]; push_cast; ring

/-- For `benchmarkBOInstance`, the stopping time under any policy $\pi$ is $N_B = 1$. -/
theorem benchmarkBOInstance_trajStoppingTime (π : Policy (Fin 2)) :
    benchmarkBOInstance.trajStoppingTime π () = 1 := by
  have hle : benchmarkBOInstance.trajStoppingTime π () ≤ 1 := by
    have hfloor := benchmarkBOInstance.trajStoppingTime_le_floor
      (c_min := 1) (by norm_num) (fun _ _ ↦ le_rfl) π ()
    have hval :
        (benchmarkBOInstance.budget - datasetCost benchmarkBOInstance.initData) / 1 = 1 := by
      simp [benchmarkBOInstance, benchmarkInitObs]; norm_num
    rw [hval, Nat.floor_one] at hfloor; exact hfloor
  have hge : 1 ≤ benchmarkBOInstance.trajStoppingTime π () := by
    rw [benchmarkBOInstance.le_trajStoppingTime_iff_datasetCost_le
      (c_min := 1) (by norm_num) (fun _ _ ↦ le_rfl)]
    · rw [benchmarkBOInstance_datasetCost_trajectory]; simp [benchmarkBOInstance]; norm_num
    · simp [benchmarkBOInstance, benchmarkInitObs]
  omega

/-- On `benchmarkBOInstance`, every policy $\pi$ achieves value at most `3`. -/
theorem benchmarkBOInstance_policyValue_le (π : Policy (Fin 2)) :
    benchmarkBOInstance.policyValue π ≤ 3 := by
  rw [BOInstance.policyValue_def]
  have hB : datasetCost benchmarkBOInstance.initData ≤ benchmarkBOInstance.budget := by
    simp [benchmarkBOInstance, benchmarkInitObs]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hB).elim)]
  change ∫ ω : Unit,
      (datasetUtility (benchmarkBOInstance.trajectory π ω
        (benchmarkBOInstance.trajStoppingTime π ω)) -
        datasetUtility benchmarkBOInstance.initData) ∂(Measure.dirac ()) ≤ 3
  rw [integral_dirac, benchmarkBOInstance_trajStoppingTime, BOInstance.trajectory_succ,
    BOInstance.trajectory_zero]
  have hinit_ne : benchmarkBOInstance.initData ≠ [] := by simp [benchmarkBOInstance]
  rw [datasetUtility_append_singleton_of_ne_nil hinit_ne]
  have hinit_u : datasetUtility benchmarkBOInstance.initData = 1 := by
    simp [benchmarkBOInstance, benchmarkInitObs]
  rw [hinit_u, BOInstance.obsAt_objective]
  change max 1 (if π 0 benchmarkBOInstance.initData = 0 then (1 : ℝ) else 4) - 1 ≤ 3
  split_ifs <;> norm_num

/-- On `benchmarkBOInstance`, `queryOnePolicy` achieves value `3`, and $V_1(\mathcal{D}_0) =
V^*(\mathcal{D}_0) = 3$. -/
theorem benchmarkBOInstance_values :
    benchmarkBOInstance.policyValue queryOnePolicy = 3 ∧
      benchmarkBOInstance.truncatedOptimalValue 1 = 3 ∧
      benchmarkBOInstance.optimalValue = 3 := by
  have hpol : benchmarkBOInstance.policyValue queryOnePolicy = 3 := by
    rw [BOInstance.policyValue_def]
    have hB : datasetCost benchmarkBOInstance.initData ≤ benchmarkBOInstance.budget := by
      simp [benchmarkBOInstance, benchmarkInitObs]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hB).elim)]
    change ∫ ω : Unit,
        (datasetUtility (benchmarkBOInstance.trajectory queryOnePolicy ω
          (benchmarkBOInstance.trajStoppingTime queryOnePolicy ω)) -
          datasetUtility benchmarkBOInstance.initData) ∂(Measure.dirac ()) = 3
    rw [integral_dirac, benchmarkBOInstance_trajStoppingTime, BOInstance.trajectory_succ,
      BOInstance.trajectory_zero]
    have hinit_ne : benchmarkBOInstance.initData ≠ [] := by simp [benchmarkBOInstance]
    rw [datasetUtility_append_singleton_of_ne_nil hinit_ne]
    have hinit_u : datasetUtility benchmarkBOInstance.initData = 1 := by
      simp [benchmarkBOInstance, benchmarkInitObs]
    rw [hinit_u, BOInstance.obsAt_objective]
    change max 1 (if queryOnePolicy 0 benchmarkBOInstance.initData = 0 then (1 : ℝ) else 4) - 1 = 3
    simp [queryOnePolicy]; norm_num
  have hopt : benchmarkBOInstance.optimalValue = 3 := by
    refine le_antisymm (ciSup_le benchmarkBOInstance_policyValue_le) ?_
    rw [← hpol]
    exact benchmarkBOInstance.le_optimalValue
      ⟨3, by rintro _ ⟨π, rfl⟩; exact benchmarkBOInstance_policyValue_le π⟩ queryOnePolicy
  have htrunc : benchmarkBOInstance.truncatedOptimalValue 1 = 3 := by
    rw [benchmarkBOInstance.truncatedOptimalValue_eq_optimalValue_of_ge_floor
      (c_min := 1) (by norm_num) (fun _ _ ↦ le_rfl)]
    · exact hopt
    · simp [benchmarkBOInstance, benchmarkInitObs]
  exact ⟨hpol, htrunc, hopt⟩

/-- Log-normal random-cost Bayesian optimization instance with $\ln c \sim \mathcal{N}(0, 1)$,
budget $B = 2$, and initial observation $((), 0, 1)$. Every realization has a positive cost lower
bound $c_{\min}(\omega) = e^\omega > 0$, yet no uniform deterministic positive lower bound exists
and the stopping time $N_B(\pi, \omega)$ is unbounded over $\omega \in \mathbb{R}$. -/
noncomputable def logNormalCostBOInstance : BOInstance Unit ℝ where
  prior := gaussianReal 0 1
  obj := fun _ _ ↦ 1
  cost := fun ω _ ↦ Real.exp ω
  cost_pos := fun ω _ ↦ Real.exp_pos ω
  budget := 2
  initData := [⟨(), 0, 1, by norm_num⟩]

/-- `logNormalCostBOInstance` admits no uniform positive deterministic lower bound on costs. -/
theorem logNormalCostBOInstance_no_uniform_cost_lower_bound :
    ¬ ∃ c_min : ℝ, 0 < c_min ∧ ∀ ω x, c_min ≤ logNormalCostBOInstance.cost ω x := by
  rintro ⟨c_min, hc, hmin⟩
  have h := hmin (Real.log (c_min / 2)) ()
  dsimp [logNormalCostBOInstance] at h
  rw [Real.exp_log (half_pos hc)] at h
  linarith

/-- For `logNormalCostBOInstance`, cumulative cost along any trajectory at step $k$ is
$1 + k e^\omega$. -/
theorem logNormalCostBOInstance_datasetCost_trajectory (π : Policy Unit) (ω : ℝ) (k : ℕ) :
    datasetCost (logNormalCostBOInstance.trajectory π ω k) = 1 + (k : ℝ) * Real.exp ω := by
  induction k with
  | zero =>
    rw [BOInstance.trajectory_zero]
    change datasetCost [⟨(), 0, 1, _⟩] = 1 + (0 : ℕ) * Real.exp ω
    rw [datasetCost_singleton]; norm_num
  | succ k ih =>
    rw [BOInstance.trajectory_succ, datasetCost_append, ih, datasetCost_singleton,
      BOInstance.obsAt_cost]
    change 1 + (k : ℝ) * Real.exp ω + Real.exp ω = 1 + ((k + 1 : ℕ) : ℝ) * Real.exp ω
    push_cast; ring

/-- For `logNormalCostBOInstance`, the stopping time $N_B(\pi, \omega)$ is unbounded over
$\omega \in \mathbb{R}$. -/
theorem logNormalCostBOInstance_trajStoppingTime_unbounded (π : Policy Unit) (M : ℕ) :
    ∃ ω : ℝ, M ≤ logNormalCostBOInstance.trajStoppingTime π ω := by
  let ω : ℝ := -Real.log ((M : ℝ) + 1)
  refine ⟨ω, ?_⟩
  rw [logNormalCostBOInstance.le_trajStoppingTime_iff_datasetCost_le_of_pointwise
    (c_min := fun t ↦ Real.exp t) Real.exp_pos (fun _ _ ↦ le_rfl)]
  · rw [logNormalCostBOInstance_datasetCost_trajectory]
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hexp : Real.exp ω = ((M : ℝ) + 1)⁻¹ := by
      dsimp [ω]; rw [Real.exp_neg, Real.exp_log hMpos]
    dsimp [logNormalCostBOInstance]
    rw [hexp]
    have hmul : (M : ℝ) * ((M : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hMpos]; linarith
    linarith
  · change datasetCost [⟨(), 0, 1, _⟩] ≤ 2
    rw [datasetCost_singleton]; norm_num

/-- Non-vacuity of `BOInstance.tendsto_truncatedOptimalValue_of_pointwise` on the log-normal
random-cost instance `logNormalCostBOInstance`: even though no uniform deterministic cost lower
bound exists, $V_N(\mathcal{D}_0) \to V^*(\mathcal{D}_0) = \frac{1}{2}$ as $N \to \infty$. -/
theorem logNormalCostBOInstance_tendsto_truncatedOptimalValue :
    Tendsto logNormalCostBOInstance.truncatedOptimalValue atTop
      (nhds logNormalCostBOInstance.optimalValue) ∧
    logNormalCostBOInstance.optimalValue = 1 / 2 := by
  have hinit : logNormalCostBOInstance.initData ≠ [] := by simp [logNormalCostBOInstance]
  have hB : datasetCost logNormalCostBOInstance.initData ≤ logNormalCostBOInstance.budget := by
    change datasetCost [⟨(), 0, 1, _⟩] ≤ 2
    rw [datasetCost_singleton]; norm_num
  have hutil_k : ∀ (π : Policy Unit) (ω : ℝ) (k : ℕ),
      datasetUtility (logNormalCostBOInstance.trajectory π ω k) -
        datasetUtility logNormalCostBOInstance.initData = if k = 0 then 0 else 1 := by
    intro π ω k
    cases k with
    | zero => simp
    | succ k =>
      have hne : logNormalCostBOInstance.trajectory π ω k ≠ [] :=
        logNormalCostBOInstance.trajectory_ne_nil hinit π ω k
      have hle1 : datasetUtility (logNormalCostBOInstance.trajectory π ω (k + 1)) ≤ 1 := by
        rw [datasetUtility_le_iff (logNormalCostBOInstance.trajectory_ne_nil hinit π ω (k + 1))]
        clear hne
        induction k with
        | zero =>
          intro o ho
          rw [BOInstance.trajectory_succ, BOInstance.trajectory_zero,
            List.mem_append, List.mem_singleton] at ho
          rcases ho with h0 | rfl
          · simp only [logNormalCostBOInstance, List.mem_singleton] at h0
            rw [h0]; norm_num
          · rw [BOInstance.obsAt_objective]; norm_num [logNormalCostBOInstance]
        | succ m ih =>
          intro o ho
          rw [BOInstance.trajectory_succ, List.mem_append, List.mem_singleton] at ho
          rcases ho with hm | rfl
          · exact ih o hm
          · rw [BOInstance.obsAt_objective]; norm_num [logNormalCostBOInstance]
      have hge1 : 1 ≤ datasetUtility (logNormalCostBOInstance.trajectory π ω (k + 1)) := by
        rw [BOInstance.trajectory_succ, datasetUtility_append_singleton_of_ne_nil hne,
          BOInstance.obsAt_objective]
        exact le_max_right _ _
      have hu0 : datasetUtility logNormalCostBOInstance.initData = 0 := by
        simp [logNormalCostBOInstance]
      rw [le_antisymm hle1 hge1, hu0]; simp
  have hstop_pos : ∀ (π : Policy Unit) (ω : ℝ),
      1 ≤ logNormalCostBOInstance.trajStoppingTime π ω ↔ ω ≤ 0 := by
    intro π ω
    rw [logNormalCostBOInstance.le_trajStoppingTime_iff_datasetCost_le_of_pointwise
      (c_min := fun t ↦ Real.exp t) Real.exp_pos (fun _ _ ↦ le_rfl) hB,
      logNormalCostBOInstance_datasetCost_trajectory]
    dsimp [logNormalCostBOInstance]
    push_cast
    constructor <;> intro h
    · exact Real.exp_le_one_iff.mp (by linarith)
    · linarith [Real.exp_le_one_iff.mpr h]
  have hterm_eq : ∀ π : Policy Unit,
      (fun ω ↦ datasetUtility (logNormalCostBOInstance.trajectory π ω
          (logNormalCostBOInstance.trajStoppingTime π ω)) -
        datasetUtility logNormalCostBOInstance.initData) =
      (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
    intro π; ext ω
    rw [hutil_k]
    by_cases hω : ω ≤ 0
    · have h1 : 1 ≤ logNormalCostBOInstance.trajStoppingTime π ω := (hstop_pos π ω).mpr hω
      have hne0 : logNormalCostBOInstance.trajStoppingTime π ω ≠ 0 := by omega
      simp [hne0, Set.indicator_of_mem (Set.mem_Iic.mpr hω)]
    · have h0 : logNormalCostBOInstance.trajStoppingTime π ω = 0 := by
        have hnot := mt (hstop_pos π ω).mp hω; omega
      simp [h0, Set.indicator_of_notMem (show ω ∉ Set.Iic (0 : ℝ) from hω)]
  have hmeasN : ∀ (π : Policy Unit) (N : ℕ), AEStronglyMeasurable
      (fun ω ↦ datasetUtility (logNormalCostBOInstance.trajectory π ω
          (min N (logNormalCostBOInstance.trajStoppingTime π ω))) -
        datasetUtility logNormalCostBOInstance.initData) logNormalCostBOInstance.prior := by
    intro π N
    cases N with
    | zero =>
      have heq : (fun ω ↦ datasetUtility (logNormalCostBOInstance.trajectory π ω
          (min 0 (logNormalCostBOInstance.trajStoppingTime π ω))) -
          datasetUtility logNormalCostBOInstance.initData) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp
      rw [heq]; exact aestronglyMeasurable_const
    | succ N =>
      have heq : (fun ω ↦ datasetUtility (logNormalCostBOInstance.trajectory π ω
          (min (N + 1) (logNormalCostBOInstance.trajStoppingTime π ω))) -
          datasetUtility logNormalCostBOInstance.initData) =
          (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        rw [hutil_k]
        by_cases hω : ω ≤ 0
        · have h1 : 1 ≤ logNormalCostBOInstance.trajStoppingTime π ω := (hstop_pos π ω).mpr hω
          have hne0 : min (N + 1) (logNormalCostBOInstance.trajStoppingTime π ω) ≠ 0 := by omega
          simp [hne0, Set.indicator_of_mem (Set.mem_Iic.mpr hω)]
        · have h0 : logNormalCostBOInstance.trajStoppingTime π ω = 0 := by
            have hnot := mt (hstop_pos π ω).mp hω; omega
          simp [h0, Set.indicator_of_notMem (show ω ∉ Set.Iic (0 : ℝ) from hω)]
      rw [heq]
      exact (aestronglyMeasurable_const).indicator measurableSet_Iic
  have hint : ∀ π : Policy Unit, Integrable
      (fun ω ↦ datasetUtility (logNormalCostBOInstance.trajectory π ω
          (logNormalCostBOInstance.trajStoppingTime π ω)) -
        datasetUtility logNormalCostBOInstance.initData) logNormalCostBOInstance.prior := by
    intro π; rw [hterm_eq]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hval : ∀ π : Policy Unit, logNormalCostBOInstance.policyValue π = 1 / 2 := by
    intro π
    rw [BOInstance.policyValue_def, ite_eq_left_iff.mpr (fun h ↦ (h hB).elim), hterm_eq]
    change ∫ ω : ℝ, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω ∂(gaussianReal 0 1) = 1 / 2
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hopt : logNormalCostBOInstance.optimalValue = 1 / 2 := by
    rw [BOInstance.optimalValue_def]
    simp [hval]
  have hbdd : BddAbove (Set.range logNormalCostBOInstance.policyValue) :=
    ⟨1 / 2, by rintro _ ⟨π, rfl⟩; rw [hval π]⟩
  exact ⟨logNormalCostBOInstance.tendsto_truncatedOptimalValue_of_pointwise hinit
    Real.exp_pos (fun _ _ ↦ le_rfl) hbdd hmeasN hint, hopt⟩

end Papers.arxiv_2111_06537
