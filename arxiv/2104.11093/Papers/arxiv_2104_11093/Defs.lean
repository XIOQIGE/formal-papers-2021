module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lock and Tomas McKelvey,
   "Undiscounted Control Policy Generation for Continuous-Valued Optimal Control by Approximate
   Dynamic Programming", arXiv:2104.11093 (v1), https://arxiv.org/abs/2104.11093. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.TensorHat
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Problem Formulation, Base Assumptions, and Multilinear ADP Grids

This module formalizes Section II of Lock and McKelvey (`arXiv:2104.11093v1`) together with
closed-loop rollout, Cesàro long-run stage-average, relaxed stage-cost, and multilinear
Cartesian-grid interpolation infrastructure on `Fin n → ℝ`, `Fin m → ℝ`, and `Fin l → ℝ`.

## Main declarations

- **Dynamics & rollouts**: `IsDynamicsTrajectory`,
  `isDynamicsTrajectory_iff_eq_stateRollout`, `closedLoopState`,
  `closedLoopState_eq_iterate`, `closedLoopState_add`,
  `closedLoopState_eq_stateRollout`,
  `isDynamicsTrajectory_closedLoopState`,
  `closedLoopState_eq_self_of_fixed`, `policySeqState`,
  `policySeqState_const`, `isDynamicsTrajectory_policySeqState`.
- **Stage sums & Cesàro averages**: `partialStageSum`,
  `sum_range_eq_partialStageSum_add`, `finiteAvg`,
  `abs_finiteAvg_le`, `tendsto_inv_mul_partialStageSum_zero`,
  `HasLongRunAvg`, `HasLongRunAvg.unique`,
  `HasLongRunAvg.abs_le`, `hasLongRunAvg_of_tendsto_stage`,
  `hasLongRunAvg_of_tendsto`, `hasLongRunAvg_shift_one_iff`,
  `hasLongRunAvg_shift_iff`, `hasLongRunAvg_cons_iff`.
- **Base problem, relaxation & standing assumptions**: `trajSetS`,
  `avgConstraintSet`, `IsFeasibleTrajFrom`,
  `feasibleInitSet`, `mem_feasibleInitSet_of_isFeasibleTrajFrom`,
  `IsOptimalTrajFrom`, `IsOptimalTrajFrom.cost_eq`,
  `relaxedStageCost`, `hasLongRunAvg_relaxedStageCost_iff`,
  `IsContBoundedFun2`, `IsContBoundedProblem`,
  `IsContBoundedProblem.relaxedStageCost_isContBoundedFun2`,
  `HasUniqueOptimalTraj`,
  `IsStationaryOptimalPolicy`, `IsLyapunovStableOn`,
  `isLyapunovStableOn_iff_supNorm`,
  `isLyapunovStableOn_iff_euclideanNorm`,
  `HasEquilibriumConvergence`,
  `exists_wellPosed_contracting_problem`.
- **Cartesian grids & multilinear ADP interpolation**: `cartesianGrid`,
  `card_cartesianGrid`, `multilinearInterp`,
  `multilinearInterp_node`, `continuous_multilinearInterp`,
  `multilinearInterp_mem_Icc`, `multilinearPolicyInterp`,
  `exampleStateGrid2D`, `exampleStateGrid2D_eq`,
  `card_exampleStateGrid2D`, `exampleCtrlGrid1D`,
  `exampleCtrlGrid1D_eq`, `card_exampleCtrlGrid1D`.

## Source correspondence

In `paper_rev_arxiv.tex` (`arXiv:2104.11093v1`):
- `\label{sec:Problem-formulation}`,
  `\label{eq:finite-horz-state}`: `IsDynamicsTrajectory`,
  `closedLoopState`, `policySeqState`.
- `\label{eq:base_problem_cost}`, Section III.A partial-sum split (lines 334–341), bounded-cost
  finiteness note (line 256): `partialStageSum`,
  `sum_range_eq_partialStageSum_add`, `finiteAvg`,
  `tendsto_inv_mul_partialStageSum_zero`, `HasLongRunAvg`,
  `HasLongRunAvg.abs_le`, `hasLongRunAvg_of_tendsto`.
- `\label{eq:base_problem}`,
  `\label{eq:def_relaxed_cost}`: `trajSetS`, `avgConstraintSet`,
  `IsFeasibleTrajFrom`, `feasibleInitSet`,
  `IsOptimalTrajFrom`, `relaxedStageCost`,
  `hasLongRunAvg_relaxedStageCost_iff`.
- `\label{assm:base-assumptions}` and `\label{eq:def_eq}`:
  `IsContBoundedFun2`, `IsContBoundedProblem`,
  `HasUniqueOptimalTraj`, `IsStationaryOptimalPolicy`,
  `IsLyapunovStableOn`, `HasEquilibriumConvergence`.
- Section II.B (`\label{eq:def_dx}`, lines 266–302): `cartesianGrid`,
  `multilinearInterp`, `multilinearPolicyInterp`,
  `exampleStateGrid2D`, `exampleCtrlGrid1D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

/-! ### System dynamics and feedback state rollouts -/

section DynamicsRollout
variable {n m : ℕ}

/-- Infinite-horizon state-control trajectory `(x, u)` governed by `fd`, satisfying
`x (k + 1) = fd (x k) (u k)` for every sample `k : ℕ`. -/
def IsDynamicsTrajectory (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : Prop :=
  ∀ k, x (k + 1) = fd (x k) (u k)

lemma isDynamicsTrajectory_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    IsDynamicsTrajectory fd x u = ∀ k, x (k + 1) = fd (x k) (u k) := rfl

@[simp, grind =] lemma isDynamicsTrajectory_iff {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} :
    IsDynamicsTrajectory fd x u ↔ ∀ k, x (k + 1) = fd (x k) (u k) := Iff.rfl

/-- A state sequence `x` with `x 0 = x₀` satisfies `IsDynamicsTrajectory fd x u` if and only if it
equals the causal rollout `Dynamics.stateRollout (fun _ ↦ fd) x₀ u`. -/
theorem isDynamicsTrajectory_iff_eq_stateRollout (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    (x 0 = x₀ ∧ IsDynamicsTrajectory fd x u) ↔ x = Dynamics.stateRollout (fun _ ↦ fd) x₀ u := by
  rw [isDynamicsTrajectory_iff]
  exact Dynamics.isStateTrajectory_iff_eq_stateRollout (fun _ ↦ fd) x₀ u x

/-- Time-shift invariance of `IsDynamicsTrajectory` by `d` samples. -/
theorem IsDynamicsTrajectory.shift {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (h : IsDynamicsTrajectory fd x u) (d : ℕ) :
    IsDynamicsTrajectory fd (fun k ↦ x (k + d)) (fun k ↦ u (k + d)) := fun k ↦ by
  simpa [Nat.add_right_comm] using h (k + d)

/-- Closed-loop state trajectory obtained by repeatedly applying a stationary feedback policy `μ`
under dynamics `fd` starting from `x₀`. -/
def closedLoopState (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => fd (closedLoopState fd μ x₀ k) (μ (closedLoopState fd μ x₀ k))

lemma closedLoopState_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) :
    closedLoopState fd μ x₀ = Nat.rec x₀ (fun _ xk ↦ fd xk (μ xk)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [closedLoopState, ih]

@[simp, grind =] lemma closedLoopState_zero (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) : closedLoopState fd μ x₀ 0 = x₀ := rfl

@[simp, grind =] lemma closedLoopState_succ (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) (k : ℕ) :
    closedLoopState fd μ x₀ (k + 1) =
      fd (closedLoopState fd μ x₀ k) (μ (closedLoopState fd μ x₀ k)) := rfl

/-- At sample `k`, `closedLoopState fd μ x₀ k` equals the `k`-fold iterate of `x ↦ fd x (μ x)`. -/
theorem closedLoopState_eq_iterate (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) (k : ℕ) :
    closedLoopState fd μ x₀ k = (fun x ↦ fd x (μ x))^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [closedLoopState_succ, Function.iterate_succ_apply', ih]

/-- Semigroup property of `closedLoopState` under sample addition `j + k`. -/
theorem closedLoopState_add (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) (j k : ℕ) :
    closedLoopState fd μ x₀ (j + k) = closedLoopState fd μ (closedLoopState fd μ x₀ j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, closedLoopState_succ, closedLoopState_succ, ih]

/-- `closedLoopState fd μ x₀` coincides with `Dynamics.stateRollout (fun _ ↦ fd) x₀` driven by its
own feedback control sequence `k ↦ μ (closedLoopState fd μ x₀ k)`. -/
theorem closedLoopState_eq_stateRollout (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) :
    closedLoopState fd μ x₀ =
      Dynamics.stateRollout (fun _ ↦ fd) x₀ (fun k ↦ μ (closedLoopState fd μ x₀ k)) :=
  (isDynamicsTrajectory_iff_eq_stateRollout fd x₀ (closedLoopState fd μ x₀)
    (fun k ↦ μ (closedLoopState fd μ x₀ k))).mp ⟨rfl, fun _ ↦ rfl⟩

/-- A stationary closed-loop state rollout with its induced feedback control sequence satisfies
`IsDynamicsTrajectory`. -/
theorem isDynamicsTrajectory_closedLoopState (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) :
    IsDynamicsTrajectory fd (closedLoopState fd μ x₀)
      (fun k ↦ μ (closedLoopState fd μ x₀ k)) := fun _ ↦ rfl

/-- If `xEq` is a fixed point of `x ↦ fd x (μ x)`, then `closedLoopState fd μ xEq k = xEq` for all
samples `k : ℕ`. -/
theorem closedLoopState_eq_self_of_fixed {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {μ : (Fin n → ℝ) → (Fin m → ℝ)} {xEq : Fin n → ℝ} (hfixed : fd xEq (μ xEq) = xEq) (k : ℕ) :
    closedLoopState fd μ xEq k = xEq := by
  induction k with | zero => rfl | succ k ih => rw [closedLoopState_succ, ih, hfixed]

/-- Time-varying closed-loop state trajectory obtained by applying a sequence of feedback policies
`μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)` under dynamics `fd` starting from `x₀`. -/
def policySeqState (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => fd (policySeqState fd μSeq x₀ k) (μSeq k (policySeqState fd μSeq x₀ k))

lemma policySeqState_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) :
    policySeqState fd μSeq x₀ = Nat.rec x₀ (fun k xk ↦ fd xk (μSeq k xk)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [policySeqState, ih]

@[simp, grind =] lemma policySeqState_zero (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) : policySeqState fd μSeq x₀ 0 = x₀ :=
  rfl

@[simp, grind =] lemma policySeqState_succ (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) (k : ℕ) :
    policySeqState fd μSeq x₀ (k + 1) =
      fd (policySeqState fd μSeq x₀ k) (μSeq k (policySeqState fd μSeq x₀ k)) := rfl

/-- Specializing `policySeqState` to a constant policy sequence `fun _ ↦ μ` recovers
`closedLoopState`. -/
@[simp] theorem policySeqState_const (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) :
    policySeqState fd (fun _ ↦ μ) x₀ = closedLoopState fd μ x₀ := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => rw [policySeqState_succ, closedLoopState_succ, ih]

/-- Strict causality of `policySeqState`: step `k` depends only on `μSeq t` for
`t < k`. -/
theorem policySeqState_congr {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {μSeq₁ μSeq₂ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {x₀ : Fin n → ℝ} {k : ℕ}
    (hμ : ∀ t < k, μSeq₁ t = μSeq₂ t) :
    policySeqState fd μSeq₁ x₀ k = policySeqState fd μSeq₂ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [policySeqState_succ, policySeqState_succ,
      ih (fun t ht ↦ hμ t (Nat.lt_succ_of_lt ht)), hμ k (Nat.lt_succ_self k)]

/-- Time-shift property of `policySeqState` along `j + k`. -/
theorem policySeqState_add (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) (j k : ℕ) :
    policySeqState fd μSeq x₀ (j + k) =
      policySeqState fd (fun t ↦ μSeq (j + t)) (policySeqState fd μSeq x₀ j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, policySeqState_succ, policySeqState_succ, ih]

/-- A time-varying policy rollout together with its induced feedback control sequence satisfies
`IsDynamicsTrajectory`. -/
theorem isDynamicsTrajectory_policySeqState (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (x₀ : Fin n → ℝ) :
    IsDynamicsTrajectory fd (policySeqState fd μSeq x₀)
      (fun k ↦ μSeq k (policySeqState fd μSeq x₀ k)) := fun _ ↦ rfl

end DynamicsRollout

/-! ### Partial stage sums and Cesàro long-run averages -/

section CesaroAverage
variable {n m : ℕ}

/-- Inclusive finite-interval stage sum `∑ k ∈ Finset.Icc i j, f (x k) (u k)` along `(x, u)`. -/
def partialStageSum (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc i j, f (x k) (u k)

lemma partialStageSum_def (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (i j : ℕ) :
    partialStageSum f x u i j = ∑ k ∈ Finset.Icc i j, f (x k) (u k) := rfl

@[simp, grind =] lemma partialStageSum_self (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (i : ℕ) :
    partialStageSum f x u i i = f (x i) (u i) := by simp [partialStageSum_def]

/-- Decomposing a horizon-`N` stage sum at an interior split index `0 < i < N` into the transient
prefix `partialStageSum f x u 0 (i - 1)` and tail `partialStageSum f x u i (N - 1)`. -/
theorem sum_range_eq_partialStageSum_add (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {i N : ℕ} (hi : 0 < i) (hiN : i < N) :
    ∑ k ∈ Finset.range N, f (x k) (u k) =
      partialStageSum f x u 0 (i - 1) + partialStageSum f x u i (N - 1) := by
  rw [← Finset.sum_range_add_sum_Ico _ hiN.le, partialStageSum_def, partialStageSum_def]
  have h1 : Finset.range i = Finset.Icc 0 (i - 1) := by ext k; simp; omega
  have h2 : Finset.Ico i N = Finset.Icc i (N - 1) := by ext k; simp; omega
  rw [h1, h2]

/-- Finite-horizon undiscounted mean `(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (x k) (u k)`. -/
noncomputable def finiteAvg (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (x k) (u k)

lemma finiteAvg_def (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    finiteAvg f x u N = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (x k) (u k) := rfl

@[simp, grind =] lemma finiteAvg_zero (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : finiteAvg f x u 0 = 0 := by simp [finiteAvg_def]

@[simp, grind =] lemma finiteAvg_one (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : finiteAvg f x u 1 = f (x 0) (u 0) := by
  simp [finiteAvg_def]

/-- Pointwise additivity of `finiteAvg` in the stage function. -/
theorem finiteAvg_add_fun (f g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    finiteAvg (fun x₀ u₀ ↦ f x₀ u₀ + g x₀ u₀) x u N = finiteAvg f x u N + finiteAvg g x u N := by
  simp [finiteAvg_def, Finset.sum_add_distrib, mul_add]

/-- Pointwise subtraction identity for `finiteAvg` in the stage function. -/
theorem finiteAvg_sub_fun (f g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    finiteAvg (fun x₀ u₀ ↦ f x₀ u₀ - g x₀ u₀) x u N = finiteAvg f x u N - finiteAvg g x u N := by
  simp [finiteAvg_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `finiteAvg` in the stage function. -/
theorem finiteAvg_const_mul_fun (c : ℝ) (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    finiteAvg (fun x₀ u₀ ↦ c * f x₀ u₀) x u N = c * finiteAvg f x u N := by
  rw [finiteAvg_def, finiteAvg_def, ← Finset.mul_sum]; ring

/-- For `1 ≤ N`, the finite-horizon mean of a constant stage function `c` equals `c`. -/
theorem finiteAvg_const (c : ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    finiteAvg (fun _ _ ↦ c) x u N = c := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [finiteAvg_def, inv_mul_cancel_left₀ hN_ne]

/-- If `|f (x k) (u k)| ≤ M` for all `k` and `1 ≤ N`, then `|finiteAvg f x u N| ≤ M`. -/
theorem abs_finiteAvg_le {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (hM : ∀ k, |f (x k) (u k)| ≤ M) :
    |finiteAvg f x u N| ≤ M := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [finiteAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, f (x k) (u k)|
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |f (x k) (u k)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, M := by gcongr with k _; exact hM k
    _ = M := by simp [inv_mul_cancel_left₀ hN_pos.ne']

/-- Any fixed finite prefix sum `partialStageSum f x u 0 j` divided by `N` vanishes as `N → ∞`. -/
theorem tendsto_inv_mul_partialStageSum_zero (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (j : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * partialStageSum f x u 0 j)
      Filter.atTop (nhds 0) := by
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
    (partialStageSum f x u 0 j)

/-- Predicate asserting that the infinite-horizon undiscounted Cesàro stage average of `f` along
`(x, u)` converges to `c : ℝ` as `N → ∞`. -/
def HasLongRunAvg (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (c : ℝ) : Prop :=
  Filter.Tendsto (finiteAvg f x u) Filter.atTop (nhds c)

lemma hasLongRunAvg_def (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (c : ℝ) :
    HasLongRunAvg f x u c = Filter.Tendsto (finiteAvg f x u) Filter.atTop (nhds c) := rfl

@[simp, grind =] lemma hasLongRunAvg_iff {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {c : ℝ} :
    HasLongRunAvg f x u c ↔ Filter.Tendsto (finiteAvg f x u) Filter.atTop (nhds c) := Iff.rfl

/-- Uniqueness of the long-run Cesàro stage average in `ℝ`. -/
theorem HasLongRunAvg.unique {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {c₁ c₂ : ℝ} (h₁ : HasLongRunAvg f x u c₁) (h₂ : HasLongRunAvg f x u c₂) :
    c₁ = c₂ := tendsto_nhds_unique h₁ h₂

/-- Closure of `HasLongRunAvg` under addition of stage functions. -/
theorem HasLongRunAvg.add {f g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {c₁ c₂ : ℝ} (hf : HasLongRunAvg f x u c₁) (hg : HasLongRunAvg g x u c₂) :
    HasLongRunAvg (fun x₀ u₀ ↦ f x₀ u₀ + g x₀ u₀) x u (c₁ + c₂) := by
  rw [hasLongRunAvg_iff]; simpa [funext (finiteAvg_add_fun f g x u)] using Filter.Tendsto.add hf hg

/-- Closure of `HasLongRunAvg` under subtraction of stage functions. -/
theorem HasLongRunAvg.sub {f g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {c₁ c₂ : ℝ} (hf : HasLongRunAvg f x u c₁) (hg : HasLongRunAvg g x u c₂) :
    HasLongRunAvg (fun x₀ u₀ ↦ f x₀ u₀ - g x₀ u₀) x u (c₁ - c₂) := by
  rw [hasLongRunAvg_iff]; simpa [funext (finiteAvg_sub_fun f g x u)] using Filter.Tendsto.sub hf hg

/-- Closure of `HasLongRunAvg` under scalar multiplication of the stage function. -/
theorem HasLongRunAvg.const_mul {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {c : ℝ} (a : ℝ) (hf : HasLongRunAvg f x u c) :
    HasLongRunAvg (fun x₀ u₀ ↦ a * f x₀ u₀) x u (a * c) := by
  rw [hasLongRunAvg_iff]
  simpa [funext (finiteAvg_const_mul_fun a f x u)] using Filter.Tendsto.const_mul a hf

/-- A constant stage function `(x₀, u₀) ↦ c` has long-run average `c` along every trajectory. -/
theorem hasLongRunAvg_const (c : ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    HasLongRunAvg (fun (_ : Fin n → ℝ) (_ : Fin m → ℝ) ↦ c) x u c := by
  rw [hasLongRunAvg_iff]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN using (finiteAvg_const c x u hN).symm

/-- If `|f (x k) (u k)| ≤ M` for all `k : ℕ`, then any long-run average `c` satisfies `|c| ≤ M`. -/
theorem HasLongRunAvg.abs_le {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {c M : ℝ} (hc : HasLongRunAvg f x u c) (hM : ∀ k, |f (x k) (u k)| ≤ M) :
    |c| ≤ M :=
  le_of_tendsto hc.abs (Filter.eventually_atTop.mpr ⟨1, fun _N hN ↦ abs_finiteAvg_le hN hM⟩)

/-- Order comparison for long-run averages from eventual comparison of finite-horizon means. -/
theorem HasLongRunAvg.le_of_eventually_le {n₁ m₁ n₂ m₂ : ℕ}
    {f₁ : (Fin n₁ → ℝ) → (Fin m₁ → ℝ) → ℝ} {x₁ : ℕ → Fin n₁ → ℝ} {u₁ : ℕ → Fin m₁ → ℝ}
    {f₂ : (Fin n₂ → ℝ) → (Fin m₂ → ℝ) → ℝ} {x₂ : ℕ → Fin n₂ → ℝ} {u₂ : ℕ → Fin m₂ → ℝ}
    {c₁ c₂ : ℝ} (h₁ : HasLongRunAvg f₁ x₁ u₁ c₁) (h₂ : HasLongRunAvg f₂ x₂ u₂ c₂)
    (hle : ∀ᶠ N in Filter.atTop, finiteAvg f₁ x₁ u₁ N ≤ finiteAvg f₂ x₂ u₂ N) : c₁ ≤ c₂ :=
  tendsto_le_of_eventuallyLE h₁ h₂ hle

/-- Cesàro convergence: if `k ↦ f (x k) (u k)` converges to `c`, then `(x, u)` has long-run
average `c`. -/
theorem hasLongRunAvg_of_tendsto_stage {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {c : ℝ}
    (h : Filter.Tendsto (fun k ↦ f (x k) (u k)) Filter.atTop (nhds c)) : HasLongRunAvg f x u c :=
  h.cesaro

/-- Equilibrium Cesàro convergence: if `f` is jointly continuous and `(x k, u k) → (xEq, uEq)`,
then `(x, u)` has long-run average `f xEq uEq`. -/
theorem hasLongRunAvg_of_tendsto {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ}
    (hf : Continuous (Function.uncurry f)) (hx : Filter.Tendsto x Filter.atTop (nhds xEq))
    (hu : Filter.Tendsto u Filter.atTop (nhds uEq)) : HasLongRunAvg f x u (f xEq uEq) :=
  hasLongRunAvg_of_tendsto_stage ((hf.tendsto (xEq, uEq)).comp (hx.prodMk_nhds hu))

/-- One-step shift invariance of `HasLongRunAvg`. -/
theorem hasLongRunAvg_shift_one_iff {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {c : ℝ} :
    HasLongRunAvg f (fun k ↦ x (k + 1)) (fun k ↦ u (k + 1)) c ↔ HasLongRunAvg f x u c := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv1 := hinv.comp (Filter.tendsto_add_atTop_nat 1)
  constructor
  · intro hshift
    rw [hasLongRunAvg_iff, ← Filter.tendsto_add_atTop_iff_nat 1]
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ ((1 : ℝ) - ((N + 1 : ℕ) : ℝ)⁻¹) *
            finiteAvg f (fun k ↦ x (k + 1)) (fun k ↦ u (k + 1)) N +
          ((N + 1 : ℕ) : ℝ)⁻¹ * f (x 0) (u 0)) Filter.atTop (nhds c) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv1).mul hshift).add
        (hinv1.mul_const (f (x 0) (u 0)))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [finiteAvg_def, finiteAvg_def, Finset.sum_range_succ']
    push_cast; field_simp [hN0, hN1]; ring
  · intro horig
    rw [hasLongRunAvg_iff]
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ ((1 : ℝ) + (N : ℝ)⁻¹) * finiteAvg f x u (N + 1) -
          (N : ℝ)⁻¹ * f (x 0) (u 0)) Filter.atTop (nhds c) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul
        (horig.comp (Filter.tendsto_add_atTop_nat 1))).sub (hinv.mul_const (f (x 0) (u 0)))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [finiteAvg_def, finiteAvg_def, Finset.sum_range_succ']
    push_cast; field_simp [hN0, hN1]; ring

/-- Multi-step shift invariance of `HasLongRunAvg` by any offset `d : ℕ`. -/
theorem hasLongRunAvg_shift_iff {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {c : ℝ} (d : ℕ) :
    HasLongRunAvg f (fun k ↦ x (k + d)) (fun k ↦ u (k + d)) c ↔ HasLongRunAvg f x u c := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hx : (fun k ↦ x (k + (d + 1))) = fun k ↦ x ((k + 1) + d) :=
      funext fun k ↦ congrArg x (Nat.add_right_comm k d 1)
    have hu : (fun k ↦ u (k + (d + 1))) = fun k ↦ u ((k + 1) + d) :=
      funext fun k ↦ congrArg u (Nat.add_right_comm k d 1)
    rw [hx, hu]
    exact (hasLongRunAvg_shift_one_iff (f := f)
      (x := fun j ↦ x (j + d)) (u := fun j ↦ u (j + d))).trans ih

/-- Prepend invariance of `HasLongRunAvg` when prepending `(x₀, u₀)` via
`Nat.casesOn`. -/
theorem hasLongRunAvg_cons_iff {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {c : ℝ} :
    HasLongRunAvg f (fun k ↦ Nat.casesOn k x₀ x) (fun k ↦ Nat.casesOn k u₀ u) c ↔
      HasLongRunAvg f x u c :=
  (hasLongRunAvg_shift_one_iff
    (x := fun k ↦ Nat.casesOn k x₀ x) (u := fun k ↦ Nat.casesOn k u₀ u)).symm

/-- Order comparison for long-run averages from eventual stagewise inequality. -/
theorem HasLongRunAvg.le_of_eventually_stage_le {n₁ m₁ n₂ m₂ : ℕ}
    {f₁ : (Fin n₁ → ℝ) → (Fin m₁ → ℝ) → ℝ} {x₁ : ℕ → Fin n₁ → ℝ} {u₁ : ℕ → Fin m₁ → ℝ}
    {f₂ : (Fin n₂ → ℝ) → (Fin m₂ → ℝ) → ℝ} {x₂ : ℕ → Fin n₂ → ℝ} {u₂ : ℕ → Fin m₂ → ℝ}
    {c₁ c₂ : ℝ} (h₁ : HasLongRunAvg f₁ x₁ u₁ c₁) (h₂ : HasLongRunAvg f₂ x₂ u₂ c₂)
    (hle : ∀ᶠ k in Filter.atTop, f₁ (x₁ k) (u₁ k) ≤ f₂ (x₂ k) (u₂ k)) : c₁ ≤ c₂ := by
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp hle
  refine ((hasLongRunAvg_shift_iff d).mpr h₁).le_of_eventually_le
    ((hasLongRunAvg_shift_iff d).mpr h₂) (Filter.Eventually.of_forall fun N ↦ ?_)
  rw [finiteAvg_def, finiteAvg_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hd (k + d) (by omega))
    (inv_nonneg.mpr (Nat.cast_nonneg N))

end CesaroAverage

/-! ### Constraint sets, feasible initial conditions, base problem, and relaxed cost -/

section BaseProblem
variable {n m l : ℕ}

/-- Set of infinite-horizon state-control trajectory pairs `(x, u)` satisfying the pointwise
inequality constraints `g (x k) (u k) ≤ 0` and system dynamics `IsDynamicsTrajectory fd x u`. -/
def trajSetS (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) :
    Set ((ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ)) :=
  { p | (∀ k, g (p.1 k) (p.2 k) ≤ 0) ∧ IsDynamicsTrajectory fd p.1 p.2 }

lemma trajSetS_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) :
    trajSetS fd g = { p | (∀ k, g (p.1 k) (p.2 k) ≤ 0) ∧ IsDynamicsTrajectory fd p.1 p.2 } := rfl

@[simp, grind =] lemma mem_trajSetS_iff {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {p : (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ)} :
    p ∈ trajSetS fd g ↔ (∀ k, g (p.1 k) (p.2 k) ≤ 0) ∧ IsDynamicsTrajectory fd p.1 p.2 := Iff.rfl

/-- Shifting a trajectory pair in `trajSetS fd g` forward by `d` samples preserves membership. -/
theorem shift_mem_trajSetS {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (h : (x, u) ∈ trajSetS fd g) (d : ℕ) :
    (fun k ↦ x (k + d), fun k ↦ u (k + d)) ∈ trajSetS fd g :=
  ⟨fun k ↦ h.1 (k + d), h.2.shift d⟩

/-- Prepending a feasible one-step transition `(x₀, u₀)` with `fd x₀ u₀ = x 0` to `(x, u)`
preserves membership in `trajSetS fd g`. -/
theorem cons_mem_trajSetS {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (hg₀ : g x₀ u₀ ≤ 0) (hfd₀ : fd x₀ u₀ = x 0) (h : (x, u) ∈ trajSetS fd g) :
    (fun k ↦ Nat.casesOn k x₀ x, fun k ↦ Nat.casesOn k u₀ u) ∈ trajSetS fd g :=
  ⟨fun k ↦ by cases k with | zero => exact hg₀ | succ k => exact h.1 k,
   fun k ↦ by cases k with | zero => exact hfd₀.symm | succ k => exact h.2 k⟩

/-- Set of infinite-horizon trajectory pairs `(x, u)` whose long-run Cesàro average of `fa`
equals `α`. -/
def avgConstraintSet (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (α : ℝ) :
    Set ((ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ)) := { p | HasLongRunAvg fa p.1 p.2 α }

lemma avgConstraintSet_def (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (α : ℝ) :
    avgConstraintSet fa α = { p | HasLongRunAvg fa p.1 p.2 α } := rfl

@[simp, grind =] lemma mem_avgConstraintSet_iff {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ}
    {p : (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ)} :
    p ∈ avgConstraintSet fa α ↔ HasLongRunAvg fa p.1 p.2 α := Iff.rfl

/-- Shift invariance of membership in `avgConstraintSet` by `d` samples. -/
theorem shift_mem_avgConstraintSet_iff {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (d : ℕ) :
    (fun k ↦ x (k + d), fun k ↦ u (k + d)) ∈ avgConstraintSet fa α ↔
      (x, u) ∈ avgConstraintSet fa α := hasLongRunAvg_shift_iff d

/-- Prepend invariance of membership in `avgConstraintSet` under `Nat.casesOn`. -/
theorem cons_mem_avgConstraintSet_iff {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ}
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} :
    (fun k ↦ Nat.casesOn k x₀ x, fun k ↦ Nat.casesOn k u₀ u) ∈ avgConstraintSet fa α ↔
      (x, u) ∈ avgConstraintSet fa α := hasLongRunAvg_cons_iff x₀ u₀

/-- Predicate asserting that `(x, u)` is a feasible infinite-horizon trajectory starting from `x₀`,
satisfying `x 0 = x₀`, `(x, u) ∈ trajSetS fd g`, and `(x, u) ∈ avgConstraintSet fa α`. -/
def IsFeasibleTrajFrom (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧ (x, u) ∈ trajSetS fd g ∧ (x, u) ∈ avgConstraintSet fa α

lemma isFeasibleTrajFrom_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    IsFeasibleTrajFrom fd g fa α x₀ x u =
      (x 0 = x₀ ∧ (x, u) ∈ trajSetS fd g ∧ (x, u) ∈ avgConstraintSet fa α) := rfl

@[simp, grind =] lemma isFeasibleTrajFrom_iff {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x₀ : Fin n → ℝ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} :
    IsFeasibleTrajFrom fd g fa α x₀ x u ↔
      x 0 = x₀ ∧ (x, u) ∈ trajSetS fd g ∧ (x, u) ∈ avgConstraintSet fa α := Iff.rfl

/-- Shifting a feasible trajectory forward by `d` samples yields a trajectory feasible from
`x d`. -/
theorem isFeasibleTrajFrom_shift {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x₀ : Fin n → ℝ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (h : IsFeasibleTrajFrom fd g fa α x₀ x u) (d : ℕ) :
    IsFeasibleTrajFrom fd g fa α (x d) (fun k ↦ x (k + d)) (fun k ↦ u (k + d)) :=
  ⟨by simp, shift_mem_trajSetS h.2.1 d, (shift_mem_avgConstraintSet_iff d).mpr h.2.2⟩

/-- Prepending a feasible initial step `(x₀, u₀)` to a trajectory feasible from `fd x₀ u₀` yields
a trajectory feasible from `x₀`. -/
theorem isFeasibleTrajFrom_cons {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x₀ x₁ : Fin n → ℝ} {u₀ : Fin m → ℝ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (hg₀ : g x₀ u₀ ≤ 0) (hfd₀ : fd x₀ u₀ = x₁) (h : IsFeasibleTrajFrom fd g fa α x₁ x u) :
    IsFeasibleTrajFrom fd g fa α x₀
      (fun k ↦ Nat.casesOn k x₀ x) (fun k ↦ Nat.casesOn k u₀ u) :=
  ⟨rfl, cons_mem_trajSetS hg₀ (hfd₀.trans h.1.symm) h.2.1,
    (cons_mem_avgConstraintSet_iff x₀ u₀).mpr h.2.2⟩

/-- Set of initial states `x₀ ∈ ℝⁿ` from which at least one feasible infinite-horizon trajectory
exists. -/
def feasibleInitSet (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (α : ℝ) : Set (Fin n → ℝ) :=
  { x₀ | ∃ x u, IsFeasibleTrajFrom fd g fa α x₀ x u }

lemma feasibleInitSet_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (α : ℝ) :
    feasibleInitSet fd g fa α = { x₀ | ∃ x u, IsFeasibleTrajFrom fd g fa α x₀ x u } := rfl

@[simp, grind =] lemma mem_feasibleInitSet_iff {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x₀ : Fin n → ℝ} :
    x₀ ∈ feasibleInitSet fd g fa α ↔ ∃ x u, IsFeasibleTrajFrom fd g fa α x₀ x u := Iff.rfl

/-- Every state `x k` visited along a feasible trajectory belongs to `feasibleInitSet fd g fa α`. -/
theorem mem_feasibleInitSet_of_isFeasibleTrajFrom {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x₀ : Fin n → ℝ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (h : IsFeasibleTrajFrom fd g fa α x₀ x u) (k : ℕ) : x k ∈ feasibleInitSet fd g fa α :=
  ⟨_, _, isFeasibleTrajFrom_shift h k⟩

/-- Predicate asserting that `(xStar, uStar)` is an optimal infinite-horizon trajectory from `x₀`
with optimal long-run average cost `JStar` for the average-constrained base problem. -/
def IsOptimalTrajFrom (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (x₀ : Fin n → ℝ) (xStar : ℕ → Fin n → ℝ) (uStar : ℕ → Fin m → ℝ) (JStar : ℝ) : Prop :=
  IsFeasibleTrajFrom fd g fa α x₀ xStar uStar ∧ HasLongRunAvg fc xStar uStar JStar ∧
    ∀ x u c, IsFeasibleTrajFrom fd g fa α x₀ x u → HasLongRunAvg fc x u c → JStar ≤ c

lemma isOptimalTrajFrom_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (x₀ : Fin n → ℝ) (xStar : ℕ → Fin n → ℝ) (uStar : ℕ → Fin m → ℝ) (JStar : ℝ) :
    IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar =
      (IsFeasibleTrajFrom fd g fa α x₀ xStar uStar ∧ HasLongRunAvg fc xStar uStar JStar ∧
        ∀ x u c, IsFeasibleTrajFrom fd g fa α x₀ x u → HasLongRunAvg fc x u c → JStar ≤ c) := rfl

lemma isOptimalTrajFrom_iff {fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} {x₀ : Fin n → ℝ}
    {xStar : ℕ → Fin n → ℝ} {uStar : ℕ → Fin m → ℝ} {JStar : ℝ} :
    IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar ↔
      IsFeasibleTrajFrom fd g fa α x₀ xStar uStar ∧ HasLongRunAvg fc xStar uStar JStar ∧
        ∀ x u c, IsFeasibleTrajFrom fd g fa α x₀ x u → HasLongRunAvg fc x u c → JStar ≤ c :=
  Iff.rfl

/-- Any two optimal trajectories from the same initial state `x₀` achieve equal optimal long-run
average cost. -/
theorem IsOptimalTrajFrom.cost_eq {fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} {x₀ : Fin n → ℝ} {x₁ x₂ : ℕ → Fin n → ℝ}
    {u₁ u₂ : ℕ → Fin m → ℝ} {J₁ J₂ : ℝ} (h₁ : IsOptimalTrajFrom fc fd g fa α x₀ x₁ u₁ J₁)
    (h₂ : IsOptimalTrajFrom fc fd g fa α x₀ x₂ u₂ J₂) : J₁ = J₂ :=
  le_antisymm (h₁.2.2 x₂ u₂ J₂ h₂.1 h₂.2.1) (h₂.2.2 x₁ u₁ J₁ h₁.1 h₁.2.1)

/-- Relaxed stage cost `fc x u + lam * fa x u` formed with scalar parameter `lam : ℝ`. -/
def relaxedStageCost (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ := fc x u + lam * fa x u

lemma relaxedStageCost_def (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ) :
    relaxedStageCost fc fa lam = fun x u ↦ fc x u + lam * fa x u := rfl

@[simp, grind =] lemma relaxedStageCost_apply (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : relaxedStageCost fc fa lam x u = fc x u + lam * fa x u := rfl

@[simp, grind =] lemma relaxedStageCost_zero (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    relaxedStageCost fc fa 0 = fc := by ext x u; simp

/-- Decomposition of the finite-horizon mean of `relaxedStageCost fc fa lam`. -/
theorem finiteAvg_relaxedStageCost (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    finiteAvg (relaxedStageCost fc fa lam) x u N =
      finiteAvg fc x u N + lam * finiteAvg fa x u N := by
  rw [relaxedStageCost_def, finiteAvg_add_fun, finiteAvg_const_mul_fun]

/-- Along any trajectory `(x, u)` with `HasLongRunAvg fa x u α`, having relaxed long-run average
`c + lam * α` is equivalent to having base long-run average `c`. -/
theorem hasLongRunAvg_relaxedStageCost_iff {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {lam c α : ℝ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (hfa : HasLongRunAvg fa x u α) :
    HasLongRunAvg (relaxedStageCost fc fa lam) x u (c + lam * α) ↔ HasLongRunAvg fc x u c := by
  refine ⟨fun hR ↦ ?_, fun hfc ↦ hfc.add (hfa.const_mul lam)⟩
  simpa [relaxedStageCost_apply] using hR.sub (hfa.const_mul lam)

end BaseProblem

/-! ### Standing regularity, uniqueness, stationarity, and equilibrium assumptions -/

section BaseAssumptions
variable {n m l : ℕ}

/-- Predicate asserting that `f : (Fin n → ℝ) → (Fin m → ℝ) → E` is jointly continuous and
globally bounded in norm. -/
def IsContBoundedFun2 {E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → ℝ) → (Fin m → ℝ) → E) : Prop :=
  Continuous (Function.uncurry f) ∧ ∃ M : ℝ, ∀ x u, ‖f x u‖ ≤ M

lemma isContBoundedFun2_def {E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → ℝ) → (Fin m → ℝ) → E) :
    IsContBoundedFun2 f = (Continuous (Function.uncurry f) ∧ ∃ M : ℝ, ∀ x u, ‖f x u‖ ≤ M) := rfl

@[simp, grind =] lemma isContBoundedFun2_iff {E : Type*} [SeminormedAddCommGroup E]
    {f : (Fin n → ℝ) → (Fin m → ℝ) → E} :
    IsContBoundedFun2 f ↔ Continuous (Function.uncurry f) ∧ ∃ M : ℝ, ∀ x u, ‖f x u‖ ≤ M := Iff.rfl

/-- Standing continuity and boundedness condition on `(fc, fd, g, fa)`. -/
def IsContBoundedProblem (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) : Prop :=
  IsContBoundedFun2 fc ∧ IsContBoundedFun2 fd ∧ IsContBoundedFun2 g ∧ IsContBoundedFun2 fa

lemma isContBoundedProblem_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    IsContBoundedProblem fc fd g fa =
      (IsContBoundedFun2 fc ∧ IsContBoundedFun2 fd ∧
        IsContBoundedFun2 g ∧ IsContBoundedFun2 fa) := rfl

@[simp, grind =] lemma isContBoundedProblem_iff {fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} :
    IsContBoundedProblem fc fd g fa ↔
      IsContBoundedFun2 fc ∧ IsContBoundedFun2 fd ∧
        IsContBoundedFun2 g ∧ IsContBoundedFun2 fa := Iff.rfl

/-- If `(fc, fd, g, fa)` satisfies `IsContBoundedProblem`, then `relaxedStageCost fc fa lam` is
jointly continuous and globally bounded for every `lam : ℝ`. -/
theorem IsContBoundedProblem.relaxedStageCost_isContBoundedFun2 {fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} (h : IsContBoundedProblem fc fd g fa) (lam : ℝ) :
    IsContBoundedFun2 (relaxedStageCost fc fa lam) := by
  obtain ⟨⟨hfc_cont, Mc, hMc⟩, -, -, ⟨hfa_cont, Ma, hMa⟩⟩ := h
  refine ⟨?_, ⟨Mc + |lam| * Ma, fun x u ↦ ?_⟩⟩
  · have hunc : Function.uncurry (relaxedStageCost fc fa lam) =
        fun p ↦ Function.uncurry fc p + lam * Function.uncurry fa p := by ext ⟨x, u⟩; rfl
    rw [hunc]; exact hfc_cont.add (continuous_const.mul hfa_cont)
  · rw [relaxedStageCost_apply]
    calc ‖fc x u + lam * fa x u‖ ≤ ‖fc x u‖ + ‖lam * fa x u‖ := norm_add_le _ _
      _ = ‖fc x u‖ + |lam| * ‖fa x u‖ := by rw [norm_mul, Real.norm_eq_abs lam]
      _ ≤ Mc + |lam| * Ma :=
          add_le_add (hMc x u) (mul_le_mul_of_nonneg_left (hMa x u) (abs_nonneg lam))

/-- Standing solution-uniqueness condition: every `x₀ ∈ feasibleInitSet fd g fa α` admits a unique
optimal state-control trajectory pair `(xStar, uStar)`. -/
def HasUniqueOptimalTraj (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (α : ℝ) : Prop :=
  ∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ xStar uStar JStar,
    IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar ∧
    ∀ x' u' J', IsOptimalTrajFrom fc fd g fa α x₀ x' u' J' → x' = xStar ∧ u' = uStar

lemma hasUniqueOptimalTraj_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (α : ℝ) :
    HasUniqueOptimalTraj fc fd g fa α =
      (∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ xStar uStar JStar,
        IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar ∧
        ∀ x' u' J', IsOptimalTrajFrom fc fd g fa α x₀ x' u' J' → x' = xStar ∧ u' = uStar) := rfl

lemma hasUniqueOptimalTraj_iff {fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} :
    HasUniqueOptimalTraj fc fd g fa α ↔
      ∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ xStar uStar JStar,
        IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar ∧
        ∀ x' u' J', IsOptimalTrajFrom fc fd g fa α x₀ x' u' J' → x' = xStar ∧ u' = uStar :=
  Iff.rfl

/-- Standing stationary optimal policy condition: `μStar` generates an optimal infinite-horizon
trajectory from every `x₀ ∈ feasibleInitSet fd g fa α`. -/
def IsStationaryOptimalPolicy (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (μStar : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ JStar,
    IsOptimalTrajFrom fc fd g fa α x₀ (closedLoopState fd μStar x₀)
      (fun k ↦ μStar (closedLoopState fd μStar x₀ k)) JStar

lemma isStationaryOptimalPolicy_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (μStar : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsStationaryOptimalPolicy fc fd g fa α μStar =
      (∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ JStar,
        IsOptimalTrajFrom fc fd g fa α x₀ (closedLoopState fd μStar x₀)
          (fun k ↦ μStar (closedLoopState fd μStar x₀ k)) JStar) := rfl

lemma isStationaryOptimalPolicy_iff {fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} {μStar : (Fin n → ℝ) → (Fin m → ℝ)} :
    IsStationaryOptimalPolicy fc fd g fa α μStar ↔
      ∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ JStar,
        IsOptimalTrajFrom fc fd g fa α x₀ (closedLoopState fd μStar x₀)
          (fun k ↦ μStar (closedLoopState fd μStar x₀ k)) JStar := Iff.rfl

/-- Lyapunov stability of `traj : (Fin n → ℝ) → ℕ → Fin n → ℝ` at `xEq` relative to initial states
in `S`. -/
def IsLyapunovStableOn (S : Set (Fin n → ℝ))
    (traj : (Fin n → ℝ) → ℕ → Fin n → ℝ) (xEq : Fin n → ℝ) : Prop :=
  ∀ U ∈ nhds xEq, ∃ V ∈ nhds xEq, ∀ x₀ ∈ V ∩ S, ∀ k, traj x₀ k ∈ U

lemma isLyapunovStableOn_def (S : Set (Fin n → ℝ))
    (traj : (Fin n → ℝ) → ℕ → Fin n → ℝ) (xEq : Fin n → ℝ) :
    IsLyapunovStableOn S traj xEq =
      (∀ U ∈ nhds xEq, ∃ V ∈ nhds xEq, ∀ x₀ ∈ V ∩ S, ∀ k, traj x₀ k ∈ U) := rfl

/-- Metric `ε`-`δ` characterization of `IsLyapunovStableOn` in the `ℓ^∞` sup norm on
`Fin n → ℝ`. -/
theorem isLyapunovStableOn_iff_supNorm (S : Set (Fin n → ℝ))
    (traj : (Fin n → ℝ) → ℕ → Fin n → ℝ) (xEq : Fin n → ℝ) :
    IsLyapunovStableOn S traj xEq ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ S, ‖x₀ - xEq‖ < δ → ∀ k, ‖traj x₀ k - xEq‖ < ε := by
  constructor
  · intro h ε hε
    obtain ⟨V, hV, hVS⟩ := h (Metric.ball xEq ε) (Metric.ball_mem_nhds xEq hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨δ, hδ, fun x₀ hxS hxδ k ↦
      mem_ball_iff_norm.mp (hVS x₀ ⟨hball (mem_ball_iff_norm.mpr hxδ), hxS⟩ k)⟩
  · intro h U hU
    obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hδS⟩ := h ε hε
    exact ⟨Metric.ball xEq δ, Metric.ball_mem_nhds xEq hδ, fun x₀ ⟨hxV, hxS⟩ k ↦
      hballU (mem_ball_iff_norm.mpr (hδS x₀ hxS (mem_ball_iff_norm.mp hxV) k))⟩

/-- Metric `ε`-`δ` characterization of `IsLyapunovStableOn` in the Euclidean `ℓ²`
norm on `WithLp 2 (Fin n → ℝ)`. -/
theorem isLyapunovStableOn_iff_euclideanNorm (S : Set (Fin n → ℝ))
    (traj : (Fin n → ℝ) → ℕ → Fin n → ℝ) (xEq : Fin n → ℝ) :
    IsLyapunovStableOn S traj xEq ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ S,
        ‖WithLp.toLp 2 (x₀ - xEq)‖ < δ → ∀ k, ‖WithLp.toLp 2 (traj x₀ k - xEq)‖ < ε := by
  have hto : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → PiLp 2 fun _ ↦ ℝ) :=
    PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ
  have hof : Continuous (WithLp.ofLp : (PiLp 2 fun _ ↦ ℝ) → Fin n → ℝ) :=
    PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ
  constructor
  · intro h ε hε
    have hU := hto.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (WithLp.toLp 2 xEq) hε)
    obtain ⟨V, hV, hVS⟩ := h _ hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hof.continuousAt.preimage_mem_nhds hV)
    refine ⟨δ, hδ, fun x₀ hxS hxδ k ↦ ?_⟩
    have hxball : WithLp.toLp 2 x₀ ∈ Metric.ball (WithLp.toLp 2 xEq) δ := by
      rw [mem_ball_iff_norm]; simpa [WithLp.toLp_sub] using hxδ
    have htraj := hVS x₀ ⟨hball hxball, hxS⟩ k
    rw [Set.mem_preimage, mem_ball_iff_norm] at htraj; simpa [WithLp.toLp_sub] using htraj
  · intro h U hU
    obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp (hof.continuousAt.preimage_mem_nhds hU)
    obtain ⟨δ, hδ, hδS⟩ := h ε hε
    refine ⟨_, hto.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (WithLp.toLp 2 xEq) hδ),
      fun x₀ ⟨hxV, hxS⟩ k ↦ hballU ?_⟩
    rw [Set.mem_preimage, mem_ball_iff_norm] at hxV; apply mem_ball_iff_norm.mpr
    simpa [WithLp.toLp_sub] using hδS x₀ hxS (by simpa [WithLp.toLp_sub] using hxV) k

/-- Standing equilibrium-convergence and Lyapunov-stability condition with equilibrium operating
point `(xEq, uEq)` across `feasibleInitSet fd g fa α`. -/
def HasEquilibriumConvergence (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (xEq : Fin n → ℝ) (uEq : Fin m → ℝ) : Prop :=
  ∃ (xOpt : (Fin n → ℝ) → ℕ → Fin n → ℝ) (uOpt : (Fin n → ℝ) → ℕ → Fin m → ℝ)
    (JOpt : (Fin n → ℝ) → ℝ), (feasibleInitSet fd g fa α).Nonempty ∧
    (∀ x₀ ∈ feasibleInitSet fd g fa α,
      IsOptimalTrajFrom fc fd g fa α x₀ (xOpt x₀) (uOpt x₀) (JOpt x₀) ∧
      Filter.Tendsto (xOpt x₀) Filter.atTop (nhds xEq) ∧
      Filter.Tendsto (uOpt x₀) Filter.atTop (nhds uEq)) ∧
    IsLyapunovStableOn (feasibleInitSet fd g fa α) xOpt xEq

lemma hasEquilibriumConvergence_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (xEq : Fin n → ℝ) (uEq : Fin m → ℝ) :
    HasEquilibriumConvergence fc fd g fa α xEq uEq =
      (∃ (xOpt : (Fin n → ℝ) → ℕ → Fin n → ℝ) (uOpt : (Fin n → ℝ) → ℕ → Fin m → ℝ)
        (JOpt : (Fin n → ℝ) → ℝ), (feasibleInitSet fd g fa α).Nonempty ∧
        (∀ x₀ ∈ feasibleInitSet fd g fa α,
          IsOptimalTrajFrom fc fd g fa α x₀ (xOpt x₀) (uOpt x₀) (JOpt x₀) ∧
          Filter.Tendsto (xOpt x₀) Filter.atTop (nhds xEq) ∧
          Filter.Tendsto (uOpt x₀) Filter.atTop (nhds uEq)) ∧
        IsLyapunovStableOn (feasibleInitSet fd g fa α) xOpt xEq) := rfl

lemma hasEquilibriumConvergence_iff {fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ} :
    HasEquilibriumConvergence fc fd g fa α xEq uEq ↔
      ∃ (xOpt : (Fin n → ℝ) → ℕ → Fin n → ℝ) (uOpt : (Fin n → ℝ) → ℕ → Fin m → ℝ)
        (JOpt : (Fin n → ℝ) → ℝ), (feasibleInitSet fd g fa α).Nonempty ∧
        (∀ x₀ ∈ feasibleInitSet fd g fa α,
          IsOptimalTrajFrom fc fd g fa α x₀ (xOpt x₀) (uOpt x₀) (JOpt x₀) ∧
          Filter.Tendsto (xOpt x₀) Filter.atTop (nhds xEq) ∧
          Filter.Tendsto (uOpt x₀) Filter.atTop (nhds uEq)) ∧
        IsLyapunovStableOn (feasibleInitSet fd g fa α) xOpt xEq := Iff.rfl

end BaseAssumptions

/-! ### Cartesian ADP grids and multilinear interpolation -/

section GridsAndInterpolation

open PaperLib

/-- Finite Cartesian grid in `Fin d → ℝ` with corner `origin`, coordinate mesh steps `step`, and
coordinate point counts `counts`. -/
noncomputable def cartesianGrid {d : ℕ}
    (origin step : Fin d → ℝ) (counts : Fin d → ℕ) : Finset (Fin d → ℝ) :=
  (Fintype.piFinset fun i ↦ Finset.range (counts i)).image
    fun idx i ↦ origin i + (idx i : ℝ) * step i

lemma cartesianGrid_def {d : ℕ} (origin step : Fin d → ℝ) (counts : Fin d → ℕ) :
    cartesianGrid origin step counts =
      (Fintype.piFinset fun i ↦ Finset.range (counts i)).image
        fun idx i ↦ origin i + (idx i : ℝ) * step i := rfl

@[simp, grind =] lemma mem_cartesianGrid_iff {d : ℕ}
    {origin step : Fin d → ℝ} {counts : Fin d → ℕ} {x : Fin d → ℝ} :
    x ∈ cartesianGrid origin step counts ↔
      ∃ idx : Fin d → ℕ, (∀ i, idx i < counts i) ∧ x = fun i ↦ origin i + (idx i : ℝ) * step i := by
  rw [cartesianGrid_def, Finset.mem_image]
  exact ⟨fun ⟨idx, hidx, hx⟩ ↦ ⟨idx, fun i ↦ Finset.mem_range.mp ((Fintype.mem_piFinset.mp hidx) i),
    hx.symm⟩, fun ⟨idx, hidx, hx⟩ ↦
      ⟨idx, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hidx i), hx.symm⟩⟩

/-- When all coordinate steps `step i` are nonzero, `cartesianGrid origin step counts` has
cardinality `∏ i, counts i`. -/
theorem card_cartesianGrid {d : ℕ} (origin : Fin d → ℝ) {step : Fin d → ℝ} (counts : Fin d → ℕ)
    (hstep : ∀ i, step i ≠ 0) : (cartesianGrid origin step counts).card = ∏ i, counts i := by
  rw [cartesianGrid_def, Finset.card_image_of_injective]
  · simp [Fintype.card_piFinset]
  · intro idx₁ idx₂ h; ext i
    exact Nat.cast_injective (mul_right_cancel₀ (hstep i) (add_left_cancel (congr_fun h i)))

/-- `cartesianGrid origin step counts` is nonempty iff every coordinate count is positive. -/
theorem cartesianGrid_nonempty_iff {d : ℕ} (origin step : Fin d → ℝ) (counts : Fin d → ℕ) :
    (cartesianGrid origin step counts).Nonempty ↔ ∀ i, 0 < counts i := by
  rw [cartesianGrid_def, Finset.image_nonempty, Fintype.piFinset_nonempty]
  exact forall_congr' fun i ↦ Finset.nonempty_range_iff.trans Nat.pos_iff_ne_zero.symm

/-- Scalar multilinear interpolant on `Fin d → ℝ` over the shifted and anisotropically scaled
regular lattice `(origin, step)` with nodal table `vals : (Fin d → ℤ) → ℝ`. -/
noncomputable def multilinearInterp {d : ℕ}
    (origin step : Fin d → ℝ) (vals : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  NumericalAnalysis.gridTensorInterp 1 vals (fun i ↦ (x i - origin i) / step i)

lemma multilinearInterp_def {d : ℕ}
    (origin step : Fin d → ℝ) (vals : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ) :
    multilinearInterp origin step vals x =
      NumericalAnalysis.gridTensorInterp 1 vals (fun i ↦ (x i - origin i) / step i) := rfl

/-- Exact nodal interpolation: when `∀ i, step i ≠ 0`, `multilinearInterp` evaluates at the lattice
node `i ↦ origin i + (k i : ℝ) * step i` to `vals k`. -/
theorem multilinearInterp_node {d : ℕ} (origin : Fin d → ℝ) {step : Fin d → ℝ}
    (vals : (Fin d → ℤ) → ℝ) (k : Fin d → ℤ) (hstep : ∀ i, step i ≠ 0) :
    multilinearInterp origin step vals (fun i ↦ origin i + (k i : ℝ) * step i) = vals k := by
  rw [multilinearInterp_def]
  have hnode : (fun i ↦ (origin i + (k i : ℝ) * step i - origin i) / step i) =
      NumericalAnalysis.gridNode 1 k := by
    ext i; rw [NumericalAnalysis.gridNode_apply, mul_one, add_sub_cancel_left,
      mul_div_cancel_right₀ _ (hstep i)]
  rw [hnode]; exact NumericalAnalysis.gridTensorInterp_gridNode one_pos vals k

/-- Continuity of `x ↦ multilinearInterp origin step vals x` on `Fin d → ℝ`. -/
theorem continuous_multilinearInterp {d : ℕ}
    (origin step : Fin d → ℝ) (vals : (Fin d → ℤ) → ℝ) :
    Continuous (multilinearInterp origin step vals) := by
  have hscale : Continuous fun x : Fin d → ℝ ↦ fun i ↦ (x i - origin i) / step i := by fun_prop
  exact (NumericalAnalysis.continuous_gridTensorInterp one_pos vals).comp hscale

/-- Discrete maximum and minimum principle for `multilinearInterp` over the active
unit hypercube cell around `i ↦ (x i - origin i) / step i`. -/
theorem multilinearInterp_mem_Icc {d : ℕ} {origin step : Fin d → ℝ} {vals : (Fin d → ℤ) → ℝ}
    {x : Fin d → ℝ} {lo hi : ℝ}
    (h : ∀ z ∈ NumericalAnalysis.activeGridCell 1 (fun i ↦ (x i - origin i) / step i),
      vals z ∈ Set.Icc lo hi) : multilinearInterp origin step vals x ∈ Set.Icc lo hi :=
  NumericalAnalysis.gridTensorInterp_mem_Icc one_pos h

/-- Vector-valued multilinear policy interpolant mapping a state `x : Fin n → ℝ` to a control
vector in `Fin m → ℝ` by coordinatewise multilinear interpolation of `vals`. -/
noncomputable def multilinearPolicyInterp {n m : ℕ}
    (origin step : Fin n → ℝ) (vals : (Fin n → ℤ) → Fin m → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j ↦ multilinearInterp origin step (fun z ↦ vals z j) x

lemma multilinearPolicyInterp_def {n m : ℕ}
    (origin step : Fin n → ℝ) (vals : (Fin n → ℤ) → Fin m → ℝ) (x : Fin n → ℝ) :
    multilinearPolicyInterp origin step vals x =
      fun j ↦ multilinearInterp origin step (fun z ↦ vals z j) x := rfl

@[simp, grind =] lemma multilinearPolicyInterp_apply {n m : ℕ}
    (origin step : Fin n → ℝ) (vals : (Fin n → ℤ) → Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    multilinearPolicyInterp origin step vals x j =
      multilinearInterp origin step (fun z ↦ vals z j) x := rfl

/-- Exact nodal interpolation for `multilinearPolicyInterp` when all state grid
steps are nonzero. -/
theorem multilinearPolicyInterp_node {n m : ℕ} (origin : Fin n → ℝ) {step : Fin n → ℝ}
    (vals : (Fin n → ℤ) → Fin m → ℝ) (k : Fin n → ℤ) (hstep : ∀ i, step i ≠ 0) :
    multilinearPolicyInterp origin step vals (fun i ↦ origin i + (k i : ℝ) * step i) = vals k :=
  funext fun j ↦ multilinearInterp_node origin (fun z ↦ vals z j) k hstep

/-- Continuity of `multilinearPolicyInterp` on `Fin n → ℝ`. -/
theorem continuous_multilinearPolicyInterp {n m : ℕ}
    (origin step : Fin n → ℝ) (vals : (Fin n → ℤ) → Fin m → ℝ) :
    Continuous (multilinearPolicyInterp origin step vals) :=
  continuous_pi fun j ↦ continuous_multilinearInterp origin step (fun z ↦ vals z j)

/-- Illustrative coarse 2D state grid on `[-1, 1]²` with spacing `[2, 2]` and two points per
coordinate. -/
noncomputable def exampleStateGrid2D : Finset (Fin 2 → ℝ) := cartesianGrid ![-1, -1] ![2, 2] ![2, 2]

lemma exampleStateGrid2D_def : exampleStateGrid2D = cartesianGrid ![-1, -1] ![2, 2] ![2, 2] := rfl

/-- Explicit four-corner enumeration of `exampleStateGrid2D`. -/
theorem exampleStateGrid2D_eq :
    exampleStateGrid2D = {![-1, -1], ![-1, 1], ![1, -1], ![1, 1]} := by
  ext x; rw [exampleStateGrid2D_def, mem_cartesianGrid_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    have h0 : idx 0 = 0 ∨ idx 0 = 1 := by have := hidx 0; simp at this; omega
    have h1 : idx 1 = 0 ∨ idx 1 = 1 := by have := hidx 1; simp at this; omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; ext i; fin_cases i <;> norm_num [h0, h1]
    · right; left; ext i; fin_cases i <;> norm_num [h0, h1]
    · right; right; left; ext i; fin_cases i <;> norm_num [h0, h1]
    · right; right; right; ext i; fin_cases i <;> norm_num [h0, h1]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨![0, 0], fun i ↦ by fin_cases i <;> simp, by ext i; fin_cases i <;> norm_num⟩
    · exact ⟨![0, 1], fun i ↦ by fin_cases i <;> simp, by ext i; fin_cases i <;> norm_num⟩
    · exact ⟨![1, 0], fun i ↦ by fin_cases i <;> simp, by ext i; fin_cases i <;> norm_num⟩
    · exact ⟨![1, 1], fun i ↦ by fin_cases i <;> simp, by ext i; fin_cases i <;> norm_num⟩

/-- Cardinality of `exampleStateGrid2D` is `4`. -/
theorem card_exampleStateGrid2D : exampleStateGrid2D.card = 4 := by
  rw [exampleStateGrid2D_def, card_cartesianGrid]
  · simp [Fin.prod_univ_two]
  · intro i; fin_cases i <;> norm_num

/-- Illustrative 1D control grid on `[-1, 1]` with spacing `1 / 2` and five grid points. -/
noncomputable def exampleCtrlGrid1D : Finset (Fin 1 → ℝ) := cartesianGrid ![-1] ![1 / 2] ![5]

lemma exampleCtrlGrid1D_def : exampleCtrlGrid1D = cartesianGrid ![-1] ![1 / 2] ![5] := rfl

/-- Explicit five-point enumeration `{-1, -1/2, 0, 1/2, 1}` of `exampleCtrlGrid1D`. -/
theorem exampleCtrlGrid1D_eq :
    exampleCtrlGrid1D = {![-1], ![-1 / 2], ![0], ![1 / 2], ![1]} := by
  ext u; rw [exampleCtrlGrid1D_def, mem_cartesianGrid_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    have h0 : idx 0 < 5 := by simpa using hidx 0
    rcases hval : idx 0 with _ | _ | _ | _ | _ | n
    · left; ext i; fin_cases i; norm_num [hval]
    · right; left; ext i; fin_cases i; norm_num [hval]
    · right; right; left; ext i; fin_cases i; norm_num [hval]
    · right; right; right; left; ext i; fin_cases i; norm_num [hval]
    · right; right; right; right; ext i; fin_cases i; norm_num [hval]
    · omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨![0], fun i ↦ by fin_cases i; simp, by ext i; fin_cases i; norm_num⟩
    · exact ⟨![1], fun i ↦ by fin_cases i; simp, by ext i; fin_cases i; norm_num⟩
    · exact ⟨![2], fun i ↦ by fin_cases i; simp, by ext i; fin_cases i; norm_num⟩
    · exact ⟨![3], fun i ↦ by fin_cases i; simp, by ext i; fin_cases i; norm_num⟩
    · exact ⟨![4], fun i ↦ by fin_cases i; simp, by ext i; fin_cases i; norm_num⟩

/-- Cardinality of `exampleCtrlGrid1D` is `5`. -/
theorem card_exampleCtrlGrid1D : exampleCtrlGrid1D.card = 5 := by
  rw [exampleCtrlGrid1D_def, card_cartesianGrid]
  · simp
  · intro i; fin_cases i; norm_num

end GridsAndInterpolation

/-! ### Joint consistency witness for the standing base assumptions -/

section ConsistencyWitness

private def unitSat (t : ℝ) : ℝ := max (-1) (min 1 t)

private lemma continuous_unitSat : Continuous unitSat :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_unitSat_le_one (t : ℝ) : |unitSat t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma unitSat_eq_self {t : ℝ} (ht : |t| ≤ 1) : unitSat t = t := by
  rw [abs_le] at ht; rw [unitSat, min_eq_right ht.2]; exact max_eq_right ht.1

private lemma unitSat_nonpos_iff {t : ℝ} : unitSat t ≤ 0 ↔ t ≤ 0 := by
  rw [unitSat, max_le_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ht ↦ ⟨by norm_num, (min_le_right 1 t).trans ht⟩⟩
  rcases le_total 1 t with h1 | h1
  · rw [min_eq_left h1] at h; linarith
  · rwa [min_eq_right h1] at h

/-- Joint intended-domain consistency witness: there exists a constrained continuous-state
contracting optimal control problem on `Fin 1 → ℝ` whose feasible initial set is the closed
interval `{ x₀ | |x₀ 0| ≤ 1 }` and which simultaneously satisfies `IsContBoundedProblem`,
`HasUniqueOptimalTraj`, `IsStationaryOptimalPolicy`, and `HasEquilibriumConvergence`. -/
theorem exists_wellPosed_contracting_problem :
    ∃ (fc : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (fa : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      feasibleInitSet fd g fa 0 = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } ∧
      IsContBoundedProblem fc fd g fa ∧ HasUniqueOptimalTraj fc fd g fa 0 ∧
      IsStationaryOptimalPolicy fc fd g fa 0 μStar ∧
      HasEquilibriumConvergence fc fd g fa 0 0 0 := by
  let fc : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x u ↦ unitSat ((x 0) ^ 2 + (u 0) ^ 2)
  let fd : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x u _ ↦ (1 / 2 : ℝ) * unitSat (x 0) + (1 / 2 : ℝ) * unitSat (u 0)
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x u _ ↦ unitSat (max (|x 0| - 1) |u 0|)
  let fa : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ unitSat (x 0)
  let μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  have hfc_cb : IsContBoundedFun2 fc :=
    ⟨continuous_unitSat.comp (by fun_prop : Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (p.1 0) ^ 2 + (p.2 0) ^ 2),
      ⟨1, fun _ _ ↦ by simpa [Real.norm_eq_abs, fc] using abs_unitSat_le_one _⟩⟩
  have hfd_cb : IsContBoundedFun2 fd := by
    refine ⟨continuous_pi fun _ ↦ (continuous_const.mul (continuous_unitSat.comp
        ((continuous_apply 0).comp continuous_fst))).add (continuous_const.mul
        (continuous_unitSat.comp ((continuous_apply 0).comp continuous_snd))),
      ⟨1, fun x u ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_⟩⟩
    rw [Real.norm_eq_abs]
    have hx := abs_unitSat_le_one (x 0); have hu := abs_unitSat_le_one (u 0)
    calc |(1 / 2 : ℝ) * unitSat (x 0) + (1 / 2 : ℝ) * unitSat (u 0)|
        ≤ |(1 / 2 : ℝ) * unitSat (x 0)| + |(1 / 2 : ℝ) * unitSat (u 0)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |unitSat (x 0)| + (1 / 2 : ℝ) * |unitSat (u 0)| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 1 := by linarith
  have hg_cb : IsContBoundedFun2 g :=
    ⟨continuous_pi fun _ ↦ continuous_unitSat.comp
        ((((continuous_apply 0).comp continuous_fst).abs.sub continuous_const).max
          (((continuous_apply 0).comp continuous_snd).abs)),
      ⟨1, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
        simpa [Real.norm_eq_abs, g] using abs_unitSat_le_one _⟩⟩
  have hfa_cb : IsContBoundedFun2 fa :=
    ⟨continuous_unitSat.comp ((continuous_apply 0).comp continuous_fst),
      ⟨1, fun _ _ ↦ by simpa [Real.norm_eq_abs, fa] using abs_unitSat_le_one _⟩⟩
  have hg_iff : ∀ x u, g x u ≤ 0 ↔ |x 0| ≤ 1 ∧ u = 0 := fun x u ↦ by
    refine ⟨fun hle ↦ ?_, fun ⟨hx, hu⟩ _ ↦ ?_⟩
    · obtain ⟨h0, h1⟩ := max_le_iff.mp (unitSat_nonpos_iff.mp (hle 0))
      exact ⟨by linarith, funext fun j ↦ by fin_cases j; exact abs_nonpos_iff.mp h1⟩
    · subst hu; exact unitSat_nonpos_iff.mpr (max_le (by linarith) (by simp))
  have hpow_le : ∀ {a : ℝ}, |a| ≤ 1 → ∀ k : ℕ, |(1 / 2 : ℝ) ^ k * a| ≤ 1 := fun {a} ha k ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    simpa using mul_le_mul (pow_le_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) ha
      (abs_nonneg _) zero_le_one
  have hcl_form : ∀ (x₀ : Fin 1 → ℝ), |x₀ 0| ≤ 1 → ∀ k,
      closedLoopState fd μStar x₀ k = fun _ ↦ (1 / 2 : ℝ) ^ k * x₀ 0 := fun x₀ hx₀ k ↦ by
    induction k with
    | zero => ext j; fin_cases j; simp
    | succ k ih =>
      rw [closedLoopState_succ, ih]; ext j; fin_cases j
      simp only [fd, μStar, Pi.zero_apply, unitSat_eq_self (hpow_le hx₀ k),
        unitSat_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]; ring
  have hcl_tendsto : ∀ (x₀ : Fin 1 → ℝ), |x₀ 0| ≤ 1 →
      Filter.Tendsto (closedLoopState fd μStar x₀) Filter.atTop (nhds 0) := fun x₀ hx₀ ↦ by
    rw [tendsto_pi_nhds]; intro j
    have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * x₀ 0) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const (x₀ 0)
    exact hpow0.congr fun k ↦ (congr_fun (hcl_form x₀ hx₀ k) j).symm
  have hcl_feas : ∀ (x₀ : Fin 1 → ℝ), |x₀ 0| ≤ 1 →
      IsFeasibleTrajFrom fd g fa 0 x₀ (closedLoopState fd μStar x₀)
        (fun k ↦ μStar (closedLoopState fd μStar x₀ k)) := fun x₀ hx₀ ↦ by
    refine ⟨rfl, ⟨fun k ↦ ?_, isDynamicsTrajectory_closedLoopState fd μStar x₀⟩, ?_⟩
    · dsimp only; refine (hg_iff _ _).mpr ⟨?_, rfl⟩
      rw [hcl_form x₀ hx₀ k]; exact hpow_le hx₀ k
    · rw [mem_avgConstraintSet_iff]
      have h0 : fa 0 0 = 0 := by simp [fa, unitSat]
      rw [← h0]; exact hasLongRunAvg_of_tendsto hfa_cb.1 (hcl_tendsto x₀ hx₀) tendsto_const_nhds
  have htraj_eq : ∀ x₀ x u, IsFeasibleTrajFrom fd g fa 0 x₀ x u →
      |x₀ 0| ≤ 1 ∧ x = closedLoopState fd μStar x₀ ∧ u = fun _ ↦ 0 := by
    intro x₀ x u ⟨hx0, ⟨hg_all, hdyn⟩, _⟩
    have hx₀_le : |x₀ 0| ≤ 1 := hx0 ▸ ((hg_iff (x 0) (u 0)).mp (hg_all 0)).1
    have hu_zero : u = fun _ ↦ 0 := funext fun k ↦ ((hg_iff (x k) (u k)).mp (hg_all k)).2
    refine ⟨hx₀_le, funext fun k ↦ ?_, hu_zero⟩
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have hstep : x (k + 1) = fd (x k) (u k) := hdyn k
      rw [hstep, closedLoopState_succ, ih, hu_zero]
  have hF_eq : feasibleInitSet fd g fa 0 = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } := by
    ext x₀; change x₀ ∈ feasibleInitSet fd g fa 0 ↔ |x₀ 0| ≤ 1; rw [mem_feasibleInitSet_iff]
    exact ⟨fun ⟨x, u, h⟩ ↦ (htraj_eq x₀ x u h).1, fun hx₀ ↦ ⟨_, _, hcl_feas x₀ hx₀⟩⟩
  have hcl_opt : ∀ (x₀ : Fin 1 → ℝ), |x₀ 0| ≤ 1 →
      IsOptimalTrajFrom fc fd g fa 0 x₀ (closedLoopState fd μStar x₀)
        (fun k ↦ μStar (closedLoopState fd μStar x₀ k)) 0 := fun x₀ hx₀ ↦ by
    have hfc0 : HasLongRunAvg fc (closedLoopState fd μStar x₀)
        (fun k ↦ μStar (closedLoopState fd μStar x₀ k)) 0 := by
      have h0 : fc 0 0 = 0 := by simp [fc, unitSat]
      rw [← h0]; exact hasLongRunAvg_of_tendsto hfc_cb.1 (hcl_tendsto x₀ hx₀) tendsto_const_nhds
    refine ⟨hcl_feas x₀ hx₀, hfc0, fun x u c hfeas hc ↦ ?_⟩
    obtain ⟨-, rfl, rfl⟩ := htraj_eq x₀ x u hfeas; exact (hc.unique hfc0).ge
  refine ⟨fc, fd, g, fa, μStar, hF_eq, ⟨hfc_cb, hfd_cb, hg_cb, hfa_cb⟩,
    fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_, ?_⟩
  · have hx₀_le : |x₀ 0| ≤ 1 := by rwa [hF_eq] at hx₀
    refine ⟨closedLoopState fd μStar x₀, fun _ ↦ 0, 0, hcl_opt x₀ hx₀_le, fun x' u' _ h' ↦ ?_⟩
    obtain ⟨-, hx', hu'⟩ := htraj_eq x₀ x' u' h'.1; exact ⟨hx', hu'⟩
  · have hx₀_le : |x₀ 0| ≤ 1 := by rwa [hF_eq] at hx₀
    exact ⟨0, hcl_opt x₀ hx₀_le⟩
  · refine ⟨closedLoopState fd μStar, fun _ _ ↦ 0, fun _ ↦ 0, ⟨0, by simp [hF_eq]⟩,
      fun x₀ hx₀ ↦ ?_, ?_⟩
    · have hx₀_le : |x₀ 0| ≤ 1 := by rwa [hF_eq] at hx₀
      exact ⟨hcl_opt x₀ hx₀_le, hcl_tendsto x₀ hx₀_le, tendsto_const_nhds⟩
    · rw [isLyapunovStableOn_iff_supNorm]
      refine fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ hxδ k ↦ ?_⟩
      have hx₀_le : |x₀ 0| ≤ 1 := by rwa [hF_eq] at hx₀
      rw [sub_zero] at hxδ ⊢; rw [hcl_form x₀ hx₀_le k]
      refine ((pi_norm_le_iff_of_nonneg (norm_nonneg x₀)).mpr fun _ ↦ ?_).trans_lt hxδ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc (1 / 2 : ℝ) ^ k * |x₀ 0|
          ≤ 1 * |x₀ 0| :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (abs_nonneg _)
        _ = ‖x₀ 0‖ := by rw [one_mul, Real.norm_eq_abs]
        _ ≤ ‖x₀‖ := norm_le_pi_norm x₀ 0

end ConsistencyWitness

end Papers.arxiv_2104_11093
