module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Behdad Chalaki,
   Andreas A. Malikopoulos, "A Constrained Optimal Control Framework for Vehicle Platoons with
   Delayed Communication", arXiv:2111.08080 (v1), https://arxiv.org/abs/2111.08080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2111_08080.Modeling
public import Papers.arxiv_2111_08080.CubicSpline

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed Communication, Coordination Algorithms, and Highway Benchmark

Formalization of Sections 3.3, 3.4, and 4 (``, ``,
``) of A M Ishtiaque Mahbub, Behdad Chalaki, and Andreas A. Malikopoulos,
*A Constrained Optimal Control Framework for Vehicle Platoons with Delayed Communication*
(`arXiv:2111.08080v1`), under standard Lean axioms.

## Main declarations

- **Communication delay timing and inter-arrival conditions**:
  `worstCasePlanningTime`, `worstCaseCoordinatorUpdateTime`, `worstCaseRequestArrivalTime`,
  `IsBoundedOneWayDelay`, `coordinatorUpdateTime`, `requestArrivalTime`,
  `prop_delayCond_fixed_worst_case`, `prop_delayCond_robust_iff`,
  `prop_delayCond_robust_eq_tau_max_iff`, and `prop_delayCond_variable_delay_counterexample`.
- **Delayed cruising-then-cubic trajectories**:
  `delayedLeaderControl`, `delayedLeaderSpeed`, `delayedLeaderPosition`,
  `delayedFollowerPosition`, everywhere differentiability `hasDerivAt_delayedLeaderPosition`,
  continuity, piecewise double-integrator dynamics, energy minimization
  `delayedLeaderControl_energy_minimizer`, box/boundary feasibility
  `delayedLeader_feasible_of_mem_Icc_primary`, follower feasibility/uniqueness
  `delayedFollower_feasible_of_mem_Icc_primary`, and cruising-window inter-platoon rear-end safety
  (`isInterPlatoonRearEndSafe_delayWindow_of_vel_ge`,
  `isInterPlatoonRearEndSafe_delayWindow_of_margin`).
- **Discrete exit-time search and sequential-loop analysis**:
  `gridCandidate`, `feasibleGridIndices`, `algo2GridSearch?`, termination and grid-optimality
  theorems, end-to-end soundness `algo2GridSearch?_delayedPlatoon_sound`, sequential loop model
  (`advanceWhileUnsafe`, `algo2LateralLoop`), and discrepancy witnesses
  (`algo2_sequential_lateral_invalidation_witness`, `algo2_sequential_unbounded_overflow_witness`).
- **Highway on-ramp benchmark**: Section 4 simulation parameter definitions and the joint
  two-platoon coordination witness `vissim_highway_two_platoon_coordination_witness`.

## Source correspondence

* `main_v1.tex`, Section 3.3 (``):
  - Worst-case and variable one-way communication timing: `worstCasePlanningTime`,
    `worstCaseCoordinatorUpdateTime`, `worstCaseRequestArrivalTime`, `IsBoundedOneWayDelay`,
    `coordinatorUpdateTime`, `requestArrivalTime`.
  - Proposition 2 (``): `prop_delayCond_fixed_worst_case`,
    `prop_delayCond_robust_iff`, and `prop_delayCond_variable_delay_counterexample`.
  - Algorithm 1 (``): `delayedLeaderControl`,
    `delayedLeaderSpeed`, `delayedLeaderPosition`, `delayedFollowerPosition`, and associated
    feasibility, safety, and energy-optimality theorems.
* `main_v1.tex`, Section 3.4 (``):
  - Algorithm 2 (``): `gridCandidate`, `feasibleGridIndices`,
    `algo2GridSearch?`, `algo2GridSearch?_delayedPlatoon_sound`, `advanceWhileUnsafe`,
    `algo2LateralLoop`, and loop discrepancy witnesses.
* `main_v1.tex`, Section 4 (``):
  - Simulation parameters and two-platoon coordination witness:
    `vissimControlZoneLength` through `vissimTauMax`, and
    `vissim_highway_two_platoon_coordination_witness`.

## Formalization Notes

Two discrepancies in `arXiv:2111.08080v1` Sections 3.3–3.4 are formalized with explicit witnesses:
1. In Section 3.3 (``), the proof sets every one-way communication leg to
   `0.5 * τ_max`. When bidirectional round-trip delays vary over `[τ_min, τ_max]` with
   `0 ≤ τ_min < τ_max`, platoon `i`'s trajectory can arrive at `t_i^0 + 1.5 * τ_max` while platoon
   `j`'s request arrives at `t_j^0 + 0.5 * τ_min`, violating accessibility at
   `t_j^0 - t_i^0 = τ_max` (`prop_delayCond_variable_delay_counterexample`). The sharp robust
   condition across all bounded one-way legs is
   `t_j^0 - t_i^0 ≥ (3 / 2) * τ_max - (1 / 2) * τ_min` (`prop_delayCond_robust_iff`).
2. In Section 3.4 (``), the sequential `for`/`while` lateral loop
   increments `t_i^f` without re-checking earlier conflicting platoons or enforcing the upper
   bound `\overline{t}_i^f`. Consequently, clearing a second conflicting platoon `j₂` can move
   `[t_i^f, t_{i,m_i}^f]` into the exclusion window of an earlier platoon `j₁`
   (`algo2_sequential_lateral_invalidation_witness`) or exceed `\overline{t}_i^f`
   (`algo2_sequential_unbounded_overflow_witness`). Checking the joint safety predicate inside
   `algo2GridSearch?` resolves both issues (`algo2GridSearch?_delayedPlatoon_sound`).
-/

@[expose] public section

namespace Papers.arxiv_2111_08080

open MeasureTheory Set
open scoped Topology

/-! ### 1. Communication Delay Timing and Inter-Arrival Conditions -/

/-- Worst-case planning timestamp `t₀ + τ_max`. -/
def worstCasePlanningTime (t₀ τ_max : ℝ) : ℝ := t₀ + τ_max
theorem worstCasePlanningTime_def : worstCasePlanningTime = fun t₀ τ_max => t₀ + τ_max := rfl
@[simp, grind =] theorem worstCasePlanningTime_apply (t₀ τ_max : ℝ) :
    worstCasePlanningTime t₀ τ_max = t₀ + τ_max := rfl

/-- Worst-case coordinator availability timestamp `t₀ + (3 / 2) * τ_max`. -/
noncomputable def worstCaseCoordinatorUpdateTime (t₀ τ_max : ℝ) : ℝ := t₀ + (3 / 2 : ℝ) * τ_max
theorem worstCaseCoordinatorUpdateTime_def :
    worstCaseCoordinatorUpdateTime = fun t₀ τ_max => t₀ + (3 / 2 : ℝ) * τ_max := rfl
@[simp, grind =] theorem worstCaseCoordinatorUpdateTime_apply (t₀ τ_max : ℝ) :
    worstCaseCoordinatorUpdateTime t₀ τ_max = t₀ + (3 / 2 : ℝ) * τ_max := rfl

/-- Worst-case coordinator request arrival timestamp `t₀ + (1 / 2) * τ_max`. -/
noncomputable def worstCaseRequestArrivalTime (t₀ τ_max : ℝ) : ℝ := t₀ + (1 / 2 : ℝ) * τ_max
theorem worstCaseRequestArrivalTime_def :
    worstCaseRequestArrivalTime = fun t₀ τ_max => t₀ + (1 / 2 : ℝ) * τ_max := rfl
@[simp, grind =] theorem worstCaseRequestArrivalTime_apply (t₀ τ_max : ℝ) :
    worstCaseRequestArrivalTime t₀ τ_max = t₀ + (1 / 2 : ℝ) * τ_max := rfl

/-- Symmetric one-way communication leg delay `d ∈ [(1 / 2) * τ_min, (1 / 2) * τ_max]` with
`0 ≤ τ_min`. -/
def IsBoundedOneWayDelay (τ_min τ_max d : ℝ) : Prop :=
  0 ≤ τ_min ∧ (1 / 2 : ℝ) * τ_min ≤ d ∧ d ≤ (1 / 2 : ℝ) * τ_max
theorem isBoundedOneWayDelay_def (τ_min τ_max d : ℝ) :
    IsBoundedOneWayDelay τ_min τ_max d =
      (0 ≤ τ_min ∧ (1 / 2 : ℝ) * τ_min ≤ d ∧ d ≤ (1 / 2 : ℝ) * τ_max) := rfl
@[simp, grind =] theorem isBoundedOneWayDelay_iff (τ_min τ_max d : ℝ) :
    IsBoundedOneWayDelay τ_min τ_max d ↔
      0 ≤ τ_min ∧ (1 / 2 : ℝ) * τ_min ≤ d ∧ d ≤ (1 / 2 : ℝ) * τ_max := Iff.rfl

theorem isBoundedDelay_add_of_oneWay {τ_min τ_max d₁ d₂ : ℝ}
    (h₁ : IsBoundedOneWayDelay τ_min τ_max d₁) (h₂ : IsBoundedOneWayDelay τ_min τ_max d₂) :
    IsBoundedDelay τ_min τ_max (d₁ + d₂) := by
  rw [isBoundedOneWayDelay_iff] at h₁ h₂; rw [isBoundedDelay_iff]
  exact ⟨h₁.1, by linarith, by linarith⟩

theorem isBoundedDelay_iff_half_oneWay (τ_min τ_max τ : ℝ) :
    IsBoundedDelay τ_min τ_max τ ↔ IsBoundedOneWayDelay τ_min τ_max ((1 / 2 : ℝ) * τ) := by
  rw [isBoundedDelay_iff, isBoundedOneWayDelay_iff]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, by linarith, by linarith⟩

/-- Actual coordinator availability timestamp `t_i_0 + τ_max + d_up_i`. -/
def coordinatorUpdateTime (t_i_0 τ_max d_up_i : ℝ) : ℝ := t_i_0 + τ_max + d_up_i
theorem coordinatorUpdateTime_def :
    coordinatorUpdateTime = fun t_i_0 τ_max d_up_i => t_i_0 + τ_max + d_up_i := rfl
@[simp, grind =] theorem coordinatorUpdateTime_apply (t_i_0 τ_max d_up_i : ℝ) :
    coordinatorUpdateTime t_i_0 τ_max d_up_i = t_i_0 + τ_max + d_up_i := rfl

/-- Actual coordinator request arrival timestamp `t_j_0 + d_req_j`. -/
def requestArrivalTime (t_j_0 d_req_j : ℝ) : ℝ := t_j_0 + d_req_j
theorem requestArrivalTime_def : requestArrivalTime = fun t_j_0 d_req_j => t_j_0 + d_req_j := rfl
@[simp, grind =] theorem requestArrivalTime_apply (t_j_0 d_req_j : ℝ) :
    requestArrivalTime t_j_0 d_req_j = t_j_0 + d_req_j := rfl

theorem coordinatorUpdateTime_worstCase (t_i_0 τ_max : ℝ) :
    coordinatorUpdateTime t_i_0 τ_max ((1 / 2 : ℝ) * τ_max) =
      worstCaseCoordinatorUpdateTime t_i_0 τ_max := by
  rw [coordinatorUpdateTime_apply, worstCaseCoordinatorUpdateTime_apply]; ring

theorem requestArrivalTime_worstCase (t_j_0 τ_max : ℝ) :
    requestArrivalTime t_j_0 ((1 / 2 : ℝ) * τ_max) =
      worstCaseRequestArrivalTime t_j_0 τ_max := rfl

/-- Under fixed worst-case leg delays `0.5 * τ_max`, platoon `i`'s trajectory is available upon
platoon `j`'s request arrival if and only if `t_j_0 - t_i_0 ≥ τ_max`. -/
theorem prop_delayCond_fixed_worst_case (t_i_0 t_j_0 τ_max : ℝ) :
    worstCaseCoordinatorUpdateTime t_i_0 τ_max ≤ worstCaseRequestArrivalTime t_j_0 τ_max ↔
      τ_max ≤ t_j_0 - t_i_0 := by
  rw [worstCaseCoordinatorUpdateTime_apply, worstCaseRequestArrivalTime_apply]
  constructor <;> intro h <;> linarith

/-- **Exact robust inter-arrival delay condition.** Across all symmetric one-way leg delays in
`[(1 / 2) * τ_min, (1 / 2) * τ_max]`, platoon `i`'s trajectory arrives at the coordinator no later
than platoon `j`'s request iff `t_j_0 - t_i_0 ≥ (3 / 2) * τ_max - (1 / 2) * τ_min`. -/
theorem prop_delayCond_robust_iff {τ_min τ_max : ℝ} (h_nn : 0 ≤ τ_min) (h_le : τ_min ≤ τ_max)
    (t_i_0 t_j_0 : ℝ) :
    (∀ d_up_i d_req_j,
      IsBoundedOneWayDelay τ_min τ_max d_up_i →
      IsBoundedOneWayDelay τ_min τ_max d_req_j →
      coordinatorUpdateTime t_i_0 τ_max d_up_i ≤ requestArrivalTime t_j_0 d_req_j) ↔
      (3 / 2 : ℝ) * τ_max - (1 / 2 : ℝ) * τ_min ≤ t_j_0 - t_i_0 := by
  constructor
  · intro hall
    have hmax : IsBoundedOneWayDelay τ_min τ_max ((1 / 2 : ℝ) * τ_max) := by
      rw [isBoundedOneWayDelay_iff]; exact ⟨h_nn, by linarith, le_rfl⟩
    have hmin : IsBoundedOneWayDelay τ_min τ_max ((1 / 2 : ℝ) * τ_min) := by
      rw [isBoundedOneWayDelay_iff]; exact ⟨h_nn, le_rfl, by linarith⟩
    have hspec := hall ((1 / 2 : ℝ) * τ_max) ((1 / 2 : ℝ) * τ_min) hmax hmin
    rw [coordinatorUpdateTime_apply, requestArrivalTime_apply] at hspec; linarith
  · intro hgap d_up_i d_req_j hup hreq
    rw [isBoundedOneWayDelay_iff] at hup hreq
    rw [coordinatorUpdateTime_apply, requestArrivalTime_apply]; linarith

theorem prop_delayCond_robust_eq_tau_max_iff (τ_min τ_max : ℝ) :
    (3 / 2 : ℝ) * τ_max - (1 / 2 : ℝ) * τ_min ≤ τ_max ↔ τ_max ≤ τ_min := by
  constructor <;> intro h <;> linarith

/-- **Counterexample for variable delays in `[τ_min, τ_max]` with `τ_min < τ_max`.** Even with
`t_j_0 - t_i_0 = τ_max > 0`, worst-case legs on platoon `i` and minimum legs on platoon `j`
violate accessibility under both `t_i_0 + τ_max` and `t_i_0 + d_req_i + d_resp_i` planning. -/
theorem prop_delayCond_variable_delay_counterexample {τ_min τ_max : ℝ}
    (h_nn : 0 ≤ τ_min) (h_lt : τ_min < τ_max) (t_i_0 : ℝ) :
    let t_j_0 := t_i_0 + τ_max
    t_i_0 < t_j_0 ∧ τ_max ≤ t_j_0 - t_i_0 ∧
      ∃ d_req_i d_resp_i d_up_i d_req_j : ℝ,
        IsBoundedOneWayDelay τ_min τ_max d_req_i ∧
        IsBoundedOneWayDelay τ_min τ_max d_resp_i ∧
        IsBoundedOneWayDelay τ_min τ_max d_up_i ∧
        IsBoundedOneWayDelay τ_min τ_max d_req_j ∧
        IsBoundedDelay τ_min τ_max (d_req_i + d_resp_i) ∧
        IsBoundedDelay τ_min τ_max (d_req_j + d_req_j) ∧
        requestArrivalTime t_j_0 d_req_j < coordinatorUpdateTime t_i_0 τ_max d_up_i ∧
        requestArrivalTime t_j_0 d_req_j < t_i_0 + d_req_i + d_resp_i + d_up_i := by
  intro t_j_0
  have hτ_pos : 0 < τ_max := lt_of_le_of_lt h_nn h_lt
  have hmax : IsBoundedOneWayDelay τ_min τ_max ((1 / 2 : ℝ) * τ_max) := by
    rw [isBoundedOneWayDelay_iff]; exact ⟨h_nn, by linarith, le_rfl⟩
  have hmin : IsBoundedOneWayDelay τ_min τ_max ((1 / 2 : ℝ) * τ_min) := by
    rw [isBoundedOneWayDelay_iff]; exact ⟨h_nn, le_rfl, by linarith⟩
  refine ⟨by linarith, by linarith, (1 / 2 : ℝ) * τ_max, (1 / 2 : ℝ) * τ_max,
    (1 / 2 : ℝ) * τ_max, (1 / 2 : ℝ) * τ_min, hmax, hmax, hmax, hmin,
    isBoundedDelay_add_of_oneWay hmax hmax, isBoundedDelay_add_of_oneWay hmin hmin, ?_, ?_⟩
  · rw [requestArrivalTime_apply, coordinatorUpdateTime_apply]; dsimp [t_j_0]; linarith
  · rw [requestArrivalTime_apply]; dsimp [t_j_0]; linarith

/-! ### 2. Delayed Cruising-Then-Cubic Trajectory (Section 3.3 & Algorithm 1) -/

/-- Composite delayed leader control: cruises (`u = 0`) on `t < t₀ + τ_max`, then
`cubicControl φ`. -/
noncomputable def delayedLeaderControl (t₀ τ_max : ℝ) (φ : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  if t < t₀ + τ_max then 0 else cubicControl φ t
theorem delayedLeaderControl_def :
    delayedLeaderControl = fun t₀ τ_max φ t => if t < t₀ + τ_max then 0 else cubicControl φ t :=
  rfl
@[simp, grind =] theorem delayedLeaderControl_apply (t₀ τ_max : ℝ) (φ : Fin 4 → ℝ) (t : ℝ) :
    delayedLeaderControl t₀ τ_max φ t = if t < t₀ + τ_max then 0 else cubicControl φ t := rfl

/-- Composite delayed leader speed: `v₀` on `t < t₀ + τ_max`, then `cubicSpeed φ`. -/
noncomputable def delayedLeaderSpeed (t₀ τ_max v₀ : ℝ) (φ : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  if t < t₀ + τ_max then v₀ else cubicSpeed φ t
theorem delayedLeaderSpeed_def :
    delayedLeaderSpeed = fun t₀ τ_max v₀ φ t => if t < t₀ + τ_max then v₀ else cubicSpeed φ t :=
  rfl
@[simp, grind =] theorem delayedLeaderSpeed_apply (t₀ τ_max v₀ : ℝ) (φ : Fin 4 → ℝ) (t : ℝ) :
    delayedLeaderSpeed t₀ τ_max v₀ φ t = if t < t₀ + τ_max then v₀ else cubicSpeed φ t := rfl

/-- Composite delayed leader position: `p₀ + v₀ * (t - t₀)` on `t < t₀ + τ_max`, then
`cubicPosition φ`. -/
noncomputable def delayedLeaderPosition (t₀ τ_max p₀ v₀ : ℝ) (φ : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  if t < t₀ + τ_max then p₀ + v₀ * (t - t₀) else cubicPosition φ t
theorem delayedLeaderPosition_def :
    delayedLeaderPosition = fun t₀ τ_max p₀ v₀ φ t =>
      if t < t₀ + τ_max then p₀ + v₀ * (t - t₀) else cubicPosition φ t := rfl
@[simp, grind =] theorem delayedLeaderPosition_apply (t₀ τ_max p₀ v₀ : ℝ) (φ : Fin 4 → ℝ)
    (t : ℝ) :
    delayedLeaderPosition t₀ τ_max p₀ v₀ φ t =
      if t < t₀ + τ_max then p₀ + v₀ * (t - t₀) else cubicPosition φ t := rfl

/-- Composite follower position for vehicle index `j` tracking the delayed leader at spacing
`Δ + l_c`. -/
noncomputable def delayedFollowerPosition (t₀ τ_max p₀ v₀ Δ l_c : ℝ) (φ : Fin 4 → ℝ) (j : ℕ)
    (t : ℝ) : ℝ :=
  delayedLeaderPosition t₀ τ_max p₀ v₀ φ t - (j : ℝ) * (Δ + l_c)
theorem delayedFollowerPosition_def :
    delayedFollowerPosition = fun t₀ τ_max p₀ v₀ Δ l_c φ (j : ℕ) t =>
      delayedLeaderPosition t₀ τ_max p₀ v₀ φ t - (j : ℝ) * (Δ + l_c) := rfl
@[simp, grind =] theorem delayedFollowerPosition_apply (t₀ τ_max p₀ v₀ Δ l_c : ℝ) (φ : Fin 4 → ℝ)
    (j : ℕ) (t : ℝ) :
    delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ j t =
      delayedLeaderPosition t₀ τ_max p₀ v₀ φ t - (j : ℝ) * (Δ + l_c) := rfl
theorem delayedFollowerPosition_zero (t₀ τ_max p₀ v₀ Δ l_c : ℝ) (φ : Fin 4 → ℝ)
    (t : ℝ) :
    delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ 0 t =
      delayedLeaderPosition t₀ τ_max p₀ v₀ φ t := by simp

theorem delayedLeaderControl_of_lt {t₀ τ_max : ℝ} (φ : Fin 4 → ℝ) {t : ℝ} (ht : t < t₀ + τ_max) :
    delayedLeaderControl t₀ τ_max φ t = 0 := by
  rw [delayedLeaderControl_apply, ite_eq_left_iff]; exact fun h => absurd ht h

theorem delayedLeaderControl_of_ge {t₀ τ_max : ℝ} (φ : Fin 4 → ℝ) {t : ℝ} (ht : t₀ + τ_max ≤ t) :
    delayedLeaderControl t₀ τ_max φ t = cubicControl φ t := by
  rw [delayedLeaderControl_apply, ite_eq_right_iff]; exact fun h => absurd h (not_lt_of_ge ht)

theorem delayedLeaderSpeed_of_ge {t₀ τ_max v₀ : ℝ} (φ : Fin 4 → ℝ) {t : ℝ}
    (ht : t₀ + τ_max ≤ t) : delayedLeaderSpeed t₀ τ_max v₀ φ t = cubicSpeed φ t := by
  rw [delayedLeaderSpeed_apply, ite_eq_right_iff]; exact fun h => absurd h (not_lt_of_ge ht)

theorem delayedLeaderPosition_of_ge {t₀ τ_max p₀ v₀ : ℝ} (φ : Fin 4 → ℝ) {t : ℝ}
    (ht : t₀ + τ_max ≤ t) : delayedLeaderPosition t₀ τ_max p₀ v₀ φ t = cubicPosition φ t := by
  rw [delayedLeaderPosition_apply, ite_eq_right_iff]; exact fun h => absurd h (not_lt_of_ge ht)

theorem delayedLeaderSpeed_of_le {t₀ τ_max v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hv : cubicSpeed φ (t₀ + τ_max) = v₀) {t : ℝ} (ht : t ≤ t₀ + τ_max) :
    delayedLeaderSpeed t₀ τ_max v₀ φ t = v₀ := by
  rw [delayedLeaderSpeed_apply]; split_ifs with hlt
  · rfl
  · rw [le_antisymm ht (not_lt.mp hlt), hv]

theorem delayedLeaderPosition_of_le {t₀ τ_max p₀ v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max) {t : ℝ} (ht : t ≤ t₀ + τ_max) :
    delayedLeaderPosition t₀ τ_max p₀ v₀ φ t = p₀ + v₀ * (t - t₀) := by
  rw [delayedLeaderPosition_apply]; split_ifs with hlt
  · rfl
  · rw [le_antisymm ht (not_lt.mp hlt), hp]; ring

/-- The composite delayed leader position has derivative `delayedLeaderSpeed` at **every** `t : ℝ`
(including `t₀ + τ_max`) whenever the cubic piece matches position and speed at `t₀ + τ_max`. -/
theorem hasDerivAt_delayedLeaderPosition {t₀ τ_max p₀ v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max)
    (hv : cubicSpeed φ (t₀ + τ_max) = v₀) (t : ℝ) :
    HasDerivAt (delayedLeaderPosition t₀ τ_max p₀ v₀ φ)
      (delayedLeaderSpeed t₀ τ_max v₀ φ t) t := by
  rcases lt_trichotomy t (t₀ + τ_max) with hlt | heq | hgt
  · have hderiv_aff : HasDerivAt (fun s => p₀ + v₀ * (s - t₀)) v₀ t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul v₀).const_add p₀
    have hev : delayedLeaderPosition t₀ τ_max p₀ v₀ φ =ᶠ[𝓝 t] fun s => p₀ + v₀ * (s - t₀) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs =>
        delayedLeaderPosition_of_le hp (le_of_lt hs)
    rw [delayedLeaderSpeed_of_le hv (le_of_lt hlt)]
    exact hderiv_aff.congr_of_eventuallyEq hev
  · subst heq
    have hderiv_aff : HasDerivAt (fun s => p₀ + v₀ * (s - t₀)) v₀ (t₀ + τ_max) := by
      simpa using (((hasDerivAt_id (t₀ + τ_max)).sub_const t₀).const_mul v₀).const_add p₀
    have hleft : HasDerivWithinAt (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) v₀
        (Iic (t₀ + τ_max)) (t₀ + τ_max) :=
      (hderiv_aff.hasDerivWithinAt (s := Iic (t₀ + τ_max))).congr_of_mem
        (fun s hs => delayedLeaderPosition_of_le hp hs) (le_rfl : t₀ + τ_max ≤ t₀ + τ_max)
    have hright : HasDerivWithinAt (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) v₀
        (Ici (t₀ + τ_max)) (t₀ + τ_max) := by
      have hc := (hasDerivAt_cubicPosition φ (t₀ + τ_max)).hasDerivWithinAt (s := Ici (t₀ + τ_max))
      rw [hv] at hc
      exact hc.congr_of_mem (fun s hs => delayedLeaderPosition_of_ge φ hs)
        (le_rfl : t₀ + τ_max ≤ t₀ + τ_max)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    rwa [delayedLeaderSpeed_of_ge φ le_rfl, hv]
  · have hev : delayedLeaderPosition t₀ τ_max p₀ v₀ φ =ᶠ[𝓝 t] cubicPosition φ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs =>
        delayedLeaderPosition_of_ge φ (le_of_lt hs)
    rw [delayedLeaderSpeed_of_ge φ (le_of_lt hgt)]
    exact (hasDerivAt_cubicPosition φ t).congr_of_eventuallyEq hev

theorem continuous_delayedLeaderPosition {t₀ τ_max p₀ v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max)
    (hv : cubicSpeed φ (t₀ + τ_max) = v₀) :
    Continuous (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_delayedLeaderPosition hp hv t).continuousAt

theorem continuous_delayedLeaderSpeed {t₀ τ_max v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hv : cubicSpeed φ (t₀ + τ_max) = v₀) : Continuous (delayedLeaderSpeed t₀ τ_max v₀ φ) := by
  have heq : delayedLeaderSpeed t₀ τ_max v₀ φ =
      fun t => if t ≤ t₀ + τ_max then v₀ else cubicSpeed φ t := by
    ext t; by_cases hle : t ≤ t₀ + τ_max
    · rw [delayedLeaderSpeed_of_le hv hle]; exact (ite_eq_left_iff.mpr fun h => absurd hle h).symm
    · rw [delayedLeaderSpeed_of_ge φ (le_of_not_ge hle)]
      exact (ite_eq_right_iff.mpr fun h => absurd h hle).symm
  rw [heq]
  exact continuous_const.if_le (continuous_cubicSpeed φ) continuous_id continuous_const
    fun t ht => by rw [ht, hv]

theorem hasDerivAt_delayedLeaderSpeed_of_ne {t₀ τ_max v₀ : ℝ} (φ : Fin 4 → ℝ) {t : ℝ}
    (ht : t ≠ t₀ + τ_max) :
    HasDerivAt (delayedLeaderSpeed t₀ τ_max v₀ φ) (delayedLeaderControl t₀ τ_max φ t) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : delayedLeaderSpeed t₀ τ_max v₀ φ =ᶠ[𝓝 t] fun _ => v₀ :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => by
        rw [delayedLeaderSpeed_apply, ite_eq_left_iff]; exact fun h => absurd hs h
    rw [delayedLeaderControl_of_lt φ hlt]
    exact (hasDerivAt_const t v₀).congr_of_eventuallyEq hev
  · have hev : delayedLeaderSpeed t₀ τ_max v₀ φ =ᶠ[𝓝 t] cubicSpeed φ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs =>
        delayedLeaderSpeed_of_ge φ (le_of_lt hs)
    rw [delayedLeaderControl_of_ge φ (le_of_lt hgt)]
    exact (hasDerivAt_cubicSpeed φ t).congr_of_eventuallyEq hev

theorem isDoubleIntegratorOn_delayedLeader_ne {t₀ τ_max p₀ v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max) (hv : cubicSpeed φ (t₀ + τ_max) = v₀) :
    IsDoubleIntegratorOn (delayedLeaderPosition t₀ τ_max p₀ v₀ φ)
      (delayedLeaderSpeed t₀ τ_max v₀ φ) (delayedLeaderControl t₀ τ_max φ)
      {t | t ≠ t₀ + τ_max} :=
  fun t ht => ⟨hasDerivAt_delayedLeaderPosition hp hv t, hasDerivAt_delayedLeaderSpeed_of_ne φ ht⟩

theorem isDoubleIntegratorOn_delayedLeader_Iio {t₀ τ_max p₀ v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max) (hv : cubicSpeed φ (t₀ + τ_max) = v₀) :
    IsDoubleIntegratorOn (delayedLeaderPosition t₀ τ_max p₀ v₀ φ)
      (delayedLeaderSpeed t₀ τ_max v₀ φ) (delayedLeaderControl t₀ τ_max φ) (Iio (t₀ + τ_max)) :=
  (isDoubleIntegratorOn_delayedLeader_ne hp hv).mono fun _ ht => ne_of_lt ht

theorem isDoubleIntegratorOn_delayedLeader_Ioi {t₀ τ_max p₀ v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max) (hv : cubicSpeed φ (t₀ + τ_max) = v₀) :
    IsDoubleIntegratorOn (delayedLeaderPosition t₀ τ_max p₀ v₀ φ)
      (delayedLeaderSpeed t₀ τ_max v₀ φ) (delayedLeaderControl t₀ τ_max φ) (Ioi (t₀ + τ_max)) :=
  (isDoubleIntegratorOn_delayedLeader_ne hp hv).mono fun _ ht => ne_of_gt ht

theorem isDoubleIntegratorOn_delayedLeader_Ioo_diff {t₀ t_f τ_max p₀ v₀ : ℝ} {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max) (hv : cubicSpeed φ (t₀ + τ_max) = v₀) :
    IsDoubleIntegratorOn (delayedLeaderPosition t₀ τ_max p₀ v₀ φ)
      (delayedLeaderSpeed t₀ τ_max v₀ φ) (delayedLeaderControl t₀ τ_max φ)
      (Ioo t₀ t_f \ ({t₀ + τ_max} : Finset ℝ)) :=
  (isDoubleIntegratorOn_delayedLeader_ne hp hv).mono fun _ ht => by
    simpa [Set.mem_sdiff, Finset.mem_coe, Finset.mem_singleton] using ht.2

/-! #### Specialization to Optimal Delayed Planning at `t₀ + τ_max` -/

theorem delayedLeaderPosition_optimal_plan (t₀ t_f τ_max p₀ p_f v₀ : ℝ) :
    delayedLeaderPosition t₀ τ_max p₀ v₀
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀) (t₀ + τ_max) =
      p₀ + v₀ * τ_max := by
  rw [delayedLeaderPosition_of_ge _ le_rfl, cubicPosition_optimalLeaderCoeffs_entry]

theorem delayedLeaderSpeed_optimal_plan (t₀ t_f τ_max p₀ p_f v₀ : ℝ) :
    delayedLeaderSpeed t₀ τ_max v₀
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀) (t₀ + τ_max) = v₀ := by
  rw [delayedLeaderSpeed_of_ge _ le_rfl, cubicSpeed_optimalLeaderCoeffs_entry]

theorem delayedLeaderPosition_optimal_entry {t₀ τ_max : ℝ} (hτ : 0 ≤ τ_max) (t_f p₀ p_f v₀ : ℝ) :
    delayedLeaderPosition t₀ τ_max p₀ v₀
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀) t₀ = p₀ := by
  rw [delayedLeaderPosition_of_le (cubicPosition_optimalLeaderCoeffs_entry _ _ _ _ _)
    (by linarith)]; ring

theorem delayedLeaderSpeed_optimal_entry {t₀ τ_max : ℝ} (hτ : 0 ≤ τ_max) (t_f p₀ p_f v₀ : ℝ) :
    delayedLeaderSpeed t₀ τ_max v₀
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀) t₀ = v₀ :=
  delayedLeaderSpeed_of_le (cubicSpeed_optimalLeaderCoeffs_entry _ _ _ _ _) (by linarith)

theorem delayedLeaderPosition_optimal_exit {t₀ t_f τ_max : ℝ} (ht : t₀ + τ_max < t_f)
    (p₀ p_f v₀ : ℝ) :
    delayedLeaderPosition t₀ τ_max p₀ v₀
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀) t_f = p_f := by
  rw [delayedLeaderPosition_of_ge _ ht.le, cubicPosition_optimalLeaderCoeffs_exit ht]

theorem delayedLeaderControl_optimal_exit {t₀ t_f τ_max : ℝ} (ht : t₀ + τ_max ≤ t_f)
    (p₀ p_f v₀ : ℝ) :
    delayedLeaderControl t₀ τ_max
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀) t_f = 0 := by
  rw [delayedLeaderControl_of_ge _ ht, cubicControl_optimalLeaderCoeffs_exit]

theorem hasDerivAt_delayedLeaderPosition_optimal (t₀ t_f τ_max p₀ p_f v₀ t : ℝ) :
    HasDerivAt
      (delayedLeaderPosition t₀ τ_max p₀ v₀
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀))
      (delayedLeaderSpeed t₀ τ_max v₀
        (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀) t) t :=
  hasDerivAt_delayedLeaderPosition (cubicPosition_optimalLeaderCoeffs_entry _ _ _ _ _)
    (cubicSpeed_optimalLeaderCoeffs_entry _ _ _ _ _) t

theorem continuous_delayedLeaderPosition_optimal (t₀ t_f τ_max p₀ p_f v₀ : ℝ) :
    Continuous (delayedLeaderPosition t₀ τ_max p₀ v₀
      (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀)) :=
  continuous_delayedLeaderPosition (cubicPosition_optimalLeaderCoeffs_entry _ _ _ _ _)
    (cubicSpeed_optimalLeaderCoeffs_entry _ _ _ _ _)

theorem continuous_delayedLeaderSpeed_optimal (t₀ t_f τ_max p₀ p_f v₀ : ℝ) :
    Continuous (delayedLeaderSpeed t₀ τ_max v₀
      (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀)) :=
  continuous_delayedLeaderSpeed (cubicSpeed_optimalLeaderCoeffs_entry _ _ _ _ _)

/-! #### Cruising-Then-Cubic Energy Optimality -/

theorem doubleIntegratorEnergy_delayedLeaderControl {t₀ t_f τ_max : ℝ} (hτ : 0 ≤ τ_max)
    (ht : t₀ + τ_max ≤ t_f) (φ : Fin 4 → ℝ) :
    doubleIntegratorEnergy t₀ t_f (delayedLeaderControl t₀ τ_max φ) =
      doubleIntegratorEnergy (t₀ + τ_max) t_f (cubicControl φ) := by
  rw [doubleIntegratorEnergy_apply, doubleIntegratorEnergy_apply]
  have hae1 : (fun t => (1 / 2 : ℝ) * (delayedLeaderControl t₀ τ_max φ t) ^ 2) =ᵐ[
      volume.restrict (uIoc t₀ (t₀ + τ_max))] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (t₀ + τ_max)),
      ae_restrict_mem measurableSet_uIoc] with t hne ht_mem
    rw [uIoc_of_le (by linarith)] at ht_mem
    rw [delayedLeaderControl_of_lt φ (lt_of_le_of_ne ht_mem.2 hne)]; norm_num
  have hint1 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * (delayedLeaderControl t₀ τ_max φ t) ^ 2)
      volume t₀ (t₀ + τ_max) := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae1.symm
  have hae2 : (fun t => (1 / 2 : ℝ) * (delayedLeaderControl t₀ τ_max φ t) ^ 2) =ᵐ[
      volume.restrict (uIoc (t₀ + τ_max) t_f)]
      (fun t => (1 / 2 : ℝ) * (cubicControl φ t) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht_mem
    rw [uIoc_of_le ht] at ht_mem; rw [delayedLeaderControl_of_ge φ ht_mem.1.le]
  have hint2 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * (delayedLeaderControl t₀ τ_max φ t) ^ 2)
      volume (t₀ + τ_max) t_f :=
    (((continuous_cubicControl φ).pow 2).const_mul (1 / 2 : ℝ)
      |>.intervalIntegrable (t₀ + τ_max) t_f).congr_ae hae2.symm
  have hzero : ∫ t in t₀..(t₀ + τ_max),
      (1 / 2 : ℝ) * (delayedLeaderControl t₀ τ_max φ t) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict hae1]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hzero, zero_add,
    intervalIntegral.integral_congr_ae_restrict hae2]

/-- **Delayed cruising-then-cubic energy optimality.** Among all piecewise-differentiable
double-integrator trajectories `(p, v, u)` on `[t₀, t_f]` that cruise (`u = 0`) on
`[t₀, t₀ + τ_max)` with entry state `(p₀, v₀)` and exit position `p_f`, the delayed optimal
policy minimizes `doubleIntegratorEnergy t₀ t_f`. -/
theorem delayedLeaderControl_energy_minimizer {t₀ t_f τ_max p₀ p_f v₀ : ℝ}
    (hτ : 0 ≤ τ_max) (ht : t₀ + τ_max < t_f)
    {p v u : ℝ → ℝ} (hp₀ : p t₀ = p₀) (hv₀ : v t₀ = v₀) (hp_f : p t_f = p_f)
    (hp_cont : ContinuousOn p (Icc t₀ t_f)) (hv_cont : ContinuousOn v (Icc t₀ t_f))
    (hu_int : IntervalIntegrable u volume t₀ t_f)
    (hu_sq_int : IntervalIntegrable (fun t => (u t) ^ 2) volume t₀ t_f) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t)
    (hcruise : ∀ t ∈ Ico t₀ (t₀ + τ_max), u t = 0) :
    doubleIntegratorEnergy t₀ t_f
        (delayedLeaderControl t₀ τ_max
          (optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀)) ≤
      doubleIntegratorEnergy t₀ t_f u := by
  have hIcc1 : Icc t₀ (t₀ + τ_max) ⊆ Icc t₀ t_f := Icc_subset_Icc_right ht.le
  have hIcc2 : Icc (t₀ + τ_max) t_f ⊆ Icc t₀ t_f := Icc_subset_Icc_left (by linarith)
  have hv_on : ∀ t ∈ Icc t₀ (t₀ + τ_max), v t = v₀ := fun t ht_mem => by
    have hsub : Icc t₀ t ⊆ Icc t₀ (t₀ + τ_max) := Icc_subset_Icc_right ht_mem.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      (by rw [uIcc_of_le ht_mem.1]; exact hv_cont.mono (hsub.trans hIcc1))
      (fun s hs => by
        rw [min_eq_left ht_mem.1, max_eq_right ht_mem.1] at hs
        exact (hderiv s ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 (ht_mem.2.trans ht.le)⟩, hs.2⟩).2)
      (hu_int.mono_set (by
        rw [uIcc_of_le ht_mem.1, uIcc_of_le (by linarith)]; exact hsub.trans hIcc1))
    have hae_u : u =ᵐ[volume.restrict (uIoc t₀ t)] (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_of_ae (volume.ae_ne t),
        ae_restrict_mem measurableSet_uIoc] with s hne hs_mem
      rw [uIoc_of_le ht_mem.1] at hs_mem
      exact hcruise s ⟨hs_mem.1.le, (lt_of_le_of_ne hs_mem.2 hne).trans_le ht_mem.2⟩
    have hint_zero : ∫ s in t₀..t, u s = 0 := by
      rw [intervalIntegral.integral_congr_ae_restrict hae_u]; simp
    linarith
  have hv_plan : v (t₀ + τ_max) = v₀ := hv_on (t₀ + τ_max) ⟨by linarith, le_rfl⟩
  have hp_plan : p (t₀ + τ_max) = p₀ + v₀ * τ_max := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      (by rw [uIcc_of_le (by linarith)]; exact hp_cont.mono hIcc1)
      (fun s hs => by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
        exact (hderiv s ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.le⟩, hs.2⟩).1)
      ((hv_cont.mono hIcc1).intervalIntegrable_of_Icc (by linarith))
    have hae_v : v =ᵐ[volume.restrict (uIoc t₀ (t₀ + τ_max))] (fun _ => v₀) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs_mem
      rw [uIoc_of_le (by linarith)] at hs_mem; exact hv_on s ⟨hs_mem.1.le, hs_mem.2⟩
    rw [intervalIntegral.integral_congr_ae_restrict hae_v, intervalIntegral.integral_const,
      smul_eq_mul] at hftc
    linarith
  have hmin2 := optimalLeaderCoeffs_energy_minimizer ht hp_plan hv_plan hp_f
    (hp_cont.mono hIcc2) (hv_cont.mono hIcc2)
    (hu_int.mono_set (by rw [uIcc_of_le ht.le, uIcc_of_le (by linarith)]; exact hIcc2))
    (hu_sq_int.mono_set (by rw [uIcc_of_le ht.le, uIcc_of_le (by linarith)]; exact hIcc2))
    fun t ht_mem => hderiv t ⟨⟨by linarith [ht_mem.1.1], ht_mem.1.2⟩, ht_mem.2⟩
  rw [doubleIntegratorEnergy_delayedLeaderControl hτ ht.le]
  have hint_sq1 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * (u t) ^ 2) volume t₀ (t₀ + τ_max) :=
    (hu_sq_int.const_mul (1 / 2 : ℝ)).mono_set
      (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact hIcc1)
  have hint_sq2 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * (u t) ^ 2) volume (t₀ + τ_max) t_f :=
    (hu_sq_int.const_mul (1 / 2 : ℝ)).mono_set
      (by rw [uIcc_of_le ht.le, uIcc_of_le (by linarith)]; exact hIcc2)
  have hnonneg1 : 0 ≤ doubleIntegratorEnergy t₀ (t₀ + τ_max) u := by
    rw [doubleIntegratorEnergy_apply]
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have hsplit : doubleIntegratorEnergy t₀ t_f u =
      doubleIntegratorEnergy t₀ (t₀ + τ_max) u + doubleIntegratorEnergy (t₀ + τ_max) t_f u := by
    simp only [doubleIntegratorEnergy_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals hint_sq1 hint_sq2).symm
  linarith

/-! #### Box Feasibility, Boundary Conditions, Followers, and Cruising Rear-End Safety -/

theorem delayedCruisingExitTime_mem_Icc_primary
    {t₀ τ_max p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : v₀ * τ_max < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    t₀ + (p_f - p₀) / v₀ ∈
      Icc (minFeasibleExitTime (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_max u_max)
        (maxFeasibleExitTimePrimary (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_min u_min) := by
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le hv_min hv₀_min
  have hrem : 0 < p_f - (p₀ + v₀ * τ_max) := by linarith
  have hcruise := cruisingExitTime_mem_Icc_primary (t₀ := t₀ + τ_max) hrem hv_min hv₀_min
    hv₀_max hu_min hu_max
  have heq : (t₀ + τ_max) + (p_f - (p₀ + v₀ * τ_max)) / v₀ = t₀ + (p_f - p₀) / v₀ := by
    field_simp [hv₀_pos.ne']; ring
  rwa [← heq]

/-- **Full delayed-leader state, control, and boundary feasibility** for every `t_f` in the
delayed primary exit-time interval `[minFeasibleExitTime, maxFeasibleExitTimePrimary]`. -/
theorem delayedLeader_feasible_of_mem_Icc_primary
    {t₀ t_f τ_max p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (hτ : 0 ≤ τ_max) (hL : v₀ * τ_max < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈
      Icc (minFeasibleExitTime (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_max u_max)
        (maxFeasibleExitTimePrimary (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_min u_min)) :
    let φ := optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
    t₀ + τ_max < t_f ∧ t₀ < t_f ∧
      SatisfiesControlBounds u_min u_max (delayedLeaderControl t₀ τ_max φ) (Icc t₀ t_f) ∧
      SatisfiesSpeedBounds v_min v_max (delayedLeaderSpeed t₀ τ_max v₀ φ) (Icc t₀ t_f) ∧
      delayedLeaderPosition t₀ τ_max p₀ v₀ φ t₀ = p₀ ∧
      delayedLeaderSpeed t₀ τ_max v₀ φ t₀ = v₀ ∧
      delayedLeaderPosition t₀ τ_max p₀ v₀ φ t_f = p_f ∧
      delayedLeaderControl t₀ τ_max φ t_f = 0 ∧ 0 < cubicSpeed φ t_f := by
  intro φ
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le hv_min hv₀_min
  have hv_max : 0 < v_max := lt_of_lt_of_le hv₀_pos hv₀_max
  have hrem : 0 < p_f - (p₀ + v₀ * τ_max) := by linarith
  have hmin_pos := minFeasibleDuration_pos (u_max := u_max) hrem hv₀_pos.le hv_max
  have ht_plan : t₀ + τ_max < t_f := by
    have h1 := ht_mem.1; rw [minFeasibleExitTime_apply] at h1; linarith
  have hbox := feasibleControlAndSpeed_of_mem_Icc_primary hrem hv_min hv₀_min hv₀_max
    hu_min hu_max ht_mem
  refine ⟨ht_plan, by linarith, ?_, ?_,
    delayedLeaderPosition_optimal_entry hτ t_f p₀ p_f v₀,
    delayedLeaderSpeed_optimal_entry hτ t_f p₀ p_f v₀,
    delayedLeaderPosition_optimal_exit ht_plan p₀ p_f v₀,
    delayedLeaderControl_optimal_exit ht_plan.le p₀ p_f v₀,
    exitSpeed_pos_of_mem_Icc_primary hrem hv_min hv₀_min hv₀_max hu_min hu_max ht_mem⟩
  · rw [satisfiesControlBounds_iff]; intro t ht_icc
    by_cases hlt : t < t₀ + τ_max
    · rw [delayedLeaderControl_of_lt φ hlt]; exact ⟨hu_min.le, hu_max.le⟩
    · rw [delayedLeaderControl_of_ge φ (le_of_not_gt hlt)]
      have hc := hbox t ⟨le_of_not_gt hlt, ht_icc.2⟩; exact ⟨hc.1, hc.2.1⟩
  · rw [satisfiesSpeedBounds_iff]; refine ⟨hv_min, fun t ht_icc => ?_⟩
    by_cases hlt : t < t₀ + τ_max
    · rw [delayedLeaderSpeed_apply, ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      exact ⟨hv₀_min, hv₀_max⟩
    · rw [delayedLeaderSpeed_of_ge φ (le_of_not_gt hlt)]
      have hc := hbox t ⟨le_of_not_gt hlt, ht_icc.2⟩; exact ⟨hc.2.2.1, hc.2.2.2⟩

theorem isFormedPlatoonAtEntry_delayedFollower (m : ℕ) {t₀ τ_max : ℝ} (hτ : 0 ≤ τ_max)
    (p₀ v₀ Δ l_c : ℝ) (φ : Fin 4 → ℝ)
    (hp_plan : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max) :
    IsFormedPlatoonAtEntry m l_c Δ t₀
      (delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ)
      (fun _ => delayedLeaderSpeed t₀ τ_max v₀ φ) := by
  rw [isFormedPlatoonAtEntry_iff]; intro j hj; rw [mem_platoonFollowers] at hj
  have h1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : j = (j - 1) + 1)
  refine ⟨by ring, ?_⟩
  rw [delayedFollowerPosition_apply, delayedFollowerPosition_apply,
    delayedLeaderPosition_of_le hp_plan (by linarith), h1]; ring

theorem isIntraPlatoonRearEndSafe_delayedFollower (m : ℕ) (t₀ τ_max p₀ v₀ Δ l_c : ℝ)
    (φ : Fin 4 → ℝ) (s : Set ℝ) :
    IsIntraPlatoonRearEndSafe m Δ l_c (delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ) s := by
  rw [isIntraPlatoonRearEndSafe_iff]; intro j hj t _; rw [mem_platoonFollowers] at hj
  have h1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : j = (j - 1) + 1)
  rw [delayedFollowerPosition_apply, delayedFollowerPosition_apply, h1]; linarith

theorem hasDerivAt_delayedFollowerPosition {t₀ τ_max p₀ v₀ : ℝ} (Δ l_c : ℝ) {φ : Fin 4 → ℝ}
    (hp : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max)
    (hv : cubicSpeed φ (t₀ + τ_max) = v₀) (j : ℕ) (t : ℝ) :
    HasDerivAt (delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ j)
      (delayedLeaderSpeed t₀ τ_max v₀ φ t) t := by
  change HasDerivAt (fun s => delayedLeaderPosition t₀ τ_max p₀ v₀ φ s - (j : ℝ) * (Δ + l_c)) _ t
  exact (hasDerivAt_delayedLeaderPosition hp hv t).sub_const ((j : ℝ) * (Δ + l_c))

/-- **Delayed follower feasibility bundle:** every follower `j ∈ platoonMembers m` shares the
leader's control and speed bounds on `[t₀, t_f]`, preserves spacing `Δ + l_c`, and obeys the
delayed double-integrator dynamics off `{t₀ + τ_max}`. -/
theorem delayedFollower_feasible_of_mem_Icc_primary (m : ℕ) (Δ l_c : ℝ)
    {t₀ t_f τ_max p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (hτ : 0 ≤ τ_max) (hL : v₀ * τ_max < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈
      Icc (minFeasibleExitTime (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_max u_max)
        (maxFeasibleExitTimePrimary (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_min u_min)) :
    let φ := optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
    let p := delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ
    let v : ℕ → ℝ → ℝ := fun _ => delayedLeaderSpeed t₀ τ_max v₀ φ
    let u : ℕ → ℝ → ℝ := fun _ => delayedLeaderControl t₀ τ_max φ
    IsFormedPlatoonAtEntry m l_c Δ t₀ p v ∧
      (∀ j ∈ platoonMembers m, SatisfiesControlBounds u_min u_max (u j) (Icc t₀ t_f)) ∧
      (∀ j ∈ platoonMembers m, SatisfiesSpeedBounds v_min v_max (v j) (Icc t₀ t_f)) ∧
      IsIntraPlatoonRearEndSafe m Δ l_c p (Icc t₀ t_f) ∧
      (∀ j ∈ platoonMembers m, ∀ t, HasDerivAt (p j) (v j t) t) ∧
      (∀ j ∈ platoonMembers m, ∀ t ≠ t₀ + τ_max, HasDerivAt (v j) (u j t) t) := by
  intro φ p v u
  have hfeas := delayedLeader_feasible_of_mem_Icc_primary hτ hL hv_min hv₀_min hv₀_max
    hu_min hu_max ht_mem
  have hp_plan := cubicPosition_optimalLeaderCoeffs_entry (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
  have hv_plan := cubicSpeed_optimalLeaderCoeffs_entry (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
  exact ⟨isFormedPlatoonAtEntry_delayedFollower m hτ p₀ v₀ Δ l_c φ hp_plan,
    fun _ _ => hfeas.2.2.1, fun _ _ => hfeas.2.2.2.1,
    isIntraPlatoonRearEndSafe_delayedFollower m t₀ τ_max p₀ v₀ Δ l_c φ (Icc t₀ t_f),
    fun j _ t => hasDerivAt_delayedFollowerPosition Δ l_c hp_plan hv_plan j t,
    fun _ _ t ht => hasDerivAt_delayedLeaderSpeed_of_ne φ ht⟩

/-- **Follower trajectory uniqueness under delayed leader control.** Any piecewise-differentiable
follower trajectory `(p_j, v_j)` matching entry formation at `t₀` and `u_j = delayedLeaderControl`
off `F` coincides pointwise on `[t₀, t_f]` with `delayedFollowerPosition` and `delayedLeaderSpeed`.
-/
theorem delayedFollower_eq_of_piecewise_doubleIntegrator {m : ℕ} {t₀ t_f τ_max p₀ v₀ Δ l_c : ℝ}
    {φ : Fin 4 → ℝ} (hτ : 0 ≤ τ_max)
    (hp_plan : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max)
    (hv_plan : cubicSpeed φ (t₀ + τ_max) = v₀)
    {p v u : ℕ → ℝ → ℝ} (hform : IsFormedPlatoonAtEntry m l_c Δ t₀ p v)
    (hp₀ : p 0 t₀ = p₀) (hv₀ : v 0 t₀ = v₀)
    (hj_cont_p : ∀ j ∈ platoonMembers m, ContinuousOn (p j) (Icc t₀ t_f))
    (hj_cont_v : ∀ j ∈ platoonMembers m, ContinuousOn (v j) (Icc t₀ t_f))
    {F : Finset ℝ}
    (hderiv : ∀ j ∈ platoonMembers m, ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ),
      HasDerivAt (p j) (v j t) t ∧ HasDerivAt (v j) (u j t) t)
    (hctrl : ∀ j ∈ platoonMembers m, ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ),
      u j t = delayedLeaderControl t₀ τ_max φ t) :
    ∀ j ∈ platoonMembers m, ∀ t ∈ Icc t₀ t_f,
      v j t = delayedLeaderSpeed t₀ τ_max v₀ φ t ∧
        p j t = delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ j t := by
  intro j hj t ht_mem
  have hj_le : j ≤ m := mem_platoonMembers.mp hj
  have hvj₀ : v j t₀ = delayedLeaderSpeed t₀ τ_max v₀ φ t₀ := by
    rw [hform.vel_eq_leader hj_le, hv₀, delayedLeaderSpeed_of_le hv_plan (by linarith)]
  have hpj₀ : p j t₀ = delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ j t₀ := by
    rw [hform.pos_eq_leader_sub hj_le, hp₀, delayedFollowerPosition_apply,
      delayedLeaderPosition_of_le hp_plan (by linarith)]; ring
  let F' := insert (t₀ + τ_max) F
  have hv_eq : ∀ s ∈ Icc t₀ t, v j s = delayedLeaderSpeed t₀ τ_max v₀ φ s := fun s hs => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F')
      (by rw [uIcc_of_le hs.1]
          exact ((hj_cont_v j hj).mono (Icc_subset_Icc_right (hs.2.trans ht_mem.2))).sub
            (continuous_delayedLeaderSpeed hv_plan).continuousOn)
      (fun x hx => by
        rw [min_eq_left hs.1, max_eq_right hs.1] at hx
        have hxF : x ∉ (F : Set ℝ) := fun hm => hx.2 (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp hm)))
        have hxne : x ≠ t₀ + τ_max := fun he => hx.2 (Finset.mem_coe.mpr
          (by rw [he]; exact Finset.mem_insert_self _ _))
        have hxIoo : x ∈ Ioo t₀ t_f \ (F : Set ℝ) :=
          ⟨⟨hx.1.1, lt_of_lt_of_le hx.1.2 (hs.2.trans ht_mem.2)⟩, hxF⟩
        have hd1 := (hderiv j hj x hxIoo).2; rw [hctrl j hj x hxIoo] at hd1
        simpa using hd1.sub (hasDerivAt_delayedLeaderSpeed_of_ne φ hxne))
      (continuous_const.intervalIntegrable t₀ s)
    simp only [intervalIntegral.integral_zero, Pi.sub_apply] at hftc
    linarith [sub_eq_zero.mpr hvj₀]
  have hp_cont_fol : Continuous (delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ j) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_delayedFollowerPosition Δ l_c hp_plan hv_plan j x).continuousAt
  have hp_eq : p j t - delayedFollowerPosition t₀ τ_max p₀ v₀ Δ l_c φ j t = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F')
      (by
        rw [uIcc_of_le ht_mem.1]
        exact ((hj_cont_p j hj).mono (Icc_subset_Icc_right ht_mem.2)).sub hp_cont_fol.continuousOn)
      (fun x hx => by
        rw [min_eq_left ht_mem.1, max_eq_right ht_mem.1] at hx
        have hxF : x ∉ (F : Set ℝ) := fun hm => hx.2 (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp hm)))
        have hxIoo : x ∈ Ioo t₀ t_f \ (F : Set ℝ) :=
          ⟨⟨hx.1.1, lt_of_lt_of_le hx.1.2 ht_mem.2⟩, hxF⟩
        have hd1 := (hderiv j hj x hxIoo).1; rw [hv_eq x (Ioo_subset_Icc_self hx.1)] at hd1
        simpa using hd1.sub (hasDerivAt_delayedFollowerPosition Δ l_c hp_plan hv_plan j x))
      (continuous_const.intervalIntegrable t₀ t)
    simp only [intervalIntegral.integral_zero, Pi.sub_apply] at hftc
    linarith [sub_eq_zero.mpr hpj₀]
  exact ⟨hv_eq t ⟨ht_mem.1, le_rfl⟩, sub_eq_zero.mp hp_eq⟩

private lemma monotoneOn_sub_slope {a b c d₀ : ℝ} {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hslope : ∀ t ∈ Icc a b, c ≤ f' t) :
    MonotoneOn (f - fun s => d₀ + c * (s - a)) (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · exact ContinuousOn.sub (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) (by fun_prop)
  · intro x hx
    exact ((hderiv x (interior_subset hx)).sub
      ((((hasDerivAt_id x).sub_const a).const_mul c).const_add d₀)).differentiableAt
        |>.differentiableWithinAt
  · intro x hx
    have hlin : HasDerivAt (fun s => d₀ + c * (s - a)) c x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul c).const_add d₀
    have hd : HasDerivAt (f - fun s => d₀ + c * (s - a)) (f' x - c) x :=
      (hderiv x (interior_subset hx)).sub hlin
    rw [hd.deriv]; exact sub_nonneg.mpr (hslope x (interior_subset hx))

/-- **Cruising-phase inter-platoon rear-end safety under non-slower predecessor.** When
`v_last_k ≥ v₀` on `[t₀, t₀ + τ_max]`, initial rear-end safety at `t₀` guarantees safety across
`[t₀, t₀ + τ_max]`. -/
theorem isInterPlatoonRearEndSafe_delayWindow_of_vel_ge
    {t₀ τ_max p₀ v₀ γ φ_react : ℝ} {φ : Fin 4 → ℝ} (hτ : 0 ≤ τ_max)
    (hp_plan : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max)
    (hv_plan : cubicSpeed φ (t₀ + τ_max) = v₀) {p_last_k v_last_k : ℝ → ℝ}
    (hk_deriv : ∀ t ∈ Icc t₀ (t₀ + τ_max), HasDerivAt p_last_k (v_last_k t) t)
    (hk_vel : ∀ t ∈ Icc t₀ (t₀ + τ_max), v₀ ≤ v_last_k t)
    (hinit : IsInterPlatoonRearEndSafe γ φ_react p_last_k
      (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) (delayedLeaderSpeed t₀ τ_max v₀ φ) {t₀}) :
    IsInterPlatoonRearEndSafe γ φ_react p_last_k
      (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) (delayedLeaderSpeed t₀ τ_max v₀ φ)
      (Icc t₀ (t₀ + τ_max)) := by
  rw [isInterPlatoonRearEndSafe_iff] at hinit ⊢
  have h₀ := hinit t₀ (mem_singleton t₀)
  rw [delayedLeaderPosition_of_le hp_plan (by linarith),
    delayedLeaderSpeed_of_le hv_plan (by linarith)] at h₀
  have hmono := monotoneOn_sub_slope (d₀ := p₀) hk_deriv hk_vel
  intro t ht_mem
  rw [delayedLeaderPosition_of_le hp_plan ht_mem.2, delayedLeaderSpeed_of_le hv_plan ht_mem.2]
  have hgle := hmono ⟨le_rfl, by linarith⟩ ht_mem ht_mem.1
  simp only [Pi.sub_apply] at hgle; linarith

/-- **Cruising-phase inter-platoon rear-end safety with bounded deceleration margin.** Under
`v_last_k ≥ v_min`, entry margin `γ + φ_react * v₀ + (v₀ - v_min) * τ_max` guarantees safety across
`[t₀, t₀ + τ_max]`. -/
theorem isInterPlatoonRearEndSafe_delayWindow_of_margin
    {t₀ τ_max p₀ v₀ v_min γ φ_react : ℝ} {φ : Fin 4 → ℝ} (hτ : 0 ≤ τ_max) (hv : v_min ≤ v₀)
    (hp_plan : cubicPosition φ (t₀ + τ_max) = p₀ + v₀ * τ_max)
    (hv_plan : cubicSpeed φ (t₀ + τ_max) = v₀) {p_last_k v_last_k : ℝ → ℝ}
    (hk_deriv : ∀ t ∈ Icc t₀ (t₀ + τ_max), HasDerivAt p_last_k (v_last_k t) t)
    (hk_vel : ∀ t ∈ Icc t₀ (t₀ + τ_max), v_min ≤ v_last_k t)
    (hgap : γ + φ_react * v₀ + (v₀ - v_min) * τ_max ≤ p_last_k t₀ - p₀) :
    IsInterPlatoonRearEndSafe γ φ_react p_last_k
      (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) (delayedLeaderSpeed t₀ τ_max v₀ φ)
      (Icc t₀ (t₀ + τ_max)) := by
  have hmono := monotoneOn_sub_slope (d₀ := 0) hk_deriv hk_vel
  rw [isInterPlatoonRearEndSafe_iff]; intro t ht_mem
  rw [delayedLeaderPosition_of_le hp_plan ht_mem.2,
    delayedLeaderSpeed_of_le hv_plan ht_mem.2, safeInterPlatoonDist_apply]
  have hgle := hmono ⟨le_rfl, by linarith⟩ ht_mem ht_mem.1
  simp only [Pi.sub_apply] at hgle
  have hshrink : (v₀ - v_min) * (t - t₀) ≤ (v₀ - v_min) * τ_max :=
    mul_le_mul_of_nonneg_left (by linarith [ht_mem.2]) (sub_nonneg.mpr hv)
  linarith

/-! ### 3. Discrete Grid Search, Optimality, and Sequential-Loop Discrepancy (Section 3.4) -/

/-- Candidate exit time `t_lo + n * dt` at discrete search iteration `n : ℕ`. -/
def gridCandidate (t_lo dt : ℝ) (n : ℕ) : ℝ := t_lo + (n : ℝ) * dt
theorem gridCandidate_def : gridCandidate = fun t_lo dt (n : ℕ) => t_lo + (n : ℝ) * dt := rfl
@[simp, grind =] theorem gridCandidate_apply (t_lo dt : ℝ) (n : ℕ) :
    gridCandidate t_lo dt n = t_lo + (n : ℝ) * dt := rfl

theorem gridCandidate_mono {t_lo dt : ℝ} (hdt : 0 ≤ dt) {m n : ℕ} (hmn : m ≤ n) :
    gridCandidate t_lo dt m ≤ gridCandidate t_lo dt n := by
  rw [gridCandidate_apply, gridCandidate_apply]
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  nlinarith

/-- Finite set of discrete grid indices `n` with `t_lo + n * dt ≤ t_hi` satisfying `P`. -/
noncomputable def feasibleGridIndices (t_lo t_hi dt : ℝ) (P : ℝ → Prop) : Finset ℕ :=
  @Finset.filter ℕ (fun n => gridCandidate t_lo dt n ≤ t_hi ∧ P (gridCandidate t_lo dt n))
    (Classical.decPred _) (Finset.range (Nat.floor ((t_hi - t_lo) / dt) + 1))

theorem feasibleGridIndices_def (t_lo t_hi dt : ℝ) (P : ℝ → Prop) :
    feasibleGridIndices t_lo t_hi dt P =
      @Finset.filter ℕ (fun n => gridCandidate t_lo dt n ≤ t_hi ∧ P (gridCandidate t_lo dt n))
        (Classical.decPred _) (Finset.range (Nat.floor ((t_hi - t_lo) / dt) + 1)) := rfl

@[simp, grind =] theorem mem_feasibleGridIndices {t_lo t_hi dt : ℝ} (hdt : 0 < dt)
    {P : ℝ → Prop} {n : ℕ} :
    n ∈ feasibleGridIndices t_lo t_hi dt P ↔
      gridCandidate t_lo dt n ≤ t_hi ∧ P (gridCandidate t_lo dt n) := by
  rw [feasibleGridIndices_def,
    @Finset.mem_filter ℕ (fun k => gridCandidate t_lo dt k ≤ t_hi ∧ P (gridCandidate t_lo dt k))
      (Classical.decPred _), Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hdiv : (n : ℝ) ≤ (t_hi - t_lo) / dt := by
    rw [le_div_iff₀ hdt]; rw [gridCandidate_apply] at h; linarith [h.1]
  exact Nat.lt_succ_of_le (Nat.le_floor hdiv)

/-- Repaired discrete grid search over `[t_lo, t_hi]` with step `dt > 0`, returning the earliest
grid candidate `t_lo + n * dt ≤ t_hi` satisfying `P`. -/
noncomputable def algo2GridSearch? (t_lo t_hi dt : ℝ) (P : ℝ → Prop) : Option ℝ :=
  if h : (feasibleGridIndices t_lo t_hi dt P).Nonempty then
    some (gridCandidate t_lo dt ((feasibleGridIndices t_lo t_hi dt P).min' h)) else none

theorem algo2GridSearch?_def (t_lo t_hi dt : ℝ) (P : ℝ → Prop) :
    algo2GridSearch? t_lo t_hi dt P =
      if h : (feasibleGridIndices t_lo t_hi dt P).Nonempty then
        some (gridCandidate t_lo dt ((feasibleGridIndices t_lo t_hi dt P).min' h)) else none := rfl

theorem algo2GridSearch?_eq_some_iff {t_lo t_hi dt : ℝ} (hdt : 0 < dt) (P : ℝ → Prop) :
    (algo2GridSearch? t_lo t_hi dt P).isSome ↔
      ∃ n : ℕ, gridCandidate t_lo dt n ≤ t_hi ∧ P (gridCandidate t_lo dt n) := by
  rw [algo2GridSearch?_def]; split_ifs with hne
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨n, hn⟩ := hne; exact ⟨n, (mem_feasibleGridIndices hdt).mp hn⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨n, hn⟩; exact hne ⟨n, (mem_feasibleGridIndices hdt).mpr hn⟩

theorem algo2GridSearch?_mem_Icc {t_lo t_hi dt : ℝ} (hdt : 0 < dt) {P : ℝ → Prop} {t_f : ℝ}
    (hres : algo2GridSearch? t_lo t_hi dt P = some t_f) : t_f ∈ Icc t_lo t_hi ∧ P t_f := by
  rw [algo2GridSearch?_def] at hres; split_ifs at hres with hne
  simp only [Option.some.injEq] at hres; subst hres
  have hmem := (mem_feasibleGridIndices hdt).mp (Finset.min'_mem _ hne)
  have hge : t_lo ≤ gridCandidate t_lo dt ((feasibleGridIndices t_lo t_hi dt P).min' hne) := by
    rw [gridCandidate_apply]
    have hnn : 0 ≤ ((feasibleGridIndices t_lo t_hi dt P).min' hne : ℝ) * dt := by positivity
    linarith
  exact ⟨⟨hge, hmem.1⟩, hmem.2⟩

theorem algo2GridSearch?_minimal {t_lo t_hi dt : ℝ} (hdt : 0 < dt) {P : ℝ → Prop} {t_f : ℝ}
    (hres : algo2GridSearch? t_lo t_hi dt P = some t_f) {n : ℕ}
    (hle : gridCandidate t_lo dt n ≤ t_hi) (hP : P (gridCandidate t_lo dt n)) :
    t_f ≤ gridCandidate t_lo dt n := by
  rw [algo2GridSearch?_def] at hres; split_ifs at hres with hne
  simp only [Option.some.injEq] at hres; subst hres
  exact gridCandidate_mono hdt.le (Finset.min'_le _ _ ((mem_feasibleGridIndices hdt).mpr ⟨hle, hP⟩))

theorem algo2GridSearch?_steps_le {t_lo t_hi dt : ℝ} (hdt : 0 < dt) {P : ℝ → Prop} {t_f : ℝ}
    (hres : algo2GridSearch? t_lo t_hi dt P = some t_f) :
    ∃ n ≤ Nat.floor ((t_hi - t_lo) / dt), t_f = gridCandidate t_lo dt n ∧ P t_f := by
  rw [algo2GridSearch?_def] at hres; split_ifs at hres with hne
  simp only [Option.some.injEq] at hres; subst hres
  let n := (feasibleGridIndices t_lo t_hi dt P).min' hne
  have hmem := (mem_feasibleGridIndices hdt).mp (Finset.min'_mem _ hne)
  have hdiv : (n : ℝ) ≤ (t_hi - t_lo) / dt := by
    rw [le_div_iff₀ hdt]; have h1 := hmem.1; rw [gridCandidate_apply] at h1; linarith
  exact ⟨n, Nat.le_floor hdiv, rfl, hmem.2⟩

/-- Joint safety predicate checked at each candidate exit time `t_f` for delayed platoon `i`. -/
noncomputable def algo2UnifiedSafetyPred (t₀ τ_max p₀ p_f v₀ γ φ_react t_h Δ_i l_c : ℝ)
    (m_i : ℕ) (preceding : Set (ℝ → ℝ)) (lateral : List (ℝ × ℝ)) (t_f : ℝ) : Prop :=
  let φ := optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
  (∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ_react p_last_k
      (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) (delayedLeaderSpeed t₀ τ_max v₀ φ)
      (Icc t₀ t_f)) ∧
    ∀ pair ∈ lateral, IsLateralSafeMin t_h t_f
        (lastMemberExitTime t_f (platoonSize m_i) Δ_i l_c (cubicSpeed φ t_f)) pair.1 pair.2

theorem algo2UnifiedSafetyPred_def (t₀ τ_max p₀ p_f v₀ γ φ_react t_h Δ_i l_c : ℝ)
    (m_i : ℕ) (preceding : Set (ℝ → ℝ)) (lateral : List (ℝ × ℝ)) (t_f : ℝ) :
    algo2UnifiedSafetyPred t₀ τ_max p₀ p_f v₀ γ φ_react t_h Δ_i l_c m_i preceding lateral t_f =
      (let φ := optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
       (∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ_react p_last_k
           (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) (delayedLeaderSpeed t₀ τ_max v₀ φ)
           (Icc t₀ t_f)) ∧
         ∀ pair ∈ lateral, IsLateralSafeMin t_h t_f
             (lastMemberExitTime t_f (platoonSize m_i) Δ_i l_c (cubicSpeed φ t_f))
             pair.1 pair.2) := rfl

@[simp, grind =] theorem algo2UnifiedSafetyPred_iff
    (t₀ τ_max p₀ p_f v₀ γ φ_react t_h Δ_i l_c : ℝ)
    (m_i : ℕ) (preceding : Set (ℝ → ℝ)) (lateral : List (ℝ × ℝ)) (t_f : ℝ) :
    algo2UnifiedSafetyPred t₀ τ_max p₀ p_f v₀ γ φ_react t_h Δ_i l_c m_i preceding lateral t_f ↔
      (let φ := optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
       (∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ_react p_last_k
           (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) (delayedLeaderSpeed t₀ τ_max v₀ φ)
           (Icc t₀ t_f)) ∧
         ∀ pair ∈ lateral, IsLateralSafeMin t_h t_f
             (lastMemberExitTime t_f (platoonSize m_i) Δ_i l_c (cubicSpeed φ t_f))
             pair.1 pair.2) := Iff.rfl

/-- **End-to-end soundness and grid optimality of repaired discrete exit-time search.** -/
theorem algo2GridSearch?_delayedPlatoon_sound
    {t₀ τ_max p₀ p_f v₀ v_min v_max u_min u_max γ φ_react t_h Δ_i l_c dt : ℝ}
    {m_i : ℕ} {preceding : Set (ℝ → ℝ)} {lateral : List (ℝ × ℝ)}
    (hdt : 0 < dt) (hτ : 0 ≤ τ_max) (hL : v₀ * τ_max < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) {t_f : ℝ}
    (hres : algo2GridSearch?
      (minFeasibleExitTime (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_max u_max)
      (maxFeasibleExitTimePrimary (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_min u_min)
      dt (algo2UnifiedSafetyPred t₀ τ_max p₀ p_f v₀ γ φ_react t_h Δ_i l_c m_i preceding lateral) =
      some t_f) :
    let t_lo := minFeasibleExitTime (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_max u_max
    let t_hi := maxFeasibleExitTimePrimary (t₀ + τ_max) (p_f - (p₀ + v₀ * τ_max)) v₀ v_min u_min
    let φ := optimalLeaderCoeffs (t₀ + τ_max) t_f (p₀ + v₀ * τ_max) p_f v₀
    let P := algo2UnifiedSafetyPred t₀ τ_max p₀ p_f v₀ γ φ_react t_h Δ_i l_c m_i preceding
      lateral
    t_f ∈ Icc t_lo t_hi ∧ t₀ + τ_max < t_f ∧
      SatisfiesControlBounds u_min u_max (delayedLeaderControl t₀ τ_max φ) (Icc t₀ t_f) ∧
      SatisfiesSpeedBounds v_min v_max (delayedLeaderSpeed t₀ τ_max v₀ φ) (Icc t₀ t_f) ∧
      delayedLeaderPosition t₀ τ_max p₀ v₀ φ t₀ = p₀ ∧
      delayedLeaderSpeed t₀ τ_max v₀ φ t₀ = v₀ ∧
      delayedLeaderPosition t₀ τ_max p₀ v₀ φ t_f = p_f ∧
      delayedLeaderControl t₀ τ_max φ t_f = 0 ∧
      IsIntraPlatoonRearEndSafe m_i Δ_i l_c
        (delayedFollowerPosition t₀ τ_max p₀ v₀ Δ_i l_c φ) (Icc t₀ t_f) ∧
      (∀ p_last_k ∈ preceding, IsInterPlatoonRearEndSafe γ φ_react p_last_k
          (delayedLeaderPosition t₀ τ_max p₀ v₀ φ) (delayedLeaderSpeed t₀ τ_max v₀ φ)
          (Icc t₀ t_f)) ∧
      (∀ pair ∈ lateral, IsLateralSafeMin t_h t_f
          (lastMemberExitTime t_f (platoonSize m_i) Δ_i l_c (cubicSpeed φ t_f)) pair.1 pair.2) ∧
      (∀ n : ℕ, gridCandidate t_lo dt n ≤ t_hi → P (gridCandidate t_lo dt n) →
        t_f ≤ gridCandidate t_lo dt n) := by
  intro t_lo t_hi φ P
  obtain ⟨ht_mem, hP⟩ := algo2GridSearch?_mem_Icc hdt hres
  have hfeas := delayedLeader_feasible_of_mem_Icc_primary hτ hL hv_min hv₀_min hv₀_max
    hu_min hu_max ht_mem
  rw [algo2UnifiedSafetyPred_iff] at hP
  refine ⟨ht_mem, hfeas.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.1,
    isIntraPlatoonRearEndSafe_delayedFollower m_i t₀ τ_max p₀ v₀ Δ_i l_c φ (Icc t₀ t_f),
    hP.1, hP.2, fun n hle hnP => algo2GridSearch?_minimal hdt hres hle hnP⟩

/-! #### Sequential Loop Discrepancy Witnesses -/

/-- Bounded-fuel model of a sequential `while` loop incrementing `t_f ← t_f + dt`. -/
noncomputable def advanceWhileUnsafe (P : ℝ → Prop) (dt : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t => let _ : DecidablePred P := Classical.decPred P
    if P t then t else advanceWhileUnsafe P dt k (t + dt)

theorem advanceWhileUnsafe_zero (P : ℝ → Prop) (dt t : ℝ) :
    advanceWhileUnsafe P dt 0 t = t := rfl
theorem advanceWhileUnsafe_succ (P : ℝ → Prop) (dt : ℝ) (k : ℕ) (t : ℝ) :
    advanceWhileUnsafe P dt (k + 1) t =
      let _ : DecidablePred P := Classical.decPred P
      if P t then t else advanceWhileUnsafe P dt k (t + dt) := rfl

/-- Sequential lateral loop incrementing `t_f` once per conflicting platoon in `lateral`. -/
noncomputable def algo2LateralLoop (lateral : List (ℝ × ℝ)) (t_h : ℝ) (M_i : ℕ)
    (Δ_i l_c t_plan p_plan p_f v₀ dt : ℝ) (fuel : ℕ) (t_init : ℝ) : ℝ :=
  lateral.foldl
    (fun t pair => advanceWhileUnsafe (fun s => IsLateralSafeMin t_h s
      (lastMemberExitTime s M_i Δ_i l_c (cubicSpeed (optimalLeaderCoeffs t_plan s p_plan p_f v₀) s))
      pair.1 pair.2) dt fuel t)
    t_init

theorem algo2LateralLoop_nil (t_h : ℝ) (M_i : ℕ) (Δ_i l_c t_plan p_plan p_f v₀ dt : ℝ)
    (fuel : ℕ) (t_init : ℝ) :
    algo2LateralLoop [] t_h M_i Δ_i l_c t_plan p_plan p_f v₀ dt fuel t_init = t_init := rfl
theorem algo2LateralLoop_cons (pair : ℝ × ℝ) (rest : List (ℝ × ℝ)) (t_h : ℝ) (M_i : ℕ)
    (Δ_i l_c t_plan p_plan p_f v₀ dt : ℝ) (fuel : ℕ) (t_init : ℝ) :
    algo2LateralLoop (pair :: rest) t_h M_i Δ_i l_c t_plan p_plan p_f v₀ dt fuel t_init =
      algo2LateralLoop rest t_h M_i Δ_i l_c t_plan p_plan p_f v₀ dt fuel
        (advanceWhileUnsafe (fun s => IsLateralSafeMin t_h s
          (lastMemberExitTime s M_i Δ_i l_c
            (cubicSpeed (optimalLeaderCoeffs t_plan s p_plan p_f v₀) s))
          pair.1 pair.2) dt fuel t_init) := rfl

private lemma maxFeasibleExitTimePrimary_of_disc_neg {t₀ L v₀ v_min u_min : ℝ}
    (hdisc : 9 * v₀ ^ 2 + 12 * L * u_min < 0) :
    maxFeasibleExitTimePrimary t₀ L v₀ v_min u_min = t₀ + durationVMin L v₀ v_min := by
  rw [maxFeasibleExitTimePrimary_apply, maxFeasibleDurationPrimary_apply]; split_ifs; rfl

private lemma highway_interval_bounds_le {t₀ t : ℝ} (hlo : t₀ + 36 ≤ t) (hhi : t ≤ t₀ + 42) :
    t ∈ Icc (minFeasibleExitTime (t₀ + 1 / 5) (560 - (0 + 15 * (1 / 5))) 15 (1667 / 100) 3)
      (maxFeasibleExitTimePrimary (t₀ + 1 / 5) (560 - (0 + 15 * (1 / 5))) 15 5 (-3)) := by
  have h557 : (560 : ℝ) - (0 + 15 * (1 / 5)) = 557 := by norm_num
  rw [h557]
  have hsqrt : Real.sqrt (9 * (15 : ℝ) ^ 2 + 12 * 557 * 3) < 150 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have humax : durationUMax 557 15 3 < 35 := by
    rw [durationUMax_apply, div_lt_iff₀ (by norm_num)]; linarith
  have hvmax : durationVMax 557 15 (1667 / 100) < 35 := by rw [durationVMax_apply]; norm_num
  have hmin : minFeasibleExitTime (t₀ + 1 / 5) 557 15 (1667 / 100) 3 < t₀ + 36 := by
    rw [minFeasibleExitTime_apply, minFeasibleDuration_apply]; linarith [max_lt humax hvmax]
  have hmax : t₀ + 67 < maxFeasibleExitTimePrimary (t₀ + 1 / 5) 557 15 5 (-3) := by
    rw [maxFeasibleExitTimePrimary_of_disc_neg (by norm_num), durationVMin_apply]
    norm_num; linarith
  exact ⟨by linarith, by linarith⟩

private lemma highway_exitSpeed_pos {s : ℝ} (hs1 : (36 : ℝ) ≤ s) (hs2 : s ≤ 70) :
    0 < cubicSpeed (optimalLeaderCoeffs (1 / 5) s 3 560 15) s := by
  rw [cubicSpeed_optimalLeaderCoeffs_at_exit (by linarith)]
  exact div_pos (by linarith) (by linarith)

private lemma highway_not_lat_interval {s a b : ℝ} (hs1 : (36 : ℝ) ≤ s) (hs2 : s ≤ 70)
    (ha : a - s < 2) (hb : s - b < 2) :
    ¬ IsLateralSafeMin 2 s
      (lastMemberExitTime s 3 2 4 (cubicSpeed (optimalLeaderCoeffs (1 / 5) s 3 560 15) s))
      a b := by
  rw [isLateralSafeMin_iff, isLateralSafeAfter_iff, isLateralSafeBefore_iff]
  have hge := lastMemberExitTime_ge (t_f := s) (M := 3) (Δ := 2) (l_c := 4)
    (by norm_num) (highway_exitSpeed_pos hs1 hs2)
  push Not; exact ⟨by linarith, by linarith⟩

private lemma advanceWhileUnsafe_reach {P : ℝ → Prop} {target : ℝ} {n extra : ℕ}
    (hfail : ∀ k < n, ¬ P (target - (n - k : ℕ))) (hpass : P target) :
    ∀ m k, k ≤ n → n - k = m →
      advanceWhileUnsafe P 1 (m + extra) (target - (m : ℕ)) = target := by
  intro m; induction m with
  | zero =>
    intro k _ _
    have hsub : target - ((0 : ℕ) : ℝ) = target := by simp
    rw [zero_add]; cases extra with
    | zero => exact hsub
    | succ _ => rw [advanceWhileUnsafe_succ, hsub]; split_ifs; rfl
  | succ m' ih =>
    intro k hk hm; rw [Nat.succ_add, advanceWhileUnsafe_succ]; split_ifs
    · have hnot := hfail k (by omega); rw [hm] at hnot; exact absurd ‹_› hnot
    · have hcast : target - ((m'.succ : ℕ) : ℝ) + 1 = target - (m' : ℝ) := by push_cast; ring
      rw [hcast]; exact ih (k + 1) (by omega) (by omega)

/-- **Sequential lateral-loop invalidation witness.** On highway parameters with conflicting
lateral platoons `j₁ = (39, 40)` and `j₂ = (37, 38)`:
- `t_f = 36` satisfies `IsLateralSafeMin` for `j₁` (before-branch),
- `algo2LateralLoop` stops at `t_f = 40` (clearing `j₂` via the after-branch), violating `j₁`,
- `algo2GridSearch?` from `36` returns `t_f = 42` satisfying both `j₁` and `j₂` in `[t_lo, t_hi]`.
-/
theorem algo2_sequential_lateral_invalidation_witness :
    let t_plan := (1 / 5 : ℝ); let p_plan := (3 : ℝ); let p_f := (560 : ℝ); let v₀ := (15 : ℝ)
    let t_lo := minFeasibleExitTime t_plan (p_f - p_plan) v₀ (1667 / 100) 3
    let t_hi := maxFeasibleExitTimePrimary t_plan (p_f - p_plan) v₀ 5 (-3)
    let t_last := fun s =>
      lastMemberExitTime s 3 2 4 (cubicSpeed (optimalLeaderCoeffs t_plan s p_plan p_f v₀) s)
    let lateral : List (ℝ × ℝ) := [(39, 40), (37, 38)]
    (36 : ℝ) ∈ Icc t_lo t_hi ∧ (40 : ℝ) ∈ Icc t_lo t_hi ∧ (42 : ℝ) ∈ Icc t_lo t_hi ∧
      IsLateralSafeMin 2 36 (t_last 36) 39 40 ∧
      algo2LateralLoop lateral 2 3 2 4 t_plan p_plan p_f v₀ 1 10 36 = 40 ∧
      ¬ IsLateralSafeMin 2 40 (t_last 40) 39 40 ∧
      algo2GridSearch? 36 t_hi 1
        (fun s => ∀ pair ∈ lateral, IsLateralSafeMin 2 s (t_last s) pair.1 pair.2) = some 42 := by
  intro t_plan p_plan p_f v₀ t_lo t_hi t_last lateral
  have hmem : ∀ s : ℝ, 36 ≤ s → s ≤ 42 → s ∈ Icc t_lo t_hi := fun s h1 h2 => by
    have hlo : t_lo = minFeasibleExitTime (0 + 1 / 5) (560 - (0 + 15 * (1 / 5))) 15
        (1667 / 100) 3 := by dsimp [t_lo, t_plan, p_plan, p_f, v₀]; norm_num
    have hhi : t_hi = maxFeasibleExitTimePrimary (0 + 1 / 5) (560 - (0 + 15 * (1 / 5))) 15
        5 (-3) := by dsimp [t_hi, t_plan, p_plan, p_f, v₀]; norm_num
    rw [hlo, hhi]; exact highway_interval_bounds_le (t₀ := 0) (by linarith) (by linarith)
  have h36_mem := hmem 36 (by norm_num) (by norm_num)
  have h40_mem := hmem 40 (by norm_num) (by norm_num)
  have h42_mem := hmem 42 (by norm_num) (by norm_num)
  have hsafe_36_j1 : IsLateralSafeMin 2 36 (t_last 36) 39 40 := by
    have hv36 : cubicSpeed (optimalLeaderCoeffs t_plan 36 p_plan p_f v₀) 36 = 5670 / 358 := by
      rw [cubicSpeed_optimalLeaderCoeffs_at_exit (by norm_num [t_plan])]
      norm_num [t_plan, p_plan, p_f, v₀]
    rw [isLateralSafeMin_iff, isLateralSafeBefore_iff]; right
    change 2 ≤ 39 - lastMemberExitTime 36 3 2 4
      (cubicSpeed (optimalLeaderCoeffs t_plan 36 p_plan p_f v₀) 36)
    rw [lastMemberExitTime_apply, hv36]; norm_num
  have hnot_j2 : ∀ s ∈ Icc (36 : ℝ) 39, ¬ IsLateralSafeMin 2 s (t_last s) 37 38 :=
    fun s hs => highway_not_lat_interval hs.1 (hs.2.trans (by norm_num))
      (by linarith [hs.1]) (by linarith [hs.2])
  have hnot_j1 : ∀ s ∈ Icc (40 : ℝ) 41, ¬ IsLateralSafeMin 2 s (t_last s) 39 40 :=
    fun s hs => highway_not_lat_interval (by linarith [hs.1]) (hs.2.trans (by norm_num))
      (by linarith [hs.1]) (by linarith [hs.2])
  have hsafe_40_j2 : IsLateralSafeMin 2 40 (t_last 40) 37 38 := by
    rw [isLateralSafeMin_iff, isLateralSafeAfter_iff]; left; norm_num
  have hsafe_42 : ∀ pair ∈ lateral, IsLateralSafeMin 2 42 (t_last 42) pair.1 pair.2 := by
    intro pair hp; simp only [lateral, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (rw [isLateralSafeMin_iff, isLateralSafeAfter_iff]; left; norm_num)
  have hloop : algo2LateralLoop lateral 2 3 2 4 t_plan p_plan p_f v₀ 1 10 36 = 40 := by
    dsimp [lateral]; rw [algo2LateralLoop_cons, algo2LateralLoop_cons, algo2LateralLoop_nil]
    have hstep1 : advanceWhileUnsafe (fun s => IsLateralSafeMin 2 s (t_last s) 39 40) 1 10 36 =
        36 := by rw [advanceWhileUnsafe_succ]; split_ifs; rfl
    rw [hstep1]
    have hreach := advanceWhileUnsafe_reach
      (P := fun s => IsLateralSafeMin 2 s (t_last s) 37 38) (target := 40) (n := 4) (extra := 6)
      (fun k hk => by
        have hc1 : (1 : ℝ) ≤ ((4 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 - k)
        have hc2 : ((4 - k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.sub_le 4 k
        exact hnot_j2 _ ⟨by linarith, by linarith⟩)
      hsafe_40_j2 4 0 (Nat.zero_le 4) rfl
    have h4 : (40 : ℝ) - ((4 : ℕ) : ℝ) = 36 := by norm_num
    rw [h4] at hreach; exact hreach
  refine ⟨h36_mem, h40_mem, h42_mem, hsafe_36_j1, hloop, hnot_j1 40 ⟨le_rfl, by norm_num⟩, ?_⟩
  let P_lat := fun s => ∀ pair ∈ lateral, IsLateralSafeMin 2 s (t_last s) pair.1 pair.2
  have h6_mem : (6 : ℕ) ∈ feasibleGridIndices 36 t_hi 1 P_lat := by
    rw [mem_feasibleGridIndices (by norm_num), gridCandidate_apply]
    have h6_eq : (36 : ℝ) + (6 : ℕ) * 1 = 42 := by norm_num
    rw [h6_eq]; exact ⟨h42_mem.2, hsafe_42⟩
  set k := (feasibleGridIndices 36 t_hi 1 P_lat).min' ⟨6, h6_mem⟩
  have hmin_eq : k = 6 := by
    refine le_antisymm (Finset.min'_le _ 6 h6_mem) (not_lt.mp fun hlt => ?_)
    have hk_mem := (mem_feasibleGridIndices (by norm_num)).mp (Finset.min'_mem _ ⟨6, h6_mem⟩)
    have hk_P := hk_mem.2; rw [gridCandidate_apply] at hk_P
    rcases lt_or_ge k 4 with hk4 | hk4
    · have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hk4
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      exact hnot_j2 (36 + (k : ℝ) * 1) ⟨by linarith, by linarith⟩
        (hk_P (37, 38) (by simp [lateral]))
    · have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hk5 : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hlt
      exact hnot_j1 (36 + (k : ℝ) * 1) ⟨by linarith, by linarith⟩
        (hk_P (39, 40) (by simp [lateral]))
  rw [algo2GridSearch?_def]; split_ifs with hne
  · change some (gridCandidate 36 1 ((feasibleGridIndices 36 t_hi 1 P_lat).min' hne)) = some 42
    rw [show (feasibleGridIndices 36 t_hi 1 P_lat).min' hne = k from rfl, hmin_eq,
      gridCandidate_apply]; norm_num
  · exact absurd ⟨6, h6_mem⟩ hne

/-- **Unbounded-loop overflow witness.** Without an upper guard `t_f ≤ t_hi`, a conflicting
platoon at `(35, 68)` pushes `algo2LateralLoop` from `36` to `t_f = 70 > t_hi`, violating
`v_min = 5` at exit. -/
theorem algo2_sequential_unbounded_overflow_witness :
    let t_plan := (1 / 5 : ℝ); let p_plan := (3 : ℝ); let p_f := (560 : ℝ); let v₀ := (15 : ℝ)
    let t_hi := maxFeasibleExitTimePrimary t_plan (p_f - p_plan) v₀ 5 (-3)
    let t_out := algo2LateralLoop [(35, 68)] 2 3 2 4 t_plan p_plan p_f v₀ 1 40 36
    t_hi < t_out ∧ cubicSpeed (optimalLeaderCoeffs t_plan t_out p_plan p_f v₀) t_out < 5 := by
  intro t_plan p_plan p_f v₀ t_hi t_out
  let t_last := fun s =>
    lastMemberExitTime s 3 2 4 (cubicSpeed (optimalLeaderCoeffs t_plan s p_plan p_f v₀) s)
  have hnot_lt_70 : ∀ s : ℝ, 36 ≤ s → s < 70 → ¬ IsLateralSafeMin 2 s (t_last s) 35 68 :=
    fun s hs1 hs2 => highway_not_lat_interval hs1 hs2.le (by linarith) (by linarith)
  have hsafe_70 : IsLateralSafeMin 2 70 (t_last 70) 35 68 := by
    rw [isLateralSafeMin_iff, isLateralSafeAfter_iff]; left; norm_num
  have hout : t_out = 70 := by
    dsimp [t_out]; rw [algo2LateralLoop_cons, algo2LateralLoop_nil]
    have hreach := advanceWhileUnsafe_reach
      (P := fun x => IsLateralSafeMin 2 x (t_last x) 35 68) (target := 70) (n := 34) (extra := 6)
      (fun k hk => by
        have hc1 : (1 : ℝ) ≤ ((34 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 34 - k)
        have hc2 : ((34 - k : ℕ) : ℝ) ≤ 34 := by exact_mod_cast Nat.sub_le 34 k
        exact hnot_lt_70 _ (by linarith) (by linarith))
      hsafe_70 34 0 (Nat.zero_le 34) rfl
    have h34 : (70 : ℝ) - ((34 : ℕ) : ℝ) = 36 := by norm_num
    rw [h34] at hreach; exact hreach
  have hdisc : 9 * v₀ ^ 2 + 12 * (p_f - p_plan) * (-3) < 0 := by
    dsimp [v₀, p_f, p_plan]; norm_num
  have hhi_eq : t_hi = 1676 / 25 := by
    change maxFeasibleExitTimePrimary t_plan (p_f - p_plan) v₀ 5 (-3) = 1676 / 25
    rw [maxFeasibleExitTimePrimary_of_disc_neg hdisc, durationVMin_apply]
    norm_num [t_plan, p_plan, p_f, v₀]
  rw [hout]; refine ⟨by rw [hhi_eq]; norm_num, ?_⟩
  rw [cubicSpeed_optimalLeaderCoeffs_at_exit (by norm_num [t_plan])]
  norm_num [t_plan, p_plan, p_f, v₀]

/-! ### 4. Highway On-Ramp Benchmark Parameters and Joint Two-Platoon Witness -/

/-- Highway control-zone length `560` m from the highway simulation setup. -/
def vissimControlZoneLength : ℝ := 560
theorem vissimControlZoneLength_def : vissimControlZoneLength = 560 := rfl
/-- Highway speed limit `16.67` m/s from the highway simulation setup. -/
noncomputable def vissimVMax : ℝ := 1667 / 100
theorem vissimVMax_def : vissimVMax = 1667 / 100 := rfl
/-- Highway minimum speed `5` m/s. -/
def vissimVMin : ℝ := 5
theorem vissimVMin_def : vissimVMin = 5 := rfl
/-- Highway minimum deceleration `-3` m/s² from the highway simulation setup. -/
def vissimUMin : ℝ := -3
theorem vissimUMin_def : vissimUMin = -3 := rfl
/-- Highway maximum acceleration `3` m/s² from the highway simulation setup. -/
def vissimUMax : ℝ := 3
theorem vissimUMax_def : vissimUMax = 3 := rfl
/-- Representative initial cruising speed `15` m/s within `[13.89, 16.67]` m/s. -/
def vissimInitSpeed : ℝ := 15
theorem vissimInitSpeed_def : vissimInitSpeed = 15 := rfl
/-- Vehicle length `4` m. -/
def vissimVehicleLength : ℝ := 4
theorem vissimVehicleLength_def : vissimVehicleLength = 4 := rfl
/-- Intra-platoon bumper-to-bumper gap `2` m. -/
def vissimIntraGap : ℝ := 2
theorem vissimIntraGap_def : vissimIntraGap = 2 := rfl
/-- Inter-platoon standstill distance `γ = 2` m. -/
def vissimStandstillDist : ℝ := 2
theorem vissimStandstillDist_def : vissimStandstillDist = 2 := rfl
/-- Inter-platoon reaction headway `φ = 1` s. -/
def vissimReactionTime : ℝ := 1
theorem vissimReactionTime_def : vissimReactionTime = 1 := rfl
/-- Lateral conflict-point headway `t_h = 2` s. -/
def vissimLateralHeadway : ℝ := 2
theorem vissimLateralHeadway_def : vissimLateralHeadway = 2 := rfl
/-- Minimum bidirectional communication delay `τ_min = 0.1` s. -/
noncomputable def vissimTauMin : ℝ := 1 / 10
theorem vissimTauMin_def : vissimTauMin = 1 / 10 := rfl
/-- Maximum bidirectional communication delay `τ_max = 0.2` s. -/
noncomputable def vissimTauMax : ℝ := 1 / 5
theorem vissimTauMax_def : vissimTauMax = 1 / 5 := rfl

private lemma vissim_init_feasible {m : ℕ} {t₀ : ℝ} {p v : ℕ → ℝ → ℝ} {p_ahead : ℝ → ℝ}
    (hform : IsFormedPlatoonAtEntry m vissimVehicleLength vissimIntraGap t₀ p v)
    (hv₀ : v 0 t₀ = vissimInitSpeed)
    (hsafe : IsInterPlatoonRearEndSafe vissimStandstillDist vissimReactionTime
      p_ahead (p 0) (v 0) {t₀}) :
    IsInitialPlatoonStateFeasible m vissimVehicleLength vissimIntraGap vissimVMin vissimVMax
      vissimStandstillDist vissimReactionTime t₀ p v {p_ahead} := by
  refine isInitialPlatoonStateFeasible_of_isFormedPlatoonAtEntry hform ?_ ?_
  · rw [satisfiesSpeedBounds_iff, vissimVMin_def, vissimVMax_def]
    refine ⟨by norm_num, fun t ht => ?_⟩
    rw [mem_singleton_iff] at ht; subst ht; rw [hv₀, vissimInitSpeed_def]; norm_num
  · intro q hq; rw [mem_singleton_iff] at hq; subst hq; exact hsafe

/-- **End-to-end two-platoon highway on-ramp coordination witness.** Instantiates two non-degenerate
multi-vehicle platoons on the highway simulation parameters (`L_cz = 560` m, `τ_min = 0.1` s,
`τ_max = 0.2` s, `v₀ = 15` m/s, `v ∈ [5, 16.67]` m/s, `u ∈ [-3, 3]` m/s²):
- Platoon 1 (main road, size `3`, `t₁⁰ = 0`, `t₁^f = 112 / 3`),
- Platoon 2 (on-ramp, size `2`, `t₂⁰ = 1`, `t₂^f = 42` with non-cruising cubic `φ₂ 0 ≠ 0`),
with upstream same-lane traffic, bounded delays satisfying the robust inter-arrival condition,
`PlatoonInfoSet 1`, `LeaderBroadcast`, delayed double-integrator dynamics, control/speed bounds,
intra- and inter-platoon rear-end safety, and lateral merging safety `IsLateralSafeMin`. -/
theorem vissim_highway_two_platoon_coordination_witness :
    ∃ (p₁ v₁ u₁ p₂ v₂ u₂ : ℕ → ℝ → ℝ) (p_ahead₁ p_ahead₂ : ℝ → ℝ)
      (φ₁ φ₂ : Fin 4 → ℝ) (I₂ : PlatoonInfoSet 1) (τ₁ τ₂ d_up₁ d_req₂ : ℝ),
      IsBoundedDelay vissimTauMin vissimTauMax τ₁ ∧
      IsBoundedDelay vissimTauMin vissimTauMax τ₂ ∧
      IsBoundedOneWayDelay vissimTauMin vissimTauMax d_up₁ ∧
      IsBoundedOneWayDelay vissimTauMin vissimTauMax d_req₂ ∧
      (3 / 2 : ℝ) * vissimTauMax - (1 / 2 : ℝ) * vissimTauMin ≤ (1 : ℝ) - 0 ∧
      coordinatorUpdateTime 0 vissimTauMax d_up₁ ≤ requestArrivalTime 1 d_req₂ ∧
      IsFormedPlatoonAtEntry 2 vissimVehicleLength vissimIntraGap 0 p₁ v₁ ∧
      IsInitialPlatoonStateFeasible 2 vissimVehicleLength vissimIntraGap vissimVMin vissimVMax
        vissimStandstillDist vissimReactionTime 0 p₁ v₁ {p_ahead₁} ∧
      (112 / 3 : ℝ) ∈
        Icc (minFeasibleExitTime (0 + vissimTauMax)
            (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
            vissimInitSpeed vissimVMax vissimUMax)
          (maxFeasibleExitTimePrimary (0 + vissimTauMax)
            (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
            vissimInitSpeed vissimVMin vissimUMin) ∧
      (∀ j ∈ platoonMembers 2, ∀ t, HasDerivAt (p₁ j) (v₁ j t) t) ∧
      (∀ j ∈ platoonMembers 2, ∀ t ≠ 0 + vissimTauMax, HasDerivAt (v₁ j) (u₁ j t) t) ∧
      (∀ j ∈ platoonMembers 2,
        SatisfiesControlBounds vissimUMin vissimUMax (u₁ j) (Icc 0 (112 / 3))) ∧
      (∀ j ∈ platoonMembers 2,
        SatisfiesSpeedBounds vissimVMin vissimVMax (v₁ j) (Icc 0 (112 / 3))) ∧
      p₁ 0 0 = 0 ∧ v₁ 0 0 = vissimInitSpeed ∧
      p₁ 0 (112 / 3) = vissimControlZoneLength ∧ u₁ 0 (112 / 3) = 0 ∧
      IsIntraPlatoonRearEndSafe 2 vissimIntraGap vissimVehicleLength p₁ (Icc 0 (112 / 3)) ∧
      IsInterPlatoonRearEndSafe vissimStandstillDist vissimReactionTime
        p_ahead₁ (p₁ 0) (v₁ 0) (Icc 0 (112 / 3)) ∧
      φ₂ 0 ≠ 0 ∧
      IsFormedPlatoonAtEntry 1 vissimVehicleLength vissimIntraGap 1 p₂ v₂ ∧
      IsInitialPlatoonStateFeasible 1 vissimVehicleLength vissimIntraGap vissimVMin vissimVMax
        vissimStandstillDist vissimReactionTime 1 p₂ v₂ {p_ahead₂} ∧
      (42 : ℝ) ∈
        Icc (minFeasibleExitTime (1 + vissimTauMax)
            (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
            vissimInitSpeed vissimVMax vissimUMax)
          (maxFeasibleExitTimePrimary (1 + vissimTauMax)
            (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
            vissimInitSpeed vissimVMin vissimUMin) ∧
      (∀ j ∈ platoonMembers 1, ∀ t, HasDerivAt (p₂ j) (v₂ j t) t) ∧
      (∀ j ∈ platoonMembers 1, ∀ t ≠ 1 + vissimTauMax, HasDerivAt (v₂ j) (u₂ j t) t) ∧
      (∀ j ∈ platoonMembers 1,
        SatisfiesControlBounds vissimUMin vissimUMax (u₂ j) (Icc 1 42)) ∧
      (∀ j ∈ platoonMembers 1,
        SatisfiesSpeedBounds vissimVMin vissimVMax (v₂ j) (Icc 1 42)) ∧
      p₂ 0 1 = 0 ∧ v₂ 0 1 = vissimInitSpeed ∧
      p₂ 0 42 = vissimControlZoneLength ∧ u₂ 0 42 = 0 ∧
      IsIntraPlatoonRearEndSafe 1 vissimIntraGap vissimVehicleLength p₂ (Icc 1 42) ∧
      IsInterPlatoonRearEndSafe vissimStandstillDist vissimReactionTime
        p_ahead₂ (p₂ 0) (v₂ 0) (Icc 1 42) ∧
      IsLateralSafeMin vissimLateralHeadway 42
        (lastMemberExitTime 42 (platoonSize 1) vissimIntraGap vissimVehicleLength
          (cubicSpeed φ₂ 42))
        (112 / 3)
        (lastMemberExitTime (112 / 3) (platoonSize 2) vissimIntraGap vissimVehicleLength
          (cubicSpeed φ₁ (112 / 3))) ∧
      I₂.φ 0 = φ₁ ∧ I₂.endogenousSize = platoonSize 1 ∧ I₂.endogenousEntryTime = 1 ∧
      memberInfoSet (p₁ 0) (v₁ 0) (u₁ 0) 0 = ⟨0, vissimInitSpeed, 0⟩ := by
  let t_plan₁ := (0 : ℝ) + vissimTauMax
  let p_plan := (0 : ℝ) + vissimInitSpeed * vissimTauMax
  let φ₁ := optimalLeaderCoeffs t_plan₁ (112 / 3) p_plan vissimControlZoneLength vissimInitSpeed
  let t_plan₂ := (1 : ℝ) + vissimTauMax
  let φ₂ := optimalLeaderCoeffs t_plan₂ 42 p_plan vissimControlZoneLength vissimInitSpeed
  let p₁ :=
    delayedFollowerPosition 0 vissimTauMax 0 vissimInitSpeed vissimIntraGap vissimVehicleLength φ₁
  let v₁ : ℕ → ℝ → ℝ := fun _ => delayedLeaderSpeed 0 vissimTauMax vissimInitSpeed φ₁
  let u₁ : ℕ → ℝ → ℝ := fun _ => delayedLeaderControl 0 vissimTauMax φ₁
  let p₂ :=
    delayedFollowerPosition 1 vissimTauMax 0 vissimInitSpeed vissimIntraGap vissimVehicleLength φ₂
  let v₂ : ℕ → ℝ → ℝ := fun _ => delayedLeaderSpeed 1 vissimTauMax vissimInitSpeed φ₂
  let u₂ : ℕ → ℝ → ℝ := fun _ => delayedLeaderControl 1 vissimTauMax φ₂
  let p_ahead₁ : ℝ → ℝ := fun t => 15 * t + 30
  let p_ahead₂ : ℝ → ℝ := fun t => 15 * t + 30
  let I₂ : PlatoonInfoSet 1 :=
    { φ := fun _ => φ₁, M := ![platoonSize 2, platoonSize 1], t0 := ![0, 1], tf := ![112 / 3] }
  refine ⟨p₁, v₁, u₁, p₂, v₂, u₂, p_ahead₁, p_ahead₂, φ₁, φ₂, I₂,
    3 / 20, 1 / 6, 1 / 10, 1 / 12, ?_⟩
  have hv0 : (0 : ℝ) < vissimVMin ∧ vissimVMin ≤ vissimInitSpeed ∧
      vissimInitSpeed ≤ vissimVMax ∧ vissimUMin < 0 ∧ 0 < vissimUMax := by
    rw [vissimVMin_def, vissimVMax_def, vissimInitSpeed_def, vissimUMin_def, vissimUMax_def]
    norm_num
  have hτ : 0 ≤ vissimTauMax := by rw [vissimTauMax_def]; norm_num
  have hL : vissimInitSpeed * vissimTauMax < vissimControlZoneLength - 0 := by
    rw [vissimInitSpeed_def, vissimTauMax_def, vissimControlZoneLength_def]; norm_num
  have h1_mem : (112 / 3 : ℝ) ∈
      Icc (minFeasibleExitTime (0 + vissimTauMax)
          (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
          vissimInitSpeed vissimVMax vissimUMax)
        (maxFeasibleExitTimePrimary (0 + vissimTauMax)
          (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
          vissimInitSpeed vissimVMin vissimUMin) := by
    rw [vissimControlZoneLength_def, vissimInitSpeed_def, vissimTauMax_def, vissimVMax_def,
      vissimVMin_def, vissimUMax_def, vissimUMin_def]
    exact highway_interval_bounds_le (t₀ := 0) (by norm_num) (by norm_num)
  have h2_mem : (42 : ℝ) ∈
      Icc (minFeasibleExitTime (1 + vissimTauMax)
          (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
          vissimInitSpeed vissimVMax vissimUMax)
        (maxFeasibleExitTimePrimary (1 + vissimTauMax)
          (vissimControlZoneLength - (0 + vissimInitSpeed * vissimTauMax))
          vissimInitSpeed vissimVMin vissimUMin) := by
    rw [vissimControlZoneLength_def, vissimInitSpeed_def, vissimTauMax_def, vissimVMax_def,
      vissimVMin_def, vissimUMax_def, vissimUMin_def]
    exact highway_interval_bounds_le (t₀ := 1) (by norm_num) (by norm_num)
  have hfeas1 := delayedLeader_feasible_of_mem_Icc_primary hτ hL
    hv0.1 hv0.2.1 hv0.2.2.1 hv0.2.2.2.1 hv0.2.2.2.2 h1_mem
  have hfeas2 := delayedLeader_feasible_of_mem_Icc_primary hτ hL
    hv0.1 hv0.2.1 hv0.2.2.1 hv0.2.2.2.1 hv0.2.2.2.2 h2_mem
  have hfol1 := delayedFollower_feasible_of_mem_Icc_primary 2 vissimIntraGap vissimVehicleLength
    hτ hL hv0.1 hv0.2.1 hv0.2.2.1 hv0.2.2.2.1 hv0.2.2.2.2 h1_mem
  have hfol2 := delayedFollower_feasible_of_mem_Icc_primary 1 vissimIntraGap vissimVehicleLength
    hτ hL hv0.1 hv0.2.1 hv0.2.2.1 hv0.2.2.2.1 hv0.2.2.2.2 h2_mem
  have hp1_lead : p₁ 0 = delayedLeaderPosition 0 vissimTauMax 0 vissimInitSpeed φ₁ :=
    funext (delayedFollowerPosition_zero _ _ _ _ _ _ φ₁)
  have hp2_lead : p₂ 0 = delayedLeaderPosition 1 vissimTauMax 0 vissimInitSpeed φ₂ :=
    funext (delayedFollowerPosition_zero _ _ _ _ _ _ φ₂)
  have hv1_lead : v₁ 0 = delayedLeaderSpeed 0 vissimTauMax vissimInitSpeed φ₁ := rfl
  have hv2_lead : v₂ 0 = delayedLeaderSpeed 1 vissimTauMax vissimInitSpeed φ₂ := rfl
  have hp2_plan := cubicPosition_optimalLeaderCoeffs_entry t_plan₂ 42 p_plan
    vissimControlZoneLength vissimInitSpeed
  have hv2_plan := cubicSpeed_optimalLeaderCoeffs_entry t_plan₂ 42 p_plan
    vissimControlZoneLength vissimInitSpeed
  have hinter1 : IsInterPlatoonRearEndSafe vissimStandstillDist vissimReactionTime
      p_ahead₁ (p₁ 0) (v₁ 0) (Icc 0 (112 / 3)) := by
    have hL_cr : vissimControlZoneLength - p_plan = vissimInitSpeed * (112 / 3 - t_plan₁) := by
      dsimp [t_plan₁, p_plan]; rw [vissimControlZoneLength_def, vissimInitSpeed_def,
        vissimTauMax_def]; norm_num
    have hne1 : t_plan₁ ≠ 112 / 3 := by dsimp [t_plan₁]; rw [vissimTauMax_def]; norm_num
    rw [isInterPlatoonRearEndSafe_iff]; intro t _
    rw [hp1_lead, hv1_lead, delayedLeaderPosition_apply, delayedLeaderSpeed_apply]
    change (safeInterPlatoonDist vissimStandstillDist vissimReactionTime
        (if t < 0 + vissimTauMax then vissimInitSpeed else cubicSpeed φ₁ t)) ≤
      (15 * t + 30) - (if t < 0 + vissimTauMax then 0 + vissimInitSpeed * (t - 0)
        else cubicPosition φ₁ t)
    split_ifs
    · rw [safeInterPlatoonDist_apply, vissimStandstillDist_def, vissimReactionTime_def,
        vissimInitSpeed_def]; norm_num
    · rw [cubicPosition_optimalLeaderCoeffs_cruise hne1 hL_cr,
        cubicSpeed_optimalLeaderCoeffs_cruise hne1 hL_cr, safeInterPlatoonDist_apply,
        vissimStandstillDist_def, vissimReactionTime_def, vissimInitSpeed_def]
      dsimp [t_plan₁, p_plan]; rw [vissimTauMax_def, vissimInitSpeed_def]; norm_num; linarith
  have hinter2 : IsInterPlatoonRearEndSafe vissimStandstillDist vissimReactionTime
      p_ahead₂ (p₂ 0) (v₂ 0) (Icc 1 42) := by
    have hanti : AntitoneOn (cubicSpeed φ₂) (Icc t_plan₂ 42) :=
      antitoneOn_cubicSpeed_optimalLeaderCoeffs hfeas2.1 (by
        dsimp [t_plan₂, p_plan]; rw [vissimControlZoneLength_def, vissimInitSpeed_def,
          vissimTauMax_def]; norm_num)
    have hv_le15 : ∀ t ∈ Icc (1 : ℝ) 42, v₂ 0 t ≤ 15 := fun t ht_mem => by
      rw [hv2_lead]
      by_cases hlt : t < t_plan₂
      · rw [delayedLeaderSpeed_apply, ite_eq_left_iff.mpr (fun h => absurd hlt h),
          vissimInitSpeed_def]
      · have hge := le_of_not_gt hlt; rw [delayedLeaderSpeed_of_ge φ₂ hge]
        have h1 := hanti ⟨le_rfl, hfeas2.1.le⟩ ⟨hge, ht_mem.2⟩ hge
        rwa [hv2_plan, vissimInitSpeed_def] at h1
    have hp_le_lin : ∀ t ∈ Icc (1 : ℝ) 42, p₂ 0 t ≤ 15 * (t - 1) := fun t ht_mem => by
      rw [hp2_lead]
      by_cases hle : t ≤ t_plan₂
      · rw [delayedLeaderPosition_of_le hp2_plan hle, vissimInitSpeed_def]; linarith
      · have hge := le_of_not_ge hle; rw [delayedLeaderPosition_of_ge φ₂ hge]
        have hmono := monotoneOn_sub_slope (a := t_plan₂) (b := 42) (c := -15) (d₀ := -p_plan)
          (f := fun s => -cubicPosition φ₂ s) (f' := fun s => -cubicSpeed φ₂ s)
          (fun x _ => (hasDerivAt_cubicPosition φ₂ x).neg) fun x hx => by
            have h1 := hanti ⟨le_rfl, hfeas2.1.le⟩ hx hx.1
            rw [hv2_plan, vissimInitSpeed_def] at h1; linarith
        have hgle := hmono ⟨le_rfl, hfeas2.1.le⟩ ⟨hge, ht_mem.2⟩ hge
        simp only [Pi.sub_apply] at hgle; rw [hp2_plan] at hgle
        have hp_at : p_plan = 15 * (t_plan₂ - 1) := by
          dsimp [t_plan₂, p_plan]; rw [vissimInitSpeed_def, vissimTauMax_def]; ring
        linarith
    rw [isInterPlatoonRearEndSafe_iff]; intro t ht_mem
    rw [safeInterPlatoonDist_apply, vissimStandstillDist_def, vissimReactionTime_def]
    have hp_b := hp_le_lin t ht_mem; have hv_b := hv_le15 t ht_mem
    change 2 + 1 * v₂ 0 t ≤ (15 * t + 30) - p₂ 0 t; linarith
  have hlat : IsLateralSafeMin vissimLateralHeadway 42
      (lastMemberExitTime 42 (platoonSize 1) vissimIntraGap vissimVehicleLength (cubicSpeed φ₂ 42))
      (112 / 3)
      (lastMemberExitTime (112 / 3) (platoonSize 2) vissimIntraGap vissimVehicleLength
        (cubicSpeed φ₁ (112 / 3))) := by
    have hv1_f : cubicSpeed φ₁ (112 / 3) = 15 := by
      rw [cubicSpeed_optimalLeaderCoeffs_at_exit
        (by dsimp [t_plan₁]; rw [vissimTauMax_def]; norm_num)]
      dsimp [t_plan₁, p_plan]
      rw [vissimControlZoneLength_def, vissimInitSpeed_def, vissimTauMax_def]; norm_num
    rw [isLateralSafeMin_iff, isLateralSafeAfter_iff]; left
    rw [lastMemberExitTime_platoonSize, hv1_f, vissimLateralHeadway_def, vissimIntraGap_def,
      vissimVehicleLength_def]; norm_num
  have h0_mem : (0 : ℝ) ∈ Icc 0 (112 / 3) := ⟨le_rfl, by norm_num⟩
  have h1_icc : (1 : ℝ) ∈ Icc 1 42 := ⟨le_rfl, by norm_num⟩
  refine ⟨by rw [isBoundedDelay_iff, vissimTauMin_def, vissimTauMax_def]; norm_num,
    by rw [isBoundedDelay_iff, vissimTauMin_def, vissimTauMax_def]; norm_num,
    by rw [isBoundedOneWayDelay_iff, vissimTauMin_def, vissimTauMax_def]; norm_num,
    by rw [isBoundedOneWayDelay_iff, vissimTauMin_def, vissimTauMax_def]; norm_num,
    by rw [vissimTauMin_def, vissimTauMax_def]; norm_num,
    by rw [coordinatorUpdateTime_apply, requestArrivalTime_apply, vissimTauMax_def]; norm_num,
    hfol1.1, vissim_init_feasible hfol1.1 hfeas1.2.2.2.2.2.1
      (hinter1.mono (singleton_subset_iff.mpr h0_mem)),
    h1_mem, hfol1.2.2.2.2.1, hfol1.2.2.2.2.2, hfol1.2.1, hfol1.2.2.1,
    hp1_lead ▸ hfeas1.2.2.2.2.1, hfeas1.2.2.2.2.2.1, hp1_lead ▸ hfeas1.2.2.2.2.2.2.1,
    hfeas1.2.2.2.2.2.2.2.1, hfol1.2.2.2.1, hinter1,
    by dsimp [φ₂]; rw [optimalLeaderCoeffs_zero]; dsimp [t_plan₂, p_plan]
       rw [vissimInitSpeed_def, vissimTauMax_def, vissimControlZoneLength_def]; norm_num,
    hfol2.1, vissim_init_feasible hfol2.1 hfeas2.2.2.2.2.2.1
      (hinter2.mono (singleton_subset_iff.mpr h1_icc)),
    h2_mem, hfol2.2.2.2.2.1, hfol2.2.2.2.2.2, hfol2.2.1, hfol2.2.2.1,
    hp2_lead ▸ hfeas2.2.2.2.2.1, hfeas2.2.2.2.2.2.1, hp2_lead ▸ hfeas2.2.2.2.2.2.2.1,
    hfeas2.2.2.2.2.2.2.2.1, hfol2.2.2.2.1, hinter2, hlat, rfl, rfl, rfl, ?_⟩
  ext
  · change p₁ 0 0 = 0; rw [hp1_lead, hfeas1.2.2.2.2.1]
  · exact hfeas1.2.2.2.2.2.1
  · exact delayedLeaderControl_of_lt φ₁ (by rw [vissimTauMax_def]; norm_num)

end Papers.arxiv_2111_08080
