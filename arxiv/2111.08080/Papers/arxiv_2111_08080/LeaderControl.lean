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

public import Papers.arxiv_2111_08080.Modeling
public import Papers.arxiv_2111_08080.CubicSpline

import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Optimal Control of Platoon Leaders (Single-Level Exit-Time Optimization)

Formalization of Section 3.1 (``) of A M Ishtiaque Mahbub, Behdad
Chalaki, and Andreas A. Malikopoulos, *A Constrained Optimal Control Framework for Vehicle Platoons
with Delayed Communication* (`arXiv:2111.08080v1`), under standard Lean axioms.

## Main declarations

- **Compact box feasible exit-time interval**: `leaderBoxFeasibleInterval`,
  `mem_leaderBoxFeasibleInterval`, `isCompact_leaderBoxFeasibleInterval`,
  `nonempty_leaderBoxFeasibleInterval`, and admissibility/energy-optimality bridges to
  `Modeling.lean` (`leaderBox_trajectory_admissible_and_energy_optimal`).
- **Safety constraints on exit times**: `IsLeaderRearEndFeasible`, `leaderLastExitTime`,
  `IsLeaderLateralFeasible`, continuity (`continuousOn_leaderLastExitTime`), and closedness of the
  constrained feasible sets (`isClosed_inter_leaderRearEndFeasible`,
  `isClosed_Icc_inter_leaderRearEndFeasible`, `isClosed_inter_leaderLateralFeasible`).
- **Single-level constrained optimization**: `leaderSafeExitTimes`,
  `isCompact_leaderSafeExitTimes`, `isCompact_leaderSafeExitTimes_leaderBox`,
  `exists_isLeast_leaderSafeExitTimes`, `problem1_optimal_solution`, and
  `optimal_trajectory_synthesis`.
- **Coordinator information extraction and benchmarks**: `infoLeaderPosition`, `infoLeaderSpeed`,
  `infoLeaderControl`, `infoLastMemberPositionInZone`, `infoLastMemberPosition`,
  `infoLastExitTime`, `leaderSafeExitTimesFromInfo`, `problem1_optimal_solution_from_info`, the
  closed-form unconstrained optimum `sInf_leaderSafeExitTimes_of_isEmpty`, and the active
  multi-platoon non-vacuity witness `multiPlatoon_problem1_active_witness`.

## Source correspondence

* `main_v1.tex`, Section 3.1 (``):
  - Compact feasible interval `\mathcal{T}_i(t_i^0)` (lines 403, 410–436):
    `leaderBoxFeasibleInterval`, `isCompact_leaderBoxFeasibleInterval`,
    `nonempty_leaderBoxFeasibleInterval`, `leaderBox_trajectory_admissible_and_energy_optimal`.
  - Problem 1 (``) and Eq. (15) (``):
    `IsLeaderRearEndFeasible`, `leaderLastExitTime`, `IsLeaderLateralFeasible`,
    `leaderSafeExitTimes`, `isCompact_leaderSafeExitTimes_leaderBox`,
    `exists_isLeast_leaderSafeExitTimes`, `problem1_optimal_solution`.
  - Remark 3.1 (lines 405–407): `optimal_trajectory_synthesis`.
  - Definition 2.3 (``) and Remark 2.3 trajectory reconstruction:
    `infoLeaderPosition`, `infoLeaderSpeed`, `infoLeaderControl`, `infoLastMemberPosition`,
    `infoLastExitTime`, `leaderSafeExitTimesFromInfo`, `problem1_optimal_solution_from_info`.

## Formalization Notes

See `Papers/arxiv_2111_08080/CubicSpline.lean` for the algebraic discrepancies in the raw bound
formulas (`` and ``). The feasible box interval
`leaderBoxFeasibleInterval` uses the corrected exact bounds `minFeasibleExitTime` and
`maxFeasibleExitTimePrimary`.
-/

@[expose] public section

namespace Papers.arxiv_2111_08080

open MeasureTheory Set

/-! ### 1. Compact Feasible Exit-Time Interval -/

/-- Primary compact box feasible exit-time interval computed at entry time `t₀` for travel
distance `L`, entry speed `v₀`, speed limits `[v_min, v_max]`, and acceleration limits
`[u_min, u_max]`. -/
noncomputable def leaderBoxFeasibleInterval (t₀ L v₀ v_min v_max u_min u_max : ℝ) : Set ℝ :=
  Set.Icc (minFeasibleExitTime t₀ L v₀ v_max u_max)
    (maxFeasibleExitTimePrimary t₀ L v₀ v_min u_min)

theorem leaderBoxFeasibleInterval_def :
    leaderBoxFeasibleInterval = fun t₀ L v₀ v_min v_max u_min u_max =>
      Set.Icc (minFeasibleExitTime t₀ L v₀ v_max u_max)
        (maxFeasibleExitTimePrimary t₀ L v₀ v_min u_min) :=
  rfl

theorem leaderBoxFeasibleInterval_eq_Icc (t₀ L v₀ v_min v_max u_min u_max : ℝ) :
    leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max =
      Set.Icc (minFeasibleExitTime t₀ L v₀ v_max u_max)
        (maxFeasibleExitTimePrimary t₀ L v₀ v_min u_min) :=
  rfl

@[simp, grind =]
theorem mem_leaderBoxFeasibleInterval {t₀ L v₀ v_min v_max u_min u_max t_f : ℝ} :
    t_f ∈ leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max ↔
      minFeasibleExitTime t₀ L v₀ v_max u_max ≤ t_f ∧
        t_f ≤ maxFeasibleExitTimePrimary t₀ L v₀ v_min u_min :=
  Set.mem_Icc

theorem isClosed_leaderBoxFeasibleInterval (t₀ L v₀ v_min v_max u_min u_max : ℝ) :
    IsClosed (leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max) :=
  isClosed_Icc

theorem isCompact_leaderBoxFeasibleInterval (t₀ L v₀ v_min v_max u_min u_max : ℝ) :
    IsCompact (leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max) :=
  isCompact_Icc

/-- The constant-speed cruising exit time `t₀ + L / v₀` lies in `leaderBoxFeasibleInterval`. -/
theorem cruisingExitTime_mem_leaderBoxFeasibleInterval
    {t₀ L v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < L)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    t₀ + L / v₀ ∈ leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max := by
  have hmem := cruisingExitTime_mem_Icc_primary (t₀ := t₀) (p₀ := 0) (p_f := L)
    (by linarith) hv_min hv₀_min hv₀_max hu_min hu_max
  simpa [leaderBoxFeasibleInterval_eq_Icc] using hmem

/-- Nonemptiness of the primary feasible exit-time interval under standard positive parameters. -/
theorem nonempty_leaderBoxFeasibleInterval
    {t₀ L v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < L)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    (leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max).Nonempty :=
  ⟨t₀ + L / v₀,
    cruisingExitTime_mem_leaderBoxFeasibleInterval hL hv_min hv₀_min hv₀_max hu_min hu_max⟩

theorem entry_lt_of_mem_leaderBoxFeasibleInterval
    {t₀ L v₀ v_min v_max u_min u_max t_f : ℝ} (hL : 0 < L)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (ht_mem : t_f ∈ leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max) :
    t₀ < t_f :=
  lt_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max ht_mem

theorem leaderBoxFeasibleInterval_subset_Ioi
    {t₀ L v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < L)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max) :
    leaderBoxFeasibleInterval t₀ L v₀ v_min v_max u_min u_max ⊆ Set.Ioi t₀ :=
  fun _ ht_mem => entry_lt_of_mem_leaderBoxFeasibleInterval hL hv_min hv₀_min hv₀_max ht_mem

/-- Every cubic polynomial trajectory `(cubicPosition φ, cubicSpeed φ, cubicControl φ)` satisfies
the global double-integrator equations. -/
theorem isDoubleIntegrator_cubic (φ : Fin 4 → ℝ) :
    IsDoubleIntegrator (cubicPosition φ) (cubicSpeed φ) (cubicControl φ) :=
  (isDoubleIntegrator_iff _ _ _).mpr fun t =>
    ⟨hasDerivAt_cubicPosition φ t, hasDerivAt_cubicSpeed φ t⟩

/-- Every cubic polynomial trajectory satisfies the double-integrator equations on any time set
`s`. -/
theorem isDoubleIntegratorOn_cubic (φ : Fin 4 → ℝ) (s : Set ℝ) :
    IsDoubleIntegratorOn (cubicPosition φ) (cubicSpeed φ) (cubicControl φ) s :=
  (isDoubleIntegrator_cubic φ).isDoubleIntegratorOn s

theorem satisfiesControlBounds_of_mem_leaderBoxFeasibleInterval
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max) :
    SatisfiesControlBounds u_min u_max
      (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Set.Icc t₀ t_f) := by
  have h := feasibleControlAndSpeed_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max hu_min hu_max
    ht_mem
  exact (satisfiesControlBounds_iff _ _ _ _).mpr fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩

theorem satisfiesSpeedBounds_of_mem_leaderBoxFeasibleInterval
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max) :
    SatisfiesSpeedBounds v_min v_max
      (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Set.Icc t₀ t_f) := by
  have h := feasibleControlAndSpeed_of_mem_leaderBoxFeasibleInterval
    (t₀ := t₀) (t_f := t_f) (p₀ := p₀) (p_f := p_f) (v₀ := v₀)
    (v_min := v_min) (v_max := v_max) (u_min := u_min) (u_max := u_max)
    hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem
  exact (satisfiesSpeedBounds_iff _ _ _ _).mpr
    ⟨hv_min, fun t ht => ⟨(h t ht).2.2.1, (h t ht).2.2.2⟩⟩
where
  feasibleControlAndSpeed_of_mem_leaderBoxFeasibleInterval :=
    @feasibleControlAndSpeed_of_mem_Icc_primary

theorem exitSpeed_pos_of_mem_leaderBoxFeasibleInterval
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max) :
    0 < cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f :=
  exitSpeed_pos_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem

theorem exitSpeed_ne_zero_of_mem_leaderBoxFeasibleInterval
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0 :=
  ne_of_gt (exitSpeed_pos_of_mem_leaderBoxFeasibleInterval
    hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem)

theorem strictMonoOn_cubicPosition_of_mem_leaderBoxFeasibleInterval
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max) :
    StrictMonoOn (cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Set.Icc t₀ t_f) := by
  have ht := entry_lt_of_mem_leaderBoxFeasibleInterval hL hv_min hv₀_min hv₀_max ht_mem
  have hspd := satisfiesSpeedBounds_of_mem_leaderBoxFeasibleInterval
    hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem
  exact strictMonoOn_cubicPosition_optimalLeaderCoeffs ht hv_min hv₀_min
    ((satisfiesSpeedBounds_iff _ _ _ _).mp hspd |>.2 t_f (right_mem_Icc.mpr ht.le)).1

/-- Complete admissibility, boundary satisfaction, and energy optimality of the cubic trajectory
synthesized from any exit time `t_f ∈ leaderBoxFeasibleInterval`. -/
theorem leaderBox_trajectory_admissible_and_energy_optimal
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max) :
    let φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀
    t₀ < t_f ∧
      IsDoubleIntegrator (cubicPosition φ) (cubicSpeed φ) (cubicControl φ) ∧
      IsDoubleIntegratorOn (cubicPosition φ) (cubicSpeed φ) (cubicControl φ) (Set.Icc t₀ t_f) ∧
      SatisfiesControlBounds u_min u_max (cubicControl φ) (Set.Icc t₀ t_f) ∧
      SatisfiesSpeedBounds v_min v_max (cubicSpeed φ) (Set.Icc t₀ t_f) ∧
      cubicPosition φ t₀ = p₀ ∧
      cubicSpeed φ t₀ = v₀ ∧
      cubicPosition φ t_f = p_f ∧
      cubicControl φ t_f = 0 ∧
      ∀ {p v u : ℝ → ℝ} {F : Finset ℝ},
        p t₀ = p₀ → v t₀ = v₀ → p t_f = p_f →
        ContinuousOn p (Set.Icc t₀ t_f) → ContinuousOn v (Set.Icc t₀ t_f) →
        IntervalIntegrable u volume t₀ t_f →
        IntervalIntegrable (fun t => (u t) ^ 2) volume t₀ t_f →
        (∀ t ∈ Set.Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) →
        doubleIntegratorEnergy t₀ t_f (cubicControl φ) ≤ doubleIntegratorEnergy t₀ t_f u := by
  have ht := entry_lt_of_mem_leaderBoxFeasibleInterval hL hv_min hv₀_min hv₀_max ht_mem
  refine ⟨ht, isDoubleIntegrator_cubic _, isDoubleIntegratorOn_cubic _ _,
    satisfiesControlBounds_of_mem_leaderBoxFeasibleInterval
      hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem,
    satisfiesSpeedBounds_of_mem_leaderBoxFeasibleInterval
      hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem,
    cubicPosition_optimalLeaderCoeffs_entry t₀ t_f p₀ p_f v₀,
    cubicSpeed_optimalLeaderCoeffs_entry t₀ t_f p₀ p_f v₀,
    cubicPosition_optimalLeaderCoeffs_exit ht p₀ p_f v₀,
    cubicControl_optimalLeaderCoeffs_exit t₀ t_f p₀ p_f v₀, ?_⟩
  intro p v u F hp₀ hv₀ hp_f hp_cont hv_cont hu_int hu_sq_int hderiv
  exact optimalLeaderCoeffs_energy_minimizer ht hp₀ hv₀ hp_f hp_cont hv_cont hu_int hu_sq_int hderiv

/-- Characterization of `SatisfiesControlBounds` and `SatisfiesSpeedBounds` via
`leaderBoxFeasibleInterval` when `9 * v₀² + 12 * (p_f - p₀) * u_min < 0`. -/
theorem satisfiesControlAndSpeed_iff_mem_leaderBoxFeasibleInterval_of_disc_neg
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (ht : t₀ < t_f) (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (hdisc : 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min < 0) :
    (SatisfiesControlBounds u_min u_max
        (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Set.Icc t₀ t_f) ∧
      SatisfiesSpeedBounds v_min v_max
        (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Set.Icc t₀ t_f)) ↔
      t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max := by
  rw [satisfiesControlBounds_iff, satisfiesSpeedBounds_iff, leaderBoxFeasibleInterval_eq_Icc,
    ← feasibleControlAndSpeed_iff_mem_Icc_primary_of_disc_neg
      ht hL hv_min hv₀_min hv₀_max hu_min hu_max hdisc]
  constructor
  · rintro ⟨hu, _, hv⟩ t ht_mem
    exact ⟨(hu t ht_mem).1, (hu t ht_mem).2, (hv t ht_mem).1, (hv t ht_mem).2⟩
  · intro h
    exact ⟨fun t ht_mem => ⟨(h t ht_mem).1, (h t ht_mem).2.1⟩,
      hv_min, fun t ht_mem => ⟨(h t ht_mem).2.2.1, (h t ht_mem).2.2.2⟩⟩

/-- Characterization of `SatisfiesControlBounds` and `SatisfiesSpeedBounds` via
`leaderBoxFeasibleInterval` whenever `v₀ ≤ 4 * v_min`. -/
theorem satisfiesControlAndSpeed_iff_mem_leaderBoxFeasibleInterval_of_le_four_mul
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (ht : t₀ < t_f) (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) (hfour : v₀ ≤ 4 * v_min) :
    (SatisfiesControlBounds u_min u_max
        (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Set.Icc t₀ t_f) ∧
      SatisfiesSpeedBounds v_min v_max
        (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Set.Icc t₀ t_f)) ↔
      t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max := by
  rw [satisfiesControlBounds_iff, satisfiesSpeedBounds_iff, leaderBoxFeasibleInterval_eq_Icc,
    ← feasibleControlAndSpeed_iff_mem_Icc_primary_of_le_four_mul
      ht hL hv_min hv₀_min hv₀_max hu_min hu_max hfour]
  constructor
  · rintro ⟨hu, _, hv⟩ t ht_mem
    exact ⟨(hu t ht_mem).1, (hu t ht_mem).2, (hv t ht_mem).1, (hv t ht_mem).2⟩
  · intro h
    exact ⟨fun t ht_mem => ⟨(h t ht_mem).1, (h t ht_mem).2.1⟩,
      hv_min, fun t ht_mem => ⟨(h t ht_mem).2.2.1, (h t ht_mem).2.2.2⟩⟩

/-! ### 2. Rear-End and Lateral Safety Constraints and Closedness -/

/-- Inter-platoon rear-end safety feasibility of leader `i` with candidate exit time `t_f` against a
preceding same-lane platoon's last-vehicle trajectory `p_last_k` on overlap horizon
`[t₀, min t_f t_end_k]`. -/
noncomputable def IsLeaderRearEndFeasible
    (t₀ p₀ p_f v₀ γ φ_react : ℝ) (p_last_k : ℝ → ℝ) (t_end_k t_f : ℝ) : Prop :=
  IsInterPlatoonRearEndSafe γ φ_react p_last_k
    (cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
    (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
    (Set.Icc t₀ (min t_f t_end_k))

theorem isLeaderRearEndFeasible_def :
    IsLeaderRearEndFeasible = fun t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f =>
      IsInterPlatoonRearEndSafe γ φ_react p_last_k
        (cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
        (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
        (Set.Icc t₀ (min t_f t_end_k)) :=
  rfl

@[simp, grind =]
theorem isLeaderRearEndFeasible_iff
    (t₀ p₀ p_f v₀ γ φ_react : ℝ) (p_last_k : ℝ → ℝ) (t_end_k t_f : ℝ) :
    IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f ↔
      IsInterPlatoonRearEndSafe γ φ_react p_last_k
        (cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
        (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
        (Set.Icc t₀ (min t_f t_end_k)) :=
  Iff.rfl

/-- When the preceding platoon remains active at least until `t_f`, the overlap horizon reduces to
`[t₀, t_f]`. -/
theorem isLeaderRearEndFeasible_iff_Icc_exit_of_le
    {t₀ p₀ p_f v₀ γ φ_react : ℝ} {p_last_k : ℝ → ℝ} {t_end_k t_f : ℝ} (h : t_f ≤ t_end_k) :
    IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f ↔
      IsInterPlatoonRearEndSafe γ φ_react p_last_k
        (cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
        (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))
        (Set.Icc t₀ t_f) := by
  rw [isLeaderRearEndFeasible_iff, min_eq_left h]

/-- If the preceding platoon already cleared the control zone before `t₀`, rear-end safety holds
vacuously for every candidate exit time. -/
theorem isLeaderRearEndFeasible_of_lt
    {t₀ p₀ p_f v₀ γ φ_react : ℝ} {p_last_k : ℝ → ℝ} {t_end_k t_f : ℝ} (h : t_end_k < t₀) :
    IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f := by
  rw [isLeaderRearEndFeasible_iff, isInterPlatoonRearEndSafe_iff]
  intro t ht
  have hlt : min t_f t_end_k < t₀ := lt_of_le_of_lt (min_le_right _ _) h
  exact False.elim ((not_le_of_gt hlt) (ht.1.trans ht.2))

/-- Unit-interval rescaling equivalence for `IsLeaderRearEndFeasible` when `t₀ ≤ t_f` and
`t₀ ≤ t_end_k`. -/
theorem isLeaderRearEndFeasible_iff_rescaled
    {t₀ p₀ p_f v₀ γ φ_react : ℝ} {p_last_k : ℝ → ℝ} {t_end_k t_f : ℝ}
    (htf : t₀ ≤ t_f) (hend : t₀ ≤ t_end_k) :
    IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        let τ := t₀ + s * (min t_f t_end_k - t₀)
        safeInterPlatoonDist γ φ_react
            (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) τ) ≤
          p_last_k τ - cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) τ := by
  rw [isLeaderRearEndFeasible_iff, isInterPlatoonRearEndSafe_iff]
  have hmin : t₀ ≤ min t_f t_end_k := le_min htf hend
  constructor
  · intro h s hs
    have hτ_lo : t₀ ≤ t₀ + s * (min t_f t_end_k - t₀) := by
      nlinarith [hs.1, sub_nonneg.mpr hmin]
    have hτ_hi : t₀ + s * (min t_f t_end_k - t₀) ≤ min t_f t_end_k := by
      nlinarith [hs.2, sub_nonneg.mpr hmin]
    exact h _ ⟨hτ_lo, hτ_hi⟩
  · intro h t ht
    rcases eq_or_lt_of_le hmin with heq | hlt
    · have ht0 : t = t₀ := le_antisymm (ht.2.trans heq.symm.le) ht.1
      subst ht0
      simpa using h 0 ⟨le_rfl, zero_le_one⟩
    · have hden : 0 < min t_f t_end_k - t₀ := sub_pos.mpr hlt
      let s := (t - t₀) / (min t_f t_end_k - t₀)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hden.le
      have hs1 : s ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right ht.2 t₀)
      have hτ : t₀ + s * (min t_f t_end_k - t₀) = t := by
        dsimp [s]
        rw [div_mul_cancel₀ _ hden.ne']
        ring
      simpa [hτ] using h s ⟨hs0, hs1⟩

private lemma isClosed_sep_leaderRearEndFeasible
    {t₀ p₀ p_f v₀ γ φ_react B : ℝ} {p_last_k : ℝ → ℝ} {t_end_k : ℝ} {T_box : Set ℝ}
    (hT_closed : IsClosed T_box) (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hB : ∀ t_f ∈ T_box, min t_f t_end_k ≤ B)
    (hp_cont : ContinuousOn p_last_k (Set.Icc t₀ B)) :
    IsClosed {t_f ∈ T_box |
      IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f} := by
  by_cases hend : t_end_k < t₀
  · have h_eq : {t_f ∈ T_box |
        IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f} = T_box := by
      ext t_f
      exact ⟨fun h => h.1, fun h => ⟨h, isLeaderRearEndFeasible_of_lt hend⟩⟩
    rw [h_eq]
    exact hT_closed
  · push Not at hend
    have h_eq : {t_f ∈ T_box |
        IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f} =
        ⋂ s ∈ Set.Icc (0 : ℝ) 1,
          {t_f ∈ T_box |
            safeInterPlatoonDist γ φ_react
                (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)
                  (t₀ + s * (min t_f t_end_k - t₀))) ≤
              p_last_k (t₀ + s * (min t_f t_end_k - t₀)) -
                cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)
                  (t₀ + s * (min t_f t_end_k - t₀))} := by
      ext t_f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro ⟨htf, hrear⟩ s hs
        exact ⟨htf, (isLeaderRearEndFeasible_iff_rescaled (hT_sub htf).le hend).mp hrear s hs⟩
      · intro h
        have htf : t_f ∈ T_box := (h 0 ⟨le_rfl, zero_le_one⟩).1
        refine ⟨htf, (isLeaderRearEndFeasible_iff_rescaled (hT_sub htf).le hend).mpr ?_⟩
        intro s hs
        exact (h s hs).2
    rw [h_eq]
    refine isClosed_biInter fun s hs => ?_
    let τ : ℝ → ℝ := fun t_f => t₀ + s * (min t_f t_end_k - t₀)
    have hτ_cont : Continuous τ :=
      continuous_const.add (continuous_const.mul ((continuous_id.min continuous_const).sub
        continuous_const))
    have hpair_contOn : ContinuousOn (fun t_f => (t_f, τ t_f)) T_box :=
      (continuous_id.prodMk hτ_cont).continuousOn
    have hpair_maps : Set.MapsTo (fun t_f => (t_f, τ t_f)) T_box (Set.Ioi t₀ ×ˢ Set.univ) :=
      fun t_f htf => ⟨hT_sub htf, trivial⟩
    have hτ_maps : Set.MapsTo τ T_box (Set.Icc t₀ B) := by
      intro t_f htf
      have hmin : t₀ ≤ min t_f t_end_k := le_min (hT_sub htf).le hend
      have hsub : 0 ≤ min t_f t_end_k - t₀ := sub_nonneg.mpr hmin
      refine ⟨by dsimp [τ]; nlinarith [hs.1], ?_⟩
      have hle : τ t_f ≤ min t_f t_end_k := by dsimp [τ]; nlinarith [hs.2]
      exact hle.trans (hB t_f htf)
    have hpos_cont : ContinuousOn
        (fun t_f => cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) (τ t_f)) T_box := by
      simpa only [Function.comp_def] using
        (continuousOn_cubicPosition_optimalLeaderCoeffs t₀ p₀ p_f v₀).comp
          hpair_contOn hpair_maps
    have hvel_cont : ContinuousOn
        (fun t_f => cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) (τ t_f)) T_box := by
      simpa only [Function.comp_def] using
        (continuousOn_cubicSpeed_optimalLeaderCoeffs t₀ p₀ p_f v₀).comp
          hpair_contOn hpair_maps
    have hp_last_cont : ContinuousOn (fun t_f => p_last_k (τ t_f)) T_box :=
      hp_cont.comp hτ_cont.continuousOn hτ_maps
    have hlhs_cont : ContinuousOn
        (fun t_f => safeInterPlatoonDist γ φ_react
          (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) (τ t_f))) T_box := by
      simp only [safeInterPlatoonDist_apply]
      exact continuousOn_const.add (continuousOn_const.mul hvel_cont)
    have hrhs_cont : ContinuousOn
        (fun t_f => p_last_k (τ t_f) -
          cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) (τ t_f)) T_box :=
      hp_last_cont.sub hpos_cont
    exact hT_closed.isClosed_le hlhs_cont hrhs_cont

/-- On any closed candidate exit-time set `T_box ⊆ (t₀, ∞)`, the rear-end safe subset against a
preceding trajectory continuous on `[t₀, t_end_k]` is closed. -/
theorem isClosed_inter_leaderRearEndFeasible
    {t₀ p₀ p_f v₀ γ φ_react : ℝ} {p_last_k : ℝ → ℝ} {t_end_k : ℝ} {T_box : Set ℝ}
    (hT_closed : IsClosed T_box) (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hp_cont : ContinuousOn p_last_k (Set.Icc t₀ t_end_k)) :
    IsClosed {t_f ∈ T_box |
      IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f} :=
  isClosed_sep_leaderRearEndFeasible hT_closed hT_sub (fun _ _ => min_le_right _ _) hp_cont

/-- Interval variant of `isClosed_inter_leaderRearEndFeasible` requiring continuity of `p_last_k`
only on `[t₀, min t_hi t_end_k]`. -/
theorem isClosed_Icc_inter_leaderRearEndFeasible
    {t₀ p₀ p_f v₀ γ φ_react t_lo t_hi : ℝ} {p_last_k : ℝ → ℝ} {t_end_k : ℝ}
    (ht_lo : t₀ < t_lo)
    (hp_cont : ContinuousOn p_last_k (Set.Icc t₀ (min t_hi t_end_k))) :
    IsClosed {t_f ∈ Set.Icc t_lo t_hi |
      IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react p_last_k t_end_k t_f} :=
  isClosed_sep_leaderRearEndFeasible isClosed_Icc (fun _ ht => lt_of_lt_of_le ht_lo ht.1)
    (fun _ ht => min_le_min_right t_end_k ht.2) hp_cont

/-- Last-member exit time of platoon `i` induced by candidate leader exit time `t_f`. -/
noncomputable def leaderLastExitTime
    (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c t_f : ℝ) : ℝ :=
  lastMemberExitTime t_f M_i Δ_i l_c (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f)

theorem leaderLastExitTime_def :
    leaderLastExitTime = fun t₀ p₀ p_f v₀ M_i Δ_i l_c t_f =>
      lastMemberExitTime t_f M_i Δ_i l_c
        (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f) :=
  rfl

@[simp, grind =]
theorem leaderLastExitTime_apply (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c t_f : ℝ) :
    leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f =
      lastMemberExitTime t_f M_i Δ_i l_c
        (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f) :=
  rfl

theorem leaderLastExitTime_one (t₀ p₀ p_f v₀ Δ_i l_c t_f : ℝ) :
    leaderLastExitTime t₀ p₀ p_f v₀ 1 Δ_i l_c t_f = t_f := by
  rw [leaderLastExitTime_apply, lastMemberExitTime_one]

theorem leaderLastExitTime_platoonSize (t₀ p₀ p_f v₀ : ℝ) (m_i : ℕ) (Δ_i l_c t_f : ℝ) :
    leaderLastExitTime t₀ p₀ p_f v₀ (platoonSize m_i) Δ_i l_c t_f =
      t_f + (m_i : ℝ) * (Δ_i + l_c) /
        cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f := by
  rw [leaderLastExitTime_apply, lastMemberExitTime_platoonSize]

theorem leaderLastExitTime_ge {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c t_f : ℝ}
    (hgap : 0 ≤ Δ_i + l_c)
    (hv : 0 < cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f) :
    t_f ≤ leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f :=
  lastMemberExitTime_ge hgap hv

/-- Continuity of `t_f ↦ leaderLastExitTime ... t_f` on any subset `T_box ⊆ (t₀, ∞)` where the
leader's exit speed does not vanish. -/
theorem continuousOn_leaderLastExitTime
    {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c : ℝ} {T_box : Set ℝ}
    (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hvel : ∀ t_f ∈ T_box, cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0) :
    ContinuousOn (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c) T_box := by
  have heq : ∀ t_f ∈ T_box,
      leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f =
        t_f + ((M_i - 1 : ℕ) : ℝ) * (Δ_i + l_c) /
          cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f := fun t_f _ => by
    rw [leaderLastExitTime_apply, lastMemberExitTime_apply]
  refine ContinuousOn.congr ?_ heq
  have hspd : ContinuousOn (fun t_f => cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f)
      T_box := (continuousOn_exitSpeed_optimalLeaderCoeffs t₀ p₀ p_f v₀).mono hT_sub
  exact continuousOn_id.add (continuousOn_const.div hspd hvel)

/-- Lateral safety feasibility of platoon `i` with candidate exit time `t_f` against a
conflicting platoon `k` with leader exit time `t_k_f` and last-member exit time `t_k_last_f`. -/
noncomputable def IsLeaderLateralFeasible
    (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c t_h t_k_f t_k_last_f t_f : ℝ) : Prop :=
  IsLateralSafeMin t_h t_f (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f) t_k_f t_k_last_f

theorem isLeaderLateralFeasible_def :
    IsLeaderLateralFeasible = fun t₀ p₀ p_f v₀ M_i Δ_i l_c t_h t_k_f t_k_last_f t_f =>
      IsLateralSafeMin t_h t_f (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f)
        t_k_f t_k_last_f :=
  rfl

@[simp, grind =]
theorem isLeaderLateralFeasible_iff
    (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c t_h t_k_f t_k_last_f t_f : ℝ) :
    IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h t_k_f t_k_last_f t_f ↔
      IsLateralSafeMin t_h t_f (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f)
        t_k_f t_k_last_f :=
  Iff.rfl

theorem isLeaderLateralFeasible_iff_cases
    (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c t_h t_k_f t_k_last_f t_f : ℝ) :
    IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h t_k_f t_k_last_f t_f ↔
      IsLateralSafeAfter t_h t_f t_k_last_f ∨
        IsLateralSafeBefore t_h t_k_f (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f) := by
  rw [isLeaderLateralFeasible_iff, isLateralSafeMin_iff]

theorem isLeaderLateralFeasible_exclusive_cases
    {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c t_h t_k_f t_k_last_f t_f : ℝ}
    (hth : 0 < t_h) (hgap : 0 ≤ Δ_i + l_c)
    (hv : 0 < cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f)
    (hk : t_k_f ≤ t_k_last_f)
    (hsafe : IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h t_k_f t_k_last_f t_f) :
    (IsLateralSafeAfter t_h t_f t_k_last_f ∧
        ¬ IsLateralSafeBefore t_h t_k_f (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f)) ∨
      (IsLateralSafeBefore t_h t_k_f (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f) ∧
        ¬ IsLateralSafeAfter t_h t_f t_k_last_f) :=
  isLateralSafeMin_exclusive_cases hth (leaderLastExitTime_ge hgap hv) hk hsafe

/-- On any closed subset `T_box ⊆ (t₀, ∞)` where the leader's exit speed does not vanish, the
lateral safety feasible set against a conflicting platoon is closed. -/
theorem isClosed_inter_leaderLateralFeasible
    {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c t_h t_k_f t_k_last_f : ℝ} {T_box : Set ℝ}
    (hT_closed : IsClosed T_box) (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hvel : ∀ t_f ∈ T_box, cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0) :
    IsClosed {t_f ∈ T_box |
      IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h t_k_f t_k_last_f t_f} := by
  have hlast_cont := continuousOn_leaderLastExitTime (M_i := M_i) (Δ_i := Δ_i) (l_c := l_c)
    hT_sub hvel
  have h_eq : {t_f ∈ T_box |
      IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h t_k_f t_k_last_f t_f} =
      {t_f ∈ T_box | t_h ≤ t_f - t_k_last_f} ∪
        {t_f ∈ T_box |
          t_h ≤ t_k_f - leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_f} := by
    ext t_f
    simp only [Set.mem_ofPred_eq, Set.mem_union, isLeaderLateralFeasible_iff_cases,
      isLateralSafeAfter_iff, isLateralSafeBefore_iff]
    exact and_or_left
  rw [h_eq]
  refine (hT_closed.isClosed_le continuousOn_const
      (continuousOn_id.sub continuousOn_const)).union
    (hT_closed.isClosed_le continuousOn_const (continuousOn_const.sub hlast_cont))

/-! ### 3. Constrained Exit-Time Feasible Set, Compactness, and Optimal Solution -/

/-- Constrained feasible exit-time set for the single-level leader optimization problem over a
candidate box `T_box`, enforcing rear-end safety against preceding platoons indexed by `ι_rear`
and lateral safety against conflicting platoons indexed by `ι_lat`. -/
noncomputable def leaderSafeExitTimes
    {ι_rear ι_lat : Type*}
    (T_box : Set ℝ)
    (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c γ φ_react t_h : ℝ)
    (p_last : ι_rear → ℝ → ℝ) (t_end : ι_rear → ℝ)
    (t_lat_f t_lat_last_f : ι_lat → ℝ) : Set ℝ :=
  {t_f ∈ T_box |
    (∀ k : ι_rear, IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react (p_last k) (t_end k) t_f) ∧
    (∀ k : ι_lat, IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h
      (t_lat_f k) (t_lat_last_f k) t_f)}

theorem leaderSafeExitTimes_def {ι_rear ι_lat : Type*} :
    @leaderSafeExitTimes ι_rear ι_lat =
      fun T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h p_last t_end t_lat_f t_lat_last_f =>
        {t_f ∈ T_box |
          (∀ k : ι_rear,
            IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react (p_last k) (t_end k) t_f) ∧
          (∀ k : ι_lat,
            IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h
              (t_lat_f k) (t_lat_last_f k) t_f)} :=
  rfl

@[simp, grind =]
theorem mem_leaderSafeExitTimes
    {ι_rear ι_lat : Type*}
    {T_box : Set ℝ} {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ} {t_f : ℝ} :
    t_f ∈ leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
        p_last t_end t_lat_f t_lat_last_f ↔
      t_f ∈ T_box ∧
        (∀ k : ι_rear,
          IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react (p_last k) (t_end k) t_f) ∧
        (∀ k : ι_lat,
          IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h
            (t_lat_f k) (t_lat_last_f k) t_f) :=
  Iff.rfl

theorem leaderSafeExitTimes_subset
    {ι_rear ι_lat : Type*}
    (T_box : Set ℝ) (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c γ φ_react t_h : ℝ)
    (p_last : ι_rear → ℝ → ℝ) (t_end : ι_rear → ℝ)
    (t_lat_f t_lat_last_f : ι_lat → ℝ) :
    leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f ⊆ T_box :=
  fun _ h => h.1

theorem leaderSafeExitTimes_eq_self_of_isEmpty
    {ι_rear ι_lat : Type*} [IsEmpty ι_rear] [IsEmpty ι_lat]
    (T_box : Set ℝ) (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c γ φ_react t_h : ℝ)
    (p_last : ι_rear → ℝ → ℝ) (t_end : ι_rear → ℝ)
    (t_lat_f t_lat_last_f : ι_lat → ℝ) :
    leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f = T_box := by
  ext t_f
  simp

private lemma leaderSafeExitTimes_eq_inter
    {ι_rear ι_lat : Type*}
    (T_box : Set ℝ) (t₀ p₀ p_f v₀ : ℝ) (M_i : ℕ) (Δ_i l_c γ φ_react t_h : ℝ)
    (p_last : ι_rear → ℝ → ℝ) (t_end : ι_rear → ℝ)
    (t_lat_f t_lat_last_f : ι_lat → ℝ) :
    leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
        p_last t_end t_lat_f t_lat_last_f =
      T_box ∩
        (⋂ k : ι_rear, {t_f ∈ T_box |
          IsLeaderRearEndFeasible t₀ p₀ p_f v₀ γ φ_react (p_last k) (t_end k) t_f}) ∩
        (⋂ k : ι_lat, {t_f ∈ T_box |
          IsLeaderLateralFeasible t₀ p₀ p_f v₀ M_i Δ_i l_c t_h
            (t_lat_f k) (t_lat_last_f k) t_f}) := by
  ext t_f
  simp only [mem_leaderSafeExitTimes, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hT, h1, h2⟩ => ⟨⟨hT, fun k => ⟨hT, h1 k⟩⟩, fun k => ⟨hT, h2 k⟩⟩,
    fun ⟨⟨hT, h1⟩, h2⟩ => ⟨hT, fun k => (h1 k).2, fun k => (h2 k).2⟩⟩

/-- Closedness of `leaderSafeExitTimes` over any closed box `T_box ⊆ (t₀, ∞)` with nonvanishing
exit speeds and continuous preceding trajectories on `[t₀, t_end k]`. -/
theorem isClosed_leaderSafeExitTimes
    {ι_rear ι_lat : Type*}
    {T_box : Set ℝ} {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (hT_closed : IsClosed T_box) (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hvel : ∀ t_f ∈ T_box, cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k) (Set.Icc t₀ (t_end k))) :
    IsClosed (leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f) := by
  rw [leaderSafeExitTimes_eq_inter]
  refine (hT_closed.inter (isClosed_iInter fun k =>
    isClosed_inter_leaderRearEndFeasible hT_closed hT_sub (hp_cont k))).inter
    (isClosed_iInter fun k => isClosed_inter_leaderLateralFeasible hT_closed hT_sub hvel)

/-- Interval variant of `isClosed_leaderSafeExitTimes` requiring continuity of each `p_last k`
only on `[t₀, min t_hi (t_end k)]`. -/
theorem isClosed_leaderSafeExitTimes_Icc
    {ι_rear ι_lat : Type*}
    {t_lo t_hi t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (ht_lo : t₀ < t_lo)
    (hvel : ∀ t_f ∈ Set.Icc t_lo t_hi,
      cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k) (Set.Icc t₀ (min t_hi (t_end k)))) :
    IsClosed (leaderSafeExitTimes (Set.Icc t_lo t_hi) t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f) := by
  rw [leaderSafeExitTimes_eq_inter]
  have hT_sub : Set.Icc t_lo t_hi ⊆ Set.Ioi t₀ := fun _ ht => lt_of_lt_of_le ht_lo ht.1
  refine (isClosed_Icc.inter (isClosed_iInter fun k =>
    isClosed_Icc_inter_leaderRearEndFeasible ht_lo (hp_cont k))).inter
    (isClosed_iInter fun k => isClosed_inter_leaderLateralFeasible isClosed_Icc hT_sub hvel)

/-- Compactness of `leaderSafeExitTimes` over any compact box `T_box ⊆ (t₀, ∞)` with nonvanishing
exit speeds and continuous preceding trajectories on `[t₀, t_end k]`. -/
theorem isCompact_leaderSafeExitTimes
    {ι_rear ι_lat : Type*}
    {T_box : Set ℝ} {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (hT_compact : IsCompact T_box) (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hvel : ∀ t_f ∈ T_box, cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k) (Set.Icc t₀ (t_end k))) :
    IsCompact (leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f) :=
  hT_compact.of_isClosed_subset
    (isClosed_leaderSafeExitTimes hT_compact.isClosed hT_sub hvel hp_cont)
    (leaderSafeExitTimes_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Interval variant of `isCompact_leaderSafeExitTimes` requiring continuity of each `p_last k`
only on `[t₀, min t_hi (t_end k)]`. -/
theorem isCompact_leaderSafeExitTimes_Icc
    {ι_rear ι_lat : Type*}
    {t_lo t_hi t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (ht_lo : t₀ < t_lo)
    (hvel : ∀ t_f ∈ Set.Icc t_lo t_hi,
      cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k) (Set.Icc t₀ (min t_hi (t_end k)))) :
    IsCompact (leaderSafeExitTimes (Set.Icc t_lo t_hi) t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_leaderSafeExitTimes_Icc ht_lo hvel hp_cont)
    (leaderSafeExitTimes_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Compactness of the constrained feasible exit-time set over `leaderBoxFeasibleInterval` when
each preceding trajectory is continuous on `[t₀, min t_hi (t_end k)]`. -/
theorem isCompact_leaderSafeExitTimes_leaderBox_min
    {ι_rear ι_lat : Type*}
    {t₀ p₀ p_f v₀ v_min v_max u_min u_max : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k)
      (Set.Icc t₀ (min (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min) (t_end k)))) :
    IsCompact (leaderSafeExitTimes
      (leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max)
      t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h p_last t_end t_lat_f t_lat_last_f) := by
  have hv₀_pos : 0 ≤ v₀ := (lt_of_lt_of_le hv_min hv₀_min).le
  have hv_max_pos : 0 < v_max := lt_of_lt_of_le (lt_of_lt_of_le hv_min hv₀_min) hv₀_max
  have ht_lo : t₀ < minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max := by
    rw [minFeasibleExitTime_apply]
    linarith [minFeasibleDuration_pos (u_max := u_max) hL hv₀_pos hv_max_pos]
  have hvel : ∀ t_f ∈ leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max,
      cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0 :=
    fun _ ht_mem => exitSpeed_ne_zero_of_mem_leaderBoxFeasibleInterval
      hL hv_min hv₀_min hv₀_max hu_min hu_max ht_mem
  exact isCompact_leaderSafeExitTimes_Icc ht_lo hvel hp_cont

/-- Compactness of the constrained feasible exit-time set over `leaderBoxFeasibleInterval` when
each preceding trajectory is continuous on `[t₀, t_end k]`. -/
theorem isCompact_leaderSafeExitTimes_leaderBox
    {ι_rear ι_lat : Type*}
    {t₀ p₀ p_f v₀ v_min v_max u_min u_max : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k) (Set.Icc t₀ (t_end k))) :
    IsCompact (leaderSafeExitTimes
      (leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max)
      t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h p_last t_end t_lat_f t_lat_last_f) :=
  isCompact_leaderSafeExitTimes_leaderBox_min hL hv_min hv₀_min hv₀_max hu_min hu_max
    fun k => (hp_cont k).mono (Set.Icc_subset_Icc_right (min_le_right _ _))

/-- Whenever the constrained feasible exit-time set over a compact box `T_box ⊆ (t₀, ∞)` is
nonempty, it attains a unique minimum optimal exit time `sInf S`. -/
theorem exists_isLeast_leaderSafeExitTimes
    {ι_rear ι_lat : Type*}
    {T_box : Set ℝ} {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (hT_compact : IsCompact T_box) (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hvel : ∀ t_f ∈ T_box, cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≠ 0)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k) (Set.Icc t₀ (t_end k)))
    (hne : (leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f).Nonempty) :
    let S := leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f
    IsLeast S (sInf S) ∧ ∀ t_star : ℝ, IsLeast S t_star → t_star = sInf S := by
  intro S
  have hcomp : IsCompact S := isCompact_leaderSafeExitTimes hT_compact hT_sub hvel hp_cont
  have hleast : IsLeast S (sInf S) := hcomp.isLeast_sInf hne
  exact ⟨hleast, fun t_star ht => ht.unique hleast⟩

/-- **Single-level constrained leader optimal control theorem**: whenever the constrained feasible
exit-time set `S` inside `leaderBoxFeasibleInterval` is nonempty, `t_star = sInf S` is the unique
minimum feasible exit time and `φ_star = optimalLeaderCoeffs t₀ t_star p₀ p_f v₀` satisfies the
double-integrator dynamics, boundary conditions, control/speed bounds, rear-end safety, lateral
safety, global quadratic energy optimality, and cubic boundary uniqueness. -/
theorem problem1_optimal_solution
    {ι_rear ι_lat : Type*}
    {t₀ p₀ p_f v₀ v_min v_max u_min u_max : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (hp_cont : ∀ k : ι_rear, ContinuousOn (p_last k)
      (Set.Icc t₀ (min (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min) (t_end k))))
    (hne : (leaderSafeExitTimes
      (leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max)
      t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h p_last t_end t_lat_f t_lat_last_f).Nonempty) :
    let T_box := leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max
    let S := leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f
    let t_star := sInf S
    let φ_star := optimalLeaderCoeffs t₀ t_star p₀ p_f v₀
    IsLeast S t_star ∧
      (∀ t', IsLeast S t' → t' = t_star) ∧
      t₀ < t_star ∧
      IsDoubleIntegrator (cubicPosition φ_star) (cubicSpeed φ_star) (cubicControl φ_star) ∧
      IsDoubleIntegratorOn (cubicPosition φ_star) (cubicSpeed φ_star) (cubicControl φ_star)
        (Set.Icc t₀ t_star) ∧
      cubicPosition φ_star t₀ = p₀ ∧
      cubicSpeed φ_star t₀ = v₀ ∧
      cubicPosition φ_star t_star = p_f ∧
      cubicControl φ_star t_star = 0 ∧
      SatisfiesControlBounds u_min u_max (cubicControl φ_star) (Set.Icc t₀ t_star) ∧
      SatisfiesSpeedBounds v_min v_max (cubicSpeed φ_star) (Set.Icc t₀ t_star) ∧
      (∀ k : ι_rear, IsInterPlatoonRearEndSafe γ φ_react (p_last k)
        (cubicPosition φ_star) (cubicSpeed φ_star) (Set.Icc t₀ (min t_star (t_end k)))) ∧
      (∀ k : ι_lat, IsLateralSafeMin t_h t_star
        (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_star) (t_lat_f k) (t_lat_last_f k)) ∧
      (∀ {p v u : ℝ → ℝ} {F : Finset ℝ},
        p t₀ = p₀ → v t₀ = v₀ → p t_star = p_f →
        ContinuousOn p (Set.Icc t₀ t_star) → ContinuousOn v (Set.Icc t₀ t_star) →
        IntervalIntegrable u volume t₀ t_star →
        IntervalIntegrable (fun t => (u t) ^ 2) volume t₀ t_star →
        (∀ t ∈ Set.Ioo t₀ t_star \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) →
        doubleIntegratorEnergy t₀ t_star (cubicControl φ_star) ≤
          doubleIntegratorEnergy t₀ t_star u) := by
  intro T_box S t_star φ_star
  have hcomp : IsCompact S := isCompact_leaderSafeExitTimes_leaderBox_min
    hL hv_min hv₀_min hv₀_max hu_min hu_max hp_cont
  have hleast : IsLeast S t_star := hcomp.isLeast_sInf hne
  have hmem : t_star ∈ S := hleast.1
  have hbox : t_star ∈ T_box := hmem.1
  have hadm := leaderBox_trajectory_admissible_and_energy_optimal
    hL hv_min hv₀_min hv₀_max hu_min hu_max hbox
  rcases hadm with ⟨ht, hdyn, hdynOn, hctrl, hspd, hp0, hv0, hpf, huf, henergy⟩
  have hrear : ∀ k : ι_rear, IsInterPlatoonRearEndSafe γ φ_react (p_last k)
      (cubicPosition φ_star) (cubicSpeed φ_star) (Set.Icc t₀ (min t_star (t_end k))) :=
    fun k => (isLeaderRearEndFeasible_iff _ _ _ _ _ _ _ _ _).mp (hmem.2.1 k)
  have hlat : ∀ k : ι_lat, IsLateralSafeMin t_h t_star
      (leaderLastExitTime t₀ p₀ p_f v₀ M_i Δ_i l_c t_star) (t_lat_f k) (t_lat_last_f k) :=
    fun k => (isLeaderLateralFeasible_iff _ _ _ _ _ _ _ _ _ _ _).mp (hmem.2.2 k)
  exact ⟨hleast, fun t' ht' => ht'.unique hleast, ht, hdyn, hdynOn, hp0, hv0, hpf, huf,
    hctrl, hspd, hrear, hlat, henergy⟩

/-- Synthesis and uniqueness of the leader's optimal cubic policy from any optimal exit time
solving the constrained exit-time problem. -/
theorem optimal_trajectory_synthesis
    {ι_rear ι_lat : Type*}
    {T_box : Set ℝ} {t₀ p₀ p_f v₀ : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    {p_last : ι_rear → ℝ → ℝ} {t_end : ι_rear → ℝ}
    {t_lat_f t_lat_last_f : ι_lat → ℝ} {t_star : ℝ}
    (hT_sub : T_box ⊆ Set.Ioi t₀)
    (hsol : t_star ∈ leaderSafeExitTimes T_box t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h
      p_last t_end t_lat_f t_lat_last_f) :
    let φ_star := optimalLeaderCoeffs t₀ t_star p₀ p_f v₀
    t₀ < t_star ∧
      IsDoubleIntegrator (cubicPosition φ_star) (cubicSpeed φ_star) (cubicControl φ_star) ∧
      cubicPosition φ_star t₀ = p₀ ∧
      cubicSpeed φ_star t₀ = v₀ ∧
      cubicPosition φ_star t_star = p_f ∧
      cubicControl φ_star t_star = 0 ∧
      (∀ φ : Fin 4 → ℝ, cubicPosition φ t₀ = p₀ → cubicSpeed φ t₀ = v₀ →
        cubicPosition φ t_star = p_f → cubicControl φ t_star = 0 → φ = φ_star) ∧
      (∀ {p v u : ℝ → ℝ} {F : Finset ℝ},
        p t₀ = p₀ → v t₀ = v₀ → p t_star = p_f →
        ContinuousOn p (Set.Icc t₀ t_star) → ContinuousOn v (Set.Icc t₀ t_star) →
        ContinuousOn u (Set.Icc t₀ t_star) →
        (∀ t ∈ Set.Ioo t₀ t_star \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) →
        doubleIntegratorEnergy t₀ t_star u =
          doubleIntegratorEnergy t₀ t_star (cubicControl φ_star) →
        ∀ t ∈ Set.Icc t₀ t_star,
          u t = cubicControl φ_star t ∧ v t = cubicSpeed φ_star t ∧
            p t = cubicPosition φ_star t) := by
  intro φ_star
  have ht : t₀ < t_star := hT_sub hsol.1
  refine ⟨ht, isDoubleIntegrator_cubic _,
    cubicPosition_optimalLeaderCoeffs_entry t₀ t_star p₀ p_f v₀,
    cubicSpeed_optimalLeaderCoeffs_entry t₀ t_star p₀ p_f v₀,
    cubicPosition_optimalLeaderCoeffs_exit ht p₀ p_f v₀,
    cubicControl_optimalLeaderCoeffs_exit t₀ t_star p₀ p_f v₀,
    fun φ hp0 hv0 hpf huf => eq_optimalLeaderCoeffs_of_boundary ht hp0 hv0 hpf huf, ?_⟩
  intro p v u F hp0 hv0 hpf hp_cont hv_cont hu_cont hderiv heq
  exact optimalLeaderCoeffs_energy_unique_of_continuousOn ht hp0 hv0 hpf
    hp_cont hv_cont hu_cont hderiv heq

/-! ### 4. Coordinator Information Extraction, Unconstrained Case, and Multi-Platoon Witness -/

/-- Reconstructed leader position trajectory of prior platoon `k` from coordinator info `I`. -/
def infoLeaderPosition {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (t : ℝ) : ℝ :=
  cubicPosition (I.φ k) t

theorem infoLeaderPosition_def {L_prev : ℕ} :
    @infoLeaderPosition L_prev = fun I k t => cubicPosition (I.φ k) t :=
  rfl

@[simp, grind =]
theorem infoLeaderPosition_apply {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev)
    (t : ℝ) : infoLeaderPosition I k t = cubicPosition (I.φ k) t :=
  rfl

/-- Reconstructed leader speed trajectory of prior platoon `k` from coordinator info `I`. -/
def infoLeaderSpeed {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (t : ℝ) : ℝ :=
  cubicSpeed (I.φ k) t

theorem infoLeaderSpeed_def {L_prev : ℕ} :
    @infoLeaderSpeed L_prev = fun I k t => cubicSpeed (I.φ k) t :=
  rfl

@[simp, grind =]
theorem infoLeaderSpeed_apply {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev)
    (t : ℝ) : infoLeaderSpeed I k t = cubicSpeed (I.φ k) t :=
  rfl

/-- Reconstructed leader control input of prior platoon `k` from coordinator info `I`. -/
def infoLeaderControl {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (t : ℝ) : ℝ :=
  cubicControl (I.φ k) t

theorem infoLeaderControl_def {L_prev : ℕ} :
    @infoLeaderControl L_prev = fun I k t => cubicControl (I.φ k) t :=
  rfl

@[simp, grind =]
theorem infoLeaderControl_apply {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev)
    (t : ℝ) : infoLeaderControl I k t = cubicControl (I.φ k) t :=
  rfl

theorem isDoubleIntegrator_infoLeader {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) :
    IsDoubleIntegrator (infoLeaderPosition I k) (infoLeaderSpeed I k) (infoLeaderControl I k) :=
  isDoubleIntegrator_cubic (I.φ k)

/-- In-zone last-member position trajectory `p_k(t) - (M_k - 1)(Δ_k + l_c)` reconstructed from
coordinator information `I` for prior platoon `k`. -/
noncomputable def infoLastMemberPositionInZone
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c t : ℝ) : ℝ :=
  infoLeaderPosition I k t - ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c)

theorem infoLastMemberPositionInZone_def {L_prev : ℕ} :
    @infoLastMemberPositionInZone L_prev = fun I k Δ_k l_c t =>
      infoLeaderPosition I k t - ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) :=
  rfl

@[simp, grind =]
theorem infoLastMemberPositionInZone_apply
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c t : ℝ) :
    infoLastMemberPositionInZone I k Δ_k l_c t =
      cubicPosition (I.φ k) t - ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) :=
  rfl

/-- Full last-member position trajectory of prior platoon `k` reconstructed from `I`, following
`cubicPosition (I.φ k)` through `I.tf k` and constant exit-speed cruising for `t ≥ I.tf k`. -/
noncomputable def infoLastMemberPosition
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c t : ℝ) : ℝ :=
  (if t ≤ I.tf k then cubicPosition (I.φ k) t
   else cubicPosition (I.φ k) (I.tf k) +
     cubicSpeed (I.φ k) (I.tf k) * (t - I.tf k)) -
    ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c)

theorem infoLastMemberPosition_def {L_prev : ℕ} :
    @infoLastMemberPosition L_prev = fun I k Δ_k l_c t =>
      (if t ≤ I.tf k then cubicPosition (I.φ k) t
       else cubicPosition (I.φ k) (I.tf k) +
         cubicSpeed (I.φ k) (I.tf k) * (t - I.tf k)) -
        ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) :=
  rfl

@[simp, grind =]
theorem infoLastMemberPosition_apply
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c t : ℝ) :
    infoLastMemberPosition I k Δ_k l_c t =
      (if t ≤ I.tf k then cubicPosition (I.φ k) t
       else cubicPosition (I.φ k) (I.tf k) +
         cubicSpeed (I.φ k) (I.tf k) * (t - I.tf k)) -
        ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) :=
  rfl

theorem infoLastMemberPosition_eq_inZone_of_le
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c : ℝ) {t : ℝ}
    (ht : t ≤ I.tf k) :
    infoLastMemberPosition I k Δ_k l_c t = infoLastMemberPositionInZone I k Δ_k l_c t := by
  rw [infoLastMemberPosition_apply, infoLastMemberPositionInZone_apply]
  split_ifs
  rfl

theorem infoLastMemberPosition_eq_cruise_of_ge
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c : ℝ) {t : ℝ}
    (ht : I.tf k ≤ t) :
    infoLastMemberPosition I k Δ_k l_c t =
      cubicPosition (I.φ k) (I.tf k) + cubicSpeed (I.φ k) (I.tf k) * (t - I.tf k) -
        ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) := by
  rw [infoLastMemberPosition_apply]
  split_ifs with h
  · have heq : t = I.tf k := le_antisymm h ht
    subst heq
    ring
  · rfl

/-- Global continuity of the reconstructed last-member trajectory `infoLastMemberPosition`. -/
theorem continuous_infoLastMemberPosition
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c : ℝ) :
    Continuous (fun t => infoLastMemberPosition I k Δ_k l_c t) := by
  have heq : (fun t => infoLastMemberPosition I k Δ_k l_c t) =
      fun t => (if t ≤ I.tf k then cubicPosition (I.φ k) t
        else cubicPosition (I.φ k) (I.tf k) + cubicSpeed (I.φ k) (I.tf k) * (t - I.tf k)) -
          ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) := rfl
  rw [heq]
  refine Continuous.sub ?_ continuous_const
  refine Continuous.if_le (continuous_cubicPosition (I.φ k)) ?_ continuous_id continuous_const
    fun t ht => ?_
  · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  · rw [ht, sub_self, mul_zero, add_zero]

/-- Last-member exit time of prior platoon `k` reconstructed from coordinator info `I`. -/
noncomputable def infoLastExitTime
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c : ℝ) : ℝ :=
  lastMemberExitTime (I.tf k) (I.priorSize k) Δ_k l_c (cubicSpeed (I.φ k) (I.tf k))

theorem infoLastExitTime_def {L_prev : ℕ} :
    @infoLastExitTime L_prev = fun I k Δ_k l_c =>
      lastMemberExitTime (I.tf k) (I.priorSize k) Δ_k l_c (cubicSpeed (I.φ k) (I.tf k)) :=
  rfl

@[simp, grind =]
theorem infoLastExitTime_apply
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev) (k : Fin L_prev) (Δ_k l_c : ℝ) :
    infoLastExitTime I k Δ_k l_c =
      lastMemberExitTime (I.tf k) (I.priorSize k) Δ_k l_c (cubicSpeed (I.φ k) (I.tf k)) :=
  rfl

theorem infoLastExitTime_ge
    {L_prev : ℕ} {I : PlatoonInfoSet L_prev} {k : Fin L_prev} {Δ_k l_c : ℝ}
    (hgap : 0 ≤ Δ_k + l_c) (hv : 0 < cubicSpeed (I.φ k) (I.tf k)) :
    I.tf k ≤ infoLastExitTime I k Δ_k l_c :=
  lastMemberExitTime_ge hgap hv

theorem infoLastMemberPosition_at_lastExitTime
    {L_prev : ℕ} {I : PlatoonInfoSet L_prev} {k : Fin L_prev} {Δ_k l_c : ℝ}
    (hgap : 0 ≤ Δ_k + l_c) (hv : 0 < cubicSpeed (I.φ k) (I.tf k)) :
    infoLastMemberPosition I k Δ_k l_c (infoLastExitTime I k Δ_k l_c) =
      cubicPosition (I.φ k) (I.tf k) := by
  rw [infoLastMemberPosition_eq_cruise_of_ge I k Δ_k l_c (infoLastExitTime_ge hgap hv),
    infoLastExitTime_apply, lastMemberExitTime_apply]
  have hv_ne : cubicSpeed (I.φ k) (I.tf k) ≠ 0 := ne_of_gt hv
  have hcancel : cubicSpeed (I.φ k) (I.tf k) *
      (I.tf k + ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) / cubicSpeed (I.φ k) (I.tf k) -
        I.tf k) = ((I.priorSize k - 1 : ℕ) : ℝ) * (Δ_k + l_c) := by
    field_simp [hv_ne]
    ring
  rw [hcancel]
  ring

/-- Constrained feasible exit-time set directly assembled from a coordinator information set `I`
with same-lane preceding platoon index subset `rearSet` and lateral conflicting index subset
`latSet`. -/
noncomputable def leaderSafeExitTimesFromInfo
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev)
    (rearSet latSet : Finset (Fin L_prev)) (Δ_prior : Fin L_prev → ℝ)
    (l_c p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h : ℝ) : Set ℝ :=
  leaderSafeExitTimes
    (leaderBoxFeasibleInterval I.endogenousEntryTime (p_f - p₀) v₀ v_min v_max u_min u_max)
    I.endogenousEntryTime p₀ p_f v₀ I.endogenousSize Δ_i l_c γ φ_react t_h
    (fun k : ↥rearSet => infoLastMemberPosition I k.1 (Δ_prior k.1) l_c)
    (fun k : ↥rearSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c)
    (fun k : ↥latSet => I.tf k.1)
    (fun k : ↥latSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c)

theorem leaderSafeExitTimesFromInfo_def {L_prev : ℕ} :
    @leaderSafeExitTimesFromInfo L_prev =
      fun (I : PlatoonInfoSet L_prev) (rearSet latSet : Finset (Fin L_prev))
          (Δ_prior : Fin L_prev → ℝ) l_c p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h =>
        leaderSafeExitTimes
          (leaderBoxFeasibleInterval I.endogenousEntryTime (p_f - p₀) v₀ v_min v_max u_min u_max)
          I.endogenousEntryTime p₀ p_f v₀ I.endogenousSize Δ_i l_c γ φ_react t_h
          (fun k : ↥rearSet => infoLastMemberPosition I k.1 (Δ_prior k.1) l_c)
          (fun k : ↥rearSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c)
          (fun k : ↥latSet => I.tf k.1)
          (fun k : ↥latSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c) :=
  rfl

@[simp, grind =]
theorem mem_leaderSafeExitTimesFromInfo
    {L_prev : ℕ} {I : PlatoonInfoSet L_prev}
    {rearSet latSet : Finset (Fin L_prev)} {Δ_prior : Fin L_prev → ℝ}
    {l_c p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h t_f : ℝ} :
    t_f ∈ leaderSafeExitTimesFromInfo I rearSet latSet Δ_prior l_c
        p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h ↔
      t_f ∈ leaderBoxFeasibleInterval I.endogenousEntryTime (p_f - p₀) v₀ v_min v_max
          u_min u_max ∧
        (∀ k ∈ rearSet, IsLeaderRearEndFeasible I.endogenousEntryTime p₀ p_f v₀ γ φ_react
          (infoLastMemberPosition I k (Δ_prior k) l_c)
          (infoLastExitTime I k (Δ_prior k) l_c) t_f) ∧
        (∀ k ∈ latSet, IsLeaderLateralFeasible I.endogenousEntryTime p₀ p_f v₀ I.endogenousSize
          Δ_i l_c t_h (I.tf k) (infoLastExitTime I k (Δ_prior k) l_c) t_f) := by
  rw [leaderSafeExitTimesFromInfo_def, mem_leaderSafeExitTimes]
  simp only [Subtype.forall]

/-- Compactness of `leaderSafeExitTimesFromInfo` requires no external continuity assumption because
`infoLastMemberPosition` is globally continuous. -/
theorem isCompact_leaderSafeExitTimesFromInfo
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev)
    (rearSet latSet : Finset (Fin L_prev)) (Δ_prior : Fin L_prev → ℝ)
    {l_c p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    IsCompact (leaderSafeExitTimesFromInfo I rearSet latSet Δ_prior l_c
      p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h) := by
  rw [leaderSafeExitTimesFromInfo_def]
  exact isCompact_leaderSafeExitTimes_leaderBox hL hv_min hv₀_min hv₀_max hu_min hu_max
    fun k => (continuous_infoLastMemberPosition I k.1 (Δ_prior k.1) l_c).continuousOn

/-- Whenever `leaderSafeExitTimesFromInfo` is nonempty, it attains a unique minimum optimal exit
time `sInf S` and yields an admissible, safe, energy-optimal policy ready for coordinator storage
via `PlatoonInfoSet.append`. -/
theorem problem1_optimal_solution_from_info
    {L_prev : ℕ} (I : PlatoonInfoSet L_prev)
    (rearSet latSet : Finset (Fin L_prev)) (Δ_prior : Fin L_prev → ℝ)
    {l_c p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (hne : (leaderSafeExitTimesFromInfo I rearSet latSet Δ_prior l_c
      p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h).Nonempty) (M_next : ℕ) (t0_next : ℝ) :
    let S := leaderSafeExitTimesFromInfo I rearSet latSet Δ_prior l_c
      p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h
    let t_star := sInf S
    let φ_star := optimalLeaderCoeffs I.endogenousEntryTime t_star p₀ p_f v₀
    let I_next := I.append φ_star t_star M_next t0_next
    IsLeast S t_star ∧
      (∀ t', IsLeast S t' → t' = t_star) ∧
      I.endogenousEntryTime < t_star ∧
      SatisfiesControlBounds u_min u_max (cubicControl φ_star)
        (Set.Icc I.endogenousEntryTime t_star) ∧
      SatisfiesSpeedBounds v_min v_max (cubicSpeed φ_star)
        (Set.Icc I.endogenousEntryTime t_star) ∧
      I_next.φ (Fin.last L_prev) = φ_star ∧
      I_next.tf (Fin.last L_prev) = t_star ∧
      I_next.endogenousSize = M_next ∧
      I_next.endogenousEntryTime = t0_next := by
  intro S t_star φ_star I_next
  dsimp only [S, t_star, φ_star, I_next]
  rw [leaderSafeExitTimesFromInfo_def] at hne ⊢
  have hmain := problem1_optimal_solution (t₀ := I.endogenousEntryTime) (p₀ := p₀) (p_f := p_f)
    (v₀ := v₀) (v_min := v_min) (v_max := v_max) (u_min := u_min) (u_max := u_max)
    (M_i := I.endogenousSize) (Δ_i := Δ_i) (l_c := l_c) (γ := γ) (φ_react := φ_react) (t_h := t_h)
    (p_last := fun k : ↥rearSet => infoLastMemberPosition I k.1 (Δ_prior k.1) l_c)
    (t_end := fun k : ↥rearSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c)
    (t_lat_f := fun k : ↥latSet => I.tf k.1)
    (t_lat_last_f := fun k : ↥latSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c)
    hL hv_min hv₀_min hv₀_max hu_min hu_max
    (fun k => (continuous_infoLastMemberPosition I k.1 (Δ_prior k.1) l_c).continuousOn) hne
  rcases hmain with ⟨hleast, huniq, hlt, _, _, _, _, _, _, hctrl, hspd, _⟩
  exact ⟨hleast, huniq, hlt, hctrl, hspd,
    PlatoonInfoSet.append_φ_last I _ _ M_next t0_next,
    PlatoonInfoSet.append_tf_last I _ _ M_next t0_next,
    PlatoonInfoSet.append_endogenousSize I _ _ M_next t0_next,
    PlatoonInfoSet.append_endogenousEntryTime I _ _ M_next t0_next⟩

/-- Closed-form optimum in the unconstrained case (empty preceding and conflicting platoon sets):
the optimal exit time equals `minFeasibleExitTime`. -/
theorem sInf_leaderSafeExitTimes_of_isEmpty
    {ι_rear ι_lat : Type*} [IsEmpty ι_rear] [IsEmpty ι_lat]
    {t₀ p₀ p_f v₀ v_min v_max u_min u_max : ℝ} {M_i : ℕ} {Δ_i l_c γ φ_react t_h : ℝ}
    (p_last : ι_rear → ℝ → ℝ) (t_end : ι_rear → ℝ)
    (t_lat_f t_lat_last_f : ι_lat → ℝ)
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    let S := leaderSafeExitTimes
      (leaderBoxFeasibleInterval t₀ (p_f - p₀) v₀ v_min v_max u_min u_max)
      t₀ p₀ p_f v₀ M_i Δ_i l_c γ φ_react t_h p_last t_end t_lat_f t_lat_last_f
    sInf S = minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max ∧
      IsLeast S (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max) := by
  intro S
  have hS : S = Set.Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
      (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min) := by
    dsimp only [S]
    rw [leaderSafeExitTimes_eq_self_of_isEmpty, leaderBoxFeasibleInterval_eq_Icc]
  have hle : minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max ≤
      maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min :=
    minFeasibleExitTime_le_maxFeasibleExitTimePrimary hL hv_min hv₀_min hv₀_max hu_min hu_max
  have hsInf : sInf S = minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max := by
    rw [hS, csInf_Icc hle]
  refine ⟨hsInf, ?_⟩
  rw [hS]
  exact ⟨Set.left_mem_Icc.mpr hle, fun _ ht => ht.1⟩

/-- Closed-form optimum for the first platoon entering an empty control zone (`L_prev = 0`). -/
theorem sInf_leaderSafeExitTimesFromInfo_zero
    (I : PlatoonInfoSet 0) (rearSet latSet : Finset (Fin 0)) (Δ_prior : Fin 0 → ℝ)
    {l_c p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    let S := leaderSafeExitTimesFromInfo I rearSet latSet Δ_prior l_c
      p₀ p_f v₀ v_min v_max u_min u_max Δ_i γ φ_react t_h
    sInf S = minFeasibleExitTime I.endogenousEntryTime (p_f - p₀) v₀ v_max u_max ∧
      IsLeast S (minFeasibleExitTime I.endogenousEntryTime (p_f - p₀) v₀ v_max u_max) := by
  have : IsEmpty ↥rearSet := ⟨fun k => Fin.elim0 k.1⟩
  have : IsEmpty ↥latSet := ⟨fun k => Fin.elim0 k.1⟩
  dsimp only
  rw [leaderSafeExitTimesFromInfo_def]
  exact sInf_leaderSafeExitTimes_of_isEmpty
    (fun k : ↥rearSet => infoLastMemberPosition I k.1 (Δ_prior k.1) l_c)
    (fun k : ↥rearSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c)
    (fun k : ↥latSet => I.tf k.1)
    (fun k : ↥latSet => infoLastExitTime I k.1 (Δ_prior k.1) l_c)
    hL hv_min hv₀_min hv₀_max hu_min hu_max

/-- Concrete non-vacuity and active-constraint witness with both a preceding same-lane platoon
(`0`) and a conflicting on-ramp platoon (`1`) registered in `PlatoonInfoSet 2`: the box
interval equals `[26, 38]`, both safety constraints strictly exclude `minFeasibleExitTime = 26`,
cruising at `92 / 3` is feasible, and the feasible set is compact and attains a unique minimum
`sInf S ∈ [61 / 2, 92 / 3]` strictly above `26`. -/
theorem multiPlatoon_problem1_active_witness :
    let I : PlatoonInfoSet 2 :=
      { φ := ![cubicParamVec 0 0 15 0, cubicParamVec 0 0 16 (-63)]
        M := ![2, 2, 3]
        t0 := ![0, 63 / 16, 5]
        tf := ![77 / 3, 28] }
    let rearSet : Finset (Fin 2) := {0}
    let latSet : Finset (Fin 2) := {1}
    let Δ_prior : Fin 2 → ℝ := fun _ => 4
    let S := leaderSafeExitTimesFromInfo I rearSet latSet Δ_prior 4
      0 385 15 10 20 (-3) 3 4 2 1 2
    leaderBoxFeasibleInterval 5 385 15 10 20 (-3) 3 = Set.Icc 26 38 ∧
      minFeasibleExitTime 5 385 15 20 3 = 26 ∧
      (26 : ℝ) ∉ S ∧
      ¬ IsLeaderRearEndFeasible 5 0 385 15 2 1
        (infoLastMemberPosition I 0 4 4) (infoLastExitTime I 0 4 4) 26 ∧
      ¬ IsLeaderLateralFeasible 5 0 385 15 3 4 4 2
        (I.tf 1) (infoLastExitTime I 1 4 4) 26 ∧
      (92 / 3 : ℝ) ∈ S ∧
      IsCompact S ∧
      S.Nonempty ∧
      IsLeast S (sInf S) ∧
      (∀ t', IsLeast S t' → t' = sInf S) ∧
      (61 / 2 : ℝ) ≤ sInf S ∧
      sInf S ≤ 92 / 3 ∧
      minFeasibleExitTime 5 385 15 20 3 < sInf S := by
  intro I rearSet latSet Δ_prior S
  have hL : (0 : ℝ) < 385 - 0 := by norm_num
  have hsqrt_lt : Real.sqrt (9 * (15 : ℝ) ^ 2 + 12 * 385 * 3) < 171 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdumax_lt : durationUMax 385 15 3 < 21 := by
    rw [durationUMax_apply, div_lt_iff₀ (by norm_num)]
    linarith
  have hdvmax : durationVMax 385 15 20 = 21 := by
    rw [durationVMax_apply]
    norm_num
  have hmin : minFeasibleExitTime 5 385 15 20 3 = 26 := by
    rw [minFeasibleExitTime_apply, minFeasibleDuration_apply, hdvmax, max_eq_right hdumax_lt.le]
    norm_num
  have hdisc : 9 * (15 : ℝ) ^ 2 + 12 * 385 * (-3) < 0 := by norm_num
  have hdvmin : durationVMin 385 15 10 = 33 := by
    rw [durationVMin_apply]
    norm_num
  have hmax : maxFeasibleExitTimePrimary 5 385 15 10 (-3) = 38 := by
    rw [maxFeasibleExitTimePrimary_apply, maxFeasibleDurationPrimary_apply]
    split_ifs
    rw [hdvmin]
    norm_num
  have hbox : leaderBoxFeasibleInterval 5 385 15 10 20 (-3) 3 = Set.Icc 26 38 := by
    rw [leaderBoxFeasibleInterval_eq_Icc, hmin, hmax]
  have h_tf0 : I.tf 0 = 77 / 3 := rfl
  have h_tf1 : I.tf 1 = 28 := rfl
  have h_t0 : I.endogenousEntryTime = 5 := rfl
  have h_M : I.endogenousSize = 3 := rfl
  have h_prior0 : I.priorSize 0 = 2 := rfl
  have h_prior1 : I.priorSize 1 = 2 := rfl
  have h_phi0 : I.φ 0 = cubicParamVec 0 0 15 0 := rfl
  have h_phi1 : I.φ 1 = cubicParamVec 0 0 16 (-63) := rfl
  have h_last0 : infoLastExitTime I 0 4 4 = 131 / 5 := by
    rw [infoLastExitTime_apply, lastMemberExitTime_apply, h_tf0, h_prior0, h_phi0,
      cubicSpeed_cubicParamVec]
    norm_num
  have h_last1 : infoLastExitTime I 1 4 4 = 57 / 2 := by
    rw [infoLastExitTime_apply, lastMemberExitTime_apply, h_tf1, h_prior1, h_phi1,
      cubicSpeed_cubicParamVec]
    norm_num
  have h26_box : (26 : ℝ) ∈ leaderBoxFeasibleInterval 5 (385 - 0) 15 10 20 (-3) 3 := by
    rw [show (385 - 0 : ℝ) = 385 by ring, hbox]
    norm_num
  have hnot_rear : ¬ IsLeaderRearEndFeasible 5 0 385 15 2 1
      (infoLastMemberPosition I 0 4 4) (infoLastExitTime I 0 4 4) 26 := by
    rw [isLeaderRearEndFeasible_iff, isInterPlatoonRearEndSafe_iff]
    intro h
    have h26 := h 26 (by rw [h_last0]; norm_num)
    have hp26 : cubicPosition (optimalLeaderCoeffs 5 26 0 385 15) 26 = 385 :=
      cubicPosition_optimalLeaderCoeffs_exit (by norm_num) 0 385 15
    have hv26 : 0 < cubicSpeed (optimalLeaderCoeffs 5 26 0 385 15) 26 :=
      exitSpeed_pos_of_mem_leaderBoxFeasibleInterval hL (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) h26_box
    have hpos0 : infoLastMemberPosition I 0 4 4 26 = 382 := by
      rw [infoLastMemberPosition_eq_cruise_of_ge I 0 4 4 (by rw [h_tf0]; norm_num),
        h_tf0, h_prior0, h_phi0, cubicPosition_cubicParamVec, cubicSpeed_cubicParamVec]
      norm_num
    rw [safeInterPlatoonDist_apply, hp26, hpos0] at h26
    linarith
  have hlat_lb : ∀ t_f ∈ leaderBoxFeasibleInterval 5 (385 - 0) 15 10 20 (-3) 3,
      IsLeaderLateralFeasible 5 0 385 15 3 4 4 2 (I.tf 1) (infoLastExitTime I 1 4 4) t_f →
      (61 / 2 : ℝ) ≤ t_f := by
    intro t_f ht_box hlat
    have hbox' : t_f ∈ Set.Icc (26 : ℝ) 38 := by
      rwa [show (385 - 0 : ℝ) = 385 by ring, hbox] at ht_box
    have hv_pos : 0 < cubicSpeed (optimalLeaderCoeffs 5 t_f 0 385 15) t_f :=
      exitSpeed_pos_of_mem_leaderBoxFeasibleInterval hL (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ht_box
    have hlast_gt : t_f < leaderLastExitTime 5 0 385 15 3 4 4 t_f := by
      rw [leaderLastExitTime_apply]
      exact lastMemberExitTime_lt (by norm_num) (by norm_num) hv_pos
    rw [isLeaderLateralFeasible_iff_cases, isLateralSafeAfter_iff, isLateralSafeBefore_iff,
      h_tf1, h_last1] at hlat
    rcases hlat with hafter | hbefore
    · linarith
    · linarith [hbox'.1]
  have hnot_lat : ¬ IsLeaderLateralFeasible 5 0 385 15 3 4 4 2
      (I.tf 1) (infoLastExitTime I 1 4 4) 26 := fun h => by
    linarith [hlat_lb 26 h26_box h]
  have hnot_mem : (26 : ℝ) ∉ S := by
    intro h
    rw [mem_leaderSafeExitTimesFromInfo] at h
    exact hnot_rear (h.2.1 0 (Finset.mem_singleton_self 0))
  have hcruise_mem : (92 / 3 : ℝ) ∈ S := by
    rw [mem_leaderSafeExitTimesFromInfo, h_t0, h_M, show (385 - 0 : ℝ) = 385 by ring]
    refine ⟨by rw [hbox]; norm_num, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := Finset.mem_singleton.mp hk
      subst hk0
      rw [isLeaderRearEndFeasible_iff, isInterPlatoonRearEndSafe_iff]
      intro t ht
      have hL_cr : (385 : ℝ) - 0 = 15 * (92 / 3 - 5) := by norm_num
      have hne_t : (5 : ℝ) ≠ 92 / 3 := by norm_num
      rw [cubicPosition_optimalLeaderCoeffs_cruise hne_t hL_cr,
        cubicSpeed_optimalLeaderCoeffs_cruise hne_t hL_cr, safeInterPlatoonDist_apply]
      have hpos0 : infoLastMemberPosition I 0 4 4 t = 15 * t - 8 := by
        simp only [infoLastMemberPosition_apply, h_tf0, h_prior0, h_phi0,
          cubicPosition_cubicParamVec, cubicSpeed_cubicParamVec]
        split_ifs <;> ring
      rw [hpos0]
      linarith
    · intro k hk
      have hk1 : k = 1 := Finset.mem_singleton.mp hk
      subst hk1
      rw [isLeaderLateralFeasible_iff_cases, isLateralSafeAfter_iff, h_last1]
      left
      norm_num
  have hcomp : IsCompact S := isCompact_leaderSafeExitTimesFromInfo I rearSet latSet Δ_prior
    hL (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : S.Nonempty := ⟨92 / 3, hcruise_mem⟩
  have hleast : IsLeast S (sInf S) := hcomp.isLeast_sInf hne
  have h_sInf_mem : sInf S ∈ S := hleast.1
  have h_lb : (61 / 2 : ℝ) ≤ sInf S := by
    rw [mem_leaderSafeExitTimesFromInfo, h_t0, h_M] at h_sInf_mem
    exact hlat_lb (sInf S) h_sInf_mem.1 (h_sInf_mem.2.2 1 (Finset.mem_singleton_self 1))
  have h_ub : sInf S ≤ 92 / 3 := hleast.2 hcruise_mem
  refine ⟨hbox, hmin, hnot_mem, hnot_rear, hnot_lat, hcruise_mem, hcomp, hne, hleast,
    fun t' ht' => ht'.unique hleast, h_lb, h_ub, ?_⟩
  linarith

end Papers.arxiv_2111_08080
