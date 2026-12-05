module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Yashina, A. G. Tatashev, M. J.
   Fomina, "Discrete two-contour system with co-directional movement", arXiv:2104.09544,
   https://arxiv.org/abs/2104.09544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_09544.IntermediateCycle
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Counterexamples Documenting Statement Discrepancies

This module provides constructive, kernel-checked counterexamples in `ZMod n × ZMod n` for the
boundary-condition and coordinate statement discrepancies in Yashina, Tatashev, and Fomina
(`arXiv:2104.09544v1`, `archiv-2-CM.tex`), documented under `## Formalization Notes` in
`Papers/arxiv-2104.09544/README.md`.

## Main declarations

- `Papers.«arxiv-2104.09544».erratum_collapse_criterion_counterexample`:
  `(n, d, l₁, l₂) = (5, 2, 3, 4)` satisfies `l₁ = 3 ≤ 5 - 2 = n - d`, yet `(1, 4) = (d - 1, -1)`
  is an admissible collapse state and `(0, 3)` collapses to `(1, 4)` in 1 step (refuting literal
  necessity of `l₁ > n - d` in Lemma 3 and Theorem 3).
- `Papers.«arxiv-2104.09544».erratum_collapse_coordinates_counterexample`: for
  `(n, d, l₁, l₂) = (5, 2, 4, 4)` (`l₁ > n - d`), the states `(0, d)` and `(d, 0)` written in the
  proofs of Lemma 3 and Theorem 3 are neither admissible nor collapse states, whereas
  `(-1, d - 1)` and `(d - 1, -1)` are.
- `Papers.«arxiv-2104.09544».erratum_theorem2_case1_period_counterexample`: for
  `(n, d, l₁, l₂) = (4, 2, 2, 3)` (`l₁ ≤ d`, `l₂ > n - d`, `l₁ + l₂ > n`), the admissible state
  `(0, 3)` lies on a limit cycle of minimal period `T = 6 ≠ 5 = l₁ + l₂` with asymptotic average
  velocity `2 / 3 ≠ 4 / 5` (refuting Theorem 2 Case 1 when `l₂ > n - d`).
- `Papers.«arxiv-2104.09544».erratum_theorem2_case3_collapse_counterexample`: for
  `(n, d, l₁, l₂) = (5, 2, 3, 4)` (`l₁ ≤ n - d`, `n < l₁ + l₂`, `d < l₁`, `n - d < l₂`), the
  admissible state `(0, 3)` collapses with asymptotic average velocities `0 ≠ 5 / 7` (refuting
  Theorem 2 Case 3 when `l₂ > n - d`).
- `Papers.«arxiv-2104.09544».erratum_theorem2_boundary_waypoint_counterexample`: for
  `(n, d, l₁, l₂) = (5, 2, 3, 3)` (`l₁ = l₂ = n - d`), `(l₁, 0)` does not pass through
  `(d + l₁, d) = (0, 2)` at step `d = 2` (or anywhere on its 6-cycle), though Theorem 2's
  conclusions `T = 6` and `v₁ = v₂ = 5 / 6` still hold.
- `Papers.«arxiv-2104.09544».erratum_conclusion_three_modes_counterexample`: for
  `(n, d, l₁, l₂) = (4, 2, 2, 3)`, `ValidParams` holds and `(0, 3)` is admissible, yet its
  asymptotic average velocity `2 / 3` lies outside `{1, n / (l₁ + l₂), 0}`.
- `Papers.«arxiv-2104.09544».not_lemma3_literal_necessity`,
  `Papers.«arxiv-2104.09544».not_theorem2_literal`,
  `Papers.«arxiv-2104.09544».not_theorem2_literal_velocity`,
  `Papers.«arxiv-2104.09544».not_theorem3_literal`,
  `Papers.«arxiv-2104.09544».not_conclusion_three_modes_literal`: explicit universal refutations
  under `ValidParams`.
- `Papers.«arxiv-2104.09544».nonvacuity_lemma1`,
  `Papers.«arxiv-2104.09544».nonvacuity_lemma2`,
  `Papers.«arxiv-2104.09544».nonvacuity_lemma3_gt_sub`,
  `Papers.«arxiv-2104.09544».nonvacuity_theorem1_free_movement`,
  `Papers.«arxiv-2104.09544».nonvacuity_theorem2_intermediate_cycle`,
  `Papers.«arxiv-2104.09544».nonvacuity_theorem3_collapse_criterion`: unconditional non-degenerate
  joint-hypothesis witnesses for Lemma 1, Lemma 2, Lemma 3, and Theorems 1–3.

## Source correspondence

- Lemma 3 (`archiv-2-CM.tex:99-104`) & Theorem 3 (`archiv-2-CM.tex:217-228`).
- Theorem 2 (`archiv-2-CM.tex:173-210`).
- Section 8 Conclusion (`archiv-2-CM.tex:235-240`).
-/

namespace Papers.arxiv_2104_09544

open Filter Topology

public section

/-- **Formalization note 1 (Lemma 3 & Theorem 3 necessity boundary)**
(`archiv-2-CM.tex:99-104`, `217-218`): For `(n, d, l₁, l₂) = (5, 2, 3, 4)`, we have
`l₁ = 3 ≤ 5 - 2 = n - d`, yet `(1, 4) = (d - 1, -1)` is an admissible collapse state and the
admissible initial state `(0, 3)` collapses to `(1, 4)` in one step. -/
theorem erratum_collapse_criterion_counterexample :
    ValidParams 5 2 3 4 ∧
      3 ≤ 5 - 2 ∧
      IsAdmissible 2 3 4 ((0, 3) : State 5) ∧
      IsCollapseState 2 3 4 ((1, 4) : State 5) ∧
      traj 2 3 4 ((0, 3) : State 5) 1 = (1, 4) ∧
      ResultsInCollapse 2 3 4 ((0, 3) : State 5) := by
  have hp : ValidParams 5 2 3 4 := ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hadm0 : IsAdmissible 2 3 4 ((0, 3) : State 5) := by decide
  have hcol : IsCollapseState 2 3 4 ((1, 4) : State 5) := by
    rw [isCollapseState_def_iff]
    decide
  have hstep : traj 2 3 4 ((0, 3) : State 5) 1 = (1, 4) := by
    simp only [traj_zero, traj_succ, step_def]
    decide
  have hfix : ∀ k, traj 2 3 4 ((1, 4) : State 5) k = (1, 4) := by
    intro k
    induction k with
    | zero => exact traj_zero 2 3 4 ((1, 4) : State 5)
    | succ k ih =>
      rw [traj_succ, ih]
      simp only [step_def]
      decide
  refine ⟨hp, by omega, hadm0, hcol, hstep, ?_⟩
  rw [resultsInCollapse_iff]
  refine ⟨1, ?_⟩
  rw [inCollapseFrom_iff]
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [traj_add, hstep, hfix k]
  exact ((isCollapseState_def_iff 2 3 4 ((1, 4) : State 5)).mp hcol).2

/-- **Formalization note 2 (Collapse state coordinates)** (`archiv-2-CM.tex:103`, `224-228`):
For `(n, d, l₁, l₂) = (5, 2, 4, 4)` (`l₁ > n - d`), the states `(0, 2)` and `(2, 0)` written in the
proofs as `(0, d)` and `(d, 0)` are neither admissible nor collapse states, whereas `(-1, 1)` and
`(1, -1)` (`(-1, d - 1)` and `(d - 1, -1)`) are valid admissible collapse states. -/
theorem erratum_collapse_coordinates_counterexample :
    ValidParams 5 2 4 4 ∧
      5 - 2 < 4 ∧
      ¬IsAdmissible 2 4 4 ((0, 2) : State 5) ∧
      ¬IsCollapseState 2 4 4 ((0, 2) : State 5) ∧
      ¬IsAdmissible 2 4 4 ((2, 0) : State 5) ∧
      ¬IsCollapseState 2 4 4 ((2, 0) : State 5) ∧
      IsCollapseState 2 4 4 ((-1, (2 : ZMod 5) - 1) : State 5) ∧
      IsCollapseState 2 4 4 (((2 : ZMod 5) - 1, -1) : State 5) := by
  simp only [isCollapseState_def_iff]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-- **Formalization note 3 (Theorem 2 Case 1 when `l₁ ≤ d` and `l₂ > n - d`)**
(`archiv-2-CM.tex:174`, `184-190`): For `(n, d, l₁, l₂) = (4, 2, 2, 3)`, we have `l₁ = 2 ≤ 4 - 2`
and `l₁ + l₂ = 5 > 4 = n`, yet the admissible state `(0, 3)` generates a limit cycle of minimal
period `T = 6 ≠ 5 = l₁ + l₂` with asymptotic average velocities `v₁ = v₂ = 2 / 3 ≠ 4 / 5`. -/
theorem erratum_theorem2_case1_period_counterexample :
    ValidParams 4 2 2 3 ∧
      2 ≤ 4 - 2 ∧
      4 < 2 + 3 ∧
      IsAdmissible 2 2 3 ((0, 3) : State 4) ∧
      IsLimitCycle 2 2 3 ((0, 3) : State 4) 0 6 ∧
      (∀ k, 0 < k → k < 6 → traj 2 2 3 ((0, 3) : State 4) k ≠ (0, 3)) ∧
      Tendsto (fun t : ℕ ↦ (dist1 2 2 3 ((0, 3) : State 4) t : ℝ) / (t : ℝ)) atTop
        (nhds ((2 : ℝ) / (3 : ℝ))) ∧
      Tendsto (fun t : ℕ ↦ (dist2 2 2 3 ((0, 3) : State 4) t : ℝ) / (t : ℝ)) atTop
        (nhds ((2 : ℝ) / (3 : ℝ))) := by
  have hp : ValidParams 4 2 2 3 := ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hadm : IsAdmissible 2 2 3 ((0, 3) : State 4) := by decide
  have hper6 : traj 2 2 3 ((0, 3) : State 4) 6 = (0, 3) := by
    simp only [traj_zero, traj_succ, step_def]
    decide
  have hcyc : IsLimitCycle 2 2 3 ((0, 3) : State 4) 0 6 := by
    rw [isLimitCycle_iff]
    refine ⟨by omega, ?_⟩
    intro t _
    calc
      traj 2 2 3 ((0, 3) : State 4) (t + 6) =
          traj 2 2 3 (traj 2 2 3 ((0, 3) : State 4) 6) t := by
            rw [Nat.add_comm, traj_add]
      _ = traj 2 2 3 ((0, 3) : State 4) t := by rw [hper6]
  have hmin : ∀ k, 0 < k → k < 6 → traj 2 2 3 ((0, 3) : State 4) k ≠ (0, 3) := by
    intro k hk0 hk6
    interval_cases k <;> (simp only [traj_zero, traj_succ, step_def]; decide)
  have hd1_6 : dist1 2 2 3 ((0, 3) : State 4) 6 = 4 := by
    simp only [dist1_zero, dist1_succ, traj_zero, traj_succ, step_def]
    decide
  have hd2_6 : dist2 2 2 3 ((0, 3) : State 4) 6 = 4 := by
    simp only [dist2_zero, dist2_succ, traj_zero, traj_succ, step_def]
    decide
  have hv1 := tendsto_avgVelocity1_of_isLimitCycle hcyc
  have hv2 := tendsto_avgVelocity2_of_isLimitCycle hcyc
  rw [traj_zero, hd1_6] at hv1
  rw [traj_zero, hd2_6] at hv2
  have hratio : ((4 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = (2 : ℝ) / (3 : ℝ) := by norm_num
  rw [hratio] at hv1 hv2
  exact ⟨hp, by omega, by omega, hadm, hcyc, hmin, hv1, hv2⟩

/-- **Formalization note 3 (Theorem 2 Case 3 when `d < l₁ ≤ n - d < l₂`)**
(`archiv-2-CM.tex:174`, `200`): For `(n, d, l₁, l₂) = (5, 2, 3, 4)`, we have `l₁ = 3 ≤ 5 - 2` and
`l₁ + l₂ = 7 > 5 = n`, yet `d < l₁` and `n - d < l₂`, so the admissible state `(0, 3)` collapses
with asymptotic average velocities `v₁ = v₂ = 0 ≠ 5 / 7 = n / (l₁ + l₂)`. -/
theorem erratum_theorem2_case3_collapse_counterexample :
    ValidParams 5 2 3 4 ∧
      3 ≤ 5 - 2 ∧
      5 < 3 + 4 ∧
      IsAdmissible 2 3 4 ((0, 3) : State 5) ∧
      ResultsInCollapse 2 3 4 ((0, 3) : State 5) ∧
      Tendsto (fun t : ℕ ↦ (dist1 2 3 4 ((0, 3) : State 5) t : ℝ) / (t : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ (dist2 2 3 4 ((0, 3) : State 5) t : ℝ) / (t : ℝ)) atTop (nhds 0) ∧
      (0 : ℝ) ≠ (5 : ℝ) / ((3 + 4 : ℕ) : ℝ) := by
  obtain ⟨hp, hle, hadm0, _, _, hres⟩ := erratum_collapse_criterion_counterexample
  obtain ⟨hv1, hv2⟩ := tendsto_avgVelocity_of_resultsInCollapse hres
  exact ⟨hp, hle, by omega, hadm0, hres, hv1, hv2, by norm_num⟩

/-- **Formalization note 4 (Theorem 2 proof waypoint `(d + l₁, d)` at `l₁ = l₂ = n - d`)**
(`archiv-2-CM.tex:193`): For `(n, d, l₁, l₂) = (5, 2, 3, 3)`, we have `n < l₁ + l₂` and
`l₂ ≤ n - d`, yet `(l₁, 0) = (3, 0)` transitions `(3, 0) → (4, 1) → (4, 2) → (0, 3)` and never
visits `(d + l₁, d) = (0, 2)` on its 6-cycle. -/
theorem erratum_theorem2_boundary_waypoint_counterexample :
    ValidParams 5 2 3 3 ∧
      5 < 3 + 3 ∧
      3 ≤ 5 - 2 ∧
      traj 2 3 3 ((3, 0) : State 5) 2 ≠ ((2 : ZMod 5) + 3, 2) ∧
      ∀ k < 6, traj 2 3 3 ((3, 0) : State 5) k ≠ ((2 : ZMod 5) + 3, 2) := by
  have hp : ValidParams 5 2 3 3 := ⟨by omega, by omega, by omega, by omega, by omega⟩
  have h2 : traj 2 3 3 ((3, 0) : State 5) 2 ≠ ((2 : ZMod 5) + 3, 2) := by
    simp only [traj_zero, traj_succ, step_def]
    decide
  have hall : ∀ k < 6, traj 2 3 3 ((3, 0) : State 5) k ≠ ((2 : ZMod 5) + 3, 2) := by
    intro k hk
    interval_cases k <;> (simp only [traj_zero, traj_succ, step_def]; decide)
  exact ⟨hp, by omega, by omega, h2, hall⟩

/-- **Formalization note 5 (Section 8 Conclusion three-mode completeness)**
(`archiv-2-CM.tex:235-240`): For `(n, d, l₁, l₂) = (4, 2, 2, 3)`, `ValidParams 4 2 2 3` holds and
`(0, 3)` is admissible, yet its asymptotic average velocity `2 / 3` does not belong to
`{1, n / (l₁ + l₂), 0} = {1, 4 / 5, 0}`. -/
theorem erratum_conclusion_three_modes_counterexample :
    ValidParams 4 2 2 3 ∧
      (2 : ℝ) / 3 ≠ 1 ∧
      (2 : ℝ) / 3 ≠ (4 : ℝ) / ((2 + 3 : ℕ) : ℝ) ∧
      (2 : ℝ) / 3 ≠ 0 ∧
      IsAdmissible 2 2 3 ((0, 3) : State 4) ∧
      Tendsto (fun t : ℕ ↦ (dist1 2 2 3 ((0, 3) : State 4) t : ℝ) / (t : ℝ)) atTop
        (nhds ((2 : ℝ) / 3)) ∧
      Tendsto (fun t : ℕ ↦ (dist2 2 2 3 ((0, 3) : State 4) t : ℝ) / (t : ℝ)) atTop
        (nhds ((2 : ℝ) / 3)) := by
  obtain ⟨hp, _, _, hadm, _, _, hv1, hv2⟩ := erratum_theorem2_case1_period_counterexample
  exact ⟨hp, by norm_num, by norm_num, by norm_num, hadm, hv1, hv2⟩

/-- Explicit universal refutation of the literal necessity `n - d < l₁` for collapse-state
existence in Lemma 3 (`archiv-2-CM.tex:99-104`). -/
theorem not_lemma3_literal_necessity :
    ¬(∀ n d l₁ l₂ : ℕ, ValidParams n d l₁ l₂ →
      ((∃ x : State n, IsCollapseState d l₁ l₂ x) ↔ n - d < l₁)) := by
  intro h
  obtain ⟨hp, hle, _, hcol, _, _⟩ := erratum_collapse_criterion_counterexample
  have hlt := (h 5 2 3 4 hp).mp ⟨(1, 4), hcol⟩
  omega

/-- Explicit universal refutation of the literal period `l₁ + l₂` under `l₁ ≤ n - d` and
`n < l₁ + l₂` in Theorem 2 (`archiv-2-CM.tex:174`, `184-190`). -/
theorem not_theorem2_literal :
    ¬(∀ n d l₁ l₂ : ℕ, ValidParams n d l₁ l₂ → l₁ ≤ n - d → n < l₁ + l₂ →
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ →
        ∃ t₁, IsLimitCycle d l₁ l₂ x₀ t₁ (l₁ + l₂)) := by
  intro h
  obtain ⟨hp, hle, hlt, hadm, hc6, hmin, _, _⟩ := erratum_theorem2_case1_period_counterexample
  obtain ⟨t₁, hc5⟩ := h 4 2 2 3 hp hle hlt ((0, 3) : State 4) hadm
  have h0 : traj 2 2 3 ((0, 3) : State 4) (0 + t₁ * 6) = (0, 3) := by
    simpa [traj_zero] using traj_add_mul_period hc6 t₁
  have hstep5 :
      traj 2 2 3 ((0, 3) : State 4) (6 * t₁ + (2 + 3)) =
        traj 2 2 3 ((0, 3) : State 4) (6 * t₁) :=
    ((isLimitCycle_iff 2 2 3 ((0, 3) : State 4) t₁ (2 + 3)).mp hc5).2 (6 * t₁) (by omega)
  have hmul : 6 * t₁ = 0 + t₁ * 6 := by ring
  have hlhs :
      traj 2 2 3 ((0, 3) : State 4) (6 * t₁ + (2 + 3)) =
        traj 2 2 3 ((0, 3) : State 4) 5 := by
    rw [hmul, traj_add, h0]
  rw [hlhs, hmul, h0] at hstep5
  exact hmin 5 (by omega) (by omega) hstep5

/-- Explicit universal refutation of the literal asymptotic velocity formula
`v₁ = v₂ = n / (l₁ + l₂)` under `l₁ ≤ n - d` and `n < l₁ + l₂` in Theorem 2
(`archiv-2-CM.tex:174`, `184-209`). -/
theorem not_theorem2_literal_velocity :
    ¬(∀ n d l₁ l₂ : ℕ, ValidParams n d l₁ l₂ → l₁ ≤ n - d → n < l₁ + l₂ →
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ →
        Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
          (nhds ((n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ))) ∧
        Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
          (nhds ((n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ)))) := by
  intro h
  obtain ⟨hp, hle, hlt, hadm0, _, hv1, _, hne⟩ := erratum_theorem2_case3_collapse_counterexample
  have hv := (h 5 2 3 4 hp hle hlt ((0, 3) : State 5) hadm0).1
  exact hne (tendsto_nhds_unique hv1 hv)

/-- Explicit universal refutation of the literal non-collapse claim under `¬(n - d < l₁)` in
Theorem 3 (`archiv-2-CM.tex:217-218`). -/
theorem not_theorem3_literal :
    ¬(∀ n d l₁ l₂ : ℕ, ValidParams n d l₁ l₂ → ¬(n - d < l₁) →
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ → ¬ResultsInCollapse d l₁ l₂ x₀) := by
  intro h
  obtain ⟨hp, hle, hadm0, _, _, hres⟩ := erratum_collapse_criterion_counterexample
  exact h 5 2 3 4 hp (by omega) ((0, 3) : State 5) hadm0 hres

/-- Explicit universal refutation of the literal three-mode velocity dichotomy
`v ∈ {1, n / (l₁ + l₂), 0}` across all `ValidParams` in Section 8 (`archiv-2-CM.tex:235-240`). -/
theorem not_conclusion_three_modes_literal :
    ¬(∀ n d l₁ l₂ : ℕ, ValidParams n d l₁ l₂ →
      ∃ v : ℝ, (v = 1 ∨ v = (n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ) ∨ v = 0) ∧
        ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ →
          Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v) ∧
          Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v)) := by
  intro h
  obtain ⟨hp, hne1, hne2, hne0, hadm, hv1, _⟩ := erratum_conclusion_three_modes_counterexample
  obtain ⟨v, hv_cases, hlim⟩ := h 4 2 2 3 hp
  have hv_eq : v = (2 : ℝ) / 3 := tendsto_nhds_unique (hlim ((0, 3) : State 4) hadm).1 hv1
  rcases hv_cases with rfl | rfl | rfl
  · exact hne1 hv_eq.symm
  · exact hne2 hv_eq.symm
  · exact hne0 hv_eq.symm

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 1 (`n < l₁ + l₂`). -/
theorem nonvacuity_lemma1 :
    ∃ n d l₁ l₂ : ℕ, ∃ x₀ : State n,
      ValidParams n d l₁ l₂ ∧ n < l₁ + l₂ ∧ IsAdmissible d l₁ l₂ x₀ :=
  ⟨5, 2, 3, 3, (3, 0), ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by decide⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 2: a non-trivial limit cycle
that is neither in free movement nor in collapse. -/
theorem nonvacuity_lemma2 :
    ∃ n d l₁ l₂ t₀ T : ℕ, ∃ x₀ : State n,
      ValidParams n d l₁ l₂ ∧
        IsAdmissible d l₁ l₂ x₀ ∧
        IsLimitCycle d l₁ l₂ x₀ t₀ T ∧
        ¬InFreeMovementFrom d l₁ l₂ x₀ t₀ ∧
        ¬InCollapseFrom d l₁ l₂ x₀ t₀ := by
  refine ⟨5, 2, 3, 3, 0, 6, (3, 0), ⟨by omega, by omega, by omega, by omega, by omega⟩,
    by decide, ?_, ?_, ?_⟩
  · have hper6 : traj 2 3 3 ((3, 0) : State 5) 6 = (3, 0) := by
      simp only [traj_zero, traj_succ, step_def]
      decide
    rw [isLimitCycle_iff]
    refine ⟨by omega, ?_⟩
    intro t _
    calc
      traj 2 3 3 ((3, 0) : State 5) (t + 6) =
          traj 2 3 3 (traj 2 3 3 ((3, 0) : State 5) 6) t := by
            rw [Nat.add_comm, traj_add]
      _ = traj 2 3 3 ((3, 0) : State 5) t := by rw [hper6]
  · intro hfree
    have h1 := ((inFreeMovementFrom_iff 2 3 3 ((3, 0) : State 5) 0).mp hfree 1 (by omega)).1
    have hd1 : delayed1 2 3 (traj 2 3 3 ((3, 0) : State 5) 1) := by
      simp only [traj_zero, traj_succ, step_def]
      decide
    exact h1 hd1
  · intro hcol
    have h0 := ((inCollapseFrom_iff 2 3 3 ((3, 0) : State 5) 0).mp hcol 0 (by omega)).1
    have hnd1 : ¬delayed1 2 3 (traj 2 3 3 ((3, 0) : State 5) 0) := by
      simp only [traj_zero]
      decide
    exact hnd1 h0

/-- Unconditional non-degenerate joint-hypothesis witness for the literal Lemma 3 sufficient
condition `n - d < l₁`. -/
theorem nonvacuity_lemma3_gt_sub :
    ∃ n d l₁ l₂ : ℕ, ∃ x₀ : State n,
      ValidParams n d l₁ l₂ ∧ n - d < l₁ ∧ IsAdmissible d l₁ l₂ x₀ :=
  ⟨5, 2, 4, 4, (4, 1), ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by decide⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1 (`l₁ + l₂ ≤ n`). -/
theorem nonvacuity_theorem1_free_movement :
    ∃ n d l₁ l₂ : ℕ, ∃ x₀ : State n,
      ValidParams n d l₁ l₂ ∧ l₁ + l₂ ≤ n ∧ IsAdmissible d l₁ l₂ x₀ :=
  ⟨6, 2, 2, 3, (0, 3), ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by decide⟩

/-- Unconditional non-degenerate joint-hypothesis witness for repaired Theorem 2
(`n < l₁ + l₂ ∧ l₂ ≤ n - d`). -/
theorem nonvacuity_theorem2_intermediate_cycle :
    ∃ n d l₁ l₂ : ℕ, ∃ x₀ : State n,
      ValidParams n d l₁ l₂ ∧ n < l₁ + l₂ ∧ l₂ ≤ n - d ∧ IsAdmissible d l₁ l₂ x₀ :=
  ⟨5, 2, 3, 3, (3, 0), ⟨by omega, by omega, by omega, by omega, by omega⟩,
    by omega, by omega, by decide⟩

/-- Unconditional non-degenerate joint-hypothesis witness for repaired Theorem 3
(`d < l₁ ∧ n - d < l₂`). -/
theorem nonvacuity_theorem3_collapse_criterion :
    ∃ n d l₁ l₂ : ℕ, ∃ x₀ : State n,
      ValidParams n d l₁ l₂ ∧ d < l₁ ∧ n - d < l₂ ∧ IsAdmissible d l₁ l₂ x₀ := by
  obtain ⟨hp, _, hadm0, _, _, _⟩ := erratum_collapse_criterion_counterexample
  exact ⟨5, 2, 3, 4, (0, 3), hp, by omega, by omega, hadm0⟩

end

end Papers.arxiv_2104_09544
