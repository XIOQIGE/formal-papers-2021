module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Initial Generalized Potential and Extremal Minimizers

This module formalizes the initial generalized potential functional $F(y, x, t)$, its minimum value
$F(x, t) = \inf_{y \ge 0} F(y, x, t)$, the minimizer set, and the extremal minimizers
$y_*(x, t)$ and $y^*(x, t)$ for the one-dimensional pressureless gas dynamics initial-boundary
value problem (`arXiv:2104.10537v1`) under standard Lean axioms.

## Main declarations

- `exists_abs_u₀_le`, `exists_abs_ρ₀_le`, `intervalIntegrable_ρ₀`, `intervalIntegrable_u₀_mul_ρ₀`,
  `intervalIntegrable_id_mul_ρ₀`, `intervalIntegrable_initPotentialIntegrand`,
  `intervalIntegral_ρ₀_pos`, `intervalIntegral_sub_mul_ρ₀_pos`, `intervalIntegral_id_mul_ρ₀_pos`:
  initial-data boundedness, interval integrability, and strict integral positivity helpers.
- `initPotentialFun`, `initPotentialFun_eq_affine`, `continuousOn_initPotentialFun`,
  `initPotential`, `initArgmin`, `yMin`, `yMax`, `initPotentialFun_lt_of_gt_cutoff`,
  `isCompact_initArgmin`: initial potential functional, minimum, compact minimizer set, and
  extremal minimizers.
- `yMax_le_yMin_of_lt`, `yMax_zero_le_yMin_zero_of_lt`, `lowerSemicontinuous_yMin`,
  `upperSemicontinuous_yMax`, `initPotentialFun_lt_along_segment`,
  `initArgmin_eq_singleton_along_segment`, `yMin_eq_along_segment`, `yMax_eq_along_segment`,
  `erratum_l1_apex_counterexample`: non-crossing, semicontinuity, characteristic-segment uniqueness,
  and apex counterexample.
- `antitone_initPotential_space`, `locallyLipschitz_initPotential`, `continuous_initPotential`,
  `tendsto_yMin_nhdsLT`, `tendsto_yMax_nhdsLT`, `tendsto_yMin_nhdsGT`, `tendsto_yMax_nhdsGT`,
  `countable_yMin_lt_yMax`, `tendsto_yMin_nhdsGT_zero_time`, `tendsto_yMax_nhdsGT_zero_time`,
  `tendsto_yMin_atTop`: Lipschitz regularity, one-sided spatial limits, shock countability,
  small-time limits, and spatial coercivity.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Equations `\eqref{e2.1}` and `\eqref{e2.6}`: `initPotentialFun`, `initPotential`,
    `initArgmin`, `yMin`, `yMax`.
  - Lemma `` (items 2 and 4): `yMax_le_yMin_of_lt`, `monotone_yMin_space`,
    `monotone_yMax_space`, `lowerSemicontinuous_yMin`, `upperSemicontinuous_yMax`.
  - Lemma ``: `initPotentialFun_lt_along_segment`,
    `initArgmin_eq_singleton_along_segment`, `yMin_eq_along_segment`, `yMax_eq_along_segment`.
  - Lemma `` (initial potential part): `antitone_initPotential_space`,
    `lipschitzOnWith_initPotential_Icc_neg_of_bounds`,
    `lipschitzOnWith_initPotential_Icc_of_bounds`, `locallyLipschitz_initPotential`,
    `continuous_initPotential`.
  - Remark `` (item b): `tendsto_yMin_nhdsLT`, `tendsto_yMax_nhdsLT`,
    `continuousWithinAt_yMin_Iic`, `tendsto_yMin_nhdsGT`, `tendsto_yMax_nhdsGT`,
    `continuousWithinAt_yMax_Ici`, `countable_yMin_lt_yMax`.

## Formalization Notes

- In Lemma `` (`IBV_PGD_ArXiv18_04_21.tex`, lines 199--202), strict inequality
  $F(y, x', t') > F(y(x, t), x', t')$ for $y \ne y(x, t)$ is stated on the closed segment from
  $(y(x, t), 0)$ to $(x, t)$ without excluding the apex $(x', t') = (x, t)$ (unlike Lemma
  ``). `erratum_l1_apex_counterexample` refutes strict inequality at a shock apex, while
  `initPotentialFun_lt_along_segment` proves the sharp statement under $(x', t') \ne (x, t)$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace Papers.arxiv_2104_10537

/-! ### Initial Data Bounds, Integrability, and Strict Positivity Helpers -/

section DataHelpers

/-- A bounded velocity profile on `[0, ∞)` admits a nonnegative uniform bound on `[0, ∞)`. -/
theorem exists_abs_u₀_le {u₀ : ℝ → ℝ} (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0)) :
    ∃ M ≥ 0, ∀ x ≥ 0, |u₀ x| ≤ M := by
  rcases Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp hu₀_bdd with ⟨r, hr⟩
  refine ⟨max r 0, le_max_right r 0, fun x hx ↦ ?_⟩
  have hmem : u₀ x ∈ Metric.closedBall (0 : ℝ) r := hr ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hmem.trans (le_max_left r 0)

/-- A locally bounded density profile on `[0, ∞)` admits a nonnegative uniform bound on `[0, R]`
for every `R ≥ 0`. -/
theorem exists_abs_ρ₀_le {ρ₀ : ℝ → ℝ}
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∀ x ∈ Set.Icc 0 R, |ρ₀ x| ≤ M := by
  rcases Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp (hρ₀_bdd R hR) with ⟨r, hr⟩
  refine ⟨max r 0, le_max_right r 0, fun x hx ↦ ?_⟩
  have hmem : ρ₀ x ∈ Metric.closedBall (0 : ℝ) r := hr ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hmem.trans (le_max_left r 0)

private lemma mem_Icc_max_of_mem_uIoc {y₁ y₂ η : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hη : η ∈ Set.uIoc y₁ y₂) : η ∈ Set.Icc 0 (max y₁ y₂) := by
  have hsub : η ∈ Set.Icc (min y₁ y₂) (max y₁ y₂) := Set.uIoc_subset_uIcc hη
  exact ⟨(le_min hy₁ hy₂).trans hsub.1, hsub.2⟩

private lemma intervalIntegrable_of_abs_le_on_Icc {f : ℝ → ℝ} (hf_meas : Measurable f)
    {y₁ y₂ C : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hC : ∀ η ∈ Set.Icc 0 (max y₁ y₂), |f η| ≤ C) :
    IntervalIntegrable f volume y₁ y₂ := by
  refine (intervalIntegrable_const (c := C)).mono_fun' hf_meas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun η hη ↦ ?_
  simpa [Real.norm_eq_abs] using hC η (mem_Icc_max_of_mem_uIoc hy₁ hy₂ hη)

/-- Measurable locally bounded `ρ₀` is interval integrable between any nonnegative endpoints. -/
theorem intervalIntegrable_ρ₀ {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) : IntervalIntegrable ρ₀ volume y₁ y₂ := by
  rcases exists_abs_ρ₀_le hρ₀_bdd (hy₁.trans (le_max_left y₁ y₂)) with ⟨M, _, hM⟩
  exact intervalIntegrable_of_abs_le_on_Icc hρ₀_meas hy₁ hy₂ hM

/-- Measurable locally bounded `ρ₀` is interval integrable on `0..y` for `0 ≤ y`. -/
theorem intervalIntegrable_ρ₀_zero {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable ρ₀ volume 0 y :=
  intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd le_rfl hy

/-- The initial momentum density `u₀ * ρ₀` is interval integrable between nonnegative endpoints. -/
theorem intervalIntegrable_u₀_mul_ρ₀ {ρ₀ u₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hu₀_meas : Measurable u₀) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0)) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) : IntervalIntegrable (u₀ * ρ₀) volume y₁ y₂ := by
  rcases exists_abs_u₀_le hu₀_bdd with ⟨Mu, hMu0, hMu⟩
  rcases exists_abs_ρ₀_le hρ₀_bdd (hy₁.trans (le_max_left y₁ y₂)) with ⟨Mρ, _, hMρ⟩
  refine intervalIntegrable_of_abs_le_on_Icc (hu₀_meas.mul hρ₀_meas) hy₁ hy₂ (C := Mu * Mρ)
    fun η hη ↦ ?_
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hMu η hη.1) (hMρ η hη) (abs_nonneg _) hMu0

/-- The initial momentum density `u₀ * ρ₀` is interval integrable on `0..y` for `0 ≤ y`. -/
theorem intervalIntegrable_u₀_mul_ρ₀_zero {ρ₀ u₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hu₀_meas : Measurable u₀) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0)) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (u₀ * ρ₀) volume 0 y :=
  intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd le_rfl hy

/-- The first-moment density `η ↦ η * ρ₀ η` is interval integrable between nonnegative endpoints. -/
theorem intervalIntegrable_id_mul_ρ₀ {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    IntervalIntegrable (fun η ↦ η * ρ₀ η) volume y₁ y₂ :=
  (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂).continuousOn_mul continuousOn_id

/-- The first-moment density `η ↦ η * ρ₀ η` is interval integrable on `0..y` for `0 ≤ y`. -/
theorem intervalIntegrable_id_mul_ρ₀_zero {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun η ↦ η * ρ₀ η) volume 0 y :=
  intervalIntegrable_id_mul_ρ₀ hρ₀_meas hρ₀_bdd le_rfl hy

/-- `η ↦ (t * u₀ η + η - x) * ρ₀ η` is interval integrable between nonnegative endpoints. -/
theorem intervalIntegrable_initPotentialIntegrand {ρ₀ u₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hu₀_meas : Measurable u₀) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0)) (x t : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) :
    IntervalIntegrable (fun η ↦ (t * u₀ η + η - x) * ρ₀ η) volume y₁ y₂ := by
  have h1 := (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ hy₂).const_mul t
  have h2 := intervalIntegrable_id_mul_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂
  have h3 := (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂).const_mul x
  convert (h1.add h2).sub h3 using 1
  ext η; simp only [Pi.mul_apply]; ring

/-- `η ↦ (t * u₀ η + η - x) * ρ₀ η` is interval integrable on `0..y` for `0 ≤ y`. -/
theorem intervalIntegrable_initPotentialIntegrand_zero {ρ₀ u₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hu₀_meas : Measurable u₀) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0)) (x t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun η ↦ (t * u₀ η + η - x) * ρ₀ η) volume 0 y :=
  intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x t le_rfl hy

/-- Strict positivity of `∫ η in y₁..y₂, ρ₀ η` for `0 ≤ y₁ < y₂`. -/
theorem intervalIntegral_ρ₀_pos {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) : 0 < ∫ η in y₁..y₂, ρ₀ η :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ (hy₁.trans hy.le))
    (fun η hη ↦ hρ₀_pos η (hy₁.trans hη.1.le)) hy

/-- Strict positivity of `∫ η in y₁..y₂, (η - y₁) * ρ₀ η` for `0 ≤ y₁ < y₂`. -/
theorem intervalIntegral_sub_mul_ρ₀_pos {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) : 0 < ∫ η in y₁..y₂, (η - y₁) * ρ₀ η := by
  have hint : IntervalIntegrable (fun η ↦ (η - y₁) * ρ₀ η) volume y₁ y₂ :=
    (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ (hy₁.trans hy.le)).continuousOn_mul
      (continuousOn_id.sub continuousOn_const)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun η hη ↦ mul_pos (sub_pos.mpr hη.1) (hρ₀_pos η (hy₁.trans hη.1.le))) hy

/-- Strict positivity of `∫ η in y₁..y₂, η * ρ₀ η` for `0 ≤ y₁ < y₂`. -/
theorem intervalIntegral_id_mul_ρ₀_pos {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) : 0 < ∫ η in y₁..y₂, η * ρ₀ η :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_id_mul_ρ₀ hρ₀_meas hρ₀_bdd hy₁ (hy₁.trans hy.le))
    (fun η hη ↦ mul_pos (lt_of_le_of_lt hy₁ hη.1) (hρ₀_pos η (hy₁.trans hη.1.le))) hy

end DataHelpers

/-! ### 1. Initial Potential Functional -/

/-- The initial generalized potential functional
`F(y, x, t) = ∫ η in 0..y, (t * u₀ η + η - x) * ρ₀ η`. -/
noncomputable def initPotentialFun (ρ₀ u₀ : ℝ → ℝ) (y x t : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..y, (t * u₀ η + η - x) * ρ₀ η

/-- Unfolding equation for `initPotentialFun`. -/
theorem initPotentialFun_def (ρ₀ u₀ : ℝ → ℝ) (y x t : ℝ) :
    initPotentialFun ρ₀ u₀ y x t = ∫ η in (0 : ℝ)..y, (t * u₀ η + η - x) * ρ₀ η := rfl

/-- Evaluation formula for `initPotentialFun`. -/
@[grind =]
theorem initPotentialFun_apply (ρ₀ u₀ : ℝ → ℝ) (y x t : ℝ) :
    initPotentialFun ρ₀ u₀ y x t = ∫ η in (0 : ℝ)..y, (t * u₀ η + η - x) * ρ₀ η := rfl

/-- At `y = 0`, the initial potential functional vanishes identically. -/
@[simp, grind =]
theorem initPotentialFun_zero (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) :
    initPotentialFun ρ₀ u₀ 0 x t = 0 := by simp [initPotentialFun_apply]

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ}
    (hg_int : ∀ y₁ ≥ 0, ∀ y₂ ≥ 0, IntervalIntegrable g volume y₁ y₂)
    (hg_bdd : ∀ R ≥ 0, ∃ M ≥ 0, ∀ η ∈ Set.Icc 0 R, |g η| ≤ M) :
    ContinuousOn (fun y ↦ ∫ η in (0 : ℝ)..y, g η) (Set.Ici 0) := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases hg_bdd (y₀ + 1) (by linarith [Set.mem_Ici.mp hy₀]) with ⟨M, hM0, hM⟩
  refine ⟨min 1 (ε / (M + 1)), by positivity, fun y hy hdist ↦ ?_⟩
  have hy_le : y ≤ y₀ + 1 := by
    have h1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
    linarith [abs_lt.mp h1]
  have hsub : (∫ η in (0 : ℝ)..y, g η) - (∫ η in (0 : ℝ)..y₀, g η) = ∫ η in y₀..y, g η := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 le_rfl y₀ hy₀) (hg_int y₀ hy₀ y hy)]
  rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
  have hbound : ‖∫ η in y₀..y, g η‖ ≤ M * |y - y₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ ?_
    have hIcc := mem_Icc_max_of_mem_uIoc hy₀ hy hη
    simpa [Real.norm_eq_abs] using hM η ⟨hIcc.1, hIcc.2.trans (max_le (by linarith) hy_le)⟩
  have hlt := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
  have hM1 : 0 < M + 1 := by linarith
  calc
    ‖∫ η in y₀..y, g η‖ ≤ (M + 1) * |y - y₀| := by nlinarith [abs_nonneg (y - y₀)]
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hlt hM1
    _ = ε := mul_div_cancel₀ ε hM1.ne'

section InitPotentialFunAPI

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd

/-- Three-term affine decomposition of `initPotentialFun` in `(x, t)` for `0 ≤ y`. -/
theorem initPotentialFun_eq_affine {y : ℝ} (hy : 0 ≤ y) (x t : ℝ) :
    initPotentialFun ρ₀ u₀ y x t =
      t * (∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η) + (∫ η in (0 : ℝ)..y, η * ρ₀ η) -
        x * (∫ η in (0 : ℝ)..y, ρ₀ η) := by
  have huρ : IntervalIntegrable (fun η ↦ u₀ η * ρ₀ η) volume 0 y :=
    intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy
  have hηρ := intervalIntegrable_id_mul_ρ₀_zero hρ₀_meas hρ₀_bdd hy
  have hρ := intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy
  have heq : (fun η ↦ (t * u₀ η + η - x) * ρ₀ η) =
      fun η ↦ t * (u₀ η * ρ₀ η) + η * ρ₀ η - x * ρ₀ η := by ext η; ring
  rw [initPotentialFun_apply, heq,
    intervalIntegral.integral_sub ((huρ.const_mul t).add hηρ) (hρ.const_mul x),
    intervalIntegral.integral_add (huρ.const_mul t) hηρ,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Joint continuity of `(y, x, t) ↦ initPotentialFun ρ₀ u₀ y x t` on `{p | 0 ≤ p.1}`. -/
theorem continuousOn_initPotentialFun :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ initPotentialFun ρ₀ u₀ p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 ≤ p.1} := by
  have hc_ρ := continuousOn_primitive_Ici
    (fun y₁ hy₁ y₂ hy₂ ↦ intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂)
    (fun R hR ↦ exists_abs_ρ₀_le hρ₀_bdd hR)
  have hc_uρ : ContinuousOn (fun y ↦ ∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η) (Set.Ici 0) := by
    refine continuousOn_primitive_Ici
      (fun y₁ hy₁ y₂ hy₂ ↦ intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ hy₂)
      fun R hR ↦ ?_
    rcases exists_abs_u₀_le hu₀_bdd with ⟨Mu, hMu0, hMu⟩
    rcases exists_abs_ρ₀_le hρ₀_bdd hR with ⟨Mρ, hMρ0, hMρ⟩
    exact ⟨Mu * Mρ, mul_nonneg hMu0 hMρ0,
      fun η hη ↦ by rw [abs_mul]; exact mul_le_mul (hMu η hη.1) (hMρ η hη) (abs_nonneg _) hMu0⟩
  have hc_ηρ : ContinuousOn (fun y ↦ ∫ η in (0 : ℝ)..y, η * ρ₀ η) (Set.Ici 0) := by
    refine continuousOn_primitive_Ici
      (fun y₁ hy₁ y₂ hy₂ ↦ intervalIntegrable_id_mul_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂) fun R hR ↦ ?_
    rcases exists_abs_ρ₀_le hρ₀_bdd hR with ⟨Mρ, hMρ0, hMρ⟩
    refine ⟨R * Mρ, mul_nonneg hR hMρ0, fun η hη ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg hη.1]
    exact mul_le_mul hη.2 (hMρ η hη) (abs_nonneg _) hR
  have hmaps : Set.MapsTo Prod.fst {p : ℝ × ℝ × ℝ | 0 ≤ p.1} (Set.Ici 0) := fun _ hp ↦ hp
  refine ((((continuous_snd.comp continuous_snd).continuousOn.mul
    (hc_uρ.comp continuous_fst.continuousOn hmaps)).add
      (hc_ηρ.comp continuous_fst.continuousOn hmaps)).sub
        ((continuous_fst.comp continuous_snd).continuousOn.mul
          (hc_ρ.comp continuous_fst.continuousOn hmaps))).congr fun p hp ↦ ?_
  exact initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hp p.2.1 p.2.2

/-- Continuity of `y ↦ initPotentialFun ρ₀ u₀ y x t` on `[0, ∞)` for fixed `(x, t)`. -/
theorem continuousOn_initPotentialFun_Ici (x t : ℝ) :
    ContinuousOn (fun y ↦ initPotentialFun ρ₀ u₀ y x t) (Set.Ici 0) :=
  (continuousOn_initPotentialFun hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd).comp
    (continuous_id.prodMk (continuous_const (y := (x, t)))).continuousOn fun _ hy ↦ hy

/-- Difference of `initPotentialFun` at two spatial points `x₁, x₂` for fixed `y ≥ 0` and `t`. -/
theorem initPotentialFun_sub_space {y : ℝ} (hy : 0 ≤ y) (x₁ x₂ t : ℝ) :
    initPotentialFun ρ₀ u₀ y x₁ t - initPotentialFun ρ₀ u₀ y x₂ t =
      (x₂ - x₁) * ∫ η in (0 : ℝ)..y, ρ₀ η := by
  rw [initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy x₁ t,
    initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy x₂ t]
  ring

/-- Difference of `initPotentialFun` at two times `t₁, t₂` for fixed `y ≥ 0` and `x`. -/
theorem initPotentialFun_sub_time {y : ℝ} (hy : 0 ≤ y) (x t₁ t₂ : ℝ) :
    initPotentialFun ρ₀ u₀ y x t₁ - initPotentialFun ρ₀ u₀ y x t₂ =
      (t₁ - t₂) * ∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η := by
  rw [initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy x t₁,
    initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy x t₂]
  ring

/-- Difference of `initPotentialFun` between `y₁ ≥ 0` and `y₂ ≥ 0` as an interval integral. -/
theorem initPotentialFun_sub_eq_intervalIntegral {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (x t : ℝ) :
    initPotentialFun ρ₀ u₀ y₂ x t - initPotentialFun ρ₀ u₀ y₁ x t =
      ∫ η in y₁..y₂, (t * u₀ η + η - x) * ρ₀ η := by
  have h01 := intervalIntegrable_initPotentialIntegrand_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x t
    hy₁
  have h12 := intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x t
    hy₁ hy₂
  simp only [initPotentialFun_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals h01 h12]

end InitPotentialFunAPI

/-! ### 2. Minimum Initial Potential, Argmin Set, and Extremal Minimizers -/

/-- The minimum initial potential `F(x, t) = inf_{y ≥ 0} F(y, x, t)`. -/
noncomputable def initPotential (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf ((fun y ↦ initPotentialFun ρ₀ u₀ y x t) '' Set.Ici 0)

/-- Unfolding equation for `initPotential`. -/
theorem initPotential_def (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) :
    initPotential ρ₀ u₀ x t = sInf ((fun y ↦ initPotentialFun ρ₀ u₀ y x t) '' Set.Ici 0) := rfl

/-- Set of nonnegative minimizers of `y ↦ initPotentialFun ρ₀ u₀ y x t`. -/
def initArgmin (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) : Set ℝ :=
  {y ∈ Set.Ici 0 | initPotentialFun ρ₀ u₀ y x t = initPotential ρ₀ u₀ x t}

/-- Unfolding equation for `initArgmin`. -/
theorem initArgmin_def (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) :
    initArgmin ρ₀ u₀ x t =
      {y ∈ Set.Ici 0 | initPotentialFun ρ₀ u₀ y x t = initPotential ρ₀ u₀ x t} := rfl

/-- Membership characterization for `initArgmin`. -/
@[simp, grind =]
theorem mem_initArgmin_iff {ρ₀ u₀ : ℝ → ℝ} {x t y : ℝ} :
    y ∈ initArgmin ρ₀ u₀ x t ↔
      0 ≤ y ∧ initPotentialFun ρ₀ u₀ y x t = initPotential ρ₀ u₀ x t := Iff.rfl

/-- Leftmost minimizer `y_*(x, t) = inf (initArgmin ρ₀ u₀ x t)`. -/
noncomputable def yMin (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) : ℝ := sInf (initArgmin ρ₀ u₀ x t)

/-- Unfolding equation for `yMin`. -/
theorem yMin_def (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) : yMin ρ₀ u₀ x t = sInf (initArgmin ρ₀ u₀ x t) := rfl

/-- Rightmost minimizer `y^*(x, t) = sup (initArgmin ρ₀ u₀ x t)`. -/
noncomputable def yMax (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) : ℝ := sSup (initArgmin ρ₀ u₀ x t)

/-- Unfolding equation for `yMax`. -/
theorem yMax_def (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ) : yMax ρ₀ u₀ x t = sSup (initArgmin ρ₀ u₀ x t) := rfl

section CutoffAndCompactness

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd

/-- Coercivity cutoff: if `|u₀ η| ≤ M` on `[0, ∞)` and `Y₀ = max 0 (x + |t| * M)`, then
`initPotentialFun ρ₀ u₀ Y₀ x t < initPotentialFun ρ₀ u₀ y x t` for every `y > Y₀`. -/
theorem initPotentialFun_lt_of_gt_cutoff {M x t y : ℝ} (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M)
    (hy : max 0 (x + |t| * M) < y) :
    initPotentialFun ρ₀ u₀ (max 0 (x + |t| * M)) x t < initPotentialFun ρ₀ u₀ y x t := by
  have hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr ⟨M, by
      rintro _ ⟨η, hη, rfl⟩; simpa [Metric.mem_closedBall, Real.dist_eq] using hu₀_bound η hη⟩
  set Y₀ := max 0 (x + |t| * M)
  have hY₀ : 0 ≤ Y₀ := le_max_left 0 _
  have hy0 : 0 ≤ y := hY₀.trans hy.le
  have hdiff := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hY₀ hy0
    x t
  have hint := intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x t hY₀
    hy0
  have hpos : 0 < ∫ η in Y₀..y, (t * u₀ η + η - x) * ρ₀ η := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun η hη ↦ ?_) hy
    have hη0 : 0 ≤ η := hY₀.trans hη.1.le
    have habs : |t * u₀ η| ≤ |t| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu₀_bound η hη0) (abs_nonneg t)
    have hlin : x + |t| * M < η := lt_of_le_of_lt (le_max_right 0 _) hη.1
    exact mul_pos (by linarith [neg_abs_le (t * u₀ η)]) (hρ₀_pos η hη0)
  linarith

section WithBoundedVelocity

variable (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
include hu₀_bdd

private lemma exists_global_minimizer_in_Icc {M : ℝ} (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M)
    (x t : ℝ) :
    ∃ y₀ ∈ Set.Icc 0 (max 0 (x + |t| * M)),
      ∀ y ≥ 0, initPotentialFun ρ₀ u₀ y₀ x t ≤ initPotentialFun ρ₀ u₀ y x t := by
  set Y₀ := max 0 (x + |t| * M)
  have hY₀ : 0 ≤ Y₀ := le_max_left 0 _
  have hcont : ContinuousOn (fun y ↦ initPotentialFun ρ₀ u₀ y x t) (Set.Icc 0 Y₀) :=
    (continuousOn_initPotentialFun_Ici hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x t).mono fun _ hy ↦ hy.1
  rcases isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hY₀⟩ hcont with
    ⟨y₀, hy₀_mem, hy₀_min⟩
  refine ⟨y₀, hy₀_mem, fun y hy ↦ ?_⟩
  by_cases hyY : y ≤ Y₀
  · exact hy₀_min ⟨hy, hyY⟩
  · push Not at hyY
    exact (hy₀_min ⟨hY₀, le_rfl⟩).trans
      (initPotentialFun_lt_of_gt_cutoff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bound hyY).le

/-- The values of `initPotentialFun` on `[0, ∞)` are bounded from below. -/
theorem bddBelow_image_initPotentialFun (x t : ℝ) :
    BddBelow ((fun y ↦ initPotentialFun ρ₀ u₀ y x t) '' Set.Ici 0) := by
  rcases exists_abs_u₀_le hu₀_bdd with ⟨M, _, hM⟩
  rcases exists_global_minimizer_in_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hM x t with
    ⟨y₀, _, hy₀⟩
  exact ⟨initPotentialFun ρ₀ u₀ y₀ x t, by rintro _ ⟨y, hy, rfl⟩; exact hy₀ y hy⟩

/-- `initPotential` bounds `initPotentialFun` from below at every `y ≥ 0`. -/
theorem initPotential_le {y : ℝ} (hy : 0 ≤ y) (x t : ℝ) :
    initPotential ρ₀ u₀ x t ≤ initPotentialFun ρ₀ u₀ y x t :=
  csInf_le (bddBelow_image_initPotentialFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
    ⟨y, hy, rfl⟩

/-- The minimum initial potential is nonpositive everywhere (`F(x, t) ≤ F(0, x, t) = 0`). -/
theorem initPotential_nonpos (x t : ℝ) : initPotential ρ₀ u₀ x t ≤ 0 :=
  (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd le_rfl x t).trans_eq
    (initPotentialFun_zero ρ₀ u₀ x t)

/-- Every minimizer in `initArgmin` lies in `[0, max 0 (x + |t| * M)]` when `|u₀| ≤ M` on
`[0, ∞)`. -/
theorem initArgmin_subset_Icc {M : ℝ} (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M) (x t : ℝ) :
    initArgmin ρ₀ u₀ x t ⊆ Set.Icc 0 (max 0 (x + |t| * M)) := by
  intro y hy
  rw [mem_initArgmin_iff] at hy
  refine ⟨hy.1, ?_⟩
  by_contra hgt
  push Not at hgt
  linarith [hy.2, initPotentialFun_lt_of_gt_cutoff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bound hgt,
    initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (le_max_left 0 (x + |t| * M)) x t]

/-- The minimizer set `initArgmin ρ₀ u₀ x t` is nonempty for all `(x, t)`. -/
theorem initArgmin_nonempty (x t : ℝ) : (initArgmin ρ₀ u₀ x t).Nonempty := by
  rcases exists_abs_u₀_le hu₀_bdd with ⟨M, _, hM⟩
  rcases exists_global_minimizer_in_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hM x t with
    ⟨y₀, hy₀_mem, hy₀_min⟩
  refine ⟨y₀, hy₀_mem.1, le_antisymm ?_
    (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₀_mem.1 x t)⟩
  refine le_csInf ⟨initPotentialFun ρ₀ u₀ 0 x t, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy₀_min y hy

/-- The minimizer set `initArgmin ρ₀ u₀ x t` is compact for all `(x, t)`. -/
theorem isCompact_initArgmin (x t : ℝ) : IsCompact (initArgmin ρ₀ u₀ x t) := by
  rcases exists_abs_u₀_le hu₀_bdd with ⟨M, _, hM⟩
  have hclosed : IsClosed (initArgmin ρ₀ u₀ x t) :=
    (continuousOn_initPotentialFun_Ici hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
      x t).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  exact isCompact_Icc.of_isClosed_subset hclosed
    (initArgmin_subset_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hM x t)

/-- `initArgmin ρ₀ u₀ x t` is bounded from below. -/
theorem bddBelow_initArgmin (x t : ℝ) : BddBelow (initArgmin ρ₀ u₀ x t) :=
  (isCompact_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).bddBelow

/-- `initArgmin ρ₀ u₀ x t` is bounded from above. -/
theorem bddAbove_initArgmin (x t : ℝ) : BddAbove (initArgmin ρ₀ u₀ x t) :=
  (isCompact_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).bddAbove

/-- The leftmost minimizer `yMin` belongs to `initArgmin`. -/
theorem yMin_mem_initArgmin (x t : ℝ) : yMin ρ₀ u₀ x t ∈ initArgmin ρ₀ u₀ x t :=
  (isCompact_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).sInf_mem
    (initArgmin_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)

/-- The rightmost minimizer `yMax` belongs to `initArgmin`. -/
theorem yMax_mem_initArgmin (x t : ℝ) : yMax ρ₀ u₀ x t ∈ initArgmin ρ₀ u₀ x t :=
  (isCompact_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).sSup_mem
    (initArgmin_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)

/-- `yMin` is nonnegative everywhere. -/
theorem yMin_nonneg (x t : ℝ) : 0 ≤ yMin ρ₀ u₀ x t :=
  (mem_initArgmin_iff.mp (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).1

/-- `yMax` is nonnegative everywhere. -/
theorem yMax_nonneg (x t : ℝ) : 0 ≤ yMax ρ₀ u₀ x t :=
  (mem_initArgmin_iff.mp (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).1

/-- `yMin` is bounded above by every element of `initArgmin`. -/
theorem yMin_le_of_mem_initArgmin {x t y : ℝ} (hy : y ∈ initArgmin ρ₀ u₀ x t) :
    yMin ρ₀ u₀ x t ≤ y :=
  csInf_le (bddBelow_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) hy

/-- `yMax` bounds every element of `initArgmin` from above. -/
theorem le_yMax_of_mem_initArgmin {x t y : ℝ} (hy : y ∈ initArgmin ρ₀ u₀ x t) :
    y ≤ yMax ρ₀ u₀ x t :=
  le_csSup (bddAbove_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) hy

/-- `yMin` never exceeds `yMax`. -/
theorem yMin_le_yMax (x t : ℝ) : yMin ρ₀ u₀ x t ≤ yMax ρ₀ u₀ x t :=
  yMin_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)

/-- `initPotentialFun` attains `initPotential` at `yMin`. -/
theorem initPotentialFun_yMin (x t : ℝ) :
    initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ x t) x t = initPotential ρ₀ u₀ x t :=
  (mem_initArgmin_iff.mp (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).2

/-- `initPotentialFun` attains `initPotential` at `yMax`. -/
theorem initPotentialFun_yMax (x t : ℝ) :
    initPotentialFun ρ₀ u₀ (yMax ρ₀ u₀ x t) x t = initPotential ρ₀ u₀ x t :=
  (mem_initArgmin_iff.mp (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).2

end WithBoundedVelocity

end CutoffAndCompactness

/-! ### Initial Time `t = 0` Specializations -/

private lemma intervalIntegral_sub_mul_ρ₀_pos_of_ne {ρ₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x) (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    {y₀ y : ℝ} (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) (hne : y ≠ y₀) :
    0 < ∫ η in y₀..y, (η - y₀) * ρ₀ η := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hswap : ∫ η in y₀..y, (η - y₀) * ρ₀ η = ∫ η in y..y₀, (y₀ - η) * ρ₀ η := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      congr 1; ext η; ring
    rw [hswap]
    have hint : IntervalIntegrable (fun η ↦ (y₀ - η) * ρ₀ η) volume y y₀ :=
      (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy hy₀).continuousOn_mul
        (continuousOn_const.sub continuousOn_id)
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun η hη ↦ mul_pos (sub_pos.mpr hη.2) (hρ₀_pos η (hy.trans hη.1.le))) hlt
  · exact intervalIntegral_sub_mul_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd hy₀ hgt

section ZeroTime

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
include hρ₀_meas hρ₀_pos hρ₀_bdd

private lemma initPotentialFun_zero_time_lt (u₀ : ℝ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hne : y ≠ x) :
    initPotentialFun ρ₀ u₀ x x 0 < initPotentialFun ρ₀ u₀ y x 0 := by
  have heq : ∀ z, initPotentialFun ρ₀ u₀ z x 0 = ∫ η in (0 : ℝ)..z, (η - x) * ρ₀ η :=
    fun z ↦ by simp [initPotentialFun_apply]
  rw [heq x, heq y]
  have h0x : IntervalIntegrable (fun η ↦ (η - x) * ρ₀ η) volume 0 x :=
    (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hx).continuousOn_mul
      (continuousOn_id.sub continuousOn_const)
  have hxy : IntervalIntegrable (fun η ↦ (η - x) * ρ₀ η) volume x y :=
    (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hx hy).continuousOn_mul
      (continuousOn_id.sub continuousOn_const)
  linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxy,
    intervalIntegral_sub_mul_ρ₀_pos_of_ne hρ₀_meas hρ₀_pos hρ₀_bdd hx hy hne]

private lemma initPotential_zero_time_eq (u₀ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    initPotential ρ₀ u₀ x 0 = initPotentialFun ρ₀ u₀ x x 0 := by
  refine IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases hne : y = x
  · subst hne; exact le_rfl
  · exact (initPotentialFun_zero_time_lt hρ₀_meas hρ₀_pos hρ₀_bdd u₀ hx hy hne).le

/-- At `t = 0` and `x ≥ 0`, `x` is the unique nonnegative minimizer of `initPotentialFun`. -/
theorem initArgmin_zero_time {x : ℝ} (hx : 0 ≤ x) :
    initArgmin ρ₀ u₀ x 0 = {x} := by
  ext y
  simp only [mem_initArgmin_iff, Set.mem_singleton_iff,
    initPotential_zero_time_eq hρ₀_meas hρ₀_pos hρ₀_bdd u₀ hx]
  refine ⟨fun ⟨hy, heq⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact (initPotentialFun_zero_time_lt hρ₀_meas hρ₀_pos hρ₀_bdd u₀ hx hy hne).ne' heq
  · rintro rfl; exact ⟨hx, rfl⟩

/-- At `t = 0` and `x ≥ 0`, the leftmost minimizer equals `x`. -/
theorem yMin_zero_time {x : ℝ} (hx : 0 ≤ x) : yMin ρ₀ u₀ x 0 = x := by
  rw [yMin_def, initArgmin_zero_time hρ₀_meas hρ₀_pos hρ₀_bdd hx, csInf_singleton]

/-- At `t = 0` and `x ≥ 0`, the rightmost minimizer equals `x`. -/
theorem yMax_zero_time {x : ℝ} (hx : 0 ≤ x) : yMax ρ₀ u₀ x 0 = x := by
  rw [yMax_def, initArgmin_zero_time hρ₀_meas hρ₀_pos hρ₀_bdd hx, csSup_singleton]

/-- At `t = 0` and `x > 0`, the minimum initial potential is strictly negative. -/
theorem initPotential_zero_time_neg {x : ℝ} (hx : 0 < x) :
    initPotential ρ₀ u₀ x 0 < 0 := by
  rw [initPotential_zero_time_eq hρ₀_meas hρ₀_pos hρ₀_bdd u₀ hx.le]
  exact (initPotentialFun_zero_time_lt hρ₀_meas hρ₀_pos hρ₀_bdd u₀ hx.le le_rfl hx.ne).trans_eq
    (initPotentialFun_zero ρ₀ u₀ x 0)

/-- At `(x, t) = (0, 0)`, the minimum initial potential equals `0`. -/
theorem initPotential_zero_zero : initPotential ρ₀ u₀ 0 0 = 0 := by
  rw [initPotential_zero_time_eq hρ₀_meas hρ₀_pos hρ₀_bdd u₀ le_rfl, initPotentialFun_zero]

end ZeroTime

/-! ### 3. Spatial/Boundary Non-Crossing and Joint Semicontinuity of Extremal Minimizers -/

section NonCrossingAndSemicontinuity

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd

/-- Any minimizer at `x₁` is less than or equal to any minimizer at `x₂` whenever `x₁ < x₂`. -/
theorem le_of_mem_initArgmin_of_lt {x₁ x₂ t y₁ y₂ : ℝ} (hx : x₁ < x₂)
    (hy₁ : y₁ ∈ initArgmin ρ₀ u₀ x₁ t) (hy₂ : y₂ ∈ initArgmin ρ₀ u₀ x₂ t) :
    y₁ ≤ y₂ := by
  rw [mem_initArgmin_iff] at hy₁ hy₂
  by_contra hlt
  push Not at hlt
  have h1 : initPotentialFun ρ₀ u₀ y₁ x₁ t ≤ initPotentialFun ρ₀ u₀ y₂ x₁ t :=
    hy₁.2.trans_le (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂.1 x₁ t)
  have h2 : initPotentialFun ρ₀ u₀ y₂ x₂ t ≤ initPotentialFun ρ₀ u₀ y₁ x₂ t :=
    hy₂.2.trans_le (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₁.1 x₂ t)
  have hdiff₁ := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁.1 x₁ x₂ t
  have hdiff₂ := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂.1 x₁ x₂ t
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₂.1)
    (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₂.1 hy₁.1)
  have hsum : (x₂ - x₁) * ((∫ η in (0 : ℝ)..y₁, ρ₀ η) - (∫ η in (0 : ℝ)..y₂, ρ₀ η)) ≤ 0 := by
    linarith
  rw [← hadj, add_sub_cancel_left] at hsum
  linarith [mul_pos (sub_pos.mpr hx) (intervalIntegral_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd hy₂.1 hlt)]

/-- Spatial non-crossing of extremal minimizers: for `x₁ < x₂`, `yMax x₁ t ≤ yMin x₂ t`. -/
theorem yMax_le_yMin_of_lt {x₁ x₂ : ℝ} (hx : x₁ < x₂) (t : ℝ) :
    yMax ρ₀ u₀ x₁ t ≤ yMin ρ₀ u₀ x₂ t :=
  le_of_mem_initArgmin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx
    (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t)
    (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t)

/-- For fixed `t`, `x ↦ yMin ρ₀ u₀ x t` is monotonically increasing. -/
theorem monotone_yMin_space (t : ℝ) : Monotone (fun x ↦ yMin ρ₀ u₀ x t) := by
  intro x₁ x₂ hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t).trans
      (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hlt t)

/-- For fixed `t`, `x ↦ yMax ρ₀ u₀ x t` is monotonically increasing. -/
theorem monotone_yMax_space (t : ℝ) : Monotone (fun x ↦ yMax ρ₀ u₀ x t) := by
  intro x₁ x₂ hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hlt t).trans
      (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t)

/-- Boundary-time non-crossing at `x = 0`: for `0 < t₁ < t₂`, `yMax 0 t₁ ≤ yMin 0 t₂`. -/
theorem yMax_zero_le_yMin_zero_of_lt {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    yMax ρ₀ u₀ 0 t₁ ≤ yMin ρ₀ u₀ 0 t₂ := by
  set y₁ := yMax ρ₀ u₀ 0 t₁
  set y₂ := yMin ρ₀ u₀ 0 t₂
  have hy₁ : 0 ≤ y₁ := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t₁
  have hy₂ : 0 ≤ y₂ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t₂
  by_contra hlt
  push Not at hlt
  have hmin₁ : initPotentialFun ρ₀ u₀ y₁ 0 t₁ ≤ initPotentialFun ρ₀ u₀ y₂ 0 t₁ :=
    (initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t₁).trans_le
      (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂ 0 t₁)
  have hmin₂ : initPotentialFun ρ₀ u₀ y₂ 0 t₂ ≤ initPotentialFun ρ₀ u₀ y₁ 0 t₂ :=
    (initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t₂).trans_le
      (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₁ 0 t₂)
  rw [initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ 0 t₁,
    initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂ 0 t₁] at hmin₁
  rw [initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂ 0 t₂,
    initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ 0 t₂] at hmin₂
  have hcomb : (t₂ - t₁) *
      ((∫ η in (0 : ℝ)..y₁, η * ρ₀ η) - (∫ η in (0 : ℝ)..y₂, η * ρ₀ η)) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hmin₁ (ht₁.trans ht).le,
      mul_le_mul_of_nonneg_left hmin₂ ht₁.le]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_id_mul_ρ₀_zero hρ₀_meas hρ₀_bdd hy₂)
    (intervalIntegrable_id_mul_ρ₀ hρ₀_meas hρ₀_bdd hy₂ hy₁)
  rw [← hadj, add_sub_cancel_left] at hcomb
  linarith [mul_pos (sub_pos.mpr ht)
    (intervalIntegral_id_mul_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd hy₂ hlt)]

omit hρ₀_pos in
private lemma abs_initPotentialFun_sub_le_of_mem_Icc {Y Mu Mρ : ℝ}
    (hMu0 : 0 ≤ Mu) (hMρ0 : 0 ≤ Mρ) (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ Mu)
    (hρ₀_bound : ∀ η ∈ Set.Icc 0 Y, |ρ₀ η| ≤ Mρ)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) (p₁ p₂ : ℝ × ℝ) :
    |initPotentialFun ρ₀ u₀ y p₁.1 p₁.2 - initPotentialFun ρ₀ u₀ y p₂.1 p₂.2| ≤
      (1 + Mu) * Mρ * Y * dist p₁ p₂ := by
  have hY0 : 0 ≤ Y := hy.1.trans hy.2
  have hdecomp : initPotentialFun ρ₀ u₀ y p₁.1 p₁.2 - initPotentialFun ρ₀ u₀ y p₂.1 p₂.2 =
      (p₁.2 - p₂.2) * (∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η) -
        (p₁.1 - p₂.1) * (∫ η in (0 : ℝ)..y, ρ₀ η) := by
    rw [initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy.1 p₁.1 p₁.2,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy.1 p₂.1 p₂.2]; ring
  have hρ_le : |∫ η in (0 : ℝ)..y, ρ₀ η| ≤ Mρ * Y := by
    have hb : ‖∫ η in (0 : ℝ)..y, ρ₀ η‖ ≤ Mρ * |y - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ by
        have hIcc := mem_Icc_max_of_mem_uIoc le_rfl hy.1 hη
        simpa [Real.norm_eq_abs] using hρ₀_bound η ⟨hIcc.1, hIcc.2.trans (max_le hY0 hy.2)⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hy.2 hMρ0)
  have huρ_le : |∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η| ≤ Mu * Mρ * Y := by
    have hb : ‖∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η‖ ≤ (Mu * Mρ) * |y - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ by
        have hIcc := mem_Icc_max_of_mem_uIoc le_rfl hy.1 hη
        have hηY : η ∈ Set.Icc 0 Y := ⟨hIcc.1, hIcc.2.trans (max_le hY0 hy.2)⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hu₀_bound η hηY.1) (hρ₀_bound η hηY) (abs_nonneg _) hMu0
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hMu0 hMρ0))
  have hdx : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by simp [Prod.dist_eq, Real.dist_eq]
  have hdt : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by simp [Prod.dist_eq, Real.dist_eq]
  rw [hdecomp]
  calc
    |(p₁.2 - p₂.2) * (∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η) -
        (p₁.1 - p₂.1) * (∫ η in (0 : ℝ)..y, ρ₀ η)|
      ≤ |(p₁.2 - p₂.2) * (∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η)| +
          |(p₁.1 - p₂.1) * (∫ η in (0 : ℝ)..y, ρ₀ η)| := abs_sub _ _
    _ = |p₁.2 - p₂.2| * |∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η| +
          |p₁.1 - p₂.1| * |∫ η in (0 : ℝ)..y, ρ₀ η| := by rw [abs_mul, abs_mul]
    _ ≤ dist p₁ p₂ * (Mu * Mρ * Y) + dist p₁ p₂ * (Mρ * Y) := by gcongr
    _ = (1 + Mu) * Mρ * Y * dist p₁ p₂ := by ring

private lemma abs_initPotential_sub_le_of_bounds {R T Mu Mρ : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hMu0 : 0 ≤ Mu) (hMρ0 : 0 ≤ Mρ)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ Mu)
    (hρ₀_bound : ∀ η ∈ Set.Icc 0 (R + T * Mu), |ρ₀ η| ≤ Mρ)
    {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T)
    (hp₂ : p₂ ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T) :
    |initPotential ρ₀ u₀ p₁.1 p₁.2 - initPotential ρ₀ u₀ p₂.1 p₂.2| ≤
      (1 + Mu) * Mρ * (R + T * Mu) * dist p₁ p₂ := by
  have hone : ∀ q₁ q₂ : ℝ × ℝ, q₂ ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T →
      initPotential ρ₀ u₀ q₁.1 q₁.2 - initPotential ρ₀ u₀ q₂.1 q₂.2 ≤
        (1 + Mu) * Mρ * (R + T * Mu) * dist q₁ q₂ := by
    intro q₁ q₂ hq₂
    set y₂ := yMin ρ₀ u₀ q₂.1 q₂.2
    have hmem := initArgmin_subset_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hu₀_bound q₂.1 q₂.2
      (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd q₂.1 q₂.2)
    have hcut : max 0 (q₂.1 + |q₂.2| * Mu) ≤ R + T * Mu :=
      max_le (by positivity)
        (add_le_add hq₂.1.2 (mul_le_mul_of_nonneg_right (abs_le.mpr hq₂.2) hMu0))
    have hy₂ : y₂ ∈ Set.Icc 0 (R + T * Mu) := ⟨hmem.1, hmem.2.trans hcut⟩
    have hle := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂.1 q₁.1 q₁.2
    have heq := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd q₂.1 q₂.2
    have habs := abs_initPotentialFun_sub_le_of_mem_Icc hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
      hMu0 hMρ0 hu₀_bound hρ₀_bound hy₂ q₁ q₂
    linarith [le_abs_self (initPotentialFun ρ₀ u₀ y₂ q₁.1 q₁.2 -
      initPotentialFun ρ₀ u₀ y₂ q₂.1 q₂.2)]
  exact abs_sub_le_iff.mpr ⟨hone p₁ p₂ hp₂, dist_comm p₂ p₁ ▸ hone p₂ p₁ hp₁⟩

private lemma eventually_not_mem_initArgmin_on_Icc {p₀ : ℝ × ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hnot : ∀ y ∈ Set.Icc a b, y ∉ initArgmin ρ₀ u₀ p₀.1 p₀.2) :
    ∀ᶠ p in 𝓝 p₀, ∀ y ∈ Set.Icc a b, y ∉ initArgmin ρ₀ u₀ p.1 p.2 := by
  have hgap_pos : ∀ y ∈ Set.Icc a b,
      0 < initPotentialFun ρ₀ u₀ y p₀.1 p₀.2 - initPotential ρ₀ u₀ p₀.1 p₀.2 := fun y hy ↦ by
    have hle := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (ha.trans hy.1) p₀.1 p₀.2
    exact sub_pos.mpr (lt_of_le_of_ne hle fun h ↦ hnot y hy ⟨ha.trans hy.1, h.symm⟩)
  have hsub_Ici : Set.Icc a b ⊆ Set.Ici 0 := fun _ hy ↦ ha.trans hy.1
  have hcont : ContinuousOn
      (fun y ↦ initPotentialFun ρ₀ u₀ y p₀.1 p₀.2 - initPotential ρ₀ u₀ p₀.1 p₀.2) (Set.Icc a b) :=
    ((continuousOn_initPotentialFun_Ici hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd p₀.1 p₀.2).mono
      hsub_Ici).sub continuousOn_const
  rcases isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hcont with ⟨ym, hym_mem, hym⟩
  set δ := initPotentialFun ρ₀ u₀ ym p₀.1 p₀.2 - initPotential ρ₀ u₀ p₀.1 p₀.2
  have hδ : 0 < δ := hgap_pos ym hym_mem
  rcases exists_abs_u₀_le hu₀_bdd with ⟨Mu, hMu0, hMu⟩
  set R := |p₀.1| + 1
  set T := |p₀.2| + 1
  set Y := max b (R + T * Mu)
  have hY0 : 0 ≤ Y := (ha.trans hab).trans (le_max_left b (R + T * Mu))
  rcases exists_abs_ρ₀_le hρ₀_bdd hY0 with ⟨Mρ, hMρ0, hMρ⟩
  set L := (1 + Mu) * Mρ * Y + 1
  have hL : 0 < L := by positivity
  filter_upwards [Metric.ball_mem_nhds p₀ (by positivity : 0 < min 1 (δ / (3 * L)))] with
    p hp y hy hy_arg
  have hdist1 : dist p p₀ < 1 := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _)
  have hdistδ : dist p p₀ < δ / (3 * L) :=
    lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
  have hp_box : p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T := by
    have hx : |p.1 - p₀.1| < 1 :=
      lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hdist1)
    have ht : |p.2 - p₀.2| < 1 :=
      lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hdist1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_lt.mp hx, abs_lt.mp ht, le_abs_self p₀.1,
      neg_abs_le p₀.1, le_abs_self p₀.2, neg_abs_le p₀.2]
  have hp₀_box : p₀ ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T) T := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [le_abs_self p₀.1, neg_abs_le p₀.1, le_abs_self p₀.2, neg_abs_le p₀.2]
  have hyY : y ∈ Set.Icc 0 Y := ⟨ha.trans hy.1, hy.2.trans (le_max_left b (R + T * Mu))⟩
  have hF_diff := abs_initPotentialFun_sub_le_of_mem_Icc hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    hMu0 hMρ0 hMu hMρ hyY p p₀
  have hV_diff := abs_initPotential_sub_le_of_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    (by positivity) (by positivity) hMu0 hMρ0 hMu
    (fun η hη ↦ hMρ η ⟨hη.1, hη.2.trans (le_max_right b (R + T * Mu))⟩) hp_box hp₀_box
  have hL1 : (1 + Mu) * Mρ * Y * dist p p₀ < δ / 3 := by
    calc
      (1 + Mu) * Mρ * Y * dist p p₀ ≤ L * dist p p₀ :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < L * (δ / (3 * L)) := mul_lt_mul_of_pos_left hdistδ hL
      _ = δ / 3 := by field_simp
  have hL2 : (1 + Mu) * Mρ * (R + T * Mu) * dist p p₀ < δ / 3 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) dist_nonneg).trans_lt hL1
  have hmin_y : δ ≤ initPotentialFun ρ₀ u₀ y p₀.1 p₀.2 - initPotential ρ₀ u₀ p₀.1 p₀.2 :=
    isMinOn_iff.mp hym y hy
  linarith [hmin_y, (mem_initArgmin_iff.mp hy_arg).2,
    abs_lt.mp (lt_of_le_of_lt hF_diff hL1), abs_lt.mp (lt_of_le_of_lt hV_diff hL2)]

/-- Joint lower semicontinuity of `(x, t) ↦ yMin ρ₀ u₀ x t` on `ℝ × ℝ`. -/
theorem lowerSemicontinuous_yMin :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ yMin ρ₀ u₀ p.1 p.2) := by
  intro p₀ a ha
  by_cases ha0 : a < 0
  · exact Filter.Eventually.of_forall fun p ↦
      ha0.trans_le (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2)
  · push Not at ha0
    have hnot : ∀ y ∈ Set.Icc 0 a, y ∉ initArgmin ρ₀ u₀ p₀.1 p₀.2 := fun y hy hy_arg ↦
      (hy.2.trans_lt ha).not_ge
        (yMin_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy_arg)
    filter_upwards [eventually_not_mem_initArgmin_on_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      le_rfl ha0 hnot] with p hp
    by_contra hle; push Not at hle
    exact hp (yMin ρ₀ u₀ p.1 p.2)
      ⟨yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2, hle⟩
      (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2)

/-- Lower semicontinuity of `(x, t) ↦ yMin ρ₀ u₀ x t` on `[0, ∞) × [0, ∞)`. -/
theorem lowerSemicontinuousOn_yMin :
    LowerSemicontinuousOn (fun p : ℝ × ℝ ↦ yMin ρ₀ u₀ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
  (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).lowerSemicontinuousOn _

/-- Joint upper semicontinuity of `(x, t) ↦ yMax ρ₀ u₀ x t` on `ℝ × ℝ`. -/
theorem upperSemicontinuous_yMax :
    UpperSemicontinuous (fun p : ℝ × ℝ ↦ yMax ρ₀ u₀ p.1 p.2) := by
  intro p₀ b hb
  have hb0 : 0 ≤ b :=
    (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p₀.1 p₀.2).trans hb.le
  rcases exists_abs_u₀_le hu₀_bdd with ⟨Mu, hMu0, hMu⟩
  set R := |p₀.1| + 1
  set T := |p₀.2| + 1
  set Y := max b (R + T * Mu)
  have hnot : ∀ y ∈ Set.Icc b Y, y ∉ initArgmin ρ₀ u₀ p₀.1 p₀.2 := fun y hy hy_arg ↦
    (hb.trans_le hy.1).not_ge
      (le_yMax_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy_arg)
  filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one,
    eventually_not_mem_initArgmin_on_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hb0 (le_max_left b _) hnot] with p hp_ball hp_not
  by_contra hge; push Not at hge
  have hx : p.1 ≤ R := by
    have h1 := lt_of_le_of_lt (le_max_left _ _)
      (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp_ball)
    linarith [abs_lt.mp h1, le_abs_self p₀.1]
  have ht : |p.2| ≤ T := by
    have h1 := lt_of_le_of_lt (le_max_right _ _)
      (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp_ball)
    rw [abs_le]
    exact ⟨by linarith [abs_lt.mp h1, neg_abs_le p₀.2],
      by linarith [abs_lt.mp h1, le_abs_self p₀.2]⟩
  have hy_mem := yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2
  have hy_ub : yMax ρ₀ u₀ p.1 p.2 ≤ Y :=
    ((initArgmin_subset_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hMu p.1 p.2 hy_mem).2.trans
      (max_le (by positivity) (add_le_add hx (mul_le_mul_of_nonneg_right ht hMu0)))).trans
        (le_max_right b _)
  exact hp_not (yMax ρ₀ u₀ p.1 p.2) ⟨hge, hy_ub⟩ hy_mem

/-- Upper semicontinuity of `(x, t) ↦ yMax ρ₀ u₀ x t` on `[0, ∞) × [0, ∞)`. -/
theorem upperSemicontinuousOn_yMax :
    UpperSemicontinuousOn (fun p : ℝ × ℝ ↦ yMax ρ₀ u₀ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
  (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).upperSemicontinuousOn _

end NonCrossingAndSemicontinuity

/-! ### 4. Minimizer Uniqueness Along Characteristic Segments and Apex Counterexample -/

section CharacteristicSegment

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd

/-- Along the line segment joining `(y₀, 0)` and `(x, t)` for any minimizer `y₀ ∈ initArgmin x t`,
every point `(x', t') ≠ (x, t)` satisfies `initPotentialFun y₀ x' t' < initPotentialFun y x' t'`
for all `y ≥ 0` with `y ≠ y₀`. -/
theorem initPotentialFun_lt_along_segment {x t y₀ x' t' y : ℝ}
    (hy₀ : y₀ ∈ initArgmin ρ₀ u₀ x t)
    (hseg : (x', t') ∈ segment ℝ (y₀, (0 : ℝ)) (x, t))
    (hne_apex : (x', t') ≠ (x, t)) (hy : 0 ≤ y) (hy_ne : y ≠ y₀) :
    initPotentialFun ρ₀ u₀ y₀ x' t' < initPotentialFun ρ₀ u₀ y x' t' := by
  rw [mem_initArgmin_iff] at hy₀
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 ↦ hne_apex <| by
    have hb1 : b = 1 := by linarith
    simpa [← ha0, hb1] using hcomb.symm
  have hx' : x' = a * y₀ + b * x := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hcomb).1.symm
  have ht' : t' = b * t := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hcomb).2.symm
  have hdiff' := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    hy₀.1 hy x' t'
  have hdiff := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    hy₀.1 hy x t
  have hint_apex := intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    x t hy₀.1 hy
  have hint_shift : IntervalIntegrable (fun η ↦ (η - y₀) * ρ₀ η) volume y₀ y :=
    (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₀.1 hy).continuousOn_mul
      (continuousOn_id.sub continuousOn_const)
  have hlin_int : (∫ η in y₀..y, (t' * u₀ η + η - x') * ρ₀ η) =
      b * (∫ η in y₀..y, (t * u₀ η + η - x) * ρ₀ η) + a * (∫ η in y₀..y, (η - y₀) * ρ₀ η) := by
    have hfun : (fun η ↦ (t' * u₀ η + η - x') * ρ₀ η) =
        fun η ↦ b * ((t * u₀ η + η - x) * ρ₀ η) + a * ((η - y₀) * ρ₀ η) := by
      ext η; rw [hx', ht']
      calc
        (b * t * u₀ η + η - (a * y₀ + b * x)) * ρ₀ η
          = (b * t * u₀ η + (a + b) * η - (a * y₀ + b * x)) * ρ₀ η := by rw [hab, one_mul]
        _ = b * ((t * u₀ η + η - x) * ρ₀ η) + a * ((η - y₀) * ρ₀ η) := by ring
    rw [hfun, intervalIntegral.integral_add (hint_apex.const_mul b) (hint_shift.const_mul a),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [← hdiff', ← hdiff] at hlin_int
  have hapex_nonneg : 0 ≤ initPotentialFun ρ₀ u₀ y x t - initPotentialFun ρ₀ u₀ y₀ x t := by
    linarith [hy₀.2, initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy x t]
  have hshift_pos := intervalIntegral_sub_mul_ρ₀_pos_of_ne hρ₀_meas hρ₀_pos hρ₀_bdd hy₀.1 hy hy_ne
  linarith [add_pos_of_nonneg_of_pos (mul_nonneg hb hapex_nonneg) (mul_pos ha_pos hshift_pos)]

/-- At any non-apex point `(x', t')` on the segment joining `(y₀, 0)` and `(x, t)` for
`y₀ ∈ initArgmin x t`, `y₀` is the unique minimizer of `initPotentialFun · x' t'`. -/
theorem initArgmin_eq_singleton_along_segment {x t y₀ x' t' : ℝ}
    (hy₀ : y₀ ∈ initArgmin ρ₀ u₀ x t)
    (hseg : (x', t') ∈ segment ℝ (y₀, (0 : ℝ)) (x, t))
    (hne_apex : (x', t') ≠ (x, t)) :
    initArgmin ρ₀ u₀ x' t' = {y₀} := by
  have hy₀_nonneg : 0 ≤ y₀ := (mem_initArgmin_iff.mp hy₀).1
  have hval : initPotential ρ₀ u₀ x' t' = initPotentialFun ρ₀ u₀ y₀ x' t' := by
    refine IsLeast.csInf_eq ⟨⟨y₀, hy₀_nonneg, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    by_cases hne : y = y₀
    · subst hne; exact le_rfl
    · exact (initPotentialFun_lt_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hy₀ hseg hne_apex hy hne).le
  ext y
  simp only [mem_initArgmin_iff, Set.mem_singleton_iff, hval]
  refine ⟨fun ⟨hy, heq⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact (initPotentialFun_lt_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hy₀ hseg hne_apex hy hne).ne' heq
  · rintro rfl; exact ⟨hy₀_nonneg, rfl⟩

/-- At any non-apex point `(x', t')` on the segment joining `(y₀, 0)` and `(x, t)` for
`y₀ ∈ initArgmin x t`, `yMin x' t' = y₀`. -/
theorem yMin_eq_along_segment {x t y₀ x' t' : ℝ}
    (hy₀ : y₀ ∈ initArgmin ρ₀ u₀ x t)
    (hseg : (x', t') ∈ segment ℝ (y₀, (0 : ℝ)) (x, t))
    (hne_apex : (x', t') ≠ (x, t)) :
    yMin ρ₀ u₀ x' t' = y₀ := by
  rw [yMin_def, initArgmin_eq_singleton_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hy₀ hseg hne_apex, csInf_singleton]

/-- At any non-apex point `(x', t')` on the segment joining `(y₀, 0)` and `(x, t)` for
`y₀ ∈ initArgmin x t`, `yMax x' t' = y₀`. -/
theorem yMax_eq_along_segment {x t y₀ x' t' : ℝ}
    (hy₀ : y₀ ∈ initArgmin ρ₀ u₀ x t)
    (hseg : (x', t') ∈ segment ℝ (y₀, (0 : ℝ)) (x, t))
    (hne_apex : (x', t') ≠ (x, t)) :
    yMax ρ₀ u₀ x' t' = y₀ := by
  rw [yMax_def, initArgmin_eq_singleton_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hy₀ hseg hne_apex, csSup_singleton]

end CharacteristicSegment

section CounterexampleAndWitnesses

private lemma integral_sub_const_eq (a b c : ℝ) :
    ∫ η in a..b, (η - c) = ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
  have hderiv : ∀ η ∈ Set.uIcc a b, HasDerivAt (fun z ↦ (z - c) * (z - c) / 2) (η - c) η := by
    intro η _
    have hsub := (hasDerivAt_id' η).sub_const c
    convert (hsub.mul hsub).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).intervalIntegrable a b)]
  ring

private lemma shockU₀_initPotentialFun_eq (y : ℝ) (hy : 0 ≤ y) :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun η ↦ if η < 2 then 2 else -2
    initPotentialFun ρ₀ u₀ y 2 (1 / 2) =
      if y ≤ 2 then ((y - 1) ^ 2 - 1) / 2 else ((y - 3) ^ 2 - 1) / 2 := by
  intro ρ₀ u₀
  have hρ_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) := fun _ _ ↦
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ₀, Metric.mem_closedBall, Real.dist_eq]⟩
  have hu_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr ⟨2, by
      rintro _ ⟨_, _, rfl⟩
      simp only [u₀, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      split_ifs <;> norm_num⟩
  have hle2 : ∀ z ∈ Set.Icc (0 : ℝ) 2,
      initPotentialFun ρ₀ u₀ z 2 (1 / 2) = ((z - 1) ^ 2 - 1) / 2 := by
    intro z hz
    rw [initPotentialFun_apply, intervalIntegral.integral_of_le hz.1]
    have hae : (fun η ↦ ((1 / 2 : ℝ) * u₀ η + η - 2) * ρ₀ η) =ᵐ[volume.restrict (Set.Ioc 0 z)]
        fun η ↦ η - 1 := by
      refine ae_restrict_of_ae_eq_of_ae_restrict
        (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := z)) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun η hη ↦ ?_
      dsimp only [u₀, ρ₀]
      split_ifs with hlt2
      · ring
      · exact absurd (lt_of_lt_of_le hη.2 hz.2) hlt2
    rw [MeasureTheory.integral_congr_ae hae, ← intervalIntegral.integral_of_le hz.1,
      integral_sub_const_eq]; ring
  split_ifs with hy2
  · exact hle2 y ⟨hy, hy2⟩
  · push Not at hy2
    have hdiff := initPotentialFun_sub_eq_intervalIntegral measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const) hρ_bdd hu_bdd
      (by norm_num : (0 : ℝ) ≤ 2) hy 2 (1 / 2)
    have h2 : initPotentialFun ρ₀ u₀ 2 2 (1 / 2) = 0 := by
      rw [hle2 2 ⟨by norm_num, le_rfl⟩]; norm_num
    have hcongr : Set.EqOn (fun η ↦ ((1 / 2 : ℝ) * u₀ η + η - 2) * ρ₀ η) (fun η ↦ η - 3)
        (Set.uIcc 2 y) := fun η hη ↦ by
      rw [Set.uIcc_of_le hy2.le] at hη
      dsimp only [u₀, ρ₀]
      split_ifs with hlt2
      · linarith [hη.1]
      · ring
    rw [intervalIntegral.integral_congr hcongr, integral_sub_const_eq] at hdiff
    linarith

private lemma shockU₀_initArgmin_eq :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun η ↦ if η < 2 then 2 else -2
    initPotential ρ₀ u₀ 2 (1 / 2) = -1 / 2 ∧ initArgmin ρ₀ u₀ 2 (1 / 2) = {1, 3} := by
  intro ρ₀ u₀
  have hf1 : initPotentialFun ρ₀ u₀ 1 2 (1 / 2) = -1 / 2 := by
    rw [shockU₀_initPotentialFun_eq 1 (by norm_num)]; norm_num
  have hf3 : initPotentialFun ρ₀ u₀ 3 2 (1 / 2) = -1 / 2 := by
    rw [shockU₀_initPotentialFun_eq 3 (by norm_num)]; norm_num
  have hval : initPotential ρ₀ u₀ 2 (1 / 2) = -1 / 2 := by
    refine IsLeast.csInf_eq ⟨⟨1, by norm_num, hf1⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [shockU₀_initPotentialFun_eq y hy]
    split_ifs <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y - 3)]
  refine ⟨hval, ?_⟩
  ext y
  simp only [mem_initArgmin_iff, hval, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, heq⟩
    rw [shockU₀_initPotentialFun_eq y hy] at heq
    split_ifs at heq
    · left; nlinarith [sq_nonneg (y - 1)]
    · right; nlinarith [sq_nonneg (y - 3)]
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, hf1⟩
    · exact ⟨by norm_num, hf3⟩

/-- Concrete counterexample showing that strict minimizer uniqueness along the segment from
`(y₀, 0)` to `(x, t)` fails at the apex `(x', t') = (x, t)` when `(x, t)` is a shock:
for `ρ₀ = 1` and `u₀ η = if η < 2 then 2 else -2` at `(x, t) = (2, 1 / 2)`, all five data
hypotheses hold, `1 ∈ initArgmin ρ₀ u₀ 2 (1 / 2)`, `(2, 1 / 2)` lies on the segment from `(1, 0)`
to `(2, 1 / 2)`, and `3 ≥ 0` with `3 ≠ 1`, yet `initPotentialFun ρ₀ u₀ 1 2 (1 / 2)` and
`initPotentialFun ρ₀ u₀ 3 2 (1 / 2)` both equal `-1 / 2`. -/
theorem erratum_l1_apex_counterexample :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun η ↦ if η < 2 then 2 else -2
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      (1 : ℝ) ∈ initArgmin ρ₀ u₀ 2 (1 / 2) ∧
      ((2 : ℝ), (1 / 2 : ℝ)) ∈ segment ℝ ((1 : ℝ), (0 : ℝ)) ((2 : ℝ), (1 / 2 : ℝ)) ∧
      (0 : ℝ) ≤ 3 ∧ (3 : ℝ) ≠ 1 ∧
      initPotentialFun ρ₀ u₀ 1 2 (1 / 2) = -1 / 2 ∧
      initPotentialFun ρ₀ u₀ 3 2 (1 / 2) = -1 / 2 ∧
      ¬ (initPotentialFun ρ₀ u₀ 1 2 (1 / 2) < initPotentialFun ρ₀ u₀ 3 2 (1 / 2)) := by
  intro ρ₀ u₀
  have harg := shockU₀_initArgmin_eq
  have hf1 : initPotentialFun ρ₀ u₀ 1 2 (1 / 2) = -1 / 2 := by
    rw [shockU₀_initPotentialFun_eq 1 (by norm_num)]; norm_num
  have hf3 : initPotentialFun ρ₀ u₀ 3 2 (1 / 2) = -1 / 2 := by
    rw [shockU₀_initPotentialFun_eq 3 (by norm_num)]; norm_num
  refine ⟨measurable_const, Measurable.ite measurableSet_Iio measurable_const measurable_const,
    fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ₀, Metric.mem_closedBall, Real.dist_eq]⟩,
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr ⟨2, by
      rintro _ ⟨_, _, rfl⟩
      simp only [u₀, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      split_ifs <;> norm_num⟩,
    by rw [harg.2]; simp, right_mem_segment ℝ _ _,
    by norm_num, by norm_num, hf1, hf3, by rw [hf1, hf3]; exact lt_irrefl _⟩

end CounterexampleAndWitnesses

/-! ### 5. Lipschitz Continuity of `initPotential`, One-Sided Limits, and Asymptotics -/

section RegularityAndLimits

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd

/-- For fixed `t`, `x ↦ initPotential ρ₀ u₀ x t` is monotonically decreasing (`Antitone`). -/
theorem antitone_initPotential_space (t : ℝ) :
    Antitone (fun x ↦ initPotential ρ₀ u₀ x t) := by
  intro x₁ x₂ hx
  set y₁ := yMin ρ₀ u₀ x₁ t
  have hy₁ : 0 ≤ y₁ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
  have hle := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₁ x₂ t
  have heq := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
  have hdiff := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ x₂ x₁ t
  have hnonpos : (x₁ - x₂) * (∫ η in (0 : ℝ)..y₁, ρ₀ η) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
      (intervalIntegral.integral_nonneg hy₁ fun η hη ↦ (hρ₀_pos η hη.1).le)
  linarith

/-- Explicit `LipschitzOnWith` bound for `initPotential` on `[-R, R] × [-T, T]`. -/
theorem lipschitzOnWith_initPotential_Icc_neg_of_bounds {R T Mu Mρ : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hMu0 : 0 ≤ Mu) (hMρ0 : 0 ≤ Mρ)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ Mu)
    (hρ₀_bound : ∀ η ∈ Set.Icc 0 (R + T * Mu), |ρ₀ η| ≤ Mρ) :
    LipschitzOnWith (Real.toNNReal ((1 + Mu) * Mρ * (R + T * Mu)))
      (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2)
      (Set.Icc (-R) R ×ˢ Set.Icc (-T) T) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p₁ hp₁ p₂ hp₂
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact abs_initPotential_sub_le_of_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hR hT hMu0 hMρ0 hu₀_bound hρ₀_bound hp₁ hp₂

/-- Explicit `LipschitzOnWith` bound for `initPotential` on `[0, X] × [0, T]`. -/
theorem lipschitzOnWith_initPotential_Icc_of_bounds {X T Mu Mρ : ℝ}
    (hX : 0 ≤ X) (hT : 0 ≤ T) (hMu0 : 0 ≤ Mu) (hMρ0 : 0 ≤ Mρ)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ Mu)
    (hρ₀_bound : ∀ η ∈ Set.Icc 0 (X + T * Mu), |ρ₀ η| ≤ Mρ) :
    LipschitzOnWith (Real.toNNReal ((1 + Mu) * Mρ * (X + T * Mu)))
      (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2)
      (Set.Icc 0 X ×ˢ Set.Icc 0 T) :=
  (lipschitzOnWith_initPotential_Icc_neg_of_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hX hT hMu0 hMρ0 hu₀_bound hρ₀_bound).mono
      (Set.prod_mono (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
        (fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩))

/-- `initPotential` is Lipschitz on every bounded rectangle `[-R, R] × [-T, T]`. -/
theorem exists_lipschitzOnWith_initPotential_Icc_neg (R T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2)
      (Set.Icc (-R) R ×ˢ Set.Icc (-T) T) := by
  set R' := max R 0
  set T' := max T 0
  rcases exists_abs_u₀_le hu₀_bdd with ⟨Mu, hMu0, hMu⟩
  rcases exists_abs_ρ₀_le hρ₀_bdd (by positivity : 0 ≤ R' + T' * Mu) with ⟨Mρ, hMρ0, hMρ⟩
  refine ⟨Real.toNNReal ((1 + Mu) * Mρ * (R' + T' * Mu)),
    (lipschitzOnWith_initPotential_Icc_neg_of_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd (le_max_right R 0) (le_max_right T 0) hMu0 hMρ0 hMu hMρ).mono ?_⟩
  exact Set.prod_mono
    (fun _ hx ↦ ⟨by linarith [hx.1, le_max_left R 0], hx.2.trans (le_max_left R 0)⟩)
    (fun _ ht ↦ ⟨by linarith [ht.1, le_max_left T 0], ht.2.trans (le_max_left T 0)⟩)

/-- `initPotential` is Lipschitz on every rectangle `[0, X] × [0, T]`. -/
theorem exists_lipschitzOnWith_initPotential_Icc (X T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2)
      (Set.Icc 0 X ×ˢ Set.Icc 0 T) := by
  rcases exists_lipschitzOnWith_initPotential_Icc_neg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    (max X 0) (max T 0) with ⟨K, hK⟩
  refine ⟨K, hK.mono (Set.prod_mono
    (fun _ hx ↦ ⟨by linarith [hx.1, le_max_right X 0], hx.2.trans (le_max_left X 0)⟩)
    (fun _ ht ↦ ⟨by linarith [ht.1, le_max_right T 0], ht.2.trans (le_max_left T 0)⟩))⟩

/-- `(x, t) ↦ initPotential ρ₀ u₀ x t` is locally Lipschitz on `ℝ × ℝ`. -/
theorem locallyLipschitz_initPotential :
    LocallyLipschitz (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2) := by
  intro p₀
  set R := |p₀.1| + 1
  set T := |p₀.2| + 1
  rcases exists_lipschitzOnWith_initPotential_Icc_neg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    R T with ⟨K, hK⟩
  exact ⟨K, Set.Icc (-R) R ×ˢ Set.Icc (-T) T, prod_mem_nhds
    (Icc_mem_nhds (by linarith [neg_abs_le p₀.1]) (by linarith [le_abs_self p₀.1]))
    (Icc_mem_nhds (by linarith [neg_abs_le p₀.2]) (by linarith [le_abs_self p₀.2])), hK⟩

/-- `(x, t) ↦ initPotential ρ₀ u₀ x t` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_initPotential :
    Continuous (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2) :=
  (locallyLipschitz_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).continuous

/-- Left spatial limit of `yMin`: as `x' → x⁻`, `yMin x' t → yMin x t`. -/
theorem tendsto_yMin_nhdsLT (x t : ℝ) :
    Tendsto (fun x' ↦ yMin ρ₀ u₀ x' t) (𝓝[<] x) (𝓝 (yMin ρ₀ u₀ x t)) := by
  rw [tendsto_order]
  have hlsc := (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
    (continuous_id.prodMk (continuous_const (y := t)))
  refine ⟨fun a ha ↦ nhdsWithin_le_nhds (hlsc x a ha), fun b hb ↦ ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x' hx'
  exact ((yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t).trans
    (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx' t)).trans_lt hb

/-- Left spatial limit of `yMax`: as `x' → x⁻`, `yMax x' t → yMin x t`. -/
theorem tendsto_yMax_nhdsLT (x t : ℝ) :
    Tendsto (fun x' ↦ yMax ρ₀ u₀ x' t) (𝓝[<] x) (𝓝 (yMin ρ₀ u₀ x t)) := by
  rw [tendsto_order]
  have hlsc := (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
    (continuous_id.prodMk (continuous_const (y := t)))
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (hlsc x a ha)] with x' hx'
    exact hx'.trans_le (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t)
  · filter_upwards [self_mem_nhdsWithin] with x' hx'
    exact (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx' t).trans_lt hb

/-- `x' ↦ yMin ρ₀ u₀ x' t` is left-continuous at every `x`. -/
theorem continuousWithinAt_yMin_Iic (x t : ℝ) :
    ContinuousWithinAt (fun x' ↦ yMin ρ₀ u₀ x' t) (Set.Iic x) x :=
  continuousWithinAt_Iio_iff_Iic.mp
    (tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)

/-- Right spatial limit of `yMin`: as `x' → x⁺`, `yMin x' t → yMax x t`. -/
theorem tendsto_yMin_nhdsGT (x t : ℝ) :
    Tendsto (fun x' ↦ yMin ρ₀ u₀ x' t) (𝓝[>] x) (𝓝 (yMax ρ₀ u₀ x t)) := by
  rw [tendsto_order]
  have husc := (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
    (continuous_id.prodMk (continuous_const (y := t)))
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x' hx'
    exact ha.trans_le (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx' t)
  · filter_upwards [nhdsWithin_le_nhds (husc x b hb)] with x' hx'
    exact (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t).trans_lt hx'

/-- Right spatial limit of `yMax`: as `x' → x⁺`, `yMax x' t → yMax x t`. -/
theorem tendsto_yMax_nhdsGT (x t : ℝ) :
    Tendsto (fun x' ↦ yMax ρ₀ u₀ x' t) (𝓝[>] x) (𝓝 (yMax ρ₀ u₀ x t)) := by
  rw [tendsto_order]
  have husc := (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
    (continuous_id.prodMk (continuous_const (y := t)))
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ nhdsWithin_le_nhds (husc x b hb)⟩
  filter_upwards [self_mem_nhdsWithin] with x' hx'
  exact ha.trans_le ((yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx' t).trans
    (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t))

/-- `x' ↦ yMax ρ₀ u₀ x' t` is right-continuous at every `x`. -/
theorem continuousWithinAt_yMax_Ici (x t : ℝ) :
    ContinuousWithinAt (fun x' ↦ yMax ρ₀ u₀ x' t) (Set.Ici x) x :=
  continuousWithinAt_Ioi_iff_Ici.mp
    (tendsto_yMax_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)

/-- At fixed `t`, the set of shock locations `{x | yMin x t < yMax x t}` is countable. -/
theorem countable_yMin_lt_yMax (t : ℝ) :
    Set.Countable {x : ℝ | yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t} := by
  classical
  rw [← Set.countable_coe_iff]
  let f : {x : ℝ | yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t} → ℚ :=
    fun z ↦ (exists_rat_btwn (show yMin ρ₀ u₀ z.1 t < yMax ρ₀ u₀ z.1 t from z.2)).choose
  have hf : ∀ z, yMin ρ₀ u₀ z.1 t < (f z : ℝ) ∧ (f z : ℝ) < yMax ρ₀ u₀ z.1 t :=
    fun z ↦ (exists_rat_btwn (show yMin ρ₀ u₀ z.1 t < yMax ρ₀ u₀ z.1 t from z.2)).choose_spec
  refine Function.Injective.countable (f := f) fun z₁ z₂ heq ↦ ?_
  ext
  by_contra hne
  have hq : (f z₁ : ℝ) = (f z₂ : ℝ) := by exact_mod_cast heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(hf z₁).2, (hf z₂).1,
      yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hlt t]
  · linarith [(hf z₂).2, (hf z₁).1,
      yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hgt t]

private lemma tendsto_nhds_zero_time_aux {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (yMin ρ₀ u₀ x) (𝓝 0) (𝓝 x) ∧ Tendsto (yMax ρ₀ u₀ x) (𝓝 0) (𝓝 x) := by
  have hcont_mk : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
  have hymin0 : yMin ρ₀ u₀ x 0 = x := yMin_zero_time hρ₀_meas hρ₀_pos hρ₀_bdd hx
  have hymax0 : yMax ρ₀ u₀ x 0 = x := yMax_zero_time hρ₀_meas hρ₀_pos hρ₀_bdd hx
  have hlsc : ∀ a < x, ∀ᶠ t in 𝓝 (0 : ℝ), a < yMin ρ₀ u₀ x t := fun a ha ↦
    hcont_mk.continuousAt.preimage_mem_nhds
      (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x, 0) a (by linarith))
  have husc : ∀ b > x, ∀ᶠ t in 𝓝 (0 : ℝ), yMax ρ₀ u₀ x t < b := fun b hb ↦
    hcont_mk.continuousAt.preimage_mem_nhds
      (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x, 0) b (by linarith))
  refine ⟨tendsto_order.mpr ⟨hlsc, fun b hb ↦ ?_⟩, tendsto_order.mpr ⟨fun a ha ↦ ?_, husc⟩⟩
  · filter_upwards [husc b hb] with t ht
    exact (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).trans_lt ht
  · filter_upwards [hlsc a ha] with t ht
    exact ht.trans_le (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)

/-- Small-time limit of `yMin`: for `x ≥ 0`, `yMin ρ₀ u₀ x t → x` as `t → 0⁺`. -/
theorem tendsto_yMin_nhdsGT_zero_time {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (yMin ρ₀ u₀ x) (𝓝[>] 0) (𝓝 x) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_nhds_zero_time_aux hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx).1

/-- Small-time limit of `yMax`: for `x ≥ 0`, `yMax ρ₀ u₀ x t → x` as `t → 0⁺`. -/
theorem tendsto_yMax_nhdsGT_zero_time {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (yMax ρ₀ u₀ x) (𝓝[>] 0) (𝓝 x) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_nhds_zero_time_aux hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx).2

/-- Spatial coercivity of `yMin`: at fixed `t`, `yMin ρ₀ u₀ x t → +∞` as `x → +∞`. -/
theorem tendsto_yMin_atTop (t : ℝ) :
    Tendsto (fun x ↦ yMin ρ₀ u₀ x t) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB₁ : 0 ≤ B₀ + 1 := by linarith
  have hδ : 0 < ∫ η in B₀..(B₀ + 1), ρ₀ η :=
    intervalIntegral_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd hB₀ (by linarith)
  rcases exists_abs_u₀_le hu₀_bdd with ⟨Mu, hMu0, hMu⟩
  rcases exists_abs_ρ₀_le hρ₀_bdd hB₁ with ⟨Mρ, hMρ0, hMρ⟩
  set C := (|t| * Mu + (B₀ + 1)) * Mρ
  have hC0 : 0 ≤ C := by positivity
  set X := max 0 (C * (B₀ + 1) / ∫ η in B₀..(B₀ + 1), ρ₀ η) + 1
  refine ⟨X, fun x hx ↦ (le_max_left B 0).trans ?_⟩
  have hx_lt : max 0 (C * (B₀ + 1) / ∫ η in B₀..(B₀ + 1), ρ₀ η) < x :=
    (lt_add_one _).trans_le hx
  have hx_pos : 0 < x := lt_of_le_of_lt (le_max_left 0 _) hx_lt
  have hx_gt : C * (B₀ + 1) < x * ∫ η in B₀..(B₀ + 1), ρ₀ η :=
    (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right 0 _) hx_lt)
  clear_value X; clear hx hx_lt X
  by_contra hlt; push Not at hlt
  set y := yMin ρ₀ u₀ x t
  have hy0 : 0 ≤ y := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hmin : initPotentialFun ρ₀ u₀ y x t ≤ initPotentialFun ρ₀ u₀ (B₀ + 1) x t :=
    (initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).trans_le
      (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hB₁ x t)
  have hdiff := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    hy0 hB₁ x t
  have hint_tu : IntervalIntegrable (fun η ↦ (t * u₀ η + η) * ρ₀ η) volume y (B₀ + 1) := by
    convert ((intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 hB₁).const_mul
      t).add (intervalIntegrable_id_mul_ρ₀ hρ₀_meas hρ₀_bdd hy0 hB₁) using 1
    ext η; simp only [Pi.mul_apply]; ring
  have hsplit : (∫ η in y..(B₀ + 1), (t * u₀ η + η - x) * ρ₀ η) =
      (∫ η in y..(B₀ + 1), (t * u₀ η + η) * ρ₀ η) - x * (∫ η in y..(B₀ + 1), ρ₀ η) := by
    have heq : (fun η ↦ (t * u₀ η + η - x) * ρ₀ η) =
        fun η ↦ (t * u₀ η + η) * ρ₀ η - x * ρ₀ η := by ext η; ring
    rw [heq, intervalIntegral.integral_sub hint_tu
      ((intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy0 hB₁).const_mul x),
      intervalIntegral.integral_const_mul]
  have hρ_ge : (∫ η in B₀..(B₀ + 1), ρ₀ η) ≤ ∫ η in y..(B₀ + 1), ρ₀ η := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy0 hB₀)
      (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hB₀ hB₁)
    have hnonneg : 0 ≤ ∫ η in y..B₀, ρ₀ η :=
      intervalIntegral.integral_nonneg hlt.le fun η hη ↦ (hρ₀_pos η (hy0.trans hη.1)).le
    linarith
  have htu_le : (∫ η in y..(B₀ + 1), (t * u₀ η + η) * ρ₀ η) ≤ C * (B₀ + 1) := by
    have hnorm : ‖∫ η in y..(B₀ + 1), (t * u₀ η + η) * ρ₀ η‖ ≤ C * |B₀ + 1 - y| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ by
        have hIcc := mem_Icc_max_of_mem_uIoc hy0 hB₁ hη
        have hηB₁ : η ∈ Set.Icc 0 (B₀ + 1) :=
          ⟨hIcc.1, hIcc.2.trans (max_le (hlt.le.trans (by linarith)) le_rfl)⟩
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |t * u₀ η + η| ≤ |t| * Mu + (B₀ + 1) :=
          (abs_add_le _ _).trans <| by
            rw [abs_mul, abs_of_nonneg hηB₁.1]
            exact add_le_add (mul_le_mul_of_nonneg_left (hMu η hηB₁.1) (abs_nonneg t)) hηB₁.2
        exact mul_le_mul h1 (hMρ η hηB₁) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs] at hnorm
    have habs : |B₀ + 1 - y| ≤ B₀ + 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact (le_abs_self _).trans (hnorm.trans (mul_le_mul_of_nonneg_left habs hC0))
  linarith [mul_le_mul_of_nonneg_left hρ_ge hx_pos.le]

end RegularityAndLimits

/-! ### Non-Vacuity Witnesses (`yMin = yMax` vs `yMin < yMax`) -/

section Witnesses

/-- Active witness exhibiting admissible initial data `(ρ₀, u₀)` and an interior point
`(x, t)` (`x > 0`, `t > 0`) with a single minimizer (`yMin = yMax`). -/
theorem exists_admissible_yMin_eq_yMax :
    ∃ (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ),
      0 < x ∧ 0 < t ∧ Measurable ρ₀ ∧ Measurable u₀ ∧
      (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      yMin ρ₀ u₀ x t = yMax ρ₀ u₀ x t := by
  have hρ_bdd : ∀ R ≥ 0, Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 R) :=
    fun _ _ ↦ Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, 1, 1, zero_lt_one, zero_lt_one, measurable_const,
    measurable_const, fun _ _ ↦ zero_lt_one, hρ_bdd,
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨0, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩, ?_⟩
  have hsame : ∀ y, initPotentialFun (fun _ ↦ 1) (fun _ ↦ 0) y 1 1 =
      initPotentialFun (fun _ ↦ 1) (fun _ ↦ 0) y 1 0 := fun y ↦ by simp [initPotentialFun_apply]
  have hpot : initPotential (fun _ ↦ 1) (fun _ ↦ 0) 1 1 =
      initPotential (fun _ ↦ 1) (fun _ ↦ 0) 1 0 := by simp only [initPotential_def, hsame]
  have harg : initArgmin (fun _ ↦ 1) (fun _ ↦ 0) 1 1 = {(1 : ℝ)} := by
    rw [← initArgmin_zero_time (u₀ := fun _ ↦ 0) measurable_const (fun _ _ ↦ zero_lt_one) hρ_bdd
      zero_le_one]
    ext y; simp only [mem_initArgmin_iff, hsame, hpot]
  rw [yMin_def, yMax_def, harg, csInf_singleton, csSup_singleton]

/-- Active shock witness exhibiting admissible initial data `(ρ₀, u₀)` and an interior point
`(x, t)` (`x > 0`, `t > 0`) where `yMin < yMax` (`yMin = 1 < 3 = yMax`). -/
theorem exists_admissible_yMin_lt_yMax :
    ∃ (ρ₀ u₀ : ℝ → ℝ) (x t : ℝ),
      0 < x ∧ 0 < t ∧ Measurable ρ₀ ∧ Measurable u₀ ∧
      (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t := by
  let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  let u₀ : ℝ → ℝ := fun η ↦ if η < 2 then 2 else -2
  have hce := erratum_l1_apex_counterexample
  have harg := shockU₀_initArgmin_eq.2
  refine ⟨ρ₀, u₀, 2, 1 / 2, by norm_num, by norm_num,
    hce.1, hce.2.1, hce.2.2.1, hce.2.2.2.1, hce.2.2.2.2.1, ?_⟩
  have hymin : yMin ρ₀ u₀ 2 (1 / 2) = 1 := by
    rw [yMin_def, harg]
    exact IsLeast.csInf_eq ⟨by simp, by rintro z (rfl | rfl) <;> norm_num⟩
  have hymax : yMax ρ₀ u₀ 2 (1 / 2) = 3 := by
    rw [yMax_def, harg]
    exact IsGreatest.csSup_eq ⟨by simp, by rintro z (rfl | rfl) <;> norm_num⟩
  rw [hymin, hymax]; norm_num

end Witnesses

end Papers.arxiv_2104_10537
