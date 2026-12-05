module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Renegar, Song Zhou, "A Different
   Perspective On The Stochastic Convex Feasibility Problem", arXiv:2108.12029,
   https://arxiv.org/abs/2108.12029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_12029.Algorithm

import Mathlib.Analysis.Convex.Continuous

/-!
# Deterministic Subgradient and Polyak Step Properties

This module formalizes the deterministic geometric, analytic, and trajectory inequalities from
Section 2 of Renegar and Zhou ("A Different Perspective On The Stochastic Convex Feasibility
Problem", `arXiv:2108.12029`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_12029.polyakStep_norm_sub_sq_le`,
  `Papers.arxiv_2108_12029.extrapolatedPolyakStep_norm_sub_sq_le`,
  `Papers.arxiv_2108_12029.extrapolatedPolyakStep_norm_sub_sq_lt`: one-step squared-distance
  decrease for unit and extrapolated Polyak steps (`0 < δ < 2`).
* `Papers.arxiv_2108_12029.norm_le_of_mem_subdifferential_of_lipschitz`,
  `Papers.arxiv_2108_12029.norm_le_of_mem_subdifferential_of_lipschitz_of_nontrivial`,
  `Papers.arxiv_2108_12029.sub_le_mul_norm_of_convex_of_lipschitz`,
  `Papers.arxiv_2108_12029.continuous_of_convex_of_lipschitz`: subgradient norm bound, global
  one-sided Lipschitz bound from a closed ball, and global continuity under local Lipschitzness
  on an open neighborhood of a closed ball.
* `Papers.arxiv_2108_12029.nonneg_of_lipschitz_on_ball`,
  `Papers.arxiv_2108_12029.pos_of_lt_mul_infDist`,
  `Papers.arxiv_2108_12029.existsUnique_nearestPt_feasibleSet`,
  `Papers.arxiv_2108_12029.apply_le_mul_infDist`,
  `Papers.arxiv_2108_12029.sublevelSet_eq_univ_of_mul_infDist_le`,
  `Papers.arxiv_2108_12029.prob_sublevelSet_eq_one_of_mul_infDist_le`: unique nearest-point
  projections onto `feasibleSet f`, distance-to-feasibility upper bounds, and sublevel collapse.
* `Papers.arxiv_2108_12029.polyakFMStep_norm_sub_sq_le`,
  `Papers.arxiv_2108_12029.polyakFMStep_norm_sub_le`,
  `Papers.arxiv_2108_12029.polyakFMStep_norm_sub_lt`,
  `Papers.arxiv_2108_12029.generalPolyakFMIter_mem_closedBall`,
  `Papers.arxiv_2108_12029.polyakFMIter_mem_closedBall`,
  `Papers.arxiv_2108_12029.confidentPFMIter_mem_closedBall`,
  `Papers.arxiv_2108_12029.polyakFMStep_infDist_sq_le`,
  `Papers.arxiv_2108_12029.generalPolyakFMIter_infDist_sq_le`,
  `Papers.arxiv_2108_12029.generalPolyakFMIter_infDist_sq_lt`,
  `Papers.arxiv_2108_12029.generalPolyakFMIter_infDist_sq_succ_le`,
  `Papers.arxiv_2108_12029.card_filter_le_generalPolyakFMEps_le`,
  `Papers.arxiv_2108_12029.card_filter_lt_generalPolyakFMEps_le`,
  `Papers.arxiv_2108_12029.polyakFMIter_infDist_sq_le`,
  `Papers.arxiv_2108_12029.polyakFMIter_infDist_sq_lt`,
  `Papers.arxiv_2108_12029.confidentPFMIter_infDist_sq_le`,
  `Papers.arxiv_2108_12029.confidentPFMIter_infDist_sq_lt`,
  `Papers.arxiv_2108_12029.infDist_le_of_prob_sublevelSet_ge`,
  `Papers.arxiv_2108_12029.infDist_le_of_growth_of_prob_sublevelSet_ge`: Fejér monotonicity,
  closed-ball invariance, squared-distance decrease to `feasibleSet f`, deterministic iteration
  counting bounds, and Hölderian-growth distance bounds.
* `Papers.arxiv_2108_12029.minibatch_inv_prob_bounds`: two-sided inverse minibatch success
  probability bounds `1 / (L * Γ) ≤ 1 / p < 2 / (L * Γ)` for `1 ≤ L ≤ 1 / Γ`.

## Source correspondence

Read against `stochastic_convex_feasibility.tex`:

* Section 2 (``, ``, ``, ``, and
  Remarks): all deterministic Polyak step, local Lipschitz, nearest-point distance decrease,
  Hölderian-growth distance comparison, and minibatch probability lemmas.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_12029

/-! ### Polyak step and extrapolated Polyak step decrease -/

section PolyakStepDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma subgradient_ne_zero_of_pos_of_nonpos {h : E → ℝ} {x z g : E}
    (hx : 0 < h x) (hz : h z ≤ 0)
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x) :
    g ≠ 0 := by
  rintro rfl
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) h).1 hg z
  rw [innerₗ_apply_apply, inner_zero_right, add_zero] at hsub
  linarith

/-- One-step squared-distance decrease for a unit-relaxation Polyak subgradient step: if
`0 < h x`, `h z ≤ 0`, and `g` belongs to the subdifferential of `h` at `x`, then `g ≠ 0` and
`‖TauCeti.polyakStep 1 0 h g x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - (h x / ‖g‖) ^ 2`. -/
theorem polyakStep_norm_sub_sq_le (h : E → ℝ) {x z g : E} (hx : 0 < h x) (hz : h z ≤ 0)
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x) :
    g ≠ 0 ∧ ‖TauCeti.polyakStep 1 0 h g x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - (h x / ‖g‖) ^ 2 := by
  refine ⟨subgradient_ne_zero_of_pos_of_nonpos hx hz hg, ?_⟩
  have hstep := TauCeti.norm_polyakStep_sub_sq_le zero_le_one hg hz hx.le
  have halg : (1 : ℝ) * (2 - 1) * (h x - 0) ^ 2 / ‖g‖ ^ 2 = (h x / ‖g‖) ^ 2 := by ring
  linarith

/-- One-step squared-distance decrease for an extrapolated Polyak subgradient step with relaxation
parameter `0 ≤ δ`:
`‖TauCeti.polyakStep δ 0 h g x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - δ * (2 - δ) * (h x / ‖g‖) ^ 2`. -/
theorem extrapolatedPolyakStep_norm_sub_sq_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (h : E → ℝ) {x z g : E}
    (hx : 0 < h x) (hz : h z ≤ 0)
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x) :
    ‖TauCeti.polyakStep δ 0 h g x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - δ * (2 - δ) * (h x / ‖g‖) ^ 2 := by
  have hstep := TauCeti.norm_polyakStep_sub_sq_le hδ₀ hg hz hx.le
  have halg : δ * (2 - δ) * (h x - 0) ^ 2 / ‖g‖ ^ 2 = δ * (2 - δ) * (h x / ‖g‖) ^ 2 := by ring
  linarith

/-- Strict one-step squared-distance decrease for an extrapolated Polyak subgradient step with
relaxation parameter `0 < δ < 2` when `0 < h x` and `h z ≤ 0`. -/
theorem extrapolatedPolyakStep_norm_sub_sq_lt {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (h : E → ℝ) {x z g : E} (hx : 0 < h x) (hz : h z ≤ 0)
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x) :
    ‖TauCeti.polyakStep δ 0 h g x - z‖ ^ 2 < ‖x - z‖ ^ 2 := by
  have hg_ne := subgradient_ne_zero_of_pos_of_nonpos hx hz hg
  have hle := extrapolatedPolyakStep_norm_sub_sq_le hδ₀.le h hx hz hg
  have hdrop : 0 < δ * (2 - δ) * (h x / ‖g‖) ^ 2 :=
    mul_pos (mul_pos hδ₀ (sub_pos.2 hδ₂))
      (sq_pos_of_pos (div_pos hx (norm_pos_iff.2 hg_ne)))
  linarith

end PolyakStepDecrease

/-! ### Convexity and local Lipschitzness on an open neighborhood of a closed ball -/

section LocalLipschitzConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_le_of_mem_subdifferential_of_lipschitz_of_ne_zero
    {h : E → ℝ} {U : Set E} (hU_open : IsOpen U) {z₀ : E} {R M : ℝ}
    (hBU : Metric.closedBall z₀ R ⊆ U)
    (hM : ∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ R)
    {g : E} (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x)
    (hg_ne : g ≠ 0) :
    ‖g‖ ≤ M := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
  have hxU : x ∈ U := hBU hx
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hU_open x hxU
  set t : ℝ := r / (2 * ‖g‖)
  have ht_pos : 0 < t := div_pos hr_pos (mul_pos zero_lt_two hg_pos)
  set y : E := x + t • g
  have hy_sub : y - x = t • g := by simp [y]
  have hy_norm : ‖y - x‖ = t * ‖g‖ := by
    rw [hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, hy_norm]
    have hEq : r / (2 * ‖g‖) * ‖g‖ = r / 2 := by
      have hgne : ‖g‖ ≠ 0 := hg_pos.ne'
      field_simp
    rw [show t * ‖g‖ = r / 2 from hEq]
    exact half_lt_self hr_pos
  have hyU : y ∈ U := hrU hy_ball
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) h).1 hg y
  rw [innerₗ_apply_apply, hy_sub, real_inner_smul_left, real_inner_self_eq_norm_sq] at hsub
  have hdiff : t * ‖g‖ ^ 2 ≤ h y - h x := by linarith
  have hlip : h y - h x ≤ M * ‖y - x‖ := (le_abs_self (h y - h x)).trans (hM y hyU x hxU)
  rw [hy_norm] at hlip
  have hmul_le : ‖g‖ * (t * ‖g‖) ≤ M * (t * ‖g‖) := by
    calc ‖g‖ * (t * ‖g‖) = t * ‖g‖ ^ 2 := by ring
      _ ≤ M * (t * ‖g‖) := hdiff.trans hlip
  exact le_of_mul_le_mul_right hmul_le (mul_pos ht_pos hg_pos)

/-- If `h` is `M`-Lipschitz (`0 ≤ M`) on an open neighborhood `U` of `Metric.closedBall z₀ R`,
then every subgradient `g` of `h` at any `x ∈ Metric.closedBall z₀ R` satisfies `‖g‖ ≤ M`. -/
theorem norm_le_of_mem_subdifferential_of_lipschitz
    {h : E → ℝ} {U : Set E} (hU_open : IsOpen U) {z₀ : E} {R M : ℝ}
    (hBU : Metric.closedBall z₀ R ⊆ U) (hM₀ : 0 ≤ M)
    (hM : ∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ R)
    {g : E} (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x) :
    ‖g‖ ≤ M := by
  rcases eq_or_ne g 0 with rfl | hg_ne
  · simpa using hM₀
  · exact norm_le_of_mem_subdifferential_of_lipschitz_of_ne_zero
      hU_open hBU hM hx hg hg_ne

/-- In a nontrivial real inner product space, if `h` satisfies `|h x - h y| ≤ M * ‖x - y‖` on
an open neighborhood `U` of `Metric.closedBall z₀ R`, then `0 ≤ M` is automatic and every
subgradient `g` of `h` at `x ∈ Metric.closedBall z₀ R` satisfies `‖g‖ ≤ M`. -/
theorem norm_le_of_mem_subdifferential_of_lipschitz_of_nontrivial [Nontrivial E]
    {h : E → ℝ} {U : Set E} (hU_open : IsOpen U) {z₀ : E} {R M : ℝ}
    (hBU : Metric.closedBall z₀ R ⊆ U)
    (hM : ∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ R)
    {g : E} (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x) :
    ‖g‖ ≤ M := by
  have hxU : x ∈ U := hBU hx
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hU_open x hxU
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set y : E := x + (r / (2 * ‖v‖)) • v
  have hy_ne : y ≠ x := by
    intro hyx
    have hsmul : (r / (2 * ‖v‖)) • v = 0 := by simpa [y] using sub_eq_zero.2 hyx
    rcases smul_eq_zero.1 hsmul with hcoef | hv0
    · have hpos : 0 < r / (2 * ‖v‖) := div_pos hr_pos (mul_pos zero_lt_two hv_pos)
      linarith
    · exact hv hv0
  have hyU : y ∈ U := by
    refine hrU ?_
    rw [Metric.mem_ball, dist_eq_norm, show y - x = (r / (2 * ‖v‖)) • v by simp [y],
      norm_smul, Real.norm_of_nonneg (div_pos hr_pos (mul_pos zero_lt_two hv_pos)).le]
    have hEq : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by
      have hvne : ‖v‖ ≠ 0 := hv_pos.ne'
      field_simp
    rw [hEq]
    exact half_lt_self hr_pos
  have hM₀ : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (h x - h y)).trans (hM x hxU y hyU))
      (norm_pos_iff.2 (sub_ne_zero.2 hy_ne.symm))
  exact norm_le_of_mem_subdifferential_of_lipschitz hU_open hBU hM₀ hM hx hg

/-- Under convexity on `Set.univ` and `M`-Lipschitzness on an open neighborhood `U` of
`Metric.closedBall z₀ R`, the one-sided bound `h x - h z ≤ M * ‖x - z‖` holds for every
`x ∈ Metric.closedBall z₀ R` and every `z : E` (without requiring `z ∈ U`). -/
theorem sub_le_mul_norm_of_convex_of_lipschitz
    {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h) {U : Set E} (hU_open : IsOpen U)
    {z₀ : E} {R M : ℝ} (hBU : Metric.closedBall z₀ R ⊆ U)
    (hM : ∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ R) (z : E) :
    h x - h z ≤ M * ‖x - z‖ := by
  rcases eq_or_ne z x with rfl | hzx
  · simp
  · have hxU : x ∈ U := hBU hx
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hU_open x hxU
    have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
    set δ : ℝ := min 1 (r / (2 * ‖z - x‖))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hr_pos (mul_pos zero_lt_two hzx_pos))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.2 hδ_le_one
    set y : E := (1 - δ) • x + δ • z
    have hy_sub : y - x = δ • (z - x) := by
      simp only [y]
      module
    have hxy_sub : x - y = δ • (x - z) := by
      simp only [y]
      module
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hmul : δ * ‖z - x‖ ≤ r / (2 * ‖z - x‖) * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hzx_pos.le
      have hEq : r / (2 * ‖z - x‖) * ‖z - x‖ = r / 2 := by
        have hne : ‖z - x‖ ≠ 0 := hzx_pos.ne'
        field_simp
      exact (hmul.trans_eq hEq).trans_lt (half_lt_self hr_pos)
    have hyU : y ∈ U := hrU hy_ball
    have hconv := hh.2 (Set.mem_univ x) (Set.mem_univ z) h1δ_nonneg hδ_pos.le
      (sub_add_cancel 1 δ)
    simp only [smul_eq_mul] at hconv
    have hδ_diff : (h x - h z) * δ ≤ h x - h y := by linarith
    have hlip : h x - h y ≤ M * ‖x - y‖ := (le_abs_self (h x - h y)).trans (hM x hxU y hyU)
    rw [hxy_sub, norm_smul, Real.norm_of_nonneg hδ_pos.le] at hlip
    have hmul : (h x - h z) * δ ≤ (M * ‖x - z‖) * δ := by
      calc (h x - h z) * δ ≤ M * (δ * ‖x - z‖) := hδ_diff.trans hlip
        _ = (M * ‖x - z‖) * δ := by ring
    exact le_of_mul_le_mul_right hmul hδ_pos

/-- A convex function on `Set.univ` that is locally Lipschitz on an open neighborhood `U` of a
nonempty closed ball `Metric.closedBall z₀ R` (`0 ≤ R`) is continuous on all of `E`. -/
theorem continuous_of_convex_of_lipschitz
    {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h) {U : Set E} (hU_open : IsOpen U)
    {z₀ : E} {R M : ℝ} (hBU : Metric.closedBall z₀ R ⊆ U)
    (hM : ∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ M * ‖x - y‖) (hR : 0 ≤ R) :
    Continuous h := by
  have hz₀U : z₀ ∈ U := hBU (Metric.mem_closedBall_self hR)
  have hcontAt : ContinuousAt h z₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hU_open z₀ hz₀U
    set K : ℝ := max M 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hMK : M ≤ K := le_max_left M 1
    refine ⟨min r (ε / (2 * K)), lt_min hr_pos (div_pos hε (mul_pos zero_lt_two hK_pos)), ?_⟩
    intro x hx
    have hx_ball : x ∈ Metric.ball z₀ r := hx.trans_le (min_le_left _ _)
    have hxU : x ∈ U := hrU hx_ball
    rw [Real.dist_eq]
    have h1 : |h x - h z₀| ≤ M * ‖x - z₀‖ := hM x hxU z₀ hz₀U
    have h2 : M * ‖x - z₀‖ ≤ K * dist x z₀ := by
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right hMK dist_nonneg
    have h3 : K * dist x z₀ < K * (ε / (2 * K)) :=
      mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) hK_pos
    have h4 : K * (ε / (2 * K)) = ε / 2 := by
      have hKne : K ≠ 0 := hK_pos.ne'
      field_simp
    have h5 : K * dist x z₀ < ε / 2 := h3.trans_eq h4
    linarith [half_lt_self hε]
  have hiff : ContinuousOn h Set.univ ↔ ∃ x₀ ∈ Set.univ, ContinuousAt h x₀ :=
    (hh.continuousOn_tfae isOpen_univ Set.univ_nonempty).out 2 3
  exact continuousOn_univ.1 (hiff.2 ⟨z₀, Set.mem_univ z₀, hcontAt⟩)

end LocalLipschitzConvex

/-! ### Feasible set projections, distance bounds, and sublevel collapse -/

section ProblemSetup

/-- Any Lipschitz bound `|h x - h y| ≤ M * ‖x - y‖` on a set `U` containing two distinct points
forces `0 ≤ M`. -/
theorem nonneg_of_lipschitz_on_ball {E : Type*} [NormedAddCommGroup E]
    {h : E → ℝ} {U : Set E} {M : ℝ}
    (hM : ∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ M * ‖x - y‖)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ U) (hxy : x₀ ≠ y₀) :
    0 ≤ M := by
  have hpos : 0 < ‖x₀ - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  exact nonneg_of_mul_nonneg_left ((abs_nonneg (h x₀ - h y₀)).trans (hM x₀ hx₀ y₀ hy₀)) hpos

/-- Strict positivity `0 < M` deduced from `0 < ε < M * Metric.infDist x₀ S`. -/
theorem pos_of_lt_mul_infDist {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {x₀ : E} {M ε : ℝ} (hε : 0 < ε) (hlt : ε < M * Metric.infDist x₀ S) :
    0 < M :=
  pos_of_mul_pos_left (hε.trans hlt) Metric.infDist_nonneg

/-- In a Hilbert space, if every constraint `f ω` is convex and continuous and `feasibleSet f` is
nonempty, every point `x` admits a unique nearest point in `feasibleSet f`. -/
theorem existsUnique_nearestPt_feasibleSet
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Ω → E → ℝ} (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_cont : ∀ ω, Continuous (f ω)) (hne : (feasibleSet f).Nonempty) (x : E) :
    ∃! z, z ∈ VariationalAnalysis.nearestPts (feasibleSet f) x :=
  VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
    hne (isClosed_feasibleSet hf_cont) (convex_feasibleSet hf_conv) x

/-- For any `x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖` (where `z₀` is a nearest point in `feasibleSet f`
to `x₀`) and any `ω : Ω`, `f ω x ≤ M * Metric.infDist x (feasibleSet f)`. -/
theorem apply_le_mul_infDist
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Ω → E → ℝ} (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖) (ω : Ω) :
    f ω x ≤ M * Metric.infDist x (feasibleSet f) := by
  have hz₀_feas : z₀ ∈ feasibleSet f := VariationalAnalysis.nearestPts_subset _ _ hz₀
  obtain ⟨U, hU_open, hBU, hM⟩ := hLip ω
  rcases le_or_gt M 0 with hM_nonpos | hM_pos
  · have hxU : x ∈ U := hBU hx
    have hz₀U : z₀ ∈ U := hBU (Metric.mem_closedBall_self (norm_nonneg _))
    have hlip := hM x hxU z₀ hz₀U
    have hdist_nonpos : M * ‖x - z₀‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM_nonpos (norm_nonneg _)
    have hfx_le_fz₀ : f ω x ≤ f ω z₀ := by
      linarith [le_abs_self (f ω x - f ω z₀)]
    have hfx_nonpos : f ω x ≤ 0 := hfx_le_fz₀.trans ((mem_feasibleSet_iff f z₀).1 hz₀_feas ω)
    rcases eq_or_lt_of_le hM_nonpos with rfl | hM_neg
    · simpa using hfx_nonpos
    · have hnorm_nonpos : ‖x - z₀‖ ≤ 0 := by
        by_contra! hpos
        have hmul_neg : M * ‖x - z₀‖ < 0 := mul_neg_of_neg_of_pos hM_neg hpos
        linarith [abs_nonneg (f ω x - f ω z₀)]
      have hxz : x = z₀ := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm_nonpos (norm_nonneg _)))
      subst hxz
      rw [Metric.infDist_zero_of_mem hz₀_feas, mul_zero]
      exact hfx_nonpos
  · have hle_dist : ∀ z ∈ feasibleSet f, f ω x / M ≤ dist x z := by
      intro z hz
      have hfz : f ω z ≤ 0 := (mem_feasibleSet_iff f z).1 hz ω
      have hsub := sub_le_mul_norm_of_convex_of_lipschitz (hf_conv ω) hU_open hBU hM hx z
      rw [div_le_iff₀ hM_pos, mul_comm, dist_eq_norm]
      linarith
    have hle_inf : f ω x / M ≤ Metric.infDist x (feasibleSet f) :=
      (Metric.le_infDist ⟨z₀, hz₀_feas⟩).2 hle_dist
    rwa [div_le_iff₀ hM_pos, mul_comm] at hle_inf

/-- Whenever `x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖` satisfies
`M * Metric.infDist x (feasibleSet f) ≤ ε`, every constraint satisfies `f ω x ≤ ε`, so
`sublevelSet f x ε = Set.univ`. -/
theorem sublevelSet_eq_univ_of_mul_infDist_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Ω → E → ℝ} (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖)
    {ε : ℝ} (hε : M * Metric.infDist x (feasibleSet f) ≤ ε) :
    sublevelSet f x ε = Set.univ := by
  ext ω
  simp only [mem_sublevelSet_iff, Set.mem_univ, iff_true]
  exact (apply_le_mul_infDist hf_conv hz₀ hLip hx ω).trans hε

/-- Under a probability measure `P`, if `x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖` satisfies
`M * Metric.infDist x (feasibleSet f) ≤ ε`, then `P.real (sublevelSet f x ε) = 1`. -/
theorem prob_sublevelSet_eq_one_of_mul_infDist_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → E → ℝ} (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖)
    {ε : ℝ} (hε : M * Metric.infDist x (feasibleSet f) ≤ ε) :
    P.real (sublevelSet f x ε) = 1 := by
  rw [sublevelSet_eq_univ_of_mul_infDist_le hf_conv hz₀ hLip hx hε]
  simp [measureReal_def]

end ProblemSetup

/-! ### Monotonicity, ball invariance, and distance decrease -/

section TrajectoryDecrease

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `0 < batchMaxVal f hL w x`, the selected subgradient is nonzero and `polyakFMStep`
strictly decreases squared distance to every feasible point `z ∈ feasibleSet f`. -/
theorem polyakFMStep_norm_sub_sq_le
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {z : E} (hz : z ∈ feasibleSet f) {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω) (x : E)
    (hpos : 0 < batchMaxVal f hL w x) :
    g (w (batchMaxIdx f hL w x)) x ≠ 0 ∧
      ‖polyakFMStep f g hL w x - z‖ ^ 2 ≤
        ‖x - z‖ ^ 2 - (batchMaxVal f hL w x / ‖g (w (batchMaxIdx f hL w x)) x‖) ^ 2 := by
  have hval : batchMaxVal f hL w x = f (w (batchMaxIdx f hL w x)) x := batchMaxVal_def f hL w x
  have hfx : 0 < f (w (batchMaxIdx f hL w x)) x := hval ▸ hpos
  have hfz : f (w (batchMaxIdx f hL w x)) z ≤ 0 :=
    (mem_feasibleSet_iff f z).1 hz (w (batchMaxIdx f hL w x))
  obtain ⟨hg_ne, hsq⟩ :=
    polyakStep_norm_sub_sq_le (f (w (batchMaxIdx f hL w x))) hfx hfz
      (hg (w (batchMaxIdx f hL w x)) x)
  rw [polyakFMStep_of_pos f g hL w x hpos]
  refine ⟨hg_ne, ?_⟩
  rw [batchMaxVal_def]
  exact hsq

/-- Unconditional Fejér monotonicity of `polyakFMStep` relative to every `z ∈ feasibleSet f`:
`‖polyakFMStep f g hL w x - z‖ ≤ ‖x - z‖`. -/
theorem polyakFMStep_norm_sub_le
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {z : E} (hz : z ∈ feasibleSet f) {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω) (x : E) :
    ‖polyakFMStep f g hL w x - z‖ ≤ ‖x - z‖ := by
  rcases le_or_gt (batchMaxVal f hL w x) 0 with hnonpos | hpos
  · rw [polyakFMStep_of_nonpos f g hL w x hnonpos]
  · obtain ⟨_, hsq⟩ := polyakFMStep_norm_sub_sq_le hg hz hL w x hpos
    have hsq_le : ‖polyakFMStep f g hL w x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
      hsq.trans (sub_le_self _ (sq_nonneg _))
    by_contra! hlt
    nlinarith [norm_nonneg (polyakFMStep f g hL w x - z), norm_nonneg (x - z)]

/-- Whenever `polyakFMStep f g hL w x ≠ x`, the distance to every feasible point `z ∈ feasibleSet f`
strictly decreases: `‖polyakFMStep f g hL w x - z‖ < ‖x - z‖`. -/
theorem polyakFMStep_norm_sub_lt
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {z : E} (hz : z ∈ feasibleSet f) {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω) (x : E)
    (hne : polyakFMStep f g hL w x ≠ x) :
    ‖polyakFMStep f g hL w x - z‖ < ‖x - z‖ := by
  have hpos : 0 < batchMaxVal f hL w x := by
    by_contra! hnonpos
    exact hne (polyakFMStep_of_nonpos f g hL w x hnonpos)
  obtain ⟨hg_ne, hsq⟩ := polyakFMStep_norm_sub_sq_le hg hz hL w x hpos
  have hdrop_pos : 0 < (batchMaxVal f hL w x / ‖g (w (batchMaxIdx f hL w x)) x‖) ^ 2 :=
    sq_pos_of_pos (div_pos hpos (norm_pos_iff.2 hg_ne))
  have hsq_lt : ‖polyakFMStep f g hL w x - z‖ ^ 2 < ‖x - z‖ ^ 2 := by linarith
  by_contra! hle
  nlinarith [norm_nonneg (polyakFMStep f g hL w x - z), norm_nonneg (x - z)]

/-- Every iterate of `generalPolyakFMIter` remains inside `Metric.closedBall z₀ ‖x₀ - z₀‖` for
every feasible point `z₀ ∈ feasibleSet f`. -/
theorem generalPolyakFMIter_mem_closedBall
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (x₀ : E) (ωSeq : (m : ℕ) → Fin (L m) → Ω)
    {z₀ : E} (hz₀ : z₀ ∈ feasibleSet f) (m : ℕ) :
    generalPolyakFMIter f g L hL x₀ ωSeq m ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ := by
  induction m with
  | zero =>
    rw [generalPolyakFMIter_zero, Metric.mem_closedBall, dist_eq_norm]
  | succ m ih =>
    rw [generalPolyakFMIter_succ, Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at ih
    exact (polyakFMStep_norm_sub_le hg hz₀ (hL m) (ωSeq m) _).trans ih

/-- Every iterate of `polyakFMIter` remains inside `Metric.closedBall z₀ ‖x₀ - z₀‖` for
every feasible point `z₀ ∈ feasibleSet f`. -/
theorem polyakFMIter_mem_closedBall
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {L : ℕ} (hL : 1 ≤ L) (x₀ : E) (ωSeq : ℕ → Fin L → Ω)
    {z₀ : E} (hz₀ : z₀ ∈ feasibleSet f) (m : ℕ) :
    polyakFMIter f g hL x₀ ωSeq m ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ := by
  rw [polyakFMIter_def]
  exact generalPolyakFMIter_mem_closedBall hg (fun _ ↦ L) (fun _ ↦ hL) x₀ ωSeq hz₀ m

/-- Every iterate of `confidentPFMIter` remains inside `Metric.closedBall z₀ ‖x₀ - z₀‖` for
every feasible point `z₀ ∈ feasibleSet f`. -/
theorem confidentPFMIter_mem_closedBall
    {f : Ω → E → ℝ} {g : Ω → E → E} {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω)
    {z₀ : E} (hz₀ : z₀ ∈ feasibleSet f) (m : ℕ) :
    confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ := by
  rw [confidentPFMIter_def]
  exact generalPolyakFMIter_mem_closedBall hg (confidentBatchSize Γ α)
    (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) x₀ ωSeq hz₀ m

/-- Squared-distance decrease to `feasibleSet f` in a Hilbert space: for any
`x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖` with `0 ≤ batchMaxVal f hL w x`,
`Metric.infDist (polyakFMStep f g hL w x) (feasibleSet f) ^ 2 ≤
  Metric.infDist x (feasibleSet f) ^ 2 - (batchMaxVal f hL w x / M) ^ 2`. -/
theorem polyakFMStep_infDist_sq_le [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖)
    {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω)
    (hnonneg : 0 ≤ batchMaxVal f hL w x) :
    Metric.infDist (polyakFMStep f g hL w x) (feasibleSet f) ^ 2 ≤
      Metric.infDist x (feasibleSet f) ^ 2 - (batchMaxVal f hL w x / M) ^ 2 := by
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [polyakFMStep_of_nonpos f g hL w x hzero.symm.le, ← hzero, zero_div,
      zero_pow two_ne_zero, sub_zero]
  · have hz₀_feas : z₀ ∈ feasibleSet f := VariationalAnalysis.nearestPts_subset _ _ hz₀
    have hcont : ∀ ω, Continuous (f ω) := fun ω ↦ by
      obtain ⟨U, hU_open, hBU, hM⟩ := hLip ω
      exact continuous_of_convex_of_lipschitz (hf_conv ω) hU_open hBU hM (norm_nonneg _)
    obtain ⟨z, hz, _⟩ := existsUnique_nearestPt_feasibleSet hf_conv hcont ⟨z₀, hz₀_feas⟩ x
    have hz_feas : z ∈ feasibleSet f := VariationalAnalysis.nearestPts_subset _ _ hz
    have hdist_x : ‖x - z‖ = Metric.infDist x (feasibleSet f) := by
      rw [← dist_eq_norm]
      exact (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hz).2
    set ℓ := batchMaxIdx f hL w x
    obtain ⟨hg_ne, hsq⟩ := polyakFMStep_norm_sub_sq_le hg hz_feas hL w x hpos
    have hg_pos : 0 < ‖g (w ℓ) x‖ := norm_pos_iff.2 hg_ne
    obtain ⟨U, hU_open, hBU, hM⟩ := hLip (w ℓ)
    have hg_le : ‖g (w ℓ) x‖ ≤ M :=
      norm_le_of_mem_subdifferential_of_lipschitz hU_open hBU hM_pos.le hM hx (hg (w ℓ) x)
    have hdiv_le : batchMaxVal f hL w x / M ≤ batchMaxVal f hL w x / ‖g (w ℓ) x‖ :=
      div_le_div_of_nonneg_left hpos.le hg_pos hg_le
    have hdiv_sq : (batchMaxVal f hL w x / M) ^ 2 ≤ (batchMaxVal f hL w x / ‖g (w ℓ) x‖) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hpos.le hM_pos.le) hdiv_le 2
    have hinf_le : Metric.infDist (polyakFMStep f g hL w x) (feasibleSet f) ≤
        ‖polyakFMStep f g hL w x - z‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hz_feas
    have hinf_sq : Metric.infDist (polyakFMStep f g hL w x) (feasibleSet f) ^ 2 ≤
        ‖polyakFMStep f g hL w x - z‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
    rw [hdist_x] at hsq
    linarith

/-- One-step squared-distance decrease to `feasibleSet f` along `generalPolyakFMIter` whenever
`0 ≤ generalPolyakFMEps f g L hL x₀ ωSeq m`. -/
theorem generalPolyakFMIter_infDist_sq_le [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ)
    (hnonneg : 0 ≤ generalPolyakFMEps f g L hL x₀ ωSeq m) :
    Metric.infDist (generalPolyakFMIter f g L hL x₀ ωSeq (m + 1)) (feasibleSet f) ^ 2 ≤
      Metric.infDist (generalPolyakFMIter f g L hL x₀ ωSeq m) (feasibleSet f) ^ 2 -
        (generalPolyakFMEps f g L hL x₀ ωSeq m / M) ^ 2 := by
  have hz₀_feas : z₀ ∈ feasibleSet f := VariationalAnalysis.nearestPts_subset _ _ hz₀
  have hm_ball : generalPolyakFMIter f g L hL x₀ ωSeq m ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ :=
    generalPolyakFMIter_mem_closedBall hg L hL x₀ ωSeq hz₀_feas m
  rw [generalPolyakFMIter_succ, generalPolyakFMEps_def]
  exact polyakFMStep_infDist_sq_le hf_conv hg hz₀ hM_pos hLip hm_ball (hL m) (ωSeq m) hnonneg

/-- Strict one-step squared-distance decrease to `feasibleSet f` along `generalPolyakFMIter`
whenever `0 < ε < generalPolyakFMEps f g L hL x₀ ωSeq m`. -/
theorem generalPolyakFMIter_infDist_sq_lt [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hlt : ε < generalPolyakFMEps f g L hL x₀ ωSeq m) :
    Metric.infDist (generalPolyakFMIter f g L hL x₀ ωSeq (m + 1)) (feasibleSet f) ^ 2 <
      Metric.infDist (generalPolyakFMIter f g L hL x₀ ωSeq m) (feasibleSet f) ^ 2 -
        (ε / M) ^ 2 := by
  have hle := generalPolyakFMIter_infDist_sq_le hf_conv hg hz₀ hM_pos hLip L hL ωSeq m
    (hε.trans hlt).le
  have hdiv_lt : ε / M < generalPolyakFMEps f g L hL x₀ ωSeq m / M :=
    div_lt_div_of_pos_right hlt hM_pos
  have hsq_lt : (ε / M) ^ 2 < (generalPolyakFMEps f g L hL x₀ ωSeq m / M) ^ 2 :=
    pow_lt_pow_left₀ hdiv_lt (div_nonneg hε.le hM_pos.le) two_ne_zero
  linarith

/-- Unconditional one-step monotonicity of `Metric.infDist _ (feasibleSet f) ^ 2` along
`generalPolyakFMIter`. -/
theorem generalPolyakFMIter_infDist_sq_succ_le [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ) :
    Metric.infDist (generalPolyakFMIter f g L hL x₀ ωSeq (m + 1)) (feasibleSet f) ^ 2 ≤
      Metric.infDist (generalPolyakFMIter f g L hL x₀ ωSeq m) (feasibleSet f) ^ 2 := by
  rcases le_or_gt (generalPolyakFMEps f g L hL x₀ ωSeq m) 0 with hnonpos | hpos
  · rw [generalPolyakFMIter_succ, polyakFMStep_of_nonpos f g (hL m) (ωSeq m) _ hnonpos]
  · exact (generalPolyakFMIter_infDist_sq_le hf_conv hg hz₀ hM_pos hLip L hL ωSeq m
      hpos.le).trans (sub_le_self _ (sq_nonneg _))

/-- Deterministic iteration count bound: the number of steps `m < K` at which
`ε ≤ generalPolyakFMEps f g L hL x₀ ωSeq m` (`0 < ε`) is at most
`Nat.floor ((M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2)`. -/
theorem card_filter_le_generalPolyakFMEps_le [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (ωSeq : (m : ℕ) → Fin (L m) → Ω)
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ((Finset.range K).filter (fun m ↦ ε ≤ generalPolyakFMEps f g L hL x₀ ωSeq m)).card ≤
      Nat.floor ((M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2) := by
  classical
  have htel : (((Finset.range K).filter
      (fun m ↦ ε ≤ generalPolyakFMEps f g L hL x₀ ωSeq m)).card : ℝ) * (ε / M) ^ 2 ≤
      Metric.infDist x₀ (feasibleSet f) ^ 2 -
        Metric.infDist (generalPolyakFMIter f g L hL x₀ ωSeq K) (feasibleSet f) ^ 2 := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      have hmono := generalPolyakFMIter_infDist_sq_succ_le hf_conv hg hz₀ hM_pos hLip L hL ωSeq k
      split_ifs with hk
      · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_succ, add_mul, one_mul]
        have hstep := generalPolyakFMIter_infDist_sq_le hf_conv hg hz₀ hM_pos hLip L hL ωSeq k
          (hε.trans_le hk).le
        have hdiv : (ε / M) ^ 2 ≤ (generalPolyakFMEps f g L hL x₀ ωSeq k / M) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hε.le hM_pos.le)
            (div_le_div_of_nonneg_right hk hM_pos.le) 2
        linarith
      · exact ih.trans (by linarith)
  have hle_x₀ : (((Finset.range K).filter
      (fun m ↦ ε ≤ generalPolyakFMEps f g L hL x₀ ωSeq m)).card : ℝ) * (ε / M) ^ 2 ≤
      Metric.infDist x₀ (feasibleSet f) ^ 2 :=
    htel.trans (sub_le_self _ (sq_nonneg _))
  have hstep_pos : 0 < (ε / M) ^ 2 := sq_pos_of_pos (div_pos hε hM_pos)
  have hEq : (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2 =
      Metric.infDist x₀ (feasibleSet f) ^ 2 / (ε / M) ^ 2 := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  have hcard_le : (((Finset.range K).filter
      (fun m ↦ ε ≤ generalPolyakFMEps f g L hL x₀ ωSeq m)).card : ℝ) ≤
      (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2 := by
    rw [hEq, le_div_iff₀ hstep_pos]
    exact hle_x₀
  exact Nat.le_floor hcard_le

/-- Deterministic strict-threshold iteration count bound: the number of steps `m < K` at which
`ε < generalPolyakFMEps f g L hL x₀ ωSeq m` (`0 < ε`) is at most
`Nat.floor ((M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2)`. -/
theorem card_filter_lt_generalPolyakFMEps_le [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (ωSeq : (m : ℕ) → Fin (L m) → Ω)
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ((Finset.range K).filter (fun m ↦ ε < generalPolyakFMEps f g L hL x₀ ωSeq m)).card ≤
      Nat.floor ((M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2) := by
  classical
  have hsub : (Finset.range K).filter (fun m ↦ ε < generalPolyakFMEps f g L hL x₀ ωSeq m) ⊆
      (Finset.range K).filter (fun m ↦ ε ≤ generalPolyakFMEps f g L hL x₀ ωSeq m) :=
    fun _ hm ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2.le⟩
  exact (Finset.card_le_card hsub).trans
    (card_filter_le_generalPolyakFMEps_le hf_conv hg hz₀ hM_pos hLip L hL ωSeq hε K)

/-- One-step squared-distance decrease to `feasibleSet f` along `polyakFMIter` whenever
`0 ≤ polyakFMEps f g hL x₀ ωSeq m`. -/
theorem polyakFMIter_infDist_sq_le [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L) (ωSeq : ℕ → Fin L → Ω) (m : ℕ)
    (hnonneg : 0 ≤ polyakFMEps f g hL x₀ ωSeq m) :
    Metric.infDist (polyakFMIter f g hL x₀ ωSeq (m + 1)) (feasibleSet f) ^ 2 ≤
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq m) (feasibleSet f) ^ 2 -
        (polyakFMEps f g hL x₀ ωSeq m / M) ^ 2 := by
  rw [polyakFMIter_def, polyakFMIter_def, polyakFMEps_def]
  exact generalPolyakFMIter_infDist_sq_le hf_conv hg hz₀ hM_pos hLip
    (fun _ ↦ L) (fun _ ↦ hL) ωSeq m hnonneg

/-- Strict one-step squared-distance decrease to `feasibleSet f` along `polyakFMIter`
whenever `0 < ε < polyakFMEps f g hL x₀ ωSeq m`. -/
theorem polyakFMIter_infDist_sq_lt [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L) (ωSeq : ℕ → Fin L → Ω) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hlt : ε < polyakFMEps f g hL x₀ ωSeq m) :
    Metric.infDist (polyakFMIter f g hL x₀ ωSeq (m + 1)) (feasibleSet f) ^ 2 <
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq m) (feasibleSet f) ^ 2 -
        (ε / M) ^ 2 := by
  rw [polyakFMIter_def, polyakFMIter_def]
  exact generalPolyakFMIter_infDist_sq_lt hf_conv hg hz₀ hM_pos hLip
    (fun _ ↦ L) (fun _ ↦ hL) ωSeq m hε hlt

/-- One-step squared-distance decrease to `feasibleSet f` along `confidentPFMIter` whenever
`0 ≤ confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m`. -/
theorem confidentPFMIter_infDist_sq_le [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E} {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) (m : ℕ)
    (hnonneg : 0 ≤ confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) :
    Metric.infDist (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m + 1)) (feasibleSet f) ^ 2 ≤
      Metric.infDist (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) (feasibleSet f) ^ 2 -
        (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m / M) ^ 2 := by
  rw [confidentPFMIter_def, confidentPFMIter_def, confidentPFMEps_def]
  exact generalPolyakFMIter_infDist_sq_le hf_conv hg hz₀ hM_pos hLip
    (confidentBatchSize Γ α) (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) ωSeq m hnonneg

/-- Strict one-step squared-distance decrease to `feasibleSet f` along `confidentPFMIter`
whenever `0 < ε < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m`. -/
theorem confidentPFMIter_infDist_sq_lt [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E} {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hlt : ε < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) :
    Metric.infDist (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m + 1)) (feasibleSet f) ^ 2 <
      Metric.infDist (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) (feasibleSet f) ^ 2 -
        (ε / M) ^ 2 := by
  rw [confidentPFMIter_def, confidentPFMIter_def]
  exact generalPolyakFMIter_infDist_sq_lt hf_conv hg hz₀ hM_pos hLip
    (confidentBatchSize Γ α) (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) ωSeq m hε hlt

end TrajectoryDecrease

/-! ### Hölderian growth distance bounds -/

section HolderGrowth

/-- Hölderian-growth distance bound: if `0 < μ_g`, `1 ≤ d`, `Γ < Δ`,
`Δ ≤ P.real { ω | μ_g * Metric.infDist x (feasibleSet f) ^ d ≤ f ω x }`, and
`1 - Γ ≤ P.real (sublevelSet f x e)`, then
`Metric.infDist x (feasibleSet f) ≤ (e / μ_g) ^ (1 / d)`. -/
theorem infDist_le_of_prob_sublevelSet_ge
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → E → ℝ} {x : E} (hf : Measurable (fun ω ↦ f ω x))
    {μ_g d Γ Δ e : ℝ} (hμ : 0 < μ_g) (hd : 1 ≤ d) (hΓΔ : Γ < Δ)
    (hgrowth : Δ ≤ P.real { ω | μ_g * Metric.infDist x (feasibleSet f) ^ d ≤ f ω x })
    (hsub : 1 - Γ ≤ P.real (sublevelSet f x e)) :
    Metric.infDist x (feasibleSet f) ≤ (e / μ_g) ^ (1 / d) := by
  set A : Set Ω := { ω | μ_g * Metric.infDist x (feasibleSet f) ^ d ≤ f ω x }
  set B : Set Ω := sublevelSet f x e
  have hB : MeasurableSet B := measurableSet_sublevelSet hf e
  have hadd : P.real (A ∪ B) + P.real (A ∩ B) = P.real A + P.real B := by
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      measure_union_add_inter A hB,
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  have hunion : P.real (A ∪ B) ≤ 1 := by
    calc P.real (A ∪ B) ≤ P.real Set.univ :=
          measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
      _ = 1 := by simp [measureReal_def]
  have hinter_pos : 0 < P.real (A ∩ B) := by linarith
  have hinter_ne : (A ∩ B).Nonempty := by
    by_contra! hempty
    rw [hempty, measureReal_empty] at hinter_pos
    exact lt_irrefl 0 hinter_pos
  obtain ⟨ω, hωA, hωB⟩ := hinter_ne
  have hfx_low : μ_g * Metric.infDist x (feasibleSet f) ^ d ≤ f ω x := hωA
  have hfx_high : f ω x ≤ e := (mem_sublevelSet_iff f x e ω).1 hωB
  have hpow_le : Metric.infDist x (feasibleSet f) ^ d ≤ e / μ_g := by
    rw [le_div_iff₀ hμ]
    linarith
  have hd_pos : 0 < d := by linarith
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg Metric.infDist_nonneg d) hpow_le
    (div_nonneg zero_le_one hd_pos.le)
  have hcancel : (Metric.infDist x (feasibleSet f) ^ d) ^ (1 / d) =
      Metric.infDist x (feasibleSet f) := by
    rw [← Real.rpow_mul Metric.infDist_nonneg, mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  exact hcancel ▸ hrpow

/-- Hölderian-growth distance bound on `Metric.closedBall z₀ ‖x₀ - z₀‖`: under the growth lower
bound on `Metric.closedBall z₀ ‖x₀ - z₀‖ \ feasibleSet f`, any point
`x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖` with `1 - Γ ≤ P.real (sublevelSet f x e)` (`0 ≤ e`)
satisfies `Metric.infDist x (feasibleSet f) ≤ (e / μ_g) ^ (1 / d)`. -/
theorem infDist_le_of_growth_of_prob_sublevelSet_ge
    {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → E → ℝ} {x₀ z₀ x : E} (hx : x ∈ Metric.closedBall z₀ ‖x₀ - z₀‖)
    (hf : Measurable (fun ω ↦ f ω x))
    {μ_g d Γ Δ e : ℝ} (hμ : 0 < μ_g) (hd : 1 ≤ d) (hΓΔ : Γ < Δ) (he : 0 ≤ e)
    (hgrowth : ∀ y ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ \ feasibleSet f,
      Δ ≤ P.real { ω | μ_g * Metric.infDist y (feasibleSet f) ^ d ≤ f ω y })
    (hsub : 1 - Γ ≤ P.real (sublevelSet f x e)) :
    Metric.infDist x (feasibleSet f) ≤ (e / μ_g) ^ (1 / d) := by
  by_cases hx_feas : x ∈ feasibleSet f
  · rw [Metric.infDist_zero_of_mem hx_feas]
    exact Real.rpow_nonneg (div_nonneg he hμ.le) (1 / d)
  · exact infDist_le_of_prob_sublevelSet_ge P hf hμ hd hΓΔ (hgrowth x ⟨hx, hx_feas⟩) hsub

end HolderGrowth

/-! ### Minibatch success probability bounds -/

section MinibatchBounds

private lemma one_sub_mul_le_one_sub_pow {Γ : ℝ} (hΓ : Γ ≤ 1) :
    ∀ L : ℕ, 1 - (L : ℝ) * Γ ≤ (1 - Γ) ^ L
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hΓ k
    have hq : 0 ≤ 1 - Γ := sub_nonneg.2 hΓ
    have hmul : (1 - (k : ℝ) * Γ) * (1 - Γ) ≤ (1 - Γ) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih hq
    have halg : 1 - ((k + 1 : ℕ) : ℝ) * Γ ≤ (1 - (k : ℝ) * Γ) * (1 - Γ) := by
      rw [Nat.cast_succ]
      nlinarith [sq_nonneg Γ]
    exact halg.trans hmul

private lemma one_sub_pow_lt_one_sub_half_mul {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) :
    ∀ {L : ℕ}, 1 ≤ L → (L : ℝ) * Γ ≤ 1 → (1 - Γ) ^ L < 1 - (L : ℝ) * Γ / 2
  | 0, hL, _ => absurd hL (by omega)
  | 1, _, _ => by
    simp only [pow_one, Nat.cast_one, one_mul]
    linarith
  | k + 2, _, hLΓ => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hkΓ : ((k + 1 : ℕ) : ℝ) * Γ ≤ 1 := by
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (k + 1)
      nlinarith
    have ih := one_sub_pow_lt_one_sub_half_mul hΓ₀ hΓ₁ hk1 hkΓ
    have hq₀ : 0 < 1 - Γ := sub_pos.2 hΓ₁
    have hmul : (1 - Γ) ^ (k + 2) < (1 - ((k + 1 : ℕ) : ℝ) * Γ / 2) * (1 - Γ) := by
      rw [pow_succ]
      exact mul_lt_mul_of_pos_right ih hq₀
    have hdiff : (1 - ((k + 1 : ℕ) : ℝ) * Γ / 2) * (1 - Γ) ≤
        1 - ((k + 2 : ℕ) : ℝ) * Γ / 2 := by
      rw [show ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      have hsq : ((k + 1 : ℕ) : ℝ) * Γ ^ 2 ≤ Γ := by
        have hEq : ((k + 1 : ℕ) : ℝ) * Γ ^ 2 = (((k + 1 : ℕ) : ℝ) * Γ) * Γ := by ring
        rw [hEq]
        exact mul_le_of_le_one_left hΓ₀.le hkΓ
      linarith
    exact hmul.trans_le hdiff

/-- Two-sided inverse minibatch success probability bounds: for `0 < Γ < 1` and `1 ≤ L ≤ 1 / Γ`,
letting `p := 1 - (1 - Γ) ^ L`, we have `0 < p`, `p < 1`, and
`1 / (L * Γ) ≤ 1 / p < 2 / (L * Γ)`. -/
theorem minibatch_inv_prob_bounds
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {L : ℕ} (hL : 1 ≤ L) (hLΓ : (L : ℝ) ≤ 1 / Γ) :
    let p : ℝ := 1 - (1 - Γ) ^ L
    0 < p ∧ p < 1 ∧ 1 / ((L : ℝ) * Γ) ≤ 1 / p ∧ 1 / p < 2 / ((L : ℝ) * Γ) := by
  intro p
  have hq₀ : 0 < 1 - Γ := sub_pos.2 hΓ₁
  have hq₁ : 1 - Γ < 1 := sub_lt_self 1 hΓ₀
  have hpow_pos : 0 < (1 - Γ) ^ L := pow_pos hq₀ L
  have hpow_lt : (1 - Γ) ^ L < 1 := pow_lt_one₀ hq₀.le hq₁ (by omega)
  have hp₀ : 0 < p := sub_pos.2 hpow_lt
  have hp₁ : p < 1 := sub_lt_self 1 hpow_pos
  have hp_le : p ≤ (L : ℝ) * Γ := by
    have hbern := one_sub_mul_le_one_sub_pow hΓ₁.le L
    dsimp [p]
    linarith
  have hinv_le : 1 / ((L : ℝ) * Γ) ≤ 1 / p := one_div_le_one_div_of_le hp₀ hp_le
  have hLΓ_le : (L : ℝ) * Γ ≤ 1 := (le_div_iff₀ hΓ₀).1 hLΓ
  have hp_gt : (L : ℝ) * Γ / 2 < p := by
    have hlt := one_sub_pow_lt_one_sub_half_mul hΓ₀ hΓ₁ hL hLΓ_le
    dsimp [p]
    linarith
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hhalf_pos : 0 < (L : ℝ) * Γ / 2 := half_pos (mul_pos hL_pos hΓ₀)
  have hinv_lt : 1 / p < 2 / ((L : ℝ) * Γ) := by
    calc 1 / p < 1 / ((L : ℝ) * Γ / 2) := one_div_lt_one_div_of_lt hhalf_pos hp_gt
      _ = 2 / ((L : ℝ) * Γ) := one_div_div ((L : ℝ) * Γ) 2
  exact ⟨hp₀, hp₁, hinv_le, hinv_lt⟩

end MinibatchBounds

end Papers.arxiv_2108_12029
