module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Temel Ermiş, Özcan Gelişgen, "Does The
   Monge Theorem Apply To Some Non-Euclidean Geometries ?", arXiv:2104.04274 (v1),
   https://arxiv.org/abs/2104.04274. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04274.MongeTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witnesses and Standing-Assumption Errata Counterexamples

Explicit constructive witnesses in the $\alpha$-plane (`AlphaPlane α`, $\alpha \in [0, \pi/2)$) and
the $\ell_p$-plane (`LpPlane p`, $1 \le p \le \infty$) demonstrating non-vacuity of the main and
equal-radius Monge theorems, together with standing-assumption-compliant counterexamples for the
three Section 2 boundary/sign errata in `arXiv:2104.04274v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_04274.nonvacuity_alphaPlane`,
  `Papers.arxiv_2104_04274.nonvacuity_alphaPlane_pi_div_four`,
  `Papers.arxiv_2104_04274.nonvacuity_lpPlane`: non-vacuity witnesses for
  `monge_theorem_alphaPlane_disjoint` (for every $\alpha \in [0, \pi/2)$ and at $\alpha = \pi/4$)
  and `monge_theorem_lpPlane_disjoint` (simultaneously for every $1 \le p \le \infty$) with
  non-collinear centers and nonzero slope-intercept determinant.
* `Papers.arxiv_2104_04274.nonvacuity_eq_radius_alphaPlane`,
  `Papers.arxiv_2104_04274.nonvacuity_eq_radius_lpPlane`: non-vacuity witnesses for the
  equal-radius limiting theorems `monge_theorem_eq_radius_alphaPlane_disjoint` and
  `monge_theorem_eq_radius_lpPlane_disjoint` across all $\alpha \in [0, \pi/2)$ and
  $1 \le p \le \infty$.
* `Papers.arxiv_2104_04274.errata_vertical_mongeLine_counterexample`,
  `Papers.arxiv_2104_04274.errata_slope_intercept_sign_counterexample`,
  `Papers.arxiv_2104_04274.errata_degenerate_mongeDeterminant_counterexample`: constructive
  counterexamples satisfying every standing hypothesis of Section 2 of `arXiv:2104.04274v1`
  that demonstrate vertical Monge lines, the minus sign in the slope-intercept formula, and
  degeneracy of the determinant Monge-line equation when the three external similitude centers
  coincide.

## Source correspondence

* `bjourdoc.tex` (`arXiv:2104.04274v1`), Section 1 & Section 2:
  - Lines 163–168 (Section 1): equal-radius non-vacuity witnesses
    (`nonvacuity_eq_radius_alphaPlane`, `nonvacuity_eq_radius_lpPlane`).
  - Lines 247–299 (Section 2, Theorem 2.1): general non-vacuity witnesses (`nonvacuity_alphaPlane`,
    `nonvacuity_alphaPlane_pi_div_four`, `nonvacuity_lpPlane`) and standing-assumption errata
    counterexamples (`errata_vertical_mongeLine_counterexample`,
    `errata_slope_intercept_sign_counterexample`,
    `errata_degenerate_mongeDeterminant_counterexample`).

## Formalization Notes

See `README.md#formalization-notes` for details of the three Section 2 counterexamples
formalized below (`errata_vertical_mongeLine_counterexample`,
`errata_slope_intercept_sign_counterexample`,
`errata_degenerate_mongeDeterminant_counterexample`).
-/

public section

namespace Papers.arxiv_2104_04274

open scoped ENNReal
open scoped Papers.arxiv_2104_04274

/-! ### 1. Private Separation and Non-Collinearity Helpers -/

private theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem disjoint_closedBall_of_add_lt_dist {X : Type*} [PseudoMetricSpace X]
    {x y : X} {r₁ r₂ : ℝ} (h : r₁ + r₂ < dist x y) :
    Disjoint (Metric.closedBall x r₁) (Metric.closedBall y r₂) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rw [Metric.mem_closedBall] at hz₁ hz₂
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri; linarith

private theorem coordMaxDiff_le_dist_lpPlane {p : ℝ≥0∞} [Fact (1 ≤ p)] (A B : LpPlane p) :
    coordMaxDiff A.ofLp B.ofLp ≤ dist A B := by
  rw [coordMaxDiff_def]
  exact max_le (by simpa [Real.dist_eq] using PiLp.dist_apply_le A B 0)
    (by simpa [Real.dist_eq] using PiLp.dist_apply_le A B 1)

private theorem disjoint_closedBall_alphaPlane {α : ℝ} [hα : Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {A B : AlphaPlane α} {r₁ r₂ : ℝ} (h : r₁ + r₂ < coordMaxDiff A.coords B.coords) :
    Disjoint (Metric.closedBall A r₁) (Metric.closedBall B r₂) :=
  disjoint_closedBall_of_add_lt_dist <| by
    rw [dist_alphaPlane_eq]; exact h.trans_le (coordMaxDiff_le_alphaPlaneDist hα.out _ _)

private theorem disjoint_closedBall_lpPlane {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A B : LpPlane p} {r₁ r₂ : ℝ} (h : r₁ + r₂ < coordMaxDiff A.ofLp B.ofLp) :
    Disjoint (Metric.closedBall A r₁) (Metric.closedBall B r₂) :=
  disjoint_closedBall_of_add_lt_dist <| h.trans_le (coordMaxDiff_le_dist_lpPlane _ _)

private theorem pairwise_disjoint_alphaPlane {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {M : Fin 3 → AlphaPlane α} {r : Fin 3 → ℝ}
    (h : Pairwise (fun i j ↦ r i + r j < coordMaxDiff (M i).coords (M j).coords)) :
    Pairwise (fun i j ↦
      Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) :=
  fun _ _ hij ↦ disjoint_closedBall_alphaPlane (h hij)

private theorem pairwise_disjoint_lpPlane {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : Fin 3 → LpPlane p} {r : Fin 3 → ℝ}
    (h : Pairwise (fun i j ↦ r i + r j < coordMaxDiff (M i).ofLp (M j).ofLp)) :
    Pairwise (fun i j ↦
      Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) :=
  fun _ _ hij ↦ disjoint_closedBall_lpPlane (h hij)

private theorem not_collinear_triple_of_det_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E →ₗ[ℝ] (Fin 2 → ℝ)) {M₁ M₂ M₃ : E}
    (hdet : (coord M₂ 0 - coord M₁ 0) * (coord M₃ 1 - coord M₁ 1) -
      (coord M₂ 1 - coord M₁ 1) * (coord M₃ 0 - coord M₁ 0) ≠ 0) :
    ¬ Collinear ℝ ({M₁, M₂, M₃} : Set E) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : M₁ ∈ ({M₁, M₂, M₃} : Set E))).mp hcol
  obtain ⟨t₁, ht₁⟩ := hv M₂ (by simp)
  obtain ⟨t₂, ht₂⟩ := hv M₃ (by simp)
  have h10 : coord M₂ 0 - coord M₁ 0 = t₁ * coord v 0 := by
    simpa [vadd_eq_add, sub_eq_iff_eq_add] using congrFun (congrArg coord ht₁) 0
  have h11 : coord M₂ 1 - coord M₁ 1 = t₁ * coord v 1 := by
    simpa [vadd_eq_add, sub_eq_iff_eq_add] using congrFun (congrArg coord ht₁) 1
  have h20 : coord M₃ 0 - coord M₁ 0 = t₂ * coord v 0 := by
    simpa [vadd_eq_add, sub_eq_iff_eq_add] using congrFun (congrArg coord ht₂) 0
  have h21 : coord M₃ 1 - coord M₁ 1 = t₂ * coord v 1 := by
    simpa [vadd_eq_add, sub_eq_iff_eq_add] using congrFun (congrArg coord ht₂) 1
  apply hdet; rw [h10, h11, h20, h21]; ring

private theorem not_collinear_range_of_det_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E →ₗ[ℝ] (Fin 2 → ℝ)) {M : Fin 3 → E}
    (hdet : (coord (M 1) 0 - coord (M 0) 0) * (coord (M 2) 1 - coord (M 0) 1) -
      (coord (M 1) 1 - coord (M 0) 1) * (coord (M 2) 0 - coord (M 0) 0) ≠ 0) :
    ¬ Collinear ℝ (Set.range M) := by
  have hrange : Set.range M = {M 0, M 1, M 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases fin3_cases i with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hrange]
  exact not_collinear_triple_of_det_ne_zero coord hdet

private def sampleRadii : Fin 3 → ℝ | 0 => 1 | 1 => 2 | 2 => 3

private theorem sampleRadii_pos : ∀ i : Fin 3, 0 < sampleRadii i := fun i ↦ by
  rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [sampleRadii]

private theorem sampleRadii_pairwise_ne : Pairwise (fun i j ↦ sampleRadii i ≠ sampleRadii j) :=
  fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | norm_num [sampleRadii]

private def nonvacuityCoords : Fin 3 → Fin 2 → ℝ
  | 0 => planePoint 0 0 | 1 => planePoint 10 0 | 2 => planePoint 0 10

private theorem nonvacuityCoords_sep :
    Pairwise (fun i j ↦
      sampleRadii i + sampleRadii j < coordMaxDiff (nonvacuityCoords i) (nonvacuityCoords j)) :=
  fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij |
        (simp [nonvacuityCoords, sampleRadii, coordMaxDiff_def]; norm_num)

/-! ### 2. Non-Vacuity Witnesses for the General and Equal-Radius Monge Theorems -/

/-- Non-vacuity witness in `AlphaPlane α` simultaneously for every $\alpha \in [0, \pi/2)$:
the three circles centered at `(0, 0)`, `(10, 0)`, `(0, 10)` with radii `1, 2, 3` satisfy all
hypotheses of `monge_theorem_alphaPlane_disjoint`, have non-collinear centers, and have nonzero
slope-intercept denominator determinant `(mongeXMatrix ...).det = 20`. -/
theorem nonvacuity_alphaPlane (α : ℝ) [Fact (α ∈ Set.Ico 0 (Real.pi / 2))] :
    ∃ (M : Fin 3 → AlphaPlane α) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      ¬ Collinear ℝ (Set.range M) ∧
      (mongeXMatrix (fun i ↦ (M i).coords) r).det ≠ 0 ∧
      IsAffineLine (mongeAffineSubspace (alphaCoordLinearEquiv α) M r) := by
  let M : Fin 3 → AlphaPlane α := fun i ↦ ⟨nonvacuityCoords i⟩
  have hdx : (mongeXMatrix (fun i ↦ (M i).coords) sampleRadii).det ≠ 0 := by
    rw [det_mongeXMatrix]; simp [M, nonvacuityCoords, sampleRadii]; norm_num
  exact ⟨M, sampleRadii, sampleRadii_pos, sampleRadii_pairwise_ne,
    pairwise_disjoint_alphaPlane nonvacuityCoords_sep,
    not_collinear_range_of_det_ne_zero (alphaCoordLinearEquiv α).toLinearMap
      (by simp [M, nonvacuityCoords]),
    hdx, (isAffineLine_mongeAffineSubspace_iff (alphaCoordLinearEquiv α) M
      sampleRadii).mpr (Or.inl hdx)⟩

/-- Non-vacuity witness in the octagonal Chinese-checker plane `AlphaPlane (Real.pi / 4)`:
the three circles centered at `(0, 0)`, `(10, 0)`, `(0, 10)` with radii `1, 2, 3` satisfy all
hypotheses of `monge_theorem_alphaPlane_disjoint`, have non-collinear centers, and have nonzero
slope-intercept denominator determinant `(mongeXMatrix ...).det = 20`. -/
theorem nonvacuity_alphaPlane_pi_div_four :
    ∃ (M : Fin 3 → AlphaPlane (Real.pi / 4)) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      ¬ Collinear ℝ (Set.range M) ∧
      (mongeXMatrix (fun i ↦ (M i).coords) r).det ≠ 0 ∧
      IsAffineLine (mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M r) :=
  nonvacuity_alphaPlane (Real.pi / 4)

/-- Non-vacuity witness in `LpPlane p` simultaneously for every $1 \le p \le \infty$:
the three circles centered at `(0, 0)`, `(10, 0)`, `(0, 10)` with radii `1, 2, 3` satisfy all
hypotheses of `monge_theorem_lpPlane_disjoint`, have non-collinear centers, and have nonzero
slope-intercept denominator determinant `(mongeXMatrix ...).det = 20`. -/
theorem nonvacuity_lpPlane (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (M : Fin 3 → LpPlane p) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      ¬ Collinear ℝ (Set.range M) ∧
      (mongeXMatrix (fun i ↦ (M i).ofLp) r).det ≠ 0 ∧
      IsAffineLine (mongeAffineSubspace (lpCoordLinearEquiv p 2) M r) := by
  let M : Fin 3 → LpPlane p := fun i ↦ WithLp.toLp p (nonvacuityCoords i)
  have hdx : (mongeXMatrix (fun i ↦ (M i).ofLp) sampleRadii).det ≠ 0 := by
    rw [det_mongeXMatrix]; simp [M, nonvacuityCoords, sampleRadii]; norm_num
  exact ⟨M, sampleRadii, sampleRadii_pos, sampleRadii_pairwise_ne,
    pairwise_disjoint_lpPlane nonvacuityCoords_sep,
    not_collinear_range_of_det_ne_zero (lpCoordLinearEquiv p 2).toLinearMap
      (by simp [M, nonvacuityCoords]),
    hdx, (isAffineLine_mongeAffineSubspace_iff (lpCoordLinearEquiv p 2) M sampleRadii).mpr
      (Or.inl hdx)⟩

/-- Equal-radius non-vacuity witness in `AlphaPlane α` simultaneously for every
$\alpha \in [0, \pi/2)$: the circles centered at `(0, 0)`, `(10, 0)`, `(0, 10)` with radii
`r = 1` and `r₃ = 2` are pairwise disjoint, have distinct equal-radius centers, and have
non-collinear centers,
  satisfying all hypotheses of `monge_theorem_eq_radius_alphaPlane_disjoint`. -/
theorem nonvacuity_eq_radius_alphaPlane (α : ℝ) [Fact (α ∈ Set.Ico 0 (Real.pi / 2))] :
    ∃ (M₁ M₂ M₃ : AlphaPlane α) (r r₃ : ℝ),
      M₁ ≠ M₂ ∧ 0 < r ∧ 0 < r₃ ∧ r ≠ r₃ ∧
      Disjoint (Metric.closedBall M₁ r) (Metric.closedBall M₂ r) ∧
      Disjoint (Metric.closedBall M₁ r) (Metric.closedBall M₃ r₃) ∧
      Disjoint (Metric.closedBall M₂ r) (Metric.closedBall M₃ r₃) ∧
      ¬ Collinear ℝ ({M₁, M₂, M₃} : Set (AlphaPlane α)) := by
  refine ⟨alphaPoint α 0 0, alphaPoint α 10 0, alphaPoint α 0 10, 1, 2,
    fun h ↦ by simpa using congrFun (congrArg AlphaPlane.coords h) 0,
    by norm_num, by norm_num, by norm_num,
    disjoint_closedBall_alphaPlane (by simp [coordMaxDiff_def]; norm_num),
    disjoint_closedBall_alphaPlane (by simp [coordMaxDiff_def]; norm_num),
    disjoint_closedBall_alphaPlane (by simp [coordMaxDiff_def]; norm_num),
    not_collinear_triple_of_det_ne_zero (alphaCoordLinearEquiv α).toLinearMap (by simp)⟩

/-- Equal-radius non-vacuity witness in `LpPlane p` simultaneously for every $1 \le p \le \infty$:
the circles centered at `(0, 0)`, `(10, 0)`, `(0, 10)` with radii `r = 1` and `r₃ = 2` are
pairwise disjoint, have distinct equal-radius centers, and have non-collinear centers, satisfying
all hypotheses of `monge_theorem_eq_radius_lpPlane_disjoint`. -/
theorem nonvacuity_eq_radius_lpPlane (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (M₁ M₂ M₃ : LpPlane p) (r r₃ : ℝ),
      M₁ ≠ M₂ ∧ 0 < r ∧ 0 < r₃ ∧ r ≠ r₃ ∧
      Disjoint (Metric.closedBall M₁ r) (Metric.closedBall M₂ r) ∧
      Disjoint (Metric.closedBall M₁ r) (Metric.closedBall M₃ r₃) ∧
      Disjoint (Metric.closedBall M₂ r) (Metric.closedBall M₃ r₃) ∧
      ¬ Collinear ℝ ({M₁, M₂, M₃} : Set (LpPlane p)) := by
  refine ⟨lpPoint p 0 0, lpPoint p 10 0, lpPoint p 0 10, 1, 2,
    fun h ↦ by simpa using congrFun (congrArg WithLp.ofLp h) 0,
    by norm_num, by norm_num, by norm_num,
    disjoint_closedBall_lpPlane (by simp [coordMaxDiff_def]; norm_num),
    disjoint_closedBall_lpPlane (by simp [coordMaxDiff_def]; norm_num),
    disjoint_closedBall_lpPlane (by simp [coordMaxDiff_def]; norm_num),
    not_collinear_triple_of_det_ne_zero (lpCoordLinearEquiv p 2).toLinearMap (by simp)⟩

/-! ### 3. Standing-Assumption-Compliant Section 2 Errata Counterexamples -/

private def verticalMongeCoords : Fin 3 → Fin 2 → ℝ
  | 0 => planePoint 0 0 | 1 => planePoint (-2) 10 | 2 => planePoint (-4) (-10)

private theorem verticalMongeCoords_sep :
    Pairwise (fun i j ↦ sampleRadii i + sampleRadii j <
      coordMaxDiff (verticalMongeCoords i) (verticalMongeCoords j)) :=
  fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij |
        (simp [verticalMongeCoords, sampleRadii, coordMaxDiff_def]; norm_num)

/-- Standing-assumption-compliant counterexample for vertical Monge lines in
`AlphaPlane (Real.pi / 4)` and `LpPlane 2`: three pairwise disjoint closed disks of distinct
positive radii `(1, 2, 3)` with non-collinear centers `(0, 0)`, `(-2, 10)`, `(-4, -10)` yield
`(mongeXMatrix ...).det = 0`, `(mongeYMatrix ...).det = 30 ≠ 0`, a genuine vertical Monge line
`x = 2` containing distinct similitude centers, and no slope-intercept form `y = m * x + b`. -/
theorem errata_vertical_mongeLine_counterexample :
    (∃ (M : Fin 3 → AlphaPlane (Real.pi / 4)) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      ¬ Collinear ℝ (Set.range M) ∧
      (mongeXMatrix (fun i ↦ (M i).coords) r).det = 0 ∧
      (mongeYMatrix (fun i ↦ (M i).coords) r).det ≠ 0 ∧
      IsAffineLine (mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M r) ∧
      externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) ≠
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) ∧
      (∀ P, P ∈ mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M r ↔
        P.coords 0 = 2) ∧
      ¬ ∃ m b : ℝ, ∀ P ∈ mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M r,
        P.coords 1 = m * P.coords 0 + b) ∧
    (∃ (M : Fin 3 → LpPlane 2) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      ¬ Collinear ℝ (Set.range M) ∧
      (mongeXMatrix (fun i ↦ (M i).ofLp) r).det = 0 ∧
      (mongeYMatrix (fun i ↦ (M i).ofLp) r).det ≠ 0 ∧
      IsAffineLine (mongeAffineSubspace (lpCoordLinearEquiv 2 2) M r) ∧
      ¬ ∃ m b : ℝ, ∀ P ∈ mongeAffineSubspace (lpCoordLinearEquiv 2 2) M r,
        P 1 = m * P 0 + b) := by
  have hdx : (mongeXMatrix verticalMongeCoords sampleRadii).det = 0 := by
    rw [det_mongeXMatrix]; simp [verticalMongeCoords, sampleRadii]; norm_num
  have hdy_val : (mongeYMatrix verticalMongeCoords sampleRadii).det = 30 := by
    rw [det_mongeYMatrix]; simp [verticalMongeCoords, sampleRadii]; norm_num
  have hdc_val : (mongeConstMatrix verticalMongeCoords sampleRadii).det = 60 := by
    rw [det_mongeConstMatrix]; simp [verticalMongeCoords, sampleRadii]; norm_num
  have hdy : (mongeYMatrix verticalMongeCoords sampleRadii).det ≠ 0 := by rw [hdy_val]; norm_num
  constructor
  · let M : Fin 3 → AlphaPlane (Real.pi / 4) := fun i ↦ ⟨verticalMongeCoords i⟩
    have hline : IsAffineLine
        (mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M sampleRadii) :=
      (isAffineLine_mongeAffineSubspace_iff
        (alphaCoordLinearEquiv (Real.pi / 4)) M sampleRadii).mpr (Or.inr hdy)
    have hne := (isAffineLine_mongeAffineSubspace_iff_similitudeCenters_ne
      (alphaCoordLinearEquiv (Real.pi / 4)) M (sampleRadii_pos 0).ne'
      (sampleRadii_pairwise_ne (by decide)) (sampleRadii_pairwise_ne (by decide))).mp hline
    have hmem_iff : ∀ P,
        P ∈ mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M sampleRadii ↔
          P.coords 0 = 2 := fun P ↦ by
      simp only [mem_mongeAffineSubspace_iff, mongeLineEquation_def, alphaCoordLinearEquiv_apply,
        M, hdx, hdy_val, hdc_val]
      constructor <;> intro h <;> linarith
    refine ⟨M, sampleRadii, sampleRadii_pos, sampleRadii_pairwise_ne,
      pairwise_disjoint_alphaPlane verticalMongeCoords_sep,
      not_collinear_range_of_det_ne_zero (alphaCoordLinearEquiv (Real.pi / 4)).toLinearMap
        (by simp [M, verticalMongeCoords]; norm_num),
      hdx, hdy, hline, hne, hmem_iff, ?_⟩
    rintro ⟨m, b, hmb⟩
    have eqA := hmb (alphaPoint (Real.pi / 4) 2 0) ((hmem_iff _).mpr (by simp))
    have eqB := hmb (alphaPoint (Real.pi / 4) 2 1) ((hmem_iff _).mpr (by simp))
    simp at eqA eqB; linarith
  · let M : Fin 3 → LpPlane 2 := fun i ↦ WithLp.toLp 2 (verticalMongeCoords i)
    refine ⟨M, sampleRadii, sampleRadii_pos, sampleRadii_pairwise_ne,
      pairwise_disjoint_lpPlane verticalMongeCoords_sep,
      not_collinear_range_of_det_ne_zero (lpCoordLinearEquiv 2 2).toLinearMap
        (by simp [M, verticalMongeCoords]; norm_num),
      hdx, hdy,
      (isAffineLine_mongeAffineSubspace_iff (lpCoordLinearEquiv 2 2) M sampleRadii).mpr
        (Or.inr hdy), ?_⟩
    rintro ⟨m, b, hmb⟩
    have hA : lpPoint 2 2 0 ∈ mongeAffineSubspace (lpCoordLinearEquiv 2 2) M sampleRadii := by
      simp only [mem_mongeAffineSubspace_iff, mongeLineEquation_def, lpCoordLinearEquiv_apply,
        M, hdx, hdy_val, hdc_val, ofLp_lpPoint, planePoint_zero, planePoint_one]; norm_num
    have hB : lpPoint 2 2 1 ∈ mongeAffineSubspace (lpCoordLinearEquiv 2 2) M sampleRadii := by
      simp only [mem_mongeAffineSubspace_iff, mongeLineEquation_def, lpCoordLinearEquiv_apply,
        M, hdx, hdy_val, hdc_val, ofLp_lpPoint, planePoint_zero, planePoint_one]; norm_num
    have eqA := hmb _ hA
    have eqB := hmb _ hB
    simp at eqA eqB; linarith

/-- Standing-assumption-compliant witness confirming the minus sign on the constant term in
`monge_slope_intercept_eq`: for the pairwise disjoint circles `(0, 0), (10, 0), (0, 10)` of radii
`1, 2, 3` in `AlphaPlane (Real.pi / 4)`, `(mongeXMatrix ...).det = 20 ≠ 0`, `(mongeConstMatrix
...).det = 100 ≠ 0`, and `P₀₁ = (-10, 0)` fails the display with `+ det_Const / det_X` while
satisfying `monge_slope_intercept_eq` with `- det_Const / det_X`. -/
theorem errata_slope_intercept_sign_counterexample :
    ∃ (M : Fin 3 → AlphaPlane (Real.pi / 4)) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      ¬ Collinear ℝ (Set.range M) ∧
      (mongeXMatrix (fun i ↦ (M i).coords) r).det ≠ 0 ∧
      let P₀₁ := externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1)
      P₀₁.coords 1 ≠
        ((mongeYMatrix (fun i ↦ (M i).coords) r).det /
          (mongeXMatrix (fun i ↦ (M i).coords) r).det) * P₀₁.coords 0 +
        (mongeConstMatrix (fun i ↦ (M i).coords) r).det /
          (mongeXMatrix (fun i ↦ (M i).coords) r).det := by
  let M : Fin 3 → AlphaPlane (Real.pi / 4) := fun i ↦ ⟨nonvacuityCoords i⟩
  have hdx : (mongeXMatrix nonvacuityCoords sampleRadii).det = 20 := by
    rw [det_mongeXMatrix]; simp [nonvacuityCoords, sampleRadii]; norm_num
  have hdy : (mongeYMatrix nonvacuityCoords sampleRadii).det = -10 := by
    rw [det_mongeYMatrix]; simp [nonvacuityCoords, sampleRadii]; norm_num
  have hdc : (mongeConstMatrix nonvacuityCoords sampleRadii).det = 100 := by
    rw [det_mongeConstMatrix]; simp [nonvacuityCoords, sampleRadii]; norm_num
  refine ⟨M, sampleRadii, sampleRadii_pos, sampleRadii_pairwise_ne,
    pairwise_disjoint_alphaPlane nonvacuityCoords_sep,
    not_collinear_range_of_det_ne_zero (alphaCoordLinearEquiv (Real.pi / 4)).toLinearMap
      (by simp [M, nonvacuityCoords]),
    by change (mongeXMatrix nonvacuityCoords sampleRadii).det ≠ 0; rw [hdx]; norm_num, ?_⟩
  change (externalSimilitudeCenter (M 0) (M 1) (sampleRadii 0) (sampleRadii 1)).coords 1 ≠
    ((mongeYMatrix nonvacuityCoords sampleRadii).det /
      (mongeXMatrix nonvacuityCoords sampleRadii).det) *
      (externalSimilitudeCenter (M 0) (M 1) (sampleRadii 0) (sampleRadii 1)).coords 0 +
    (mongeConstMatrix nonvacuityCoords sampleRadii).det /
      (mongeXMatrix nonvacuityCoords sampleRadii).det
  rw [hdx, hdy, hdc]
  simp only [coords_externalSimilitudeCenter, M, nonvacuityCoords, sampleRadii,
    planePoint_zero, planePoint_one]
  norm_num

private def homotheticCoords : Fin 3 → Fin 2 → ℝ
  | 0 => planePoint 10 0 | 1 => planePoint 20 0 | 2 => planePoint 30 0

private theorem homotheticCoords_sep :
    Pairwise (fun i j ↦ sampleRadii i + sampleRadii j <
      coordMaxDiff (homotheticCoords i) (homotheticCoords j)) :=
  fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij |
        (simp [homotheticCoords, sampleRadii, coordMaxDiff_def]; norm_num)

/-- Standing-assumption-compliant counterexample for the determinant Monge-line equation when
three pairwise disjoint circles share a common center of homothety: in both
`AlphaPlane (Real.pi / 4)` and `LpPlane 2`, the circles centered at `(10, 0)`, `(20, 0)`, `(30, 0)`
with radii `1, 2, 3` are pairwise strictly disjoint, all three external similitude centers coincide
at `(0, 0)`, all three $3 \times 3$ determinants vanish, and `mongeAffineSubspace` equals the
entire two-dimensional plane (`Set.univ`), hence is not an affine line. -/
theorem errata_degenerate_mongeDeterminant_counterexample :
    (∃ (M : Fin 3 → AlphaPlane (Real.pi / 4)) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) = 0 ∧
      externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) = 0 ∧
      externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2) = 0 ∧
      (mongeXMatrix (fun i ↦ (M i).coords) r).det = 0 ∧
      (mongeYMatrix (fun i ↦ (M i).coords) r).det = 0 ∧
      (mongeConstMatrix (fun i ↦ (M i).coords) r).det = 0 ∧
      (mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M r :
        Set (AlphaPlane (Real.pi / 4))) = Set.univ ∧
      ¬ IsAffineLine (mongeAffineSubspace (alphaCoordLinearEquiv (Real.pi / 4)) M r)) ∧
    (∃ (M : Fin 3 → LpPlane 2) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ Pairwise (fun i j ↦ r i ≠ r j) ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j))) ∧
      externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) = 0 ∧
      externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) = 0 ∧
      externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2) = 0 ∧
      (mongeXMatrix (fun i ↦ (M i).ofLp) r).det = 0 ∧
      (mongeYMatrix (fun i ↦ (M i).ofLp) r).det = 0 ∧
      (mongeConstMatrix (fun i ↦ (M i).ofLp) r).det = 0 ∧
      (mongeAffineSubspace (lpCoordLinearEquiv 2 2) M r : Set (LpPlane 2)) = Set.univ ∧
      ¬ IsAffineLine (mongeAffineSubspace (lpCoordLinearEquiv 2 2) M r)) := by
  have hdx : (mongeXMatrix homotheticCoords sampleRadii).det = 0 := by
    rw [det_mongeXMatrix]; simp [homotheticCoords, sampleRadii]; norm_num
  have hdy : (mongeYMatrix homotheticCoords sampleRadii).det = 0 := by
    rw [det_mongeYMatrix]; simp [homotheticCoords, sampleRadii]
  have hdc : (mongeConstMatrix homotheticCoords sampleRadii).det = 0 := by
    rw [det_mongeConstMatrix]; simp [homotheticCoords, sampleRadii]
  constructor
  · let M : Fin 3 → AlphaPlane (Real.pi / 4) := fun i ↦ ⟨homotheticCoords i⟩
    have hP01 : externalSimilitudeCenter (M 0) (M 1) (sampleRadii 0) (sampleRadii 1) = 0 := by
      ext k; fin_cases k <;> simp [M, homotheticCoords, sampleRadii]; norm_num
    have hP02 : externalSimilitudeCenter (M 0) (M 2) (sampleRadii 0) (sampleRadii 2) = 0 := by
      ext k; fin_cases k <;> simp [M, homotheticCoords, sampleRadii]; norm_num
    have hP12 : externalSimilitudeCenter (M 1) (M 2) (sampleRadii 1) (sampleRadii 2) = 0 := by
      ext k; fin_cases k <;> simp [M, homotheticCoords, sampleRadii]; norm_num
    refine ⟨M, sampleRadii, sampleRadii_pos, sampleRadii_pairwise_ne,
      pairwise_disjoint_alphaPlane homotheticCoords_sep, hP01, hP02, hP12, hdx, hdy, hdc,
      by ext P; simp [mem_mongeAffineSubspace_iff, mongeLineEquation_def, M, hdx, hdy, hdc],
      by rw [isAffineLine_mongeAffineSubspace_iff]; simp [M, hdx, hdy]⟩
  · let M : Fin 3 → LpPlane 2 := fun i ↦ WithLp.toLp 2 (homotheticCoords i)
    have hP01 : externalSimilitudeCenter (M 0) (M 1) (sampleRadii 0) (sampleRadii 1) = 0 := by
      ext k; fin_cases k <;> simp [M, homotheticCoords, sampleRadii]; norm_num
    have hP02 : externalSimilitudeCenter (M 0) (M 2) (sampleRadii 0) (sampleRadii 2) = 0 := by
      ext k; fin_cases k <;> simp [M, homotheticCoords, sampleRadii]; norm_num
    have hP12 : externalSimilitudeCenter (M 1) (M 2) (sampleRadii 1) (sampleRadii 2) = 0 := by
      ext k; fin_cases k <;> simp [M, homotheticCoords, sampleRadii]; norm_num
    refine ⟨M, sampleRadii, sampleRadii_pos, sampleRadii_pairwise_ne,
      pairwise_disjoint_lpPlane homotheticCoords_sep, hP01, hP02, hP12, hdx, hdy, hdc,
      by ext P; simp [mem_mongeAffineSubspace_iff, mongeLineEquation_def, M, hdx, hdy, hdc],
      by rw [isAffineLine_mongeAffineSubspace_iff]; simp [M, hdx, hdy]⟩

end Papers.arxiv_2104_04274
