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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2104_04274.ExternalTangents
public import Papers.arxiv_2104_04274.Metrics

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monge's Theorem and the Determinant Monge Line in $\alpha$-Planes and $\ell_p$-Planes

This module establishes Monge's theorem, its equal-radius limiting case, and the coordinate and
determinant equations of the axis of similitude (Monge line) for triples of circles in planar
Minkowski geometries, specialized to both the $\alpha$-plane (`AlphaPlane α`,
$\alpha \in [0, \pi/2)$) and the $\ell_p$-plane (`LpPlane p`, $1 \le p \le \infty$), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_04274.monge_linear_combination`,
  `Papers.arxiv_2104_04274.externalSimilitudeCenter_sub_collinear`,
  `Papers.arxiv_2104_04274.collinear_externalSimilitudeCenters`: vector-space linear syzygy,
  affine difference relation, and unconditional collinearity of the three external centers of
  similitude in any real vector space for pairwise distinct radii.
* `Papers.arxiv_2104_04274.coord_externalSimilitudeCenter_apply`,
  `Papers.arxiv_2104_04274.coords_externalSimilitudeCenter`,
  `Papers.arxiv_2104_04274.lpPlane_externalSimilitudeCenter_apply`: Cartesian coordinate formulas
  $\bigl((r_1 x_2 - r_2 x_1)/(r_1 - r_2),\, (r_1 y_2 - r_2 y_1)/(r_1 - r_2)\bigr)$ on arbitrary
  coordinated planes, `AlphaPlane α`, and `LpPlane p`.
* `Papers.arxiv_2104_04274.mongeXMatrix`, `Papers.arxiv_2104_04274.mongeYMatrix`,
  `Papers.arxiv_2104_04274.mongeConstMatrix`, `Papers.arxiv_2104_04274.mongeLineEquation`,
  `Papers.arxiv_2104_04274.mongeAffineSubspace`: the three $3 \times 3$ matrices of the Monge
  determinant equation, their explicit expansions, universal incidence of all pairwise external
  similitude centers, and the associated affine subspace.
* `Papers.arxiv_2104_04274.isAffineLine_mongeAffineSubspace_iff`,
  `Papers.arxiv_2104_04274.isAffineLine_mongeAffineSubspace_iff_similitudeCenters_ne`,
  `Papers.arxiv_2104_04274.monge_slope_intercept_eq`: exact non-degeneracy characterizations for
  the determinant locus to form a one-dimensional affine line (including automatic non-degeneracy
  for non-collinear circle centers) and the guarded slope-intercept equation.
* `Papers.arxiv_2104_04274.alphaPlane_externalTangents_inter`,
  `Papers.arxiv_2104_04274.lpPlane_externalTangents_inter`,
  `Papers.arxiv_2104_04274.MongeConclusion`,
  `Papers.arxiv_2104_04274.monge_theorem_minkowskiPlane`,
  `Papers.arxiv_2104_04274.monge_theorem_alphaPlane`,
  `Papers.arxiv_2104_04274.monge_theorem_alphaPlane_disjoint`,
  `Papers.arxiv_2104_04274.monge_theorem_alphaPlane_not_subset`,
  `Papers.arxiv_2104_04274.monge_theorem_lpPlane`,
  `Papers.arxiv_2104_04274.monge_theorem_lpPlane_disjoint`,
  `Papers.arxiv_2104_04274.monge_theorem_lpPlane_not_subset`: full Monge theorem in general
  coordinated Minkowski planes, `AlphaPlane α`, and `LpPlane p` under the sharp non-containment
  condition $|r_i - r_j| < d(M_i, M_j)$, pairwise non-inclusion of closed disks, and pairwise
  disjointness of closed disks.
* `Papers.arxiv_2104_04274.externalSimilitudeCenter_sub_eq_radius`,
  `Papers.arxiv_2104_04274.direction_lineSpan_externalSimilitudeCenters_eq_radius`,
  `Papers.arxiv_2104_04274.monge_theorem_eq_radius_minkowskiPlane`,
  `Papers.arxiv_2104_04274.monge_theorem_eq_radius_alphaPlane`,
  `Papers.arxiv_2104_04274.monge_theorem_eq_radius_alphaPlane_disjoint`,
  `Papers.arxiv_2104_04274.monge_theorem_eq_radius_lpPlane`,
  `Papers.arxiv_2104_04274.monge_theorem_eq_radius_lpPlane_disjoint`: equal-radius limiting
  case of Monge's theorem where two circles have equal radius, their two external common tangent
  lines are parallel to the line of centers, and the line through the remaining two external
  centers of similitude has the exact same direction.

## Source correspondence

* `bjourdoc.tex` (`arXiv:2104.04274v1`), Abstract & Section 1:
  - Line 84 (Abstract): pairwise non-inclusion hypothesis ("none of which is completely inside one
    of the others") (`monge_theorem_alphaPlane_not_subset`, `monge_theorem_lpPlane_not_subset`).
  - Lines 163–168 (Section 1): equal-radius limiting case where two external tangents are
    parallel and the line through the other two external similitude centers takes the same
    direction (`direction_lineSpan_externalSimilitudeCenters_eq_radius`,
    `monge_theorem_eq_radius_minkowskiPlane`, `monge_theorem_eq_radius_alphaPlane`,
    `monge_theorem_eq_radius_lpPlane`).
* `bjourdoc.tex` (`arXiv:2104.04274v1`), Section 2:
  - Lines 229–247: coordinates of the pairwise external tangent intersections $P_{12}$, $P_{13}$,
    and $P_{23}$ and incidence with the center lines $l_{M_i M_j}$
    (`coords_externalSimilitudeCenter`, `lpPlane_externalSimilitudeCenter_apply`,
    `alphaPlane_externalTangents_inter`, `lpPlane_externalTangents_inter`, `MongeConclusion`).
  - Lines 247–263: slope-intercept equation of the line through $P_{12}, P_{13}, P_{23}$ and
    collinearity along the axis of similitude / Monge line (`collinear_externalSimilitudeCenters`,
    `monge_slope_intercept_eq`).
  - Lines 264–299 (Theorem 2.1): main Monge theorem for $\alpha$-circles and $\ell_p$-circles and
    the $3 \times 3$ determinant equation of the Monge line (`mongeXMatrix`, `mongeYMatrix`,
    `mongeConstMatrix`, `mongeLineEquation`, `mongeAffineSubspace`, `monge_theorem_alphaPlane`,
    `monge_theorem_lpPlane`).

## Formalization Notes

Two statement-level boundary conditions and a constant-term sign discrepancy in Section 2 of
`arXiv:2104.04274v1` (`bjourdoc.tex`) are made explicit here:

1. **Vertical Monge lines and constant-term sign in the slope-intercept display (lines 250–258)**:
   Dividing by $x_1(r_2 - r_3) - x_2(r_1 - r_3) + x_3(r_1 - r_2)$ requires that determinant to be
   nonzero; three pairwise disjoint circles of distinct positive radii with non-collinear centers
   can determine a vertical Monge line. In addition, consistent with $-\det(x; y; r)$ in
   Theorem 2.1 (lines 290–296), the constant fraction in the slope-intercept formula carries a
   minus sign rather than a plus sign (`monge_slope_intercept_eq`).
2. **Coincident similitude centers in the determinant Monge-line equation (Theorem 2.1, lines
   275–297)**: When three pairwise disjoint circles of distinct positive radii have collinear
   centers homothetic from a single point, the external similitude centers $P_{12}, P_{13}, P_{23}$
   coincide and all three $3 \times 3$ determinants vanish simultaneously, so the determinant
   equation is satisfied by every point of the plane rather than cutting out a one-dimensional
   line. Theorem `isAffineLine_mongeAffineSubspace_iff` gives the exact non-degeneracy condition
   (which holds automatically whenever the three circle centers are not collinear).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2104_04274

open scoped Papers.arxiv_2104_04274

/-! ### 1. Vector-Space Monge Linear Combination and Collinearity -/

section VectorSpaceMonge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Clearing `(r₁ - r₂)` in `externalSimilitudeCenter M₁ M₂ r₁ r₂` when `r₁ ≠ r₂`. -/
theorem sub_smul_externalSimilitudeCenter {M₁ M₂ : E} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    (r₁ - r₂) • externalSimilitudeCenter M₁ M₂ r₁ r₂ = r₁ • M₂ - r₂ • M₁ := by
  rw [externalSimilitudeCenter_def, smul_inv_smul₀ (sub_ne_zero.mpr hr)]

/-- Fundamental zero-sum linear syzygy among the three external centers of similitude in an
arbitrary real vector space for pairwise distinct radii `r₁, r₂, r₃`. -/
theorem monge_linear_combination (M₁ M₂ M₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) :
    (r₃ * (r₁ - r₂)) • externalSimilitudeCenter M₁ M₂ r₁ r₂ -
      (r₂ * (r₁ - r₃)) • externalSimilitudeCenter M₁ M₃ r₁ r₃ +
      (r₁ * (r₂ - r₃)) • externalSimilitudeCenter M₂ M₃ r₂ r₃ = 0 := by
  rw [mul_smul, sub_smul_externalSimilitudeCenter hr₁₂,
    mul_smul, sub_smul_externalSimilitudeCenter hr₁₃,
    mul_smul, sub_smul_externalSimilitudeCenter hr₂₃]
  simp only [smul_sub, smul_smul]
  rw [mul_comm r₃ r₁, mul_comm r₃ r₂, mul_comm r₂ r₁]
  abel

/-- Affine difference relation among the three external centers of similitude in an arbitrary real
vector space for pairwise distinct radii `r₁, r₂, r₃`. -/
theorem externalSimilitudeCenter_sub_collinear (M₁ M₂ M₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) :
    (r₁ * (r₂ - r₃)) •
        (externalSimilitudeCenter M₂ M₃ r₂ r₃ - externalSimilitudeCenter M₁ M₂ r₁ r₂) =
      (r₂ * (r₁ - r₃)) •
        (externalSimilitudeCenter M₁ M₃ r₁ r₃ - externalSimilitudeCenter M₁ M₂ r₁ r₂) := by
  have hlin := monge_linear_combination M₁ M₂ M₃ hr₁₂ hr₁₃ hr₂₃
  have hcoef : r₂ * (r₁ - r₃) - r₁ * (r₂ - r₃) = r₃ * (r₁ - r₂) := by ring
  rw [smul_sub, smul_sub, ← sub_eq_zero]
  calc
    (r₁ * (r₂ - r₃)) • externalSimilitudeCenter M₂ M₃ r₂ r₃ -
        (r₁ * (r₂ - r₃)) • externalSimilitudeCenter M₁ M₂ r₁ r₂ -
        ((r₂ * (r₁ - r₃)) • externalSimilitudeCenter M₁ M₃ r₁ r₃ -
          (r₂ * (r₁ - r₃)) • externalSimilitudeCenter M₁ M₂ r₁ r₂)
      = ((r₂ * (r₁ - r₃) - r₁ * (r₂ - r₃)) • externalSimilitudeCenter M₁ M₂ r₁ r₂) -
          (r₂ * (r₁ - r₃)) • externalSimilitudeCenter M₁ M₃ r₁ r₃ +
          (r₁ * (r₂ - r₃)) • externalSimilitudeCenter M₂ M₃ r₂ r₃ := by
        rw [sub_smul]; abel
    _ = 0 := by rw [hcoef]; exact hlin

/-- When `r₁ ≠ 0` and `r₁, r₂, r₃` are pairwise distinct, `externalSimilitudeCenter M₂ M₃ r₂ r₃`
lies in the affine span of the first two similitude centers. -/
theorem externalSimilitudeCenter_mem_lineSpan_centers (M₁ M₂ M₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) :
    externalSimilitudeCenter M₂ M₃ r₂ r₃ ∈
      line[ℝ, externalSimilitudeCenter M₁ M₂ r₁ r₂, externalSimilitudeCenter M₁ M₃ r₁ r₃] := by
  set P₁₂ := externalSimilitudeCenter M₁ M₂ r₁ r₂
  set P₁₃ := externalSimilitudeCenter M₁ M₃ r₁ r₃
  set P₂₃ := externalSimilitudeCenter M₂ M₃ r₂ r₃
  have hc : r₁ * (r₂ - r₃) ≠ 0 := mul_ne_zero hr₁ (sub_ne_zero.mpr hr₂₃)
  have hrel : (r₁ * (r₂ - r₃)) • (P₂₃ - P₁₂) = (r₂ * (r₁ - r₃)) • (P₁₃ - P₁₂) :=
    externalSimilitudeCenter_sub_collinear M₁ M₂ M₃ hr₁₂ hr₁₃ hr₂₃
  have hline : P₂₃ = AffineMap.lineMap P₁₂ P₁₃ ((r₂ * (r₁ - r₃)) / (r₁ * (r₂ - r₃))) := by
    rw [AffineMap.lineMap_apply_module', ← sub_eq_iff_eq_add]
    calc
      P₂₃ - P₁₂ = (r₁ * (r₂ - r₃))⁻¹ • ((r₁ * (r₂ - r₃)) • (P₂₃ - P₁₂)) :=
        (inv_smul_smul₀ hc _).symm
      _ = (r₁ * (r₂ - r₃))⁻¹ • ((r₂ * (r₁ - r₃)) • (P₁₃ - P₁₂)) := by rw [hrel]
      _ = ((r₂ * (r₁ - r₃)) / (r₁ * (r₂ - r₃))) • (P₁₃ - P₁₂) := by
        rw [smul_smul, div_eq_inv_mul, mul_comm]
  rw [hline]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- Vector-space Monge collinearity: for any centers `M₁, M₂, M₃` in a real vector space and any
pairwise distinct scalars `r₁, r₂, r₃ : ℝ` (with no sign restriction needed), the three external
centers of similitude are collinear. -/
theorem collinear_externalSimilitudeCenters (M₁ M₂ M₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) :
    Collinear ℝ ({externalSimilitudeCenter M₁ M₂ r₁ r₂,
      externalSimilitudeCenter M₁ M₃ r₁ r₃,
      externalSimilitudeCenter M₂ M₃ r₂ r₃} : Set E) := by
  rcases eq_or_ne r₁ 0 with rfl | hr₁
  · set P₁₂ := externalSimilitudeCenter M₁ M₂ 0 r₂
    set P₁₃ := externalSimilitudeCenter M₁ M₃ 0 r₃
    set P₂₃ := externalSimilitudeCenter M₂ M₃ r₂ r₃
    have hc : r₂ * (0 - r₃) ≠ 0 := mul_ne_zero hr₁₂.symm (sub_ne_zero.mpr hr₁₃)
    have hrel : (0 * (r₂ - r₃)) • (P₂₃ - P₁₂) = (r₂ * (0 - r₃)) • (P₁₃ - P₁₂) :=
      externalSimilitudeCenter_sub_collinear M₁ M₂ M₃ hr₁₂ hr₁₃ hr₂₃
    simp only [zero_mul, zero_smul] at hrel
    have heq : P₁₃ = P₁₂ := sub_eq_zero.mp ((smul_eq_zero.mp hrel.symm).resolve_left hc)
    refine (collinear_pair ℝ P₁₂ P₂₃).subset fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | hx | rfl
    · exact Or.inl rfl
    · exact Or.inl (hx.trans heq)
    · exact Or.inr rfl
  · refine (collinear_insert_of_mem_affineSpan_pair
      (externalSimilitudeCenter_mem_lineSpan_centers M₁ M₂ M₃ hr₁ hr₁₂ hr₁₃ hr₂₃)).subset
      fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

/-- Indexed version of `collinear_externalSimilitudeCenters` for `M : Fin 3 → E` and pairwise
distinct `r : Fin 3 → ℝ`. -/
theorem collinear_externalSimilitudeCenters_fin3 (M : Fin 3 → E) {r : Fin 3 → ℝ}
    (hr : Pairwise (fun i j ↦ r i ≠ r j)) :
    Collinear ℝ ({externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1),
      externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2),
      externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2)} : Set E) :=
  collinear_externalSimilitudeCenters (M 0) (M 1) (M 2)
    (hr (by decide)) (hr (by decide)) (hr (by decide))

/-- Explicit displacement identity relating `P₁₃ - P₁₂` to `M₁ - M₃` and `M₂ - M₃`. -/
theorem externalSimilitudeCenter_sub_externalSimilitudeCenter (M₁ M₂ M₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) :
    ((r₁ - r₂) * (r₁ - r₃)) •
        (externalSimilitudeCenter M₁ M₃ r₁ r₃ - externalSimilitudeCenter M₁ M₂ r₁ r₂) =
      r₁ • ((r₂ - r₃) • (M₁ - M₃) - (r₁ - r₃) • (M₂ - M₃)) := by
  have h₁₃ := sub_smul_externalSimilitudeCenter hr₁₃ (M₁ := M₁) (M₂ := M₃)
  have h₁₂ := sub_smul_externalSimilitudeCenter hr₁₂ (M₁ := M₁) (M₂ := M₂)
  calc
    ((r₁ - r₂) * (r₁ - r₃)) •
        (externalSimilitudeCenter M₁ M₃ r₁ r₃ - externalSimilitudeCenter M₁ M₂ r₁ r₂)
      = (r₁ - r₂) • ((r₁ - r₃) • externalSimilitudeCenter M₁ M₃ r₁ r₃) -
          (r₁ - r₃) • ((r₁ - r₂) • externalSimilitudeCenter M₁ M₂ r₁ r₂) := by
        rw [smul_sub, mul_smul, mul_comm (r₁ - r₂) (r₁ - r₃), mul_smul]
    _ = (r₁ - r₂) • (r₁ • M₃ - r₃ • M₁) - (r₁ - r₃) • (r₁ • M₂ - r₂ • M₁) := by rw [h₁₃, h₁₂]
    _ = ((r₁ - r₃) * r₂ - (r₁ - r₂) * r₃) • M₁ - ((r₁ - r₃) * r₁) • M₂ +
          ((r₁ - r₂) * r₁) • M₃ := by simp only [smul_sub, smul_smul, sub_smul]; abel
    _ = (r₁ * (r₂ - r₃)) • M₁ - (r₁ * (r₁ - r₃)) • M₂ + (r₁ * (r₁ - r₂)) • M₃ := by
        have c1 : (r₁ - r₃) * r₂ - (r₁ - r₂) * r₃ = r₁ * (r₂ - r₃) := by ring
        have c2 : (r₁ - r₃) * r₁ = r₁ * (r₁ - r₃) := by ring
        have c3 : (r₁ - r₂) * r₁ = r₁ * (r₁ - r₂) := by ring
        rw [c1, c2, c3]
    _ = r₁ • ((r₂ - r₃) • (M₁ - M₃) - (r₁ - r₃) • (M₂ - M₃)) := by
        have c3 : r₁ * (r₁ - r₂) = r₁ * (r₁ - r₃) - r₁ * (r₂ - r₃) := by ring
        rw [c3, sub_smul]; simp only [smul_sub, smul_smul]; abel

/-- Dichotomy for nonzero pairwise distinct radii: the three external centers of similitude either
all coincide at a single point or are pairwise distinct. -/
theorem externalSimilitudeCenters_all_eq_or_pairwise_ne (M₁ M₂ M₃ : E) {r₁ r₂ r₃ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0)
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) :
    (externalSimilitudeCenter M₁ M₂ r₁ r₂ = externalSimilitudeCenter M₁ M₃ r₁ r₃ ∧
      externalSimilitudeCenter M₁ M₃ r₁ r₃ = externalSimilitudeCenter M₂ M₃ r₂ r₃) ∨
    (externalSimilitudeCenter M₁ M₂ r₁ r₂ ≠ externalSimilitudeCenter M₁ M₃ r₁ r₃ ∧
      externalSimilitudeCenter M₁ M₂ r₁ r₂ ≠ externalSimilitudeCenter M₂ M₃ r₂ r₃ ∧
      externalSimilitudeCenter M₁ M₃ r₁ r₃ ≠ externalSimilitudeCenter M₂ M₃ r₂ r₃) := by
  set P₁₂ := externalSimilitudeCenter M₁ M₂ r₁ r₂
  set P₁₃ := externalSimilitudeCenter M₁ M₃ r₁ r₃
  set P₂₃ := externalSimilitudeCenter M₂ M₃ r₂ r₃
  have hrel : (r₁ * (r₂ - r₃)) • (P₂₃ - P₁₂) = (r₂ * (r₁ - r₃)) • (P₁₃ - P₁₂) :=
    externalSimilitudeCenter_sub_collinear M₁ M₂ M₃ hr₁₂ hr₁₃ hr₂₃
  have hc₁ : r₁ * (r₂ - r₃) ≠ 0 := mul_ne_zero hr₁ (sub_ne_zero.mpr hr₂₃)
  have hc₂ : r₂ * (r₁ - r₃) ≠ 0 := mul_ne_zero hr₂ (sub_ne_zero.mpr hr₁₃)
  have hc₃ : r₃ * (r₁ - r₂) ≠ 0 := mul_ne_zero hr₃ (sub_ne_zero.mpr hr₁₂)
  rcases eq_or_ne P₁₂ P₁₃ with h₁₂ | h₁₂
  · left
    rw [← h₁₂, sub_self, smul_zero] at hrel
    exact ⟨h₁₂, h₁₂.symm.trans (sub_eq_zero.mp ((smul_eq_zero.mp hrel).resolve_left hc₁)).symm⟩
  · right
    refine ⟨h₁₂, fun h₂₃ ↦ h₁₂ ?_, fun h₁₃₂₃ ↦ h₁₂ ?_⟩
    · rw [← h₂₃, sub_self, smul_zero] at hrel
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hrel.symm).resolve_left hc₂)).symm
    · rw [← h₁₃₂₃] at hrel
      have hdiff : (r₁ * (r₂ - r₃) - r₂ * (r₁ - r₃)) • (P₁₃ - P₁₂) = 0 := by
        rw [sub_smul, hrel, sub_self]
      have hcoef : r₁ * (r₂ - r₃) - r₂ * (r₁ - r₃) = -(r₃ * (r₁ - r₂)) := by ring
      rw [hcoef] at hdiff
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (neg_ne_zero.mpr hc₃))).symm

/-- Any affine line containing two distinct points `A ≠ B` equals `line[ℝ, A, B]`. -/
theorem eq_lineSpan_of_isAffineLine_mem_pair {L : AffineSubspace ℝ E} {A B : E}
    (hL : IsAffineLine L) (hAB : A ≠ B) (hA : A ∈ L) (hB : B ∈ L) :
    L = line[ℝ, A, B] := by
  have hle : line[ℝ, A, B] ≤ L := affineSpan_le.mpr fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have : FiniteDimensional ℝ L.direction :=
    .of_finrank_pos (by rw [hL.finrank_direction]; omega)
  have hdir_eq : (line[ℝ, A, B]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
      ((isAffineLine_lineSpan hAB).finrank_direction.trans hL.finrank_direction.symm)
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ A B) hA).mpr hdir_eq).symm

/-- In any nontrivial real vector space, for any pairwise distinct scalars `r₁, r₂, r₃`, there
exists an affine line containing all three external centers of similitude. -/
theorem exists_isAffineLine_externalSimilitudeCenters [Nontrivial E] (M₁ M₂ M₃ : E)
    {r₁ r₂ r₃ : ℝ} (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) :
    ∃ L : AffineSubspace ℝ E, IsAffineLine L ∧
      externalSimilitudeCenter M₁ M₂ r₁ r₂ ∈ L ∧
      externalSimilitudeCenter M₁ M₃ r₁ r₃ ∈ L ∧
      externalSimilitudeCenter M₂ M₃ r₂ r₃ ∈ L := by
  set P₁₂ := externalSimilitudeCenter M₁ M₂ r₁ r₂
  set P₁₃ := externalSimilitudeCenter M₁ M₃ r₁ r₃
  set P₂₃ := externalSimilitudeCenter M₂ M₃ r₂ r₃
  rcases ne_or_eq P₁₂ P₁₃ with hne₁₃ | heq₁₃
  · have hr₁ : r₁ ≠ 0 := by
      rintro rfl
      have hc : r₂ * (0 - r₃) ≠ 0 := mul_ne_zero hr₁₂.symm (sub_ne_zero.mpr hr₁₃)
      have hrel := externalSimilitudeCenter_sub_collinear M₁ M₂ M₃ hr₁₂ hr₁₃ hr₂₃
      simp only [zero_mul, zero_smul] at hrel
      exact hne₁₃ (sub_eq_zero.mp ((smul_eq_zero.mp hrel.symm).resolve_left hc)).symm
    exact ⟨line[ℝ, P₁₂, P₁₃], isAffineLine_lineSpan hne₁₃,
      left_mem_affineSpan_pair ℝ P₁₂ P₁₃, right_mem_affineSpan_pair ℝ P₁₂ P₁₃,
      externalSimilitudeCenter_mem_lineSpan_centers M₁ M₂ M₃ hr₁ hr₁₂ hr₁₃ hr₂₃⟩
  · rcases ne_or_eq P₁₂ P₂₃ with hne₂₃ | heq₂₃
    · exact ⟨line[ℝ, P₁₂, P₂₃], isAffineLine_lineSpan hne₂₃,
        left_mem_affineSpan_pair ℝ P₁₂ P₂₃, heq₁₃ ▸ left_mem_affineSpan_pair ℝ P₁₂ P₂₃,
        right_mem_affineSpan_pair ℝ P₁₂ P₂₃⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hne_v : P₁₂ ≠ P₁₂ + v := fun h ↦ hv (by simpa using sub_eq_zero.mpr h.symm)
      exact ⟨line[ℝ, P₁₂, P₁₂ + v], isAffineLine_lineSpan hne_v,
        left_mem_affineSpan_pair ℝ P₁₂ (P₁₂ + v),
        heq₁₃ ▸ left_mem_affineSpan_pair ℝ P₁₂ (P₁₂ + v),
        heq₂₃ ▸ left_mem_affineSpan_pair ℝ P₁₂ (P₁₂ + v)⟩

end VectorSpaceMonge

/-! ### 2. Planar Coordinate Formulas and $3 \times 3$ Monge Determinants -/

section PlanarDeterminants

private theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-- Coordinate formula `(r₁ * coord M₂ k - r₂ * coord M₁ k) / (r₁ - r₂)` for
`externalSimilitudeCenter` under any linear map `coord : E →ₗ[ℝ] (Fin 2 → ℝ)`. -/
theorem coord_externalSimilitudeCenter_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E →ₗ[ℝ] (Fin 2 → ℝ)) (M₁ M₂ : E) (r₁ r₂ : ℝ) (k : Fin 2) :
    coord (externalSimilitudeCenter M₁ M₂ r₁ r₂) k =
      (r₁ * coord M₂ k - r₂ * coord M₁ k) / (r₁ - r₂) :=
  apply_externalSimilitudeCenter ((LinearMap.proj k).comp coord) M₁ M₂ r₁ r₂

/-- Coordinate evaluation of `externalSimilitudeCenter` on `Fin 2 → ℝ`. -/
@[simp, grind =]
theorem externalSimilitudeCenter_apply (M₁ M₂ : Fin 2 → ℝ) (r₁ r₂ : ℝ) (k : Fin 2) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ k = (r₁ * M₂ k - r₂ * M₁ k) / (r₁ - r₂) :=
  coord_externalSimilitudeCenter_apply LinearMap.id M₁ M₂ r₁ r₂ k

/-- Evaluation of `externalSimilitudeCenter` on `planePoint` constructors. -/
theorem externalSimilitudeCenter_planePoint (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    externalSimilitudeCenter (planePoint x₁ y₁) (planePoint x₂ y₂) r₁ r₂ =
      planePoint ((r₁ * x₂ - r₂ * x₁) / (r₁ - r₂)) ((r₁ * y₂ - r₂ * y₁) / (r₁ - r₂)) := by
  ext k; fin_cases k <;> simp

/-- Coordinate evaluation of `externalSimilitudeCenter` on `AlphaPlane α`. -/
@[simp, grind =]
theorem coords_externalSimilitudeCenter {α : ℝ} (M₁ M₂ : AlphaPlane α) (r₁ r₂ : ℝ) (k : Fin 2) :
    (externalSimilitudeCenter M₁ M₂ r₁ r₂).coords k =
      (r₁ * M₂.coords k - r₂ * M₁.coords k) / (r₁ - r₂) :=
  coord_externalSimilitudeCenter_apply (alphaCoordLinearEquiv α).toLinearMap M₁ M₂ r₁ r₂ k

/-- Point constructor formula for `externalSimilitudeCenter` in `AlphaPlane α`. -/
theorem externalSimilitudeCenter_eq_alphaPoint {α : ℝ} (M₁ M₂ : AlphaPlane α) (r₁ r₂ : ℝ) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ =
      alphaPoint α ((r₁ * M₂.coords 0 - r₂ * M₁.coords 0) / (r₁ - r₂))
        ((r₁ * M₂.coords 1 - r₂ * M₁.coords 1) / (r₁ - r₂)) := by
  ext k; fin_cases k <;> simp

/-- Evaluation of `externalSimilitudeCenter` on `alphaPoint` constructors. -/
theorem externalSimilitudeCenter_alphaPoint (α x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    externalSimilitudeCenter (alphaPoint α x₁ y₁) (alphaPoint α x₂ y₂) r₁ r₂ =
      alphaPoint α ((r₁ * x₂ - r₂ * x₁) / (r₁ - r₂)) ((r₁ * y₂ - r₂ * y₁) / (r₁ - r₂)) := by
  rw [externalSimilitudeCenter_eq_alphaPoint]; simp

/-- Coordinate evaluation of `externalSimilitudeCenter` on `LpPlane p`. -/
@[simp, grind =]
theorem lpPlane_externalSimilitudeCenter_apply {p : ℝ≥0∞} (M₁ M₂ : LpPlane p) (r₁ r₂ : ℝ)
    (k : Fin 2) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ k = (r₁ * M₂ k - r₂ * M₁ k) / (r₁ - r₂) :=
  coord_externalSimilitudeCenter_apply (lpCoordLinearEquiv p 2).toLinearMap M₁ M₂ r₁ r₂ k

/-- Point constructor formula for `externalSimilitudeCenter` in `LpPlane p`. -/
theorem externalSimilitudeCenter_eq_lpPoint {p : ℝ≥0∞} (M₁ M₂ : LpPlane p) (r₁ r₂ : ℝ) :
    externalSimilitudeCenter M₁ M₂ r₁ r₂ =
      lpPoint p ((r₁ * M₂ 0 - r₂ * M₁ 0) / (r₁ - r₂))
        ((r₁ * M₂ 1 - r₂ * M₁ 1) / (r₁ - r₂)) := by
  ext k; fin_cases k <;> simp

/-- Evaluation of `externalSimilitudeCenter` on `lpPoint` constructors. -/
theorem externalSimilitudeCenter_lpPoint (p : ℝ≥0∞) (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    externalSimilitudeCenter (lpPoint p x₁ y₁) (lpPoint p x₂ y₂) r₁ r₂ =
      lpPoint p ((r₁ * x₂ - r₂ * x₁) / (r₁ - r₂)) ((r₁ * y₂ - r₂ * y₁) / (r₁ - r₂)) := by
  rw [externalSimilitudeCenter_eq_lpPoint]; simp

/-- The $3 \times 3$ matrix with rows $(x_1, x_2, x_3)$, $(r_1, r_2, r_3)$, and $(1, 1, 1)$
multiplying $y$ in the determinant equation of the Monge line. -/
def mongeXMatrix (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun row col ↦ match row with | 0 => M col 0 | 1 => r col | 2 => 1

/-- Unfolding equation for `mongeXMatrix`. -/
theorem mongeXMatrix_def (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    mongeXMatrix M r =
      Matrix.of fun row col ↦ match row with | 0 => M col 0 | 1 => r col | 2 => 1 := by rfl

/-- Zeroth row of `mongeXMatrix`. -/
@[simp, grind =]
theorem mongeXMatrix_apply_zero (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeXMatrix M r 0 col = M col 0 := by rfl

/-- First row of `mongeXMatrix`. -/
@[simp, grind =]
theorem mongeXMatrix_apply_one (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeXMatrix M r 1 col = r col := by rfl

/-- Second row of `mongeXMatrix`. -/
@[simp, grind =]
theorem mongeXMatrix_apply_two (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeXMatrix M r 2 col = 1 := by rfl

/-- The $3 \times 3$ matrix with rows $(y_1, y_2, y_3)$, $(r_1, r_2, r_3)$, and $(1, 1, 1)$
multiplying $x$ in the determinant equation of the Monge line. -/
def mongeYMatrix (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun row col ↦ match row with | 0 => M col 1 | 1 => r col | 2 => 1

/-- Unfolding equation for `mongeYMatrix`. -/
theorem mongeYMatrix_def (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    mongeYMatrix M r =
      Matrix.of fun row col ↦ match row with | 0 => M col 1 | 1 => r col | 2 => 1 := by rfl

/-- Zeroth row of `mongeYMatrix`. -/
@[simp, grind =]
theorem mongeYMatrix_apply_zero (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeYMatrix M r 0 col = M col 1 := by rfl

/-- First row of `mongeYMatrix`. -/
@[simp, grind =]
theorem mongeYMatrix_apply_one (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeYMatrix M r 1 col = r col := by rfl

/-- Second row of `mongeYMatrix`. -/
@[simp, grind =]
theorem mongeYMatrix_apply_two (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeYMatrix M r 2 col = 1 := by rfl

/-- The $3 \times 3$ constant-term matrix with rows $(x_1, x_2, x_3)$, $(y_1, y_2, y_3)$, and
$(r_1, r_2, r_3)$ in the determinant equation of the Monge line. -/
def mongeConstMatrix (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun row col ↦ match row with | 0 => M col 0 | 1 => M col 1 | 2 => r col

/-- Unfolding equation for `mongeConstMatrix`. -/
theorem mongeConstMatrix_def (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    mongeConstMatrix M r =
      Matrix.of fun row col ↦ match row with | 0 => M col 0 | 1 => M col 1 | 2 => r col := by rfl

/-- Zeroth row of `mongeConstMatrix`. -/
@[simp, grind =]
theorem mongeConstMatrix_apply_zero (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeConstMatrix M r 0 col = M col 0 := by rfl

/-- First row of `mongeConstMatrix`. -/
@[simp, grind =]
theorem mongeConstMatrix_apply_one (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeConstMatrix M r 1 col = M col 1 := by rfl

/-- Second row of `mongeConstMatrix`. -/
@[simp, grind =]
theorem mongeConstMatrix_apply_two (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (col : Fin 3) :
    mongeConstMatrix M r 2 col = r col := by rfl

/-- Explicit polynomial expansion of `(mongeXMatrix M r).det`. -/
theorem det_mongeXMatrix (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    (mongeXMatrix M r).det =
      M 0 0 * (r 1 - r 2) - M 1 0 * (r 0 - r 2) + M 2 0 * (r 0 - r 1) := by
  rw [Matrix.det_fin_three]
  simp only [mongeXMatrix_apply_zero, mongeXMatrix_apply_one, mongeXMatrix_apply_two]; ring

/-- Explicit polynomial expansion of `(mongeYMatrix M r).det`. -/
theorem det_mongeYMatrix (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    (mongeYMatrix M r).det =
      M 0 1 * (r 1 - r 2) - M 1 1 * (r 0 - r 2) + M 2 1 * (r 0 - r 1) := by
  rw [Matrix.det_fin_three]
  simp only [mongeYMatrix_apply_zero, mongeYMatrix_apply_one, mongeYMatrix_apply_two]; ring

/-- Explicit polynomial expansion of `(mongeConstMatrix M r).det`. -/
theorem det_mongeConstMatrix (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) :
    (mongeConstMatrix M r).det =
      r 0 * (M 1 0 * M 2 1 - M 2 0 * M 1 1) -
        r 1 * (M 0 0 * M 2 1 - M 2 0 * M 0 1) +
        r 2 * (M 0 0 * M 1 1 - M 1 0 * M 0 1) := by
  rw [Matrix.det_fin_three]
  simp only [mongeConstMatrix_apply_zero, mongeConstMatrix_apply_one, mongeConstMatrix_apply_two]
  ring

/-- The planar determinant Monge-line equation
$\det(x; r; 1)\, y = \det(y; r; 1)\, x - \det(x; y; r)$ for a point $P = (x, y)$ in
`Fin 2 → ℝ`. -/
def mongeLineEquation (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (P : Fin 2 → ℝ) : Prop :=
  (mongeXMatrix M r).det * P 1 = (mongeYMatrix M r).det * P 0 - (mongeConstMatrix M r).det

/-- Unfolding characterization of `mongeLineEquation`. -/
theorem mongeLineEquation_def (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ) (P : Fin 2 → ℝ) :
    mongeLineEquation M r P ↔
      (mongeXMatrix M r).det * P 1 =
        (mongeYMatrix M r).det * P 0 - (mongeConstMatrix M r).det := by rfl

/-- Every external center of similitude `externalSimilitudeCenter (M i) (M j) (r i) (r j)` with
`r i ≠ r j` satisfies `mongeLineEquation M r`. -/
theorem mongeLineEquation_externalSimilitudeCenter (M : Fin 3 → Fin 2 → ℝ) (r : Fin 3 → ℝ)
    (i j : Fin 3) (hr : r i ≠ r j) :
    mongeLineEquation M r (externalSimilitudeCenter (M i) (M j) (r i) (r j)) := by
  rw [mongeLineEquation_def, det_mongeXMatrix, det_mongeYMatrix, det_mongeConstMatrix,
    externalSimilitudeCenter_apply, externalSimilitudeCenter_apply]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact absurd rfl hr
  · have hsub : r 0 - r 1 ≠ 0 := sub_ne_zero.mpr hr; field_simp [hsub]; ring
  · have hsub : r 0 - r 2 ≠ 0 := sub_ne_zero.mpr hr; field_simp [hsub]; ring
  · have hsub : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr hr; field_simp [hsub]; ring
  · exact absurd rfl hr
  · have hsub : r 1 - r 2 ≠ 0 := sub_ne_zero.mpr hr; field_simp [hsub]; ring
  · have hsub : r 2 - r 0 ≠ 0 := sub_ne_zero.mpr hr; field_simp [hsub]; ring
  · have hsub : r 2 - r 1 ≠ 0 := sub_ne_zero.mpr hr; field_simp [hsub]; ring
  · exact absurd rfl hr

private noncomputable def mongeLinearForm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) : E →ₗ[ℝ] ℝ where
  toFun P :=
    (mongeXMatrix (fun i ↦ coord (M i)) r).det * coord P 1 -
      (mongeYMatrix (fun i ↦ coord (M i)) r).det * coord P 0
  map_add' P Q := by simp only [map_add, Pi.add_apply]; ring
  map_smul' c P := by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The affine subspace of a coordinated 2D real vector space `E` cut out by the determinant
Monge-line equation `mongeLineEquation (fun i ↦ coord (M i)) r (coord P)`. -/
noncomputable def mongeAffineSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) : AffineSubspace ℝ E :=
  (AffineSubspace.mk' (-(mongeConstMatrix (fun i ↦ coord (M i)) r).det)
    (⊥ : Submodule ℝ ℝ)).comap (mongeLinearForm coord M r).toAffineMap

/-- Membership in `mongeAffineSubspace` is equivalent to `mongeLineEquation` in coordinates. -/
@[simp, grind =]
theorem mem_mongeAffineSubspace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) (P : E) :
    P ∈ mongeAffineSubspace coord M r ↔
      mongeLineEquation (fun i ↦ coord (M i)) r (coord P) := by
  simp only [mongeAffineSubspace, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap,
    AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot, mongeLinearForm, LinearMap.coe_mk,
    AddHom.coe_mk, mongeLineEquation_def]
  constructor <;> intro h <;> linarith

/-- Underlying point set of `mongeAffineSubspace coord M r`. -/
theorem coe_mongeAffineSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) :
    (mongeAffineSubspace coord M r : Set E) =
      { P : E | mongeLineEquation (fun i ↦ coord (M i)) r (coord P) } := by
  ext P; exact mem_mongeAffineSubspace_iff coord M r P

/-- Every pairwise external similitude center `externalSimilitudeCenter (M i) (M j) (r i) (r j)`
with `r i ≠ r j` lies in `mongeAffineSubspace coord M r`. -/
theorem externalSimilitudeCenter_mem_mongeAffineSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ)
    (i j : Fin 3) (hr : r i ≠ r j) :
    externalSimilitudeCenter (M i) (M j) (r i) (r j) ∈ mongeAffineSubspace coord M r := by
  rw [mem_mongeAffineSubspace_iff]
  have hmap := map_externalSimilitudeCenter coord.toLinearMap (M i) (M j) (r i) (r j)
  simp only [LinearEquiv.coe_coe] at hmap
  rw [hmap]
  exact mongeLineEquation_externalSimilitudeCenter (fun k ↦ coord (M k)) r i j hr

private theorem mongeAffineSubspace_eq_mk'_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) {P₀ : E}
    (hP₀ : P₀ ∈ mongeAffineSubspace coord M r) :
    mongeAffineSubspace coord M r =
      AffineSubspace.mk' P₀ (LinearMap.ker (mongeLinearForm coord M r)) := by
  rw [← SetLike.coe_set_eq]; ext P
  simp only [SetLike.mem_coe, mem_mongeAffineSubspace_iff, mongeLineEquation_def,
    AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero,
    mongeLinearForm, LinearMap.coe_mk, AddHom.coe_mk] at hP₀ ⊢
  constructor <;> intro h <;> linarith

/-- Exact non-degeneracy characterization: `mongeAffineSubspace coord M r` is a one-dimensional
affine line if and only if at least one of `(mongeXMatrix ...).det` or `(mongeYMatrix ...).det`
is nonzero. -/
theorem isAffineLine_mongeAffineSubspace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) :
    IsAffineLine (mongeAffineSubspace coord M r) ↔
      (mongeXMatrix (fun i ↦ coord (M i)) r).det ≠ 0 ∨
        (mongeYMatrix (fun i ↦ coord (M i)) r).det ≠ 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.equiv coord.symm
  have hdim : Module.finrank ℝ E = 2 := by
    rw [LinearEquiv.finrank_eq coord, Module.finrank_fin_fun]
  set dx := (mongeXMatrix (fun i ↦ coord (M i)) r).det
  set dy := (mongeYMatrix (fun i ↦ coord (M i)) r).det
  set dc := (mongeConstMatrix (fun i ↦ coord (M i)) r).det
  constructor
  · intro hL
    by_contra hboth
    push Not at hboth
    obtain ⟨hdx, hdy⟩ := hboth
    obtain ⟨P₀, hP₀⟩ := hL.nonempty
    have hform_zero : mongeLinearForm coord M r = 0 := by
      ext P; change dx * coord P 1 - dy * coord P 0 = 0; rw [hdx, hdy]; ring
    have h1 := hL.finrank_direction
    rw [mongeAffineSubspace_eq_mk'_of_mem coord M r hP₀, AffineSubspace.direction_mk',
      hform_zero, LinearMap.ker_zero, finrank_top, hdim] at h1
    omega
  · intro hor
    have hform_ne : mongeLinearForm coord M r ≠ 0 := by
      rcases hor with hdx | hdy
      · intro h0
        have heval : mongeLinearForm coord M r (coord.symm (planePoint 0 1)) = 0 :=
          congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f (coord.symm (planePoint 0 1))) h0
        simp only [mongeLinearForm, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
          planePoint_zero, planePoint_one, mul_one, mul_zero, sub_zero] at heval
        exact hdx heval
      · intro h0
        have heval : mongeLinearForm coord M r (coord.symm (planePoint 1 0)) = 0 :=
          congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f (coord.symm (planePoint 1 0))) h0
        simp only [mongeLinearForm, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
          planePoint_zero, planePoint_one, mul_zero, mul_one, zero_sub, neg_eq_zero] at heval
        exact hdy heval
    have hex_mem : ∃ P₀ : E, P₀ ∈ mongeAffineSubspace coord M r := by
      rcases hor with hdx | hdy
      · refine ⟨coord.symm (planePoint 0 (-dc / dx)), ?_⟩
        rw [mem_mongeAffineSubspace_iff, mongeLineEquation_def, LinearEquiv.apply_symm_apply,
          planePoint_zero, planePoint_one]
        change dx * (-dc / dx) = dy * 0 - dc; rw [mul_div_cancel₀ (-dc) hdx]; ring
      · refine ⟨coord.symm (planePoint (dc / dy) 0), ?_⟩
        rw [mem_mongeAffineSubspace_iff, mongeLineEquation_def, LinearEquiv.apply_symm_apply,
          planePoint_zero, planePoint_one]
        change dx * 0 = dy * (dc / dy) - dc; rw [mul_div_cancel₀ dc hdy]; ring
    obtain ⟨P₀, hP₀⟩ := hex_mem
    rw [mongeAffineSubspace_eq_mk'_of_mem coord M r hP₀, isAffineLine_mk']
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hform_ne; omega

/-- Coordinates of `(r 1 - r 2) • (M 0 - M 2) - (r 0 - r 2) • (M 1 - M 2)` equal the two
determinants `(mongeXMatrix ...).det` and `(mongeYMatrix ...).det`. -/
theorem coord_mongeDirectionVector {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E →ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) :
    coord ((r 1 - r 2) • (M 0 - M 2) - (r 0 - r 2) • (M 1 - M 2)) 0 =
      (mongeXMatrix (fun i ↦ coord (M i)) r).det ∧
    coord ((r 1 - r 2) • (M 0 - M 2) - (r 0 - r 2) • (M 1 - M 2)) 1 =
      (mongeYMatrix (fun i ↦ coord (M i)) r).det := by
  rw [det_mongeXMatrix, det_mongeYMatrix]
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring⟩

/-- Vector-difference characterization of non-degeneracy of `mongeAffineSubspace coord M r`. -/
theorem isAffineLine_mongeAffineSubspace_iff_centers_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) :
    IsAffineLine (mongeAffineSubspace coord M r) ↔
      (r 1 - r 2) • (M 0 - M 2) ≠ (r 0 - r 2) • (M 1 - M 2) := by
  rw [isAffineLine_mongeAffineSubspace_iff]
  obtain ⟨h0, h1⟩ := coord_mongeDirectionVector coord.toLinearMap M r
  simp only [LinearEquiv.coe_coe] at h0 h1
  rw [← h0, ← h1, ← sub_ne_zero (a := (r 1 - r 2) • (M 0 - M 2))]
  set v : E := (r 1 - r 2) • (M 0 - M 2) - (r 0 - r 2) • (M 1 - M 2)
  change coord v 0 ≠ 0 ∨ coord v 1 ≠ 0 ↔ v ≠ 0
  refine ⟨fun hor hv ↦ by simp [hv] at hor, fun hv ↦ ?_⟩
  by_contra hboth; push Not at hboth
  exact hv (coord.injective (by ext k; fin_cases k <;> simp [hboth.1, hboth.2]))

/-- When `r 0 ≠ 0`, `r 0 ≠ r 1`, and `r 0 ≠ r 2`, `mongeAffineSubspace coord M r` is an affine
line if and only if the first two external centers of similitude `P₀₁` and `P₀₂` are distinct. -/
theorem isAffineLine_mongeAffineSubspace_iff_similitudeCenters_ne {E : Type*} [AddCommGroup E]
    [Module ℝ E] (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) {r : Fin 3 → ℝ}
    (hr₀ : r 0 ≠ 0) (hr₀₁ : r 0 ≠ r 1) (hr₀₂ : r 0 ≠ r 2) :
    IsAffineLine (mongeAffineSubspace coord M r) ↔
      externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) ≠
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) := by
  rw [isAffineLine_mongeAffineSubspace_iff_centers_sub]
  have hrel := externalSimilitudeCenter_sub_externalSimilitudeCenter (M 0) (M 1) (M 2) hr₀₁ hr₀₂
  have hc : (r 0 - r 1) * (r 0 - r 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hr₀₁) (sub_ne_zero.mpr hr₀₂)
  refine ⟨fun hne heq ↦ ?_, fun hne heq ↦ ?_⟩
  · rw [heq, sub_self, smul_zero] at hrel
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hrel.symm).resolve_left hr₀))
  · rw [sub_eq_zero.mpr heq, smul_zero] at hrel
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hrel).resolve_left hc)).symm

/-- For three positive pairwise distinct radii, `mongeAffineSubspace coord M r` is an affine line
if and only if the three external centers of similitude do not all coincide at a single point. -/
theorem isAffineLine_mongeAffineSubspace_iff_not_all_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) {r : Fin 3 → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr : Pairwise (fun i j ↦ r i ≠ r j)) :
    IsAffineLine (mongeAffineSubspace coord M r) ↔
      ¬ (externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) =
          externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) ∧
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) =
          externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2)) := by
  rw [isAffineLine_mongeAffineSubspace_iff_similitudeCenters_ne coord M (hr_pos 0).ne'
    (hr (by decide)) (hr (by decide))]
  rcases externalSimilitudeCenters_all_eq_or_pairwise_ne (M 0) (M 1) (M 2)
    (hr_pos 0).ne' (hr_pos 1).ne' (hr_pos 2).ne'
    (hr (by decide)) (hr (by decide)) (hr (by decide)) with hall | hne
  · exact ⟨fun h ↦ absurd hall.1 h, fun h ↦ absurd hall h⟩
  · exact ⟨fun _ hall ↦ hne.1 hall.1, fun _ ↦ hne.1⟩

/-- If the three circle centers `M 0, M 1, M 2` are not collinear and `r 1 ≠ r 2`, then
`mongeAffineSubspace coord M r` is automatically an affine line. -/
theorem isAffineLine_mongeAffineSubspace_of_not_collinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) {M : Fin 3 → E} {r : Fin 3 → ℝ}
    (hr₁₂ : r 1 ≠ r 2) (hM : ¬ Collinear ℝ (Set.range M)) :
    IsAffineLine (mongeAffineSubspace coord M r) := by
  rw [isAffineLine_mongeAffineSubspace_iff_centers_sub]
  intro heq; apply hM
  have hsub : r 1 - r 2 ≠ 0 := sub_ne_zero.mpr hr₁₂
  have hM0 : M 0 = AffineMap.lineMap (M 2) (M 1) ((r 0 - r 2) / (r 1 - r 2)) := by
    rw [AffineMap.lineMap_apply_module', ← sub_eq_iff_eq_add]
    calc
      M 0 - M 2 = (r 1 - r 2)⁻¹ • ((r 1 - r 2) • (M 0 - M 2)) := (inv_smul_smul₀ hsub _).symm
      _ = (r 1 - r 2)⁻¹ • ((r 0 - r 2) • (M 1 - M 2)) := by rw [heq]
      _ = ((r 0 - r 2) / (r 1 - r 2)) • (M 1 - M 2) := by
        rw [smul_smul, div_eq_inv_mul, mul_comm]
  refine (collinear_insert_of_mem_affineSpan_pair
    (hM0 ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)).subset ?_
  rintro _ ⟨i, rfl⟩; fin_cases i <;> simp

/-- When `r 0 ≠ 0`, `Pairwise (r i ≠ r j)`, and `mongeAffineSubspace coord M r` is non-degenerate,
`mongeAffineSubspace coord M r` coincides with `line[ℝ, P₀₁, P₀₂]` and is the unique affine line
containing `P₀₁`, `P₀₂`, and `P₁₂`. -/
theorem unique_isAffineLine_mongeAffineSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) {M : Fin 3 → E} {r : Fin 3 → ℝ}
    (hr₀ : r 0 ≠ 0) (hr : Pairwise (fun i j ↦ r i ≠ r j))
    (hnondeg : (mongeXMatrix (fun i ↦ coord (M i)) r).det ≠ 0 ∨
      (mongeYMatrix (fun i ↦ coord (M i)) r).det ≠ 0) :
    mongeAffineSubspace coord M r =
      line[ℝ, externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1),
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2)] ∧
    ∀ L : AffineSubspace ℝ E,
      (IsAffineLine L ∧
        externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) ∈ L ∧
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) ∈ L ∧
        externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2) ∈ L) ↔
        L = mongeAffineSubspace coord M r := by
  have hline := (isAffineLine_mongeAffineSubspace_iff coord M r).mpr hnondeg
  have hne := (isAffineLine_mongeAffineSubspace_iff_similitudeCenters_ne coord M hr₀
    (hr (by decide)) (hr (by decide))).mp hline
  have hP01 := externalSimilitudeCenter_mem_mongeAffineSubspace coord M r 0 1 (hr (by decide))
  have hP02 := externalSimilitudeCenter_mem_mongeAffineSubspace coord M r 0 2 (hr (by decide))
  have hP12 := externalSimilitudeCenter_mem_mongeAffineSubspace coord M r 1 2 (hr (by decide))
  have heq_span := eq_lineSpan_of_isAffineLine_mem_pair hline hne hP01 hP02
  refine ⟨heq_span, fun L ↦ ⟨fun ⟨hL, hL01, hL02, _⟩ ↦
    (eq_lineSpan_of_isAffineLine_mem_pair hL hne hL01 hL02).trans heq_span.symm, ?_⟩⟩
  rintro rfl; exact ⟨hline, hP01, hP02, hP12⟩

/-- Guarded slope-intercept equation of the Monge line: whenever the denominator determinant
`(mongeXMatrix (fun i ↦ coord (M i)) r).det` is nonzero, a point `P` lies in
`mongeAffineSubspace coord M r` if and only if its second coordinate satisfies the explicit
rational formula in its first coordinate. -/
theorem monge_slope_intercept_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ)
    (hdx : (mongeXMatrix (fun i ↦ coord (M i)) r).det ≠ 0) (P : E) :
    P ∈ mongeAffineSubspace coord M r ↔
      coord P 1 =
        ((mongeYMatrix (fun i ↦ coord (M i)) r).det /
          (mongeXMatrix (fun i ↦ coord (M i)) r).det) * coord P 0 -
        (r 0 * (coord (M 1) 0 * coord (M 2) 1 - coord (M 2) 0 * coord (M 1) 1) -
          r 1 * (coord (M 0) 0 * coord (M 2) 1 - coord (M 2) 0 * coord (M 0) 1) +
          r 2 * (coord (M 0) 0 * coord (M 1) 1 - coord (M 1) 0 * coord (M 0) 1)) /
          (mongeXMatrix (fun i ↦ coord (M i)) r).det := by
  rw [mem_mongeAffineSubspace_iff, mongeLineEquation_def,
    ← det_mongeConstMatrix (fun i ↦ coord (M i)) r,
    div_mul_eq_mul_div, ← sub_div, eq_div_iff hdx, mul_comm (coord P 1)]

end PlanarDeterminants

/-! ### 3. Monge's Theorem in the $\alpha$-Plane and the $\ell_p$-Plane -/

section MainTheorems

/-- Pairwise external common tangents and their explicit coordinate intersection in `AlphaPlane α`
under the sharp non-containment condition `|r₁ - r₂| < dist M₁ M₂`. -/
theorem alphaPlane_externalTangents_inter {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {M₁ M₂ : AlphaPlane α} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdist : |r₁ - r₂| < dist M₁ M₂) :
    ∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (AlphaPlane α)) ∩ (L₂ : Set (AlphaPlane α)) =
        {alphaPoint α ((r₁ * M₂.coords 0 - r₂ * M₁.coords 0) / (r₁ - r₂))
          ((r₁ * M₂.coords 1 - r₂ * M₁.coords 1) / (r₁ - r₂))} := by
  obtain ⟨L₁, L₂, hne, hiff, hinter⟩ :=
    exists_two_externalCommonTangentLines (finrank_alphaPlane α) hr₁ hr₂ hr hdist
  exact ⟨L₁, L₂, hne, hiff, externalSimilitudeCenter_eq_alphaPoint M₁ M₂ r₁ r₂ ▸ hinter⟩

/-- Pairwise external common tangents and their explicit coordinate intersection in `AlphaPlane α`
for disjoint closed disks of positive unequal radii. -/
theorem alphaPlane_externalTangents_inter_of_disjoint {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {M₁ M₂ : AlphaPlane α} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdisj : Disjoint (Metric.closedBall M₁ r₁) (Metric.closedBall M₂ r₂)) :
    ∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (AlphaPlane α)) ∩ (L₂ : Set (AlphaPlane α)) =
        {alphaPoint α ((r₁ * M₂.coords 0 - r₂ * M₁.coords 0) / (r₁ - r₂))
          ((r₁ * M₂.coords 1 - r₂ * M₁.coords 1) / (r₁ - r₂))} :=
  alphaPlane_externalTangents_inter hr₁ hr₂ hr
    (abs_sub_lt_dist_of_disjoint_closedBall hr₁ hr₂ hdisj)

/-- Pairwise external common tangents and their explicit coordinate intersection in `LpPlane p`
($1 \le p \le \infty$) under the sharp non-containment condition `|r₁ - r₂| < dist M₁ M₂`. -/
theorem lpPlane_externalTangents_inter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M₁ M₂ : LpPlane p} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdist : |r₁ - r₂| < dist M₁ M₂) :
    ∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (LpPlane p)) ∩ (L₂ : Set (LpPlane p)) =
        {lpPoint p ((r₁ * M₂ 0 - r₂ * M₁ 0) / (r₁ - r₂))
          ((r₁ * M₂ 1 - r₂ * M₁ 1) / (r₁ - r₂))} := by
  obtain ⟨L₁, L₂, hne, hiff, hinter⟩ :=
    exists_two_externalCommonTangentLines (finrank_lpPlane p) hr₁ hr₂ hr hdist
  exact ⟨L₁, L₂, hne, hiff, externalSimilitudeCenter_eq_lpPoint M₁ M₂ r₁ r₂ ▸ hinter⟩

/-- Pairwise external common tangents and their explicit coordinate intersection in `LpPlane p`
($1 \le p \le \infty$) for disjoint closed disks of positive unequal radii. -/
theorem lpPlane_externalTangents_inter_of_disjoint {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M₁ M₂ : LpPlane p} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≠ r₂)
    (hdisj : Disjoint (Metric.closedBall M₁ r₁) (Metric.closedBall M₂ r₂)) :
    ∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r₁ r₂ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (LpPlane p)) ∩ (L₂ : Set (LpPlane p)) =
        {lpPoint p ((r₁ * M₂ 0 - r₂ * M₁ 0) / (r₁ - r₂))
          ((r₁ * M₂ 1 - r₂ * M₁ 1) / (r₁ - r₂))} :=
  lpPlane_externalTangents_inter hr₁ hr₂ hr
    (abs_sub_lt_dist_of_disjoint_closedBall hr₁ hr₂ hdisj)

/-- Full conclusion of Monge's theorem in a coordinated planar Minkowski geometry `(E, coord)`:
1. Every pair `(M i, r i)` and `(M j, r j)` (`i ≠ j`) admits two distinct external common tangent
   lines intersecting uniquely at `externalSimilitudeCenter (M i) (M j) (r i) (r j)`, which lies
   on the line of centers `line[ℝ, M i, M j]` and has Cartesian coordinates
   `((r i * x j - r j * x i) / (r i - r j), (r i * y j - r j * y i) / (r i - r j))`;
2. The three external centers of similitude `P₀₁`, `P₀₂`, `P₁₂` are collinear and lie on an affine
   line in `E`;
3. Every `P i j` (`i ≠ j`) satisfies the $3 \times 3$ determinant equation `mongeLineEquation`;
4. Whenever at least one coefficient determinant is nonzero, `mongeAffineSubspace coord M r` is the
   unique affine line through `P₀₁`, `P₀₂`, `P₁₂`, and whenever the centers `M 0, M 1, M 2` are not
   collinear, `mongeAffineSubspace coord M r` is an affine line equal to `line[ℝ, P₀₁, P₀₂]`. -/
def MongeConclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) : Prop :=
  (∀ ⦃i j : Fin 3⦄, i ≠ j →
    ∃ L₁ L₂ : AffineSubspace ℝ E, L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine (M i) (M j) (r i) (r j) L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter (M i) (M j) (r i) (r j)} ∧
      externalSimilitudeCenter (M i) (M j) (r i) (r j) ∈ line[ℝ, M i, M j] ∧
      externalSimilitudeCenter (M i) (M j) (r i) (r j) =
        coord.symm (planePoint ((r i * coord (M j) 0 - r j * coord (M i) 0) / (r i - r j))
          ((r i * coord (M j) 1 - r j * coord (M i) 1) / (r i - r j)))) ∧
  Collinear ℝ ({externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1),
    externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2),
    externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2)} : Set E) ∧
  (∃ L : AffineSubspace ℝ E, IsAffineLine L ∧
    externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) ∈ L ∧
    externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) ∈ L ∧
    externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2) ∈ L) ∧
  (∀ ⦃i j : Fin 3⦄, i ≠ j →
    mongeLineEquation (fun k ↦ coord (M k)) r
      (coord (externalSimilitudeCenter (M i) (M j) (r i) (r j)))) ∧
  (((mongeXMatrix (fun k ↦ coord (M k)) r).det ≠ 0 ∨
      (mongeYMatrix (fun k ↦ coord (M k)) r).det ≠ 0) →
    ∀ L : AffineSubspace ℝ E,
      (IsAffineLine L ∧
        externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) ∈ L ∧
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) ∈ L ∧
        externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2) ∈ L) ↔
        L = mongeAffineSubspace coord M r) ∧
  (¬ Collinear ℝ (Set.range M) →
    IsAffineLine (mongeAffineSubspace coord M r) ∧
    mongeAffineSubspace coord M r =
      line[ℝ, externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1),
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2)])

/-- Unfolding characterization of `MongeConclusion`. -/
theorem MongeConclusion_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ) :
    MongeConclusion coord M r ↔
      (∀ ⦃i j : Fin 3⦄, i ≠ j →
        ∃ L₁ L₂ : AffineSubspace ℝ E, L₁ ≠ L₂ ∧
          (∀ L, IsExternalCommonTangentLine (M i) (M j) (r i) (r j) L ↔ L = L₁ ∨ L = L₂) ∧
          (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter (M i) (M j) (r i) (r j)} ∧
          externalSimilitudeCenter (M i) (M j) (r i) (r j) ∈ line[ℝ, M i, M j] ∧
          externalSimilitudeCenter (M i) (M j) (r i) (r j) =
            coord.symm (planePoint ((r i * coord (M j) 0 - r j * coord (M i) 0) / (r i - r j))
              ((r i * coord (M j) 1 - r j * coord (M i) 1) / (r i - r j)))) ∧
      Collinear ℝ ({externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1),
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2),
        externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2)} : Set E) ∧
      (∃ L : AffineSubspace ℝ E, IsAffineLine L ∧
        externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) ∈ L ∧
        externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) ∈ L ∧
        externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2) ∈ L) ∧
      (∀ ⦃i j : Fin 3⦄, i ≠ j →
        mongeLineEquation (fun k ↦ coord (M k)) r
          (coord (externalSimilitudeCenter (M i) (M j) (r i) (r j)))) ∧
      (((mongeXMatrix (fun k ↦ coord (M k)) r).det ≠ 0 ∨
          (mongeYMatrix (fun k ↦ coord (M k)) r).det ≠ 0) →
        ∀ L : AffineSubspace ℝ E,
          (IsAffineLine L ∧
            externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1) ∈ L ∧
            externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2) ∈ L ∧
            externalSimilitudeCenter (M 1) (M 2) (r 1) (r 2) ∈ L) ↔
            L = mongeAffineSubspace coord M r) ∧
      (¬ Collinear ℝ (Set.range M) →
        IsAffineLine (mongeAffineSubspace coord M r) ∧
        mongeAffineSubspace coord M r =
          line[ℝ, externalSimilitudeCenter (M 0) (M 1) (r 0) (r 1),
            externalSimilitudeCenter (M 0) (M 2) (r 0) (r 2)]) := by rfl

/-- Monge's theorem in any coordinated Minkowski plane `(E, coord)` for three circles of positive
pairwise distinct radii satisfying the sharp non-containment condition `|r i - r j| < dist (M i)
(M j)`. -/
theorem monge_theorem_minkowskiPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : E ≃ₗ[ℝ] (Fin 2 → ℝ)) (M : Fin 3 → E) (r : Fin 3 → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_ne : Pairwise (fun i j ↦ r i ≠ r j))
    (hdist : Pairwise (fun i j ↦ |r i - r j| < dist (M i) (M j))) :
    MongeConclusion coord M r := by
  have hdim : Module.finrank ℝ E = 2 := by
    rw [LinearEquiv.finrank_eq coord, Module.finrank_fin_fun]
  have : Nontrivial E := ⟨⟨0, coord.symm (planePoint 1 0), fun h ↦ by
    simpa using congrFun (congrArg coord h) 0⟩⟩
  refine ⟨fun i j hij ↦ ?_, collinear_externalSimilitudeCenters_fin3 M hr_ne,
    exists_isAffineLine_externalSimilitudeCenters (M 0) (M 1) (M 2)
      (hr_ne (by decide)) (hr_ne (by decide)) (hr_ne (by decide)),
    fun i j hij ↦ (mem_mongeAffineSubspace_iff coord M r _).mp
      (externalSimilitudeCenter_mem_mongeAffineSubspace coord M r i j (hr_ne hij)),
    fun hnondeg ↦ (unique_isAffineLine_mongeAffineSubspace coord (hr_pos 0).ne' hr_ne hnondeg).2,
    fun hM ↦ ?_⟩
  · obtain ⟨L₁, L₂, hne, hiff, hinter⟩ :=
      exists_two_externalCommonTangentLines hdim (hr_pos i) (hr_pos j) (hr_ne hij) (hdist hij)
    refine ⟨L₁, L₂, hne, hiff, hinter, externalSimilitudeCenter_mem_lineSpan (hr_ne hij),
      coord.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    have hmap := map_externalSimilitudeCenter coord.toLinearMap (M i) (M j) (r i) (r j)
    simp only [LinearEquiv.coe_coe] at hmap
    rw [hmap]; ext k; fin_cases k <;> simp
  · have hline := isAffineLine_mongeAffineSubspace_of_not_collinear coord (hr_ne (by decide)) hM
    exact ⟨hline, (unique_isAffineLine_mongeAffineSubspace coord (hr_pos 0).ne' hr_ne
      ((isAffineLine_mongeAffineSubspace_iff coord M r).mp hline)).1⟩

/-- Monge's theorem in `AlphaPlane α` ($\alpha \in [0, \pi/2)$) under positive pairwise distinct
radii and pairwise non-containment `|r i - r j| < dist (M i) (M j)`, stated both via
`MongeConclusion (alphaCoordLinearEquiv α) M r` and with explicit `alphaPoint` coordinate
constructors. -/
theorem monge_theorem_alphaPlane {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (M : Fin 3 → AlphaPlane α) (r : Fin 3 → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_ne : Pairwise (fun i j ↦ r i ≠ r j))
    (hdist : Pairwise (fun i j ↦ |r i - r j| < dist (M i) (M j))) :
    MongeConclusion (alphaCoordLinearEquiv α) M r ∧
    ∀ ⦃i j : Fin 3⦄, i ≠ j →
      externalSimilitudeCenter (M i) (M j) (r i) (r j) =
        alphaPoint α ((r i * (M j).coords 0 - r j * (M i).coords 0) / (r i - r j))
          ((r i * (M j).coords 1 - r j * (M i).coords 1) / (r i - r j)) :=
  ⟨monge_theorem_minkowskiPlane (alphaCoordLinearEquiv α) M r hr_pos hr_ne hdist,
    fun i j _ ↦ externalSimilitudeCenter_eq_alphaPoint (M i) (M j) (r i) (r j)⟩

/-- Monge's theorem in `AlphaPlane α` ($\alpha \in [0, \pi/2)$) for three pairwise disjoint closed
disks of positive pairwise distinct radii. -/
theorem monge_theorem_alphaPlane_disjoint {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (M : Fin 3 → AlphaPlane α) (r : Fin 3 → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_ne : Pairwise (fun i j ↦ r i ≠ r j))
    (hdisj : Pairwise (fun i j ↦
      Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j)))) :
    MongeConclusion (alphaCoordLinearEquiv α) M r ∧
    ∀ ⦃i j : Fin 3⦄, i ≠ j →
      externalSimilitudeCenter (M i) (M j) (r i) (r j) =
        alphaPoint α ((r i * (M j).coords 0 - r j * (M i).coords 0) / (r i - r j))
          ((r i * (M j).coords 1 - r j * (M i).coords 1) / (r i - r j)) :=
  monge_theorem_alphaPlane M r hr_pos hr_ne fun _ _ hij ↦
    abs_sub_lt_dist_of_disjoint_closedBall (hr_pos _) (hr_pos _) (hdisj hij)

/-- Monge's theorem in `AlphaPlane α` ($\alpha \in [0, \pi/2)$) for three closed disks of
positive pairwise distinct radii none of which is completely inside one of the others. -/
theorem monge_theorem_alphaPlane_not_subset {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    (M : Fin 3 → AlphaPlane α) (r : Fin 3 → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_ne : Pairwise (fun i j ↦ r i ≠ r j))
    (hnot : Pairwise (fun i j ↦
      ¬ Metric.closedBall (M i) (r i) ⊆ Metric.closedBall (M j) (r j))) :
    MongeConclusion (alphaCoordLinearEquiv α) M r ∧
    ∀ ⦃i j : Fin 3⦄, i ≠ j →
      externalSimilitudeCenter (M i) (M j) (r i) (r j) =
        alphaPoint α ((r i * (M j).coords 0 - r j * (M i).coords 0) / (r i - r j))
          ((r i * (M j).coords 1 - r j * (M i).coords 1) / (r i - r j)) := by
  have : Nontrivial (AlphaPlane α) := Module.nontrivial_of_finrank_eq_succ (finrank_alphaPlane α)
  exact monge_theorem_alphaPlane M r hr_pos hr_ne fun i j hij ↦
    (abs_sub_lt_dist_iff_not_subset_closedBall (hr_pos i).le (hr_pos j).le).mpr
      ⟨hnot hij, hnot hij.symm⟩

/-- Monge's theorem in `LpPlane p` ($1 \le p \le \infty$) under positive pairwise distinct radii
and pairwise non-containment `|r i - r j| < dist (M i) (M j)`, stated both via
`MongeConclusion (lpCoordLinearEquiv p 2) M r` and with explicit `lpPoint` coordinate
constructors. -/
theorem monge_theorem_lpPlane {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Fin 3 → LpPlane p) (r : Fin 3 → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_ne : Pairwise (fun i j ↦ r i ≠ r j))
    (hdist : Pairwise (fun i j ↦ |r i - r j| < dist (M i) (M j))) :
    MongeConclusion (lpCoordLinearEquiv p 2) M r ∧
    ∀ ⦃i j : Fin 3⦄, i ≠ j →
      externalSimilitudeCenter (M i) (M j) (r i) (r j) =
        lpPoint p ((r i * M j 0 - r j * M i 0) / (r i - r j))
          ((r i * M j 1 - r j * M i 1) / (r i - r j)) :=
  ⟨monge_theorem_minkowskiPlane (lpCoordLinearEquiv p 2) M r hr_pos hr_ne hdist,
    fun i j _ ↦ externalSimilitudeCenter_eq_lpPoint (M i) (M j) (r i) (r j)⟩

/-- Monge's theorem in `LpPlane p` ($1 \le p \le \infty$) for three pairwise disjoint closed disks
of positive pairwise distinct radii. -/
theorem monge_theorem_lpPlane_disjoint {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Fin 3 → LpPlane p) (r : Fin 3 → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_ne : Pairwise (fun i j ↦ r i ≠ r j))
    (hdisj : Pairwise (fun i j ↦
      Disjoint (Metric.closedBall (M i) (r i)) (Metric.closedBall (M j) (r j)))) :
    MongeConclusion (lpCoordLinearEquiv p 2) M r ∧
    ∀ ⦃i j : Fin 3⦄, i ≠ j →
      externalSimilitudeCenter (M i) (M j) (r i) (r j) =
        lpPoint p ((r i * M j 0 - r j * M i 0) / (r i - r j))
          ((r i * M j 1 - r j * M i 1) / (r i - r j)) :=
  monge_theorem_lpPlane M r hr_pos hr_ne fun _ _ hij ↦
    abs_sub_lt_dist_of_disjoint_closedBall (hr_pos _) (hr_pos _) (hdisj hij)

/-- Monge's theorem in `LpPlane p` ($1 \le p \le \infty$) for three closed disks of positive
pairwise distinct radii none of which is completely inside one of the others. -/
theorem monge_theorem_lpPlane_not_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Fin 3 → LpPlane p) (r : Fin 3 → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_ne : Pairwise (fun i j ↦ r i ≠ r j))
    (hnot : Pairwise (fun i j ↦
      ¬ Metric.closedBall (M i) (r i) ⊆ Metric.closedBall (M j) (r j))) :
    MongeConclusion (lpCoordLinearEquiv p 2) M r ∧
    ∀ ⦃i j : Fin 3⦄, i ≠ j →
      externalSimilitudeCenter (M i) (M j) (r i) (r j) =
        lpPoint p ((r i * M j 0 - r j * M i 0) / (r i - r j))
          ((r i * M j 1 - r j * M i 1) / (r i - r j)) := by
  have : Nontrivial (LpPlane p) := Module.nontrivial_of_finrank_eq_succ (finrank_lpPlane p)
  exact monge_theorem_lpPlane M r hr_pos hr_ne fun i j hij ↦
    (abs_sub_lt_dist_iff_not_subset_closedBall (hr_pos i).le (hr_pos j).le).mpr
      ⟨hnot hij, hnot hij.symm⟩

end MainTheorems

/-! ### 4. Equal-Radius Limiting Case of Monge's Theorem -/

section EqualRadiusMonge

/-- Difference vector between the two external centers of similitude when two circles `(M₁, r)`
and `(M₂, r)` share the same radius `r ≠ r₃`:
`P₂₃ - P₁₃ = (r₃ / (r₃ - r)) • (M₂ - M₁)`. -/
theorem externalSimilitudeCenter_sub_eq_radius {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M₁ M₂ M₃ : E) {r r₃ : ℝ} (hr : r ≠ r₃) :
    externalSimilitudeCenter M₂ M₃ r r₃ - externalSimilitudeCenter M₁ M₃ r r₃ =
      (r₃ / (r₃ - r)) • (M₂ - M₁) := by
  have h₂₃ : externalSimilitudeCenter M₂ M₃ r r₃ - M₃ = (r₃ / (r₃ - r)) • (M₂ - M₃) := by
    rw [externalSimilitudeCenter_comm]
    exact externalSimilitudeCenter_sub_first hr.symm
  have h₁₃ : externalSimilitudeCenter M₁ M₃ r r₃ - M₃ = (r₃ / (r₃ - r)) • (M₁ - M₃) := by
    rw [externalSimilitudeCenter_comm]
    exact externalSimilitudeCenter_sub_first hr.symm
  calc
    externalSimilitudeCenter M₂ M₃ r r₃ - externalSimilitudeCenter M₁ M₃ r r₃
      = (externalSimilitudeCenter M₂ M₃ r r₃ - M₃) -
          (externalSimilitudeCenter M₁ M₃ r r₃ - M₃) := by abel
    _ = (r₃ / (r₃ - r)) • (M₂ - M₃) - (r₃ / (r₃ - r)) • (M₁ - M₃) := by rw [h₂₃, h₁₃]
    _ = (r₃ / (r₃ - r)) • ((M₂ - M₃) - (M₁ - M₃)) := (smul_sub _ _ _).symm
    _ = (r₃ / (r₃ - r)) • (M₂ - M₁) := by
        congr 1
        abel

/-- When two circles have distinct centers `M₁ ≠ M₂` and equal radius `r ≠ r₃` with `r₃ ≠ 0`,
the remaining two external centers of similitude `P₁₃` and `P₂₃` are distinct and the affine
line through them has direction equal to `(line[ℝ, M₁, M₂]).direction`. -/
theorem direction_lineSpan_externalSimilitudeCenters_eq_radius {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M₁ M₂ M₃ : E} (hM : M₁ ≠ M₂) {r r₃ : ℝ} (hr₃ : r₃ ≠ 0) (hr : r ≠ r₃) :
    externalSimilitudeCenter M₁ M₃ r r₃ ≠ externalSimilitudeCenter M₂ M₃ r r₃ ∧
      (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
        externalSimilitudeCenter M₂ M₃ r r₃]).direction = (line[ℝ, M₁, M₂]).direction := by
  let c : ℝ := r₃ / (r₃ - r)
  have hc : c ≠ 0 := div_ne_zero hr₃ (sub_ne_zero.mpr hr.symm)
  have hdiff : externalSimilitudeCenter M₂ M₃ r r₃ - externalSimilitudeCenter M₁ M₃ r r₃ =
      c • (M₂ - M₁) :=
    externalSimilitudeCenter_sub_eq_radius M₁ M₂ M₃ hr
  have hdiff' : externalSimilitudeCenter M₁ M₃ r r₃ - externalSimilitudeCenter M₂ M₃ r r₃ =
      c • (M₁ - M₂) := by
    calc
      externalSimilitudeCenter M₁ M₃ r r₃ - externalSimilitudeCenter M₂ M₃ r r₃
        = -(externalSimilitudeCenter M₂ M₃ r r₃ - externalSimilitudeCenter M₁ M₃ r r₃) := by
            abel
      _ = -(c • (M₂ - M₁)) := by rw [hdiff]
      _ = c • (M₁ - M₂) := by rw [← smul_neg, neg_sub]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hzero : c • (M₂ - M₁) = 0 := by
      rw [← hdiff, heq, sub_self]
    exact hM.symm (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hc))
  · rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub, direction_affineSpan, vectorSpan_pair,
      vsub_eq_sub, hdiff']
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hmem : c⁻¹ • (c • (M₁ - M₂)) ∈ ℝ ∙ (c • (M₁ - M₂)) :=
        Submodule.smul_mem _ c⁻¹ (Submodule.mem_span_singleton_self (c • (M₁ - M₂)))
      rwa [inv_smul_smul₀ hc] at hmem

/-- Equal-radius limiting case of Monge's theorem in a Minkowski plane: when two distinct circles
`(M₁, r)` and `(M₂, r)` have equal positive radius `r ≠ r₃` (`r₃ > 0`), their two external common
tangent lines are parallel to `line[ℝ, M₁, M₂]`, the remaining two pairs admit unique external
similitude centers `P₁₃ ≠ P₂₃`, and the affine line through `P₁₃` and `P₂₃` has direction equal to
both `(line[ℝ, M₁, M₂]).direction` and the direction of every external common tangent to `(M₁, r)`
and `(M₂, r)`. -/
theorem monge_theorem_eq_radius_minkowskiPlane {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hdim : Module.finrank ℝ E = 2) {M₁ M₂ M₃ : E} (hM : M₁ ≠ M₂)
    {r r₃ : ℝ} (hr_pos : 0 < r) (hr₃_pos : 0 < r₃) (hr : r ≠ r₃)
    (hdist₁₃ : |r - r₃| < dist M₁ M₃) (hdist₂₃ : |r - r₃| < dist M₂ M₃) :
    (∃ L₁ L₂ : AffineSubspace ℝ E, L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r r L ↔ L = L₁ ∨ L = L₂) ∧
      L₁.direction = (line[ℝ, M₁, M₂]).direction ∧
      L₂.direction = (line[ℝ, M₁, M₂]).direction ∧
      Disjoint (L₁ : Set E) (L₂ : Set E)) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ E, L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter M₁ M₃ r r₃}) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ E, L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₂ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set E) ∩ (L₂ : Set E) = {externalSimilitudeCenter M₂ M₃ r r₃}) ∧
    externalSimilitudeCenter M₁ M₃ r r₃ ≠ externalSimilitudeCenter M₂ M₃ r r₃ ∧
    (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
      externalSimilitudeCenter M₂ M₃ r r₃]).direction = (line[ℝ, M₁, M₂]).direction ∧
    ∀ L, IsExternalCommonTangentLine M₁ M₂ r r L →
      (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
        externalSimilitudeCenter M₂ M₃ r r₃]).direction = L.direction := by
  obtain ⟨hne, hdir⟩ := direction_lineSpan_externalSimilitudeCenters_eq_radius hM hr₃_pos.ne' hr
  exact ⟨exists_two_parallel_externalCommonTangentLines_eq_radius hdim hM hr_pos,
    exists_two_externalCommonTangentLines hdim hr_pos hr₃_pos hr hdist₁₃,
    exists_two_externalCommonTangentLines hdim hr_pos hr₃_pos hr hdist₂₃,
    hne, hdir, fun L hL ↦
      hdir.trans (direction_eq_of_isExternalCommonTangentLine_eq_radius hdim hM hr_pos hL).symm⟩

/-- Equal-radius limiting case of Monge's theorem in `AlphaPlane α` ($\alpha \in [0, \pi/2)$)
under the sharp non-containment conditions `|r - r₃| < dist M₁ M₃` and `|r - r₃| < dist M₂ M₃`. -/
theorem monge_theorem_eq_radius_alphaPlane {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {M₁ M₂ M₃ : AlphaPlane α} (hM : M₁ ≠ M₂) {r r₃ : ℝ} (hr_pos : 0 < r) (hr₃_pos : 0 < r₃)
    (hr : r ≠ r₃) (hdist₁₃ : |r - r₃| < dist M₁ M₃) (hdist₂₃ : |r - r₃| < dist M₂ M₃) :
    (∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r r L ↔ L = L₁ ∨ L = L₂) ∧
      L₁.direction = (line[ℝ, M₁, M₂]).direction ∧
      L₂.direction = (line[ℝ, M₁, M₂]).direction ∧
      Disjoint (L₁ : Set (AlphaPlane α)) (L₂ : Set (AlphaPlane α))) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (AlphaPlane α)) ∩ (L₂ : Set (AlphaPlane α)) =
        {externalSimilitudeCenter M₁ M₃ r r₃}) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₂ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (AlphaPlane α)) ∩ (L₂ : Set (AlphaPlane α)) =
        {externalSimilitudeCenter M₂ M₃ r r₃}) ∧
    externalSimilitudeCenter M₁ M₃ r r₃ ≠ externalSimilitudeCenter M₂ M₃ r r₃ ∧
    (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
      externalSimilitudeCenter M₂ M₃ r r₃]).direction = (line[ℝ, M₁, M₂]).direction ∧
    ∀ L, IsExternalCommonTangentLine M₁ M₂ r r L →
      (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
        externalSimilitudeCenter M₂ M₃ r r₃]).direction = L.direction :=
  monge_theorem_eq_radius_minkowskiPlane (finrank_alphaPlane α) hM hr_pos hr₃_pos hr
    hdist₁₃ hdist₂₃

/-- Equal-radius limiting case of Monge's theorem in `AlphaPlane α` ($\alpha \in [0, \pi/2)$)
when `(M₃, r₃)` is disjoint from both equal-radius disks `(M₁, r)` and `(M₂, r)`. -/
theorem monge_theorem_eq_radius_alphaPlane_disjoint {α : ℝ} [Fact (α ∈ Set.Ico 0 (Real.pi / 2))]
    {M₁ M₂ M₃ : AlphaPlane α} (hM : M₁ ≠ M₂) {r r₃ : ℝ} (hr_pos : 0 < r) (hr₃_pos : 0 < r₃)
    (hr : r ≠ r₃) (hdisj₁₃ : Disjoint (Metric.closedBall M₁ r) (Metric.closedBall M₃ r₃))
    (hdisj₂₃ : Disjoint (Metric.closedBall M₂ r) (Metric.closedBall M₃ r₃)) :
    (∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r r L ↔ L = L₁ ∨ L = L₂) ∧
      L₁.direction = (line[ℝ, M₁, M₂]).direction ∧
      L₂.direction = (line[ℝ, M₁, M₂]).direction ∧
      Disjoint (L₁ : Set (AlphaPlane α)) (L₂ : Set (AlphaPlane α))) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (AlphaPlane α)) ∩ (L₂ : Set (AlphaPlane α)) =
        {externalSimilitudeCenter M₁ M₃ r r₃}) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (AlphaPlane α), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₂ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (AlphaPlane α)) ∩ (L₂ : Set (AlphaPlane α)) =
        {externalSimilitudeCenter M₂ M₃ r r₃}) ∧
    externalSimilitudeCenter M₁ M₃ r r₃ ≠ externalSimilitudeCenter M₂ M₃ r r₃ ∧
    (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
      externalSimilitudeCenter M₂ M₃ r r₃]).direction = (line[ℝ, M₁, M₂]).direction ∧
    ∀ L, IsExternalCommonTangentLine M₁ M₂ r r L →
      (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
        externalSimilitudeCenter M₂ M₃ r r₃]).direction = L.direction :=
  monge_theorem_eq_radius_alphaPlane hM hr_pos hr₃_pos hr
    (abs_sub_lt_dist_of_disjoint_closedBall hr_pos hr₃_pos hdisj₁₃)
    (abs_sub_lt_dist_of_disjoint_closedBall hr_pos hr₃_pos hdisj₂₃)

/-- Equal-radius limiting case of Monge's theorem in `LpPlane p` ($1 \le p \le \infty$) under
the sharp non-containment conditions `|r - r₃| < dist M₁ M₃` and `|r - r₃| < dist M₂ M₃`. -/
theorem monge_theorem_eq_radius_lpPlane {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : LpPlane p} (hM : M₁ ≠ M₂) {r r₃ : ℝ} (hr_pos : 0 < r) (hr₃_pos : 0 < r₃)
    (hr : r ≠ r₃) (hdist₁₃ : |r - r₃| < dist M₁ M₃) (hdist₂₃ : |r - r₃| < dist M₂ M₃) :
    (∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r r L ↔ L = L₁ ∨ L = L₂) ∧
      L₁.direction = (line[ℝ, M₁, M₂]).direction ∧
      L₂.direction = (line[ℝ, M₁, M₂]).direction ∧
      Disjoint (L₁ : Set (LpPlane p)) (L₂ : Set (LpPlane p))) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (LpPlane p)) ∩ (L₂ : Set (LpPlane p)) =
        {externalSimilitudeCenter M₁ M₃ r r₃}) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₂ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (LpPlane p)) ∩ (L₂ : Set (LpPlane p)) =
        {externalSimilitudeCenter M₂ M₃ r r₃}) ∧
    externalSimilitudeCenter M₁ M₃ r r₃ ≠ externalSimilitudeCenter M₂ M₃ r r₃ ∧
    (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
      externalSimilitudeCenter M₂ M₃ r r₃]).direction = (line[ℝ, M₁, M₂]).direction ∧
    ∀ L, IsExternalCommonTangentLine M₁ M₂ r r L →
      (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
        externalSimilitudeCenter M₂ M₃ r r₃]).direction = L.direction :=
  monge_theorem_eq_radius_minkowskiPlane (finrank_lpPlane p) hM hr_pos hr₃_pos hr
    hdist₁₃ hdist₂₃

/-- Equal-radius limiting case of Monge's theorem in `LpPlane p` ($1 \le p \le \infty$) when
`(M₃, r₃)` is disjoint from both equal-radius disks `(M₁, r)` and `(M₂, r)`. -/
theorem monge_theorem_eq_radius_lpPlane_disjoint {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : LpPlane p} (hM : M₁ ≠ M₂) {r r₃ : ℝ} (hr_pos : 0 < r) (hr₃_pos : 0 < r₃)
    (hr : r ≠ r₃) (hdisj₁₃ : Disjoint (Metric.closedBall M₁ r) (Metric.closedBall M₃ r₃))
    (hdisj₂₃ : Disjoint (Metric.closedBall M₂ r) (Metric.closedBall M₃ r₃)) :
    (∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₂ r r L ↔ L = L₁ ∨ L = L₂) ∧
      L₁.direction = (line[ℝ, M₁, M₂]).direction ∧
      L₂.direction = (line[ℝ, M₁, M₂]).direction ∧
      Disjoint (L₁ : Set (LpPlane p)) (L₂ : Set (LpPlane p))) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₁ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (LpPlane p)) ∩ (L₂ : Set (LpPlane p)) =
        {externalSimilitudeCenter M₁ M₃ r r₃}) ∧
    (∃ L₁ L₂ : AffineSubspace ℝ (LpPlane p), L₁ ≠ L₂ ∧
      (∀ L, IsExternalCommonTangentLine M₂ M₃ r r₃ L ↔ L = L₁ ∨ L = L₂) ∧
      (L₁ : Set (LpPlane p)) ∩ (L₂ : Set (LpPlane p)) =
        {externalSimilitudeCenter M₂ M₃ r r₃}) ∧
    externalSimilitudeCenter M₁ M₃ r r₃ ≠ externalSimilitudeCenter M₂ M₃ r r₃ ∧
    (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
      externalSimilitudeCenter M₂ M₃ r r₃]).direction = (line[ℝ, M₁, M₂]).direction ∧
    ∀ L, IsExternalCommonTangentLine M₁ M₂ r r L →
      (line[ℝ, externalSimilitudeCenter M₁ M₃ r r₃,
        externalSimilitudeCenter M₂ M₃ r r₃]).direction = L.direction :=
  monge_theorem_eq_radius_lpPlane hM hr_pos hr₃_pos hr
    (abs_sub_lt_dist_of_disjoint_closedBall hr_pos hr₃_pos hdisj₁₃)
    (abs_sub_lt_dist_of_disjoint_closedBall hr_pos hr₃_pos hdisj₂₃)

end EqualRadiusMonge

end Papers.arxiv_2104_04274
