module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norihiro Someyama, "Bulging Triangles:
   Generalization of Reuleaux Triangles", arXiv:2108.07725 (v1),
   https://arxiv.org/abs/2108.07725. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07725.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bulging Triangles: Closed-Form Arc Lengths and Angle-Length Properties

This module establishes closed-form formulas for the sector radii, central angles, and round-edge
arc lengths of a bulging triangle, proves the analytic monotonicity of the arc-length scaling
factor `edgeScale`, and formalizes Propositions 2.3–2.6 of Norihiro Someyama, *Bulging Triangles:
Generalization of Reuleaux Triangles* (`arXiv:2108.07725v1`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07725.abRadius_eq_of_angleB_le_angleA`,
  `abCentralAngle_eq_of_angleB_le_angleA`, `abEdgeLength_eq_of_angleB_le_angleA` (and symmetric
  and cyclic variants for `bc*`, `ca*`, plus `abEdgeLength_eq_min`, `bcEdgeLength_eq_min`,
  `caEdgeLength_eq_min`): closed-form sector radii, central angles, and arc lengths.
* `Papers.arxiv_2108_07725.side_projection_ab`, `side_projection_bc`, `side_projection_ca`:
  projection identities relating side lengths and adjacent cosines.
* `Papers.arxiv_2108_07725.IsRightAtC.bcRadius_eq`, `IsRightAtC.caRadius_eq`,
  `IsRightAtC.bcCentralAngle_eq`, `IsRightAtC.caCentralAngle_eq`, `IsRightAtC.bcEdgeLength_eq`,
  `IsRightAtC.caEdgeLength_eq`, `IsRightAtC.abEdgeLength_eq_of_sideBC_le_sideCA`,
  `IsRightAtC.bcEdgeLength_eq_arctan`, `IsRightAtC.caEdgeLength_eq_arctan`: right-angled closed
  forms.
* `Papers.arxiv_2108_07725.equilateral_edgeLength`: common arc length `\pi a / 3` for an
  equilateral triangle.
* `Papers.arxiv_2108_07725.edgeScale`, `edgeScale_strictAntiOn`, `edgeScale_lt_edgeScale`,
  `one_lt_edgeScale`, `edgeScale_lt_pi_div_two`: analytic properties of
  `\theta \mapsto (\pi - 2\theta) / (2 \cos \theta)` on `[0, \pi / 2)`.
* `Papers.arxiv_2108_07725.prop_edgeratio_one`, `prop_edgeratio_two`: Proposition 2.3
  edge-length ratios for `45°-45°-90°` and `30°-60°-90°` right triangles.
* `Papers.arxiv_2108_07725.isosceles_edgeLength_eq`: Proposition 2.4 equality of edges in an
  isosceles bulging triangle.
* `Papers.arxiv_2108_07725.prop_ang_leng`: Proposition 2.5 angle-length monotonicity.
* `Papers.arxiv_2108_07725.prop_ang_leng_converse`: Proposition 2.6 converse under minimum
  angle `\angle BAC`.

## Source correspondence

* Introduction bullet 3 (`_arXiv__Bulging_Triangle.tex`, lines 102–103) and Remark 2.1
  (lines 165–169): `equilateral_angles`, `equilateral_edgeLength`.
* Proposition 2.3 (``, lines 226–280): `prop_edgeratio_one`,
  `prop_edgeratio_two`, and exact right-triangle arc-length values.
* Proposition 2.4 (lines 285–314): `isosceles_abRadius_eq_caRadius`,
  `isosceles_abCentralAngle_eq_caCentralAngle`, `isosceles_edgeLength_eq`.
* Proposition 2.5 (``, lines 316–399): `edgeScale_strictAntiOn`,
  `prop_ang_leng`.
* Proposition 2.6 (lines 404–419): `prop_ang_leng_converse_of_le`, `prop_ang_leng_converse`.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2108_07725

open Affine EuclideanGeometry
open scoped Real RealInnerProductSpace

variable {V : Type*} {P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-! ### Side-angle equivalences and projection identities -/

theorem angleA_lt_angleB_iff_sideBC_lt_sideCA (t : Triangle ℝ P) :
    angleA t < angleB t ↔ sideBC t < sideCA t := by
  have h1 := angleB_le_angleA_iff_sideCA_le_sideBC t
  constructor <;> intro h <;> by_contra! hle
  · linarith [h1.mpr hle]
  · linarith [h1.mp hle]

theorem angleA_le_angleB_iff_sideBC_le_sideCA (t : Triangle ℝ P) :
    angleA t ≤ angleB t ↔ sideBC t ≤ sideCA t := by
  have h1 := angleB_lt_angleA_iff_sideCA_lt_sideBC t
  constructor <;> intro h <;> by_contra! hlt
  · linarith [h1.mpr hlt]
  · linarith [h1.mp hlt]

theorem angleB_lt_angleC_iff_sideCA_lt_sideAB (t : Triangle ℝ P) :
    angleB t < angleC t ↔ sideCA t < sideAB t := by
  have h1 := angleC_le_angleB_iff_sideAB_le_sideCA t
  constructor <;> intro h <;> by_contra! hle
  · linarith [h1.mpr hle]
  · linarith [h1.mp hle]

theorem angleB_le_angleC_iff_sideCA_le_sideAB (t : Triangle ℝ P) :
    angleB t ≤ angleC t ↔ sideCA t ≤ sideAB t := by
  have h1 := angleC_lt_angleB_iff_sideAB_lt_sideCA t
  constructor <;> intro h <;> by_contra! hlt
  · linarith [h1.mpr hlt]
  · linarith [h1.mp hlt]

theorem angleC_lt_angleA_iff_sideAB_lt_sideBC (t : Triangle ℝ P) :
    angleC t < angleA t ↔ sideAB t < sideBC t := by
  have h1 := angleA_le_angleC_iff_sideBC_le_sideAB t
  constructor <;> intro h <;> by_contra! hle
  · linarith [h1.mpr hle]
  · linarith [h1.mp hle]

theorem angleC_le_angleA_iff_sideAB_le_sideBC (t : Triangle ℝ P) :
    angleC t ≤ angleA t ↔ sideAB t ≤ sideBC t := by
  have h1 := angleA_lt_angleC_iff_sideBC_lt_sideAB t
  constructor <;> intro h <;> by_contra! hlt
  · linarith [h1.mpr hlt]
  · linarith [h1.mp hlt]

private lemma dist_eq_proj_cos {X Y : P} (Z : P) (hxy : X ≠ Y) :
    dist X Y = dist Y Z * Real.cos (∠ X Y Z) + dist Z X * Real.cos (∠ Y X Z) := by
  have h1 := law_cos X Y Z
  have h2 := law_cos Y X Z
  simp only [dist_comm X Y, dist_comm X Z, dist_comm Z Y] at h1 h2
  have hpos : 0 < dist Y X := dist_pos.mpr hxy.symm
  have hmul : 2 * dist Y X * dist Y X =
      2 * dist Y X * (dist Y Z * Real.cos (∠ X Y Z) + dist Z X * Real.cos (∠ Y X Z)) := by
    nlinarith [sq (dist Y X), sq (dist Y Z), sq (dist Z X)]
  rw [dist_comm X Y]
  exact mul_left_cancel₀ (by positivity) hmul

theorem side_projection_ab (t : Triangle ℝ P) :
    sideAB t = sideBC t * Real.cos (angleB t) + sideCA t * Real.cos (angleA t) := by
  simpa only [sideAB_def, sideBC_def, sideCA_def, angleB_def, angleA_def] using
    dist_eq_proj_cos (t.points 2) (vertex_ne_01 t)

theorem side_projection_bc (t : Triangle ℝ P) :
    sideBC t = sideCA t * Real.cos (angleC t) + sideAB t * Real.cos (angleB t) := by
  have h := dist_eq_proj_cos (t.points 0) (vertex_ne_12 t)
  rw [angle_comm (t.points 2) (t.points 1) (t.points 0)] at h
  simpa only [sideBC_def, sideCA_def, sideAB_def, angleC_def, angleB_def] using h

theorem side_projection_ca (t : Triangle ℝ P) :
    sideCA t = sideAB t * Real.cos (angleA t) + sideBC t * Real.cos (angleC t) := by
  have h := dist_eq_proj_cos (t.points 1) (vertex_ne_20 t)
  rw [angle_comm (t.points 2) (t.points 0) (t.points 1),
    angle_comm (t.points 0) (t.points 2) (t.points 1)] at h
  simpa only [sideCA_def, sideAB_def, sideBC_def, angleA_def, angleC_def] using h

/-! ### General closed-form formulas for `sideCenter` -/

private lemma not_collinear_rot1 {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P)) :
    ¬Collinear ℝ ({Y, X, Z} : Set P) := by
  rwa [Set.insert_comm Y X {Z}]

private lemma not_collinear_rot2 {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P)) :
    ¬Collinear ℝ ({Y, Z, X} : Set P) := by
  intro hcol
  apply hnc
  exact hcol.subset (by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    tauto)

private lemma not_collinear_rot3 {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P)) :
    ¬Collinear ℝ ({Z, X, Y} : Set P) := by
  intro hcol
  apply hnc
  exact hcol.subset (by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    tauto)

private lemma sideCenter_comm {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P)) :
    sideCenter X Y Z = sideCenter Y X Z := by
  have hnc' := not_collinear_rot1 hnc
  rcases lt_trichotomy (dist Z X) (dist Y Z) with hlt | heq | hgt
  · rw [sideCenter_eq_lineMap_bc_of_le hlt.le,
      sideCenter_eq_lineMap_ca_of_gt (by rw [dist_comm X Z, dist_comm Z Y]; exact hlt),
      dist_comm X Y]
  · rw [sideCenter_eq_third_of_eq hnc heq,
      sideCenter_eq_third_of_eq hnc' (by rw [dist_comm Z Y, dist_comm X Z]; exact heq.symm)]
  · rw [sideCenter_eq_lineMap_ca_of_gt hgt,
      sideCenter_eq_lineMap_bc_of_le (by rw [dist_comm Z Y, dist_comm X Z]; exact hgt.le),
      dist_comm X Y]

private lemma angle_lt_pi_div_two_of_le {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P))
    (hle : ∠ X Y Z ≤ ∠ Y X Z) :
    ∠ X Y Z < π / 2 := by
  have hne : Y ≠ X := (ne₁₂_of_not_collinear hnc).symm
  have hsum := angle_add_angle_add_angle_eq_pi Z hne
  have hpos : 0 < ∠ Y Z X := angle_pos_of_not_collinear (not_collinear_rot2 hnc)
  rw [angle_comm Z X Y] at hsum
  linarith

private lemma dist_le_of_angle_le {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P))
    (hle : ∠ X Y Z ≤ ∠ Y X Z) :
    dist Z X ≤ dist Y Z := by
  have hiff := angle_le_iff_dist_le (not_collinear_rot3 hnc)
  rw [angle_comm Z Y X, angle_comm Z X Y, dist_comm Z Y] at hiff
  exact hiff.mp hle

private lemma sideCenter_closed_form_of_le {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P))
    (hle : ∠ X Y Z ≤ ∠ Y X Z) :
    dist (sideCenter X Y Z) X = dist X Y / (2 * Real.cos (∠ X Y Z)) ∧
      ∠ X (sideCenter X Y Z) Y = π - 2 * ∠ X Y Z := by
  have hang_pos : 0 < ∠ X Y Z := angle_pos_of_not_collinear hnc
  have hang_lt : ∠ X Y Z < π / 2 := angle_lt_pi_div_two_of_le hnc hle
  have hcos_pos : 0 < Real.cos (∠ X Y Z) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hang_lt⟩
  have hdist_le : dist Z X ≤ dist Y Z := dist_le_of_angle_le hnc hle
  have hxy_pos : 0 < dist X Y := dist_pos.mpr (ne₁₂_of_not_collinear hnc)
  have hyz_pos : 0 < dist Y Z := dist_pos.mpr (ne₂₃_of_not_collinear hnc)
  have hinner : ⟪Z -ᵥ Y, X -ᵥ Y⟫ = dist Y Z * dist X Y * Real.cos (∠ X Y Z) := by
    have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (Z -ᵥ Y) (X -ᵥ Y)
    have h1 : dist Y Z = ‖Z -ᵥ Y‖ := by rw [dist_comm Y Z, dist_eq_norm_vsub V Z Y]
    have h2 : dist X Y = ‖X -ᵥ Y‖ := dist_eq_norm_vsub V X Y
    have ha : ∠ Z Y X = ∠ X Y Z := angle_comm Z Y X
    change Real.cos (∠ Z Y X) * (‖Z -ᵥ Y‖ * ‖X -ᵥ Y‖) = ⟪Z -ᵥ Y, X -ᵥ Y⟫ at hc
    rw [ha, ← h1, ← h2] at hc
    nlinarith
  have hinner_pos : 0 < ⟪Z -ᵥ Y, X -ᵥ Y⟫ := by
    rw [hinner]; positivity
  set r : ℝ := dist X Y ^ 2 / (2 * ⟪Z -ᵥ Y, X -ᵥ Y⟫)
  have hr_pos : 0 < r := div_pos (sq_pos_of_pos hxy_pos) (by positivity)
  have hsc : sideCenter X Y Z = AffineMap.lineMap Y Z r :=
    sideCenter_eq_lineMap_bc_of_le hdist_le
  have hv : sideCenter X Y Z -ᵥ Y = r • (Z -ᵥ Y) := by
    rw [hsc, AffineMap.lineMap_vsub_left]
  have hrad : dist (sideCenter X Y Z) X = dist X Y / (2 * Real.cos (∠ X Y Z)) := by
    rw [dist_sideCenter_eq hnc, dist_eq_norm_vsub V (sideCenter X Y Z) Y, hv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr_pos, ← dist_eq_norm_vsub V Z Y, dist_comm Z Y]
    dsimp [r]
    rw [hinner]
    have hcos_ne : Real.cos (∠ X Y Z) ≠ 0 := hcos_pos.ne'
    have hxy_ne : dist X Y ≠ 0 := hxy_pos.ne'
    have hyz_ne : dist Y Z ≠ 0 := hyz_pos.ne'
    field_simp [hcos_ne, hxy_ne, hyz_ne]
  have hang_eq : ∠ X Y (sideCenter X Y Z) = ∠ X Y Z :=
    angle_smul_right_of_pos X hr_pos hv.symm
  have hsum := angle_add_angle_add_angle_eq_pi (sideCenter X Y Z) (ne₁₂_of_not_collinear hnc).symm
  have hiso : ∠ (sideCenter X Y Z) X Y = ∠ (sideCenter X Y Z) Y X :=
    angle_eq_angle_of_dist_eq (dist_sideCenter_eq hnc)
  have hcent : ∠ X (sideCenter X Y Z) Y = π - 2 * ∠ X Y Z := by
    rw [angle_comm Y (sideCenter X Y Z) X, hiso,
      angle_comm (sideCenter X Y Z) Y X, hang_eq] at hsum
    linarith
  exact ⟨hrad, hcent⟩

private lemma sideCenter_closed_form_of_ge {X Y Z : P} (hnc : ¬Collinear ℝ ({X, Y, Z} : Set P))
    (hle : ∠ Y X Z ≤ ∠ X Y Z) :
    dist (sideCenter X Y Z) X = dist X Y / (2 * Real.cos (∠ Y X Z)) ∧
      ∠ X (sideCenter X Y Z) Y = π - 2 * ∠ Y X Z := by
  have hcf := sideCenter_closed_form_of_le (not_collinear_rot1 hnc) hle
  rw [dist_sideCenter_eq hnc, sideCenter_comm hnc, dist_comm X Y,
    angle_comm X (sideCenter Y X Z) Y]
  exact hcf

/-! ### Closed-form radii, central angles, and edge lengths -/

/-- The arc-length scaling factor `(\pi - 2\theta) / (2 \cos \theta)` for
`\theta \in [0, \pi / 2)`. -/
noncomputable def edgeScale (θ : ℝ) : ℝ :=
  (π - 2 * θ) / (2 * Real.cos θ)

theorem edgeScale_def : edgeScale = fun θ ↦ (π - 2 * θ) / (2 * Real.cos θ) := by rfl

@[simp]
theorem edgeScale_apply (θ : ℝ) : edgeScale θ = (π - 2 * θ) / (2 * Real.cos θ) := by rfl

theorem abRadius_eq_of_angleB_le_angleA {t : Triangle ℝ P} (h : angleB t ≤ angleA t) :
    abRadius t = sideAB t / (2 * Real.cos (angleB t)) := by
  rw [abRadius_def, abCenter_def, sideAB_def, angleB_def]
  exact (sideCenter_closed_form_of_le (not_collinear_vertices t)
    (by rwa [← angleB_def, ← angleA_def])).1

theorem abCentralAngle_eq_of_angleB_le_angleA {t : Triangle ℝ P} (h : angleB t ≤ angleA t) :
    abCentralAngle t = π - 2 * angleB t := by
  rw [abCentralAngle_def, abCenter_def, angleB_def]
  exact (sideCenter_closed_form_of_le (not_collinear_vertices t)
    (by rwa [← angleB_def, ← angleA_def])).2

theorem abEdgeLength_eq_of_angleB_le_angleA {t : Triangle ℝ P} (h : angleB t ≤ angleA t) :
    abEdgeLength t = sideAB t * (π - 2 * angleB t) / (2 * Real.cos (angleB t)) := by
  rw [abEdgeLength_def, abRadius_eq_of_angleB_le_angleA h, abCentralAngle_eq_of_angleB_le_angleA h]
  ring

theorem abRadius_eq_of_angleA_le_angleB {t : Triangle ℝ P} (h : angleA t ≤ angleB t) :
    abRadius t = sideAB t / (2 * Real.cos (angleA t)) := by
  rw [abRadius_def, abCenter_def, sideAB_def, angleA_def]
  exact (sideCenter_closed_form_of_ge (not_collinear_vertices t)
    (by rwa [← angleA_def, ← angleB_def])).1

theorem abCentralAngle_eq_of_angleA_le_angleB {t : Triangle ℝ P} (h : angleA t ≤ angleB t) :
    abCentralAngle t = π - 2 * angleA t := by
  rw [abCentralAngle_def, abCenter_def, angleA_def]
  exact (sideCenter_closed_form_of_ge (not_collinear_vertices t)
    (by rwa [← angleA_def, ← angleB_def])).2

theorem abEdgeLength_eq_of_angleA_le_angleB {t : Triangle ℝ P} (h : angleA t ≤ angleB t) :
    abEdgeLength t = sideAB t * (π - 2 * angleA t) / (2 * Real.cos (angleA t)) := by
  rw [abEdgeLength_def, abRadius_eq_of_angleA_le_angleB h, abCentralAngle_eq_of_angleA_le_angleB h]
  ring

theorem abEdgeLength_eq_min (t : Triangle ℝ P) :
    abEdgeLength t =
      sideAB t * (π - 2 * min (angleA t) (angleB t)) /
        (2 * Real.cos (min (angleA t) (angleB t))) := by
  rcases le_total (angleA t) (angleB t) with h | h
  · rw [min_eq_left h, abEdgeLength_eq_of_angleA_le_angleB h]
  · rw [min_eq_right h, abEdgeLength_eq_of_angleB_le_angleA h]

theorem abEdgeLength_eq_mul_edgeScale_min (t : Triangle ℝ P) :
    abEdgeLength t = sideAB t * edgeScale (min (angleA t) (angleB t)) := by
  rw [abEdgeLength_eq_min, edgeScale_apply, mul_div_assoc]

theorem bcRadius_eq_of_angleC_le_angleB {t : Triangle ℝ P} (h : angleC t ≤ angleB t) :
    bcRadius t = sideBC t / (2 * Real.cos (angleC t)) := by
  rw [bcRadius_def, bcCenter_def, sideBC_def, angleC_def]
  exact (sideCenter_closed_form_of_le (not_collinear_120 t)
    (by rw [← angleC_def, angle_comm (t.points 2), ← angleB_def]; exact h)).1

theorem bcCentralAngle_eq_of_angleC_le_angleB {t : Triangle ℝ P} (h : angleC t ≤ angleB t) :
    bcCentralAngle t = π - 2 * angleC t := by
  rw [bcCentralAngle_def, bcCenter_def, angleC_def]
  exact (sideCenter_closed_form_of_le (not_collinear_120 t)
    (by rw [← angleC_def, angle_comm (t.points 2), ← angleB_def]; exact h)).2

theorem bcEdgeLength_eq_of_angleC_le_angleB {t : Triangle ℝ P} (h : angleC t ≤ angleB t) :
    bcEdgeLength t = sideBC t * (π - 2 * angleC t) / (2 * Real.cos (angleC t)) := by
  rw [bcEdgeLength_def, bcRadius_eq_of_angleC_le_angleB h, bcCentralAngle_eq_of_angleC_le_angleB h]
  ring

theorem bcRadius_eq_of_angleB_le_angleC {t : Triangle ℝ P} (h : angleB t ≤ angleC t) :
    bcRadius t = sideBC t / (2 * Real.cos (angleB t)) := by
  rw [bcRadius_def, bcCenter_def, sideBC_def, angleB_def, angle_comm (t.points 0) (t.points 1)]
  exact (sideCenter_closed_form_of_ge (not_collinear_120 t)
    (by rw [angle_comm (t.points 2), ← angleB_def, ← angleC_def]; exact h)).1

theorem bcCentralAngle_eq_of_angleB_le_angleC {t : Triangle ℝ P} (h : angleB t ≤ angleC t) :
    bcCentralAngle t = π - 2 * angleB t := by
  rw [bcCentralAngle_def, bcCenter_def, angleB_def, angle_comm (t.points 0) (t.points 1)]
  exact (sideCenter_closed_form_of_ge (not_collinear_120 t)
    (by rw [angle_comm (t.points 2), ← angleB_def, ← angleC_def]; exact h)).2

theorem bcEdgeLength_eq_of_angleB_le_angleC {t : Triangle ℝ P} (h : angleB t ≤ angleC t) :
    bcEdgeLength t = sideBC t * (π - 2 * angleB t) / (2 * Real.cos (angleB t)) := by
  rw [bcEdgeLength_def, bcRadius_eq_of_angleB_le_angleC h, bcCentralAngle_eq_of_angleB_le_angleC h]
  ring

theorem bcEdgeLength_eq_min (t : Triangle ℝ P) :
    bcEdgeLength t =
      sideBC t * (π - 2 * min (angleB t) (angleC t)) /
        (2 * Real.cos (min (angleB t) (angleC t))) := by
  rcases le_total (angleB t) (angleC t) with h | h
  · rw [min_eq_left h, bcEdgeLength_eq_of_angleB_le_angleC h]
  · rw [min_eq_right h, bcEdgeLength_eq_of_angleC_le_angleB h]

theorem bcEdgeLength_eq_mul_edgeScale_min (t : Triangle ℝ P) :
    bcEdgeLength t = sideBC t * edgeScale (min (angleB t) (angleC t)) := by
  rw [bcEdgeLength_eq_min, edgeScale_apply, mul_div_assoc]

theorem caRadius_eq_of_angleA_le_angleC {t : Triangle ℝ P} (h : angleA t ≤ angleC t) :
    caRadius t = sideCA t / (2 * Real.cos (angleA t)) := by
  rw [caRadius_def, caCenter_def, sideCA_def, angleA_def, angle_comm (t.points 1) (t.points 0)]
  exact (sideCenter_closed_form_of_le (not_collinear_201 t)
    (by
      rw [angle_comm (t.points 2), ← angleA_def, angle_comm (t.points 0), ← angleC_def]
      exact h)).1

theorem caCentralAngle_eq_of_angleA_le_angleC {t : Triangle ℝ P} (h : angleA t ≤ angleC t) :
    caCentralAngle t = π - 2 * angleA t := by
  rw [caCentralAngle_def, caCenter_def, angleA_def, angle_comm (t.points 1) (t.points 0)]
  exact (sideCenter_closed_form_of_le (not_collinear_201 t)
    (by
      rw [angle_comm (t.points 2), ← angleA_def, angle_comm (t.points 0), ← angleC_def]
      exact h)).2

theorem caEdgeLength_eq_of_angleA_le_angleC {t : Triangle ℝ P} (h : angleA t ≤ angleC t) :
    caEdgeLength t = sideCA t * (π - 2 * angleA t) / (2 * Real.cos (angleA t)) := by
  rw [caEdgeLength_def, caRadius_eq_of_angleA_le_angleC h, caCentralAngle_eq_of_angleA_le_angleC h]
  ring

theorem caRadius_eq_of_angleC_le_angleA {t : Triangle ℝ P} (h : angleC t ≤ angleA t) :
    caRadius t = sideCA t / (2 * Real.cos (angleC t)) := by
  rw [caRadius_def, caCenter_def, sideCA_def, angleC_def, angle_comm (t.points 1) (t.points 2)]
  exact (sideCenter_closed_form_of_ge (not_collinear_201 t)
    (by
      rw [angle_comm (t.points 0), ← angleC_def, angle_comm (t.points 2), ← angleA_def]
      exact h)).1

theorem caCentralAngle_eq_of_angleC_le_angleA {t : Triangle ℝ P} (h : angleC t ≤ angleA t) :
    caCentralAngle t = π - 2 * angleC t := by
  rw [caCentralAngle_def, caCenter_def, angleC_def, angle_comm (t.points 1) (t.points 2)]
  exact (sideCenter_closed_form_of_ge (not_collinear_201 t)
    (by
      rw [angle_comm (t.points 0), ← angleC_def, angle_comm (t.points 2), ← angleA_def]
      exact h)).2

theorem caEdgeLength_eq_of_angleC_le_angleA {t : Triangle ℝ P} (h : angleC t ≤ angleA t) :
    caEdgeLength t = sideCA t * (π - 2 * angleC t) / (2 * Real.cos (angleC t)) := by
  rw [caEdgeLength_def, caRadius_eq_of_angleC_le_angleA h, caCentralAngle_eq_of_angleC_le_angleA h]
  ring

theorem caEdgeLength_eq_min (t : Triangle ℝ P) :
    caEdgeLength t =
      sideCA t * (π - 2 * min (angleC t) (angleA t)) /
        (2 * Real.cos (min (angleC t) (angleA t))) := by
  rcases le_total (angleC t) (angleA t) with h | h
  · rw [min_eq_left h, caEdgeLength_eq_of_angleC_le_angleA h]
  · rw [min_eq_right h, caEdgeLength_eq_of_angleA_le_angleC h]

theorem caEdgeLength_eq_mul_edgeScale_min (t : Triangle ℝ P) :
    caEdgeLength t = sideCA t * edgeScale (min (angleC t) (angleA t)) := by
  rw [caEdgeLength_eq_min, edgeScale_apply, mul_div_assoc]

/-! ### Right-angled closed forms (`IsRightAtC`) -/

theorem IsRightAtC.bcRadius_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcRadius t = sideAB t / 2 := by
  rw [bcRadius_def, h.bcCenter_eq_midpoint, dist_comm, dist_right_midpoint, ← sideAB_def,
    Real.norm_ofNat]
  ring

theorem IsRightAtC.caRadius_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    caRadius t = sideAB t / 2 := by
  rw [caRadius_def, caCenter_def, dist_sideCenter_eq (not_collinear_201 t), ← caCenter_def,
    h.caCenter_eq_midpoint, dist_comm, dist_left_midpoint, ← sideAB_def, Real.norm_ofNat]
  ring

theorem IsRightAtC.bcCentralAngle_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcCentralAngle t = 2 * angleA t := by
  have hle : angleB t ≤ angleC t := by
    rw [h]
    exact h.angleB_lt_pi_div_two.le
  rw [bcCentralAngle_eq_of_angleB_le_angleC hle]
  linarith [h.angleA_add_angleB]

theorem IsRightAtC.caCentralAngle_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    caCentralAngle t = 2 * angleB t := by
  have hle : angleA t ≤ angleC t := by
    rw [h]
    exact h.angleA_lt_pi_div_two.le
  rw [caCentralAngle_eq_of_angleA_le_angleC hle]
  linarith [h.angleA_add_angleB]

theorem IsRightAtC.bcEdgeLength_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcEdgeLength t = sideAB t * angleA t := by
  rw [bcEdgeLength_def, h.bcRadius_eq, h.bcCentralAngle_eq]
  ring

theorem IsRightAtC.caEdgeLength_eq {t : Triangle ℝ P} (h : IsRightAtC t) :
    caEdgeLength t = sideAB t * angleB t := by
  rw [caEdgeLength_def, h.caRadius_eq, h.caCentralAngle_eq]
  ring

theorem IsRightAtC.bcEdgeLength_eq_arctan {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcEdgeLength t = sideAB t * (π / 2 - Real.arctan (sideCA t / sideBC t)) := by
  have hA : angleA t = π / 2 - Real.arctan (sideCA t / sideBC t) := by
    linarith [h.angleA_add_angleB, h.angleB_eq_arctan]
  rw [h.bcEdgeLength_eq, hA]

theorem IsRightAtC.caEdgeLength_eq_arctan {t : Triangle ℝ P} (h : IsRightAtC t) :
    caEdgeLength t = sideAB t * Real.arctan (sideCA t / sideBC t) := by
  rw [h.caEdgeLength_eq, h.angleB_eq_arctan]

theorem IsRightAtC.abRadius_eq_of_sideBC_le_sideCA {t : Triangle ℝ P} (h : IsRightAtC t)
    (hle : sideBC t ≤ sideCA t) :
    abRadius t = (sideBC t ^ 2 + sideCA t ^ 2) / (2 * sideCA t) := by
  have hAB : angleA t ≤ angleB t := (angleA_le_angleB_iff_sideBC_le_sideCA t).mpr hle
  rw [abRadius_eq_of_angleA_le_angleB hAB]
  have hcosA : Real.cos (angleA t) = sideCA t / sideAB t := by
    have hA : angleA t = π / 2 - angleB t := by linarith [h.angleA_add_angleB]
    rw [hA, Real.cos_pi_div_two_sub, h.sin_angleB]
  rw [hcosA, ← h.pythagorean]
  have hab : sideAB t ≠ 0 := (sideAB_pos t).ne'
  have hca : sideCA t ≠ 0 := (sideCA_pos t).ne'
  field_simp [hab, hca]

theorem IsRightAtC.abRadius_eq_of_sideCA_le_sideBC {t : Triangle ℝ P} (h : IsRightAtC t)
    (hle : sideCA t ≤ sideBC t) :
    abRadius t = (sideBC t ^ 2 + sideCA t ^ 2) / (2 * sideBC t) := by
  have hBA : angleB t ≤ angleA t := (angleB_le_angleA_iff_sideCA_le_sideBC t).mpr hle
  rw [abRadius_eq_of_angleB_le_angleA hBA, h.cos_angleB, ← h.pythagorean]
  have hab : sideAB t ≠ 0 := (sideAB_pos t).ne'
  have hbc : sideBC t ≠ 0 := (sideBC_pos t).ne'
  field_simp [hab, hbc]

theorem IsRightAtC.abEdgeLength_eq_of_sideBC_le_sideCA {t : Triangle ℝ P} (h : IsRightAtC t)
    (hle : sideBC t ≤ sideCA t) :
    abEdgeLength t =
      (sideBC t ^ 2 + sideCA t ^ 2) / sideCA t * Real.arctan (sideCA t / sideBC t) := by
  have hAB : angleA t ≤ angleB t := (angleA_le_angleB_iff_sideBC_le_sideCA t).mpr hle
  rw [abEdgeLength_def, h.abRadius_eq_of_sideBC_le_sideCA hle,
    abCentralAngle_eq_of_angleA_le_angleB hAB]
  have hang : π - 2 * angleA t = 2 * Real.arctan (sideCA t / sideBC t) := by
    linarith [h.angleA_add_angleB, h.angleB_eq_arctan]
  rw [hang]
  ring

theorem IsRightAtC.abEdgeLength_eq_of_sideCA_le_sideBC {t : Triangle ℝ P} (h : IsRightAtC t)
    (hle : sideCA t ≤ sideBC t) :
    abEdgeLength t =
      (sideBC t ^ 2 + sideCA t ^ 2) / sideBC t * (π / 2 - Real.arctan (sideCA t / sideBC t)) := by
  have hBA : angleB t ≤ angleA t := (angleB_le_angleA_iff_sideCA_le_sideBC t).mpr hle
  rw [abEdgeLength_def, h.abRadius_eq_of_sideCA_le_sideBC hle,
    abCentralAngle_eq_of_angleB_le_angleA hBA]
  have hang : π - 2 * angleB t = 2 * (π / 2 - Real.arctan (sideCA t / sideBC t)) := by
    linarith [h.angleB_eq_arctan]
  rw [hang]
  ring

/-! ### Equilateral specialization -/

theorem equilateral_angles {t : Triangle ℝ P} (heq : t.Equilateral) :
    angleA t = π / 3 ∧ angleB t = π / 3 ∧ angleC t = π / 3 := by
  rcases heq with ⟨r, hr⟩
  have hs1 : sideCA t = sideBC t := by
    rw [sideCA_def, sideBC_def, hr 2 0 (by decide), hr 1 2 (by decide)]
  have hs2 : sideAB t = sideCA t := by
    rw [sideAB_def, sideCA_def, hr 0 1 (by decide), hr 2 0 (by decide)]
  have ha1 : angleB t = angleA t := (angleB_eq_angleA_iff_sideCA_eq_sideBC t).mpr hs1
  have ha2 : angleC t = angleB t := (angleC_eq_angleB_iff_sideAB_eq_sideCA t).mpr hs2
  have hsum := angleA_add_angleB_add_angleC t
  refine ⟨by linarith, by linarith, by linarith⟩

theorem equilateral_edgeLength {t : Triangle ℝ P} (heq : t.Equilateral) :
    abEdgeLength t = π * sideAB t / 3 ∧
      bcEdgeLength t = π * sideAB t / 3 ∧
      caEdgeLength t = π * sideAB t / 3 := by
  rcases equilateral_angles heq with ⟨hA, hB, hC⟩
  rcases heq with ⟨r, hr⟩
  have hsideBC : sideBC t = sideAB t := by
    rw [sideBC_def, sideAB_def, hr 1 2 (by decide), hr 0 1 (by decide)]
  have hsideCA : sideCA t = sideAB t := by
    rw [sideCA_def, sideAB_def, hr 2 0 (by decide), hr 0 1 (by decide)]
  have hAB := abEdgeLength_eq_of_angleB_le_angleA (by linarith)
  have hBC := bcEdgeLength_eq_of_angleB_le_angleC (by linarith)
  have hCA := caEdgeLength_eq_of_angleA_le_angleC (by linarith)
  rw [hB, Real.cos_pi_div_three] at hAB
  rw [hB, Real.cos_pi_div_three, hsideBC] at hBC
  rw [hA, Real.cos_pi_div_three, hsideCA] at hCA
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Analytic monotonicity of `edgeScale` -/

private lemma prop25_aux_pos {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β < α) (hα : α < π / 2) :
    0 < (π - 2 * β) * Real.cos α - (π - 2 * α) * Real.cos β := by
  let f : ℝ → ℝ := fun x ↦ (π - 2 * β) * Real.cos x - (π - 2 * x) * Real.cos β
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (-(π - 2 * β) * Real.sin x + 2 * Real.cos β) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ (π - 2 * β) * Real.cos x)
        ((π - 2 * β) * (-Real.sin x)) x :=
      (Real.hasDerivAt_cos x).const_mul (π - 2 * β)
    have h2 : HasDerivAt (fun x : ℝ ↦ (π - 2 * x) * Real.cos β) ((-2 : ℝ) * Real.cos β) x := by
      have hlin : HasDerivAt (fun x : ℝ ↦ π - 2 * x) (-2 : ℝ) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_sub π
      exact hlin.mul_const (Real.cos β)
    convert h1.sub h2 using 1
    ring
  have hderiv_eq : deriv f = fun x ↦ -(π - 2 * β) * Real.sin x + 2 * Real.cos β :=
    funext fun x ↦ (hf_deriv x).deriv
  have hf_deriv2 : ∀ x : ℝ, deriv^[2] f x = -(π - 2 * β) * Real.cos x := by
    intro x
    change deriv (deriv f) x = _
    rw [hderiv_eq]
    have hd : HasDerivAt (fun x : ℝ ↦ -(π - 2 * β) * Real.sin x + 2 * Real.cos β)
        (-(π - 2 * β) * Real.cos x) x := by
      convert ((Real.hasDerivAt_sin x).const_mul (-(π - 2 * β))).add_const (2 * Real.cos β)
        using 1
    exact hd.deriv
  have hconc : StrictConcaveOn ℝ (Set.Icc β (π / 2)) f := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc β (π / 2)) (by fun_prop) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hf_deriv2 x]
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hcoeff_pos : 0 < π - 2 * β := by linarith
    nlinarith
  set a : ℝ := (π - 2 * α) / (π - 2 * β)
  set b : ℝ := (2 * α - 2 * β) / (π - 2 * β)
  have hden : 0 < π - 2 * β := by linarith
  have ha : 0 < a := div_pos (by linarith) hden
  have hb : 0 < b := div_pos (by linarith) hden
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
  have hpt : a • β + b • (π / 2) = α := by
    rw [smul_eq_mul, smul_eq_mul]
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hlt := hconc.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith) ha hb hab
  have hfb : f β = 0 := by dsimp [f]; ring
  have hfpi : f (π / 2) = 0 := by
    dsimp [f]
    rw [Real.cos_pi_div_two]
    ring
  rw [hpt, hfb, hfpi, smul_zero, smul_zero, add_zero] at hlt
  exact hlt

theorem edgeScale_strictAntiOn : StrictAntiOn edgeScale (Set.Ico 0 (π / 2)) := by
  intro β hβ α hα hβα
  rw [edgeScale_apply, edgeScale_apply]
  have hcosβ : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩
  have hcosα : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have haux := prop25_aux_pos hβ.1 hβα hα.2
  linarith

theorem edgeScale_lt_edgeScale {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β < α) (hα : α < π / 2) :
    edgeScale α < edgeScale β :=
  edgeScale_strictAntiOn ⟨hβ0, by linarith⟩ ⟨by linarith, hα⟩ hβα

theorem edgeScale_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π / 2) : 0 < edgeScale θ := by
  rw [edgeScale_apply]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  exact div_pos (by linarith) (by positivity)

theorem one_lt_edgeScale {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π / 2) : 1 < edgeScale θ := by
  rw [edgeScale_apply]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  rw [one_lt_div (by positivity)]
  have hu : 0 < π / 2 - θ := by linarith
  have hsin := Real.sin_lt hu
  rw [Real.sin_pi_div_two_sub] at hsin
  linarith

theorem edgeScale_zero : edgeScale 0 = π / 2 := by
  rw [edgeScale_apply, Real.cos_zero]
  ring

theorem edgeScale_lt_pi_div_two {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π / 2) :
    edgeScale θ < π / 2 := by
  simpa only [edgeScale_zero] using edgeScale_lt_edgeScale le_rfl hθ0 hθ

/-! ### Proposition 2.3: Edge ratios of famous right-angled triangles -/

private lemma IsRightAtC.sideAB_eq_sqrt_two_mul_sideBC {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 4) :
    sideAB t = √2 * sideBC t := by
  have hcos := h.cos_angleB
  rw [hB, Real.cos_pi_div_four] at hcos
  have hab_ne : sideAB t ≠ 0 := (sideAB_pos t).ne'
  have hmul : √2 * sideAB t = 2 * sideBC t := by
    field_simp [hab_ne] at hcos
    linarith
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : 2 * sideAB t = 2 * (√2 * sideBC t) := by
    calc
      2 * sideAB t = (√2 * √2) * sideAB t := by rw [hsq]
      _ = √2 * (√2 * sideAB t) := by ring
      _ = √2 * (2 * sideBC t) := by rw [hmul]
      _ = 2 * (√2 * sideBC t) := by ring
  linarith

private lemma IsRightAtC.sideAB_eq_two_mul_sideBC {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 3) :
    sideAB t = 2 * sideBC t := by
  have hcos := h.cos_angleB
  rw [hB, Real.cos_pi_div_three] at hcos
  have hab_ne : sideAB t ≠ 0 := (sideAB_pos t).ne'
  field_simp [hab_ne] at hcos
  linarith

theorem IsRightAtC.abEdgeLength_eq_of_angleB_pi_div_four {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 4) :
    abEdgeLength t = π * sideBC t / 2 := by
  have hA : angleA t = π / 4 := by linarith [h.angleA_add_angleB]
  have hab := h.sideAB_eq_sqrt_two_mul_sideBC hB
  rw [abEdgeLength_eq_of_angleB_le_angleA (by linarith), hB, hab, Real.cos_pi_div_four]
  have h2 : √2 ≠ 0 := by positivity
  field_simp [h2]
  ring

theorem IsRightAtC.bcEdgeLength_eq_of_angleB_pi_div_four {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 4) :
    bcEdgeLength t = √2 * π * sideBC t / 4 := by
  have hA : angleA t = π / 4 := by linarith [h.angleA_add_angleB]
  have hab := h.sideAB_eq_sqrt_two_mul_sideBC hB
  rw [h.bcEdgeLength_eq, hab, hA]
  ring

theorem IsRightAtC.caEdgeLength_eq_of_angleB_pi_div_four {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 4) :
    caEdgeLength t = √2 * π * sideBC t / 4 := by
  have hab := h.sideAB_eq_sqrt_two_mul_sideBC hB
  rw [h.caEdgeLength_eq, hab, hB]
  ring

/-- Proposition 2.3 (1) (``): in a right-angled bulging triangle with
`\angle ABC = \pi / 4`, the edge lengths satisfy
`|\widetilde{AB}| : |\widetilde{BC}| : |\widetilde{CA}| = \sqrt{2} : 1 : 1`. -/
theorem prop_edgeratio_one {t : Triangle ℝ P} (h : IsRightAtC t) (hB : angleB t = π / 4) :
    abEdgeLength t = √2 * bcEdgeLength t ∧ bcEdgeLength t = caEdgeLength t := by
  rw [h.abEdgeLength_eq_of_angleB_pi_div_four hB, h.bcEdgeLength_eq_of_angleB_pi_div_four hB,
    h.caEdgeLength_eq_of_angleB_pi_div_four hB]
  refine ⟨?_, rfl⟩
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    π * sideBC t / 2 = (√2 * √2) * π * sideBC t / 4 := by rw [hsq]; ring
    _ = √2 * (√2 * π * sideBC t / 4) := by ring

theorem IsRightAtC.abEdgeLength_eq_of_angleB_pi_div_three {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 3) :
    abEdgeLength t = (4 * √3 / 9) * π * sideBC t := by
  have hA : angleA t = π / 6 := by linarith [h.angleA_add_angleB]
  have hab := h.sideAB_eq_two_mul_sideBC hB
  rw [abEdgeLength_eq_of_angleA_le_angleB (by linarith [Real.pi_pos]), hA, hab,
    Real.cos_pi_div_six]
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ≠ 0 := by positivity
  field_simp [h3]
  rw [hsq]
  ring

theorem IsRightAtC.bcEdgeLength_eq_of_angleB_pi_div_three {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 3) :
    bcEdgeLength t = (1 / 3) * π * sideBC t := by
  have hA : angleA t = π / 6 := by linarith [h.angleA_add_angleB]
  have hab := h.sideAB_eq_two_mul_sideBC hB
  rw [h.bcEdgeLength_eq, hab, hA]
  ring

theorem IsRightAtC.caEdgeLength_eq_of_angleB_pi_div_three {t : Triangle ℝ P} (h : IsRightAtC t)
    (hB : angleB t = π / 3) :
    caEdgeLength t = (2 / 3) * π * sideBC t := by
  have hab := h.sideAB_eq_two_mul_sideBC hB
  rw [h.caEdgeLength_eq, hab, hB]
  ring

/-- Proposition 2.3 (2) (``): in a right-angled bulging triangle with
`\angle ABC = \pi / 3`, the edge lengths satisfy
`|\widetilde{AB}| : |\widetilde{BC}| : |\widetilde{CA}| = 4 : \sqrt{3} : 2\sqrt{3}`. -/
theorem prop_edgeratio_two {t : Triangle ℝ P} (h : IsRightAtC t) (hB : angleB t = π / 3) :
    √3 * abEdgeLength t = 4 * bcEdgeLength t ∧ 2 * bcEdgeLength t = caEdgeLength t := by
  rw [h.abEdgeLength_eq_of_angleB_pi_div_three hB, h.bcEdgeLength_eq_of_angleB_pi_div_three hB,
    h.caEdgeLength_eq_of_angleB_pi_div_three hB]
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, by ring⟩
  calc
    √3 * ((4 * √3 / 9) * π * sideBC t) = (4 * (√3 * √3) / 9) * π * sideBC t := by ring
    _ = 4 * ((1 / 3) * π * sideBC t) := by rw [hsq]; ring

theorem prop_edgeratio_two_div {t : Triangle ℝ P} (h : IsRightAtC t) (hB : angleB t = π / 3) :
    abEdgeLength t / 4 = bcEdgeLength t / √3 ∧
      bcEdgeLength t / √3 = caEdgeLength t / (2 * √3) := by
  have hrat := prop_edgeratio_two h hB
  have h3 : √3 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · field_simp [h3]
    linarith [hrat.1]
  · field_simp [h3]
    linarith [hrat.2]

/-! ### Proposition 2.4: Isosceles bulging triangles -/

theorem isosceles_abRadius_eq_caRadius {t : Triangle ℝ P} (h : angleB t = angleC t) :
    abRadius t = caRadius t := by
  have hside : sideAB t = sideCA t := (angleC_eq_angleB_iff_sideAB_eq_sideCA t).mp h.symm
  rcases le_total (angleA t) (angleB t) with hAB | hBA
  · have hAC : angleA t ≤ angleC t := by linarith
    rw [abRadius_eq_of_angleA_le_angleB hAB, caRadius_eq_of_angleA_le_angleC hAC, hside]
  · have hCA : angleC t ≤ angleA t := by linarith
    rw [abRadius_eq_of_angleB_le_angleA hBA, caRadius_eq_of_angleC_le_angleA hCA, hside, h]

theorem isosceles_abCentralAngle_eq_caCentralAngle {t : Triangle ℝ P}
    (h : angleB t = angleC t) :
    abCentralAngle t = caCentralAngle t := by
  rcases le_total (angleA t) (angleB t) with hAB | hBA
  · have hAC : angleA t ≤ angleC t := by linarith
    rw [abCentralAngle_eq_of_angleA_le_angleB hAB, caCentralAngle_eq_of_angleA_le_angleC hAC]
  · have hCA : angleC t ≤ angleA t := by linarith
    rw [abCentralAngle_eq_of_angleB_le_angleA hBA, caCentralAngle_eq_of_angleC_le_angleA hCA, h]

/-- Proposition 2.4: in an isosceles bulging triangle with `\angle ABC = \angle BCA`
(equivalently `|\overline{AB}| = |\overline{CA}|`), we have
`|\widetilde{AB}| = |\widetilde{CA}|`. -/
theorem isosceles_edgeLength_eq {t : Triangle ℝ P} (h : angleB t = angleC t) :
    abEdgeLength t = caEdgeLength t := by
  rw [abEdgeLength_def, caEdgeLength_def, isosceles_abRadius_eq_caRadius h,
    isosceles_abCentralAngle_eq_caCentralAngle h]

theorem isosceles_edgeLength_eq_of_side_eq {t : Triangle ℝ P} (h : sideAB t = sideCA t) :
    abEdgeLength t = caEdgeLength t :=
  isosceles_edgeLength_eq ((angleC_eq_angleB_iff_sideAB_eq_sideCA t).mpr h).symm

/-! ### Proposition 2.5 and Proposition 2.6: Angle-length monotonicity and converse -/

/-- Proposition 2.5 (``): if `\angle ABC < \angle BCA \le \pi / 2`, then
`|\widetilde{CA}| < |\widetilde{AB}|`. -/
theorem prop_ang_leng {t : Triangle ℝ P} (hBC : angleB t < angleC t) (hC : angleC t ≤ π / 2) :
    caEdgeLength t < abEdgeLength t := by
  have hside : sideCA t < sideAB t := (angleB_lt_angleC_iff_sideCA_lt_sideAB t).mp hBC
  have hA_pos : 0 < angleA t := angleA_pos t
  have hB_pos : 0 < angleB t := angleB_pos t
  have hca_pos : 0 < sideCA t := sideCA_pos t
  rcases le_total (angleA t) (angleB t) with hAB | hBA
  · have hAC : angleA t ≤ angleC t := by linarith
    have hA_lt : angleA t < π / 2 := by linarith
    have hscale : 0 < edgeScale (angleA t) := edgeScale_pos hA_pos.le hA_lt
    rw [caEdgeLength_eq_mul_edgeScale_min, abEdgeLength_eq_mul_edgeScale_min,
      min_eq_right hAC, min_eq_left hAB]
    exact mul_lt_mul_of_pos_right hside hscale
  · rcases le_total (angleA t) (angleC t) with hAC | hCA
    · have hA_lt : angleA t < π / 2 := by
        by_contra! hge
        have hsum := angleA_add_angleB_add_angleC t
        have hC_ge : π / 2 ≤ angleC t := by linarith
        linarith
      have hscaleA : 0 < edgeScale (angleA t) := edgeScale_pos hA_pos.le hA_lt
      rw [caEdgeLength_eq_mul_edgeScale_min, abEdgeLength_eq_mul_edgeScale_min,
        min_eq_right hAC, min_eq_right hBA]
      rcases eq_or_lt_of_le hBA with hBAeq | hBAlt
      · rw [hBAeq]
        exact mul_lt_mul_of_pos_right hside hscaleA
      · have hsc_lt : edgeScale (angleA t) < edgeScale (angleB t) :=
          edgeScale_lt_edgeScale hB_pos.le hBAlt hA_lt
        calc
          sideCA t * edgeScale (angleA t) < sideAB t * edgeScale (angleA t) :=
            mul_lt_mul_of_pos_right hside hscaleA
          _ < sideAB t * edgeScale (angleB t) :=
            mul_lt_mul_of_pos_left hsc_lt (sideAB_pos t)
    · have hC_lt : angleC t < π / 2 := by
        by_contra! hge
        have hsum := angleA_add_angleB_add_angleC t
        linarith
      have hscaleC : 0 < edgeScale (angleC t) := edgeScale_pos (angleC_pos t).le hC_lt
      have hsc_lt : edgeScale (angleC t) < edgeScale (angleB t) :=
        edgeScale_lt_edgeScale hB_pos.le hBC hC_lt
      rw [caEdgeLength_eq_mul_edgeScale_min, abEdgeLength_eq_mul_edgeScale_min,
        min_eq_left hCA, min_eq_right hBA]
      calc
        sideCA t * edgeScale (angleC t) < sideAB t * edgeScale (angleC t) :=
          mul_lt_mul_of_pos_right hside hscaleC
        _ < sideAB t * edgeScale (angleB t) :=
          mul_lt_mul_of_pos_left hsc_lt (sideAB_pos t)

/-- Proposition 2.6 (weak-minimum form): if `\angle BAC` is a minimum interior angle of
`\triangle ABC` (`\angle BAC \le \angle ABC` and `\angle BAC \le \angle BCA`), then
`|\widetilde{CA}| < |\widetilde{AB}|` implies `\angle ABC < \angle BCA`. -/
theorem prop_ang_leng_converse_of_le {t : Triangle ℝ P}
    (hAB : angleA t ≤ angleB t) (hAC : angleA t ≤ angleC t)
    (hlen : caEdgeLength t < abEdgeLength t) :
    angleB t < angleC t := by
  have hA_lt : angleA t < π / 2 := by
    have hsum := angleA_add_angleB_add_angleC t
    linarith [Real.pi_pos]
  have hscale : 0 < edgeScale (angleA t) := edgeScale_pos (angleA_pos t).le hA_lt
  rw [caEdgeLength_eq_mul_edgeScale_min, abEdgeLength_eq_mul_edgeScale_min,
    min_eq_right hAC, min_eq_left hAB] at hlen
  have hside : sideCA t < sideAB t := lt_of_mul_lt_mul_right hlen hscale.le
  exact (angleB_lt_angleC_iff_sideCA_lt_sideAB t).mpr hside

/-- Proposition 2.6: if `\angle BAC` is strictly smaller than both `\angle ABC` and `\angle BCA`,
then `|\widetilde{CA}| < |\widetilde{AB}|` implies `\angle ABC < \angle BCA`. -/
theorem prop_ang_leng_converse {t : Triangle ℝ P}
    (hAB : angleA t < angleB t) (hAC : angleA t < angleC t)
    (hlen : caEdgeLength t < abEdgeLength t) :
    angleB t < angleC t :=
  prop_ang_leng_converse_of_le hAB.le hAC.le hlen

end Papers.arxiv_2108_07725
