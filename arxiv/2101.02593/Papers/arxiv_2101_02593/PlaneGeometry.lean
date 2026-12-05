module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Relationships Between
   Circles Inscribed in Triangles and Related Curvilinear Triangles", arXiv:2101.02593 (v1),
   https://arxiv.org/abs/2101.02593. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02593.IncircleExistence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.Sphere.Power

/-!
# Planar Triangle Inradius, Arc Angle, and Chord-Extension Lemmas

This module provides coordinate, trigonometric, and transformation lemmas for planar triangles,
circular arcs (`arcAngle`, `arcMidpoint`, `segmentHeight`), and chord extensions
(`Sphere.secondInter`):

* `plane_line_infDist` and `det_ne_zero_of_not_collinear`: Euclidean point-to-line distance and
  non-degeneracy of the `2 × 2` determinant for non-collinear triples.
* `mkTriangle_inradius_eq`, `tan_half_angle_eq`, `mkTriangle_inradius_mul_tan_half_angle`, and
  `mkTriangle_inradius_trig`: exact coordinate and trigonometric formulas for the inradius `r`
  and half-angle tangent `tan(α / 2)` of a triangle in `Plane`.
* `arcAngle_map`, `arcAngle_homothety`, `std_arcMidpoint`, `std_arcAngle`, `std_segmentHeight`,
  and `arcAngle_eq_two_mul_inscribed_angle`: transformation laws and the inscribed-angle theorem
  `arcAngle C A B P = 2 * ∠ A C' B`.
* `secondInter_sbtw_of_dist_lt`: strict betweenness `Sbtw ℝ A P (C.secondInter A (P -ᵥ A))`
  when `P` lies strictly inside `C`.

## Main declarations

* `Papers.arxiv_2101_02593.mkTriangle_inradius_eq`
* `Papers.arxiv_2101_02593.tan_half_angle_eq`
* `Papers.arxiv_2101_02593.mkTriangle_inradius_mul_tan_half_angle`
* `Papers.arxiv_2101_02593.mkTriangle_inradius_trig`
* `Papers.arxiv_2101_02593.arcAngle_eq_two_mul_inscribed_angle`
* `Papers.arxiv_2101_02593.secondInter_sbtw_of_dist_lt`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Sections 1–2):
  - Triangle inradius and inscribed-angle preliminaries supporting Theorems 2.1–2.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

/-- Distance from a point `X` to `line[ℝ, Q, R]` in `Plane` when `Q ≠ R`. -/
lemma plane_line_infDist {Q R X : Plane} (hQR : Q ≠ R) :
    Metric.infDist X (line[ℝ, Q, R] : Set Plane) =
      |(R 1 - Q 1) * (X 0 - Q 0) - (R 0 - Q 0) * (X 1 - Q 1)| / dist Q R := by
  have hne : 0 < (R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2 := by
    have hpos : 0 < dist R Q ^ 2 := sq_pos_of_ne_zero (dist_ne_zero.2 hQR.symm)
    rwa [dist_sq_plane] at hpos
  have hQ : Q = mkPlane (Q 0) (Q 1) := plane_ext rfl rfl
  have hR : R = mkPlane (R 0) (R 1) := plane_ext rfl rfl
  have hX : X = mkPlane (X 0) (X 1) := plane_ext rfl rfl
  have hd : √((R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2) = dist Q R := by
    rw [← dist_sq_plane, Real.sqrt_sq dist_nonneg, dist_comm]
  conv_lhs => rw [hX, hQ, hR]
  rw [std_line_infDist hne]
  change |(R 1 - Q 1) * (X 0 - Q 0) - (R 0 - Q 0) * (X 1 - Q 1)| /
      √((R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2) = _
  rw [hd]

private lemma det_abs_cyc0 (A B P : Plane) :
    |(P 1 - B 1) * (A 0 - B 0) - (P 0 - B 0) * (A 1 - B 1)| =
      |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| := by
  have h : (P 1 - B 1) * (A 0 - B 0) - (P 0 - B 0) * (A 1 - B 1) =
      -((A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)) := by ring
  rw [h, abs_neg]

private lemma det_abs_cyc1 (A B P : Plane) :
    |(P 1 - A 1) * (B 0 - A 0) - (P 0 - A 0) * (B 1 - A 1)| =
      |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| := by
  have h : (P 1 - A 1) * (B 0 - A 0) - (P 0 - A 0) * (B 1 - A 1) =
      (A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0) := by ring
  rw [h]

private lemma det_abs_cyc2 (A B P : Plane) :
    |(B 1 - A 1) * (P 0 - A 0) - (B 0 - A 0) * (P 1 - A 1)| =
      |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| := by
  have h : (B 1 - A 1) * (P 0 - A 0) - (B 0 - A 0) * (P 1 - A 1) =
      -((A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)) := by ring
  rw [h, abs_neg]

lemma det_ne_zero_of_not_collinear {A B P : Plane}
    (h : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    (A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0) ≠ 0 := by
  intro h0
  apply h
  have hP : P ∈ ({A, B, P} : Set Plane) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [collinear_iff_of_mem hP]
  by_cases hA : A = P
  · refine ⟨B -ᵥ P, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp [hA]⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · refine ⟨A -ᵥ P, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxA | hxB | hxP
    · rw [hxA]; exact ⟨1, by simp⟩
    · rw [hxB]
      by_cases hx0 : A 0 - P 0 = 0
      · have hy0 : A 1 - P 1 ≠ 0 :=
          fun hy ↦ hA (plane_ext (sub_eq_zero.1 hx0) (sub_eq_zero.1 hy))
        refine ⟨(B 1 - P 1) / (A 1 - P 1), plane_ext ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            vsub_eq_sub, PiLp.sub_apply, smul_eq_mul, hx0, mul_zero, zero_add]
          have hmul : (B 0 - P 0) * (A 1 - P 1) = 0 := by
            linear_combination -h0 + (B 1 - P 1) * hx0
          rcases mul_eq_zero.1 hmul with hb0 | hy
          · linarith
          · exact absurd hy hy0
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            vsub_eq_sub, PiLp.sub_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hy0, sub_add_cancel]
      · refine ⟨(B 0 - P 0) / (A 0 - P 0), plane_ext ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            vsub_eq_sub, PiLp.sub_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hx0, sub_add_cancel]
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            vsub_eq_sub, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx0]
          linarith
    · rw [hxP]; exact ⟨0, by simp⟩

/-- Exact coordinate formula for the inradius of `mkTriangle h`: twice the area divided by the
perimeter. -/
lemma mkTriangle_inradius_eq {A B P : Plane} (h : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    (mkTriangle h).inradius =
      |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| /
        (dist B P + dist A P + dist A B) := by
  set t := mkTriangle h
  have hBP : B ≠ P := fun hbp ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {A, P} := by ext x; simp [hbp]
    rw [hset]; exact collinear_pair ℝ A P)
  have hAP : A ≠ P := fun hap ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {B, P} := by ext x; simp [hap, or_comm]
    rw [hset]; exact collinear_pair ℝ B P)
  have hAB : A ≠ B := fun hab ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {B, P} := by ext x; simp [hab]
    rw [hset]; exact collinear_pair ℝ B P)
  have hh0 : t.height 0 =
      |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| / dist B P := by
    rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
      EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
    have hr : affineSpan ℝ (Set.range (t.faceOpposite 0).points) = line[ℝ, B, P] := by
      congr 1
      ext x
      simp only [Affine.Simplex.range_faceOpposite_points, Set.mem_image, Set.mem_compl_iff,
        Set.mem_singleton_iff, Set.mem_insert_iff, t]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact absurd rfl hi
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rw [hr, mkTriangle_points_zero, plane_line_infDist hBP, det_abs_cyc0]
  have hh1 : t.height 1 =
      |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| / dist A P := by
    rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
      EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
    have hr : affineSpan ℝ (Set.range (t.faceOpposite 1).points) = line[ℝ, A, P] := by
      congr 1
      ext x
      simp only [Affine.Simplex.range_faceOpposite_points, Set.mem_image, Set.mem_compl_iff,
        Set.mem_singleton_iff, Set.mem_insert_iff, t]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact absurd rfl hi
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rw [hr, mkTriangle_points_one, plane_line_infDist hAP, det_abs_cyc1]
  have hh2 : t.height 2 =
      |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| / dist A B := by
    rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
      EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
    have hr : affineSpan ℝ (Set.range (t.faceOpposite 2).points) = line[ℝ, A, B] := by
      congr 1
      ext x
      simp only [Affine.Simplex.range_faceOpposite_points, Set.mem_image, Set.mem_compl_iff,
        Set.mem_singleton_iff, Set.mem_insert_iff, t]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hi
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    rw [hr, mkTriangle_points_two, plane_line_infDist hAB, det_abs_cyc2]
  rw [Affine.Simplex.inradius_eq_abs_inv_sum]
  simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply]
  rw [Fin.sum_univ_three]
  rw [hh0, hh1, hh2, inv_div, inv_div, inv_div]
  set D := |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)|
  have hD_pos : 0 < D := abs_pos.2 (det_ne_zero_of_not_collinear h)
  have hperim_pos : 0 < dist B P + dist A P + dist A B := by
    have : 0 < dist B P := dist_pos.2 hBP
    have : 0 ≤ dist A P := dist_nonneg
    have : 0 ≤ dist A B := dist_nonneg
    linarith
  have hsum : dist B P / D + dist A P / D + dist A B / D =
      (dist B P + dist A P + dist A B) / D := by ring
  rw [hsum, inv_div, abs_of_pos (div_pos hD_pos hperim_pos)]

private lemma angle_pos_and_lt_pi_of_not_collinear {A B P : Plane}
    (h : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    0 < ∠ A P B ∧ ∠ A P B < π := by
  have hmem : P ∈ ({A, B, P} : Set Plane) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hcol_of_vec : ∀ {r : ℝ}, B -ᵥ P = r • (A -ᵥ P) → Collinear ℝ ({A, B, P} : Set Plane) := by
    intro r hr
    rw [collinear_iff_of_mem hmem]
    refine ⟨A -ᵥ P, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
    · exact ⟨0, by simp⟩
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (angle_nonneg A P B) (fun h0 ↦ ?_)
    have h0' : ∠ A P B = 0 := h0.symm
    unfold EuclideanGeometry.angle at h0'
    rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
    rcases h0'.2 with ⟨_, _, hr⟩
    exact h (hcol_of_vec hr)
  · refine lt_of_le_of_ne (angle_le_pi A P B) (fun hpi ↦ ?_)
    unfold EuclideanGeometry.angle at hpi
    rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
    rcases hpi.2 with ⟨_, _, hr⟩
    exact h (hcol_of_vec hr)

/-- Exact coordinate formula for `tan(∠ A P B / 2)` for any non-collinear `A, B, P : Plane`. -/
lemma tan_half_angle_eq {A B P : Plane} (h : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    Real.tan (∠ A P B / 2) =
      (dist A P * dist B P - ⟪A -ᵥ P, B -ᵥ P⟫) /
        |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| := by
  obtain ⟨hα_pos, hα_lt⟩ := angle_pos_and_lt_pi_of_not_collinear h
  have hsin_half : 0 < Real.sin (∠ A P B / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half : 0 < Real.cos (∠ A P B / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_α : 0 < Real.sin (∠ A P B) := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have htan_id : Real.tan (∠ A P B / 2) = (1 - Real.cos (∠ A P B)) / Real.sin (∠ A P B) := by
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 - Real.cos (∠ A P B) = 2 * Real.sin (∠ A P B / 2) ^ 2 := by
      have hc := Real.cos_two_mul (∠ A P B / 2)
      have hsc := Real.sin_sq_add_cos_sq (∠ A P B / 2)
      have h2m : 2 * (∠ A P B / 2) = ∠ A P B := by ring
      rw [h2m] at hc
      linarith
    have h2 : Real.sin (∠ A P B) = 2 * Real.sin (∠ A P B / 2) * Real.cos (∠ A P B / 2) := by
      have hs := Real.sin_two_mul (∠ A P B / 2)
      have h2m : 2 * (∠ A P B / 2) = ∠ A P B := by ring
      rwa [h2m] at hs
    rw [h1, h2]
    field_simp [hsin_half.ne', hcos_half.ne']
  have hcos_val : Real.cos (∠ A P B) = ⟪A -ᵥ P, B -ᵥ P⟫ / (dist A P * dist B P) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, dist_eq_norm_vsub,
      dist_eq_norm_vsub]
  have hAP_pos : 0 < dist A P := dist_pos.2 fun hap ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {B, P} := by ext x; simp [hap, or_comm]
    rw [hset]; exact collinear_pair ℝ B P)
  have hBP_pos : 0 < dist B P := dist_pos.2 fun hbp ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {A, P} := by ext x; simp [hbp]
    rw [hset]; exact collinear_pair ℝ A P)
  set D := |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)|
  have hD_pos : 0 < D := abs_pos.2 (det_ne_zero_of_not_collinear h)
  have hsin_val : Real.sin (∠ A P B) = D / (dist A P * dist B P) := by
    rw [← sq_eq_sq₀ hsin_α.le (div_nonneg hD_pos.le (by positivity))]
    have hsc := Real.sin_sq_add_cos_sq (∠ A P B)
    rw [hcos_val] at hsc
    have hlag : D ^ 2 + ⟪A -ᵥ P, B -ᵥ P⟫ ^ 2 = (dist A P * dist B P) ^ 2 := by
      dsimp only [D]
      rw [sq_abs, mul_pow, dist_sq_plane, dist_sq_plane, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply]
      ring
    have hsin_sq : Real.sin (∠ A P B) ^ 2 =
        1 - ⟪A -ᵥ P, B -ᵥ P⟫ ^ 2 / (dist A P * dist B P) ^ 2 := by
      rw [div_pow] at hsc
      linarith
    rw [hsin_sq, div_pow, ← hlag]
    field_simp [(mul_pos hAP_pos hBP_pos).ne']
    ring
  rw [htan_id, hcos_val, hsin_val]
  field_simp [(mul_pos hAP_pos hBP_pos).ne', hD_pos.ne']

/-- Product `r * tan(α / 2)` for a triangle `APB`. -/
lemma mkTriangle_inradius_mul_tan_half_angle {A B P : Plane}
    (h : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    (mkTriangle h).inradius * Real.tan (∠ A P B / 2) =
      (dist A P * dist B P - ⟪A -ᵥ P, B -ᵥ P⟫) / (dist B P + dist A P + dist A B) := by
  rw [mkTriangle_inradius_eq h, tan_half_angle_eq h]
  have hD_ne : |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| ≠ 0 :=
    abs_ne_zero.2 (det_ne_zero_of_not_collinear h)
  field_simp [hD_ne]

private lemma inradius_mul_cos_half_angle {A B P : Plane}
    (h : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    (mkTriangle h).inradius * Real.cos (∠ A P B / 2) =
      ((dist B P + dist A P - dist A B) / 2) * Real.sin (∠ A P B / 2) := by
  have hAB_ne : A ≠ B := fun hab ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {B, P} := by ext x; simp [hab]
    rw [hset]; exact collinear_pair ℝ B P)
  obtain ⟨hα_pos, hα_lt⟩ := angle_pos_and_lt_pi_of_not_collinear h
  set α := ∠ A P B
  have hcos_ne : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have htan_pos : 0 < Real.tan (α / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hr_pos : 0 < (mkTriangle h).inradius := Affine.Simplex.inradius_pos _
  have ht := mkTriangle_inradius_mul_tan_half_angle h
  have hcos : 2 * ⟪A -ᵥ P, B -ᵥ P⟫ = dist A P ^ 2 + dist B P ^ 2 - dist A B ^ 2 := by
    rw [dist_sq_plane, dist_sq_plane, dist_sq_plane, inner_plane]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  have hD_sq : ((A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)) ^ 2 =
      (dist A P * dist B P) ^ 2 - ⟪A -ᵥ P, B -ᵥ P⟫ ^ 2 := by
    rw [mul_pow, dist_sq_plane, dist_sq_plane, inner_plane]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  have hperim_ne : dist B P + dist A P + dist A B ≠ 0 := by
    have : 0 < dist A B := dist_pos.2 hAB_ne
    have : 0 ≤ dist B P := dist_nonneg
    have : 0 ≤ dist A P := dist_nonneg
    linarith
  have hr_sq : (mkTriangle h).inradius ^ 2 =
      ((dist B P + dist A P - dist A B) / 2) *
        ((dist A P * dist B P - ⟪A -ᵥ P, B -ᵥ P⟫) / (dist B P + dist A P + dist A B)) := by
    rw [mkTriangle_inradius_eq h, div_pow, sq_abs, hD_sq]
    have hsum_eq : 2 * (dist A P * dist B P + ⟪A -ᵥ P, B -ᵥ P⟫) =
        (dist B P + dist A P - dist A B) * (dist B P + dist A P + dist A B) := by
      have hid1 : (dist B P + dist A P) ^ 2 =
          dist A P ^ 2 + dist B P ^ 2 + 2 * (dist A P * dist B P) := by ring
      have hid2 : (dist B P + dist A P - dist A B) * (dist B P + dist A P + dist A B) =
          (dist B P + dist A P) ^ 2 - dist A B ^ 2 := by ring
      linarith
    have hdiff_sq : (dist A P * dist B P) ^ 2 - ⟪A -ᵥ P, B -ᵥ P⟫ ^ 2 =
        (dist A P * dist B P + ⟪A -ᵥ P, B -ᵥ P⟫) * (dist A P * dist B P - ⟪A -ᵥ P, B -ᵥ P⟫) := by
      ring
    field_simp [hperim_ne]
    rw [← mul_pow, hdiff_sq]
    linear_combination (dist A P * dist B P - ⟪A -ᵥ P, B -ᵥ P⟫) * hsum_eq
  have h_eq : ((mkTriangle h).inradius * Real.tan (α / 2)) *
      ((mkTriangle h).inradius * Real.cos (α / 2)) =
      ((mkTriangle h).inradius * Real.tan (α / 2)) *
        (((dist B P + dist A P - dist A B) / 2) * Real.sin (α / 2)) := by
    calc
      ((mkTriangle h).inradius * Real.tan (α / 2)) *
          ((mkTriangle h).inradius * Real.cos (α / 2))
          = (mkTriangle h).inradius ^ 2 * (Real.tan (α / 2) * Real.cos (α / 2)) := by ring
      _ = (mkTriangle h).inradius ^ 2 * Real.sin (α / 2) := by
          rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
      _ = (((dist A P * dist B P - ⟪A -ᵥ P, B -ᵥ P⟫) / (dist B P + dist A P + dist A B))) *
            (((dist B P + dist A P - dist A B) / 2) * Real.sin (α / 2)) := by
          rw [hr_sq]; ring
      _ = ((mkTriangle h).inradius * Real.tan (α / 2)) *
            (((dist B P + dist A P - dist A B) / 2) * Real.sin (α / 2)) := by rw [ht]
  exact mul_left_cancel₀ (mul_pos hr_pos htan_pos).ne' h_eq

/-- **Triangle inradius trigonometric formula**: for any non-collinear `A, B, P : Plane`,
`r = dist A B * sin(∠ P A B / 2) * sin(∠ P B A / 2) / cos(∠ A P B / 2)`. -/
lemma mkTriangle_inradius_trig {A B P : Plane} (h : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    (mkTriangle h).inradius =
      dist A B * Real.sin (∠ P A B / 2) * Real.sin (∠ P B A / 2) / Real.cos (∠ A P B / 2) := by
  have hAP_ne : A ≠ P := fun hap ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {B, P} := by ext x; simp [hap, or_comm]
    rw [hset]; exact collinear_pair ℝ B P)
  have hBP_ne : B ≠ P := fun hbp ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {A, P} := by ext x; simp [hbp]
    rw [hset]; exact collinear_pair ℝ A P)
  have hAB_ne : A ≠ B := fun hab ↦ h (by
    have hset : ({A, B, P} : Set Plane) = {B, P} := by ext x; simp [hab]
    rw [hset]; exact collinear_pair ℝ B P)
  set α := ∠ A P B
  set β := ∠ P A B
  set γ := ∠ P B A
  have hsum : α + β + γ = π := by
    have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hBP_ne
    linarith [angle_comm A P B, angle_comm P A B, angle_comm P B A]
  have h_β : (mkTriangle h).inradius * Real.cos (β / 2) =
      ((dist A B + dist A P - dist B P) / 2) * Real.sin (β / 2) := by
    have h' : ¬ Collinear ℝ ({P, B, A} : Set Plane) := by
      have hset : ({P, B, A} : Set Plane) = {A, B, P} := by ext x; simp [or_comm, or_left_comm]
      rwa [hset]
    have heq_r : (mkTriangle h').inradius = (mkTriangle h).inradius := by
      rw [mkTriangle_inradius_eq h', mkTriangle_inradius_eq h]
      have hd : |(P 0 - A 0) * (B 1 - A 1) - (P 1 - A 1) * (B 0 - A 0)| =
          |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| := by
        have : (P 0 - A 0) * (B 1 - A 1) - (P 1 - A 1) * (B 0 - A 0) =
            -((A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)) := by ring
        rw [this, abs_neg]
      rw [hd, dist_comm B A, dist_comm P A, dist_comm P B]
      ring_nf
    have hc := inradius_mul_cos_half_angle h'
    rw [heq_r, dist_comm B A, dist_comm P B, dist_comm P A] at hc
    exact hc
  have h_γ : (mkTriangle h).inradius * Real.cos (γ / 2) =
      ((dist A B + dist B P - dist A P) / 2) * Real.sin (γ / 2) := by
    have h' : ¬ Collinear ℝ ({P, A, B} : Set Plane) := by
      have hset : ({P, A, B} : Set Plane) = {A, B, P} := by ext x; simp [or_comm, or_left_comm]
      rwa [hset]
    have heq_r : (mkTriangle h').inradius = (mkTriangle h).inradius := by
      rw [mkTriangle_inradius_eq h', mkTriangle_inradius_eq h]
      have hd : |(P 0 - B 0) * (A 1 - B 1) - (P 1 - B 1) * (A 0 - B 0)| =
          |(A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0)| := by
        have : (P 0 - B 0) * (A 1 - B 1) - (P 1 - B 1) * (A 0 - B 0) =
            (A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0) := by ring
        rw [this]
      rw [hd, dist_comm A B, dist_comm P B, dist_comm P A]
      ring_nf
    have hc := inradius_mul_cos_half_angle h'
    rw [heq_r, dist_comm P B, dist_comm P A] at hc
    exact hc
  have hcos_α : Real.cos (α / 2) ≠ 0 := by
    have hα_pos : 0 < α := by
      refine lt_of_le_of_ne (angle_nonneg A P B) fun h0 ↦ h ?_
      have h0' : α = 0 := h0.symm
      unfold α EuclideanGeometry.angle at h0'
      rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
      rcases h0'.2 with ⟨r, _, hr⟩
      have hmem : P ∈ ({A, B, P} : Set Plane) :=
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [collinear_iff_of_mem hmem]
      refine ⟨A -ᵥ P, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨0, by simp⟩
    have hα_lt : α < π := by
      have hle : α ≤ π := by
        have h1 : α + 0 + 0 ≤ α + β + γ :=
          add_le_add (add_le_add le_rfl (angle_nonneg P A B)) (angle_nonneg P B A)
        rwa [add_zero, add_zero, hsum] at h1
      refine lt_of_le_of_ne hle fun hpi ↦ h ?_
      unfold α EuclideanGeometry.angle at hpi
      rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
      rcases hpi.2 with ⟨r, _, hr⟩
      have hmem : P ∈ ({A, B, P} : Set Plane) :=
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [collinear_iff_of_mem hmem]
      refine ⟨A -ᵥ P, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨0, by simp⟩
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos_eq : Real.cos (α / 2) =
      Real.cos (β / 2) * Real.sin (γ / 2) + Real.sin (β / 2) * Real.cos (γ / 2) := by
    have : α / 2 = π / 2 - (β / 2 + γ / 2) := by linarith
    rw [this, Real.cos_pi_div_two_sub, Real.sin_add]
    ring
  rw [eq_div_iff hcos_α]
  calc
    (mkTriangle h).inradius * Real.cos (α / 2)
        = ((mkTriangle h).inradius * Real.cos (β / 2)) * Real.sin (γ / 2) +
            Real.sin (β / 2) * ((mkTriangle h).inradius * Real.cos (γ / 2)) := by
          rw [hcos_eq]; ring
    _ = ((dist A B + dist A P - dist B P) / 2) * Real.sin (β / 2) * Real.sin (γ / 2) +
          Real.sin (β / 2) * (((dist A B + dist B P - dist A P) / 2) * Real.sin (γ / 2)) := by
          rw [h_β, h_γ]
    _ = dist A B * Real.sin (β / 2) * Real.sin (γ / 2) := by ring

/-- Distance from `AffineMap.homothety O r X` to `O` for `0 < r`. -/
lemma dist_homothety_center (O : Plane) {r : ℝ} (hr : 0 < r) (X : Plane) :
    dist (AffineMap.homothety O r X) O = r * dist X O := by
  rw [AffineMap.homothety_apply, dist_eq_norm_vsub, vadd_vsub, norm_smul,
    Real.norm_of_nonneg hr.le, dist_eq_norm_vsub]

/-- Affine-isometry invariance of unoriented angle `∠ X Y Z`. -/
lemma affineIsometryEquiv_angle_map (f : Plane ≃ᵃⁱ[ℝ] Plane) (X Y Z : Plane) :
    ∠ (f X) (f Y) (f Z) = ∠ X Y Z := by
  have h1 : f X -ᵥ f Y = f.linearIsometryEquiv (X -ᵥ Y) := by
    conv_lhs => rw [← vsub_vadd X Y, AffineIsometryEquiv.map_vadd, vadd_vsub]
  have h2 : f Z -ᵥ f Y = f.linearIsometryEquiv (Z -ᵥ Y) := by
    conv_lhs => rw [← vsub_vadd Z Y, AffineIsometryEquiv.map_vadd, vadd_vsub]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [h1, h2, f.linearIsometryEquiv.inner_map_map, f.linearIsometryEquiv.norm_map,
    f.linearIsometryEquiv.norm_map]

/-- Positive homothety invariance of unoriented angle `∠ X Y Z`. -/
lemma angle_homothety (O : Plane) {r : ℝ} (hr : 0 < r) (X Y Z : Plane) :
    ∠ (AffineMap.homothety O r X) (AffineMap.homothety O r Y) (AffineMap.homothety O r Z) =
      ∠ X Y Z := by
  have h1 : AffineMap.homothety O r X -ᵥ AffineMap.homothety O r Y = r • (X -ᵥ Y) := by
    simp [AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
  have h2 : AffineMap.homothety O r Z -ᵥ AffineMap.homothety O r Y = r • (Z -ᵥ Y) := by
    simp [AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg hr.le]
  congr 1
  field_simp [hr.ne']

/-- Affine-isometry invariance of `arcAngle`. -/
lemma arcAngle_map (f : Plane ≃ᵃⁱ[ℝ] Plane) (C : Sphere Plane) (A B P : Plane) :
    arcAngle ⟨f C.center, C.radius⟩ (f A) (f B) (f P) = arcAngle C A B P := by
  have hun : arcUnitNormal (f A) (f B) (f P) =
      f.linearIsometryEquiv (arcUnitNormal A B P) := by
    rw [arcUnitNormal_def, arcUnitNormal_def]
    have hba : f B -ᵥ f A = f.linearIsometryEquiv (B -ᵥ A) := by
      conv_lhs => rw [← vsub_vadd B A, AffineIsometryEquiv.map_vadd, vadd_vsub]
    have hpa : f P -ᵥ f A = f.linearIsometryEquiv (P -ᵥ A) := by
      conv_lhs => rw [← vsub_vadd P A, AffineIsometryEquiv.map_vadd, vadd_vsub]
    dsimp only
    rw [hba, hpa, f.linearIsometryEquiv.norm_map, ← map_smul,
      f.linearIsometryEquiv.inner_map_map, ← map_smul, ← map_sub,
      f.linearIsometryEquiv.norm_map, ← map_smul, ← map_neg]
  rw [arcAngle_def, arcAngle_def, arcMidpoint_def, arcMidpoint_def]
  dsimp only
  have hmid : f C.center + C.radius • f.linearIsometryEquiv (arcUnitNormal A B P) =
      f (C.center + C.radius • arcUnitNormal A B P) := by
    have hv := AffineIsometryEquiv.map_vadd f C.center (C.radius • arcUnitNormal A B P)
    simpa [vadd_eq_add, add_comm] using hv.symm
  rw [hun, hmid, affineIsometryEquiv_angle_map]

/-- Positive homothety invariance of `arcAngle`. -/
lemma arcAngle_homothety (O : Plane) {r : ℝ} (hr : 0 < r) (C : Sphere Plane) (A B P : Plane) :
    arcAngle ⟨AffineMap.homothety O r C.center, r * C.radius⟩
      (AffineMap.homothety O r A) (AffineMap.homothety O r B) (AffineMap.homothety O r P) =
      arcAngle C A B P := by
  set H := AffineMap.homothety O r
  have hun : arcUnitNormal (H A) (H B) (H P) = arcUnitNormal A B P := by
    rw [arcUnitNormal_def, arcUnitNormal_def]
    have hba : H B -ᵥ H A = r • (B -ᵥ A) := by
      simp [H, AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
    have hpa : H P -ᵥ H A = r • (P -ᵥ A) := by
      simp [H, AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
    have hnorm_ba : ‖H B -ᵥ H A‖ = r * ‖B -ᵥ A‖ := by
      rw [hba, norm_smul, Real.norm_of_nonneg hr.le]
    have hu : ‖H B -ᵥ H A‖⁻¹ • (H B -ᵥ H A) = ‖B -ᵥ A‖⁻¹ • (B -ᵥ A) := by
      rw [hnorm_ba, hba, mul_inv, mul_comm r⁻¹ ‖B -ᵥ A‖⁻¹, smul_smul, inv_mul_cancel_right₀ hr.ne']
    have hv : (H P -ᵥ H A) - ⟪H P -ᵥ H A, ‖H B -ᵥ H A‖⁻¹ • (H B -ᵥ H A)⟫ •
        (‖H B -ᵥ H A‖⁻¹ • (H B -ᵥ H A)) =
        r • ((P -ᵥ A) - ⟪P -ᵥ A, ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)⟫ •
          (‖B -ᵥ A‖⁻¹ • (B -ᵥ A))) := by
      rw [hu, hpa, real_inner_smul_left]; module
    have hnorm_v : ‖r • ((P -ᵥ A) - ⟪P -ᵥ A, ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)⟫ •
        (‖B -ᵥ A‖⁻¹ • (B -ᵥ A)))‖ =
        r * ‖(P -ᵥ A) - ⟪P -ᵥ A, ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)⟫ •
          (‖B -ᵥ A‖⁻¹ • (B -ᵥ A))‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    dsimp only
    rw [hv, hnorm_v, mul_inv, mul_comm r⁻¹ _, smul_smul, inv_mul_cancel_right₀ hr.ne']
  rw [arcAngle_def, arcAngle_def, arcMidpoint_def, arcMidpoint_def]
  dsimp only
  rw [hun]
  have hv1 : H A -ᵥ H C.center = r • (A -ᵥ C.center) := by
    simp [H, AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
  have hv2 : (H C.center + (r * C.radius) • arcUnitNormal A B P) -ᵥ H C.center =
      r • ((C.center + C.radius • arcUnitNormal A B P) -ᵥ C.center) := by
    simp [vsub_eq_sub, smul_smul]
  congr 1
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [hv1, hv2, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg hr.le]
  congr 1
  field_simp [hr.ne']

/-- `arcMidpoint` in standard unit-circle position is `mkPlane 0 1`. -/
lemma std_arcMidpoint {φ x₀ y₀ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (hy : y₀ < Real.cos φ) :
    arcMidpoint ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀) = mkPlane 0 1 := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hcy : 0 < Real.cos φ - y₀ := sub_pos.2 hy
  rw [arcMidpoint_def, arcUnitNormal_def]
  set A₀ := mkPlane (-Real.sin φ) (Real.cos φ)
  set B₀ := mkPlane (Real.sin φ) (Real.cos φ)
  set P₀ := mkPlane x₀ y₀
  have hBA : B₀ -ᵥ A₀ = mkPlane (2 * Real.sin φ) 0 := by
    apply plane_ext
    · simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, mkPlane_zero]; ring
    · simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, mkPlane_one, sub_self]
  have hBA_norm : ‖B₀ -ᵥ A₀‖ = 2 * Real.sin φ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hBA, norm_sq_plane]
    simp only [mkPlane_zero, mkPlane_one]
    ring
  have huAB : ‖B₀ -ᵥ A₀‖⁻¹ • (B₀ -ᵥ A₀) = mkPlane 1 0 := by
    rw [hBA_norm, hBA]
    apply plane_ext
    · simp only [PiLp.smul_apply, smul_eq_mul, mkPlane_zero]
      field_simp [hs.ne']
    · simp only [PiLp.smul_apply, smul_eq_mul, mkPlane_one, mul_zero]
  have hPA : P₀ -ᵥ A₀ = mkPlane (x₀ + Real.sin φ) (y₀ - Real.cos φ) := by
    apply plane_ext <;> simp [A₀, P₀]
  have hinner : ⟪P₀ -ᵥ A₀, ‖B₀ -ᵥ A₀‖⁻¹ • (B₀ -ᵥ A₀)⟫ = x₀ + Real.sin φ := by
    rw [huAB, hPA, inner_plane]
    simp only [mkPlane_zero, mkPlane_one]
    ring
  have hvPerp : (P₀ -ᵥ A₀) - ⟪P₀ -ᵥ A₀, ‖B₀ -ᵥ A₀‖⁻¹ • (B₀ -ᵥ A₀)⟫ •
      (‖B₀ -ᵥ A₀‖⁻¹ • (B₀ -ᵥ A₀)) = mkPlane 0 (y₀ - Real.cos φ) := by
    rw [hinner, huAB, hPA]
    apply plane_ext <;> simp
  have hvPerp_norm : ‖mkPlane 0 (y₀ - Real.cos φ)‖ = Real.cos φ - y₀ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hcy.le, norm_sq_plane]
    simp only [mkPlane_zero, mkPlane_one]
    ring
  dsimp only
  rw [hvPerp, hvPerp_norm]
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, one_smul,
      mkPlane_zero, mul_zero, neg_zero, add_zero]
  · simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, one_smul,
      mkPlane_one]
    have : -(Real.cos φ - y₀)⁻¹ * (y₀ - Real.cos φ) = 1 := by
      field_simp [hcy.ne']
      ring
    linarith

/-- `arcAngle` in standard unit-circle position equals `2 * φ`. -/
lemma std_arcAngle {φ x₀ y₀ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (hy : y₀ < Real.cos φ) :
    arcAngle ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀) = 2 * φ := by
  rw [arcAngle_def, std_arcMidpoint hφ0 hφπ hy]
  have hang : ∠ (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane 0 0) (mkPlane 0 1) = φ := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hφ0.le, hφπ.le⟩
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    have h1 : ‖mkPlane (-Real.sin φ) (Real.cos φ) -ᵥ mkPlane 0 0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply, mkPlane_zero, mkPlane_one, sub_zero, one_pow]
      have hsc := Real.sin_sq_add_cos_sq φ
      linarith
    have h2 : ‖mkPlane 0 1 -ᵥ mkPlane 0 0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply, mkPlane_zero, mkPlane_one, sub_zero, one_pow]
      ring
    rw [h1, h2, mul_one, div_one, inner_plane]
    simp only [vsub_eq_sub, PiLp.sub_apply, mkPlane_zero, mkPlane_one, sub_zero]
    ring
  rw [hang]

/-- `segmentHeight` in standard unit-circle position equals `1 - cos φ`. -/
lemma std_segmentHeight {φ x₀ y₀ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (hy : y₀ < Real.cos φ) :
    segmentHeight ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀) = 1 - Real.cos φ := by
  rw [segmentHeight_def, std_arcMidpoint hφ0 hφπ hy]
  have hmid : midpoint ℝ (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ)) =
      mkPlane 0 (Real.cos φ) := by
    rw [midpoint_eq_smul_add]
    apply plane_ext
    · simp only [PiLp.smul_apply, PiLp.add_apply, mkPlane_zero, smul_eq_mul, invOf_eq_inv]; ring
    · simp only [PiLp.smul_apply, PiLp.add_apply, mkPlane_one, smul_eq_mul, invOf_eq_inv]; ring
  have hcy : 0 ≤ 1 - Real.cos φ := sub_nonneg.2 (Real.cos_le_one φ)
  rw [hmid, ← sq_eq_sq₀ dist_nonneg hcy, dist_sq_plane]
  simp only [mkPlane_zero, mkPlane_one]
  ring

/-- Affine-isometry invariance of `mkTriangle` inradius. -/
lemma mkTriangle_inradius_map (f : Plane ≃ᵃⁱ[ℝ] Plane) {X Y Z : Plane}
    (hxyz : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    (hfxyz : ¬ Collinear ℝ ({f X, f Y, f Z} : Set Plane)) :
    (mkTriangle hfxyz).inradius = (mkTriangle hxyz).inradius := by
  have hseq : mkTriangle hfxyz = (mkTriangle hxyz).map f.toAffineIsometry.toAffineMap
      f.toAffineIsometry.injective := by
    ext i j
    fin_cases i <;> rfl
  rw [hseq, Affine.Simplex.inradius_map]

/-- Positive homothety scaling of `mkTriangle` inradius. -/
lemma mkTriangle_inradius_homothety (O : Plane) {r : ℝ} (hr : 0 < r) {X Y Z : Plane}
    (hxyz : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    (hrxyz : ¬ Collinear ℝ ({AffineMap.homothety O r X, AffineMap.homothety O r Y,
      AffineMap.homothety O r Z} : Set Plane)) :
    (mkTriangle hrxyz).inradius = r * (mkTriangle hxyz).inradius := by
  set H := AffineMap.homothety O r
  rw [mkTriangle_inradius_eq hrxyz, mkTriangle_inradius_eq hxyz]
  have hc : ∀ W : Plane, ∀ i : Fin 2, (H W) i = O i + r * (W i - O i) := by
    intro W i
    simp [H, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, add_comm]
  have hdet :
      |((H X) 0 - (H Z) 0) * ((H Y) 1 - (H Z) 1) - ((H X) 1 - (H Z) 1) * ((H Y) 0 - (H Z) 0)| =
        r ^ 2 * |(X 0 - Z 0) * (Y 1 - Z 1) - (X 1 - Z 1) * (Y 0 - Z 0)| := by
    rw [hc X 0, hc X 1, hc Y 0, hc Y 1, hc Z 0, hc Z 1]
    have hpoly :
        ((O 0 + r * (X 0 - O 0)) - (O 0 + r * (Z 0 - O 0))) *
          ((O 1 + r * (Y 1 - O 1)) - (O 1 + r * (Z 1 - O 1))) -
        ((O 1 + r * (X 1 - O 1)) - (O 1 + r * (Z 1 - O 1))) *
          ((O 0 + r * (Y 0 - O 0)) - (O 0 + r * (Z 0 - O 0))) =
        r ^ 2 * ((X 0 - Z 0) * (Y 1 - Z 1) - (X 1 - Z 1) * (Y 0 - Z 0)) := by ring
    rw [hpoly, abs_mul, abs_of_pos (sq_pos_of_ne_zero hr.ne')]
  have hd : ∀ U V : Plane, dist (H U) (H V) = r * dist U V := by
    intro U V
    rw [dist_eq_norm, dist_eq_norm]
    have hv : H U - H V = r • (U - V) := by
      simp [H, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub]; module
    rw [hv, norm_smul, Real.norm_of_nonneg hr.le]
  rw [hdet, hd Y Z, hd X Z, hd X Y]
  field_simp [hr.ne']

private lemma affineEquiv_sbtw_iff (e : Plane ≃ᵃ[ℝ] Plane) (X Y Z : Plane) :
    Sbtw ℝ (e X) (e Y) (e Z) ↔ Sbtw ℝ X Y Z := by
  have hline_map : ∀ t : ℝ, e (AffineMap.lineMap X Z t) = AffineMap.lineMap (e X) (e Z) t := by
    intro t
    have hv : e Z -ᵥ e X = e.linear (Z -ᵥ X) := by
      conv_lhs => rw [← vsub_vadd Z X, AffineEquiv.map_vadd, vadd_vsub]
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineEquiv.map_vadd,
      map_smul, ← hv]
  simp only [sbtw_iff_mem_image_Ioo_and_ne]
  constructor
  · rintro ⟨⟨t, ht, hline⟩, hXZ⟩
    refine ⟨⟨t, ht, e.injective (by rw [hline_map, hline])⟩, fun h ↦ hXZ (congrArg e h)⟩
  · rintro ⟨⟨t, ht, hline⟩, hXZ⟩
    refine ⟨⟨t, ht, by rw [← hline_map, hline]⟩, fun h ↦ hXZ (e.injective h)⟩

private lemma std_arcAngle_eq_two_mul_inscribed_angle {φ x₀ y₀ zx zy : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (hP_below : y₀ < Real.cos φ)
    (hZ_unit : zx ^ 2 + zy ^ 2 = 1)
    (hBPC'_std : Sbtw ℝ (mkPlane (Real.sin φ) (Real.cos φ)) (mkPlane x₀ y₀) (mkPlane zx zy)) :
    arcAngle ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀) =
      2 * ∠ (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane zx zy)
        (mkPlane (Real.sin φ) (Real.cos φ)) := by
  let s := Real.sin φ
  let c := Real.cos φ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcy : 0 < c - y₀ := sub_pos.2 hP_below
  have hzy_lt_c : zy < c := by
    rcases sbtw_iff_mem_image_Ioo_and_ne.1 hBPC'_std with ⟨⟨t, ⟨ht0, _⟩, hline⟩, _⟩
    have h1 := congrArg (fun u : Plane ↦ u 1) hline
    simp only [AffineMap.lineMap_apply, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, mkPlane_one, smul_eq_mul] at h1
    have ht_neg : t * (zy - c) < 0 := by linarith
    by_contra hge; push Not at hge
    have : 0 ≤ t * (zy - c) := mul_nonneg ht0.le (sub_nonneg.2 hge)
    linarith
  have hczy : 0 < c - zy := sub_pos.2 hzy_lt_c
  let A₀ := mkPlane (-s) c
  let B₀ := mkPlane s c
  let Z₀ := mkPlane zx zy
  have hcos_eq : Real.cos (∠ A₀ Z₀ B₀) = c := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    have hinner : ⟪A₀ -ᵥ Z₀, B₀ -ᵥ Z₀⟫ = 2 * c * (c - zy) := by
      rw [inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, Z₀, mkPlane_zero, mkPlane_one]
      linear_combination hZ_unit - hsc
    have hA_sq : ‖A₀ -ᵥ Z₀‖ ^ 2 = 2 * (1 + s * zx - c * zy) := by
      rw [← dist_eq_norm_vsub, dist_sq_plane]
      simp only [A₀, Z₀, mkPlane_zero, mkPlane_one]
      linear_combination hsc + hZ_unit
    have hB_sq : ‖B₀ -ᵥ Z₀‖ ^ 2 = 2 * (1 - s * zx - c * zy) := by
      rw [← dist_eq_norm_vsub, dist_sq_plane]
      simp only [B₀, Z₀, mkPlane_zero, mkPlane_one]
      linear_combination hsc + hZ_unit
    have hprod : ‖A₀ -ᵥ Z₀‖ * ‖B₀ -ᵥ Z₀‖ = 2 * (c - zy) := by
      rw [← sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity), mul_pow,
        hA_sq, hB_sq]
      linear_combination -4 * (1 - zy ^ 2) * hsc - 4 * s ^ 2 * hZ_unit
    rw [hinner, hprod]
    field_simp [hczy.ne']
  have hang_eq : ∠ A₀ Z₀ B₀ = φ :=
    Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hφ0.le, hφπ.le⟩ hcos_eq
  rw [std_arcAngle hφ0 hφπ hP_below, hang_eq]

/-- **Inscribed angle theorem for `arcAngle`**: when `C'` lies on circle `C` and `B, P, C'` are
collinear in strict betweenness `Sbtw ℝ B P C'`, the central angle `arcAngle C A B P` equals
twice the inscribed angle `∠ A C' B`. -/
lemma arcAngle_eq_two_mul_inscribed_angle {C : Sphere Plane} {A B P C' : Plane}
    (h : IsSkewedSector C A B P) (hC' : C' ∈ C) (hBPC' : Sbtw ℝ B P C') :
    arcAngle C A B P = 2 * ∠ A C' B := by
  obtain ⟨T, φ, x₀, y₀, hφ0, hφπ, _, hP_below, hTC, hTA, hTB, hTP⟩ := exists_std_position h
  have hr_pos : 0 < C.radius := h.radius_pos
  have hrinv_pos : 0 < C.radius⁻¹ := inv_pos.2 hr_pos
  let H := AffineMap.homothety C.center C.radius⁻¹
  have hH_center : H C.center = C.center := AffineMap.homothety_apply_same C.center C.radius⁻¹
  have hBPC'_1 : Sbtw ℝ (H B) (H P) (H C') := by
    let e : Plane ≃ᵃ[ℝ] Plane :=
      AffineEquiv.homothetyUnitsMulHom C.center (Units.mk0 C.radius⁻¹ hrinv_pos.ne')
    exact (affineEquiv_sbtw_iff e B P C').2 hBPC'
  obtain ⟨zx, zy, hz⟩ : ∃ zx zy, T (H C') = mkPlane zx zy :=
    ⟨(T (H C')) 0, (T (H C')) 1, plane_ext rfl rfl⟩
  have hBPC'_std :
      Sbtw ℝ (mkPlane (Real.sin φ) (Real.cos φ)) (mkPlane x₀ y₀) (mkPlane zx zy) := by
    rw [← hTB, ← hTP, ← hz]
    exact (affineEquiv_sbtw_iff T.toAffineEquiv (H B) (H P) (H C')).2 hBPC'_1
  have hZ_unit : zx ^ 2 + zy ^ 2 = 1 := by
    have hd : dist (mkPlane zx zy) (mkPlane 0 0) = 1 := by
      rw [← hz, ← hTC, ← hH_center, T.isometry.dist_eq, hH_center,
        dist_homothety_center C.center hrinv_pos, mem_sphere.1 hC', inv_mul_cancel₀ hr_pos.ne']
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_plane] at hd
    simp only [mkPlane_zero, mkPlane_one, sub_zero, one_pow] at hd
    exact hd
  have hang_inv : ∠ A C' B =
      ∠ (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane zx zy)
        (mkPlane (Real.sin φ) (Real.cos φ)) := by
    rw [← hTA, ← hTB, ← hz, affineIsometryEquiv_angle_map, angle_homothety C.center hrinv_pos]
  have harc_inv : arcAngle C A B P =
      arcAngle ⟨mkPlane 0 0, 1⟩
        (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
        (mkPlane x₀ y₀) := by
    have hH_sph : (⟨H C.center, (1 : ℝ)⟩ : Sphere Plane) = ⟨C.center, 1⟩ :=
      Sphere.ext hH_center rfl
    have harcH : arcAngle ⟨C.center, 1⟩ (H A) (H B) (H P) = arcAngle C A B P := by
      have hsph : (⟨C.center, (1 : ℝ)⟩ : Sphere Plane) =
          ⟨AffineMap.homothety C.center C.radius⁻¹ C.center, C.radius⁻¹ * C.radius⟩ :=
        Sphere.ext hH_center.symm (inv_mul_cancel₀ hr_pos.ne').symm
      rw [hsph]
      exact arcAngle_homothety C.center hrinv_pos C A B P
    have harcT := arcAngle_map T ⟨H C.center, 1⟩ (H A) (H B) (H P)
    rw [hH_sph] at harcT
    dsimp only at harcT
    rw [hTC, hTA, hTB, hTP] at harcT
    change arcAngle C A B P = _
    rw [harcT, harcH]
  rw [harc_inv, hang_inv]
  exact std_arcAngle_eq_two_mul_inscribed_angle hφ0 hφπ hP_below hZ_unit hBPC'_std

/-- When `P` lies strictly inside `C` (`dist P C.center < C.radius`) and `A ∈ C`,
the second intersection `A' = C.secondInter A (P -ᵥ A)` satisfies `Sbtw ℝ A P A'` and `A' ∈ C`. -/
lemma secondInter_sbtw_of_dist_lt {C : Sphere Plane} {A P : Plane}
    (hA : A ∈ C) (hP_in : dist P C.center < C.radius) :
    Sbtw ℝ A P (C.secondInter A (P -ᵥ A)) ∧ C.secondInter A (P -ᵥ A) ∈ C :=
  ⟨Sphere.sbtw_secondInter hA hP_in, (Sphere.secondInter_mem _).2 hA⟩

/-- Symmetry of `arcAngle` in the arc endpoints `A` and `B` for any skewed sector `APB`. -/
lemma arcAngle_symm {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    arcAngle C B A P = arcAngle C A B P := by
  have hmid : arcMidpoint C B A P = arcMidpoint C A B P := by
    rw [arcMidpoint_def, arcMidpoint_def, arcUnitNormal_def, arcUnitNormal_def]
    have hba : A -ᵥ B = -(B -ᵥ A) := (neg_vsub_eq_vsub_rev B A).symm
    have hnorm : ‖A -ᵥ B‖ = ‖B -ᵥ A‖ := by rw [hba, norm_neg]
    have hu : ‖A -ᵥ B‖⁻¹ • (A -ᵥ B) = -(‖B -ᵥ A‖⁻¹ • (B -ᵥ A)) := by
      rw [hnorm, hba, smul_neg]
    have hpa : P -ᵥ B = (P -ᵥ A) - (B -ᵥ A) := by simp [vsub_eq_sub]
    have hv : (P -ᵥ B) - ⟪P -ᵥ B, ‖A -ᵥ B‖⁻¹ • (A -ᵥ B)⟫ • (‖A -ᵥ B‖⁻¹ • (A -ᵥ B)) =
        (P -ᵥ A) - ⟪P -ᵥ A, ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)⟫ • (‖B -ᵥ A‖⁻¹ • (B -ᵥ A)) := by
      rw [hu, hpa, inner_neg_right, smul_neg, neg_smul, neg_neg, inner_sub_left]
      have hself : ⟪B -ᵥ A, ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)⟫ • (‖B -ᵥ A‖⁻¹ • (B -ᵥ A)) = B -ᵥ A := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
        by_cases h0 : ‖B -ᵥ A‖ = 0
        · have hba0 : B -ᵥ A = 0 := norm_eq_zero.1 h0
          rw [hba0, smul_zero]
        · have h1 : ‖B -ᵥ A‖⁻¹ * ‖B -ᵥ A‖ ^ 2 * ‖B -ᵥ A‖⁻¹ = 1 := by field_simp [h0]
          rw [h1, one_smul]
      rw [sub_smul, hself]
      module
    dsimp only
    rw [hv]
  rw [arcAngle_def, arcAngle_def, hmid]
  congr 1
  set M := arcMidpoint C A B P
  set n := arcUnitNormal A B P
  obtain ⟨_, hn_perp, _⟩ := arcUnitNormal_spec h
  rw [inner_plane] at hn_perp
  simp only [vsub_eq_sub, PiLp.sub_apply] at hn_perp
  have hAM_BM : dist A M ^ 2 = dist B M ^ 2 := by
    have hA_sq : (A 0 - C.center 0) ^ 2 + (A 1 - C.center 1) ^ 2 = C.radius ^ 2 := by
      rw [← dist_sq_plane, mem_sphere.1 h.left_mem]
    have hB_sq : (B 0 - C.center 0) ^ 2 + (B 1 - C.center 1) ^ 2 = C.radius ^ 2 := by
      rw [← dist_sq_plane, mem_sphere.1 h.right_mem]
    rw [dist_sq_plane, dist_sq_plane]
    have hM0 : M 0 = C.center 0 + C.radius * n 0 := rfl
    have hM1 : M 1 = C.center 1 + C.radius * n 1 := rfl
    rw [hM0, hM1]
    linear_combination hA_sq - hB_sq + 2 * C.radius * hn_perp
  have hcos : Real.cos (∠ B C.center M) = Real.cos (∠ A C.center M) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
      EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    have hdAB : dist B C.center = dist A C.center := by
      rw [mem_sphere.1 h.right_mem, mem_sphere.1 h.left_mem]
    have hdAB_sq : dist B C.center ^ 2 = dist A C.center ^ 2 := by rw [hdAB]
    have hnAB : ‖B -ᵥ C.center‖ = ‖A -ᵥ C.center‖ := by
      rwa [← dist_eq_norm_vsub, ← dist_eq_norm_vsub]
    have hinB : 2 * ⟪B -ᵥ C.center, M -ᵥ C.center⟫ =
        dist B C.center ^ 2 + dist M C.center ^ 2 - dist B M ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane, dist_sq_plane, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply]; ring
    have hinA : 2 * ⟪A -ᵥ C.center, M -ᵥ C.center⟫ =
        dist A C.center ^ 2 + dist M C.center ^ 2 - dist A M ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane, dist_sq_plane, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply]; ring
    have hin_eq : ⟪B -ᵥ C.center, M -ᵥ C.center⟫ = ⟪A -ᵥ C.center, M -ᵥ C.center⟫ := by
      linarith [hdAB_sq, hAM_BM]
    rw [hnAB, hin_eq]
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hcos

/-- Supplementary angle sum for `Sbtw ℝ B P B'`: `∠ B P A + ∠ B' P A = π`. -/
lemma sbtw_angle_add_angle_eq_pi {B P B' : Plane} (h : Sbtw ℝ B P B') (A : Plane) :
    ∠ B P A + ∠ B' P A = π :=
  InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (A -ᵥ P) h.angle₁₂₃_eq_pi

end Papers.arxiv_2101_02593
