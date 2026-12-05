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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Sphere.SecondInter
public import Mathlib.Geometry.Euclidean.Triangle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Sphere.Power

/-!
# Skewed Sectors, Incircles, and Curvilinear Triangle Primitives

Core geometric definitions and affine-invariance results for skewed sectors (convex curvilinear
triangles bounded by two straight line segments and one circular arc) in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` (`arXiv:2101.02593v1`, Section 1):

* `IsSkewedSector`: predicate asserting that `A, B` lie on circle `C` (`0 < C.radius`), vertex `P`
  lies inside or on `C` (`dist P C.center ≤ C.radius`), and `A, B, P` are non-collinear.
* `skewedSectorArc`, `oppositeArc`, `arcMidpoint`, `arcAngle`, and `segmentHeight`: the circular
  arc bounding skewed sector `APB` on the opposite side of chord `AB` from `P`, the opposite arc
  intercepted by extending `AP` and `BP` through `P`, the circular measure `θ₁` of the arc, and
  the sagitta (height) `d` of the circular segment cut off by chord `AB`.
* `IsSkewedSectorIncircle`: geometric tangency characterization of the incircle `W(w)` of skewed
  sector `APB` (tangent to sides `PA`, `PB` and internally tangent to `skewedSectorArc C A B P`),
  together with invariance under affine isometries.

## Main declarations

* `Papers.arxiv_2101_02593.Plane`
* `Papers.arxiv_2101_02593.mkTriangle`
* `Papers.arxiv_2101_02593.IsSkewedSector`
* `Papers.arxiv_2101_02593.skewedSectorArc`, `Papers.arxiv_2101_02593.oppositeArc`
* `Papers.arxiv_2101_02593.arcMidpoint`, `Papers.arxiv_2101_02593.arcAngle`,
  `Papers.arxiv_2101_02593.segmentHeight`
* `Papers.arxiv_2101_02593.IsSkewedSectorIncircle`,
  `Papers.arxiv_2101_02593.isSkewedSectorIncircle_map_iff`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Section 1):
  - Skewed sector, opposite arc, arc angle, and segment sagitta definitions (Section 1,
    Figures `fig:wedge`, `fig:wedgeAnatomy`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct an `Affine.Triangle ℝ Plane` from three non-collinear points `A, B, C`. -/
def mkTriangle {A B C : Plane} (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    Affine.Triangle ℝ Plane :=
  ⟨![A, B, C], by
    rw [affineIndependent_iff_not_collinear_set]
    convert h using 1⟩

@[simp] lemma mkTriangle_points_zero {A B C : Plane} (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle h).points 0 = A := rfl

@[simp] lemma mkTriangle_points_one {A B C : Plane} (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle h).points 1 = B := rfl

@[simp] lemma mkTriangle_points_two {A B C : Plane} (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle h).points 2 = C := rfl

/-- `IsSkewedSector C A B P` holds when `C` is a circle of positive radius, `A` and `B` lie on `C`,
`P` lies inside or on `C`, and `A, B, P` are non-collinear, forming the convex curvilinear
triangle `APB` bounded by segments `PA`, `PB` and the arc of `C` opposite `P` across chord `AB`.
-/
def IsSkewedSector (C : Sphere Plane) (A B P : Plane) : Prop :=
  0 < C.radius ∧ A ∈ C ∧ B ∈ C ∧ dist P C.center ≤ C.radius ∧
    ¬ Collinear ℝ ({A, B, P} : Set Plane)

lemma isSkewedSector_iff (C : Sphere Plane) (A B P : Plane) :
    IsSkewedSector C A B P ↔
      0 < C.radius ∧ A ∈ C ∧ B ∈ C ∧ dist P C.center ≤ C.radius ∧
        ¬ Collinear ℝ ({A, B, P} : Set Plane) :=
  Iff.rfl

lemma IsSkewedSector.radius_pos {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    0 < C.radius := h.1

lemma IsSkewedSector.left_mem {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    A ∈ C := h.2.1

lemma IsSkewedSector.right_mem {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    B ∈ C := h.2.2.1

lemma IsSkewedSector.dist_center_le {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) :
    dist P C.center ≤ C.radius := h.2.2.2.1

lemma IsSkewedSector.not_collinear {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) :
    ¬ Collinear ℝ ({A, B, P} : Set Plane) := h.2.2.2.2

lemma IsSkewedSector.symm {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    IsSkewedSector C B A P := by
  refine ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, ?_⟩
  have hset : ({B, A, P} : Set Plane) = {A, B, P} := Set.insert_comm B A {P}
  rw [hset]
  exact h.not_collinear

lemma IsSkewedSector.left_ne_right {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) : A ≠ B := by
  intro hab
  apply h.not_collinear
  subst hab
  have hset : ({A, A, P} : Set Plane) = {A, P} := by ext x; simp
  rw [hset]
  exact collinear_pair ℝ A P

lemma IsSkewedSector.ne_left {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    P ≠ A := by
  intro hpa
  apply h.not_collinear
  subst hpa
  have hset : ({P, B, P} : Set Plane) = {B, P} := by ext x; simp [or_comm]
  rw [hset]
  exact collinear_pair ℝ B P

lemma IsSkewedSector.ne_right {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    P ≠ B := by
  intro hpb
  apply h.not_collinear
  subst hpb
  have hset : ({A, P, P} : Set Plane) = {A, P} := by ext x; simp
  rw [hset]
  exact collinear_pair ℝ A P

lemma IsSkewedSector.notMem_line_left_right {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) : P ∉ line[ℝ, A, B] := by
  intro hp
  apply h.not_collinear
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  refine ⟨B -ᵥ A, fun x hx ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | hx
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · subst hx
    rw [← vsub_vadd x A, vadd_left_mem_affineSpan_pair] at hp
    rcases hp with ⟨r, hr⟩
    exact ⟨r, by rw [hr, vsub_vadd]⟩

lemma IsSkewedSector.angle_pos {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    0 < ∠ A P B := by
  refine lt_of_le_of_ne (angle_nonneg A P B) (fun h0 ↦ ?_)
  have h0' : ∠ A P B = 0 := h0.symm
  unfold EuclideanGeometry.angle at h0'
  rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
  rcases h0'.2 with ⟨r, _, hr⟩
  apply h.not_collinear
  have hmem : P ∈ ({A, B, P} : Set Plane) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [collinear_iff_of_mem hmem]
  refine ⟨A -ᵥ P, fun x hx ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨r, by rw [← hr, vsub_vadd]⟩
  · exact ⟨0, by simp⟩

lemma IsSkewedSector.angle_lt_pi {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) : ∠ A P B < π := by
  refine lt_of_le_of_ne (angle_le_pi A P B) (fun hpi ↦ ?_)
  unfold EuclideanGeometry.angle at hpi
  rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
  rcases hpi.2 with ⟨r, _, hr⟩
  apply h.not_collinear
  have hmem : P ∈ ({A, B, P} : Set Plane) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [collinear_iff_of_mem hmem]
  refine ⟨A -ᵥ P, fun x hx ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨r, by rw [← hr, vsub_vadd]⟩
  · exact ⟨0, by simp⟩

/-- The open circular arc of `C` with endpoints `A, B` lying strictly on the opposite side of
chord `AB` from `P`. -/
def skewedSectorArc (C : Sphere Plane) (A B P : Plane) : Set Plane :=
  {X : Plane | X ∈ C ∧ line[ℝ, A, B].SOppSide X P}

lemma skewedSectorArc_def (C : Sphere Plane) (A B P : Plane) :
    skewedSectorArc C A B P = {X : Plane | X ∈ C ∧ line[ℝ, A, B].SOppSide X P} :=
  rfl

/-- The open opposite arc of skewed sector `APB` when `P` lies inside `C`, intercepted by
extending segments `AP` and `BP` back through `P` to meet `C`. -/
def oppositeArc (C : Sphere Plane) (A B P : Plane) : Set Plane :=
  skewedSectorArc C (C.secondInter A (P -ᵥ A)) (C.secondInter B (P -ᵥ B)) P

lemma oppositeArc_def (C : Sphere Plane) (A B P : Plane) :
    oppositeArc C A B P =
      skewedSectorArc C (C.secondInter A (P -ᵥ A)) (C.secondInter B (P -ᵥ B)) P :=
  rfl

/-- The unit normal vector to chord `AB` pointing strictly into the open half-plane of
`line[ℝ, A, B]` opposite to `P`. -/
def arcUnitNormal (A B P : Plane) : Plane :=
  let uAB := ‖B -ᵥ A‖⁻¹ • (B -ᵥ A);
  let vPerp := (P -ᵥ A) - ⟪P -ᵥ A, uAB⟫ • uAB;
  -(‖vPerp‖⁻¹ • vPerp)

lemma arcUnitNormal_def (A B P : Plane) :
    arcUnitNormal A B P =
      let uAB := ‖B -ᵥ A‖⁻¹ • (B -ᵥ A);
      let vPerp := (P -ᵥ A) - ⟪P -ᵥ A, uAB⟫ • uAB;
      -(‖vPerp‖⁻¹ • vPerp) :=
  rfl

/-- The midpoint of the circular arc `skewedSectorArc C A B P`. -/
def arcMidpoint (C : Sphere Plane) (A B P : Plane) : Plane :=
  C.center + C.radius • arcUnitNormal A B P

lemma arcMidpoint_def (C : Sphere Plane) (A B P : Plane) :
    arcMidpoint C A B P = C.center + C.radius • arcUnitNormal A B P :=
  rfl

/-- The circular measure (central angle, in `(0, 2 * π)`) of `skewedSectorArc C A B P`. -/
def arcAngle (C : Sphere Plane) (A B P : Plane) : ℝ :=
  2 * ∠ A C.center (arcMidpoint C A B P)

lemma arcAngle_def (C : Sphere Plane) (A B P : Plane) :
    arcAngle C A B P = 2 * ∠ A C.center (arcMidpoint C A B P) :=
  rfl

/-- The height (sagitta) of the circular segment bounded by chord `AB` and
`skewedSectorArc C A B P`. -/
def segmentHeight (C : Sphere Plane) (A B P : Plane) : ℝ :=
  dist (midpoint ℝ A B) (arcMidpoint C A B P)

lemma segmentHeight_def (C : Sphere Plane) (A B P : Plane) :
    segmentHeight C A B P = dist (midpoint ℝ A B) (arcMidpoint C A B P) :=
  rfl

/-- Geometric predicate asserting that circle `W` is the incircle of skewed sector `APB`:
`W` has positive radius, its center lies inside the open angular sector of `∠ APB`, `W` is
tangent to both straight sides `PA` and `PB`, and `W` is internally tangent to `C` at a point
of `skewedSectorArc C A B P`. -/
def IsSkewedSectorIncircle (C : Sphere Plane) (A B P : Plane) (W : Sphere Plane) : Prop :=
  0 < W.radius ∧
    line[ℝ, P, A].SSameSide W.center B ∧
    line[ℝ, P, B].SSameSide W.center A ∧
    Metric.infDist W.center (line[ℝ, P, A] : Set Plane) = W.radius ∧
    Metric.infDist W.center (line[ℝ, P, B] : Set Plane) = W.radius ∧
    dist W.center C.center + W.radius = C.radius ∧
    ∃ T ∈ skewedSectorArc C A B P, T ∈ W

lemma isSkewedSectorIncircle_iff (C : Sphere Plane) (A B P : Plane) (W : Sphere Plane) :
    IsSkewedSectorIncircle C A B P W ↔
      0 < W.radius ∧
        line[ℝ, P, A].SSameSide W.center B ∧
        line[ℝ, P, B].SSameSide W.center A ∧
        Metric.infDist W.center (line[ℝ, P, A] : Set Plane) = W.radius ∧
        Metric.infDist W.center (line[ℝ, P, B] : Set Plane) = W.radius ∧
        dist W.center C.center + W.radius = C.radius ∧
        ∃ T ∈ skewedSectorArc C A B P, T ∈ W :=
  Iff.rfl

/-- Affine-isometry invariance of `IsSkewedSector`. -/
lemma isSkewedSector_map_iff (f : Plane ≃ᵃⁱ[ℝ] Plane) (C : Sphere Plane) (A B P : Plane) :
    IsSkewedSector ⟨f C.center, C.radius⟩ (f A) (f B) (f P) ↔ IsSkewedSector C A B P := by
  have hcol : Collinear ℝ ({f A, f B, f P} : Set Plane) ↔ Collinear ℝ ({A, B, P} : Set Plane) := by
    rw [collinear_iff_of_mem (Set.mem_insert (f A) _),
      collinear_iff_of_mem (Set.mem_insert A _)]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨f.linearIsometryEquiv.symm v, fun x hx ↦ ?_⟩
      have hfx : f x ∈ ({f A, f B, f P} : Set Plane) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      rcases hv (f x) hfx with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      apply f.injective
      rw [hr, AffineIsometryEquiv.map_vadd, map_smul, f.linearIsometryEquiv.apply_symm_apply]
    · rintro ⟨v, hv⟩
      refine ⟨f.linearIsometryEquiv v, fun y hy ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · rcases hv A (by simp) with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        conv_lhs => rw [hr]
        rw [AffineIsometryEquiv.map_vadd, map_smul]
      · rcases hv B (by simp) with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        conv_lhs => rw [hr]
        rw [AffineIsometryEquiv.map_vadd, map_smul]
      · rcases hv P (by simp) with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        conv_lhs => rw [hr]
        rw [AffineIsometryEquiv.map_vadd, map_smul]
  simp only [IsSkewedSector, mem_sphere, f.isometry.dist_eq, hcol]

/-- Affine-isometry invariance of `IsSkewedSectorIncircle`. -/
lemma isSkewedSectorIncircle_map_iff (f : Plane ≃ᵃⁱ[ℝ] Plane)
    (C : Sphere Plane) (A B P : Plane) (W : Sphere Plane) :
    IsSkewedSectorIncircle ⟨f C.center, C.radius⟩ (f A) (f B) (f P)
      ⟨f W.center, W.radius⟩ ↔ IsSkewedSectorIncircle C A B P W := by
  have hline : ∀ X Y : Plane,
      line[ℝ, f X, f Y] = line[ℝ, X, Y].map ↑f.toAffineEquiv := by
    intro X Y
    have hpair : ({f X, f Y} : Set Plane) = (f.toAffineEquiv : Plane →ᵃ[ℝ] Plane) '' {X, Y} := by
      ext z; simp
    rw [hpair, AffineSubspace.map_span]
  have hinf : ∀ X Y Z : Plane,
      Metric.infDist (f Z) (line[ℝ, f X, f Y] : Set Plane) =
        Metric.infDist Z (line[ℝ, X, Y] : Set Plane) := by
    intro X Y Z
    rw [hline X Y, AffineSubspace.coe_map]
    simp only [Metric.infDist, Metric.infEDist, iInf_image]
    change (⨅ b ∈ (line[ℝ, X, Y] : Set Plane), edist (f Z) (f b)).toReal = _
    simp only [f.isometry.edist_eq]
  have hsame : ∀ X Y Z U : Plane,
      line[ℝ, f X, f Y].SSameSide (f Z) (f U) ↔ line[ℝ, X, Y].SSameSide Z U := by
    intro X Y Z U
    rw [hline X Y]
    exact AffineEquiv.sSameSide_map_iff f.toAffineEquiv
  have hopp : ∀ X Y Z U : Plane,
      line[ℝ, f X, f Y].SOppSide (f Z) (f U) ↔ line[ℝ, X, Y].SOppSide Z U := by
    intro X Y Z U
    rw [hline X Y]
    exact AffineEquiv.sOppSide_map_iff f.toAffineEquiv
  have harc : (∃ T ∈ skewedSectorArc ⟨f C.center, C.radius⟩ (f A) (f B) (f P),
      T ∈ (⟨f W.center, W.radius⟩ : Sphere Plane)) ↔
      ∃ T ∈ skewedSectorArc C A B P, T ∈ W := by
    constructor
    · rintro ⟨T, ⟨hTC, hTopp⟩, hTW⟩
      refine ⟨f.symm T, ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_sphere] at hTC ⊢
        rw [← f.isometry.dist_eq, f.apply_symm_apply]
        exact hTC
      · rw [← f.apply_symm_apply T, hopp] at hTopp
        exact hTopp
      · simp only [mem_sphere] at hTW ⊢
        rw [← f.isometry.dist_eq, f.apply_symm_apply]
        exact hTW
    · rintro ⟨T, ⟨hTC, hTopp⟩, hTW⟩
      refine ⟨f T, ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_sphere, f.isometry.dist_eq] at hTC ⊢; exact hTC
      · rw [hopp]; exact hTopp
      · simp only [mem_sphere, f.isometry.dist_eq] at hTW ⊢; exact hTW
  simp only [IsSkewedSectorIncircle, hsame, hinf, f.isometry.dist_eq, harc]

end Papers.arxiv_2101_02593
