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

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Bulging Triangles: Core Definitions and Center Locations

This module introduces the geometric elements of a bulging triangle stemmed from a Euclidean
triangle `t : Affine.Triangle ℝ P`, following Section 2.1 and the beginning of Section 2.2 of
Norihiro Someyama, *Bulging Triangles: Generalization of Reuleaux Triangles* (`arXiv:2108.07725v1`).

## Main declarations

* `Papers.arxiv_2108_07725.sideAB`, `sideBC`, `sideCA`: side lengths of `t`.
* `Papers.arxiv_2108_07725.angleA`, `angleB`, `angleC`: interior angles of `t`.
* `Papers.arxiv_2108_07725.IsNonObtuse`, `IsRightAtC`, `IsIsoscelesRightAtC`, `IsObtuse`:
  angle-type predicates for `t`.
* `Papers.arxiv_2108_07725.sideCenter`: intersection of the perpendicular bisector of a side
  with the sideline of the longer remaining side.
* `Papers.arxiv_2108_07725.abCenter`, `bcCenter`, `caCenter`: the `AB`-, `BC`-, and `CA`-centers
  of a bulging triangle, with uniqueness and segment membership (`abCenter_mem_longer_side`).
* `Papers.arxiv_2108_07725.abRadius`, `bcRadius`, `caRadius`: radii of the three circular arcs.
* `Papers.arxiv_2108_07725.abCentralAngle`, `bcCentralAngle`, `caCentralAngle`: central angles
  of the three circular arcs.
* `Papers.arxiv_2108_07725.abEdgeLength`, `bcEdgeLength`, `caEdgeLength`: arc lengths of the
  three round edges of the bulging triangle.

## Source correspondence

* Section 2.1 (`_arXiv__Bulging_Triangle.tex`, lines 115–169, Remark 2.1): `sideCenter`,
  `abCenter`, `bcCenter`, `caCenter`, `abRadius`, `abEdgeLength`, `equilateral_centers`.
* Proposition 2.1 (``, lines 174–189): `abCenter_mem_longer_side`,
  `abCenter_sbtw_bc_of_angleB_lt_angleA`, `abCenter_sbtw_ca_of_angleA_lt_angleB`.
* Definition 2.1 (lines 215–221): `IsRightAtC`, `IsIsoscelesRightAtC`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open Affine AffineSubspace EuclideanGeometry
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2108_07725

variable {V : Type*} {P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-! ### Vertices, side lengths, angles, and angle classifications -/

/-- The first vertex `A = t.points 0` of a triangle `t`. -/
noncomputable def vertexA (t : Triangle ℝ P) : P := t.points 0

/-- The second vertex `B = t.points 1` of a triangle `t`. -/
noncomputable def vertexB (t : Triangle ℝ P) : P := t.points 1

/-- The third vertex `C = t.points 2` of a triangle `t`. -/
noncomputable def vertexC (t : Triangle ℝ P) : P := t.points 2

theorem vertexA_def (t : Triangle ℝ P) : vertexA t = t.points 0 := rfl

theorem vertexB_def (t : Triangle ℝ P) : vertexB t = t.points 1 := rfl

theorem vertexC_def (t : Triangle ℝ P) : vertexC t = t.points 2 := rfl

/-- The side length `|\overline{AB}|` of `t`. -/
noncomputable def sideAB (t : Triangle ℝ P) : ℝ := dist (t.points 0) (t.points 1)

/-- The side length `|\overline{BC}|` of `t`. -/
noncomputable def sideBC (t : Triangle ℝ P) : ℝ := dist (t.points 1) (t.points 2)

/-- The side length `|\overline{CA}|` of `t`. -/
noncomputable def sideCA (t : Triangle ℝ P) : ℝ := dist (t.points 2) (t.points 0)

theorem sideAB_def (t : Triangle ℝ P) : sideAB t = dist (t.points 0) (t.points 1) := rfl

theorem sideBC_def (t : Triangle ℝ P) : sideBC t = dist (t.points 1) (t.points 2) := rfl

theorem sideCA_def (t : Triangle ℝ P) : sideCA t = dist (t.points 2) (t.points 0) := rfl

/-- The interior angle `\angle BAC` at `A = t.points 0`. -/
noncomputable def angleA (t : Triangle ℝ P) : ℝ := ∠ (t.points 1) (t.points 0) (t.points 2)

/-- The interior angle `\angle ABC` at `B = t.points 1`. -/
noncomputable def angleB (t : Triangle ℝ P) : ℝ := ∠ (t.points 0) (t.points 1) (t.points 2)

/-- The interior angle `\angle BCA` at `C = t.points 2`. -/
noncomputable def angleC (t : Triangle ℝ P) : ℝ := ∠ (t.points 1) (t.points 2) (t.points 0)

theorem angleA_def (t : Triangle ℝ P) :
    angleA t = ∠ (t.points 1) (t.points 0) (t.points 2) := rfl

theorem angleB_def (t : Triangle ℝ P) :
    angleB t = ∠ (t.points 0) (t.points 1) (t.points 2) := rfl

theorem angleC_def (t : Triangle ℝ P) :
    angleC t = ∠ (t.points 1) (t.points 2) (t.points 0) := rfl

theorem not_collinear_vertices (t : Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 0, t.points 1, t.points 2} : Set P) := by
  have hpts : ![t.points 0, t.points 1, t.points 2] = t.points :=
    funext fun i ↦ by fin_cases i <;> rfl
  exact affineIndependent_iff_not_collinear_set.mp (hpts ▸ t.independent)

theorem not_collinear_102 (t : Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 1, t.points 0, t.points 2} : Set P) := by
  intro hcol
  apply not_collinear_vertices t
  exact hcol.subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

theorem not_collinear_120 (t : Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 1, t.points 2, t.points 0} : Set P) := by
  intro hcol
  apply not_collinear_vertices t
  exact hcol.subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

theorem not_collinear_201 (t : Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 2, t.points 0, t.points 1} : Set P) := by
  intro hcol
  apply not_collinear_vertices t
  exact hcol.subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

theorem vertex_ne_01 (t : Triangle ℝ P) : t.points 0 ≠ t.points 1 :=
  t.independent.injective.ne (by decide)

theorem vertex_ne_12 (t : Triangle ℝ P) : t.points 1 ≠ t.points 2 :=
  t.independent.injective.ne (by decide)

theorem vertex_ne_20 (t : Triangle ℝ P) : t.points 2 ≠ t.points 0 :=
  t.independent.injective.ne (by decide)

theorem sideAB_pos (t : Triangle ℝ P) : 0 < sideAB t :=
  dist_pos.mpr (vertex_ne_01 t)

theorem sideBC_pos (t : Triangle ℝ P) : 0 < sideBC t :=
  dist_pos.mpr (vertex_ne_12 t)

theorem sideCA_pos (t : Triangle ℝ P) : 0 < sideCA t :=
  dist_pos.mpr (vertex_ne_20 t)

theorem angleA_pos (t : Triangle ℝ P) : 0 < angleA t :=
  angle_pos_of_not_collinear (not_collinear_102 t)

theorem angleB_pos (t : Triangle ℝ P) : 0 < angleB t :=
  angle_pos_of_not_collinear (not_collinear_vertices t)

theorem angleC_pos (t : Triangle ℝ P) : 0 < angleC t :=
  angle_pos_of_not_collinear (not_collinear_120 t)

theorem angleA_lt_pi (t : Triangle ℝ P) : angleA t < π :=
  angle_lt_pi_of_not_collinear (not_collinear_102 t)

theorem angleB_lt_pi (t : Triangle ℝ P) : angleB t < π :=
  angle_lt_pi_of_not_collinear (not_collinear_vertices t)

theorem angleC_lt_pi (t : Triangle ℝ P) : angleC t < π :=
  angle_lt_pi_of_not_collinear (not_collinear_120 t)

theorem angleA_add_angleB_add_angleC (t : Triangle ℝ P) :
    angleA t + angleB t + angleC t = π := by
  have hne : t.points 1 ≠ t.points 0 := (vertex_ne_01 t).symm
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  have h := angle_add_angle_add_angle_eq_pi C hne
  rw [angleA_def, angleB_def, angleC_def]
  change ∠ B A C + ∠ A B C + ∠ B C A = π
  rw [angle_comm C A B] at h
  linarith

theorem angleB_lt_angleA_iff_sideCA_lt_sideBC (t : Triangle ℝ P) :
    angleB t < angleA t ↔ sideCA t < sideBC t := by
  have hnc := not_collinear_201 t
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [angleB_def, angleA_def, sideCA_def, sideBC_def]
  change ∠ A B C < ∠ B A C ↔ dist C A < dist B C
  rw [angle_comm A B C, angle_comm B A C, dist_comm B C]
  exact angle_lt_iff_dist_lt hnc

theorem angleB_le_angleA_iff_sideCA_le_sideBC (t : Triangle ℝ P) :
    angleB t ≤ angleA t ↔ sideCA t ≤ sideBC t := by
  have hnc := not_collinear_201 t
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [angleB_def, angleA_def, sideCA_def, sideBC_def]
  change ∠ A B C ≤ ∠ B A C ↔ dist C A ≤ dist B C
  rw [angle_comm A B C, angle_comm B A C, dist_comm B C]
  exact angle_le_iff_dist_le hnc

theorem angleB_eq_angleA_iff_sideCA_eq_sideBC (t : Triangle ℝ P) :
    angleB t = angleA t ↔ sideCA t = sideBC t := by
  have h1 := angleB_le_angleA_iff_sideCA_le_sideBC t
  have h2 := angleB_lt_angleA_iff_sideCA_lt_sideBC t
  constructor
  · intro h
    have hle1 : sideCA t ≤ sideBC t := h1.mp h.le
    have hnot : ¬sideCA t < sideBC t := mt h2.mpr (not_lt.mpr h.ge)
    linarith
  · intro h
    have hle1 : angleB t ≤ angleA t := h1.mpr h.le
    have hnot : ¬angleB t < angleA t := mt h2.mp (not_lt.mpr h.ge)
    linarith

theorem angleC_lt_angleB_iff_sideAB_lt_sideCA (t : Triangle ℝ P) :
    angleC t < angleB t ↔ sideAB t < sideCA t := by
  have hnc := not_collinear_vertices t
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [angleC_def, angleB_def, sideAB_def, sideCA_def]
  change ∠ B C A < ∠ A B C ↔ dist A B < dist C A
  rw [angle_comm B C A, dist_comm C A]
  exact angle_lt_iff_dist_lt hnc

theorem angleC_le_angleB_iff_sideAB_le_sideCA (t : Triangle ℝ P) :
    angleC t ≤ angleB t ↔ sideAB t ≤ sideCA t := by
  have hnc := not_collinear_vertices t
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [angleC_def, angleB_def, sideAB_def, sideCA_def]
  change ∠ B C A ≤ ∠ A B C ↔ dist A B ≤ dist C A
  rw [angle_comm B C A, dist_comm C A]
  exact angle_le_iff_dist_le hnc

theorem angleC_eq_angleB_iff_sideAB_eq_sideCA (t : Triangle ℝ P) :
    angleC t = angleB t ↔ sideAB t = sideCA t := by
  have h1 := angleC_le_angleB_iff_sideAB_le_sideCA t
  have h2 := angleC_lt_angleB_iff_sideAB_lt_sideCA t
  constructor
  · intro h
    have hle1 : sideAB t ≤ sideCA t := h1.mp h.le
    have hnot : ¬sideAB t < sideCA t := mt h2.mpr (not_lt.mpr h.ge)
    linarith
  · intro h
    have hle1 : angleC t ≤ angleB t := h1.mpr h.le
    have hnot : ¬angleC t < angleB t := mt h2.mp (not_lt.mpr h.ge)
    linarith

theorem angleA_lt_angleC_iff_sideBC_lt_sideAB (t : Triangle ℝ P) :
    angleA t < angleC t ↔ sideBC t < sideAB t := by
  have hnc := not_collinear_120 t
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [angleA_def, angleC_def, sideBC_def, sideAB_def]
  change ∠ B A C < ∠ B C A ↔ dist B C < dist A B
  rw [dist_comm A B]
  exact angle_lt_iff_dist_lt hnc

theorem angleA_le_angleC_iff_sideBC_le_sideAB (t : Triangle ℝ P) :
    angleA t ≤ angleC t ↔ sideBC t ≤ sideAB t := by
  have hnc := not_collinear_120 t
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [angleA_def, angleC_def, sideBC_def, sideAB_def]
  change ∠ B A C ≤ ∠ B C A ↔ dist B C ≤ dist A B
  rw [dist_comm A B]
  exact angle_le_iff_dist_le hnc

theorem angleA_eq_angleC_iff_sideBC_eq_sideAB (t : Triangle ℝ P) :
    angleA t = angleC t ↔ sideBC t = sideAB t := by
  have h1 := angleA_le_angleC_iff_sideBC_le_sideAB t
  have h2 := angleA_lt_angleC_iff_sideBC_lt_sideAB t
  constructor
  · intro h
    have hle1 : sideBC t ≤ sideAB t := h1.mp h.le
    have hnot : ¬sideBC t < sideAB t := mt h2.mpr (not_lt.mpr h.ge)
    linarith
  · intro h
    have hle1 : angleA t ≤ angleC t := h1.mpr h.le
    have hnot : ¬angleA t < angleC t := mt h2.mp (not_lt.mpr h.ge)
    linarith

private lemma strict_triangle_ineq_of_angle_lt_pi {x y z : P} (hxy_ne : x ≠ y) (hzy_ne : z ≠ y)
    (hlt : ∠ x y z < π) :
    dist x z < dist x y + dist z y := by
  have hcos := law_cos x y z
  have hcos_gt : -1 < Real.cos (∠ x y z) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg x y z) (le_refl π) hlt
  have hxy : 0 < dist x y := dist_pos.mpr hxy_ne
  have hzy : 0 < dist z y := dist_pos.mpr hzy_ne
  simp only [← sq] at hcos
  have hprod : 0 < 2 * dist x y * dist z y * (1 + Real.cos (∠ x y z)) :=
    mul_pos (mul_pos (mul_pos zero_lt_two hxy) hzy) (by linarith)
  have hdiff : (dist x y + dist z y) ^ 2 - dist x z ^ 2 =
      2 * dist x y * dist z y * (1 + Real.cos (∠ x y z)) := by
    rw [hcos]; ring
  have hsq : dist x z ^ 2 < (dist x y + dist z y) ^ 2 := by linarith
  exact (sq_lt_sq₀ dist_nonneg (by linarith)).mp hsq

theorem triangle_ineq_sideAB (t : Triangle ℝ P) : sideAB t < sideBC t + sideCA t := by
  have h := strict_triangle_ineq_of_angle_lt_pi
    (t.independent.injective.ne (by decide)) (t.independent.injective.ne (by decide))
    (angleC_lt_pi t)
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [sideAB_def, sideBC_def, sideCA_def]
  change dist A B < dist B C + dist C A
  rw [dist_comm A B, dist_comm C A]
  exact h

theorem triangle_ineq_sideBC (t : Triangle ℝ P) : sideBC t < sideCA t + sideAB t := by
  have h := strict_triangle_ineq_of_angle_lt_pi
    (t.independent.injective.ne (by decide)) (t.independent.injective.ne (by decide))
    (angleA_lt_pi t)
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [sideBC_def, sideCA_def, sideAB_def]
  change dist B C < dist C A + dist A B
  rw [dist_comm A B, add_comm]
  exact h

theorem triangle_ineq_sideCA (t : Triangle ℝ P) : sideCA t < sideAB t + sideBC t := by
  have h := strict_triangle_ineq_of_angle_lt_pi
    (t.independent.injective.ne (by decide)) (t.independent.injective.ne (by decide))
    (angleB_lt_pi t)
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [sideCA_def, sideAB_def, sideBC_def]
  change dist C A < dist A B + dist B C
  rw [dist_comm C A, dist_comm B C]
  exact h

/-- A triangle is non-obtuse (acute or right-angled) when all three interior angles are at most
`\pi / 2`. -/
def IsNonObtuse (t : Triangle ℝ P) : Prop :=
  angleA t ≤ π / 2 ∧ angleB t ≤ π / 2 ∧ angleC t ≤ π / 2

theorem isNonObtuse_def (t : Triangle ℝ P) :
    IsNonObtuse t ↔ angleA t ≤ π / 2 ∧ angleB t ≤ π / 2 ∧ angleC t ≤ π / 2 :=
  Iff.rfl

/-- Definition 2.1: a right-angled triangle with right angle at `C = t.points 2`. -/
def IsRightAtC (t : Triangle ℝ P) : Prop :=
  angleC t = π / 2

theorem isRightAtC_def (t : Triangle ℝ P) :
    IsRightAtC t ↔ angleC t = π / 2 :=
  Iff.rfl

/-- Definition 2.1: an isosceles right-angled triangle at `C`, i.e. `\angle BCA = \pi / 2` and
`|\overline{BC}| = |\overline{CA}|`. -/
def IsIsoscelesRightAtC (t : Triangle ℝ P) : Prop :=
  IsRightAtC t ∧ sideBC t = sideCA t

theorem isIsoscelesRightAtC_def (t : Triangle ℝ P) :
    IsIsoscelesRightAtC t ↔ IsRightAtC t ∧ sideBC t = sideCA t :=
  Iff.rfl

/-- A triangle is obtuse when at least one interior angle strictly exceeds `\pi / 2`. -/
def IsObtuse (t : Triangle ℝ P) : Prop :=
  π / 2 < angleA t ∨ π / 2 < angleB t ∨ π / 2 < angleC t

theorem isObtuse_def (t : Triangle ℝ P) :
    IsObtuse t ↔ π / 2 < angleA t ∨ π / 2 < angleB t ∨ π / 2 < angleC t :=
  Iff.rfl

theorem isNonObtuse_iff_not_isObtuse (t : Triangle ℝ P) :
    IsNonObtuse t ↔ ¬IsObtuse t := by
  unfold IsNonObtuse IsObtuse
  push Not
  rfl

theorem acuteAngled_implies_isNonObtuse {t : Triangle ℝ P} (h : t.AcuteAngled) :
    IsNonObtuse t := by
  rw [Triangle.acuteAngled_iff_angle_lt] at h
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  rw [IsNonObtuse, angleA_def, angleB_def, angleC_def]
  change ∠ B A C ≤ π / 2 ∧ ∠ A B C ≤ π / 2 ∧ ∠ B C A ≤ π / 2
  rw [angle_comm B A C]
  exact ⟨h.2.2.le, h.1.le, h.2.1.le⟩

theorem IsRightAtC.angleA_add_angleB {t : Triangle ℝ P} (h : IsRightAtC t) :
    angleA t + angleB t = π / 2 := by
  have hsum := angleA_add_angleB_add_angleC t
  rw [IsRightAtC] at h
  linarith

theorem IsRightAtC.angleA_lt_pi_div_two {t : Triangle ℝ P} (h : IsRightAtC t) :
    angleA t < π / 2 := by
  linarith [h.angleA_add_angleB, angleB_pos t]

theorem IsRightAtC.angleB_lt_pi_div_two {t : Triangle ℝ P} (h : IsRightAtC t) :
    angleB t < π / 2 := by
  linarith [h.angleA_add_angleB, angleA_pos t]

theorem IsRightAtC.isNonObtuse {t : Triangle ℝ P} (h : IsRightAtC t) : IsNonObtuse t :=
  ⟨h.angleA_lt_pi_div_two.le, h.angleB_lt_pi_div_two.le, h.le⟩

theorem IsRightAtC.pythagorean {t : Triangle ℝ P} (h : IsRightAtC t) :
    sideAB t ^ 2 = sideBC t ^ 2 + sideCA t ^ 2 := by
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  have hcos := law_cos A C B
  rw [IsRightAtC, angleC_def] at h
  change ∠ B C A = π / 2 at h
  rw [angle_comm] at h
  rw [h, Real.cos_pi_div_two] at hcos
  rw [sideAB_def, sideBC_def, sideCA_def]
  change dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2
  rw [dist_comm C A]
  simp only [← sq] at hcos
  linarith

theorem IsRightAtC.sin_angleB {t : Triangle ℝ P} (h : IsRightAtC t) :
    Real.sin (angleB t) = sideCA t / sideAB t := by
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  have hsin3 := law_sin B C A
  rw [IsRightAtC, angleC_def] at h
  change ∠ B C A = π / 2 at h
  rw [h, Real.sin_pi_div_two, one_mul, ← angleB_def, ← sideAB_def, ← sideCA_def] at hsin3
  have hab : sideAB t ≠ 0 := (sideAB_pos t).ne'
  field_simp [hab]
  linarith

theorem IsRightAtC.cos_angleB {t : Triangle ℝ P} (h : IsRightAtC t) :
    Real.cos (angleB t) = sideBC t / sideAB t := by
  have hA : angleA t = π / 2 - angleB t := by linarith [h.angleA_add_angleB]
  rw [← Real.sin_pi_div_two_sub, ← hA]
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  have hsin2 := law_sin C A B
  rw [IsRightAtC, angleC_def] at h
  change ∠ B C A = π / 2 at h
  rw [h, Real.sin_pi_div_two, one_mul, ← sideBC_def, ← sideAB_def,
    angle_comm C A B, ← angleA_def] at hsin2
  have hab : sideAB t ≠ 0 := (sideAB_pos t).ne'
  field_simp [hab]
  linarith

theorem IsRightAtC.tan_angleB {t : Triangle ℝ P} (h : IsRightAtC t) :
    Real.tan (angleB t) = sideCA t / sideBC t := by
  rw [Real.tan_eq_sin_div_cos, h.sin_angleB, h.cos_angleB]
  have hab : sideAB t ≠ 0 := (sideAB_pos t).ne'
  have hbc : sideBC t ≠ 0 := (sideBC_pos t).ne'
  field_simp [hab, hbc]

theorem IsRightAtC.angleB_eq_arctan {t : Triangle ℝ P} (h : IsRightAtC t) :
    angleB t = Real.arctan (sideCA t / sideBC t) := by
  rw [← h.tan_angleB]
  refine (Real.arctan_tan ?_ h.angleB_lt_pi_div_two).symm
  linarith [angleB_pos t, Real.pi_pos]

/-! ### Perpendicular-bisector side-centers (`AB`-, `BC`-, `CA`-centers) -/

/-- The `AB`-center of a triangle `ABC`: the intersection of the perpendicular bisector of
`\overline{AB}` with the sideline of the longer of the remaining two sides `\overline{BC}` and
`\overline{CA}`. -/
noncomputable def sideCenter (A B C : P) : P :=
  if dist C A ≤ dist B C then
    AffineMap.lineMap B C (dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫))
  else
    AffineMap.lineMap A C (dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫))

theorem sideCenter_eq_lineMap_bc_of_le {A B C : P} (h : dist C A ≤ dist B C) :
    sideCenter A B C = AffineMap.lineMap B C (dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫)) := by
  simp [sideCenter, h]

theorem sideCenter_eq_lineMap_ca_of_gt {A B C : P} (h : dist B C < dist C A) :
    sideCenter A B C = AffineMap.lineMap A C (dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫)) := by
  simp [sideCenter, not_le.mpr h]

private lemma two_mul_inner_eq_law_cos (x y z : P) :
    2 * ⟪y -ᵥ x, z -ᵥ x⟫ = dist y x ^ 2 + dist z x ^ 2 - dist y z ^ 2 := by
  have hcos := law_cos y x z
  have hinner : ⟪y -ᵥ x, z -ᵥ x⟫ = dist y x * dist z x * Real.cos (∠ y x z) := by
    rw [dist_eq_norm_vsub V y x, dist_eq_norm_vsub V z x, mul_comm,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    rfl
  nlinarith [sq (dist y x), sq (dist z x), sq (dist y z)]

private lemma inner_pos_of_dist_le {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hle : dist C A ≤ dist B C) :
    0 < ⟪C -ᵥ B, A -ᵥ B⟫ := by
  have hne' : A ≠ B := ne₁₂_of_not_collinear hnc
  have hlaw := two_mul_inner_eq_law_cos B C A
  rw [dist_comm C A] at hle
  have hca2 : dist A C ^ 2 ≤ dist B C ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
  have hab_pos : 0 < dist A B ^ 2 := sq_pos_of_pos (dist_pos.mpr hne')
  rw [dist_comm C B, dist_comm C A] at hlaw
  linarith

private lemma sbtw_lineMap_of_Ioo {x y : P} (hxy : x ≠ y) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Sbtw ℝ x (AffineMap.lineMap x y r) y := by
  refine ⟨⟨r, ⟨hr0.le, hr1.le⟩, rfl⟩, ?_, ?_⟩
  · intro heq
    have hv : AffineMap.lineMap x y r -ᵥ x = (0 : V) := by rw [heq, vsub_self]
    rw [AffineMap.lineMap_vsub_left, smul_eq_zero] at hv
    rcases hv with rfl | hyx
    · linarith
    · exact hxy (vsub_eq_zero_iff_eq.mp hyx).symm
  · intro heq
    have hv : y -ᵥ AffineMap.lineMap x y r = (0 : V) := by rw [heq, vsub_self]
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub] at hv
    have hv' : (1 - r) • (y -ᵥ x) = (0 : V) := by
      rw [sub_smul, one_smul]
      exact hv
    rcases smul_eq_zero.mp hv' with h1 | hyx
    · linarith
    · exact hxy (vsub_eq_zero_iff_eq.mp hyx).symm

theorem sideCenter_mem_perpBisector {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    sideCenter A B C ∈ perpBisector A B := by
  by_cases hle : dist C A ≤ dist B C
  · rw [sideCenter_eq_lineMap_bc_of_le hle, mem_perpBisector_iff_inner_eq_inner]
    have hpos := inner_pos_of_dist_le hnc hle
    have hne : 2 * ⟪C -ᵥ B, A -ᵥ B⟫ ≠ 0 := by linarith
    have hv : AffineMap.lineMap B C (dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫)) -ᵥ B =
        (dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫)) • (C -ᵥ B) := AffineMap.lineMap_vsub_left _ _ _
    have hvA : AffineMap.lineMap B C (dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫)) -ᵥ A =
        (dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫)) • (C -ᵥ B) + (B -ᵥ A) := by
      rw [← vsub_add_vsub_cancel _ B A, hv]
    rw [hv, hvA, inner_add_left, inner_smul_left, inner_smul_left,
      ← neg_vsub_eq_vsub_rev A B, inner_neg_left, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V A B]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hne]
    ring
  · have hgt : dist B C < dist C A := not_le.mp hle
    have hnc' : ¬Collinear ℝ ({B, A, C} : Set P) := by
      rwa [Set.insert_comm B A {C}]
    have hpos := inner_pos_of_dist_le hnc' (by rw [dist_comm C B, dist_comm A C]; exact hgt.le)
    rw [sideCenter_eq_lineMap_ca_of_gt hgt, mem_perpBisector_iff_inner_eq_inner]
    have hne : 2 * ⟪C -ᵥ A, B -ᵥ A⟫ ≠ 0 := by linarith
    have hv : AffineMap.lineMap A C (dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫)) -ᵥ A =
        (dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫)) • (C -ᵥ A) := AffineMap.lineMap_vsub_left _ _ _
    have hvB : AffineMap.lineMap A C (dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫)) -ᵥ B =
        (dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫)) • (C -ᵥ A) + (A -ᵥ B) := by
      rw [← vsub_add_vsub_cancel _ A B, hv]
    rw [hv, hvB, inner_add_left, inner_smul_left, inner_smul_left,
      ← neg_vsub_eq_vsub_rev B A, inner_neg_left, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V B A, dist_comm B A]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hne]
    ring

theorem dist_sideCenter_eq {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    dist (sideCenter A B C) A = dist (sideCenter A B C) B :=
  mem_perpBisector_iff_dist_eq.mp (sideCenter_mem_perpBisector hnc)

theorem sideCenter_eq_third_of_eq {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (heq : dist C A = dist B C) :
    sideCenter A B C = C := by
  rw [sideCenter_eq_lineMap_bc_of_le heq.le]
  have hpos := inner_pos_of_dist_le hnc heq.le
  have hlaw := two_mul_inner_eq_law_cos B C A
  rw [dist_comm C B] at hlaw
  have hratio : dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫) = 1 := by
    rw [div_eq_one_iff_eq (by linarith), hlaw, heq]
    ring
  rw [hratio, AffineMap.lineMap_apply_one]

theorem sideCenter_sbtw_bc_of_lt {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (_hangleB : ∠ A B C ≤ π / 2) (hlt : dist C A < dist B C) :
    Sbtw ℝ B (sideCenter A B C) C := by
  rw [sideCenter_eq_lineMap_bc_of_le hlt.le]
  have hpos := inner_pos_of_dist_le hnc hlt.le
  have hab_pos : 0 < dist A B ^ 2 := sq_pos_of_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
  have ht0 : 0 < dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫) := div_pos hab_pos (by linarith)
  have hlaw := two_mul_inner_eq_law_cos B C A
  rw [dist_comm C A] at hlt
  rw [dist_comm C B, dist_comm C A] at hlaw
  have hca2 : dist A C ^ 2 < dist B C ^ 2 := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hlt
  have ht1 : dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫) < 1 := by
    rw [div_lt_one (by linarith), hlaw]
    linarith
  exact sbtw_lineMap_of_Ioo (ne₂₃_of_not_collinear hnc) ht0 ht1

theorem sideCenter_wbtw_bc_of_le {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hangleB : ∠ A B C ≤ π / 2) (hle : dist C A ≤ dist B C) :
    Wbtw ℝ B (sideCenter A B C) C := by
  rcases hle.lt_or_eq with hlt | heq
  · exact (sideCenter_sbtw_bc_of_lt hnc hangleB hlt).wbtw
  · rw [sideCenter_eq_third_of_eq hnc heq]
    exact wbtw_self_right ℝ B C

theorem sideCenter_sbtw_ca_of_gt {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (_hangleA : ∠ B A C ≤ π / 2) (hgt : dist B C < dist C A) :
    Sbtw ℝ C (sideCenter A B C) A := by
  have hnc' : ¬Collinear ℝ ({B, A, C} : Set P) := by rwa [Set.insert_comm B A {C}]
  have hpos := inner_pos_of_dist_le hnc' (by rw [dist_comm C B, dist_comm A C]; exact hgt.le)
  rw [sideCenter_eq_lineMap_ca_of_gt hgt]
  have hab_pos : 0 < dist A B ^ 2 := sq_pos_of_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
  have ht0 : 0 < dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫) := div_pos hab_pos (by linarith)
  have hlaw := two_mul_inner_eq_law_cos A C B
  rw [dist_comm B A, dist_comm C B] at hlaw
  have hbc2 : dist B C ^ 2 < dist C A ^ 2 := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hgt
  have ht1 : dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫) < 1 := by
    rw [div_lt_one (by linarith), hlaw]
    linarith
  exact (sbtw_lineMap_of_Ioo (ne₁₃_of_not_collinear hnc) ht0 ht1).symm

theorem sideCenter_wbtw_ca_of_gt {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hangleA : ∠ B A C ≤ π / 2) (hgt : dist B C < dist C A) :
    Wbtw ℝ C (sideCenter A B C) A :=
  (sideCenter_sbtw_ca_of_gt hnc hangleA hgt).wbtw

/-- Uniqueness of the `AB`-center on the union of the other two sides `\overline{BC}` and
`\overline{CA}` when the base angles at `A` and `B` are non-obtuse. -/
theorem eq_sideCenter_of_mem_perpBisector_of_wbtw {A B C X : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (_hangleA : ∠ B A C ≤ π / 2) (_hangleB : ∠ A B C ≤ π / 2)
    (hperp : X ∈ perpBisector A B) (hseg : Wbtw ℝ B X C ∨ Wbtw ℝ C X A) :
    X = sideCenter A B C := by
  rcases hseg with ⟨v, ⟨hv0, hv1⟩, hX⟩ | ⟨u, ⟨hu0, hu1⟩, hX⟩
  · have hline : X = AffineMap.lineMap B C v := hX.symm
    have hinner_eq := mem_perpBisector_iff_inner_eq_inner.mp hperp
    rw [hline] at hinner_eq
    have hvB : AffineMap.lineMap B C v -ᵥ B = v • (C -ᵥ B) := AffineMap.lineMap_vsub_left _ _ _
    have hvA : AffineMap.lineMap B C v -ᵥ A = v • (C -ᵥ B) + (B -ᵥ A) := by
      rw [← vsub_add_vsub_cancel _ B A, hvB]
    rw [hvB, hvA, inner_add_left, inner_smul_left, inner_smul_left,
      ← neg_vsub_eq_vsub_rev A B, inner_neg_left, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V A B] at hinner_eq
    simp only [starRingEnd_apply, star_trivial] at hinner_eq
    have h2v : v * (2 * ⟪C -ᵥ B, A -ᵥ B⟫) = dist A B ^ 2 := by linarith
    have hab_pos : 0 < dist A B ^ 2 := sq_pos_of_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
    have hpos : 0 < ⟪C -ᵥ B, A -ᵥ B⟫ := by
      by_contra! hle0
      have : v * (2 * ⟪C -ᵥ B, A -ᵥ B⟫) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0 (by linarith)
      linarith
    have hv_eq : v = dist A B ^ 2 / (2 * ⟪C -ᵥ B, A -ᵥ B⟫) :=
      eq_div_of_mul_eq (by linarith) h2v
    have hle : dist C A ≤ dist B C := by
      have hlaw := two_mul_inner_eq_law_cos B C A
      rw [dist_comm C B] at hlaw
      rw [dist_comm C A] at hlaw ⊢
      have hv_le : dist A B ^ 2 ≤ 2 * ⟪C -ᵥ B, A -ᵥ B⟫ := by
        rw [← h2v]; nlinarith
      have hsq : dist A C ^ 2 ≤ dist B C ^ 2 := by linarith
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
    rw [hline, hv_eq, ← sideCenter_eq_lineMap_bc_of_le hle]
  · have hline : X = AffineMap.lineMap C A u := hX.symm
    have hinner_eq := mem_perpBisector_iff_inner_eq_inner.mp hperp
    rw [hline] at hinner_eq
    have huC : AffineMap.lineMap C A u -ᵥ C = u • (A -ᵥ C) := AffineMap.lineMap_vsub_left _ _ _
    have huA : AffineMap.lineMap C A u -ᵥ A = (u - 1) • (A -ᵥ C) := by
      rw [← vsub_add_vsub_cancel _ C A, huC, ← neg_vsub_eq_vsub_rev A C, sub_smul, one_smul]
      abel
    have huB : AffineMap.lineMap C A u -ᵥ B = u • (A -ᵥ C) + (C -ᵥ B) := by
      rw [← vsub_add_vsub_cancel _ C B, huC]
    rw [huA, huB, inner_add_left, inner_smul_left, inner_smul_left,
      ← neg_vsub_eq_vsub_rev B A, inner_neg_right, inner_neg_right] at hinner_eq
    simp only [starRingEnd_apply, star_trivial] at hinner_eq
    have hinner1 : ⟪A -ᵥ C, B -ᵥ A⟫ = -⟪C -ᵥ A, B -ᵥ A⟫ := by
      rw [← neg_vsub_eq_vsub_rev C A, inner_neg_left]
    have hinner2 : ⟪C -ᵥ B, B -ᵥ A⟫ = ⟪C -ᵥ A, B -ᵥ A⟫ - dist A B ^ 2 := by
      have : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
      rw [this, inner_sub_left, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V B A,
        dist_comm B A]
    rw [hinner1, hinner2] at hinner_eq
    have h2u : (1 - u) * (2 * ⟪C -ᵥ A, B -ᵥ A⟫) = dist A B ^ 2 := by linarith
    have hab_pos : 0 < dist A B ^ 2 := sq_pos_of_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
    have hpos : 0 < ⟪C -ᵥ A, B -ᵥ A⟫ := by
      by_contra! hle0
      have : (1 - u) * (2 * ⟪C -ᵥ A, B -ᵥ A⟫) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hu_eq : 1 - u = dist A B ^ 2 / (2 * ⟪C -ᵥ A, B -ᵥ A⟫) :=
      eq_div_of_mul_eq (by linarith) h2u
    have hline' : X = AffineMap.lineMap A C (1 - u) := by
      rw [hline, AffineMap.lineMap_apply, AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq,
        vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev C A]
      module
    have hle : dist B C ≤ dist C A := by
      have hlaw := two_mul_inner_eq_law_cos A C B
      rw [dist_comm B A, dist_comm C B] at hlaw
      have hu_le : dist A B ^ 2 ≤ 2 * ⟪C -ᵥ A, B -ᵥ A⟫ := by
        rw [← h2u]; nlinarith
      have hsq : dist B C ^ 2 ≤ dist C A ^ 2 := by linarith
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
    rcases hle.lt_or_eq with hgt | heq
    · rw [hline', hu_eq, ← sideCenter_eq_lineMap_ca_of_gt hgt]
    · have hu0' : 1 - u = 1 := by
        rw [hu_eq, div_eq_one_iff_eq (by linarith), two_mul_inner_eq_law_cos, dist_comm B A,
          dist_comm C B, heq]
        ring
      rw [hline', hu0', AffineMap.lineMap_apply_one, sideCenter_eq_third_of_eq hnc heq.symm]

/-- The `AB`-center `P` of the bulging triangle from `t`. -/
noncomputable def abCenter (t : Triangle ℝ P) : P :=
  sideCenter (t.points 0) (t.points 1) (t.points 2)

/-- The `BC`-center `Q` of the bulging triangle from `t`. -/
noncomputable def bcCenter (t : Triangle ℝ P) : P :=
  sideCenter (t.points 1) (t.points 2) (t.points 0)

/-- The `CA`-center `R` of the bulging triangle from `t`. -/
noncomputable def caCenter (t : Triangle ℝ P) : P :=
  sideCenter (t.points 2) (t.points 0) (t.points 1)

theorem abCenter_def (t : Triangle ℝ P) :
    abCenter t = sideCenter (t.points 0) (t.points 1) (t.points 2) := rfl

theorem bcCenter_def (t : Triangle ℝ P) :
    bcCenter t = sideCenter (t.points 1) (t.points 2) (t.points 0) := rfl

theorem caCenter_def (t : Triangle ℝ P) :
    caCenter t = sideCenter (t.points 2) (t.points 0) (t.points 1) := rfl

theorem dist_abCenter_eq (t : Triangle ℝ P) :
    dist (abCenter t) (t.points 0) = dist (abCenter t) (t.points 1) :=
  dist_sideCenter_eq (not_collinear_vertices t)

theorem dist_bcCenter_eq (t : Triangle ℝ P) :
    dist (bcCenter t) (t.points 1) = dist (bcCenter t) (t.points 2) :=
  dist_sideCenter_eq (not_collinear_120 t)

theorem dist_caCenter_eq (t : Triangle ℝ P) :
    dist (caCenter t) (t.points 2) = dist (caCenter t) (t.points 0) :=
  dist_sideCenter_eq (not_collinear_201 t)

/-- Proposition 2.1 (``): for a non-obtuse triangle, the `AB`-center `P` lies
on the longer of the remaining two sides `\overline{BC}` and `\overline{CA}`. -/
theorem abCenter_mem_longer_side {t : Triangle ℝ P} (h : IsNonObtuse t) :
    (sideCA t ≤ sideBC t ∧ Wbtw ℝ (t.points 1) (abCenter t) (t.points 2)) ∨
    (sideBC t < sideCA t ∧ Wbtw ℝ (t.points 2) (abCenter t) (t.points 0)) := by
  rcases le_or_gt (sideCA t) (sideBC t) with hle | hgt
  · exact Or.inl ⟨hle, sideCenter_wbtw_bc_of_le (not_collinear_vertices t) h.2.1 hle⟩
  · exact Or.inr ⟨hgt, sideCenter_wbtw_ca_of_gt (not_collinear_vertices t) h.1 hgt⟩

/-- Proposition 2.1 (strict form): if `\angle ABC < \angle BAC` (equivalently
`|\overline{CA}| < |\overline{BC}|`), then the `AB`-center `P` lies strictly between `B` and
`C`. -/
theorem abCenter_sbtw_bc_of_angleB_lt_angleA {t : Triangle ℝ P} (h : IsNonObtuse t)
    (hang : angleB t < angleA t) :
    Sbtw ℝ (t.points 1) (abCenter t) (t.points 2) :=
  sideCenter_sbtw_bc_of_lt (not_collinear_vertices t) h.2.1
    ((angleB_lt_angleA_iff_sideCA_lt_sideBC t).mp hang)

/-- Proposition 2.1 (symmetric strict form): if `\angle BAC < \angle ABC`, then the `AB`-center
`P` lies strictly between `C` and `A`. -/
theorem abCenter_sbtw_ca_of_angleA_lt_angleB {t : Triangle ℝ P} (h : IsNonObtuse t)
    (hang : angleA t < angleB t) :
    Sbtw ℝ (t.points 2) (abCenter t) (t.points 0) := by
  have hgt : sideBC t < sideCA t := by
    by_contra! hle
    have := (angleB_le_angleA_iff_sideCA_le_sideBC t).mpr hle
    linarith
  exact sideCenter_sbtw_ca_of_gt (not_collinear_vertices t) h.1 hgt

/-- Remark 2.1: if `\triangle ABC` is equilateral, then the `AB`-center is `C`, the `BC`-center is
`A`, and the `CA`-center is `B`. -/
theorem equilateral_centers {t : Triangle ℝ P} (heq : t.Equilateral) :
    abCenter t = t.points 2 ∧ bcCenter t = t.points 0 ∧ caCenter t = t.points 1 := by
  rcases heq with ⟨r, hr⟩
  refine ⟨sideCenter_eq_third_of_eq (not_collinear_vertices t) ?_,
    sideCenter_eq_third_of_eq (not_collinear_120 t) ?_,
    sideCenter_eq_third_of_eq (not_collinear_201 t) ?_⟩
  · rw [hr 2 0 (by decide), hr 1 2 (by decide)]
  · rw [hr 0 1 (by decide), hr 2 0 (by decide)]
  · rw [hr 1 2 (by decide), hr 0 1 (by decide)]

/-- In a right-angled triangle at `C`, both the `BC`-center and `CA`-center coincide with the
midpoint of the hypotenuse `\overline{AB}`. -/
theorem IsRightAtC.bcCenter_eq_midpoint {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcCenter t = midpoint ℝ (t.points 0) (t.points 1) := by
  have hnc1 := not_collinear_120 t
  have hpyth := h.pythagorean
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  have hmem_perp : midpoint ℝ A B ∈ perpBisector B C := by
    rw [mem_perpBisector_iff_dist_eq]
    have hd1 : dist (midpoint ℝ A B) B = sideAB t / 2 := by
      rw [dist_comm, dist_right_midpoint, ← sideAB_def, Real.norm_ofNat]; ring
    have hd2 : dist (midpoint ℝ A B) C = sideAB t / 2 := by
      have hap := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq C A B
      rw [← sideCA_def, dist_comm C B, ← sideBC_def, ← sideAB_def,
        dist_comm C (midpoint ℝ A B)] at hap
      have hsq : dist (midpoint ℝ A B) C ^ 2 = (sideAB t / 2) ^ 2 := by nlinarith
      exact (sq_eq_sq₀ dist_nonneg (by linarith [sideAB_pos t])).mp hsq
    rw [hd1, hd2]
  have hmem_seg : Wbtw ℝ C (midpoint ℝ A B) A ∨ Wbtw ℝ A (midpoint ℝ A B) B :=
    Or.inr (wbtw_midpoint ℝ A B)
  have hB : ∠ C B A ≤ π / 2 := by
    rw [angle_comm]; exact h.angleB_lt_pi_div_two.le
  have hC : ∠ B C A ≤ π / 2 := h.le
  exact (eq_sideCenter_of_mem_perpBisector_of_wbtw hnc1 hB hC hmem_perp hmem_seg).symm

theorem IsRightAtC.caCenter_eq_midpoint {t : Triangle ℝ P} (h : IsRightAtC t) :
    caCenter t = midpoint ℝ (t.points 0) (t.points 1) := by
  have hnc2 := not_collinear_201 t
  have hpyth := h.pythagorean
  set A := t.points 0
  set B := t.points 1
  set C := t.points 2
  have hmem_perp : midpoint ℝ A B ∈ perpBisector C A := by
    rw [mem_perpBisector_iff_dist_eq]
    have hd0 : dist (midpoint ℝ A B) A = sideAB t / 2 := by
      rw [dist_comm, dist_left_midpoint, ← sideAB_def, Real.norm_ofNat]; ring
    have hd2 : dist (midpoint ℝ A B) C = sideAB t / 2 := by
      have hap := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq C A B
      rw [← sideCA_def, dist_comm C B, ← sideBC_def, ← sideAB_def,
        dist_comm C (midpoint ℝ A B)] at hap
      have hsq : dist (midpoint ℝ A B) C ^ 2 = (sideAB t / 2) ^ 2 := by nlinarith
      exact (sq_eq_sq₀ dist_nonneg (by linarith [sideAB_pos t])).mp hsq
    rw [hd2, hd0]
  have hmem_seg : Wbtw ℝ A (midpoint ℝ A B) B ∨ Wbtw ℝ B (midpoint ℝ A B) C :=
    Or.inl (wbtw_midpoint ℝ A B)
  have hA : ∠ A C B ≤ π / 2 := by
    rw [angle_comm]; exact h.le
  have hB : ∠ C A B ≤ π / 2 := by
    rw [angle_comm]; exact h.angleA_lt_pi_div_two.le
  exact (eq_sideCenter_of_mem_perpBisector_of_wbtw hnc2 hA hB hmem_perp hmem_seg).symm

/-! ### Sector radii, central angles, and round-edge arc lengths -/

/-- The `AB`-radius `r_{AB} = |\overline{AP}| = |\overline{BP}|`. -/
noncomputable def abRadius (t : Triangle ℝ P) : ℝ := dist (abCenter t) (t.points 0)

/-- The `BC`-radius `r_{BC} = |\overline{BQ}| = |\overline{CQ}|`. -/
noncomputable def bcRadius (t : Triangle ℝ P) : ℝ := dist (bcCenter t) (t.points 1)

/-- The `CA`-radius `r_{CA} = |\overline{CR}| = |\overline{AR}|`. -/
noncomputable def caRadius (t : Triangle ℝ P) : ℝ := dist (caCenter t) (t.points 2)

theorem abRadius_def (t : Triangle ℝ P) : abRadius t = dist (abCenter t) (t.points 0) := rfl

theorem bcRadius_def (t : Triangle ℝ P) : bcRadius t = dist (bcCenter t) (t.points 1) := rfl

theorem caRadius_def (t : Triangle ℝ P) : caRadius t = dist (caCenter t) (t.points 2) := rfl

/-- The central angle `\angle APB` of the round edge `\widetilde{AB}`. -/
noncomputable def abCentralAngle (t : Triangle ℝ P) : ℝ :=
  ∠ (t.points 0) (abCenter t) (t.points 1)

/-- The central angle `\angle BQC` of the round edge `\widetilde{BC}`. -/
noncomputable def bcCentralAngle (t : Triangle ℝ P) : ℝ :=
  ∠ (t.points 1) (bcCenter t) (t.points 2)

/-- The central angle `\angle CRA` of the round edge `\widetilde{CA}`. -/
noncomputable def caCentralAngle (t : Triangle ℝ P) : ℝ :=
  ∠ (t.points 2) (caCenter t) (t.points 0)

theorem abCentralAngle_def (t : Triangle ℝ P) :
    abCentralAngle t = ∠ (t.points 0) (abCenter t) (t.points 1) := rfl

theorem bcCentralAngle_def (t : Triangle ℝ P) :
    bcCentralAngle t = ∠ (t.points 1) (bcCenter t) (t.points 2) := rfl

theorem caCentralAngle_def (t : Triangle ℝ P) :
    caCentralAngle t = ∠ (t.points 2) (caCenter t) (t.points 0) := rfl

/-- The arc length `|\widetilde{AB}|` of the round edge `\widetilde{AB}`. -/
noncomputable def abEdgeLength (t : Triangle ℝ P) : ℝ :=
  abRadius t * abCentralAngle t

/-- The arc length `|\widetilde{BC}|` of the round edge `\widetilde{BC}`. -/
noncomputable def bcEdgeLength (t : Triangle ℝ P) : ℝ :=
  bcRadius t * bcCentralAngle t

/-- The arc length `|\widetilde{CA}|` of the round edge `\widetilde{CA}`. -/
noncomputable def caEdgeLength (t : Triangle ℝ P) : ℝ :=
  caRadius t * caCentralAngle t

theorem abEdgeLength_def (t : Triangle ℝ P) :
    abEdgeLength t = abRadius t * abCentralAngle t := rfl

theorem bcEdgeLength_def (t : Triangle ℝ P) :
    bcEdgeLength t = bcRadius t * bcCentralAngle t := rfl

theorem caEdgeLength_def (t : Triangle ℝ P) :
    caEdgeLength t = caRadius t * caCentralAngle t := rfl

end Papers.arxiv_2108_07725
