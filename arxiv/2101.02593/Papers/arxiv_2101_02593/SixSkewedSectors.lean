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

public import Mathlib.Geometry.Euclidean.Angle.Incenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Projection
public import Papers.arxiv_2101_02593.OrthocenterCircles

/-!
# Relationships Between the Incircles of Six Skewed Sectors

This module formalizes the remaining five theorems from Section 5 of `arXiv:2101.02593v1`
concerning the incircles of six skewed sectors formed by cevians through the orthocenter `H`,
incenter `I`, centroid `M`, and circumcenter `O` of a triangle `△ABC`:

* `mixtiH` (Theorem 5.1, `thm:mixti-H`, Figure `fig:mixti-H`): for the orthocenter `H` of acute
  `△ABC`, the extended altitudes divide the circumcircle into six skewed sectors with vertex at
  `H`, and their inradii satisfy `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`.
* `mixtiI` (Theorem 5.2, `thm:mixti-I`, Figure `fig:mixti-I`): for the incenter `I` of `△ABC`,
  the extended angle-bisector cevians divide the circumcircle into six skewed sectors with vertex
  at `I`, and their inradii satisfy `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`.
* `segsM` (Theorem 5.4, `thm:segs-M`, Figures `fig:segs-M`, `fig:sideTriangles`): for the
  centroid `M` of `△ABC`, the extended medians divide the circular segments cut off by the sides
  into six skewed sectors whose inradii satisfy `1 / w₁ + 1 / w₃ + 1 / w₅ = 1 / w₂ + 1 / w₄ +
  1 / w₆`.
* `mixtiO` (Theorem 5.6, `thm:mixti-O`, Figure `fig:mixti-O`): for the circumcenter `O` of acute
  `△ABC`, the extended cevians through `O` divide the circumcircle into six skewed sectors with
  vertex at `O`, and their inradii satisfy `w₁ = w₄`, `w₂ = w₅`, and `w₃ = w₆`.
* `inscribedO` (Theorem 5.7, `thm:inscribed-O`, Figures `fig:inscribed-O`, `fig:sideTriangles`):
  for the circumcenter `O` of acute `△ABC`, the six skewed sectors associated with the six side
  triangles formed by the cevians through `O` have inradii satisfying `w₁ = w₄`, `w₂ = w₅`, and
  `w₃ = w₆`.

## Main declarations

* `Papers.arxiv_2101_02593.mixtiH`
* `Papers.arxiv_2101_02593.mixtiI`
* `Papers.arxiv_2101_02593.segsM`
* `Papers.arxiv_2101_02593.mixtiO`
* `Papers.arxiv_2101_02593.inscribedO`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Section 5):
  - Theorem 5.1 (``, Figure `fig:mixti-H`).
  - Theorem 5.2 (``, Figure `fig:mixti-I`).
  - Theorem 5.4 (``, Figures `fig:segs-M`, `fig:sideTriangles`).
  - Theorem 5.6 (``, Figure `fig:mixti-O`).
  - Theorem 5.7 (``, Figures `fig:inscribed-O`, `fig:sideTriangles`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

private lemma tan_quarter_arcAngle_pos {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) :
    0 < Real.tan (arcAngle C A B P / 4) := by
  obtain ⟨T, φ, x₀, y₀, hφ0, hφπ, _, hP_below, hTC, hTA, hTB, hTP⟩ := exists_std_position h
  have hr_pos : 0 < C.radius := h.radius_pos
  have hrinv_pos : 0 < C.radius⁻¹ := inv_pos.2 hr_pos
  set H := AffineMap.homothety C.center C.radius⁻¹
  have hH_center : H C.center = C.center := AffineMap.homothety_apply_same C.center C.radius⁻¹
  have hH_sph : (⟨H C.center, (1 : ℝ)⟩ : Sphere Plane) = ⟨C.center, 1⟩ :=
    Sphere.ext hH_center rfl
  have harc_rel : arcAngle C A B P = 2 * φ := by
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
    rw [← harcH, ← harcT]
    exact std_arcAngle hφ0 hφπ hP_below
  rw [harc_rel]
  have hdiv : 2 * φ / 4 = φ / 2 := by ring
  rw [hdiv, Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma inradius_mkTriangle_eq_of_eq {A B C₁ C₂ : Plane}
    (h₁ : ¬ Collinear ℝ ({A, B, C₁} : Set Plane))
    (h₂ : ¬ Collinear ℝ ({A, B, C₂} : Set Plane)) (hC : C₁ = C₂) :
    (mkTriangle h₁).inradius = (mkTriangle h₂).inradius := by
  subst hC; rfl

private lemma line_eq_of_sbtw_left {X Y Z : Plane} (h : Sbtw ℝ X Y Z) :
    line[ℝ, X, Z] = line[ℝ, X, Y] := by
  have hY : Y ∈ line[ℝ, X, Z] := h.wbtw.mem_affineSpan
  have hZ : Z ∈ line[ℝ, X, Y] := by
    obtain ⟨s, hs01, hs⟩ := h.wbtw
    have hs0 : s ≠ 0 := fun h0 ↦ h.left_ne (by rw [← hs, h0, AffineMap.lineMap_apply_zero])
    have hZ_eq : Z = AffineMap.lineMap X Y s⁻¹ := by
      rw [AffineMap.lineMap_apply, ← hs, AffineMap.lineMap_apply, vadd_vsub, smul_smul,
        inv_mul_cancel₀ hs0, one_smul, vsub_vadd]
    rw [hZ_eq]
    exact AffineMap.lineMap_mem s⁻¹ (left_mem_affineSpan_pair ℝ X Y)
      (right_mem_affineSpan_pair ℝ X Y)
  exact le_antisymm
    (affineSpan_le.2 (Set.insert_subset (left_mem_affineSpan_pair ℝ X Y)
      (Set.singleton_subset_iff.2 hZ)))
    (affineSpan_le.2 (Set.insert_subset (left_mem_affineSpan_pair ℝ X Z)
      (Set.singleton_subset_iff.2 hY)))

private lemma line_eq_of_sbtw_right {X Y Z : Plane} (h : Sbtw ℝ X Y Z) :
    line[ℝ, Y, Z] = line[ℝ, X, Y] := by
  have hcomm1 : line[ℝ, Y, Z] = line[ℝ, Z, Y] := congrArg (affineSpan ℝ) (Set.pair_comm Y Z)
  have hcomm2 : line[ℝ, X, Y] = line[ℝ, Z, X] :=
    (line_eq_of_sbtw_left h).symm.trans (congrArg (affineSpan ℝ) (Set.pair_comm X Z))
  rw [hcomm1, hcomm2]
  exact (line_eq_of_sbtw_left h.symm).symm

private lemma not_collinear_ray_pair_left {A B P D' E' : Plane}
    (hAPD' : Sbtw ℝ A P D') (hBPE' : Sbtw ℝ B P E')
    (hABP : ¬ Collinear ℝ ({A, B, P} : Set Plane)) :
    ¬ Collinear ℝ ({A, D', E'} : Set Plane) := by
  intro hcol
  apply hABP
  have hE' : E' ∈ line[ℝ, A, D'] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAPD'.left_ne_right
  rw [line_eq_of_sbtw_left hAPD'] at hE'
  have hB : B ∈ line[ℝ, P, E'] := by
    rw [line_eq_of_sbtw_right hBPE']
    exact left_mem_affineSpan_pair ℝ B P
  have hPE' : line[ℝ, P, E'] ≤ line[ℝ, A, P] :=
    affineSpan_le.2 (Set.pair_subset (right_mem_affineSpan_pair ℝ A P) hE')
  have hset2 : ({A, B, P} : Set Plane) = insert B {A, P} := Set.insert_comm A B {P}
  rw [hset2]
  exact (collinear_insert_iff_of_mem_affineSpan (hPE' hB)).2 (collinear_pair ℝ A P)

private lemma sixSectors_vertex_product_eq {C_circ : Sphere Plane} {A B C P : Plane}
    (hR : 0 < C_circ.radius) (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ)
    (hP_in : dist P C_circ.center < C_circ.radius)
    (hABP : ¬ Collinear ℝ ({A, B, P} : Set Plane))
    (hBCP : ¬ Collinear ℝ ({B, C, P} : Set Plane))
    (hCAP : ¬ Collinear ℝ ({C, A, P} : Set Plane))
    (hθ :
      let D' := C_circ.secondInter A (P -ᵥ A)
      let E' := C_circ.secondInter B (P -ᵥ B)
      let F' := C_circ.secondInter C (P -ᵥ C)
      Real.tan (arcAngle C_circ B D' P / 4) *
          Real.tan (arcAngle C_circ C E' P / 4) *
          Real.tan (arcAngle C_circ A F' P / 4) =
        Real.tan (arcAngle C_circ D' C P / 4) *
          Real.tan (arcAngle C_circ E' A P / 4) *
          Real.tan (arcAngle C_circ F' B P / 4)) :
    let D' := C_circ.secondInter A (P -ᵥ A)
    let E' := C_circ.secondInter B (P -ᵥ B)
    let F' := C_circ.secondInter C (P -ᵥ C)
    skewedSectorInradius C_circ B D' P * skewedSectorInradius C_circ C E' P *
        skewedSectorInradius C_circ A F' P =
      skewedSectorInradius C_circ D' C P * skewedSectorInradius C_circ E' A P *
        skewedSectorInradius C_circ F' B P := by
  intro D' E' F'
  obtain ⟨hAPD', hD'_mem⟩ := secondInter_sbtw_of_dist_lt hA hP_in
  obtain ⟨hBPE', hE'_mem⟩ := secondInter_sbtw_of_dist_lt hB hP_in
  obtain ⟨hCPF', hF'_mem⟩ := secondInter_sbtw_of_dist_lt hC hP_in
  have hAD'E' : ¬ Collinear ℝ ({A, D', E'} : Set Plane) :=
    not_collinear_ray_pair_left hAPD' hBPE' hABP
  have hCF'D' : ¬ Collinear ℝ ({C, F', D'} : Set Plane) :=
    not_collinear_ray_pair_left hCPF' hAPD' hCAP
  have hBE'F' : ¬ Collinear ℝ ({B, E', F'} : Set Plane) :=
    not_collinear_ray_pair_left hBPE' hCPF' hBCP
  have hw14 := wwFormula hR hA hD'_mem hE'_mem hB hAPD' hBPE'.symm hAD'E'
  have hw25 := wwFormula hR hC hF'_mem hD'_mem hA hCPF' hAPD'.symm hCF'D'
  have hw36 := wwFormula hR hB hE'_mem hF'_mem hC hBPE' hCPF'.symm hBE'F'
  have hAD'F' : ¬ Collinear ℝ ({A, D', F'} : Set Plane) :=
    not_collinear_ray_pair_left hAPD' hCPF' (by rwa [Set.insert_comm A C {P}])
  have hBE'D' : ¬ Collinear ℝ ({B, E', D'} : Set Plane) :=
    not_collinear_ray_pair_left hBPE' hAPD' (by rwa [Set.insert_comm B A {P}])
  have hCF'E' : ¬ Collinear ℝ ({C, F', E'} : Set Plane) :=
    not_collinear_ray_pair_left hCPF' hBPE' (by rwa [Set.insert_comm C B {P}])
  obtain ⟨hD'CP_col, hAF'P_col⟩ := chords_intersect_not_collinear hAPD' hCPF'.symm hAD'F'
  obtain ⟨hE'AP_col, hBD'P_col⟩ := chords_intersect_not_collinear hBPE' hAPD'.symm hBE'D'
  obtain ⟨hF'BP_col, hCE'P_col⟩ := chords_intersect_not_collinear hCPF' hBPE'.symm hCF'E'
  have hsec1 : IsSkewedSector C_circ B D' P := ⟨hR, hB, hD'_mem, hP_in.le, hBD'P_col⟩
  have hsec2 : IsSkewedSector C_circ D' C P := ⟨hR, hD'_mem, hC, hP_in.le, hD'CP_col⟩
  have hsec3 : IsSkewedSector C_circ C E' P := ⟨hR, hC, hE'_mem, hP_in.le, hCE'P_col⟩
  have hsec4 : IsSkewedSector C_circ E' A P := ⟨hR, hE'_mem, hA, hP_in.le, hE'AP_col⟩
  have hsec5 : IsSkewedSector C_circ A F' P := ⟨hR, hA, hF'_mem, hP_in.le, hAF'P_col⟩
  have hsec6 : IsSkewedSector C_circ F' B P := ⟨hR, hF'_mem, hB, hP_in.le, hF'BP_col⟩
  rw [skewedSectorInradius_symm hsec4, arcAngle_symm hsec4] at hw14
  rw [skewedSectorInradius_symm hsec2, arcAngle_symm hsec2] at hw25
  rw [skewedSectorInradius_symm hsec6, arcAngle_symm hsec6] at hw36
  have hw2_ne : skewedSectorInradius C_circ D' C P ≠ 0 := (skewedSectorInradius_pos hsec2).ne'
  have hw4_ne : skewedSectorInradius C_circ E' A P ≠ 0 := (skewedSectorInradius_pos hsec4).ne'
  have hw6_ne : skewedSectorInradius C_circ F' B P ≠ 0 := (skewedSectorInradius_pos hsec6).ne'
  have ht2_ne : Real.tan (arcAngle C_circ D' C P / 4) ≠ 0 := (tan_quarter_arcAngle_pos hsec2).ne'
  have ht4_ne : Real.tan (arcAngle C_circ E' A P / 4) ≠ 0 := (tan_quarter_arcAngle_pos hsec4).ne'
  have ht6_ne : Real.tan (arcAngle C_circ F' B P / 4) ≠ 0 := (tan_quarter_arcAngle_pos hsec6).ne'
  rw [div_eq_div_iff hw4_ne ht4_ne] at hw14
  rw [div_eq_div_iff hw2_ne ht2_ne] at hw25
  rw [div_eq_div_iff hw6_ne ht6_ne] at hw36
  have h25' : skewedSectorInradius C_circ A F' P * Real.tan (arcAngle C_circ D' C P / 4) =
      skewedSectorInradius C_circ D' C P * Real.tan (arcAngle C_circ A F' P / 4) := by
    rw [mul_comm (Real.tan _)] at hw25
    exact hw25
  have hθ' :
      Real.tan (arcAngle C_circ B D' P / 4) * Real.tan (arcAngle C_circ C E' P / 4) *
          Real.tan (arcAngle C_circ A F' P / 4) =
        Real.tan (arcAngle C_circ D' C P / 4) * Real.tan (arcAngle C_circ E' A P / 4) *
          Real.tan (arcAngle C_circ F' B P / 4) := hθ
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ht4_ne ht6_ne) ht2_ne)
  calc
    skewedSectorInradius C_circ B D' P * skewedSectorInradius C_circ C E' P *
        skewedSectorInradius C_circ A F' P *
        (Real.tan (arcAngle C_circ E' A P / 4) *
          Real.tan (arcAngle C_circ F' B P / 4) *
          Real.tan (arcAngle C_circ D' C P / 4))
        = (skewedSectorInradius C_circ B D' P * Real.tan (arcAngle C_circ E' A P / 4)) *
            (skewedSectorInradius C_circ C E' P * Real.tan (arcAngle C_circ F' B P / 4)) *
            (skewedSectorInradius C_circ A F' P * Real.tan (arcAngle C_circ D' C P / 4)) := by
          ring
    _ = (Real.tan (arcAngle C_circ B D' P / 4) * skewedSectorInradius C_circ E' A P) *
          (Real.tan (arcAngle C_circ C E' P / 4) * skewedSectorInradius C_circ F' B P) *
          (skewedSectorInradius C_circ D' C P * Real.tan (arcAngle C_circ A F' P / 4)) := by
        rw [hw14, hw36, h25']
    _ = skewedSectorInradius C_circ D' C P * skewedSectorInradius C_circ E' A P *
          skewedSectorInradius C_circ F' B P *
          (Real.tan (arcAngle C_circ B D' P / 4) *
            Real.tan (arcAngle C_circ C E' P / 4) *
            Real.tan (arcAngle C_circ A F' P / 4)) := by ring
    _ = skewedSectorInradius C_circ D' C P * skewedSectorInradius C_circ E' A P *
          skewedSectorInradius C_circ F' B P *
          (Real.tan (arcAngle C_circ E' A P / 4) *
            Real.tan (arcAngle C_circ F' B P / 4) *
            Real.tan (arcAngle C_circ D' C P / 4)) := by
        rw [hθ']; ring

private lemma arcAngle_ray_pair {C_circ : Sphere Plane} {A B C P : Plane}
    (hR : 0 < C_circ.radius) (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ)
    (hP_in : dist P C_circ.center < C_circ.radius)
    (hABP : ¬ Collinear ℝ ({A, B, P} : Set Plane))
    (hCAP : ¬ Collinear ℝ ({C, A, P} : Set Plane)) :
    let D' := C_circ.secondInter A (P -ᵥ A)
    arcAngle C_circ B D' P = 2 * ∠ B A P ∧
    arcAngle C_circ D' C P = 2 * ∠ C A P := by
  intro D'
  obtain ⟨hAPD', hD'_mem⟩ := secondInter_sbtw_of_dist_lt hA hP_in
  have hBD'P : ¬ Collinear ℝ ({B, D', P} : Set Plane) := by
    intro hcol
    apply hABP
    have hB_line : B ∈ line[ℝ, P, D'] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAPD'.right_ne.symm
    rw [line_eq_of_sbtw_right hAPD'] at hB_line
    have hset2 : ({A, B, P} : Set Plane) = insert B {A, P} := Set.insert_comm A B {P}
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hB_line]
    exact collinear_pair ℝ A P
  have hCD'P : ¬ Collinear ℝ ({C, D', P} : Set Plane) := by
    intro hcol
    apply hCAP
    have hC_line : C ∈ line[ℝ, P, D'] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAPD'.right_ne.symm
    rw [line_eq_of_sbtw_right hAPD'] at hC_line
    have hset2 : ({C, A, P} : Set Plane) = insert C {A, P} := rfl
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hC_line]
    exact collinear_pair ℝ A P
  have hsec1 : IsSkewedSector C_circ B D' P := ⟨hR, hB, hD'_mem, hP_in.le, hBD'P⟩
  have hsec2 : IsSkewedSector C_circ C D' P := ⟨hR, hC, hD'_mem, hP_in.le, hCD'P⟩
  obtain ⟨s, hs01, hs⟩ := hAPD'.wbtw
  have hs_pos : 0 < s := lt_of_le_of_ne hs01.1 fun h0 ↦
    hAPD'.left_ne (by rw [← hs, ← h0, AffineMap.lineMap_apply_zero])
  have hPA : P -ᵥ A = s • (D' -ᵥ A) := by rw [← hs, AffineMap.lineMap_apply, vadd_vsub]
  have hang1 : ∠ B A D' = ∠ B A P := by
    unfold EuclideanGeometry.angle
    rw [hPA, InnerProductGeometry.angle_smul_right_of_pos _ _ hs_pos]
  have hang2 : ∠ C A D' = ∠ C A P := by
    unfold EuclideanGeometry.angle
    rw [hPA, InnerProductGeometry.angle_smul_right_of_pos _ _ hs_pos]
  refine ⟨?_, ?_⟩
  · rw [arcAngle_eq_two_mul_inscribed_angle hsec1 hA hAPD'.symm, hang1]
  · rw [arcAngle_symm hsec2, arcAngle_eq_two_mul_inscribed_angle hsec2 hA hAPD'.symm, hang2]

private lemma distinct_of_not_collinear {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  refine ⟨fun hab ↦ hABC ?_, fun hbc ↦ hABC ?_, fun hca ↦ hABC ?_⟩
  · have hset : ({A, B, C} : Set Plane) = {B, C} := by ext x; simp [hab]
    rw [hset]; exact collinear_pair ℝ B C
  · have hset : ({A, B, C} : Set Plane) = {A, C} := by ext x; simp [hbc]
    rw [hset]; exact collinear_pair ℝ A C
  · have hset : ({A, B, C} : Set Plane) = {B, C} := by ext x; simp [hca]
    rw [hset]; exact collinear_pair ℝ B C

private lemma mixtiH_aux {A B C H : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled)
    (hH_def : H = (mkTriangle hABC).orthocenter) :
    let t := mkTriangle hABC
    let C_circ := t.circumsphere
    let D' := C_circ.secondInter A (H -ᵥ A)
    let E' := C_circ.secondInter B (H -ᵥ B)
    let F' := C_circ.secondInter C (H -ᵥ C)
    skewedSectorInradius C_circ B D' H * skewedSectorInradius C_circ C E' H *
        skewedSectorInradius C_circ A F' H =
      skewedSectorInradius C_circ D' C H * skewedSectorInradius C_circ E' A H *
        skewedSectorInradius C_circ F' B H := by
  intro t C_circ D' E' F'
  have hABC_bca := not_collinear_perm_bca hABC
  have hABC_cab := not_collinear_perm_cab hABC
  have ha_bca := acuteAngled_perm_bca hacute
  have ha_cab := acuteAngled_perm_cab hacute
  have hH_bca : (mkTriangle hABC_bca).orthocenter = H :=
    (orthocenter_perm_bca hABC).trans hH_def.symm
  have hH_cab : (mkTriangle hABC_cab).orthocenter = H :=
    (orthocenter_perm_cab hABC).trans hH_def.symm
  have hD := altitudeFoot_spec hacute
  have hE0 := altitudeFoot_spec ha_bca
  have hF0 := altitudeFoot_spec ha_cab
  have hD2 : Sbtw ℝ (altitudeFoot A B C) H A := hH_def ▸ hD.2.2.1
  have hD_mid : altitudeFoot A B C =
      midpoint ℝ H (C_circ.secondInter A (altitudeFoot A B C -ᵥ A)) := hH_def ▸ hD.2.2.2.1
  have hD_nc : ¬ Collinear ℝ ({B, altitudeFoot A B C, H} : Set Plane) := hH_def ▸ hD.2.2.2.2.1
  have hE1 : Sbtw ℝ C (altitudeFoot B C A) A := hE0.1
  have hE2' : Sbtw ℝ (altitudeFoot B C A) H B := hH_bca ▸ hE0.2.2.1
  have hE_nc : ¬ Collinear ℝ ({C, altitudeFoot B C A, H} : Set Plane) := hH_bca ▸ hE0.2.2.2.2.1
  have hF1 : Sbtw ℝ A (altitudeFoot C A B) B := hF0.1
  have hF2 : Sbtw ℝ (altitudeFoot C A B) H C := hH_cab ▸ hF0.2.2.1
  have hF_nc : ¬ Collinear ℝ ({B, altitudeFoot C A B, H} : Set Plane) := hH_cab ▸ hF0.2.2.2.2.2
  have hD_in := dist_lt_of_sbtw_sphere (t.mem_circumsphere 1) (t.mem_circumsphere 2) hD.1
  set D'' := C_circ.secondInter A (altitudeFoot A B C -ᵥ A)
  have hD'_mem : D'' ∈ C_circ :=
    (secondInter_sbtw_of_dist_lt (t.mem_circumsphere 0) hD_in).2
  have hH_in : dist H C_circ.center < C_circ.radius := by
    have hD'HA : Sbtw ℝ D'' H A := by
      obtain ⟨s, hs01, hs⟩ := hD2.wbtw
      have hs0 : 0 < s := lt_of_le_of_ne hs01.1 fun h0 ↦
        hD2.left_ne (by rw [← hs, ← h0, AffineMap.lineMap_apply_zero])
      have hs1 : s < 1 := lt_of_le_of_ne hs01.2 fun h1 ↦
        hD2.right_ne (by rw [← hs, h1, AffineMap.lineMap_apply_one])
      have hden_pos : 0 < 1 + s := by linarith
      rw [sbtw_iff_mem_image_Ioo_and_ne]
      refine ⟨⟨2 * s / (1 + s), ⟨div_pos (by linarith) hden_pos, ?_⟩, ?_⟩,
        fun h0 ↦ (secondInter_sbtw_of_dist_lt (t.mem_circumsphere 0) hD_in).1.left_ne_right
          h0.symm⟩
      · rw [div_lt_one hden_pos]; linarith
      · have hs' : s • (A - altitudeFoot A B C) + altitudeFoot A B C = H := by
          simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] using hs
        have hH_eq : H = (1 - s) • altitudeFoot A B C + s • A := by
          rw [← hs']; module
        have hD_eq : (2 : ℝ) • altitudeFoot A B C = H + D'' := by
          conv_lhs => rw [hD_mid, midpoint_eq_smul_add, invOf_eq_inv]
          rw [smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
        have hlin : (1 + s) • H = (1 - s) • D'' + (2 * s) • A := by
          calc
            (1 + s) • H = (2 : ℝ) • H - (1 - s) • H := by module
            _ = (2 : ℝ) • ((1 - s) • altitudeFoot A B C + s • A) - (1 - s) • H := by rw [← hH_eq]
            _ = (1 - s) • ((2 : ℝ) • altitudeFoot A B C) + (2 * s) • A - (1 - s) • H := by module
            _ = (1 - s) • (H + D'') + (2 * s) • A - (1 - s) • H := by rw [hD_eq]
            _ = (1 - s) • D'' + (2 * s) • A := by module
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        apply smul_right_injective Plane hden_pos.ne'
        dsimp only
        calc
          (1 + s) • ((2 * s / (1 + s)) • (A - D'') + D'')
              = ((1 + s) * (2 * s / (1 + s))) • (A - D'') + (1 + s) • D'' := by
                rw [smul_add, smul_smul]
          _ = (2 * s) • (A - D'') + (1 + s) • D'' := by
                rw [mul_div_cancel₀ _ hden_pos.ne']
          _ = (1 - s) • D'' + (2 * s) • A := by module
          _ = (1 + s) • H := hlin.symm
    exact dist_lt_of_sbtw_sphere hD'_mem (t.mem_circumsphere 0) hD'HA
  have hnot_col_left : ∀ {X Y F : Plane}, Sbtw ℝ X F Y →
      ¬ Collinear ℝ ({X, F, H} : Set Plane) → ¬ Collinear ℝ ({X, Y, H} : Set Plane) := by
    intro X Y F hXY hXF hcol
    apply hXF
    have h_le : line[ℝ, X, Y] ≤ affineSpan ℝ ({X, Y, H} : Set Plane) :=
      affineSpan_le.2 (Set.pair_subset
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)))
    exact ((collinear_insert_iff_of_mem_affineSpan (h_le hXY.wbtw.mem_affineSpan)).2 hcol).subset
      (by rintro p (rfl | rfl | rfl) <;> simp)
  have hnot_col_right : ∀ {X Y F : Plane}, Sbtw ℝ X F Y →
      ¬ Collinear ℝ ({Y, F, H} : Set Plane) → ¬ Collinear ℝ ({X, Y, H} : Set Plane) := by
    intro X Y F hXY hYF hcol
    apply hYF
    have h_le : line[ℝ, X, Y] ≤ affineSpan ℝ ({X, Y, H} : Set Plane) :=
      affineSpan_le.2 (Set.pair_subset
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)))
    exact ((collinear_insert_iff_of_mem_affineSpan (h_le hXY.wbtw.mem_affineSpan)).2 hcol).subset
      (by rintro p (rfl | rfl | rfl) <;> simp)
  have hABH : ¬ Collinear ℝ ({A, B, H} : Set Plane) := hnot_col_right hF1 hF_nc
  have hBCH : ¬ Collinear ℝ ({B, C, H} : Set Plane) := hnot_col_left hD.1 hD_nc
  have hCAH : ¬ Collinear ℝ ({C, A, H} : Set Plane) := hnot_col_left hE1 hE_nc
  apply sixSectors_vertex_product_eq t.circumradius_pos (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) (t.mem_circumsphere 2) hH_in hABH hBCH hCAH
  have harc_A : arcAngle C_circ B D' H = 2 * ∠ B A H ∧ arcAngle C_circ D' C H = 2 * ∠ C A H :=
    arcAngle_ray_pair t.circumradius_pos (t.mem_circumsphere 0)
      (t.mem_circumsphere 1) (t.mem_circumsphere 2) hH_in hABH hCAH
  have harc_B : arcAngle C_circ C E' H = 2 * ∠ C B H ∧ arcAngle C_circ E' A H = 2 * ∠ A B H :=
    arcAngle_ray_pair t.circumradius_pos (t.mem_circumsphere 1)
      (t.mem_circumsphere 2) (t.mem_circumsphere 0) hH_in hBCH hABH
  have harc_C : arcAngle C_circ A F' H = 2 * ∠ A C H ∧ arcAngle C_circ F' B H = 2 * ∠ B C H :=
    arcAngle_ray_pair t.circumradius_pos (t.mem_circumsphere 2)
      (t.mem_circumsphere 0) (t.mem_circumsphere 1) hH_in hCAH hBCH
  have hang_F0 := altitude_angle_eq_pi_div_two_sub hacute
  have hang_D0 := altitude_angle_eq_pi_div_two_sub ha_bca
  have hang_E0 := altitude_angle_eq_pi_div_two_sub ha_cab
  have hang_F1 : ∠ (altitudeFoot C A B) B H = π / 2 - ∠ B A C := hH_def ▸ hang_F0.1
  have hang_F2 : ∠ (altitudeFoot C A B) C A = π / 2 - ∠ B A C := hang_F0.2
  have hang_D1 : ∠ (altitudeFoot A B C) C H = π / 2 - ∠ C B A := hH_bca ▸ hang_D0.1
  have hang_D2 : ∠ (altitudeFoot A B C) A B = π / 2 - ∠ C B A := hang_D0.2
  have hang_E1 : ∠ (altitudeFoot B C A) A H = π / 2 - ∠ A C B := hH_cab ▸ hang_E0.1
  have hang_E2 : ∠ (altitudeFoot B C A) B C = π / 2 - ∠ A C B := hang_E0.2
  have hsbtw_ang : ∀ {X Y Z : Plane} (W : Plane), Sbtw ℝ X Y Z → ∠ W X Y = ∠ W X Z := by
    intro X Y Z W h
    obtain ⟨s, hs01, hs⟩ := h.wbtw
    have hs_pos : 0 < s := lt_of_le_of_ne hs01.1 fun h0 ↦
      h.left_ne (by rw [← hs, ← h0, AffineMap.lineMap_apply_zero])
    have hYX : Y -ᵥ X = s • (Z -ᵥ X) := by rw [← hs, AffineMap.lineMap_apply, vadd_vsub]
    unfold EuclideanGeometry.angle
    rw [hYX, InnerProductGeometry.angle_smul_right_of_pos _ _ hs_pos]
  have h16 : arcAngle C_circ B D' H = arcAngle C_circ F' B H := by
    rw [harc_A.1, harc_C.2]
    have h1 : ∠ B A H = ∠ B A (altitudeFoot A B C) := hsbtw_ang B hD2.symm
    have h2 : ∠ B A (altitudeFoot A B C) = π / 2 - ∠ A B C := by
      rw [angle_comm B A (altitudeFoot A B C), angle_comm A B C]
      exact hang_D2
    have h3 : ∠ B C H = ∠ (altitudeFoot A B C) C H := by
      rw [angle_comm B C H, angle_comm (altitudeFoot A B C) C H]
      exact (hsbtw_ang H hD.1.symm).symm
    have h4 : ∠ (altitudeFoot A B C) C H = π / 2 - ∠ A B C := by
      rw [angle_comm A B C]
      exact hang_D1
    linarith
  have h23 : arcAngle C_circ D' C H = arcAngle C_circ C E' H := by
    rw [harc_A.2, harc_B.1]
    have h1 : ∠ C A H = ∠ (altitudeFoot B C A) A H := by
      rw [angle_comm C A H, angle_comm (altitudeFoot B C A) A H]
      exact (hsbtw_ang H hE1.symm).symm
    have h2 : ∠ C B H = ∠ C B (altitudeFoot B C A) := hsbtw_ang C hE2'.symm
    have h3 : ∠ C B (altitudeFoot B C A) = π / 2 - ∠ A C B := by
      rw [angle_comm C B (altitudeFoot B C A)]
      exact hang_E2
    linarith [hang_E1]
  have h45 : arcAngle C_circ E' A H = arcAngle C_circ A F' H := by
    rw [harc_B.2, harc_C.1]
    have h1 : ∠ A B H = ∠ (altitudeFoot C A B) B H := by
      rw [angle_comm A B H, angle_comm (altitudeFoot C A B) B H]
      exact (hsbtw_ang H hF1.symm).symm
    have h2 : ∠ A C H = ∠ A C (altitudeFoot C A B) := hsbtw_ang A hF2.symm
    have h3 : ∠ A C (altitudeFoot C A B) = π / 2 - ∠ B A C := by
      rw [angle_comm A C (altitudeFoot C A B)]
      exact hang_F2
    linarith [hang_F1]
  have hgoal :
      Real.tan (arcAngle C_circ B D' H / 4) *
          Real.tan (arcAngle C_circ C E' H / 4) *
          Real.tan (arcAngle C_circ A F' H / 4) =
        Real.tan (arcAngle C_circ D' C H / 4) *
          Real.tan (arcAngle C_circ E' A H / 4) *
          Real.tan (arcAngle C_circ F' B H / 4) := by
    rw [h16, h23, h45]
    ring
  exact hgoal

/-- **Theorem 5.1** (`arXiv:2101.02593v1`, Section 5, `thm:mixti-H`, Figure `fig:mixti-H`):
let `H` be the orthocenter of acute `△ABC`. Extending the altitudes through `H` to meet the
circumcircle at `D', E', F'` divides the interior of the circumcircle into six skewed sectors
`BD'H, D'CH, CE'H, E'AH, AF'H, F'BH` with vertex at `H`. Let `w₁, …, w₆` be their inradii.
Then `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`. -/
theorem mixtiH {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let H := t.orthocenter
    let C_circ := t.circumsphere
    let D' := C_circ.secondInter A (H -ᵥ A)
    let E' := C_circ.secondInter B (H -ᵥ B)
    let F' := C_circ.secondInter C (H -ᵥ C)
    skewedSectorInradius C_circ B D' H * skewedSectorInradius C_circ C E' H *
        skewedSectorInradius C_circ A F' H =
      skewedSectorInradius C_circ D' C H * skewedSectorInradius C_circ E' A H *
        skewedSectorInradius C_circ F' B H :=
  mixtiH_aux hABC hacute rfl

private lemma mixtiI_aux {A B C I : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hI_def : I = (mkTriangle hABC).incenter) :
    let t := mkTriangle hABC
    let C_circ := t.circumsphere
    let D' := C_circ.secondInter A (I -ᵥ A)
    let E' := C_circ.secondInter B (I -ᵥ B)
    let F' := C_circ.secondInter C (I -ᵥ C)
    skewedSectorInradius C_circ B D' I * skewedSectorInradius C_circ C E' I *
        skewedSectorInradius C_circ A F' I =
      skewedSectorInradius C_circ D' C I * skewedSectorInradius C_circ E' A I *
        skewedSectorInradius C_circ F' B I := by
  intro t C_circ D' E' F'
  have hI_int : I ∈ t.interior := hI_def ▸ Affine.Simplex.incenter_mem_interior t
  obtain ⟨w, hw_sum, hw_mem, hI_eq⟩ := hI_int
  have hw0 : 0 < w 0 := (hw_mem 0).1
  have hw1 : 0 < w 1 := (hw_mem 1).1
  have hw2 : 0 < w 2 := (hw_mem 2).1
  have hw_sum3 : w 0 + w 1 + w 2 = 1 := by
    have h3 : ∑ i : Fin 3, w i = 1 := hw_sum
    rw [Fin.sum_univ_three] at h3
    exact h3
  have hI_comb : I - C_circ.center =
      w 0 • (A - C_circ.center) + w 1 • (B - C_circ.center) + w 2 • (C - C_circ.center) := by
    have hcomb : I = w 0 • A + w 1 • B + w 2 • C := by
      rw [← hI_eq, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
        Finset.univ w t.points hw_sum (0 : Plane)]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
      rw [Fin.sum_univ_three]
      rfl
    rw [hcomb]
    calc
      w 0 • A + w 1 • B + w 2 • C - C_circ.center
          = w 0 • A + w 1 • B + w 2 • C - (w 0 + w 1 + w 2) • C_circ.center := by
            rw [hw_sum3, one_smul]
      _ = w 0 • (A - C_circ.center) + w 1 • (B - C_circ.center) +
            w 2 • (C - C_circ.center) := by module
  obtain ⟨hAB_ne, hBC_ne, hCA_ne⟩ := distinct_of_not_collinear hABC
  have hI_in : dist I C_circ.center < C_circ.radius := by
    set u := A - C_circ.center
    set v := B - C_circ.center
    set z := C - C_circ.center
    have hu : ‖u‖ ^ 2 = C_circ.radius ^ 2 := by
      have hm := mem_sphere.1 (t.mem_circumsphere 0)
      dsimp only [t] at hm; simp only [mkTriangle_points_zero] at hm
      rw [← dist_eq_norm, hm]
    have hv : ‖v‖ ^ 2 = C_circ.radius ^ 2 := by
      have hm := mem_sphere.1 (t.mem_circumsphere 1)
      dsimp only [t] at hm; simp only [mkTriangle_points_one] at hm
      rw [← dist_eq_norm, hm]
    have hz : ‖z‖ ^ 2 = C_circ.radius ^ 2 := by
      have hm := mem_sphere.1 (t.mem_circumsphere 2)
      dsimp only [t] at hm; simp only [mkTriangle_points_two] at hm
      rw [← dist_eq_norm, hm]
    have huv_pos : 0 < ‖u - v‖ ^ 2 := by
      have huv_ne : u - v ≠ 0 := by
        intro h0
        apply hAB_ne
        have hAB0 : A - B = 0 := by
          calc
            A - B = u - v := by simp [u, v]
            _ = 0 := h0
        exact sub_eq_zero.1 hAB0
      positivity [norm_pos_iff.2 huv_ne]
    have hnorm_id : ‖w 0 • u + w 1 • v + w 2 • z‖ ^ 2 =
        C_circ.radius ^ 2 -
          (w 0 * w 1 * ‖u - v‖ ^ 2 + w 1 * w 2 * ‖v - z‖ ^ 2 + w 2 * w 0 * ‖z - u‖ ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (u - v),
        ← real_inner_self_eq_norm_sq (v - z), ← real_inner_self_eq_norm_sq (z - u)]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hw0.le,
        Real.norm_of_nonneg hw1.le, Real.norm_of_nonneg hw2.le, mul_pow, mul_pow, mul_pow,
        hu, hv, hz, real_inner_comm v u, real_inner_comm z v, real_inner_comm z u]
      have hw2_eq : w 2 = 1 - w 0 - w 1 := by linarith
      rw [hw2_eq]
      ring
    have hsq_lt : dist I C_circ.center ^ 2 < C_circ.radius ^ 2 := by
      rw [dist_eq_norm, hI_comb]
      change ‖w 0 • u + w 1 • v + w 2 • z‖ ^ 2 < C_circ.radius ^ 2
      rw [hnorm_id]
      have h1 : 0 < w 0 * w 1 * ‖u - v‖ ^ 2 := by positivity
      have h2 : 0 ≤ w 1 * w 2 * ‖v - z‖ ^ 2 := by positivity
      have h3 : 0 ≤ w 2 * w 0 * ‖z - u‖ ^ 2 := by positivity
      linarith
    have hR_pos : 0 < C_circ.radius := t.circumradius_pos
    nlinarith [dist_nonneg (x := I) (y := C_circ.center)]
  have hABI : ¬ Collinear ℝ ({A, B, I} : Set Plane) := by
    have hnot : ¬ I ∈ line[ℝ, t.points 0, t.points 1] :=
      hI_def ▸ Affine.Simplex.incenter_notMem_affineSpan_pair t (0 : Fin 3) (1 : Fin 3)
    have hnot' : ¬ I ∈ line[ℝ, A, B] := hnot
    exact fun hcol ↦ hnot' (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB_ne)
  have hBCI : ¬ Collinear ℝ ({B, C, I} : Set Plane) := by
    have hnot : ¬ I ∈ line[ℝ, t.points 1, t.points 2] :=
      hI_def ▸ Affine.Simplex.incenter_notMem_affineSpan_pair t (1 : Fin 3) (2 : Fin 3)
    have hnot' : ¬ I ∈ line[ℝ, B, C] := hnot
    exact fun hcol ↦ hnot' (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBC_ne)
  have hCAI : ¬ Collinear ℝ ({C, A, I} : Set Plane) := by
    have hnot : ¬ I ∈ line[ℝ, t.points 2, t.points 0] :=
      hI_def ▸ Affine.Simplex.incenter_notMem_affineSpan_pair t (2 : Fin 3) (0 : Fin 3)
    have hnot' : ¬ I ∈ line[ℝ, C, A] := hnot
    exact fun hcol ↦ hnot' (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCA_ne)
  apply sixSectors_vertex_product_eq t.circumradius_pos (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) (t.mem_circumsphere 2) hI_in hABI hBCI hCAI
  have harc_A : arcAngle C_circ B D' I = 2 * ∠ B A I ∧ arcAngle C_circ D' C I = 2 * ∠ C A I :=
    arcAngle_ray_pair t.circumradius_pos (t.mem_circumsphere 0)
      (t.mem_circumsphere 1) (t.mem_circumsphere 2) hI_in hABI hCAI
  have harc_B : arcAngle C_circ C E' I = 2 * ∠ C B I ∧ arcAngle C_circ E' A I = 2 * ∠ A B I :=
    arcAngle_ray_pair t.circumradius_pos (t.mem_circumsphere 1)
      (t.mem_circumsphere 2) (t.mem_circumsphere 0) hI_in hBCI hABI
  have harc_C : arcAngle C_circ A F' I = 2 * ∠ A C I ∧ arcAngle C_circ F' B I = 2 * ∠ B C I :=
    arcAngle_ray_pair t.circumradius_pos (t.mem_circumsphere 2)
      (t.mem_circumsphere 0) (t.mem_circumsphere 1) hI_in hCAI hBCI
  have h12 : arcAngle C_circ B D' I = arcAngle C_circ D' C I := by
    rw [harc_A.1, harc_A.2]
    have hbis : ∠ (t.points 1) (t.points 0) I = ∠ I (t.points 0) (t.points 2) :=
      hI_def ▸ Affine.Triangle.angle_incenter t
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    have hbis' : ∠ B A I = ∠ I A C := hbis
    rw [hbis', angle_comm I A C]
  have h34 : arcAngle C_circ C E' I = arcAngle C_circ E' A I := by
    rw [harc_B.1, harc_B.2]
    have hbis : ∠ (t.points 2) (t.points 1) I = ∠ I (t.points 1) (t.points 0) :=
      hI_def ▸ Affine.Triangle.angle_incenter t
        (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
    have hbis' : ∠ C B I = ∠ I B A := hbis
    rw [hbis', angle_comm I B A]
  have h56 : arcAngle C_circ A F' I = arcAngle C_circ F' B I := by
    rw [harc_C.1, harc_C.2]
    have hbis : ∠ (t.points 0) (t.points 2) I = ∠ I (t.points 2) (t.points 1) :=
      hI_def ▸ Affine.Triangle.angle_incenter t
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
    have hbis' : ∠ A C I = ∠ I C B := hbis
    rw [hbis', angle_comm I C B]
  have hgoal :
      Real.tan (arcAngle C_circ B D' I / 4) *
          Real.tan (arcAngle C_circ C E' I / 4) *
          Real.tan (arcAngle C_circ A F' I / 4) =
        Real.tan (arcAngle C_circ D' C I / 4) *
          Real.tan (arcAngle C_circ E' A I / 4) *
          Real.tan (arcAngle C_circ F' B I / 4) := by
    rw [h12, h34, h56]
  exact hgoal

/-- **Theorem 5.2** (`arXiv:2101.02593v1`, Section 5, `thm:mixti-I`, Figure `fig:mixti-I`):
let `I` be the incenter of `△ABC`. Extending the cevians through `I` to meet the circumcircle at
`D', E', F'` divides the interior of the circumcircle into six skewed sectors
`BD'I, D'CI, CE'I, E'AI, AF'I, F'BI` with vertex at `I`. Let `w₁, …, w₆` be their inradii.
Then `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`. -/
theorem mixtiI {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    let t := mkTriangle hABC
    let I := t.incenter
    let C_circ := t.circumsphere
    let D' := C_circ.secondInter A (I -ᵥ A)
    let E' := C_circ.secondInter B (I -ᵥ B)
    let F' := C_circ.secondInter C (I -ᵥ C)
    skewedSectorInradius C_circ B D' I * skewedSectorInradius C_circ C E' I *
        skewedSectorInradius C_circ A F' I =
      skewedSectorInradius C_circ D' C I * skewedSectorInradius C_circ E' A I *
        skewedSectorInradius C_circ F' B I :=
  mixtiI_aux hABC rfl

private lemma segsM_linarith {w₁ w₂ w₃ w₄ w₅ w₆ r₁ r₂ r₃ r₄ r₅ r₆ : ℝ}
    (hA : 1 / r₁ + 1 / w₂ = 1 / r₂ + 1 / w₁)
    (hB : 1 / r₃ + 1 / w₄ = 1 / r₄ + 1 / w₃)
    (hC : 1 / r₅ + 1 / w₆ = 1 / r₆ + 1 / w₅)
    (hr : 1 / r₁ + 1 / r₃ + 1 / r₅ = 1 / r₂ + 1 / r₄ + 1 / r₆) :
    1 / w₁ + 1 / w₃ + 1 / w₅ = 1 / w₂ + 1 / w₄ + 1 / w₆ := by
  linarith

/-- **Theorem 5.4** (`arXiv:2101.02593v1`, Section 5, `thm:segs-M`, Figures `fig:segs-M`,
`fig:sideTriangles`): let `M` be the centroid of `△ABC`, and let `D, E, F` be the midpoints of
`BC, CA, AB`. Extending the medians `AD, BE, CF` to meet the circumcircle at `D', E', F'` forms
six skewed sectors `BD'D, CD'D, CE'E, AE'E, AF'F, BF'F` whose inradii `w₁, …, w₆` satisfy
`1 / w₁ + 1 / w₃ + 1 / w₅ = 1 / w₂ + 1 / w₄ + 1 / w₆`. -/
theorem segsM {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    let t := mkTriangle hABC
    let C_circ := t.circumsphere
    let D := midpoint ℝ B C
    let E := midpoint ℝ C A
    let F := midpoint ℝ A B
    let D' := C_circ.secondInter A (D -ᵥ A)
    let E' := C_circ.secondInter B (E -ᵥ B)
    let F' := C_circ.secondInter C (F -ᵥ C)
    1 / skewedSectorInradius C_circ B D' D +
        1 / skewedSectorInradius C_circ C E' E +
        1 / skewedSectorInradius C_circ A F' F =
      1 / skewedSectorInradius C_circ C D' D +
        1 / skewedSectorInradius C_circ A E' E +
        1 / skewedSectorInradius C_circ B F' F := by
  intro t C_circ D E F D' E' F'
  obtain ⟨hAB_ne, hBC_ne, hCA_ne⟩ := distinct_of_not_collinear hABC
  have hBDC : Sbtw ℝ B D C := sbtw_midpoint_of_ne ℝ hBC_ne
  have hCEA : Sbtw ℝ C E A := sbtw_midpoint_of_ne ℝ hCA_ne
  have hAFB : Sbtw ℝ A F B := sbtw_midpoint_of_ne ℝ hAB_ne
  have h4_A := fourCirclesOfCevian t.circumradius_pos (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) (t.mem_circumsphere 2) hABC hBDC
  have h4_B := fourCirclesOfCevian t.circumradius_pos (t.mem_circumsphere 1)
    (t.mem_circumsphere 2) (t.mem_circumsphere 0) (not_collinear_perm_bca hABC) hCEA
  have h4_C := fourCirclesOfCevian t.circumradius_pos (t.mem_circumsphere 2)
    (t.mem_circumsphere 0) (t.mem_circumsphere 1) (not_collinear_perm_cab hABC) hAFB
  have hD := cevian_not_collinear (t.mem_circumsphere 0) (t.mem_circumsphere 1)
    (t.mem_circumsphere 2) hABC hBDC
  have hE := cevian_not_collinear (t.mem_circumsphere 1) (t.mem_circumsphere 2)
    (t.mem_circumsphere 0) (not_collinear_perm_bca hABC) hCEA
  have hF := cevian_not_collinear (t.mem_circumsphere 2) (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) (not_collinear_perm_cab hABC) hAFB
  dsimp only [t] at h4_A h4_B h4_C hD hE hF
  simp only [mkTriangle_points_zero, mkTriangle_points_one,
    mkTriangle_points_two] at h4_A h4_B h4_C hD hE hF
  set Δ := |(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)|
  have hΔ_ne : Δ ≠ 0 :=
    abs_ne_zero.2 (det_ne_zero_of_not_collinear (not_collinear_perm_bca hABC))
  have hinv_side : ∀ {X Y Z M : Plane} (hXYM : ¬ Collinear ℝ ({X, M, Y} : Set Plane)),
      M 0 = (Y 0 + Z 0) / 2 → M 1 = (Y 1 + Z 1) / 2 → dist M Y = dist Y Z / 2 →
      |(Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)| = Δ →
      1 / (mkTriangle hXYM).inradius =
        2 * (dist X M + dist Y Z / 2 + dist Y X) / Δ := by
    intro X Y Z M hXYM hM0 hM1 hdistM hdet_eq
    rw [mkTriangle_inradius_eq hXYM]
    have hdetM :
        |(X 0 - Y 0) * (M 1 - Y 1) - (X 1 - Y 1) * (M 0 - Y 0)| = Δ / 2 := by
      rw [hM0, hM1, ← hdet_eq]
      have hp : (X 0 - Y 0) * ((Y 1 + Z 1) / 2 - Y 1) -
          (X 1 - Y 1) * ((Y 0 + Z 0) / 2 - Y 0) =
          -((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) / 2 := by ring
      rw [hp, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hdetM, hdistM]
    change 1 / ((Δ / 2) / (dist Y Z / 2 + dist X Y + dist X M)) =
      2 * (dist X M + dist Y Z / 2 + dist Y X) / Δ
    rw [dist_comm X Y]
    have hperim_pos : 0 < dist X M + dist Y Z / 2 + dist Y X := by
      have : 0 < dist X M := dist_pos.2 (fun h0 ↦ hXYM (by
        have hset : ({X, M, Y} : Set Plane) = {M, Y} := by ext z; simp [h0]
        rw [hset]; exact collinear_pair ℝ M Y))
      linarith [dist_nonneg (x := Y) (y := Z), dist_nonneg (x := Y) (y := X)]
    field_simp [hΔ_ne, hperim_pos.ne']; ring
  have hmid0 : ∀ {Y Z : Plane}, (midpoint ℝ Y Z) 0 = (Y 0 + Z 0) / 2 := by
    intro Y Z; simp [midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmid1 : ∀ {Y Z : Plane}, (midpoint ℝ Y Z) 1 = (Y 1 + Z 1) / 2 := by
    intro Y Z; simp [midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmiddist : ∀ {Y Z : Plane}, dist (midpoint ℝ Y Z) Y = dist Y Z / 2 := by
    intro Y Z
    rw [dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hdet_ACB : |(C 0 - A 0) * (B 1 - A 1) - (C 1 - A 1) * (B 0 - A 0)| = Δ := by
    have hp : (C 0 - A 0) * (B 1 - A 1) - (C 1 - A 1) * (B 0 - A 0) =
        -((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
    rw [hp, abs_neg]
  have hdet_BCA : |(C 0 - B 0) * (A 1 - B 1) - (C 1 - B 1) * (A 0 - B 0)| = Δ := by
    have hp : (C 0 - B 0) * (A 1 - B 1) - (C 1 - B 1) * (A 0 - B 0) =
        (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by ring
    rw [hp]
  have hdet_BAC : |(A 0 - B 0) * (C 1 - B 1) - (A 1 - B 1) * (C 0 - B 0)| = Δ := by
    have hp : (A 0 - B 0) * (C 1 - B 1) - (A 1 - B 1) * (C 0 - B 0) =
        -((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
    rw [hp, abs_neg]
  have hdet_CAB : |(A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0)| = Δ := by
    have hp : (A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0) =
        (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by ring
    rw [hp]
  have hdet_CBA : |(B 0 - C 0) * (A 1 - C 1) - (B 1 - C 1) * (A 0 - C 0)| = Δ := by
    have hp : (B 0 - C 0) * (A 1 - C 1) - (B 1 - C 1) * (A 0 - C 0) =
        -((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
    rw [hp, abs_neg]
  have hr1 : 1 / (mkTriangle hD.1).inradius =
      2 * (dist A (midpoint ℝ B C) + dist B C / 2 + dist B A) / Δ :=
    hinv_side hD.1 hmid0 hmid1 hmiddist rfl
  have hr2 : 1 / (mkTriangle hD.2.1).inradius =
      2 * (dist A (midpoint ℝ B C) + dist C B / 2 + dist C A) / Δ :=
    hinv_side hD.2.1
      (by dsimp only [D]; rw [midpoint_comm B C]; exact hmid0)
      (by dsimp only [D]; rw [midpoint_comm B C]; exact hmid1)
      (by dsimp only [D]; rw [midpoint_comm B C]; exact hmiddist)
      hdet_ACB
  have hr3 : 1 / (mkTriangle hE.1).inradius =
      2 * (dist B (midpoint ℝ C A) + dist C A / 2 + dist C B) / Δ :=
    hinv_side hE.1 hmid0 hmid1 hmiddist hdet_BCA
  have hr4 : 1 / (mkTriangle hE.2.1).inradius =
      2 * (dist B (midpoint ℝ C A) + dist A C / 2 + dist A B) / Δ :=
    hinv_side hE.2.1
      (by dsimp only [E]; rw [midpoint_comm C A]; exact hmid0)
      (by dsimp only [E]; rw [midpoint_comm C A]; exact hmid1)
      (by dsimp only [E]; rw [midpoint_comm C A]; exact hmiddist)
      hdet_BAC
  have hr5 : 1 / (mkTriangle hF.1).inradius =
      2 * (dist C (midpoint ℝ A B) + dist A B / 2 + dist A C) / Δ :=
    hinv_side hF.1 hmid0 hmid1 hmiddist hdet_CAB
  have hr6 : 1 / (mkTriangle hF.2.1).inradius =
      2 * (dist C (midpoint ℝ A B) + dist B A / 2 + dist B C) / Δ :=
    hinv_side hF.2.1
      (by dsimp only [F]; rw [midpoint_comm A B]; exact hmid0)
      (by dsimp only [F]; rw [midpoint_comm A B]; exact hmid1)
      (by dsimp only [F]; rw [midpoint_comm A B]; exact hmiddist)
      hdet_CBA
  have hr_sum :
      1 / (mkTriangle hD.1).inradius + 1 / (mkTriangle hE.1).inradius +
          1 / (mkTriangle hF.1).inradius =
        1 / (mkTriangle hD.2.1).inradius + 1 / (mkTriangle hE.2.1).inradius +
          1 / (mkTriangle hF.2.1).inradius := by
    rw [hr1, hr2, hr3, hr4, hr5, hr6, dist_comm B A, dist_comm C B, dist_comm A C]
    ring
  exact @segsM_linarith
    (skewedSectorInradius C_circ B D' D)
    (skewedSectorInradius C_circ C D' D)
    (skewedSectorInradius C_circ C E' E)
    (skewedSectorInradius C_circ A E' E)
    (skewedSectorInradius C_circ A F' F)
    (skewedSectorInradius C_circ B F' F)
    (mkTriangle hD.1).inradius
    (mkTriangle hD.2.1).inradius
    (mkTriangle hE.1).inradius
    (mkTriangle hE.2.1).inradius
    (mkTriangle hF.1).inradius
    (mkTriangle hF.2.1).inradius
    h4_A h4_B h4_C hr_sum

private lemma pointReflection_circumcenter_secondInter {C_circ : Sphere Plane} {X : Plane}
    (hR : 0 < C_circ.radius) (hX : X ∈ C_circ) :
    C_circ.secondInter X (C_circ.center -ᵥ X) =
      AffineIsometryEquiv.pointReflection ℝ C_circ.center X := by
  set O := C_circ.center
  set X' := AffineIsometryEquiv.pointReflection ℝ O X
  have hX'_mem : X' ∈ C_circ := by
    rw [mem_sphere, dist_eq_norm_vsub]
    have hsub : X' -ᵥ C_circ.center = -(X -ᵥ C_circ.center) := by
      simp only [X', O, AffineIsometryEquiv.pointReflection_apply, vadd_eq_add, vsub_eq_sub]
      module
    rw [hsub, norm_neg, ← dist_eq_norm_vsub, mem_sphere.1 hX]
  have hOX_ne : O ≠ X := by
    intro h0
    have : dist X O = 0 := by rw [h0, dist_self]
    rw [mem_sphere.1 hX] at this
    linarith
  have hXOX' : Sbtw ℝ X O X' := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, fun h0 ↦ hOX_ne ?_⟩
    · simp only [AffineMap.lineMap_apply, X', AffineIsometryEquiv.pointReflection_apply,
        vadd_eq_add, vsub_eq_sub]
      module
    · have h1 : X' = X := h0.symm
      simp only [X', AffineIsometryEquiv.pointReflection_apply, vadd_eq_add, vsub_eq_sub] at h1
      have h2 : (2 : ℝ) • O = (2 : ℝ) • X := by
        rw [two_smul, two_smul]
        calc
          O + O = (O - X + O) + X := by module
          _ = X + X := by rw [h1]
      exact smul_right_injective Plane (by norm_num : (2 : ℝ) ≠ 0) h2
  exact secondInter_chord_eq_right hX hX'_mem hXOX'

private lemma circumcenter_not_collinear_pair {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    ¬ Collinear ℝ ({A, B, (mkTriangle hABC).circumcenter} : Set Plane) := by
  intro hcol
  set t := mkTriangle hABC
  set O := t.circumcenter
  set C_circ := t.circumsphere
  obtain ⟨_, _, _, _, _, hCπ⟩ := acute_angles_pos_and_lt hacute
  obtain ⟨hAB_ne, _, _⟩ := distinct_of_not_collinear hABC
  have hO_mem : O ∈ line[ℝ, A, B] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB_ne
  rw [← vsub_vadd O A, vadd_left_mem_affineSpan_pair] at hO_mem
  rcases hO_mem with ⟨r, hr⟩
  have hOA_sq : ‖O -ᵥ A‖ ^ 2 = C_circ.radius ^ 2 := by
    have hm := mem_sphere.1 (t.mem_circumsphere 0)
    dsimp only [t] at hm; simp only [mkTriangle_points_zero] at hm
    rw [← dist_eq_norm_vsub, dist_comm]; exact congrArg (· ^ 2) hm
  have hOB_sq : ‖O -ᵥ B‖ ^ 2 = C_circ.radius ^ 2 := by
    have hm := mem_sphere.1 (t.mem_circumsphere 1)
    dsimp only [t] at hm; simp only [mkTriangle_points_one] at hm
    rw [← dist_eq_norm_vsub, dist_comm]; exact congrArg (· ^ 2) hm
  have hOC_sq : ‖O -ᵥ C‖ ^ 2 = C_circ.radius ^ 2 := by
    have hm := mem_sphere.1 (t.mem_circumsphere 2)
    dsimp only [t] at hm; simp only [mkTriangle_points_two] at hm
    rw [← dist_eq_norm_vsub, dist_comm]; exact congrArg (· ^ 2) hm
  have hBA_sq_ne : ‖B -ᵥ A‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (vsub_ne_zero.2 hAB_ne.symm))
  have hOB_vec : O -ᵥ B = (r - 1) • (B -ᵥ A) := by
    have hsplit : O -ᵥ B = (O -ᵥ A) - (B -ᵥ A) := by simp [vsub_eq_sub]
    rw [hsplit, ← hr]
    module
  have hr_half : r = 1 / 2 := by
    have h1 : ‖O -ᵥ A‖ ^ 2 = r ^ 2 * ‖B -ᵥ A‖ ^ 2 := by
      rw [← hr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : ‖O -ᵥ B‖ ^ 2 = (r - 1) ^ 2 * ‖B -ᵥ A‖ ^ 2 := by
      rw [hOB_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h3 : (r ^ 2 - (r - 1) ^ 2) * ‖B -ᵥ A‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h5
    · linarith
    · exact absurd h5 hBA_sq_ne
  have hhalf_sq : (1 / 4 : ℝ) * ‖B -ᵥ A‖ ^ 2 = C_circ.radius ^ 2 := by
    have h1 : ‖O -ᵥ A‖ ^ 2 = r ^ 2 * ‖B -ᵥ A‖ ^ 2 := by
      rw [← hr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hOA_sq, hr_half] at h1
    linarith
  have hAC_vec : A -ᵥ C = (O -ᵥ C) - (1 / 2 : ℝ) • (B -ᵥ A) := by
    have hsplit : A -ᵥ C = (O -ᵥ C) - (O -ᵥ A) := by simp [vsub_eq_sub]
    rw [hsplit, ← hr, hr_half]
  have hBC_vec : B -ᵥ C = (O -ᵥ C) + (1 / 2 : ℝ) • (B -ᵥ A) := by
    have hsplit : B -ᵥ C = (O -ᵥ C) - (O -ᵥ B) := by simp [vsub_eq_sub]
    rw [hsplit, hOB_vec, hr_half]
    module
  have hinner0 : ⟪A -ᵥ C, B -ᵥ C⟫ = 0 := by
    rw [hAC_vec, hBC_vec, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (B -ᵥ A) (O -ᵥ C)]
    linarith
  have hang_pi2 : ∠ A C B = π / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A -ᵥ C) (B -ᵥ C)).1 hinner0
  linarith

private lemma circumcenter_notMem_sides_of_acute {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let O := (mkTriangle hABC).circumcenter
    ¬ Collinear ℝ ({A, B, O} : Set Plane) ∧
    ¬ Collinear ℝ ({B, C, O} : Set Plane) ∧
    ¬ Collinear ℝ ({C, A, O} : Set Plane) := by
  refine ⟨circumcenter_not_collinear_pair hABC hacute, ?_, ?_⟩
  · have hO_bca : (mkTriangle (not_collinear_perm_bca hABC)).circumcenter =
        (mkTriangle hABC).circumcenter :=
      congrArg Sphere.center (circumsphere_perm_bca hABC)
    rw [← hO_bca]
    exact circumcenter_not_collinear_pair
      (not_collinear_perm_bca hABC) (acuteAngled_perm_bca hacute)
  · have hO_cab : (mkTriangle (not_collinear_perm_cab hABC)).circumcenter =
        (mkTriangle hABC).circumcenter :=
      congrArg Sphere.center (circumsphere_perm_cab hABC)
    rw [← hO_cab]
    exact circumcenter_not_collinear_pair
      (not_collinear_perm_cab hABC) (acuteAngled_perm_cab hacute)

/-- **Theorem 5.6** (`arXiv:2101.02593v1`, Section 5, `thm:mixti-O`, Figure `fig:mixti-O`):
let `O` be the circumcenter of acute `△ABC`. Extending the cevians through `O` to meet the
circumcircle at `D', E', F'` divides the interior of the circumcircle into six skewed sectors
`BD'O, D'CO, CE'O, E'AO, AF'O, F'BO` with vertex at `O`. Let `w₁, …, w₆` be their inradii.
Then `w₁ = w₄`, `w₂ = w₅`, and `w₃ = w₆`. -/
theorem mixtiO {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let O := t.circumcenter
    let C_circ := t.circumsphere
    let D' := C_circ.secondInter A (O -ᵥ A)
    let E' := C_circ.secondInter B (O -ᵥ B)
    let F' := C_circ.secondInter C (O -ᵥ C)
    skewedSectorInradius C_circ B D' O = skewedSectorInradius C_circ E' A O ∧
    skewedSectorInradius C_circ D' C O = skewedSectorInradius C_circ A F' O ∧
    skewedSectorInradius C_circ C E' O = skewedSectorInradius C_circ F' B O := by
  intro t O C_circ D' E' F'
  obtain ⟨hABO, hBCO, hCAO⟩ := circumcenter_notMem_sides_of_acute hABC hacute
  have hO_in : dist O C_circ.center < C_circ.radius := by
    have hO0 : O = C_circ.center := rfl
    rw [hO0, dist_self]; exact t.circumradius_pos
  obtain ⟨hAOD', hD'_mem⟩ := secondInter_sbtw_of_dist_lt (t.mem_circumsphere 0) hO_in
  obtain ⟨hBOE', hE'_mem⟩ := secondInter_sbtw_of_dist_lt (t.mem_circumsphere 1) hO_in
  obtain ⟨hCOF', hF'_mem⟩ := secondInter_sbtw_of_dist_lt (t.mem_circumsphere 2) hO_in
  dsimp only [t] at hAOD' hBOE' hCOF'
  simp only [mkTriangle_points_zero, mkTriangle_points_one,
    mkTriangle_points_two] at hAOD' hBOE' hCOF'
  have hAD'F' : ¬ Collinear ℝ ({A, D', F'} : Set Plane) :=
    not_collinear_ray_pair_left hAOD' hCOF' (by rwa [Set.insert_comm A C {O}])
  have hBE'D' : ¬ Collinear ℝ ({B, E', D'} : Set Plane) :=
    not_collinear_ray_pair_left hBOE' hAOD' (by rwa [Set.insert_comm B A {O}])
  have hCF'E' : ¬ Collinear ℝ ({C, F', E'} : Set Plane) :=
    not_collinear_ray_pair_left hCOF' hBOE' (by rwa [Set.insert_comm C B {O}])
  obtain ⟨hD'CO_col, _⟩ := chords_intersect_not_collinear hAOD' hCOF'.symm hAD'F'
  obtain ⟨_, hBD'O_col⟩ := chords_intersect_not_collinear hBOE' hAOD'.symm hBE'D'
  obtain ⟨_, hCE'O_col⟩ := chords_intersect_not_collinear hCOF' hBOE'.symm hCF'E'
  have hsec1 : IsSkewedSector C_circ B D' O :=
    ⟨t.circumradius_pos, t.mem_circumsphere 1, hD'_mem, hO_in.le, hBD'O_col⟩
  have hsec2 : IsSkewedSector C_circ D' C O :=
    ⟨t.circumradius_pos, hD'_mem, t.mem_circumsphere 2, hO_in.le, hD'CO_col⟩
  have hsec3 : IsSkewedSector C_circ C E' O :=
    ⟨t.circumradius_pos, t.mem_circumsphere 2, hE'_mem, hO_in.le, hCE'O_col⟩
  let f : Plane ≃ᵃⁱ[ℝ] Plane := AffineIsometryEquiv.pointReflection ℝ O
  have hf_center : f C_circ.center = C_circ.center := Equiv.pointReflection_self O
  have hf_O : f O = O := Equiv.pointReflection_self O
  have hD'_eq : D' = f A := pointReflection_circumcenter_secondInter t.circumradius_pos
    (t.mem_circumsphere 0)
  have hE'_eq : E' = f B := pointReflection_circumcenter_secondInter t.circumradius_pos
    (t.mem_circumsphere 1)
  have hF'_eq : F' = f C := pointReflection_circumcenter_secondInter t.circumradius_pos
    (t.mem_circumsphere 2)
  have hf_D' : f D' = A := by rw [hD'_eq]; exact Equiv.pointReflection_involutive O A
  have hf_E' : f E' = B := by rw [hE'_eq]; exact Equiv.pointReflection_involutive O B
  refine ⟨?_, ?_, ?_⟩
  · have hm := skewedSectorInradius_map f hsec1
    rw [hf_center, ← hE'_eq, hf_D', hf_O] at hm
    exact hm.symm
  · have hm := skewedSectorInradius_map f hsec2
    rw [hf_center, hf_D', ← hF'_eq, hf_O] at hm
    exact hm.symm
  · have hm := skewedSectorInradius_map f hsec3
    rw [hf_center, ← hF'_eq, hf_E', hf_O] at hm
    exact hm.symm

private lemma perpBisector_reflection_spec {C_circ : Sphere Plane} {X Y : Plane}
    (hR : 0 < C_circ.radius) (hX : X ∈ C_circ) (hY : Y ∈ C_circ)
    (hOXY : ¬ Collinear ℝ ({X, Y, C_circ.center} : Set Plane)) :
    let O := C_circ.center
    let X' := C_circ.secondInter X (O -ᵥ X)
    let Y' := C_circ.secondInter Y (O -ᵥ Y)
    skewedSectorInradius C_circ Y X' X = skewedSectorInradius C_circ X Y' Y := by
  intro O X' Y'
  have hO_in : dist O C_circ.center < C_circ.radius := by
    have hO0 : O = C_circ.center := rfl
    rw [hO0, dist_self]; exact hR
  obtain ⟨hXOX', hX'_mem⟩ := secondInter_sbtw_of_dist_lt hX hO_in
  have hYX'X_col : ¬ Collinear ℝ ({Y, X', X} : Set Plane) := by
    intro hcol
    apply hOXY
    have hY_mem : Y ∈ line[ℝ, X, X'] := by
      have hset : ({Y, X', X} : Set Plane) = {X, X', Y} := by ext z; simp [or_comm, or_left_comm]
      rw [hset] at hcol
      exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXOX'.left_ne_right
    rw [line_eq_of_sbtw_left hXOX'] at hY_mem
    have hset : ({X, Y, O} : Set Plane) = insert Y {X, O} := Set.insert_comm X Y {O}
    rw [hset, collinear_insert_iff_of_mem_affineSpan hY_mem]
    exact collinear_pair ℝ X O
  have hsec : IsSkewedSector C_circ Y X' X :=
    ⟨hR, hY, hX'_mem, (mem_sphere.1 hX).le, hYX'X_col⟩
  let L : AffineSubspace ℝ Plane := AffineSubspace.mk' O (Submodule.span ℝ {Y -ᵥ X})ᗮ
  have hO_mem : O ∈ L := AffineSubspace.self_mem_mk' O _
  have : Nonempty L := ⟨⟨O, hO_mem⟩⟩
  let g : Plane ≃ᵃⁱ[ℝ] Plane := EuclideanGeometry.reflection L
  have hg_O : g O = O := (EuclideanGeometry.reflection_eq_self_iff O).2 hO_mem
  have hM_mem : midpoint ℝ X Y ∈ L := by
    rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal]
    intro v hv
    rcases Submodule.mem_span_singleton.1 hv with ⟨r, rfl⟩
    have hdist_sq : dist Y O ^ 2 = dist X O ^ 2 := by
      rw [mem_sphere.1 hY, mem_sphere.1 hX]
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq] at hdist_sq
    have hmid_vec : midpoint ℝ X Y -ᵥ O = ((1 / 2 : ℝ) • ((X -ᵥ O) + (Y -ᵥ O))) := by
      simp only [midpoint_eq_smul_add, vsub_eq_sub, invOf_eq_inv]
      module
    have hYX_vec : Y -ᵥ X = (Y -ᵥ O) - (X -ᵥ O) := (vsub_sub_vsub_cancel_right Y X O).symm
    rw [hmid_vec, hYX_vec, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm (X -ᵥ O) (Y -ᵥ O)]
    have hzero : ⟪X -ᵥ O, Y -ᵥ O⟫ - ⟪X -ᵥ O, X -ᵥ O⟫ +
        (⟪Y -ᵥ O, Y -ᵥ O⟫ - ⟪X -ᵥ O, Y -ᵥ O⟫) = 0 := by linarith
    rw [hzero, mul_zero, mul_zero]
  have hXM_orth : X -ᵥ midpoint ℝ X Y ∈ L.directionᗮ := by
    rw [AffineSubspace.direction_mk', Submodule.orthogonal_orthogonal]
    have hvec : X -ᵥ midpoint ℝ X Y = (-1 / 2 : ℝ) • (Y -ᵥ X) := by
      simp only [midpoint_eq_smul_add, vsub_eq_sub, invOf_eq_inv]
      module
    rw [hvec]
    exact Submodule.smul_mem _ (-1 / 2 : ℝ) (Submodule.subset_span (Set.mem_singleton _))
  have hg_X : g X = Y := by
    have h1 := EuclideanGeometry.reflection_orthogonal_vadd hM_mem hXM_orth
    rw [vsub_vadd] at h1
    rw [h1]
    simp only [midpoint_eq_smul_add, vadd_eq_add, vsub_eq_sub, invOf_eq_inv]
    module
  have hg_Y : g Y = X := by
    rw [← hg_X]
    exact EuclideanGeometry.reflection_involutive L X
  have hg_X' : g X' = Y' := by
    have hX'_def : X' = C_circ.secondInter X (O -ᵥ X) := rfl
    have hY'_def : Y' = C_circ.secondInter Y (O -ᵥ Y) := rfl
    rw [hX'_def, hY'_def, pointReflection_circumcenter_secondInter hR hX,
      pointReflection_circumcenter_secondInter hR hY]
    have hsub : g.linearIsometryEquiv (O -ᵥ X) = g O -ᵥ g X := by
      have h1 := g.map_vadd X (O -ᵥ X)
      rw [vsub_vadd] at h1
      calc
        g.linearIsometryEquiv (O -ᵥ X) = (g.linearIsometryEquiv (O -ᵥ X) +ᵥ g X) -ᵥ g X :=
          (vadd_vsub _ _).symm
        _ = g O -ᵥ g X := by rw [h1]
    simp only [AffineIsometryEquiv.pointReflection_apply]
    rw [g.map_vadd, hsub, hg_O, hg_X]
  have hm := skewedSectorInradius_map g hsec
  rw [hg_O, hg_Y, hg_X', hg_X] at hm
  exact hm.symm

/-- **Theorem 5.7** (`arXiv:2101.02593v1`, Section 5, `thm:inscribed-O`, Figures `fig:inscribed-O`,
`fig:sideTriangles`): let `O` be the circumcenter of acute `△ABC`. Extending the cevians through
`O` to meet the circumcircle at `D', E', F'` divides `△ABC` into six side triangles `S₁, …, S₆`
whose associated skewed sectors are `BD'A, CD'A, CE'B, AE'B, AF'C, BF'C`. Their inradii
`w₁, …, w₆` satisfy `w₁ = w₄`, `w₂ = w₅`, and `w₃ = w₆`. -/
theorem inscribedO {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let O := t.circumcenter
    let C_circ := t.circumsphere
    let D' := C_circ.secondInter A (O -ᵥ A)
    let E' := C_circ.secondInter B (O -ᵥ B)
    let F' := C_circ.secondInter C (O -ᵥ C)
    skewedSectorInradius C_circ B D' A = skewedSectorInradius C_circ A E' B ∧
    skewedSectorInradius C_circ C D' A = skewedSectorInradius C_circ A F' C ∧
    skewedSectorInradius C_circ C E' B = skewedSectorInradius C_circ B F' C := by
  intro t O C_circ D' E' F'
  obtain ⟨hABO, hBCO, hCAO⟩ := circumcenter_notMem_sides_of_acute hABC hacute
  refine ⟨?_, ?_, ?_⟩
  · exact perpBisector_reflection_spec t.circumradius_pos
      (t.mem_circumsphere 0) (t.mem_circumsphere 1) hABO
  · exact (perpBisector_reflection_spec t.circumradius_pos
      (t.mem_circumsphere 2) (t.mem_circumsphere 0) hCAO).symm
  · exact perpBisector_reflection_spec t.circumradius_pos
      (t.mem_circumsphere 1) (t.mem_circumsphere 2) hBCO

end Papers.arxiv_2101_02593
