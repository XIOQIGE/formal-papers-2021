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

public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Simplex
public import Papers.arxiv_2101_02593.SectorTriangleRelations

/-!
# Altitude Feet, Orthocenter Reflections, and Right-Triangle Similarities

This module provides geometric lemmas for altitudes, the orthocenter, and circumcircle
intersections in acute triangles used in Sections 3 and 5 of `arXiv:2101.02593v1`:

* `altitudeFoot`: the orthogonal projection of a vertex onto the opposite sideline.
* `altitudeFoot_spec`: in an acute triangle `△ABC`, each altitude foot `D` lies strictly
  between `B` and `C`, the orthocenter `H` lies strictly between `D` and `A`, and `D` is the
  midpoint of `H` and the second intersection `D'` of `AD` with the circumcircle.
* `inradius_BDH_eq_BDD'`: congruence of `△BDH` and `△BDD'` via reflection across `BC`.
* `right_triangle_inradius_mul_hyp`: inradii of similar right triangles are proportional to their
  hypotenuses.
* `altitude_angle_eq_pi_div_two_sub`: angle identities `∠ F B H = π / 2 - ∠ B A C` and
  `∠ F C A = π / 2 - ∠ B A C` in an acute triangle.

## Main declarations

* `Papers.arxiv_2101_02593.altitudeFoot`
* `Papers.arxiv_2101_02593.altitudeFoot_spec`
* `Papers.arxiv_2101_02593.inradius_BDH_eq_BDD'`
* `Papers.arxiv_2101_02593.right_triangle_inradius_mul_hyp`
* `Papers.arxiv_2101_02593.altitude_angle_eq_pi_div_two_sub`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Sections 3 and 5):
  supporting altitude and orthocenter geometry for Theorem 3.6, Lemma 3.1, Corollary 3.1,
  Theorem 5.1, Theorem 5.3, and Theorem 5.5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

/-- Foot of the altitude from `A` to the line through `B` and `C`. -/
def altitudeFoot (A B C : Plane) : Plane :=
  (⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2) • (C -ᵥ B) +ᵥ B

lemma altitudeFoot_def (A B C : Plane) :
    altitudeFoot A B C = (⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2) • (C -ᵥ B) +ᵥ B :=
  rfl

lemma not_collinear_perm_cab {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    ¬ Collinear ℝ ({C, A, B} : Set Plane) := by
  have hset : ({C, A, B} : Set Plane) = {A, B, C} := by ext x; simp [or_comm, or_left_comm]
  rwa [hset]

lemma not_collinear_perm_bca {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    ¬ Collinear ℝ ({B, C, A} : Set Plane) :=
  not_collinear_perm_cab (not_collinear_perm_cab h)

lemma not_collinear_swap_bc {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    ¬ Collinear ℝ ({A, C, B} : Set Plane) := by
  have hset : ({A, C, B} : Set Plane) = {A, B, C} := by ext x; simp [or_comm]
  rwa [hset]

lemma acuteAngled_perm_cab {A B C : Plane}
    {h : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (ha : (mkTriangle h).AcuteAngled) :
    (mkTriangle (not_collinear_perm_cab h)).AcuteAngled := by
  rw [Affine.Triangle.acuteAngled_iff_angle_lt] at ha ⊢
  simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] at ha ⊢
  exact ⟨ha.2.2, ha.1, ha.2.1⟩

lemma acuteAngled_perm_bca {A B C : Plane}
    {h : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (ha : (mkTriangle h).AcuteAngled) :
    (mkTriangle (not_collinear_perm_bca h)).AcuteAngled :=
  acuteAngled_perm_cab (acuteAngled_perm_cab ha)

lemma acuteAngled_swap_bc {A B C : Plane}
    {h : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (ha : (mkTriangle h).AcuteAngled) :
    (mkTriangle (not_collinear_swap_bc h)).AcuteAngled := by
  rw [Affine.Triangle.acuteAngled_iff_angle_lt] at ha ⊢
  simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] at ha ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [angle_comm A C B]; exact ha.2.1
  · rw [angle_comm C B A]; exact ha.1
  · rw [angle_comm B A C]; exact ha.2.2

lemma circumsphere_perm_cab {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle (not_collinear_perm_cab h)).circumsphere = (mkTriangle h).circumsphere := by
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
      invFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hre : (mkTriangle h).reindex e = mkTriangle (not_collinear_perm_cab h) := by
    ext i; fin_cases i <;> rfl
  rw [← hre, Affine.Simplex.circumsphere_reindex]

lemma circumsphere_perm_bca {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle (not_collinear_perm_bca h)).circumsphere = (mkTriangle h).circumsphere := by
  rw [circumsphere_perm_cab (not_collinear_perm_cab h), circumsphere_perm_cab h]

lemma circumsphere_swap_bc {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle (not_collinear_swap_bc h)).circumsphere = (mkTriangle h).circumsphere := by
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
      invFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hre : (mkTriangle h).reindex e = mkTriangle (not_collinear_swap_bc h) := by
    ext i; fin_cases i <;> rfl
  rw [← hre, Affine.Simplex.circumsphere_reindex]

lemma orthocenter_perm_cab {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle (not_collinear_perm_cab h)).orthocenter = (mkTriangle h).orthocenter := by
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0
      invFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hre : (mkTriangle h).reindex e = mkTriangle (not_collinear_perm_cab h) := by
    ext i; fin_cases i <;> rfl
  rw [← hre, Affine.Triangle.orthocenter_reindex]

lemma orthocenter_perm_bca {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle (not_collinear_perm_bca h)).orthocenter = (mkTriangle h).orthocenter := by
  rw [orthocenter_perm_cab (not_collinear_perm_cab h), orthocenter_perm_cab h]

lemma orthocenter_swap_bc {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    (mkTriangle (not_collinear_swap_bc h)).orthocenter = (mkTriangle h).orthocenter := by
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
      invFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hre : (mkTriangle h).reindex e = mkTriangle (not_collinear_swap_bc h) := by
    ext i; fin_cases i <;> rfl
  rw [← hre, Affine.Triangle.orthocenter_reindex]

lemma acute_angles_pos_and_lt {A B C : Plane}
    {h : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (ha : (mkTriangle h).AcuteAngled) :
    0 < ∠ B A C ∧ ∠ B A C < π / 2 ∧
    0 < ∠ A B C ∧ ∠ A B C < π / 2 ∧
    0 < ∠ A C B ∧ ∠ A C B < π / 2 := by
  rw [Affine.Triangle.acuteAngled_iff_angle_lt] at ha
  simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] at ha
  have hpos_of : ∀ {X Y Z : Plane}, ¬ Collinear ℝ ({X, Y, Z} : Set Plane) → 0 < ∠ X Y Z := by
    intro X Y Z hxyz
    refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ hxyz ?_
    have h0' : ∠ X Y Z = 0 := h0.symm
    unfold EuclideanGeometry.angle at h0'
    rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
    rcases h0'.2 with ⟨r, _, hr⟩
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem X (Set.mem_insert Y {Z}))]
    refine ⟨X -ᵥ Y, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
  have hacb : ¬ Collinear ℝ ({A, C, B} : Set Plane) := not_collinear_swap_bc h
  have hbac : ¬ Collinear ℝ ({B, A, C} : Set Plane) := by
    have hset : ({B, A, C} : Set Plane) = {A, B, C} := Set.insert_comm B A {C}
    rwa [hset]
  refine ⟨hpos_of hbac, ?_, hpos_of h, ha.1, hpos_of hacb, ?_⟩
  · rw [angle_comm B A C]; exact ha.2.2
  · rw [angle_comm A C B]; exact ha.2.1

/-- Properties of an altitude foot `D = altitudeFoot A B C` in an acute triangle `△ABC`. -/
lemma altitudeFoot_spec {A B C : Plane}
    {hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let H := t.orthocenter
    let C_circ := t.circumsphere
    let D := altitudeFoot A B C
    let D' := C_circ.secondInter A (D -ᵥ A)
    Sbtw ℝ B D C ∧
    ⟪A -ᵥ D, C -ᵥ B⟫ = 0 ∧
    Sbtw ℝ D H A ∧
    D = midpoint ℝ H D' ∧
    ¬ Collinear ℝ ({B, D, H} : Set Plane) ∧
    ¬ Collinear ℝ ({C, D, H} : Set Plane) := by
  intro t H C_circ D D'
  set t_D := ⟪A -ᵥ B, C -ᵥ B⟫ / ‖C -ᵥ B‖ ^ 2
  have ht_D : t_D • (C -ᵥ B) +ᵥ B = D := rfl
  have hD_perp : ⟪A -ᵥ D, C -ᵥ B⟫ = 0 := by
    have hAD_vec : A -ᵥ D = (A -ᵥ B) - t_D • (C -ᵥ B) := by
      rw [← ht_D, vsub_vadd_eq_vsub_sub]
    by_cases hCB : ‖C -ᵥ B‖ ^ 2 = 0
    · have hCB0 : C -ᵥ B = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hCB)
      rw [hCB0, inner_zero_right]
    · rw [hAD_vec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp only [t_D]
      rw [div_mul_cancel₀ _ hCB, sub_self]
  obtain ⟨hA0, hAπ, hB0, hBπ, hC0, hCπ⟩ := acute_angles_pos_and_lt hacute
  have hAB_ne : A ≠ B := fun hab ↦ hABC (by
    have hset : ({A, B, C} : Set Plane) = {B, C} := by ext x; simp [hab]
    rw [hset]; exact collinear_pair ℝ B C)
  have hBC_ne : B ≠ C := fun hbc ↦ hABC (by
    have hset : ({A, B, C} : Set Plane) = {A, C} := by ext x; simp [hbc]
    rw [hset]; exact collinear_pair ℝ A C)
  have hAC_ne : A ≠ C := fun hac ↦ hABC (by
    have hset : ({A, B, C} : Set Plane) = {B, C} := by ext x; simp [hac, or_comm]
    rw [hset]; exact collinear_pair ℝ B C)
  have hCB_norm_pos : 0 < ‖C -ᵥ B‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 (vsub_ne_zero.2 hBC_ne.symm))
  have htD_pos : 0 < t_D := by
    have hAB_decomp : A -ᵥ B = (A -ᵥ D) + t_D • (C -ᵥ B) := by
      rw [← ht_D]; simp [vsub_eq_sub]; module
    have hinner1 : ⟪A -ᵥ B, C -ᵥ B⟫ = t_D * ‖C -ᵥ B‖ ^ 2 := by
      rw [hAB_decomp, inner_add_left, hD_perp, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hinner2 : ⟪A -ᵥ B, C -ᵥ B⟫ = dist A B * dist C B * Real.cos (∠ A B C) := by
      have hc := InnerProductGeometry.cos_angle (A -ᵥ B) (C -ᵥ B)
      rw [← EuclideanGeometry.angle, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at hc
      have hd_ne : dist A B * dist C B ≠ 0 :=
        mul_ne_zero (dist_pos.2 hAB_ne).ne' (dist_pos.2 hBC_ne.symm).ne'
      rw [hc, mul_div_cancel₀ _ hd_ne]
    have hcos_pos : 0 < Real.cos (∠ A B C) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hBπ⟩
    have hpos : 0 < t_D * ‖C -ᵥ B‖ ^ 2 := by
      rw [← hinner1, hinner2]
      exact mul_pos (mul_pos (dist_pos.2 hAB_ne) (dist_pos.2 hBC_ne.symm)) hcos_pos
    exact pos_of_mul_pos_left hpos hCB_norm_pos.le
  have htD_lt_one : t_D < 1 := by
    have hAC_decomp : A -ᵥ C = (A -ᵥ D) + (t_D - 1) • (C -ᵥ B) := by
      have hDB : D -ᵥ B = t_D • (C -ᵥ B) := by rw [← ht_D, vadd_vsub]
      simp only [vsub_eq_sub] at hDB ⊢
      have h1 : A - C = (A - D) + (D - B) - (C - B) := by abel
      rw [h1, hDB]; module
    have hinner1 : ⟪A -ᵥ C, B -ᵥ C⟫ = (1 - t_D) * ‖C -ᵥ B‖ ^ 2 := by
      rw [hAC_decomp, ← neg_vsub_eq_vsub_rev C B, inner_neg_right, inner_add_left, hD_perp,
        zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hinner2 : ⟪A -ᵥ C, B -ᵥ C⟫ = dist A C * dist B C * Real.cos (∠ A C B) := by
      have hc := InnerProductGeometry.cos_angle (A -ᵥ C) (B -ᵥ C)
      rw [← EuclideanGeometry.angle, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at hc
      have hd_ne : dist A C * dist B C ≠ 0 :=
        mul_ne_zero (dist_pos.2 hAC_ne).ne' (dist_pos.2 hBC_ne).ne'
      rw [hc, mul_div_cancel₀ _ hd_ne]
    have hcos_pos : 0 < Real.cos (∠ A C B) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hCπ⟩
    have hpos : 0 < (1 - t_D) * ‖C -ᵥ B‖ ^ 2 := by
      rw [← hinner1, hinner2]
      exact mul_pos (mul_pos (dist_pos.2 hAC_ne) (dist_pos.2 hBC_ne)) hcos_pos
    linarith [pos_of_mul_pos_left hpos hCB_norm_pos.le]
  have hBDC : Sbtw ℝ B D C := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨t_D, ⟨htD_pos, htD_lt_one⟩, ?_⟩, hBC_ne⟩
    rw [AffineMap.lineMap_apply]
    exact ht_D
  have hD_mem : D ∈ line[ℝ, B, C] := by
    rw [← ht_D]
    exact AffineMap.lineMap_mem_affineSpan_pair t_D B C
  have hAD_ne : A ≠ D := fun had ↦ hABC (by
    have hset : ({A, B, C} : Set Plane) = insert D {B, C} := by ext x; simp [had]
    rw [hset, collinear_insert_iff_of_mem_affineSpan hD_mem]
    exact collinear_pair ℝ B C)
  have hAD_norm_pos : 0 < ‖A -ᵥ D‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 (vsub_ne_zero.2 hAD_ne))
  have hBD_pos : 0 < dist B D := dist_pos.2 hBDC.left_ne
  have hCD_pos : 0 < dist C D := dist_pos.2 hBDC.right_ne
  set s₀ := (dist B D * dist C D) / ‖A -ᵥ D‖ ^ 2
  have hs₀_pos : 0 < s₀ := div_pos (mul_pos hBD_pos hCD_pos) hAD_norm_pos
  have hs₀_lt_one : s₀ < 1 := by
    have hDB_vec : D -ᵥ B = t_D • (C -ᵥ B) := by rw [← ht_D, vadd_vsub]
    have hCD_vec : C -ᵥ D = (1 - t_D) • (C -ᵥ B) := by
      simp only [vsub_eq_sub] at hDB_vec ⊢
      have h1 : C - D = (C - B) - (D - B) := by abel
      rw [h1, hDB_vec]; module
    have hinner_DB_CD : ⟪D -ᵥ B, C -ᵥ D⟫ = dist B D * dist C D := by
      rw [hDB_vec, hCD_vec, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, dist_eq_norm_vsub', dist_eq_norm_vsub,
        hDB_vec, hCD_vec, norm_smul, norm_smul, Real.norm_of_nonneg htD_pos.le,
        Real.norm_of_nonneg (sub_pos.2 htD_lt_one).le]
      ring
    have hinner_BAC : ⟪B -ᵥ A, C -ᵥ A⟫ = ‖A -ᵥ D‖ ^ 2 - dist B D * dist C D := by
      have hBA : B -ᵥ A = -((A -ᵥ D) + (D -ᵥ B)) := by simp [vsub_eq_sub]
      have hCA : C -ᵥ A = (C -ᵥ D) - (A -ᵥ D) := by simp [vsub_eq_sub]
      have h2 : ⟪A -ᵥ D, C -ᵥ D⟫ = 0 := by
        rw [hCD_vec, real_inner_smul_right, hD_perp, mul_zero]
      have h3 : ⟪D -ᵥ B, A -ᵥ D⟫ = 0 := by
        rw [real_inner_comm, hDB_vec, real_inner_smul_right, hD_perp, mul_zero]
      rw [hBA, hCA, inner_neg_left, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, h2, h3, hinner_DB_CD]
      ring
    have hBAC_pos : 0 < ⟪B -ᵥ A, C -ᵥ A⟫ := by
      have hc := InnerProductGeometry.cos_angle (B -ᵥ A) (C -ᵥ A)
      rw [← EuclideanGeometry.angle, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at hc
      have hd_ne : dist B A * dist C A ≠ 0 :=
        mul_ne_zero (dist_pos.2 hAB_ne.symm).ne' (dist_pos.2 hAC_ne.symm).ne'
      have hinner_eq : ⟪B -ᵥ A, C -ᵥ A⟫ = dist B A * dist C A * Real.cos (∠ B A C) := by
        rw [hc, mul_div_cancel₀ _ hd_ne]
      have hcos_pos : 0 < Real.cos (∠ B A C) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hAπ⟩
      rw [hinner_eq]
      exact mul_pos (mul_pos (dist_pos.2 hAB_ne.symm) (dist_pos.2 hAC_ne.symm)) hcos_pos
    rw [div_lt_one hAD_norm_pos]
    linarith
  set H₀ := s₀ • (A -ᵥ D) +ᵥ D
  have hH_eq : H = H₀ := by
    have hH₀_span : H₀ ∈ affineSpan ℝ (Set.range t.points) := by
      have hA_span : A ∈ affineSpan ℝ (Set.range t.points) :=
        subset_affineSpan ℝ _ ⟨0, mkTriangle_points_zero hABC⟩
      have hB_span : B ∈ affineSpan ℝ (Set.range t.points) :=
        subset_affineSpan ℝ _ ⟨1, mkTriangle_points_one hABC⟩
      have hC_span : C ∈ affineSpan ℝ (Set.range t.points) :=
        subset_affineSpan ℝ _ ⟨2, mkTriangle_points_two hABC⟩
      have hD_span : D ∈ affineSpan ℝ (Set.range t.points) :=
        affineSpan_pair_le_of_mem_of_mem hB_span hC_span hD_mem
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ s₀ (vsub_mem_direction hA_span hD_span)) hD_span
    symm
    apply Affine.Triangle.eq_orthocenter_of_forall_mem_altitude (by decide : (0 : Fin 3) ≠ 1)
    · rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff]
      refine ⟨?_, hH₀_span⟩
      rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal]
      intro v hv
      have hset0 : (t.points '' ({(0 : Fin 3)}ᶜ : Set (Fin 3))) = {B, C} := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          fin_cases i <;>
            simp_all [t, mkTriangle_points_one, mkTriangle_points_two]
        · rintro (rfl | rfl)
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
      rw [hset0, direction_affineSpan, vectorSpan_pair] at hv
      rcases Submodule.mem_span_singleton.1 hv with ⟨r, rfl⟩
      have hH₀A : H₀ -ᵥ t.points 0 = (s₀ - 1) • (A -ᵥ D) := by
        rw [mkTriangle_points_zero]
        dsimp only [H₀]
        rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev A D]
        module
      rw [hH₀A, real_inner_smul_left, real_inner_smul_right, ← neg_vsub_eq_vsub_rev C B,
        inner_neg_left, real_inner_comm, hD_perp, neg_zero, mul_zero, mul_zero]
    · rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff]
      refine ⟨?_, hH₀_span⟩
      rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal]
      intro v hv
      have hset1 : (t.points '' ({(1 : Fin 3)}ᶜ : Set (Fin 3))) = {A, C} := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          fin_cases i <;>
            simp_all [t, mkTriangle_points_zero, mkTriangle_points_two]
        · rintro (rfl | rfl)
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
      rw [hset1, direction_affineSpan, vectorSpan_pair] at hv
      rcases Submodule.mem_span_singleton.1 hv with ⟨r, rfl⟩
      have hDB_vec : D -ᵥ B = t_D • (C -ᵥ B) := by rw [← ht_D, vadd_vsub]
      have hCD_vec : C -ᵥ D = (1 - t_D) • (C -ᵥ B) := by
        simp only [vsub_eq_sub] at hDB_vec ⊢
        have h1 : C - D = (C - B) - (D - B) := by abel
        rw [h1, hDB_vec]; module
      have hinner_DB_CD : ⟪D -ᵥ B, C -ᵥ D⟫ = dist B D * dist C D := by
        rw [hDB_vec, hCD_vec, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, dist_eq_norm_vsub', dist_eq_norm_vsub,
          hDB_vec, hCD_vec, norm_smul, norm_smul, Real.norm_of_nonneg htD_pos.le,
          Real.norm_of_nonneg (sub_pos.2 htD_lt_one).le]
        ring
      have hH₀B : H₀ -ᵥ t.points 1 = s₀ • (A -ᵥ D) + (D -ᵥ B) := by
        rw [mkTriangle_points_one]
        dsimp only [H₀]
        rw [vadd_vsub_assoc]
      have hCA : C -ᵥ A = (C -ᵥ D) - (A -ᵥ D) := by simp [vsub_eq_sub]
      have h1 : ⟪C -ᵥ D, A -ᵥ D⟫ = 0 := by
        rw [real_inner_comm, hCD_vec, real_inner_smul_right, hD_perp, mul_zero]
      have h2 : ⟪A -ᵥ D, D -ᵥ B⟫ = 0 := by
        rw [hDB_vec, real_inner_smul_right, hD_perp, mul_zero]
      have h3 : ⟪C -ᵥ D, D -ᵥ B⟫ = dist B D * dist C D := by
        rw [real_inner_comm]; exact hinner_DB_CD
      rw [hH₀B, ← neg_vsub_eq_vsub_rev C A, hCA, smul_neg, inner_neg_left, real_inner_smul_left,
        inner_add_right, inner_sub_left, inner_sub_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, h1, h2, h3]
      have h0 : s₀ * ‖A -ᵥ D‖ ^ 2 = dist B D * dist C D :=
        div_mul_cancel₀ _ hAD_norm_pos.ne'
      rw [h0]
      ring
  have hDHA : Sbtw ℝ D H A := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨s₀, ⟨hs₀_pos, hs₀_lt_one⟩, ?_⟩, hAD_ne.symm⟩
    rw [AffineMap.lineMap_apply, hH_eq]
  set D₀' := (-s₀) • (A -ᵥ D) +ᵥ D
  have hD₀'_mem : D₀' ∈ C_circ := by
    have hrefl_dist := Affine.Triangle.dist_circumcenter_reflection_orthocenter t
      (by decide : (1 : Fin 3) ≠ 2)
    have hset12 : (t.points '' ({(1 : Fin 3), 2} : Set (Fin 3))) = {B, C} := by
      ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i <;>
          simp_all [t, mkTriangle_points_one, mkTriangle_points_two]
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨2, Or.inr rfl, rfl⟩
    simp only [hset12] at hrefl_dist
    have hrefl_H : EuclideanGeometry.reflection line[ℝ, B, C] H = D₀' := by
      rw [hH_eq]
      have horth : s₀ • (A -ᵥ D) ∈ line[ℝ, B, C].directionᗮ := by
        rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal]
        intro v hv
        rcases Submodule.mem_span_singleton.1 hv with ⟨r, rfl⟩
        rw [real_inner_smul_left, real_inner_smul_right, ← neg_vsub_eq_vsub_rev C B,
          inner_neg_left, real_inner_comm, hD_perp, neg_zero, mul_zero, mul_zero]
      rw [EuclideanGeometry.reflection_orthogonal_vadd hD_mem horth, ← neg_smul]
    rw [hrefl_H] at hrefl_dist
    rw [mem_sphere, Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius,
      dist_comm]
    exact hrefl_dist
  have hD'_eq : D' = D₀' := by
    have hA_mem : A ∈ C_circ := t.mem_circumsphere 0
    have hD₀'_line : D₀' = (1 + s₀) • (D -ᵥ A) +ᵥ A := by
      dsimp only [D₀']
      rw [← neg_vsub_eq_vsub_rev A D]
      simp [vadd_eq_add, vsub_eq_sub]; module
    have hD₀'_ne_A : D₀' ≠ A := by
      intro h0
      have h0' : (1 + s₀) • (D -ᵥ A) = 0 := by
        rw [← vadd_vsub ((1 + s₀) • (D -ᵥ A)) A, ← hD₀'_line, h0, vsub_self]
      rcases smul_eq_zero.1 h0' with hs | hv
      · linarith
      · exact vsub_ne_zero.2 hAD_ne.symm hv
    have hADD₀' : Sbtw ℝ A D D₀' := by
      rw [sbtw_iff_mem_image_Ioo_and_ne]
      refine ⟨⟨(1 + s₀)⁻¹, ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩,
        hD₀'_ne_A.symm⟩
      rw [AffineMap.lineMap_apply, hD₀'_line, vadd_vsub, smul_smul,
        inv_mul_cancel₀ (by linarith), one_smul, vsub_vadd]
    exact secondInter_chord_eq_right hA_mem hD₀'_mem hADD₀'
  have hmid : D = midpoint ℝ H D' := by
    rw [hH_eq, hD'_eq, midpoint_eq_smul_add]
    dsimp only [H₀, D₀']
    simp [vadd_eq_add]; module
  have hD_not_col := cevian_not_collinear (t.mem_circumsphere 0) (t.mem_circumsphere 1)
    (t.mem_circumsphere 2) hABC hBDC
  have hBDH : ¬ Collinear ℝ ({B, D, H} : Set Plane) := by
    intro hcol
    apply hD_not_col.2.2.1
    have hD_mem' : D ∈ ({B, D, H} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    rw [collinear_iff_of_mem hD_mem'] at hcol
    rcases hcol with ⟨v, hv⟩
    rcases hv B (by simp) with ⟨r₁, hr₁⟩
    rcases hv H (by simp) with ⟨r₂, hr₂⟩
    have hD_mem'' : D ∈ ({B, D', D} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    change Collinear ℝ ({B, D', D} : Set Plane)
    rw [collinear_iff_of_mem hD_mem'']
    refine ⟨v, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨r₁, hr₁⟩
    · refine ⟨-r₂, ?_⟩
      have hH_sub : H -ᵥ D = r₂ • v := by rw [hr₂]; simp
      have hD'_sub : D' -ᵥ D = -(H -ᵥ D) := by
        rw [hmid, midpoint_eq_smul_add, vsub_eq_sub, vsub_eq_sub, invOf_eq_inv]
        module
      rw [← vsub_vadd D' D, hD'_sub, hH_sub, neg_smul]
    · exact ⟨0, by simp⟩
  have hCDH : ¬ Collinear ℝ ({C, D, H} : Set Plane) := by
    intro hcol
    apply hD_not_col.2.2.2
    have hD_mem' : D ∈ ({C, D, H} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    rw [collinear_iff_of_mem hD_mem'] at hcol
    rcases hcol with ⟨v, hv⟩
    rcases hv C (by simp) with ⟨r₁, hr₁⟩
    rcases hv H (by simp) with ⟨r₂, hr₂⟩
    have hD_mem'' : D ∈ ({C, D', D} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    change Collinear ℝ ({C, D', D} : Set Plane)
    rw [collinear_iff_of_mem hD_mem'']
    refine ⟨v, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨r₁, hr₁⟩
    · refine ⟨-r₂, ?_⟩
      have hH_sub : H -ᵥ D = r₂ • v := by rw [hr₂]; simp
      have hD'_sub : D' -ᵥ D = -(H -ᵥ D) := by
        rw [hmid, midpoint_eq_smul_add, vsub_eq_sub, vsub_eq_sub, invOf_eq_inv]
        module
      rw [← vsub_vadd D' D, hD'_sub, hH_sub, neg_smul]
    · exact ⟨0, by simp⟩
  exact ⟨hBDC, hD_perp, hDHA, hmid, hBDH, hCDH⟩

/-- Congruence of `△BDH` and `△BDD'` via reflection across `BC`, giving equal inradii. -/
lemma inradius_BDH_eq_BDD' {B D H D' : Plane}
    (hBDH : ¬ Collinear ℝ ({B, D, H} : Set Plane))
    (hBDD' : ¬ Collinear ℝ ({B, D', D} : Set Plane))
    (hBD_perp : ⟪H -ᵥ D, B -ᵥ D⟫ = 0)
    (hmid : D = midpoint ℝ H D') :
    (mkTriangle hBDH).inradius = (mkTriangle hBDD').inradius := by
  have hD'_sub : D' -ᵥ D = -(H -ᵥ D) := by
    rw [hmid, midpoint_eq_smul_add, vsub_eq_sub, vsub_eq_sub, invOf_eq_inv]
    module
  have hd_HD' : dist D' D = dist H D := by
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub, hD'_sub, norm_neg]
  have hd_BH_BD' : dist B D' = dist B H := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm_vsub, dist_eq_norm_vsub,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1 : B -ᵥ D' = (B -ᵥ D) + (H -ᵥ D) := by
      simp only [vsub_eq_sub] at hD'_sub ⊢
      rw [show B - D' = (B - D) - (D' - D) by abel, hD'_sub, sub_neg_eq_add]
    have h2 : B -ᵥ H = (B -ᵥ D) - (H -ᵥ D) := by simp [vsub_eq_sub]
    have hcomm : ⟪B -ᵥ D, H -ᵥ D⟫ = 0 := by rw [real_inner_comm]; exact hBD_perp
    rw [h1, h2, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
      inner_sub_right, inner_sub_right, hBD_perp, hcomm]
    ring
  rw [mkTriangle_inradius_eq hBDH, mkTriangle_inradius_eq hBDD']
  have hlag1 : ((B 0 - H 0) * (D 1 - H 1) - (B 1 - H 1) * (D 0 - H 0)) ^ 2 =
      (dist B D * dist H D) ^ 2 := by
    have h1 : (B 0 - H 0) * (D 1 - H 1) - (B 1 - H 1) * (D 0 - H 0) =
        -((B 0 - D 0) * (H 1 - D 1) - (B 1 - D 1) * (H 0 - D 0)) := by ring
    rw [h1, neg_sq]
    have hlag : ((B 0 - D 0) * (H 1 - D 1) - (B 1 - D 1) * (H 0 - D 0)) ^ 2 +
        ⟪H -ᵥ D, B -ᵥ D⟫ ^ 2 = (dist H D * dist B D) ^ 2 := by
      rw [mul_pow, dist_sq_plane, dist_sq_plane, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply]
      ring
    rw [hBD_perp] at hlag
    linarith [show (dist H D * dist B D) ^ 2 = (dist B D * dist H D) ^ 2 by ring]
  have hlag2 : ((B 0 - D 0) * (D' 1 - D 1) - (B 1 - D 1) * (D' 0 - D 0)) ^ 2 =
      (dist B D * dist D' D) ^ 2 := by
    have hperp' : ⟪D' -ᵥ D, B -ᵥ D⟫ = 0 := by
      rw [hD'_sub, inner_neg_left, hBD_perp, neg_zero]
    have hlag : ((B 0 - D 0) * (D' 1 - D 1) - (B 1 - D 1) * (D' 0 - D 0)) ^ 2 +
        ⟪D' -ᵥ D, B -ᵥ D⟫ ^ 2 = (dist D' D * dist B D) ^ 2 := by
      rw [mul_pow, dist_sq_plane, dist_sq_plane, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply]
      ring
    rw [hperp'] at hlag
    linarith [show (dist D' D * dist B D) ^ 2 = (dist B D * dist D' D) ^ 2 by ring]
  have habs1 : |(B 0 - H 0) * (D 1 - H 1) - (B 1 - H 1) * (D 0 - H 0)| =
      dist B D * dist H D := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, hlag1]
  have habs2 : |(B 0 - D 0) * (D' 1 - D 1) - (B 1 - D 1) * (D' 0 - D 0)| =
      dist B D * dist D' D := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, hlag2]
  rw [habs1, habs2, hd_HD', hd_BH_BD', dist_comm D H]
  ring

private lemma sbtw_angle_eq_left {X Y Z : Plane} (W : Plane) (h : Sbtw ℝ X Y Z) :
    ∠ Y X W = ∠ Z X W := by
  obtain ⟨t, ht01, ht⟩ := h.wbtw
  have ht_pos : 0 < t := lt_of_le_of_ne ht01.1 fun h0 ↦
    h.left_ne (by rw [← ht, ← h0, AffineMap.lineMap_apply_zero])
  have hYX : Y -ᵥ X = t • (Z -ᵥ X) := by rw [← ht, AffineMap.lineMap_apply, vadd_vsub]
  unfold EuclideanGeometry.angle
  rw [hYX, InnerProductGeometry.angle_smul_left_of_pos _ _ ht_pos]

private lemma angle_sub_of_altitude_feet {A B C E F H : Plane}
    (hE1 : Sbtw ℝ C E A) (hE2 : ⟪B -ᵥ E, A -ᵥ C⟫ = 0)
    (hF1 : Sbtw ℝ A F B) (hF2 : ⟪C -ᵥ F, B -ᵥ A⟫ = 0)
    (hE_orth : Sbtw ℝ E H B) :
    ∠ F B H = π / 2 - ∠ B A C ∧ ∠ F C A = π / 2 - ∠ B A C := by
  have hFBH_eq : ∠ F B H = ∠ A B E := by
    rw [sbtw_angle_eq_left H hF1.symm, angle_comm A B H, angle_comm A B E,
      sbtw_angle_eq_left A hE_orth.symm]
  have hEAB_eq : ∠ E A B = ∠ B A C := by
    rw [sbtw_angle_eq_left B hE1.symm, angle_comm C A B]
  have hFAC_eq : ∠ F A C = ∠ B A C := by
    rw [sbtw_angle_eq_left C hF1]
  have hAEB_right : ∠ A E B = π / 2 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    obtain ⟨t, _, ht⟩ := hE1.symm.wbtw
    have hAE : A -ᵥ E = t • (A -ᵥ C) := by
      rw [← ht]
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      module
    have hBE_perp : ⟪B -ᵥ E, A -ᵥ E⟫ = 0 := by
      rw [hAE, real_inner_smul_right, hE2, mul_zero]
    rw [real_inner_comm, hBE_perp, zero_div]
  have hAFC_right : ∠ A F C = π / 2 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
    obtain ⟨t, _, ht⟩ := hF1.wbtw
    have hAF : A -ᵥ F = (-t) • (B -ᵥ A) := by
      rw [← ht]
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      module
    have hCF_perp : ⟪C -ᵥ F, A -ᵥ F⟫ = 0 := by
      rw [hAF, real_inner_smul_right, hF2, mul_zero]
    rw [real_inner_comm, hCF_perp, zero_div]
  have hsum1 : ∠ E A B + ∠ A B E + ∠ A E B = π := by
    have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi B hE1.right_ne.symm
    linarith [angle_comm E A B, angle_comm A B E, angle_comm A E B]
  have hsum2 : ∠ F A C + ∠ A C F + ∠ A F C = π := by
    have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hF1.left_ne.symm
    linarith [angle_comm F A C, angle_comm A C F, angle_comm A F C]
  refine ⟨by linarith, ?_⟩
  rw [angle_comm F C A]; linarith

/-- In an acute triangle `△ABC` with orthocenter `H` and altitude foot `F = altitudeFoot C A B`,
both `∠ F B H` and `∠ F C A` equal `π / 2 - ∠ B A C`. -/
lemma altitude_angle_eq_pi_div_two_sub {A B C : Plane}
    {hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let H := (mkTriangle hABC).orthocenter
    let F := altitudeFoot C A B
    ∠ F B H = π / 2 - ∠ B A C ∧ ∠ F C A = π / 2 - ∠ B A C := by
  intro H F
  have hE := altitudeFoot_spec (acuteAngled_perm_bca hacute)
  have hF := altitudeFoot_spec (acuteAngled_perm_cab hacute)
  have hE_orth : Sbtw ℝ (altitudeFoot B C A) H B := by
    have h1 : Sbtw ℝ (altitudeFoot B C A)
        (mkTriangle (not_collinear_perm_bca hABC)).orthocenter B := hE.2.2.1
    rwa [orthocenter_perm_bca hABC] at h1
  exact angle_sub_of_altitude_feet hE.1 hE.2.1 hF.1 hF.2.1 hE_orth

end Papers.arxiv_2101_02593
