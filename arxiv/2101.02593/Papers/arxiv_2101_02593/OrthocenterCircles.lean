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

public import Papers.arxiv_2101_02593.AltitudeGeometry

/-!
# Orthocenter Curvilinear Incircle Theorems

This module formalizes the five orthocenter and altitude theorems from Sections 3 and 5 of
`arXiv:2101.02593v1`:

* `segsFourHCircles` (Theorem 3.6, `thm:segs-4Hcircles`): for the orthocenter `H` of acute
  `△ABC` and altitudes `AD, CF` extended to `D', F'` on the circumcircle, `w₁ / r₁ = w₂ / r₂`
  where `w₁, w₂` are the inradii of skewed sectors `BDD', BFF'` and `r₁, r₂` are the inradii of
  `△BDH, △BFH`.
* `fourHCircles` (Lemma 3.1, `lemma:4Hcircles`): for the incircles `r₁, r₂, r₃, r₄` of
  `△BHD, △BHF, △CAF, △ACD`, `r₁ / r₂ = r₄ / r₃`.
* `corSegsFourH` (Corollary 3.1, `cor:segs-4H`): `w₁ / w₂ = r₄ / r₃`.
* `segsH` (Theorem 5.3, `thm:segs-H`): for the six skewed sectors `BDD', CDD', CEE', AEE',
  AFF', BFF'` formed by extending the altitudes of acute `△ABC` to the circumcircle,
  `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`.
* `sideH2` (Theorem 5.5, `thm:side-H2`): for the six skewed sectors `ADB, ADC, BEC, BEA, CFA,
  CFB` associated with the six side triangles of the altitudes of acute `△ABC`,
  `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`.

## Main declarations

* `Papers.arxiv_2101_02593.segsFourHCircles`
* `Papers.arxiv_2101_02593.fourHCircles`
* `Papers.arxiv_2101_02593.corSegsFourH`
* `Papers.arxiv_2101_02593.segsH`
* `Papers.arxiv_2101_02593.sideH2`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Sections 3 and 5):
  - Theorem 3.6 (``, Figure `fig:segs-4Hcircles`).
  - Lemma 3.1 (``, Figure `fig:4Hcircles`).
  - Corollary 3.1 (``, Figure `fig:segs-4H`).
  - Theorem 5.3 (``, Figure `fig:segs-H`).
  - Theorem 5.5 (``, Figures `fig:sideTriangles`, `fig:side-H2`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

private lemma inradius_mkTriangle_eq_of_eq {A B C₁ C₂ : Plane}
    (h₁ : ¬ Collinear ℝ ({A, B, C₁} : Set Plane))
    (h₂ : ¬ Collinear ℝ ({A, B, C₂} : Set Plane)) (hC : C₁ = C₂) :
    (mkTriangle h₁).inradius = (mkTriangle h₂).inradius := by
  subst hC; rfl

private lemma right_triangle_inradius_mul_hyp {P₁ Q₁ R₁ P₂ Q₂ R₂ : Plane}
    (h₁ : ¬ Collinear ℝ ({P₁, Q₁, R₁} : Set Plane))
    (h₂ : ¬ Collinear ℝ ({P₂, Q₂, R₂} : Set Plane))
    (hperp₁ : ⟪P₁ -ᵥ Q₁, R₁ -ᵥ Q₁⟫ = 0)
    (hperp₂ : ⟪P₂ -ᵥ Q₂, R₂ -ᵥ Q₂⟫ = 0)
    (hang : ∠ Q₁ P₁ R₁ = ∠ Q₂ P₂ R₂) :
    (mkTriangle h₁).inradius * dist P₂ R₂ = (mkTriangle h₂).inradius * dist P₁ R₁ := by
  have h_helper : ∀ {P Q R : Plane} (h : ¬ Collinear ℝ ({P, Q, R} : Set Plane)),
      ⟪P -ᵥ Q, R -ᵥ Q⟫ = 0 →
      (mkTriangle h).inradius * (dist P Q + dist Q R + dist P R) =
        dist P R ^ 2 * (Real.cos (∠ Q P R) * Real.sin (∠ Q P R)) := by
    intro P Q R h hperp
    rw [mkTriangle_inradius_eq h]
    have hPQ_ne : P ≠ Q := fun hpq ↦ h (by
      have hset : ({P, Q, R} : Set Plane) = {Q, R} := by ext x; simp [hpq]
      rw [hset]; exact collinear_pair ℝ Q R)
    have hQR_ne : Q ≠ R := fun hqr ↦ h (by
      have hset : ({P, Q, R} : Set Plane) = {P, R} := by ext x; simp [hqr]
      rw [hset]; exact collinear_pair ℝ P R)
    have hPR_ne : P ≠ R := fun hpr ↦ h (by
      have hset : ({P, Q, R} : Set Plane) = {Q, R} := by ext x; simp [hpr, or_comm]
      rw [hset]; exact collinear_pair ℝ Q R)
    have hden_pos : 0 < dist P Q + dist Q R + dist P R := by
      have := dist_pos.2 hPQ_ne; positivity
    have hperim : dist Q R + dist P R + dist P Q = dist P Q + dist Q R + dist P R := by ring
    rw [hperim, div_mul_cancel₀ _ hden_pos.ne']
    have hdet : |(P 0 - R 0) * (Q 1 - R 1) - (P 1 - R 1) * (Q 0 - R 0)| =
        dist P Q * dist Q R := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs]
      have h1 : (P 0 - R 0) * (Q 1 - R 1) - (P 1 - R 1) * (Q 0 - R 0) =
          -((P 0 - Q 0) * (R 1 - Q 1) - (P 1 - Q 1) * (R 0 - Q 0)) := by ring
      rw [h1, neg_sq]
      have hlag : ((P 0 - Q 0) * (R 1 - Q 1) - (P 1 - Q 1) * (R 0 - Q 0)) ^ 2 +
          ⟪P -ᵥ Q, R -ᵥ Q⟫ ^ 2 = (dist P Q * dist Q R) ^ 2 := by
        rw [mul_pow, dist_sq_plane, dist_sq_plane, inner_plane]
        simp only [vsub_eq_sub, PiLp.sub_apply]
        ring
      rw [hperp] at hlag; linarith
    have hpyth : dist P Q ^ 2 + dist Q R ^ 2 = dist P R ^ 2 := by
      have hv : P -ᵥ R = (P -ᵥ Q) - (R -ᵥ Q) := by simp [vsub_eq_sub]
      rw [dist_comm Q R, dist_eq_norm_vsub, dist_eq_norm_vsub, dist_eq_norm_vsub,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hv, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (P -ᵥ Q) (R -ᵥ Q), hperp]
      ring
    have hcos : dist P R * Real.cos (∠ Q P R) = dist P Q := by
      have hc := InnerProductGeometry.cos_angle (Q -ᵥ P) (R -ᵥ P)
      rw [← EuclideanGeometry.angle, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
        dist_comm Q P] at hc
      have hinner : ⟪Q -ᵥ P, R -ᵥ P⟫ = dist P Q ^ 2 := by
        have hv : R -ᵥ P = (R -ᵥ Q) + (Q -ᵥ P) := by simp [vsub_eq_sub]
        have hperp' : ⟪Q -ᵥ P, R -ᵥ Q⟫ = 0 := by
          rw [← neg_vsub_eq_vsub_rev P Q, inner_neg_left, hperp, neg_zero]
        rw [hv, inner_add_right, hperp', zero_add, real_inner_self_eq_norm_sq,
          ← dist_eq_norm_vsub, dist_comm Q P]
      rw [hc, hinner, dist_comm R P]
      have hPR_pos : 0 < dist P R := dist_pos.2 hPR_ne
      have hPQ_pos : 0 < dist P Q := dist_pos.2 hPQ_ne
      field_simp [hPR_pos.ne', hPQ_pos.ne']
    have hsin : dist P R * Real.sin (∠ Q P R) = dist Q R := by
      have hsin_nn : 0 ≤ dist P R * Real.sin (∠ Q P R) := mul_nonneg dist_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _))
      rw [← sq_eq_sq₀ hsin_nn dist_nonneg, mul_pow]
      have hsc := Real.sin_sq_add_cos_sq (∠ Q P R)
      have hcos_sq : dist P R ^ 2 * Real.cos (∠ Q P R) ^ 2 = dist P Q ^ 2 := by
        rw [← mul_pow, hcos]
      linear_combination dist P R ^ 2 * hsc - hcos_sq - hpyth
    rw [hdet, ← hcos, ← hsin]
    ring
  have hf1 := h_helper h₁ hperp₁
  have hf2 := h_helper h₂ hperp₂
  rw [hang] at hf1
  have hcos_eq : ∀ {P Q R : Plane} (h : ¬ Collinear ℝ ({P, Q, R} : Set Plane)),
      ⟪P -ᵥ Q, R -ᵥ Q⟫ = 0 → dist P R * Real.cos (∠ Q P R) = dist P Q := by
    intro P Q R h hperp
    have hPQ_ne : P ≠ Q := fun hpq ↦ h (by
      have hset : ({P, Q, R} : Set Plane) = {Q, R} := by ext x; simp [hpq]
      rw [hset]; exact collinear_pair ℝ Q R)
    have hPR_ne : P ≠ R := fun hpr ↦ h (by
      have hset : ({P, Q, R} : Set Plane) = {Q, R} := by ext x; simp [hpr, or_comm]
      rw [hset]; exact collinear_pair ℝ Q R)
    have hc := InnerProductGeometry.cos_angle (Q -ᵥ P) (R -ᵥ P)
    rw [← EuclideanGeometry.angle, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      dist_comm Q P] at hc
    have hinner : ⟪Q -ᵥ P, R -ᵥ P⟫ = dist P Q ^ 2 := by
      have hv : R -ᵥ P = (R -ᵥ Q) + (Q -ᵥ P) := by simp [vsub_eq_sub]
      have hperp' : ⟪Q -ᵥ P, R -ᵥ Q⟫ = 0 := by
        rw [← neg_vsub_eq_vsub_rev P Q, inner_neg_left, hperp, neg_zero]
      rw [hv, inner_add_right, hperp', zero_add, real_inner_self_eq_norm_sq,
        ← dist_eq_norm_vsub, dist_comm Q P]
    rw [hc, hinner, dist_comm R P]
    field_simp [(dist_pos.2 hPR_ne).ne', (dist_pos.2 hPQ_ne).ne']
  have hsin_eq : ∀ {P Q R : Plane} (h : ¬ Collinear ℝ ({P, Q, R} : Set Plane)),
      ⟪P -ᵥ Q, R -ᵥ Q⟫ = 0 → dist P R * Real.sin (∠ Q P R) = dist Q R := by
    intro P Q R h hperp
    have hcos := hcos_eq h hperp
    have hpyth : dist P Q ^ 2 + dist Q R ^ 2 = dist P R ^ 2 := by
      have hv : P -ᵥ R = (P -ᵥ Q) - (R -ᵥ Q) := by simp [vsub_eq_sub]
      rw [dist_comm Q R, dist_eq_norm_vsub, dist_eq_norm_vsub, dist_eq_norm_vsub,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hv, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (P -ᵥ Q) (R -ᵥ Q), hperp]
      ring
    have hsin_nn : 0 ≤ dist P R * Real.sin (∠ Q P R) := mul_nonneg dist_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _))
    rw [← sq_eq_sq₀ hsin_nn dist_nonneg, mul_pow]
    have hsc := Real.sin_sq_add_cos_sq (∠ Q P R)
    have hcos_sq : dist P R ^ 2 * Real.cos (∠ Q P R) ^ 2 = dist P Q ^ 2 := by
      rw [← mul_pow, hcos]
    linear_combination dist P R ^ 2 * hsc - hcos_sq - hpyth
  have hcos1 := hcos_eq h₁ hperp₁
  have hsin1 := hsin_eq h₁ hperp₁
  have hcos2 := hcos_eq h₂ hperp₂
  have hsin2 := hsin_eq h₂ hperp₂
  rw [hang] at hcos1 hsin1
  have hsum1 : dist P₁ Q₁ + dist Q₁ R₁ + dist P₁ R₁ =
      dist P₁ R₁ * (Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1) := by
    rw [← hcos1, ← hsin1]; ring
  have hsum2 : dist P₂ Q₂ + dist Q₂ R₂ + dist P₂ R₂ =
      dist P₂ R₂ * (Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1) := by
    rw [← hcos2, ← hsin2]; ring
  rw [hsum1] at hf1
  rw [hsum2] at hf2
  have hprod_ne : dist P₁ R₁ * dist P₂ R₂ *
      (Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1) ≠ 0 := by
    have hPR1_ne : dist P₁ R₁ ≠ 0 := dist_ne_zero.2 (fun h0 ↦ h₁ (by
      have hset : ({P₁, Q₁, R₁} : Set Plane) = {Q₁, R₁} := by ext x; simp [h0]
      rw [hset]; exact collinear_pair ℝ Q₁ R₁))
    have hPR2_ne : dist P₂ R₂ ≠ 0 := dist_ne_zero.2 (fun h0 ↦ h₂ (by
      have hset : ({P₂, Q₂, R₂} : Set Plane) = {Q₂, R₂} := by ext x; simp [h0]
      rw [hset]; exact collinear_pair ℝ Q₂ R₂))
    have hpos : 0 < dist P₂ Q₂ + dist Q₂ R₂ + dist P₂ R₂ := by
      have hP₂Q₂ : P₂ ≠ Q₂ := fun h0 ↦ h₂ (by
        have hset : ({P₂, Q₂, R₂} : Set Plane) = {Q₂, R₂} := by ext x; simp [h0]
        rw [hset]; exact collinear_pair ℝ Q₂ R₂)
      have := dist_pos.2 hP₂Q₂
      positivity
    rw [hsum2] at hpos
    have hfac_pos : 0 < Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1 :=
      pos_of_mul_pos_right hpos dist_nonneg
    positivity
  apply mul_right_cancel₀ hprod_ne
  calc
    (mkTriangle h₁).inradius * dist P₂ R₂ *
        (dist P₁ R₁ * dist P₂ R₂ * (Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1))
        = ((mkTriangle h₁).inradius *
            (dist P₁ R₁ * (Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1))) *
            dist P₂ R₂ ^ 2 := by ring
    _ = (dist P₁ R₁ ^ 2 * (Real.cos (∠ Q₂ P₂ R₂) * Real.sin (∠ Q₂ P₂ R₂))) *
          dist P₂ R₂ ^ 2 := by rw [hf1]
    _ = (dist P₂ R₂ ^ 2 * (Real.cos (∠ Q₂ P₂ R₂) * Real.sin (∠ Q₂ P₂ R₂))) *
          dist P₁ R₁ ^ 2 := by ring
    _ = ((mkTriangle h₂).inradius *
          (dist P₂ R₂ * (Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1))) *
          dist P₁ R₁ ^ 2 := by rw [hf2]
    _ = (mkTriangle h₂).inradius * dist P₁ R₁ *
          (dist P₁ R₁ * dist P₂ R₂ * (Real.cos (∠ Q₂ P₂ R₂) + Real.sin (∠ Q₂ P₂ R₂) + 1)) := by
        ring

private lemma altitude_foot_perp_left {A B C D : Plane} (h : Sbtw ℝ B D C)
    (hperp : ⟪A -ᵥ D, C -ᵥ B⟫ = 0) : ⟪A -ᵥ D, B -ᵥ D⟫ = 0 := by
  obtain ⟨t, _, ht⟩ := h.wbtw
  have hBD : B -ᵥ D = (-t) • (C -ᵥ B) := by
    rw [← ht, AffineMap.lineMap_apply, ← neg_vsub_eq_vsub_rev, vadd_vsub, neg_smul]
  rw [hBD, real_inner_smul_right, hperp, mul_zero]

private lemma altitude_foot_perp_right {A B C D : Plane} (h : Sbtw ℝ B D C)
    (hperp : ⟪A -ᵥ D, C -ᵥ B⟫ = 0) : ⟪A -ᵥ D, C -ᵥ D⟫ = 0 := by
  obtain ⟨t, _, ht⟩ := h.wbtw
  have hCD : C -ᵥ D = (1 - t) • (C -ᵥ B) := by
    rw [← ht]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    module
  rw [hCD, real_inner_smul_right, hperp, mul_zero]

private lemma altitude_orthocenter_perp_left {A B C D H : Plane}
    (hBDC : Sbtw ℝ B D C) (hDHA : Sbtw ℝ D H A) (hperp : ⟪A -ᵥ D, C -ᵥ B⟫ = 0) :
    ⟪H -ᵥ D, B -ᵥ D⟫ = 0 := by
  obtain ⟨s, _, hs⟩ := hDHA.wbtw
  have hHD : H -ᵥ D = s • (A -ᵥ D) := by rw [← hs, AffineMap.lineMap_apply, vadd_vsub]
  rw [hHD, real_inner_smul_left, altitude_foot_perp_left hBDC hperp, mul_zero]

private lemma altitude_orthocenter_perp_right {A B C D H : Plane}
    (hBDC : Sbtw ℝ B D C) (hDHA : Sbtw ℝ D H A) (hperp : ⟪A -ᵥ D, C -ᵥ B⟫ = 0) :
    ⟪H -ᵥ D, C -ᵥ D⟫ = 0 := by
  obtain ⟨s, _, hs⟩ := hDHA.wbtw
  have hHD : H -ᵥ D = s • (A -ᵥ D) := by rw [← hs, AffineMap.lineMap_apply, vadd_vsub]
  rw [hHD, real_inner_smul_left, altitude_foot_perp_right hBDC hperp, mul_zero]

private lemma inradius_tri_swap23 {X Y Z : Plane}
    (h1 : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    (h2 : ¬ Collinear ℝ ({X, Z, Y} : Set Plane)) :
    (mkTriangle h1).inradius = (mkTriangle h2).inradius := by
  rw [mkTriangle_inradius_eq h1, mkTriangle_inradius_eq h2, dist_comm Y Z, dist_comm X Z,
    dist_comm X Y]
  congr 1
  · have : (X 0 - Z 0) * (Y 1 - Z 1) - (X 1 - Z 1) * (Y 0 - Z 0) =
        -((X 0 - Y 0) * (Z 1 - Y 1) - (X 1 - Y 1) * (Z 0 - Y 0)) := by ring
    rw [this, abs_neg]
  · ring

private lemma inradius_tri_rot123 {X Y Z : Plane}
    (h1 : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    (h2 : ¬ Collinear ℝ ({Y, Z, X} : Set Plane)) :
    (mkTriangle h1).inradius = (mkTriangle h2).inradius := by
  rw [mkTriangle_inradius_eq h1, mkTriangle_inradius_eq h2, dist_comm Z X, dist_comm X Y,
    dist_comm Y Z]
  congr 1
  · have : (X 0 - Z 0) * (Y 1 - Z 1) - (X 1 - Z 1) * (Y 0 - Z 0) =
        (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) := by ring
    rw [this]
  · ring

/-- **Theorem 3.6** (`arXiv:2101.02593v1`, Section 3, `thm:segs-4Hcircles`, Figure
`fig:segs-4Hcircles`): let `H` be the orthocenter of acute `△ABC`. Extend altitudes `AD` and `CF`
to meet the circumcircle at `D'` and `F'`. Let `w₁, w₂` be the inradii of skewed sectors
`BDD'` and `BFF'`, and let `r₁, r₂` be the inradii of `△BDH` and `△BFH`. Then
`w₁ / r₁ = w₂ / r₂`. -/
theorem segsFourHCircles {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let C_circ := t.circumsphere
    let D := altitudeFoot A B C
    let F := altitudeFoot C A B
    let D' := C_circ.secondInter A (D -ᵥ A)
    let F' := C_circ.secondInter C (F -ᵥ C)
    let hD := altitudeFoot_spec hacute
    let hF := altitudeFoot_spec (acuteAngled_perm_cab hacute)
    skewedSectorInradius C_circ B D' D / (mkTriangle hD.2.2.2.2.1).inradius =
      skewedSectorInradius C_circ B F' F / (mkTriangle hF.2.2.2.2.2).inradius := by
  intro t C_circ D F D' F' hD hF
  have hABC_cab : ¬ Collinear ℝ ({C, A, B} : Set Plane) := not_collinear_perm_cab hABC
  have hF_spec := altitudeFoot_spec (acuteAngled_perm_cab hacute)
  dsimp only at hF_spec
  rw [circumsphere_perm_cab hABC, orthocenter_perm_cab hABC] at hF_spec
  have hD_cev := cevian_not_collinear (t.mem_circumsphere 0) (t.mem_circumsphere 1)
    (t.mem_circumsphere 2) hABC hD.1
  have hF_cev := cevian_not_collinear (t.mem_circumsphere 2) (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) hABC_cab hF_spec.1
  have hang_BFC : ∠ B F C = π / 2 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
      real_inner_comm, altitude_foot_perp_right hF_spec.1 hF_spec.2.1, zero_div]
  have hang_BDA : ∠ B D A = π / 2 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
      real_inner_comm, altitude_foot_perp_left hD.1 hD.2.1, zero_div]
  have h4eq := fourCirclesEqualAngles t.circumradius_pos (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) (t.mem_circumsphere 2) hABC hD.1 hF_spec.1
    (by change ∠ B F C = ∠ B D A; rw [hang_BFC, hang_BDA])
  dsimp only at h4eq
  have hr1_eq : (mkTriangle hD.2.2.2.2.1).inradius = (mkTriangle hD_cev.2.2.1).inradius :=
    inradius_BDH_eq_BDD' hD.2.2.2.2.1 hD_cev.2.2.1
      (altitude_orthocenter_perp_left hD.1 hD.2.2.1 hD.2.1) hD.2.2.2.1
  have hr2_congr : (mkTriangle hF.2.2.2.2.2).inradius =
      (mkTriangle hF_spec.2.2.2.2.2).inradius :=
    inradius_mkTriangle_eq_of_eq _ _ (orthocenter_perm_cab hABC)
  have hr2_eq : (mkTriangle hF_spec.2.2.2.2.2).inradius = (mkTriangle hF_cev.2.2.2).inradius :=
    inradius_BDH_eq_BDD' hF_spec.2.2.2.2.2 hF_cev.2.2.2
      (altitude_orthocenter_perp_right hF_spec.1 hF_spec.2.2.1 hF_spec.2.1) hF_spec.2.2.2.1
  rw [hr1_eq, hr2_congr, hr2_eq]
  exact h4eq

private lemma fourHCircles_core {r₁ r₂ r₃ r₄ dAC dCA dBH : ℝ}
    (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hdAC : dAC ≠ 0) (hdBH : dBH ≠ 0) (hdCA : dCA = dAC)
    (hsim1 : r₂ * dCA = r₃ * dBH) (hsim2 : r₁ * dAC = r₄ * dBH) :
    r₁ / r₂ = r₄ / r₃ := by
  rw [div_eq_div_iff hr₂ hr₃]
  apply mul_right_cancel₀ (mul_ne_zero hdAC hdBH)
  calc
    r₁ * r₃ * (dAC * dBH) = (r₁ * dAC) * (r₃ * dBH) := by ring
    _ = (r₄ * dBH) * (r₂ * dCA) := by rw [hsim2, ← hsim1]
    _ = r₄ * r₂ * (dAC * dBH) := by rw [hdCA]; ring

private lemma altitudeFoot_swap_bc (A B C : Plane) :
    altitudeFoot A C B = altitudeFoot A B C := by
  have hnorm : ‖B -ᵥ C‖ = ‖C -ᵥ B‖ := by rw [← neg_vsub_eq_vsub_rev C B, norm_neg]
  simp only [altitudeFoot_def, hnorm]
  have h1 : ⟪A -ᵥ C, B -ᵥ C⟫ = ‖C -ᵥ B‖ ^ 2 - ⟪A -ᵥ B, C -ᵥ B⟫ := by
    have hAC : A -ᵥ C = (A -ᵥ B) - (C -ᵥ B) := by simp [vsub_eq_sub]
    rw [hAC, ← neg_vsub_eq_vsub_rev C B, inner_sub_left, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [h1, sub_div]
  by_cases hCB : C = B
  · simp [hCB]
  · have hne : ‖C -ᵥ B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (vsub_ne_zero.2 hCB))
    rw [div_self hne]
    simp only [vadd_eq_add, vsub_eq_sub, sub_smul, one_smul, ← neg_sub C B, smul_neg]
    abel

private lemma midpoint_perp_dist_and_angle {B F H F' : Plane}
    (hmid : F = midpoint ℝ H F') (hperp : ⟪B -ᵥ F, H -ᵥ F⟫ = 0) :
    ⟪B -ᵥ F, F' -ᵥ F⟫ = 0 ∧ dist B F' = dist B H ∧ ∠ F B F' = ∠ F B H := by
  have hF'F : F' -ᵥ F = -(H -ᵥ F) := by
    rw [hmid, midpoint_eq_smul_add]
    simp only [vsub_eq_sub, invOf_eq_inv]
    module
  have hperp' : ⟪B -ᵥ F, F' -ᵥ F⟫ = 0 := by
    rw [hF'F, inner_neg_right, hperp, neg_zero]
  have hdist : dist B F' = dist B H := by
    have hBF' : B -ᵥ F' = (B -ᵥ F) - (F' -ᵥ F) := by simp [vsub_eq_sub]
    have hBH : B -ᵥ H = (B -ᵥ F) - (H -ᵥ F) := by simp [vsub_eq_sub]
    have hsq1 : ‖B -ᵥ F'‖ ^ 2 = ‖B -ᵥ F‖ ^ 2 + ‖H -ᵥ F‖ ^ 2 := by
      rw [hBF', norm_sub_sq_real, hperp', hF'F, norm_neg]; ring
    have hsq2 : ‖B -ᵥ H‖ ^ 2 = ‖B -ᵥ F‖ ^ 2 + ‖H -ᵥ F‖ ^ 2 := by
      rw [hBH, norm_sub_sq_real, hperp]; ring
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub]
    nlinarith [norm_nonneg (B -ᵥ F'), norm_nonneg (B -ᵥ H)]
  have hang : ∠ F B F' = ∠ F B H := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
      InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
      ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      dist_comm F' B, dist_comm H B, hdist]
    have h1 : ⟪F -ᵥ B, F' -ᵥ B⟫ = ⟪F -ᵥ B, (F -ᵥ B) + (F' -ᵥ F)⟫ := by
      congr 1; simp [vsub_eq_sub]
    have h2 : ⟪F -ᵥ B, H -ᵥ B⟫ = ⟪F -ᵥ B, (F -ᵥ B) + (H -ᵥ F)⟫ := by
      congr 1; simp [vsub_eq_sub]
    have hp1 : ⟪F -ᵥ B, F' -ᵥ F⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev B F, inner_neg_left, hperp', neg_zero]
    have hp2 : ⟪F -ᵥ B, H -ᵥ F⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev B F, inner_neg_left, hperp, neg_zero]
    rw [h1, h2, inner_add_right, inner_add_right, hp1, hp2]
  exact ⟨hperp', hdist, hang⟩

private lemma altitudeFoot_spec_with {A B C H : Plane} {C_circ : Sphere Plane}
    {hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (hacute : (mkTriangle hABC).AcuteAngled)
    (hC : (mkTriangle hABC).circumsphere = C_circ)
    (hH : (mkTriangle hABC).orthocenter = H) :
    let D := altitudeFoot A B C
    Sbtw ℝ B D C ∧ ⟪A -ᵥ D, C -ᵥ B⟫ = 0 ∧ Sbtw ℝ D H A ∧
      D = midpoint ℝ H (C_circ.secondInter A (D -ᵥ A)) ∧
      ¬ Collinear ℝ ({B, D, H} : Set Plane) ∧
      ¬ Collinear ℝ ({C, D, H} : Set Plane) := by
  have h := altitudeFoot_spec hacute
  refine ⟨h.1, h.2.1, hH ▸ h.2.2.1, hH ▸ hC ▸ h.2.2.2.1, hH ▸ h.2.2.2.2.1, hH ▸ h.2.2.2.2.2⟩

private lemma altitude_angle_with_orthocenter {A B C H : Plane}
    {hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (hacute : (mkTriangle hABC).AcuteAngled)
    (hH : (mkTriangle hABC).orthocenter = H) :
    ∠ (altitudeFoot C A B) B H = π / 2 - ∠ B A C ∧
      ∠ (altitudeFoot C A B) C A = π / 2 - ∠ B A C := by
  have h := altitude_angle_eq_pi_div_two_sub hacute
  exact ⟨hH ▸ h.1, h.2⟩

/-- **Lemma 3.1** (`arXiv:2101.02593v1`, Section 3, `lemma:4Hcircles`, Figure `fig:4Hcircles`):
let `H` be the orthocenter of acute `△ABC`, and let `AD` and `CF` be altitudes (`D` on `BC`,
`F` on `AB`). Let `r₁, r₂, r₃, r₄` be the inradii of `△BHD, △BHF, △CAF, △ACD`, respectively.
Then `r₁ / r₂ = r₄ / r₃`. -/
theorem fourHCircles {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let hD := altitudeFoot_spec hacute
    let hF := altitudeFoot_spec (acuteAngled_perm_cab hacute)
    let hD_cev := cevian_not_collinear (t.mem_circumsphere 0) (t.mem_circumsphere 1)
      (t.mem_circumsphere 2) hABC hD.1
    let hF_cev := cevian_not_collinear (t.mem_circumsphere 2) (t.mem_circumsphere 0)
      (t.mem_circumsphere 1) (not_collinear_perm_cab hABC) hF.1
    (mkTriangle hD.2.2.2.2.1).inradius / (mkTriangle hF.2.2.2.2.2).inradius =
      (mkTriangle hD_cev.2.1).inradius / (mkTriangle hF_cev.1).inradius := by
  intro t hD hF hD_cev hF_cev
  let D := altitudeFoot A B C
  let F := altitudeFoot C A B
  have hH_cab : (mkTriangle (not_collinear_perm_cab hABC)).orthocenter = t.orthocenter :=
    orthocenter_perm_cab hABC
  have hF_spec := altitudeFoot_spec_with (acuteAngled_perm_cab hacute)
    (circumsphere_perm_cab hABC) hH_cab
  have hang_F := altitude_angle_with_orthocenter hacute rfl
  have hang_D := altitude_angle_with_orthocenter
    (acuteAngled_swap_bc (acuteAngled_perm_cab hacute))
    ((orthocenter_swap_bc (not_collinear_perm_cab hABC)).trans hH_cab)
  have hF_perp : ⟪t.orthocenter -ᵥ F, B -ᵥ F⟫ = 0 :=
    altitude_orthocenter_perp_right hF_spec.1 hF_spec.2.2.1 hF_spec.2.1
  have hD_perp : ⟪t.orthocenter -ᵥ D, B -ᵥ D⟫ = 0 :=
    altitude_orthocenter_perp_left hD.1 hD.2.2.1 hD.2.1
  have hBDD_nc := not_collinear_swap_bc hD_cev.2.2.1
  have hBFF_nc := not_collinear_swap_bc hF_cev.2.2.2
  have hr1_eq : (mkTriangle hD.2.2.2.2.1).inradius = (mkTriangle hBDD_nc).inradius :=
    (inradius_BDH_eq_BDD' hD.2.2.2.2.1 hD_cev.2.2.1 hD_perp hD.2.2.2.1).trans
      (inradius_tri_swap23 _ _)
  have hr2_eq : (mkTriangle hF.2.2.2.2.2).inradius = (mkTriangle hBFF_nc).inradius :=
    ((inradius_mkTriangle_eq_of_eq hF.2.2.2.2.2 hF_spec.2.2.2.2.2 hH_cab).trans
      (inradius_BDH_eq_BDD' hF_spec.2.2.2.2.2 hF_cev.2.2.2 hF_perp hF_spec.2.2.2.1)).trans
      (inradius_tri_swap23 _ _)
  obtain ⟨hF'_perp, hBF'_dist, hFBF'_ang⟩ := midpoint_perp_dist_and_angle hF_spec.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ F) (B -ᵥ F)).trans hF_perp)
  obtain ⟨hD'_perp, hBD'_dist, hDBD'_ang⟩ := midpoint_perp_dist_and_angle hD.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ D) (B -ᵥ D)).trans hD_perp)
  have hsim1 : (mkTriangle hBFF_nc).inradius * dist C A =
      (mkTriangle hF_cev.1).inradius * dist B t.orthocenter :=
    (right_triangle_inradius_mul_hyp hBFF_nc hF_cev.1
      hF'_perp (altitude_foot_perp_left hF_spec.1 hF_spec.2.1)
      (hFBF'_ang.trans (hang_F.1.trans hang_F.2.symm))).trans
      (congrArg ((mkTriangle hF_cev.1).inradius * ·) hBF'_dist)
  have hsim2 : (mkTriangle hBDD_nc).inradius * dist A C =
      (mkTriangle hD_cev.2.1).inradius * dist B t.orthocenter :=
    (right_triangle_inradius_mul_hyp hBDD_nc hD_cev.2.1
      hD'_perp (altitude_foot_perp_right hD.1 hD.2.1)
      (hDBD'_ang.trans ((altitudeFoot_swap_bc A B C ▸ hang_D.1).trans
        (altitudeFoot_swap_bc A B C ▸ hang_D.2).symm))).trans
      (congrArg ((mkTriangle hD_cev.2.1).inradius * ·) hBD'_dist)
  have hAC_ne : A ≠ C := fun hAC ↦ hABC (by
    have hset : ({A, B, C} : Set Plane) = {B, C} := by ext x; simp [hAC, or_comm]
    rw [hset]; exact collinear_pair ℝ B C)
  have hBH_ne : B ≠ t.orthocenter := fun hBH ↦ hD.2.2.2.2.1 (by
    have hset : ({B, D, t.orthocenter} : Set Plane) = {D, t.orthocenter} := by
      ext x; simp [hBH, or_comm]
    rw [hset]; exact collinear_pair ℝ D t.orthocenter)
  refine (congrArg₂ (· / ·) hr1_eq hr2_eq).trans ?_
  exact @fourHCircles_core
    (mkTriangle hBDD_nc).inradius
    (mkTriangle hBFF_nc).inradius
    (mkTriangle hF_cev.1).inradius
    (mkTriangle hD_cev.2.1).inradius
    (dist A C) (dist C A) (dist B t.orthocenter)
    (Affine.Simplex.inradius_pos (mkTriangle hBFF_nc)).ne'
    (Affine.Simplex.inradius_pos (mkTriangle hF_cev.1)).ne'
    (dist_ne_zero.2 hAC_ne)
    (dist_ne_zero.2 hBH_ne)
    (dist_comm C A) hsim1 hsim2

/-- **Corollary 3.1** (`arXiv:2101.02593v1`, Section 3, `cor:segs-4H`, Figure `fig:segs-4H`):
let `H` be the orthocenter of acute `△ABC`. Extend altitudes `AD` and `CF` to meet the
circumcircle at `D'` and `F'`. Let `w₁, w₂` be the inradii of skewed sectors `BDD'` and `BFF'`,
and let `r₃, r₄` be the inradii of `△AFC` and `△ADC`. Then `w₁ / w₂ = r₄ / r₃`. -/
theorem corSegsFourH {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let C_circ := t.circumsphere
    let D := altitudeFoot A B C
    let F := altitudeFoot C A B
    let D' := C_circ.secondInter A (D -ᵥ A)
    let F' := C_circ.secondInter C (F -ᵥ C)
    let hD := altitudeFoot_spec hacute
    let hF := altitudeFoot_spec (acuteAngled_perm_cab hacute)
    let hD_cev := cevian_not_collinear (t.mem_circumsphere 0) (t.mem_circumsphere 1)
      (t.mem_circumsphere 2) hABC hD.1
    let hF_cev := cevian_not_collinear (t.mem_circumsphere 2) (t.mem_circumsphere 0)
      (t.mem_circumsphere 1) (not_collinear_perm_cab hABC) hF.1
    skewedSectorInradius C_circ B D' D / skewedSectorInradius C_circ B F' F =
      (mkTriangle hD_cev.2.1).inradius / (mkTriangle hF_cev.1).inradius := by
  intro t C_circ D F D' F' hD hF hD_cev hF_cev
  have h36 := segsFourHCircles hABC hacute
  have h31 := fourHCircles hABC hacute
  dsimp only at h36 h31
  have hr1_ne : (mkTriangle hD.2.2.2.2.1).inradius ≠ 0 :=
    (Affine.Simplex.inradius_pos (mkTriangle hD.2.2.2.2.1)).ne'
  have hr2_ne : (mkTriangle hF.2.2.2.2.2).inradius ≠ 0 :=
    (Affine.Simplex.inradius_pos (mkTriangle hF.2.2.2.2.2)).ne'
  have hw2_ne : skewedSectorInradius C_circ B F' F ≠ 0 := by
    have hF_spec := altitudeFoot_spec (acuteAngled_perm_cab hacute)
    dsimp only at hF_spec
    rw [circumsphere_perm_cab hABC] at hF_spec
    have hF_in := dist_lt_of_sbtw_sphere (t.mem_circumsphere 0) (t.mem_circumsphere 1) hF_spec.1
    obtain ⟨_, hF'_mem⟩ := secondInter_sbtw_of_dist_lt (t.mem_circumsphere 2) hF_in
    exact (skewedSectorInradius_pos
      ⟨t.circumradius_pos, t.mem_circumsphere 1, hF'_mem, hF_in.le, hF_cev.2.2.2⟩).ne'
  rw [div_eq_div_iff hr1_ne hr2_ne] at h36
  rw [← h31, div_eq_div_iff hw2_ne hr2_ne, mul_comm (mkTriangle hD.2.2.2.2.1).inradius]
  exact h36

private lemma segsFourHCircles_inst {A B C H : Plane} {C_circ : Sphere Plane}
    {hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)}
    (hacute : (mkTriangle hABC).AcuteAngled)
    (hC : (mkTriangle hABC).circumsphere = C_circ)
    (hH : (mkTriangle hABC).orthocenter = H)
    (hBDH : ¬ Collinear ℝ ({B, altitudeFoot A B C, H} : Set Plane))
    (hBFH : ¬ Collinear ℝ ({B, altitudeFoot C A B, H} : Set Plane)) :
    skewedSectorInradius C_circ B (C_circ.secondInter A (altitudeFoot A B C -ᵥ A))
        (altitudeFoot A B C) / (mkTriangle hBDH).inradius =
      skewedSectorInradius C_circ B (C_circ.secondInter C (altitudeFoot C A B -ᵥ C))
        (altitudeFoot C A B) / (mkTriangle hBFH).inradius := by
  subst hC hH
  have h := segsFourHCircles hABC hacute
  dsimp only at h
  refine (congrArg₂ (· / ·) rfl (inradius_mkTriangle_eq_of_eq _ _ rfl)).trans (h.trans ?_)
  exact congrArg₂ (· / ·) rfl (inradius_mkTriangle_eq_of_eq _ _ (orthocenter_perm_cab hABC))

private lemma segsH_core {w₁ w₂ w₃ w₄ w₅ w₆ r₁ r₂ r₃ r₄ r₅ r₆ dA dB dC : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hr₄ : r₄ ≠ 0) (hr₅ : r₅ ≠ 0) (hr₆ : r₆ ≠ 0)
    (hdA : dA ≠ 0) (hdB : dB ≠ 0) (hdC : dC ≠ 0)
    (h36_B : w₁ / r₁ = w₆ / r₆) (h36_C : w₃ / r₃ = w₂ / r₂) (h36_A : w₅ / r₅ = w₄ / r₄)
    (hsim_14 : r₁ * dA = r₄ * dB) (hsim_36 : r₃ * dB = r₆ * dC) (hsim_52 : r₅ * dC = r₂ * dA) :
    w₁ * w₃ * w₅ = w₂ * w₄ * w₆ := by
  rw [div_eq_div_iff hr₁ hr₆] at h36_B
  rw [div_eq_div_iff hr₃ hr₂] at h36_C
  rw [div_eq_div_iff hr₅ hr₄] at h36_A
  have hr_prod : r₁ * r₃ * r₅ = r₂ * r₄ * r₆ := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hdA hdB) hdC)
    calc
      r₁ * r₃ * r₅ * (dA * dB * dC) = (r₁ * dA) * (r₃ * dB) * (r₅ * dC) := by ring
      _ = (r₄ * dB) * (r₆ * dC) * (r₂ * dA) := by rw [hsim_14, hsim_36, hsim_52]
      _ = r₂ * r₄ * r₆ * (dA * dB * dC) := by ring
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hr₆ hr₂) hr₄)
  calc
    w₁ * w₃ * w₅ * (r₆ * r₂ * r₄) = (w₁ * r₆) * (w₃ * r₂) * (w₅ * r₄) := by ring
    _ = (w₆ * r₁) * (w₂ * r₃) * (w₄ * r₅) := by rw [h36_B, h36_C, h36_A]
    _ = w₂ * w₄ * w₆ * (r₁ * r₃ * r₅) := by ring
    _ = w₂ * w₄ * w₆ * (r₆ * r₂ * r₄) := by rw [hr_prod]; ring

/-- **Theorem 5.3** (`arXiv:2101.02593v1`, Section 5, `thm:segs-H`, Figure `fig:segs-H`):
let `H` be the orthocenter of acute `△ABC`. Extending the altitudes `AD, BE, CF` to meet the
circumcircle at `D', E', F'` forms six skewed sectors `BDD', CDD', CEE', AEE', AFF', BFF'` with
incircles `W₁(w₁), …, W₆(w₆)`. Then `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`. -/
theorem segsH {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let C_circ := t.circumsphere
    let D := altitudeFoot A B C
    let E := altitudeFoot B C A
    let F := altitudeFoot C A B
    let D' := C_circ.secondInter A (D -ᵥ A)
    let E' := C_circ.secondInter B (E -ᵥ B)
    let F' := C_circ.secondInter C (F -ᵥ C)
    skewedSectorInradius C_circ B D' D * skewedSectorInradius C_circ C E' E *
        skewedSectorInradius C_circ A F' F =
      skewedSectorInradius C_circ C D' D * skewedSectorInradius C_circ A E' E *
        skewedSectorInradius C_circ B F' F := by
  intro t C_circ D E F D' E' F'
  have hABC_bca := not_collinear_perm_bca hABC
  have hABC_cab := not_collinear_perm_cab hABC
  have ha_bca := acuteAngled_perm_bca hacute
  have ha_cab := acuteAngled_perm_cab hacute
  have hC_bca : (mkTriangle hABC_bca).circumsphere = C_circ := circumsphere_perm_bca hABC
  have hC_cab : (mkTriangle hABC_cab).circumsphere = C_circ := circumsphere_perm_cab hABC
  have hH_bca : (mkTriangle hABC_bca).orthocenter = t.orthocenter := orthocenter_perm_bca hABC
  have hH_cab : (mkTriangle hABC_cab).orthocenter = t.orthocenter := orthocenter_perm_cab hABC
  have hD := altitudeFoot_spec hacute
  have hE := altitudeFoot_spec_with ha_bca hC_bca hH_bca
  have hF := altitudeFoot_spec_with ha_cab hC_cab hH_cab
  have hD_cev := cevian_not_collinear (t.mem_circumsphere 0) (t.mem_circumsphere 1)
    (t.mem_circumsphere 2) hABC hD.1
  have hE_cev := cevian_not_collinear (t.mem_circumsphere 1) (t.mem_circumsphere 2)
    (t.mem_circumsphere 0) hABC_bca hE.1
  have hF_cev := cevian_not_collinear (t.mem_circumsphere 2) (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) hABC_cab hF.1
  have hp1 : ⟪t.orthocenter -ᵥ D, B -ᵥ D⟫ = 0 :=
    altitude_orthocenter_perp_left hD.1 hD.2.2.1 hD.2.1
  have hp2 : ⟪t.orthocenter -ᵥ E, A -ᵥ E⟫ = 0 :=
    altitude_orthocenter_perp_right hE.1 hE.2.2.1 hE.2.1
  have hp3 : ⟪t.orthocenter -ᵥ E, C -ᵥ E⟫ = 0 :=
    altitude_orthocenter_perp_left hE.1 hE.2.2.1 hE.2.1
  have hp4 : ⟪t.orthocenter -ᵥ F, B -ᵥ F⟫ = 0 :=
    altitude_orthocenter_perp_right hF.1 hF.2.2.1 hF.2.1
  have hp5 : ⟪t.orthocenter -ᵥ F, A -ᵥ F⟫ = 0 :=
    altitude_orthocenter_perp_left hF.1 hF.2.2.1 hF.2.1
  have hp6 : ⟪t.orthocenter -ᵥ D, C -ᵥ D⟫ = 0 :=
    altitude_orthocenter_perp_right hD.1 hD.2.2.1 hD.2.1
  have hBDD_nc := not_collinear_swap_bc hD_cev.2.2.1
  have hCDD_nc := not_collinear_swap_bc hD_cev.2.2.2
  have hCEE_nc := not_collinear_swap_bc hE_cev.2.2.1
  have hAEE_nc := not_collinear_swap_bc hE_cev.2.2.2
  have hAFF_nc := not_collinear_swap_bc hF_cev.2.2.1
  have hBFF_nc := not_collinear_swap_bc hF_cev.2.2.2
  have hr1_eq : (mkTriangle hD.2.2.2.2.1).inradius = (mkTriangle hBDD_nc).inradius :=
    (inradius_BDH_eq_BDD' hD.2.2.2.2.1 hD_cev.2.2.1 hp1 hD.2.2.2.1).trans
      (inradius_tri_swap23 _ _)
  have hr2_eq : (mkTriangle hD.2.2.2.2.2).inradius = (mkTriangle hCDD_nc).inradius :=
    (inradius_BDH_eq_BDD' hD.2.2.2.2.2 hD_cev.2.2.2 hp6 hD.2.2.2.1).trans
      (inradius_tri_swap23 _ _)
  have hr3_eq : (mkTriangle hE.2.2.2.2.1).inradius = (mkTriangle hCEE_nc).inradius :=
    (inradius_BDH_eq_BDD' hE.2.2.2.2.1 hE_cev.2.2.1 hp3 hE.2.2.2.1).trans
      (inradius_tri_swap23 _ _)
  have hr4_eq : (mkTriangle hE.2.2.2.2.2).inradius = (mkTriangle hAEE_nc).inradius :=
    (inradius_BDH_eq_BDD' hE.2.2.2.2.2 hE_cev.2.2.2 hp2 hE.2.2.2.1).trans
      (inradius_tri_swap23 _ _)
  have hr5_eq : (mkTriangle hF.2.2.2.2.1).inradius = (mkTriangle hAFF_nc).inradius :=
    (inradius_BDH_eq_BDD' hF.2.2.2.2.1 hF_cev.2.2.1 hp5 hF.2.2.2.1).trans
      (inradius_tri_swap23 _ _)
  have hr6_eq : (mkTriangle hF.2.2.2.2.2).inradius = (mkTriangle hBFF_nc).inradius :=
    (inradius_BDH_eq_BDD' hF.2.2.2.2.2 hF_cev.2.2.2 hp4 hF.2.2.2.1).trans
      (inradius_tri_swap23 _ _)
  have h36_B : skewedSectorInradius C_circ B D' D / (mkTriangle hBDD_nc).inradius =
      skewedSectorInradius C_circ B F' F / (mkTriangle hBFF_nc).inradius :=
    (congrArg₂ (· / ·) rfl hr1_eq.symm).trans
      ((segsFourHCircles_inst hacute rfl rfl hD.2.2.2.2.1 hF.2.2.2.2.2).trans
        (congrArg₂ (· / ·) rfl hr6_eq))
  have h36_C : skewedSectorInradius C_circ C E' E / (mkTriangle hCEE_nc).inradius =
      skewedSectorInradius C_circ C D' D / (mkTriangle hCDD_nc).inradius :=
    (congrArg₂ (· / ·) rfl hr3_eq.symm).trans
      ((segsFourHCircles_inst ha_bca hC_bca hH_bca hE.2.2.2.2.1 hD.2.2.2.2.2).trans
        (congrArg₂ (· / ·) rfl hr2_eq))
  have h36_A : skewedSectorInradius C_circ A F' F / (mkTriangle hAFF_nc).inradius =
      skewedSectorInradius C_circ A E' E / (mkTriangle hAEE_nc).inradius :=
    (congrArg₂ (· / ·) rfl hr5_eq.symm).trans
      ((segsFourHCircles_inst ha_cab hC_cab hH_cab hF.2.2.2.2.1 hE.2.2.2.2.2).trans
        (congrArg₂ (· / ·) rfl hr4_eq))
  have hang_FBH := altitude_angle_with_orthocenter hacute rfl
  have hang_DCH := altitude_angle_with_orthocenter ha_bca hH_bca
  have hang_EAH := altitude_angle_with_orthocenter ha_cab hH_cab
  have hang_DBH := altitude_angle_with_orthocenter
    (acuteAngled_swap_bc ha_cab) ((orthocenter_swap_bc hABC_cab).trans hH_cab)
  have hang_ECH := altitude_angle_with_orthocenter
    (acuteAngled_swap_bc hacute) (orthocenter_swap_bc hABC)
  have hang_FAH := altitude_angle_with_orthocenter
    (acuteAngled_swap_bc ha_bca) ((orthocenter_swap_bc hABC_bca).trans hH_bca)
  obtain ⟨hp1', hd1', ha1'⟩ := midpoint_perp_dist_and_angle hD.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ D) (B -ᵥ D)).trans hp1)
  obtain ⟨hp2', hd2', ha2'⟩ := midpoint_perp_dist_and_angle hE.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ E) (A -ᵥ E)).trans hp2)
  obtain ⟨hp3', hd3', ha3'⟩ := midpoint_perp_dist_and_angle hE.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ E) (C -ᵥ E)).trans hp3)
  obtain ⟨hp4', hd4', ha4'⟩ := midpoint_perp_dist_and_angle hF.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ F) (B -ᵥ F)).trans hp4)
  obtain ⟨hp5', hd5', ha5'⟩ := midpoint_perp_dist_and_angle hF.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ F) (A -ᵥ F)).trans hp5)
  obtain ⟨hp6', hd6', ha6'⟩ := midpoint_perp_dist_and_angle hD.2.2.2.1
    ((real_inner_comm (t.orthocenter -ᵥ D) (C -ᵥ D)).trans hp6)
  have hsim_14 : (mkTriangle hBDD_nc).inradius * dist A t.orthocenter =
      (mkTriangle hAEE_nc).inradius * dist B t.orthocenter :=
    ((congrArg ((mkTriangle hBDD_nc).inradius * ·) hd2'.symm).trans
      (right_triangle_inradius_mul_hyp hBDD_nc hAEE_nc hp1' hp2'
        (ha1'.trans ((altitudeFoot_swap_bc A B C ▸ hang_DBH.1).trans
          ((congrArg (π / 2 - ·) (angle_comm B C A)).trans
            (hang_EAH.1.symm.trans ha2'.symm)))))).trans
      (congrArg ((mkTriangle hAEE_nc).inradius * ·) hd1')
  have hsim_36 : (mkTriangle hCEE_nc).inradius * dist B t.orthocenter =
      (mkTriangle hBFF_nc).inradius * dist C t.orthocenter :=
    ((congrArg ((mkTriangle hCEE_nc).inradius * ·) hd4'.symm).trans
      (right_triangle_inradius_mul_hyp hCEE_nc hBFF_nc hp3' hp4'
        (ha3'.trans ((altitudeFoot_swap_bc B C A ▸ hang_ECH.1).trans
          ((congrArg (π / 2 - ·) (angle_comm C A B)).trans
            (hang_FBH.1.symm.trans ha4'.symm)))))).trans
      (congrArg ((mkTriangle hBFF_nc).inradius * ·) hd3')
  have hsim_52 : (mkTriangle hAFF_nc).inradius * dist C t.orthocenter =
      (mkTriangle hCDD_nc).inradius * dist A t.orthocenter :=
    ((congrArg ((mkTriangle hAFF_nc).inradius * ·) hd6'.symm).trans
      (right_triangle_inradius_mul_hyp hAFF_nc hCDD_nc hp5' hp6'
        (ha5'.trans ((altitudeFoot_swap_bc C A B ▸ hang_FAH.1).trans
          ((congrArg (π / 2 - ·) (angle_comm A B C)).trans
            (hang_DCH.1.symm.trans ha6'.symm)))))).trans
      (congrArg ((mkTriangle hCDD_nc).inradius * ·) hd5')
  exact @segsH_core
    (skewedSectorInradius C_circ B D' D)
    (skewedSectorInradius C_circ C D' D)
    (skewedSectorInradius C_circ C E' E)
    (skewedSectorInradius C_circ A E' E)
    (skewedSectorInradius C_circ A F' F)
    (skewedSectorInradius C_circ B F' F)
    (mkTriangle hBDD_nc).inradius
    (mkTriangle hCDD_nc).inradius
    (mkTriangle hCEE_nc).inradius
    (mkTriangle hAEE_nc).inradius
    (mkTriangle hAFF_nc).inradius
    (mkTriangle hBFF_nc).inradius
    (dist A t.orthocenter) (dist B t.orthocenter) (dist C t.orthocenter)
    (Affine.Simplex.inradius_pos (mkTriangle hBDD_nc)).ne'
    (Affine.Simplex.inradius_pos (mkTriangle hCDD_nc)).ne'
    (Affine.Simplex.inradius_pos (mkTriangle hCEE_nc)).ne'
    (Affine.Simplex.inradius_pos (mkTriangle hAEE_nc)).ne'
    (Affine.Simplex.inradius_pos (mkTriangle hAFF_nc)).ne'
    (Affine.Simplex.inradius_pos (mkTriangle hBFF_nc)).ne'
    (dist_ne_zero.2 hD.2.2.1.ne_right.symm)
    (dist_ne_zero.2 hE.2.2.1.ne_right.symm)
    (dist_ne_zero.2 hF.2.2.1.ne_right.symm)
    h36_B h36_C h36_A hsim_14 hsim_36 hsim_52

/-- **Theorem 5.5** (`arXiv:2101.02593v1`, Section 5, `thm:side-H2`, Figures
`fig:sideTriangles`, `fig:side-H2`): let `H` be the orthocenter of acute `△ABC`, and let
`AD, BE, CF` be the altitudes dividing `△ABC` into six side triangles `S₁, …, S₆`. Let
`W₁(w₁), …, W₆(w₆)` be the incircles of the skewed sectors `ADB, ADC, BEC, BEA, CFA, CFB`
associated with `S₁, …, S₆`. Then `w₁ * w₃ * w₅ = w₂ * w₄ * w₆`. -/
theorem sideH2 {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hacute : (mkTriangle hABC).AcuteAngled) :
    let t := mkTriangle hABC
    let C_circ := t.circumsphere
    let D := altitudeFoot A B C
    let E := altitudeFoot B C A
    let F := altitudeFoot C A B
    skewedSectorInradius C_circ A B D * skewedSectorInradius C_circ B C E *
        skewedSectorInradius C_circ C A F =
      skewedSectorInradius C_circ A C D * skewedSectorInradius C_circ B A E *
        skewedSectorInradius C_circ C B F := by
  intro t C_circ D E F
  have hABC_bca := not_collinear_perm_bca hABC
  have hABC_cab := not_collinear_perm_cab hABC
  have ha_bca := acuteAngled_perm_bca hacute
  have ha_cab := acuteAngled_perm_cab hacute
  have hD := altitudeFoot_spec hacute
  have hE := altitudeFoot_spec ha_bca
  have hF := altitudeFoot_spec ha_cab
  dsimp only at hD hE hF
  rw [circumsphere_perm_bca hABC] at hE
  rw [circumsphere_perm_cab hABC] at hF
  have hD_cev := cevian_not_collinear (t.mem_circumsphere 0) (t.mem_circumsphere 1)
    (t.mem_circumsphere 2) hABC hD.1
  have hE_cev := cevian_not_collinear (t.mem_circumsphere 1) (t.mem_circumsphere 2)
    (t.mem_circumsphere 0) hABC_bca hE.1
  have hF_cev := cevian_not_collinear (t.mem_circumsphere 2) (t.mem_circumsphere 0)
    (t.mem_circumsphere 1) hABC_cab hF.1
  have hcor_B : skewedSectorInradius C_circ B (C_circ.secondInter A (D -ᵥ A)) D /
      skewedSectorInradius C_circ B (C_circ.secondInter C (F -ᵥ C)) F =
      (mkTriangle hD_cev.2.1).inradius / (mkTriangle hF_cev.1).inradius :=
    corSegsFourH hABC hacute
  have hcor_C : skewedSectorInradius C_circ C (C_circ.secondInter B (E -ᵥ B)) E /
      skewedSectorInradius C_circ C (C_circ.secondInter A (D -ᵥ A)) D =
      (mkTriangle hE_cev.2.1).inradius / (mkTriangle hD_cev.1).inradius := by
    have h := corSegsFourH hABC_bca ha_bca
    dsimp only at h
    refine Eq.trans ?_ (Eq.trans h ?_)
    · congr 1 <;> rw [circumsphere_perm_bca hABC]
    · rfl
  have hcor_A : skewedSectorInradius C_circ A (C_circ.secondInter C (F -ᵥ C)) F /
      skewedSectorInradius C_circ A (C_circ.secondInter B (E -ᵥ B)) E =
      (mkTriangle hF_cev.2.1).inradius / (mkTriangle hE_cev.1).inradius := by
    have h := corSegsFourH hABC_cab ha_cab
    dsimp only at h
    refine Eq.trans ?_ (Eq.trans h ?_)
    · congr 1 <;> rw [circumsphere_perm_cab hABC]
    · rfl
  have h53 := segsH hABC hacute
  dsimp only at h53
  set u₁ := skewedSectorInradius C_circ B (C_circ.secondInter A (D -ᵥ A)) D
  set u₂ := skewedSectorInradius C_circ C (C_circ.secondInter A (D -ᵥ A)) D
  set u₃ := skewedSectorInradius C_circ C (C_circ.secondInter B (E -ᵥ B)) E
  set u₄ := skewedSectorInradius C_circ A (C_circ.secondInter B (E -ᵥ B)) E
  set u₅ := skewedSectorInradius C_circ A (C_circ.secondInter C (F -ᵥ C)) F
  set u₆ := skewedSectorInradius C_circ B (C_circ.secondInter C (F -ᵥ C)) F
  have hu_pos : ∀ {X Y P : Plane},
      IsSkewedSector C_circ X Y P → skewedSectorInradius C_circ X Y P ≠ 0 :=
    fun hs ↦ (skewedSectorInradius_pos hs).ne'
  have hD_in := dist_lt_of_sbtw_sphere (t.mem_circumsphere 1) (t.mem_circumsphere 2) hD.1
  have hE_in := dist_lt_of_sbtw_sphere (t.mem_circumsphere 2) (t.mem_circumsphere 0) hE.1
  have hF_in := dist_lt_of_sbtw_sphere (t.mem_circumsphere 0) (t.mem_circumsphere 1) hF.1
  obtain ⟨_, hD'_mem⟩ := secondInter_sbtw_of_dist_lt (t.mem_circumsphere 0) hD_in
  obtain ⟨_, hE'_mem⟩ := secondInter_sbtw_of_dist_lt (t.mem_circumsphere 1) hE_in
  obtain ⟨_, hF'_mem⟩ := secondInter_sbtw_of_dist_lt (t.mem_circumsphere 2) hF_in
  have hu₁_ne : u₁ ≠ 0 :=
    hu_pos ⟨t.circumradius_pos, t.mem_circumsphere 1, hD'_mem, hD_in.le, hD_cev.2.2.1⟩
  have hu₂_ne : u₂ ≠ 0 :=
    hu_pos ⟨t.circumradius_pos, t.mem_circumsphere 2, hD'_mem, hD_in.le, hD_cev.2.2.2⟩
  have hu₃_ne : u₃ ≠ 0 :=
    hu_pos ⟨t.circumradius_pos, t.mem_circumsphere 2, hE'_mem, hE_in.le, hE_cev.2.2.1⟩
  have hu₄_ne : u₄ ≠ 0 :=
    hu_pos ⟨t.circumradius_pos, t.mem_circumsphere 0, hE'_mem, hE_in.le, hE_cev.2.2.2⟩
  have hu₅_ne : u₅ ≠ 0 :=
    hu_pos ⟨t.circumradius_pos, t.mem_circumsphere 0, hF'_mem, hF_in.le, hF_cev.2.2.1⟩
  have hu₆_ne : u₆ ≠ 0 :=
    hu_pos ⟨t.circumradius_pos, t.mem_circumsphere 1, hF'_mem, hF_in.le, hF_cev.2.2.2⟩
  have hr_ACD_ne : (mkTriangle hD_cev.2.1).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hr_BAE_ne : (mkTriangle hE_cev.2.1).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hr_CBF_ne : (mkTriangle hF_cev.2.1).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hr_ACF_ne : (mkTriangle hF_cev.1).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hr_BCD_ne : (mkTriangle hD_cev.1).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hr_CAE_ne : (mkTriangle hE_cev.1).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  rw [div_eq_div_iff hu₆_ne hr_ACF_ne] at hcor_B
  rw [div_eq_div_iff hu₂_ne hr_BCD_ne] at hcor_C
  rw [div_eq_div_iff hu₄_ne hr_CAE_ne] at hcor_A
  have hr_side_prod :
      (mkTriangle hD_cev.1).inradius * (mkTriangle hE_cev.1).inradius *
          (mkTriangle hF_cev.1).inradius =
        (mkTriangle hD_cev.2.1).inradius * (mkTriangle hE_cev.2.1).inradius *
          (mkTriangle hF_cev.2.1).inradius := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hu₁_ne hu₃_ne) hu₅_ne)
    calc
      (mkTriangle hD_cev.1).inradius * (mkTriangle hE_cev.1).inradius *
          (mkTriangle hF_cev.1).inradius * (u₁ * u₃ * u₅)
          = (u₁ * (mkTriangle hF_cev.1).inradius) * (u₃ * (mkTriangle hD_cev.1).inradius) *
              (u₅ * (mkTriangle hE_cev.1).inradius) := by ring
      _ = (u₆ * (mkTriangle hD_cev.2.1).inradius) * (u₂ * (mkTriangle hE_cev.2.1).inradius) *
            (u₄ * (mkTriangle hF_cev.2.1).inradius) := by
          rw [hcor_B, hcor_C, hcor_A]; ring
      _ = (mkTriangle hD_cev.2.1).inradius * (mkTriangle hE_cev.2.1).inradius *
            (mkTriangle hF_cev.2.1).inradius * (u₂ * u₄ * u₆) := by ring
      _ = (mkTriangle hD_cev.2.1).inradius * (mkTriangle hE_cev.2.1).inradius *
            (mkTriangle hF_cev.2.1).inradius * (u₁ * u₃ * u₅) := by
          rw [h53]
  have h_side_ratio : ∀ {X Y Z P : Plane}
      (hX : X ∈ C_circ) (hY : Y ∈ C_circ) (hZ : Z ∈ C_circ)
      (hXYZ : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
      (hYPZ : Sbtw ℝ Y P Z) (hperp : ⟪X -ᵥ P, Z -ᵥ Y⟫ = 0),
      let hP := cevian_not_collinear hX hY hZ hXYZ hYPZ
      skewedSectorInradius C_circ X Y P / (mkTriangle hP.1).inradius =
        Real.cos ((π - 2 * ∠ X Z Y) / 4) /
          (Real.cos (π / 4) * Real.cos (∠ X Z Y / 2)) := by
    intro X Y Z P hX hY hZ hXYZ hYPZ hperp hP
    have hP_in := dist_lt_of_sbtw_sphere hY hZ hYPZ
    obtain ⟨hXPX', hX'_mem⟩ := secondInter_sbtw_of_dist_lt hX hP_in
    have hnot_col_XYP : ¬ Collinear ℝ ({X, Y, P} : Set Plane) := by
      have hset : ({X, Y, P} : Set Plane) = {X, P, Y} := by
        ext x; simp [or_comm]
      rw [hset]; exact hP.1
    have hsec : IsSkewedSector C_circ X Y P := ⟨t.circumradius_pos, hX, hY, hP_in.le, hnot_col_XYP⟩
    have hwr := wrFormula hsec hP_in
    have hX_opp : C_circ.secondInter X (P -ᵥ X) = C_circ.secondInter X (P -ᵥ X) := rfl
    have hY_opp : C_circ.secondInter Y (P -ᵥ Y) = Z := secondInter_chord_eq_right hY hZ hYPZ
    rw [hY_opp] at hwr
    have hang_P : ∠ X P Y = π / 2 := by
      apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
        altitude_foot_perp_left hYPZ hperp, zero_div]
    have harc1 : arcAngle C_circ X Y P = 2 * ∠ X Z Y := by
      rw [arcAngle_eq_two_mul_inscribed_angle hsec hZ hYPZ]
    have hnot_col_X'ZP : ¬ Collinear ℝ ({C_circ.secondInter X (P -ᵥ X), Z, P} : Set Plane) := by
      have hset : ({C_circ.secondInter X (P -ᵥ X), Z, P} : Set Plane) =
          {Z, C_circ.secondInter X (P -ᵥ X), P} :=
        Set.insert_comm (C_circ.secondInter X (P -ᵥ X)) Z {P}
      rw [hset]; exact hP.2.2.2
    have hsec' : IsSkewedSector C_circ (C_circ.secondInter X (P -ᵥ X)) Z P :=
      ⟨t.circumradius_pos, hX'_mem, hZ, hP_in.le, hnot_col_X'ZP⟩
    have harc2 : arcAngle C_circ (C_circ.secondInter X (P -ᵥ X)) Z P = π - 2 * ∠ X Z Y := by
      rw [← arcAngle_symm hsec']
      have h1 := arcAngle_eq_two_mul_inscribed_angle hsec'.symm hX hXPX'.symm
      have h_ang_X : ∠ Z X (C_circ.secondInter X (P -ᵥ X)) = ∠ Z X P := by
        obtain ⟨s, hs01, hs⟩ := hXPX'.wbtw
        have hs_pos : 0 < s := lt_of_le_of_ne hs01.1 fun h0 ↦
          hXPX'.left_ne (by rw [← hs, ← h0, AffineMap.lineMap_apply_zero])
        have hPX : P -ᵥ X = s • (C_circ.secondInter X (P -ᵥ X) -ᵥ X) := by
          conv_lhs => rw [← hs, AffineMap.lineMap_apply, vadd_vsub]
        unfold EuclideanGeometry.angle
        conv_rhs => rw [hPX]
        rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hs_pos]
      have h_ang_P : ∠ X P Z = π / 2 := by
        apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
          altitude_foot_perp_right hYPZ hperp, zero_div]
      have h_ang_Z : ∠ X Z P = ∠ X Z Y := by
        obtain ⟨s, hs01, hs⟩ := hYPZ.symm.wbtw
        have hs_pos : 0 < s := lt_of_le_of_ne hs01.1 fun h0 ↦
          hYPZ.symm.left_ne (by rw [← hs, ← h0, AffineMap.lineMap_apply_zero])
        have hPZ : P -ᵥ Z = s • (Y -ᵥ Z) := by
          rw [← hs, AffineMap.lineMap_apply, vadd_vsub]
        unfold EuclideanGeometry.angle
        rw [hPZ, InnerProductGeometry.angle_smul_right_of_pos _ _ hs_pos]
      have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi X hYPZ.right_ne.symm
      have hZ_eq : ∠ Z X P = π / 2 - ∠ X Z Y := by
        linarith [angle_comm Z X P, angle_comm X P Z, angle_comm X Z P]
      rw [h1, h_ang_X, hZ_eq]; ring
    rw [hang_P, harc1, harc2] at hwr
    have hdiv1 : π / 2 / 2 = π / 4 := by ring
    have hdiv2 : 2 * ∠ X Z Y / 4 = ∠ X Z Y / 2 := by ring
    rw [hdiv1, hdiv2] at hwr
    rw [mkTriangle_inradius_eq hP.1]
    rw [mkTriangle_inradius_eq hnot_col_XYP] at hwr
    have habs : |(X 0 - Y 0) * (P 1 - Y 1) - (X 1 - Y 1) * (P 0 - Y 0)| =
        |(X 0 - P 0) * (Y 1 - P 1) - (X 1 - P 1) * (Y 0 - P 0)| := by
      rw [← abs_neg]
      congr 1; ring
    have hperim : dist P Y + dist X Y + dist X P = dist Y P + dist X P + dist X Y := by
      rw [dist_comm P Y]; ring
    rw [habs, hperim]
    exact hwr
  have hA_mem : A ∈ C_circ := t.mem_circumsphere 0
  have hB_mem : B ∈ C_circ := t.mem_circumsphere 1
  have hC_mem : C ∈ C_circ := t.mem_circumsphere 2
  have hs1 := h_side_ratio hA_mem hB_mem hC_mem hABC hD.1 hD.2.1
  have hs2 := h_side_ratio hA_mem hC_mem hB_mem (not_collinear_swap_bc hABC) hD.1.symm
    (by rw [← neg_vsub_eq_vsub_rev C B, inner_neg_right, hD.2.1, neg_zero])
  have hs3 := h_side_ratio hB_mem hC_mem hA_mem hABC_bca hE.1 hE.2.1
  have hs4 := h_side_ratio hB_mem hA_mem hC_mem (not_collinear_swap_bc hABC_bca) hE.1.symm
    (by rw [← neg_vsub_eq_vsub_rev A C, inner_neg_right, hE.2.1, neg_zero])
  have hs5 := h_side_ratio hC_mem hA_mem hB_mem hABC_cab hF.1 hF.2.1
  have hs6 := h_side_ratio hC_mem hB_mem hA_mem (not_collinear_swap_bc hABC_cab) hF.1.symm
    (by rw [← neg_vsub_eq_vsub_rev B A, inner_neg_right, hF.2.1, neg_zero])
  dsimp only at hs1 hs2 hs3 hs4 hs5 hs6
  rw [div_eq_iff (Affine.Simplex.inradius_pos _).ne'] at hs1 hs2 hs3 hs4 hs5 hs6
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  have hang_B : ∠ A B C = ∠ C B A := angle_comm A B C
  have hang_C : ∠ B C A = ∠ A C B := angle_comm B C A
  have hang_A : ∠ C A B = ∠ B A C := angle_comm C A B
  rw [hang_B, hang_C, hang_A]
  calc
    Real.cos ((π - 2 * ∠ A C B) / 4) / (Real.cos (π / 4) * Real.cos (∠ A C B / 2)) *
        (mkTriangle hD_cev.1).inradius *
        (Real.cos ((π - 2 * ∠ B A C) / 4) / (Real.cos (π / 4) * Real.cos (∠ B A C / 2)) *
          (mkTriangle hE_cev.1).inradius) *
        (Real.cos ((π - 2 * ∠ C B A) / 4) / (Real.cos (π / 4) * Real.cos (∠ C B A / 2)) *
          (mkTriangle hF_cev.1).inradius)
        = (Real.cos ((π - 2 * ∠ C B A) / 4) / (Real.cos (π / 4) * Real.cos (∠ C B A / 2)) *
            (Real.cos ((π - 2 * ∠ A C B) / 4) / (Real.cos (π / 4) * Real.cos (∠ A C B / 2)) *
            (Real.cos ((π - 2 * ∠ B A C) / 4) / (Real.cos (π / 4) * Real.cos (∠ B A C / 2))))) *
            ((mkTriangle hD_cev.1).inradius * (mkTriangle hE_cev.1).inradius *
              (mkTriangle hF_cev.1).inradius) := by ring
    _ = (Real.cos ((π - 2 * ∠ C B A) / 4) / (Real.cos (π / 4) * Real.cos (∠ C B A / 2)) *
            (Real.cos ((π - 2 * ∠ A C B) / 4) / (Real.cos (π / 4) * Real.cos (∠ A C B / 2)) *
            (Real.cos ((π - 2 * ∠ B A C) / 4) / (Real.cos (π / 4) * Real.cos (∠ B A C / 2))))) *
            ((mkTriangle hD_cev.2.1).inradius * (mkTriangle hE_cev.2.1).inradius *
              (mkTriangle hF_cev.2.1).inradius) := by rw [hr_side_prod]
    _ = Real.cos ((π - 2 * ∠ C B A) / 4) / (Real.cos (π / 4) * Real.cos (∠ C B A / 2)) *
          (mkTriangle hD_cev.2.1).inradius *
          (Real.cos ((π - 2 * ∠ A C B) / 4) / (Real.cos (π / 4) * Real.cos (∠ A C B / 2)) *
            (mkTriangle hE_cev.2.1).inradius) *
          (Real.cos ((π - 2 * ∠ B A C) / 4) / (Real.cos (π / 4) * Real.cos (∠ B A C / 2)) *
            (mkTriangle hF_cev.2.1).inradius) := by ring

end Papers.arxiv_2101_02593
