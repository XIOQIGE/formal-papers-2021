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

public import Papers.arxiv_2101_02593.InradiusFormulas

/-!
# The Wedge Formula, Boundary-Vertex Limit, and Yamamoto's 1841 Theorem

This module formalizes Theorem 2.1 (`thm:wedgeFormula`), the boundary-vertex specialization
(`P ∈ C`), and Section 1's introductory Yamamoto sangaku theorem (`fig:Yamamoto`) of
`arXiv:2101.02593v1`:

* `chord_dist_eq_two_mul_radius_mul_sin`: chord length formula `dist A B = 2 * R * sin(∠ A C' B)`.
* `wedgeFormula` (Theorem 2.1, `thm:wedgeFormula`): exact formulas for `w` and `r` in terms of
  the circumradius `R` and angles `α, β, γ, δ, ε`.
* `skewedSectorInradius_of_mem_sphere`: boundary-vertex limiting formula `w = r / cos(α / 2) ^ 2`
  when `P ∈ C`.
* `yamamoto_right_triangle_inradii` (Section 1, `fig:Yamamoto`): `r₁ + r₂ = r₃` for the three
  skewed sectors formed by the altitude to the hypotenuse of a right triangle inscribed in a circle.

## Main declarations

* `Papers.arxiv_2101_02593.chord_dist_eq_two_mul_radius_mul_sin`
* `Papers.arxiv_2101_02593.wedgeFormula`
* `Papers.arxiv_2101_02593.skewedSectorInradius_of_mem_sphere`
* `Papers.arxiv_2101_02593.yamamoto_right_triangle_inradii`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Sections 1–2):
  - Yamamoto right-triangle curvilinear inradii identity (Section 1, Figure `fig:Yamamoto`).
  - Theorem 2.1 (``, Figure `fig:wedgeFormula`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

/-- Chord length formula: when `A, B, C' ∈ C` (`A ≠ B`, `A ≠ C'`, `B ≠ C'`),
`dist A B = 2 * C.radius * Real.sin (∠ A C' B)`. -/
lemma chord_dist_eq_two_mul_radius_mul_sin {C : Sphere Plane} {A B C' : Plane}
    (hR : 0 < C.radius) (hA : A ∈ C) (hB : B ∈ C) (hC' : C' ∈ C)
    (hAB : A ≠ B) (hAC' : A ≠ C') (hBC' : B ≠ C') :
    dist A B = 2 * C.radius * Real.sin (∠ A C' B) := by
  have hnot_col : ¬ Collinear ℝ ({A, B, C'} : Set Plane) := by
    intro hcol
    have hA_mem : A ∈ ({A, B, C'} : Set Plane) := Set.mem_insert _ _
    rw [collinear_iff_of_mem hA_mem] at hcol
    rcases hcol with ⟨v, hv⟩
    rcases hv B (by simp) with ⟨t₁, ht₁⟩
    rcases hv C' (by simp) with ⟨t₂, ht₂⟩
    have hv_ne : v ≠ 0 := fun hv0 ↦ hAB (by simp [ht₁, hv0])
    have ht₁_ne : t₁ ≠ 0 := fun ht0 ↦ hAB (by simp [ht₁, ht0])
    have ht₂_ne : t₂ ≠ 0 := fun ht0 ↦ hAC' (by simp [ht₂, ht0])
    have ht₁₂ : t₁ ≠ t₂ := fun heq ↦ hBC' (by rw [ht₁, ht₂, heq])
    have hsq1 : dist B C.center ^ 2 = dist A C.center ^ 2 +
        2 * t₁ * ⟪v, A -ᵥ C.center⟫ + t₁ ^ 2 * ‖v‖ ^ 2 := by
      have : B -ᵥ C.center = t₁ • v + (A -ᵥ C.center) := by rw [ht₁]; simp [vsub_eq_sub]; module
      rw [dist_eq_norm_vsub, dist_eq_norm_vsub, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, this, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (A -ᵥ C.center) v, real_inner_self_eq_norm_sq]
      ring
    have hsq2 : dist C' C.center ^ 2 = dist A C.center ^ 2 +
        2 * t₂ * ⟪v, A -ᵥ C.center⟫ + t₂ ^ 2 * ‖v‖ ^ 2 := by
      have : C' -ᵥ C.center = t₂ • v + (A -ᵥ C.center) := by rw [ht₂]; simp [vsub_eq_sub]; module
      rw [dist_eq_norm_vsub, dist_eq_norm_vsub, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, this, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (A -ᵥ C.center) v, real_inner_self_eq_norm_sq]
      ring
    rw [mem_sphere.1 hA, mem_sphere.1 hB] at hsq1
    rw [mem_sphere.1 hA, mem_sphere.1 hC'] at hsq2
    have hprod : t₁ * t₂ * (t₁ - t₂) * ‖v‖ ^ 2 = 0 := by
      linear_combination -t₂ * hsq1 + t₁ * hsq2
    rcases mul_eq_zero.1 hprod with h1 | hv0
    · rcases mul_eq_zero.1 h1 with h2 | hdiff
      · rcases mul_eq_zero.1 h2 with h1' | h2'
        · exact ht₁_ne h1'
        · exact ht₂_ne h2'
      · exact ht₁₂ (sub_eq_zero.1 hdiff)
    · exact hv_ne (norm_eq_zero.1 (sq_eq_zero_iff.1 hv0))
  have hang_pos : 0 < ∠ A C' B := by
    refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ hnot_col ?_
    have h0' : ∠ A C' B = 0 := h0.symm
    unfold EuclideanGeometry.angle at h0'
    rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
    rcases h0'.2 with ⟨r, _, hr⟩
    have hmem : C' ∈ ({A, B, C'} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hmem]
    refine ⟨A -ᵥ C', fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
    · exact ⟨0, by simp⟩
  have hang_lt : ∠ A C' B < π := by
    refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ hnot_col ?_
    unfold EuclideanGeometry.angle at hpi
    rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
    rcases hpi.2 with ⟨r, _, hr⟩
    have hmem : C' ∈ ({A, B, C'} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hmem]
    refine ⟨A -ᵥ C', fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
    · exact ⟨0, by simp⟩
  have hsin_pos : 0 < Real.sin (∠ A C' B) := Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt
  rw [← sq_eq_sq₀ dist_nonneg (by positivity)]
  have hsin_sq : Real.sin (∠ A C' B) ^ 2 =
      ((A 0 - C' 0) * (B 1 - C' 1) - (A 1 - C' 1) * (B 0 - C' 0)) ^ 2 /
        (dist A C' * dist B C') ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (∠ A C' B)
    have hcos_eq : Real.cos (∠ A C' B) = ⟪A -ᵥ C', B -ᵥ C'⟫ / (dist A C' * dist B C') := by
      rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, dist_eq_norm_vsub,
        dist_eq_norm_vsub]
    rw [hcos_eq] at hsc
    have hlag : ((A 0 - C' 0) * (B 1 - C' 1) - (A 1 - C' 1) * (B 0 - C' 0)) ^ 2 +
        ⟪A -ᵥ C', B -ᵥ C'⟫ ^ 2 = (dist A C' * dist B C') ^ 2 := by
      rw [mul_pow, dist_sq_plane, dist_sq_plane, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply]
      ring
    have hne : (dist A C' * dist B C') ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_pos (dist_pos.2 hAC') (dist_pos.2 hBC')).ne'
    rw [div_pow] at hsc
    have hsin_eq : Real.sin (∠ A C' B) ^ 2 =
        1 - ⟪A -ᵥ C', B -ᵥ C'⟫ ^ 2 / (dist A C' * dist B C') ^ 2 := by linarith
    rw [hsin_eq, one_sub_div hne, eq_div_iff hne, div_mul_cancel₀ _ hne]
    linarith [hlag]
  rw [mul_pow, hsin_sq]
  have hne : (dist A C' * dist B C') ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_pos (dist_pos.2 hAC') (dist_pos.2 hBC')).ne'
  field_simp [hne]
  set ox := C.center 0
  set oy := C.center 1
  have hOA : (A 0 - ox) ^ 2 + (A 1 - oy) ^ 2 = C.radius ^ 2 := by
    rw [← dist_sq_plane, mem_sphere.1 hA]
  have hOB : (B 0 - ox) ^ 2 + (B 1 - oy) ^ 2 = C.radius ^ 2 := by
    rw [← dist_sq_plane, mem_sphere.1 hB]
  have hOC : (C' 0 - ox) ^ 2 + (C' 1 - oy) ^ 2 = C.radius ^ 2 := by
    rw [← dist_sq_plane, mem_sphere.1 hC']
  rw [dist_sq_plane, dist_sq_plane, dist_sq_plane]
  set u1 := A 0 - C' 0
  set u2 := A 1 - C' 1
  set v1 := B 0 - C' 0
  set v2 := B 1 - C' 1
  set cx := C' 0 - ox
  set cy := C' 1 - oy
  have h1 : 2 * (u1 * cx + u2 * cy) + (u1 ^ 2 + u2 ^ 2) = 0 := by
    have : (u1 + cx) ^ 2 + (u2 + cy) ^ 2 = (A 0 - ox) ^ 2 + (A 1 - oy) ^ 2 := by
      dsimp only [u1, u2, cx, cy]; ring
    linarith [hOA, hOC]
  have h2 : 2 * (v1 * cx + v2 * cy) + (v1 ^ 2 + v2 ^ 2) = 0 := by
    have : (v1 + cx) ^ 2 + (v2 + cy) ^ 2 = (B 0 - ox) ^ 2 + (B 1 - oy) ^ 2 := by
      dsimp only [v1, v2, cx, cy]; ring
    linarith [hOB, hOC]
  have hR_eq : cx ^ 2 + cy ^ 2 = C.radius ^ 2 := hOC
  have hAB_eq : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (u1 - v1) ^ 2 + (u2 - v2) ^ 2 := by
    dsimp only [u1, u2, v1, v2]; ring
  rw [hAB_eq]
  have hp1 : 2 * (u1 * cx + u2 * cy) = -(u1 ^ 2 + u2 ^ 2) := by linarith
  have hp2 : 2 * (v1 * cx + v2 * cy) = -(v1 ^ 2 + v2 ^ 2) := by linarith
  have hid1 : 4 * (u1 * v2 - u2 * v1) ^ 2 * (cx ^ 2 + cy ^ 2) =
      ((2 * (u1 * cx + u2 * cy)) * v2 - (2 * (v1 * cx + v2 * cy)) * u2) ^ 2 +
      ((2 * (v1 * cx + v2 * cy)) * u1 - (2 * (u1 * cx + u2 * cy)) * v1) ^ 2 := by
    generalize u1 = a1, u2 = a2, v1 = b1, v2 = b2, cx = c1, cy = c2
    ring
  rw [hR_eq, hp1, hp2] at hid1
  have hid2 : (-(u1 ^ 2 + u2 ^ 2) * v2 - -(v1 ^ 2 + v2 ^ 2) * u2) ^ 2 +
      (-(v1 ^ 2 + v2 ^ 2) * u1 - -(u1 ^ 2 + u2 ^ 2) * v1) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) * ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) := by
    generalize u1 = a1, u2 = a2, v1 = b1, v2 = b2
    ring
  have hden : (dist A C' * dist B C') ^ 2 = (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
    rw [mul_pow, dist_sq_plane, dist_sq_plane]
  rw [hden] at hne
  rw [eq_div_iff hne]
  linarith [hid1, hid2]

private lemma sbtw_angle_eq_right {X Y Z : Plane} (W : Plane) (h : Sbtw ℝ X Y Z) :
    ∠ W X Y = ∠ W X Z := by
  obtain ⟨t, ht01, ht⟩ := h.wbtw
  have ht_pos : 0 < t := lt_of_le_of_ne ht01.1 fun h0 ↦
    h.left_ne (by rw [← ht, ← h0, AffineMap.lineMap_apply_zero])
  have hYX : Y -ᵥ X = t • (Z -ᵥ X) := by
    rw [← ht, AffineMap.lineMap_apply, vadd_vsub]
  unfold EuclideanGeometry.angle
  rw [hYX, InnerProductGeometry.angle_smul_right_of_pos _ _ ht_pos]

private lemma not_collinear_of_det_ne_zero {A B P : Plane}
    (hdet : (A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0) ≠ 0) :
    ¬ Collinear ℝ ({A, B, P} : Set Plane) := by
  intro hcol
  have hP : P ∈ ({A, B, P} : Set Plane) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [collinear_iff_of_mem hP] at hcol
  rcases hcol with ⟨v, hv⟩
  rcases hv A (by simp) with ⟨t₁, ht₁⟩
  rcases hv B (by simp) with ⟨t₂, ht₂⟩
  apply hdet
  have hA0 : A 0 - P 0 = t₁ * v 0 := by
    have := congrArg (fun u : Plane ↦ u 0) ht₁; simp at this; linarith
  have hA1 : A 1 - P 1 = t₁ * v 1 := by
    have := congrArg (fun u : Plane ↦ u 1) ht₁; simp at this; linarith
  have hB0 : B 0 - P 0 = t₂ * v 0 := by
    have := congrArg (fun u : Plane ↦ u 0) ht₂; simp at this; linarith
  have hB1 : B 1 - P 1 = t₂ * v 1 := by
    have := congrArg (fun u : Plane ↦ u 1) ht₂; simp at this; linarith
  rw [hA0, hA1, hB0, hB1]; ring

/-- **Theorem 2.1** (`arXiv:2101.02593v1`, Section 2, `thm:wedgeFormula`): let `APB` be a skewed
sector on circle `C` of radius `R` with `P` strictly inside `C`. Extend `BP` through `P` to meet
`C` at `C'`, and set `α = ∠ A P B`, `β = ∠ P A B`, `γ = ∠ P B A`, `δ = ∠ P A C'`,
`ε = ∠ P C' A`. Then
`w = 4 * R * sin(β / 2) * sin(γ / 2) * cos(δ / 2) * sin(ε / 2) / cos(α / 2) ^ 2` and
`r = 4 * R * sin(β / 2) * sin(γ / 2) * sin(ε / 2) * cos(ε / 2) / cos(α / 2)`. -/
theorem wedgeFormula {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P)
    (hP_in : dist P C.center < C.radius) :
    let C' := C.secondInter B (P -ᵥ B)
    let α := ∠ A P B
    let β := ∠ P A B
    let γ := ∠ P B A
    let δ := ∠ P A C'
    let ε := ∠ P C' A
    skewedSectorInradius C A B P =
      4 * C.radius * Real.sin (β / 2) * Real.sin (γ / 2) *
        Real.cos (δ / 2) * Real.sin (ε / 2) / Real.cos (α / 2) ^ 2 ∧
    (mkTriangle h.not_collinear).inradius =
      4 * C.radius * Real.sin (β / 2) * Real.sin (γ / 2) *
        Real.sin (ε / 2) * Real.cos (ε / 2) / Real.cos (α / 2) := by
  dsimp only
  set C' := C.secondInter B (P -ᵥ B)
  set A' := C.secondInter A (P -ᵥ A)
  obtain ⟨hAPA', hA'_mem⟩ := secondInter_sbtw_of_dist_lt h.left_mem hP_in
  obtain ⟨hBPC', hC'_mem⟩ := secondInter_sbtw_of_dist_lt h.right_mem hP_in
  have hnot_col' : ¬ Collinear ℝ ({A', C', P} : Set Plane) := by
    intro hcol
    apply h.not_collinear
    have hP_mem : P ∈ ({A', C', P} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hP_mem] at hcol
    rcases hcol with ⟨v, hv⟩
    have hP_mem' : P ∈ ({A, B, P} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hP_mem']
    rcases hv A' (by simp) with ⟨t₁, ht₁⟩
    rcases hv C' (by simp) with ⟨t₂, ht₂⟩
    have hmemA : A ∈ line[ℝ, P, A'] := by
      rw [affineSpan_pair_comm]; exact hAPA'.left_mem_affineSpan
    have hmemB : B ∈ line[ℝ, P, C'] := by
      rw [affineSpan_pair_comm]; exact hBPC'.left_mem_affineSpan
    rw [← vsub_vadd A P, vadd_left_mem_affineSpan_pair] at hmemA
    rw [← vsub_vadd B P, vadd_left_mem_affineSpan_pair] at hmemB
    rcases hmemA with ⟨r₁, hr₁⟩
    rcases hmemB with ⟨r₂, hr₂⟩
    refine ⟨v, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨r₁ * t₁, ?_⟩
      rw [← vsub_vadd x P, ← hr₁, ht₁, vadd_vsub, smul_smul]
    · refine ⟨r₂ * t₂, ?_⟩
      rw [← vsub_vadd x P, ← hr₂, ht₂, vadd_vsub, smul_smul]
    · exact ⟨0, by simp⟩
  have h' : IsSkewedSector C A' C' P :=
    ⟨h.radius_pos, hA'_mem, hC'_mem, hP_in.le, hnot_col'⟩
  have hAC'_ne : A ≠ C' := by
    intro hac
    apply h.not_collinear
    have hmemB : B ∈ line[ℝ, P, C'] := by
      rw [affineSpan_pair_comm]; exact hBPC'.left_mem_affineSpan
    rw [← hac] at hmemB
    have hset : ({A, B, P} : Set Plane) = insert B {P, A} := by ext x; simp [or_left_comm, or_comm]
    rw [hset, collinear_insert_iff_of_mem_affineSpan hmemB]
    exact collinear_pair ℝ P A
  have hBC'_ne : B ≠ C' := hBPC'.left_ne_right
  have hang_ε : ∠ A C' B = ∠ P C' A := by
    rw [angle_comm P C' A]
    exact (sbtw_angle_eq_right A hBPC'.symm).symm
  have hchord : dist A B = 2 * C.radius * Real.sin (∠ P C' A) := by
    rw [← hang_ε]
    exact chord_dist_eq_two_mul_radius_mul_sin h.radius_pos h.left_mem h.right_mem hC'_mem
      h.left_ne_right hAC'_ne hBC'_ne
  have hsin_ε : Real.sin (∠ P C' A) =
      2 * Real.sin (∠ P C' A / 2) * Real.cos (∠ P C' A / 2) := by
    have hs := Real.sin_two_mul (∠ P C' A / 2)
    ring_nf at hs ⊢
    exact hs
  have hr_eq : (mkTriangle h.not_collinear).inradius =
      4 * C.radius * Real.sin (∠ P A B / 2) * Real.sin (∠ P B A / 2) *
        Real.sin (∠ P C' A / 2) * Real.cos (∠ P C' A / 2) / Real.cos (∠ A P B / 2) := by
    rw [mkTriangle_inradius_trig h.not_collinear, hchord, hsin_ε]
    ring
  refine ⟨?_, hr_eq⟩
  have hwr := wrFormula h hP_in
  have hθ₁ : arcAngle C A B P / 4 = ∠ P C' A / 2 := by
    have h1 := arcAngle_eq_two_mul_inscribed_angle h hC'_mem hBPC'
    rw [h1, hang_ε]; ring
  have hθ₂ : arcAngle C A' C' P / 4 = ∠ P A C' / 2 := by
    rw [← arcAngle_symm h']
    have h1 := arcAngle_eq_two_mul_inscribed_angle h'.symm h.left_mem hAPA'.symm
    have hang_δ : ∠ A' A C' = ∠ P A C' := by
      rw [angle_comm A' A C', angle_comm P A C']
      exact (sbtw_angle_eq_right C' hAPA').symm
    rw [h1, angle_comm C' A A', hang_δ]; ring
  rw [hθ₁, hθ₂] at hwr
  have hr_pos : 0 < (mkTriangle h.not_collinear).inradius := Affine.Simplex.inradius_pos _
  have hcos_α : Real.cos (∠ A P B / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [h.angle_pos, Real.pi_pos], by linarith [h.angle_lt_pi]⟩).ne'
  have hcos_ε : Real.cos (∠ P C' A / 2) ≠ 0 := by
    have hε_pos : 0 < ∠ P C' A := by
      rw [← hang_ε]
      by_contra hle; push Not at hle
      have h0 : ∠ A C' B = 0 := le_antisymm hle (angle_nonneg _ _ _)
      have hch := hchord
      rw [← hang_ε, h0, Real.sin_zero, mul_zero] at hch
      exact (dist_pos.2 h.left_ne_right).ne' hch
    have hε_lt : ∠ P C' A < π := by
      rw [← hang_ε]
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ ?_
      have hch := hchord
      rw [← hang_ε, hpi, Real.sin_pi, mul_zero] at hch
      exact (dist_pos.2 h.left_ne_right).ne' hch
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  rw [div_eq_iff hr_pos.ne'] at hwr
  rw [hwr, hr_eq]
  field_simp [hcos_α, hcos_ε]

/-- Boundary-vertex specialization (`P ∈ C`): when the vertex `P` of skewed sector `APB` lies on
the associated circle `C`, `arcAngle C A B P = 2 * ∠ A P B` and
`w = r / cos(∠ A P B / 2) ^ 2`. -/
theorem skewedSectorInradius_of_mem_sphere {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) (hP : P ∈ C) :
    skewedSectorInradius C A B P =
      (mkTriangle h.not_collinear).inradius / Real.cos (∠ A P B / 2) ^ 2 := by
  obtain ⟨T, φ, x₀, y₀, hφ0, hφπ, _, hP_below, hTC, hTA, hTB, hTP⟩ := exists_std_position h
  have hr_pos : 0 < C.radius := h.radius_pos
  have hrinv_pos : 0 < C.radius⁻¹ := inv_pos.2 hr_pos
  set H := AffineMap.homothety C.center C.radius⁻¹
  have hH_center : H C.center = C.center := AffineMap.homothety_apply_same C.center C.radius⁻¹
  have hP_unit : x₀ ^ 2 + y₀ ^ 2 = 1 := by
    have hd : dist (mkPlane x₀ y₀) (mkPlane 0 0) = 1 := by
      rw [← hTC, ← hTP, T.isometry.dist_eq,
        dist_homothety_center C.center hrinv_pos, mem_sphere.1 hP, inv_mul_cancel₀ hr_pos.ne']
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_plane] at hd
    simp only [mkPlane_zero, mkPlane_one, sub_zero, one_pow] at hd
    exact hd
  set s := Real.sin φ
  set c := Real.cos φ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcy : 0 < c - y₀ := sub_pos.2 hP_below
  set A₀ := mkPlane (-s) c
  set B₀ := mkPlane s c
  set P₀ := mkPlane x₀ y₀
  have hcos_std : Real.cos (∠ A₀ P₀ B₀) = Real.cos φ := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, ← dist_eq_norm_vsub,
      ← dist_eq_norm_vsub]
    have hinner : ⟪A₀ -ᵥ P₀, B₀ -ᵥ P₀⟫ = 2 * c * (c - y₀) := by
      rw [inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, P₀, mkPlane_zero, mkPlane_one]
      have hsub : (-s - x₀) * (s - x₀) + (c - y₀) * (c - y₀) =
          2 * c * (c - y₀) + (x₀ ^ 2 + y₀ ^ 2) - (s ^ 2 + c ^ 2) := by ring
      rw [hsub, hP_unit, hsc]; ring
    have hprod : dist A₀ P₀ * dist B₀ P₀ = 2 * (c - y₀) := by
      rw [← sq_eq_sq₀ (mul_nonneg dist_nonneg dist_nonneg) (by positivity), mul_pow,
        dist_sq_plane, dist_sq_plane]
      simp only [A₀, B₀, P₀, mkPlane_zero, mkPlane_one]
      have h1 : (-s - x₀) ^ 2 + (c - y₀) ^ 2 = 2 * (1 - c * y₀ + s * x₀) := by
        linear_combination hsc + hP_unit
      have h2 : (s - x₀) ^ 2 + (c - y₀) ^ 2 = 2 * (1 - c * y₀ - s * x₀) := by
        linear_combination hsc + hP_unit
      rw [h1, h2]
      linear_combination -4 * (1 - y₀ ^ 2) * hsc - 4 * s ^ 2 * hP_unit
    rw [hinner, hprod]
    field_simp [hcy.ne']
    rfl
  have hang_std : ∠ A₀ P₀ B₀ = φ :=
    Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hφ0.le, hφπ.le⟩ hcos_std
  have hang_rel : ∠ A P B = φ := by
    rw [← hang_std, ← hTA, ← hTB, ← hTP, affineIsometryEquiv_angle_map,
      angle_homothety C.center hrinv_pos]
  have harc_rel : arcAngle C A B P = 2 * φ := by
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
    rw [← harcH, ← harcT]
    exact std_arcAngle hφ0 hφπ hP_below
  have hwr := wrFormula2 h
  rw [hang_rel, harc_rel] at hwr
  rw [hang_rel]
  have hdiv : 2 * φ / 4 = φ / 2 := by ring
  rw [hdiv, Real.tan_eq_sin_div_cos] at hwr
  have hr_pos' : 0 < (mkTriangle h.not_collinear).inradius := Affine.Simplex.inradius_pos _
  have hcos_ne : Real.cos (φ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  rw [div_eq_iff hr_pos'.ne'] at hwr
  rw [hwr]
  field_simp [hcos_ne]
  have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
  linarith

private lemma yamamoto_unit_circle {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π / 2) :
    let C₀ : Sphere Plane := ⟨mkPlane 0 0, 1⟩
    let B₀ := mkPlane (-1) 0
    let C₀' := mkPlane 1 0
    let A₀ := mkPlane (Real.cos (2 * θ)) (Real.sin (2 * θ))
    let H₀ := mkPlane (Real.cos (2 * θ)) 0
    skewedSectorInradius C₀ A₀ B₀ H₀ + skewedSectorInradius C₀ C₀' A₀ H₀ =
      skewedSectorInradius C₀ B₀ C₀' A₀ := by
  intro C₀ B₀ C₀' A₀ H₀
  have hsin2_pos : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc2 : Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * θ)
  have hcos_lt1 : Real.cos (2 * θ) < 1 := by
    by_contra hge; push Not at hge
    nlinarith [sq_pos_of_ne_zero hsin2_pos.ne']
  have hcos_gt : -1 < Real.cos (2 * θ) := by
    by_contra hle; push Not at hle
    nlinarith [sq_pos_of_ne_zero hsin2_pos.ne']
  have hcol1 : ¬ Collinear ℝ ({A₀, B₀, H₀} : Set Plane) := by
    have hdet : (A₀ 0 - H₀ 0) * (B₀ 1 - H₀ 1) - (A₀ 1 - H₀ 1) * (B₀ 0 - H₀ 0) =
        Real.sin (2 * θ) * (1 + Real.cos (2 * θ)) := by
      simp only [A₀, B₀, H₀, mkPlane_zero, mkPlane_one]; ring
    exact not_collinear_of_det_ne_zero
      (by rw [hdet]; exact mul_ne_zero hsin2_pos.ne' (by linarith))
  have hcol2 : ¬ Collinear ℝ ({C₀', A₀, H₀} : Set Plane) := by
    have hdet : (C₀' 0 - H₀ 0) * (A₀ 1 - H₀ 1) - (C₀' 1 - H₀ 1) * (A₀ 0 - H₀ 0) =
        (1 - Real.cos (2 * θ)) * Real.sin (2 * θ) := by
      simp only [C₀', A₀, H₀, mkPlane_zero, mkPlane_one]; ring
    exact not_collinear_of_det_ne_zero
      (by rw [hdet]; exact mul_ne_zero (by linarith) hsin2_pos.ne')
  have hcol3 : ¬ Collinear ℝ ({B₀, C₀', A₀} : Set Plane) := by
    have hdet : (B₀ 0 - A₀ 0) * (C₀' 1 - A₀ 1) - (B₀ 1 - A₀ 1) * (C₀' 0 - A₀ 0) =
        2 * Real.sin (2 * θ) := by
      simp only [B₀, C₀', A₀, mkPlane_zero, mkPlane_one]; ring
    exact not_collinear_of_det_ne_zero (by rw [hdet]; positivity)
  have hsec1 : IsSkewedSector C₀ A₀ B₀ H₀ := by
    refine ⟨zero_lt_one, ?_, ?_, ?_, hcol1⟩
    · simp only [mem_sphere, C₀]; rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_plane]
      simp only [A₀, mkPlane_zero, mkPlane_one, sub_zero, one_pow]; linarith
    · simp only [mem_sphere, C₀]; rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_plane]
      simp only [B₀, mkPlane_zero, mkPlane_one, sub_zero, one_pow]; ring
    · simp only [C₀]; rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_plane]
      simp only [H₀, mkPlane_zero, mkPlane_one, sub_zero, one_pow]
      nlinarith [sq_nonneg (Real.sin (2 * θ))]
  have hsec2 : IsSkewedSector C₀ C₀' A₀ H₀ := by
    refine ⟨zero_lt_one, ?_, hsec1.left_mem, hsec1.dist_center_le, hcol2⟩
    simp only [mem_sphere, C₀]; rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_plane]
    simp only [C₀', mkPlane_zero, mkPlane_one, sub_zero, one_pow]; ring
  have hsec3 : IsSkewedSector C₀ B₀ C₀' A₀ :=
    ⟨zero_lt_one, hsec1.right_mem, hsec2.left_mem, (mem_sphere.1 hsec1.left_mem).le, hcol3⟩
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩
  have hscθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hdCA : dist C₀' A₀ = 2 * Real.sin θ := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
    simp only [C₀', A₀, mkPlane_zero, mkPlane_one]; linarith [Real.cos_two_mul θ]
  have hdBA : dist B₀ A₀ = 2 * Real.cos θ := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
    simp only [B₀, A₀, mkPlane_zero, mkPlane_one]; linarith [Real.cos_two_mul θ]
  have hdBC : dist B₀ C₀' = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_two, dist_sq_plane]
    simp only [B₀, C₀', mkPlane_zero, mkPlane_one]; ring
  have hang3 : ∠ B₀ A₀ C₀' = π / 2 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, inner_plane]
    simp only [vsub_eq_sub, PiLp.sub_apply, B₀, C₀', A₀, mkPlane_zero, mkPlane_one]
    have hnum : (-1 - Real.cos (2 * θ)) * (1 - Real.cos (2 * θ)) +
        (0 - Real.sin (2 * θ)) * (0 - Real.sin (2 * θ)) = 0 := by linarith
    rw [hnum, zero_div]
  have hw3 : skewedSectorInradius C₀ B₀ C₀' A₀ = 2 * (Real.sin θ + Real.cos θ - 1) := by
    rw [skewedSectorInradius_of_mem_sphere hsec3 hsec1.left_mem, hang3]
    have hcos4 : Real.cos (π / 2 / 2) ^ 2 = 1 / 2 := by
      have : π / 2 / 2 = π / 4 := by ring
      rw [this, Real.cos_pi_div_four]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
    rw [hcos4, mkTriangle_inradius_eq hcol3]
    have hdet3 : |(B₀ 0 - A₀ 0) * (C₀' 1 - A₀ 1) - (B₀ 1 - A₀ 1) * (C₀' 0 - A₀ 0)| =
        2 * Real.sin (2 * θ) := by
      simp only [B₀, C₀', A₀, mkPlane_zero, mkPlane_one]
      have : (-1 - Real.cos (2 * θ)) * (0 - Real.sin (2 * θ)) -
          (0 - Real.sin (2 * θ)) * (1 - Real.cos (2 * θ)) = 2 * Real.sin (2 * θ) := by ring
      rw [this, abs_of_pos (by positivity)]
    rw [hdet3, hdCA, hdBA, hdBC, Real.sin_two_mul]
    have hsum_pos : 0 < Real.sin θ + Real.cos θ + 1 := by positivity
    have halg : 2 * Real.sin θ * Real.cos θ =
        (Real.sin θ + Real.cos θ - 1) * (Real.sin θ + Real.cos θ + 1) := by
      linear_combination -hscθ
    field_simp [hsum_pos.ne']
    linarith
  have hBHC_sbtw : Sbtw ℝ B₀ H₀ C₀' := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨(Real.cos (2 * θ) + 1) / 2, ⟨by linarith, by linarith⟩, plane_ext ?_ ?_⟩, ?_⟩
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, B₀, C₀', H₀, mkPlane_zero]
      ring
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, B₀, C₀', H₀, mkPlane_one]
      ring
    · intro h0
      have := congrArg (fun u : Plane ↦ u 0) h0
      simp only [B₀, C₀', mkPlane_zero] at this
      norm_num at this
  set u := π / 4 - θ / 2
  set v := θ / 2
  have hw1 : skewedSectorInradius C₀ A₀ B₀ H₀ =
      2 * Real.sin u * (Real.cos u + Real.sin u) *
        (Real.sin θ + Real.cos θ - 1) := by
    have hwr := wrFormula2 hsec1
    have hang1 : ∠ A₀ H₀ B₀ = π / 2 := by
      apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, H₀, mkPlane_zero, mkPlane_one]; ring
    have harc1 : arcAngle C₀ A₀ B₀ H₀ = π - 2 * θ := by
      have h1 := arcAngle_eq_two_mul_inscribed_angle hsec1 hsec2.left_mem hBHC_sbtw
      have hang_C' : ∠ A₀ C₀' B₀ = π / 2 - θ := by
        have hs_tri : ∠ A₀ B₀ C₀' + ∠ B₀ A₀ C₀' + ∠ A₀ C₀' B₀ = π := by
          have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A₀ hsec3.left_ne_right
          linarith [angle_comm A₀ B₀ C₀', angle_comm B₀ A₀ C₀', angle_comm A₀ C₀' B₀]
        have hang_B : ∠ A₀ B₀ C₀' = θ := by
          apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hθ0.le, by linarith⟩
          rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, ← dist_eq_norm_vsub,
            ← dist_eq_norm_vsub, inner_plane]
          rw [dist_comm A₀ B₀, hdBA, dist_comm C₀' B₀, hdBC]
          simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, C₀', mkPlane_zero, mkPlane_one]
          have hnum : (Real.cos (2 * θ) - -1) * (1 - -1) + (Real.sin (2 * θ) - 0) * (0 - 0) =
              4 * Real.cos θ ^ 2 := by linarith [Real.cos_two_mul θ]
          rw [hnum]; field_simp [hcosθ.ne']; ring
        linarith
      rw [h1, hang_C']; ring
    have hr1 : (mkTriangle hcol1).inradius =
        2 * Real.sin u * Real.cos u *
          (Real.sin θ + Real.cos θ - 1) := by
      rw [mkTriangle_inradius_eq hcol1]
      have hdet1 : |(A₀ 0 - H₀ 0) * (B₀ 1 - H₀ 1) - (A₀ 1 - H₀ 1) * (B₀ 0 - H₀ 0)| =
          Real.sin (2 * θ) * (1 + Real.cos (2 * θ)) := by
        simp only [A₀, B₀, H₀, mkPlane_zero, mkPlane_one]
        have : (Real.cos (2 * θ) - Real.cos (2 * θ)) * (0 - 0) -
            (Real.sin (2 * θ) - 0) * (-1 - Real.cos (2 * θ)) =
            Real.sin (2 * θ) * (1 + Real.cos (2 * θ)) := by ring
        rw [this, abs_of_pos (mul_pos hsin2_pos (by linarith))]
      have hdBH : dist B₀ H₀ = 2 * Real.cos θ ^ 2 := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
        simp only [B₀, H₀, mkPlane_zero, mkPlane_one]
        have := Real.cos_two_mul θ; nlinarith
      have hdAH : dist A₀ H₀ = 2 * Real.sin θ * Real.cos θ := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
        simp only [A₀, H₀, mkPlane_zero, mkPlane_one]
        rw [Real.sin_two_mul]; ring
      have h1cos : 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 := by
        have := Real.cos_two_mul θ; linarith
      rw [hdet1, hdBH, hdAH, dist_comm A₀ B₀, hdBA, Real.sin_two_mul, h1cos]
      have hsin_u : 2 * Real.sin u * Real.cos u = Real.cos θ := by
        have hs := Real.sin_two_mul u
        have hdiv : 2 * u = π / 2 - θ := by dsimp only [u]; ring
        rw [hdiv, Real.sin_pi_div_two_sub] at hs
        exact hs.symm
      have hden_pos : 0 < 2 * Real.cos θ ^ 2 + 2 * Real.sin θ * Real.cos θ + 2 * Real.cos θ := by
        positivity
      field_simp [hden_pos.ne']
      calc
        Real.sin θ * Real.cos θ ^ 2 =
            (Real.cos θ / 2) * (2 * Real.sin θ * Real.cos θ) := by ring
        _ = (Real.sin u * Real.cos u) *
              ((Real.sin θ + Real.cos θ) ^ 2 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by
            rw [← hsin_u]; ring
        _ = (Real.cos θ + Real.sin θ + 1) * Real.sin u * Real.cos u *
              (Real.sin θ + Real.cos θ - 1) := by
            rw [hscθ]; ring
    have hr1_pos : 0 < (mkTriangle hcol1).inradius := Affine.Simplex.inradius_pos _
    rw [div_eq_iff hr1_pos.ne', hang1, harc1, hr1] at hwr
    have htan4 : Real.tan (π / 2 / 2) = 1 := by
      have : π / 2 / 2 = π / 4 := by ring
      rw [this, Real.tan_pi_div_four]
    have hdiv4 : (π - 2 * θ) / 4 = u := by dsimp only [u]; ring
    have hcos_u : Real.cos u ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩).ne'
    rw [hwr, htan4, one_mul, hdiv4, Real.tan_eq_sin_div_cos]
    field_simp [hcos_u]
  have hw2 : skewedSectorInradius C₀ C₀' A₀ H₀ =
      2 * Real.sin v * (Real.cos v + Real.sin v) *
        (Real.sin θ + Real.cos θ - 1) := by
    have hwr := wrFormula2 hsec2
    have hang2 : ∠ C₀' H₀ A₀ = π / 2 := by
      apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [Real.cos_pi_div_two, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, inner_plane]
      simp only [vsub_eq_sub, PiLp.sub_apply, C₀', A₀, H₀, mkPlane_zero, mkPlane_one]; ring
    have harc2 : arcAngle C₀ C₀' A₀ H₀ = 2 * θ := by
      rw [← arcAngle_symm hsec2]
      have h1 := arcAngle_eq_two_mul_inscribed_angle hsec2.symm hsec1.right_mem hBHC_sbtw.symm
      have hang_B : ∠ C₀' B₀ A₀ = θ := by
        apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hθ0.le, by linarith⟩
        rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, ← dist_eq_norm_vsub,
          ← dist_eq_norm_vsub, inner_plane]
        simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, C₀', mkPlane_zero, mkPlane_one]
        rw [dist_comm C₀' B₀, hdBC, dist_comm A₀ B₀, hdBA]
        have hnum : (1 - -1) * (Real.cos (2 * θ) - -1) + (0 - 0) * (Real.sin (2 * θ) - 0) =
            4 * Real.cos θ ^ 2 := by linarith [Real.cos_two_mul θ]
        rw [hnum]; field_simp [hcosθ.ne']; ring
      rw [h1, angle_comm A₀ B₀ C₀', hang_B]
    have hr2 : (mkTriangle hcol2).inradius =
        2 * Real.sin v * Real.cos v *
          (Real.sin θ + Real.cos θ - 1) := by
      rw [mkTriangle_inradius_eq hcol2]
      have hdet2 : |(C₀' 0 - H₀ 0) * (A₀ 1 - H₀ 1) - (C₀' 1 - H₀ 1) * (A₀ 0 - H₀ 0)| =
          Real.sin (2 * θ) * (1 - Real.cos (2 * θ)) := by
        simp only [C₀', A₀, H₀, mkPlane_zero, mkPlane_one]
        have : (1 - Real.cos (2 * θ)) * (Real.sin (2 * θ) - 0) -
            (0 - 0) * (Real.cos (2 * θ) - Real.cos (2 * θ)) =
            Real.sin (2 * θ) * (1 - Real.cos (2 * θ)) := by ring
        rw [this, abs_of_pos (by positivity)]
      have hdCH : dist C₀' H₀ = 2 * Real.sin θ ^ 2 := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
        simp only [C₀', H₀, mkPlane_zero, mkPlane_one]
        have := Real.cos_two_mul θ; nlinarith
      have hdAH : dist A₀ H₀ = 2 * Real.sin θ * Real.cos θ := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
        simp only [A₀, H₀, mkPlane_zero, mkPlane_one]
        rw [Real.sin_two_mul]; ring
      have h1cos : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
        have := Real.cos_two_mul θ; linarith
      rw [hdet2, hdCH, hdAH, hdCA, Real.sin_two_mul, h1cos]
      have hden_pos : 0 < 2 * Real.sin θ ^ 2 + 2 * Real.sin θ * Real.cos θ + 2 * Real.sin θ := by
        positivity
      have hsin_half : 2 * Real.sin v * Real.cos v = Real.sin θ := by
        have hs := Real.sin_two_mul v
        have hdiv : 2 * v = θ := by dsimp only [v]; ring
        rw [hdiv] at hs
        exact hs.symm
      field_simp [hden_pos.ne']
      calc
        Real.sin θ ^ 2 * Real.cos θ =
            (Real.sin θ / 2) * (2 * Real.sin θ * Real.cos θ) := by ring
        _ = (Real.sin v * Real.cos v) *
              ((Real.sin θ + Real.cos θ) ^ 2 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by
            rw [← hsin_half]; ring
        _ = (Real.cos θ + Real.sin θ + 1) * Real.sin v * Real.cos v *
              (Real.sin θ + Real.cos θ - 1) := by
            rw [hscθ]; ring
    have hr2_pos : 0 < (mkTriangle hcol2).inradius := Affine.Simplex.inradius_pos _
    rw [div_eq_iff hr2_pos.ne', hang2, harc2, hr2] at hwr
    have htan4 : Real.tan (π / 2 / 2) = 1 := by
      have : π / 2 / 2 = π / 4 := by ring
      rw [this, Real.tan_pi_div_four]
    have hdiv4 : 2 * θ / 4 = v := by dsimp only [v]; ring
    have hcos_v : Real.cos v ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩).ne'
    rw [hwr, htan4, one_mul, hdiv4, Real.tan_eq_sin_div_cos]
    field_simp [hcos_v]
  rw [hw1, hw2, hw3]
  have huv : 2 * u + 2 * v = π / 2 := by dsimp only [u, v]; ring
  have htrig_sum :
      2 * Real.sin u * (Real.cos u + Real.sin u) +
        2 * Real.sin v * (Real.cos v + Real.sin v) = 2 := by
    have hs2u := Real.sin_two_mul u
    have hc2u := Real.cos_two_mul u
    have hscu := Real.sin_sq_add_cos_sq u
    have hs2v := Real.sin_two_mul v
    have hc2v := Real.cos_two_mul v
    have hscv := Real.sin_sq_add_cos_sq v
    have hs_comp : Real.sin (2 * v) = Real.cos (2 * u) := by
      have : 2 * v = π / 2 - 2 * u := by linarith
      rw [this, Real.sin_pi_div_two_sub]
    have hc_comp : Real.cos (2 * v) = Real.sin (2 * u) := by
      have : 2 * v = π / 2 - 2 * u := by linarith
      rw [this, Real.cos_pi_div_two_sub]
    linarith
  calc
    2 * Real.sin u * (Real.cos u + Real.sin u) * (Real.sin θ + Real.cos θ - 1) +
        2 * Real.sin v * (Real.cos v + Real.sin v) * (Real.sin θ + Real.cos θ - 1)
        = (2 * Real.sin u * (Real.cos u + Real.sin u) +
            2 * Real.sin v * (Real.cos v + Real.sin v)) * (Real.sin θ + Real.cos θ - 1) := by
          ring
    _ = 2 * (Real.sin θ + Real.cos θ - 1) := by rw [htrig_sum]

/-- **Yamamoto's 1841 right-triangle curvilinear inradii identity** (`arXiv:2101.02593v1`,
Section 1, Figure `fig:Yamamoto`): let `ABC` be a right triangle with `∠ B A C = π / 2`
inscribed in circle `C_circ`, and let `H` be the foot of the altitude from `A` to `BC`
(`Sbtw ℝ B H C` and `⟪A -ᵥ H, C -ᵥ B⟫ = 0`). Let `r₁`, `r₂`, and `r₃` be the inradii of the
skewed sectors `BHA`, `AHC`, and `CAB` on `C_circ`. Then `r₁ + r₂ = r₃`. -/
theorem yamamoto_right_triangle_inradii {C_circ : Sphere Plane} {A B C H : Plane}
    (hR : 0 < C_circ.radius)
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ)
    (hright : ∠ B A C = π / 2)
    (hH_btw : Sbtw ℝ B H C)
    (hH_perp : ⟪A -ᵥ H, C -ᵥ B⟫ = 0) :
    skewedSectorInradius C_circ A B H + skewedSectorInradius C_circ C A H =
      skewedSectorInradius C_circ B C A := by
  have hBC_ne : B ≠ C := hH_btw.left_ne_right
  have hCB_norm_ne : ‖C -ᵥ B‖ ≠ 0 := norm_ne_zero_iff.2 (vsub_ne_zero.2 hBC_ne.symm)
  obtain ⟨t_H, _, ht_H⟩ := hH_btw.wbtw
  have hAB_ne : A ≠ B := fun hab ↦ by
    have hHB : H -ᵥ B = t_H • (C -ᵥ B) := by
      rw [← ht_H, AffineMap.lineMap_apply, vadd_vsub]
    have hAH : A -ᵥ H = (-t_H) • (C -ᵥ B) := by
      rw [hab, ← neg_vsub_eq_vsub_rev, hHB, neg_smul]
    rw [hAH, real_inner_smul_left, real_inner_self_eq_norm_sq] at hH_perp
    rcases mul_eq_zero.1 hH_perp with hnt | hnorm
    · have ht0 : t_H = 0 := neg_eq_zero.1 hnt
      apply hH_btw.left_ne
      rw [← ht_H, ht0, AffineMap.lineMap_apply_zero]
    · exact hCB_norm_ne (sq_eq_zero_iff.1 hnorm)
  have hAC_ne : A ≠ C := fun hac ↦ by
    have hHC : H -ᵥ C = (t_H - 1) • (C -ᵥ B) := by
      rw [← ht_H, AffineMap.lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev B C]
      module
    have hAH : A -ᵥ H = (1 - t_H) • (C -ᵥ B) := by
      rw [hac, ← neg_vsub_eq_vsub_rev, hHC, ← neg_smul, neg_sub]
    rw [hAH, real_inner_smul_left, real_inner_self_eq_norm_sq] at hH_perp
    rcases mul_eq_zero.1 hH_perp with h1t | hnorm
    · have ht1 : t_H = 1 := (sub_eq_zero.1 h1t).symm
      apply hH_btw.right_ne
      rw [← ht_H, ht1, AffineMap.lineMap_apply_one]
    · exact hCB_norm_ne (sq_eq_zero_iff.1 hnorm)
  have hBC_diam : dist B C = 2 * C_circ.radius := by
    rw [chord_dist_eq_two_mul_radius_mul_sin hR hB hC hA hBC_ne hAB_ne.symm hAC_ne.symm,
      hright, Real.sin_pi_div_two, mul_one]
  have hmid_BC : midpoint ℝ B C = C_circ.center := by
    have hd1 : dist B C_circ.center ^ 2 = C_circ.radius ^ 2 := by rw [mem_sphere.1 hB]
    have hd2 : dist C C_circ.center ^ 2 = C_circ.radius ^ 2 := by rw [mem_sphere.1 hC]
    have hdBC_sq : dist B C ^ 2 = 4 * C_circ.radius ^ 2 := by rw [hBC_diam]; ring
    rw [dist_sq_plane] at hd1
    rw [dist_sq_plane] at hd2
    rw [dist_sq_plane] at hdBC_sq
    have hnorm0 : dist (midpoint ℝ B C) C_circ.center ^ 2 = 0 := by
      rw [dist_sq_plane, midpoint_eq_smul_add]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, invOf_eq_inv]
      linarith [show 4 * (((2 : ℝ)⁻¹ * (B 0 + C 0) - C_circ.center 0) ^ 2 +
        ((2 : ℝ)⁻¹ * (B 1 + C 1) - C_circ.center 1) ^ 2) =
        2 * ((B 0 - C_circ.center 0) ^ 2 + (B 1 - C_circ.center 1) ^ 2) +
        2 * ((C 0 - C_circ.center 0) ^ 2 + (C 1 - C_circ.center 1) ^ 2) -
        ((B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2) by ring]
    exact dist_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
  have hrinv_pos : 0 < C_circ.radius⁻¹ := inv_pos.2 hR
  set Hom := AffineMap.homothety C_circ.center C_circ.radius⁻¹
  have hHom_center : Hom C_circ.center = C_circ.center :=
    AffineMap.homothety_apply_same C_circ.center C_circ.radius⁻¹
  have hnot_col_BAC : ¬ Collinear ℝ ({B, C, A} : Set Plane) := by
    intro hcol
    have hA_mem : A ∈ ({B, C, A} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hA_mem] at hcol
    rcases hcol with ⟨v, hv⟩
    rcases hv B (by simp) with ⟨r₁, hr₁⟩
    rcases hv C (by simp) with ⟨r₂, hr₂⟩
    have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ hAB_ne (by simp [hr₁, h0])
    have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ hAC_ne (by simp [hr₂, h0])
    have hv_ne : v ≠ 0 := fun hv0 ↦ hAB_ne (by simp [hr₁, hv0])
    have hB_sub : B -ᵥ A = r₁ • v := by rw [hr₁]; simp
    have hC_sub : C -ᵥ A = r₂ • v := by rw [hr₂]; simp
    have hcos : Real.cos (∠ B A C) = 0 := by rw [hright, Real.cos_pi_div_two]
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, hB_sub, hC_sub,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, norm_smul] at hcos
    have hden_ne : (‖r₁‖ * ‖v‖) * (‖r₂‖ * ‖v‖) ≠ 0 := by
      have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv_ne
      positivity
    rw [div_eq_zero_iff] at hcos
    rcases hcos with hnum | hden
    · rcases mul_eq_zero.1 hnum with hr1 | h2
      · exact hr₁_ne hr1
      · rcases mul_eq_zero.1 h2 with hr2 | hv2
        · exact hr₂_ne hr2
        · exact hv_ne (norm_eq_zero.1 (sq_eq_zero_iff.1 hv2))
    · exact hden_ne hden
  have hsec_BAC : IsSkewedSector C_circ B C A :=
    ⟨hR, hB, hC, (mem_sphere.1 hA).le, hnot_col_BAC⟩
  obtain ⟨T, φ, x₀, y₀, hφ0, hφπ, _, hA_below, hTC, hTB, hTC', hTA⟩ := exists_std_position hsec_BAC
  have hmid_std : midpoint ℝ (T (Hom B)) (T (Hom C)) = mkPlane 0 0 := by
    have hT_mid : T (midpoint ℝ (Hom B) (Hom C)) = midpoint ℝ (T (Hom B)) (T (Hom C)) :=
      T.toAffineEquiv.map_midpoint (Hom B) (Hom C)
    have hmid_hom : midpoint ℝ (Hom B) (Hom C) = Hom (midpoint ℝ B C) := by
      simp [Hom, AffineMap.homothety_apply, midpoint_eq_smul_add]; module
    rw [← hT_mid, hmid_hom, hmid_BC, hHom_center, hTC]
  have hcosφ : Real.cos φ = 0 := by
    have h1 := congrArg (fun u : Plane ↦ u 1) hmid_std
    rw [hTB, hTC'] at h1
    simp only [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, mkPlane_one,
      smul_eq_mul, invOf_eq_inv] at h1
    linarith
  have hsinφ : Real.sin φ = 1 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hcosφ] at hsc
    have hs_pos := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
    nlinarith
  have hA_unit : x₀ ^ 2 + y₀ ^ 2 = 1 := by
    have hd : dist (mkPlane x₀ y₀) (mkPlane 0 0) = 1 := by
      rw [← hTC, ← hTA, ← hHom_center, T.isometry.dist_eq, hHom_center]
      change dist (AffineMap.homothety C_circ.center C_circ.radius⁻¹ A) C_circ.center = 1
      rw [dist_homothety_center C_circ.center hrinv_pos, mem_sphere.1 hA, inv_mul_cancel₀ hR.ne']
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_plane] at hd
    simp only [mkPlane_zero, mkPlane_one, sub_zero, one_pow] at hd
    exact hd
  let reflY : Plane ≃ₗᵢ[ℝ] Plane :=
    { toFun := fun v ↦ mkPlane (v 0) (-v 1)
      invFun := fun v ↦ mkPlane (v 0) (-v 1)
      left_inv := fun v ↦ plane_ext rfl (neg_neg _)
      right_inv := fun v ↦ plane_ext rfl (neg_neg _)
      map_add' := fun u v ↦ plane_ext rfl (by simp [add_comm])
      map_smul' := fun r v ↦ plane_ext rfl (by simp)
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_plane, norm_sq_plane]
        simp }
  let T' : Plane ≃ᵃⁱ[ℝ] Plane := T.trans reflY.toAffineIsometryEquiv
  have hT'_O : T' (Hom C_circ.center) = mkPlane 0 0 := by
    change reflY (T (Hom C_circ.center)) = mkPlane 0 0
    rw [hHom_center, hTC]; apply plane_ext <;> simp [reflY]
  have hT'_B : T' (Hom B) = mkPlane (-1) 0 := by
    change reflY (T (Hom B)) = mkPlane (-1) 0
    rw [hTB, hsinφ, hcosφ]; apply plane_ext <;> simp [reflY]
  have hT'_C : T' (Hom C) = mkPlane 1 0 := by
    change reflY (T (Hom C)) = mkPlane 1 0
    rw [hTC', hsinφ, hcosφ]; apply plane_ext <;> simp [reflY]
  have hT'_A : T' (Hom A) = mkPlane x₀ (-y₀) := by
    change reflY (T (Hom A)) = mkPlane x₀ (-y₀)
    rw [hTA]; apply plane_ext <;> simp [reflY]
  have hy0_neg : y₀ < 0 := by linarith
  have hx0_lt1 : x₀ < 1 := by nlinarith [sq_pos_of_ne_zero hy0_neg.ne]
  have hx0_gt : -1 < x₀ := by
    by_contra hle; push Not at hle
    have : 1 ≤ (-x₀) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [sq_pos_of_ne_zero hy0_neg.ne, show (-x₀) ^ 2 = x₀ ^ 2 by ring]
  set θ := Real.arccos x₀ / 2
  have hθ0 : 0 < θ := half_pos (Real.arccos_pos.2 hx0_lt1)
  have hθπ : θ < π / 2 := by
    have := Real.arccos_lt_pi.2 hx0_gt
    dsimp only [θ]; linarith
  have h2θ_eq : 2 * θ = Real.arccos x₀ := by dsimp only [θ]; ring
  have hcos2θ : Real.cos (2 * θ) = x₀ := by
    rw [h2θ_eq]; exact Real.cos_arccos hx0_gt.le hx0_lt1.le
  have hsin2θ : Real.sin (2 * θ) = -y₀ := by
    have hpos : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsc := Real.sin_sq_add_cos_sq (2 * θ)
    rw [hcos2θ] at hsc
    nlinarith
  have hT'_A' : T' (Hom A) = mkPlane (Real.cos (2 * θ)) (Real.sin (2 * θ)) := by
    rw [hT'_A, hcos2θ, hsin2θ]
  have hT'_H : T' (Hom H) = mkPlane (Real.cos (2 * θ)) 0 := by
    have hH_line : T' (Hom H) ∈ line[ℝ, mkPlane (-1) 0, mkPlane 1 0] := by
      rw [← hT'_B, ← hT'_C]
      have hmem : Hom H ∈ line[ℝ, Hom B, Hom C] := by
        let e : Plane ≃ᵃ[ℝ] Plane :=
          AffineEquiv.homothetyUnitsMulHom C_circ.center (Units.mk0 C_circ.radius⁻¹ hrinv_pos.ne')
        have hpair : ({Hom B, Hom C} : Set Plane) = (e : Plane →ᵃ[ℝ] Plane) '' {B, C} := by
          ext z; simp [e, Hom]
        rw [hpair, ← AffineSubspace.map_span]
        exact AffineSubspace.mem_map_of_mem (e : Plane →ᵃ[ℝ] Plane) hH_btw.1.mem_affineSpan
      have hpair' : ({T' (Hom B), T' (Hom C)} : Set Plane) =
          (T'.toAffineEquiv : Plane →ᵃ[ℝ] Plane) '' {Hom B, Hom C} := by
        ext z; simp
      rw [hpair', ← AffineSubspace.map_span]
      exact AffineSubspace.mem_map_of_mem (T'.toAffineEquiv : Plane →ᵃ[ℝ] Plane) hmem
    have hy_H : (T' (Hom H)) 1 = 0 := by
      have hH_mk : mkPlane ((T' (Hom H)) 0) ((T' (Hom H)) 1) ∈
          line[ℝ, mkPlane (-1) 0, mkPlane 1 0] := by
        have heq : mkPlane ((T' (Hom H)) 0) ((T' (Hom H)) 1) = T' (Hom H) := plane_ext rfl rfl
        rw [heq]; exact hH_line
      rcases mem_line_mkPlane_iff.1 hH_mk with ⟨t, _, ht1⟩
      linarith
    have hx_H : (T' (Hom H)) 0 = Real.cos (2 * θ) := by
      have hortho : ⟪T' (Hom A) -ᵥ T' (Hom H), T' (Hom C) -ᵥ T' (Hom B)⟫ = 0 := by
        have hv1 : T' (Hom A) -ᵥ T' (Hom H) = T'.linearIsometryEquiv (Hom A -ᵥ Hom H) := by
          conv_lhs => rw [← vsub_vadd (Hom A) (Hom H), AffineIsometryEquiv.map_vadd, vadd_vsub]
        have hv2 : T' (Hom C) -ᵥ T' (Hom B) = T'.linearIsometryEquiv (Hom C -ᵥ Hom B) := by
          conv_lhs => rw [← vsub_vadd (Hom C) (Hom B), AffineIsometryEquiv.map_vadd, vadd_vsub]
        rw [hv1, hv2, T'.linearIsometryEquiv.inner_map_map]
        have h1 : Hom A -ᵥ Hom H = C_circ.radius⁻¹ • (A -ᵥ H) := by
          simp [Hom, AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
        have h2 : Hom C -ᵥ Hom B = C_circ.radius⁻¹ • (C -ᵥ B) := by
          simp [Hom, AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
        rw [h1, h2, real_inner_smul_left, real_inner_smul_right, hH_perp, mul_zero, mul_zero]
      rw [hT'_A', hT'_B, hT'_C, inner_plane] at hortho
      simp only [vsub_eq_sub, PiLp.sub_apply, mkPlane_zero, mkPlane_one, hy_H] at hortho
      linarith
    exact plane_ext hx_H hy_H
  have hC_std : (⟨T' (Hom C_circ.center), (1 : ℝ)⟩ : Sphere Plane) = ⟨mkPlane 0 0, 1⟩ :=
    Sphere.ext hT'_O rfl
  have hH_dist : dist H C_circ.center ≤ C_circ.radius := by
    have hT'_H_norm : dist (T' (Hom H)) (mkPlane 0 0) ≤ 1 := by
      rw [hT'_H, ← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_plane]
      simp only [mkPlane_zero, mkPlane_one, sub_zero, one_pow, zero_pow two_ne_zero, add_zero]
      linarith [sq_nonneg (Real.sin (2 * θ)), Real.sin_sq_add_cos_sq (2 * θ)]
    rw [← hT'_O, T'.isometry.dist_eq, hHom_center,
      dist_homothety_center C_circ.center hrinv_pos] at hT'_H_norm
    have := mul_le_mul_of_nonneg_left hT'_H_norm hR.le
    rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_one] at this
  have hA_not : A ∉ line[ℝ, B, C] := fun ha ↦ hnot_col_BAC (by
    have hset : ({B, C, A} : Set Plane) = insert A {B, C} := by ext x; simp [or_comm, or_left_comm]
    rw [hset, collinear_insert_iff_of_mem_affineSpan ha]
    exact collinear_pair ℝ B C)
  have h1_sec1 : IsSkewedSector ⟨C_circ.center, 1⟩ (Hom A) (Hom B) (Hom H) := by
    have hnot_col1 : ¬ Collinear ℝ ({A, B, H} : Set Plane) := by
      intro hcol
      have hH_ne_B : H ≠ B := hH_btw.left_ne.symm
      apply hA_not
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem A (Set.mem_insert B {H}))] at hcol
      rcases hcol with ⟨v, hv⟩
      rcases hv A (by simp) with ⟨t₁, ht₁⟩
      rcases hv H (by simp) with ⟨t₂, ht₂⟩
      have ht₂_ne : t₂ ≠ 0 := fun h0 ↦ hH_ne_B (by simp [ht₂, h0])
      have hH_mem_BC : H ∈ line[ℝ, B, C] := hH_btw.1.mem_affineSpan
      rw [← vsub_vadd H B, vadd_left_mem_affineSpan_pair] at hH_mem_BC
      rcases hH_mem_BC with ⟨s₀, hs₀⟩
      rw [← vsub_vadd A B, vadd_left_mem_affineSpan_pair]
      refine ⟨(t₁ / t₂) * s₀, ?_⟩
      have hH_sub : H -ᵥ B = t₂ • v := by rw [ht₂]; simp
      have hA_sub : A -ᵥ B = t₁ • v := by rw [ht₁]; simp
      rw [mul_smul, hs₀, hH_sub, hA_sub, smul_smul, div_mul_cancel₀ _ ht₂_ne]
    have hs := (isSkewedSector_homothety_iff C_circ.center hrinv_pos C_circ A B H).2
      ⟨hR, hA, hB, hH_dist, hnot_col1⟩
    simpa [Hom, inv_mul_cancel₀ hR.ne'] using hs
  have h1_sec2 : IsSkewedSector ⟨C_circ.center, 1⟩ (Hom C) (Hom A) (Hom H) := by
    have hnot_col2 : ¬ Collinear ℝ ({C, A, H} : Set Plane) := by
      intro hcol
      have hH_ne_C : H ≠ C := hH_btw.right_ne.symm
      apply hA_not
      rw [collinear_iff_of_mem (Set.mem_insert C {A, H})] at hcol
      rcases hcol with ⟨v, hv⟩
      rcases hv A (by simp) with ⟨t₁, ht₁⟩
      rcases hv H (by simp) with ⟨t₂, ht₂⟩
      have ht₂_ne : t₂ ≠ 0 := fun h0 ↦ hH_ne_C (by simp [ht₂, h0])
      have hH_mem_CB : H ∈ line[ℝ, C, B] := by
        rw [affineSpan_pair_comm]; exact hH_btw.1.mem_affineSpan
      rw [← vsub_vadd H C, vadd_left_mem_affineSpan_pair] at hH_mem_CB
      rcases hH_mem_CB with ⟨s₀, hs₀⟩
      have hline_CB : line[ℝ, B, C] = line[ℝ, C, B] := affineSpan_pair_comm
      rw [hline_CB, ← vsub_vadd A C, vadd_left_mem_affineSpan_pair]
      refine ⟨(t₁ / t₂) * s₀, ?_⟩
      have hH_sub : H -ᵥ C = t₂ • v := by rw [ht₂]; simp
      have hA_sub : A -ᵥ C = t₁ • v := by rw [ht₁]; simp
      rw [mul_smul, hs₀, hH_sub, hA_sub, smul_smul, div_mul_cancel₀ _ ht₂_ne]
    have hs := (isSkewedSector_homothety_iff C_circ.center hrinv_pos C_circ C A H).2
      ⟨hR, hC, hA, hH_dist, hnot_col2⟩
    simpa [Hom, inv_mul_cancel₀ hR.ne'] using hs
  have h1_sec3 : IsSkewedSector ⟨C_circ.center, 1⟩ (Hom B) (Hom C) (Hom A) := by
    have hs := (isSkewedSector_homothety_iff C_circ.center hrinv_pos C_circ B C A).2 hsec_BAC
    simpa [Hom, inv_mul_cancel₀ hR.ne'] using hs
  have hw1_rel : skewedSectorInradius C_circ A B H =
      C_circ.radius * skewedSectorInradius ⟨mkPlane 0 0, 1⟩
        (mkPlane (Real.cos (2 * θ)) (Real.sin (2 * θ))) (mkPlane (-1) 0)
        (mkPlane (Real.cos (2 * θ)) 0) := by
    have hw1 : skewedSectorInradius ⟨C_circ.center, 1⟩ (Hom A) (Hom B) (Hom H) =
        C_circ.radius⁻¹ * skewedSectorInradius C_circ A B H := by
      have hs := skewedSectorInradius_homothety C_circ.center hrinv_pos
        ((isSkewedSector_homothety_iff C_circ.center hrinv_pos C_circ A B H).1 (by
          simpa [Hom, inv_mul_cancel₀ hR.ne'] using h1_sec1))
      simpa [Hom, inv_mul_cancel₀ hR.ne'] using hs
    have hw0 := skewedSectorInradius_map T' h1_sec1
    dsimp only at hw0
    rw [← hHom_center, hC_std, hT'_A', hT'_B, hT'_H] at hw0
    rw [hHom_center] at hw0
    rw [hw0, hw1, mul_inv_cancel_left₀ hR.ne']
  have hw2_rel : skewedSectorInradius C_circ C A H =
      C_circ.radius * skewedSectorInradius ⟨mkPlane 0 0, 1⟩
        (mkPlane 1 0) (mkPlane (Real.cos (2 * θ)) (Real.sin (2 * θ)))
        (mkPlane (Real.cos (2 * θ)) 0) := by
    have hw1 : skewedSectorInradius ⟨C_circ.center, 1⟩ (Hom C) (Hom A) (Hom H) =
        C_circ.radius⁻¹ * skewedSectorInradius C_circ C A H := by
      have hs := skewedSectorInradius_homothety C_circ.center hrinv_pos
        ((isSkewedSector_homothety_iff C_circ.center hrinv_pos C_circ C A H).1 (by
          simpa [Hom, inv_mul_cancel₀ hR.ne'] using h1_sec2))
      simpa [Hom, inv_mul_cancel₀ hR.ne'] using hs
    have hw0 := skewedSectorInradius_map T' h1_sec2
    dsimp only at hw0
    rw [← hHom_center, hC_std, hT'_C, hT'_A', hT'_H] at hw0
    rw [hHom_center] at hw0
    rw [hw0, hw1, mul_inv_cancel_left₀ hR.ne']
  have hw3_rel : skewedSectorInradius C_circ B C A =
      C_circ.radius * skewedSectorInradius ⟨mkPlane 0 0, 1⟩
        (mkPlane (-1) 0) (mkPlane 1 0)
        (mkPlane (Real.cos (2 * θ)) (Real.sin (2 * θ))) := by
    have hw1 : skewedSectorInradius ⟨C_circ.center, 1⟩ (Hom B) (Hom C) (Hom A) =
        C_circ.radius⁻¹ * skewedSectorInradius C_circ B C A := by
      have hs := skewedSectorInradius_homothety C_circ.center hrinv_pos hsec_BAC
      simpa [Hom, inv_mul_cancel₀ hR.ne'] using hs
    have hw0 := skewedSectorInradius_map T' h1_sec3
    dsimp only at hw0
    rw [← hHom_center, hC_std, hT'_B, hT'_C, hT'_A'] at hw0
    rw [hHom_center] at hw0
    rw [hw0, hw1, mul_inv_cancel_left₀ hR.ne']
  rw [hw1_rel, hw2_rel, hw3_rel, ← mul_add, yamamoto_unit_circle hθ0 hθπ]

end Papers.arxiv_2101_02593
