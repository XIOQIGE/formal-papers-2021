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

public import Papers.arxiv_2101_02593.WedgeAndYamamoto

/-!
# Relationships Between the Incircles of Two Skewed Sectors

This module formalizes Section 4 of `arXiv:2101.02593v1` (Theorems 4.1–4.4), together with the
segment-height (sagitta) tangent identity `tan(θ₁ / 4) = 2 * d / c` and intersecting-chord
geometry:

* `segmentHeight_map`, `segmentHeight_homothety`, and `tan_quarter_arcAngle_eq`:
  transformation laws for `segmentHeight` and the identity `tan(θ₁ / 4) = 2 * d / c`.
* `dist_lt_of_sbtw_sphere` and `chords_intersect_props`: strict interiority of chord
  intersection points and non-collinearity / inscribed-angle equalities for intersecting chords.
* `rrFormula` (Theorem 4.3, `thm:rrFormula`): `r₁ / r₂ = a₁ / a₂` for triangles formed by
  intersecting chords of a circle.
* `wwFormula` (Theorem 4.2, `thm:wwFormula`): `w₁ / w₂ = tan(θ₁ / 4) / tan(θ₂ / 4)` for the
  skewed sectors formed by intersecting chords.
* `aichi1844Trig` (Theorem 4.1, `thm:Aichi1844trig`): `w₁ / w₂ = tan(∠ BCD / 2) / tan(∠ ADC / 2)`.
* `sagittaeFormula` (Theorem 4.4, `thm:sagittae`): `w₁ / w₂ = (v₁ * a₂) / (v₂ * a₁)`.

## Main declarations

* `Papers.arxiv_2101_02593.tan_quarter_arcAngle_eq`
* `Papers.arxiv_2101_02593.dist_lt_of_sbtw_sphere`
* `Papers.arxiv_2101_02593.rrFormula`
* `Papers.arxiv_2101_02593.wwFormula`
* `Papers.arxiv_2101_02593.wwFormula_text_counterexample`
* `Papers.arxiv_2101_02593.aichi1844Trig`
* `Papers.arxiv_2101_02593.sagittaeFormula`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Section 4):
  - Theorem 4.1 (``, Figure `fig:Aichi1844trig`).
  - Theorem 4.2 (``, Figure `fig:wwFormula`).
  - Theorem 4.3 (``, Figure `fig:rrFormula`).
  - Theorem 4.4 (``, Figure `fig:sagittae`).

## Formalization Notes

* In `thm:wwFormula`, the text prints `where m(\arc{C}{A})=\theta_1 and m(\arc{D}{B})=\theta_2`,
  swapping the two arc labels relative to Figure `fig:wwFormula`, Theorem 4.1 (`thm:Aichi1844trig`),
  and the proof of Theorem 3.3 (`thm:Aichi1844`). Here `θ₁` is the arc angle of skewed sector
  `DEB` (arc `DB`) and `θ₂` is the arc angle of skewed sector `AEC` (arc `AC`), matching
  Figure `fig:wwFormula`; `wwFormula_text_counterexample` exhibits a concrete circle and
  intersecting chords falsifying the literal prose ratio.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

/-- Affine-isometry invariance of `segmentHeight`. -/
lemma segmentHeight_map (f : Plane ≃ᵃⁱ[ℝ] Plane) (C : Sphere Plane) (A B P : Plane) :
    segmentHeight ⟨f C.center, C.radius⟩ (f A) (f B) (f P) = segmentHeight C A B P := by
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
  rw [segmentHeight_def, segmentHeight_def, arcMidpoint_def, arcMidpoint_def]
  dsimp only
  have hmid_pt : midpoint ℝ (f A) (f B) = f (midpoint ℝ A B) :=
    (f.toAffineEquiv.map_midpoint A B).symm
  have hmid_arc : f C.center + C.radius • f.linearIsometryEquiv (arcUnitNormal A B P) =
      f (C.center + C.radius • arcUnitNormal A B P) := by
    conv_rhs => rw [add_comm, ← vadd_eq_add, f.map_vadd, map_smul, vadd_eq_add, add_comm]
  rw [hun, hmid_pt, hmid_arc, f.isometry.dist_eq]

/-- Positive homothety scaling of `segmentHeight`. -/
lemma segmentHeight_homothety (O : Plane) {r : ℝ} (hr : 0 < r)
    (C : Sphere Plane) (A B P : Plane) :
    segmentHeight ⟨AffineMap.homothety O r C.center, r * C.radius⟩
      (AffineMap.homothety O r A) (AffineMap.homothety O r B) (AffineMap.homothety O r P) =
      r * segmentHeight C A B P := by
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
      rw [hnorm_ba, hba, mul_inv, smul_smul, mul_assoc, mul_left_comm,
        inv_mul_cancel₀ hr.ne', mul_one]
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
    rw [hv, hnorm_v, mul_inv, smul_smul, mul_assoc, mul_left_comm,
      inv_mul_cancel₀ hr.ne', mul_one]
  rw [segmentHeight_def, segmentHeight_def, arcMidpoint_def, arcMidpoint_def]
  dsimp only
  rw [hun]
  have hmid_pt : midpoint ℝ (H A) (H B) = H (midpoint ℝ A B) :=
    (AffineMap.map_midpoint H A B).symm
  have hmid_arc : H C.center + (r * C.radius) • arcUnitNormal A B P =
      H (C.center + C.radius • arcUnitNormal A B P) := by
    simp only [H, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, smul_add,
      smul_sub, smul_smul]
    module
  rw [hmid_pt, hmid_arc, dist_eq_norm, dist_eq_norm]
  have hdiff : H (midpoint ℝ A B) - H (C.center + C.radius • arcUnitNormal A B P) =
      r • (midpoint ℝ A B - (C.center + C.radius • arcUnitNormal A B P)) := by
    simp only [H, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, smul_add,
      smul_sub, smul_smul]
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg hr.le]

/-- Sagitta-chord tangent identity: for any skewed sector `APB` with arc angle `θ₁`, chord length
`c = dist A B`, and segment height `d = segmentHeight C A B P`, `tan(θ₁ / 4) = 2 * d / c`. -/
lemma tan_quarter_arcAngle_eq {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    Real.tan (arcAngle C A B P / 4) = 2 * segmentHeight C A B P / dist A B := by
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
  have hseg_rel : segmentHeight C A B P = C.radius * (1 - Real.cos φ) := by
    have hsegH : segmentHeight ⟨C.center, 1⟩ (H A) (H B) (H P) =
        C.radius⁻¹ * segmentHeight C A B P := by
      have hsph : (⟨C.center, (1 : ℝ)⟩ : Sphere Plane) =
          ⟨AffineMap.homothety C.center C.radius⁻¹ C.center, C.radius⁻¹ * C.radius⟩ :=
        Sphere.ext hH_center.symm (inv_mul_cancel₀ hr_pos.ne').symm
      rw [hsph]
      exact segmentHeight_homothety C.center hrinv_pos C A B P
    have hsegT := segmentHeight_map T ⟨H C.center, 1⟩ (H A) (H B) (H P)
    rw [hH_sph] at hsegT
    dsimp only at hsegT
    rw [hTC, hTA, hTB, hTP] at hsegT
    rw [std_segmentHeight hφ0 hφπ hP_below] at hsegT
    rw [← hsegT] at hsegH
    have hmul : C.radius * (C.radius⁻¹ * segmentHeight C A B P) =
        C.radius * (1 - Real.cos φ) := congrArg (C.radius * ·) hsegH.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
  have hdist_rel : dist A B = C.radius * (2 * Real.sin φ) := by
    have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
    have hd_std : dist (T (H A)) (T (H B)) = 2 * Real.sin φ := by
      rw [hTA, hTB, ← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
      simp only [mkPlane_zero, mkPlane_one]; ring
    rw [T.isometry.dist_eq, dist_eq_norm] at hd_std
    have hdiff : H A - H B = C.radius⁻¹ • (A - B) := by
      simp [H, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hrinv_pos.le] at hd_std
    calc
      dist A B = C.radius * (C.radius⁻¹ * ‖A - B‖) := by
        rw [dist_eq_norm, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      _ = C.radius * (2 * Real.sin φ) := by rw [hd_std]
  rw [harc_rel, hseg_rel, hdist_rel]
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hdiv : 2 * φ / 4 = φ / 2 := by ring
  rw [hdiv, Real.tan_eq_sin_div_cos]
  have h1 : Real.sin (φ / 2) * Real.sin φ = (1 - Real.cos φ) * Real.cos (φ / 2) := by
    have hs2 := Real.sin_two_mul (φ / 2)
    have hc2 := Real.cos_two_mul (φ / 2)
    have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
    have hφ2 : 2 * (φ / 2) = φ := by ring
    rw [hφ2] at hs2 hc2
    rw [hs2, hc2]
    linear_combination 2 * Real.cos (φ / 2) * hsc2
  have hcos_ne : Real.cos (φ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  field_simp [hcos_ne, hr_pos.ne', hs.ne']
  linarith

/-- Any point `E` strictly between two points `A, B` on circle `C_circ` lies strictly inside
`C_circ` (`dist E C_circ.center < C_circ.radius`). -/
lemma dist_lt_of_sbtw_sphere {C_circ : Sphere Plane} {A B E : Plane}
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hAEB : Sbtw ℝ A E B) :
    dist E C_circ.center < C_circ.radius := by
  rcases sbtw_iff_mem_image_Ioo_and_ne.1 hAEB with ⟨⟨t, ⟨ht0, ht1⟩, hE⟩, _⟩
  have hAB_ne : A ≠ B := hAEB.left_ne_right
  have hAB_pos : 0 < dist A B ^ 2 := sq_pos_of_ne_zero (dist_ne_zero.2 hAB_ne)
  have hR_nonneg : 0 ≤ C_circ.radius := by
    rw [← mem_sphere.1 hA]; exact dist_nonneg
  have hE_coord : ∀ i : Fin 2, E i = (1 - t) * A i + t * B i := by
    intro i
    rw [← hE]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, WithLp.ofLp_add,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hA_sq : (A 0 - C_circ.center 0) ^ 2 + (A 1 - C_circ.center 1) ^ 2 = C_circ.radius ^ 2 := by
    rw [← dist_sq_plane, mem_sphere.1 hA]
  have hB_sq : (B 0 - C_circ.center 0) ^ 2 + (B 1 - C_circ.center 1) ^ 2 = C_circ.radius ^ 2 := by
    rw [← dist_sq_plane, mem_sphere.1 hB]
  have hAB_sq : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = dist A B ^ 2 := by
    rw [← dist_sq_plane]
  have hE_sq : dist E C_circ.center ^ 2 =
      C_circ.radius ^ 2 - t * (1 - t) * dist A B ^ 2 := by
    rw [dist_sq_plane, hE_coord 0, hE_coord 1]
    have hpoly :
        (((1 - t) * A 0 + t * B 0 - C_circ.center 0) ^ 2 +
          ((1 - t) * A 1 + t * B 1 - C_circ.center 1) ^ 2) -
        ((1 - t) * ((A 0 - C_circ.center 0) ^ 2 + (A 1 - C_circ.center 1) ^ 2) +
          t * ((B 0 - C_circ.center 0) ^ 2 + (B 1 - C_circ.center 1) ^ 2) -
          t * (1 - t) * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2)) = 0 := by ring
    rw [hA_sq, hB_sq, hAB_sq] at hpoly
    linarith
  have hsub_pos : 0 < t * (1 - t) * dist A B ^ 2 := by
    have : 0 < 1 - t := sub_pos.2 ht1
    positivity
  have hsq_lt : dist E C_circ.center ^ 2 < C_circ.radius ^ 2 := by linarith
  by_contra hge
  push Not at hge
  have : C_circ.radius ^ 2 ≤ dist E C_circ.center ^ 2 := pow_le_pow_left₀ hR_nonneg hge 2
  linarith

private lemma line_eq_of_mem_of_ne {P Q X Y : Plane}
    (hX : X ∈ line[ℝ, P, Q]) (hY : Y ∈ line[ℝ, P, Q]) (hXY : X ≠ Y) :
    line[ℝ, X, Y] = line[ℝ, P, Q] := by
  apply le_antisymm (affineSpan_le.2 (Set.pair_subset hX hY))
  rw [← vsub_vadd X P, vadd_left_mem_affineSpan_pair] at hX
  rw [← vsub_vadd Y P, vadd_left_mem_affineSpan_pair] at hY
  rcases hX with ⟨t₁, ht₁⟩
  rcases hY with ⟨t₂, ht₂⟩
  have ht_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.2 fun h0 ↦ hXY (by
    rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right X Y P, ← ht₁, ← ht₂, h0, sub_self])
  have hQP : Q -ᵥ P = (t₂ - t₁)⁻¹ • (Y -ᵥ X) := by
    have hsub : Y -ᵥ X = (t₂ - t₁) • (Q -ᵥ P) := by
      rw [← vsub_sub_vsub_cancel_right Y X P, ← ht₂, ← ht₁, sub_smul]
    rw [hsub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
  have hP_mem : P ∈ line[ℝ, X, Y] := by
    rw [← vsub_vadd P X, vadd_left_mem_affineSpan_pair]
    refine ⟨-t₁ * (t₂ - t₁)⁻¹, ?_⟩
    rw [mul_smul, ← hQP, neg_smul, ht₁, neg_vsub_eq_vsub_rev]
  have hQ_mem : Q ∈ line[ℝ, X, Y] := by
    rw [← vsub_vadd Q X, vadd_left_mem_affineSpan_pair]
    refine ⟨(1 - t₁) * (t₂ - t₁)⁻¹, ?_⟩
    rw [mul_smul, ← hQP, sub_smul, one_smul, ht₁, vsub_sub_vsub_cancel_right]
  exact affineSpan_le.2 (Set.pair_subset hP_mem hQ_mem)

private lemma mem_line_of_collinear {X Y Z : Plane}
    (hcol : Collinear ℝ ({X, Y, Z} : Set Plane)) (hYZ : Y ≠ Z) :
    X ∈ line[ℝ, Y, Z] := by
  have hmem : Y ∈ ({X, Y, Z} : Set Plane) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  rw [collinear_iff_of_mem hmem] at hcol
  rcases hcol with ⟨v, hv⟩
  rcases hv X (Set.mem_insert X _) with ⟨t₁, ht₁⟩
  rcases hv Z (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton Z))) with
    ⟨t₂, ht₂⟩
  have ht₂_ne : t₂ ≠ 0 := fun h0 ↦ hYZ (by rw [ht₂, h0, zero_smul, zero_vadd])
  rw [← vsub_vadd X Y, vadd_left_mem_affineSpan_pair]
  refine ⟨t₁ * t₂⁻¹, ?_⟩
  rw [ht₂, ht₁, vadd_vsub, vadd_vsub, smul_smul, mul_assoc, inv_mul_cancel₀ ht₂_ne, mul_one]

/-- Non-collinearity of the two pairs of triangles formed by intersecting chords `AB` and `CD`
meeting at `E`. -/
lemma chords_intersect_not_collinear {A B C D E : Plane}
    (hAEB : Sbtw ℝ A E B) (hCED : Sbtw ℝ C E D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    ¬ Collinear ℝ ({B, D, E} : Set Plane) ∧
    ¬ Collinear ℝ ({A, C, E} : Set Plane) := by
  have hC_not : C ∉ line[ℝ, A, B] := fun hc ↦ hABC (by
    have hset : ({A, B, C} : Set Plane) = insert C {A, B} := by ext x; simp [or_comm, or_left_comm]
    rw [hset, collinear_insert_iff_of_mem_affineSpan hc]
    exact collinear_pair ℝ A B)
  have hE_mem : E ∈ line[ℝ, A, B] := hAEB.1.mem_affineSpan
  have hD_not : D ∉ line[ℝ, A, B] := by
    intro hd
    apply hC_not
    have hED_line : line[ℝ, E, D] = line[ℝ, A, B] :=
      line_eq_of_mem_of_ne hE_mem hd hCED.right_ne.symm
    have hED_CD : line[ℝ, E, D] = line[ℝ, C, D] :=
      line_eq_of_mem_of_ne hCED.1.mem_affineSpan (right_mem_affineSpan_pair ℝ C D)
        hCED.right_ne.symm
    rw [← hED_line, hED_CD]
    exact left_mem_affineSpan_pair ℝ C D
  have hEB_line : line[ℝ, E, B] = line[ℝ, A, B] :=
    line_eq_of_mem_of_ne hE_mem (right_mem_affineSpan_pair ℝ A B) hAEB.right_ne.symm
  have hAE_line : line[ℝ, A, E] = line[ℝ, A, B] :=
    line_eq_of_mem_of_ne (left_mem_affineSpan_pair ℝ A B) hE_mem hAEB.left_ne
  refine ⟨?_, ?_⟩
  · intro hcol
    apply hD_not
    rw [← hEB_line]
    have hset : ({B, D, E} : Set Plane) = {D, E, B} := by ext x; simp [or_comm, or_left_comm]
    rw [hset] at hcol
    exact mem_line_of_collinear hcol hAEB.right_ne.symm
  · intro hcol
    apply hC_not
    rw [← hAE_line]
    have hset : ({A, C, E} : Set Plane) = {C, A, E} := by ext x; simp [or_left_comm]
    rw [hset] at hcol
    exact mem_line_of_collinear hcol hAEB.left_ne

/-- Helper for `secondInter` along a chord `A - E - B` of circle `C_circ`. -/
lemma secondInter_chord_eq_right {C_circ : Sphere Plane} {A B E : Plane}
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hAEB : Sbtw ℝ A E B) :
    C_circ.secondInter A (E -ᵥ A) = B := by
  rcases sbtw_iff_mem_image_Ioo_and_ne.1 hAEB with ⟨⟨t, ⟨ht0, _⟩, hE⟩, _⟩
  have hv : E -ᵥ A = t • (B -ᵥ A) := by
    rw [← hE, AffineMap.lineMap_apply, vadd_vsub]
  rw [hv, Sphere.secondInter_smul _ _ _ ht0.ne', Sphere.secondInter]
  have hBA_ne : B -ᵥ A ≠ 0 := vsub_ne_zero.2 hAEB.left_ne_right.symm
  have hden : ⟪B -ᵥ A, B -ᵥ A⟫ ≠ 0 := inner_self_ne_zero.2 hBA_ne
  have hsq : ⟪B -ᵥ C_circ.center, B -ᵥ C_circ.center⟫ =
      ⟪A -ᵥ C_circ.center, A -ᵥ C_circ.center⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere.1 hB, mem_sphere.1 hA]
  have hB_vec : B -ᵥ C_circ.center = (B -ᵥ A) + (A -ᵥ C_circ.center) :=
    (vsub_add_vsub_cancel B A C_circ.center).symm
  rw [hB_vec, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (A -ᵥ C_circ.center) (B -ᵥ A)] at hsq
  have hnum : -2 * ⟪B -ᵥ A, A -ᵥ C_circ.center⟫ / ⟪B -ᵥ A, B -ᵥ A⟫ = 1 := by
    rw [div_eq_iff hden]
    linarith [real_inner_comm (B -ᵥ A) (A -ᵥ C_circ.center)]
  rw [hnum, one_smul, vsub_vadd]

/-- **Theorem 4.3** (`arXiv:2101.02593v1`, Section 4, `thm:rrFormula`): let chords `B₁B₂` and
`C₁C₂` of circle `C_circ` meet at `A`. Let `r₁` and `r₂` be the inradii of `△ B₁AC₁` and
`△ B₂AC₂`, and let `a₁ = dist B₁ C₁` and `a₂ = dist B₂ C₂`. Then `r₁ / r₂ = a₁ / a₂`. -/
theorem rrFormula {C_circ : Sphere Plane} {B₁ B₂ C₁ C₂ A : Plane}
    (hR : 0 < C_circ.radius)
    (hB₁ : B₁ ∈ C_circ) (hB₂ : B₂ ∈ C_circ) (hC₁ : C₁ ∈ C_circ) (hC₂ : C₂ ∈ C_circ)
    (hB₁AB₂ : Sbtw ℝ B₁ A B₂) (hC₁AC₂ : Sbtw ℝ C₁ A C₂)
    (hnot_col : ¬ Collinear ℝ ({B₁, B₂, C₁} : Set Plane)) :
    let h := chords_intersect_not_collinear hB₁AB₂ hC₁AC₂ hnot_col
    (mkTriangle h.2).inradius / (mkTriangle h.1).inradius = dist B₁ C₁ / dist B₂ C₂ := by
  intro h
  have hA_in : dist A C_circ.center < C_circ.radius :=
    dist_lt_of_sbtw_sphere hB₁ hB₂ hB₁AB₂
  have hnot_col_B₂C₁A : ¬ Collinear ℝ ({B₂, C₁, A} : Set Plane) := by
    intro hcol
    apply h.2
    have hset : ({B₂, C₁, A} : Set Plane) = {C₁, A, B₂} := by
      ext x; simp [or_comm, or_left_comm]
    rw [hset] at hcol
    have hC₁_mem : C₁ ∈ line[ℝ, A, B₂] := mem_line_of_collinear hcol hB₁AB₂.right_ne.symm
    have hB₁A_line : line[ℝ, B₁, A] = line[ℝ, B₁, B₂] :=
      line_eq_of_mem_of_ne (left_mem_affineSpan_pair ℝ B₁ B₂) hB₁AB₂.1.mem_affineSpan
        hB₁AB₂.left_ne
    have hB₂_mem_BA : B₂ ∈ line[ℝ, B₁, A] := by
      rw [hB₁A_line]
      exact right_mem_affineSpan_pair ℝ B₁ B₂
    have hAB₂_line : line[ℝ, A, B₂] = line[ℝ, B₁, A] :=
      line_eq_of_mem_of_ne (right_mem_affineSpan_pair ℝ B₁ A) hB₂_mem_BA hB₁AB₂.right_ne.symm
    rw [hAB₂_line] at hC₁_mem
    have hset2 : ({B₁, C₁, A} : Set Plane) = insert C₁ {B₁, A} := by ext x; simp [or_left_comm]
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hC₁_mem]
    exact collinear_pair ℝ B₁ A
  have hsec1 : IsSkewedSector C_circ B₂ C₁ A :=
    ⟨hR, hB₂, hC₁, hA_in.le, hnot_col_B₂C₁A⟩
  have hsbtw_ang : ∀ {X Y Z : Plane} (W : Plane), Sbtw ℝ X Y Z → ∠ W X Y = ∠ W X Z := by
    intro X Y Z W hs
    obtain ⟨s, hs01, hline⟩ := hs.wbtw
    have hs_pos : 0 < s := lt_of_le_of_ne hs01.1 fun h0 ↦
      hs.left_ne (by rw [← hline, ← h0, AffineMap.lineMap_apply_zero])
    have hYX : Y -ᵥ X = s • (Z -ᵥ X) := by rw [← hline, AffineMap.lineMap_apply, vadd_vsub]
    unfold EuclideanGeometry.angle
    rw [hYX, InnerProductGeometry.angle_smul_right_of_pos _ _ hs_pos]
  have hang_B₁_C₂ : ∠ A B₁ C₁ = ∠ A C₂ B₂ := by
    have h1 := arcAngle_eq_two_mul_inscribed_angle hsec1.symm hB₁ hB₁AB₂.symm
    have h2 := arcAngle_eq_two_mul_inscribed_angle hsec1 hC₂ hC₁AC₂
    rw [arcAngle_symm hsec1] at h1
    have hB₁_eq : ∠ C₁ B₁ B₂ = ∠ A B₁ C₁ := by
      rw [angle_comm A B₁ C₁]
      exact (hsbtw_ang C₁ hB₁AB₂).symm
    have hC₂_eq : ∠ B₂ C₂ C₁ = ∠ A C₂ B₂ := by
      rw [angle_comm A C₂ B₂]
      exact (hsbtw_ang B₂ hC₁AC₂.symm).symm
    linarith
  have hang_C₁_B₂ : ∠ A C₁ B₁ = ∠ A B₂ C₂ := by
    have hsec_B₁C₂A : IsSkewedSector C_circ B₁ C₂ A := ⟨hR, hB₁, hC₂, hA_in.le, by
      intro hcol
      apply h.2
      have hset : ({B₁, C₂, A} : Set Plane) = {B₁, A, C₂} := by
        ext x; simp [or_comm]
      rw [hset] at hcol
      have hB₁_mem : B₁ ∈ line[ℝ, A, C₂] := mem_line_of_collinear hcol hC₁AC₂.right_ne.symm
      have hC₁A_line : line[ℝ, C₁, A] = line[ℝ, C₁, C₂] :=
        line_eq_of_mem_of_ne (left_mem_affineSpan_pair ℝ C₁ C₂) hC₁AC₂.1.mem_affineSpan
          hC₁AC₂.left_ne
      have hC₂_mem_CA : C₂ ∈ line[ℝ, C₁, A] := by
        rw [hC₁A_line]
        exact right_mem_affineSpan_pair ℝ C₁ C₂
      have hAC₂_line : line[ℝ, A, C₂] = line[ℝ, C₁, A] :=
        line_eq_of_mem_of_ne (right_mem_affineSpan_pair ℝ C₁ A) hC₂_mem_CA hC₁AC₂.right_ne.symm
      rw [hAC₂_line] at hB₁_mem
      have hset2 : ({B₁, C₁, A} : Set Plane) = insert B₁ {C₁, A} := by ext x; simp
      rw [hset2, collinear_insert_iff_of_mem_affineSpan hB₁_mem]
      exact collinear_pair ℝ C₁ A⟩
    have ha1 := arcAngle_eq_two_mul_inscribed_angle hsec_B₁C₂A hC₁ hC₁AC₂.symm
    have ha2 := arcAngle_eq_two_mul_inscribed_angle hsec_B₁C₂A.symm hB₂ hB₁AB₂
    rw [arcAngle_symm hsec_B₁C₂A] at ha2
    have e1 : ∠ B₁ C₁ C₂ = ∠ A C₁ B₁ := by
      rw [angle_comm A C₁ B₁]
      exact (hsbtw_ang B₁ hC₁AC₂).symm
    have e2 : ∠ C₂ B₂ B₁ = ∠ A B₂ C₂ := by
      rw [angle_comm A B₂ C₂]
      exact (hsbtw_ang C₂ hB₁AB₂.symm).symm
    linarith
  have hang_vert : ∠ B₁ A C₁ = ∠ B₂ A C₂ := by
    have hs1 : ∠ B₁ A C₁ + ∠ B₁ A C₂ = π := by
      rw [angle_comm B₁ A C₁, angle_comm B₁ A C₂]
      exact sbtw_angle_add_angle_eq_pi hC₁AC₂ B₁
    have hs2 : ∠ B₁ A C₂ + ∠ B₂ A C₂ = π :=
      sbtw_angle_add_angle_eq_pi hB₁AB₂ C₂
    linarith
  rw [mkTriangle_inradius_trig h.2, mkTriangle_inradius_trig h.1,
    hang_B₁_C₂, hang_C₁_B₂, hang_vert]
  have hB₂C₂_ne : dist B₂ C₂ ≠ 0 := dist_ne_zero.2 fun heq ↦ h.1 (by
    have hset : ({B₂, C₂, A} : Set Plane) = {C₂, A} := by ext x; simp [heq]
    rw [hset]; exact collinear_pair ℝ C₂ A)
  have hsin1_ne : Real.sin (∠ A C₂ B₂ / 2) ≠ 0 := by
    have hpos : 0 < ∠ A C₂ B₂ := by
      refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ h.1 ?_
      have h0' : ∠ A C₂ B₂ = 0 := h0.symm
      unfold EuclideanGeometry.angle at h0'
      rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
      rcases h0'.2 with ⟨r, _, hr⟩
      have hmem : C₂ ∈ ({B₂, C₂, A} : Set Plane) :=
        Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      rw [collinear_iff_of_mem hmem]
      refine ⟨A -ᵥ C₂, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hlt : ∠ A C₂ B₂ < π := by
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ h.1 ?_
      unfold EuclideanGeometry.angle at hpi
      rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
      rcases hpi.2 with ⟨r, _, hr⟩
      have hmem : C₂ ∈ ({B₂, C₂, A} : Set Plane) :=
        Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      rw [collinear_iff_of_mem hmem]
      refine ⟨A -ᵥ C₂, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsin2_ne : Real.sin (∠ A B₂ C₂ / 2) ≠ 0 := by
    have hpos : 0 < ∠ A B₂ C₂ := by
      refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ h.1 ?_
      have h0' : ∠ A B₂ C₂ = 0 := h0.symm
      unfold EuclideanGeometry.angle at h0'
      rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
      rcases h0'.2 with ⟨r, _, hr⟩
      have hmem : B₂ ∈ ({B₂, C₂, A} : Set Plane) := Set.mem_insert _ _
      rw [collinear_iff_of_mem hmem]
      refine ⟨A -ᵥ B₂, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨1, by simp⟩
    have hlt : ∠ A B₂ C₂ < π := by
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ h.1 ?_
      unfold EuclideanGeometry.angle at hpi
      rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
      rcases hpi.2 with ⟨r, _, hr⟩
      have hmem : B₂ ∈ ({B₂, C₂, A} : Set Plane) := Set.mem_insert _ _
      rw [collinear_iff_of_mem hmem]
      refine ⟨A -ᵥ B₂, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨1, by simp⟩
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_ne : Real.cos (∠ B₂ A C₂ / 2) ≠ 0 := by
    have hsec : IsSkewedSector C_circ B₂ C₂ A := ⟨hR, hB₂, hC₂, hA_in.le, h.1⟩
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hsec.angle_pos, Real.pi_pos], by linarith [hsec.angle_lt_pi]⟩).ne'
  field_simp [hB₂C₂_ne, hsin1_ne, hsin2_ne, hcos_ne]

private lemma crossed_chords_skewedSectors {C_circ : Sphere Plane} {A B C D E : Plane}
    (hR : 0 < C_circ.radius)
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ) (hD : D ∈ C_circ)
    (hAEB : Sbtw ℝ A E B) (hCED : Sbtw ℝ C E D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    dist E C_circ.center < C_circ.radius ∧
      IsSkewedSector C_circ D B E ∧ IsSkewedSector C_circ A C E := by
  have hE_in : dist E C_circ.center < C_circ.radius :=
    dist_lt_of_sbtw_sphere hA hB hAEB
  obtain ⟨hBDE_col, hACE_col⟩ := chords_intersect_not_collinear hAEB hCED hABC
  have hDBE_col : ¬ Collinear ℝ ({D, B, E} : Set Plane) := by
    have hset : ({D, B, E} : Set Plane) = {B, D, E} := Set.insert_comm D B {E}
    rwa [hset]
  exact ⟨hE_in, ⟨hR, hD, hB, hE_in.le, hDBE_col⟩, ⟨hR, hA, hC, hE_in.le, hACE_col⟩⟩

/-- **Theorem 4.2** (`arXiv:2101.02593v1`, Section 4, `thm:wwFormula`, Figure `fig:wwFormula`):
let chords `AB` and `CD` of circle `C_circ` meet at `E`. Let `w₁` be the inradius of skewed
sector `DEB` (with arc angle `θ₁ = arcAngle C_circ D B E`) and `w₂` be the inradius of skewed
sector `AEC` (with arc angle `θ₂ = arcAngle C_circ A C E`). Then
`w₁ / w₂ = tan(θ₁ / 4) / tan(θ₂ / 4)`. -/
theorem wwFormula {C_circ : Sphere Plane} {A B C D E : Plane}
    (hR : 0 < C_circ.radius)
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ) (hD : D ∈ C_circ)
    (hAEB : Sbtw ℝ A E B) (hCED : Sbtw ℝ C E D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    skewedSectorInradius C_circ D B E / skewedSectorInradius C_circ A C E =
      Real.tan (arcAngle C_circ D B E / 4) / Real.tan (arcAngle C_circ A C E / 4) := by
  obtain ⟨hE_in, hsec1, hsec2⟩ := crossed_chords_skewedSectors hR hA hB hC hD hAEB hCED hABC
  have hBDE_col : ¬ Collinear ℝ ({B, D, E} : Set Plane) := hsec1.symm.not_collinear
  have hDBE_col : ¬ Collinear ℝ ({D, B, E} : Set Plane) := hsec1.not_collinear
  have hACE_col : ¬ Collinear ℝ ({A, C, E} : Set Plane) := hsec2.not_collinear
  have hwr1 := wrFormula hsec1 hE_in
  have hwr2 := wrFormula hsec2 hE_in
  have hD_opp : C_circ.secondInter D (E -ᵥ D) = C :=
    secondInter_chord_eq_right hD hC hCED.symm
  have hB_opp : C_circ.secondInter B (E -ᵥ B) = A :=
    secondInter_chord_eq_right hB hA hAEB.symm
  have hA_opp : C_circ.secondInter A (E -ᵥ A) = B :=
    secondInter_chord_eq_right hA hB hAEB
  have hC_opp : C_circ.secondInter C (E -ᵥ C) = D :=
    secondInter_chord_eq_right hC hD hCED
  rw [hD_opp, hB_opp] at hwr1
  rw [hA_opp, hC_opp] at hwr2
  rw [arcAngle_symm hsec2] at hwr1
  rw [arcAngle_symm hsec1] at hwr2
  have hang_vert : ∠ D E B = ∠ A E C := by
    have hs1 : ∠ D E B + ∠ D E A = π := by
      rw [angle_comm D E B, angle_comm D E A]
      exact sbtw_angle_add_angle_eq_pi hAEB.symm D
    have hs2 : ∠ C E A + ∠ D E A = π := sbtw_angle_add_angle_eq_pi hCED A
    rw [angle_comm C E A] at hs2
    linarith
  rw [hang_vert] at hwr1
  have hnot_col_BAD : ¬ Collinear ℝ ({B, A, D} : Set Plane) := by
    intro hcol
    apply hBDE_col
    have hE_mem : E ∈ line[ℝ, B, A] := hAEB.symm.1.mem_affineSpan
    have hD_mem : D ∈ line[ℝ, B, A] := by
      have hset : ({B, A, D} : Set Plane) = {D, B, A} := by ext x; simp [or_comm, or_left_comm]
      rw [hset] at hcol
      exact mem_line_of_collinear hcol hAEB.left_ne_right.symm
    have hset2 : ({B, D, E} : Set Plane) = insert D {B, E} := by ext x; simp [or_left_comm]
    have hBE_line : line[ℝ, B, E] = line[ℝ, B, A] :=
      line_eq_of_mem_of_ne (left_mem_affineSpan_pair ℝ B A) hE_mem hAEB.right_ne
    rw [hset2, collinear_insert_iff_of_mem_affineSpan (hBE_line ▸ hD_mem)]
    exact collinear_pair ℝ B E
  have hrr := rrFormula hR hB hA hD hC hAEB.symm hCED.symm hnot_col_BAD
  dsimp only at hrr
  have htri_eq :
      (mkTriangle (chords_intersect_not_collinear hAEB.symm hCED.symm hnot_col_BAD).2).inradius /
        (mkTriangle (chords_intersect_not_collinear hAEB.symm hCED.symm hnot_col_BAD).1).inradius =
      (mkTriangle hDBE_col).inradius / (mkTriangle hACE_col).inradius := by
    have h1 :
        (mkTriangle
          (chords_intersect_not_collinear hAEB.symm hCED.symm hnot_col_BAD).2).inradius =
        (mkTriangle hDBE_col).inradius := by
      rw [mkTriangle_inradius_eq, mkTriangle_inradius_eq, dist_comm B D]
      congr 1
      · rw [show (B 0 - E 0) * (D 1 - E 1) - (B 1 - E 1) * (D 0 - E 0) =
            -((D 0 - E 0) * (B 1 - E 1) - (D 1 - E 1) * (B 0 - E 0)) by ring, abs_neg]
      · ring
    have h2 : mkTriangle (chords_intersect_not_collinear hAEB.symm hCED.symm hnot_col_BAD).1 =
        mkTriangle hACE_col := by
      congr 1
    rw [h1, h2]
  rw [htri_eq] at hrr
  set θ₁ := arcAngle C_circ D B E
  set θ₂ := arcAngle C_circ A C E
  have hθ₁_eq : θ₁ = 2 * ∠ D A B :=
    arcAngle_eq_two_mul_inscribed_angle hsec1 hA hAEB.symm
  have hθ₂_eq : θ₂ = 2 * ∠ A D C :=
    arcAngle_eq_two_mul_inscribed_angle hsec2 hD hCED
  have hAD_ne : A ≠ D := by
    intro had
    apply hABC
    have hE_mem_AB : E ∈ line[ℝ, A, B] := hAEB.1.mem_affineSpan
    have hE_mem_CA : E ∈ line[ℝ, C, A] := by rw [had]; exact hCED.1.mem_affineSpan
    have hline1 : line[ℝ, A, E] = line[ℝ, A, B] :=
      line_eq_of_mem_of_ne (left_mem_affineSpan_pair ℝ A B) hE_mem_AB hAEB.left_ne
    have hline2 : line[ℝ, A, E] = line[ℝ, C, A] :=
      line_eq_of_mem_of_ne (right_mem_affineSpan_pair ℝ C A) hE_mem_CA hAEB.left_ne
    have hC_mem : C ∈ line[ℝ, A, B] := by
      rw [← hline1, hline2]
      exact left_mem_affineSpan_pair ℝ C A
    have hset : ({A, B, C} : Set Plane) = insert C {A, B} := by ext x; simp [or_comm, or_left_comm]
    rw [hset, collinear_insert_iff_of_mem_affineSpan hC_mem]
    exact collinear_pair ℝ A B
  have hBD_ne : B ≠ D := hsec1.left_ne_right.symm
  have hAC_ne : A ≠ C := hsec2.left_ne_right
  have hCD_ne : C ≠ D := hCED.left_ne_right
  have hd_DB : dist D B = 2 * C_circ.radius * Real.sin (θ₁ / 2) := by
    have hdiv : θ₁ / 2 = ∠ D A B := by linarith
    rw [hdiv]
    exact chord_dist_eq_two_mul_radius_mul_sin hR hD hB hA hBD_ne.symm hAD_ne.symm
      hAEB.left_ne_right.symm
  have hd_AC : dist A C = 2 * C_circ.radius * Real.sin (θ₂ / 2) := by
    have hdiv : θ₂ / 2 = ∠ A D C := by linarith
    rw [hdiv]
    exact chord_dist_eq_two_mul_radius_mul_sin hR hA hC hD hAC_ne hAD_ne hCD_ne
  rw [dist_comm B D, hd_DB, hd_AC] at hrr
  have hθ₁_pos : 0 < θ₁ := by
    rw [hθ₁_eq]
    have hang_pos : 0 < ∠ D A B := by
      refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ ?_
      have hsin0 : Real.sin (∠ D A B) = 0 := by rw [← h0, Real.sin_zero]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hD hB hA hBD_ne.symm hAD_ne.symm
        hAEB.left_ne_right.symm
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hBD_ne.symm hd
    linarith
  have hθ₁_lt : θ₁ < 2 * π := by
    rw [hθ₁_eq]
    have hang_lt : ∠ D A B < π := by
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ ?_
      have hsin0 : Real.sin (∠ D A B) = 0 := by rw [hpi, Real.sin_pi]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hD hB hA hBD_ne.symm hAD_ne.symm
        hAEB.left_ne_right.symm
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hBD_ne.symm hd
    linarith
  have hθ₂_pos : 0 < θ₂ := by
    rw [hθ₂_eq]
    have hang_pos : 0 < ∠ A D C := by
      refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ ?_
      have hsin0 : Real.sin (∠ A D C) = 0 := by rw [← h0, Real.sin_zero]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hA hC hD hAC_ne hAD_ne hCD_ne
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hAC_ne hd
    linarith
  have hθ₂_lt : θ₂ < 2 * π := by
    rw [hθ₂_eq]
    have hang_lt : ∠ A D C < π := by
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ ?_
      have hsin0 : Real.sin (∠ A D C) = 0 := by rw [hpi, Real.sin_pi]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hA hC hD hAC_ne hAD_ne hCD_ne
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hAC_ne hd
    linarith
  have hr₁_pos : 0 < (mkTriangle hDBE_col).inradius := Affine.Simplex.inradius_pos _
  have hr₂_pos : 0 < (mkTriangle hACE_col).inradius := Affine.Simplex.inradius_pos _
  have hcos_α : Real.cos (∠ A E C / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hsec2.angle_pos, Real.pi_pos], by linarith [hsec2.angle_lt_pi]⟩).ne'
  have hcos_θ₁ : Real.cos (θ₁ / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos_θ₂ : Real.cos (θ₂ / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin_θ₂ : Real.sin (θ₂ / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsin_half_θ₂ : Real.sin (θ₂ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  rw [div_eq_iff hr₁_pos.ne'] at hwr1
  rw [div_eq_iff hr₂_pos.ne'] at hwr2
  rw [hwr1, hwr2]
  have hsin1_dbl : Real.sin (θ₁ / 2) = 2 * Real.sin (θ₁ / 4) * Real.cos (θ₁ / 4) := by
    have hs := Real.sin_two_mul (θ₁ / 4)
    have hdiv : 2 * (θ₁ / 4) = θ₁ / 2 := by ring
    rwa [hdiv] at hs
  have hsin2_dbl : Real.sin (θ₂ / 2) = 2 * Real.sin (θ₂ / 4) * Real.cos (θ₂ / 4) := by
    have hs := Real.sin_two_mul (θ₂ / 4)
    have hdiv : 2 * (θ₂ / 4) = θ₂ / 2 := by ring
    rwa [hdiv] at hs
  rw [div_eq_iff hr₂_pos.ne'] at hrr
  rw [hrr, hsin1_dbl, hsin2_dbl, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hR.ne', hr₂_pos.ne', hcos_α, hcos_θ₁, hcos_θ₂, hsin_θ₂, hsin_half_θ₂]

/-- **Theorem 4.1** (`arXiv:2101.02593v1`, Section 4, `thm:Aichi1844trig`, Figure
`fig:Aichi1844trig`): let chords `AB` and `CD` of circle `C_circ` meet at `E`, with
`θ₁ = ∠ BCD` and `θ₂ = ∠ ADC`. Then `w₁ / w₂ = tan(θ₁ / 2) / tan(θ₂ / 2)`. -/
theorem aichi1844Trig {C_circ : Sphere Plane} {A B C D E : Plane}
    (hR : 0 < C_circ.radius)
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ) (hD : D ∈ C_circ)
    (hAEB : Sbtw ℝ A E B) (hCED : Sbtw ℝ C E D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    skewedSectorInradius C_circ D B E / skewedSectorInradius C_circ A C E =
      Real.tan (∠ B C D / 2) / Real.tan (∠ A D C / 2) := by
  obtain ⟨_, hsec1, hsec2⟩ := crossed_chords_skewedSectors hR hA hB hC hD hAEB hCED hABC
  have h1 : arcAngle C_circ D B E / 4 = ∠ B C D / 2 := by
    have h := arcAngle_eq_two_mul_inscribed_angle hsec1.symm hC hCED.symm
    rw [arcAngle_symm hsec1] at h
    have heq : ∠ D C B = ∠ B C D := angle_comm D C B
    linarith
  have h2 : arcAngle C_circ A C E / 4 = ∠ A D C / 2 := by
    have h := arcAngle_eq_two_mul_inscribed_angle hsec2 hD hCED
    linarith
  rw [wwFormula hR hA hB hC hD hAEB hCED hABC, h1, h2]

/-- Counterexample to the literal prose statement of Theorem 4.2 (`arXiv:2101.02593v1`,
Section 4, `thm:wwFormula`), which prints `m(\arc{C}{A}) = θ₁` and `m(\arc{D}{B}) = θ₂` in
`w₁ / w₂ = tan(θ₁ / 4) / tan(θ₂ / 4)`. On circle `C_circ` of radius `5` centered at `(1, 2)`,
chords `AB` (`(4, 6)` to `(-3, -1)`) and `CD` (`(-3, 5)` to `(6, 2)`) meet at `E = (3/2, 7/2)`,
where `∠ BCD` and `∠ ADC` have unequal cosines (`cos²(∠ BCD) = 1/10 ≠ 1/2 = cos²(∠ ADC)`),
falsifying the swapped ratio while `wwFormula` holds. -/
theorem wwFormula_text_counterexample :
    ∃ (C_circ : Sphere Plane) (A B C D E : Plane),
      0 < C_circ.radius ∧
      A ∈ C_circ ∧ B ∈ C_circ ∧ C ∈ C_circ ∧ D ∈ C_circ ∧
      Sbtw ℝ A E B ∧ Sbtw ℝ C E D ∧
      ¬ Collinear ℝ ({A, B, C} : Set Plane) ∧
      skewedSectorInradius C_circ D B E / skewedSectorInradius C_circ A C E ≠
        Real.tan (arcAngle C_circ A C E / 4) / Real.tan (arcAngle C_circ D B E / 4) := by
  let C_circ : Sphere Plane := ⟨mkPlane 1 2, 5⟩
  let A : Plane := mkPlane 4 6
  let B : Plane := mkPlane (-3) (-1)
  let C : Plane := mkPlane (-3) 5
  let D : Plane := mkPlane 6 2
  let E : Plane := mkPlane (3 / 2) (7 / 2)
  have hR : 0 < C_circ.radius := by dsimp [C_circ]; norm_num
  have hA : A ∈ C_circ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by dsimp [C_circ]; norm_num), dist_sq_plane]
    dsimp [C_circ, A]; norm_num
  have hB : B ∈ C_circ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by dsimp [C_circ]; norm_num), dist_sq_plane]
    dsimp [C_circ, B]; norm_num
  have hC : C ∈ C_circ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by dsimp [C_circ]; norm_num), dist_sq_plane]
    dsimp [C_circ, C]; norm_num
  have hD : D ∈ C_circ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by dsimp [C_circ]; norm_num), dist_sq_plane]
    dsimp [C_circ, D]; norm_num
  have hAEB : Sbtw ℝ A E B := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨5 / 14, ⟨by norm_num, by norm_num⟩, plane_ext ?_ ?_⟩, fun h ↦ ?_⟩
    · simp [AffineMap.lineMap_apply, A, B, E]; norm_num
    · simp [AffineMap.lineMap_apply, A, B, E]; norm_num
    · have h0 := congrArg (· 0) h; simp [A, B] at h0; norm_num at h0
  have hCED : Sbtw ℝ C E D := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, plane_ext ?_ ?_⟩, fun h ↦ ?_⟩
    · simp [AffineMap.lineMap_apply, C, D, E]; norm_num
    · simp [AffineMap.lineMap_apply, C, D, E]; norm_num
    · have h0 := congrArg (· 0) h; simp [C, D] at h0; norm_num at h0
  have hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane) := by
    intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert A _)] at hcol
    rcases hcol with ⟨v, hv⟩
    rcases hv B (by simp) with ⟨r₁, hr₁⟩
    rcases hv C (by simp) with ⟨r₂, hr₂⟩
    have hx1 := congrArg (· 0) hr₁
    have hy1 := congrArg (· 1) hr₁
    have hx2 := congrArg (· 0) hr₂
    have hy2 := congrArg (· 1) hr₂
    simp [A, B, C] at hx1 hy1 hx2 hy2
    nlinarith
  refine ⟨C_circ, A, B, C, D, E, hR, hA, hB, hC, hD, hAEB, hCED, hABC, fun hswap ↦ ?_⟩
  rw [wwFormula hR hA hB hC hD hAEB hCED hABC] at hswap
  set t₁ := Real.tan (arcAngle C_circ D B E / 4)
  set t₂ := Real.tan (arcAngle C_circ A C E / 4)
  obtain ⟨_, hsec1, hsec2⟩ := crossed_chords_skewedSectors hR hA hB hC hD hAEB hCED hABC
  have hBDE_col : ¬ Collinear ℝ ({B, D, E} : Set Plane) := hsec1.symm.not_collinear
  have hACE_col : ¬ Collinear ℝ ({A, C, E} : Set Plane) := hsec2.not_collinear
  have h1 : arcAngle C_circ D B E / 4 = ∠ B C D / 2 := by
    have h := arcAngle_eq_two_mul_inscribed_angle hsec1.symm hC hCED.symm
    rw [arcAngle_symm hsec1] at h
    have heq : ∠ D C B = ∠ B C D := angle_comm D C B
    linarith
  have h2 : arcAngle C_circ A C E / 4 = ∠ A D C / 2 :=
    by linarith [arcAngle_eq_two_mul_inscribed_angle hsec2 hD hCED]
  have hBCD_nc : ¬ Collinear ℝ ({B, C, D} : Set Plane) := by
    intro hcol
    apply hBDE_col
    have hCD : C ≠ D := hCED.left_ne_right
    have hB_mem : B ∈ line[ℝ, C, D] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCD
    have hE_mem : E ∈ line[ℝ, C, D] := hCED.1.mem_affineSpan
    have hDE_line : line[ℝ, D, E] = line[ℝ, C, D] :=
      line_eq_of_mem_of_ne (right_mem_affineSpan_pair ℝ C D) hE_mem hCED.right_ne
    rw [← hDE_line] at hB_mem
    have hset : ({B, D, E} : Set Plane) = insert B {D, E} := rfl
    rw [hset, collinear_insert_iff_of_mem_affineSpan hB_mem]
    exact collinear_pair ℝ D E
  have hADC_nc : ¬ Collinear ℝ ({A, D, C} : Set Plane) := by
    intro hcol
    apply hACE_col
    have hCD : C ≠ D := hCED.left_ne_right
    have hA_mem : A ∈ line[ℝ, C, D] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCD
    have hE_mem : E ∈ line[ℝ, C, D] := hCED.1.mem_affineSpan
    have hCE_line : line[ℝ, C, E] = line[ℝ, C, D] :=
      line_eq_of_mem_of_ne (left_mem_affineSpan_pair ℝ C D) hE_mem hCED.left_ne
    rw [← hCE_line] at hA_mem
    have hset : ({A, C, E} : Set Plane) = insert A {C, E} := rfl
    rw [hset, collinear_insert_iff_of_mem_affineSpan hA_mem]
    exact collinear_pair ℝ C E
  have hBCD_pos : 0 < ∠ B C D := by
    refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ hBCD_nc ?_
    have h0' : ∠ B C D = 0 := h0.symm
    unfold EuclideanGeometry.angle at h0'
    rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
    rcases h0'.2 with ⟨r, _, hr⟩
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem B (Set.mem_insert C {D}))]
    refine ⟨B -ᵥ C, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
  have hBCD_lt : ∠ B C D < π := by
    refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ hBCD_nc ?_
    unfold EuclideanGeometry.angle at hpi
    rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
    rcases hpi.2 with ⟨r, _, hr⟩
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem B (Set.mem_insert C {D}))]
    refine ⟨B -ᵥ C, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
  have hADC_pos : 0 < ∠ A D C := by
    refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ hADC_nc ?_
    have h0' : ∠ A D C = 0 := h0.symm
    unfold EuclideanGeometry.angle at h0'
    rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
    rcases h0'.2 with ⟨r, _, hr⟩
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem A (Set.mem_insert D {C}))]
    refine ⟨A -ᵥ D, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
  have hADC_lt : ∠ A D C < π := by
    refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ hADC_nc ?_
    unfold EuclideanGeometry.angle at hpi
    rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
    rcases hpi.2 with ⟨r, _, hr⟩
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem A (Set.mem_insert D {C}))]
    refine ⟨A -ᵥ D, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [← hr, vsub_vadd]⟩
  have ht₁_pos : 0 < t₁ := by
    dsimp [t₁]; rw [h1, Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have ht₂_pos : 0 < t₂ := by
    dsimp [t₂]; rw [h2, Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have ht_sq : t₁ ^ 2 = t₂ ^ 2 := by
    have hm := congrArg (· * (t₁ * t₂)) hswap
    field_simp [ht₁_pos.ne', ht₂_pos.ne'] at hm
    nlinarith
  have ht_eq : t₁ = t₂ := by nlinarith
  have hang_half_eq : ∠ B C D / 2 = ∠ A D C / 2 := by
    apply Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [← h1, ← h2]
    exact ht_eq
  have hang_eq : ∠ B C D = ∠ A D C := by linarith
  have hcos_sq : Real.cos (∠ B C D) ^ 2 = Real.cos (∠ A D C) ^ 2 := by rw [hang_eq]
  have hcos1 : Real.cos (∠ B C D) = ⟪B -ᵥ C, D -ᵥ C⟫ / (dist B C * dist D C) := by
    have hc := InnerProductGeometry.cos_angle (B -ᵥ C) (D -ᵥ C)
    rwa [← EuclideanGeometry.angle, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at hc
  have hcos2 : Real.cos (∠ A D C) = ⟪A -ᵥ D, C -ᵥ D⟫ / (dist A D * dist C D) := by
    have hc := InnerProductGeometry.cos_angle (A -ᵥ D) (C -ᵥ D)
    rwa [← EuclideanGeometry.angle, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at hc
  rw [hcos1, hcos2, div_pow, div_pow, mul_pow, mul_pow] at hcos_sq
  have hBC_sq : dist B C ^ 2 = 36 := by
    rw [dist_sq_plane]; dsimp [B, C]; norm_num
  have hDC_sq : dist D C ^ 2 = 90 := by
    rw [dist_sq_plane]; dsimp [D, C]; norm_num
  have hAD_sq : dist A D ^ 2 = 20 := by
    rw [dist_sq_plane]; dsimp [A, D]; norm_num
  have hCD_sq : dist C D ^ 2 = 90 := by
    rw [dist_sq_plane]; dsimp [C, D]; norm_num
  have hin1 : ⟪B -ᵥ C, D -ᵥ C⟫ = 18 := by
    rw [inner_plane]; dsimp [B, C, D]; norm_num
  have hin2 : ⟪A -ᵥ D, C -ᵥ D⟫ = 30 := by
    rw [inner_plane]; dsimp [A, C, D]; norm_num
  rw [hBC_sq, hDC_sq, hAD_sq, hCD_sq, hin1, hin2] at hcos_sq
  norm_num at hcos_sq

/-- **Theorem 4.4** (`arXiv:2101.02593v1`, Section 4, `thm:sagittae`, Figure `fig:sagittae`):
let chords `B₁B₂` and `C₁C₂` of circle `C_circ` meet at `A`. Let `w₁, w₂` be the inradii of
skewed sectors `B₁AC₁` and `B₂AC₂`, `v₁, v₂` be the heights of the segments formed by chords
`B₁C₁` and `B₂C₂`, and `a₁ = dist B₁ C₁`, `a₂ = dist B₂ C₂`. Then
`w₁ / w₂ = (v₁ * a₂) / (v₂ * a₁)`. -/
theorem sagittaeFormula {C_circ : Sphere Plane} {B₁ B₂ C₁ C₂ A : Plane}
    (hR : 0 < C_circ.radius)
    (hB₁ : B₁ ∈ C_circ) (hB₂ : B₂ ∈ C_circ) (hC₁ : C₁ ∈ C_circ) (hC₂ : C₂ ∈ C_circ)
    (hB₁AB₂ : Sbtw ℝ B₁ A B₂) (hC₁AC₂ : Sbtw ℝ C₁ A C₂)
    (hnot_col : ¬ Collinear ℝ ({B₁, B₂, C₁} : Set Plane)) :
    skewedSectorInradius C_circ B₁ C₁ A / skewedSectorInradius C_circ B₂ C₂ A =
      (segmentHeight C_circ B₁ C₁ A * dist B₂ C₂) /
        (segmentHeight C_circ B₂ C₂ A * dist B₁ C₁) := by
  have hA_in : dist A C_circ.center < C_circ.radius :=
    dist_lt_of_sbtw_sphere hB₁ hB₂ hB₁AB₂
  obtain ⟨hB₂C₂A_col, hB₁C₁A_col⟩ := chords_intersect_not_collinear hB₁AB₂ hC₁AC₂ hnot_col
  have hsec1 : IsSkewedSector C_circ B₁ C₁ A := ⟨hR, hB₁, hC₁, hA_in.le, hB₁C₁A_col⟩
  have hsec2 : IsSkewedSector C_circ B₂ C₂ A := ⟨hR, hB₂, hC₂, hA_in.le, hB₂C₂A_col⟩
  have hnot_col_swap : ¬ Collinear ℝ ({B₂, B₁, C₂} : Set Plane) := by
    intro hcol
    apply hB₂C₂A_col
    have hA_mem : A ∈ line[ℝ, B₂, B₁] := by
      rw [affineSpan_pair_comm]; exact hB₁AB₂.1.mem_affineSpan
    have hset : ({B₂, B₁, C₂} : Set Plane) = {C₂, B₂, B₁} := by ext x; simp [or_comm, or_left_comm]
    rw [hset] at hcol
    have hC₂_mem : C₂ ∈ line[ℝ, B₂, B₁] := mem_line_of_collinear hcol hB₁AB₂.left_ne_right.symm
    have hB₂A_line : line[ℝ, B₂, A] = line[ℝ, B₂, B₁] :=
      line_eq_of_mem_of_ne (left_mem_affineSpan_pair ℝ B₂ B₁) hA_mem hB₁AB₂.right_ne
    rw [← hB₂A_line] at hC₂_mem
    have hset2 : ({B₂, C₂, A} : Set Plane) = insert C₂ {B₂, A} := by ext x; simp [or_left_comm]
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hC₂_mem]
    exact collinear_pair ℝ B₂ A
  have hww := wwFormula hR hB₂ hB₁ hC₂ hC₁ hB₁AB₂.symm hC₁AC₂.symm hnot_col_swap
  have hseg_symm : segmentHeight C_circ C₁ B₁ A = segmentHeight C_circ B₁ C₁ A := by
    rw [segmentHeight_def, segmentHeight_def, midpoint_comm C₁ B₁]
    congr 1
    rw [arcMidpoint_def, arcMidpoint_def, arcUnitNormal_def, arcUnitNormal_def]
    dsimp only
    have hba : B₁ -ᵥ C₁ = -(C₁ -ᵥ B₁) := (neg_vsub_eq_vsub_rev C₁ B₁).symm
    have hnorm : ‖B₁ -ᵥ C₁‖ = ‖C₁ -ᵥ B₁‖ := by rw [hba, norm_neg]
    have hu : ‖B₁ -ᵥ C₁‖⁻¹ • (B₁ -ᵥ C₁) = -(‖C₁ -ᵥ B₁‖⁻¹ • (C₁ -ᵥ B₁)) := by
      rw [hnorm, hba, smul_neg]
    have hpa : A -ᵥ C₁ = (A -ᵥ B₁) - (C₁ -ᵥ B₁) := by simp [vsub_eq_sub]
    have hv : (A -ᵥ C₁) - ⟪A -ᵥ C₁, ‖B₁ -ᵥ C₁‖⁻¹ • (B₁ -ᵥ C₁)⟫ • (‖B₁ -ᵥ C₁‖⁻¹ • (B₁ -ᵥ C₁)) =
        (A -ᵥ B₁) - ⟪A -ᵥ B₁, ‖C₁ -ᵥ B₁‖⁻¹ • (C₁ -ᵥ B₁)⟫ • (‖C₁ -ᵥ B₁‖⁻¹ • (C₁ -ᵥ B₁)) := by
      rw [hu, hpa, inner_neg_right, smul_neg, neg_smul, neg_neg, inner_sub_left]
      have hself : ⟪C₁ -ᵥ B₁, ‖C₁ -ᵥ B₁‖⁻¹ • (C₁ -ᵥ B₁)⟫ • (‖C₁ -ᵥ B₁‖⁻¹ • (C₁ -ᵥ B₁)) =
          C₁ -ᵥ B₁ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
        by_cases h0 : ‖C₁ -ᵥ B₁‖ = 0
        · have hba0 : C₁ -ᵥ B₁ = 0 := norm_eq_zero.1 h0
          rw [hba0, smul_zero]
        · have h1 : ‖C₁ -ᵥ B₁‖⁻¹ * ‖C₁ -ᵥ B₁‖ ^ 2 * ‖C₁ -ᵥ B₁‖⁻¹ = 1 := by field_simp [h0]
          rw [h1, one_smul]
      rw [sub_smul, hself]
      module
    rw [hv]
  rw [skewedSectorInradius_symm hsec1, tan_quarter_arcAngle_eq hsec1.symm,
    tan_quarter_arcAngle_eq hsec2, hseg_symm, dist_comm C₁ B₁] at hww
  rw [hww]
  have ha₁_ne : dist B₁ C₁ ≠ 0 := dist_ne_zero.2 hsec1.left_ne_right
  have ha₂_ne : dist B₂ C₂ ≠ 0 := dist_ne_zero.2 hsec2.left_ne_right
  have hv₂_ne : segmentHeight C_circ B₂ C₂ A ≠ 0 := by
    intro hv0
    obtain ⟨T, φ, x₀, y₀, hφ0, hφπ, _, hP_below, hTC, hTA, hTB, hTP⟩ := exists_std_position hsec2
    have hseg : segmentHeight C_circ B₂ C₂ A = C_circ.radius * (1 - Real.cos φ) := by
      have hrinv_pos : 0 < C_circ.radius⁻¹ := inv_pos.2 hR
      set H := AffineMap.homothety C_circ.center C_circ.radius⁻¹
      have hH_center : H C_circ.center = C_circ.center :=
        AffineMap.homothety_apply_same C_circ.center C_circ.radius⁻¹
      have hsegH : segmentHeight ⟨C_circ.center, 1⟩ (H B₂) (H C₂) (H A) =
          C_circ.radius⁻¹ * segmentHeight C_circ B₂ C₂ A := by
        have hsph : (⟨C_circ.center, (1 : ℝ)⟩ : Sphere Plane) =
            ⟨AffineMap.homothety C_circ.center C_circ.radius⁻¹ C_circ.center,
              C_circ.radius⁻¹ * C_circ.radius⟩ :=
          Sphere.ext hH_center.symm (inv_mul_cancel₀ hR.ne').symm
        rw [hsph]
        exact segmentHeight_homothety C_circ.center hrinv_pos C_circ B₂ C₂ A
      have hsegT := segmentHeight_map T ⟨H C_circ.center, 1⟩ (H B₂) (H C₂) (H A)
      dsimp only at hsegT
      rw [hH_center, hTC, hTA, hTB, hTP, std_segmentHeight hφ0 hφπ hP_below] at hsegT
      rw [← hsegT] at hsegH
      have hmul : C_circ.radius * (C_circ.radius⁻¹ * segmentHeight C_circ B₂ C₂ A) =
          C_circ.radius * (1 - Real.cos φ) := congrArg (C_circ.radius * ·) hsegH.symm
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul
    rw [hseg] at hv0
    have hcos_lt : Real.cos φ < 1 := by
      have hs := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith [sq_pos_of_ne_zero hs.ne']
    have hpos : 0 < C_circ.radius * (1 - Real.cos φ) := mul_pos hR (sub_pos.2 hcos_lt)
    linarith
  field_simp [ha₁_ne, ha₂_ne, hv₂_ne]

end Papers.arxiv_2101_02593
