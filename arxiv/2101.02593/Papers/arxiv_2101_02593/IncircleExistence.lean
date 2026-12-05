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

public import Papers.arxiv_2101_02593.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Existence, Uniqueness, and Standard-Position Reduction for Skewed Sector Incircles

This module establishes:
* Positive homothety and symmetry invariance of `IsSkewedSector` and `IsSkewedSectorIncircle`.
* Orthogonal-frame reduction of any skewed sector `APB` on a circle `C` to standard unit-circle
  position `C₀ = ⟨!₂[0, 0], 1⟩`, `A₀ = !₂[-sin φ, cos φ]`, `B₀ = !₂[sin φ, cos φ]`,
  `P₀ = !₂[x₀, y₀]`.
* Existence and uniqueness (`existsUnique_skewedSectorIncircle`) of the incircle `W(w)` of any
  skewed sector `APB`, defining `skewedSectorIncircle` and `skewedSectorInradius` together with
  their symmetry, affine-isometry invariance, and homothety scaling laws.

## Main declarations

* `Papers.arxiv_2101_02593.mkPlane`
* `Papers.arxiv_2101_02593.isSkewedSector_homothety_iff`
* `Papers.arxiv_2101_02593.isSkewedSectorIncircle_homothety_iff`
* `Papers.arxiv_2101_02593.isSkewedSectorIncircle_symm_iff`
* `Papers.arxiv_2101_02593.existsUnique_skewedSectorIncircle`
* `Papers.arxiv_2101_02593.skewedSectorIncircle`
* `Papers.arxiv_2101_02593.skewedSectorInradius`
* `Papers.arxiv_2101_02593.skewedSectorInradius_pos`
* `Papers.arxiv_2101_02593.skewedSectorInradius_eq_of_isSkewedSectorIncircle`
* `Papers.arxiv_2101_02593.skewedSectorInradius_symm`
* `Papers.arxiv_2101_02593.skewedSectorInradius_map`
* `Papers.arxiv_2101_02593.skewedSectorInradius_homothety`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Section 1):
  - Existence and uniqueness of the circle inscribed in a skewed sector (`Section 1`, p. 10).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

/-- Helper: construct a planar vector from coordinates `(x, y)`. -/
def mkPlane (x y : ℝ) : Plane := !₂[x, y]

@[simp] lemma mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] lemma mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

lemma inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  ring

lemma dist_sq_plane (u v : Plane) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp [sub_eq_add_neg]

/-- Symmetry of `skewedSectorArc` in endpoints `A` and `B`. -/
lemma skewedSectorArc_symm (C : Sphere Plane) (A B P : Plane) :
    skewedSectorArc C B A P = skewedSectorArc C A B P := by
  have hline : line[ℝ, B, A] = line[ℝ, A, B] := by
    rw [Set.pair_comm]
  rw [skewedSectorArc_def, skewedSectorArc_def, hline]

/-- Symmetry of `IsSkewedSectorIncircle` in endpoints `A` and `B`. -/
lemma isSkewedSectorIncircle_symm_iff (C : Sphere Plane) (A B P : Plane) (W : Sphere Plane) :
    IsSkewedSectorIncircle C B A P W ↔ IsSkewedSectorIncircle C A B P W := by
  rw [isSkewedSectorIncircle_iff, isSkewedSectorIncircle_iff, skewedSectorArc_symm]
  tauto

/-- Positive homothety invariance of `IsSkewedSector`. -/
lemma isSkewedSector_homothety_iff (O : Plane) {r : ℝ} (hr : 0 < r)
    (C : Sphere Plane) (A B P : Plane) :
    IsSkewedSector ⟨AffineMap.homothety O r C.center, r * C.radius⟩
      (AffineMap.homothety O r A) (AffineMap.homothety O r B) (AffineMap.homothety O r P) ↔
      IsSkewedSector C A B P := by
  let f : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.homothetyUnitsMulHom O (Units.mk0 r hr.ne')
  have hf : ∀ X : Plane, AffineMap.homothety O r X = f X := fun _ ↦ rfl
  have hf_val : ∀ X : Plane, f X = r • (X - O) + O := fun _ ↦ rfl
  have hdist : ∀ X Y : Plane, dist (f X) (f Y) = r * dist X Y := by
    intro X Y
    rw [dist_eq_norm, dist_eq_norm, hf_val, hf_val]
    have hv : (r • (X - O) + O) - (r • (Y - O) + O) = r • (X - Y) := by module
    rw [hv, norm_smul, Real.norm_of_nonneg hr.le]
  have hcol : Collinear ℝ ({f A, f B, f P} : Set Plane) ↔ Collinear ℝ ({A, B, P} : Set Plane) := by
    rw [collinear_iff_of_mem (Set.mem_insert (f A) _), collinear_iff_of_mem (Set.mem_insert A _)]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨r⁻¹ • v, fun x hx ↦ ?_⟩
      have hfx : f x ∈ ({f A, f B, f P} : Set Plane) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      rcases hv (f x) hfx with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have ht1 : r • (x - O) + O = t • v + (r • (A - O) + O) := by
        simpa [hf_val] using ht
      have ht2 : r • (x - A) = t • v := by
        calc
          r • (x - A) = (r • (x - O) + O) - (r • (A - O) + O) := by module
          _ = t • v := by rw [ht1]; module
      rw [eq_vadd_iff_vsub_eq, vsub_eq_sub, smul_smul, mul_comm t, ← smul_smul, ← ht2,
        inv_smul_smul₀ hr.ne']
    · rintro ⟨v, hv⟩
      refine ⟨r • v, fun y hy ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · rcases hv A (by simp) with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have ht' : A - A = t • v := by
          simpa [vsub_eq_sub] using ((eq_vadd_iff_vsub_eq A (t • v) A).1 ht)
        rw [hf_val, vadd_eq_add]
        calc
          r • (A - O) + O = r • (A - A) + (r • (A - O) + O) := by module
          _ = t • (r • v) + (r • (A - O) + O) := by rw [ht']; module
      · rcases hv B (by simp) with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have ht' : B - A = t • v := by
          simpa [vsub_eq_sub] using ((eq_vadd_iff_vsub_eq B (t • v) A).1 ht)
        rw [hf_val, hf_val, vadd_eq_add]
        calc
          r • (B - O) + O = r • (B - A) + (r • (A - O) + O) := by module
          _ = t • (r • v) + (r • (A - O) + O) := by rw [ht']; module
      · rcases hv P (by simp) with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have ht' : P - A = t • v := by
          simpa [vsub_eq_sub] using ((eq_vadd_iff_vsub_eq P (t • v) A).1 ht)
        rw [hf_val, hf_val, vadd_eq_add]
        calc
          r • (P - O) + O = r • (P - A) + (r • (A - O) + O) := by module
          _ = t • (r • v) + (r • (A - O) + O) := by rw [ht']; module
  simp only [hf, isSkewedSector_iff, mem_sphere, hdist, mul_pos_iff_of_pos_left hr,
    mul_eq_mul_left_iff, mul_le_mul_iff_of_pos_left hr, hr.ne', or_false, hcol]

/-- Positive homothety invariance of `IsSkewedSectorIncircle`. -/
lemma isSkewedSectorIncircle_homothety_iff (O : Plane) {r : ℝ} (hr : 0 < r)
    (C : Sphere Plane) (A B P : Plane) (W : Sphere Plane) :
    IsSkewedSectorIncircle ⟨AffineMap.homothety O r C.center, r * C.radius⟩
      (AffineMap.homothety O r A) (AffineMap.homothety O r B) (AffineMap.homothety O r P)
      ⟨AffineMap.homothety O r W.center, r * W.radius⟩ ↔ IsSkewedSectorIncircle C A B P W := by
  let f : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.homothetyUnitsMulHom O (Units.mk0 r hr.ne')
  have hf : ∀ X : Plane, AffineMap.homothety O r X = f X := fun _ ↦ rfl
  have hf_val : ∀ X : Plane, f X = r • (X - O) + O := fun _ ↦ rfl
  have hdist : ∀ X Y : Plane, dist (f X) (f Y) = r * dist X Y := by
    intro X Y
    rw [dist_eq_norm, dist_eq_norm, hf_val, hf_val]
    have hv : (r • (X - O) + O) - (r • (Y - O) + O) = r • (X - Y) := by module
    rw [hv, norm_smul, Real.norm_of_nonneg hr.le]
  have hline : ∀ X Y : Plane, line[ℝ, f X, f Y] = line[ℝ, X, Y].map ↑f := by
    intro X Y
    have hpair : ({f X, f Y} : Set Plane) = (f : Plane →ᵃ[ℝ] Plane) '' {X, Y} := by ext z; simp
    rw [hpair, AffineSubspace.map_span]
  have hinf : ∀ X Y Z : Plane,
      Metric.infDist (f Z) ((line[ℝ, X, Y].map ↑f : AffineSubspace ℝ Plane) : Set Plane) =
        r * Metric.infDist Z (line[ℝ, X, Y] : Set Plane) := by
    intro X Y Z
    rw [AffineSubspace.coe_map]
    simp only [Metric.infDist, Metric.infEDist, iInf_image]
    have hfun : (fun b ↦ edist (f Z) ((f : Plane →ᵃ[ℝ] Plane) b)) =
        (fun b ↦ ENNReal.ofReal r * edist Z b) :=
      funext fun b ↦ by
        rw [edist_dist, edist_dist, show (f : Plane →ᵃ[ℝ] Plane) b = f b from rfl, hdist,
          ENNReal.ofReal_mul hr.le]
    have : Nonempty (line[ℝ, X, Y] : Set Plane) := ⟨⟨X, left_mem_affineSpan_pair ℝ X Y⟩⟩
    have hrew := congrArg (fun g : Plane → ENNReal ↦
      (⨅ b ∈ (line[ℝ, X, Y] : Set Plane), g b).toReal) hfun
    rw [hrew, ← iInf_subtype'', ← iInf_subtype'', ← ENNReal.mul_iInf, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr.le]
    exact fun htop ↦ absurd htop ENNReal.ofReal_ne_top
  have harc : (∃ T ∈ skewedSectorArc ⟨f C.center, r * C.radius⟩ (f A) (f B) (f P),
      T ∈ (⟨f W.center, r * W.radius⟩ : Sphere Plane)) ↔
      ∃ T ∈ skewedSectorArc C A B P, T ∈ W := by
    constructor
    · rintro ⟨T, ⟨hTC, hTopp⟩, hTW⟩
      refine ⟨f.symm T, ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_sphere] at hTC ⊢
        have hd : dist (f (f.symm T)) (f C.center) = r * dist (f.symm T) C.center := hdist _ _
        rw [f.apply_symm_apply, hTC] at hd
        exact mul_left_cancel₀ hr.ne' hd.symm
      · rw [hline A B, ← f.apply_symm_apply T, AffineEquiv.sOppSide_map_iff f] at hTopp
        exact hTopp
      · simp only [mem_sphere] at hTW ⊢
        have hd : dist (f (f.symm T)) (f W.center) = r * dist (f.symm T) W.center := hdist _ _
        rw [f.apply_symm_apply, hTW] at hd
        exact mul_left_cancel₀ hr.ne' hd.symm
    · rintro ⟨T, ⟨hTC, hTopp⟩, hTW⟩
      refine ⟨f T, ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_sphere, hdist] at hTC ⊢; rw [hTC]
      · rw [hline A B, AffineEquiv.sOppSide_map_iff f]; exact hTopp
      · simp only [mem_sphere, hdist] at hTW ⊢; rw [hTW]
  simp only [hf, isSkewedSectorIncircle_iff]
  simp only [hline, AffineEquiv.sSameSide_map_iff f, hinf, hdist,
    mul_pos_iff_of_pos_left hr, mul_eq_mul_left_iff, hr.ne', or_false, ← mul_add, harc]

/-- Rotation linear isometry mapping unit vector `n` to `(0, 1)`. -/
def rotToUp (n : Plane) (hn : n 0 ^ 2 + n 1 ^ 2 = 1) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := mkPlane (n 1 * v 0 - n 0 * v 1) (n 0 * v 0 + n 1 * v 1)
  invFun w := mkPlane (n 1 * w 0 + n 0 * w 1) (-n 0 * w 0 + n 1 * w 1)
  left_inv v := by
    ext i
    fin_cases i
    · dsimp [mkPlane]; linear_combination (v 0) * hn
    · dsimp [mkPlane]; linear_combination (v 1) * hn
  right_inv w := by
    ext i
    fin_cases i
    · dsimp [mkPlane]; linear_combination (w 0) * hn
    · dsimp [mkPlane]; linear_combination (w 1) * hn
  map_add' u v := by
    ext i; fin_cases i <;> simp [mkPlane] <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp [mkPlane] <;> ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_plane, norm_sq_plane]
    change (mkPlane (n 1 * v 0 - n 0 * v 1) (n 0 * v 0 + n 1 * v 1)) 0 ^ 2 +
      (mkPlane (n 1 * v 0 - n 0 * v 1) (n 0 * v 0 + n 1 * v 1)) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2
    dsimp [mkPlane]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hn

/-- Reflection linear isometry across the vertical axis `(x, y) ↦ (-x, y)`. -/
def reflVertical : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := mkPlane (-v 0) (v 1)
  invFun v := mkPlane (-v 0) (v 1)
  left_inv v := by ext i; fin_cases i <;> simp [mkPlane]
  right_inv v := by ext i; fin_cases i <;> simp [mkPlane]
  map_add' u v := by ext i; fin_cases i <;> simp [mkPlane]; ring
  map_smul' c v := by ext i; fin_cases i <;> simp [mkPlane]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_plane, norm_sq_plane]
    simp [mkPlane]

lemma arcUnitNormal_spec {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    (arcUnitNormal A B P) 0 ^ 2 + (arcUnitNormal A B P) 1 ^ 2 = 1 ∧
      ⟪arcUnitNormal A B P, B -ᵥ A⟫ = 0 ∧
      ⟪arcUnitNormal A B P, P -ᵥ A⟫ < 0 := by
  have hdab : B -ᵥ A ≠ 0 := vsub_ne_zero.2 h.left_ne_right.symm
  have hdab_norm : 0 < ‖B -ᵥ A‖ := norm_pos_iff.2 hdab
  set uAB := ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)
  have huAB_def : uAB = ‖B -ᵥ A‖⁻¹ • (B -ᵥ A) := rfl
  have huAB_norm : ‖uAB‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdab_norm.le), inv_mul_cancel₀ hdab_norm.ne']
  have huAB_inner : ⟪uAB, uAB⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, huAB_norm, one_pow]
  set vPerp := (P -ᵥ A) - ⟪P -ᵥ A, uAB⟫ • uAB
  have hvPerp_ne : vPerp ≠ 0 := by
    intro hv0
    apply h.notMem_line_left_right
    have h1 : P -ᵥ A = ⟪P -ᵥ A, uAB⟫ • uAB := sub_eq_zero.1 hv0
    have h2 : P -ᵥ A = (⟪P -ᵥ A, uAB⟫ * ‖B -ᵥ A‖⁻¹) • (B -ᵥ A) := by
      calc
        P -ᵥ A = ⟪P -ᵥ A, uAB⟫ • (‖B -ᵥ A‖⁻¹ • (B -ᵥ A)) := h1
        _ = (⟪P -ᵥ A, uAB⟫ * ‖B -ᵥ A‖⁻¹) • (B -ᵥ A) := smul_smul _ _ _
    rw [← vsub_vadd P A, vadd_left_mem_affineSpan_pair]
    exact ⟨⟪P -ᵥ A, uAB⟫ * ‖B -ᵥ A‖⁻¹, h2.symm⟩
  have hvPerp_norm : 0 < ‖vPerp‖ := norm_pos_iff.2 hvPerp_ne
  have hv_ortho : ⟪vPerp, uAB⟫ = 0 := by
    dsimp [vPerp]
    rw [inner_sub_left, real_inner_smul_left, huAB_inner, mul_one, sub_self]
  have hn_eq : arcUnitNormal A B P = -(‖vPerp‖⁻¹ • vPerp) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← norm_sq_plane, hn_eq, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hvPerp_norm.le), inv_mul_cancel₀ hvPerp_norm.ne', one_pow]
  · rw [hn_eq, inner_neg_left, real_inner_smul_left]
    have hdab_eq : B -ᵥ A = ‖B -ᵥ A‖ • uAB := by
      rw [huAB_def, smul_smul, mul_inv_cancel₀ hdab_norm.ne', one_smul]
    rw [hdab_eq, real_inner_smul_right, hv_ortho]
    ring
  · rw [hn_eq, inner_neg_left, real_inner_smul_left]
    have hpa_decomp : P -ᵥ A = vPerp + ⟪P -ᵥ A, uAB⟫ • uAB := by simp [vPerp]
    rw [hpa_decomp, inner_add_right, real_inner_smul_right, hv_ortho, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖vPerp‖⁻¹ * (‖vPerp‖ ^ 2 + ⟪P -ᵥ A, uAB⟫ * 0) := by
      rw [mul_zero, add_zero, sq, ← mul_assoc, inv_mul_cancel₀ hvPerp_norm.ne', one_mul]
      exact hvPerp_norm
    linarith

lemma mem_line_mkPlane_iff {x₀ y₀ qx qy wx wy : ℝ} :
    mkPlane wx wy ∈ line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] ↔
      ∃ t : ℝ, wx = x₀ + t * (qx - x₀) ∧ wy = y₀ + t * (qy - y₀) := by
  rw [← vsub_vadd (mkPlane wx wy) (mkPlane x₀ y₀), vadd_left_mem_affineSpan_pair]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_, ?_⟩
    · have h0 := congrArg (fun u : Plane ↦ u 0) ht
      simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_zero] at h0
      linarith
    · have h1 := congrArg (fun u : Plane ↦ u 1) ht
      simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_one] at h1
      linarith
  · rintro ⟨t, hwx, hwy⟩
    refine ⟨t, plane_ext ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_zero]
      linarith
    · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_one]
      linarith

lemma std_line_infDist {x₀ y₀ qx qy wx wy : ℝ} (hne : 0 < (qx - x₀) ^ 2 + (qy - y₀) ^ 2) :
    Metric.infDist (mkPlane wx wy) (line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] : Set Plane) =
      |(qy - y₀) * (wx - x₀) - (qx - x₀) * (wy - y₀)| / √((qx - x₀) ^ 2 + (qy - y₀) ^ 2) := by
  set dx := qx - x₀
  set dy := qy - y₀
  set L := √(dx ^ 2 + dy ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.2 hne
  have hL_sq : L ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt hne.le
  have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
  set F := dy * (wx - x₀) - dx * (wy - y₀)
  refine le_antisymm ?_ ?_
  · set t₀ := (dx * (wx - x₀) + dy * (wy - y₀)) / L ^ 2
    set Y₀ := mkPlane (x₀ + t₀ * dx) (y₀ + t₀ * dy)
    have hY₀_mem : Y₀ ∈ (line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] : Set Plane) :=
      mem_line_mkPlane_iff.2 ⟨t₀, rfl, rfl⟩
    calc
      Metric.infDist (mkPlane wx wy) (line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] : Set Plane)
          ≤ dist (mkPlane wx wy) Y₀ := Metric.infDist_le_dist_of_mem hY₀_mem
      _ = |F| / L := by
          rw [← sq_eq_sq₀ dist_nonneg (div_nonneg (abs_nonneg _) hL_pos.le), dist_sq_plane,
            div_pow, sq_abs]
          change (wx - (x₀ + t₀ * dx)) ^ 2 + (wy - (y₀ + t₀ * dy)) ^ 2 = F ^ 2 / L ^ 2
          have ht0_mul : t₀ * L ^ 2 = dx * (wx - x₀) + dy * (wy - y₀) :=
            div_mul_cancel₀ _ hL2_ne
          have h1 : (wx - (x₀ + t₀ * dx)) * L ^ 2 = (wx - x₀) * L ^ 2 - (t₀ * L ^ 2) * dx := by
            ring
          have h2 : (wy - (y₀ + t₀ * dy)) * L ^ 2 = (wy - y₀) * L ^ 2 - (t₀ * L ^ 2) * dy := by
            ring
          have h3 : ((wx - (x₀ + t₀ * dx)) ^ 2 + (wy - (y₀ + t₀ * dy)) ^ 2) * (L ^ 2 * L ^ 2) =
              ((wx - (x₀ + t₀ * dx)) * L ^ 2) ^ 2 + ((wy - (y₀ + t₀ * dy)) * L ^ 2) ^ 2 := by
            ring
          rw [h1, h2, ht0_mul] at h3
          have h4 : (((wx - x₀) * (dx ^ 2 + dy ^ 2) - (dx * (wx - x₀) + dy * (wy - y₀)) * dx) ^ 2 +
              ((wy - y₀) * (dx ^ 2 + dy ^ 2) - (dx * (wx - x₀) + dy * (wy - y₀)) * dy) ^ 2) =
              (dy * (wx - x₀) - dx * (wy - y₀)) ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
          rw [← hL_sq] at h4
          have h5 : ((wx - (x₀ + t₀ * dx)) ^ 2 + (wy - (y₀ + t₀ * dy)) ^ 2) * L ^ 2 * L ^ 2 =
              F ^ 2 * L ^ 2 := by
            dsimp only [F]; linarith [h3, h4]
          rw [eq_div_iff hL2_ne]
          exact mul_right_cancel₀ hL2_ne h5
  · refine (Metric.le_infDist ⟨mkPlane x₀ y₀, left_mem_affineSpan_pair ℝ _ _⟩).2 fun Y hY ↦ ?_
    obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, Y 0 = x₀ + t * dx ∧ Y 1 = y₀ + t * dy := by
      have heq : mkPlane (Y 0) (Y 1) = Y := plane_ext rfl rfl
      exact mem_line_mkPlane_iff.1 (heq.symm ▸ hY)
    rw [← sq_le_sq₀ (div_nonneg (abs_nonneg _) hL_pos.le) dist_nonneg, dist_sq_plane, ht0, ht1,
      div_pow, sq_abs, div_le_iff₀ (pow_pos hL_pos 2)]
    simp only [mkPlane_zero, mkPlane_one]
    have hdiff : ((wx - (x₀ + t * dx)) ^ 2 + (wy - (y₀ + t * dy)) ^ 2) * L ^ 2 - F ^ 2 =
        (dx * (wx - x₀) + dy * (wy - y₀) - t * L ^ 2) ^ 2 := by
      rw [hL_sq]
      dsimp only [F, dx, dy]
      ring
    nlinarith [sq_nonneg (dx * (wx - x₀) + dy * (wy - y₀) - t * L ^ 2)]

lemma std_line_sSameSide {x₀ y₀ qx qy wx wy rx ry : ℝ} (hne : 0 < (qx - x₀) ^ 2 + (qy - y₀) ^ 2) :
    line[ℝ, mkPlane x₀ y₀, mkPlane qx qy].SSameSide (mkPlane wx wy) (mkPlane rx ry) ↔
      0 < ((qy - y₀) * (wx - x₀) - (qx - x₀) * (wy - y₀)) *
        ((qy - y₀) * (rx - x₀) - (qx - x₀) * (ry - y₀)) := by
  set dx := qx - x₀
  set dy := qy - y₀
  set FX := dy * (wx - x₀) - dx * (wy - y₀)
  set FY := dy * (rx - x₀) - dx * (ry - y₀)
  constructor
  · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hray⟩, hXnot, hYnot⟩
    have heq₁ : mkPlane (p₁ 0) (p₁ 1) = p₁ := plane_ext rfl rfl
    have heq₂ : mkPlane (p₂ 0) (p₂ 1) = p₂ := plane_ext rfl rfl
    obtain ⟨t₁, ht₁0, ht₁1⟩ := mem_line_mkPlane_iff.1 (heq₁.symm ▸ hp₁)
    obtain ⟨t₂, ht₂0, ht₂1⟩ := mem_line_mkPlane_iff.1 (heq₂.symm ▸ hp₂)
    have hXne : mkPlane wx wy -ᵥ p₁ ≠ 0 := vsub_ne_zero.2 fun h ↦ hXnot (h ▸ hp₁)
    have hYne : mkPlane rx ry -ᵥ p₂ ≠ 0 := vsub_ne_zero.2 fun h ↦ hYnot (h ▸ hp₂)
    rcases hray.exists_pos_left hXne hYne with ⟨r, hr_pos, hr_eq⟩
    have h0 := congrArg (fun u : Plane ↦ u 0) hr_eq
    have h1 := congrArg (fun u : Plane ↦ u 1) hr_eq
    simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_zero,
      mkPlane_one, ht₁0, ht₁1, ht₂0, ht₂1] at h0 h1
    have hFX_ne : FX ≠ 0 := by
      intro hFX0
      apply hXnot
      rw [mem_line_mkPlane_iff]
      by_cases hdx : dx = 0
      · have hdy : dy ≠ 0 := by intro hdy; simp [hdx, hdy] at hne
        have hwx : wx = x₀ := by
          have hmul : dy * (wx - x₀) = 0 := by
            dsimp only [FX] at hFX0; linear_combination hFX0 + (wy - y₀) * hdx
          rcases mul_eq_zero.1 hmul with hdy0 | hwx0
          · exact absurd hdy0 hdy
          · linarith
        refine ⟨(wy - y₀) / dy, ?_, ?_⟩
        · have : qx - x₀ = 0 := hdx
          rw [hwx, this]; ring
        · change wy = y₀ + (wy - y₀) / dy * dy
          field_simp [hdy]; ring
      · refine ⟨(wx - x₀) / dx, ?_, ?_⟩
        · change wx = x₀ + (wx - x₀) / dx * dx
          field_simp [hdx]; ring
        · change wy = y₀ + (wx - x₀) / dx * dy
          dsimp only [FX] at hFX0
          field_simp [hdx]; linarith
    have h0' : r * (wx - (x₀ + t₁ * dx)) = rx - (x₀ + t₂ * dx) := h0
    have h1' : r * (wy - (y₀ + t₁ * dy)) = ry - (y₀ + t₂ * dy) := h1
    have hFY_eq : FY = r * FX := by
      dsimp only [FX, FY]
      linear_combination -dy * h0' + dx * h1'
    rw [hFY_eq]
    have hsq : 0 < FX ^ 2 := sq_pos_of_ne_zero hFX_ne
    nlinarith
  · intro hprod
    have hFX_ne : FX ≠ 0 := left_ne_zero_of_mul hprod.ne'
    have hFY_ne : FY ≠ 0 := right_ne_zero_of_mul hprod.ne'
    have hXnot : mkPlane wx wy ∉ line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] := by
      rw [mem_line_mkPlane_iff]
      rintro ⟨t, ht0, ht1⟩
      apply hFX_ne
      dsimp only [FX]
      linear_combination dy * ht0 - dx * ht1
    have hYnot : mkPlane rx ry ∉ line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] := by
      rw [mem_line_mkPlane_iff]
      rintro ⟨t, ht0, ht1⟩
      apply hFY_ne
      dsimp only [FY]
      linear_combination dy * ht0 - dx * ht1
    refine ⟨⟨mkPlane x₀ y₀, left_mem_affineSpan_pair ℝ _ _, ?_⟩, hXnot, hYnot⟩
    set r := FY / FX
    have hr_pos : 0 < r := by
      rw [div_pos_iff]
      rcases mul_pos_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    set L2 := dx ^ 2 + dy ^ 2
    have hL2_ne : L2 ≠ 0 := hne.ne'
    set t₂ := ((dx * (rx - x₀) + dy * (ry - y₀)) -
      r * (dx * (wx - x₀) + dy * (wy - y₀))) / L2
    refine ⟨mkPlane (x₀ + t₂ * dx) (y₀ + t₂ * dy),
      mem_line_mkPlane_iff.2 ⟨t₂, rfl, rfl⟩, ?_⟩
    have hvec : mkPlane rx ry -ᵥ mkPlane (x₀ + t₂ * dx) (y₀ + t₂ * dy) =
        r • (mkPlane wx wy -ᵥ mkPlane x₀ y₀) := by
      apply plane_ext
      · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_zero]
        dsimp only [t₂, r]
        field_simp [hL2_ne, hFX_ne]
        dsimp only [L2, FX, FY]
        ring
      · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_one]
        dsimp only [t₂, r]
        field_simp [hL2_ne, hFX_ne]
        dsimp only [L2, FX, FY]
        ring
    rw [hvec]
    exact SameRay.sameRay_pos_smul_right _ hr_pos

lemma std_line_sOppSide_of_neg {x₀ y₀ qx qy wx wy rx ry : ℝ}
    (hne : 0 < (qx - x₀) ^ 2 + (qy - y₀) ^ 2)
    (hprod : ((qy - y₀) * (wx - x₀) - (qx - x₀) * (wy - y₀)) *
      ((qy - y₀) * (rx - x₀) - (qx - x₀) * (ry - y₀)) < 0) :
    line[ℝ, mkPlane x₀ y₀, mkPlane qx qy].SOppSide (mkPlane wx wy) (mkPlane rx ry) := by
  set dx := qx - x₀
  set dy := qy - y₀
  set FX := dy * (wx - x₀) - dx * (wy - y₀)
  set FY := dy * (rx - x₀) - dx * (ry - y₀)
  have hFX_ne : FX ≠ 0 := left_ne_zero_of_mul hprod.ne
  have hFY_ne : FY ≠ 0 := right_ne_zero_of_mul hprod.ne
  have hXnot : mkPlane wx wy ∉ line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] := by
    rw [mem_line_mkPlane_iff]
    rintro ⟨t, ht0, ht1⟩
    apply hFX_ne
    dsimp only [FX]
    linear_combination dy * ht0 - dx * ht1
  have hYnot : mkPlane rx ry ∉ line[ℝ, mkPlane x₀ y₀, mkPlane qx qy] := by
    rw [mem_line_mkPlane_iff]
    rintro ⟨t, ht0, ht1⟩
    apply hFY_ne
    dsimp only [FY]
    linear_combination dy * ht0 - dx * ht1
  refine ⟨⟨mkPlane x₀ y₀, left_mem_affineSpan_pair ℝ _ _, ?_⟩, hXnot, hYnot⟩
  set r := (-FY) / FX
  have hr_pos : 0 < r := by
    have hneg : 0 < FX * (-FY) := by linarith
    rw [div_pos_iff]
    rcases mul_pos_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  set L2 := dx ^ 2 + dy ^ 2
  have hL2_ne : L2 ≠ 0 := hne.ne'
  set t₂ := ((dx * (rx - x₀) + dy * (ry - y₀)) +
    r * (dx * (wx - x₀) + dy * (wy - y₀))) / L2
  refine ⟨mkPlane (x₀ + t₂ * dx) (y₀ + t₂ * dy),
    mem_line_mkPlane_iff.2 ⟨t₂, rfl, rfl⟩, ?_⟩
  have hvec : mkPlane (x₀ + t₂ * dx) (y₀ + t₂ * dy) -ᵥ mkPlane rx ry =
      r • (mkPlane wx wy -ᵥ mkPlane x₀ y₀) := by
    apply plane_ext
    · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_zero]
      dsimp only [t₂, r]
      field_simp [hL2_ne, hFX_ne]
      dsimp only [L2, FX, FY]
      ring
    · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, mkPlane_one]
      dsimp only [t₂, r]
      field_simp [hL2_ne, hFX_ne]
      dsimp only [L2, FX, FY]
      ring
  rw [hvec]
  exact SameRay.sameRay_pos_smul_right _ hr_pos

/-- Reduction of any skewed sector `APB` on circle `C` to standard unit-circle position with
`C₀ = ⟨!₂[0, 0], 1⟩`, `A₀ = !₂[-sin φ, cos φ]`, `B₀ = !₂[sin φ, cos φ]`, `P₀ = !₂[x₀, y₀]`. -/
lemma exists_std_position {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    ∃ (T : Plane ≃ᵃⁱ[ℝ] Plane) (φ x₀ y₀ : ℝ),
      0 < φ ∧ φ < π ∧ x₀ ^ 2 + y₀ ^ 2 ≤ 1 ∧ y₀ < Real.cos φ ∧
      T C.center = mkPlane 0 0 ∧
      T (AffineMap.homothety C.center C.radius⁻¹ A) = mkPlane (-Real.sin φ) (Real.cos φ) ∧
      T (AffineMap.homothety C.center C.radius⁻¹ B) = mkPlane (Real.sin φ) (Real.cos φ) ∧
      T (AffineMap.homothety C.center C.radius⁻¹ P) = mkPlane x₀ y₀ := by
  have hr_pos : 0 < C.radius := h.radius_pos
  have hrinv_pos : 0 < C.radius⁻¹ := inv_pos.2 hr_pos
  set A₁ := AffineMap.homothety C.center C.radius⁻¹ A
  set B₁ := AffineMap.homothety C.center C.radius⁻¹ B
  set P₁ := AffineMap.homothety C.center C.radius⁻¹ P
  have h1 : IsSkewedSector ⟨C.center, 1⟩ A₁ B₁ P₁ := by
    have hs := (isSkewedSector_homothety_iff C.center hrinv_pos C A B P).2 h
    simpa [A₁, B₁, P₁, inv_mul_cancel₀ hr_pos.ne'] using hs
  obtain ⟨hn_unit, hn_perp, hn_neg⟩ := arcUnitNormal_spec h1
  set n := arcUnitNormal A₁ B₁ P₁
  let R : Plane ≃ₗᵢ[ℝ] Plane := rotToUp n hn_unit
  have hRn : R n = mkPlane 0 1 := by
    apply plane_ext
    · change n 1 * n 0 - n 0 * n 1 = 0; ring
    · change n 0 * n 0 + n 1 * n 1 = 1; linarith [hn_unit]
  let T₀ : Plane ≃ᵃⁱ[ℝ] Plane :=
    (AffineIsometryEquiv.vaddConst ℝ (-C.center)).trans R.toAffineIsometryEquiv
  have hT₀_app : ∀ X : Plane, T₀ X = R (X - C.center) := fun _ ↦ rfl
  have hA₁_norm : ‖A₁ - C.center‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using h1.left_mem
  have hB₁_norm : ‖B₁ - C.center‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using h1.right_mem
  have hP₁_norm : ‖P₁ - C.center‖ ≤ 1 := by simpa [dist_eq_norm] using h1.dist_center_le
  have hT₀A_sq : (T₀ A₁) 0 ^ 2 + (T₀ A₁) 1 ^ 2 = 1 := by
    rw [← norm_sq_plane, hT₀_app, R.norm_map, hA₁_norm, one_pow]
  have hT₀B_sq : (T₀ B₁) 0 ^ 2 + (T₀ B₁) 1 ^ 2 = 1 := by
    rw [← norm_sq_plane, hT₀_app, R.norm_map, hB₁_norm, one_pow]
  have hT₀P_sq : (T₀ P₁) 0 ^ 2 + (T₀ P₁) 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_plane, hT₀_app, R.norm_map]
    nlinarith [norm_nonneg (P₁ - C.center)]
  have hAB_y : (T₀ A₁) 1 = (T₀ B₁) 1 := by
    have h0 : ⟪mkPlane 0 1, T₀ B₁ - T₀ A₁⟫ = 0 := by
      rw [← hRn, hT₀_app, hT₀_app, ← map_sub, R.inner_map_map]
      have hsub : (B₁ - C.center) - (A₁ - C.center) = B₁ -ᵥ A₁ := by simp [vsub_eq_sub]
      rw [hsub]
      exact hn_perp
    rw [inner_plane] at h0
    simp only [mkPlane_zero, mkPlane_one, PiLp.sub_apply] at h0
    linarith
  have hAB_x_ne : (T₀ A₁) 0 ≠ (T₀ B₁) 0 := by
    intro hx
    apply h1.left_ne_right
    apply T₀.injective
    exact plane_ext hx hAB_y
  have hAB_x_neg : (T₀ B₁) 0 = -(T₀ A₁) 0 := by
    have hsq : (T₀ B₁) 0 ^ 2 = (T₀ A₁) 0 ^ 2 := by
      have hB' : (T₀ B₁) 0 ^ 2 + (T₀ A₁) 1 ^ 2 = 1 := by rw [hAB_y]; exact hT₀B_sq
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with heq | hneg
    · exact absurd heq.symm hAB_x_ne
    · exact hneg
  have hPA_y : (T₀ P₁) 1 < (T₀ A₁) 1 := by
    have hneg : ⟪mkPlane 0 1, T₀ P₁ - T₀ A₁⟫ < 0 := by
      rw [← hRn, hT₀_app, hT₀_app, ← map_sub, R.inner_map_map]
      have hsub : (P₁ - C.center) - (A₁ - C.center) = P₁ -ᵥ A₁ := by simp [vsub_eq_sub]
      rw [hsub]
      exact hn_neg
    rw [inner_plane] at hneg
    simp only [mkPlane_zero, mkPlane_one, PiLp.sub_apply] at hneg
    linarith
  have hAx_ne : (T₀ A₁) 0 ≠ 0 := fun h0 ↦ hAB_x_ne (by linarith [hAB_x_neg])
  have hy_gt : -1 < (T₀ A₁) 1 := by nlinarith [sq_pos_of_ne_zero hAx_ne]
  have hy_lt : (T₀ A₁) 1 < 1 := by nlinarith [sq_pos_of_ne_zero hAx_ne]
  have hφ_pos : 0 < Real.arccos ((T₀ A₁) 1) := Real.arccos_pos.2 hy_lt
  have hφ_lt : Real.arccos ((T₀ A₁) 1) < π := Real.arccos_lt_pi.2 hy_gt
  have hcos : Real.cos (Real.arccos ((T₀ A₁) 1)) = (T₀ A₁) 1 :=
    Real.cos_arccos hy_gt.le hy_lt.le
  have hsin_pos : 0 < Real.sin (Real.arccos ((T₀ A₁) 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hsin_sq : Real.sin (Real.arccos ((T₀ A₁) 1)) ^ 2 = (T₀ A₁) 0 ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.arccos ((T₀ A₁) 1))
    rw [hcos] at hsc
    linarith
  by_cases hAx_neg : (T₀ A₁) 0 < 0
  · refine ⟨T₀, Real.arccos ((T₀ A₁) 1), (T₀ P₁) 0, (T₀ P₁) 1, ?_⟩
    have hsin_eq : Real.sin (Real.arccos ((T₀ A₁) 1)) = -(T₀ A₁) 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_sq with hpos_eq | hneg_eq
      · linarith
      · exact hneg_eq
    refine ⟨hφ_pos, hφ_lt, hT₀P_sq, by linarith, ?_, ?_, ?_, ?_⟩
    · apply plane_ext <;> simp [hT₀_app]
    · apply plane_ext <;> simp [mkPlane_zero, mkPlane_one, hcos]; linarith
    · apply plane_ext <;> simp [mkPlane_zero, mkPlane_one, hcos, ← hAB_y]; linarith [hAB_x_neg]
    · exact plane_ext rfl rfl
  · have hAx_pos : 0 < (T₀ A₁) 0 := lt_of_le_of_ne (le_of_not_gt hAx_neg) hAx_ne.symm
    let T₁ : Plane ≃ᵃⁱ[ℝ] Plane := T₀.trans reflVertical.toAffineIsometryEquiv
    have hT₁_zero : ∀ X : Plane, (T₁ X) 0 = -(T₀ X) 0 := fun _ ↦ rfl
    have hT₁_one : ∀ X : Plane, (T₁ X) 1 = (T₀ X) 1 := fun _ ↦ rfl
    refine ⟨T₁, Real.arccos ((T₀ A₁) 1), -(T₀ P₁) 0, (T₀ P₁) 1, ?_⟩
    have hsin_eq : Real.sin (Real.arccos ((T₀ A₁) 1)) = (T₀ A₁) 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_sq with hpos_eq | hneg_eq
      · exact hpos_eq
      · linarith
    refine ⟨hφ_pos, hφ_lt, by linarith [hT₀P_sq], by linarith, ?_, ?_, ?_, ?_⟩
    · apply plane_ext <;> simp [hT₁_zero, hT₁_one, hT₀_app]
    · apply plane_ext <;> simp [hT₁_zero, hT₁_one, mkPlane_zero, mkPlane_one, hcos, hsin_eq]
    · apply plane_ext
      · simp [hT₁_zero, mkPlane_zero, hsin_eq, hAB_x_neg]
      · simp [hT₁_one, mkPlane_one, hcos, ← hAB_y]
    · exact plane_ext rfl rfl

private lemma std_incircle_root_pos {s c x₀ y₀ LA LB ux uy Aq Bq Cq : ℝ}
    (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1) (hcy : 0 < c - y₀)
    (hP_disk : x₀ ^ 2 + y₀ ^ 2 ≤ 1)
    (hLA_pos : 0 < LA) (hLB_pos : 0 < LB)
    (hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + (c - y₀) ^ 2)
    (hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + (c - y₀) ^ 2)
    (hux : ux = ((s - x₀) * LA - (s + x₀) * LB) / (2 * s * (c - y₀)))
    (huy : uy = (LA + LB) / (2 * s))
    (hAq : 0 < Aq) (hBq : Bq = x₀ * ux + y₀ * uy + 1)
    (hCq : Cq = 1 - (x₀ ^ 2 + y₀ ^ 2)) :
    0 < -Bq + √(Bq ^ 2 + Aq * Cq) := by
  have hCq_nonneg : 0 ≤ Cq := by linarith
  have hD_nonneg : 0 ≤ Bq ^ 2 + Aq * Cq := add_nonneg (sq_nonneg Bq) (mul_nonneg hAq.le hCq_nonneg)
  rcases eq_or_lt_of_le hCq_nonneg with hCq0 | hCq_pos
  · have hP1 : x₀ ^ 2 + y₀ ^ 2 = 1 := by linarith
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    have hx2 : x₀ ^ 2 = 1 - y₀ ^ 2 := by linarith
    have hLALB_sq : (LA * LB) ^ 2 = (2 * (c - y₀)) ^ 2 := by
      calc
        (LA * LB) ^ 2 = LA ^ 2 * LB ^ 2 := by ring
        _ = ((s + x₀) ^ 2 + (c - y₀) ^ 2) * ((s - x₀) ^ 2 + (c - y₀) ^ 2) := by
            rw [hLA_sq, hLB_sq]
        _ = (s ^ 2 + x₀ ^ 2 + (c - y₀) ^ 2) ^ 2 - 4 * s ^ 2 * x₀ ^ 2 := by ring
        _ = (1 - c ^ 2 + (1 - y₀ ^ 2) + (c - y₀) ^ 2) ^ 2 - 4 * (1 - c ^ 2) * (1 - y₀ ^ 2) := by
            rw [hs2, hx2]
        _ = (2 * (c - y₀)) ^ 2 := by ring
    have hLALB : LA * LB = 2 * (c - y₀) := by nlinarith [mul_pos hLA_pos hLB_pos]
    have hBq_neg : Bq < 0 := by
      have hclear : 2 * s * (c - y₀) * Bq =
          (x₀ * (s - x₀) + y₀ * (c - y₀)) * LA +
            (-x₀ * (s + x₀) + y₀ * (c - y₀)) * LB + 2 * s * (c - y₀) := by
        rw [hBq, hux, huy]
        field_simp [hs.ne', hcy.ne']
        ring
      have hcoeff1 : 2 * (x₀ * (s - x₀) + y₀ * (c - y₀)) = -LB ^ 2 := by
        linear_combination hLB_sq + hsc - hP1
      have hcoeff2 : 2 * (-x₀ * (s + x₀) + y₀ * (c - y₀)) = -LA ^ 2 := by
        linear_combination hLA_sq + hsc - hP1
      have hrel : 2 * (2 * s * (c - y₀) * Bq) = -(LA * LB) * (LA + LB - 2 * s) := by
        calc
          2 * (2 * s * (c - y₀) * Bq)
              = (2 * (x₀ * (s - x₀) + y₀ * (c - y₀))) * LA +
                  (2 * (-x₀ * (s + x₀) + y₀ * (c - y₀))) * LB + 2 * s * (2 * (c - y₀)) := by
                linarith [hclear]
          _ = (-LB ^ 2) * LA + (-LA ^ 2) * LB + 2 * s * (LA * LB) := by
                rw [hcoeff1, hcoeff2, ← hLALB]
          _ = -(LA * LB) * (LA + LB - 2 * s) := by ring
      have hpos_rhs : 0 < LA * LB * (LA + LB - 2 * s) := by
        have h1 : s + x₀ < LA := by
          have h1sq : (s + x₀) ^ 2 < LA ^ 2 := by linarith [sq_pos_of_ne_zero hcy.ne']
          by_contra hle
          push Not at hle
          have : LA ^ 2 ≤ (s + x₀) ^ 2 := pow_le_pow_left₀ hLA_pos.le hle 2
          linarith
        have h2 : s - x₀ < LB := by
          have h2sq : (s - x₀) ^ 2 < LB ^ 2 := by linarith [sq_pos_of_ne_zero hcy.ne']
          by_contra hle
          push Not at hle
          have : LB ^ 2 ≤ (s - x₀) ^ 2 := pow_le_pow_left₀ hLB_pos.le hle 2
          linarith
        exact mul_pos (mul_pos hLA_pos hLB_pos) (by linarith)
      have h2sc : 0 < 2 * s * (c - y₀) := by positivity
      by_contra hBq_nonneg
      push Not at hBq_nonneg
      have hnonneg : 0 ≤ 2 * (2 * s * (c - y₀) * Bq) := by positivity
      linarith
    have hD_eq : Bq ^ 2 + Aq * Cq = (-Bq) ^ 2 := by rw [← hCq0]; ring
    rw [hD_eq, Real.sqrt_sq (by linarith)]
    linarith
  · have hD_gt : Bq ^ 2 < Bq ^ 2 + Aq * Cq := by
      have : 0 < Aq * Cq := mul_pos hAq hCq_pos
      linarith
    have hsqrt_gt : |Bq| < √(Bq ^ 2 + Aq * Cq) := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hD_nonneg]
      exact hD_gt
    have hlt : Bq < √(Bq ^ 2 + Aq * Cq) := lt_of_le_of_lt (le_abs_self Bq) hsqrt_gt
    have hsub : 0 < √(Bq ^ 2 + Aq * Cq) - Bq := sub_pos.2 hlt
    rwa [sub_eq_neg_add] at hsub

private lemma std_incircle_root_lt_one {s c x₀ y₀ LA LB ux uy Aq Bq Cq : ℝ}
    (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1) (hcy : 0 < c - y₀)
    (hP_disk : x₀ ^ 2 + y₀ ^ 2 ≤ 1)
    (hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + (c - y₀) ^ 2)
    (hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + (c - y₀) ^ 2)
    (hux : ux = ((s - x₀) * LA - (s + x₀) * LB) / (2 * s * (c - y₀)))
    (huy : uy = (LA + LB) / (2 * s))
    (hAq : Aq = ux ^ 2 + uy ^ 2 - 1) (hAq_pos : 0 < Aq)
    (hBq : Bq = x₀ * ux + y₀ * uy + 1)
    (hCq : Cq = 1 - (x₀ ^ 2 + y₀ ^ 2)) (hCq_nonneg : 0 ≤ Cq) :
    (-Bq + √(Bq ^ 2 + Aq * Cq)) / Aq < 1 := by
  have hunit_ne : 0 < (x₀ + ux) ^ 2 + (y₀ + uy) ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun heq0 ↦ ?_
    have hx0 : x₀ + ux = 0 := by
      have h1 : (x₀ + ux) ^ 2 ≤ 0 := by linarith [sq_nonneg (y₀ + uy)]
      exact sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _))
    have hy0 : y₀ + uy = 0 := by
      have h1 : (y₀ + uy) ^ 2 ≤ 0 := by linarith [sq_nonneg (x₀ + ux)]
      exact sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _))
    have hsum : LA + LB = -2 * s * y₀ := by
      have hy0' : 2 * s * (y₀ + uy) = 0 := by rw [hy0]; ring
      rw [huy] at hy0'
      field_simp [hs.ne'] at hy0'
      linarith
    have hdiff : LA - LB = -2 * c * x₀ := by
      have hx0' : 2 * s * (c - y₀) * (x₀ + ux) = 0 := by rw [hx0]; ring
      rw [hux] at hx0'
      field_simp [hs.ne', hcy.ne'] at hx0'
      have : s * (LA - LB + 2 * c * x₀) = 0 := by linear_combination hx0' + x₀ * hsum
      rcases mul_eq_zero.1 this with hs0 | hlin
      · exact absurd hs0 hs.ne'
      · linarith
    have hcy_ne1 : 1 - c * y₀ ≠ 0 := by
      intro h1
      have hcy1 : c * y₀ = 1 := by linarith
      have hc_lt1 : c ^ 2 < 1 := by linarith [sq_pos_of_ne_zero hs.ne']
      have hy_le1 : y₀ ^ 2 ≤ 1 := by linarith [sq_nonneg x₀]
      have hprod_sq : (c * y₀) ^ 2 = c ^ 2 * y₀ ^ 2 := by ring
      rw [hcy1, one_pow] at hprod_sq
      have : c ^ 2 * y₀ ^ 2 ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hy_le1 (sq_nonneg c)
      linarith
    have hx_zero : x₀ = 0 := by
      have hdiff_sq : LA ^ 2 - LB ^ 2 = 4 * s * x₀ := by linear_combination hLA_sq - hLB_sq
      have hprod : 4 * s * x₀ * (1 - c * y₀) = 0 := by
        linear_combination -hdiff_sq + (LA - LB) * hsum + (-2 * s * y₀) * hdiff
      rcases mul_eq_zero.1 hprod with h1 | h2
      · rcases mul_eq_zero.1 h1 with h1' | hx
        · exact absurd h1' (by positivity)
        · exact hx
      · exact absurd h2 hcy_ne1
    have hLA_eq : LA = -s * y₀ := by
      linear_combination (1 / 2 : ℝ) * hsum + (1 / 2 : ℝ) * hdiff - c * hx_zero
    have h1cy : (1 - c * y₀) ^ 2 = 0 := by
      rw [hx_zero, hLA_eq] at hLA_sq
      linear_combination -hLA_sq - (1 - y₀ ^ 2) * hsc
    exact hcy_ne1 (sq_eq_zero_iff.1 h1cy)
  have hquad1 : 0 < Aq + 2 * Bq - Cq := by
    rw [hAq, hBq, hCq]; linarith
  have hAqBq_pos : 0 < Aq + Bq := by linarith
  have hD_nonneg : 0 ≤ Bq ^ 2 + Aq * Cq :=
    add_nonneg (sq_nonneg Bq) (mul_nonneg hAq_pos.le hCq_nonneg)
  have hD_lt : Bq ^ 2 + Aq * Cq < (Aq + Bq) ^ 2 := by
    have hpos : 0 < Aq * (Aq + 2 * Bq - Cq) := mul_pos hAq_pos hquad1
    linarith
  have hsqrt_lt : √(Bq ^ 2 + Aq * Cq) < Aq + Bq := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) hAqBq_pos.le, Real.sq_sqrt hD_nonneg]
    exact hD_lt
  rw [div_lt_one hAq_pos]
  linarith

private lemma std_incircle_arc_side {s c x₀ y₀ LA LB w wx wy : ℝ}
    (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1) (hcy : 0 < c - y₀)
    (hP_disk : x₀ ^ 2 + y₀ ^ 2 ≤ 1)
    (hw_pos : 0 < w) (hw_lt_one : w < 1)
    (hLA_pos : 0 < LA) (hLB_pos : 0 < LB)
    (hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + (c - y₀) ^ 2)
    (hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + (c - y₀) ^ 2)
    (hFA : (c - y₀) * (wx - x₀) - (-s - x₀) * (wy - y₀) = w * LA)
    (hFB : (c - y₀) * (wx - x₀) - (s - x₀) * (wy - y₀) = -(w * LB))
    (hW_norm : wx ^ 2 + wy ^ 2 = (1 - w) ^ 2) :
    (2 * s * (c - ((1 - w)⁻¹ * wy))) * (2 * s * (c - y₀)) < 0 := by
  have h1w_pos : 0 < 1 - w := by linarith
  set tx := (1 - w)⁻¹ * wx
  set ty := (1 - w)⁻¹ * wy
  have htx_mul : (1 - w) * tx = wx := mul_inv_cancel_left₀ h1w_pos.ne' wx
  have hty_mul : (1 - w) * ty = wy := mul_inv_cancel_left₀ h1w_pos.ne' wy
  have ht_unit : tx ^ 2 + ty ^ 2 = 1 := by
    have hmul : (1 - w) ^ 2 * (tx ^ 2 + ty ^ 2) = (1 - w) ^ 2 * 1 := by
      calc
        (1 - w) ^ 2 * (tx ^ 2 + ty ^ 2) = ((1 - w) * tx) ^ 2 + ((1 - w) * ty) ^ 2 := by ring
        _ = wx ^ 2 + wy ^ 2 := by rw [htx_mul, hty_mul]
        _ = (1 - w) ^ 2 * 1 := by linarith [hW_norm]
    exact mul_left_cancel₀ (pow_ne_zero 2 h1w_pos.ne') hmul
  have hty_gt_c : c < ty := by
    by_contra hty_le
    push Not at hty_le
    have hFA_T : 0 < (c - y₀) * (tx - x₀) - (-s - x₀) * (ty - y₀) := by
      have hrel : (1 - w) * ((c - y₀) * (tx - x₀) - (-s - x₀) * (ty - y₀)) =
          w * (LA + ((c - y₀) * x₀ - (-s - x₀) * y₀)) := by
        linear_combination (c - y₀) * htx_mul - (-s - x₀) * hty_mul + hFA
      set qA := (c - y₀) * x₀ - (-s - x₀) * y₀
      have hqA_sq : qA ^ 2 ≤ LA ^ 2 := by
        have hcs : qA ^ 2 ≤ ((c - y₀) ^ 2 + (-s - x₀) ^ 2) * (x₀ ^ 2 + y₀ ^ 2) := by
          have : ((c - y₀) ^ 2 + (-s - x₀) ^ 2) * (x₀ ^ 2 + y₀ ^ 2) - qA ^ 2 =
              ((c - y₀) * y₀ + (-s - x₀) * x₀) ^ 2 := by dsimp only [qA]; ring
          linarith [sq_nonneg ((c - y₀) * y₀ + (-s - x₀) * x₀)]
        have hLA_sq' : (c - y₀) ^ 2 + (-s - x₀) ^ 2 = LA ^ 2 := by linear_combination -hLA_sq
        rw [hLA_sq'] at hcs
        have hmul : LA ^ 2 * (x₀ ^ 2 + y₀ ^ 2) ≤ LA ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hP_disk (sq_nonneg LA)
        linarith
      have hLA_qA_nonneg : 0 ≤ LA + qA := by
        have habs : |qA| ≤ LA := by
          rw [← sq_le_sq₀ (abs_nonneg qA) hLA_pos.le, sq_abs]
          exact hqA_sq
        linarith [neg_le_abs qA]
      have hLA_qA_ne : LA + qA ≠ 0 := by
        intro hzero
        have hqA_eq : qA = -LA := by linarith
        have hid : LA ^ 2 - qA ^ 2 = (s * x₀ - c * y₀ + 1) ^ 2 := by
          calc
            LA ^ 2 - qA ^ 2 =
                (s + x₀) ^ 2 + (c - y₀) ^ 2 - ((c - y₀) * x₀ - (-s - x₀) * y₀) ^ 2 := by
                rw [hLA_sq]
            _ = (s * x₀ - c * y₀ + 1) ^ 2 -
                (1 - (s ^ 2 + c ^ 2)) * (1 - (x₀ ^ 2 + y₀ ^ 2)) := by
                ring
            _ = (s * x₀ - c * y₀ + 1) ^ 2 := by rw [hsc]; ring
        rw [hqA_eq] at hid
        have h1 : s * x₀ - c * y₀ + 1 = 0 := sq_eq_zero_iff.1 (by linarith)
        have hcy_zero : (x₀ + s) ^ 2 + (y₀ - c) ^ 2 ≤ 0 := by
          have : (x₀ + s) ^ 2 + (y₀ - c) ^ 2 =
              2 * (s * x₀ - c * y₀ + 1) - (1 - (x₀ ^ 2 + y₀ ^ 2)) - (1 - (s ^ 2 + c ^ 2)) := by
            ring
          linarith
        have hy_eq_c : y₀ - c = 0 :=
          sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg (x₀ + s)]) (sq_nonneg _))
        linarith
      have hpos_rhs : 0 < w * (LA + qA) :=
        mul_pos hw_pos (lt_of_le_of_ne hLA_qA_nonneg hLA_qA_ne.symm)
      by_contra hle
      push Not at hle
      have : (1 - w) * ((c - y₀) * (tx - x₀) - (-s - x₀) * (ty - y₀)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1w_pos.le hle
      linarith
    have hFB_T : (c - y₀) * (tx - x₀) - (s - x₀) * (ty - y₀) < 0 := by
      have hrel : (1 - w) * ((c - y₀) * (tx - x₀) - (s - x₀) * (ty - y₀)) =
          -(w * (LB - (c - y₀) * x₀ + (s - x₀) * y₀)) := by
        linear_combination (c - y₀) * htx_mul - (s - x₀) * hty_mul + hFB
      set qB := -((c - y₀) * x₀) + (s - x₀) * y₀
      have hqB_sq : qB ^ 2 ≤ LB ^ 2 := by
        have hcs : qB ^ 2 ≤ ((c - y₀) ^ 2 + (s - x₀) ^ 2) * (x₀ ^ 2 + y₀ ^ 2) := by
          have : ((c - y₀) ^ 2 + (s - x₀) ^ 2) * (x₀ ^ 2 + y₀ ^ 2) - qB ^ 2 =
              ((c - y₀) * y₀ + (s - x₀) * x₀) ^ 2 := by dsimp only [qB]; ring
          linarith [sq_nonneg ((c - y₀) * y₀ + (s - x₀) * x₀)]
        have hLB_sq' : (c - y₀) ^ 2 + (s - x₀) ^ 2 = LB ^ 2 := by linear_combination -hLB_sq
        rw [hLB_sq'] at hcs
        have hmul : LB ^ 2 * (x₀ ^ 2 + y₀ ^ 2) ≤ LB ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hP_disk (sq_nonneg LB)
        linarith
      have hLB_qB_nonneg : 0 ≤ LB + qB := by
        have habs : |qB| ≤ LB := by
          rw [← sq_le_sq₀ (abs_nonneg qB) hLB_pos.le, sq_abs]
          exact hqB_sq
        linarith [neg_le_abs qB]
      have hLB_qB_ne : LB + qB ≠ 0 := by
        intro hzero
        have hqB_eq : qB = -LB := by linarith
        have hid : LB ^ 2 - qB ^ 2 = (-s * x₀ - c * y₀ + 1) ^ 2 := by
          calc
            LB ^ 2 - qB ^ 2 =
                (s - x₀) ^ 2 + (c - y₀) ^ 2 - (-((c - y₀) * x₀) + (s - x₀) * y₀) ^ 2 := by
                rw [hLB_sq]
            _ = (-s * x₀ - c * y₀ + 1) ^ 2 -
                (1 - (s ^ 2 + c ^ 2)) * (1 - (x₀ ^ 2 + y₀ ^ 2)) := by
                ring
            _ = (-s * x₀ - c * y₀ + 1) ^ 2 := by rw [hsc]; ring
        rw [hqB_eq] at hid
        have h1 : -s * x₀ - c * y₀ + 1 = 0 := sq_eq_zero_iff.1 (by linarith)
        have hcy_zero : (x₀ - s) ^ 2 + (y₀ - c) ^ 2 ≤ 0 := by
          have : (x₀ - s) ^ 2 + (y₀ - c) ^ 2 =
              2 * (-s * x₀ - c * y₀ + 1) - (1 - (x₀ ^ 2 + y₀ ^ 2)) - (1 - (s ^ 2 + c ^ 2)) := by
            ring
          linarith
        have hy_eq_c : y₀ - c = 0 :=
          sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg (x₀ - s)]) (sq_nonneg _))
        linarith
      have hpos_rhs : 0 < w * (LB + qB) :=
        mul_pos hw_pos (lt_of_le_of_ne hLB_qB_nonneg hLB_qB_ne.symm)
      have hrel' : (1 - w) * ((c - y₀) * (tx - x₀) - (s - x₀) * (ty - y₀)) = -(w * (LB + qB)) := by
        dsimp only [qB]; linarith [hrel]
      by_contra hge
      push Not at hge
      have : 0 ≤ (1 - w) * ((c - y₀) * (tx - x₀) - (s - x₀) * (ty - y₀)) :=
        mul_nonneg h1w_pos.le hge
      linarith
    clear hFA hFB hW_norm hLA_sq hLB_sq
    set den := 2 * s * (c - y₀)
    have hden_pos : 0 < den := by positivity
    set wB := ((c - y₀) * (tx - x₀) - (-s - x₀) * (ty - y₀)) / den
    set wA := -((c - y₀) * (tx - x₀) - (s - x₀) * (ty - y₀)) / den
    set wP := (c - ty) / (c - y₀)
    have hwB_pos : 0 < wB := div_pos hFA_T hden_pos
    have hwA_pos : 0 < wA := div_pos (neg_pos.2 hFB_T) hden_pos
    have hwP_nonneg : 0 ≤ wP := div_nonneg (sub_nonneg.2 hty_le) hcy.le
    have hw_sum : wA + wB + wP = 1 := by
      dsimp only [wA, wB, wP, den]
      field_simp [hs.ne', hcy.ne']
      ring
    have htx_bary : tx = wA * (-s) + wB * s + wP * x₀ := by
      dsimp only [wA, wB, wP, den]
      field_simp [hs.ne', hcy.ne']
      ring
    have hty_bary : ty = wA * c + wB * c + wP * y₀ := by
      dsimp only [wA, wB, wP, den]
      field_simp [hs.ne', hcy.ne']
      ring
    have hnorm_lt : tx ^ 2 + ty ^ 2 < 1 := by
      have hid_poly : tx ^ 2 + ty ^ 2 +
          wA * wB * (4 * s ^ 2) +
          wA * wP * ((-s - x₀) ^ 2 + (c - y₀) ^ 2) +
          wB * wP * ((s - x₀) ^ 2 + (c - y₀) ^ 2) =
          wA * (s ^ 2 + c ^ 2) + wB * (s ^ 2 + c ^ 2) + wP * (x₀ ^ 2 + y₀ ^ 2) := by
        rw [htx_bary, hty_bary]
        linear_combination
          (wA * (s ^ 2 + c ^ 2) + wB * (s ^ 2 + c ^ 2) + wP * (x₀ ^ 2 + y₀ ^ 2)) * hw_sum
      rw [hsc] at hid_poly
      have hP_term : wP * (x₀ ^ 2 + y₀ ^ 2) ≤ wP * 1 :=
        mul_le_mul_of_nonneg_left hP_disk hwP_nonneg
      have hAB_pos : 0 < wA * wB * (4 * s ^ 2) := by positivity
      have hAP_nonneg : 0 ≤ wA * wP * ((-s - x₀) ^ 2 + (c - y₀) ^ 2) := by positivity
      have hBP_nonneg : 0 ≤ wB * wP * ((s - x₀) ^ 2 + (c - y₀) ^ 2) := by positivity
      linarith
    linarith
  have hneg_l : 2 * s * (c - ty) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hpos_r : 0 < 2 * s * (c - y₀) := by positivity
  exact mul_neg_of_neg_of_pos hneg_l hpos_r

private lemma std_ab_det (s c x y : ℝ) :
    (c - c) * (x - -s) - (s - -s) * (y - c) = 2 * s * (c - y) := by ring

private lemma std_incircle_unit_norm_sq {w wx wy : ℝ} (hw1 : w ≠ 1)
    (hW : wx ^ 2 + wy ^ 2 = (1 - w) ^ 2) :
    ((1 - w)⁻¹ * wx) ^ 2 + ((1 - w)⁻¹ * wy) ^ 2 = 1 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.2 hw1.symm
  have hmul : (1 - w) ^ 2 * (((1 - w)⁻¹ * wx) ^ 2 + ((1 - w)⁻¹ * wy) ^ 2) =
      (1 - w) ^ 2 * 1 := by
    have hx : (1 - w) * ((1 - w)⁻¹ * wx) = wx := mul_inv_cancel_left₀ h1w wx
    have hy : (1 - w) * ((1 - w)⁻¹ * wy) = wy := mul_inv_cancel_left₀ h1w wy
    calc
      (1 - w) ^ 2 * (((1 - w)⁻¹ * wx) ^ 2 + ((1 - w)⁻¹ * wy) ^ 2)
          = ((1 - w) * ((1 - w)⁻¹ * wx)) ^ 2 + ((1 - w) * ((1 - w)⁻¹ * wy)) ^ 2 := by ring
      _ = wx ^ 2 + wy ^ 2 := by rw [hx, hy]
      _ = (1 - w) ^ 2 * 1 := by linarith
  exact mul_left_cancel₀ (pow_ne_zero 2 h1w) hmul

private lemma std_incircle_tangent_dist_sq {w wx wy : ℝ} (hw1 : w ≠ 1)
    (hW : wx ^ 2 + wy ^ 2 = (1 - w) ^ 2) :
    ((1 - w)⁻¹ * wx - wx) ^ 2 + ((1 - w)⁻¹ * wy - wy) ^ 2 = w ^ 2 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.2 hw1.symm
  have hmul : (1 - w) ^ 2 * (((1 - w)⁻¹ * wx - wx) ^ 2 + ((1 - w)⁻¹ * wy - wy) ^ 2) =
      (1 - w) ^ 2 * w ^ 2 := by
    have hx : (1 - w) * ((1 - w)⁻¹ * wx - wx) = w * wx := by
      rw [mul_sub, mul_inv_cancel_left₀ h1w]; ring
    have hy : (1 - w) * ((1 - w)⁻¹ * wy - wy) = w * wy := by
      rw [mul_sub, mul_inv_cancel_left₀ h1w]; ring
    calc
      (1 - w) ^ 2 * (((1 - w)⁻¹ * wx - wx) ^ 2 + ((1 - w)⁻¹ * wy - wy) ^ 2)
          = ((1 - w) * ((1 - w)⁻¹ * wx - wx)) ^ 2 +
            ((1 - w) * ((1 - w)⁻¹ * wy - wy)) ^ 2 := by ring
      _ = (w * wx) ^ 2 + (w * wy) ^ 2 := by rw [hx, hy]
      _ = w ^ 2 * (wx ^ 2 + wy ^ 2) := by ring
      _ = (1 - w) ^ 2 * w ^ 2 := by rw [hW]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 h1w) hmul

private lemma std_incircle_unique {s c x₀ y₀ LA LB ux uy Aq Bq Cq D w : ℝ} {W : Sphere Plane}
    (hs : 0 < s) (hcy : 0 < c - y₀)
    (hP_disk : x₀ ^ 2 + y₀ ^ 2 ≤ 1)
    (hLA_pos : 0 < LA) (hLB_pos : 0 < LB)
    (hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + (c - y₀) ^ 2)
    (hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + (c - y₀) ^ 2)
    (hux : ux = ((s - x₀) * LA - (s + x₀) * LB) / (2 * s * (c - y₀)))
    (huy : uy = (LA + LB) / (2 * s))
    (hAq : Aq = ux ^ 2 + uy ^ 2 - 1) (hAq_pos : 0 < Aq)
    (hBq : Bq = x₀ * ux + y₀ * uy + 1)
    (hCq : Cq = 1 - (x₀ ^ 2 + y₀ ^ 2))
    (hD : D = Bq ^ 2 + Aq * Cq) (hD_nonneg : 0 ≤ D)
    (hw : w = (-Bq + √D) / Aq)
    (hW : IsSkewedSectorIncircle ⟨mkPlane 0 0, 1⟩
      (mkPlane (-s) c) (mkPlane s c) (mkPlane x₀ y₀) W) :
    W = ⟨mkPlane (x₀ + w * ux) (y₀ + w * uy), w⟩ := by
  have hPA_ne : 0 < (-s - x₀) ^ 2 + (c - y₀) ^ 2 := by positivity
  have hPB_ne : 0 < (s - x₀) ^ 2 + (c - y₀) ^ 2 := by positivity
  have hLA_root : √((-s - x₀) ^ 2 + (c - y₀) ^ 2) = LA := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) hLA_pos.le, Real.sq_sqrt (by positivity), hLA_sq]; ring
  have hLB_root : √((s - x₀) ^ 2 + (c - y₀) ^ 2) = LB := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) hLB_pos.le, Real.sq_sqrt (by positivity), hLB_sq]
  rcases hW with ⟨hw'_pos, hsameA, hsameB, hinfA, hinfB, htan, _⟩
  set wx' := W.center 0
  set wy' := W.center 1
  set w' := W.radius
  have hW_eq : W.center = mkPlane wx' wy' := plane_ext rfl rfl
  rw [hW_eq] at hsameA hsameB hinfA hinfB htan
  rw [std_line_sSameSide hPA_ne] at hsameA
  rw [std_line_sSameSide hPB_ne] at hsameB
  rw [std_line_infDist hPA_ne, hLA_root] at hinfA
  rw [std_line_infDist hPB_ne, hLB_root] at hinfB
  have hB_side : (c - y₀) * (s - x₀) - (-s - x₀) * (c - y₀) = 2 * s * (c - y₀) := by ring
  have hA_side : (c - y₀) * (-s - x₀) - (s - x₀) * (c - y₀) = -(2 * s * (c - y₀)) := by ring
  rw [hB_side] at hsameA
  rw [hA_side] at hsameB
  have hFA_pos : 0 < (c - y₀) * (wx' - x₀) - (-s - x₀) * (wy' - y₀) := by
    have : 0 < 2 * s * (c - y₀) := by positivity
    by_contra hle; push Not at hle
    have : ((c - y₀) * (wx' - x₀) - (-s - x₀) * (wy' - y₀)) * (2 * s * (c - y₀)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle this.le
    linarith
  have hFB_neg : (c - y₀) * (wx' - x₀) - (s - x₀) * (wy' - y₀) < 0 := by
    have : 0 < 2 * s * (c - y₀) := by positivity
    by_contra hge; push Not at hge
    have : ((c - y₀) * (wx' - x₀) - (s - x₀) * (wy' - y₀)) * -(2 * s * (c - y₀)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hge (by linarith)
    linarith
  rw [abs_of_pos hFA_pos, div_eq_iff hLA_pos.ne'] at hinfA
  rw [abs_of_neg hFB_neg, div_eq_iff hLB_pos.ne'] at hinfB
  have hwy'_eq : wy' = y₀ + w' * uy := by
    have hsum : 2 * s * (wy' - y₀) = w' * (LA + LB) := by
      linear_combination hinfA + hinfB
    rw [huy]
    field_simp [hs.ne']
    linarith
  have hwx'_eq : wx' = x₀ + w' * ux := by
    have hdiff : 2 * s * (c - y₀) * (wx' - x₀) = w' * ((s - x₀) * LA - (s + x₀) * LB) := by
      linear_combination (s - x₀) * hinfA - (s + x₀) * hinfB
    rw [hux]
    field_simp [hs.ne', hcy.ne']
    linarith
  have hw'_quad : Aq * w' ^ 2 + 2 * Bq * w' - Cq = 0 := by
    have hd_eq : dist (mkPlane wx' wy') (mkPlane 0 0) = 1 - w' := by
      change dist (mkPlane wx' wy') (⟨mkPlane 0 0, 1⟩ : Sphere Plane).center = 1 - w'
      linarith
    have hd_sq : dist (mkPlane wx' wy') (mkPlane 0 0) ^ 2 = (1 - w') ^ 2 := by rw [hd_eq]
    rw [dist_sq_plane] at hd_sq
    simp only [mkPlane_zero, mkPlane_one, sub_zero] at hd_sq
    rw [hwx'_eq, hwy'_eq] at hd_sq
    rw [hAq, hBq, hCq]
    linarith
  have hw'_eq_w : w' = w := by
    have hdisc : (Aq * w' + Bq) ^ 2 = √D ^ 2 := by
      rw [Real.sq_sqrt hD_nonneg, hD]
      linear_combination Aq * hw'_quad
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdisc with hplus | hminus
    · rw [hw, eq_div_iff hAq_pos.ne']
      linarith
    · exfalso
      have hCq_nonneg : 0 ≤ Cq := by rw [hCq]; exact sub_nonneg.2 hP_disk
      have hBq_sq_le : Bq ^ 2 ≤ D := by
        rw [hD]; exact le_add_of_nonneg_right (mul_nonneg hAq_pos.le hCq_nonneg)
      have hneg_le : -Bq ≤ √D := by
        have habs : |Bq| ≤ √D := by
          rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hD_nonneg]
          exact hBq_sq_le
        exact le_trans (neg_le_abs Bq) habs
      have hmul_pos : 0 < Aq * w' := mul_pos hAq_pos hw'_pos
      linarith
  exact Sphere.ext (by rw [hW_eq, hwx'_eq, hwy'_eq, hw'_eq_w]) hw'_eq_w

/-- Existence and uniqueness of the inscribed circle for a skewed sector in standard unit-circle
position `C₀ = ⟨!₂[0, 0], 1⟩`, `A₀ = !₂[-sin φ, cos φ]`, `B₀ = !₂[sin φ, cos φ]`,
`P₀ = !₂[x₀, y₀]`. -/
lemma std_existsUnique_skewedSectorIncircle {φ x₀ y₀ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (hP_disk : x₀ ^ 2 + y₀ ^ 2 ≤ 1) (hP_below : y₀ < Real.cos φ) :
    ∃! W : Sphere Plane, IsSkewedSectorIncircle ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀) W := by
  set s := Real.sin φ
  set c := Real.cos φ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcy : 0 < c - y₀ := sub_pos.2 hP_below
  set C₀ : Sphere Plane := ⟨mkPlane 0 0, 1⟩
  have hPA_ne : 0 < (-s - x₀) ^ 2 + (c - y₀) ^ 2 := by positivity
  have hPB_ne : 0 < (s - x₀) ^ 2 + (c - y₀) ^ 2 := by positivity
  have hAB_ne : 0 < (s - -s) ^ 2 + (c - c) ^ 2 := by nlinarith [sq_pos_of_ne_zero hs.ne']
  set LA := √((s + x₀) ^ 2 + (c - y₀) ^ 2)
  set LB := √((s - x₀) ^ 2 + (c - y₀) ^ 2)
  have hLA_pos : 0 < LA := Real.sqrt_pos.2 (by positivity)
  have hLB_pos : 0 < LB := Real.sqrt_pos.2 (by positivity)
  have hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + (c - y₀) ^ 2 := Real.sq_sqrt (by positivity)
  have hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + (c - y₀) ^ 2 := Real.sq_sqrt (by positivity)
  have hLA_root : √((-s - x₀) ^ 2 + (c - y₀) ^ 2) = LA := by congr 1; ring
  have hLB_root : √((s - x₀) ^ 2 + (c - y₀) ^ 2) = LB := rfl
  set ux := ((s - x₀) * LA - (s + x₀) * LB) / (2 * s * (c - y₀))
  set uy := (LA + LB) / (2 * s)
  have huy_gt_one : 1 < uy := by
    have h1 : s + x₀ < LA := by nlinarith
    have h2 : s - x₀ < LB := by nlinarith
    dsimp only [uy]
    rw [one_lt_div (by positivity)]
    linarith
  set Aq := ux ^ 2 + uy ^ 2 - 1
  set Bq := x₀ * ux + y₀ * uy + 1
  set Cq := 1 - (x₀ ^ 2 + y₀ ^ 2)
  have hAq : 0 < Aq := by nlinarith [sq_nonneg ux]
  have hCq : 0 ≤ Cq := by linarith
  set D := Bq ^ 2 + Aq * Cq
  have hD_nonneg : 0 ≤ D := add_nonneg (sq_nonneg Bq) (mul_nonneg hAq.le hCq)
  set w := (-Bq + √D) / Aq
  have hw_quad : Aq * w ^ 2 + 2 * Bq * w - Cq = 0 := by
    have hsqrt_sq : √D ^ 2 = D := Real.sq_sqrt hD_nonneg
    dsimp only [w]
    field_simp [hAq.ne']
    dsimp only [D]
    linear_combination hsqrt_sq
  have hw_pos : 0 < w :=
    div_pos (std_incircle_root_pos hs hsc hcy hP_disk hLA_pos hLB_pos hLA_sq hLB_sq rfl rfl
      hAq rfl rfl) hAq
  have hw_lt_one : w < 1 :=
    std_incircle_root_lt_one hs hsc hcy hP_disk hLA_sq hLB_sq rfl rfl rfl hAq rfl rfl hCq
  set wx := x₀ + w * ux
  set wy := y₀ + w * uy
  have hFA_val : (c - y₀) * (wx - x₀) - (-s - x₀) * (wy - y₀) = w * LA := by
    dsimp only [wx, wy, ux, uy]
    field_simp [hs.ne', hcy.ne']
    ring
  have hFB_val : (c - y₀) * (wx - x₀) - (s - x₀) * (wy - y₀) = -(w * LB) := by
    dsimp only [wx, wy, ux, uy]
    field_simp [hs.ne', hcy.ne']
    ring
  have hW_norm_sq : wx ^ 2 + wy ^ 2 = (1 - w) ^ 2 := by
    dsimp only [wx, wy]
    linear_combination hw_quad
  have hW_dist : dist (mkPlane wx wy) C₀.center = 1 - w := by
    rw [← sq_eq_sq₀ dist_nonneg (by linarith), dist_sq_plane]
    simp only [C₀, mkPlane_zero, mkPlane_one, sub_zero]
    exact hW_norm_sq
  refine ⟨⟨mkPlane wx wy, w⟩, ?_, ?_⟩
  · refine ⟨hw_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [std_line_sSameSide hPA_ne]
      simp only [hFA_val]
      have hB_side : (c - y₀) * (s - x₀) - (-s - x₀) * (c - y₀) = 2 * s * (c - y₀) := by ring
      rw [hB_side]
      exact mul_pos (mul_pos hw_pos hLA_pos) (by positivity)
    · rw [std_line_sSameSide hPB_ne]
      simp only [hFB_val]
      have hA_side : (c - y₀) * (-s - x₀) - (s - x₀) * (c - y₀) = -(2 * s * (c - y₀)) := by ring
      rw [hA_side]
      nlinarith [mul_pos hw_pos hLB_pos, show 0 < 2 * s * (c - y₀) by positivity]
    · rw [std_line_infDist hPA_ne, hLA_root, hFA_val, abs_of_pos (mul_pos hw_pos hLA_pos),
        mul_div_cancel_right₀ _ hLA_pos.ne']
    · rw [std_line_infDist hPB_ne, hLB_root, hFB_val, abs_neg,
        abs_of_pos (mul_pos hw_pos hLB_pos), mul_div_cancel_right₀ _ hLB_pos.ne']
    · dsimp only [C₀]
      linarith [hW_dist]
    · refine ⟨mkPlane ((1 - w)⁻¹ * wx) ((1 - w)⁻¹ * wy), ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_sphere, C₀]
        rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_plane]
        simp only [mkPlane_zero, mkPlane_one, sub_zero, one_pow]
        exact std_incircle_unit_norm_sq hw_lt_one.ne hW_norm_sq
      · apply std_line_sOppSide_of_neg hAB_ne
        rw [std_ab_det s c ((1 - w)⁻¹ * wx) ((1 - w)⁻¹ * wy), std_ab_det s c x₀ y₀]
        exact std_incircle_arc_side hs hsc hcy hP_disk hw_pos hw_lt_one hLA_pos hLB_pos
          hLA_sq hLB_sq hFA_val hFB_val hW_norm_sq
      · simp only [mem_sphere]
        rw [← sq_eq_sq₀ dist_nonneg hw_pos.le, dist_sq_plane]
        simp only [mkPlane_zero, mkPlane_one]
        exact std_incircle_tangent_dist_sq hw_lt_one.ne hW_norm_sq
  · exact fun W hW ↦ std_incircle_unique hs hcy hP_disk hLA_pos hLB_pos hLA_sq hLB_sq
      rfl rfl rfl hAq rfl rfl rfl hD_nonneg rfl hW

/-- **Existence and uniqueness of the incircle of a skewed sector** (`arXiv:2101.02593v1`,
Section 1, p. 10): every skewed sector `APB` on circle `C` admits a unique inscribed circle `W`
tangent to sides `PA`, `PB` and internally tangent to the arc `skewedSectorArc C A B P`. -/
theorem existsUnique_skewedSectorIncircle {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) :
    ∃! W : Sphere Plane, IsSkewedSectorIncircle C A B P W := by
  obtain ⟨T, φ, x₀, y₀, hφ0, hφπ, hP_disk, hP_below, hTC, hTA, hTB, hTP⟩ := exists_std_position h
  have hr_pos : 0 < C.radius := h.radius_pos
  have hrinv_pos : 0 < C.radius⁻¹ := inv_pos.2 hr_pos
  set H := AffineMap.homothety C.center C.radius⁻¹
  have hH_center : H C.center = C.center := AffineMap.homothety_apply_same C.center C.radius⁻¹
  obtain ⟨W₀, hW₀_prop, hW₀_uniq⟩ :=
    std_existsUnique_skewedSectorIncircle hφ0 hφπ hP_disk hP_below
  let invH : Plane ≃ᵃ[ℝ] Plane :=
    AffineEquiv.homothetyUnitsMulHom C.center (Units.mk0 C.radius hr_pos.ne')
  have hinvH_app : ∀ X : Plane, invH X = AffineMap.homothety C.center C.radius X := fun _ ↦ rfl
  have hH_inv : ∀ X : Plane, H (invH X) = X := by
    intro X
    dsimp only [H, invH]
    rw [AffineMap.homothety_apply, AffineEquiv.coe_homothetyUnitsMulHom_apply,
      AffineMap.homothety_apply]
    simp only [Units.val_mk0, vadd_vsub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, vsub_vadd]
  have hC_std : (⟨T (H C.center), C.radius⁻¹ * C.radius⟩ : Sphere Plane) = ⟨mkPlane 0 0, 1⟩ := by
    ext
    · rw [hH_center, hTC]
    · exact inv_mul_cancel₀ hr_pos.ne'
  have h_iff : ∀ W : Sphere Plane, IsSkewedSectorIncircle C A B P W ↔
      IsSkewedSectorIncircle ⟨mkPlane 0 0, 1⟩
        (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
        (mkPlane x₀ y₀) ⟨T (H W.center), C.radius⁻¹ * W.radius⟩ := by
    intro W
    rw [← isSkewedSectorIncircle_homothety_iff C.center hrinv_pos C A B P W,
      ← isSkewedSectorIncircle_map_iff T ⟨H C.center, C.radius⁻¹ * C.radius⟩ (H A) (H B) (H P)
        ⟨H W.center, C.radius⁻¹ * W.radius⟩, hC_std, hTA, hTB, hTP]
  refine ⟨⟨invH (T.symm W₀.center), C.radius * W₀.radius⟩, ?_, ?_⟩
  · dsimp only
    rw [h_iff _]
    have hW_std : (⟨T (H (invH (T.symm W₀.center))),
        C.radius⁻¹ * (C.radius * W₀.radius)⟩ : Sphere Plane) = W₀ := by
      ext
      · rw [hH_inv, T.apply_symm_apply]
      · exact inv_mul_cancel_left₀ hr_pos.ne' W₀.radius
    rw [hW_std]
    exact hW₀_prop
  · intro W hW
    have hW_eq : (⟨T (H W.center), C.radius⁻¹ * W.radius⟩ : Sphere Plane) = W₀ :=
      hW₀_uniq _ ((h_iff W).1 hW)
    have hc_eq : T (H W.center) = W₀.center := congrArg Sphere.center hW_eq
    have hr_eq : C.radius⁻¹ * W.radius = W₀.radius := congrArg Sphere.radius hW_eq
    ext
    · have h1 : H W.center = T.symm W₀.center := by
        rw [← hc_eq, T.symm_apply_apply]
      have h2 : invH (H W.center) = invH (T.symm W₀.center) := congrArg invH h1
      have hinvH_H : invH (H W.center) = W.center := by
        dsimp only [H, invH]
        rw [AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
          AffineMap.homothety_apply]
        simp only [Units.val_mk0, vadd_vsub, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
          vsub_vadd]
      rw [← hinvH_H, h2, hinvH_app]
    · change W.radius = C.radius * W₀.radius
      rw [← hr_eq, mul_inv_cancel_left₀ hr_pos.ne']

/-- The unique inscribed circle `W` of skewed sector `APB` on circle `C`. -/
def skewedSectorIncircle (C : Sphere Plane) (A B P : Plane) : Sphere Plane :=
  Classical.epsilon (IsSkewedSectorIncircle C A B P)

/-- The inradius `w` of skewed sector `APB` on circle `C`. -/
def skewedSectorInradius (C : Sphere Plane) (A B P : Plane) : ℝ :=
  (skewedSectorIncircle C A B P).radius

lemma skewedSectorIncircle_spec {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    IsSkewedSectorIncircle C A B P (skewedSectorIncircle C A B P) :=
  Classical.epsilon_spec (existsUnique_skewedSectorIncircle h).exists

lemma skewedSectorIncircle_eq_of_isSkewedSectorIncircle {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) {W : Sphere Plane} (hW : IsSkewedSectorIncircle C A B P W) :
    skewedSectorIncircle C A B P = W :=
  (existsUnique_skewedSectorIncircle h).unique (skewedSectorIncircle_spec h) hW

lemma skewedSectorInradius_eq_of_isSkewedSectorIncircle {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) {W : Sphere Plane} (hW : IsSkewedSectorIncircle C A B P W) :
    skewedSectorInradius C A B P = W.radius :=
  congrArg Sphere.radius (skewedSectorIncircle_eq_of_isSkewedSectorIncircle h hW)

lemma skewedSectorInradius_pos {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    0 < skewedSectorInradius C A B P :=
  (skewedSectorIncircle_spec h).1

/-- Symmetry of `skewedSectorInradius` in the arc endpoints `A` and `B`. -/
lemma skewedSectorInradius_symm {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    skewedSectorInradius C B A P = skewedSectorInradius C A B P :=
  skewedSectorInradius_eq_of_isSkewedSectorIncircle h.symm
    ((isSkewedSectorIncircle_symm_iff C A B P _).2 (skewedSectorIncircle_spec h))

/-- Affine-isometry invariance of `skewedSectorInradius`. -/
lemma skewedSectorInradius_map (f : Plane ≃ᵃⁱ[ℝ] Plane) {C : Sphere Plane} {A B P : Plane}
    (h : IsSkewedSector C A B P) :
    skewedSectorInradius ⟨f C.center, C.radius⟩ (f A) (f B) (f P) =
      skewedSectorInradius C A B P := by
  have hW : IsSkewedSectorIncircle ⟨f C.center, C.radius⟩ (f A) (f B) (f P)
      ⟨f (skewedSectorIncircle C A B P).center, (skewedSectorIncircle C A B P).radius⟩ :=
    (isSkewedSectorIncircle_map_iff f C A B P _).2 (skewedSectorIncircle_spec h)
  exact skewedSectorInradius_eq_of_isSkewedSectorIncircle
    ((isSkewedSector_map_iff f C A B P).2 h)
    (W := ⟨f (skewedSectorIncircle C A B P).center, (skewedSectorIncircle C A B P).radius⟩) hW

/-- Positive homothety scaling of `skewedSectorInradius`. -/
lemma skewedSectorInradius_homothety (O : Plane) {r : ℝ} (hr : 0 < r)
    {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    skewedSectorInradius ⟨AffineMap.homothety O r C.center, r * C.radius⟩
      (AffineMap.homothety O r A) (AffineMap.homothety O r B) (AffineMap.homothety O r P) =
      r * skewedSectorInradius C A B P := by
  have hW : IsSkewedSectorIncircle ⟨AffineMap.homothety O r C.center, r * C.radius⟩
      (AffineMap.homothety O r A) (AffineMap.homothety O r B) (AffineMap.homothety O r P)
      ⟨AffineMap.homothety O r (skewedSectorIncircle C A B P).center,
        r * (skewedSectorIncircle C A B P).radius⟩ :=
    (isSkewedSectorIncircle_homothety_iff O hr C A B P _).2 (skewedSectorIncircle_spec h)
  exact skewedSectorInradius_eq_of_isSkewedSectorIncircle
    ((isSkewedSector_homothety_iff O hr C A B P).2 h)
    (W := ⟨AffineMap.homothety O r (skewedSectorIncircle C A B P).center,
      r * (skewedSectorIncircle C A B P).radius⟩) hW

end Papers.arxiv_2101_02593
