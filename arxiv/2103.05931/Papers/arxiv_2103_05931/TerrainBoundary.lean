module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TerrainSPT
public import Papers.arxiv_2103_05931.TerrainTriang

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Topology.JordanCurve.Enclosure
import TauCeti.Topology.FilledHull

/-!
# Convex Boundary Geometry, Polar-Angle Helpers, and Cyclic Boundary Ordering

This module establishes the convex-domain boundary geometry and polar-angle utilities used to glue
per-face constrained triangulations on a `PolyhedralTerrain`:

1. **Convexity homothety and radial boundary bijection**: `interior D.outer.region =
   D.outer.interior`, open segments meeting `D.outer.interior` lie entirely inside it, open
   segments meeting `∂D` lie entirely in `∂D`, radial projection `z ↦ polarAngle (z - z₀)` bijects
   `∂D` onto `[0, 2π)`, and every boundary edge keeps `D` on one closed half-plane.
2. **Simplicial face helpers and polar-angle lemmas**: CCW orientation of every affine face
   (`exists_face_ccw`), distinct-face intersection classification (`distinct_faces_inter_classify`),
   and cyclic `triAngle` helpers.
3. **Cyclic boundary ordering (`exists_cyclic_boundary_of_pslg`)**: any admissible PSLG covering
   `∂D \ V` with boundary edges induces a unique cyclic CCW boundary cycle `b : Fin k → ↥V`
   (`k ≥ 3`, `b 0 = root`).
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2103_05931

/-! ### 1. Convexity Homothety and Radial Boundary Geometry -/

section ConvexBoundaryGeometry

/-- The topological interior of `D.outer.region` equals `D.outer.interior` (`jordanInside ∂D`). -/
theorem TriangulatedConvexPolygon.interior_region_eq (D : TriangulatedConvexPolygon) :
    interior D.outer.region = D.outer.interior := by
  have hJ := D.outer.isJordanCurve_boundary
  rw [D.outer.region_eq_filledHull, D.outer.interior_eq_jordanInside,
    ← hJ.closure_jordanInside, hJ.interior_closure_jordanInside]

/-- Characterization of `D.outer.interior` by open balls contained in `D.outer.region`. -/
theorem TriangulatedConvexPolygon.mem_interior_iff_exists_ball (D : TriangulatedConvexPolygon)
    {z : ℂ} : z ∈ D.outer.interior ↔ ∃ r > 0, Metric.ball z r ⊆ D.outer.region := by
  rw [← D.interior_region_eq, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]

/-- Every point of `D.outer.boundary` lies in `D.outer.region`. -/
theorem TriangulatedConvexPolygon.boundary_subset_region (D : TriangulatedConvexPolygon) :
    D.outer.boundary ⊆ D.outer.region :=
  D.outer.region_eq_filledHull ▸ TauCeti.subset_filledHull

/-- `D.outer.interior` and `D.outer.boundary` are disjoint. -/
theorem TriangulatedConvexPolygon.disjoint_interior_boundary (D : TriangulatedConvexPolygon) :
    Disjoint D.outer.interior D.outer.boundary :=
  D.outer.interior_eq_jordanInside ▸ TauCeti.disjoint_jordanInside_self D.outer.boundary

/-- Every point of `D.outer.region` lies in `D.outer.interior` or `D.outer.boundary`. -/
theorem TriangulatedConvexPolygon.mem_interior_or_boundary (D : TriangulatedConvexPolygon)
    {z : ℂ} (hz : z ∈ D.outer.region) : z ∈ D.outer.interior ∨ z ∈ D.outer.boundary := by
  by_cases h : z ∈ D.outer.boundary
  · exact Or.inr h
  · left
    rw [D.outer.interior_eq_jordanInside, TauCeti.jordanInside_def, ← D.outer.region_eq_filledHull]
    exact ⟨hz, h⟩

/-- **Convex homothety into the interior**: if `a ∈ D`, `y ∈ int D`, and `0 < t ≤ 1`, then
`(1 - t) • a + t • y ∈ int D`. -/
theorem TriangulatedConvexPolygon.convex_homothety_mem_interior (D : TriangulatedConvexPolygon)
    {a y : ℂ} (ha : a ∈ D.outer.region) (hy : y ∈ D.outer.interior) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) : (1 - t) • a + t • y ∈ D.outer.interior := by
  obtain ⟨r, hr, hball⟩ := D.mem_interior_iff_exists_ball.mp hy
  refine D.mem_interior_iff_exists_ball.mpr ⟨t * r, mul_pos ht0 hr, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball] at hw
  set y' : ℂ := y + t⁻¹ • (w - ((1 - t) • a + t • y))
  have hy'_ball : y' ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y' - y = t⁻¹ • (w - ((1 - t) • a + t • y)) := by simp [y']
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), ← dist_eq_norm]
    have h1 := mul_lt_mul_of_pos_left hw (inv_pos.mpr ht0)
    rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at h1
  have hw_eq : w = (1 - t) • a + t • y' := by
    simp only [y', smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hw_eq]
  exact D.convex_domain ha (hball hy'_ball) (sub_nonneg.mpr ht1) ht0.le (by ring)

/-- If a closed segment between points of `D` contains an interior point of `D`, then its entire
open segment lies in `D.outer.interior`. -/
theorem TriangulatedConvexPolygon.openSegment_subset_interior_of_mem_interior
    (D : TriangulatedConvexPolygon) {a b x : ℂ} (ha : a ∈ D.outer.region) (hb : b ∈ D.outer.region)
    (hx_seg : x ∈ segment ℝ a b) (hx_int : x ∈ D.outer.interior) :
    openSegment ℝ a b ⊆ D.outer.interior := by
  rw [segment_eq_image] at hx_seg
  obtain ⟨s, ⟨hs0, hs1⟩, hs_eq⟩ := hx_seg
  dsimp only at hs_eq
  intro z hz
  rw [openSegment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hz
  dsimp only at ht_eq
  rcases lt_trichotomy t s with hts | rfl | hst
  · have hpos : 0 < s := ht0.trans hts
    have hz_eq : z = (1 - t / s) • a + (t / s) • x := by
      rw [← ht_eq, ← hs_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hpos.ne']
      have h1 : (1 - t / s) + (t / s) * (1 - s) = 1 - t := by field_simp [hpos.ne']; ring
      rw [← add_assoc, ← add_smul, h1]
    rw [hz_eq]
    exact D.convex_homothety_mem_interior ha hx_int (div_pos ht0 hpos)
      ((div_le_one hpos).mpr hts.le)
  · rwa [← ht_eq, hs_eq]
  · have hpos : 0 < 1 - s := sub_pos.mpr (hst.trans ht1)
    have hz_eq : z = (1 - (1 - t) / (1 - s)) • b + ((1 - t) / (1 - s)) • x := by
      rw [← ht_eq, ← hs_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hpos.ne']
      have h1 : (1 - (1 - t) / (1 - s)) + ((1 - t) / (1 - s)) * s = t := by
        field_simp [hpos.ne']; ring
      rw [← add_assoc, add_comm ((1 - (1 - t) / (1 - s)) • b), add_assoc, ← add_smul, h1]
    rw [hz_eq]
    exact D.convex_homothety_mem_interior hb hx_int (div_pos (sub_pos.mpr ht1) hpos)
      ((div_le_one hpos).mpr (by linarith))

/-- If the open segment between points of `D` meets `∂D`, then the entire closed segment lies in
`∂D`. -/
theorem TriangulatedConvexPolygon.segment_subset_boundary_of_openSegment_inter_boundary
    (D : TriangulatedConvexPolygon) {a b x : ℂ} (ha : a ∈ D.outer.region) (hb : b ∈ D.outer.region)
    (hx_open : x ∈ openSegment ℝ a b) (hx_bd : x ∈ D.outer.boundary) :
    segment ℝ a b ⊆ D.outer.boundary := by
  intro y hy
  by_contra hnot_bd
  have hy_reg : y ∈ D.outer.region := D.convex_domain.segment_subset ha hb hy
  have hy_int : y ∈ D.outer.interior := (D.mem_interior_or_boundary hy_reg).resolve_right hnot_bd
  have hx_int : x ∈ D.outer.interior :=
    D.openSegment_subset_interior_of_mem_interior ha hb hy hy_int hx_open
  exact Set.disjoint_left.mp D.disjoint_interior_boundary hx_int hx_bd

/-- Radial polar angle from any interior point `z₀ ∈ int D` is injective on `∂D`. -/
theorem TriangulatedConvexPolygon.polarAngle_injOn_boundary (D : TriangulatedConvexPolygon)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D.outer.interior) :
    Set.InjOn (fun z : ℂ ↦ polarAngle (z - z₀)) D.outer.boundary := by
  intro x hx y hy hθ
  dsimp only at hθ
  have hxz : x - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
    Set.disjoint_left.mp D.disjoint_interior_boundary (h ▸ hz₀) hx
  have hyz : y - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
    Set.disjoint_left.mp D.disjoint_interior_boundary (h ▸ hz₀) hy
  have hnx : 0 < ‖x - z₀‖ := norm_pos_iff.mpr hxz
  have hny : 0 < ‖y - z₀‖ := norm_pos_iff.mpr hyz
  have hcos : (x - z₀).re / ‖x - z₀‖ = (y - z₀).re / ‖y - z₀‖ := by
    rw [← cos_polarAngle hxz, ← cos_polarAngle hyz, hθ]
  have hsin : (x - z₀).im / ‖x - z₀‖ = (y - z₀).im / ‖y - z₀‖ := by
    rw [← sin_polarAngle (x - z₀), ← sin_polarAngle (y - z₀), hθ]
  have hvec : x - z₀ = (‖x - z₀‖ / ‖y - z₀‖) • (y - z₀) := by
    apply Complex.ext
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      have := (div_eq_div_iff hnx.ne' hny.ne').mp hcos
      field_simp [hny.ne']; linarith
    · rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      have := (div_eq_div_iff hnx.ne' hny.ne').mp hsin
      field_simp [hny.ne']; linarith
  rcases lt_trichotomy ‖x - z₀‖ ‖y - z₀‖ with hlt | heq | hgt
  · exfalso
    set r := ‖x - z₀‖ / ‖y - z₀‖
    have hr1 : r < 1 := (div_lt_one hny).mpr hlt
    have hx_eq : x = (1 - (1 - r)) • y + (1 - r) • z₀ := by
      have hadd := congrArg (· + z₀) hvec
      simp only [sub_add_cancel] at hadd
      rw [hadd]; module
    have hx_int : x ∈ D.outer.interior := by
      rw [hx_eq]
      exact D.convex_homothety_mem_interior (D.boundary_subset_region hy) hz₀
        (sub_pos.mpr hr1) (by linarith [div_pos hnx hny])
    exact Set.disjoint_left.mp D.disjoint_interior_boundary hx_int hx
  · rw [heq, div_self hny.ne', one_smul] at hvec
    exact sub_left_inj.mp hvec
  · exfalso
    set r := ‖y - z₀‖ / ‖x - z₀‖
    have hr1 : r < 1 := (div_lt_one hnx).mpr hgt
    have hy_eq : y = (1 - (1 - r)) • x + (1 - r) • z₀ := by
      have hinv : y - z₀ = r • (x - z₀) := by
        rw [hvec, smul_smul]; dsimp only [r]
        have : ‖y - z₀‖ / ‖x - z₀‖ * (‖x - z₀‖ / ‖y - z₀‖) = 1 := by
          field_simp [hnx.ne', hny.ne']
        rw [this, one_smul]
      have hadd := congrArg (· + z₀) hinv
      simp only [sub_add_cancel] at hadd
      rw [hadd]; module
    have hy_int : y ∈ D.outer.interior := by
      rw [hy_eq]
      exact D.convex_homothety_mem_interior (D.boundary_subset_region hx) hz₀
        (sub_pos.mpr hr1) (by linarith [div_pos hny hnx])
    exact Set.disjoint_left.mp D.disjoint_interior_boundary hy_int hy

/-- For any interior point `z₀ ∈ int D` and angle `θ ∈ [0, 2π)`, the ray from `z₀` in direction `θ`
intersects `∂D` at a point `q ∈ ∂D` with `polarAngle (q - z₀) = θ`. -/
theorem TriangulatedConvexPolygon.exists_boundary_on_ray (D : TriangulatedConvexPolygon)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D.outer.interior) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi) :
    ∃ q ∈ D.outer.boundary, polarAngle (q - z₀) = θ := by
  let u : ℂ := ⟨Real.cos θ, Real.sin θ⟩
  have hu_norm : ‖u‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [u, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ z₀ + t • u ∈ D.outer.region}
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (D.outer.isCompact_region.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨r, hr, hball⟩ := D.mem_interior_iff_exists_ball.mp hz₀
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hball (Metric.mem_ball_self hr)⟩
  obtain ⟨R, hR⟩ := D.outer.isCompact_region.isBounded.subset_closedBall z₀
  have hS_bdd : BddAbove S := by
    refine ⟨max R 0, fun t ht ↦ ?_⟩
    have hdist : dist (z₀ + t • u) z₀ ≤ R := Metric.mem_closedBall.mp (hR ht.2)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      hu_norm, mul_one] at hdist
    exact hdist.trans (le_max_left _ _)
  set tStar := sSup S
  have htStar_S : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htStar_pos : 0 < tStar := by
    have hr2 : r / 2 ∈ S := by
      refine ⟨(half_pos hr).le, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), hu_norm, mul_one]
      linarith
    exact (half_pos hr).trans_le (le_csSup hS_bdd hr2)
  set q := z₀ + tStar • u
  have hq_bd : q ∈ D.outer.boundary := by
    refine (D.mem_interior_or_boundary htStar_S.2).resolve_left fun hq_int ↦ ?_
    obtain ⟨ρ, hρ, hbq⟩ := D.mem_interior_iff_exists_ball.mp hq_int
    have ht'_S : tStar + ρ / 2 ∈ S := by
      refine ⟨by linarith [htStar_S.1], hbq ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z₀ + (tStar + ρ / 2) • u - q = (ρ / 2) • u := by
        simp only [q, add_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hρ), hu_norm, mul_one]
      linarith
    exact not_lt_of_ge (le_csSup hS_bdd ht'_S) (by linarith)
  refine ⟨q, hq_bd, ?_⟩
  have hqz : q - z₀ = tStar • u := by simp [q]
  have hqz_ne : q - z₀ ≠ 0 := by rw [hqz]; exact smul_ne_zero htStar_pos.ne' hu_ne
  have hnorm_qz : ‖q - z₀‖ = tStar := by
    rw [hqz, norm_smul, Real.norm_eq_abs, abs_of_pos htStar_pos, hu_norm, mul_one]
  have hcos : Real.cos (polarAngle (q - z₀)) = Real.cos θ := by
    rw [cos_polarAngle hqz_ne, hnorm_qz, hqz]
    simp [u, Complex.real_smul, htStar_pos.ne']
  have hsin : Real.sin (polarAngle (q - z₀)) = Real.sin θ := by
    rw [sin_polarAngle (q - z₀), hnorm_qz, hqz]
    simp [u, Complex.real_smul, htStar_pos.ne']
  have hpa := polarAngle_mem_Ico (q - z₀)
  have hexp : Complex.exp ((polarAngle (q - z₀) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : polarAngle (q - z₀) = θ + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
    linarith
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos, hpa.1, hθ1]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [Real.pi_pos, hpa.2, hθ0]
  rw [hk_real, hk0]; simp

/-- Every boundary edge `segment ℝ u v ⊆ ∂D` (`u ≠ v`) keeps `D.outer.region` entirely on one
closed half-plane, and every interior point `z₀ ∈ int D` satisfies `orient2D u v z₀ ≠ 0`. -/
theorem TriangulatedConvexPolygon.boundary_edge_one_side (D : TriangulatedConvexPolygon)
    {u v : ℂ} (huv : u ≠ v) (hbd : segment ℝ u v ⊆ D.outer.boundary) :
    (∀ z₁ ∈ D.outer.region, ∀ z₂ ∈ D.outer.region,
      ¬ (0 < orient2D u v z₁ ∧ orient2D u v z₂ < 0)) ∧
    (∀ z₀ ∈ D.outer.interior, orient2D u v z₀ ≠ 0) := by
  have hu : u ∈ D.outer.region := D.boundary_subset_region (hbd (left_mem_segment ℝ u v))
  have hv : v ∈ D.outer.region := D.boundary_subset_region (hbd (right_mem_segment ℝ u v))
  have hone : ∀ z₁ ∈ D.outer.region, ∀ z₂ ∈ D.outer.region,
      ¬ (0 < orient2D u v z₁ ∧ orient2D u v z₂ < 0) := by
    intro z₁ hz₁ z₂ hz₂ ⟨hpos1, hneg2⟩
    set m := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hm_bd : m ∈ D.outer.boundary := hbd (by
      rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only [m]; norm_num)
    have hpos2 : 0 < orient2D v u z₂ := by rw [orient2D_swap_first]; linarith
    have htri1 : closedTri u v z₁ ⊆ D.outer.region := by
      rw [closedTri_eq_convexHull hpos1]
      refine convexHull_min ?_ D.convex_domain
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have htri2 : closedTri v u z₂ ⊆ D.outer.region := by
      rw [closedTri_eq_convexHull hpos2]
      refine convexHull_min ?_ D.convex_domain
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hm_pos_v1 : 0 < orient2D v z₁ m := by
      rw [orient2D_affine_third v z₁ u v (1 / 2) (1 / 2) (by norm_num)]
      simp [← orient2D_cyclic u v z₁, hpos1]
    have hm_pos_1u : 0 < orient2D z₁ u m := by
      rw [orient2D_affine_third z₁ u u v (1 / 2) (1 / 2) (by norm_num)]
      simp [orient2D_cyclic z₁ u v, hpos1]
    have hm_pos_u2 : 0 < orient2D u z₂ m := by
      rw [orient2D_affine_third u z₂ u v (1 / 2) (1 / 2) (by norm_num)]
      simp [← orient2D_cyclic v u z₂, hpos2]
    have hm_pos_2v : 0 < orient2D z₂ v m := by
      rw [orient2D_affine_third z₂ v u v (1 / 2) (1 / 2) (by norm_num)]
      simp [orient2D_cyclic z₂ v u, hpos2]
    have hopen : IsOpen {w : ℂ | 0 < orient2D v z₁ w ∧ 0 < orient2D z₁ u w ∧
        0 < orient2D u z₂ w ∧ 0 < orient2D z₂ v w} :=
      ((isOpen_lt continuous_const (continuous_orient2D_third v z₁)).inter
        (isOpen_lt continuous_const (continuous_orient2D_third z₁ u))).inter
        ((isOpen_lt continuous_const (continuous_orient2D_third u z₂)).inter
          (isOpen_lt continuous_const (continuous_orient2D_third z₂ v))) |> fun h ↦ by
        convert h using 1; ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen m ⟨hm_pos_v1, hm_pos_1u, hm_pos_u2,
      hm_pos_2v⟩
    have hm_int : m ∈ D.outer.interior := by
      refine D.mem_interior_iff_exists_ball.mpr ⟨r, hr, fun w hw ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hball hw
      by_cases hori : 0 ≤ orient2D u v w
      · exact htri1 ((mem_closedTri_iff _ _ _ _).mpr ⟨hori, h1.le, h2.le⟩)
      · push Not at hori
        have hori' : 0 ≤ orient2D v u w := by rw [orient2D_swap_first]; linarith
        exact htri2 ((mem_closedTri_iff _ _ _ _).mpr ⟨hori', h3.le, h4.le⟩)
    exact Set.disjoint_left.mp D.disjoint_interior_boundary hm_int hm_bd
  refine ⟨hone, fun z₀ hz₀ h0 ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := D.mem_interior_iff_exists_ball.mp hz₀
  set n := Complex.I * (v - u)
  have hn_ne : n ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr huv.symm)
  have hn_norm : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  set δ := r / (2 * ‖n‖)
  have hδ : 0 < δ := by positivity
  have hp_mem : z₀ + δ • n ∈ D.outer.region := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ]
    have : δ * ‖n‖ = r / 2 := by dsimp [δ]; field_simp [hn_norm.ne']
    linarith)
  have hm_mem : z₀ - δ • n ∈ D.outer.region := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ]
    have : δ * ‖n‖ = r / 2 := by dsimp [δ]; field_simp [hn_norm.ne']
    linarith)
  have hsq : 0 < (v - u).re ^ 2 + (v - u).im ^ 2 := by
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr huv.symm)
    rw [Complex.normSq_apply] at this; nlinarith
  have hori_p : orient2D u v (z₀ + δ • n) = δ * ((v - u).re ^ 2 + (v - u).im ^ 2) := by
    have : orient2D u v (z₀ + δ • n) - orient2D u v z₀ =
        δ * ((v - u).re ^ 2 + (v - u).im ^ 2) := by
      simp only [n, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    linarith
  have hori_m : orient2D u v (z₀ - δ • n) = -(δ * ((v - u).re ^ 2 + (v - u).im ^ 2)) := by
    have : orient2D u v (z₀ - δ • n) - orient2D u v z₀ =
        -(δ * ((v - u).re ^ 2 + (v - u).im ^ 2)) := by
      simp only [n, orient2D_def, Complex.sub_re, Complex.sub_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    linarith
  exact hone _ hp_mem _ hm_mem ⟨by rw [hori_p]; exact mul_pos hδ hsq,
    by rw [hori_m]; linarith [mul_pos hδ hsq]⟩

end ConvexBoundaryGeometry

/-! ### 2. Face Orientation, Simplicial Intersection, and Polar-Angle Helpers -/

section FaceAndAngleHelpers

/-- Affine independence of a planar triangle implies nonzero `orient2D`. -/
theorem orient2D_ne_zero_of_affineIndependent (t : Affine.Triangle ℝ ℂ) :
    orient2D (t.points 0) (t.points 1) (t.points 2) ≠ 0 := by
  intro h0
  set p0 := t.points 0; set p1 := t.points 1; set p2 := t.points 2
  have h0' : (p1.re - p0.re) * (p2.im - p0.im) - (p1.im - p0.im) * (p2.re - p0.re) = 0 := by
    simpa [orient2D_def, p0, p1, p2] using h0
  have hre : p0.re = p1.re ∧ p1.re = p2.re := by
    let w : Fin 3 → ℝ := fun i ↦ match i with
      | ⟨0, _⟩ => p2.re - p1.re
      | ⟨1, _⟩ => p0.re - p2.re
      | ⟨2, _⟩ => p1.re - p0.re
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 0 := by
      rw [Fin.sum_univ_three]; dsimp [w]; ring
    have hlin : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • t.points i = (0 : ℂ) := by
      rw [Fin.sum_univ_three]
      change (p2.re - p1.re) • p0 + (p0.re - p2.re) • p1 + (p1.re - p0.re) • p2 = 0
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im]; linarith
    have hw0 := affineIndependent_iff.mp t.independent Finset.univ w hsum hlin
    have h1 : p0.re - p2.re = 0 := hw0 1 (Finset.mem_univ _)
    have h2 : p1.re - p0.re = 0 := hw0 2 (Finset.mem_univ _)
    exact ⟨by linarith, by linarith⟩
  have him : p0.im = p1.im ∧ p1.im = p2.im := by
    let w : Fin 3 → ℝ := fun i ↦ match i with
      | ⟨0, _⟩ => p2.im - p1.im
      | ⟨1, _⟩ => p0.im - p2.im
      | ⟨2, _⟩ => p1.im - p0.im
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 0 := by
      rw [Fin.sum_univ_three]; dsimp [w]; ring
    have hlin : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • t.points i = (0 : ℂ) := by
      rw [Fin.sum_univ_three]
      change (p2.im - p1.im) • p0 + (p0.im - p2.im) • p1 + (p1.im - p0.im) • p2 = 0
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re]; linarith
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im]; ring
    have hw0 := affineIndependent_iff.mp t.independent Finset.univ w hsum hlin
    have h1 : p0.im - p2.im = 0 := hw0 1 (Finset.mem_univ _)
    have h2 : p1.im - p0.im = 0 := hw0 2 (Finset.mem_univ _)
    exact ⟨by linarith, by linarith⟩
  exact absurd (t.independent.injective (Complex.ext hre.1 him.1)) (by decide)

/-- Every triangular face `i` of a `TriangulatedConvexPolygon` has a CCW vertex triple
`(p₀, p₁, p₂)` whose `closedTri` equals `D.faceSet i`. -/
theorem TriangulatedConvexPolygon.exists_face_ccw (D : TriangulatedConvexPolygon)
    (i : Fin D.numFaces) :
    ∃ p₀ p₁ p₂ : ℂ, 0 < orient2D p₀ p₁ p₂ ∧
      ({p₀, p₁, p₂} : Set ℂ) = Set.range (D.faces i).points ∧
      D.faceSet i = closedTri p₀ p₁ p₂ := by
  have hne := orient2D_ne_zero_of_affineIndependent (D.faces i)
  have hrange : Set.range (D.faces i).points =
      {(D.faces i).points 0, (D.faces i).points 1, (D.faces i).points 2} := by
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < orient2D ((D.faces i).points 0) ((D.faces i).points 2) ((D.faces i).points 1)
    := by
      rw [orient2D_swap]; linarith
    refine ⟨(D.faces i).points 0, (D.faces i).points 2, (D.faces i).points 1, hpos', ?_, ?_⟩
    · rw [hrange]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [D.faceSet_eq_convexHull, closedTri_eq_convexHull hpos', hrange]
      congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · exact ⟨(D.faces i).points 0, (D.faces i).points 1, (D.faces i).points 2, hpos, hrange.symm,
      by rw [D.faceSet_eq_convexHull, closedTri_eq_convexHull hpos, hrange]⟩

/-- Cyclic successor on `Fin k` (`(j + 1) % k`). -/
def finNext {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.1 + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos j).ne')⟩

theorem finNext_val {k : ℕ} (j : Fin k) : (finNext j).1 = (j.1 + 1) % k := by rfl

/-- Cyclic predecessor on `Fin k` (`(j + k - 1) % k`). -/
def finPrev {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos j).ne')⟩

theorem finPrev_val {k : ℕ} (j : Fin k) : (finPrev j).1 = (j.1 + k - 1) % k := by rfl

theorem finNext_prev {k : ℕ} (j : Fin k) : finNext (finPrev j) = j := by
  ext; simp only [finNext, finPrev]
  have hj := j.2
  by_cases h0 : j.1 = 0
  · rw [h0, zero_add]
    have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : (j.1 + k - 1) % k = j.1 - 1 := by
      have : j.1 + k - 1 = (j.1 - 1) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

theorem finPrev_next {k : ℕ} (j : Fin k) : finPrev (finNext j) = j := by
  ext; simp only [finNext, finPrev]
  have hj := j.2
  by_cases hl : j.1 + 1 = k
  · rw [hl, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (j.1 + 1) % k = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : j.1 + 1 + k - 1 = j.1 + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem finNext_injective {k : ℕ} : Function.Injective (finNext (k := k)) :=
  Function.LeftInverse.injective finPrev_next

theorem finNext_ne_self {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : finNext j ≠ j := by
  intro h; have hv := congrArg Fin.val h; simp only [finNext] at hv; have hj := j.2
  by_cases hl : j.1 + 1 = k
  · rw [hl, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Closed convex triangle associated with a `3`-vertex finset `τ : Finset ↥V`. -/
noncomputable def triClosed {V : Finset ℂ} (τ : Finset ↥V) : Set ℂ :=
  convexHull ℝ ((Subtype.val : ↥V → ℂ) '' (τ : Set ↥V))

theorem triClosed_eq_closedTri {V : Finset ℂ} {a b c : ↥V} (h : 0 < orient2D a.1 b.1 c.1) :
    triClosed ({a, b, c} : Finset ↥V) = closedTri a.1 b.1 c.1 := by
  rw [triClosed, closedTri_eq_convexHull h]
  congr 1; ext z
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩

theorem isCompact_triClosed {V : Finset ℂ} (τ : Finset ↥V) : IsCompact (triClosed τ) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (τ.finite_toSet.image _)

theorem isClosed_triClosed {V : Finset ℂ} (τ : Finset ↥V) : IsClosed (triClosed τ) :=
  (isCompact_triClosed τ).isClosed

/-- Intersection classification of two distinct faces of a `TriangulatedConvexPolygon`. -/
theorem distinct_faces_inter_classify (D : TriangulatedConvexPolygon)
    {i j : Fin D.numFaces} (hij : i ≠ j) {p₀ p₁ p₂ : ℂ} (hp : 0 < orient2D p₀ p₁ p₂)
    (hset : ({p₀, p₁, p₂} : Set ℂ) = Set.range (D.faces i).points)
    (hface : D.faceSet i = closedTri p₀ p₁ p₂) :
    Disjoint (openTri p₀ p₁ p₂) (D.faceSet j) ∧
    (∀ x y : ℂ, x ≠ y → x ∈ D.faceSet i → x ∈ D.faceSet j →
      y ∈ D.faceSet i → y ∈ D.faceSet j →
      ∃ q₀ q₁ : ℂ, q₀ ≠ q₁ ∧
        ((q₀ = p₀ ∧ q₁ = p₁) ∨ (q₀ = p₁ ∧ q₁ = p₂) ∨ (q₀ = p₂ ∧ q₁ = p₀)) ∧
        D.faceSet i ∩ D.faceSet j = segment ℝ q₀ q₁) ∧
    (∀ x : ℂ, x ∈ D.faceSet i → x ∈ D.faceSet j → x ∉ ({p₀, p₁, p₂} : Set ℂ) →
      ∃ q₀ q₁ : ℂ, q₀ ≠ q₁ ∧
        ((q₀ = p₀ ∧ q₁ = p₁) ∨ (q₀ = p₁ ∧ q₁ = p₂) ∨ (q₀ = p₂ ∧ q₁ = p₀)) ∧
        D.faceSet i ∩ D.faceSet j = segment ℝ q₀ q₁) := by
  set S : Set ℂ := Set.range (D.faces i).points ∩ Set.range (D.faces j).points
  have hinter : D.faceSet i ∩ D.faceSet j = convexHull ℝ S := by
    rw [D.faceSet_eq_convexHull, D.faceSet_eq_convexHull]; exact D.inter_eq i j
  have hS_sub : S ⊆ {p₀, p₁, p₂} := by rw [hset]; exact Set.inter_subset_left
  have hS_proper : ¬ ({p₀, p₁, p₂} ⊆ S) := by
    intro hsub
    have hle : Set.range (D.faces i).points ⊆ Set.range (D.faces j).points := by
      rw [← hset]; exact hsub.trans Set.inter_subset_right
    have heq_card : (Finset.univ.image (D.faces i).points).card =
        (Finset.univ.image (D.faces j).points).card := by
      rw [Finset.card_image_of_injective _ (D.faces i).independent.injective,
        Finset.card_image_of_injective _ (D.faces j).independent.injective]
    have hfin_sub : Finset.univ.image (D.faces i).points ⊆
        Finset.univ.image (D.faces j).points := by
      intro z hz
      rw [Finset.mem_coe.symm, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz ⊢
      exact hle hz
    have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub heq_card.ge
    have hrange_eq : Set.range (D.faces i).points = Set.range (D.faces j).points := by
      have := congrArg (fun s : Finset ℂ ↦ (s : Set ℂ)) hfin_eq
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using this
    exact hij (D.faces_injective hrange_eq)
  have hp01 : p₀ ≠ p₁ := fun h ↦ by subst h; simp at hp
  have hp12 : p₁ ≠ p₂ := fun h ↦ by subst h; simp at hp
  have hp20 : p₂ ≠ p₀ := fun h ↦ by subst h; simp at hp
  have hmissing : p₀ ∉ S ∨ p₁ ∉ S ∨ p₂ ∉ S := by
    by_contra hall; push Not at hall
    exact hS_proper (fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> tauto)
  have hdisj : Disjoint (openTri p₀ p₁ p₂) (D.faceSet j) := by
    rw [Set.disjoint_left]; intro z hz_o hz_j
    have hz_S : z ∈ convexHull ℝ S :=
      hinter ▸ ⟨hface.symm ▸ openTri_subset_closedTri _ _ _ hz_o, hz_j⟩
    rw [mem_openTri_iff] at hz_o
    have hseg_zero : ∀ a b : ℂ, z ∈ segment ℝ a b → orient2D a b z = 0 := by
      intro a b hseg; rw [segment_eq_image] at hseg; obtain ⟨t, _, ht⟩ := hseg; dsimp only at ht
      rw [← ht, orient2D_affine_third a b a b (1 - t) t (by ring)]; simp
    rcases hmissing with h0 | h1 | h2
    · have hsub : S ⊆ segment ℝ p₁ p₂ := fun w hw ↦ by
        have := hS_sub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl | rfl
        · exact absurd hw h0
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      linarith [hseg_zero p₁ p₂ (convexHull_min hsub (convex_segment p₁ p₂) hz_S), hz_o.2.1]
    · have hsub : S ⊆ segment ℝ p₂ p₀ := fun w hw ↦ by
        have := hS_sub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl | rfl
        · exact right_mem_segment ℝ _ _
        · exact absurd hw h1
        · exact left_mem_segment ℝ _ _
      linarith [hseg_zero p₂ p₀ (convexHull_min hsub (convex_segment p₂ p₀) hz_S), hz_o.2.2]
    · have hsub : S ⊆ segment ℝ p₀ p₁ := fun w hw ↦ by
        have := hS_sub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
        · exact absurd hw h2
      linarith [hseg_zero p₀ p₁ (convexHull_min hsub (convex_segment p₀ p₁) hz_S), hz_o.1]
  have hpair_of_two : (∃ a b : ℂ, a ≠ b ∧ a ∈ S ∧ b ∈ S) →
      ∃ q₀ q₁ : ℂ, q₀ ≠ q₁ ∧
        ((q₀ = p₀ ∧ q₁ = p₁) ∨ (q₀ = p₁ ∧ q₁ = p₂) ∨ (q₀ = p₂ ∧ q₁ = p₀)) ∧
        D.faceSet i ∩ D.faceSet j = segment ℝ q₀ q₁ := by
    rintro ⟨a, b, hab, haS, hbS⟩
    have ha' := hS_sub haS; have hb' := hS_sub hbS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
    have hside : ∀ {q₀ q₁ r : ℂ}, q₀ ∈ S → q₁ ∈ S → r ∉ S → S ⊆ {q₀, q₁, r} →
        convexHull ℝ S = segment ℝ q₀ q₁ := by
      intro q₀ q₁ r hq0 hq1 hr hsub
      have hSeq : S = {q₀, q₁} := by
        ext w; constructor
        · intro hw
          have := hsub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw hr
        · intro hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl <;> assumption
      rw [hSeq, convexHull_pair]
    rcases hmissing with h0 | h1 | h2
    · have ha12 : a = p₁ ∨ a = p₂ := ha'.resolve_left fun h ↦ h0 (h ▸ haS)
      have hb12 : b = p₁ ∨ b = p₂ := hb'.resolve_left fun h ↦ h0 (h ▸ hbS)
      have hp1S : p₁ ∈ S := by rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
        <;> first | exact haS | exact hbS | exact absurd rfl hab
      have hp2S : p₂ ∈ S := by rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
        <;> first | exact haS | exact hbS | exact absurd rfl hab
      refine ⟨p₁, p₂, hp12, Or.inr (Or.inl ⟨rfl, rfl⟩), hinter ▸ hside hp1S hp2S h0 (fun w hw ↦ by
        have := hS_sub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto)⟩
    · have ha20 : a = p₀ ∨ a = p₂ := by
        rcases ha' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd haS h1
        · exact Or.inr rfl
      have hb20 : b = p₀ ∨ b = p₂ := by
        rcases hb' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hbS h1
        · exact Or.inr rfl
      have hp0S : p₀ ∈ S := by rcases ha20 with rfl | rfl <;> rcases hb20 with rfl | rfl
        <;> first | exact haS | exact hbS | exact absurd rfl hab
      have hp2S : p₂ ∈ S := by rcases ha20 with rfl | rfl <;> rcases hb20 with rfl | rfl
        <;> first | exact haS | exact hbS | exact absurd rfl hab
      refine ⟨p₂, p₀, hp20, Or.inr (Or.inr ⟨rfl, rfl⟩), hinter ▸ hside hp2S hp0S h1 (fun w hw ↦ by
        have := hS_sub hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto)⟩
    · have ha01 : a = p₀ ∨ a = p₁ := by
        rcases ha' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd haS h2
      have hb01 : b = p₀ ∨ b = p₁ := by
        rcases hb' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hbS h2
      have hp0S : p₀ ∈ S := by rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
        <;> first | exact haS | exact hbS | exact absurd rfl hab
      have hp1S : p₁ ∈ S := by rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
        <;> first | exact haS | exact hbS | exact absurd rfl hab
      exact ⟨p₀, p₁, hp01, Or.inl ⟨rfl, rfl⟩, hinter ▸ hside hp0S hp1S h2 hS_sub⟩
  refine ⟨hdisj, fun x y hxy hxi hxj hyi hyj ↦ hpair_of_two ?_, fun x hxi hxj hx_not ↦
    hpair_of_two ?_⟩
  · by_contra hnot; push Not at hnot
    have hsubsing : S.Subsingleton := fun a ha b hb ↦ by
      by_contra hne; exact hnot a b hne ha hb
    have hch_subsing : (convexHull ℝ S).Subsingleton := by
      rcases hsubsing.eq_empty_or_singleton with hS0 | ⟨q, hSq⟩
      · rw [hS0, convexHull_empty]; exact Set.subsingleton_empty
      · rw [hSq, convexHull_singleton]; exact Set.subsingleton_singleton
    exact hxy (hch_subsing (hinter ▸ ⟨hxi, hxj⟩) (hinter ▸ ⟨hyi, hyj⟩))
  · by_contra hnot; push Not at hnot
    have hsubsing : S.Subsingleton := fun a ha b hb ↦ by
      by_contra hne; exact hnot a b hne ha hb
    rcases hsubsing.eq_empty_or_singleton with hS0 | ⟨q, hSq⟩
    · have hxS : x ∈ convexHull ℝ S := hinter ▸ ⟨hxi, hxj⟩
      rw [hS0, convexHull_empty] at hxS; exact hxS
    · have hxS : x ∈ convexHull ℝ S := hinter ▸ ⟨hxi, hxj⟩
      rw [hSq, convexHull_singleton, Set.mem_singleton_iff] at hxS
      exact hx_not (hxS ▸ hS_sub (hSq ▸ Set.mem_singleton q))

/-- Every point of `openTri a b c` with `a, b, c ∈ closedTri p₀ p₁ p₂` lies in
`openTri p₀ p₁ p₂`. -/
theorem openTri_subset_face_openTri {p₀ p₁ p₂ a b c : ℂ} (hp : 0 < orient2D p₀ p₁ p₂)
    (ha : a ∈ closedTri p₀ p₁ p₂) (hb : b ∈ closedTri p₀ p₁ p₂) (hc : c ∈ closedTri p₀ p₁ p₂)
    (habc : 0 < orient2D a b c) :
    openTri a b c ⊆ openTri p₀ p₁ p₂ := by
  have hcl_sub : closedTri a b c ⊆ closedTri p₀ p₁ p₂ := by
    rw [closedTri_eq_convexHull habc, closedTri_eq_convexHull hp]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> rwa [← closedTri_eq_convexHull hp]
  have hball_not_seg : ∀ {q₀ q₁ z : ℂ} {r : ℝ}, 0 < r → q₀ ≠ q₁ → z ∈ segment ℝ q₀ q₁ →
      (∀ w ∈ Metric.ball z r, 0 ≤ orient2D q₀ q₁ w) → False := by
    intro q₀ q₁ z r hr hne hseg hall
    rw [segment_eq_image] at hseg; obtain ⟨t, _, ht⟩ := hseg; dsimp only at ht
    have h0 : orient2D q₀ q₁ z = 0 := by
      rw [← ht, orient2D_affine_third q₀ q₁ q₀ q₁ (1 - t) t (by ring)]; simp
    set n := Complex.I * (q₁ - q₀)
    have hne' : q₁ - q₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr (mul_ne_zero Complex.I_ne_zero hne')
    set δ := r / (2 * ‖n‖)
    have hw_ball : z - δ • n ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : δ * ‖n‖ = r / 2 := by dsimp [δ]; field_simp [hn_pos.ne']
      linarith
    have hori : orient2D q₀ q₁ (z - δ • n) = -(δ * ((q₁ - q₀).re ^ 2 + (q₁ - q₀).im ^ 2)) := by
      have : orient2D q₀ q₁ (z - δ • n) - orient2D q₀ q₁ z =
          -(δ * ((q₁ - q₀).re ^ 2 + (q₁ - q₀).im ^ 2)) := by
        simp only [n, orient2D_def, Complex.sub_re, Complex.sub_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]; ring
      linarith
    have hsq : 0 < (q₁ - q₀).re ^ 2 + (q₁ - q₀).im ^ 2 := by
      have := Complex.normSq_pos.mpr hne'; rw [Complex.normSq_apply] at this; nlinarith
    linarith [hall _ hw_ball, mul_pos (show 0 < δ by positivity) hsq]
  intro z hz
  have hz_cl : z ∈ closedTri p₀ p₁ p₂ := hcl_sub (openTri_subset_closedTri _ _ _ hz)
  by_contra hnot_o
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_openTri a b c) z hz
  have hball_cl : ∀ w ∈ Metric.ball z r, w ∈ closedTri p₀ p₁ p₂ := fun w hw ↦
    hcl_sub (openTri_subset_closedTri _ _ _ (hball hw))
  rcases mem_sides_of_mem_closedTri_not_openTri hp hz_cl hnot_o with hs | hs | hs
  · exact hball_not_seg hr (fun h ↦ by subst h; simp at hp) hs fun w hw ↦
      ((mem_closedTri_iff _ _ _ _).mp (hball_cl w hw)).1
  · exact hball_not_seg hr (fun h ↦ by subst h; rw [orient2D_cyclic p₀ p₁ p₁] at hp; simp at hp) hs
      fun w hw ↦ ((mem_closedTri_iff _ _ _ _).mp (hball_cl w hw)).2.1
  · exact hball_not_seg hr (fun h ↦ by subst h; rw [← orient2D_cyclic p₂ p₂ p₁] at hp; simp at hp)
      hs fun w hw ↦ ((mem_closedTri_iff _ _ _ _).mp (hball_cl w hw)).2.2

/-- Sorting a finset `S` by a strictly injective real key `f` gives a strictly increasing bijection
`Fin S.card ≃ ↥S`. -/
theorem exists_sorted_by_key {α : Type*} (S : Finset α) (f : α → ℝ)
    (hinj : Set.InjOn f (S : Set α)) :
    ∃ e : Fin S.card ≃ ↥S, ∀ i j : Fin S.card, i < j → f (e i).1 < f (e j).1 := by
  classical
  let L : List α := S.toList.mergeSort (fun a b ↦ decide (f a ≤ f b))
  have hperm : L.Perm S.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hlen : L.length = S.card := hperm.length_eq.trans S.length_toList
  have hmem : ∀ i : Fin S.card, L.get (i.cast hlen.symm) ∈ S := fun i ↦
    Finset.mem_toList.mp (hperm.subset (List.get_mem L (i.cast hlen.symm)))
  have hpw : L.Pairwise (fun a b ↦ f a ≤ f b) :=
    (List.pairwise_mergeSort (l := S.toList) (le := fun a b ↦ decide (f a ≤ f b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)).imp
      (by intro a b h; simpa using h)
  let g : Fin S.card → ↥S := fun i ↦ ⟨L.get (i.cast hlen.symm), hmem i⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hidx := (List.nodup_iff_injective_get.mp hnodup) (congrArg Subtype.val hij)
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp⟩),
    fun i j hij ↦ ?_⟩
  have hle : f (g i).1 ≤ f (g j).1 :=
    List.pairwise_iff_get.mp hpw (i.cast hlen.symm) (j.cast hlen.symm) hij
  exact lt_of_le_of_ne hle fun heq ↦
    hij.ne (hginj (Subtype.ext (hinj (g i).2 (g j).2 heq)))

/-- Positive real scaling preserves `polarAngle`. -/
theorem polarAngle_pos_smul {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    polarAngle (c • w) = polarAngle w := by
  have hcw : c • w ≠ 0 := smul_ne_zero hc.ne' hw
  have hnorm : ‖c • w‖ = c * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hcos : Real.cos (polarAngle (c • w)) = Real.cos (polarAngle w) := by
    rw [cos_polarAngle hcw, cos_polarAngle hw, hnorm]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [mul_div_mul_left _ _ hc.ne']
  have hsin : Real.sin (polarAngle (c • w)) = Real.sin (polarAngle w) := by
    rw [sin_polarAngle _, sin_polarAngle _, hnorm]
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    rw [mul_div_mul_left _ _ hc.ne']
  have hexp : Complex.exp ((polarAngle (c • w) : ℂ) * Complex.I) =
      Complex.exp ((polarAngle w : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_r : polarAngle (c • w) = polarAngle w + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
    linarith
  have h1 := polarAngle_mem_Ico (c • w); have h2 := polarAngle_mem_Ico w
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h1.1, h2.2, Real.pi_pos]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [h1.2, h2.1, Real.pi_pos]
  rw [hk_r, hk0]; simp

/-- Sine formula for `triAngle u v` in terms of `orient2D 0 u v`. -/
theorem sin_triAngle_eq {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (triAngle u v) = orient2D 0 u v / (‖u‖ * ‖v‖) := by
  have him := congrArg Complex.im (cexp_triAngle hu hv)
  rw [Complex.exp_mul_I] at him
  have hu_nsq : Complex.normSq u = ‖u‖ ^ 2 := (Complex.sq_norm u).symm
  have hv_nsq : Complex.normSq (‖v‖ : ℂ) = ‖v‖ ^ 2 := by rw [Complex.normSq_ofReal]; ring
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
    Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, hu_nsq,
    hv_nsq] at him
  rw [him, orient2D_def]
  simp only [sub_zero]
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp [hnu, hnv]; ring

/-- Opposite nonzero vectors have `triAngle u (-u) = π`. -/
theorem triAngle_neg_eq_pi {u : ℂ} (hu : u ≠ 0) : triAngle u (-u) = Real.pi := by
  have hexp := cexp_triAngle hu (neg_ne_zero.mpr hu)
  rw [norm_neg, div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)), one_mul,
    neg_div, div_self hu] at hexp
  have hcos : Real.cos (triAngle u (-u)) = -1 := by
    have := congrArg Complex.re hexp
    rw [Complex.exp_mul_I] at this
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_im] using this
  have hrange := triAngle_mem_Ioc u (-u)
  rcases lt_trichotomy (triAngle u (-u)) Real.pi with h1 | h2 | h3
  · have hlt' := Real.strictAntiOn_cos ⟨hrange.1.le, h1.le⟩
      (Set.right_mem_Icc.mpr Real.pi_pos.le) h1
    rw [Real.cos_pi, hcos] at hlt'; linarith
  · exact h2
  · have hlt' := Real.strictAntiOn_cos ⟨by linarith [hrange.2], by linarith⟩
      (Set.right_mem_Icc.mpr Real.pi_pos.le) (show 2 * Real.pi - triAngle u (-u) < Real.pi by
        linarith)
    rw [Real.cos_two_pi_sub, Real.cos_pi, hcos] at hlt'; linarith

/-- Additivity of `triAngle` when the sum is `≤ 2π`. -/
theorem triAngle_add_of_le {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hle : triAngle u v + triAngle v w ≤ 2 * Real.pi) :
    triAngle u v + triAngle v w = triAngle u w := by
  have hexp : Complex.exp (((triAngle u v + triAngle v w : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((triAngle u w : ℂ) * Complex.I) := by
    rw [show (((triAngle u v + triAngle v w : ℝ) : ℂ) * Complex.I) =
      (triAngle u v : ℂ) * Complex.I + (triAngle v w : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, cexp_triAngle hu hv, cexp_triAngle hv hw, cexp_triAngle hu hw]
    have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    field_simp [hu, hv, hw, hnu, hnv, hnw]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_r : triAngle u v + triAngle v w = triAngle u w + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
    linarith
  have h1 := triAngle_mem_Ioc u v
  have h2 := triAngle_mem_Ioc v w
  have h3 := triAngle_mem_Ioc u w
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt' | hgt'
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
      nlinarith [h1.1, h2.1, h3.2, Real.pi_pos]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt'
      nlinarith [hle, h3.1, Real.pi_pos]
  rw [hk_r, hk0]; simp

/-- Cyclic polar-angle membership on an open segment with `0 < orient2D u v z₀`. -/
theorem triAngle_lt_of_mem_openSegment {z₀ u v q : ℂ}
    (hori : 0 < orient2D u v z₀) (hq : q ∈ openSegment ℝ u v) :
    triAngle (u - z₀) (q - z₀) < triAngle (u - z₀) (v - z₀) ∧
    0 < triAngle (u - z₀) (q - z₀) ∧
    triAngle (u - z₀) (v - z₀) < Real.pi := by
  have hori_z0 : 0 < orient2D 0 (u - z₀) (v - z₀) := by
    have : orient2D 0 (u - z₀) (v - z₀) = orient2D u v z₀ := by
      rw [orient2D_cyclic u v z₀, orient2D_cyclic v z₀ u]
      simp only [orient2D_def, sub_zero, Complex.sub_re, Complex.sub_im]
    linarith
  rw [openSegment_eq_image] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hq; dsimp only at ht_eq
  have hq_sub : q - z₀ = (1 - t) • (u - z₀) + t • (v - z₀) := by rw [← ht_eq]; module
  have h1 : 0 < orient2D 0 (u - z₀) (q - z₀) := by
    rw [hq_sub, orient2D_affine_third 0 (u - z₀) (u - z₀) (v - z₀) (1 - t) t (by ring),
      orient2D_self_right, mul_zero, zero_add]
    exact mul_pos ht0 hori_z0
  have h2 : 0 < orient2D 0 (q - z₀) (v - z₀) := by
    have : orient2D 0 (q - z₀) (v - z₀) = (1 - t) * orient2D 0 (u - z₀) (v - z₀) := by
      rw [hq_sub]; simp only [orient2D_def, sub_zero, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [this]; exact mul_pos (sub_pos.mpr ht1) hori_z0
  have ha := triAngle_mem_Ioo_of_orient_pos h1
  have hb := triAngle_mem_Ioo_of_orient_pos h2
  have huv_ang := triAngle_mem_Ioo_of_orient_pos hori_z0
  have hu0 : u - z₀ ≠ 0 := fun h ↦ by rw [h] at hori_z0; simp at hori_z0
  have hv0 : v - z₀ ≠ 0 := fun h ↦ by rw [h] at hori_z0; simp at hori_z0
  have hq0 : q - z₀ ≠ 0 := fun h ↦ by rw [h] at h1; simp at h1
  have hadd := triAngle_add_of_le hu0 hq0 hv0 (by linarith [ha.2, hb.2])
  exact ⟨by linarith [hb.1], ha.1, huv_ang.2⟩

/-- Cyclic polar-angle order property for `triAngle` on three points in `[0, 2π)`. -/
theorem triAngle_lt_iff_cyclic {u v w : ℂ} (hθu : polarAngle u ≠ polarAngle v)
    (hθw : polarAngle w ≠ polarAngle u) :
    triAngle u w < triAngle u v ↔
      (polarAngle u < polarAngle v ∧ polarAngle u < polarAngle w ∧ polarAngle w < polarAngle v) ∨
      (polarAngle v < polarAngle u ∧
        (polarAngle u < polarAngle w ∨ polarAngle w < polarAngle v)) := by
  have hu := polarAngle_mem_Ico u; have hv := polarAngle_mem_Ico v; have hw := polarAngle_mem_Ico w
  rcases lt_or_gt_of_ne hθu with huv | hvu
  · rw [triAngle_eq_sub_of_lt huv]
    by_cases huw : polarAngle u < polarAngle w
    · rw [triAngle_eq_sub_of_lt huw]
      constructor
      · intro h; exact Or.inl ⟨huv, huw, by linarith⟩
      · rintro (⟨_, _, h⟩ | ⟨h', _⟩) <;> linarith
    · push Not at huw
      rw [triAngle_eq_add_two_pi_sub_of_le huw]
      constructor
      · intro h; exfalso; linarith [hw.1, hv.2]
      · rintro (⟨_, h, _⟩ | ⟨h', _⟩) <;> linarith
  · rw [triAngle_eq_add_two_pi_sub_of_le hvu.le]
    by_cases huw : polarAngle u < polarAngle w
    · rw [triAngle_eq_sub_of_lt huw]
      constructor
      · intro _; exact Or.inr ⟨hvu, Or.inl huw⟩
      · intro _; linarith [hw.2, hv.1]
    · push Not at huw
      rw [triAngle_eq_add_two_pi_sub_of_le huw]
      have hwu : polarAngle w < polarAngle u := lt_of_le_of_ne huw hθw
      constructor
      · intro h; exact Or.inr ⟨hvu, Or.inr (by linarith)⟩
      · rintro (⟨h', _, _⟩ | ⟨_, h' | h'⟩) <;> linarith

end FaceAndAngleHelpers

/-! ### 3. Cyclic CCW Boundary Ordering of an Admissible PSLG -/

section CyclicBoundary

/-- Any admissible PSLG `G` on `V ⊆ D.outer.region` containing `root ∈ ∂D` whose boundary edges
cover `∂D \ V` admits a cyclic CCW boundary ordering `bdVert : Fin bdLen → ↥V` (`3 ≤ bdLen`,
`bdVert 0 = root`) characterizing all boundary vertices and boundary edges of `G`. -/
theorem exists_cyclic_boundary_of_pslg (D : TriangulatedConvexPolygon)
    {z₀ : ℂ} (hz₀_int : z₀ ∈ D.outer.interior)
    {V : Finset ℂ} {root : ℂ} (hroot_V : root ∈ V) (hroot_bd : root ∈ D.outer.boundary)
    {G : SimpleGraph ↥V} (hG_adm : IsAdmissiblePSLG G)
    (hbd_notV_in_edge : ∀ x ∈ D.outer.boundary, x ∉ (V : Set ℂ) →
      ∃ u v : ↥V, G.Adj u v ∧ segment ℝ u.1 v.1 ⊆ D.outer.boundary ∧
        x ∈ openSegment ℝ u.1 v.1) :
    ∃ (bdLen : ℕ) (hge : 3 ≤ bdLen) (bdVert : Fin bdLen → ↥V),
      bdVert ⟨0, by omega⟩ = ⟨root, hroot_V⟩ ∧
      Function.Injective bdVert ∧
      (∀ v : ↥V, v.1 ∈ D.outer.boundary ↔ ∃ j : Fin bdLen, bdVert j = v) ∧
      (∀ j : Fin bdLen, 0 < orient2D (bdVert j).1 (bdVert (finNext j)).1 z₀) ∧
      (∀ j : Fin bdLen, G.Adj (bdVert j) (bdVert (finNext j))) ∧
      (∀ u v : ↥V, G.Adj u v →
        (segment ℝ u.1 v.1 ⊆ D.outer.boundary ↔
          ∃ j : Fin bdLen, s(u, v) = s(bdVert j, bdVert (finNext j)))) := by
  classical
  let BV : Finset ℂ := V.filter (· ∈ D.outer.boundary)
  have hBV_inj : Set.InjOn (fun z : ℂ ↦ polarAngle (z - z₀)) (BV : Set ℂ) :=
    D.polarAngle_injOn_boundary hz₀_int |>.mono fun z hz ↦ (Finset.mem_filter.mp hz).2
  obtain ⟨eSort, heSort_mono⟩ := exists_sorted_by_key BV (fun z ↦ polarAngle (z - z₀)) hBV_inj
  -- Prove `3 ≤ BV.card`!
  have hBV_ge3 : 3 ≤ BV.card := by
    by_contra hlt; push Not at hlt
    by_cases hex_e : ∃ u v : ↥V, G.Adj u v ∧ segment ℝ u.1 v.1 ⊆ D.outer.boundary ∧
        0 < orient2D u.1 v.1 z₀
    · obtain ⟨u, v, huv, hbd_uv, hori_uv⟩ := hex_e
      have hu_BV : u.1 ∈ BV := Finset.mem_filter.mpr ⟨u.2, hbd_uv (left_mem_segment ℝ _ _)⟩
      have hv_BV : v.1 ∈ BV := Finset.mem_filter.mpr ⟨v.2, hbd_uv (right_mem_segment ℝ _ _)⟩
      have huv_ne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj huv (Subtype.ext h)
      have hBV_eq : BV = {u.1, v.1} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair huv_ne]; omega)).symm
      have huz : u.1 - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
        Set.disjoint_left.mp D.disjoint_interior_boundary (h ▸ hz₀_int)
          (hbd_uv (left_mem_segment ℝ _ _))
      have hθ_mem := polarAngle_mem_Ico (-(u.1 - z₀))
      obtain ⟨q, hq_bd, hq_θ⟩ := D.exists_boundary_on_ray hz₀_int hθ_mem.1 hθ_mem.2
      have hpi : triAngle (u.1 - z₀) (q - z₀) = Real.pi := by
        rw [triAngle_congr_polarAngle rfl hq_θ, triAngle_neg_eq_pi huz]
      have hori_z0 : 0 < orient2D 0 (u.1 - z₀) (v.1 - z₀) := by
        have : orient2D 0 (u.1 - z₀) (v.1 - z₀) = orient2D u.1 v.1 z₀ := by
          rw [orient2D_cyclic u.1 v.1 z₀, orient2D_cyclic v.1 z₀ u.1]
          simp only [orient2D_def, sub_zero, Complex.sub_re, Complex.sub_im]
        linarith
      have hq_notV : q ∉ (V : Set ℂ) := by
        intro hqV
        have hq_BV : q ∈ BV := Finset.mem_filter.mpr ⟨hqV, hq_bd⟩
        rw [hBV_eq] at hq_BV
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_BV
        rcases hq_BV with rfl | rfl
        · rw [triAngle_self] at hpi; linarith [Real.pi_pos]
        · linarith [(triAngle_mem_Ioo_of_orient_pos hori_z0).2]
      obtain ⟨u', v', huv', hbd', hq_open⟩ := hbd_notV_in_edge q hq_bd hq_notV
      have hne_z0 := (D.boundary_edge_one_side (fun h ↦ G.ne_of_adj huv' (Subtype.ext h)) hbd').2
        z₀ hz₀_int
      have hpos_pair : ∃ a b : ↥V, G.Adj a b ∧ segment ℝ a.1 b.1 ⊆ D.outer.boundary ∧
          0 < orient2D a.1 b.1 z₀ ∧ q ∈ openSegment ℝ a.1 b.1 := by
        rcases lt_or_gt_of_ne hne_z0 with hneg | hpos
        · exact ⟨v', u', huv'.symm, by rwa [segment_symm], by rw [orient2D_swap_first]; linarith,
            by rwa [openSegment_symm]⟩
        · exact ⟨u', v', huv', hbd', hpos, hq_open⟩
      obtain ⟨a, b, hab, hbd_ab, hori_ab, hq_ab⟩ := hpos_pair
      have ha_BV : a.1 ∈ BV := Finset.mem_filter.mpr ⟨a.2, hbd_ab (left_mem_segment ℝ _ _)⟩
      have hb_BV : b.1 ∈ BV := Finset.mem_filter.mpr ⟨b.2, hbd_ab (right_mem_segment ℝ _ _)⟩
      have hab_ne : a.1 ≠ b.1 := fun h ↦ G.ne_of_adj hab (Subtype.ext h)
      rw [hBV_eq] at ha_BV hb_BV
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_BV hb_BV
      have hsame : a.1 = u.1 ∧ b.1 = v.1 := by
        rcases ha_BV with h1 | h1 <;> rcases hb_BV with h2 | h2
        · exact absurd (h1.trans h2.symm) hab_ne
        · exact ⟨h1, h2⟩
        · rw [h1, h2, orient2D_swap_first] at hori_ab; linarith
        · exact absurd (h1.trans h2.symm) hab_ne
      rw [hsame.1, hsame.2] at hq_ab
      have htri := triAngle_lt_of_mem_openSegment hori_uv hq_ab
      linarith [htri.1, htri.2.2, hpi]
    · have hinf : (Set.Ioo (0 : ℝ) (2 * Real.pi)).Infinite := Set.Ioo_infinite (by positivity)
      obtain ⟨θ', hθ'_in, hθ'_not⟩ :=
        (hinf.sdiff (Set.toFinite (BV.image (fun z ↦ polarAngle (z - z₀)) : Set ℝ))).nonempty
      obtain ⟨q', hq'_bd, hq'_θ⟩ := D.exists_boundary_on_ray hz₀_int hθ'_in.1.le hθ'_in.2
      have hq'_notV : q' ∉ (V : Set ℂ) := fun hV ↦ hθ'_not
        (Finset.mem_image.mpr ⟨q', Finset.mem_filter.mpr ⟨hV, hq'_bd⟩, hq'_θ⟩)
      obtain ⟨u, v, huv, hbd_uv, _⟩ := hbd_notV_in_edge q' hq'_bd hq'_notV
      have hne_z0 := (D.boundary_edge_one_side (fun h ↦ G.ne_of_adj huv (Subtype.ext h)) hbd_uv).2
        z₀ hz₀_int
      rcases lt_or_gt_of_ne hne_z0 with hneg | hpos
      · exact hex_e ⟨v, u, huv.symm, by rwa [segment_symm], by rw [orient2D_swap_first]; linarith⟩
      · exact hex_e ⟨u, v, huv, hbd_uv, hpos⟩
  -- Cyclically shift `eSort` so index `0` is `root`!
  have hroot_BV : root ∈ BV := Finset.mem_filter.mpr ⟨hroot_V, hroot_bd⟩
  let j0 : Fin BV.card := eSort.symm ⟨root, hroot_BV⟩
  let bdLen := BV.card
  let rotIdx : Fin bdLen → Fin bdLen := fun j ↦
    ⟨(j0.1 + j.1) % bdLen, Nat.mod_lt _ (by omega)⟩
  let bdVert : Fin bdLen → ↥V := fun j ↦
    ⟨(eSort (rotIdx j)).1, (Finset.mem_filter.mp (eSort (rotIdx j)).2).1⟩
  have hrotIdx_inj : Function.Injective rotIdx := by
    intro a b hab
    have hval : (j0.1 + a.1) % bdLen = (j0.1 + b.1) % bdLen := congrArg Fin.val hab
    have ha := a.2; have hb := b.2; have hj0 := j0.2
    apply Fin.ext
    have hmod : ∀ n : ℕ, n < 2 * bdLen → n % bdLen = if n < bdLen then n else n - bdLen := by
      intro n hn; split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have hsub : n = (n - bdLen) + bdLen := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod _ (by omega), hmod _ (by omega)] at hval
    split_ifs at hval <;> omega
  have hbdVert_inj : Function.Injective bdVert := fun a b h ↦ by
    have hval : (eSort (rotIdx a)).1 = (eSort (rotIdx b)).1 := congrArg (fun x : ↥V ↦ x.1) h
    exact hrotIdx_inj (eSort.injective (Subtype.ext hval))
  have hbdVert_zero : bdVert ⟨0, by omega⟩ = ⟨root, hroot_V⟩ := by
    apply Subtype.ext
    have hidx : rotIdx ⟨0, by omega⟩ = j0 := by
      apply Fin.ext; simp only [rotIdx, add_zero]; exact Nat.mod_eq_of_lt j0.2
    change (eSort (rotIdx ⟨0, by omega⟩)).1 = root
    rw [hidx]; exact congrArg Subtype.val (eSort.apply_symm_apply ⟨root, hroot_BV⟩)
  have hbdVert_mem_iff : ∀ v : ↥V, v.1 ∈ D.outer.boundary ↔ ∃ j : Fin bdLen, bdVert j = v := by
    intro v; constructor
    · intro hv
      have hv_BV : v.1 ∈ BV := Finset.mem_filter.mpr ⟨v.2, hv⟩
      set k := eSort.symm ⟨v.1, hv_BV⟩
      refine ⟨⟨(k.1 + bdLen - j0.1) % bdLen, Nat.mod_lt _ (by omega)⟩, Subtype.ext ?_⟩
      change (eSort (rotIdx _)).1 = v.1
      have hidx : rotIdx ⟨(k.1 + bdLen - j0.1) % bdLen, Nat.mod_lt _ (by omega)⟩ = k := by
        ext; simp only [rotIdx]; have hk := k.2; have hj0 := j0.2
        by_cases hle : j0.1 ≤ k.1
        · have h1 : (k.1 + bdLen - j0.1) % bdLen = k.1 - j0.1 := by
            have : k.1 + bdLen - j0.1 = (k.1 - j0.1) + bdLen := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show j0.1 + (k.1 - j0.1) = k.1 by omega, Nat.mod_eq_of_lt hk]
        · have h1 : (k.1 + bdLen - j0.1) % bdLen = k.1 + bdLen - j0.1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1, show j0.1 + (k.1 + bdLen - j0.1) = k.1 + bdLen by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      rw [hidx]; exact congrArg Subtype.val (eSort.apply_symm_apply ⟨v.1, hv_BV⟩)
    · rintro ⟨j, rfl⟩; exact (Finset.mem_filter.mp (eSort (rotIdx j)).2).2
  have hrot_next : ∀ j : Fin bdLen, rotIdx (finNext j) = finNext (rotIdx j) := by
    intro j; ext; simp only [rotIdx, finNext]
    calc (j0.1 + (j.1 + 1) % bdLen) % bdLen
        = (j0.1 % bdLen + (j.1 + 1) % bdLen % bdLen) % bdLen := Nat.add_mod _ _ _
      _ = (j0.1 + (j.1 + 1)) % bdLen := by rw [Nat.mod_mod, ← Nat.add_mod]
      _ = ((j0.1 + j.1) + 1) % bdLen := by rw [add_assoc]
      _ = ((j0.1 + j.1) % bdLen + 1 % bdLen) % bdLen := Nat.add_mod _ _ _
      _ = ((j0.1 + j.1) % bdLen % bdLen + 1 % bdLen) % bdLen := by rw [Nat.mod_mod]
      _ = ((j0.1 + j.1) % bdLen + 1) % bdLen := (Nat.add_mod _ _ _).symm
  have hlt_iff : ∀ a b : Fin bdLen,
      polarAngle ((eSort a).1 - z₀) < polarAngle ((eSort b).1 - z₀) ↔ a < b := by
    intro a b; constructor
    · intro h; rcases lt_trichotomy a b with h1 | rfl | h3
      · exact h1
      · exact absurd h (lt_irrefl _)
      · exact absurd (heSort_mono b a h3) (not_lt.mpr h.le)
    · exact heSort_mono a b
  -- Every positively-oriented boundary edge connects `bdVert j` to `bdVert (finNext j)`.
  have hconsec_of_bdEdge : ∀ u v : ↥V, G.Adj u v → segment ℝ u.1 v.1 ⊆ D.outer.boundary →
      0 < orient2D u.1 v.1 z₀ → ∃ j : Fin bdLen, u = bdVert j ∧ v = bdVert (finNext j) := by
    intro u v huv hbd hori
    obtain ⟨ju, rfl⟩ := (hbdVert_mem_iff u).mp (hbd (left_mem_segment ℝ _ _))
    obtain ⟨jv, rfl⟩ := (hbdVert_mem_iff v).mp (hbd (right_mem_segment ℝ _ _))
    refine ⟨ju, rfl, ?_⟩
    by_contra hne
    set w := bdVert (finNext ju)
    have hθ_uv : polarAngle ((bdVert ju).1 - z₀) ≠ polarAngle ((bdVert jv).1 - z₀) := fun h ↦
      G.ne_of_adj huv (Subtype.ext (D.polarAngle_injOn_boundary hz₀_int
        ((hbdVert_mem_iff _).mpr ⟨ju, rfl⟩) ((hbdVert_mem_iff _).mpr ⟨jv, rfl⟩) h))
    have hθ_wu : polarAngle (w.1 - z₀) ≠ polarAngle ((bdVert ju).1 - z₀) := fun h ↦
      finNext_ne_self (by omega) ju (hbdVert_inj (Subtype.ext (D.polarAngle_injOn_boundary hz₀_int
        ((hbdVert_mem_iff _).mpr ⟨finNext ju, rfl⟩) ((hbdVert_mem_iff _).mpr ⟨ju, rfl⟩) h)))
    have hw_between : triAngle ((bdVert ju).1 - z₀) (w.1 - z₀) <
        triAngle ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) := by
      rw [triAngle_lt_iff_cyclic hθ_uv hθ_wu]
      have hiw : rotIdx (finNext ju) = finNext (rotIdx ju) := hrot_next ju
      have hiw_ne_iv : rotIdx (finNext ju) ≠ rotIdx jv := fun h ↦ hne (by
        have := hrotIdx_inj h; exact congrArg bdVert this.symm)
      have hiu_ne_iv : rotIdx ju ≠ rotIdx jv := fun h ↦ G.ne_of_adj huv (by rw [hrotIdx_inj h])
      change (polarAngle ((eSort (rotIdx ju)).1 - z₀) < polarAngle ((eSort (rotIdx jv)).1 - z₀) ∧
          polarAngle ((eSort (rotIdx ju)).1 - z₀) <
            polarAngle ((eSort (rotIdx (finNext ju))).1 - z₀) ∧
          polarAngle ((eSort (rotIdx (finNext ju))).1 - z₀) <
            polarAngle ((eSort (rotIdx jv)).1 - z₀)) ∨
        (polarAngle ((eSort (rotIdx jv)).1 - z₀) < polarAngle ((eSort (rotIdx ju)).1 - z₀) ∧
          (polarAngle ((eSort (rotIdx ju)).1 - z₀) <
              polarAngle ((eSort (rotIdx (finNext ju))).1 - z₀) ∨
            polarAngle ((eSort (rotIdx (finNext ju))).1 - z₀) <
              polarAngle ((eSort (rotIdx jv)).1 - z₀)))
      simp only [hlt_iff, Fin.lt_def]
      have hiu_lt : (rotIdx ju).1 < bdLen := (rotIdx ju).2
      have hiv_lt : (rotIdx jv).1 < bdLen := (rotIdx jv).2
      have hne_uv : (rotIdx ju).1 ≠ (rotIdx jv).1 := fun h ↦ hiu_ne_iv (Fin.ext h)
      have hne_wv : (rotIdx (finNext ju)).1 ≠ (rotIdx jv).1 := fun h ↦ hiw_ne_iv (Fin.ext h)
      by_cases hlast : (rotIdx ju).1 + 1 = bdLen
      · have hiw0 : (rotIdx (finNext ju)).1 = 0 := by rw [hiw]; simp [finNext, hlast]
        right; omega
      · have hiw1 : (rotIdx (finNext ju)).1 = (rotIdx ju).1 + 1 := by
          rw [hiw]; simp only [finNext]; exact Nat.mod_eq_of_lt (by omega)
        rcases lt_or_gt_of_ne hne_uv with hlt | hgt
        · left; omega
        · right; omega
    have hori_z0 : 0 < orient2D 0 ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) := by
      have : orient2D 0 ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) =
          orient2D (bdVert ju).1 (bdVert jv).1 z₀ := by
        rw [orient2D_cyclic (bdVert ju).1 (bdVert jv).1 z₀,
          orient2D_cyclic (bdVert jv).1 z₀ (bdVert ju).1]
        simp only [orient2D_def, sub_zero, Complex.sub_re, Complex.sub_im]
      linarith
    have hlt_pi := (triAngle_mem_Ioo_of_orient_pos hori_z0).2
    have hw_pos : 0 < triAngle ((bdVert ju).1 - z₀) (w.1 - z₀) :=
      (triAngle_mem_Ioc _ _).1
    have hu0 : (bdVert ju).1 - z₀ ≠ 0 := fun h ↦ by rw [h] at hori_z0; simp at hori_z0
    have hv0 : (bdVert jv).1 - z₀ ≠ 0 := fun h ↦ by rw [h] at hori_z0; simp at hori_z0
    have hw0 : w.1 - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
      Set.disjoint_left.mp D.disjoint_interior_boundary (h ▸ hz₀_int)
        ((hbdVert_mem_iff w).mpr ⟨finNext ju, rfl⟩)
    have hori_uw : 0 < orient2D 0 ((bdVert ju).1 - z₀) (w.1 - z₀) := by
      have hsin := Real.sin_pos_of_pos_of_lt_pi hw_pos (hw_between.trans hlt_pi)
      rw [sin_triAngle_eq hu0 hw0,
        div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hw0))] at hsin
      exact hsin
    have hori_wv : 0 < orient2D 0 (w.1 - z₀) ((bdVert jv).1 - z₀) := by
      have htr_wv : triAngle (w.1 - z₀) ((bdVert jv).1 - z₀) =
          triAngle ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) -
            triAngle ((bdVert ju).1 - z₀) (w.1 - z₀) := by
        have hexp : Complex.exp ((triAngle (w.1 - z₀) ((bdVert jv).1 - z₀) : ℂ) * Complex.I) =
            Complex.exp (((triAngle ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) -
              triAngle ((bdVert ju).1 - z₀) (w.1 - z₀) : ℝ) : ℂ) * Complex.I) := by
          rw [show (((triAngle ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) -
              triAngle ((bdVert ju).1 - z₀) (w.1 - z₀) : ℝ) : ℂ) * Complex.I) =
            (triAngle ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) : ℂ) * Complex.I -
              (triAngle ((bdVert ju).1 - z₀) (w.1 - z₀) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_sub, cexp_triAngle hw0 hv0, cexp_triAngle hu0 hv0, cexp_triAngle hu0 hw0]
          have hnu : (‖(bdVert ju).1 - z₀‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu0)
          have hnv : (‖(bdVert jv).1 - z₀‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
          have hnw : (‖w.1 - z₀‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
          field_simp [hu0, hv0, hw0, hnu, hnv, hnw]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have hk_r : triAngle (w.1 - z₀) ((bdVert jv).1 - z₀) =
            triAngle ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) -
              triAngle ((bdVert ju).1 - z₀) (w.1 - z₀) + k * (2 * Real.pi) := by
          have him := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
            Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul,
            sub_zero] at him
          linarith
        have htr := triAngle_mem_Ioc (w.1 - z₀) ((bdVert jv).1 - z₀)
        have hk0 : k = 0 := by
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith [htr.1, hlt_pi, hw_pos, hw_between, Real.pi_pos]
          · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith [htr.2, hlt_pi, hw_pos, hw_between, Real.pi_pos]
        rw [hk_r, hk0]; simp
      have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [sin_triAngle_eq hw0 hv0,
        div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hv0))] at hsin
      exact hsin
    set α := orient2D 0 (w.1 - z₀) ((bdVert jv).1 - z₀)
    set β := orient2D 0 ((bdVert ju).1 - z₀) (w.1 - z₀)
    set t := β / (α + β)
    have ht0 : 0 < t := div_pos hori_uw (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    set q := (1 - t) • (bdVert ju).1 + t • (bdVert jv).1
    have hq_open : q ∈ openSegment ℝ (bdVert ju).1 (bdVert jv).1 := by
      rw [openSegment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hq_bd : q ∈ D.outer.boundary := hbd (openSegment_subset_segment ℝ _ _ hq_open)
    have hq_ray : q - z₀ = (orient2D 0 ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) / (α + β)) •
        (w.1 - z₀) := by
      have hdet : α • ((bdVert ju).1 - z₀) + β • ((bdVert jv).1 - z₀) =
          orient2D 0 ((bdVert ju).1 - z₀) ((bdVert jv).1 - z₀) • (w.1 - z₀) := by
        apply Complex.ext
        · simp only [α, β, orient2D_def, sub_zero, Complex.add_re, Complex.real_smul,
          Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
        · simp only [α, β, orient2D_def, sub_zero, Complex.add_im, Complex.real_smul,
          Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
      have h1mt : 1 - t = α / (α + β) := by
        dsimp [t]; field_simp [(show α + β ≠ 0 by linarith)]; ring
      have hq_sub : q - z₀ = (1 - t) • ((bdVert ju).1 - z₀) + t • ((bdVert jv).1 - z₀) := by
        simp only [q]; module
      rw [hq_sub, h1mt]
      have hsc := congrArg (((α + β)⁻¹ : ℝ) • ·) hdet
      simp only [smul_add, smul_smul] at hsc
      simpa only [t, div_eq_inv_mul] using hsc
    have hθ_qw : polarAngle (q - z₀) = polarAngle (w.1 - z₀) := by
      rw [hq_ray]; exact polarAngle_pos_smul (div_pos hori_z0 (by linarith)) hw0
    have hqw : q = w.1 := D.polarAngle_injOn_boundary hz₀_int hq_bd
      ((hbdVert_mem_iff w).mpr ⟨finNext ju, rfl⟩) hθ_qw
    exact hG_adm.no_vert_in_openEdge (bdVert ju) (bdVert jv) w huv (hqw ▸ hq_open)
  -- Conversely, every consecutive pair `(bdVert j, bdVert (finNext j))` is a positively-oriented
  -- boundary edge of `G`!
  have hbdEdge_props : ∀ j : Fin bdLen,
      G.Adj (bdVert j) (bdVert (finNext j)) ∧
      segment ℝ (bdVert j).1 (bdVert (finNext j)).1 ⊆ D.outer.boundary ∧
      0 < orient2D (bdVert j).1 (bdVert (finNext j)).1 z₀ := by
    intro j
    set θ1 := polarAngle ((bdVert j).1 - z₀)
    set θ2 := polarAngle ((bdVert (finNext j)).1 - z₀)
    have hθ1 := polarAngle_mem_Ico ((bdVert j).1 - z₀)
    have hθ2 := polarAngle_mem_Ico ((bdVert (finNext j)).1 - z₀)
    have hθ_ne : θ1 ≠ θ2 := fun h ↦
      finNext_ne_self (by omega) j (hbdVert_inj (Subtype.ext (D.polarAngle_injOn_boundary hz₀_int
        ((hbdVert_mem_iff _).mpr ⟨j, rfl⟩) ((hbdVert_mem_iff _).mpr ⟨finNext j, rfl⟩) h).symm))
    have hex_θ : ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        (∀ v : ↥V, v.1 ∈ D.outer.boundary → polarAngle (v.1 - z₀) ≠ θ) ∧
        ((θ1 < θ2 ∧ θ1 < θ ∧ θ < θ2) ∨ (θ2 < θ1 ∧ (θ1 < θ ∨ θ < θ2))) := by
      rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
      · refine ⟨(θ1 + θ2) / 2, ⟨by linarith [hθ1.1, hθ2.1], by linarith [hθ1.2, hθ2.2]⟩, ?_,
          Or.inl ⟨hlt, by linarith, by linarith⟩⟩
        intro v hv heq
        obtain ⟨jv, rfl⟩ := (hbdVert_mem_iff v).mp hv
        have h1 : rotIdx j < rotIdx jv := (hlt_iff _ _).mp (by change θ1 < _; rw [heq]; linarith)
        have h2 : rotIdx jv < rotIdx (finNext j) :=
          (hlt_iff _ _).mp (by change _ < θ2; rw [heq]; linarith)
        rw [hrot_next] at h2
        have h3 : (rotIdx j).1 + 1 < bdLen := by
          by_contra hge; push Not at hge
          have hlast : (rotIdx j).1 + 1 = bdLen := by omega
          have : (finNext (rotIdx j)).1 = 0 := by simp [finNext, hlast]
          have : (rotIdx jv).1 < 0 := this ▸ (Fin.mk_lt_mk.mp h2); omega
        have h4 : (finNext (rotIdx j)).1 = (rotIdx j).1 + 1 := by
          simp only [finNext]; exact Nat.mod_eq_of_lt h3
        have h1' : (rotIdx j).1 < (rotIdx jv).1 := h1
        have h2' : (rotIdx jv).1 < (rotIdx j).1 + 1 := h4 ▸ h2; omega
      · refine ⟨(θ1 + 2 * Real.pi) / 2, ⟨by linarith [hθ1.1, Real.pi_pos],
          by linarith [hθ1.2]⟩, ?_, Or.inr ⟨hgt, Or.inl (by linarith [hθ1.2])⟩⟩
        intro v hv heq
        obtain ⟨jv, rfl⟩ := (hbdVert_mem_iff v).mp hv
        have h1 : rotIdx j < rotIdx jv :=
          (hlt_iff _ _).mp (by change θ1 < _; rw [heq]; linarith [hθ1.2])
        have h2 : rotIdx (finNext j) < rotIdx j := (hlt_iff _ _).mp hgt
        rw [hrot_next] at h2
        have hlast : (rotIdx j).1 + 1 = bdLen := by
          by_contra hne'
          have hlt_r := (rotIdx j).2
          have : (finNext (rotIdx j)).1 = (rotIdx j).1 + 1 := by
            simp only [finNext]; exact Nat.mod_eq_of_lt (by omega)
          have h2' : (finNext (rotIdx j)).1 < (rotIdx j).1 := h2; omega
        have h1' : (rotIdx j).1 < (rotIdx jv).1 := h1
        have hlt_jv := (rotIdx jv).2; omega
    obtain ⟨θ, ⟨hθ0, hθ1'⟩, hθ_notBV, hθ_arc⟩ := hex_θ
    obtain ⟨q, hq_bd, hq_θ⟩ := D.exists_boundary_on_ray hz₀_int hθ0 hθ1'
    have hq_notV : q ∉ (V : Set ℂ) := fun hqV ↦ hθ_notBV ⟨q, hqV⟩ hq_bd hq_θ
    obtain ⟨u, v, huv, hbd_uv, hq_open⟩ := hbd_notV_in_edge q hq_bd hq_notV
    have hex_pos : ∃ u' v' : ↥V, G.Adj u' v' ∧ segment ℝ u'.1 v'.1 ⊆ D.outer.boundary ∧
        0 < orient2D u'.1 v'.1 z₀ ∧ q ∈ openSegment ℝ u'.1 v'.1 := by
      have hne_z0 := (D.boundary_edge_one_side (fun h ↦ G.ne_of_adj huv (Subtype.ext h)) hbd_uv).2
        z₀ hz₀_int
      rcases lt_or_gt_of_ne hne_z0 with hneg | hpos
      · exact ⟨v, u, huv.symm, by rwa [segment_symm], by rw [orient2D_swap_first]; linarith,
          by rwa [openSegment_symm]⟩
      · exact ⟨u, v, huv, hbd_uv, hpos, hq_open⟩
    obtain ⟨u', v', huv', hbd', hori', hq_open'⟩ := hex_pos
    obtain ⟨j', rfl, rfl⟩ := hconsec_of_bdEdge u' v' huv' hbd' hori'
    have hjj' : j' = j := by
      have htri_q := (triAngle_lt_of_mem_openSegment hori' hq_open').1
      have hθ_ne' : polarAngle ((bdVert j').1 - z₀) ≠ polarAngle ((bdVert (finNext j')).1 - z₀) :=
        fun h ↦ finNext_ne_self (by omega) j' (hbdVert_inj (Subtype.ext
          (D.polarAngle_injOn_boundary hz₀_int ((hbdVert_mem_iff _).mpr ⟨j', rfl⟩)
            ((hbdVert_mem_iff _).mpr ⟨finNext j', rfl⟩) h).symm))
      have hθ_qu' : polarAngle (q - z₀) ≠ polarAngle ((bdVert j').1 - z₀) := by
        rw [hq_θ]; exact (hθ_notBV (bdVert j') ((hbdVert_mem_iff _).mpr ⟨j', rfl⟩)).symm
      rw [triAngle_lt_iff_cyclic hθ_ne' hθ_qu', hq_θ] at htri_q
      by_contra hne_j
      have hne_r : rotIdx j' ≠ rotIdx j := fun h ↦ hne_j (hrotIdx_inj h)
      have hidx_eq : ∀ k : Fin bdLen,
          ((polarAngle ((bdVert k).1 - z₀) < polarAngle ((bdVert (finNext k)).1 - z₀) ∧
            polarAngle ((bdVert k).1 - z₀) < θ ∧ θ < polarAngle ((bdVert (finNext k)).1 - z₀)) ∨
          (polarAngle ((bdVert (finNext k)).1 - z₀) < polarAngle ((bdVert k).1 - z₀) ∧
            (polarAngle ((bdVert k).1 - z₀) < θ ∨ θ < polarAngle ((bdVert (finNext k)).1 - z₀)))) →
          (∀ m : Fin bdLen, polarAngle ((eSort m).1 - z₀) < θ ↔
            (polarAngle ((eSort (rotIdx k)).1 - z₀) < θ ∧ m ≤ rotIdx k)) := by
        intro k hk m
        have hlt_rk := (rotIdx k).2
        rcases hk with ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩
        · have hlt_k : rotIdx k < rotIdx (finNext k) := (hlt_iff _ _).mp h1
          rw [hrot_next] at hlt_k
          have hsucc : (finNext (rotIdx k)).1 = (rotIdx k).1 + 1 := by
            by_cases hl : (rotIdx k).1 + 1 = bdLen
            · exfalso; have : (finNext (rotIdx k)).1 = 0 := by simp [finNext, hl]
              have : (rotIdx k).1 < 0 := this ▸ hlt_k; omega
            · simp only [finNext]; exact Nat.mod_eq_of_lt (by omega)
          simp only [show polarAngle ((eSort (rotIdx k)).1 - z₀) < θ from h2, true_and]
          constructor
          · intro hm_lt; by_contra hgt; push Not at hgt
            have hfn_le : finNext (rotIdx k) ≤ m := Fin.le_def.mpr (by
              rw [hsucc]; have : (rotIdx k).1 < m.1 := hgt; omega)
            have hle_ang : polarAngle ((eSort (finNext (rotIdx k))).1 - z₀) ≤
                polarAngle ((eSort m).1 - z₀) := by
              rcases eq_or_lt_of_le hfn_le with rfl | hlt'
              · exact le_rfl
              · exact (heSort_mono _ _ hlt').le
            have h3' : θ < polarAngle ((eSort (finNext (rotIdx k))).1 - z₀) := by
              simpa [bdVert, hrot_next] using h3
            linarith
          · intro hm_le; rcases eq_or_lt_of_le hm_le with rfl | hlt'
            · exact h2
            · exact (heSort_mono m (rotIdx k) hlt').trans h2
        · have hgt_k : rotIdx (finNext k) < rotIdx k := (hlt_iff _ _).mp h1
          rw [hrot_next] at hgt_k
          have hlast : (rotIdx k).1 + 1 = bdLen := by
            by_contra hne'
            have : (finNext (rotIdx k)).1 = (rotIdx k).1 + 1 := by
              simp only [finNext]; exact Nat.mod_eq_of_lt (by omega)
            have : (finNext (rotIdx k)).1 < (rotIdx k).1 := hgt_k; omega
          have hm_le : m ≤ rotIdx k := Fin.le_def.mpr (by have := m.2; omega)
          simp only [show polarAngle ((eSort (rotIdx k)).1 - z₀) < θ from h2, true_and, hm_le,
            iff_true]
          rcases eq_or_lt_of_le hm_le with rfl | hlt'
          · exact h2
          · exact (heSort_mono m (rotIdx k) hlt').trans h2
        · have hgt_k : rotIdx (finNext k) < rotIdx k := (hlt_iff _ _).mp h1
          rw [hrot_next] at hgt_k
          have hlast : (rotIdx k).1 + 1 = bdLen := by
            by_contra hne'
            have : (finNext (rotIdx k)).1 = (rotIdx k).1 + 1 := by
              simp only [finNext]; exact Nat.mod_eq_of_lt (by omega)
            have : (finNext (rotIdx k)).1 < (rotIdx k).1 := hgt_k; omega
          have h0 : (finNext (rotIdx k)).1 = 0 := by simp [finNext, hlast]
          have hm_ge0 : finNext (rotIdx k) ≤ m := Fin.le_def.mpr (by rw [h0]; exact Nat.zero_le _)
          have hle_ang : polarAngle ((eSort (finNext (rotIdx k))).1 - z₀) ≤
              polarAngle ((eSort m).1 - z₀) := by
            rcases eq_or_lt_of_le hm_ge0 with rfl | hlt'
            · exact le_rfl
            · exact (heSort_mono _ _ hlt').le
          have h2' : θ < polarAngle ((eSort (finNext (rotIdx k))).1 - z₀) := by
            simpa [bdVert, hrot_next] using h2
          have hnot_m : ¬ polarAngle ((eSort m).1 - z₀) < θ := not_lt.mpr (h2'.le.trans hle_ang)
          have hnot_k : ¬ polarAngle ((eSort (rotIdx k)).1 - z₀) < θ := by
            have hk_ge0 : finNext (rotIdx k) ≤ rotIdx k :=
              Fin.le_def.mpr (by rw [h0]; exact Nat.zero_le _)
            have : polarAngle ((eSort (finNext (rotIdx k))).1 - z₀) ≤
                polarAngle ((eSort (rotIdx k)).1 - z₀) := by
              rcases eq_or_lt_of_le hk_ge0 with heq | hlt'
              · rw [heq]
              · exact (heSort_mono _ _ hlt').le
            exact not_lt.mpr (h2'.le.trans this)
          simp [hnot_m, hnot_k]
      have hc1 := hidx_eq j hθ_arc
      have hc2 := hidx_eq j' htri_q
      by_cases h1lt : polarAngle ((eSort (rotIdx j)).1 - z₀) < θ
      · have h2lt : polarAngle ((eSort (rotIdx j')).1 - z₀) < θ :=
          ((hc2 (rotIdx j)).mp ((hc1 (rotIdx j)).mpr ⟨h1lt, le_rfl⟩)).1
        have hle1 : rotIdx j ≤ rotIdx j' :=
          ((hc2 (rotIdx j)).mp ((hc1 (rotIdx j)).mpr ⟨h1lt, le_rfl⟩)).2
        have hle2 : rotIdx j' ≤ rotIdx j :=
          ((hc1 (rotIdx j')).mp ((hc2 (rotIdx j')).mpr ⟨h2lt, le_rfl⟩)).2
        exact hne_r (le_antisymm hle2 hle1)
      · have h2nlt : ¬ polarAngle ((eSort (rotIdx j')).1 - z₀) < θ := fun h2lt ↦
          h1lt ((hc1 (rotIdx j')).mp ((hc2 (rotIdx j')).mpr ⟨h2lt, le_rfl⟩)).1
        have hlast_of : ∀ k : Fin bdLen,
            ((polarAngle ((bdVert k).1 - z₀) < polarAngle ((bdVert (finNext k)).1 - z₀) ∧
              polarAngle ((bdVert k).1 - z₀) < θ ∧ θ < polarAngle ((bdVert (finNext k)).1 - z₀)) ∨
            (polarAngle ((bdVert (finNext k)).1 - z₀) < polarAngle ((bdVert k).1 - z₀) ∧
              (polarAngle ((bdVert k).1 - z₀) < θ ∨
                θ < polarAngle ((bdVert (finNext k)).1 - z₀)))) →
            ¬ polarAngle ((eSort (rotIdx k)).1 - z₀) < θ → (rotIdx k).1 + 1 = bdLen := by
          intro k hk hnot
          have hlt_rk := (rotIdx k).2
          rcases hk with ⟨_, h2, _⟩ | ⟨h1, h2 | _⟩
          · exact absurd h2 hnot
          · exact absurd h2 hnot
          · have hgt_k : rotIdx (finNext k) < rotIdx k := (hlt_iff _ _).mp h1
            rw [hrot_next] at hgt_k
            by_contra hne'
            have : (finNext (rotIdx k)).1 = (rotIdx k).1 + 1 := by
              simp only [finNext]; exact Nat.mod_eq_of_lt (by omega)
            have : (finNext (rotIdx k)).1 < (rotIdx k).1 := hgt_k; omega
        exact hne_r (Fin.ext (by
          have := hlast_of j hθ_arc h1lt; have := hlast_of j' htri_q h2nlt; omega))
    subst hjj'
    exact ⟨huv', hbd', hori'⟩
  refine ⟨bdLen, hBV_ge3, bdVert, hbdVert_zero, hbdVert_inj, hbdVert_mem_iff,
    fun j ↦ (hbdEdge_props j).2.2, fun j ↦ (hbdEdge_props j).1, fun u v huv ↦ ?_⟩
  constructor
  · intro hbd
    have hne_z0 := (D.boundary_edge_one_side (fun h ↦ G.ne_of_adj huv (Subtype.ext h)) hbd).2
      z₀ hz₀_int
    rcases lt_or_gt_of_ne hne_z0 with hneg | hpos
    · obtain ⟨j, rfl, rfl⟩ := hconsec_of_bdEdge v u huv.symm (by rwa [segment_symm])
        (by rw [orient2D_swap_first]; linarith)
      exact ⟨j, Sym2.eq_swap⟩
    · obtain ⟨j, rfl, rfl⟩ := hconsec_of_bdEdge u v huv hbd hpos
      exact ⟨j, rfl⟩
  · rintro ⟨j, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hbdEdge_props j).2.1
    · rw [segment_symm]; exact (hbdEdge_props j).2.1

end CyclicBoundary

end Papers.arxiv_2103_05931
