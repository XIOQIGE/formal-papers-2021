module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.PlanarOuterTriangle

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.PathConnected

/-!
# Extreme Vertices and Flanking Neighbors of Bounded Planar Faces

This module establishes the local corner geometry of a bounded face of a planar straight-line
drawing: generic projection direction (`exists_generic_proj_dir`), attainment of the minimum
projection at a vertex (`face_min_is_vertex`), and the two flanking neighbors defining the local
angular sector of the face (`face_flanking_neighbors`).
-/

public section

noncomputable section

open Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 5. Every Bounded Face of a Maximal Planar Straight-Line Drawing Is a Triangle -/

/-- For any finite injective map `ν : V → ℂ`, there exists a unit direction `u = exp (θ * I)` such
that `v ↦ (u * ν v).re` is injective on `V`. -/
theorem exists_generic_proj_dir {V : Type*} [Finite V] {ν : V → ℂ}
    (hν_inj : Function.Injective ν) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Function.Injective (fun v : V ↦ (u * ν v).re) := by
  have hbad_fin : (⋃ v : V, ⋃ w : V, ⋃ (_ : v ≠ w),
      {θ : ℝ | θ ∈ Set.Ioo 0 π ∧
        (Complex.exp ((θ : ℂ) * Complex.I) * (ν v - ν w)).re = 0}).Finite := by
    refine Set.finite_iUnion fun v ↦ Set.finite_iUnion fun w ↦ Set.finite_iUnion fun hvw ↦ ?_
    set d : ℂ := ν v - ν w
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hν_inj.ne hvw)
    have hsub : {θ : ℝ | θ ∈ Set.Ioo 0 π ∧
      (Complex.exp ((θ : ℂ) * Complex.I) * d).re = 0}.Subsingleton := by
      rintro θ₁ ⟨h1, hre1⟩ θ₂ ⟨h2, hre2⟩
      have heq : ∀ θ : ℝ, (Complex.exp ((θ : ℂ) * Complex.I) * d).re =
          Real.cos θ * d.re - Real.sin θ * d.im := fun θ ↦ by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, add_zero, zero_add]
      rw [heq] at hre1 hre2
      have hsin_re : Real.sin (θ₂ - θ₁) * d.re = 0 := by
        rw [Real.sin_sub]; linear_combination Real.sin θ₂ * hre1 - Real.sin θ₁ * hre2
      have hsin_im : Real.sin (θ₂ - θ₁) * d.im = 0 := by
        rw [Real.sin_sub]; linear_combination Real.cos θ₂ * hre1 - Real.cos θ₁ * hre2
      have hsin0 : Real.sin (θ₂ - θ₁) = 0 := by
        by_contra hne
        have hre0 : d.re = 0 := (mul_eq_zero.mp hsin_re).resolve_left hne
        have him0 : d.im = 0 := (mul_eq_zero.mp hsin_im).resolve_left hne
        exact hd_ne (Complex.ext hre0 him0)
      rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
      · exfalso
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h1.1, h2.2])).ne' hsin0
      · exact heq
      · exfalso
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - θ₂) (by linarith)
          (by linarith [h2.1, h1.2])
        rw [show θ₂ - θ₁ = -(θ₁ - θ₂) by ring, Real.sin_neg] at hsin0
        linarith
    exact hsub.finite
  obtain ⟨θ, hθ_Ioo, hθ_good⟩ := ((Set.Ioo_infinite Real.pi_pos).sdiff hbad_fin).nonempty
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, fun v w hvw ↦ ?_⟩
  by_contra hne
  apply hθ_good
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨v, w, hne, hθ_Ioo, ?_⟩
  dsimp only at hvw
  rw [mul_sub, Complex.sub_re, hvw, sub_self]

/-- Helper for `bounded_face_eq_openTriangle`: if `q₀` minimizes a generic linear functional
`z ↦ (u * z).re` (`‖u‖ = 1`) on `closure U`, where `U = faceSet D f` is a bounded face of a
straight-line planar drawing, then `q₀ = ν v` for some vertex `v : V`. -/
theorem face_min_is_vertex {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {u : ℂ}
    (hE : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    (hu_norm : ‖u‖ = 1) (hu_inj : Function.Injective (fun v : V ↦ (u * ν v).re))
    {f : ConnectedComponents ↥(SimpleGraph.planarDrawingSet G ν
      (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))ᶜ}
    {q₀ : ℂ} (hq₀_cl : q₀ ∈ closure (SimpleGraph.faceSet
      (SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))) f))
    (hq₀_min : ∀ z ∈ closure (SimpleGraph.faceSet
      (SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))) f),
      (u * q₀).re ≤ (u * z).re) :
    ∃ v : V, q₀ = ν v := by
  classical
  let D := SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))
  let U := SimpleGraph.faceSet D f
  have hD_closed : IsClosed D := (SimpleGraph.isCompact_planarDrawingSet (G := G)).isClosed
  have hU_open : IsOpen U := SimpleGraph.isOpen_faceSet hD_closed f
  have hq₀_notU : q₀ ∉ U := fun hmem ↦ by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open q₀ hmem
    have hpt : q₀ - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
        Complex.norm_conj, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_pos)]; linarith)
    have hle := hq₀_min _ (subset_closure hpt)
    have hlt : (u * (q₀ - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u)).re < (u * q₀).re := by
      have hu2 : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
      have heq : u * (q₀ - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u) =
          u * q₀ - ((δ / 2 : ℝ) : ℂ) := by
        calc u * (q₀ - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u)
            = u * q₀ - ((δ / 2 : ℝ) : ℂ) * (u * starRingEnd ℂ u) := by ring
          _ = u * q₀ - ((δ / 2 : ℝ) : ℂ) := by rw [hu2, mul_one]
      rw [heq, Complex.sub_re, Complex.ofReal_re]; linarith
    linarith
  have hq₀_D : q₀ ∈ D := SimpleGraph.frontier_faceSet_subset hD_closed f ⟨hq₀_cl, by
    rwa [hU_open.interior_eq]⟩
  rw [SimpleGraph.mem_planarDrawingSet_iff] at hq₀_D
  rcases hq₀_D with ⟨v, hv⟩ | ⟨a, b, hab, hq₀_ab⟩
  · exact ⟨v, hv.symm⟩
  · by_cases hqa : q₀ = ν a
    · exact ⟨a, hqa⟩
    · by_cases hqb : q₀ = ν b
      · exact ⟨b, hqb⟩
      · exfalso
        -- `q₀ ∈ openSegment (ν a) (ν b)`! Pick `a, b` oriented so `(u * ν a).re < (u * ν b).re`!
        suffices hstep : ∀ {x y : V}, G.Adj x y → q₀ ∈ openSegment ℝ (ν x) (ν y) →
            (u * ν x).re < (u * ν y).re → False by
          have hq₀_open : q₀ ∈ openSegment ℝ (ν a) (ν b) := by
            rw [_root_.Path.range_segment] at hq₀_ab
            rcases hq₀_ab with ⟨r, s, hr, hs, hrs, rfl⟩
            refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hqb ?_,
              lt_of_le_of_ne hs fun h0 ↦ hqa ?_, hrs, rfl⟩
            · rw [← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
            · rw [← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
          rcases lt_or_gt_of_ne (hu_inj.ne hab.ne) with hlt | hgt
          · exact hstep hab hq₀_open hlt
          · exact hstep hab.symm (openSegment_symm ℝ (ν a) (ν b) ▸ hq₀_open) hgt
        intro x y hxy hq₀_open hlt_xy
        -- Build the compact set `D_other` of all vertices and edges OTHER than `s(x, y)`!
        set D_other : Set ℂ := Set.range ν ∪
          ⋃ (c : V) (d : V) (_ : G.Adj c d) (_ : s(c, d) ≠ s(x, y)), segment ℝ (ν c) (ν d)
        have hcomp_other : IsCompact D_other := by
          refine (Set.finite_range ν).isCompact.union ?_
          refine isCompact_iUnion fun c ↦ isCompact_iUnion fun d ↦
            isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ ?_
          rw [← convexHull_pair]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
        have hq₀_not_other : q₀ ∉ D_other := by
          intro hmem
          have hD_iff := SimpleGraph.isPlanarDrawing_iff.mp hE
          rcases hmem with ⟨w, rfl⟩ | hmem_e
          · have h := hD_iff.2.2.2.1 hxy w
            rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h hq₀_open
          · simp only [Set.mem_iUnion] at hmem_e
            rcases hmem_e with ⟨c, d, hcd, hne, hq_cd⟩
            by_cases hqc : q₀ = ν c
            · have h := hD_iff.2.2.2.1 hxy c
              rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h (hqc ▸ hq₀_open)
            · by_cases hqd : q₀ = ν d
              · have h := hD_iff.2.2.2.1 hxy d
                rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h (hqd ▸ hq₀_open)
              · have hq_open_cd : q₀ ∈ openSegment ℝ (ν c) (ν d) := by
                  rcases hq_cd with ⟨r, s, hr, hs, hrs, rfl⟩
                  refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hqd ?_,
                    lt_of_le_of_ne hs fun h0 ↦ hqc ?_, hrs, rfl⟩
                  · rw [← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
                  · rw [← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
                have h := hD_iff.2.2.2.2 hxy hcd hne.symm
                rw [SimpleGraph.segment_image_Ioo_eq_openSegment,
                  SimpleGraph.segment_image_Ioo_eq_openSegment] at h
                exact Set.disjoint_left.mp h hq₀_open hq_open_cd
        obtain ⟨ε, hε_pos, hball_other⟩ :=
          Metric.isOpen_iff.mp hcomp_other.isClosed.isOpen_compl q₀ hq₀_not_other
        -- Let `dir := (ν y - ν x) / ‖ν y - ν x‖`; note `(u * dir).re > 0`!
        have hxy_ne : ν y - ν x ≠ 0 :=
          sub_ne_zero.mpr ((SimpleGraph.isPlanarDrawing_iff.mp hE).1.ne hxy.ne.symm)
        set dir : ℂ := (‖ν y - ν x‖⁻¹ : ℝ) • (ν y - ν x)
        have hdir_norm : ‖dir‖ = 1 := by
          simp [dir, inv_mul_cancel₀ (norm_pos_iff.mpr hxy_ne).ne']
        have hdir_re : 0 < (u * dir).re := by
          dsimp only [dir]
          rw [mul_smul_comm, Complex.smul_re, smul_eq_mul, mul_sub, Complex.sub_re]
          exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hxy_ne)) (sub_pos.mpr hlt_xy)
        -- Pick `δ > 0` small enough that `δ < ε / 4` and `δ < (ε / 2) * (u * dir).re`!
        set δ : ℝ := min (ε / 4) ((ε / 4) * (u * dir).re)
        have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
        obtain ⟨q₁, hq1_U, hq1_ball⟩ := Metric.mem_closure_iff.mp hq₀_cl δ hδ_pos
        -- Shift `q₂ := q₁ - (ε / 2) • dir`! The segment `q₁ → q₂` stays inside `ball q₀ ε` and
        -- parallel to `segment (ν x) (ν y)`, never hitting `D`!
        set q₂ : ℂ := q₁ - (ε / 2 : ℝ) • dir
        have hseg_disj : segment ℝ q₁ q₂ ⊆ Dᶜ := by
          rintro z ⟨r, s, hr, hs, hrs, rfl⟩ hzD
          have hz_eq : r • q₁ + s • q₂ = q₁ - (s * (ε / 2)) • dir := by
            dsimp only [q₂]
            calc r • q₁ + s • (q₁ - (ε / 2 : ℝ) • dir)
                = (r + s) • q₁ - (s * (ε / 2)) • dir := by rw [smul_sub, smul_smul]; module
              _ = q₁ - (s * (ε / 2)) • dir := by rw [hrs, one_smul]
          have hz_ball : r • q₁ + s • q₂ ∈ Metric.ball q₀ ε := by
            rw [hz_eq, Metric.mem_ball, dist_eq_norm]
            have h1 : ‖q₁ - q₀‖ < ε / 4 := by
              rw [← dist_eq_norm, dist_comm]; exact hq1_ball.trans_le (min_le_left _ _)
            have h2 : ‖(s * (ε / 2)) • dir‖ ≤ ε / 2 := by
              rw [norm_smul, hdir_norm, mul_one, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg hs (by positivity))]
              nlinarith [show s ≤ 1 by linarith]
            calc ‖q₁ - (s * (ε / 2)) • dir - q₀‖
                = ‖(q₁ - q₀) - (s * (ε / 2)) • dir‖ := by congr 1; abel
              _ ≤ ‖q₁ - q₀‖ + ‖(s * (ε / 2)) • dir‖ := norm_sub_le _ _
              _ < ε := by linarith
          have hz_not_other : r • q₁ + s • q₂ ∉ D_other := hball_other hz_ball
          -- So `z` MUST lie on `segment (ν x) (ν y)`!
          rw [SimpleGraph.mem_planarDrawingSet_iff] at hzD
          rcases hzD with ⟨w, hw⟩ | ⟨c, d, hcd, hz_cd⟩
          · exact hz_not_other (Or.inl ⟨w, hw⟩)
          · by_cases hsame : s(c, d) = s(x, y)
            · have hz_xy : r • q₁ + s • q₂ ∈ segment ℝ (ν x) (ν y) := by
                rw [_root_.Path.range_segment] at hz_cd
                rcases Sym2.eq_iff.mp hsame.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hz_cd
                · exact segment_symm ℝ (ν x) (ν y) ▸ hz_cd
              have hq1_cr : SimpleGraph.cross2D (ν y - ν x) (q₁ - ν x) = 0 := by
                rcases hz_xy with ⟨a', b', _, _, hab', heq⟩
                have hdiff : q₁ - ν x = (b' + s * (ε / 2) / ‖ν y - ν x‖) • (ν y - ν x) := by
                  have h1 : r • q₁ + s • q₂ - ν x = b' • (ν y - ν x) := by
                    calc r • q₁ + s • q₂ - ν x
                        = a' • ν x + b' • ν y - (a' + b') • ν x := by rw [← heq, hab', one_smul]
                      _ = b' • (ν y - ν x) := by module
                  have h2 : q₁ - (r • q₁ + s • q₂) =
                      (s * (ε / 2) / ‖ν y - ν x‖) • (ν y - ν x) := by
                    rw [hz_eq, sub_sub_cancel]; dsimp only [dir]; rw [smul_smul, ← div_eq_mul_inv]
                  calc q₁ - ν x = (r • q₁ + s • q₂ - ν x) + (q₁ - (r • q₁ + s • q₂)) := by abel
                    _ = _ := by rw [h1, h2]; module
                rw [hdiff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
              obtain ⟨t0, ht0_pos, ht0_lt1, hq0_eq⟩ : ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1 ∧
                  q₀ = ν x + t0 • (ν y - ν x) := by
                rcases hq₀_open with ⟨rx, sy, hrx, hsy, hrxsy, h⟩
                refine ⟨sy, hsy, by linarith, ?_⟩
                calc q₀ = rx • ν x + sy • ν y := h.symm
                  _ = (rx + sy) • ν x + sy • (ν y - ν x) := by module
                  _ = ν x + sy • (ν y - ν x) := by rw [hrxsy, one_smul]
              obtain ⟨t1, ht1⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul hxy_ne).mp hq1_cr
              have hq1_eq : q₁ = ν x + t1 • (ν y - ν x) := by rw [← ht1]; abel
              have hnx_ge : ε ≤ dist q₀ (ν x) := by
                by_contra hlt; push Not at hlt
                exact hball_other (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt))
                  (Or.inl ⟨x, rfl⟩)
              have hny_ge : ε ≤ dist q₀ (ν y) := by
                by_contra hlt; push Not at hlt
                exact hball_other (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt))
                  (Or.inl ⟨y, rfl⟩)
              have hdx : dist q₀ (ν x) = t0 * ‖ν y - ν x‖ := by
                rw [dist_eq_norm, hq0_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                  abs_of_pos ht0_pos]
              have hdy : dist q₀ (ν y) = (1 - t0) * ‖ν y - ν x‖ := by
                rw [dist_eq_norm, hq0_eq,
                  show ν x + t0 • (ν y - ν x) - ν y = (-(1 - t0)) • (ν y - ν x) by module,
                  norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
              have hd01 : dist q₀ q₁ = |t0 - t1| * ‖ν y - ν x‖ := by
                rw [dist_eq_norm, hq0_eq, hq1_eq,
                  show ν x + t0 • (ν y - ν x) - (ν x + t1 • (ν y - ν x)) =
                    (t0 - t1) • (ν y - ν x) by module,
                  norm_smul, Real.norm_eq_abs]
              have ht1_mem : 0 ≤ t1 ∧ t1 ≤ 1 := by
                have hlt_eps : |t0 - t1| * ‖ν y - ν x‖ < ε :=
                  hd01 ▸ hq1_ball.trans_le ((min_le_left _ _).trans (by linarith))
                have h1 : |t0 - t1| < t0 := by
                  nlinarith [norm_pos_iff.mpr hxy_ne, hdx, hnx_ge]
                have h2 : |t0 - t1| < 1 - t0 := by
                  nlinarith [norm_pos_iff.mpr hxy_ne, hdy, hny_ge]
                rw [abs_lt] at h1 h2
                exact ⟨by linarith, by linarith⟩
              have hq1_D : q₁ ∈ D := by
                rw [SimpleGraph.mem_planarDrawingSet_iff]
                right; refine ⟨x, y, hxy, ?_⟩
                rw [_root_.Path.range_segment]
                exact ⟨1 - t1, t1, by linarith, ht1_mem.1, by ring, by rw [hq1_eq]; module⟩
              exact SimpleGraph.faceSet_subset_compl f hq1_U hq1_D
            · exact hz_not_other (Or.inr (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨d,
                Set.mem_iUnion.mpr ⟨hcd, Set.mem_iUnion.mpr ⟨hsame,
                  _root_.Path.range_segment (ν c) (ν d) ▸ hz_cd⟩⟩⟩⟩))
        -- Therefore `q₂ ∈ U` (connected segment in `Dᶜ` starting at `q₁ ∈ U`)!
        have hq2_U : q₂ ∈ U := by
          obtain ⟨z₀, hz₀, hf_eq, hU_eq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
          dsimp only [U]
          rw [hU_eq] at hq1_U ⊢
          rw [connectedComponentIn_eq hq1_U]
          exact ((convex_segment q₁ q₂).isPreconnected.subset_connectedComponentIn
            (left_mem_segment ℝ q₁ q₂) hseg_disj) (right_mem_segment ℝ q₁ q₂)
        -- Yet `(u * q₂).re < (u * q₀).re`, contradicting `hq₀_min`!
        have hq2_lt : (u * q₂).re < (u * q₀).re := by
          have hdiff1 : |(u * q₁).re - (u * q₀).re| < (ε / 4) * (u * dir).re := by
            have h1 : |(u * q₁).re - (u * q₀).re| ≤ ‖u * (q₁ - q₀)‖ := by
              rw [← Complex.sub_re, ← mul_sub]; exact Complex.abs_re_le_norm _
            rw [norm_mul, hu_norm, one_mul, ← dist_eq_norm, dist_comm] at h1
            exact h1.trans_lt (hq1_ball.trans_le (min_le_right _ _))
          have hq2_re : (u * q₂).re = (u * q₁).re - (ε / 2) * (u * dir).re := by
            dsimp only [q₂]
            rw [mul_sub, mul_smul_comm, Complex.sub_re, Complex.smul_re, smul_eq_mul]
          rw [abs_lt] at hdiff1
          linarith
        linarith [hq₀_min q₂ (subset_closure hq2_U)]

/-- Helper for `bounded_face_eq_openTriangle`: at a vertex `ν v` minimizing `z ↦ (u * z).re` on
`closure U`, there exist two neighbors `w₁, w₂` of `v` in `G` framing `U` with strictly convex
angle (`0 < cross2D (ν w₁ - ν v) (ν w₂ - ν v)`), no neighbor of `v` in the open wedge, and a small
open sector inside `U`. -/
theorem face_flanking_neighbors {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {u : ℂ}
    (hE : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    (hu_norm : ‖u‖ = 1) (hu_inj : Function.Injective (fun w : V ↦ (u * ν w).re))
    {f : ConnectedComponents ↥(SimpleGraph.planarDrawingSet G ν
      (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))ᶜ}
    {v : V} (hv_cl : ν v ∈ closure (SimpleGraph.faceSet
      (SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))) f))
    (hv_min : ∀ z ∈ closure (SimpleGraph.faceSet
      (SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))) f),
      (u * ν v).re ≤ (u * z).re) :
    ∃ w₁ w₂ : V, G.Adj v w₁ ∧ G.Adj v w₂ ∧
      0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) ∧
      (∀ w : V, G.Adj v w →
        ¬ (0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w - ν v) ∧
           0 < SimpleGraph.cross2D (ν w - ν v) (ν w₂ - ν v))) ∧
      (openTriangle (ν v) (ν w₁) (ν w₂) ∩
        SimpleGraph.faceSet (SimpleGraph.planarDrawingSet G ν
          (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))) f).Nonempty := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let D := SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))
  let U := SimpleGraph.faceSet D f
  have hD_closed : IsClosed D := (SimpleGraph.isCompact_planarDrawingSet (G := G)).isClosed
  have hU_open : IsOpen U := SimpleGraph.isOpen_faceSet hD_closed f
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  -- Compact set of all features of `D` NOT incident to `v`:
  set D_noninc : Set ℂ := (ν '' ({v}ᶜ : Set V)) ∪
    ⋃ (a : V) (b : V) (_ : G.Adj a b) (_ : a ≠ v) (_ : b ≠ v), segment ℝ (ν a) (ν b)
  have hcomp_ni : IsCompact D_noninc := by
    refine ((Set.toFinite _).image ν).isCompact.union ?_
    refine isCompact_iUnion fun a ↦ isCompact_iUnion fun b ↦
      isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ ?_
    rw [← convexHull_pair]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hv_not_ni : ν v ∉ D_noninc := by
    rintro (⟨w, hw, hvw⟩ | hmem)
    · exact hw (hν_inj hvw)
    · simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨a, b, hab, hav, hbv, hv_seg⟩
      have hv_open : ν v ∈ openSegment ℝ (ν a) (ν b) := by
        rcases hv_seg with ⟨r, s, hr, hs, hrs, heq⟩
        refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hbv.symm (hν_inj ?_),
          lt_of_le_of_ne hs fun h0 ↦ hav.symm (hν_inj ?_), hrs, heq⟩
        · rw [← heq, ← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
        · rw [← heq, ← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
      have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hab v
      rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h hv_open
  obtain ⟨ε₀, hε₀_pos, hball_ni⟩ :=
    Metric.isOpen_iff.mp hcomp_ni.isClosed.isOpen_compl (ν v) hv_not_ni
  -- Also shrink `ε` below all incident edge lengths `‖ν w - ν v‖`!
  set Nv : Finset V := Finset.univ.filter (fun w ↦ G.Adj v w)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ w ∈ Nv, ε < ‖ν w - ν v‖ := by
    by_cases hne : Nv.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := Nv.exists_min_image (fun w ↦ ‖ν w - ν v‖) hne
      have hw₀_pos : 0 < ‖ν w₀ - ν v‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hν_inj.ne (Finset.mem_filter.mp hw₀).2.ne.symm))
      refine ⟨min ε₀ (‖ν w₀ - ν v‖ / 2), lt_min hε₀_pos (half_pos hw₀_pos), min_le_left _ _,
        fun w hw ↦ (min_le_right _ _).trans_lt (by linarith [hmin w hw])⟩
    · exact ⟨ε₀, hε₀_pos, le_rfl, fun w hw ↦ (hne ⟨w, hw⟩).elim⟩
  obtain ⟨ε, hε_pos, hε_le, hε_lt_edge⟩ := hε_ex
  -- For any `z ∈ ball (ν v) ε` with `z ≠ ν v`, `z ∈ D` iff `z` lies on a ray `ν v → ν w` (`w ∈
  -- Nv`)!
  have hball_D : ∀ z ∈ Metric.ball (ν v) ε, z ≠ ν v →
      (z ∈ D ↔ ∃ w ∈ Nv, (u * (z - ν v)).arg = (u * (ν w - ν v)).arg) := by
    intro z hz_ball hzv
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    constructor
    · intro hzD
      rw [SimpleGraph.mem_planarDrawingSet_iff] at hzD
      rcases hzD with ⟨w, rfl⟩ | ⟨a, b, hab, hz_ab⟩
      · exfalso
        exact hball_ni (Metric.ball_subset_ball hε_le hz_ball)
          (Or.inl ⟨w, fun h ↦ hzv (h ▸ rfl), rfl⟩)
      · have hab_v : a = v ∨ b = v := by
          by_contra hnot; push Not at hnot
          exact hball_ni (Metric.ball_subset_ball hε_le hz_ball)
            (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hab,
              Set.mem_iUnion.mpr ⟨hnot.1, Set.mem_iUnion.mpr ⟨hnot.2,
                _root_.Path.range_segment (ν a) (ν b) ▸ hz_ab⟩⟩⟩⟩⟩))
        have hray : ∃ w ∈ Nv, ∃ t : ℝ, 0 < t ∧ z - ν v = t • (ν w - ν v) := by
          rw [_root_.Path.range_segment] at hz_ab
          rcases hz_ab with ⟨r, s, hr, hs, hrs, rfl⟩
          rcases hab_v with rfl | rfl
          · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩, s,
              lt_of_le_of_ne hs fun h0 ↦ hzv (by
                rw [← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]), ?_⟩
            calc r • ν a + s • ν b - ν a = r • ν a + s • ν b - (r + s) • ν a := by
                  rw [hrs, one_smul]
              _ = s • (ν b - ν a) := by module
          · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.symm⟩, r,
              lt_of_le_of_ne hr fun h0 ↦ hzv (by
                rw [← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]), ?_⟩
            calc r • ν a + s • ν b - ν b = r • ν a + s • ν b - (r + s) • ν b := by
                  rw [hrs, one_smul]
              _ = r • (ν a - ν b) := by module
        rcases hray with ⟨w, hw, t, ht_pos, hz_eq⟩
        refine ⟨w, hw, ?_⟩
        rw [hz_eq, mul_smul_comm, Complex.real_smul, Complex.arg_real_mul _ ht_pos]
    · rintro ⟨w, hw, harg⟩
      have hw_adj : G.Adj v w := (Finset.mem_filter.mp hw).2
      have hvw_ne : ν w - ν v ≠ 0 := sub_ne_zero.mpr (hν_inj.ne hw_adj.ne.symm)
      have hz_norm : ‖z - ν v‖ < ‖ν w - ν v‖ := by
        have h1 : ‖z - ν v‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
        exact h1.trans (hε_lt_edge w hw)
      have hratio_lt1 : ‖z - ν v‖ / ‖ν w - ν v‖ < 1 :=
        (div_lt_one (norm_pos_iff.mpr hvw_ne)).mpr hz_norm
      have hz_eq : z - ν v = (‖z - ν v‖ / ‖ν w - ν v‖) • (ν w - ν v) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (u * (z - ν v))
        have h2 := Complex.norm_mul_exp_arg_mul_I (u * (ν w - ν v))
        rw [norm_mul, hu_norm, one_mul] at h1 h2
        rw [harg] at h1
        have h2' : Complex.exp (((u * (ν w - ν v)).arg : ℂ) * Complex.I) =
            (‖ν w - ν v‖⁻¹ : ℝ) • (u * (ν w - ν v)) := by
          rw [Complex.real_smul]
          conv_rhs => arg 2; rw [← h2]
          rw [← mul_assoc, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (norm_pos_iff.mpr hvw_ne).ne', Complex.ofReal_one, one_mul]
        rw [h2', Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← div_eq_mul_inv] at h1
        have hmul : u * (z - ν v) = u * ((‖z - ν v‖ / ‖ν w - ν v‖) • (ν w - ν v)) := by
          rw [mul_smul_comm, Complex.real_smul]; exact h1.symm
        exact mul_left_cancel₀ hu_ne hmul
      rw [SimpleGraph.mem_planarDrawingSet_iff]
      right; refine ⟨v, w, hw_adj, ?_⟩
      rw [_root_.Path.range_segment]
      refine ⟨1 - ‖z - ν v‖ / ‖ν w - ν v‖, ‖z - ν v‖ / ‖ν w - ν v‖,
        sub_nonneg.mpr hratio_lt1.le, div_nonneg (norm_nonneg _) (norm_nonneg _), by ring, ?_⟩
      calc (1 - ‖z - ν v‖ / ‖ν w - ν v‖) • ν v + (‖z - ν v‖ / ‖ν w - ν v‖) • ν w
          = ν v + (‖z - ν v‖ / ‖ν w - ν v‖) • (ν w - ν v) := by module
        _ = z := by rw [← hz_eq]; abel
  -- Pick `q ∈ U ∩ ball (ν v) ε`! Note `(u * (q - ν v)).re > 0`!
  obtain ⟨q, hq_U, hq_ball⟩ := Metric.mem_closure_iff.mp hv_cl ε hε_pos
  have hq_re_pos : 0 < (u * (q - ν v)).re := by
    have hge : (u * ν v).re ≤ (u * q).re := hv_min q (subset_closure hq_U)
    have hne : (u * q).re ≠ (u * ν v).re := fun heq ↦ by
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open q hq_U
      have hpt : q - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u ∈ U := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
          Complex.norm_conj, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ_pos)]; linarith)
      have hu2 : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
      have hlt : (u * (q - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u)).re < (u * q).re := by
        have h : u * (q - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u) =
            u * q - ((δ / 2 : ℝ) : ℂ) := by
          calc _ = u * q - ((δ / 2 : ℝ) : ℂ) * (u * starRingEnd ℂ u) := by ring
            _ = _ := by rw [hu2, mul_one]
        rw [h, Complex.sub_re, Complex.ofReal_re]; linarith
      linarith [hv_min _ (subset_closure hpt)]
    rw [mul_sub, Complex.sub_re]; exact lt_of_le_of_ne (sub_nonneg.mpr hge)
      (sub_ne_zero.mpr hne).symm
  set αq : ℝ := (u * (q - ν v)).arg
  have hαq_Ioo : αq ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    have hq_ne : u * (q - ν v) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hq_re_pos; linarith
    have hcos : 0 < Real.cos αq := by
      have h := Complex.cos_arg hq_ne
      dsimp only [αq]; rw [h]; exact div_pos hq_re_pos (norm_pos_iff.mpr hq_ne)
    constructor
    · by_contra hle; push Not at hle
      have h1 := Complex.neg_pi_lt_arg (u * (q - ν v))
      have hcos_np : Real.cos αq ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
      linarith
    · by_contra hge; push Not at hge
      have h2 := Complex.arg_le_pi (u * (q - ν v))
      have hcos_np : Real.cos αq ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
      linarith
  -- Semicircle `σ(t) = ν v + (ε / 2) * conj u * exp (i t)` for `t ∈ [-π/2, π/2]`!
  let σ : ℝ → ℂ :=
    fun t ↦ ν v + ((ε / 2 : ℝ) : ℂ) * starRingEnd ℂ u * Complex.exp ((t : ℂ) * Complex.I)
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hσ_u : ∀ t : ℝ, u * (σ t - ν v) = ((ε / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro t; dsimp only [σ]
    calc u * (ν v + ((ε / 2 : ℝ) : ℂ) * starRingEnd ℂ u * Complex.exp ((t : ℂ) * Complex.I) - ν v)
        = ((ε / 2 : ℝ) : ℂ) * (u * starRingEnd ℂ u) * Complex.exp ((t : ℂ) * Complex.I) := by ring
      _ = ((ε / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by rw [hu_conj, mul_one]
  have hσ_ball : ∀ t : ℝ, σ t ∈ Metric.ball (ν v) ε := fun t ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [σ]
    rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_conj, hu_norm, mul_one,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε_pos)]
    linarith
  have hσ_ne_v : ∀ t : ℝ, σ t ≠ ν v := fun t heq ↦ by
    have h := congrArg (fun z ↦ u * (z - ν v)) heq
    rw [hσ_u, sub_self, mul_zero] at h
    have hnorm := congrArg norm h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε_pos), norm_zero] at hnorm
    linarith
  have hσ_arg : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u * (σ t - ν v)).arg = t := fun t ht ↦ by
    rw [hσ_u, Complex.arg_real_mul _ (half_pos hε_pos), Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [ht.1, Real.pi_pos],
      by linarith [ht.2, Real.pi_pos]⟩
  -- Check `σ αq ∈ U`: radial segment from `q` to `σ αq` stays in `ball (ν v) ε \ D`!
  have hσαq_U : σ αq ∈ U := by
    have hq_polar : u * (q - ν v) = (‖q - ν v‖ : ℂ) * Complex.exp ((αq : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (u * (q - ν v))
      rw [norm_mul, hu_norm, one_mul] at h; exact h.symm
    have hq_norm_pos : 0 < ‖q - ν v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      rw [h, sub_self, mul_zero, Complex.zero_re] at hq_re_pos; linarith)
    have hseg_sub : segment ℝ q (σ αq) ⊆ Dᶜ := by
      rintro z ⟨r, s, hr, hs, hrs, rfl⟩ hzD
      have hball_z : r • q + s • σ αq ∈ Metric.ball (ν v) ε :=
        (convex_ball (ν v) ε) (by rw [Metric.mem_ball, dist_comm]; exact hq_ball)
          (hσ_ball αq) hr hs hrs
      have hu_z : u * (r • q + s • σ αq - ν v) =
          (((r * ‖q - ν v‖ + s * (ε / 2) : ℝ) : ℂ)) * Complex.exp ((αq : ℂ) * Complex.I) := by
        have hd : r • q + s • σ αq - ν v = r • (q - ν v) + s • (σ αq - ν v) := by
          calc r • q + s • σ αq - ν v = r • q + s • σ αq - (r + s) • ν v := by rw [hrs, one_smul]
            _ = r • (q - ν v) + s • (σ αq - ν v) := by module
        rw [hd, mul_add, mul_smul_comm, mul_smul_comm, hq_polar, hσ_u, Complex.real_smul,
          Complex.real_smul]
        push_cast; ring
      have hcoeff_pos : 0 < r * ‖q - ν v‖ + s * (ε / 2) := by
        rcases lt_or_eq_of_le hr with h | h
        · nlinarith [half_pos hε_pos]
        · have : s = 1 := by linarith
          rw [this]; nlinarith [half_pos hε_pos]
      have hz_ne_v : r • q + s • σ αq ≠ ν v := fun heq ↦ by
        rw [heq, sub_self, mul_zero] at hu_z
        have hnorm := congrArg norm hu_z
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hcoeff_pos, norm_zero] at hnorm
        linarith
      have hz_arg : (u * (r • q + s • σ αq - ν v)).arg = αq := by
        rw [hu_z, Complex.arg_real_mul _ hcoeff_pos, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hαq_Ioo.1, Real.pi_pos],
          by linarith [hαq_Ioo.2, Real.pi_pos]⟩
      obtain ⟨w, hw, harg_w⟩ := (hball_D _ hball_z hz_ne_v).mp hzD
      rw [hz_arg] at harg_w
      have hq_D : q ∈ D := (hball_D q (by rw [Metric.mem_ball, dist_comm]; exact hq_ball)
        (fun h ↦ by rw [h, sub_self, mul_zero, Complex.zero_re] at hq_re_pos; linarith)).mpr
        ⟨w, hw, harg_w⟩
      exact SimpleGraph.faceSet_subset_compl f hq_U hq_D
    obtain ⟨z₀, _, _, hU_eq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
    dsimp only [U]
    rw [hU_eq] at hq_U ⊢
    rw [connectedComponentIn_eq hq_U]
    exact ((convex_segment q (σ αq)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ q (σ αq)) hseg_sub) (right_mem_segment ℝ q (σ αq))
  -- Check `σ (π / 2) ∉ U` and `σ (-(π / 2)) ∉ U` (since `(u * (σ (±π/2) - ν v)).re = 0`)!
  have hσ_pm_notU : σ (π / 2) ∉ U ∧ σ (-(π / 2)) ∉ U := by
    have hnot : ∀ t : ℝ, Real.cos t = 0 → σ t ∉ U := fun t hcos hmem ↦ by
      have hre0 : (u * (σ t - ν v)).re = 0 := by
        rw [hσ_u, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
          add_zero, hcos]
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (σ t) hmem
      have hpt : σ t - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u ∈ U := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
          Complex.norm_conj, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ_pos)]; linarith)
      have hlt : (u * (σ t - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u)).re < (u * ν v).re := by
        have h1 : u * (σ t - ((δ / 2 : ℝ) : ℂ) * starRingEnd ℂ u) =
            u * (σ t - ν v) + u * ν v - ((δ / 2 : ℝ) : ℂ) := by
          calc _ = u * (σ t - ν v) + u * ν v - ((δ / 2 : ℝ) : ℂ) * (u * starRingEnd ℂ u) := by ring
            _ = _ := by rw [hu_conj, mul_one]
        rw [h1, Complex.sub_re, Complex.add_re, hre0, Complex.ofReal_re, zero_add]; linarith
      linarith [hv_min _ (subset_closure hpt)]
    exact ⟨hnot (π / 2) Real.cos_pi_div_two,
      hnot (-(π / 2)) (by rw [Real.cos_neg, Real.cos_pi_div_two])⟩
  -- Let `RightN := {w ∈ Nv | αq < arg (u * (ν w - ν v)) < π / 2}` and `LeftN` symmetrically!
  let ang : V → ℝ := fun w ↦ (u * (ν w - ν v)).arg
  set RightN : Finset V := Nv.filter (fun w ↦ αq < ang w ∧ ang w < π / 2)
  set LeftN : Finset V := Nv.filter (fun w ↦ -(π / 2) < ang w ∧ ang w < αq)
  have hRight_ne : RightN.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    -- Then `σ '' Icc αq (π / 2) ⊆ Dᶜ`, connecting `σ αq ∈ U` to `σ (π / 2) ∉ U`!
    have harc_sub : σ '' Set.Icc αq (π / 2) ⊆ Dᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hzD
      obtain ⟨w, hw, harg_w⟩ := (hball_D (σ t) (hσ_ball t) (hσ_ne_v t)).mp hzD
      rw [hσ_arg t ⟨by linarith [ht.1, hαq_Ioo.1], ht.2⟩] at harg_w
      have hw_ne_q : ang w ≠ αq := fun heq ↦ by
        have hq_D : q ∈ D := (hball_D q (by rw [Metric.mem_ball, dist_comm]; exact hq_ball)
          (fun h ↦ by rw [h, sub_self, mul_zero, Complex.zero_re] at hq_re_pos; linarith)).mpr
          ⟨w, hw, heq.symm⟩
        exact SimpleGraph.faceSet_subset_compl f hq_U hq_D
      have hw_ne_pi2 : ang w ≠ π / 2 := fun heq ↦ by
        have hw_adj := (Finset.mem_filter.mp hw).2
        have hne_w : u * (ν w - ν v) ≠ 0 :=
          mul_ne_zero (by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm)
            (sub_ne_zero.mpr (hν_inj.ne hw_adj.ne.symm))
        have hre0 : (u * (ν w - ν v)).re = 0 := by
          have h := Complex.cos_arg hne_w
          dsimp only [ang] at heq
          rw [heq, Real.cos_pi_div_two] at h
          exact (div_eq_zero_iff.mp h.symm).resolve_right (norm_pos_iff.mpr hne_w).ne'
        rw [mul_sub, Complex.sub_re, sub_eq_zero] at hre0
        exact hw_adj.ne.symm (hu_inj hre0)
      have hw_in : w ∈ RightN := Finset.mem_filter.mpr
        ⟨hw, lt_of_le_of_ne (by dsimp only [ang]; linarith [ht.1, harg_w]) hw_ne_q.symm,
          lt_of_le_of_ne (by dsimp only [ang]; linarith [ht.2, harg_w]) hw_ne_pi2⟩
      rw [hempty] at hw_in; exact Finset.notMem_empty w hw_in
    have hcont : Continuous σ := by dsimp only [σ]; fun_prop
    have hconn : IsPreconnected (σ '' Set.Icc αq (π / 2)) :=
      isPreconnected_Icc.image σ hcont.continuousOn
    obtain ⟨z₀, _, _, hU_eq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
    dsimp only [U] at hσαq_U
    rw [hU_eq] at hσαq_U
    have hmem : σ (π / 2) ∈ U := by
      dsimp only [U]
      rw [hU_eq, connectedComponentIn_eq hσαq_U]
      exact (hconn.subset_connectedComponentIn ⟨αq, ⟨le_rfl, hαq_Ioo.2.le⟩, rfl⟩ harc_sub)
        ⟨π / 2, ⟨hαq_Ioo.2.le, le_rfl⟩, rfl⟩
    exact hσ_pm_notU.1 hmem
  have hLeft_ne : LeftN.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have harc_sub : σ '' Set.Icc (-(π / 2)) αq ⊆ Dᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hzD
      obtain ⟨w, hw, harg_w⟩ := (hball_D (σ t) (hσ_ball t) (hσ_ne_v t)).mp hzD
      rw [hσ_arg t ⟨ht.1, by linarith [ht.2, hαq_Ioo.2]⟩] at harg_w
      have hw_ne_q : ang w ≠ αq := fun heq ↦ by
        have hq_D : q ∈ D := (hball_D q (by rw [Metric.mem_ball, dist_comm]; exact hq_ball)
          (fun h ↦ by rw [h, sub_self, mul_zero, Complex.zero_re] at hq_re_pos; linarith)).mpr
          ⟨w, hw, heq.symm⟩
        exact SimpleGraph.faceSet_subset_compl f hq_U hq_D
      have hw_ne_npi2 : ang w ≠ -(π / 2) := fun heq ↦ by
        have hw_adj := (Finset.mem_filter.mp hw).2
        have hne_w : u * (ν w - ν v) ≠ 0 :=
          mul_ne_zero (by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm)
            (sub_ne_zero.mpr (hν_inj.ne hw_adj.ne.symm))
        have hre0 : (u * (ν w - ν v)).re = 0 := by
          have h := Complex.cos_arg hne_w
          dsimp only [ang] at heq
          rw [heq, Real.cos_neg, Real.cos_pi_div_two] at h
          exact (div_eq_zero_iff.mp h.symm).resolve_right (norm_pos_iff.mpr hne_w).ne'
        rw [mul_sub, Complex.sub_re, sub_eq_zero] at hre0
        exact hw_adj.ne.symm (hu_inj hre0)
      have hw_in : w ∈ LeftN := Finset.mem_filter.mpr
        ⟨hw, lt_of_le_of_ne (by dsimp only [ang]; linarith [ht.1, harg_w]) hw_ne_npi2.symm,
          lt_of_le_of_ne (by dsimp only [ang]; linarith [ht.2, harg_w]) hw_ne_q⟩
      rw [hempty] at hw_in; exact Finset.notMem_empty w hw_in
    have hcont : Continuous σ := by dsimp only [σ]; fun_prop
    have hconn : IsPreconnected (σ '' Set.Icc (-(π / 2)) αq) :=
      isPreconnected_Icc.image σ hcont.continuousOn
    obtain ⟨z₀, _, _, hU_eq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
    dsimp only [U] at hσαq_U
    rw [hU_eq] at hσαq_U
    have hmem : σ (-(π / 2)) ∈ U := by
      dsimp only [U]
      rw [hU_eq, connectedComponentIn_eq hσαq_U]
      exact (hconn.subset_connectedComponentIn ⟨αq, ⟨hαq_Ioo.1.le, le_rfl⟩, rfl⟩ harc_sub)
        ⟨-(π / 2), ⟨le_rfl, hαq_Ioo.1.le⟩, rfl⟩
    exact hσ_pm_notU.2 hmem
  obtain ⟨w₁, hw1_L, hw1_max⟩ := LeftN.exists_max_image ang hLeft_ne
  obtain ⟨w₂, hw2_R, hw2_min⟩ := RightN.exists_min_image ang hRight_ne
  have hw1_adj : G.Adj v w₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1_L).1).2
  have hw2_adj : G.Adj v w₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2_R).1).2
  have hα1 := (Finset.mem_filter.mp hw1_L).2
  have hα2 := (Finset.mem_filter.mp hw2_R).2
  have hne1 : u * (ν w₁ - ν v) ≠ 0 :=
    mul_ne_zero (by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm)
      (sub_ne_zero.mpr (hν_inj.ne hw1_adj.ne.symm))
  have hne2 : u * (ν w₂ - ν v) ≠ 0 :=
    mul_ne_zero (by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm)
      (sub_ne_zero.mpr (hν_inj.ne hw2_adj.ne.symm))
  have hcr_12 : 0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) := by
    rw [← SimpleGraph.cross2D_unit_mul u _ _ hu_norm,
      SimpleGraph.cross2D_pos_iff_sin_pos hne1 hne2]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα1.2, hα2.1]) (by linarith [hα1.1, hα2.2])
  refine ⟨w₁, w₂, hw1_adj, hw2_adj, hcr_12, ?_, ?_⟩
  · intro w hw_adj ⟨h1, h2⟩
    -- Positive linear combination of `u * (ν w₁ - ν v)` and `u * (ν w₂ - ν v)` has angle strictly
    -- in `(ang w₁, ang w₂) ⊆ (-π/2, π/2)`!
    rw [← SimpleGraph.cross2D_unit_mul u _ _ hu_norm] at h1 h2
    have hcr_u : 0 < SimpleGraph.cross2D (u * (ν w₁ - ν v)) (u * (ν w₂ - ν v)) := by
      rwa [SimpleGraph.cross2D_unit_mul u _ _ hu_norm]
    obtain ⟨a, b, ha, hb, hcomb⟩ := SimpleGraph.exists_pos_comb_of_cross2D_pos hcr_u h1 h2
    have hre_pos : 0 < (u * (ν w - ν v)).re := by
      have hre1 : 0 < (u * (ν w₁ - ν v)).re := by
        have h := Complex.cos_arg hne1
        have hcos : 0 < Real.cos (ang w₁) :=
          Real.cos_pos_of_mem_Ioo ⟨hα1.1, hα1.2.trans hαq_Ioo.2⟩
        have h1' : (u * (ν w₁ - ν v)).re = Real.cos (ang w₁) * ‖u * (ν w₁ - ν v)‖ := by
          dsimp only [ang]; rw [h, div_mul_cancel₀ _ (norm_pos_iff.mpr hne1).ne']
        rw [h1']; exact mul_pos hcos (norm_pos_iff.mpr hne1)
      have hre2 : 0 < (u * (ν w₂ - ν v)).re := by
        have h := Complex.cos_arg hne2
        have hcos : 0 < Real.cos (ang w₂) :=
          Real.cos_pos_of_mem_Ioo ⟨hαq_Ioo.1.trans hα2.1, hα2.2⟩
        have h2' : (u * (ν w₂ - ν v)).re = Real.cos (ang w₂) * ‖u * (ν w₂ - ν v)‖ := by
          dsimp only [ang]; rw [h, div_mul_cancel₀ _ (norm_pos_iff.mpr hne2).ne']
        rw [h2']; exact mul_pos hcos (norm_pos_iff.mpr hne2)
      rw [hcomb, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
      nlinarith
    have hnew : u * (ν w - ν v) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre_pos; linarith
    have hang_w_Ioo : ang w ∈ Set.Ioo (-(π / 2)) (π / 2) := by
      have hcos : 0 < Real.cos (ang w) := by
        dsimp only [ang]; rw [Complex.cos_arg hnew]; exact div_pos hre_pos (norm_pos_iff.mpr hnew)
      constructor
      · by_contra hle; push Not at hle
        have := Complex.neg_pi_lt_arg (u * (ν w - ν v))
        have hnp : Real.cos (ang w) ≤ 0 := by
          rw [← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
        linarith
      · by_contra hge; push Not at hge
        have := Complex.arg_le_pi (u * (ν w - ν v))
        exact (Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])).not_gt hcos
    have hang_gt1 : ang w₁ < ang w := by
      have hsin : 0 < Real.sin (ang w - ang w₁) :=
        (SimpleGraph.cross2D_pos_iff_sin_pos hne1 hnew).mp h1
      by_contra hle; push Not at hle
      have hle' : 0 ≤ ang w₁ - ang w := by linarith
      have hlt_pi : ang w₁ - ang w < π := by linarith [hang_w_Ioo.1, hα1.2, hαq_Ioo.2]
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hle' hlt_pi.le
      rw [show ang w - ang w₁ = -(ang w₁ - ang w) by ring, Real.sin_neg] at hsin
      linarith
    have hang_lt2 : ang w < ang w₂ := by
      have hsin : 0 < Real.sin (ang w₂ - ang w) :=
        (SimpleGraph.cross2D_pos_iff_sin_pos hnew hne2).mp h2
      by_contra hge; push Not at hge
      have hle' : 0 ≤ ang w - ang w₂ := by linarith
      have hlt_pi : ang w - ang w₂ < π := by linarith [hang_w_Ioo.2, hα2.1, hαq_Ioo.1]
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hle' hlt_pi.le
      rw [show ang w₂ - ang w = -(ang w - ang w₂) by ring, Real.sin_neg] at hsin
      linarith
    have hw_Nv : w ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_adj⟩
    rcases lt_trichotomy (ang w) αq with hlt | heq | hgt
    · have : w ∈ LeftN := Finset.mem_filter.mpr ⟨hw_Nv, hang_w_Ioo.1, hlt⟩
      linarith [hw1_max w this]
    · have hq_D : q ∈ D := (hball_D q (by rw [Metric.mem_ball, dist_comm]; exact hq_ball)
        (fun h ↦ by rw [h, sub_self, mul_zero, Complex.zero_re] at hq_re_pos; linarith)).mpr
        ⟨w, hw_Nv, heq.symm⟩
      exact SimpleGraph.faceSet_subset_compl f hq_U hq_D
    · have : w ∈ RightN := Finset.mem_filter.mpr ⟨hw_Nv, hgt, hang_w_Ioo.2⟩
      linarith [hw2_min w this]
  · -- Show `∃ z ∈ openTriangle (ν v) (ν w₁) (ν w₂) ∩ U`: take `z = ν v + s • (σ αq - ν v)` for
    -- small `s > 0`! Since `ang w₁ < αq < ang w₂`, `σ αq - ν v` is a positive linear combination
    -- of `ν w₁ - ν v` and `ν w₂ - ν v`, so scaling down lands inside `openTriangle` AND stays in
    -- `U`!
    have hcr_1q : 0 < SimpleGraph.cross2D (ν w₁ - ν v) (σ αq - ν v) := by
      rw [← SimpleGraph.cross2D_unit_mul u _ _ hu_norm,
        SimpleGraph.cross2D_pos_iff_sin_pos hne1 (by
          rw [hσ_u]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hε_pos).ne')
            (Complex.exp_ne_zero _)),
        hσ_arg αq ⟨hαq_Ioo.1.le, hαq_Ioo.2.le⟩]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα1.2]) (by linarith [hα1.1, hαq_Ioo.2])
    have hcr_q2 : 0 < SimpleGraph.cross2D (σ αq - ν v) (ν w₂ - ν v) := by
      rw [← SimpleGraph.cross2D_unit_mul u _ _ hu_norm,
        SimpleGraph.cross2D_pos_iff_sin_pos (by
          rw [hσ_u]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hε_pos).ne')
            (Complex.exp_ne_zero _)) hne2,
        hσ_arg αq ⟨hαq_Ioo.1.le, hαq_Ioo.2.le⟩]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα2.1]) (by linarith [hαq_Ioo.1, hα2.2])
    obtain ⟨a, b, ha, hb, hcomb⟩ := SimpleGraph.exists_pos_comb_of_cross2D_pos hcr_12 hcr_1q hcr_q2
    set lam : ℝ := 1 / (2 * (a + b + 1))
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt1 : lam < 1 := by
      dsimp only [lam]; rw [div_lt_one (by positivity)]; linarith
    set z : ℂ := ν v + lam • (σ αq - ν v)
    refine ⟨z, mem_openTriangle_iff.mpr ⟨lam * a, lam * b, mul_pos hlam_pos ha, mul_pos hlam_pos hb,
      ?_, ?_⟩, ?_⟩
    · dsimp only [lam]
      have : 1 / (2 * (a + b + 1)) * a + 1 / (2 * (a + b + 1)) * b =
        (a + b) / (2 * (a + b + 1)) := by
        ring
      rw [this, div_lt_one (by positivity)]; linarith
    · dsimp only [z]; rw [hcomb, smul_add, smul_smul, smul_smul]; module
    · -- `segment ℝ z (σ αq)` stays inside `ball (ν v) ε \ D` (same angle `αq`!)
      have hseg_disj : segment ℝ z (σ αq) ⊆ Dᶜ := by
        rintro y ⟨r, s, hr, hs, hrs, rfl⟩ hyD
        have hy_eq : r • z + s • σ αq = ν v + (r * lam + s) • (σ αq - ν v) := by
          dsimp only [z]
          calc r • (ν v + lam • (σ αq - ν v)) + s • σ αq
              = (r + s) • ν v + (r * lam + s) • (σ αq - ν v) := by
                rw [smul_add, smul_smul]; module
            _ = ν v + (r * lam + s) • (σ αq - ν v) := by rw [hrs, one_smul]
        have hmu_pos : 0 < r * lam + s := by
          rcases lt_or_eq_of_le hs with h | h
          · nlinarith
          · have : r = 1 := by linarith
            rw [this]; linarith
        have hmu_le1 : r * lam + s ≤ 1 := by nlinarith
        have hy_ball : r • z + s • σ αq ∈ Metric.ball (ν v) ε := by
          rw [hy_eq, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hmu_pos]
          have h1 : ‖σ αq - ν v‖ = ε / 2 := by
            dsimp only [σ]
            rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_conj, hu_norm, mul_one,
              Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (half_pos hε_pos)]
          nlinarith
        have hy_ne_v : r • z + s • σ αq ≠ ν v := fun heq ↦ by
          rw [hy_eq] at heq
          have : (r * lam + s) • (σ αq - ν v) = 0 := by linear_combination heq
          rcases smul_eq_zero.mp this with h0 | h0
          · linarith
          · exact hσ_ne_v αq (sub_eq_zero.mp h0)
        obtain ⟨w, hw, harg_w⟩ := (hball_D _ hy_ball hy_ne_v).mp hyD
        have hy_arg : (u * (r • z + s • σ αq - ν v)).arg = αq := by
          rw [hy_eq, add_sub_cancel_left, mul_smul_comm, Complex.real_smul,
            Complex.arg_real_mul _ hmu_pos, hσ_arg αq ⟨hαq_Ioo.1.le, hαq_Ioo.2.le⟩]
        rw [hy_arg] at harg_w
        have hq_D : q ∈ D := (hball_D q (by rw [Metric.mem_ball, dist_comm]; exact hq_ball)
          (fun h ↦ by rw [h, sub_self, mul_zero, Complex.zero_re] at hq_re_pos; linarith)).mpr
          ⟨w, hw, harg_w⟩
        exact SimpleGraph.faceSet_subset_compl f hq_U hq_D
      obtain ⟨z₀, _, _, hU_eq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
      dsimp only [U] at hσαq_U
      rw [hU_eq] at hσαq_U ⊢
      rw [connectedComponentIn_eq hσαq_U]
      exact ((convex_segment z (σ αq)).isPreconnected.subset_connectedComponentIn
        (right_mem_segment ℝ z (σ αq)) hseg_disj) (left_mem_segment ℝ z (σ αq))


end Papers.arxiv_2108_07441
