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

public import Papers.arxiv_2108_07441.Defs
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.HyperbolicTrig
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.HyperbolicShells
import Papers.arxiv_2108_07441.PlanarTriangleGeo
import Papers.arxiv_2108_07441.PlanarOuterTriangle
import Papers.arxiv_2108_07441.PlanarFaceCorner
import Papers.arxiv_2108_07441.PlanarFacesH
import Papers.arxiv_2108_07441.NestedTrianglesPlanar
import Papers.arxiv_2108_07441.NestedTrianglesRings
import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Nested Triangles Graph Vertex-Edge Resolution (Theorem 2)

This module proves Theorem 2 (`thm:nested-ve-res`, Section 2 of David Eppstein's
*"Limitations on Realistic Hyperbolic Graph Drawing"*, `arXiv:2108.07441`): every straight-line
planar hyperbolic drawing of the `3k`-vertex maximal planar nested triangles graph (`k ≥ 2`) has
vertex-edge resolution `O(1 / (3k))`.
-/

open scoped UpperHalfPlane Real MatrixGroups
open UpperHalfPlane MeasureTheory TauCeti.UpperHalfPlane

namespace Papers.arxiv_2108_07441

public section

/-! ### 4. Case 1 (Large Middle Diameter) and Case 2 (Small Middle Diameter), Theorem 2 -/

/-- Case 1 helper: in an annulus `jordanAnnulus (ringCurve ν r₁) (ringCurve ν r₂)` with an edge
`e = (u, v)` of the outer ring `r₂`, there is a bounded triangular face `(a, b, c)` of `G` whose
open triangle lies in `jordanAnnulus` and one of whose sides is `e`. -/
private theorem exists_annulus_face_with_side {k : ℕ} (hk : 1 ≤ k) {ν : Fin k × Fin 3 → ℂ}
    (hE : (nestedTrianglesGraph k).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {uDir : ℂ} (hu_norm : ‖uDir‖ = 1)
    (hu_inj : Function.Injective (fun v : Fin k × Fin 3 ↦ (uDir * ν v).re))
    {r₁ r₂ : Fin k}
    (hstrict : TauCeti.filledHull (ringCurve ν r₁) ⊆ TauCeti.jordanInside (ringCurve ν r₂))
    {s₁ s₂ : Fin 3} (hs : s₁ ≠ s₂) :
    ∃ (a b c : Fin k × Fin 3),
      (nestedTrianglesGraph k).Adj a b ∧ (nestedTrianglesGraph k).Adj b c ∧
      (nestedTrianglesGraph k).Adj c a ∧
      SimpleGraph.cross2D (ν b - ν a) (ν c - ν a) ≠ 0 ∧
      openTriangle (ν a) (ν b) (ν c) ⊆ TauCeti.jordanAnnulus (ringCurve ν r₁) (ringCurve ν r₂) ∧
      (s(a, b) = s((r₂, s₁), (r₂, s₂)) ∨ s(b, c) = s((r₂, s₁), (r₂, s₂)) ∨
        s(c, a) = s((r₂, s₁), (r₂, s₂))) := by
  let G := nestedTrianglesGraph k
  let D : Set ℂ := G.planarDrawingSet ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
  have hmax := isMaximalPlanarGraph_nestedTrianglesGraph k hk
  have hJ1 := isJordanCurve_ringCurve hE r₁
  have hJ2 := isJordanCurve_ringCurve hE r₂
  obtain ⟨hJin2, hJfh2⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE r₂) hJ2
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
  -- Let `s₃` be the third vertex of ring `r₂`, `m` the midpoint of `ν(r₂, s₁)` and `ν(r₂, s₂)`.
  have hex_s3 : ∃ s₃ : Fin 3, s₃ ≠ s₁ ∧ s₃ ≠ s₂ ∧
      openTriangle (ν (r₂, 0)) (ν (r₂, 1)) (ν (r₂, 2)) =
        openTriangle (ν (r₂, s₁)) (ν (r₂, s₂)) (ν (r₂, s₃)) := by
    have hperm : ∀ x y z : ℂ,
        openTriangle x y z = openTriangle y z x ∧ openTriangle x y z = openTriangle y x z := by
      intro x y z; constructor
      · ext w; simp only [mem_openTriangle_iff]
        constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          exact ⟨b, 1 - a - b, hb, by linarith, by linarith, by module⟩
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          exact ⟨1 - a - b, a, by linarith, ha, by linarith, by module⟩
      · ext w; simp only [mem_openTriangle_iff]
        constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          exact ⟨1 - a - b, b, by linarith, hb, by linarith, by module⟩
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          exact ⟨1 - a - b, b, by linarith, hb, by linarith, by module⟩
    fin_cases s₁ <;> fin_cases s₂ <;> try contradiction
    all_goals dsimp only
    · exact ⟨2, by decide, by decide, rfl⟩
    · exact ⟨1, by decide, by decide,
        (hperm _ _ _).1.trans ((hperm _ _ _).1.trans (hperm _ _ _).2)⟩
    · exact ⟨2, by decide, by decide, (hperm _ _ _).2⟩
    · exact ⟨0, by decide, by decide, (hperm _ _ _).1⟩
    · exact ⟨1, by decide, by decide, (hperm _ _ _).1.trans (hperm _ _ _).1⟩
    · exact ⟨0, by decide, by decide, (hperm _ _ _).1.trans (hperm _ _ _).2⟩
  obtain ⟨s₃, hs31, hs32, hot_eq⟩ := hex_s3
  set m : ℂ := (1 / 2 : ℝ) • ν (r₂, s₁) + (1 / 2 : ℝ) • ν (r₂, s₂)
  set dir : ℂ := ν (r₂, s₃) - m
  -- The closed set `Ebad := filledHull (ringCurve ν r₁) ∪ (D \ openSegment (ν(r₂,s₁)) (ν(r₂,s₂)))`
  -- does NOT contain `m`! Wait: construct an open ball `B(m, δ)` disjoint from `filledHull r₁`
  -- and from every vertex and every OTHER edge of `G`!
  have hm_not_fh1 : m ∉ TauCeti.filledHull (ringCurve ν r₁) := by
    intro hmem
    have hm_in2 := hstrict hmem
    have hm_on2 : m ∈ ringCurve ν r₂ := by
      have hm_seg : m ∈ segment ℝ (ν (r₂, s₁)) (ν (r₂, s₂)) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      fin_cases s₁ <;> fin_cases s₂ <;> try contradiction
      · exact Or.inl (Or.inl hm_seg)
      · rw [segment_symm] at hm_seg; exact Or.inr hm_seg
      · rw [segment_symm] at hm_seg; exact Or.inl (Or.inl hm_seg)
      · exact Or.inl (Or.inr hm_seg)
      · exact Or.inr hm_seg
      · rw [segment_symm] at hm_seg; exact Or.inl (Or.inr hm_seg)
    exact (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_left hm_in2 hm_on2
  have hadj_e : G.Adj (r₂, s₁) (r₂, s₂) := nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, hs⟩)
  have hm_ioo : m ∈ _root_.Path.segment (ν (r₂, s₁)) (ν (r₂, s₂)) '' Set.Ioo (0 : unitInterval) 1 :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, by
      simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, m]; norm_num⟩
  let Bad : Set ℂ := TauCeti.filledHull (ringCurve ν r₁) ∪ (Set.range ν) ∪
    ⋃ (e : {e : Sym2 (Fin k × Fin 3) // e ∈ G.edgeSet ∧ e ≠ s((r₂, s₁), (r₂, s₂))}),
      segment ℝ (ν (Quot.out e.1).1) (ν (Quot.out e.1).2)
  have hBad_closed : IsClosed Bad := by
    obtain ⟨_, hJfh1⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE r₁) hJ1
    have hfh1_closed : IsClosed (TauCeti.filledHull (ringCurve ν r₁)) :=
      hJfh1 ▸ (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed
    refine (hfh1_closed.union (Set.finite_range ν).isClosed).union ?_
    exact isClosed_iUnion_of_finite (fun e ↦ by
      rw [← convexHull_pair]; exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed)
  have hm_not_Bad : m ∉ Bad := by
    rintro ((h1 | ⟨w, hw⟩) | h3)
    · exact hm_not_fh1 h1
    · exact hiff.2.2.2.1 hadj_e w (hw ▸ hm_ioo)
    · rw [Set.mem_iUnion] at h3
      rcases h3 with ⟨⟨e, he_mem, he_ne⟩, hm_seg⟩
      set a := (Quot.out e).1
      set b := (Quot.out e).2
      have hab_eq : s(a, b) = e := Quot.out_eq e
      have hab : G.Adj a b := by rwa [← hab_eq] at he_mem
      rw [← _root_.Path.range_segment] at hm_seg
      rcases hm_seg with ⟨t, ht⟩
      by_cases ht0 : t = 0
      · rw [ht0, _root_.Path.source] at ht; exact hiff.2.2.2.1 hadj_e a (ht ▸ hm_ioo)
      · by_cases ht1 : t = 1
        · rw [ht1, _root_.Path.target] at ht; exact hiff.2.2.2.1 hadj_e b (ht ▸ hm_ioo)
        · exact (hiff.2.2.2.2 hadj_e hab (hab_eq ▸ he_ne.symm)).notMem_of_mem_left hm_ioo
            ⟨t, unitInterval_mem_Ioo ht0 ht1, ht⟩
  obtain ⟨δ, hδ_pos, hball_disj⟩ := Metric.isOpen_iff.mp hBad_closed.isOpen_compl m hm_not_Bad
  -- Pick `ε ∈ (0, 1)` so that for ALL `0 < t ≤ ε`, `z(t) := m + t • dir` lies in `ball m δ`,
  -- inside `openTriangle r₂ = jordanInside r₂`, and NOT on edge `e` (hence in `Dᶜ`!).
  have hdir_pos : 0 < ‖dir‖ + 1 := by positivity
  set ε : ℝ := min (1 / 2) (δ / (2 * (‖dir‖ + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hz_good : ∀ t : ℝ, 0 < t → t ≤ ε →
      m + t • dir ∈ Dᶜ ∧
      m + t • dir ∈ TauCeti.jordanAnnulus (ringCurve ν r₁) (ringCurve ν r₂) := by
    intro t ht0 htε
    have ht1 : t < 1 := htε.trans_lt hε_lt1
    have hmem_ball : m + t • dir ∈ Metric.ball m δ := by
      rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0]
      have hε2 : ε ≤ δ / (2 * (‖dir‖ + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right (htε.trans hε2) (norm_nonneg dir)
      have hlt : δ / (2 * (‖dir‖ + 1)) * ‖dir‖ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      exact hmul.trans_lt hlt
    have hnotBad : m + t • dir ∉ Bad := hball_disj hmem_ball
    have hmem_ot : m + t • dir ∈ openTriangle (ν (r₂, 0)) (ν (r₂, 1)) (ν (r₂, 2)) := by
      rw [hot_eq, mem_openTriangle_iff]
      refine ⟨(1 - t) / 2, t, by linarith, ht0, by linarith, ?_⟩
      dsimp only [m, dir]; module
    have hmem_in2 : m + t • dir ∈ TauCeti.jordanInside (ringCurve ν r₂) := hJin2.symm ▸ hmem_ot
    have hnot_fh1 : m + t • dir ∉ TauCeti.filledHull (ringCurve ν r₁) :=
      fun h ↦ hnotBad (Or.inl (Or.inl h))
    have hnot_D : m + t • dir ∉ D := by
      intro hmD
      rw [SimpleGraph.mem_planarDrawingSet_iff] at hmD
      rcases hmD with ⟨w, hw⟩ | ⟨u, v, huv, hz_uv⟩
      · exact hnotBad (Or.inl (Or.inr ⟨w, hw⟩))
      · by_cases heq : s(u, v) = s((r₂, s₁), (r₂, s₂))
        · -- `m + t • dir` lies in `openTriangle r₂`, which is disjoint from `ringCurve ν r₂`!
          rw [_root_.Path.range_segment] at hz_uv
          have hon : m + t • dir ∈ segment ℝ (ν (r₂, s₁)) (ν (r₂, s₂)) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz_uv
            · rwa [segment_symm]
          have hon2 : m + t • dir ∈ ringCurve ν r₂ := by
            fin_cases s₁ <;> fin_cases s₂ <;> try contradiction
            · exact Or.inl (Or.inl hon)
            · rw [segment_symm] at hon; exact Or.inr hon
            · rw [segment_symm] at hon; exact Or.inl (Or.inl hon)
            · exact Or.inl (Or.inr hon)
            · exact Or.inr hon
            · rw [segment_symm] at hon; exact Or.inl (Or.inr hon)
          exact (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_left hmem_in2 hon2
        · apply hnotBad; right
          rw [Set.mem_iUnion]
          refine ⟨⟨s(u, v), huv, heq⟩, ?_⟩
          rw [_root_.Path.range_segment] at hz_uv
          have hq : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
          rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hz_uv
          · rw [h1, h2, segment_symm]; exact hz_uv
    exact ⟨hnot_D, TauCeti.mem_jordanAnnulus_iff.mpr ⟨hmem_in2, hnot_fh1⟩⟩
  -- Let `f` be the face containing `z₀ := m + ε • dir`:
  set z₀ : ℂ := m + ε • dir
  have hz₀_Dc : z₀ ∈ Dᶜ := (hz_good ε hε_pos le_rfl).1
  have hz₀_ann : z₀ ∈ TauCeti.jordanAnnulus (ringCurve ν r₁) (ringCurve ν r₂) :=
    (hz_good ε hε_pos le_rfl).2
  let f : ConnectedComponents ↥Dᶜ := ConnectedComponents.mk ⟨z₀, hz₀_Dc⟩
  have hface_sub : SimpleGraph.faceSet D f ⊆
      TauCeti.jordanAnnulus (ringCurve ν r₁) (ringCurve ν r₂) := by
    rw [SimpleGraph.faceSet_mk hz₀_Dc]
    have hpre : IsPreconnected (connectedComponentIn Dᶜ z₀) := isPreconnected_connectedComponentIn
    have hsub_Dc : connectedComponentIn Dᶜ z₀ ⊆ Dᶜ := connectedComponentIn_subset Dᶜ z₀
    have hrc_sub : ∀ r : Fin k, ringCurve ν r ⊆ D := by
      intro r z hrc
      rw [SimpleGraph.mem_planarDrawingSet_iff]
      rcases hrc with (h | h) | h
      · exact Or.inr ⟨(r, 0), (r, 1), ring_adj_01 r, by rw [_root_.Path.range_segment]; exact h⟩
      · exact Or.inr ⟨(r, 1), (r, 2), ring_adj_12 r, by rw [_root_.Path.range_segment]; exact h⟩
      · exact Or.inr ⟨(r, 2), (r, 0), ring_adj_20 r, by rw [_root_.Path.range_segment]; exact h⟩
    have hdisj2 : Disjoint (connectedComponentIn Dᶜ z₀) (ringCurve ν r₂) :=
      Set.disjoint_left.mpr (fun z hz h2 ↦ hsub_Dc hz (hrc_sub r₂ h2))
    have hdisj1 : Disjoint (connectedComponentIn Dᶜ z₀) (ringCurve ν r₁) :=
      Set.disjoint_left.mpr (fun z hz h1 ↦ hsub_Dc hz (hrc_sub r₁ h1))
    have hz₀_ann' := TauCeti.mem_jordanAnnulus_iff.mp hz₀_ann
    have hin2 : connectedComponentIn Dᶜ z₀ ⊆ TauCeti.jordanInside (ringCurve ν r₂) := by
      rcases hJ2.subset_jordanInside_or_jordanOutside hpre hdisj2 with h | h
      · exact h
      · exact absurd (h (mem_connectedComponentIn hz₀_Dc))
          ((TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hz₀_ann'.1)
    have hout1 : connectedComponentIn Dᶜ z₀ ⊆ TauCeti.jordanOutside (ringCurve ν r₁) := by
      rcases hJ1.subset_jordanInside_or_jordanOutside hpre hdisj1 with h | h
      · exact absurd
          (TauCeti.jordanInside_subset_filledHull _ (h (mem_connectedComponentIn hz₀_Dc)))
          hz₀_ann'.2
      · exact h
    intro z hz
    exact TauCeti.mem_jordanAnnulus_iff.mpr ⟨hin2 hz, (TauCeti.mem_jordanOutside_iff.mp (hout1 hz))⟩
  have hbdd : Bornology.IsBounded (SimpleGraph.faceSet D f) :=
    (hJ2.isBounded_jordanAnnulus (ringCurve ν r₁)).subset hface_sub
  obtain ⟨a, b, c, hab, hbc, hca, hcr_abc, hface_eq⟩ :=
    bounded_face_eq_openTriangle hmax hE hu_norm hu_inj hbdd
  -- Show `m ∈ closure (openTriangle (ν a) (ν b) (ν c))`, hence `m` lies on one of the 3 sides!
  have hseg_in_face : ∀ t : ℝ, 0 < t → t ≤ ε → m + t • dir ∈ openTriangle (ν a) (ν b) (ν c) := by
    intro t ht0 htε
    rw [← hface_eq, SimpleGraph.faceSet_mk hz₀_Dc]
    let γ : _root_.Path z₀ (m + t • dir) := _root_.Path.segment z₀ (m + t • dir)
    have hγ_sub : Set.range γ ⊆ Dᶜ := by
      rintro _ ⟨u, rfl⟩
      simp only [γ, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      have hpt : (1 - (u : ℝ)) • z₀ + (u : ℝ) • (m + t • dir) =
          m + ((1 - (u : ℝ)) * ε + (u : ℝ) * t) • dir := by
        dsimp only [z₀]; rw [smul_add, smul_add, smul_smul, smul_smul]; module
      rw [hpt]
      exact (hz_good _ (by nlinarith [u.2.1, u.2.2]) (by nlinarith [u.2.1, u.2.2])).1
    have hsub := (isPreconnected_range γ.continuous).subset_connectedComponentIn
      γ.source_mem_range hγ_sub
    exact hsub γ.target_mem_range
  have hm_cl : m ∈ convexHull ℝ ({ν a, ν b, ν c} : Set ℂ) := by
    have hcl : m ∈ closure (openTriangle (ν a) (ν b) (ν c)) := by
      rw [Metric.mem_closure_iff]
      intro η hη
      set t : ℝ := min ε (η / (2 * (‖dir‖ + 1)))
      have ht0 : 0 < t := lt_min hε_pos (by positivity)
      refine ⟨m + t • dir, hseg_in_face t ht0 (min_le_left _ _), ?_⟩
      rw [Complex.dist_eq, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0]
      have ht2 : t ≤ η / (2 * (‖dir‖ + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right ht2 (norm_nonneg dir)
      have hlt : η / (2 * (‖dir‖ + 1)) * ‖dir‖ < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      exact hmul.trans_lt hlt
    exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed.closure_subset_iff.mpr
      (openTriangle_subset_convexHull _ _ _) hcl
  have hm_not_ot : m ∉ openTriangle (ν a) (ν b) (ν c) := by
    rw [← hface_eq, SimpleGraph.faceSet_mk hz₀_Dc]
    intro hmD
    have : m ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hmD
    exact this (SimpleGraph.mem_planarDrawingSet_iff.mpr
      (Or.inr ⟨(r₂, s₁), (r₂, s₂), hadj_e, by
        rw [_root_.Path.range_segment]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          rfl⟩⟩))
  have hm_bdry := convexHull_sdiff_openTriangle_subset (ν a) (ν b) (ν c) ⟨hm_cl, hm_not_ot⟩
  have hside_eq : ∀ {x y : Fin k × Fin 3}, G.Adj x y → m ∈ segment ℝ (ν x) (ν y) →
      s(x, y) = s((r₂, s₁), (r₂, s₂)) := by
    intro x y hxy hseg
    by_contra hne
    rw [← _root_.Path.range_segment] at hseg
    rcases hseg with ⟨t, ht⟩
    by_cases ht0 : t = 0
    · rw [ht0, _root_.Path.source] at ht; exact hiff.2.2.2.1 hadj_e x (ht ▸ hm_ioo)
    · by_cases ht1 : t = 1
      · rw [ht1, _root_.Path.target] at ht; exact hiff.2.2.2.1 hadj_e y (ht ▸ hm_ioo)
      · exact (hiff.2.2.2.2 hadj_e hxy (Ne.symm hne)).notMem_of_mem_left hm_ioo
          ⟨t, unitInterval_mem_Ioo ht0 ht1, ht⟩
  refine ⟨a, b, c, hab, hbc, hca, hcr_abc, hface_eq ▸ hface_sub, ?_⟩
  rcases hm_bdry with (h | h) | h
  · exact Or.inl (hside_eq hab h)
  · exact Or.inr (Or.inl (hside_eq hbc h))
  · exact Or.inr (Or.inr (hside_eq hca h))

/-- **Theorem 2 (`thm:nested-ve-res`, `main.tex:133-145`)**:
There exists an absolute constant `C > 0` such that every straight-line planar hyperbolic drawing
of the `3k`-vertex maximal planar nested triangles graph (`k ≥ 2`) has vertex-edge resolution at
most `C / (3k)`. -/
theorem theorem_nested_ve_res :
    ∃ C > 0, ∀ (k : ℕ) (_hk : 2 ≤ k) (p : Fin k × Fin 3 → ℍ),
      IsHyperbolicPlanarDrawing (nestedTrianglesGraph k) p →
      vertexEdgeResolution (nestedTrianglesGraph k) p ≤ C / (3 * (k : ℝ)) := by
  refine ⟨1500000, by norm_num, fun k hk p hD ↦ ?_⟩
  have hmax := isMaximalPlanarGraph_nestedTrianglesGraph k (by omega)
  by_cases hsmall : k < 1200
  · -- For `2 ≤ k < 1200`, any vertex outside the outer triangle lies within hyperbolic distance `5`
    -- of an outer edge, and `5 ≤ 1500000 / (3k)`.
    obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, hnc₀, hencl₀⟩ :=
      exists_outer_triangle_of_maximal_planar hmax hD
    have hex_v : ∃ v : Fin k × Fin 3, v ≠ a₀ ∧ v ≠ b₀ ∧ v ≠ c₀ := by
      by_contra hnone; push Not at hnone
      have hsub : (Finset.univ : Finset (Fin k × Fin 3)) ⊆ {a₀, b₀, c₀} := by
        intro v _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : v = a₀
        · exact Or.inl h1
        · by_cases h2 : v = b₀
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hnone v h1 h2))
      have hle : Fintype.card (Fin k × Fin 3) ≤ ({a₀, b₀, c₀} : Finset _).card := by
        simpa [Finset.card_univ] using Finset.card_le_card hsub
      have h3 : ({a₀, b₀, c₀} : Finset (Fin k × Fin 3)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      simp only [Fintype.card_prod, Fintype.card_fin] at hle; omega
    obtain ⟨v, hva, hvb, hvc⟩ := hex_v
    obtain ⟨I, r, hinc, _⟩ := lemma_inradius hnc₀
    have hclose := exists_two_sides_exp_close_of_mem_triangle hnc₀ hinc (hencl₀ v)
    have hd0 : 0 ≤ dist (p v) I := dist_nonneg
    have hexp_le : 5 * Real.exp (-dist (p v) I) ≤ 5 := by
      have : Real.exp (-dist (p v) I) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hve5 : vertexEdgeResolution (nestedTrianglesGraph k) p ≤ 5 := by
      rcases hclose with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (vertexEdgeResolution_le hab₀ hva hvb).trans (h1.trans hexp_le)
      · exact (vertexEdgeResolution_le hbc₀ hvb hvc).trans (h1.trans hexp_le)
      · exact (vertexEdgeResolution_le hca₀ hvc hva).trans (h1.trans hexp_le)
    have hk_pos : (0 : ℝ) < 3 * (k : ℝ) := by positivity
    have h5le : (5 : ℝ) ≤ 1500000 / (3 * (k : ℝ)) := by
      rw [le_div_iff₀ hk_pos]
      have : (k : ℝ) < 1200 := by exact_mod_cast hsmall
      linarith
    exact hve5.trans h5le
  · push Not at hsmall
    -- For `k ≥ 1200`: obtain `m = (k - 1) / 2 ≥ 599` strictly nested rings `r 0 ⊂ ... ⊂ r (m - 1)`.
    let hE := isHyperbolicPlanarDrawing_iff_parabola.mp hD
    let ν : Fin k × Fin 3 → ℂ := parabolaMap ∘ p
    obtain ⟨a₀, b₀, c₀, r, _, _, _, hcr₀, hencl₀, hr_inj, hnest⟩ :=
      exists_nested_rings (by omega) hE
    let m : ℕ := (k - 1) / 2
    let mid : ℕ := m / 2
    have hmid_ge : 250 ≤ mid := by dsimp [mid, m]; omega
    have hmid_lt : mid < m := by dsimp [mid, m]; omega
    have hL_ge : 250 ≤ m - 1 - mid := by dsimp [mid, m]; omega
    set T : Fin k := r ⟨mid, hmid_lt⟩
    -- Transitivity of strict nesting: for `i < j < m`, `filledHull (ringCurve ν (r i)) ⊆
    -- jordanInside (ringCurve ν (r j))`.
    have hnest_lt : ∀ {i j : ℕ} (hi : i < m) (hj : j < m), i < j →
        TauCeti.filledHull (ringCurve ν (r ⟨i, hi⟩)) ⊆
          TauCeti.jordanInside (ringCurve ν (r ⟨j, hj⟩)) := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ j' ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
        · exact hnest i hj
        · exact (ih (by omega) hlt).trans
            ((TauCeti.jordanInside_subset_filledHull _).trans (hnest j' hj))
    -- Case split on whether the middle triangle `T` has hyperbolic diameter `≥ 1` or `< 1`!
    set diamT : ℝ := max (dist (p (T, 0)) (p (T, 1)))
      (max (dist (p (T, 1)) (p (T, 2))) (dist (p (T, 2)) (p (T, 0))))
    by_cases hdiam : 1 ≤ diamT
    · -- **CASE 1 (`1 ≤ diamT`)**: Each outer annulus `A_j` (`mid ≤ j < m - 1`) encloses `T`,
      -- so ring `r (j + 1)` has an edge of hyperbolic length `≥ 1 / 2`, bounding a face triangle
      -- `Δ_j ⊆ A_j`; these `L = m - 1 - mid ≥ k / 5` triangles are pairwise disjoint inside
      -- `T_out`.
      set L : ℕ := m - 1 - mid
      obtain ⟨uDir, hu_norm, hu_inj⟩ :=
        exists_generic_proj_dir (SimpleGraph.isPlanarDrawing_iff.mp hE).1
      -- Helper: for each `i : Fin L`, ring `r (mid + 1 + i)` has an edge of length `≥ 1 / 2`.
      have hlong_edge : ∀ i : Fin L, ∃ s₁ s₂ : Fin 3, s₁ ≠ s₂ ∧
          (1 / 2 : ℝ) ≤ dist (p (r ⟨mid + 1 + i.val, by omega⟩, s₁))
            (p (r ⟨mid + 1 + i.val, by omega⟩, s₂)) := by
        intro i
        set rOut : Fin k := r ⟨mid + 1 + i.val, by omega⟩
        have hT_sub : ∀ s : Fin 3,
            p (T, s) ∈ triangle (p (rOut, 0)) (p (rOut, 1)) (p (rOut, 2)) := by
          intro s
          have hnc_out : NonCollinearH (p (rOut, 0)) (p (rOut, 1)) (p (rOut, 2)) :=
            nonCollinearH_iff_cross2D_ne_zero.mpr (ring_cross2D_ne hE rOut)
          have hJout := isJordanCurve_ringCurve hE rOut
          obtain ⟨hJin, _⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE rOut) hJout
          have hm_fh : ν (T, s) ∈ TauCeti.filledHull (ringCurve ν T) := by
            apply TauCeti.subset_filledHull
            fin_cases s
            · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
            · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
            · exact Or.inr (left_mem_segment ℝ _ _)
          have hm_ot : parabolaMap (p (T, s)) ∈
              openTriangle (ν (rOut, 0)) (ν (rOut, 1)) (ν (rOut, 2)) :=
            hJin ▸ hnest_lt hmid_lt (by omega) (by omega) hm_fh
          have hm_cv : parabolaMap (p (T, s)) ∈
              parabolaMap '' triangle (p (rOut, 0)) (p (rOut, 1)) (p (rOut, 2)) := by
            rw [parabolaMap_image_triangle hnc_out]
            exact openTriangle_subset_convexHull _ _ _ hm_ot
          rcases hm_cv with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
        set R : ℝ := max (dist (p (rOut, 0)) (p (rOut, 1))) (dist (p (rOut, 0)) (p (rOut, 2)))
        have hnc_out : NonCollinearH (p (rOut, 0)) (p (rOut, 1)) (p (rOut, 2)) :=
          nonCollinearH_iff_cross2D_ne_zero.mpr (ring_cross2D_ne hE rOut)
        have hball := triangle_subset_closedBall (c := p (rOut, 0)) (r := R) hnc_out
          (Metric.mem_closedBall.mpr
            (by rw [dist_self]; exact le_trans dist_nonneg (le_max_left _ _)))
          (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact le_max_left _ _))
          (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact le_max_right _ _))
        have hle2R : ∀ s₁ s₂ : Fin 3, dist (p (T, s₁)) (p (T, s₂)) ≤ 2 * R := fun s₁ s₂ ↦ by
          have h1 : dist (p (T, s₁)) (p (rOut, 0)) ≤ R :=
            Metric.mem_closedBall.mp (hball (hT_sub s₁))
          have h2 : dist (p (T, s₂)) (p (rOut, 0)) ≤ R :=
            Metric.mem_closedBall.mp (hball (hT_sub s₂))
          calc dist (p (T, s₁)) (p (T, s₂))
              ≤ dist (p (T, s₁)) (p (rOut, 0)) + dist (p (rOut, 0)) (p (T, s₂)) :=
                dist_triangle _ _ _
            _ = dist (p (T, s₁)) (p (rOut, 0)) + dist (p (T, s₂)) (p (rOut, 0)) := by
              rw [dist_comm (p (rOut, 0))]
            _ ≤ 2 * R := by linarith
        have hR_ge : (1 / 2 : ℝ) ≤ R := by
          have h01 := hle2R 0 1; have h12 := hle2R 1 2; have h20 := hle2R 2 0
          have : diamT ≤ 2 * R := max_le h01 (max_le h12 h20)
          linarith
        rcases le_max_iff.mp hR_ge with h1 | h2
        · exact ⟨0, 1, by decide, h1⟩
        · exact ⟨0, 2, by decide, h2⟩
      -- Pick a bounded face triangle inside each annulus `i : Fin L` containing that long edge!
      have hface_i : ∀ i : Fin L, ∃ t : (Fin k × Fin 3) × (Fin k × Fin 3) × (Fin k × Fin 3),
          (nestedTrianglesGraph k).Adj t.1 t.2.1 ∧ (nestedTrianglesGraph k).Adj t.2.1 t.2.2 ∧
          (nestedTrianglesGraph k).Adj t.2.2 t.1 ∧
          NonCollinearH (p t.1) (p t.2.1) (p t.2.2) ∧
          openTriangle (ν t.1) (ν t.2.1) (ν t.2.2) ⊆
            TauCeti.jordanAnnulus (ringCurve ν (r ⟨mid + i.val, by omega⟩))
              (ringCurve ν (r ⟨mid + 1 + i.val, by omega⟩)) ∧
          ((1 / 2 : ℝ) ≤ dist (p t.1) (p t.2.1) ∨ (1 / 2 : ℝ) ≤ dist (p t.2.1) (p t.2.2) ∨
            (1 / 2 : ℝ) ≤ dist (p t.2.2) (p t.1)) := by
        intro i
        obtain ⟨s₁, s₂, hs, hlen⟩ := hlong_edge i
        have hst : TauCeti.filledHull (ringCurve ν (r ⟨mid + i.val, by omega⟩)) ⊆
            TauCeti.jordanInside (ringCurve ν (r ⟨mid + 1 + i.val, by omega⟩)) := by
          have hilt : mid + i.val + 1 < m := by have := i.isLt; dsimp only [L] at this; omega
          have h1 := hnest (mid + i.val) hilt
          have heq : (⟨mid + i.val + 1, hilt⟩ : Fin m) = ⟨mid + 1 + i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simpa only [heq] using h1
        obtain ⟨a, b, c, hab, hbc, hca, hcr, hsub, hside⟩ :=
          exists_annulus_face_with_side (by omega) hE hu_norm hu_inj hst hs
        refine ⟨(a, b, c), hab, hbc, hca, nonCollinearH_iff_cross2D_ne_zero.mpr hcr, hsub, ?_⟩
        have hlen_of : ∀ x y : Fin k × Fin 3,
            s(x, y) = s((r ⟨mid + 1 + i.val, by omega⟩, s₁), (r ⟨mid + 1 + i.val, by omega⟩, s₂)) →
            (1 / 2 : ℝ) ≤ dist (p x) (p y) := by
          intro x y heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlen
          · rw [dist_comm]; exact hlen
        rcases hside with h | h | h
        · exact Or.inl (hlen_of a b h)
        · exact Or.inr (Or.inl (hlen_of b c h))
        · exact Or.inr (Or.inr (hlen_of c a h))
      let F : Fin L → (Fin k × Fin 3) × (Fin k × Fin 3) × (Fin k × Fin 3) :=
        fun i ↦ Classical.choose (hface_i i)
      have hF := fun i ↦ Classical.choose_spec (hface_i i)
      -- All `openTriangle (F i)` lie in `convexHull {ν a₀, ν b₀, ν c₀}` and are pairwise disjoint!
      have hnc₀ : NonCollinearH (p a₀) (p b₀) (p c₀) :=
        nonCollinearH_iff_cross2D_ne_zero.mpr hcr₀
      have hF_sub0 : ∀ i : Fin L, openTriangle (ν (F i).1) (ν (F i).2.1) (ν (F i).2.2) ⊆
          convexHull ℝ ({ν a₀, ν b₀, ν c₀} : Set ℂ) := fun i z hz ↦
        convexHull_min (by
            rintro w (rfl | rfl | rfl)
            · exact hencl₀ (F i).1
            · exact hencl₀ (F i).2.1
            · exact hencl₀ (F i).2.2) (convex_convexHull ℝ _)
          (openTriangle_subset_convexHull _ _ _ hz)
      have hF_disj : Pairwise fun i j : Fin L ↦
          Disjoint (openTriangle (ν (F i).1) (ν (F i).2.1) (ν (F i).2.2))
            (openTriangle (ν (F j).1) (ν (F j).2.1) (ν (F j).2.2)) := by
        intro i j hij
        have hmono : ∀ a b : Fin L, a.val < b.val →
            Disjoint (TauCeti.jordanAnnulus (ringCurve ν (r ⟨mid + a.val, by omega⟩))
                (ringCurve ν (r ⟨mid + 1 + a.val, by omega⟩)))
              (TauCeti.jordanAnnulus (ringCurve ν (r ⟨mid + b.val, by omega⟩))
                (ringCurve ν (r ⟨mid + 1 + b.val, by omega⟩))) := by
          intro a b hab
          rw [Set.disjoint_left]
          intro z hza hzb
          have hsub_fh : TauCeti.jordanInside (ringCurve ν (r ⟨mid + 1 + a.val, by omega⟩)) ⊆
              TauCeti.filledHull (ringCurve ν (r ⟨mid + b.val, by omega⟩)) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with h1 | hlt
            · have heq : (⟨mid + 1 + a.val, by omega⟩ : Fin m) = ⟨mid + b.val, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [heq]; exact TauCeti.jordanInside_subset_filledHull _
            · exact (TauCeti.jordanInside_subset_filledHull _).trans
                ((hnest_lt (by omega) (by omega) (by omega)).trans
                  (TauCeti.jordanInside_subset_filledHull _))
          exact (TauCeti.mem_jordanAnnulus_iff.mp hzb).2
            (hsub_fh (TauCeti.mem_jordanAnnulus_iff.mp hza).1)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact Disjoint.mono (hF i).2.2.2.2.1 (hF j).2.2.2.2.1 (hmono i j hlt)
        · exact (Disjoint.mono (hF j).2.2.2.2.1 (hF i).2.2.2.2.1 (hmono j i hgt)).symm
      have hsum := sum_volume_triangles_le_of_pairwise_disjoint hnc₀
        (T := fun i : Fin L ↦ (p (F i).1, p (F i).2.1, p (F i).2.2))
        (fun i ↦ (hF i).2.2.2.1) hF_sub0 hF_disj
      have hlt_pi := lemma_max_triangle_area_lt hnc₀
      -- Pigeonhole: some `i : Fin L` has area `< π / L`!
      have hL_pos : 0 < L := by dsimp [L]; omega
      have hex_small : ∃ i : Fin L,
          (volume (triangle (p (F i).1) (p (F i).2.1) (p (F i).2.2))).toReal ≤ π / (L : ℝ) := by
        by_contra hnone; push Not at hnone
        have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩
        have hgt := Finset.sum_lt_sum_of_nonempty hne (fun i _ ↦ hnone i)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hL_pos.ne')] at hgt
        linarith
      obtain ⟨i, harea_i⟩ := hex_small
      -- Apply `triangle_area_ge_base_mul_height` to the longest side of `F i` (which has length `≥
      -- 1/2`)!
      obtain ⟨hab, hbc, hca, hnc, _, hlong⟩ := hF i
      have hbound_of : ∀ {X Y Z : Fin k × Fin 3},
          (nestedTrianglesGraph k).Adj X Y → (nestedTrianglesGraph k).Adj Y Z →
          (nestedTrianglesGraph k).Adj Z X → NonCollinearH (p X) (p Y) (p Z) →
          (volume (triangle (p X) (p Y) (p Z))).toReal ≤ π / (L : ℝ) →
          dist (p X) (p Y) ≤ dist (p Y) (p Z) → dist (p X) (p Z) ≤ dist (p Y) (p Z) →
          (1 / 2 : ℝ) ≤ dist (p Y) (p Z) →
          vertexEdgeResolution (nestedTrianglesGraph k) p ≤ 1500000 / (3 * (k : ℝ)) := by
        intro X Y Z hXY hYZ hZX hnc' hvol h1 h2 hbase
        have hbh := triangle_area_ge_base_mul_height hnc' h1 h2
        have hmin_base : (1 / 2 : ℝ) ≤ min 1 (dist (p Y) (p Z)) := le_min (by norm_num) hbase
        have hL_real : (250 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
        have harea_lt : π / (L : ℝ) < 1 / 64 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [Real.pi_lt_d2]
        have hmin_h : min 1 (Metric.infDist (p X) (geodesicSegment (p Y) (p Z))) =
            Metric.infDist (p X) (geodesicSegment (p Y) (p Z)) := by
          apply min_eq_right
          by_contra hgt; push Not at hgt
          rw [min_eq_left hgt.le] at hbh
          have h0 : 0 ≤ min 1 (dist (p Y) (p Z)) := le_min zero_le_one dist_nonneg
          linarith
        rw [hmin_h] at hbh
        have hinf_le : Metric.infDist (p X) (geodesicSegment (p Y) (p Z)) ≤ 64 * π / (L : ℝ) := by
          have hmul : (1 / 64 : ℝ) * Metric.infDist (p X) (geodesicSegment (p Y) (p Z)) ≤
              π / (L : ℝ) := by
            have h0 : 0 ≤ Metric.infDist (p X) (geodesicSegment (p Y) (p Z)) :=
              Metric.infDist_nonneg
            nlinarith
          have : Metric.infDist (p X) (geodesicSegment (p Y) (p Z)) ≤ 64 * (π / (L : ℝ)) := by
            linarith
          rwa [← mul_div_assoc] at this
        have hve : vertexEdgeResolution (nestedTrianglesGraph k) p ≤
            Metric.infDist (p X) (geodesicSegment (p Y) (p Z)) :=
          vertexEdgeResolution_le hYZ hXY.ne hZX.ne.symm
        have hL_vs_k : (k : ℝ) ≤ 5 * (L : ℝ) := by
          have : k ≤ 5 * L := by dsimp [L, mid, m]; omega
          exact_mod_cast this
        have hfinal : 64 * π / (L : ℝ) ≤ 1500000 / (3 * (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_lt_d2]
        exact hve.trans (hinf_le.trans hfinal)
      -- Rotate `(F i)` so its longest side is the 2nd–3rd vertices!
      set a := (F i).1; set b := (F i).2.1; set c := (F i).2.2
      have hmax_ge : (1 / 2 : ℝ) ≤
          max (dist (p a) (p b)) (max (dist (p b) (p c)) (dist (p c) (p a))) := by
        rcases hlong with h | h | h
        · exact h.trans (le_max_left _ _)
        · exact h.trans (le_trans (le_max_left _ _) (le_max_right _ _))
        · exact h.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      by_cases h1 : dist (p a) (p b) ≤ dist (p b) (p c) ∧ dist (p a) (p c) ≤ dist (p b) (p c)
      · have hbc_ge : (1 / 2 : ℝ) ≤ dist (p b) (p c) := by
          rw [dist_comm (p c) (p a)] at hmax_ge
          exact hmax_ge.trans (max_le h1.1 (max_le le_rfl h1.2))
        exact hbound_of hab hbc hca hnc harea_i h1.1 h1.2 hbc_ge
      · by_cases h2 : dist (p b) (p c) ≤ dist (p c) (p a) ∧ dist (p b) (p a) ≤ dist (p c) (p a)
        · have hca_ge : (1 / 2 : ℝ) ≤ dist (p c) (p a) := by
            rw [dist_comm (p b) (p a)] at h2
            exact hmax_ge.trans (max_le h2.2 (max_le h2.1 le_rfl))
          rw [← triangle_rotate] at harea_i
          exact hbound_of hbc hca hab hnc.rotate harea_i h2.1 h2.2 hca_ge
        · have h3a : dist (p c) (p a) ≤ dist (p a) (p b) := by
            rw [dist_comm (p a) (p c)] at h1; rw [dist_comm (p b) (p a)] at h2
            by_contra hlt; push Not at hlt
            rcases not_and_or.mp h1 with h1a | h1b <;> rcases not_and_or.mp h2 with h2a | h2b <;>
              (push Not at *; linarith)
          have h3b : dist (p c) (p b) ≤ dist (p a) (p b) := by
            rw [dist_comm (p c) (p b)]
            rw [dist_comm (p a) (p c)] at h1; rw [dist_comm (p b) (p a)] at h2
            by_contra hlt; push Not at hlt
            rcases not_and_or.mp h1 with h1a | h1b <;> rcases not_and_or.mp h2 with h2a | h2b <;>
              (push Not at *; linarith)
          have hab_ge : (1 / 2 : ℝ) ≤ dist (p a) (p b) := by
            rw [dist_comm (p c) (p b)] at h3b
            exact hmax_ge.trans (max_le le_rfl (max_le h3b h3a))
          rw [← triangle_rotate, ← triangle_rotate] at harea_i
          exact hbound_of hca hab hbc hnc.rotate.rotate harea_i h3a h3b hab_ge
    · -- **CASE 2 (`diamT < 1`)**: Normalize `p (T, 0) ↦ I` via `PSL(2, ℝ)`.
      -- Then `triangle T ⊆ closedBall I 1`, and the `mid + 1` strictly nested inner Euclidean
      -- triangles have strictly increasing max-`Re` coordinates inside a bounded interval of
      -- length `≤ 200`; pigeonhole + horizontal exit ray yields a vertex of ring `r t` at
      -- distance `≤ O(1 / k)` from an edge of ring `r (t + 1)`!
      push Not at hdiam
      -- Move `p (T, 0)` to `UpperHalfPlane.I` by an isometry `g : PSL(2, ℝ)`!
      let g : PSL(2, ℝ) := (geodesicBetween (p (T, 0)) (p (T, 1)))⁻¹
      let p' : Fin k × Fin 3 → ℍ := fun v ↦ g • p v
      have hp'T0 : p' (T, 0) = UpperHalfPlane.I := by
        dsimp only [p', g]
        have h0 : geodesicBetween (p (T, 0)) (p (T, 1)) • UpperHalfPlane.I = p (T, 0) := by
          simpa [geodesicLine_zero] using geodesicLine_geodesicBetween_zero (p (T, 0)) (p (T, 1))
        conv_lhs => arg 2; rw [← h0]
        exact inv_smul_smul _ _
      have hD' : IsHyperbolicPlanarDrawing (nestedTrianglesGraph k) p' :=
        IsHyperbolicPlanarDrawing.smul hD g
      rw [← vertexEdgeResolution_smul (nestedTrianglesGraph k) p g]
      change vertexEdgeResolution (nestedTrianglesGraph k) p' ≤ 1500000 / (3 * (k : ℝ))
      let ν' : Fin k × Fin 3 → ℂ := parabolaMap ∘ p'
      have hE' := isHyperbolicPlanarDrawing_iff_parabola.mp hD'
      -- Repeat `exists_nested_rings`? Even simpler: `p' (T, s) ∈ closedBall I 1` AND nesting
      -- is preserved by `parabolaMap (g • z)` — OR just re-extract `r'` directly on `p'`!
      -- Wait: `g` preserves `dist`, so `diam(r' mid)` for `p'` might differ if `r'` changes;
      -- instead we ALREADY have `r` on `p`, and `isHyperbolicPlanarDrawing` means `p (r t, s) ∈
      -- triangle (p (r (t+1), ...))`
      -- which IS `PSL(2, ℝ)`-invariant (`smul_triangle`)!!
      have hT_ball : triangle (p' (T, 0)) (p' (T, 1)) (p' (T, 2)) ⊆
          Metric.closedBall UpperHalfPlane.I 1 := by
        have hncT : NonCollinearH (p' (T, 0)) (p' (T, 1)) (p' (T, 2)) :=
          nonCollinearH_iff_cross2D_ne_zero.mpr (ring_cross2D_ne hE' T)
        have h0 : p' (T, 0) ∈ Metric.closedBall UpperHalfPlane.I 1 := by
          rw [hp'T0, Metric.mem_closedBall, dist_self]; norm_num
        have h1 : p' (T, 1) ∈ Metric.closedBall UpperHalfPlane.I 1 := by
          rw [Metric.mem_closedBall, ← hp'T0, dist_comm]
          have : dist (p' (T, 0)) (p' (T, 1)) = dist (p (T, 0)) (p (T, 1)) :=
            (isometry_smul ℍ g).dist_eq _ _
          rw [this]; exact (lt_of_le_of_lt (le_max_left _ _) hdiam).le
        have h2 : p' (T, 2) ∈ Metric.closedBall UpperHalfPlane.I 1 := by
          rw [Metric.mem_closedBall, ← hp'T0]
          have : dist (p' (T, 2)) (p' (T, 0)) = dist (p (T, 2)) (p (T, 0)) :=
            (isometry_smul ℍ g).dist_eq _ _
          rw [this]
          exact (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hdiam).le
        exact triangle_subset_closedBall hncT h0 h1 h2
      -- Transport nesting of `r 0 ⊂ ... ⊂ r mid` from `p` to `p' = g • p` via `triangle`!
      have hnest'_ot : ∀ {t : ℕ} (ht : t < mid), ∀ s : Fin 3,
          ν' (r ⟨t, by omega⟩, s) ∈
            openTriangle (ν' (r ⟨t + 1, by omega⟩, 0)) (ν' (r ⟨t + 1, by omega⟩, 1))
              (ν' (r ⟨t + 1, by omega⟩, 2)) := by
        intro t ht s
        set r₁ := r ⟨t, by omega⟩; set r₂ := r ⟨t + 1, by omega⟩
        have hnc₂ : NonCollinearH (p (r₂, 0)) (p (r₂, 1)) (p (r₂, 2)) :=
          nonCollinearH_iff_cross2D_ne_zero.mpr (ring_cross2D_ne hE r₂)
        have hnc₂' : NonCollinearH (p' (r₂, 0)) (p' (r₂, 1)) (p' (r₂, 2)) :=
          nonCollinearH_iff_cross2D_ne_zero.mpr (ring_cross2D_ne hE' r₂)
        have hJ₂ := isJordanCurve_ringCurve hE r₂
        obtain ⟨hJin₂, _⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE r₂) hJ₂
        have hm_fh : ν (r₁, s) ∈ TauCeti.filledHull (ringCurve ν r₁) := by
          apply TauCeti.subset_filledHull
          fin_cases s
          · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
          · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
          · exact Or.inr (left_mem_segment ℝ _ _)
        have hm_ot : ν (r₁, s) ∈ openTriangle (ν (r₂, 0)) (ν (r₂, 1)) (ν (r₂, 2)) :=
          hJin₂ ▸ hnest t (by omega) hm_fh
        have hm_tri : p (r₁, s) ∈ triangle (p (r₂, 0)) (p (r₂, 1)) (p (r₂, 2)) := by
          have h1 : parabolaMap (p (r₁, s)) ∈
              parabolaMap '' triangle (p (r₂, 0)) (p (r₂, 1)) (p (r₂, 2)) := by
            rw [parabolaMap_image_triangle hnc₂]
            exact openTriangle_subset_convexHull _ _ _ hm_ot
          rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
        have hm_tri' : p' (r₁, s) ∈ triangle (p' (r₂, 0)) (p' (r₂, 1)) (p' (r₂, 2)) := by
          change g • p (r₁, s) ∈ triangle (g • p (r₂, 0)) (g • p (r₂, 1)) (g • p (r₂, 2))
          rw [← smul_triangle g hnc₂.ne_ab hnc₂.ne_bc hnc₂.ne_ac.symm]
          exact ⟨p (r₁, s), hm_tri, rfl⟩
        have hm_cv' : ν' (r₁, s) ∈ convexHull ℝ ({ν' (r₂, 0), ν' (r₂, 1), ν' (r₂, 2)} : Set ℂ) := by
          dsimp only [ν', Function.comp_apply]
          rw [← parabolaMap_image_triangle hnc₂']
          exact ⟨p' (r₁, s), hm_tri', rfl⟩
        -- And `ν' (r₁, s)` cannot lie on the boundary `ringCurve ν' r₂` because `hE'` is planar!
        by_contra hnot_ot
        have hbdry := convexHull_sdiff_openTriangle_subset (ν' (r₂, 0)) (ν' (r₂, 1)) (ν' (r₂, 2))
          ⟨hm_cv', hnot_ot⟩
        have hiff' := SimpleGraph.isPlanarDrawing_iff.mp hE'
        have hne_r : r₁ ≠ r₂ := hr_inj.ne (by simp [Fin.ext_iff])
        have hnot_seg : ∀ a b : Fin k × Fin 3, (nestedTrianglesGraph k).Adj a b →
            a.1 = r₂ → b.1 = r₂ → ν' (r₁, s) ∉ segment ℝ (ν' a) (ν' b) := by
          intro a b hab har hbr hseg
          rw [← _root_.Path.range_segment] at hseg
          rcases hseg with ⟨u, hu⟩
          by_cases hu0 : u = 0
          · rw [hu0, _root_.Path.source] at hu
            exact hne_r ((congrArg Prod.fst (hiff'.1 hu)).symm.trans har)
          · by_cases hu1 : u = 1
            · rw [hu1, _root_.Path.target] at hu
              exact hne_r ((congrArg Prod.fst (hiff'.1 hu)).symm.trans hbr)
            · exact hiff'.2.2.2.1 hab (r₁, s) ⟨u, unitInterval_mem_Ioo hu0 hu1, hu⟩
        rcases hbdry with (h | h) | h
        · exact hnot_seg (r₂, 0) (r₂, 1) (ring_adj_01 r₂) rfl rfl h
        · exact hnot_seg (r₂, 1) (r₂, 2) (ring_adj_12 r₂) rfl rfl h
        · exact hnot_seg (r₂, 2) (r₂, 0) (ring_adj_20 r₂) rfl rfl h
      -- All rings `r 0, …, r mid` lie in `triangle (p' (T, 0..2)) ⊆ closedBall I 1`!
      have hring_ball : ∀ {t : ℕ} (ht : t ≤ mid) (s : Fin 3),
          p' (r ⟨t, by omega⟩, s) ∈ Metric.closedBall UpperHalfPlane.I 1 := by
        intro t ht s
        apply hT_ball
        rcases eq_or_lt_of_le ht with rfl | hlt
        · fin_cases s
          · exact left_mem_triangle _ _ _
          · rw [← triangle_rotate]; exact left_mem_triangle _ _ _
          · rw [← triangle_rotate, ← triangle_rotate]; exact left_mem_triangle _ _ _
        · have hncT : NonCollinearH (p (T, 0)) (p (T, 1)) (p (T, 2)) :=
            nonCollinearH_iff_cross2D_ne_zero.mpr (ring_cross2D_ne hE T)
          have hJT := isJordanCurve_ringCurve hE T
          obtain ⟨hJinT, _⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE T) hJT
          have hm_fh : ν (r ⟨t, by omega⟩, s) ∈ TauCeti.filledHull (ringCurve ν (r ⟨t,
            by omega⟩)) := by
            apply TauCeti.subset_filledHull
            fin_cases s
            · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
            · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
            · exact Or.inr (left_mem_segment ℝ _ _)
          have hm_ot := hJinT ▸ hnest_lt (by omega) hmid_lt hlt hm_fh
          have hm_tri : p (r ⟨t, by omega⟩, s) ∈ triangle (p (T, 0)) (p (T, 1)) (p (T, 2)) := by
            have h1 : parabolaMap (p (r ⟨t, by omega⟩, s)) ∈
                parabolaMap '' triangle (p (T, 0)) (p (T, 1)) (p (T, 2)) := by
              rw [parabolaMap_image_triangle hncT]; exact openTriangle_subset_convexHull _ _ _ hm_ot
            rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
          change g • p (r ⟨t, by omega⟩, s) ∈ triangle (g • p (T, 0)) (g • p (T, 1)) (g • p (T, 2))
          rw [← smul_triangle g hncT.ne_ab hncT.ne_bc hncT.ne_ac.symm]
          exact ⟨p (r ⟨t, by omega⟩, s), hm_tri, rfl⟩
      -- Define `M(t) := max_{s : Fin 3} (ν' (r t, s)).re` for `t : Fin (mid + 1)`!
      let M : Fin (mid + 1) → ℝ := fun t ↦
        max (ν' (r ⟨t.val, by omega⟩, 0)).re
          (max (ν' (r ⟨t.val, by omega⟩, 1)).re (ν' (r ⟨t.val, by omega⟩, 2)).re)
      -- `M` is strictly increasing!
      have hM_lt : ∀ t : Fin mid, M ⟨t.val, by omega⟩ < M ⟨t.val + 1, by omega⟩ := by
        intro t
        set r₁ := r ⟨t.val, by omega⟩; set r₂ := r ⟨t.val + 1, by omega⟩
        have hstep : ∀ s : Fin 3, (ν' (r₁, s)).re < M ⟨t.val + 1, by omega⟩ := by
          intro s
          rcases mem_openTriangle_iff.mp (hnest'_ot t.isLt s) with
            ⟨a, b, ha, hb, hab, hcomb⟩
          have hre := congrArg Complex.re hcomb
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] at hre
          have hle0 : (ν' (r₂, 0)).re ≤ M ⟨t.val + 1, by omega⟩ := le_max_left _ _
          have hle1 : (ν' (r₂, 1)).re ≤ M ⟨t.val + 1, by omega⟩ :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hle2 : (ν' (r₂, 2)).re ≤ M ⟨t.val + 1, by omega⟩ :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          -- Not all three `.re` can equal `M (t+1)`, else `cross2D = 0`!
          have hnot_all : ¬((ν' (r₂, 0)).re = M ⟨t.val + 1, by omega⟩ ∧
              (ν' (r₂, 1)).re = M ⟨t.val + 1, by omega⟩ ∧
              (ν' (r₂, 2)).re = M ⟨t.val + 1, by omega⟩) := by
            rintro ⟨e0, e1, e2⟩
            apply ring_cross2D_ne hE' r₂
            change SimpleGraph.cross2D (ν' (r₂, 1) - ν' (r₂, 0)) (ν' (r₂, 2) - ν' (r₂, 0)) = 0
            simp only [SimpleGraph.cross2D_def, Complex.sub_re, e0, e1, e2, sub_self, zero_mul,
              mul_zero]
          by_contra hge; push Not at hge
          have heq0 : (ν' (r₂, 0)).re = M ⟨t.val + 1, by omega⟩ := by nlinarith
          have heq1 : (ν' (r₂, 1)).re = M ⟨t.val + 1, by omega⟩ := by nlinarith
          have heq2 : (ν' (r₂, 2)).re = M ⟨t.val + 1, by omega⟩ := by nlinarith
          exact hnot_all ⟨heq0, heq1, heq2⟩
        exact max_lt (hstep 0) (max_lt (hstep 1) (hstep 2))
      -- Bound `M mid - M 0 ≤ 200` using `dist_parabolaMap_le_of_mem_closedBall_I`!
      have hM_bound : M ⟨mid, by omega⟩ - M ⟨0, by omega⟩ ≤ 200 := by
        have hre_bound : ∀ {t : ℕ} (ht : t ≤ mid) (s : Fin 3),
            |(ν' (r ⟨t, by omega⟩, s)).re - (parabolaMap UpperHalfPlane.I).re| ≤ 100 := by
          intro t ht s
          have hd := dist_parabolaMap_le_of_mem_closedBall_I (hring_ball ht s)
            (Metric.mem_closedBall_self (by norm_num))
          have h1 : dist (p' (r ⟨t, by omega⟩, s)) UpperHalfPlane.I ≤ 1 :=
            Metric.mem_closedBall.mp (hring_ball ht s)
          have h2 : |(ν' (r ⟨t, by omega⟩, s)).re - (parabolaMap UpperHalfPlane.I).re| ≤
              dist (p' (r ⟨t, by omega⟩, s)).parabolaMap (parabolaMap UpperHalfPlane.I) := by
            dsimp only [ν', Function.comp_apply]
            rw [Complex.dist_eq, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
          linarith
        have hM_up : M ⟨mid, by omega⟩ ≤ (parabolaMap UpperHalfPlane.I).re + 100 :=
          max_le (by linarith [(abs_le.mp (hre_bound le_rfl 0)).2])
            (max_le (by linarith [(abs_le.mp (hre_bound le_rfl 1)).2])
              (by linarith [(abs_le.mp (hre_bound le_rfl 2)).2]))
        have hM_lo : (parabolaMap UpperHalfPlane.I).re - 100 ≤ M ⟨0, by omega⟩ :=
          le_trans (by linarith [(abs_le.mp (hre_bound (Nat.zero_le _) 0)).1]) (le_max_left _ _)
        linarith
      -- Pigeonhole via telescoping sum: some `t : Fin mid` has `M (t + 1) - M t ≤ 200 / mid`!
      have hmid_pos : 0 < mid := by omega
      have hex_gap : ∃ t : Fin mid,
          M ⟨t.val + 1, by omega⟩ - M ⟨t.val, by omega⟩ ≤ 200 / (mid : ℝ) := by
        by_contra hnone; push Not at hnone
        have hne : (Finset.univ : Finset (Fin mid)).Nonempty := ⟨⟨0, hmid_pos⟩, Finset.mem_univ _⟩
        have hgt := Finset.sum_lt_sum_of_nonempty hne (fun t _ ↦ hnone t)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hmid_pos.ne')] at hgt
        have htele : ∑ t : Fin mid, (M ⟨t.val + 1, by omega⟩ - M ⟨t.val, by omega⟩) =
            M ⟨mid, by omega⟩ - M ⟨0, by omega⟩ := by
          have haux : ∀ (n : ℕ) (hn : n ≤ mid),
              ∑ t : Fin n, (M ⟨t.val + 1, by omega⟩ - M ⟨t.val, by omega⟩) =
                M ⟨n, by omega⟩ - M ⟨0, by omega⟩ := by
            intro n; induction n with
            | zero => intro _; simp
            | succ n' ih =>
              intro hn'
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [ih (by omega)]; ring
          exact haux mid le_rfl
        linarith
      obtain ⟨t, hgap⟩ := hex_gap
      set r₁ := r ⟨t.val, by omega⟩; set r₂ := r ⟨t.val + 1, by omega⟩
      -- Pick `s₀ : Fin 3` realizing `M t = (ν' (r₁, s₀)).re`!
      have hex_s0 : ∃ s₀ : Fin 3, (ν' (r₁, s₀)).re = M ⟨t.val, by omega⟩ := by
        rcases max_choice (ν' (r₁, 0)).re
            (max (ν' (r₁, 1)).re (ν' (r₁, 2)).re) with h0 | h12
        · exact ⟨0, h0.symm⟩
        · rcases max_choice (ν' (r₁, 1)).re (ν' (r₁, 2)).re with h1 | h2
          · exact ⟨1, (h12.trans h1).symm⟩
          · exact ⟨2, (h12.trans h2).symm⟩
      obtain ⟨s₀, hs₀⟩ := hex_s0
      -- Exit point of horizontal ray `τ ↦ ν' (r₁, s₀) + τ • (1 : ℂ)` from `K₂ := convexHull r₂`:
      let K₂ : Set ℂ := convexHull ℝ ({ν' (r₂, 0), ν' (r₂, 1), ν' (r₂, 2)} : Set ℂ)
      let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ ν' (r₁, s₀) + (τ : ℂ) ∈ K₂}
      have hS_ne : S.Nonempty := ⟨0, le_rfl, by
        simpa using openTriangle_subset_convexHull _ _ _ (hnest'_ot t.isLt s₀)⟩
      have hS_bdd : BddAbove S := by
        refine ⟨M ⟨t.val + 1, by omega⟩ - M ⟨t.val, by omega⟩, fun τ ⟨_, hτ⟩ ↦ ?_⟩
        rw [mem_convexHull_triple_iff] at hτ
        rcases hτ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hcomb⟩
        have hre := congrArg Complex.re hcomb
        simp only [Complex.add_re, Complex.ofReal_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero] at hre
        have hle0 : (ν' (r₂, 0)).re ≤ M ⟨t.val + 1, by omega⟩ := le_max_left _ _
        have hle1 : (ν' (r₂, 1)).re ≤ M ⟨t.val + 1, by omega⟩ :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have hle2 : (ν' (r₂, 2)).re ≤ M ⟨t.val + 1, by omega⟩ :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h0' := mul_le_mul_of_nonneg_left hle0 hw₀
        have h1' := mul_le_mul_of_nonneg_left hle1 hw₁
        have h2' := mul_le_mul_of_nonneg_left hle2 hw₂
        have hsumM : w₀ * M ⟨t.val + 1, by omega⟩ + w₁ * M ⟨t.val + 1, by omega⟩ +
            w₂ * M ⟨t.val + 1, by omega⟩ = M ⟨t.val + 1, by omega⟩ := by
          rw [← add_mul, ← add_mul, hwsum, one_mul]
        rw [hs₀] at hre; linarith
      set τ₀ : ℝ := sSup S
      have hτ₀_le : τ₀ ≤ M ⟨t.val + 1, by omega⟩ - M ⟨t.val, by omega⟩ :=
        csSup_le hS_ne (fun τ hτ ↦ by
          have hτ2 := hτ.2
          rw [mem_convexHull_triple_iff] at hτ2
          rcases hτ2 with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hcomb⟩
          have hre := congrArg Complex.re hcomb
          simp only [Complex.add_re, Complex.ofReal_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_im, zero_mul, sub_zero] at hre
          have hle0 : (ν' (r₂, 0)).re ≤ M ⟨t.val + 1, by omega⟩ := le_max_left _ _
          have hle1 : (ν' (r₂, 1)).re ≤ M ⟨t.val + 1, by omega⟩ :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hle2 : (ν' (r₂, 2)).re ≤ M ⟨t.val + 1, by omega⟩ :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have h0' := mul_le_mul_of_nonneg_left hle0 hw₀
          have h1' := mul_le_mul_of_nonneg_left hle1 hw₁
          have h2' := mul_le_mul_of_nonneg_left hle2 hw₂
          have hsumM : w₀ * M ⟨t.val + 1, by omega⟩ + w₁ * M ⟨t.val + 1, by omega⟩ +
              w₂ * M ⟨t.val + 1, by omega⟩ = M ⟨t.val + 1, by omega⟩ := by
            rw [← add_mul, ← add_mul, hwsum, one_mul]
          rw [hs₀] at hre; linarith)
      have hτ₀_nonneg : 0 ≤ τ₀ := le_csSup hS_bdd hS_ne.some_mem |> le_trans hS_ne.some_mem.1
      have hS_closed : IsClosed S :=
        isClosed_Ici.inter ((Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed.preimage
          (continuous_const.add Complex.continuous_ofReal))
      have hτ₀_mem : τ₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      set q : ℂ := ν' (r₁, s₀) + (τ₀ : ℂ)
      have hq_not_ot : q ∉ openTriangle (ν' (r₂, 0)) (ν' (r₂, 1)) (ν' (r₂, 2)) := by
        intro hq_ot
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
          (isOpen_openTriangle (ring_cross2D_ne hE' r₂)) q hq_ot
        have hmem_plus : τ₀ + δ / 2 ∈ S := by
          refine ⟨by linarith, openTriangle_subset_convexHull _ _ _ (hball ?_)⟩
          rw [Metric.mem_ball, Complex.dist_eq]
          have hd : ν' (r₁, s₀) + ((τ₀ + δ / 2 : ℝ) : ℂ) - q = ((δ / 2 : ℝ) : ℂ) := by
            dsimp only [q]; push_cast; ring
          rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
        linarith [le_csSup hS_bdd hmem_plus]
      have hq_bdry := convexHull_sdiff_openTriangle_subset (ν' (r₂, 0)) (ν' (r₂, 1)) (ν' (r₂, 2))
        ⟨hτ₀_mem.2, hq_not_ot⟩
      have hq_dist : dist (ν' (r₁, s₀)) q ≤ 200 / (mid : ℝ) := by
        rw [Complex.dist_eq]
        have hd : ν' (r₁, s₀) - q = -((τ₀ : ℝ) : ℂ) := by dsimp only [q]; ring
        rw [hd, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ₀_nonneg]
        exact hτ₀_le.trans hgap
      -- Convert `q ∈ segment (ν' (r₂, a)) (ν' (r₂, b))` back to `ℍ` via `parabolaMap`!
      have hfinish_side : ∀ a b : Fin 3, a ≠ b → q ∈ segment ℝ (ν' (r₂, a)) (ν' (r₂, b)) →
          vertexEdgeResolution (nestedTrianglesGraph k) p' ≤ 1500000 / (3 * (k : ℝ)) := by
        intro a b hab hq_seg
        dsimp only [ν', Function.comp_apply] at hq_seg
        rw [← parabolaMap_image_geodesicSegment (p' (r₂, a)) (p' (r₂, b))] at hq_seg
        rcases hq_seg with ⟨qH, hqH_seg, hqH_eq⟩
        have hqH_ball : qH ∈ Metric.closedBall UpperHalfPlane.I 1 :=
          geodesicSegment_subset_closedBall
            (hring_ball (t := t.val + 1) (by omega) a)
            (hring_ball (t := t.val + 1) (by omega) b) hqH_seg
        have hdistH : dist (p' (r₁, s₀)) qH ≤ 100 * (200 / (mid : ℝ)) := by
          have hlip := dist_le_mul_dist_parabolaMap_of_mem_closedBall_I
            (hring_ball (t := t.val) (by omega) s₀) hqH_ball
          rw [hqH_eq] at hlip
          exact hlip.trans (mul_le_mul_of_nonneg_left hq_dist (by norm_num))
        have hne_r : r₁ ≠ r₂ := hr_inj.ne (by simp [Fin.ext_iff])
        have hve := vertexEdgeResolution_le (G := nestedTrianglesGraph k) (f := p')
          (u := (r₂, a)) (v := (r₂, b)) (w := (r₁, s₀))
          (nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, hab⟩))
          (fun h ↦ hne_r (congrArg Prod.fst h)) (fun h ↦ hne_r (congrArg Prod.fst h))
        have hinf : Metric.infDist (p' (r₁, s₀)) (geodesicSegment (p' (r₂, a)) (p' (r₂, b))) ≤
            dist (p' (r₁, s₀)) qH := Metric.infDist_le_dist_of_mem hqH_seg
        have hmid_vs_k : (k : ℝ) ≤ 5 * (mid : ℝ) := by
          have : k ≤ 5 * mid := by dsimp [mid, m]; omega
          exact_mod_cast this
        have hfinal : 100 * (200 / (mid : ℝ)) ≤ 1500000 / (3 * (k : ℝ)) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hve.trans (hinf.trans (hdistH.trans hfinal))
      rcases hq_bdry with (h | h) | h
      · exact hfinish_side 0 1 (by decide) h
      · exact hfinish_side 1 2 (by decide) h
      · exact hfinish_side 2 0 (by decide) h

end

end Papers.arxiv_2108_07441
