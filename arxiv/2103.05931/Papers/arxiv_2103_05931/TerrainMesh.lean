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

public import Papers.arxiv_2103_05931.TerrainBoundary

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Topology.JordanCurve.Enclosure

/-!
# Global Face-Glued Constrained Triangulation on Polyhedral Terrains

This module glues per-face constrained triangulations from `exists_face_constrained_triangulation`
across all triangular faces of `T.base` containing an `EmbeddedSPT`, producing a global admissible
PSLG `GluedTriangulation T P` with:

1. Pairwise disjoint empty triangles covering `T.base.outer.region`,
2. Exact edge-triangle incidence (`1` incident triangle on boundary edges, `2` on interior edges),
3. Cyclic CCW boundary cycle `bdVert : Fin bdLen → ↥spt.verts` (`3 ≤ bdLen`, `bdVert 0 = root`).
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2103_05931

/-- **Face-glued constrained triangulation** of `T.base.outer.region` containing an embedded
shortest-path tree `spt` rooted on `∂D` and covering `P`, with exact edge-triangle incidence and
cyclic CCW boundary ordering. -/
structure GluedTriangulation (T : PolyhedralTerrain) (P : Finset ↥T.surface) where
  /-- Boundary root `o ∈ ∂D`. -/
  root : ℂ
  /-- Root lies on the outer boundary. -/
  root_bd : root ∈ T.base.outer.boundary
  /-- Root lies in `D`. -/
  root_reg : root ∈ T.base.outer.region
  /-- Target vertex set containing all face vertices and `proj(P)`. -/
  targets : Finset ℂ
  /-- Every point of `P` projects into `targets`. -/
  pts_sub : ∀ p ∈ P, projFromR3 p.1 ∈ targets
  /-- Embedded shortest-path tree rooted at `root`. -/
  spt : EmbeddedSPT T root root_reg targets
  /-- Glued admissible PSLG containing `spt.tree`. -/
  G : SimpleGraph ↥spt.verts
  /-- `spt.tree ≤ G`. -/
  tree_le : spt.tree ≤ G
  /-- `G` is an admissible PSLG. -/
  adm : IsAdmissiblePSLG G
  /-- Every edge of `G` lies inside a single triangular face of `T.base`. -/
  edge_in_face : ∀ u v : ↥spt.verts, G.Adj u v →
    ∃ i : Fin T.base.numFaces, u.1 ∈ T.base.faceSet i ∧ v.1 ∈ T.base.faceSet i
  /-- Empty CCW triangles of `G` (represented as `3`-vertex finsets). -/
  tris : Finset (Finset ↥spt.verts)
  /-- Every `τ ∈ tris` is an empty CCW triangle of `G`. -/
  tri_spec : ∀ τ ∈ tris, ∃ a b c : ↥spt.verts, τ = {a, b, c} ∧ IsEmptyTri G a b c
  /-- Distinct empty triangles have disjoint open interiors. -/
  tris_disjoint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ↥spt.verts,
    ({a₁, b₁, c₁} : Finset ↥spt.verts) ∈ tris →
    ({a₂, b₂, c₂} : Finset ↥spt.verts) ∈ tris →
    IsEmptyTri G a₁ b₁ c₁ → IsEmptyTri G a₂ b₂ c₂ →
    ({a₁, b₁, c₁} : Finset ↥spt.verts) ≠ {a₂, b₂, c₂} →
    Disjoint (openTri a₁.1 b₁.1 c₁.1) (openTri a₂.1 b₂.1 c₂.1)
  /-- The closed triangles in `tris` cover `T.base.outer.region`. -/
  tris_cover : T.base.outer.region = ⋃ τ ∈ tris, triClosed τ
  /-- Fixed interior reference point `z₀ ∈ int D`. -/
  center : ℂ
  /-- `center ∈ D.outer.interior`. -/
  center_int : center ∈ T.base.outer.interior
  /-- Number of boundary vertices `k ≥ 3`. -/
  bdLen : ℕ
  /-- At least `3` boundary vertices. -/
  bdLen_ge : 3 ≤ bdLen
  /-- Cyclic CCW ordering of boundary vertices `V ∩ ∂D` starting at `root`. -/
  bdVert : Fin bdLen → ↥spt.verts
  /-- `bdVert 0 = root`. -/
  bdVert_zero : bdVert ⟨0, by omega⟩ = ⟨root, spt.root_mem⟩
  /-- `bdVert` is injective. -/
  bdVert_inj : Function.Injective bdVert
  /-- `bdVert` surjects onto `V ∩ ∂D`. -/
  bdVert_mem_iff : ∀ v : ↥spt.verts, v.1 ∈ T.base.outer.boundary ↔ ∃ j : Fin bdLen, bdVert j = v
  /-- Each boundary edge `(bdVert j, bdVert (finNext j))` is positively oriented around `center`. -/
  bdEdge_orient : ∀ j : Fin bdLen, 0 < orient2D (bdVert j).1 (bdVert (finNext j)).1 center
  /-- Each boundary edge is an edge of `G`. -/
  bdEdge_adj : ∀ j : Fin bdLen, G.Adj (bdVert j) (bdVert (finNext j))
  /-- Characterization of boundary edges of `G`. -/
  bdEdge_iff : ∀ u v : ↥spt.verts, G.Adj u v →
    (segment ℝ u.1 v.1 ⊆ T.base.outer.boundary ↔
      ∃ j : Fin bdLen, s(u, v) = s(bdVert j, bdVert (finNext j)))
  /-- Exact edge-triangle incidence: `1` on boundary edges, `2` on interior edges. -/
  edge_inc_card : ∀ u v : ↥spt.verts, G.Adj u v →
    (segment ℝ u.1 v.1 ⊆ T.base.outer.boundary →
      (tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ)).card = 1) ∧
    (¬ segment ℝ u.1 v.1 ⊆ T.base.outer.boundary →
      (tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ)).card = 2)
  /-- Every oriented edge `(u, v)` either lies reversed on `∂D` (no left triangle) or has a unique
  empty left triangle in `tris`. -/
  left_tri_iff : ∀ u v : ↥spt.verts, G.Adj u v →
    ((∃ c : ↥spt.verts, ({u, v, c} : Finset ↥spt.verts) ∈ tris ∧ IsEmptyTri G u v c) ↔
      ¬ (segment ℝ u.1 v.1 ⊆ T.base.outer.boundary ∧ orient2D u.1 v.1 center < 0))

/-- Helper: cyclic permutation of `IsEmptyTri`. -/
theorem IsEmptyTri.cyclic {V : Finset ℂ} {G : SimpleGraph ↥V} {a b c : ↥V}
    (h : IsEmptyTri G a b c) : IsEmptyTri G b c a :=
  ⟨by rw [← orient2D_cyclic a.1 b.1 c.1]; exact h.orient_pos,
    h.adj_bc, h.adj_ca, h.adj_ab,
    fun w hw ↦ h.no_vert_in w (openTri_cyclic a.1 b.1 c.1 ▸ hw),
    fun x y hxy ↦ openTri_cyclic a.1 b.1 c.1 ▸ h.no_edge_in x y hxy⟩

/-- Helper: every interior edge `(u, v)` of an admissible covering triangulation `tris` has an
empty left triangle `{u, v, c} ∈ tris`. -/
private lemma exists_left_tri_of_interior_edge (D : TriangulatedConvexPolygon)
    {V : Finset ℂ} (hV_sub : ∀ v ∈ V, v ∈ D.outer.region)
    {G : SimpleGraph ↥V} (hG_adm : IsAdmissiblePSLG G)
    {tris : Finset (Finset ↥V)}
    (htri_spec : ∀ τ ∈ tris, ∃ a b c : ↥V, τ = {a, b, c} ∧ IsEmptyTri G a b c)
    (htris_cover : D.outer.region = ⋃ τ ∈ tris, triClosed τ)
    {u v : ↥V} (huv : G.Adj u v) (hnot_bd : ¬ segment ℝ u.1 v.1 ⊆ D.outer.boundary) :
    ∃ c : ↥V, ({u, v, c} : Finset ↥V) ∈ tris ∧ IsEmptyTri G u v c := by
  classical
  have huv_ne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj huv (Subtype.ext h)
  set m := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hm_open : m ∈ openSegment ℝ u.1 v.1 := by
    rw [openSegment_eq_image]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [m]; norm_num⟩
  have hm_int : m ∈ D.outer.interior := by
    refine (D.mem_interior_or_boundary (D.convex_domain.segment_subset (hV_sub u.1 u.2)
      (hV_sub v.1 v.2) (openSegment_subset_segment ℝ _ _ hm_open))).resolve_right fun hm_bd ↦
      hnot_bd (D.segment_subset_boundary_of_openSegment_inter_boundary (hV_sub u.1 u.2)
        (hV_sub v.1 v.2) hm_open hm_bd)
  obtain ⟨r0, hr0, hball0⟩ := D.mem_interior_iff_exists_ball.mp hm_int
  set n := Complex.I * (v.1 - u.1)
  have hn_pos : 0 < ‖n‖ :=
    norm_pos_iff.mpr (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr huv_ne.symm))
  have hsq : 0 < (v.1 - u.1).re ^ 2 + (v.1 - u.1).im ^ 2 := by
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr huv_ne.symm)
    rw [Complex.normSq_apply] at this; nlinarith
  let p : ℕ → ℂ := fun k ↦ m + (r0 / (2 * ‖n‖ * (k + 1 : ℝ))) • n
  have hp_mem : ∀ k : ℕ, p k ∈ D.outer.region := fun k ↦ hball0 (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p k - m = (r0 / (2 * ‖n‖ * (k + 1 : ℝ))) • n := by simp [p]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hcalc : r0 / (2 * ‖n‖ * (k + 1 : ℝ)) * ‖n‖ = r0 / (2 * (k + 1 : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hcalc, div_lt_iff₀ (by positivity)]; nlinarith)
  have hp_ori : ∀ k : ℕ, 0 < orient2D u.1 v.1 (p k) := fun k ↦ by
    have hori : orient2D u.1 v.1 (p k) =
        (r0 / (2 * ‖n‖ * (k + 1 : ℝ))) * ((v.1 - u.1).re ^ 2 + (v.1 - u.1).im ^ 2) := by
      simp only [p, m, n, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hori]; exact mul_pos (by positivity) hsq
  have hex_tri : ∃ τ ∈ tris, ∀ N : ℕ, ∃ k ≥ N, p k ∈ triClosed τ := by
    by_contra hall; push Not at hall
    let maxN : ℕ := tris.sup fun τ ↦
      if h : τ ∈ tris then Classical.choose (hall τ h) else 0
    have hp_cov := htris_cover ▸ hp_mem maxN
    obtain ⟨τ, hτ, hpm⟩ := Set.mem_iUnion₂.mp hp_cov
    have hle : Classical.choose (hall τ hτ) ≤ maxN :=
      Finset.le_sup (f := fun τ ↦ if h : τ ∈ tris then Classical.choose (hall τ h) else 0) hτ
        |> fun h ↦ by simpa [hτ] using h
    exact Classical.choose_spec (hall τ hτ) maxN hle hpm
  obtain ⟨τ, hτ, hinf⟩ := hex_tri
  obtain ⟨a, b, c, rfl, htri⟩ := htri_spec τ hτ
  have hm_cl : m ∈ closedTri a.1 b.1 c.1 := by
    rw [← (isClosed_closedTri a.1 b.1 c.1).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (r0 / (2 * ε))
    obtain ⟨k, hkN, hpk⟩ := hinf N
    refine ⟨p k, (triClosed_eq_closedTri htri.orient_pos) ▸ hpk, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hsub : p k - m = (r0 / (2 * ‖n‖ * (k + 1 : ℝ))) • n := by simp [p]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hcalc : r0 / (2 * ‖n‖ * (k + 1 : ℝ)) * ‖n‖ = r0 / (2 * (k + 1 : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hcalc, div_lt_iff₀ (by positivity)]
    have hk_gt : r0 / (2 * ε) < (k + 1 : ℝ) :=
      hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hkN))
    rw [div_lt_iff₀ (by positivity)] at hk_gt; linarith
  have hm_not_o : m ∉ openTri a.1 b.1 c.1 := fun hmo ↦
    Set.disjoint_left.mp (htri.no_edge_in u v huv) hmo (openSegment_subset_segment ℝ _ _ hm_open)
  have hcheck : ∀ {x y : ↥V}, G.Adj x y → m ∈ segment ℝ x.1 y.1 → s(u, v) = s(x, y) := by
    intro x y hxy hm_xy
    have hm_open_xy : m ∈ openSegment ℝ x.1 y.1 := by
      rw [segment_eq_image] at hm_xy
      obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hm_xy; dsimp only at ht_eq
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · exfalso; exact hG_adm.no_vert_in_openEdge u v x huv
          ((show x.1 = m by simpa using ht_eq).symm ▸ hm_open)
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · exfalso; exact hG_adm.no_vert_in_openEdge u v y huv
            ((show y.1 = m by simpa using ht_eq).symm ▸ hm_open)
        · rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, ht_eq⟩
    by_contra hne
    exact Set.disjoint_left.mp (hG_adm.edges_disjoint_open u v x y huv hxy hne) hm_open hm_open_xy
  obtain ⟨k0, _, hpk0⟩ := hinf 0
  have hpk0_cl : p k0 ∈ closedTri a.1 b.1 c.1 := (triClosed_eq_closedTri htri.orient_pos) ▸ hpk0
  have hpk0_ori : 0 < orient2D u.1 v.1 (p k0) := hp_ori k0
  have hcyc_tri : ∀ {x y w : ↥V}, IsEmptyTri G x y w → ({x, y, w} : Finset ↥V) ∈ tris →
      p k0 ∈ closedTri x.1 y.1 w.1 → s(u, v) = s(x, y) →
      ∃ c' : ↥V, ({u, v, c'} : Finset ↥V) ∈ tris ∧ IsEmptyTri G u v c' := by
    intro x y w hxyw hmem hpk hseq
    rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, hmem, hxyw⟩
    · exfalso; have h1 := ((mem_closedTri_iff _ _ _ _).mp hpk).1
      rw [orient2D_swap_first] at h1; linarith
  rcases mem_sides_of_mem_closedTri_not_openTri htri.orient_pos hm_cl hm_not_o with h | h | h
  · exact hcyc_tri htri hτ hpk0_cl (hcheck htri.adj_ab h)
  · exact hcyc_tri htri.cyclic (by convert hτ using 1; ext w; simp; tauto)
      (closedTri_cyclic a.1 b.1 c.1 ▸ hpk0_cl) (hcheck htri.adj_bc h)
  · exact hcyc_tri htri.cyclic.cyclic (by convert hτ using 1; ext w; simp; tauto)
      (closedTri_cyclic b.1 c.1 a.1 ▸ closedTri_cyclic a.1 b.1 c.1 ▸ hpk0_cl)
      (hcheck htri.adj_ca h)

/-- Helper: exact `1`/`2` edge-triangle incidence from `left_tri_iff` and `left_emptyTri_unique`. -/
private lemma edge_inc_card_of_left_tri (D : TriangulatedConvexPolygon)
    {z₀ : ℂ} (hz₀_int : z₀ ∈ D.outer.interior)
    {V : Finset ℂ} {G : SimpleGraph ↥V} (hG_adm : IsAdmissiblePSLG G)
    {tris : Finset (Finset ↥V)}
    (htri_spec : ∀ τ ∈ tris, ∃ a b c : ↥V, τ = {a, b, c} ∧ IsEmptyTri G a b c)
    (hleft_tri_iff : ∀ u v : ↥V, G.Adj u v →
      ((∃ c : ↥V, ({u, v, c} : Finset ↥V) ∈ tris ∧ IsEmptyTri G u v c) ↔
        ¬ (segment ℝ u.1 v.1 ⊆ D.outer.boundary ∧ orient2D u.1 v.1 z₀ < 0)))
    {u v : ↥V} (huv : G.Adj u v) :
    (segment ℝ u.1 v.1 ⊆ D.outer.boundary → (tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ)).card = 1) ∧
    (¬ segment ℝ u.1 v.1 ⊆ D.outer.boundary → (tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ)).card = 2) := by
  classical
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hclassify : ∀ τ ∈ tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ),
      (∃ c : ↥V, τ = {u, v, c} ∧ IsEmptyTri G u v c) ∨
      (∃ c : ↥V, τ = {v, u, c} ∧ IsEmptyTri G v u c) := by
    intro τ hτ
    obtain ⟨hτ_m, huτ, hvτ⟩ := Finset.mem_filter.mp hτ
    obtain ⟨a, b, c, rfl, htri⟩ := htri_spec τ hτ_m
    simp only [Finset.mem_insert, Finset.mem_singleton] at huτ hvτ
    rcases huτ with rfl | rfl | rfl <;> rcases hvτ with rfl | rfl | rfl
    · exact absurd rfl huv_ne
    · exact Or.inl ⟨c, rfl, htri⟩
    · exact Or.inr ⟨b, by ext w; simp; tauto, htri.cyclic.cyclic⟩
    · exact Or.inr ⟨c, rfl, htri⟩
    · exact absurd rfl huv_ne
    · exact Or.inl ⟨a, by ext w; simp; tauto, htri.cyclic⟩
    · exact Or.inl ⟨b, by ext w; simp; tauto, htri.cyclic.cyclic⟩
    · exact Or.inr ⟨a, by ext w; simp; tauto, htri.cyclic⟩
    · exact absurd rfl huv_ne
  constructor
  · intro hbd
    have hne_z0 := (D.boundary_edge_one_side (fun h ↦ huv_ne (Subtype.ext h)) hbd).2 z₀ hz₀_int
    rcases lt_or_gt_of_ne hne_z0 with hneg | hpos
    · have hpos_vu : 0 < orient2D v.1 u.1 z₀ := by rw [orient2D_swap_first]; linarith
      obtain ⟨cR, hcR_m, hcR_e⟩ := (hleft_tri_iff v u huv.symm).mpr (fun ⟨_, h⟩ ↦ by linarith)
      have hEq : tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ) = {{v, u, cR}} := by
        ext τ; constructor
        · intro hτ
          rcases hclassify τ hτ with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
          · exfalso; exact ((hleft_tri_iff u v huv).mp ⟨c, (Finset.mem_filter.mp hτ).1, hc⟩)
              ⟨hbd, hneg⟩
          · rw [Finset.mem_singleton, left_emptyTri_unique hG_adm hc hcR_e]
        · intro hτ; rw [Finset.mem_singleton.mp hτ]
          exact Finset.mem_filter.mpr ⟨hcR_m, by simp, by simp⟩
      rw [hEq, Finset.card_singleton]
    · have hneg_vu : orient2D v.1 u.1 z₀ < 0 := by rw [orient2D_swap_first]; linarith
      obtain ⟨cL, hcL_m, hcL_e⟩ := (hleft_tri_iff u v huv).mpr (fun ⟨_, h⟩ ↦ by linarith)
      have hEq : tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ) = {{u, v, cL}} := by
        ext τ; constructor
        · intro hτ
          rcases hclassify τ hτ with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
          · rw [Finset.mem_singleton, left_emptyTri_unique hG_adm hc hcL_e]
          · exfalso; exact ((hleft_tri_iff v u huv.symm).mp ⟨c, (Finset.mem_filter.mp hτ).1, hc⟩)
              ⟨by rwa [segment_symm], hneg_vu⟩
        · intro hτ; rw [Finset.mem_singleton.mp hτ]
          exact Finset.mem_filter.mpr ⟨hcL_m, by simp, by simp⟩
      rw [hEq, Finset.card_singleton]
  · intro hbd
    obtain ⟨cL, hcL_m, hcL_e⟩ := (hleft_tri_iff u v huv).mpr (fun ⟨h, _⟩ ↦ hbd h)
    obtain ⟨cR, hcR_m, hcR_e⟩ := (hleft_tri_iff v u huv.symm).mpr (fun ⟨h, _⟩ ↦
      hbd (by rwa [segment_symm] at h))
    have hne_LR : ({u, v, cL} : Finset ↥V) ≠ {v, u, cR} := by
      intro heq
      have hcL_in : cL ∈ ({v, u, cR} : Finset ↥V) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcL_in
      rcases hcL_in with rfl | rfl | rfl
      · exact G.ne_of_adj hcL_e.adj_bc rfl
      · exact G.ne_of_adj hcL_e.adj_ca rfl
      · have h1 := hcL_e.orient_pos; have h2 := hcR_e.orient_pos
        rw [orient2D_swap_first] at h2; linarith
    have hEq : tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ) = {{u, v, cL}, {v, u, cR}} := by
      ext τ; constructor
      · intro hτ
        rcases hclassify τ hτ with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
        · rw [left_emptyTri_unique hG_adm hc hcL_e]; simp
        · rw [left_emptyTri_unique hG_adm hc hcR_e]; simp
      · intro hτ; simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
        rcases hτ with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hcL_m, by simp, by simp⟩
        · exact Finset.mem_filter.mpr ⟨hcR_m, by simp, by simp⟩
    rw [hEq, Finset.card_pair hne_LR]

/-- **Existence of a global face-glued constrained triangulation** on any `PolyhedralTerrain` and
finite point set `P ⊆ T.surface`. -/
theorem exists_gluedTriangulation (T : PolyhedralTerrain) (P : Finset ↥T.surface) :
    Nonempty (GluedTriangulation T P) := by
  classical
  set D := T.base
  obtain ⟨z₀, hz₀⟩ := D.outer.isJordanCurve_boundary.jordanInside_nonempty
  have hz₀_int : z₀ ∈ D.outer.interior := by rwa [D.outer.interior_eq_jordanInside]
  obtain ⟨root, hroot_bd, _⟩ := D.exists_boundary_on_ray hz₀_int le_rfl (by positivity)
  have hroot_reg : root ∈ D.outer.region := D.boundary_subset_region hroot_bd
  let faceVerts : Finset ℂ :=
    Finset.univ.biUnion fun i : Fin D.numFaces ↦ Finset.univ.image (D.faces i).points
  let V₀ : Finset ℂ := faceVerts ∪ P.image (fun p ↦ projFromR3 p.1)
  have hV₀_sub : ∀ v ∈ V₀, v ∈ D.outer.region := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact D.faceSet_subset i (D.faceSet_eq_convexHull i ▸ subset_convexHull ℝ _ ⟨k, rfl⟩)
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
      exact (T.proj_mem_base p).1
  obtain ⟨spt⟩ := T.exists_embedded_spt root hroot_reg V₀ hV₀_sub
  set V := spt.verts
  let p0 : Fin D.numFaces → ℂ := fun i ↦ Classical.choose (D.exists_face_ccw i)
  let p1 : Fin D.numFaces → ℂ :=
    fun i ↦ Classical.choose (Classical.choose_spec (D.exists_face_ccw i))
  let p2 : Fin D.numFaces → ℂ := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (D.exists_face_ccw i)))
  have hface_spec : ∀ i : Fin D.numFaces,
      0 < orient2D (p0 i) (p1 i) (p2 i) ∧
      ({p0 i, p1 i, p2 i} : Set ℂ) = Set.range (D.faces i).points ∧
      D.faceSet i = closedTri (p0 i) (p1 i) (p2 i) := fun i ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (D.exists_face_ccw i)))
  let Vf : Fin D.numFaces → Finset ℂ := fun i ↦ V.filter (· ∈ D.faceSet i)
  have hVf_subV : ∀ i : Fin D.numFaces, Vf i ⊆ V := fun i ↦ Finset.filter_subset _ _
  have hp_in_Vf : ∀ i : Fin D.numFaces, p0 i ∈ Vf i ∧ p1 i ∈ Vf i ∧ p2 i ∈ Vf i := by
    intro i
    have hmem_f : ∀ z ∈ ({p0 i, p1 i, p2 i} : Set ℂ), z ∈ Vf i := by
      intro z hz; rw [(hface_spec i).2.1] at hz; obtain ⟨k, rfl⟩ := hz
      refine Finset.mem_filter.mpr ⟨spt.targets_sub (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
          ⟨k, Finset.mem_univ _, rfl⟩⟩)),
        D.faceSet_eq_convexHull i ▸ subset_convexHull ℝ _ ⟨k, rfl⟩⟩
    exact ⟨hmem_f _ (Set.mem_insert _ _), hmem_f _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
      hmem_f _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  let H0f : ∀ i : Fin D.numFaces, SimpleGraph ↥(Vf i) := fun i ↦
    { Adj := fun u v ↦ spt.tree.Adj ⟨u.1, hVf_subV i u.2⟩ ⟨v.1, hVf_subV i v.2⟩
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ spt.tree.ne_of_adj h rfl⟩ }
  have hH0f_adm : ∀ i : Fin D.numFaces, IsAdmissiblePSLG (H0f i) := fun i ↦
    ⟨fun u v w huv ↦ spt.no_vert_in_openEdge ⟨u.1, hVf_subV i u.2⟩ ⟨v.1, hVf_subV i v.2⟩
        ⟨w.1, hVf_subV i w.2⟩ huv,
     fun u₁ v₁ u₂ v₂ h1 h2 hne ↦ spt.edges_disjoint_open _ _ _ _ h1 h2 (fun heq ↦ hne (by
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hu : u₁ = u₂ := Subtype.ext (Subtype.mk.inj ha)
        have hv : v₁ = v₂ := Subtype.ext (Subtype.mk.inj hb)
        rw [hu, hv]
      · have hu : u₁ = v₂ := Subtype.ext (Subtype.mk.inj ha)
        have hv : v₁ = u₂ := Subtype.ext (Subtype.mk.inj hb)
        rw [hu, hv, Sym2.eq_swap]))⟩
  have hface_tri_ex : ∀ i : Fin D.numFaces,
      ∃ Gf : SimpleGraph ↥(Vf i),
        H0f i ≤ Gf ∧ perimGraph (Vf i) (p0 i) (p1 i) (p2 i) ≤ Gf ∧ IsAdmissiblePSLG Gf ∧
        (∀ a b : ↥(Vf i), Gf.Adj a b →
          (closedTri (p0 i) (p1 i) (p2 i) ∩ {z : ℂ | 0 < orient2D a.1 b.1 z}).Nonempty →
          ∃! c : ↥(Vf i), IsEmptyTri Gf a b c) ∧
        (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ↥(Vf i),
          IsEmptyTri Gf a₁ b₁ c₁ → IsEmptyTri Gf a₂ b₂ c₂ →
          ({a₁, b₁, c₁} : Finset ↥(Vf i)) ≠ {a₂, b₂, c₂} →
          Disjoint (openTri a₁.1 b₁.1 c₁.1) (openTri a₂.1 b₂.1 c₂.1)) ∧
        (∀ z ∈ closedTri (p0 i) (p1 i) (p2 i),
          ∃ a b c : ↥(Vf i), IsEmptyTri Gf a b c ∧ z ∈ closedTri a.1 b.1 c.1) :=
    fun i ↦ exists_face_constrained_triangulation (hface_spec i).1 (hp_in_Vf i).1 (hp_in_Vf i).2.1
      (hp_in_Vf i).2.2 (fun v hv ↦ (hface_spec i).2.2 ▸ (Finset.mem_filter.mp hv).2) (hH0f_adm i)
  let Gf : ∀ i : Fin D.numFaces, SimpleGraph ↥(Vf i) := fun i ↦ Classical.choose (hface_tri_ex i)
  have hGf := fun i ↦ Classical.choose_spec (hface_tri_ex i)
  let G : SimpleGraph ↥V :=
    { Adj := fun u v ↦ ∃ (i : Fin D.numFaces) (hu : u.1 ∈ Vf i) (hv : v.1 ∈ Vf i),
        (Gf i).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
      symm := ⟨fun _ _ ⟨i, hu, hv, h⟩ ↦ ⟨i, hv, hu, h.symm⟩⟩
      loopless := ⟨fun u ⟨i, hu, _, h⟩ ↦ (Gf i).ne_of_adj h rfl⟩ }
  have htree_le : spt.tree ≤ G := by
    intro u v huv
    obtain ⟨i, hui, hvi⟩ := spt.edge_in_face u v huv
    exact ⟨i, Finset.mem_filter.mpr ⟨u.2, hui⟩, Finset.mem_filter.mpr ⟨v.2, hvi⟩, (hGf i).1 huv⟩
  have hG_face_iff : ∀ (i : Fin D.numFaces) (u v : ↥(Vf i)),
      G.Adj ⟨u.1, hVf_subV i u.2⟩ ⟨v.1, hVf_subV i v.2⟩ ↔ (Gf i).Adj u v := by
    intro i u v; constructor
    · rintro ⟨j, huj, hvj, hadj_j⟩
      by_cases hij : i = j
      · subst hij; exact hadj_j
      · have huv_ne : u.1 ≠ v.1 := fun h ↦ (Gf j).ne_of_adj hadj_j (Subtype.ext h)
        obtain ⟨q₀, q₁, _, hside, hinter_eq⟩ :=
          (distinct_faces_inter_classify D hij (hface_spec i).1 (hface_spec i).2.1
            (hface_spec i).2.2).2.1 u.1 v.1 huv_ne (Finset.mem_filter.mp u.2).2
            (Finset.mem_filter.mp huj).2 (Finset.mem_filter.mp v.2).2 (Finset.mem_filter.mp hvj).2
        have hu_seg : u.1 ∈ segment ℝ q₀ q₁ := hinter_eq ▸ ⟨(Finset.mem_filter.mp u.2).2,
          (Finset.mem_filter.mp huj).2⟩
        have hv_seg : v.1 ∈ segment ℝ q₀ q₁ := hinter_eq ▸ ⟨(Finset.mem_filter.mp v.2).2,
          (Finset.mem_filter.mp hvj).2⟩
        have hcon : IsConsecOnSeg (Vf i) q₀ q₁ u v := by
          rw [isConsecOnSeg_iff]
          refine ⟨fun h ↦ huv_ne (congrArg Subtype.val h), hu_seg, hv_seg, fun w hw ↦ ?_⟩
          have hw_seg : w.1 ∈ segment ℝ q₀ q₁ :=
            (convex_segment q₀ q₁).segment_subset hu_seg hv_seg
              (openSegment_subset_segment ℝ _ _ hw)
          exact (hGf j).2.2.1.no_vert_in_openEdge ⟨u.1, huj⟩ ⟨v.1, hvj⟩
            ⟨w.1, Finset.mem_filter.mpr ⟨hVf_subV i w.2, (hinter_eq.symm ▸ hw_seg).2⟩⟩ hadj_j hw
        exact (hGf i).2.1 ((perimGraph_adj _ _ _ _ _ _).mpr (by
          rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hcon
          · exact Or.inr (Or.inl hcon)
          · exact Or.inr (Or.inr hcon)))
    · exact fun h ↦ ⟨i, u.2, v.2, h⟩
  have hG_adm : IsAdmissiblePSLG G := by
    refine ⟨fun u v w ⟨i, hu, hv, hadj⟩ hw ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦ ?_⟩
    · have hw_f : w.1 ∈ D.faceSet i :=
        (D.faceSet_eq_convexHull i ▸ convex_convexHull ℝ _).segment_subset
          (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
          (openSegment_subset_segment ℝ _ _ hw)
      exact (hGf i).2.2.1.no_vert_in_openEdge ⟨u.1, hu⟩ ⟨v.1, hv⟩
        ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw_f⟩⟩ hadj hw
    · obtain ⟨i, hu1, hv1, hadj1⟩ := h1; obtain ⟨j, hu2, hv2, hadj2⟩ := h2
      by_cases hij : i = j
      · subst hij
        exact (hGf i).2.2.1.edges_disjoint_open ⟨u₁.1, hu1⟩ ⟨v₁.1, hv1⟩ ⟨u₂.1, hu2⟩ ⟨v₂.1, hv2⟩
          hadj1 hadj2 (fun heq ↦ hne (by
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hu : u₁ = u₂ := Subtype.ext (Subtype.mk.inj ha)
              have hv : v₁ = v₂ := Subtype.ext (Subtype.mk.inj hb)
              rw [hu, hv]
            · have hu : u₁ = v₂ := Subtype.ext (Subtype.mk.inj ha)
              have hv : v₁ = u₂ := Subtype.ext (Subtype.mk.inj hb)
              rw [hu, hv, Sym2.eq_swap]))
      · rw [Set.disjoint_left]; intro x hx1 hx2
        have hxi : x ∈ D.faceSet i :=
          (D.faceSet_eq_convexHull i ▸ convex_convexHull ℝ _).segment_subset
            (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2
            (openSegment_subset_segment ℝ _ _ hx1)
        have hxj : x ∈ D.faceSet j :=
          (D.faceSet_eq_convexHull j ▸ convex_convexHull ℝ _).segment_subset
            (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2
            (openSegment_subset_segment ℝ _ _ hx2)
        have hx_not_j : x ∉ ({p0 j, p1 j, p2 j} : Set ℂ) := fun hmem ↦ by
          have hmem_V : x ∈ Vf j := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact (hp_in_Vf j).1
            · exact (hp_in_Vf j).2.1
            · exact (hp_in_Vf j).2.2
          exact (hGf j).2.2.1.no_vert_in_openEdge ⟨u₂.1, hu2⟩ ⟨v₂.1, hv2⟩ ⟨x, hmem_V⟩ hadj2 hx2
        obtain ⟨r₀, r₁, _, hside_j, hinter_j⟩ :=
          (distinct_faces_inter_classify D (Ne.symm hij) (hface_spec j).1 (hface_spec j).2.1
            (hface_spec j).2.2).2.2 x hxj hxi hx_not_j
        have hx_seg_j : x ∈ segment ℝ r₀ r₁ := hinter_j ▸ ⟨hxj, hxi⟩
        have hu2_cl : u₂.1 ∈ closedTri (p0 j) (p1 j) (p2 j) :=
          (hface_spec j).2.2 ▸ (Finset.mem_filter.mp hu2).2
        have hv2_cl : v₂.1 ∈ closedTri (p0 j) (p1 j) (p2 j) :=
          (hface_spec j).2.2 ▸ (Finset.mem_filter.mp hv2).2
        have huv2_seg : u₂.1 ∈ segment ℝ r₀ r₁ ∧ v₂.1 ∈ segment ℝ r₀ r₁ := by
          rcases hside_j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact endpoints_mem_side_of_openSegment_inter (hface_spec j).1 hu2_cl hv2_cl hx2
              hx_seg_j
          · exact endpoints_mem_side_of_openSegment_inter
              (by rw [← orient2D_cyclic (p0 j) (p1 j) (p2 j)]; exact (hface_spec j).1)
              (closedTri_cyclic _ _ _ ▸ hu2_cl) (closedTri_cyclic _ _ _ ▸ hv2_cl) hx2 hx_seg_j
          · have hc2 : closedTri (p0 j) (p1 j) (p2 j) = closedTri (p2 j) (p0 j) (p1 j) := by
              rw [closedTri_cyclic, closedTri_cyclic]
            exact endpoints_mem_side_of_openSegment_inter
              (by rw [orient2D_cyclic (p2 j) (p0 j) (p1 j)]; exact (hface_spec j).1)
              (hc2 ▸ hu2_cl) (hc2 ▸ hv2_cl) hx2 hx_seg_j
        have hu2_i : u₂.1 ∈ Vf i := Finset.mem_filter.mpr ⟨u₂.2, (hinter_j.symm ▸ huv2_seg.1).2⟩
        have hv2_i : v₂.1 ∈ Vf i := Finset.mem_filter.mpr ⟨v₂.2, (hinter_j.symm ▸ huv2_seg.2).2⟩
        have hadj2_i : (Gf i).Adj ⟨u₂.1, hu2_i⟩ ⟨v₂.1, hv2_i⟩ :=
          (hG_face_iff i ⟨u₂.1, hu2_i⟩ ⟨v₂.1, hv2_i⟩).mp ⟨j, hu2, hv2, hadj2⟩
        exact Set.disjoint_left.mp ((hGf i).2.2.1.edges_disjoint_open ⟨u₁.1, hu1⟩ ⟨v₁.1, hv1⟩
          ⟨u₂.1, hu2_i⟩ ⟨v₂.1, hv2_i⟩ hadj1 hadj2_i (fun heq ↦ hne (by
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hu : u₁ = u₂ := Subtype.ext (Subtype.mk.inj ha)
              have hv : v₁ = v₂ := Subtype.ext (Subtype.mk.inj hb)
              rw [hu, hv]
            · have hu : u₁ = v₂ := Subtype.ext (Subtype.mk.inj ha)
              have hv : v₁ = u₂ := Subtype.ext (Subtype.mk.inj hb)
              rw [hu, hv, Sym2.eq_swap]))) hx1 hx2
  let embV : ∀ i : Fin D.numFaces, ↥(Vf i) → ↥V := fun i u ↦ ⟨u.1, hVf_subV i u.2⟩
  let tris : Finset (Finset ↥V) := Finset.univ.biUnion fun i : Fin D.numFaces ↦
    Finset.univ.filter fun τ : Finset ↥V ↦
      ∃ a b c : ↥(Vf i), τ = {embV i a, embV i b, embV i c} ∧ IsEmptyTri (Gf i) a b c
  have hlift_emptyTri : ∀ (i : Fin D.numFaces) (a b c : ↥(Vf i)),
      IsEmptyTri (Gf i) a b c → IsEmptyTri G (embV i a) (embV i b) (embV i c) := by
    intro i a b c htri
    have hopen_sub : openTri a.1 b.1 c.1 ⊆ openTri (p0 i) (p1 i) (p2 i) :=
      openTri_subset_face_openTri (hface_spec i).1
        ((hface_spec i).2.2 ▸ (Finset.mem_filter.mp a.2).2)
        ((hface_spec i).2.2 ▸ (Finset.mem_filter.mp b.2).2)
        ((hface_spec i).2.2 ▸ (Finset.mem_filter.mp c.2).2) htri.orient_pos
    refine ⟨htri.orient_pos, (hG_face_iff i a b).mpr htri.adj_ab,
      (hG_face_iff i b c).mpr htri.adj_bc, (hG_face_iff i c a).mpr htri.adj_ca,
      fun v hv ↦ htri.no_vert_in ⟨v.1, Finset.mem_filter.mpr
        ⟨v.2, (hface_spec i).2.2.symm ▸ openTri_subset_closedTri _ _ _ (hopen_sub hv)⟩⟩ hv,
      fun u v ⟨j, huj, hvj, hadj_j⟩ ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; exact htri.no_edge_in ⟨u.1, huj⟩ ⟨v.1, hvj⟩ hadj_j
    · have hseg_sub : segment ℝ u.1 v.1 ⊆ D.faceSet j :=
        (D.faceSet_eq_convexHull j ▸ convex_convexHull ℝ _).segment_subset
          (Finset.mem_filter.mp huj).2 (Finset.mem_filter.mp hvj).2
      exact (distinct_faces_inter_classify D hij (hface_spec i).1 (hface_spec i).2.1
        (hface_spec i).2.2).1.mono hopen_sub hseg_sub
  have htri_spec : ∀ τ ∈ tris, ∃ a b c : ↥V, τ = {a, b, c} ∧ IsEmptyTri G a b c := by
    intro τ hτ
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hτ
    obtain ⟨a, b, c, rfl, htri⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨embV i a, embV i b, embV i c, rfl, hlift_emptyTri i a b c htri⟩
  have hopen_eq : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : ↥V},
      ({a₁, b₁, c₁} : Finset ↥V) = {a₂, b₂, c₂} →
      0 < orient2D a₁.1 b₁.1 c₁.1 → 0 < orient2D a₂.1 b₂.1 c₂.1 →
      openTri a₁.1 b₁.1 c₁.1 = openTri a₂.1 b₂.1 c₂.1 := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ heq h1 h2
    have hc : closedTri a₁.1 b₁.1 c₁.1 = closedTri a₂.1 b₂.1 c₂.1 := by
      rw [← triClosed_eq_closedTri h1, heq, triClosed_eq_closedTri h2]
    have hv_cl : ∀ {x y z : ℂ}, 0 < orient2D x y z →
        x ∈ closedTri x y z ∧ y ∈ closedTri x y z ∧ z ∈ closedTri x y z := fun {x y z} h ↦
      ⟨(mem_closedTri_iff _ _ _ _).mpr ⟨by simp, by rw [← orient2D_cyclic]; exact h.le, by simp⟩,
       (mem_closedTri_iff _ _ _ _).mpr ⟨by simp, by simp,
         by rw [orient2D_cyclic z x y]; exact h.le⟩,
       (mem_closedTri_iff _ _ _ _).mpr ⟨h.le, by simp, by simp⟩⟩
    exact Set.Subset.antisymm
      (openTri_subset_face_openTri h2 (hc ▸ (hv_cl h1).1) (hc ▸ (hv_cl h1).2.1)
        (hc ▸ (hv_cl h1).2.2) h1)
      (openTri_subset_face_openTri h1 (hc.symm ▸ (hv_cl h2).1) (hc.symm ▸ (hv_cl h2).2.1)
        (hc.symm ▸ (hv_cl h2).2.2) h2)
  have htris_disj : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ↥V,
      ({a₁, b₁, c₁} : Finset ↥V) ∈ tris → ({a₂, b₂, c₂} : Finset ↥V) ∈ tris →
      IsEmptyTri G a₁ b₁ c₁ → IsEmptyTri G a₂ b₂ c₂ →
      ({a₁, b₁, c₁} : Finset ↥V) ≠ {a₂, b₂, c₂} →
      Disjoint (openTri a₁.1 b₁.1 c₁.1) (openTri a₂.1 b₂.1 c₂.1) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ h1m h2m h1e h2e hne
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1m
    obtain ⟨x₁, y₁, z₁, heq1, htri1⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2m
    obtain ⟨x₂, y₂, z₂, heq2, htri2⟩ := (Finset.mem_filter.mp hj).2
    rw [hopen_eq heq1 h1e.orient_pos htri1.orient_pos,
      hopen_eq heq2 h2e.orient_pos htri2.orient_pos]
    by_cases hij : i = j
    · subst hij
      have hne_f : ({x₁, y₁, z₁} : Finset ↥(Vf i)) ≠ {x₂, y₂, z₂} := fun h ↦ hne (by
        rw [heq1, heq2]
        have := congrArg (Finset.image (embV i)) h
        simpa [Finset.image_insert, Finset.image_singleton] using this)
      exact (hGf i).2.2.2.2.1 x₁ y₁ z₁ x₂ y₂ z₂ htri1 htri2 hne_f
    · have hsub1 : openTri x₁.1 y₁.1 z₁.1 ⊆ openTri (p0 i) (p1 i) (p2 i) :=
        openTri_subset_face_openTri (hface_spec i).1
          ((hface_spec i).2.2 ▸ (Finset.mem_filter.mp x₁.2).2)
          ((hface_spec i).2.2 ▸ (Finset.mem_filter.mp y₁.2).2)
          ((hface_spec i).2.2 ▸ (Finset.mem_filter.mp z₁.2).2) htri1.orient_pos
      have hsub2 : openTri x₂.1 y₂.1 z₂.1 ⊆ D.faceSet j := fun z hz ↦
        (hface_spec j).2.2.symm ▸ openTri_subset_closedTri _ _ _
          (openTri_subset_face_openTri (hface_spec j).1
            ((hface_spec j).2.2 ▸ (Finset.mem_filter.mp x₂.2).2)
            ((hface_spec j).2.2 ▸ (Finset.mem_filter.mp y₂.2).2)
            ((hface_spec j).2.2 ▸ (Finset.mem_filter.mp z₂.2).2) htri2.orient_pos hz)
      exact (distinct_faces_inter_classify D hij (hface_spec i).1 (hface_spec i).2.1
        (hface_spec i).2.2).1.mono hsub1 hsub2
  have htris_cover : D.outer.region = ⋃ τ ∈ tris, triClosed τ := by
    apply Set.Subset.antisymm
    · intro z hz; rw [D.cover] at hz; obtain ⟨i, hz_i⟩ := Set.mem_iUnion.mp hz
      obtain ⟨a, b, c, htri, hz_abc⟩ :=
        (hGf i).2.2.2.2.2 z ((hface_spec i).2.2 ▸ (D.faceSet_eq_convexHull i ▸ hz_i))
      exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, c, rfl, htri⟩⟩,
        (triClosed_eq_closedTri (a := embV i a) (b := embV i b) (c := embV i c)
          htri.orient_pos).symm ▸ hz_abc⟩
    · intro z hz; obtain ⟨τ, hτ, hz_τ⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨a, b, c, rfl, htri⟩ := htri_spec τ hτ
      have hz_cl : z ∈ closedTri a.1 b.1 c.1 := (triClosed_eq_closedTri htri.orient_pos) ▸ hz_τ
      exact (closedTri_eq_convexHull htri.orient_pos ▸ convexHull_min (fun w hw ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl <;> exact spt.verts_sub _ (Subtype.prop _))
        D.convex_domain) hz_cl
  have hbd_notV_in_edge : ∀ x ∈ D.outer.boundary, x ∉ (V : Set ℂ) →
      ∃ u v : ↥V, G.Adj u v ∧ segment ℝ u.1 v.1 ⊆ D.outer.boundary ∧
        x ∈ openSegment ℝ u.1 v.1 := by
    intro x hx_bd hx_notV
    have hx_reg : x ∈ D.outer.region := D.boundary_subset_region hx_bd
    rw [D.cover] at hx_reg; obtain ⟨i, hx_i⟩ := Set.mem_iUnion.mp hx_reg
    have hx_cl : x ∈ closedTri (p0 i) (p1 i) (p2 i) :=
      (hface_spec i).2.2 ▸ (D.faceSet_eq_convexHull i ▸ hx_i)
    have hx_not_open : x ∉ openTri (p0 i) (p1 i) (p2 i) := fun hxo ↦
      Set.disjoint_left.mp D.disjoint_interior_boundary
        (D.interior_region_eq ▸ interior_maximal (fun w hw ↦ D.faceSet_subset i
          ((hface_spec i).2.2.symm ▸ openTri_subset_closedTri _ _ _ hw))
          (isOpen_openTri _ _ _) hxo) hx_bd
    have hside_edge : ∀ {q₀ q₁ : ℂ}, q₀ ∈ Vf i → q₁ ∈ Vf i → q₀ ≠ q₁ →
        (∀ u v : ↥(Vf i), IsConsecOnSeg (Vf i) q₀ q₁ u v → (Gf i).Adj u v) →
        x ∈ segment ℝ q₀ q₁ →
        ∃ u v : ↥V, G.Adj u v ∧ segment ℝ u.1 v.1 ⊆ D.outer.boundary ∧
          x ∈ openSegment ℝ u.1 v.1 := by
      intro q₀ q₁ hq0 hq1 hne hadj_c hx_seg
      have hcov := side_subset_union_perimGraph hq0 hq1 hne hx_seg
      simp only [Set.mem_iUnion] at hcov
      obtain ⟨u, v, hcon, hx_uv⟩ := hcov
      have hx_open : x ∈ openSegment ℝ u.1 v.1 := by
        rw [segment_eq_image] at hx_uv; obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hx_uv; dsimp only at ht_eq
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · exact absurd ((show x = u.1 by simpa using ht_eq.symm) ▸ hVf_subV i u.2) hx_notV
        · rcases eq_or_lt_of_le ht1 with rfl | ht1'
          · exact absurd ((show x = v.1 by simpa using ht_eq.symm) ▸ hVf_subV i v.2) hx_notV
          · rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, ht_eq⟩
      exact ⟨embV i u, embV i v, (hG_face_iff i u v).mpr (hadj_c u v hcon),
        D.segment_subset_boundary_of_openSegment_inter_boundary (spt.verts_sub _ (hVf_subV i u.2))
          (spt.verts_sub _ (hVf_subV i v.2)) hx_open hx_bd, hx_open⟩
    have hp01 : p0 i ≠ p1 i := fun h ↦ by have := (hface_spec i).1; rw [h] at this; simp at this
    have hp12 : p1 i ≠ p2 i := fun h ↦ by have := (hface_spec i).1; rw [h] at this; simp at this
    have hp20 : p2 i ≠ p0 i := fun h ↦ by have := (hface_spec i).1; rw [h] at this; simp at this
    rcases mem_sides_of_mem_closedTri_not_openTri (hface_spec i).1 hx_cl hx_not_open
      with hs | hs | hs
    · exact hside_edge (hp_in_Vf i).1 (hp_in_Vf i).2.1 hp01
        (fun u v hc ↦ (hGf i).2.1 ((perimGraph_adj _ _ _ _ _ _).mpr (Or.inl hc))) hs
    · exact hside_edge (hp_in_Vf i).2.1 (hp_in_Vf i).2.2 hp12
        (fun u v hc ↦ (hGf i).2.1 ((perimGraph_adj _ _ _ _ _ _).mpr
          (Or.inr (Or.inl hc)))) hs
    · exact hside_edge (hp_in_Vf i).2.2 (hp_in_Vf i).1 hp20
        (fun u v hc ↦ (hGf i).2.1 ((perimGraph_adj _ _ _ _ _ _).mpr
          (Or.inr (Or.inr hc)))) hs
  obtain ⟨bdLen, hBV_ge3, bdVert, hbdVert_zero, hbdVert_inj, hbdVert_mem_iff, hbdEdge_orient,
    hbdEdge_adj, hbdEdge_iff⟩ :=
    exists_cyclic_boundary_of_pslg D hz₀_int spt.root_mem hroot_bd hG_adm hbd_notV_in_edge
  have hleft_tri_iff : ∀ u v : ↥V, G.Adj u v →
      ((∃ c : ↥V, ({u, v, c} : Finset ↥V) ∈ tris ∧ IsEmptyTri G u v c) ↔
        ¬ (segment ℝ u.1 v.1 ⊆ D.outer.boundary ∧ orient2D u.1 v.1 z₀ < 0)) := by
    intro u v huv
    have huv_ne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj huv (Subtype.ext h)
    constructor
    · rintro ⟨c, _, hc⟩ ⟨hbd, hneg⟩
      exact (D.boundary_edge_one_side huv_ne hbd).1 c.1 (spt.verts_sub c.1 c.2) z₀
        (D.mem_interior_iff_exists_ball.mp hz₀_int |>.elim
          fun r ⟨hr, hb⟩ ↦ hb (Metric.mem_ball_self hr)) ⟨hc.orient_pos, hneg⟩
    · intro hnot_rev
      by_cases hbd : segment ℝ u.1 v.1 ⊆ D.outer.boundary
      · have hpos_z0 : 0 < orient2D u.1 v.1 z₀ :=
          (lt_or_gt_of_ne ((D.boundary_edge_one_side huv_ne hbd).2 z₀ hz₀_int)).resolve_left
            (fun hneg ↦ hnot_rev ⟨hbd, hneg⟩)
        obtain ⟨i, hui, hvi, hadj_i⟩ := huv
        set g := (1 / 3 : ℝ) • p0 i + (1 / 3 : ℝ) • p1 i + (1 / 3 : ℝ) • p2 i
        have hg_open : g ∈ openTri (p0 i) (p1 i) (p2 i) := by
          rw [mem_openTri_iff]
          have hp := (hface_spec i).1
          have h1 : orient2D (p0 i) (p1 i) g = (1 / 3) * orient2D (p0 i) (p1 i) (p2 i) := by
            simp only [g, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          have h2 : orient2D (p1 i) (p2 i) g = (1 / 3) * orient2D (p0 i) (p1 i) (p2 i) := by
            simp only [g, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          have h3 : orient2D (p2 i) (p0 i) g = (1 / 3) * orient2D (p0 i) (p1 i) (p2 i) := by
            simp only [g, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          exact ⟨by linarith, by linarith, by linarith⟩
        have hg_int : g ∈ D.outer.interior := D.interior_region_eq ▸ interior_maximal
          (fun w hw ↦ D.faceSet_subset i
            ((hface_spec i).2.2.symm ▸ openTri_subset_closedTri _ _ _ hw))
          (isOpen_openTri _ _ _) hg_open
        have hg_pos : 0 < orient2D u.1 v.1 g :=
          (lt_or_gt_of_ne ((D.boundary_edge_one_side huv_ne hbd).2 g hg_int)).resolve_left
            (fun hneg ↦ (D.boundary_edge_one_side huv_ne hbd).1 z₀
              (D.mem_interior_iff_exists_ball.mp hz₀_int |>.elim
                fun r ⟨hr, hb⟩ ↦ hb (Metric.mem_ball_self hr))
              g (D.faceSet_subset i ((hface_spec i).2.2.symm ▸
                openTri_subset_closedTri _ _ _ hg_open)) ⟨hpos_z0, hneg⟩)
        obtain ⟨c, hc_tri, _⟩ := (hGf i).2.2.2.1 ⟨u.1, hui⟩ ⟨v.1, hvi⟩ hadj_i
          ⟨g, openTri_subset_closedTri _ _ _ hg_open, hg_pos⟩
        exact ⟨embV i c, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u.1, hui⟩, ⟨v.1, hvi⟩, c, rfl, hc_tri⟩⟩,
          hlift_emptyTri i ⟨u.1, hui⟩ ⟨v.1, hvi⟩ c hc_tri⟩
      · exact exists_left_tri_of_interior_edge D spt.verts_sub hG_adm htri_spec htris_cover huv hbd
  exact ⟨{
    root := root
    root_bd := hroot_bd
    root_reg := hroot_reg
    targets := V₀
    pts_sub := fun p hp ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    spt := spt
    G := G
    tree_le := htree_le
    adm := hG_adm
    edge_in_face := fun u v ⟨i, hu, hv, _⟩ ↦
      ⟨i, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
    tris := tris
    tri_spec := htri_spec
    tris_disjoint := htris_disj
    tris_cover := htris_cover
    center := z₀
    center_int := hz₀_int
    bdLen := bdLen
    bdLen_ge := hBV_ge3
    bdVert := bdVert
    bdVert_zero := hbdVert_zero
    bdVert_inj := hbdVert_inj
    bdVert_mem_iff := hbdVert_mem_iff
    bdEdge_orient := hbdEdge_orient
    bdEdge_adj := hbdEdge_adj
    bdEdge_iff := hbdEdge_iff
    edge_inc_card := fun u v huv ↦
      edge_inc_card_of_left_tri D hz₀_int hG_adm htri_spec hleft_tri_iff huv
    left_tri_iff := hleft_tri_iff }⟩

end Papers.arxiv_2103_05931
