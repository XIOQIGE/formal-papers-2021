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

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.InteriorAngle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
public import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Definitions for Realistic Hyperbolic Graph Drawing

This module defines the fundamental geometric and graph-theoretic objects for the formalization of
David Eppstein's *"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`), built
directly on Mathlib's upper half-plane model `UpperHalfPlane` (`ℍ`) with its hyperbolic metric
(`Mathlib.Analysis.Complex.UpperHalfPlane.Metric`) and area measure
(`Mathlib.Analysis.Complex.UpperHalfPlane.Measure`), TauCeti's hyperbolic geodesics, angles, and
triangles (`TauCeti.Analysis.Complex.UpperHalfPlane.*`), and Mathlib's `SimpleGraph`.

## Main definitions

* `Papers.arxiv_2108_07441.openGeodesicSegment`, `IsHyperbolicPlanarDrawing`: straight-line
  crossing-free drawings of simple graphs in the hyperbolic plane `ℍ`.
* `Papers.arxiv_2108_07441.vertexVertexResolution`, `vertexEdgeResolution`, `angularResolution`:
  hyperbolic vertex-vertex, vertex-edge, and angular resolution parameters.
* `Papers.arxiv_2108_07441.NonCollinearH`, `IsRightTriangleH`, `triangleHeight`, `IsIncircle`:
  nondegenerate hyperbolic triangles, right triangles, triangle heights, and inscribed circles.
* `Papers.arxiv_2108_07441.nestedTrianglesGraph`, `gridGraph`, `completeTripartiteOneOne`,
  `boundedBandwidthSPGraph`: graph families analyzed in Sections 2 and 4.
* `Papers.arxiv_2108_07441.IsTwoTerminalSeriesParallel`, `IsSeriesParallel`, `HasBandwidthLe`,
  `graphBandwidth`: series-parallel graphs and graph bandwidth.
* `Papers.arxiv_2108_07441.BoldHyperbolicDrawing`: bold hyperbolic graph drawings (Section 5).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set SimpleGraph UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 1. Hyperbolic Geodesic Segments and Straight-Line Drawings -/

/-- The open hyperbolic geodesic segment between `z` and `w` (excluding both endpoints). -/
def openGeodesicSegment (z w : ℍ) : Set ℍ :=
  geodesicSegment z w \ {z, w}

/-- Unfolding characterization of `openGeodesicSegment`. -/
theorem openGeodesicSegment_eq (z w : ℍ) :
    openGeodesicSegment z w = geodesicSegment z w \ {z, w} := by
  rfl

/-- Characterization of membership in `openGeodesicSegment`. -/
theorem mem_openGeodesicSegment_iff {z w u : ℍ} :
    u ∈ openGeodesicSegment z w ↔ u ∈ geodesicSegment z w ∧ u ≠ z ∧ u ≠ w := by
  simp [openGeodesicSegment, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- `openGeodesicSegment` is symmetric in its endpoints. -/
theorem openGeodesicSegment_comm (z w : ℍ) :
    openGeodesicSegment z w = openGeodesicSegment w z := by
  simp only [openGeodesicSegment, geodesicSegment_comm, Set.pair_comm]

/-- `openGeodesicSegment` is empty when the endpoints coincide. -/
@[simp]
theorem openGeodesicSegment_self (z : ℍ) : openGeodesicSegment z z = ∅ := by
  simp [openGeodesicSegment]

/-- `openGeodesicSegment` transforms equivariantly under `PSL(2, ℝ)`. -/
theorem smul_openGeodesicSegment (g : PSL(2, ℝ)) (z w : ℍ) :
    g • openGeodesicSegment z w = openGeodesicSegment (g • z) (g • w) := by
  ext u
  simp only [Set.mem_smul_set, mem_openGeodesicSegment_iff]
  constructor
  · rintro ⟨x, ⟨hx, hxz, hxw⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← smul_geodesicSegment]
      exact Set.smul_mem_smul_set hx
    · exact fun h ↦ hxz (MulAction.injective g h)
    · exact fun h ↦ hxw (MulAction.injective g h)
  · rintro ⟨hu, huz, huw⟩
    refine ⟨g⁻¹ • u, ⟨?_, ?_, ?_⟩, smul_inv_smul g u⟩
    · rw [← smul_geodesicSegment] at hu
      rcases hu with ⟨x, hx, hgx⟩
      rwa [← hgx, inv_smul_smul]
    · intro h
      apply huz
      have := congrArg (g • ·) h
      rwa [smul_inv_smul] at this
    · intro h
      apply huw
      have := congrArg (g • ·) h
      rwa [smul_inv_smul] at this

/-- An injective placement `f : V → ℍ` gives a **straight-line planar hyperbolic drawing** of a
simple graph `G` when no vertex lies on a non-incident geodesic edge segment and distinct edges
have disjoint open geodesic interiors. -/
structure IsHyperbolicPlanarDrawing {V : Type*} (G : SimpleGraph V) (f : V → ℍ) : Prop where
  /-- Distinct vertices map to distinct points of `ℍ`. -/
  injective : Function.Injective f
  /-- No vertex lies on the geodesic segment of a non-incident edge. -/
  vertex_notMem_edge : ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v →
    f w ∉ geodesicSegment (f u) (f v)
  /-- Distinct edges have disjoint open geodesic interiors. -/
  disjoint_openEdges : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' →
    s(u, v) ≠ s(u', v') →
      Disjoint (openGeodesicSegment (f u) (f v)) (openGeodesicSegment (f u') (f v'))

/-- A spanning subgraph inherits any straight-line planar hyperbolic drawing. -/
theorem IsHyperbolicPlanarDrawing.mono {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    {f : V → ℍ} (hf : IsHyperbolicPlanarDrawing G f) : IsHyperbolicPlanarDrawing H f where
  injective := hf.injective
  vertex_notMem_edge _ _ huv := hf.vertex_notMem_edge (hHG huv)
  disjoint_openEdges _ _ _ _ huv huv' := hf.disjoint_openEdges (hHG huv) (hHG huv')

/-- Straight-line planar hyperbolic drawings are preserved by `PSL(2, ℝ)` isometries. -/
theorem IsHyperbolicPlanarDrawing.smul {V : Type*} {G : SimpleGraph V} {f : V → ℍ}
    (hf : IsHyperbolicPlanarDrawing G f) (g : PSL(2, ℝ)) :
    IsHyperbolicPlanarDrawing G (fun v ↦ g • f v) where
  injective := (MulAction.injective g).comp hf.injective
  vertex_notMem_edge u v huv w hwu hwv hmem := by
    rw [← smul_geodesicSegment] at hmem
    rcases hmem with ⟨x, hx, hgx⟩
    exact hf.vertex_notMem_edge huv w hwu hwv ((MulAction.injective g hgx) ▸ hx)
  disjoint_openEdges u v u' v' huv huv' hne := by
    rw [← smul_openGeodesicSegment, ← smul_openGeodesicSegment]
    exact Set.disjoint_image_of_injective (MulAction.injective g)
      (hf.disjoint_openEdges huv huv' hne)

/-- Graph isomorphisms transfer straight-line planar hyperbolic drawings. -/
theorem IsHyperbolicPlanarDrawing.comp_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : W → ℍ} (hf : IsHyperbolicPlanarDrawing H f) :
    IsHyperbolicPlanarDrawing G (f ∘ e) where
  injective := hf.injective.comp e.injective
  vertex_notMem_edge u v huv w hwu hwv :=
    hf.vertex_notMem_edge (e.map_rel_iff.mpr huv) (e w) (e.injective.ne hwu) (e.injective.ne hwv)
  disjoint_openEdges u v u' v' huv huv' hne := by
    apply hf.disjoint_openEdges (e.map_rel_iff.mpr huv) (e.map_rel_iff.mpr huv')
    intro heq
    apply hne
    rw [Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨e.injective h1, e.injective h2⟩
    · exact Or.inr ⟨e.injective h1, e.injective h2⟩

/-! ### 2. Resolution Parameters -/

/-- The **vertex-vertex resolution** of a hyperbolic vertex placement `f : V → ℍ`: the infimum of
hyperbolic distances between distinct vertices. -/
def vertexVertexResolution {V : Type*} (f : V → ℍ) : ℝ :=
  sInf {d : ℝ | ∃ u v : V, u ≠ v ∧ d = dist (f u) (f v)}

/-- The vertex-vertex resolution is always nonnegative. -/
theorem vertexVertexResolution_nonneg {V : Type*} (f : V → ℍ) :
    0 ≤ vertexVertexResolution f := by
  apply Real.sInf_nonneg
  rintro d ⟨u, v, _, rfl⟩
  exact dist_nonneg

/-- The vertex-vertex resolution upper-bounds the distance between any two distinct vertices. -/
theorem vertexVertexResolution_le {V : Type*} (f : V → ℍ) {u v : V} (huv : u ≠ v) :
    vertexVertexResolution f ≤ dist (f u) (f v) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨a, b, _, rfl⟩
    exact dist_nonneg
  · exact ⟨u, v, huv, rfl⟩

/-- On a nontrivial vertex type, `c ≤ vertexVertexResolution f` iff all pairs of distinct vertices
are at distance at least `c`. -/
theorem le_vertexVertexResolution_iff {V : Type*} [Nontrivial V] {f : V → ℍ} {c : ℝ} :
    c ≤ vertexVertexResolution f ↔ ∀ u v : V, u ≠ v → c ≤ dist (f u) (f v) := by
  constructor
  · intro hc u v huv
    exact hc.trans (vertexVertexResolution_le f huv)
  · intro h
    obtain ⟨u₀, v₀, hne⟩ := exists_pair_ne V
    have hnonempty : {d : ℝ | ∃ u v : V, u ≠ v ∧ d = dist (f u) (f v)}.Nonempty :=
      ⟨dist (f u₀) (f v₀), u₀, v₀, hne, rfl⟩
    apply le_csInf hnonempty
    rintro d ⟨u, v, huv, rfl⟩
    exact h u v huv

/-- Vertex-vertex resolution is invariant under bijections of the vertex set. -/
theorem vertexVertexResolution_comp_equiv {V W : Type*} (e : V ≃ W) (f : W → ℍ) :
    vertexVertexResolution (f ∘ e) = vertexVertexResolution f := by
  unfold vertexVertexResolution
  congr 1
  ext d
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨e u, e v, e.injective.ne huv, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨e.symm u, e.symm v, e.symm.injective.ne huv, by simp⟩

/-- Vertex-vertex resolution is invariant under `PSL(2, ℝ)`. -/
theorem vertexVertexResolution_smul {V : Type*} (f : V → ℍ) (g : PSL(2, ℝ)) :
    vertexVertexResolution (fun v ↦ g • f v) = vertexVertexResolution f := by
  unfold vertexVertexResolution
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, (isometry_smul ℍ g).dist_eq]

/-- The **vertex-edge resolution** of a hyperbolic drawing `(G, f)`: the infimum of hyperbolic
distances from a vertex `f w` to a non-incident geodesic edge segment `geodesicSegment (f u) (f v)`.
-/
def vertexEdgeResolution {V : Type*} (G : SimpleGraph V) (f : V → ℍ) : ℝ :=
  sInf {d : ℝ | ∃ u v w : V, G.Adj u v ∧ w ≠ u ∧ w ≠ v ∧
    d = Metric.infDist (f w) (geodesicSegment (f u) (f v))}

/-- The vertex-edge resolution is always nonnegative. -/
theorem vertexEdgeResolution_nonneg {V : Type*} (G : SimpleGraph V) (f : V → ℍ) :
    0 ≤ vertexEdgeResolution G f := by
  apply Real.sInf_nonneg
  rintro d ⟨u, v, w, _, _, _, rfl⟩
  exact Metric.infDist_nonneg

/-- The vertex-edge resolution upper-bounds the distance from any vertex to any non-incident edge
segment. -/
theorem vertexEdgeResolution_le {V : Type*} {G : SimpleGraph V} {f : V → ℍ}
    {u v w : V} (huv : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    vertexEdgeResolution G f ≤ Metric.infDist (f w) (geodesicSegment (f u) (f v)) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨a, b, c, _, _, _, rfl⟩
    exact Metric.infDist_nonneg
  · exact ⟨u, v, w, huv, hwu, hwv, rfl⟩

/-- Distance to a set is invariant under hyperbolic isometries `PSL(2, ℝ)`. -/
theorem infDist_smul_set (g : PSL(2, ℝ)) (z : ℍ) (s : Set ℍ) :
    Metric.infDist (g • z) (g • s) = Metric.infDist z s := by
  rw [← Set.image_smul]
  exact Metric.infDist_image (isometry_smul ℍ g)

/-- Vertex-edge resolution is invariant under graph isomorphisms. -/
theorem vertexEdgeResolution_comp_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → ℍ) :
    vertexEdgeResolution G (f ∘ e) = vertexEdgeResolution H f := by
  unfold vertexEdgeResolution
  congr 1
  ext d
  constructor
  · rintro ⟨u, v, w, huv, hwu, hwv, rfl⟩
    exact ⟨e u, e v, e w, e.map_rel_iff.mpr huv, e.injective.ne hwu, e.injective.ne hwv, rfl⟩
  · rintro ⟨u, v, w, huv, hwu, hwv, rfl⟩
    refine ⟨e.symm u, e.symm v, e.symm w, e.symm.map_rel_iff.mpr huv,
      e.symm.injective.ne hwu, e.symm.injective.ne hwv, ?_⟩
    simp

/-- Vertex-edge resolution is invariant under `PSL(2, ℝ)`. -/
theorem vertexEdgeResolution_smul {V : Type*} (G : SimpleGraph V) (f : V → ℍ) (g : PSL(2, ℝ)) :
    vertexEdgeResolution G (fun v ↦ g • f v) = vertexEdgeResolution G f := by
  unfold vertexEdgeResolution
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, ← smul_geodesicSegment, infDist_smul_set]

/-- The **angular resolution** of a hyperbolic drawing `(G, f)`: the infimum of hyperbolic interior
angles between two distinct edges incident to a common vertex. -/
def angularResolution {V : Type*} (G : SimpleGraph V) (f : V → ℍ) : ℝ :=
  sInf {θ : ℝ | ∃ v u w : V, G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧
    θ = UpperHalfPlane.interiorAngle (f v) (f u) (f w)}

/-- The angular resolution is always nonnegative. -/
theorem angularResolution_nonneg {V : Type*} (G : SimpleGraph V) (f : V → ℍ) :
    0 ≤ angularResolution G f := by
  apply Real.sInf_nonneg
  rintro θ ⟨v, u, w, _, _, _, rfl⟩
  exact UpperHalfPlane.interiorAngle_nonneg _ _ _

/-- The angular resolution upper-bounds the angle between any two distinct edges incident to a
common vertex. -/
theorem angularResolution_le {V : Type*} {G : SimpleGraph V} {f : V → ℍ}
    {v u w : V} (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    angularResolution G f ≤ UpperHalfPlane.interiorAngle (f v) (f u) (f w) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro θ ⟨a, b, c, _, _, _, rfl⟩
    exact UpperHalfPlane.interiorAngle_nonneg _ _ _
  · exact ⟨v, u, w, hvu, hvw, huw, rfl⟩

/-- Angular resolution is invariant under graph isomorphisms. -/
theorem angularResolution_comp_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → ℍ) :
    angularResolution G (f ∘ e) = angularResolution H f := by
  unfold angularResolution
  congr 1
  ext θ
  constructor
  · rintro ⟨v, u, w, hvu, hvw, huw, rfl⟩
    exact ⟨e v, e u, e w, e.map_rel_iff.mpr hvu, e.map_rel_iff.mpr hvw, e.injective.ne huw, rfl⟩
  · rintro ⟨v, u, w, hvu, hvw, huw, rfl⟩
    refine ⟨e.symm v, e.symm u, e.symm w, e.symm.map_rel_iff.mpr hvu,
      e.symm.map_rel_iff.mpr hvw, e.symm.injective.ne huw, ?_⟩
    simp

/-- Angular resolution is invariant under `PSL(2, ℝ)` for injective vertex placements. -/
theorem angularResolution_smul {V : Type*} {G : SimpleGraph V} {f : V → ℍ}
    (hf : Function.Injective f) (g : PSL(2, ℝ)) :
    angularResolution G (fun v ↦ g • f v) = angularResolution G f := by
  unfold angularResolution
  congr 1
  ext θ
  constructor
  · rintro ⟨v, u, w, hvu, hvw, huw, rfl⟩
    refine ⟨v, u, w, hvu, hvw, huw, ?_⟩
    exact interiorAngle_smul g (hf.ne hvu.ne) (hf.ne hvw.ne)
  · rintro ⟨v, u, w, hvu, hvw, huw, rfl⟩
    refine ⟨v, u, w, hvu, hvw, huw, ?_⟩
    exact (interiorAngle_smul g (hf.ne hvu.ne) (hf.ne hvw.ne)).symm

/-! ### 3. Hyperbolic Triangles, Heights, and Inscribed Circles -/

/-- Three points `A, B, C : ℍ` are **hyperbolically non-collinear** if `A ≠ B` and `C` does not
lie on the geodesic line through `A` and `B`. -/
def NonCollinearH (A B C : ℍ) : Prop :=
  A ≠ B ∧ C ∉ Set.range (geodesicLine (geodesicBetween A B))

/-- First two vertices of a non-collinear triple are distinct. -/
theorem NonCollinearH.ne_ab {A B C : ℍ} (h : NonCollinearH A B C) : A ≠ B := h.1

/-- Third vertex of a non-collinear triple does not lie on the geodesic through the first two. -/
theorem NonCollinearH.notMem_range {A B C : ℍ} (h : NonCollinearH A B C) :
    C ∉ Set.range (geodesicLine (geodesicBetween A B)) := h.2

/-- Constructor for `NonCollinearH`. -/
theorem nonCollinearH_mk {A B C : ℍ} (hab : A ≠ B)
    (hC : C ∉ Set.range (geodesicLine (geodesicBetween A B))) : NonCollinearH A B C :=
  ⟨hab, hC⟩

/-- First and third vertices of a non-collinear triple are distinct. -/
theorem NonCollinearH.ne_ac {A B C : ℍ} (h : NonCollinearH A B C) : A ≠ C :=
  fun heq ↦ h.2 (heq ▸ mem_range_geodesicLine_geodesicBetween_left A B)

/-- Second and third vertices of a non-collinear triple are distinct. -/
theorem NonCollinearH.ne_bc {A B C : ℍ} (h : NonCollinearH A B C) : B ≠ C :=
  fun heq ↦ h.2 (heq ▸ mem_range_geodesicLine_geodesicBetween_right A B)

/-- Swapping the first two vertices preserves `NonCollinearH`. -/
theorem NonCollinearH.swap_left {A B C : ℍ} (h : NonCollinearH A B C) : NonCollinearH B A C :=
  ⟨h.1.symm, by rw [range_geodesicLine_geodesicBetween_swap]; exact h.2⟩

/-- Cyclic rotation preserves `NonCollinearH`. -/
theorem NonCollinearH.rotate {A B C : ℍ} (h : NonCollinearH A B C) : NonCollinearH B C A := by
  refine ⟨h.ne_bc, fun hA ↦ h.2 ?_⟩
  have heq := range_geodesicLine_eq_of_mem h.ne_ab
    (mem_range_geodesicLine_geodesicBetween_left A B)
    (mem_range_geodesicLine_geodesicBetween_right A B)
    hA (mem_range_geodesicLine_geodesicBetween_left B C)
  rw [heq]
  exact mem_range_geodesicLine_geodesicBetween_right B C

/-- Swapping the last two vertices preserves `NonCollinearH`. -/
theorem NonCollinearH.swap_right {A B C : ℍ} (h : NonCollinearH A B C) : NonCollinearH A C B :=
  h.swap_left.rotate

/-- `PSL(2, ℝ)` preserves `NonCollinearH`. -/
theorem NonCollinearH.smul {A B C : ℍ} (h : NonCollinearH A B C) (g : PSL(2, ℝ)) :
    NonCollinearH (g • A) (g • B) (g • C) := by
  refine ⟨fun heq ↦ h.1 (MulAction.injective g heq), ?_⟩
  rw [geodesicBetween_smul g h.1]
  rintro ⟨t, ht⟩
  rw [← smul_geodesicLine] at ht
  exact h.2 ⟨t, MulAction.injective g ht⟩

/-- A hyperbolic right triangle with right angle at `C` and legs `CA`, `CB`. -/
def IsRightTriangleH (A B C : ℍ) : Prop :=
  NonCollinearH A B C ∧ UpperHalfPlane.interiorAngle C A B = π / 2

/-- The vertices of a hyperbolic right triangle are non-collinear. -/
theorem IsRightTriangleH.nonCollinear {A B C : ℍ} (h : IsRightTriangleH A B C) :
    NonCollinearH A B C := h.1

/-- The right angle of a hyperbolic right triangle equals `π / 2`. -/
theorem IsRightTriangleH.right_angle {A B C : ℍ} (h : IsRightTriangleH A B C) :
    UpperHalfPlane.interiorAngle C A B = π / 2 := h.2

/-- Constructor for `IsRightTriangleH`. -/
theorem isRightTriangleH_mk {A B C : ℍ} (hnc : NonCollinearH A B C)
    (hang : UpperHalfPlane.interiorAngle C A B = π / 2) : IsRightTriangleH A B C :=
  ⟨hnc, hang⟩

/-- The **height** of a hyperbolic triangle `A B C`: the minimum hyperbolic distance from any
vertex to the opposite geodesic side segment. -/
def triangleHeight (A B C : ℍ) : ℝ :=
  min (Metric.infDist A (geodesicSegment B C))
    (min (Metric.infDist B (geodesicSegment C A)) (Metric.infDist C (geodesicSegment A B)))

/-- `triangleHeight` is nonnegative. -/
theorem triangleHeight_nonneg (A B C : ℍ) : 0 ≤ triangleHeight A B C :=
  le_min Metric.infDist_nonneg (le_min Metric.infDist_nonneg Metric.infDist_nonneg)

/-- `triangleHeight` is at most the distance from `A` to the opposite side `BC`. -/
theorem triangleHeight_le_infDist_bc (A B C : ℍ) :
    triangleHeight A B C ≤ Metric.infDist A (geodesicSegment B C) :=
  min_le_left _ _

/-- `triangleHeight` is at most the distance from `B` to the opposite side `CA`. -/
theorem triangleHeight_le_infDist_ca (A B C : ℍ) :
    triangleHeight A B C ≤ Metric.infDist B (geodesicSegment C A) :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `triangleHeight` is at most the distance from `C` to the opposite side `AB`. -/
theorem triangleHeight_le_infDist_ab (A B C : ℍ) :
    triangleHeight A B C ≤ Metric.infDist C (geodesicSegment A B) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- `triangleHeight` is at most `r` iff at least one vertex lies within distance `r` of its
opposite side. -/
theorem triangleHeight_le_iff {A B C : ℍ} {r : ℝ} :
    triangleHeight A B C ≤ r ↔
      Metric.infDist A (geodesicSegment B C) ≤ r ∨
      Metric.infDist B (geodesicSegment C A) ≤ r ∨
      Metric.infDist C (geodesicSegment A B) ≤ r := by
  simp only [triangleHeight, min_le_iff]

/-- `r ≤ triangleHeight A B C` iff every vertex is at distance at least `r` from its opposite
side. -/
theorem le_triangleHeight_iff {A B C : ℍ} {r : ℝ} :
    r ≤ triangleHeight A B C ↔
      r ≤ Metric.infDist A (geodesicSegment B C) ∧
      r ≤ Metric.infDist B (geodesicSegment C A) ∧
      r ≤ Metric.infDist C (geodesicSegment A B) := by
  simp only [triangleHeight, le_min_iff]

/-- `triangleHeight` is invariant under cyclic permutation of vertices. -/
theorem triangleHeight_rotate (A B C : ℍ) : triangleHeight B C A = triangleHeight A B C := by
  unfold triangleHeight
  rw [min_left_comm, min_comm (Metric.infDist C (geodesicSegment A B)), min_left_comm, min_assoc]

/-- `triangleHeight` is invariant under `PSL(2, ℝ)`. -/
theorem triangleHeight_smul (g : PSL(2, ℝ)) (A B C : ℍ) :
    triangleHeight (g • A) (g • B) (g • C) = triangleHeight A B C := by
  unfold triangleHeight
  simp only [← smul_geodesicSegment, infDist_smul_set]

/-- A hyperbolic circle centered at `I` of radius `r > 0` is **inscribed** in the hyperbolic
triangle `A B C` if the closed disk `closedBall I r` is contained in `triangle A B C` and touches
all three geodesic sides `AB`, `BC`, `CA` (i.e., `I` is at distance `r` from each side). -/
structure IsIncircle (A B C I : ℍ) (r : ℝ) : Prop where
  /-- The inradius is strictly positive. -/
  radius_pos : 0 < r
  /-- The closed disk lies inside the triangle. -/
  subset_triangle : Metric.closedBall I r ⊆ UpperHalfPlane.triangle A B C
  /-- The circle touches side `AB`. -/
  dist_ab : Metric.infDist I (geodesicSegment A B) = r
  /-- The circle touches side `BC`. -/
  dist_bc : Metric.infDist I (geodesicSegment B C) = r
  /-- The circle touches side `CA`. -/
  dist_ca : Metric.infDist I (geodesicSegment C A) = r

/-- `IsIncircle` is preserved under `PSL(2, ℝ)` isometries. -/
theorem IsIncircle.smul {A B C I : ℍ} {r : ℝ} (hnc : NonCollinearH A B C)
    (h : IsIncircle A B C I r) (g : PSL(2, ℝ)) :
    IsIncircle (g • A) (g • B) (g • C) (g • I) r where
  radius_pos := h.radius_pos
  subset_triangle := by
    intro z hz
    rw [← smul_triangle g hnc.ne_ab hnc.ne_bc hnc.ne_ac.symm]
    refine ⟨g⁻¹ • z, h.subset_triangle ?_, smul_inv_smul g z⟩
    rw [Metric.mem_closedBall] at hz ⊢
    have hd : dist (g • (g⁻¹ • z)) (g • I) = dist (g⁻¹ • z) I :=
      (isometry_smul ℍ g).dist_eq (g⁻¹ • z) I
    rw [smul_inv_smul] at hd
    rwa [← hd]
  dist_ab := by rw [← smul_geodesicSegment, infDist_smul_set, h.dist_ab]
  dist_bc := by rw [← smul_geodesicSegment, infDist_smul_set, h.dist_bc]
  dist_ca := by rw [← smul_geodesicSegment, infDist_smul_set, h.dist_ca]

/-! ### 4. Series-Parallel Graphs and Graph Bandwidth -/

universe u

/-- Two-terminal series composition of `(G₁, t₁)` and `(G₂, s₂)`, identifying `t₁` with `s₂`. -/
def seriesCompose {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) : SimpleGraph (V₁ ⊕ {v : V₂ // v ≠ s₂}) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G₁.Adj u v
    | Sum.inr u, Sum.inr v => G₂.Adj u.1 v.1
    | Sum.inl u, Sum.inr v => u = t₁ ∧ G₂.Adj s₂ v.1
    | Sum.inr u, Sum.inl v => v = t₁ ∧ G₂.Adj s₂ u.1
  symm := ⟨fun x y ↦ by
    cases x <;> cases y
    · exact fun h ↦ h.symm
    · exact fun h ↦ h
    · exact fun h ↦ h
    · exact fun h ↦ h.symm⟩
  loopless := ⟨fun x ↦ by
    cases x
    · exact G₁.loopless.irrefl _
    · exact G₂.loopless.irrefl _⟩

/-- Adjacency rules for `seriesCompose`. -/
theorem seriesCompose_adj_inl_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ : V₂} {u v : V₁} :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl u) (Sum.inl v) ↔ G₁.Adj u v := Iff.rfl

theorem seriesCompose_adj_inr_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ : V₂} {u v : {w : V₂ // w ≠ s₂}} :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr u) (Sum.inr v) ↔ G₂.Adj u.1 v.1 := Iff.rfl

theorem seriesCompose_adj_inl_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ : V₂} {u : V₁} {v : {w : V₂ // w ≠ s₂}} :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl u) (Sum.inr v) ↔ u = t₁ ∧ G₂.Adj s₂ v.1 := Iff.rfl

theorem seriesCompose_adj_inr_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ : V₂} {u : {w : V₂ // w ≠ s₂}} {v : V₁} :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr u) (Sum.inl v) ↔ v = t₁ ∧ G₂.Adj s₂ u.1 := Iff.rfl

/-- Two-terminal parallel composition of `(G₁, s₁, t₁)` and `(G₂, s₂, t₂)`, identifying `s₁` with
`s₂` and `t₁` with `t₂`. -/
def parallelCompose {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) : SimpleGraph (V₁ ⊕ {v : V₂ // v ≠ s₂ ∧ v ≠ t₂}) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => u ≠ v ∧ (G₁.Adj u v ∨
        ((u = s₁ ∧ v = t₁) ∨ (u = t₁ ∧ v = s₁)) ∧ G₂.Adj s₂ t₂)
    | Sum.inr u, Sum.inr v => G₂.Adj u.1 v.1
    | Sum.inl u, Sum.inr v => (u = s₁ ∧ G₂.Adj s₂ v.1) ∨ (u = t₁ ∧ G₂.Adj t₂ v.1)
    | Sum.inr u, Sum.inl v => (v = s₁ ∧ G₂.Adj s₂ u.1) ∨ (v = t₁ ∧ G₂.Adj t₂ u.1)
  symm := ⟨fun x y ↦ by
    cases x <;> cases y
    · rintro ⟨hne, h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h2⟩⟩
      · exact ⟨hne.symm, Or.inl h.symm⟩
      · exact ⟨hne.symm, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, h2⟩⟩
      · exact ⟨hne.symm, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, h2⟩⟩
    · exact fun h ↦ h
    · exact fun h ↦ h
    · exact fun h ↦ h.symm⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl u => rintro ⟨hne, _⟩; exact hne rfl
    | inr u => exact G₂.loopless.irrefl u.1⟩

/-- Adjacency rules for `parallelCompose`. -/
theorem parallelCompose_adj_inl_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {s₁ t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ t₂ : V₂} {u v : V₁} :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl u) (Sum.inl v) ↔
      u ≠ v ∧ (G₁.Adj u v ∨ ((u = s₁ ∧ v = t₁) ∨ (u = t₁ ∧ v = s₁)) ∧ G₂.Adj s₂ t₂) := Iff.rfl

theorem parallelCompose_adj_inr_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {s₁ t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ t₂ : V₂} {u v : {w : V₂ // w ≠ s₂ ∧ w ≠ t₂}} :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr u) (Sum.inr v) ↔ G₂.Adj u.1 v.1 := Iff.rfl

theorem parallelCompose_adj_inl_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {s₁ t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ t₂ : V₂} {u : V₁} {v : {w : V₂ // w ≠ s₂ ∧ w ≠ t₂}} :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl u) (Sum.inr v) ↔
      (u = s₁ ∧ G₂.Adj s₂ v.1) ∨ (u = t₁ ∧ G₂.Adj t₂ v.1) := Iff.rfl

theorem parallelCompose_adj_inr_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {s₁ t₁ : V₁}
    {G₂ : SimpleGraph V₂} {s₂ t₂ : V₂} {u : {w : V₂ // w ≠ s₂ ∧ w ≠ t₂}} {v : V₁} :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr u) (Sum.inl v) ↔
      (v = s₁ ∧ G₂.Adj s₂ u.1) ∨ (v = t₁ ∧ G₂.Adj t₂ u.1) := Iff.rfl

/-- Inductive characterization of **two-terminal series-parallel** simple graphs: generated from
`K₂` by graph isomorphisms, series compositions, and parallel compositions. -/
inductive IsTwoTerminalSeriesParallel : ∀ {V : Type u}, SimpleGraph V → V → V → Prop where
  | edge {V : Type u} {G : SimpleGraph V} {s t : V} (hst : s ≠ t)
      (e : G ≃g completeGraph (Fin 2)) : IsTwoTerminalSeriesParallel G s t
  | iso {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂} (e : G₁ ≃g G₂) (hs : e s₁ = s₂) (ht : e t₁ = t₂) :
      IsTwoTerminalSeriesParallel G₁ s₁ t₁ → IsTwoTerminalSeriesParallel G₂ s₂ t₂
  | series {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂)
      (hne₂ : s₂ ≠ t₂) :
      IsTwoTerminalSeriesParallel (seriesCompose G₁ t₁ G₂ s₂)
        (Sum.inl s₁) (Sum.inr ⟨t₂, hne₂.symm⟩)
  | parallel {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂) :
      IsTwoTerminalSeriesParallel (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂) (Sum.inl s₁) (Sum.inl t₁)

/-- A simple graph `G` is **series-parallel** if it is two-terminal series-parallel for some pair
of terminals `s, t`. -/
def IsSeriesParallel {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ s t : V, IsTwoTerminalSeriesParallel G s t

/-- Characterization of `IsSeriesParallel`. -/
theorem isSeriesParallel_iff {V : Type u} {G : SimpleGraph V} :
    IsSeriesParallel G ↔ ∃ s t : V, IsTwoTerminalSeriesParallel G s t := Iff.rfl

/-- A simple graph `G` has **bandwidth at most `k`** if there is a bijection `v : Fin n ≃ V` such
that `|i - j| ≤ k` for every edge `G.Adj (v i) (v j)`. -/
def HasBandwidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (v : Fin n ≃ V),
    ∀ ⦃i j : Fin n⦄, G.Adj (v i) (v j) → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k

/-- Characterization of `HasBandwidthLe`. -/
theorem hasBandwidthLe_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasBandwidthLe G k ↔
      ∃ (n : ℕ) (v : Fin n ≃ V),
        ∀ ⦃i j : Fin n⦄, G.Adj (v i) (v j) → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k := Iff.rfl

/-- The **bandwidth** of a finite simple graph `G`: the minimum `k` with `HasBandwidthLe G k`. -/
def graphBandwidth {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasBandwidthLe G k}

/-- `graphBandwidth G ≤ k` iff `HasBandwidthLe G k`. -/
theorem graphBandwidth_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    graphBandwidth G ≤ k ↔ HasBandwidthLe G k := by
  let _ := Fintype.ofFinite V
  have hne : {m : ℕ | HasBandwidthLe G m}.Nonempty :=
    ⟨Fintype.card V, Fintype.card V, (Fintype.equivFin V).symm, fun i j _ ↦ by
      have hi := i.isLt; have hj := j.isLt; omega⟩
  constructor
  · intro hk
    obtain ⟨n, v, hv⟩ := Nat.sInf_mem hne
    exact ⟨n, v, fun i j hij ↦ (hv hij).trans hk⟩
  · exact fun hk ↦ Nat.sInf_le hk

/-! ### 5. Graph Families (Sections 2 and 4) -/

/-- The **maximal planar nested triangles graph** on `3k` vertices (`Fin k × Fin 3`), consisting
of `k` concentric triangles `T_0, …, T_{k-1}` with 6 triangulating edges between each consecutive
pair `T_i` and `T_{i+1}` (Section 2, Theorem 2). -/
def nestedTrianglesGraph (k : ℕ) : SimpleGraph (Fin k × Fin 3) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
    (p.1.val + 1 = q.1.val ∧ (q.2 = p.2 ∨ q.2 = p.2 + 1)) ∨
    (q.1.val + 1 = p.1.val ∧ (p.2 = q.2 ∨ p.2 = q.2 + 1))
  symm := ⟨fun _ _ ↦ by
    rintro (⟨h1, h2⟩ | h | h)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ ↦ by
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega⟩

/-- Adjacency characterization for `nestedTrianglesGraph`. -/
theorem nestedTrianglesGraph_adj {k : ℕ} {p q : Fin k × Fin 3} :
    (nestedTrianglesGraph k).Adj p q ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
      (p.1.val + 1 = q.1.val ∧ (q.2 = p.2 ∨ q.2 = p.2 + 1)) ∨
      (q.1.val + 1 = p.1.val ∧ (p.2 = q.2 ∨ p.2 = q.2 + 1)) :=
  Iff.rfl

/-- The `n × n` square **grid graph** `pathGraph n □ pathGraph n` on `Fin n × Fin n`
(Section 4.2, Theorem 5). -/
abbrev gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n)

/-- The complete tripartite graph `K_{1,1,m}` on `Fin (m + 2)` (Section 4.1, Figure 4):
terminals `0` and `1` are adjacent to each other and to every vertex `j ≥ 2`, with no edges
between vertices `≥ 2`. -/
def completeTripartiteOneOne (m : ℕ) : SimpleGraph (Fin (m + 2)) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `completeTripartiteOneOne`. -/
theorem completeTripartiteOneOne_adj {m : ℕ} {u v : Fin (m + 2)} :
    (completeTripartiteOneOne m).Adj u v ↔ u ≠ v ∧ (u.val < 2 ∨ v.val < 2) :=
  Iff.rfl

/-- Helper vertex type for the bounded-bandwidth series-parallel triangle-chain graph on
`2 + 6k + r` vertices: two terminals `s` (`0`) and `t` (`1`), three parallel branches each
carrying a chain of `k` triangles between its anchor `a_b` and `t`, plus `r` parallel degree-2
padding vertices between `a_0` and `t`. -/
def spTriangleChainAux (k r : ℕ) : SimpleGraph (Fin (2 + 6 * k + r)) where
  Adj u v :=
    let isBase (x y : ℕ) : Prop :=
      -- Terminal edge s - t (0 - 1)
      (x = 0 ∧ y = 1) ∨
      -- For each branch b ∈ {0, 1, 2}, branch starts at offset 2 + 2*k*b:
      --   spine vertices u_{b,j} at 2 + 2*k*b + 2*j (0 ≤ j < k), with u_{b,0} = a_b
      --   peak vertices  w_{b,j} at 2 + 2*k*b + 2*j + 1 (0 ≤ j < k)
      -- Edges: s - a_b, a_b - t, and for each 0 ≤ j < k, triangle (u_{b,j}, w_{b,j}, u_{b,j+1})
      -- where u_{b,k} := t (= 1).
      (∃ b : Fin 3,
        let off := 2 + 2 * k * b.val
        (x = 0 ∧ y = off) ∨
        (x = 1 ∧ y = off) ∨
        ∃ j : Fin k,
          let uj := off + 2 * j.val
          let wj := off + 2 * j.val + 1
          let unext := if j.val + 1 < k then off + 2 * (j.val + 1) else 1
          (x = uj ∧ y = wj) ∨ (x = wj ∧ y = unext) ∨ (x = uj ∧ y = unext)) ∨
      -- Padding vertices z_m at 2 + 6*k + m (0 ≤ m < r), each adjacent to a_0 (= 2) and t (= 1)
      (∃ m : Fin r,
        let zm := 2 + 6 * k + m.val
        (x = 2 ∧ y = zm) ∨ (x = 1 ∧ y = zm))
    u ≠ v ∧ (isBase u.val v.val ∨ isBase v.val u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `spTriangleChainAux`. -/
theorem spTriangleChainAux_adj {k r : ℕ} {u v : Fin (2 + 6 * k + r)} :
    (spTriangleChainAux k r).Adj u v ↔
      let isBase (x y : ℕ) : Prop :=
        (x = 0 ∧ y = 1) ∨
        (∃ b : Fin 3,
          let off := 2 + 2 * k * b.val
          (x = 0 ∧ y = off) ∨ (x = 1 ∧ y = off) ∨
          ∃ j : Fin k,
            let uj := off + 2 * j.val
            let wj := off + 2 * j.val + 1
            let unext := if j.val + 1 < k then off + 2 * (j.val + 1) else 1
            (x = uj ∧ y = wj) ∨ (x = wj ∧ y = unext) ∨ (x = uj ∧ y = unext)) ∨
        (∃ m : Fin r,
          let zm := 2 + 6 * k + m.val
          (x = 2 ∧ y = zm) ∨ (x = 1 ∧ y = zm))
      u ≠ v ∧ (isBase u.val v.val ∨ isBase v.val u.val) := Iff.rfl

/-- An `n`-vertex **bounded-bandwidth series-parallel graph** witnessing Theorem 4 (`thm:serpar`):
for `n < 8` it uses `K_{1,1,n-2}` (already bounded bandwidth), and for `n ≥ 8` it uses the
3-branch series-parallel triangle-chain graph `spTriangleChainAux k r` with `k = (n - 2) / 6 ≥ 1`
and `r = (n - 2) % 6`, reindexed to `Fin n`. -/
def boundedBandwidthSPGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if h : 8 ≤ n then
    let k := (n - 2) / 6
    let r := (n - 2) % 6
    (spTriangleChainAux k r).comap (finCongr (by omega : n = 2 + 6 * k + r))
  else if h3 : 2 ≤ n then
    (completeTripartiteOneOne (n - 2)).comap (finCongr (by omega : n = (n - 2) + 2))
  else
    ⊥

/-- For `8 ≤ n`, `boundedBandwidthSPGraph n` is `spTriangleChainAux ((n - 2) / 6) ((n - 2) % 6)`. -/
theorem boundedBandwidthSPGraph_of_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    boundedBandwidthSPGraph n =
      (spTriangleChainAux ((n - 2) / 6) ((n - 2) % 6)).comap
        (finCongr (by omega : n = 2 + 6 * ((n - 2) / 6) + (n - 2) % 6)) := by
  simp [boundedBandwidthSPGraph, hn]

/-- For `2 ≤ n < 8`, `boundedBandwidthSPGraph n` is `completeTripartiteOneOne (n - 2)`. -/
theorem boundedBandwidthSPGraph_of_lt_eight {n : ℕ} (h2 : 2 ≤ n) (h8 : n < 8) :
    boundedBandwidthSPGraph n =
      (completeTripartiteOneOne (n - 2)).comap (finCongr (by omega : n = (n - 2) + 2)) := by
  have h8' : ¬ 8 ≤ n := by omega
  simp [boundedBandwidthSPGraph, h8', h2]

/-! ### 6. Bold Hyperbolic Drawings (Section 5) -/

/-- The hyperbolic disk of radius `r` centered at `z`. -/
def vertexDisk (z : ℍ) (r : ℝ) : Set ℍ :=
  Metric.closedBall z r

/-- Membership characterization for `vertexDisk`. -/
theorem mem_vertexDisk_iff {z w : ℍ} {r : ℝ} :
    w ∈ vertexDisk z r ↔ dist w z ≤ r :=
  Metric.mem_closedBall

/-- The thickened hyperbolic line segment of full width `w` (i.e., closed `(w/2)`-neighborhood of
`geodesicSegment z₁ z₂`). -/
def edgeStrip (z₁ z₂ : ℍ) (w : ℝ) : Set ℍ :=
  {z : ℍ | Metric.infDist z (geodesicSegment z₁ z₂) ≤ w / 2}

/-- Membership characterization for `edgeStrip`. -/
theorem mem_edgeStrip_iff {z₁ z₂ z : ℍ} {w : ℝ} :
    z ∈ edgeStrip z₁ z₂ w ↔ Metric.infDist z (geodesicSegment z₁ z₂) ≤ w / 2 :=
  Iff.rfl

/-- Every thickened hyperbolic edge strip is closed. -/
theorem isClosed_edgeStrip (z₁ z₂ : ℍ) (w : ℝ) : IsClosed (edgeStrip z₁ z₂ w) :=
  isClosed_le (Metric.continuous_infDist_pt _) continuous_const

/-- A **bold hyperbolic drawing** of a simple graph `G` (Section 5, following van Kreveld 2011):
vertices are drawn as hyperbolic disks of radius `vertexRadius > 0`, edges as thickened hyperbolic
geodesic segments of width `edgeWidth` with `0 < edgeWidth < vertexRadius`, and every vertex disk
and every thickened edge has a visible boundary point not covered by any other feature. -/
structure BoldHyperbolicDrawing {V : Type*} (G : SimpleGraph V) where
  /-- Hyperbolic center of each vertex disk. -/
  center : V → ℍ
  /-- Distinct vertices have distinct centers. -/
  injective : Function.Injective center
  /-- Common radius of all vertex disks. -/
  vertexRadius : ℝ
  /-- Common width of all thickened edges. -/
  edgeWidth : ℝ
  /-- Edge width is strictly positive. -/
  edgeWidth_pos : 0 < edgeWidth
  /-- Edge width is strictly less than the vertex radius. -/
  edgeWidth_lt_vertexRadius : edgeWidth < vertexRadius
  /-- Every vertex disk has a boundary point not covered by any other vertex disk or any edge
  strip. -/
  vertex_visible : ∀ v : V, ∃ z ∈ frontier (vertexDisk (center v) vertexRadius),
    (∀ u : V, u ≠ v → z ∉ vertexDisk (center u) vertexRadius) ∧
    (∀ a b : V, G.Adj a b → z ∉ edgeStrip (center a) (center b) edgeWidth)
  /-- Every thickened edge has a boundary point not covered by any vertex disk or any other edge
  strip. -/
  edge_visible : ∀ ⦃u v : V⦄, G.Adj u v →
    ∃ z ∈ frontier (edgeStrip (center u) (center v) edgeWidth),
      (∀ x : V, z ∉ vertexDisk (center x) vertexRadius) ∧
      (∀ a b : V, G.Adj a b → s(a, b) ≠ s(u, v) →
        z ∉ edgeStrip (center a) (center b) edgeWidth)

end Papers.arxiv_2108_07441
