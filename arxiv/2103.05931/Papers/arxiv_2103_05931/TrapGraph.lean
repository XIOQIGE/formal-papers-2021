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

public import Papers.arxiv_2103_05931.VerticalDecomp
public import Papers.arxiv_2103_05931.GeodesicInfra
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# Vertical Portals, Trapezoid Adjacency Graph, and Geodesic Infrastructure

This module builds on the vertical trapezoidal decomposition (`VerticalDecomp.lean`) to establish:

1. **Vertical portals and adjacency graph (`trapRightAdj`, `trapGraph`, `openPortal`,
   `closedPortal`)**: `P.interiorFreeSpace` is partitioned into open trapezoids and open vertical
   portals; `P.trapGraph hgen` is connected, has left-degree `≤ 2` and right-degree `≤ 2` (maximum
   degree `≤ 4`), and is topologically planar (`IsTopologicallyPlanar`).
2. **Geodesic infrastructure (`subRegion`, `intrinsicEDist_ne_top`, `continuous_geodesicDist`,
   `exists_geodesicCurve`, `exists_isGeodesicProjection`)**: finite intrinsic distance, continuous
   geodesic distance, existence of geodesics, and existence of geodesic projections on every
   connected trapezoid subregion, every `PolygonalDomain`, and every `SimplePolygonDomain`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2103_05931

/-! ### 1. Vertical Portals and Trapezoid Adjacency Graph -/

section PortalsAndGraph

/-- Bottom y-coordinate on the left vertical edge of active trapezoid `τ`. -/
noncomputable def PolygonalDomain.yBotLeft (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : ℝ := P.edgeY (P.botEdge hgen τ) (P.slabLeft τ.1.1)

/-- Top y-coordinate on the left vertical edge of active trapezoid `τ`. -/
noncomputable def PolygonalDomain.yTopLeft (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : ℝ := P.edgeY (P.topEdge hgen τ) (P.slabLeft τ.1.1)

/-- Bottom y-coordinate on the right vertical edge of active trapezoid `τ`. -/
noncomputable def PolygonalDomain.yBotRight (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : ℝ := P.edgeY (P.botEdge hgen τ) (P.slabRight τ.1.1)

/-- Top y-coordinate on the right vertical edge of active trapezoid `τ`. -/
noncomputable def PolygonalDomain.yTopRight (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : ℝ := P.edgeY (P.topEdge hgen τ) (P.slabRight τ.1.1)

theorem PolygonalDomain.yBotLeft_eq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) :
    P.yBotLeft hgen τ = P.edgeY (P.botEdge hgen τ) (P.slabLeft τ.1.1) := by rfl

theorem PolygonalDomain.yTopLeft_eq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) :
    P.yTopLeft hgen τ = P.edgeY (P.topEdge hgen τ) (P.slabLeft τ.1.1) := by rfl

theorem PolygonalDomain.yBotRight_eq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) :
    P.yBotRight hgen τ = P.edgeY (P.botEdge hgen τ) (P.slabRight τ.1.1) := by rfl

theorem PolygonalDomain.yTopRight_eq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) :
    P.yTopRight hgen τ = P.edgeY (P.topEdge hgen τ) (P.slabRight τ.1.1) := by rfl

/-- Directed left-to-right adjacency between active trapezoids in consecutive slabs sharing a
nondegenerate vertical portal. -/
def PolygonalDomain.trapRightAdj (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) : Prop :=
  τ₁.1.1.1 + 1 = τ₂.1.1.1 ∧
    max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) <
      min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂)

theorem PolygonalDomain.trapRightAdj_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) :
    P.trapRightAdj hgen τ₁ τ₂ ↔
      τ₁.1.1.1 + 1 = τ₂.1.1.1 ∧
        max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) <
          min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) := by rfl

/-- The undirected **trapezoid adjacency graph** of `(P, hgen)`. -/
def PolygonalDomain.trapGraph (P : PolygonalDomain) (hgen : P.HasGenericVertices) :
    SimpleGraph (P.ActiveTrap hgen) where
  Adj τ₁ τ₂ := P.trapRightAdj hgen τ₁ τ₂ ∨ P.trapRightAdj hgen τ₂ τ₁
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun τ h ↦ by rcases h with h | h <;> exact absurd h.1 (by omega)⟩

theorem PolygonalDomain.trapGraph_adj_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) :
    (P.trapGraph hgen).Adj τ₁ τ₂ ↔
      P.trapRightAdj hgen τ₁ τ₂ ∨ P.trapRightAdj hgen τ₂ τ₁ := by rfl

/-- Open vertical portal shared by right-adjacent trapezoids `τ₁, τ₂`. -/
noncomputable def PolygonalDomain.openPortal (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) : Set ℂ :=
  {z : ℂ | z.re = P.slabRight τ₁.1.1 ∧
    max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) < z.im ∧
    z.im < min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂)}

/-- Closed vertical portal shared by right-adjacent trapezoids `τ₁, τ₂`. -/
noncomputable def PolygonalDomain.closedPortal (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) : Set ℂ :=
  {z : ℂ | z.re = P.slabRight τ₁.1.1 ∧
    max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) ≤ z.im ∧
    z.im ≤ min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂)}

theorem PolygonalDomain.mem_openPortal_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) (z : ℂ) :
    z ∈ P.openPortal hgen τ₁ τ₂ ↔
      z.re = P.slabRight τ₁.1.1 ∧
      max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) < z.im ∧
      z.im < min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) := by rfl

theorem PolygonalDomain.mem_closedPortal_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) (z : ℂ) :
    z ∈ P.closedPortal hgen τ₁ τ₂ ↔
      z.re = P.slabRight τ₁.1.1 ∧
      max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) ≤ z.im ∧
      z.im ≤ min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) := by rfl

/-- Midpoint of the open portal between right-adjacent trapezoids `τ₁, τ₂`. -/
noncomputable def PolygonalDomain.portalMid (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) : ℂ :=
  ⟨P.slabRight τ₁.1.1,
    (max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) +
      min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂)) / 2⟩

theorem PolygonalDomain.portalMid_mem_openPortal (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {τ₁ τ₂ : P.ActiveTrap hgen} (h : P.trapRightAdj hgen τ₁ τ₂) :
    P.portalMid hgen τ₁ τ₂ ∈ P.openPortal hgen τ₁ τ₂ := by
  refine ⟨rfl, ?_, ?_⟩ <;> dsimp only [PolygonalDomain.portalMid] <;> linarith [h.2]

theorem PolygonalDomain.closedPortal_eq_inter_closedTrap (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {τ₁ τ₂ : P.ActiveTrap hgen} (h : P.trapRightAdj hgen τ₁ τ₂) :
    P.closedPortal hgen τ₁ τ₂ = P.closedTrap hgen τ₁ ∩ P.closedTrap hgen τ₂ := by
  have hx : P.slabRight τ₁.1.1 = P.slabLeft τ₂.1.1 := P.slabRight_eq_slabLeft_succ h.1
  ext z
  simp only [PolygonalDomain.mem_closedPortal_iff, Set.mem_inter_iff,
    PolygonalDomain.mem_closedTrap_iff, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hre, ⟨hb1, hb2⟩, ⟨ht1, ht2⟩⟩
    refine ⟨⟨?_, hre.le, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [P.slabLeft_lt_slabRight τ₁.1.1]
    · rw [hre]; exact hb1
    · rw [hre]; exact ht1
    · linarith
    · linarith [P.slabLeft_lt_slabRight τ₂.1.1]
    · rw [hre, hx]; exact hb2
    · rw [hre, hx]; exact ht2
  · rintro ⟨⟨_, hle1, hb1, ht1⟩, ⟨hle2, _, hb2, ht2⟩⟩
    have hre : z.re = P.slabRight τ₁.1.1 := le_antisymm hle1 (by linarith)
    refine ⟨hre, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rwa [hre] at hb1
    · rwa [hre, hx] at hb2
    · rwa [hre] at ht1
    · rwa [hre, hx] at ht2

/-- Every open portal point has an open neighborhood contained in
`openTrap τ₁ ∪ openPortal τ₁ τ₂ ∪ openTrap τ₂`, and lies in `P.interiorFreeSpace`. -/
theorem PolygonalDomain.openPortal_mem_interior_and_nhds (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {τ₁ τ₂ : P.ActiveTrap hgen} (h : P.trapRightAdj hgen τ₁ τ₂)
    {z : ℂ} (hz : z ∈ P.openPortal hgen τ₁ τ₂) :
    z ∈ P.interiorFreeSpace ∧
      ∃ r > 0, Metric.ball z r ⊆
        P.openTrap hgen τ₁ ∪ P.openPortal hgen τ₁ τ₂ ∪ P.openTrap hgen τ₂ := by
  have hx : P.slabRight τ₁.1.1 = P.slabLeft τ₂.1.1 := P.slabRight_eq_slabLeft_succ h.1
  have hzre : z.re = P.slabRight τ₁.1.1 := hz.1
  have hb1 : P.edgeY (P.botEdge hgen τ₁) z.re < z.im := by
    rw [hzre]; exact (le_max_left _ _).trans_lt hz.2.1
  have hb2 : P.edgeY (P.botEdge hgen τ₂) z.re < z.im := by
    rw [hzre, hx]; exact (le_max_right _ _).trans_lt hz.2.1
  have ht1 : z.im < P.edgeY (P.topEdge hgen τ₁) z.re := by
    rw [hzre]; exact hz.2.2.trans_le (min_le_left _ _)
  have ht2 : z.im < P.edgeY (P.topEdge hgen τ₂) z.re := by
    rw [hzre, hx]; exact hz.2.2.trans_le (min_le_right _ _)
  let U : Set ℂ :=
    {w : ℂ | P.slabLeft τ₁.1.1 < w.re ∧ w.re < P.slabRight τ₂.1.1 ∧
      P.edgeY (P.botEdge hgen τ₁) w.re < w.im ∧ w.im < P.edgeY (P.topEdge hgen τ₁) w.re ∧
      P.edgeY (P.botEdge hgen τ₂) w.re < w.im ∧ w.im < P.edgeY (P.topEdge hgen τ₂) w.re}
  have hU_open : IsOpen U := by
    have o1 : IsOpen {w : ℂ | P.slabLeft τ₁.1.1 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen {w : ℂ | w.re < P.slabRight τ₂.1.1} :=
      isOpen_lt Complex.continuous_re continuous_const
    have o3 : IsOpen {w : ℂ | P.edgeY (P.botEdge hgen τ₁) w.re < w.im} :=
      isOpen_lt ((P.continuous_edgeY (P.botEdge hgen τ₁)).comp Complex.continuous_re)
        Complex.continuous_im
    have o4 : IsOpen {w : ℂ | w.im < P.edgeY (P.topEdge hgen τ₁) w.re} :=
      isOpen_lt Complex.continuous_im
        ((P.continuous_edgeY (P.topEdge hgen τ₁)).comp Complex.continuous_re)
    have o5 : IsOpen {w : ℂ | P.edgeY (P.botEdge hgen τ₂) w.re < w.im} :=
      isOpen_lt ((P.continuous_edgeY (P.botEdge hgen τ₂)).comp Complex.continuous_re)
        Complex.continuous_im
    have o6 : IsOpen {w : ℂ | w.im < P.edgeY (P.topEdge hgen τ₂) w.re} :=
      isOpen_lt Complex.continuous_im
        ((P.continuous_edgeY (P.topEdge hgen τ₂)).comp Complex.continuous_re)
    convert ((((o1.inter o2).inter o3).inter o4).inter o5).inter o6 using 1
    ext w
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  have hzU : z ∈ U :=
    ⟨by linarith [P.slabLeft_lt_slabRight τ₁.1.1],
      by linarith [P.slabLeft_lt_slabRight τ₂.1.1], hb1, ht1, hb2, ht2⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z hzU
  have hU_sub : U ⊆ P.openTrap hgen τ₁ ∪ P.openPortal hgen τ₁ τ₂ ∪ P.openTrap hgen τ₂ := by
    intro w hw
    rcases lt_trichotomy w.re (P.slabRight τ₁.1.1) with hlt | heq | hgt
    · left; left
      exact (P.mem_openTrap_iff hgen τ₁ w).mpr ⟨hw.1, hlt, hw.2.2.1, hw.2.2.2.1⟩
    · left; right
      refine ⟨heq, max_lt ?_ ?_, lt_min ?_ ?_⟩
      · have := hw.2.2.1; rwa [heq] at this
      · have := hw.2.2.2.2.1; rwa [heq, hx] at this
      · have := hw.2.2.2.1; rwa [heq] at this
      · have := hw.2.2.2.2.2; rwa [heq, hx] at this
    · right
      exact (P.mem_openTrap_iff hgen τ₂ w).mpr ⟨by linarith, hw.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩
  have hz_not_bd : z ∉ P.boundary := by
    intro hbd
    rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
    obtain ⟨e, he⟩ := hbd
    obtain ⟨⟨hx_min, hx_max⟩, hy_eq⟩ := (P.mem_edgeSet_iff_eq_edgeY hgen e z).mp he
    have hlt_e := P.edgeXMin_lt_edgeXMax hgen e
    rcases lt_or_ge (P.edgeXMin e) (P.slabRight τ₁.1.1) with h1 | h1
    · have hcross : e ∈ P.slabEdges τ₁.1.1 := by
        rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff]
        have hmin_le : P.edgeXMin e ≤ P.slabLeft τ₁.1.1 := by
          by_contra hgt; push Not at hgt
          exact P.notMem_xCoords_of_mem_slab τ₁.1.1 hgt h1 (P.edgeXMin_mem_xCoords e)
        exact ⟨hmin_le, by linarith⟩
      obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen τ₁.1.1 hcross
      have hτ₁_lt : τ₁.1.2.1 < (P.slabEdges τ₁.1.1).card - 1 := τ₁.1.2.2
      have hk_lt : k.1 < (P.slabEdges τ₁.1.1).card := k.2
      by_cases hk : k.1 ≤ τ₁.1.2.1
      · have hle := P.slabEdge_mono_Icc hgen τ₁.1.1 (j₁ := k) (j₂ := ⟨τ₁.1.2.1, by omega⟩)
          (Fin.le_def.mpr hk) (P.slabLeft_lt_slabRight τ₁.1.1).le le_rfl
        rw [← P.botEdge_eq_slabEdge hgen τ₁ (by omega)] at hle
        rw [hzre] at hy_eq hb1
        linarith
      · have hge := P.slabEdge_mono_Icc hgen τ₁.1.1 (j₁ := ⟨τ₁.1.2.1 + 1, by omega⟩) (j₂ := k)
          (Fin.le_def.mpr (by dsimp only; omega)) (P.slabLeft_lt_slabRight τ₁.1.1).le le_rfl
        rw [← P.topEdge_eq_slabEdge hgen τ₁ (by omega)] at hge
        rw [hzre] at hy_eq ht1
        linarith
    · have hgt2 : P.slabLeft τ₂.1.1 < P.edgeXMax e := by linarith
      have hcross : e ∈ P.slabEdges τ₂.1.1 := by
        rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff]
        have hmax_ge : P.slabRight τ₂.1.1 ≤ P.edgeXMax e := by
          by_contra hlt; push Not at hlt
          exact P.notMem_xCoords_of_mem_slab τ₂.1.1 hgt2 hlt (P.edgeXMax_mem_xCoords e)
        exact ⟨by linarith, hmax_ge⟩
      obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen τ₂.1.1 hcross
      have hτ₂_lt : τ₂.1.2.1 < (P.slabEdges τ₂.1.1).card - 1 := τ₂.1.2.2
      have hk_lt : k.1 < (P.slabEdges τ₂.1.1).card := k.2
      by_cases hk : k.1 ≤ τ₂.1.2.1
      · have hle := P.slabEdge_mono_Icc hgen τ₂.1.1 (j₁ := k) (j₂ := ⟨τ₂.1.2.1, by omega⟩)
          (Fin.le_def.mpr hk) le_rfl (P.slabLeft_lt_slabRight τ₂.1.1).le
        rw [← P.botEdge_eq_slabEdge hgen τ₂ (by omega)] at hle
        rw [hzre, hx] at hy_eq hb2
        linarith
      · have hge := P.slabEdge_mono_Icc hgen τ₂.1.1 (j₁ := ⟨τ₂.1.2.1 + 1, by omega⟩) (j₂ := k)
          (Fin.le_def.mpr (by dsimp only; omega)) le_rfl (P.slabLeft_lt_slabRight τ₂.1.1).le
        rw [← P.topEdge_eq_slabEdge hgen τ₂ (by omega)] at hge
        rw [hzre, hx] at hy_eq ht2
        linarith
  have hz_int : z ∈ P.interiorFreeSpace := by
    by_contra hnot
    let V : Set ℂ := (P.outer.region)ᶜ ∪ ⋃ i : Fin P.numHoles, (P.holes i).interior
    have hV_open : IsOpen V :=
      P.outer.isCompact_region.isClosed.isOpen_compl.union
        (isOpen_iUnion fun i ↦ by
          rw [SimplePolygonDomain.interior_eq_jordanInside]
          exact (P.holes i).isJordanCurve_boundary.isOpen_jordanInside)
    have hzV : z ∈ V := by
      rw [PolygonalDomain.boundary_eq_union, Set.mem_union, not_or] at hz_not_bd
      by_cases hreg : z ∈ P.outer.region
      · have hz_out_int : z ∈ P.outer.interior := by
          rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
          exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hreg, hz_not_bd.1⟩
        have hex : ∃ i : Fin P.numHoles, z ∈ (P.holes i).region := by
          by_contra hnone; push Not at hnone
          exact hnot ((P.mem_interiorFreeSpace_iff).mpr ⟨hz_out_int, hnone⟩)
        obtain ⟨i, hi⟩ := hex
        right
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
        exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hi,
          fun h ↦ hz_not_bd.2 (Set.mem_iUnion.mpr ⟨i, h⟩)⟩
      · left; exact hreg
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hV_open z hzV
    let δ : ℝ := min r r' / 2
    have hδ_pos : 0 < δ := by positivity
    let w : ℂ := ⟨z.re - δ, z.im⟩
    have hdist_wz : dist w z < min r r' := by
      rw [Complex.dist_eq, Complex.norm_def]
      have hsq : Complex.normSq (w - z) = δ ^ 2 := by
        simp [Complex.normSq_apply, w]; ring
      rw [hsq, Real.sqrt_sq hδ_pos.le]
      dsimp only [δ]; linarith [lt_min hr_pos hr'_pos]
    have hwU : w ∈ U := hr_sub (hdist_wz.trans_le (min_le_left _ _))
    have hw_τ₁ : w ∈ P.openTrap hgen τ₁ :=
      (P.mem_openTrap_iff hgen τ₁ w).mpr
        ⟨hwU.1, by change z.re - δ < P.slabRight τ₁.1.1; linarith, hwU.2.2.1, hwU.2.2.2.1⟩
    have hw_int : w ∈ P.interiorFreeSpace := P.openTrap_subset_interiorFreeSpace hgen τ₁ hw_τ₁
    have hw_V : w ∈ V := hr'_sub (hdist_wz.trans_le (min_le_right _ _))
    rw [P.mem_interiorFreeSpace_iff] at hw_int
    rcases hw_V with hout | hhole
    · exact hout (SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hw_int.1))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhole
      exact hw_int.2 i (SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hi))
  exact ⟨hz_int, r, hr_pos, hr_sub.trans hU_sub⟩

theorem PolygonalDomain.isOpen_openTrap_union_portal (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {τ₁ τ₂ : P.ActiveTrap hgen} (h : P.trapRightAdj hgen τ₁ τ₂) :
    IsOpen (P.openTrap hgen τ₁ ∪ P.openPortal hgen τ₁ τ₂ ∪ P.openTrap hgen τ₂) := by
  rw [Metric.isOpen_iff]
  intro z hz
  rcases hz with (h1 | hp) | h2
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (P.isOpen_openTrap hgen τ₁) z h1
    exact ⟨r, hr, hsub.trans (Set.subset_union_left.trans Set.subset_union_left)⟩
  · exact (P.openPortal_mem_interior_and_nhds hgen h hp).2
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (P.isOpen_openTrap hgen τ₂) z h2
    exact ⟨r, hr, hsub.trans Set.subset_union_right⟩

/-- Given a finite family `f : ℕ → α` into a finite type and a sequence `w : ℕ → ℂ` with
`w n ∈ openTrap (f n)` converging to `z`, some trapezoid `τ` occurring in the range of `f`
satisfies `z ∈ closedTrap τ`. -/
private lemma exists_closedTrap_of_seq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {s : Fin P.numSlabs} {z : ℂ} {δ : ℝ} (hδ : 0 < δ) {sgn : ℝ} (hsgn : |sgn| = 1)
    (hpt : ∀ n : ℕ, ∃ τ : P.ActiveTrap hgen,
      (⟨z.re + sgn * (δ / (n + 1 : ℝ)), z.im⟩ : ℂ) ∈ P.openTrap hgen τ ∧ τ.1.1 = s) :
    ∃ τ : P.ActiveTrap hgen, τ.1.1 = s ∧ z ∈ P.closedTrap hgen τ := by
  choose f hf_mem hf_s using hpt
  obtain ⟨τ, hinf_coe⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {τ}).Infinite := Set.infinite_coe_iff.mp hinf_coe
  obtain ⟨n₀, hn₀⟩ := hinf.nonempty
  refine ⟨τ, by rw [← hn₀]; exact hf_s n₀, ?_⟩
  rw [← P.closure_openTrap hgen τ, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (δ / ε)
  obtain ⟨n, hn_fib, hn_not⟩ := (hinf.sdiff (Set.finite_lt_nat N)).nonempty
  have hn_ge : N ≤ n := not_lt.mp hn_not
  have hdn_lt : δ / (n + 1 : ℝ) < ε := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : δ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (show N ≤ n + 1 by omega)
    nlinarith
  refine ⟨⟨z.re + sgn * (δ / (n + 1 : ℝ)), z.im⟩, ?_, ?_⟩
  · have hfn : f n = τ := hn_fib
    rw [← hfn]; exact hf_mem n
  · rw [Complex.dist_eq, Complex.norm_def]
    have hsgn2 : sgn ^ 2 = 1 := by
      have := sq_abs sgn; rw [hsgn] at this; linarith
    have hsq : Complex.normSq (z - ⟨z.re + sgn * (δ / (n + 1 : ℝ)), z.im⟩) =
        (δ / (n + 1 : ℝ)) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sub_self, mul_zero,
        add_zero]
      calc (z.re - (z.re + sgn * (δ / (n + 1 : ℝ)))) *
            (z.re - (z.re + sgn * (δ / (n + 1 : ℝ))))
          = sgn ^ 2 * (δ / (n + 1 : ℝ)) ^ 2 := by ring
        _ = (δ / (n + 1 : ℝ)) ^ 2 := by rw [hsgn2, one_mul]
    rw [hsq, Real.sqrt_sq (by positivity)]
    exact hdn_lt

private lemma exists_ordered_triple_same_slab (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {N : Finset (P.ActiveTrap hgen)} (h3 : 3 ≤ N.card)
    (hsame : ∀ a ∈ N, ∀ b ∈ N, a.1.1 = b.1.1) :
    ∃ u ∈ N, ∃ m ∈ N, ∃ v ∈ N, u.1.2.1 < m.1.2.1 ∧ m.1.2.1 < v.1.2.1 := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hS_card
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hS_card
  have ha : a ∈ N := hS_sub (by simp)
  have hb : b ∈ N := hS_sub (by simp)
  have hc : c ∈ N := hS_sub (by simp)
  have hj_ne : ∀ u v : P.ActiveTrap hgen, u.1.1 = v.1.1 → u ≠ v → u.1.2.1 ≠ v.1.2.1 := by
    intro u v hs hne heq
    apply hne; apply Subtype.ext
    rcases u with ⟨⟨su, ju⟩, hu⟩; rcases v with ⟨⟨sv, jv⟩, hv⟩
    dsimp only at hs heq; subst hs; have : ju = jv := Fin.ext heq; subst this; rfl
  have h1 := hj_ne a b (hsame a ha b hb) hab
  have h2 := hj_ne a c (hsame a ha c hc) hac
  have h3' := hj_ne b c (hsame b hb c hc) hbc
  rcases lt_or_gt_of_ne h1 with h_ab | h_ba
  · rcases lt_or_gt_of_ne h3' with h_bc | h_cb
    · exact ⟨a, ha, b, hb, c, hc, h_ab, h_bc⟩
    · rcases lt_or_gt_of_ne h2 with h_ac | h_ca
      · exact ⟨a, ha, c, hc, b, hb, h_ac, h_cb⟩
      · exact ⟨c, hc, a, ha, b, hb, h_ca, h_ab⟩
  · rcases lt_or_gt_of_ne h2 with h_ac | h_ca
    · exact ⟨b, hb, a, ha, c, hc, h_ba, h_ac⟩
    · rcases lt_or_gt_of_ne h3' with h_bc | h_cb
      · exact ⟨b, hb, c, hc, a, ha, h_bc, h_ca⟩
      · exact ⟨c, hc, b, hb, a, ha, h_cb, h_ba⟩

/-- Exact partition of `P.interiorFreeSpace` into open trapezoids and open vertical portals. -/
theorem PolygonalDomain.mem_openTrap_or_openPortal_of_mem_interiorFreeSpace (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {z : ℂ} (hz : z ∈ P.interiorFreeSpace) :
    (∃ τ : P.ActiveTrap hgen, z ∈ P.openTrap hgen τ) ∨
      ∃ τ₁ τ₂ : P.ActiveTrap hgen, P.trapRightAdj hgen τ₁ τ₂ ∧ z ∈ P.openPortal hgen τ₁ τ₂ := by
  by_cases hre : z.re ∉ P.xCoords
  · exact Or.inl (P.exists_openTrap_of_mem_interiorFreeSpace hgen hz hre)
  · push Not at hre
    right
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace z hz
    have hx_rng : z.re ∈ Set.range P.sortedX := by
      rw [P.range_sortedX]; exact hre
    obtain ⟨k, hk⟩ := hx_rng
    have hcard : 3 ≤ P.xCoords.card := P.three_le_card_xCoords hgen
    have hk_lt_card : k.1 < P.xCoords.card := k.2
    have hz_out : z ∈ P.outer.interior := (P.mem_interiorFreeSpace_iff.mp hz).1
    have hk_pos : 0 < k.1 := by
      obtain ⟨t, ht_pos, hbd⟩ := P.outer.exists_mem_boundary_of_ray hz_out (-1) (by norm_num)
      have hbd' : z + (t : ℂ) * (-1) ∈ P.boundary := by
        rw [PolygonalDomain.boundary_eq_union]; exact Or.inl hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd'
      obtain ⟨e, he⟩ := hbd'
      have hmem := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp he).1.1
      have hre_pt : (z + (t : ℂ) * (-1)).re = z.re - t := by simp; ring
      have hle : P.sortedX ⟨0, by omega⟩ ≤ P.edgeXMin e := by
        have hm : P.edgeXMin e ∈ Set.range P.sortedX := by
          rw [P.range_sortedX]; exact P.edgeXMin_mem_xCoords e
        obtain ⟨j, hj⟩ := hm; rw [← hj]; exact P.sortedX.monotone (Nat.zero_le j.1)
      have hlt : P.sortedX ⟨0, by omega⟩ < P.sortedX k := by linarith
      exact P.sortedX.lt_iff_lt.mp hlt
    have hk_lt : k.1 < P.xCoords.card - 1 := by
      obtain ⟨t, ht_pos, hbd⟩ := P.outer.exists_mem_boundary_of_ray hz_out 1 one_ne_zero
      have hbd' : z + (t : ℂ) * 1 ∈ P.boundary := by
        rw [PolygonalDomain.boundary_eq_union]; exact Or.inl hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd'
      obtain ⟨e, he⟩ := hbd'
      have hmem := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp he).1.2
      have hre_pt : (z + (t : ℂ) * 1).re = z.re + t := by simp
      have hle : P.edgeXMax e ≤ P.sortedX ⟨P.xCoords.card - 1, by omega⟩ := by
        have hm : P.edgeXMax e ∈ Set.range P.sortedX := by
          rw [P.range_sortedX]; exact P.edgeXMax_mem_xCoords e
        obtain ⟨j, hj⟩ := hm
        have hj_lt : j.1 < P.xCoords.card := j.2
        rw [← hj]
        exact P.sortedX.monotone (show j.1 ≤ P.xCoords.card - 1 by omega)
      have hlt : P.sortedX k < P.sortedX ⟨P.xCoords.card - 1, by omega⟩ := by linarith
      exact P.sortedX.lt_iff_lt.mp hlt
    let s₁ : Fin P.numSlabs := ⟨k.1 - 1, by rw [P.numSlabs_eq]; omega⟩
    let s₂ : Fin P.numSlabs := ⟨k.1, by rw [P.numSlabs_eq]; omega⟩
    have hs12 : s₁.1 + 1 = s₂.1 := by dsimp only [s₁, s₂]; omega
    have hs1_R : P.slabRight s₁ = z.re := by
      rw [P.slabRight_eq_sortedX s₁ (by dsimp only [s₁]; omega), ← hk]
      congr 1; exact Fin.ext (by dsimp only [s₁]; omega)
    have hs2_L : P.slabLeft s₂ = z.re := by
      rw [P.slabLeft_eq_sortedX s₂ (by dsimp only [s₂]; omega), ← hk]
    let δ : ℝ := min (r / 2) (min (z.re - P.slabLeft s₁) (P.slabRight s₂ - z.re) / 2)
    have hδ_pos : 0 < δ := by
      have h1 : 0 < z.re - P.slabLeft s₁ := by linarith [P.slabLeft_lt_slabRight s₁]
      have h2 : 0 < P.slabRight s₂ - z.re := by linarith [P.slabLeft_lt_slabRight s₂]
      positivity
    have hleft_pt : ∀ n : ℕ, ∃ τ : P.ActiveTrap hgen,
        (⟨z.re - δ / (n + 1 : ℝ), z.im⟩ : ℂ) ∈ P.openTrap hgen τ ∧ τ.1.1 = s₁ := by
      intro n
      have hdn_pos : 0 < δ / (n + 1 : ℝ) := by positivity
      have hdn_le : δ / (n + 1 : ℝ) ≤ δ := div_le_self hδ_pos.le (by linarith)
      let w : ℂ := ⟨z.re - δ / (n + 1 : ℝ), z.im⟩
      have hwL : P.slabLeft s₁ < w.re := by
        dsimp only [w]
        have : δ ≤ (z.re - P.slabLeft s₁) / 2 :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        linarith
      have hwR : w.re < P.slabRight s₁ := by dsimp only [w]; linarith
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def]
        have hsq : Complex.normSq (w - z) = (δ / (n + 1 : ℝ)) ^ 2 := by
          simp [Complex.normSq_apply, w]; ring
        rw [hsq, Real.sqrt_sq hdn_pos.le]
        have : δ ≤ r / 2 := min_le_left _ _
        linarith
      obtain ⟨τ, hτ⟩ := P.exists_openTrap_of_mem_interiorFreeSpace hgen (hr_sub hw_ball)
        (P.notMem_xCoords_of_mem_slab s₁ hwL hwR)
      have hτ_mem := (P.mem_openTrap_iff hgen τ w).mp hτ
      have hs_eq : τ.1.1 = s₁ := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hle := P.slabRight_le_slabLeft_of_lt hlt
          linarith [hτ_mem.2.1]
        · have hle := P.slabRight_le_slabLeft_of_lt hlt
          linarith [hτ_mem.1]
      exact ⟨τ, hτ, hs_eq⟩
    have hright_pt : ∀ n : ℕ, ∃ τ : P.ActiveTrap hgen,
        (⟨z.re + δ / (n + 1 : ℝ), z.im⟩ : ℂ) ∈ P.openTrap hgen τ ∧ τ.1.1 = s₂ := by
      intro n
      have hdn_pos : 0 < δ / (n + 1 : ℝ) := by positivity
      have hdn_le : δ / (n + 1 : ℝ) ≤ δ := div_le_self hδ_pos.le (by linarith)
      let w : ℂ := ⟨z.re + δ / (n + 1 : ℝ), z.im⟩
      have hwL : P.slabLeft s₂ < w.re := by dsimp only [w]; linarith
      have hwR : w.re < P.slabRight s₂ := by
        dsimp only [w]
        have : δ ≤ (P.slabRight s₂ - z.re) / 2 :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        linarith
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def]
        have hsq : Complex.normSq (w - z) = (δ / (n + 1 : ℝ)) ^ 2 := by
          simp [Complex.normSq_apply, w]; ring
        rw [hsq, Real.sqrt_sq hdn_pos.le]
        have : δ ≤ r / 2 := min_le_left _ _
        linarith
      obtain ⟨τ, hτ⟩ := P.exists_openTrap_of_mem_interiorFreeSpace hgen (hr_sub hw_ball)
        (P.notMem_xCoords_of_mem_slab s₂ hwL hwR)
      have hτ_mem := (P.mem_openTrap_iff hgen τ w).mp hτ
      have hs_eq : τ.1.1 = s₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hle := P.slabRight_le_slabLeft_of_lt hlt
          linarith [hτ_mem.2.1]
        · have hle := P.slabRight_le_slabLeft_of_lt hlt
          linarith [hτ_mem.1]
      exact ⟨τ, hτ, hs_eq⟩
    have hex1 : ∃ τ₁ : P.ActiveTrap hgen, τ₁.1.1 = s₁ ∧ z ∈ P.closedTrap hgen τ₁ :=
      exists_closedTrap_of_seq P hgen hδ_pos (sgn := -1) (by norm_num) (fun n ↦ by
        simpa [neg_one_mul, sub_eq_add_neg] using hleft_pt n)
    have hex2 : ∃ τ₂ : P.ActiveTrap hgen, τ₂.1.1 = s₂ ∧ z ∈ P.closedTrap hgen τ₂ :=
      exists_closedTrap_of_seq P hgen hδ_pos (sgn := 1) (by norm_num) (fun n ↦ by
        simpa [one_mul] using hright_pt n)
    obtain ⟨τ₁, hτ₁_s, hz₁_mem⟩ := hex1
    obtain ⟨τ₂, hτ₂_s, hz₂_mem⟩ := hex2
    have hz₁ := (P.mem_closedTrap_iff hgen τ₁ z).mp hz₁_mem
    have hz₂ := (P.mem_closedTrap_iff hgen τ₂ z).mp hz₂_mem
    have hnbd : z ∉ P.boundary :=
      Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hz
    have hne_edge : ∀ e : P.VertIdx, P.edgeXMin e ≤ z.re → z.re ≤ P.edgeXMax e →
        z.im ≠ P.edgeY e z.re := fun e h1 h2 heq ↦
      hnbd (by
        rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion]
        exact ⟨e, (P.mem_edgeSet_iff_eq_edgeY hgen e z).mpr ⟨⟨h1, h2⟩, heq⟩⟩)
    have hcross_bot1 := (P.edgeCrossesSlab_iff τ₁.1.1 _).mp
      ((P.mem_slabEdges_iff τ₁.1.1 _).mp (P.botEdge_mem_slabEdges hgen τ₁))
    have hcross_top1 := (P.edgeCrossesSlab_iff τ₁.1.1 _).mp
      ((P.mem_slabEdges_iff τ₁.1.1 _).mp (P.topEdge_mem_slabEdges hgen τ₁))
    have hcross_bot2 := (P.edgeCrossesSlab_iff τ₂.1.1 _).mp
      ((P.mem_slabEdges_iff τ₂.1.1 _).mp (P.botEdge_mem_slabEdges hgen τ₂))
    have hcross_top2 := (P.edgeCrossesSlab_iff τ₂.1.1 _).mp
      ((P.mem_slabEdges_iff τ₂.1.1 _).mp (P.topEdge_mem_slabEdges hgen τ₂))
    have hre1 : z.re = P.slabRight τ₁.1.1 := by rw [hτ₁_s, hs1_R]
    have hre2 : z.re = P.slabLeft τ₂.1.1 := by rw [hτ₂_s, hs2_L]
    have hb1_lt : P.yBotRight hgen τ₁ < z.im := by
      refine lt_of_le_of_ne (by rw [PolygonalDomain.yBotRight, ← hre1]; exact hz₁.2.2.1) ?_
      rw [PolygonalDomain.yBotRight, ← hre1]
      exact (hne_edge _ (hcross_bot1.1.trans hz₁.1) (hz₁.2.1.trans hcross_bot1.2)).symm
    have ht1_lt : z.im < P.yTopRight hgen τ₁ := by
      refine lt_of_le_of_ne (by rw [PolygonalDomain.yTopRight, ← hre1]; exact hz₁.2.2.2) ?_
      rw [PolygonalDomain.yTopRight, ← hre1]
      exact hne_edge _ (hcross_top1.1.trans hz₁.1) (hz₁.2.1.trans hcross_top1.2)
    have hb2_lt : P.yBotLeft hgen τ₂ < z.im := by
      refine lt_of_le_of_ne (by rw [PolygonalDomain.yBotLeft, ← hre2]; exact hz₂.2.2.1) ?_
      rw [PolygonalDomain.yBotLeft, ← hre2]
      exact (hne_edge _ (hcross_bot2.1.trans hz₂.1) (hz₂.2.1.trans hcross_bot2.2)).symm
    have ht2_lt : z.im < P.yTopLeft hgen τ₂ := by
      refine lt_of_le_of_ne (by rw [PolygonalDomain.yTopLeft, ← hre2]; exact hz₂.2.2.2) ?_
      rw [PolygonalDomain.yTopLeft, ← hre2]
      exact hne_edge _ (hcross_top2.1.trans hz₂.1) (hz₂.2.1.trans hcross_top2.2)
    have hadj : P.trapRightAdj hgen τ₁ τ₂ :=
      ⟨by rw [hτ₁_s, hτ₂_s]; exact hs12, (max_lt hb1_lt hb2_lt).trans (lt_min ht1_lt ht2_lt)⟩
    exact ⟨τ₁, τ₂, hadj, hre1, max_lt hb1_lt hb2_lt, lt_min ht1_lt ht2_lt⟩

/-- Open portals are uniquely identified by any of their points. -/
theorem PolygonalDomain.eq_of_mem_openPortal_inter (P : PolygonalDomain)
    (hgen : P.HasGenericVertices)
    {τ₁ τ₂ τ₁' τ₂' : P.ActiveTrap hgen}
    (h : P.trapRightAdj hgen τ₁ τ₂) (h' : P.trapRightAdj hgen τ₁' τ₂')
    {z : ℂ} (hz : z ∈ P.openPortal hgen τ₁ τ₂) (hz' : z ∈ P.openPortal hgen τ₁' τ₂') :
    τ₁ = τ₁' ∧ τ₂ = τ₂' := by
  obtain ⟨_, r₁, hr₁, hsub₁⟩ := P.openPortal_mem_interior_and_nhds hgen h hz
  obtain ⟨_, r₂, hr₂, hsub₂⟩ := P.openPortal_mem_interior_and_nhds hgen h' hz'
  let δ : ℝ := min r₁ r₂ / 2
  have hδ : 0 < δ := by positivity
  let wL : ℂ := ⟨z.re - δ, z.im⟩
  have hdistL : dist wL z < min r₁ r₂ := by
    rw [Complex.dist_eq, Complex.norm_def]
    have hsq : Complex.normSq (wL - z) = δ ^ 2 := by simp [Complex.normSq_apply, wL]; ring
    rw [hsq, Real.sqrt_sq hδ.le]; dsimp only [δ]; linarith [lt_min hr₁ hr₂]
  have hwL1 : wL ∈ P.openTrap hgen τ₁ := by
    rcases hsub₁ (hdistL.trans_le (min_le_left _ _)) with (ht1 | hp) | ht2
    · exact ht1
    · exfalso; have := hp.1; change z.re - δ = P.slabRight τ₁.1.1 at this; linarith [hz.1, hδ]
    · exfalso; have := ((P.mem_openTrap_iff hgen τ₂ wL).mp ht2).1
      change P.slabLeft τ₂.1.1 < z.re - δ at this
      have hx := P.slabRight_eq_slabLeft_succ h.1; linarith [hz.1, hδ]
  have hwL2 : wL ∈ P.openTrap hgen τ₁' := by
    rcases hsub₂ (hdistL.trans_le (min_le_right _ _)) with (ht1 | hp) | ht2
    · exact ht1
    · exfalso; have := hp.1; change z.re - δ = P.slabRight τ₁'.1.1 at this; linarith [hz'.1, hδ]
    · exfalso; have := ((P.mem_openTrap_iff hgen τ₂' wL).mp ht2).1
      change P.slabLeft τ₂'.1.1 < z.re - δ at this
      have hx := P.slabRight_eq_slabLeft_succ h'.1; linarith [hz'.1, hδ]
  let wR : ℂ := ⟨z.re + δ, z.im⟩
  have hdistR : dist wR z < min r₁ r₂ := by
    rw [Complex.dist_eq, Complex.norm_def]
    have hsq : Complex.normSq (wR - z) = δ ^ 2 := by simp [Complex.normSq_apply, wR]; ring
    rw [hsq, Real.sqrt_sq hδ.le]; dsimp only [δ]; linarith [lt_min hr₁ hr₂]
  have hwR1 : wR ∈ P.openTrap hgen τ₂ := by
    rcases hsub₁ (hdistR.trans_le (min_le_left _ _)) with (ht1 | hp) | ht2
    · exfalso; have := ((P.mem_openTrap_iff hgen τ₁ wR).mp ht1).2.1
      change z.re + δ < P.slabRight τ₁.1.1 at this; linarith [hz.1, hδ]
    · exfalso; have := hp.1; change z.re + δ = P.slabRight τ₁.1.1 at this; linarith [hz.1, hδ]
    · exact ht2
  have hwR2 : wR ∈ P.openTrap hgen τ₂' := by
    rcases hsub₂ (hdistR.trans_le (min_le_right _ _)) with (ht1 | hp) | ht2
    · exfalso; have := ((P.mem_openTrap_iff hgen τ₁' wR).mp ht1).2.1
      change z.re + δ < P.slabRight τ₁'.1.1 at this; linarith [hz'.1, hδ]
    · exfalso; have := hp.1; change z.re + δ = P.slabRight τ₁'.1.1 at this; linarith [hz'.1, hδ]
    · exact ht2
  constructor
  · by_contra hne
    exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne) hwL1 hwL2
  · by_contra hne
    exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne) hwR1 hwR2

/-- The trapezoid adjacency graph `P.trapGraph hgen` is connected. -/
theorem PolygonalDomain.isConnected_trapGraph (P : PolygonalDomain) (hgen : P.HasGenericVertices) :
    (P.trapGraph hgen).Connected := by
  have : Nonempty (P.ActiveTrap hgen) := P.nonempty_activeTrap hgen
  refine SimpleGraph.Connected.mk fun τ₀ τ₁ ↦ ?_
  let C : Set (P.ActiveTrap hgen) := {τ | (P.trapGraph hgen).Reachable τ₀ τ}
  let U₁ : Set ℂ :=
    (⋃ τ ∈ C, P.openTrap hgen τ) ∪
      ⋃ (a ∈ C) (b ∈ C) (_ : P.trapRightAdj hgen a b), P.openPortal hgen a b
  let U₂ : Set ℂ :=
    (⋃ τ ∈ Cᶜ, P.openTrap hgen τ) ∪
      ⋃ (a ∈ Cᶜ) (b ∈ Cᶜ) (_ : P.trapRightAdj hgen a b), P.openPortal hgen a b
  have hopen_set : ∀ (S : Set (P.ActiveTrap hgen)),
      (∀ a b, P.trapRightAdj hgen a b → (a ∈ S ↔ b ∈ S)) →
      IsOpen ((⋃ τ ∈ S, P.openTrap hgen τ) ∪
        ⋃ (a ∈ S) (b ∈ S) (_ : P.trapRightAdj hgen a b), P.openPortal hgen a b) := by
    intro S hS
    rw [Metric.isOpen_iff]
    rintro z (hz_t | hz_p)
    · obtain ⟨τ, hτS, hzt⟩ := Set.mem_iUnion₂.mp hz_t
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (P.isOpen_openTrap hgen τ) z hzt
      exact ⟨r, hr, hsub.trans (Set.subset_biUnion_of_mem hτS |>.trans Set.subset_union_left)⟩
    · simp only [Set.mem_iUnion] at hz_p
      obtain ⟨a, haS, b, hbS, hab, hzp⟩ := hz_p
      obtain ⟨_, r, hr, hsub⟩ := P.openPortal_mem_interior_and_nhds hgen hab hzp
      refine ⟨r, hr, hsub.trans ?_⟩
      intro w hw
      rcases hw with (h1 | hp) | h2
      · left; exact Set.mem_biUnion haS h1
      · right; simp only [Set.mem_iUnion]; exact ⟨a, haS, b, hbS, hab, hp⟩
      · left; exact Set.mem_biUnion hbS h2
  have hC_inv : ∀ a b, P.trapRightAdj hgen a b → (a ∈ C ↔ b ∈ C) := fun a b hab ↦
    ⟨fun ha ↦ ha.trans (SimpleGraph.Adj.reachable (Or.inl hab)),
      fun hb ↦ hb.trans (SimpleGraph.Adj.reachable (Or.inr hab))⟩
  have hU₁_open : IsOpen U₁ := hopen_set C hC_inv
  have hU₂_open : IsOpen U₂ := hopen_set Cᶜ (fun a b hab ↦ not_congr (hC_inv a b hab))
  have hcover : P.interiorFreeSpace ⊆ U₁ ∪ U₂ := by
    intro z hz
    rcases P.mem_openTrap_or_openPortal_of_mem_interiorFreeSpace hgen hz with
      ⟨τ, hτ⟩ | ⟨a, b, hab, hp⟩
    · by_cases hτC : τ ∈ C
      · left; left; exact Set.mem_biUnion hτC hτ
      · right; left; exact Set.mem_biUnion hτC hτ
    · by_cases haC : a ∈ C
      · left; right; simp only [Set.mem_iUnion]
        exact ⟨a, haC, b, (hC_inv a b hab).mp haC, hab, hp⟩
      · right; right; simp only [Set.mem_iUnion]
        exact ⟨a, haC, b, (not_congr (hC_inv a b hab)).mp haC, hab, hp⟩
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro z h1 h2
    rcases h1 with ht1 | hp1 <;> rcases h2 with ht2 | hp2
    · obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp ht1
      obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.mp ht2
      have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne) hza hzb
    · obtain ⟨a, _, hza⟩ := Set.mem_iUnion₂.mp ht1
      simp only [Set.mem_iUnion] at hp2
      obtain ⟨b, _, c, _, _, hzp⟩ := hp2
      have hx : z.re ∈ P.xCoords := by
        rw [hzp.1]; exact P.slabRight_mem_xCoords b.1.1
      have hza' := (P.mem_openTrap_iff hgen a z).mp hza
      exact P.notMem_xCoords_of_mem_slab a.1.1 hza'.1 hza'.2.1 hx
    · simp only [Set.mem_iUnion] at hp1
      obtain ⟨a, _, b, _, _, hzp⟩ := hp1
      obtain ⟨c, _, hzc⟩ := Set.mem_iUnion₂.mp ht2
      have hx : z.re ∈ P.xCoords := by
        rw [hzp.1]; exact P.slabRight_mem_xCoords a.1.1
      have hzc' := (P.mem_openTrap_iff hgen c z).mp hzc
      exact P.notMem_xCoords_of_mem_slab c.1.1 hzc'.1 hzc'.2.1 hx
    · simp only [Set.mem_iUnion] at hp1 hp2
      obtain ⟨a, ha, b, _, hab, hzp1⟩ := hp1
      obtain ⟨a', ha', b', _, hab', hzp2⟩ := hp2
      have heq := (P.eq_of_mem_openPortal_inter hgen hab hab' hzp1 hzp2).1
      exact ha' (heq ▸ ha)
  by_contra hnot
  have hne1 : (P.interiorFreeSpace ∩ U₁).Nonempty :=
    ⟨P.trapCenter hgen τ₀,
      P.openTrap_subset_interiorFreeSpace hgen τ₀ (P.trapCenter_mem_openTrap hgen τ₀),
      Or.inl (Set.mem_biUnion SimpleGraph.Reachable.rfl (P.trapCenter_mem_openTrap hgen τ₀))⟩
  have hne2 : (P.interiorFreeSpace ∩ U₂).Nonempty :=
    ⟨P.trapCenter hgen τ₁,
      P.openTrap_subset_interiorFreeSpace hgen τ₁ (P.trapCenter_mem_openTrap hgen τ₁),
      Or.inl (Set.mem_biUnion hnot (P.trapCenter_mem_openTrap hgen τ₁))⟩
  obtain ⟨w, -, hw1, hw2⟩ :=
    P.isConnected_interiorFreeSpace.isPreconnected U₁ U₂ hU₁_open hU₂_open hcover hne1 hne2
  exact Set.disjoint_left.mp hdisj hw1 hw2

private lemma yTop_le_yBot_same_slab (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {u m : P.ActiveTrap hgen} (hs : u.1.1 = m.1.1) (hlt : u.1.2.1 < m.1.2.1) {x : ℝ}
    (hxL : P.slabLeft u.1.1 ≤ x) (hxR : x ≤ P.slabRight u.1.1) :
    P.edgeY (P.topEdge hgen u) x ≤ P.edgeY (P.botEdge hgen m) x := by
  revert hlt hxL hxR
  rcases u with ⟨⟨su, ju⟩, hu⟩; rcases m with ⟨⟨sm, jm⟩, hm⟩
  dsimp only at hs ⊢; subst hs; intro hlt hxL hxR
  have hju : ju.1 < (P.slabEdges su).card - 1 := ju.2
  have hjm : jm.1 < (P.slabEdges su).card - 1 := jm.2
  rw [P.topEdge_eq_slabEdge hgen ⟨⟨su, ju⟩, hu⟩ (by omega),
    P.botEdge_eq_slabEdge hgen ⟨⟨su, jm⟩, hm⟩ (by omega)]
  exact P.slabEdge_mono_Icc hgen su (Fin.le_def.mpr (by dsimp only; omega)) hxL hxR

/-- Every active trapezoid has at most `2` right-adjacent neighbors (from generic vertex
x-coordinates). -/
theorem PolygonalDomain.ncard_rightNeighbors_le_two (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (τ : P.ActiveTrap hgen) :
    {τ₂ : P.ActiveTrap hgen | P.trapRightAdj hgen τ τ₂}.ncard ≤ 2 := by
  classical
  let _ : Fintype (P.ActiveTrap hgen) := Fintype.ofFinite _
  let N : Finset (P.ActiveTrap hgen) :=
    Finset.univ.filter fun τ₂ : P.ActiveTrap hgen ↦ P.trapRightAdj hgen τ τ₂
  have hN_eq : {τ₂ : P.ActiveTrap hgen | P.trapRightAdj hgen τ τ₂} = (N : Set _) := by
    ext x; simp [N]
  rw [hN_eq, Set.ncard_coe_finset]
  by_contra hgt; push Not at hgt
  have hN_adj : ∀ w ∈ N, P.trapRightAdj hgen τ w := fun w hw ↦ (Finset.mem_filter.mp hw).2
  obtain ⟨u, huN, m, hmN, v, hvN, hum, hmv⟩ :=
    exists_ordered_triple_same_slab P hgen hgt fun a ha b hb ↦
      Fin.ext (by have := (hN_adj a ha).1; have := (hN_adj b hb).1; omega)
  have hu_adj := hN_adj u huN
  have hm_adj := hN_adj m hmN
  have hv_adj := hN_adj v hvN
  have hs_um : u.1.1 = m.1.1 := Fin.ext (by have := hu_adj.1; have := hm_adj.1; omega)
  have hs_mv : m.1.1 = v.1.1 := Fin.ext (by have := hm_adj.1; have := hv_adj.1; omega)
  have hx0 : P.slabRight τ.1.1 = P.slabLeft m.1.1 := P.slabRight_eq_slabLeft_succ hm_adj.1
  have hbot_lt_u : P.yBotRight hgen τ < P.yTopLeft hgen u :=
    (le_max_left _ _).trans_lt (hu_adj.2.trans_le (min_le_right _ _))
  have hu_le_m : P.yTopLeft hgen u ≤ P.yBotLeft hgen m := by
    dsimp only [PolygonalDomain.yTopLeft, PolygonalDomain.yBotLeft]
    rw [← hs_um]
    exact yTop_le_yBot_same_slab P hgen hs_um hum le_rfl (P.slabLeft_lt_slabRight u.1.1).le
  have hm_lt : P.yBotLeft hgen m < P.yTopLeft hgen m :=
    (le_max_right _ _).trans_lt (hm_adj.2.trans_le (min_le_right _ _))
  have hm_le_v : P.yTopLeft hgen m ≤ P.yBotLeft hgen v := by
    dsimp only [PolygonalDomain.yTopLeft, PolygonalDomain.yBotLeft]
    rw [← hs_mv]
    exact yTop_le_yBot_same_slab P hgen hs_mv hmv le_rfl (P.slabLeft_lt_slabRight m.1.1).le
  have hv_lt_top : P.yBotLeft hgen v < P.yTopRight hgen τ :=
    (le_max_right _ _).trans_lt (hv_adj.2.trans_le (min_le_left _ _))
  have hstart_vert : ∀ e : P.VertIdx, e ∈ P.slabEdges m.1.1 →
      P.yBotRight hgen τ < P.edgeY e (P.slabRight τ.1.1) →
      P.edgeY e (P.slabRight τ.1.1) < P.yTopRight hgen τ →
      ∃ v₀ : P.VertIdx, (P.vert v₀).re = P.slabRight τ.1.1 ∧
        (P.vert v₀).im = P.edgeY e (P.slabRight τ.1.1) := by
    intro e he hlo hhi
    have he_cross := (P.edgeCrossesSlab_iff m.1.1 e).mp ((P.mem_slabEdges_iff m.1.1 e).mp he)
    have hxmin_ge : P.slabRight τ.1.1 ≤ P.edgeXMin e := by
      by_contra hlt; push Not at hlt
      have hmin_le : P.edgeXMin e ≤ P.slabLeft τ.1.1 := by
        by_contra hgt; push Not at hgt
        exact P.notMem_xCoords_of_mem_slab τ.1.1 hgt hlt (P.edgeXMin_mem_xCoords e)
      have he_in_τ : e ∈ P.slabEdges τ.1.1 := by
        rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff]
        exact ⟨hmin_le, (P.slabLeft_lt_slabRight m.1.1).le.trans he_cross.2 |>.trans'
          (by rw [hx0])⟩
      obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen τ.1.1 he_in_τ
      have hτ_lt : τ.1.2.1 < (P.slabEdges τ.1.1).card - 1 := τ.1.2.2
      have hk_lt : k.1 < (P.slabEdges τ.1.1).card := k.2
      by_cases hk : k.1 ≤ τ.1.2.1
      · have hle := P.slabEdge_mono_Icc hgen τ.1.1 (j₁ := k) (j₂ := ⟨τ.1.2.1, by omega⟩)
          (Fin.le_def.mpr hk) (P.slabLeft_lt_slabRight τ.1.1).le le_rfl
        rw [← P.botEdge_eq_slabEdge hgen τ (by omega)] at hle
        dsimp only [PolygonalDomain.yBotRight] at hlo; linarith
      · have hge := P.slabEdge_mono_Icc hgen τ.1.1 (j₁ := ⟨τ.1.2.1 + 1, by omega⟩) (j₂ := k)
          (Fin.le_def.mpr (by dsimp only; omega)) (P.slabLeft_lt_slabRight τ.1.1).le le_rfl
        rw [← P.topEdge_eq_slabEdge hgen τ (by omega)] at hge
        dsimp only [PolygonalDomain.yTopRight] at hhi; linarith
    have hxmin_eq : P.edgeXMin e = P.slabRight τ.1.1 :=
      le_antisymm (by rw [hx0]; exact he_cross.1) hxmin_ge
    rw [P.edgeXMin_eq_min] at hxmin_eq
    rcases min_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with hm_eq | hm_eq
    · refine ⟨e, by rw [← hm_eq, hxmin_eq], ?_⟩
      have := ((P.mem_edgeSet_iff_eq_edgeY hgen e (P.vert e)).mp (P.vert_mem_edgeSet e)).2
      rwa [← hm_eq, hxmin_eq] at this
    · refine ⟨P.nextVertIdx e, by rw [← hm_eq, hxmin_eq], ?_⟩
      have := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp (P.nextVert_mem_edgeSet e)).2
      rwa [← hm_eq, hxmin_eq] at this
  obtain ⟨v₁, hv₁_re, hv₁_im⟩ := hstart_vert (P.botEdge hgen m)
    (P.botEdge_mem_slabEdges hgen m)
    (by rw [hx0]; exact hbot_lt_u.trans_le hu_le_m)
    (by rw [hx0]; exact (hm_lt.trans_le hm_le_v).trans hv_lt_top)
  obtain ⟨v₂, hv₂_re, hv₂_im⟩ := hstart_vert (P.topEdge hgen m)
    (P.topEdge_mem_slabEdges hgen m)
    (by rw [hx0]; exact (hbot_lt_u.trans_le hu_le_m).trans hm_lt)
    (by rw [hx0]; exact hm_le_v.trans_lt hv_lt_top)
  have hv_eq : v₁ = v₂ := hgen.injective_vert_re (hv₁_re.trans hv₂_re.symm)
  rw [hv_eq] at hv₁_im; rw [hx0] at hv₁_im hv₂_im
  dsimp only [PolygonalDomain.yBotLeft, PolygonalDomain.yTopLeft] at hm_lt
  linarith

/-- Every active trapezoid has at most `2` left-adjacent neighbors. -/
theorem PolygonalDomain.ncard_leftNeighbors_le_two (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (τ : P.ActiveTrap hgen) :
    {τ₁ : P.ActiveTrap hgen | P.trapRightAdj hgen τ₁ τ}.ncard ≤ 2 := by
  classical
  let _ : Fintype (P.ActiveTrap hgen) := Fintype.ofFinite _
  let N : Finset (P.ActiveTrap hgen) :=
    Finset.univ.filter fun τ₁ : P.ActiveTrap hgen ↦ P.trapRightAdj hgen τ₁ τ
  have hN_eq : {τ₁ : P.ActiveTrap hgen | P.trapRightAdj hgen τ₁ τ} = (N : Set _) := by
    ext x; simp [N]
  rw [hN_eq, Set.ncard_coe_finset]
  by_contra hgt; push Not at hgt
  have hN_adj : ∀ w ∈ N, P.trapRightAdj hgen w τ := fun w hw ↦ (Finset.mem_filter.mp hw).2
  obtain ⟨u, huN, m, hmN, v, hvN, hum, hmv⟩ :=
    exists_ordered_triple_same_slab P hgen hgt fun a ha b hb ↦
      Fin.ext (by have := (hN_adj a ha).1; have := (hN_adj b hb).1; omega)
  have hu_adj := hN_adj u huN
  have hm_adj := hN_adj m hmN
  have hv_adj := hN_adj v hvN
  have hs_um : u.1.1 = m.1.1 := Fin.ext (by have := hu_adj.1; have := hm_adj.1; omega)
  have hs_mv : m.1.1 = v.1.1 := Fin.ext (by have := hm_adj.1; have := hv_adj.1; omega)
  have hx0 : P.slabRight m.1.1 = P.slabLeft τ.1.1 := P.slabRight_eq_slabLeft_succ hm_adj.1
  have hbot_lt_u : P.yBotLeft hgen τ < P.yTopRight hgen u :=
    (le_max_right _ _).trans_lt (hu_adj.2.trans_le (min_le_left _ _))
  have hu_le_m : P.yTopRight hgen u ≤ P.yBotRight hgen m := by
    dsimp only [PolygonalDomain.yTopRight, PolygonalDomain.yBotRight]
    rw [← hs_um]
    exact yTop_le_yBot_same_slab P hgen hs_um hum (P.slabLeft_lt_slabRight u.1.1).le le_rfl
  have hm_lt : P.yBotRight hgen m < P.yTopRight hgen m :=
    (le_max_left _ _).trans_lt (hm_adj.2.trans_le (min_le_left _ _))
  have hm_le_v : P.yTopRight hgen m ≤ P.yBotRight hgen v := by
    dsimp only [PolygonalDomain.yTopRight, PolygonalDomain.yBotRight]
    rw [← hs_mv]
    exact yTop_le_yBot_same_slab P hgen hs_mv hmv (P.slabLeft_lt_slabRight m.1.1).le le_rfl
  have hv_lt_top : P.yBotRight hgen v < P.yTopLeft hgen τ :=
    (le_max_left _ _).trans_lt (hv_adj.2.trans_le (min_le_right _ _))
  have hend_vert : ∀ e : P.VertIdx, e ∈ P.slabEdges m.1.1 →
      P.yBotLeft hgen τ < P.edgeY e (P.slabLeft τ.1.1) →
      P.edgeY e (P.slabLeft τ.1.1) < P.yTopLeft hgen τ →
      ∃ v₀ : P.VertIdx, (P.vert v₀).re = P.slabLeft τ.1.1 ∧
        (P.vert v₀).im = P.edgeY e (P.slabLeft τ.1.1) := by
    intro e he hlo hhi
    have he_cross := (P.edgeCrossesSlab_iff m.1.1 e).mp ((P.mem_slabEdges_iff m.1.1 e).mp he)
    have hxmax_le : P.edgeXMax e ≤ P.slabLeft τ.1.1 := by
      by_contra hgt; push Not at hgt
      have hmax_ge : P.slabRight τ.1.1 ≤ P.edgeXMax e := by
        by_contra hlt; push Not at hlt
        exact P.notMem_xCoords_of_mem_slab τ.1.1 hgt hlt (P.edgeXMax_mem_xCoords e)
      have he_in_τ : e ∈ P.slabEdges τ.1.1 := by
        rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff]
        exact ⟨he_cross.1.trans ((P.slabLeft_lt_slabRight m.1.1).le.trans (by rw [hx0])), hmax_ge⟩
      obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen τ.1.1 he_in_τ
      have hτ_lt : τ.1.2.1 < (P.slabEdges τ.1.1).card - 1 := τ.1.2.2
      have hk_lt : k.1 < (P.slabEdges τ.1.1).card := k.2
      by_cases hk : k.1 ≤ τ.1.2.1
      · have hle := P.slabEdge_mono_Icc hgen τ.1.1 (j₁ := k) (j₂ := ⟨τ.1.2.1, by omega⟩)
          (Fin.le_def.mpr hk) le_rfl (P.slabLeft_lt_slabRight τ.1.1).le
        rw [← P.botEdge_eq_slabEdge hgen τ (by omega)] at hle
        dsimp only [PolygonalDomain.yBotLeft] at hlo; linarith
      · have hge := P.slabEdge_mono_Icc hgen τ.1.1 (j₁ := ⟨τ.1.2.1 + 1, by omega⟩) (j₂ := k)
          (Fin.le_def.mpr (by dsimp only; omega)) le_rfl (P.slabLeft_lt_slabRight τ.1.1).le
        rw [← P.topEdge_eq_slabEdge hgen τ (by omega)] at hge
        dsimp only [PolygonalDomain.yTopLeft] at hhi; linarith
    have hxmax_eq : P.edgeXMax e = P.slabLeft τ.1.1 :=
      le_antisymm hxmax_le (by rw [← hx0]; exact he_cross.2)
    rw [P.edgeXMax_eq_max] at hxmax_eq
    rcases max_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with hm_eq | hm_eq
    · refine ⟨e, by rw [← hm_eq, hxmax_eq], ?_⟩
      have := ((P.mem_edgeSet_iff_eq_edgeY hgen e (P.vert e)).mp (P.vert_mem_edgeSet e)).2
      rwa [← hm_eq, hxmax_eq] at this
    · refine ⟨P.nextVertIdx e, by rw [← hm_eq, hxmax_eq], ?_⟩
      have := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp (P.nextVert_mem_edgeSet e)).2
      rwa [← hm_eq, hxmax_eq] at this
  obtain ⟨v₁, hv₁_re, hv₁_im⟩ := hend_vert (P.botEdge hgen m)
    (P.botEdge_mem_slabEdges hgen m)
    (by rw [← hx0]; exact hbot_lt_u.trans_le hu_le_m)
    (by rw [← hx0]; exact (hm_lt.trans_le hm_le_v).trans hv_lt_top)
  obtain ⟨v₂, hv₂_re, hv₂_im⟩ := hend_vert (P.topEdge hgen m)
    (P.topEdge_mem_slabEdges hgen m)
    (by rw [← hx0]; exact (hbot_lt_u.trans_le hu_le_m).trans hm_lt)
    (by rw [← hx0]; exact hm_le_v.trans_lt hv_lt_top)
  have hv_eq : v₁ = v₂ := hgen.injective_vert_re (hv₁_re.trans hv₂_re.symm)
  rw [hv_eq] at hv₁_im; rw [← hx0] at hv₁_im hv₂_im
  dsimp only [PolygonalDomain.yBotRight, PolygonalDomain.yTopRight] at hm_lt
  linarith

/-- Every vertex in `P.trapGraph hgen` has degree at most `4`. -/
theorem PolygonalDomain.ncard_neighbors_trapGraph_le_four (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (τ : P.ActiveTrap hgen) :
    {τ' : P.ActiveTrap hgen | (P.trapGraph hgen).Adj τ τ'}.ncard ≤ 4 := by
  have hsub : {τ' : P.ActiveTrap hgen | (P.trapGraph hgen).Adj τ τ'} ⊆
      {τ' : P.ActiveTrap hgen | P.trapRightAdj hgen τ τ'} ∪
      {τ' : P.ActiveTrap hgen | P.trapRightAdj hgen τ' τ} := fun _ h ↦ h
  calc {τ' : P.ActiveTrap hgen | (P.trapGraph hgen).Adj τ τ'}.ncard
      ≤ ({τ' | P.trapRightAdj hgen τ τ'} ∪ {τ' | P.trapRightAdj hgen τ' τ}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ {τ' | P.trapRightAdj hgen τ τ'}.ncard + {τ' | P.trapRightAdj hgen τ' τ}.ncard :=
        Set.ncard_union_le _ _
    _ ≤ 2 + 2 := add_le_add (P.ncard_rightNeighbors_le_two hgen τ)
        (P.ncard_leftNeighbors_le_two hgen τ)
    _ = 4 := by norm_num

private noncomputable def twoSegPath (a m b : ℂ) : Path a b where
  toFun t :=
    if (t : ℝ) ≤ 1 / 2 then
      ((1 - 2 * (t : ℝ)) : ℝ) • a + ((2 * (t : ℝ)) : ℝ) • m
    else
      ((2 - 2 * (t : ℝ)) : ℝ) • m + ((2 * (t : ℝ) - 1) : ℝ) • b
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · fun_prop
    · fun_prop
    · intro t ht
      have ht' : (t : ℝ) = 1 / 2 := ht
      rw [ht']
      norm_num
  source' := by norm_num
  target' := by norm_num

private lemma twoSegPath_of_le (a m b : ℂ) {t : unitInterval} (h : (t : ℝ) ≤ 1 / 2) :
    twoSegPath a m b t = ((1 - 2 * (t : ℝ)) : ℝ) • a + ((2 * (t : ℝ)) : ℝ) • m := by
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  simp only [h, ↓reduceIte]

private lemma twoSegPath_of_gt (a m b : ℂ) {t : unitInterval} (h : (1 / 2 : ℝ) < t) :
    twoSegPath a m b t = ((2 - 2 * (t : ℝ)) : ℝ) • m + ((2 * (t : ℝ) - 1) : ℝ) • b := by
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  simp only [not_le.mpr h, ↓reduceIte]

private lemma twoSegPath_strictMono_re {a m b : ℂ} (h1 : a.re < m.re) (h2 : m.re < b.re) :
    StrictMono (fun t : unitInterval ↦ (twoSegPath a m b t).re) := by
  intro t₁ t₂ hlt
  have h12 : (t₁ : ℝ) < (t₂ : ℝ) := hlt
  dsimp only [twoSegPath, Path.coe_mk_mk]
  split_ifs with c1 c2 c2
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith
  · exfalso; linarith
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith

/-- The trapezoid adjacency graph `P.trapGraph hgen` is topologically planar in `ℂ`. -/
theorem PolygonalDomain.isTopologicallyPlanar_trapGraph (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) : (P.trapGraph hgen).IsTopologicallyPlanar := by
  classical
  let ν : P.ActiveTrap hgen → ℂ := P.trapCenter hgen
  have hν_inj : Function.Injective ν := by
    intro τ₁ τ₂ heq
    by_contra hne
    have h1 : ν τ₁ ∈ P.openTrap hgen τ₁ := P.trapCenter_mem_openTrap hgen τ₁
    have h2 : ν τ₂ ∈ P.openTrap hgen τ₂ := P.trapCenter_mem_openTrap hgen τ₂
    rw [heq] at h1
    exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne) h1 h2
  let γR : ∀ {τ₁ τ₂ : P.ActiveTrap hgen}, P.trapRightAdj hgen τ₁ τ₂ → Path (ν τ₁) (ν τ₂) :=
    fun {τ₁ τ₂} _ ↦ twoSegPath (ν τ₁) (P.portalMid hgen τ₁ τ₂) (ν τ₂)
  have hγR_re1 : ∀ {τ₁ τ₂} (_ : P.trapRightAdj hgen τ₁ τ₂),
      (ν τ₁).re < (P.portalMid hgen τ₁ τ₂).re := fun {τ₁ _} _ ↦ by
    rw [P.trapCenter_re hgen τ₁]
    exact P.slabMid_lt_slabRight τ₁.1.1
  have hγR_re2 : ∀ {τ₁ τ₂} (h : P.trapRightAdj hgen τ₁ τ₂),
      (P.portalMid hgen τ₁ τ₂).re < (ν τ₂).re := fun {τ₁ τ₂} h ↦ by
    rw [P.trapCenter_re hgen τ₂]
    change P.slabRight τ₁.1.1 < P.slabMid τ₂.1.1
    rw [P.slabRight_eq_slabLeft_succ h.1]
    exact P.slabLeft_lt_slabMid τ₂.1.1
  have hγR_inj : ∀ {τ₁ τ₂} (h : P.trapRightAdj hgen τ₁ τ₂), Function.Injective (γR h) :=
    fun h t₁ t₂ heq ↦
      (twoSegPath_strictMono_re (hγR_re1 h) (hγR_re2 h)).injective (congrArg Complex.re heq)
  have hγR_half1 : ∀ {τ₁ τ₂} (h : P.trapRightAdj hgen τ₁ τ₂) {t : unitInterval},
      (0 : ℝ) < t → (t : ℝ) < 1 / 2 →
      γR h t ∈ P.openTrap hgen τ₁ ∧ P.slabMid τ₁.1.1 < (γR h t).re := by
    intro τ₁ τ₂ h t ht0 ht5
    have hval := twoSegPath_of_le (ν τ₁) (P.portalMid hgen τ₁ τ₂) (ν τ₂) ht5.le
    have hc := (P.mem_openTrap_iff hgen τ₁ _).mp (P.trapCenter_mem_openTrap hgen τ₁)
    have hm_closed : P.portalMid hgen τ₁ τ₂ ∈ P.closedTrap hgen τ₁ := by
      have hm := P.portalMid_mem_openPortal hgen h
      have hcp : P.portalMid hgen τ₁ τ₂ ∈ P.closedPortal hgen τ₁ τ₂ :=
        ⟨hm.1, hm.2.1.le, hm.2.2.le⟩
      rw [P.closedPortal_eq_inter_closedTrap hgen h] at hcp
      exact hcp.1
    have hm_mem := (P.mem_closedTrap_iff hgen τ₁ _).mp hm_closed
    have hab : (1 - 2 * (t : ℝ)) + (2 * (t : ℝ)) = 1 := by ring
    have hre : (γR h t).re = (1 - 2 * (t : ℝ)) * (ν τ₁).re +
        (2 * (t : ℝ)) * (P.portalMid hgen τ₁ τ₂).re := by
      change (twoSegPath _ _ _ t).re = _; rw [hval]; simp [Complex.real_smul]
    have him : (γR h t).im = (1 - 2 * (t : ℝ)) * (ν τ₁).im +
        (2 * (t : ℝ)) * (P.portalMid hgen τ₁ τ₂).im := by
      change (twoSegPath _ _ _ t).im = _; rw [hval]; simp [Complex.real_smul]
    have hre_mid : (ν τ₁).re = P.slabMid τ₁.1.1 := P.trapCenter_re hgen τ₁
    have hre_port : (P.portalMid hgen τ₁ τ₂).re = P.slabRight τ₁.1.1 := rfl
    refine ⟨(P.mem_openTrap_iff hgen τ₁ _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hre]; nlinarith [hc.1, hm_mem.1]
    · rw [hre]; nlinarith [hc.2.1, hm_mem.2.1]
    · rw [hre, him, P.edgeY_convex_comb _ hab]; nlinarith [hc.2.2.1, hm_mem.2.2.1]
    · rw [hre, him, P.edgeY_convex_comb _ hab]; nlinarith [hc.2.2.2, hm_mem.2.2.2]
    · rw [hre, hre_mid, hre_port]; nlinarith [P.slabMid_lt_slabRight τ₁.1.1]
  have hγR_half2 : ∀ {τ₁ τ₂} (h : P.trapRightAdj hgen τ₁ τ₂) {t : unitInterval},
      (1 / 2 : ℝ) < t → (t : ℝ) < 1 →
      γR h t ∈ P.openTrap hgen τ₂ ∧ (γR h t).re < P.slabMid τ₂.1.1 := by
    intro τ₁ τ₂ h t ht5 ht1
    have hval := twoSegPath_of_gt (ν τ₁) (P.portalMid hgen τ₁ τ₂) (ν τ₂) ht5
    have hc := (P.mem_openTrap_iff hgen τ₂ _).mp (P.trapCenter_mem_openTrap hgen τ₂)
    have hm_closed : P.portalMid hgen τ₁ τ₂ ∈ P.closedTrap hgen τ₂ := by
      have hm := P.portalMid_mem_openPortal hgen h
      have hcp : P.portalMid hgen τ₁ τ₂ ∈ P.closedPortal hgen τ₁ τ₂ :=
        ⟨hm.1, hm.2.1.le, hm.2.2.le⟩
      rw [P.closedPortal_eq_inter_closedTrap hgen h] at hcp
      exact hcp.2
    have hm_mem := (P.mem_closedTrap_iff hgen τ₂ _).mp hm_closed
    have hab : (2 - 2 * (t : ℝ)) + (2 * (t : ℝ) - 1) = 1 := by ring
    have hre : (γR h t).re = (2 - 2 * (t : ℝ)) * (P.portalMid hgen τ₁ τ₂).re +
        (2 * (t : ℝ) - 1) * (ν τ₂).re := by
      change (twoSegPath _ _ _ t).re = _; rw [hval]; simp [Complex.real_smul]
    have him : (γR h t).im = (2 - 2 * (t : ℝ)) * (P.portalMid hgen τ₁ τ₂).im +
        (2 * (t : ℝ) - 1) * (ν τ₂).im := by
      change (twoSegPath _ _ _ t).im = _; rw [hval]; simp [Complex.real_smul]
    have hre_mid : (ν τ₂).re = P.slabMid τ₂.1.1 := P.trapCenter_re hgen τ₂
    have hre_port : (P.portalMid hgen τ₁ τ₂).re = P.slabLeft τ₂.1.1 :=
      P.slabRight_eq_slabLeft_succ h.1
    refine ⟨(P.mem_openTrap_iff hgen τ₂ _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hre]; nlinarith [hm_mem.1, hc.1]
    · rw [hre]; nlinarith [hm_mem.2.1, hc.2.1]
    · rw [hre, him, P.edgeY_convex_comb _ hab]; nlinarith [hm_mem.2.2.1, hc.2.2.1]
    · rw [hre, him, P.edgeY_convex_comb _ hab]; nlinarith [hm_mem.2.2.2, hc.2.2.2]
    · rw [hre, hre_mid, hre_port]; nlinarith [P.slabLeft_lt_slabMid τ₂.1.1]
  have hγR_mid : ∀ {τ₁ τ₂} (h : P.trapRightAdj hgen τ₁ τ₂) {t : unitInterval},
      (t : ℝ) = 1 / 2 → γR h t = P.portalMid hgen τ₁ τ₂ := by
    intro τ₁ τ₂ h t ht
    change twoSegPath (ν τ₁) (P.portalMid hgen τ₁ τ₂) (ν τ₂) t = _
    rw [twoSegPath_of_le _ _ _ ht.le, ht]
    norm_num
  have hγR_avoid : ∀ {τ₁ τ₂} (h : P.trapRightAdj hgen τ₁ τ₂) (w : P.ActiveTrap hgen),
      ν w ∉ γR h '' Set.Ioo (0 : unitInterval) 1 := by
    rintro τ₁ τ₂ h w ⟨t, ⟨ht0, ht1⟩, hwt⟩
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
    · obtain ⟨hopen, hre⟩ := hγR_half1 h ht0' hlt
      have hτw : τ₁ = w := by
        by_contra hne
        exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne) hopen
          (hwt ▸ P.trapCenter_mem_openTrap hgen w)
      subst hτw
      have : (γR h t).re = P.slabMid τ₁.1.1 :=
        (congrArg Complex.re hwt).trans (P.trapCenter_re hgen τ₁)
      linarith
    · rw [hγR_mid h heq] at hwt
      have hw_open := (P.mem_openTrap_iff hgen w _).mp (P.trapCenter_mem_openTrap hgen w)
      have hx : (ν w).re ∈ P.xCoords := by
        rw [← hwt]; exact P.slabRight_mem_xCoords τ₁.1.1
      exact P.notMem_xCoords_of_mem_slab w.1.1 hw_open.1 hw_open.2.1 hx
    · obtain ⟨hopen, hre⟩ := hγR_half2 h hgt ht1'
      have hτw : τ₂ = w := by
        by_contra hne
        exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne) hopen
          (hwt ▸ P.trapCenter_mem_openTrap hgen w)
      subst hτw
      have : (γR h t).re = P.slabMid τ₂.1.1 :=
        (congrArg Complex.re hwt).trans (P.trapCenter_re hgen τ₂)
      linarith
  have hγR_disj : ∀ {a₁ b₁ a₂ b₂ : P.ActiveTrap hgen}
      (h₁ : P.trapRightAdj hgen a₁ b₁) (h₂ : P.trapRightAdj hgen a₂ b₂),
      (a₁, b₁) ≠ (a₂, b₂) →
      Disjoint (γR h₁ '' Set.Ioo (0 : unitInterval) 1)
        (γR h₂ '' Set.Ioo (0 : unitInterval) 1) := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ⟨h01, h11⟩, rfl⟩ ⟨t₂, ⟨h02, h12⟩, hz2⟩
    have ht01 : (0 : ℝ) < t₁ := h01
    have ht11 : (t₁ : ℝ) < 1 := h11
    have ht02 : (0 : ℝ) < t₂ := h02
    have ht12 : (t₂ : ℝ) < 1 := h12
    rcases lt_trichotomy (t₁ : ℝ) (1 / 2) with c1 | c1 | c1 <;>
    rcases lt_trichotomy (t₂ : ℝ) (1 / 2) with c2 | c2 | c2
    · obtain ⟨ho1, _⟩ := hγR_half1 h₁ ht01 c1
      obtain ⟨ho2, _⟩ := hγR_half1 h₂ ht02 c2
      have ha : a₁ = a₂ := by
        by_contra hne_a
        exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne_a) ho1 (hz2 ▸ ho2)
      subst ha
      have hv1 := twoSegPath_of_le (ν a₁) (P.portalMid hgen a₁ b₁) (ν b₁) c1.le
      have hv2 := twoSegPath_of_le (ν a₁) (P.portalMid hgen a₁ b₂) (ν b₂) c2.le
      have hre_eq : (γR h₂ t₂).re = (γR h₁ t₁).re := congrArg Complex.re hz2
      change (twoSegPath _ _ _ t₂).re = (twoSegPath _ _ _ t₁).re at hre_eq
      rw [hv1, hv2] at hre_eq
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at hre_eq
      have hport_re : (P.portalMid hgen a₁ b₁).re = (P.portalMid hgen a₁ b₂).re := rfl
      have hdiff_re : (P.portalMid hgen a₁ b₁).re - (ν a₁).re > 0 :=
        sub_pos.mpr (hγR_re1 h₁)
      have ht_eq : (t₂ : ℝ) = (t₁ : ℝ) := by nlinarith
      have him_eq : (γR h₂ t₂).im = (γR h₁ t₁).im := congrArg Complex.im hz2
      change (twoSegPath _ _ _ t₂).im = (twoSegPath _ _ _ t₁).im at him_eq
      rw [hv1, hv2, ht_eq] at him_eq
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at him_eq
      have hport_im : (P.portalMid hgen a₁ b₂).im = (P.portalMid hgen a₁ b₁).im := by nlinarith
      have hmid_eq : P.portalMid hgen a₁ b₂ = P.portalMid hgen a₁ b₁ :=
        Complex.ext hport_re.symm hport_im
      have hb := (P.eq_of_mem_openPortal_inter hgen h₁ h₂
        (P.portalMid_mem_openPortal hgen h₁)
        (hmid_eq ▸ P.portalMid_mem_openPortal hgen h₂)).2
      exact hne (by rw [hb])
    · obtain ⟨ho1, _⟩ := hγR_half1 h₁ ht01 c1
      rw [hγR_mid h₂ c2] at hz2
      have hx : (γR h₁ t₁).re ∈ P.xCoords := by
        rw [← hz2]; exact P.slabRight_mem_xCoords a₂.1.1
      have ho1' := (P.mem_openTrap_iff hgen a₁ _).mp ho1
      exact P.notMem_xCoords_of_mem_slab a₁.1.1 ho1'.1 ho1'.2.1 hx
    · obtain ⟨ho1, hre1⟩ := hγR_half1 h₁ ht01 c1
      obtain ⟨ho2, hre2⟩ := hγR_half2 h₂ c2 ht12
      have heq : a₁ = b₂ := by
        by_contra hne_ab
        exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne_ab) ho1 (hz2 ▸ ho2)
      subst heq
      have hre := congrArg Complex.re hz2
      linarith
    · obtain ⟨ho2, _⟩ := hγR_half1 h₂ ht02 c2
      rw [hγR_mid h₁ c1] at hz2
      have hx : (γR h₂ t₂).re ∈ P.xCoords := by
        rw [hz2]; exact P.slabRight_mem_xCoords a₁.1.1
      have ho2' := (P.mem_openTrap_iff hgen a₂ _).mp ho2
      exact P.notMem_xCoords_of_mem_slab a₂.1.1 ho2'.1 ho2'.2.1 hx
    · rw [hγR_mid h₁ c1, hγR_mid h₂ c2] at hz2
      have hab := P.eq_of_mem_openPortal_inter hgen h₁ h₂
        (P.portalMid_mem_openPortal hgen h₁)
        (hz2 ▸ P.portalMid_mem_openPortal hgen h₂)
      exact hne (Prod.ext hab.1 hab.2)
    · obtain ⟨ho2, _⟩ := hγR_half2 h₂ c2 ht12
      rw [hγR_mid h₁ c1] at hz2
      have hx : (γR h₂ t₂).re ∈ P.xCoords := by
        rw [hz2]; exact P.slabRight_mem_xCoords a₁.1.1
      have ho2' := (P.mem_openTrap_iff hgen b₂ _).mp ho2
      exact P.notMem_xCoords_of_mem_slab b₂.1.1 ho2'.1 ho2'.2.1 hx
    · obtain ⟨ho1, hre1⟩ := hγR_half2 h₁ c1 ht11
      obtain ⟨ho2, hre2⟩ := hγR_half1 h₂ ht02 c2
      have heq : b₁ = a₂ := by
        by_contra hne_ba
        exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne_ba) ho1 (hz2 ▸ ho2)
      subst heq
      have hre := congrArg Complex.re hz2
      linarith
    · obtain ⟨ho1, _⟩ := hγR_half2 h₁ c1 ht11
      rw [hγR_mid h₂ c2] at hz2
      have hx : (γR h₁ t₁).re ∈ P.xCoords := by
        rw [← hz2]; exact P.slabRight_mem_xCoords a₂.1.1
      have ho1' := (P.mem_openTrap_iff hgen b₁ _).mp ho1
      exact P.notMem_xCoords_of_mem_slab b₁.1.1 ho1'.1 ho1'.2.1 hx
    · obtain ⟨ho1, _⟩ := hγR_half2 h₁ c1 ht11
      obtain ⟨ho2, _⟩ := hγR_half2 h₂ c2 ht12
      have hb : b₁ = b₂ := by
        by_contra hne_b
        exact Set.disjoint_left.mp (P.disjoint_openTrap hgen hne_b) ho1 (hz2 ▸ ho2)
      subst hb
      have hv1 := twoSegPath_of_gt (ν a₁) (P.portalMid hgen a₁ b₁) (ν b₁) c1
      have hv2 := twoSegPath_of_gt (ν a₂) (P.portalMid hgen a₂ b₁) (ν b₁) c2
      have hre_eq : (γR h₂ t₂).re = (γR h₁ t₁).re := congrArg Complex.re hz2
      change (twoSegPath _ _ _ t₂).re = (twoSegPath _ _ _ t₁).re at hre_eq
      rw [hv1, hv2] at hre_eq
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at hre_eq
      have hport_re : (P.portalMid hgen a₁ b₁).re = (P.portalMid hgen a₂ b₁).re := by
        change P.slabRight a₁.1.1 = P.slabRight a₂.1.1
        rw [P.slabRight_eq_slabLeft_succ h₁.1, P.slabRight_eq_slabLeft_succ h₂.1]
      have hdiff_re : (ν b₁).re - (P.portalMid hgen a₁ b₁).re > 0 :=
        sub_pos.mpr (hγR_re2 h₁)
      have ht_eq : (t₂ : ℝ) = (t₁ : ℝ) := by nlinarith
      have him_eq : (γR h₂ t₂).im = (γR h₁ t₁).im := congrArg Complex.im hz2
      change (twoSegPath _ _ _ t₂).im = (twoSegPath _ _ _ t₁).im at him_eq
      rw [hv1, hv2, ht_eq] at him_eq
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at him_eq
      have hport_im : (P.portalMid hgen a₂ b₁).im = (P.portalMid hgen a₁ b₁).im := by nlinarith
      have hmid_eq : P.portalMid hgen a₂ b₁ = P.portalMid hgen a₁ b₁ :=
        Complex.ext hport_re.symm hport_im
      have ha := (P.eq_of_mem_openPortal_inter hgen h₁ h₂
        (P.portalMid_mem_openPortal hgen h₁)
        (hmid_eq ▸ P.portalMid_mem_openPortal hgen h₂)).1
      exact hne (by rw [ha])
  let γ : ∀ ⦃u v : P.ActiveTrap hgen⦄, (P.trapGraph hgen).Adj u v → Path (ν u) (ν v) :=
    fun {u v} h ↦ if hr : P.trapRightAdj hgen u v then γR hr else (γR (h.resolve_left hr)).symm
  have hγ_ioo : ∀ {u v} (h : (P.trapGraph hgen).Adj u v),
      (∃ hr : P.trapRightAdj hgen u v,
        γ h '' Set.Ioo (0 : unitInterval) 1 = γR hr '' Set.Ioo (0 : unitInterval) 1) ∨
      (∃ hl : P.trapRightAdj hgen v u,
        γ h '' Set.Ioo (0 : unitInterval) 1 = γR hl '' Set.Ioo (0 : unitInterval) 1) := by
    intro u v h
    dsimp only [γ]
    split_ifs with hr
    · exact Or.inl ⟨hr, rfl⟩
    · refine Or.inr ⟨h.resolve_left hr, ?_⟩
      ext z
      simp only [Set.mem_image, Set.mem_Ioo, Path.symm_apply]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have h0 : (0 : ℝ) < t := ht0
        have h1 : (t : ℝ) < 1 := ht1
        exact ⟨unitInterval.symm t,
          ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
           by change 1 - (t : ℝ) < 1; linarith⟩, rfl⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have h0 : (0 : ℝ) < t := ht0
        have h1 : (t : ℝ) < 1 := ht1
        exact ⟨unitInterval.symm t,
          ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
           by change 1 - (t : ℝ) < 1; linarith⟩, by simp⟩
  refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized hν_inj γ ?_ ?_ ?_
  · intro u v h
    dsimp only [γ]
    split_ifs with hr
    · exact hγR_inj hr
    · exact (hγR_inj (h.resolve_left hr)).comp unitInterval.symm_bijective.injective
  · intro u v h w
    rcases hγ_ioo h with ⟨hr, heq⟩ | ⟨hl, heq⟩ <;> rw [heq]
    · exact hγR_avoid hr w
    · exact hγR_avoid hl w
  · intro u v u' v' h h' hne
    rcases hγ_ioo h with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases hγ_ioo h' with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rw [e1, e2]
    · exact hγR_disj h1 h2 fun heq ↦ hne (by cases heq; rfl)
    · exact hγR_disj h1 h2 fun heq ↦ hne (by cases heq; exact Sym2.eq_swap)
    · exact hγR_disj h1 h2 fun heq ↦ hne (by cases heq; exact Sym2.eq_swap)
    · exact hγR_disj h1 h2 fun heq ↦ hne (by cases heq; rfl)

end PortalsAndGraph

/-! ### 2. Geodesic Infrastructure for Subregions and Arbitrary Polygonal Domains -/

section GeodesicConsequences

private lemma intrinsicEDist_le_of_convex {C D : Set ℂ} (hC : Convex ℝ C) (hCD : C ⊆ D)
    (x y : ↥D) (hx : x.1 ∈ C) (hy : y.1 ∈ C) :
    TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (dist x.1 y.1) := by
  have h1 := intrinsicEDist_le_of_lipschitz_convex (f := id) (K := 1) hC
    (fun z hz ↦ hCD hz) zero_le_one (fun z₁ _ z₂ _ ↦ by simp) hx hy x y rfl rfl
  simpa using h1

/-- Closed subregion `D_A = ⋃ τ ∈ A, closedTrap τ` determined by a subset `A` of active
trapezoids. -/
noncomputable def PolygonalDomain.subRegion (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (A : Set (P.ActiveTrap hgen)) : Set ℂ :=
  ⋃ τ ∈ A, P.closedTrap hgen τ

theorem PolygonalDomain.mem_subRegion_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (A : Set (P.ActiveTrap hgen)) (z : ℂ) :
    z ∈ P.subRegion hgen A ↔ ∃ τ ∈ A, z ∈ P.closedTrap hgen τ := by
  simp [PolygonalDomain.subRegion]

theorem PolygonalDomain.subRegion_univ (P : PolygonalDomain) (hgen : P.HasGenericVertices) :
    P.subRegion hgen Set.univ = P.freeSpace := by
  rw [P.freeSpace_eq_iUnion_closedTrap hgen, PolygonalDomain.subRegion]
  ext z; simp

theorem PolygonalDomain.isCompact_subRegion (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (A : Set (P.ActiveTrap hgen)) : IsCompact (P.subRegion hgen A) := by
  have : Finite A := Subtype.finite
  rw [PolygonalDomain.subRegion, Set.biUnion_eq_iUnion]
  exact isCompact_iUnion fun τ ↦ P.isCompact_closedTrap hgen τ.1

/-- On any trapezoid subregion `D_A` whose induced subgraph in `trapGraph` is connected,
`TauCeti.intrinsicEDist` is finite between every pair of points. -/
theorem PolygonalDomain.intrinsicEDist_ne_top_subRegion (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {A : Set (P.ActiveTrap hgen)}
    (hconn : ((P.trapGraph hgen).induce A).Connected)
    (p q : ↥(P.subRegion hgen A)) :
    TauCeti.intrinsicEDist p q ≠ ⊤ := by
  obtain ⟨τp, hτpA, hpτ⟩ := (P.mem_subRegion_iff hgen A p.1).mp p.2
  obtain ⟨τq, hτqA, hqτ⟩ := (P.mem_subRegion_iff hgen A q.1).mp q.2
  obtain ⟨w⟩ := hconn ⟨τp, hτpA⟩ ⟨τq, hτqA⟩
  have hwalk : ∀ {a b : A} (walk : ((P.trapGraph hgen).induce A).Walk a b)
      (x y : ↥(P.subRegion hgen A)),
      x.1 ∈ P.closedTrap hgen a.1 → y.1 ∈ P.closedTrap hgen b.1 →
      TauCeti.intrinsicEDist x y ≠ ⊤ := by
    intro a b walk
    induction walk with
    | @nil a =>
      intro x y hx hy
      have hsub : P.closedTrap hgen a.1 ⊆ P.subRegion hgen A := Set.subset_biUnion_of_mem a.2
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (intrinsicEDist_le_of_convex (P.convex_closedTrap hgen a.1) hsub x y hx hy)
    | @cons a b c hadj rest ih =>
      intro x y hx hy
      have hadj' : P.trapRightAdj hgen a.1 b.1 ∨ P.trapRightAdj hgen b.1 a.1 := hadj
      have hm_ex : ∃ m : ℂ, m ∈ P.closedTrap hgen a.1 ∧ m ∈ P.closedTrap hgen b.1 := by
        rcases hadj' with hr | hl
        · refine ⟨P.portalMid hgen a.1 b.1, ?_⟩
          have hp := P.portalMid_mem_openPortal hgen hr
          have hcp : P.portalMid hgen a.1 b.1 ∈ P.closedPortal hgen a.1 b.1 :=
            ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
          rwa [P.closedPortal_eq_inter_closedTrap hgen hr] at hcp
        · refine ⟨P.portalMid hgen b.1 a.1, ?_⟩
          have hp := P.portalMid_mem_openPortal hgen hl
          have hcp : P.portalMid hgen b.1 a.1 ∈ P.closedPortal hgen b.1 a.1 :=
            ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
          rw [P.closedPortal_eq_inter_closedTrap hgen hl] at hcp
          exact ⟨hcp.2, hcp.1⟩
      obtain ⟨m, hma, hmb⟩ := hm_ex
      let m' : ↥(P.subRegion hgen A) := ⟨m, Set.mem_biUnion a.2 hma⟩
      have hxm : TauCeti.intrinsicEDist x m' ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (intrinsicEDist_le_of_convex (P.convex_closedTrap hgen a.1)
            (Set.subset_biUnion_of_mem a.2) x m' hx hma)
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hxm, ih m' y hmb hy⟩)
        (TauCeti.intrinsicEDist_triangle x m' y)
  exact hwalk w p q hpτ hqτ

private lemma subRegion_finite_convex_cover (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (A : Set (P.ActiveTrap hgen)) :
    ∃ (M : ℕ) (F : Fin M → Set ℂ),
      (∀ i, IsClosed (F i)) ∧ P.subRegion hgen A = ⋃ i, F i ∧
      (∀ i, ∀ x y : ↥(P.subRegion hgen A), x.1 ∈ F i → y.1 ∈ F i →
        TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (1 * dist x.1 y.1)) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, fun i ↦ P.closedTrap hgen (e i).1,
    fun i ↦ (P.isCompact_closedTrap hgen (e i).1).isClosed, ?_, fun i x y hx hy ↦ ?_⟩
  · ext z
    simp only [PolygonalDomain.subRegion, Set.mem_iUnion]
    exact ⟨fun ⟨τ, hτ, hz⟩ ↦ ⟨e.symm ⟨τ, hτ⟩, by simpa using hz⟩,
      fun ⟨i, hz⟩ ↦ ⟨(e i).1, (e i).2, hz⟩⟩
  · rw [one_mul]
    exact intrinsicEDist_le_of_convex (P.convex_closedTrap hgen (e i).1)
      (Set.subset_biUnion_of_mem (e i).2) x y hx hy

/-- Continuity of `geodesicDist` on any connected trapezoid subregion `D_A`. -/
theorem PolygonalDomain.continuous_geodesicDist_subRegion (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {A : Set (P.ActiveTrap hgen)}
    (hconn : ((P.trapGraph hgen).induce A).Connected) :
    Continuous (fun pq : ↥(P.subRegion hgen A) × ↥(P.subRegion hgen A) ↦
      geodesicDist (P.subRegion hgen A) pq.1 pq.2) := by
  obtain ⟨_, F, hcl, hcov, hlip⟩ := subRegion_finite_convex_cover P hgen A
  exact continuous_geodesicDist_of_finite_closed_cover F hcl hcov zero_le_one hlip
    (P.intrinsicEDist_ne_top_subRegion hgen hconn)

/-- Existence of constant-speed geodesics on any connected trapezoid subregion `D_A`. -/
theorem PolygonalDomain.exists_geodesicCurve_subRegion (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {A : Set (P.ActiveTrap hgen)}
    (hconn : ((P.trapGraph hgen).induce A).Connected)
    (p q : ↥(P.subRegion hgen A)) :
    ∃ γ : ℝ → ↥(P.subRegion hgen A),
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        geodesicDist (P.subRegion hgen A) (γ s) (γ t) =
          |t - s| * geodesicDist (P.subRegion hgen A) p q) ∧
      eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p q := by
  obtain ⟨_, F, hcl, hcov, hlip⟩ := subRegion_finite_convex_cover P hgen A
  exact exists_geodesicCurve_of_finite_closed_cover (P.isCompact_subRegion hgen A)
    F hcl hcov zero_le_one hlip (P.intrinsicEDist_ne_top_subRegion hgen hconn) p q

/-- Existence of geodesic projections onto any nonempty compact subset of a connected trapezoid
subregion `D_A`. -/
theorem PolygonalDomain.exists_isGeodesicProjection_subRegion (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {A : Set (P.ActiveTrap hgen)}
    (hconn : ((P.trapGraph hgen).induce A).Connected)
    {L : Set ↥(P.subRegion hgen A)} (hL_comp : IsCompact L) (hL_ne : L.Nonempty)
    (p : ↥(P.subRegion hgen A)) :
    ∃ pL : ↥(P.subRegion hgen A), IsGeodesicProjection (P.subRegion hgen A) L p pL := by
  have hcont := P.continuous_geodesicDist_subRegion hgen hconn
  have hcont_p : Continuous (fun r : ↥(P.subRegion hgen A) ↦
      geodesicDist (P.subRegion hgen A) p r) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨pL, hpL_mem, hpL_min⟩ := hL_comp.exists_isMinOn hL_ne hcont_p.continuousOn
  exact ⟨pL, isGeodesicProjection_iff.mpr ⟨hpL_mem, fun r hr ↦ hpL_min hr⟩⟩

/-- Every `PolygonalDomain` (not necessarily generic) admits a finite cover of `P.freeSpace` by
compact convex subsets. -/
theorem PolygonalDomain.exists_finite_compact_convex_cover (P : PolygonalDomain) :
    ∃ (M : ℕ) (F : Fin M → Set ℂ),
      (∀ i, IsCompact (F i)) ∧ (∀ i, Convex ℝ (F i)) ∧ P.freeSpace = ⋃ i, F i := by
  classical
  obtain ⟨u, hu, hgen⟩ := P.exists_generic_rotation
  let e := rotAffEquiv u hu
  let he := isometry_rotAffEquiv u hu
  have he_symm_iso : Isometry e.symm := by
    rw [isometry_iff_dist_eq]
    intro x y
    have h1 := isometry_iff_dist_eq.mp he (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1.symm
  let P' := P.mapIso e he
  let _ : Fintype (P'.ActiveTrap hgen) := Fintype.ofFinite _
  let equiv : Fin (Fintype.card (P'.ActiveTrap hgen)) ≃ P'.ActiveTrap hgen :=
    (Fintype.equivFin _).symm
  refine ⟨Fintype.card (P'.ActiveTrap hgen),
    fun i ↦ e.symm '' P'.closedTrap hgen (equiv i), ?_, ?_, ?_⟩
  · intro i
    exact (P'.isCompact_closedTrap hgen (equiv i)).image he_symm_iso.continuous
  · intro i
    exact (P'.convex_closedTrap hgen (equiv i)).affine_image e.symm.toAffineMap
  · have hP' : P'.freeSpace = e '' P.freeSpace := P.mapIso_freeSpace e he
    have hcov := P'.freeSpace_eq_iUnion_closedTrap hgen
    ext z
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hz
      have hz' : e z ∈ P'.freeSpace := hP' ▸ Set.mem_image_of_mem e hz
      rw [hcov, Set.mem_iUnion] at hz'
      obtain ⟨τ, hτ⟩ := hz'
      exact ⟨equiv.symm τ, e z, by simpa using hτ, e.symm_apply_apply z⟩
    · rintro ⟨i, w, hw, rfl⟩
      have hw' : w ∈ P'.freeSpace := hcov ▸ Set.mem_iUnion.mpr ⟨equiv i, hw⟩
      rw [hP'] at hw'
      obtain ⟨x, hx, rfl⟩ := hw'
      simpa using hx

/-- Finite intrinsic distance between any two points of ANY `PolygonalDomain` free space. -/
theorem PolygonalDomain.intrinsicEDist_ne_top (P : PolygonalDomain) (p q : ↥P.freeSpace) :
    TauCeti.intrinsicEDist p q ≠ ⊤ := by
  obtain ⟨u, hu, hgen⟩ := P.exists_generic_rotation
  let e := rotAffEquiv u hu
  let he := isometry_rotAffEquiv u hu
  let P' := P.mapIso e he
  have hD : e '' P.freeSpace = P'.freeSpace := (P.mapIso_freeSpace e he).symm
  rw [← intrinsicEDist_mapIso e he hD p q]
  have hsub_eq : P'.subRegion hgen Set.univ = P'.freeSpace := P'.subRegion_univ hgen
  have hconn_univ : ((P'.trapGraph hgen).induce Set.univ).Connected := by
    have : Nonempty (P'.ActiveTrap hgen) := P'.nonempty_activeTrap hgen
    have hconn := P'.isConnected_trapGraph hgen
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    obtain ⟨w⟩ := hconn a.1 b.1
    exact ⟨w.induce Set.univ fun _ _ ↦ trivial⟩
  let p' : ↥(P'.subRegion hgen Set.univ) :=
    ⟨e p.1, hsub_eq.symm ▸ hD ▸ Set.mem_image_of_mem e p.2⟩
  let q' : ↥(P'.subRegion hgen Set.univ) :=
    ⟨e q.1, hsub_eq.symm ▸ hD ▸ Set.mem_image_of_mem e q.2⟩
  have hfin := P'.intrinsicEDist_ne_top_subRegion hgen hconn_univ p' q'
  have hcast : ∀ {D₁ D₂ : Set ℂ} (h : D₁ = D₂) (x y : ↥D₁),
      TauCeti.intrinsicEDist (⟨x.1, h ▸ x.2⟩ : ↥D₂) ⟨y.1, h ▸ y.2⟩ =
        TauCeti.intrinsicEDist x y := by
    rintro D₁ _ rfl x y; rfl
  have hfin2 : TauCeti.intrinsicEDist (⟨p'.1, hsub_eq ▸ p'.2⟩ : ↥P'.freeSpace)
      ⟨q'.1, hsub_eq ▸ q'.2⟩ ≠ ⊤ := by
    rwa [hcast hsub_eq p' q']
  exact hfin2

/-- Continuity of `geodesicDist` on every `PolygonalDomain` free space. -/
theorem PolygonalDomain.continuous_geodesicDist (P : PolygonalDomain) :
    Continuous (fun pq : ↥P.freeSpace × ↥P.freeSpace ↦ geodesicDist P.freeSpace pq.1 pq.2) := by
  obtain ⟨M, F, hcomp, hconv, hcov⟩ := P.exists_finite_compact_convex_cover
  exact continuous_geodesicDist_of_finite_closed_cover F (fun i ↦ (hcomp i).isClosed) hcov
    zero_le_one
    (fun i x y hx hy ↦ by
      rw [one_mul]
      exact intrinsicEDist_le_of_convex (hconv i) (hcov ▸ Set.subset_iUnion F i) x y hx hy)
    P.intrinsicEDist_ne_top

/-- Existence of geodesics on every `PolygonalDomain` free space. -/
theorem PolygonalDomain.exists_geodesicCurve (P : PolygonalDomain) (p q : ↥P.freeSpace) :
    ∃ γ : ℝ → ↥P.freeSpace,
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        geodesicDist P.freeSpace (γ s) (γ t) = |t - s| * geodesicDist P.freeSpace p q) ∧
      eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p q := by
  obtain ⟨M, F, hcomp, hconv, hcov⟩ := P.exists_finite_compact_convex_cover
  exact exists_geodesicCurve_of_finite_closed_cover P.isCompact_freeSpace F
    (fun i ↦ (hcomp i).isClosed) hcov zero_le_one
    (fun i x y hx hy ↦ by
      rw [one_mul]
      exact intrinsicEDist_le_of_convex (hconv i) (hcov ▸ Set.subset_iUnion F i) x y hx hy)
    P.intrinsicEDist_ne_top p q

/-- Finite intrinsic distance on every `SimplePolygonDomain`. -/
theorem SimplePolygonDomain.intrinsicEDist_ne_top (Q : SimplePolygonDomain) (p q : ↥Q.region) :
    TauCeti.intrinsicEDist p q ≠ ⊤ := by
  have heq : Q.toPolygonalDomain.freeSpace = Q.region := Q.toPolygonalDomain_freeSpace
  have hcast : ∀ {D₁ D₂ : Set ℂ} (h : D₁ = D₂) (x y : ↥D₁),
      TauCeti.intrinsicEDist (⟨x.1, h ▸ x.2⟩ : ↥D₂) ⟨y.1, h ▸ y.2⟩ =
        TauCeti.intrinsicEDist x y := by
    rintro D₁ _ rfl x y; rfl
  have hfin := Q.toPolygonalDomain.intrinsicEDist_ne_top ⟨p.1, heq.symm ▸ p.2⟩ ⟨q.1, heq.symm ▸ q.2⟩
  rwa [← hcast heq] at hfin

end GeodesicConsequences

end Papers.arxiv_2103_05931
