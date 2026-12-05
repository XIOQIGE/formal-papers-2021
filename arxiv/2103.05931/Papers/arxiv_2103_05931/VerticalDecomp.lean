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

public import Papers.arxiv_2103_05931.DomainGeom

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Topology.JordanCurve.Enclosure
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Vertical Trapezoidal Decomposition for Polygonal Domains

This module constructs the vertical slab and trapezoidal decomposition of any `PolygonalDomain` in
generic horizontal position (`HasGenericVertices`):

1. **Boundary indexing and generic position (`VertIdx`, `HasGenericVertices`,
   `exists_generic_rotation`)**: every polygonal domain admits a rigid rotation giving all vertices
   pairwise distinct real parts.
2. **Vertical slabs and trapezoids (`xCoords`, `sortedX`, `slabEdges`, `slabEdge`, `ActiveTrap`,
   `openTrap`, `closedTrap`, `freeSpace_eq_iUnion_closedTrap`)**: open and closed trapezoids are
   convex, compact, satisfy `closure (openTrap τ) = closedTrap τ`, and cover `P.freeSpace`
   finitely.

The vertical portal adjacency graph `trapGraph` and its geodesic consequences are developed in
`TrapGraph.lean`.
-/

public section

namespace Papers.arxiv_2103_05931

/-! ### 1. Boundary Indexing, Edge Non-Crossing, and Generic Rotations -/

section BoundaryAndGeneric

/-- Vertex injectivity of any `SimplePolygonDomain`. -/
theorem SimplePolygonDomain.vertex_injective (Q : SimplePolygonDomain) :
    Function.Injective Q.poly.toPolygon := by
  intro i j hij
  by_contra hne
  by_cases hrot : i = finRotate Q.poly.numVertices j
  · subst hrot
    exact Q.poly.isSimple.hasNondegenerateEdges j hij.symm
  · have hnot := Q.poly.isSimple.apply_notMem_edgeSet hne hrot
    rw [hij] at hnot
    exact hnot (Polygon.apply_mem_edgeSet_self ℝ Q.poly.toPolygon j)

/-- Boundary component index of a polygonal domain: `none` for the outer polygon, `some i` for
hole `i`. -/
abbrev PolygonalDomain.CompIdx (P : PolygonalDomain) : Type := Option (Fin P.numHoles)

/-- The `SimplePolygonDomain` corresponding to boundary component `c`. -/
@[expose] def PolygonalDomain.compPoly (P : PolygonalDomain) : P.CompIdx → SimplePolygonDomain
  | none => P.outer
  | some i => P.holes i

theorem PolygonalDomain.compPoly_none (P : PolygonalDomain) : P.compPoly none = P.outer := by rfl

theorem PolygonalDomain.compPoly_some (P : PolygonalDomain) (i : Fin P.numHoles) :
    P.compPoly (some i) = P.holes i := by rfl

/-- Vertex (equivalently directed-edge) index across all boundary components of `P`. -/
abbrev PolygonalDomain.VertIdx (P : PolygonalDomain) : Type :=
  Σ c : P.CompIdx, Fin (P.compPoly c).poly.numVertices

/-- Vertex coordinates `P.vert v ∈ ℂ` of vertex index `v`. -/
noncomputable def PolygonalDomain.vert (P : PolygonalDomain) (v : P.VertIdx) : ℂ :=
  (P.compPoly v.1).poly.toPolygon v.2

/-- Next vertex index along the same boundary cycle. -/
def PolygonalDomain.nextVertIdx (P : PolygonalDomain) (v : P.VertIdx) : P.VertIdx :=
  ⟨v.1, finRotate (P.compPoly v.1).poly.numVertices v.2⟩

/-- Closed boundary edge segment starting at `v`. -/
noncomputable def PolygonalDomain.edgeSet (P : PolygonalDomain) (v : P.VertIdx) : Set ℂ :=
  (P.compPoly v.1).poly.toPolygon.edgeSet ℝ v.2

theorem PolygonalDomain.vert_eq (P : PolygonalDomain) (v : P.VertIdx) :
    P.vert v = (P.compPoly v.1).poly.toPolygon v.2 := by rfl

theorem PolygonalDomain.nextVertIdx_eq (P : PolygonalDomain) (v : P.VertIdx) :
    P.nextVertIdx v = ⟨v.1, finRotate (P.compPoly v.1).poly.numVertices v.2⟩ := by rfl

theorem PolygonalDomain.edgeSet_eq (P : PolygonalDomain) (v : P.VertIdx) :
    P.edgeSet v = (P.compPoly v.1).poly.toPolygon.edgeSet ℝ v.2 := by rfl

theorem PolygonalDomain.isClosed_edgeSet (P : PolygonalDomain) (v : P.VertIdx) :
    IsClosed (P.edgeSet v) := by
  rw [P.edgeSet_eq, Polygon.edgeSet, affineSegment]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem PolygonalDomain.vert_mem_edgeSet (P : PolygonalDomain) (v : P.VertIdx) :
    P.vert v ∈ P.edgeSet v :=
  Polygon.apply_mem_edgeSet_self ℝ (P.compPoly v.1).poly.toPolygon v.2

theorem PolygonalDomain.nextVert_mem_edgeSet (P : PolygonalDomain) (v : P.VertIdx) :
    P.vert (P.nextVertIdx v) ∈ P.edgeSet v :=
  Polygon.apply_finRotate_mem_edgeSet ℝ (P.compPoly v.1).poly.toPolygon v.2

theorem PolygonalDomain.edgeSet_subset_comp_boundary (P : PolygonalDomain) (v : P.VertIdx) :
    P.edgeSet v ⊆ (P.compPoly v.1).boundary := by
  intro z hz
  rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
  exact Polygon.mem_boundary_iff.mpr ⟨v.2, hz⟩

theorem PolygonalDomain.boundary_eq_iUnion_edgeSet (P : PolygonalDomain) :
    P.boundary = ⋃ v : P.VertIdx, P.edgeSet v := by
  ext z
  rw [PolygonalDomain.boundary_eq_union, Set.mem_union, Set.mem_iUnion, Set.mem_iUnion]
  constructor
  · rintro (hout | ⟨i, hi⟩)
    · rw [SimplePolygonDomain.boundary_eq_polygon_boundary, Polygon.mem_boundary_iff] at hout
      obtain ⟨k, hk⟩ := hout
      exact ⟨⟨none, k⟩, hk⟩
    · rw [SimplePolygonDomain.boundary_eq_polygon_boundary, Polygon.mem_boundary_iff] at hi
      obtain ⟨k, hk⟩ := hi
      exact ⟨⟨some i, k⟩, hk⟩
  · rintro ⟨⟨none | i, k⟩, hk⟩
    · left
      rw [SimplePolygonDomain.boundary_eq_polygon_boundary, Polygon.mem_boundary_iff]
      exact ⟨k, hk⟩
    · right
      refine ⟨i, ?_⟩
      rw [SimplePolygonDomain.boundary_eq_polygon_boundary, Polygon.mem_boundary_iff]
      exact ⟨k, hk⟩

/-- Distinct boundary components of a polygonal domain have disjoint boundaries. -/
theorem PolygonalDomain.disjoint_comp_boundary (P : PolygonalDomain) {c₁ c₂ : P.CompIdx}
    (hne : c₁ ≠ c₂) : Disjoint (P.compPoly c₁).boundary (P.compPoly c₂).boundary := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  cases c₁ with
  | none =>
    cases c₂ with
    | none => exact hne rfl
    | some j =>
      have hsub : (P.holes j).region ⊆ TauCeti.jordanInside P.outer.boundary := by
        rw [SimplePolygonDomain.region_eq_filledHull]
        exact (P.holes_strictlyEnclosed j).filledHull_subset_jordanInside
          (P.holes j).isJordanCurve_boundary P.outer.isJordanCurve_boundary
      have hz_in : z ∈ TauCeti.jordanInside P.outer.boundary :=
        hsub (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hz₂)
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz_in hz₁
  | some i =>
    cases c₂ with
    | none =>
      have hsub : (P.holes i).region ⊆ TauCeti.jordanInside P.outer.boundary := by
        rw [SimplePolygonDomain.region_eq_filledHull]
        exact (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
          (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
      have hz_in : z ∈ TauCeti.jordanInside P.outer.boundary :=
        hsub (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hz₁)
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz_in hz₂
    | some j =>
      have hij : i ≠ j := fun h ↦ hne (congrArg some h)
      exact Set.disjoint_left.mp (P.holes_disjoint i j hij)
        (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hz₁)
        (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hz₂)

/-- Distinct vertex indices map to distinct points of `ℂ`. -/
theorem PolygonalDomain.vert_injective (P : PolygonalDomain) : Function.Injective P.vert := by
  intro v₁ v₂ h
  by_cases hc : v₁.1 = v₂.1
  · rcases v₁ with ⟨c₁, i₁⟩
    rcases v₂ with ⟨c₂, i₂⟩
    dsimp only at hc
    subst hc
    have hi : i₁ = i₂ := (P.compPoly c₁).vertex_injective h
    subst hi
    rfl
  · exfalso
    have h1 : P.vert v₁ ∈ (P.compPoly v₁.1).boundary :=
      P.edgeSet_subset_comp_boundary v₁ (P.vert_mem_edgeSet v₁)
    have h2 : P.vert v₂ ∈ (P.compPoly v₂.1).boundary :=
      P.edgeSet_subset_comp_boundary v₂ (P.vert_mem_edgeSet v₂)
    rw [h] at h1
    exact Set.disjoint_left.mp (P.disjoint_comp_boundary hc) h1 h2

/-- Any intersection point of two distinct boundary edges of `P` is a shared vertex. -/
theorem PolygonalDomain.exists_vert_of_mem_edgeSet_inter (P : PolygonalDomain)
    {v₁ v₂ : P.VertIdx} (hne : v₁ ≠ v₂) {z : ℂ}
    (hz₁ : z ∈ P.edgeSet v₁) (hz₂ : z ∈ P.edgeSet v₂) :
    ∃ v : P.VertIdx, z = P.vert v := by
  by_cases hc : v₁.1 = v₂.1
  · rcases v₁ with ⟨c₁, i₁⟩
    rcases v₂ with ⟨c₂, i₂⟩
    dsimp only at hc
    subst hc
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    rcases (P.compPoly c₁).poly.isSimple.eq_vertex_of_mem_edgeSet hi hz₁ hz₂ with
      ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨⟨c₁, i₂⟩, rfl⟩
    · exact ⟨⟨c₁, i₁⟩, rfl⟩
  · exfalso
    exact Set.disjoint_left.mp (P.disjoint_comp_boundary hc)
      (P.edgeSet_subset_comp_boundary v₁ hz₁) (P.edgeSet_subset_comp_boundary v₂ hz₂)

/-- Generic horizontal position: all vertices of `P` have pairwise distinct real parts. -/
def PolygonalDomain.HasGenericVertices (P : PolygonalDomain) : Prop :=
  Function.Injective (fun v : P.VertIdx ↦ (P.vert v).re)

/-- Unfolding of `HasGenericVertices` as injectivity of `v ↦ (P.vert v).re`. -/
theorem PolygonalDomain.HasGenericVertices.injective_vert_re {P : PolygonalDomain}
    (hgen : P.HasGenericVertices) :
    Function.Injective (fun v : P.VertIdx ↦ (P.vert v).re) := hgen

/-- Constructor for `HasGenericVertices` from injectivity of `v ↦ (P.vert v).re`. -/
theorem PolygonalDomain.hasGenericVertices_of_injective_vert_re {P : PolygonalDomain}
    (h : Function.Injective (fun v : P.VertIdx ↦ (P.vert v).re)) :
    P.HasGenericVertices := h

/-- Every polygonal domain admits a unit rotation placing its vertices in generic horizontal
position. -/
theorem PolygonalDomain.exists_generic_rotation (P : PolygonalDomain) :
    ∃ (u : ℂ) (hu : ‖u‖ = 1),
      (P.mapIso (rotAffEquiv u hu) (isometry_rotAffEquiv u hu)).HasGenericVertices := by
  classical
  let F : Finset ℂ := Finset.univ.image P.vert
  obtain ⟨u, hu, hgen⟩ := exists_unit_generic_re F
  refine ⟨u, hu, ?_⟩
  let e := rotAffEquiv u hu
  let he := isometry_rotAffEquiv u hu
  let P' := P.mapIso e he
  have hcast : ∀ {Q₁ Q₂ : SimplePolygonDomain} (h : Q₁ = Q₂) (k : Fin Q₁.poly.numVertices),
      Q₁.poly.toPolygon k = Q₂.poly.toPolygon (k.cast (by rw [h])) := by
    rintro Q₁ _ rfl k; rfl
  have hpull : ∀ v' : P'.VertIdx, ∃ v : P.VertIdx, P'.vert v' = u * P.vert v := by
    rintro ⟨c', k'⟩
    cases c' with
    | none =>
      have houter : P'.compPoly none = P.outer.mapIso e he := P.mapIso_outer e he
      let k1 : Fin (P.outer.mapIso e he).poly.numVertices := k'.cast (by rw [houter])
      let k : Fin P.outer.poly.numVertices := k1.cast (P.outer.mapIso_numVertices e he)
      refine ⟨⟨none, k⟩, ?_⟩
      change (P'.compPoly none).poly.toPolygon k' = u * P.outer.poly.toPolygon k
      rw [hcast houter k', P.outer.mapIso_vertex e he k1, rotAffEquiv_apply]
    | some i' =>
      let i : Fin P.numHoles := i'.cast (P.mapIso_numHoles e he)
      have hhole : P'.compPoly (some i') = (P.holes i).mapIso e he := P.mapIso_holes e he i'
      let k1 : Fin ((P.holes i).mapIso e he).poly.numVertices := k'.cast (by rw [hhole])
      let k : Fin (P.holes i).poly.numVertices := k1.cast ((P.holes i).mapIso_numVertices e he)
      refine ⟨⟨some i, k⟩, ?_⟩
      change (P'.compPoly (some i')).poly.toPolygon k' = u * (P.holes i).poly.toPolygon k
      rw [hcast hhole k', (P.holes i).mapIso_vertex e he k1, rotAffEquiv_apply]
  intro v₁' v₂' hre
  by_contra hne'
  obtain ⟨v₁, hv₁⟩ := hpull v₁'
  obtain ⟨v₂, hv₂⟩ := hpull v₂'
  have hv_ne : P.vert v₁ ≠ P.vert v₂ := by
    intro heq
    apply hne'
    apply P'.vert_injective
    rw [hv₁, hv₂, heq]
  exact hgen (P.vert v₁) (Finset.mem_image.mpr ⟨v₁, Finset.mem_univ _, rfl⟩)
    (P.vert v₂) (Finset.mem_image.mpr ⟨v₂, Finset.mem_univ _, rfl⟩) hv_ne (by
      rwa [← hv₁, ← hv₂])

end BoundaryAndGeneric

/-! ### 2. Slabs, Edge Functions, and Trapezoidal Decomposition -/

section SlabsAndTrapezoids

/-- Any ray emitted from an interior point of a simple polygon must strike its boundary. -/
theorem SimplePolygonDomain.exists_mem_boundary_of_ray (Q : SimplePolygonDomain) {z : ℂ}
    (hz : z ∈ Q.interior) (v : ℂ) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ z + (t : ℂ) * v ∈ Q.boundary := by
  by_contra hnone
  push Not at hnone
  let R : Set ℂ := (fun t : ℝ ↦ z + (t : ℂ) * v) '' Set.Ici (0 : ℝ)
  have hR_conn : IsPreconnected R :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hR_disj : Disjoint R Q.boundary := by
    rw [Set.disjoint_left]
    rintro w ⟨t, ht, rfl⟩ hbd
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp only [Complex.ofReal_zero, zero_mul, add_zero] at hbd
      have hz' : z ∈ TauCeti.jordanInside Q.boundary :=
        SimplePolygonDomain.interior_eq_jordanInside _ ▸ hz
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz' hbd
    · exact hnone t hpos hbd
  have hzR : z ∈ R := ⟨0, le_rfl, by simp⟩
  have hsub : R ⊆ Q.interior := by
    rw [SimplePolygonDomain.interior_eq_jordanInside]
    rcases Q.isJordanCurve_boundary.subset_jordanInside_or_jordanOutside hR_conn hR_disj with
      hin | hout
    · exact hin
    · exfalso
      have hz_out := hout hzR
      have hz_in : z ∈ TauCeti.jordanInside Q.boundary :=
        SimplePolygonDomain.interior_eq_jordanInside _ ▸ hz
      exact TauCeti.mem_jordanOutside_iff.mp hz_out (TauCeti.jordanInside_subset_filledHull _ hz_in)
  have hR_bdd : Bornology.IsBounded R :=
    Q.isCompact_region.isBounded.subset
      (hsub.trans fun w hw ↦
        SimplePolygonDomain.region_eq_filledHull _ ▸
          TauCeti.jordanInside_subset_filledHull _
            (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hw))
  obtain ⟨C, hC⟩ := hR_bdd.subset_closedBall 0
  have hC0 : 0 ≤ C := by
    have := hC hzR
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg _).trans this
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (C + ‖z‖ + 1) / ‖v‖
  have ht_pos : 0 ≤ t := by positivity
  have hw_ball : z + (t : ℂ) * v ∈ Metric.closedBall (0 : ℂ) C := hC ⟨t, ht_pos, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw_ball
  have hnorm_tv : ‖(t : ℂ) * v‖ = C + ‖z‖ + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos]
    dsimp only [t]
    exact div_mul_cancel₀ _ hv_pos.ne'
  have htri : ‖(t : ℂ) * v‖ - ‖z‖ ≤ ‖z + (t : ℂ) * v‖ := by
    have h1 := norm_add_le (z + (t : ℂ) * v) (-z)
    simp only [add_neg_cancel_comm, norm_neg] at h1
    linarith
  linarith

/-- Sorted finset of distinct vertex x-coordinates of `P`. -/
noncomputable def PolygonalDomain.xCoords (P : PolygonalDomain) : Finset ℝ :=
  Finset.univ.image (fun v : P.VertIdx ↦ (P.vert v).re)

theorem PolygonalDomain.mem_xCoords_iff (P : PolygonalDomain) (x : ℝ) :
    x ∈ P.xCoords ↔ ∃ v : P.VertIdx, (P.vert v).re = x := by
  simp [PolygonalDomain.xCoords]

theorem PolygonalDomain.three_le_card_xCoords (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) : 3 ≤ P.xCoords.card := by
  rw [PolygonalDomain.xCoords, Finset.card_image_of_injective _ hgen]
  have h3 : 3 ≤ P.outer.poly.numVertices := P.outer.poly.isSimple.three_le
  have hle : P.outer.poly.numVertices ≤ Fintype.card P.VertIdx := by
    have hinj : Function.Injective
        (fun k : Fin P.outer.poly.numVertices ↦ (⟨none, k⟩ : P.VertIdx)) :=
      fun _ _ h ↦ by cases h; rfl
    simpa using Fintype.card_le_of_injective _ hinj
  exact h3.trans hle

/-- Strictly increasing enumeration of all vertex x-coordinates of `P`. -/
noncomputable def PolygonalDomain.sortedX (P : PolygonalDomain) : Fin P.xCoords.card ↪o ℝ :=
  P.xCoords.orderEmbOfFin rfl

theorem PolygonalDomain.range_sortedX (P : PolygonalDomain) :
    Set.range P.sortedX = (P.xCoords : Set ℝ) :=
  Finset.range_orderEmbOfFin P.xCoords rfl

theorem PolygonalDomain.sortedX_mem_xCoords (P : PolygonalDomain) (k : Fin P.xCoords.card) :
    P.sortedX k ∈ P.xCoords :=
  Finset.orderEmbOfFin_mem P.xCoords rfl k

/-- Number of vertical slabs between consecutive vertex x-coordinates. -/
noncomputable def PolygonalDomain.numSlabs (P : PolygonalDomain) : ℕ :=
  P.xCoords.card - 1

theorem PolygonalDomain.numSlabs_eq (P : PolygonalDomain) :
    P.numSlabs = P.xCoords.card - 1 := by rfl

theorem PolygonalDomain.two_le_numSlabs (P : PolygonalDomain) (hgen : P.HasGenericVertices) :
    2 ≤ P.numSlabs := by
  have h := P.three_le_card_xCoords hgen
  dsimp only [PolygonalDomain.numSlabs]
  omega

/-- Left x-coordinate of slab `s`. -/
noncomputable def PolygonalDomain.slabLeft (P : PolygonalDomain) (s : Fin P.numSlabs) : ℝ :=
  P.sortedX ⟨s.1, by have := s.2; dsimp only [PolygonalDomain.numSlabs] at this; omega⟩

/-- Right x-coordinate of slab `s`. -/
noncomputable def PolygonalDomain.slabRight (P : PolygonalDomain) (s : Fin P.numSlabs) : ℝ :=
  P.sortedX ⟨s.1 + 1, by have := s.2; dsimp only [PolygonalDomain.numSlabs] at this; omega⟩

/-- Midpoint x-coordinate of slab `s`. -/
noncomputable def PolygonalDomain.slabMid (P : PolygonalDomain) (s : Fin P.numSlabs) : ℝ :=
  (P.slabLeft s + P.slabRight s) / 2

theorem PolygonalDomain.slabLeft_eq_sortedX (P : PolygonalDomain) (s : Fin P.numSlabs)
    (hs : s.1 < P.xCoords.card) : P.slabLeft s = P.sortedX ⟨s.1, hs⟩ := by rfl

theorem PolygonalDomain.slabRight_eq_sortedX (P : PolygonalDomain) (s : Fin P.numSlabs)
    (hs : s.1 + 1 < P.xCoords.card) : P.slabRight s = P.sortedX ⟨s.1 + 1, hs⟩ := by rfl

theorem PolygonalDomain.slabRight_mem_xCoords (P : PolygonalDomain) (s : Fin P.numSlabs) :
    P.slabRight s ∈ P.xCoords :=
  P.sortedX_mem_xCoords _

theorem PolygonalDomain.slabLeft_mem_xCoords (P : PolygonalDomain) (s : Fin P.numSlabs) :
    P.slabLeft s ∈ P.xCoords :=
  P.sortedX_mem_xCoords _

theorem PolygonalDomain.slabLeft_lt_slabRight (P : PolygonalDomain) (s : Fin P.numSlabs) :
    P.slabLeft s < P.slabRight s :=
  P.sortedX.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.1))

theorem PolygonalDomain.slabLeft_lt_slabMid (P : PolygonalDomain) (s : Fin P.numSlabs) :
    P.slabLeft s < P.slabMid s := by
  have := P.slabLeft_lt_slabRight s; dsimp only [PolygonalDomain.slabMid]; linarith

theorem PolygonalDomain.slabMid_lt_slabRight (P : PolygonalDomain) (s : Fin P.numSlabs) :
    P.slabMid s < P.slabRight s := by
  have := P.slabLeft_lt_slabRight s; dsimp only [PolygonalDomain.slabMid]; linarith

theorem PolygonalDomain.slabRight_eq_slabLeft_succ (P : PolygonalDomain)
    {s₁ s₂ : Fin P.numSlabs} (h : s₁.1 + 1 = s₂.1) :
    P.slabRight s₁ = P.slabLeft s₂ := by
  dsimp only [PolygonalDomain.slabRight, PolygonalDomain.slabLeft]
  congr 1
  exact Fin.ext h

theorem PolygonalDomain.slabRight_le_slabLeft_of_lt (P : PolygonalDomain)
    {s₁ s₂ : Fin P.numSlabs} (h : s₁.1 < s₂.1) :
    P.slabRight s₁ ≤ P.slabLeft s₂ :=
  P.sortedX.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt h))

/-- No vertex x-coordinate lies strictly inside `(slabLeft s, slabRight s)`. -/
theorem PolygonalDomain.notMem_xCoords_of_mem_slab (P : PolygonalDomain) (s : Fin P.numSlabs)
    {x : ℝ} (hL : P.slabLeft s < x) (hR : x < P.slabRight s) : x ∉ P.xCoords := by
  intro hx
  have hx' : x ∈ Set.range P.sortedX := by
    rw [P.range_sortedX]; exact hx
  obtain ⟨k, rfl⟩ := hx'
  have h1 : s.1 < k.1 := P.sortedX.lt_iff_lt.mp hL
  have h2 : k.1 < s.1 + 1 := P.sortedX.lt_iff_lt.mp hR
  omega

/-- Every `x ∉ P.xCoords` strictly between the leftmost and rightmost vertex x-coordinates lies in
the interior of a unique slab `s`. -/
theorem PolygonalDomain.exists_slab_of_notMem_xCoords (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {x : ℝ} (hx : x ∉ P.xCoords)
    (hmin : P.sortedX ⟨0, by have := P.three_le_card_xCoords hgen; omega⟩ < x)
    (hmax : x < P.sortedX ⟨P.xCoords.card - 1, by have := P.three_le_card_xCoords hgen; omega⟩) :
    ∃ s : Fin P.numSlabs, P.slabLeft s < x ∧ x < P.slabRight s := by
  classical
  have hcard : 3 ≤ P.xCoords.card := P.three_le_card_xCoords hgen
  let S : Finset (Fin P.xCoords.card) := Finset.univ.filter fun k ↦ P.sortedX k < x
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin⟩⟩
  let k := S.max' hS_ne
  have hk_lt : P.sortedX k < x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hk_lt_card : k.1 < P.xCoords.card := k.2
  have hk_lt_last : k.1 < P.xCoords.card - 1 := by
    by_contra hge
    have hk_eq : k = ⟨P.xCoords.card - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hk_eq] at hk_lt
    linarith
  refine ⟨⟨k.1, hk_lt_last⟩, hk_lt, ?_⟩
  let k' : Fin P.xCoords.card := ⟨k.1 + 1, by omega⟩
  have hk'_not : k' ∉ S := fun hm ↦ by
    have hle := Finset.le_max' S k' hm
    have : k'.1 ≤ k.1 := hle
    dsimp only [k'] at this
    omega
  have hx_le : x ≤ P.sortedX k' := by
    by_contra hlt
    push Not at hlt
    exact hk'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hx_ne : x ≠ P.sortedX k' := fun heq ↦ by
    apply hx
    rw [heq]
    exact P.sortedX_mem_xCoords k'
  exact lt_of_le_of_ne hx_le hx_ne

/-- Minimum x-coordinate of edge `e`. -/
noncomputable def PolygonalDomain.edgeXMin (P : PolygonalDomain) (e : P.VertIdx) : ℝ :=
  min (P.vert e).re (P.vert (P.nextVertIdx e)).re

/-- Maximum x-coordinate of edge `e`. -/
noncomputable def PolygonalDomain.edgeXMax (P : PolygonalDomain) (e : P.VertIdx) : ℝ :=
  max (P.vert e).re (P.vert (P.nextVertIdx e)).re

theorem PolygonalDomain.edgeXMin_eq_min (P : PolygonalDomain) (e : P.VertIdx) :
    P.edgeXMin e = min (P.vert e).re (P.vert (P.nextVertIdx e)).re := by rfl

theorem PolygonalDomain.edgeXMax_eq_max (P : PolygonalDomain) (e : P.VertIdx) :
    P.edgeXMax e = max (P.vert e).re (P.vert (P.nextVertIdx e)).re := by rfl

theorem PolygonalDomain.edgeXMin_lt_edgeXMax (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (e : P.VertIdx) : P.edgeXMin e < P.edgeXMax e := by
  have hne : (P.vert e).re ≠ (P.vert (P.nextVertIdx e)).re := by
    intro heq
    have hidx := hgen heq
    exact (P.compPoly e.1).poly.isSimple.hasNondegenerateEdges e.2 (congrArg P.vert hidx)
  dsimp only [PolygonalDomain.edgeXMin, PolygonalDomain.edgeXMax]
  exact lt_of_le_of_ne (min_le_max) (by
    intro h
    rcases le_total (P.vert e).re (P.vert (P.nextVertIdx e)).re with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h; exact hne h
    · rw [min_eq_right hle, max_eq_left hle] at h; exact hne h.symm)

theorem PolygonalDomain.edgeXMin_mem_xCoords (P : PolygonalDomain) (e : P.VertIdx) :
    P.edgeXMin e ∈ P.xCoords := by
  dsimp only [PolygonalDomain.edgeXMin, PolygonalDomain.xCoords]
  rcases min_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with h | h <;> rw [h]
  · exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨P.nextVertIdx e, Finset.mem_univ _, rfl⟩

theorem PolygonalDomain.edgeXMax_mem_xCoords (P : PolygonalDomain) (e : P.VertIdx) :
    P.edgeXMax e ∈ P.xCoords := by
  dsimp only [PolygonalDomain.edgeXMax, PolygonalDomain.xCoords]
  rcases max_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with h | h <;> rw [h]
  · exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨P.nextVertIdx e, Finset.mem_univ _, rfl⟩

/-- Affine y-coordinate function along the line supporting edge `e`. -/
noncomputable def PolygonalDomain.edgeY (P : PolygonalDomain) (e : P.VertIdx) (x : ℝ) : ℝ :=
  let p := P.vert e
  let q := P.vert (P.nextVertIdx e)
  p.im + ((x - p.re) / (q.re - p.re)) * (q.im - p.im)

theorem PolygonalDomain.continuous_edgeY (P : PolygonalDomain) (e : P.VertIdx) :
    Continuous (P.edgeY e) := by
  unfold PolygonalDomain.edgeY
  fun_prop

theorem PolygonalDomain.edgeY_convex_comb (P : PolygonalDomain) (e : P.VertIdx)
    {a b x₁ x₂ : ℝ} (hab : a + b = 1) :
    P.edgeY e (a * x₁ + b * x₂) = a * P.edgeY e x₁ + b * P.edgeY e x₂ := by
  unfold PolygonalDomain.edgeY
  dsimp only
  set p := P.vert e
  set q := P.vert (P.nextVertIdx e)
  have h1 : a * x₁ + b * x₂ - p.re = a * (x₁ - p.re) + b * (x₂ - p.re) := by
    calc a * x₁ + b * x₂ - p.re = a * x₁ + b * x₂ - (a + b) * p.re := by rw [hab, one_mul]
      _ = a * (x₁ - p.re) + b * (x₂ - p.re) := by ring
  rw [h1, add_div, add_mul]
  calc p.im + (a * (x₁ - p.re) / (q.re - p.re) * (q.im - p.im) +
        b * (x₂ - p.re) / (q.re - p.re) * (q.im - p.im))
      = (a + b) * p.im + (a * ((x₁ - p.re) / (q.re - p.re) * (q.im - p.im)) +
        b * ((x₂ - p.re) / (q.re - p.re) * (q.im - p.im))) := by rw [hab, one_mul]; ring
    _ = a * (p.im + (x₁ - p.re) / (q.re - p.re) * (q.im - p.im)) +
        b * (p.im + (x₂ - p.re) / (q.re - p.re) * (q.im - p.im)) := by ring

/-- Algebraic characterization of membership in a boundary edge under `HasGenericVertices`. -/
theorem PolygonalDomain.mem_edgeSet_iff_eq_edgeY (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (e : P.VertIdx) (z : ℂ) :
    z ∈ P.edgeSet e ↔ z.re ∈ Set.Icc (P.edgeXMin e) (P.edgeXMax e) ∧ z.im = P.edgeY e z.re := by
  set p := P.vert e
  set q := P.vert (P.nextVertIdx e)
  have hne : q.re - p.re ≠ 0 := by
    intro h0
    have hre : p.re = q.re := by linarith
    have hidx := hgen hre
    exact (P.compPoly e.1).poly.isSimple.hasNondegenerateEdges e.2 (congrArg P.vert hidx)
  have hedge_def : z ∈ P.edgeSet e ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      z = AffineMap.lineMap p q t := by
    dsimp only [PolygonalDomain.edgeSet, Polygon.edgeSet, affineSegment, Set.mem_image, p, q,
      PolygonalDomain.vert, PolygonalDomain.nextVertIdx]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
  rw [hedge_def]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hre : (AffineMap.lineMap p q t).re = p.re + t * (q.re - p.re) := by
      simp [AffineMap.lineMap_apply, Complex.real_smul]; ring
    have him : (AffineMap.lineMap p q t).im = p.im + t * (q.im - p.im) := by
      simp [AffineMap.lineMap_apply, Complex.real_smul]; ring
    have ht_eq : ((AffineMap.lineMap p q t).re - p.re) / (q.re - p.re) = t := by
      rw [hre]; field_simp; ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [PolygonalDomain.edgeXMin]
      rw [hre]
      rcases le_total p.re q.re with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; nlinarith
    · dsimp only [PolygonalDomain.edgeXMax]
      rw [hre]
      rcases le_total p.re q.re with hle | hle
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hle]; nlinarith
    · dsimp only [PolygonalDomain.edgeY]
      rw [ht_eq, him]
  · rintro ⟨⟨hmin, hmax⟩, him⟩
    let t : ℝ := (z.re - p.re) / (q.re - p.re)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [t, PolygonalDomain.edgeXMin, PolygonalDomain.edgeXMax] at hmin hmax ⊢
      rcases lt_or_gt_of_ne (sub_ne_zero.mp hne).symm with hlt | hlt
      · have hpos : 0 < q.re - p.re := sub_pos.mpr hlt
        rw [min_eq_left hlt.le] at hmin
        rw [max_eq_right hlt.le] at hmax
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · have hneg : q.re - p.re < 0 := sub_neg.mpr hlt
        rw [min_eq_right hlt.le] at hmin
        rw [max_eq_left hlt.le] at hmax
        exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le,
          by rw [div_le_iff_of_neg hneg]; linarith⟩
    refine ⟨t, ht_mem, ?_⟩
    apply Complex.ext
    · have hre : (AffineMap.lineMap p q t).re = p.re + t * (q.re - p.re) := by
        simp [AffineMap.lineMap_apply, Complex.real_smul]; ring
      rw [hre]
      dsimp only [t]
      have : (z.re - p.re) / (q.re - p.re) * (q.re - p.re) = z.re - p.re :=
        div_mul_cancel₀ _ hne
      linarith
    · have him' : (AffineMap.lineMap p q t).im = p.im + t * (q.im - p.im) := by
        simp [AffineMap.lineMap_apply, Complex.real_smul]; ring
      rw [him']
      dsimp only [PolygonalDomain.edgeY] at him
      dsimp only [t]
      linarith

/-- Edge `e` spans slab `s` completely. -/
def PolygonalDomain.edgeCrossesSlab (P : PolygonalDomain) (s : Fin P.numSlabs)
    (e : P.VertIdx) : Prop :=
  P.edgeXMin e ≤ P.slabLeft s ∧ P.slabRight s ≤ P.edgeXMax e

theorem PolygonalDomain.edgeCrossesSlab_iff (P : PolygonalDomain) (s : Fin P.numSlabs)
    (e : P.VertIdx) :
    P.edgeCrossesSlab s e ↔ P.edgeXMin e ≤ P.slabLeft s ∧ P.slabRight s ≤ P.edgeXMax e := by
  rfl

theorem PolygonalDomain.edgeCrossesSlab_iff_mem_Icc (P : PolygonalDomain) (s : Fin P.numSlabs)
    (e : P.VertIdx) {x : ℝ} (hL : P.slabLeft s < x) (hR : x < P.slabRight s) :
    P.edgeCrossesSlab s e ↔ x ∈ Set.Icc (P.edgeXMin e) (P.edgeXMax e) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hL.le, hR.le.trans h2⟩
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hgt
      push Not at hgt
      exact P.notMem_xCoords_of_mem_slab s hgt (h1.trans_lt hR) (P.edgeXMin_mem_xCoords e)
    · by_contra hlt
      push Not at hlt
      exact P.notMem_xCoords_of_mem_slab s (hL.trans_le h2) hlt (P.edgeXMax_mem_xCoords e)

/-- Two distinct edges spanning slab `s` never intersect at any `x ∈ (slabLeft s, slabRight s)`. -/
theorem PolygonalDomain.edgeY_ne_of_ne_in_slab (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) {e₁ e₂ : P.VertIdx} (hne : e₁ ≠ e₂)
    (h1 : P.edgeCrossesSlab s e₁) (h2 : P.edgeCrossesSlab s e₂)
    {x : ℝ} (hL : P.slabLeft s < x) (hR : x < P.slabRight s) :
    P.edgeY e₁ x ≠ P.edgeY e₂ x := by
  intro heq
  let z : ℂ := ⟨x, P.edgeY e₁ x⟩
  have hz1 : z ∈ P.edgeSet e₁ :=
    (P.mem_edgeSet_iff_eq_edgeY hgen e₁ z).mpr
      ⟨(P.edgeCrossesSlab_iff_mem_Icc s e₁ hL hR).mp h1, rfl⟩
  have hz2 : z ∈ P.edgeSet e₂ :=
    (P.mem_edgeSet_iff_eq_edgeY hgen e₂ z).mpr
      ⟨(P.edgeCrossesSlab_iff_mem_Icc s e₂ hL hR).mp h2, heq⟩
  obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter hne hz1 hz2
  have hx : x ∈ P.xCoords := by
    have hx_eq : x = (P.vert v).re := congrArg Complex.re hv
    rw [hx_eq]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  exact P.notMem_xCoords_of_mem_slab s hL hR hx

/-- Strict vertical order between two edges crossing slab `s` is constant across
`(slabLeft s, slabRight s)` and weak across `[slabLeft s, slabRight s]`. -/
theorem PolygonalDomain.edgeY_lt_of_mid_lt (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) {e₁ e₂ : P.VertIdx}
    (h1 : P.edgeCrossesSlab s e₁) (h2 : P.edgeCrossesSlab s e₂)
    (hmid : P.edgeY e₁ (P.slabMid s) < P.edgeY e₂ (P.slabMid s))
    {x : ℝ} (hL : P.slabLeft s < x) (hR : x < P.slabRight s) :
    P.edgeY e₁ x < P.edgeY e₂ x := by
  have hne : e₁ ≠ e₂ := fun h ↦ by subst h; exact lt_irrefl _ hmid
  by_contra hge
  push Not at hge
  have hgt : P.edgeY e₂ x < P.edgeY e₁ x :=
    lt_of_le_of_ne hge (P.edgeY_ne_of_ne_in_slab hgen s hne h1 h2 hL hR).symm
  let f : ℝ → ℝ := fun t ↦ P.edgeY e₂ t - P.edgeY e₁ t
  have hf_cont : Continuous f := (P.continuous_edgeY e₂).sub (P.continuous_edgeY e₁)
  have hf_mid : 0 < f (P.slabMid s) := sub_pos.mpr hmid
  have hf_x : f x < 0 := sub_neg.mpr hgt
  rcases lt_or_gt_of_ne (show x ≠ P.slabMid s by intro h; rw [h] at hgt; linarith) with hxm | hmx
  · have h0 : (0 : ℝ) ∈ Set.Icc (f x) (f (P.slabMid s)) := ⟨hf_x.le, hf_mid.le⟩
    obtain ⟨c, ⟨hxc, hcm⟩, hfc⟩ := intermediate_value_Icc hxm.le hf_cont.continuousOn h0
    have hcL : P.slabLeft s < c := hL.trans_le hxc
    have hcR : c < P.slabRight s := hcm.trans_lt (P.slabMid_lt_slabRight s)
    exact P.edgeY_ne_of_ne_in_slab hgen s hne h1 h2 hcL hcR (sub_eq_zero.mp hfc).symm
  · have h0 : (0 : ℝ) ∈ Set.Icc (f x) (f (P.slabMid s)) := ⟨hf_x.le, hf_mid.le⟩
    obtain ⟨c, ⟨hmc, hcx⟩, hfc⟩ := intermediate_value_Icc' hmx.le hf_cont.continuousOn h0
    have hcL : P.slabLeft s < c := (P.slabLeft_lt_slabMid s).trans_le hmc
    have hcR : c < P.slabRight s := hcx.trans_lt hR
    exact P.edgeY_ne_of_ne_in_slab hgen s hne h1 h2 hcL hcR (sub_eq_zero.mp hfc).symm

theorem PolygonalDomain.edgeY_le_of_mid_lt (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) {e₁ e₂ : P.VertIdx}
    (h1 : P.edgeCrossesSlab s e₁) (h2 : P.edgeCrossesSlab s e₂)
    (hmid : P.edgeY e₁ (P.slabMid s) < P.edgeY e₂ (P.slabMid s))
    {x : ℝ} (hL : P.slabLeft s ≤ x) (hR : x ≤ P.slabRight s) :
    P.edgeY e₁ x ≤ P.edgeY e₂ x := by
  by_contra hgt
  push Not at hgt
  let f : ℝ → ℝ := fun t ↦ P.edgeY e₂ t - P.edgeY e₁ t
  have hf_cont : Continuous f := (P.continuous_edgeY e₂).sub (P.continuous_edgeY e₁)
  have hf_mid : 0 < f (P.slabMid s) := sub_pos.mpr hmid
  have hf_x : f x < 0 := sub_neg.mpr hgt
  have h1' : P.slabLeft s < P.slabMid s := P.slabLeft_lt_slabMid s
  have h2' : P.slabMid s < P.slabRight s := P.slabMid_lt_slabRight s
  have hne : x ≠ P.slabMid s := fun h ↦ by rw [h] at hgt; linarith
  have hopen : IsOpen (f ⁻¹' Set.Iio 0) := isOpen_Iio.preimage hf_cont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen x hf_x
  let d : ℝ := |P.slabMid s - x|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  let t : ℝ := min (1 / 2) (δ / (2 * d))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let x' : ℝ := (1 - t) * x + t * P.slabMid s
  have hx'L : P.slabLeft s < x' := by dsimp only [x']; nlinarith
  have hx'R : x' < P.slabRight s := by dsimp only [x']; nlinarith
  have hdist : dist x' x < δ := by
    rw [Real.dist_eq]
    have hsub : x' - x = t * (P.slabMid s - x) := by dsimp only [x']; ring
    rw [hsub, abs_mul, abs_of_pos ht_pos]
    have ht_le : t ≤ δ / (2 * d) := min_le_right _ _
    calc t * d ≤ (δ / (2 * d)) * d := mul_le_mul_of_nonneg_right ht_le hd_pos.le
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have hfx' : f x' < 0 := hδ_sub hdist
  have hlt := P.edgeY_lt_of_mid_lt hgen s h1 h2 hmid hx'L hx'R
  dsimp only [f] at hfx'
  linarith

/-- Finset of all boundary edges crossing slab `s`. -/
noncomputable def PolygonalDomain.slabEdges (P : PolygonalDomain) (s : Fin P.numSlabs) :
    Finset P.VertIdx := by
  classical
  exact Finset.univ.filter (P.edgeCrossesSlab s)

theorem PolygonalDomain.mem_slabEdges_iff (P : PolygonalDomain) (s : Fin P.numSlabs)
    (e : P.VertIdx) : e ∈ P.slabEdges s ↔ P.edgeCrossesSlab s e := by
  classical
  simp [PolygonalDomain.slabEdges]

/-- Sorted finset of midpoint y-coordinates of edges crossing slab `s`. -/
noncomputable def PolygonalDomain.slabEdgeYs (P : PolygonalDomain) (s : Fin P.numSlabs) :
    Finset ℝ := by
  classical
  exact (P.slabEdges s).image (fun e ↦ P.edgeY e (P.slabMid s))

theorem PolygonalDomain.card_slabEdgeYs (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) : (P.slabEdgeYs s).card = (P.slabEdges s).card := by
  classical
  dsimp only [PolygonalDomain.slabEdgeYs]
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
  by_contra hne
  exact P.edgeY_ne_of_ne_in_slab hgen s hne
    ((P.mem_slabEdges_iff s e₁).mp he₁) ((P.mem_slabEdges_iff s e₂).mp he₂)
    (P.slabLeft_lt_slabMid s) (P.slabMid_lt_slabRight s) heq

/-- Strictly increasing enumeration of midpoint y-values of edges crossing slab `s`. -/
noncomputable def PolygonalDomain.slabEdgeYEmb (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) : Fin (P.slabEdges s).card ↪o ℝ :=
  (P.slabEdgeYs s).orderEmbOfFin (P.card_slabEdgeYs hgen s)

/-- The `j`-th edge crossing slab `s`, ordered from bottom to top. -/
noncomputable def PolygonalDomain.slabEdge (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin (P.slabEdges s).card) : P.VertIdx := by
  classical
  have hmem : P.slabEdgeYEmb hgen s j ∈ P.slabEdgeYs s :=
    Finset.orderEmbOfFin_mem (P.slabEdgeYs s) (P.card_slabEdgeYs hgen s) j
  dsimp only [PolygonalDomain.slabEdgeYs] at hmem
  exact (Finset.mem_image.mp hmem).choose

theorem PolygonalDomain.slabEdge_mem (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin (P.slabEdges s).card) :
    P.slabEdge hgen s j ∈ P.slabEdges s := by
  classical
  unfold PolygonalDomain.slabEdge
  exact (Exists.choose_spec (p := fun e ↦ e ∈ P.slabEdges s ∧
    P.edgeY e (P.slabMid s) = P.slabEdgeYEmb hgen s j) _).1

theorem PolygonalDomain.edgeY_slabEdge_mid (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin (P.slabEdges s).card) :
    P.edgeY (P.slabEdge hgen s j) (P.slabMid s) = P.slabEdgeYEmb hgen s j := by
  classical
  unfold PolygonalDomain.slabEdge
  exact (Exists.choose_spec (p := fun e ↦ e ∈ P.slabEdges s ∧
    P.edgeY e (P.slabMid s) = P.slabEdgeYEmb hgen s j) _).2

theorem PolygonalDomain.slabEdge_strictMono_mid (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) {j₁ j₂ : Fin (P.slabEdges s).card} (h : j₁ < j₂) :
    P.edgeY (P.slabEdge hgen s j₁) (P.slabMid s) <
      P.edgeY (P.slabEdge hgen s j₂) (P.slabMid s) := by
  rw [P.edgeY_slabEdge_mid hgen s j₁, P.edgeY_slabEdge_mid hgen s j₂]
  exact (P.slabEdgeYEmb hgen s).strictMono h

theorem PolygonalDomain.slabEdge_strictMono_Ioo (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) {j₁ j₂ : Fin (P.slabEdges s).card} (h : j₁ < j₂)
    {x : ℝ} (hL : P.slabLeft s < x) (hR : x < P.slabRight s) :
    P.edgeY (P.slabEdge hgen s j₁) x < P.edgeY (P.slabEdge hgen s j₂) x :=
  P.edgeY_lt_of_mid_lt hgen s ((P.mem_slabEdges_iff s _).mp (P.slabEdge_mem hgen s j₁))
    ((P.mem_slabEdges_iff s _).mp (P.slabEdge_mem hgen s j₂))
    (P.slabEdge_strictMono_mid hgen s h) hL hR

theorem PolygonalDomain.slabEdge_mono_Icc (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) {j₁ j₂ : Fin (P.slabEdges s).card} (h : j₁ ≤ j₂)
    {x : ℝ} (hL : P.slabLeft s ≤ x) (hR : x ≤ P.slabRight s) :
    P.edgeY (P.slabEdge hgen s j₁) x ≤ P.edgeY (P.slabEdge hgen s j₂) x := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact P.edgeY_le_of_mid_lt hgen s ((P.mem_slabEdges_iff s _).mp (P.slabEdge_mem hgen s j₁))
      ((P.mem_slabEdges_iff s _).mp (P.slabEdge_mem hgen s j₂))
      (P.slabEdge_strictMono_mid hgen s hlt) hL hR

theorem PolygonalDomain.slabEdge_surj (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) {e : P.VertIdx} (he : e ∈ P.slabEdges s) :
    ∃ j : Fin (P.slabEdges s).card, P.slabEdge hgen s j = e := by
  classical
  have hy : P.edgeY e (P.slabMid s) ∈ Set.range (P.slabEdgeYEmb hgen s) := by
    rw [PolygonalDomain.slabEdgeYEmb, Finset.range_orderEmbOfFin]
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  obtain ⟨j, hj⟩ := hy
  refine ⟨j, ?_⟩
  by_contra hne
  exact P.edgeY_ne_of_ne_in_slab hgen s hne
    ((P.mem_slabEdges_iff s _).mp (P.slabEdge_mem hgen s j))
    ((P.mem_slabEdges_iff s _).mp he)
    (P.slabLeft_lt_slabMid s) (P.slabMid_lt_slabRight s)
    ((P.edgeY_slabEdge_mid hgen s j).trans hj)

/-- Raw open trapezoid between consecutive edges `j` and `j + 1` in slab `s`. -/
noncomputable def PolygonalDomain.openTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) : Set ℂ :=
  {z : ℂ | P.slabLeft s < z.re ∧ z.re < P.slabRight s ∧
    P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) z.re < z.im ∧
    z.im < P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re}

theorem PolygonalDomain.mem_openTrapRaw_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) (z : ℂ) :
    z ∈ P.openTrapRaw hgen s j ↔
      P.slabLeft s < z.re ∧ z.re < P.slabRight s ∧
      P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) z.re < z.im ∧
      z.im < P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re := by rfl

/-- Raw closed trapezoid between consecutive edges `j` and `j + 1` in slab `s`. -/
noncomputable def PolygonalDomain.closedTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) : Set ℂ :=
  {z : ℂ | P.slabLeft s ≤ z.re ∧ z.re ≤ P.slabRight s ∧
    P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) z.re ≤ z.im ∧
    z.im ≤ P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re}

/-- Canonical center point inside `openTrapRaw hgen s j`. -/
noncomputable def PolygonalDomain.trapCenterRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) : ℂ :=
  ⟨P.slabMid s,
    (P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) (P.slabMid s) +
      P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) (P.slabMid s)) / 2⟩

theorem PolygonalDomain.trapCenterRaw_mem (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    P.trapCenterRaw hgen s j ∈ P.openTrapRaw hgen s j := by
  have hlt := P.slabEdge_strictMono_mid hgen s
    (show (⟨j.1, by omega⟩ : Fin (P.slabEdges s).card) < ⟨j.1 + 1, by omega⟩ from
      Nat.lt_succ_self j.1)
  refine ⟨P.slabLeft_lt_slabMid s, P.slabMid_lt_slabRight s, ?_, ?_⟩ <;>
    dsimp only [PolygonalDomain.trapCenterRaw] <;> linarith

theorem PolygonalDomain.isOpen_openTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    IsOpen (P.openTrapRaw hgen s j) := by
  have h1 : IsOpen {z : ℂ | P.slabLeft s < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < P.slabRight s} :=
    isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) z.re < z.im} :=
    isOpen_lt ((P.continuous_edgeY _).comp Complex.continuous_re) Complex.continuous_im
  have h4 : IsOpen {z : ℂ | z.im < P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re} :=
    isOpen_lt Complex.continuous_im ((P.continuous_edgeY _).comp Complex.continuous_re)
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext z
  simp only [PolygonalDomain.openTrapRaw, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

private lemma convex_comb_lt {a b x₁ x₂ c₁ c₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : c₁ < x₁) (h2 : c₂ < x₂) : a * c₁ + b * c₂ < a * x₁ + b * x₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

private lemma convex_comb_le {a b x₁ x₂ c₁ c₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : c₁ ≤ x₁) (h2 : c₂ ≤ x₂) : a * c₁ + b * c₂ ≤ a * x₁ + b * x₂ :=
  add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

theorem PolygonalDomain.convex_openTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    Convex ℝ (P.openTrapRaw hgen s j) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
  have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
  have hL : P.slabLeft s = a * P.slabLeft s + b * P.slabLeft s := by
    linear_combination -P.slabLeft s * hab
  have hR : P.slabRight s = a * P.slabRight s + b * P.slabRight s := by
    linear_combination -P.slabRight s * hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre, hL]; exact convex_comb_lt ha hb hab hz₁.1 hz₂.1
  · rw [hre, hR]; exact convex_comb_lt ha hb hab hz₁.2.1 hz₂.2.1
  · rw [hre, him, P.edgeY_convex_comb _ hab]; exact convex_comb_lt ha hb hab hz₁.2.2.1 hz₂.2.2.1
  · rw [hre, him, P.edgeY_convex_comb _ hab]; exact convex_comb_lt ha hb hab hz₁.2.2.2 hz₂.2.2.2

theorem PolygonalDomain.convex_closedTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    Convex ℝ (P.closedTrapRaw hgen s j) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
  have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
  have hL : P.slabLeft s = a * P.slabLeft s + b * P.slabLeft s := by
    linear_combination -P.slabLeft s * hab
  have hR : P.slabRight s = a * P.slabRight s + b * P.slabRight s := by
    linear_combination -P.slabRight s * hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre, hL]; exact convex_comb_le ha hb hz₁.1 hz₂.1
  · rw [hre, hR]; exact convex_comb_le ha hb hz₁.2.1 hz₂.2.1
  · rw [hre, him, P.edgeY_convex_comb _ hab]; exact convex_comb_le ha hb hz₁.2.2.1 hz₂.2.2.1
  · rw [hre, him, P.edgeY_convex_comb _ hab]; exact convex_comb_le ha hb hz₁.2.2.2 hz₂.2.2.2

theorem PolygonalDomain.isClosed_closedTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    IsClosed (P.closedTrapRaw hgen s j) := by
  have h1 : IsClosed {z : ℂ | P.slabLeft s ≤ z.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | z.re ≤ P.slabRight s} :=
    isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {z : ℂ | P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) z.re ≤ z.im} :=
    isClosed_le ((P.continuous_edgeY _).comp Complex.continuous_re) Complex.continuous_im
  have h4 : IsClosed {z : ℂ | z.im ≤ P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re} :=
    isClosed_le Complex.continuous_im ((P.continuous_edgeY _).comp Complex.continuous_re)
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext z
  simp only [PolygonalDomain.closedTrapRaw, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

theorem PolygonalDomain.isCompact_closedTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    IsCompact (P.closedTrapRaw hgen s j) := by
  refine Metric.isCompact_of_isClosed_isBounded (P.isClosed_closedTrapRaw hgen s j) ?_
  have hcomp_Icc : IsCompact (Set.Icc (P.slabLeft s) (P.slabRight s)) := isCompact_Icc
  have hne_Icc : (Set.Icc (P.slabLeft s) (P.slabRight s)).Nonempty :=
    ⟨P.slabLeft s, le_rfl, (P.slabLeft_lt_slabRight s).le⟩
  obtain ⟨x₁, _, hx₁⟩ := hcomp_Icc.exists_isMinOn hne_Icc
    (P.continuous_edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩)).continuousOn
  obtain ⟨x₂, _, hx₂⟩ := hcomp_Icc.exists_isMaxOn hne_Icc
    (P.continuous_edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩)).continuousOn
  let M : ℝ := max |P.slabLeft s| |P.slabRight s| +
    max |P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) x₁|
        |P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) x₂|
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre_abs : |z.re| ≤ max |P.slabLeft s| |P.slabRight s| := by
    rw [abs_le]
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _ |>.trans hz.1)
    · exact hz.2.1.trans ((le_abs_self _).trans (le_max_right _ _))
  have him_lo : P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) x₁ ≤ z.im :=
    (hx₁ ⟨hz.1, hz.2.1⟩).trans hz.2.2.1
  have him_hi : z.im ≤ P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) x₂ :=
    hz.2.2.2.trans (hx₂ ⟨hz.1, hz.2.1⟩)
  have him_abs : |z.im| ≤ max |P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) x₁|
      |P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) x₂| := by
    rw [abs_le]
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _ |>.trans him_lo)
    · exact him_hi.trans ((le_abs_self _).trans (le_max_right _ _))
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  linarith

theorem PolygonalDomain.closure_openTrapRaw (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    closure (P.openTrapRaw hgen s j) = P.closedTrapRaw hgen s j := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
      (P.isClosed_closedTrapRaw hgen s j)
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c := P.trapCenterRaw hgen s j
    have hc := P.trapCenterRaw_mem hgen s j
    let t : ℝ := min (1 / 2) (ε / (2 * (‖c - z‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let w : ℂ := (1 - t) • z + t • c
    have hw_open : w ∈ P.openTrapRaw hgen s j := by
      have hab : (1 - t) + t = 1 := by ring
      have hre : w.re = (1 - t) * z.re + t * c.re := by simp [w, Complex.real_smul]
      have him : w.im = (1 - t) * z.im + t * c.im := by simp [w, Complex.real_smul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre]; nlinarith [hz.1, hc.1]
      · rw [hre]; nlinarith [hz.2.1, hc.2.1]
      · rw [hre, him, P.edgeY_convex_comb _ hab]; nlinarith [hz.2.2.1, hc.2.2.1]
      · rw [hre, him, P.edgeY_convex_comb _ hab]; nlinarith [hz.2.2.2, hc.2.2.2]
    refine ⟨w, hw_open, ?_⟩
    rw [dist_comm, Complex.dist_eq]
    have hdiff : w - z = (t : ℂ) * (c - z) := by
      simp only [w, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ ε / (2 * (‖c - z‖ + 1)) := min_le_right _ _
    have hden : 0 < ‖c - z‖ + 1 := by positivity
    calc t * ‖c - z‖ ≤ (ε / (2 * (‖c - z‖ + 1))) * (‖c - z‖ + 1) := by
          have h1 : t * ‖c - z‖ ≤ t * (‖c - z‖ + 1) := by nlinarith
          have h2 : t * (‖c - z‖ + 1) ≤ (ε / (2 * (‖c - z‖ + 1))) * (‖c - z‖ + 1) :=
            mul_le_mul_of_nonneg_right ht_le hden.le
          exact h1.trans h2
      _ = ε / 2 := by field_simp
      _ < ε := by linarith

/-- Every raw open trapezoid is disjoint from the domain boundary `P.boundary`. -/
theorem PolygonalDomain.disjoint_openTrapRaw_boundary (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    Disjoint (P.openTrapRaw hgen s j) P.boundary := by
  rw [Set.disjoint_left]
  intro z hz hbd
  rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
  obtain ⟨e, he⟩ := hbd
  obtain ⟨hx_mem, hy_eq⟩ := (P.mem_edgeSet_iff_eq_edgeY hgen e z).mp he
  have hcross : e ∈ P.slabEdges s :=
    (P.mem_slabEdges_iff s e).mpr
      ((P.edgeCrossesSlab_iff_mem_Icc s e hz.1 hz.2.1).mpr hx_mem)
  obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen s hcross
  by_cases hkj : k.1 ≤ j.1
  · have hle : P.edgeY (P.slabEdge hgen s k) z.re ≤
        P.edgeY (P.slabEdge hgen s ⟨j.1, by omega⟩) z.re :=
      P.slabEdge_mono_Icc hgen s (Fin.mk_le_mk.mpr hkj) hz.1.le hz.2.1.le
    linarith [hz.2.2.1]
  · have hge : P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re ≤
        P.edgeY (P.slabEdge hgen s k) z.re :=
      P.slabEdge_mono_Icc hgen s (Fin.mk_le_mk.mpr (by omega)) hz.1.le hz.2.1.le
    linarith [hz.2.2.2]

/-- All-or-nothing principle: every raw open trapezoid is either contained in `P.interiorFreeSpace`
or disjoint from it. -/
theorem PolygonalDomain.openTrapRaw_subset_or_disjoint (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (s : Fin P.numSlabs) (j : Fin ((P.slabEdges s).card - 1)) :
    P.openTrapRaw hgen s j ⊆ P.interiorFreeSpace ∨
      Disjoint (P.openTrapRaw hgen s j) P.interiorFreeSpace := by
  let V : Set ℂ := (P.outer.region)ᶜ ∪ ⋃ i : Fin P.numHoles, (P.holes i).interior
  have hV_open : IsOpen V :=
    P.outer.isCompact_region.isClosed.isOpen_compl.union
      (isOpen_iUnion fun i ↦ by
        rw [SimplePolygonDomain.interior_eq_jordanInside]
        exact (P.holes i).isJordanCurve_boundary.isOpen_jordanInside)
  have hdisj_UV : Disjoint P.interiorFreeSpace V := by
    rw [Set.disjoint_left]
    intro z hz hV
    rw [P.mem_interiorFreeSpace_iff] at hz
    rcases hV with hout | hhole
    · exact hout (SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hz.1))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhole
      exact hz.2 i (SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hi))
  have hcover : P.openTrapRaw hgen s j ⊆ P.interiorFreeSpace ∪ V := by
    intro z hz
    have hnbd : z ∉ P.boundary :=
      Set.disjoint_left.mp (P.disjoint_openTrapRaw_boundary hgen s j) hz
    rw [PolygonalDomain.boundary_eq_union, Set.mem_union, not_or] at hnbd
    by_cases hreg : z ∈ P.outer.region
    · have hz_out_int : z ∈ P.outer.interior := by
        rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
        exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hreg, hnbd.1⟩
      by_cases hhole : ∃ i : Fin P.numHoles, z ∈ (P.holes i).region
      · obtain ⟨i, hi⟩ := hhole
        right; right
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
        exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hi,
          fun h ↦ hnbd.2 (Set.mem_iUnion.mpr ⟨i, h⟩)⟩
      · push Not at hhole
        left
        exact (P.mem_interiorFreeSpace_iff).mpr ⟨hz_out_int, hhole⟩
    · right; left; exact hreg
  have hconn := (P.convex_openTrapRaw hgen s j).isPreconnected
  by_cases hne : (P.openTrapRaw hgen s j ∩ P.interiorFreeSpace).Nonempty
  · left
    intro z hz
    by_contra hnot
    have hzV : z ∈ V := (hcover hz).resolve_left hnot
    have hinter := hconn P.interiorFreeSpace V P.isOpen_interiorFreeSpace hV_open hcover hne
      ⟨z, hz, hzV⟩
    obtain ⟨w, -, hw1, hw2⟩ := hinter
    exact Set.disjoint_left.mp hdisj_UV hw1 hw2
  · right
    rwa [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne

/-- An **active trapezoid** of the vertical decomposition of `(P, hgen)`: a slab index `s` and a
vertical slot `j` whose raw open trapezoid lies in `P.interiorFreeSpace`. -/
abbrev PolygonalDomain.ActiveTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices) : Type :=
  { τ : Σ s : Fin P.numSlabs, Fin ((P.slabEdges s).card - 1) //
    P.openTrapRaw hgen τ.1 τ.2 ⊆ P.interiorFreeSpace }

/-- Open trapezoid of an active trapezoid `τ`. -/
noncomputable def PolygonalDomain.openTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : Set ℂ :=
  P.openTrapRaw hgen τ.1.1 τ.1.2

/-- Closed trapezoid of an active trapezoid `τ`. -/
noncomputable def PolygonalDomain.closedTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : Set ℂ :=
  P.closedTrapRaw hgen τ.1.1 τ.1.2

/-- Center point inside `openTrap τ`. -/
noncomputable def PolygonalDomain.trapCenter (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : ℂ :=
  P.trapCenterRaw hgen τ.1.1 τ.1.2

/-- Bottom boundary edge of active trapezoid `τ`. -/
noncomputable def PolygonalDomain.botEdge (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : P.VertIdx :=
  P.slabEdge hgen τ.1.1 ⟨τ.1.2.1, by omega⟩

/-- Top boundary edge of active trapezoid `τ`. -/
noncomputable def PolygonalDomain.topEdge (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : P.VertIdx :=
  P.slabEdge hgen τ.1.1 ⟨τ.1.2.1 + 1, by omega⟩

theorem PolygonalDomain.botEdge_eq_slabEdge (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) (h : τ.1.2.1 < (P.slabEdges τ.1.1).card) :
    P.botEdge hgen τ = P.slabEdge hgen τ.1.1 ⟨τ.1.2.1, h⟩ := by rfl

theorem PolygonalDomain.topEdge_eq_slabEdge (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) (h : τ.1.2.1 + 1 < (P.slabEdges τ.1.1).card) :
    P.topEdge hgen τ = P.slabEdge hgen τ.1.1 ⟨τ.1.2.1 + 1, h⟩ := by rfl

theorem PolygonalDomain.botEdge_mem_slabEdges (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : P.botEdge hgen τ ∈ P.slabEdges τ.1.1 :=
  P.slabEdge_mem hgen τ.1.1 _

theorem PolygonalDomain.topEdge_mem_slabEdges (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : P.topEdge hgen τ ∈ P.slabEdges τ.1.1 :=
  P.slabEdge_mem hgen τ.1.1 _

theorem PolygonalDomain.mem_openTrap_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) (z : ℂ) :
    z ∈ P.openTrap hgen τ ↔
      P.slabLeft τ.1.1 < z.re ∧ z.re < P.slabRight τ.1.1 ∧
      P.edgeY (P.botEdge hgen τ) z.re < z.im ∧ z.im < P.edgeY (P.topEdge hgen τ) z.re := by rfl

theorem PolygonalDomain.mem_closedTrap_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) (z : ℂ) :
    z ∈ P.closedTrap hgen τ ↔
      P.slabLeft τ.1.1 ≤ z.re ∧ z.re ≤ P.slabRight τ.1.1 ∧
      P.edgeY (P.botEdge hgen τ) z.re ≤ z.im ∧ z.im ≤ P.edgeY (P.topEdge hgen τ) z.re := by rfl

theorem PolygonalDomain.trapCenter_re (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : (P.trapCenter hgen τ).re = P.slabMid τ.1.1 := by rfl

theorem PolygonalDomain.openTrap_subset_interiorFreeSpace (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (τ : P.ActiveTrap hgen) :
    P.openTrap hgen τ ⊆ P.interiorFreeSpace := τ.2

theorem PolygonalDomain.closedTrap_subset_freeSpace (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (τ : P.ActiveTrap hgen) :
    P.closedTrap hgen τ ⊆ P.freeSpace := by
  rw [PolygonalDomain.closedTrap, ← P.closure_openTrapRaw hgen τ.1.1 τ.1.2,
    ← P.closure_interiorFreeSpace]
  exact closure_mono τ.2

theorem PolygonalDomain.isOpen_openTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : IsOpen (P.openTrap hgen τ) :=
  P.isOpen_openTrapRaw hgen τ.1.1 τ.1.2

theorem PolygonalDomain.convex_openTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : Convex ℝ (P.openTrap hgen τ) :=
  P.convex_openTrapRaw hgen τ.1.1 τ.1.2

theorem PolygonalDomain.convex_closedTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : Convex ℝ (P.closedTrap hgen τ) :=
  P.convex_closedTrapRaw hgen τ.1.1 τ.1.2

theorem PolygonalDomain.isCompact_closedTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : IsCompact (P.closedTrap hgen τ) :=
  P.isCompact_closedTrapRaw hgen τ.1.1 τ.1.2

theorem PolygonalDomain.closure_openTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : closure (P.openTrap hgen τ) = P.closedTrap hgen τ :=
  P.closure_openTrapRaw hgen τ.1.1 τ.1.2

theorem PolygonalDomain.trapCenter_mem_openTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : P.trapCenter hgen τ ∈ P.openTrap hgen τ :=
  P.trapCenterRaw_mem hgen τ.1.1 τ.1.2

/-- Distinct active trapezoids have disjoint open trapezoids. -/
theorem PolygonalDomain.disjoint_openTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {τ₁ τ₂ : P.ActiveTrap hgen} (hne : τ₁ ≠ τ₂) :
    Disjoint (P.openTrap hgen τ₁) (P.openTrap hgen τ₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  apply Subtype.ext
  have hs : τ₁.1.1 = τ₂.1.1 := by
    by_contra hsne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsne) with hlt | hlt
    · have hle := P.slabRight_le_slabLeft_of_lt hlt
      linarith [hz₁.2.1, hz₂.1]
    · have hle := P.slabRight_le_slabLeft_of_lt hlt
      linarith [hz₂.2.1, hz₁.1]
  rcases τ₁ with ⟨⟨s₁, j₁⟩, h₁⟩
  rcases τ₂ with ⟨⟨s₂, j₂⟩, h₂⟩
  dsimp only at hs
  subst hs
  have hj : j₁ = j₂ := by
    by_contra hjne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
    · have hle := P.slabEdge_mono_Icc hgen s₁
        (show (⟨j₁.1 + 1, by omega⟩ : Fin (P.slabEdges s₁).card) ≤ ⟨j₂.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega)) hz₁.1.le hz₁.2.1.le
      linarith [hz₁.2.2.2, hz₂.2.2.1]
    · have hle := P.slabEdge_mono_Icc hgen s₁
        (show (⟨j₂.1 + 1, by omega⟩ : Fin (P.slabEdges s₁).card) ≤ ⟨j₁.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega)) hz₁.1.le hz₁.2.1.le
      linarith [hz₂.2.2.2, hz₁.2.2.1]
  subst hj
  rfl

/-- Every point `z ∈ P.interiorFreeSpace` with `z.re ∉ P.xCoords` lies in some active open
trapezoid. -/
theorem PolygonalDomain.exists_openTrap_of_mem_interiorFreeSpace (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {z : ℂ} (hz : z ∈ P.interiorFreeSpace)
    (hre : z.re ∉ P.xCoords) : ∃ τ : P.ActiveTrap hgen, z ∈ P.openTrap hgen τ := by
  classical
  have hz_out : z ∈ P.outer.interior := (P.mem_interiorFreeSpace_iff.mp hz).1
  have hcard : 3 ≤ P.xCoords.card := P.three_le_card_xCoords hgen
  have hmin : P.sortedX ⟨0, by omega⟩ < z.re := by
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
      obtain ⟨k, hk⟩ := hm
      rw [← hk]
      exact P.sortedX.monotone (Nat.zero_le k.1)
    linarith
  have hmax : z.re < P.sortedX ⟨P.xCoords.card - 1, by omega⟩ := by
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
      obtain ⟨k, hk⟩ := hm
      rw [← hk]
      exact P.sortedX.monotone (show k.1 ≤ P.xCoords.card - 1 by omega)
    linarith
  obtain ⟨s, hsL, hsR⟩ := P.exists_slab_of_notMem_xCoords hgen hre hmin hmax
  have hbelow : ∃ k : Fin (P.slabEdges s).card, P.edgeY (P.slabEdge hgen s k) z.re < z.im := by
    obtain ⟨t, ht_pos, hbd⟩ :=
      P.outer.exists_mem_boundary_of_ray hz_out (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
    have hbd' : z + (t : ℂ) * (-Complex.I) ∈ P.boundary := by
      rw [PolygonalDomain.boundary_eq_union]; exact Or.inl hbd
    rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd'
    obtain ⟨e, he⟩ := hbd'
    obtain ⟨hx_mem, hy_eq⟩ := (P.mem_edgeSet_iff_eq_edgeY hgen e _).mp he
    have hre_eq : (z + (t : ℂ) * (-Complex.I)).re = z.re := by simp
    have him_eq : (z + (t : ℂ) * (-Complex.I)).im = z.im - t := by simp; ring
    rw [hre_eq] at hx_mem hy_eq
    have he_mem : e ∈ P.slabEdges s :=
      (P.mem_slabEdges_iff s e).mpr ((P.edgeCrossesSlab_iff_mem_Icc s e hsL hsR).mpr hx_mem)
    obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen s he_mem
    exact ⟨k, by linarith⟩
  have habove : ∃ k : Fin (P.slabEdges s).card, z.im < P.edgeY (P.slabEdge hgen s k) z.re := by
    obtain ⟨t, ht_pos, hbd⟩ :=
      P.outer.exists_mem_boundary_of_ray hz_out Complex.I Complex.I_ne_zero
    have hbd' : z + (t : ℂ) * Complex.I ∈ P.boundary := by
      rw [PolygonalDomain.boundary_eq_union]; exact Or.inl hbd
    rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd'
    obtain ⟨e, he⟩ := hbd'
    obtain ⟨hx_mem, hy_eq⟩ := (P.mem_edgeSet_iff_eq_edgeY hgen e _).mp he
    have hre_eq : (z + (t : ℂ) * Complex.I).re = z.re := by simp
    have him_eq : (z + (t : ℂ) * Complex.I).im = z.im + t := by simp
    rw [hre_eq] at hx_mem hy_eq
    have he_mem : e ∈ P.slabEdges s :=
      (P.mem_slabEdges_iff s e).mpr ((P.edgeCrossesSlab_iff_mem_Icc s e hsL hsR).mpr hx_mem)
    obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen s he_mem
    exact ⟨k, by linarith⟩
  let B : Finset (Fin (P.slabEdges s).card) :=
    Finset.univ.filter fun k ↦ P.edgeY (P.slabEdge hgen s k) z.re < z.im
  obtain ⟨k₀, hk₀⟩ := hbelow
  have hB_ne : B.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
  let j₀ := B.max' hB_ne
  have hj₀_lt : P.edgeY (P.slabEdge hgen s j₀) z.re < z.im :=
    (Finset.mem_filter.mp (Finset.max'_mem B hB_ne)).2
  obtain ⟨k₁, hk₁⟩ := habove
  have hj₀_lt_k₁ : j₀ < k₁ := by
    by_contra hge
    push Not at hge
    have hle := P.slabEdge_mono_Icc hgen s hge hsL.le hsR.le
    linarith
  let j : Fin ((P.slabEdges s).card - 1) := ⟨j₀.1, by omega⟩
  have hnext_not : (⟨j.1 + 1, by omega⟩ : Fin (P.slabEdges s).card) ∉ B := fun hm ↦ by
    have hle := Finset.le_max' B ⟨j.1 + 1, by omega⟩ hm
    have : j₀.1 + 1 ≤ j₀.1 := hle
    omega
  have hz_le_top : z.im ≤ P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re := by
    by_contra hlt
    push Not at hlt
    exact hnext_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hz_ne_top : z.im ≠ P.edgeY (P.slabEdge hgen s ⟨j.1 + 1, by omega⟩) z.re := by
    intro heq
    have hz_bd : z ∈ P.boundary := by
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion]
      refine ⟨P.slabEdge hgen s ⟨j.1 + 1, by omega⟩,
        (P.mem_edgeSet_iff_eq_edgeY hgen _ z).mpr ⟨?_, heq⟩⟩
      exact (P.edgeCrossesSlab_iff_mem_Icc s _ hsL hsR).mp
        ((P.mem_slabEdges_iff s _).mp (P.slabEdge_mem hgen s _))
    exact Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hz hz_bd
  have hz_raw : z ∈ P.openTrapRaw hgen s j :=
    ⟨hsL, hsR, hj₀_lt, lt_of_le_of_ne hz_le_top hz_ne_top⟩
  have hsub : P.openTrapRaw hgen s j ⊆ P.interiorFreeSpace := by
    rcases P.openTrapRaw_subset_or_disjoint hgen s j with hin | hdisj
    · exact hin
    · exact absurd hz (Set.disjoint_left.mp hdisj hz_raw)
  exact ⟨⟨⟨s, j⟩, hsub⟩, hz_raw⟩

/-- The finite collection of closed active trapezoids covers the entire free space `P.freeSpace`. -/
theorem PolygonalDomain.freeSpace_eq_iUnion_closedTrap (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) :
    P.freeSpace = ⋃ τ : P.ActiveTrap hgen, P.closedTrap hgen τ := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun τ ↦ P.closedTrap_subset_freeSpace hgen τ)
  have hcl_union : IsClosed (⋃ τ : P.ActiveTrap hgen, P.closedTrap hgen τ) :=
    isClosed_iUnion_of_finite fun τ ↦ (P.isCompact_closedTrap hgen τ).isClosed
  rw [← P.closure_interiorFreeSpace]
  refine closure_minimal ?_ hcl_union
  intro z hz
  rw [← hcl_union.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace z hz
  let d : ℝ := min ε r
  have hd_pos : 0 < d := lt_min hε hr_pos
  have hinf : (Set.Ioo (z.re - d) (z.re + d)).Infinite :=
    Set.Ioo_infinite (by linarith)
  obtain ⟨x', hx'_Ioo, hx'_not⟩ := (hinf.sdiff P.xCoords.finite_toSet).nonempty
  let w : ℂ := ⟨x', z.im⟩
  have hdist_wz : dist w z < d := by
    rw [Complex.dist_eq, Complex.norm_def]
    have hsq : Complex.normSq (w - z) = (x' - z.re) ^ 2 := by
      simp [Complex.normSq_apply, w]; ring
    rw [hsq, Real.sqrt_sq_eq_abs, abs_lt]
    constructor <;> linarith [hx'_Ioo.1, hx'_Ioo.2]
  have hw_int : w ∈ P.interiorFreeSpace := hr_sub (hdist_wz.trans_le (min_le_right _ _))
  obtain ⟨τ, hτ⟩ := P.exists_openTrap_of_mem_interiorFreeSpace hgen hw_int hx'_not
  refine ⟨w, Set.mem_iUnion.mpr ⟨τ, ?_⟩, ?_⟩
  · rw [← P.closure_openTrap hgen τ]
    exact subset_closure hτ
  · rw [dist_comm]
    exact hdist_wz.trans_le (min_le_left _ _)

/-- Every generic polygonal domain has at least one active trapezoid. -/
theorem PolygonalDomain.nonempty_activeTrap (P : PolygonalDomain) (hgen : P.HasGenericVertices) :
    Nonempty (P.ActiveTrap hgen) := by
  obtain ⟨z, hz⟩ := P.nonempty_interiorFreeSpace
  have hz_free : z ∈ P.freeSpace := P.interiorFreeSpace_subset_freeSpace hz
  rw [P.freeSpace_eq_iUnion_closedTrap hgen, Set.mem_iUnion] at hz_free
  exact ⟨hz_free.choose⟩

end SlabsAndTrapezoids

end Papers.arxiv_2103_05931
