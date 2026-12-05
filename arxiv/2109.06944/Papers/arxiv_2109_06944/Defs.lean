module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler King, Michael Soltys, "Minimum Path
   Star Topology Algorithms for Weighted Regions and Obstacles", arXiv:2109.06944,
   https://arxiv.org/abs/2109.06944. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Path
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Geometric and Path Definitions for Star Topology Shortest Paths

This module defines the Euclidean plane carrier, separating lines and half-planes, convex hulls,
continuous rectifiable path lengths, obstacle-avoiding shortest path distances, piecewise-linear
weighted-region paths, polygonal obstacle interiors via `TauCeti.SimplePolygon` and
`TauCeti.filledHull`, and axis-aligned grid squares used throughout our formalization of
Tyler King and Michael Soltys, *Minimum Path Star Topology Algorithms for Weighted Regions and
Obstacles* (`arXiv:2109.06944`).

## Main definitions

* `Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `PlaneLine`: a line `o = {x | ⟪v, x⟫ = c}` in `Plane` with nonzero normal `v`, together with
  its affine subspace `toAffineSubspace`, closed half-plane `closedHalfPlane`, open complement
  `oppOpenHalfPlane`, orthogonal projection `project`, and reflection `reflect`.
* `convexHullOfPoints`: the convex-combination hull of `N` points (Definition 4.4), proved equal
  to Mathlib's `convexHull ℝ (Set.range p)`.
* `pathLength`: rectifiable length of a `Path x y` via `eVariationOn` (Definitions 4.1–4.3),
  proved to have infimum `edist x y` over all paths.
* `obstacleDist` and `obstacleDistThrough`: obstacle-avoiding infimal path distance and
  constrained distance `d(x, y, z)` through an intermediate point `y` (Definition 4.9).
* `polygonInterior`: the open interior of a `TauCeti.SimplePolygon ℝ Plane` via
  `TauCeti.filledHull`.
* `WeightedPolygonalPath` and `weightedDist`: piecewise-linear paths traversing one region per
  segment and their infimal weighted distance `w(x, y)` (Definition 4.12).
* `AxisSquare` and `squareBoundaryNodes`: axis-aligned squares and their 8 perimeter grid nodes.
-/

public section

namespace Papers.arxiv_2109_06944

open scoped RealInnerProductSpace NNReal ENNReal
open Set

/-- The Euclidean plane `ℝ²`, modeled canonically as `EuclideanSpace ℝ (Fin 2)`. -/
public abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from Cartesian coordinates `(x, y)`. -/
public noncomputable def planePt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
public theorem planePt_zero (x y : ℝ) : planePt x y 0 = x := by
  simp [planePt]

@[simp]
public theorem planePt_one (x y : ℝ) : planePt x y 1 = y := by
  simp [planePt]

/-- Coordinate extensionality for `Plane`. -/
public theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Inner product formula on `Plane` in Cartesian coordinates. -/
public theorem plane_inner_eq (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Squared Euclidean norm formula on `Plane` in Cartesian coordinates. -/
public theorem plane_norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner_eq]
  ring

/-! ### Separating Lines, Half-Planes, Projection, and Reflection -/

/-- A line `o = {x ∈ ℝ² | ⟪normal, x⟫ = offset}` in `Plane`, oriented by a nonzero normal
vector `normal`. -/
@[ext]
public structure PlaneLine where
  /-- Normal vector orthogonal to the line. -/
  normal : Plane
  /-- Offset `c` in the defining equation `⟪normal, x⟫ = c`. -/
  offset : ℝ
  /-- Nondegeneracy: the normal vector is nonzero. -/
  normal_ne_zero : normal ≠ 0

namespace PlaneLine

/-- The point set of the line `{x | ⟪o.normal, x⟫ = o.offset}`. -/
public def carrier (o : PlaneLine) : Set Plane :=
  {x | ⟪o.normal, x⟫ = o.offset}

/-- The closed positive half-plane `{x | o.offset ≤ ⟪o.normal, x⟫}` on the normal side of `o`. -/
public def closedHalfPlane (o : PlaneLine) : Set Plane :=
  {x | o.offset ≤ ⟪o.normal, x⟫}

/-- The open positive half-plane `{x | o.offset < ⟪o.normal, x⟫}` strictly on the normal side. -/
public def openHalfPlane (o : PlaneLine) : Set Plane :=
  {x | o.offset < ⟪o.normal, x⟫}

/-- The open opposite half-plane `{x | ⟪o.normal, x⟫ < o.offset}` strictly opposite the normal. -/
public def oppOpenHalfPlane (o : PlaneLine) : Set Plane :=
  {x | ⟪o.normal, x⟫ < o.offset}

public theorem mem_carrier_iff (o : PlaneLine) (x : Plane) :
    x ∈ o.carrier ↔ ⟪o.normal, x⟫ = o.offset := by rfl

public theorem mem_closedHalfPlane_iff (o : PlaneLine) (x : Plane) :
    x ∈ o.closedHalfPlane ↔ o.offset ≤ ⟪o.normal, x⟫ := by rfl

public theorem mem_openHalfPlane_iff (o : PlaneLine) (x : Plane) :
    x ∈ o.openHalfPlane ↔ o.offset < ⟪o.normal, x⟫ := by rfl

public theorem mem_oppOpenHalfPlane_iff (o : PlaneLine) (x : Plane) :
    x ∈ o.oppOpenHalfPlane ↔ ⟪o.normal, x⟫ < o.offset := by rfl

public theorem not_mem_closedHalfPlane_iff (o : PlaneLine) (x : Plane) :
    x ∉ o.closedHalfPlane ↔ x ∈ o.oppOpenHalfPlane := by
  rw [mem_closedHalfPlane_iff, mem_oppOpenHalfPlane_iff, not_le]

public theorem not_mem_carrier_of_mem_oppOpenHalfPlane (o : PlaneLine) {x : Plane}
    (hx : x ∈ o.oppOpenHalfPlane) : x ∉ o.carrier :=
  fun h ↦ ne_of_lt hx h

/-- A base point on the line `o`. -/
public noncomputable def basePoint (o : PlaneLine) : Plane :=
  (o.offset / ‖o.normal‖ ^ 2) • o.normal

public theorem norm_sq_pos (o : PlaneLine) : 0 < ‖o.normal‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr o.normal_ne_zero)

public theorem basePoint_mem (o : PlaneLine) : o.basePoint ∈ o.carrier := by
  change ⟪o.normal, (o.offset / ‖o.normal‖ ^ 2) • o.normal⟫ = o.offset
  rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (ne_of_gt o.norm_sq_pos)]

/-- The line `o` viewed as a canonical `AffineSubspace ℝ Plane`. -/
public noncomputable def toAffineSubspace (o : PlaneLine) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' o.basePoint (Submodule.span ℝ {o.normal})ᗮ

public theorem mem_toAffineSubspace_iff (o : PlaneLine) (x : Plane) :
    x ∈ o.toAffineSubspace ↔ x ∈ o.carrier := by
  rw [toAffineSubspace, AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [vsub_eq_sub, inner_sub_right, o.basePoint_mem, sub_eq_zero]
  rfl

public instance instNonemptyToAffineSubspace (o : PlaneLine) : Nonempty o.toAffineSubspace :=
  ⟨⟨o.basePoint, (o.mem_toAffineSubspace_iff o.basePoint).mpr o.basePoint_mem⟩⟩

/-- Orthogonal projection of `q : Plane` onto the line `o`. -/
public noncomputable def project (o : PlaneLine) (q : Plane) : Plane :=
  q - ((⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal

/-- Reflection of `q : Plane` across the line `o`. -/
public noncomputable def reflect (o : PlaneLine) (q : Plane) : Plane :=
  q - (2 * (⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal

public theorem project_eq (o : PlaneLine) (q : Plane) :
    o.project q = q - ((⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal := by rfl

public theorem sub_project_eq (o : PlaneLine) (q : Plane) :
    q - o.project q = ((⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal := by
  simp [project]

public theorem reflect_sub_project (o : PlaneLine) (q : Plane) :
    o.reflect q - o.project q = -(q - o.project q) := by
  simp only [reflect, project]
  module

public theorem project_mem (o : PlaneLine) (q : Plane) : o.project q ∈ o.carrier := by
  change ⟪o.normal, q - ((⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal⟫ = o.offset
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (ne_of_gt o.norm_sq_pos)]
  ring

public theorem project_mem_closedHalfPlane (o : PlaneLine) (q : Plane) :
    o.project q ∈ o.closedHalfPlane :=
  le_of_eq (o.project_mem q).symm

public theorem inner_sub_project_eq_zero (o : PlaneLine) {x : Plane} (hx : x ∈ o.carrier)
    (q : Plane) : ⟪q - o.project q, x - o.project q⟫ = 0 := by
  have hsub : q - o.project q = ((⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal := by
    simp [project]
  rw [hsub, inner_smul_left]
  have h0 : ⟪o.normal, x - o.project q⟫ = 0 := by
    rw [inner_sub_right, hx, o.project_mem q, sub_self]
  simp [h0]

/-- `PlaneLine.project` shifted by `o.basePoint` agrees with Mathlib's `Submodule.starProjection`
onto the direction submodule of `o.toAffineSubspace`. -/
public theorem project_sub_basePoint_eq_starProjection (o : PlaneLine) (q : Plane) :
    o.project q - o.basePoint =
      o.toAffineSubspace.direction.starProjection (q - o.basePoint) := by
  have hdir : o.toAffineSubspace.direction = (ℝ ∙ o.normal)ᗮ := by
    rw [toAffineSubspace, AffineSubspace.direction_mk']
  rw [hdir, Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, Submodule.starProjection_singleton]
  have hbase : ⟪o.normal, o.basePoint⟫ = o.offset := o.basePoint_mem
  have hsub : ⟪o.normal, q - o.basePoint⟫ = ⟪o.normal, q⟫ - o.offset := by
    rw [inner_sub_right, hbase]
  rw [hsub]
  simp only [project, RCLike.ofReal_real_eq_id, id_eq]
  abel

/-- `PlaneLine.reflect` agrees with Mathlib's `EuclideanGeometry.reflection`. -/
public theorem reflect_eq_euclideanReflection (o : PlaneLine) (q : Plane) :
    o.reflect q = EuclideanGeometry.reflection o.toAffineSubspace q := by
  have hmem : o.project q ∈ o.toAffineSubspace :=
    (o.mem_toAffineSubspace_iff _).mpr (o.project_mem q)
  have horth : q - o.project q ∈ o.toAffineSubspace.directionᗮ := by
    rw [toAffineSubspace, AffineSubspace.direction_mk']
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
    have hsub : q - o.project q =
        ((⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal := by
      simp [project]
    rw [hsub, inner_smul_right, real_inner_comm o.normal v, hv, mul_zero]
  have hq : q = (q - o.project q) +ᵥ o.project q := by
    simp [vadd_eq_add]
  conv_rhs => rw [hq]
  rw [EuclideanGeometry.reflection_orthogonal_vadd hmem horth]
  simp only [vadd_eq_add, reflect, project]
  module

/-- Pythagorean identity for projection onto `o`: for any `x ∈ o`,
`‖q - x‖² = ‖q - o.project q‖² + ‖o.project q - x‖²`. -/
public theorem norm_sq_eq_add_project (o : PlaneLine) {x : Plane} (hx : x ∈ o.carrier)
    (q : Plane) :
    ‖q - x‖ ^ 2 = ‖q - o.project q‖ ^ 2 + ‖o.project q - x‖ ^ 2 := by
  have hsplit : q - x = (q - o.project q) + (o.project q - x) := by abel
  rw [hsplit, norm_add_sq_real]
  have horth : ⟪q - o.project q, o.project q - x⟫ = 0 := by
    have h := o.inner_sub_project_eq_zero hx q
    have : o.project q - x = -(x - o.project q) := by abel
    rw [this, inner_neg_right, h, neg_zero]
  rw [horth]
  ring

public theorem dist_project_lt_of_not_mem (o : PlaneLine) {x : Plane} (hx : x ∈ o.carrier)
    {q : Plane} (hq : q ∉ o.carrier) :
    dist (o.project q) x < dist q x := by
  have hpos : 0 < ‖q - o.project q‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    intro heq
    have hqeq : q = o.project q := sub_eq_zero.mp heq
    exact hq (hqeq ▸ o.project_mem q)
  have hsq : ‖o.project q - x‖ ^ 2 < ‖q - x‖ ^ 2 := by
    rw [o.norm_sq_eq_add_project hx q]
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (o.project q - x), norm_nonneg (q - x)]

/-- Explicit distance-gap lower bound between `dist q x` and `dist (o.project q) x`. -/
public theorem dist_sub_dist_project_ge (o : PlaneLine) {x : Plane} (hx : x ∈ o.carrier)
    {q : Plane} {M : ℝ} (hM : 0 < M) (hqM : dist q x ≤ M) :
    dist q (o.project q) ^ 2 / (2 * M) ≤ dist q x - dist (o.project q) x := by
  have hsq : dist q x ^ 2 - dist (o.project q) x ^ 2 = dist q (o.project q) ^ 2 := by
    simp only [dist_eq_norm]
    linarith [o.norm_sq_eq_add_project hx q]
  have hle : dist (o.project q) x ≤ dist q x := by
    simp only [dist_eq_norm]
    have h0 : 0 ≤ ‖q - o.project q‖ ^ 2 := sq_nonneg _
    have h1 : ‖o.project q - x‖ ^ 2 ≤ ‖q - x‖ ^ 2 := by
      linarith [o.norm_sq_eq_add_project hx q]
    nlinarith [norm_nonneg (o.project q - x), norm_nonneg (q - x)]
  have hsum_le : dist q x + dist (o.project q) x ≤ 2 * M := by linarith
  have hdiff_nonneg : 0 ≤ dist q x - dist (o.project q) x := sub_nonneg.mpr hle
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
  calc
    dist q (o.project q) ^ 2
        = (dist q x - dist (o.project q) x) * (dist q x + dist (o.project q) x) := by
          linarith
    _ ≤ (dist q x - dist (o.project q) x) * (2 * M) :=
          mul_le_mul_of_nonneg_left hsum_le hdiff_nonneg

/-- Any open set contained in the closed positive half-plane is disjoint from the boundary line. -/
public theorem disjoint_carrier_of_isOpen_subset_closedHalfPlane (o : PlaneLine) {U : Set Plane}
    (hU : IsOpen U) (hsub : U ⊆ o.closedHalfPlane) : Disjoint U o.carrier := by
  rw [Set.disjoint_left]
  intro x hxU hxo
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU x hxU
  let y : Plane := x - (ε / (2 * ‖o.normal‖)) • o.normal
  have hyn : 0 < ‖o.normal‖ := norm_pos_iff.mpr o.normal_ne_zero
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsuby : y - x = -(ε / (2 * ‖o.normal‖)) • o.normal := by simp [y]
    rw [hsuby, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hne : ‖o.normal‖ ≠ 0 := ne_of_gt hyn
    calc
      ε / (2 * ‖o.normal‖) * ‖o.normal‖ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  have hyH : o.offset ≤ ⟪o.normal, y⟫ := hsub (hball hy_ball)
  have hy_val : ⟪o.normal, y⟫ = o.offset - (ε / 2) * ‖o.normal‖ := by
    have hxo' : ⟪o.normal, x⟫ = o.offset := hxo
    simp only [y, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hxo']
    have hne : ‖o.normal‖ ≠ 0 := ne_of_gt hyn
    field_simp [hne]
  have hpos : 0 < (ε / 2) * ‖o.normal‖ := by positivity
  linarith

end PlaneLine

/-! ### Definition 4.4: Convex Hull of `N` Points -/

/-- The explicit convex-combination hull of `N` points `p : Fin N → Plane` (Definition 4.4 of
`arXiv:2109.06944`). -/
public def convexHullOfPoints {N : ℕ} (p : Fin N → Plane) : Set Plane :=
  {x | ∃ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ ∑ i, lam i • p i = x}

public theorem mem_convexHullOfPoints_iff {N : ℕ} (p : Fin N → Plane) (x : Plane) :
    x ∈ convexHullOfPoints p ↔
      ∃ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ ∑ i, lam i • p i = x := by
  rfl

/-- Definition 4.4 (`convexHullOfPoints`) agrees identically with Mathlib's
`convexHull ℝ (Set.range p)`. -/
public theorem convexHullOfPoints_eq_convexHull {N : ℕ} (p : Fin N → Plane) :
    convexHullOfPoints p = convexHull ℝ (Set.range p) := by
  ext x
  constructor
  · rintro ⟨lam, hnonneg, hsum, rfl⟩
    exact Finset.centerMass_mem_convexHull Finset.univ
      (fun i _ ↦ hnonneg i) (by linarith) (fun i _ ↦ Set.mem_range_self i)
      |> fun h ↦ by
        simpa [Finset.centerMass, hsum] using h
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw_nonneg, hw_sum, hcomb⟩ := hx
    classical
    refine ⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hw_nonneg i hi
      · exact le_rfl
    · simpa [Finset.sum_ite_mem] using hw_sum
    · rw [Finset.affineCombination_eq_linear_combination s p w hw_sum] at hcomb
      simpa [Finset.sum_ite_mem, ite_smul, zero_smul] using hcomb

/-! ### Definitions 4.1–4.3: Rectifiable Path Length and Euclidean Distance -/

/-- Arc length of a continuous path `γ : Path x y` in `Plane`, defined canonically via Mathlib's
`eVariationOn` on `[0, 1]`. -/
public noncomputable def pathLength {x y : Plane} (γ : Path x y) : ℝ≥0∞ :=
  eVariationOn γ.extend (Icc 0 1)

public theorem pathLength_cast {x y x' y' : Plane} (γ : Path x y) (hx : x' = x) (hy : y' = y) :
    pathLength (γ.cast hx hy) = pathLength γ := by
  subst hx; subst hy; rfl

public theorem edist_le_pathLength {x y : Plane} (γ : Path x y) :
    edist x y ≤ pathLength γ := by
  have h := eVariationOn.edist_le γ.extend (s := Icc (0 : ℝ) 1) (x := (0 : ℝ)) (y := (1 : ℝ))
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [pathLength, Path.extend_zero, Path.extend_one] using h

public theorem pathLength_segment (x y : Plane) :
    pathLength (Path.segment x y) = edist x y := by
  apply le_antisymm _ (edist_le_pathLength (Path.segment x y))
  have hlip : LipschitzOnWith (nndist x y) (Path.segment x y).extend (Icc 0 1) := by
    intro s hs t ht
    rw [Path.extend_apply _ hs, Path.extend_apply _ ht]
    simp only [Path.segment, Path.coe_mk_mk, AffineMap.lineMap_apply_module]
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    have hdiff : ((1 - s) • x + s • y) - ((1 - t) • x + t • y) = (s - t) • (y - x) := by
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    rw [← ENNReal.ofReal_coe_nnreal, coe_nndist, ← ENNReal.ofReal_mul dist_nonneg]
    rw [dist_eq_norm, mul_comm]
  have hvar := hlip.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_id _)
  rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one, ← edist_nndist] at hvar
  exact hvar

/-- Definition 4.2: the infimal path length over all continuous paths from `x` to `y` in `Plane`
equals the Euclidean distance `edist x y`. -/
public theorem iInf_pathLength_eq_edist (x y : Plane) :
    (⨅ γ : Path x y, pathLength γ) = edist x y := by
  apply le_antisymm
  · exact (iInf_le (fun γ : Path x y ↦ pathLength γ) (Path.segment x y)).trans_eq
      (pathLength_segment x y)
  · exact le_iInf fun γ ↦ edist_le_pathLength γ

/-- Length of a concatenated path `γ₁.trans γ₂` is the sum of the two lengths. -/
public theorem pathLength_trans {x y z : Plane} (γ₁ : Path x y) (γ₂ : Path y z) :
    pathLength (γ₁.trans γ₂) = pathLength γ₁ + pathLength γ₂ := by
  have hsplit : eVariationOn (γ₁.trans γ₂).extend (Icc 0 1) =
      eVariationOn (γ₁.trans γ₂).extend (Icc 0 (1 / 2)) +
      eVariationOn (γ₁.trans γ₂).extend (Icc (1 / 2) 1) := by
    have h := eVariationOn.Icc_add_Icc (γ₁.trans γ₂).extend (s := univ)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 : ℝ)) (by norm_num) (by norm_num) trivial
    simpa using h.symm
  rw [pathLength, hsplit]
  congr 1
  · have heq : EqOn (γ₁.trans γ₂).extend (γ₁.extend ∘ fun t : ℝ ↦ 2 * t) (Icc 0 (1 / 2)) := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      have h2tI : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Function.comp_apply, Path.extend_apply _ htI, Path.trans_apply,
        Path.extend_apply _ h2tI]
      split_ifs with h
      · rfl
      · exact absurd ht.2 h
    rw [eVariationOn.congr heq, eVariationOn.comp_eq_of_monotoneOn _ _
      (fun a _ b _ hab ↦ by linarith)]
    have himg : (fun t : ℝ ↦ 2 * t) '' Icc 0 (1 / 2) = Icc 0 1 := by
      ext s
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩; exact ⟨s / 2, ⟨by linarith, by linarith⟩, by ring⟩
    rw [himg, pathLength]
  · have heq : EqOn (γ₁.trans γ₂).extend (γ₂.extend ∘ fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2) 1) := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) ht.1, ht.2⟩
      have h2tI : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Function.comp_apply, Path.extend_apply _ htI, Path.trans_apply,
        Path.extend_apply _ h2tI]
      split_ifs with hle
      · have hteq : t = 1 / 2 := le_antisymm hle ht.1
        subst hteq
        have h1 : ∀ hp, (⟨2 * (1 / 2), hp⟩ : unitInterval) = 1 := fun _ ↦ by ext; norm_num
        have h0 : (⟨2 * (1 / 2) - 1, h2tI⟩ : unitInterval) = 0 := by ext; norm_num
        rw [h1, h0, Path.target, Path.source]
      · rfl
    rw [eVariationOn.congr heq, eVariationOn.comp_eq_of_monotoneOn _ _
      (fun a _ b _ hab ↦ by linarith)]
    have himg : (fun t : ℝ ↦ 2 * t - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
      ext s
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩; exact ⟨(s + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
    rw [himg, pathLength]

/-- Prefix subpath of `γ : Path x y` up to parameter `t₀ ∈ [0, 1]`. -/
public noncomputable def prefixPath {x y : Plane} (γ : Path x y) (t₀ : unitInterval) :
    Path x (γ t₀) where
  toFun s := γ.extend ((s : ℝ) * (t₀ : ℝ))
  continuous_toFun := γ.continuous_extend.comp (continuous_subtype_val.mul continuous_const)
  source' := by simp
  target' := by simp

/-- Suffix subpath of `γ : Path x y` starting at parameter `t₀ ∈ [0, 1]`. -/
public noncomputable def suffixPath {x y : Plane} (γ : Path x y) (t₀ : unitInterval) :
    Path (γ t₀) y where
  toFun s := γ.extend ((t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)))
  continuous_toFun := γ.continuous_extend.comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const))
  source' := by simp
  target' := by simp

public theorem range_prefixPath_subset {x y : Plane} (γ : Path x y) (t₀ : unitInterval) :
    Set.range (prefixPath γ t₀) ⊆ Set.range γ := by
  rintro _ ⟨s, rfl⟩
  have hmem : (s : ℝ) * (t₀ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg s.2.1 t₀.2.1, (mul_le_of_le_one_left t₀.2.1 s.2.2).trans t₀.2.2⟩
  refine ⟨⟨(s : ℝ) * (t₀ : ℝ), hmem⟩, ?_⟩
  exact (Path.extend_apply γ hmem).symm

public theorem range_suffixPath_subset {x y : Plane} (γ : Path x y) (t₀ : unitInterval) :
    Set.range (suffixPath γ t₀) ⊆ Set.range γ := by
  rintro _ ⟨s, rfl⟩
  have hmem : (t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)) ∈ Icc (0 : ℝ) 1 := by
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t₀.2.1; have ht1 := t₀.2.2
    constructor <;> nlinarith
  refine ⟨⟨(t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)), hmem⟩, ?_⟩
  exact (Path.extend_apply γ hmem).symm

public theorem pathLength_prefixPath {x y : Plane} (γ : Path x y) (t₀ : unitInterval) :
    pathLength (prefixPath γ t₀) = eVariationOn γ.extend (Icc 0 (t₀ : ℝ)) := by
  have heq : EqOn (prefixPath γ t₀).extend (γ.extend ∘ fun s : ℝ ↦ s * (t₀ : ℝ)) (Icc 0 1) := by
    intro s hs
    rw [Function.comp_apply, Path.extend_apply _ hs]
    rfl
  rw [pathLength, eVariationOn.congr heq, eVariationOn.comp_eq_of_monotoneOn _ _
    (fun a _ b _ hab ↦ mul_le_mul_of_nonneg_right hab t₀.2.1)]
  by_cases h0 : (t₀ : ℝ) = 0
  · have himg : (fun s : ℝ ↦ s * (0 : ℝ)) '' Icc 0 1 = {0} := by
      ext r; simp only [mul_zero, mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
    rw [h0, himg, Icc_self]
  · have hpos : 0 < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (Ne.symm h0)
    have himg : (fun s : ℝ ↦ s * (t₀ : ℝ)) '' Icc 0 1 = Icc 0 (t₀ : ℝ) := by
      ext r
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        exact ⟨mul_nonneg hs0 hpos.le, by nlinarith⟩
      · rintro ⟨hr0, hr1⟩
        refine ⟨r / (t₀ : ℝ), ⟨div_nonneg hr0 hpos.le, (div_le_one hpos).mpr hr1⟩, ?_⟩
        field_simp [h0]
    rw [himg]

public theorem pathLength_suffixPath {x y : Plane} (γ : Path x y) (t₀ : unitInterval) :
    pathLength (suffixPath γ t₀) = eVariationOn γ.extend (Icc (t₀ : ℝ) 1) := by
  have heq : EqOn (suffixPath γ t₀).extend
      (γ.extend ∘ fun s : ℝ ↦ (t₀ : ℝ) + s * (1 - (t₀ : ℝ))) (Icc 0 1) := by
    intro s hs
    rw [Function.comp_apply, Path.extend_apply _ hs]
    rfl
  rw [pathLength, eVariationOn.congr heq, eVariationOn.comp_eq_of_monotoneOn _ _
    (fun a _ b _ hab ↦ add_le_add_right (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr t₀.2.2)) _)]
  by_cases h1 : (t₀ : ℝ) = 1
  · have himg : (fun s : ℝ ↦ (1 : ℝ) + s * (1 - 1)) '' Icc 0 1 = {1} := by
      ext r; simp only [sub_self, mul_zero, add_zero, mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
    rw [h1, himg, Icc_self]
  · have hpos : 0 < 1 - (t₀ : ℝ) := sub_pos.mpr (lt_of_le_of_ne t₀.2.2 h1)
    have himg : (fun s : ℝ ↦ (t₀ : ℝ) + s * (1 - (t₀ : ℝ))) '' Icc 0 1 = Icc (t₀ : ℝ) 1 := by
      ext r
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨hr0, hr1⟩
        refine ⟨(r - (t₀ : ℝ)) / (1 - (t₀ : ℝ)),
          ⟨div_nonneg (sub_nonneg.mpr hr0) hpos.le,
           (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        have hne : 1 - (t₀ : ℝ) ≠ 0 := ne_of_gt hpos
        field_simp [hne]
        ring
    rw [himg]

public theorem pathLength_eq_prefix_add_suffix {x y : Plane} (γ : Path x y) (t₀ : unitInterval) :
    pathLength γ = pathLength (prefixPath γ t₀) + pathLength (suffixPath γ t₀) := by
  rw [pathLength_prefixPath, pathLength_suffixPath, pathLength]
  have h := eVariationOn.Icc_add_Icc γ.extend (s := univ)
    (a := (0 : ℝ)) (b := (t₀ : ℝ)) (c := (1 : ℝ)) t₀.2.1 t₀.2.2 trivial
  simpa using h.symm

/-! ### Obstacles, Polygonal Interiors, and Definition 4.9 -/

/-- The open interior of a simple polygon `P : TauCeti.SimplePolygon ℝ Plane`, defined canonically
as `TauCeti.filledHull (boundary P) \ boundary P`. -/
public noncomputable def polygonInterior (P : TauCeti.SimplePolygon ℝ Plane) : Set Plane :=
  TauCeti.filledHull (P.toPolygon.boundary ℝ) \ P.toPolygon.boundary ℝ

public theorem isClosed_polygonBoundary (P : TauCeti.SimplePolygon ℝ Plane) :
    IsClosed (P.toPolygon.boundary ℝ) := by
  rw [← P.range_realize]
  exact P.isClosedEmbedding_realize.isClosed_range

public theorem isOpen_polygonInterior (P : TauCeti.SimplePolygon ℝ Plane) :
    IsOpen (polygonInterior P) :=
  (isClosed_polygonBoundary P).isOpen_filledHull_sdiff

/-- Any bounded set disjoint from the boundary of `P` whose frontier lies on the boundary of `P`
is contained in `polygonInterior P`. -/
public theorem subset_polygonInterior_of_frontier_subset (P : TauCeti.SimplePolygon ℝ Plane)
    {S : Set Plane} (hSb : Bornology.IsBounded S) (hfr : frontier S ⊆ P.toPolygon.boundary ℝ)
    (hdisj : Disjoint S (P.toPolygon.boundary ℝ)) :
    S ⊆ polygonInterior P := fun _ hx ↦
  ⟨TauCeti.subset_filledHull_of_frontier_subset hSb hfr hx,
    Set.disjoint_left.mp hdisj hx⟩

public theorem polygonBoundary_subset_convexHull_vertices (P : TauCeti.SimplePolygon ℝ Plane) :
    P.toPolygon.boundary ℝ ⊆ convexHull ℝ (Set.range P.toPolygon.vertices) := by
  intro x hx
  simp only [Polygon.boundary, Set.mem_iUnion] at hx
  obtain ⟨i, hxi⟩ := hx
  rw [Polygon.edgeSet_eq_image_edgePath] at hxi
  obtain ⟨t, ht, rfl⟩ := hxi
  have h0 : P.toPolygon.vertices i ∈ convexHull ℝ (Set.range P.toPolygon.vertices) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have h1 : P.toPolygon.vertices (finRotate P.numVertices i) ∈
      convexHull ℝ (Set.range P.toPolygon.vertices) :=
    subset_convexHull ℝ _ (Set.mem_range_self _)
  have hconv := convex_convexHull ℝ (Set.range P.toPolygon.vertices)
  have hseg : AffineMap.lineMap (P.toPolygon.vertices i)
      (P.toPolygon.vertices (finRotate P.numVertices i)) t ∈
      convexHull ℝ (Set.range P.toPolygon.vertices) := by
    rw [AffineMap.lineMap_apply_module]
    exact hconv h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa [Polygon.edgePath] using hseg

/-- Every point of `TauCeti.filledHull K` lies in every closed half-plane containing `K`. -/
public theorem filledHull_subset_closedHalfPlane {K : Set Plane} {o : PlaneLine}
    (hK : K ⊆ o.closedHalfPlane) : TauCeti.filledHull K ⊆ o.closedHalfPlane := by
  intro x hx
  by_contra hnot
  have hxopp : x ∈ o.oppOpenHalfPlane := by
    change ⟪o.normal, x⟫ < o.offset
    exact lt_of_not_ge hnot
  have hsub_compl : o.oppOpenHalfPlane ⊆ Kᶜ := fun y hy hyK ↦ by
    have h1 : o.offset ≤ ⟪o.normal, y⟫ := hK hyK
    have h2 : ⟪o.normal, y⟫ < o.offset := hy
    exact not_lt_of_ge h1 h2
  have hconv_opp : Convex ℝ o.oppOpenHalfPlane := by
    intro a ha b hb u v hu hv huv
    change ⟪o.normal, u • a + v • b⟫ < o.offset
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    change ⟪o.normal, a⟫ < o.offset at ha
    change ⟪o.normal, b⟫ < o.offset at hb
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      rw [hv1, zero_mul, one_mul, zero_add]
      exact hb
    · have h1 : u * ⟪o.normal, a⟫ < u * o.offset := mul_lt_mul_of_pos_left ha hu'
      have h2 : v * ⟪o.normal, b⟫ ≤ v * o.offset := mul_le_mul_of_nonneg_left hb.le hv
      calc
        u * ⟪o.normal, a⟫ + v * ⟪o.normal, b⟫ < u * o.offset + v * o.offset :=
          add_lt_add_of_lt_of_le h1 h2
        _ = (u + v) * o.offset := by ring
        _ = o.offset := by rw [huv, one_mul]
  have hsub_cc : o.oppOpenHalfPlane ⊆ connectedComponentIn Kᶜ x :=
    hconv_opp.isPreconnected.subset_connectedComponentIn hxopp hsub_compl
  have hbdd_cc : Bornology.IsBounded (connectedComponentIn Kᶜ x) :=
    TauCeti.mem_filledHull_iff.mp hx
  have hbdd_opp : Bornology.IsBounded o.oppOpenHalfPlane := hbdd_cc.subset hsub_cc
  rw [Metric.isBounded_iff] at hbdd_opp
  obtain ⟨C, hC⟩ := hbdd_opp
  have hpos : 0 < ‖o.normal‖ := norm_pos_iff.mpr o.normal_ne_zero
  let R : ℝ := (|C| + 1) / ‖o.normal‖
  let y : Plane := x - R • o.normal
  have hy_opp : y ∈ o.oppOpenHalfPlane := by
    change ⟪o.normal, x - R • o.normal⟫ < o.offset
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hR : 0 < R * ‖o.normal‖ ^ 2 := by positivity
    change ⟪o.normal, x⟫ < o.offset at hxopp
    linarith
  have hdist : dist x y ≤ C := hC hxopp hy_opp
  have hdist_eq : dist x y = |C| + 1 := by
    rw [dist_eq_norm]
    have : x - y = R • o.normal := by simp [y]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hne : ‖o.normal‖ ≠ 0 := ne_of_gt hpos
    dsimp only [R]
    field_simp [hne]
  linarith [le_abs_self C]

/-- The interior of a simple polygon lies inside the convex hull of its vertices. -/
public theorem polygonInterior_subset_convexHull_vertices (P : TauCeti.SimplePolygon ℝ Plane) :
    polygonInterior P ⊆ convexHull ℝ (Set.range P.toPolygon.vertices) := by
  intro x hx
  have hK : P.toPolygon.boundary ℝ ⊆ convexHull ℝ (Set.range P.toPolygon.vertices) :=
    polygonBoundary_subset_convexHull_vertices P
  have hcomp : IsCompact (convexHull ℝ (Set.range P.toPolygon.vertices)) :=
    (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hclosed : IsClosed (convexHull ℝ (Set.range P.toPolygon.vertices)) := hcomp.isClosed
  have hconv : Convex ℝ (convexHull ℝ (Set.range P.toPolygon.vertices)) := convex_convexHull ℝ _
  by_contra hxnot
  have hne : (convexHull ℝ (Set.range P.toPolygon.vertices)).Nonempty := by
    have hne_n : 0 < P.numVertices := by
      by_contra h0
      have hz : P.numVertices = 0 := by omega
      have hbd : P.toPolygon.boundary ℝ = ∅ := by
        ext z; simp [Polygon.boundary, hz]
      have hfill : TauCeti.filledHull (∅ : Set Plane) = ∅ := by
        rw [TauCeti.filledHull_eq_self]
        · simp [isPreconnected_univ]
        · intro hb
          rw [Metric.isBounded_iff] at hb
          obtain ⟨C, hC⟩ := hb
          have h := hC (by simp : (0 : Plane) ∈ (∅ : Set Plane)ᶜ)
            (by simp : planePt (|C| + 1) 0 ∈ (∅ : Set Plane)ᶜ)
          rw [dist_eq_norm, zero_sub, norm_neg] at h
          have hsq : ‖planePt (|C| + 1) 0‖ ^ 2 = (|C| + 1) ^ 2 := by
            rw [plane_norm_sq_eq]; simp
          have hge : |C| + 1 ≤ ‖planePt (|C| + 1) 0‖ := by
            nlinarith [norm_nonneg (planePt (|C| + 1) 0), abs_nonneg C]
          linarith [le_abs_self C]
      simp [polygonInterior, hbd, hfill] at hx
    exact ⟨P.toPolygon.vertices ⟨0, hne_n⟩, subset_convexHull ℝ _ (Set.mem_range_self _)⟩
  obtain ⟨v, hvK, hv_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv x
  have hle_zero := (norm_eq_iInf_iff_real_inner_le_zero hconv hvK).mp hv_min
  have hne_vx : v - x ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hxnot (heq ▸ hvK))
  let o : PlaneLine := ⟨v - x, ⟪v - x, v⟫, hne_vx⟩
  have hCsub : convexHull ℝ (Set.range P.toPolygon.vertices) ⊆ o.closedHalfPlane := by
    intro w hw
    change ⟪v - x, v⟫ ≤ ⟪v - x, w⟫
    have h := hle_zero w hw
    have : ⟪v - x, w - v⟫ = -⟪x - v, w - v⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [inner_sub_right] at this
    linarith
  have hxH : ⟪v - x, v⟫ ≤ ⟪v - x, x⟫ := filledHull_subset_closedHalfPlane (hK.trans hCsub) hx.1
  have hpos : 0 < ‖v - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_vx)
  rw [← real_inner_self_eq_norm_sq, inner_sub_right] at hpos
  linarith

/-- Predicate that a continuous path `γ : Path x y` avoids the obstacle set `O`. -/
public def AvoidsObstacles (O : Set Plane) {x y : Plane} (γ : Path x y) : Prop :=
  ∀ t : unitInterval, γ t ∉ O

public theorem avoidsObstacles_iff (O : Set Plane) {x y : Plane} (γ : Path x y) :
    AvoidsObstacles O γ ↔ ∀ t : unitInterval, γ t ∉ O := by rfl

/-- Infimal obstacle-avoiding path distance `d(x, y)` in `ℝ≥0∞` (Section 4.2). -/
public noncomputable def obstacleDist (O : Set Plane) (x y : Plane) : ℝ≥0∞ :=
  ⨅ (γ : Path x y) (_ : AvoidsObstacles O γ), pathLength γ

public theorem obstacleDist_eq_iInf (O : Set Plane) (x y : Plane) :
    obstacleDist O x y = ⨅ (γ : Path x y) (_ : AvoidsObstacles O γ), pathLength γ := by rfl

public theorem obstacleDist_le {O : Set Plane} {x y : Plane} (γ : Path x y)
    (hγ : AvoidsObstacles O γ) : obstacleDist O x y ≤ pathLength γ := by
  exact iInf₂_le γ hγ

public theorem le_obstacleDist {O : Set Plane} {x y : Plane} {c : ℝ≥0∞}
    (h : ∀ γ : Path x y, AvoidsObstacles O γ → c ≤ pathLength γ) :
    c ≤ obstacleDist O x y := by
  exact le_iInf fun γ ↦ le_iInf fun hγ ↦ h γ hγ

/-- Definition 4.9: infimal obstacle-avoiding distance `d(x, y, z)` from `x` to `z` constrained to
pass through `y`. -/
public noncomputable def obstacleDistThrough (O : Set Plane) (x y z : Plane) : ℝ≥0∞ :=
  ⨅ (γ : Path x z) (_ : AvoidsObstacles O γ) (_ : y ∈ Set.range γ), pathLength γ

public theorem obstacleDistThrough_le {O : Set Plane} {x y z : Plane} (γ : Path x z)
    (hγ : AvoidsObstacles O γ) (hy : y ∈ Set.range γ) :
    obstacleDistThrough O x y z ≤ pathLength γ := by
  exact iInf_le_of_le γ (iInf_le_of_le hγ (iInf_le _ hy))

public theorem le_obstacleDistThrough {O : Set Plane} {x y z : Plane} {c : ℝ≥0∞}
    (h : ∀ γ : Path x z, AvoidsObstacles O γ → y ∈ Set.range γ → c ≤ pathLength γ) :
    c ≤ obstacleDistThrough O x y z := by
  exact le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hy ↦ h γ hγ hy

/-! ### Definition 4.12: Piecewise-Linear Weighted Regions Paths -/

/-- A piecewise-linear path in `Plane` traversing one weighted region (or the unit-weight exterior)
on each segment, modeling Definition 4.12 of `arXiv:2109.06944`. -/
public structure WeightedPolygonalPath {k : ℕ} (P : Fin k → Set Plane) (x y : Plane) where
  /-- Number of line segments in the polygonal path. -/
  numSegs : ℕ
  /-- Vertex sequence `v₀, v₁, ..., v_numSegs`. -/
  verts : Fin (numSegs + 1) → Plane
  /-- Region assignment for each segment: `some j` for `P j`, or `none` for exterior space. -/
  segRegion : Fin numSegs → Option (Fin k)
  /-- Start point condition `v₀ = x`. -/
  start_eq : verts 0 = x
  /-- End point condition `v_numSegs = y`. -/
  end_eq : verts (Fin.last numSegs) = y
  /-- Each open segment traverses a single assigned region or the unweighted exterior. -/
  seg_valid : ∀ i : Fin numSegs,
    match segRegion i with
    | some j => openSegment ℝ (verts i.castSucc) (verts i.succ) ⊆ P j
    | none => openSegment ℝ (verts i.castSucc) (verts i.succ) ⊆ (⋃ j, P j)ᶜ

/-- Weight of a segment label (`w j` inside region `P j`, and `1` in unweighted exterior space). -/
public def regionWeight {k : ℕ} (w : Fin k → ℝ≥0) : Option (Fin k) → ℝ≥0
  | some j => w j
  | none => 1

@[simp]
public theorem regionWeight_none {k : ℕ} (w : Fin k → ℝ≥0) : regionWeight w none = 1 := by rfl

@[simp]
public theorem regionWeight_some {k : ℕ} (w : Fin k → ℝ≥0) (j : Fin k) :
    regionWeight w (some j) = w j := by rfl

/-- Weighted cost `∑ i, w(i) · d_i` of a `WeightedPolygonalPath` (Definition 4.12). -/
public noncomputable def weightedPathCost {k : ℕ} {P : Fin k → Set Plane} {x y : Plane}
    (w : Fin k → ℝ≥0) (γ : WeightedPolygonalPath P x y) : ℝ≥0∞ :=
  ∑ i : Fin γ.numSegs,
    (regionWeight w (γ.segRegion i) : ℝ≥0∞) * edist (γ.verts i.castSucc) (γ.verts i.succ)

public theorem weightedPathCost_eq {k : ℕ} {P : Fin k → Set Plane} {x y : Plane}
    (w : Fin k → ℝ≥0) (γ : WeightedPolygonalPath P x y) :
    weightedPathCost w γ =
      ∑ i : Fin γ.numSegs,
        (regionWeight w (γ.segRegion i) : ℝ≥0∞) * edist (γ.verts i.castSucc) (γ.verts i.succ) := by
  rfl

/-- Infimal weighted-region distance `w(x, y)` (Definition 4.12). -/
public noncomputable def weightedDist {k : ℕ} (P : Fin k → Set Plane) (w : Fin k → ℝ≥0)
    (x y : Plane) : ℝ≥0∞ :=
  ⨅ γ : WeightedPolygonalPath P x y, weightedPathCost w γ

public theorem weightedDist_le {k : ℕ} {P : Fin k → Set Plane} (w : Fin k → ℝ≥0)
    {x y : Plane} (γ : WeightedPolygonalPath P x y) :
    weightedDist P w x y ≤ weightedPathCost w γ := by
  exact iInf_le _ γ

public theorem le_weightedDist {k : ℕ} {P : Fin k → Set Plane} {w : Fin k → ℝ≥0}
    {x y : Plane} {c : ℝ≥0∞}
    (h : ∀ γ : WeightedPolygonalPath P x y, c ≤ weightedPathCost w γ) :
    c ≤ weightedDist P w x y := by
  exact le_iInf h

/-! ### Axis-Aligned Squares and 8 Surrounding Grid Nodes -/

/-- An axis-aligned square in `Plane` centered at `center` with half-side length `halfSide > 0`
(so side length is `2 * halfSide` and diagonal is `2 * halfSide * √2`). -/
@[ext]
public structure AxisSquare where
  /-- Center coordinates of the square. -/
  center : Plane
  /-- Half of the side length (`sideLength = 2 * halfSide`). -/
  halfSide : ℝ
  /-- Positivity of the half-side length. -/
  halfSide_pos : 0 < halfSide

namespace AxisSquare

/-- Side length `2 * halfSide` of the square. -/
public def sideLength (s : AxisSquare) : ℝ := 2 * s.halfSide

public theorem sideLength_eq (s : AxisSquare) : s.sideLength = 2 * s.halfSide := by rfl

/-- Closed square `[cx - r, cx + r] × [cy - r, cy + r]`. -/
public def closedSquare (s : AxisSquare) : Set Plane :=
  {p | |p 0 - s.center 0| ≤ s.halfSide ∧ |p 1 - s.center 1| ≤ s.halfSide}

/-- Open interior `(cx - r, cx + r) × (cy - r, cy + r)` of the square. -/
public def openInterior (s : AxisSquare) : Set Plane :=
  {p | |p 0 - s.center 0| < s.halfSide ∧ |p 1 - s.center 1| < s.halfSide}

public theorem mem_closedSquare_iff (s : AxisSquare) (p : Plane) :
    p ∈ s.closedSquare ↔ |p 0 - s.center 0| ≤ s.halfSide ∧ |p 1 - s.center 1| ≤ s.halfSide := by
  rfl

public theorem mem_openInterior_iff (s : AxisSquare) (p : Plane) :
    p ∈ s.openInterior ↔ |p 0 - s.center 0| < s.halfSide ∧ |p 1 - s.center 1| < s.halfSide := by
  rfl

public theorem center_mem_openInterior (s : AxisSquare) : s.center ∈ s.openInterior := by
  simp [openInterior, s.halfSide_pos]

public theorem openInterior_subset_closedSquare (s : AxisSquare) :
    s.openInterior ⊆ s.closedSquare :=
  fun _ hp ↦ ⟨le_of_lt hp.1, le_of_lt hp.2⟩

/-- Euclidean diameter bound: any two points in `s.closedSquare` are within distance
`s.sideLength * √2 = 2 * s.halfSide * √2`. -/
public theorem dist_le_diag (s : AxisSquare) {p q : Plane}
    (hp : p ∈ s.closedSquare) (hq : q ∈ s.closedSquare) :
    dist p q ≤ s.sideLength * Real.sqrt 2 := by
  have hx : |p 0 - q 0| ≤ 2 * s.halfSide := by
    have h1 := abs_le.mp hp.1
    have h2 := abs_le.mp hq.1
    rw [abs_le]
    constructor <;> linarith
  have hy : |p 1 - q 1| ≤ 2 * s.halfSide := by
    have h1 := abs_le.mp hp.2
    have h2 := abs_le.mp hq.2
    rw [abs_le]
    constructor <;> linarith
  have hsq : ‖p - q‖ ^ 2 ≤ (2 * s.halfSide * Real.sqrt 2) ^ 2 := by
    rw [plane_norm_sq_eq]
    have h0 : (p - q) 0 = p 0 - q 0 := rfl
    have h1 : (p - q) 1 = p 1 - q 1 := rfl
    rw [h0, h1]
    have hxs : (p 0 - q 0) ^ 2 ≤ (2 * s.halfSide) ^ 2 := by
      nlinarith [sq_abs (p 0 - q 0), abs_nonneg (p 0 - q 0), s.halfSide_pos]
    have hys : (p 1 - q 1) ^ 2 ≤ (2 * s.halfSide) ^ 2 := by
      nlinarith [sq_abs (p 1 - q 1), abs_nonneg (p 1 - q 1), s.halfSide_pos]
    have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hnonneg : 0 ≤ 2 * s.halfSide * Real.sqrt 2 := by
    have := s.halfSide_pos
    positivity
  rw [dist_eq_norm, sideLength]
  nlinarith [norm_nonneg (p - q), hnonneg]

/-- Integer unit offsets `(dx, dy) ∈ {-1, 0, 1}² \ {(0, 0)}` of the 8 boundary nodes. -/
public def boundaryOffsetInt : Fin 8 → ℤ × ℤ
  | ⟨0, _⟩ => (-1, 1)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)
  | ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩ => (1, -1)
  | ⟨5, _⟩ => (0, -1)
  | ⟨6, _⟩ => (-1, -1)
  | ⟨7, _⟩ => (-1, 0)

/-- The 8 surrounding grid nodes on the boundary of `s`, ordered clockwise starting from the
top-left corner `(-1, 1)` as in Figure 7 of `arXiv:2109.06944`. -/
public noncomputable def boundaryNodes (s : AxisSquare) : Fin 8 → Plane := fun i ↦
  let off := boundaryOffsetInt i
  s.center + s.halfSide • planePt (off.1 : ℝ) (off.2 : ℝ)

public theorem boundaryOffsetInt_mem (i : Fin 8) :
    -1 ≤ (boundaryOffsetInt i).1 ∧ (boundaryOffsetInt i).1 ≤ 1 ∧
    -1 ≤ (boundaryOffsetInt i).2 ∧ (boundaryOffsetInt i).2 ≤ 1 ∧
    boundaryOffsetInt i ≠ (0, 0) := by
  fin_cases i <;> decide

public theorem boundaryOffsetInt_injective : Function.Injective boundaryOffsetInt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [boundaryOffsetInt]

public theorem boundaryOffsetInt_zero_eq : boundaryOffsetInt 0 = (-1, 1) := by rfl
public theorem boundaryOffsetInt_one_eq : boundaryOffsetInt 1 = (0, 1) := by rfl
public theorem boundaryOffsetInt_two_eq : boundaryOffsetInt 2 = (1, 1) := by rfl
public theorem boundaryOffsetInt_four_eq : boundaryOffsetInt 4 = (1, -1) := by rfl

public theorem boundaryNodes_zero_coord (s : AxisSquare) (i : Fin 8) :
    s.boundaryNodes i 0 = s.center 0 + s.halfSide * ((boundaryOffsetInt i).1 : ℝ) := by
  simp [boundaryNodes]

public theorem boundaryNodes_one_coord (s : AxisSquare) (i : Fin 8) :
    s.boundaryNodes i 1 = s.center 1 + s.halfSide * ((boundaryOffsetInt i).2 : ℝ) := by
  simp [boundaryNodes]

public theorem boundaryNodes_mem_closedSquare (s : AxisSquare) (i : Fin 8) :
    s.boundaryNodes i ∈ s.closedSquare := by
  have hr : 0 < s.halfSide := s.halfSide_pos
  fin_cases i <;>
    simp [boundaryNodes, boundaryOffsetInt, closedSquare, hr.le, abs_of_pos hr]

public theorem boundaryNodes_not_mem_openInterior (s : AxisSquare) (i : Fin 8) :
    s.boundaryNodes i ∉ s.openInterior := by
  have hr : 0 < s.halfSide := s.halfSide_pos
  fin_cases i <;>
    simp [boundaryNodes, boundaryOffsetInt, openInterior, abs_of_pos hr]

public theorem ne_boundaryNodes_of_mem_openInterior (s : AxisSquare) {q : Plane}
    (hq : q ∈ s.openInterior) (i : Fin 8) : q ≠ s.boundaryNodes i :=
  fun heq ↦ s.boundaryNodes_not_mem_openInterior i (heq ▸ hq)

end AxisSquare

end Papers.arxiv_2109_06944

end
