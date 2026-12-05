module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Antoniadis, Ruben Hoeksma, Sándor
   Kisfaludi-Bak, Kevin Schewior, "Online Search for a Hyperplane in High-Dimensional Euclidean
   Space", arXiv:2109.04340, https://arxiv.org/abs/2109.04340. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Core Definitions for Online Hyperplane Search and Sphere Inspection

This module introduces the geometric definitions for the formalization of Antoniadis, Hoeksma,
Kisfaludi-Bak, and Schewior, *"Online Search for a Hyperplane in High-Dimensional Euclidean Space"*
(`arXiv:2109.04340`).

## Main definitions

- `Papers.arxiv_2109_04340.PointSees`, `SetSees`, `InspectsSphere`: visibility of points on the
  unit sphere `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin d)` via line segments meeting the
  closed unit ball exclusively at the seen point.
- `Papers.arxiv_2109_04340.IsHyperplane`, `hyperplaneSet`: Euclidean hyperplanes in `ℝ^d`.
- `Papers.arxiv_2109_04340.Visits`, `hittingTime`, `IsCompetitiveFor`,
  `IsHyperplaneCompetitive`: search strategies `ζ : ℝ → ℝ^d` on `[0, ∞)` and `c`-competitiveness.
- `Papers.arxiv_2109_04340.openHemisphere`, `CoveredByOpenHemispheres`: open hemispheres of
  `S^{d-1}` and finite open-hemisphere covers.
- `Papers.arxiv_2109_04340.crossPolytope`, `scaledCrossPolytope`, `polytopeGraph`: the unit and
  `√d`-scaled cross-polytopes `C^d`, `C̄^d` and the `1`-skeleton graph `G(P)` of a polytope `P`.

## Main results

- `pointSees_iff_one_le_inner`: for `p' ∈ S^{d-1}`, `p` sees `p'` if and only if `1 ≤ ⟪p, p'⟫`.
- `infDist_zero_hyperplane`: the distance from `0` to `{x | ⟪n, x⟫ = b}` with `‖n‖ = 1` is `|b|`.
- `isHyperplane_iff_exists_affineSubspace`: equivalence between unit-normal hyperplanes and
  nonempty codimension-`1` affine subspaces of `EuclideanSpace ℝ (Fin d)`.
- `hittingTime_mem_of_isClosed`: continuous strategies attain their first hitting time on closed
  targets.
-/

public section

namespace Papers.arxiv_2109_04340

open Set
open scoped RealInnerProductSpace Pointwise

/-! ### Visibility and Sphere Inspection -/

/-- A point `p ∈ ℝ^d` *sees* a point `p' ∈ ℝ^d` if the closed line segment from `p` to `p'`
intersects the closed unit ball exclusively at `p'`. -/
def PointSees {d : ℕ} (p p' : EuclideanSpace ℝ (Fin d)) : Prop :=
  segment ℝ p p' ∩ Metric.closedBall 0 1 = {p'}

/-- Characterization of `PointSees` by segment intersection with the closed unit ball. -/
theorem pointSees_iff {d : ℕ} {p p' : EuclideanSpace ℝ (Fin d)} :
    PointSees p p' ↔ segment ℝ p p' ∩ Metric.closedBall 0 1 = {p'} :=
  Iff.rfl

/-- Every point on the unit sphere sees itself. -/
theorem pointSees_self {d : ℕ} {p' : EuclideanSpace ℝ (Fin d)}
    (hp' : p' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    PointSees p' p' := by
  rw [pointSees_iff, segment_same]
  ext x
  simp only [mem_inter_iff, mem_singleton_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [h]
  exact le_of_eq (by simpa [Metric.mem_sphere, dist_zero_right] using hp')

/-- For a point `p'` on the unit sphere `S^{d-1}`, a point `p ∈ ℝ^d` sees `p'` if and only if
`1 ≤ ⟪p, p'⟫`. -/
theorem pointSees_iff_one_le_inner {d : ℕ} {p p' : EuclideanSpace ℝ (Fin d)}
    (hp' : p' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    PointSees p p' ↔ 1 ≤ ⟪p, p'⟫ := by
  have hnorm : ‖p'‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp'
  have hnorm_sq : ‖p'‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  have hball : p' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [Metric.mem_closedBall, hnorm]
  rw [pointSees_iff]
  constructor
  · intro hsee
    by_contra hlt
    push Not at hlt
    have hne : p ≠ p' := by
      intro hpeq
      subst hpeq
      rw [real_inner_self_eq_norm_sq, hnorm_sq] at hlt
      exact lt_irrefl 1 hlt
    have hdiff_pos : 0 < ‖p - p'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    let t : ℝ := min (1 / 2) ((1 - ⟪p, p'⟫) / ‖p - p'‖ ^ 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) hdiff_pos)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_ratio : t ≤ (1 - ⟪p, p'⟫) / ‖p - p'‖ ^ 2 := min_le_right _ _
    have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
    let x : EuclideanSpace ℝ (Fin d) := t • p + (1 - t) • p'
    have hx_seg : x ∈ segment ℝ p p' :=
      ⟨t, 1 - t, ht_pos.le, sub_nonneg.mpr ht_lt_one.le, add_sub_cancel _ _, rfl⟩
    have hx_eq : x = p' + t • (p - p') := by
      simp only [x, smul_sub, sub_smul, one_smul]
      abel
    have hx_norm_sq : ‖x‖ ^ 2 < 1 := by
      rw [hx_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right,
        inner_sub_right, real_inner_self_eq_norm_sq, hnorm_sq, real_inner_comm p p']
      have hmul : t * ‖p - p'‖ ^ 2 ≤ 1 - ⟪p, p'⟫ := (le_div_iff₀ hdiff_pos).mp ht_le_ratio
      have h1 : 1 + 2 * (t * (⟪p, p'⟫ - 1)) + (t * ‖p - p'‖) ^ 2 =
          1 + t * (2 * (⟪p, p'⟫ - 1) + t * ‖p - p'‖ ^ 2) := by ring
      rw [h1]
      have h2 : 2 * (⟪p, p'⟫ - 1) + t * ‖p - p'‖ ^ 2 ≤ ⟪p, p'⟫ - 1 := by linarith
      have h3 : t * (2 * (⟪p, p'⟫ - 1) + t * ‖p - p'‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg ht_pos (by linarith)
      linarith
    have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    have hx_mem : x ∈ ({p'} : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← hsee]
      exact ⟨hx_seg, hx_ball⟩
    rw [mem_singleton_iff] at hx_mem
    rw [hx_mem, hnorm_sq] at hx_norm_sq
    exact lt_irrefl 1 hx_norm_sq
  · intro hinner
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, hx_ball⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
      have hxeq : a • p + b • p' = p' + a • (p - p') := by
        have hb' : b = 1 - a := by linarith
        rw [hb', smul_sub, sub_smul, one_smul]
        abel
      have hsq : ‖a • p + b • p'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a • p + b • p')]
      rw [hxeq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha, real_inner_smul_right,
        inner_sub_right, real_inner_self_eq_norm_sq, hnorm_sq, real_inner_comm p p'] at hsq
      have hterm1 : 0 ≤ 2 * (a * (⟪p, p'⟫ - 1)) := by nlinarith
      have hterm2 : (a * ‖p - p'‖) ^ 2 ≤ 0 := by linarith
      have hzero : a * ‖p - p'‖ = 0 := by nlinarith [sq_nonneg (a * ‖p - p'‖)]
      rcases mul_eq_zero.mp hzero with ha0 | hdiff0
      · have hb1 : b = 1 := by linarith
        simp [ha0, hb1]
      · have hpeq : p = p' := sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
        rw [hpeq, ← add_smul, hab, one_smul]
    · intro hx
      rw [hx]
      exact ⟨right_mem_segment ℝ p p', hball⟩

/-- A set `O ⊆ ℝ^d` *sees* a point `p' ∈ ℝ^d` if some point `p ∈ O` sees `p'`. -/
def SetSees {d : ℕ} (O : Set (EuclideanSpace ℝ (Fin d)))
    (p' : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ p ∈ O, PointSees p p'

/-- Unfolding characterization of `SetSees`. -/
theorem setSees_iff {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    {p' : EuclideanSpace ℝ (Fin d)} :
    SetSees O p' ↔ ∃ p ∈ O, PointSees p p' :=
  Iff.rfl

/-- Visibility is monotone with respect to subset inclusion. -/
theorem SetSees.mono {d : ℕ} {O₁ O₂ : Set (EuclideanSpace ℝ (Fin d))}
    {p' : EuclideanSpace ℝ (Fin d)} (hsub : O₁ ⊆ O₂) (h : SetSees O₁ p') :
    SetSees O₂ p' :=
  let ⟨p, hp, hsee⟩ := h
  ⟨p, hsub hp, hsee⟩

/-- For `p' ∈ S^{d-1}`, `O` sees `p'` if and only if some `p ∈ O` satisfies `1 ≤ ⟪p, p'⟫`. -/
theorem setSees_iff_exists_one_le_inner {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    {p' : EuclideanSpace ℝ (Fin d)}
    (hp' : p' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    SetSees O p' ↔ ∃ p ∈ O, 1 ≤ ⟪p, p'⟫ := by
  simp_rw [setSees_iff, pointSees_iff_one_le_inner hp']

/-- A set `O ⊆ ℝ^d` *inspects the unit sphere* `S^{d-1}` if it sees every point on `S^{d-1}`. -/
def InspectsSphere {d : ℕ} (O : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, SetSees O p'

/-- Unfolding characterization of `InspectsSphere`. -/
theorem inspectsSphere_iff {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))} :
    InspectsSphere O ↔ ∀ p' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, SetSees O p' :=
  Iff.rfl

/-- Sphere inspection is monotone with respect to subset inclusion. -/
theorem InspectsSphere.mono {d : ℕ} {O₁ O₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : O₁ ⊆ O₂) (h : InspectsSphere O₁) : InspectsSphere O₂ :=
  fun p' hp' ↦ (h p' hp').mono hsub

/-- An inspecting set sees every point on the unit sphere. -/
theorem InspectsSphere.setSees {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    (h : InspectsSphere O) {p' : EuclideanSpace ℝ (Fin d)}
    (hp' : p' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : SetSees O p' :=
  h p' hp'

/-! ### Euclidean Hyperplanes -/

/-- A subset `H ⊆ ℝ^d` is a *hyperplane* if it is of the form `{x | ⟪n, x⟫ = b}` for some unit
normal vector `n` (`‖n‖ = 1`) and offset `b ∈ ℝ`. -/
def IsHyperplane {d : ℕ} (H : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (n : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖n‖ = 1 ∧ H = {x | ⟪n, x⟫ = b}

/-- The family `ℋ^{d-1}` of all hyperplanes in `ℝ^d`. -/
def hyperplaneSet (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {H | IsHyperplane H}

/-- Unfolding characterization of `IsHyperplane`. -/
theorem isHyperplane_iff {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsHyperplane H ↔ ∃ (n : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖n‖ = 1 ∧ H = {x | ⟪n, x⟫ = b} :=
  Iff.rfl

/-- Membership in `hyperplaneSet d` is equivalent to `IsHyperplane`. -/
@[simp]
theorem mem_hyperplaneSet_iff {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))} :
    H ∈ hyperplaneSet d ↔ IsHyperplane H :=
  Iff.rfl

/-- A level set `{x | ⟪n, x⟫ = b}` of a unit vector `n` is a hyperplane. -/
theorem isHyperplane_of_norm_eq_one {d : ℕ} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (b : ℝ) : IsHyperplane {x : EuclideanSpace ℝ (Fin d) | ⟪n, x⟫ = b} :=
  ⟨n, b, hn, rfl⟩

/-- Every hyperplane is closed. -/
theorem IsHyperplane.isClosed {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : IsHyperplane H) : IsClosed H := by
  rcases hH with ⟨n, b, -, rfl⟩
  exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every hyperplane is nonempty. -/
theorem IsHyperplane.nonempty {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : IsHyperplane H) : H.Nonempty := by
  rcases hH with ⟨n, b, hn, rfl⟩
  refine ⟨b • n, ?_⟩
  simp [inner_smul_right, hn]

/-- The Euclidean distance from the origin to the hyperplane `{x | ⟪n, x⟫ = b}` with `‖n‖ = 1`
equals `|b|`. -/
theorem infDist_zero_hyperplane {d : ℕ} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (b : ℝ) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) {x | ⟪n, x⟫ = b} = |b| := by
  have hmem : b • n ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪n, x⟫ = b} := by
    simp [inner_smul_right, hn]
  have hne : ({x : EuclideanSpace ℝ (Fin d) | ⟪n, x⟫ = b}).Nonempty := ⟨b • n, hmem⟩
  apply le_antisymm
  · calc
      Metric.infDist 0 {x | ⟪n, x⟫ = b} ≤ dist 0 (b • n) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖b • n‖ := dist_zero_left _
      _ = |b| := by rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
  · rw [Metric.le_infDist hne]
    intro x hx
    rw [mem_ofPred_eq] at hx
    rw [dist_zero_left]
    calc
      |b| = |⟪n, x⟫| := by rw [hx]
      _ ≤ ‖n‖ * ‖x‖ := abs_real_inner_le_norm n x
      _ = ‖x‖ := by rw [hn, one_mul]

/-- Scaling a hyperplane by a nonzero real number produces a hyperplane. -/
theorem IsHyperplane.smul {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : IsHyperplane H) {c : ℝ} (hc : c ≠ 0) : IsHyperplane (c • H) := by
  rcases hH with ⟨n, b, hn, rfl⟩
  refine ⟨n, c * b, hn, ?_⟩
  ext x
  simp only [mem_smul_set, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [inner_smul_right, hy]
  · intro hx
    refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc x⟩
    rw [inner_smul_right, hx, inv_mul_cancel_left₀ hc]

/-- Scaling a hyperplane by a positive real `c > 0` scales its distance to the origin by `c`. -/
theorem infDist_zero_smul_hyperplane {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : IsHyperplane H) {c : ℝ} (hc : 0 < c) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (c • H) = c * Metric.infDist 0 H := by
  rcases hH with ⟨n, b, hn, rfl⟩
  have heq : c • {x : EuclideanSpace ℝ (Fin d) | ⟪n, x⟫ = b} = {x | ⟪n, x⟫ = c * b} := by
    ext x
    simp only [mem_smul_set, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [inner_smul_right, hy]
    · intro hx
      refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc.ne' x⟩
      rw [inner_smul_right, hx, inv_mul_cancel_left₀ hc.ne']
  rw [heq, infDist_zero_hyperplane hn, infDist_zero_hyperplane hn, abs_mul, abs_of_pos hc]

/-- A subset of `ℝ^d` is a hyperplane in the unit-normal sense if and only if it is the carrier of
a nonempty affine subspace of codimension `1`. -/
theorem isHyperplane_iff_exists_affineSubspace {d : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsHyperplane H ↔
      ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) = H ∧
        (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
        Module.finrank ℝ S.direction + 1 = d := by
  constructor
  · rintro ⟨n, b, hn, rfl⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ n)ᗮ
    let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' (b • n) W
    have hcarrier : (S : Set (EuclideanSpace ℝ (Fin d))) = {x | ⟪n, x⟫ = b} := by
      ext x
      simp only [SetLike.mem_coe, S, AffineSubspace.mem_mk', W, Submodule.mem_orthogonal,
        Submodule.mem_span_singleton, vsub_eq_sub, mem_ofPred_eq]
      constructor
      · intro h
        have h0 := h n ⟨1, one_smul ℝ n⟩
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn] at h0
        linarith
      · intro hx u hu
        rcases hu with ⟨r, rfl⟩
        rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, hx, inner_smul_right,
          real_inner_self_eq_norm_sq, hn]
        ring
    refine ⟨S, hcarrier, ⟨b • n, by simp [S]⟩, ?_⟩
    rw [AffineSubspace.direction_mk']
    dsimp only [W]
    have hne : n ≠ 0 := by intro h0; simp [h0] at hn
    have hspan : Module.finrank ℝ (ℝ ∙ n) = 1 := finrank_span_singleton hne
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [hspan, finrank_euclideanSpace_fin] at hadd
    omega
  · rintro ⟨S, rfl, ⟨x₀, hx₀⟩, hdim⟩
    have hadd := Submodule.finrank_add_finrank_orthogonal S.direction
    rw [finrank_euclideanSpace_fin] at hadd
    have horth_dim : Module.finrank ℝ S.directionᗮ = 1 := by omega
    have hne_bot : S.directionᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at horth_dim
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let n : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hn_norm : ‖n‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hn_mem : n ∈ S.directionᗮ := Submodule.smul_mem _ _ hv_mem
    have hspan_eq : (ℝ ∙ n) = S.directionᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr hn_mem
      · have hn_ne : n ≠ 0 := by intro h0; simp [h0] at hn_norm
        rw [finrank_span_singleton hn_ne, horth_dim]
    refine ⟨n, ⟪n, x₀⟫, hn_norm, ?_⟩
    ext x
    simp only [SetLike.mem_coe, mem_ofPred_eq]
    have hmem_iff : x ∈ S ↔ x - x₀ ∈ S.direction := by
      simpa [vsub_eq_sub] using (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x).symm
    rw [hmem_iff, ← Submodule.orthogonal_orthogonal S.direction, ← hspan_eq,
      Submodule.mem_orthogonal]
    constructor
    · intro h
      have h0 := h n (Submodule.mem_span_singleton_self n)
      rw [inner_sub_right] at h0
      linarith
    · intro hx u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, hx, sub_self, mul_zero]

/-! ### Online Search Strategies and Competitiveness -/

/-- A search strategy `ζ : ℝ → ℝ^d` *visits* a target set `T` if `ζ t ∈ T` for some `t ≥ 0`. -/
def Visits {d : ℕ} (ζ : ℝ → EuclideanSpace ℝ (Fin d))
    (T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ζ t ∈ T

/-- Unfolding characterization of `Visits`. -/
theorem visits_iff {d : ℕ} {ζ : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : Set (EuclideanSpace ℝ (Fin d))} :
    Visits ζ T ↔ ∃ t : ℝ, 0 ≤ t ∧ ζ t ∈ T :=
  Iff.rfl

/-- The first hitting time `t⋆ = inf {t ≥ 0 | ζ t ∈ T}` of a search strategy `ζ` on `T`. -/
noncomputable def hittingTime {d : ℕ} (ζ : ℝ → EuclideanSpace ℝ (Fin d))
    (T : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ζ t ∈ T}

/-- The hitting time is always nonnegative. -/
theorem hittingTime_nonneg {d : ℕ} {ζ : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : Set (EuclideanSpace ℝ (Fin d))} :
    0 ≤ hittingTime ζ T :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- The hitting time is at most any time `t ≥ 0` with `ζ t ∈ T`. -/
theorem hittingTime_le {d : ℕ} {ζ : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} (ht0 : 0 ≤ t) (htT : ζ t ∈ T) :
    hittingTime ζ T ≤ t :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht0, htT⟩

/-- A continuous search strategy on `[0, ∞)` attains its first hitting time on any closed target
set `T` that it visits. -/
theorem hittingTime_mem_of_isClosed {d : ℕ} {ζ : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hcont : ContinuousOn ζ (Ici 0)) (hclosed : IsClosed T) (hvis : Visits ζ T) :
    0 ≤ hittingTime ζ T ∧ ζ (hittingTime ζ T) ∈ T := by
  have hS_closed : IsClosed {t : ℝ | 0 ≤ t ∧ ζ t ∈ T} := by
    have hpre : {t : ℝ | 0 ≤ t ∧ ζ t ∈ T} = Ici 0 ∩ ζ ⁻¹' T := rfl
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Ici hclosed
  have hne : ({t : ℝ | 0 ≤ t ∧ ζ t ∈ T}).Nonempty := hvis
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ ζ t ∈ T} := ⟨0, fun _ ht ↦ ht.1⟩
  exact hS_closed.csInf_mem hne hbdd

/-- A curve `ζ : ℝ → ℝ^d` is a *`c`-competitive strategy* for an object family `𝒯` if it is
continuous on `[0, ∞)`, starts at `0`, and there exists `α ≥ 0` such that for every `T ∈ 𝒯`,
`ζ` visits `T` after traversing arc length at most `c * dist(0, T) + α`. -/
def IsCompetitiveFor {d : ℕ} (𝒯 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (ζ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) : Prop :=
  ContinuousOn ζ (Ici 0) ∧ ζ 0 = 0 ∧
    ∃ α : ℝ, 0 ≤ α ∧ ∀ T ∈ 𝒯,
      Visits ζ T ∧
      eVariationOn ζ (Icc 0 (hittingTime ζ T)) ≤
        ENNReal.ofReal (c * Metric.infDist 0 T + α)

/-- Unfolding characterization of `IsCompetitiveFor`. -/
theorem isCompetitiveFor_iff {d : ℕ} {𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {ζ : ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    IsCompetitiveFor 𝒯 ζ c ↔
      ContinuousOn ζ (Ici 0) ∧ ζ 0 = 0 ∧
        ∃ α : ℝ, 0 ≤ α ∧ ∀ T ∈ 𝒯,
          Visits ζ T ∧
          eVariationOn ζ (Icc 0 (hittingTime ζ T)) ≤
            ENNReal.ofReal (c * Metric.infDist 0 T + α) :=
  Iff.rfl

/-- A `c`-competitive strategy for the `d`-Dimensional Hyperplane Search Problem (`𝒯 = ℋ^{d-1}`). -/
def IsHyperplaneCompetitive {d : ℕ} (ζ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) : Prop :=
  IsCompetitiveFor (hyperplaneSet d) ζ c

/-- Unfolding characterization of `IsHyperplaneCompetitive`. -/
theorem isHyperplaneCompetitive_iff {d : ℕ} {ζ : ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    IsHyperplaneCompetitive ζ c ↔ IsCompetitiveFor (hyperplaneSet d) ζ c :=
  Iff.rfl

/-- Monotonicity of `c`-competitiveness in the competitive ratio `c`. -/
theorem IsCompetitiveFor.of_le {d : ℕ} {𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {ζ : ℝ → EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : IsCompetitiveFor 𝒯 ζ c₁) : IsCompetitiveFor 𝒯 ζ c₂ := by
  rcases h with ⟨hcont, h0, α, hα, hbound⟩
  refine ⟨hcont, h0, α, hα, fun T hT ↦ ?_⟩
  rcases hbound T hT with ⟨hvis, hlen⟩
  refine ⟨hvis, hlen.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hdist : 0 ≤ Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) T := Metric.infDist_nonneg
  nlinarith

/-! ### Open Hemispheres -/

/-- The open hemisphere of `S^{d-1}` with pole `u`: `{p ∈ S^{d-1} | 0 < ⟪u, p⟫}`. -/
def openHemisphere {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | 0 < ⟪u, p⟫}

/-- Membership in `openHemisphere u`. -/
theorem mem_openHemisphere_iff {d : ℕ} {u p : EuclideanSpace ℝ (Fin d)} :
    p ∈ openHemisphere u ↔ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ 0 < ⟪u, p⟫ :=
  Iff.rfl

/-- Every open hemisphere is a subset of the unit sphere. -/
theorem openHemisphere_subset_sphere {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    openHemisphere u ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  fun _ hp ↦ hp.1

/-- `S^{d-1}` can be covered by `k` open hemispheres with unit poles. -/
def CoveredByOpenHemispheres (k d : ℕ) : Prop :=
  ∃ poles : Fin k → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖poles i‖ = 1) ∧
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ⋃ i, openHemisphere (poles i)

/-- Unfolding characterization of `CoveredByOpenHemispheres`. -/
theorem coveredByOpenHemispheres_iff {k d : ℕ} :
    CoveredByOpenHemispheres k d ↔
      ∃ poles : Fin k → EuclideanSpace ℝ (Fin d),
        (∀ i, ‖poles i‖ = 1) ∧
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ⋃ i, openHemisphere (poles i) :=
  Iff.rfl

/-! ### Cross-Polytope and Polytope 1-Skeleton -/

/-- The unit `d`-dimensional cross-polytope `C^d = {x ∈ ℝ^d | ‖x‖₁ ≤ 1}`. -/
def crossPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∑ i : Fin d, |x i| ≤ 1}

/-- The scaled `d`-dimensional cross-polytope `C̄^d = √d · C^d = {x ∈ ℝ^d | ‖x‖₁ ≤ √d}`. -/
def scaledCrossPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∑ i : Fin d, |x i| ≤ Real.sqrt d}

/-- Membership in the unit cross-polytope `C^d`. -/
theorem mem_crossPolytope_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ crossPolytope d ↔ ∑ i : Fin d, |x i| ≤ 1 :=
  Iff.rfl

/-- Membership in the scaled cross-polytope `C̄^d`. -/
theorem mem_scaledCrossPolytope_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledCrossPolytope d ↔ ∑ i : Fin d, |x i| ≤ Real.sqrt d :=
  Iff.rfl

/-- The scaled cross-polytope `C̄^d` equals `√d • C^d`. -/
theorem scaledCrossPolytope_eq_smul (d : ℕ) :
    scaledCrossPolytope d = (Real.sqrt d : ℝ) • crossPolytope d := by
  ext x
  simp only [mem_scaledCrossPolytope_iff, mem_smul_set, mem_crossPolytope_iff]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, Real.sqrt_zero, le_refl,
      zero_smul, zero_le_one, true_and, true_iff]
    exact ⟨0, Subsingleton.elim 0 x⟩
  · have hpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    constructor
    · intro hx
      refine ⟨(Real.sqrt d)⁻¹ • x, ?_, smul_inv_smul₀ hpos.ne' x⟩
      have hsum : ∑ i : Fin d, |((Real.sqrt d)⁻¹ • x) i| =
          (Real.sqrt d)⁻¹ * ∑ i : Fin d, |x i| := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
          Finset.mul_sum]
      rw [hsum]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hx)
    · rintro ⟨y, hy, rfl⟩
      have hsum : ∑ i : Fin d, |(Real.sqrt (d : ℝ) • y) i| =
          Real.sqrt d * ∑ i : Fin d, |y i| := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos, Finset.mul_sum]
      rw [hsum]
      nlinarith

/-- The scaled cross-polytope `C̄^d` is convex. -/
theorem convex_scaledCrossPolytope (d : ℕ) : Convex ℝ (scaledCrossPolytope d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_scaledCrossPolytope_iff] at hx hy ⊢
  calc
    ∑ i : Fin d, |(a • x + b • y) i|
        = ∑ i : Fin d, |a * x i + b * y i| := by
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    _ ≤ ∑ i : Fin d, (|a * x i| + |b * y i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
    _ = a * ∑ i : Fin d, |x i| + b * ∑ i : Fin d, |y i| := by
          simp only [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
            Finset.mul_sum]
    _ ≤ a * Real.sqrt d + b * Real.sqrt d := by nlinarith
    _ = Real.sqrt d := by rw [← add_mul, hab, one_mul]

/-- The `1`-skeleton graph `G(P)` of a set `P ⊆ ℝ^d`: its vertices are the extreme points of `P`,
and two distinct vertices `u, v` are adjacent if the closed segment `segment ℝ u v` is a face of
`P` (`Cslib.Polyhedra.IsPolytopeFace`). -/
def polytopeGraph {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    SimpleGraph (P.extremePoints ℝ) where
  Adj u v := u ≠ v ∧ Cslib.Polyhedra.IsPolytopeFace P (segment ℝ (u : EuclideanSpace ℝ (Fin d)) v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [segment_symm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in the `1`-skeleton `polytopeGraph P`. -/
theorem polytopeGraph_adj_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {u v : P.extremePoints ℝ} :
    (polytopeGraph P).Adj u v ↔
      u ≠ v ∧ Cslib.Polyhedra.IsPolytopeFace P (segment ℝ (u : EuclideanSpace ℝ (Fin d)) v) :=
  Iff.rfl

end Papers.arxiv_2109_04340

end
