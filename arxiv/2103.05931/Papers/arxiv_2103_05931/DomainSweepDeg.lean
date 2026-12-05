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


public import Papers.arxiv_2103_05931.PolygonCutting

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Local Vertex Sweep Contributions and Portal-Degree Counting

This module establishes the sweep-line degree accounting for the trapezoid adjacency graph
`P.trapGraph hgen` of a generic polygonal domain `P`:
1. Purely local vertex sweep contributions `localVertexDelta` and `P.vertDelta`, showing agreement
   with `P.outer` on outer vertices and exact negation on hole vertices.
2. The event-line bijection `eventVertEquiv`, the global sum identity
   `∑ r, eventDegExcess P hgen r = 2 |E| - 2 |V|`, and the interior portal-degree formulas
   `card_rightNbrs_interior` and `card_leftNbrs_interior`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. Predecessor Vertex Index and Local Vertex Contribution -/

section LocalDelta

/-- Previous vertex index around the same polygon component as `v`. -/
def PolygonalDomain.prevVertIdx (P : PolygonalDomain) (v : P.VertIdx) : P.VertIdx :=
  ⟨v.1, (finRotate (P.compPoly v.1).poly.numVertices).symm v.2⟩

theorem PolygonalDomain.nextVertIdx_prevVertIdx (P : PolygonalDomain) (v : P.VertIdx) :
    P.nextVertIdx (P.prevVertIdx v) = v := by
  rcases v with ⟨c, k⟩
  dsimp only [PolygonalDomain.prevVertIdx]
  rw [P.nextVertIdx_eq]
  exact Sigma.ext rfl (heq_of_eq ((finRotate _).apply_symm_apply k))

theorem PolygonalDomain.prevVertIdx_ne_self (P : PolygonalDomain) (v : P.VertIdx) :
    P.prevVertIdx v ≠ v := by
  intro h
  have h1 : P.vert (P.nextVertIdx (P.prevVertIdx v)) = P.vert (P.nextVertIdx v) :=
    congrArg (fun u ↦ P.vert (P.nextVertIdx u)) h
  rw [P.nextVertIdx_prevVertIdx, P.vert_eq, P.vert_eq, P.nextVertIdx_eq] at h1
  exact (P.compPoly v.1).poly.isSimple.hasNondegenerateEdges v.2 h1

theorem PolygonalDomain.prevVertIdx_mem_edgeSet (P : PolygonalDomain) (v : P.VertIdx) :
    P.vert v ∈ P.edgeSet (P.prevVertIdx v) := by
  have h := P.nextVert_mem_edgeSet (P.prevVertIdx v)
  rwa [P.nextVertIdx_prevVertIdx] at h

theorem PolygonalDomain.only_two_edges_at_vert (P : PolygonalDomain) (v : P.VertIdx)
    {e : P.VertIdx} (he : P.vert v ∈ P.edgeSet e) :
    e = v ∨ e = P.prevVertIdx v := by
  have h1 : P.vert v ∈ P.edgeSet v := P.vert_mem_edgeSet v
  have h2 : P.vert v ∈ P.edgeSet (P.prevVertIdx v) := P.prevVertIdx_mem_edgeSet v
  rcases P.at_most_two_edges_through_point h1 h2 he with h | h | h
  · exact ((P.prevVertIdx_ne_self v) h.symm).elim
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem PolygonalDomain.edgeY_at_vert_eq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (v : P.VertIdx) :
    P.edgeY v (P.vert v).re = (P.vert v).im ∧
      P.edgeY (P.prevVertIdx v) (P.vert v).re = (P.vert v).im := by
  have h1 := ((P.mem_edgeSet_iff_eq_edgeY hgen v (P.vert v)).mp (P.vert_mem_edgeSet v)).2
  have h2 := ((P.mem_edgeSet_iff_eq_edgeY hgen (P.prevVertIdx v) (P.vert v)).mp
    (P.prevVertIdx_mem_edgeSet v)).2
  exact ⟨h1.symm, h2.symm⟩

/-- Purely local vertex sweep contribution `Δ(v) ∈ {-1, 0, +1}` of a vertex `z_v` with incident
other-endpoint abscissas `x_u1, x_u2` relative to an open set `U ⊆ ℂ`. -/
noncomputable def localVertexDelta (z_v : ℂ) (x_u1 x_u2 : ℝ) (U : Set ℂ) : ℤ := by
  classical
  exact
    if z_v.re < x_u1 ∧ z_v.re < x_u2 then
      if ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re - t, z_v.im⟩ : ℂ) ∈ U then 1 else -1
    else if x_u1 < z_v.re ∧ x_u2 < z_v.re then
      if ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re + t, z_v.im⟩ : ℂ) ∈ U then 1 else -1
    else 0

theorem localVertexDelta_eq (z_v : ℂ) (x_u1 x_u2 : ℝ) (U : Set ℂ) :
    localVertexDelta z_v x_u1 x_u2 U =
      by classical exact
        if z_v.re < x_u1 ∧ z_v.re < x_u2 then
          if ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re - t, z_v.im⟩ : ℂ) ∈ U then 1 else -1
        else if x_u1 < z_v.re ∧ x_u2 < z_v.re then
          if ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re + t, z_v.im⟩ : ℂ) ∈ U then 1 else -1
        else 0 := by rfl

/-- Local vertex contribution of `v : P.VertIdx` in `P.interiorFreeSpace`. -/
noncomputable def PolygonalDomain.vertDelta (P : PolygonalDomain) (v : P.VertIdx) : ℤ :=
  localVertexDelta (P.vert v) (P.vert (P.nextVertIdx v)).re (P.vert (P.prevVertIdx v)).re
    P.interiorFreeSpace

theorem PolygonalDomain.vertDelta_eq (P : PolygonalDomain) (v : P.VertIdx) :
    P.vertDelta v = localVertexDelta (P.vert v) (P.vert (P.nextVertIdx v)).re
      (P.vert (P.prevVertIdx v)).re P.interiorFreeSpace := by rfl

/-- Canonical outer-component vertex index of `k` inside `Q.toPolygonalDomain`. -/
def SimplePolygonDomain.outerVertIdx (Q : SimplePolygonDomain)
    (k : Fin Q.poly.numVertices) : Q.toPolygonalDomain.VertIdx :=
  ⟨none, k.cast (by rw [PolygonalDomain.compPoly_none, Q.toPolygonalDomain_outer])⟩

theorem SimplePolygonDomain.outerVertIdx_eq (Q : SimplePolygonDomain)
    (k : Fin Q.poly.numVertices) :
    Q.outerVertIdx k =
      ⟨none, k.cast (by rw [PolygonalDomain.compPoly_none, Q.toPolygonalDomain_outer])⟩ :=
  by rfl

private lemma cast_toPolygon_eq {Q₁ Q₂ : SimplePolygonDomain} (h : Q₁ = Q₂)
    (k : Fin Q₁.poly.numVertices) :
    Q₂.poly.toPolygon (k.cast (by rw [h])) = Q₁.poly.toPolygon k := by
  subst h; rfl

private lemma cast_finRotate_eq {Q₁ Q₂ : SimplePolygonDomain} (h : Q₁ = Q₂)
    (k : Fin Q₁.poly.numVertices) :
    Q₂.poly.toPolygon (finRotate Q₂.poly.numVertices (k.cast (by rw [h]))) =
      Q₁.poly.toPolygon (finRotate Q₁.poly.numVertices k) := by
  subst h; rfl

private lemma cast_finRotate_symm_eq {Q₁ Q₂ : SimplePolygonDomain} (h : Q₁ = Q₂)
    (k : Fin Q₁.poly.numVertices) :
    Q₂.poly.toPolygon ((finRotate Q₂.poly.numVertices).symm (k.cast (by rw [h]))) =
      Q₁.poly.toPolygon ((finRotate Q₁.poly.numVertices).symm k) := by
  subst h; rfl

private lemma simple_vertDelta_eq (Q : SimplePolygonDomain)
    (k : Fin Q.poly.numVertices) :
    Q.toPolygonalDomain.vertDelta (Q.outerVertIdx k) =
      localVertexDelta (Q.poly.toPolygon k)
        (Q.poly.toPolygon (finRotate Q.poly.numVertices k)).re
        (Q.poly.toPolygon ((finRotate Q.poly.numVertices).symm k)).re Q.interior := by
  unfold PolygonalDomain.vertDelta SimplePolygonDomain.outerVertIdx
  rw [Q.toPolygonalDomain_interiorFreeSpace]
  let idx : Q.toPolygonalDomain.VertIdx :=
    ⟨none, k.cast (by rw [PolygonalDomain.compPoly_none, Q.toPolygonalDomain_outer])⟩
  have hv : Q.toPolygonalDomain.vert idx = Q.poly.toPolygon k := by
    rw [PolygonalDomain.vert_eq]
    exact cast_toPolygon_eq Q.toPolygonalDomain_outer.symm k
  have hn : Q.toPolygonalDomain.vert (Q.toPolygonalDomain.nextVertIdx idx) =
      Q.poly.toPolygon (finRotate Q.poly.numVertices k) := by
    rw [PolygonalDomain.nextVertIdx_eq, PolygonalDomain.vert_eq]
    exact cast_finRotate_eq Q.toPolygonalDomain_outer.symm k
  have hp : Q.toPolygonalDomain.vert (Q.toPolygonalDomain.prevVertIdx idx) =
      Q.poly.toPolygon ((finRotate Q.poly.numVertices).symm k) := by
    dsimp only [PolygonalDomain.prevVertIdx]
    rw [PolygonalDomain.vert_eq]
    exact cast_finRotate_symm_eq Q.toPolygonalDomain_outer.symm k
  change localVertexDelta (Q.toPolygonalDomain.vert idx)
      (Q.toPolygonalDomain.vert (Q.toPolygonalDomain.nextVertIdx idx)).re
      (Q.toPolygonalDomain.vert (Q.toPolygonalDomain.prevVertIdx idx)).re Q.interior = _
  rw [hv, hn, hp]

lemma vertDelta_outer_eq (P : PolygonalDomain) (k : Fin P.outer.poly.numVertices) :
    P.vertDelta ⟨none, k⟩ = P.outer.toPolygonalDomain.vertDelta (P.outer.outerVertIdx k) := by
  rw [simple_vertDelta_eq]
  unfold PolygonalDomain.vertDelta
  have hv : P.vert ⟨none, k⟩ = P.outer.poly.toPolygon k := by rw [P.vert_eq]; rfl
  have hn : P.vert (P.nextVertIdx ⟨none, k⟩) =
      P.outer.poly.toPolygon (finRotate P.outer.poly.numVertices k) := by
    rw [P.nextVertIdx_eq, P.vert_eq]; rfl
  have hp : P.vert (P.prevVertIdx ⟨none, k⟩) =
      P.outer.poly.toPolygon ((finRotate P.outer.poly.numVertices).symm k) := by
    dsimp only [PolygonalDomain.prevVertIdx]; rw [P.vert_eq]; rfl
  rw [hv, hn, hp]
  set z_v := P.outer.poly.toPolygon k
  have hcl_holes : IsClosed (⋃ i : Fin P.numHoles, (P.holes i).region) :=
    isClosed_iUnion_of_finite fun i ↦ (P.holes i).isCompact_region.isClosed
  have hz_not_holes : z_v ∉ ⋃ i : Fin P.numHoles, (P.holes i).region := by
    simp only [Set.mem_iUnion, not_exists]
    intro i hi
    have hz_bd : z_v ∈ P.outer.boundary := by
      rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
      exact Polygon.apply_mem_boundary ℝ P.outer.poly.toPolygon k
    have hsub : (P.holes i).region ⊆ TauCeti.jordanInside P.outer.boundary := by
      rw [SimplePolygonDomain.region_eq_filledHull]
      exact (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
        (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) (hsub hi) hz_bd
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp hcl_holes.isOpen_compl z_v hz_not_holes
  have hiff_ball : ∀ w ∈ Metric.ball z_v r, w ∈ P.interiorFreeSpace ↔ w ∈ P.outer.interior := by
    intro w hw
    rw [P.mem_interiorFreeSpace_iff]
    have hnot : w ∉ ⋃ i : Fin P.numHoles, (P.holes i).region := hr_sub hw
    simp only [Set.mem_iUnion, not_exists] at hnot
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnot⟩⟩
  have hball_h : ∀ (sgn t : ℝ), (sgn = -1 ∨ sgn = 1) → 0 < t → t < r →
      (⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) ∈ Metric.ball z_v r := by
    intro sgn t hsgn ht0 htr
    rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : ((⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) - z_v).re = sgn * t := by simp
    have him : ((⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) - z_v).im = 0 := by simp
    rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos ht0]
    rcases hsgn with rfl | rfl <;> simpa using htr
  have hiff_ray : ∀ (sgn : ℝ), sgn = -1 ∨ sgn = 1 →
      ((∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          (⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) ∈ P.interiorFreeSpace) ↔
       (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          (⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) ∈ P.outer.interior)) := fun sgn hsgn ↦ by
    constructor <;> rintro ⟨δ, hδ, h⟩ <;> refine ⟨min δ r, lt_min hδ hr_pos, fun t ht ↦ ?_⟩
    · exact (hiff_ball _ (hball_h sgn t hsgn ht.1 (ht.2.trans_le (min_le_right _ _)))).mp
        (h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    · exact (hiff_ball _ (hball_h sgn t hsgn ht.1 (ht.2.trans_le (min_le_right _ _)))).mpr
        (h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  have hiff_left : (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        (⟨z_v.re - t, z_v.im⟩ : ℂ) ∈ P.interiorFreeSpace) ↔
      (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re - t, z_v.im⟩ : ℂ) ∈ P.outer.interior) := by
    simpa [neg_one_mul, ← sub_eq_add_neg] using hiff_ray (-1) (Or.inl rfl)
  have hiff_right : (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        (⟨z_v.re + t, z_v.im⟩ : ℂ) ∈ P.interiorFreeSpace) ↔
      (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re + t, z_v.im⟩ : ℂ) ∈ P.outer.interior) := by
    simpa [one_mul] using hiff_ray 1 (Or.inr rfl)
  classical
  unfold localVertexDelta
  simp only [hiff_left, hiff_right]

lemma vertDelta_hole_eq_neg (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (i : Fin P.numHoles) (k : Fin (P.holes i).poly.numVertices) :
    P.vertDelta ⟨some i, k⟩ =
      -((P.holes i).toPolygonalDomain.vertDelta ((P.holes i).outerVertIdx k)) := by
  rw [simple_vertDelta_eq]
  unfold PolygonalDomain.vertDelta
  set v : P.VertIdx := ⟨some i, k⟩
  set z_v := (P.holes i).poly.toPolygon k
  have hv : P.vert v = z_v := by rw [P.vert_eq]; rfl
  have hn : P.vert (P.nextVertIdx v) =
      (P.holes i).poly.toPolygon (finRotate (P.holes i).poly.numVertices k) := by
    rw [P.nextVertIdx_eq, P.vert_eq]; rfl
  have hp : P.vert (P.prevVertIdx v) =
      (P.holes i).poly.toPolygon ((finRotate (P.holes i).poly.numVertices).symm k) := by
    dsimp only [PolygonalDomain.prevVertIdx, v]; rw [P.vert_eq]; rfl
  rw [hv, hn, hp]
  have hz_out_int : z_v ∈ P.outer.interior := by
    rw [SimplePolygonDomain.interior_eq_jordanInside]
    have hsub := (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
      (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
    exact hsub (TauCeti.subset_filledHull (by
      rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
      exact Polygon.apply_mem_boundary ℝ (P.holes i).poly.toPolygon k))
  let U_env : Set ℂ := P.outer.interior ∩ (⋃ (j : Fin P.numHoles) (_ : j ≠ i), (P.holes j).region)ᶜ
  have hU_open : IsOpen U_env := by
    refine IsOpen.inter ?_ ?_
    · rw [SimplePolygonDomain.interior_eq_jordanInside]
      exact P.outer.isJordanCurve_boundary.isOpen_jordanInside
    · refine (isClosed_iUnion_of_finite fun j ↦ ?_).isOpen_compl
      by_cases hji : j ≠ i
      · simp [hji, (P.holes j).isCompact_region.isClosed]
      · simp [hji]
  have hz_U : z_v ∈ U_env := by
    refine ⟨hz_out_int, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro j hji hj
    have hz_i : z_v ∈ (P.holes i).region := by
      rw [SimplePolygonDomain.region_eq_filledHull]
      exact TauCeti.subset_filledHull (by
        rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
        exact Polygon.apply_mem_boundary ℝ (P.holes i).poly.toPolygon k)
    exact Set.disjoint_left.mp (P.holes_disjoint j i hji) hj hz_i
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open z_v hz_U
  obtain ⟨r₂, hr₂_pos, hr₂_avoid⟩ := P.exists_ball_avoid_other_edges v (P.prevVertIdx v)
    (fun e he ↦ P.only_two_edges_at_vert v (hv ▸ he))
  set r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hseg_dicho : ∀ (sgn : ℝ), sgn = -1 ∨ sgn = 1 →
      (∀ t ∈ Set.Ioo (0 : ℝ) r, (⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) ∉ (P.holes i).boundary) →
      ((∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          (⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) ∈ P.interiorFreeSpace) ↔
        ¬ (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          (⟨z_v.re + sgn * t, z_v.im⟩ : ℂ) ∈ (P.holes i).interior)) := by
    intro sgn hsgn hnobd
    let f : ℝ → ℂ := fun t ↦ ⟨z_v.re + sgn * t, z_v.im⟩
    have hf_ball : ∀ t ∈ Set.Ioo (0 : ℝ) r, f t ∈ Metric.ball z_v r := by
      intro t ht
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (f t - z_v).re = sgn * t := by simp [f]
      have him : (f t - z_v).im = 0 := by simp [f]
      rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos ht.1]
      rcases hsgn with rfl | rfl <;> simpa using ht.2
    have hpt_iff : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        f t ∈ P.interiorFreeSpace ↔ f t ∉ (P.holes i).interior := by
      intro t ht
      have hU := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) (hf_ball t ht))
      rw [P.mem_interiorFreeSpace_iff]
      constructor
      · intro hfree hint
        exact hfree.2 i (SimplePolygonDomain.region_eq_filledHull _ ▸
          TauCeti.jordanInside_subset_filledHull _
            (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hint))
      · intro hnot_int
        refine ⟨hU.1, fun j hj ↦ ?_⟩
        by_cases hji : j = i
        · subst hji
          have hbd := hnobd t ht
          have hint : f t ∈ (P.holes j).interior := by
            rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
            exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hj, hbd⟩
          exact hnot_int hint
        · have hcompl := hU.2
          simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hcompl
          exact hcompl j hji hj
    have hpreconn : IsPreconnected (f '' Set.Ioo (0 : ℝ) r) :=
      isPreconnected_Ioo.image f (by
        have hcont : Continuous f := by
          have hf_eq : f = fun t ↦ ((z_v.re + sgn * t : ℝ) : ℂ) + (z_v.im : ℂ) * Complex.I := by
            funext t; apply Complex.ext <;> simp [f]
          rw [hf_eq]; fun_prop
        exact hcont.continuousOn)
    have hdisj_bd : Disjoint (f '' Set.Ioo (0 : ℝ) r) (P.holes i).boundary := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hbd
      exact hnobd t ht hbd
    have hside := (P.holes i).isJordanCurve_boundary.subset_jordanInside_or_jordanOutside
      hpreconn hdisj_bd
    constructor
    · rintro ⟨δ₁, hδ₁, h1⟩ ⟨δ₂, hδ₂, h2⟩
      let t₀ := min (min δ₁ δ₂) r / 2
      have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
      have hmin_pos : 0 < min (min δ₁ δ₂) r := lt_min (lt_min hδ₁ hδ₂) hr_pos
      have ht₀_lt : t₀ < min (min δ₁ δ₂) r := by dsimp only [t₀]; linarith
      have ht₀_r : t₀ < r := ht₀_lt.trans_le (min_le_right _ _)
      have ht₀_1 : t₀ < δ₁ := (ht₀_lt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
      have ht₀_2 : t₀ < δ₂ := (ht₀_lt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
      exact (hpt_iff t₀ ⟨ht₀_pos, ht₀_r⟩).mp (h1 t₀ ⟨ht₀_pos, ht₀_1⟩) (h2 t₀ ⟨ht₀_pos, ht₀_2⟩)
    · intro hnot
      rcases hside with hin | hout
      · exfalso
        apply hnot
        refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
        rw [SimplePolygonDomain.interior_eq_jordanInside]
        exact hin ⟨t, ht, rfl⟩
      · refine ⟨r, hr_pos, fun t ht ↦ (hpt_iff t ht).mpr fun hint ↦ ?_⟩
        have h1 : f t ∈ TauCeti.jordanOutside (P.holes i).boundary := hout ⟨t, ht, rfl⟩
        have h2 : f t ∈ TauCeti.jordanInside (P.holes i).boundary :=
          SimplePolygonDomain.interior_eq_jordanInside _ ▸ hint
        exact TauCeti.mem_jordanOutside_iff.mp h1 (TauCeti.jordanInside_subset_filledHull _ h2)
  classical
  change localVertexDelta z_v _ _ _ = -(localVertexDelta z_v _ _ _)
  unfold localVertexDelta
  by_cases hmin :
      z_v.re < ((P.holes i).poly.toPolygon (finRotate (P.holes i).poly.numVertices k)).re ∧
      z_v.re < ((P.holes i).poly.toPolygon ((finRotate (P.holes i).poly.numVertices).symm k)).re
  · simp only [eq_true hmin, ↓reduceIte]
    have hnobd : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        (⟨z_v.re + (-1) * t, z_v.im⟩ : ℂ) ∉ (P.holes i).boundary := by
      intro t ht hbd
      have hbdP : (⟨z_v.re + (-1) * t, z_v.im⟩ : ℂ) ∈ P.boundary := by
        rw [PolygonalDomain.boundary_eq_union]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hbd⟩)
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbdP
      obtain ⟨e, he⟩ := hbdP
      have hball : (⟨z_v.re + (-1) * t, z_v.im⟩ : ℂ) ∈ Metric.ball z_v r₂ := by
        rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hre : ((⟨z_v.re + (-1) * t, z_v.im⟩ : ℂ) - z_v).re = -t := by simp
        have him : ((⟨z_v.re + (-1) * t, z_v.im⟩ : ℂ) - z_v).im = 0 := by simp
        rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq ht.1.le]
        exact ht.2.trans_le (min_le_right _ _)
      by_cases h1 : e = v
      · subst h1
        have hle := ((P.mem_edgeSet_iff_eq_edgeY hgen v _).mp he).1.1
        rw [P.edgeXMin_eq_min, hv, hn, min_eq_left hmin.1.le] at hle
        change z_v.re ≤ z_v.re + (-1) * t at hle; linarith [ht.1]
      · by_cases h2 : e = P.prevVertIdx v
        · subst h2
          have hle := ((P.mem_edgeSet_iff_eq_edgeY hgen (P.prevVertIdx v) _).mp he).1.1
          rw [P.edgeXMin_eq_min, P.nextVertIdx_prevVertIdx, hv, hp, min_eq_right hmin.2.le] at hle
          change z_v.re ≤ z_v.re + (-1) * t at hle; linarith [ht.1]
        · exact Set.disjoint_left.mp (hr₂_avoid e h1 h2) hball he
    have hd := hseg_dicho (-1) (Or.inl rfl) hnobd
    have hrew : ∀ (U : Set ℂ),
        (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re - t, z_v.im⟩ : ℂ) ∈ U) ↔
        (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re + (-1) * t, z_v.im⟩ : ℂ) ∈ U) := by
      intro U; simp only [neg_one_mul, ← sub_eq_add_neg]
    rw [hrew P.interiorFreeSpace, hrew (P.holes i).interior, hd]
    split_ifs <;> omega
  · by_cases hmax :
        ((P.holes i).poly.toPolygon (finRotate (P.holes i).poly.numVertices k)).re < z_v.re ∧
        ((P.holes i).poly.toPolygon ((finRotate (P.holes i).poly.numVertices).symm k)).re < z_v.re
    · simp only [eq_false hmin, eq_true hmax, ↓reduceIte]
      have hnobd : ∀ t ∈ Set.Ioo (0 : ℝ) r,
          (⟨z_v.re + 1 * t, z_v.im⟩ : ℂ) ∉ (P.holes i).boundary := by
        intro t ht hbd
        have hbdP : (⟨z_v.re + 1 * t, z_v.im⟩ : ℂ) ∈ P.boundary := by
          rw [PolygonalDomain.boundary_eq_union]
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, hbd⟩)
        rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbdP
        obtain ⟨e, he⟩ := hbdP
        have hball : (⟨z_v.re + 1 * t, z_v.im⟩ : ℂ) ∈ Metric.ball z_v r₂ := by
          rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
          have hre : ((⟨z_v.re + 1 * t, z_v.im⟩ : ℂ) - z_v).re = t := by simp
          have him : ((⟨z_v.re + 1 * t, z_v.im⟩ : ℂ) - z_v).im = 0 := by simp
          rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq ht.1.le]
          exact ht.2.trans_le (min_le_right _ _)
        by_cases h1 : e = v
        · subst h1
          have hge := ((P.mem_edgeSet_iff_eq_edgeY hgen v _).mp he).1.2
          rw [P.edgeXMax_eq_max, hv, hn, max_eq_left hmax.1.le] at hge
          change z_v.re + 1 * t ≤ z_v.re at hge; linarith [ht.1]
        · by_cases h2 : e = P.prevVertIdx v
          · subst h2
            have hge := ((P.mem_edgeSet_iff_eq_edgeY hgen (P.prevVertIdx v) _).mp he).1.2
            rw [P.edgeXMax_eq_max, P.nextVertIdx_prevVertIdx, hv, hp,
              max_eq_right hmax.2.le] at hge
            change z_v.re + 1 * t ≤ z_v.re at hge; linarith [ht.1]
          · exact Set.disjoint_left.mp (hr₂_avoid e h1 h2) hball he
      have hd := hseg_dicho 1 (Or.inr rfl) hnobd
      have hrew : ∀ (U : Set ℂ),
          (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re + t, z_v.im⟩ : ℂ) ∈ U) ↔
          (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, (⟨z_v.re + 1 * t, z_v.im⟩ : ℂ) ∈ U) := by
        intro U; simp only [one_mul]
      rw [hrew P.interiorFreeSpace, hrew (P.holes i).interior, hd]
      split_ifs <;> omega
    · simp only [eq_false hmin, eq_false hmax, ↓reduceIte, neg_zero]

end LocalDelta

/-! ### 2. Event-Line Bijection and Portal-Degree Counting -/

section EventSweep

/-- Bijection between sorted event indices `Fin P.xCoords.card` and vertices `P.VertIdx`. -/
noncomputable def eventVertEquiv (P : PolygonalDomain) (hgen : P.HasGenericVertices) :
    Fin P.xCoords.card ≃ P.VertIdx := by
  classical
  have hto : ∀ r : Fin P.xCoords.card, ∃ v : P.VertIdx, (P.vert v).re = P.sortedX r :=
    fun r ↦ (P.mem_xCoords_iff (P.sortedX r)).mp (P.sortedX_mem_xCoords r)
  have hinv : ∀ v : P.VertIdx, ∃ r : Fin P.xCoords.card, P.sortedX r = (P.vert v).re := by
    intro v
    have hm : (P.vert v).re ∈ Set.range P.sortedX := by
      rw [P.range_sortedX]; exact (P.mem_xCoords_iff (P.vert v).re).mpr ⟨v, rfl⟩
    exact hm
  exact
    { toFun := fun r ↦ (hto r).choose
      invFun := fun v ↦ (hinv v).choose
      left_inv := fun r ↦ P.sortedX.injective ((hinv _).choose_spec.trans (hto r).choose_spec)
      right_inv := fun v ↦
        hgen.injective_vert_re ((hto _).choose_spec.trans (hinv v).choose_spec) }

lemma vert_re_eventVertEquiv (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (r : Fin P.xCoords.card) : (P.vert (eventVertEquiv P hgen r)).re = P.sortedX r := by
  classical
  unfold eventVertEquiv
  exact (Exists.choose_spec (p := fun v : P.VertIdx ↦ (P.vert v).re = P.sortedX r) _)

/-- Finset of active trapezoids in vertical slab `s`. -/
noncomputable def slabTraps (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) : Finset (P.ActiveTrap hgen) := by
  classical
  exact Finset.univ.filter fun τ ↦ τ.1.1 = s

/-- Finset of right-adjacent active trapezoids of `τ`. -/
noncomputable def rightNbrs (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : Finset (P.ActiveTrap hgen) := by
  classical
  exact Finset.univ.filter fun τ₂ ↦ P.trapRightAdj hgen τ τ₂

/-- Finset of left-adjacent active trapezoids of `τ`. -/
noncomputable def leftNbrs (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : Finset (P.ActiveTrap hgen) := by
  classical
  exact Finset.univ.filter fun τ₁ ↦ P.trapRightAdj hgen τ₁ τ

/-- Degree excess at event line `r`:
`∑_{τ₁ ∈ s_{r-1}} (rdeg τ₁ - 1) + ∑_{τ₂ ∈ s_r} (ldeg τ₂ - 1)`. -/
noncomputable def eventDegExcess (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (r : Fin P.xCoords.card) : ℤ :=
  (if hL : 0 < r.1 then
    ∑ τ₁ ∈ slabTraps P hgen ⟨r.1 - 1, by have := r.2; have := P.numSlabs_eq; omega⟩,
      (((rightNbrs P hgen τ₁).card : ℤ) - 1)
  else 0) +
  (if hR : r.1 < P.numSlabs then
    ∑ τ₂ ∈ slabTraps P hgen ⟨r.1, hR⟩, (((leftNbrs P hgen τ₂).card : ℤ) - 1)
  else 0)

theorem mem_slabTraps_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (s : Fin P.numSlabs) (τ : P.ActiveTrap hgen) :
    τ ∈ slabTraps P hgen s ↔ τ.1.1 = s := by
  classical
  simp [slabTraps]

theorem mem_rightNbrs_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) :
    τ₂ ∈ rightNbrs P hgen τ₁ ↔ P.trapRightAdj hgen τ₁ τ₂ := by
  classical
  simp [rightNbrs]

theorem mem_leftNbrs_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ₁ τ₂ : P.ActiveTrap hgen) :
    τ₁ ∈ leftNbrs P hgen τ₂ ↔ P.trapRightAdj hgen τ₁ τ₂ := by
  classical
  simp [leftNbrs]

theorem eventDegExcess_eq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (r : Fin P.xCoords.card) :
    eventDegExcess P hgen r =
      (if hL : 0 < r.1 then
        ∑ τ₁ ∈ slabTraps P hgen ⟨r.1 - 1, by have := r.2; have := P.numSlabs_eq; omega⟩,
          (((rightNbrs P hgen τ₁).card : ℤ) - 1)
      else 0) +
      (if hR : r.1 < P.numSlabs then
        ∑ τ₂ ∈ slabTraps P hgen ⟨r.1, hR⟩, (((leftNbrs P hgen τ₂).card : ℤ) - 1)
      else 0) := by rfl

/-- Sum of `eventDegExcess` over all event lines equals `2 |E| - 2 |V|`. -/
lemma sum_eventDegExcess_eq (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    [Fintype (P.ActiveTrap hgen)] [Fintype (P.trapGraph hgen).edgeSet] :
    ∑ r : Fin P.xCoords.card, eventDegExcess P hgen r =
      2 * ((P.trapGraph hgen).edgeFinset.card : ℤ) -
        2 * (Fintype.card (P.ActiveTrap hgen) : ℤ) := by
  classical
  have hns : P.xCoords.card = P.numSlabs + 1 := by
    have h1 := P.numSlabs_eq; have h2 := P.three_le_card_xCoords hgen; omega
  let Rpairs : Finset (P.ActiveTrap hgen × P.ActiveTrap hgen) :=
    Finset.univ.filter fun ab ↦ P.trapRightAdj hgen ab.1 ab.2
  have hex_pair : ∀ e ∈ (P.trapGraph hgen).edgeFinset,
      ∃ ab ∈ Rpairs, s(ab.1, ab.2) = e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (P.trapGraph hgen).Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rcases (P.trapGraph_adj_iff hgen u v).mp hadj with hr | hl
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, Sym2.eq_swap⟩
  have hcard_E : (P.trapGraph hgen).edgeFinset.card = Rpairs.card := by
    refine Finset.card_bij (fun e he ↦ (hex_pair e he).choose)
      (fun e he ↦ (hex_pair e he).choose_spec.1)
      (fun e₁ he₁ e₂ he₂ hEq ↦ by
        have h1 := (hex_pair e₁ he₁).choose_spec.2
        have h2 := (hex_pair e₂ he₂).choose_spec.2
        rw [← h1, ← h2, hEq])
      (fun ab hab ↦ by
        have hadj : (P.trapGraph hgen).Adj ab.1 ab.2 :=
          (P.trapGraph_adj_iff hgen ab.1 ab.2).mpr (Or.inl (Finset.mem_filter.mp hab).2)
        have he_mem : s(ab.1, ab.2) ∈ (P.trapGraph hgen).edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr hadj
        refine ⟨s(ab.1, ab.2), he_mem, ?_⟩
        have hspec := (hex_pair s(ab.1, ab.2) he_mem).choose_spec
        have h1 := ((P.trapRightAdj_iff hgen _ _).mp (Finset.mem_filter.mp hab).2).1
        have h2 := ((P.trapRightAdj_iff hgen _ _).mp (Finset.mem_filter.mp hspec.1).2).1
        rcases Sym2.eq_iff.mp hspec.2 with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact Prod.ext he1 he2
        · exfalso; rw [he1, he2] at h2; omega)
  have hR_eq_right : Rpairs.card = ∑ τ : P.ActiveTrap hgen, (rightNbrs P hgen τ).card := by
    have hbij : Rpairs =
        Finset.univ.biUnion (fun τ₁ ↦ (rightNbrs P hgen τ₁).image (fun τ₂ ↦ (τ₁, τ₂))) := by
      ext ⟨u, v⟩
      simp [Rpairs, rightNbrs]
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  have hR_eq_left : Rpairs.card = ∑ τ : P.ActiveTrap hgen, (leftNbrs P hgen τ).card := by
    have hbij : Rpairs =
        Finset.univ.biUnion (fun τ₂ ↦ (leftNbrs P hgen τ₂).image (fun τ₁ ↦ (τ₁, τ₂))) := by
      ext ⟨u, v⟩
      simp only [Rpairs, leftNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨v, u, h, rfl, rfl⟩
      · rintro ⟨_, _, h, rfl, rfl⟩; exact h
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
  have hsum_L : ∑ r : Fin P.xCoords.card,
      (if hL : 0 < r.1 then
        ∑ τ₁ ∈ slabTraps P hgen ⟨r.1 - 1, by have := r.2; have := P.numSlabs_eq; omega⟩,
          (((rightNbrs P hgen τ₁).card : ℤ) - 1)
      else 0) =
      ∑ s : Fin P.numSlabs,
        ∑ τ₁ ∈ slabTraps P hgen s, (((rightNbrs P hgen τ₁).card : ℤ) - 1) := by
    refine Finset.sum_bij_ne_zero (fun r _ hnz ↦ ⟨r.1 - 1, by
        have hpos : 0 < r.1 := by
          by_contra h0; simp only [h0, ↓reduceDIte] at hnz; exact hnz rfl
        have := r.2; have := P.numSlabs_eq; omega⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun r₁ _ h1 r₂ _ h2 hEq ↦ by
        have hp1 : 0 < r₁.1 := by by_contra h0; simp only [h0, ↓reduceDIte] at h1; exact h1 rfl
        have hp2 : 0 < r₂.1 := by by_contra h0; simp only [h0, ↓reduceDIte] at h2; exact h2 rfl
        have := congrArg Fin.val hEq; dsimp only at this; exact Fin.ext (by omega))
      (fun s _ hnz ↦ ⟨⟨s.1 + 1, by have := s.2; omega⟩, Finset.mem_univ _, by
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; exact hnz,
        Fin.ext (by dsimp only; omega)⟩)
      (fun r _ hnz ↦ by
        have hp : 0 < r.1 := by by_contra h0; simp only [h0, ↓reduceDIte] at hnz; exact hnz rfl
        simp only [hp, ↓reduceDIte])
  have hsum_R : ∑ r : Fin P.xCoords.card,
      (if hR : r.1 < P.numSlabs then
        ∑ τ₂ ∈ slabTraps P hgen ⟨r.1, hR⟩, (((leftNbrs P hgen τ₂).card : ℤ) - 1)
      else 0) =
      ∑ s : Fin P.numSlabs,
        ∑ τ₂ ∈ slabTraps P hgen s, (((leftNbrs P hgen τ₂).card : ℤ) - 1) := by
    refine Finset.sum_bij_ne_zero (fun r _ hnz ↦ ⟨r.1, by
        by_contra hge; simp only [hge, ↓reduceDIte] at hnz; exact hnz rfl⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun r₁ _ _ r₂ _ _ hEq ↦ Fin.ext (by have := congrArg Fin.val hEq; simpa using this))
      (fun s _ hnz ↦ ⟨⟨s.1, by have := s.2; omega⟩, Finset.mem_univ _, by
        simp only [s.2, ↓reduceDIte]; exact hnz, Fin.ext rfl⟩)
      (fun r _ hnz ↦ by
        have hr : r.1 < P.numSlabs := by
          by_contra hge; simp only [hge, ↓reduceDIte] at hnz; exact hnz rfl
        simp only [hr, ↓reduceDIte])
  have hpart : ∀ f : P.ActiveTrap hgen → ℤ,
      ∑ s : Fin P.numSlabs, ∑ τ ∈ slabTraps P hgen s, f τ = ∑ τ : P.ActiveTrap hgen, f τ := by
    intro f
    rw [← Finset.sum_biUnion]
    · congr 1; ext τ; simp [slabTraps]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro τ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsplit : ∑ r : Fin P.xCoords.card, eventDegExcess P hgen r =
      (∑ τ : P.ActiveTrap hgen, (((rightNbrs P hgen τ).card : ℤ) - 1)) +
      (∑ τ : P.ActiveTrap hgen, (((leftNbrs P hgen τ).card : ℤ) - 1)) := by
    unfold eventDegExcess
    rw [Finset.sum_add_distrib, hsum_L, hsum_R, hpart, hpart]
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h1 : (∑ τ : P.ActiveTrap hgen, ((rightNbrs P hgen τ).card : ℤ)) =
      ((P.trapGraph hgen).edgeFinset.card : ℤ) := by
    rw [hcard_E, hR_eq_right]; push_cast; rfl
  have h2 : (∑ τ : P.ActiveTrap hgen, ((leftNbrs P hgen τ).card : ℤ)) =
      ((P.trapGraph hgen).edgeFinset.card : ℤ) := by
    rw [hcard_E, hR_eq_left]; push_cast; rfl
  omega

/-- Auxiliary: an edge crossing slab `s` meets `x = P.slabRight s` at `(P.vert v).im` iff it is
one of the two edges incident to `v` (where `(P.vert v).re = P.slabRight s`). -/
lemma edgeY_eq_vert_im_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {s : Fin P.numSlabs} {e : P.VertIdx} (he : e ∈ P.slabEdges s)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (P.slabLeft s) (P.slabRight s))
    {v : P.VertIdx} (hv_re : (P.vert v).re = x₀) :
    P.edgeY e x₀ = (P.vert v).im ↔ e = v ∨ e = P.prevVertIdx v := by
  constructor
  · intro hy
    have hmem : P.vert v ∈ P.edgeSet e :=
      P.mem_edgeSet_of_slabEdge hgen he (hv_re ▸ hx₀.1) (hv_re ▸ hx₀.2) (hv_re ▸ hy.symm)
    exact P.only_two_edges_at_vert v hmem
  · rintro (rfl | rfl)
    · rw [← hv_re]; exact (P.edgeY_at_vert_eq hgen e).1
    · rw [← hv_re]; exact (P.edgeY_at_vert_eq hgen v).2

/-- Any boundary point `⟨x₀, y⟩` with `x₀ = (P.vert v).re` and `y ≠ (P.vert v).im` lies on an edge
crossing both adjacent slabs `sL` and `sR` (`sL.1 + 1 = sR.1`, `x₀ = P.slabRight sL`). -/
private lemma edge_through_cut_ne_vert_mem_both (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL sR : Fin P.numSlabs} (hsucc : sL.1 + 1 = sR.1)
    {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    {y : ℝ} (hy_ne : y ≠ (P.vert v).im)
    {e : P.VertIdx} (he : (⟨P.slabRight sL, y⟩ : ℂ) ∈ P.edgeSet e) :
    e ∈ P.slabEdges sL ∧ e ∈ P.slabEdges sR := by
  have hx₀_L : P.slabRight sL = P.slabLeft sR := P.slabRight_eq_slabLeft_succ hsucc
  have hm := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp he).1
  have hne_min : P.edgeXMin e ≠ P.slabRight sL := by
    intro hmin
    have hre : (P.vert e).re = P.slabRight sL ∨ (P.vert (P.nextVertIdx e)).re = P.slabRight sL := by
      rw [P.edgeXMin_eq_min] at hmin
      rcases min_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with h | h
      · left; linarith
      · right; linarith
    have hv_on : P.vert v ∈ P.edgeSet e := by
      rcases hre with h | h
      · have hev : e = v := hgen.injective_vert_re (h.trans hv_re.symm)
        rw [hev]; exact P.vert_mem_edgeSet v
      · have hev : P.nextVertIdx e = v := hgen.injective_vert_re (h.trans hv_re.symm)
        rw [← hev]; exact P.nextVert_mem_edgeSet e
    have hy1 := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp he).2
    have hy2 := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp hv_on).2
    rw [hv_re] at hy2
    exact hy_ne (hy1.trans hy2.symm)
  have hne_max : P.edgeXMax e ≠ P.slabRight sL := by
    intro hmax
    have hre : (P.vert e).re = P.slabRight sL ∨ (P.vert (P.nextVertIdx e)).re = P.slabRight sL := by
      rw [P.edgeXMax_eq_max] at hmax
      rcases max_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with h | h
      · left; linarith
      · right; linarith
    have hv_on : P.vert v ∈ P.edgeSet e := by
      rcases hre with h | h
      · have hev : e = v := hgen.injective_vert_re (h.trans hv_re.symm)
        rw [hev]; exact P.vert_mem_edgeSet v
      · have hev : P.nextVertIdx e = v := hgen.injective_vert_re (h.trans hv_re.symm)
        rw [← hev]; exact P.nextVert_mem_edgeSet e
    have hy1 := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp he).2
    have hy2 := ((P.mem_edgeSet_iff_eq_edgeY hgen e _).mp hv_on).2
    rw [hv_re] at hy2
    exact hy_ne (hy1.trans hy2.symm)
  have hlt_min : P.edgeXMin e < P.slabRight sL := lt_of_le_of_ne hm.1 hne_min
  have hlt_max : P.slabRight sL < P.edgeXMax e := lt_of_le_of_ne hm.2 hne_max.symm
  -- Since `edgeXMin e ∈ xCoords` and `< sortedX (sL + 1)`, `edgeXMin e ≤ slabLeft sL`.
  have hmin_le : P.edgeXMin e ≤ P.slabLeft sL := by
    obtain ⟨k, hk⟩ : P.edgeXMin e ∈ Set.range P.sortedX := by
      rw [P.range_sortedX]; exact P.edgeXMin_mem_xCoords e
    have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
    have hs0 : sL.1 < P.xCoords.card := by omega
    rw [← hk, P.slabRight_eq_sortedX sL hs1] at hlt_min
    have hkl : k.1 < sL.1 + 1 := P.sortedX.lt_iff_lt.mp hlt_min
    rw [← hk, P.slabLeft_eq_sortedX sL hs0]
    exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
  have hmax_ge : P.slabRight sR ≤ P.edgeXMax e := by
    obtain ⟨k, hk⟩ : P.edgeXMax e ∈ Set.range P.sortedX := by
      rw [P.range_sortedX]; exact P.edgeXMax_mem_xCoords e
    have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
    have hs2 : sR.1 + 1 < P.xCoords.card := by have := sR.2; have := P.numSlabs_eq; omega
    rw [← hk, P.slabRight_eq_sortedX sL hs1] at hlt_max
    have hkl : sL.1 + 1 < k.1 := P.sortedX.lt_iff_lt.mp hlt_max
    rw [← hk, P.slabRight_eq_sortedX sR hs2]
    exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
  exact ⟨(P.mem_slabEdges_iff sL e).mpr ((P.edgeCrossesSlab_iff sL e).mpr ⟨hmin_le, hlt_max.le⟩),
    (P.mem_slabEdges_iff sR e).mpr ((P.edgeCrossesSlab_iff sR e).mpr ⟨hx₀_L ▸ hlt_min.le, hmax_ge⟩)⟩

private lemma Ioo_inter_nonempty_of_max_lt_min {a b c d : ℝ} (h : max a b < min c d) :
    (Set.Ioo a c ∩ Set.Ioo b d).Nonempty := by
  refine ⟨(max a b + min c d) / 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [le_max_left a b, le_max_right a b, min_le_left c d, min_le_right c d]

lemma PolygonalDomain.vert_re_ne_next (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (v : P.VertIdx) : (P.vert v).re ≠ (P.vert (P.nextVertIdx v)).re := fun h ↦ by
  have h1 := congrArg P.vert (hgen.injective_vert_re h)
  rw [P.vert_eq, P.vert_eq, P.nextVertIdx_eq] at h1
  exact (P.compPoly v.1).poly.isSimple.hasNondegenerateEdges v.2 h1

/-- Key connectedness helper: if an open interval `I = (a, b)` is covered by a finite family of
pairwise disjoint open intervals `J i` (`i ∈ F`), each meeting `I`, then `F.card = 1`. -/
private lemma card_eq_one_of_Ioo_cover {α : Type*} {a b : ℝ} (hab : a < b)
    (F : Finset α) (J : α → Set ℝ)
    (hJ_open : ∀ i ∈ F, IsOpen (J i))
    (hJ_disj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (J i) (J j))
    (hJ_ne : ∀ i ∈ F, (Set.Ioo a b ∩ J i).Nonempty)
    (hcov : Set.Ioo a b ⊆ ⋃ i ∈ F, J i) :
    F.card = 1 := by
  classical
  have hI_ne : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by linarith, by linarith⟩
  obtain ⟨y0, hy0⟩ := hI_ne
  obtain ⟨i0, hi0F, hy0J⟩ := Set.mem_iUnion₂.mp (hcov hy0)
  have hF_eq : F = {i0} := by
    ext i
    simp only [Finset.mem_singleton]
    constructor
    · intro hiF
      by_contra hne
      let U : Set ℝ := J i0
      let V : Set ℝ := ⋃ j ∈ F.erase i0, J j
      have hU_open : IsOpen U := hJ_open i0 hi0F
      have hV_open : IsOpen V := isOpen_biUnion fun j hj ↦ hJ_open j (Finset.mem_of_mem_erase hj)
      have hUV_cov : Set.Ioo a b ⊆ U ∪ V := by
        intro y hy
        obtain ⟨j, hjF, hyJ⟩ := Set.mem_iUnion₂.mp (hcov hy)
        by_cases hj0 : j = i0
        · subst hj0; exact Or.inl hyJ
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj0, hjF⟩, hyJ⟩)
      have hU_ne : (Set.Ioo a b ∩ U).Nonempty := ⟨y0, hy0, hy0J⟩
      have hV_ne : (Set.Ioo a b ∩ V).Nonempty := by
        obtain ⟨yi, hyi_I, hyi_J⟩ := hJ_ne i hiF
        exact ⟨yi, hyi_I, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, hiF⟩, hyi_J⟩⟩
      obtain ⟨w, -, hwU, hwV⟩ := isPreconnected_Ioo U V hU_open hV_open hUV_cov hU_ne hV_ne
      obtain ⟨j, hj_er, hwJ⟩ := Set.mem_iUnion₂.mp hwV
      exact Set.disjoint_left.mp
        (hJ_disj i0 hi0F j (Finset.mem_of_mem_erase hj_er) (Finset.ne_of_mem_erase hj_er).symm)
        hwU hwJ
    · rintro rfl; exact hi0F
  rw [hF_eq, Finset.card_singleton]

/-- Every point `⟨x₀, y⟩` with `y ∈ (yBotRight τ₁, yTopRight τ₁)` and `y ≠ (P.vert v).im` lies in
`P.openPortal hgen τ₁ τ₂` for some `τ₂ ∈ rightNbrs P hgen τ₁`. -/
private lemma isClosed_boundary (P : PolygonalDomain) : IsClosed P.boundary :=
  P.boundary_eq_iUnion_edgeSet ▸ isClosed_iUnion_of_finite P.isClosed_edgeSet

lemma mem_rightNbr_openPortal_of_Ioo (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL sR : Fin P.numSlabs} (hsucc : sL.1 + 1 = sR.1)
    {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    {τ₁ : P.ActiveTrap hgen} (hτ₁ : τ₁.1.1 = sL)
    {y : ℝ} (hy_lo : P.yBotRight hgen τ₁ < y) (hy_hi : y < P.yTopRight hgen τ₁)
    (hy_ne : y ≠ (P.vert v).im) :
    ∃ τ₂ ∈ rightNbrs P hgen τ₁,
      P.yBotLeft hgen τ₂ < y ∧ y < P.yTopLeft hgen τ₂ := by
  classical
  set x₀ := P.slabRight sL
  let z : ℂ := ⟨x₀, y⟩
  have hz_not_bd : z ∉ P.boundary := by
    intro hbd
    rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
    obtain ⟨e, he⟩ := hbd
    have heL := (edge_through_cut_ne_vert_mem_both P hgen hsucc hv_re hy_ne he).1
    obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen sL heL
    have hy_eq : y = P.edgeY (P.slabEdge hgen sL k) x₀ :=
      ((P.mem_edgeSet_iff_eq_edgeY hgen _ z).mp he).2
    have hbot : P.yBotRight hgen τ₁ =
        P.edgeY (P.slabEdge hgen sL ⟨τ₁.1.2.1, by rw [← hτ₁]; have := τ₁.1.2.2; omega⟩) x₀ := by
      rw [P.yBotRight_eq, P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
      subst hτ₁; rfl
    have htop : P.yTopRight hgen τ₁ =
        P.edgeY (P.slabEdge hgen sL ⟨τ₁.1.2.1 + 1, by rw [← hτ₁]; have := τ₁.1.2.2; omega⟩) x₀ := by
      rw [P.yTopRight_eq, P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
      subst hτ₁; rfl
    by_cases hkj : k.1 ≤ τ₁.1.2.1
    · have hle := P.slabEdge_mono_Icc hgen sL (j₁ := k)
        (j₂ := ⟨τ₁.1.2.1, by rw [← hτ₁]; have := τ₁.1.2.2; omega⟩)
        (Fin.mk_le_mk.mpr hkj) (P.slabLeft_lt_slabRight sL).le le_rfl
      linarith
    · have hge := P.slabEdge_mono_Icc hgen sL
        (j₁ := ⟨τ₁.1.2.1 + 1, by rw [← hτ₁]; have := τ₁.1.2.2; omega⟩) (j₂ := k)
        (Fin.mk_le_mk.mpr (by omega)) (P.slabLeft_lt_slabRight sL).le le_rfl
      linarith
  -- A tiny horizontal segment `[⟨x₀ - δ, y⟩, z]` lies inside `P.interiorFreeSpace`.
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isClosed_boundary P).isOpen_compl z hz_not_bd
  have ho_b : IsOpen {x : ℝ | P.edgeY (P.botEdge hgen τ₁) x < y} :=
    isOpen_lt (P.continuous_edgeY _) continuous_const
  have ho_t : IsOpen {x : ℝ | y < P.edgeY (P.topEdge hgen τ₁) x} :=
    isOpen_lt continuous_const (P.continuous_edgeY _)
  have hmem_bt : x₀ ∈ {x : ℝ | P.edgeY (P.botEdge hgen τ₁) x < y} ∩
      {x : ℝ | y < P.edgeY (P.topEdge hgen τ₁) x} := by
    refine ⟨?_, ?_⟩
    · change P.edgeY (P.botEdge hgen τ₁) x₀ < y
      dsimp only [x₀]; rw [← hτ₁]; exact P.yBotRight_eq hgen τ₁ ▸ hy_lo
    · change y < P.edgeY (P.topEdge hgen τ₁) x₀
      dsimp only [x₀]; rw [← hτ₁]; exact P.yTopRight_eq hgen τ₁ ▸ hy_hi
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp (ho_b.inter ho_t) x₀ hmem_bt
  let δ := min (min (δ₁ / 2) (r / 2)) ((P.slabRight sL - P.slabLeft sL) / 2)
  have hδ_pos : 0 < δ := by
    have hsr := P.slabLeft_lt_slabRight sL; dsimp only [δ]; positivity
  let wL : ℂ := ⟨x₀ - δ, y⟩
  have hwL_open : wL ∈ P.openTrap hgen τ₁ := by
    have hdist : dist (x₀ - δ) x₀ < δ₁ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hbt := hsub₁ hdist
    have hδ_s : δ < P.slabRight sL - P.slabLeft sL :=
      (min_le_right _ _).trans_lt (by linarith [P.slabLeft_lt_slabRight sL])
    exact (P.mem_openTrap_iff hgen τ₁ wL).mpr
      ⟨by rw [hτ₁]; change P.slabLeft sL < x₀ - δ; linarith,
       by rw [hτ₁]; change x₀ - δ < x₀; linarith,
       hbt.1, hbt.2⟩
  let seg : Set ℂ := {w : ℂ | w.im = y ∧ x₀ - δ ≤ w.re ∧ w.re ≤ x₀}
  have hseg_conv : Convex ℝ seg := by
    intro a ha b hb s₁ s₂ hs₁ hs₂ hs12
    have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
    have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
    refine ⟨by rw [him, ha.1, hb.1, ← add_mul, hs12, one_mul], ?_, ?_⟩
    · rw [hre]
      have h1 := mul_le_mul_of_nonneg_left ha.2.1 hs₁
      have h2 := mul_le_mul_of_nonneg_left hb.2.1 hs₂
      have h3 : s₁ * (x₀ - δ) + s₂ * (x₀ - δ) = x₀ - δ := by rw [← add_mul, hs12, one_mul]
      linarith
    · rw [hre]
      have h1 := mul_le_mul_of_nonneg_left ha.2.2 hs₁
      have h2 := mul_le_mul_of_nonneg_left hb.2.2 hs₂
      have h3 : s₁ * x₀ + s₂ * x₀ = x₀ := by rw [← add_mul, hs12, one_mul]
      linarith
  have hseg_disj : Disjoint seg P.boundary := by
    rw [Set.disjoint_left]
    intro w hw hbd
    have hball : w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (w - z).re = w.re - x₀ := rfl
      have him : (w - z).im = 0 := by simp [z, hw.1]
      rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs, abs_lt]
      have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
      constructor <;> linarith [hw.2.1, hw.2.2]
    exact hr_sub hball hbd
  have hz_int : z ∈ P.interiorFreeSpace :=
    P.subset_interiorFreeSpace_of_preconnected_disjoint hseg_conv.isPreconnected hseg_disj
      (show wL ∈ seg from ⟨rfl, le_rfl, by linarith⟩)
      (P.openTrap_subset_interiorFreeSpace hgen τ₁ hwL_open)
      ⟨rfl, by linarith, le_rfl⟩
  rcases P.mem_openTrap_or_openPortal_of_mem_interiorFreeSpace hgen hz_int with
    ⟨σ, hσ⟩ | ⟨u, w, huw, hp⟩
  · exfalso
    have hσ' := (P.mem_openTrap_iff hgen σ z).mp hσ
    exact P.notMem_xCoords_of_mem_slab σ.1.1 hσ'.1 hσ'.2.1 (P.slabRight_mem_xCoords sL)
  · have hp' := (P.mem_openPortal_iff hgen u w z).mp hp
    have hu_s : u.1.1 = sL := by
      have hre : P.slabRight u.1.1 = P.slabRight sL := hp'.1.symm
      have hu1 : u.1.1.1 + 1 < P.xCoords.card := by have := u.1.1.2; have := P.numSlabs_eq; omega
      have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      rw [P.slabRight_eq_sortedX u.1.1 hu1, P.slabRight_eq_sortedX sL hs1] at hre
      have := congrArg Fin.val (P.sortedX.injective hre)
      exact Fin.ext (by dsimp only at this; omega)
    have hu_eq : u = τ₁ := by
      have hu_lt : P.yBotRight hgen u < y ∧ y < P.yTopRight hgen u :=
        ⟨(le_max_left _ _).trans_lt hp'.2.1, hp'.2.2.trans_le (min_le_left _ _)⟩
      by_contra hne
      have hj_ne : u.1.2.1 ≠ τ₁.1.2.1 := fun hj ↦ hne (by
        rcases u with ⟨⟨su, ju⟩, hu⟩; rcases τ₁ with ⟨⟨s1, j1⟩, h1⟩
        dsimp only at hu_s hτ₁ hj
        have hss : su = s1 := hu_s.trans hτ₁.symm
        subst hss; have : ju = j1 := Fin.ext hj; subst this; rfl)
      rcases u with ⟨⟨su, ju⟩, hu⟩; rcases τ₁ with ⟨⟨s1, j1⟩, h1⟩
      dsimp only at hu_s hτ₁ hj_ne
      have hss : su = s1 := hu_s.trans hτ₁.symm
      subst hss
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hle : P.yTopRight hgen ⟨⟨su, ju⟩, hu⟩ ≤ P.yBotRight hgen ⟨⟨su, j1⟩, h1⟩ := by
          rw [P.yTopRight_eq, P.yBotRight_eq,
            P.topEdge_eq_slabEdge hgen ⟨⟨su, ju⟩, hu⟩ (by have := ju.2; omega),
            P.botEdge_eq_slabEdge hgen ⟨⟨su, j1⟩, h1⟩ (by have := j1.2; omega)]
          exact P.slabEdge_mono_Icc hgen su (Fin.mk_le_mk.mpr (by dsimp only; omega))
            (P.slabLeft_lt_slabRight su).le le_rfl
        linarith
      · have hle : P.yTopRight hgen ⟨⟨su, j1⟩, h1⟩ ≤ P.yBotRight hgen ⟨⟨su, ju⟩, hu⟩ := by
          rw [P.yTopRight_eq, P.yBotRight_eq,
            P.topEdge_eq_slabEdge hgen ⟨⟨su, j1⟩, h1⟩ (by have := j1.2; omega),
            P.botEdge_eq_slabEdge hgen ⟨⟨su, ju⟩, hu⟩ (by have := ju.2; omega)]
          exact P.slabEdge_mono_Icc hgen su (Fin.mk_le_mk.mpr (by dsimp only; omega))
            (P.slabLeft_lt_slabRight su).le le_rfl
        linarith
    subst hu_eq
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩,
      (le_max_right _ _).trans_lt hp'.2.1, hp'.2.2.trans_le (min_le_right _ _)⟩

/-- Mirror of `mem_rightNbr_openPortal_of_Ioo` for left neighbors across `x = P.slabLeft sR`. -/
lemma mem_leftNbr_openPortal_of_Ioo (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL sR : Fin P.numSlabs} (hsucc : sL.1 + 1 = sR.1)
    {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    {τ₂ : P.ActiveTrap hgen} (hτ₂ : τ₂.1.1 = sR)
    {y : ℝ} (hy_lo : P.yBotLeft hgen τ₂ < y) (hy_hi : y < P.yTopLeft hgen τ₂)
    (hy_ne : y ≠ (P.vert v).im) :
    ∃ τ₁ ∈ leftNbrs P hgen τ₂,
      P.yBotRight hgen τ₁ < y ∧ y < P.yTopRight hgen τ₁ := by
  classical
  set x₀ := P.slabRight sL
  have hx₀_L : x₀ = P.slabLeft sR := P.slabRight_eq_slabLeft_succ hsucc
  let z : ℂ := ⟨x₀, y⟩
  have hz_not_bd : z ∉ P.boundary := by
    intro hbd
    rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
    obtain ⟨e, he⟩ := hbd
    have heR := (edge_through_cut_ne_vert_mem_both P hgen hsucc hv_re hy_ne he).2
    obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen sR heR
    have hy_eq : y = P.edgeY (P.slabEdge hgen sR k) x₀ :=
      ((P.mem_edgeSet_iff_eq_edgeY hgen _ z).mp he).2
    have hbot : P.yBotLeft hgen τ₂ =
        P.edgeY (P.slabEdge hgen sR ⟨τ₂.1.2.1, by rw [← hτ₂]; have := τ₂.1.2.2; omega⟩) x₀ := by
      rw [P.yBotLeft_eq, P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega), hx₀_L]
      subst hτ₂; rfl
    have htop : P.yTopLeft hgen τ₂ =
        P.edgeY (P.slabEdge hgen sR ⟨τ₂.1.2.1 + 1, by rw [← hτ₂]; have := τ₂.1.2.2; omega⟩) x₀ := by
      rw [P.yTopLeft_eq, P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega), hx₀_L]
      subst hτ₂; rfl
    by_cases hkj : k.1 ≤ τ₂.1.2.1
    · have hle := P.slabEdge_mono_Icc hgen sR (j₁ := k)
        (j₂ := ⟨τ₂.1.2.1, by rw [← hτ₂]; have := τ₂.1.2.2; omega⟩)
        (Fin.mk_le_mk.mpr hkj) (hx₀_L ▸ le_rfl) (hx₀_L ▸ (P.slabLeft_lt_slabRight sR).le)
      linarith
    · have hge := P.slabEdge_mono_Icc hgen sR
        (j₁ := ⟨τ₂.1.2.1 + 1, by rw [← hτ₂]; have := τ₂.1.2.2; omega⟩) (j₂ := k)
        (Fin.mk_le_mk.mpr (by omega)) (hx₀_L ▸ le_rfl) (hx₀_L ▸ (P.slabLeft_lt_slabRight sR).le)
      linarith
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isClosed_boundary P).isOpen_compl z hz_not_bd
  have ho_b : IsOpen {x : ℝ | P.edgeY (P.botEdge hgen τ₂) x < y} :=
    isOpen_lt (P.continuous_edgeY _) continuous_const
  have ho_t : IsOpen {x : ℝ | y < P.edgeY (P.topEdge hgen τ₂) x} :=
    isOpen_lt continuous_const (P.continuous_edgeY _)
  have hmem_bt : x₀ ∈ {x : ℝ | P.edgeY (P.botEdge hgen τ₂) x < y} ∩
      {x : ℝ | y < P.edgeY (P.topEdge hgen τ₂) x} := by
    refine ⟨?_, ?_⟩
    · change P.edgeY (P.botEdge hgen τ₂) x₀ < y
      rw [hx₀_L, ← hτ₂]; exact P.yBotLeft_eq hgen τ₂ ▸ hy_lo
    · change y < P.edgeY (P.topEdge hgen τ₂) x₀
      rw [hx₀_L, ← hτ₂]; exact P.yTopLeft_eq hgen τ₂ ▸ hy_hi
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp (ho_b.inter ho_t) x₀ hmem_bt
  let δ := min (min (δ₁ / 2) (r / 2)) ((P.slabRight sR - P.slabLeft sR) / 2)
  have hδ_pos : 0 < δ := by
    have hsr := P.slabLeft_lt_slabRight sR; dsimp only [δ]; positivity
  let wR : ℂ := ⟨x₀ + δ, y⟩
  have hwR_open : wR ∈ P.openTrap hgen τ₂ := by
    have hdist : dist (x₀ + δ) x₀ < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hbt := hsub₁ hdist
    have hδ_s : δ < P.slabRight sR - P.slabLeft sR :=
      (min_le_right _ _).trans_lt (by linarith [P.slabLeft_lt_slabRight sR])
    exact (P.mem_openTrap_iff hgen τ₂ wR).mpr
      ⟨by rw [hτ₂]; change P.slabLeft sR < x₀ + δ; linarith,
       by rw [hτ₂]; change x₀ + δ < P.slabRight sR; linarith,
       hbt.1, hbt.2⟩
  let seg : Set ℂ := {w : ℂ | w.im = y ∧ x₀ ≤ w.re ∧ w.re ≤ x₀ + δ}
  have hseg_conv : Convex ℝ seg := by
    intro a ha b hb s₁ s₂ hs₁ hs₂ hs12
    have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
    have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
    refine ⟨by rw [him, ha.1, hb.1, ← add_mul, hs12, one_mul], ?_, ?_⟩
    · rw [hre]
      have h1 := mul_le_mul_of_nonneg_left ha.2.1 hs₁
      have h2 := mul_le_mul_of_nonneg_left hb.2.1 hs₂
      have h3 : s₁ * x₀ + s₂ * x₀ = x₀ := by rw [← add_mul, hs12, one_mul]
      linarith
    · rw [hre]
      have h1 := mul_le_mul_of_nonneg_left ha.2.2 hs₁
      have h2 := mul_le_mul_of_nonneg_left hb.2.2 hs₂
      have h3 : s₁ * (x₀ + δ) + s₂ * (x₀ + δ) = x₀ + δ := by rw [← add_mul, hs12, one_mul]
      linarith
  have hseg_disj : Disjoint seg P.boundary := by
    rw [Set.disjoint_left]
    intro w hw hbd
    have hball : w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (w - z).re = w.re - x₀ := rfl
      have him : (w - z).im = 0 := by simp [z, hw.1]
      rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs, abs_lt]
      have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
      constructor <;> linarith [hw.2.1, hw.2.2]
    exact hr_sub hball hbd
  have hz_int : z ∈ P.interiorFreeSpace :=
    P.subset_interiorFreeSpace_of_preconnected_disjoint hseg_conv.isPreconnected hseg_disj
      (show wR ∈ seg from ⟨rfl, by linarith, le_rfl⟩)
      (P.openTrap_subset_interiorFreeSpace hgen τ₂ hwR_open)
      ⟨rfl, le_rfl, by linarith⟩
  rcases P.mem_openTrap_or_openPortal_of_mem_interiorFreeSpace hgen hz_int with
    ⟨σ, hσ⟩ | ⟨u, w, huw, hp⟩
  · exfalso
    have hσ' := (P.mem_openTrap_iff hgen σ z).mp hσ
    exact P.notMem_xCoords_of_mem_slab σ.1.1 hσ'.1 hσ'.2.1 (P.slabRight_mem_xCoords sL)
  · have hp' := (P.mem_openPortal_iff hgen u w z).mp hp
    have huw' := (P.trapRightAdj_iff hgen u w).mp huw
    have hw_s : w.1.1 = sR := by
      have hre : P.slabRight u.1.1 = P.slabRight sL := hp'.1.symm
      have hu1 : u.1.1.1 + 1 < P.xCoords.card := by have := u.1.1.2; have := P.numSlabs_eq; omega
      have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      rw [P.slabRight_eq_sortedX u.1.1 hu1, P.slabRight_eq_sortedX sL hs1] at hre
      have := congrArg Fin.val (P.sortedX.injective hre)
      exact Fin.ext (by dsimp only at this; omega)
    have hw_eq : w = τ₂ := by
      have hw_lt : P.yBotLeft hgen w < y ∧ y < P.yTopLeft hgen w :=
        ⟨(le_max_right _ _).trans_lt hp'.2.1, hp'.2.2.trans_le (min_le_right _ _)⟩
      by_contra hne
      have hj_ne : w.1.2.1 ≠ τ₂.1.2.1 := fun hj ↦ hne (by
        rcases w with ⟨⟨sw, jw⟩, hw⟩; rcases τ₂ with ⟨⟨s2, j2⟩, h2⟩
        dsimp only at hw_s hτ₂ hj
        have hss : sw = s2 := hw_s.trans hτ₂.symm
        subst hss; have : jw = j2 := Fin.ext hj; subst this; rfl)
      rcases w with ⟨⟨sw, jw⟩, hw⟩; rcases τ₂ with ⟨⟨s2, j2⟩, h2⟩
      dsimp only at hw_s hτ₂ hj_ne
      have hss : sw = s2 := hw_s.trans hτ₂.symm
      subst hss
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hle : P.yTopLeft hgen ⟨⟨sw, jw⟩, hw⟩ ≤ P.yBotLeft hgen ⟨⟨sw, j2⟩, h2⟩ := by
          rw [P.yTopLeft_eq, P.yBotLeft_eq,
            P.topEdge_eq_slabEdge hgen ⟨⟨sw, jw⟩, hw⟩ (by have := jw.2; omega),
            P.botEdge_eq_slabEdge hgen ⟨⟨sw, j2⟩, h2⟩ (by have := j2.2; omega)]
          exact P.slabEdge_mono_Icc hgen sw (Fin.mk_le_mk.mpr (by dsimp only; omega))
            le_rfl (P.slabLeft_lt_slabRight sw).le
        linarith
      · have hle : P.yTopLeft hgen ⟨⟨sw, j2⟩, h2⟩ ≤ P.yBotLeft hgen ⟨⟨sw, jw⟩, hw⟩ := by
          rw [P.yTopLeft_eq, P.yBotLeft_eq,
            P.topEdge_eq_slabEdge hgen ⟨⟨sw, j2⟩, h2⟩ (by have := j2.2; omega),
            P.botEdge_eq_slabEdge hgen ⟨⟨sw, jw⟩, hw⟩ (by have := jw.2; omega)]
          exact P.slabEdge_mono_Icc hgen sw (Fin.mk_le_mk.mpr (by dsimp only; omega))
            le_rfl (P.slabLeft_lt_slabRight sw).le
        linarith
    subst hw_eq
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩,
      (le_max_left _ _).trans_lt hp'.2.1, hp'.2.2.trans_le (min_le_left _ _)⟩

/-- Right-degree classification for any `τ₁` in slab `sL` at an interior cut `sL + 1 = sR`. -/
lemma card_rightNbrs_interior (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL sR : Fin P.numSlabs} (hsucc : sL.1 + 1 = sR.1)
    {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    {τ₁ : P.ActiveTrap hgen} (hτ₁ : τ₁.1.1 = sL) :
    ((rightNbrs P hgen τ₁).card : ℤ) - 1 =
      if P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ then -1
      else if P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁ then 1
      else 0 := by
  classical
  have hle_bt : P.yBotRight hgen τ₁ ≤ P.yTopRight hgen τ₁ := by
    rw [P.yBotRight_eq, P.yTopRight_eq,
      P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega),
      P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
    exact P.slabEdge_mono_Icc hgen τ₁.1.1 (Fin.mk_le_mk.mpr (Nat.le_succ _))
      (P.slabLeft_lt_slabRight _).le le_rfl
  have hJ_disj : ∀ a ∈ rightNbrs P hgen τ₁, ∀ b ∈ rightNbrs P hgen τ₁, a ≠ b →
      Disjoint (Set.Ioo (P.yBotLeft hgen a) (P.yTopLeft hgen a))
               (Set.Ioo (P.yBotLeft hgen b) (P.yTopLeft hgen b)) := by
    intro a ha b hb hne
    have ha1 := ((P.trapRightAdj_iff hgen τ₁ a).mp (Finset.mem_filter.mp ha).2).1
    have hb1 := ((P.trapRightAdj_iff hgen τ₁ b).mp (Finset.mem_filter.mp hb).2).1
    have hsab : a.1.1 = b.1.1 := Fin.ext (by omega)
    have hj_ne : a.1.2.1 ≠ b.1.2.1 := fun hj ↦ hne (by
      rcases a with ⟨⟨sa, ja⟩, ha'⟩; rcases b with ⟨⟨sb, jb⟩, hb'⟩
      dsimp only at hsab hj; subst hsab; have : ja = jb := Fin.ext hj; subst this; rfl)
    rw [Set.disjoint_left]
    intro y hya hyb
    rcases a with ⟨⟨sa, ja⟩, ha'⟩; rcases b with ⟨⟨sb, jb⟩, hb'⟩
    dsimp only at hsab hj_ne; subst hsab
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hle : P.yTopLeft hgen ⟨⟨sa, ja⟩, ha'⟩ ≤ P.yBotLeft hgen ⟨⟨sa, jb⟩, hb'⟩ := by
        rw [P.yTopLeft_eq, P.yBotLeft_eq,
          P.topEdge_eq_slabEdge hgen ⟨⟨sa, ja⟩, ha'⟩ (by have := ja.2; omega),
          P.botEdge_eq_slabEdge hgen ⟨⟨sa, jb⟩, hb'⟩ (by have := jb.2; omega)]
        exact P.slabEdge_mono_Icc hgen sa (Fin.mk_le_mk.mpr (by dsimp only; omega))
          le_rfl (P.slabLeft_lt_slabRight sa).le
      linarith [hya.2, hyb.1]
    · have hle : P.yTopLeft hgen ⟨⟨sa, jb⟩, hb'⟩ ≤ P.yBotLeft hgen ⟨⟨sa, ja⟩, ha'⟩ := by
        rw [P.yTopLeft_eq, P.yBotLeft_eq,
          P.topEdge_eq_slabEdge hgen ⟨⟨sa, jb⟩, hb'⟩ (by have := jb.2; omega),
          P.botEdge_eq_slabEdge hgen ⟨⟨sa, ja⟩, ha'⟩ (by have := ja.2; omega)]
        exact P.slabEdge_mono_Icc hgen sa (Fin.mk_le_mk.mpr (by dsimp only; omega))
          le_rfl (P.slabLeft_lt_slabRight sa).le
      linarith [hyb.2, hya.1]
  split_ifs with heq hsplit
  · have hemp : rightNbrs P hgen τ₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ₂ hτ₂
      have hlt := ((P.trapRightAdj_iff hgen τ₁ τ₂).mp (Finset.mem_filter.mp hτ₂).2).2
      have h1 : P.yBotRight hgen τ₁ ≤ max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) :=
        le_max_left _ _
      have h2 : min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) ≤ P.yTopRight hgen τ₁ :=
        min_le_left _ _
      linarith
    rw [hemp, Finset.card_empty]; norm_num
  · -- Split case: `y_v ∈ (yBotRight τ₁, yTopRight τ₁)` → exactly 2 right neighbors!
    let F_lo := (rightNbrs P hgen τ₁).filter fun τ₂ ↦
      max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) < min (P.vert v).im (P.yTopLeft hgen τ₂)
    let F_hi := (rightNbrs P hgen τ₁).filter fun τ₂ ↦
      max (P.vert v).im (P.yBotLeft hgen τ₂) < min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂)
    have hlo_card : F_lo.card = 1 :=
      card_eq_one_of_Ioo_cover hsplit.1 F_lo
        (fun τ₂ ↦ Set.Ioo (P.yBotLeft hgen τ₂) (P.yTopLeft hgen τ₂))
        (fun _ _ ↦ isOpen_Ioo)
        (fun a ha b hb hne ↦
          hJ_disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
        (fun _ hτ₂ ↦ Ioo_inter_nonempty_of_max_lt_min (Finset.mem_filter.mp hτ₂).2)
        (fun y hy ↦ by
          obtain ⟨τ₂, hτ₂, hlo, hhi⟩ := mem_rightNbr_openPortal_of_Ioo P hgen hsucc hv_re hτ₁
            hy.1 (hy.2.trans hsplit.2) hy.2.ne
          exact Set.mem_iUnion₂.mpr ⟨τ₂, Finset.mem_filter.mpr ⟨hτ₂,
            lt_of_lt_of_le (max_lt hy.1 hlo) (le_min hy.2.le hhi.le)⟩, ⟨hlo, hhi⟩⟩)
    have hhi_card : F_hi.card = 1 :=
      card_eq_one_of_Ioo_cover hsplit.2 F_hi
        (fun τ₂ ↦ Set.Ioo (P.yBotLeft hgen τ₂) (P.yTopLeft hgen τ₂))
        (fun _ _ ↦ isOpen_Ioo)
        (fun a ha b hb hne ↦
          hJ_disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
        (fun _ hτ₂ ↦ Ioo_inter_nonempty_of_max_lt_min (Finset.mem_filter.mp hτ₂).2)
        (fun y hy ↦ by
          obtain ⟨τ₂, hτ₂, hlo, hhi⟩ := mem_rightNbr_openPortal_of_Ioo P hgen hsucc hv_re hτ₁
            (hsplit.1.trans hy.1) hy.2 hy.1.ne'
          exact Set.mem_iUnion₂.mpr ⟨τ₂, Finset.mem_filter.mpr ⟨hτ₂,
            lt_of_lt_of_le (max_lt hy.1 hlo) (le_min hy.2.le hhi.le)⟩, ⟨hlo, hhi⟩⟩)
    -- `F_lo` and `F_hi` are disjoint because at least one incident edge of `v` crosses `sR`.
    have hv_in_sR : v ∈ P.slabEdges sR ∨ P.prevVertIdx v ∈ P.slabEdges sR := by
      have hnot_sL : v ∉ P.slabEdges sL := fun hmem ↦ by
        obtain ⟨k, hk⟩ := P.slabEdge_surj hgen sL hmem
        have hy_k : P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) = (P.vert v).im := by
          rw [hk, ← hv_re]; exact (P.edgeY_at_vert_eq hgen v).1
        by_cases hkj : k.1 ≤ τ₁.1.2.1
        · have hle : P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) ≤ P.yBotRight hgen τ₁ := by
            rw [P.yBotRight_eq, P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
            subst hτ₁
            exact P.slabEdge_mono_Icc hgen τ₁.1.1 (Fin.mk_le_mk.mpr hkj)
              (P.slabLeft_lt_slabRight _).le le_rfl
          linarith [hsplit.1]
        · have hge : P.yTopRight hgen τ₁ ≤ P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) := by
            rw [P.yTopRight_eq, P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
            subst hτ₁
            exact P.slabEdge_mono_Icc hgen τ₁.1.1 (Fin.mk_le_mk.mpr (by omega))
              (P.slabLeft_lt_slabRight _).le le_rfl
          linarith [hsplit.2]
      left
      have hne := P.vert_re_ne_next hgen v
      have hlt_v : (P.vert v).re < (P.vert (P.nextVertIdx v)).re := by
        by_contra hge
        have hgt : (P.vert (P.nextVertIdx v)).re < (P.vert v).re :=
          lt_of_le_of_ne (not_lt.mp hge) hne.symm
        apply hnot_sL
        rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
          min_eq_right hgt.le, max_eq_left hgt.le, hv_re]
        refine ⟨?_, le_rfl⟩
        obtain ⟨k, hk⟩ : (P.vert (P.nextVertIdx v)).re ∈ Set.range P.sortedX := by
          rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.nextVertIdx v, rfl⟩
        have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
        have hs0 : sL.1 < P.xCoords.card := by omega
        rw [← hk, hv_re, P.slabRight_eq_sortedX sL hs1] at hgt
        have hkl : k.1 < sL.1 + 1 := P.sortedX.lt_iff_lt.mp hgt
        rw [← hk, P.slabLeft_eq_sortedX sL hs0]
        exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
        min_eq_left hlt_v.le, max_eq_right hlt_v.le]
      refine ⟨by rw [hv_re, P.slabRight_eq_slabLeft_succ hsucc], ?_⟩
      obtain ⟨k, hk⟩ : (P.vert (P.nextVertIdx v)).re ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.nextVertIdx v, rfl⟩
      have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      have hs2 : sR.1 + 1 < P.xCoords.card := by have := sR.2; have := P.numSlabs_eq; omega
      rw [← hk, hv_re, P.slabRight_eq_sortedX sL hs1] at hlt_v
      have hkl : sL.1 + 1 < k.1 := P.sortedX.lt_iff_lt.mp hlt_v
      rw [← hk, P.slabRight_eq_sortedX sR hs2]
      exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
    have hdisj_lh : Disjoint F_lo F_hi := by
      rw [Finset.disjoint_left]
      intro τ₂ hlo hhi
      have hτ₂_adj := (P.trapRightAdj_iff hgen τ₁ τ₂).mp
        ((mem_rightNbrs_iff P hgen τ₁ τ₂).mp (Finset.mem_filter.mp hlo).1)
      have hτ₂_s : τ₂.1.1 = sR := Fin.ext (by have := hτ₂_adj.1; omega)
      have hbot_lt : P.yBotLeft hgen τ₂ < (P.vert v).im :=
        (le_max_right _ _).trans_lt ((Finset.mem_filter.mp hlo).2.trans_le (min_le_left _ _))
      have htop_gt : (P.vert v).im < P.yTopLeft hgen τ₂ :=
        (le_max_left _ _).trans_lt ((Finset.mem_filter.mp hhi).2.trans_le (min_le_right _ _))
      rcases hv_in_sR with he | he
      · obtain ⟨k, hk⟩ := P.slabEdge_surj hgen sR he
        have hy_k : P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) = (P.vert v).im := by
          rw [hk, ← P.slabRight_eq_slabLeft_succ hsucc, ← hv_re]
          exact (P.edgeY_at_vert_eq hgen v).1
        by_cases hkj : k.1 ≤ τ₂.1.2.1
        · have hle : P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) ≤ P.yBotLeft hgen τ₂ := by
            rw [P.yBotLeft_eq, P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
            subst hτ₂_s
            exact P.slabEdge_mono_Icc hgen τ₂.1.1 (Fin.mk_le_mk.mpr hkj)
              le_rfl (P.slabLeft_lt_slabRight _).le
          linarith
        · have hge : P.yTopLeft hgen τ₂ ≤ P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) := by
            rw [P.yTopLeft_eq, P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
            subst hτ₂_s
            exact P.slabEdge_mono_Icc hgen τ₂.1.1 (Fin.mk_le_mk.mpr (by omega))
              le_rfl (P.slabLeft_lt_slabRight _).le
          linarith
      · obtain ⟨k, hk⟩ := P.slabEdge_surj hgen sR he
        have hy_k : P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) = (P.vert v).im := by
          rw [hk, ← P.slabRight_eq_slabLeft_succ hsucc, ← hv_re]
          exact (P.edgeY_at_vert_eq hgen v).2
        by_cases hkj : k.1 ≤ τ₂.1.2.1
        · have hle : P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) ≤ P.yBotLeft hgen τ₂ := by
            rw [P.yBotLeft_eq, P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
            subst hτ₂_s
            exact P.slabEdge_mono_Icc hgen τ₂.1.1 (Fin.mk_le_mk.mpr hkj)
              le_rfl (P.slabLeft_lt_slabRight _).le
          linarith
        · have hge : P.yTopLeft hgen τ₂ ≤ P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) := by
            rw [P.yTopLeft_eq, P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
            subst hτ₂_s
            exact P.slabEdge_mono_Icc hgen τ₂.1.1 (Fin.mk_le_mk.mpr (by omega))
              le_rfl (P.slabLeft_lt_slabRight _).le
          linarith
    have hunion : F_lo ∪ F_hi = rightNbrs P hgen τ₁ := by
      ext τ₂
      simp only [F_lo, F_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hlt := ((P.trapRightAdj_iff hgen τ₁ τ₂).mp (Finset.mem_filter.mp h).2).2
        rcases lt_or_ge (max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂)) (P.vert v).im with h1 | h1
        · exact Or.inl ⟨h, lt_min h1 (hlt.trans_le (min_le_right _ _))⟩
        · have h2 : max (P.vert v).im (P.yBotLeft hgen τ₂) ≤
              max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) :=
            max_le h1 (le_max_right _ _)
          exact Or.inr ⟨h, h2.trans_lt hlt⟩
    have hcard : (rightNbrs P hgen τ₁).card = 2 := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj_lh, hlo_card, hhi_card]
    rw [hcard]; norm_num
  · -- Non-degenerate, avoiding `(P.vert v).im`: exactly 1 right neighbor!
    have hlt_bt : P.yBotRight hgen τ₁ < P.yTopRight hgen τ₁ := lt_of_le_of_ne hle_bt heq
    have hcard : (rightNbrs P hgen τ₁).card = 1 :=
      card_eq_one_of_Ioo_cover hlt_bt (rightNbrs P hgen τ₁)
        (fun τ₂ ↦ Set.Ioo (P.yBotLeft hgen τ₂) (P.yTopLeft hgen τ₂))
        (fun _ _ ↦ isOpen_Ioo) hJ_disj
        (fun τ₂ hτ₂ ↦ Ioo_inter_nonempty_of_max_lt_min
          ((P.trapRightAdj_iff hgen τ₁ τ₂).mp (Finset.mem_filter.mp hτ₂).2).2)
        (fun y hy ↦ by
          have hy_ne : y ≠ (P.vert v).im := fun h ↦ hsplit (h ▸ hy)
          obtain ⟨τ₂, hτ₂, hlo, hhi⟩ := mem_rightNbr_openPortal_of_Ioo P hgen hsucc hv_re hτ₁
            hy.1 hy.2 hy_ne
          exact Set.mem_iUnion₂.mpr ⟨τ₂, hτ₂, ⟨hlo, hhi⟩⟩)
    rw [hcard]; norm_num

/-- Left-degree classification for any `τ₂` in slab `sR` at an interior cut `sL + 1 = sR`. -/
lemma card_leftNbrs_interior (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL sR : Fin P.numSlabs} (hsucc : sL.1 + 1 = sR.1)
    {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    {τ₂ : P.ActiveTrap hgen} (hτ₂ : τ₂.1.1 = sR) :
    ((leftNbrs P hgen τ₂).card : ℤ) - 1 =
      if P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ then -1
      else if P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂ then 1
      else 0 := by
  classical
  have hle_bt : P.yBotLeft hgen τ₂ ≤ P.yTopLeft hgen τ₂ := by
    rw [P.yBotLeft_eq, P.yTopLeft_eq,
      P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega),
      P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
    exact P.slabEdge_mono_Icc hgen τ₂.1.1 (Fin.mk_le_mk.mpr (Nat.le_succ _))
      le_rfl (P.slabLeft_lt_slabRight _).le
  have hJ_disj : ∀ a ∈ leftNbrs P hgen τ₂, ∀ b ∈ leftNbrs P hgen τ₂, a ≠ b →
      Disjoint (Set.Ioo (P.yBotRight hgen a) (P.yTopRight hgen a))
               (Set.Ioo (P.yBotRight hgen b) (P.yTopRight hgen b)) := by
    intro a ha b hb hne
    have ha1 := ((P.trapRightAdj_iff hgen a τ₂).mp (Finset.mem_filter.mp ha).2).1
    have hb1 := ((P.trapRightAdj_iff hgen b τ₂).mp (Finset.mem_filter.mp hb).2).1
    have hsab : a.1.1 = b.1.1 := Fin.ext (by omega)
    have hj_ne : a.1.2.1 ≠ b.1.2.1 := fun hj ↦ hne (by
      rcases a with ⟨⟨sa, ja⟩, ha'⟩; rcases b with ⟨⟨sb, jb⟩, hb'⟩
      dsimp only at hsab hj; subst hsab; have : ja = jb := Fin.ext hj; subst this; rfl)
    rw [Set.disjoint_left]
    intro y hya hyb
    rcases a with ⟨⟨sa, ja⟩, ha'⟩; rcases b with ⟨⟨sb, jb⟩, hb'⟩
    dsimp only at hsab hj_ne; subst hsab
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hle : P.yTopRight hgen ⟨⟨sa, ja⟩, ha'⟩ ≤ P.yBotRight hgen ⟨⟨sa, jb⟩, hb'⟩ := by
        rw [P.yTopRight_eq, P.yBotRight_eq,
          P.topEdge_eq_slabEdge hgen ⟨⟨sa, ja⟩, ha'⟩ (by have := ja.2; omega),
          P.botEdge_eq_slabEdge hgen ⟨⟨sa, jb⟩, hb'⟩ (by have := jb.2; omega)]
        exact P.slabEdge_mono_Icc hgen sa (Fin.mk_le_mk.mpr (by dsimp only; omega))
          (P.slabLeft_lt_slabRight sa).le le_rfl
      linarith [hya.2, hyb.1]
    · have hle : P.yTopRight hgen ⟨⟨sa, jb⟩, hb'⟩ ≤ P.yBotRight hgen ⟨⟨sa, ja⟩, ha'⟩ := by
        rw [P.yTopRight_eq, P.yBotRight_eq,
          P.topEdge_eq_slabEdge hgen ⟨⟨sa, jb⟩, hb'⟩ (by have := jb.2; omega),
          P.botEdge_eq_slabEdge hgen ⟨⟨sa, ja⟩, ha'⟩ (by have := ja.2; omega)]
        exact P.slabEdge_mono_Icc hgen sa (Fin.mk_le_mk.mpr (by dsimp only; omega))
          (P.slabLeft_lt_slabRight sa).le le_rfl
      linarith [hyb.2, hya.1]
  split_ifs with heq hsplit
  · have hemp : leftNbrs P hgen τ₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ₁ hτ₁
      have hlt := ((P.trapRightAdj_iff hgen τ₁ τ₂).mp (Finset.mem_filter.mp hτ₁).2).2
      have h1 : P.yBotLeft hgen τ₂ ≤ max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) :=
        le_max_right _ _
      have h2 : min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) ≤ P.yTopLeft hgen τ₂ :=
        min_le_right _ _
      linarith
    rw [hemp, Finset.card_empty]; norm_num
  · -- Merge case: `y_v ∈ (yBotLeft τ₂, yTopLeft τ₂)` → exactly 2 left neighbors!
    let F_lo := (leftNbrs P hgen τ₂).filter fun τ₁ ↦
      max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) < min (P.yTopRight hgen τ₁) (P.vert v).im
    let F_hi := (leftNbrs P hgen τ₂).filter fun τ₁ ↦
      max (P.yBotRight hgen τ₁) (P.vert v).im < min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂)
    have hlo_card : F_lo.card = 1 :=
      card_eq_one_of_Ioo_cover hsplit.1 F_lo
        (fun τ₁ ↦ Set.Ioo (P.yBotRight hgen τ₁) (P.yTopRight hgen τ₁))
        (fun _ _ ↦ isOpen_Ioo)
        (fun a ha b hb hne ↦
          hJ_disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
        (fun _ hτ₁ ↦ Set.inter_comm _ _ ▸
          Ioo_inter_nonempty_of_max_lt_min (Finset.mem_filter.mp hτ₁).2)
        (fun y hy ↦ by
          obtain ⟨τ₁, hτ₁, hlo, hhi⟩ := mem_leftNbr_openPortal_of_Ioo P hgen hsucc hv_re hτ₂
            hy.1 (hy.2.trans hsplit.2) hy.2.ne
          exact Set.mem_iUnion₂.mpr ⟨τ₁, Finset.mem_filter.mpr ⟨hτ₁,
            lt_of_lt_of_le (max_lt hlo hy.1) (le_min hhi.le hy.2.le)⟩, ⟨hlo, hhi⟩⟩)
    have hhi_card : F_hi.card = 1 :=
      card_eq_one_of_Ioo_cover hsplit.2 F_hi
        (fun τ₁ ↦ Set.Ioo (P.yBotRight hgen τ₁) (P.yTopRight hgen τ₁))
        (fun _ _ ↦ isOpen_Ioo)
        (fun a ha b hb hne ↦
          hJ_disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
        (fun _ hτ₁ ↦ Set.inter_comm _ _ ▸
          Ioo_inter_nonempty_of_max_lt_min (Finset.mem_filter.mp hτ₁).2)
        (fun y hy ↦ by
          obtain ⟨τ₁, hτ₁, hlo, hhi⟩ := mem_leftNbr_openPortal_of_Ioo P hgen hsucc hv_re hτ₂
            (hsplit.1.trans hy.1) hy.2 hy.1.ne'
          exact Set.mem_iUnion₂.mpr ⟨τ₁, Finset.mem_filter.mpr ⟨hτ₁,
            lt_of_lt_of_le (max_lt hlo hy.1) (le_min hhi.le hy.2.le)⟩, ⟨hlo, hhi⟩⟩)
    have hv_in_sL : v ∈ P.slabEdges sL := by
      have hnot_sR : v ∉ P.slabEdges sR := fun hmem ↦ by
        obtain ⟨k, hk⟩ := P.slabEdge_surj hgen sR hmem
        have hy_k : P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) = (P.vert v).im := by
          rw [hk, ← P.slabRight_eq_slabLeft_succ hsucc, ← hv_re]
          exact (P.edgeY_at_vert_eq hgen v).1
        by_cases hkj : k.1 ≤ τ₂.1.2.1
        · have hle : P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) ≤ P.yBotLeft hgen τ₂ := by
            rw [P.yBotLeft_eq, P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
            subst hτ₂
            exact P.slabEdge_mono_Icc hgen τ₂.1.1 (Fin.mk_le_mk.mpr hkj)
              le_rfl (P.slabLeft_lt_slabRight _).le
          linarith [hsplit.1]
        · have hge : P.yTopLeft hgen τ₂ ≤ P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) := by
            rw [P.yTopLeft_eq, P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
            subst hτ₂
            exact P.slabEdge_mono_Icc hgen τ₂.1.1 (Fin.mk_le_mk.mpr (by omega))
              le_rfl (P.slabLeft_lt_slabRight _).le
          linarith [hsplit.2]
      have hne := P.vert_re_ne_next hgen v
      have hgt : (P.vert (P.nextVertIdx v)).re < (P.vert v).re := by
        by_contra hle
        have hlt_v : (P.vert v).re < (P.vert (P.nextVertIdx v)).re :=
          lt_of_le_of_ne (not_lt.mp hle) hne
        apply hnot_sR
        rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
          min_eq_left hlt_v.le, max_eq_right hlt_v.le]
        refine ⟨by rw [hv_re, P.slabRight_eq_slabLeft_succ hsucc], ?_⟩
        obtain ⟨k, hk⟩ : (P.vert (P.nextVertIdx v)).re ∈ Set.range P.sortedX := by
          rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.nextVertIdx v, rfl⟩
        have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
        have hs2 : sR.1 + 1 < P.xCoords.card := by have := sR.2; have := P.numSlabs_eq; omega
        rw [← hk, hv_re, P.slabRight_eq_sortedX sL hs1] at hlt_v
        have hkl : sL.1 + 1 < k.1 := P.sortedX.lt_iff_lt.mp hlt_v
        rw [← hk, P.slabRight_eq_sortedX sR hs2]
        exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
        min_eq_right hgt.le, max_eq_left hgt.le, hv_re]
      refine ⟨?_, le_rfl⟩
      obtain ⟨k, hk⟩ : (P.vert (P.nextVertIdx v)).re ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.nextVertIdx v, rfl⟩
      have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      have hs0 : sL.1 < P.xCoords.card := by omega
      rw [← hk, hv_re, P.slabRight_eq_sortedX sL hs1] at hgt
      have hkl : k.1 < sL.1 + 1 := P.sortedX.lt_iff_lt.mp hgt
      rw [← hk, P.slabLeft_eq_sortedX sL hs0]
      exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
    have hdisj_lh : Disjoint F_lo F_hi := by
      rw [Finset.disjoint_left]
      intro τ₁ hlo hhi
      have hτ₁_adj := (P.trapRightAdj_iff hgen τ₁ τ₂).mp
        ((mem_leftNbrs_iff P hgen τ₁ τ₂).mp (Finset.mem_filter.mp hlo).1)
      have hτ₁_s : τ₁.1.1 = sL := Fin.ext (by have := hτ₁_adj.1; omega)
      have hbot_lt : P.yBotRight hgen τ₁ < (P.vert v).im :=
        (le_max_left _ _).trans_lt ((Finset.mem_filter.mp hlo).2.trans_le (min_le_right _ _))
      have htop_gt : (P.vert v).im < P.yTopRight hgen τ₁ :=
        (le_max_right _ _).trans_lt ((Finset.mem_filter.mp hhi).2.trans_le (min_le_left _ _))
      obtain ⟨k, hk⟩ := P.slabEdge_surj hgen sL hv_in_sL
      have hy_k : P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) = (P.vert v).im := by
        rw [hk, ← hv_re]; exact (P.edgeY_at_vert_eq hgen v).1
      by_cases hkj : k.1 ≤ τ₁.1.2.1
      · have hle : P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) ≤ P.yBotRight hgen τ₁ := by
          rw [P.yBotRight_eq, P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
          subst hτ₁_s
          exact P.slabEdge_mono_Icc hgen τ₁.1.1 (Fin.mk_le_mk.mpr hkj)
            (P.slabLeft_lt_slabRight _).le le_rfl
        linarith
      · have hge : P.yTopRight hgen τ₁ ≤ P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) := by
          rw [P.yTopRight_eq, P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
          subst hτ₁_s
          exact P.slabEdge_mono_Icc hgen τ₁.1.1 (Fin.mk_le_mk.mpr (by omega))
            (P.slabLeft_lt_slabRight _).le le_rfl
        linarith
    have hunion : F_lo ∪ F_hi = leftNbrs P hgen τ₂ := by
      ext τ₁
      simp only [F_lo, F_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hlt := ((P.trapRightAdj_iff hgen τ₁ τ₂).mp (Finset.mem_filter.mp h).2).2
        rcases lt_or_ge (max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂)) (P.vert v).im with h1 | h1
        · exact Or.inl ⟨h, lt_min (hlt.trans_le (min_le_left _ _)) h1⟩
        · have h2 : max (P.yBotRight hgen τ₁) (P.vert v).im ≤
              max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) := max_le (le_max_left _ _) h1
          exact Or.inr ⟨h, h2.trans_lt hlt⟩
    have hcard : (leftNbrs P hgen τ₂).card = 2 := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj_lh, hlo_card, hhi_card]
    rw [hcard]; norm_num
  · have hlt_bt : P.yBotLeft hgen τ₂ < P.yTopLeft hgen τ₂ := lt_of_le_of_ne hle_bt heq
    have hcard : (leftNbrs P hgen τ₂).card = 1 :=
      card_eq_one_of_Ioo_cover hlt_bt (leftNbrs P hgen τ₂)
        (fun τ₁ ↦ Set.Ioo (P.yBotRight hgen τ₁) (P.yTopRight hgen τ₁))
        (fun _ _ ↦ isOpen_Ioo) hJ_disj
        (fun τ₁ hτ₁ ↦ Set.inter_comm _ _ ▸ Ioo_inter_nonempty_of_max_lt_min
          ((P.trapRightAdj_iff hgen τ₁ τ₂).mp (Finset.mem_filter.mp hτ₁).2).2)
        (fun y hy ↦ by
          have hy_ne : y ≠ (P.vert v).im := fun h ↦ hsplit (h ▸ hy)
          obtain ⟨τ₁, hτ₁, hlo, hhi⟩ := mem_leftNbr_openPortal_of_Ioo P hgen hsucc hv_re hτ₂
            hy.1 hy.2 hy_ne
          exact Set.mem_iUnion₂.mpr ⟨τ₁, hτ₁, ⟨hlo, hhi⟩⟩)
    rw [hcard]; norm_num

end EventSweep

end Papers.arxiv_2103_05931
