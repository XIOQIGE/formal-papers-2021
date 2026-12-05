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

public import Papers.arxiv_2109_06944.Defs
public import Mathlib.Analysis.Convex.Topology

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Hull Bounding Theorems (Section 4 and Appendix A)

This module proves all convex-hull bounding results from Section 4 and Appendix A of
Tyler King and Michael Soltys, *Minimum Path Star Topology Algorithms for Weighted Regions and
Obstacles* (`arXiv:2109.06944`):

## Main results

* `reflection_dist_ge` and `reflection_dist_gt` (Lemma 4.6 / Lemma A.1): reflecting a point `q`
  across a line `o` away from points `p_i` increases distance.
* `euclidean_starSum_proj_lt`, `euclidean_starSum_min_in_convexHull`, and
  `exists_euclidean_starSum_min_in_convexHull` (Theorem 4.7 / Theorem A.2): the Euclidean star
  sum `∑ i, dist q (p i)` attains its global minimum inside `convexHull ℝ (Set.range p)`, and
  every global minimizer lies in the convex hull.
* `obstacleDist_le_obstacleDistThrough` and `obstacleDistThrough_eq_add` (Definition 4.9):
  detour inequality and splitting identity `d(x, y, z) = d(x, y) + d(y, z)`.
* `obstacle_halfplane_dist_lt`, `obstacle_halfplane_sum_lt`, and `obstacle_min_in_halfplane`
  (Lemma 4.10 / Lemma A.3): obstacle-avoiding half-plane localization.
* `obstacle_convexHull_sum_lt`, `obstacle_min_in_convexHull`, and
  `obstacle_simplePolygon_min_in_convexHull` (Theorem 4.11 / Theorem A.4): obstacle-avoiding
  convex-hull localization (for open obstacles and `TauCeti.SimplePolygon` obstacles).
* `weighted_halfplane_dist_lt`, `weighted_halfplane_sum_lt`, and `weighted_min_in_halfplane`
  (Lemma 4.13 / Lemma A.5): weighted-region half-plane localization.
* `weighted_convexHull_sum_lt`, `weighted_min_in_convexHull`, and
  `weighted_simplePolygon_min_in_convexHull` (Theorem 4.14 / Theorem A.6): weighted-region
  convex-hull localization (for general regions and `TauCeti.SimplePolygon` regions).
-/

public section

namespace Papers.arxiv_2109_06944

open scoped RealInnerProductSpace NNReal ENNReal
open Set

/-- Helper: strict sum inequality on `ℝ≥0∞` over a nonempty `Finset` when every upper term is
finite (`< ⊤`). -/
private theorem ennreal_sum_lt_sum_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ≥0∞} (hlt : ∀ i ∈ s, f i < g i) (hfin : ∀ i ∈ s, g i < ⊤) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hlt_a : f a < g a := hlt a (Finset.mem_insert_self a t)
    have hfin_a : g a ≠ ⊤ := ne_of_lt (hfin a (Finset.mem_insert_self a t))
    by_cases ht : t.Nonempty
    · have hlt_t : ∑ i ∈ t, f i < ∑ i ∈ t, g i :=
        ih ht (fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
      exact ENNReal.add_lt_add hlt_a hlt_t
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hlt_a

/-! ### Section 4.1 / Appendix A.1: Bounding in Euclidean Space -/

/-- Helper: exact squared distance difference identity for reflection across a line `o`. -/
private theorem reflect_dist_sq_diff (o : PlaneLine) (q p : Plane) :
    ‖p - o.reflect q‖ ^ 2 - ‖p - q‖ ^ 2 =
      4 * ((⟪o.normal, q⟫ - o.offset) * (⟪o.normal, p⟫ - o.offset) / ‖o.normal‖ ^ 2) := by
  let m : Plane := o.project q
  have hsub : q - m = ((⟪o.normal, q⟫ - o.offset) / ‖o.normal‖ ^ 2) • o.normal :=
    o.sub_project_eq q
  have href : o.reflect q - m = -(q - m) := o.reflect_sub_project q
  have h1 : p - q = (p - m) - (q - m) := by abel
  have h2 : p - o.reflect q = (p - m) + (q - m) := by
    calc
      p - o.reflect q = (p - m) - (o.reflect q - m) := by abel
      _ = (p - m) + (q - m) := by rw [href]; abel
  have hdiff_sq : ‖p - o.reflect q‖ ^ 2 - ‖p - q‖ ^ 2 = 4 * ⟪p - m, q - m⟫ := by
    rw [h1, h2, norm_add_sq_real (p - m) (q - m), norm_sub_sq_real (p - m) (q - m)]
    ring
  have hm_eq : ⟪o.normal, m⟫ = o.offset := (o.mem_carrier_iff m).mp (o.project_mem q)
  have hinner : ⟪p - m, q - m⟫ =
      (⟪o.normal, q⟫ - o.offset) * (⟪o.normal, p⟫ - o.offset) / ‖o.normal‖ ^ 2 := by
    rw [hsub, inner_smul_right, real_inner_comm o.normal (p - m), inner_sub_right, hm_eq]
    ring
  rw [hdiff_sq, hinner]

/-- Lemma 4.6 / Lemma A.1 (`main.tex:193-197`, `448-465`): if `q` lies on one side of a line `o`
and `p` lies on the same side or on `o`, then the reflection `q' = o.reflect q` satisfies
`dist p (o.reflect q) ≥ dist p q`. -/
public theorem reflection_dist_ge (o : PlaneLine) {q p : Plane}
    (hq : q ∈ o.closedHalfPlane) (hp : p ∈ o.closedHalfPlane) :
    dist p q ≤ dist p (o.reflect q) := by
  have hq' : o.offset ≤ ⟪o.normal, q⟫ := (o.mem_closedHalfPlane_iff q).mp hq
  have hp' : o.offset ≤ ⟪o.normal, p⟫ := (o.mem_closedHalfPlane_iff p).mp hp
  have hdiff := reflect_dist_sq_diff o q p
  have hnonneg : 0 ≤ (⟪o.normal, q⟫ - o.offset) * (⟪o.normal, p⟫ - o.offset) / ‖o.normal‖ ^ 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hp')) (le_of_lt o.norm_sq_pos)
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (p - q), norm_nonneg (p - o.reflect q)]

/-- Strict form of Lemma 4.6 / Lemma A.1 when both `q` and `p` lie strictly on the same side of
`o`. -/
public theorem reflection_dist_gt (o : PlaneLine) {q p : Plane}
    (hq : q ∈ o.openHalfPlane) (hp : p ∈ o.openHalfPlane) :
    dist p q < dist p (o.reflect q) := by
  have hq' : o.offset < ⟪o.normal, q⟫ := (o.mem_openHalfPlane_iff q).mp hq
  have hp' : o.offset < ⟪o.normal, p⟫ := (o.mem_openHalfPlane_iff p).mp hp
  have hdiff := reflect_dist_sq_diff o q p
  have hpos : 0 < (⟪o.normal, q⟫ - o.offset) * (⟪o.normal, p⟫ - o.offset) / ‖o.normal‖ ^ 2 :=
    div_pos (mul_pos (sub_pos.mpr hq') (sub_pos.mpr hp')) o.norm_sq_pos
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (p - q), norm_nonneg (p - o.reflect q)]

/-- Equivalent statement of Lemma 4.6 using Mathlib's `EuclideanGeometry.reflection`. -/
public theorem euclideanReflection_dist_ge (o : PlaneLine) {q p : Plane}
    (hq : q ∈ o.closedHalfPlane) (hp : p ∈ o.closedHalfPlane) :
    dist p q ≤ dist p (EuclideanGeometry.reflection o.toAffineSubspace q) := by
  rw [← o.reflect_eq_euclideanReflection q]
  exact reflection_dist_ge o hq hp

/-- Helper: given any nonempty closed convex set `C ⊆ Plane` and `q₁ ∉ C`, closest-point
projection yields `q₂ ∈ C` and a separating line `o` with `o.project q₁ = q₂`,
`C ⊆ o.closedHalfPlane`, and `q₁ ∈ o.oppOpenHalfPlane`. -/
private theorem exists_separating_line_of_not_mem_closed_convex {C : Set Plane}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) {q₁ : Plane} (hq₁ : q₁ ∉ C) :
    ∃ (q₂ : Plane) (o : PlaneLine),
      q₂ ∈ C ∧ o.project q₁ = q₂ ∧ C ⊆ o.closedHalfPlane ∧ q₁ ∈ o.oppOpenHalfPlane ∧
        ∀ w ∈ C, ⟪q₁ - q₂, w - q₂⟫ ≤ 0 := by
  obtain ⟨q₂, hq₂C, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv q₁
  have hle := (norm_eq_iInf_iff_real_inner_le_zero hconv hq₂C).mp hmin
  have hne_vec : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hq₁ (heq ▸ hq₂C))
  let o : PlaneLine := ⟨q₂ - q₁, ⟪q₂ - q₁, q₂⟫, hne_vec⟩
  refine ⟨q₂, o, hq₂C, ?_, ?_, ?_, hle⟩
  · rw [o.project_eq q₁]
    have hnum : ⟪q₂ - q₁, q₁⟫ - ⟪q₂ - q₁, q₂⟫ = -‖q₂ - q₁‖ ^ 2 := by
      rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
      have : q₁ - q₂ = -(q₂ - q₁) := by abel
      rw [this, inner_neg_right]
    dsimp only [o]
    rw [hnum, neg_div, div_self (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hne_vec)))]
    simp only [neg_smul, one_smul, sub_neg_eq_add]
    abel
  · intro w hw
    rw [o.mem_closedHalfPlane_iff]
    dsimp only [o]
    have hw_le := hle w hw
    have : ⟪q₂ - q₁, w - q₂⟫ = -⟪q₁ - q₂, w - q₂⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [inner_sub_right] at this
    linarith
  · rw [o.mem_oppOpenHalfPlane_iff]
    dsimp only [o]
    have hpos : 0 < ‖q₂ - q₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_vec)
    rw [← real_inner_self_eq_norm_sq, inner_sub_right] at hpos
    linarith

/-- Theorem 4.7 / Theorem A.2 (improvement step): for any `N ≥ 1` points `p₁, ..., p_N ∈ ℝ²` and
any point `q` outside their convex hull `C`, there exists `q' ∈ C` with strictly smaller total
Euclidean distance `∑ i, dist q' (p i) < ∑ i, dist q (p i)`. -/
public theorem euclidean_starSum_proj_lt {N : ℕ} (hN : 0 < N) (p : Fin N → Plane)
    {q : Plane} (hq : q ∉ convexHull ℝ (Set.range p)) :
    ∃ q' ∈ convexHull ℝ (Set.range p), ∑ i : Fin N, dist q' (p i) < ∑ i : Fin N, dist q (p i) := by
  have hne : (convexHull ℝ (Set.range p)).Nonempty :=
    ⟨p ⟨0, hN⟩, subset_convexHull ℝ _ (Set.mem_range_self _)⟩
  have hclosed : IsClosed (convexHull ℝ (Set.range p)) :=
    ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hconv : Convex ℝ (convexHull ℝ (Set.range p)) := convex_convexHull ℝ _
  obtain ⟨q', _, hq'C, _, _, _, hle⟩ :=
    exists_separating_line_of_not_mem_closed_convex hne hclosed hconv hq
  refine ⟨q', hq'C, ?_⟩
  have hne_fin : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦ ?_
  have hpi : p i ∈ convexHull ℝ (Set.range p) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have hinner : ⟪q - q', p i - q'⟫ ≤ 0 := hle (p i) hpi
  have hqne : q - q' ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hq (heq ▸ hq'C))
  have hpos : 0 < ‖q - q'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqne)
  have hsq : ‖q - p i‖ ^ 2 = ‖q - q'‖ ^ 2 + ‖q' - p i‖ ^ 2 - 2 * ⟪q - q', p i - q'⟫ := by
    have hsplit : q - p i = (q - q') - (p i - q') := by abel
    rw [hsplit, norm_sub_sq_real, norm_sub_rev (p i) q']
    ring
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (q' - p i), norm_nonneg (q - p i)]

/-- Theorem 4.7 / Theorem A.2 (`main.tex:199-203`, `475-479`): every global minimizer of
`q ↦ ∑ i, dist q (p i)` over `ℝ²` (with `N ≥ 1`) must lie in `convexHull ℝ (Set.range p)`. -/
public theorem euclidean_starSum_min_in_convexHull {N : ℕ} (hN : 0 < N) (p : Fin N → Plane)
    {q : Plane} (hmin : IsMinOn (fun x ↦ ∑ i : Fin N, dist x (p i)) Set.univ q) :
    q ∈ convexHull ℝ (Set.range p) := by
  by_contra hq
  obtain ⟨q', _, hlt⟩ := euclidean_starSum_proj_lt hN p hq
  exact not_lt_of_ge (hmin (Set.mem_univ q')) hlt

/-- Existence companion to Theorem 4.7 / Theorem A.2: for any `N ≥ 1` points `p₁, ..., p_N ∈ ℝ²`,
there exists a global minimizer `q ∈ convexHull ℝ (Set.range p)` of `∑ i, dist q (p i)`. -/
public theorem exists_euclidean_starSum_min_in_convexHull {N : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) :
    ∃ q ∈ convexHull ℝ (Set.range p),
      IsMinOn (fun x ↦ ∑ i : Fin N, dist x (p i)) Set.univ q := by
  have hne : (convexHull ℝ (Set.range p)).Nonempty :=
    ⟨p ⟨0, hN⟩, subset_convexHull ℝ _ (Set.mem_range_self _)⟩
  have hcomp : IsCompact (convexHull ℝ (Set.range p)) :=
    (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)
  have hcont : ContinuousOn (fun x ↦ ∑ i : Fin N, dist x (p i)) (convexHull ℝ (Set.range p)) := by
    refine Continuous.continuousOn ?_
    fun_prop
  obtain ⟨q, hqC, hminC⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨q, hqC, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ convexHull ℝ (Set.range p)
  · exact hminC hx
  · obtain ⟨x', hx'C, hlt⟩ := euclidean_starSum_proj_lt hN p hx
    exact (hminC hx'C).trans hlt.le

/-! ### Section 4.2 / Appendix A.2: Bounding in Regions with Obstacles -/

/-- Definition 4.9 detour inequality: unconstrained obstacle distance is at most constrained
distance through an intermediate point `y`. -/
public theorem obstacleDist_le_obstacleDistThrough (O : Set Plane) (x y z : Plane) :
    obstacleDist O x z ≤ obstacleDistThrough O x y z :=
  le_obstacleDistThrough fun γ hγ _ ↦ obstacleDist_le γ hγ

/-- Definition 4.9 splitting identity (`main.tex:506`):
`d(x, y, z) = d(x, y) + d(y, z)` for obstacle-avoiding paths. -/
public theorem obstacleDistThrough_eq_add (O : Set Plane) (x y z : Plane) :
    obstacleDistThrough O x y z = obstacleDist O x y + obstacleDist O y z := by
  apply le_antisymm
  · rw [obstacleDist_eq_iInf O x y, obstacleDist_eq_iInf O y z, ENNReal.iInf_add]
    refine le_iInf fun γ₁ ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hγ₁ ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun γ₂ ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hγ₂ ↦ ?_
    have havoid : AvoidsObstacles O (γ₁.trans γ₂) := by
      rw [avoidsObstacles_iff]
      intro t
      rw [Path.trans_apply]
      split_ifs
      · exact (avoidsObstacles_iff O γ₁).mp hγ₁ _
      · exact (avoidsObstacles_iff O γ₂).mp hγ₂ _
    have hy : y ∈ Set.range (γ₁.trans γ₂) := by
      refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
      simp [Path.trans_apply]
    calc
      obstacleDistThrough O x y z ≤ pathLength (γ₁.trans γ₂) :=
        obstacleDistThrough_le (γ₁.trans γ₂) havoid hy
      _ = pathLength γ₁ + pathLength γ₂ := pathLength_trans γ₁ γ₂
  · refine le_obstacleDistThrough fun γ hγ hy ↦ ?_
    obtain ⟨t₀, ht₀⟩ := hy
    let γ₁ : Path x y := (prefixPath γ t₀).cast rfl ht₀.symm
    let γ₂ : Path y z := (suffixPath γ t₀).cast ht₀.symm rfl
    have hγ₁ : AvoidsObstacles O γ₁ := by
      rw [avoidsObstacles_iff]
      intro s
      have hmem : prefixPath γ t₀ s ∈ Set.range γ := range_prefixPath_subset γ t₀ ⟨s, rfl⟩
      obtain ⟨u, hu⟩ := hmem
      have hne := (avoidsObstacles_iff O γ).mp hγ u
      simpa [γ₁, ← hu] using hne
    have hγ₂ : AvoidsObstacles O γ₂ := by
      rw [avoidsObstacles_iff]
      intro s
      have hmem : suffixPath γ t₀ s ∈ Set.range γ := range_suffixPath_subset γ t₀ ⟨s, rfl⟩
      obtain ⟨u, hu⟩ := hmem
      have hne := (avoidsObstacles_iff O γ).mp hγ u
      simpa [γ₂, ← hu] using hne
    have hlen₁ : pathLength γ₁ = pathLength (prefixPath γ t₀) := pathLength_cast _ rfl ht₀.symm
    have hlen₂ : pathLength γ₂ = pathLength (suffixPath γ t₀) := pathLength_cast _ ht₀.symm rfl
    calc
      obstacleDist O x y + obstacleDist O y z
          ≤ pathLength γ₁ + pathLength γ₂ :=
            add_le_add (obstacleDist_le γ₁ hγ₁) (obstacleDist_le γ₂ hγ₂)
      _ = pathLength (prefixPath γ t₀) + pathLength (suffixPath γ t₀) := by rw [hlen₁, hlen₂]
      _ = pathLength γ := (pathLength_eq_prefix_add_suffix γ t₀).symm

/-- Helper: every obstacle-avoiding path from `q₁ ∈ o.oppOpenHalfPlane` to `p ∈ o.closedHalfPlane`
crosses `o` at some `C ∈ o.carrier` and induces an obstacle-avoiding path from `o.project q₁` to
`p` of length `edist (o.project q₁) C + rem`, while the original length is at least
`edist q₁ C + rem`. -/
private theorem obstacle_crossing_shortcut (o : PlaneLine) {O : Set Plane} (hO : IsOpen O)
    (hOsub : O ⊆ o.closedHalfPlane) {q₁ p : Plane} (hq₁ : q₁ ∈ o.oppOpenHalfPlane)
    (hp : p ∈ o.closedHalfPlane) (γ : Path q₁ p) (hγ : AvoidsObstacles O γ) :
    ∃ (C : Plane) (rem : ℝ≥0∞),
      C ∈ o.carrier ∧
      obstacleDist O (o.project q₁) p ≤ edist (o.project q₁) C + rem ∧
      edist q₁ C + rem ≤ pathLength γ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ⟪o.normal, γ.extend t⟫) (Icc 0 1) :=
    (continuous_const.inner γ.continuous_extend).continuousOn
  have hmem : o.offset ∈ Icc (⟪o.normal, γ.extend 0⟫) (⟪o.normal, γ.extend 1⟫) := by
    rw [Path.extend_zero, Path.extend_one]
    exact ⟨le_of_lt ((o.mem_oppOpenHalfPlane_iff q₁).mp hq₁),
      (o.mem_closedHalfPlane_iff p).mp hp⟩
  obtain ⟨t, htI, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont hmem
  let t₀ : unitInterval := ⟨t, htI⟩
  let C : Plane := γ t₀
  have hC : C ∈ o.carrier := by
    rw [o.mem_carrier_iff]
    change ⟪o.normal, γ t₀⟫ = o.offset
    rwa [← Path.extend_apply γ htI]
  let γ₁ : Path q₁ C := prefixPath γ t₀
  let γ₂ : Path C p := suffixPath γ t₀
  have hdisj : Disjoint O o.carrier :=
    o.disjoint_carrier_of_isOpen_subset_closedHalfPlane hO hOsub
  have hseg_avoid : AvoidsObstacles O (Path.segment (o.project q₁) C) := by
    rw [avoidsObstacles_iff]
    intro s hsO
    have hmem_o : Path.segment (o.project q₁) C s ∈ o.carrier := by
      rw [o.mem_carrier_iff]
      have hproj_eq : ⟪o.normal, o.project q₁⟫ = o.offset :=
        (o.mem_carrier_iff _).mp (o.project_mem q₁)
      have hC_eq : ⟪o.normal, C⟫ = o.offset := (o.mem_carrier_iff C).mp hC
      change ⟪o.normal, AffineMap.lineMap (o.project q₁) C (s : ℝ)⟫ = o.offset
      rw [AffineMap.lineMap_apply_module, inner_add_right, inner_smul_right, inner_smul_right,
        hproj_eq, hC_eq]
      ring
    exact Set.disjoint_left.mp hdisj hsO hmem_o
  have hγ₂_avoid : AvoidsObstacles O γ₂ := by
    rw [avoidsObstacles_iff]
    intro s
    obtain ⟨u, hu⟩ := range_suffixPath_subset γ t₀ ⟨s, rfl⟩
    exact hu ▸ (avoidsObstacles_iff O γ).mp hγ u
  let γ' : Path (o.project q₁) p := (Path.segment (o.project q₁) C).trans γ₂
  have hγ'_avoid : AvoidsObstacles O γ' := by
    rw [avoidsObstacles_iff]
    intro s
    rw [Path.trans_apply]
    split_ifs
    · exact (avoidsObstacles_iff O _).mp hseg_avoid _
    · exact (avoidsObstacles_iff O _).mp hγ₂_avoid _
  refine ⟨C, pathLength γ₂, hC, ?_, ?_⟩
  · calc
      obstacleDist O (o.project q₁) p ≤ pathLength γ' := obstacleDist_le γ' hγ'_avoid
      _ = pathLength (Path.segment (o.project q₁) C) + pathLength γ₂ := pathLength_trans _ _
      _ = edist (o.project q₁) C + pathLength γ₂ := by rw [pathLength_segment]
  · calc
      edist q₁ C + pathLength γ₂ ≤ pathLength γ₁ + pathLength γ₂ :=
        add_le_add_left (edist_le_pathLength γ₁) _
      _ = pathLength γ := (pathLength_eq_prefix_add_suffix γ t₀).symm

/-- Pointwise strict decrease for Lemma 4.10 / Lemma A.3: projecting `q₁ ∈ o.oppOpenHalfPlane`
onto `o.project q₁` strictly decreases finite obstacle-avoiding distance to any
`p ∈ o.closedHalfPlane`. -/
public theorem obstacle_halfplane_dist_lt (o : PlaneLine) {O : Set Plane} (hO : IsOpen O)
    (hOsub : O ⊆ o.closedHalfPlane) {q₁ p : Plane} (hq₁ : q₁ ∈ o.oppOpenHalfPlane)
    (hp : p ∈ o.closedHalfPlane) (hfin : obstacleDist O q₁ p < ⊤) :
    obstacleDist O (o.project q₁) p < obstacleDist O q₁ p := by
  have hq₁not : q₁ ∉ o.carrier := o.not_mem_carrier_of_mem_oppOpenHalfPlane hq₁
  have hle : obstacleDist O (o.project q₁) p ≤ obstacleDist O q₁ p := by
    refine le_obstacleDist fun γ hγ ↦ ?_
    obtain ⟨C, rem, hC, h1, h2⟩ := obstacle_crossing_shortcut o hO hOsub hq₁ hp γ hγ
    have hdle : edist (o.project q₁) C ≤ edist q₁ C := by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (o.dist_project_lt_of_not_mem hC hq₁not))
    exact h1.trans ((add_le_add_left hdle rem).trans h2)
  let M : ℝ := (obstacleDist O q₁ p).toReal + 1
  have hMpos : 0 < M := by positivity
  have hdpos : 0 < dist q₁ (o.project q₁) := by
    rw [dist_pos]
    intro heq
    exact hq₁not (heq ▸ o.project_mem q₁)
  let δ : ℝ := dist q₁ (o.project q₁) ^ 2 / (2 * M)
  have hδpos : 0 < δ := by positivity
  let η : ℝ := min δ 1
  have hηpos : 0 < η := lt_min hδpos zero_lt_one
  have hgap : obstacleDist O (o.project q₁) p + ENNReal.ofReal η ≤ obstacleDist O q₁ p := by
    refine le_obstacleDist fun γ hγ ↦ ?_
    by_cases hbig : ENNReal.ofReal M < pathLength γ
    · have hM_eq : ENNReal.ofReal M = obstacleDist O q₁ p + 1 := by
        dsimp only [M]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
          ENNReal.ofReal_toReal (ne_of_lt hfin), ENNReal.ofReal_one]
      calc
        obstacleDist O (o.project q₁) p + ENNReal.ofReal η
            ≤ obstacleDist O q₁ p + 1 :=
              add_le_add hle (by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
        _ = ENNReal.ofReal M := hM_eq.symm
        _ ≤ pathLength γ := hbig.le
    · push Not at hbig
      obtain ⟨C, rem, hC, h1, h2⟩ := obstacle_crossing_shortcut o hO hOsub hq₁ hp γ hγ
      have hed : edist q₁ C ≤ ENNReal.ofReal M :=
        (le_self_add.trans h2).trans hbig
      have hdist_le : dist q₁ C ≤ M := by
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff hMpos.le).mp hed
      have hsub_ge : δ ≤ dist q₁ C - dist (o.project q₁) C :=
        o.dist_sub_dist_project_ge hC hMpos hdist_le
      have hed_gap : edist (o.project q₁) C + ENNReal.ofReal η ≤ edist q₁ C := by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg hηpos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left δ 1])
      calc
        obstacleDist O (o.project q₁) p + ENNReal.ofReal η
            ≤ (edist (o.project q₁) C + rem) + ENNReal.ofReal η := add_le_add_left h1 _
        _ = (edist (o.project q₁) C + ENNReal.ofReal η) + rem := by ac_rfl
        _ ≤ edist q₁ C + rem := add_le_add_left hed_gap rem
        _ ≤ pathLength γ := h2
  have hη_ne_zero : ENNReal.ofReal η ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hηpos)
  have hfin2 : obstacleDist O (o.project q₁) p ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt hfin) hle
  exact lt_of_lt_of_le (ENNReal.lt_add_right hfin2 hη_ne_zero) hgap

/-- Lemma 4.10 / Lemma A.3 (sum form, `main.tex:215-218`, `495-511`): for `N ≥ 1` points
`p₁, ..., p_N` and open obstacle interiors `P₁, ..., P_k` lying in `o.closedHalfPlane`, projecting
any `q₁ ∈ o.oppOpenHalfPlane` with finite obstacle distances strictly decreases the total sum. -/
public theorem obstacle_halfplane_sum_lt (o : PlaneLine) {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane)
    (hP_open : ∀ j, IsOpen (P j))
    (hp_sub : ∀ i, p i ∈ o.closedHalfPlane)
    (hP_sub : ∀ j, P j ⊆ o.closedHalfPlane)
    {q₁ : Plane} (hq₁ : q₁ ∈ o.oppOpenHalfPlane)
    (hfin : ∀ i, obstacleDist (⋃ j, P j) q₁ (p i) < ⊤) :
    ∑ i : Fin N, obstacleDist (⋃ j, P j) (o.project q₁) (p i) <
      ∑ i : Fin N, obstacleDist (⋃ j, P j) q₁ (p i) := by
  have hO : IsOpen (⋃ j, P j) := isOpen_iUnion hP_open
  have hOsub : (⋃ j, P j) ⊆ o.closedHalfPlane := Set.iUnion_subset hP_sub
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact ennreal_sum_lt_sum_of_nonempty hne
    (fun i _ ↦ obstacle_halfplane_dist_lt o hO hOsub hq₁ (hp_sub i) (hfin i))
    (fun i _ ↦ hfin i)

/-- Lemma 4.10 / Lemma A.3 (minimizer localization): every finite-cost global minimizer `q` of the
obstacle-avoiding star sum must lie in `o.closedHalfPlane`. -/
public theorem obstacle_min_in_halfplane (o : PlaneLine) {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane)
    (hP_open : ∀ j, IsOpen (P j))
    (hp_sub : ∀ i, p i ∈ o.closedHalfPlane)
    (hP_sub : ∀ j, P j ⊆ o.closedHalfPlane)
    {q : Plane} (hfin : ∀ i, obstacleDist (⋃ j, P j) q (p i) < ⊤)
    (hmin : IsMinOn (fun x ↦ ∑ i : Fin N, obstacleDist (⋃ j, P j) x (p i)) Set.univ q) :
    q ∈ o.closedHalfPlane := by
  by_contra hnot
  have hqopp : q ∈ o.oppOpenHalfPlane := (o.not_mem_closedHalfPlane_iff q).mp hnot
  have hlt := obstacle_halfplane_sum_lt o hN p P hP_open hp_sub hP_sub hqopp hfin
  exact not_lt_of_ge (hmin (Set.mem_univ (o.project q))) hlt

/-- Theorem 4.11 / Theorem A.4 (`main.tex:221-226`, `513-554`, improvement step): for `N ≥ 1`
points `p₁, ..., p_N` and open obstacle interiors `P₁, ..., P_k`, any point `q₁` outside the
closed convex hull `C = closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j)` with finite obstacle
distances is strictly improved by a point `q₂ ∈ C` avoiding all obstacles. -/
public theorem obstacle_convexHull_sum_lt {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane)
    (hP_open : ∀ j, IsOpen (P j))
    {q₁ : Plane}
    (hq₁ : q₁ ∉ closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j))
    (hfin : ∀ i, obstacleDist (⋃ j, P j) q₁ (p i) < ⊤) :
    ∃ q₂ ∈ closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j),
      q₂ ∉ (⋃ j, P j) ∧
      ∑ i : Fin N, obstacleDist (⋃ j, P j) q₂ (p i) <
        ∑ i : Fin N, obstacleDist (⋃ j, P j) q₁ (p i) := by
  let S : Set Plane := Set.range p ∪ ⋃ j, P j
  let C : Set Plane := closedConvexHull ℝ S
  have hsubS : S ⊆ C := subset_closedConvexHull (𝕜 := ℝ) (s := S)
  have hne : C.Nonempty := ⟨p ⟨0, hN⟩, hsubS (Or.inl (Set.mem_range_self _))⟩
  obtain ⟨q₂, o, hq₂C, hproj, hCsub, hq₁opp, _⟩ :=
    exists_separating_line_of_not_mem_closed_convex hne isClosed_closedConvexHull
      (convex_closedConvexHull (𝕜 := ℝ) (s := S)) hq₁
  have hp_sub : ∀ i, p i ∈ o.closedHalfPlane := fun i ↦
    hCsub (hsubS (Or.inl (Set.mem_range_self i)))
  have hP_sub : ∀ j, P j ⊆ o.closedHalfPlane := fun j x hx ↦
    hCsub (hsubS (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
  have hdisj : Disjoint (⋃ j, P j) o.carrier :=
    o.disjoint_carrier_of_isOpen_subset_closedHalfPlane (isOpen_iUnion hP_open)
      (Set.iUnion_subset hP_sub)
  have hq₂_not : q₂ ∉ (⋃ j, P j) := fun hmem ↦
    Set.disjoint_left.mp hdisj hmem (hproj ▸ o.project_mem q₁)
  refine ⟨q₂, hq₂C, hq₂_not, ?_⟩
  rw [← hproj]
  exact obstacle_halfplane_sum_lt o hN p P hP_open hp_sub hP_sub hq₁opp hfin

/-- Theorem 4.11 / Theorem A.4 (minimizer localization): every finite-cost global minimizer of
the obstacle-avoiding star sum lies in `closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j)`. -/
public theorem obstacle_min_in_convexHull {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane)
    (hP_open : ∀ j, IsOpen (P j))
    {q : Plane}
    (hfin : ∀ i, obstacleDist (⋃ j, P j) q (p i) < ⊤)
    (hmin : IsMinOn (fun x ↦ ∑ i : Fin N, obstacleDist (⋃ j, P j) x (p i)) Set.univ q) :
    q ∈ closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j) := by
  by_contra hq
  obtain ⟨q₂, _, _, hlt⟩ := obstacle_convexHull_sum_lt hN p P hP_open hq hfin
  exact not_lt_of_ge (hmin (Set.mem_univ q₂)) hlt

/-- Theorem 4.11 / Theorem A.4 specialized to `TauCeti.SimplePolygon` obstacles: the convex hull
`C = convexHull ℝ (Set.range p ∪ ⋃ j, Set.range (P j).toPolygon.vertices)` is compact and closed,
and every finite-cost global minimizer of the obstacle-avoiding star sum lies in `C`. -/
public theorem obstacle_simplePolygon_min_in_convexHull {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → TauCeti.SimplePolygon ℝ Plane)
    {q : Plane}
    (hfin : ∀ i, obstacleDist (⋃ j, polygonInterior (P j)) q (p i) < ⊤)
    (hmin : IsMinOn (fun x ↦ ∑ i : Fin N, obstacleDist (⋃ j, polygonInterior (P j)) x (p i))
      Set.univ q) :
    q ∈ convexHull ℝ (Set.range p ∪ ⋃ j, Set.range (P j).toPolygon.vertices) := by
  let V : Set Plane := Set.range p ∪ ⋃ j, Set.range (P j).toPolygon.vertices
  have hfinV : V.Finite :=
    (Set.finite_range p).union (Set.finite_iUnion fun j ↦ Set.finite_range _)
  have hclosedV : IsClosed (convexHull ℝ V) := (hfinV.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hsub : Set.range p ∪ ⋃ j, polygonInterior (P j) ⊆ convexHull ℝ V := by
    rintro x (⟨i, rfl⟩ | hx)
    · exact subset_convexHull ℝ V (Or.inl (Set.mem_range_self i))
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨j, hxj⟩ := hx
      have h1 : x ∈ convexHull ℝ (Set.range (P j).toPolygon.vertices) :=
        polygonInterior_subset_convexHull_vertices (P j) hxj
      exact convexHull_mono (fun y hy ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)) h1
  have hcl_sub : closedConvexHull ℝ (Set.range p ∪ ⋃ j, polygonInterior (P j)) ⊆ convexHull ℝ V :=
    closedConvexHull_min hsub (convex_convexHull ℝ V) hclosedV
  exact hcl_sub (obstacle_min_in_convexHull hN p (fun j ↦ polygonInterior (P j))
    (fun j ↦ isOpen_polygonInterior (P j)) hfin hmin)

/-! ### Section 4.3 / Appendix A.3: Bounding in Weighted Regions -/

/-- Prepend a single exterior segment `x → y` onto a `WeightedPolygonalPath P y z`. -/
private def WeightedPolygonalPath.consExt {k : ℕ} {P : Fin k → Set Plane} {y z : Plane}
    (x : Plane) (hseg : openSegment ℝ x y ⊆ (⋃ j, P j)ᶜ) (γ : WeightedPolygonalPath P y z) :
    WeightedPolygonalPath P x z where
  numSegs := γ.numSegs + 1
  verts := Fin.cons x γ.verts
  segRegion := Fin.cons none γ.segRegion
  start_eq := rfl
  end_eq := by
    have hlast : Fin.last (γ.numSegs + 1) = (Fin.last γ.numSegs).succ := rfl
    rw [hlast, Fin.cons_succ]
    exact γ.end_eq
  seg_valid i := by
    refine Fin.cases ?_ ?_ i
    · simpa [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, γ.start_eq] using hseg
    · intro j
      simpa [Fin.cons_succ, Fin.castSucc_succ] using γ.seg_valid j

private theorem weightedPathCost_consExt {k : ℕ} {P : Fin k → Set Plane} {y z : Plane}
    (w : Fin k → ℝ≥0) (x : Plane) (hseg : openSegment ℝ x y ⊆ (⋃ j, P j)ᶜ)
    (γ : WeightedPolygonalPath P y z) :
    weightedPathCost w (γ.consExt x hseg) = edist x y + weightedPathCost w γ := by
  rw [weightedPathCost_eq, weightedPathCost_eq]
  change (∑ i : Fin (γ.numSegs + 1),
      (regionWeight w ((Fin.cons none γ.segRegion : Fin _ → Option (Fin k)) i) : ℝ≥0∞) *
        edist ((Fin.cons x γ.verts : Fin _ → Plane) i.castSucc)
          ((Fin.cons x γ.verts : Fin _ → Plane) i.succ)) =
    edist x y + ∑ i : Fin γ.numSegs,
      (regionWeight w (γ.segRegion i) : ℝ≥0∞) * edist (γ.verts i.castSucc) (γ.verts i.succ)
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, regionWeight_none, γ.start_eq]

/-- Cast the start point of a `WeightedPolygonalPath` along an equality `x = y`. -/
private def WeightedPolygonalPath.castStart {k : ℕ} {P : Fin k → Set Plane} {x y z : Plane}
    (h : x = y) (γ : WeightedPolygonalPath P y z) : WeightedPolygonalPath P x z where
  numSegs := γ.numSegs
  verts := γ.verts
  segRegion := γ.segRegion
  start_eq := γ.start_eq.trans h.symm
  end_eq := γ.end_eq
  seg_valid := γ.seg_valid

private theorem weightedPathCost_castStart {k : ℕ} {P : Fin k → Set Plane} {x y z : Plane}
    (w : Fin k → ℝ≥0) (h : x = y) (γ : WeightedPolygonalPath P y z) :
    weightedPathCost w (γ.castStart h) = weightedPathCost w γ := by
  rw [weightedPathCost_eq, weightedPathCost_eq]; rfl

/-- Drop the first `r` segments of a `WeightedPolygonalPath P x y`. -/
private def WeightedPolygonalPath.drop {k : ℕ} {P : Fin k → Set Plane} {x y : Plane}
    (γ : WeightedPolygonalPath P x y) (r : ℕ) (hr : r ≤ γ.numSegs) :
    WeightedPolygonalPath P (γ.verts ⟨r, Nat.lt_succ_of_le hr⟩) y where
  numSegs := γ.numSegs - r
  verts i := γ.verts ⟨r + i.1, by omega⟩
  segRegion i := γ.segRegion ⟨r + i.1, by omega⟩
  start_eq := by simp
  end_eq := by
    have heq : (⟨r + (γ.numSegs - r), by omega⟩ : Fin (γ.numSegs + 1)) = Fin.last γ.numSegs := by
      ext; dsimp [Fin.last]; omega
    simpa [Fin.last, heq] using γ.end_eq
  seg_valid i := by
    have hcast : (⟨r + i.castSucc.1, by omega⟩ : Fin (γ.numSegs + 1)) =
        (⟨r + i.1, by omega⟩ : Fin γ.numSegs).castSucc := by
      ext; rfl
    have hsucc : (⟨r + i.succ.1, by omega⟩ : Fin (γ.numSegs + 1)) =
        (⟨r + i.1, by omega⟩ : Fin γ.numSegs).succ := by
      ext; simp [Fin.succ]; omega
    rw [hcast, hsucc]
    exact γ.seg_valid ⟨r + i.1, by omega⟩

private theorem weightedPathCost_drop {k : ℕ} {P : Fin k → Set Plane} {x y : Plane}
    (w : Fin k → ℝ≥0) (γ : WeightedPolygonalPath P x y) (r : ℕ) (hr : r ≤ γ.numSegs) :
    weightedPathCost w (γ.drop r hr) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ r ≤ i.1),
        (regionWeight w (γ.segRegion i) : ℝ≥0∞) * edist (γ.verts i.castSucc) (γ.verts i.succ) := by
  rw [weightedPathCost_eq]
  dsimp only [WeightedPolygonalPath.drop]
  refine Finset.sum_nbij (fun i : Fin (γ.numSegs - r) ↦ (⟨r + i.1, by omega⟩ : Fin γ.numSegs))
    ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i _ j _ hij
    ext
    have hval := congrArg Fin.val hij
    dsimp at hval
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1 - r, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext; dsimp; omega
  · intro i _
    have hcast : (⟨r + i.castSucc.1, by omega⟩ : Fin (γ.numSegs + 1)) =
        (⟨r + i.1, by omega⟩ : Fin γ.numSegs).castSucc := by
      ext; rfl
    have hsucc : (⟨r + i.succ.1, by omega⟩ : Fin (γ.numSegs + 1)) =
        (⟨r + i.1, by omega⟩ : Fin γ.numSegs).succ := by
      ext; simp [Fin.succ]; omega
    rw [hcast, hsucc]

/-- Helper: every point on `openSegment ℝ a b` where `a, b ∈ o.oppOpenHalfPlane` lies in
`o.oppOpenHalfPlane`. -/
private theorem openSegment_subset_oppOpenHalfPlane (o : PlaneLine) {a b : Plane}
    (ha : a ∈ o.oppOpenHalfPlane) (hb : b ∈ o.oppOpenHalfPlane) :
    openSegment ℝ a b ⊆ o.oppOpenHalfPlane := by
  rintro x ⟨u, v, hu, hv, huv, rfl⟩
  rw [o.mem_oppOpenHalfPlane_iff, inner_add_right, inner_smul_right, inner_smul_right]
  have ha' : ⟪o.normal, a⟫ < o.offset := (o.mem_oppOpenHalfPlane_iff a).mp ha
  have hb' : ⟪o.normal, b⟫ < o.offset := (o.mem_oppOpenHalfPlane_iff b).mp hb
  have h1 : u * ⟪o.normal, a⟫ < u * o.offset := mul_lt_mul_of_pos_left ha' hu
  have h2 : v * ⟪o.normal, b⟫ < v * o.offset := mul_lt_mul_of_pos_left hb' hv
  calc
    u * ⟪o.normal, a⟫ + v * ⟪o.normal, b⟫ < u * o.offset + v * o.offset := add_lt_add h1 h2
    _ = (u + v) * o.offset := by ring
    _ = o.offset := by rw [huv, one_mul]

/-- Helper: if `a ∈ o.carrier` and `b ∈ o.oppOpenHalfPlane`, then `openSegment ℝ a b` lies
strictly in `o.oppOpenHalfPlane`. -/
private theorem openSegment_carrier_opp_subset (o : PlaneLine) {a b : Plane}
    (ha : a ∈ o.carrier) (hb : b ∈ o.oppOpenHalfPlane) :
    openSegment ℝ a b ⊆ o.oppOpenHalfPlane := by
  rintro x ⟨u, v, hu, hv, huv, rfl⟩
  rw [o.mem_oppOpenHalfPlane_iff, inner_add_right, inner_smul_right, inner_smul_right,
    (o.mem_carrier_iff a).mp ha]
  have hb' : ⟪o.normal, b⟫ < o.offset := (o.mem_oppOpenHalfPlane_iff b).mp hb
  have h2 : v * ⟪o.normal, b⟫ < v * o.offset := mul_lt_mul_of_pos_left hb' hv
  calc
    u * o.offset + v * ⟪o.normal, b⟫ < u * o.offset + v * o.offset := add_lt_add_right h2 _
    _ = (u + v) * o.offset := by ring
    _ = o.offset := by rw [huv, one_mul]

/-- Helper: if `C = (1 - t) • a + t • b` with `0 < t < 1`, then
`openSegment ℝ C b ⊆ openSegment ℝ a b`. -/
private theorem openSegment_right_sub_subset {a b : Plane} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    openSegment ℝ ((1 - t) • a + t • b) b ⊆ openSegment ℝ a b := by
  rintro x ⟨u, v, hu, hv, huv, rfl⟩
  refine ⟨u * (1 - t), u * t + v, mul_pos hu (sub_pos.mpr ht1), by positivity, by linarith, ?_⟩
  module

/-- Helper: exact collinear additivity `edist a C + edist C b = edist a b` when
`C = (1 - t) • a + t • b` with `0 ≤ t ≤ 1`. -/
private theorem edist_add_edist_of_lineMap {a b : Plane} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    edist a ((1 - t) • a + t • b) + edist ((1 - t) • a + t • b) b = edist a b := by
  have h1 : a - ((1 - t) • a + t • b) = t • (a - b) := by module
  have h2 : ((1 - t) • a + t • b) - b = (1 - t) • (a - b) := by module
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  congr 1
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
  ring

/-- Helper: every `WeightedPolygonalPath` from `q₁ ∈ o.oppOpenHalfPlane` to `p ∈ o.closedHalfPlane`
crosses `o` at some `C ∈ o.carrier` and for every `η > 0` induces a `WeightedPolygonalPath` from
`o.project q₁` to `p` whose cost is bounded by
`ENNReal.ofReal (2 * η) + edist (o.project q₁) C + rem`, while the original cost is at least
`edist q₁ C + rem`. -/
private theorem weighted_crossing_shortcut (o : PlaneLine) {k : ℕ} (P : Fin k → Set Plane)
    (w : Fin k → ℝ≥0) (hP_sub : ∀ j, P j ⊆ o.closedHalfPlane)
    {q₁ p : Plane} (hq₁ : q₁ ∈ o.oppOpenHalfPlane) (hp : p ∈ o.closedHalfPlane)
    (γ : WeightedPolygonalPath P q₁ p) :
    ∃ (C : Plane) (rem : ℝ≥0∞),
      C ∈ o.carrier ∧
      edist q₁ C + rem ≤ weightedPathCost w γ ∧
      ∀ η : ℝ, 0 < η →
        weightedDist P w (o.project q₁) p ≤
          ENNReal.ofReal (2 * η) + edist (o.project q₁) C + rem := by
  classical
  have hex : ∃ r : ℕ, ∃ hr : r ≤ γ.numSegs, γ.verts ⟨r, Nat.lt_succ_of_le hr⟩ ∈ o.closedHalfPlane :=
    ⟨γ.numSegs, le_rfl, by
      have hlast : (⟨γ.numSegs, Nat.lt_succ_of_le le_rfl⟩ : Fin (γ.numSegs + 1)) =
          Fin.last γ.numSegs := rfl
      rw [hlast, γ.end_eq]
      exact hp⟩
  let r : ℕ := Nat.find hex
  obtain ⟨hr_le, hr_mem⟩ := Nat.find_spec hex
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hidx0 : (⟨r, Nat.lt_succ_of_le hr_le⟩ : Fin (γ.numSegs + 1)) = 0 := by
      ext; exact hr0
    have hv0 : γ.verts 0 ∈ o.closedHalfPlane := hidx0 ▸ hr_mem
    rw [γ.start_eq] at hv0
    exact not_lt_of_ge ((o.mem_closedHalfPlane_iff q₁).mp hv0)
      ((o.mem_oppOpenHalfPlane_iff q₁).mp hq₁)
  have hlt_opp : ∀ s : ℕ, (hs : s < r) →
      γ.verts ⟨s, by omega⟩ ∈ o.oppOpenHalfPlane := by
    intro s hs
    have hnot := Nat.find_min hex hs
    push Not at hnot
    exact (o.not_mem_closedHalfPlane_iff _).mp (hnot (by omega))
  let vPrev : Plane := γ.verts ⟨r - 1, by omega⟩
  let vCurr : Plane := γ.verts ⟨r, by omega⟩
  have hvPrev : vPrev ∈ o.oppOpenHalfPlane := hlt_opp (r - 1) (by omega)
  have hvCurr : vCurr ∈ o.closedHalfPlane := hr_mem
  have hvPrev_lt : ⟪o.normal, vPrev⟫ < o.offset := (o.mem_oppOpenHalfPlane_iff vPrev).mp hvPrev
  have hvCurr_ge : o.offset ≤ ⟪o.normal, vCurr⟫ := (o.mem_closedHalfPlane_iff vCurr).mp hvCurr
  let a : ℝ := ⟪o.normal, vPrev⟫
  let b : ℝ := ⟪o.normal, vCurr⟫
  have hab : a < b := lt_of_lt_of_le hvPrev_lt hvCurr_ge
  let t : ℝ := (o.offset - a) / (b - a)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hvPrev_lt) (sub_pos.mpr hab)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hvCurr_ge])
  let C : Plane := (1 - t) • vPrev + t • vCurr
  have hC : C ∈ o.carrier := by
    rw [o.mem_carrier_iff]
    change ⟪o.normal, (1 - t) • vPrev + t • vCurr⟫ = o.offset
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    change (1 - t) * a + t * b = o.offset
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    dsimp only [t]
    field_simp [hba]
    ring
  have hcross_idx : r - 1 < γ.numSegs := by omega
  let iCross : Fin γ.numSegs := ⟨r - 1, hcross_idx⟩
  have hcross_cast : γ.verts iCross.castSucc = vPrev := rfl
  have hcross_succ : γ.verts iCross.succ = vCurr := by
    congr 1; ext; dsimp [iCross]; omega
  have hcross_none : γ.segRegion iCross = none := by
    cases hreg : γ.segRegion iCross with
    | none => rfl
    | some j =>
      exfalso
      have hvalid := γ.seg_valid iCross
      rw [hreg, hcross_cast, hcross_succ] at hvalid
      let u : Plane := (1 - t / 2) • vPrev + (t / 2) • vCurr
      have hu_seg : u ∈ openSegment ℝ vPrev vCurr :=
        ⟨1 - t / 2, t / 2, by linarith, by linarith, by ring, rfl⟩
      have hu_H : o.offset ≤ ⟪o.normal, (1 - t / 2) • vPrev + (t / 2) • vCurr⟫ :=
        (o.mem_closedHalfPlane_iff u).mp (hP_sub j (hvalid hu_seg))
      rw [inner_add_right, inner_smul_right, inner_smul_right] at hu_H
      change o.offset ≤ (1 - t / 2) * a + (t / 2) * b at hu_H
      have hval : (1 - t / 2) * a + (t / 2) * b = (a + o.offset) / 2 := by
        have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
        dsimp only [t]
        field_simp [hba]
        ring
      change a < o.offset at hvPrev_lt
      linarith
  have hcross_ext : openSegment ℝ vPrev vCurr ⊆ (⋃ j, P j)ᶜ := by
    have hvalid := γ.seg_valid iCross
    rw [hcross_none, hcross_cast, hcross_succ] at hvalid
    exact hvalid
  let suffixTail : ℝ≥0∞ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ r ≤ i.1),
      (regionWeight w (γ.segRegion i) : ℝ≥0∞) * edist (γ.verts i.castSucc) (γ.verts i.succ)
  let rem : ℝ≥0∞ := edist C vCurr + suffixTail
  have hprefix_ge : edist q₁ vPrev ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < r - 1),
        (regionWeight w (γ.segRegion i) : ℝ≥0∞) * edist (γ.verts i.castSucc) (γ.verts i.succ) := by
    have htri : ∀ m : ℕ, (hm : m ≤ r - 1) →
        edist (γ.verts 0) (γ.verts ⟨m, by omega⟩) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < m),
            (regionWeight w (γ.segRegion i) : ℝ≥0∞) *
              edist (γ.verts i.castSucc) (γ.verts i.succ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep_cost :
            edist (γ.verts ⟨m, by omega⟩) (γ.verts ⟨m + 1, by omega⟩) ≤
              (regionWeight w (γ.segRegion ⟨m, by omega⟩) : ℝ≥0∞) *
                edist (γ.verts ⟨m, by omega⟩) (γ.verts ⟨m + 1, by omega⟩) := by
          by_cases heq : γ.verts ⟨m, by omega⟩ = γ.verts ⟨m + 1, by omega⟩
          · simp [heq]
          · cases hreg : γ.segRegion ⟨m, by omega⟩ with
            | none => simp [regionWeight_none]
            | some j =>
              exfalso
              have hvalid := γ.seg_valid ⟨m, by omega⟩
              rw [hreg] at hvalid
              have hmid : (1 / 2 : ℝ) • γ.verts ⟨m, by omega⟩ +
                  (1 / 2 : ℝ) • γ.verts ⟨m + 1, by omega⟩ ∈
                  openSegment ℝ (γ.verts ⟨m, by omega⟩) (γ.verts ⟨m + 1, by omega⟩) :=
                ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
              have hmid_opp : (1 / 2 : ℝ) • γ.verts ⟨m, by omega⟩ +
                  (1 / 2 : ℝ) • γ.verts ⟨m + 1, by omega⟩ ∈ o.oppOpenHalfPlane :=
                openSegment_subset_oppOpenHalfPlane o (hlt_opp m (by omega))
                  (hlt_opp (m + 1) (by omega)) hmid
              exact not_lt_of_ge ((o.mem_closedHalfPlane_iff _).mp (hP_sub j (hvalid hmid)))
                ((o.mem_oppOpenHalfPlane_iff _).mp hmid_opp)
        have hfilt :
            Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < m + 1) =
              insert ⟨m, by omega⟩
                (Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < m)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, by omega⟩ : Fin γ.numSegs) ∉
            Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem]
        calc
          edist (γ.verts 0) (γ.verts ⟨m + 1, by omega⟩)
              ≤ edist (γ.verts 0) (γ.verts ⟨m, by omega⟩) +
                  edist (γ.verts ⟨m, by omega⟩) (γ.verts ⟨m + 1, by omega⟩) :=
                edist_triangle _ _ _
          _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < m),
                (regionWeight w (γ.segRegion i) : ℝ≥0∞) *
                  edist (γ.verts i.castSucc) (γ.verts i.succ)) +
                (regionWeight w (γ.segRegion ⟨m, by omega⟩) : ℝ≥0∞) *
                  edist (γ.verts ⟨m, by omega⟩) (γ.verts ⟨m + 1, by omega⟩) :=
                add_le_add (ih (by omega)) hstep_cost
          _ = (regionWeight w (γ.segRegion ⟨m, by omega⟩) : ℝ≥0∞) *
                edist (γ.verts ⟨m, by omega⟩) (γ.verts ⟨m + 1, by omega⟩) +
                ∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < m),
                  (regionWeight w (γ.segRegion i) : ℝ≥0∞) *
                    edist (γ.verts i.castSucc) (γ.verts i.succ) := add_comm _ _
    simpa [γ.start_eq, vPrev] using htri (r - 1) le_rfl
  have hlower : edist q₁ C + rem ≤ weightedPathCost w γ := by
    have hpart :
        weightedPathCost w γ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < r - 1),
            (regionWeight w (γ.segRegion i) : ℝ≥0∞) *
              edist (γ.verts i.castSucc) (γ.verts i.succ)) +
          ((regionWeight w (γ.segRegion iCross) : ℝ≥0∞) *
            edist (γ.verts iCross.castSucc) (γ.verts iCross.succ)) +
          suffixTail := by
      rw [weightedPathCost_eq]
      dsimp only [suffixTail]
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin γ.numSegs ↦ i.1 < r)
        (fun i ↦ (regionWeight w (γ.segRegion i) : ℝ≥0∞) *
          edist (γ.verts i.castSucc) (γ.verts i.succ))).symm
      have hge : Finset.univ.filter (fun i : Fin γ.numSegs ↦ ¬ i.1 < r) =
          Finset.univ.filter (fun i : Fin γ.numSegs ↦ r ≤ i.1) := by
        ext i; simp [not_lt]
      have hlt_eq : Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < r) =
          insert iCross (Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < r - 1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, iCross]
        omega
      have hni : iCross ∉ Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < r - 1) := by
        simp [iCross]
      rw [h1, hge, hlt_eq, Finset.sum_insert hni]
      ac_rfl
    have hcross_term :
        (regionWeight w (γ.segRegion iCross) : ℝ≥0∞) *
          edist (γ.verts iCross.castSucc) (γ.verts iCross.succ) =
        edist vPrev C + edist C vCurr := by
      rw [hcross_none, hcross_cast, hcross_succ, regionWeight_none, ENNReal.coe_one, one_mul]
      exact (edist_add_edist_of_lineMap ht0.le ht1).symm
    rw [hpart, hcross_term]
    dsimp only [rem]
    calc
      edist q₁ C + (edist C vCurr + suffixTail)
          ≤ (edist q₁ vPrev + edist vPrev C) + (edist C vCurr + suffixTail) :=
            add_le_add_left (edist_triangle q₁ vPrev C) _
      _ = edist q₁ vPrev + (edist vPrev C + edist C vCurr) + suffixTail := by ac_rfl
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin γ.numSegs ↦ i.1 < r - 1),
            (regionWeight w (γ.segRegion i) : ℝ≥0∞) *
              edist (γ.verts i.castSucc) (γ.verts i.succ)) +
          (edist vPrev C + edist C vCurr) + suffixTail :=
            add_le_add_left (add_le_add_left hprefix_ge _) _
  refine ⟨C, rem, hC, hlower, ?_⟩
  intro η hη
  have hnorm_pos : 0 < ‖o.normal‖ := norm_pos_iff.mpr o.normal_ne_zero
  let shift : Plane := (η / ‖o.normal‖) • o.normal
  have hshift_norm : ‖shift‖ = η := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hne : ‖o.normal‖ ≠ 0 := ne_of_gt hnorm_pos
    field_simp [hne]
  have hshift_inner : ⟪o.normal, shift⟫ = η * ‖o.normal‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hne : ‖o.normal‖ ≠ 0 := ne_of_gt hnorm_pos
    field_simp [hne]
  let q₂ : Plane := o.project q₁
  let q₂' : Plane := q₂ - shift
  let C' : Plane := C - shift
  have hq₂'_opp : q₂' ∈ o.oppOpenHalfPlane := by
    rw [o.mem_oppOpenHalfPlane_iff]
    change ⟪o.normal, q₂ - shift⟫ < o.offset
    rw [inner_sub_right, (o.mem_carrier_iff q₂).mp (o.project_mem q₁), hshift_inner]
    have : 0 < η * ‖o.normal‖ := by positivity
    linarith
  have hC'_opp : C' ∈ o.oppOpenHalfPlane := by
    rw [o.mem_oppOpenHalfPlane_iff]
    change ⟪o.normal, C - shift⟫ < o.offset
    rw [inner_sub_right, (o.mem_carrier_iff C).mp hC, hshift_inner]
    have : 0 < η * ‖o.normal‖ := by positivity
    linarith
  have hopp_ext : o.oppOpenHalfPlane ⊆ (⋃ j, P j)ᶜ := by
    intro x hx hxU
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨j, hxj⟩ := hxU
    exact not_lt_of_ge ((o.mem_closedHalfPlane_iff x).mp (hP_sub j hxj))
      ((o.mem_oppOpenHalfPlane_iff x).mp hx)
  have hseg1 : openSegment ℝ q₂ q₂' ⊆ (⋃ j, P j)ᶜ :=
    (openSegment_carrier_opp_subset o (o.project_mem q₁) hq₂'_opp).trans hopp_ext
  have hseg2 : openSegment ℝ q₂' C' ⊆ (⋃ j, P j)ᶜ :=
    (openSegment_subset_oppOpenHalfPlane o hq₂'_opp hC'_opp).trans hopp_ext
  have hseg3 : openSegment ℝ C' C ⊆ (⋃ j, P j)ᶜ := by
    rw [openSegment_symm]
    exact (openSegment_carrier_opp_subset o hC hC'_opp).trans hopp_ext
  have hd1 : edist q₂ q₂' = ENNReal.ofReal η := by
    rw [edist_dist, dist_eq_norm]
    have : q₂ - q₂' = shift := by simp [q₂']
    rw [this, hshift_norm]
  have hd2 : edist q₂' C' = edist q₂ C := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have : q₂' - C' = q₂ - C := by simp only [q₂', C']; abel
    rw [this]
  have hd3 : edist C' C = ENNReal.ofReal η := by
    rw [edist_dist, dist_eq_norm]
    have : C' - C = -shift := by simp [C']
    rw [this, norm_neg, hshift_norm]
  have h2η : ENNReal.ofReal η + ENNReal.ofReal η = ENNReal.ofReal (2 * η) := by
    rw [← ENNReal.ofReal_add hη.le hη.le]
    congr 1; ring
  let tailPath : WeightedPolygonalPath P vCurr p := γ.drop r hr_le
  have htail_cost : weightedPathCost w tailPath = suffixTail := weightedPathCost_drop w γ r hr_le
  rcases eq_or_lt_of_le ht1 with hteq | htlt
  · have hCeq : C = vCurr := by simp [C, hteq]
    let pathC : WeightedPolygonalPath P C p := tailPath.castStart hCeq
    have hpathC_cost : weightedPathCost w pathC = rem := by
      rw [weightedPathCost_castStart, htail_cost]
      simp [rem, hCeq]
    let γ' : WeightedPolygonalPath P q₂ p :=
      ((pathC.consExt C' hseg3).consExt q₂' hseg2).consExt q₂ hseg1
    calc
      weightedDist P w q₂ p ≤ weightedPathCost w γ' := weightedDist_le w γ'
      _ = edist q₂ q₂' + (edist q₂' C' + (edist C' C + weightedPathCost w pathC)) := by
            simp only [γ', weightedPathCost_consExt]
      _ = ENNReal.ofReal η + (edist q₂ C + (ENNReal.ofReal η + rem)) := by
            rw [hd1, hd2, hd3, hpathC_cost]
      _ = ENNReal.ofReal (2 * η) + edist q₂ C + rem := by
            rw [← h2η]; ac_rfl
  · have hseg4 : openSegment ℝ C vCurr ⊆ (⋃ j, P j)ᶜ :=
      (openSegment_right_sub_subset ht0 htlt).trans hcross_ext
    let pathC : WeightedPolygonalPath P C p := tailPath.consExt C hseg4
    have hpathC_cost : weightedPathCost w pathC = rem := by
      rw [weightedPathCost_consExt, htail_cost]
    let γ' : WeightedPolygonalPath P q₂ p :=
      ((pathC.consExt C' hseg3).consExt q₂' hseg2).consExt q₂ hseg1
    calc
      weightedDist P w q₂ p ≤ weightedPathCost w γ' := weightedDist_le w γ'
      _ = edist q₂ q₂' + (edist q₂' C' + (edist C' C + weightedPathCost w pathC)) := by
            simp only [γ', weightedPathCost_consExt]
      _ = ENNReal.ofReal η + (edist q₂ C + (ENNReal.ofReal η + rem)) := by
            rw [hd1, hd2, hd3, hpathC_cost]
      _ = ENNReal.ofReal (2 * η) + edist q₂ C + rem := by
            rw [← h2η]; ac_rfl

/-- Pointwise strict decrease for Lemma 4.13 / Lemma A.5: projecting `q₁ ∈ o.oppOpenHalfPlane`
onto `o.project q₁` strictly decreases finite weighted-region distance to any
`p ∈ o.closedHalfPlane`. -/
public theorem weighted_halfplane_dist_lt (o : PlaneLine) {k : ℕ} (P : Fin k → Set Plane)
    (w : Fin k → ℝ≥0) (hP_sub : ∀ j, P j ⊆ o.closedHalfPlane)
    {q₁ p : Plane} (hq₁ : q₁ ∈ o.oppOpenHalfPlane) (hp : p ∈ o.closedHalfPlane)
    (hfin : weightedDist P w q₁ p < ⊤) :
    weightedDist P w (o.project q₁) p < weightedDist P w q₁ p := by
  have hq₁not : q₁ ∉ o.carrier := o.not_mem_carrier_of_mem_oppOpenHalfPlane hq₁
  have hle : weightedDist P w (o.project q₁) p ≤ weightedDist P w q₁ p := by
    refine le_weightedDist fun γ ↦ ?_
    obtain ⟨C, rem, hC, hlow, hup⟩ := weighted_crossing_shortcut o P w hP_sub hq₁ hp γ
    have hdle : edist (o.project q₁) C ≤ edist q₁ C := by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (o.dist_project_lt_of_not_mem hC hq₁not))
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hηpos : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    have hstep := hup ((ε : ℝ) / 2) hηpos
    have h2η : ENNReal.ofReal (2 * ((ε : ℝ) / 2)) = (ε : ℝ≥0∞) := by
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_coe_nnreal]
    rw [h2η] at hstep
    calc
      weightedDist P w (o.project q₁) p
          ≤ (ε : ℝ≥0∞) + edist (o.project q₁) C + rem := hstep
      _ = (edist (o.project q₁) C + rem) + (ε : ℝ≥0∞) := by ac_rfl
      _ ≤ (edist q₁ C + rem) + (ε : ℝ≥0∞) := add_le_add_left (add_le_add_left hdle rem) _
      _ ≤ weightedPathCost w γ + (ε : ℝ≥0∞) := add_le_add_left hlow _
  let M : ℝ := (weightedDist P w q₁ p).toReal + 1
  have hMpos : 0 < M := by positivity
  have hdpos : 0 < dist q₁ (o.project q₁) := by
    rw [dist_pos]
    intro heq
    exact hq₁not (heq ▸ o.project_mem q₁)
  let δ : ℝ := dist q₁ (o.project q₁) ^ 2 / (2 * M)
  have hδpos : 0 < δ := by positivity
  let ηGap : ℝ := min (δ / 2) 1
  have hηGap_pos : 0 < ηGap := lt_min (half_pos hδpos) zero_lt_one
  have hgap : weightedDist P w (o.project q₁) p + ENNReal.ofReal ηGap ≤ weightedDist P w q₁ p := by
    refine le_weightedDist fun γ ↦ ?_
    by_cases hbig : ENNReal.ofReal M < weightedPathCost w γ
    · have hM_eq : ENNReal.ofReal M = weightedDist P w q₁ p + 1 := by
        dsimp only [M]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
          ENNReal.ofReal_toReal (ne_of_lt hfin), ENNReal.ofReal_one]
      calc
        weightedDist P w (o.project q₁) p + ENNReal.ofReal ηGap
            ≤ weightedDist P w q₁ p + 1 :=
              add_le_add hle (by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
        _ = ENNReal.ofReal M := hM_eq.symm
        _ ≤ weightedPathCost w γ := hbig.le
    · push Not at hbig
      obtain ⟨C, rem, hC, hlow, hup⟩ := weighted_crossing_shortcut o P w hP_sub hq₁ hp γ
      have hed : edist q₁ C ≤ ENNReal.ofReal M :=
        (le_self_add.trans hlow).trans hbig
      have hdist_le : dist q₁ C ≤ M := by
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff hMpos.le).mp hed
      have hsub_ge : δ ≤ dist q₁ C - dist (o.project q₁) C :=
        o.dist_sub_dist_project_ge hC hMpos hdist_le
      have hstep := hup (δ / 4) (by positivity)
      have hcomb : ENNReal.ofReal (2 * (δ / 4)) + edist (o.project q₁) C + ENNReal.ofReal ηGap ≤
          edist q₁ C := by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_add (by positivity) dist_nonneg,
          ← ENNReal.ofReal_add (by positivity) hηGap_pos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (δ / 2) 1])
      calc
        weightedDist P w (o.project q₁) p + ENNReal.ofReal ηGap
            ≤ (ENNReal.ofReal (2 * (δ / 4)) + edist (o.project q₁) C + rem) +
                ENNReal.ofReal ηGap := add_le_add_left hstep _
        _ = (ENNReal.ofReal (2 * (δ / 4)) + edist (o.project q₁) C +
              ENNReal.ofReal ηGap) + rem := by
              ac_rfl
        _ ≤ edist q₁ C + rem := add_le_add_left hcomb rem
        _ ≤ weightedPathCost w γ := hlow
  have hη_ne_zero : ENNReal.ofReal ηGap ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hηGap_pos)
  have hfin2 : weightedDist P w (o.project q₁) p ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt hfin) hle
  exact lt_of_lt_of_le (ENNReal.lt_add_right hfin2 hη_ne_zero) hgap

/-- Lemma 4.13 / Lemma A.5 (sum form, `main.tex:236-240`, `558-578`): if `p₁, ..., p_N` (`N ≥ 1`)
and weighted regions `P₁, ..., P_k` lie in `o.closedHalfPlane`, then projecting any
`q₁ ∈ o.oppOpenHalfPlane` with finite weighted distances strictly decreases the weighted sum. -/
public theorem weighted_halfplane_sum_lt (o : PlaneLine) {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane) (w : Fin k → ℝ≥0)
    (hp_sub : ∀ i, p i ∈ o.closedHalfPlane)
    (hP_sub : ∀ j, P j ⊆ o.closedHalfPlane)
    {q₁ : Plane} (hq₁ : q₁ ∈ o.oppOpenHalfPlane)
    (hfin : ∀ i, weightedDist P w q₁ (p i) < ⊤) :
    ∑ i : Fin N, weightedDist P w (o.project q₁) (p i) <
      ∑ i : Fin N, weightedDist P w q₁ (p i) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact ennreal_sum_lt_sum_of_nonempty hne
    (fun i _ ↦ weighted_halfplane_dist_lt o P w hP_sub hq₁ (hp_sub i) (hfin i))
    (fun i _ ↦ hfin i)

/-- Lemma 4.13 / Lemma A.5 (minimizer localization): every finite-cost global minimizer of the
weighted-region star sum must lie in `o.closedHalfPlane`. -/
public theorem weighted_min_in_halfplane (o : PlaneLine) {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane) (w : Fin k → ℝ≥0)
    (hp_sub : ∀ i, p i ∈ o.closedHalfPlane)
    (hP_sub : ∀ j, P j ⊆ o.closedHalfPlane)
    {q : Plane} (hfin : ∀ i, weightedDist P w q (p i) < ⊤)
    (hmin : IsMinOn (fun x ↦ ∑ i : Fin N, weightedDist P w x (p i)) Set.univ q) :
    q ∈ o.closedHalfPlane := by
  by_contra hnot
  have hqopp : q ∈ o.oppOpenHalfPlane := (o.not_mem_closedHalfPlane_iff q).mp hnot
  have hlt := weighted_halfplane_sum_lt o hN p P w hp_sub hP_sub hqopp hfin
  exact not_lt_of_ge (hmin (Set.mem_univ (o.project q))) hlt

/-- Theorem 4.14 / Theorem A.6 (`main.tex:242-246`, `580-588`, improvement step): for `N ≥ 1`
points `p₁, ..., p_N` and weighted regions `P₁, ..., P_k`, any point `q₁` outside
`C = closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j)` with finite weighted distances is strictly
improved by a point `q₂ ∈ C`. -/
public theorem weighted_convexHull_sum_lt {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane) (w : Fin k → ℝ≥0)
    {q₁ : Plane}
    (hq₁ : q₁ ∉ closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j))
    (hfin : ∀ i, weightedDist P w q₁ (p i) < ⊤) :
    ∃ q₂ ∈ closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j),
      ∑ i : Fin N, weightedDist P w q₂ (p i) <
        ∑ i : Fin N, weightedDist P w q₁ (p i) := by
  let S : Set Plane := Set.range p ∪ ⋃ j, P j
  let C : Set Plane := closedConvexHull ℝ S
  have hsubS : S ⊆ C := subset_closedConvexHull (𝕜 := ℝ) (s := S)
  have hne : C.Nonempty := ⟨p ⟨0, hN⟩, hsubS (Or.inl (Set.mem_range_self _))⟩
  obtain ⟨q₂, o, hq₂C, hproj, hCsub, hq₁opp, _⟩ :=
    exists_separating_line_of_not_mem_closed_convex hne isClosed_closedConvexHull
      (convex_closedConvexHull (𝕜 := ℝ) (s := S)) hq₁
  have hp_sub : ∀ i, p i ∈ o.closedHalfPlane := fun i ↦
    hCsub (hsubS (Or.inl (Set.mem_range_self i)))
  have hP_sub : ∀ j, P j ⊆ o.closedHalfPlane := fun j x hx ↦
    hCsub (hsubS (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
  refine ⟨q₂, hq₂C, ?_⟩
  rw [← hproj]
  exact weighted_halfplane_sum_lt o hN p P w hp_sub hP_sub hq₁opp hfin

/-- Theorem 4.14 / Theorem A.6 (minimizer localization): every finite-cost global minimizer of
the weighted-region star sum lies in `closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j)`. -/
public theorem weighted_min_in_convexHull {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → Set Plane) (w : Fin k → ℝ≥0)
    {q : Plane}
    (hfin : ∀ i, weightedDist P w q (p i) < ⊤)
    (hmin : IsMinOn (fun x ↦ ∑ i : Fin N, weightedDist P w x (p i)) Set.univ q) :
    q ∈ closedConvexHull ℝ (Set.range p ∪ ⋃ j, P j) := by
  by_contra hq
  obtain ⟨q₂, _, hlt⟩ := weighted_convexHull_sum_lt hN p P w hq hfin
  exact not_lt_of_ge (hmin (Set.mem_univ q₂)) hlt

/-- Theorem 4.14 / Theorem A.6 specialized to `TauCeti.SimplePolygon` weighted regions: every
finite-cost global minimizer of the weighted-region star sum lies in the compact convex hull
`convexHull ℝ (Set.range p ∪ ⋃ j, Set.range (P j).toPolygon.vertices)`. -/
public theorem weighted_simplePolygon_min_in_convexHull {N k : ℕ} (hN : 0 < N)
    (p : Fin N → Plane) (P : Fin k → TauCeti.SimplePolygon ℝ Plane) (w : Fin k → ℝ≥0)
    {q : Plane}
    (hfin : ∀ i, weightedDist (fun j ↦ polygonInterior (P j)) w q (p i) < ⊤)
    (hmin : IsMinOn
      (fun x ↦ ∑ i : Fin N, weightedDist (fun j ↦ polygonInterior (P j)) w x (p i))
      Set.univ q) :
    q ∈ convexHull ℝ (Set.range p ∪ ⋃ j, Set.range (P j).toPolygon.vertices) := by
  let V : Set Plane := Set.range p ∪ ⋃ j, Set.range (P j).toPolygon.vertices
  have hfinV : V.Finite :=
    (Set.finite_range p).union (Set.finite_iUnion fun j ↦ Set.finite_range _)
  have hclosedV : IsClosed (convexHull ℝ V) := (hfinV.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hsub : Set.range p ∪ ⋃ j, polygonInterior (P j) ⊆ convexHull ℝ V := by
    rintro x (⟨i, rfl⟩ | hx)
    · exact subset_convexHull ℝ V (Or.inl (Set.mem_range_self i))
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨j, hxj⟩ := hx
      have h1 : x ∈ convexHull ℝ (Set.range (P j).toPolygon.vertices) :=
        polygonInterior_subset_convexHull_vertices (P j) hxj
      exact convexHull_mono (fun y hy ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)) h1
  have hcl_sub : closedConvexHull ℝ (Set.range p ∪ ⋃ j, polygonInterior (P j)) ⊆ convexHull ℝ V :=
    closedConvexHull_min hsub (convex_convexHull ℝ V) hclosedV
  exact hcl_sub (weighted_min_in_convexHull hN p (fun j ↦ polygonInterior (P j)) w hfin hmin)

/-! ### Non-Degenerate Simple-Polygon Obstacle and Weighted-Region Witness -/

/-- Non-degenerate intended-domain witness inhabiting the `TauCeti.SimplePolygon` obstacle and
weighted-region convex-hull theorems (Theorems 4.11 / A.4 and 4.14 / A.6) with a concrete
3-vertex triangular polygon having nonempty open interior and finite obstacle/weighted star
distances. -/
public theorem polygon_regions_intendedDomain_witness :
    ∃ (p : Fin 3 → Plane) (P : Fin 1 → TauCeti.SimplePolygon ℝ Plane) (w : Fin 1 → ℝ≥0)
      (q₁ : Plane),
      (P 0).numVertices = 3 ∧
      (polygonInterior (P 0)).Nonempty ∧
      q₁ ∉ closedConvexHull ℝ (Set.range p ∪ ⋃ j, polygonInterior (P j)) ∧
      (∀ i, obstacleDist (⋃ j, polygonInterior (P j)) q₁ (p i) < ⊤) ∧
      (∀ i, weightedDist (fun j ↦ polygonInterior (P j)) w q₁ (p i) < ⊤) ∧
      (∃ q₂ ∈ closedConvexHull ℝ (Set.range p ∪ ⋃ j, polygonInterior (P j)),
        q₂ ∉ ⋃ j, polygonInterior (P j) ∧
        ∑ i : Fin 3, obstacleDist (⋃ j, polygonInterior (P j)) q₂ (p i) <
          ∑ i : Fin 3, obstacleDist (⋃ j, polygonInterior (P j)) q₁ (p i)) ∧
      (∃ q₃ ∈ closedConvexHull ℝ (Set.range p ∪ ⋃ j, polygonInterior (P j)),
        ∑ i : Fin 3, weightedDist (fun j ↦ polygonInterior (P j)) w q₃ (p i) <
          ∑ i : Fin 3, weightedDist (fun j ↦ polygonInterior (P j)) w q₁ (p i)) := by
  let v : Fin 3 → Plane := ![planePt 1 1, planePt 2 1, planePt 1 2]
  have hv0 : v 0 = planePt 1 1 := rfl
  have hv1 : v 1 = planePt 2 1 := rfl
  have hv2 : v 2 = planePt 1 2 := rfl
  have hv_ind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0, Fintype.linearIndependent_iff]
    intro g hg
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congrArg (fun x : Plane ↦ x 0) hg
    have h1 := congrArg (fun x : Plane ↦ x 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply,
      PiLp.zero_apply, hv0, hv1, hv2, planePt_zero, planePt_one] at h0 h1
    intro ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact show g ⟨1, _⟩ = 0 by linarith
    · exact show g ⟨2, _⟩ = 0 by linarith
  let T : Affine.Triangle ℝ Plane := ⟨v, hv_ind⟩
  let P : Fin 1 → TauCeti.SimplePolygon ℝ Plane := ![T.toSimplePolygon]
  let p : Fin 3 → Plane := ![planePt 0 0, planePt 4 0, planePt 0 4]
  have hp0 : p 0 = planePt 0 0 := rfl
  have hp1 : p 1 = planePt 4 0 := rfl
  have hp2 : p 2 = planePt 0 4 := rfl
  let w : Fin 1 → ℝ≥0 := ![2]
  let q₁ : Plane := planePt (-1) (-1)
  have hnum : (P 0).numVertices = 3 := T.toSimplePolygon_numVertices
  have hpoly : (P 0).toPolygon = T.toPolygon := T.toSimplePolygon_toPolygon
  have hbd_eq : (P 0).toPolygon.boundary ℝ = T.toPolygon.boundary ℝ := by
    change T.toSimplePolygon.toPolygon.boundary ℝ = T.toPolygon.boundary ℝ
    rw [T.toSimplePolygon_toPolygon]
    rfl
  have hrot0 : finRotate 3 0 = 1 := by decide
  have hrot1 : finRotate 3 1 = 2 := by decide
  have hrot2 : finRotate 3 2 = 0 := by decide
  have hT0 : T.toPolygon 0 = planePt 1 1 := rfl
  have hT1 : T.toPolygon 1 = planePt 2 1 := rfl
  have hT2 : T.toPolygon 2 = planePt 1 2 := rfl
  let S : Set Plane := {x : Plane | 1 < x 0 ∧ 1 < x 1 ∧ x 0 + x 1 < 3}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {x : Plane | (1 : ℝ) < x 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
    have h2 : IsOpen {x : Plane | (1 : ℝ) < x 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous
    have h3 : IsOpen {x : Plane | x 0 + x 1 < 3} :=
      isOpen_lt ((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous)
        continuous_const
    exact h1.inter (h2.inter h3)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (planePt 1 1)]
    refine ⟨4, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - planePt 1 1‖ ^ 2 ≤ 4 ^ 2 := by
      rw [plane_norm_sq_eq]
      simp only [PiLp.sub_apply, planePt_zero, planePt_one]
      rcases hx with ⟨hx0, hx1, hsum⟩
      nlinarith
    nlinarith [norm_nonneg (x - planePt 1 1)]
  have hS_cl : closure S ⊆ {x : Plane | 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 0 + x 1 ≤ 3} := by
    have hc1 : IsClosed {x : Plane | (1 : ℝ) ≤ x 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj 0).continuous
    have hc2 : IsClosed {x : Plane | (1 : ℝ) ≤ x 1} :=
      isClosed_le continuous_const (EuclideanSpace.proj 1).continuous
    have hc3 : IsClosed {x : Plane | x 0 + x 1 ≤ 3} :=
      isClosed_le ((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous)
        continuous_const
    exact closure_minimal (fun x ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩) (hc1.inter (hc2.inter hc3))
  have hfr : frontier S ⊆ (P 0).toPolygon.boundary ℝ := by
    intro x hx
    rw [frontier, hS_open.interior_eq] at hx
    have hcl := hS_cl hx.1
    have hnot : ¬ (1 < x 0 ∧ 1 < x 1 ∧ x 0 + x 1 < 3) := hx.2
    have hcases : x 1 = 1 ∨ x 0 + x 1 = 3 ∨ x 0 = 1 := by
      rcases eq_or_lt_of_le hcl.2.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hcl.2.2 with h' | h'
        · exact Or.inr (Or.inl h')
        · rcases eq_or_lt_of_le hcl.1 with h'' | h''
          · exact Or.inr (Or.inr h''.symm)
          · exact absurd ⟨h'', h, h'⟩ hnot
    rw [hbd_eq]
    simp only [Polygon.boundary, Set.mem_iUnion]
    rcases hcases with hy1 | hsum3 | hx1
    · refine ⟨0, ?_⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨x 0 - 1, ⟨by linarith [hcl.1], by linarith [hcl.2.2]⟩, ?_⟩
      apply plane_ext
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot0, hT0, hT1,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_zero]
        ring
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot0, hT0, hT1,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_one, hy1]
        ring
    · refine ⟨1, ?_⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨x 1 - 1, ⟨by linarith [hcl.2.1], by linarith [hcl.1]⟩, ?_⟩
      apply plane_ext
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot1, hT1, hT2,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_zero]
        linarith
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot1, hT1, hT2,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_one]
        ring
    · refine ⟨2, ?_⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨2 - x 1, ⟨by linarith [hcl.2.2], by linarith [hcl.2.1]⟩, ?_⟩
      apply plane_ext
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot2, hT2, hT0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_zero, hx1]
        ring
      · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot2, hT2, hT0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_one]
        ring
  have hdisj : Disjoint S ((P 0).toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro x hxS hxb
    rw [hbd_eq] at hxb
    simp only [Polygon.boundary, Set.mem_iUnion] at hxb
    obtain ⟨i, hi⟩ := hxb
    rw [Polygon.edgeSet_eq_image_edgePath] at hi
    obtain ⟨t, ht, htx⟩ := hi
    rcases hxS with ⟨hx0, hx1, hsum⟩
    have h0 := congrArg (fun z : Plane ↦ z 0) htx
    have h1 := congrArg (fun z : Plane ↦ z 1) htx
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi_cases with rfl | rfl | rfl
    · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot0, hT0, hT1,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_one] at h1
      linarith
    · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot1, hT1, hT2,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_zero, planePt_one] at h0 h1
      linarith
    · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, hrot2, hT2, hT0,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_zero] at h0
      linarith
  have hne_int : (polygonInterior (P 0)).Nonempty := by
    refine ⟨planePt (5 / 4) (5 / 4),
      subset_polygonInterior_of_frontier_subset (P 0) hS_bdd hfr hdisj ?_⟩
    simp [S, planePt_zero, planePt_one]
    norm_num
  have hbox_int : ∀ x ∈ polygonInterior (P 0), 1 ≤ x 0 ∧ 1 ≤ x 1 := by
    intro x hx
    have hch : x ∈ convexHull ℝ (Set.range (P 0).toPolygon.vertices) :=
      polygonInterior_subset_convexHull_vertices (P 0) hx
    have hconv : Convex ℝ {y : Plane | (1 : ℝ) ≤ y 0 ∧ (1 : ℝ) ≤ y 1} := by
      intro y hy z hz a b ha hb hab
      change (1 : ℝ) ≤ ((a • y + b • z) 0) ∧ (1 : ℝ) ≤ ((a • y + b • z) 1)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hy.1, hz.1], by nlinarith [hy.2, hz.2]⟩
    have hverts_eq : Set.range (P 0).toPolygon.vertices = Set.range v := by
      change Set.range T.toSimplePolygon.toPolygon.vertices = Set.range v
      rw [T.toSimplePolygon_toPolygon, T.toPolygon_vertices]
      rfl
    have hsub_v : Set.range (P 0).toPolygon.vertices ⊆
        {y : Plane | (1 : ℝ) ≤ y 0 ∧ (1 : ℝ) ≤ y 1} := by
      rw [hverts_eq]
      rintro y ⟨i, rfl⟩
      change (1 : ℝ) ≤ v i 0 ∧ (1 : ℝ) ≤ v i 1
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [hv0, planePt_zero, planePt_one]; norm_num
      · rw [hv1, planePt_zero, planePt_one]; norm_num
      · rw [hv2, planePt_zero, planePt_one]; norm_num
    exact convexHull_min hsub_v hconv hch
  have hq1_not : q₁ ∉ closedConvexHull ℝ (Set.range p ∪ ⋃ j, polygonInterior (P j)) := by
    intro hmem
    have hcl_half : IsClosed {y : Plane | (0 : ℝ) ≤ y 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj 0).continuous
    have hconv_half : Convex ℝ {y : Plane | (0 : ℝ) ≤ y 0} := by
      intro y hy z hz a b ha hb _
      have hy0 : (0 : ℝ) ≤ y 0 := hy
      have hz0 : (0 : ℝ) ≤ z 0 := hz
      change (0 : ℝ) ≤ (a • y + b • z) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    have hsub_half : Set.range p ∪ ⋃ j, polygonInterior (P j) ⊆ {y : Plane | (0 : ℝ) ≤ y 0} := by
      rintro y (⟨i, rfl⟩ | hy)
      · change (0 : ℝ) ≤ p i 0
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · rw [hp0, planePt_zero]
        · rw [hp1, planePt_zero]; norm_num
        · rw [hp2, planePt_zero]
      · simp only [Set.mem_iUnion] at hy
        obtain ⟨j, hj⟩ := hy
        fin_cases j
        have := (hbox_int y hj).1
        change (0 : ℝ) ≤ y 0
        linarith
    have hq1_ge : (0 : ℝ) ≤ q₁ 0 := closedConvexHull_min hsub_half hconv_half hcl_half hmem
    simp [q₁, planePt_zero] at hq1_ge
    linarith
  have hseg_disj : ∀ i : Fin 3, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((1 - t) • q₁ + t • p i) ∉ ⋃ j, polygonInterior (P j) := by
    intro i t ht0 ht1 hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨j, hj⟩ := hmem
    fin_cases j
    have hb := hbox_int _ hj
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q₁, planePt_zero, planePt_one] at hb
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [hp0, planePt_zero, planePt_one] at hb; linarith
    · rw [hp1, planePt_zero, planePt_one] at hb; linarith
    · rw [hp2, planePt_zero, planePt_one] at hb; linarith
  have hfin_obs : ∀ i : Fin 3, obstacleDist (⋃ j, polygonInterior (P j)) q₁ (p i) < ⊤ := by
    intro i
    have havoid : AvoidsObstacles (⋃ j, polygonInterior (P j)) (Path.segment q₁ (p i)) := by
      rw [avoidsObstacles_iff]
      intro t
      simpa [Path.segment_apply, AffineMap.lineMap_apply_module] using
        hseg_disj i t t.2.1 t.2.2
    have hle : obstacleDist (⋃ j, polygonInterior (P j)) q₁ (p i) ≤ edist q₁ (p i) := by
      rw [← pathLength_segment q₁ (p i)]
      exact obstacleDist_le (Path.segment q₁ (p i)) havoid
    exact lt_of_le_of_lt hle (edist_lt_top _ _)
  have hfin_w : ∀ i : Fin 3, weightedDist (fun j ↦ polygonInterior (P j)) w q₁ (p i) < ⊤ := by
    intro i
    let γ : WeightedPolygonalPath (fun j ↦ polygonInterior (P j)) q₁ (p i) :=
      { numSegs := 1
        verts := ![q₁, p i]
        segRegion := ![none]
        start_eq := rfl
        end_eq := rfl
        seg_valid := fun k ↦ by
          fin_cases k
          intro x hx
          rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]
          exact hseg_disj i b hb.le (by linarith) }
    have hle : weightedDist (fun j ↦ polygonInterior (P j)) w q₁ (p i) ≤ weightedPathCost w γ :=
      weightedDist_le w γ
    have hcost : weightedPathCost w γ = edist q₁ (p i) := by
      rw [weightedPathCost_eq]
      simp [γ, regionWeight_none]
    rw [hcost] at hle
    exact lt_of_le_of_lt hle (edist_lt_top _ _)
  exact ⟨p, P, w, q₁, hnum, hne_int, hq1_not, hfin_obs, hfin_w,
    obstacle_convexHull_sum_lt (by norm_num) p (fun j ↦ polygonInterior (P j))
      (fun j ↦ isOpen_polygonInterior (P j)) hq1_not hfin_obs,
    weighted_convexHull_sum_lt (by norm_num) p (fun j ↦ polygonInterior (P j)) w hq1_not hfin_w⟩

end Papers.arxiv_2109_06944

end
