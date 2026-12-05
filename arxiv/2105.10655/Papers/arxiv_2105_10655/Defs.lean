module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernandez, Štefko Miklavič, Safet
   Penjić, "On certain regular nicely distance-balanced graphs", arXiv:2105.10655,
   https://arxiv.org/abs/2105.10655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.NicelyDistanceBalanced
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Int.Interval

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.IntervalCases

/-!
# Preliminaries on Distance-Intersection Layers and Diametral Geodesics

This module formalizes Section 2 (``) of Blas Fernández, Štefko Miklavič, and
Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1),
under standard Lean axioms: distance spheres `distSphere` ($\Gamma_i(u)$) and layers `distLayer`
($D^i_j(u, v) = \Gamma_i(u) \cap \Gamma_j(v)$), layer adjacency and downward nonemptiness
(`lemma_2_1_i`–`lemma_2_1_iv_right`), closer-set layer decompositions and balanced edges
(`closerSet_eq_biUnion_distLayer`, `eq_1_isNicelyDistanceBalancedWith_iff`, `IsBalancedEdge`),
regular-graph neighborhood splits and parity (`lemma_2_2`, `even_card_of_isRegularOfDegree_odd`,
`two_le_diam_of_ndb_diam_add_one`), and diametral geodesics (`IsGeodesicOfLength`,
`geodesicExtraVert`, `geodesicExtraLevel`).

## Main declarations

- `Papers.arxiv_2105_10655.distSphere`, `Papers.arxiv_2105_10655.distLayer`
- `Papers.arxiv_2105_10655.lemma_2_1_i`, `Papers.arxiv_2105_10655.lemma_2_1_ii`,
  `Papers.arxiv_2105_10655.lemma_2_1_iii`, `Papers.arxiv_2105_10655.lemma_2_1_iv_left`,
  `Papers.arxiv_2105_10655.lemma_2_1_iv_right`
- `Papers.arxiv_2105_10655.closerSet_eq_biUnion_distLayer`,
  `Papers.arxiv_2105_10655.ncard_closerSet_eq_sum_distLayer`,
  `Papers.arxiv_2105_10655.eq_1_isNicelyDistanceBalancedWith_iff`,
  `Papers.arxiv_2105_10655.IsBalancedEdge`
- `Papers.arxiv_2105_10655.lemma_2_2`,
  `Papers.arxiv_2105_10655.even_card_of_isRegularOfDegree_odd`,
  `Papers.arxiv_2105_10655.IsGeodesicOfLength`,
  `Papers.arxiv_2105_10655.geodesicExtraVert`,
  `Papers.arxiv_2105_10655.geodesicExtraLevel`

## Source correspondence

- Section 2 (``): `distSphere`, `distLayer`.
- Lemma 2.1 (``): `lemma_2_1_i`, `lemma_2_1_ii`, `lemma_2_1_iii`,
  `lemma_2_1_iv_left`, `lemma_2_1_iv_right`.
- Equation (1) (``): `closerSet_eq_biUnion_distLayer`,
  `closerSet_symm_eq_biUnion_distLayer`, `ncard_closerSet_eq_sum_distLayer`,
  `ncard_closerSet_symm_eq_sum_distLayer`, `eq_1_isNicelyDistanceBalancedWith_iff`,
  `IsBalancedEdge`.
- Lemma 2.2 (``): `neighborSet_eq_union_distLayer_left`,
  `neighborSet_eq_union_distLayer_right`, `degree_eq_one_add_ncard_distLayer`, `lemma_2_2`.
- Remark 2.3 (``, $d \ge 2$): `two_le_diam_of_ndb_diam_add_one`.
- Geodesic setup (`main.tex` lines 312–317): `IsGeodesicOfLength`, `existsUnique_extra_vert`,
  `geodesicExtraVert`, `geodesicExtraLevel`, `distLayer_geodesicExtraLevel`,
  `distLayer_ne_geodesicExtraLevel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

/-! ### 1. Distance Spheres and Distance-Intersection Layers -/

section DistLayers

variable {V : Type*}

/-- The distance sphere $\Gamma_i(u) = \{w \in V \mid d_G(w, u) = i\}$ indexed by `i : ℤ`
(empty whenever `i < 0`). -/
def distSphere (G : SimpleGraph V) (u : V) (i : ℤ) : Set V :=
  {w : V | (G.dist w u : ℤ) = i}

theorem distSphere_def (G : SimpleGraph V) (u : V) (i : ℤ) :
    distSphere G u i = {w : V | (G.dist w u : ℤ) = i} := by rfl

@[simp, grind =]
theorem mem_distSphere {G : SimpleGraph V} {u w : V} {i : ℤ} :
    w ∈ distSphere G u i ↔ (G.dist w u : ℤ) = i := .rfl

/-- Every negative-index distance sphere is empty. -/
theorem distSphere_neg_eq_empty {G : SimpleGraph V} {u : V} {i : ℤ} (hi : i < 0) :
    distSphere G u i = ∅ := by
  ext w; simp only [mem_distSphere, Set.mem_empty_iff_false, iff_false]; omega

/-- On a connected graph, the radius-zero distance sphere around `u` is `{u}`. -/
theorem distSphere_zero {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    distSphere G u 0 = {u} := by ext w; simp [hconn.dist_eq_zero_iff]

/-- The radius-one distance sphere around `u` equals `G.neighborSet u`. -/
theorem distSphere_one (G : SimpleGraph V) (u : V) :
    distSphere G u 1 = G.neighborSet u := by
  ext w; simp [Nat.cast_eq_one, dist_eq_one_iff_adj, adj_comm]

/-- The distance-intersection layer
$D^i_j(u, v) = \{w \in V \mid d_G(w, u) = i \wedge d_G(w, v) = j\}$ indexed by `i j : ℤ`. -/
def distLayer (G : SimpleGraph V) (u v : V) (i j : ℤ) : Set V :=
  {w : V | (G.dist w u : ℤ) = i ∧ (G.dist w v : ℤ) = j}

theorem distLayer_def (G : SimpleGraph V) (u v : V) (i j : ℤ) :
    distLayer G u v i j = {w : V | (G.dist w u : ℤ) = i ∧ (G.dist w v : ℤ) = j} := by rfl

@[simp, grind =]
theorem mem_distLayer {G : SimpleGraph V} {u v w : V} {i j : ℤ} :
    w ∈ distLayer G u v i j ↔ (G.dist w u : ℤ) = i ∧ (G.dist w v : ℤ) = j := .rfl

/-- `distLayer G u v i j` is the intersection of `distSphere G u i` and `distSphere G v j`. -/
theorem distLayer_eq_inter_distSphere (G : SimpleGraph V) (u v : V) (i j : ℤ) :
    distLayer G u v i j = distSphere G u i ∩ distSphere G v j := by rfl

/-- Swapping the reference vertices swaps the upper and lower distance indices. -/
theorem distLayer_comm (G : SimpleGraph V) (u v : V) (i j : ℤ) :
    distLayer G v u j i = distLayer G u v i j := by ext w; simp [and_comm]

/-- `distLayer G u v i j` is empty whenever `i < 0`. -/
theorem distLayer_eq_empty_of_lt_zero_left {G : SimpleGraph V} {u v : V} {i j : ℤ}
    (hi : i < 0) : distLayer G u v i j = ∅ := by
  ext w; simp only [mem_distLayer, Set.mem_empty_iff_false, iff_false]; omega

/-- `distLayer G u v i j` is empty whenever `j < 0`. -/
theorem distLayer_eq_empty_of_lt_zero_right {G : SimpleGraph V} {u v : V} {i j : ℤ}
    (hj : j < 0) : distLayer G u v i j = ∅ := by
  ext w; simp only [mem_distLayer, Set.mem_empty_iff_false, iff_false]; omega

/-- Distinct index pairs `(i₁, j₁) ≠ (i₂, j₂)` yield disjoint distance-intersection layers. -/
theorem disjoint_distLayer {G : SimpleGraph V} {u v : V} {i₁ j₁ i₂ j₂ : ℤ}
    (h : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (distLayer G u v i₁ j₁) (distLayer G u v i₂ j₂) :=
  Set.disjoint_left.mpr fun _ ⟨hu₁, hv₁⟩ ⟨hu₂, hv₂⟩ ↦
    h (Prod.ext (hu₁.symm.trans hu₂) (hv₁.symm.trans hv₂))

/-- Triangle-inequality step constraint along an edge `u ~ v` in a connected graph: if
`w ∈ distLayer G u v i j`, then `0 ≤ i`, `0 ≤ j`, and `j ∈ {i - 1, i, i + 1}`. -/
theorem mem_distLayer_step {G : SimpleGraph V} (hconn : G.Connected) {u v w : V}
    (huv : G.Adj u v) {i j : ℤ} (hw : w ∈ distLayer G u v i j) :
    0 ≤ i ∧ 0 ≤ j ∧ (j = i - 1 ∨ j = i ∨ j = i + 1) := by
  rcases hw with ⟨rfl, rfl⟩
  have h1 : G.dist w v ≤ G.dist w u + G.dist u v := hconn.dist_triangle
  have h2 : G.dist w u ≤ G.dist w v + G.dist v u := hconn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr huv] at h1
  rw [dist_eq_one_iff_adj.mpr huv.symm] at h2
  omega

/-- Finite diameter and step bounds for membership in `distLayer G u v i j` along an edge `u ~ v`
of a connected finite graph. -/
theorem mem_distLayer_bounds [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {u v w : V}
    (huv : G.Adj u v) {i j : ℤ} (hw : w ∈ distLayer G u v i j) :
    0 ≤ i ∧ 0 ≤ j ∧ i ≤ G.diam ∧ j ≤ G.diam ∧ (j = i - 1 ∨ j = i ∨ j = i + 1) := by
  have : Nonempty V := ⟨u⟩
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  obtain ⟨hi0, hj0, hstep⟩ := mem_distLayer_step hconn huv hw
  exact ⟨hi0, hj0, hw.1 ▸ Nat.cast_le.mpr (dist_le_diam hed),
    hw.2 ▸ Nat.cast_le.mpr (dist_le_diam hed), hstep⟩

/-- On a connected finite graph, `distLayer G u v i j` is empty when `(G.diam : ℤ) < i`. -/
theorem distLayer_eq_empty_of_gt_diam_left [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {i j : ℤ} (hi : (G.diam : ℤ) < i) : distLayer G u v i j = ∅ := by
  have : Nonempty V := ⟨u⟩
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  ext w
  simp only [mem_distLayer, Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl, -⟩
  have hle : G.dist w u ≤ G.diam := dist_le_diam hed
  omega

/-- On a connected finite graph, `distLayer G u v i j` is empty when `(G.diam : ℤ) < j`. -/
theorem distLayer_eq_empty_of_gt_diam_right [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {i j : ℤ} (hj : (G.diam : ℤ) < j) : distLayer G u v i j = ∅ := by
  rw [← distLayer_comm]; exact distLayer_eq_empty_of_gt_diam_left hconn hj

/-- Along an edge `u ~ v` in a connected graph, `distLayer G u v 0 0 = ∅`. -/
theorem distLayer_zero_zero {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (huv : G.Adj u v) : distLayer G u v 0 0 = ∅ := by
  ext w
  simp only [mem_distLayer, Nat.cast_eq_zero, hconn.dist_eq_zero_iff, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨rfl, rfl⟩; exact huv.ne rfl

/-- Along an edge `u ~ v` in a connected graph, `distLayer G u v 0 1 = {u}`. -/
theorem distLayer_zero_one {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (huv : G.Adj u v) : distLayer G u v 0 1 = {u} := by
  ext w
  simp only [mem_distLayer, Nat.cast_eq_zero, Nat.cast_eq_one, hconn.dist_eq_zero_iff,
    dist_eq_one_iff_adj, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ huv⟩⟩

/-- Along an edge `u ~ v` in a connected graph, `distLayer G u v 1 0 = {v}`. -/
theorem distLayer_one_zero {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (huv : G.Adj u v) : distLayer G u v 1 0 = {v} := by
  rw [← distLayer_comm, distLayer_zero_one hconn huv.symm]

/-- The layer `distLayer G u v 1 1` coincides with `G.commonNeighbors u v`. -/
theorem distLayer_one_one (G : SimpleGraph V) (u v : V) :
    distLayer G u v 1 1 = G.commonNeighbors u v := by
  ext w; simp [Nat.cast_eq_one, dist_eq_one_iff_adj, mem_commonNeighbors, adj_comm]

/-- Finite cardinality of `distLayer G u v 1 1` as `Fintype.card (G.commonNeighbors u v)`. -/
theorem ncard_distLayer_one_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (distLayer G u v 1 1).ncard = Fintype.card (G.commonNeighbors u v) := by
  rw [distLayer_one_one, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- On a connected graph, `distLayer G u v (i - 1) i` is contained in `G.closerSet u v`. -/
theorem distLayer_sub_closerSet {G : SimpleGraph V} (hconn : G.Connected) (u v : V) (i : ℤ) :
    distLayer G u v (i - 1) i ⊆ G.closerSet u v := fun _ ⟨hu, hv⟩ ↦
  hconn.mem_closerSet_iff.mpr (by omega)

/-- On a connected graph, `distLayer G u v i (i - 1)` is contained in `G.closerSet v u`. -/
theorem distLayer_sub_closerSet_symm {G : SimpleGraph V} (hconn : G.Connected) (u v : V)
    (i : ℤ) : distLayer G u v i (i - 1) ⊆ G.closerSet v u := by
  rw [← distLayer_comm]; exact distLayer_sub_closerSet hconn v u i

/-- On a connected graph, `distLayer G u v i i` is contained in `G.equidistantSet u v`. -/
theorem distLayer_sub_equidistantSet {G : SimpleGraph V} (hconn : G.Connected) (u v : V)
    (i : ℤ) : distLayer G u v i i ⊆ G.equidistantSet u v := fun _ ⟨hu, hv⟩ ↦
  hconn.mem_equidistantSet_iff.mpr (by omega)

end DistLayers

/-! ### 2. Adjacency and Nonemptiness Properties of Distance Layers -/

section LayerProperties

variable {V : Type*}

private lemma adj_dist_diff {G : SimpleGraph V} (hconn : G.Connected) {w z : V}
    (hwz : G.Adj w z) (x : V) :
    (G.dist z x : ℤ) = (G.dist w x : ℤ) - 1 ∨
      (G.dist z x : ℤ) = (G.dist w x : ℤ) ∨
      (G.dist z x : ℤ) = (G.dist w x : ℤ) + 1 := by
  have h1 : G.dist z x ≤ G.dist z w + G.dist w x := hconn.dist_triangle
  have h2 : G.dist w x ≤ G.dist w z + G.dist z x := hconn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hwz.symm] at h1
  rw [dist_eq_one_iff_adj.mpr hwz] at h2
  omega

private lemma neighbor_distLayer_bounds {G : SimpleGraph V} (hconn : G.Connected) {u v w z : V}
    (huv : G.Adj u v) {i j : ℤ} (hw : w ∈ distLayer G u v i j) (hz : z ∈ G.neighborSet w) :
    ((G.dist z u : ℤ) = i - 1 ∨ (G.dist z u : ℤ) = i ∨ (G.dist z u : ℤ) = i + 1) ∧
      ((G.dist z v : ℤ) = j - 1 ∨ (G.dist z v : ℤ) = j ∨ (G.dist z v : ℤ) = j + 1) ∧
      ((G.dist z v : ℤ) = (G.dist z u : ℤ) - 1 ∨ (G.dist z v : ℤ) = (G.dist z u : ℤ) ∨
        (G.dist z v : ℤ) = (G.dist z u : ℤ) + 1) := by
  rw [mem_neighborSet] at hz
  obtain ⟨hwu, hwv⟩ := hw
  have hdu := adj_dist_diff hconn hz u; have hdv := adj_dist_diff hconn hz v
  obtain ⟨-, -, hstep⟩ := mem_distLayer_step hconn huv (w := z) ⟨rfl, rfl⟩
  omega

/-- For any `w ∈ distLayer G u v i (i - 1)` along an edge `u ~ v` of a connected graph, every
neighbor of `w` lies in one of the six layers `(i - 1, i - 2)`, `(i - 1, i - 1)`, `(i - 1, i)`,
`(i, i - 1)`, `(i, i)`, or `(i + 1, i)`. -/
theorem lemma_2_1_i {G : SimpleGraph V} (hconn : G.Connected) {u v w : V} (huv : G.Adj u v)
    {i : ℤ} (hw : w ∈ distLayer G u v i (i - 1)) :
    G.neighborSet w ⊆
      distLayer G u v (i - 1) (i - 2) ∪ distLayer G u v (i - 1) (i - 1) ∪
        distLayer G u v (i - 1) i ∪ distLayer G u v i (i - 1) ∪
        distLayer G u v i i ∪ distLayer G u v (i + 1) i := fun z hz ↦ by
  have hb := neighbor_distLayer_bounds hconn huv hw hz
  simp only [Set.mem_union, mem_distLayer]; omega

/-- For any `w ∈ distLayer G u v i i` along an edge `u ~ v` of a connected graph, every neighbor
of `w` lies in one of the seven layers `(i - 1, i - 1)`, `(i - 1, i)`, `(i, i - 1)`, `(i, i)`,
`(i, i + 1)`, `(i + 1, i)`, or `(i + 1, i + 1)`. -/
theorem lemma_2_1_ii {G : SimpleGraph V} (hconn : G.Connected) {u v w : V} (huv : G.Adj u v)
    {i : ℤ} (hw : w ∈ distLayer G u v i i) :
    G.neighborSet w ⊆
      distLayer G u v (i - 1) (i - 1) ∪ distLayer G u v (i - 1) i ∪
        distLayer G u v i (i - 1) ∪ distLayer G u v i i ∪
        distLayer G u v i (i + 1) ∪ distLayer G u v (i + 1) i ∪
        distLayer G u v (i + 1) (i + 1) := fun z hz ↦ by
  have hb := neighbor_distLayer_bounds hconn huv hw hz
  simp only [Set.mem_union, mem_distLayer]; omega

/-- For any `w ∈ distLayer G u v (i - 1) i` along an edge `u ~ v` of a connected graph, every
neighbor of `w` lies in one of the six layers `(i - 2, i - 1)`, `(i - 1, i - 1)`, `(i - 1, i)`,
`(i, i - 1)`, `(i, i)`, or `(i, i + 1)`. -/
theorem lemma_2_1_iii {G : SimpleGraph V} (hconn : G.Connected) {u v w : V} (huv : G.Adj u v)
    {i : ℤ} (hw : w ∈ distLayer G u v (i - 1) i) :
    G.neighborSet w ⊆
      distLayer G u v (i - 2) (i - 1) ∪ distLayer G u v (i - 1) (i - 1) ∪
        distLayer G u v (i - 1) i ∪ distLayer G u v i (i - 1) ∪
        distLayer G u v i i ∪ distLayer G u v i (i + 1) := fun z hz ↦ by
  have hb := neighbor_distLayer_bounds hconn huv hw hz
  simp only [Set.mem_union, mem_distLayer]; omega

private lemma walk_dist_getVert_le {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (k : ℕ), k ≤ p.length →
      G.dist a (p.getVert k) ≤ k ∧ G.dist (p.getVert k) b ≤ p.length - k
  | a, _, .nil, k, hk => by
    simp only [Walk.length_nil, nonpos_iff_eq_zero] at hk
    subst hk
    simp
  | a, b, .cons (v := c) hadj q, 0, _ => by
    simp only [Walk.getVert_zero, dist_self, zero_le, tsub_zero, true_and]
    exact dist_le (.cons hadj q)
  | a, b, .cons (v := c) hadj q, k + 1, hk => by
    rw [Walk.length_cons] at hk
    obtain ⟨h1, h2⟩ := walk_dist_getVert_le q k (by omega)
    simp only [Walk.getVert_cons_succ, Walk.length_cons, Nat.succ_sub_succ_eq_sub]
    refine ⟨?_, h2⟩
    have htri : G.dist a (q.getVert k) ≤ G.dist a c + G.dist c (q.getVert k) :=
      hadj.reachable.dist_triangle_left _
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    omega

/-- Downward nonemptiness of `distLayer G u v j (j + 1)` along an edge `u ~ v` of a connected
graph: if `(distLayer G u v i (i + 1)).Nonempty` and `0 ≤ j ≤ i`, then
`(distLayer G u v j (j + 1)).Nonempty`. -/
theorem lemma_2_1_iv_left {G : SimpleGraph V} (hconn : G.Connected) {u v : V} (huv : G.Adj u v)
    {i j : ℤ} (hne : (distLayer G u v i (i + 1)).Nonempty) (hj0 : 0 ≤ j) (hji : j ≤ i) :
    (distLayer G u v j (j + 1)).Nonempty := by
  obtain ⟨w, hwu, hwv⟩ := hne
  lift j to ℕ using hj0
  have hi_eq : (G.dist u w : ℤ) = i := by rw [SimpleGraph.dist_comm, hwu]
  have hjn : j ≤ G.dist u w := by omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
  obtain ⟨huz_le, hzw_le⟩ := walk_dist_getVert_le p j (hp ▸ hjn)
  rw [hp] at hzw_le
  have huw_tri : G.dist u w ≤ G.dist u (p.getVert j) + G.dist (p.getVert j) w :=
    hconn.dist_triangle
  have huz_eq : G.dist (p.getVert j) u = j := by rw [SimpleGraph.dist_comm]; omega
  have hzw_eq : G.dist w (p.getVert j) = G.dist u w - j := by rw [SimpleGraph.dist_comm]; omega
  have hzv_le : G.dist (p.getVert j) v ≤ G.dist (p.getVert j) u + G.dist u v :=
    hconn.dist_triangle
  have hwv_tri : G.dist w v ≤ G.dist w (p.getVert j) + G.dist (p.getVert j) v :=
    hconn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr huv] at hzv_le
  refine ⟨p.getVert j, ?_, ?_⟩
  · exact_mod_cast huz_eq
  · omega

/-- Symmetric downward nonemptiness of `distLayer G u v (j + 1) j` along an edge `u ~ v` of a
connected graph: if `(distLayer G u v (i + 1) i).Nonempty` and `0 ≤ j ≤ i`, then
`(distLayer G u v (j + 1) j).Nonempty`. -/
theorem lemma_2_1_iv_right {G : SimpleGraph V} (hconn : G.Connected) {u v : V} (huv : G.Adj u v)
    {i j : ℤ} (hne : (distLayer G u v (i + 1) i).Nonempty) (hj0 : 0 ≤ j) (hji : j ≤ i) :
    (distLayer G u v (j + 1) j).Nonempty := by
  rw [← distLayer_comm] at hne ⊢
  exact lemma_2_1_iv_left hconn huv.symm hne hj0 hji

end LayerProperties

/-! ### 3. Closer-Set Layer Decompositions and Balanced Edges -/

section CloserSetDecompositions

variable {V : Type*}

private lemma ncard_biUnion_finset [Finite V] {ι : Type*} (s : Finset ι)
    (f : ι → Set V) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert] at hdisj
    obtain ⟨hdisj_s, hdisj_a⟩ := Set.pairwiseDisjoint_insert.mp hdisj
    have hdisj_union : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj_a b (Finset.mem_coe.mpr hb) (fun hab ↦ ha (hab ▸ hb))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_union,
      ih hdisj_s, Finset.sum_insert ha]

/-- Along an edge `u ~ v` of a connected finite graph, `G.closerSet u v` decomposes into the
layers `distLayer G u v (i - 1) i` over `1 ≤ i ≤ G.diam`. -/
theorem closerSet_eq_biUnion_distLayer [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    G.closerSet u v = ⋃ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), distLayer G u v (i - 1) i := by
  have : Nonempty V := ⟨u⟩
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  ext w
  simp only [hconn.mem_closerSet_iff, Set.mem_iUnion, Finset.mem_Icc, mem_distLayer]
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · have htri : G.dist w v ≤ G.dist w u + G.dist u v := hconn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr huv] at htri
    have hle : G.dist w v ≤ G.diam := dist_le_diam hed
    exact ⟨(G.dist w v : ℤ), ⟨by omega, by omega⟩, by omega, rfl⟩
  · rintro ⟨i, -, hu, hv⟩
    omega

/-- Along an edge `u ~ v` of a connected finite graph, `G.closerSet v u` decomposes into the
layers `distLayer G u v i (i - 1)` over `1 ≤ i ≤ G.diam`. -/
theorem closerSet_symm_eq_biUnion_distLayer [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    G.closerSet v u = ⋃ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), distLayer G u v i (i - 1) := by
  simpa only [distLayer_comm G u v] using closerSet_eq_biUnion_distLayer hconn huv.symm

/-- Along an edge `u ~ v` of a connected finite graph, `G.equidistantSet u v` decomposes into the
layers `distLayer G u v i i` over `1 ≤ i ≤ G.diam`. -/
theorem equidistantSet_eq_biUnion_distLayer [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    G.equidistantSet u v = ⋃ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), distLayer G u v i i := by
  have : Nonempty V := ⟨u⟩
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  ext w
  simp only [hconn.mem_equidistantSet_iff, Set.mem_iUnion, Finset.mem_Icc, mem_distLayer]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hne0 : G.dist w u ≠ 0 := by
      intro h0
      have hwu : w = u := hconn.dist_eq_zero_iff.mp h0
      have hwv : w = v := hconn.dist_eq_zero_iff.mp (heq ▸ h0)
      exact huv.ne (hwu.symm.trans hwv)
    have hle : G.dist w u ≤ G.diam := dist_le_diam hed
    exact ⟨(G.dist w u : ℤ), ⟨by omega, by omega⟩, rfl, by omega⟩
  · rintro ⟨i, -, hu, hv⟩
    omega

/-- Along an edge `u ~ v` of a connected finite graph, `(G.closerSet u v).ncard` equals the sum
of `(distLayer G u v (i - 1) i).ncard` for `i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ)`. -/
theorem ncard_closerSet_eq_sum_distLayer [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    (G.closerSet u v).ncard =
      ∑ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), (distLayer G u v (i - 1) i).ncard := by
  rw [closerSet_eq_biUnion_distLayer hconn huv]
  exact ncard_biUnion_finset _ _ fun i _ j _ hij ↦
    disjoint_distLayer fun h ↦ hij (Prod.mk.inj h).2

/-- Along an edge `u ~ v` of a connected finite graph, `(G.closerSet v u).ncard` equals the sum
of `(distLayer G u v i (i - 1)).ncard` for `i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ)`. -/
theorem ncard_closerSet_symm_eq_sum_distLayer [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : G.Adj u v) :
    (G.closerSet v u).ncard =
      ∑ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), (distLayer G u v i (i - 1)).ncard := by
  simpa only [distLayer_comm G u v] using ncard_closerSet_eq_sum_distLayer hconn huv.symm

private lemma sum_Icc_int_eq_sum_Icc_nat (n : ℕ) (f : ℤ → ℕ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i = ∑ i ∈ Finset.Icc 1 n, f (i : ℤ) := by
  refine Finset.sum_nbij' Int.toNat (fun k : ℕ ↦ (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi; omega
  · intro i _; exact Int.toNat_natCast i
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [Int.toNat_of_nonneg (by omega)]

/-- Natural-indexed layer sum formula for `(G.closerSet u v).ncard` over `Finset.Icc 1 G.diam`. -/
theorem ncard_closerSet_eq_sum_Icc_nat [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    (G.closerSet u v).ncard =
      ∑ i ∈ Finset.Icc 1 G.diam, (distLayer G u v ((i : ℤ) - 1) (i : ℤ)).ncard := by
  rw [ncard_closerSet_eq_sum_distLayer hconn huv, sum_Icc_int_eq_sum_Icc_nat]

/-- Natural-indexed layer sum formula for `(G.closerSet v u).ncard` over `Finset.Icc 1 G.diam`. -/
theorem ncard_closerSet_symm_eq_sum_Icc_nat [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    (G.closerSet v u).ncard =
      ∑ i ∈ Finset.Icc 1 G.diam, (distLayer G u v (i : ℤ) ((i : ℤ) - 1)).ncard := by
  simpa only [distLayer_comm G u v] using ncard_closerSet_eq_sum_Icc_nat hconn huv.symm

/-- Along an edge `u ~ v` of a connected finite graph, `(G.equidistantSet u v).ncard` equals the
sum of `(distLayer G u v i i).ncard` for `i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ)`. -/
theorem ncard_equidistantSet_eq_sum_distLayer [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : G.Adj u v) :
    (G.equidistantSet u v).ncard =
      ∑ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), (distLayer G u v i i).ncard := by
  rw [equidistantSet_eq_biUnion_distLayer hconn huv]
  exact ncard_biUnion_finset _ _ fun i _ j _ hij ↦
    disjoint_distLayer fun h ↦ hij (Prod.mk.inj h).1

/-- Natural-indexed layer sum formula for `(G.equidistantSet u v).ncard` over
`Finset.Icc 1 G.diam`. -/
theorem ncard_equidistantSet_eq_sum_Icc_nat [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : G.Adj u v) :
    (G.equidistantSet u v).ncard =
      ∑ i ∈ Finset.Icc 1 G.diam, (distLayer G u v (i : ℤ) (i : ℤ)).ncard := by
  rw [ncard_equidistantSet_eq_sum_distLayer hconn huv, sum_Icc_int_eq_sum_Icc_nat]

/-- Explicit closer-set layer expansion when `G.diam = 3`. -/
theorem ncard_closerSet_of_diam_eq_three [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hd : G.diam = 3) {u v : V} (huv : G.Adj u v) :
    (G.closerSet u v).ncard =
      1 + (distLayer G u v 1 2).ncard + (distLayer G u v 2 3).ncard := by
  rw [ncard_closerSet_eq_sum_Icc_nat hconn huv, hd,
    (by decide : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ))]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one, sub_self,
    Nat.cast_ofNat, Int.reduceSub, distLayer_zero_one hconn huv, Set.ncard_singleton]; omega

/-- Symmetric closer-set layer expansion when `G.diam = 3`. -/
theorem ncard_closerSet_symm_of_diam_eq_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = 3) {u v : V} (huv : G.Adj u v) :
    (G.closerSet v u).ncard =
      1 + (distLayer G u v 2 1).ncard + (distLayer G u v 3 2).ncard := by
  simpa only [distLayer_comm G u v] using ncard_closerSet_of_diam_eq_three hconn hd huv.symm

/-- Explicit equidistant-set layer expansion when `G.diam = 3`. -/
theorem ncard_equidistantSet_of_diam_eq_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = 3) {u v : V} (huv : G.Adj u v) :
    (G.equidistantSet u v).ncard =
      (distLayer G u v 1 1).ncard + (distLayer G u v 2 2).ncard +
        (distLayer G u v 3 3).ncard := by
  rw [ncard_equidistantSet_eq_sum_Icc_nat hconn huv, hd,
    (by decide : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ))]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat]; omega

/-- Explicit closer-set layer expansion when `G.diam = 4`. -/
theorem ncard_closerSet_of_diam_eq_four [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hd : G.diam = 4) {u v : V} (huv : G.Adj u v) :
    (G.closerSet u v).ncard =
      1 + (distLayer G u v 1 2).ncard + (distLayer G u v 2 3).ncard +
        (distLayer G u v 3 4).ncard := by
  rw [ncard_closerSet_eq_sum_Icc_nat hconn huv, hd,
    (by decide : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ))]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one, sub_self,
    Nat.cast_ofNat, Int.reduceSub, distLayer_zero_one hconn huv, Set.ncard_singleton]; omega

/-- Symmetric closer-set layer expansion when `G.diam = 4`. -/
theorem ncard_closerSet_symm_of_diam_eq_four [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hd : G.diam = 4) {u v : V} (huv : G.Adj u v) :
    (G.closerSet v u).ncard =
      1 + (distLayer G u v 2 1).ncard + (distLayer G u v 3 2).ncard +
        (distLayer G u v 4 3).ncard := by
  simpa only [distLayer_comm G u v] using ncard_closerSet_of_diam_eq_four hconn hd huv.symm

/-- Explicit equidistant-set layer expansion when `G.diam = 4`. -/
theorem ncard_equidistantSet_of_diam_eq_four [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = 4) {u v : V} (huv : G.Adj u v) :
    (G.equidistantSet u v).ncard =
      (distLayer G u v 1 1).ncard + (distLayer G u v 2 2).ncard +
        (distLayer G u v 3 3).ncard + (distLayer G u v 4 4).ncard := by
  rw [ncard_equidistantSet_eq_sum_Icc_nat hconn huv, hd,
    (by decide : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ))]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat]; omega

/-- Explicit closer-set layer expansion when `G.diam = 5`. -/
theorem ncard_closerSet_of_diam_eq_five [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hd : G.diam = 5) {u v : V} (huv : G.Adj u v) :
    (G.closerSet u v).ncard =
      1 + (distLayer G u v 1 2).ncard + (distLayer G u v 2 3).ncard +
        (distLayer G u v 3 4).ncard + (distLayer G u v 4 5).ncard := by
  rw [ncard_closerSet_eq_sum_Icc_nat hconn huv, hd,
    (by decide : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ))]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one, sub_self,
    Nat.cast_ofNat, Int.reduceSub, distLayer_zero_one hconn huv, Set.ncard_singleton]; omega

/-- Symmetric closer-set layer expansion when `G.diam = 5`. -/
theorem ncard_closerSet_symm_of_diam_eq_five [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hd : G.diam = 5) {u v : V} (huv : G.Adj u v) :
    (G.closerSet v u).ncard =
      1 + (distLayer G u v 2 1).ncard + (distLayer G u v 3 2).ncard +
        (distLayer G u v 4 3).ncard + (distLayer G u v 5 4).ncard := by
  simpa only [distLayer_comm G u v] using ncard_closerSet_of_diam_eq_five hconn hd huv.symm

/-- Explicit equidistant-set layer expansion when `G.diam = 5`. -/
theorem ncard_equidistantSet_of_diam_eq_five [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = 5) {u v : V} (huv : G.Adj u v) :
    (G.equidistantSet u v).ncard =
      (distLayer G u v 1 1).ncard + (distLayer G u v 2 2).ncard +
        (distLayer G u v 3 3).ncard + (distLayer G u v 4 4).ncard +
        (distLayer G u v 5 5).ncard := by
  rw [ncard_equidistantSet_eq_sum_Icc_nat hconn huv, hd,
    (by decide : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ))]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat]; omega

/-- Layer-sum characterization of `G.IsNicelyDistanceBalancedWith γ` on a finite graph:
for every edge `u ~ v`, both opposite layer sums over `1 ≤ i ≤ G.diam` equal `γ`. -/
theorem eq_1_isNicelyDistanceBalancedWith_iff [Finite V] {G : SimpleGraph V} {γ : ℕ} :
    G.IsNicelyDistanceBalancedWith γ ↔
      G.Connected ∧ 1 ≤ γ ∧ 1 ≤ G.diam ∧
        ∀ u v : V, G.Adj u v →
          (∑ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), (distLayer G u v i (i - 1)).ncard) = γ ∧
          (∑ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), (distLayer G u v (i - 1) i).ncard) = γ := by
  rw [isNicelyDistanceBalancedWith_iff]
  refine and_congr_right fun hconn ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun u v ↦ imp_congr_right fun huv ↦ ?_
  rw [← ncard_closerSet_symm_eq_sum_distLayer hconn huv,
    ← ncard_closerSet_eq_sum_distLayer hconn huv, and_comm]

/-- An edge `u ~ v` in `G` is *balanced* (with target index `G.diam + 1`) if `G.Adj u v` and both
opposite closer sets `G.closerSet u v` and `G.closerSet v u` have cardinality `G.diam + 1`. -/
def IsBalancedEdge (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ (G.closerSet u v).ncard = G.diam + 1 ∧ (G.closerSet v u).ncard = G.diam + 1

theorem isBalancedEdge_def (G : SimpleGraph V) (u v : V) :
    IsBalancedEdge G u v ↔
      G.Adj u v ∧ (G.closerSet u v).ncard = G.diam + 1 ∧
        (G.closerSet v u).ncard = G.diam + 1 := .rfl

@[simp, grind =]
theorem isBalancedEdge_iff {G : SimpleGraph V} {u v : V} :
    IsBalancedEdge G u v ↔
      G.Adj u v ∧ (G.closerSet u v).ncard = G.diam + 1 ∧
        (G.closerSet v u).ncard = G.diam + 1 := .rfl

/-- Adjacency projection from `IsBalancedEdge`. -/
theorem IsBalancedEdge.adj {G : SimpleGraph V} {u v : V} (h : IsBalancedEdge G u v) :
    G.Adj u v := h.1

/-- Left closer-set cardinality projection from `IsBalancedEdge`. -/
theorem IsBalancedEdge.ncard_closerSet {G : SimpleGraph V} {u v : V}
    (h : IsBalancedEdge G u v) : (G.closerSet u v).ncard = G.diam + 1 := h.2.1

/-- Right closer-set cardinality projection from `IsBalancedEdge`. -/
theorem IsBalancedEdge.ncard_closerSet_symm {G : SimpleGraph V} {u v : V}
    (h : IsBalancedEdge G u v) : (G.closerSet v u).ncard = G.diam + 1 := h.2.2

/-- Symmetry of `IsBalancedEdge`. -/
theorem IsBalancedEdge.symm {G : SimpleGraph V} {u v : V} (h : IsBalancedEdge G u v) :
    IsBalancedEdge G v u := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Layer-sum characterization of `IsBalancedEdge` on a connected finite graph. -/
theorem isBalancedEdge_iff_sum_distLayer [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} :
    IsBalancedEdge G u v ↔
      G.Adj u v ∧
        (∑ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), (distLayer G u v i (i - 1)).ncard) =
          G.diam + 1 ∧
        (∑ i ∈ Finset.Icc (1 : ℤ) (G.diam : ℤ), (distLayer G u v (i - 1) i).ncard) =
          G.diam + 1 := by
  rw [isBalancedEdge_iff]
  refine and_congr_right fun huv ↦ ?_
  rw [← ncard_closerSet_symm_eq_sum_distLayer hconn huv,
    ← ncard_closerSet_eq_sum_distLayer hconn huv, and_comm]

/-- Every edge of a graph satisfying `G.IsNicelyDistanceBalancedWith (G.diam + 1)` is balanced. -/
theorem IsNicelyDistanceBalancedWith.isBalancedEdge {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith (G.diam + 1)) {u v : V} (huv : G.Adj u v) :
    IsBalancedEdge G u v :=
  ⟨huv, hndb.ncard_closerSet_eq huv, hndb.ncard_closerSet_symm_eq huv⟩

end CloserSetDecompositions

/-! ### 4. Regular Neighborhood Decompositions and Order Parity -/

section RegularPreliminary

variable {V : Type*}

/-- Along any edge `u ~ v`, the neighborhood `G.neighborSet u` partitions into `{v}`,
`distLayer G u v 1 1`, and `distLayer G u v 1 2`. -/
theorem neighborSet_eq_union_distLayer_left {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.neighborSet u = {v} ∪ distLayer G u v 1 1 ∪ distLayer G u v 1 2 := by
  ext w
  simp only [mem_neighborSet, Set.mem_union, Set.mem_singleton_iff, mem_distLayer,
    Nat.cast_eq_one]
  refine ⟨fun huw ↦ ?_, ?_⟩
  · have hwu : G.dist w u = 1 := dist_eq_one_iff_adj.mpr huw.symm
    have hrwv : G.Reachable w v := huw.symm.reachable.trans huv.reachable
    have htri : G.dist w v ≤ G.dist w u + G.dist u v :=
      huw.symm.reachable.dist_triangle_left v
    rw [hwu, dist_eq_one_iff_adj.mpr huv] at htri
    interval_cases hwv : G.dist w v
    · exact .inl (.inl (hrwv.dist_eq_zero_iff.mp hwv))
    · exact .inl (.inr ⟨hwu, by omega⟩)
    · exact .inr ⟨hwu, by omega⟩
  · rintro ((rfl | ⟨hwu, _⟩) | ⟨hwu, _⟩)
    · exact huv
    · exact (dist_eq_one_iff_adj.mp hwu).symm
    · exact (dist_eq_one_iff_adj.mp hwu).symm

/-- Along any edge `u ~ v`, the neighborhood `G.neighborSet v` partitions into `{u}`,
`distLayer G u v 1 1`, and `distLayer G u v 2 1`. -/
theorem neighborSet_eq_union_distLayer_right {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.neighborSet v = {u} ∪ distLayer G u v 1 1 ∪ distLayer G u v 2 1 := by
  simpa only [distLayer_comm G u v] using neighborSet_eq_union_distLayer_left huv.symm

/-- Finite cardinality decomposition of `G.neighborSet u` along an edge `u ~ v`. -/
theorem ncard_neighborSet_eq_one_add_ncard_distLayer_left [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    (G.neighborSet u).ncard =
      1 + (distLayer G u v 1 1).ncard + (distLayer G u v 1 2).ncard := by
  have hd1 : Disjoint ({v} : Set V) (distLayer G u v 1 1) := by
    rw [Set.disjoint_singleton_left, mem_distLayer]; rintro ⟨_, hv⟩; simp at hv
  have hd2 : Disjoint ({v} ∪ distLayer G u v 1 1) (distLayer G u v 1 2) := by
    refine Disjoint.union_left ?_ (disjoint_distLayer (by decide))
    rw [Set.disjoint_singleton_left, mem_distLayer]; rintro ⟨_, hv⟩; simp at hv
  rw [neighborSet_eq_union_distLayer_left huv, Set.ncard_union_eq hd2,
    Set.ncard_union_eq hd1, Set.ncard_singleton]

/-- Finite cardinality decomposition of `G.neighborSet v` along an edge `u ~ v`. -/
theorem ncard_neighborSet_eq_one_add_ncard_distLayer_right [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    (G.neighborSet v).ncard =
      1 + (distLayer G u v 1 1).ncard + (distLayer G u v 2 1).ncard := by
  simpa only [distLayer_comm G u v] using ncard_neighborSet_eq_one_add_ncard_distLayer_left huv.symm

/-- In a `k`-regular finite graph, every edge `u ~ v` satisfies
`1 + (distLayer G u v 1 1).ncard + (distLayer G u v 1 2).ncard = k` and
`1 + (distLayer G u v 1 1).ncard + (distLayer G u v 2 1).ncard = k`. -/
theorem degree_eq_one_add_ncard_distLayer [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) {u v : V} (huv : G.Adj u v) :
    1 + (distLayer G u v 1 1).ncard + (distLayer G u v 1 2).ncard = k ∧
      1 + (distLayer G u v 1 1).ncard + (distLayer G u v 2 1).ncard = k := by
  have hu : (G.neighborSet u).ncard = k := G.ncard_neighborSet u ▸ hreg u
  have hv : (G.neighborSet v).ncard = k := G.ncard_neighborSet v ▸ hreg v
  exact ⟨(ncard_neighborSet_eq_one_add_ncard_distLayer_left huv).symm.trans hu,
    (ncard_neighborSet_eq_one_add_ncard_distLayer_right huv).symm.trans hv⟩

/-- Along any edge `u ~ v` of a finite regular graph, the opposite layers `distLayer G u v 1 2`
and `distLayer G u v 2 1` have equal cardinality. -/
theorem lemma_2_2 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {u v : V} (huv : G.Adj u v) :
    (distLayer G u v 1 2).ncard = (distLayer G u v 2 1).ncard := by
  obtain ⟨h1, h2⟩ := degree_eq_one_add_ncard_distLayer hreg huv; omega

/-- Every finite graph of odd regularity `k` has an even number of vertices (`Fintype.card V`). -/
theorem even_card_of_isRegularOfDegree_odd [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : Odd k) :
    Even (Fintype.card V) := by
  classical
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : V, G.degree v = Fintype.card V * k := by simp [hreg.degree_eq]
  have heven_prod : Even (Fintype.card V * k) := ⟨G.edgeFinset.card, by omega⟩
  exact (Nat.even_mul.mp heven_prod).resolve_right (Nat.not_even_iff_odd.mpr hk)

/-- Every finite nicely distance-balanced graph with index `d + 1` where `G.diam = d` satisfies
`2 ≤ d` (since `d = 1` forces `G = ⊤`, whose index is `1 ≠ 2`). -/
theorem two_le_diam_of_ndb_diam_add_one [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hdiam : G.diam = d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) :
    2 ≤ d := by
  have : Nontrivial V := hndb.nontrivial
  have hd1 : 1 ≤ d := hdiam ▸ hndb.one_le_diam
  by_contra hlt
  have hd_eq : d = 1 := by omega
  subst hd_eq
  have htop : G = ⊤ := diam_eq_one.mp hdiam
  subst htop
  have h1 := hndb.unique isNicelyDistanceBalancedWith_top
  omega

end RegularPreliminary

/-! ### 5. Diametral Geodesics, the Extra Vertex, and Its Level -/

section GeodesicSetup

variable {V : Type*}

/-- A sequence `x : ℕ → V` is a shortest path (geodesic) of length `d` in `G` if consecutive
vertices `x i` and `x (i + 1)` are adjacent for `i < d` and `G.dist (x 0) (x d) = d`. -/
def IsGeodesicOfLength (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) : Prop :=
  (∀ i < d, G.Adj (x i) (x (i + 1))) ∧ G.dist (x 0) (x d) = d

theorem isGeodesicOfLength_def (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) :
    IsGeodesicOfLength G d x ↔
      (∀ i < d, G.Adj (x i) (x (i + 1))) ∧ G.dist (x 0) (x d) = d := .rfl

@[simp, grind =]
theorem isGeodesicOfLength_iff {G : SimpleGraph V} {d : ℕ} {x : ℕ → V} :
    IsGeodesicOfLength G d x ↔
      (∀ i < d, G.Adj (x i) (x (i + 1))) ∧ G.dist (x 0) (x d) = d := .rfl

/-- Consecutive adjacency along a geodesic of length `d`. -/
theorem IsGeodesicOfLength.adj {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi : i < d) : G.Adj (x i) (x (i + 1)) := hx.1 i hi

/-- Endpoint distance along a geodesic of length `d`. -/
theorem IsGeodesicOfLength.dist_endpoints {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) : G.dist (x 0) (x d) = d := hx.2

private lemma walk_adj_getVert_succ {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {i : ℕ}, i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons hadj _, 0, _ => by simpa using hadj
  | _, _, .cons _ q, i + 1, hi => by
    rw [Walk.length_cons] at hi; simpa using walk_adj_getVert_succ q (by omega)

/-- On a connected graph, any pair of vertices at distance `d` is joined by a geodesic sequence
`x : ℕ → V` of length `d` with `x 0 = u` and `x d = v`. -/
theorem exists_isGeodesicOfLength_of_dist_eq {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {d : ℕ} (hd : G.dist u v = d) :
    ∃ x : ℕ → V, IsGeodesicOfLength G d x ∧ x 0 = u ∧ x d = v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hlen : p.length = d := hp.trans hd
  subst hlen
  refine ⟨p.getVert, ⟨fun _ hi ↦ walk_adj_getVert_succ p hi, ?_⟩,
    Walk.getVert_zero p, Walk.getVert_length p⟩
  rw [Walk.getVert_zero, Walk.getVert_length, hp]

/-- Every connected graph admits a geodesic sequence of length `G.diam`. -/
theorem exists_diam_isGeodesicOfLength {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ x : ℕ → V, IsGeodesicOfLength G G.diam x := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨x, hx, -, -⟩ := exists_isGeodesicOfLength_of_dist_eq hconn huv
  exact ⟨x, hx⟩

/-- Reversing a geodesic of length `d` via `i ↦ x (d - i)` yields a geodesic of length `d`. -/
theorem IsGeodesicOfLength.reverse {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) : IsGeodesicOfLength G d (fun i ↦ x (d - i)) := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · dsimp only
    have hstep : d - i = d - (i + 1) + 1 := by omega
    rw [hstep]; exact (hx.adj (by omega)).symm
  · dsimp only; simpa [SimpleGraph.dist_comm] using hx.dist_endpoints

private lemma reachable_and_dist_le_of_step_adj {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hadj : ∀ i < d, G.Adj (x i) (x (i + 1))) :
    ∀ {i k : ℕ}, i + k ≤ d → G.Reachable (x i) (x (i + k)) ∧ G.dist (x i) (x (i + k)) ≤ k
  | i, 0, _ => ⟨Reachable.refl _, by simp⟩
  | i, k + 1, hik => by
    obtain ⟨hr, hd⟩ := reachable_and_dist_le_of_step_adj hadj (i := i) (k := k) (by omega)
    have hstep : G.Adj (x (i + k)) (x (i + k + 1)) := hadj (i + k) (by omega)
    rw [← add_assoc]
    refine ⟨hr.trans hstep.reachable, ?_⟩
    have htri : G.dist (x i) (x (i + k + 1)) ≤
        G.dist (x i) (x (i + k)) + G.dist (x (i + k)) (x (i + k + 1)) :=
      hr.dist_triangle_left _
    rw [dist_eq_one_iff_adj.mpr hstep] at htri; omega

/-- Exact pairwise distance `G.dist (x i) (x j) = j - i` for `i ≤ j ≤ d` along a geodesic. -/
theorem IsGeodesicOfLength.dist_eq {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d) :
    G.dist (x i) (x j) = j - i := by
  obtain ⟨hr0i, hd0i⟩ := reachable_and_dist_le_of_step_adj hx.1 (i := 0) (k := i) (by omega)
  obtain ⟨hrij, hdij⟩ := reachable_and_dist_le_of_step_adj hx.1 (i := i) (k := j - i) (by omega)
  obtain ⟨_, hdjd⟩ := reachable_and_dist_le_of_step_adj hx.1 (i := j) (k := d - j) (by omega)
  simp only [zero_add] at hr0i hd0i
  have hij_eq : i + (j - i) = j := by omega
  have hjd_eq : j + (d - j) = d := by omega
  rw [hij_eq] at hrij hdij; rw [hjd_eq] at hdjd
  have htri1 := hr0i.dist_triangle_left (x d)
  have htri2 := hrij.dist_triangle_left (x d)
  have h0d := hx.2; omega

/-- Exact pairwise distance `G.dist (x i) (x j) = i - j` for `j ≤ i ≤ d` along a geodesic. -/
theorem IsGeodesicOfLength.dist_eq_of_ge {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i j : ℕ} (hji : j ≤ i) (hid : i ≤ d) :
    G.dist (x i) (x j) = i - j := by rw [SimpleGraph.dist_comm, hx.dist_eq hji hid]

/-- A geodesic of length `d` is injective on `{0, …, d}`. -/
theorem IsGeodesicOfLength.injOn {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    x i = x j ↔ i = j := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases le_total i j with hij | hji
  · have hd := hx.dist_eq hij hj; rw [heq, dist_self] at hd; omega
  · have hd := hx.dist_eq hji hi; rw [heq, dist_self] at hd; omega

/-- Every geodesic vertex `x i` with `1 ≤ i ≤ d` lies in
`distLayer G (x 1) (x 0) ((i : ℤ) - 1) (i : ℤ)`. -/
theorem IsGeodesicOfLength.mem_distLayer_one_zero {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    x i ∈ distLayer G (x 1) (x 0) ((i : ℤ) - 1) (i : ℤ) := by
  rw [mem_distLayer, hx.dist_eq_of_ge hi1 hid, hx.dist_eq_of_ge (Nat.zero_le i) hid]; omega

/-- Every geodesic vertex `x i` with `1 ≤ i ≤ d` belongs to `G.closerSet (x 1) (x 0)`. -/
theorem IsGeodesicOfLength.mem_closerSet_one_zero {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    x i ∈ G.closerSet (x 1) (x 0) := by
  obtain ⟨hr01, _⟩ := reachable_and_dist_le_of_step_adj hx.1 (i := 0) (k := 1) (by omega)
  obtain ⟨hr1i, _⟩ := reachable_and_dist_le_of_step_adj hx.1 (i := 1) (k := i - 1) (by omega)
  simp only [zero_add] at hr01
  have h1i : 1 + (i - 1) = i := by omega
  rw [h1i] at hr1i
  rw [Reachable.mem_closerSet_iff hr1i.symm (hr1i.symm.trans hr01.symm),
    hx.dist_eq_of_ge hi1 hid, hx.dist_eq_of_ge (Nat.zero_le i) hid]; omega

/-- Unique existence of the extra vertex $u \in W_{x_1, x_0} \setminus \{x_1, \dots, x_d\}$
along a diametral geodesic `x` in a finite graph with `G.IsNicelyDistanceBalancedWith (d + 1)`
and `G.diam = d`. -/
theorem existsUnique_extra_vert [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    ∃! u : V, u ∈ G.closerSet (x 1) (x 0) ∧ u ∉ x '' Set.Icc 1 d := by
  have hd1 : 1 ≤ d := hdiam ▸ hndb.one_le_diam
  have hcard_cl := hndb.ncard_closerSet_symm_eq (hx.adj (by omega : 0 < d))
  have hsub : x '' Set.Icc 1 d ⊆ G.closerSet (x 1) (x 0) := by
    rintro _ ⟨i, ⟨hi1, hid⟩, rfl⟩; exact hx.mem_closerSet_one_zero hi1 hid
  have hinj : Set.InjOn x (Set.Icc 1 d) := fun i hi j hj hij ↦ (hx.injOn hi.2 hj.2).mp hij
  have hcard_im : (x '' Set.Icc 1 d).ncard = d := by
    rw [hinj.ncard_image, ← Finset.coe_Icc 1 d, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hsdiff : (G.closerSet (x 1) (x 0) \ (x '' Set.Icc 1 d)).ncard = 1 := by
    rw [Set.ncard_sdiff hsub, hcard_cl, hcard_im]; omega
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hsdiff
  have hu_mem : u ∈ G.closerSet (x 1) (x 0) \ (x '' Set.Icc 1 d) := hu ▸ Set.mem_singleton u
  refine ⟨u, hu_mem, fun w hw ↦ ?_⟩
  have hmem : w ∈ G.closerSet (x 1) (x 0) \ (x '' Set.Icc 1 d) := hw
  simpa [hu] using hmem

/-- The unique extra vertex $u \in W_{x_1, x_0} \setminus \{x_1, \dots, x_d\}$ associated with a
diametral geodesic `x` (defaulting to `x 0` outside the geodesic setup). -/
noncomputable def geodesicExtraVert (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) : V :=
  @dite V (∃ u : V, u ∈ G.closerSet (x 1) (x 0) ∧ u ∉ x '' Set.Icc 1 d)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x 0)

theorem geodesicExtraVert_def (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) :
    geodesicExtraVert G d x =
      @dite V (∃ u : V, u ∈ G.closerSet (x 1) (x 0) ∧ u ∉ x '' Set.Icc 1 d)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x 0) := by rfl

/-- The level $\ell = \ell(x_0, x_1) = d_G(u, x_0)$ of the extra vertex `geodesicExtraVert G d x`
from `x 0`. -/
noncomputable def geodesicExtraLevel (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) : ℕ :=
  G.dist (geodesicExtraVert G d x) (x 0)

theorem geodesicExtraLevel_def (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) :
    geodesicExtraLevel G d x = G.dist (geodesicExtraVert G d x) (x 0) := by rfl

private lemma geodesicExtraVert_spec [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    geodesicExtraVert G d x ∈ G.closerSet (x 1) (x 0) ∧
      geodesicExtraVert G d x ∉ x '' Set.Icc 1 d := by
  have hex := (existsUnique_extra_vert hndb hdiam hx).exists
  rw [geodesicExtraVert_def]; split_ifs; exact hex.choose_spec

/-- `geodesicExtraVert G d x` belongs to `G.closerSet (x 1) (x 0)`. -/
theorem geodesicExtraVert_mem_closerSet [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    geodesicExtraVert G d x ∈ G.closerSet (x 1) (x 0) :=
  (geodesicExtraVert_spec hndb hdiam hx).1

/-- `geodesicExtraVert G d x` does not belong to `x '' Set.Icc 1 d`. -/
theorem geodesicExtraVert_notMem_geodesic [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    geodesicExtraVert G d x ∉ x '' Set.Icc 1 d :=
  (geodesicExtraVert_spec hndb hdiam hx).2

/-- Any vertex `w ∈ G.closerSet (x 1) (x 0)` outside `x '' Set.Icc 1 d` equals
`geodesicExtraVert G d x`. -/
theorem eq_geodesicExtraVert_of_mem [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {w : V} (hw : w ∈ G.closerSet (x 1) (x 0))
    (hnot : w ∉ x '' Set.Icc 1 d) : w = geodesicExtraVert G d x :=
  (existsUnique_extra_vert hndb hdiam hx).unique ⟨hw, hnot⟩ (geodesicExtraVert_spec hndb hdiam hx)

/-- `geodesicExtraVert G d x` is distinct from `x i` for every `i ≤ d` (including `i = 0`). -/
theorem geodesicExtraVert_ne_x [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi : i ≤ d) : geodesicExtraVert G d x ≠ x i := by
  intro heq
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact right_notMem_closerSet (heq ▸ geodesicExtraVert_mem_closerSet hndb hdiam hx)
  · exact geodesicExtraVert_notMem_geodesic hndb hdiam hx ⟨i, ⟨hpos, hi⟩, heq.symm⟩

/-- Exact set decomposition `G.closerSet (x 1) (x 0) = insert (geodesicExtraVert G d x)
(x '' Set.Icc 1 d)`. -/
theorem closerSet_one_zero_eq_insert [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    G.closerSet (x 1) (x 0) = insert (geodesicExtraVert G d x) (x '' Set.Icc 1 d) := by
  ext w; simp only [Set.mem_insert_iff]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · by_cases hmem : w ∈ x '' Set.Icc 1 d
    · exact .inr hmem
    · exact .inl (eq_geodesicExtraVert_of_mem hndb hdiam hx hw hmem)
  · rintro (rfl | ⟨i, ⟨hi1, hid⟩, rfl⟩)
    · exact geodesicExtraVert_mem_closerSet hndb hdiam hx
    · exact hx.mem_closerSet_one_zero hi1 hid

/-- Distance from `geodesicExtraVert G d x` to `x 0` equals `geodesicExtraLevel G d x`. -/
theorem geodesicExtraVert_dist_zero (G : SimpleGraph V) (d : ℕ) (x : ℕ → V) :
    G.dist (geodesicExtraVert G d x) (x 0) = geodesicExtraLevel G d x := by rfl

/-- Distance from `geodesicExtraVert G d x` to `x 1` equals `geodesicExtraLevel G d x - 1`. -/
theorem geodesicExtraVert_dist_one [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    G.dist (geodesicExtraVert G d x) (x 1) = geodesicExtraLevel G d x - 1 := by
  have hd1 : 1 ≤ d := hdiam ▸ hndb.one_le_diam
  have hadj01 : G.Adj (x 0) (x 1) := hx.adj (by omega)
  have hmem := (hndb.connected.mem_closerSet_iff).mp
    (geodesicExtraVert_mem_closerSet hndb hdiam hx)
  have htri : G.dist (geodesicExtraVert G d x) (x 0) ≤
      G.dist (geodesicExtraVert G d x) (x 1) + G.dist (x 1) (x 0) :=
    hndb.connected.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hadj01.symm] at htri
  rw [geodesicExtraLevel_def] at *; omega

/-- Lower bound `2 ≤ geodesicExtraLevel G d x`. -/
theorem two_le_geodesicExtraLevel [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) : 2 ≤ geodesicExtraLevel G d x := by
  have hd1 : 1 ≤ d := hdiam ▸ hndb.one_le_diam
  have hlt := (hndb.connected.mem_closerSet_iff).mp
    (geodesicExtraVert_mem_closerSet hndb hdiam hx)
  rw [← geodesicExtraLevel_def] at hlt
  by_contra hlt2
  have h1 : G.dist (geodesicExtraVert G d x) (x 1) = 0 := by omega
  exact geodesicExtraVert_ne_x hndb hdiam hx hd1 (hndb.connected.dist_eq_zero_iff.mp h1)

/-- Upper bound `geodesicExtraLevel G d x ≤ d`. -/
theorem geodesicExtraLevel_le_diam [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d) :
    geodesicExtraLevel G d x ≤ d := by
  have : Nonempty V := hndb.connected.nonempty
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hndb.connected
  rw [geodesicExtraLevel_def, ← hdiam]; exact dist_le_diam hed

/-- `geodesicExtraVert G d x` lies in
`distLayer G (x 1) (x 0) ((geodesicExtraLevel G d x : ℤ) - 1) (geodesicExtraLevel G d x : ℤ)`. -/
theorem geodesicExtraVert_mem_distLayer [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    geodesicExtraVert G d x ∈
      distLayer G (x 1) (x 0) ((geodesicExtraLevel G d x : ℤ) - 1)
        (geodesicExtraLevel G d x : ℤ) := by
  have h2 := two_le_geodesicExtraLevel hndb hdiam hx
  rw [mem_distLayer, geodesicExtraVert_dist_one hndb hdiam hx, geodesicExtraVert_dist_zero]; omega

/-- Adjacency between `x 1` and `geodesicExtraVert G d x` holds iff `geodesicExtraLevel G d x = 2`.
-/
theorem adj_x_one_geodesicExtraVert_iff [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    G.Adj (x 1) (geodesicExtraVert G d x) ↔ geodesicExtraLevel G d x = 2 := by
  have h2 := two_le_geodesicExtraLevel hndb hdiam hx
  rw [adj_comm, ← dist_eq_one_iff_adj, geodesicExtraVert_dist_one hndb hdiam hx]; omega

/-- At the extra level `ℓ = geodesicExtraLevel G d x`, the layer
`distLayer G (x 1) (x 0) ((ℓ : ℤ) - 1) (ℓ : ℤ)` equals `{geodesicExtraVert G d x, x ℓ}`. -/
theorem distLayer_geodesicExtraLevel [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) :
    distLayer G (x 1) (x 0) ((geodesicExtraLevel G d x : ℤ) - 1)
        (geodesicExtraLevel G d x : ℤ) =
      {geodesicExtraVert G d x, x (geodesicExtraLevel G d x)} := by
  set ℓ := geodesicExtraLevel G d x
  have h2 : 2 ≤ ℓ := two_le_geodesicExtraLevel hndb hdiam hx
  have hle : ℓ ≤ d := geodesicExtraLevel_le_diam hndb hdiam
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hcl := distLayer_sub_closerSet hndb.connected _ _ _ hw
    rw [closerSet_one_zero_eq_insert hndb hdiam hx] at hcl
    rcases hcl with rfl | ⟨i, ⟨_, hid⟩, rfl⟩
    · exact .inl rfl
    · have hw2 := hw.2; rw [hx.dist_eq_of_ge (Nat.zero_le i) hid] at hw2
      exact .inr (congrArg x (by omega))
  · rintro (rfl | rfl)
    · exact geodesicExtraVert_mem_distLayer hndb hdiam hx
    · exact hx.mem_distLayer_one_zero (by omega) hle

/-- At every level `1 ≤ i ≤ d` with `i ≠ geodesicExtraLevel G d x`, the layer
`distLayer G (x 1) (x 0) ((i : ℤ) - 1) (i : ℤ)` is the singleton `{x i}`. -/
theorem distLayer_ne_geodesicExtraLevel [Finite V] {G : SimpleGraph V} {d : ℕ} {x : ℕ → V}
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d)
    (hne : i ≠ geodesicExtraLevel G d x) :
    distLayer G (x 1) (x 0) ((i : ℤ) - 1) (i : ℤ) = {x i} := by
  ext w; simp only [Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hx.mem_distLayer_one_zero hi1 hid⟩
  have hcl := distLayer_sub_closerSet hndb.connected _ _ _ hw
  rw [closerSet_one_zero_eq_insert hndb hdiam hx] at hcl
  rcases hcl with rfl | ⟨j, ⟨_, hjd⟩, rfl⟩
  · have hw2 := hw.2; rw [geodesicExtraVert_dist_zero] at hw2; omega
  · have hw2 := hw.2; rw [hx.dist_eq_of_ge (Nat.zero_le j) hjd] at hw2
    exact congrArg x (by omega)

/-- When `geodesicExtraLevel G d x = 2`, `distLayer G (x 1) (x 0) 1 2` equals
`{geodesicExtraVert G d x, x 2}`. -/
theorem distLayer_one_two_of_geodesicExtraLevel_eq_two [Finite V] {G : SimpleGraph V} {d : ℕ}
    {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : geodesicExtraLevel G d x = 2) :
    distLayer G (x 1) (x 0) 1 2 = {geodesicExtraVert G d x, x 2} := by
  have h := distLayer_geodesicExtraLevel hndb hdiam hx; rw [hℓ] at h; simpa using h

/-- When `3 ≤ geodesicExtraLevel G d x`, `distLayer G (x 1) (x 0) 1 2 = {x 2}`. -/
theorem distLayer_one_two_of_three_le_geodesicExtraLevel [Finite V] {G : SimpleGraph V} {d : ℕ}
    {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) :
    distLayer G (x 1) (x 0) 1 2 = {x 2} := by
  have hle := geodesicExtraLevel_le_diam hndb hdiam (x := x)
  simpa using
    distLayer_ne_geodesicExtraLevel hndb hdiam hx (i := 2) (by omega) (by omega) (by omega)

/-- When `geodesicExtraLevel G d x = 2`, `(distLayer G (x 1) (x 0) 1 2).ncard = 2`. -/
theorem ncard_distLayer_one_two_of_geodesicExtraLevel_eq_two [Finite V] {G : SimpleGraph V}
    {d : ℕ} {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : geodesicExtraLevel G d x = 2) :
    (distLayer G (x 1) (x 0) 1 2).ncard = 2 := by
  have hle := geodesicExtraLevel_le_diam hndb hdiam (x := x)
  rw [distLayer_one_two_of_geodesicExtraLevel_eq_two hndb hdiam hx hℓ,
    Set.ncard_pair (geodesicExtraVert_ne_x hndb hdiam hx (by omega))]

/-- When `3 ≤ geodesicExtraLevel G d x`, `(distLayer G (x 1) (x 0) 1 2).ncard = 1`. -/
theorem ncard_distLayer_one_two_of_three_le_geodesicExtraLevel [Finite V] {G : SimpleGraph V}
    {d : ℕ} {x : ℕ → V} (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) (hdiam : G.diam = d)
    (hx : IsGeodesicOfLength G d x) (hℓ : 3 ≤ geodesicExtraLevel G d x) :
    (distLayer G (x 1) (x 0) 1 2).ncard = 1 := by
  rw [distLayer_one_two_of_three_le_geodesicExtraLevel hndb hdiam hx hℓ, Set.ncard_singleton]

end GeodesicSetup

end Papers.arxiv_2105_10655
