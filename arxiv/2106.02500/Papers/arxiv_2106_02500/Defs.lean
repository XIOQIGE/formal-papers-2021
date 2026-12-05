module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Distance Parameters, and Preliminary Bounds for Triangle-Free and $C_4$-Free Graphs

This module formalizes the terminology, distance parameters, graph constructions, geodesic-walk
and neighborhood-disjointness lemmas, the $C_4$-free closed $2$-ball lower bound, and the
Erdős–Pach–Pollack–Tuza diameter upper bounds used throughout Dankelmann and Mafunda,
*On the difference between proximity and other distance parameters in triangle-free graphs and
$C_4$-free graphs* (`arXiv:2106.02500v1`), under standard Lean axioms.

## Main declarations
* Closed neighborhoods and integer-indexed distance layers: `closedNeighborSet_eq_metricBall_one`,
  `distLayer`, `distLayer_def`, `distLayer_natCast_eq_metricSphere`, `distLayer_of_neg`,
  `mem_distLayer_natCast_iff_of_connected`, `mem_distLayer_iff_of_connected`, `distAtMost`,
  `distAtMost_def`, `distAtMost_natCast_eq_metricBall`, `distAtMost_of_neg`,
  `mem_distAtMost_natCast_iff_of_connected`, `mem_distAtMost_iff_of_connected`, `distAtLeast`,
  `distAtLeast_def`, `distAtLeast_of_nonpos`, `mem_distAtLeast_natCast_iff_of_connected`,
  `mem_distAtLeast_iff_of_connected`.
* Vertex-to-set and subset total distance: `distToSet`, `distToSet_def`, `distToSet_le_of_mem`,
  `le_distToSet_iff`, `totalDistOn`, `totalDistOn_def`, `totalDistOn_empty`,
  `totalDistOn_singleton`, `totalDistOn_univ`, `totalDistOn_le_transmission`,
  `totalDistOn_union_disjoint`, `totalDistOn_biUnion_disjoint`,
  `transmission_eq_totalDistOn_add_of_compl`.
* Average distance, proximity, remoteness, median/margin vertices, and graph radius: `avgDist`,
  `avgDist_def`, `avgDist_nonneg`, `avgDist_sub_avgDist`, `iso_avgDist_eq`,
  `one_le_avgDist_of_connected`, `proximity`, `proximity_def`, `remoteness`, `remoteness_def`,
  `proximity_le_avgDist`, `avgDist_le_remoteness`, `proximity_le_remoteness`,
  `exists_avgDist_eq_proximity`, `exists_avgDist_eq_remoteness`, `le_proximity_iff`,
  `remoteness_le_iff`, `proximity_nonneg`, `one_le_proximity_of_connected`, `iso_proximity_eq`,
  `iso_remoteness_eq`, `IsMedianVertex`, `isMedianVertex_def`, `isMedianVertex_iff`,
  `IsMarginVertex`, `isMarginVertex_def`, `isMarginVertex_iff`, `exists_isMedianVertex`,
  `exists_isMarginVertex`, `isMedianVertex_iff_avgDist_eq_proximity`,
  `isMarginVertex_iff_avgDist_eq_remoteness`, `graphRadius`, `graphRadius_def`,
  `coe_graphRadius_of_connected`, `graphRadius_eq_iff_of_connected`,
  `graphRadius_le_diam_of_connected`, `one_le_graphRadius_of_connected`,
  `exists_mem_center_eccent_eq_graphRadius`, `le_graphRadius_iff_of_connected`,
  `graphRadius_le_of_eccent_le`, `graphRadius_le_of_forall_dist_le`, `iso_graphRadius_eq`.
* Subgraph-freeness, sequential sums, and edge distance/neighborhoods:
  `completeGraph_fin_three_free_iff_cliqueFree`, `seqSumGraph`, `seqSumGraph_def`,
  `seqSumGraph_adj`, `seqSumGraph_adj_same`, `seqSumGraph_adj_succ`, `seqSumGraph_adj_pred`,
  `instDecidableRelSeqSumGraphAdj`, `fourBlockMod`, `fourBlockRepeat`, `fourBlockRepeat_def`,
  `fourBlockRepeat_adj`, `edgeNeighborSet`, `edgeNeighborSet_def`, `edgeNeighborSet_mk`,
  `mem_edgeNeighborSet_mk`, `edgeNeighborSet_mk_eq_union_closedNeighborSet_of_adj`, `edgeDist`,
  `edgeDist_def`, `edgeDist_mk`, `edgeDist_comm`, `edgeDist_le_of_mem`, `le_edgeDist_iff`,
  `disjoint_edgeNeighborSet_of_edgeDist_ge_three`, `ncard_edgeNeighborSet_ge_of_cliqueFree_three`.
* Geodesic walk and neighborhood disjointness toolkit: `dist_getVert_of_walk_length_eq_dist`,
  `dist_getVert_natAbs_of_walk_length_eq_dist`, `dist_start_getVert_of_walk_length_eq_dist`,
  `dist_end_getVert_of_walk_length_eq_dist`, `disjoint_closedNeighborSet_of_dist_ge_three`,
  `disjoint_neighborSet_of_dist_ge_three`, `disjoint_neighborSet_of_cliqueFree_three_adj`,
  `disjoint_metricBall_two_of_dist_ge_five`, `card_le_of_cliqueFree_three_minDegree`.
* Preliminary $C_4$-free $2$-ball and diameter bounds:
  `ncard_metricBall_two_ge_of_cycleFour_free_le`, `ncard_distAtMost_two_ge_of_cycleFour_free`,
  `diam_le_of_cliqueFree_three`, `diam_le_of_cycleFour_free`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2106.02500v1`):
* Section 1 (lines 101–108) and Section 2 (lines 199–237): `avgDist`, `proximity`, `remoteness`,
  `SimpleGraph.closedNeighborSet`, `SimpleGraph.setClosedNeighborSet`,
  `closedNeighborSet_eq_metricBall_one`, `distLayer`, `distAtMost`, `distAtLeast`, `distToSet`,
  `totalDistOn`, `IsMedianVertex`, `IsMarginVertex`, `graphRadius`,
  `completeGraph_fin_three_free_iff_cliqueFree`, `seqSumGraph`, `fourBlockRepeat`.
* Section 3, Lemma 3.1 (``, lines 385–388):
  `ncard_metricBall_two_ge_of_cycleFour_free_le`, `ncard_distAtMost_two_ge_of_cycleFour_free`.
* Section 4, Theorem 4.1 (``, lines 508–514): `diam_le_of_cliqueFree_three`,
  `diam_le_of_cycleFour_free`.
* Section 5, Definition 5.1 (lines 767–770): `edgeDist`, `edgeNeighborSet`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Closed Neighborhoods and Integer-Indexed Distance Sets -/

section DistanceSets

variable {V : Type*}
/-- The closed neighborhood $N[v]$ of $v$ (`G.closedNeighborSet v`) coincides with the closed metric
ball of radius $1$ around $v$. -/
theorem closedNeighborSet_eq_metricBall_one (G : SimpleGraph V) (v : V) :
    G.closedNeighborSet v = G.metricBall v 1 := by
  ext w; rw [G.mem_closedNeighborSet v w, SimpleGraph.mem_metricBall_iff, Nat.cast_one,
    SimpleGraph.edist_le_one_iff_adj_or_eq]
  exact ⟨fun h ↦ h.elim (fun hw ↦ Or.inr hw.symm) Or.inl,
    fun h ↦ h.elim Or.inr (fun hw ↦ Or.inl hw.symm)⟩
/-- The integer-indexed distance layer $N_i(v)$ of vertices at extended distance $i$ from $v$
(empty when $i < 0$). -/
def distLayer (G : SimpleGraph V) (v : V) (i : ℤ) : Set V :=
  if 0 ≤ i then {w | G.edist v w = (i.toNat : ℕ∞)} else ∅
/-- Characterization of `distLayer` via nonnegative natural-number indices. -/
theorem distLayer_def (G : SimpleGraph V) (v : V) (i : ℤ) :
    distLayer G v i = {w | ∃ k : ℕ, (k : ℤ) = i ∧ G.edist v w = (k : ℕ∞)} := by
  ext w; unfold distLayer; split_ifs with hi
  · exact ⟨fun hw ↦ ⟨i.toNat, Int.toNat_of_nonneg hi, hw⟩, by rintro ⟨k, rfl, hw⟩; simpa using hw⟩
  · exact ⟨False.elim, by rintro ⟨k, rfl, -⟩; exact hi (Int.natCast_nonneg k)⟩
/-- For a natural number $k$, `distLayer G v (k : ℤ)` is `G.metricSphere v k`. -/
@[simp] theorem distLayer_natCast_eq_metricSphere (G : SimpleGraph V) (v : V) (k : ℕ) :
    distLayer G v (k : ℤ) = G.metricSphere v k := by
  ext w; simp [distLayer, SimpleGraph.mem_metricSphere_iff]
/-- For a negative integer $i < 0$, `distLayer G v i` is empty. -/
@[simp] theorem distLayer_of_neg (G : SimpleGraph V) (v : V) {i : ℤ} (hi : i < 0) :
    distLayer G v i = ∅ := by simp [distLayer, not_le_of_gt hi]
/-- In a connected graph, membership in `distLayer G v (k : ℤ)` is equivalent to
`G.dist v w = k`. -/
theorem mem_distLayer_natCast_iff_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (v w : V) (k : ℕ) : w ∈ distLayer G v (k : ℤ) ↔ G.dist v w = k := by
  rw [distLayer_natCast_eq_metricSphere, SimpleGraph.mem_metricSphere_iff,
    ← (hconn v w).coe_dist_eq_edist, Nat.cast_inj]
/-- In a connected graph, membership in `distLayer G v i` is equivalent to
`(G.dist v w : ℤ) = i`. -/
theorem mem_distLayer_iff_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (v w : V) (i : ℤ) : w ∈ distLayer G v i ↔ (G.dist v w : ℤ) = i := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [distLayer_of_neg G v hi]
    exact ⟨False.elim, fun h ↦ absurd (h ▸ Int.natCast_nonneg (G.dist v w)) (not_le_of_gt hi)⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [mem_distLayer_natCast_iff_of_connected hconn, Nat.cast_inj]
/-- The integer-indexed closed metric ball $N_{\le i}(v)$ of vertices at extended distance at most
$i$ from $v$ (empty when $i < 0$). -/
def distAtMost (G : SimpleGraph V) (v : V) (i : ℤ) : Set V :=
  if 0 ≤ i then {w | G.edist v w ≤ (i.toNat : ℕ∞)} else ∅
/-- Characterization of `distAtMost` via nonnegative natural-number radii. -/
theorem distAtMost_def (G : SimpleGraph V) (v : V) (i : ℤ) :
    distAtMost G v i = {w | ∃ k : ℕ, (k : ℤ) = i ∧ G.edist v w ≤ (k : ℕ∞)} := by
  ext w; unfold distAtMost; split_ifs with hi
  · exact ⟨fun hw ↦ ⟨i.toNat, Int.toNat_of_nonneg hi, hw⟩, by rintro ⟨k, rfl, hw⟩; simpa using hw⟩
  · exact ⟨False.elim, by rintro ⟨k, rfl, -⟩; exact hi (Int.natCast_nonneg k)⟩
/-- For a natural number $k$, `distAtMost G v (k : ℤ)` is `G.metricBall v k`. -/
@[simp] theorem distAtMost_natCast_eq_metricBall (G : SimpleGraph V) (v : V) (k : ℕ) :
    distAtMost G v (k : ℤ) = G.metricBall v k := by
  ext w; simp [distAtMost, SimpleGraph.mem_metricBall_iff]
/-- For a negative integer $i < 0$, `distAtMost G v i` is empty. -/
@[simp] theorem distAtMost_of_neg (G : SimpleGraph V) (v : V) {i : ℤ} (hi : i < 0) :
    distAtMost G v i = ∅ := by simp [distAtMost, not_le_of_gt hi]
/-- In a connected graph, membership in `distAtMost G v (k : ℤ)` is equivalent to
`G.dist v w ≤ k`. -/
theorem mem_distAtMost_natCast_iff_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (v w : V) (k : ℕ) : w ∈ distAtMost G v (k : ℤ) ↔ G.dist v w ≤ k := by
  rw [distAtMost_natCast_eq_metricBall, SimpleGraph.mem_metricBall_iff,
    ← (hconn v w).coe_dist_eq_edist, Nat.cast_le]
/-- In a connected graph, membership in `distAtMost G v i` is equivalent to
`(G.dist v w : ℤ) ≤ i`. -/
theorem mem_distAtMost_iff_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (v w : V) (i : ℤ) : w ∈ distAtMost G v i ↔ (G.dist v w : ℤ) ≤ i := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [distAtMost_of_neg G v hi]
    exact ⟨False.elim, fun h ↦ absurd (le_trans (Int.natCast_nonneg _) h) (not_le_of_gt hi)⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [mem_distAtMost_natCast_iff_of_connected hconn, Nat.cast_le]
/-- The integer-indexed exterior distance set $N_{\ge i}(v)$ of vertices reachable from $v$ at
extended distance at least $i$. -/
def distAtLeast (G : SimpleGraph V) (v : V) (i : ℤ) : Set V :=
  if i ≤ 0 then {w | G.Reachable v w} else {w | (i.toNat : ℕ∞) ≤ G.edist v w ∧ G.edist v w ≠ ⊤}
/-- Characterization of `distAtLeast` via finite natural-number distances from $v$. -/
theorem distAtLeast_def (G : SimpleGraph V) (v : V) (i : ℤ) :
    distAtLeast G v i = {w | ∃ k : ℕ, i ≤ (k : ℤ) ∧ G.edist v w = (k : ℕ∞)} := by
  ext w; unfold distAtLeast; split_ifs with hi
  · refine ⟨fun hr ↦ ⟨G.dist v w, hi.trans (Int.natCast_nonneg _), hr.coe_dist_eq_edist.symm⟩, ?_⟩
    rintro ⟨k, -, hk⟩
    exact SimpleGraph.edist_ne_top_iff_reachable.mp (hk ▸ ENat.natCast_ne_top k)
  · push Not at hi
    refine ⟨?_, ?_⟩
    · rintro ⟨hle, hne⟩
      have hr : G.Reachable v w := SimpleGraph.edist_ne_top_iff_reachable.mp hne
      have hnat : i.toNat ≤ G.dist v w := Nat.cast_le.mp (hle.trans_eq hr.coe_dist_eq_edist.symm)
      exact ⟨G.dist v w, by omega, hr.coe_dist_eq_edist.symm⟩
    · rintro ⟨k, hik, hkw⟩
      exact ⟨by rw [hkw, Nat.cast_le]; omega, hkw ▸ ENat.natCast_ne_top k⟩
/-- For a nonpositive integer $i \le 0$, `distAtLeast G v i` is the reachable component of $v$. -/
@[simp] theorem distAtLeast_of_nonpos (G : SimpleGraph V) (v : V) {i : ℤ} (hi : i ≤ 0) :
    distAtLeast G v i = {w | G.Reachable v w} := by simp [distAtLeast, hi]
/-- In a connected graph, membership in `distAtLeast G v (k : ℤ)` is equivalent to
`k ≤ G.dist v w`. -/
theorem mem_distAtLeast_natCast_iff_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (v w : V) (k : ℕ) : w ∈ distAtLeast G v (k : ℤ) ↔ k ≤ G.dist v w := by
  rw [distAtLeast_def]
  refine ⟨?_, fun h ↦ ⟨G.dist v w, by exact_mod_cast h, (hconn v w).coe_dist_eq_edist.symm⟩⟩
  rintro ⟨m, hkm, hm⟩
  have hdist : G.dist v w = m := Nat.cast_injective ((hconn v w).coe_dist_eq_edist.trans hm)
  omega
/-- In a connected graph, membership in `distAtLeast G v i` is equivalent to
`i ≤ (G.dist v w : ℤ)`. -/
theorem mem_distAtLeast_iff_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (v w : V) (i : ℤ) : w ∈ distAtLeast G v i ↔ i ≤ (G.dist v w : ℤ) := by
  rw [distAtLeast_def]
  refine ⟨?_, fun h ↦ ⟨G.dist v w, h, (hconn v w).coe_dist_eq_edist.symm⟩⟩
  rintro ⟨m, him, hm⟩
  have hdist : G.dist v w = m := Nat.cast_injective ((hconn v w).coe_dist_eq_edist.trans hm)
  omega

end DistanceSets

/-! ### 2. Vertex-to-Set Distance and Subset Total Distance -/

section TotalDist

variable {V : Type*}
/-- The shortest-path distance $\min_{a \in A} d_G(v, a)$ from a vertex $v$ to a subset
$A \subseteq V$ (taking value `0` if $A$ is empty). -/
noncomputable def distToSet (G : SimpleGraph V) (v : V) (A : Set V) : ℕ := sInf ((G.dist v) '' A)
/-- Definitional expansion of `distToSet`. -/
theorem distToSet_def (G : SimpleGraph V) (v : V) (A : Set V) :
    distToSet G v A = sInf ((G.dist v) '' A) := rfl
/-- For every vertex $a \in A$, the distance from $v$ to $A$ is at most $d_G(v, a)$. -/
theorem distToSet_le_of_mem {G : SimpleGraph V} {v a : V} {A : Set V} (ha : a ∈ A) :
    distToSet G v A ≤ G.dist v a := Nat.sInf_le ⟨a, ha, rfl⟩
/-- Lower-bound characterization of `distToSet` on a nonempty vertex set $A$. -/
theorem le_distToSet_iff {G : SimpleGraph V} {v : V} {A : Set V} (hA : A.Nonempty) {k : ℕ} :
    k ≤ distToSet G v A ↔ ∀ a ∈ A, k ≤ G.dist v a := by
  rw [distToSet_def, le_csInf_iff (OrderBot.bddBelow _) (hA.image (G.dist v))]; simp
/-- The total distance $\sigma(w \mid X) = \sum_{x \in X} d_G(w, x)$ of a vertex $w$ to a finite
vertex set $X$. -/
noncomputable def totalDistOn (G : SimpleGraph V) (w : V) (X : Finset V) : ℕ := ∑ x ∈ X, G.dist w x
/-- Definitional expansion of `totalDistOn`. -/
theorem totalDistOn_def (G : SimpleGraph V) (w : V) (X : Finset V) :
    totalDistOn G w X = ∑ x ∈ X, G.dist w x := rfl
/-- The total distance to the empty vertex subset is `0`. -/
@[simp] theorem totalDistOn_empty (G : SimpleGraph V) (w : V) : totalDistOn G w ∅ = 0 := by
  simp [totalDistOn_def]
/-- The total distance to a singleton `{x}` is `G.dist w x`. -/
@[simp] theorem totalDistOn_singleton (G : SimpleGraph V) (w x : V) :
    totalDistOn G w {x} = G.dist w x := by simp [totalDistOn_def]
/-- On a finite graph, the total distance to `Finset.univ` equals `G.transmission w`. -/
@[simp] theorem totalDistOn_univ [Fintype V] (G : SimpleGraph V) (w : V) :
    totalDistOn G w Finset.univ = G.transmission w := by rw [totalDistOn_def, G.transmission_def]
/-- For any finite subset $X$, $\sigma(w \mid X) \le \sigma(w)$. -/
theorem totalDistOn_le_transmission [Fintype V] (G : SimpleGraph V) (w : V) (X : Finset V) :
    totalDistOn G w X ≤ G.transmission w := by
  rw [← totalDistOn_univ, totalDistOn_def, totalDistOn_def]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ X)
/-- Additivity of `totalDistOn` across a disjoint union of two `Finset`s whose union is `Z`. -/
theorem totalDistOn_union_disjoint (G : SimpleGraph V) (w : V) {X Y Z : Finset V}
    (hdisj : Disjoint X Y) (hunion : (X : Set V) ∪ (Y : Set V) = (Z : Set V)) :
    totalDistOn G w Z = totalDistOn G w X + totalDistOn G w Y := by
  classical
  have hZ : Z = X ∪ Y := Finset.coe_inj.mp (by rw [Finset.coe_union, hunion])
  rw [hZ, totalDistOn_def, Finset.sum_union hdisj, ← totalDistOn_def, ← totalDistOn_def]
/-- Additivity of `totalDistOn` over a pairwise-disjoint indexed family of `Finset`s. -/
theorem totalDistOn_biUnion_disjoint {ι : Type*} (G : SimpleGraph V) (w : V)
    (I : Finset ι) (S : ι → Finset V) (B : Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint S) (hB : (B : Set V) = ⋃ i ∈ I, (S i : Set V)) :
    totalDistOn G w B = ∑ i ∈ I, totalDistOn G w (S i) := by
  classical
  have hB' : B = I.biUnion S := Finset.coe_inj.mp (by simpa [Finset.coe_biUnion] using hB)
  rw [hB', totalDistOn_def, Finset.sum_biUnion hdisj]; rfl
/-- Partitioning `V` into complementary `Finset`s `X` and `Y` splits `G.transmission w` as
`totalDistOn G w X + totalDistOn G w Y`. -/
theorem transmission_eq_totalDistOn_add_of_compl [Fintype V] (G : SimpleGraph V) (w : V)
    {X Y : Finset V} (hdisj : Disjoint X Y) (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ) :
    G.transmission w = totalDistOn G w X + totalDistOn G w Y := by
  rw [← totalDistOn_univ]; exact totalDistOn_union_disjoint G w hdisj (by simpa using huniv)

end TotalDist

/-! ### 3. Average Distance, Proximity, Remoteness, Median/Margin Vertices, and Radius -/

section ProximityAndRemoteness

variable {V : Type*} [Fintype V]
/-- The average distance $\overline{\sigma}(v) = \frac{1}{|V| - 1} \sum_{w \in V} d_G(v, w)$ of a
vertex $v$ in a finite simple graph $G$. -/
noncomputable def avgDist (G : SimpleGraph V) (v : V) : ℝ :=
  (G.transmission v : ℝ) / ((Fintype.card V : ℝ) - 1)
/-- Definitional expansion of `avgDist`. -/
theorem avgDist_def (G : SimpleGraph V) (v : V) :
    avgDist G v = (G.transmission v : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl
/-- The average distance of every vertex is nonnegative. -/
theorem avgDist_nonneg (G : SimpleGraph V) (v : V) : 0 ≤ avgDist G v := by
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)
/-- Difference of average distances expressed as difference of transmissions over $|V| - 1$. -/
theorem avgDist_sub_avgDist (G : SimpleGraph V) (v u : V) :
    avgDist G v - avgDist G u =
      ((G.transmission v : ℝ) - (G.transmission u : ℝ)) / ((Fintype.card V : ℝ) - 1) :=
  (sub_div _ _ _).symm
/-- Graph isomorphisms preserve vertex average distances. -/
theorem iso_avgDist_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : avgDist H (e v) = avgDist G v := by
  rw [avgDist_def, avgDist_def, e.transmission_eq v, Fintype.card_congr e.toEquiv]
/-- In a connected graph of order at least $2$, every vertex has average distance at least $1$. -/
theorem one_le_avgDist_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (v : V) : 1 ≤ avgDist G v := by
  classical
  have htr : Fintype.card V - 1 ≤ G.transmission v := by
    rw [G.transmission_def]
    have hsub : ∑ w ∈ Finset.univ.erase v, 1 ≤ ∑ w ∈ Finset.univ.erase v, G.dist v w :=
      Finset.sum_le_sum fun w hw ↦ hconn.pos_dist_of_ne (Finset.ne_of_mem_erase hw).symm
    have hle : ∑ w ∈ Finset.univ.erase v, G.dist v w ≤ ∑ w : V, G.dist v w :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset v Finset.univ)
    simpa [Finset.card_erase_of_mem (Finset.mem_univ v)] using hsub.trans hle
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  rw [avgDist_def, one_le_div (by linarith)]
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.transmission v : ℝ) := by exact_mod_cast htr
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
/-- The proximity $\pi(G) = \min_{v \in V} \overline{\sigma}(v)$ of a finite simple graph $G$. -/
noncomputable def proximity (G : SimpleGraph V) : ℝ := sInf (Set.range (avgDist G))
/-- Definitional expansion of `proximity`. -/
theorem proximity_def (G : SimpleGraph V) : proximity G = sInf (Set.range (avgDist G)) := rfl
/-- The remoteness $\rho(G) = \max_{v \in V} \overline{\sigma}(v)$ of a finite simple graph $G$. -/
noncomputable def remoteness (G : SimpleGraph V) : ℝ := sSup (Set.range (avgDist G))
/-- Definitional expansion of `remoteness`. -/
theorem remoteness_def (G : SimpleGraph V) : remoteness G = sSup (Set.range (avgDist G)) := rfl
/-- Every vertex has average distance at least `proximity G`. -/
theorem proximity_le_avgDist (G : SimpleGraph V) (v : V) : proximity G ≤ avgDist G v :=
  csInf_le (Set.finite_range (avgDist G)).bddBelow ⟨v, rfl⟩
/-- Every vertex has average distance at most `remoteness G`. -/
theorem avgDist_le_remoteness (G : SimpleGraph V) (v : V) : avgDist G v ≤ remoteness G :=
  le_csSup (Set.finite_range (avgDist G)).bddAbove ⟨v, rfl⟩
/-- On a nonempty finite graph, `proximity G ≤ remoteness G`. -/
theorem proximity_le_remoteness [Nonempty V] (G : SimpleGraph V) : proximity G ≤ remoteness G :=
  let ⟨v⟩ := ‹Nonempty V›; (proximity_le_avgDist G v).trans (avgDist_le_remoteness G v)
/-- On a nonempty finite graph, some vertex attains `proximity G`. -/
theorem exists_avgDist_eq_proximity [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, avgDist G u = proximity G := by
  obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ (avgDist G) Finset.univ_nonempty
  refine ⟨u, le_antisymm ?_ (proximity_le_avgDist G u)⟩
  exact le_csInf (Set.range_nonempty (avgDist G))
    (by rintro _ ⟨v, rfl⟩; exact hu v (Finset.mem_univ v))
/-- On a nonempty finite graph, some vertex attains `remoteness G`. -/
theorem exists_avgDist_eq_remoteness [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, avgDist G v = remoteness G := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (avgDist G) Finset.univ_nonempty
  refine ⟨v, le_antisymm (avgDist_le_remoteness G v) ?_⟩
  exact csSup_le (Set.range_nonempty (avgDist G))
    (by rintro _ ⟨w, rfl⟩; exact hv w (Finset.mem_univ w))
/-- Lower-bound characterization of `proximity G` on a nonempty finite graph. -/
theorem le_proximity_iff [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    c ≤ proximity G ↔ ∀ v : V, c ≤ avgDist G v := by
  rw [proximity_def, le_csInf_iff (Set.finite_range (avgDist G)).bddBelow (Set.range_nonempty _)]
  simp
/-- Upper-bound characterization of `remoteness G` on a nonempty finite graph. -/
theorem remoteness_le_iff [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    remoteness G ≤ c ↔ ∀ v : V, avgDist G v ≤ c := by
  rw [remoteness_def, csSup_le_iff (Set.finite_range (avgDist G)).bddAbove (Set.range_nonempty _)]
  simp
/-- Proximity of any finite simple graph is nonnegative. -/
theorem proximity_nonneg (G : SimpleGraph V) : 0 ≤ proximity G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [proximity_def, Set.range_eq_empty, Real.sInf_empty]
  · exact le_proximity_iff.mpr (avgDist_nonneg G)
/-- In a connected graph of order at least $2$, the proximity is at least $1$. -/
theorem one_le_proximity_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 1 ≤ proximity G :=
  have := hconn.nonempty; le_proximity_iff.mpr (one_le_avgDist_of_connected hconn hcard)
/-- Graph isomorphisms preserve proximity. -/
theorem iso_proximity_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : proximity G = proximity H := by
  have hrange : Set.range (avgDist G) = Set.range (avgDist H) := by
    ext x; exact ⟨by rintro ⟨v, rfl⟩; exact ⟨e v, iso_avgDist_eq e v⟩,
      by rintro ⟨w, rfl⟩; exact ⟨e.symm w, by simpa using (iso_avgDist_eq e (e.symm w)).symm⟩⟩
  rw [proximity_def, proximity_def, hrange]
/-- Graph isomorphisms preserve remoteness. -/
theorem iso_remoteness_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : remoteness G = remoteness H := by
  have hrange : Set.range (avgDist G) = Set.range (avgDist H) := by
    ext x; exact ⟨by rintro ⟨v, rfl⟩; exact ⟨e v, iso_avgDist_eq e v⟩,
      by rintro ⟨w, rfl⟩; exact ⟨e.symm w, by simpa using (iso_avgDist_eq e (e.symm w)).symm⟩⟩
  rw [remoteness_def, remoteness_def, hrange]
/-- A vertex $u$ is a *median vertex* of $G$ if it minimizes total distance (transmission) among
all vertices of $G$. -/
def IsMedianVertex (G : SimpleGraph V) (u : V) : Prop :=
  ∀ w : V, G.transmission u ≤ G.transmission w
/-- Definitional expansion of `IsMedianVertex`. -/
theorem isMedianVertex_def (G : SimpleGraph V) (u : V) :
    IsMedianVertex G u = (∀ w : V, G.transmission u ≤ G.transmission w) := rfl
/-- Logical characterization of `IsMedianVertex`. -/
@[simp, grind =] theorem isMedianVertex_iff {G : SimpleGraph V} {u : V} :
    IsMedianVertex G u ↔ ∀ w : V, G.transmission u ≤ G.transmission w := Iff.rfl
/-- A vertex $v$ is a *margin vertex* of $G$ if it maximizes total distance (transmission) among
all vertices of $G$. -/
def IsMarginVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w : V, G.transmission w ≤ G.transmission v
/-- Definitional expansion of `IsMarginVertex`. -/
theorem isMarginVertex_def (G : SimpleGraph V) (v : V) :
    IsMarginVertex G v = (∀ w : V, G.transmission w ≤ G.transmission v) := rfl
/-- Logical characterization of `IsMarginVertex`. -/
@[simp, grind =] theorem isMarginVertex_iff {G : SimpleGraph V} {v : V} :
    IsMarginVertex G v ↔ ∀ w : V, G.transmission w ≤ G.transmission v := Iff.rfl
/-- Every nonempty finite graph has a median vertex. -/
theorem exists_isMedianVertex [Nonempty V] (G : SimpleGraph V) : ∃ u : V, IsMedianVertex G u := by
  obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ G.transmission Finset.univ_nonempty
  exact ⟨u, fun w ↦ hu w (Finset.mem_univ w)⟩
/-- Every nonempty finite graph has a margin vertex. -/
theorem exists_isMarginVertex [Nonempty V] (G : SimpleGraph V) : ∃ v : V, IsMarginVertex G v := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ G.transmission Finset.univ_nonempty
  exact ⟨v, fun w ↦ hv w (Finset.mem_univ w)⟩
/-- On a finite graph of order at least $2$, $u$ is a median vertex if and only if
`avgDist G u = proximity G`. -/
theorem isMedianVertex_iff_avgDist_eq_proximity {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (u : V) :
    IsMedianVertex G u ↔ avgDist G u = proximity G := by
  have : Nonempty V := ⟨u⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  refine ⟨fun hmed ↦ le_antisymm (le_proximity_iff.mpr fun w ↦ ?_) (proximity_le_avgDist G u),
    fun heq w ↦ ?_⟩
  · rw [avgDist_def, avgDist_def]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmed w) hpos.le
  · have hle : avgDist G u ≤ avgDist G w := heq ▸ proximity_le_avgDist G w
    rw [avgDist_def, avgDist_def, div_le_div_iff_of_pos_right hpos] at hle; exact_mod_cast hle
/-- On a finite graph of order at least $2$, $v$ is a margin vertex if and only if
`avgDist G v = remoteness G`. -/
theorem isMarginVertex_iff_avgDist_eq_remoteness {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (v : V) :
    IsMarginVertex G v ↔ avgDist G v = remoteness G := by
  have : Nonempty V := ⟨v⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  refine ⟨fun hmar ↦ le_antisymm (avgDist_le_remoteness G v) (remoteness_le_iff.mpr fun w ↦ ?_),
    fun heq w ↦ ?_⟩
  · rw [avgDist_def, avgDist_def]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmar w) hpos.le
  · have hle : avgDist G w ≤ avgDist G v := heq ▸ avgDist_le_remoteness G w
    rw [avgDist_def, avgDist_def, div_le_div_iff_of_pos_right hpos] at hle; exact_mod_cast hle

end ProximityAndRemoteness

section GraphRadius

variable {V : Type*}
/-- The $\mathbb{N}$-valued radius $\mathrm{rad}(G)$ of a simple graph $G$, companion to `G.diam`
(taking value `0` when `G.radius = ⊤`). -/
noncomputable def graphRadius (G : SimpleGraph V) : ℕ := G.radius.toNat
/-- Characterization of `(graphRadius G : ℕ∞)` in terms of `G.radius`. -/
theorem graphRadius_def (G : SimpleGraph V) :
    (graphRadius G : ℕ∞) = if G.radius = ⊤ then 0 else G.radius := by
  unfold graphRadius; split_ifs with htop <;> [simp [htop]; exact ENat.natCast_toNat htop]
/-- On a finite connected graph, casting `graphRadius G` to `ℕ∞` recovers `G.radius`. -/
theorem coe_graphRadius_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    (graphRadius G : ℕ∞) = G.radius := hconn.coe_toNat_radius
/-- On a finite connected graph, `graphRadius G = r` if and only if `G.radius = (r : ℕ∞)`. -/
theorem graphRadius_eq_iff_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {r : ℕ} : graphRadius G = r ↔ G.radius = (r : ℕ∞) := by
  rw [← coe_graphRadius_of_connected hconn, Nat.cast_inj]
/-- On a finite connected graph, `graphRadius G ≤ G.diam`. -/
theorem graphRadius_le_diam_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    graphRadius G ≤ G.diam :=
  have := hconn.nonempty; ENat.toNat_le_toNat G.radius_le_ediam hconn.ediam_ne_top
/-- On a finite connected graph on a nontrivial vertex type, `1 ≤ graphRadius G`. -/
theorem one_le_graphRadius_of_connected [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : 1 ≤ graphRadius G := by
  have h1 : (1 : ℕ∞) ≤ G.radius := Order.one_le_iff_ne_zero.mpr G.radius_ne_zero_of_nontrivial
  exact Nat.cast_le.mp (by rwa [coe_graphRadius_of_connected hconn])
/-- Every finite connected graph has a center vertex whose eccentricity equals
`(graphRadius G : ℕ∞)`. -/
theorem exists_mem_center_eccent_eq_graphRadius [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : ∃ u ∈ G.center, G.eccent u = (graphRadius G : ℕ∞) := by
  have := hconn.nonempty; obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
  exact ⟨u, hu, hu.trans (coe_graphRadius_of_connected hconn).symm⟩
/-- Lower-bound characterization of `graphRadius G` on a finite connected graph. -/
theorem le_graphRadius_iff_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} : k ≤ graphRadius G ↔ ∀ u : V, (k : ℕ∞) ≤ G.eccent u := by
  rw [← Nat.cast_le (α := ℕ∞), coe_graphRadius_of_connected hconn, SimpleGraph.radius, le_iInf_iff]
/-- If some vertex of a finite connected graph has eccentricity at most $k$, then
`graphRadius G ≤ k`. -/
theorem graphRadius_le_of_eccent_le [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u : V} {k : ℕ} (hu : G.eccent u ≤ (k : ℕ∞)) : graphRadius G ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), coe_graphRadius_of_connected hconn]
  exact G.radius_le_eccent.trans hu
/-- If a vertex $u$ in a finite connected graph lies within distance $k$ of every vertex, then
`graphRadius G ≤ k`. -/
theorem graphRadius_le_of_forall_dist_le [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u : V} {k : ℕ} (hu : ∀ x : V, G.dist u x ≤ k) : graphRadius G ≤ k :=
  graphRadius_le_of_eccent_le hconn ((G.eccent_le_iff u (k : ℕ∞)).mpr fun x ↦ by
    rw [← (hconn u x).coe_dist_eq_edist, Nat.cast_le]; exact hu x)
/-- Graph isomorphisms preserve `graphRadius`. -/
theorem iso_graphRadius_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphRadius H = graphRadius G := e.toNat_radius_eq

end GraphRadius

/-! ### 4. Subgraph-Freeness, Sequential Sums, and Edge Distance/Neighborhoods -/

section ConstructionsAndEdgeMetric
/-- A graph is $K_3$-free (`(completeGraph (Fin 3)).Free G`) if and only if it is triangle-free
(`G.CliqueFree 3`). -/
theorem completeGraph_fin_three_free_iff_cliqueFree {V : Type*} {G : SimpleGraph V} :
    (SimpleGraph.completeGraph (Fin 3)).Free G ↔ G.CliqueFree 3 :=
  SimpleGraph.cliqueFree_iff_free_top_fin.symm
/-- The sequential sum $G_1 + G_2 + \cdots + G_k$ of an indexed family of graphs `H : ∀ i,
SimpleGraph (W i)`, joining every vertex of `W i` to every vertex of `W j` when `|i - j| = 1`. -/
def seqSumGraph {k : ℕ} {W : Fin k → Type*} (H : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (Σ i : Fin k, W i) where
  Adj x y := (∃ h : x.1 = y.1, (H x.1).Adj x.2 (h ▸ y.2)) ∨
    x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ (⟨h, hadj⟩ | hij | hji)
    · cases h; exact Or.inl ⟨rfl, hadj.symm⟩
    · exact Or.inr (Or.inr hij)
    · exact Or.inr (Or.inl hji)⟩
  loopless := ⟨by
    rintro ⟨i, u⟩ (⟨h, hadj⟩ | hij | hij)
    · cases h; exact (H i).loopless.irrefl u hadj
    · omega
    · omega⟩
/-- Definitional characterization of adjacency in `seqSumGraph`. -/
theorem seqSumGraph_def {k : ℕ} {W : Fin k → Type*} (H : ∀ i, SimpleGraph (W i))
    (x y : Σ i : Fin k, W i) :
    (seqSumGraph H).Adj x y ↔ (∃ h : x.1 = y.1, (H x.1).Adj x.2 (h ▸ y.2)) ∨
      x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val := Iff.rfl
/-- Componentwise adjacency characterization in `seqSumGraph`. -/
@[simp] theorem seqSumGraph_adj {k : ℕ} {W : Fin k → Type*} (H : ∀ i, SimpleGraph (W i))
    (i j : Fin k) (u : W i) (v : W j) :
    (seqSumGraph H).Adj ⟨i, u⟩ ⟨j, v⟩ ↔
      (∃ h : i = j, (H i).Adj u (h ▸ v)) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl
/-- Within the same block `i`, adjacency in `seqSumGraph H` reduces to adjacency in `H i`. -/
theorem seqSumGraph_adj_same {k : ℕ} {W : Fin k → Type*} (H : ∀ i, SimpleGraph (W i))
    (i : Fin k) (u v : W i) : (seqSumGraph H).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (H i).Adj u v := by
  simp
/-- Vertices in consecutive blocks `i.val + 1 = j.val` are always adjacent in `seqSumGraph H`. -/
theorem seqSumGraph_adj_succ {k : ℕ} {W : Fin k → Type*} (H : ∀ i, SimpleGraph (W i))
    {i j : Fin k} (hij : i.val + 1 = j.val) (u : W i) (v : W j) :
    (seqSumGraph H).Adj ⟨i, u⟩ ⟨j, v⟩ := Or.inr (Or.inl hij)
/-- Vertices in consecutive blocks `j.val + 1 = i.val` are always adjacent in `seqSumGraph H`. -/
theorem seqSumGraph_adj_pred {k : ℕ} {W : Fin k → Type*} (H : ∀ i, SimpleGraph (W i))
    {i j : Fin k} (hji : j.val + 1 = i.val) (u : W i) (v : W j) :
    (seqSumGraph H).Adj ⟨i, u⟩ ⟨j, v⟩ := Or.inr (Or.inr hji)
/-- Computable decidability of adjacency in `seqSumGraph H` when each block graph is decidable. -/
instance instDecidableRelSeqSumGraphAdj {k : ℕ} {W : Fin k → Type*}
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] :
    DecidableRel (seqSumGraph H).Adj := fun ⟨i, u⟩ ⟨j, v⟩ ↦
  if h : i = j then decidable_of_iff ((H i).Adj u (h ▸ v)) (by subst h; simp)
  else decidable_of_iff (i.val + 1 = j.val ∨ j.val + 1 = i.val) (by simp [h])
/-- Modulo-$4$ block index `i.val % 4` in `Fin 4` for the repeated $4$-block pattern. -/
def fourBlockMod {p : ℕ} (i : Fin (4 * p)) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
/-- The $p$-fold repeated sequential sum $[G_1 + G_2 + G_3 + G_4]^p$ over `Fin (4 * p)`. -/
def fourBlockRepeat {W : Fin 4 → Type*} (H : ∀ i : Fin 4, SimpleGraph (W i)) (p : ℕ) :
    SimpleGraph (Σ i : Fin (4 * p), W (fourBlockMod i)) :=
  seqSumGraph fun i : Fin (4 * p) ↦ H (fourBlockMod i)
/-- Definitional expansion of `fourBlockRepeat`. -/
theorem fourBlockRepeat_def {W : Fin 4 → Type*} (H : ∀ i : Fin 4, SimpleGraph (W i)) (p : ℕ) :
    fourBlockRepeat H p = seqSumGraph fun i : Fin (4 * p) ↦ H (fourBlockMod i) := rfl
/-- Adjacency characterization for `fourBlockRepeat`. -/
@[simp] theorem fourBlockRepeat_adj {W : Fin 4 → Type*} (H : ∀ i : Fin 4, SimpleGraph (W i)) (p : ℕ)
    (i j : Fin (4 * p)) (u : W (fourBlockMod i)) (v : W (fourBlockMod j)) :
    (fourBlockRepeat H p).Adj ⟨i, u⟩ ⟨j, v⟩ ↔
      (∃ h : i = j, (H (fourBlockMod i)).Adj u (h ▸ v)) ∨
        i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl
/-- The neighborhood $N(e) = N(u) \cup N(v)$ of an unordered vertex pair $e = \{u, v\}$. -/
def edgeNeighborSet {V : Type*} (G : SimpleGraph V) : Sym2 V → Set V :=
  Sym2.lift ⟨fun u v ↦ G.neighborSet u ∪ G.neighborSet v, fun _ _ ↦ Set.union_comm _ _⟩
/-- Definitional expansion of `edgeNeighborSet`. -/
theorem edgeNeighborSet_def {V : Type*} (G : SimpleGraph V) :
    edgeNeighborSet G =
      Sym2.lift ⟨fun u v ↦ G.neighborSet u ∪ G.neighborSet v, fun _ _ ↦ Set.union_comm _ _⟩ := rfl
/-- Evaluation of `edgeNeighborSet` on an explicit unordered pair `s(u, v)`. -/
@[simp, grind =] theorem edgeNeighborSet_mk {V : Type*} (G : SimpleGraph V) (u v : V) :
    edgeNeighborSet G s(u, v) = G.neighborSet u ∪ G.neighborSet v := rfl
/-- Membership characterization for `edgeNeighborSet G s(u, v)`. -/
@[grind =] theorem mem_edgeNeighborSet_mk {V : Type*} {G : SimpleGraph V} {u v w : V} :
    w ∈ edgeNeighborSet G s(u, v) ↔ G.Adj u w ∨ G.Adj v w := Iff.rfl
/-- When $u$ and $v$ are adjacent, $N(u) \cup N(v)$ coincides with $N[u] \cup N[v]$. -/
theorem edgeNeighborSet_mk_eq_union_closedNeighborSet_of_adj {V : Type*} {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) :
    edgeNeighborSet G s(u, v) = G.closedNeighborSet u ∪ G.closedNeighborSet v := by
  ext w; simp only [edgeNeighborSet_mk, Set.mem_union, SimpleGraph.mem_neighborSet,
    SimpleGraph.mem_closedNeighborSet]
  refine ⟨fun h ↦ h.elim (fun huw ↦ Or.inl (Or.inr huw)) (fun hvw ↦ Or.inr (Or.inr hvw)), ?_⟩
  rintro ((rfl | huw) | (rfl | hvw))
  exacts [Or.inr hadj.symm, Or.inl huw, Or.inl hadj, Or.inr hvw]
/-- The distance between two unordered pairs (edges) $e$ and $f$ in $G$, defined as the minimum
distance between an endpoint of $e$ and an endpoint of $f$. -/
noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) : Sym2 V → Sym2 V → ℕ :=
  Sym2.lift₂ ⟨fun u v x y ↦ min (min (G.dist u x) (G.dist u y)) (min (G.dist v x) (G.dist v y)),
    fun u v x y ↦ ⟨min_comm _ _, by dsimp only; rw [min_comm (G.dist u x), min_comm (G.dist v x)]⟩⟩
/-- Definitional expansion of `edgeDist`. -/
theorem edgeDist_def {V : Type*} (G : SimpleGraph V) :
    edgeDist G = Sym2.lift₂
      ⟨fun u v x y ↦ min (min (G.dist u x) (G.dist u y)) (min (G.dist v x) (G.dist v y)),
        fun u v x y ↦ ⟨min_comm _ _,
          by dsimp only; rw [min_comm (G.dist u x), min_comm (G.dist v x)]⟩⟩ := rfl
/-- Evaluation of `edgeDist` on explicit unordered pairs `s(u, v)` and `s(x, y)`. -/
@[simp, grind =] theorem edgeDist_mk {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    edgeDist G s(u, v) s(x, y) =
      min (min (G.dist u x) (G.dist u y)) (min (G.dist v x) (G.dist v y)) := rfl
/-- Symmetry of `edgeDist`. -/
theorem edgeDist_comm {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) :
    edgeDist G e f = edgeDist G f e := by
  induction e using Sym2.ind with | _ u v => induction f using Sym2.ind with | _ x y =>
    simp only [edgeDist_mk, G.dist_comm (u := u) (v := x), G.dist_comm (u := u) (v := y),
      G.dist_comm (u := v) (v := x), G.dist_comm (u := v) (v := y)]
    omega
/-- Every pair of endpoints $a \in e$ and $b \in f$ satisfies `edgeDist G e f ≤ G.dist a b`. -/
theorem edgeDist_le_of_mem {V : Type*} {G : SimpleGraph V} {e f : Sym2 V} {a b : V}
    (ha : a ∈ e) (hb : b ∈ f) : edgeDist G e f ≤ G.dist a b := by
  induction e using Sym2.ind with | _ u v => induction f using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeDist_mk]
/-- Lower-bound characterization of `edgeDist G e f`. -/
theorem le_edgeDist_iff {V : Type*} {G : SimpleGraph V} {e f : Sym2 V} {k : ℕ} :
    k ≤ edgeDist G e f ↔ ∀ a ∈ e, ∀ b ∈ f, k ≤ G.dist a b := by
  induction e using Sym2.ind with | _ u v => induction f using Sym2.ind with | _ x y =>
    simp only [edgeDist_mk, le_min_iff, Sym2.mem_iff]
    refine ⟨?_, fun h ↦ ⟨⟨h u (Or.inl rfl) x (Or.inl rfl), h u (Or.inl rfl) y (Or.inr rfl)⟩,
      ⟨h v (Or.inr rfl) x (Or.inl rfl), h v (Or.inr rfl) y (Or.inr rfl)⟩⟩⟩
    rintro ⟨⟨hux, huy⟩, ⟨hvx, hvy⟩⟩ a (rfl | rfl) b (rfl | rfl)
    exacts [hux, huy, hvx, hvy]
/-- In a connected graph, edges at edge-distance at least $3$ have disjoint edge neighborhoods. -/
theorem disjoint_edgeNeighborSet_of_edgeDist_ge_three {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {e f : Sym2 V} (hd : 3 ≤ edgeDist G e f) :
    Disjoint (edgeNeighborSet G e) (edgeNeighborSet G f) := by
  induction e using Sym2.ind with | _ u v => induction f using Sym2.ind with | _ x y =>
    refine Set.disjoint_left.mpr fun z hze hzf ↦ ?_
    rw [mem_edgeNeighborSet_mk] at hze hzf
    obtain ⟨a, hae, haz⟩ : ∃ a ∈ s(u, v), G.dist a z = 1 :=
      hze.elim (fun h ↦ ⟨u, Sym2.mem_mk_left u v, G.dist_eq_one_iff_adj.mpr h⟩)
        (fun h ↦ ⟨v, Sym2.mem_mk_right u v, G.dist_eq_one_iff_adj.mpr h⟩)
    obtain ⟨b, hbf, hzb⟩ : ∃ b ∈ s(x, y), G.dist z b = 1 :=
      hzf.elim (fun h ↦ ⟨x, Sym2.mem_mk_left x y, G.dist_eq_one_iff_adj.mpr h.symm⟩)
        (fun h ↦ ⟨y, Sym2.mem_mk_right x y, G.dist_eq_one_iff_adj.mpr h.symm⟩)
    have h3 : 3 ≤ G.dist a b := (le_edgeDist_iff.mp hd) a hae b hbf
    have htri : G.dist a b ≤ G.dist a z + G.dist z b := hconn.dist_triangle
    omega

end ConstructionsAndEdgeMetric

/-! ### 5. Geodesic Walk and Disjoint-Neighborhood Toolkit -/

section GeodesicToolkit

variable {V : Type*}
/-- Along a shortest walk $p$ of length $d_G(u, v)$, the distance between vertices $p_i$ and $p_j$
for $i \le j \le \mathrm{length}(p)$ equals $j - i$. -/
theorem dist_getVert_of_walk_length_eq_dist {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  let q : G.Walk (p.getVert i) (p.getVert j) :=
    ((p.take j).drop i).copy (by rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hij]) rfl
  have hsub : q.IsSubwalk p := by
    have h1 : ((p.take j).drop i).IsSubwalk p :=
      (SimpleGraph.Walk.isSubwalk_drop (p.take j) i).trans (SimpleGraph.Walk.isSubwalk_take p j)
    simpa [q] using h1.copy (by rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hij])
      rfl rfl rfl
  rw [← SimpleGraph.length_eq_dist_of_subwalk hp hsub]; simp [q, Nat.min_eq_left hj]
/-- Symmetric form of `dist_getVert_of_walk_length_eq_dist`: for $i, j \le \mathrm{length}(p)$ on a
shortest walk $p$, $d_G(p_i, p_j) = |i - j|$. -/
theorem dist_getVert_natAbs_of_walk_length_eq_dist {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rcases le_or_gt i j with hij | hji
  · rw [dist_getVert_of_walk_length_eq_dist hp hij hj]; omega
  · rw [G.dist_comm, dist_getVert_of_walk_length_eq_dist hp hji.le hi]; omega
/-- Along a shortest walk $p$ from $u$ to $v$, $d_G(u, p_i) = i$ for all
$i \le \mathrm{length}(p)$. -/
theorem dist_start_getVert_of_walk_length_eq_dist {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  simpa using dist_getVert_of_walk_length_eq_dist hp (Nat.zero_le i) hi
/-- Along a shortest walk $p$ from $u$ to $v$, $d_G(v, p_i) = \mathrm{length}(p) - i$ for all
$i \le \mathrm{length}(p)$. -/
theorem dist_end_getVert_of_walk_length_eq_dist {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist v (p.getVert i) = p.length - i := by
  have h := dist_getVert_of_walk_length_eq_dist hp hi le_rfl
  rw [p.getVert_length] at h; rwa [G.dist_comm]
/-- In a connected graph, vertices at distance at least $3$ have disjoint closed neighborhoods. -/
theorem disjoint_closedNeighborSet_of_dist_ge_three {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (hd : 3 ≤ G.dist x y) :
    Disjoint (G.closedNeighborSet x) (G.closedNeighborSet y) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  have hxz : G.dist x z ≤ 1 := ((G.mem_closedNeighborSet x z).mp hzx).elim (by rintro rfl; simp)
    fun hadj ↦ le_of_eq (G.dist_eq_one_iff_adj.mpr hadj)
  have hzy' : G.dist z y ≤ 1 := ((G.mem_closedNeighborSet y z).mp hzy).elim (by rintro rfl; simp)
    fun hadj ↦ le_of_eq (G.dist_eq_one_iff_adj.mpr hadj.symm)
  have htri : G.dist x y ≤ G.dist x z + G.dist z y := hconn.dist_triangle
  omega
/-- In a connected graph, vertices at distance at least $3$ have disjoint open neighborhoods. -/
theorem disjoint_neighborSet_of_dist_ge_three {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (hd : 3 ≤ G.dist x y) : Disjoint (G.neighborSet x) (G.neighborSet y) :=
  (disjoint_closedNeighborSet_of_dist_ge_three hconn hd).mono
    (G.neighborSet_subset_closedNeighborSet x) (G.neighborSet_subset_closedNeighborSet y)
/-- In a triangle-free graph, adjacent vertices have disjoint neighborhoods. -/
theorem disjoint_neighborSet_of_cliqueFree_three_adj {G : SimpleGraph V}
    (htri : G.CliqueFree 3) {x y : V} (hadj : G.Adj x y) :
    Disjoint (G.neighborSet x) (G.neighborSet y) := by
  classical
  exact Set.disjoint_left.mpr fun z hxz hyz ↦
    htri {x, y, z} (G.is3Clique_triple_iff.mpr ⟨hadj, hxz, hyz⟩)
/-- In a connected graph, vertices at distance at least $5$ have disjoint closed metric
$2$-balls. -/
theorem disjoint_metricBall_two_of_dist_ge_five {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (hd : 5 ≤ G.dist x y) : Disjoint (G.metricBall x 2) (G.metricBall y 2) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  rw [SimpleGraph.mem_metricBall_iff] at hzx hzy
  have h5 : (5 : ℕ∞) ≤ G.edist x y := by
    rw [← (hconn x y).coe_dist_eq_edist]; exact_mod_cast hd
  have hle : G.edist x y ≤ 4 := by
    calc G.edist x y ≤ G.edist x z + G.edist z y := G.edist_triangle
      _ = G.edist x z + G.edist y z := by rw [SimpleGraph.edist_comm (u := z) (v := y)]
      _ ≤ (2 : ℕ∞) + (2 : ℕ∞) := add_le_add hzx hzy
      _ = 4 := rfl
  exact absurd (h5.trans hle) (by decide)
/-- Every finite triangle-free graph satisfies $2 \delta(G) \le |V|$. -/
theorem card_le_of_cliqueFree_three_minDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) : 2 * G.minDegree ≤ Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hV | hne
  · simp
  · obtain ⟨u⟩ := hne
    rcases Nat.eq_zero_or_pos G.minDegree with h0 | hpos
    · omega
    · obtain ⟨v, huv⟩ := Finset.card_pos.mp (by
        rw [G.card_neighborFinset_eq_degree]; exact lt_of_lt_of_le hpos (G.minDegree_le_degree u))
      have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
        rw [← Finset.disjoint_coe, SimpleGraph.coe_neighborFinset, SimpleGraph.coe_neighborFinset]
        exact disjoint_neighborSet_of_cliqueFree_three_adj htri ((G.mem_neighborFinset u v).mp huv)
      have hcard := Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
      rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree] at hcard
      have hu := G.minDegree_le_degree u; have hv := G.minDegree_le_degree v; omega
/-- In a finite triangle-free graph, every edge $e \in E(G)$ satisfies
$2 \delta(G) \le |N(e)|$. -/
theorem ncard_edgeNeighborSet_ge_of_cliqueFree_three [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    2 * G.minDegree ≤ (edgeNeighborSet G e).ncard := by
  classical
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := he
    have hdisj : Disjoint (G.neighborSet u) (G.neighborSet v) :=
      disjoint_neighborSet_of_cliqueFree_three_adj htri hadj
    rw [edgeNeighborSet_mk, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    have hu : (G.neighborSet u).ncard = G.degree u := by
      have h := Set.ncard_coe_finset (G.neighborFinset u)
      rwa [G.coe_neighborFinset, G.card_neighborFinset_eq_degree] at h
    have hv : (G.neighborSet v).ncard = G.degree v := by
      have h := Set.ncard_coe_finset (G.neighborFinset v)
      rwa [G.coe_neighborFinset, G.card_neighborFinset_eq_degree] at h
    have hmu := G.minDegree_le_degree u; have hmv := G.minDegree_le_degree v; omega

end GeodesicToolkit

/-! ### 6. Closed $2$-Ball Lower Bound in $C_4$-Free Graphs -/

section CycleFourFreeBall

private lemma not_four_cycle_of_cycleFour_free {V : Type*} {G : SimpleGraph V}
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) {x₀ x₁ x₂ x₃ : V}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃) : False := by
  let f : Fin 4 → V := ![x₀, x₁, x₂, x₃]
  have hadj : ∀ {a b : Fin 4}, (SimpleGraph.cycleGraph 4).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f]
    exacts [absurd hab (by decide), h01, absurd hab (by decide), h30.symm,
      h01.symm, absurd hab (by decide), h12, absurd hab (by decide),
      absurd hab (by decide), h12.symm, absurd hab (by decide), h23,
      h30, absurd hab (by decide), h23.symm, absurd hab (by decide)]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
    exacts [rfl, absurd hab h01.ne, absurd hab h02, absurd hab h30.ne.symm,
      absurd hab h01.ne.symm, rfl, absurd hab h12.ne, absurd hab h13,
      absurd hab h02.symm, absurd hab h12.ne.symm, rfl, absurd hab h23.ne,
      absurd hab h30.ne, absurd hab h13.symm, absurd hab h23.ne.symm, rfl]
  exact hc4 ⟨⟨⟨f, hadj⟩, hinj⟩⟩
/-- In a finite $C_4$-free graph with minimum degree at least $\delta$, every closed metric ball of
radius $2$ has cardinality at least $\delta^2 - 2\lfloor\delta/2\rfloor + 1$. -/
theorem ncard_metricBall_two_ge_of_cycleFour_free_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℕ} (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hmin : δ ≤ G.minDegree)
    (v : V) : δ ^ 2 - 2 * (δ / 2) + 1 ≤ (G.metricBall v 2).ncard := by
  classical
  have hvdeg : δ ≤ #(G.neighborFinset v) := by
    rw [G.card_neighborFinset_eq_degree]; exact hmin.trans (G.minDegree_le_degree v)
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hvdeg
  have hvnotA : v ∉ A := fun hvA ↦ G.notMem_neighborFinset_self v (hAsub hvA)
  have hadj_v : ∀ u ∈ A, G.Adj v u := fun u hu ↦ (G.mem_neighborFinset v u).mp (hAsub hu)
  have hint_le_one : ∀ u ∈ A, #(G.neighborFinset u ∩ A) ≤ 1 := fun u hu ↦ by
    by_contra! hgt; obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter, G.mem_neighborFinset] at hw₁ hw₂
    exact not_four_cycle_of_cycleFour_free hc4
      (hadj_v w₁ hw₁.2) hw₁.1.symm hw₂.1 (hadj_v w₂ hw₂.2).symm (hadj_v u hu).ne hne
  let H : SimpleGraph A := G.induce (A : Set V)
  have hHdeg : ∀ u : A, H.degree u = #(G.neighborFinset u.1 ∩ A) := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨⟨y, hyA⟩, hyH, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 y).mpr
        ((H.mem_neighborFinset u ⟨y, hyA⟩).mp hyH), hyA⟩
    · obtain ⟨hux, hxA⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_map.mpr ⟨⟨x, hxA⟩,
        (H.mem_neighborFinset u ⟨x, hxA⟩).mpr ((G.mem_neighborFinset u.1 x).mp hux), rfl⟩
  have heven_sum : ∑ u ∈ A, #(G.neighborFinset u ∩ A) = 2 * #H.edgeFinset := by
    rw [← Finset.sum_attach A, ← Finset.univ_eq_attach,
      Finset.sum_congr rfl fun u _ ↦ (hHdeg u).symm, H.sum_degrees_eq_twice_card_edges]
  have hsum_le_delta : ∑ u ∈ A, #(G.neighborFinset u ∩ A) ≤ δ :=
    (Finset.sum_le_sum hint_le_one).trans (by simp [hAcard])
  let S : V → Finset V := fun u ↦ G.neighborFinset u \ insert v A
  have hdeg_split : ∀ u ∈ A, #(G.neighborFinset u) = #(S u) + 1 + #(G.neighborFinset u ∩ A) := by
    intro u hu
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (insert v A)
    have hinter : G.neighborFinset u ∩ insert v A = insert v (G.neighborFinset u ∩ A) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      exact ⟨by rintro ⟨hux, rfl | hxA⟩; exacts [Or.inl rfl, Or.inr ⟨hux, hxA⟩],
        by rintro (rfl | ⟨hux, hxA⟩); exacts [⟨(hadj_v u hu).symm, Or.inl rfl⟩, ⟨hux, Or.inr hxA⟩]⟩
    have hvnot : v ∉ G.neighborFinset u ∩ A := fun h ↦ hvnotA (Finset.mem_inter.mp h).2
    rw [hinter, Finset.card_insert_of_notMem hvnot] at hsplit; dsimp only [S]; omega
  have hsum_lower : δ * δ ≤ (∑ u ∈ A, #(S u)) + δ + (∑ u ∈ A, #(G.neighborFinset u ∩ A)) := by
    calc δ * δ = ∑ _u ∈ A, δ := by simp [hAcard]
      _ ≤ ∑ u ∈ A, #(G.neighborFinset u) := Finset.sum_le_sum fun u _ ↦ by
          rw [G.card_neighborFinset_eq_degree]; exact hmin.trans (G.minDegree_le_degree u)
      _ = (∑ u ∈ A, #(S u)) + δ + (∑ u ∈ A, #(G.neighborFinset u ∩ A)) := by
          rw [Finset.sum_congr rfl hdeg_split]; simp [Finset.sum_add_distrib, hAcard, add_assoc]
  have hS_disj : (A : Set V).PairwiseDisjoint S := fun u₁ hu₁ u₂ hu₂ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [S, Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert, not_or] at hx₁ hx₂
      exact not_four_cycle_of_cycleFour_free hc4
        (hadj_v u₁ hu₁) hx₁.1 hx₂.1.symm (hadj_v u₂ hu₂).symm (Ne.symm hx₁.2.1) hne
  let U : Finset V := insert v A ∪ A.biUnion S
  have hdisj_ins : Disjoint (insert v A) (A.biUnion S) := Finset.disjoint_left.mpr fun _ hxi hxb ↦
    by obtain ⟨_, -, hxu⟩ := Finset.mem_biUnion.mp hxb; exact (Finset.mem_sdiff.mp hxu).2 hxi
  have hUcard : #U = 1 + δ + ∑ u ∈ A, #(S u) := by
    rw [Finset.card_union_of_disjoint hdisj_ins, Finset.card_insert_of_notMem hvnotA, hAcard,
      Finset.card_biUnion hS_disj]; omega
  have hUsub : (U : Set V) ⊆ G.metricBall v 2 := fun x hx ↦ by
    simp only [U, Finset.coe_union, Finset.coe_insert, Finset.coe_biUnion, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_coe] at hx
    rcases hx with (hx_eq | hxA) | ⟨u, huA, hxu⟩
    · rw [hx_eq]; exact G.self_mem_metricBall v 2
    · exact G.metricBall_mono (by decide : 1 ≤ 2)
        (G.adj_mem_metricBall_succ (G.self_mem_metricBall v 0) (hadj_v x hxA))
    · exact G.adj_mem_metricBall_succ
        (G.adj_mem_metricBall_succ (G.self_mem_metricBall v 0) (hadj_v u huA))
        ((G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hxu).1)
  have hncard : #U ≤ (G.metricBall v 2).ncard := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hUsub (Set.toFinite _)
  have hsq : δ ^ 2 = δ * δ := sq δ
  have hdiv : 2 * (δ / 2) ≤ δ * δ := by
    have := Nat.mul_div_le δ 2; rcases δ with _ | δ
    · omega
    · have := Nat.le_mul_self (δ + 1); omega
  omega
/-- In a finite $C_4$-free graph of minimum degree $\delta$, $|N_{\le 2}(v)| \ge
\delta^2 - 2\lfloor\delta/2\rfloor + 1$ for every vertex $v$. -/
theorem ncard_distAtMost_two_ge_of_cycleFour_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℕ} (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hmin : G.minDegree = δ) (v : V) : δ ^ 2 - 2 * (δ / 2) + 1 ≤ (distAtMost G v 2).ncard := by
  rw [show distAtMost G v 2 = G.metricBall v 2 from distAtMost_natCast_eq_metricBall G v 2]
  exact ncard_metricBall_two_ge_of_cycleFour_free_le G hc4 hmin.ge v

end CycleFourFreeBall

/-! ### 7. Erdős–Pach–Pollack–Tuza Diameter Upper Bounds -/

section DiameterBounds
/-- Diameter upper bound for connected triangle-free graphs of order $n$ and minimum degree
$\delta \ge 3$: $\mathrm{diam}(G) \le 4 \lceil \frac{n - \delta - 1}{2\delta} \rceil$. -/
theorem diam_le_of_cliqueFree_three {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hconn : G.Connected) (htri : G.CliqueFree 3) (hcard : Fintype.card V = n)
    (hmin : G.minDegree = δ) (hδ : 3 ≤ δ) :
    (G.diam : ℤ) ≤ 4 * ⌈((n : ℝ) - (δ : ℝ) - 1) / (2 * (δ : ℝ))⌉ := by
  classical
  have : Nonempty V := hconn.nonempty
  have h2δ : 2 * δ ≤ n := by have := card_le_of_cliqueFree_three_minDegree G htri; omega
  let d : ℕ := G.diam
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist u v
  have hPlen : P.length = d := hP.trans huv
  let E : ℕ → Finset V := fun i ↦
    G.neighborFinset (P.getVert (4 * i)) ∪ G.neighborFinset (P.getVert (4 * i + 1))
  have hE_card : ∀ i : ℕ, 4 * i + 1 ≤ d → 2 * δ ≤ #(E i) := fun i hi ↦ by
    have hdisj : Disjoint (G.neighborFinset (P.getVert (4 * i)))
        (G.neighborFinset (P.getVert (4 * i + 1))) := by
      rw [← Finset.disjoint_coe, SimpleGraph.coe_neighborFinset, SimpleGraph.coe_neighborFinset]
      exact disjoint_neighborSet_of_cliqueFree_three_adj htri (P.adj_getVert_succ (by omega))
    dsimp only [E]
    rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree]
    have h1 : δ ≤ G.degree (P.getVert (4 * i)) := hmin ▸ G.minDegree_le_degree _
    have h2 : δ ≤ G.degree (P.getVert (4 * i + 1)) := hmin ▸ G.minDegree_le_degree _
    omega
  have hpair_disj : ∀ a b : ℕ, a + 3 ≤ b → b ≤ d →
      Disjoint (G.neighborFinset (P.getVert a)) (G.neighborFinset (P.getVert b)) := by
    intro a b hab hb
    rw [← Finset.disjoint_coe, SimpleGraph.coe_neighborFinset, SimpleGraph.coe_neighborFinset]
    refine disjoint_neighborSet_of_dist_ge_three hconn ?_
    have := dist_getVert_of_walk_length_eq_dist hP (by omega : a ≤ b) (by omega); omega
  have hE_disj_lt : ∀ {i j : ℕ}, i < j → 4 * j + 1 ≤ d → Disjoint (E i) (E j) := fun hij hj ↦ by
    dsimp only [E]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hpair_disj _ _ (by omega) (by omega), hpair_disj _ _ (by omega) (by omega)⟩,
      ⟨hpair_disj _ _ (by omega) (by omega), hpair_disj _ _ (by omega) (by omega)⟩⟩
  have hpos_den : (0 : ℝ) < 2 * (δ : ℝ) := by positivity
  by_cases hmod : d % 4 = 0
  · rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hpos_num : ((0 : ℤ) : ℝ) < ((n : ℝ) - (δ : ℝ) - 1) / (2 * (δ : ℝ)) := by
        rw [Int.cast_zero]; refine div_pos ?_ hpos_den
        have : (2 : ℝ) * (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2δ
        have : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
        linarith
      have hceil_pos := Int.lt_ceil.mpr hpos_num; change (d : ℤ) ≤ _; omega
    · let k : ℕ := d / 4
      have hk_disj : (Finset.range k : Set ℕ).PairwiseDisjoint E := fun i hi j hj hij ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        exact (lt_or_gt_of_ne hij).elim (fun h ↦ hE_disj_lt h (by omega))
          fun h ↦ (hE_disj_lt h (by omega)).symm
      let U : Finset V := (Finset.range k).biUnion E
      let F : Finset V := insert (P.getVert d) (G.neighborFinset (P.getVert d))
      have hUF_disj : Disjoint U F := by
        rw [Finset.disjoint_biUnion_left]; intro i hi; rw [Finset.mem_range] at hi
        have hd0 : 3 ≤ G.dist (P.getVert (4 * i)) (P.getVert d) := by
          have := dist_getVert_of_walk_length_eq_dist hP (by omega : 4 * i ≤ d) (by omega); omega
        have hd1 : 3 ≤ G.dist (P.getVert (4 * i + 1)) (P.getVert d) := by
          have h := dist_getVert_of_walk_length_eq_dist hP (by omega : 4 * i + 1 ≤ d) (by omega)
          omega
        exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_coe.mp
          ((disjoint_closedNeighborSet_of_dist_ge_three hconn hd0).mono
            (by simp [SimpleGraph.closedNeighborSet_def, Set.subset_insert])
            (by simp [F, SimpleGraph.closedNeighborSet_def])),
          Finset.disjoint_coe.mp ((disjoint_closedNeighborSet_of_dist_ge_three hconn hd1).mono
            (by simp [SimpleGraph.closedNeighborSet_def, Set.subset_insert])
            (by simp [F, SimpleGraph.closedNeighborSet_def]))⟩
      have hU_card : 2 * δ * k ≤ #U := by
        rw [Finset.card_biUnion hk_disj]
        exact (by simp [Nat.mul_comm] : 2 * δ * k = ∑ _i ∈ Finset.range k, 2 * δ).trans_le
          (Finset.sum_le_sum fun i hi ↦ hE_card i (by rw [Finset.mem_range] at hi; omega))
      have hF_card : δ + 1 ≤ #F := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
          G.card_neighborFinset_eq_degree]
        have : δ ≤ G.degree (P.getVert d) := hmin ▸ G.minDegree_le_degree _; omega
      have hn_bound : 2 * δ * k + δ + 1 ≤ n := by
        have htot : #(U ∪ F) ≤ n := hcard ▸ Finset.card_le_univ (U ∪ F)
        rw [Finset.card_union_of_disjoint hUF_disj] at htot; omega
      have hk_le : (k : ℤ) ≤ ⌈((n : ℝ) - (δ : ℝ) - 1) / (2 * (δ : ℝ))⌉ := by
        refine Int.cast_le.mp (le_trans ?_ (Int.le_ceil _)); rw [le_div_iff₀ hpos_den]
        have : (2 : ℝ) * (δ : ℝ) * (k : ℝ) + (δ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_bound
        push_cast; linarith
      change (d : ℤ) ≤ _; omega
  · let k : ℕ := d / 4
    have hk_disj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint E := fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact (lt_or_gt_of_ne hij).elim (fun h ↦ hE_disj_lt h (by omega))
        fun h ↦ (hE_disj_lt h (by omega)).symm
    have hn_bound : 2 * δ * (k + 1) ≤ n := by
      have htot : #((Finset.range (k + 1)).biUnion E) ≤ n := hcard ▸ Finset.card_le_univ _
      rw [Finset.card_biUnion hk_disj] at htot
      have hsum : 2 * δ * (k + 1) = ∑ _i ∈ Finset.range (k + 1), 2 * δ := by simp [Nat.mul_comm]
      exact (hsum.trans_le
        (Finset.sum_le_sum fun i hi ↦ hE_card i (by rw [Finset.mem_range] at hi; omega))).trans htot
    have hk_lt : (k : ℤ) < ⌈((n : ℝ) - (δ : ℝ) - 1) / (2 * (δ : ℝ))⌉ := by
      rw [Int.lt_ceil, lt_div_iff₀ hpos_den]
      have : (2 : ℝ) * (δ : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_bound
      have : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
      push_cast; linarith
    change (d : ℤ) ≤ _; omega
/-- Diameter upper bound for connected $C_4$-free graphs of order $n$ and minimum degree $\delta$:
$\mathrm{diam}(G) \le \lfloor \frac{5n}{\delta^2 - 2\lfloor\delta/2\rfloor + 1} \rfloor$
(holding for every $\delta \in \mathbb{N}$, including $\delta \ge 3$). -/
theorem diam_le_of_cycleFour_free {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hconn : G.Connected) (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    (G.diam : ℤ) ≤ ⌊(5 * (n : ℝ)) / ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1)⌋ := by
  classical
  have : Nonempty V := hconn.nonempty
  let M : ℕ := δ ^ 2 - 2 * (δ / 2) + 1
  have hdiv_le : 2 * (δ / 2) ≤ δ ^ 2 := by
    have := Nat.mul_div_le δ 2; have : δ ≤ δ ^ 2 := by rw [sq]; exact Nat.le_mul_self δ
    omega
  have hM_pos : 0 < M := by omega
  have hM_cast : (M : ℝ) = (δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1 := by
    dsimp only [M]; rw [Nat.cast_add, Nat.cast_sub hdiv_le]; push_cast; rfl
  let d : ℕ := G.diam; let k : ℕ := d / 5
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist u v
  have hPlen : P.length = d := hP.trans huv
  let B : ℕ → Finset V := fun i ↦ (G.metricBall (P.getVert (5 * i)) 2).toFinset
  have hB_card : ∀ i ∈ Finset.range (k + 1), M ≤ #(B i) := fun i _ ↦ by
    dsimp only [B]; rw [← Set.ncard_eq_toFinset_card']
    exact ncard_metricBall_two_ge_of_cycleFour_free_le G hc4 hmin.ge _
  have hB_disj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint B := fun i hi j hj hij ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have h5 : ∀ {a b : ℕ}, a < b → b < k + 1 → Disjoint (B a) (B b) := fun {a b} hab hbk ↦ by
      dsimp only [B]; rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
      refine disjoint_metricBall_two_of_dist_ge_five hconn ?_
      have := dist_getVert_of_walk_length_eq_dist hP (by omega : 5 * a ≤ 5 * b) (by omega); omega
    exact (lt_or_gt_of_ne hij).elim (fun h ↦ h5 h hj) fun h ↦ (h5 h hi).symm
  have hn_bound : (k + 1) * M ≤ n := by
    have htot : #((Finset.range (k + 1)).biUnion B) ≤ n := hcard ▸ Finset.card_le_univ _
    rw [Finset.card_biUnion hB_disj] at htot
    exact ((by simp : (k + 1) * M = ∑ _i ∈ Finset.range (k + 1), M).trans_le
      (Finset.sum_le_sum hB_card)).trans htot
  have h5_bound : (5 * (k : ℤ) + 5) ≤
      ⌊(5 * (n : ℝ)) / ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1)⌋ := by
    rw [← hM_cast, Int.le_floor, le_div_iff₀ (by exact_mod_cast hM_pos)]
    have hnat : (5 * k + 5) * M ≤ 5 * n :=
      (by ring : (5 * k + 5) * M = 5 * ((k + 1) * M)) ▸ Nat.mul_le_mul_left 5 hn_bound
    have hcast : (((5 * k + 5) * M : ℕ) : ℝ) ≤ ((5 * n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; linarith
  change (d : ℤ) ≤ _; omega

end DiameterBounds

end Papers.arxiv_2106_02500
