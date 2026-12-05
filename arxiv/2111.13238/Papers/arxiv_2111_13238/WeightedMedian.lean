module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khí-Uí Soo, Bakhadyr Khoussainov, Simone
   Linz, "Quasi-Isometric Graph Simplifications", arXiv:2111.13238,
   https://arxiv.org/abs/2111.13238. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Papers.arxiv_2111_13238.OutwardContraction
public import Papers.arxiv_2111_13238.PartitionGraph

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vertex-Weighted Partition-Trees and Medians

This module formalizes Section 7 of Khí-Uí Soo, Bakhadyr Khoussainov, and Simone Linz,
*Quasi-Isometric Graph Simplifications* (`arXiv:2111.13238`), using `TauCeti`'s
`SimpleGraph.edgeSide` and `PaperLib.Combinatorics.VertexSpan.BridgeMetric`'s bridge distance
decomposition.

## Main definitions

- `subsetWeight`, `weightedDistSum`, `weightedMedian`: subset weights, vertex-weighted
  distance-sums, and vertex-weighted medians (Definition 7.1).
- `GraphPartition.cardWeight`: super-vertex cardinality weights on a partition-graph
  (Definition 7.6).

## Main results

- `tree_weightedDistSum_add_edgeSide` and `tree_weightedDistSum_lt_iff_subsetWeight_lt`:
  edge-cut identity `ds^w(x) + f(S_x) = ds^w(y) + f(S_y)` (Lemma 7.2).
- `tree_weightedDistSum_lt_of_mem_edgeSide`: strict monotonicity along subtrees
  (Corollary 7.3).
- `tree_weightedMedian_eq_pair_of_weightedDistSum_eq`: equal adjacent weighted distance-sums
  characterize a two-vertex median (Corollary 7.4).
- `tree_weightedMedian_eq_singleton_or_pair_adj`: the median of any positively vertex-weighted
  finite tree consists of one vertex or two adjacent vertices (Corollary 7.5).
- `GraphPartition.median_preserved_of_isTree`: for any partition of a finite tree `T`, every
  super-vertex in the vertex-weighted median of `G(P)` contains a median vertex of `T`
  (Theorem 7.7).
- `outwardContraction_not_preserve_unweighted_median`: concrete `9`-vertex rooted tree whose
  unweighted median is completely disjoint from the preimage of the outward-contraction tree's
  unweighted median (Section 7, line 918).
-/

public section

namespace Papers.arxiv_2111_13238

/-! ### Section 7.1: Vertex-Weighted Graphs, Distance-Sums, and Tree Medians -/

section WeightedTreeMedians

variable {V : Type*}

/-- **Definition 7.1**: the weight `f(S) = ∑ v ∈ S, f(v)` of a finite
vertex subset `S`. -/
def subsetWeight (f : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, f v

/-- **Definition 7.1**: the vertex-weighted distance-sum
`ds^w(x) = ∑ v, d(x, v) * f(v)` of a vertex `x` in a finite graph `G`. -/
noncomputable def weightedDistSum [Fintype V] (G : SimpleGraph V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ v : V, (G.dist x v : ℝ) * f v

/-- **Definition 7.1**: the median of a vertex-weighted graph `(G, f)`,
consisting of all vertices minimizing `weightedDistSum G f`. -/
def weightedMedian [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : Set V :=
  {x : V | ∀ y : V, weightedDistSum G f x ≤ weightedDistSum G f y}

/-- With unit weights `f ≡ 1`, `weightedDistSum` equals the real cast of `distanceSum`. -/
theorem weightedDistSum_const_one [Fintype V] (G : SimpleGraph V) (x : V) :
    weightedDistSum G (fun _ ↦ (1 : ℝ)) x = (distanceSum G x : ℝ) := by
  rw [weightedDistSum, distanceSum_eq_sum]
  simp

/-- With unit weights `f ≡ 1`, `weightedMedian` coincides with the unweighted `graphMedian`. -/
theorem weightedMedian_const_one_eq_graphMedian [Fintype V] (G : SimpleGraph V) :
    weightedMedian G (fun _ ↦ (1 : ℝ)) = graphMedian G := by
  ext x
  rw [weightedMedian, Set.mem_ofPred_eq, mem_graphMedian_iff]
  simp only [weightedDistSum_const_one, Nat.cast_le]

/-- Every finite nonempty vertex-weighted graph has a nonempty median. -/
theorem weightedMedian_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) (f : V → ℝ) :
    (weightedMedian G f).Nonempty := by
  obtain ⟨x, -, hmin⟩ :=
    Finset.exists_min_image Finset.univ (weightedDistSum G f) Finset.univ_nonempty
  exact ⟨x, fun y ↦ hmin y (Finset.mem_univ y)⟩

/-- Helper: strict subset monotonicity of `subsetWeight` for positive vertex weights. -/
private theorem subsetWeight_lt_of_ssubset {f : V → ℝ} (hf : ∀ v, 0 < f v) {S₁ S₂ : Finset V}
    (hsub : S₁ ⊂ S₂) :
    subsetWeight f S₁ < subsetWeight f S₂ := by
  classical
  obtain ⟨v, hv₂, hv₁⟩ := Finset.exists_of_ssubset hsub
  have hne : (S₂ \ S₁).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hv₂, hv₁⟩⟩
  have hpos : 0 < ∑ u ∈ S₂ \ S₁, f u := Finset.sum_pos (fun u _ ↦ hf u) hne
  rw [subsetWeight, subsetWeight, ← Finset.sum_sdiff hsub.subset]
  linarith

/-- **Lemma 7.2** (`\label{lma:tree-vw-ds-cut}`, identity): for adjacent vertices `x ~ y` in a
finite vertex-weighted tree `(T, f)`, `ds^w(x) + f(S_x) = ds^w(y) + f(S_y)`, where
`S_x = T.edgeSide x y` and `S_y = T.edgeSide y x`. -/
theorem tree_weightedDistSum_add_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (f : V → ℝ) {x y : V} (hadj : T.Adj x y) :
    weightedDistSum T f x + subsetWeight f (T.edgeSide x y) =
      weightedDistSum T f y + subsetWeight f (T.edgeSide y x) := by
  classical
  have hbr : T.IsBridge s(x, y) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj
  have hbr' : T.IsBridge s(y, x) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj.symm
  have hdisj : Disjoint (T.edgeSide x y) (T.edgeSide y x) := hbr.disjoint_edgeSide
  have hunion : T.edgeSide x y ∪ T.edgeSide y x = Finset.univ := by
    rw [← hbr.compl_edgeSide hT.connected.preconnected]
    exact Finset.union_compl (T.edgeSide x y)
  have hdist_x_Sy : ∀ v ∈ T.edgeSide y x, T.dist x v = 1 + T.dist y v := by
    intro v hv
    have hv' : v ∈ T.bridgeReachSet y x := by
      rw [← SimpleGraph.coe_edgeSide_eq_bridgeReachSet]
      exact hv
    have h := hbr.dist_eq_add_one_add_of_adj hadj (T.self_mem_bridgeReachSet x y) hv'
    simpa using h
  have hdist_y_Sx : ∀ v ∈ T.edgeSide x y, T.dist y v = 1 + T.dist x v := by
    intro v hv
    have hv' : v ∈ T.bridgeReachSet x y := by
      rw [← SimpleGraph.coe_edgeSide_eq_bridgeReachSet]
      exact hv
    have h := hbr'.dist_eq_add_one_add_of_adj hadj.symm (T.self_mem_bridgeReachSet y x) hv'
    simpa using h
  have hsplit_x : weightedDistSum T f x =
      (∑ v ∈ T.edgeSide x y, (T.dist x v : ℝ) * f v) +
      (∑ v ∈ T.edgeSide y x, (T.dist x v : ℝ) * f v) := by
    rw [weightedDistSum, ← hunion, Finset.sum_union hdisj]
  have hsplit_y : weightedDistSum T f y =
      (∑ v ∈ T.edgeSide x y, (T.dist y v : ℝ) * f v) +
      (∑ v ∈ T.edgeSide y x, (T.dist y v : ℝ) * f v) := by
    rw [weightedDistSum, ← hunion, Finset.sum_union hdisj]
  have hsum_Sy : ∑ v ∈ T.edgeSide y x, (T.dist x v : ℝ) * f v =
      subsetWeight f (T.edgeSide y x) + ∑ v ∈ T.edgeSide y x, (T.dist y v : ℝ) * f v := by
    rw [subsetWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hdist_x_Sy v hv]
    push_cast
    ring
  have hsum_Sx : ∑ v ∈ T.edgeSide x y, (T.dist y v : ℝ) * f v =
      subsetWeight f (T.edgeSide x y) + ∑ v ∈ T.edgeSide x y, (T.dist x v : ℝ) * f v := by
    rw [subsetWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hdist_y_Sx v hv]
    push_cast
    ring
  rw [hsplit_x, hsplit_y, hsum_Sy, hsum_Sx]
  ring

/-- **Lemma 7.2** (`\label{lma:tree-vw-ds-cut}`, inequality form): for adjacent vertices `x ~ y`
in a finite vertex-weighted tree `(T, f)`, `ds^w(x) < ds^w(y) ↔ f(S_y) < f(S_x)`. -/
theorem tree_weightedDistSum_lt_iff_subsetWeight_lt [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (f : V → ℝ) {x y : V} (hadj : T.Adj x y) :
    weightedDistSum T f x < weightedDistSum T f y ↔
      subsetWeight f (T.edgeSide y x) < subsetWeight f (T.edgeSide x y) := by
  have heq := tree_weightedDistSum_add_edgeSide hT f hadj
  constructor <;> intro h <;> linarith

/-- Helper: if `x ~ y` and `w ~ v` in a tree with `w, v ∈ T.edgeSide y x` and
`T.dist y w < T.dist y v`, then `T.edgeSide x y ⊂ T.edgeSide w v` and
`T.edgeSide v w ⊂ T.edgeSide y x`. -/
private theorem edgeSide_ssubset_of_step [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y w v : V} (hxy : T.Adj x y) (hwv : T.Adj w v)
    (hw : w ∈ T.edgeSide y x) (hv : v ∈ T.edgeSide y x) (hlt : T.dist y w < T.dist y v) :
    T.edgeSide x y ⊂ T.edgeSide w v ∧ T.edgeSide v w ⊂ T.edgeSide y x := by
  classical
  have hbr_xy : T.IsBridge s(x, y) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hxy
  have hbr_wv : T.IsBridge s(w, v) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hwv
  -- First show `y ∈ T.edgeSide w v`.
  have hy_wv : y ∈ T.edgeSide w v := by
    rw [SimpleGraph.mem_edgeSide]
    by_contra hnot
    have hy_vw : y ∈ T.bridgeReachSet v w := by
      have hy_not_br : y ∉ T.bridgeReachSet w v := by
        rw [← SimpleGraph.coe_edgeSide_eq_bridgeReachSet]
        intro hmem
        exact hnot (SimpleGraph.mem_edgeSide.mp hmem)
      exact (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_wv y).mpr hy_not_br
    have hbr_vw : T.IsBridge s(v, w) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hwv.symm
    have hd := hbr_vw.dist_eq_add_one_add_of_adj hwv.symm hy_vw (T.self_mem_bridgeReachSet w v)
    simp only [SimpleGraph.dist_self, add_zero] at hd
    omega
  -- Also `x ∉ T.edgeSide y x`, so `s(x, y) ≠ s(w, v)`, hence `x ∈ T.edgeSide w v`.
  have hbr_yx : T.IsBridge s(y, x) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hxy.symm
  have hx_not_yx : x ∉ T.edgeSide y x := hbr_yx.notMem_edgeSide
  have hne_edge : s(x, y) ≠ s(w, v) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx_not_yx hw
    · exact hx_not_yx hv
  have hx_wv : x ∈ T.edgeSide w v :=
    (SimpleGraph.Adj.mem_edgeSide_iff hxy hne_edge).mpr hy_wv
  -- Now prove `T.edgeSide x y ⊆ T.edgeSide w v` via `T.edgeSide_subset`.
  have hsub1 : T.edgeSide x y ⊆ T.edgeSide w v := by
    intro z hz
    have hreach_xz : (T.deleteEdges {s(x, y)}).Reachable x z := SimpleGraph.mem_edgeSide.mp hz
    obtain ⟨p⟩ := hreach_xz
    have hp_avoid : s(w, v) ∉ (p.mapLe (SimpleGraph.deleteEdges_le _)).edges := by
      intro hmem
      have hw_supp : w ∈ (p.mapLe (SimpleGraph.deleteEdges_le _)).support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem
      have hno_xy : s(x, y) ∉ (p.mapLe (SimpleGraph.deleteEdges_le _)).edges := by
        intro hxy_mem
        rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hxy_mem
        have hsub := p.edges_subset_edgeSet hxy_mem
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub
        exact hsub.2 rfl
      have hw_xy : w ∈ T.bridgeReachSet x y :=
        SimpleGraph.Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges
          (T.self_mem_bridgeReachSet x y) hno_xy hw_supp
      have hw_yx : w ∈ T.bridgeReachSet y x := by
        rw [← SimpleGraph.coe_edgeSide_eq_bridgeReachSet]
        exact hw
      exact Set.disjoint_left.mp hbr_xy.disjoint_bridgeReachSet hw_xy hw_yx
    have hreach_xz_wv : (T.deleteEdges {s(w, v)}).Reachable x z :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
        ⟨p.mapLe (SimpleGraph.deleteEdges_le _), hp_avoid⟩
    exact SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hx_wv).trans hreach_xz_wv)
  have hy_not_xy : y ∉ T.edgeSide x y := hbr_xy.notMem_edgeSide
  have hssub1 : T.edgeSide x y ⊂ T.edgeSide w v :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun heq ↦ hy_not_xy (heq ▸ hy_wv)⟩
  have hssub2 : T.edgeSide v w ⊂ T.edgeSide y x := by
    rw [← hbr_wv.compl_edgeSide hT.connected.preconnected,
      ← hbr_xy.compl_edgeSide hT.connected.preconnected]
    exact Finset.compl_ssubset_compl.mpr hssub1
  exact ⟨hssub1, hssub2⟩

/-- **Corollary 7.3**: in a finite tree `T` with positive vertex
weights `f`, if `x ~ y` and `ds^w(x) < ds^w(y)`, then `ds^w(x) < ds^w(v)` for every
`v ∈ T.edgeSide y x`. -/
theorem tree_weightedDistSum_lt_of_mem_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f : V → ℝ} (hf : ∀ v, 0 < f v) {x y : V} (hadj : T.Adj x y)
    (hlt : weightedDistSum T f x < weightedDistSum T f y) :
    ∀ v ∈ T.edgeSide y x, weightedDistSum T f x < weightedDistSum T f v := by
  have hbr : T.IsBridge s(x, y) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj
  have hf_lt : subsetWeight f (T.edgeSide y x) < subsetWeight f (T.edgeSide x y) :=
    (tree_weightedDistSum_lt_iff_subsetWeight_lt hT f hadj).mp hlt
  -- Strong induction on `d = T.dist y v`.
  suffices h : ∀ (d : ℕ) (v : V), T.dist y v = d → v ∈ T.edgeSide y x →
      weightedDistSum T f x < weightedDistSum T f v by
    intro v hv
    exact h (T.dist y v) v rfl hv
  intro d
  induction d with
  | zero =>
    intro v hd _
    have hvy : y = v := hT.connected.dist_eq_zero_iff.mp hd
    exact hvy ▸ hlt
  | succ k ih =>
    intro v hd hv
    have hne : v ≠ y := fun h ↦ by
      rw [h, SimpleGraph.dist_self] at hd
      omega
    let w := hT.treeParent y v
    have hchild : hT.IsChild y w v := hT.isChild_treeParent hne
    have hwv : T.Adj w v := hchild.adj
    have hdw_eq : T.dist y v = T.dist y w + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    have hdw : T.dist y w = k := by omega
    have hw_mem : w ∈ T.edgeSide y x := by
      have hw_br : w ∈ T.bridgeReachSet y x := by
        have hv_br : v ∈ T.bridgeReachSet y x := by
          rw [← SimpleGraph.coe_edgeSide_eq_bridgeReachSet]
          exact hv
        have hbr_yx : T.IsBridge s(y, x) :=
          SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj.symm
        exact hbr_yx.mem_bridgeReachSet_of_mem_support_of_isPath
          (hT.uniquePath_isPath y v) (T.self_mem_bridgeReachSet y x) hv_br hchild.isAncestor
      rw [← SimpleGraph.coe_edgeSide_eq_bridgeReachSet] at hw_br
      exact hw_br
    have ⟨hss1, hss2⟩ := edgeSide_ssubset_of_step hT hadj hwv hw_mem hv (by omega)
    have hf1 : subsetWeight f (T.edgeSide x y) < subsetWeight f (T.edgeSide w v) :=
      subsetWeight_lt_of_ssubset hf hss1
    have hf2 : subsetWeight f (T.edgeSide v w) < subsetWeight f (T.edgeSide y x) :=
      subsetWeight_lt_of_ssubset hf hss2
    have hdw_lt_dv : weightedDistSum T f w < weightedDistSum T f v :=
      (tree_weightedDistSum_lt_iff_subsetWeight_lt hT f hwv).mpr (by linarith)
    exact (ih w hdw hw_mem).trans hdw_lt_dv

/-- **Corollary 7.4**: in a finite tree `T` with positive vertex
weights `f`, if `x ~ y` and `ds^w(x) = ds^w(y)`, then `{x, y}` is the vertex-weighted median of
`(T, f)`. -/
theorem tree_weightedMedian_eq_pair_of_weightedDistSum_eq [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℝ} (hf : ∀ v, 0 < f v) {x y : V} (hadj : T.Adj x y)
    (heq : weightedDistSum T f x = weightedDistSum T f y) :
    weightedMedian T f = {x, y} := by
  classical
  have hbr : T.IsBridge s(x, y) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj
  have hbr' : T.IsBridge s(y, x) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj.symm
  have hcut := tree_weightedDistSum_add_edgeSide hT f hadj
  have hf_eq : subsetWeight f (T.edgeSide x y) = subsetWeight f (T.edgeSide y x) := by linarith
  -- Every vertex `u ∉ {x, y}` has strictly larger weighted distance-sum than `x` (and `y`).
  have hstrict : ∀ u : V, u ≠ x → u ≠ y → weightedDistSum T f x < weightedDistSum T f u := by
    intro u hux huy
    have hor : u ∈ T.edgeSide x y ∨ u ∈ T.edgeSide y x :=
      (hT.connected x u).mem_edgeSide_or_mem_edgeSide
    rcases hor with hu | hu
    · -- `u ∈ T.edgeSide x y`, `u ≠ x`: step from `x` toward `u` via neighbor `v`.
      obtain ⟨v, hxv, hu_vx⟩ := (hT.connected x u).exists_adj_mem_edgeSide hux
      have hvy : v ≠ y := by
        intro h
        subst h
        exact Finset.disjoint_left.mp hbr.disjoint_edgeSide hu hu_vx
      have hv_xy : v ∈ T.edgeSide x y :=
        (SimpleGraph.Adj.mem_edgeSide_iff hxv (by
          intro heq'
          rw [Sym2.eq_iff] at heq'
          rcases heq' with ⟨-, rfl⟩ | ⟨h1, -⟩
          · exact hvy rfl
          · exact hadj.ne h1)).mp (T.self_mem_edgeSide x y)
      have ⟨hss1, hss2⟩ := edgeSide_ssubset_of_step hT hadj.symm hxv
        (T.self_mem_edgeSide x y) hv_xy (by
          rw [SimpleGraph.dist_self]
          exact hT.connected.pos_dist_of_ne hxv.ne)
      have hf1 : subsetWeight f (T.edgeSide y x) < subsetWeight f (T.edgeSide x v) :=
        subsetWeight_lt_of_ssubset hf hss1
      have hf2 : subsetWeight f (T.edgeSide v x) < subsetWeight f (T.edgeSide x y) :=
        subsetWeight_lt_of_ssubset hf hss2
      have hlt_xv : weightedDistSum T f x < weightedDistSum T f v :=
        (tree_weightedDistSum_lt_iff_subsetWeight_lt hT f hxv).mpr (by linarith)
      exact tree_weightedDistSum_lt_of_mem_edgeSide hT hf hxv hlt_xv u hu_vx
    · -- `u ∈ T.edgeSide y x`, `u ≠ y`: symmetric argument around `y`.
      obtain ⟨v, hyv, hu_vy⟩ := (hT.connected y u).exists_adj_mem_edgeSide huy
      have hvx : v ≠ x := by
        intro h
        subst h
        exact Finset.disjoint_left.mp hbr'.disjoint_edgeSide hu hu_vy
      have hv_yx : v ∈ T.edgeSide y x :=
        (SimpleGraph.Adj.mem_edgeSide_iff hyv (by
          intro heq'
          rw [Sym2.eq_iff] at heq'
          rcases heq' with ⟨-, rfl⟩ | ⟨h1, -⟩
          · exact hvx rfl
          · exact hadj.ne h1.symm)).mp (T.self_mem_edgeSide y x)
      have ⟨hss1, hss2⟩ := edgeSide_ssubset_of_step hT hadj hyv
        (T.self_mem_edgeSide y x) hv_yx (by
          rw [SimpleGraph.dist_self]
          exact hT.connected.pos_dist_of_ne hyv.ne)
      have hf1 : subsetWeight f (T.edgeSide x y) < subsetWeight f (T.edgeSide y v) :=
        subsetWeight_lt_of_ssubset hf hss1
      have hf2 : subsetWeight f (T.edgeSide v y) < subsetWeight f (T.edgeSide y x) :=
        subsetWeight_lt_of_ssubset hf hss2
      have hlt_yv : weightedDistSum T f y < weightedDistSum T f v :=
        (tree_weightedDistSum_lt_iff_subsetWeight_lt hT f hyv).mpr (by linarith)
      rw [heq]
      exact tree_weightedDistSum_lt_of_mem_edgeSide hT hf hyv hlt_yv u hu_vy
  ext z
  simp only [weightedMedian, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hnot
    push Not at hnot
    have hlt := hstrict z hnot.1 hnot.2
    have hle := hz x
    linarith
  · rintro (hz | hz) u
    · rw [hz]
      by_cases hux : u = x
      · rw [hux]
      · by_cases huy : u = y
        · rw [huy, heq]
        · exact (hstrict u hux huy).le
    · rw [hz, ← heq]
      by_cases hux : u = x
      · rw [hux]
      · by_cases huy : u = y
        · rw [huy, heq]
        · exact (hstrict u hux huy).le

/-- **Corollary 7.5**: the median of a positively
vertex-weighted finite tree consists of either a single vertex or two adjacent vertices. -/
theorem tree_weightedMedian_eq_singleton_or_pair_adj [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {f : V → ℝ} (hf : ∀ v, 0 < f v) :
    (∃ m : V, weightedMedian T f = {m}) ∨
    (∃ m₁ m₂ : V, T.Adj m₁ m₂ ∧ weightedMedian T f = {m₁, m₂}) := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨m₁, hm₁⟩ := weightedMedian_nonempty T f
  by_cases hex : ∃ m₂ ∈ weightedMedian T f, m₂ ≠ m₁
  · obtain ⟨m₂, hm₂, hne⟩ := hex
    obtain ⟨u, hm₁u, hm₂_in⟩ := (hT.connected m₁ m₂).exists_adj_mem_edgeSide hne
    have hle : weightedDistSum T f m₁ ≤ weightedDistSum T f u := hm₁ u
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hlt2 := tree_weightedDistSum_lt_of_mem_edgeSide hT hf hm₁u hlt m₂ hm₂_in
      have hle2 : weightedDistSum T f m₂ ≤ weightedDistSum T f m₁ := hm₂ m₁
      linarith
    · exact Or.inr ⟨m₁, u, hm₁u,
        tree_weightedMedian_eq_pair_of_weightedDistSum_eq hT hf hm₁u heq⟩
  · push Not at hex
    refine Or.inl ⟨m₁, ?_⟩
    ext v
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hv ↦ hex v hv, fun hv ↦ hv ▸ hm₁⟩

end WeightedTreeMedians

/-! ### Section 7.2: Vertex-Weighted Partition-Trees and Median Preservation -/

section MedianPreservation

variable {V : Type*}

/-- **Definition 7.6** (Vertex-weighted partition-graph): the cardinality weight of each
super-vertex `X` in `G(P)`. -/
noncomputable def GraphPartition.cardWeight [Fintype V] {G : SimpleGraph V}
    (P : GraphPartition G) (X : Quotient P.toSetoid) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun v : V ↦ P.proj v = X)).card : ℝ)

/-- Every super-vertex has strictly positive cardinality weight. -/
theorem GraphPartition.cardWeight_pos [Fintype V] {G : SimpleGraph V} (P : GraphPartition G)
    (X : Quotient P.toSetoid) :
    0 < P.cardWeight X := by
  classical
  unfold GraphPartition.cardWeight
  obtain ⟨v, hv⟩ := P.superVertex_nonempty X
  have hpos : 0 < (Finset.univ.filter (fun w : V ↦ P.proj w = X)).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, P.mem_superVertex_iff.mp hv⟩⟩
  exact_mod_cast hpos

/-- Helper: in a tree `T`, for any adjacent super-vertices `X ~ Y` in `P.partitionGraph`, there is
a unique crossing `T`-edge between `P.superVertex X` and `P.superVertex Y`. -/
private theorem unique_crossing_edge_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (P : GraphPartition T) {X Y : Quotient P.toSetoid} (hXY : P.partitionGraph.Adj X Y) :
    ∀ {x₁ x₂ y₁ y₂ : V},
      x₁ ∈ P.superVertex X → x₂ ∈ P.superVertex X →
      y₁ ∈ P.superVertex Y → y₂ ∈ P.superVertex Y →
      T.Adj x₁ y₁ → T.Adj x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
  classical
  intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ h₁ h₂
  have hXneY : X ≠ Y := hXY.ne
  -- Build simple paths inside `X` (`x₁ ↝ x₂`) and inside `Y` (`y₂ ↝ y₁`).
  obtain ⟨wX⟩ := P.connected_induce_superVertex X ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  obtain ⟨wY⟩ := P.connected_induce_superVertex Y ⟨y₂, hy₂⟩ ⟨y₁, hy₁⟩
  let fX : T.induce (P.superVertex X) →g T := ⟨Subtype.val, fun h ↦ h⟩
  let fY : T.induce (P.superVertex Y) →g T := ⟨Subtype.val, fun h ↦ h⟩
  let pX : T.Walk x₁ x₂ := wX.toPath.1.map fX
  let pY : T.Walk y₂ y₁ := wY.toPath.1.map fY
  have hpX_path : pX.IsPath := wX.toPath.2.map Subtype.val_injective
  have hpY_path : pY.IsPath := wY.toPath.2.map Subtype.val_injective
  have hpX_proj : ∀ v ∈ pX.support, P.proj v = X := by
    intro v hv
    have hmem : v ∈ wX.toPath.1.support.map fX := by
      simpa only [pX, SimpleGraph.Walk.support_map] using hv
    rw [List.mem_map] at hmem
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := hmem
    exact P.mem_superVertex_iff.mp hu
  have hpY_proj : ∀ v ∈ pY.support, P.proj v = Y := by
    intro v hv
    have hmem : v ∈ wY.toPath.1.support.map fY := by
      simpa only [pY, SimpleGraph.Walk.support_map] using hv
    rw [List.mem_map] at hmem
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := hmem
    exact P.mem_superVertex_iff.mp hu
  -- The walk `pX.append (Walk.cons h₂ pY)` is a simple path from `x₁` to `y₁` of length `≥ 1`.
  let q : T.Walk x₁ y₁ := pX.append (SimpleGraph.Walk.cons h₂ pY)
  have hdisj : List.Disjoint pX.support pY.support := by
    intro v hvX hvY
    exact hXneY ((hpX_proj v hvX).symm.trans (hpY_proj v hvY))
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsupp : q.support = pX.support ++ pY.support := by
      simp [q, SimpleGraph.Walk.support_append]
    rw [hsupp, List.nodup_append]
    exact ⟨hpX_path.support_nodup, hpY_path.support_nodup,
      fun a ha b hb hab ↦ hdisj ha (hab ▸ hb)⟩
  -- Since `T` is a tree, `q` must equal the 1-edge path `Walk.cons h₁ .nil`!
  have h1_path : (SimpleGraph.Walk.cons h₁ SimpleGraph.Walk.nil).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [h₁.ne]
  have hq_eq : q = SimpleGraph.Walk.cons h₁ SimpleGraph.Walk.nil := by
    rw [hT.uniquePath_eq_of_isPath hq_path, hT.uniquePath_eq_of_isPath h1_path]
  have hq_len : q.length = 1 := by
    rw [hq_eq]
    rfl
  have hpX_len : pX.length = 0 := by
    simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hq_len
    omega
  have hpY_len : pY.length = 0 := by
    simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hq_len
    omega
  exact ⟨SimpleGraph.Walk.eq_of_length_eq_zero hpX_len,
    (SimpleGraph.Walk.eq_of_length_eq_zero hpY_len).symm⟩

/-- Helper: lifting a walk in `P.partitionGraph.deleteEdges {s(X, Y)}` into
`T.deleteEdges {s(x, y)}` when `x ∈ X, y ∈ Y, T.Adj x y` is the unique crossing edge. -/
private theorem reachable_deleteEdges_of_partition_walk {T : SimpleGraph V}
    (P : GraphPartition T) {X Y : Quotient P.toSetoid} (hXY : P.partitionGraph.Adj X Y)
    {x y : V} (hx : x ∈ P.superVertex X) (hy : y ∈ P.superVertex Y) (hxy : T.Adj x y) :
    ∀ {A B : Quotient P.toSetoid},
      (P.partitionGraph.deleteEdges {s(X, Y)}).Walk A B →
      ∀ {a b : V}, a ∈ P.superVertex A → b ∈ P.superVertex B →
      (T.deleteEdges {s(x, y)}).Reachable a b := by
  have hx' : P.proj x = X := P.mem_superVertex_iff.mp hx
  have hy' : P.proj y = Y := P.mem_superVertex_iff.mp hy
  intro A B w
  induction w with
  | nil =>
    rename_i A'
    intro a b ha hb
    obtain ⟨p⟩ := P.connected_induce_superVertex A' ⟨a, ha⟩ ⟨b, hb⟩
    let fA : T.induce (P.superVertex A') →g T := ⟨Subtype.val, fun h ↦ h⟩
    let p' : T.Walk a b := p.map fA
    have hp'_avoid : s(x, y) ∉ p'.edges := by
      intro hmem
      have hfst : x ∈ p'.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p' hmem
      have hsnd : y ∈ p'.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p' hmem
      have hproj : ∀ v ∈ p'.support, P.proj v = A' := by
        intro v hv
        have hm : v ∈ p.support.map fA := by simpa only [p', SimpleGraph.Walk.support_map] using hv
        rw [List.mem_map] at hm
        obtain ⟨⟨u, hu⟩, -, rfl⟩ := hm
        exact P.mem_superVertex_iff.mp hu
      exact hXY.ne ((hx'.symm.trans (hproj x hfst)).trans (hproj y hsnd).symm |>.trans hy')
    exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p', hp'_avoid⟩
  | cons hadj_del q ih =>
    rename_i A₁ A₂ B'
    intro a b ha hb
    have ⟨hadjP, hnot_XY⟩ := SimpleGraph.deleteEdges_adj.mp hadj_del
    have hne_XY : s(A₁, A₂) ≠ s(X, Y) := by simpa using hnot_XY
    obtain ⟨-, u, hu, v, hv, huv⟩ := P.partitionGraph_adj_iff.mp hadjP
    have hu' : P.proj u = A₁ := P.mem_superVertex_iff.mp hu
    have hv' : P.proj v = A₂ := P.mem_superVertex_iff.mp hv
    have h1 : (T.deleteEdges {s(x, y)}).Reachable a u := by
      obtain ⟨p⟩ := P.connected_induce_superVertex A₁ ⟨a, ha⟩ ⟨u, hu⟩
      let fA : T.induce (P.superVertex A₁) →g T := ⟨Subtype.val, fun h ↦ h⟩
      let p' : T.Walk a u := p.map fA
      have hp'_avoid : s(x, y) ∉ p'.edges := by
        intro hmem
        have hfst : x ∈ p'.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p' hmem
        have hsnd : y ∈ p'.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p' hmem
        have hproj : ∀ z ∈ p'.support, P.proj z = A₁ := by
          intro z hz
          have hm : z ∈ p.support.map fA := by
            simpa only [p', SimpleGraph.Walk.support_map] using hz
          rw [List.mem_map] at hm
          obtain ⟨⟨w, hw⟩, -, rfl⟩ := hm
          exact P.mem_superVertex_iff.mp hw
        exact hXY.ne ((hx'.symm.trans (hproj x hfst)).trans (hproj y hsnd).symm |>.trans hy')
      exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p', hp'_avoid⟩
    have hne_xy : s(u, v) ≠ s(x, y) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hA1 : A₁ = X := hu'.symm.trans hx'
        have hA2 : A₂ = Y := hv'.symm.trans hy'
        exact hne_XY (by rw [hA1, hA2])
      · have hA1 : A₁ = Y := hu'.symm.trans hy'
        have hA2 : A₂ = X := hv'.symm.trans hx'
        exact hne_XY (by rw [hA1, hA2, Sym2.eq_swap])
    have h2 : (T.deleteEdges {s(x, y)}).Reachable u v :=
      SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simpa using hne_xy⟩)
    exact (h1.trans h2).trans (ih hv hb)

/-- Key bridge-side correspondence for partition-trees: for any super-edge `X ~ Y` in
`P.partitionGraph` witnessed by `x ∈ X`, `y ∈ Y`, `T.Adj x y`, a vertex `v` lies in
`T.edgeSide x y` iff `P.proj v` lies in `P.partitionGraph.edgeSide X Y`. -/
theorem mem_edgeSide_iff_proj_mem_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (P : GraphPartition T) [Fintype (Quotient P.toSetoid)]
    {X Y : Quotient P.toSetoid} (hXY : P.partitionGraph.Adj X Y)
    {x y : V} (hx : x ∈ P.superVertex X) (hy : y ∈ P.superVertex Y) (hxy : T.Adj x y) (v : V) :
    v ∈ T.edgeSide x y ↔ P.proj v ∈ P.partitionGraph.edgeSide X Y := by
  have hTbar : P.partitionGraph.IsTree := P.isTree_partitionGraph hT
  have hbrT : T.IsBridge s(x, y) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hxy
  have hbrP : P.partitionGraph.IsBridge s(X, Y) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hTbar.isAcyclic hXY
  have hleft : ∀ u : V, P.proj u ∈ P.partitionGraph.edgeSide X Y → u ∈ T.edgeSide x y := by
    intro u hu
    obtain ⟨w⟩ := SimpleGraph.mem_edgeSide.mp hu
    exact SimpleGraph.mem_edgeSide.mpr
      (reachable_deleteEdges_of_partition_walk P hXY hx hy hxy w hx (P.mem_superVertex_proj u))
  have hright : ∀ u : V, P.proj u ∈ P.partitionGraph.edgeSide Y X → u ∈ T.edgeSide y x := by
    intro u hu
    obtain ⟨w⟩ := SimpleGraph.mem_edgeSide.mp hu
    exact SimpleGraph.mem_edgeSide.mpr
      (reachable_deleteEdges_of_partition_walk P hXY.symm hy hx hxy.symm w hy
        (P.mem_superVertex_proj u))
  constructor
  · intro hv
    rcases (hTbar.connected X (P.proj v)).mem_edgeSide_or_mem_edgeSide with h | h
    · exact h
    · exfalso
      exact Finset.disjoint_left.mp hbrT.disjoint_edgeSide hv (hright v h)
  · exact hleft v

/-- Total cardinality weight of `P.partitionGraph.edgeSide X Y` equals `(T.edgeSide x y).card`. -/
theorem subsetWeight_cardWeight_edgeSide_eq_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (P : GraphPartition T) [Fintype (Quotient P.toSetoid)]
    {X Y : Quotient P.toSetoid} (hXY : P.partitionGraph.Adj X Y)
    {x y : V} (hx : x ∈ P.superVertex X) (hy : y ∈ P.superVertex Y) (hxy : T.Adj x y) :
    subsetWeight P.cardWeight (P.partitionGraph.edgeSide X Y) = ((T.edgeSide x y).card : ℝ) := by
  classical
  unfold subsetWeight GraphPartition.cardWeight
  rw [← Nat.cast_sum]
  congr 1
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := P.proj) (s := T.edgeSide x y) (t := P.partitionGraph.edgeSide X Y)
    (fun v hv ↦ (mem_edgeSide_iff_proj_mem_edgeSide hT P hXY hx hy hxy v).mp hv)
  rw [hfib]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hvZ ↦
    ⟨(mem_edgeSide_iff_proj_mem_edgeSide hT P hXY hx hy hxy v).mpr (hvZ.symm ▸ hZ), hvZ⟩,
    fun h ↦ h.2⟩

/-- **Theorem 7.7**: let `T` be a finite tree and let `P` be any
partition of `T`. Then every super-vertex `X` in the vertex-weighted median of the
cardinality-weighted partition-tree `(T(P), cardWeight)` contains a median vertex of `T`. -/
theorem GraphPartition.median_preserved_of_isTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (P : GraphPartition T) [Fintype (Quotient P.toSetoid)]
    {X : Quotient P.toSetoid}
    (hX : X ∈ weightedMedian P.partitionGraph P.cardWeight) :
    ∃ x ∈ P.superVertex X, x ∈ graphMedian T := by
  have : Nonempty V := hT.connected.nonempty
  have hTbar : P.partitionGraph.IsTree := P.isTree_partitionGraph hT
  have hw_pos : ∀ Z : Quotient P.toSetoid, 0 < P.cardWeight Z := P.cardWeight_pos
  have hunit_pos : ∀ _v : V, (0 : ℝ) < (1 : ℝ) := fun _ ↦ zero_lt_one
  rcases tree_weightedMedian_eq_singleton_or_pair_adj hTbar hw_pos with
    ⟨M, hmed⟩ | ⟨M₁, M₂, hM_adj, hmed⟩
  · -- Case 1: the weighted median of `T(P)` is a singleton `{X}`.
    have hXM : X = M := by
      rw [hmed, Set.mem_singleton_iff] at hX
      exact hX
    subst hXM
    -- Every vertex `v ∉ P.superVertex X` cannot lie in `graphMedian T`.
    have hnot_med_outside : ∀ v : V, v ∉ P.superVertex X → v ∉ graphMedian T := by
      intro v hv_not
      have hne : P.proj v ≠ X := fun h ↦ hv_not (P.mem_superVertex_iff.mpr h)
      obtain ⟨Y, hXY, hv_in_YX⟩ := (hTbar.connected X (P.proj v)).exists_adj_mem_edgeSide hne
      have hY_not_med : Y ∉ weightedMedian P.partitionGraph P.cardWeight := by
        rw [hmed, Set.mem_singleton_iff]
        exact hXY.ne.symm
      have hlt_P : weightedDistSum P.partitionGraph P.cardWeight X <
          weightedDistSum P.partitionGraph P.cardWeight Y := by
        have hle := hX Y
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hpair := tree_weightedMedian_eq_pair_of_weightedDistSum_eq hTbar hw_pos hXY heq
          rw [hpair] at hY_not_med
          exact hY_not_med (Set.mem_insert_of_mem X rfl)
      have hwt_lt : subsetWeight P.cardWeight (P.partitionGraph.edgeSide Y X) <
          subsetWeight P.cardWeight (P.partitionGraph.edgeSide X Y) :=
        (tree_weightedDistSum_lt_iff_subsetWeight_lt hTbar P.cardWeight hXY).mp hlt_P
      obtain ⟨-, x, hx, y, hy, hxy⟩ := P.partitionGraph_adj_iff.mp hXY
      have hSX := subsetWeight_cardWeight_edgeSide_eq_card hT P hXY hx hy hxy
      have hSY := subsetWeight_cardWeight_edgeSide_eq_card hT P hXY.symm hy hx hxy.symm
      rw [hSX, hSY] at hwt_lt
      have hwt_one : ∀ S : Finset V, subsetWeight (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) := by
        intro S
        simp [subsetWeight]
      have hlt_xy : weightedDistSum T (fun _ ↦ (1 : ℝ)) x <
          weightedDistSum T (fun _ ↦ (1 : ℝ)) y := by
        rw [tree_weightedDistSum_lt_iff_subsetWeight_lt hT (fun _ ↦ 1) hxy, hwt_one, hwt_one]
        exact hwt_lt
      have hv_in_yx : v ∈ T.edgeSide y x :=
        (mem_edgeSide_iff_proj_mem_edgeSide hT P hXY.symm hy hx hxy.symm v).mpr hv_in_YX
      have hlt_xv := tree_weightedDistSum_lt_of_mem_edgeSide hT hunit_pos hxy hlt_xy v hv_in_yx
      intro hv_med
      rw [← weightedMedian_const_one_eq_graphMedian] at hv_med
      have hle_vx := hv_med x
      linarith
    obtain ⟨m, hm⟩ := graphMedian_nonempty T
    refine ⟨m, ?_, hm⟩
    by_contra hm_not
    exact hnot_med_outside m hm_not hm
  · -- Case 2: the weighted median of `T(P)` is an adjacent pair `{M₁, M₂}`.
    have hM₁_mem : M₁ ∈ weightedMedian P.partitionGraph P.cardWeight := by rw [hmed]; simp
    have hM₂_mem : M₂ ∈ weightedMedian P.partitionGraph P.cardWeight := by rw [hmed]; simp
    have hds_eq : weightedDistSum P.partitionGraph P.cardWeight M₁ =
        weightedDistSum P.partitionGraph P.cardWeight M₂ :=
      le_antisymm (hM₁_mem M₂) (hM₂_mem M₁)
    have hcut := tree_weightedDistSum_add_edgeSide hTbar P.cardWeight hM_adj
    have hwt_eq : subsetWeight P.cardWeight (P.partitionGraph.edgeSide M₁ M₂) =
        subsetWeight P.cardWeight (P.partitionGraph.edgeSide M₂ M₁) := by
      linarith
    obtain ⟨-, x₁, hx₁, x₂, hx₂, hx₁x₂⟩ := P.partitionGraph_adj_iff.mp hM_adj
    have hS1 := subsetWeight_cardWeight_edgeSide_eq_card hT P hM_adj hx₁ hx₂ hx₁x₂
    have hS2 := subsetWeight_cardWeight_edgeSide_eq_card hT P hM_adj.symm hx₂ hx₁ hx₁x₂.symm
    have hcard_eq : ((T.edgeSide x₁ x₂).card : ℝ) = ((T.edgeSide x₂ x₁).card : ℝ) := by
      linarith
    have hwt_one : ∀ S : Finset V, subsetWeight (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) := by
      intro S
      simp [subsetWeight]
    have hcut_T := tree_weightedDistSum_add_edgeSide hT (fun _ ↦ (1 : ℝ)) hx₁x₂
    rw [hwt_one, hwt_one] at hcut_T
    have hds_T_eq : weightedDistSum T (fun _ ↦ (1 : ℝ)) x₁ =
        weightedDistSum T (fun _ ↦ (1 : ℝ)) x₂ := by
      linarith
    have hmed_T : graphMedian T = {x₁, x₂} := by
      rw [← weightedMedian_const_one_eq_graphMedian]
      exact tree_weightedMedian_eq_pair_of_weightedDistSum_eq hT hunit_pos hx₁x₂ hds_T_eq
    rw [hmed, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl
    · exact ⟨x₁, hx₁, by rw [hmed_T]; simp⟩
    · exact ⟨x₂, hx₂, by rw [hmed_T]; simp⟩

end MedianPreservation

/-! ### Section 7.3: Counterexample for Unweighted Outward-Contraction Medians -/

section UnweightedMedianCounterexample

/-- Computable adjacency relation for the `9`-vertex tree (`0-1, 1-{2,3,4}, 2-{5,6,7,8}`). -/
private def nonMedianTreeAdj (a b : Fin 9) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 1 && b == 2) || (a == 2 && b == 1) ||
  (a == 1 && b == 3) || (a == 3 && b == 1) ||
  (a == 1 && b == 4) || (a == 4 && b == 1) ||
  (a == 2 && b == 5) || (a == 5 && b == 2) ||
  (a == 2 && b == 6) || (a == 6 && b == 2) ||
  (a == 2 && b == 7) || (a == 7 && b == 2) ||
  (a == 2 && b == 8) || (a == 8 && b == 2)

/-- The concrete `9`-vertex tree witnessing Section 7, line 918. -/
private def nonMedianTree : SimpleGraph (Fin 9) where
  Adj a b := nonMedianTreeAdj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecNonMedianTreeAdj : DecidableRel nonMedianTree.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (nonMedianTreeAdj a b = true))

/-- Exact pairwise distance table for `nonMedianTree`. -/
private def nonMedianTreeDist (a b : Fin 9) : ℕ :=
  let row : Fin 9 → Fin 9 → ℕ :=
    ![ ![0, 1, 2, 2, 2, 3, 3, 3, 3],
       ![1, 0, 1, 1, 1, 2, 2, 2, 2],
       ![2, 1, 0, 2, 2, 1, 1, 1, 1],
       ![2, 1, 2, 0, 2, 3, 3, 3, 3],
       ![2, 1, 2, 2, 0, 3, 3, 3, 3],
       ![3, 2, 1, 3, 3, 0, 2, 2, 2],
       ![3, 2, 1, 3, 3, 2, 0, 2, 2],
       ![3, 2, 1, 3, 3, 2, 2, 0, 2],
       ![3, 2, 1, 3, 3, 2, 2, 2, 0] ]
  row a b

private theorem nonMedianTree_connected : nonMedianTree.Connected := by
  have h01 : nonMedianTree.Adj 0 1 := rfl
  have h12 : nonMedianTree.Adj 1 2 := rfl
  have h13 : nonMedianTree.Adj 1 3 := rfl
  have h14 : nonMedianTree.Adj 1 4 := rfl
  have h25 : nonMedianTree.Adj 2 5 := rfl
  have h26 : nonMedianTree.Adj 2 6 := rfl
  have h27 : nonMedianTree.Adj 2 7 := rfl
  have h28 : nonMedianTree.Adj 2 8 := rfl
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have h1 : ∀ z : Fin 9, nonMedianTree.Reachable 1 z := fun z ↦ by
    fin_cases z
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact h12.reachable
    · exact h13.reachable
    · exact h14.reachable
    · exact h12.reachable.trans h25.reachable
    · exact h12.reachable.trans h26.reachable
    · exact h12.reachable.trans h27.reachable
    · exact h12.reachable.trans h28.reachable
  exact (h1 x).symm.trans (h1 y)

private theorem nonMedianTree_isTree : nonMedianTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨nonMedianTree_connected, ?_⟩
  have hfin : nonMedianTree.edgeFinset.card = 8 := by decide
  have hcard : Nat.card nonMedianTree.edgeSet = 8 := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    simpa [SimpleGraph.edgeFinset] using hfin
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem nonMedianTree_dist_eq (a b : Fin 9) :
    nonMedianTree.dist a b = nonMedianTreeDist a b := by
  apply le_antisymm
  · have hle3 : ∀ x y : Fin 9, nonMedianTreeDist x y ≤ 3 := by decide
    have h0 : ∀ x y : Fin 9, nonMedianTreeDist x y = 0 → x = y := by decide
    have h1 : ∀ x y : Fin 9, nonMedianTreeDist x y = 1 → nonMedianTreeAdj x y = true := by decide
    have h2 : ∀ x y : Fin 9, nonMedianTreeDist x y = 2 →
        ∃ m : Fin 9, nonMedianTreeAdj x m = true ∧ nonMedianTreeAdj m y = true := by decide
    have h3 : ∀ x y : Fin 9, nonMedianTreeDist x y = 3 →
        ∃ m₁ m₂ : Fin 9, nonMedianTreeAdj x m₁ = true ∧ nonMedianTreeAdj m₁ m₂ = true ∧
          nonMedianTreeAdj m₂ y = true := by decide
    have hbound := hle3 a b
    have hcases : nonMedianTreeDist a b = 0 ∨ nonMedianTreeDist a b = 1 ∨
        nonMedianTreeDist a b = 2 ∨ nonMedianTreeDist a b = 3 := by omega
    rcases hcases with hc | hc | hc | hc
    · rw [hc, h0 a b hc, SimpleGraph.dist_self]
    · rw [hc]
      have hadj : nonMedianTree.Adj a b := h1 a b hc
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
    · rw [hc]
      obtain ⟨m, hm1, hm2⟩ := h2 a b hc
      have h1' : nonMedianTree.Adj a m := hm1
      have h2' : nonMedianTree.Adj m b := hm2
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h1' (SimpleGraph.Walk.cons h2' .nil))
    · rw [hc]
      obtain ⟨m₁, m₂, hm1, hm2, hm3⟩ := h3 a b hc
      have h1' : nonMedianTree.Adj a m₁ := hm1
      have h2' : nonMedianTree.Adj m₁ m₂ := hm2
      have h3' : nonMedianTree.Adj m₂ b := hm3
      exact SimpleGraph.dist_le
        (SimpleGraph.Walk.cons h1' (SimpleGraph.Walk.cons h2' (SimpleGraph.Walk.cons h3' .nil)))
  · obtain ⟨w, hw⟩ := nonMedianTree_connected.exists_walk_length_eq_dist a b
    rw [← hw]
    suffices h : ∀ {x y : Fin 9} (p : nonMedianTree.Walk x y), nonMedianTreeDist x y ≤ p.length from
      h w
    have hstep : ∀ u v z : Fin 9, nonMedianTreeAdj u v = true →
        nonMedianTreeDist u z ≤ nonMedianTreeDist v z + 1 := by decide
    have hdiag : ∀ u : Fin 9, nonMedianTreeDist u u = 0 := by decide
    intro x y p
    induction p with
    | nil =>
      rename_i u
      rw [hdiag u]
      omega
    | cons hadj rest ih =>
      rename_i u v z
      have h1 := hstep u v z hadj
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- **Section 7 Counterexample** (line 918, Figure 5): outward-contraction does not always preserve
the unweighted median of a tree. On the `9`-vertex tree `0-1, 1-{2,3,4}, 2-{5,6,7,8}` rooted at
`0`, the unweighted median of `T` is `{2}`, whereas the outward-contraction quotient tree `Q` is a
`4`-vertex star centered at `{0, 1}` whose unweighted median is `{{0, 1}}`, completely disjoint from
the median of `T`. -/
theorem outwardContraction_not_preserve_unweighted_median :
    ∃ (T : SimpleGraph (Fin 9)) (hT : T.IsTree) (r : Fin 9),
      ∀ [Fintype (Quotient (outwardContractionPartition hT r).toSetoid)],
        Disjoint (graphMedian T)
          ((outwardContractionPartition hT r).proj ⁻¹'
            graphMedian (outwardContractionPartition hT r).partitionGraph) := by
  refine ⟨nonMedianTree, nonMedianTree_isTree, 0, ?_⟩
  intro instFin
  let T := nonMedianTree
  have hT : T.IsTree := nonMedianTree_isTree
  have hdist_eq : ∀ a b : Fin 9, T.dist a b = nonMedianTreeDist a b := nonMedianTree_dist_eq
  have hds_T : ∀ v : Fin 9, distanceSum T v = ∑ u : Fin 9, nonMedianTreeDist v u := by
    intro v
    rw [distanceSum_eq_sum]
    exact Finset.sum_congr rfl fun u _ ↦ hdist_eq v u
  have hstrict_T : ∀ v : Fin 9, v ≠ 2 →
      ∑ u : Fin 9, nonMedianTreeDist 2 u < ∑ u : Fin 9, nonMedianTreeDist v u := by decide
  have hmed_T : graphMedian T = {2} := by
    ext v
    rw [mem_graphMedian_iff, Set.mem_singleton_iff]
    constructor
    · intro hv
      by_contra hne
      have hle := hv 2
      have hlt := hstrict_T v hne
      rw [hds_T v, hds_T 2] at hle
      omega
    · rintro rfl u
      rw [hds_T 2, hds_T u]
      by_cases hu : u = 2
      · rw [hu]
      · exact (hstrict_T u hu).le
  let P := outwardContractionPartition hT 0
  let Q := P.partitionGraph
  have hQ : Q.IsTree := P.isTree_partitionGraph hT
  have h01 : T.Adj 0 1 := rfl
  have hp10 : P.proj 1 = P.proj 0 := by
    rw [outwardContraction_proj_eq_iff]
    have h1 : outwardRep hT 0 1 = hT.treeParent 0 1 :=
      outwardRep_of_not_even hT (by rw [treeLevel_eq, hdist_eq]; decide)
    have h0 : outwardRep hT 0 0 = 0 :=
      outwardRep_of_even hT ⟨0, by rw [treeLevel_eq, hdist_eq]; rfl⟩
    rw [h1, h0]
    exact hT.isAncestor_treeParent_of_isChild
      (hT.isChild_iff_adj_and_dist_eq.mpr ⟨h01, by rw [hdist_eq, hdist_eq]; decide⟩)
  have hp_child2 : ∀ v : Fin 9, v ∈ ({5, 6, 7, 8} : Finset (Fin 9)) → P.proj v = P.proj 2 := by
    intro v hv
    have hadj2v : T.Adj 2 v := by fin_cases v <;> simp_all [T, nonMedianTree, nonMedianTreeAdj]
    have hdist2v : T.dist 0 v = 3 := by
      rw [hdist_eq]
      fin_cases v <;> simp_all [nonMedianTreeDist]
    rw [outwardContraction_proj_eq_iff]
    have hv_rep : outwardRep hT 0 v = hT.treeParent 0 v :=
      outwardRep_of_not_even hT (by rw [treeLevel_eq, hdist2v]; decide)
    have h2_rep : outwardRep hT 0 2 = 2 :=
      outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩
    rw [hv_rep, h2_rep]
    exact hT.isAncestor_treeParent_of_isChild
      (hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj2v, by rw [hdist2v, hdist_eq]; decide⟩)
  have hQ_dist0 : ∀ v : Fin 9, Q.dist (P.proj 0) (P.proj v) = T.dist 0 v / 2 :=
    fun v ↦ outwardContraction_dist_root hT 0 v
  have hne_02 : P.proj 0 ≠ P.proj 2 := by
    intro h
    have h0 := congrArg (Q.dist (P.proj 0)) h
    rw [SimpleGraph.dist_self, hQ_dist0 2, hdist_eq] at h0
    simp [nonMedianTreeDist] at h0
  have hne_03 : P.proj 0 ≠ P.proj 3 := by
    intro h
    have h0 := congrArg (Q.dist (P.proj 0)) h
    rw [SimpleGraph.dist_self, hQ_dist0 3, hdist_eq] at h0
    simp [nonMedianTreeDist] at h0
  have hne_04 : P.proj 0 ≠ P.proj 4 := by
    intro h
    have h0 := congrArg (Q.dist (P.proj 0)) h
    rw [SimpleGraph.dist_self, hQ_dist0 4, hdist_eq] at h0
    simp [nonMedianTreeDist] at h0
  have hne_23 : P.proj 2 ≠ P.proj 3 := by
    intro h
    have hrep := (outwardContraction_proj_eq_iff hT 0 2 3).mp h
    rw [outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩,
      outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩] at hrep
    exact absurd hrep (by decide)
  have hne_24 : P.proj 2 ≠ P.proj 4 := by
    intro h
    have hrep := (outwardContraction_proj_eq_iff hT 0 2 4).mp h
    rw [outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩,
      outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩] at hrep
    exact absurd hrep (by decide)
  have hne_34 : P.proj 3 ≠ P.proj 4 := by
    intro h
    have hrep := (outwardContraction_proj_eq_iff hT 0 3 4).mp h
    rw [outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩,
      outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩] at hrep
    exact absurd hrep (by decide)
  have hd_A2 : Q.dist (P.proj 0) (P.proj 2) = 1 := by
    rw [hQ_dist0 2, hdist_eq]; rfl
  have hd_A3 : Q.dist (P.proj 0) (P.proj 3) = 1 := by
    rw [hQ_dist0 3, hdist_eq]; rfl
  have hd_A4 : Q.dist (P.proj 0) (P.proj 4) = 1 := by
    rw [hQ_dist0 4, hdist_eq]; rfl
  have hQ_adj_23 : ¬ Q.Adj (P.proj 2) (P.proj 3) := by
    intro hadj
    have hdiff := outwardContraction_adj_dist_diff hT 0 hadj
    rw [outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩,
      outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩,
      hdist_eq, hdist_eq] at hdiff
    simp [nonMedianTreeDist] at hdiff
  have hQ_adj_24 : ¬ Q.Adj (P.proj 2) (P.proj 4) := by
    intro hadj
    have hdiff := outwardContraction_adj_dist_diff hT 0 hadj
    rw [outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩,
      outwardRep_of_even hT ⟨1, by rw [treeLevel_eq, hdist_eq]; rfl⟩,
      hdist_eq, hdist_eq] at hdiff
    simp [nonMedianTreeDist] at hdiff
  have hd_23_ge : 2 ≤ Q.dist (P.proj 2) (P.proj 3) := by
    have hpos : 0 < Q.dist (P.proj 2) (P.proj 3) := hQ.connected.pos_dist_of_ne hne_23
    have hne1 : Q.dist (P.proj 2) (P.proj 3) ≠ 1 :=
      fun h ↦ hQ_adj_23 (SimpleGraph.dist_eq_one_iff_adj.mp h)
    omega
  have hd_24_ge : 2 ≤ Q.dist (P.proj 2) (P.proj 4) := by
    have hpos : 0 < Q.dist (P.proj 2) (P.proj 4) := hQ.connected.pos_dist_of_ne hne_24
    have hne1 : Q.dist (P.proj 2) (P.proj 4) ≠ 1 :=
      fun h ↦ hQ_adj_24 (SimpleGraph.dist_eq_one_iff_adj.mp h)
    omega
  classical
  change Disjoint (graphMedian T) (P.proj ⁻¹' graphMedian Q)
  rw [hmed_T, Set.disjoint_singleton_left, Set.mem_preimage, mem_graphMedian_iff]
  intro hmin
  have hle : distanceSum Q (P.proj 2) ≤ distanceSum Q (P.proj 0) := hmin (P.proj 0)
  have huniv_Q : (Finset.univ : Finset (Quotient P.toSetoid)) =
      {P.proj 0, P.proj 2, P.proj 3, P.proj 4} := by
    ext X
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨v, rfl⟩ := P.proj_surjective X
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inl hp10
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl (hp_child2 5 (by decide)))
    · exact Or.inr (Or.inl (hp_child2 6 (by decide)))
    · exact Or.inr (Or.inl (hp_child2 7 (by decide)))
    · exact Or.inr (Or.inl (hp_child2 8 (by decide)))
  have hds_A : distanceSum Q (P.proj 0) = 3 := by
    rw [distanceSum_eq_sum, huniv_Q]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne_02, hne_03, hne_04, hne_23, hne_24, hne_34, or_self, not_false_eq_true,
      SimpleGraph.dist_self, hd_A2, hd_A3, hd_A4]
    rfl
  have hds_B : 5 ≤ distanceSum Q (P.proj 2) := by
    rw [distanceSum_eq_sum, huniv_Q]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne_02, hne_03, hne_04, hne_23, hne_24, hne_34, or_self, not_false_eq_true,
      SimpleGraph.dist_self]
    have hc : Q.dist (P.proj 2) (P.proj 0) = Q.dist (P.proj 0) (P.proj 2) := SimpleGraph.dist_comm
    omega
  omega

end UnweightedMedianCounterexample

end Papers.arxiv_2111_13238
