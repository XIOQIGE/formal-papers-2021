module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Core Definitions and Tree Utilities for `arXiv:2111.05780`

This module provides shared definitions and foundational graph/tree lemmas used across the
formalization of Biniaz, Maheshwari, and Smid, *Approximating bottleneck spanning trees on
partitioned tuples of points* (`arXiv:2111.05780`):

* `bottleneck`: the bottleneck $\lambda(T)$ of a finite graph in a pseudometric space, together
  with triangle-inequality bounds along tree paths.
* MST-to-BST and MST cut-property lemmas (`mst_cut_weight_le`, `mst_bottleneck_le_of_connected`,
  `mst_induce_edgeSide_isMST`, `exists_longest_edge_of_isTree`), built on `SimpleGraph.IsMST` and
  `SimpleGraph.edgeSide`.
* `isTree_parentGraph_of_rank_lt`: general parent-pointer tree constructor for strictly decreasing
  rank functions.
* Rooted tree depth, children, subtrees, and subtree deletion lemmas.
* Feasible solution structures (`DBSTSolution`, `GBSTSolution`, `PBSTSolution`) and their
  bottlenecks for the $k$-DBST, $k$-GBST, and $k$-PBST problems.
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Bottleneck of graphs in a pseudometric space -/

/-- Nonnegative symmetric distance on unordered pairs `Sym2 V`. -/
noncomputable def edgeNNDist {V : Type*} [PseudoMetricSpace V] : Sym2 V → NNReal :=
  Sym2.lift ⟨nndist, nndist_comm⟩

/-- Real symmetric distance on unordered pairs `Sym2 V`. -/
noncomputable def edgeDist {V : Type*} [PseudoMetricSpace V] : Sym2 V → ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩

@[simp]
theorem edgeNNDist_mk {V : Type*} [PseudoMetricSpace V] (u v : V) :
    edgeNNDist s(u, v) = nndist u v := by
  unfold edgeNNDist
  rfl

@[simp]
theorem edgeDist_mk {V : Type*} [PseudoMetricSpace V] (u v : V) :
    edgeDist s(u, v) = dist u v := by
  unfold edgeDist
  rfl

/-- Nonnegative bottleneck `λ(G)` of a finite graph `G` in a pseudometric space (`0` if `G` has
no edges). -/
noncomputable def bottleneckNN {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (G : SimpleGraph V) : NNReal := by
  classical
  exact G.edgeFinset.sup edgeNNDist

/-- Real-valued bottleneck `λ(G)` of a finite graph `G` in a pseudometric space: the largest edge
length of `G`, or `0` when `G` has no edges. -/
noncomputable def bottleneck {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (G : SimpleGraph V) : ℝ :=
  (bottleneckNN G : ℝ)

theorem bottleneck_nonneg {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (G : SimpleGraph V) : 0 ≤ bottleneck G :=
  NNReal.coe_nonneg _

theorem dist_le_bottleneck {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : dist u v ≤ bottleneck G := by
  classical
  have hmem : s(u, v) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact h
  have hle : edgeNNDist s(u, v) ≤ G.edgeFinset.sup edgeNNDist := Finset.le_sup hmem
  exact_mod_cast hle

theorem bottleneck_le_iff {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {G : SimpleGraph V} {B : ℝ} (hB : 0 ≤ B) :
    bottleneck G ≤ B ↔ ∀ u v, G.Adj u v → dist u v ≤ B := by
  classical
  constructor
  · intro h u v huv
    exact (dist_le_bottleneck huv).trans h
  · intro h
    lift B to NNReal using hB
    rw [bottleneck, NNReal.coe_le_coe]
    change G.edgeFinset.sup edgeNNDist ≤ B
    rw [Finset.sup_le_iff]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact_mod_cast h u v he

@[gcongr]
theorem bottleneck_mono {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) : bottleneck G₁ ≤ bottleneck G₂ := by
  rw [bottleneck_le_iff (bottleneck_nonneg G₂)]
  intro u v huv
  exact dist_le_bottleneck (hle huv)

@[simp]
theorem bottleneck_bot {V : Type*} [Fintype V] [PseudoMetricSpace V] :
    bottleneck (⊥ : SimpleGraph V) = 0 := by
  apply le_antisymm _ (bottleneck_nonneg _)
  rw [bottleneck_le_iff le_rfl]
  intro _ _ h
  exact False.elim h

/-- Bottleneck of an induced subgraph is at most the bottleneck of the ambient graph. -/
theorem bottleneck_induce_le {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (G : SimpleGraph V) (S : Finset V) :
    bottleneck (G.induce (S : Set V)) ≤ bottleneck G := by
  rw [bottleneck_le_iff (bottleneck_nonneg G)]
  intro u v huv
  exact dist_le_bottleneck (G := G) (u := u.1) (v := v.1) huv

/-- Triangle inequality along a walk: endpoints of a walk `p` in `G` lie at distance at most
`p.length * bottleneck G`. -/
theorem dist_le_length_mul_bottleneck {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    dist u v ≤ (p.length : ℝ) * bottleneck G := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc dist a c ≤ dist a b + dist b c := dist_triangle a b c
      _ ≤ bottleneck G + (q.length : ℝ) * bottleneck G :=
        add_le_add (dist_le_bottleneck hab) ih
      _ = (q.length : ℝ) * bottleneck G + bottleneck G := add_comm _ _

/-- Endpoints at graph distance at most `c` in `G` lie at metric distance at most
`c * bottleneck G`. -/
theorem dist_le_mul_bottleneck_of_edist_le {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {G : SimpleGraph V} {u v : V} {c : ℕ} (h : G.edist u v ≤ c) :
    dist u v ≤ (c : ℝ) * bottleneck G := by
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top c) h)
  have hlen : p.length ≤ c := by
    rw [← hp] at h
    exact_mod_cast h
  calc dist u v ≤ (p.length : ℝ) * bottleneck G := dist_le_length_mul_bottleneck p
    _ ≤ (c : ℝ) * bottleneck G :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (bottleneck_nonneg G)

/-- Endpoints at graph distance at most `c` in a connected graph `G` satisfy
`dist u v ≤ c * bottleneck G`. -/
theorem dist_le_mul_bottleneck_of_dist_le {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {G : SimpleGraph V} (hconn : G.Connected) {u v : V} {c : ℕ} (h : G.dist u v ≤ c) :
    dist u v ≤ (c : ℝ) * bottleneck G := by
  apply dist_le_mul_bottleneck_of_edist_le
  rw [← (hconn u v).coe_dist_eq_edist]
  exact_mod_cast h

/-- If every edge of `T'` on a subset `S ⊆ V` has graph distance at most `c` in a connected graph
`G`, then `bottleneck T' ≤ c * bottleneck G`. -/
theorem bottleneck_le_mul_of_forall_dist_le {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} {T' : SimpleGraph S} {c : ℕ}
    (hdist : ∀ u v : S, T'.Adj u v → G.dist u.1 v.1 ≤ c) :
    bottleneck T' ≤ (c : ℝ) * bottleneck G := by
  rw [bottleneck_le_iff (mul_nonneg (Nat.cast_nonneg c) (bottleneck_nonneg G))]
  intro u v huv
  exact dist_le_mul_bottleneck_of_dist_le hconn (hdist u v huv)

/-! ### MST cut property and bottleneck optimality -/

/-- Every nonempty finite pseudometric space admits a minimum spanning tree of the complete
graph. -/
theorem exists_mst_complete (V : Type*) [Finite V] [Nonempty V] [PseudoMetricSpace V] :
    ∃ T : SimpleGraph V, SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T := by
  have := Fintype.ofFinite V
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  exact SimpleGraph.exists_isMST hconn edgeDist

/-- **MST cut property**: if `T` is a minimum spanning tree of `(⊤, edgeDist)` and `T.Adj u v`,
then every pair `(x, y)` crossing the cut `(edgeSide T u v, (edgeSide T u v)ᶜ)` has distance at
least `dist u v`. -/
theorem mst_cut_weight_le {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T)
    {u v x y : V} (huv : T.Adj u v)
    (hx : x ∈ SimpleGraph.edgeSide T u v) (hy : y ∉ SimpleGraph.edgeSide T u v) :
    dist u v ≤ dist x y := by
  classical
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  by_cases hTxy : T.Adj x y
  · have hEq : s(x, y) = s(u, v) := by
      by_contra hne
      have hadj' : (T.deleteEdges {s(u, v)}).Adj x y := by
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hTxy, hne⟩
      have hy' : y ∈ SimpleGraph.edgeSide T u v :=
        SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hx).trans hadj'.reachable)
      exact hy hy'
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_rfl
    · rw [dist_comm]
  · have hT := hMST.1.2
    let T' : SimpleGraph V := (T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge x y
    have huv_mem : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    have hxy_nmem : s(x, y) ∉ T.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact hTxy
    have hxy_nmem_del : s(x, y) ∉ T.edgeFinset.erase s(u, v) :=
      fun h => hxy_nmem (Finset.mem_of_mem_erase h)
    have hEdgeSet : T'.edgeFinset = insert s(x, y) (T.edgeFinset.erase s(u, v)) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [T', SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
          SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.edge_adj,
          Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (⟨hab, hne⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
          · exact Or.inr ⟨hne, hab⟩
          · exact Or.inl rfl
          · exact Or.inl Sym2.eq_swap
        · rintro (hEq | ⟨hne, hab⟩)
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
            · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxy.symm⟩
          · exact Or.inl ⟨hab, hne⟩
    have hT'_conn : T'.Connected := by
      have : Nonempty V := ⟨u⟩
      refine ⟨fun a b => ?_⟩
      have hreach_del : ∀ z, (T.deleteEdges {s(u, v)}).Reachable u z ∨
          (T.deleteEdges {s(u, v)}).Reachable v z := by
        intro z
        by_cases hz : z ∈ SimpleGraph.edgeSide T u v
        · exact Or.inl (SimpleGraph.mem_edgeSide.mp hz)
        · have hz' := (SimpleGraph.mem_edgeSide_swap hT huv z).mpr hz
          rw [SimpleGraph.mem_edgeSide, Sym2.eq_swap] at hz'
          exact Or.inr hz'
      have hsub : T.deleteEdges {s(u, v)} ≤ T' := le_sup_left
      have huv_T' : T'.Reachable u v := by
        have hux : T'.Reachable u x := (SimpleGraph.mem_edgeSide.mp hx).mono hsub
        have hxy' : T'.Adj x y :=
          Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩)
        have hvy : (T.deleteEdges {s(u, v)}).Reachable v y := by
          have hy' := (SimpleGraph.mem_edgeSide_swap hT huv y).mpr hy
          rw [SimpleGraph.mem_edgeSide, Sym2.eq_swap] at hy'
          exact hy'
        exact (hux.trans hxy'.reachable).trans (hvy.symm.mono hsub)
      have hreach_u : ∀ z, T'.Reachable u z := fun z =>
        (hreach_del z).elim (fun h => h.mono hsub) (fun h => huv_T'.trans (h.mono hsub))
      exact (hreach_u a).symm.trans (hreach_u b)
    have hT'_tree : T'.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hT'_conn, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        hEdgeSet, Finset.card_insert_of_notMem hxy_nmem_del,
        Finset.card_erase_add_one huv_mem]
      exact hT.card_edgeFinset
    have hle := hMST.2 T' ⟨le_top, hT'_tree⟩
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
      at hle
    rw [hEdgeSet, Finset.sum_insert hxy_nmem_del, ← Finset.add_sum_erase _ _ huv_mem] at hle
    simp only [edgeDist_mk] at hle
    linarith

/-- If a graph `H` on `V` connects vertices on opposite sides of a tree edge `uv` of an MST `T`,
then `dist u v ≤ bottleneck H`. -/
theorem mst_edge_le_bottleneck_of_crosses {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T)
    {u v : V} (huv : T.Adj u v) {H : SimpleGraph V} {a b : V}
    (ha : a ∈ SimpleGraph.edgeSide T u v) (hb : b ∉ SimpleGraph.edgeSide T u v)
    (hreach : H.Reachable a b) : dist u v ≤ bottleneck H := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact absurd ha hb
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ SimpleGraph.edgeSide T u v
    · exact ih hy hb
    · exact (mst_cut_weight_le hMST huv ha hy).trans (dist_le_bottleneck hxy)

/-- Every minimum spanning tree of `(⊤, edgeDist)` is also a bottleneck spanning tree: its
bottleneck is at most that of any connected spanning graph. -/
theorem mst_bottleneck_le_of_connected {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T)
    {H : SimpleGraph V} (hH : H.Connected) : bottleneck T ≤ bottleneck H := by
  rw [bottleneck_le_iff (bottleneck_nonneg H)]
  intro u v huv
  exact mst_edge_le_bottleneck_of_crosses hMST huv
    (SimpleGraph.mem_edgeSide_self u v)
    (SimpleGraph.notMem_edgeSide_of_isAcyclic hMST.1.2.isAcyclic huv)
    (hH u v)

/-- Every finite tree on at least two vertices has an edge achieving its bottleneck. -/
theorem exists_longest_edge_of_isTree {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, T.Adj u v ∧ dist u v = bottleneck T := by
  classical
  have hne : T.edgeFinset.Nonempty := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hT.connected a b
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ c _ hac _ => exact ⟨s(a, c), SimpleGraph.mem_edgeFinset.mpr hac⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup T.edgeFinset hne edgeNNDist
  induction e using Sym2.ind with
  | _ u v =>
    refine ⟨u, v, SimpleGraph.mem_edgeFinset.mp he, ?_⟩
    rw [bottleneck, bottleneckNN]
    have h1 : (edgeNNDist s(u, v) : ℝ) = ((T.edgeFinset.sup edgeNNDist : NNReal) : ℝ) := by
      congr 1
      exact hmax.symm
    simpa [edgeNNDist_mk] using h1

/-- Induced subgraph of a tree `T` on one side `edgeSide T u v` of an edge `uv` is a tree. -/
theorem isTree_induce_edgeSide {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (_huv : T.Adj u v) :
    (T.induce (SimpleGraph.edgeSide T u v : Set V)).IsTree := by
  have hstep : ∀ {a b : V} (p : (T.deleteEdges {s(u, v)}).Walk a b)
      (ha : a ∈ SimpleGraph.edgeSide T u v),
      (T.induce (SimpleGraph.edgeSide T u v : Set V)).Reachable ⟨a, ha⟩
        ⟨b, SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp ha).trans p.reachable)⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy q ih =>
      intro hx
      have hy : y ∈ SimpleGraph.edgeSide T u v :=
        SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hx).trans hxy.reachable)
      have hadj : (T.induce (SimpleGraph.edgeSide T u v : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy.1
      exact hadj.reachable.trans (ih hy)
  have : Nonempty (SimpleGraph.edgeSide T u v : Set V) :=
    ⟨⟨u, SimpleGraph.mem_edgeSide_self u v⟩⟩
  refine ⟨⟨fun a b => ?_⟩, hT.isAcyclic.induce _⟩
  obtain ⟨pa⟩ := SimpleGraph.mem_edgeSide.mp a.2
  obtain ⟨pb⟩ := SimpleGraph.mem_edgeSide.mp b.2
  exact (hstep pa (SimpleGraph.mem_edgeSide_self u v)).symm.trans
    (hstep pb (SimpleGraph.mem_edgeSide_self u v))

/-- Deleting an edge `uv` from an MST `T` of `(⊤, edgeDist)` leaves an MST on `edgeSide T u v`. -/
theorem mst_induce_edgeSide_isMST {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T)
    {u v : V} (huv : T.Adj u v) :
    SimpleGraph.IsMST (⊤ : SimpleGraph (SimpleGraph.edgeSide T u v)) edgeDist
      (T.induce (SimpleGraph.edgeSide T u v : Set V)) := by
  classical
  set S : Finset V := SimpleGraph.edgeSide T u v
  have hT := hMST.1.2
  have huS : u ∈ S := SimpleGraph.mem_edgeSide_self u v
  have hvS : v ∉ S := SimpleGraph.notMem_edgeSide_of_isAcyclic hT.isAcyclic huv
  have hS_tree : (T.induce (S : Set V)).IsTree := isTree_induce_edgeSide hT huv
  have hSc_eq : SimpleGraph.edgeSide T v u = Sᶜ := SimpleGraph.edgeSide_swap hT huv
  have hSc_tree : (T.induce ((Sᶜ : Finset V) : Set V)).IsTree := by
    have h := isTree_induce_edgeSide hT huv.symm
    rwa [hSc_eq] at h
  refine ⟨⟨le_top, hS_tree⟩, fun T' hT' => ?_⟩
  let G : SimpleGraph V :=
    SimpleGraph.fromRel fun a b =>
      (∃ (ha : a ∈ S) (hb : b ∈ S), T'.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
      (a ∉ S ∧ b ∉ S ∧ T.Adj a b) ∨
      (a = u ∧ b = v)
  have hG_adj : ∀ a b : V, G.Adj a b ↔
      (∃ (ha : a ∈ S) (hb : b ∈ S), T'.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
      (a ∉ S ∧ b ∉ S ∧ T.Adj a b) ∨
      (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨rfl, rfl⟩) |
        (⟨hb, ha, h⟩ | ⟨hb, ha, h⟩ | ⟨rfl, rfl⟩)⟩
      · exact Or.inl ⟨ha, hb, h⟩
      · exact Or.inr (Or.inl ⟨ha, hb, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl ⟨ha, hb, h.symm⟩
      · exact Or.inr (Or.inl ⟨ha, hb, h.symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨fun hEq => h.ne (Subtype.ext hEq), Or.inl (Or.inl ⟨ha, hb, h⟩)⟩
      · exact ⟨h.ne, Or.inl (Or.inr (Or.inl ⟨ha, hb, h⟩))⟩
      · exact ⟨huv.ne, Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      · exact ⟨huv.ne', Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hG_conn : G.Connected := by
    have : Nonempty V := ⟨u⟩
    have hS_step : ∀ {a b : S}, T'.Walk a b → G.Reachable a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q ih =>
        exact ((hG_adj x.1 y.1).mpr (Or.inl ⟨x.2, y.2, hxy⟩)).reachable.trans ih
    have hSc_step : ∀ {a b : (Sᶜ : Finset V)},
        (T.induce ((Sᶜ : Finset V) : Set V)).Walk a b → G.Reachable a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q ih =>
        have hadj : G.Adj x.1 y.1 :=
          (hG_adj x.1 y.1).mpr
            (Or.inr (Or.inl ⟨Finset.mem_compl.mp x.2, Finset.mem_compl.mp y.2, hxy⟩))
        exact hadj.reachable.trans ih
    have huvG : G.Adj u v := (hG_adj u v).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hall : ∀ x : V, G.Reachable u x := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨p⟩ := hT'.2.connected ⟨u, huS⟩ ⟨x, hx⟩
        exact hS_step p
      · obtain ⟨p⟩ := hSc_tree.connected ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨x, Finset.mem_compl.mpr hx⟩
        exact huvG.reachable.trans (hSc_step p)
    exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
  let mapS : Sym2 S → Sym2 V := Sym2.map Subtype.val
  let mapSc : Sym2 (Sᶜ : Finset V) → Sym2 V := Sym2.map Subtype.val
  have hmapS_inj : Function.Injective mapS := Sym2.map.injective Subtype.val_injective
  have hmapSc_inj : Function.Injective mapSc := Sym2.map.injective Subtype.val_injective
  let E_T' : Finset (Sym2 V) := T'.edgeFinset.image mapS
  let E_TS : Finset (Sym2 V) := (T.induce (S : Set V)).edgeFinset.image mapS
  let E_TSc : Finset (Sym2 V) := (T.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.image mapSc
  have hdisj_S_Sc : ∀ (A : Finset (Sym2 S)), Disjoint (A.image mapS) E_TSc := by
    intro A
    rw [Finset.disjoint_left]
    intro e heA heSc
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp heA
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp heSc
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        change s(c.1, d.1) = s(a.1, b.1) at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.mem_compl.mp c.2 (h1 ▸ a.2)
        · exact Finset.mem_compl.mp c.2 (h1 ▸ b.2)
  have huv_nmem_S : ∀ (A : Finset (Sym2 S)), s(u, v) ∉ A.image mapS := by
    intro A h
    obtain ⟨e₁, _, heq⟩ := Finset.mem_image.mp h
    induction e₁ using Sym2.ind with
    | _ a b =>
      change s(a.1, b.1) = s(u, v) at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvS (h2 ▸ b.2)
      · exact hvS (h1 ▸ a.2)
  have huv_nmem_Sc : s(u, v) ∉ E_TSc := by
    intro h
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h
    induction e₂ using Sym2.ind with
    | _ c d =>
      change s(c.1, d.1) = s(u, v) at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.mem_compl.mp c.2 (h1 ▸ huS)
      · exact Finset.mem_compl.mp d.2 (h2 ▸ huS)
  have huv_nmem_ET' : s(u, v) ∉ E_T' ∪ E_TSc := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact huv_nmem_S _ h
    · exact huv_nmem_Sc h
  have huv_nmem_ETS : s(u, v) ∉ E_TS ∪ E_TSc := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact huv_nmem_S _ h
    · exact huv_nmem_Sc h
  have hG_edges : G.edgeFinset = insert s(u, v) (E_T' ∪ E_TSc) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, E_T', E_TSc, mapS, mapSc]
      rw [hG_adj]
      constructor
      · rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩)
        · exact Or.inr (Or.inr ⟨s(⟨a, Finset.mem_compl.mpr ha⟩, ⟨b, Finset.mem_compl.mpr hb⟩),
            h, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl Sym2.eq_swap
      · rintro (heq | ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · induction e₁ using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(a, b) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨x.2, y.2, he₁⟩
            · exact Or.inl ⟨y.2, x.2, he₁.symm⟩
        · induction e₂ using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(a, b) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨Finset.mem_compl.mp x.2, Finset.mem_compl.mp y.2, he₂⟩)
            · exact Or.inr (Or.inl ⟨Finset.mem_compl.mp y.2, Finset.mem_compl.mp x.2, he₂.symm⟩)
  have hT_edges : T.edgeFinset = insert s(u, v) (E_TS ∪ E_TSc) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, E_TS, E_TSc, mapS, mapSc]
      constructor
      · intro hab
        by_cases hEq : s(a, b) = s(u, v)
        · exact Or.inl hEq
        · have hadj' : (T.deleteEdges {s(u, v)}).Adj a b :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hab, hEq⟩
          by_cases ha : a ∈ S
          · have hb : b ∈ S :=
              SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp ha).trans hadj'.reachable)
            exact Or.inr (Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩)
          · have hb : b ∉ S := fun hb =>
              ha (SimpleGraph.mem_edgeSide.mpr
                ((SimpleGraph.mem_edgeSide.mp hb).trans hadj'.symm.reachable))
            exact Or.inr (Or.inr ⟨s(⟨a, Finset.mem_compl.mpr ha⟩, ⟨b, Finset.mem_compl.mpr hb⟩),
              hab, rfl⟩)
      · rintro (heq | ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        · induction e₁ using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(a, b) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he₁
            · exact he₁.symm
        · induction e₂ using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(a, b) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he₂
            · exact he₂.symm
  have hG_tree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hG_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      hG_edges, Finset.card_insert_of_notMem huv_nmem_ET',
      Finset.card_union_of_disjoint (hdisj_S_Sc _),
      Finset.card_image_of_injective _ hmapS_inj,
      Finset.card_image_of_injective _ hmapSc_inj]
    have h1 := hT'.2.card_edgeFinset
    have h2 := hSc_tree.card_edgeFinset
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
    have hSc_pos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hvS⟩
    have hsum : S.card + Sᶜ.card = Fintype.card V := by
      rw [Finset.card_compl]
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      omega
    have hcard_S : Fintype.card S = S.card := Fintype.card_coe S
    have hcard_Sc : Fintype.card ((Sᶜ : Finset V) : Set V) = Sᶜ.card := Fintype.card_coe Sᶜ
    omega
  have hle := hMST.2 G ⟨le_top, hG_tree⟩
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    at hle ⊢
  rw [hT_edges, hG_edges, Finset.sum_insert huv_nmem_ETS, Finset.sum_insert huv_nmem_ET',
    Finset.sum_union (hdisj_S_Sc _), Finset.sum_union (hdisj_S_Sc _)] at hle
  have hsum_eq : ∀ (H : SimpleGraph S) [Fintype H.edgeSet],
      ∑ e ∈ H.edgeFinset.image mapS, edgeDist e = ∑ e ∈ H.edgeFinset, edgeDist e := by
    intro H _
    rw [Finset.sum_image (fun x _ y _ h => hmapS_inj h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ x y => rfl
  rw [hsum_eq, hsum_eq] at hle
  linarith

/-! ### Parent-pointer trees and rooted tree utilities -/

/-- **Parent-pointer tree theorem**: if `p : V → V` fixes `r` and strictly decreases a natural
`rank` at every `v ≠ r`, then `SimpleGraph.parentGraph p` is a tree on `V`. -/
theorem isTree_parentGraph_of_rank_lt {V : Type*} [Finite V]
    (r : V) (p : V → V) (rank : V → ℕ)
    (hr : p r = r) (hlt : ∀ v, v ≠ r → rank (p v) < rank v) :
    (SimpleGraph.parentGraph p).IsTree := by
  have := Fintype.ofFinite V
  classical
  have hreach : ∀ v : V, (SimpleGraph.parentGraph p).Reachable v r := by
    suffices ∀ n v, rank v = n → (SimpleGraph.parentGraph p).Reachable v r from
      fun v => this (rank v) v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases hvr : v = r
      · rw [hvr]
      · have hne : v ≠ p v := fun h => by
          have := hlt v hvr
          rw [← h] at this
          exact lt_irrefl _ this
        have hadj : (SimpleGraph.parentGraph p).Adj v (p v) :=
          SimpleGraph.parentGraph_adj.mpr ⟨hne, Or.inl rfl⟩
        exact hadj.reachable.trans (ih (rank (p v)) (hv ▸ hlt v hvr) (p v) rfl)
  have hconn : (SimpleGraph.parentGraph p).Connected := by
    have : Nonempty V := ⟨r⟩
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  have hsub : (SimpleGraph.parentGraph p).edgeFinset ⊆
      (Finset.univ.erase r).image (fun v => s(v, p v)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.parentGraph_adj] at he
      rcases he.2 with rfl | rfl
      · have ha : a ≠ r := fun h => he.1 (by rw [h, hr])
        exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩
      · have hb : b ≠ r := fun h => he.1 (by rw [h, hr])
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, Sym2.eq_swap⟩
  have hle : (SimpleGraph.parentGraph p).edgeFinset.card ≤ Fintype.card V - 1 := by
    calc (SimpleGraph.parentGraph p).edgeFinset.card
        ≤ ((Finset.univ.erase r).image (fun v => s(v, p v))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase r).card := Finset.card_image_le
      _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hge ⊢
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- Depth of `v` in a tree `T` rooted at `r`: length of the unique path from `v` to `r`. -/
noncomputable def rootedDepth {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  (hT.pathTo r v).length

@[simp]
theorem rootedDepth_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    rootedDepth hT r r = 0 := by
  simp [rootedDepth]

theorem rootedDepth_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    rootedDepth hT r v = T.dist v r := by
  obtain ⟨p, hp, hplen⟩ := (hT.connected v r).exists_path_of_dist
  rw [rootedDepth, ← hplen, hT.eq_pathTo r hp]

theorem rootedDepth_parent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) {v : V}
    (hv : v ≠ r) : rootedDepth hT r (hT.parent r v) + 1 = rootedDepth hT r v :=
  hT.length_pathTo_parent r hv

theorem rootedDepth_eq_zero_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    rootedDepth hT r v = 0 ↔ v = r := by
  rw [rootedDepth_eq_dist, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  simp [hT.connected v r]

/-- Children of `v` in a finite tree `T` rooted at `r`. -/
noncomputable def childrenFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => u ≠ r ∧ hT.parent r u = v

theorem mem_childrenFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v u : V) :
    u ∈ childrenFinset hT r v ↔ u ≠ r ∧ hT.parent r u = v := by
  classical
  simp [childrenFinset]

/-- Subtree rooted at `v` in a finite tree `T` rooted at `r`: all vertices whose path to `r`
passes through `v`. -/
noncomputable def rootedSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => v ∈ (hT.pathTo r u).support

theorem mem_rootedSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v u : V) :
    u ∈ rootedSubtree hT r v ↔ v ∈ (hT.pathTo r u).support := by
  classical
  simp [rootedSubtree]

theorem self_mem_rootedSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : v ∈ rootedSubtree hT r v :=
  (mem_rootedSubtree hT r v v).mpr (SimpleGraph.Walk.start_mem_support _)

theorem rootedSubtree_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : rootedSubtree hT r r = Finset.univ := by
  ext u
  simp [mem_rootedSubtree, SimpleGraph.Walk.end_mem_support]

/-- In a rooted tree, for `v ≠ r`, `rootedSubtree hT r v` equals `edgeSide T v (parent r v)`. -/
theorem rootedSubtree_eq_edgeSide {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    rootedSubtree hT r v = SimpleGraph.edgeSide T v (hT.parent r v) := by
  classical
  have hadj : T.Adj v (hT.parent r v) := hT.adj_parent r hv
  symm
  refine SimpleGraph.edgeSide_eq_of_forall_adj hT hadj (self_mem_rootedSubtree hT r v) ?_ ?_
  · rw [mem_rootedSubtree]
    intro hmem
    have hdrop : (hT.pathTo r (hT.parent r v)).dropUntil v hmem = hT.pathTo r v :=
      hT.eq_pathTo r ((hT.isPath_pathTo r (hT.parent r v)).dropUntil hmem)
    have hpar := hT.length_pathTo_parent r hv
    have hspec := SimpleGraph.Walk.take_spec (hT.pathTo r (hT.parent r v)) hmem
    have hlen' := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append, hdrop] at hlen'
    omega
  · intro x y hxy hne
    have hpar_step : ∀ a b, a ≠ r → hT.parent r a = b → s(a, b) ≠ s(v, hT.parent r v) →
        (a ∈ rootedSubtree hT r v ↔ b ∈ rootedSubtree hT r v) := by
      intro a b ha hpb hne'
      rw [mem_rootedSubtree, mem_rootedSubtree]
      have hpa : hT.pathTo r a =
          SimpleGraph.Walk.cons (hpb ▸ hT.adj_parent r ha) (hT.pathTo r b) := by
        have hpath : (SimpleGraph.Walk.cons (hpb ▸ hT.adj_parent r ha)
            (hT.pathTo r b)).IsPath := by
          rw [SimpleGraph.Walk.cons_isPath_iff]
          refine ⟨hT.isPath_pathTo r b, fun hmem => ?_⟩
          have hdrop := hT.eq_pathTo r ((hT.isPath_pathTo r b).dropUntil hmem)
          have hspec := SimpleGraph.Walk.take_spec (hT.pathTo r b) hmem
          have hlen' := congrArg SimpleGraph.Walk.length hspec
          rw [SimpleGraph.Walk.length_append, hdrop] at hlen'
          have hpar := hT.length_pathTo_parent r ha
          rw [hpb] at hpar
          omega
        exact (hT.eq_pathTo r hpath).symm
      rw [hpa, SimpleGraph.Walk.support_cons, List.mem_cons]
      have hav : a ≠ v := by
        rintro rfl
        exact hne' (by rw [hpb])
      simp [hav.symm]
    rcases (hT.adj_iff_parent r).mp hxy with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
    · exact hpar_step x y hx hpx hne
    · exact (hpar_step y x hy hpy (by rwa [Sym2.eq_swap])).symm

/-- For `v ≠ r`, the induced graph on `rootedSubtree hT r v` is a tree. -/
theorem isTree_rootedSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    (T.induce (rootedSubtree hT r v : Set V)).IsTree := by
  rw [rootedSubtree_eq_edgeSide hT r hv]
  exact isTree_induce_edgeSide hT (hT.adj_parent r hv)

/-- For `v ≠ r`, deleting `rootedSubtree hT r v` from `T` leaves a tree. -/
theorem isTree_compl_rootedSubtree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    (T.induce (((rootedSubtree hT r v)ᶜ : Finset V) : Set V)).IsTree := by
  rw [rootedSubtree_eq_edgeSide hT r hv, ← SimpleGraph.edgeSide_swap hT (hT.adj_parent r hv)]
  exact isTree_induce_edgeSide hT (hT.adj_parent r hv).symm

/-- For `v ≠ r`, the path from `v` to `r` starts with the edge from `v` to its parent. -/
theorem pathTo_eq_cons_parent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) {v : V}
    (hv : v ≠ r) :
    hT.pathTo r v = SimpleGraph.Walk.cons (hT.adj_parent r hv) (hT.pathTo r (hT.parent r v)) := by
  classical
  have hpath : (SimpleGraph.Walk.cons (hT.adj_parent r hv)
      (hT.pathTo r (hT.parent r v))).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hT.isPath_pathTo r (hT.parent r v), fun hmem => ?_⟩
    have hdrop := hT.eq_pathTo r ((hT.isPath_pathTo r (hT.parent r v)).dropUntil hmem)
    have hspec := SimpleGraph.Walk.take_spec (hT.pathTo r (hT.parent r v)) hmem
    have hlen := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append, hdrop] at hlen
    have hpar := hT.length_pathTo_parent r hv
    omega
  exact (hT.eq_pathTo r hpath).symm

/-- Every vertex on the path from `u` to `r` has depth at most `rootedDepth hT r u`. -/
theorem rootedDepth_le_of_mem_pathTo {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {u w : V} (hw : w ∈ (hT.pathTo r u).support) :
    rootedDepth hT r w ≤ rootedDepth hT r u := by
  classical
  have hdrop := hT.eq_pathTo r ((hT.isPath_pathTo r u).dropUntil hw)
  have hspec := SimpleGraph.Walk.take_spec (hT.pathTo r u) hw
  have hlen := congrArg SimpleGraph.Walk.length hspec
  rw [SimpleGraph.Walk.length_append, hdrop] at hlen
  dsimp only [rootedDepth]
  omega

/-- Decomposition of a rooted subtree into its root and disjoint child subtrees. -/
theorem rootedSubtree_eq_insert_biUnion_children {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    rootedSubtree hT r v =
      insert v ((childrenFinset hT r v).biUnion fun c => rootedSubtree hT r c) := by
  ext u
  simp only [mem_rootedSubtree, Finset.mem_insert, Finset.mem_biUnion, mem_childrenFinset]
  constructor
  · suffices ∀ n u, rootedDepth hT r u = n → v ∈ (hT.pathTo r u).support →
        u = v ∨ ∃ c, (c ≠ r ∧ hT.parent r c = v) ∧ c ∈ (hT.pathTo r u).support from
      fun hu => this (rootedDepth hT r u) u rfl hu
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hn hv_mem
      by_cases huv : u = v
      · exact Or.inl huv
      · have hur : u ≠ r := by
          rintro rfl
          rw [SimpleGraph.IsTree.pathTo_self, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hv_mem
          exact huv hv_mem.symm
        rw [pathTo_eq_cons_parent hT r hur, SimpleGraph.Walk.support_cons, List.mem_cons] at hv_mem
        have hv_par : v ∈ (hT.pathTo r (hT.parent r u)).support :=
          hv_mem.resolve_left (Ne.symm huv)
        have hlt : rootedDepth hT r (hT.parent r u) < n := by
          have := rootedDepth_parent hT r hur
          omega
        rcases ih _ hlt (hT.parent r u) rfl hv_par with hpar_eq | ⟨c, hc, hc_mem⟩
        · exact Or.inr ⟨u, ⟨hur, hpar_eq⟩, SimpleGraph.Walk.start_mem_support _⟩
        · refine Or.inr ⟨c, hc, ?_⟩
          rw [pathTo_eq_cons_parent hT r hur, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hc_mem
  · rintro (rfl | ⟨c, ⟨hcr, hcp⟩, hc_mem⟩)
    · exact SimpleGraph.Walk.start_mem_support _
    · have hdrop := hT.eq_pathTo r ((hT.isPath_pathTo r u).dropUntil hc_mem)
      have hv_in_c : v ∈ (hT.pathTo r c).support := by
        rw [pathTo_eq_cons_parent hT r hcr, SimpleGraph.Walk.support_cons, hcp]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      have hsub := SimpleGraph.Walk.support_dropUntil_subset_support (hT.pathTo r u) hc_mem
      exact hsub (hdrop.symm ▸ hv_in_c)

/-- Distinct children of `v` in a rooted tree have disjoint subtrees. -/
theorem disjoint_rootedSubtree_children {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) {c₁ c₂ : V}
    (hc₁ : c₁ ∈ childrenFinset hT r v) (hc₂ : c₂ ∈ childrenFinset hT r v) (hne : c₁ ≠ c₂) :
    Disjoint (rootedSubtree hT r c₁) (rootedSubtree hT r c₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_childrenFinset] at hc₁ hc₂
  rw [mem_rootedSubtree] at hu₁ hu₂
  have hd1 : rootedDepth hT r c₁ = rootedDepth hT r v + 1 := by
    rw [← hc₁.2]; exact (rootedDepth_parent hT r hc₁.1).symm
  have hd2 : rootedDepth hT r c₂ = rootedDepth hT r v + 1 := by
    rw [← hc₂.2]; exact (rootedDepth_parent hT r hc₂.1).symm
  suffices ∀ n u, rootedDepth hT r u = n →
      c₁ ∈ (hT.pathTo r u).support → c₂ ∈ (hT.pathTo r u).support → False from
    this (rootedDepth hT r u) u rfl hu₁ hu₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn h1 h2
    by_cases hu1 : u = c₁
    · subst hu1
      rw [pathTo_eq_cons_parent hT r hc₁.1, SimpleGraph.Walk.support_cons, hc₁.2, List.mem_cons]
        at h2
      have h2' := h2.resolve_left hne.symm
      have hle := rootedDepth_le_of_mem_pathTo hT r h2'
      omega
    · by_cases hu2 : u = c₂
      · subst hu2
        rw [pathTo_eq_cons_parent hT r hc₂.1, SimpleGraph.Walk.support_cons, hc₂.2, List.mem_cons]
          at h1
        have h1' := h1.resolve_left hne
        have hle := rootedDepth_le_of_mem_pathTo hT r h1'
        omega
      · have hur : u ≠ r := by
          rintro rfl
          rw [SimpleGraph.IsTree.pathTo_self, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at h1
          exact hc₁.1 h1
        rw [pathTo_eq_cons_parent hT r hur, SimpleGraph.Walk.support_cons, List.mem_cons]
          at h1 h2
        have hlt : rootedDepth hT r (hT.parent r u) < n := by
          have := rootedDepth_parent hT r hur
          omega
        exact ih _ hlt (hT.parent r u) rfl (h1.resolve_left (Ne.symm hu1))
          (h2.resolve_left (Ne.symm hu2))

/-- In any finite tree with at least two vertices, there exists a leaf `r` (degree `1`), and
rooting at `r` gives `r` a unique child. -/
theorem exists_leaf_unique_child {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ r b : V, r ≠ b ∧ T.Adj r b ∧ childrenFinset hT r r = {b} := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hr
  obtain ⟨b, hrb, huniq⟩ := hr
  refine ⟨r, b, hrb.ne, hrb, ?_⟩
  ext c
  simp only [mem_childrenFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hcr, hcp⟩
    exact huniq c (hcp ▸ (hT.adj_parent r hcr).symm)
  · rintro rfl
    refine ⟨hrb.ne', ?_⟩
    rcases (hT.adj_iff_parent r).mp hrb with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd rfl h
    · exact h

/-! ### Feasible solution structures for $k$-DBST, $k$-GBST, and $k$-PBST -/

/-- A feasible solution to the $k$-disjoint bottleneck spanning tree ($k$-DBST) problem for a
family of tuples `A : Fin n → Finset V`: `k` pairwise disjoint trees each containing exactly one
point from every tuple `A i`. -/
@[ext]
structure DBSTSolution {V : Type*} {n : ℕ} (A : Fin n → Finset V) (k : ℕ) where
  /-- Vertex set of each of the `k` disjoint trees. -/
  verts : Fin k → Finset V
  /-- Tree structure on each vertex set `verts c`. -/
  tree : ∀ c : Fin k, SimpleGraph (verts c)
  /-- Each graph `tree c` is a tree. -/
  isTree : ∀ c : Fin k, (tree c).IsTree
  /-- The `k` trees are pairwise vertex-disjoint. -/
  pairwiseDisjoint : Pairwise fun c₁ c₂ => Disjoint (verts c₁) (verts c₂)
  /-- Each tree contains exactly one point from each tuple `A i`. -/
  hitsTuple : ∀ c : Fin k, ∀ i : Fin n, ∃! x : V, x ∈ verts c ∧ x ∈ A i

/-- Bottleneck of a $k$-DBST solution: the maximum bottleneck over all `k` trees. -/
noncomputable def DBSTSolution.bottleneck {V : Type*} [PseudoMetricSpace V]
    {n k : ℕ} {A : Fin n → Finset V} (sol : DBSTSolution A k) : ℝ :=
  ((Finset.univ.sup fun c : Fin k => bottleneckNN (sol.tree c) : NNReal) : ℝ)

theorem DBSTSolution.bottleneck_nonneg {V : Type*} [PseudoMetricSpace V]
    {n k : ℕ} {A : Fin n → Finset V} (sol : DBSTSolution A k) : 0 ≤ sol.bottleneck :=
  NNReal.coe_nonneg _

theorem DBSTSolution.bottleneck_tree_le {V : Type*} [PseudoMetricSpace V]
    {n k : ℕ} {A : Fin n → Finset V} (sol : DBSTSolution A k) (c : Fin k) :
    Papers.arxiv_2111_05780.bottleneck (sol.tree c) ≤ sol.bottleneck := by
  exact_mod_cast (Finset.le_sup (f := fun c : Fin k => bottleneckNN (sol.tree c))
    (Finset.mem_univ c))

theorem DBSTSolution.bottleneck_le_iff {V : Type*} [PseudoMetricSpace V]
    {n k : ℕ} {A : Fin n → Finset V} (sol : DBSTSolution A k) {B : ℝ} (hB : 0 ≤ B) :
    sol.bottleneck ≤ B ↔
      ∀ c : Fin k, Papers.arxiv_2111_05780.bottleneck (sol.tree c) ≤ B := by
  constructor
  · intro h c
    exact (sol.bottleneck_tree_le c).trans h
  · intro h
    lift B to NNReal using hB
    rw [DBSTSolution.bottleneck, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro c _
    exact_mod_cast h c

/-- A feasible solution to the generalized bottleneck spanning tree (GBST) problem for clusters
`C : Fin m → Finset V`: a single tree containing exactly one point from each cluster `C i`. -/
@[ext]
structure GBSTSolution {V : Type*} {m : ℕ} (C : Fin m → Finset V) where
  /-- Selected vertex set (one representative per cluster). -/
  verts : Finset V
  /-- Tree structure on `verts`. -/
  tree : SimpleGraph verts
  /-- The graph `tree` is a tree. -/
  isTree : tree.IsTree
  /-- `verts` contains exactly one vertex from each cluster `C i`. -/
  hitsCluster : ∀ i : Fin m, ∃! x : V, x ∈ verts ∧ x ∈ C i

/-- Bottleneck of a GBST solution. -/
noncomputable def GBSTSolution.bottleneck {V : Type*} [PseudoMetricSpace V]
    {m : ℕ} {C : Fin m → Finset V} (sol : GBSTSolution C) : ℝ :=
  Papers.arxiv_2111_05780.bottleneck sol.tree

theorem GBSTSolution.bottleneck_eq {V : Type*} [PseudoMetricSpace V]
    {m : ℕ} {C : Fin m → Finset V} (sol : GBSTSolution C) :
    sol.bottleneck = Papers.arxiv_2111_05780.bottleneck sol.tree := by
  unfold GBSTSolution.bottleneck
  rfl

theorem GBSTSolution.bottleneck_nonneg {V : Type*} [PseudoMetricSpace V]
    {m : ℕ} {C : Fin m → Finset V} (sol : GBSTSolution C) : 0 ≤ sol.bottleneck := by
  rw [sol.bottleneck_eq]
  exact Papers.arxiv_2111_05780.bottleneck_nonneg sol.tree

/-- A feasible solution to the $k$-partition bottleneck spanning tree ($k$-PBST) problem on a
point set `V`: `k` pairwise disjoint trees each containing exactly `n` points. -/
@[ext]
structure PBSTSolution (V : Type*) (k n : ℕ) where
  /-- Vertex set of each of the `k` trees. -/
  verts : Fin k → Finset V
  /-- Tree structure on each vertex set `verts c`. -/
  tree : ∀ c : Fin k, SimpleGraph (verts c)
  /-- Each graph `tree c` is a tree. -/
  isTree : ∀ c : Fin k, (tree c).IsTree
  /-- The `k` trees are pairwise vertex-disjoint. -/
  pairwiseDisjoint : Pairwise fun c₁ c₂ => Disjoint (verts c₁) (verts c₂)
  /-- Each tree contains exactly `n` vertices. -/
  cardVerts : ∀ c : Fin k, (verts c).card = n

/-- Bottleneck of a $k$-PBST solution: the maximum bottleneck over all `k` trees. -/
noncomputable def PBSTSolution.bottleneck {V : Type*} [PseudoMetricSpace V]
    {k n : ℕ} (sol : PBSTSolution V k n) : ℝ :=
  ((Finset.univ.sup fun c : Fin k => bottleneckNN (sol.tree c) : NNReal) : ℝ)

theorem PBSTSolution.bottleneck_nonneg {V : Type*} [PseudoMetricSpace V]
    {k n : ℕ} (sol : PBSTSolution V k n) : 0 ≤ sol.bottleneck :=
  NNReal.coe_nonneg _

theorem PBSTSolution.bottleneck_tree_le {V : Type*} [PseudoMetricSpace V]
    {k n : ℕ} (sol : PBSTSolution V k n) (c : Fin k) :
    Papers.arxiv_2111_05780.bottleneck (sol.tree c) ≤ sol.bottleneck := by
  exact_mod_cast (Finset.le_sup (f := fun c : Fin k => bottleneckNN (sol.tree c))
    (Finset.mem_univ c))

theorem PBSTSolution.bottleneck_le_iff {V : Type*} [PseudoMetricSpace V]
    {k n : ℕ} (sol : PBSTSolution V k n) {B : ℝ} (hB : 0 ≤ B) :
    sol.bottleneck ≤ B ↔
      ∀ c : Fin k, Papers.arxiv_2111_05780.bottleneck (sol.tree c) ≤ B := by
  constructor
  · intro h c
    exact (sol.bottleneck_tree_le c).trans h
  · intro h
    lift B to NNReal using hB
    rw [PBSTSolution.bottleneck, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro c _
    exact_mod_cast h c

end Papers.arxiv_2111_05780
