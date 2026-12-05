module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree
public import CslibFrontier.Probability.Concentration
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2101_06192.ForestResistance

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Spanning-Tree Resistance Estimators and Wilson's Algorithm (Section 4.2)

This module formalizes the weighted spanning-tree distribution `μ_G` on a connected weighted
graph `G = (V, E, w)`, Kirchhoff's weighted signed-path and edge-inclusion theorems, the
unbiasedness of the UST pivot-edge estimator (**Proposition 3**, `prop:unbiased`,
`main.tex:669-674`), the signed-path estimator for general weighted graphs (**Proposition 1**
ingredients), and the exact expected step count of Wilson's algorithm via the killed random-walk
Green's function (**Proposition 4**, `prop:ust-wilson-time`, `main.tex:686-693`).

## Main definitions

- `WeightedGraph.SpanningTree`: structure of spanning trees `T ≤ G.supportGraph` with `T.IsTree`.
- `WeightedGraph.subgraphWeight`, `WeightedGraph.totalTreeWeight`, `WeightedGraph.spanningTreePMF`:
  the weighted spanning-tree probability distribution `μ_G(T) = W(T) / ∑_{T'} W(T')`.
- `WeightedGraph.treePathSign`, `WeightedGraph.signedPathEstimator`: signed edge-orientation flow
  along the unique `u`-`v` path in a spanning tree and its path aggregation.
- `WeightedGraph.ustPivotAvg`: empirical average `R[v] / τ` of the pivot edge `{u⋆, v}` over `τ`
  independent spanning trees of `G_⋆` (Algorithm 1 Lines 9–10).
- `WeightedGraph.rwTransitionSub`, `WeightedGraph.wilsonExpectedSteps`: transition matrix of the
  weighted random walk killed at root `r` and expected step count `tr((I - P_{-r})⁻¹)` of
  Wilson's algorithm rooted at `r`.

## Main results

- `WeightedGraph.det_laplacianSub_singleton_eq_totalTreeWeight`: weighted Matrix-Tree bridge via
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree`.
- `WeightedGraph.kirchhoff_signedPath_expect`: Kirchhoff's weighted signed-path resistance theorem.
- `WeightedGraph.kirchhoff_edge_prob`: Kirchhoff's weighted edge-inclusion theorem
  `P_{T ~ μ_G}(T.Adj u v) = G.weight u v * G.effRes u v`.
- `WeightedGraph.ustPivotAvg_unbiased`: **Proposition 3** (`prop:unbiased`, `main.tex:669-674`).
- `WeightedGraph.tsum_rwTransitionSub_pow_eq_inv`: exact Neumann series Green's function
  `∑' k, (P_{-r} ^ k) x y = ((1 - P_{-r})⁻¹) x y`.
- `WeightedGraph.wilsonExpectedSteps_eq_sum_weightedDegree_mul_effRes`,
  `WeightedGraph.augmented_wilsonExpectedSteps_le`: **Proposition 4** (`prop:ust-wilson-time`,
  `main.tex:686-693`): expected step count of Wilson's algorithm on `G_⋆` is at most
  `α * G.volume + |V|`, unconditionally for every weighted graph `G`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2101_06192

namespace WeightedGraph

variable {V : Type*}

/-! ### 1. Edge Weights and Spanning Trees -/

/-- Edge weight lifted to unordered vertex pairs `Sym2 V`. -/
def edgeWeight (G : WeightedGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨G.weight, G.weight_symm⟩

@[simp]
theorem edgeWeight_mk (G : WeightedGraph V) (u v : V) :
    G.edgeWeight s(u, v) = G.weight u v := by
  rfl

/-- Edge weight is nonnegative on every `Sym2 V`. -/
theorem edgeWeight_nonneg (G : WeightedGraph V) (e : Sym2 V) : 0 ≤ G.edgeWeight e := by
  induction e using Sym2.ind with
  | _ u v => exact G.weight_nonneg u v

/-- Edge weight is strictly positive on every edge of `G.supportGraph`. -/
theorem edgeWeight_pos_of_mem_edgeSet (G : WeightedGraph V) {e : Sym2 V}
    (he : e ∈ G.supportGraph.edgeSet) : 0 < G.edgeWeight e := by
  induction e using Sym2.ind with
  | _ u v =>
    simpa [SimpleGraph.mem_edgeSet, supportGraph_adj] using he

/-- A spanning tree of a weighted graph `G`: a simple graph `graph ≤ G.supportGraph` that is a
tree. -/
@[ext]
structure SpanningTree (G : WeightedGraph V) where
  /-- Underlying simple graph of the spanning tree. -/
  graph : SimpleGraph V
  /-- Every edge of the spanning tree has positive weight in `G`. -/
  le_support : graph ≤ G.supportGraph
  /-- The underlying graph is connected and acyclic. -/
  isTree : graph.IsTree

instance instFiniteSpanningTree [Finite V] (G : WeightedGraph V) : Finite G.SpanningTree :=
  Finite.of_injective (fun T : G.SpanningTree ↦ T.graph) fun _ _ h ↦ SpanningTree.ext h

noncomputable instance instFintypeSpanningTree [Fintype V] (G : WeightedGraph V) :
    Fintype G.SpanningTree :=
  Fintype.ofFinite G.SpanningTree

/-! ### 2. Signed Walk Flow and Tree Paths (General Vertex Types) -/

/-- Recursive signed traversal count of oriented edge `(x, y)` along a walk `w` in `T`. -/
def walkSign [DecidableEq V] {T : SimpleGraph V} {u v : V} : T.Walk u v → V → V → ℝ
  | .nil, _, _ => 0
  | .cons (u := a) (v := b) _ tail, x, y =>
      (if a = x ∧ b = y then 1 else 0) - (if b = x ∧ a = y then 1 else 0) + walkSign tail x y

/-- `walkSign` is antisymmetric in `(x, y)`. -/
theorem walkSign_symm [DecidableEq V] {T : SimpleGraph V} {u v : V} (w : T.Walk u v) (x y : V) :
    walkSign w y x = -walkSign w x y := by
  induction w with
  | nil => simp [walkSign]
  | @cons a b c _ tail ih =>
    simp only [walkSign, ih]
    by_cases h1 : a = y ∧ b = x <;> by_cases h2 : b = y ∧ a = x <;>
      simp [h1, h2, and_comm, eq_comm] <;> ring

/-- `walkSign` is additive under walk concatenation. -/
theorem walkSign_append [DecidableEq V] {T : SimpleGraph V} {u m v : V}
    (w₁ : T.Walk u m) (w₂ : T.Walk m v) (x y : V) :
    walkSign (w₁.append w₂) x y = walkSign w₁ x y + walkSign w₂ x y := by
  induction w₁ with
  | nil => simp [walkSign]
  | @cons a b c _ tail ih =>
    simp only [SimpleGraph.Walk.cons_append, walkSign, ih]
    ring

/-- `walkSign` vanishes on any pair `(x, y)` whose unordered edge does not appear in `w.edges`. -/
theorem walkSign_eq_zero_of_notMem_edges [DecidableEq V] {T : SimpleGraph V} {u v : V}
    (w : T.Walk u v) {x y : V} (h : s(x, y) ∉ w.edges) :
    walkSign w x y = 0 := by
  induction w with
  | nil => rfl
  | @cons a b c _ tail ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or, Sym2.eq_iff] at h
    have h1 : ¬(a = x ∧ b = y) := fun ⟨hax, hby⟩ ↦ h.1.1 ⟨hax.symm, hby.symm⟩
    have h2 : ¬(b = x ∧ a = y) := fun ⟨hbx, hay⟩ ↦ h.1.2 ⟨hbx.symm, hay.symm⟩
    simp only [walkSign, h1, h2, ite_false, sub_self, zero_add, ih h.2]

/-- `walkSign` is preserved by mapping a walk along a subgraph inclusion `T₁ ≤ T₂`. -/
theorem walkSign_mapLe [DecidableEq V] {T₁ T₂ : SimpleGraph V} (hle : T₁ ≤ T₂) {u v : V}
    (w : T₁.Walk u v) (x y : V) :
    walkSign (w.mapLe hle) x y = walkSign w x y := by
  induction w with
  | nil => rfl
  | @cons a b c _ tail ih =>
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Hom.coe_ofLE,
      id_eq, walkSign, ih]

/-- Along any simple path `w`, `|walkSign w x y| ≤ 1`. -/
theorem abs_walkSign_le_one_of_isPath [DecidableEq V] {T : SimpleGraph V} {u v : V}
    {w : T.Walk u v} (hw : w.IsPath) (x y : V) : |walkSign w x y| ≤ 1 := by
  induction w with
  | nil => simp [walkSign]
  | @cons a b c hab tail ih =>
    have hcons := SimpleGraph.Walk.cons_isPath_iff hab tail |>.mp hw
    have htail_no_ab : s(a, b) ∉ tail.edges := by
      intro hmem
      have ha_supp : a ∈ tail.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges tail hmem
      exact hcons.2 ha_supp
    by_cases he : s(x, y) = s(a, b)
    · have htail0 : walkSign tail x y = 0 :=
        walkSign_eq_zero_of_notMem_edges tail (he ▸ htail_no_ab)
      simp only [walkSign, htail0, add_zero]
      have hne : a ≠ b := hab.ne
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hne.symm]
      · simp [hne]
    · have h1 : ¬(a = x ∧ b = y) := fun ⟨hax, hby⟩ ↦ he (by subst hax; subst hby; rfl)
      have h2 : ¬(b = x ∧ a = y) := fun ⟨hbx, hay⟩ ↦
        he (by subst hbx; subst hay; exact Sym2.eq_swap)
      simp only [walkSign, h1, h2, ite_false, sub_self, zero_add]
      exact ih hcons.1

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def uniqueTreePath (T : SimpleGraph V) (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

/-- `uniqueTreePath T hT u v` is a simple path. -/
theorem uniqueTreePath_isPath (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    (uniqueTreePath T hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

/-- Any simple path from `u` to `v` in a tree `T` equals `uniqueTreePath T hT u v`. -/
theorem eq_uniqueTreePath (T : SimpleGraph V) (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) :
    p = uniqueTreePath T hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

/-- Signed orientation `σ_T(u, v; x, y) ∈ {-1, 0, 1}` of edge `(x, y)` on the unique `u`-`v` path
in tree `T`. -/
noncomputable def treePathSign [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (u v x y : V) : ℝ :=
  walkSign (uniqueTreePath T hT u v) x y

/-- `|treePathSign T hT u v x y| ≤ 1`. -/
theorem abs_treePathSign_le_one [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (u v x y : V) :
    |treePathSign T hT u v x y| ≤ 1 :=
  abs_walkSign_le_one_of_isPath (uniqueTreePath_isPath T hT u v) x y

/-- `treePathSign` vanishes when `¬T.Adj x y`. -/
theorem treePathSign_eq_zero_of_not_adj [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    {u v x y : V} (hnadj : ¬T.Adj x y) :
    treePathSign T hT u v x y = 0 := by
  refine walkSign_eq_zero_of_notMem_edges _ fun hmem ↦ hnadj ?_
  exact (uniqueTreePath T hT u v).adj_of_mem_edges hmem

private lemma reachable_deleteEdges_of_walk {T : SimpleGraph V} {x y a b : V}
    (w : T.Walk a b) (hw : s(x, y) ∉ w.edges) :
    (T.deleteEdges {s(x, y)}).Reachable a b := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v c huv tail ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hw
    have hadj : (T.deleteEdges {s(x, y)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simpa using Ne.symm hw.1⟩
    exact hadj.reachable.trans (ih hw.2)

private lemma mem_support_of_edge_mem_edges {T : SimpleGraph V} {a b x y : V}
    (w : T.Walk a b) (h : s(x, y) ∈ w.edges) : y ∈ w.support := by
  rw [Sym2.eq_swap] at h
  exact SimpleGraph.Walk.fst_mem_support_of_mem_edges w h

private lemma deleteEdges_tree_split {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) :
    ¬(T.deleteEdges {s(x, y)}).Reachable x y ∧
      ∀ z : V, (T.deleteEdges {s(x, y)}).Reachable x z ∨
        (T.deleteEdges {s(x, y)}).Reachable y z := by
  have hbridge : T.IsBridge s(x, y) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
    hT.isAcyclic hxy
  have hnotreach : ¬(T.deleteEdges {s(x, y)}).Reachable x y :=
    SimpleGraph.isBridge_iff.mp hbridge
  refine ⟨hnotreach, fun z ↦ ?_⟩
  let q := uniqueTreePath T hT x z
  have hq : q.IsPath := uniqueTreePath_isPath T hT x z
  by_cases hmem : s(x, y) ∈ q.edges
  · right
    have hy_supp : y ∈ q.support := mem_support_of_edge_mem_edges q hmem
    have hy_snd : y = q.snd := hT.isAcyclic.eq_snd_of_adj_start hq hxy hy_supp
    cases hq_eq : q with
    | nil =>
      rw [hq_eq] at hmem
      simp at hmem
    | @cons _ w _ hxw tail =>
      rw [hq_eq] at hy_snd hq
      simp only [SimpleGraph.Walk.snd_cons] at hy_snd
      subst hy_snd
      have hcons := SimpleGraph.Walk.cons_isPath_iff hxw tail |>.mp hq
      have hno : s(x, y) ∉ tail.edges := fun h' ↦
        hcons.2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges tail h')
      exact reachable_deleteEdges_of_walk tail hno
  · left
    exact reachable_deleteEdges_of_walk q hmem

private lemma isPath_append_cons_of_disjoint {T : SimpleGraph V} {u x y v : V}
    {p₁ : T.Walk u x} {p₂ : T.Walk y v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hxy : T.Adj x y) (hdisj : ∀ a ∈ p₁.support, a ∉ p₂.support) :
    (p₁.append (.cons hxy p₂)).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  have hsupp : (p₁.append (.cons hxy p₂)).support = p₁.support ++ p₂.support := by
    rw [SimpleGraph.Walk.support_append]
    simp
  rw [hsupp, List.nodup_append]
  exact ⟨hp₁.support_nodup, hp₂.support_nodup, fun a ha b hb hab ↦ hdisj a ha (hab ▸ hb)⟩

/-- Exact characterization of `treePathSign` via edge deletion: when `T.Adj x y`,
`σ_T(u, v; x, y)` is `+1` iff deleting `{x, y}` leaves `u` connected to `x` and `v` connected to
`y`, `-1` iff `u` is connected to `y` and `v` to `x`, and `0` otherwise. -/
theorem treePathSign_eq_of_adj [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {u v x y : V}
    (hxy : T.Adj x y) :
    let F := T.deleteEdges {s(x, y)}
    treePathSign T hT u v x y =
      (@ite ℝ (F.Reachable u x ∧ F.Reachable v y) (Classical.propDecidable _) 1 0) -
        (@ite ℝ (F.Reachable u y ∧ F.Reachable v x) (Classical.propDecidable _) 1 0) := by
  classical
  intro F
  obtain ⟨hnotxy, hsplit⟩ := deleteEdges_tree_split hT hxy
  have hle : F ≤ T := SimpleGraph.deleteEdges_le _
  have hno_edge : ∀ {a b : V} (w : F.Walk a b), s(x, y) ∉ (w.mapLe hle).edges := by
    intro a b w hmem
    rw [SimpleGraph.Walk.edges_map] at hmem
    simp only [SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hmem
    have hadjF : F.Adj x y := w.adj_of_mem_edges hmem
    exact (SimpleGraph.deleteEdges_adj.mp hadjF).2 (Set.mem_singleton _)
  have hcase_pos : F.Reachable u x → F.Reachable v y → treePathSign T hT u v x y = 1 := by
    intro hux hvy
    obtain ⟨p₁, hp₁⟩ := hux.exists_isPath
    obtain ⟨p₂, hp₂⟩ := hvy.symm.exists_isPath
    have hdisj : ∀ a ∈ (p₁.mapLe hle).support, a ∉ (p₂.mapLe hle).support := by
      intro a ha1 ha2
      simp only [SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE, List.map_id_fun,
        id_eq] at ha1 ha2
      have hxa : F.Reachable x a := hux.symm.trans (p₁.takeUntil a ha1).reachable
      have hya : F.Reachable y a := (p₂.takeUntil a ha2).reachable
      exact hnotxy (hxa.trans hya.symm)
    have hq_path : ((p₁.mapLe hle).append (.cons hxy (p₂.mapLe hle))).IsPath :=
      isPath_append_cons_of_disjoint (hp₁.mapLe hle) (hp₂.mapLe hle) hxy hdisj
    have hpeq : uniqueTreePath T hT u v = (p₁.mapLe hle).append (.cons hxy (p₂.mapLe hle)) :=
      (eq_uniqueTreePath T hT hq_path).symm
    unfold treePathSign
    rw [hpeq, walkSign_append, walkSign, walkSign_eq_zero_of_notMem_edges _ (hno_edge p₁),
      walkSign_eq_zero_of_notMem_edges _ (hno_edge p₂)]
    simp [hxy.ne.symm]
  rcases hsplit u with hxu | hyu <;> rcases hsplit v with hxv | hyv
  · have h_uv : F.Reachable u v := hxu.symm.trans hxv
    have hnot1 : ¬(F.Reachable u x ∧ F.Reachable v y) := fun ⟨_, hvy⟩ ↦
      hnotxy (hxv.trans hvy)
    have hnot2 : ¬(F.Reachable u y ∧ F.Reachable v x) := fun ⟨huy, _⟩ ↦
      hnotxy (hxu.trans huy)
    simp only [hnot1, hnot2, ite_false, sub_self]
    obtain ⟨p₀, hp₀⟩ := h_uv.exists_isPath
    have hpeq : uniqueTreePath T hT u v = p₀.mapLe hle :=
      (eq_uniqueTreePath T hT (hp₀.mapLe hle)).symm
    unfold treePathSign
    rw [hpeq]
    exact walkSign_eq_zero_of_notMem_edges _ (hno_edge p₀)
  · have h1 : F.Reachable u x ∧ F.Reachable v y := ⟨hxu.symm, hyv.symm⟩
    have hnot2 : ¬(F.Reachable u y ∧ F.Reachable v x) := fun ⟨huy, _⟩ ↦
      hnotxy (hxu.trans huy)
    simp only [h1, hnot2, and_self, ite_true, ite_false, sub_zero]
    exact hcase_pos h1.1 h1.2
  · have h2 : F.Reachable u y ∧ F.Reachable v x := ⟨hyu.symm, hxv.symm⟩
    have hnot1 : ¬(F.Reachable u x ∧ F.Reachable v y) := fun ⟨hux, _⟩ ↦
      hnotxy (hux.symm.trans hyu.symm)
    simp only [hnot1, h2, and_self, ite_true, ite_false, zero_sub]
    have hswap : treePathSign T hT u v y x = 1 := by
      obtain ⟨p₁, hp₁⟩ := h2.1.exists_isPath
      obtain ⟨p₂, hp₂⟩ := h2.2.symm.exists_isPath
      have hdisj : ∀ a ∈ (p₁.mapLe hle).support, a ∉ (p₂.mapLe hle).support := by
        intro a ha1 ha2
        simp only [SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE, List.map_id_fun,
          id_eq] at ha1 ha2
        have hya : F.Reachable y a := hyu.trans (p₁.takeUntil a ha1).reachable
        have hxa : F.Reachable x a := (p₂.takeUntil a ha2).reachable
        exact hnotxy (hxa.trans hya.symm)
      have hq_path : ((p₁.mapLe hle).append (.cons hxy.symm (p₂.mapLe hle))).IsPath :=
        isPath_append_cons_of_disjoint (hp₁.mapLe hle) (hp₂.mapLe hle) hxy.symm hdisj
      have hpeq : uniqueTreePath T hT u v =
          (p₁.mapLe hle).append (.cons hxy.symm (p₂.mapLe hle)) :=
        (eq_uniqueTreePath T hT hq_path).symm
      unfold treePathSign
      rw [hpeq, walkSign_append, walkSign]
      have h01 : walkSign (p₁.mapLe hle) y x = 0 :=
        walkSign_eq_zero_of_notMem_edges _ (by rw [Sym2.eq_swap]; exact hno_edge p₁)
      have h02 : walkSign (p₂.mapLe hle) y x = 0 :=
        walkSign_eq_zero_of_notMem_edges _ (by rw [Sym2.eq_swap]; exact hno_edge p₂)
      rw [h01, h02]
      simp [hxy.ne]
    have hsym := walkSign_symm (uniqueTreePath T hT u v) x y
    unfold treePathSign at hswap ⊢
    linarith [hswap, hsym]
  · have h_uv : F.Reachable u v := hyu.symm.trans hyv
    have hnot1 : ¬(F.Reachable u x ∧ F.Reachable v y) := fun ⟨hux, _⟩ ↦
      hnotxy (hux.symm.trans hyu.symm)
    have hnot2 : ¬(F.Reachable u y ∧ F.Reachable v x) := fun ⟨_, hvx⟩ ↦
      hnotxy (hvx.symm.trans hyv.symm)
    simp only [hnot1, hnot2, ite_false, sub_self]
    obtain ⟨p₀, hp₀⟩ := h_uv.exists_isPath
    have hpeq : uniqueTreePath T hT u v = p₀.mapLe hle :=
      (eq_uniqueTreePath T hT (hp₀.mapLe hle)).symm
    unfold treePathSign
    rw [hpeq]
    exact walkSign_eq_zero_of_notMem_edges _ (hno_edge p₀)

/-- Predicate for a spanning 2-forest of `G.supportGraph` separating `u` and `v`. -/
def IsSpanningTwoForest (G : WeightedGraph V) (u v : V) (F : SimpleGraph V) : Prop :=
  F ≤ G.supportGraph ∧ F.IsAcyclic ∧ ¬F.Reachable u v ∧
    ∀ z : V, F.Reachable u z ∨ F.Reachable v z

/-- Signed-path estimator along a walk `p : G.supportGraph.Walk u v` evaluated on a spanning tree
`T` of `G`: `∑_{(x, y) ∈ p.darts} σ_T(u, v; x, y) / w(x, y)`. -/
noncomputable def signedPathEstimator [DecidableEq V] (G : WeightedGraph V) {u v : V}
    (p : G.supportGraph.Walk u v) (T : G.SpanningTree) : ℝ :=
  (p.darts.map fun d ↦ treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd).sum

/-- If every edge of `G.supportGraph` has weight `≥ 1`, then
`|signedPathEstimator G p T| ≤ p.length`. -/
theorem abs_signedPathEstimator_le_length [DecidableEq V] {G : WeightedGraph V}
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y)
    {u v : V} (p : G.supportGraph.Walk u v) (T : G.SpanningTree) :
    |G.signedPathEstimator p T| ≤ (p.length : ℝ) := by
  have hsum : ∀ (L : List G.supportGraph.Dart),
      |(L.map fun d ↦ treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd).sum| ≤
        (L.length : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hw : 1 ≤ G.weight d.fst d.snd := hw1 d.fst d.snd d.adj
      have hterm : |treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd| ≤ 1 := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hw), div_le_one (by linarith)]
        exact (abs_treePathSign_le_one T.graph T.isTree u v d.fst d.snd).trans hw
      linarith [abs_add_le
        (treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd)
        (ds.map fun d ↦ treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd).sum]
  unfold signedPathEstimator
  have hlen : p.darts.length = p.length := SimpleGraph.Walk.length_darts p
  simpa only [hlen] using hsum p.darts

/-! ### 3. Finite Spanning-Tree Distribution and Kirchhoff's Theorems -/

section FiniteOnly

variable [Fintype V]

/-- Weight `W(H) = ∏_{e ∈ E(H)} w(e)` of a simple graph `H` under `G`'s edge weights. -/
noncomputable def subgraphWeight (G : WeightedGraph V) (H : SimpleGraph V) : ℝ := by
  classical
  exact ∏ e ∈ H.edgeFinset, G.edgeWeight e

/-- Weight of any subgraph `H ≤ G.supportGraph` is strictly positive. -/
theorem subgraphWeight_pos (G : WeightedGraph V) {H : SimpleGraph V} (hH : H ≤ G.supportGraph) :
    0 < G.subgraphWeight H := by
  classical
  unfold subgraphWeight
  convert Finset.prod_pos fun e (he : e ∈ H.edgeFinset) ↦
    G.edgeWeight_pos_of_mem_edgeSet (SimpleGraph.edgeSet_subset_edgeSet.mpr hH
      (SimpleGraph.mem_edgeFinset.mp he))

/-- Weight of any graph `H` is nonnegative. -/
theorem subgraphWeight_nonneg (G : WeightedGraph V) (H : SimpleGraph V) :
    0 ≤ G.subgraphWeight H := by
  classical
  unfold subgraphWeight
  convert Finset.prod_nonneg fun e (_ : e ∈ H.edgeFinset) ↦ G.edgeWeight_nonneg e

/-- Deleting an edge `{x, y}` present in `H` factors out `G.weight x y` from `subgraphWeight`. -/
theorem subgraphWeight_eq_weight_mul_deleteEdges (G : WeightedGraph V) {H : SimpleGraph V}
    {x y : V} (hxy : H.Adj x y) :
    G.subgraphWeight H = G.weight x y * G.subgraphWeight (H.deleteEdges {s(x, y)}) := by
  classical
  have hmem : s(x, y) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
  have hdel : (H.deleteEdges {s(x, y)}).edgeFinset = H.edgeFinset.erase s(x, y) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_erase, and_comm]
  have hprod : ∏ e ∈ H.edgeFinset, G.edgeWeight e =
      G.weight x y * ∏ e ∈ (H.deleteEdges {s(x, y)}).edgeFinset, G.edgeWeight e := by
    rw [hdel, ← G.edgeWeight_mk x y, Finset.mul_prod_erase H.edgeFinset G.edgeWeight hmem]
  unfold subgraphWeight
  convert hprod

/-- Adding a new edge `{x, y}` (`x ≠ y`, `¬F.Adj x y`) multiplies `subgraphWeight` by
`G.weight x y`. -/
theorem subgraphWeight_sup_edge (G : WeightedGraph V) {F : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (hnadj : ¬F.Adj x y) :
    G.subgraphWeight (F ⊔ SimpleGraph.edge x y) = G.weight x y * G.subgraphWeight F := by
  have hadj : (F ⊔ SimpleGraph.edge x y).Adj x y :=
    Or.inr (by simp [SimpleGraph.edge_adj, hne])
  have hdel : (F ⊔ SimpleGraph.edge x y).deleteEdges {s(x, y)} = F := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨h1 | ⟨h2, _⟩, hne'⟩
      · exact h1
      · exact False.elim (hne' h2)
    · intro hF
      refine ⟨Or.inl hF, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnadj hF
      · exact hnadj hF.symm
  rw [G.subgraphWeight_eq_weight_mul_deleteEdges hadj, hdel]

/-- Total weight `Z = ∑_{T} W(T)` of all spanning trees of `G.supportGraph`. -/
noncomputable def totalTreeWeight (G : WeightedGraph V) : ℝ :=
  ∑ T : G.SpanningTree, G.subgraphWeight T.graph

/-- `totalTreeWeight G` is strictly positive whenever `G.supportGraph` is connected. -/
theorem totalTreeWeight_pos {G : WeightedGraph V} (hconn : G.supportGraph.Connected) :
    0 < G.totalTreeWeight := by
  obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hconn.exists_isTree_le
  unfold totalTreeWeight
  exact lt_of_lt_of_le (G.subgraphWeight_pos hT₀_le)
    (Finset.single_le_sum (fun T _ ↦ G.subgraphWeight_nonneg T.graph)
      (Finset.mem_univ (⟨T₀, hT₀_le, hT₀_tree⟩ : G.SpanningTree)))

/-- The weighted spanning-tree probability distribution `μ_G` on `G.SpanningTree` with
`μ_G(T) = W(T) / totalTreeWeight G`. -/
noncomputable def spanningTreePMF (G : WeightedGraph V) (hconn : G.supportGraph.Connected) :
    PMF G.SpanningTree :=
  PMF.ofFintype
    (fun T : G.SpanningTree ↦ ENNReal.ofReal (G.subgraphWeight T.graph / G.totalTreeWeight))
    (by
      have hZpos : 0 < G.totalTreeWeight := G.totalTreeWeight_pos hconn
      have hnn : ∀ T : G.SpanningTree, 0 ≤ G.subgraphWeight T.graph / G.totalTreeWeight :=
        fun T ↦ div_nonneg (G.subgraphWeight_nonneg T.graph) hZpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ ↦ hnn T), ← Finset.sum_div]
      change ENNReal.ofReal (G.totalTreeWeight / G.totalTreeWeight) = 1
      rw [div_self hZpos.ne', ENNReal.ofReal_one])

/-- Real-valued probability of a spanning tree `T` under `spanningTreePMF`. -/
theorem spanningTreePMF_apply_toReal (G : WeightedGraph V) (hconn : G.supportGraph.Connected)
    (T : G.SpanningTree) :
    (G.spanningTreePMF hconn T).toReal = G.subgraphWeight T.graph / G.totalTreeWeight := by
  have hZpos : 0 < G.totalTreeWeight := G.totalTreeWeight_pos hconn
  have hnn : 0 ≤ G.subgraphWeight T.graph / G.totalTreeWeight :=
    div_nonneg (G.subgraphWeight_nonneg T.graph) hZpos.le
  unfold spanningTreePMF
  simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

/-- Graph eccentricity `ecc(u) = max_{v ∈ V} dist(u, v)` in `G.supportGraph`. -/
noncomputable def eccentricity (G : WeightedGraph V) (u : V) : ℕ :=
  Finset.univ.sup (fun v : V ↦ G.supportGraph.dist u v)

/-- Distance from `u` to any `v` is at most `G.eccentricity u`. -/
theorem dist_le_eccentricity (G : WeightedGraph V) (u v : V) :
    G.supportGraph.dist u v ≤ G.eccentricity u :=
  Finset.le_sup (f := fun w : V ↦ G.supportGraph.dist u w) (Finset.mem_univ v)

/-- `G.eccentricity u ≤ d` if and only if every vertex is at distance at most `d` from `u`. -/
theorem eccentricity_le_iff (G : WeightedGraph V) (u : V) (d : ℕ) :
    G.eccentricity u ≤ d ↔ ∀ v : V, G.supportGraph.dist u v ≤ d := by
  unfold eccentricity
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]

/-- On a connected graph, every vertex `x ≠ r` has strictly positive weighted degree. -/
theorem weightedDegree_pos_of_ne {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    {r x : V} (hxr : x ≠ r) :
    0 < G.weightedDegree x := by
  obtain ⟨p⟩ := hconn x r
  cases p with
  | nil => exact False.elim (hxr rfl)
  | @cons _ y _ hxy _ =>
    rw [weightedDegree_eq_sum]
    have hwpos : 0 < G.weight x y := by simpa [supportGraph_adj] using hxy
    exact lt_of_lt_of_le hwpos
      (Finset.single_le_sum (fun z _ ↦ G.weight_nonneg x z) (Finset.mem_univ y))

end FiniteOnly

section FiniteSpanningTrees

variable [Fintype V] [DecidableEq V]

/-- Weighted Matrix-Tree Theorem bridge (`CslibFrontier`): for any root `r : V`,
`det((L_G)_{-{r}}) = totalTreeWeight G`. -/
theorem det_laplacianSub_singleton_eq_totalTreeWeight (G : WeightedGraph V) (r : V) :
    (G.laplacianSub {r}).det = G.totalTreeWeight := by
  classical
  let e : {v : V // v ∉ ({r} : Finset V)} ≃ {v : V // v ≠ r} :=
    { toFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
      invFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hwa : G.supportGraph.weightedAdjMatrix G.edgeWeight = G.weightMatrix := by
    ext u v
    simp only [SimpleGraph.weightedAdjMatrix_apply, weightMatrix_apply, edgeWeight_mk]
    split_ifs with h
    · rfl
    · simp only [supportGraph_adj] at h
      exact (le_antisymm (not_lt.mp h) (G.weight_nonneg u v)).symm
  have hsub : G.laplacianSub {r} =
      ((G.supportGraph.weightedAdjMatrix G.edgeWeight).laplacian.submatrix
        (Subtype.val : {v : V // v ≠ r} → V) Subtype.val).submatrix e e := by
    ext x y
    simp only [laplacianSub_apply, Matrix.submatrix_apply, hwa, ← G.laplacian_eq_matrixLaplacian]
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self,
    SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree]
  rw [← finsum_subtype_eq_finsum_cond]
  let eTree : {T : SimpleGraph V // T ≤ G.supportGraph ∧ T.IsTree} ≃ G.SpanningTree :=
    { toFun := fun T ↦ ⟨T.1, T.2.1, T.2.2⟩
      invFun := fun T ↦ ⟨T.graph, T.le_support, T.isTree⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← finsum_comp_equiv eTree.symm, finsum_eq_sum_of_fintype]
  unfold totalTreeWeight
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  dsimp only [eTree, Equiv.coe_fn_symm_mk]
  unfold subgraphWeight
  have hprod : ∏ᶠ a ∈ T.graph.edgeSet, G.edgeWeight a =
      ∏ a ∈ T.graph.edgeFinset, G.edgeWeight a := by
    rw [← SimpleGraph.coe_edgeFinset, finprod_mem_coe_finset]
  convert hprod

/-- **Kirchhoff's Current Law (KCL)** for any walk `w` from `u` to `v`: the net outgoing signed
flow at `x` equals `1_{x = u} - 1_{x = v}`. -/
theorem sum_walkSign {T : SimpleGraph V} {u v : V} (w : T.Walk u v) (x : V) :
    ∑ y : V, walkSign w x y = (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  induction w with
  | nil => simp [walkSign]
  | @cons a b c _ tail ih =>
    simp only [walkSign, Finset.sum_add_distrib, Finset.sum_sub_distrib, ih]
    have h1 : ∑ y : V, (if a = x ∧ b = y then (1 : ℝ) else 0) = if x = a then 1 else 0 := by
      by_cases hax : x = a
      · subst hax
        simp only [true_and, ite_true]
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hyb; simp [Ne.symm hyb]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      · have hax' : a ≠ x := Ne.symm hax
        simp [hax, hax']
    have h2 : ∑ y : V, (if b = x ∧ a = y then (1 : ℝ) else 0) = if x = b then 1 else 0 := by
      by_cases hbx : x = b
      · subst hbx
        simp only [true_and, ite_true]
        rw [Finset.sum_eq_single a]
        · simp
        · intro y _ hya; simp [Ne.symm hya]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · have hbx' : b ≠ x := Ne.symm hbx
        simp [hbx, hbx']
    rw [h1, h2]
    ring

/-- KCL for `treePathSign`. -/
theorem sum_treePathSign (T : SimpleGraph V) (hT : T.IsTree) (u v x : V) :
    ∑ y : V, treePathSign T hT u v x y = (if x = u then 1 else 0) - (if x = v then 1 else 0) :=
  sum_walkSign (uniqueTreePath T hT u v) x

omit [DecidableEq V] in
private lemma sum_pos_trees_eq_weight_mul_sum_twoForests (G : WeightedGraph V) (u v x y : V)
    [Fintype {F : SimpleGraph V // G.IsSpanningTwoForest u v F}] :
    (∑ T : G.SpanningTree,
      @ite ℝ (T.graph.Adj x y ∧ (T.graph.deleteEdges {s(x, y)}).Reachable u x ∧
          (T.graph.deleteEdges {s(x, y)}).Reachable v y)
        (Classical.propDecidable _) (G.subgraphWeight T.graph) 0) =
    G.weight x y *
      (∑ F : {F : SimpleGraph V // G.IsSpanningTwoForest u v F},
        @ite ℝ (F.1.Reachable u x ∧ F.1.Reachable v y)
          (Classical.propDecidable _) (G.subgraphWeight F.1) 0) := by
  classical
  have hdec : ∀ (P : Prop) [Decidable P] (a b : ℝ),
      @ite ℝ P (Classical.propDecidable P) a b = if P then a else b :=
    fun P _ a b ↦ by split_ifs <;> rfl
  simp_rw [hdec]
  by_cases hadjG : G.supportGraph.Adj x y
  · rw [Finset.mul_sum]
    have hne : x ≠ y := hadjG.ne
    let S₁ : Finset G.SpanningTree := Finset.univ.filter fun T ↦
      T.graph.Adj x y ∧ (T.graph.deleteEdges {s(x, y)}).Reachable u x ∧
        (T.graph.deleteEdges {s(x, y)}).Reachable v y
    let S₂ : Finset {F : SimpleGraph V // G.IsSpanningTwoForest u v F} :=
      Finset.univ.filter fun F ↦ F.1.Reachable u x ∧ F.1.Reachable v y
    have hLHS : (∑ T : G.SpanningTree,
        if T.graph.Adj x y ∧ (T.graph.deleteEdges {s(x, y)}).Reachable u x ∧
            (T.graph.deleteEdges {s(x, y)}).Reachable v y
        then G.subgraphWeight T.graph else 0) = ∑ T ∈ S₁, G.subgraphWeight T.graph := by
      rw [Finset.sum_filter]
    have hRHS : (∑ F : {F : SimpleGraph V // G.IsSpanningTwoForest u v F},
        G.weight x y * (if F.1.Reachable u x ∧ F.1.Reachable v y
          then G.subgraphWeight F.1 else 0)) =
        ∑ F ∈ S₂, G.weight x y * G.subgraphWeight F.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      split_ifs <;> ring
    rw [hLHS, hRHS]
    refine Finset.sum_bij
      (fun T hT ↦
        ⟨T.graph.deleteEdges {s(x, y)}, by
          have hcond := (Finset.mem_filter.mp hT).2
          obtain ⟨hnotxy, hsplit⟩ := deleteEdges_tree_split T.isTree hcond.1
          refine ⟨(SimpleGraph.deleteEdges_le _).trans T.le_support,
            T.isTree.isAcyclic.anti (SimpleGraph.deleteEdges_le _), ?_, fun z ↦ ?_⟩
          · intro huv
            exact hnotxy (hcond.2.1.symm.trans (huv.trans hcond.2.2))
          · rcases hsplit z with hxz | hyz
            · exact Or.inl (hcond.2.1.trans hxz)
            · exact Or.inr (hcond.2.2.trans hyz)⟩)
      (fun T hT ↦ by
        have hcond := (Finset.mem_filter.mp hT).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2.1, hcond.2.2⟩)
      (fun T₁ hT₁ T₂ hT₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hT₁).2.1
        have h2 := (Finset.mem_filter.mp hT₂).2.1
        have hdel : T₁.graph.deleteEdges {s(x, y)} = T₂.graph.deleteEdges {s(x, y)} :=
          congrArg Subtype.val heq
        apply SpanningTree.ext
        ext a b
        by_cases hab : s(a, b) = s(x, y)
        · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact iff_of_true h1 h2
          · exact iff_of_true h1.symm h2.symm
        · have hiff := congrArg (fun H : SimpleGraph V ↦ H.Adj a b) hdel
          simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hab, not_false_eq_true,
            and_true] at hiff
          exact eq_iff_iff.mp hiff)
      (fun F hF ↦ by
        have hcond := (Finset.mem_filter.mp hF).2
        have hnotxy : ¬F.1.Reachable x y := fun hxy ↦
          F.2.2.2.1 (hcond.1.trans (hxy.trans hcond.2.symm))
        have hnadj : ¬F.1.Adj x y := fun h ↦ hnotxy h.reachable
        let T : SimpleGraph V := F.1 ⊔ SimpleGraph.edge x y
        have hT_le : T ≤ G.supportGraph := sup_le F.2.1 (by
          intro a b hab
          simp only [SimpleGraph.edge_adj] at hab
          rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadjG
          · exact hadjG.symm)
        have hT_acyc : T.IsAcyclic := F.2.2.1.sup_edge_of_not_reachable hnotxy
        have hadjT : T.Adj x y := Or.inr (by simp [SimpleGraph.edge_adj, hne])
        have hT_conn : T.Connected := by
          have : Nonempty V := ⟨u⟩
          refine SimpleGraph.Connected.mk fun a b ↦ ?_
          have hT_uv : T.Reachable u v :=
            (hcond.1.mono le_sup_left).trans
              (hadjT.reachable.trans (hcond.2.symm.mono le_sup_left))
          have hreach_u : ∀ z : V, T.Reachable u z := fun z ↦ by
            rcases F.2.2.2.2 z with huz | hvz
            · exact huz.mono le_sup_left
            · exact hT_uv.trans (hvz.mono le_sup_left)
          exact (hreach_u a).symm.trans (hreach_u b)
        have hdel : T.deleteEdges {s(x, y)} = F.1 := by
          ext a b
          simp only [T, SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
            Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · rintro ⟨h1 | ⟨h2, _⟩, hne'⟩
            · exact h1
            · exact False.elim (hne' h2)
          · intro hFab
            refine ⟨Or.inl hFab, ?_⟩
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hnadj hFab
            · exact hnadj hFab.symm
        refine ⟨⟨T, hT_le, ⟨hT_conn, hT_acyc⟩⟩, ?_, Subtype.ext hdel⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjT, ?_, ?_⟩
        · rw [hdel]; exact hcond.1
        · rw [hdel]; exact hcond.2)
      (fun T hT ↦ G.subgraphWeight_eq_weight_mul_deleteEdges (Finset.mem_filter.mp hT).2.1)
  · have hw0 : G.weight x y = 0 := by
      simp only [supportGraph_adj] at hadjG
      exact le_antisymm (not_lt.mp hadjG) (G.weight_nonneg x y)
    rw [hw0, zero_mul]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    have hnot : ¬T.graph.Adj x y := fun h ↦ hadjG (T.le_support h)
    simp [hnot]

/-- **Kirchhoff's potential identity**: for any connected weighted graph `G` and any `u, v : V`,
there exists a potential `φ : V → ℝ` solving `L φ = e_u - e_v` such that on every edge `(x, y)`
with `G.weight x y > 0`, `φ x - φ y = (1 / G.weight x y) * E_{T ~ μ_G}[σ_T(u, v; x, y)]`. -/
theorem exists_kirchhoff_potential {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    (u v : V) :
    ∃ φ : V → ℝ,
      G.laplacian *ᵥ φ = Pi.single u (1 : ℝ) - Pi.single v 1 ∧
      ∀ x y : V,
        G.weight x y * (φ x - φ y) =
          ∑ T : G.SpanningTree,
            (G.spanningTreePMF hconn T).toReal * treePathSign T.graph T.isTree u v x y := by
  classical
  let _ : Fintype {F : SimpleGraph V // G.IsSpanningTwoForest u v F} := Fintype.ofFinite _
  have hZpos : 0 < G.totalTreeWeight := G.totalTreeWeight_pos hconn
  let φ : V → ℝ := fun x ↦
    (1 / G.totalTreeWeight) *
      ∑ F : {F : SimpleGraph V // G.IsSpanningTwoForest u v F},
        if F.1.Reachable u x then G.subgraphWeight F.1 else 0
  have hedge : ∀ x y : V,
      G.weight x y * (φ x - φ y) =
        ∑ T : G.SpanningTree,
          (G.spanningTreePMF hconn T).toReal * treePathSign T.graph T.isTree u v x y := by
    intro x y
    have hdiff : φ x - φ y =
        (1 / G.totalTreeWeight) *
          ((∑ F : {F : SimpleGraph V // G.IsSpanningTwoForest u v F},
              if F.1.Reachable u x ∧ F.1.Reachable v y then G.subgraphWeight F.1 else 0) -
            (∑ F : {F : SimpleGraph V // G.IsSpanningTwoForest u v F},
              if F.1.Reachable u y ∧ F.1.Reachable v x then G.subgraphWeight F.1 else 0)) := by
      dsimp only [φ]
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have hnotuv : ¬F.1.Reachable u v := F.2.2.2.1
      have hcov := F.2.2.2.2
      rcases hcov x with hux | hvx <;> rcases hcov y with huy | hvy
      · have hnotvx : ¬F.1.Reachable v x := fun h ↦ hnotuv (hux.trans h.symm)
        have hnotvy : ¬F.1.Reachable v y := fun h ↦ hnotuv (huy.trans h.symm)
        simp [hux, huy, hnotvx, hnotvy]
      · have hnotuy : ¬F.1.Reachable u y := fun h ↦ hnotuv (h.trans hvy.symm)
        simp [hux, hvy, hnotuy]
      · have hnotux : ¬F.1.Reachable u x := fun h ↦ hnotuv (h.trans hvx.symm)
        simp [huy, hvx, hnotux]
      · have hnotux : ¬F.1.Reachable u x := fun h ↦ hnotuv (h.trans hvx.symm)
        have hnotuy : ¬F.1.Reachable u y := fun h ↦ hnotuv (h.trans hvy.symm)
        simp [hnotux, hnotuy]
    have hdec : ∀ (P : Prop) [Decidable P] (a b : ℝ),
        @ite ℝ P (Classical.propDecidable P) a b = if P then a else b :=
      fun P _ a b ↦ by split_ifs <;> rfl
    have h1 := G.sum_pos_trees_eq_weight_mul_sum_twoForests u v x y
    have h2 := G.sum_pos_trees_eq_weight_mul_sum_twoForests u v y x
    simp_rw [hdec] at h1 h2
    have h2' : (∑ T : G.SpanningTree,
          if T.graph.Adj x y ∧ (T.graph.deleteEdges {s(x, y)}).Reachable u y ∧
              (T.graph.deleteEdges {s(x, y)}).Reachable v x
          then G.subgraphWeight T.graph else 0) =
        G.weight x y *
          (∑ F : {F : SimpleGraph V // G.IsSpanningTwoForest u v F},
            if F.1.Reachable u y ∧ F.1.Reachable v x then G.subgraphWeight F.1 else 0) := by
      rw [G.weight_symm x y]
      convert h2 using 2 with T
      simp only [SimpleGraph.adj_comm, Sym2.eq_swap]
    have hmul : G.weight x y * (φ x - φ y) =
        (1 / G.totalTreeWeight) *
          ((∑ T : G.SpanningTree,
              if T.graph.Adj x y ∧ (T.graph.deleteEdges {s(x, y)}).Reachable u x ∧
                  (T.graph.deleteEdges {s(x, y)}).Reachable v y
              then G.subgraphWeight T.graph else 0) -
            (∑ T : G.SpanningTree,
              if T.graph.Adj x y ∧ (T.graph.deleteEdges {s(x, y)}).Reachable u y ∧
                  (T.graph.deleteEdges {s(x, y)}).Reachable v x
              then G.subgraphWeight T.graph else 0)) := by
      rw [hdiff, h1, h2']
      ring
    rw [hmul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [G.spanningTreePMF_apply_toReal hconn T]
    by_cases hadjT : T.graph.Adj x y
    · have hsign := treePathSign_eq_of_adj T.isTree hadjT (u := u) (v := v)
      dsimp only at hsign
      rw [hsign]
      by_cases hP1 : (T.graph.deleteEdges {s(x, y)}).Reachable u x ∧
          (T.graph.deleteEdges {s(x, y)}).Reachable v y <;>
        by_cases hP2 : (T.graph.deleteEdges {s(x, y)}).Reachable u y ∧
            (T.graph.deleteEdges {s(x, y)}).Reachable v x <;>
        simp [hadjT, hP1, hP2] <;> ring
    · rw [treePathSign_eq_zero_of_not_adj T.graph T.isTree hadjT]
      simp [hadjT]
  refine ⟨φ, ?_, hedge⟩
  ext x
  rw [G.laplacian_mulVec_apply φ x, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp_rw [hedge x]
  rw [Finset.sum_comm]
  have hsum : ∀ T : G.SpanningTree,
      ∑ y : V, (G.spanningTreePMF hconn T).toReal * treePathSign T.graph T.isTree u v x y =
        (G.spanningTreePMF hconn T).toReal *
          ((if x = u then 1 else 0) - (if x = v then 1 else 0)) := by
    intro T
    rw [← Finset.mul_sum, sum_treePathSign]
  simp_rw [hsum, ← Finset.sum_mul]
  have hpmf1 : ∑ T : G.SpanningTree, (G.spanningTreePMF hconn T).toReal = 1 := by
    simp_rw [G.spanningTreePMF_apply_toReal hconn]
    rw [← Finset.sum_div]
    change G.totalTreeWeight / G.totalTreeWeight = 1
    exact div_self hZpos.ne'
  rw [hpmf1, one_mul]

/-- **Kirchhoff's weighted signed-path theorem**: for ANY walk `p : G.supportGraph.Walk u v` in a
connected weighted graph `G`, the expectation of `signedPathEstimator G p T` over `T ~ μ_G` equals
the effective resistance `G.effRes u v`. -/
theorem kirchhoff_signedPath_expect {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    {u v : V} (p : G.supportGraph.Walk u v) :
    (∑ T : G.SpanningTree,
      (G.spanningTreePMF hconn T).toReal * G.signedPathEstimator p T) =
      G.effRes u v := by
  obtain ⟨φ, hφ, hedge⟩ := G.exists_kirchhoff_potential hconn u v
  rw [G.effRes_eq_sub_of_laplacian_mulVec hconn hφ]
  have htele : ∀ {a b : V} (w : G.supportGraph.Walk a b),
      (w.darts.map fun d ↦ φ d.fst - φ d.snd).sum = φ a - φ b := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y c _ tail ih =>
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
      ring
  have hdart : ∀ d ∈ p.darts,
      (∑ T : G.SpanningTree,
        (G.spanningTreePMF hconn T).toReal *
          (treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd)) =
        φ d.fst - φ d.snd := by
    intro d hd
    have hwpos : 0 < G.weight d.fst d.snd := by
      simpa [supportGraph_adj] using d.adj
    have hdiv : ∑ T : G.SpanningTree,
          (G.spanningTreePMF hconn T).toReal *
            (treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd) =
        (∑ T : G.SpanningTree,
          (G.spanningTreePMF hconn T).toReal * treePathSign T.graph T.isTree u v d.fst d.snd) /
          G.weight d.fst d.snd := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hdiv, ← hedge d.fst d.snd, mul_div_cancel_left₀ _ hwpos.ne']
  have hsum_list : ∀ (L : List G.supportGraph.Dart),
      (∀ d ∈ L, d ∈ p.darts) →
      ∑ T : G.SpanningTree,
        (G.spanningTreePMF hconn T).toReal *
          (L.map fun d ↦ treePathSign T.graph T.isTree u v d.fst d.snd / G.weight d.fst d.snd).sum =
        (L.map fun d ↦ φ d.fst - φ d.snd).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [hdart d (hL d List.mem_cons_self),
        ih (fun d' hd' ↦ hL d' (List.mem_cons_of_mem d hd'))]
  unfold signedPathEstimator
  rw [hsum_list p.darts (fun _ h ↦ h), htele p]

omit [DecidableEq V] in
/-- **Kirchhoff's weighted edge-inclusion theorem**: for every edge `(u, v)` of a connected
weighted graph `G`, the probability that `{u, v}` belongs to a random spanning tree `T ~ μ_G`
equals `G.weight u v * G.effRes u v`. -/
theorem kirchhoff_edge_prob {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    {u v : V} (huv : G.supportGraph.Adj u v) :
    (∑ T : G.SpanningTree,
      (G.spanningTreePMF hconn T).toReal *
        (@ite ℝ (T.graph.Adj u v) (Classical.propDecidable _) 1 0)) =
      G.weight u v * G.effRes u v := by
  classical
  have hwpos : 0 < G.weight u v := by simpa [supportGraph_adj] using huv
  have hspec := G.kirchhoff_signedPath_expect hconn (SimpleGraph.Walk.cons huv .nil)
  have hsign : ∀ T : G.SpanningTree,
      treePathSign T.graph T.isTree u v u v = if T.graph.Adj u v then 1 else 0 := by
    intro T
    by_cases hT : T.graph.Adj u v
    · have h := treePathSign_eq_of_adj T.isTree hT (u := u) (v := v)
      dsimp only at h
      have hnot := (deleteEdges_tree_split T.isTree hT).1
      have h2 : ¬((T.graph.deleteEdges {s(u, v)}).Reachable u v ∧
          (T.graph.deleteEdges {s(u, v)}).Reachable v u) := fun hp ↦ hnot hp.1
      rw [h]
      simp [h2, hT]
    · rw [treePathSign_eq_zero_of_not_adj T.graph T.isTree hT]
      simp [hT]
  have hsimp : ∑ T : G.SpanningTree,
        (G.spanningTreePMF hconn T).toReal *
          G.signedPathEstimator (SimpleGraph.Walk.cons huv .nil) T =
      (∑ T : G.SpanningTree,
        (G.spanningTreePMF hconn T).toReal * (if T.graph.Adj u v then (1 : ℝ) else 0)) /
        G.weight u v := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    unfold signedPathEstimator
    simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsign T]
    ring
  rw [hsimp] at hspec
  have hmul := congrArg (fun x ↦ G.weight u v * x) hspec
  simpa [mul_div_cancel₀ _ hwpos.ne'] using hmul

/-! ### 4. Proposition 3 (`prop:unbiased`, `main.tex:669-674`) -/

omit [DecidableEq V] in
/-- Exact pivot-edge inclusion probability in `G_⋆`:
`P_{T ~ μ_{G_⋆}}({u⋆, v} ∈ T) = r_{G_⋆}(u⋆, v)`. -/
theorem augmented_pivot_edge_prob (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    (∑ T : (G.augmentedGraph α hα).SpanningTree,
      ((G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα) T).toReal *
        (@ite ℝ (T.graph.Adj none (some v)) (Classical.propDecidable _) 1 0)) =
      (G.augmentedGraph α hα).effRes none (some v) := by
  have h := (G.augmentedGraph α hα).kirchhoff_edge_prob (G.augmentedGraph_connected α hα)
    (G.augmentedGraph_adj_pivot α hα v)
  simpa [augmentedGraph_weight_none_some] using h

/-- Exact pivot-edge inclusion probability equals the forest matrix diagonal `Ω_α[v, v]`. -/
theorem augmented_pivot_edge_prob_eq_forestMatrix_diag (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    (v : V) :
    (∑ T : (G.augmentedGraph α hα).SpanningTree,
      ((G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα) T).toReal *
        (@ite ℝ (T.graph.Adj none (some v)) (Classical.propDecidable _) 1 0)) =
      G.forestMatrix α v v := by
  rw [G.augmented_pivot_edge_prob hα v, G.augmented_effRes_pivot hα v]

/-- Empirical average `R[v] / τ` of the pivot edge `{u⋆, v}` across `τ` independent spanning trees
of `G_⋆` (Algorithm 1 Lines 9–10, `main.tex:635-638`). -/
noncomputable def ustPivotAvg (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (τ : ℕ)
    (samples : Fin τ → (G.augmentedGraph α hα).SpanningTree) (v : V) : ℝ :=
  (∑ i : Fin τ,
    @ite ℝ ((samples i).graph.Adj none (some v)) (Classical.propDecidable _) 1 0) / (τ : ℝ)

omit [Fintype V] [DecidableEq V] in
/-- Expansion of `ustPivotAvg`. -/
theorem ustPivotAvg_eq (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (τ : ℕ)
    (samples : Fin τ → (G.augmentedGraph α hα).SpanningTree) (v : V) :
    G.ustPivotAvg hα τ samples v =
      (∑ i : Fin τ,
        @ite ℝ ((samples i).graph.Adj none (some v)) (Classical.propDecidable _) 1 0) /
        (τ : ℝ) := by
  rfl

omit [DecidableEq V] in
/-- **Proposition 3** (`prop:unbiased`, `main.tex:669-674`): for every `τ ≥ 1` and every `v ∈ V`,
the relative frequency `R[v] / τ` of the pivot edge `{u⋆, v}` in `τ` independent UST samples of
`G_⋆` is an unbiased estimator of `r_{G_⋆}(u⋆, v)` (which equals `Ω_α[v, v]`). -/
theorem ustPivotAvg_unbiased (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) {τ : ℕ} (hτ : 0 < τ)
    (v : V) :
    let p := (G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα)
    (∑ samples : Fin τ → (G.augmentedGraph α hα).SpanningTree,
      (Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p) samples).toReal *
        G.ustPivotAvg hα τ samples v) =
      (G.augmentedGraph α hα).effRes none (some v) := by
  classical
  intro p
  set ind : (G.augmentedGraph α hα).SpanningTree → ℝ :=
    fun T ↦ if T.graph.Adj none (some v) then 1 else 0
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hsum : (∑ samples : Fin τ → (G.augmentedGraph α hα).SpanningTree,
        (Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p) samples).toReal *
          G.ustPivotAvg hα τ samples v) =
      (∑ samples : Fin τ → (G.augmentedGraph α hα).SpanningTree,
        (Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p) samples).toReal *
          ∑ i : Fin τ, ind (samples i)) / (τ : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun samples _ ↦ ?_
    unfold ustPivotAvg
    ring
  rw [hsum, Cslib.Probability.PMF.sum_pi_mul_sum (p := fun _ : Fin τ ↦ p)
    (score := fun _ T ↦ ind T)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hτ_pos.ne']
  exact G.augmented_pivot_edge_prob hα v

/-! ### 5. Resistance-Distance Bounds (for Proposition 1) -/

omit [DecidableEq V] in
/-- On a connected graph with edge weights `≥ 1`, effective resistance is bounded above by graph
distance: `G.effRes u v ≤ G.supportGraph.dist u v`. -/
theorem effRes_le_dist_of_one_le_weight {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y) (u v : V) :
    G.effRes u v ≤ (G.supportGraph.dist u v : ℝ) := by
  classical
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [← G.kirchhoff_signedPath_expect hconn p, ← hp]
  have hle : ∑ T : G.SpanningTree,
        (G.spanningTreePMF hconn T).toReal * G.signedPathEstimator p T ≤
      ∑ T : G.SpanningTree, (G.spanningTreePMF hconn T).toReal * (p.length : ℝ) := by
    refine Finset.sum_le_sum fun T _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact (le_abs_self _).trans (G.abs_signedPathEstimator_le_length hw1 p T)
  have hpmf1 : ∑ T : G.SpanningTree, (G.spanningTreePMF hconn T).toReal = 1 := by
    have hZpos := G.totalTreeWeight_pos hconn
    simp_rw [G.spanningTreePMF_apply_toReal hconn]
    rw [← Finset.sum_div]
    change G.totalTreeWeight / G.totalTreeWeight = 1
    exact div_self hZpos.ne'
  rw [← Finset.sum_mul, hpmf1, one_mul] at hle
  exact hle

omit [DecidableEq V] in
/-- On a connected graph with edge weights `≥ 1`, `G.effRes u v ≤ G.eccentricity u`. -/
theorem effRes_le_eccentricity_of_one_le_weight {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected)
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y) (u v : V) :
    G.effRes u v ≤ (G.eccentricity u : ℝ) :=
  (G.effRes_le_dist_of_one_le_weight hconn hw1 u v).trans
    (Nat.cast_le.mpr (G.dist_le_eccentricity u v))

/-! ### 6. Wilson's Algorithm Expected Steps and Proposition 4 (`prop:ust-wilson-time`) -/

/-- Weighted random-walk transition matrix `P_{-r}` killed upon hitting root `r`:
`P_{-r}[x, y] = w(x, y) / deg(x)` for `x, y ∈ V \ {r}`. -/
noncomputable def rwTransitionSub (G : WeightedGraph V) (r : V) :
    Matrix {v : V // v ∉ ({r} : Finset V)} {v : V // v ∉ ({r} : Finset V)} ℝ :=
  Matrix.of fun x y ↦ G.weight x.1 y.1 / G.weightedDegree x.1

/-- Fundamental factorization `D_{-r} * (I - P_{-r}) = L_{-{r}}`. -/
theorem diagonal_weightedDegree_mul_one_sub_rwTransitionSub {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (r : V) :
    Matrix.diagonal (fun x : {v : V // v ∉ ({r} : Finset V)} ↦ G.weightedDegree x.1) *
        (1 - G.rwTransitionSub r) =
      G.laplacianSub {r} := by
  ext x y
  have hxne : x.1 ≠ r := by simpa using x.2
  have hdpos : 0 < G.weightedDegree x.1 := G.weightedDegree_pos_of_ne hconn hxne
  simp only [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply, rwTransitionSub,
    Matrix.of_apply, laplacianSub_apply, laplacian_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [G.weight_self]
  · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    simp only [hxy, hxy', ite_false, zero_sub, mul_neg, mul_div_cancel₀ _ hdpos.ne']

/-- `I - P_{-r}` is invertible for every connected weighted graph `G` and root `r`. -/
theorem isUnit_one_sub_rwTransitionSub {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    (r : V) :
    IsUnit (1 - G.rwTransitionSub r) := by
  have hL_unit : IsUnit (G.laplacianSub {r}) :=
    G.isUnit_laplacianSub hconn (Finset.singleton_nonempty r)
  have hfac := G.diagonal_weightedDegree_mul_one_sub_rwTransitionSub hconn r
  have hprod_unit : IsUnit
      (Matrix.diagonal (fun x : {v : V // v ∉ ({r} : Finset V)} ↦ G.weightedDegree x.1) *
        (1 - G.rwTransitionSub r)) := hfac.symm ▸ hL_unit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero] at hprod_unit
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact right_ne_zero_of_mul hprod_unit

/-- Exact inverse formula for the Markov-chain Green's function:
`(I - P_{-r})⁻¹ = (L_{-{r}})⁻¹ * D_{-r}`. -/
theorem one_sub_rwTransitionSub_inv_eq {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    (r : V) :
    (1 - G.rwTransitionSub r)⁻¹ =
      (G.laplacianSub {r})⁻¹ *
        Matrix.diagonal (fun x : {v : V // v ∉ ({r} : Finset V)} ↦ G.weightedDegree x.1) := by
  have hunit := G.isUnit_one_sub_rwTransitionSub hconn r
  have hLunit := G.isUnit_laplacianSub hconn (Finset.singleton_nonempty r)
  have hmul : ((G.laplacianSub {r})⁻¹ *
        Matrix.diagonal (fun x : {v : V // v ∉ ({r} : Finset V)} ↦ G.weightedDegree x.1)) *
      (1 - G.rwTransitionSub r) = 1 := by
    rw [Matrix.mul_assoc, G.diagonal_weightedDegree_mul_one_sub_rwTransitionSub hconn r,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hLunit)]
  calc
    (1 - G.rwTransitionSub r)⁻¹ = 1 * (1 - G.rwTransitionSub r)⁻¹ := (Matrix.one_mul _).symm
    _ = (((G.laplacianSub {r})⁻¹ *
            Matrix.diagonal (fun x : {v : V // v ∉ ({r} : Finset V)} ↦ G.weightedDegree x.1)) *
          (1 - G.rwTransitionSub r)) * (1 - G.rwTransitionSub r)⁻¹ := by rw [hmul]
    _ = ((G.laplacianSub {r})⁻¹ *
          Matrix.diagonal (fun x : {v : V // v ∉ ({r} : Finset V)} ↦ G.weightedDegree x.1)) *
          ((1 - G.rwTransitionSub r) * (1 - G.rwTransitionSub r)⁻¹) := Matrix.mul_assoc _ _ _
    _ = (G.laplacianSub {r})⁻¹ *
          Matrix.diagonal (fun x : {v : V // v ∉ ({r} : Finset V)} ↦ G.weightedDegree x.1) := by
            rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit),
              Matrix.mul_one]

/-- Every entry of `(I - P_{-r})⁻¹` is nonnegative. -/
theorem one_sub_rwTransitionSub_inv_nonneg {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (r : V) (x y : {v : V // v ∉ ({r} : Finset V)}) :
    0 ≤ (1 - G.rwTransitionSub r)⁻¹ x y := by
  rw [G.one_sub_rwTransitionSub_inv_eq hconn r, Matrix.mul_diagonal]
  exact mul_nonneg (G.laplacianSub_inv_entry_nonneg hconn (Finset.singleton_nonempty r) x y)
    (G.weightedDegree_nonneg y.1)

private lemma rwTransitionSub_pow_nonneg (G : WeightedGraph V) (r : V) (k : ℕ)
    (x y : {v : V // v ∉ ({r} : Finset V)}) :
    0 ≤ ((G.rwTransitionSub r) ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) ?_
    simp only [rwTransitionSub, Matrix.of_apply]
    exact div_nonneg (G.weight_nonneg z.1 y.1) (G.weightedDegree_nonneg z.1)

/-- Exact Neumann series for the killed random walk Green's function: for every `x, y ∈ V \ {r}`,
the expected number of visits to `y` before hitting `r` starting from `x`,
`∑' k, (P_{-r} ^ k) x y`, converges and equals `((I - P_{-r})⁻¹) x y`. -/
theorem tsum_rwTransitionSub_pow_eq_inv {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    (r : V) (x y : {v : V // v ∉ ({r} : Finset V)}) :
    HasSum (fun k : ℕ ↦ ((G.rwTransitionSub r) ^ k) x y) ((1 - G.rwTransitionSub r)⁻¹ x y) := by
  set P := G.rwTransitionSub r
  set M := (1 - P)⁻¹
  have hunit := G.isUnit_one_sub_rwTransitionSub hconn r
  have hMP : M * (1 - P) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
  have hpartial : ∀ N : ℕ, (∑ k ∈ Finset.range N, P ^ k) = M - M * P ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : M * P ^ N - M * P ^ (N + 1) = P ^ N := by
        calc
          M * P ^ N - M * P ^ (N + 1) = M * P ^ N - M * (P * P ^ N) := by rw [pow_succ']
          _ = (M * (1 - P)) * P ^ N := by
                rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
          _ = P ^ N := by rw [hMP, Matrix.one_mul]
      calc
        M - M * P ^ N + P ^ N = M - M * P ^ N + (M * P ^ N - M * P ^ (N + 1)) := by rw [hstep]
        _ = M - M * P ^ (N + 1) := by abel
  have hsum_entry : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (P ^ k) x y) = M x y - (M * P ^ N) x y := by
    intro N
    have h := congr_fun (congr_fun (hpartial N) x) y
    simpa [Matrix.sum_apply, Matrix.sub_apply] using h
  have hMP_nn : ∀ N a b, 0 ≤ (M * P ^ N) a b := fun N a b ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (G.one_sub_rwTransitionSub_inv_nonneg hconn r a z)
        (G.rwTransitionSub_pow_nonneg r N z b)
  have hsummable : ∀ a b, Summable (fun k : ℕ ↦ (P ^ k) a b) := by
    intro a b
    refine summable_of_sum_range_le (c := M a b)
      (fun k ↦ G.rwTransitionSub_pow_nonneg r k a b) fun N ↦ ?_
    have h := congr_fun (congr_fun (hpartial N) a) b
    simp only [Matrix.sum_apply, Matrix.sub_apply] at h
    linarith [hMP_nn N a b]
  have htend_P : ∀ z, Filter.Tendsto (fun N : ℕ ↦ (P ^ N) z y) Filter.atTop (nhds 0) :=
    fun z ↦ (hsummable z y).tendsto_atTop_zero
  have htend_MP : Filter.Tendsto (fun N : ℕ ↦ (M * P ^ N) x y) Filter.atTop (nhds 0) := by
    simp_rw [Matrix.mul_apply]
    have hsum_tend : ∀ S : Finset {v : V // v ∉ ({r} : Finset V)},
        Filter.Tendsto (fun N : ℕ ↦ ∑ z ∈ S, M x z * (P ^ N) z y) Filter.atTop (nhds 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert z S' hz ih =>
        simp_rw [Finset.sum_insert hz]
        simpa using ((htend_P z).const_mul (M x z)).add ih
    exact hsum_tend Finset.univ
  change HasSum (fun k : ℕ ↦ (P ^ k) x y) (M x y)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ G.rwTransitionSub_pow_nonneg r k x y)]
  have hfun : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (P ^ k) x y) =
      (fun N : ℕ ↦ M x y - (M * P ^ N) x y) := funext hsum_entry
  rw [hfun]
  simpa using tendsto_const_nhds.sub htend_MP

/-- Expected number of random-walk steps in Wilson's algorithm rooted at `r` (Wilson 1996,
Theorem 2): the trace `tr((I - P_{-r})⁻¹)` of the killed random-walk Green's function. -/
noncomputable def wilsonExpectedSteps (G : WeightedGraph V) (r : V) : ℝ :=
  ((1 - G.rwTransitionSub r)⁻¹).trace

/-- Exact resistance formula for Wilson's algorithm expected step count:
`wilsonExpectedSteps G r = ∑_{v ∈ V \ {r}} deg_G(v) * r_G(r, v)` (Wilson 1996, Theorem 2;
Angriman et al. 2020, Lemma 10). -/
theorem wilsonExpectedSteps_eq_sum_weightedDegree_mul_effRes {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (r : V) :
    G.wilsonExpectedSteps r =
      ∑ v ∈ Finset.univ.erase r, G.weightedDegree v * G.effRes r v := by
  unfold wilsonExpectedSteps
  rw [G.one_sub_rwTransitionSub_inv_eq hconn r]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  simp_rw [G.laplacianSub_singleton_inv_diag hconn r, mul_comm (G.effRes r _)]
  rw [sum_subtype_notMem {r} (fun v ↦ G.weightedDegree v * G.effRes r v)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp

/-- **Proposition 4** (`prop:ust-wilson-time`, `main.tex:686-693`): for *every* weighted graph
`G` and `α ≥ 0` (no diameter restriction on `G` needed, since `G_⋆` always has pivot eccentricity
`1`), each call to Wilson's algorithm on `G_⋆` rooted at the universal pivot `u⋆ = none` takes at
most `α * vol(G) + n` expected random-walk steps. -/
theorem augmented_wilsonExpectedSteps_le (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).wilsonExpectedSteps none ≤ α * G.volume + (Fintype.card V : ℝ) := by
  rw [(G.augmentedGraph α hα).wilsonExpectedSteps_eq_sum_weightedDegree_mul_effRes
    (G.augmentedGraph_connected α hα) none]
  have herase : Finset.univ.erase (none : Option V) = Finset.univ.image some := by
    ext x
    cases x <;> simp
  rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  calc
    ∑ v : V, (G.augmentedGraph α hα).weightedDegree (some v) *
        (G.augmentedGraph α hα).effRes none (some v)
        = ∑ v : V, (α * G.weightedDegree v + 1) * G.forestMatrix α v v := by
            refine Finset.sum_congr rfl fun v _ ↦ by
              rw [G.augmentedGraph_weightedDegree_some α hα v, G.augmented_effRes_pivot hα v]
    _ ≤ ∑ v : V, (α * G.weightedDegree v + 1) * 1 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            refine mul_le_mul_of_nonneg_left (G.forestMatrix_diag_le_one hα v) ?_
            have := mul_nonneg hα (G.weightedDegree_nonneg v)
            linarith
    _ = α * G.volume + (Fintype.card V : ℝ) := by
            simp only [mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, G.volume_eq_sum_weightedDegree]

/-- General Wilson expected step bound (Angriman et al. 2020, Lemma 10; used in Proposition 1):
on any connected weighted graph `G` with all edge weights `≥ 1`, Wilson's algorithm rooted at `r`
takes at most `vol(G) * ecc(r)` expected steps. -/
theorem wilsonExpectedSteps_le_volume_mul_eccentricity {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected)
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y) (r : V) :
    G.wilsonExpectedSteps r ≤ G.volume * (G.eccentricity r : ℝ) := by
  rw [G.wilsonExpectedSteps_eq_sum_weightedDegree_mul_effRes hconn r]
  calc
    ∑ v ∈ Finset.univ.erase r, G.weightedDegree v * G.effRes r v
        ≤ ∑ v ∈ Finset.univ.erase r, G.weightedDegree v * (G.eccentricity r : ℝ) := by
            refine Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left
                (G.effRes_le_eccentricity_of_one_le_weight hconn hw1 r v)
                (G.weightedDegree_nonneg v)
    _ ≤ ∑ v : V, G.weightedDegree v * (G.eccentricity r : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r _) fun v _ _ ↦
              mul_nonneg (G.weightedDegree_nonneg v) (Nat.cast_nonneg _)
    _ = G.volume * (G.eccentricity r : ℝ) := by
            rw [← Finset.sum_mul, G.volume_eq_sum_weightedDegree]

end FiniteSpanningTrees

end WeightedGraph

end Papers.arxiv_2101_06192
