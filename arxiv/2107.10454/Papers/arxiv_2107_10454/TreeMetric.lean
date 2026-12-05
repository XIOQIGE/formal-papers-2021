module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import CslibFrontier.Algorithms.Lean.Euler.Circuit
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Tree Metrics and Exact Subtree Walk Bounds (`main.tex:501-509`)

This module constructs genuine weighted-tree pseudometric (and metric) spaces on top of
`PaperLib.Combinatorics.SimpleGraph.RootedTree` and proves the exact edge-multiplicity
characterization of tree walks (both lower bound and constructive Euler-tour upper bound via
`CslibFrontier.Algorithms.Lean.Euler.Circuit`) needed for the weighted-tree Segmented-TSP PTAS:

* `TreePt`, `treeDist`, `instPseudoMetricSpaceTreePt`, `instMetricSpaceTreePt`.
* `treeParentEdge`, `treeSegEdgeMult`, `mem_edges_uniquePath_iff_sector`: cut characterization of
  unique paths in a rooted tree.
* `TreeSubtreeValid`, `treeWalk_lower_bound`: every walk `W` from `a` to `b` has length at least
  `∑ u ∈ A \ {top}, treeSegEdgeMult hT o a b u * w (treeParentEdge hT o u)` for its rooted
  subtree hull `A` with top `top`.
* `exists_treeWalk_of_subtree`: constructive Euler-tour realization achieving exact equality
  `walkLen U = ∑ u ∈ A \ {top}, treeSegEdgeMult hT o a b u * w (treeParentEdge hT o u)`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators
open Cslib.Algorithms.Lean.Euler

/-! ### Weighted Tree Pseudometric and Metric Spaces -/

section WeightedTreeMetric

variable {V : Type*}

/-- Vertex carrier for a finite tree `T` equipped with nonnegative edge weights `w : Sym2 V → ℝ`. -/
@[ext]
structure TreePt (T : SimpleGraph V) (hT : T.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) where
  /-- Underlying tree vertex. -/
  val : V

instance instDecidableEqTreePt [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} : DecidableEq (TreePt T hT w hw) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ TreePt.ext h, fun h ↦ congrArg TreePt.val h⟩

instance instFintypeTreePt [Fintype V] {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} : Fintype (TreePt T hT w hw) :=
  Fintype.ofEquiv V ⟨TreePt.mk, TreePt.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Shortest-path distance on tree `T` with edge weights `w`: the weight sum of the unique simple
path between `u` and `v`. -/
noncomputable def treeDist (T : SimpleGraph V) (hT : T.IsTree) (w : Sym2 V → ℝ) (u v : V) : ℝ :=
  ((hT.uniquePath u v).edges.map w).sum

theorem treeDist_nonneg {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (u v : V) : 0 ≤ treeDist T hT w u v := by
  unfold treeDist
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact hw e

theorem treeDist_self {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ} (u : V) :
    treeDist T hT w u u = 0 := by
  simp [treeDist]

theorem treeDist_comm {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ} (u v : V) :
    treeDist T hT w u v = treeDist T hT w v u := by
  unfold treeDist
  rw [← hT.uniquePath_reverse u v, SimpleGraph.Walk.edges_reverse, List.map_reverse,
    List.sum_reverse]

private theorem list_sum_map_le_of_sublist {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hf a]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem treeDist_triangle {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (u v z : V) :
    treeDist T hT w u z ≤ treeDist T hT w u v + treeDist T hT w v z := by
  classical
  let p := (hT.uniquePath u v).append (hT.uniquePath v z)
  have hpath : p.bypass = hT.uniquePath u z := hT.uniquePath_eq_of_isPath p.bypass_isPath
  unfold treeDist
  rw [← hpath]
  calc (p.bypass.edges.map w).sum
      ≤ (p.edges.map w).sum := list_sum_map_le_of_sublist hw p.edges_bypass_sublist_edges
    _ = ((hT.uniquePath u v).edges.map w).sum + ((hT.uniquePath v z).edges.map w).sum := by
        simp [p, SimpleGraph.Walk.edges_append]

theorem treeDist_of_adj {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ}
    {u v : V} (huv : T.Adj u v) : treeDist T hT w u v = w s(u, v) := by
  let p : T.Walk u v := SimpleGraph.Walk.cons huv .nil
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p, huv.ne]
  have hEq : hT.uniquePath u v = p := (hT.uniquePath_eq_of_isPath hp).symm
  simp [treeDist, hEq, p]

/-- Genuine `PseudoMetricSpace` on `TreePt T hT w hw` given by weighted tree path distance. -/
noncomputable instance instPseudoMetricSpaceTreePt {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} : PseudoMetricSpace (TreePt T hT w hw) where
  dist a b := treeDist T hT w a.val b.val
  dist_self a := treeDist_self a.val
  dist_comm a b := treeDist_comm a.val b.val
  dist_triangle a b c := treeDist_triangle hw a.val b.val c.val

theorem treePt_dist_eq {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ}
    {hw : ∀ e, 0 ≤ w e} (a b : TreePt T hT w hw) :
    dist a b = treeDist T hT w a.val b.val := rfl

/-- When all tree edge weights are strictly positive, `treeDist` is a genuine `MetricSpace`. -/
theorem treeDist_pos_of_ne {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ}
    (hw_pos : ∀ e, 0 < w e) {u v : V} (hne : u ≠ v) : 0 < treeDist T hT w u v := by
  unfold treeDist
  have hne_edges : (hT.uniquePath u v).edges ≠ [] := by
    cases hp : hT.uniquePath u v with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  cases he : (hT.uniquePath u v).edges with
  | nil => exact absurd he hne_edges
  | cons e tl =>
    simp only [List.map_cons, List.sum_cons]
    have htl_nn : 0 ≤ (tl.map w).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨e', _, rfl⟩ := List.mem_map.mp hx
        exact (hw_pos e').le
    linarith [hw_pos e]

/-- Strict `MetricSpace` constructor on `TreePt` when every edge weight is strictly positive. -/
@[instance_reducible]
noncomputable def metricSpaceTreePt {T : SimpleGraph V} {hT : T.IsTree} {w : Sym2 V → ℝ}
    (hw_pos : ∀ e, 0 < w e) : MetricSpace (TreePt T hT w fun e ↦ (hw_pos e).le) :=
  { instPseudoMetricSpaceTreePt with
    eq_of_dist_eq_zero := fun {a b} h0 ↦ by
      by_contra hne
      have hval : a.val ≠ b.val := fun h ↦ hne (TreePt.ext h)
      have hpos := treeDist_pos_of_ne (T := T) (hT := hT) hw_pos hval
      change treeDist T hT w a.val b.val = 0 at h0
      linarith }

end WeightedTreeMetric

/-! ### Parent-Edge Cut Characterization in a Rooted Tree -/

section TreeCuts

variable {V : Type*}

/-- The unique parent edge `s(treeParent o u, u)` connecting a non-root vertex `u` to its parent
in tree `T` rooted at `o`. -/
noncomputable def treeParentEdge {T : SimpleGraph V} (hT : T.IsTree) (o u : V) : Sym2 V :=
  s(hT.treeParent o u, u)

/-- For a non-root vertex `u ≠ o`, `u` is uniquely determined by its parent edge
`treeParentEdge hT o u` (as the strictly deeper endpoint from `o`). -/
theorem treeParentEdge_inj {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    {u₁ u₂ : V} (hu₁ : u₁ ≠ o) (hu₂ : u₂ ≠ o)
    (heq : treeParentEdge hT o u₁ = treeParentEdge hT o u₂) : u₁ = u₂ := by
  have hc₁ := hT.isChild_treeParent hu₁
  have hc₂ := hT.isChild_treeParent hu₂
  have hlen₁ : T.vertexLength o u₁ = T.vertexLength o (hT.treeParent o u₁) + 1 :=
    hc₁.vertexLength_eq
  have hlen₂ : T.vertexLength o u₂ = T.vertexLength o (hT.treeParent o u₂) + 1 :=
    hc₂.vertexLength_eq
  unfold treeParentEdge at heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · rw [h1, h2] at hlen₁; omega

/-- Every edge `T.Adj x y` of a rooted tree is the parent edge of its deeper endpoint. -/
theorem exists_treeParentEdge_of_adj {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    {x y : V} (hxy : T.Adj x y) :
    ∃ u : V, u ≠ o ∧ s(x, y) = treeParentEdge hT o u := by
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hxy with h1 | h2
  · refine ⟨y, h1.ne_root, ?_⟩
    unfold treeParentEdge
    rw [hT.isAncestor_treeParent_of_isChild h1]
  · refine ⟨x, h2.ne_root, ?_⟩
    unfold treeParentEdge
    rw [hT.isAncestor_treeParent_of_isChild h2, Sym2.eq_swap]

/-- Fundamental cut parity lemma: along any tree walk `p` from `x` to `y`, the number of times `p`
traverses `treeParentEdge hT o u` (`u ≠ o`) is odd iff `x` and `y` lie on opposite sides of
`hT.sector o u`. -/
theorem count_treeParentEdge_mod_two {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    {u : V} (hu : u ≠ o) [DecidableEq V] :
    ∀ {x y : V} (p : T.Walk x y),
      p.edges.count (treeParentEdge hT o u) % 2 = 1 ↔
        (x ∈ hT.sector o u ↔ y ∉ hT.sector o u) := by
  intro x y p
  induction p with
  | nil => simp
  | @cons a b c hab p' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.count_cons, beq_iff_eq]
    by_cases hEq : s(a, b) = treeParentEdge hT o u
    · -- Edge `(a, b)` IS the parent edge of `u`, so membership in `sector o u` flips!
      have hflip : a ∈ hT.sector o u ↔ b ∉ hT.sector o u := by
        have hpar_not : hT.treeParent o u ∉ hT.sector o u :=
          hT.notMem_sector_of_isChild (hT.isChild_treeParent hu)
        have hu_in : u ∈ hT.sector o u := hT.self_mem_sector o u
        unfold treeParentEdge at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hpar_not, hu_in]
        · simp [hpar_not, hu_in]
      simp only [hEq, ↓reduceIte]
      have hmod : (p'.edges.count (treeParentEdge hT o u) + 1) % 2 = 1 ↔
          ¬(p'.edges.count (treeParentEdge hT o u) % 2 = 1) := by omega
      rw [hmod, ih]
      tauto
    · -- Edge `(a, b)` is not the parent edge of `u`, so `a, b` lie on the same side.
      have hsame : a ∈ hT.sector o u ↔ b ∈ hT.sector o u := by
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hab with h1 | h2
        · have hb_ne_o : b ≠ o := h1.ne_root
          have hpar_b : hT.treeParent o b = a := hT.isAncestor_treeParent_of_isChild h1
          have hb_ne_u : b ≠ u := fun hbu ↦ hEq (by
            subst hbu; unfold treeParentEdge; rw [hpar_b])
          rw [hT.mem_sector_iff, hT.mem_sector_iff,
            hT.isAncestor_iff_eq_or_isAncestor_treeParent hb_ne_o, hpar_b]
          simp [Ne.symm hb_ne_u]
        · have ha_ne_o : a ≠ o := h2.ne_root
          have hpar_a : hT.treeParent o a = b := hT.isAncestor_treeParent_of_isChild h2
          have ha_ne_u : a ≠ u := fun hau ↦ hEq (by
            subst hau; unfold treeParentEdge; rw [hpar_a, Sym2.eq_swap])
          rw [hT.mem_sector_iff, hT.mem_sector_iff,
            hT.isAncestor_iff_eq_or_isAncestor_treeParent ha_ne_o, hpar_a]
          simp [Ne.symm ha_ne_u]
      simp only [hEq, ↓reduceIte, add_zero]
      rw [ih, hsame]

/-- Cut characterization of unique paths: for `u ≠ o`, `treeParentEdge hT o u` lies on
`hT.uniquePath x y` iff `x` and `y` lie on opposite sides of `hT.sector o u`. -/
theorem mem_edges_uniquePath_iff_sector {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    {u : V} (hu : u ≠ o) (x y : V) :
    treeParentEdge hT o u ∈ (hT.uniquePath x y).edges ↔
      (x ∈ hT.sector o u ↔ y ∉ hT.sector o u) := by
  classical
  have hnd : (hT.uniquePath x y).edges.Nodup := (hT.uniquePath_isPath x y).edges_nodup
  rw [← count_treeParentEdge_mod_two hT o hu (hT.uniquePath x y)]
  by_cases hm : treeParentEdge hT o u ∈ (hT.uniquePath x y).edges
  · simp [List.Nodup.count hnd, hm]
  · rw [List.count_eq_zero.mpr hm]; simp [hm]

/-- Multiplicity of parent edge `e_u` in a minimum tree walk from `a` to `b` covering a subtree
containing `u`: `1` if `e_u` lies on the spine `uniquePath a b`, and `2` otherwise. -/
noncomputable def treeSegEdgeMult {T : SimpleGraph V} (hT : T.IsTree) (o a b u : V) : ℕ := by
  classical
  exact if treeParentEdge hT o u ∈ (hT.uniquePath a b).edges then 1 else 2

theorem treeSegEdgeMult_le_two {T : SimpleGraph V} (hT : T.IsTree) (o a b u : V) :
    treeSegEdgeMult hT o a b u ≤ 2 := by
  classical
  unfold treeSegEdgeMult
  split_ifs <;> omega

/-- Valid rooted subtree `A` inside `hT.sector o top` with top vertex `top ∈ A`: upward-closed
under `treeParent o`. -/
@[expose] def TreeSubtreeValid {T : SimpleGraph V} (hT : T.IsTree) (o top : V)
    (A : Finset V) : Prop :=
  top ∈ A ∧ (∀ u ∈ A, u ∈ hT.sector o top) ∧
    (∀ u ∈ A, u ≠ top → hT.treeParent o u ∈ A)

/-- Every vertex `u ∈ A` of a valid subtree with `u ≠ top` is strictly deeper than `top`, hence
`u ≠ o`. -/
theorem TreeSubtreeValid.ne_root {T : SimpleGraph V} {hT : T.IsTree} {o top : V}
    {A : Finset V} (hA : TreeSubtreeValid hT o top A) {u : V} (hu : u ∈ A) (hne : u ≠ top) :
    u ≠ o := by
  intro huo
  have hanc : hT.IsAncestor o top u := hT.mem_sector_iff.mp (hA.2.1 u hu)
  rw [huo] at hanc
  exact hne (huo.trans (hT.isAncestor_root_iff.mp hanc).symm)

end TreeCuts

/-! ### Exact Weighted-Tree Walk Lower Bound -/

section TreeWalkLowerBound

variable {V : Type*}

/-- Expand a list of `TreePt` vertices into the concatenated list of tree edges traversed along
unique paths between consecutive vertices. -/
private noncomputable def expandWalkEdges {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} : List (TreePt T hT w hw) → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: tl => (hT.uniquePath a.val b.val).edges ++ expandWalkEdges (b :: tl)

private theorem expandWalkEdges_sum {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (W : List (TreePt T hT w hw)) :
    ((expandWalkEdges W).map w).sum = walkLen W := by
  induction W with
  | nil => simp [expandWalkEdges]
  | cons a tl ih =>
    cases tl with
    | nil => simp [expandWalkEdges]
    | cons b tl' =>
      simp only [expandWalkEdges, List.map_append, List.sum_append, walkLen_cons_cons,
        treePt_dist_eq, treeDist]
      rw [ih]

private theorem expandWalkEdges_append_cons {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e}
    (p : List (TreePt T hT w hw)) (v : TreePt T hT w hw) (q : List (TreePt T hT w hw)) :
    expandWalkEdges (p ++ v :: q) = expandWalkEdges (p ++ [v]) ++ expandWalkEdges (v :: q) := by
  induction p with
  | nil => simp [expandWalkEdges]
  | cons a tl ih =>
    cases tl with
    | nil => simp [expandWalkEdges]
    | cons b tl' =>
      simp only [List.cons_append, expandWalkEdges, List.append_assoc]
      congr 1

private theorem count_expandWalkEdges_mod_two [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (o : V) {u : V} (hu : u ≠ o)
    {W : List (TreePt T hT w hw)} {a b : TreePt T hT w hw}
    (hhd : W.head? = some a) (hgl : W.getLast? = some b) :
    (expandWalkEdges W).count (treeParentEdge hT o u) % 2 = 1 ↔
      (a.val ∈ hT.sector o u ↔ b.val ∉ hT.sector o u) := by
  induction W generalizing a b with
  | nil => simp at hhd
  | cons x tl ih =>
    have hxa : x = a := by simpa using hhd
    subst x
    cases tl with
    | nil =>
      have hba : a = b := by simpa using hgl
      subst hba
      simp [expandWalkEdges]
    | cons y tl' =>
      have hgl' : (y :: tl').getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hgl
      have ih' := ih (a := y) (b := b) rfl hgl'
      simp only [expandWalkEdges, List.count_append]
      have hstep := count_treeParentEdge_mod_two hT o hu (hT.uniquePath a.val y.val)
      have hmod : ∀ n₁ n₂ : ℕ, ((n₁ + n₂) % 2 = 1) ↔ ((n₁ % 2 = 1) ↔ ¬(n₂ % 2 = 1)) := by
        intro n₁ n₂; omega
      rw [hmod, hstep, ih']
      tauto

private theorem list_sum_ge_finset_count_mul {α β : Type*} [DecidableEq β]
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) (l : List β) (S : Finset α) (g : α → β)
    (hinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, g a₁ = g a₂ → a₁ = a₂) :
    ∑ a ∈ S, (l.count (g a) : ℝ) * f (g a) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    simp only [List.count_cons, beq_iff_eq, List.map_cons, List.sum_cons]
    have hsplit : ∑ a ∈ S, (((tl.count (g a) + if b = g a then 1 else 0 : ℕ) : ℝ) * f (g a)) =
        (∑ a ∈ S, (tl.count (g a) : ℝ) * f (g a)) +
        ∑ a ∈ S, (if b = g a then f b else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h
      · subst h; push_cast; ring
      · simp
    rw [hsplit]
    have hind : ∑ a ∈ S, (if b = g a then f b else 0) ≤ f b := by
      by_cases hex : ∃ a ∈ S, b = g a
      · obtain ⟨a₀, ha₀, hba₀⟩ := hex
        rw [Finset.sum_eq_single a₀]
        · simp [hba₀]
        · intro a ha hne
          have hnb : b ≠ g a := fun h ↦ hne (hinj a ha a₀ ha₀ (h.symm.trans hba₀))
          simp [hnb]
        · intro hnot; exact absurd ha₀ hnot
      · push Not at hex
        have h0 : ∑ a ∈ S, (if b = g a then f b else 0) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by simp [hex a ha]
        rw [h0]; exact hf b
    linarith

/-- Rooted subtree hull of a nonempty set of vertices `Vset`: all vertices lying on the unique path
between two vertices of `Vset`. -/
noncomputable def treeHullFinset [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (Vset : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ x ∈ Vset, ∃ y ∈ Vset, u ∈ (hT.uniquePath x y).support

theorem mem_treeHullFinset [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (Vset : Finset V) (u : V) :
    u ∈ treeHullFinset hT Vset ↔
      ∃ x ∈ Vset, ∃ y ∈ Vset, u ∈ (hT.uniquePath x y).support := by
  classical
  simp [treeHullFinset]

/-- Every nonempty `Vset` admits a valid rooted subtree hull `A := treeHullFinset hT Vset` with
unique shallowest vertex `top ∈ A`, containing `Vset`, such that EVERY `u ∈ A \ {top}` separates
`Vset` across `hT.sector o u`. -/
theorem treeHullFinset_spec [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    {Vset : Finset V} (hne : Vset.Nonempty) :
    let A := treeHullFinset hT Vset
    Vset ⊆ A ∧
    ∃ top ∈ A, TreeSubtreeValid hT o top A ∧
      ∀ u ∈ A.erase top,
        (∃ x ∈ Vset, x ∈ hT.sector o u) ∧ (∃ y ∈ Vset, y ∉ hT.sector o u) := by
  classical
  set A := treeHullFinset hT Vset
  have hsub : Vset ⊆ A := fun v hv ↦ (mem_treeHullFinset hT Vset v).mpr ⟨v, hv, v, hv, by simp⟩
  have hAne : A.Nonempty := hne.mono hsub
  obtain ⟨top, htopA, htop_min⟩ := Finset.exists_min_image A (fun v ↦ T.vertexLength o v) hAne
  -- `A` is closed under unique paths!
  have hpath_closed : ∀ {u₁ u₂ z : V}, u₁ ∈ A → u₂ ∈ A →
      z ∈ (hT.uniquePath u₁ u₂).support → z ∈ A := by
    intro u₁ u₂ z hu₁ hu₂ hz
    obtain ⟨x₁, hx₁, y₁, hy₁, hz₁⟩ := (mem_treeHullFinset hT Vset u₁).mp hu₁
    obtain ⟨x₂, hx₂, y₂, hy₂, hz₂⟩ := (mem_treeHullFinset hT Vset u₂).mp hu₂
    have htri : ∀ {a b c d : V}, d ∈ (hT.uniquePath a c).support →
        d ∈ (hT.uniquePath a b).support ∨ d ∈ (hT.uniquePath b c).support := by
      intro a b c d hd
      let p := (hT.uniquePath a b).append (hT.uniquePath b c)
      have hEq : p.bypass = hT.uniquePath a c := hT.uniquePath_eq_of_isPath p.bypass_isPath
      have hd' : d ∈ p.support := SimpleGraph.Walk.support_bypass_subset_support p (hEq ▸ hd)
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mp hd'
    rcases htri (b := x₁) hz with h1 | h2
    · have hu₁' : u₁ ∈ (hT.uniquePath y₁ x₁).support := by
        rw [← hT.uniquePath_reverse x₁ y₁, SimpleGraph.Walk.support_reverse]
        exact List.mem_reverse.mpr hz₁
      have happ := hT.uniquePath_append_of_mem_support hu₁'
      have hz_in : z ∈ (hT.uniquePath y₁ x₁).support := by
        rw [← happ, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inr h1
      exact (mem_treeHullFinset hT Vset z).mpr ⟨y₁, hy₁, x₁, hx₁, hz_in⟩
    · rcases htri (b := x₂) h2 with h21 | h22
      · exact (mem_treeHullFinset hT Vset z).mpr ⟨x₁, hx₁, x₂, hx₂, h21⟩
      · have happ := hT.uniquePath_append_of_mem_support hz₂
        have hz_in : z ∈ (hT.uniquePath x₂ y₂).support := by
          rw [← happ, SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inl h22
        exact (mem_treeHullFinset hT Vset z).mpr ⟨x₂, hx₂, y₂, hy₂, hz_in⟩
  -- Every `u ∈ A` lies in `hT.sector o top`.
  have hsec : ∀ u ∈ A, u ∈ hT.sector o top := by
    intro u hu
    let S := (hT.uniquePath top u).support.toFinset
    have hSne : S.Nonempty := ⟨top, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)⟩
    obtain ⟨z, hzS, hz_min⟩ := Finset.exists_min_image S (fun v ↦ T.vertexLength o v) hSne
    have hz_sup : z ∈ (hT.uniquePath top u).support := List.mem_toFinset.mp hzS
    have hzA : z ∈ A := hpath_closed htopA hu hz_sup
    have hlen_eq : T.vertexLength o z = T.vertexLength o top :=
      le_antisymm (hz_min top (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)))
        (htop_min z hzA)
    have hz_anc_u : hT.IsAncestor o z u := by
      by_cases hzo : z = o
      · rw [hzo]; exact hT.isAncestor_root o u
      · by_contra hnot
        have hu_not_sec : u ∉ hT.sector o z := fun h ↦ hnot (hT.mem_sector_iff.mp h)
        have hpar_edge : treeParentEdge hT o z ∈ (hT.uniquePath z u).edges :=
          (mem_edges_uniquePath_iff_sector hT o hzo z u).mpr
            (by simp [hT.self_mem_sector o z, hu_not_sec])
        have hpar_mem_zu : hT.treeParent o z ∈ (hT.uniquePath z u).support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges (hT.uniquePath z u) hpar_edge
        have hpar_mem_tu : hT.treeParent o z ∈ (hT.uniquePath top u).support := by
          rw [← hT.uniquePath_append_of_mem_support hz_sup, SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inr hpar_mem_zu
        have hmin_par := hz_min (hT.treeParent o z) (List.mem_toFinset.mpr hpar_mem_tu)
        have hlen_par := hT.vertexLength_treeParent_add_one hzo
        omega
    have hz_anc_top : hT.IsAncestor o z top := by
      by_cases hzo : z = o
      · rw [hzo]; exact hT.isAncestor_root o top
      · by_contra hnot
        have htop_not_sec : top ∉ hT.sector o z := fun h ↦ hnot (hT.mem_sector_iff.mp h)
        have hpar_edge : treeParentEdge hT o z ∈ (hT.uniquePath z top).edges :=
          (mem_edges_uniquePath_iff_sector hT o hzo z top).mpr
            (by simp [hT.self_mem_sector o z, htop_not_sec])
        have hpar_mem_zt : hT.treeParent o z ∈ (hT.uniquePath z top).support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges (hT.uniquePath z top) hpar_edge
        have hpar_mem_tz : hT.treeParent o z ∈ (hT.uniquePath top z).support := by
          rw [← hT.uniquePath_reverse z top, SimpleGraph.Walk.support_reverse]
          exact List.mem_reverse.mpr hpar_mem_zt
        have hpar_mem_tu : hT.treeParent o z ∈ (hT.uniquePath top u).support := by
          rw [← hT.uniquePath_append_of_mem_support hz_sup, SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inl hpar_mem_tz
        have hmin_par := hz_min (hT.treeParent o z) (List.mem_toFinset.mpr hpar_mem_tu)
        have hlen_par := hT.vertexLength_treeParent_add_one hzo
        omega
    have hzt : z = top := by
      by_contra hne_zt
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hz_anc_top hne_zt
      omega
    subst hzt
    exact hT.mem_sector_iff.mpr hz_anc_u
  -- Upward closure: if `u ∈ A` and `u ≠ top`, then `treeParent o u ∈ A`.
  have hup : ∀ u ∈ A, u ≠ top → hT.treeParent o u ∈ A := by
    intro u hu hne
    have huo : u ≠ o := by
      intro h0
      have hanc : hT.IsAncestor o top u := hT.mem_sector_iff.mp (hsec u hu)
      rw [h0] at hanc
      exact hne (h0.trans (hT.isAncestor_root_iff.mp hanc).symm)
    have htop_not_sec : top ∉ hT.sector o u := by
      intro hmem
      have h1 : hT.IsAncestor o top u := hT.mem_sector_iff.mp (hsec u hu)
      have h2 : hT.IsAncestor o u top := hT.mem_sector_iff.mp hmem
      exact hne (hT.isAncestor_antisymm h2 h1)
    have hpar_edge : treeParentEdge hT o u ∈ (hT.uniquePath top u).edges :=
      (mem_edges_uniquePath_iff_sector hT o huo top u).mpr
        (by simp [htop_not_sec, hT.self_mem_sector o u])
    have hpar_sup : hT.treeParent o u ∈ (hT.uniquePath top u).support :=
      SimpleGraph.Walk.fst_mem_support_of_mem_edges (hT.uniquePath top u) hpar_edge
    exact hpath_closed htopA hu hpar_sup
  refine ⟨hsub, top, htopA, ⟨htopA, hsec, hup⟩, ?_⟩
  intro u hu_er
  have huA : u ∈ A := Finset.mem_of_mem_erase hu_er
  have hu_ne : u ≠ top := Finset.ne_of_mem_erase hu_er
  have huo : u ≠ o := TreeSubtreeValid.ne_root ⟨htopA, hsec, hup⟩ huA hu_ne
  obtain ⟨x, hx, y, hy, hu_xy⟩ := (mem_treeHullFinset hT Vset u).mp huA
  constructor
  · -- At least one of `x, y ∈ Vset` must lie in `sector o u`!
    by_contra hnone
    push Not at hnone
    have hx_not : x ∉ hT.sector o u := hnone x hx
    have hy_not : y ∉ hT.sector o u := hnone y hy
    have he1 : treeParentEdge hT o u ∈ (hT.uniquePath x u).edges :=
      (mem_edges_uniquePath_iff_sector hT o huo x u).mpr
        (by simp [hx_not, hT.self_mem_sector o u])
    have he2 : treeParentEdge hT o u ∈ (hT.uniquePath u y).edges :=
      (mem_edges_uniquePath_iff_sector hT o huo u y).mpr
        (by simp [hy_not, hT.self_mem_sector o u])
    have happ := hT.uniquePath_append_of_mem_support hu_xy
    have hnd : (hT.uniquePath x y).edges.Nodup := (hT.uniquePath_isPath x y).edges_nodup
    rw [← happ, SimpleGraph.Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 _ he1 _ he2 rfl
  · -- Not all of `Vset` can lie in `sector o u`, else `top ∈ sector o u`!
    by_contra hall
    push Not at hall
    have htop_not_sec : top ∉ hT.sector o u := by
      intro hmem
      exact hu_ne (hT.isAncestor_antisymm (hT.mem_sector_iff.mp hmem)
        (hT.mem_sector_iff.mp (hsec u huA)))
    obtain ⟨x₁, hx₁, y₁, hy₁, htop_xy⟩ := (mem_treeHullFinset hT Vset top).mp htopA
    have hx₁_in : x₁ ∈ hT.sector o u := hall x₁ hx₁
    have hy₁_in : y₁ ∈ hT.sector o u := hall y₁ hy₁
    have he1 : treeParentEdge hT o u ∈ (hT.uniquePath x₁ top).edges :=
      (mem_edges_uniquePath_iff_sector hT o huo x₁ top).mpr (by simp [hx₁_in, htop_not_sec])
    have he2 : treeParentEdge hT o u ∈ (hT.uniquePath top y₁).edges :=
      (mem_edges_uniquePath_iff_sector hT o huo top y₁).mpr (by simp [hy₁_in, htop_not_sec])
    have happ := hT.uniquePath_append_of_mem_support htop_xy
    have hnd : (hT.uniquePath x₁ y₁).edges.Nodup := (hT.uniquePath_isPath x₁ y₁).edges_nodup
    rw [← happ, SimpleGraph.Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 _ he1 _ he2 rfl

/-- **Exact Weighted-Tree Walk Lower Bound**: For any walk `W` on `TreePt T hT w hw` starting at
`a` and ending at `b`, letting `A := treeHullFinset hT (W.map TreePt.val).toFinset` and `top` its
unique shallowest vertex,
`∑ u ∈ A.erase top, (treeSegEdgeMult hT o a b u : ℝ) * w (treeParentEdge hT o u) ≤ walkLen W`. -/
theorem treeWalk_lower_bound [Fintype V] [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (o : V) {W : List (TreePt T hT w hw)} {a b : V}
    (hhd : W.head? = some ⟨a⟩) (hgl : W.getLast? = some ⟨b⟩) :
    let Vset := (W.map TreePt.val).toFinset
    let A := treeHullFinset hT Vset
    ∃ top ∈ A, TreeSubtreeValid hT o top A ∧ a ∈ A ∧ b ∈ A ∧ Vset ⊆ A ∧
      ∑ u ∈ A.erase top,
        (treeSegEdgeMult hT o a b u : ℝ) * w (treeParentEdge hT o u) ≤ walkLen W := by
  classical
  set Vset := (W.map TreePt.val).toFinset
  have ha_mem : a ∈ Vset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨a⟩, List.mem_of_head? hhd, rfl⟩)
  have hb_mem : b ∈ Vset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨b⟩, List.mem_of_getLast? hgl, rfl⟩)
  obtain ⟨hsub, top, htopA, hvalid, hsep⟩ := treeHullFinset_spec hT o ⟨a, ha_mem⟩
  refine ⟨top, htopA, hvalid, hsub ha_mem, hsub hb_mem, hsub, ?_⟩
  set A := treeHullFinset hT Vset
  rw [← expandWalkEdges_sum W]
  have hcount_ge : ∀ u ∈ A.erase top,
      treeSegEdgeMult hT o a b u ≤ (expandWalkEdges W).count (treeParentEdge hT o u) := by
    intro u hu
    have huA : u ∈ A := Finset.mem_of_mem_erase hu
    have hu_ne : u ≠ top := Finset.ne_of_mem_erase hu
    have huo : u ≠ o := hvalid.ne_root huA hu_ne
    obtain ⟨⟨x, hx, hx_in⟩, ⟨y, hy, hy_out⟩⟩ := hsep u hu
    unfold treeSegEdgeMult
    by_cases hspine : treeParentEdge hT o u ∈ (hT.uniquePath a b).edges
    · simp only [hspine, ↓reduceIte]
      have hodd : (expandWalkEdges W).count (treeParentEdge hT o u) % 2 = 1 :=
        (count_expandWalkEdges_mod_two o huo hhd hgl).mpr
          ((mem_edges_uniquePath_iff_sector hT o huo a b).mp hspine)
      omega
    · simp only [hspine, ↓reduceIte]
      have hsame : a ∈ hT.sector o u ↔ b ∈ hT.sector o u := by
        have := (mem_edges_uniquePath_iff_sector hT o huo a b).not.mp hspine
        tauto
      have hz_ex : ∃ z ∈ Vset, (a ∈ hT.sector o u ↔ z ∉ hT.sector o u) := by
        by_cases ha_sec : a ∈ hT.sector o u
        · exact ⟨y, hy, by simp [ha_sec, hy_out]⟩
        · exact ⟨x, hx, by simp [ha_sec, hx_in]⟩
      obtain ⟨z, hz_mem, hz_opp⟩ := hz_ex
      let zPt : TreePt T hT w hw := ⟨z⟩
      have hzW : zPt ∈ W := by
        obtain ⟨pt, hptW, hptv⟩ := List.mem_map.mp (List.mem_toFinset.mp hz_mem)
        cases pt; dsimp only at hptv; subst hptv; exact hptW
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hzW
      have hsplit : expandWalkEdges W =
          expandWalkEdges (p ++ [zPt]) ++ expandWalkEdges (zPt :: q) := by
        rw [hpq]; exact expandWalkEdges_append_cons p zPt q
      have hhd_p : (p ++ [zPt]).head? = some ⟨a⟩ := by
        cases p with
        | nil => rw [hpq] at hhd; simpa using hhd
        | cons h1 tl1 => rw [hpq] at hhd; simpa using hhd
      have hgl_p : (p ++ [zPt]).getLast? = some zPt := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ [])]; simp
      have hgl_q : (zPt :: q).getLast? = some ⟨b⟩ := by
        rw [hpq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hgl
        exact hgl
      have hodd1 : (expandWalkEdges (p ++ [zPt])).count (treeParentEdge hT o u) % 2 = 1 :=
        (count_expandWalkEdges_mod_two o huo hhd_p hgl_p).mpr hz_opp
      have hodd2 : (expandWalkEdges (zPt :: q)).count (treeParentEdge hT o u) % 2 = 1 :=
        (count_expandWalkEdges_mod_two o huo rfl hgl_q).mpr (by tauto)
      rw [hsplit, List.count_append]
      omega
  have hterm : ∑ u ∈ A.erase top,
      (treeSegEdgeMult hT o a b u : ℝ) * w (treeParentEdge hT o u) ≤
      ∑ u ∈ A.erase top,
        ((expandWalkEdges W).count (treeParentEdge hT o u) : ℝ) * w (treeParentEdge hT o u) :=
    Finset.sum_le_sum fun u hu ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount_ge u hu) (hw _)
  refine hterm.trans (list_sum_ge_finset_count_mul hw (expandWalkEdges W) (A.erase top)
    (treeParentEdge hT o) fun u₁ hu₁ u₂ hu₂ hEq ↦ ?_)
  exact treeParentEdge_inj hT o
    (hvalid.ne_root (Finset.mem_of_mem_erase hu₁) (Finset.ne_of_mem_erase hu₁))
    (hvalid.ne_root (Finset.mem_of_mem_erase hu₂) (Finset.ne_of_mem_erase hu₂)) hEq

end TreeWalkLowerBound

/-! ### Constructive Euler-Tour Tree Walk Realization -/

section TreeWalkUpperBound

variable {V : Type*}

private theorem walk_edges_perm_consecutivePairs {T : SimpleGraph V} :
    ∀ {x y : V} (p : T.Walk x y),
      p.edges = p.support.consecutivePairs.map undirected := by
  intro x y p
  induction p with
  | nil => rfl
  | @cons a b c hab p' ih =>
    cases p' with
    | nil => simp [SimpleGraph.Walk.support, List.consecutivePairs, undirected]
    | cons hbc p'' =>
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons,
        List.consecutivePairs] at ih ⊢
      congr 1

private theorem treeWalkLen_eq_sum_consecutivePairs {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (W : List (TreePt T hT w hw)) :
    walkLen W = (W.consecutivePairs.map fun e ↦ dist e.1 e.2).sum := by
  induction W with
  | nil => simp [List.consecutivePairs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [List.consecutivePairs]
    | cons b tl' =>
      have hcp : (a :: b :: tl').consecutivePairs = (a, b) :: (b :: tl').consecutivePairs := rfl
      rw [walkLen_cons_cons, hcp, List.map_cons, List.sum_cons, ih]

private theorem consecutivePairs_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).consecutivePairs = l.consecutivePairs.map fun e ↦ (f e.1, f e.2) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' =>
      simp only [List.map_cons, List.consecutivePairs, List.tail_cons, List.zip_cons_cons] at ih ⊢
      congr 1

private theorem consecutivePairs_reverse {α : Type*} (l : List α) :
    (l.reverse.consecutivePairs.map undirected).Perm (l.consecutivePairs.map undirected) := by
  induction l with
  | nil => simp [List.consecutivePairs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [List.consecutivePairs]
    | cons b tl' =>
      have hrev : (a :: b :: tl').reverse = (b :: tl').reverse ++ [a] := by simp
      have hne : (b :: tl').reverse ≠ [] := by simp
      have hgl : (b :: tl').reverse.getLast hne = b := by simp
      have hsplit : (b :: tl').reverse = (b :: tl').reverse.dropLast ++ [b] := by
        have h := (List.dropLast_append_getLast hne).symm
        rwa [hgl] at h
      have hcp : ((b :: tl').reverse ++ [a]).consecutivePairs =
          (b :: tl').reverse.consecutivePairs ++ [(b, a)] := by
        conv_lhs => rw [hsplit, List.append_assoc]
        have h1 : [b] ++ [a] = b :: [a] := rfl
        rw [h1, consecutivePairs_append_cons, ← hsplit]
        simp [List.consecutivePairs]
      have hcp_lhs : (a :: b :: tl').consecutivePairs = (a, b) :: (b :: tl').consecutivePairs :=
        rfl
      rw [hrev, hcp, List.map_append, List.map_singleton, hcp_lhs, List.map_cons]
      refine (List.Perm.append_right [undirected (b, a)] ih).trans ?_
      have hswap : undirected (b, a) = undirected (a, b) := by
        simp [undirected, Sym2.eq_swap]
      rw [hswap]
      exact List.perm_append_singleton _ _

/-- Rotating a closed circuit `C` (with `head? = getLast? = some a`) around a distinguished edge
`(x, y)` in `C.consecutivePairs` removes that single edge and produces an open walk from `y` to
`x` traversing all remaining edges of `C`. -/
private theorem open_walk_from_circuit_remove_edge {α : Type*}
    {C : List α} {a x y : α}
    (hhd : C.head? = some a) (hgl : C.getLast? = some a)
    (hmem : (x, y) ∈ C.consecutivePairs) :
    ∃ U : List α,
      U.head? = some y ∧ U.getLast? = some x ∧
      (∀ z, z ∈ U ↔ z ∈ C) ∧
      ((x, y) :: U.consecutivePairs).Perm C.consecutivePairs := by
  have hsplit : ∃ P Q : List α, C = P ++ x :: y :: Q := by
    clear hhd hgl
    induction C with
    | nil => simp [List.consecutivePairs] at hmem
    | cons u tl ih =>
      cases tl with
      | nil => simp [List.consecutivePairs] at hmem
      | cons v tl' =>
        have hcp : (u :: v :: tl').consecutivePairs = (u, v) :: (v :: tl').consecutivePairs := rfl
        rw [hcp, List.mem_cons] at hmem
        rcases hmem with hEq | hmem'
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨[], tl', rfl⟩
        · obtain ⟨P, Q, hPQ⟩ := ih hmem'
          exact ⟨u :: P, Q, by rw [hPQ]; rfl⟩
  obtain ⟨P, Q, hC⟩ := hsplit
  cases hP : P with
  | nil =>
    rw [hP, List.nil_append] at hC
    have hxa : x = a := by rw [hC] at hhd; simpa using hhd
    subst x
    refine ⟨y :: Q, rfl, ?_, ?_, ?_⟩
    · rw [hC, List.getLast?_cons_cons] at hgl; exact hgl
    · intro z
      conv_rhs => rw [hC, List.mem_cons]
      constructor
      · exact fun hz ↦ Or.inr hz
      · rintro (rfl | hz)
        · exact List.mem_of_getLast? (by rw [hC, List.getLast?_cons_cons] at hgl; exact hgl)
        · exact hz
    · rw [hC]; rfl
  | cons p0 Pt =>
    rw [hP] at hC
    have hp0a : p0 = a := by rw [hC] at hhd; simpa using hhd
    subst p0
    let U : List α := (y :: Q) ++ Pt ++ [x]
    have hgl_yQ : (y :: Q).getLast? = some a := by
      rw [hC, show (a :: Pt) ++ x :: y :: Q = (a :: Pt ++ [x]) ++ y :: Q by simp,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hgl
      exact hgl
    have hne_yQ : y :: Q ≠ [] := List.cons_ne_nil y Q
    have hgl_yQ' : (y :: Q).getLast hne_yQ = a := by
      rw [List.getLast?_eq_some_getLast hne_yQ] at hgl_yQ
      exact Option.some.inj hgl_yQ
    have hyQ_split : y :: Q = (y :: Q).dropLast ++ [a] := by
      have h := (List.dropLast_append_getLast hne_yQ).symm
      rwa [hgl_yQ'] at h
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · simp [U]
    · dsimp only [U]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])]; simp
    · intro z
      have ha_mem : a ∈ y :: Q := List.mem_of_getLast? hgl_yQ
      simp only [U, hC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      simp only [List.mem_cons] at ha_mem
      by_cases hza : z = a
      · subst hza; tauto
      · tauto
    · have hU_cp : U.consecutivePairs =
          (y :: Q).consecutivePairs ++ (a :: (Pt ++ [x])).consecutivePairs := by
        dsimp only [U]
        rw [List.append_assoc]
        conv_lhs => rw [hyQ_split, List.append_assoc]
        have h1 : [a] ++ (Pt ++ [x]) = a :: (Pt ++ [x]) := rfl
        rw [h1, consecutivePairs_append_cons, ← hyQ_split]
      have hC_cp : C.consecutivePairs =
          (a :: (Pt ++ [x])).consecutivePairs ++ (x, y) :: (y :: Q).consecutivePairs := by
        rw [hC, consecutivePairs_append_cons (a :: Pt) x (y :: Q)]
        simp [List.consecutivePairs]
      rw [hU_cp, hC_cp]
      exact (List.Perm.cons (x, y) List.perm_append_comm).trans List.perm_middle.symm

/-- **Constructive Euler-Tour Realization of a Rooted Subtree Walk**: Given any valid rooted
subtree `A` with top `top ∈ A` and endpoints `a, b ∈ A`, there exists a walk `U` on
`TreePt T hT w hw` starting at `a`, ending at `b`, visiting every vertex of `A`, and having EXACT
length `∑ u ∈ A.erase top, (treeSegEdgeMult hT o a b u : ℝ) * w (treeParentEdge hT o u)`. -/
theorem exists_treeWalk_of_subtree [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (o top : V) {A : Finset V}
    (hA : TreeSubtreeValid hT o top A) {a b : V} (ha : a ∈ A) (hb : b ∈ A) :
    ∃ U : List (TreePt T hT w hw),
      U.head? = some ⟨a⟩ ∧ U.getLast? = some ⟨b⟩ ∧
      (∀ v ∈ A, (⟨v⟩ : TreePt T hT w hw) ∈ U) ∧
      walkLen U = ∑ u ∈ A.erase top,
        (treeSegEdgeMult hT o a b u : ℝ) * w (treeParentEdge hT o u) := by
  classical
  let baseEdges : List (V × V) :=
    (A.erase top).toList.flatMap fun u ↦
      if treeParentEdge hT o u ∈ (hT.uniquePath a b).edges then [(hT.treeParent o u, u)]
      else [(hT.treeParent o u, u), (hT.treeParent o u, u)]
  let H : List (V × V) := (b, a) :: baseEdges
  have hspine_mem_A : ∀ u : V, u ≠ o → treeParentEdge hT o u ∈ (hT.uniquePath a b).edges →
      u ∈ A.erase top := by
    intro u huo he
    have hside := (mem_edges_uniquePath_iff_sector hT o huo a b).mp he
    have htop_not : top ∉ hT.sector o u := by
      intro htop_in
      have ha_in : a ∈ hT.sector o u := hT.mem_sector_iff.mpr
        (hT.isAncestor_trans (hT.mem_sector_iff.mp htop_in) (hT.mem_sector_iff.mp (hA.2.1 a ha)))
      have hb_in : b ∈ hT.sector o u := hT.mem_sector_iff.mpr
        (hT.isAncestor_trans (hT.mem_sector_iff.mp htop_in) (hT.mem_sector_iff.mp (hA.2.1 b hb)))
      exact (hside.mp ha_in) hb_in
    have hu_ne_top : u ≠ top := fun hEq ↦ htop_not (hEq ▸ hT.self_mem_sector o u)
    have hv_ex : ∃ v ∈ A, v ∈ hT.sector o u := by
      by_cases ha_in : a ∈ hT.sector o u
      · exact ⟨a, ha, ha_in⟩
      · exact ⟨b, hb, by tauto⟩
    obtain ⟨v, hvA, hv_in⟩ := hv_ex
    have hclimb : ∀ d : ℕ, ∀ v' ∈ A, hT.IsAncestor o u v' →
        T.vertexLength o v' - T.vertexLength o u = d → u ∈ A := by
      intro d
      induction d with
      | zero =>
        intro v' hv' hanc h0
        by_cases hEq : u = v'
        · exact hEq ▸ hv'
        · have hlt := hT.vertexLength_lt_of_isAncestor_ne hanc hEq
          omega
      | succ d ih =>
        intro v' hv' hanc hd
        have hne_uv : u ≠ v' := by intro hEq; subst hEq; simp at hd
        have hv'_ne_top : v' ≠ top := fun hEq ↦ htop_not (hEq ▸ hT.mem_sector_iff.mpr hanc)
        have hv'_ne_o : v' ≠ o := hA.ne_root hv' hv'_ne_top
        have hanc_par : hT.IsAncestor o u (hT.treeParent o v') :=
          ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hv'_ne_o).mp hanc).resolve_left hne_uv
        have hlen_par := hT.vertexLength_treeParent_add_one hv'_ne_o
        have hle_par := hT.vertexLength_le_of_isAncestor hanc_par
        exact ih (hT.treeParent o v') (hA.2.2 v' hv' hv'_ne_top) hanc_par (by omega)
    exact Finset.mem_erase.mpr ⟨hu_ne_top,
      hclimb (T.vertexLength o v - T.vertexLength o u) v hvA (hT.mem_sector_iff.mp hv_in) rfl⟩
  -- Every vertex has even degree in `H`.
  have heven : ∀ x : V, Even (degree H x) := by
    let spineList : List (V × V) :=
      ((A.erase top).toList.filter fun u ↦
        treeParentEdge hT o u ∈ (hT.uniquePath a b).edges).map fun u ↦ (hT.treeParent o u, u)
    let offList : List (V × V) :=
      ((A.erase top).toList.filter fun u ↦
        treeParentEdge hT o u ∉ (hT.uniquePath a b).edges).map fun u ↦ (hT.treeParent o u, u)
    have hperm_base : (baseEdges.map undirected).Perm
        ((spineList ++ offList ++ offList).map undirected) := by
      have hp1 : ∀ (x : Sym2 V) (l₁ l₂ l₃ : List (Sym2 V)),
          (x :: x :: (l₁ ++ l₂ ++ l₃)).Perm (l₁ ++ (x :: l₂) ++ (x :: l₃)) := by
        intro x l₁ l₂ l₃
        have h1 : (x :: (l₁ ++ l₂ ++ l₃)).Perm (l₁ ++ (x :: l₂) ++ l₃) := by
          rw [List.append_assoc, List.append_assoc, List.cons_append]
          exact List.perm_middle.symm
        have h2 : (x :: (l₁ ++ (x :: l₂) ++ l₃)).Perm (l₁ ++ (x :: l₂) ++ (x :: l₃)) :=
          List.perm_middle.symm
        exact (h1.cons x).trans h2
      have hgen : ∀ l : List V,
          ((l.flatMap fun u ↦
            if treeParentEdge hT o u ∈ (hT.uniquePath a b).edges then [(hT.treeParent o u, u)]
            else [(hT.treeParent o u, u), (hT.treeParent o u, u)]).map undirected).Perm
          ((((l.filter fun u ↦ treeParentEdge hT o u ∈ (hT.uniquePath a b).edges).map
              fun u ↦ (hT.treeParent o u, u)) ++
            ((l.filter fun u ↦ treeParentEdge hT o u ∉ (hT.uniquePath a b).edges).map
              fun u ↦ (hT.treeParent o u, u)) ++
            ((l.filter fun u ↦ treeParentEdge hT o u ∉ (hT.uniquePath a b).edges).map
              fun u ↦ (hT.treeParent o u, u))).map undirected) := by
        intro l
        induction l with
        | nil => simp
        | cons u tl ih =>
          by_cases hsp : treeParentEdge hT o u ∈ (hT.uniquePath a b).edges
          · simp only [List.flatMap_cons, hsp, ↓reduceIte,
              List.filter_cons, decide_true, not_true_eq_false, decide_false, List.map_cons,
              List.cons_append]
            exact ih.cons _
          · simp only [List.flatMap_cons, hsp, ↓reduceIte, List.cons_append, List.nil_append,
              List.filter_cons, decide_false, not_false_eq_true, decide_true, List.map_cons,
              List.map_append] at ih ⊢
            exact ((ih.cons _).cons _).trans (hp1 _ _ _ _)
      exact hgen (A.erase top).toList
    -- `spineList.map undirected` is a permutation of `(hT.uniquePath a b).edges`!
    have hperm_spine : (spineList.map undirected).Perm (hT.uniquePath a b).edges := by
      have hnd1 : (spineList.map undirected).Nodup := by
        dsimp only [spineList]
        rw [List.map_map]
        refine ((Finset.nodup_toList _).filter _).map_on ?_
        intro u₁ hu₁ u₂ hu₂ hEq
        have hu₁' := Finset.mem_toList.mp (List.mem_filter.mp hu₁).1
        have hu₂' := Finset.mem_toList.mp (List.mem_filter.mp hu₂).1
        exact treeParentEdge_inj hT o
          (hA.ne_root (Finset.mem_of_mem_erase hu₁') (Finset.ne_of_mem_erase hu₁'))
          (hA.ne_root (Finset.mem_of_mem_erase hu₂') (Finset.ne_of_mem_erase hu₂')) hEq
      have hnd2 : (hT.uniquePath a b).edges.Nodup := (hT.uniquePath_isPath a b).edges_nodup
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun e ↦ ?_
      simp only [spineList, List.mem_map, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
      constructor
      · rintro ⟨p, ⟨u, ⟨_, hsp⟩, rfl⟩, rfl⟩; exact hsp
      · intro he
        have hadj : ∃ x y : V, T.Adj x y ∧ s(x, y) = e := by
          have hmem_e := SimpleGraph.Walk.edges_subset_edgeSet (hT.uniquePath a b) he
          induction e using Sym2.ind with
          | _ x y => exact ⟨x, y, hmem_e, rfl⟩
        obtain ⟨x, y, hxy, rfl⟩ := hadj
        obtain ⟨u, huo, hEq⟩ := exists_treeParentEdge_of_adj hT o hxy
        have hu_er : u ∈ A.erase top := hspine_mem_A u huo (hEq ▸ he)
        exact ⟨(hT.treeParent o u, u), ⟨u, ⟨hu_er, hEq ▸ he⟩, rfl⟩, hEq.symm⟩
    intro x
    have hdeg_H : degree H x = ends x (b, a) + degree baseEdges x := degree_cons _ _ _
    have hdeg_base : degree baseEdges x =
        degree spineList x + degree offList x + degree offList x := by
      have h1 := degree_eq_of_perm hperm_base x
      rw [h1, degree_append, degree_append]
    have hdeg_spine : degree spineList x = degree (hT.uniquePath a b).support.consecutivePairs x :=
      degree_eq_of_perm (hperm_spine.trans (by rw [walk_edges_perm_consecutivePairs])) x
    -- `degree (uniquePath a b).support.consecutivePairs x + ends x (b, a)` is even!
    have hpath_even :
        Even (ends x (b, a) + degree (hT.uniquePath a b).support.consecutivePairs x) := by
      cases hsup : (hT.uniquePath a b).support with
      | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil _)
      | cons s0 tl =>
        have hs0 : s0 = a := by
          simpa [hsup] using SimpleGraph.Walk.head_support (hT.uniquePath a b)
        subst s0
        have hgl_sup : (a :: tl).getLast (List.cons_ne_nil a tl) = b := by
          simpa [hsup] using SimpleGraph.Walk.getLast_support (hT.uniquePath a b)
        have hdc := degree_consecutivePairs_cons a tl x
        rw [hgl_sup] at hdc
        have hends : ends x (b, a) = (if x = b then 1 else 0) + (if x = a then 1 else 0) := by
          simp [ends]
        refine ⟨(a :: tl).count x, ?_⟩
        omega
    rw [hdeg_H, hdeg_base, hdeg_spine]
    obtain ⟨k1, hk1⟩ := hpath_even
    refine ⟨k1 + degree offList x, ?_⟩
    omega
  -- Every edge in `H` is `EqvGen`-connected to `a`.
  have hconn : ∀ e ∈ H, Relation.EqvGen (fun u v ↦ (u, v) ∈ H) e.1 a := by
    have hreach_top : ∀ u ∈ A, Relation.EqvGen (fun x y ↦ (x, y) ∈ H) u top := by
      intro u hu
      have hclimb : ∀ d : ℕ, ∀ u' ∈ A, T.vertexLength o u' - T.vertexLength o top = d →
          Relation.EqvGen (fun x y ↦ (x, y) ∈ H) u' top := by
        intro d
        induction d with
        | zero =>
          intro u' hu' h0
          have hanc : hT.IsAncestor o top u' := hT.mem_sector_iff.mp (hA.2.1 u' hu')
          by_cases hEq : u' = top
          · subst hEq; exact Relation.EqvGen.refl _
          · have hlt := hT.vertexLength_lt_of_isAncestor_ne hanc (Ne.symm hEq)
            omega
        | succ d ih =>
          intro u' hu' hd
          have hne_top : u' ≠ top := by intro h; subst h; simp at hd
          have hu'_ne_o : u' ≠ o := hA.ne_root hu' hne_top
          have hpar_in : hT.treeParent o u' ∈ A := hA.2.2 u' hu' hne_top
          have hlen_par := hT.vertexLength_treeParent_add_one hu'_ne_o
          have hanc_par : hT.IsAncestor o top (hT.treeParent o u') :=
            hT.mem_sector_iff.mp (hA.2.1 _ hpar_in)
          have hle_par := hT.vertexLength_le_of_isAncestor hanc_par
          have hedge_in : (hT.treeParent o u', u') ∈ H := by
            refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u',
              Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne_top, hu'⟩), ?_⟩)
            split_ifs <;> simp
          exact Relation.EqvGen.trans u' (hT.treeParent o u') top
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hedge_in))
            (ih (hT.treeParent o u') hpar_in (by omega))
      exact hclimb (T.vertexLength o u - T.vertexLength o top) u hu rfl
    have ha_top := hreach_top a ha
    intro e he
    rcases List.mem_cons.mp he with rfl | hbase
    · exact Relation.EqvGen.trans b top a (hreach_top b hb) (Relation.EqvGen.symm _ _ ha_top)
    · obtain ⟨u, hu_list, hu_e⟩ := List.mem_flatMap.mp hbase
      have hu_er : u ∈ A.erase top := Finset.mem_toList.mp hu_list
      have huA : u ∈ A := Finset.mem_of_mem_erase hu_er
      have hne_top : u ≠ top := Finset.ne_of_mem_erase hu_er
      have he1 : e.1 = hT.treeParent o u := by
        split_ifs at hu_e <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_e <;>
          (rcases hu_e with rfl | rfl <;> rfl)
      rw [he1]
      exact Relation.EqvGen.trans _ top a (hreach_top _ (hA.2.2 u huA hne_top))
        (Relation.EqvGen.symm _ _ ha_top)
  -- Obtain the Euler circuit `C` of `H` starting/ending at `a`!
  let C := eulerCircuit H a
  have hC : IsEulerCircuit H a C := isEulerCircuit_eulerCircuit heven hconn
  have hba_mem : undirected (b, a) ∈ C.consecutivePairs.map undirected :=
    hC.perm.mem_iff.mpr (List.mem_map.mpr ⟨(b, a), List.mem_cons_self, rfl⟩)
  obtain ⟨⟨x, y⟩, hxy_cp, hxy_und⟩ := List.mem_map.mp hba_mem
  obtain ⟨U0, hU0_hd, hU0_gl, hU0_mem, hU0_perm⟩ :=
    open_walk_from_circuit_remove_edge hC.head hC.getLast hxy_cp
  -- `U0.consecutivePairs.map undirected` is a permutation of `baseEdges.map undirected`!
  have hU0_edge_perm : (U0.consecutivePairs.map undirected).Perm (baseEdges.map undirected) := by
    have h1 : (undirected (x, y) :: U0.consecutivePairs.map undirected).Perm
        (undirected (b, a) :: baseEdges.map undirected) := by
      have hmap := hU0_perm.map undirected
      rw [List.map_cons] at hmap
      exact hmap.trans hC.perm
    rw [hxy_und] at h1
    exact (List.perm_cons _).mp h1
  -- Orient `U0` from `a` to `b` depending on whether `(x, y) = (b, a)` or `(a, b)`.
  have hU_ex : ∃ Uraw : List V,
      Uraw.head? = some a ∧ Uraw.getLast? = some b ∧
      (∀ v ∈ A, v ∈ Uraw) ∧
      (Uraw.consecutivePairs.map undirected).Perm (baseEdges.map undirected) := by
    have hA_in_C : ∀ v ∈ A, v ∈ C := by
      intro v hv
      have hreach_v : Relation.EqvGen (fun u₁ u₂ ↦ (u₁, u₂) ∈ H) v a := by
        have hclimb : ∀ d : ℕ, ∀ u' ∈ A, T.vertexLength o u' - T.vertexLength o top = d →
            Relation.EqvGen (fun x y ↦ (x, y) ∈ H) u' top := by
          intro d
          induction d with
          | zero =>
            intro u' hu' h0
            have hanc : hT.IsAncestor o top u' := hT.mem_sector_iff.mp (hA.2.1 u' hu')
            by_cases hEq : u' = top
            · subst hEq; exact Relation.EqvGen.refl _
            · exact absurd (hT.vertexLength_lt_of_isAncestor_ne hanc (Ne.symm hEq)) (by omega)
          | succ d ih =>
            intro u' hu' hd
            have hne_top : u' ≠ top := by intro h; subst h; simp at hd
            have hu'_ne_o : u' ≠ o := hA.ne_root hu' hne_top
            have hpar_in : hT.treeParent o u' ∈ A := hA.2.2 u' hu' hne_top
            have hlen_par := hT.vertexLength_treeParent_add_one hu'_ne_o
            have hle_par := hT.vertexLength_le_of_isAncestor
              (hT.mem_sector_iff.mp (hA.2.1 _ hpar_in))
            have hedge_in : (hT.treeParent o u', u') ∈ H := by
              refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u',
                Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne_top, hu'⟩), ?_⟩)
              split_ifs <;> simp
            exact Relation.EqvGen.trans u' (hT.treeParent o u') top
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hedge_in))
              (ih (hT.treeParent o u') hpar_in (by omega))
        exact Relation.EqvGen.trans v top a
          (hclimb (T.vertexLength o v - T.vertexLength o top) v hv rfl)
          (Relation.EqvGen.symm _ _ (hclimb (T.vertexLength o a - T.vertexLength o top) a ha rfl))
      exact mem_of_isEulerCircuit hC hreach_v
    unfold undirected at hxy_und
    rcases Sym2.eq_iff.mp hxy_und with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨U0, hU0_hd, hU0_gl, fun v hv ↦ (hU0_mem v).mpr (hA_in_C v hv), hU0_edge_perm⟩
    · refine ⟨U0.reverse, ?_, ?_, ?_, (consecutivePairs_reverse U0).trans hU0_edge_perm⟩
      · rw [List.head?_reverse]; exact hU0_gl
      · rw [List.getLast?_reverse]; exact hU0_hd
      · intro v hv; exact List.mem_reverse.mpr ((hU0_mem v).mpr (hA_in_C v hv))
  obtain ⟨Uraw, hU_hd, hU_gl, hU_cov, hU_perm⟩ := hU_ex
  let U : List (TreePt T hT w hw) := Uraw.map TreePt.mk
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · simp [U, hU_hd]
  · simp [U, hU_gl]
  · intro v hv; exact List.mem_map.mpr ⟨v, hU_cov v hv, rfl⟩
  · -- Compute `walkLen U` via `hU_perm`: every edge of `baseEdges` is a genuine edge of `T`!
    rw [treeWalkLen_eq_sum_consecutivePairs, consecutivePairs_map, List.map_map]
    have hmap_eq : (Uraw.consecutivePairs.map fun e ↦ treeDist T hT w e.1 e.2) =
        (Uraw.consecutivePairs.map undirected).map w := by
      rw [List.map_map]
      refine List.map_congr_left fun e he ↦ ?_
      have he_mem : undirected e ∈ baseEdges.map undirected := hU_perm.mem_iff.mp
        (List.mem_map.mpr ⟨e, he, rfl⟩)
      obtain ⟨e', he'_base, he'_eq⟩ := List.mem_map.mp he_mem
      obtain ⟨u, hu_list, hu_e'⟩ := List.mem_flatMap.mp he'_base
      have hu_er : u ∈ A.erase top := Finset.mem_toList.mp hu_list
      have huo : u ≠ o := hA.ne_root (Finset.mem_of_mem_erase hu_er) (Finset.ne_of_mem_erase hu_er)
      have hadj_u : T.Adj (hT.treeParent o u) u := hT.adj_treeParent huo
      have he'_val : e' = (hT.treeParent o u, u) := by
        split_ifs at hu_e' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_e' <;>
          (rcases hu_e' with rfl | rfl <;> rfl)
      rw [he'_val] at he'_eq
      have hadj_e : T.Adj e.1 e.2 := by
        unfold undirected at he'_eq
        rcases Sym2.eq_iff.mp he'_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hadj_u
        · rw [← h1, ← h2]; exact hadj_u.symm
      exact treeDist_of_adj hadj_e
    have hdist_fn : (fun e : V × V ↦ dist (TreePt.mk (T := T) (hT := hT) (w := w) (hw := hw) e.1)
        (TreePt.mk e.2)) = (fun e : V × V ↦ treeDist T hT w e.1 e.2) := rfl
    change (Uraw.consecutivePairs.map fun e ↦ treeDist T hT w e.1 e.2).sum = _
    rw [hmap_eq, (hU_perm.map w).sum_eq]
    -- Compute `((baseEdges.map undirected).map w).sum`.
    rw [List.map_map]
    dsimp only [baseEdges]
    rw [List.map_flatMap]
    have hsum_flatMap : ∀ (l : List V) (f : V → List ℝ),
        (l.flatMap f).sum = (l.map fun u ↦ (f u).sum).sum := fun l f ↦ by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]
    rw [hsum_flatMap]
    have hsum_toList : ∀ (S : Finset V) (f : V → ℝ), (S.toList.map f).sum = ∑ u ∈ S, f u :=
      fun S f ↦ by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
    rw [← hsum_toList (A.erase top) fun u ↦
      (treeSegEdgeMult hT o a b u : ℝ) * w (treeParentEdge hT o u)]
    congr 1
    refine List.map_congr_left fun u _ ↦ ?_
    unfold treeSegEdgeMult treeParentEdge undirected
    split_ifs
    · simp
    · simp; ring

end TreeWalkUpperBound

/-! ### Open-Walk Concatenation Helper -/

section OpenWalkConcat

variable {X : Type*} [PseudoMetricSpace X]

/-- Glue a non-empty sequence of consecutive open walks `w_0, w_1, ..., w_{k-1}` where each
`w_i` ends at the start of `w_{i+1}` (dropping the duplicate shared junction vertex). -/
def joinOpenWalks (s₀ : X) : List (List X) → List X
  | [] => [s₀]
  | [w] => w
  | w :: ws => w.dropLast ++ joinOpenWalks s₀ ws

omit [PseudoMetricSpace X] in
theorem joinOpenWalks_nil (s₀ : X) : joinOpenWalks s₀ [] = [s₀] := by
  unfold joinOpenWalks; rfl

/-- Inductive endpoint-chaining specification for `joinOpenWalks`: if `w_i` starts at `end_i` and
ends at `end_{i+1}`, then `joinOpenWalks` starts at `end_0`, ends at `end_k`, contains every
vertex of every `w_i`, and has length equal to the sum of `walkLen w_i`. -/
theorem joinOpenWalks_chain_spec (s₀ : X) :
    ∀ (ws : List (List X)) (a b : X) (hne : ws ≠ []),
      (∀ w ∈ ws, w ≠ []) →
      (ws.head hne).head? = some a →
      (ws.getLast hne).getLast? = some b →
      (∀ (i : ℕ) (hi : i + 1 < ws.length),
        (ws[i]'(by omega)).getLast? = (ws[i + 1]'hi).head?) →
      (joinOpenWalks s₀ ws).head? = some a ∧
      (joinOpenWalks s₀ ws).getLast? = some b ∧
      (∀ w ∈ ws, ∀ v ∈ w, v ∈ joinOpenWalks s₀ ws) ∧
      walkLen (joinOpenWalks s₀ ws) = (ws.map walkLen).sum := by
  intro ws
  induction ws with
  | nil => intro _ _ h; exact absurd rfl h
  | cons w tl ih =>
    intro a b _ hne_all hhd hgl hchain
    cases tl with
    | nil =>
      refine ⟨hhd, hgl, fun w' hw' v hv ↦ by
        simp only [List.mem_singleton] at hw'; subst hw'; exact hv, by simp [joinOpenWalks]⟩
    | cons w2 tl2 =>
      have hw_ne : w ≠ [] := hne_all w List.mem_cons_self
      have hlink : w.getLast? = w2.head? := hchain 0 (by simp)
      have hmid_ex : ∃ m : X, w.getLast? = some m ∧ w2.head? = some m :=
        ⟨w.getLast hw_ne, List.getLast?_eq_some_getLast hw_ne,
          hlink.symm.trans (List.getLast?_eq_some_getLast hw_ne)⟩
      obtain ⟨m, hm_last, hm_head⟩ := hmid_ex
      have hgl_tl : ((w2 :: tl2).getLast (List.cons_ne_nil w2 tl2)).getLast? = some b := by
        simpa [List.getLast_cons (List.cons_ne_nil w2 tl2)] using hgl
      have hih := ih m b (List.cons_ne_nil w2 tl2)
        (fun u hu ↦ hne_all u (List.mem_cons_of_mem w hu)) hm_head hgl_tl
        (fun i hi ↦ hchain (i + 1) (by simpa using hi))
      obtain ⟨htl_hd, htl_gl, htl_mem, htl_len⟩ := hih
      have hw_split : w = w.dropLast ++ [m] := by
        have h := (List.dropLast_append_getLast hw_ne).symm
        have hgl_w : w.getLast hw_ne = m := by
          rw [List.getLast?_eq_some_getLast hw_ne] at hm_last
          exact Option.some.inj hm_last
        rwa [hgl_w] at h
      have htl_cons : ∃ tlTail : List X, joinOpenWalks s₀ (w2 :: tl2) = m :: tlTail := by
        cases htl : joinOpenWalks s₀ (w2 :: tl2) with
        | nil => rw [htl] at htl_hd; simp at htl_hd
        | cons x xs =>
          rw [htl] at htl_hd; have hx : x = m := by simpa using htl_hd
          exact ⟨xs, by rw [hx]⟩
      obtain ⟨tlTail, htl_eq⟩ := htl_cons
      unfold joinOpenWalks
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hhd_w : w.head? = some a := hhd
        cases hdl : w.dropLast with
        | nil =>
          rw [hdl, List.nil_append] at hw_split
          rw [hw_split] at hhd_w
          have ham : a = m := (by simpa using hhd_w : m = a).symm
          simp [ham, htl_hd]
        | cons x xs =>
          rw [hdl, List.cons_append] at hw_split
          rw [hw_split] at hhd_w; simpa using hhd_w
      · rw [List.getLast?_append_of_ne_nil _ (by rw [htl_eq]; exact List.cons_ne_nil _ _)]
        exact htl_gl
      · intro w' hw' v hv
        rcases List.mem_cons.mp hw' with rfl | hmem_tl
        · rw [hw_split, List.mem_append, List.mem_singleton] at hv
          rcases hv with hdl | rfl
          · exact List.mem_append_left _ hdl
          · exact List.mem_append_right _ (htl_eq ▸ List.mem_cons_self)
        · exact List.mem_append_right _ (htl_mem w' hmem_tl v hv)
      · rw [htl_eq, walkLen_append_cons w.dropLast m tlTail, ← hw_split, ← htl_eq, htl_len]
        simp

/-- Prefix split for `joinOpenWalks` at step `k`: the first `k` walks form a prefix of
`joinOpenWalks s₀ ws` with exact walk length equal to the sum of their lengths. -/
theorem joinOpenWalks_take_prefix (s₀ : X) (ws : List (List X)) {a b : X}
    (hne : ws ≠ []) (hne_all : ∀ w ∈ ws, w ≠ [])
    (hhd : (ws.head hne).head? = some a)
    (hgl : (ws.getLast hne).getLast? = some b)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < ws.length),
      (ws[i]'(by omega)).getLast? = (ws[i + 1]'hi).head?)
    {k : ℕ} (hk0 : 0 < k) (hkle : k ≤ ws.length) :
    ∃ suf : List X,
      joinOpenWalks s₀ ws = joinOpenWalks s₀ (ws.take k) ++ suf ∧
      walkLen (joinOpenWalks s₀ (ws.take k)) = ((ws.take k).map walkLen).sum := by
  have htake_ne : ws.take k ≠ [] := by
    intro h
    have h1 := congrArg List.length h
    rw [List.length_take, min_eq_left hkle] at h1
    simp at h1; omega
  have htake_all : ∀ w ∈ ws.take k, w ≠ [] := fun w hw ↦ hne_all w (List.mem_of_mem_take hw)
  have htake_hd : ((ws.take k).head htake_ne).head? = some a := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons w tl =>
      have hk1 : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      obtain ⟨k', rfl⟩ := hk1
      simpa using hhd
  have htake_gl_ex : ∃ m : X, ((ws.take k).getLast htake_ne).getLast? = some m :=
    ⟨((ws.take k).getLast htake_ne).getLast (htake_all _ (List.getLast_mem htake_ne)),
      List.getLast?_eq_some_getLast _⟩
  obtain ⟨m, hm_gl⟩ := htake_gl_ex
  have htake_chain : ∀ (i : ℕ) (hi : i + 1 < (ws.take k).length),
      ((ws.take k)[i]'(by omega)).getLast? = ((ws.take k)[i + 1]'hi).head? := by
    intro i hi
    rw [List.length_take, min_eq_left hkle] at hi
    rw [List.getElem_take, List.getElem_take]
    exact hchain i (by omega)
  have hspec_take := joinOpenWalks_chain_spec s₀ (ws.take k) a m htake_ne htake_all
    htake_hd hm_gl htake_chain
  by_cases hkeq : k = ws.length
  · subst hkeq
    exact ⟨[], by simp, hspec_take.2.2.2⟩
  · have hdrop_ne : ws.drop k ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdrop_all : ∀ w ∈ ws.drop k, w ≠ [] := fun w hw ↦ hne_all w (List.mem_of_mem_drop hw)
    have hlink_km :
        ((ws.take k).getLast htake_ne).getLast? = ((ws.drop k).head hdrop_ne).head? := by
      have h1 : (ws.take k).getLast htake_ne = ws[k - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        simp only [List.length_take, min_eq_left hkle, List.getElem_take]
      have h2 : (ws.drop k).head hdrop_ne = ws[k]'(by omega) := by
        rw [List.head_eq_getElem]; simp
      rw [h1, h2]
      have := hchain (k - 1) (by omega)
      have hk_eq : k - 1 + 1 = k := by omega
      simpa [hk_eq] using this
    have hdrop_hd : ((ws.drop k).head hdrop_ne).head? = some m := hlink_km.symm.trans hm_gl
    have hdrop_gl : ((ws.drop k).getLast hdrop_ne).getLast? = some b := by
      have h1 : (ws.drop k).getLast hdrop_ne = ws.getLast hne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.length_drop, List.getElem_drop]
        congr 1; omega
      rw [h1]; exact hgl
    have hdrop_chain : ∀ (i : ℕ) (hi : i + 1 < (ws.drop k).length),
        ((ws.drop k)[i]'(by omega)).getLast? = ((ws.drop k)[i + 1]'hi).head? := by
      intro i hi
      rw [List.length_drop] at hi
      rw [List.getElem_drop, List.getElem_drop]
      have := hchain (k + i) (by omega)
      have heq : k + i + 1 = k + (i + 1) := by omega
      simpa [heq] using this
    have hspec_drop := joinOpenWalks_chain_spec s₀ (ws.drop k) m b hdrop_ne hdrop_all
      hdrop_hd hdrop_gl hdrop_chain
    have hjoin_app' : ∀ (l₁ l₂ : List (List X)), l₁ ≠ [] → l₂ ≠ [] →
        (∀ w ∈ l₁, w ≠ []) →
        joinOpenWalks s₀ (l₁ ++ l₂) = (joinOpenWalks s₀ l₁).dropLast ++ joinOpenWalks s₀ l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro _ h; exact absurd rfl h
      | cons w1 t1 ih1 =>
        intro l₂ _ hl2 hall1
        cases t1 with
        | nil =>
          cases l₂ with
          | nil => exact absurd rfl hl2
          | cons w2 t2 => simp [joinOpenWalks]
        | cons w2 t2 =>
          have hne_sub : joinOpenWalks s₀ (w2 :: t2) ≠ [] := by
            clear ih1
            have hgen : ∀ (l : List (List X)), l ≠ [] → (∀ w ∈ l, w ≠ []) →
                joinOpenWalks s₀ l ≠ [] := by
              intro l
              induction l with
              | nil => intro h; exact absurd rfl h
              | cons u us ihu =>
                intro _ hau
                cases us with
                | nil => exact hau u List.mem_cons_self
                | cons u2 us2 =>
                  unfold joinOpenWalks
                  exact List.append_ne_nil_of_right_ne_nil _
                    (ihu (List.cons_ne_nil _ _) fun z hz ↦ hau z (List.mem_cons_of_mem _ hz))
            exact hgen (w2 :: t2) (List.cons_ne_nil _ _) fun z hz ↦
              hall1 z (List.mem_cons_of_mem _ hz)
          have hstep_app : (w1 :: w2 :: t2) ++ l₂ = w1 :: ((w2 :: t2) ++ l₂) := rfl
          rw [hstep_app]
          have hstep_j : joinOpenWalks s₀ (w1 :: ((w2 :: t2) ++ l₂)) =
              w1.dropLast ++ joinOpenWalks s₀ ((w2 :: t2) ++ l₂) := by
            cases hsub : (w2 :: t2) ++ l₂ with
            | nil => simp at hsub
            | cons _ _ => rfl
          rw [hstep_j,
            ih1 l₂ (List.cons_ne_nil w2 t2) hl2 fun z hz ↦ hall1 z (List.mem_cons_of_mem _ hz)]
          simp only [joinOpenWalks]
          rw [List.dropLast_append_of_ne_nil hne_sub, List.append_assoc]
    have hws_eq : joinOpenWalks s₀ ws =
        (joinOpenWalks s₀ (ws.take k)).dropLast ++ joinOpenWalks s₀ (ws.drop k) := by
      conv_lhs => rw [← List.take_append_drop k ws]
      exact hjoin_app' (ws.take k) (ws.drop k) htake_ne hdrop_ne htake_all
    have htake_ne_j : joinOpenWalks s₀ (ws.take k) ≠ [] := by
      intro h; rw [h] at hspec_take; simp at hspec_take
    have htake_split : joinOpenWalks s₀ (ws.take k) =
        (joinOpenWalks s₀ (ws.take k)).dropLast ++ [m] := by
      have h := (List.dropLast_append_getLast htake_ne_j).symm
      have hgl_j : (joinOpenWalks s₀ (ws.take k)).getLast htake_ne_j = m := by
        have h1 := hspec_take.2.1
        rw [List.getLast?_eq_some_getLast htake_ne_j] at h1
        exact Option.some.inj h1
      rwa [hgl_j] at h
    cases hdj : joinOpenWalks s₀ (ws.drop k) with
    | nil => have h1 := hspec_drop.1; rw [hdj] at h1; simp at h1
    | cons dm dtl =>
      have hdm : dm = m := by have h1 := hspec_drop.1; rw [hdj] at h1; simpa using h1
      subst hdm
      refine ⟨dtl, ?_, hspec_take.2.2.2⟩
      rw [hws_eq, hdj]
      conv_rhs => rw [htake_split, List.append_assoc]
      rfl

end OpenWalkConcat

end Papers.arxiv_2107_10454

end
