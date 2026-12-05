module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.OutForest
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Tree-Child and One-Component Tree-Child Phylogenetic Networks

This module formalizes the graph-theoretic foundations of tree-child phylogenetic networks
($\mathcal{TC}_{n,k}$) and one-component tree-child phylogenetic networks ($\mathcal{OTC}_{n,k}$)
from Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child
Networks"* (`arXiv:2110.03842v1`):

1. **Node categories on finite digraphs**:
   - `IsRootNode` (`inDegree = 0 ∧ outDegree = 1`),
   - `IsLeafNode` (`inDegree = 1 ∧ outDegree = 0`),
   - `IsTreeNode` (`inDegree = 1 ∧ outDegree = 2`),
   - `IsReticulationNode` (`inDegree = 2 ∧ outDegree = 1`),
   together with pairwise mutual exclusion, unique parent/child existence, and invariance under
   digraph isomorphisms (`Digraph.Iso`).
2. **Tree-child and one-component tree-child DAG predicates**:
   - `IsUnindexedTreeChildDAG` and `IsTreeChildDAG`: acyclicity, partition into the four node
     categories, unique root, bijective leaf labeling by `Finset.Icc 1 n`, the tree-child property
     (every non-leaf node—equivalently every internal node, since the root's unique child is
     automatically non-reticulation—has a non-reticulation child), and reticulation count `k`.
   - `IsUnindexedOneComponentTreeChildDAG` and `IsOneComponentTreeChildDAG`: tree-child DAGs in
     which every child of a reticulation node is a leaf.
3. **Structural theorems, handshaking vertex counts, reticulation bounds, and rigidity**:
   - Reachability of every vertex from the unique root (`IsTreeChildDAG.reflTransGen_root`) and
     nonemptiness of the leaf set (`1 ≤ n`).
   - Exact vertex and arc counts via directed handshaking:
     `{v | IsLeafNode D v}.ncard = n`, `{v | IsTreeNode D v}.ncard = n + k - 1`,
     `Fintype.card V = 2 * n + 2 * k`, and `D.arcCount = 2 * n + 3 * k - 1`.
   - Reticulation upper bound `k + 1 ≤ n` (`k ≤ n - 1`) and the `k = 0` phylogenetic out-forest
     characterization (`D.IsOutForest`,
     `IsOneComponentTreeChildDAG D n 0 leaf ↔ IsTreeChildDAG D n 0 leaf`).
   - Rigidity of leaf-preserving isomorphisms (`IsTreeChildDAG.iso_ext`): any two isomorphisms
     between tree-child DAGs that agree on the labeled leaves are equal.
   - One-component reticulation-parent structure: every parent of a reticulation node in an OTC is
     a tree node, and no vertex is adjacent to two distinct reticulation nodes, so the parents of
     the `k` reticulation nodes form a set of `2 * k` distinct tree nodes.
4. **Canonical isomorphism-class network types**:
   - `TreeChildNetwork n k` ($\mathcal{TC}_{n,k}$), `OneComponentTreeChildNetwork n k`
     ($\mathcal{OTC}_{n,k}$), and `OneComponentTreeChildNetworkWithLeaves n` (all OTCs with `n`
     leaves without fixing `k` in advance), constructed as finite quotients by leaf-preserving
     `Digraph.Iso`, with `[Fintype]` instances, universal `ofDAG` constructors, and canonical sigma
     decomposition `oneComponentTreeChildNetworkWithLeavesEquivSigma`.

## Main declarations

- `IsRootNode`, `IsLeafNode`, `IsTreeNode`, `IsReticulationNode`
- `IsUnindexedTreeChildDAG`, `IsTreeChildDAG`, `IsUnindexedOneComponentTreeChildDAG`,
  `IsOneComponentTreeChildDAG`
- `IsTreeChildDAG.root`, `IsTreeChildDAG.reflTransGen_root`, `IsTreeChildDAG.one_le_leaves`,
  `IsTreeChildDAG.ncard_isTreeNode`, `IsTreeChildDAG.card_verts`,
  `IsTreeChildDAG.reticulations_le`, `IsTreeChildDAG.isOutForest_of_zero`,
  `IsTreeChildDAG.iso_ext`
- `IsOneComponentTreeChildDAG.isTreeNode_of_adj_isReticulationNode`,
  `IsOneComponentTreeChildDAG.adj_isReticulationNode_unique`,
  `IsOneComponentTreeChildDAG.ncard_reticulationParents`
- `TreeChildNetwork`, `OneComponentTreeChildNetwork`, `OneComponentTreeChildNetworkWithLeaves`,
  `OneComponentTreeChildNetworkWithLeaves.reticulationCount`,
  `oneComponentTreeChildNetworkWithLeavesEquivSigma`, `oneComponentTreeChildNetworkZeroEquiv`

## Source correspondence

- `bij-OTCs.tex`:
  - Definition 1 (lines 48–59): `IsRootNode`, `IsLeafNode`, `IsTreeNode`, `IsReticulationNode`,
    `IsUnindexedTreeChildDAG`, `IsTreeChildDAG`, `TreeChildNetwork`.
  - Remark 1 (lines 61–63): `IsTreeChildDAG.reticulations_le`,
    `IsTreeChildDAG.reticulations_add_one_le`, `IsTreeChildDAG.isOutForest_of_zero`,
    `oneComponentTreeChildNetworkZeroEquiv`.
  - Definition 3 (lines 90–92): `IsUnindexedOneComponentTreeChildDAG`,
    `IsOneComponentTreeChildDAG`, `OneComponentTreeChildNetwork`.
  - Section 2 (lines 149–150, reticulation deletion):
    `IsOneComponentTreeChildDAG.isTreeNode_of_adj_isReticulationNode`,
    `IsOneComponentTreeChildDAG.adj_isReticulationNode_unique`,
    `IsOneComponentTreeChildDAG.ncard_reticulationParents`.
  - Theorem 2 (lines 230–235, random OTC with $n$ leaves and its reticulation count $R_n$):
    `OneComponentTreeChildNetworkWithLeaves`,
    `OneComponentTreeChildNetworkWithLeaves.reticulationCount`,
    `oneComponentTreeChildNetworkWithLeavesEquivSigma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation

open Digraph

section NodeCategories
variable {V W : Type*} [Fintype V] [Fintype W]

/-- A vertex `v` of a finite digraph `D` is a root node if it has indegree `0` and outdegree `1`. -/
def IsRootNode (D : Digraph V) (v : V) : Prop :=
  D.inDegree v = 0 ∧ D.outDegree v = 1

/-- Definitional unfolding of `IsRootNode`. -/
lemma isRootNode_def (D : Digraph V) (v : V) :
    IsRootNode D v = (D.inDegree v = 0 ∧ D.outDegree v = 1) := rfl

/-- Characterization of `IsRootNode` by indegree `0` and outdegree `1`. -/
@[simp, grind =] theorem isRootNode_iff {D : Digraph V} {v : V} :
    IsRootNode D v ↔ D.inDegree v = 0 ∧ D.outDegree v = 1 := .rfl

/-- A root node has indegree `0`. -/
theorem IsRootNode.inDegree_eq {D : Digraph V} {v : V} (h : IsRootNode D v) :
    D.inDegree v = 0 := h.1

/-- A root node has outdegree `1`. -/
theorem IsRootNode.outDegree_eq {D : Digraph V} {v : V} (h : IsRootNode D v) :
    D.outDegree v = 1 := h.2

/-- Every root node is a source (`Digraph.IsSource`). -/
theorem IsRootNode.isSource {D : Digraph V} {v : V} (h : IsRootNode D v) :
    D.IsSource v := isSource_iff_inDegree_eq_zero.mpr h.1

/-- A vertex `v` of a finite digraph `D` is a leaf node if it has indegree `1` and outdegree `0`. -/
def IsLeafNode (D : Digraph V) (v : V) : Prop :=
  D.inDegree v = 1 ∧ D.outDegree v = 0

/-- Definitional unfolding of `IsLeafNode`. -/
lemma isLeafNode_def (D : Digraph V) (v : V) :
    IsLeafNode D v = (D.inDegree v = 1 ∧ D.outDegree v = 0) := rfl

/-- Characterization of `IsLeafNode` by indegree `1` and outdegree `0`. -/
@[simp, grind =] theorem isLeafNode_iff {D : Digraph V} {v : V} :
    IsLeafNode D v ↔ D.inDegree v = 1 ∧ D.outDegree v = 0 := .rfl

/-- A leaf node has indegree `1`. -/
theorem IsLeafNode.inDegree_eq {D : Digraph V} {v : V} (h : IsLeafNode D v) :
    D.inDegree v = 1 := h.1

/-- A leaf node has outdegree `0`. -/
theorem IsLeafNode.outDegree_eq {D : Digraph V} {v : V} (h : IsLeafNode D v) :
    D.outDegree v = 0 := h.2

/-- Every leaf node is a sink (`Digraph.IsSink`). -/
theorem IsLeafNode.isSink {D : Digraph V} {v : V} (h : IsLeafNode D v) :
    D.IsSink v := isSink_iff_outDegree_eq_zero.mpr h.2

/-- A vertex `v` of a finite digraph `D` is a tree node if it has indegree `1` and outdegree `2`. -/
def IsTreeNode (D : Digraph V) (v : V) : Prop :=
  D.inDegree v = 1 ∧ D.outDegree v = 2

/-- Definitional unfolding of `IsTreeNode`. -/
lemma isTreeNode_def (D : Digraph V) (v : V) :
    IsTreeNode D v = (D.inDegree v = 1 ∧ D.outDegree v = 2) := rfl

/-- Characterization of `IsTreeNode` by indegree `1` and outdegree `2`. -/
@[simp, grind =] theorem isTreeNode_iff {D : Digraph V} {v : V} :
    IsTreeNode D v ↔ D.inDegree v = 1 ∧ D.outDegree v = 2 := .rfl

/-- A tree node has indegree `1`. -/
theorem IsTreeNode.inDegree_eq {D : Digraph V} {v : V} (h : IsTreeNode D v) :
    D.inDegree v = 1 := h.1

/-- A tree node has outdegree `2`. -/
theorem IsTreeNode.outDegree_eq {D : Digraph V} {v : V} (h : IsTreeNode D v) :
    D.outDegree v = 2 := h.2

/-- A vertex `v` of a finite digraph `D` is a reticulation node if it has indegree `2` and
outdegree `1`. -/
def IsReticulationNode (D : Digraph V) (v : V) : Prop :=
  D.inDegree v = 2 ∧ D.outDegree v = 1

/-- Definitional unfolding of `IsReticulationNode`. -/
lemma isReticulationNode_def (D : Digraph V) (v : V) :
    IsReticulationNode D v = (D.inDegree v = 2 ∧ D.outDegree v = 1) := rfl

/-- Characterization of `IsReticulationNode` by indegree `2` and outdegree `1`. -/
@[simp, grind =] theorem isReticulationNode_iff {D : Digraph V} {v : V} :
    IsReticulationNode D v ↔ D.inDegree v = 2 ∧ D.outDegree v = 1 := .rfl

/-- A reticulation node has indegree `2`. -/
theorem IsReticulationNode.inDegree_eq {D : Digraph V} {v : V} (h : IsReticulationNode D v) :
    D.inDegree v = 2 := h.1

/-- A reticulation node has outdegree `1`. -/
theorem IsReticulationNode.outDegree_eq {D : Digraph V} {v : V} (h : IsReticulationNode D v) :
    D.outDegree v = 1 := h.2

/-- If `D.inDegree v ≤ 1`, then `v` has at most one in-neighbor. -/
theorem eq_of_inDegree_le_one {D : Digraph V} {v u₁ u₂ : V} (h : D.inDegree v ≤ 1)
    (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v) : u₁ = u₂ := by
  rw [inDegree_def] at h
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp h h₁ h₂

/-- If `D.outDegree v ≤ 1`, then `v` has at most one out-neighbor. -/
theorem eq_of_outDegree_le_one {D : Digraph V} {v w₁ w₂ : V} (h : D.outDegree v ≤ 1)
    (h₁ : D.Adj v w₁) (h₂ : D.Adj v w₂) : w₁ = w₂ := by
  rw [outDegree_def] at h
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp h h₁ h₂

/-- A vertex with `inDegree v = 1` has a unique in-neighbor. -/
theorem existsUnique_in_adj_of_inDegree_eq_one {D : Digraph V} {v : V} (h : D.inDegree v = 1) :
    ∃! u : V, D.Adj u v := by
  rw [inDegree_def, Set.ncard_eq_one] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_, fun u' hu' ↦ ?_⟩
  · have : u ∈ D.inNeighborSet v := by rw [hu]; exact Set.mem_singleton u
    exact this
  · have : u' ∈ ({u} : Set V) := hu ▸ hu'
    exact Set.mem_singleton_iff.mp this

/-- A vertex with `outDegree v = 1` has a unique out-neighbor. -/
theorem existsUnique_out_adj_of_outDegree_eq_one {D : Digraph V} {v : V} (h : D.outDegree v = 1) :
    ∃! w : V, D.Adj v w := by
  rw [outDegree_def, Set.ncard_eq_one] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_, fun w' hw' ↦ ?_⟩
  · have : w ∈ D.outNeighborSet v := by rw [hw]; exact Set.mem_singleton w
    exact this
  · have : w' ∈ ({w} : Set V) := hw ▸ hw'
    exact Set.mem_singleton_iff.mp this

/-- Every root node has a unique out-neighbor (child). -/
theorem IsRootNode.existsUnique_adj {D : Digraph V} {v : V} (h : IsRootNode D v) :
    ∃! w : V, D.Adj v w := existsUnique_out_adj_of_outDegree_eq_one h.2

/-- Every leaf node has a unique in-neighbor (parent). -/
theorem IsLeafNode.existsUnique_adj {D : Digraph V} {v : V} (h : IsLeafNode D v) :
    ∃! u : V, D.Adj u v := existsUnique_in_adj_of_inDegree_eq_one h.1

/-- Every tree node has a unique in-neighbor (parent). -/
theorem IsTreeNode.existsUnique_in_adj {D : Digraph V} {v : V} (h : IsTreeNode D v) :
    ∃! u : V, D.Adj u v := existsUnique_in_adj_of_inDegree_eq_one h.1

/-- Every reticulation node has a unique out-neighbor (child). -/
theorem IsReticulationNode.existsUnique_out_adj {D : Digraph V} {v : V}
    (h : IsReticulationNode D v) : ∃! w : V, D.Adj v w :=
  existsUnique_out_adj_of_outDegree_eq_one h.2

/-- Every reticulation node has exactly two distinct in-neighbors (parents). -/
theorem IsReticulationNode.exists_inNeighbors {D : Digraph V} {v : V}
    (h : IsReticulationNode D v) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ D.inNeighborSet v = {u₁, u₂} := by
  have hcard : (D.inNeighborSet v).ncard = 2 := by rw [← inDegree_def, h.1]
  exact Set.ncard_eq_two.mp hcard

/-- Every tree node has exactly two distinct out-neighbors (children). -/
theorem IsTreeNode.exists_outNeighbors {D : Digraph V} {v : V} (h : IsTreeNode D v) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ D.outNeighborSet v = {w₁, w₂} := by
  have hcard : (D.outNeighborSet v).ncard = 2 := by rw [← outDegree_def, h.2]
  exact Set.ncard_eq_two.mp hcard

/-- Digraph isomorphisms preserve and reflect root nodes. -/
theorem Iso.isRootNode_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    IsRootNode E (φ v) ↔ IsRootNode D v := by
  simp only [Papers.arxiv_2110_03842.isRootNode_iff, φ.inDegree_eq, φ.outDegree_eq]

/-- Digraph isomorphisms preserve and reflect leaf nodes. -/
theorem Iso.isLeafNode_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    IsLeafNode E (φ v) ↔ IsLeafNode D v := by
  simp only [Papers.arxiv_2110_03842.isLeafNode_iff, φ.inDegree_eq, φ.outDegree_eq]

/-- Digraph isomorphisms preserve and reflect tree nodes. -/
theorem Iso.isTreeNode_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    IsTreeNode E (φ v) ↔ IsTreeNode D v := by
  simp only [Papers.arxiv_2110_03842.isTreeNode_iff, φ.inDegree_eq, φ.outDegree_eq]

/-- Digraph isomorphisms preserve and reflect reticulation nodes. -/
theorem Iso.isReticulationNode_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    IsReticulationNode E (φ v) ↔ IsReticulationNode D v := by
  simp only [Papers.arxiv_2110_03842.isReticulationNode_iff, φ.inDegree_eq, φ.outDegree_eq]

/-- Digraph isomorphisms map the set of leaf nodes of `D` onto the set of leaf nodes of `E`. -/
theorem Iso.image_setOf_isLeafNode {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    φ '' {v : V | IsLeafNode D v} = {w : W | IsLeafNode E w} := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩; exact (Iso.isLeafNode_iff φ).mpr hv
  · obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, (Iso.isLeafNode_iff φ).mp hw, rfl⟩

/-- Digraph isomorphisms map the set of tree nodes of `D` onto the set of tree nodes of `E`. -/
theorem Iso.image_setOf_isTreeNode {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    φ '' {v : V | IsTreeNode D v} = {w : W | IsTreeNode E w} := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩; exact (Iso.isTreeNode_iff φ).mpr hv
  · obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, (Iso.isTreeNode_iff φ).mp hw, rfl⟩

/-- Digraph isomorphisms map the set of reticulation nodes of `D` onto the set of reticulation
nodes of `E`. -/
theorem Iso.image_setOf_isReticulationNode {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    φ '' {v : V | IsReticulationNode D v} = {w : W | IsReticulationNode E w} := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩; exact (Iso.isReticulationNode_iff φ).mpr hv
  · obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, (Iso.isReticulationNode_iff φ).mp hw, rfl⟩

/-- Digraph isomorphisms preserve the number of reticulation nodes. -/
theorem Iso.ncard_isReticulationNode_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    {w : W | IsReticulationNode E w}.ncard = {v : V | IsReticulationNode D v}.ncard := by
  rw [← Iso.image_setOf_isReticulationNode φ, Set.ncard_image_of_injective _ φ.injective]

end NodeCategories

section TreeChildDAG
variable {V W : Type*} [Fintype V]

/-- In any finite acyclic digraph whose vertices belong to the four phylogenetic node categories
and which has a unique root node `r`, the unique child of `r` is not a reticulation node. -/
theorem exists_adj_not_isReticulationNode_of_isRootNode {D : Digraph V}
    (hacyc : D.IsAcyclic)
    (hcat : ∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v)
    (hroot : ∃! r : V, IsRootNode D r) {r : V} (hr : IsRootNode D r) :
    ∃ w : V, D.Adj r w ∧ ¬ IsReticulationNode D w := by
  obtain ⟨c, hrc, -⟩ := hr.existsUnique_adj
  have hcr : c ≠ r := (hacyc.isLoopless.ne_of_adj hrc).symm
  let S : Set V := {v : V | v ≠ r}
  have hS_ne : Nonempty S := ⟨⟨c, hcr⟩⟩
  obtain ⟨s, hs⟩ := (hacyc.induce S).exists_isSource
  have hnot_root : ¬ IsRootNode D s.1 := fun hsr ↦ s.2 (hroot.unique hsr hr)
  have hpos : 0 < D.inDegree s.1 := by
    rcases hcat s.1 with h1 | h2 | h3 | h4
    · exact (hnot_root h1).elim
    · rw [h2.1]; exact Nat.one_pos
    · rw [h3.1]; exact Nat.one_pos
    · rw [h4.1]; exact Nat.two_pos
  obtain ⟨u, hus⟩ := inDegree_pos_iff.mp hpos
  have hur : ∀ x : V, D.Adj x s.1 → x = r := by
    intro x hxs
    by_contra hxr
    exact hs ⟨x, hxr⟩ (induce_adj.mpr hxs)
  have hrs : D.Adj r s.1 := hur u hus ▸ hus
  have hin : D.inNeighborSet s.1 = {r} := by
    ext x
    simp only [mem_inNeighborSet_iff, Set.mem_singleton_iff]
    exact ⟨hur x, fun h ↦ h ▸ hrs⟩
  have hindeg : D.inDegree s.1 = 1 := by
    rw [inDegree_def, hin, Set.ncard_singleton]
  exact ⟨s.1, hrs, fun hret ↦ by have := hret.1; omega⟩

/-- A finite digraph `D` with leaf-labeling embedding `leaf : Finset.Icc 1 n ↪ V` is a tree-child
directed acyclic graph with `n` leaves (without specifying the reticulation count in advance) if:
1. `D` is acyclic (`D.IsAcyclic`);
2. every vertex is a root, leaf, tree node, or reticulation node;
3. `D` has a unique root node;
4. `Set.range leaf` is the set of leaf nodes of `D`; and
5. every non-leaf node has at least one child that is not a reticulation node. -/
def IsUnindexedTreeChildDAG (D : Digraph V) (n : ℕ) (leaf : Finset.Icc 1 n ↪ V) : Prop :=
  D.IsAcyclic ∧
    (∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v) ∧
    (∃! r : V, IsRootNode D r) ∧
    Set.range leaf = {v : V | IsLeafNode D v} ∧
    ∀ v : V, ¬ IsLeafNode D v → ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w

/-- Definitional unfolding of `IsUnindexedTreeChildDAG`. -/
lemma isUnindexedTreeChildDAG_def (D : Digraph V) (n : ℕ) (leaf : Finset.Icc 1 n ↪ V) :
    IsUnindexedTreeChildDAG D n leaf =
      (D.IsAcyclic ∧
        (∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v) ∧
        (∃! r : V, IsRootNode D r) ∧
        Set.range leaf = {v : V | IsLeafNode D v} ∧
        ∀ v : V, ¬ IsLeafNode D v → ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w) := rfl

/-- Characterization of `IsUnindexedTreeChildDAG`. -/
@[grind =] theorem isUnindexedTreeChildDAG_iff {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} :
    IsUnindexedTreeChildDAG D n leaf ↔
      D.IsAcyclic ∧
        (∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v) ∧
        (∃! r : V, IsRootNode D r) ∧
        Set.range leaf = {v : V | IsLeafNode D v} ∧
        ∀ v : V, ¬ IsLeafNode D v → ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w := .rfl

/-- A finite digraph `D` with leaf-labeling embedding `leaf : Finset.Icc 1 n ↪ V` is a tree-child
directed acyclic graph with `n` leaves and `k` reticulation nodes if:
1. `D` is acyclic (`D.IsAcyclic`);
2. every vertex is a root, leaf, tree node, or reticulation node;
3. `D` has a unique root node;
4. `Set.range leaf` is the set of leaf nodes of `D`;
5. every non-leaf node has at least one child that is not a reticulation node; and
6. `D` has exactly `k` reticulation nodes. -/
def IsTreeChildDAG (D : Digraph V) (n k : ℕ) (leaf : Finset.Icc 1 n ↪ V) : Prop :=
  D.IsAcyclic ∧
    (∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v) ∧
    (∃! r : V, IsRootNode D r) ∧
    Set.range leaf = {v : V | IsLeafNode D v} ∧
    (∀ v : V, ¬ IsLeafNode D v → ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w) ∧
    {v : V | IsReticulationNode D v}.ncard = k

/-- Definitional unfolding of `IsTreeChildDAG`. -/
lemma isTreeChildDAG_def (D : Digraph V) (n k : ℕ) (leaf : Finset.Icc 1 n ↪ V) :
    IsTreeChildDAG D n k leaf =
      (D.IsAcyclic ∧
        (∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v) ∧
        (∃! r : V, IsRootNode D r) ∧
        Set.range leaf = {v : V | IsLeafNode D v} ∧
        (∀ v : V, ¬ IsLeafNode D v → ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w) ∧
        {v : V | IsReticulationNode D v}.ncard = k) := rfl

/-- Characterization of `IsTreeChildDAG`. -/
@[grind =] theorem isTreeChildDAG_iff {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V} :
    IsTreeChildDAG D n k leaf ↔
      D.IsAcyclic ∧
        (∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v) ∧
        (∃! r : V, IsRootNode D r) ∧
        Set.range leaf = {v : V | IsLeafNode D v} ∧
        (∀ v : V, ¬ IsLeafNode D v → ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w) ∧
        {v : V | IsReticulationNode D v}.ncard = k := .rfl

/-- `IsTreeChildDAG D n k leaf` holds if and only if `IsUnindexedTreeChildDAG D n leaf` holds and
`{v : V | IsReticulationNode D v}.ncard = k`. -/
theorem isTreeChildDAG_iff_isUnindexedTreeChildDAG {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} :
    IsTreeChildDAG D n k leaf ↔
      IsUnindexedTreeChildDAG D n leaf ∧ {v : V | IsReticulationNode D v}.ncard = k := by
  simp only [isTreeChildDAG_iff, isUnindexedTreeChildDAG_iff, and_assoc]

/-- Every unindexed tree-child DAG with `n` leaves is a tree-child DAG with `n` leaves and
`{v : V | IsReticulationNode D v}.ncard` reticulation nodes. -/
theorem IsUnindexedTreeChildDAG.isTreeChildDAG {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsUnindexedTreeChildDAG D n leaf) :
    IsTreeChildDAG D n {v : V | IsReticulationNode D v}.ncard leaf :=
  isTreeChildDAG_iff_isUnindexedTreeChildDAG.mpr ⟨h, rfl⟩

/-- Every tree-child DAG with `n` leaves and `k` reticulation nodes is an unindexed tree-child DAG
with `n` leaves. -/
theorem IsTreeChildDAG.isUnindexedTreeChildDAG {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n k leaf) :
    IsUnindexedTreeChildDAG D n leaf :=
  (isTreeChildDAG_iff_isUnindexedTreeChildDAG.mp h).1

/-- Equivalence between formulating the tree-child condition on all non-leaf nodes
`¬ IsLeafNode D v` versus on internal nodes `IsTreeNode D v ∨ IsReticulationNode D v`, because the
unique root node's child is automatically not a reticulation node. -/
theorem isTreeChildDAG_iff_internal {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V} :
    IsTreeChildDAG D n k leaf ↔
      D.IsAcyclic ∧
        (∀ v : V, IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v) ∧
        (∃! r : V, IsRootNode D r) ∧
        Set.range leaf = {v : V | IsLeafNode D v} ∧
        (∀ v : V, IsTreeNode D v ∨ IsReticulationNode D v →
          ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w) ∧
        {v : V | IsReticulationNode D v}.ncard = k := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, fun v hv ↦ h5 v ?_, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, fun v hv ↦ ?_, h6⟩⟩
  · rintro ⟨_, hlout⟩
    rcases hv with ⟨_, htout⟩ | ⟨_, hrout⟩ <;> omega
  · rcases h2 v with hroot | hleaf | htree | hret
    · exact exists_adj_not_isReticulationNode_of_isRootNode h1 h2 h3 hroot
    · exact (hv hleaf).elim
    · exact h5 v (.inl htree)
    · exact h5 v (.inr hret)

/-- A finite digraph `D` with leaf-labeling embedding `leaf : Finset.Icc 1 n ↪ V` is a
one-component tree-child directed acyclic graph with `n` leaves (without specifying the
reticulation count in advance) if it is a tree-child DAG and every child of a reticulation node is
a leaf node. -/
def IsUnindexedOneComponentTreeChildDAG (D : Digraph V) (n : ℕ)
    (leaf : Finset.Icc 1 n ↪ V) : Prop :=
  IsUnindexedTreeChildDAG D n leaf ∧
    ∀ v w : V, IsReticulationNode D v → D.Adj v w → IsLeafNode D w

/-- Definitional unfolding of `IsUnindexedOneComponentTreeChildDAG`. -/
lemma isUnindexedOneComponentTreeChildDAG_def (D : Digraph V) (n : ℕ)
    (leaf : Finset.Icc 1 n ↪ V) :
    IsUnindexedOneComponentTreeChildDAG D n leaf =
      (IsUnindexedTreeChildDAG D n leaf ∧
        ∀ v w : V, IsReticulationNode D v → D.Adj v w → IsLeafNode D w) := rfl

/-- Characterization of `IsUnindexedOneComponentTreeChildDAG`. -/
@[grind =] theorem isUnindexedOneComponentTreeChildDAG_iff {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} :
    IsUnindexedOneComponentTreeChildDAG D n leaf ↔
      IsUnindexedTreeChildDAG D n leaf ∧
        ∀ v w : V, IsReticulationNode D v → D.Adj v w → IsLeafNode D w := .rfl

/-- A finite digraph `D` with leaf-labeling embedding `leaf : Finset.Icc 1 n ↪ V` is a
one-component tree-child directed acyclic graph with `n` leaves and `k` reticulation nodes if it is
a tree-child DAG with `n` leaves and `k` reticulation nodes and every child of a reticulation node
is a leaf node. -/
def IsOneComponentTreeChildDAG (D : Digraph V) (n k : ℕ) (leaf : Finset.Icc 1 n ↪ V) : Prop :=
  IsTreeChildDAG D n k leaf ∧ ∀ v w : V, IsReticulationNode D v → D.Adj v w → IsLeafNode D w

/-- Definitional unfolding of `IsOneComponentTreeChildDAG`. -/
lemma isOneComponentTreeChildDAG_def (D : Digraph V) (n k : ℕ) (leaf : Finset.Icc 1 n ↪ V) :
    IsOneComponentTreeChildDAG D n k leaf =
      (IsTreeChildDAG D n k leaf ∧
        ∀ v w : V, IsReticulationNode D v → D.Adj v w → IsLeafNode D w) := rfl

/-- Characterization of `IsOneComponentTreeChildDAG`. -/
@[grind =] theorem isOneComponentTreeChildDAG_iff {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} :
    IsOneComponentTreeChildDAG D n k leaf ↔
      IsTreeChildDAG D n k leaf ∧
        ∀ v w : V, IsReticulationNode D v → D.Adj v w → IsLeafNode D w := .rfl

/-- `IsOneComponentTreeChildDAG D n k leaf` holds if and only if
`IsUnindexedOneComponentTreeChildDAG D n leaf` holds and
`{v : V | IsReticulationNode D v}.ncard = k`. -/
theorem isOneComponentTreeChildDAG_iff_isUnindexedOneComponentTreeChildDAG {D : Digraph V}
    {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V} :
    IsOneComponentTreeChildDAG D n k leaf ↔
      IsUnindexedOneComponentTreeChildDAG D n leaf ∧
        {v : V | IsReticulationNode D v}.ncard = k := by
  rw [isOneComponentTreeChildDAG_iff, isUnindexedOneComponentTreeChildDAG_iff,
    isTreeChildDAG_iff_isUnindexedTreeChildDAG]
  tauto

/-- Every unindexed one-component tree-child DAG with `n` leaves is a one-component tree-child DAG
with `n` leaves and `{v : V | IsReticulationNode D v}.ncard` reticulation nodes. -/
theorem IsUnindexedOneComponentTreeChildDAG.isOneComponentTreeChildDAG {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsUnindexedOneComponentTreeChildDAG D n leaf) :
    IsOneComponentTreeChildDAG D n {v : V | IsReticulationNode D v}.ncard leaf :=
  isOneComponentTreeChildDAG_iff_isUnindexedOneComponentTreeChildDAG.mpr ⟨h, rfl⟩

/-- Every one-component tree-child DAG with `n` leaves and `k` reticulation nodes is an unindexed
one-component tree-child DAG with `n` leaves. -/
theorem IsOneComponentTreeChildDAG.isUnindexedOneComponentTreeChildDAG {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsOneComponentTreeChildDAG D n k leaf) :
    IsUnindexedOneComponentTreeChildDAG D n leaf :=
  (isOneComponentTreeChildDAG_iff_isUnindexedOneComponentTreeChildDAG.mp h).1

namespace IsTreeChildDAG
variable {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V}

/-- Every tree-child DAG is acyclic. -/
theorem isAcyclic (h : IsTreeChildDAG D n k leaf) : D.IsAcyclic := h.1

/-- Every vertex of a tree-child DAG belongs to one of the four phylogenetic node categories. -/
theorem node_category (h : IsTreeChildDAG D n k leaf) (v : V) :
    IsRootNode D v ∨ IsLeafNode D v ∨ IsTreeNode D v ∨ IsReticulationNode D v := h.2.1 v

/-- A tree-child DAG possesses a unique root node. -/
theorem existsUnique_root (h : IsTreeChildDAG D n k leaf) : ∃! r : V, IsRootNode D r := h.2.2.1

/-- The range of the leaf-labeling embedding `leaf` is the set of leaf nodes of `D`. -/
theorem range_leaf (h : IsTreeChildDAG D n k leaf) :
    Set.range leaf = {v : V | IsLeafNode D v} := h.2.2.2.1

/-- Every non-leaf node in a tree-child DAG has at least one child that is not a reticulation
node. -/
theorem treeChild (h : IsTreeChildDAG D n k leaf) {v : V} (hv : ¬ IsLeafNode D v) :
    ∃ w : V, D.Adj v w ∧ ¬ IsReticulationNode D w := h.2.2.2.2.1 v hv

/-- The number of reticulation nodes of `D` equals `k`. -/
theorem ncard_isReticulationNode (h : IsTreeChildDAG D n k leaf) :
    {v : V | IsReticulationNode D v}.ncard = k := h.2.2.2.2.2

/-- Every labeled leaf `leaf x` is a leaf node of `D`. -/
theorem isLeafNode_leaf (h : IsTreeChildDAG D n k leaf) (x : Finset.Icc 1 n) :
    IsLeafNode D (leaf x) := by
  have hx : leaf x ∈ Set.range leaf := Set.mem_range_self x
  rwa [h.range_leaf] at hx

/-- The unique root vertex of a tree-child DAG `D`. -/
noncomputable def root (h : IsTreeChildDAG D n k leaf) : V :=
  h.existsUnique_root.choose

/-- Definitional unfolding of `IsTreeChildDAG.root`. -/
lemma root_def (h : IsTreeChildDAG D n k leaf) :
    h.root = h.existsUnique_root.choose := rfl

/-- The vertex `h.root` is a root node of `D`. -/
theorem isRootNode_root (h : IsTreeChildDAG D n k leaf) : IsRootNode D h.root :=
  h.existsUnique_root.choose_spec.1

/-- Any root node of `D` equals `h.root`. -/
theorem eq_root_of_isRootNode (h : IsTreeChildDAG D n k leaf) {v : V} (hv : IsRootNode D v) :
    v = h.root :=
  h.existsUnique_root.choose_spec.2 v hv

/-- A vertex of `D` is a root node if and only if it equals `h.root`. -/
theorem isRootNode_iff_eq_root (h : IsTreeChildDAG D n k leaf) {v : V} :
    IsRootNode D v ↔ v = h.root :=
  ⟨h.eq_root_of_isRootNode, fun hv ↦ hv ▸ h.isRootNode_root⟩

/-- The set of root nodes of `D` is the singleton `{h.root}`. -/
theorem setOf_isRootNode_eq (h : IsTreeChildDAG D n k leaf) :
    {v : V | IsRootNode D v} = {h.root} := by
  ext v; exact h.isRootNode_iff_eq_root

/-- A tree-child DAG has exactly `1` root node. -/
theorem ncard_isRootNode (h : IsTreeChildDAG D n k leaf) :
    {v : V | IsRootNode D v}.ncard = 1 := by
  rw [h.setOf_isRootNode_eq, Set.ncard_singleton]

/-- In a tree-child DAG, a vertex has indegree `0` if and only if it is the root `h.root`. -/
theorem inDegree_eq_zero_iff_eq_root (h : IsTreeChildDAG D n k leaf) {v : V} :
    D.inDegree v = 0 ↔ v = h.root := by
  refine ⟨fun hin ↦ h.eq_root_of_isRootNode ?_, fun hv ↦ hv ▸ h.isRootNode_root.1⟩
  rcases h.node_category v with hroot | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hroot
  all_goals omega

/-- In a tree-child DAG, a vertex is a source if and only if it is the root `h.root`. -/
theorem isSource_iff_eq_root (h : IsTreeChildDAG D n k leaf) {v : V} :
    D.IsSource v ↔ v = h.root :=
  isSource_iff_inDegree_eq_zero.trans h.inDegree_eq_zero_iff_eq_root

/-- In a tree-child DAG, a vertex has outdegree `0` if and only if it is a leaf node. -/
theorem outDegree_eq_zero_iff_isLeafNode (h : IsTreeChildDAG D n k leaf) {v : V} :
    D.outDegree v = 0 ↔ IsLeafNode D v := by
  refine ⟨fun hout ↦ ?_, fun hleaf ↦ hleaf.2⟩
  rcases h.node_category v with ⟨_, h2⟩ | hleaf | ⟨_, h2⟩ | ⟨_, h2⟩
  · omega
  · exact hleaf
  · omega
  · omega

/-- In a tree-child DAG, a vertex is a sink if and only if it is a leaf node. -/
theorem isSink_iff_isLeafNode (h : IsTreeChildDAG D n k leaf) {v : V} :
    D.IsSink v ↔ IsLeafNode D v :=
  isSink_iff_outDegree_eq_zero.trans h.outDegree_eq_zero_iff_isLeafNode

/-- Every non-reticulation node in a tree-child DAG has indegree at most `1`. -/
theorem inDegree_le_one_of_not_isReticulationNode (h : IsTreeChildDAG D n k leaf) {v : V}
    (hv : ¬ IsReticulationNode D v) : D.inDegree v ≤ 1 := by
  rcases h.node_category v with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | hret
  · omega
  · omega
  · omega
  · exact (hv hret).elim

/-- Any non-reticulation node in a tree-child DAG has at most one parent (in-neighbor). -/
theorem eq_of_adj_of_not_isReticulationNode (h : IsTreeChildDAG D n k leaf) {u₁ u₂ w : V}
    (hw : ¬ IsReticulationNode D w) (h₁ : D.Adj u₁ w) (h₂ : D.Adj u₂ w) : u₁ = u₂ :=
  eq_of_inDegree_le_one (h.inDegree_le_one_of_not_isReticulationNode hw) h₁ h₂

/-- Every vertex in a tree-child DAG is reachable from the unique root `h.root`. -/
theorem reflTransGen_root (h : IsTreeChildDAG D n k leaf) (v : V) :
    ReflTransGen D.Adj h.root v := by
  obtain ⟨r, hr, hrv⟩ := h.isAcyclic.exists_isSource_reflTransGen v
  rwa [h.isSource_iff_eq_root.mp hr] at hrv

/-- Every tree-child DAG has at least one leaf (`1 ≤ n`). -/
theorem one_le_leaves (h : IsTreeChildDAG D n k leaf) : 1 ≤ n := by
  obtain ⟨l, hl, -⟩ := h.isAcyclic.exists_isSink_reflTransGen h.root
  have hleaf : l ∈ Set.range leaf := by
    rw [h.range_leaf]; exact h.isSink_iff_isLeafNode.mp hl
  obtain ⟨x, -⟩ := hleaf
  exact (Finset.mem_Icc.mp x.2).1.trans (Finset.mem_Icc.mp x.2).2

/-- A tree-child DAG with `n` leaves has `{v : V | IsLeafNode D v}.ncard = n`. -/
theorem ncard_isLeafNode (h : IsTreeChildDAG D n k leaf) :
    {v : V | IsLeafNode D v}.ncard = n := by
  have h1 : 1 ≤ n := h.one_le_leaves
  rw [← h.range_leaf, Set.ncard_range_of_injective leaf.injective, Nat.card_eq_fintype_card,
    Fintype.card_coe, Nat.card_Icc]
  omega

private lemma sum_ite_eq_ncard (P : V → Prop) [DecidablePred P] :
    (∑ v : V, if P v then 1 else 0) = {v : V | P v}.ncard := by
  rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
  congr 1; ext v; simp

private lemma node_category_pointwise (h : IsTreeChildDAG D n k leaf)
    [DecidablePred (IsRootNode D)] [DecidablePred (IsLeafNode D)]
    [DecidablePred (IsTreeNode D)] [DecidablePred (IsReticulationNode D)] (v : V) :
    ((if IsRootNode D v then 1 else 0) + (if IsLeafNode D v then 1 else 0) +
        (if IsTreeNode D v then 1 else 0) + (if IsReticulationNode D v then 1 else 0) = 1) ∧
      (D.inDegree v = (if IsLeafNode D v then 1 else 0) + (if IsTreeNode D v then 1 else 0) +
        2 * (if IsReticulationNode D v then 1 else 0)) ∧
      (D.outDegree v = (if IsRootNode D v then 1 else 0) + 2 * (if IsTreeNode D v then 1 else 0) +
        (if IsReticulationNode D v then 1 else 0)) := by
  simp only [isRootNode_iff, isLeafNode_iff, isTreeNode_iff, isReticulationNode_iff]
  rcases h.node_category v with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private lemma sum_degrees_and_card (h : IsTreeChildDAG D n k leaf) :
    Fintype.card V = 1 + n + {v : V | IsTreeNode D v}.ncard + k ∧
      (∑ v : V, D.inDegree v) = n + {v : V | IsTreeNode D v}.ncard + 2 * k ∧
      (∑ v : V, D.outDegree v) = 1 + 2 * {v : V | IsTreeNode D v}.ncard + k := by
  classical
  have h1 : (∑ v : V, 1) = (∑ v : V, ((if IsRootNode D v then 1 else 0) +
      (if IsLeafNode D v then 1 else 0) + (if IsTreeNode D v then 1 else 0) +
      (if IsReticulationNode D v then 1 else 0))) :=
    Finset.sum_congr rfl fun v _ ↦ (h.node_category_pointwise v).1.symm
  have h2 : (∑ v : V, D.inDegree v) = (∑ v : V, ((if IsLeafNode D v then 1 else 0) +
      (if IsTreeNode D v then 1 else 0) + 2 * (if IsReticulationNode D v then 1 else 0))) :=
    Finset.sum_congr rfl fun v _ ↦ (h.node_category_pointwise v).2.1
  have h3 : (∑ v : V, D.outDegree v) = (∑ v : V, ((if IsRootNode D v then 1 else 0) +
      2 * (if IsTreeNode D v then 1 else 0) + (if IsReticulationNode D v then 1 else 0))) :=
    Finset.sum_congr rfl fun v _ ↦ (h.node_category_pointwise v).2.2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, sum_ite_eq_ncard, h.ncard_isRootNode, h.ncard_isLeafNode,
    h.ncard_isReticulationNode] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A tree-child DAG with `n` leaves and `k` reticulation nodes has exactly `n + k - 1` tree
nodes. -/
theorem ncard_isTreeNode (h : IsTreeChildDAG D n k leaf) :
    {v : V | IsTreeNode D v}.ncard = n + k - 1 := by
  obtain ⟨-, hin, hout⟩ := h.sum_degrees_and_card
  have hbal := D.sum_outDegree_eq_sum_inDegree
  omega

/-- A tree-child DAG with `n` leaves and `k` reticulation nodes has `2 * n + 2 * k` vertices. -/
theorem card_verts (h : IsTreeChildDAG D n k leaf) :
    Fintype.card V = 2 * n + 2 * k := by
  obtain ⟨hcard, -, -⟩ := h.sum_degrees_and_card
  have htree := h.ncard_isTreeNode
  have h1 := h.one_le_leaves
  omega

/-- A tree-child DAG with `n` leaves and `k` reticulation nodes has `2 * n + 3 * k - 1` directed
arcs. -/
theorem arcCount_eq (h : IsTreeChildDAG D n k leaf) :
    D.arcCount = 2 * n + 3 * k - 1 := by
  rw [← D.sum_inDegree_eq_arcCount, h.sum_degrees_and_card.2.1, h.ncard_isTreeNode]
  have h1 := h.one_le_leaves
  omega

/-- In any tree-child DAG with `n` leaves and `k` reticulation nodes, `k + 1 ≤ n`. -/
theorem reticulations_add_one_le (h : IsTreeChildDAG D n k leaf) : k + 1 ≤ n := by
  classical
  let A : Set V := {v : V | ¬ IsLeafNode D v}
  let B : Set V := {w : V | ¬ IsRootNode D w ∧ ¬ IsReticulationNode D w}
  let f : V → V := fun v ↦ if hv : ¬ IsLeafNode D v then (h.treeChild hv).choose else v
  have hf_maps : Set.MapsTo f A B := by
    intro v hv
    have hspec := (h.treeChild hv).choose_spec
    have hw : f v = (h.treeChild hv).choose := dite_eq_left hv
    rw [hw]
    refine ⟨fun hroot ↦ ?_, hspec.2⟩
    exact hroot.isSource v hspec.1
  have hf_inj : Set.InjOn f A := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h₁ := (h.treeChild hv₁).choose_spec
    have h₂ := (h.treeChild hv₂).choose_spec
    have hw₁ : f v₁ = (h.treeChild hv₁).choose := dite_eq_left hv₁
    have hw₂ : f v₂ = (h.treeChild hv₂).choose := dite_eq_left hv₂
    have hweq : (h.treeChild hv₁).choose = (h.treeChild hv₂).choose := by
      rw [← hw₁, ← hw₂, heq]
    exact h.eq_of_adj_of_not_isReticulationNode h₁.2 h₁.1 (hweq ▸ h₂.1)
  have hle : A.ncard ≤ B.ncard :=
    Set.ncard_le_ncard_of_injOn f hf_maps hf_inj (Set.toFinite B)
  have hA : A.ncard + {v : V | IsLeafNode D v}.ncard = Fintype.card V := by
    change {v : V | IsLeafNode D v}ᶜ.ncard + {v : V | IsLeafNode D v}.ncard = Fintype.card V
    rw [Set.ncard_compl_add_ncard, Nat.card_eq_fintype_card]
  have hB : B.ncard + {w : V | IsRootNode D w ∨ IsReticulationNode D w}.ncard =
      Fintype.card V := by
    have hBcompl : B = {w : V | IsRootNode D w ∨ IsReticulationNode D w}ᶜ := by
      ext w; simp [B, not_or]
    rw [hBcompl, Set.ncard_compl_add_ncard, Nat.card_eq_fintype_card]
  have hdisj : Disjoint {w : V | IsRootNode D w} {w : V | IsReticulationNode D w} := by
    rw [Set.disjoint_iff]
    rintro w ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega
  have hroot_ret : {w : V | IsRootNode D w ∨ IsReticulationNode D w}.ncard = 1 + k := by
    change ({w : V | IsRootNode D w} ∪ {w : V | IsReticulationNode D w}).ncard = 1 + k
    rw [Set.ncard_union_eq hdisj, h.ncard_isRootNode, h.ncard_isReticulationNode]
  rw [h.ncard_isLeafNode, h.card_verts] at hA
  rw [hroot_ret, h.card_verts] at hB
  omega

/-- In any tree-child DAG with `n` leaves and `k` reticulation nodes, `k ≤ n - 1`. -/
theorem reticulations_le (h : IsTreeChildDAG D n k leaf) : k ≤ n - 1 := by
  have := h.reticulations_add_one_le; omega

/-- When `k = 0`, a tree-child DAG has no reticulation nodes. -/
theorem not_isReticulationNode_of_zero (h : IsTreeChildDAG D n 0 leaf) (v : V) :
    ¬ IsReticulationNode D v := by
  have hempty : {w : V | IsReticulationNode D w} = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp h.ncard_isReticulationNode
  intro hv
  have : v ∈ (∅ : Set V) := hempty ▸ hv
  exact this

/-- When `k = 0`, every tree-child DAG is an out-forest (a phylogenetic tree). -/
theorem isOutForest_of_zero (h : IsTreeChildDAG D n 0 leaf) : D.IsOutForest :=
  isOutForest_iff_isAcyclic_and_inDegree_le_one.mpr
    ⟨h.isAcyclic, fun v ↦ h.inDegree_le_one_of_not_isReticulationNode
      (h.not_isReticulationNode_of_zero v)⟩

/-- Any automorphism of a tree-child DAG that fixes every labeled leaf is the identity. -/
theorem iso_eq_refl_of_fix_leaves (h : IsTreeChildDAG D n k leaf) (α : D.Iso D)
    (hleaf : ∀ x : Finset.Icc 1 n, α (leaf x) = leaf x) : α = RelIso.refl D.Adj := by
  have hfix_leaf : ∀ v : V, IsLeafNode D v → α v = v := by
    intro v hv
    have hv' : v ∈ Set.range leaf := by rwa [h.range_leaf]
    obtain ⟨x, rfl⟩ := hv'
    exact hleaf x
  ext v
  by_contra hne
  let S : Set V := {u : V | α u ≠ u}
  have hS : Nonempty S := ⟨⟨v, hne⟩⟩
  obtain ⟨u, hu⟩ := (h.isAcyclic.induce S).exists_isSink
  have hu_not_leaf : ¬ IsLeafNode D u.1 := fun hl ↦ u.2 (hfix_leaf u.1 hl)
  obtain ⟨w, huw, hw_not_ret⟩ := h.treeChild hu_not_leaf
  have hαw : α w = w := by
    by_contra hwne
    exact hu ⟨w, hwne⟩ (induce_adj.mpr huw)
  have hαuw : D.Adj (α u.1) w := by
    have hadj : D.Adj (α u.1) (α w) := α.map_rel_iff.mpr huw
    rwa [hαw] at hadj
  exact u.2 (h.eq_of_adj_of_not_isReticulationNode hw_not_ret hαuw huw)

/-- **Leaf-rigidity of tree-child DAG isomorphisms**: any two digraph isomorphisms between
tree-child DAGs that agree on the labeled leaves are equal. -/
theorem iso_ext {D₂ : Digraph W} {leaf₂ : Finset.Icc 1 n ↪ W}
    (h₁ : IsTreeChildDAG D n k leaf) (φ ψ : D.Iso D₂)
    (hφ : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x)
    (hψ : ∀ x : Finset.Icc 1 n, ψ (leaf x) = leaf₂ x) : φ = ψ := by
  have hrefl : φ.trans ψ.symm = RelIso.refl D.Adj := by
    refine h₁.iso_eq_refl_of_fix_leaves (φ.trans ψ.symm) fun x ↦ ?_
    change ψ.symm (φ (leaf x)) = leaf x
    rw [hφ x, ← hψ x, RelIso.symm_apply_apply]
  ext v
  have hv : ψ.symm (φ v) = v := congrArg (fun α : D.Iso D ↦ α v) hrefl
  simpa using congrArg ψ hv

/-- A digraph isomorphism that maps `leaf₁` to `leaf₂` preserves `IsTreeChildDAG`. -/
theorem of_iso [Fintype W] {D₂ : Digraph W} {leaf₂ : Finset.Icc 1 n ↪ W}
    (h₁ : IsTreeChildDAG D n k leaf) (φ : D.Iso D₂)
    (hleaf : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x) :
    IsTreeChildDAG D₂ n k leaf₂ := by
  refine ⟨φ.isAcyclic_iff.mp h₁.isAcyclic, fun w ↦ ?_, ?_, ?_, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    rcases h₁.node_category v with hroot | hleaf' | htree | hret
    · exact .inl ((Iso.isRootNode_iff φ).mpr hroot)
    · exact .inr (.inl ((Iso.isLeafNode_iff φ).mpr hleaf'))
    · exact .inr (.inr (.inl ((Iso.isTreeNode_iff φ).mpr htree)))
    · exact .inr (.inr (.inr ((Iso.isReticulationNode_iff φ).mpr hret)))
  · refine ⟨φ h₁.root, (Iso.isRootNode_iff φ).mpr h₁.isRootNode_root, fun w hw ↦ ?_⟩
    obtain ⟨v, rfl⟩ := φ.surjective w
    exact congrArg φ (h₁.eq_root_of_isRootNode ((Iso.isRootNode_iff φ).mp hw))
  · rw [← Iso.image_setOf_isLeafNode φ, ← h₁.range_leaf]
    ext w
    simp only [Set.mem_range, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩; exact ⟨leaf x, ⟨x, rfl⟩, hleaf x⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (hleaf x).symm⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    have hv : ¬ IsLeafNode D v := fun hl ↦ hw ((Iso.isLeafNode_iff φ).mpr hl)
    obtain ⟨u, hvu, hu⟩ := h₁.treeChild hv
    exact ⟨φ u, φ.map_rel_iff.mpr hvu, fun hret ↦ hu ((Iso.isReticulationNode_iff φ).mp hret)⟩
  · rw [Iso.ncard_isReticulationNode_eq φ, h₁.ncard_isReticulationNode]

end IsTreeChildDAG

/-- When `k = 0`, a finite digraph is a one-component tree-child DAG if and only if it is a
tree-child DAG. -/
@[simp] theorem isOneComponentTreeChildDAG_zero_iff {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} :
    IsOneComponentTreeChildDAG D n 0 leaf ↔ IsTreeChildDAG D n 0 leaf :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v _ hv ↦ (h.not_isReticulationNode_of_zero v hv).elim⟩⟩

namespace IsOneComponentTreeChildDAG
variable {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V}

/-- Every one-component tree-child DAG is a tree-child DAG. -/
theorem isTreeChildDAG (h : IsOneComponentTreeChildDAG D n k leaf) :
    IsTreeChildDAG D n k leaf := h.1

/-- In a one-component tree-child DAG, every child of a reticulation node is a leaf node. -/
theorem isLeafNode_of_isReticulationNode_of_adj (h : IsOneComponentTreeChildDAG D n k leaf)
    {v w : V} (hv : IsReticulationNode D v) (hvw : D.Adj v w) : IsLeafNode D w :=
  h.2 v w hv hvw

/-- In a one-component tree-child DAG, every reticulation node has a unique child, and that child
is a leaf node. -/
theorem existsUnique_leaf_of_isReticulationNode (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : V} (hv : IsReticulationNode D v) :
    ∃! w : V, D.Adj v w ∧ IsLeafNode D w := by
  obtain ⟨w, hvw, hw_uniq⟩ := hv.existsUnique_out_adj
  exact ⟨w, ⟨hvw, h.isLeafNode_of_isReticulationNode_of_adj hv hvw⟩, fun w' hw' ↦ hw_uniq w' hw'.1⟩

/-- In a one-component tree-child DAG, every parent (in-neighbor) of a reticulation node is a tree
node. -/
theorem isTreeNode_of_adj_isReticulationNode (h : IsOneComponentTreeChildDAG D n k leaf)
    {u v : V} (hv : IsReticulationNode D v) (huv : D.Adj u v) : IsTreeNode D u := by
  rcases h.1.node_category u with hroot | hleaf | htree | hret
  · obtain ⟨w, huw, hw⟩ :=
      exists_adj_not_isReticulationNode_of_isRootNode h.1.isAcyclic h.1.node_category
        h.1.existsUnique_root hroot
    have hvw : v = w := eq_of_outDegree_le_one (by rw [hroot.2]) huv huw
    exact (hw (hvw ▸ hv)).elim
  · exact (hleaf.isSink v huv).elim
  · exact htree
  · have hleaf : IsLeafNode D v := h.isLeafNode_of_isReticulationNode_of_adj hret huv
    have := hv.1; have := hleaf.1; omega

/-- In a one-component tree-child DAG, no vertex is adjacent to two distinct reticulation nodes:
every tree node has outdegree `2` and at least one non-reticulation child, hence at most one
reticulation child. -/
theorem adj_isReticulationNode_unique (h : IsOneComponentTreeChildDAG D n k leaf)
    {u v₁ v₂ : V} (hv₁ : IsReticulationNode D v₁) (hv₂ : IsReticulationNode D v₂)
    (h₁ : D.Adj u v₁) (h₂ : D.Adj u v₂) : v₁ = v₂ := by
  have htree : IsTreeNode D u := h.isTreeNode_of_adj_isReticulationNode hv₁ h₁
  have hnot_leaf : ¬ IsLeafNode D u := by
    rintro ⟨_, hout⟩; have := htree.2; omega
  obtain ⟨w, huw, hw_not_ret⟩ := h.1.treeChild hnot_leaf
  have hv₁w : v₁ ≠ w := fun heq ↦ hw_not_ret (heq ▸ hv₁)
  have hv₂w : v₂ ≠ w := fun heq ↦ hw_not_ret (heq ▸ hv₂)
  have hsub : ({v₁, w} : Set V) ⊆ D.outNeighborSet u := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact h₁
    · rw [Set.mem_singleton_iff.mp hx']; exact huw
  have hcard : ({v₁, w} : Set V).ncard = (D.outNeighborSet u).ncard := by
    rw [Set.ncard_pair hv₁w, ← outDegree_def, htree.2]
  have heq : ({v₁, w} : Set V) = D.outNeighborSet u :=
    Set.eq_of_subset_of_ncard_le hsub hcard.ge (Set.toFinite _)
  have hv₂_mem : v₂ ∈ ({v₁, w} : Set V) := heq.symm ▸ h₂
  rcases Set.mem_insert_iff.mp hv₂_mem with rfl | hv₂w'
  · rfl
  · exact (hv₂w (Set.mem_singleton_iff.mp hv₂w')).elim

/-- In a one-component tree-child DAG with `k` reticulation nodes, the set of vertices that are
parents of some reticulation node consists of `2 * k` distinct tree nodes. -/
theorem ncard_reticulationParents (h : IsOneComponentTreeChildDAG D n k leaf) :
    {u : V | ∃ v : V, IsReticulationNode D v ∧ D.Adj u v}.ncard = 2 * k := by
  classical
  have : DecidableRel D.Adj := Classical.decRel D.Adj
  let P : Finset V := Finset.univ.filter fun u ↦ ∃ v : V, IsReticulationNode D v ∧ D.Adj u v
  let R : Finset V := Finset.univ.filter fun v ↦ IsReticulationNode D v
  have hP : (P : Set V) = {u : V | ∃ v : V, IsReticulationNode D v ∧ D.Adj u v} := by
    ext u; simp [P]
  have hR_card : R.card = k := by
    rw [← Set.ncard_coe_finset, ← h.1.ncard_isReticulationNode]
    congr 1; ext v; simp [R]
  rw [← hP, Set.ncard_coe_finset]
  have hpart : P.card = ∑ v ∈ R, (Finset.univ.filter fun u ↦ D.Adj u v).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [P, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    · intro v₁ hv₁ v₂ hv₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      have hv₁' : IsReticulationNode D v₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
      have hv₂' : IsReticulationNode D v₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
      have hadj₁ : D.Adj u v₁ := (Finset.mem_filter.mp hu₁).2
      have hadj₂ : D.Adj u v₂ := (Finset.mem_filter.mp hu₂).2
      exact hne (h.adj_isReticulationNode_unique hv₁' hv₂' hadj₁ hadj₂)
  have hsum : (∑ v ∈ R, (Finset.univ.filter fun u ↦ D.Adj u v).card) = ∑ _v ∈ R, 2 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' : IsReticulationNode D v := (Finset.mem_filter.mp hv).2
    rw [← inDegree_eq_card_filter, hv'.1]
  rw [hpart, hsum, Finset.sum_const, smul_eq_mul, hR_card, mul_comm]

/-- A digraph isomorphism that maps `leaf₁` to `leaf₂` preserves `IsOneComponentTreeChildDAG`. -/
theorem of_iso [Fintype W] {D₂ : Digraph W} {leaf₂ : Finset.Icc 1 n ↪ W}
    (h₁ : IsOneComponentTreeChildDAG D n k leaf) (φ : D.Iso D₂)
    (hleaf : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x) :
    IsOneComponentTreeChildDAG D₂ n k leaf₂ := by
  refine ⟨h₁.1.of_iso φ hleaf, fun x y hx hxy ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective x
  obtain ⟨v, rfl⟩ := φ.surjective y
  exact (Iso.isLeafNode_iff φ).mpr
    (h₁.2 u v ((Iso.isReticulationNode_iff φ).mp hx) (φ.map_rel_iff.mp hxy))

end IsOneComponentTreeChildDAG

end TreeChildDAG

section TransportAndFintype
variable {V : Type*}

/-- Canonical equivalence between `Digraph V` and binary relations `V → V → Prop`. -/
def equivRel (V : Type*) : Digraph V ≃ (V → V → Prop) where
  toFun D := D.Adj
  invFun R := ⟨R⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `Digraph V` for any finite vertex type `V`, scoped to
`Papers.arxiv_2110_03842`. -/
noncomputable scoped instance instFintype [Fintype V] :
    Fintype (Digraph V) := by
  classical
  exact Fintype.ofEquiv (V → V → Prop) (equivRel V).symm

end TransportAndFintype


/-! ### Section 4: Isomorphism-Class Types of Tree-Child and One-Component Tree-Child Networks -/

section NetworkTypes

/-- Concrete vertex-labeled tree-child DAGs with `n` leaves and `k` reticulation nodes on the
canonical vertex type `Fin (2 * n + 2 * k)`. -/
abbrev LabeledTreeChildDAG (n k : ℕ) : Type :=
  {p : Digraph (Fin (2 * n + 2 * k)) × (Finset.Icc 1 n ↪ Fin (2 * n + 2 * k)) //
    IsTreeChildDAG p.1 n k p.2}

namespace LabeledTreeChildDAG

/-- Two labeled tree-child DAGs on `Fin (2 * n + 2 * k)` are related by `IsoRel` if there exists a
digraph isomorphism between them that preserves all labeled leaves. -/
def IsoRel {n k : ℕ} (A B : LabeledTreeChildDAG n k) : Prop :=
  ∃ φ : A.1.1.Iso B.1.1, ∀ x : Finset.Icc 1 n, φ (A.1.2 x) = B.1.2 x

/-- Definitional unfolding of `LabeledTreeChildDAG.IsoRel`. -/
lemma isoRel_def {n k : ℕ} (A B : LabeledTreeChildDAG n k) :
    IsoRel A B = (∃ φ : A.1.1.Iso B.1.1, ∀ x : Finset.Icc 1 n, φ (A.1.2 x) = B.1.2 x) := rfl

/-- Reflexivity of `LabeledTreeChildDAG.IsoRel`. -/
theorem isoRel_refl {n k : ℕ} (A : LabeledTreeChildDAG n k) : IsoRel A A :=
  ⟨RelIso.refl A.1.1.Adj, fun _ ↦ rfl⟩

/-- Symmetry of `LabeledTreeChildDAG.IsoRel`. -/
theorem isoRel_symm {n k : ℕ} {A B : LabeledTreeChildDAG n k} (h : IsoRel A B) : IsoRel B A := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun x ↦ ?_⟩
  rw [← hφ x, RelIso.symm_apply_apply]

/-- Transitivity of `LabeledTreeChildDAG.IsoRel`. -/
theorem isoRel_trans {n k : ℕ} {A B C : LabeledTreeChildDAG n k}
    (h₁ : IsoRel A B) (h₂ : IsoRel B C) : IsoRel A C := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  refine ⟨φ.trans ψ, fun x ↦ ?_⟩
  change ψ (φ (A.1.2 x)) = C.1.2 x
  rw [hφ x, hψ x]

/-- Setoid of leaf-preserving digraph isomorphisms on `LabeledTreeChildDAG n k`. -/
instance instSetoid (n k : ℕ) : Setoid (LabeledTreeChildDAG n k) where
  r := IsoRel
  iseqv := ⟨isoRel_refl, isoRel_symm, isoRel_trans⟩

/-- Characterization of equivalence in `LabeledTreeChildDAG.instSetoid`. -/
@[simp] theorem equiv_iff {n k : ℕ} {A B : LabeledTreeChildDAG n k} :
    A ≈ B ↔ ∃ φ : A.1.1.Iso B.1.1, ∀ x : Finset.Icc 1 n, φ (A.1.2 x) = B.1.2 x := .rfl

/-- Finite type instance on `LabeledTreeChildDAG n k`. -/
noncomputable instance instFintype (n k : ℕ) : Fintype (LabeledTreeChildDAG n k) := by
  classical
  exact Subtype.fintype _

end LabeledTreeChildDAG

/-- The set $\mathcal{TC}_{n,k}$ of tree-child networks with `n` leaves and `k` reticulation nodes,
defined as the quotient of tree-child DAGs by leaf-preserving digraph isomorphism. -/
def TreeChildNetwork (n k : ℕ) : Type :=
  Quotient (LabeledTreeChildDAG.instSetoid n k)

namespace TreeChildNetwork

/-- Finite type instance on `TreeChildNetwork n k` ($\mathcal{TC}_{n,k}$). -/
noncomputable instance instFintype (n k : ℕ) : Fintype (TreeChildNetwork n k) := by
  classical
  change Fintype (Quotient (LabeledTreeChildDAG.instSetoid n k))
  exact Quotient.fintype (LabeledTreeChildDAG.instSetoid n k)

/-- Universal constructor mapping any tree-child DAG `(D, leaf)` on any finite vertex type `V` to
its isomorphism class in `TreeChildNetwork n k`. -/
noncomputable def ofDAG {V : Type*} [Fintype V] {n k : ℕ} (D : Digraph V)
    (leaf : Finset.Icc 1 n ↪ V) (h : IsTreeChildDAG D n k leaf) : TreeChildNetwork n k :=
  let e : V ≃ Fin (2 * n + 2 * k) := Fintype.equivFinOfCardEq h.card_verts
  Quotient.mk (LabeledTreeChildDAG.instSetoid n k)
    ⟨(D.mapEquiv e, leaf.trans e.toEmbedding),
      h.of_iso (D.isoMapEquiv e) (fun _ ↦ rfl)⟩

/-- Two tree-child DAGs determine the same `TreeChildNetwork n k` if and only if there exists a
leaf-preserving digraph isomorphism between them. -/
theorem ofDAG_eq_iff {V W : Type*} [Fintype V] [Fintype W] {n k : ℕ}
    {D₁ : Digraph V} {leaf₁ : Finset.Icc 1 n ↪ V} (h₁ : IsTreeChildDAG D₁ n k leaf₁)
    {D₂ : Digraph W} {leaf₂ : Finset.Icc 1 n ↪ W} (h₂ : IsTreeChildDAG D₂ n k leaf₂) :
    ofDAG D₁ leaf₁ h₁ = ofDAG D₂ leaf₂ h₂ ↔
      ∃ φ : D₁.Iso D₂, ∀ x : Finset.Icc 1 n, φ (leaf₁ x) = leaf₂ x := by
  let e₁ : V ≃ Fin (2 * n + 2 * k) := Fintype.equivFinOfCardEq h₁.card_verts
  let e₂ : W ≃ Fin (2 * n + 2 * k) := Fintype.equivFinOfCardEq h₂.card_verts
  change Quotient.mk (LabeledTreeChildDAG.instSetoid n k) _ =
    Quotient.mk (LabeledTreeChildDAG.instSetoid n k) _ ↔ _
  rw [Quotient.eq]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · refine ⟨((D₁.isoMapEquiv e₁).trans ψ).trans (D₂.isoMapEquiv e₂).symm, fun x ↦ ?_⟩
    change e₂.symm (ψ (e₁ (leaf₁ x))) = leaf₂ x
    have hx : ψ (e₁ (leaf₁ x)) = e₂ (leaf₂ x) := hψ x
    rw [hx, Equiv.symm_apply_apply]
  · refine ⟨((D₁.isoMapEquiv e₁).symm.trans φ).trans (D₂.isoMapEquiv e₂), fun x ↦ ?_⟩
    change e₂ (φ (e₁.symm (e₁ (leaf₁ x)))) = e₂ (leaf₂ x)
    rw [Equiv.symm_apply_apply, hφ x]

/-- Every `N : TreeChildNetwork n k` has at least one leaf (`1 ≤ n`) and satisfies `k + 1 ≤ n`. -/
theorem bounds {n k : ℕ} (N : TreeChildNetwork n k) : 1 ≤ n ∧ k + 1 ≤ n :=
  Quotient.inductionOn N fun A ↦ ⟨A.2.one_le_leaves, A.2.reticulations_add_one_le⟩

end TreeChildNetwork

/-- Concrete vertex-labeled one-component tree-child DAGs with `n` leaves and `k` reticulation
nodes on the canonical vertex type `Fin (2 * n + 2 * k)`. -/
abbrev LabeledOneComponentTreeChildDAG (n k : ℕ) : Type :=
  {p : Digraph (Fin (2 * n + 2 * k)) × (Finset.Icc 1 n ↪ Fin (2 * n + 2 * k)) //
    IsOneComponentTreeChildDAG p.1 n k p.2}

namespace LabeledOneComponentTreeChildDAG

/-- Forget the one-component condition to obtain a `LabeledTreeChildDAG n k`. -/
def toLabeledTreeChildDAG {n k : ℕ} (A : LabeledOneComponentTreeChildDAG n k) :
    LabeledTreeChildDAG n k :=
  ⟨A.1, A.2.1⟩

/-- Two labeled one-component tree-child DAGs on `Fin (2 * n + 2 * k)` are related by `IsoRel` if
there exists a leaf-preserving digraph isomorphism between them. -/
def IsoRel {n k : ℕ} (A B : LabeledOneComponentTreeChildDAG n k) : Prop :=
  ∃ φ : A.1.1.Iso B.1.1, ∀ x : Finset.Icc 1 n, φ (A.1.2 x) = B.1.2 x

/-- Definitional unfolding of `LabeledOneComponentTreeChildDAG.IsoRel`. -/
lemma isoRel_def {n k : ℕ} (A B : LabeledOneComponentTreeChildDAG n k) :
    IsoRel A B = (∃ φ : A.1.1.Iso B.1.1, ∀ x : Finset.Icc 1 n, φ (A.1.2 x) = B.1.2 x) := rfl

/-- Setoid of leaf-preserving digraph isomorphisms on `LabeledOneComponentTreeChildDAG n k`. -/
instance instSetoid (n k : ℕ) : Setoid (LabeledOneComponentTreeChildDAG n k) where
  r := IsoRel
  iseqv :=
    ⟨fun A ↦ LabeledTreeChildDAG.isoRel_refl A.toLabeledTreeChildDAG,
      fun {A B} h ↦
        LabeledTreeChildDAG.isoRel_symm (A := A.toLabeledTreeChildDAG)
          (B := B.toLabeledTreeChildDAG) h,
      fun {A B C} h₁ h₂ ↦
        LabeledTreeChildDAG.isoRel_trans (A := A.toLabeledTreeChildDAG)
          (B := B.toLabeledTreeChildDAG) (C := C.toLabeledTreeChildDAG) h₁ h₂⟩

/-- Characterization of equivalence in `LabeledOneComponentTreeChildDAG.instSetoid`. -/
@[simp] theorem equiv_iff {n k : ℕ} {A B : LabeledOneComponentTreeChildDAG n k} :
    A ≈ B ↔ ∃ φ : A.1.1.Iso B.1.1, ∀ x : Finset.Icc 1 n, φ (A.1.2 x) = B.1.2 x := .rfl

/-- Finite type instance on `LabeledOneComponentTreeChildDAG n k`. -/
noncomputable instance instFintype (n k : ℕ) : Fintype (LabeledOneComponentTreeChildDAG n k) := by
  classical
  exact Subtype.fintype _

end LabeledOneComponentTreeChildDAG

/-- The set $\mathcal{OTC}_{n,k}$ of one-component tree-child networks with `n` leaves and `k`
reticulation nodes, defined as the quotient of one-component tree-child DAGs by leaf-preserving
digraph isomorphism. -/
def OneComponentTreeChildNetwork (n k : ℕ) : Type :=
  Quotient (LabeledOneComponentTreeChildDAG.instSetoid n k)

namespace OneComponentTreeChildNetwork

/-- Finite type instance on `OneComponentTreeChildNetwork n k` ($\mathcal{OTC}_{n,k}$). -/
noncomputable instance instFintype (n k : ℕ) : Fintype (OneComponentTreeChildNetwork n k) := by
  classical
  change Fintype (Quotient (LabeledOneComponentTreeChildDAG.instSetoid n k))
  exact Quotient.fintype (LabeledOneComponentTreeChildDAG.instSetoid n k)

/-- Universal constructor mapping any one-component tree-child DAG `(D, leaf)` on any finite vertex
type `V` to its isomorphism class in `OneComponentTreeChildNetwork n k`. -/
noncomputable def ofDAG {V : Type*} [Fintype V] {n k : ℕ} (D : Digraph V)
    (leaf : Finset.Icc 1 n ↪ V) (h : IsOneComponentTreeChildDAG D n k leaf) :
    OneComponentTreeChildNetwork n k :=
  let e : V ≃ Fin (2 * n + 2 * k) := Fintype.equivFinOfCardEq h.1.card_verts
  Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid n k)
    ⟨(D.mapEquiv e, leaf.trans e.toEmbedding),
      h.of_iso (D.isoMapEquiv e) (fun _ ↦ rfl)⟩

/-- Two one-component tree-child DAGs determine the same `OneComponentTreeChildNetwork n k` if and
only if there exists a leaf-preserving digraph isomorphism between them. -/
theorem ofDAG_eq_iff {V W : Type*} [Fintype V] [Fintype W] {n k : ℕ}
    {D₁ : Digraph V} {leaf₁ : Finset.Icc 1 n ↪ V}
    (h₁ : IsOneComponentTreeChildDAG D₁ n k leaf₁)
    {D₂ : Digraph W} {leaf₂ : Finset.Icc 1 n ↪ W}
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) :
    ofDAG D₁ leaf₁ h₁ = ofDAG D₂ leaf₂ h₂ ↔
      ∃ φ : D₁.Iso D₂, ∀ x : Finset.Icc 1 n, φ (leaf₁ x) = leaf₂ x := by
  let e₁ : V ≃ Fin (2 * n + 2 * k) := Fintype.equivFinOfCardEq h₁.1.card_verts
  let e₂ : W ≃ Fin (2 * n + 2 * k) := Fintype.equivFinOfCardEq h₂.1.card_verts
  change Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid n k) _ =
    Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid n k) _ ↔ _
  rw [Quotient.eq]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · refine ⟨((D₁.isoMapEquiv e₁).trans ψ).trans (D₂.isoMapEquiv e₂).symm, fun x ↦ ?_⟩
    change e₂.symm (ψ (e₁ (leaf₁ x))) = leaf₂ x
    have hx : ψ (e₁ (leaf₁ x)) = e₂ (leaf₂ x) := hψ x
    rw [hx, Equiv.symm_apply_apply]
  · refine ⟨((D₁.isoMapEquiv e₁).symm.trans φ).trans (D₂.isoMapEquiv e₂), fun x ↦ ?_⟩
    change e₂ (φ (e₁.symm (e₁ (leaf₁ x)))) = e₂ (leaf₂ x)
    rw [Equiv.symm_apply_apply, hφ x]

/-- Canonical embedding of `OneComponentTreeChildNetwork n k` ($\mathcal{OTC}_{n,k}$) into
`TreeChildNetwork n k` ($\mathcal{TC}_{n,k}$). -/
def toTreeChildNetwork {n k : ℕ} : OneComponentTreeChildNetwork n k ↪ TreeChildNetwork n k where
  toFun := Quotient.lift
    (fun A : LabeledOneComponentTreeChildDAG n k ↦
      Quotient.mk (LabeledTreeChildDAG.instSetoid n k) A.toLabeledTreeChildDAG)
    (fun _ _ h ↦ Quotient.sound h)
  inj' N₁ N₂ := Quotient.inductionOn₂ N₁ N₂ fun _ _ h ↦
    Quotient.sound
      (Quotient.exact (s := LabeledTreeChildDAG.instSetoid n k) h)

/-- Every `N : OneComponentTreeChildNetwork n k` has `1 ≤ n` and `k + 1 ≤ n`. -/
theorem bounds {n k : ℕ} (N : OneComponentTreeChildNetwork n k) : 1 ≤ n ∧ k + 1 ≤ n :=
  N.toTreeChildNetwork.bounds

/-- When `n = 0` or `n ≤ k`, `OneComponentTreeChildNetwork n k` is empty. -/
theorem isEmpty_of_le {n k : ℕ} (hk : n ≤ k) : IsEmpty (OneComponentTreeChildNetwork n k) :=
  ⟨fun N ↦ by have := (N.bounds).2; omega⟩

end OneComponentTreeChildNetwork

/-- When `k = 0`, one-component tree-child networks coincide with general tree-child networks
(phylogenetic trees): $\mathcal{OTC}_{n,0} \simeq \mathcal{TC}_{n,0}$. -/
def oneComponentTreeChildNetworkZeroEquiv (n : ℕ) :
    OneComponentTreeChildNetwork n 0 ≃ TreeChildNetwork n 0 where
  toFun := OneComponentTreeChildNetwork.toTreeChildNetwork
  invFun := Quotient.lift
    (fun A : LabeledTreeChildDAG n 0 ↦
      Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid n 0)
        ⟨A.1, isOneComponentTreeChildDAG_zero_iff.mpr A.2⟩)
    (fun _ _ h ↦ Quotient.sound h)
  left_inv N := Quotient.inductionOn N fun _ ↦ rfl
  right_inv N := Quotient.inductionOn N fun _ ↦ rfl

/-- The finite type of all one-component tree-child networks with `n` leaves across all valid
reticulation counts `0 ≤ k < n` ($\bigsqcup_{k=0}^{n-1} \mathcal{OTC}_{n,k}$), used as the sample
space for a uniformly chosen random one-component tree-child network with `n` leaves. -/
def OneComponentTreeChildNetworkWithLeaves (n : ℕ) : Type :=
  Σ k : Fin n, OneComponentTreeChildNetwork n k.1

namespace OneComponentTreeChildNetworkWithLeaves

/-- Finite type instance on `OneComponentTreeChildNetworkWithLeaves n`. -/
noncomputable instance instFintype (n : ℕ) :
    Fintype (OneComponentTreeChildNetworkWithLeaves n) := by
  classical
  change Fintype (Σ k : Fin n, OneComponentTreeChildNetwork n k.1)
  infer_instance

/-- The number of reticulation nodes $R_n(N)$ of a one-component tree-child network `N` with `n`
leaves. -/
def reticulationCount {n : ℕ} (N : OneComponentTreeChildNetworkWithLeaves n) : ℕ :=
  N.1.1

/-- Definitional unfolding of `OneComponentTreeChildNetworkWithLeaves.reticulationCount`. -/
lemma reticulationCount_def {n : ℕ} (N : OneComponentTreeChildNetworkWithLeaves n) :
    N.reticulationCount = N.1.1 := rfl

/-- The reticulation count of any one-component tree-child network with `n` leaves is strictly
less than `n`. -/
theorem reticulationCount_lt {n : ℕ} (N : OneComponentTreeChildNetworkWithLeaves n) :
    N.reticulationCount < n := N.1.2

/-- Construct an element of `OneComponentTreeChildNetworkWithLeaves n` from any unindexed
one-component tree-child DAG `(D, leaf)` with `n` leaves on any finite vertex type `V`. -/
noncomputable def ofUnindexedDAG {V : Type*} [Fintype V] {n : ℕ} (D : Digraph V)
    (leaf : Finset.Icc 1 n ↪ V) (h : IsUnindexedOneComponentTreeChildDAG D n leaf) :
    OneComponentTreeChildNetworkWithLeaves n :=
  let hOTC := h.isOneComponentTreeChildDAG
  ⟨⟨{v : V | IsReticulationNode D v}.ncard, hOTC.1.reticulations_add_one_le⟩,
    OneComponentTreeChildNetwork.ofDAG D leaf hOTC⟩

/-- The reticulation count of `ofUnindexedDAG D leaf h` is the number of reticulation nodes of
`D`. -/
@[simp] theorem reticulationCount_ofUnindexedDAG {V : Type*} [Fintype V] {n : ℕ} (D : Digraph V)
    (leaf : Finset.Icc 1 n ↪ V) (h : IsUnindexedOneComponentTreeChildDAG D n leaf) :
    (ofUnindexedDAG D leaf h).reticulationCount = {v : V | IsReticulationNode D v}.ncard := rfl

end OneComponentTreeChildNetworkWithLeaves

/-- Canonical equivalence between `OneComponentTreeChildNetworkWithLeaves n` and the dependent sum
`Σ k : Fin n, OneComponentTreeChildNetwork n k.1`. -/
def oneComponentTreeChildNetworkWithLeavesEquivSigma (n : ℕ) :
    OneComponentTreeChildNetworkWithLeaves n ≃ Σ k : Fin n, OneComponentTreeChildNetwork n k.1 :=
  Equiv.refl _

end NetworkTypes

end Papers.arxiv_2110_03842
