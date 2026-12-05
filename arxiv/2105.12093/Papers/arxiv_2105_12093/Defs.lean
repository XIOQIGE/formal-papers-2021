module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Dasgupta's Hierarchical Clustering Objective and Partition Trees

This module formalizes the foundational definitions from Sections 2, 3, and 4 of Høgemo,
Bergougnoux, Brandes, Paul, and Telle, *On Dasgupta's hierarchical clustering objective and its
relation to other graph parameters* (`arXiv:2105.12093`), under standard Lean axioms.

## Main definitions

* `EdgePartitionTree`, `eptMax`, `eptSum`: edge-partition trees `EPT(G)` and their maximum and
  total leaf edge-depth parameters `EPT-max` and `EPT-sum` (Section 2, Section 3).
* `VertexPartitionTree`, `vptMax`, `vptSum`, `vptSumForest`, `vptMaxForest`: vertex-partition
  trees `VPT(G)` and their maximum and total vertex-depth parameters `VPT-max` and `VPT-sum`,
  together with forest extensions for possibly disconnected graphs.
* `IsTriviallyPerfect`, `IsTriviallyPerfectCompletion`: trivially perfect graphs (comparability
  graphs of generating vertex-partition forests) and `k`-edge trivially perfect completions.
* `BinTree`, `BinTreeContext`, `BinTree.IsClusteringTree`, `cutEdgeCount`, `dcCost`, `dcValue`,
  `IsOptimalClusteringTree`, `IsMinimalCut`, `IsViableClusteringTree`: clustering trees,
  Dasgupta's objective `DC-value`, minimal cuts, and viable clustering trees.
* `treeLeaves`, `spineVertices`, `spineTree`, `spineLeafCount`, `IsStar`, `IsInternalEdge`,
  `IsPathGraph`, `IsCaterpillar`, `cutMaxCompSize`, `IsBalancedEdge`, `IsBalancedClusteringTree`:
  tree, spine-tree, caterpillar, star, and balanced-cut definitions for Section 4.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u v

@[instance_reducible]
private noncomputable def fintypeConnectedComponent {V : Type u} [Finite V]
    (G : SimpleGraph V) : Fintype G.ConnectedComponent := by
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  exact Fintype.ofFinite G.ConnectedComponent

private lemma connected_of_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected where
  preconnected x y := by
    obtain ⟨p⟩ := hG.preconnected (φ.symm x) (φ.symm y)
    exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply x) (φ.apply_symm_apply y)⟩
  nonempty := hG.nonempty.map φ

/-! ### Edge-Partition Trees (`EPT(G)`) -/
/-! ### Clustering Trees, Dasgupta's Objective (`DC-value`), and Viable Clustering Trees -/

/-- A full binary tree whose leaves are labeled by vertices of `V`. -/
inductive BinTree (V : Type u) : Type u
  | leaf (v : V) : BinTree V
  | node (left right : BinTree V) : BinTree V
  deriving DecidableEq

/-- A one-hole binary-tree context used to isolate and replace a subtree (e.g., for tree
rotations and subtree optimality). -/
inductive BinTreeContext (V : Type u) : Type u
  | hole : BinTreeContext V
  | left (ctx : BinTreeContext V) (right : BinTree V) : BinTreeContext V
  | right (left : BinTree V) (ctx : BinTreeContext V) : BinTreeContext V

namespace BinTree

/-- The list of leaf labels of a binary tree in left-to-right order. -/
@[expose] def leafList {V : Type u} : BinTree V → List V
  | .leaf v => [v]
  | .node l r => l.leafList ++ r.leafList

/-- The finite set `L(T)` of leaf labels of a binary tree. -/
noncomputable def leafSet {V : Type u} (T : BinTree V) : Finset V := by
  classical
  exact T.leafList.toFinset

/-- Membership in `T.leafSet` is membership in `T.leafList`. -/
@[simp] theorem mem_leafSet {V : Type u} {T : BinTree V} {v : V} :
    v ∈ T.leafSet ↔ v ∈ T.leafList := by
  classical
  simp [leafSet]

/-- The leaf set of a leaf is a singleton. -/
@[simp] theorem leafSet_leaf {V : Type u} (v : V) : (leaf v).leafSet = {v} := by
  classical
  simp [leafSet, leafList]

/-- The leaf set of an internal node is the union of its children's leaf sets. -/
@[simp] theorem leafSet_node {V : Type u} [DecidableEq V] (l r : BinTree V) :
    (node l r).leafSet = l.leafSet ∪ r.leafSet := by
  ext v
  simp [mem_leafSet, leafList]

/-- Membership in the leaf set of an internal node. -/
theorem mem_leafSet_node {V : Type u} {l r : BinTree V} {v : V} :
    v ∈ (node l r).leafSet ↔ v ∈ l.leafSet ∨ v ∈ r.leafSet := by
  simp [mem_leafSet, leafList]

/-- Every binary tree has a nonempty leaf list. -/
theorem leafList_ne_nil {V : Type u} (T : BinTree V) : T.leafList ≠ [] := by
  induction T with
  | leaf _ => simp [leafList]
  | node l _ ihl _ => simp [leafList, ihl]

/-- Every binary tree has a nonempty leaf set. -/
theorem leafSet_nonempty {V : Type u} (T : BinTree V) : T.leafSet.Nonempty := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil T.leafList T.leafList_ne_nil
  exact ⟨v, mem_leafSet.mpr hv⟩

/-- When `T.leafList` has no duplicates, `T.leafSet.card = T.leafList.length`. -/
theorem card_leafSet_of_nodup {V : Type u} {T : BinTree V} (h : T.leafList.Nodup) :
    T.leafSet.card = T.leafList.length := by
  classical
  exact List.toFinset_card_of_nodup h

/-- If `(node l r).leafList` has no duplicates, then `l` and `r` have disjoint leaf sets. -/
theorem disjoint_leafSet_of_nodup {V : Type u} {l r : BinTree V}
    (h : (node l r).leafList.Nodup) : Disjoint l.leafSet r.leafSet := by
  rw [Finset.disjoint_left]
  intro v hvl hvr
  rw [leafList, List.nodup_append] at h
  exact h.2.2 v (mem_leafSet.mp hvl) v (mem_leafSet.mp hvr) rfl

/-- A full binary tree `T` is a *clustering tree* of a finite vertex set `V` (Section 2) if its
leaves are in bijection with `V`. -/
def IsClusteringTree {V : Type u} [Fintype V] (T : BinTree V) : Prop :=
  T.leafList.Nodup ∧ T.leafSet = Finset.univ

/-- A clustering tree covers all vertices of `V`. -/
theorem IsClusteringTree.leafSet_eq_univ {V : Type u} [Fintype V] {T : BinTree V}
    (hT : T.IsClusteringTree) : T.leafSet = Finset.univ := hT.2

/-- Equation lemma for `BinTree.leafList` on a leaf. -/
@[simp] theorem leafList_leaf {V : Type u} (v : V) : (BinTree.leaf v).leafList = [v] := rfl

/-- Equation lemma for `BinTree.leafList` on an internal node. -/
@[simp] theorem leafList_node {V : Type u} (l r : BinTree V) :
    (BinTree.node l r).leafList = l.leafList ++ r.leafList := rfl

/-- Apply a function to every leaf label of a binary tree. -/
@[expose] def map {V : Type u} {W : Type v} (f : V → W) : BinTree V → BinTree W
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)

/-- Equation lemma for `BinTree.map` on a leaf. -/
@[simp] theorem map_leaf {V : Type u} {W : Type v} (f : V → W) (v : V) :
    (BinTree.leaf v).map f = .leaf (f v) := rfl

/-- Equation lemma for `BinTree.map` on an internal node. -/
@[simp] theorem map_node {V : Type u} {W : Type v} (f : V → W) (l r : BinTree V) :
    (BinTree.node l r).map f = .node (l.map f) (r.map f) := rfl

/-- Leaf list of a mapped binary tree. -/
@[simp] theorem leafList_map {V : Type u} {W : Type v} (f : V → W) (T : BinTree V) :
    (T.map f).leafList = T.leafList.map f := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr => simp [map, leafList, ihl, ihr]

/-- Leaf set of a mapped binary tree. -/
theorem leafSet_map {V : Type u} {W : Type v} [DecidableEq W] (f : V → W) (T : BinTree V) :
    (T.map f).leafSet = T.leafSet.image f := by
  ext w
  simp [mem_leafSet, leafList_map]

/-- Build a binary tree whose leaf list equals any nonempty list `l`. -/
@[expose] def ofNonemptyList {V : Type u} : (l : List V) → l ≠ [] → BinTree V
  | [v], _ => .leaf v
  | v :: u :: t, _ => .node (.leaf v) (ofNonemptyList (u :: t) (List.cons_ne_nil _ _))

/-- The leaf list of `ofNonemptyList l hl` is `l`. -/
theorem leafList_ofNonemptyList {V : Type u} (l : List V) (hl : l ≠ []) :
    (ofNonemptyList l hl).leafList = l := by
  match l with
  | [v] => rfl
  | v :: u :: t =>
    simp only [ofNonemptyList, leafList, List.singleton_append]
    rw [leafList_ofNonemptyList (u :: t) (List.cons_ne_nil _ _)]

/-- Every nonempty finite type admits a clustering tree. -/
theorem exists_isClusteringTree {V : Type u} [Fintype V] [Nonempty V] :
    ∃ T : BinTree V, T.IsClusteringTree := by
  let l := (Finset.univ : Finset V).toList
  have hl : l ≠ [] := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv : v ∈ l := Finset.mem_toList.mpr (Finset.mem_univ v)
    rw [h] at hv
    exact List.not_mem_nil hv
  refine ⟨ofNonemptyList l hl, ?_, ?_⟩
  · rw [leafList_ofNonemptyList]
    exact Finset.nodup_toList _
  · ext v
    simp only [mem_leafSet, leafList_ofNonemptyList, l, Finset.mem_toList, Finset.mem_univ]

/-- Restrict a binary tree to the leaves lying in a subset `S`, contracting degree-2 nodes
whose other branch contains no leaves in `S`. -/
noncomputable def restrict {V : Type u} (S : Finset V) : BinTree V → Option (BinTree V)
  | .leaf v => by
    classical
    exact if v ∈ S then some (.leaf v) else none
  | .node l r =>
    match restrict S l, restrict S r with
    | none, none => none
    | some tl, none => some tl
    | none, some tr => some tr
    | some tl, some tr => some (.node tl tr)

/-- The edge depth of a leaf in a binary tree (number of edges from the root to that leaf, or `0`
if not present). -/
noncomputable def depth {V : Type u} : BinTree V → V → ℕ
  | .leaf _, _ => 0
  | .node l r, v => by
    classical
    exact if v ∈ l.leafSet then 1 + l.depth v
      else if v ∈ r.leafSet then 1 + r.depth v
      else 0

end BinTree

namespace BinTreeContext

/-- Plug a subtree `t` into the hole of a context `C`. -/
@[expose] def plug {V : Type u} : BinTreeContext V → BinTree V → BinTree V
  | .hole, t => t
  | .left C r, t => .node (C.plug t) r
  | .right l C, t => .node l (C.plug t)

/-- Equation lemma for `BinTreeContext.plug` at the hole. -/
@[simp] theorem plug_hole {V : Type u} (t : BinTree V) : (BinTreeContext.hole).plug t = t := rfl

/-- Equation lemma for `BinTreeContext.plug` on a left branch. -/
@[simp] theorem plug_left {V : Type u} (C : BinTreeContext V) (r t : BinTree V) :
    (BinTreeContext.left C r).plug t = .node (C.plug t) r := rfl

/-- Equation lemma for `BinTreeContext.plug` on a right branch. -/
@[simp] theorem plug_right {V : Type u} (l : BinTree V) (C : BinTreeContext V) (t : BinTree V) :
    (BinTreeContext.right l C).plug t = .node l (C.plug t) := rfl

/-- Plugging a subtree with the same leaf set preserves the overall leaf set. -/
theorem leafSet_plug {V : Type u} (C : BinTreeContext V) {t₁ t₂ : BinTree V}
    (h : t₁.leafSet = t₂.leafSet) : (C.plug t₁).leafSet = (C.plug t₂).leafSet := by
  classical
  induction C with
  | hole => exact h
  | left C r ih => simp [plug, ih]
  | right l C ih => simp [plug, ih]

/-- Plugging a nodup subtree with the same leaf set preserves `IsClusteringTree`. -/
theorem isClusteringTree_plug {V : Type u} [Fintype V] (C : BinTreeContext V)
    {t₁ t₂ : BinTree V} (hset : t₁.leafSet = t₂.leafSet) (hnodup₂ : t₂.leafList.Nodup)
    (hT : (C.plug t₁).IsClusteringTree) : (C.plug t₂).IsClusteringTree := by
  have hmem : ∀ v, v ∈ t₁.leafList ↔ v ∈ t₂.leafList := fun v => by
    rw [← BinTree.mem_leafSet, hset, BinTree.mem_leafSet]
  have haux : ∀ (C : BinTreeContext V),
      ((C.plug t₁).leafList.Nodup → (C.plug t₂).leafList.Nodup) ∧
      (∀ v, v ∈ (C.plug t₁).leafList ↔ v ∈ (C.plug t₂).leafList) := by
    intro C'
    induction C' with
    | hole => exact ⟨fun _ => hnodup₂, hmem⟩
    | left C' r ih =>
      refine ⟨fun h => ?_, fun v => ?_⟩
      · rw [plug, BinTree.leafList, List.nodup_append] at h ⊢
        refine ⟨ih.1 h.1, h.2.1, fun a ha b hb => h.2.2 a ((ih.2 a).mpr ha) b hb⟩
      · simp only [plug, BinTree.leafList, List.mem_append, ih.2 v]
    | right l C' ih =>
      refine ⟨fun h => ?_, fun v => ?_⟩
      · rw [plug, BinTree.leafList, List.nodup_append] at h ⊢
        refine ⟨h.1, ih.1 h.2.1, fun a ha b hb => h.2.2 a ha b ((ih.2 b).mpr hb)⟩
      · simp only [plug, BinTree.leafList, List.mem_append, ih.2 v]
  exact ⟨(haux C).1 hT.1, by rw [← leafSet_plug C hset, hT.2]⟩

end BinTreeContext

/-- Number of edges `m(G[A, B])` between two vertex sets `A` and `B` (for disjoint `A, B`, this
equals the cardinality of `{e ∈ E(G) | e connects A and B}`). -/
noncomputable def cutEdgeCount {V : Type u} (G : SimpleGraph V) (A B : Finset V) : ℕ := by
  classical
  exact ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card

/-- `cutEdgeCount` is symmetric in `A` and `B`. -/
theorem cutEdgeCount_comm {V : Type u} (G : SimpleGraph V) (A B : Finset V) :
    cutEdgeCount G A B = cutEdgeCount G B A := by
  classical
  unfold cutEdgeCount
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩,
      rfl⟩

/-- `cutEdgeCount` is additive in the right argument on disjoint sets. -/
theorem cutEdgeCount_union_right {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (A B C : Finset V) (hBC : Disjoint B C) :
    cutEdgeCount G A (B ∪ C) = cutEdgeCount G A B + cutEdgeCount G A C := by
  classical
  unfold cutEdgeCount
  rw [Finset.product_union, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have hB : p.2 ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
  have hC : p.2 ∈ C := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
  exact Finset.disjoint_left.mp hBC hB hC

/-- `cutEdgeCount` is additive in the left argument on disjoint sets. -/
theorem cutEdgeCount_union_left {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (A B C : Finset V) (hAB : Disjoint A B) :
    cutEdgeCount G (A ∪ B) C = cutEdgeCount G A C + cutEdgeCount G B C := by
  rw [cutEdgeCount_comm, cutEdgeCount_union_right G C A B hAB, cutEdgeCount_comm,
    cutEdgeCount_comm G C B]

/-- `cutEdgeCount G A B = 0` iff no edge of `G` connects `A` and `B`. -/
theorem cutEdgeCount_eq_zero_iff {V : Type u} {G : SimpleGraph V} {A B : Finset V} :
    cutEdgeCount G A B = 0 ↔ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  unfold cutEdgeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h u hu v hv
    exact h (x := (u, v)) (Finset.mem_product.mpr ⟨hu, hv⟩)
  · intro h p hp
    rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    exact h p.1 hu p.2 hv

/-- `0 < cutEdgeCount G A B` iff some edge of `G` connects `A` and `B`. -/
theorem cutEdgeCount_pos_iff {V : Type u} {G : SimpleGraph V} {A B : Finset V} :
    0 < cutEdgeCount G A B ↔ ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cutEdgeCount_eq_zero_iff]
  push Not
  rfl

/-- Dasgupta's hierarchical clustering objective `DC-value(G, T)` (Section 2):
`∑_{x ∈ V(T) \ L(T)} m(G[a_x, b_x]) * n(G[x])`. -/
noncomputable def dcCost {V : Type u} (G : SimpleGraph V) : BinTree V → ℕ
  | .leaf _ => 0
  | .node l r => by
    classical
    exact cutEdgeCount G l.leafSet r.leafSet * (l.leafSet ∪ r.leafSet).card +
      dcCost G l + dcCost G r

/-- `dcCost` is preserved when plugging two subtrees with the same leaf set into a context. -/
theorem dcCost_plug_add {V : Type u} (G : SimpleGraph V) (C : BinTreeContext V)
    {t₁ t₂ : BinTree V} (h : t₁.leafSet = t₂.leafSet) :
    dcCost G (C.plug t₁) + dcCost G t₂ = dcCost G (C.plug t₂) + dcCost G t₁ := by
  classical
  induction C with
  | hole =>
    simp [BinTreeContext.plug]
    omega
  | left C r ih =>
    simp only [BinTreeContext.plug, dcCost]
    have hset : (C.plug t₁).leafSet = (C.plug t₂).leafSet := C.leafSet_plug h
    rw [hset]
    omega
  | right l C ih =>
    simp only [BinTreeContext.plug, dcCost]
    have hset : (C.plug t₁).leafSet = (C.plug t₂).leafSet := C.leafSet_plug h
    rw [hset]
    omega

/-- `dcCost` is preserved under graph isomorphism. -/
theorem dcCost_map_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (T : BinTree V) : dcCost H (T.map φ) = dcCost G T := by
  classical
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [BinTree.map, dcCost, ihl, ihr, BinTree.leafSet_map]
    have hcut : cutEdgeCount H (l.leafSet.image φ) (r.leafSet.image φ) =
        cutEdgeCount G l.leafSet r.leafSet := by
      unfold cutEdgeCount
      refine Finset.card_bij (fun p _ => (φ.symm p.1, φ.symm p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
        rcases hp.1.1 with ⟨a, ha, ha_eq⟩
        rcases hp.1.2 with ⟨b, hb, hb_eq⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← ha_eq, φ.symm_apply_apply]; exact ha
        · rw [← hb_eq, φ.symm_apply_apply]; exact hb
        · rw [← ha_eq, ← hb_eq, φ.symm_apply_apply, φ.symm_apply_apply]
          exact φ.map_rel_iff.mp (by rw [ha_eq, hb_eq]; exact hp.2)
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (φ.symm.injective (congrArg Prod.fst heq))
          (φ.symm.injective (congrArg Prod.snd heq))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(φ p.1, φ p.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, φ.map_rel_iff.mpr hp.2⟩
    have hcard : (l.leafSet.image φ ∪ r.leafSet.image φ).card = (l.leafSet ∪ r.leafSet).card := by
      rw [← Finset.image_union, Finset.card_image_of_injective _ φ.injective]
    rw [hcut, hcard]

/-- `DC-value(G)`: the minimum `DC-value(G, T)` over all clustering trees `T` of `G`
(Section 2). -/
noncomputable def dcValue {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ T : BinTree V, T.IsClusteringTree ∧ dcCost G T = k }

/-- A clustering tree `T` is *optimal* for `G` if `T` is a clustering tree of `G` attaining
`dcValue G`. -/
def IsOptimalClusteringTree {V : Type u} [Fintype V] (G : SimpleGraph V) (T : BinTree V) : Prop :=
  T.IsClusteringTree ∧ dcCost G T = dcValue G

/-- Every nonempty finite graph has an optimal clustering tree. -/
theorem exists_isOptimalClusteringTree {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ T : BinTree V, IsOptimalClusteringTree G T := by
  obtain ⟨T₀, hT₀⟩ := BinTree.exists_isClusteringTree (V := V)
  exact Nat.sInf_mem (s := { k : ℕ | ∃ T : BinTree V, T.IsClusteringTree ∧ dcCost G T = k })
    ⟨dcCost G T₀, T₀, hT₀, rfl⟩

/-- `dcValue G` is a lower bound on `dcCost G T` for every clustering tree `T` of `G`. -/
theorem dcValue_le {V : Type u} [Fintype V] {G : SimpleGraph V} {T : BinTree V}
    (hT : T.IsClusteringTree) : dcValue G ≤ dcCost G T :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- `dcValue` is invariant under graph isomorphism. -/
theorem dcValue_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : dcValue G = dcValue H := by
  unfold dcValue
  congr 1
  ext k
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map φ, ⟨?_, ?_⟩, dcCost_map_iso φ T⟩
    · rw [BinTree.leafList_map]
      exact hT.1.map φ.injective
    · ext w
      simp only [BinTree.mem_leafSet, BinTree.leafList_map, List.mem_map, Finset.mem_univ, iff_true]
      exact ⟨φ.symm w, BinTree.mem_leafSet.mp (hT.2 ▸ Finset.mem_univ (φ.symm w)),
        φ.apply_symm_apply w⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map φ.symm, ⟨?_, ?_⟩, dcCost_map_iso φ.symm T⟩
    · rw [BinTree.leafList_map]
      exact hT.1.map φ.symm.injective
    · ext v
      simp only [BinTree.mem_leafSet, BinTree.leafList_map, List.mem_map, Finset.mem_univ, iff_true]
      exact ⟨φ v, BinTree.mem_leafSet.mp (hT.2 ▸ Finset.mem_univ (φ v)), φ.symm_apply_apply v⟩

/-- An *inclusion-wise minimal cut* `F ⊆ E(G)` in a graph `G`: removing `F` leaves `G`
disconnected, and no proper subset of `F` has this property. -/
def IsMinimalCut {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  Minimal (fun S : Set (Sym2 V) => S ⊆ G.edgeSet ∧ ¬ (G.deleteEdges S).Connected) F

/-- The set of edges of the induced subgraph `G[A ∪ B]` crossing between `A` and `B`. -/
def inducedCutEdgeSet {V : Type u} (G : SimpleGraph V) (A B : Set V) :
    Set (Sym2 {v : V // v ∈ A ∪ B}) :=
  { e | e ∈ (G.induce (A ∪ B)).edgeSet ∧
    ∃ u v : {v : V // v ∈ A ∪ B}, e = s(u, v) ∧ u.1 ∈ A ∧ v.1 ∈ B }

/-- A clustering tree `T` is *viable* (Section 2) if for every internal node `x` with children
`a, b`, the cut `E(G[a, b])` is an inclusion-wise minimal cut in `G[x]`. -/
def IsViableClusteringTree {V : Type u} [Fintype V] (G : SimpleGraph V) (T : BinTree V) : Prop :=
  T.IsClusteringTree ∧
    ∀ (C : BinTreeContext V) (l r : BinTree V), C.plug (.node l r) = T →
      IsMinimalCut (G.induce ((l.leafSet : Set V) ∪ (r.leafSet : Set V)))
        (inducedCutEdgeSet G (l.leafSet : Set V) (r.leafSet : Set V))

/-! ### Trees, Spine-Trees, Stars, Caterpillars, and Balanced Cuts -/

/-- The set `L(G)` of leaves of a finite simple graph `G`: vertices of degree `1` (Section 2). -/
noncomputable def treeLeaves {V : Type u} [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.degree v = 1)

/-- The vertices of the spine-tree `G \ L(G)`: non-leaf vertices of `G`. -/
noncomputable def spineVertices {V : Type u} [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ \ treeLeaves G

/-- The *spine-tree* `G \ L(G)` induced by the internal vertices of `G` (Section 2). -/
noncomputable def spineTree {V : Type u} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph {v : V // v ∈ spineVertices G} :=
  G.induce (spineVertices G : Set V)

/-- `d_G = |L(G')|`: the number of leaves of the spine-tree `G'` of `G` (Section 4). -/
noncomputable def spineLeafCount {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (treeLeaves (spineTree G)).card

/-- A simple graph `G` is a *star* if it equals `SimpleGraph.starGraph c` for some center `c`. -/
def IsStar {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ c : V, G = SimpleGraph.starGraph c

/-- An edge `e ∈ E(G)` is an *internal edge* of `G` if both endpoints have degree at least `2`. -/
def IsInternalEdge {V : Type u} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : Prop := by
  classical
  exact e ∈ G.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ 2 ≤ G.degree u ∧ 2 ≤ G.degree v

/-- A finite simple graph is a *path graph* if it is isomorphic to `pathGraph |V|`. -/
def IsPathGraph {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))

/-- A *caterpillar* is a tree whose spine-tree is a path (Section 2). -/
def IsCaterpillar {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ IsPathGraph (spineTree G)

/-- The largest component cardinality after deleting edge `e` from `G`. -/
noncomputable def cutMaxCompSize {V : Type u} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : ℕ := by
  classical
  let _ := fintypeConnectedComponent (G.deleteEdges {e})
  exact Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent => Fintype.card C)

/-- An edge `e ∈ E(G)` of a tree `G` is *balanced* (Section 4) if it minimizes the size of the
largest connected component of `G - e` among all edges of `G`. -/
def IsBalancedEdge {V : Type u} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ f ∈ G.edgeSet, cutMaxCompSize G e ≤ cutMaxCompSize G f

/-- A *balanced clustering tree* `T̂` of a tree `G` (Section 4): at every internal node `x` with
children `l, r`, the cut `(L(l), L(r))` in `G[x]` is induced by a single balanced edge of `G[x]`. -/
def IsBalancedClusteringTree {V : Type u} [Fintype V] (G : SimpleGraph V) (T : BinTree V) : Prop :=
  T.IsClusteringTree ∧
    ∀ (C : BinTreeContext V) (l r : BinTree V), C.plug (.node l r) = T →
      let S : Set V := (l.leafSet : Set V) ∪ (r.leafSet : Set V)
      let H : SimpleGraph {v : V // v ∈ S} := G.induce S
      have : Fintype {v : V // v ∈ S} := by classical exact Fintype.ofFinite _
      ∃ e : Sym2 {v : V // v ∈ S}, IsBalancedEdge H e ∧
        inducedCutEdgeSet G (l.leafSet : Set V) (r.leafSet : Set V) = {e}

/-! ### Semantic API Lemmas -/

/-- Characterization of `BinTree.IsClusteringTree`. -/
theorem BinTree.isClusteringTree_iff {V : Type u} [Fintype V] {T : BinTree V} :
    T.IsClusteringTree ↔ T.leafList.Nodup ∧ ∀ v : V, v ∈ T.leafList := by
  simp only [BinTree.IsClusteringTree, Finset.eq_univ_iff_forall, BinTree.mem_leafSet]

/-- The leaf list of a clustering tree has no duplicates. -/
theorem BinTree.IsClusteringTree.nodup {V : Type u} [Fintype V] {T : BinTree V}
    (hT : T.IsClusteringTree) : T.leafList.Nodup := hT.1

/-- Every vertex belongs to the leaf list of a clustering tree. -/
theorem BinTree.IsClusteringTree.mem_leafList {V : Type u} [Fintype V] {T : BinTree V}
    (hT : T.IsClusteringTree) (v : V) : v ∈ T.leafList :=
  (BinTree.isClusteringTree_iff.mp hT).2 v

/-- Equation lemma for `BinTree.restrict` on a leaf. -/
theorem BinTree.restrict_leaf {V : Type u} [DecidableEq V] (S : Finset V) (v : V) :
    BinTree.restrict S (.leaf v) = if v ∈ S then some (.leaf v) else none := by
  classical
  simp only [BinTree.restrict]
  split_ifs <;> rfl

/-- Equation lemma for `BinTree.restrict` on an internal node. -/
theorem BinTree.restrict_node {V : Type u} (S : Finset V) (l r : BinTree V) :
    BinTree.restrict S (.node l r) =
      match BinTree.restrict S l, BinTree.restrict S r with
      | none, none => none
      | some tl, none => some tl
      | none, some tr => some tr
      | some tl, some tr => some (.node tl tr) := by rfl

/-- Equation lemma for `BinTree.depth` on a leaf. -/
@[simp] theorem BinTree.depth_leaf {V : Type u} (v w : V) :
    BinTree.depth (.leaf v) w = 0 := by rfl

/-- Equation lemma for `BinTree.depth` on an internal node. -/
theorem BinTree.depth_node {V : Type u} [DecidableEq V] (l r : BinTree V) (v : V) :
    BinTree.depth (.node l r) v =
      if v ∈ l.leafSet then 1 + l.depth v
      else if v ∈ r.leafSet then 1 + r.depth v
      else 0 := by
  classical
  simp only [BinTree.depth]
  split_ifs <;> rfl

/-- Formula for `cutEdgeCount` in terms of `Finset.filter`. -/
theorem cutEdgeCount_eq_card {V : Type u} {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset V) :
    cutEdgeCount G A B = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  unfold cutEdgeCount
  convert rfl

/-- Empty left set yields zero crossing edges. -/
@[simp] theorem cutEdgeCount_empty_left {V : Type u} (G : SimpleGraph V) (B : Finset V) :
    cutEdgeCount G ∅ B = 0 := by
  classical
  simp [cutEdgeCount]

/-- Empty right set yields zero crossing edges. -/
@[simp] theorem cutEdgeCount_empty_right {V : Type u} (G : SimpleGraph V) (A : Finset V) :
    cutEdgeCount G A ∅ = 0 := by
  classical
  simp [cutEdgeCount]

/-- Equation lemma for `dcCost` on a leaf. -/
@[simp] theorem dcCost_leaf {V : Type u} (G : SimpleGraph V) (v : V) :
    dcCost G (.leaf v) = 0 := by rfl

/-- Equation lemma for `dcCost` on an internal node. -/
theorem dcCost_node {V : Type u} [DecidableEq V] (G : SimpleGraph V) (l r : BinTree V) :
    dcCost G (.node l r) =
      cutEdgeCount G l.leafSet r.leafSet * (l.leafSet ∪ r.leafSet).card +
        dcCost G l + dcCost G r := by
  classical
  simp only [dcCost]
  congr 2
  congr 1
  congr 1
  ext x
  simp

/-- Characterization of `IsOptimalClusteringTree`. -/
theorem isOptimalClusteringTree_iff {V : Type u} [Fintype V] {G : SimpleGraph V} {T : BinTree V} :
    IsOptimalClusteringTree G T ↔ T.IsClusteringTree ∧ dcCost G T = dcValue G := by exact Iff.rfl

/-- An optimal clustering tree is a clustering tree. -/
theorem IsOptimalClusteringTree.isClusteringTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    {T : BinTree V} (h : IsOptimalClusteringTree G T) : T.IsClusteringTree := h.1

/-- An optimal clustering tree attains `dcValue G`. -/
theorem IsOptimalClusteringTree.dcCost_eq {V : Type u} [Fintype V] {G : SimpleGraph V}
    {T : BinTree V} (h : IsOptimalClusteringTree G T) : dcCost G T = dcValue G := h.2

/-- Characterization of `IsMinimalCut`. -/
theorem isMinimalCut_iff {V : Type u} {G : SimpleGraph V} {F : Set (Sym2 V)} :
    IsMinimalCut G F ↔
      Minimal (fun S : Set (Sym2 V) => S ⊆ G.edgeSet ∧ ¬ (G.deleteEdges S).Connected) F := by
  exact Iff.rfl

/-- Membership characterization for `inducedCutEdgeSet`. -/
theorem mem_inducedCutEdgeSet_iff {V : Type u} {G : SimpleGraph V} {A B : Set V}
    {e : Sym2 {v : V // v ∈ A ∪ B}} :
    e ∈ inducedCutEdgeSet G A B ↔
      e ∈ (G.induce (A ∪ B)).edgeSet ∧
        ∃ u v : {v : V // v ∈ A ∪ B}, e = s(u, v) ∧ u.1 ∈ A ∧ v.1 ∈ B := by exact Iff.rfl

/-- Characterization of `IsViableClusteringTree`. -/
theorem isViableClusteringTree_iff {V : Type u} [Fintype V] {G : SimpleGraph V} {T : BinTree V} :
    IsViableClusteringTree G T ↔
      T.IsClusteringTree ∧
        ∀ (C : BinTreeContext V) (l r : BinTree V), C.plug (.node l r) = T →
          IsMinimalCut (G.induce ((l.leafSet : Set V) ∪ (r.leafSet : Set V)))
            (inducedCutEdgeSet G (l.leafSet : Set V) (r.leafSet : Set V)) := by exact Iff.rfl

/-- Membership in `treeLeaves G`. -/
theorem mem_treeLeaves_iff {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ treeLeaves G ↔ G.degree v = 1 := by
  classical
  simp only [treeLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
  convert Iff.rfl

/-- Membership in `spineVertices G`. -/
theorem mem_spineVertices_iff {V : Type u} [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ spineVertices G ↔ v ∉ treeLeaves G := by
  classical
  simp [spineVertices]

/-- Characterization of `IsStar`. -/
theorem isStar_iff {V : Type u} {G : SimpleGraph V} :
    IsStar G ↔ ∃ c : V, G = SimpleGraph.starGraph c := by exact Iff.rfl

/-- Characterization of `IsInternalEdge`. -/
theorem isInternalEdge_iff {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} :
    IsInternalEdge G e ↔
      e ∈ G.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ 2 ≤ G.degree u ∧ 2 ≤ G.degree v := by
  classical
  simp only [IsInternalEdge]
  convert Iff.rfl

/-- Characterization of `IsPathGraph`. -/
theorem isPathGraph_iff {V : Type u} [Fintype V] {G : SimpleGraph V} :
    IsPathGraph G ↔ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by exact Iff.rfl

/-- Characterization of `IsCaterpillar`. -/
theorem isCaterpillar_iff {V : Type u} [Fintype V] {G : SimpleGraph V} :
    IsCaterpillar G ↔ G.IsTree ∧ IsPathGraph (spineTree G) := by exact Iff.rfl

/-- Characterization of `IsBalancedEdge`. -/
theorem isBalancedEdge_iff {V : Type u} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    IsBalancedEdge G e ↔
      e ∈ G.edgeSet ∧ ∀ f ∈ G.edgeSet, cutMaxCompSize G e ≤ cutMaxCompSize G f := by exact Iff.rfl

/-- Characterization of `IsBalancedClusteringTree`. -/
theorem isBalancedClusteringTree_iff {V : Type u} [Fintype V] {G : SimpleGraph V}
    {T : BinTree V} :
    IsBalancedClusteringTree G T ↔
      T.IsClusteringTree ∧
        ∀ (C : BinTreeContext V) (l r : BinTree V), C.plug (.node l r) = T →
          let S : Set V := (l.leafSet : Set V) ∪ (r.leafSet : Set V)
          let H : SimpleGraph {v : V // v ∈ S} := G.induce S
          have : Fintype {v : V // v ∈ S} := by classical exact Fintype.ofFinite _
          ∃ e : Sym2 {v : V // v ∈ S}, IsBalancedEdge H e ∧
            inducedCutEdgeSet G (l.leafSet : Set V) (r.leafSet : Set V) = {e} := by exact Iff.rfl

/-- Adjacency in `spineTree G` is adjacency in `G`. -/
theorem spineTree_adj {V : Type u} [Fintype V] {G : SimpleGraph V}
    {u v : {w : V // w ∈ spineVertices G}} :
    (spineTree G).Adj u v ↔ G.Adj u.1 v.1 := by exact Iff.rfl

/-- Equation lemma for `spineLeafCount`. -/
theorem spineLeafCount_eq_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    spineLeafCount G = (treeLeaves (spineTree G)).card := by rfl

/-- Equation lemma for `cutMaxCompSize`. -/
theorem cutMaxCompSize_eq_sup {V : Type u} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    [Fintype (G.deleteEdges {e}).ConnectedComponent] :
    cutMaxCompSize G e =
      Finset.univ.sup (fun C : (G.deleteEdges {e}).ConnectedComponent =>
        by classical exact Fintype.card C) := by
  classical
  unfold cutMaxCompSize
  convert rfl

end Papers.arxiv_2105_12093
