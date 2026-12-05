module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long
   Li, Hua Wang, Xiao-Dong Zhang, "Subtrees and BC-subtrees of maximum degree no more than k in
   trees", arXiv:2110.03307 (v1), https://arxiv.org/abs/2110.03307. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

import Mathlib.Data.Finset.Card

/-!
# Tree, Subtree, Leaf-Contraction, and Induced-Subgraph Utilities

Structural lemmas on subtrees of a tree `T : SimpleGraph V`, leaf deletion (`T.induce {u}ᶜ`),
pendant-edge attachment (`attachLeaf`), induced-subgraph lifting (`liftInduceSubgraph`), distance
parity, and subgraph finiteness.

## Main declarations

- **Subtree structure**: `isInduced_of_isSubtree`, `eq_of_isSubtree_verts_eq`, `dist_coe_eq_dist`,
  `subgraphDegree`, `subgraphDegree_coe_eq`, `isLeaf_coe_iff_subgraphDegree`,
  `isSubtree_map_embedding`, `subgraphDegree_map_embedding`, `ncard_edgeSet_add_one_of_isSubtree`.
- **Leaf deletion & attachment**: `isTree_induce_compl_singleton`, `exists_isLeaf_ne`,
  `exists_isLeaf_not_mem_pair_or_eq_path`, `attachLeaf`, `attachLeaf_verts`,
  `attachLeaf_isSubtree`, `attachLeaf_edgeSet`, `attachLeaf_subgraphDegree_leaf`,
  `attachLeaf_subgraphDegree_base`, `attachLeaf_subgraphDegree_other`,
  `attachLeaf_deleteVerts_eq`, `eq_singletonSubgraph_of_leaf_not_neighbor`.
- **Induced-subgraph lifting & distance parity**: `liftInduceSubgraph`,
  `exists_liftInduceSubgraph_eq`, `even_dist_iff_of_tree`, `finite_subgraph`,
  `dist_coe_map_embedding`, `dist_induce_eq_of_isTree`.

## Source correspondence

Supports Sections 2–5 (`Sec:Terminology`, `sec:theojustifica`, `sec:algoforsubtree`,
`sec:algoforbcsubtree`) of `ESandBCsdegk.tex` (`arXiv:2110.03307v1`).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 1. Subtrees of a Tree: Inducedness, Distances, Degrees, and Edges -/

section SubtreeStructure

variable {V : Type*} {T : SimpleGraph V}

/-- Every subtree `H` of a tree `T` is an induced subgraph of `T`. -/
theorem isInduced_of_isSubtree (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree) :
    H.IsInduced := fun {u} hu {v} hv hadj ↦ by
  have hle : hT.pathSubgraph u v ≤ H := hT.pathSubgraph_le_of_isSubtree hH hu hv
  have hp : (Walk.cons hadj Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [T.ne_of_adj hadj])
  have hadj_p : (hT.pathSubgraph u v).Adj u v := by
    rw [← hT.toSubgraph_eq_pathSubgraph hp]
    simp [Walk.toSubgraph]
  exact hle.2 hadj_p

/-- Two subtrees of a tree `T` are equal iff they have the same vertex set. -/
theorem eq_of_isSubtree_verts_eq (hT : T.IsTree) {H₁ H₂ : T.Subgraph}
    (h₁ : H₁.IsSubtree) (h₂ : H₂.IsSubtree) (hv : H₁.verts = H₂.verts) : H₁ = H₂ := by
  have hi₁ := isInduced_of_isSubtree hT h₁
  have hi₂ := isInduced_of_isSubtree hT h₂
  ext x y
  · rw [hv]
  · constructor <;> intro h
    · exact hi₂ (hv ▸ H₁.edge_vert h) (hv ▸ H₁.edge_vert h.symm) (H₁.adj_sub h)
    · exact hi₁ (hv.symm ▸ H₂.edge_vert h) (hv.symm ▸ H₂.edge_vert h.symm) (H₂.adj_sub h)

/-- Distances in a subtree `H` of a tree `T` coincide with distances in `T`. -/
theorem dist_coe_eq_dist (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (u v : H.verts) : H.coe.dist u v = T.dist u.1 v.1 := by
  rw [← hH.isTree.uniquePath_length_eq_dist u v, ← hT.uniquePath_length_eq_dist u.1 v.1]
  have hp : ((hH.isTree.uniquePath u v).map H.hom).IsPath :=
    (hH.isTree.uniquePath_isPath u v).map H.hom_injective
  have _ := isAcyclic_iff_subsingleton_path.mp hT.isAcyclic u.1 v.1
  have heq : (⟨(hH.isTree.uniquePath u v).map H.hom, hp⟩ : T.Path u.1 v.1) =
      ⟨hT.uniquePath u.1 v.1, hT.uniquePath_isPath u.1 v.1⟩ := Subsingleton.elim _ _
  have hval : (hH.isTree.uniquePath u v).map H.hom = hT.uniquePath u.1 v.1 :=
    congrArg Subtype.val heq
  have hlen := congrArg Walk.length hval
  rwa [Walk.length_map] at hlen

/-- Degree of a vertex `v` in a subgraph `H`, defined as `(H.neighborSet v).ncard` without
decidability typeclasses. -/
noncomputable def subgraphDegree (H : T.Subgraph) (v : V) : ℕ :=
  (H.neighborSet v).ncard

theorem subgraphDegree_def (H : T.Subgraph) (v : V) :
    subgraphDegree H v = (H.neighborSet v).ncard := by rfl

/-- On a vertex `v ∈ H.verts` with finite neighborhood, `subgraphDegree H v` equals the degree in
`H.coe`. -/
theorem subgraphDegree_coe_eq {H : T.Subgraph} (v : H.verts)
    [Fintype (H.coe.neighborSet v)] :
    subgraphDegree H v.1 = H.coe.degree v := by
  rw [subgraphDegree_def, ← card_neighborSet_eq_degree]
  have hbij : Set.BijOn Subtype.val (H.coe.neighborSet v) (H.neighborSet v.1) := by
    refine ⟨fun w hw ↦ hw, fun _ _ _ _ h ↦ Subtype.ext h, fun w hw ↦ ?_⟩
    exact ⟨⟨w, H.edge_vert hw.symm⟩, hw, rfl⟩
  rw [← hbij.ncard_eq, Set.ncard_eq_toFinset_card' (H.coe.neighborSet v), Set.toFinset_card]

/-- A vertex `v` of a finite subgraph `H` is a leaf of `H.coe` iff `subgraphDegree H v = 1`. -/
theorem isLeaf_coe_iff_subgraphDegree [Finite V] {H : T.Subgraph} (v : H.verts) :
    H.coe.IsLeaf v ↔ subgraphDegree H v.1 = 1 := by
  classical
  have _ : Fintype H.verts := Fintype.ofFinite H.verts
  rw [isLeaf_iff_degree_eq_one, subgraphDegree_coe_eq]

/-- A subgraph mapped along an embedding preserves `IsSubtree`. -/
theorem isSubtree_map_embedding {W : Type*} {G : SimpleGraph W} (e : T ↪g G) {H : T.Subgraph} :
    (H.map e.toHom).IsSubtree ↔ H.IsSubtree := by
  have hiso : H.coe ≃g (H.map e.toHom).coe :=
    { toFun := fun v ↦ ⟨e v.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
      left_inv := fun v ↦ by
        ext
        exact e.injective (Classical.choose_spec (show e v.1 ∈ (H.map e.toHom).verts from
          ⟨v.1, v.2, rfl⟩)).2
      right_inv := fun w ↦ by
        ext
        exact (Classical.choose_spec w.2).2
      map_rel_iff' := by
        intro a b
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          have ha : x = a.1 := e.injective hx
          have hb : y = b.1 := e.injective hy
          simpa [ha, hb] using hxy
        · intro hab
          exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
  exact hiso.isTree_iff.symm

/-- Mapping a subgraph along an embedding preserves `subgraphDegree`. -/
theorem subgraphDegree_map_embedding {W : Type*} {G : SimpleGraph W} (e : T ↪g G)
    (H : T.Subgraph) (v : V) :
    subgraphDegree (H.map e.toHom) (e v) = subgraphDegree H v := by
  unfold subgraphDegree
  have hbij : Set.BijOn e (H.neighborSet v) ((H.map e.toHom).neighborSet (e v)) := by
    refine ⟨fun w hw ↦ ⟨v, w, hw, rfl, rfl⟩, e.injective.injOn, ?_⟩
    rintro _ ⟨x, y, hxy, hx, rfl⟩
    have hx' : x = v := e.injective hx
    exact ⟨y, hx' ▸ hxy, rfl⟩
  exact hbij.ncard_eq.symm

/-- For a subtree `H` on a finite vertex set, `|E(H)| + 1 = |V(H)|`. -/
theorem ncard_edgeSet_add_one_of_isSubtree [Finite V] {H : T.Subgraph} (hH : H.IsSubtree) :
    H.edgeSet.ncard + 1 = H.verts.ncard := by
  have htree := hH.isTree.ncard_edgeSet_add_one
  have hbij : Set.BijOn (Sym2.map Subtype.val) H.coe.edgeSet H.edgeSet := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with | _ a b => exact he
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with | _ a b =>
        exact ⟨s(⟨a, H.edge_vert he⟩, ⟨b, H.edge_vert he.symm⟩), he, rfl⟩
  rw [← hbij.ncard_eq, htree, Nat.card_coe_set_eq]

end SubtreeStructure

/-! ### 2. Leaf Deletion, Existence, and Pendant Attachment -/

section LeafDeletion

variable {V : Type*} {T : SimpleGraph V}

/-- Deleting a leaf `u` from a tree `T` leaves a tree `T.induce {u}ᶜ`. -/
theorem isTree_induce_compl_singleton [Finite V] (hT : T.IsTree) {u : V} (hu : T.IsLeaf u) :
    (T.induce ({u}ᶜ : Set V)).IsTree := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hdeg : T.degree u = 1 := isLeaf_iff_degree_eq_one.mp hu
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩

/-- Every finite tree on at least two vertices has a leaf distinct from any prescribed vertex. -/
theorem exists_isLeaf_ne [Finite V] [Nontrivial V] (hT : T.IsTree) (v₀ : V) :
    ∃ u : V, T.IsLeaf u ∧ u ≠ v₀ := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨u₁, u₂, hne, h1, h2⟩ := hT.exists_ne_and_degree_eq_one
  by_cases h : u₁ = v₀
  · exact ⟨u₂, isLeaf_iff_degree_eq_one.mpr h2, by rwa [← h, ne_comm]⟩
  · exact ⟨u₁, isLeaf_iff_degree_eq_one.mpr h1, h⟩

/-- In a finite tree with vertices `v₁, v₂`, either every vertex lies on the unique path between
`v₁` and `v₂`, or `T` has a leaf outside `{v₁, v₂}`. -/
theorem exists_isLeaf_not_mem_pair_or_eq_path [Finite V] (hT : T.IsTree) (v₁ v₂ : V) :
    (∃ u : V, T.IsLeaf u ∧ u ≠ v₁ ∧ u ≠ v₂) ∨
      ∀ w : V, w ∈ (hT.uniquePath v₁ v₂).support := by
  by_cases hall : ∀ w : V, w ∈ (hT.uniquePath v₁ v₂).support
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨w₀, hw₀⟩ := hall
    classical
    have _ : Fintype V := Fintype.ofFinite V
    let S : Finset V := Finset.univ.filter (fun w ↦ w ∉ (hT.uniquePath v₁ v₂).support)
    have hS : S.Nonempty := ⟨w₀, by simp [S, hw₀]⟩
    obtain ⟨u, huS, hmax⟩ := S.exists_max_image (fun w ↦ T.dist v₁ w) hS
    have hu_not : u ∉ (hT.uniquePath v₁ v₂).support := (Finset.mem_filter.mp huS).2
    have hu_ne1 : u ≠ v₁ := fun h ↦ hu_not (h ▸ Walk.start_mem_support _)
    have hu_ne2 : u ≠ v₂ := fun h ↦ hu_not (h ▸ Walk.end_mem_support _)
    refine ⟨u, ?_, hu_ne1, hu_ne2⟩
    refine ⟨hT.treeParent v₁ u, (hT.adj_treeParent hu_ne1).symm, fun x hux ↦ ?_⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := v₁)).mp hux with hchild | hpar
    · have hx_not : x ∉ (hT.uniquePath v₁ v₂).support := by
        intro hx
        have hanc : hT.IsAncestor v₁ u x := hchild.isAncestor
        have hsub := hT.pathSubgraph_le_left_of_mem_verts (u := v₁) (v := v₂)
          ((hT.mem_verts_pathSubgraph_iff).mpr hx)
        have hu_mem : u ∈ (hT.pathSubgraph v₁ x).verts := by
          rw [hT.mem_verts_pathSubgraph_iff]; exact (hT.isAncestor_def v₁ u x).mp hanc
        exact hu_not ((hT.mem_verts_pathSubgraph_iff).mp (hsub.1 hu_mem))
      have hdist : T.dist v₁ x = T.dist v₁ u + 1 :=
        ((hT.isChild_iff_adj_and_dist_eq).mp hchild).2
      have hle : T.dist v₁ x ≤ T.dist v₁ u := hmax x (by simp [S, hx_not])
      omega
    · exact (hT.isAncestor_treeParent_of_isChild hpar).symm

/-- Given an edge `huv : T.Adj u v` and a subgraph `H` of `T`, `attachLeaf T u v huv H` attaches
the vertex `u` and edge `s(u, v)` to `H`. -/
def attachLeaf (T : SimpleGraph V) (u v : V) (huv : T.Adj u v) (H : T.Subgraph) : T.Subgraph :=
  H ⊔ T.subgraphOfAdj huv

theorem attachLeaf_def (T : SimpleGraph V) (u v : V) (huv : T.Adj u v) (H : T.Subgraph) :
    attachLeaf T u v huv H = H ⊔ T.subgraphOfAdj huv := by rfl

@[simp]
theorem attachLeaf_verts {u v : V} (huv : T.Adj u v) {H : T.Subgraph} (hv : v ∈ H.verts) :
    (attachLeaf T u v huv H).verts = insert u H.verts := by
  ext w
  simp only [attachLeaf, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hw | rfl | rfl)
    · exact Or.inr hw
    · exact Or.inl rfl
    · exact Or.inr hv
  · rintro (rfl | hw)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hw

theorem attachLeaf_isSubtree (hT : T.IsTree) {u v : V} (huv : T.Adj u v) {H : T.Subgraph}
    (hH : H.IsSubtree) (hv : v ∈ H.verts) : (attachLeaf T u v huv H).IsSubtree := by
  have h1 : (T.subgraphOfAdj huv).IsSubtree := IsTree.coe_subgraphOfAdj huv
  have hsup : (⨆ i ∈ ({false, true} : Set Bool), if i then T.subgraphOfAdj huv else H) =
      attachLeaf T u v huv H := by
    simp [attachLeaf, iSup_bool_eq, sup_comm]
  rw [← hsup]
  refine Subgraph.isSubtree_biSup_of_mem hT.isAcyclic ⟨false, by simp⟩ ?_ (u := v) ?_
  · rintro b _
    cases b
    · simpa using hH
    · simpa using h1
  · rintro b _
    cases b
    · simpa using hv
    · simp

theorem attachLeaf_edgeSet {u v : V} (huv : T.Adj u v) (H : T.Subgraph) :
    (attachLeaf T u v huv H).edgeSet = insert s(u, v) H.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ a b =>
    simp only [attachLeaf, Subgraph.edgeSet_sup, Set.mem_union, Set.mem_insert_iff,
      Subgraph.mem_edgeSet, subgraphOfAdj_adj, eq_comm (a := s(u, v))]
    tauto

theorem attachLeaf_edge_notMem {u v : V} {H : T.Subgraph} (hu : u ∉ H.verts) :
    s(u, v) ∉ H.edgeSet := fun h ↦ hu (H.edge_vert h)

theorem attachLeaf_neighborSet_leaf {u v : V} (huv : T.Adj u v) {H : T.Subgraph}
    (hu : u ∉ H.verts) : (attachLeaf T u v huv H).neighborSet u = {v} := by
  ext w
  simp only [attachLeaf, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj,
    Sym2.eq_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hw | ⟨_, rfl⟩ | ⟨_, h2⟩)
    · exact absurd (H.edge_vert hw) hu
    · rfl
    · exact absurd h2 (T.ne_of_adj huv).symm
  · rintro rfl
    exact Or.inr (Or.inl ⟨trivial, rfl⟩)

theorem attachLeaf_subgraphDegree_leaf {u v : V} (huv : T.Adj u v) {H : T.Subgraph}
    (hu : u ∉ H.verts) : subgraphDegree (attachLeaf T u v huv H) u = 1 := by
  rw [subgraphDegree_def, attachLeaf_neighborSet_leaf huv hu, Set.ncard_singleton]

theorem attachLeaf_neighborSet_base {u v : V} (huv : T.Adj u v) (H : T.Subgraph) :
    (attachLeaf T u v huv H).neighborSet v = insert u (H.neighborSet v) := by
  ext w
  simp only [attachLeaf, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj,
    Sym2.eq_iff, Set.mem_insert_iff]
  constructor
  · rintro (hw | ⟨h1, _⟩ | ⟨rfl, _⟩)
    · exact Or.inr hw
    · exact absurd h1 (T.ne_of_adj huv)
    · exact Or.inl rfl
  · rintro (rfl | hw)
    · exact Or.inr (Or.inr ⟨rfl, trivial⟩)
    · exact Or.inl hw

theorem attachLeaf_subgraphDegree_base [Finite V] {u v : V} (huv : T.Adj u v) {H : T.Subgraph}
    (hu : u ∉ H.verts) :
    subgraphDegree (attachLeaf T u v huv H) v = subgraphDegree H v + 1 := by
  have hnot : u ∉ H.neighborSet v := fun h ↦ hu (H.edge_vert h.symm)
  rw [subgraphDegree_def, attachLeaf_neighborSet_base huv H,
    Set.ncard_insert_of_notMem hnot (Set.toFinite _), subgraphDegree_def]

theorem attachLeaf_neighborSet_other {u v w : V} (huv : T.Adj u v) {H : T.Subgraph}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (attachLeaf T u v huv H).neighborSet w = H.neighborSet w := by
  ext x
  simp only [attachLeaf, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj,
    Sym2.eq_iff]
  constructor
  · rintro (hx | ⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hx
    · exact absurd h1 hwu.symm
    · exact absurd h2 hwv.symm
  · exact Or.inl

theorem attachLeaf_subgraphDegree_other {u v w : V} (huv : T.Adj u v) {H : T.Subgraph}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    subgraphDegree (attachLeaf T u v huv H) w = subgraphDegree H w := by
  rw [subgraphDegree_def, attachLeaf_neighborSet_other huv hwu hwv, subgraphDegree_def]

/-- Removing the leaf `u` from any subtree `H` of `T` containing both `u` and its unique neighbor
`v` yields a subtree `H.deleteVerts {u}` whose `attachLeaf` recovers `H`. -/
theorem attachLeaf_deleteVerts_eq (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v)
    {H : T.Subgraph} (hH : H.IsSubtree) (huH : u ∈ H.verts) (hvH : v ∈ H.verts) :
    (H.deleteVerts {u}).IsSubtree ∧
      attachLeaf T u v huv (H.deleteVerts {u}) = H := by
  have hH_ind := isInduced_of_isSubtree hT hH
  have hH_adj : H.Adj u v := hH_ind huH hvH huv
  have hu_leaf_H : H.coe.IsLeaf ⟨u, huH⟩ :=
    ⟨⟨v, hvH⟩, hH_adj, fun w hw ↦ Subtype.ext (hu.eq_of_adj (H.adj_sub hw) huv)⟩
  have hfin_nb : (H.coe.neighborSet ⟨u, huH⟩).Finite := by
    obtain ⟨w, hw⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp hu_leaf_H
    rw [hw]; exact Set.finite_singleton w
  let _ : Fintype (H.coe.neighborSet ⟨u, huH⟩) := hfin_nb.fintype
  have hdeg1 : H.coe.degree ⟨u, huH⟩ = 1 := isLeaf_iff_degree_eq_one.mp hu_leaf_H
  have hiso : (H.deleteVerts {u}).coe ≃g H.coe.induce ({(⟨u, huH⟩ : H.verts)}ᶜ : Set H.verts) :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        simp [a.2.1, a.2.2, b.2.1, b.2.2] }
  have hdel_tree : (H.deleteVerts {u}).IsSubtree := by
    rw [Subgraph.isSubtree_def, hiso.isTree_iff]
    exact ⟨hH.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg1,
      hH.isTree.isAcyclic.induce _⟩
  refine ⟨hdel_tree, ?_⟩
  have hv_del : v ∈ (H.deleteVerts {u}).verts := ⟨hvH, (T.ne_of_adj huv).symm⟩
  refine eq_of_isSubtree_verts_eq hT (attachLeaf_isSubtree hT huv hdel_tree hv_del) hH ?_
  rw [attachLeaf_verts huv hv_del]
  ext x
  simp only [Subgraph.deleteVerts, Subgraph.induce_verts, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact huH
    · exact hx
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · exact Or.inr ⟨hx, hxu⟩

/-- Any subtree of `T` containing a leaf `u` of `T` but not its unique neighbor `v` is the
singleton subgraph at `u`. -/
theorem eq_singletonSubgraph_of_leaf_not_neighbor (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u)
    (huv : T.Adj u v) {H : T.Subgraph} (hH : H.IsSubtree) (huH : u ∈ H.verts)
    (hvH : v ∉ H.verts) : H = T.singletonSubgraph u := by
  refine eq_of_isSubtree_verts_eq hT hH (Subgraph.isSubtree_singletonSubgraph T u) ?_
  ext w
  simp only [singletonSubgraph_verts, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ huH⟩
  by_contra hne
  obtain ⟨p, _⟩ := hH.isTree.connected.exists_isPath ⟨u, huH⟩ ⟨w, hw⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ x _ hux _ =>
    have hx_eq : x.1 = v := hu.eq_of_adj (H.adj_sub hux) huv
    exact hvH (hx_eq ▸ x.2)

end LeafDeletion

/-! ### 3. Induced-Subgraph Lifting and Edge Deletion into Sectors -/

section EdgeSplit

variable {V : Type*} {T : SimpleGraph V}

/-- Lifting a subgraph of `T.induce s` into `T` via `Embedding.induce s`. -/
def liftInduceSubgraph (T : SimpleGraph V) (s : Set V) (H : (T.induce s).Subgraph) :
    T.Subgraph :=
  H.map (Embedding.induce s).toHom

theorem liftInduceSubgraph_def (T : SimpleGraph V) (s : Set V) (H : (T.induce s).Subgraph) :
    liftInduceSubgraph T s H = H.map (Embedding.induce s).toHom := by rfl

@[simp]
theorem mem_verts_liftInduceSubgraph {s : Set V} {H : (T.induce s).Subgraph} {w : V} :
    w ∈ (liftInduceSubgraph T s H).verts ↔ ∃ hw : w ∈ s, (⟨w, hw⟩ : s) ∈ H.verts := by
  simp only [liftInduceSubgraph, Subgraph.map_verts, Set.mem_image]
  constructor
  · rintro ⟨x, hxH, rfl⟩; exact ⟨x.2, hxH⟩
  · rintro ⟨hw, hwH⟩; exact ⟨⟨w, hw⟩, hwH, rfl⟩

theorem verts_liftInduceSubgraph_subset {s : Set V} (H : (T.induce s).Subgraph) :
    (liftInduceSubgraph T s H).verts ⊆ s := fun _ hw ↦
  (mem_verts_liftInduceSubgraph.mp hw).1

theorem liftInduceSubgraph_isSubtree_iff {s : Set V} {H : (T.induce s).Subgraph} :
    (liftInduceSubgraph T s H).IsSubtree ↔ H.IsSubtree :=
  isSubtree_map_embedding (Embedding.induce s)

theorem liftInduceSubgraph_subgraphDegree {s : Set V} (H : (T.induce s).Subgraph) (w : s) :
    subgraphDegree (liftInduceSubgraph T s H) w.1 = subgraphDegree H w :=
  subgraphDegree_map_embedding (Embedding.induce s) H w

theorem liftInduceSubgraph_injective {s : Set V} :
    Function.Injective (liftInduceSubgraph T s) := by
  intro H₁ H₂ heq
  ext x y
  · have h1 := Set.ext_iff.mp (congrArg Subgraph.verts heq) x.1
    rw [mem_verts_liftInduceSubgraph, mem_verts_liftInduceSubgraph] at h1
    exact ⟨fun hx ↦ (h1.mp ⟨x.2, hx⟩).2, fun hx ↦ (h1.mpr ⟨x.2, hx⟩).2⟩
  · have h2 := congrFun (congrFun (congrArg Subgraph.Adj heq) x.1) y.1
    have hiff : (liftInduceSubgraph T s H₁).Adj x.1 y.1 ↔
        (liftInduceSubgraph T s H₂).Adj x.1 y.1 := by rw [h2]
    have hl : ∀ (H : (T.induce s).Subgraph),
        (liftInduceSubgraph T s H).Adj x.1 y.1 ↔ H.Adj x y := fun H ↦ by
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        exact Subtype.ext ha ▸ Subtype.ext hb ▸ hab
      · intro hxy; exact ⟨x, y, hxy, rfl, rfl⟩
    rw [← hl H₁, ← hl H₂]
    exact hiff

/-- Every subgraph `H` of `T` with `H.verts ⊆ s` is `liftInduceSubgraph T s H'` for a unique
`H'`. -/
theorem exists_liftInduceSubgraph_eq {s : Set V} {H : T.Subgraph} (hs : H.verts ⊆ s) :
    ∃ H' : (T.induce s).Subgraph, liftInduceSubgraph T s H' = H := by
  refine ⟨{
    verts := {x : s | x.1 ∈ H.verts}
    Adj := fun x y ↦ H.Adj x.1 y.1
    adj_sub := fun h ↦ H.adj_sub h
    edge_vert := fun h ↦ H.edge_vert h
    symm := ⟨fun _ _ h ↦ h.symm⟩ }, ?_⟩
  ext x y
  · simp only [mem_verts_liftInduceSubgraph, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hs hx, hx⟩⟩
  · constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
    · intro hxy
      exact ⟨⟨x, hs (H.edge_vert hxy)⟩, ⟨y, hs (H.edge_vert hxy.symm)⟩, hxy, rfl, rfl⟩

/-- Distance parity in a tree is additive: `T.dist a c` is even iff `T.dist a b` and `T.dist b c`
have the same parity. -/
theorem even_dist_iff_of_tree (hT : T.IsTree) (a b c : V) :
    Even (T.dist a c) ↔ (Even (T.dist a b) ↔ Even (T.dist b c)) := by
  have hwalk : ∀ {u v : V} (p : T.Walk u v),
      T.dist a v % 2 = (T.dist a u + p.length) % 2 := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u w z huw p ih =>
      have h1 := hT.dist_eq_dist_add_one_of_adj a huw
      simp only [Walk.length_cons]
      omega
  have hpar := hwalk (hT.uniquePath b c)
  rw [hT.uniquePath_length_eq_dist] at hpar
  simp only [Nat.even_iff]
  omega

/-- On a finite vertex type, the type of subgraphs `T.Subgraph` is finite. -/
theorem finite_subgraph [Finite V] (T : SimpleGraph V) : Finite T.Subgraph := by
  refine Finite.of_injective (fun H : T.Subgraph ↦ (H.verts, H.Adj)) ?_
  intro H₁ H₂ heq
  have h1 : H₁.verts = H₂.verts := congrArg Prod.fst heq
  have h2 : H₁.Adj = H₂.Adj := congrArg Prod.snd heq
  ext x y
  · rw [h1]
  · rw [h2]

/-- Mapping a subgraph along an embedding preserves distances in the coerced graph. -/
theorem dist_coe_map_embedding {W : Type*} {G : SimpleGraph W} (e : T ↪g G) {H : T.Subgraph}
    (u v : H.verts) :
    (H.map e.toHom).coe.dist ⟨e u.1, ⟨u.1, u.2, rfl⟩⟩ ⟨e v.1, ⟨v.1, v.2, rfl⟩⟩ =
      H.coe.dist u v := by
  let hiso : H.coe ≃g (H.map e.toHom).coe :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun w ↦ ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
      left_inv := fun x ↦ by
        ext
        exact e.injective (Classical.choose_spec (show e x.1 ∈ (H.map e.toHom).verts from
          ⟨x.1, x.2, rfl⟩)).2
      right_inv := fun w ↦ by
        ext
        exact (Classical.choose_spec w.2).2
      map_rel_iff' := by
        intro a b
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          have ha : x = a.1 := e.injective hx
          have hb : y = b.1 := e.injective hy
          simpa [ha, hb] using hxy
        · intro hab
          exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
  exact hiso.dist_eq u v

/-- Induced subgraph distances inside an induced subtree match distances in `T`. -/
theorem dist_induce_eq_of_isTree (hT : T.IsTree) {s : Set V}
    (hs : (T.induce s).IsTree) (u v : s) :
    (T.induce s).dist u v = T.dist u.1 v.1 := by
  have hsub : (liftInduceSubgraph T s ⊤).IsSubtree :=
    liftInduceSubgraph_isSubtree_iff.mpr (Subgraph.isSubtree_top_iff.mpr hs)
  have hu : u.1 ∈ (liftInduceSubgraph T s ⊤).verts :=
    mem_verts_liftInduceSubgraph.mpr ⟨u.2, trivial⟩
  have hv : v.1 ∈ (liftInduceSubgraph T s ⊤).verts :=
    mem_verts_liftInduceSubgraph.mpr ⟨v.2, trivial⟩
  have h1 := dist_coe_eq_dist hT hsub ⟨u.1, hu⟩ ⟨v.1, hv⟩
  have h2 := dist_coe_map_embedding (Embedding.induce s) (H := (⊤ : (T.induce s).Subgraph))
    ⟨u, trivial⟩ ⟨v, trivial⟩
  have h3 : (⊤ : (T.induce s).Subgraph).coe.dist ⟨u, trivial⟩ ⟨v, trivial⟩ =
      (T.induce s).dist u v := (Subgraph.topIso.dist_eq ⟨u, trivial⟩ ⟨v, trivial⟩).symm
  simpa [liftInduceSubgraph, h3] using h2.symm.trans h1

end EdgeSplit

end Papers.arxiv_2110_03307
