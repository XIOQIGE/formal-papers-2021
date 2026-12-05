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

public import Papers.arxiv_2110_03307.TreeTools

/-!
# Edge Deletion into Complementary Sectors and Subtree Gluing

Sector decomposition of a tree `T : SimpleGraph V` across an edge `s(u, v)` into complementary
subtrees `T.induce (hT.sector v u)` and `T.induce (hT.sector u v)`, together with the
bijection (`glueAcrossEdge`, `exists_glueAcrossEdge_eq`, `glueAcrossEdge_inj`) and degree/edge
formulas for subtrees crossing `s(u, v)`.

## Main declarations

- `disjoint_sector_sector`, `sector_union_sector_eq_univ`, `compl_sector_eq_sector`,
  `eq_edge_of_adj_sector_sector`, `isTree_induce_sector`.
- `glueAcrossEdge`, `glueAcrossEdge_def`, `glueAcrossEdge_verts`, `glueAcrossEdge_isSubtree`,
  `exists_glueAcrossEdge_eq`, `glueAcrossEdge_inj`, `glueAcrossEdge_edgeSet`,
  `glueAcrossEdge_subgraphDegree_v`, `glueAcrossEdge_subgraphDegree_u`,
  `glueAcrossEdge_subgraphDegree_other_v`, `glueAcrossEdge_subgraphDegree_other_u`.

## Source correspondence

Supports Section 5 (`sec:algoforbcsubtree`, edge-deletion decomposition `T \ e = T_u ⊔ T_v`) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- For an edge `T.Adj u v` in a tree `T`, the sectors `hT.sector v u` and `hT.sector u v` are
disjoint. -/
theorem disjoint_sector_sector (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    Disjoint (hT.sector v u) (hT.sector u v) := by
  rw [Set.disjoint_left]
  intro w hwu hwv
  rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq] at hwu hwv
  have h1 : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
  have h2 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
  rw [h1] at hwu
  rw [h2] at hwv
  have hd1 : T.dist u w = T.dist w u := T.dist_comm
  have hd2 : T.dist v w = T.dist w v := T.dist_comm
  omega

/-- For an edge `T.Adj u v` in a tree `T`, every vertex lies in `hT.sector v u` or
`hT.sector u v`. -/
theorem sector_union_sector_eq_univ (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    hT.sector v u ∪ hT.sector u v = Set.univ := by
  ext w
  simp only [Set.mem_union, Set.mem_univ, iff_true, hT.mem_sector_iff,
    hT.isAncestor_iff_dist_add_dist_eq]
  have h1 : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
  have h2 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
  have hdu : T.dist w u = T.dist u w := T.dist_comm
  have hdv : T.dist w v = T.dist v w := T.dist_comm
  rcases hT.dist_eq_dist_add_one_of_adj w huv with h | h
  · right; omega
  · left; omega

/-- For an edge `T.Adj u v` in a tree `T`, `hT.sector u v` is the complement of `hT.sector v u`. -/
theorem compl_sector_eq_sector (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    (hT.sector v u)ᶜ = hT.sector u v := by
  ext w
  have hu : w ∈ hT.sector v u ∨ w ∈ hT.sector u v := by
    have := Set.ext_iff.mp (sector_union_sector_eq_univ hT huv) w
    simpa using this
  have hd : ¬ (w ∈ hT.sector v u ∧ w ∈ hT.sector u v) := fun ⟨h1, h2⟩ ↦
    Set.disjoint_left.mp (disjoint_sector_sector hT huv) h1 h2
  simp only [Set.mem_compl_iff]
  tauto

/-- No edge of `T` other than `s(u, v)` crosses between `hT.sector v u` and `hT.sector u v`. -/
theorem eq_edge_of_adj_sector_sector (hT : T.IsTree) {u v x y : V} (huv : T.Adj u v)
    (hx : x ∈ hT.sector v u) (hy : y ∈ hT.sector u v) (hxy : T.Adj x y) :
    x = u ∧ y = v := by
  have hy_not : y ∉ hT.sector v u := fun h ↦
    Set.disjoint_left.mp (disjoint_sector_sector hT huv) h hy
  rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hxy with hchild | hpar
  · exact absurd (hT.mem_sector_iff.mpr (hT.isAncestor_trans (hT.mem_sector_iff.mp hx)
      hchild.isAncestor)) hy_not
  · have hpar_eq : hT.treeParent v x = y := hT.isAncestor_treeParent_of_isChild hpar
    have hx_ne : x ≠ v := hpar.ne_root
    have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hx_ne).mp (hT.mem_sector_iff.mp hx)
    rcases hanc with hux | hanc_y
    · have hxu : x = u := hux.symm
      have huv_child : hT.IsChild v v u :=
        (hT.isChild_def v v u).mpr ⟨huv.symm, hT.isAncestor_root v u⟩
      have hvy : y = v := by
        rw [← hpar_eq, hxu]
        exact hT.isAncestor_treeParent_of_isChild huv_child
      exact ⟨hxu, hvy⟩
    · exact absurd (hT.mem_sector_iff.mpr (hpar_eq ▸ hanc_y)) hy_not

private lemma dist_triangle_tree (hT : T.IsTree) (a b c : V) :
    T.dist a c ≤ T.dist a b + T.dist b c := by
  have h1 : T.dist a c ≤ ((hT.uniquePath a b).append (hT.uniquePath b c)).length :=
    dist_le _
  rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist] at h1
  exact h1

/-- For any two vertices `u, v` in a tree `T`, the induced subgraph on `hT.sector v u` is a tree.
-/
theorem isTree_induce_sector (hT : T.IsTree) (u v : V) :
    (T.induce (hT.sector v u)).IsTree := by
  refine ⟨?_, hT.isAcyclic.induce _⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨u, hT.self_mem_sector v u⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  have hp_sub : ∀ x ∈ (hT.uniquePath u w).support, x ∈ hT.sector v u := by
    intro x hx
    have hanc_uw : hT.IsAncestor v u w := (hT.mem_sector_iff).mp hw
    have hdist_ux : T.dist u x + T.dist x w = T.dist u w :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hx
    have hdist_vw : T.dist v u + T.dist u w = T.dist v w :=
      (hT.isAncestor_iff_dist_add_dist_eq).mp hanc_uw
    have htri1 := dist_triangle_tree hT v u x
    have htri2 := dist_triangle_tree hT v x w
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
    omega
  exact ⟨((hT.uniquePath u w).induce (hT.sector v u) hp_sub).copy rfl rfl⟩

/-- Gluing a subtree `H_v` of `T_v` (containing `v`) and a subtree `H_u` of `T_u` (containing `u`)
along the edge `e = s(u, v)` yields a subtree of `T`. -/
def glueAcrossEdge (T : SimpleGraph V) (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph) : T.Subgraph :=
  liftInduceSubgraph T (hT.sector u v) Hv ⊔
    liftInduceSubgraph T (hT.sector v u) Hu ⊔
    T.subgraphOfAdj huv

theorem glueAcrossEdge_def (T : SimpleGraph V) (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph) :
    glueAcrossEdge T hT huv Hv Hu =
      liftInduceSubgraph T (hT.sector u v) Hv ⊔
        liftInduceSubgraph T (hT.sector v u) Hu ⊔
        T.subgraphOfAdj huv := by rfl

theorem glueAcrossEdge_verts (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    {Hv : (T.induce (hT.sector u v)).Subgraph} {Hu : (T.induce (hT.sector v u)).Subgraph}
    (hv : ⟨v, hT.self_mem_sector u v⟩ ∈ Hv.verts)
    (hu : ⟨u, hT.self_mem_sector v u⟩ ∈ Hu.verts) :
    (glueAcrossEdge T hT huv Hv Hu).verts =
      (liftInduceSubgraph T (hT.sector u v) Hv).verts ∪
        (liftInduceSubgraph T (hT.sector v u) Hu).verts := by
  ext w
  simp only [glueAcrossEdge, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((hw | hw) | hw | hw)
    · exact Or.inl hw
    · exact Or.inr hw
    · rw [hw]; exact Or.inr (mem_verts_liftInduceSubgraph.mpr ⟨hT.self_mem_sector v u, hu⟩)
    · rw [hw]; exact Or.inl (mem_verts_liftInduceSubgraph.mpr ⟨hT.self_mem_sector u v, hv⟩)
  · intro h; exact Or.inl h

theorem glueAcrossEdge_isSubtree (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    {Hv : (T.induce (hT.sector u v)).Subgraph} {Hu : (T.induce (hT.sector v u)).Subgraph}
    (hHv : Hv.IsSubtree) (hHu : Hu.IsSubtree)
    (hv : ⟨v, hT.self_mem_sector u v⟩ ∈ Hv.verts)
    (hu : ⟨u, hT.self_mem_sector v u⟩ ∈ Hu.verts) :
    (glueAcrossEdge T hT huv Hv Hu).IsSubtree := by
  have hedge : (T.subgraphOfAdj huv).IsSubtree := IsTree.coe_subgraphOfAdj huv
  have h1 : (liftInduceSubgraph T (hT.sector u v) Hv ⊔ T.subgraphOfAdj huv).IsSubtree := by
    have hsup : (⨆ i ∈ ({false, true} : Set Bool),
        if i then T.subgraphOfAdj huv else liftInduceSubgraph T (hT.sector u v) Hv) =
        liftInduceSubgraph T (hT.sector u v) Hv ⊔ T.subgraphOfAdj huv := by
      simp [iSup_bool_eq, sup_comm]
    rw [← hsup]
    refine Subgraph.isSubtree_biSup_of_mem hT.isAcyclic ⟨false, by simp⟩ ?_ (u := v) ?_
    · rintro b _; cases b
      · simpa using liftInduceSubgraph_isSubtree_iff.mpr hHv
      · simpa using hedge
    · rintro b _; cases b
      · simpa [mem_verts_liftInduceSubgraph, hT.self_mem_sector u v] using hv
      · simp
  have h2 : ((liftInduceSubgraph T (hT.sector u v) Hv ⊔ T.subgraphOfAdj huv) ⊔
      liftInduceSubgraph T (hT.sector v u) Hu).IsSubtree := by
    have hsup : (⨆ i ∈ ({false, true} : Set Bool),
        if i then liftInduceSubgraph T (hT.sector v u) Hu
        else liftInduceSubgraph T (hT.sector u v) Hv ⊔ T.subgraphOfAdj huv) =
        (liftInduceSubgraph T (hT.sector u v) Hv ⊔ T.subgraphOfAdj huv) ⊔
          liftInduceSubgraph T (hT.sector v u) Hu := by
      simp [iSup_bool_eq, sup_comm]
    rw [← hsup]
    refine Subgraph.isSubtree_biSup_of_mem hT.isAcyclic ⟨false, by simp⟩ ?_ (u := u) ?_
    · rintro b _; cases b
      · simpa using h1
      · simpa using liftInduceSubgraph_isSubtree_iff.mpr hHu
    · rintro b _; cases b
      · simp
      · simpa [mem_verts_liftInduceSubgraph, hT.self_mem_sector v u] using hu
  have hcomm : glueAcrossEdge T hT huv Hv Hu =
      (liftInduceSubgraph T (hT.sector u v) Hv ⊔ T.subgraphOfAdj huv) ⊔
        liftInduceSubgraph T (hT.sector v u) Hu := by
    simp only [glueAcrossEdge, sup_assoc, sup_comm (T.subgraphOfAdj huv)]
  rwa [hcomm]

/-- A subtree `H` of `T` containing an edge `s(u, v)` decomposes into subtrees `Hv` of `T_v`
(containing `v`) and `Hu` of `T_u` (containing `u`) whose `glueAcrossEdge` recovers `H`. -/
theorem exists_glueAcrossEdge_eq (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    {H : T.Subgraph} (hH : H.IsSubtree) (hu : u ∈ H.verts) (hv : v ∈ H.verts) :
    ∃ (Hv : (T.induce (hT.sector u v)).Subgraph) (Hu : (T.induce (hT.sector v u)).Subgraph),
      Hv.IsSubtree ∧ Hu.IsSubtree ∧
      ⟨v, hT.self_mem_sector u v⟩ ∈ Hv.verts ∧ ⟨u, hT.self_mem_sector v u⟩ ∈ Hu.verts ∧
      glueAcrossEdge T hT huv Hv Hu = H := by
  have hH_ind := isInduced_of_isSubtree hT hH
  have hsec_tree : ∀ {a b : V}, T.Adj a b → b ∈ H.verts →
      (H.induce (H.verts ∩ hT.sector a b)).IsSubtree := by
    intro a b _ hb
    let Hs : T.Subgraph := H.induce (H.verts ∩ hT.sector a b)
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic, Subgraph.connected_iff',
      connected_iff_exists_forall_reachable]
    refine ⟨⟨b, hb, hT.self_mem_sector a b⟩, fun ⟨w, hwH, hwS⟩ ↦ ?_⟩
    have hpath_le : hT.pathSubgraph b w ≤ H := hT.pathSubgraph_le_of_isSubtree hH hb hwH
    have hp_sub : ∀ x ∈ (hT.uniquePath b w).support, x ∈ Hs.verts := by
      intro x hx
      refine ⟨hpath_le.1 ((hT.mem_verts_pathSubgraph_iff).mpr hx), ?_⟩
      have hanc : hT.IsAncestor a b w := (hT.mem_sector_iff).mp hwS
      have hdist_bx := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
      have hdist_aw := (hT.isAncestor_iff_dist_add_dist_eq).mp hanc
      have htri1 := dist_triangle_tree hT a b x
      have htri2 := dist_triangle_tree hT a x w
      rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]; omega
    let hom : T.induce Hs.verts →g Hs.coe :=
      { toFun := id
        map_rel' := fun {x y} hxy ↦ ⟨x.2, y.2, hH_ind x.2.1 y.2.1 hxy⟩ }
    exact ⟨(((hT.uniquePath b w).induce Hs.verts hp_sub).map hom).copy rfl rfl⟩
  let Hv0 : T.Subgraph := H.induce (H.verts ∩ hT.sector u v)
  let Hu0 : T.Subgraph := H.induce (H.verts ∩ hT.sector v u)
  obtain ⟨Hv, hHv_eq⟩ := exists_liftInduceSubgraph_eq (s := hT.sector u v)
    (H := Hv0) Set.inter_subset_right
  obtain ⟨Hu, hHu_eq⟩ := exists_liftInduceSubgraph_eq (s := hT.sector v u)
    (H := Hu0) Set.inter_subset_right
  have hHv_tree : Hv.IsSubtree := liftInduceSubgraph_isSubtree_iff.mp (hHv_eq ▸ hsec_tree huv hv)
  have hHu_tree : Hu.IsSubtree := liftInduceSubgraph_isSubtree_iff.mp
    (hHu_eq ▸ hsec_tree huv.symm hu)
  have hv_mem : ⟨v, hT.self_mem_sector u v⟩ ∈ Hv.verts := by
    have h1 : v ∈ (liftInduceSubgraph T (hT.sector u v) Hv).verts :=
      hHv_eq.symm ▸ ⟨hv, hT.self_mem_sector u v⟩
    obtain ⟨_, h2⟩ := mem_verts_liftInduceSubgraph.mp h1
    exact h2
  have hu_mem : ⟨u, hT.self_mem_sector v u⟩ ∈ Hu.verts := by
    have h1 : u ∈ (liftInduceSubgraph T (hT.sector v u) Hu).verts :=
      hHu_eq.symm ▸ ⟨hu, hT.self_mem_sector v u⟩
    obtain ⟨_, h2⟩ := mem_verts_liftInduceSubgraph.mp h1
    exact h2
  refine ⟨Hv, Hu, hHv_tree, hHu_tree, hv_mem, hu_mem, ?_⟩
  refine eq_of_isSubtree_verts_eq hT
    (glueAcrossEdge_isSubtree hT huv hHv_tree hHu_tree hv_mem hu_mem) hH ?_
  rw [glueAcrossEdge_verts hT huv hv_mem hu_mem, hHv_eq, hHu_eq]
  ext x
  have hunion := Set.ext_iff.mp (sector_union_sector_eq_univ hT huv) x
  simp only [Hv0, Hu0, Subgraph.induce_verts, Set.mem_union, Set.mem_inter_iff,
    Set.mem_univ, iff_true] at hunion ⊢
  tauto

/-- `glueAcrossEdge` is injective on pairs of subtrees of `T_v` and `T_u` containing `v` and `u`.
-/
theorem glueAcrossEdge_inj (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    {Hv₁ Hv₂ : (T.induce (hT.sector u v)).Subgraph}
    {Hu₁ Hu₂ : (T.induce (hT.sector v u)).Subgraph}
    (hHv₁ : Hv₁.IsSubtree) (hHv₂ : Hv₂.IsSubtree)
    (hHu₁ : Hu₁.IsSubtree) (hHu₂ : Hu₂.IsSubtree)
    (hv₁ : ⟨v, hT.self_mem_sector u v⟩ ∈ Hv₁.verts)
    (hv₂ : ⟨v, hT.self_mem_sector u v⟩ ∈ Hv₂.verts)
    (hu₁ : ⟨u, hT.self_mem_sector v u⟩ ∈ Hu₁.verts)
    (hu₂ : ⟨u, hT.self_mem_sector v u⟩ ∈ Hu₂.verts)
    (heq : glueAcrossEdge T hT huv Hv₁ Hu₁ = glueAcrossEdge T hT huv Hv₂ Hu₂) :
    Hv₁ = Hv₂ ∧ Hu₁ = Hu₂ := by
  have hverts := congrArg Subgraph.verts heq
  rw [glueAcrossEdge_verts hT huv hv₁ hu₁, glueAcrossEdge_verts hT huv hv₂ hu₂] at hverts
  have hdisj := disjoint_sector_sector hT huv
  have hTv : (T.induce (hT.sector u v)).IsTree := isTree_induce_sector hT v u
  have hTu : (T.induce (hT.sector v u)).IsTree := isTree_induce_sector hT u v
  constructor
  · refine eq_of_isSubtree_verts_eq hTv hHv₁ hHv₂ ?_
    ext x
    have hx := Set.ext_iff.mp hverts x.1
    have hnot : x.1 ∉ hT.sector v u := fun h ↦ Set.disjoint_left.mp hdisj h x.2
    simp only [Set.mem_union, mem_verts_liftInduceSubgraph] at hx
    constructor
    · intro hx1
      rcases hx.mp (Or.inl ⟨x.2, hx1⟩) with ⟨_, hx2⟩ | ⟨hbad, _⟩
      · exact hx2
      · exact absurd hbad hnot
    · intro hx2
      rcases hx.mpr (Or.inl ⟨x.2, hx2⟩) with ⟨_, hx1⟩ | ⟨hbad, _⟩
      · exact hx1
      · exact absurd hbad hnot
  · refine eq_of_isSubtree_verts_eq hTu hHu₁ hHu₂ ?_
    ext x
    have hx := Set.ext_iff.mp hverts x.1
    have hnot : x.1 ∉ hT.sector u v := fun h ↦ Set.disjoint_left.mp hdisj x.2 h
    simp only [Set.mem_union, mem_verts_liftInduceSubgraph] at hx
    constructor
    · intro hx1
      rcases hx.mp (Or.inr ⟨x.2, hx1⟩) with ⟨hbad, _⟩ | ⟨_, hx2⟩
      · exact absurd hbad hnot
      · exact hx2
    · intro hx2
      rcases hx.mpr (Or.inr ⟨x.2, hx2⟩) with ⟨hbad, _⟩ | ⟨_, hx1⟩
      · exact absurd hbad hnot
      · exact hx1

theorem glueAcrossEdge_edgeSet (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph) :
    (glueAcrossEdge T hT huv Hv Hu).edgeSet =
      insert s(u, v) ((liftInduceSubgraph T (hT.sector u v) Hv).edgeSet ∪
        (liftInduceSubgraph T (hT.sector v u) Hu).edgeSet) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
    simp only [glueAcrossEdge, Subgraph.edgeSet_sup, Set.mem_union, Set.mem_insert_iff,
      Subgraph.mem_edgeSet, subgraphOfAdj_adj, eq_comm (a := s(u, v))]
    tauto

theorem glueAcrossEdge_subgraphDegree_v [Finite V] (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph) :
    subgraphDegree (glueAcrossEdge T hT huv Hv Hu) v =
      subgraphDegree Hv ⟨v, hT.self_mem_sector u v⟩ + 1 := by
  have hnb : (glueAcrossEdge T hT huv Hv Hu).neighborSet v =
      insert u ((liftInduceSubgraph T (hT.sector u v) Hv).neighborSet v) := by
    ext w
    simp only [glueAcrossEdge, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj,
      Sym2.eq_iff, Set.mem_insert_iff]
    constructor
    · rintro ((hw | hw) | ⟨h1, _⟩ | ⟨rfl, _⟩)
      · exact Or.inr hw
      · exact absurd (verts_liftInduceSubgraph_subset Hu (Subgraph.edge_vert _ hw))
          (fun h ↦ Set.disjoint_left.mp (disjoint_sector_sector hT huv) h (hT.self_mem_sector u v))
      · exact absurd h1 (T.ne_of_adj huv)
      · exact Or.inl rfl
    · rintro (rfl | hw)
      · exact Or.inr (Or.inr ⟨rfl, trivial⟩)
      · exact Or.inl (Or.inl hw)
  have hu_not : u ∉ (liftInduceSubgraph T (hT.sector u v) Hv).neighborSet v := by
    intro h
    have hu_in := verts_liftInduceSubgraph_subset Hv (Subgraph.edge_vert _ h.symm)
    exact Set.disjoint_left.mp (disjoint_sector_sector hT huv) (hT.self_mem_sector v u) hu_in
  rw [subgraphDegree_def, hnb, Set.ncard_insert_of_notMem hu_not (Set.toFinite _),
    ← subgraphDegree_def]
  exact congrArg (· + 1) (liftInduceSubgraph_subgraphDegree Hv ⟨v, hT.self_mem_sector u v⟩)

theorem glueAcrossEdge_subgraphDegree_u [Finite V] (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph) :
    subgraphDegree (glueAcrossEdge T hT huv Hv Hu) u =
      subgraphDegree Hu ⟨u, hT.self_mem_sector v u⟩ + 1 := by
  have hnb : (glueAcrossEdge T hT huv Hv Hu).neighborSet u =
      insert v ((liftInduceSubgraph T (hT.sector v u) Hu).neighborSet u) := by
    ext w
    simp only [glueAcrossEdge, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj,
      Sym2.eq_iff, Set.mem_insert_iff]
    constructor
    · rintro ((hw | hw) | ⟨_, rfl⟩ | ⟨_, h2⟩)
      · exact absurd (verts_liftInduceSubgraph_subset Hv (Subgraph.edge_vert _ hw))
          (fun h ↦ Set.disjoint_left.mp (disjoint_sector_sector hT huv) (hT.self_mem_sector v u) h)
      · exact Or.inr hw
      · exact Or.inl rfl
      · exact absurd h2 (T.ne_of_adj huv).symm
    · rintro (rfl | hw)
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inl (Or.inr hw)
  have hv_not : v ∉ (liftInduceSubgraph T (hT.sector v u) Hu).neighborSet u := by
    intro h
    have hv_in := verts_liftInduceSubgraph_subset Hu (Subgraph.edge_vert _ h.symm)
    exact Set.disjoint_left.mp (disjoint_sector_sector hT huv) hv_in (hT.self_mem_sector u v)
  rw [subgraphDegree_def, hnb, Set.ncard_insert_of_notMem hv_not (Set.toFinite _),
    ← subgraphDegree_def]
  exact congrArg (· + 1) (liftInduceSubgraph_subgraphDegree Hu ⟨u, hT.self_mem_sector v u⟩)

theorem glueAcrossEdge_subgraphDegree_other_v (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph)
    {w : hT.sector u v} (hwv : w.1 ≠ v) :
    subgraphDegree (glueAcrossEdge T hT huv Hv Hu) w.1 = subgraphDegree Hv w := by
  have hwu : w.1 ≠ u := fun h ↦
    Set.disjoint_left.mp (disjoint_sector_sector hT huv) (h.symm ▸ hT.self_mem_sector v u) w.2
  have hnb : (glueAcrossEdge T hT huv Hv Hu).neighborSet w.1 =
      (liftInduceSubgraph T (hT.sector u v) Hv).neighborSet w.1 := by
    ext x
    simp only [glueAcrossEdge, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj,
      Sym2.eq_iff]
    constructor
    · rintro ((hx | hx) | ⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hx
      · exact absurd (verts_liftInduceSubgraph_subset Hu (Subgraph.edge_vert _ hx))
          (fun h ↦ Set.disjoint_left.mp (disjoint_sector_sector hT huv) h w.2)
      · exact absurd h1 hwu.symm
      · exact absurd h2 hwv.symm
    · intro hx; exact Or.inl (Or.inl hx)
  rw [subgraphDegree_def, hnb, ← subgraphDegree_def, liftInduceSubgraph_subgraphDegree]

theorem glueAcrossEdge_subgraphDegree_other_u (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph)
    {w : hT.sector v u} (hwu : w.1 ≠ u) :
    subgraphDegree (glueAcrossEdge T hT huv Hv Hu) w.1 = subgraphDegree Hu w := by
  have hwv : w.1 ≠ v := fun h ↦
    Set.disjoint_left.mp (disjoint_sector_sector hT huv) w.2 (h.symm ▸ hT.self_mem_sector u v)
  have hnb : (glueAcrossEdge T hT huv Hv Hu).neighborSet w.1 =
      (liftInduceSubgraph T (hT.sector v u) Hu).neighborSet w.1 := by
    ext x
    simp only [glueAcrossEdge, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj,
      Sym2.eq_iff]
    constructor
    · rintro ((hx | hx) | ⟨h1, _⟩ | ⟨_, h2⟩)
      · exact absurd (verts_liftInduceSubgraph_subset Hv (Subgraph.edge_vert _ hx))
          (fun h ↦ Set.disjoint_left.mp (disjoint_sector_sector hT huv) w.2 h)
      · exact hx
      · exact absurd h1 hwu.symm
      · exact absurd h2 hwv.symm
    · intro hx; exact Or.inl (Or.inr hx)
  rw [subgraphDegree_def, hnb, ← subgraphDegree_def, liftInduceSubgraph_subgraphDegree]

end Papers.arxiv_2110_03307
