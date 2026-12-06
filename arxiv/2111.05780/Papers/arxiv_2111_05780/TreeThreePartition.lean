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

public import Papers.arxiv_2111_05780.Defs
public import Papers.arxiv_2111_05780.TreeTwoSplit

/-!
# Balanced $k = 3$ Tree Partitioning (Section 4.2, Theorem 9)

This module formalizes the `k = 3` case of **Theorem 9** (`\label{partitioning-thr}`,
`main.tex:500-528`): every finite tree `T` on `3 * n` vertices (`n ≥ 1`) partitions into `3`
disjoint trees of size `n` whose edges all have length at most `2` in `T`.
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Theorem 9 (`k = 3`, `main.tex:500-528`) -/

/-- **Theorem 9 (`k = 3` case, `main.tex:500-528`)**: Every finite tree `T` on `3 * n` vertices
(`n ≥ 1`) can be partitioned into `3` disjoint trees `T₀, T₁, T₂`, each of size `n`, whose edges
all have length at most `2` in `T`. -/
theorem exists_tree_three_partition {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V = 3 * n) :
    ∃ sol : PBSTSolution V 3 n,
      ∀ c : Fin 3, ∀ x y : sol.verts c, (sol.tree c).Adj x y → T.dist x.1 y.1 ≤ 2 := by
  classical
  -- Helper to package 3 disjoint size-`n` trees into a `PBSTSolution V 3 n`.
  have mkSol : ∀ (R G B : Finset V) (TR : SimpleGraph R) (TG : SimpleGraph G) (TB : SimpleGraph B),
      Disjoint R G → Disjoint R B → Disjoint G B →
      R.card = n → G.card = n → B.card = n →
      TR.IsTree → TG.IsTree → TB.IsTree →
      (∀ x y : R, TR.Adj x y → T.dist x.1 y.1 ≤ 2) →
      (∀ x y : G, TG.Adj x y → T.dist x.1 y.1 ≤ 2) →
      (∀ x y : B, TB.Adj x y → T.dist x.1 y.1 ≤ 2) →
      ∃ sol : PBSTSolution V 3 n,
        ∀ c : Fin 3, ∀ x y : sol.verts c, (sol.tree c).Adj x y → T.dist x.1 y.1 ≤ 2 := by
    intro R G B TR TG TB hRG hRB hGB hRc hGc hBc hTR hTG hTB hdR hdG hdB
    let verts : Fin 3 → Finset V
      | ⟨0, _⟩ => R
      | ⟨1, _⟩ => G
      | ⟨2, _⟩ => B
    let tree : ∀ c : Fin 3, SimpleGraph (verts c)
      | ⟨0, _⟩ => TR
      | ⟨1, _⟩ => TG
      | ⟨2, _⟩ => TB
    refine ⟨⟨verts, tree, ?_, ?_, ?_⟩, ?_⟩
    · intro c; fin_cases c <;> assumption
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hRG
      · exact hRB
      · exact hRG.symm
      · exact absurd rfl hab
      · exact hGB
      · exact hRB.symm
      · exact hGB.symm
      · exact absurd rfl hab
    · intro c; fin_cases c <;> assumption
    · intro c; fin_cases c <;> assumption
  have hcard_ge2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨r₀, b₀, hr₀b₀, _, hr₀_child⟩ := exists_leaf_unique_child hT hcard_ge2
  -- Pick deepest node `v` with `|(rootedSubtree hT r₀ v)| ≥ n`.
  let heavy : Finset V := Finset.univ.filter fun w => n ≤ (rootedSubtree hT r₀ w).card
  have hr₀_heavy : r₀ ∈ heavy := by
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, rootedSubtree_root,
      Finset.card_univ, hcard]
    omega
  obtain ⟨v, hv_heavy, hv_max⟩ :=
    Finset.exists_max_image heavy (fun w => rootedDepth hT r₀ w) ⟨r₀, hr₀_heavy⟩
  have hv_ge : n ≤ (rootedSubtree hT r₀ v).card := (Finset.mem_filter.mp hv_heavy).2
  have hchild_lt : ∀ c ∈ childrenFinset hT r₀ v, (rootedSubtree hT r₀ c).card < n := by
    intro c hc
    by_contra hge
    push Not at hge
    have hle := hv_max c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hge⟩)
    have hcm := (mem_childrenFinset hT r₀ v c).mp hc
    have hpar := rootedDepth_parent hT r₀ hcm.1
    rw [hcm.2] at hpar
    omega
  have hvr₀ : v ≠ r₀ := by
    intro hv_eq
    rw [hv_eq] at hchild_lt
    have hb_ch : b₀ ∈ childrenFinset hT r₀ r₀ := by rw [hr₀_child]; simp
    have hlt := hchild_lt b₀ hb_ch
    have hdec := rootedSubtree_eq_insert_biUnion_children hT r₀ r₀
    rw [rootedSubtree_root, hr₀_child, Finset.singleton_biUnion] at hdec
    have hr₀_nb : r₀ ∉ rootedSubtree hT r₀ b₀ := by
      rw [mem_rootedSubtree, SimpleGraph.IsTree.pathTo_self,
        SimpleGraph.Walk.support_nil, List.mem_singleton]
      exact hr₀b₀.symm
    have hcard_b : (rootedSubtree hT r₀ b₀).card + 1 = Fintype.card V := by
      rw [← Finset.card_univ, hdec, Finset.card_insert_of_notMem hr₀_nb]
    omega
  -- Case 1: `|(rootedSubtree hT r₀ v)| = n`. Take `R = rootedSubtree hT r₀ v` and 2-split `Rᶜ`.
  by_cases hv_eq_n : (rootedSubtree hT r₀ v).card = n
  · set R : Finset V := rootedSubtree hT r₀ v
    have hR_tree : (T.induce (R : Set V)).IsTree := isTree_rootedSubtree hT r₀ hvr₀
    have hRc_tree : (T.induce ((Rᶜ : Finset V) : Set V)).IsTree :=
      isTree_compl_rootedSubtree hT r₀ hvr₀
    have hRc_card : Fintype.card ((Rᶜ : Finset V) : Set V) = n + n := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_compl, hv_eq_n, hcard]
      omega
    obtain ⟨r', b', _, _, hch'⟩ :=
      exists_leaf_unique_child hRc_tree (by rw [hRc_card]; omega)
    obtain ⟨G', B', TG', TB', hGB'_d, _, _, _, hG'_c, hB'_c, hTG', hTB', hdG', hdB'⟩ :=
      exists_tree_two_split hRc_tree hch' hn hn hRc_card
    let emb : ((Rᶜ : Finset V) : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let liftTree : ∀ (S' : Finset ((Rᶜ : Finset V) : Set V)) (TS' : SimpleGraph S'),
        TS'.IsTree →
        (∀ x y : S', TS'.Adj x y → (T.induce ((Rᶜ : Finset V) : Set V)).dist x.1 y.1 ≤ 2) →
        ∃ TS : SimpleGraph (S'.map emb), TS.IsTree ∧
          ∀ x y : ↥(S'.map emb), TS.Adj x y → T.dist x.1 y.1 ≤ 2 := by
      intro S' TS' hTS' hdS'
      let Sm : Finset V := S'.map emb
      let eqv : S' ≃ Sm :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
          left_inv := fun ⟨x, hx⟩ => by
            have hm : x.1 ∈ Sm := Finset.mem_map.mpr ⟨x, hx, rfl⟩
            exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hm).choose_spec.2)
          right_inv := fun ⟨y, hy⟩ => Subtype.ext (Finset.mem_map.mp hy).choose_spec.2 }
      obtain ⟨r1⟩ := hTS'.connected.nonempty
      let p : Sm → Sm := fun x => eqv (hTS'.parent r1 (eqv.symm x))
      have hpt : (SimpleGraph.parentGraph p).IsTree := by
        refine isTree_parentGraph_of_rank_lt (eqv r1) p
          (fun x => rootedDepth hTS' r1 (eqv.symm x)) (by simp [p]) ?_
        intro x hx
        have hne : eqv.symm x ≠ r1 := fun h => hx (eqv.symm.injective (by simp [h]))
        simp only [p, Equiv.symm_apply_apply]
        have hpar := rootedDepth_parent hTS' r1 hne
        omega
      refine ⟨SimpleGraph.parentGraph p, hpt, fun x y hxy => ?_⟩
      have hval : ∀ z : Sm, (eqv.symm z).1.1 = z.1 := fun z =>
        (Finset.mem_map.mp z.2).choose_spec.2
      have hstep : ∀ a : Sm, eqv.symm a ≠ r1 → T.dist a.1 (p a).1 ≤ 2 := by
        intro a ha
        have hadj : TS'.Adj (eqv.symm a) (hTS'.parent r1 (eqv.symm a)) := hTS'.adj_parent r1 ha
        have h1 := hdS' _ _ hadj
        have h2 := gdist_le_induce hRc_tree.connected (eqv.symm a).1 (hTS'.parent r1 (eqv.symm a)).1
        have hpa : (p a).1 = (hTS'.parent r1 (eqv.symm a)).1.1 := rfl
        rw [hval a] at h2
        rw [hpa]
        exact h2.trans h1
      rcases SimpleGraph.parentGraph_adj.mp hxy with ⟨hne, hEq | hEq⟩
      · subst hEq
        have hx : eqv.symm x ≠ r1 := fun h => hne (by
          simp only [p, h, hTS'.parent_self]; exact (eqv.eq_symm_apply.mp h.symm).symm)
        exact hstep x hx
      · subst hEq
        rw [SimpleGraph.dist_comm]
        have hy : eqv.symm y ≠ r1 := fun h => hne (by
          simp only [p, h, hTS'.parent_self]; exact eqv.eq_symm_apply.mp h.symm)
        exact hstep y hy
    obtain ⟨TG, hTG, hdG⟩ := liftTree G' TG' hTG' hdG'
    obtain ⟨TB, hTB, hdB⟩ := liftTree B' TB' hTB' hdB'
    refine mkSol R (G'.map emb) (B'.map emb) (T.induce (R : Set V)) TG TB ?_ ?_ ?_
      hv_eq_n (by rw [Finset.card_map, hG'_c]) (by rw [Finset.card_map, hB'_c])
      hR_tree hTG hTB (fun x y hxy => (gdist_one hT.connected hxy).le.trans (by omega)) hdG hdB
    · rw [Finset.disjoint_left]; intro x hxR hxG
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxG
      exact Finset.mem_compl.mp y.2 hxR
    · rw [Finset.disjoint_left]; intro x hxR hxB
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxB
      exact Finset.mem_compl.mp y.2 hxR
    · rw [Finset.disjoint_left]; intro x hxG hxB
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hxG
      obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_map.mp hxB
      exact Finset.disjoint_left.mp hGB'_d hy₁ ((Subtype.ext hEq.symm : y₁ = y₂) ▸ hy₂)
  -- Case 2: `|(rootedSubtree hT r₀ v)| > n`.
  have hv_gt : n < (rootedSubtree hT r₀ v).card := by omega
  let cs : List V := (childrenFinset hT r₀ v).toList
  have hcs_nd : cs.Nodup := Finset.nodup_toList _
  have hcs_ch : ∀ u ∈ cs, u ∈ childrenFinset hT r₀ v := fun u hu => (Finset.mem_toList.mp hu)
  have hsub_v_eq : rootedSubtree hT r₀ v =
      insert v (cs.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅) := by
    rw [rootedSubtree_eq_insert_biUnion_children hT r₀ v]
    congr 1
    ext x
    rw [Finset.mem_biUnion, mem_foldr_subtrees hT r₀ cs x]
    simp [cs]
  have hv_nfold : v ∉ cs.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅ := by
    rw [mem_foldr_subtrees hT r₀ cs v]
    rintro ⟨u, hu, hvu⟩
    have hcm := (mem_childrenFinset hT r₀ v u).mp (hcs_ch u hu)
    have hle := rootedDepth_le_of_mem_pathTo hT r₀ ((mem_rootedSubtree hT r₀ u v).mp hvu)
    have hpar := rootedDepth_parent hT r₀ hcm.1
    rw [hcm.2] at hpar
    omega
  have hcs_sum : (cs.map fun u => (rootedSubtree hT r₀ u).card).sum =
      (rootedSubtree hT r₀ v).card - 1 := by
    have hbi_eq : cs.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅ =
        (childrenFinset hT r₀ v).biUnion fun u => rootedSubtree hT r₀ u := by
      ext x
      rw [mem_foldr_subtrees hT r₀ cs x, Finset.mem_biUnion]
      simp [cs]
    have hcard_f : (cs.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅).card =
        (cs.map fun u => (rootedSubtree hT r₀ u).card).sum := by
      rw [hbi_eq, Finset.card_biUnion (fun a ha b hb hab =>
        disjoint_rootedSubtree_children hT r₀ v ha hb hab)]
      simp only [Finset.sum_eq_multiset_sum, cs, ← Finset.coe_toList, Multiset.map_coe,
        Multiset.sum_coe]
    have hc_v : (rootedSubtree hT r₀ v).card =
        (cs.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅).card + 1 := by
      rw [hsub_v_eq, Finset.card_insert_of_notMem hv_nfold]
    omega
  -- Split `cs = pre ++ u_j :: suf` at the first child `u_j` reaching sum `≥ n`.
  obtain ⟨pre, suf, uj, hcs_split, hpre_lt, hpre_ge⟩ :=
    exists_prefix_split_children hT r₀ v cs hcs_nd hcs_ch (n := n) (s₀ := 0) (by omega) (by omega)
  simp only [zero_add] at hpre_lt hpre_ge
  have hpre_nd : pre.Nodup := by
    rw [hcs_split, List.nodup_append] at hcs_nd; exact hcs_nd.1
  have hsuf_nd : suf.Nodup := by
    rw [hcs_split, List.nodup_append] at hcs_nd; exact (List.nodup_cons.mp hcs_nd.2.1).2
  have huj_ch : uj ∈ childrenFinset hT r₀ v :=
    hcs_ch uj (by rw [hcs_split]; simp)
  have hpre_ch : ∀ u ∈ pre, u ∈ childrenFinset hT r₀ v :=
    fun u hu => hcs_ch u (by rw [hcs_split]; simp [hu])
  have hsuf_ch : ∀ u ∈ suf, u ∈ childrenFinset hT r₀ v :=
    fun u hu => hcs_ch u (by rw [hcs_split]; simp [hu])
  have huj_npre : uj ∉ pre := by
    rw [hcs_split, List.nodup_append] at hcs_nd
    exact fun h => hcs_nd.2.2 uj h uj List.mem_cons_self rfl
  have huj_nsuf : uj ∉ suf := by
    rw [hcs_split, List.nodup_append] at hcs_nd
    exact (List.nodup_cons.mp hcs_nd.2.1).1
  have hpre_suf_disj : ∀ u ∈ pre, u ∉ suf := by
    rw [hcs_split, List.nodup_append] at hcs_nd
    exact fun u hu hus => hcs_nd.2.2 u hu u (List.mem_cons_of_mem _ hus) rfl
  -- Split `U_j^v` into `T''_j` (containing `v`) and `T'_j` (containing `u_j`, size `n'_1`).
  set n₁' : ℕ := n - (pre.map fun c => (rootedSubtree hT r₀ c).card).sum
  set n₂' : ℕ := (rootedSubtree hT r₀ uj).card + 1 - n₁'
  have hn₁'_pos : 1 ≤ n₁' := by omega
  have hn₂'_pos : 1 ≤ n₂' := by omega
  have hsplit_card : (rootedSubtree hT r₀ uj).card + 1 = n₂' + n₁' := by omega
  obtain ⟨T''j, T'j, GT''j, GT'j, hTj_disj, hTj_union, hv_T''j, huj_T'j, hT''j_c, hT'j_c,
    hGT''j, hGT'j, hdT''j, hdT'j⟩ :=
    exists_child_subtree_split hT r₀ v uj huj_ch hn₂'_pos hn₁'_pos hsplit_card
  have hT'j_sub_Uj : T'j ⊆ rootedSubtree hT r₀ uj := by
    intro x hx
    have hx_in : x ∈ insert v (rootedSubtree hT r₀ uj) := hTj_union ▸ Finset.mem_union_right _ hx
    exact (Finset.mem_insert.mp hx_in).resolve_left
      (fun h => Finset.disjoint_left.mp hTj_disj (h ▸ hv_T''j) hx)
  have hT''j_sub : T''j ⊆ insert v (rootedSubtree hT r₀ uj) := fun x hx =>
    hTj_union ▸ Finset.mem_union_left _ hx
  have hT''j_lt_n : T''j.card < n := by
    have huj_lt := hchild_lt uj huj_ch
    omega
  -- Distance between any two children of `v` is `≤ 2`, and child to `v` is `1`.
  have hdist_ch_v : ∀ u ∈ childrenFinset hT r₀ v, T.dist u v = 1 := fun u hu => by
    have hcm := (mem_childrenFinset hT r₀ v u).mp hu
    exact gdist_one hT.connected (hcm.2 ▸ hT.adj_parent r₀ hcm.1)
  have hdist_ch_ch : ∀ u₁ ∈ childrenFinset hT r₀ v, ∀ u₂ ∈ childrenFinset hT r₀ v,
      T.dist u₁ u₂ ≤ 2 := fun u₁ h₁ u₂ h₂ => by
    have d1 := hdist_ch_v u₁ h₁
    have d2 := hdist_ch_v u₂ h₂
    have htri := gdist_tri hT.connected u₁ v u₂
    rw [SimpleGraph.dist_comm (u := v) (v := u₂)] at htri
    omega
  -- Form tree `R` by gluing `pre` onto `T'_j` at `u_j`.
  have hdisj_T'j_pre : ∀ u ∈ pre, Disjoint T'j (rootedSubtree hT r₀ u) := fun u hu =>
    (disjoint_rootedSubtree_children hT r₀ v huj_ch (hpre_ch u hu)
      (fun h => huj_npre (h ▸ hu))).mono_left hT'j_sub_Uj
  set R : Finset V := T'j ∪ pre.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅
  obtain ⟨hR_card_eq, TR, hTR, hdR⟩ :=
    exists_glue_child_subtrees hT r₀ v hGT'j huj_T'j hdT'j pre hpre_nd hpre_ch hdisj_T'j_pre
      (fun u hu => hdist_ch_ch uj huj_ch u (hpre_ch u hu))
  have hR_card : R.card = n := by rw [hR_card_eq, hT'j_c]; omega
  -- Form the remaining subtree at `v`: `S_v := T''_j ∪ ⋃_{u ∈ suf} U_u`.
  have hdisj_T''j_suf : ∀ u ∈ suf, Disjoint T''j (rootedSubtree hT r₀ u) := by
    intro u hu
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx_in := hT''j_sub hx1
    rcases Finset.mem_insert.mp hx_in with hxv | hxU
    · exact hv_nfold ((mem_foldr_subtrees hT r₀ cs v).mpr
        ⟨u, by rw [hcs_split]; simp [hu], hxv ▸ hx2⟩)
    · exact Finset.disjoint_left.mp
        (disjoint_rootedSubtree_children hT r₀ v huj_ch (hsuf_ch u hu)
          (fun h => huj_nsuf (h ▸ hu))) hxU hx2
  set Sv : Finset V := T''j ∪ suf.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅
  obtain ⟨hSv_card_eq, TSv, hTSv, hdSv⟩ :=
    exists_glue_child_subtrees hT r₀ v hGT''j hv_T''j hdT''j suf hsuf_nd hsuf_ch hdisj_T''j_suf
      (fun u hu => by rw [SimpleGraph.dist_comm, hdist_ch_v u (hsuf_ch u hu)]; omega)
  change Sv.card = T''j.card + (suf.map fun u => (rootedSubtree hT r₀ u).card).sum at hSv_card_eq
  -- Verify `R` and `Sv` partition `rootedSubtree hT r₀ v`.
  have hR_Sv_disj : Disjoint R Sv := by
    rw [Finset.disjoint_left]
    intro x hxR hxSv
    rcases Finset.mem_union.mp hxR with hxT' | hxPre <;>
    rcases Finset.mem_union.mp hxSv with hxT'' | hxSuf
    · exact Finset.disjoint_left.mp hTj_disj hxT'' hxT'
    · obtain ⟨u, hu, hxu⟩ := (mem_foldr_subtrees hT r₀ suf x).mp hxSuf
      exact Finset.disjoint_left.mp
        ((disjoint_rootedSubtree_children hT r₀ v huj_ch (hsuf_ch u hu)
          (fun h => huj_nsuf (h ▸ hu))).mono_left hT'j_sub_Uj) hxT' hxu
    · obtain ⟨u, hu, hxu⟩ := (mem_foldr_subtrees hT r₀ pre x).mp hxPre
      have hx_in := hT''j_sub hxT''
      rcases Finset.mem_insert.mp hx_in with hxv | hxU
      · exact hv_nfold ((mem_foldr_subtrees hT r₀ cs v).mpr
          ⟨u, by rw [hcs_split]; simp [hu], hxv ▸ hxu⟩)
      · exact Finset.disjoint_left.mp
          (disjoint_rootedSubtree_children hT r₀ v huj_ch (hpre_ch u hu)
            (fun h => huj_npre (h ▸ hu))) hxU hxu
    · obtain ⟨u₁, hu₁, hxu₁⟩ := (mem_foldr_subtrees hT r₀ pre x).mp hxPre
      obtain ⟨u₂, hu₂, hxu₂⟩ := (mem_foldr_subtrees hT r₀ suf x).mp hxSuf
      exact Finset.disjoint_left.mp
        (disjoint_rootedSubtree_children hT r₀ v (hpre_ch u₁ hu₁) (hsuf_ch u₂ hu₂)
          (fun h => hpre_suf_disj u₁ hu₁ (h ▸ hu₂))) hxu₁ hxu₂
  have hR_Sv_union : R ∪ Sv = rootedSubtree hT r₀ v := by
    ext x
    rw [hsub_v_eq, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_insert,
      mem_foldr_subtrees hT r₀ pre, mem_foldr_subtrees hT r₀ suf, mem_foldr_subtrees hT r₀ cs]
    constructor
    · rintro ((hxT' | ⟨u, hu, hxu⟩) | (hxT'' | ⟨u, hu, hxu⟩))
      · exact Or.inr ⟨uj, by rw [hcs_split]; simp, hT'j_sub_Uj hxT'⟩
      · exact Or.inr ⟨u, by rw [hcs_split]; simp [hu], hxu⟩
      · rcases Finset.mem_insert.mp (hT''j_sub hxT'') with rfl | hxU
        · exact Or.inl rfl
        · exact Or.inr ⟨uj, by rw [hcs_split]; simp, hxU⟩
      · exact Or.inr ⟨u, by rw [hcs_split]; simp [hu], hxu⟩
    · rintro (rfl | ⟨u, hu, hxu⟩)
      · exact Or.inr (Or.inl hv_T''j)
      · rw [hcs_split, List.mem_append, List.mem_cons] at hu
        rcases hu with hpre_m | rfl | hsuf_m
        · exact Or.inl (Or.inr ⟨u, hpre_m, hxu⟩)
        · have hx_in : x ∈ T''j ∪ T'j := hTj_union.symm ▸ Finset.mem_insert_of_mem hxu
          rcases Finset.mem_union.mp hx_in with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inl (Or.inl h2)
        · exact Or.inr (Or.inr ⟨u, hsuf_m, hxu⟩)
  have hR_sub_v : R ⊆ rootedSubtree hT r₀ v := fun x hx => hR_Sv_union ▸ Finset.mem_union_left _ hx
  have hSv_sub_v : Sv ⊆ rootedSubtree hT r₀ v := fun x hx =>
    hR_Sv_union ▸ Finset.mem_union_right _ hx
  -- Now branch on `Sv.card` vs `n` (`main.tex:521-528`).
  rcases lt_trichotomy Sv.card n with hSv_lt | hSv_eq | hSv_gt
  · -- **Subcase `N'(v) < n` (`main.tex:524`)**: walk up from `v` to first `w` with `N'(w) ≥ n`.
    let anc : Finset V := Finset.univ.filter fun w =>
      v ∈ rootedSubtree hT r₀ w ∧ n ≤ (rootedSubtree hT r₀ w \ R).card
    have hr₀_anc : r₀ ∈ anc := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, by simp [rootedSubtree_root], ?_⟩
      rw [rootedSubtree_root, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        hR_card, hcard]
      omega
    obtain ⟨w, hw_anc, hw_max⟩ :=
      Finset.exists_max_image anc (fun x => rootedDepth hT r₀ x) ⟨r₀, hr₀_anc⟩
    obtain ⟨hv_sub_w, hw_ge⟩ := (Finset.mem_filter.mp hw_anc).2
    have hw_ne_v : w ≠ v := by
      intro hwv
      rw [hwv] at hw_ge
      have hdiff : rootedSubtree hT r₀ v \ R = Sv := by
        rw [← hR_Sv_union, Finset.union_sdiff_cancel_left hR_Sv_disj]
      rw [hdiff] at hw_ge
      omega
    have hw_ne_r₀ : w ≠ r₀ := by
      intro hwr
      have hb_sub : v ∈ rootedSubtree hT r₀ b₀ := by
        have hdec := rootedSubtree_eq_insert_biUnion_children hT r₀ r₀
        rw [rootedSubtree_root, hr₀_child, Finset.singleton_biUnion] at hdec
        have hv_in : v ∈ insert r₀ (rootedSubtree hT r₀ b₀) := hdec ▸ Finset.mem_univ v
        exact (Finset.mem_insert.mp hv_in).resolve_left hvr₀
      have hR_sub_b : R ⊆ rootedSubtree hT r₀ b₀ := by
        intro x hx
        have h1 := (mem_rootedSubtree hT r₀ v x).mp (hR_sub_v hx)
        have h2 := (mem_rootedSubtree hT r₀ b₀ v).mp hb_sub
        have hdrop := hT.eq_pathTo r₀ ((hT.isPath_pathTo r₀ x).dropUntil h1)
        exact (mem_rootedSubtree hT r₀ b₀ x).mpr
          (SimpleGraph.Walk.support_dropUntil_subset_support _ h1 (hdrop.symm ▸ h2))
      have hb_card_eq : (rootedSubtree hT r₀ b₀).card = 3 * n - 1 := by
        have hdec := rootedSubtree_eq_insert_biUnion_children hT r₀ r₀
        rw [rootedSubtree_root, hr₀_child, Finset.singleton_biUnion] at hdec
        have hr₀_nb : r₀ ∉ rootedSubtree hT r₀ b₀ := by
          rw [mem_rootedSubtree, SimpleGraph.IsTree.pathTo_self,
            SimpleGraph.Walk.support_nil, List.mem_singleton]
          exact hr₀b₀.symm
        have hc : (rootedSubtree hT r₀ b₀).card + 1 = Fintype.card V := by
          rw [← Finset.card_univ, hdec, Finset.card_insert_of_notMem hr₀_nb]
        omega
      have hb_anc : b₀ ∈ anc := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb_sub, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR_sub_b, hR_card, hb_card_eq]
        omega
      have hle := hw_max b₀ hb_anc
      have hb_dep : rootedDepth hT r₀ b₀ = 1 := by
        have hcm := (mem_childrenFinset hT r₀ r₀ b₀).mp (by rw [hr₀_child]; simp)
        have hpar := rootedDepth_parent hT r₀ hcm.1
        rw [hcm.2, rootedDepth_self] at hpar; omega
      rw [hwr, rootedDepth_self, hb_dep] at hle
      omega
    -- Find the unique child `w₁` of `w` whose subtree contains `v`.
    have hw₁_ex : ∃ w₁ ∈ childrenFinset hT r₀ w, v ∈ rootedSubtree hT r₀ w₁ := by
      have hdec := rootedSubtree_eq_insert_biUnion_children hT r₀ w
      rw [hdec, Finset.mem_insert, Finset.mem_biUnion] at hv_sub_w
      exact hv_sub_w.resolve_left (Ne.symm hw_ne_v)
    obtain ⟨w₁, hw₁_ch, hv_sub_w₁⟩ := hw₁_ex
    have hw₁_lt : (rootedSubtree hT r₀ w₁ \ R).card < n := by
      by_contra hge
      push Not at hge
      have hle := hw_max w₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hv_sub_w₁, hge⟩)
      have hcm := (mem_childrenFinset hT r₀ w w₁).mp hw₁_ch
      have hpar := rootedDepth_parent hT r₀ hcm.1
      rw [hcm.2] at hpar
      omega
    have hR_sub_w₁ : R ⊆ rootedSubtree hT r₀ w₁ := by
      intro x hx
      have h1 := (mem_rootedSubtree hT r₀ v x).mp (hR_sub_v hx)
      have h2 := (mem_rootedSubtree hT r₀ w₁ v).mp hv_sub_w₁
      have hdrop := hT.eq_pathTo r₀ ((hT.isPath_pathTo r₀ x).dropUntil h1)
      exact (mem_rootedSubtree hT r₀ w₁ x).mpr
        (SimpleGraph.Walk.support_dropUntil_subset_support _ h1 (hdrop.symm ▸ h2))
    have hSv_sub_w₁ : Sv ⊆ rootedSubtree hT r₀ w₁ := by
      intro x hx
      have h1 := (mem_rootedSubtree hT r₀ v x).mp (hSv_sub_v hx)
      have h2 := (mem_rootedSubtree hT r₀ w₁ v).mp hv_sub_w₁
      have hdrop := hT.eq_pathTo r₀ ((hT.isPath_pathTo r₀ x).dropUntil h1)
      exact (mem_rootedSubtree hT r₀ w₁ x).mpr
        (SimpleGraph.Walk.support_dropUntil_subset_support _ h1 (hdrop.symm ▸ h2))
    -- Build a tree `TW₁'` on `W₁' := rootedSubtree hT r₀ w₁ \ R` (containing `w₁`, `T.dist ≤ 2`).
    have hsub_antisymm : ∀ a b : V,
        a ∈ rootedSubtree hT r₀ b → b ∈ rootedSubtree hT r₀ a → a = b := by
      intro a b hab hba
      have hm1 := (mem_rootedSubtree hT r₀ b a).mp hab
      have hm2 := (mem_rootedSubtree hT r₀ a b).mp hba
      have hdrop1 := hT.eq_pathTo r₀ ((hT.isPath_pathTo r₀ a).dropUntil hm1)
      have hdrop2 := hT.eq_pathTo r₀ ((hT.isPath_pathTo r₀ b).dropUntil hm2)
      have hlen1 := congrArg SimpleGraph.Walk.length
        (SimpleGraph.Walk.take_spec (hT.pathTo r₀ a) hm1)
      have hlen2 := congrArg SimpleGraph.Walk.length
        (SimpleGraph.Walk.take_spec (hT.pathTo r₀ b) hm2)
      rw [SimpleGraph.Walk.length_append, hdrop1] at hlen1
      rw [SimpleGraph.Walk.length_append, hdrop2] at hlen2
      exact SimpleGraph.Walk.eq_of_length_eq_zero (by omega :
        ((hT.pathTo r₀ a).takeUntil b hm1).length = 0)
    set W₁' : Finset V := rootedSubtree hT r₀ w₁ \ R
    have hw₁_W₁' : w₁ ∈ W₁' := by
      refine Finset.mem_sdiff.mpr ⟨self_mem_rootedSubtree hT r₀ w₁, fun h => ?_⟩
      have hEq : v = w₁ := hsub_antisymm v w₁ hv_sub_w₁ (hR_sub_v h)
      exact Finset.disjoint_left.mp hR_Sv_disj h (hEq ▸ Finset.mem_union_left _ hv_T''j)
    have hTW₁'_ex : ∃ TW₁' : SimpleGraph W₁', TW₁'.IsTree ∧
        ∀ x y : W₁', TW₁'.Adj x y → T.dist x.1 y.1 ≤ 2 := by
      by_cases hvw₁ : v = w₁
      · have hEq : W₁' = Sv := by
          dsimp only [W₁']
          rw [← hvw₁, ← hR_Sv_union, Finset.union_sdiff_cancel_left hR_Sv_disj]
        rw [hEq]
        exact ⟨TSv, hTSv, hdSv⟩
      · -- `W₁'` is disjoint union of `Sv` (root `v`) and `U_top` (contains `parent r₀ v`).
        set U_top : Finset V := rootedSubtree hT r₀ w₁ \ rootedSubtree hT r₀ v
        have hpv_top : hT.parent r₀ v ∈ U_top := by
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have hm := (mem_rootedSubtree hT r₀ w₁ v).mp hv_sub_w₁
            rw [pathTo_eq_cons_parent hT r₀ hvr₀, SimpleGraph.Walk.support_cons,
              List.mem_cons] at hm
            exact (mem_rootedSubtree hT r₀ w₁ _).mpr (hm.resolve_left (Ne.symm hvw₁))
          · rw [mem_rootedSubtree]
            intro hmem
            have hle := rootedDepth_le_of_mem_pathTo hT r₀ hmem
            have hpar := rootedDepth_parent hT r₀ hvr₀
            omega
        have hUtop_tree : (T.induce (U_top : Set V)).IsTree := by
          have hw₁_top : w₁ ∈ U_top :=
            Finset.mem_sdiff.mpr ⟨self_mem_rootedSubtree hT r₀ w₁,
              fun h => hvw₁ (hsub_antisymm v w₁ hv_sub_w₁ h)⟩
          have hw₁_ne_r0 : ∀ z ∈ rootedSubtree hT r₀ w₁, z ≠ r₀ := by
            intro z hz hzr
            rw [hzr] at hz
            have hmem := (mem_rootedSubtree hT r₀ w₁ r₀).mp hz
            rw [SimpleGraph.IsTree.pathTo_self, SimpleGraph.Walk.support_nil,
              List.mem_singleton] at hmem
            exact (mem_childrenFinset hT r₀ w w₁).mp hw₁_ch |>.1 hmem
          let p : U_top → U_top := fun x =>
            if hx : x.1 = w₁ then ⟨w₁, hw₁_top⟩
            else
              have hx_sub := (Finset.mem_sdiff.mp x.2).1
              have hxr : x.1 ≠ r₀ := hw₁_ne_r0 x.1 hx_sub
              have hp_w₁ : hT.parent r₀ x.1 ∈ rootedSubtree hT r₀ w₁ := by
                have hm := (mem_rootedSubtree hT r₀ w₁ x.1).mp hx_sub
                rw [pathTo_eq_cons_parent hT r₀ hxr, SimpleGraph.Walk.support_cons,
                  List.mem_cons] at hm
                exact (mem_rootedSubtree hT r₀ w₁ _).mpr (hm.resolve_left (Ne.symm hx))
              have hp_nv : hT.parent r₀ x.1 ∉ rootedSubtree hT r₀ v := fun hm =>
                (Finset.mem_sdiff.mp x.2).2 (by
                  rw [mem_rootedSubtree, pathTo_eq_cons_parent hT r₀ hxr,
                    SimpleGraph.Walk.support_cons]
                  exact List.mem_cons_of_mem _ ((mem_rootedSubtree hT r₀ v _).mp hm))
              ⟨hT.parent r₀ x.1, Finset.mem_sdiff.mpr ⟨hp_w₁, hp_nv⟩⟩
          have hpt : (SimpleGraph.parentGraph p).IsTree := by
            refine isTree_parentGraph_of_rank_lt ⟨w₁, hw₁_top⟩ p (fun x => rootedDepth hT r₀ x.1)
              (by simp [p]) ?_
            intro x hx
            have hxw : x.1 ≠ w₁ := fun h => hx (Subtype.ext h)
            have hxr : x.1 ≠ r₀ := hw₁_ne_r0 x.1 (Finset.mem_sdiff.mp x.2).1
            simp only [p, hxw, ↓reduceDIte]
            have hpar := rootedDepth_parent hT r₀ hxr
            omega
          have hEq : T.induce (U_top : Set V) = SimpleGraph.parentGraph p := by
            ext x y
            simp only [SimpleGraph.induce_adj, SimpleGraph.parentGraph_adj, hT.adj_iff_parent r₀]
            constructor
            · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
              · have hxw : x.1 ≠ w₁ := by
                  intro hxw_eq
                  have hy_sub := (Finset.mem_sdiff.mp y.2).1
                  have hle := rootedDepth_le_of_mem_pathTo hT r₀
                    ((mem_rootedSubtree hT r₀ w₁ y.1).mp hy_sub)
                  have hpar := rootedDepth_parent hT r₀ hx
                  rw [hpx, hxw_eq] at hpar; omega
                refine ⟨fun hEq => (hT.adj_parent r₀ hx).ne
                  (hpx.trans (congrArg Subtype.val hEq).symm).symm, Or.inl (Subtype.ext ?_)⟩
                simp only [p, hxw, ↓reduceDIte]; exact hpx
              · have hyw : y.1 ≠ w₁ := by
                  intro hyw_eq
                  have hx_sub := (Finset.mem_sdiff.mp x.2).1
                  have hle := rootedDepth_le_of_mem_pathTo hT r₀
                    ((mem_rootedSubtree hT r₀ w₁ x.1).mp hx_sub)
                  have hpar := rootedDepth_parent hT r₀ hy
                  rw [hpy, hyw_eq] at hpar; omega
                refine ⟨fun hEq => (hT.adj_parent r₀ hy).ne
                  (hpy.trans (congrArg Subtype.val hEq)).symm, Or.inr (Subtype.ext ?_)⟩
                simp only [p, hyw, ↓reduceDIte]; exact hpy
            · rintro ⟨hne, h1 | h2⟩
              · have hxw : x.1 ≠ w₁ := fun h => hne (by
                  rw [← h1]; apply Subtype.ext; simp [p, h])
                exact Or.inl ⟨hw₁_ne_r0 x.1 (Finset.mem_sdiff.mp x.2).1, by
                  have := congrArg Subtype.val h1; simpa [p, hxw] using this⟩
              · have hyw : y.1 ≠ w₁ := fun h => hne (by
                  rw [← h2]; apply Subtype.ext; simp [p, h])
                exact Or.inr ⟨hw₁_ne_r0 y.1 (Finset.mem_sdiff.mp y.2).1, by
                  have := congrArg Subtype.val h2; simpa [p, hyw] using this⟩
          rw [hEq]
          exact hpt
        have hdisj_top_Sv : Disjoint U_top Sv :=
          Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (hSv_sub_v h2)
        have hunion_W₁' : U_top ∪ Sv = W₁' := by
          ext x
          simp only [U_top, W₁', Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxw, hxv⟩ | hxSv)
            · exact ⟨hxw, fun hxR => hxv (hR_sub_v hxR)⟩
            · exact ⟨hSv_sub_w₁ hxSv, fun hxR => Finset.disjoint_left.mp hR_Sv_disj hxR hxSv⟩
          · rintro ⟨hxw, hxR⟩
            by_cases hxv : x ∈ rootedSubtree hT r₀ v
            · rw [← hR_Sv_union, Finset.mem_union] at hxv
              exact Or.inr (hxv.resolve_left hxR)
            · exact Or.inl ⟨hxw, hxv⟩
        have hbr : T.dist (hT.parent r₀ v) v ≤ 2 := by
          rw [SimpleGraph.dist_comm, gdist_one hT.connected (hT.adj_parent r₀ hvr₀)]; omega
        rw [← hunion_W₁']
        exact exists_tree_glue_disjoint hUtop_tree hTSv hdisj_top_Sv hpv_top
          (Finset.mem_union_left _ hv_T''j) hbr
          (fun x y hxy => (gdist_one hT.connected hxy).le.trans (by omega)) hdSv
    obtain ⟨TW₁', hTW₁', hdW₁'⟩ := hTW₁'_ex
    -- Remaining untouched children of `w`: `ws := ((childrenFinset hT r₀ w).erase w₁).toList`.
    let ws : List V := ((childrenFinset hT r₀ w).erase w₁).toList
    have hws_nd : ws.Nodup := Finset.nodup_toList _
    have hws_ch : ∀ c ∈ ws, c ∈ childrenFinset hT r₀ w := fun c hc =>
      Finset.mem_of_mem_erase (Finset.mem_toList.mp hc)
    have hws_ne_w₁ : ∀ c ∈ ws, c ≠ w₁ := fun c hc =>
      (Finset.mem_erase.mp (Finset.mem_toList.mp hc)).1
    have hsub_w_sdiff : rootedSubtree hT r₀ w \ R =
        insert w (W₁' ∪ ws.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅) := by
      ext x
      have hw_nR : w ∉ R := fun h => by
        have hw_w₁ := hR_sub_w₁ h
        have hcm := (mem_childrenFinset hT r₀ w w₁).mp hw₁_ch
        have hle := rootedDepth_le_of_mem_pathTo hT r₀ ((mem_rootedSubtree hT r₀ w₁ w).mp hw_w₁)
        have hpar := rootedDepth_parent hT r₀ hcm.1
        rw [hcm.2] at hpar; omega
      rw [Finset.mem_sdiff, rootedSubtree_eq_insert_biUnion_children hT r₀ w,
        Finset.mem_insert, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_union (s := W₁'), mem_foldr_subtrees hT r₀ ws]
      change (x = w ∨ ∃ a ∈ childrenFinset hT r₀ w, x ∈ rootedSubtree hT r₀ a) ∧ x ∉ R ↔
        x = w ∨ (x ∈ rootedSubtree hT r₀ w₁ \ R ∨ ∃ u ∈ ws, x ∈ rootedSubtree hT r₀ u)
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨rfl | ⟨c, hc, hxc⟩, hxR⟩
        · exact Or.inl rfl
        · by_cases hcw₁ : c = w₁
          · subst hcw₁; exact Or.inr (Or.inl ⟨hxc, hxR⟩)
          · exact Or.inr (Or.inr ⟨c, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hcw₁, hc⟩), hxc⟩)
      · rintro (rfl | ⟨hxw₁, hxR⟩ | ⟨c, hc, hxc⟩)
        · exact ⟨Or.inl rfl, hw_nR⟩
        · exact ⟨Or.inr ⟨w₁, hw₁_ch, hxw₁⟩, hxR⟩
        · refine ⟨Or.inr ⟨c, hws_ch c hc, hxc⟩, fun hxR => ?_⟩
          exact Finset.disjoint_left.mp
            (disjoint_rootedSubtree_children hT r₀ w (hws_ch c hc) hw₁_ch (hws_ne_w₁ c hc))
            hxc (hR_sub_w₁ hxR)
    have hdisj_W₁'_ws : ∀ c ∈ ws, Disjoint W₁' (rootedSubtree hT r₀ c) := fun c hc =>
      (disjoint_rootedSubtree_children hT r₀ w hw₁_ch (hws_ch c hc)
        (hws_ne_w₁ c hc).symm).mono_left Finset.sdiff_subset
    have hw_nW₁' : w ∉ W₁' := fun h => by
      have hcm := (mem_childrenFinset hT r₀ w w₁).mp hw₁_ch
      have hle := rootedDepth_le_of_mem_pathTo hT r₀
        ((mem_rootedSubtree hT r₀ w₁ w).mp (Finset.mem_sdiff.mp h).1)
      have hpar := rootedDepth_parent hT r₀ hcm.1
      rw [hcm.2] at hpar; omega
    have hw_nws : w ∉ ws.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅ := by
      rw [mem_foldr_subtrees hT r₀ ws w]
      rintro ⟨c, hc, hwc⟩
      have hcm := (mem_childrenFinset hT r₀ w c).mp (hws_ch c hc)
      have hle := rootedDepth_le_of_mem_pathTo hT r₀ ((mem_rootedSubtree hT r₀ c w).mp hwc)
      have hpar := rootedDepth_parent hT r₀ hcm.1
      rw [hcm.2] at hpar; omega
    have hdist_wch : ∀ c ∈ childrenFinset hT r₀ w, T.dist c w = 1 := fun c hc => by
      have hcm := (mem_childrenFinset hT r₀ w c).mp hc
      exact gdist_one hT.connected (hcm.2 ▸ hT.adj_parent r₀ hcm.1)
    have hdist_wch_wch : ∀ c₁ ∈ childrenFinset hT r₀ w, ∀ c₂ ∈ childrenFinset hT r₀ w,
        T.dist c₁ c₂ ≤ 2 := fun c₁ h₁ c₂ h₂ => by
      have d1 := hdist_wch c₁ h₁; have d2 := hdist_wch c₂ h₂
      have htri := gdist_tri hT.connected c₁ w c₂
      rw [SimpleGraph.dist_comm (u := w) (v := c₂)] at htri; omega
    -- Sub-subcase: `(rootedSubtree hT r₀ w \ R).card = n`.
    by_cases hw_eq_n : (rootedSubtree hT r₀ w \ R).card = n
    · -- `G = rootedSubtree hT r₀ w \ R` (glued at `w`), `B = (rootedSubtree hT r₀ w)ᶜ`.
      set G : Finset V := rootedSubtree hT r₀ w \ R
      set B : Finset V := (rootedSubtree hT r₀ w)ᶜ
      have hB_tree : (T.induce (B : Set V)).IsTree := isTree_compl_rootedSubtree hT r₀ hw_ne_r₀
      have hR_sub_w : R ⊆ rootedSubtree hT r₀ w := by
        intro x hx
        rw [rootedSubtree_eq_insert_biUnion_children hT r₀ w, Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨w₁, hw₁_ch, hR_sub_w₁ hx⟩
      have hB_card : B.card = n := by
        have hle : R.card ≤ (rootedSubtree hT r₀ w).card := Finset.card_le_card hR_sub_w
        have hleV : (rootedSubtree hT r₀ w).card ≤ Fintype.card V := Finset.card_le_univ _
        have h1 : G.card = (rootedSubtree hT r₀ w).card - R.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR_sub_w]
        rw [Finset.card_compl, hcard]; omega
      -- Build `TG` on `G`: glue `{w}`, `W₁'` (via `w₁`), and `ws` onto `w`.
      have hT_sing : (⊥ : SimpleGraph ({w} : Finset V)).IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨⟨fun a b => by
          have : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans
            (Finset.mem_singleton.mp b.2).symm)
          rw [this]⟩, by simp⟩
      have hdisj_w_W₁' : Disjoint ({w} : Finset V) W₁' :=
        Finset.disjoint_singleton_left.mpr hw_nW₁'
      obtain ⟨T_wW₁, hT_wW₁, hd_wW₁⟩ :=
        exists_tree_glue_disjoint hT_sing hTW₁' hdisj_w_W₁' (Finset.mem_singleton_self w) hw₁_W₁'
          (by rw [SimpleGraph.dist_comm, hdist_wch w₁ hw₁_ch]; omega)
          (fun _ _ h => False.elim h) hdW₁'
      have hdisj_wW₁_ws : ∀ c ∈ ws, Disjoint ({w} ∪ W₁') (rootedSubtree hT r₀ c) := fun c hc =>
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_singleton_left.mpr fun h =>
            hw_nws ((mem_foldr_subtrees hT r₀ ws w).mpr ⟨c, hc, h⟩), hdisj_W₁'_ws c hc⟩
      obtain ⟨_, TG0, hTG0, hdG0⟩ :=
        exists_glue_child_subtrees hT r₀ w hT_wW₁
          (Finset.mem_union_left _ (Finset.mem_singleton_self w)) hd_wW₁ ws hws_nd hws_ch
          hdisj_wW₁_ws (fun c hc => by rw [SimpleGraph.dist_comm, hdist_wch c (hws_ch c hc)]; omega)
      have hG_eq : ({w} ∪ W₁') ∪ ws.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅ = G := by
        rw [hsub_w_sdiff, Finset.union_assoc, Finset.singleton_union]
      have hTG_ex : ∃ TG : SimpleGraph G, TG.IsTree ∧
          ∀ x y : G, TG.Adj x y → T.dist x.1 y.1 ≤ 2 := by
        rw [← hG_eq]
        exact ⟨TG0, hTG0, hdG0⟩
      obtain ⟨TG, hTG, hdG⟩ := hTG_ex
      refine mkSol R G B TR TG (T.induce (B : Set V))
        disjoint_sdiff_self_right
        (Finset.disjoint_left.mpr fun x hxR hxB => Finset.mem_compl.mp hxB (hR_sub_w hxR))
        (Finset.disjoint_left.mpr fun x hxG hxB =>
          Finset.mem_compl.mp hxB (Finset.mem_sdiff.mp hxG).1)
        hR_card hw_eq_n hB_card hTR hTG hB_tree hdR hdG
        (fun x y hxy => (gdist_one hT.connected hxy).le.trans (by omega))
    · -- Sub-subcase: `(rootedSubtree hT r₀ w \ R).card > n`.
      -- Prefix-split `ws = preW ++ u_k :: sufW` starting from `s₀ = W₁'.card < n`.
      have hws_sum_ge : n ≤ W₁'.card + (ws.map fun c => (rootedSubtree hT r₀ c).card).sum := by
        obtain ⟨hfold_c, _, _, _⟩ := exists_glue_child_subtrees hT r₀ w hTW₁' hw₁_W₁' hdW₁' ws
          hws_nd hws_ch hdisj_W₁'_ws
          (fun c hc => hdist_wch_wch w₁ hw₁_ch c (hws_ch c hc))
        have htot : (rootedSubtree hT r₀ w \ R).card =
            (W₁' ∪ ws.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅).card + 1 := by
          rw [hsub_w_sdiff, Finset.card_insert_of_notMem (by simp [hw_nW₁', hw_nws])]
        omega
      obtain ⟨preW, sufW, uk, hws_split, hpreW_lt, hpreW_ge⟩ :=
        exists_prefix_split_children hT r₀ w ws hws_nd hws_ch hw₁_lt hws_sum_ge
      have hpreW_nd : preW.Nodup := by
        rw [hws_split, List.nodup_append] at hws_nd; exact hws_nd.1
      have hsufW_nd : sufW.Nodup := by
        rw [hws_split, List.nodup_append] at hws_nd; exact (List.nodup_cons.mp hws_nd.2.1).2
      have huk_ch : uk ∈ childrenFinset hT r₀ w := hws_ch uk (by rw [hws_split]; simp)
      have hpreW_ch : ∀ c ∈ preW, c ∈ childrenFinset hT r₀ w :=
        fun c hc => hws_ch c (by rw [hws_split]; simp [hc])
      have hsufW_ch : ∀ c ∈ sufW, c ∈ childrenFinset hT r₀ w :=
        fun c hc => hws_ch c (by rw [hws_split]; simp [hc])
      have huk_npre : uk ∉ preW := by
        rw [hws_split, List.nodup_append] at hws_nd
        exact fun h => hws_nd.2.2 uk h uk List.mem_cons_self rfl
      have huk_nsuf : uk ∉ sufW := by
        rw [hws_split, List.nodup_append] at hws_nd
        exact (List.nodup_cons.mp hws_nd.2.1).1
      have hpreW_sufW : ∀ c ∈ preW, c ∉ sufW := by
        rw [hws_split, List.nodup_append] at hws_nd
        exact fun c hc hcs => hws_nd.2.2 c hc c (List.mem_cons_of_mem _ hcs) rfl
      have huk_ne_w₁ : uk ≠ w₁ := hws_ne_w₁ uk (by rw [hws_split]; simp)
      -- Split `U_k^w` into `T''_k` (containing `w`) and `T'_k` (containing `u_k`, size `n_G`).
      set nG : ℕ := n - (W₁'.card + (preW.map fun c => (rootedSubtree hT r₀ c).card).sum)
      set nB : ℕ := (rootedSubtree hT r₀ uk).card + 1 - nG
      obtain ⟨T''k, T'k, GT''k, GT'k, hTk_disj, hTk_union, hw_T''k, huk_T'k, hT''k_c, hT'k_c,
        hGT''k, hGT'k, hdT''k, hdT'k⟩ :=
        exists_child_subtree_split hT r₀ w uk huk_ch (by omega : 1 ≤ nB) (by omega : 1 ≤ nG)
          (by omega)
      have hT'k_sub : T'k ⊆ rootedSubtree hT r₀ uk := fun x hx =>
        (Finset.mem_insert.mp (hTk_union ▸ Finset.mem_union_right _ hx)).resolve_left
          (fun h => Finset.disjoint_left.mp hTk_disj (h ▸ hw_T''k) hx)
      have hT''k_sub : T''k ⊆ insert w (rootedSubtree hT r₀ uk) := fun x hx =>
        hTk_union ▸ Finset.mem_union_left _ hx
      -- Form `G`: glue `W₁'` (via `w₁` to `uk`) and `preW` onto `T'k`.
      have hdisj_T'k_W₁' : Disjoint T'k W₁' :=
        ((disjoint_rootedSubtree_children hT r₀ w huk_ch hw₁_ch huk_ne_w₁).mono_left
          hT'k_sub).mono_right
          Finset.sdiff_subset
      obtain ⟨TG1, hTG1, hdG1⟩ :=
        exists_tree_glue_disjoint hGT'k hTW₁' hdisj_T'k_W₁' huk_T'k hw₁_W₁'
          (hdist_wch_wch uk huk_ch w₁ hw₁_ch) hdT'k hdW₁'
      have hdisj_TG1_preW : ∀ c ∈ preW, Disjoint (T'k ∪ W₁') (rootedSubtree hT r₀ c) := fun c hc =>
        Finset.disjoint_union_left.mpr
          ⟨(disjoint_rootedSubtree_children hT r₀ w huk_ch (hpreW_ch c hc)
            (fun h => huk_npre (h ▸ hc))).mono_left hT'k_sub,
            hdisj_W₁'_ws c (by rw [hws_split]; simp [hc])⟩
      set G : Finset V := (T'k ∪ W₁') ∪ preW.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅
      obtain ⟨hG_card_eq, TG, hTG, hdG⟩ :=
        exists_glue_child_subtrees hT r₀ w hTG1 (Finset.mem_union_left _ huk_T'k) hdG1
          preW hpreW_nd hpreW_ch hdisj_TG1_preW
          (fun c hc => hdist_wch_wch uk huk_ch c (hpreW_ch c hc))
      have hG_card : G.card = n := by
        rw [hG_card_eq, Finset.card_union_of_disjoint hdisj_T'k_W₁', hT'k_c]; omega
      -- Form `B`: glue `(rootedSubtree hT r₀ w)ᶜ`, `T''k`, and `sufW`.
      set TopW : Finset V := (rootedSubtree hT r₀ w)ᶜ
      have hTopW_tree : (T.induce (TopW : Set V)).IsTree :=
        isTree_compl_rootedSubtree hT r₀ hw_ne_r₀
      have hpw_TopW : hT.parent r₀ w ∈ TopW := by
        rw [Finset.mem_compl, mem_rootedSubtree]
        intro hmem
        have hle := rootedDepth_le_of_mem_pathTo hT r₀ hmem
        have hpar := rootedDepth_parent hT r₀ hw_ne_r₀
        omega
      have hT''k_sub_w : T''k ⊆ rootedSubtree hT r₀ w := fun x hx => by
        rcases Finset.mem_insert.mp (hT''k_sub hx) with hxw | hxu
        · exact hxw ▸ self_mem_rootedSubtree hT r₀ w
        · rw [rootedSubtree_eq_insert_biUnion_children hT r₀ w,
            Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨uk, huk_ch, hxu⟩
      have hdisj_TopW_T''k : Disjoint TopW T''k :=
        Finset.disjoint_left.mpr fun x h1 h2 => Finset.mem_compl.mp h1 (hT''k_sub_w h2)
      obtain ⟨TB1, hTB1, hdB1⟩ :=
        exists_tree_glue_disjoint hTopW_tree hGT''k hdisj_TopW_T''k hpw_TopW hw_T''k
          (by rw [SimpleGraph.dist_comm, gdist_one hT.connected (hT.adj_parent r₀ hw_ne_r₀)]; omega)
          (fun x y hxy => (gdist_one hT.connected hxy).le.trans (by omega)) hdT''k
      have hdisj_TB1_sufW : ∀ c ∈ sufW, Disjoint (TopW ∪ T''k) (rootedSubtree hT r₀ c) := by
        intro c hc
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          apply Finset.mem_compl.mp hx1
          rw [rootedSubtree_eq_insert_biUnion_children hT r₀ w,
            Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨c, hsufW_ch c hc, hx2⟩
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_insert.mp (hT''k_sub hx1) with hxw | hxu
          · exact hw_nws ((mem_foldr_subtrees hT r₀ ws w).mpr
              ⟨c, by rw [hws_split]; simp [hc], hxw ▸ hx2⟩)
          · exact Finset.disjoint_left.mp
              (disjoint_rootedSubtree_children hT r₀ w huk_ch (hsufW_ch c hc)
                (fun h => huk_nsuf (h ▸ hc))) hxu hx2
      set B : Finset V := (TopW ∪ T''k) ∪ sufW.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅
      obtain ⟨_, TB, hTB, hdB⟩ :=
        exists_glue_child_subtrees hT r₀ w hTB1 (Finset.mem_union_right _ hw_T''k) hdB1
          sufW hsufW_nd hsufW_ch hdisj_TB1_sufW
          (fun c hc => by rw [SimpleGraph.dist_comm, hdist_wch c (hsufW_ch c hc)]; omega)
      -- Verify pairwise disjointness and `R ∪ G ∪ B = univ` (hence `B.card = n`).
      have hRG : Disjoint R G := by
        rw [Finset.disjoint_left]; intro x hxR hxG
        have hx_w₁ := hR_sub_w₁ hxR
        rcases Finset.mem_union.mp hxG with hx1 | hxPre
        · rcases Finset.mem_union.mp hx1 with hxT' | hxW₁'
          · exact Finset.disjoint_left.mp
              ((disjoint_rootedSubtree_children hT r₀ w huk_ch hw₁_ch huk_ne_w₁).mono_left hT'k_sub)
              hxT' hx_w₁
          · exact (Finset.mem_sdiff.mp hxW₁').2 hxR
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ preW x).mp hxPre
          exact Finset.disjoint_left.mp
            (disjoint_rootedSubtree_children hT r₀ w (hpreW_ch c hc) hw₁_ch
              (hws_ne_w₁ c (by rw [hws_split]; simp [hc]))) hxc hx_w₁
      have hRB : Disjoint R B := by
        rw [Finset.disjoint_left]; intro x hxR hxB
        have hx_w₁ := hR_sub_w₁ hxR
        have hx_w : x ∈ rootedSubtree hT r₀ w := by
          rw [rootedSubtree_eq_insert_biUnion_children hT r₀ w,
            Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨w₁, hw₁_ch, hx_w₁⟩
        rcases Finset.mem_union.mp hxB with hx1 | hxSuf
        · rcases Finset.mem_union.mp hx1 with hxTop | hxT''
          · exact Finset.mem_compl.mp hxTop hx_w
          · rcases Finset.mem_insert.mp (hT''k_sub hxT'') with hxw | hxu
            · have hcm := (mem_childrenFinset hT r₀ w w₁).mp hw₁_ch
              have hle := rootedDepth_le_of_mem_pathTo hT r₀
                ((mem_rootedSubtree hT r₀ w₁ w).mp (hxw ▸ hx_w₁))
              have hpar := rootedDepth_parent hT r₀ hcm.1
              rw [hcm.2] at hpar; omega
            · exact Finset.disjoint_left.mp
                (disjoint_rootedSubtree_children hT r₀ w huk_ch hw₁_ch huk_ne_w₁) hxu hx_w₁
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ sufW x).mp hxSuf
          exact Finset.disjoint_left.mp
            (disjoint_rootedSubtree_children hT r₀ w (hsufW_ch c hc) hw₁_ch
              (hws_ne_w₁ c (by rw [hws_split]; simp [hc]))) hxc hx_w₁
      have hGB : Disjoint G B := by
        rw [Finset.disjoint_left]; intro x hxG hxB
        have hx_in_w : x ∈ rootedSubtree hT r₀ w := by
          rw [rootedSubtree_eq_insert_biUnion_children hT r₀ w,
            Finset.mem_insert, Finset.mem_biUnion]
          rcases Finset.mem_union.mp hxG with hx1 | hxPre
          · rcases Finset.mem_union.mp hx1 with hxT' | hxW₁'
            · exact Or.inr ⟨uk, huk_ch, hT'k_sub hxT'⟩
            · exact Or.inr ⟨w₁, hw₁_ch, (Finset.mem_sdiff.mp hxW₁').1⟩
          · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ preW x).mp hxPre
            exact Or.inr ⟨c, hpreW_ch c hc, hxc⟩
        rcases Finset.mem_union.mp hxB with hx1 | hxSuf
        · rcases Finset.mem_union.mp hx1 with hxTop | hxT''
          · exact Finset.mem_compl.mp hxTop hx_in_w
          · rcases Finset.mem_union.mp hxG with hxG1 | hxPre
            · rcases Finset.mem_union.mp hxG1 with hxT' | hxW₁'
              · exact Finset.disjoint_left.mp hTk_disj hxT'' hxT'
              · rcases Finset.mem_insert.mp (hT''k_sub hxT'') with hxw | hxu
                · exact hw_nW₁' (hxw ▸ hxW₁')
                · exact Finset.disjoint_left.mp
                    (disjoint_rootedSubtree_children hT r₀ w huk_ch hw₁_ch huk_ne_w₁)
                    hxu (Finset.mem_sdiff.mp hxW₁').1
            · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ preW x).mp hxPre
              rcases Finset.mem_insert.mp (hT''k_sub hxT'') with hxw | hxu
              · exact hw_nws ((mem_foldr_subtrees hT r₀ ws w).mpr
                  ⟨c, by rw [hws_split]; simp [hc], hxw ▸ hxc⟩)
              · exact Finset.disjoint_left.mp
                  (disjoint_rootedSubtree_children hT r₀ w huk_ch (hpreW_ch c hc)
                    (fun h => huk_npre (h ▸ hc))) hxu hxc
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ sufW x).mp hxSuf
          rcases Finset.mem_union.mp hxG with hxG1 | hxPre
          · rcases Finset.mem_union.mp hxG1 with hxT' | hxW₁'
            · exact Finset.disjoint_left.mp
                (disjoint_rootedSubtree_children hT r₀ w huk_ch (hsufW_ch c hc)
                  (fun h => huk_nsuf (h ▸ hc))) (hT'k_sub hxT') hxc
            · exact Finset.disjoint_left.mp
                (disjoint_rootedSubtree_children hT r₀ w hw₁_ch (hsufW_ch c hc)
                  (hws_ne_w₁ c (by rw [hws_split]; simp [hc])).symm)
                (Finset.mem_sdiff.mp hxW₁').1 hxc
          · obtain ⟨c', hc', hxc'⟩ := (mem_foldr_subtrees hT r₀ preW x).mp hxPre
            exact Finset.disjoint_left.mp
              (disjoint_rootedSubtree_children hT r₀ w (hpreW_ch c' hc') (hsufW_ch c hc)
                (fun h => hpreW_sufW c' hc' (h ▸ hc))) hxc' hxc
      have hRGB_cover : R ∪ G ∪ B = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hxR : x ∈ R
        · exact Or.inl (Or.inl hxR)
        · by_cases hxw : x ∈ rootedSubtree hT r₀ w
          · have hx_sdiff : x ∈ rootedSubtree hT r₀ w \ R := Finset.mem_sdiff.mpr ⟨hxw, hxR⟩
            rw [hsub_w_sdiff, Finset.mem_insert, Finset.mem_union,
              mem_foldr_subtrees hT r₀ ws] at hx_sdiff
            rcases hx_sdiff with rfl | hxW₁' | ⟨c, hc, hxc⟩
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hw_T''k))
            · exact Or.inl (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hxW₁')))
            · rw [hws_split, List.mem_append, List.mem_cons] at hc
              rcases hc with hpre | rfl | hsuf
              · exact Or.inl (Or.inr (Finset.mem_union_right _
                  ((mem_foldr_subtrees hT r₀ preW x).mpr ⟨c, hpre, hxc⟩)))
              · have hx_in : x ∈ T''k ∪ T'k := hTk_union.symm ▸ Finset.mem_insert_of_mem hxc
                rcases Finset.mem_union.mp hx_in with h1 | h2
                · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
                · exact Or.inl (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ h2)))
              · exact Or.inr (Finset.mem_union_right _
                  ((mem_foldr_subtrees hT r₀ sufW x).mpr ⟨c, hsuf, hxc⟩))
          · exact Or.inr (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_compl.mpr hxw)))
      have hB_card : B.card = n := by
        have htot : (R ∪ G ∪ B).card = R.card + G.card + B.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRB, hGB⟩),
            Finset.card_union_of_disjoint hRG]
        rw [hRGB_cover, Finset.card_univ, hcard, hR_card, hG_card] at htot
        omega
      exact mkSol R G B TR TG TB hRG hRB hGB hR_card hG_card hB_card hTR hTG hTB hdR hdG hdB
  · -- **Subcase `N'(v) = n` (`main.tex:522`)**: `G = Sv`, `B = (rootedSubtree hT r₀ v)ᶜ`.
    set B : Finset V := (rootedSubtree hT r₀ v)ᶜ
    have hB_tree : (T.induce (B : Set V)).IsTree := isTree_compl_rootedSubtree hT r₀ hvr₀
    have hB_card : B.card = n := by
      have hv_card : (rootedSubtree hT r₀ v).card = R.card + Sv.card := by
        rw [← hR_Sv_union, Finset.card_union_of_disjoint hR_Sv_disj]
      rw [Finset.card_compl, hv_card, hR_card, hSv_eq, hcard]; omega
    exact mkSol R Sv B TR TSv (T.induce (B : Set V)) hR_Sv_disj
      (Finset.disjoint_left.mpr fun x hxR hxB => Finset.mem_compl.mp hxB (hR_sub_v hxR))
      (Finset.disjoint_left.mpr fun x hxS hxB => Finset.mem_compl.mp hxB (hSv_sub_v hxS))
      hR_card hSv_eq hB_card hTR hTSv hB_tree hdR hdSv
      (fun x y hxy => (gdist_one hT.connected hxy).le.trans (by omega))
  · -- **Subcase `N'(v) > n` (`main.tex:526-527`)**: split `suf = pre₂ ++ u_l :: suf₂`.
    have hsuf_sum_ge : n ≤ T''j.card + (suf.map fun c => (rootedSubtree hT r₀ c).card).sum := by
      omega
    obtain ⟨pre₂, suf₂, ul, hsuf_split, hpre₂_lt, hpre₂_ge⟩ :=
      exists_prefix_split_children hT r₀ v suf hsuf_nd hsuf_ch hT''j_lt_n hsuf_sum_ge
    have hpre₂_nd : pre₂.Nodup := by
      rw [hsuf_split, List.nodup_append] at hsuf_nd; exact hsuf_nd.1
    have hsuf₂_nd : suf₂.Nodup := by
      rw [hsuf_split, List.nodup_append] at hsuf_nd; exact (List.nodup_cons.mp hsuf_nd.2.1).2
    have hul_ch : ul ∈ childrenFinset hT r₀ v := hsuf_ch ul (by rw [hsuf_split]; simp)
    have hpre₂_ch : ∀ c ∈ pre₂, c ∈ childrenFinset hT r₀ v :=
      fun c hc => hsuf_ch c (by rw [hsuf_split]; simp [hc])
    have hsuf₂_ch : ∀ c ∈ suf₂, c ∈ childrenFinset hT r₀ v :=
      fun c hc => hsuf_ch c (by rw [hsuf_split]; simp [hc])
    have hul_npre₂ : ul ∉ pre₂ := by
      rw [hsuf_split, List.nodup_append] at hsuf_nd
      exact fun h => hsuf_nd.2.2 ul h ul List.mem_cons_self rfl
    have hul_nsuf₂ : ul ∉ suf₂ := by
      rw [hsuf_split, List.nodup_append] at hsuf_nd
      exact (List.nodup_cons.mp hsuf_nd.2.1).1
    have hpre₂_suf₂ : ∀ c ∈ pre₂, c ∉ suf₂ := by
      rw [hsuf_split, List.nodup_append] at hsuf_nd
      exact fun c hc hcs => hsuf_nd.2.2 c hc c (List.mem_cons_of_mem _ hcs) rfl
    have hul_ne_uj : ul ≠ uj := fun h => huj_nsuf (by rw [hsuf_split, h]; simp)
    -- Parent of `v` in `TopV := (rootedSubtree hT r₀ v)ᶜ`, at distance `≤ 2` from all children.
    set TopV : Finset V := (rootedSubtree hT r₀ v)ᶜ
    have hTopV_tree : (T.induce (TopV : Set V)).IsTree := isTree_compl_rootedSubtree hT r₀ hvr₀
    have hpv_TopV : hT.parent r₀ v ∈ TopV := by
      rw [Finset.mem_compl, mem_rootedSubtree]
      intro hmem
      have hle := rootedDepth_le_of_mem_pathTo hT r₀ hmem
      have hpar := rootedDepth_parent hT r₀ hvr₀
      omega
    have hdist_pv_ch : ∀ c ∈ childrenFinset hT r₀ v, T.dist (hT.parent r₀ v) c ≤ 2 := fun c hc => by
      have d1 := gdist_one hT.connected (hT.adj_parent r₀ hvr₀)
      have d2 := hdist_ch_v c hc
      have htri := gdist_tri hT.connected (hT.parent r₀ v) v c
      rw [SimpleGraph.dist_comm (u := hT.parent r₀ v) (v := v),
        SimpleGraph.dist_comm (u := v) (v := c)] at htri
      omega
    -- Check boundary `s₂ + |U_l| = n` vs strict `s₂ + |U_l| > n`.
    set s₂ : ℕ := T''j.card + (pre₂.map fun c => (rootedSubtree hT r₀ c).card).sum
    by_cases hbound : s₂ + (rootedSubtree hT r₀ ul).card = n
    · -- Boundary: `G = T''j ∪ ⋃_{pre₂ ++ [ul]} U_c`, `B = TopV ∪ ⋃_{suf₂} U_c`.
      let Glist : List V := pre₂ ++ [ul]
      have hGl_nd : Glist.Nodup := List.nodup_append.mpr
        ⟨hpre₂_nd, List.nodup_singleton ul, fun a ha b hb hEq =>
          hul_npre₂ ((List.mem_singleton.mp hb ▸ hEq) ▸ ha)⟩
      have hGl_ch : ∀ c ∈ Glist, c ∈ childrenFinset hT r₀ v := fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2
        · exact hpre₂_ch c h1
        · exact (List.mem_singleton.mp h2) ▸ hul_ch
      have hdisj_T''j_Gl : ∀ c ∈ Glist, Disjoint T''j (rootedSubtree hT r₀ c) := fun c hc =>
        hdisj_T''j_suf c (by
          rw [hsuf_split, List.mem_append, List.mem_cons]
          rcases List.mem_append.mp hc with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl (List.mem_singleton.mp h2)))
      set G : Finset V := T''j ∪ Glist.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅
      obtain ⟨hG_card_eq, TG, hTG, hdG⟩ :=
        exists_glue_child_subtrees hT r₀ v hGT''j hv_T''j hdT''j Glist hGl_nd hGl_ch
          hdisj_T''j_Gl (fun c hc => by
            rw [SimpleGraph.dist_comm, hdist_ch_v c (hGl_ch c hc)]; omega)
      have hG_card : G.card = n := by
        rw [hG_card_eq]; simp only [Glist, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]; omega
      have hdisj_TopV_suf₂ : ∀ c ∈ suf₂, Disjoint TopV (rootedSubtree hT r₀ c) := fun c hc =>
        Finset.disjoint_left.mpr fun x h1 h2 => Finset.mem_compl.mp h1 (by
          rw [rootedSubtree_eq_insert_biUnion_children hT r₀ v,
            Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨c, hsuf₂_ch c hc, h2⟩)
      set B : Finset V := TopV ∪ suf₂.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅
      obtain ⟨_, TB, hTB, hdB⟩ :=
        exists_glue_child_subtrees hT r₀ v hTopV_tree hpv_TopV
          (fun x y hxy => (gdist_one hT.connected hxy).le.trans (by omega))
          suf₂ hsuf₂_nd hsuf₂_ch hdisj_TopV_suf₂
          (fun c hc => hdist_pv_ch c (hsuf₂_ch c hc))
      have hG_sub_Sv : G ⊆ Sv := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ h1
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ Glist x).mp h2
          refine Finset.mem_union_right _ ((mem_foldr_subtrees hT r₀ suf x).mpr ⟨c, ?_, hxc⟩)
          rw [hsuf_split, List.mem_append, List.mem_cons]
          rcases List.mem_append.mp hc with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl (List.mem_singleton.mp h2))
      have hRG : Disjoint R G := hR_Sv_disj.mono_right hG_sub_Sv
      have hRB : Disjoint R B := by
        rw [Finset.disjoint_left]; intro x hxR hxB
        rcases Finset.mem_union.mp hxB with hxTop | hxSuf
        · exact Finset.mem_compl.mp hxTop (hR_sub_v hxR)
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ suf₂ x).mp hxSuf
          exact Finset.disjoint_left.mp hR_Sv_disj hxR (Finset.mem_union_right _
            ((mem_foldr_subtrees hT r₀ suf x).mpr ⟨c, by rw [hsuf_split]; simp [hc], hxc⟩))
      have hGB : Disjoint G B := by
        rw [Finset.disjoint_left]; intro x hxG hxB
        rcases Finset.mem_union.mp hxB with hxTop | hxSuf
        · exact Finset.mem_compl.mp hxTop (hSv_sub_v (hG_sub_Sv hxG))
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ suf₂ x).mp hxSuf
          rcases Finset.mem_union.mp hxG with hxT'' | hxGl
          · exact Finset.disjoint_left.mp
              (hdisj_T''j_suf c (by rw [hsuf_split]; simp [hc])) hxT'' hxc
          · obtain ⟨c', hc', hxc'⟩ := (mem_foldr_subtrees hT r₀ Glist x).mp hxGl
            have hne : c' ≠ c := by
              rcases List.mem_append.mp hc' with h1 | h2
              · exact fun h => hpre₂_suf₂ c' h1 (h ▸ hc)
              · exact fun h => hul_nsuf₂ ((List.mem_singleton.mp h2 ▸ h) ▸ hc)
            exact Finset.disjoint_left.mp
              (disjoint_rootedSubtree_children hT r₀ v (hGl_ch c' hc') (hsuf₂_ch c hc) hne)
              hxc' hxc
      have hcover : R ∪ G ∪ B = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hxR : x ∈ R
        · exact Or.inl (Or.inl hxR)
        · by_cases hxv : x ∈ rootedSubtree hT r₀ v
          · have hxSv : x ∈ Sv := (Finset.mem_union.mp (hR_Sv_union.symm ▸ hxv)).resolve_left hxR
            rcases Finset.mem_union.mp hxSv with hxT'' | hxSuf
            · exact Or.inl (Or.inr (Finset.mem_union_left _ hxT''))
            · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ suf x).mp hxSuf
              rw [hsuf_split, List.mem_append, List.mem_cons] at hc
              rcases hc with h1 | hcul | h2
              · exact Or.inl (Or.inr (Finset.mem_union_right _
                  ((mem_foldr_subtrees hT r₀ Glist x).mpr ⟨c, List.mem_append_left _ h1, hxc⟩)))
              · exact Or.inl (Or.inr (Finset.mem_union_right _
                  ((mem_foldr_subtrees hT r₀ Glist x).mpr
                    ⟨ul, List.mem_append_right _ (List.mem_singleton_self _), hcul ▸ hxc⟩)))
              · exact Or.inr (Finset.mem_union_right _
                  ((mem_foldr_subtrees hT r₀ suf₂ x).mpr ⟨c, h2, hxc⟩))
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_compl.mpr hxv))
      have hB_card : B.card = n := by
        have htot : (R ∪ G ∪ B).card = R.card + G.card + B.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRB, hGB⟩),
            Finset.card_union_of_disjoint hRG]
        rw [hcover, Finset.card_univ, hcard, hR_card, hG_card] at htot
        omega
      exact mkSol R G B TR TG TB hRG hRB hGB hR_card hG_card hB_card hTR hTG hTB hdR hdG hdB
    · -- Strict case `s₂ + |U_l| > n`: split `U_l^v` into `T'_l` (`v ∈ T'_l`, size `n - s₂ + 1`)
      -- and `T''_l` (contains `u_l`, size `|U_l| + 1 - n₂'' ≥ 1`).
      set nG₂ : ℕ := n - s₂ + 1
      set nB₂ : ℕ := (rootedSubtree hT r₀ ul).card + 1 - nG₂
      obtain ⟨T'l, T''l, GT'l, GT''l, hTl_disj, hTl_union, hv_T'l, hul_T''l, hT'l_c, hT''l_c,
        hGT'l, hGT''l, hdT'l, hdT''l⟩ :=
        exists_child_subtree_split hT r₀ v ul hul_ch (by omega : 1 ≤ nG₂) (by omega : 1 ≤ nB₂)
          (by omega)
      have hT'l_sub : T'l ⊆ insert v (rootedSubtree hT r₀ ul) := fun x hx =>
        hTl_union ▸ Finset.mem_union_left _ hx
      have hT''l_sub : T''l ⊆ rootedSubtree hT r₀ ul := fun x hx =>
        (Finset.mem_insert.mp (hTl_union ▸ Finset.mem_union_right _ hx)).resolve_left
          (fun h => Finset.disjoint_left.mp hTl_disj (h ▸ hv_T'l) hx)
      -- Glue `T''j` and `T'l` at their unique shared vertex `v`.
      have hinter_jl : T''j ∩ T'l = {v} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxj, hxl⟩
          rcases Finset.mem_insert.mp (hT''j_sub hxj) with rfl | hxjU
          · rfl
          · rcases Finset.mem_insert.mp (hT'l_sub hxl) with rfl | hxlU
            · rfl
            · exact absurd hxlU (Finset.disjoint_left.mp
                (disjoint_rootedSubtree_children hT r₀ v huj_ch hul_ch hul_ne_uj.symm) hxjU)
        · rintro rfl; exact ⟨hv_T''j, hv_T'l⟩
      obtain ⟨TG1, hTG1, hdG1⟩ :=
        exists_tree_glue_shared_root hGT''j hGT'l hv_T''j hv_T'l hinter_jl hdT''j hdT'l
      have hdisj_TG1_pre₂ : ∀ c ∈ pre₂, Disjoint (T''j ∪ T'l) (rootedSubtree hT r₀ c) := fun c hc =>
        Finset.disjoint_union_left.mpr
          ⟨hdisj_T''j_suf c (by rw [hsuf_split]; simp [hc]),
            Finset.disjoint_left.mpr fun x hxl hxc => by
              rcases Finset.mem_insert.mp (hT'l_sub hxl) with hxv | hxlU
              · exact hv_nfold ((mem_foldr_subtrees hT r₀ cs v).mpr
                  ⟨c, by rw [hcs_split, hsuf_split]; simp [hc], hxv ▸ hxc⟩)
              · exact Finset.disjoint_left.mp
                  (disjoint_rootedSubtree_children hT r₀ v hul_ch (hpre₂_ch c hc)
                    (fun h => hul_npre₂ (h ▸ hc))) hxlU hxc⟩
      set G : Finset V := (T''j ∪ T'l) ∪ pre₂.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅
      obtain ⟨hG_card_eq, TG, hTG, hdG⟩ :=
        exists_glue_child_subtrees hT r₀ v hTG1 (Finset.mem_union_left _ hv_T''j) hdG1
          pre₂ hpre₂_nd hpre₂_ch hdisj_TG1_pre₂
          (fun c hc => by rw [SimpleGraph.dist_comm, hdist_ch_v c (hpre₂_ch c hc)]; omega)
      have hG_card : G.card = n := by
        have hu_card : (T''j ∪ T'l).card = T''j.card + T'l.card - 1 := by
          have := Finset.card_union_add_card_inter T''j T'l
          rw [hinter_jl, Finset.card_singleton] at this; omega
        rw [hG_card_eq, hu_card, hT'l_c]; omega
      -- Form `B`: glue `TopV` (at `parent r₀ v`), `T''l` (at `u_l`), and `suf₂` (at `u_i`).
      have hdisj_TopV_T''l : Disjoint TopV T''l :=
        Finset.disjoint_left.mpr fun x h1 h2 => Finset.mem_compl.mp h1 (by
          rw [rootedSubtree_eq_insert_biUnion_children hT r₀ v,
            Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨ul, hul_ch, hT''l_sub h2⟩)
      obtain ⟨TB1, hTB1, hdB1⟩ :=
        exists_tree_glue_disjoint hTopV_tree hGT''l hdisj_TopV_T''l hpv_TopV hul_T''l
          (hdist_pv_ch ul hul_ch)
          (fun x y hxy => (gdist_one hT.connected hxy).le.trans (by omega)) hdT''l
      have hdisj_TB1_suf₂ : ∀ c ∈ suf₂, Disjoint (TopV ∪ T''l) (rootedSubtree hT r₀ c) :=
        fun c hc =>
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun x h1 h2 => Finset.mem_compl.mp h1 (by
              rw [rootedSubtree_eq_insert_biUnion_children hT r₀ v, Finset.mem_insert,
                Finset.mem_biUnion]
              exact Or.inr ⟨c, hsuf₂_ch c hc, h2⟩),
            (disjoint_rootedSubtree_children hT r₀ v hul_ch (hsuf₂_ch c hc)
              (fun h => hul_nsuf₂ (h ▸ hc))).mono_left hT''l_sub⟩
      set B : Finset V := (TopV ∪ T''l) ∪ suf₂.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅
      obtain ⟨_, TB, hTB, hdB⟩ :=
        exists_glue_child_subtrees hT r₀ v hTB1 (Finset.mem_union_left _ hpv_TopV) hdB1
          suf₂ hsuf₂_nd hsuf₂_ch hdisj_TB1_suf₂
          (fun c hc => hdist_pv_ch c (hsuf₂_ch c hc))
      have hG_sub_Sv : G ⊆ Sv := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hxPre
        · rcases Finset.mem_union.mp hx1 with hxT'' | hxT'
          · exact Finset.mem_union_left _ hxT''
          · rcases Finset.mem_insert.mp (hT'l_sub hxT') with rfl | hxu
            · exact Finset.mem_union_left _ hv_T''j
            · exact Finset.mem_union_right _
                ((mem_foldr_subtrees hT r₀ suf x).mpr ⟨ul, by rw [hsuf_split]; simp, hxu⟩)
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ pre₂ x).mp hxPre
          exact Finset.mem_union_right _
            ((mem_foldr_subtrees hT r₀ suf x).mpr ⟨c, by rw [hsuf_split]; simp [hc], hxc⟩)
      have hRG : Disjoint R G := hR_Sv_disj.mono_right hG_sub_Sv
      have hRB : Disjoint R B := by
        rw [Finset.disjoint_left]; intro x hxR hxB
        rcases Finset.mem_union.mp hxB with hx1 | hxSuf
        · rcases Finset.mem_union.mp hx1 with hxTop | hxT''
          · exact Finset.mem_compl.mp hxTop (hR_sub_v hxR)
          · exact Finset.disjoint_left.mp hR_Sv_disj hxR (Finset.mem_union_right _
              ((mem_foldr_subtrees hT r₀ suf x).mpr
                ⟨ul, by rw [hsuf_split]; simp, hT''l_sub hxT''⟩))
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ suf₂ x).mp hxSuf
          exact Finset.disjoint_left.mp hR_Sv_disj hxR (Finset.mem_union_right _
            ((mem_foldr_subtrees hT r₀ suf x).mpr ⟨c, by rw [hsuf_split]; simp [hc], hxc⟩))
      have hGB : Disjoint G B := by
        rw [Finset.disjoint_left]; intro x hxG hxB
        rcases Finset.mem_union.mp hxB with hx1 | hxSuf
        · rcases Finset.mem_union.mp hx1 with hxTop | hxT''
          · exact Finset.mem_compl.mp hxTop (hSv_sub_v (hG_sub_Sv hxG))
          · rcases Finset.mem_union.mp hxG with hxG1 | hxPre
            · rcases Finset.mem_union.mp hxG1 with hxT''j | hxT'l
              · exact Finset.disjoint_left.mp
                  (hdisj_T''j_suf ul (by rw [hsuf_split]; simp)) hxT''j (hT''l_sub hxT'')
              · exact Finset.disjoint_left.mp hTl_disj hxT'l hxT''
            · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ pre₂ x).mp hxPre
              exact Finset.disjoint_left.mp
                (disjoint_rootedSubtree_children hT r₀ v (hpre₂_ch c hc) hul_ch
                  (fun h => hul_npre₂ (h ▸ hc))) hxc (hT''l_sub hxT'')
        · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ suf₂ x).mp hxSuf
          rcases Finset.mem_union.mp hxG with hxG1 | hxPre
          · rcases Finset.mem_union.mp hxG1 with hxT''j | hxT'l
            · exact Finset.disjoint_left.mp
                (hdisj_T''j_suf c (by rw [hsuf_split]; simp [hc])) hxT''j hxc
            · rcases Finset.mem_insert.mp (hT'l_sub hxT'l) with hxv | hxu
              · exact hv_nfold ((mem_foldr_subtrees hT r₀ cs v).mpr
                  ⟨c, by rw [hcs_split, hsuf_split]; simp [hc], hxv ▸ hxc⟩)
              · exact Finset.disjoint_left.mp
                  (disjoint_rootedSubtree_children hT r₀ v hul_ch (hsuf₂_ch c hc)
                    (fun h => hul_nsuf₂ (h ▸ hc))) hxu hxc
          · obtain ⟨c', hc', hxc'⟩ := (mem_foldr_subtrees hT r₀ pre₂ x).mp hxPre
            exact Finset.disjoint_left.mp
              (disjoint_rootedSubtree_children hT r₀ v (hpre₂_ch c' hc') (hsuf₂_ch c hc)
                (fun h => hpre₂_suf₂ c' hc' (h ▸ hc))) hxc' hxc
      have hcover : R ∪ G ∪ B = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hxR : x ∈ R
        · exact Or.inl (Or.inl hxR)
        · by_cases hxv : x ∈ rootedSubtree hT r₀ v
          · have hxSv : x ∈ Sv := (Finset.mem_union.mp (hR_Sv_union.symm ▸ hxv)).resolve_left hxR
            rcases Finset.mem_union.mp hxSv with hxT'' | hxSuf
            · exact Or.inl (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hxT'')))
            · obtain ⟨c, hc, hxc⟩ := (mem_foldr_subtrees hT r₀ suf x).mp hxSuf
              rw [hsuf_split, List.mem_append, List.mem_cons] at hc
              rcases hc with h1 | rfl | h2
              · exact Or.inl (Or.inr (Finset.mem_union_right _
                  ((mem_foldr_subtrees hT r₀ pre₂ x).mpr ⟨c, h1, hxc⟩)))
              · have hx_in : x ∈ T'l ∪ T''l := hTl_union.symm ▸ Finset.mem_insert_of_mem hxc
                rcases Finset.mem_union.mp hx_in with h1 | h2
                · exact Or.inl (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ h1)))
                · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
              · exact Or.inr (Finset.mem_union_right _
                  ((mem_foldr_subtrees hT r₀ suf₂ x).mpr ⟨c, h2, hxc⟩))
          · exact Or.inr (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_compl.mpr hxv)))
      have hB_card : B.card = n := by
        have htot : (R ∪ G ∪ B).card = R.card + G.card + B.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRB, hGB⟩),
            Finset.card_union_of_disjoint hRG]
        rw [hcover, Finset.card_univ, hcard, hR_card, hG_card] at htot
        omega
      exact mkSol R G B TR TG TB hRG hRB hGB hR_card hG_card hB_card hTR hTG hTB hdR hdG hdB

end Papers.arxiv_2111_05780
