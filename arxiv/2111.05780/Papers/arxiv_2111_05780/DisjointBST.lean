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
public import Papers.arxiv_2111_05780.KonigLabeling
public import Papers.arxiv_2111_05780.TreeCubeHamiltonian

import Mathlib.Data.Finset.Powerset

/-!
# Approximating $k$-Disjoint Bottleneck Spanning Trees ($k$-DBST)

This module formalizes Section 2.1, Section 2.2 (Theorem 3), the tightness
remark (`main.tex:256`), and the Section 1.2 TSP corollaries (`main.tex:139-141`) of Biniaz,
Maheshwari, and Smid (`arXiv:2111.05780`):

* `exists_tree_k_buckets`: decomposes any finite tree `T` on `n * k` vertices into `n` buckets
  of size `k` arranged as a tree `TB` with intra-bucket distance `≤ 2k - 2` and adjacent-bucket
  distance `≤ 3k - 2`.
* `exists_dbst_of_isTree`: combines `exists_tree_k_buckets` with Theorem 2
  (`exists_common_partition_labeling`) to produce a `k`-DBST solution with bottleneck at most
  `(3k - 2) * bottleneck T`.
* `exists_kDBST_approx` (Theorem 3): `(3k - 2)`-approximation for metric
  `k`-DBST via MST longest-edge cut recursion.
* `exists_twoDBST_approx` (Section 2.1): `4`-approximation for metric `2`-DBST.
* `k_bucket_spider_lower_bound` (Remark, `main.tex:256`): tightness of the `2k - 2` intra-bucket
  distance bound on the spider tree with `k + 1` legs of length `k - 1`.
* `exists_kDTSP_approx` and `exists_twoDTSP_approx` (Section 1.2): `3(3k - 2)`-approximation for
  `k`-DTSP and `12`-approximation for `2`-DTSP.
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Tree helper lemmas for bucket decomposition -/

/-- Pulling back a finite tree along an equivalence yields a tree. -/
private theorem isTree_comap_equiv {α β : Type*} [Finite β]
    {G : SimpleGraph α} (hG : G.IsTree) (f : β ≃ α) : (G.comap f).IsTree := by
  obtain ⟨r⟩ := hG.connected.nonempty
  let p : β → β := fun x => f.symm (hG.parent r (f x))
  have hpt : (SimpleGraph.parentGraph p).IsTree := by
    refine isTree_parentGraph_of_rank_lt (f.symm r) p (fun x => rootedDepth hG r (f x))
      (by simp [p]) ?_
    intro x hx
    have hfx : f x ≠ r := fun h => hx (f.injective (by simp [h]))
    simp only [p, Equiv.apply_symm_apply]
    have hpar := rootedDepth_parent hG r hfx
    omega
  have hEq : G.comap f = SimpleGraph.parentGraph p := by
    ext x y
    simp only [SimpleGraph.comap_adj, SimpleGraph.parentGraph_adj, hG.adj_iff_parent r]
    constructor
    · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
      · refine ⟨fun hEq => ?_, Or.inl (by simp [p, hpx])⟩
        rw [hEq] at hpx
        exact (hG.adj_parent r (hEq ▸ hx)).ne hpx.symm
      · refine ⟨fun hEq => ?_, Or.inr (by simp [p, hpy])⟩
        rw [← hEq] at hpy
        exact (hG.adj_parent r (hEq.symm ▸ hy)).ne hpy.symm
    · rintro ⟨hne, h1 | h2⟩
      · have hx : f x ≠ r := by
          intro h
          apply hne
          rw [← h1]
          simp only [p, h, hG.parent_self]
          exact (f.symm_apply_eq.mpr h.symm).symm
        exact Or.inl ⟨hx, by simpa [p] using congrArg f h1⟩
      · have hy : f y ≠ r := by
          intro h
          apply hne
          rw [← h2]
          simp only [p, h, hG.parent_self]
          exact f.symm_apply_eq.mpr h.symm
        exact Or.inr ⟨hy, by simpa [p] using congrArg f h2⟩
  rw [hEq]
  exact hpt

/-- A parent-closed subset of a rooted tree containing the root induces a tree. -/
private theorem isTree_induce_of_parent_closed {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (W : Finset V) (hr : r ∈ W)
    (hclosed : ∀ v ∈ W, v ≠ r → hT.parent r v ∈ W) :
    (T.induce (W : Set V)).IsTree := by
  classical
  let p : W → W := fun x =>
    if h : x.1 = r then ⟨r, hr⟩ else ⟨hT.parent r x.1, hclosed x.1 x.2 h⟩
  have htree : (SimpleGraph.parentGraph p).IsTree := by
    refine isTree_parentGraph_of_rank_lt ⟨r, hr⟩ p (fun x => rootedDepth hT r x.1)
      (by simp [p]) ?_
    intro x hx
    have hxr : x.1 ≠ r := fun h => hx (Subtype.ext h)
    simp only [p, hxr, ↓reduceDIte]
    have hpar := rootedDepth_parent hT r hxr
    omega
  have hEq : T.induce (W : Set V) = SimpleGraph.parentGraph p := by
    ext x y
    simp only [SimpleGraph.induce_adj, SimpleGraph.parentGraph_adj, hT.adj_iff_parent r]
    constructor
    · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
      · refine ⟨fun hEq => ?_, Or.inl ?_⟩
        · have hval : x.1 = y.1 := congrArg Subtype.val hEq
          rw [hval] at hpx
          exact (hT.adj_parent r (hval ▸ hx)).ne hpx.symm
        · apply Subtype.ext
          simp only [p, hx, ↓reduceDIte]
          exact hpx
      · refine ⟨fun hEq => ?_, Or.inr ?_⟩
        · have hval : x.1 = y.1 := congrArg Subtype.val hEq
          rw [← hval] at hpy
          exact (hT.adj_parent r (hval.symm ▸ hy)).ne hpy.symm
        · apply Subtype.ext
          simp only [p, hy, ↓reduceDIte]
          exact hpy
    · rintro ⟨hne, hp | hp⟩
      · have hxr : x.1 ≠ r := by
          intro h
          apply hne
          rw [← hp]
          apply Subtype.ext
          simp [p, h]
        have hpx : hT.parent r x.1 = y.1 := by
          have := congrArg Subtype.val hp
          simpa [p, hxr] using this
        exact Or.inl ⟨hxr, hpx⟩
      · have hyr : y.1 ≠ r := by
          intro h
          apply hne
          rw [← hp]
          apply Subtype.ext
          simp [p, h]
        have hpy : hT.parent r y.1 = x.1 := by
          have := congrArg Subtype.val hp
          simpa [p, hyr] using this
        exact Or.inr ⟨hyr, hpy⟩
  rw [hEq]
  exact htree

/-- Graph distance in an induced subgraph is at least graph distance in the ambient graph. -/
private theorem dist_le_dist_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (x y : S) :
    G.dist x.1 y.1 ≤ (G.induce S).dist x y := by
  obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
  let q : G.Walk x.1 y.1 := p.map (SimpleGraph.Embedding.induce S).toHom
  have hlen : q.length = p.length := SimpleGraph.Walk.length_map _ _
  exact (SimpleGraph.dist_le q).trans (by rw [hlen, hp])

/-- Every vertex in a finite rooted subtree `rootedSubtree hT r v` has distance at most
`(rootedSubtree hT r v).card - 1` to `v`. -/
private theorem dist_to_subtree_root_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v u : V) (hu : u ∈ rootedSubtree hT r v) :
    T.dist u v ≤ (rootedSubtree hT r v).card - 1 := by
  classical
  have hv_mem : v ∈ (hT.pathTo r u).support := (mem_rootedSubtree hT r v u).mp hu
  let q := (hT.pathTo r u).takeUntil v hv_mem
  have hq_path : q.IsPath := (hT.isPath_pathTo r u).takeUntil hv_mem
  have hq_nodup : q.support.Nodup := hq_path.support_nodup
  have hq_sub : q.support.toFinset ⊆ rootedSubtree hT r v := by
    intro w hw
    rw [List.mem_toFinset] at hw
    rw [mem_rootedSubtree]
    let p₂ := (hT.pathTo r u).dropUntil v hv_mem
    have hcat : (q.takeUntil w hw).append ((q.dropUntil w hw).append p₂) = hT.pathTo r u := by
      rw [SimpleGraph.Walk.append_assoc (q.takeUntil w hw) (q.dropUntil w hw) p₂,
        SimpleGraph.Walk.take_spec q hw]
      exact SimpleGraph.Walk.take_spec (hT.pathTo r u) hv_mem
    have hpath_comb : ((q.dropUntil w hw).append p₂).IsPath := by
      have hnd_u := (hT.isPath_pathTo r u).support_nodup
      rw [← hcat, SimpleGraph.Walk.support_append] at hnd_u
      refine SimpleGraph.Walk.IsPath.mk' ?_
      have htail : ((q.dropUntil w hw).append p₂).support.tail.Nodup :=
        (List.nodup_append.mp hnd_u).2.1
      have hnot : w ∉ ((q.dropUntil w hw).append p₂).support.tail := by
        intro hw_t
        exact (List.nodup_append.mp hnd_u).2.2 w (SimpleGraph.Walk.end_mem_support _) w hw_t rfl
      cases hs : ((q.dropUntil w hw).append p₂).support with
      | nil => exact List.nodup_nil
      | cons a as =>
        have ha : a = w := by
          have hhead := SimpleGraph.Walk.head_support ((q.dropUntil w hw).append p₂)
          simpa [hs] using hhead
        subst ha
        rw [hs] at htail hnot
        exact List.nodup_cons.mpr ⟨hnot, htail⟩
    rw [← hT.eq_pathTo r hpath_comb, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl (SimpleGraph.Walk.end_mem_support _)
  have hcard_le : q.length + 1 ≤ (rootedSubtree hT r v).card := by
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hq_nodup]
    exact Finset.card_le_card hq_sub
  exact (SimpleGraph.dist_le q).trans (by omega)

/-- Triangle inequality for `SimpleGraph.dist` in a connected graph. -/
private theorem graph_dist_triangle {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have h := G.edist_triangle (u := u) (v := v) (w := w)
  rw [← (hconn u w).coe_dist_eq_edist, ← (hconn u v).coe_dist_eq_edist,
    ← (hconn v w).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- Adjacent vertices in a connected graph have graph distance `1`. -/
private theorem graph_dist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (h : G.Adj u v) : G.dist u v = 1 := by
  have h1 : G.edist u v = 1 := G.edist_eq_one_iff_adj.mpr h
  rw [← (hconn u v).coe_dist_eq_edist] at h1
  exact_mod_cast h1

/-- **Tree $k$-bucket decomposition** (Section 2.1–2.2, `main.tex:199-249`): any finite tree `T`
on `n * k` vertices (`n ≥ 1`, `k ≥ 1`) can be partitioned into `n` buckets `B : Fin n → Finset V`
of size `k`, linked by a tree `TB` on `Fin n`, such that:
1. every two vertices in the same bucket lie at distance at most `2k - 2` in `T`, and
2. every two vertices in adjacent buckets of `TB` lie at distance at most `3k - 2` in `T`. -/
theorem exists_tree_k_buckets {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hcard : Fintype.card V = n * k) :
    ∃ (B : Fin n → Finset V) (TB : SimpleGraph (Fin n)),
      IsEquipartition Finset.univ n k B ∧
      TB.IsTree ∧
      (∀ j : Fin n, ∀ x ∈ B j, ∀ y ∈ B j, T.dist x y ≤ 2 * k - 2) ∧
      (∀ j₁ j₂ : Fin n, TB.Adj j₁ j₂ → ∀ x ∈ B j₁, ∀ y ∈ B j₂, T.dist x y ≤ 3 * k - 2) := by
  classical
  induction n generalizing V with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · -- Base case `n = 1`: single bucket `Finset.univ`, diameter `≤ k - 1 ≤ 2k - 2`.
      refine ⟨fun _ => Finset.univ, ⊥, ?_, ?_, ?_, ?_⟩
      · exact
          { pairwiseDisjoint := fun i j hij =>
              absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij
            subset := fun _ => subset_rfl
            cover := fun x _ => ⟨0, Finset.mem_univ x⟩
            card_eq := fun _ => by rw [Finset.card_univ, hcard]; omega }
      · rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨⟨fun a b => by rw [Fin.eq_zero a, Fin.eq_zero b]⟩, ?_⟩
        simp
      · intro _ x _ y _
        obtain ⟨p, hp, hplen⟩ := (hT.connected x y).exists_path_of_dist
        have hle : p.length + 1 ≤ Fintype.card V := by
          rw [← SimpleGraph.Walk.length_support,
            ← List.toFinset_card_of_nodup hp.support_nodup]
          exact Finset.card_le_univ _
        omega
      · intro _ _ h; exact False.elim h
    · -- Inductive step `n + 1` with `n ≥ 1`: root at a leaf `q` and peel a size-`k` bucket `B₀`.
      have hcard_ge2 : 2 ≤ Fintype.card V := by
        have : 2 * 1 ≤ (n + 1) * k := Nat.mul_le_mul (by omega) hk
        omega
      obtain ⟨q, b, hqb, hTqb, hq_child⟩ := exists_leaf_unique_child hT hcard_ge2
      let heavy : Finset V := Finset.univ.filter fun w => k ≤ (rootedSubtree hT q w).card
      have hq_heavy : q ∈ heavy := by
        simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, rootedSubtree_root,
          Finset.card_univ, hcard]
        have : 1 * k ≤ (n + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      obtain ⟨v, hv_heavy, hv_max⟩ :=
        Finset.exists_max_image heavy (fun w => rootedDepth hT q w) ⟨q, hq_heavy⟩
      have hv_ge : k ≤ (rootedSubtree hT q v).card := (Finset.mem_filter.mp hv_heavy).2
      have hchild_lt : ∀ c ∈ childrenFinset hT q v, (rootedSubtree hT q c).card < k := by
        intro c hc
        by_contra hge
        push Not at hge
        have hc_heavy : c ∈ heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hge⟩
        have hle := hv_max c hc_heavy
        have hc_mem := (mem_childrenFinset hT q v c).mp hc
        have hdep := rootedDepth_parent hT q hc_mem.1
        rw [hc_mem.2] at hdep
        omega
      have hvq : v ≠ q := by
        intro hvq_eq
        rw [hvq_eq] at hchild_lt
        have hb_child : b ∈ childrenFinset hT q q := by rw [hq_child]; simp
        have hlt := hchild_lt b hb_child
        have hsub_eq : rootedSubtree hT q b = Finset.univ.erase q := by
          have hdec := rootedSubtree_eq_insert_biUnion_children hT q q
          rw [rootedSubtree_root, hq_child, Finset.singleton_biUnion] at hdec
          have hq_nmem : q ∉ rootedSubtree hT q b := by
            rw [mem_rootedSubtree, SimpleGraph.IsTree.pathTo_self,
              SimpleGraph.Walk.support_nil, List.mem_singleton]
            exact hqb.symm
          ext x
          by_cases hxq : x = q
          · subst hxq; simp [hq_nmem]
          · simp only [Finset.mem_erase, hxq, ne_eq, not_false_eq_true, Finset.mem_univ, and_true]
            have hx_in : x ∈ insert q (rootedSubtree hT q b) := hdec ▸ Finset.mem_univ x
            simpa [hxq] using hx_in
        rw [hsub_eq, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, hcard] at hlt
        have : 2 * k ≤ (n + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      -- Every `x ∈ rootedSubtree hT q v` has `T.dist x v ≤ k - 1`.
      have hdist_v : ∀ x ∈ rootedSubtree hT q v, T.dist x v ≤ k - 1 := by
        intro x hx
        rw [rootedSubtree_eq_insert_biUnion_children hT q v, Finset.mem_insert,
          Finset.mem_biUnion] at hx
        rcases hx with rfl | ⟨c, hc, hxc⟩
        · simp
        · have h1 := dist_to_subtree_root_le hT q c x hxc
          have hc_pos : 1 ≤ (rootedSubtree hT q c).card :=
            Finset.card_pos.mpr ⟨c, self_mem_rootedSubtree hT q c⟩
          have hclt := hchild_lt c hc
          have hcv : T.dist c v = 1 := by
            have hcm := (mem_childrenFinset hT q v c).mp hc
            exact graph_dist_eq_one_of_adj hT.connected (hcm.2 ▸ hT.adj_parent q hcm.1)
          have htri := graph_dist_triangle hT.connected x c v
          omega
      -- Construct `B₀` of size `k` and anchor `u ∉ B₀` such that `B₀ᶜ` induces a tree.
      have hpeel : ∃ (B₀ : Finset V) (u : V),
          B₀.card = k ∧ B₀ ⊆ rootedSubtree hT q v ∧ u ∉ B₀ ∧
          (T.induce ((B₀ᶜ : Finset V) : Set V)).IsTree ∧
          ∀ x ∈ B₀, T.dist x u ≤ k := by
        by_cases heq : (rootedSubtree hT q v).card = k
        · refine ⟨rootedSubtree hT q v, hT.parent q v, heq, subset_rfl, ?_,
            isTree_compl_rootedSubtree hT q hvq, ?_⟩
          · rw [mem_rootedSubtree]
            intro hmem
            have hle := rootedDepth_le_of_mem_pathTo hT q hmem
            have hpar := rootedDepth_parent hT q hvq
            omega
          · intro x hx
            have h1 := hdist_v x hx
            have h2 := graph_dist_eq_one_of_adj hT.connected (hT.adj_parent q hvq)
            have htri := graph_dist_triangle hT.connected x v (hT.parent q v)
            omega
        · -- `|rootedSubtree hT q v| > k`: pick `k` deepest vertices in `rootedSubtree \ {v}`.
          let U : Finset V := (rootedSubtree hT q v).erase v
          have hU_card : k ≤ U.card := by
            rw [Finset.card_erase_of_mem (self_mem_rootedSubtree hT q v)]
            omega
          have hpow_ne : (U.powersetCard k).Nonempty := by
            obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hU_card
            exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSU, hScard⟩⟩
          obtain ⟨B₀, hB₀_mem, hB₀_max⟩ :=
            Finset.exists_max_image (U.powersetCard k)
              (fun S => ∑ w ∈ S, rootedDepth hT q w) hpow_ne
          obtain ⟨hB₀_subU, hB₀_card⟩ := Finset.mem_powersetCard.mp hB₀_mem
          have hv_nmem : v ∉ B₀ := fun hv_in => (Finset.mem_erase.mp (hB₀_subU hv_in)).1 rfl
          have hq_nmem : q ∉ B₀ := by
            intro hq_in
            have hq_sub : q ∈ rootedSubtree hT q v :=
              Finset.erase_subset _ _ (hB₀_subU hq_in)
            rw [mem_rootedSubtree, SimpleGraph.IsTree.pathTo_self,
              SimpleGraph.Walk.support_nil, List.mem_singleton] at hq_sub
            exact hvq hq_sub
          have hclosed : ∀ w ∈ B₀ᶜ, w ≠ q → hT.parent q w ∈ B₀ᶜ := by
            intro w hw hwq
            rw [Finset.mem_compl] at hw ⊢
            intro hp_in
            have hp_U := hB₀_subU hp_in
            have hp_sub : hT.parent q w ∈ rootedSubtree hT q v := Finset.erase_subset _ _ hp_U
            have hw_sub : w ∈ rootedSubtree hT q v := by
              rw [mem_rootedSubtree, pathTo_eq_cons_parent hT q hwq,
                SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ ((mem_rootedSubtree hT q v _).mp hp_sub)
            have hwv : w ≠ v := by
              intro hwv_eq
              rw [hwv_eq] at hp_sub hwq
              have hle := rootedDepth_le_of_mem_pathTo hT q
                ((mem_rootedSubtree hT q v _).mp hp_sub)
              have hpar := rootedDepth_parent hT q hwq
              omega
            have hw_U : w ∈ U := Finset.mem_erase.mpr ⟨hwv, hw_sub⟩
            let B' : Finset V := insert w (B₀.erase (hT.parent q w))
            have hB'_sub : B' ⊆ U :=
              Finset.insert_subset hw_U ((Finset.erase_subset _ _).trans hB₀_subU)
            have hw_ne : w ∉ B₀.erase (hT.parent q w) :=
              fun h => hw (Finset.mem_of_mem_erase h)
            have hB'_card : B'.card = k := by
              rw [Finset.card_insert_of_notMem hw_ne, Finset.card_erase_of_mem hp_in, hB₀_card]
              omega
            have hle := hB₀_max B' (Finset.mem_powersetCard.mpr ⟨hB'_sub, hB'_card⟩)
            have hsum_B' : ∑ z ∈ B', rootedDepth hT q z =
                rootedDepth hT q w + ∑ z ∈ B₀.erase (hT.parent q w), rootedDepth hT q z :=
              Finset.sum_insert hw_ne
            have hsum_B₀ : ∑ z ∈ B₀, rootedDepth hT q z =
                rootedDepth hT q (hT.parent q w) +
                  ∑ z ∈ B₀.erase (hT.parent q w), rootedDepth hT q z :=
              (Finset.add_sum_erase B₀ (fun z => rootedDepth hT q z) hp_in).symm
            have hpar := rootedDepth_parent hT q hwq
            omega
          refine ⟨B₀, v, hB₀_card, hB₀_subU.trans (Finset.erase_subset _ _), hv_nmem,
            isTree_induce_of_parent_closed hT q B₀ᶜ (Finset.mem_compl.mpr hq_nmem) hclosed, ?_⟩
          intro x hx
          exact (hdist_v x (Finset.erase_subset _ _ (hB₀_subU hx))).trans (Nat.sub_le k 1)
      obtain ⟨B₀, u, hB₀_card, hB₀_sub, hu_nmem, hT'_tree, hdist_u⟩ := hpeel
      -- Apply IH to `T' = T.induce B₀ᶜ` on `n * k` vertices.
      let W : Finset V := B₀ᶜ
      have hW_card : Fintype.card W = n * k := by
        rw [Fintype.card_coe, Finset.card_compl, hB₀_card, hcard]
        have : (n + 1) * k = n * k + k := by ring
        omega
      obtain ⟨B', TB', hB'_eq, hTB'_tree, hB'_intra, hB'_adj⟩ :=
        ih (V := W) hT'_tree hn_pos hW_card
      obtain ⟨j₀, hj₀⟩ := hB'_eq.cover ⟨u, Finset.mem_compl.mpr hu_nmem⟩ (Finset.mem_univ _)
      let B : Fin (n + 1) → Finset V :=
        Fin.cases B₀ (fun j => (B' j).map ⟨Subtype.val, Subtype.val_injective⟩)
      let pTB : Fin (n + 1) → Fin (n + 1) :=
        Fin.cases j₀.succ (fun j => (hTB'_tree.parent j₀ j).succ)
      let TB : SimpleGraph (Fin (n + 1)) := SimpleGraph.parentGraph pTB
      have hTB_tree : TB.IsTree := by
        let rTB : Fin (n + 1) → ℕ :=
          Fin.cases 1 (fun j => rootedDepth hTB'_tree j₀ j)
        refine isTree_parentGraph_of_rank_lt j₀.succ pTB rTB (by simp [pTB]) ?_
        intro a ha
        refine Fin.cases ?_ ?_ a ha
        · intro _
          simp [pTB, rTB]
        · intro j hj
          have hjj0 : j ≠ j₀ := fun h => hj (congrArg Fin.succ h)
          simp only [pTB, rTB, Fin.cases_succ]
          have hpar := rootedDepth_parent hTB'_tree j₀ hjj0
          omega
      have hTB_adj : ∀ a b : Fin (n + 1), TB.Adj a b →
          (a = 0 ∧ b = j₀.succ) ∨ (a = j₀.succ ∧ b = 0) ∨
          (∃ (i j : Fin n), a = i.succ ∧ b = j.succ ∧ TB'.Adj i j) := by
        intro a b
        refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
        · intro hab
          rw [SimpleGraph.parentGraph_adj] at hab
          exact absurd rfl hab.1
        · intro j hab
          rw [SimpleGraph.parentGraph_adj] at hab
          rcases hab.2 with h1 | h2
          · simp only [pTB, Fin.cases_zero] at h1
            exact Or.inl ⟨rfl, h1.symm⟩
          · simp only [pTB, Fin.cases_succ] at h2
            exact absurd h2 (Fin.succ_ne_zero _)
        · intro i hab
          rw [SimpleGraph.parentGraph_adj] at hab
          rcases hab.2 with h1 | h2
          · simp only [pTB, Fin.cases_succ] at h1
            exact absurd h1 (Fin.succ_ne_zero _)
          · simp only [pTB, Fin.cases_zero] at h2
            exact Or.inr (Or.inl ⟨h2.symm, rfl⟩)
        · intro j i hab
          rw [SimpleGraph.parentGraph_adj] at hab
          rcases hab with ⟨hne, h1 | h2⟩
          · simp only [pTB, Fin.cases_succ, Fin.succ_inj] at h1
            have hi : i ≠ j₀ := fun h => hne (by rw [← h1, h, hTB'_tree.parent_self])
            exact Or.inr (Or.inr ⟨i, j, rfl, rfl,
              (hTB'_tree.adj_iff_parent j₀).mpr (Or.inl ⟨hi, h1⟩)⟩)
          · simp only [pTB, Fin.cases_succ, Fin.succ_inj] at h2
            have hj : j ≠ j₀ := fun h => hne (by rw [← h2, h, hTB'_tree.parent_self])
            exact Or.inr (Or.inr ⟨i, j, rfl, rfl,
              (hTB'_tree.adj_iff_parent j₀).mpr (Or.inr ⟨hj, h2⟩)⟩)
      have hB_eq : IsEquipartition Finset.univ (n + 1) k B := by
        refine ⟨?_, fun _ => Finset.subset_univ _, ?_, ?_⟩
        · intro a b
          refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
          · intro hab; exact absurd rfl hab
          · intro j _
            rw [Finset.disjoint_left]
            intro x hx0 hxj
            simp only [B, Fin.cases_zero, Fin.cases_succ, Finset.mem_map,
              Function.Embedding.coeFn_mk] at hx0 hxj
            obtain ⟨y, _, rfl⟩ := hxj
            exact Finset.mem_compl.mp y.2 hx0
          · intro i _
            rw [Finset.disjoint_left]
            intro x hxi hx0
            simp only [B, Fin.cases_zero, Fin.cases_succ, Finset.mem_map,
              Function.Embedding.coeFn_mk] at hx0 hxi
            obtain ⟨y, _, rfl⟩ := hxi
            exact Finset.mem_compl.mp y.2 hx0
          · intro j i hab
            have hij' : i ≠ j := fun h => hab (congrArg Fin.succ h)
            simp only [B, Fin.cases_succ]
            rw [Finset.disjoint_left]
            intro x hxi hxj
            obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hxi
            obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_map.mp hxj
            have : y₁ = y₂ := Subtype.ext hEq.symm
            subst this
            exact Finset.disjoint_left.mp (hB'_eq.pairwiseDisjoint hij') hy₁ hy₂
        · intro x _
          by_cases hx : x ∈ B₀
          · exact ⟨0, hx⟩
          · obtain ⟨j, hj⟩ := hB'_eq.cover ⟨x, Finset.mem_compl.mpr hx⟩ (Finset.mem_univ _)
            exact ⟨j.succ, Finset.mem_map.mpr ⟨⟨x, Finset.mem_compl.mpr hx⟩, hj, rfl⟩⟩
        · intro a
          refine Fin.cases hB₀_card (fun j => ?_) a
          simp only [B, Fin.cases_succ, Finset.card_map, hB'_eq.card_eq j]
      refine ⟨B, TB, hB_eq, hTB_tree, ?_, ?_⟩
      · intro a x hx y hy
        refine Fin.cases ?_ ?_ a hx hy
        · intro hx0 hy0
          have hx' := hdist_v x (hB₀_sub hx0)
          have hy' := hdist_v y (hB₀_sub hy0)
          have htri := graph_dist_triangle hT.connected x v y
          rw [SimpleGraph.dist_comm (u := v) (v := y)] at htri
          omega
        · intro j hxj hyj
          obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxj
          obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyj
          exact (dist_le_dist_induce hT'_tree.connected x' y').trans (hB'_intra j x' hx' y' hy')
      · intro a b hab x hx y hy
        rcases hTB_adj a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩
        · obtain ⟨y', hy', hyEq⟩ := Finset.mem_map.mp hy
          dsimp only [Function.Embedding.coeFn_mk] at hyEq
          subst hyEq
          have h1 := hdist_u x hx
          have h2 : T.dist u y'.1 ≤ 2 * k - 2 :=
            (dist_le_dist_induce hT'_tree.connected ⟨u, Finset.mem_compl.mpr hu_nmem⟩ y').trans
              (hB'_intra j₀ _ hj₀ y' hy')
          have htri := graph_dist_triangle hT.connected x u y'.1
          omega
        · obtain ⟨x', hx', hxEq⟩ := Finset.mem_map.mp hx
          dsimp only [Function.Embedding.coeFn_mk] at hxEq
          subst hxEq
          have h1 := hdist_u y hy
          have h2 : T.dist x'.1 u ≤ 2 * k - 2 :=
            (dist_le_dist_induce hT'_tree.connected x' ⟨u, Finset.mem_compl.mpr hu_nmem⟩).trans
              (hB'_intra j₀ x' hx' _ hj₀)
          have htri := graph_dist_triangle hT.connected x'.1 u y
          rw [SimpleGraph.dist_comm (u := u) (v := y)] at htri
          omega
        · obtain ⟨x', hx', hxEq⟩ := Finset.mem_map.mp hx
          obtain ⟨y', hy', hyEq⟩ := Finset.mem_map.mp hy
          dsimp only [Function.Embedding.coeFn_mk] at hxEq hyEq
          subst hxEq; subst hyEq
          exact (dist_le_dist_induce hT'_tree.connected x' y').trans
            (hB'_adj i j hij x' hx' y' hy')

/-! ### Constructing a $k$-DBST solution from any spanning tree via König labeling -/

/-- Given any spanning tree `T` on `V` and an `(n, k)`-equipartition `A` of `V` (`n ≥ 1, k ≥ 1`),
combining `exists_tree_k_buckets` with Theorem 2 (`exists_common_partition_labeling`) produces a
feasible `k`-DBST solution with bottleneck at most `(3k - 2) * bottleneck T`. -/
theorem exists_dbst_of_isTree {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {A : Fin n → Finset V}
    (hA : IsEquipartition Finset.univ n k A)
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ sol : DBSTSolution A k,
      sol.bottleneck ≤ ((3 * k - 2 : ℕ) : ℝ) * bottleneck T := by
  classical
  have hcard : Fintype.card V = n * k := by
    rw [← Finset.card_univ]; exact hA.card_total
  obtain ⟨B, TB, hB, hTB, _, hTB_dist⟩ := exists_tree_k_buckets hT hn hk hcard
  obtain ⟨label, hlabA, hlabB⟩ := exists_common_partition_labeling hk hA hB
  let verts : Fin k → Finset V := fun c => Finset.univ.filter fun x => label x = c
  let rep : ∀ c : Fin k, Fin n → verts c := fun c j =>
    ⟨(hlabB j c).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlabB j c).choose_spec.1.2⟩⟩
  have hrep_mem : ∀ c j, (rep c j).1 ∈ B j := fun c j => (hlabB j c).choose_spec.1.1
  have hrep_bij : ∀ c : Fin k, Function.Bijective (rep c) := by
    intro c
    refine ⟨?_, ?_⟩
    · intro j₁ j₂ hEq
      by_contra hne
      have hval : (rep c j₁).1 = (rep c j₂).1 := congrArg Subtype.val hEq
      exact Finset.disjoint_left.mp (hB.pairwiseDisjoint hne) (hrep_mem c j₁) (hval ▸ hrep_mem c j₂)
    · intro ⟨x, hx⟩
      have hlabx : label x = c := (Finset.mem_filter.mp hx).2
      obtain ⟨j, hxj⟩ := hB.cover x (Finset.mem_univ x)
      refine ⟨j, Subtype.ext ?_⟩
      exact ((hlabB j c).choose_spec.2 x ⟨hxj, hlabx⟩).symm
  let eqv : ∀ c : Fin k, Fin n ≃ verts c := fun c => Equiv.ofBijective (rep c) (hrep_bij c)
  let tree : ∀ c : Fin k, SimpleGraph (verts c) := fun c => TB.comap (eqv c).symm
  let sol : DBSTSolution A k :=
    { verts := verts
      tree := tree
      isTree := fun c => isTree_comap_equiv hTB (eqv c).symm
      pairwiseDisjoint := fun c₁ c₂ hne => by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne (((Finset.mem_filter.mp hx₁).2).symm.trans (Finset.mem_filter.mp hx₂).2)
      hitsTuple := fun c i => by
        obtain ⟨x, ⟨hxA, hlabx⟩, huniq⟩ := hlabA i c
        refine ⟨x, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlabx⟩, hxA⟩, ?_⟩
        rintro y ⟨hyV, hyA⟩
        exact huniq y ⟨hyA, (Finset.mem_filter.mp hyV).2⟩ }
  refine ⟨sol, ?_⟩
  rw [DBSTSolution.bottleneck_le_iff _
    (mul_nonneg (Nat.cast_nonneg _) (bottleneck_nonneg T))]
  intro c
  refine bottleneck_le_mul_of_forall_dist_le hT.connected fun x y hxy => ?_
  have hx_mem : x.1 ∈ B ((eqv c).symm x) := by
    have := hrep_mem c ((eqv c).symm x)
    have hEq : rep c ((eqv c).symm x) = x := (eqv c).apply_symm_apply x
    rwa [hEq] at this
  have hy_mem : y.1 ∈ B ((eqv c).symm y) := by
    have := hrep_mem c ((eqv c).symm y)
    have hEq : rep c ((eqv c).symm y) = y := (eqv c).apply_symm_apply y
    rwa [hEq] at this
  exact hTB_dist _ _ hxy x.1 hx_mem y.1 hy_mem

/-! ### Theorem 3 and Section 2.1 (4-approximation for 2-DBST) -/

/-- Auxiliary: an edge of a connected tree `sol.tree c` crosses the cut `(S₁, S₁ᶜ)` if `sol.verts c`
meets both `S₁` and `S₁ᶜ`, yielding `dist u v ≤ sol.bottleneck`. -/
private theorem mst_edge_le_dbst_of_crosses {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T)
    {u v : V} (huv : T.Adj u v)
    {n k : ℕ} {A : Fin n → Finset V} (sol : DBSTSolution A k)
    {c : Fin k} {a b : V} (haV : a ∈ sol.verts c) (hbV : b ∈ sol.verts c)
    (ha : a ∈ SimpleGraph.edgeSide T u v) (hb : b ∉ SimpleGraph.edgeSide T u v) :
    dist u v ≤ sol.bottleneck := by
  have hwalk : ∀ {x y : sol.verts c} (p : (sol.tree c).Walk x y),
      x.1 ∈ SimpleGraph.edgeSide T u v → y.1 ∉ SimpleGraph.edgeSide T u v →
      dist u v ≤ bottleneck (sol.tree c) := by
    intro x y p
    induction p with
    | nil => intro hx hy; exact absurd hx hy
    | @cons x y z hxy q ih =>
      intro hx hz
      by_cases hy : y.1 ∈ SimpleGraph.edgeSide T u v
      · exact ih hy hz
      · exact (mst_cut_weight_le hMST huv hx hy).trans
          (dist_le_bottleneck (G := sol.tree c) hxy)
  obtain ⟨p⟩ := (sol.isTree c).connected ⟨a, haV⟩ ⟨b, hbV⟩
  exact (hwalk p ha hb).trans (sol.bottleneck_tree_le c)

/-- Auxiliary: if no tree of a `k`-DBST solution crosses `(S₁, S₁ᶜ)`, then every tuple `A i` has
the exact same intersection cardinality with `S₁` (equal to the number of trees inside `S₁`). -/
private theorem card_inter_eq_of_no_crossing {V : Type*} [Fintype V] [DecidableEq V]
    {n k : ℕ} {A : Fin n → Finset V} (hA : IsEquipartition Finset.univ n k A)
    (opt : DBSTSolution A k) (S₁ : Finset V)
    (hno : ∀ c : Fin k, opt.verts c ⊆ S₁ ∨ Disjoint (opt.verts c) S₁) (i : Fin n) :
    (A i ∩ S₁).card = (Finset.univ.filter fun c : Fin k => opt.verts c ⊆ S₁).card := by
  classical
  let f : Fin k → V := fun c => (opt.hitsTuple c i).choose
  have hf_mem : ∀ c, f c ∈ opt.verts c ∧ f c ∈ A i := fun c => (opt.hitsTuple c i).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hEq
    by_contra hne
    exact Finset.disjoint_left.mp (opt.pairwiseDisjoint hne) (hf_mem c₁).1 (hEq ▸ (hf_mem c₂).1)
  have hf_img : Finset.univ.image f = A i := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hf_mem c).2
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
        hA.card_eq i]
  let C₁ : Finset (Fin k) := Finset.univ.filter fun c => opt.verts c ⊆ S₁
  have hEq : A i ∩ S₁ = C₁.image f := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, C₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxA, hxS⟩
      rw [← hf_img] at hxA
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxA
      refine ⟨c, ?_, rfl⟩
      rcases hno c with hsub | hdisj
      · exact hsub
      · exact absurd hxS (Finset.disjoint_left.mp hdisj (hf_mem c).1)
    · rintro ⟨c, hcsub, rfl⟩
      exact ⟨(hf_mem c).2, hcsub (hf_mem c).1⟩
  rw [hEq, Finset.card_image_of_injective _ hf_inj]

/-- Helper: restrict an `(n, k)`-equipartition `A` of `V` to a subset `S` when every tuple meets
`S` in exactly `k'` elements. -/
private def restrictEquipartition {V : Type*} [DecidableEq V] {n : ℕ}
    (A : Fin n → Finset V) (S : Finset V) : Fin n → Finset S :=
  fun i => Finset.univ.filter fun x : S => x.1 ∈ A i

private theorem isEquipartition_restrict {V : Type*} [Fintype V] [DecidableEq V] {n k k' : ℕ}
    {A : Fin n → Finset V} (hA : IsEquipartition Finset.univ n k A) (S : Finset V)
    (hcard : ∀ i : Fin n, (A i ∩ S).card = k') :
    IsEquipartition Finset.univ n k' (restrictEquipartition A S) := by
  refine ⟨?_, fun _ => Finset.subset_univ _, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [restrictEquipartition, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact Finset.disjoint_left.mp (hA.pairwiseDisjoint hij) hxi hxj
  · intro x _
    obtain ⟨i, hi⟩ := hA.cover x.1 (Finset.mem_univ x.1)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩
  · intro i
    have hEq :
        (restrictEquipartition A S i).map ⟨Subtype.val, Subtype.val_injective⟩ = A i ∩ S := by
      ext x
      simp only [restrictEquipartition, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk, Finset.mem_inter]
      refine ⟨fun ⟨y, hy, hxy⟩ => ⟨hxy ▸ hy, hxy ▸ y.2⟩,
        fun ⟨hxA, hxS⟩ => ⟨⟨x, hxS⟩, hxA, rfl⟩⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hEq, hcard i]

private theorem cast_finset_val_eq {V : Type*} {s t : Finset V} {h : s = t} (x : s) :
    (Equiv.cast (congrArg (fun u : Finset V => ↥u) h) x).1 = x.1 := by
  subst h; rfl

/-- Helper: combine a `k₁`-DBST solution on `S₁` and a `k₂`-DBST solution on `S₁ᶜ` into a
`(k₁ + k₂)`-DBST solution on `V` with bottleneck `≤ max sol₁.bottleneck sol₂.bottleneck`. -/
private theorem exists_combineDBST {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]
    {n k₁ k₂ : ℕ} {A : Fin n → Finset V} (S₁ : Finset V)
    (sol₁ : DBSTSolution (restrictEquipartition A S₁) k₁)
    (sol₂ : DBSTSolution (restrictEquipartition A S₁ᶜ) k₂) :
    ∃ sol : DBSTSolution A (k₁ + k₂),
      sol.bottleneck ≤ max sol₁.bottleneck sol₂.bottleneck := by
  classical
  let e : Fin (k₁ + k₂) ≃ Fin k₁ ⊕ Fin k₂ := finSumFinEquiv.symm
  let emb : ∀ {S : Finset V}, S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let verts : Fin (k₁ + k₂) → Finset V := fun c =>
    match e c with
    | Sum.inl c₁ => (sol₁.verts c₁).map emb
    | Sum.inr c₂ => (sol₂.verts c₂).map emb
  let eqvSub : ∀ {S : Finset V} (U : Finset S), U ≃ U.map emb := fun {S} U =>
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hmem : x.1 ∈ U.map emb := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hmem).choose_spec.2)
      right_inv := fun ⟨y, hy⟩ =>
        Subtype.ext (Finset.mem_map.mp hy).choose_spec.2 }
  have heqvSub_symm_val : ∀ {S : Finset V} (U : Finset S) (y : U.map emb),
      ((eqvSub U).symm y).1.1 = y.1 := fun U y =>
    (Finset.mem_map.mp y.2).choose_spec.2
  let tree : ∀ c : Fin (k₁ + k₂), SimpleGraph (verts c) := fun c =>
    match h : e c with
    | Sum.inl c₁ =>
      have hV : verts c = (sol₁.verts c₁).map emb := by simp [verts, h]
      (sol₁.tree c₁).comap
        ((Equiv.cast (congrArg (fun s : Finset V => ↥s) hV)).trans (eqvSub (sol₁.verts c₁)).symm)
    | Sum.inr c₂ =>
      have hV : verts c = (sol₂.verts c₂).map emb := by simp [verts, h]
      (sol₂.tree c₂).comap
        ((Equiv.cast (congrArg (fun s : Finset V => ↥s) hV)).trans (eqvSub (sol₂.verts c₂)).symm)
  let sol : DBSTSolution A (k₁ + k₂) :=
    { verts := verts
      tree := tree
      isTree := fun c => by
        dsimp only [tree]
        split
        · exact isTree_comap_equiv (sol₁.isTree _) _
        · exact isTree_comap_equiv (sol₂.isTree _) _
      pairwiseDisjoint := fun a b hab => by
        have hab' : e a ≠ e b := fun h => hab (e.injective h)
        dsimp only [verts]
        rcases ha : e a with c₁ | c₂ <;> rcases hb : e b with d₁ | d₂
        · have hcd : c₁ ≠ d₁ := fun h => hab' (by rw [ha, hb, h])
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_map.mp hx₂
          have : y₁ = y₂ := Subtype.ext hEq.symm
          subst this
          exact Finset.disjoint_left.mp (sol₁.pairwiseDisjoint hcd) hy₁ hy₂
        · rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨y₂, _, hEq⟩ := Finset.mem_map.mp hx₂
          dsimp only [emb, Function.Embedding.coeFn_mk] at hEq
          exact Finset.mem_compl.mp y₂.2 (hEq.symm ▸ y₁.2)
        · rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨y₂, _, hEq⟩ := Finset.mem_map.mp hx₂
          dsimp only [emb, Function.Embedding.coeFn_mk] at hEq
          exact Finset.mem_compl.mp y₁.2 (hEq ▸ y₂.2)
        · have hcd : c₂ ≠ d₂ := fun h => hab' (by rw [ha, hb, h])
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_map.mp hx₂
          have : y₁ = y₂ := Subtype.ext hEq.symm
          subst this
          exact Finset.disjoint_left.mp (sol₂.pairwiseDisjoint hcd) hy₁ hy₂
      hitsTuple := fun c i => by
        dsimp only [verts]
        cases h : e c with
        | inl c₁ =>
          obtain ⟨x, ⟨hxV, hxA⟩, huniq⟩ := sol₁.hitsTuple c₁ i
          have hxA' : x.1 ∈ A i := (Finset.mem_filter.mp hxA).2
          refine ⟨x.1, ⟨Finset.mem_map.mpr ⟨x, hxV, rfl⟩, hxA'⟩, ?_⟩
          rintro y ⟨hyV, hyA⟩
          obtain ⟨y', hy'V, rfl⟩ := Finset.mem_map.mp hyV
          have := huniq y' ⟨hy'V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA⟩⟩
          exact congrArg Subtype.val this
        | inr c₂ =>
          obtain ⟨x, ⟨hxV, hxA⟩, huniq⟩ := sol₂.hitsTuple c₂ i
          have hxA' : x.1 ∈ A i := (Finset.mem_filter.mp hxA).2
          refine ⟨x.1, ⟨Finset.mem_map.mpr ⟨x, hxV, rfl⟩, hxA'⟩, ?_⟩
          rintro y ⟨hyV, hyA⟩
          obtain ⟨y', hy'V, rfl⟩ := Finset.mem_map.mp hyV
          have := huniq y' ⟨hy'V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA⟩⟩
          exact congrArg Subtype.val this }
  refine ⟨sol, ?_⟩
  have hnn : 0 ≤ max sol₁.bottleneck sol₂.bottleneck :=
    le_trans sol₁.bottleneck_nonneg (le_max_left _ _)
  rw [DBSTSolution.bottleneck_le_iff _ hnn]
  intro c
  rw [bottleneck_le_iff hnn]
  intro x y hxy
  dsimp only [sol, tree] at hxy
  split at hxy
  · next c₁ h =>
    have h1 := dist_le_bottleneck (G := sol₁.tree c₁) hxy
    have hV : verts c = (sol₁.verts c₁).map emb := by simp [verts, h]
    rw [Subtype.dist_eq, Subtype.dist_eq, Equiv.trans_apply, Equiv.trans_apply,
      heqvSub_symm_val, heqvSub_symm_val, cast_finset_val_eq (h := hV),
      cast_finset_val_eq (h := hV)] at h1
    exact h1.trans ((sol₁.bottleneck_tree_le c₁).trans (le_max_left _ _))
  · next c₂ h =>
    have h1 := dist_le_bottleneck (G := sol₂.tree c₂) hxy
    have hV : verts c = (sol₂.verts c₂).map emb := by simp [verts, h]
    rw [Subtype.dist_eq, Subtype.dist_eq, Equiv.trans_apply, Equiv.trans_apply,
      heqvSub_symm_val, heqvSub_symm_val, cast_finset_val_eq (h := hV),
      cast_finset_val_eq (h := hV)] at h1
    exact h1.trans ((sol₂.bottleneck_tree_le c₂).trans (le_max_right _ _))

/-- Helper: restrict a subset of trees of a `k`-DBST solution (whose vertices all lie in `S`) into
a `k'`-DBST solution on `S`. -/
private theorem exists_restricted_dbst {V : Type*} [DecidableEq V] [PseudoMetricSpace V]
    {n k k' : ℕ} {A : Fin n → Finset V} (opt : DBSTSolution A k) (S : Finset V) (C : Finset (Fin k))
    (hC_card : C.card = k') (hC_sub : ∀ c ∈ C, opt.verts c ⊆ S) :
    ∃ opt' : DBSTSolution (restrictEquipartition A S) k', opt'.bottleneck ≤ opt.bottleneck := by
  classical
  let eC : Fin k' ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card])).symm
  let verts' : Fin k' → Finset S := fun j =>
    Finset.univ.filter fun x : S => x.1 ∈ opt.verts (eC j).1
  let eqv : ∀ j : Fin k', verts' j ≃ opt.verts (eC j).1 := fun j =>
    { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y =>
        ⟨⟨y.1, hC_sub (eC j).1 (eC j).2 y.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun ⟨_, _⟩ => by apply Subtype.ext; rfl }
  let tree' : ∀ j : Fin k', SimpleGraph (verts' j) := fun j =>
    (opt.tree (eC j).1).comap (eqv j)
  let opt' : DBSTSolution (restrictEquipartition A S) k' :=
    { verts := verts'
      tree := tree'
      isTree := fun j => isTree_comap_equiv (opt.isTree (eC j).1) (eqv j)
      pairwiseDisjoint := fun j₁ j₂ hne => by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have hneC : (eC j₁).1 ≠ (eC j₂).1 := fun h => hne (eC.injective (Subtype.ext h))
        exact Finset.disjoint_left.mp (opt.pairwiseDisjoint hneC)
          (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
      hitsTuple := fun j i => by
        obtain ⟨x, ⟨hxV, hxA⟩, huniq⟩ := opt.hitsTuple (eC j).1 i
        have hxS : x ∈ S := hC_sub (eC j).1 (eC j).2 hxV
        refine ⟨⟨x, hxS⟩, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩⟩, ?_⟩
        rintro ⟨y, hyS⟩ ⟨hyV, hyA⟩
        exact Subtype.ext (huniq y ⟨(Finset.mem_filter.mp hyV).2, (Finset.mem_filter.mp hyA).2⟩) }
  refine ⟨opt', ?_⟩
  rw [DBSTSolution.bottleneck_le_iff _ opt.bottleneck_nonneg]
  intro j
  rw [bottleneck_le_iff opt.bottleneck_nonneg]
  intro x y hxy
  have h1 : dist (eqv j x).1 (eqv j y).1 ≤ bottleneck (opt.tree (eC j).1) :=
    dist_le_bottleneck (G := opt.tree (eC j).1) hxy
  exact h1.trans (opt.bottleneck_tree_le (eC j).1)

private theorem dbst_bottleneck_cast {V : Type*} [PseudoMetricSpace V]
    {n k₁ k₂ : ℕ} {A : Fin n → Finset V} (h : k₁ = k₂) (sol : DBSTSolution A k₁) :
    (h ▸ sol : DBSTSolution A k₂).bottleneck = sol.bottleneck := by
  subst h; rfl

/-- Dual-invariant core of **Theorem 3**: given an MST `T` of `(⊤, edgeDist)`
and an `(n, k)`-equipartition `A` of `V` (`n ≥ 1`, `k ≥ 1`), there exists a `k`-DBST solution `sol`
whose bottleneck is at most `(3k - 2) * bottleneck T` AND at most `(3k - 2) * opt.bottleneck` for
every feasible `k`-DBST solution `opt`. -/
theorem exists_kDBST_approx_of_mst {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {A : Fin n → Finset V}
    (hA : IsEquipartition Finset.univ n k A)
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T) :
    ∃ sol : DBSTSolution A k,
      sol.bottleneck ≤ ((3 * k - 2 : ℕ) : ℝ) * bottleneck T ∧
      ∀ opt : DBSTSolution A k, sol.bottleneck ≤ ((3 * k - 2 : ℕ) : ℝ) * opt.bottleneck := by
  classical
  induction k using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    by_cases hn1 : n = 1
    · obtain ⟨sol, _⟩ := exists_dbst_of_isTree hn hk hA hMST.1.2
      have hzero : sol.bottleneck = 0 := by
        apply le_antisymm _ sol.bottleneck_nonneg
        rw [DBSTSolution.bottleneck_le_iff _ le_rfl]
        intro c
        rw [bottleneck_le_iff le_rfl]
        intro x y hxy
        have hcard_c : (sol.verts c).card = 1 := by
          obtain ⟨z, ⟨hzV, _⟩, huniq⟩ := sol.hitsTuple c ⟨0, hn⟩
          have hEq : sol.verts c = {z} := by
            ext w
            simp only [Finset.mem_singleton]
            refine ⟨fun hw => ?_, fun hw => hw ▸ hzV⟩
            obtain ⟨i, hwi⟩ := hA.cover w (Finset.mem_univ w)
            have hi0 : i = ⟨0, hn⟩ := Fin.ext (by have := i.2; omega)
            exact huniq w ⟨hw, hi0 ▸ hwi⟩
          rw [hEq, Finset.card_singleton]
        have hsub : Subsingleton (sol.verts c) :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe, hcard_c])
        exact absurd (Subsingleton.elim x y) hxy.ne
      refine ⟨sol,
        by rw [hzero]; exact mul_nonneg (Nat.cast_nonneg _) (bottleneck_nonneg T),
        fun opt => by rw [hzero]; exact mul_nonneg (Nat.cast_nonneg _) opt.bottleneck_nonneg⟩
    have hn2 : 2 ≤ n := by omega
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨sol, hsolT⟩ := exists_dbst_of_isTree hn le_rfl hA hMST.1.2
      refine ⟨sol, hsolT, fun opt => ?_⟩
      have hV0 : opt.verts 0 = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨i, hxi⟩ := hA.cover x (Finset.mem_univ x)
        obtain ⟨y, ⟨hyV, hyA⟩, _⟩ := opt.hitsTuple 0 i
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hA.card_eq i)
        have h1 : x = z := Finset.mem_singleton.mp (hz ▸ hxi)
        have h2 : y = z := Finset.mem_singleton.mp (hz ▸ hyA)
        rw [h1, ← h2]
        exact hyV
      let H : SimpleGraph V :=
        (opt.tree 0).comap (Equiv.ofBijective (fun x : V => (⟨x, hV0 ▸ Finset.mem_univ x⟩ :
          opt.verts 0)) ⟨fun _ _ h => congrArg Subtype.val h, fun ⟨x, _⟩ => ⟨x, rfl⟩⟩)
      have hH_conn : H.Connected := by
        have : Nonempty V := by
          have : 0 < Fintype.card V := by
            rw [← Finset.card_univ, hA.card_total]; exact Nat.mul_pos hn Nat.one_pos
          exact Fintype.card_pos_iff.mp this
        refine ⟨fun a b => ?_⟩
        obtain ⟨p⟩ := (opt.isTree 0).connected ⟨a, hV0 ▸ Finset.mem_univ a⟩
          ⟨b, hV0 ▸ Finset.mem_univ b⟩
        exact ⟨p.map ⟨Subtype.val, fun h => h⟩⟩
      have hT_le : bottleneck T ≤ bottleneck H := mst_bottleneck_le_of_connected hMST hH_conn
      have hH_le : bottleneck H ≤ opt.bottleneck := by
        rw [bottleneck_le_iff opt.bottleneck_nonneg]
        intro x y hxy
        exact (dist_le_bottleneck (G := opt.tree 0) hxy).trans (opt.bottleneck_tree_le 0)
      calc sol.bottleneck ≤ ((3 * 1 - 2 : ℕ) : ℝ) * bottleneck T := hsolT
        _ ≤ ((3 * 1 - 2 : ℕ) : ℝ) * opt.bottleneck :=
          mul_le_mul_of_nonneg_left (hT_le.trans hH_le) (Nat.cast_nonneg _)
    have hk2 : 2 ≤ k := by omega
    have hcard_V : Fintype.card V = n * k := by rw [← Finset.card_univ]; exact hA.card_total
    have hcard_ge2 : 2 ≤ Fintype.card V := by nlinarith
    obtain ⟨u, v, huv, hlong⟩ := exists_longest_edge_of_isTree hMST.1.2 hcard_ge2
    set S₁ : Finset V := SimpleGraph.edgeSide T u v
    by_cases hconst : ∀ i : Fin n, (A i ∩ S₁).card = (A ⟨0, hn⟩ ∩ S₁).card
    · set k₁ := (A ⟨0, hn⟩ ∩ S₁).card
      have hk1_pos : 1 ≤ k₁ := by
        by_contra h0
        have hk1_0 : k₁ = 0 := by omega
        obtain ⟨i, hui⟩ := hA.cover u (Finset.mem_univ u)
        have huS : u ∈ S₁ := SimpleGraph.mem_edgeSide_self u v
        have hpos : 0 < (A i ∩ S₁).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hui, huS⟩⟩
        rw [hconst i] at hpos
        omega
      have hk1_lt : k₁ < k := by
        by_contra hge
        have hk1_eq : k₁ = k := le_antisymm
          ((Finset.card_le_card Finset.inter_subset_left).trans (hA.card_eq _).le) (by omega)
        obtain ⟨i, hvi⟩ := hA.cover v (Finset.mem_univ v)
        have hvS : v ∉ S₁ := SimpleGraph.notMem_edgeSide_of_isAcyclic hMST.1.2.isAcyclic huv
        have hsub : A i ∩ S₁ ⊆ (A i).erase v := by
          intro x hx
          obtain ⟨hxA, hxS⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hxS), hxA⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hvi, hA.card_eq i, hconst i] at hle
        omega
      set k₂ := k - k₁
      have hk2_pos : 1 ≤ k₂ := by omega
      have hk2_lt : k₂ < k := by omega
      have hcard_S2 : ∀ i : Fin n, (A i ∩ S₁ᶜ).card = k₂ := by
        intro i
        have hsum : (A i ∩ S₁).card + (A i ∩ S₁ᶜ).card = (A i).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
            Finset.mem_compl.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2)]
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          tauto
        rw [hconst i, hA.card_eq i] at hsum
        omega
      have hA₁ := isEquipartition_restrict hA S₁ hconst
      have hA₂ := isEquipartition_restrict hA S₁ᶜ hcard_S2
      have hMST₁ := mst_induce_edgeSide_isMST hMST huv
      have hSc_eq : SimpleGraph.edgeSide T v u = S₁ᶜ := SimpleGraph.edgeSide_swap hMST.1.2 huv
      have hMST₂ : SimpleGraph.IsMST (⊤ : SimpleGraph (S₁ᶜ : Finset V)) edgeDist
          (T.induce ((S₁ᶜ : Finset V) : Set V)) := by
        have h := mst_induce_edgeSide_isMST hMST huv.symm
        rwa [hSc_eq] at h
      obtain ⟨sol₁, hsol₁_T, hsol₁_opt⟩ := ih k₁ hk1_lt hk1_pos hA₁ hMST₁
      obtain ⟨sol₂, hsol₂_T, hsol₂_opt⟩ := ih k₂ hk2_lt hk2_pos hA₂ hMST₂
      obtain ⟨sol0, hsol0_le⟩ := exists_combineDBST S₁ sol₁ sol₂
      have hk_sum : k₁ + k₂ = k := by omega
      let sol : DBSTSolution A k := hk_sum ▸ sol0
      have hsol_bn : sol.bottleneck = sol0.bottleneck := dbst_bottleneck_cast hk_sum sol0
      have hsol_le_max : sol.bottleneck ≤ max sol₁.bottleneck sol₂.bottleneck := by
        rw [hsol_bn]; exact hsol0_le
      have hc1_le : ((3 * k₁ - 2 : ℕ) : ℝ) ≤ ((3 * k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hc2_le : ((3 * k₂ - 2 : ℕ) : ℝ) ≤ ((3 * k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hsol_T : sol.bottleneck ≤ ((3 * k - 2 : ℕ) : ℝ) * bottleneck T := by
        refine hsol_le_max.trans (max_le ?_ ?_)
        · calc sol₁.bottleneck
              ≤ ((3 * k₁ - 2 : ℕ) : ℝ) * bottleneck (T.induce (S₁ : Set V)) := hsol₁_T
            _ ≤ ((3 * k - 2 : ℕ) : ℝ) * bottleneck T :=
              mul_le_mul hc1_le (bottleneck_induce_le T S₁) (bottleneck_nonneg _)
                (Nat.cast_nonneg _)
        · calc sol₂.bottleneck
              ≤ ((3 * k₂ - 2 : ℕ) : ℝ) * bottleneck (T.induce ((S₁ᶜ : Finset V) : Set V)) :=
                hsol₂_T
            _ ≤ ((3 * k - 2 : ℕ) : ℝ) * bottleneck T :=
              mul_le_mul hc2_le (bottleneck_induce_le T S₁ᶜ) (bottleneck_nonneg _)
                (Nat.cast_nonneg _)
      refine ⟨sol, hsol_T, fun opt => ?_⟩
      by_cases hcross : ∃ (c : Fin k) (a b : V),
          a ∈ opt.verts c ∧ b ∈ opt.verts c ∧ a ∈ S₁ ∧ b ∉ S₁
      · obtain ⟨c, a, b, haV, hbV, haS, hbS⟩ := hcross
        have hT_le : bottleneck T ≤ opt.bottleneck := by
          rw [← hlong]
          exact mst_edge_le_dbst_of_crosses hMST huv opt haV hbV haS hbS
        exact hsol_T.trans (mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _))
      · push Not at hcross
        have hno : ∀ c : Fin k, opt.verts c ⊆ S₁ ∨ Disjoint (opt.verts c) S₁ := by
          intro c
          by_cases hex : ∃ a ∈ opt.verts c, a ∈ S₁
          · obtain ⟨a, haV, haS⟩ := hex
            exact Or.inl fun b hbV => hcross c a b haV hbV haS
          · push Not at hex
            exact Or.inr (Finset.disjoint_left.mpr fun a haV haS => hex a haV haS)
        let C₁ : Finset (Fin k) := Finset.univ.filter fun c => opt.verts c ⊆ S₁
        have hC₁_card : C₁.card = k₁ :=
          (card_inter_eq_of_no_crossing hA opt S₁ hno ⟨0, hn⟩).symm
        have hC₁_sub : ∀ c ∈ C₁, opt.verts c ⊆ S₁ := fun c hc => (Finset.mem_filter.mp hc).2
        have hC₁_disj : ∀ c ∉ C₁, Disjoint (opt.verts c) S₁ := fun c hc =>
          (hno c).resolve_left fun hsub => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hsub⟩)
        have hC₂_card : C₁ᶜ.card = k₂ := by
          rw [Finset.card_compl, Fintype.card_fin, hC₁_card]
        have hC₂_sub : ∀ c ∈ C₁ᶜ, opt.verts c ⊆ S₁ᶜ := fun c hc x hx =>
          Finset.mem_compl.mpr (Finset.disjoint_left.mp (hC₁_disj c (Finset.mem_compl.mp hc)) hx)
        obtain ⟨opt₁, hopt₁⟩ := exists_restricted_dbst opt S₁ C₁ hC₁_card hC₁_sub
        obtain ⟨opt₂, hopt₂⟩ := exists_restricted_dbst opt S₁ᶜ C₁ᶜ hC₂_card hC₂_sub
        refine hsol_le_max.trans (max_le ?_ ?_)
        · calc sol₁.bottleneck ≤ ((3 * k₁ - 2 : ℕ) : ℝ) * opt₁.bottleneck := hsol₁_opt opt₁
            _ ≤ ((3 * k - 2 : ℕ) : ℝ) * opt.bottleneck :=
              mul_le_mul hc1_le hopt₁ opt₁.bottleneck_nonneg (Nat.cast_nonneg _)
        · calc sol₂.bottleneck ≤ ((3 * k₂ - 2 : ℕ) : ℝ) * opt₂.bottleneck := hsol₂_opt opt₂
            _ ≤ ((3 * k - 2 : ℕ) : ℝ) * opt.bottleneck :=
              mul_le_mul hc2_le hopt₂ opt₂.bottleneck_nonneg (Nat.cast_nonneg _)
    · push Not at hconst
      obtain ⟨i₀, hi₀⟩ := hconst
      obtain ⟨sol, hsolT⟩ := exists_dbst_of_isTree hn hk hA hMST.1.2
      refine ⟨sol, hsolT, fun opt => ?_⟩
      have hT_le : bottleneck T ≤ opt.bottleneck := by
        by_contra hlt
        have hno : ∀ c : Fin k, opt.verts c ⊆ S₁ ∨ Disjoint (opt.verts c) S₁ := by
          intro c
          by_cases hex : ∃ a ∈ opt.verts c, a ∈ S₁
          · obtain ⟨a, haV, haS⟩ := hex
            refine Or.inl fun b hbV => ?_
            by_contra hbS
            have hle := mst_edge_le_dbst_of_crosses hMST huv opt haV hbV haS hbS
            rw [hlong] at hle
            exact hlt hle
          · push Not at hex
            exact Or.inr (Finset.disjoint_left.mpr fun a haV haS => hex a haV haS)
        have h1 := card_inter_eq_of_no_crossing hA opt S₁ hno i₀
        have h2 := card_inter_eq_of_no_crossing hA opt S₁ hno ⟨0, hn⟩
        exact hi₀ (h1.trans h2.symm)
      exact hsolT.trans (mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _))

/-- **Theorem 3 (`\label{kDBST-thr}`, metric approximation guarantee)**: For every `k ≥ 1` (in
particular `k ≥ 2`) and every `(n, k)`-equipartition `A` (`n ≥ 1`) of a finite pseudometric space
`V`, there exists a feasible `k`-DBST solution `sol` with
`sol.bottleneck ≤ (3k - 2) * opt.bottleneck` for every feasible `k`-DBST solution `opt`. -/
theorem exists_kDBST_approx {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {A : Fin n → Finset V}
    (hA : IsEquipartition Finset.univ n k A) :
    ∃ sol : DBSTSolution A k,
      ∀ opt : DBSTSolution A k, sol.bottleneck ≤ ((3 * k - 2 : ℕ) : ℝ) * opt.bottleneck := by
  have : Nonempty V := by
    have : 0 < Fintype.card V := by
      rw [← Finset.card_univ, hA.card_total]; exact Nat.mul_pos hn hk
    exact Fintype.card_pos_iff.mp this
  obtain ⟨T, hMST⟩ := exists_mst_complete V
  obtain ⟨sol, _, hopt⟩ := exists_kDBST_approx_of_mst hn hk hA hMST
  exact ⟨sol, hopt⟩

/-- **Section 2.1**: `4`-approximation for the metric `2`-DBST problem
(`k = 2`, where `3 * 2 - 2 = 4`). -/
theorem exists_twoDBST_approx {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Finset V}
    (hA : IsEquipartition Finset.univ n 2 A) :
    ∃ sol : DBSTSolution A 2,
      ∀ opt : DBSTSolution A 2, sol.bottleneck ≤ 4 * opt.bottleneck := by
  obtain ⟨sol, hopt⟩ := exists_kDBST_approx hn (by omega) hA
  exact ⟨sol, fun opt => by simpa using hopt opt⟩

/-! ### Remark (`main.tex:256`): tightness of the $2k - 2$ intra-bucket distance bound -/

/-- Vertices of the spider tree with `k + 1` legs of length `k - 1` (`1 + (k + 1)(k - 1) = k²`
vertices when `k ≥ 2`): `none` is the center and `some (i, j)` is the `(j + 1)`-st vertex along
leg `i`. -/
abbrev SpiderVert (k : ℕ) : Type := Option (Fin (k + 1) × Fin (k - 1))

/-- Parent pointer for the spider tree rooted at its center `none`. -/
def spiderParent (k : ℕ) : SpiderVert k → SpiderVert k
  | none => none
  | some (i, j) =>
    if h : j.1 = 0 then none else some (i, ⟨j.1 - 1, by omega⟩)

/-- The spider tree with `k + 1` legs of length `k - 1`. -/
def spiderTree (k : ℕ) : SimpleGraph (SpiderVert k) :=
  SimpleGraph.parentGraph (spiderParent k)

/-- `spiderTree k` is a tree. -/
theorem isTree_spiderTree (k : ℕ) : (spiderTree k).IsTree := by
  let rk : SpiderVert k → ℕ
    | none => 0
    | some (_, j) => j.1 + 1
  refine isTree_parentGraph_of_rank_lt none (spiderParent k) rk rfl ?_
  intro v hv
  cases v with
  | none => exact absurd rfl hv
  | some ij =>
    rcases ij with ⟨i, j⟩
    dsimp only [spiderParent]
    split_ifs with h
    · dsimp only [rk]; omega
    · dsimp only [rk]; omega

/-- Distance lower bound between vertices on distinct legs of `spiderTree k`. -/
theorem spiderTree_dist_legs {k : ℕ} {i₁ i₂ : Fin (k + 1)} {j₁ j₂ : Fin (k - 1)} (hne : i₁ ≠ i₂) :
    j₁.1 + j₂.1 + 2 ≤ (spiderTree k).dist (some (i₁, j₁)) (some (i₂, j₂)) := by
  let coord : SpiderVert k → ℤ
    | none => 0
    | some (i, j) => if i = i₁ then -((j.1 : ℤ) + 1) else ((j.1 : ℤ) + 1)
  have hedge : ∀ a b : SpiderVert k, (spiderTree k).Adj a b → |coord a - coord b| ≤ 1 := by
    have hpar : ∀ a : SpiderVert k, |coord a - coord (spiderParent k a)| ≤ 1 := by
      intro a
      cases a with
      | none => simp [spiderParent, coord]
      | some ij =>
        rcases ij with ⟨i, j⟩
        dsimp only [spiderParent]
        split_ifs with h0
        · dsimp only [coord]; split_ifs <;> simp [h0]
        · dsimp only [coord]
          have : 1 ≤ j.1 := Nat.pos_of_ne_zero h0
          split_ifs <;> (rw [abs_le]; constructor <;> omega)
    intro a b hab
    rcases (SimpleGraph.parentGraph_adj.mp hab).2 with rfl | rfl
    · exact hpar a
    · rw [abs_sub_comm]; exact hpar b
  have hwalk : ∀ {a b : SpiderVert k} (p : (spiderTree k).Walk a b),
      |coord a - coord b| ≤ (p.length : ℤ) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hedge x y hxy
      have htri : |coord x - coord z| ≤ |coord x - coord y| + |coord y - coord z| := by
        simpa [sub_add_sub_cancel] using abs_add_le (coord x - coord y) (coord y - coord z)
      linarith
  obtain ⟨p, hp⟩ :=
    ((isTree_spiderTree k).connected (some (i₁, j₁)) (some (i₂, j₂))).exists_walk_length_eq_dist
  have hle := hwalk p
  rw [hp] at hle
  have hc1 : coord (some (i₁, j₁)) = -((j₁.1 : ℤ) + 1) := by simp [coord]
  have hc2 : coord (some (i₂, j₂)) = ((j₂.1 : ℤ) + 1) := by simp [coord, hne.symm]
  rw [hc1, hc2] at hle
  have hdiff : |(-((j₁.1 : ℤ) + 1) - ((j₂.1 : ℤ) + 1))| = ((j₁.1 + j₂.1 + 2 : ℕ) : ℤ) := by
    have : -((j₁.1 : ℤ) + 1) - ((j₂.1 : ℤ) + 1) = -((j₁.1 + j₂.1 + 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiff] at hle
  exact_mod_cast hle

/-- **Remark (`main.tex:256`)**: On the spider tree with `k + 1` legs of length `k - 1` (`k ≥ 2`,
having `k * k` vertices), in *any* equipartition into `k` buckets of size `k`, some bucket contains
two vertices at tree distance at least `2k - 2`. -/
theorem k_bucket_spider_lower_bound {k : ℕ} (hk : 2 ≤ k)
    (B : Fin k → Finset (SpiderVert k))
    (hB : IsEquipartition Finset.univ k k B) :
    ∃ j : Fin k, ∃ x ∈ B j, ∃ y ∈ B j, 2 * k - 2 ≤ (spiderTree k).dist x y := by
  let leaf : Fin (k + 1) → SpiderVert k := fun i => some (i, ⟨k - 2, by omega⟩)
  let bucketOf : Fin (k + 1) → Fin k := fun i => (hB.cover (leaf i) (Finset.mem_univ _)).choose
  have hmem : ∀ i, leaf i ∈ B (bucketOf i) := fun i =>
    (hB.cover (leaf i) (Finset.mem_univ _)).choose_spec
  have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨i₁, i₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucketOf hcard_lt
  refine ⟨bucketOf i₁, leaf i₁, hmem i₁, leaf i₂, hEq ▸ hmem i₂, ?_⟩
  let coord : SpiderVert k → ℤ
    | none => 0
    | some (i, j) => if i = i₁ then -((j.1 : ℤ) + 1) else ((j.1 : ℤ) + 1)
  have hedge : ∀ a b : SpiderVert k, (spiderTree k).Adj a b → |coord a - coord b| ≤ 1 := by
    have hpar : ∀ a : SpiderVert k, |coord a - coord (spiderParent k a)| ≤ 1 := by
      intro a
      cases a with
      | none => simp [spiderParent, coord]
      | some ij =>
        rcases ij with ⟨i, j⟩
        dsimp only [spiderParent]
        split_ifs with h0
        · dsimp only [coord]
          split_ifs <;> simp [h0]
        · dsimp only [coord]
          have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero h0
          split_ifs <;> (rw [abs_le]; constructor <;> omega)
    intro a b hab
    rcases (SimpleGraph.parentGraph_adj.mp hab).2 with rfl | rfl
    · exact hpar a
    · rw [abs_sub_comm]; exact hpar b
  have hwalk : ∀ {a b : SpiderVert k} (p : (spiderTree k).Walk a b),
      |coord a - coord b| ≤ (p.length : ℤ) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hedge x y hxy
      have htri : |coord x - coord z| ≤ |coord x - coord y| + |coord y - coord z| := by
        simpa [sub_add_sub_cancel] using abs_add_le (coord x - coord y) (coord y - coord z)
      linarith
  obtain ⟨p, hp⟩ :=
    ((isTree_spiderTree k).connected (leaf i₁) (leaf i₂)).exists_walk_length_eq_dist
  have hle := hwalk p
  rw [hp] at hle
  have hc1 : coord (leaf i₁) = -((k - 1 : ℕ) : ℤ) := by
    simp only [leaf, coord, ↓reduceIte]; omega
  have hc2 : coord (leaf i₂) = ((k - 1 : ℕ) : ℤ) := by
    simp only [leaf, coord, hne.symm, ↓reduceIte]; omega
  rw [hc1, hc2] at hle
  have hdiff : |(-((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ))| = ((2 * k - 2 : ℕ) : ℤ) := by
    have : -((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) = -((2 * k - 2 : ℕ) : ℤ) := by omega
    rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiff] at hle
  exact_mod_cast hle

/-! ### Section 1.2 TSP Extensions: $k$-DTSP ($3(3k - 2)$-approx) and $2$-DTSP ($12$-approx) -/

/-- A feasible solution to the $k$-disjoint bottleneck TSP ($k$-DTSP) problem: `k` pairwise
vertex-disjoint tours each visiting exactly one point from every tuple `A i`. -/
@[ext]
structure DTSPSolution {V : Type*} {n : ℕ} (A : Fin n → Finset V) (k : ℕ) where
  /-- Vertex set of each of the `k` disjoint tours. -/
  verts : Fin k → Finset V
  /-- Tour on each vertex set `verts c`. -/
  tour : ∀ c : Fin k, BottleneckTour (verts c)
  /-- The `k` tours are pairwise vertex-disjoint. -/
  pairwiseDisjoint : Pairwise fun c₁ c₂ => Disjoint (verts c₁) (verts c₂)
  /-- Each tour visits exactly one point from each tuple `A i`. -/
  hitsTuple : ∀ c : Fin k, ∀ i : Fin n, ∃! x : V, x ∈ verts c ∧ x ∈ A i

/-- Bottleneck of a $k$-DTSP solution: maximum bottleneck over all `k` tours. -/
noncomputable def DTSPSolution.bottleneck {V : Type*} [PseudoMetricSpace V]
    {n k : ℕ} {A : Fin n → Finset V} (sol : DTSPSolution A k) : ℝ :=
  ((Finset.univ.sup fun c : Fin k => Real.toNNReal (sol.tour c).bottleneck : NNReal) : ℝ)

theorem DTSPSolution.bottleneck_tour_le {V : Type*} [PseudoMetricSpace V]
    {n k : ℕ} {A : Fin n → Finset V} (sol : DTSPSolution A k) (c : Fin k) :
    (sol.tour c).bottleneck ≤ sol.bottleneck := by
  have h1 : Real.toNNReal (sol.tour c).bottleneck ≤
      Finset.univ.sup (fun c : Fin k => Real.toNNReal (sol.tour c).bottleneck) :=
    Finset.le_sup (f := fun c : Fin k => Real.toNNReal (sol.tour c).bottleneck) (Finset.mem_univ c)
  have h2 : ((Real.toNNReal (sol.tour c).bottleneck : NNReal) : ℝ) ≤ sol.bottleneck := by
    exact_mod_cast h1
  rwa [Real.coe_toNNReal _ (sol.tour c).bottleneck_nonneg] at h2

/-- **Section 1.2 (`main.tex:139-141`)**: Converting each tree of the `(3k - 2)`-approximate
`k`-DBST solution into a bottleneck tour via Karaganis's theorem (`T³` is Hamiltonian) yields a
`3(3k - 2)`-approximation for metric `k`-DTSP (`n ≥ 1`, `k ≥ 1`). -/
theorem exists_kDTSP_approx {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {A : Fin n → Finset V}
    (hA : IsEquipartition Finset.univ n k A) :
    ∃ sol : DTSPSolution A k,
      ∀ opt : DTSPSolution A k,
        sol.bottleneck ≤ (3 * ((3 * k - 2 : ℕ) : ℝ)) * opt.bottleneck := by
  classical
  obtain ⟨dbst, hdbst⟩ := exists_kDBST_approx hn hk hA
  have htour : ∀ c : Fin k, ∃ τ : BottleneckTour (dbst.verts c),
      τ.bottleneck ≤ 3 * bottleneck (dbst.tree c) := fun c =>
    exists_tour_of_isTree_le_three_mul (dbst.isTree c)
  let sol : DTSPSolution A k :=
    { verts := dbst.verts
      tour := fun c => (htour c).choose
      pairwiseDisjoint := dbst.pairwiseDisjoint
      hitsTuple := dbst.hitsTuple }
  refine ⟨sol, fun opt => ?_⟩
  have htr_opt : ∀ c : Fin k, ∃ T : SimpleGraph (opt.verts c),
      T.IsTree ∧ bottleneck T ≤ (opt.tour c).bottleneck := by
    intro c
    have : Nonempty (opt.verts c) :=
      ⟨⟨(opt.hitsTuple c ⟨0, hn⟩).choose, (opt.hitsTuple c ⟨0, hn⟩).choose_spec.1.1⟩⟩
    exact exists_isTree_of_tour_le (opt.tour c)
  let optTree : DBSTSolution A k :=
    { verts := opt.verts
      tree := fun c => (htr_opt c).choose
      isTree := fun c => (htr_opt c).choose_spec.1
      pairwiseDisjoint := opt.pairwiseDisjoint
      hitsTuple := opt.hitsTuple }
  have hopt_le : optTree.bottleneck ≤ opt.bottleneck := by
    have hnn : 0 ≤ opt.bottleneck := NNReal.coe_nonneg _
    rw [DBSTSolution.bottleneck_le_iff _ hnn]
    intro c
    exact (htr_opt c).choose_spec.2.trans (opt.bottleneck_tour_le c)
  have hsol_le : sol.bottleneck ≤ 3 * dbst.bottleneck := by
    have hnn : 0 ≤ 3 * dbst.bottleneck := mul_nonneg (by norm_num) dbst.bottleneck_nonneg
    lift (3 * dbst.bottleneck) to NNReal using hnn with B hB
    rw [DTSPSolution.bottleneck, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro c _
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sol.tour c).bottleneck_nonneg, hB]
    exact ((htour c).choose_spec).trans
      (mul_le_mul_of_nonneg_left (dbst.bottleneck_tree_le c) (by norm_num))
  calc sol.bottleneck ≤ 3 * dbst.bottleneck := hsol_le
    _ ≤ 3 * (((3 * k - 2 : ℕ) : ℝ) * optTree.bottleneck) :=
      mul_le_mul_of_nonneg_left (hdbst optTree) (by norm_num)
    _ ≤ 3 * (((3 * k - 2 : ℕ) : ℝ) * opt.bottleneck) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hopt_le (Nat.cast_nonneg _)) (by norm_num)
    _ = (3 * ((3 * k - 2 : ℕ) : ℝ)) * opt.bottleneck := by ring

/-- **Section 1.2 (`main.tex:141`)**: `12`-approximation for metric `2`-DTSP. -/
theorem exists_twoDTSP_approx {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Finset V}
    (hA : IsEquipartition Finset.univ n 2 A) :
    ∃ sol : DTSPSolution A 2,
      ∀ opt : DTSPSolution A 2, sol.bottleneck ≤ 12 * opt.bottleneck := by
  obtain ⟨sol, hopt⟩ := exists_kDTSP_approx hn (by omega) hA
  exact ⟨sol, fun opt => by convert hopt opt using 2; norm_num⟩

end Papers.arxiv_2111_05780
