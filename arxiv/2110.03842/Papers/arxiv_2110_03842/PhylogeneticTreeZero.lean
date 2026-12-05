module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.PhylogeneticTreeDAG

/-!
# Canonical Phylogenetic Tree Extraction from `k = 0` Tree-Child DAGs

This module extracts a canonical nonplanar phylogenetic tree `dagToPhylogeneticTree h` of type
`PhylogeneticTree m` from any `k = 0` tree-child DAG `(D, leaf)` on `m + 1` leaves, and
constructs the inverse leaf-preserving digraph isomorphism back from `treeDAG`:

- `dagSubtree`, `dagSubtree_leaf`, `dagSubtree_isTreeNode`: recursive `symmBranch` subtree
  extraction along `D.vertexHeight`.
- `rootChild`, `dagToPhylogeneticTree`, `dagToPhylogeneticTree_treeDAG_eq`: left inverse on
  `PhylogeneticTree m`.
- `leftChild`, `rightChild`, `followPath`, `treeDAG_dagToPhylogeneticTree_iso`,
  `dagToPhylogeneticTree_eq_of_iso`: explicit path-following digraph isomorphism from
  `treeDAG (dagToPhylogeneticTree h).val` to `D` and invariance under leaf-preserving
  isomorphisms.

## Source correspondence

- `bij-OTCs.tex`:
  - Remark 1 (lines 61--63): canonical extraction and isomorphism uniqueness showing that
    every `k = 0` tree-child DAG determines and is determined by a `PhylogeneticTree m`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph
open scoped Nat

/-! ### Section 1: Extracting Canonical `PhylogeneticTree` from Tree-Child DAGs with `k = 0` -/

/-- Recursive extraction of the canonical binary tree shape rooted at `v` in a `k = 0` tree-child
DAG `(D, leaf)`. Only evaluated on non-root vertices (`¬ IsRootNode D v`). -/
@[expose] noncomputable def dagSubtree {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) (v : V) : BinaryTreeShape ℕ :=
  let _ : DecidablePred (IsLeafNode D) := Classical.decPred (IsLeafNode D)
  let _ : DecidablePred (IsTreeNode D) := Classical.decPred (IsTreeNode D)
  if hv : IsLeafNode D v then
    .leaf (Classical.choose (show v ∈ Set.range leaf by rw [h.range_leaf]; exact hv)).1
  else if htv : IsTreeNode D v then
    let w₁ := htv.exists_outNeighbors.choose
    let w₂ := htv.exists_outNeighbors.choose_spec.choose
    have hspec : w₁ ≠ w₂ ∧ D.outNeighborSet v = {w₁, w₂} :=
      htv.exists_outNeighbors.choose_spec.choose_spec
    have _hw₁ : D.vertexHeight w₁ < D.vertexHeight v :=
      Digraph.succ_vertexHeight_le_of_adj h.isAcyclic
        (by rw [← mem_outNeighborSet_iff, hspec.2]; simp)
    have _hw₂ : D.vertexHeight w₂ < D.vertexHeight v :=
      Digraph.succ_vertexHeight_le_of_adj h.isAcyclic
        (by rw [← mem_outNeighborSet_iff, hspec.2]; simp)
    BinaryTreeShape.symmBranch (dagSubtree h w₁) (dagSubtree h w₂)
  else
    .leaf 0
termination_by D.vertexHeight v

/-- At a labeled leaf `leaf x`, `dagSubtree h (leaf x)` equals `.leaf x.1`. -/
theorem dagSubtree_leaf {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) (x : Finset.Icc 1 n) :
    dagSubtree h (leaf x) = .leaf x.1 := by
  rw [dagSubtree, dite_eq_left (h.isLeafNode_leaf x)]
  have hspec : leaf (Classical.choose (show leaf x ∈ Set.range leaf by
      rw [h.range_leaf]; exact h.isLeafNode_leaf x)) = leaf x :=
    Classical.choose_spec (show leaf x ∈ Set.range leaf by
      rw [h.range_leaf]; exact h.isLeafNode_leaf x)
  rw [leaf.injective hspec]

private theorem disjoint_reachable_of_adj_ne {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf)
    {v u₁ u₂ z : V} (h₁ : D.Adj v u₁) (h₂ : D.Adj v u₂) (hne : u₁ ≠ u₂)
    (hz₁ : ReflTransGen D.Adj u₁ z) (hz₂ : ReflTransGen D.Adj u₂ z) : False := by
  have hof := h.isOutForest_of_zero
  rcases hof.comparable_of_reflTransGen_right hz₁ hz₂ with h12 | h21
  · obtain ⟨p, hup, hpu₂⟩ := TransGen.tail'_iff.mp
      ((reflTransGen_iff_eq_or_transGen.mp h12).resolve_left hne.symm)
    have hpv : p = v := hof.eq_of_adj_right hpu₂ h₂
    rw [hpv] at hup
    exact h.isAcyclic v (TransGen.head' h₁ hup)
  · obtain ⟨p, hup, hpu₁⟩ := TransGen.tail'_iff.mp
      ((reflTransGen_iff_eq_or_transGen.mp h21).resolve_left hne)
    have hpv : p = v := hof.eq_of_adj_right hpu₁ h₁
    rw [hpv] at hup
    exact h.isAcyclic v (TransGen.head' h₂ hup)

private theorem not_isRootNode_of_adj {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (_h : IsTreeChildDAG D n 0 leaf) {u v : V}
    (hadj : D.Adj u v) : ¬ IsRootNode D v := by
  intro hroot
  exact hroot.isSource u hadj

private theorem dagSubtree_invariants {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) :
    ∀ (m : ℕ) (v : V), D.vertexHeight v = m → ¬ IsRootNode D v →
      (dagSubtree h v).IsCanonical ∧ (dagSubtree h v).leafLabels.Nodup ∧
        ∀ a : ℕ, a ∈ (dagSubtree h v).leafLabels ↔
          ∃ x : Finset.Icc 1 n, x.1 = a ∧ ReflTransGen D.Adj v (leaf x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hm hnr
    rcases h.node_category v with hroot | hleaf | htree | hret
    · exact (hnr hroot).elim
    · have hv_mem : v ∈ Set.range leaf := h.range_leaf ▸ hleaf
      obtain ⟨x, rfl⟩ := hv_mem
      rw [dagSubtree_leaf]
      refine ⟨by simp, by simp, fun a ↦ ?_⟩
      simp only [BinaryTreeShape.leafLabels_leaf, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨x, rfl, .refl⟩
      · rintro ⟨y, rfl, hxy⟩
        have hyx : leaf y = leaf x := hleaf.isSink.eq_of_reflTransGen hxy
        rw [leaf.injective hyx]
    · have hnl : ¬ IsLeafNode D v := fun hl ↦ by have := hl.2; have := htree.2; omega
      let w₁ := htree.exists_outNeighbors.choose
      let w₂ := htree.exists_outNeighbors.choose_spec.choose
      have hspec : w₁ ≠ w₂ ∧ D.outNeighborSet v = {w₁, w₂} :=
        htree.exists_outNeighbors.choose_spec.choose_spec
      have hadj₁ : D.Adj v w₁ := by rw [← mem_outNeighborSet_iff, hspec.2]; simp
      have hadj₂ : D.Adj v w₂ := by rw [← mem_outNeighborSet_iff, hspec.2]; simp
      have hht₁ : D.vertexHeight w₁ < m :=
        hm ▸ Digraph.succ_vertexHeight_le_of_adj h.isAcyclic hadj₁
      have hht₂ : D.vertexHeight w₂ < m :=
        hm ▸ Digraph.succ_vertexHeight_le_of_adj h.isAcyclic hadj₂
      obtain ⟨hc₁, hd₁, hmem₁⟩ := ih (D.vertexHeight w₁) hht₁ w₁ rfl
        (not_isRootNode_of_adj h hadj₁)
      obtain ⟨hc₂, hd₂, hmem₂⟩ := ih (D.vertexHeight w₂) hht₂ w₂ rfl
        (not_isRootNode_of_adj h hadj₂)
      have hdisj : List.Disjoint (dagSubtree h w₁).leafLabels (dagSubtree h w₂).leafLabels := by
        intro a ha₁ ha₂
        obtain ⟨x₁, rfl, hx₁⟩ := (hmem₁ a).mp ha₁
        obtain ⟨x₂, hx₁₂, hx₂⟩ := (hmem₂ x₁.1).mp ha₂
        have hx_eq : x₁ = x₂ := Subtype.ext hx₁₂.symm
        subst hx_eq
        exact disjoint_reachable_of_adj_ne h hadj₁ hadj₂ hspec.1 hx₁ hx₂
      have hmin_ne : (dagSubtree h w₁).minLabel ≠ (dagSubtree h w₂).minLabel :=
        fun hmin ↦ hdisj (BinaryTreeShape.minLabel_mem_leafLabels _)
          (hmin ▸ BinaryTreeShape.minLabel_mem_leafLabels _)
      have hsub_eq : dagSubtree h v =
          BinaryTreeShape.symmBranch (dagSubtree h w₁) (dagSubtree h w₂) := by
        conv_lhs => rw [dagSubtree]
        rw [dite_eq_right hnl, dite_eq_left htree]
      rw [hsub_eq]
      refine ⟨BinaryTreeShape.isCanonical_symmBranch hmin_ne hc₁ hc₂, ?_, fun a ↦ ?_⟩
      · refine (BinaryTreeShape.leafLabels_symmBranch_perm _ _).nodup_iff.mpr ?_
        exact List.nodup_append.mpr ⟨hd₁, hd₂, fun _ ha _ hb heq ↦ hdisj ha (heq ▸ hb)⟩
      · rw [(BinaryTreeShape.leafLabels_symmBranch_perm _ _).mem_iff, List.mem_append,
          hmem₁ a, hmem₂ a]
        constructor
        · rintro (⟨x, rfl, hwx⟩ | ⟨x, rfl, hwx⟩)
          · exact ⟨x, rfl, .head hadj₁ hwx⟩
          · exact ⟨x, rfl, .head hadj₂ hwx⟩
        · rintro ⟨x, rfl, hvx⟩
          rcases ReflTransGen.cases_head hvx with heq | ⟨u, huv, hux⟩
          · exact (hnl (heq ▸ h.isLeafNode_leaf x)).elim
          · have hu_mem : u ∈ ({w₁, w₂} : Set V) := hspec.2 ▸ huv
            rcases Set.mem_insert_iff.mp hu_mem with rfl | hu2
            · left; exact ⟨x, rfl, hux⟩
            · rw [Set.mem_singleton_iff.mp hu2] at hux
              right; exact ⟨x, rfl, hux⟩
    · exact (h.not_isReticulationNode_of_zero v hret).elim

private theorem dagSubtree_isCanonical {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {v : V} (hnr : ¬ IsRootNode D v) :
    (dagSubtree h v).IsCanonical :=
  (dagSubtree_invariants h (D.vertexHeight v) v rfl hnr).1

private theorem mem_leafLabels_dagSubtree_iff {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {v : V} (hnr : ¬ IsRootNode D v)
    (a : ℕ) :
    a ∈ (dagSubtree h v).leafLabels ↔
      ∃ x : Finset.Icc 1 n, x.1 = a ∧ ReflTransGen D.Adj v (leaf x) :=
  (dagSubtree_invariants h (D.vertexHeight v) v rfl hnr).2.2 a

private theorem minLabel_dagSubtree_ne_of_adj {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {v u₁ u₂ : V}
    (h₁ : D.Adj v u₁) (h₂ : D.Adj v u₂) (hne : u₁ ≠ u₂) :
    (dagSubtree h u₁).minLabel ≠ (dagSubtree h u₂).minLabel := by
  have hm₁ := BinaryTreeShape.minLabel_mem_leafLabels (dagSubtree h u₁)
  have hm₂ := BinaryTreeShape.minLabel_mem_leafLabels (dagSubtree h u₂)
  rw [mem_leafLabels_dagSubtree_iff h (not_isRootNode_of_adj h h₁)] at hm₁
  rw [mem_leafLabels_dagSubtree_iff h (not_isRootNode_of_adj h h₂)] at hm₂
  intro heq
  obtain ⟨x₁, hx₁_eq, hr₁⟩ := hm₁
  obtain ⟨x₂, hx₂_eq, hr₂⟩ := hm₂
  have hx_eq : x₁ = x₂ := Subtype.ext (hx₁_eq.trans (heq.trans hx₂_eq.symm))
  subst hx_eq
  exact disjoint_reachable_of_adj_ne h h₁ h₂ hne hr₁ hr₂

/-- For any tree node `v` with distinct children `{u₁, u₂}`, `dagSubtree h v` equals
`BinaryTreeShape.symmBranch (dagSubtree h u₁) (dagSubtree h u₂)`. -/
theorem dagSubtree_isTreeNode {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {v u₁ u₂ : V}
    (htv : IsTreeNode D v) (hne : u₁ ≠ u₂) (hout : D.outNeighborSet v = {u₁, u₂}) :
    dagSubtree h v = BinaryTreeShape.symmBranch (dagSubtree h u₁) (dagSubtree h u₂) := by
  have hnl : ¬ IsLeafNode D v := fun hl ↦ by have := hl.2; have := htv.2; omega
  let w₁ := htv.exists_outNeighbors.choose
  let w₂ := htv.exists_outNeighbors.choose_spec.choose
  have hspec : w₁ ≠ w₂ ∧ D.outNeighborSet v = {w₁, w₂} :=
    htv.exists_outNeighbors.choose_spec.choose_spec
  have hsub_eq : dagSubtree h v =
      BinaryTreeShape.symmBranch (dagSubtree h w₁) (dagSubtree h w₂) := by
    conv_lhs => rw [dagSubtree]
    rw [dite_eq_right hnl, dite_eq_left htv]
  rw [hsub_eq]
  have hw₁_in : w₁ ∈ D.outNeighborSet v := hspec.2.symm ▸ Set.mem_insert w₁ {w₂}
  have hw₂_in : w₂ ∈ D.outNeighborSet v :=
    hspec.2.symm ▸ Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)
  rw [hout] at hw₁_in hw₂_in
  rcases Set.mem_insert_iff.mp hw₁_in with hw₁₁ | hw₁₂
  · rcases Set.mem_insert_iff.mp hw₂_in with hw₂₁ | hw₂₂
    · exact absurd (hw₁₁.trans hw₂₁.symm) hspec.1
    · rw [hw₁₁, Set.mem_singleton_iff.mp hw₂₂]
  · rw [Set.mem_singleton_iff.mp hw₁₂]
    rcases Set.mem_insert_iff.mp hw₂_in with hw₂₁ | hw₂₂
    · rw [hw₂₁]
      refine BinaryTreeShape.symmBranch_comm _ _ ?_
      have hadj₁ : D.Adj v u₁ := mem_outNeighborSet_iff.mp (hout.symm ▸ Set.mem_insert u₁ {u₂})
      have hadj₂ : D.Adj v u₂ :=
        mem_outNeighborSet_iff.mp (hout.symm ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂))
      exact minLabel_dagSubtree_ne_of_adj h hadj₂ hadj₁ hne.symm
    · exact absurd ((Set.mem_singleton_iff.mp hw₁₂).trans (Set.mem_singleton_iff.mp hw₂₂).symm)
        hspec.1

/-- The unique child of the root vertex in a tree-child DAG. -/
@[expose] noncomputable def rootChild {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n k leaf) : V :=
  h.isRootNode_root.existsUnique_adj.choose

/-- `D.Adj h.root (rootChild h)` holds. -/
theorem adj_rootChild {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n k leaf) : D.Adj h.root (rootChild h) :=
  h.isRootNode_root.existsUnique_adj.choose_spec.1

/-- `rootChild h` is not a root node. -/
theorem not_isRootNode_rootChild {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n k leaf) :
    ¬ IsRootNode D (rootChild h) := fun hr ↦ hr.isSource h.root (adj_rootChild h)

private theorem nodup_count_eq_one {α : Type*} [BEq α] [LawfulBEq α] {L : List α}
    (hnd : L.Nodup) {x : α} (hx : x ∈ L) : L.count x = 1 := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.count_cons, beq_iff_eq]
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp [List.count_eq_zero.mpr hnd.1]
    · have hax : a ≠ x := fun heq ↦ hnd.1 (heq ▸ hxt)
      simp [hax, ih hnd.2 hxt]

/-- Canonical `PhylogeneticTree m` extracted from a `k = 0` tree-child DAG with `m + 1` leaves. -/
noncomputable def dagToPhylogeneticTree {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    {leaf : Finset.Icc 1 (m + 1) ↪ V} (h : IsTreeChildDAG D (m + 1) 0 leaf) :
    PhylogeneticTree m :=
  let t := dagSubtree h (rootChild h)
  have hinv := dagSubtree_invariants h (D.vertexHeight (rootChild h)) (rootChild h) rfl
    (not_isRootNode_rootChild h)
  ⟨t, hinv.1, by
    refine (List.perm_iff_count.mpr fun a ↦ ?_)
    have hnd₁ : t.leafLabels.Nodup := hinv.2.1
    have hnd₂ : (List.range' 1 (m + 1)).Nodup := List.nodup_range'
    by_cases ha : a ∈ Finset.Icc 1 (m + 1)
    · have ha1 : a ∈ t.leafLabels := (hinv.2.2 a).mpr (by
        refine ⟨⟨a, ha⟩, rfl, ?_⟩
        rcases ReflTransGen.cases_head (h.reflTransGen_root (leaf ⟨a, ha⟩)) with heq | ⟨u, hru, hu⟩
        · have hr := h.isRootNode_root.1
          have hl := (h.isLeafNode_leaf ⟨a, ha⟩).1
          rw [heq] at hr; omega
        · have hur : u = rootChild h := h.isRootNode_root.existsUnique_adj.choose_spec.2 u hru
          rwa [← hur])
      have ha2 : a ∈ List.range' 1 (m + 1) := by
        rw [List.mem_range'_1]; exact ⟨(Finset.mem_Icc.mp ha).1, by
          have := (Finset.mem_Icc.mp ha).2; omega⟩
      rw [nodup_count_eq_one hnd₁ ha1, nodup_count_eq_one hnd₂ ha2]
    · have hna1 : a ∉ t.leafLabels := by
        intro hmem
        obtain ⟨x, rfl, _⟩ := (hinv.2.2 a).mp hmem
        exact ha x.2
      have hna2 : a ∉ List.range' 1 (m + 1) := by
        rw [List.mem_range'_1]
        intro ⟨h1, h2⟩
        exact ha (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
      rw [List.count_eq_zero.mpr hna1, List.count_eq_zero.mpr hna2]⟩

private theorem dagSubtree_treeDAG_of_subtreeAt {m : ℕ} (T : PhylogeneticTree m)
    (s : BinaryTreeShape ℕ) (hs_can : s.IsCanonical) :
    ∀ (p : ValidTreePath T.val), subtreeAt T.val p.val = some s →
      dagSubtree (isTreeChildDAG_treeDAG T) (some p) = s := by
  induction s with
  | leaf a =>
    intro p hp
    have ha_mem : a ∈ T.val.leafLabels := mem_leafLabels_of_subtreeAt_eq_leaf hp
    have ha_icc : a ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr (T.mem_leafLabels_iff.mp ha_mem)
    let x : Finset.Icc 1 (m + 1) := ⟨a, ha_icc⟩
    obtain ⟨q, hqx, hqs⟩ := treeDAGLeaf_spec T x
    have hlp_p : leafPath T.val a = some p.val :=
      leafPath_eq_some_of_subtreeAt_eq_leaf T.nodup_leafLabels hp
    have hlp_q : leafPath T.val a = some q.val :=
      leafPath_eq_some_of_subtreeAt_eq_leaf T.nodup_leafLabels hqs
    have hpq : p = q := ValidTreePath.ext (Option.some.inj (hlp_p.symm.trans hlp_q))
    have hleaf_eq : (some p : Option (ValidTreePath T.val)) = treeDAGLeaf T x := by
      rw [hqx, hpq]
    rw [hleaf_eq, dagSubtree_leaf]
  | branch l r ihl ihr =>
    intro p hp
    obtain ⟨hlt, hcl, hcr⟩ := (BinaryTreeShape.isCanonical_branch_iff l r).mp hs_can
    have htv := isTreeNode_treeDAG_some_of_subtreeAt_branch T.val p hp
    have hf : p.val ++ [false] ∈ validPaths T.val := by
      rw [mem_validPaths_iff_isSome_subtreeAt, subtreeAt_append, hp]; simp
    have ht : p.val ++ [true] ∈ validPaths T.val := by
      rw [mem_validPaths_iff_isSome_subtreeAt, subtreeAt_append, hp]; simp
    let qf : ValidTreePath T.val := ⟨p.val ++ [false], hf⟩
    let qt : ValidTreePath T.val := ⟨p.val ++ [true], ht⟩
    have hne : (some qf : Option (ValidTreePath T.val)) ≠ some qt := by
      intro h; cases List.append_cancel_left (congrArg ValidTreePath.val (Option.some.inj h))
    have hout : (treeDAG T.val).outNeighborSet (some p) = {some qf, some qt} := by
      ext v
      simp only [mem_outNeighborSet_iff, treeDAG_adj_def, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      cases v with
      | none => simp
      | some q =>
        constructor
        · rintro (h | h)
          · left; exact congrArg some (ValidTreePath.ext h)
          · right; exact congrArg some (ValidTreePath.ext h)
        · rintro (h | h)
          · left; exact congrArg ValidTreePath.val (Option.some.inj h)
          · right; exact congrArg ValidTreePath.val (Option.some.inj h)
    rw [dagSubtree_isTreeNode (isTreeChildDAG_treeDAG T) htv hne hout]
    have hsl : subtreeAt T.val qf.val = some l := by
      change subtreeAt T.val (p.val ++ [false]) = some l
      rw [subtreeAt_append, hp]; simp
    have hsr : subtreeAt T.val qt.val = some r := by
      change subtreeAt T.val (p.val ++ [true]) = some r
      rw [subtreeAt_append, hp]; simp
    rw [ihl hcl qf hsl, ihr hcr qt hsr, BinaryTreeShape.symmBranch_of_le (le_of_lt hlt)]

/-- Left-inverse property on phylogenetic trees: extracting `dagToPhylogeneticTree` from
`treeDAG T.val` recovers `T` identically. -/
theorem dagToPhylogeneticTree_treeDAG_eq {m : ℕ} (T : PhylogeneticTree m) :
    dagToPhylogeneticTree (isTreeChildDAG_treeDAG T) = T := by
  ext1
  change dagSubtree (isTreeChildDAG_treeDAG T) (rootChild (isTreeChildDAG_treeDAG T)) = T.val
  have hrc : rootChild (isTreeChildDAG_treeDAG T) = some ⟨[], nil_mem_validPaths T.val⟩ := by
    have h := isTreeChildDAG_treeDAG T
    have hrt : h.root = none := (h.eq_root_of_isRootNode (isRootNode_treeDAG_none T.val)).symm
    have hadj := adj_rootChild h
    rw [hrt, treeDAG_adj_def] at hadj
    cases hrc_eq : rootChild h with
    | none => rw [hrc_eq] at hadj; exact hadj.elim
    | some q =>
      rw [hrc_eq] at hadj
      exact congrArg some (ValidTreePath.ext hadj)
  rw [hrc]
  exact dagSubtree_treeDAG_of_subtreeAt T T.val T.isCanonical ⟨[], nil_mem_validPaths T.val⟩
    (subtreeAt_nil T.val)

/-! ### Section 2: Path-Following Isomorphism Back to the DAG -/

/-- The child of a tree node `v` corresponding to the left (`minLabel`-smaller) subtree in
`dagSubtree`. -/
@[expose] noncomputable def leftChild {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {v : V} (htv : IsTreeNode D v) :
    V :=
  let w₁ := htv.exists_outNeighbors.choose
  let w₂ := htv.exists_outNeighbors.choose_spec.choose
  if (dagSubtree h w₁).minLabel ≤ (dagSubtree h w₂).minLabel then w₁ else w₂

/-- The child of a tree node `v` corresponding to the right (`minLabel`-larger) subtree in
`dagSubtree`. -/
@[expose] noncomputable def rightChild {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {v : V} (htv : IsTreeNode D v) :
    V :=
  let w₁ := htv.exists_outNeighbors.choose
  let w₂ := htv.exists_outNeighbors.choose_spec.choose
  if (dagSubtree h w₁).minLabel ≤ (dagSubtree h w₂).minLabel then w₂ else w₁

private theorem leftChild_rightChild_spec {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {v : V} (htv : IsTreeNode D v) :
    leftChild h htv ≠ rightChild h htv ∧
      D.outNeighborSet v = {leftChild h htv, rightChild h htv} ∧
      D.Adj v (leftChild h htv) ∧ D.Adj v (rightChild h htv) ∧
      dagSubtree h v =
        .branch (dagSubtree h (leftChild h htv)) (dagSubtree h (rightChild h htv)) := by
  have hnl : ¬ IsLeafNode D v := fun hl ↦ by have := hl.2; have := htv.2; omega
  let w₁ := htv.exists_outNeighbors.choose
  let w₂ := htv.exists_outNeighbors.choose_spec.choose
  have hspec : w₁ ≠ w₂ ∧ D.outNeighborSet v = {w₁, w₂} :=
    htv.exists_outNeighbors.choose_spec.choose_spec
  have hsub : dagSubtree h v =
      BinaryTreeShape.symmBranch (dagSubtree h w₁) (dagSubtree h w₂) := by
    conv_lhs => rw [dagSubtree]
    rw [dite_eq_right hnl, dite_eq_left htv]
  have hadj₁ : D.Adj v w₁ := mem_outNeighborSet_iff.mp (hspec.2.symm ▸ Set.mem_insert w₁ {w₂})
  have hadj₂ : D.Adj v w₂ :=
    mem_outNeighborSet_iff.mp (hspec.2.symm ▸ Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂))
  dsimp only [leftChild, rightChild]
  by_cases hle : (dagSubtree h w₁).minLabel ≤ (dagSubtree h w₂).minLabel
  · rw [ite_eq_left hle, ite_eq_left hle]
    refine ⟨hspec.1, hspec.2, hadj₁, hadj₂, ?_⟩
    rw [hsub, BinaryTreeShape.symmBranch_of_le hle]
  · rw [ite_eq_right hle, ite_eq_right hle]
    refine ⟨hspec.1.symm, hspec.2.trans (Set.pair_comm _ _), hadj₂, hadj₁, ?_⟩
    rw [hsub, BinaryTreeShape.symmBranch_of_gt (lt_of_not_ge hle)]

/-- Follow a binary path `p : List Bool` downwards from `v` along `leftChild` / `rightChild`. -/
@[expose] noncomputable def followPath {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) (v : V) :
    List Bool → Option V
  | [] => some v
  | b :: bs =>
    let _ : DecidablePred (IsTreeNode D) := Classical.decPred (IsTreeNode D)
    if htv : IsTreeNode D v then
      followPath h (if b then rightChild h htv else leftChild h htv) bs
    else none

private theorem followPath_spec {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) :
    ∀ (p : List Bool) (v : V), ¬ IsRootNode D v →
      ((followPath h v p).isSome ↔ (subtreeAt (dagSubtree h v) p).isSome) ∧
      (∀ w, followPath h v p = some w → ¬ IsRootNode D w ∧
        subtreeAt (dagSubtree h v) p = some (dagSubtree h w)) := by
  intro p
  induction p with
  | nil =>
    intro v hnr
    refine ⟨by simp [followPath], fun w hw ↦ ?_⟩
    cases hw
    exact ⟨hnr, subtreeAt_nil _⟩
  | cons b bs ih =>
    intro v hnr
    rcases h.node_category v with hroot | hleaf | htv | hret
    · exact (hnr hroot).elim
    · have hntv : ¬ IsTreeNode D v := fun ht ↦ by have := hleaf.2; have := ht.2; omega
      obtain ⟨x, rfl⟩ := show v ∈ Set.range leaf by rw [h.range_leaf]; exact hleaf
      rw [followPath, dite_eq_right hntv, dagSubtree_leaf]
      refine ⟨by simp, fun w hw ↦ by cases hw⟩
    · obtain ⟨_, _, hadjl, hadjr, hbr⟩ := leftChild_rightChild_spec h htv
      let c := if b then rightChild h htv else leftChild h htv
      have hadjc : D.Adj v c := by cases b <;> assumption
      have hih := ih c (not_isRootNode_of_adj h hadjc)
      have hfp : followPath h v (b :: bs) = followPath h c bs := by
        rw [followPath, dite_eq_left htv]
      have hsub : subtreeAt (dagSubtree h v) (b :: bs) = subtreeAt (dagSubtree h c) bs := by
        rw [hbr]; cases b <;> rfl
      rw [hfp, hsub]
      exact hih
    · exact (h.not_isReticulationNode_of_zero v hret).elim

private theorem followPath_step_adj {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) :
    ∀ (p : List Bool) (b : Bool) (v u w : V),
      followPath h v p = some u → followPath h v (p ++ [b]) = some w → D.Adj u w := by
  intro p
  induction p with
  | nil =>
    intro b v u w h1 h2
    rw [followPath, Option.some.injEq] at h1
    subst h1
    rw [List.nil_append, followPath] at h2
    by_cases htv : IsTreeNode D v
    · rw [dite_eq_left htv] at h2
      obtain ⟨_, _, hadjl, hadjr, _⟩ := leftChild_rightChild_spec h htv
      rw [followPath, Option.some.injEq] at h2
      subst h2
      cases b <;> assumption
    · rw [dite_eq_right htv] at h2; cases h2
  | cons a ps ih =>
    intro b v u w h1 h2
    rw [followPath] at h1
    by_cases htv : IsTreeNode D v
    · rw [dite_eq_left htv] at h1
      rw [List.cons_append, followPath, dite_eq_left htv] at h2
      exact ih b _ u w h1 h2
    · rw [dite_eq_right htv] at h1; cases h1

private theorem exists_followPath_of_reflTransGen {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {u w : V}
    (hnr : ¬ IsRootNode D u) (hreach : ReflTransGen D.Adj u w) :
    ∃ p : List Bool, followPath h u p = some w := by
  induction hreach using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | @head a b hab hbw ih =>
    rcases h.node_category a with hroot | hleaf | hta | hret
    · exact (hnr hroot).elim
    · exact (hleaf.isSink b hab).elim
    · obtain ⟨_, hout, _, _, _⟩ := leftChild_rightChild_spec h hta
      have hb_mem : b ∈ ({leftChild h hta, rightChild h hta} : Set V) := hout ▸ hab
      obtain ⟨q, hq⟩ := ih (not_isRootNode_of_adj h hab)
      rcases Set.mem_insert_iff.mp hb_mem with rfl | hb2
      · refine ⟨false :: q, ?_⟩
        rw [followPath, dite_eq_left hta]; exact hq
      · rw [Set.mem_singleton_iff.mp hb2] at hq
        refine ⟨true :: q, ?_⟩
        rw [followPath, dite_eq_left hta]; exact hq
    · exact (h.not_isReticulationNode_of_zero a hret).elim

private theorem followPath_append_bool {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf)
    (p : List Bool) (b : Bool) (v u : V) (hfp : followPath h v p = some u)
    (htu : IsTreeNode D u) :
    followPath h v (p ++ [b]) = some (if b then rightChild h htu else leftChild h htu) := by
  induction p generalizing v with
  | nil =>
    rw [followPath, Option.some.injEq] at hfp
    subst hfp
    rw [List.nil_append, followPath, dite_eq_left htu]
    rfl
  | cons a ps ih =>
    rw [followPath] at hfp
    by_cases htv : IsTreeNode D v
    · rw [dite_eq_left htv] at hfp
      rw [List.cons_append, followPath, dite_eq_left htv]
      exact ih _ hfp
    · rw [dite_eq_right htv] at hfp; cases hfp

private theorem eq_leaf_of_dagSubtree_eq_leaf {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsTreeChildDAG D n 0 leaf) {w : V}
    (hnr : ¬ IsRootNode D w) {a : ℕ} (hs : dagSubtree h w = .leaf a) :
    ∃ x : Finset.Icc 1 n, x.1 = a ∧ w = leaf x := by
  rcases h.node_category w with hroot | hleaf | htree | hret
  · exact (hnr hroot).elim
  · obtain ⟨x, rfl⟩ := show w ∈ Set.range leaf by rw [h.range_leaf]; exact hleaf
    rw [dagSubtree_leaf] at hs
    cases hs
    exact ⟨x, rfl, rfl⟩
  · obtain ⟨_, _, _, _, hbr⟩ := leftChild_rightChild_spec h htree
    rw [hbr] at hs
    cases hs
  · exact (h.not_isReticulationNode_of_zero w hret).elim

/-- Every `k = 0` tree-child DAG `(D, leaf)` on `m + 1` leaves is leaf-preserving isomorphic to
`treeDAG (dagToPhylogeneticTree h).val`. -/
theorem treeDAG_dagToPhylogeneticTree_iso {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    {leaf : Finset.Icc 1 (m + 1) ↪ V} (h : IsTreeChildDAG D (m + 1) 0 leaf) :
    ∃ iso : (treeDAG (dagToPhylogeneticTree h).val).Iso D,
      ∀ x : Finset.Icc 1 (m + 1), iso (treeDAGLeaf (dagToPhylogeneticTree h) x) = leaf x := by
  let T := dagToPhylogeneticTree h
  let r := rootChild h
  have hr_nr : ¬ IsRootNode D r := not_isRootNode_rootChild h
  have hT_val : T.val = dagSubtree h r := rfl
  have hfollow_some : ∀ p : ValidTreePath T.val,
      (followPath h r p.val).isSome = true := fun p ↦ by
    rw [(followPath_spec h p.val r hr_nr).1, ← hT_val]
    exact (mem_validPaths_iff_isSome_subtreeAt T.val p.val).mp p.mem
  let f : Option (ValidTreePath T.val) → V
    | none => h.root
    | some p => Option.get (followPath h r p.val) (hfollow_some p)
  have hf_some : ∀ p : ValidTreePath T.val,
      followPath h r p.val = some (f (some p)) := fun p ↦
    (Option.some_get (hfollow_some p)).symm
  have hf_surj : Function.Surjective f := by
    intro w
    by_cases hw : w = h.root
    · exact ⟨none, hw.symm⟩
    · have hreach_root := h.reflTransGen_root w
      have hreach_r : ReflTransGen D.Adj r w := by
        rcases ReflTransGen.cases_head hreach_root with heq | ⟨u, hru, huw⟩
        · exact absurd heq.symm hw
        · have hur : u = r := h.isRootNode_root.existsUnique_adj.choose_spec.2 u hru
          rwa [← hur]
      obtain ⟨p, hp⟩ := exists_followPath_of_reflTransGen h hr_nr hreach_r
      have hp_mem : p ∈ validPaths T.val := by
        rw [mem_validPaths_iff_isSome_subtreeAt, hT_val,
          ← (followPath_spec h p r hr_nr).1]
        simp [hp]
      refine ⟨some ⟨p, hp_mem⟩, ?_⟩
      change Option.get (followPath h r p) _ = w
      simp [hp]
  have hcard_eq : Fintype.card (Option (ValidTreePath T.val)) = Fintype.card V := by
    rw [Fintype.card_option, card_validTreePath, T.numBranches_eq, h.card_verts]
    omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩
  let e : Option (ValidTreePath T.val) ≃ V := Equiv.ofBijective f hf_bij
  have hadj_iff : ∀ u v : Option (ValidTreePath T.val),
      (treeDAG T.val).Adj u v ↔ D.Adj (e u) (e v) := by
    intro u v
    change (treeDAG T.val).Adj u v ↔ D.Adj (f u) (f v)
    constructor
    · intro hadj
      rw [treeDAG_adj_def] at hadj
      cases u with
      | none =>
        cases v with
        | none => exact hadj.elim
        | some q =>
          have hq0 : q.val = [] := hadj
          have hfq : f (some q) = r := by
            have := hf_some q; rw [hq0, followPath] at this; exact (Option.some.inj this).symm
          change D.Adj h.root (f (some q))
          rw [hfq]
          exact adj_rootChild h
      | some p =>
        cases v with
        | none => exact hadj.elim
        | some q =>
          rcases hadj with hq | hq
          · exact followPath_step_adj h p.val false r (f (some p)) (f (some q))
              (hf_some p) (hq ▸ hf_some q)
          · exact followPath_step_adj h p.val true r (f (some p)) (f (some q))
              (hf_some p) (hq ▸ hf_some q)
    · intro hadj
      cases u with
      | none =>
        have hfv : f v = r := h.isRootNode_root.existsUnique_adj.choose_spec.2 (f v) hadj
        have hv_eq : v = some ⟨[], nil_mem_validPaths T.val⟩ := by
          apply hf_bij.1
          have hf0 : f (some ⟨[], nil_mem_validPaths T.val⟩) = r := by
            have := hf_some ⟨[], nil_mem_validPaths T.val⟩
            rw [followPath] at this
            exact (Option.some.inj this).symm
          exact hfv.trans hf0.symm
        rw [hv_eq, treeDAG_adj_def]
      | some p =>
        have hp_spec := (followPath_spec h p.val r hr_nr).2 (f (some p)) (hf_some p)
        have htu : IsTreeNode D (f (some p)) := by
          rcases h.node_category (f (some p)) with hr | hl | ht | hret
          · exact (hp_spec.1 hr).elim
          · exact (hl.isSink (f v) hadj).elim
          · exact ht
          · exact (h.not_isReticulationNode_of_zero _ hret).elim
        obtain ⟨_, hout, _, _, _⟩ := leftChild_rightChild_spec h htu
        have hfv_mem : f v ∈ ({leftChild h htu, rightChild h htu} : Set V) := hout ▸ hadj
        rcases Set.mem_insert_iff.mp hfv_mem with hfl | hfr
        · have hf_next : followPath h r (p.val ++ [false]) = some (leftChild h htu) :=
            followPath_append_bool h p.val false r (f (some p)) (hf_some p) htu
          have hq_mem : p.val ++ [false] ∈ validPaths T.val := by
            rw [mem_validPaths_iff_isSome_subtreeAt]
            have hs : (subtreeAt (dagSubtree h r) (p.val ++ [false])).isSome = true := by
              rw [← (followPath_spec h (p.val ++ [false]) r hr_nr).1]
              simp [hf_next]
            exact hs
          let q : ValidTreePath T.val := ⟨p.val ++ [false], hq_mem⟩
          have hqv : some q = v := by
            apply hf_bij.1
            have hfq : some (f (some q)) = some (f v) := by
              rw [← hf_some q]; exact hf_next.trans (congrArg some hfl.symm)
            exact Option.some.inj hfq
          rw [← hqv, treeDAG_adj_def]
          exact .inl rfl
        · have hfr' : f v = rightChild h htu := Set.mem_singleton_iff.mp hfr
          have hf_next : followPath h r (p.val ++ [true]) = some (rightChild h htu) :=
            followPath_append_bool h p.val true r (f (some p)) (hf_some p) htu
          have hq_mem : p.val ++ [true] ∈ validPaths T.val := by
            rw [mem_validPaths_iff_isSome_subtreeAt]
            have hs : (subtreeAt (dagSubtree h r) (p.val ++ [true])).isSome = true := by
              rw [← (followPath_spec h (p.val ++ [true]) r hr_nr).1]
              simp [hf_next]
            exact hs
          let q : ValidTreePath T.val := ⟨p.val ++ [true], hq_mem⟩
          have hqv : some q = v := by
            apply hf_bij.1
            have hfq : some (f (some q)) = some (f v) := by
              rw [← hf_some q]; exact hf_next.trans (congrArg some hfr'.symm)
            exact Option.some.inj hfq
          rw [← hqv, treeDAG_adj_def]
          exact .inr rfl
  refine ⟨⟨e, (hadj_iff _ _).symm⟩, fun x ↦ ?_⟩
  obtain ⟨p, hp_leaf, hsub_p⟩ := treeDAGLeaf_spec T x
  change f (treeDAGLeaf T x) = leaf x
  rw [hp_leaf]
  have hp_spec := (followPath_spec h p.val r hr_nr).2 (f (some p)) (hf_some p)
  have hsub_eq : dagSubtree h (f (some p)) = .leaf x.1 := by
    have hs := hp_spec.2
    rw [← hT_val, hsub_p] at hs
    exact (Option.some.inj hs).symm
  obtain ⟨y, hyx, hyw⟩ := eq_leaf_of_dagSubtree_eq_leaf h hp_spec.1 hsub_eq
  have hy_eq : y = x := Subtype.ext hyx
  rw [hyw, hy_eq]

private theorem dagSubtree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} {n : ℕ}
    {leaf₁ : Finset.Icc 1 n ↪ V} {leaf₂ : Finset.Icc 1 n ↪ W}
    (h₁ : IsTreeChildDAG D₁ n 0 leaf₁) (h₂ : IsTreeChildDAG D₂ n 0 leaf₂)
    (iso : D₁.Iso D₂) (hiso : ∀ x : Finset.Icc 1 n, iso (leaf₁ x) = leaf₂ x) :
    ∀ (d : ℕ) (v : V), D₁.vertexHeight v = d → ¬ IsRootNode D₁ v →
      dagSubtree h₂ (iso v) = dagSubtree h₁ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hd hnr
    rcases h₁.node_category v with hroot | hleaf | htree | hret
    · exact (hnr hroot).elim
    · obtain ⟨x, rfl⟩ := show v ∈ Set.range leaf₁ by rw [h₁.range_leaf]; exact hleaf
      rw [hiso x, dagSubtree_leaf, dagSubtree_leaf]
    · let u₁ := leftChild h₁ htree
      let u₂ := rightChild h₁ htree
      obtain ⟨hne, hout, hadj₁, hadj₂, _⟩ := leftChild_rightChild_spec h₁ htree
      have hht₁ : D₁.vertexHeight u₁ < d :=
        hd ▸ Digraph.succ_vertexHeight_le_of_adj h₁.isAcyclic hadj₁
      have hht₂ : D₁.vertexHeight u₂ < d :=
        hd ▸ Digraph.succ_vertexHeight_le_of_adj h₁.isAcyclic hadj₂
      have heq₁ := ih (D₁.vertexHeight u₁) hht₁ u₁ rfl (not_isRootNode_of_adj h₁ hadj₁)
      have heq₂ := ih (D₁.vertexHeight u₂) hht₂ u₂ rfl (not_isRootNode_of_adj h₁ hadj₂)
      have htw : IsTreeNode D₂ (iso v) := (Iso.isTreeNode_iff iso).mpr htree
      have hne_iso : iso u₁ ≠ iso u₂ := fun h ↦ hne (iso.injective h)
      have hout_iso : D₂.outNeighborSet (iso v) = {iso u₁, iso u₂} := by
        ext w
        obtain ⟨y, rfl⟩ := iso.surjective w
        simp only [mem_outNeighborSet_iff, iso.map_rel_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, iso.injective.eq_iff]
        change y ∈ D₁.outNeighborSet v ↔ y = u₁ ∨ y = u₂
        rw [hout]
        rfl
      rw [dagSubtree_isTreeNode h₁ htree hne hout,
        dagSubtree_isTreeNode h₂ htw hne_iso hout_iso, heq₁, heq₂]
    · exact (h₁.not_isReticulationNode_of_zero v hret).elim

/-- Leaf-preserving digraph isomorphisms between `k = 0` tree-child DAGs induce identical
canonical phylogenetic trees. -/
theorem dagToPhylogeneticTree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} {m : ℕ}
    {leaf₁ : Finset.Icc 1 (m + 1) ↪ V} {leaf₂ : Finset.Icc 1 (m + 1) ↪ W}
    (h₁ : IsTreeChildDAG D₁ (m + 1) 0 leaf₁) (h₂ : IsTreeChildDAG D₂ (m + 1) 0 leaf₂)
    (iso : D₁.Iso D₂) (hiso : ∀ x : Finset.Icc 1 (m + 1), iso (leaf₁ x) = leaf₂ x) :
    dagToPhylogeneticTree h₁ = dagToPhylogeneticTree h₂ := by
  ext1
  change dagSubtree h₁ (rootChild h₁) = dagSubtree h₂ (rootChild h₂)
  have hroot : iso h₁.root = h₂.root :=
    h₂.eq_root_of_isRootNode ((Iso.isRootNode_iff iso).mpr h₁.isRootNode_root)
  have hadj : D₂.Adj h₂.root (iso (rootChild h₁)) := by
    rw [← hroot, iso.map_rel_iff]; exact adj_rootChild h₁
  have hrc : iso (rootChild h₁) = rootChild h₂ :=
    h₂.isRootNode_root.existsUnique_adj.choose_spec.2 (iso (rootChild h₁)) hadj
  rw [← hrc]
  exact (dagSubtree_eq_of_iso h₁ h₂ iso hiso _ (rootChild h₁) rfl
    (not_isRootNode_rootChild h₁)).symm

end Papers.arxiv_2110_03842
