module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.PathDecomposition

/-!
# Forward Bijection from One-Component Tree-Child Networks to Words and $k$-Tuples

This module formalizes the forward map of Theorem 1 (Section 2, lines 138–169 and Figure 1) of
Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child
Networks"* (`arXiv:2110.03842v1`):

1. **Bijection between positive path indices and binary internal nodes (`junctionEquiv`)**:
   - The junction assignment `i ↦ h.junction i hi` (`0 < i.1`) is injective and induces a bijection
     `junctionEquiv` between `{i : Fin (n - k) // 0 < i.1}` and the $n - 1 - k$ binary internal
     nodes `{v : {v : V // h.IsTreeVert v} // IsTreeNode h.removedReticulationTree v}` of $T$.
2. **Vertex labeling and raw path word (`nodeLabel`, `rawPathWord`, `isDoubleWord_rawPathWord`)**:
   - Each binary internal node $v = \mathrm{junction}(i)$ is labeled by `(h.sortedTreeLeaf i).1.1`,
     and each unary internal node $u$ (reticulation parent) is labeled by
     `(h.retParentLabel ⟨u.1, hp⟩).1`.
   - Concatenating the labels along `h.indexedPath i` for $i = 0, \dots, n - k - 1$ yields a word
     `rawPathWord h : List ℕ` of length $2(n - 1)$ on $n - 1$ distinct letters, each appearing
     with multiplicity $2$ (`isDoubleWord_rawPathWord`).
3. **Canonical renaming into $\mathcal{H}_{n-1,k}$ and $k$-tuple extraction (`forwardMap`)**:
   - Canonical second-occurrence renaming (`canonicalSecondOccRename`) maps `rawPathWord h` and
     the unary label set into $\mathcal{C}_{n-1,0} \times \binom{\mathrm{Fin}(n - 1)}{k}$, which
     under Lemma 1 (`hWordEquivCWordZeroProdPowersetCard.symm`) defines
     `forwardHWord h : HWord (n - 1) k`.
   - Ordering the $k$ reticulation leaf labels by their second occurrence in `rawPathWord h`
     yields `forwardKTuple h : KTuple n k`.
   - Both components are invariant under leaf-preserving digraph isomorphism, descending to
     `forwardMap : OneComponentTreeChildNetwork n k → HWord (n - 1) k × KTuple n k`.

## Main declarations

- `IsOneComponentTreeChildDAG.junction_injective`,
  `IsOneComponentTreeChildDAG.junctionEquiv`
- `IsOneComponentTreeChildDAG.nodeLabel`,
  `IsOneComponentTreeChildDAG.rawPathWord`,
  `IsOneComponentTreeChildDAG.isDoubleWord_rawPathWord`
- `IsOneComponentTreeChildDAG.forwardCWord`,
  `IsOneComponentTreeChildDAG.forwardUnarySubset`,
  `IsOneComponentTreeChildDAG.forwardHWord`,
  `IsOneComponentTreeChildDAG.forwardKTuple`
- `forwardMap`

## Source correspondence

- `bij-OTCs.tex`: Section 2, *"From $\mathcal{OTC}_{n,k}$ to
  $\mathcal{H}_{n-1,k}\times\{1,\ldots,n\}^{\underline{k}}$"* (lines 138–169 and Figure 1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph

namespace IsOneComponentTreeChildDAG

variable {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V}

/-! ### Section 1: Bijection Between Positive Path Indices and Binary Internal Nodes -/

private theorem exists_succ_on_fullInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    {m : Fin (n - k)} {u : {v : V // h.IsTreeVert v}} (hm : u ∈ h.fullInternalPath m) :
    ∃ w : {v : V // h.IsTreeVert v},
      h.removedReticulationTree.Adj u w ∧
        (w ∈ h.fullInternalPath m ∨ w = h.treeLeafVert m) := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
  have hrv := h.rootVerts_treeLeafVert_eq_fullInternalPath m
  have hidx_rv : idx + 1 < (h.rootVerts (h.treeLeafVert m)).length := by
    rw [hrv, ← List.cons_append]; simp; omega
  have hidx_rv2 : idx + 2 < (h.rootVerts (h.treeLeafVert m)).length := by
    rw [hrv, ← List.cons_append]; simp; omega
  have hadj := (h.isChain_rootVerts (h.treeLeafVert m)).getElem (idx + 1) hidx_rv2
  have hget1 : (h.rootVerts (h.treeLeafVert m))[idx + 1]'hidx_rv = u := by
    simp only [hrv, List.getElem_cons_succ, List.getElem_append_left hidx]
    exact hget
  rw [hget1] at hadj
  refine ⟨(h.rootVerts (h.treeLeafVert m))[idx + 2]'hidx_rv2, hadj, ?_⟩
  by_cases hlast : idx + 1 = (h.fullInternalPath m).length
  · right
    simp only [hrv, List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega)]
    simp [show idx + 1 - (h.fullInternalPath m).length = 0 by omega]
  · left
    simp only [hrv, List.getElem_cons_succ,
      List.getElem_append_left (show idx + 1 < (h.fullInternalPath m).length by omega)]
    exact List.getElem_mem (by omega)

private theorem succ_on_fullInternalPath_not_mem_coveredBefore_of_junction
    (h : IsOneComponentTreeChildDAG D n k leaf) {i : Fin (n - k)} (hi : 0 < i.1)
    {w : {v : V // h.IsTreeVert v}} (hadj : h.removedReticulationTree.Adj (h.junction i hi) w)
    (hw : w ∈ h.fullInternalPath i ∨ w = h.treeLeafVert i) :
    (w ∈ h.newInternalPath i ∧ w ∉ h.coveredBefore i) ∨ w = h.treeLeafVert i := by
  classical
  rcases hw with hw_in | hw_leaf
  · left
    obtain ⟨pref, hpref, _⟩ := h.indexedPath_suffix_of_pos hi
    rw [h.indexedPath_eq_cons_newInternalPath hi] at hpref
    have hnd := h.fullInternalPath_nodup i
    rw [hpref] at hnd
    have hu_idx : (h.fullInternalPath i).idxOf (h.junction i hi) = pref.length := by
      rw [hpref, List.idxOf_append_of_notMem]
      · rw [List.idxOf_cons_self, add_zero]
      · intro hu_pref
        rw [List.nodup_append] at hnd
        exact hnd.2.2 _ hu_pref _ List.mem_cons_self rfl
    have hgt_idx : (h.fullInternalPath i).idxOf (h.junction i hi) <
        (h.fullInternalPath i).idxOf w := by
      have hrv := h.rootVerts_treeLeafVert_eq_fullInternalPath i
      have hpref_w : h.rootVerts (h.junction i hi) <+: h.rootVerts w :=
        (h.mem_rootVerts_iff_prefix).mp
          ((h.mem_rootVerts_iff_reflTransGen).mpr (Relation.ReflTransGen.single hadj))
      have hne_uw : h.junction i hi ≠ w :=
        h.isAcyclic_removedReticulationTree.isLoopless.ne_of_adj hadj
      have hlt_len : (h.rootVerts (h.junction i hi)).length < (h.rootVerts w).length := by
        have hle := hpref_w.length_le
        rcases eq_or_lt_of_le hle with heq_len | hlt_len
        · exfalso
          have hrv_eq : h.rootVerts (h.junction i hi) = h.rootVerts w :=
            hpref_w.eq_of_length heq_len
          have hlast1 := h.rootVerts_getLast? (h.junction i hi)
          have hlast2 := h.rootVerts_getLast? w
          rw [hrv_eq, hlast2, Option.some.injEq] at hlast1
          exact hne_uw hlast1.symm
        · exact hlt_len
      have hu_full := (h.junction_mem_fullInternalPath_and_coveredBefore hi).1
      have hmem_u_rv : h.junction i hi ∈ h.rootVerts (h.treeLeafVert i) := by
        rw [hrv, ← List.cons_append]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hu_full)
      have hmem_w_rv : w ∈ h.rootVerts (h.treeLeafVert i) := by
        rw [hrv, ← List.cons_append]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hw_in)
      have hpu : h.rootVerts (h.junction i hi) <+: h.rootVerts (h.treeLeafVert i) :=
        (h.mem_rootVerts_iff_prefix).mp hmem_u_rv
      have hpw : h.rootVerts w <+: h.rootVerts (h.treeLeafVert i) :=
        (h.mem_rootVerts_iff_prefix).mp hmem_w_rv
      have idx_u_rv : (h.rootVerts (h.treeLeafVert i)).idxOf (h.junction i hi) =
          (h.fullInternalPath i).idxOf (h.junction i hi) + 1 := by
        rw [hrv]
        have hne_r : h.treeRoot ≠ h.junction i hi :=
          ((h.mem_fullInternalPath_iff i _).mp hu_full).1.symm
        rw [List.idxOf_cons_ne _ hne_r, List.idxOf_append_of_mem hu_full]
      have idx_w_rv : (h.rootVerts (h.treeLeafVert i)).idxOf w =
          (h.fullInternalPath i).idxOf w + 1 := by
        rw [hrv]
        have hne_r : h.treeRoot ≠ w := ((h.mem_fullInternalPath_iff i w).mp hw_in).1.symm
        rw [List.idxOf_cons_ne _ hne_r, List.idxOf_append_of_mem hw_in]
      rcases hpu with ⟨tu, htu⟩
      rcases hpw with ⟨tw, htw⟩
      have sub_u : (h.rootVerts (h.junction i hi)).idxOf (h.junction i hi) =
          (h.fullInternalPath i).idxOf (h.junction i hi) + 1 := by
        rw [← idx_u_rv, ← htu, List.idxOf_append_of_mem (h.self_mem_rootVerts _)]
      have sub_w : (h.rootVerts w).idxOf w = (h.fullInternalPath i).idxOf w + 1 := by
        rw [← idx_w_rv, ← htw, List.idxOf_append_of_mem (h.self_mem_rootVerts _)]
      have hlu := h.rootVerts_getLast? (h.junction i hi)
      have hlw := h.rootVerts_getLast? w
      have hne_u : h.rootVerts (h.junction i hi) ≠ [] := by intro hnil; simp [hnil] at hlu
      have hne_w : h.rootVerts w ≠ [] := by intro hnil; simp [hnil] at hlw
      have hgl_u : (h.rootVerts (h.junction i hi)).getLast hne_u = h.junction i hi := by
        rw [List.getLast_eq_iff_getLast?_eq_some]; exact hlu
      have hgl_w : (h.rootVerts w).getLast hne_w = w := by
        rw [List.getLast_eq_iff_getLast?_eq_some]; exact hlw
      have hpos_u : (h.rootVerts (h.junction i hi)).idxOf (h.junction i hi) <
          (h.rootVerts (h.junction i hi)).length :=
        List.idxOf_lt_length_iff.mpr (h.self_mem_rootVerts _)
      have hpos_w : (h.rootVerts w).idxOf w < (h.rootVerts w).length :=
        List.idxOf_lt_length_iff.mpr (h.self_mem_rootVerts _)
      have heq_len_u : (h.rootVerts (h.junction i hi)).length =
          (h.rootVerts (h.junction i hi)).idxOf (h.junction i hi) + 1 := by
        by_contra hne_lu
        have hlt_lu : (h.rootVerts (h.junction i hi)).idxOf (h.junction i hi) + 1 <
            (h.rootVerts (h.junction i hi)).length := by omega
        have hget_last :
            (h.rootVerts (h.junction i hi))[(h.rootVerts (h.junction i hi)).length - 1]'(
              by omega) = h.junction i hi := by
          rw [← List.getLast_eq_getElem]; exact hgl_u
        have hget_idx : (h.rootVerts (h.junction i hi))[(h.rootVerts (h.junction i hi)).idxOf
            (h.junction i hi)]'hpos_u = h.junction i hi := List.getElem_idxOf hpos_u
        have hinj := (h.rootVerts_nodup (h.junction i hi)).getElem_inj_iff.mp
          (hget_idx.trans hget_last.symm)
        omega
      have heq_len_w : (h.rootVerts w).length = (h.rootVerts w).idxOf w + 1 := by
        by_contra hne_lw
        have hlt_lw : (h.rootVerts w).idxOf w + 1 < (h.rootVerts w).length := by omega
        have hget_last : (h.rootVerts w)[(h.rootVerts w).length - 1]'(by omega) = w := by
          rw [← List.getLast_eq_getElem]; exact hgl_w
        have hget_idx : (h.rootVerts w)[(h.rootVerts w).idxOf w]'hpos_w = w :=
          List.getElem_idxOf hpos_w
        have hinj := (h.rootVerts_nodup w).getElem_inj_iff.mp (hget_idx.trans hget_last.symm)
        omega
      omega
    have hw_not_pref : w ∉ pref := by
      intro hw_pref
      have hidx_pref : (h.fullInternalPath i).idxOf w < pref.length := by
        rw [hpref, List.idxOf_append_of_mem hw_pref]
        exact List.idxOf_lt_length_iff.mpr hw_pref
      omega
    rw [hpref, List.mem_append, List.mem_cons] at hw_in
    rcases hw_in with h1 | rfl | h2
    · exact absurd h1 hw_not_pref
    · exact absurd rfl (h.isAcyclic_removedReticulationTree.isLoopless.ne_of_adj hadj)
    · exact ⟨h2, h.not_mem_coveredBefore_of_mem_newInternalPath h2⟩
  · exact .inr hw_leaf

/-- `h.junction` is injective on `{i : Fin (n - k) // 0 < i.1}`. -/
theorem junction_injective (h : IsOneComponentTreeChildDAG D n k leaf)
    {i₁ i₂ : Fin (n - k)} (hi₁ : 0 < i₁.1) (hi₂ : 0 < i₂.1)
    (heq : h.junction i₁ hi₁ = h.junction i₂ hi₂) : i₁ = i₂ := by
  by_contra hne
  suffices hlt : ∀ {a b : Fin (n - k)} (ha : 0 < a.1) (hb : 0 < b.1),
      a < b → h.junction a ha ≠ h.junction b hb by
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hlt hi₁ hi₂ h12 heq
    · exact hlt hi₂ hi₁ h21 heq.symm
  intro a b ha hb hab hjab
  let u := h.junction b hb
  have hu_a : u = h.junction a ha := hjab.symm
  obtain ⟨l, ⟨hla, hu_new_l⟩, _⟩ := h.existsUnique_junction_mem_newInternalPath ha
  have hu_full_l : u ∈ h.fullInternalPath l :=
    hu_a ▸ h.mem_fullInternalPath_of_mem_newInternalPath hu_new_l
  have hu_full_a : u ∈ h.fullInternalPath a :=
    hu_a ▸ (h.junction_mem_fullInternalPath_and_coveredBefore ha).1
  have hu_full_b : u ∈ h.fullInternalPath b :=
    (h.junction_mem_fullInternalPath_and_coveredBefore hb).1
  obtain ⟨wl, hadjl, hwl⟩ := h.exists_succ_on_fullInternalPath hu_full_l
  obtain ⟨wa, hadja, hwa⟩ := h.exists_succ_on_fullInternalPath hu_full_a
  obtain ⟨wb, hadjb, hwb⟩ := h.exists_succ_on_fullInternalPath hu_full_b
  have hwa' : (wa ∈ h.newInternalPath a ∧ wa ∉ h.coveredBefore a) ∨ wa = h.treeLeafVert a := by
    rw [hu_a] at hadja
    simpa only [hu_a] using
      h.succ_on_fullInternalPath_not_mem_coveredBefore_of_junction ha hadja hwa
  have hwb' : (wb ∈ h.newInternalPath b ∧ wb ∉ h.coveredBefore b) ∨ wb = h.treeLeafVert b :=
    h.succ_on_fullInternalPath_not_mem_coveredBefore_of_junction hb hadjb hwb
  have hnot_leaf_of_full : ∀ {m r : Fin (n - k)} {w : {v : V // h.IsTreeVert v}},
      w ∈ h.fullInternalPath m → w ≠ h.treeLeafVert r := by
    intro m r w hw heqw
    subst heqw
    have hout0 :=
      (h.outDegree_removedReticulationTree_eq_zero_iff).mpr (h.isLeafNode_treeLeafVert r)
    rcases h.isTreeNode_or_isReticulationParent_of_mem_fullInternalPath hw with ht | hp
    · have := ht.2; omega
    · have := h.outDegree_removedReticulationTree_of_isReticulationParent hp; omega
  have hne_la : wl ≠ wa := by
    intro heq; subst heq
    rcases hwl with hwl_in | hwl_leaf
    · rcases hwa' with ⟨_, hwa_ncov⟩ | hwa_leaf
      · exact hwa_ncov ⟨l, hla, hwl_in⟩
      · exact hnot_leaf_of_full hwl_in hwa_leaf
    · rcases hwa' with ⟨hwa_new, _⟩ | hwa_leaf
      · exact hnot_leaf_of_full (h.mem_fullInternalPath_of_mem_newInternalPath hwa_new) hwl_leaf
      · exact (ne_of_lt hla) (h.treeLeafVert_injective (hwl_leaf.symm.trans hwa_leaf))
  have hne_lb : wl ≠ wb := by
    intro heq; subst heq
    rcases hwl with hwl_in | hwl_leaf
    · rcases hwb' with ⟨_, hwb_ncov⟩ | hwb_leaf
      · exact hwb_ncov ⟨l, lt_trans hla hab, hwl_in⟩
      · exact hnot_leaf_of_full hwl_in hwb_leaf
    · rcases hwb' with ⟨hwb_new, _⟩ | hwb_leaf
      · exact hnot_leaf_of_full (h.mem_fullInternalPath_of_mem_newInternalPath hwb_new) hwl_leaf
      · exact (ne_of_lt (lt_trans hla hab))
          (h.treeLeafVert_injective (hwl_leaf.symm.trans hwb_leaf))
  have hne_ab : wa ≠ wb := by
    intro heq; subst heq
    rcases hwa' with ⟨hwa_new, _⟩ | hwa_leaf
    · rcases hwb' with ⟨_, hwb_ncov⟩ | hwb_leaf
      · exact hwb_ncov ⟨a, hab, h.mem_fullInternalPath_of_mem_newInternalPath hwa_new⟩
      · exact hnot_leaf_of_full (h.mem_fullInternalPath_of_mem_newInternalPath hwa_new) hwb_leaf
    · rcases hwb' with ⟨hwb_new, _⟩ | hwb_leaf
      · exact hnot_leaf_of_full (h.mem_fullInternalPath_of_mem_newInternalPath hwb_new) hwa_leaf
      · exact (ne_of_lt hab) (h.treeLeafVert_injective (hwa_leaf.symm.trans hwb_leaf))
  have hsub : ({wl, wa, wb} : Set {v : V // h.IsTreeVert v}) ⊆
      h.removedReticulationTree.outNeighborSet u := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hadjl
    · exact hadja
    · exact hadjb
  have hcard : ({wl, wa, wb} : Set {v : V // h.IsTreeVert v}).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair hne_ab]
    simp [hne_la, hne_lb]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard, ← outDegree_def, (h.isTreeNode_junction hb).2] at hle
  omega

/-- Canonical bijection between positive path indices `{i : Fin (n - k) // 0 < i.1}` and the
$n - 1 - k$ binary internal nodes of `h.removedReticulationTree`. -/
noncomputable def junctionEquiv (h : IsOneComponentTreeChildDAG D n k leaf) :
    {i : Fin (n - k) // 0 < i.1} ≃
      {v : {v : V // h.IsTreeVert v} // IsTreeNode h.removedReticulationTree v} := by
  classical
  let f : {i : Fin (n - k) // 0 < i.1} →
      {v : {v : V // h.IsTreeVert v} // IsTreeNode h.removedReticulationTree v} :=
    fun i ↦ ⟨h.junction i.1 i.2, h.isTreeNode_junction i.2⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
    Subtype.ext (h.junction_injective i₁.2 i₂.2 (Subtype.ext_iff.mp heq))
  have hk1 : k + 1 ≤ n := h.1.reticulations_add_one_le
  have hcard1 : Fintype.card {i : Fin (n - k) // 0 < i.1} = n - 1 - k := by
    have hfilt : (Finset.univ.filter fun i : Fin (n - k) ↦ 0 < i.1) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext i; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcard2 :
      Fintype.card {v : {v : V // h.IsTreeVert v} // IsTreeNode h.removedReticulationTree v} =
        n - 1 - k := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    simpa using h.ncard_binaryInternalNodes_removedReticulationTree
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard1.trans hcard2.symm⟩)

/-- Evaluating `h.junctionEquiv i` gives `h.junction i.1 i.2`. -/
@[simp] theorem junctionEquiv_apply_coe (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : {i : Fin (n - k) // 0 < i.1}) :
    (h.junctionEquiv i : {v : V // h.IsTreeVert v}) = h.junction i.1 i.2 := rfl

/-! ### Section 2: Vertex Labeling and the Double Word $\tilde{\omega}$ -/

/-- The integer label assigned to each internal vertex of `h.removedReticulationTree` in Section 2
(lines 150 and 153 of `arXiv:2110.03842v1`):
- a binary internal node `v = h.junction i hi` receives `(h.sortedTreeLeaf i).1.1`;
- a unary internal node `u` (reticulation parent) receives `(h.retParentLabel ⟨u.1, hp⟩).1`;
- non-internal vertices receive `0` (unused). -/
noncomputable def nodeLabel (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) : ℕ := by
  classical
  exact if ht : IsTreeNode h.removedReticulationTree v then
    (h.sortedTreeLeaf (h.junctionEquiv.symm ⟨v, ht⟩).1).1.1
  else if hp : IsReticulationParent D v.1 then
    (h.retParentLabel ⟨v.1, hp⟩).1
  else 0

/-- For `0 < i.1`, `h.nodeLabel (h.junction i hi) = (h.sortedTreeLeaf i).1.1`. -/
@[simp] theorem nodeLabel_junction (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} (hi : 0 < i.1) :
    h.nodeLabel (h.junction i hi) = (h.sortedTreeLeaf i).1.1 := by
  classical
  have ht : IsTreeNode h.removedReticulationTree (h.junction i hi) := h.isTreeNode_junction hi
  unfold nodeLabel
  rw [dite_eq_left ht]
  have heq : h.junctionEquiv.symm ⟨h.junction i hi, ht⟩ = ⟨i, hi⟩ :=
    h.junctionEquiv.symm_apply_apply ⟨i, hi⟩
  rw [heq]

/-- For a reticulation parent `v`, `h.nodeLabel v = (h.retParentLabel ⟨v.1, hp⟩).1`. -/
theorem nodeLabel_of_isReticulationParent (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} (hp : IsReticulationParent D v.1) :
    h.nodeLabel v = (h.retParentLabel ⟨v.1, hp⟩).1 := by
  classical
  have hnt : ¬ IsTreeNode h.removedReticulationTree v := fun ht ↦
    ((h.isTreeNode_removedReticulationTree_iff).mp ht).2 hp
  unfold nodeLabel
  rw [dite_eq_right hnt, dite_eq_left hp]

/-- The concatenated list of internal vertices along `h.indexedPath i` for `i : Fin (n - k)`. -/
noncomputable def allIndexedPathVerts (h : IsOneComponentTreeChildDAG D n k leaf) :
    List {v : V // h.IsTreeVert v} :=
  (List.finRange (n - k)).flatMap h.indexedPath

/-- The raw word $\tilde{\omega}$ (Section 2, line 155 of `arXiv:2110.03842v1`) obtained by
reading `h.nodeLabel` along `h.indexedPath i` for $i = 0, \dots, n - k - 1$. -/
noncomputable def rawPathWord (h : IsOneComponentTreeChildDAG D n k leaf) : List ℕ :=
  h.allIndexedPathVerts.map h.nodeLabel

/-- The set $\tilde{A} \subseteq \{1, \dots, n\}$ of raw labels of the unary internal nodes. -/
noncomputable def rawUnaryFinset (h : IsOneComponentTreeChildDAG D n k leaf) : Finset ℕ :=
  h.retLeafFinset.image Subtype.val

/-- `h.rawUnaryFinset` has cardinality `k`. -/
@[simp] theorem card_rawUnaryFinset (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.rawUnaryFinset.card = k := by
  rw [rawUnaryFinset, Finset.card_image_of_injective _ Subtype.val_injective, h.card_retLeafFinset]

/-- Local classical decidable equality on tree-component vertices `{v : V // h.IsTreeVert v}`. -/
noncomputable local instance instDecidableEqTreeVert
    (h : IsOneComponentTreeChildDAG D n k leaf) : DecidableEq {v : V // h.IsTreeVert v} :=
  Classical.decEq _

private theorem nodup_count_of_mem {α : Type*} [BEq α] [LawfulBEq α] {L : List α}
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

private theorem count_allIndexedPathVerts_of_isTreeNode
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}}
    (ht : IsTreeNode h.removedReticulationTree v) :
    h.allIndexedPathVerts.count v = 2 := by
  have hvr : v ≠ h.treeRoot :=
    (h.inDegree_removedReticulationTree_eq_one_iff).mp ht.1
  have hvl : ¬ IsLeafNode D v.1 := by
    rw [← h.outDegree_removedReticulationTree_eq_zero_iff]; have := ht.2; omega
  obtain ⟨i₀, hi₀_mem, hi₀_uniq⟩ := h.existsUnique_mem_newInternalPath_of_internal hvr hvl
  obtain ⟨j₀, hj₀_eq⟩ := h.junctionEquiv.surjective ⟨v, ht⟩
  have hj₀_val : h.junction j₀.1 j₀.2 = v := Subtype.ext_iff.mp hj₀_eq
  have hsum_new : (∑ i : Fin (n - k), (h.newInternalPath i).count v) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · exact nodup_count_of_mem (h.newInternalPath_nodup i₀) hi₀_mem
    · intro i _ hne
      exact List.count_eq_zero.mpr fun hmem ↦ hne (hi₀_uniq i hmem)
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hsum_junc : (∑ i : Fin (n - k),
      (if hi : 0 < i.1 then (if h.junction i hi = v then (1 : ℕ) else 0) else 0)) = 1 := by
    rw [Finset.sum_eq_single j₀.1]
    · simp [dite_eq_left j₀.2, hj₀_val]
    · intro i _ hne
      by_cases hi : 0 < i.1
      · simp only [dite_eq_left hi, ite_eq_right_iff, one_ne_zero]
        intro heq
        have hi_eq : (⟨i, hi⟩ : {i : Fin (n - k) // 0 < i.1}) = j₀ :=
          h.junctionEquiv.injective (Subtype.ext (heq.trans hj₀_val.symm))
        exact hne (congrArg Subtype.val hi_eq)
      · simp [dite_eq_right hi]
    · intro hnot; exact absurd (Finset.mem_univ j₀.1) hnot
  unfold allIndexedPathVerts
  rw [List.count_flatMap, ← Fin.sum_univ_def]
  have hpt : ∀ i : Fin (n - k), (h.indexedPath i).count v =
      (h.newInternalPath i).count v +
        (if hi : 0 < i.1 then (if h.junction i hi = v then 1 else 0) else 0) := by
    intro i
    by_cases hi : 0 < i.1
    · rw [h.indexedPath_eq_cons_newInternalPath hi, List.count_cons, dite_eq_left hi]
      simp [beq_iff_eq, Nat.add_comm]
    · have hi0 : i.1 = 0 := by omega
      rw [h.indexedPath_of_eq_zero hi0, h.newInternalPath_of_eq_zero hi0,
        dite_eq_right hi, add_zero]
  dsimp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, hsum_new, hsum_junc]

private theorem count_allIndexedPathVerts_of_isReticulationParent
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}}
    (hp : IsReticulationParent D v.1) :
    h.allIndexedPathVerts.count v = 1 := by
  have htree_d : IsTreeNode D v.1 := by
    obtain ⟨r, hr, hvr⟩ := hp; exact h.isTreeNode_of_adj_isReticulationNode hr hvr
  have hvr : v ≠ h.treeRoot := fun heq ↦ by
    have h1 := h.1.isRootNode_root.1
    have h2 := htree_d.1
    have hval : v.1 = h.1.root := congrArg Subtype.val heq
    rw [hval] at h2; omega
  have hvl : ¬ IsLeafNode D v.1 := fun hleaf ↦ by
    have := htree_d.2; have := hleaf.2; omega
  obtain ⟨i₀, hi₀_mem, hi₀_uniq⟩ := h.existsUnique_mem_newInternalPath_of_internal hvr hvl
  have hsum_new : (∑ i : Fin (n - k), (h.newInternalPath i).count v) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · exact nodup_count_of_mem (h.newInternalPath_nodup i₀) hi₀_mem
    · intro i _ hne
      exact List.count_eq_zero.mpr fun hmem ↦ hne (hi₀_uniq i hmem)
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  unfold allIndexedPathVerts
  rw [List.count_flatMap, ← Fin.sum_univ_def]
  have hpt : ∀ i : Fin (n - k), (h.indexedPath i).count v = (h.newInternalPath i).count v := by
    intro i
    by_cases hi : 0 < i.1
    · rw [h.indexedPath_eq_cons_newInternalPath hi, List.count_cons]
      have hne_j : h.junction i hi ≠ v := fun heq ↦
        ((h.isTreeNode_removedReticulationTree_iff).mp (h.isTreeNode_junction hi)).2 (heq ▸ hp)
      simp [beq_iff_eq, hne_j]
    · have hi0 : i.1 = 0 := by omega
      rw [h.indexedPath_of_eq_zero hi0, h.newInternalPath_of_eq_zero hi0]
  dsimp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
  exact hsum_new

private theorem count_allIndexedPathVerts_eq_zero_of_not_internal
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}}
    (hnot : ¬ (IsTreeNode h.removedReticulationTree v ∨ IsReticulationParent D v.1)) :
    h.allIndexedPathVerts.count v = 0 := by
  rw [List.count_eq_zero]
  intro hv
  unfold allIndexedPathVerts at hv
  rw [List.mem_flatMap] at hv
  obtain ⟨i, _, hvi⟩ := hv
  exact hnot (h.isTreeNode_or_isReticulationParent_of_mem_fullInternalPath
    (h.mem_fullInternalPath_of_mem_indexedPath hvi))

private def isRetParentWithLabel (h : IsOneComponentTreeChildDAG D n k leaf)
    (y : Finset.Icc 1 n) (u : {v : V // h.IsTreeVert v}) : Prop :=
  ∃ hp : IsReticulationParent D u.1, h.retParentLabel ⟨u.1, hp⟩ = y

private noncomputable instance instDecidablePredIsRetParentWithLabel
    (h : IsOneComponentTreeChildDAG D n k leaf) (y : Finset.Icc 1 n) :
    DecidablePred (h.isRetParentWithLabel y) :=
  Classical.decPred _

private theorem card_reticulationParents_with_label
    (h : IsOneComponentTreeChildDAG D n k leaf) (x : h.retLeafFinset) :
    (Finset.univ.filter (h.isRetParentWithLabel x.1)).card = 2 := by
  obtain ⟨r, hr_eq⟩ := h.mem_retLeafFinset_iff_exists_retLeaf.mp x.2
  have hS_ncard : ({u : V | D.Adj u r.1}).ncard = 2 := by
    have hdeg := r.2.1
    rwa [Digraph.inDegree_def, Digraph.inNeighborSet_def] at hdeg
  have hset_eq : ({u : V | D.Adj u r.1}) =
      Subtype.val '' (↑(Finset.univ.filter (h.isRetParentWithLabel x.1)) :
        Set {v : V // h.IsTreeVert v}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, isRetParentWithLabel]
    refine ⟨fun hur ↦ ?_, fun ⟨⟨u', htree⟩, ⟨hp, hlbl⟩, hu_eq⟩ ↦ ?_⟩
    · have hp : IsReticulationParent D u := ⟨r.1, r.2, hur⟩
      refine ⟨⟨u, h.isTreeVert_of_isReticulationParent hp⟩, ⟨hp, ?_⟩, rfl⟩
      have hrc : h.retChild ⟨u, hp⟩ = r := (h.retChild_eq_iff).mpr hur
      rw [retParentLabel_def, hrc]; exact hr_eq
    · subst hu_eq
      have hrc_eq : h.retChild ⟨u', hp⟩ = r := h.retLeaf_injective (hlbl.trans hr_eq.symm)
      rw [← hrc_eq]; exact h.adj_retChild ⟨u', hp⟩
  rw [hset_eq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    at hS_ncard
  exact hS_ncard

private theorem count_rawPathWord_eq (h : IsOneComponentTreeChildDAG D n k leaf) (c : ℕ) :
    h.rawPathWord.count c =
      if c ∈ (Finset.univ.image fun i : {i : Fin (n - k) // 0 < i.1} ↦
          (h.sortedTreeLeaf i.1).1.1) ∪ h.rawUnaryFinset then 2 else 0 := by
  let BSet : Finset ℕ :=
    Finset.univ.image fun i : {i : Fin (n - k) // 0 < i.1} ↦ (h.sortedTreeLeaf i.1).1.1
  have hdisj : Disjoint BSet h.rawUnaryFinset := by
    rw [Finset.disjoint_left]
    rintro _ hb hu
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨y, hy, hy_eq⟩
    have hy_sub : (h.sortedTreeLeaf i.1).1 = y := Subtype.ext hy_eq.symm
    exact (h.mem_treeLeafFinset_iff_not_mem_retLeafFinset.mp (h.sortedTreeLeaf i.1).2)
      (hy_sub ▸ hy)
  have hcount_sum : h.rawPathWord.count c =
      ∑ v ∈ Finset.univ.filter (fun v : {v : V // h.IsTreeVert v} ↦ h.nodeLabel v = c),
        h.allIndexedPathVerts.count v := by
    unfold rawPathWord
    have haux : ∀ L : List {v : V // h.IsTreeVert v},
        (L.map h.nodeLabel).count c =
          ∑ v ∈ Finset.univ.filter (fun v : {v : V // h.IsTreeVert v} ↦ h.nodeLabel v = c),
            L.count v := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.count_cons, ih]
        simp_rw [List.count_cons, beq_iff_eq]
        rw [Finset.sum_add_distrib]
        by_cases ha : h.nodeLabel a = c
        · have hmem : a ∈ Finset.univ.filter
              (fun v : {v : V // h.IsTreeVert v} ↦ h.nodeLabel v = c) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
          rw [ite_eq_left ha]
          congr 1
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba.symm]
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right ha, add_zero,
            ← add_zero (∑ v ∈ Finset.univ.filter
              (fun v : {v : V // h.IsTreeVert v} ↦ h.nodeLabel v = c), t.count v)]
          congr 1
          refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
          have hbc : h.nodeLabel b = c := (Finset.mem_filter.mp hb).2
          have hab : a ≠ b := fun heq ↦ ha (heq ▸ hbc)
          simp [hab]
    exact haux h.allIndexedPathVerts
  rw [hcount_sum]
  by_cases hcB : c ∈ BSet
  · have hcU : c ∈ BSet ∪ h.rawUnaryFinset := Finset.mem_union_left _ hcB
    rw [ite_eq_left hcU]
    rcases Finset.mem_image.mp hcB with ⟨i₀, _, rfl⟩
    let v₀ : {v : V // h.IsTreeVert v} := h.junction i₀.1 i₀.2
    have hfilt_eq : Finset.univ.filter (fun v : {v : V // h.IsTreeVert v} ↦
        h.nodeLabel v = (h.sortedTreeLeaf i₀.1).1.1) = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hlbl ↦ ?_, fun heq ↦ heq ▸ h.nodeLabel_junction i₀.2⟩
      by_cases ht : IsTreeNode h.removedReticulationTree v
      · have hnl : h.nodeLabel v =
            (h.sortedTreeLeaf (h.junctionEquiv.symm ⟨v, ht⟩).1).1.1 := by
          unfold nodeLabel; rw [dite_eq_left ht]
        rw [hnl] at hlbl
        have hsub_eq : h.junctionEquiv.symm ⟨v, ht⟩ = i₀ :=
          Subtype.ext (h.sortedTreeLeaf_injective (Subtype.ext (Subtype.ext hlbl)))
        have hv_eq := congrArg (fun x ↦ (h.junctionEquiv x : {v : V // h.IsTreeVert v})) hsub_eq
        simpa [v₀] using hv_eq
      · by_cases hp : IsReticulationParent D v.1
        · exfalso
          rw [h.nodeLabel_of_isReticulationParent hp] at hlbl
          have hy_mem : h.retParentLabel ⟨v.1, hp⟩ ∈ h.retLeafFinset :=
            h.retLeaf_mem_retLeafFinset _
          have hy_eq : (h.sortedTreeLeaf i₀.1).1 = h.retParentLabel ⟨v.1, hp⟩ :=
            Subtype.ext hlbl.symm
          exact (h.mem_treeLeafFinset_iff_not_mem_retLeafFinset.mp (h.sortedTreeLeaf i₀.1).2)
            (hy_eq ▸ hy_mem)
        · exfalso
          have h0 : h.nodeLabel v = 0 := by
            unfold nodeLabel; rw [dite_eq_right ht, dite_eq_right hp]
          rw [h0] at hlbl
          have hpos := (Finset.mem_Icc.mp (h.sortedTreeLeaf i₀.1).1.2).1
          omega
    rw [hfilt_eq, Finset.sum_singleton]
    exact h.count_allIndexedPathVerts_of_isTreeNode (h.isTreeNode_junction i₀.2)
  · by_cases hcR : c ∈ h.rawUnaryFinset
    · have hcU : c ∈ BSet ∪ h.rawUnaryFinset := Finset.mem_union_right _ hcR
      rw [ite_eq_left hcU]
      rcases Finset.mem_image.mp hcR with ⟨y, hy, rfl⟩
      have hfilt_eq : Finset.univ.filter (fun v : {v : V // h.IsTreeVert v} ↦
          h.nodeLabel v = y.1) =
          Finset.univ.filter (h.isRetParentWithLabel y) := by
        ext v
        simp only [isRetParentWithLabel, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hlbl ↦ ?_, fun ⟨hp, hrl⟩ ↦ ?_⟩
        · by_cases ht : IsTreeNode h.removedReticulationTree v
          · exfalso
            let i₀ := h.junctionEquiv.symm ⟨v, ht⟩
            have hnl : h.nodeLabel v = (h.sortedTreeLeaf i₀.1).1.1 := by
              unfold nodeLabel; rw [dite_eq_left ht]
            rw [hnl] at hlbl
            have hy_eq : (h.sortedTreeLeaf i₀.1).1 = y := Subtype.ext hlbl
            exact (h.mem_treeLeafFinset_iff_not_mem_retLeafFinset.mp (h.sortedTreeLeaf i₀.1).2)
              (hy_eq ▸ hy)
          · by_cases hp : IsReticulationParent D v.1
            · rw [h.nodeLabel_of_isReticulationParent hp] at hlbl
              exact ⟨hp, Subtype.ext hlbl⟩
            · exfalso
              have h0 : h.nodeLabel v = 0 := by
                unfold nodeLabel; rw [dite_eq_right ht, dite_eq_right hp]
              rw [h0] at hlbl
              have hpos := (Finset.mem_Icc.mp y.2).1
              omega
        · rw [h.nodeLabel_of_isReticulationParent hp]
          exact congrArg Subtype.val hrl
      rw [hfilt_eq]
      have hsum_one : (∑ v ∈ Finset.univ.filter (h.isRetParentWithLabel y),
          h.allIndexedPathVerts.count v) =
          ∑ _v ∈ Finset.univ.filter (h.isRetParentWithLabel y), 1 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        obtain ⟨hp, _⟩ := (Finset.mem_filter.mp hv).2
        exact h.count_allIndexedPathVerts_of_isReticulationParent hp
      rw [hsum_one, Finset.sum_const, smul_eq_mul, mul_one]
      exact h.card_reticulationParents_with_label ⟨y, hy⟩
    · have hcU : c ∉ BSet ∪ h.rawUnaryFinset := by simp [hcB, hcR]
      rw [ite_eq_right hcU]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hlbl : h.nodeLabel v = c := (Finset.mem_filter.mp hv).2
      refine h.count_allIndexedPathVerts_eq_zero_of_not_internal ?_
      rintro (ht | hp)
      · apply hcB
        let i₀ := h.junctionEquiv.symm ⟨v, ht⟩
        have hnl : h.nodeLabel v = (h.sortedTreeLeaf i₀.1).1.1 := by
          unfold nodeLabel; rw [dite_eq_left ht]
        rw [← hlbl, hnl]
        exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
      · apply hcR
        rw [h.nodeLabel_of_isReticulationParent hp] at hlbl
        exact Finset.mem_image.mpr
          ⟨h.retParentLabel ⟨v.1, hp⟩, h.retLeaf_mem_retLeafFinset _, hlbl⟩

/-- **Double-word theorem (Section 2, line 161)**: `h.rawPathWord` is a double word on `n - 1`
letters (`IsDoubleWord (n - 1) h.rawPathWord`). -/
theorem isDoubleWord_rawPathWord (h : IsOneComponentTreeChildDAG D n k leaf) :
    IsDoubleWord (n - 1) h.rawPathWord := by
  classical
  let BSet : Finset ℕ :=
    Finset.univ.image fun i : {i : Fin (n - k) // 0 < i.1} ↦ (h.sortedTreeLeaf i.1).1.1
  have htoFinset : h.rawPathWord.toFinset = BSet ∪ h.rawUnaryFinset := by
    ext c
    rw [List.mem_toFinset, ← List.count_pos_iff, h.count_rawPathWord_eq]
    change 0 < (if c ∈ BSet ∪ h.rawUnaryFinset then 2 else 0) ↔ c ∈ BSet ∪ h.rawUnaryFinset
    by_cases hc : c ∈ BSet ∪ h.rawUnaryFinset
    · rw [ite_eq_left hc]; simp [hc]
    · rw [ite_eq_right hc]; simp [hc]
  have hdisj : Disjoint BSet h.rawUnaryFinset := by
    rw [Finset.disjoint_left]
    rintro _ hb hu
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨y, hy, hy_eq⟩
    exact (h.mem_treeLeafFinset_iff_not_mem_retLeafFinset.mp (h.sortedTreeLeaf i.1).2)
      ((Subtype.ext hy_eq.symm : (h.sortedTreeLeaf i.1).1 = y) ▸ hy)
  have hB_inj : Set.InjOn
      (fun i : {i : Fin (n - k) // 0 < i.1} ↦ (h.sortedTreeLeaf i.1).1.1)
      ↑(Finset.univ : Finset {i : Fin (n - k) // 0 < i.1}) := by
    intro i₁ _ i₂ _ heq
    exact Subtype.ext (h.sortedTreeLeaf_injective (Subtype.ext (Subtype.ext heq)))
  have hB_card : BSet.card = n - 1 - k := by
    rw [Finset.card_image_of_injOn hB_inj, Finset.card_univ]
    have hcard_eq : Fintype.card {i : Fin (n - k) // 0 < i.1} =
        Fintype.card {v : {v : V // h.IsTreeVert v} // IsTreeNode h.removedReticulationTree v} :=
      Fintype.card_congr h.junctionEquiv
    rw [hcard_eq, ← Nat.card_eq_fintype_card, ← Set.ncard_univ,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    simpa using h.ncard_binaryInternalNodes_removedReticulationTree
  have hk1 : k + 1 ≤ n := h.1.reticulations_add_one_le
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [htoFinset, Finset.card_union_of_disjoint hdisj, hB_card, h.card_rawUnaryFinset]
    omega
  · have hc' : c ∈ BSet ∪ h.rawUnaryFinset := by
      rw [← htoFinset]; exact List.mem_toFinset.mpr hc
    rw [h.count_rawPathWord_eq, ite_eq_left hc']

/-- Every element of `h.rawUnaryFinset` occurs in `h.rawPathWord`. -/
theorem rawUnaryFinset_subset_toFinset_rawPathWord (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.rawUnaryFinset ⊆ h.rawPathWord.toFinset := by
  intro c hc
  rw [List.mem_toFinset, ← List.count_pos_iff, h.count_rawPathWord_eq,
    ite_eq_left (Finset.mem_union_right _ hc)]
  omega

/-! ### Section 3: Canonical Renaming into $\mathcal{H}_{n-1,k}$ and Quotient Map -/

/-- The canonical word $\omega \in \mathcal{C}_{n-1,0}$ obtained by order-of-second-occurrence
renaming of `h.rawPathWord` (Section 2, line 161 of `arXiv:2110.03842v1`). -/
noncomputable def forwardCWord (h : IsOneComponentTreeChildDAG D n k leaf) : CWord (n - 1) 0 :=
  ⟨canonicalSecondOccRename (n - 1) h.rawPathWord,
    h.isDoubleWord_rawPathWord.isCWord_zero_canonicalSecondOccRename⟩

/-- The $k$-element subset $A \subseteq \mathrm{Fin}(n - 1)$ of renamed unary labels
(Section 2, line 161 of `arXiv:2110.03842v1`). -/
noncomputable def forwardUnarySubset (h : IsOneComponentTreeChildDAG D n k leaf) :
    {A : Finset (Fin (n - 1)) // A.card = k} :=
  ⟨h.rawUnaryFinset.attach.image fun x ↦
      ⟨secondOccRank h.rawPathWord x.1,
        h.isDoubleWord_rawPathWord.secondOccRank_lt
          (List.mem_toFinset.mp (h.rawUnaryFinset_subset_toFinset_rawPathWord x.2))⟩, by
    rw [Finset.card_image_of_injective, Finset.card_attach, h.card_rawUnaryFinset]
    intro x y heq
    have hrank : secondOccRank h.rawPathWord x.1 = secondOccRank h.rawPathWord y.1 :=
      congrArg Fin.val heq
    exact Subtype.ext (h.isDoubleWord_rawPathWord.secondOccRank_injOn
      (h.rawUnaryFinset_subset_toFinset_rawPathWord x.2)
      (h.rawUnaryFinset_subset_toFinset_rawPathWord y.2) hrank)⟩

/-- Characterization of membership in `h.forwardUnarySubset.1`. -/
theorem mem_forwardUnarySubset_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    (a : Fin (n - 1)) :
    a ∈ h.forwardUnarySubset.1 ↔
      ∃ x ∈ h.rawUnaryFinset, secondOccRank h.rawPathWord x = a.1 := by
  simp only [forwardUnarySubset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, congrArg Fin.val heq⟩, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  exact ⟨x, hx, Fin.ext heq⟩

/-- The word in $\mathcal{H}_{n-1,k}$ associated to `(D, leaf)` via Lemma 1
(`hWordEquivCWordZeroProdPowersetCard.symm`, Section 2, line 161 of `arXiv:2110.03842v1`). -/
noncomputable def forwardHWord (h : IsOneComponentTreeChildDAG D n k leaf) : HWord (n - 1) k :=
  (hWordEquivCWordZeroProdPowersetCard (n - 1) k).symm (h.forwardCWord, h.forwardUnarySubset)

/-- `hWordEquivCWordZeroProdPowersetCard` sends `h.forwardHWord` back to
`(h.forwardCWord, h.forwardUnarySubset)`. -/
@[simp] theorem hWordEquiv_forwardHWord (h : IsOneComponentTreeChildDAG D n k leaf) :
    hWordEquivCWordZeroProdPowersetCard (n - 1) k h.forwardHWord =
      (h.forwardCWord, h.forwardUnarySubset) :=
  (hWordEquivCWordZeroProdPowersetCard (n - 1) k).apply_symm_apply _

/-- The `k`-element finset of second-occurrence indices in `h.rawPathWord` of the unary labels
`h.rawUnaryFinset`. -/
noncomputable def rawSecondOccIdxFinset (h : IsOneComponentTreeChildDAG D n k leaf) :
    Finset ℕ :=
  h.rawUnaryFinset.image (secondOccIdx h.rawPathWord)

/-- `h.rawSecondOccIdxFinset` has cardinality `k`. -/
theorem card_rawSecondOccIdxFinset (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.rawSecondOccIdxFinset.card = k := by
  rw [rawSecondOccIdxFinset,
    Finset.card_image_of_injOn
      (h.isDoubleWord_rawPathWord.secondOccIdx_injOn.mono
        (Finset.coe_subset.mpr h.rawUnaryFinset_subset_toFinset_rawPathWord)),
    h.card_rawUnaryFinset]

/-- Every index in `h.rawSecondOccIdxFinset` is strictly less than `h.rawPathWord.length`. -/
theorem rawSecondOccIdxFinset_lt_length (h : IsOneComponentTreeChildDAG D n k leaf)
    {idx : ℕ} (hidx : idx ∈ h.rawSecondOccIdxFinset) : idx < h.rawPathWord.length := by
  rcases Finset.mem_image.mp hidx with ⟨c, hc, rfl⟩
  exact secondOccIdx_lt_length
    (by rw [h.isDoubleWord_rawPathWord.count_eq_two
      (List.mem_toFinset.mp (h.rawUnaryFinset_subset_toFinset_rawPathWord hc))])

/-- Every letter at an index in `h.rawSecondOccIdxFinset` belongs to `Finset.Icc 1 n`. -/
theorem getElem_rawSecondOccIdxFinset_mem_Icc
    (h : IsOneComponentTreeChildDAG D n k leaf) {idx : ℕ} (hidx : idx ∈ h.rawSecondOccIdxFinset) :
    h.rawPathWord[idx]'(h.rawSecondOccIdxFinset_lt_length hidx) ∈ Finset.Icc 1 n := by
  rcases Finset.mem_image.mp hidx with ⟨c, hc, hce⟩
  have hget : h.rawPathWord[idx]'(h.rawSecondOccIdxFinset_lt_length hidx) = c := by
    simp only [← hce]
    exact getElem_secondOccIdx
      (by rw [h.isDoubleWord_rawPathWord.count_eq_two
        (List.mem_toFinset.mp (h.rawUnaryFinset_subset_toFinset_rawPathWord hc))])
  rcases Finset.mem_image.mp hc with ⟨y, _, rfl⟩
  exact hget ▸ y.2

/-- The ordered $k$-tuple $\tau \in \{1, \dots, n\}^{\underline{k}}$ recording the labels of the
unary internal nodes ordered by their second occurrence in `h.rawPathWord`
(Section 2, line 159 of `arXiv:2110.03842v1`). -/
noncomputable def forwardKTuple (h : IsOneComponentTreeChildDAG D n k leaf) : KTuple n k where
  toFun j :=
    let emb := h.rawSecondOccIdxFinset.orderEmbOfFin h.card_rawSecondOccIdxFinset
    have hmem : emb j ∈ h.rawSecondOccIdxFinset :=
      Finset.orderEmbOfFin_mem h.rawSecondOccIdxFinset h.card_rawSecondOccIdxFinset j
    ⟨h.rawPathWord[emb j]'(h.rawSecondOccIdxFinset_lt_length hmem),
      h.getElem_rawSecondOccIdxFinset_mem_Icc hmem⟩
  inj' j₁ j₂ heq := by
    let emb := h.rawSecondOccIdxFinset.orderEmbOfFin h.card_rawSecondOccIdxFinset
    have hmem₁ : emb j₁ ∈ h.rawSecondOccIdxFinset :=
      Finset.orderEmbOfFin_mem h.rawSecondOccIdxFinset h.card_rawSecondOccIdxFinset j₁
    have hmem₂ : emb j₂ ∈ h.rawSecondOccIdxFinset :=
      Finset.orderEmbOfFin_mem h.rawSecondOccIdxFinset h.card_rawSecondOccIdxFinset j₂
    have hval : h.rawPathWord[emb j₁]'(h.rawSecondOccIdxFinset_lt_length hmem₁) =
        h.rawPathWord[emb j₂]'(h.rawSecondOccIdxFinset_lt_length hmem₂) :=
      congrArg Subtype.val heq
    rcases Finset.mem_image.mp hmem₁ with ⟨c₁, hc₁, hce₁⟩
    rcases Finset.mem_image.mp hmem₂ with ⟨c₂, hc₂, hce₂⟩
    have hc₁_cnt : 2 ≤ h.rawPathWord.count c₁ := by
      rw [h.isDoubleWord_rawPathWord.count_eq_two
        (List.mem_toFinset.mp (h.rawUnaryFinset_subset_toFinset_rawPathWord hc₁))]
    have hc₂_cnt : 2 ≤ h.rawPathWord.count c₂ := by
      rw [h.isDoubleWord_rawPathWord.count_eq_two
        (List.mem_toFinset.mp (h.rawUnaryFinset_subset_toFinset_rawPathWord hc₂))]
    have hg₁ : h.rawPathWord[emb j₁]'(h.rawSecondOccIdxFinset_lt_length hmem₁) = c₁ := by
      simp only [← hce₁]; exact getElem_secondOccIdx hc₁_cnt
    have hg₂ : h.rawPathWord[emb j₂]'(h.rawSecondOccIdxFinset_lt_length hmem₂) = c₂ := by
      simp only [← hce₂]; exact getElem_secondOccIdx hc₂_cnt
    have hc_eq : c₁ = c₂ := hg₁.symm.trans (hval.trans hg₂)
    subst hc_eq
    exact emb.injective (hce₁.symm.trans hce₂)

/-- For `j : Fin k`, `(h.forwardKTuple j).1 ∈ h.rawUnaryFinset` and its second occurrence index
in `h.rawPathWord` is
`h.rawSecondOccIdxFinset.orderEmbOfFin h.card_rawSecondOccIdxFinset j`. -/
theorem forwardKTuple_spec (h : IsOneComponentTreeChildDAG D n k leaf) (j : Fin k) :
    (h.forwardKTuple j).1 ∈ h.rawUnaryFinset ∧
      secondOccIdx h.rawPathWord (h.forwardKTuple j).1 =
        h.rawSecondOccIdxFinset.orderEmbOfFin h.card_rawSecondOccIdxFinset j := by
  let emb := h.rawSecondOccIdxFinset.orderEmbOfFin h.card_rawSecondOccIdxFinset
  have hmem : emb j ∈ h.rawSecondOccIdxFinset :=
    Finset.orderEmbOfFin_mem h.rawSecondOccIdxFinset h.card_rawSecondOccIdxFinset j
  rcases Finset.mem_image.mp hmem with ⟨c, hc, hce⟩
  have hc_cnt : 2 ≤ h.rawPathWord.count c := by
    rw [h.isDoubleWord_rawPathWord.count_eq_two
      (List.mem_toFinset.mp (h.rawUnaryFinset_subset_toFinset_rawPathWord hc))]
  have hval : (h.forwardKTuple j).1 = c := by
    change h.rawPathWord[emb j]'(h.rawSecondOccIdxFinset_lt_length hmem) = c
    simp only [← hce]; exact getElem_secondOccIdx hc_cnt
  rw [hval]
  exact ⟨hc, hce⟩

/-- The set of entries of `h.forwardKTuple` is `h.retLeafFinset`. -/
@[simp] theorem retLeaves_forwardKTuple (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.forwardKTuple.retLeaves = h.retLeafFinset := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · obtain ⟨j, rfl⟩ := KTuple.mem_retLeaves.mp hx
    obtain ⟨hc, _⟩ := h.forwardKTuple_spec j
    rcases Finset.mem_image.mp hc with ⟨y, hy, hy_eq⟩
    exact Subtype.ext hy_eq.symm ▸ hy
  · rw [h.card_retLeafFinset, KTuple.card_retLeaves]

private theorem strictMono_eq_of_surj {α : Type*} [LinearOrder α] {m : ℕ}
    {f g : Fin m → α} (hf : StrictMono f) (hg : StrictMono g)
    (hsurj : ∀ a, (∃ i, f i = a) ↔ (∃ i, g i = a)) : f = g := by
  have hle : ∀ (f₁ f₂ : Fin m → α), StrictMono f₁ → StrictMono f₂ →
      (∀ a, (∃ i, f₁ i = a) ↔ (∃ i, f₂ i = a)) → ∀ j : Fin m, f₁ j ≤ f₂ j := by
    intro f₁ f₂ hf₁ hf₂ hsurj' j
    rcases j with ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_contra hnot
      have hlt : f₂ ⟨k, hk⟩ < f₁ ⟨k, hk⟩ := not_le.mp hnot
      obtain ⟨⟨i, hi⟩, hfi⟩ := (hsurj' (f₂ ⟨k, hk⟩)).mpr ⟨⟨k, hk⟩, rfl⟩
      have hik : i < k := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hki
        · exact lt_irrefl _ (hfi ▸ hlt)
        · exact lt_asymm hlt (hfi ▸ hf₁ (Fin.mk_lt_mk.mpr hki))
      have hle_i := ih i hik (lt_trans hik hk)
      have hlt_f2 : f₂ ⟨i, lt_trans hik hk⟩ < f₂ ⟨k, hk⟩ := hf₂ (Fin.mk_lt_mk.mpr hik)
      rw [← hfi] at hlt_f2
      exact not_le.mpr hlt_f2 hle_i
  funext j
  exact le_antisymm (hle f g hf hg hsurj j) (hle g f hg hf (fun a ↦ (hsurj a).symm) j)

/-- The `j`-th element of `h.forwardUnarySubset.1` in increasing order is the second-occurrence
rank of `(h.forwardKTuple j).1`. -/
theorem forwardUnarySubset_orderEmbOfFin (h : IsOneComponentTreeChildDAG D n k leaf) (j : Fin k) :
    ((h.forwardUnarySubset.1.orderEmbOfFin h.forwardUnarySubset.2 j : Fin (n - 1)) : ℕ) =
      secondOccRank h.rawPathWord (h.forwardKTuple j).1 := by
  let embA := h.forwardUnarySubset.1.orderEmbOfFin h.forwardUnarySubset.2
  let f : Fin k → Fin (n - 1) := fun r ↦
    ⟨secondOccRank h.rawPathWord (h.forwardKTuple r).1,
      h.isDoubleWord_rawPathWord.secondOccRank_lt
        (List.mem_toFinset.mp
          (h.rawUnaryFinset_subset_toFinset_rawPathWord (h.forwardKTuple_spec r).1))⟩
  have hf_strict : StrictMono f := by
    intro r₁ r₂ hr
    rw [Fin.lt_def]
    have hmem₁ : (h.forwardKTuple r₁).1 ∈ h.rawPathWord :=
      List.mem_toFinset.mp
        (h.rawUnaryFinset_subset_toFinset_rawPathWord (h.forwardKTuple_spec r₁).1)
    rw [secondOccRank_lt_iff_secondOccIdx_lt hmem₁,
      (h.forwardKTuple_spec r₁).2, (h.forwardKTuple_spec r₂).2]
    exact (h.rawSecondOccIdxFinset.orderEmbOfFin h.card_rawSecondOccIdxFinset).strictMono hr
  have hf_mem : ∀ r : Fin k, f r ∈ h.forwardUnarySubset.1 := by
    intro r
    rw [h.mem_forwardUnarySubset_iff]
    exact ⟨(h.forwardKTuple r).1, (h.forwardKTuple_spec r).1, rfl⟩
  have hf_range : Finset.univ.image f = h.forwardUnarySubset.1 := by
    refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
    · rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩; exact hf_mem r
    · rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ,
        Fintype.card_fin, h.forwardUnarySubset.2]
  have heq_fn : (embA : Fin k → Fin (n - 1)) = f := by
    refine strictMono_eq_of_surj embA.strictMono hf_strict fun a ↦ ?_
    have h1 : (∃ i : Fin k, embA i = a) ↔ a ∈ h.forwardUnarySubset.1 := by
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸
        Finset.orderEmbOfFin_mem h.forwardUnarySubset.1 h.forwardUnarySubset.2 i, fun ha ↦ ?_⟩
      let iso := h.forwardUnarySubset.1.orderIsoOfFin h.forwardUnarySubset.2
      refine ⟨iso.symm ⟨a, ha⟩, ?_⟩
      rw [← Finset.coe_orderIsoOfFin_apply h.forwardUnarySubset.1 h.forwardUnarySubset.2]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨a, ha⟩)
    have h2 : (∃ i : Fin k, f i = a) ↔ a ∈ h.forwardUnarySubset.1 := by
      rw [← hf_range, Finset.mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    exact h1.trans h2.symm
  exact congrArg Fin.val (congrFun heq_fn j)

section IsoInvariance

variable {W : Type*} [Fintype W] {D₂ : Digraph W} {leaf₂ : Finset.Icc 1 n ↪ W}

private theorem inDegree_eq_of_iso (φ : D.Iso D₂) (v : V) :
    D₂.inDegree (φ v) = D.inDegree v := by
  rw [Digraph.inDegree_def, Digraph.inDegree_def,
    Digraph.inNeighborSet_def, Digraph.inNeighborSet_def]
  have hset : ({w : W | D₂.Adj w (φ v)} : Set W) = φ '' ({u : V | D.Adj u v} : Set V) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩,
      fun ⟨u, hu, huw⟩ ↦ huw ▸ φ.map_rel_iff.mpr hu⟩
    rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hw
  rw [hset, Set.ncard_image_of_injective _ φ.injective]

private theorem outDegree_eq_of_iso (φ : D.Iso D₂) (v : V) :
    D₂.outDegree (φ v) = D.outDegree v := by
  rw [Digraph.outDegree_def, Digraph.outDegree_def,
    Digraph.outNeighborSet_def, Digraph.outNeighborSet_def]
  have hset : ({w : W | D₂.Adj (φ v) w} : Set W) = φ '' ({u : V | D.Adj v u} : Set V) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩,
      fun ⟨u, hu, huw⟩ ↦ huw ▸ φ.map_rel_iff.mpr hu⟩
    rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hw
  rw [hset, Set.ncard_image_of_injective _ φ.injective]

private theorem isReticulationNode_iff_of_iso (φ : D.Iso D₂) (v : V) :
    IsReticulationNode D₂ (φ v) ↔ IsReticulationNode D v := by
  rw [isReticulationNode_iff, isReticulationNode_iff,
    inDegree_eq_of_iso φ v, outDegree_eq_of_iso φ v]

private theorem isTreeVert_iff_of_iso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂) (v : V) :
    h₂.IsTreeVert (φ v) ↔ h₁.IsTreeVert v := by
  rw [isTreeVert_iff, isTreeVert_iff, isReticulationNode_iff_of_iso φ v]
  refine and_congr_right' (not_congr ?_)
  refine ⟨fun ⟨r, hr, hvr⟩ ↦ ⟨φ.symm r, ?_, ?_⟩,
    fun ⟨r, hr, hvr⟩ ↦ ⟨φ r, (isReticulationNode_iff_of_iso φ r).mpr hr, φ.map_rel_iff.mpr hvr⟩⟩
  · have h := hr; rw [← φ.apply_symm_apply r, isReticulationNode_iff_of_iso φ] at h; exact h
  · rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hvr

private def treeIsoOfIso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂) :
    h₁.removedReticulationTree.Iso h₂.removedReticulationTree where
  toFun v := ⟨φ v.1, (isTreeVert_iff_of_iso h₁ h₂ φ v.1).mpr v.2⟩
  invFun w := ⟨φ.symm w.1, by
    have hw := w.2
    rw [← φ.apply_symm_apply w.1, isTreeVert_iff_of_iso h₁ h₂ φ] at hw
    exact hw⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' {u v} := by
    simp only [removedReticulationTree_adj]
    exact φ.map_rel_iff

private theorem retParentLabel_eq_of_iso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂)
    (hφ : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x)
    (u : {v : V // IsReticulationParent D v}) :
    let u₂ : {w : W // IsReticulationParent D₂ w} :=
      ⟨φ u.1, by
        obtain ⟨r, hr, hur⟩ := u.2
        exact ⟨φ r, (isReticulationNode_iff_of_iso φ r).mpr hr, φ.map_rel_iff.mpr hur⟩⟩
    h₂.retParentLabel u₂ = h₁.retParentLabel u := by
  intro u₂
  have hrc : h₂.retChild u₂ =
      ⟨φ (h₁.retChild u).1, (isReticulationNode_iff_of_iso φ _).mpr (h₁.retChild u).2⟩ :=
    (h₂.retChild_eq_iff).mpr (φ.map_rel_iff.mpr (h₁.adj_retChild u))
  have hadj_leaf : D₂.Adj (φ (h₁.retChild u).1) (leaf₂ (h₁.retParentLabel u)) := by
    rw [← hφ (h₁.retParentLabel u), φ.map_rel_iff, ← h₁.retLeaf_eq_iff,
      ← retParentLabel_def]
  have hret_leaf : h₂.retLeaf (h₂.retChild u₂) = h₁.retParentLabel u := by
    rw [h₂.retLeaf_eq_iff, hrc]
    exact hadj_leaf
  rw [retParentLabel_def, hret_leaf]

private theorem retLeafFinset_eq_of_iso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂)
    (hφ : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x) :
    h₂.retLeafFinset = h₁.retLeafFinset := by
  ext x
  rw [h₁.mem_retLeafFinset_iff_exists_retLeaf, h₂.mem_retLeafFinset_iff_exists_retLeaf]
  refine ⟨fun ⟨r₂, hr₂⟩ ↦ ?_, fun ⟨r₁, hr₁⟩ ↦ ?_⟩
  · let r₁ : {v : V // IsReticulationNode D v} :=
      ⟨φ.symm r₂.1, by
        have h := r₂.2
        rw [← φ.apply_symm_apply r₂.1, isReticulationNode_iff_of_iso φ] at h; exact h⟩
    refine ⟨r₁, ?_⟩
    rw [h₁.retLeaf_eq_iff, ← φ.map_rel_iff, φ.apply_symm_apply, hφ, ← hr₂]
    exact h₂.adj_leaf_retLeaf r₂
  · let r₂ : {w : W // IsReticulationNode D₂ w} :=
      ⟨φ r₁.1, (isReticulationNode_iff_of_iso φ r₁.1).mpr r₁.2⟩
    refine ⟨r₂, ?_⟩
    rw [h₂.retLeaf_eq_iff, ← hφ, ← hr₁, φ.map_rel_iff]
    exact h₁.adj_leaf_retLeaf r₁

private theorem rawUnaryFinset_eq_of_iso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂)
    (hφ : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x) :
    h₂.rawUnaryFinset = h₁.rawUnaryFinset := by
  rw [rawUnaryFinset, rawUnaryFinset, retLeafFinset_eq_of_iso h₁ h₂ φ hφ]

private theorem rawPathWord_eq_of_iso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂)
    (hφ : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x) :
    h₂.rawPathWord = h₁.rawPathWord := by
  classical
  let φ_T := treeIsoOfIso h₁ h₂ φ
  have hroot_T : φ_T h₁.treeRoot = h₂.treeRoot := by
    apply Subtype.ext
    rw [h₂.treeRoot_coe]
    apply h₂.1.eq_root_of_isRootNode
    rw [isRootNode_iff]
    change D₂.inDegree (φ h₁.treeRoot.1) = 0 ∧ D₂.outDegree (φ h₁.treeRoot.1) = 1
    rw [inDegree_eq_of_iso φ, outDegree_eq_of_iso φ, h₁.treeRoot_coe]
    exact h₁.1.isRootNode_root
  have htreeFinset : h₂.treeLeafFinset = h₁.treeLeafFinset := by
    rw [treeLeafFinset_def, treeLeafFinset_def, retLeafFinset_eq_of_iso h₁ h₂ φ hφ]
  have hsorted : ∀ i : Fin (n - k), (h₂.sortedTreeLeaf i).1 = (h₁.sortedTreeLeaf i).1 := by
    intro i
    have heq_fn : (fun j : Fin (n - k) ↦ (h₂.sortedTreeLeaf j).1) =
        (fun j : Fin (n - k) ↦ (h₁.sortedTreeLeaf j).1) := by
      refine strictMono_eq_of_surj
        (fun a b hab ↦ h₂.sortedTreeLeaf_strictMono hab)
        (fun a b hab ↦ h₁.sortedTreeLeaf_strictMono hab)
        fun x ↦ ?_
      have hmem₂ : (∃ j, (h₂.sortedTreeLeaf j).1 = x) ↔ x ∈ h₂.treeLeafFinset :=
        ⟨fun ⟨j, hj⟩ ↦ hj ▸ (h₂.sortedTreeLeaf j).2, fun hx ↦ by
          obtain ⟨j, hj⟩ := h₂.sortedTreeLeaf_surjective ⟨x, hx⟩
          exact ⟨j, congrArg Subtype.val hj⟩⟩
      have hmem₁ : (∃ j, (h₁.sortedTreeLeaf j).1 = x) ↔ x ∈ h₁.treeLeafFinset :=
        ⟨fun ⟨j, hj⟩ ↦ hj ▸ (h₁.sortedTreeLeaf j).2, fun hx ↦ by
          obtain ⟨j, hj⟩ := h₁.sortedTreeLeaf_surjective ⟨x, hx⟩
          exact ⟨j, congrArg Subtype.val hj⟩⟩
      rw [hmem₂, hmem₁, htreeFinset]
    exact congrFun heq_fn i
  have hleafVert : ∀ i : Fin (n - k), h₂.treeLeafVert i = φ_T (h₁.treeLeafVert i) := by
    intro i
    apply Subtype.ext
    change leaf₂ (h₂.sortedTreeLeaf i).1 = φ (leaf (h₁.sortedTreeLeaf i).1)
    rw [hsorted i, hφ]
  have hrootVerts : ∀ v : {v : V // h₁.IsTreeVert v},
      h₂.rootVerts (φ_T v) = (h₁.rootVerts v).map φ_T := by
    intro v
    have hnodup : ((h₁.rootVerts v).map φ_T).Nodup :=
      (h₁.rootVerts_nodup v).map φ_T.injective
    have hchain : ((h₁.rootVerts v).map φ_T).IsChain h₂.removedReticulationTree.Adj :=
      (List.isChain_map (f := φ_T)).mpr
        ((h₁.isChain_rootVerts v).imp fun _ _ hadj ↦ φ_T.map_rel_iff.mpr hadj)
    have hhead : ((h₁.rootVerts v).map φ_T).head? = some h₂.treeRoot := by
      rw [List.head?_map, h₁.rootVerts_head? v, Option.map_some, hroot_T]
    have hlast : ((h₁.rootVerts v).map φ_T).getLast? = some (φ_T v) := by
      rw [List.getLast?_map, h₁.rootVerts_getLast? v, Option.map_some]
    let eqv := arrowWalkEquiv h₂.removedReticulationTree h₂.treeRoot (φ_T v)
    let q := eqv.symm ⟨(h₁.rootVerts v).map φ_T, hchain, hhead, hlast⟩
    have heq_w : h₂.rootWalk (φ_T v) = q :=
      ((h₂.uniqueArrowWalkFromTreeRoot (φ_T v)).uniq q).symm
    change (h₂.rootWalk (φ_T v)).vertices = (h₁.rootVerts v).map φ_T
    rw [heq_w, ← arrowWalkEquiv_apply_coe (p := q)]
    exact congrArg Subtype.val (eqv.apply_symm_apply _)
  have hfull : ∀ i : Fin (n - k), h₂.fullInternalPath i = (h₁.fullInternalPath i).map φ_T := by
    intro i
    change ((h₂.rootVerts (h₂.treeLeafVert i)).tail).dropLast =
      (((h₁.rootVerts (h₁.treeLeafVert i)).tail).dropLast).map φ_T
    rw [hleafVert i, hrootVerts (h₁.treeLeafVert i)]
    simp [List.map_tail, List.map_dropLast]
  have hcov : ∀ i : Fin (n - k), h₂.coveredBefore i = φ_T '' h₁.coveredBefore i := by
    intro i
    ext w
    change (∃ j : Fin (n - k), j < i ∧ w ∈ h₂.fullInternalPath j) ↔
      w ∈ φ_T '' {v | ∃ j : Fin (n - k), j < i ∧ v ∈ h₁.fullInternalPath j}
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hji, hj⟩ ↦ ?_, fun ⟨v, ⟨j, hji, hj⟩, hv_eq⟩ ↦ ?_⟩
    · rw [hfull j, List.mem_map] at hj
      obtain ⟨v, hv, rfl⟩ := hj
      exact ⟨v, ⟨j, hji, hv⟩, rfl⟩
    · subst hv_eq
      refine ⟨j, hji, ?_⟩
      rw [hfull j, List.mem_map]
      exact ⟨v, hj, rfl⟩
  have hjunc : ∀ (i : Fin (n - k)) (hi : 0 < i.1),
      h₂.junction i hi = φ_T (h₁.junction i hi) := by
    intro i hi
    have hfilt : (h₂.fullInternalPath i).filter (fun w ↦ w ∈ h₂.coveredBefore i) =
        ((h₁.fullInternalPath i).filter (fun v ↦ v ∈ h₁.coveredBefore i)).map φ_T := by
      rw [hfull i, List.filter_map]
      congr 1
      refine List.filter_congr fun v _ ↦ ?_
      simp only [Function.comp_apply, decide_eq_decide, hcov i, Set.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ φ_T.injective heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    change ((h₂.fullInternalPath i).filter (fun w ↦ w ∈ h₂.coveredBefore i)).getLast _ =
      φ_T (((h₁.fullInternalPath i).filter (fun v ↦ v ∈ h₁.coveredBefore i)).getLast _)
    simp_rw [hfilt]
    exact List.getLast_map _
  have hidxPath : ∀ i : Fin (n - k), h₂.indexedPath i = (h₁.indexedPath i).map φ_T := by
    intro i
    change (if hi : 0 < i.1 then
        h₂.junction i hi :: (h₂.fullInternalPath i).filter (fun w ↦ w ∉ h₂.coveredBefore i)
      else h₂.fullInternalPath i) =
      (if hi : 0 < i.1 then
        h₁.junction i hi :: (h₁.fullInternalPath i).filter (fun v ↦ v ∉ h₁.coveredBefore i)
      else h₁.fullInternalPath i).map φ_T
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi, dite_eq_left hi, hjunc i hi, List.map_cons, hfull i, List.filter_map]
      congr 2
      refine List.filter_congr fun v _ ↦ ?_
      simp only [Function.comp_apply, decide_eq_decide, hcov i, Set.mem_image, not_exists, not_and]
      exact ⟨fun h hv ↦ h v hv rfl, fun h u hu heq ↦ h (φ_T.injective heq ▸ hu)⟩
    · rw [dite_eq_right hi, dite_eq_right hi, hfull i]
  have hlabel : ∀ v : {v : V // h₁.IsTreeVert v}, h₂.nodeLabel (φ_T v) = h₁.nodeLabel v := by
    intro v
    have htree_iff : IsTreeNode h₂.removedReticulationTree (φ_T v) ↔
        IsTreeNode h₁.removedReticulationTree v := by
      rw [isTreeNode_removedReticulationTree_iff, isTreeNode_removedReticulationTree_iff,
        isTreeNode_iff, isTreeNode_iff]
      change (D₂.inDegree (φ v.1) = 1 ∧ D₂.outDegree (φ v.1) = 2) ∧
        ¬ IsReticulationParent D₂ (φ v.1) ↔
        (D.inDegree v.1 = 1 ∧ D.outDegree v.1 = 2) ∧ ¬ IsReticulationParent D v.1
      rw [inDegree_eq_of_iso φ v.1, outDegree_eq_of_iso φ v.1]
      refine and_congr_right' (not_congr ?_)
      refine ⟨fun ⟨r, hr, hvr⟩ ↦ ⟨φ.symm r, ?_, ?_⟩,
        fun ⟨r, hr, hvr⟩ ↦ ⟨φ r, (isReticulationNode_iff_of_iso φ r).mpr hr, φ.map_rel_iff.mpr hvr⟩⟩
      · have h := hr; rw [← φ.apply_symm_apply r, isReticulationNode_iff_of_iso φ] at h; exact h
      · rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hvr
    by_cases ht : IsTreeNode h₁.removedReticulationTree v
    · obtain ⟨j, hj⟩ := h₁.junctionEquiv.surjective ⟨v, ht⟩
      have hv_eq : h₁.junction j.1 j.2 = v := Subtype.ext_iff.mp hj
      have hw_eq : h₂.junction j.1 j.2 = φ_T v := (hjunc j.1 j.2).trans (congrArg φ_T hv_eq)
      have hl₁ := h₁.nodeLabel_junction j.2
      rw [hv_eq] at hl₁
      have hl₂ := h₂.nodeLabel_junction j.2
      rw [hw_eq] at hl₂
      rw [hl₁, hl₂, hsorted j.1]
    · by_cases hp : IsReticulationParent D v.1
      · have hp₂ : IsReticulationParent D₂ (φ_T v).1 := by
          obtain ⟨r, hr, hvr⟩ := hp
          exact ⟨φ r, (isReticulationNode_iff_of_iso φ r).mpr hr, φ.map_rel_iff.mpr hvr⟩
        rw [h₁.nodeLabel_of_isReticulationParent hp, h₂.nodeLabel_of_isReticulationParent hp₂]
        exact congrArg Subtype.val (retParentLabel_eq_of_iso h₁ h₂ φ hφ ⟨v.1, hp⟩)
      · have hnt₂ : ¬ IsTreeNode h₂.removedReticulationTree (φ_T v) := mt htree_iff.mp ht
        have hnp₂ : ¬ IsReticulationParent D₂ (φ_T v).1 := by
          rintro ⟨r, hr, hvr⟩
          apply hp
          refine ⟨φ.symm r, ?_, ?_⟩
          · have h := hr; rw [← φ.apply_symm_apply r, isReticulationNode_iff_of_iso φ] at h; exact h
          · rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hvr
        unfold nodeLabel
        rw [dite_eq_right ht, dite_eq_right hp, dite_eq_right hnt₂, dite_eq_right hnp₂]
  unfold rawPathWord allIndexedPathVerts
  have hall : ((List.finRange (n - k)).flatMap h₂.indexedPath) =
      ((List.finRange (n - k)).flatMap h₁.indexedPath).map φ_T := by
    rw [List.map_flatMap]
    congr 1
    funext i
    exact hidxPath i
  rw [hall, List.map_map]
  congr 1
  funext v
  exact hlabel v

/-- `forwardHWord` is invariant under leaf-preserving digraph isomorphism. -/
theorem forwardHWord_eq_of_iso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂)
    (hφ : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x) :
    h₂.forwardHWord = h₁.forwardHWord := by
  have hw := rawPathWord_eq_of_iso h₁ h₂ φ hφ
  have hu := rawUnaryFinset_eq_of_iso h₁ h₂ φ hφ
  have hc : h₂.forwardCWord = h₁.forwardCWord := by
    ext1; simp [forwardCWord, hw]
  have hs : h₂.forwardUnarySubset = h₁.forwardUnarySubset := by
    ext1; ext a
    simp only [mem_forwardUnarySubset_iff, hw, hu]
  simp [forwardHWord, hc, hs]

/-- `forwardKTuple` is invariant under leaf-preserving digraph isomorphism. -/
theorem forwardKTuple_eq_of_iso (h₁ : IsOneComponentTreeChildDAG D n k leaf)
    (h₂ : IsOneComponentTreeChildDAG D₂ n k leaf₂) (φ : D.Iso D₂)
    (hφ : ∀ x : Finset.Icc 1 n, φ (leaf x) = leaf₂ x) :
    h₂.forwardKTuple = h₁.forwardKTuple := by
  have hw := rawPathWord_eq_of_iso h₁ h₂ φ hφ
  have hu := rawUnaryFinset_eq_of_iso h₁ h₂ φ hφ
  ext j
  have hS : h₂.rawSecondOccIdxFinset = h₁.rawSecondOccIdxFinset := by
    simp [rawSecondOccIdxFinset, hw, hu]
  have hemb_fn : (fun r : Fin k ↦
      h₂.rawSecondOccIdxFinset.orderEmbOfFin h₂.card_rawSecondOccIdxFinset r) =
      (fun r : Fin k ↦
        h₁.rawSecondOccIdxFinset.orderEmbOfFin h₁.card_rawSecondOccIdxFinset r) := by
    refine strictMono_eq_of_surj
      (fun a b hab ↦
        (h₂.rawSecondOccIdxFinset.orderEmbOfFin h₂.card_rawSecondOccIdxFinset).strictMono hab)
      (fun a b hab ↦
        (h₁.rawSecondOccIdxFinset.orderEmbOfFin h₁.card_rawSecondOccIdxFinset).strictMono hab)
      fun idx ↦ ?_
    have h1 : (∃ r, h₂.rawSecondOccIdxFinset.orderEmbOfFin
        h₂.card_rawSecondOccIdxFinset r = idx) ↔ idx ∈ h₂.rawSecondOccIdxFinset :=
      ⟨fun ⟨r, hr⟩ ↦ hr ▸
        Finset.orderEmbOfFin_mem h₂.rawSecondOccIdxFinset h₂.card_rawSecondOccIdxFinset r,
        fun hidx ↦ by
          let iso := h₂.rawSecondOccIdxFinset.orderIsoOfFin h₂.card_rawSecondOccIdxFinset
          refine ⟨iso.symm ⟨idx, hidx⟩, ?_⟩
          rw [← Finset.coe_orderIsoOfFin_apply h₂.rawSecondOccIdxFinset
            h₂.card_rawSecondOccIdxFinset]
          exact congrArg Subtype.val (iso.apply_symm_apply ⟨idx, hidx⟩)⟩
    have h2 : (∃ r, h₁.rawSecondOccIdxFinset.orderEmbOfFin
        h₁.card_rawSecondOccIdxFinset r = idx) ↔ idx ∈ h₁.rawSecondOccIdxFinset :=
      ⟨fun ⟨r, hr⟩ ↦ hr ▸
        Finset.orderEmbOfFin_mem h₁.rawSecondOccIdxFinset h₁.card_rawSecondOccIdxFinset r,
        fun hidx ↦ by
          let iso := h₁.rawSecondOccIdxFinset.orderIsoOfFin h₁.card_rawSecondOccIdxFinset
          refine ⟨iso.symm ⟨idx, hidx⟩, ?_⟩
          rw [← Finset.coe_orderIsoOfFin_apply h₁.rawSecondOccIdxFinset
            h₁.card_rawSecondOccIdxFinset]
          exact congrArg Subtype.val (iso.apply_symm_apply ⟨idx, hidx⟩)⟩
    rw [h1, h2, hS]
  have hidx := congrFun hemb_fn j
  change h₂.rawPathWord[h₂.rawSecondOccIdxFinset.orderEmbOfFin
      h₂.card_rawSecondOccIdxFinset j]'(h₂.rawSecondOccIdxFinset_lt_length
        (Finset.orderEmbOfFin_mem _ _ j)) =
    h₁.rawPathWord[h₁.rawSecondOccIdxFinset.orderEmbOfFin
      h₁.card_rawSecondOccIdxFinset j]'(h₁.rawSecondOccIdxFinset_lt_length
        (Finset.orderEmbOfFin_mem _ _ j))
  simp_rw [hw, hidx]

end IsoInvariance

end IsOneComponentTreeChildDAG

/-- The forward map
$\mathcal{OTC}_{n,k} \to \mathcal{H}_{n-1,k} \times \{1,\ldots,n\}^{\underline{k}}$
of Theorem 1 (`arXiv:2110.03842v1`, Section 2, lines 138–169). -/
noncomputable def forwardMap {n k : ℕ} :
    OneComponentTreeChildNetwork n k → HWord (n - 1) k × KTuple n k :=
  Quotient.lift
    (fun A : LabeledOneComponentTreeChildDAG n k ↦
      (A.2.forwardHWord, A.2.forwardKTuple))
    (fun _ _ ⟨φ, hφ⟩ ↦ Prod.ext
      (IsOneComponentTreeChildDAG.forwardHWord_eq_of_iso _ _ φ hφ).symm
      (IsOneComponentTreeChildDAG.forwardKTuple_eq_of_iso _ _ φ hφ).symm)

/-- Evaluating `forwardMap` on `OneComponentTreeChildNetwork.ofDAG D leaf h`. -/
@[simp] theorem forwardMap_ofDAG {V : Type*} [Fintype V] {n k : ℕ} (D : Digraph V)
    (leaf : Finset.Icc 1 n ↪ V) (h : IsOneComponentTreeChildDAG D n k leaf) :
    forwardMap (OneComponentTreeChildNetwork.ofDAG D leaf h) =
      (h.forwardHWord, h.forwardKTuple) := by
  let e : V ≃ Fin (2 * n + 2 * k) := Fintype.equivFinOfCardEq h.1.card_verts
  change Prod.mk
      (h.of_iso (D.isoMapEquiv e) (fun _ ↦ rfl)).forwardHWord
      (h.of_iso (D.isoMapEquiv e) (fun _ ↦ rfl)).forwardKTuple =
    (h.forwardHWord, h.forwardKTuple)
  exact Prod.ext
    (IsOneComponentTreeChildDAG.forwardHWord_eq_of_iso h _ (D.isoMapEquiv e) (fun _ ↦ rfl))
    (IsOneComponentTreeChildDAG.forwardKTuple_eq_of_iso h _ (D.isoMapEquiv e) (fun _ ↦ rfl))

end Papers.arxiv_2110_03842
