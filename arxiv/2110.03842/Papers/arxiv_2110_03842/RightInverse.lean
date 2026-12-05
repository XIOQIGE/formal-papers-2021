module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu, "A
   Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
   https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03842.InverseConstruction

/-!
# Right-Inverse Identity for the One-Component Tree-Child Bijection

This module proves that `forwardMap` is a left inverse to `inverseMap hk` (i.e., `inverseMap hk` is
a right inverse to `forwardMap`) in Theorem 1 of Michael Fuchs, Hexuan Liu, and Guan-Ru Yu,
*"A Short Note on the Exact Counting of Tree-Child Networks"* (`arXiv:2110.03842v1`, Section 2,
lines 138–194):

1. **Leaf-partition and sorted tree-leaf agreement**:
   - In `reconstructedDAG hk w₀ A τ`, the reticulation leaves equal `τ.retLeaves` and the tree
     leaves equal `τ.treeLeaves`, so `sortedTreeLeaf r` coincides with `treeLeafAt hk τ r`.
2. **Indexed path recovery (`indexedPath_reconstructed_eq_sliceVerts`)**:
   - By strong induction on `r : Fin (n - k)`, the `r`-th indexed path of `reconstructedDAG`
     coincides with the `r`-th slice of tree vertices `posVert w₀ A (rCut w₀ A r.1 + t)`, with
     junction `.binary ⟨r.1 - 1, _⟩` for `0 < r.1`.
3. **Raw path word and `forwardMap_inverseMap`**:
   - Reading `nodeLabel` along all indexed paths produces `w₀.1.map (letterLabel hk A τ)`, where
     `letterLabel hk A τ : Fin (n - 1) → ℕ` is injective.
   - Applying `canonicalSecondOccRename` recovers `(w₀, A)` and hence `p.1 : HWord (n - 1) k`,
     while the second occurrences of `τ.retLeaves` appear in increasing index order of `A`,
     recovering `p.2 : KTuple n k`.

## Main declarations

- `forwardMap_inverseMap`

## Source correspondence

- `bij-OTCs.tex`: Section 2, bijection verification for Theorem 1
  (lines 138–194).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph

section Helpers

private theorem strictMono_fin_eq_of_image_eq {α : Type*} [LinearOrder α] {m : ℕ}
    {f g : Fin m → α} (hf : StrictMono f) (hg : StrictMono g)
    (himg : ∀ x, (∃ i, f i = x) ↔ (∃ j, g j = x)) : f = g := by
  ext i
  suffices h : ∀ k (hk : k < m), f ⟨k, hk⟩ = g ⟨k, hk⟩ from h i.1 i.2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨j₁, hj₁⟩ := (himg (f ⟨k, hk⟩)).mp ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j₂, hj₂⟩ := (himg (g ⟨k, hk⟩)).mpr ⟨⟨k, hk⟩, rfl⟩
    have hk_le_j₁ : k ≤ j₁.1 := by
      by_contra hlt
      have hlt' : j₁.1 < k := by omega
      have heq := ih j₁.1 hlt' j₁.2
      have hfl := hf (show (⟨j₁.1, j₁.2⟩ : Fin m) < ⟨k, hk⟩ from hlt')
      rw [heq, hj₁] at hfl
      exact lt_irrefl _ hfl
    have hk_le_j₂ : k ≤ j₂.1 := by
      by_contra hlt
      have hlt' : j₂.1 < k := by omega
      have heq := ih j₂.1 hlt' j₂.2
      have hgl := hg (show (⟨j₂.1, j₂.2⟩ : Fin m) < ⟨k, hk⟩ from hlt')
      rw [← heq, hj₂] at hgl
      exact lt_irrefl _ hgl
    have hle1 : g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ :=
      hj₁ ▸ hg.monotone (show (⟨k, hk⟩ : Fin m) ≤ j₁ from hk_le_j₁)
    have hle2 : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ :=
      hj₂ ▸ hf.monotone (show (⟨k, hk⟩ : Fin m) ≤ j₂ from hk_le_j₂)
    exact le_antisymm hle2 hle1

private theorem chain_rootVerts_eq {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ}
    {leaf : Finset.Icc 1 n ↪ V} (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} {L : List {v : V // h.IsTreeVert v}}
    (hchain : L.IsChain h.removedReticulationTree.Adj)
    (hhead : L.head? = some h.treeRoot) (hlast : L.getLast? = some v) :
    h.rootVerts v = L := by
  let eqv := arrowWalkEquiv h.removedReticulationTree h.treeRoot v
  let q := eqv.symm ⟨L, hchain, hhead, hlast⟩
  have heq : h.rootWalk v = q := ((h.uniqueArrowWalkFromTreeRoot v).uniq q).symm
  change (h.rootWalk v).vertices = L
  rw [heq, ← arrowWalkEquiv_apply_coe (p := q)]
  exact congrArg Subtype.val (eqv.apply_symm_apply _)

private theorem flatMap_slice_of_mono {α : Type*} (w : List α) (p : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcp : c p = w.length) (hmono : Monotone c) :
    ((List.finRange p).flatMap fun r ↦ (w.drop (c r.1)).take (c (r.1 + 1) - c r.1)) = w := by
  suffices h : ∀ q ≤ p,
      ((List.finRange q).flatMap fun r : Fin q ↦
        (w.drop (c r.1)).take (c (r.1 + 1) - c r.1)) = w.take (c q) by
    have h0 := h p le_rfl
    rwa [hcp, List.take_length] at h0
  intro q hqp
  induction q with
  | zero => simp [hc0]
  | succ q ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    change ((List.finRange q).flatMap fun r : Fin q ↦
      (w.drop (c r.1)).take (c (r.1 + 1) - c r.1)) ++
      (w.drop (c q)).take (c (q + 1) - c q) = w.take (c (q + 1))
    rw [ih (by omega)]
    have hle1 : c q ≤ c (q + 1) := hmono (Nat.le_succ q)
    have hle2 : c (q + 1) ≤ w.length := hcp ▸ hmono hqp
    have htake_eq : w.take (c q) = (w.take (c (q + 1))).take (c q) := by
      rw [List.take_take, Nat.min_eq_left hle1]
    have hslice_eq : (w.drop (c q)).take (c (q + 1) - c q) =
        (w.take (c (q + 1))).drop (c q) := by
      rw [List.drop_take]
    rw [htake_eq, hslice_eq, List.take_append_drop]

end Helpers

section RightInverseProof

variable {n k : ℕ} (hk : k < n) (w₀ : CWord (n - 1) 0)
  (A : {A : Finset (Fin (n - 1)) // A.card = k}) (τ : KTuple n k)

private abbrev hRec :=
  isOneComponentTreeChildDAG_reconstructedDAG hk w₀ A τ

private theorem isTreeVert_root_reconstructed :
    (hRec hk w₀ A τ).IsTreeVert (.root : ReconstructedVert n k) :=
  (hRec hk w₀ A τ).isTreeVert_of_isRootNode (isRootNode_reconstructedDAG_root hk w₀ A τ)

private theorem isTreeVert_binary_reconstructed (j : Fin (n - 1 - k)) :
    (hRec hk w₀ A τ).IsTreeVert (.binary j) :=
  (hRec hk w₀ A τ).isTreeVert_of_isTreeNode (isTreeNode_reconstructedDAG_binary hk w₀ A τ j)

private theorem isTreeVert_unary_reconstructed (i : Fin k) (occ : Bool) :
    (hRec hk w₀ A τ).IsTreeVert (.unary i occ) :=
  (hRec hk w₀ A τ).isTreeVert_of_isTreeNode (isTreeNode_reconstructedDAG_unary hk w₀ A τ i occ)

private theorem isTreeVert_posVert {idx : ℕ} (hidx : idx < w₀.1.length) :
    (hRec hk w₀ A τ).IsTreeVert (posVert w₀ A idx hidx) := by
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first_occ w₀ A hidx hc hf]
      exact isTreeVert_unary_reconstructed hk w₀ A τ _ false
    · rw [posVert_of_mem_second_occ w₀ A hidx hc hf]
      exact isTreeVert_unary_reconstructed hk w₀ A τ _ true
  · rw [posVert_of_not_mem_set w₀ A hidx hc]
    exact isTreeVert_binary_reconstructed hk w₀ A τ _

private theorem isTreeVert_treeLeafAt (r : Fin (n - k)) :
    (hRec hk w₀ A τ).IsTreeVert (.leaf (treeLeafAt hk τ r)) := by
  rw [(hRec hk w₀ A τ).isTreeVert_iff]
  refine ⟨fun hret ↦ ?_, fun ⟨u, hu_ret, hadj⟩ ↦ ?_⟩
  · have hleaf := isLeafNode_reconstructedDAG_leaf hk w₀ A τ (treeLeafAt hk τ r)
    have := hleaf.1; have := hret.1; omega
  · rw [reconstructedDAG_adj_leaf_iff] at hadj
    rcases hadj with ⟨i, hi, rfl⟩ | ⟨s, _, hu_eq⟩
    · have hmem := treeLeafAt_mem_treeLeaves hk τ r
      rw [KTuple.treeLeaves_def, Finset.mem_sdiff] at hmem
      exact hmem.2 (KTuple.mem_retLeaves.mpr ⟨i, hi⟩)
    · rw [hu_eq] at hu_ret
      by_cases h0 : s.1 = 0 ∧ rCut w₀ A 1 = 0
      · rw [dite_eq_left h0] at hu_ret
        have := (isRootNode_reconstructedDAG_root hk w₀ A τ).1; have := hu_ret.1; omega
      · rw [dite_eq_right h0] at hu_ret
        have hpos_v : (hRec hk w₀ A τ).IsTreeVert
            (posVert w₀ A (rCut w₀ A (s.1 + 1) - 1) (rCut_succ_sub_one_lt_length w₀ A hk h0)) :=
          isTreeVert_posVert hk w₀ A τ _
        exact hpos_v.1 hu_ret

private theorem retLeafFinset_reconstructed :
    (hRec hk w₀ A τ).retLeafFinset = τ.retLeaves := by
  ext x
  rw [(hRec hk w₀ A τ).mem_retLeafFinset_iff, KTuple.mem_retLeaves]
  simp only [reconstructedLeafEmb_apply, reconstructedDAG_adj_leaf_iff]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨.ret i, isReticulationNode_reconstructedDAG_ret hk w₀ A τ i,
    Or.inl ⟨i, hi, rfl⟩⟩⟩
  rintro ⟨u, hu_ret, ⟨i, hi, rfl⟩ | ⟨r, rfl, _⟩⟩
  · exact ⟨i, hi⟩
  · exfalso
    have htree := isTreeVert_treeLeafAt hk w₀ A τ r
    rw [(hRec hk w₀ A τ).isTreeVert_iff] at htree
    exact htree.2 ⟨u, hu_ret, by
      rw [reconstructedDAG_adj_leaf_iff]
      exact Or.inr ⟨r, rfl, ‹_›⟩⟩

private theorem treeLeafFinset_reconstructed :
    (hRec hk w₀ A τ).treeLeafFinset = τ.treeLeaves := by
  rw [(hRec hk w₀ A τ).treeLeafFinset_def, KTuple.treeLeaves_def,
    retLeafFinset_reconstructed hk w₀ A τ]

private theorem sortedTreeLeaf_reconstructed (r : Fin (n - k)) :
    ((hRec hk w₀ A τ).sortedTreeLeaf r).1 = treeLeafAt hk τ r := by
  let f : Fin (n - k) → Finset.Icc 1 n := fun s ↦ ((hRec hk w₀ A τ).sortedTreeLeaf s).1
  let g : Fin (n - k) → Finset.Icc 1 n := treeLeafAt hk τ
  have hf : StrictMono f := fun _ _ h ↦ (hRec hk w₀ A τ).sortedTreeLeaf_strictMono h
  have hg : StrictMono g := treeLeafAt_strictMono hk τ
  have himg : ∀ x, (∃ s, f s = x) ↔ (∃ s, g s = x) := by
    intro x
    dsimp only [f, g]
    constructor
    · rintro ⟨s, rfl⟩
      have hmem : ((hRec hk w₀ A τ).sortedTreeLeaf s).1 ∈ τ.treeLeaves :=
        treeLeafFinset_reconstructed hk w₀ A τ ▸ ((hRec hk w₀ A τ).sortedTreeLeaf s).2
      obtain ⟨r', hr', _⟩ := existsUnique_treeLeafAt_eq hk τ hmem
      exact ⟨r', hr'⟩
    · rintro ⟨s, rfl⟩
      have hmem : treeLeafAt hk τ s ∈ (hRec hk w₀ A τ).treeLeafFinset :=
        treeLeafFinset_reconstructed hk w₀ A τ ▸ treeLeafAt_mem_treeLeaves hk τ s
      obtain ⟨s', hs'⟩ := (hRec hk w₀ A τ).sortedTreeLeaf_surjective ⟨_, hmem⟩
      exact ⟨s', congrArg Subtype.val hs'⟩
  exact congrFun (strictMono_fin_eq_of_image_eq hf hg himg) r

private theorem treeLeafVert_reconstructed (r : Fin (n - k)) :
    (hRec hk w₀ A τ).treeLeafVert r =
      ⟨.leaf (treeLeafAt hk τ r), isTreeVert_treeLeafAt hk w₀ A τ r⟩ := by
  apply Subtype.ext
  change reconstructedLeafEmb n k ((hRec hk w₀ A τ).sortedTreeLeaf r).1 = .leaf (treeLeafAt hk τ r)
  rw [reconstructedLeafEmb_apply, sortedTreeLeaf_reconstructed hk w₀ A τ r]

private noncomputable def sliceVerts (r : Fin (n - k)) :
    List {v : ReconstructedVert n k // (hRec hk w₀ A τ).IsTreeVert v} :=
  (List.finRange (rCut w₀ A (r.1 + 1) - rCut w₀ A r.1)).map
    fun (t : Fin (rCut w₀ A (r.1 + 1) - rCut w₀ A r.1)) ↦
      have hidx : rCut w₀ A r.1 + t.1 < w₀.1.length := by
        have hle : rCut w₀ A (r.1 + 1) ≤ w₀.1.length :=
          rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)
        omega
      ⟨posVert w₀ A (rCut w₀ A r.1 + t.1) hidx, isTreeVert_posVert hk w₀ A τ hidx⟩

private theorem length_sliceVerts (r : Fin (n - k)) :
    (sliceVerts hk w₀ A τ r).length = rCut w₀ A (r.1 + 1) - rCut w₀ A r.1 := by
  simp [sliceVerts]

private theorem getElem_sliceVerts (r : Fin (n - k)) {t : ℕ}
    (ht : t < rCut w₀ A (r.1 + 1) - rCut w₀ A r.1) :
    (sliceVerts hk w₀ A τ r)[t]'(by rw [length_sliceVerts]; exact ht) =
      ⟨posVert w₀ A (rCut w₀ A r.1 + t) (by
          have hle : rCut w₀ A (r.1 + 1) ≤ w₀.1.length :=
            rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)
          omega),
        isTreeVert_posVert hk w₀ A τ _⟩ := by
  simp [sliceVerts]

private theorem mem_sliceVerts_iff (r : Fin (n - k))
    (v : {v : ReconstructedVert n k // (hRec hk w₀ A τ).IsTreeVert v}) :
    v ∈ sliceVerts hk w₀ A τ r ↔
      ∃ (idx : ℕ), rCut w₀ A r.1 ≤ idx ∧ ∃ (h2 : idx < rCut w₀ A (r.1 + 1)),
        have hidx : idx < w₀.1.length :=
          h2.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega))
        v.1 = posVert w₀ A idx hidx := by
  simp only [sliceVerts, List.mem_map, List.mem_finRange, true_and, Subtype.ext_iff]
  constructor
  · rintro ⟨t, hv⟩
    refine ⟨rCut w₀ A r.1 + t.1, Nat.le_add_right _ _, by omega, hv.symm⟩
  · rintro ⟨idx, _, h2, hv⟩
    refine ⟨⟨idx - rCut w₀ A r.1, by omega⟩, ?_⟩
    have heq : rCut w₀ A r.1 + (idx - rCut w₀ A r.1) = idx := by omega
    convert hv.symm using 2

private theorem isChain_sliceVerts_append_leaf (r : Fin (n - k)) :
    (sliceVerts hk w₀ A τ r ++ [(hRec hk w₀ A τ).treeLeafVert r]).IsChain
      (hRec hk w₀ A τ).removedReticulationTree.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi_len : i + 1 < (sliceVerts hk w₀ A τ r ++ [(hRec hk w₀ A τ).treeLeafVert r]).length := hi
  rw [List.length_append, List.length_singleton, length_sliceVerts] at hi
  by_cases hi1 : i + 1 < rCut w₀ A (r.1 + 1) - rCut w₀ A r.1
  · rw [List.getElem_append_left (by rw [length_sliceVerts]; omega),
      List.getElem_append_left (by rw [length_sliceVerts]; exact hi1),
      getElem_sliceVerts hk w₀ A τ r (by omega), getElem_sliceVerts hk w₀ A τ r hi1,
      (hRec hk w₀ A τ).removedReticulationTree_adj]
    refine Or.inl ⟨r, rCut w₀ A r.1 + i, Nat.le_add_right _ _, by omega, rfl, ?_⟩
    congr 1
  · have hi_eq : i = rCut w₀ A (r.1 + 1) - rCut w₀ A r.1 - 1 := by omega
    have hpos : 0 < rCut w₀ A (r.1 + 1) := by omega
    have hleft : (sliceVerts hk w₀ A τ r ++ [(hRec hk w₀ A τ).treeLeafVert r])[i]'(by omega) =
        (sliceVerts hk w₀ A τ r)[i]'(by rw [length_sliceVerts]; omega) :=
      List.getElem_append_left (by rw [length_sliceVerts]; omega)
    have hright : (sliceVerts hk w₀ A τ r ++ [(hRec hk w₀ A τ).treeLeafVert r])[i + 1]'hi_len =
        (hRec hk w₀ A τ).treeLeafVert r := by
      rw [List.getElem_append_right (by rw [length_sliceVerts]; omega)]
      simp
    rw [hleft, hright, getElem_sliceVerts hk w₀ A τ r (by omega),
      treeLeafVert_reconstructed hk w₀ A τ r, (hRec hk w₀ A τ).removedReticulationTree_adj]
    have hidx_eq : rCut w₀ A r.1 + i = rCut w₀ A (r.1 + 1) - 1 := by omega
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hpos, ?_, rfl⟩)))
    simp only [hidx_eq]

private theorem fullInternalPath_zero_reconstructed :
    (hRec hk w₀ A τ).fullInternalPath ⟨0, by omega⟩ = sliceVerts hk w₀ A τ ⟨0, by omega⟩ := by
  let r0 : Fin (n - k) := ⟨0, by omega⟩
  have hroot_eq : (hRec hk w₀ A τ).treeRoot = ⟨.root, isTreeVert_root_reconstructed hk w₀ A τ⟩ := by
    apply Subtype.ext
    rw [(hRec hk w₀ A τ).treeRoot_coe]
    exact ((hRec hk w₀ A τ).1.eq_root_of_isRootNode
      (isRootNode_reconstructedDAG_root hk w₀ A τ)).symm
  have hrv : (hRec hk w₀ A τ).rootVerts ((hRec hk w₀ A τ).treeLeafVert r0) =
      (hRec hk w₀ A τ).treeRoot ::
        (sliceVerts hk w₀ A τ r0 ++ [(hRec hk w₀ A τ).treeLeafVert r0]) := by
    refine chain_rootVerts_eq (hRec hk w₀ A τ) ?_ rfl ?_
    · rw [List.isChain_cons]
      refine ⟨fun x hx ↦ ?_, isChain_sliceVerts_append_leaf hk w₀ A τ r0⟩
      rw [hroot_eq, (hRec hk w₀ A τ).removedReticulationTree_adj]
      by_cases h0 : 0 < rCut w₀ A 1
      · have hhead : (sliceVerts hk w₀ A τ r0 ++
            [(hRec hk w₀ A τ).treeLeafVert r0]).head? =
            some ⟨posVert w₀ A 0 (h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega))),
              isTreeVert_posVert hk w₀ A τ _⟩ := by
          have hsl : (sliceVerts hk w₀ A τ r0).head? =
              some ⟨posVert w₀ A 0 (h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega))),
                isTreeVert_posVert hk w₀ A τ _⟩ := by
            have hsl_ne : sliceVerts hk w₀ A τ r0 ≠ [] := by
              rw [← List.length_pos_iff, length_sliceVerts]; simp [r0, rCut_zero, h0]
            have h0_el := getElem_sliceVerts hk w₀ A τ r0
              (show 0 < rCut w₀ A (r0.1 + 1) - rCut w₀ A r0.1 by simp [r0, rCut_zero, h0])
            simp only [r0, rCut_zero, Nat.zero_add] at h0_el
            conv_lhs => rw [← List.cons_head_tail hsl_ne]
            rw [List.head?_cons, List.head_eq_getElem, h0_el]
          rw [List.head?_append_of_ne_nil _ (by intro hn; simp [hn] at hsl), hsl]
        rw [hx] at hhead
        obtain rfl := Option.some.inj hhead
        exact (reconstructedDAG_adj_root_out_iff hk w₀ A τ _).mpr (by rw [dite_eq_left h0])
      · have hsl0 : sliceVerts hk w₀ A τ r0 = [] := by
          simp [sliceVerts, r0, rCut_zero, show rCut w₀ A 1 = 0 by omega]
        rw [hsl0, List.nil_append, List.head?_singleton] at hx
        obtain rfl := Option.some.inj hx
        rw [treeLeafVert_reconstructed]
        exact (reconstructedDAG_adj_root_out_iff hk w₀ A τ _).mpr (by rw [dite_eq_right h0])
    · rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton]
  have hrv2 := (hRec hk w₀ A τ).rootVerts_treeLeafVert_eq_fullInternalPath r0
  rw [hrv2, List.cons.injEq] at hrv
  exact List.append_cancel_right hrv.2

private theorem sliceVerts_pos_eq_cons {r : Fin (n - k)} (hr : 0 < r.1) :
    sliceVerts hk w₀ A τ r =
      ⟨.binary ⟨r.1 - 1, by omega⟩, isTreeVert_binary_reconstructed hk w₀ A τ _⟩ ::
        (sliceVerts hk w₀ A τ r).tail := by
  have hlt := rCut_lt_succ w₀ A hr (by omega)
  have hne : sliceVerts hk w₀ A τ r ≠ [] := by
    rw [← List.length_pos_iff, length_sliceVerts]; omega
  obtain ⟨hidx, hpv⟩ := posVert_rCut_eq_binary hk w₀ A hr
  have h0 : (sliceVerts hk w₀ A τ r)[0]'(List.length_pos_iff.mpr hne) =
      ⟨.binary ⟨r.1 - 1, by omega⟩, isTreeVert_binary_reconstructed hk w₀ A τ _⟩ := by
    rw [getElem_sliceVerts hk w₀ A τ r (by omega)]
    apply Subtype.ext
    dsimp only
    have hadd : rCut w₀ A r.1 + 0 = rCut w₀ A r.1 := Nat.add_zero _
    simp only [hadd]
    exact hpv
  conv_lhs => rw [← List.cons_head_tail hne]
  congr 1
  rw [List.head_eq_getElem, h0]

private theorem fullInternalPath_pos_reconstructed {r : Fin (n - k)} (hr : 0 < r.1) :
    let b : {v : ReconstructedVert n k // (hRec hk w₀ A τ).IsTreeVert v} :=
      ⟨.binary ⟨r.1 - 1, by omega⟩, isTreeVert_binary_reconstructed hk w₀ A τ _⟩
    (hRec hk w₀ A τ).fullInternalPath r =
      (((hRec hk w₀ A τ).rootVerts b).tail).dropLast ++ sliceVerts hk w₀ A τ r := by
  intro b
  have hlast_b : ((hRec hk w₀ A τ).rootVerts b).getLast? = some b :=
    (hRec hk w₀ A τ).rootVerts_getLast? b
  have hne_b : (hRec hk w₀ A τ).rootVerts b ≠ [] := by intro hn; simp [hn] at hlast_b
  have hconcat_b :
      (hRec hk w₀ A τ).rootVerts b = ((hRec hk w₀ A τ).rootVerts b).dropLast ++ [b] := by
    have hgl : ((hRec hk w₀ A τ).rootVerts b).getLast hne_b = b :=
      (List.getLast_eq_iff_getLast?_eq_some hne_b).mpr hlast_b
    have hd := List.dropLast_append_getLast hne_b
    rw [hgl] at hd
    exact hd.symm
  have hsl_cons := sliceVerts_pos_eq_cons hk w₀ A τ hr
  have hrv : (hRec hk w₀ A τ).rootVerts ((hRec hk w₀ A τ).treeLeafVert r) =
      ((hRec hk w₀ A τ).rootVerts b).dropLast ++
        (sliceVerts hk w₀ A τ r ++ [(hRec hk w₀ A τ).treeLeafVert r]) := by
    refine chain_rootVerts_eq (hRec hk w₀ A τ) ?_ ?_ ?_
    · have hch1 : (((hRec hk w₀ A τ).rootVerts b).dropLast ++ [b]).IsChain
          (hRec hk w₀ A τ).removedReticulationTree.Adj := by
        rw [← hconcat_b]; exact (hRec hk w₀ A τ).isChain_rootVerts b
      have hch2 :
          (b :: ((sliceVerts hk w₀ A τ r).tail ++ [(hRec hk w₀ A τ).treeLeafVert r])).IsChain
            (hRec hk w₀ A τ).removedReticulationTree.Adj := by
        rw [← List.cons_append, ← hsl_cons]
        exact isChain_sliceVerts_append_leaf hk w₀ A τ r
      have hch := hch1.append_overlap hch2 (List.cons_ne_nil b [])
      rw [List.append_assoc, List.singleton_append] at hch
      change List.IsChain (hRec hk w₀ A τ).removedReticulationTree.Adj
        (((hRec hk w₀ A τ).rootVerts b).dropLast ++
          ((⟨.binary ⟨r.1 - 1, by omega⟩, isTreeVert_binary_reconstructed hk w₀ A τ _⟩ ::
            (sliceVerts hk w₀ A τ r).tail) ++ [(hRec hk w₀ A τ).treeLeafVert r])) at hch
      rwa [← hsl_cons] at hch
    · have hhead_b := (hRec hk w₀ A τ).rootVerts_head? b
      rcases hrb : (hRec hk w₀ A τ).rootVerts b with _ | ⟨x, xs⟩
      · simp [hrb] at hhead_b
      · rw [hrb, List.head?_cons, Option.some.injEq] at hhead_b; subst hhead_b
        rcases xs with _ | ⟨y, ys⟩
        · rw [hrb, List.getLast?_singleton, Option.some.injEq] at hlast_b
          have hval : (hRec hk w₀ A τ).treeRoot.1 = b.1 := congrArg Subtype.val hlast_b
          rw [(hRec hk w₀ A τ).treeRoot_coe,
            ← (hRec hk w₀ A τ).1.eq_root_of_isRootNode (isRootNode_reconstructedDAG_root hk w₀ A τ)]
            at hval
          cases hval
        · simp
    · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  have hne_root_b : (hRec hk w₀ A τ).treeRoot ≠ b := by
    intro heq
    have hval : (hRec hk w₀ A τ).treeRoot.1 = b.1 := congrArg Subtype.val heq
    rw [(hRec hk w₀ A τ).treeRoot_coe,
      ← (hRec hk w₀ A τ).1.eq_root_of_isRootNode (isRootNode_reconstructedDAG_root hk w₀ A τ)]
      at hval
    cases hval
  have hrb_cons : (hRec hk w₀ A τ).rootVerts b =
      (hRec hk w₀ A τ).treeRoot :: (((hRec hk w₀ A τ).rootVerts b).tail) :=
    List.eq_cons_of_mem_head? ((hRec hk w₀ A τ).rootVerts_head? b)
  have htail_ne : ((hRec hk w₀ A τ).rootVerts b).tail ≠ [] := by
    intro hnil
    rw [hrb_cons, hnil, List.getLast?_singleton, Option.some.injEq] at hlast_b
    exact hne_root_b hlast_b
  have hdrop : ((hRec hk w₀ A τ).rootVerts b).dropLast =
      (hRec hk w₀ A τ).treeRoot :: (((hRec hk w₀ A τ).rootVerts b).tail).dropLast := by
    conv_lhs => rw [hrb_cons, List.dropLast_cons_of_ne_nil htail_ne]
  rw [hdrop, (hRec hk w₀ A τ).rootVerts_treeLeafVert_eq_fullInternalPath r] at hrv
  simp only [← List.cons_append, ← List.append_assoc] at hrv
  exact List.append_cancel_right (List.cons.inj hrv).2

private theorem posVert_ne_of_lt_rCut_lt {n k : ℕ}
    (w₀ : CWord (n - 1) 0) (A : {A : Finset (Fin (n - 1)) // A.card = k})
    {r : Fin (n - k)} {idx₁ idx₂ : ℕ}
    (hidx₁ : idx₁ < w₀.1.length) (hidx₂ : idx₂ < w₀.1.length)
    (hlt1 : idx₁ < rCut w₀ A r.1) (hlt2 : rCut w₀ A r.1 < idx₂)
    (hlt3 : idx₂ < rCut w₀ A (r.1 + 1)) :
    posVert w₀ A idx₁ hidx₁ ≠ posVert w₀ A idx₂ hidx₂ := by
  intro heq
  by_cases hc₂ : w₀.1[idx₂]'hidx₂ ∈ A.1
  · have hget_u : w₀.1[idx₂]'hidx₂ = unaryLetter A (unaryIndex A hc₂) :=
      (unaryLetter_unaryIndex A hc₂).symm
    by_cases hf₂ : idx₂ = firstOccIdx w₀.1 (w₀.1[idx₂]'hidx₂)
    · rw [posVert_of_mem_first_occ w₀ A hidx₂ hc₂ hf₂] at heq
      have hidx₁_eq := (posVert_eq_unary_iff w₀ A _ false idx₁ hidx₁).mp heq
      simp only [Bool.false_eq_true, ↓reduceIte, ← hget_u] at hidx₁_eq
      omega
    · rw [posVert_of_mem_second_occ w₀ A hidx₂ hc₂ hf₂] at heq
      have hidx₁_eq := (posVert_eq_unary_iff w₀ A _ true idx₁ hidx₁).mp heq
      simp only [↓reduceIte, ← hget_u] at hidx₁_eq
      have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two
        ((isCWord_zero_iff.mp w₀.2).1 _) hidx₂ rfl
      have hs₂ : idx₂ = secondOccIdx w₀.1 (w₀.1[idx₂]'hidx₂) := hor.resolve_left hf₂
      omega
  · rw [posVert_of_not_mem_set w₀ A hidx₂ hc₂] at heq
    let j := binaryIndex A hc₂
    have hor := (posVert_eq_binary_iff w₀ A j idx₁ hidx₁).mp heq
    have hnot2 : idx₂ ≠ secondOccIdx w₀.1 (binaryLetter A j) := by
      intro hsec
      have hj2 := j.2
      have hj1 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1 - k)) = j := Fin.ext (by simp)
      have hcut_j : rCut w₀ A (j.1 + 1) = idx₂ := by
        rw [rCut_of_pos w₀ A (by omega) (by omega)]
        simp only [hj1, hsec]
      by_cases hrj : j.1 + 1 ≤ r.1
      · have := rCut_mono w₀ A hrj; omega
      · have := rCut_mono w₀ A (show r.1 + 1 ≤ j.1 + 1 by omega); omega
    have hidx₂_first : idx₂ = firstOccIdx w₀.1 (binaryLetter A j) := by
      have hor₂ := (posVert_eq_binary_iff w₀ A j idx₂ hidx₂).mp
        (posVert_of_not_mem_set w₀ A hidx₂ hc₂)
      exact hor₂.resolve_right hnot2
    have hlt12 : firstOccIdx w₀.1 (binaryLetter A j) < secondOccIdx w₀.1 (binaryLetter A j) :=
      firstOccIdx_lt_secondOccIdx
    rcases hor with h1 | h2 <;> omega

private theorem indexedPath_reconstructed_eq_sliceVerts :
    ∀ (r : Fin (n - k)), (hRec hk w₀ A τ).indexedPath r = sliceVerts hk w₀ A τ r := by
  intro r
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.1 = m := ⟨r.1, rfl⟩
  induction m using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    subst hm
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · rw [(hRec hk w₀ A τ).indexedPath_of_eq_zero hr0]
      have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_eq]
      exact fullInternalPath_zero_reconstructed hk w₀ A τ
    · classical
      set b : {v : ReconstructedVert n k // (hRec hk w₀ A τ).IsTreeVert v} :=
        ⟨.binary ⟨r.1 - 1, by omega⟩, isTreeVert_binary_reconstructed hk w₀ A τ _⟩
      have hb_cov : b ∈ (hRec hk w₀ A τ).coveredBefore r := by
        let a₁ := firstOccIdx w₀.1 (binaryLetter A ⟨r.1 - 1, by omega⟩)
        have ha₁ : a₁ < w₀.1.length := firstOccIdx_binary_lt w₀ A ⟨r.1 - 1, by omega⟩
        obtain ⟨r₀, ⟨hr₀_1, hr₀_2⟩, _⟩ := existsUnique_slice hk w₀ A ha₁
        have hr₀_lt : r₀ < r := by
          rw [Fin.lt_def]
          by_contra hnot
          have hcut_r : rCut w₀ A r.1 = secondOccIdx w₀.1 (binaryLetter A ⟨r.1 - 1, by omega⟩) :=
            rCut_of_pos w₀ A hrpos (by omega)
          have hlt12 : a₁ < secondOccIdx w₀.1 (binaryLetter A ⟨r.1 - 1, by omega⟩) :=
            firstOccIdx_lt_secondOccIdx
          have hle := rCut_mono w₀ A (show r.1 ≤ r₀.1 by omega)
          omega
        have hb_mem_sl : b ∈ sliceVerts hk w₀ A τ r₀ := by
          rw [mem_sliceVerts_iff]
          refine ⟨a₁, hr₀_1, hr₀_2, ?_⟩
          exact ((posVert_eq_binary_iff w₀ A ⟨r.1 - 1, by omega⟩ a₁ ha₁).mpr (Or.inl rfl)).symm
        have hb_mem_idx : b ∈ (hRec hk w₀ A τ).indexedPath r₀ := by
          rwa [ih r₀.1 (Fin.lt_def.mp hr₀_lt) r₀ rfl]
        exact ⟨r₀, hr₀_lt, (hRec hk w₀ A τ).mem_fullInternalPath_of_mem_indexedPath hb_mem_idx⟩
      have htail_ncov : ∀ v ∈ (sliceVerts hk w₀ A τ r).tail,
          v ∉ (hRec hk w₀ A τ).coveredBefore r := by
        intro v hv hcov
        have hv_sl : v ∈ sliceVerts hk w₀ A τ r := List.mem_of_mem_tail hv
        rw [mem_sliceVerts_iff] at hv_sl
        obtain ⟨idx₂, h1₂, h2₂, hv₂⟩ := hv_sl
        have hidx₂ : idx₂ < w₀.1.length :=
          h2₂.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega))
        have hne_cut : idx₂ ≠ rCut w₀ A r.1 := by
          intro heq
          obtain ⟨hcut_lt, hpv_cut⟩ := posVert_rCut_eq_binary hk w₀ A hrpos
          have hv_b : v = b := by
            apply Subtype.ext
            rw [hv₂]
            have heq' : rCut w₀ A r.1 = idx₂ := heq.symm
            generalize rCut w₀ A r.1 = m at hcut_lt hpv_cut heq'
            subst heq'; exact hpv_cut
          have hnd : (sliceVerts hk w₀ A τ r).Nodup := by
            have hnd_full := (hRec hk w₀ A τ).fullInternalPath_nodup r
            rw [fullInternalPath_pos_reconstructed hk w₀ A τ hrpos, List.nodup_append] at hnd_full
            exact hnd_full.2.1
          rw [sliceVerts_pos_eq_cons hk w₀ A τ hrpos, List.nodup_cons] at hnd
          have hb_mem_tail : b ∈ (sliceVerts hk w₀ A τ r).tail := hv_b ▸ hv
          exact hnd.1 hb_mem_tail
        obtain ⟨j₀, hj₀_lt, hv_full⟩ := hcov
        obtain ⟨l, hlj₀, hv_new⟩ :=
          ((hRec hk w₀ A τ).mem_fullInternalPath_iff_exists_le_newInternalPath j₀ v).mp
            ⟨j₀, le_rfl, hv_full⟩
        have hlr : l < r := lt_of_le_of_lt hlj₀ hj₀_lt
        have hv_idx_l : v ∈ (hRec hk w₀ A τ).indexedPath l :=
          (hRec hk w₀ A τ).mem_indexedPath_of_mem_newInternalPath hv_new
        rw [ih l.1 (Fin.lt_def.mp hlr) l rfl, mem_sliceVerts_iff] at hv_idx_l
        obtain ⟨idx₁, _, h2₁, hv₁⟩ := hv_idx_l
        have hidx₁ : idx₁ < w₀.1.length :=
          h2₁.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show l.1 + 1 ≤ n - k by omega))
        have hlt1 : idx₁ < rCut w₀ A r.1 :=
          lt_of_lt_of_le h2₁ (rCut_mono w₀ A (show l.1 + 1 ≤ r.1 by omega))
        exact posVert_ne_of_lt_rCut_lt w₀ A (r := r) hidx₁ hidx₂ hlt1 (by omega) h2₂
          (hv₁.symm.trans hv₂)
      have hfull : (hRec hk w₀ A τ).fullInternalPath r =
          (((hRec hk w₀ A τ).rootVerts b).tail).dropLast ++
            (b :: (sliceVerts hk w₀ A τ r).tail) := by
        have h0 := fullInternalPath_pos_reconstructed hk w₀ A τ hrpos
        dsimp only at h0
        rw [sliceVerts_pos_eq_cons hk w₀ A τ hrpos] at h0
        exact h0
      have h_all_cov : ∀ x ∈ (((hRec hk w₀ A τ).rootVerts b).tail).dropLast,
          x ∈ (hRec hk w₀ A τ).coveredBefore r := by
        intro x hx
        have hx_idx : ((((hRec hk w₀ A τ).rootVerts b).tail).dropLast).idxOf x <
            ((((hRec hk w₀ A τ).rootVerts b).tail).dropLast).length :=
          List.idxOf_lt_length_iff.mpr hx
        have hlen_full : (((hRec hk w₀ A τ).rootVerts b).tail).dropLast.length <
            ((hRec hk w₀ A τ).fullInternalPath r).length := by
          rw [hfull, List.length_append, List.length_cons]; omega
        have hfull_x : ((hRec hk w₀ A τ).fullInternalPath r)[
            ((((hRec hk w₀ A τ).rootVerts b).tail).dropLast).idxOf x]'(lt_trans hx_idx hlen_full) =
            x := by
          simp only [hfull, List.getElem_append_left hx_idx, List.getElem_idxOf]
        have hfull_b : ((hRec hk w₀ A τ).fullInternalPath r)[
            ((((hRec hk w₀ A τ).rootVerts b).tail).dropLast).length]'hlen_full = b := by
          simp only [hfull, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        have hb_at : ((hRec hk w₀ A τ).fullInternalPath r)[
            (((hRec hk w₀ A τ).rootVerts b).tail).dropLast.length]'hlen_full ∈
            (hRec hk w₀ A τ).coveredBefore r := by
          rwa [hfull_b]
        have hcov_step := (hRec hk w₀ A τ).mem_coveredBefore_of_lt_idx hx_idx hlen_full hb_at
        rwa [hfull_x] at hcov_step
      have hfilt_not : ((hRec hk w₀ A τ).fullInternalPath r).filter
          (fun v ↦ v ∉ (hRec hk w₀ A τ).coveredBefore r) =
          (sliceVerts hk w₀ A τ r).tail := by
        rw [hfull, List.filter_append, List.filter_cons_of_neg (by simp [hb_cov])]
        have hf1 : ((((hRec hk w₀ A τ).rootVerts b).tail).dropLast).filter
            (fun v ↦ v ∉ (hRec hk w₀ A τ).coveredBefore r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; simp [h_all_cov x hx]
        have hf2 : (sliceVerts hk w₀ A τ r).tail.filter
            (fun v ↦ v ∉ (hRec hk w₀ A τ).coveredBefore r) =
            (sliceVerts hk w₀ A τ r).tail := by
          rw [List.filter_eq_self]
          intro x hx; simp [htail_ncov x hx]
        rw [hf1, hf2, List.nil_append]
      have hjunc_eq : (hRec hk w₀ A τ).junction r hrpos = b := by
        have hfilt_cov : ((hRec hk w₀ A τ).fullInternalPath r).filter
            (fun v ↦ v ∈ (hRec hk w₀ A τ).coveredBefore r) =
            (((hRec hk w₀ A τ).rootVerts b).tail).dropLast ++ [b] := by
          rw [hfull, List.filter_append, List.filter_cons_of_pos (by simp [hb_cov])]
          have hf1 : ((((hRec hk w₀ A τ).rootVerts b).tail).dropLast).filter
              (fun v ↦ v ∈ (hRec hk w₀ A τ).coveredBefore r) =
              (((hRec hk w₀ A τ).rootVerts b).tail).dropLast := by
            rw [List.filter_eq_self]
            intro x hx; simp [h_all_cov x hx]
          have hf2 : (sliceVerts hk w₀ A τ r).tail.filter
              (fun v ↦ v ∈ (hRec hk w₀ A τ).coveredBefore r) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; simp [htail_ncov x hx]
          rw [hf1, hf2]
        change (((hRec hk w₀ A τ).fullInternalPath r).filter
          (fun v ↦ v ∈ (hRec hk w₀ A τ).coveredBefore r)).getLast _ = b
        simp_rw [hfilt_cov]
        exact List.getLast_append_singleton _
      rw [(hRec hk w₀ A τ).indexedPath_eq_cons_newInternalPath hrpos]
      have hnew_eq : (hRec hk w₀ A τ).newInternalPath r =
          ((hRec hk w₀ A τ).fullInternalPath r).filter
            (fun v ↦ v ∉ (hRec hk w₀ A τ).coveredBefore r) := by
        change (if 0 < r.1 then _ else _) = _
        rw [ite_eq_left hrpos]
      rw [hnew_eq, hjunc_eq, hfilt_not, ← sliceVerts_pos_eq_cons hk w₀ A τ hrpos]

private def letterLabel (c : Fin (n - 1)) : ℕ :=
  if hc : c ∈ A.1 then
    (τ (unaryIndex A hc)).1
  else
    (treeLeafAt hk τ ⟨(binaryIndex A hc).1 + 1, by
      have := (binaryIndex A hc).2; omega⟩).1

private theorem letterLabel_injective : Function.Injective (letterLabel hk A τ) := by
  intro c₁ c₂ heq
  unfold letterLabel at heq
  by_cases hc₁ : c₁ ∈ A.1 <;> by_cases hc₂ : c₂ ∈ A.1
  · rw [dite_eq_left hc₁, dite_eq_left hc₂] at heq
    have hidx : unaryIndex A hc₁ = unaryIndex A hc₂ := τ.injective (Subtype.ext heq)
    rw [← unaryLetter_unaryIndex A hc₁, ← unaryLetter_unaryIndex A hc₂, hidx]
  · exfalso
    rw [dite_eq_left hc₁, dite_eq_right hc₂] at heq
    have hmem1 : τ (unaryIndex A hc₁) ∈ τ.retLeaves :=
      KTuple.mem_retLeaves.mpr ⟨unaryIndex A hc₁, rfl⟩
    have hmem2 := treeLeafAt_mem_treeLeaves hk τ ⟨(binaryIndex A hc₂).1 + 1, by
      have := (binaryIndex A hc₂).2; omega⟩
    rw [KTuple.treeLeaves_def, Finset.mem_sdiff, Subtype.ext heq.symm] at hmem2
    exact hmem2.2 hmem1
  · exfalso
    rw [dite_eq_right hc₁, dite_eq_left hc₂] at heq
    have hmem2 : τ (unaryIndex A hc₂) ∈ τ.retLeaves :=
      KTuple.mem_retLeaves.mpr ⟨unaryIndex A hc₂, rfl⟩
    have hmem1 := treeLeafAt_mem_treeLeaves hk τ ⟨(binaryIndex A hc₁).1 + 1, by
      have := (binaryIndex A hc₁).2; omega⟩
    rw [KTuple.treeLeaves_def, Finset.mem_sdiff, Subtype.ext heq] at hmem1
    exact hmem1.2 hmem2
  · rw [dite_eq_right hc₁, dite_eq_right hc₂] at heq
    have hr_eq := treeLeafAt_injective hk τ (Subtype.ext heq)
    have hval : (binaryIndex A hc₁).1 + 1 = (binaryIndex A hc₂).1 + 1 := congrArg Fin.val hr_eq
    have hidx : binaryIndex A hc₁ = binaryIndex A hc₂ := Fin.ext (by omega)
    rw [← binaryLetter_binaryIndex A hc₁, ← binaryLetter_binaryIndex A hc₂, hidx]

private theorem nodeLabel_posVert {idx : ℕ} (hidx : idx < w₀.1.length) :
    (hRec hk w₀ A τ).nodeLabel ⟨posVert w₀ A idx hidx, isTreeVert_posVert hk w₀ A τ hidx⟩ =
      letterLabel hk A τ (w₀.1[idx]'hidx) := by
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · let i := unaryIndex A hc
    have hp : IsReticulationParent (reconstructedDAG hk w₀ A τ) (.unary i false) :=
      ⟨.ret i, isReticulationNode_reconstructedDAG_ret hk w₀ A τ i,
        (reconstructedDAG_adj_ret_iff hk w₀ A τ i _).mpr (Or.inl rfl)⟩
    have hp_true : IsReticulationParent (reconstructedDAG hk w₀ A τ) (.unary i true) :=
      ⟨.ret i, isReticulationNode_reconstructedDAG_ret hk w₀ A τ i,
        (reconstructedDAG_adj_ret_iff hk w₀ A τ i _).mpr (Or.inr rfl)⟩
    have hlbl_false : (hRec hk w₀ A τ).retParentLabel ⟨.unary i false, hp⟩ = τ i := by
      have hrc : (hRec hk w₀ A τ).retChild ⟨.unary i false, hp⟩ =
          ⟨.ret i, isReticulationNode_reconstructedDAG_ret hk w₀ A τ i⟩ :=
        ((hRec hk w₀ A τ).retChild_eq_iff).mpr
          ((reconstructedDAG_adj_ret_iff hk w₀ A τ i _).mpr (Or.inl rfl))
      rw [(hRec hk w₀ A τ).retParentLabel_def, hrc, (hRec hk w₀ A τ).retLeaf_eq_iff,
        reconstructedLeafEmb_apply]
      exact (reconstructedDAG_adj_ret_out_iff hk w₀ A τ i _).mpr rfl
    have hlbl_true : (hRec hk w₀ A τ).retParentLabel ⟨.unary i true, hp_true⟩ = τ i := by
      have hrc : (hRec hk w₀ A τ).retChild ⟨.unary i true, hp_true⟩ =
          ⟨.ret i, isReticulationNode_reconstructedDAG_ret hk w₀ A τ i⟩ :=
        ((hRec hk w₀ A τ).retChild_eq_iff).mpr
          ((reconstructedDAG_adj_ret_iff hk w₀ A τ i _).mpr (Or.inr rfl))
      rw [(hRec hk w₀ A τ).retParentLabel_def, hrc, (hRec hk w₀ A τ).retLeaf_eq_iff,
        reconstructedLeafEmb_apply]
      exact (reconstructedDAG_adj_ret_out_iff hk w₀ A τ i _).mpr rfl
    unfold letterLabel
    rw [dite_eq_left hc]
    by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · have hpv : (⟨posVert w₀ A idx hidx, isTreeVert_posVert hk w₀ A τ hidx⟩ :
          {v : ReconstructedVert n k // (hRec hk w₀ A τ).IsTreeVert v}) =
          ⟨.unary i false, isTreeVert_unary_reconstructed hk w₀ A τ i false⟩ :=
        Subtype.ext (posVert_of_mem_first_occ w₀ A hidx hc hf)
      rw [hpv, (hRec hk w₀ A τ).nodeLabel_of_isReticulationParent hp, hlbl_false]
    · have hpv : (⟨posVert w₀ A idx hidx, isTreeVert_posVert hk w₀ A τ hidx⟩ :
          {v : ReconstructedVert n k // (hRec hk w₀ A τ).IsTreeVert v}) =
          ⟨.unary i true, isTreeVert_unary_reconstructed hk w₀ A τ i true⟩ :=
        Subtype.ext (posVert_of_mem_second_occ w₀ A hidx hc hf)
      rw [hpv, (hRec hk w₀ A τ).nodeLabel_of_isReticulationParent hp_true, hlbl_true]
  · let j := binaryIndex A hc
    have hj2 := j.2
    let r : Fin (n - k) := ⟨j.1 + 1, by omega⟩
    have hj_eq : (⟨r.1 - 1, by omega⟩ : Fin (n - 1 - k)) = j := Fin.ext (by simp [r])
    have hjunc_eq : (hRec hk w₀ A τ).junction r (by simp [r]) =
        ⟨.binary j, isTreeVert_binary_reconstructed hk w₀ A τ j⟩ := by
      have hsl := indexedPath_reconstructed_eq_sliceVerts hk w₀ A τ r
      rw [(hRec hk w₀ A τ).indexedPath_eq_cons_newInternalPath (by simp [r]),
        sliceVerts_pos_eq_cons hk w₀ A τ (by simp [r]), List.cons.injEq] at hsl
      rw [hsl.1, hj_eq]
    have hpv : (⟨posVert w₀ A idx hidx, isTreeVert_posVert hk w₀ A τ hidx⟩ :
        {v : ReconstructedVert n k // (hRec hk w₀ A τ).IsTreeVert v}) =
        ⟨.binary j, isTreeVert_binary_reconstructed hk w₀ A τ j⟩ :=
      Subtype.ext (posVert_of_not_mem_set w₀ A hidx hc)
    rw [hpv, ← hjunc_eq, (hRec hk w₀ A τ).nodeLabel_junction (by simp [r]),
      sortedTreeLeaf_reconstructed hk w₀ A τ r]
    unfold letterLabel
    rw [dite_eq_right hc]

private theorem rawPathWord_reconstructed :
    (hRec hk w₀ A τ).rawPathWord = w₀.1.map (letterLabel hk A τ) := by
  change ((List.finRange (n - k)).flatMap (hRec hk w₀ A τ).indexedPath).map
      (hRec hk w₀ A τ).nodeLabel = w₀.1.map (letterLabel hk A τ)
  rw [List.map_flatMap]
  let sliceWord : Fin (n - k) → List (Fin (n - 1)) := fun r ↦
    (w₀.1.drop (rCut w₀ A r.1)).take (rCut w₀ A (r.1 + 1) - rCut w₀ A r.1)
  have hsub : ∀ r : Fin (n - k),
      ((hRec hk w₀ A τ).indexedPath r).map (hRec hk w₀ A τ).nodeLabel =
        (sliceWord r).map (letterLabel hk A τ) := by
    intro r
    rw [indexedPath_reconstructed_eq_sliceVerts hk w₀ A τ r]
    have hlen_sw : (sliceWord r).length = rCut w₀ A (r.1 + 1) - rCut w₀ A r.1 := by
      dsimp only [sliceWord]
      rw [List.length_take, List.length_drop]
      have hle : rCut w₀ A (r.1 + 1) ≤ w₀.1.length :=
        rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)
      omega
    refine List.ext_getElem ?_ fun t ht₁ ht₂ ↦ ?_
    · rw [List.length_map, length_sliceVerts, List.length_map, hlen_sw]
    · rw [List.length_map, length_sliceVerts] at ht₁
      rw [List.getElem_map, getElem_sliceVerts hk w₀ A τ r ht₁, nodeLabel_posVert hk w₀ A τ _]
      simp only [sliceWord, List.getElem_map, List.getElem_take, List.getElem_drop]
  have hcongr : (List.finRange (n - k)).flatMap
      (fun r ↦ ((hRec hk w₀ A τ).indexedPath r).map (hRec hk w₀ A τ).nodeLabel) =
      (List.finRange (n - k)).flatMap (fun r ↦ (sliceWord r).map (letterLabel hk A τ)) := by
    congr 1; funext r; exact hsub r
  rw [hcongr, ← List.map_flatMap,
    flatMap_slice_of_mono w₀.1 (n - k) (rCut w₀ A) (rCut_zero w₀ A)
      (rCut_end hk w₀ A) (rCut_mono w₀ A)]

private theorem forwardCWord_reconstructed :
    (hRec hk w₀ A τ).forwardCWord = w₀ := by
  ext1
  change canonicalSecondOccRename (n - 1) (hRec hk w₀ A τ).rawPathWord = w₀.1
  rw [rawPathWord_reconstructed hk w₀ A τ]
  exact w₀.2.canonicalSecondOccRename_map (letterLabel_injective hk A τ)

private theorem forwardUnarySubset_reconstructed :
    (hRec hk w₀ A τ).forwardUnarySubset = A := by
  ext1; ext a
  rw [(hRec hk w₀ A τ).mem_forwardUnarySubset_iff]
  have hraw : (hRec hk w₀ A τ).rawUnaryFinset = A.1.image (letterLabel hk A τ) := by
    change (hRec hk w₀ A τ).retLeafFinset.image Subtype.val = A.1.image (letterLabel hk A τ)
    rw [retLeafFinset_reconstructed hk w₀ A τ]
    ext y
    simp only [Finset.mem_image, KTuple.mem_retLeaves]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨unaryLetter A i, unaryLetter_mem A i, ?_⟩
      unfold letterLabel
      rw [dite_eq_left (unaryLetter_mem A i), unaryIndex_unaryLetter]
    · rintro ⟨c, hc, rfl⟩
      unfold letterLabel
      rw [dite_eq_left hc]
      exact ⟨τ (unaryIndex A hc), ⟨unaryIndex A hc, rfl⟩, rfl⟩
  have hrank : ∀ c : Fin (n - 1),
      secondOccRank (hRec hk w₀ A τ).rawPathWord (letterLabel hk A τ c) = c.1 := by
    intro c
    have hc2 : 1 ≤ w₀.1.count c := by rw [(isCWord_zero_iff.mp w₀.2).1 c]; omega
    let idx := firstOccIdx w₀.1 c
    have hidx : idx < w₀.1.length := firstOccIdx_lt_length hc2
    have hget_w : w₀.1[idx]'hidx = c := getElem_firstOccIdx hc2
    have hlen_raw : idx < (hRec hk w₀ A τ).rawPathWord.length := by
      rw [rawPathWord_reconstructed hk w₀ A τ, List.length_map]; exact hidx
    have hget_raw : (hRec hk w₀ A τ).rawPathWord[idx]'hlen_raw = letterLabel hk A τ c := by
      simp only [rawPathWord_reconstructed hk w₀ A τ, List.getElem_map, hget_w]
    have hfc := congrArg Fin.val
      ((hRec hk w₀ A τ).isDoubleWord_rawPathWord.getElem_canonicalSecondOccRename hlen_raw)
    have hfc2 : ((hRec hk w₀ A τ).forwardCWord.1)[idx]'(by
        rw [forwardCWord_reconstructed hk w₀ A τ]; exact hidx) = c := by
      simp only [forwardCWord_reconstructed hk w₀ A τ, hget_w]
    have hfc3 :
        ((canonicalSecondOccRename (n - 1) (hRec hk w₀ A τ).rawPathWord)[idx]'(by
          rw [(hRec hk w₀ A τ).isDoubleWord_rawPathWord.length_canonicalSecondOccRename]
          exact hlen_raw)).1 = c.1 :=
      congrArg Fin.val hfc2
    simp only [hget_raw] at hfc
    rw [hfc] at hfc3
    exact hfc3
  rw [hraw]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hrank_eq⟩
    rw [hrank c] at hrank_eq
    have hca : c = a := Fin.ext hrank_eq
    rwa [← hca]
  · intro ha
    exact ⟨letterLabel hk A τ a, ⟨a, ha, rfl⟩, hrank a⟩

private theorem forwardKTuple_reconstructed :
    (hRec hk w₀ A τ).forwardKTuple = τ := by
  let f : Fin k → ℕ := fun i ↦ secondOccIdx w₀.1 (unaryLetter A i)
  have hf_strict : StrictMono f :=
    w₀.2.secondOccIdx_strictMono.comp (unaryLetter_strictMono A)
  have hS : (hRec hk w₀ A τ).rawSecondOccIdxFinset = Finset.univ.image f := by
    change ((hRec hk w₀ A τ).retLeafFinset.image Subtype.val).image
        (secondOccIdx (hRec hk w₀ A τ).rawPathWord) = Finset.univ.image f
    rw [retLeafFinset_reconstructed hk w₀ A τ]
    ext idx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, KTuple.mem_retLeaves, f]
    constructor
    · rintro ⟨y, ⟨x, ⟨i, rfl⟩, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      have hll : letterLabel hk A τ (unaryLetter A i) = (τ i).1 := by
        unfold letterLabel
        rw [dite_eq_left (unaryLetter_mem A i), unaryIndex_unaryLetter]
      rw [rawPathWord_reconstructed hk w₀ A τ, ← hll,
        secondOccIdx_map _ (letterLabel_injective hk A τ)]
    · rintro ⟨i, rfl⟩
      refine ⟨(τ i).1, ⟨τ i, ⟨i, rfl⟩, rfl⟩, ?_⟩
      have hll : letterLabel hk A τ (unaryLetter A i) = (τ i).1 := by
        unfold letterLabel
        rw [dite_eq_left (unaryLetter_mem A i), unaryIndex_unaryLetter]
      rw [rawPathWord_reconstructed hk w₀ A τ, ← hll,
        secondOccIdx_map _ (letterLabel_injective hk A τ)]
  have himg_emb : ∀ idx,
      (∃ i, (hRec hk w₀ A τ).rawSecondOccIdxFinset.orderEmbOfFin
        (hRec hk w₀ A τ).card_rawSecondOccIdxFinset i = idx) ↔
      (∃ i, f i = idx) := by
    intro idx
    have hmem_iff :
        (∃ i, (hRec hk w₀ A τ).rawSecondOccIdxFinset.orderEmbOfFin
          (hRec hk w₀ A τ).card_rawSecondOccIdxFinset i = idx) ↔
          idx ∈ (hRec hk w₀ A τ).rawSecondOccIdxFinset := by
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸
        Finset.orderEmbOfFin_mem (hRec hk w₀ A τ).rawSecondOccIdxFinset
          (hRec hk w₀ A τ).card_rawSecondOccIdxFinset i, fun hidx ↦ ?_⟩
      let iso := (hRec hk w₀ A τ).rawSecondOccIdxFinset.orderIsoOfFin
        (hRec hk w₀ A τ).card_rawSecondOccIdxFinset
      refine ⟨iso.symm ⟨idx, hidx⟩, ?_⟩
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨idx, hidx⟩)
    rw [hmem_iff, hS, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
  have hemb_eq := strictMono_fin_eq_of_image_eq
    ((hRec hk w₀ A τ).rawSecondOccIdxFinset.orderEmbOfFin
      (hRec hk w₀ A τ).card_rawSecondOccIdxFinset).strictMono hf_strict himg_emb
  ext i
  have hidx_i := congrFun hemb_eq i
  have hlen_raw :
      (hRec hk w₀ A τ).rawSecondOccIdxFinset.orderEmbOfFin
        (hRec hk w₀ A τ).card_rawSecondOccIdxFinset i < (hRec hk w₀ A τ).rawPathWord.length :=
    (hRec hk w₀ A τ).rawSecondOccIdxFinset_lt_length
      (Finset.orderEmbOfFin_mem _ _ i)
  change ((hRec hk w₀ A τ).rawPathWord[(hRec hk w₀ A τ).rawSecondOccIdxFinset.orderEmbOfFin
      (hRec hk w₀ A τ).card_rawSecondOccIdxFinset i]'hlen_raw) = (τ i).1
  have hlen_fi : f i < (hRec hk w₀ A τ).rawPathWord.length := by rwa [← hidx_i]
  have hstep :
      (hRec hk w₀ A τ).rawPathWord[(hRec hk w₀ A τ).rawSecondOccIdxFinset.orderEmbOfFin
        (hRec hk w₀ A τ).card_rawSecondOccIdxFinset i]'hlen_raw =
      (hRec hk w₀ A τ).rawPathWord[f i]'hlen_fi := by
    simp only [hidx_i]
  rw [hstep]
  simp only [rawPathWord_reconstructed hk w₀ A τ, List.getElem_map]
  have hget : w₀.1[f i]'(secondOccIdx_lt_length (by rw [(isCWord_zero_iff.mp w₀.2).1])) =
      unaryLetter A i :=
    getElem_secondOccIdx (by rw [(isCWord_zero_iff.mp w₀.2).1])
  simp only [hget, letterLabel, dite_eq_left (unaryLetter_mem A i), unaryIndex_unaryLetter]

end RightInverseProof

/-- Right-inverse identity for Theorem 1 (`arXiv:2110.03842v1`, Section 2):
applying `forwardMap` after `inverseMap hk` recovers `(w, τ)` identically. -/
theorem forwardMap_inverseMap {n k : ℕ} (hk : k < n)
    (p : HWord (n - 1) k × KTuple n k) :
    forwardMap (inverseMap hk p) = p := by
  rcases p with ⟨w, τ⟩
  rw [inverseMap_def, forwardMap_ofDAG]
  set q := hWordEquivCWordZeroProdPowersetCard (n - 1) k w
  have hcw : (isOneComponentTreeChildDAG_reconstructedDAG hk q.1 q.2 τ).forwardCWord = q.1 :=
    forwardCWord_reconstructed hk q.1 q.2 τ
  have hsub : (isOneComponentTreeChildDAG_reconstructedDAG hk q.1 q.2 τ).forwardUnarySubset = q.2 :=
    forwardUnarySubset_reconstructed hk q.1 q.2 τ
  have hw_eq : (isOneComponentTreeChildDAG_reconstructedDAG hk q.1 q.2 τ).forwardHWord = w := by
    apply (hWordEquivCWordZeroProdPowersetCard (n - 1) k).injective
    rw [IsOneComponentTreeChildDAG.hWordEquiv_forwardHWord, hcw, hsub]
  have htau_eq : (isOneComponentTreeChildDAG_reconstructedDAG hk q.1 q.2 τ).forwardKTuple = τ :=
    forwardKTuple_reconstructed hk q.1 q.2 τ
  exact Prod.ext hw_eq htau_eq

end Papers.arxiv_2110_03842
