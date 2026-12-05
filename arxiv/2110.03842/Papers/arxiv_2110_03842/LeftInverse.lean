module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.InverseConstruction

/-!
# Left Inverse of the Bijection for One-Component Tree-Child Networks

This module proves the left-inverse direction of Theorem 1 (Section 2, lines 170–194) of
Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child
Networks"* (`arXiv:2110.03842v1`): applying `inverseMap` after `forwardMap` recovers every
isomorphism class `N : OneComponentTreeChildNetwork n k` ($\mathcal{OTC}_{n,k}$).

## Main declarations

- `inverseMap_forwardMap`: for every `N : OneComponentTreeChildNetwork n k` and `hk : k < n`,
  `inverseMap hk (forwardMap N) = N`.

## Source correspondence

- `bij-OTCs.tex`: Section 2, proof of Theorem 1 (lines 184–194).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation
open scoped Nat

section LeftInverseProof

private theorem firstOccIdx_canonicalSecondOccRename {m : ℕ} {w : List ℕ}
    (hw : IsDoubleWord m w) {x : ℕ} (hx : x ∈ w) :
    firstOccIdx (canonicalSecondOccRename m w)
      ⟨secondOccRank w x, hw.secondOccRank_lt hx⟩ = firstOccIdx w x := by
  let c : Fin m := ⟨secondOccRank w x, hw.secondOccRank_lt hx⟩
  have hc2 : (canonicalSecondOccRename m w).count c = 2 :=
    (isCWord_zero_iff.mp hw.isCWord_zero_canonicalSecondOccRename).1 c
  have hx1 : 1 ≤ w.count x := by rw [hw.count_eq_two hx]; omega
  have hi : firstOccIdx w x < (canonicalSecondOccRename m w).length := by
    rw [hw.length_canonicalSecondOccRename]; exact firstOccIdx_lt_length hx1
  have hget : (canonicalSecondOccRename m w)[firstOccIdx w x]'hi = c := by
    rw [hw.getElem_canonicalSecondOccRename (firstOccIdx_lt_length hx1)]
    ext; simp [c, getElem_firstOccIdx hx1]
  have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two hc2 hi hget
  refine (hor.resolve_right fun hsec ↦ ?_).symm
  have hcnt1 := hw.count_take_canonicalSecondOccRename hx (firstOccIdx w x + 1)
  rw [count_take_firstOccIdx_add_one hx1] at hcnt1
  have hcnt2 : ((canonicalSecondOccRename m w).take (firstOccIdx w x + 1)).count c = 2 := by
    rw [hsec]
    exact count_take_secondOccIdx_add_one (by omega)
  dsimp only [c] at hcnt1 hcnt2
  omega

private theorem secondOccIdx_canonicalSecondOccRename {m : ℕ} {w : List ℕ}
    (hw : IsDoubleWord m w) {x : ℕ} (hx : x ∈ w) :
    secondOccIdx (canonicalSecondOccRename m w)
      ⟨secondOccRank w x, hw.secondOccRank_lt hx⟩ = secondOccIdx w x := by
  let c : Fin m := ⟨secondOccRank w x, hw.secondOccRank_lt hx⟩
  have hc2 : (canonicalSecondOccRename m w).count c = 2 :=
    (isCWord_zero_iff.mp hw.isCWord_zero_canonicalSecondOccRename).1 c
  have hx2 : 2 ≤ w.count x := by rw [hw.count_eq_two hx]
  have hi : secondOccIdx w x < (canonicalSecondOccRename m w).length := by
    rw [hw.length_canonicalSecondOccRename]; exact secondOccIdx_lt_length hx2
  have hget : (canonicalSecondOccRename m w)[secondOccIdx w x]'hi = c := by
    rw [hw.getElem_canonicalSecondOccRename (secondOccIdx_lt_length hx2)]
    ext; simp [c, getElem_secondOccIdx hx2]
  have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two hc2 hi hget
  refine (hor.resolve_left fun hfirst ↦ ?_).symm
  have hcnt1 := hw.count_take_canonicalSecondOccRename hx (secondOccIdx w x + 1)
  rw [count_take_secondOccIdx_add_one hx2] at hcnt1
  have hcnt2 : ((canonicalSecondOccRename m w).take (secondOccIdx w x + 1)).count c = 1 := by
    rw [hfirst]
    exact count_take_firstOccIdx_add_one (by omega)
  dsimp only [c] at hcnt1 hcnt2
  omega

private theorem strictMono_eq_of_surj_fin {α : Type*} [LinearOrder α] {m : ℕ}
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

variable {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V}

private noncomputable def pathStart (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : ℕ) : ℕ :=
  ((List.range r).flatMap fun i ↦
    if hi : i < n - k then h.indexedPath ⟨i, hi⟩ else []).length

private theorem pathStart_zero (h : IsOneComponentTreeChildDAG D n k leaf) :
    pathStart h 0 = 0 := rfl

private theorem pathStart_succ (h : IsOneComponentTreeChildDAG D n k leaf)
    {r : ℕ} (hr : r < n - k) :
    pathStart h (r + 1) = pathStart h r + (h.indexedPath ⟨r, hr⟩).length := by
  simp [pathStart, List.range_succ, List.flatMap_append, dite_eq_left hr]

private theorem pathStart_mono (h : IsOneComponentTreeChildDAG D n k leaf) :
    Monotone (pathStart h) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [pathStart, List.range_succ, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _

private theorem pathStart_sub_self (h : IsOneComponentTreeChildDAG D n k leaf) :
    pathStart h (n - k) = h.allIndexedPathVerts.length := by
  have hrange_eq : List.range (n - k) = (List.finRange (n - k)).map Fin.val :=
    List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  have hcongr : (List.range (n - k)).flatMap
      (fun i ↦ if hi : i < n - k then h.indexedPath ⟨i, hi⟩ else []) =
      (List.finRange (n - k)).flatMap h.indexedPath := by
    rw [hrange_eq, List.flatMap_map]
    exact List.flatMap_congr fun i _ ↦ dite_eq_left i.2
  exact congrArg List.length hcongr

private theorem pathStart_lt_succ_of_pos (h : IsOneComponentTreeChildDAG D n k leaf)
    {r : Fin (n - k)} (hr : 0 < r.1) :
    pathStart h r.1 < pathStart h (r.1 + 1) := by
  rw [pathStart_succ h r.2]
  have hne : h.indexedPath r ≠ [] := by
    rw [h.indexedPath_eq_cons_newInternalPath hr]; simp
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hne)

private theorem getElem_allIndexedPathVerts_of_slice
    (h : IsOneComponentTreeChildDAG D n k leaf) (r : Fin (n - k))
    {t : ℕ} (ht : t < (h.indexedPath r).length) :
    ∃ hidx : pathStart h r.1 + t < h.allIndexedPathVerts.length,
      h.allIndexedPathVerts[pathStart h r.1 + t]'hidx = (h.indexedPath r)[t]'ht := by
  have hlt_end : pathStart h r.1 + t < pathStart h (n - k) := by
    have h1 : pathStart h r.1 + t < pathStart h (r.1 + 1) := by
      rw [pathStart_succ h r.2]
      exact Nat.add_lt_add_left ht _
    exact lt_of_lt_of_le h1 (pathStart_mono h (Nat.succ_le_of_lt r.2))
  have hidx : pathStart h r.1 + t < h.allIndexedPathVerts.length := by
    rwa [← pathStart_sub_self h]
  refine ⟨hidx, ?_⟩
  have htake : (List.finRange (n - k)).take r.1 =
      (List.finRange r.1).map (Fin.castLE (le_of_lt r.2)) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  have hdrop : (List.finRange (n - k)).drop r.1 = r :: (List.finRange (n - k)).drop (r.1 + 1) := by
    have hget_r : (List.finRange (n - k))[r.1]'(by rw [List.length_finRange]; exact r.2) = r := by
      simp
    rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact r.2), hget_r]
  have hsplit : (List.finRange (n - k)) =
      (List.finRange r.1).map (Fin.castLE (le_of_lt r.2)) ++
        (r :: (List.finRange (n - k)).drop (r.1 + 1)) := by
    rw [← htake, ← hdrop, List.take_append_drop]
  have hpref_eq : (((List.finRange r.1).map (Fin.castLE (le_of_lt r.2))).flatMap
      h.indexedPath).length = pathStart h r.1 := by
    have hrange_eq : List.range r.1 =
        ((List.finRange r.1).map (Fin.castLE (le_of_lt r.2))).map Fin.val :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
    unfold pathStart
    simp only [hrange_eq, List.flatMap_map]
    exact congrArg List.length
      (List.flatMap_congr (l := List.finRange r.1) fun i _ ↦ by
        split_ifs with hlt
        · rfl
        · exact absurd (lt_trans i.2 r.2) hlt)
  have hall_eq : h.allIndexedPathVerts =
      ((List.finRange r.1).map (Fin.castLE (le_of_lt r.2))).flatMap h.indexedPath ++
        (h.indexedPath r ++ ((List.finRange (n - k)).drop (r.1 + 1)).flatMap h.indexedPath) := by
    change (List.finRange (n - k)).flatMap h.indexedPath = _
    conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_cons]
  simp only [hall_eq, ← hpref_eq]
  rw [List.getElem_append_right (Nat.le_add_right _ _),
    List.getElem_append_left (by omega)]
  congr 1; omega

private theorem length_rawPathWord (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.rawPathWord.length = h.allIndexedPathVerts.length :=
  List.length_map h.nodeLabel

private theorem length_forwardCWord (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.forwardCWord.1.length = h.allIndexedPathVerts.length := by
  change (canonicalSecondOccRename (n - 1) h.rawPathWord).length = _
  rw [h.isDoubleWord_rawPathWord.length_canonicalSecondOccRename, length_rawPathWord]

private theorem count_forwardCWord (h : IsOneComponentTreeChildDAG D n k leaf)
    (a : Fin (n - 1)) : h.forwardCWord.1.count a = 2 :=
  (isCWord_zero_iff.mp h.forwardCWord.2).1 a

private theorem binaryLabel_mem_rawPathWord (h : IsOneComponentTreeChildDAG D n k leaf)
    {r : Fin (n - k)} (hr : 0 < r.1) :
    (h.sortedTreeLeaf r).1.1 ∈ h.rawPathWord := by
  obtain ⟨hidx, hget⟩ := getElem_allIndexedPathVerts_of_slice h r (t := 0) (by
    rw [h.indexedPath_eq_cons_newInternalPath hr]; simp)
  have h0 : (h.indexedPath r)[0]'(by rw [h.indexedPath_eq_cons_newInternalPath hr]; simp) =
      h.junction r hr := by
    simp [h.indexedPath_eq_cons_newInternalPath hr]
  rw [h0] at hget
  have hmem_raw : h.nodeLabel (h.allIndexedPathVerts[pathStart h r.1 + 0]'hidx) ∈ h.rawPathWord :=
    List.mem_map.mpr ⟨_, List.getElem_mem hidx, rfl⟩
  rwa [hget, h.nodeLabel_junction hr] at hmem_raw

private theorem secondOccIdx_binaryLabel_eq_pathStart
    (h : IsOneComponentTreeChildDAG D n k leaf) {r : Fin (n - k)} (hr : 0 < r.1) :
    secondOccIdx h.rawPathWord (h.sortedTreeLeaf r).1.1 = pathStart h r.1 := by
  let y := (h.sortedTreeLeaf r).1.1
  have hy_mem : y ∈ h.rawPathWord := binaryLabel_mem_rawPathWord h hr
  have hy2 : h.rawPathWord.count y = 2 := h.isDoubleWord_rawPathWord.count_eq_two hy_mem
  obtain ⟨hidx, hget⟩ := getElem_allIndexedPathVerts_of_slice h r (t := 0) (by
    rw [h.indexedPath_eq_cons_newInternalPath hr]; simp)
  have h0 : (h.indexedPath r)[0]'(by rw [h.indexedPath_eq_cons_newInternalPath hr]; simp) =
      h.junction r hr := by
    simp [h.indexedPath_eq_cons_newInternalPath hr]
  have hget' : h.allIndexedPathVerts[pathStart h r.1]'(by simpa using hidx) =
      h.junction r hr := by
    simpa [h0] using hget
  have hidx_raw : pathStart h r.1 < h.rawPathWord.length := by
    rw [length_rawPathWord]; simpa using hidx
  have hraw_get : h.rawPathWord[pathStart h r.1]'hidx_raw = y :=
    (List.getElem_map h.nodeLabel).trans
      ((congrArg h.nodeLabel hget').trans (h.nodeLabel_junction hr))
  have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two hy2 hidx_raw hraw_get
  refine (hor.resolve_left ?_).symm
  obtain ⟨l, ⟨hlr, hmem_new⟩, _⟩ := h.existsUnique_junction_mem_newInternalPath hr
  obtain ⟨t₁, ht₁, hget₁⟩ := List.getElem_of_mem (h.mem_indexedPath_of_mem_newInternalPath hmem_new)
  obtain ⟨hidx₁, hget_all₁⟩ := getElem_allIndexedPathVerts_of_slice h l ht₁
  have hlt₁ : pathStart h l.1 + t₁ < pathStart h r.1 := by
    have h1 : pathStart h l.1 + t₁ < pathStart h (l.1 + 1) := by
      rw [pathStart_succ h l.2]; exact Nat.add_lt_add_left ht₁ _
    exact lt_of_lt_of_le h1 (pathStart_mono h (Nat.succ_le_of_lt hlr))
  have hidx_raw₁ : pathStart h l.1 + t₁ < h.rawPathWord.length := by
    rw [length_rawPathWord]; exact hidx₁
  have hraw_get₁ : h.rawPathWord[pathStart h l.1 + t₁]'hidx_raw₁ = y :=
    (List.getElem_map h.nodeLabel).trans
      ((congrArg h.nodeLabel (hget_all₁.trans hget₁)).trans (h.nodeLabel_junction hr))
  intro heq_first
  have hlen_rw := length_rawPathWord h
  have hmem_take : y ∈ h.rawPathWord.take (pathStart h r.1) :=
    List.mem_take_iff_getElem.mpr ⟨pathStart h l.1 + t₁, by omega, hraw_get₁⟩
  rw [heq_first] at hmem_take
  have hpos := List.count_pos_iff.mpr hmem_take
  rw [count_take_firstOccIdx] at hpos; omega

private theorem binaryLetter_forwardUnarySubset_eq
    (h : IsOneComponentTreeChildDAG D n k leaf) (j : Fin (n - 1 - k)) :
    have : k < n := by have := h.1.reticulations_add_one_le; omega
    let r : Fin (n - k) := ⟨j.1 + 1, by omega⟩
    binaryLetter h.forwardUnarySubset j =
      ⟨secondOccRank h.rawPathWord (h.sortedTreeLeaf r).1.1,
        h.isDoubleWord_rawPathWord.secondOccRank_lt
          (binaryLabel_mem_rawPathWord h (by simp [r]))⟩ := by
  intro _ r
  have hk1 : k + 1 ≤ n := h.1.reticulations_add_one_le
  let f : Fin (n - 1 - k) → Fin (n - 1) := fun i ↦
    ⟨secondOccRank h.rawPathWord (h.sortedTreeLeaf ⟨i.1 + 1, by omega⟩).1.1,
      h.isDoubleWord_rawPathWord.secondOccRank_lt
        (binaryLabel_mem_rawPathWord h (by simp))⟩
  have hf_strict : StrictMono f := by
    intro i₁ i₂ hi
    rw [Fin.lt_def]
    have hi12 : i₁.1 < i₂.1 := hi
    have hi1 := i₁.2
    have hi2 := i₂.2
    have hm₁ := binaryLabel_mem_rawPathWord h (r := ⟨i₁.1 + 1, by omega⟩) (by simp)
    rw [secondOccRank_lt_iff_secondOccIdx_lt hm₁,
      secondOccIdx_binaryLabel_eq_pathStart h (by simp),
      secondOccIdx_binaryLabel_eq_pathStart h (by simp)]
    have hlt_lt : pathStart h (i₁.1 + 1) < pathStart h ((i₁.1 + 1) + 1) :=
      pathStart_lt_succ_of_pos h (r := ⟨i₁.1 + 1, by omega⟩) (by simp)
    exact lt_of_lt_of_le hlt_lt
      (pathStart_mono h (Nat.add_le_add_right (Nat.succ_le_of_lt hi12) 1))
  have hf_not_mem : ∀ i : Fin (n - 1 - k), f i ∉ h.forwardUnarySubset.1 := by
    intro i hmem
    rw [h.mem_forwardUnarySubset_iff] at hmem
    obtain ⟨y, hy_raw, hrank_eq⟩ := hmem
    rcases Finset.mem_image.mp hy_raw with ⟨x, hx_ret, rfl⟩
    have hm_i := binaryLabel_mem_rawPathWord h (r := ⟨i.1 + 1, by omega⟩) (by simp)
    have hm_x : x.1 ∈ h.rawPathWord :=
      List.mem_toFinset.mp (h.rawUnaryFinset_subset_toFinset_rawPathWord hy_raw)
    have heq_y : x.1 = (h.sortedTreeLeaf ⟨i.1 + 1, by omega⟩).1.1 :=
      h.isDoubleWord_rawPathWord.secondOccRank_injOn
        (List.mem_toFinset.mpr hm_x) (List.mem_toFinset.mpr hm_i) hrank_eq
    have hx_sub : (h.sortedTreeLeaf ⟨i.1 + 1, by omega⟩).1 = x := Subtype.ext heq_y.symm
    exact (h.mem_treeLeafFinset_iff_not_mem_retLeafFinset.mp
      (h.sortedTreeLeaf ⟨i.1 + 1, by omega⟩).2) (hx_sub ▸ hx_ret)
  have hf_range : Finset.univ.image f = Finset.univ \ h.forwardUnarySubset.1 := by
    refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
    · rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf_not_mem i⟩
    · rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ,
        Fintype.card_fin, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, h.forwardUnarySubset.2]
  have heq_fn : binaryLetter h.forwardUnarySubset = f := by
    refine strictMono_eq_of_surj_fin (binaryLetter_strictMono h.forwardUnarySubset) hf_strict
      fun a ↦ ?_
    have h1 : (∃ i, binaryLetter h.forwardUnarySubset i = a) ↔
        a ∈ Finset.univ \ h.forwardUnarySubset.1 := by
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, binaryLetter_not_mem h.forwardUnarySubset i⟩,
        fun ha ↦ ⟨binaryIndex h.forwardUnarySubset (Finset.mem_sdiff.mp ha).2,
          binaryLetter_binaryIndex h.forwardUnarySubset (Finset.mem_sdiff.mp ha).2⟩⟩
    have h2 : (∃ i, f i = a) ↔ a ∈ Finset.univ \ h.forwardUnarySubset.1 := by
      rw [← hf_range, Finset.mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    exact h1.trans h2.symm
  exact congrFun heq_fn j

private theorem rCut_forward_eq_pathStart
    (h : IsOneComponentTreeChildDAG D n k leaf) (r : Fin (n - k)) :
    rCut h.forwardCWord h.forwardUnarySubset r.1 = pathStart h r.1 := by
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · rw [hr0, rCut_zero, pathStart_zero]
  · have hr2 := r.2
    have hsub : r.1 - 1 < n - 1 - k := by omega
    have hle_sub : r.1 ≤ n - 1 - k := by omega
    rw [rCut_of_pos h.forwardCWord h.forwardUnarySubset hrpos hle_sub]
    have hbl := binaryLetter_forwardUnarySubset_eq h ⟨r.1 - 1, hsub⟩
    dsimp only at hbl
    have hr_eq : (⟨(r.1 - 1) + 1, by omega⟩ : Fin (n - k)) = r :=
      Fin.ext (Nat.sub_add_cancel hrpos)
    simp only [hr_eq] at hbl
    change secondOccIdx (canonicalSecondOccRename (n - 1) h.rawPathWord)
      (binaryLetter h.forwardUnarySubset ⟨r.1 - 1, hsub⟩) = pathStart h r.1
    rw [hbl, secondOccIdx_canonicalSecondOccRename h.isDoubleWord_rawPathWord
        (binaryLabel_mem_rawPathWord h hrpos),
      secondOccIdx_binaryLabel_eq_pathStart h hrpos]

private theorem rCut_forward_end_eq_pathStart
    (h : IsOneComponentTreeChildDAG D n k leaf) :
    have : k < n := by have := h.1.reticulations_add_one_le; omega
    rCut h.forwardCWord h.forwardUnarySubset (n - k) = pathStart h (n - k) := by
  intro hk
  rw [rCut_end hk, pathStart_sub_self h, length_forwardCWord]

private theorem unaryLetter_forwardUnarySubset_eq
    (h : IsOneComponentTreeChildDAG D n k leaf) (i : Fin k) :
    unaryLetter h.forwardUnarySubset i =
      ⟨secondOccRank h.rawPathWord (h.forwardKTuple i).1,
        h.isDoubleWord_rawPathWord.secondOccRank_lt
          (List.mem_toFinset.mp
            (h.rawUnaryFinset_subset_toFinset_rawPathWord (h.forwardKTuple_spec i).1))⟩ :=
  Fin.ext (h.forwardUnarySubset_orderEmbOfFin i)

private theorem treeLeafAt_forwardKTuple_eq
    (h : IsOneComponentTreeChildDAG D n k leaf) (r : Fin (n - k)) :
    have : k < n := by have := h.1.reticulations_add_one_le; omega
    treeLeafAt ‹k < n› h.forwardKTuple r = (h.sortedTreeLeaf r).1 := by
  intro hk
  have htree_eq : h.forwardKTuple.treeLeaves = h.treeLeafFinset := by
    rw [KTuple.treeLeaves_def, h.retLeaves_forwardKTuple]
    rfl
  let emb1 := h.forwardKTuple.treeLeaves.orderEmbOfFin (card_treeLeaves_of_lt hk h.forwardKTuple)
  let emb2 := h.treeLeafFinset.orderEmbOfFin h.card_treeLeafFinset
  let iso1 := h.forwardKTuple.treeLeaves.orderIsoOfFin (card_treeLeaves_of_lt hk h.forwardKTuple)
  let iso2 := h.treeLeafFinset.orderIsoOfFin h.card_treeLeafFinset
  have hemb_eq :
      (fun i : Fin (n - k) ↦ (emb1 i : Finset.Icc 1 n)) =
      (fun i : Fin (n - k) ↦ (emb2 i : Finset.Icc 1 n)) := by
    refine strictMono_eq_of_surj_fin
      (fun a b hab ↦ emb1.strictMono hab) (fun a b hab ↦ emb2.strictMono hab) fun x ↦ ?_
    have h1 : (∃ i, (emb1 i : Finset.Icc 1 n) = x) ↔ x ∈ h.forwardKTuple.treeLeaves :=
      ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem _ _ i, fun hx ↦ ⟨iso1.symm ⟨x, hx⟩, by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val (iso1.apply_symm_apply ⟨x, hx⟩)⟩⟩
    have h2 : (∃ i, (emb2 i : Finset.Icc 1 n) = x) ↔ x ∈ h.treeLeafFinset :=
      ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem _ _ i, fun hx ↦ ⟨iso2.symm ⟨x, hx⟩, by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val (iso2.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rw [h1, h2, htree_eq]
  exact congrFun hemb_eq r

private noncomputable def isoVert (h : IsOneComponentTreeChildDAG D n k leaf) :
    ReconstructedVert n k → V
  | .root => h.treeRoot.1
  | .binary j =>
      have hk : k < n := by have := h.1.reticulations_add_one_le; omega
      (h.junction ⟨j.1 + 1, by omega⟩ (by simp)).1
  | .unary i false =>
      have hlt : firstOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i) <
          h.allIndexedPathVerts.length := by
        rw [← length_forwardCWord h]
        exact firstOccIdx_lt_length (by rw [count_forwardCWord]; omega)
      (h.allIndexedPathVerts[firstOccIdx h.forwardCWord.1
        (unaryLetter h.forwardUnarySubset i)]'hlt).1
  | .unary i true =>
      have hlt : secondOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i) <
          h.allIndexedPathVerts.length := by
        rw [← length_forwardCWord h]
        exact secondOccIdx_lt_length (by rw [count_forwardCWord])
      (h.allIndexedPathVerts[secondOccIdx h.forwardCWord.1
        (unaryLetter h.forwardUnarySubset i)]'hlt).1
  | .ret i =>
      (h.retLeafEquiv.symm ⟨h.forwardKTuple i, by
        rw [← h.retLeaves_forwardKTuple]; exact KTuple.mem_retLeaves.mpr ⟨i, rfl⟩⟩).1
  | .leaf x => leaf x

private theorem isoVert_unary_spec (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin k) (occ : Bool) :
    let idx := if occ then secondOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i)
               else firstOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i)
    ∃ (hlt : idx < h.allIndexedPathVerts.length)
        (hp : IsReticulationParent D (isoVert h (.unary i occ))),
      isoVert h (.unary i occ) = (h.allIndexedPathVerts[idx]'hlt).1 ∧
        h.retParentLabel ⟨isoVert h (.unary i occ), hp⟩ = h.forwardKTuple i := by
  intro idx
  have hc2 := count_forwardCWord h (unaryLetter h.forwardUnarySubset i)
  have hlt_c : idx < h.forwardCWord.1.length := by
    cases occ
    · exact firstOccIdx_lt_length (by omega)
    · exact secondOccIdx_lt_length (by omega)
  have hlt : idx < h.allIndexedPathVerts.length := by
    rw [← length_forwardCWord h]; exact hlt_c
  have hcoe : isoVert h (.unary i occ) = (h.allIndexedPathVerts[idx]'hlt).1 := by
    cases occ <;> simp [isoVert, idx]
  have hget_c : h.forwardCWord.1[idx]'hlt_c = unaryLetter h.forwardUnarySubset i := by
    cases occ
    · exact getElem_firstOccIdx (by omega)
    · exact getElem_secondOccIdx (by omega)
  have hlt_raw : idx < h.rawPathWord.length := by
    rw [length_rawPathWord]; exact hlt
  have hget_raw : h.forwardCWord.1[idx]'hlt_c =
      ⟨secondOccRank h.rawPathWord (h.nodeLabel (h.allIndexedPathVerts[idx]'hlt)),
        h.isDoubleWord_rawPathWord.secondOccRank_lt
          (List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)⟩ := by
    have hcn := h.isDoubleWord_rawPathWord.getElem_canonicalSecondOccRename hlt_raw
    ext
    have hraw_el : h.rawPathWord[idx]'hlt_raw = h.nodeLabel (h.allIndexedPathVerts[idx]'hlt) :=
      List.getElem_map (f := h.nodeLabel)
    exact (congrArg Fin.val hcn).trans (congrArg (secondOccRank h.rawPathWord) hraw_el)
  rw [unaryLetter_forwardUnarySubset_eq h i] at hget_c
  have hnl_eq : h.nodeLabel (h.allIndexedPathVerts[idx]'hlt) = (h.forwardKTuple i).1 :=
    h.isDoubleWord_rawPathWord.secondOccRank_injOn
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩))
      (h.rawUnaryFinset_subset_toFinset_rawPathWord (h.forwardKTuple_spec i).1)
      (congrArg Fin.val (hget_raw.symm.trans hget_c))
  have hmem_all : h.allIndexedPathVerts[idx]'hlt ∈ h.allIndexedPathVerts := List.getElem_mem hlt
  have hmem_full : ∃ r : Fin (n - k), h.allIndexedPathVerts[idx]'hlt ∈ h.fullInternalPath r := by
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hmem_all
    exact ⟨r, h.mem_fullInternalPath_of_mem_indexedPath hr⟩
  obtain ⟨r, hr_full⟩ := hmem_full
  have hp_v : IsReticulationParent D (h.allIndexedPathVerts[idx]'hlt).1 := by
    rcases h.isTreeNode_or_isReticulationParent_of_mem_fullInternalPath hr_full with ht | hp
    · exfalso
      let j₀ := h.junctionEquiv.symm ⟨h.allIndexedPathVerts[idx]'hlt, ht⟩
      have hnl_b : h.nodeLabel (h.allIndexedPathVerts[idx]'hlt) = (h.sortedTreeLeaf j₀.1).1.1 := by
        have hj_eq : h.junction j₀.1 j₀.2 = h.allIndexedPathVerts[idx]'hlt :=
          Subtype.ext_iff.mp (h.junctionEquiv.apply_symm_apply _)
        rw [← hj_eq, h.nodeLabel_junction j₀.2]
      rw [hnl_b] at hnl_eq
      have hmem_ret : h.forwardKTuple i ∈ h.retLeafFinset := by
        rw [← h.retLeaves_forwardKTuple]; exact KTuple.mem_retLeaves.mpr ⟨i, rfl⟩
      exact (h.mem_treeLeafFinset_iff_not_mem_retLeafFinset.mp (h.sortedTreeLeaf j₀.1).2)
        (Subtype.ext hnl_eq ▸ hmem_ret)
    · exact hp
  have hp : IsReticulationParent D (isoVert h (.unary i occ)) := hcoe ▸ hp_v
  refine ⟨hlt, hp, hcoe, ?_⟩
  have hlbl := h.nodeLabel_of_isReticulationParent hp_v
  rw [hnl_eq] at hlbl
  apply Subtype.ext
  have hp_eq : (⟨isoVert h (.unary i occ), hp⟩ : {v : V // IsReticulationParent D v}) =
      ⟨(h.allIndexedPathVerts[idx]'hlt).1, hp_v⟩ := Subtype.ext hcoe
  rw [hp_eq, ← hlbl]

private theorem isoVert_posVert (h : IsOneComponentTreeChildDAG D n k leaf)
    {idx : ℕ} (hidx : idx < h.forwardCWord.1.length) :
    have hidx_all : idx < h.allIndexedPathVerts.length := by
      rw [← length_forwardCWord h]; exact hidx
    isoVert h (posVert h.forwardCWord h.forwardUnarySubset idx hidx) =
      (h.allIndexedPathVerts[idx]'hidx_all).1 := by
  intro hidx_all
  have hidx_raw : idx < h.rawPathWord.length := by
    rw [length_rawPathWord]; exact hidx_all
  let v_idx := h.allIndexedPathVerts[idx]'hidx_all
  have hget_raw : h.forwardCWord.1[idx]'hidx =
      ⟨secondOccRank h.rawPathWord (h.nodeLabel v_idx),
        h.isDoubleWord_rawPathWord.secondOccRank_lt
          (List.mem_map.mpr ⟨v_idx, List.getElem_mem hidx_all, rfl⟩)⟩ := by
    have hcn := h.isDoubleWord_rawPathWord.getElem_canonicalSecondOccRename hidx_raw
    ext
    have hraw_el : h.rawPathWord[idx]'hidx_raw = h.nodeLabel v_idx :=
      List.getElem_map (f := h.nodeLabel)
    exact (congrArg Fin.val hcn).trans (congrArg (secondOccRank h.rawPathWord) hraw_el)
  by_cases hc : h.forwardCWord.1[idx]'hidx ∈ h.forwardUnarySubset.1
  · let i := unaryIndex h.forwardUnarySubset hc
    have hci : unaryLetter h.forwardUnarySubset i = h.forwardCWord.1[idx]'hidx :=
      unaryLetter_unaryIndex h.forwardUnarySubset hc
    by_cases hf : idx = firstOccIdx h.forwardCWord.1 (h.forwardCWord.1[idx]'hidx)
    · rw [posVert_of_mem_first_occ h.forwardCWord h.forwardUnarySubset hidx hc hf]
      obtain ⟨_, _, hcoe, _⟩ := isoVert_unary_spec h i false
      rw [hcoe]
      congr 2
      rw [hci]; exact hf.symm
    · rw [posVert_of_mem_second_occ h.forwardCWord h.forwardUnarySubset hidx hc hf]
      obtain ⟨_, _, hcoe, _⟩ := isoVert_unary_spec h i true
      rw [hcoe]
      congr 2
      have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two
        ((isCWord_zero_iff.mp h.forwardCWord.2).1 _) hidx rfl
      rw [hci]; exact (hor.resolve_left hf).symm
  · rw [posVert_of_not_mem_set h.forwardCWord h.forwardUnarySubset hidx hc]
    let j := binaryIndex h.forwardUnarySubset hc
    have hbj : binaryLetter h.forwardUnarySubset j = h.forwardCWord.1[idx]'hidx :=
      binaryLetter_binaryIndex h.forwardUnarySubset hc
    have hbl := binaryLetter_forwardUnarySubset_eq h j
    dsimp only at hbl
    have hrank_eq : secondOccRank h.rawPathWord (h.nodeLabel v_idx) =
        secondOccRank h.rawPathWord (h.sortedTreeLeaf ⟨j.1 + 1, by
          have := h.1.reticulations_add_one_le; have := j.2; omega⟩).1.1 :=
      congrArg Fin.val (hget_raw.symm.trans (hbj.symm.trans hbl))
    have hnl_eq : h.nodeLabel v_idx = (h.sortedTreeLeaf ⟨j.1 + 1, by
        have := h.1.reticulations_add_one_le; have := j.2; omega⟩).1.1 :=
      h.isDoubleWord_rawPathWord.secondOccRank_injOn
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v_idx, List.getElem_mem hidx_all, rfl⟩))
        (List.mem_toFinset.mpr (binaryLabel_mem_rawPathWord h (by simp)))
        hrank_eq
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp (List.getElem_mem hidx_all)
    rcases h.isTreeNode_or_isReticulationParent_of_mem_fullInternalPath
        (h.mem_fullInternalPath_of_mem_indexedPath hr) with ht | hp
    · let j₀ := h.junctionEquiv.symm ⟨v_idx, ht⟩
      have hj₀_eq : h.junction j₀.1 j₀.2 = v_idx :=
        Subtype.ext_iff.mp (h.junctionEquiv.apply_symm_apply _)
      have hnl_b : h.nodeLabel v_idx = (h.sortedTreeLeaf j₀.1).1.1 := by
        rw [← hj₀_eq, h.nodeLabel_junction j₀.2]
      rw [hnl_b] at hnl_eq
      have hr_eq : j₀.1 = ⟨j.1 + 1, by
          have := h.1.reticulations_add_one_le; have := j.2; omega⟩ :=
        h.sortedTreeLeaf_injective (Subtype.ext (Subtype.ext hnl_eq))
      have hv_eq : v_idx = h.junction ⟨j.1 + 1, by
          have := h.1.reticulations_add_one_le; have := j.2; omega⟩ (by simp) := by
        rw [← hj₀_eq]
        congr 1
      change (h.junction ⟨j.1 + 1, _⟩ (by simp)).1 = v_idx.1
      exact (congrArg Subtype.val hv_eq).symm
    · exfalso
      rw [h.nodeLabel_of_isReticulationParent hp] at hnl_eq
      have hmem_ret := h.retLeaf_mem_retLeafFinset
        (h.retChild (⟨(h.allIndexedPathVerts[idx]'hidx_all).1, hp⟩ :
          {v : V // IsReticulationParent D v}))
      rw [← h.retParentLabel_def] at hmem_ret
      exact (h.mem_treeLeafFinset_iff_not_mem_retLeafFinset.mp
        (h.sortedTreeLeaf ⟨j.1 + 1, by
          have := h.1.reticulations_add_one_le; have := j.2; omega⟩).2)
        (Subtype.ext hnl_eq.symm ▸ hmem_ret)

private theorem count_allIndexedPathVerts_of_isReticulationParent'
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}}
    (hp : IsReticulationParent D v.1) :
    (by classical exact h.allIndexedPathVerts.count v = 1) := by
  classical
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
    · exact List.count_eq_one_of_mem (h.newInternalPath_nodup i₀) hi₀_mem
    · intro i _ hne
      exact List.count_eq_zero.mpr fun hmem ↦ hne (hi₀_uniq i hmem)
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  change ((List.finRange (n - k)).flatMap h.indexedPath).count v = 1
  rw [List.count_flatMap, ← Fin.sum_univ_def]
  have hpt : ∀ i : Fin (n - k), (h.indexedPath i).count v = (h.newInternalPath i).count v := by
    intro i
    by_cases hi : 0 < i.1
    · rw [h.indexedPath_eq_cons_newInternalPath hi, List.count_cons]
      have hne_j : h.junction i hi ≠ v := fun heq ↦
        ((h.isTreeNode_removedReticulationTree_iff).mp (h.isTreeNode_junction hi)).2 (heq ▸ hp)
      simp only [beq_iff_eq, ite_eq_right_iff, Nat.add_eq_left, one_ne_zero, imp_false]
      exact fun hval ↦ hne_j hval
    · have hi0 : i.1 = 0 := by omega
      rw [h.indexedPath_of_eq_zero hi0, h.newInternalPath_of_eq_zero hi0]
  dsimp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
  exact hsum_new

private theorem isoVert_injective (h : IsOneComponentTreeChildDAG D n k leaf) :
    Function.Injective (isoVert h) := by
  classical
  have hk : k < n := by have := h.1.reticulations_add_one_le; omega
  have hcat : ∀ u : ReconstructedVert n k,
      u = .root ∨ (∃ j, u = .binary j) ∨ (∃ i occ, u = .unary i occ) ∨
        (∃ i, u = .ret i) ∨ (∃ x, u = .leaf x) := by
    intro u
    cases u with
    | root => exact Or.inl rfl
    | binary j => exact Or.inr (Or.inl ⟨j, rfl⟩)
    | unary i occ => exact Or.inr (Or.inr (Or.inl ⟨i, occ, rfl⟩))
    | ret i => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
    | leaf x => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
  have hnode_type : ∀ u : ReconstructedVert n k,
      (u = .root → IsRootNode D (isoVert h u)) ∧
      ((∃ j, u = .binary j) →
        IsTreeNode D (isoVert h u) ∧ ¬ IsReticulationParent D (isoVert h u)) ∧
      ((∃ i occ, u = .unary i occ) →
        IsTreeNode D (isoVert h u) ∧ IsReticulationParent D (isoVert h u)) ∧
      ((∃ i, u = .ret i) → IsReticulationNode D (isoVert h u)) ∧
      ((∃ x, u = .leaf x) → IsLeafNode D (isoVert h u)) := by
    intro u
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact h.1.isRootNode_root
    · rintro ⟨j, rfl⟩
      have htj := h.isTreeNode_junction (i := ⟨j.1 + 1, by omega⟩) (by simp)
      exact h.isTreeNode_removedReticulationTree_iff.mp htj
    · rintro ⟨i, occ, rfl⟩
      obtain ⟨_, hp, _, _⟩ := isoVert_unary_spec h i occ
      have ⟨r, hr, hur⟩ := hp
      exact ⟨h.isTreeNode_of_adj_isReticulationNode hr hur, hp⟩
    · rintro ⟨i, rfl⟩
      simp only [isoVert.eq_5]
      exact (h.retLeafEquiv.symm ⟨h.forwardKTuple i, by
        rw [← h.retLeaves_forwardKTuple]; exact KTuple.mem_retLeaves.mpr ⟨i, rfl⟩⟩).2
    · rintro ⟨x, rfl⟩; simp only [isoVert.eq_6]; exact h.1.isLeafNode_leaf x
  intro u₁ u₂ heq
  rcases hcat u₁ with rfl | ⟨j₁, rfl⟩ | ⟨i₁, occ₁, rfl⟩ | ⟨i₁, rfl⟩ | ⟨x₁, rfl⟩
  · have h1 := (hnode_type .root).1 rfl
    rcases hcat u₂ with rfl | ⟨j₂, rfl⟩ | ⟨i₂, occ₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨x₂, rfl⟩
    · rfl
    · have := ((hnode_type (.binary j₂)).2.1 ⟨j₂, rfl⟩).1.1; rw [← heq] at this; have := h1.1; omega
    · have := ((hnode_type (.unary i₂ occ₂)).2.2.1 ⟨i₂, occ₂, rfl⟩).1.1
      rw [← heq] at this; have := h1.1; omega
    · have := ((hnode_type (.ret i₂)).2.2.2.1 ⟨i₂, rfl⟩).1; rw [← heq] at this; have := h1.1; omega
    · have := ((hnode_type (.leaf x₂)).2.2.2.2 ⟨x₂, rfl⟩).1; rw [← heq] at this; have := h1.1; omega
  · have h1 := (hnode_type (.binary j₁)).2.1 ⟨j₁, rfl⟩
    rcases hcat u₂ with rfl | ⟨j₂, rfl⟩ | ⟨i₂, occ₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨x₂, rfl⟩
    · have := h1.1.1; rw [heq] at this; have := ((hnode_type .root).1 rfl).1; omega
    · have hj_eq := h.junction_injective (i₁ := ⟨j₁.1 + 1, by omega⟩)
        (i₂ := ⟨j₂.1 + 1, by omega⟩) (by simp) (by simp) (Subtype.ext heq)
      have hv_eq : j₁.1 + 1 = j₂.1 + 1 := congrArg Fin.val hj_eq
      congr 1; exact Fin.ext (by omega)
    · exfalso
      exact h1.2 (heq ▸ ((hnode_type (.unary i₂ occ₂)).2.2.1 ⟨i₂, occ₂, rfl⟩).2)
    · have := ((hnode_type (.ret i₂)).2.2.2.1 ⟨i₂, rfl⟩).1
      rw [← heq] at this; have := h1.1.1; omega
    · have := ((hnode_type (.leaf x₂)).2.2.2.2 ⟨x₂, rfl⟩).2
      rw [← heq] at this; have := h1.1.2; omega
  · have h1 := (hnode_type (.unary i₁ occ₁)).2.2.1 ⟨i₁, occ₁, rfl⟩
    rcases hcat u₂ with rfl | ⟨j₂, rfl⟩ | ⟨i₂, occ₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨x₂, rfl⟩
    · have := h1.1.1; rw [heq] at this; have := ((hnode_type .root).1 rfl).1; omega
    · exfalso
      exact ((hnode_type (.binary j₂)).2.1 ⟨j₂, rfl⟩).2 (heq ▸ h1.2)
    · obtain ⟨hlt1, hp1, hcoe1, hlbl1⟩ := isoVert_unary_spec h i₁ occ₁
      obtain ⟨hlt2, hp2, hcoe2, hlbl2⟩ := isoVert_unary_spec h i₂ occ₂
      have hp_eq : (⟨isoVert h (.unary i₁ occ₁), hp1⟩ : {v : V // IsReticulationParent D v}) =
          ⟨isoVert h (.unary i₂ occ₂), hp2⟩ := Subtype.ext heq
      have htau_eq : h.forwardKTuple i₁ = h.forwardKTuple i₂ := by
        rw [← hlbl1, ← hlbl2, hp_eq]
      obtain rfl := h.forwardKTuple.injective htau_eq
      congr 1
      by_contra hne_occ
      let idx1 := if occ₁ then secondOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i₁)
                  else firstOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i₁)
      let idx2 := if occ₂ then secondOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i₁)
                  else firstOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i₁)
      have hv_eq : h.allIndexedPathVerts[idx1]'hlt1 = h.allIndexedPathVerts[idx2]'hlt2 :=
        Subtype.ext (hcoe1.symm.trans (heq.trans hcoe2))
      have hp1' : IsReticulationParent D (h.allIndexedPathVerts[idx1]'hlt1).1 := hcoe1 ▸ hp1
      have hcount1 := count_allIndexedPathVerts_of_isReticulationParent' h hp1'
      have hidx_eq : idx1 = idx2 := by
        by_contra hne_idx
        have h2le : (by classical exact
            2 ≤ h.allIndexedPathVerts.count (h.allIndexedPathVerts[idx1]'hlt1)) := by
          rcases lt_or_gt_of_ne hne_idx with hlt | hgt
          · have hsplit := (List.take_append_drop (idx1 + 1) h.allIndexedPathVerts).symm
            have hcnt := congrArg (List.count (h.allIndexedPathVerts[idx1]'hlt1)) hsplit
            rw [List.count_append] at hcnt
            have hm1 : h.allIndexedPathVerts[idx1]'hlt1 ∈
                h.allIndexedPathVerts.take (idx1 + 1) :=
              List.mem_take_iff_getElem.mpr ⟨idx1, by omega, rfl⟩
            have hm2 : h.allIndexedPathVerts[idx1]'hlt1 ∈
                h.allIndexedPathVerts.drop (idx1 + 1) :=
              List.mem_iff_getElem.mpr ⟨idx2 - (idx1 + 1), by simp; omega, by
                rw [List.getElem_drop, hv_eq]; congr 1; omega⟩
            have c1 := List.count_pos_iff.mpr hm1
            have c2 := List.count_pos_iff.mpr hm2
            omega
          · have hsplit := (List.take_append_drop (idx2 + 1) h.allIndexedPathVerts).symm
            have hcnt := congrArg (List.count (h.allIndexedPathVerts[idx1]'hlt1)) hsplit
            rw [List.count_append] at hcnt
            have hm1 : h.allIndexedPathVerts[idx1]'hlt1 ∈
                h.allIndexedPathVerts.take (idx2 + 1) :=
              List.mem_take_iff_getElem.mpr ⟨idx2, by omega, hv_eq.symm⟩
            have hm2 : h.allIndexedPathVerts[idx1]'hlt1 ∈
                h.allIndexedPathVerts.drop (idx2 + 1) :=
              List.mem_iff_getElem.mpr ⟨idx1 - (idx2 + 1), by simp; omega, by
                rw [List.getElem_drop]; congr 1; omega⟩
            have c1 := List.count_pos_iff.mpr hm1
            have c2 := List.count_pos_iff.mpr hm2
            omega
        omega
      have hlt12 : firstOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i₁) <
          secondOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i₁) :=
        firstOccIdx_lt_secondOccIdx
      cases occ₁ <;> cases occ₂ <;> simp [idx1, idx2] at hne_occ hidx_eq <;> omega
    · have := ((hnode_type (.ret i₂)).2.2.2.1 ⟨i₂, rfl⟩).1
      rw [← heq] at this; have := h1.1.1; omega
    · have := ((hnode_type (.leaf x₂)).2.2.2.2 ⟨x₂, rfl⟩).2
      rw [← heq] at this; have := h1.1.2; omega
  · have h1 := (hnode_type (.ret i₁)).2.2.2.1 ⟨i₁, rfl⟩
    rcases hcat u₂ with rfl | ⟨j₂, rfl⟩ | ⟨i₂, occ₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨x₂, rfl⟩
    · have := h1.1; rw [heq] at this; have := ((hnode_type .root).1 rfl).1; omega
    · have := h1.1; rw [heq] at this
      have := ((hnode_type (.binary j₂)).2.1 ⟨j₂, rfl⟩).1.1; omega
    · have := h1.1; rw [heq] at this
      have := ((hnode_type (.unary i₂ occ₂)).2.2.1 ⟨i₂, occ₂, rfl⟩).1.1; omega
    · simp only [isoVert.eq_5] at heq
      have hsub := h.retLeafEquiv.symm.injective (Subtype.ext heq)
      congr 1; exact h.forwardKTuple.injective (Subtype.ext_iff.mp hsub)
    · have := ((hnode_type (.leaf x₂)).2.2.2.2 ⟨x₂, rfl⟩).1; rw [← heq] at this; have := h1.1; omega
  · have h1 := (hnode_type (.leaf x₁)).2.2.2.2 ⟨x₁, rfl⟩
    rcases hcat u₂ with rfl | ⟨j₂, rfl⟩ | ⟨i₂, occ₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨x₂, rfl⟩
    · have := h1.1; rw [heq] at this; have := ((hnode_type .root).1 rfl).1; omega
    · have := h1.2; rw [heq] at this
      have := ((hnode_type (.binary j₂)).2.1 ⟨j₂, rfl⟩).1.2; omega
    · have := h1.2; rw [heq] at this
      have := ((hnode_type (.unary i₂ occ₂)).2.2.1 ⟨i₂, occ₂, rfl⟩).1.2; omega
    · have := h1.1; rw [heq] at this; have := ((hnode_type (.ret i₂)).2.2.2.1 ⟨i₂, rfl⟩).1; omega
    · simp only [isoVert.eq_6] at heq
      congr 1; exact leaf.injective heq

private theorem isoVert_bijective (h : IsOneComponentTreeChildDAG D n k leaf) :
    Function.Bijective (isoVert h) := by
  have hk : k < n := by have := h.1.reticulations_add_one_le; omega
  exact (Fintype.bijective_iff_injective_and_card (isoVert h)).mpr
    ⟨isoVert_injective h, by rw [card_reconstructedVert hk, h.1.card_verts]⟩

private theorem isoVert_adj_succOfIdx (h : IsOneComponentTreeChildDAG D n k leaf)
    {idx : ℕ} (hidx : idx < h.forwardCWord.1.length) :
    have : k < n := by have := h.1.reticulations_add_one_le; omega
    D.Adj (isoVert h (posVert h.forwardCWord h.forwardUnarySubset idx hidx))
      (isoVert h
        (succOfIdx ‹k < n› h.forwardCWord h.forwardUnarySubset h.forwardKTuple hidx)) := by
  intro hk
  obtain ⟨r, ⟨hr1, hr2⟩, _⟩ := existsUnique_slice hk h.forwardCWord h.forwardUnarySubset hidx
  have hcut1 := rCut_forward_eq_pathStart h r
  have hcut2 : rCut h.forwardCWord h.forwardUnarySubset (r.1 + 1) = pathStart h (r.1 + 1) := by
    by_cases hlast : r.1 + 1 = n - k
    · rw [hlast]; exact rCut_forward_end_eq_pathStart h
    · have hlt : r.1 + 1 < n - k := by omega
      exact rCut_forward_eq_pathStart h ⟨r.1 + 1, hlt⟩
  have hps_succ : pathStart h (r.1 + 1) = pathStart h r.1 + (h.indexedPath r).length :=
    pathStart_succ h r.2
  rw [hcut1] at hr1
  rw [hcut2] at hr2
  have ht_lt : idx - pathStart h r.1 < (h.indexedPath r).length := by omega
  have hidx_eq : pathStart h r.1 + (idx - pathStart h r.1) = idx := by omega
  obtain ⟨hidx_all, hget_t⟩ := getElem_allIndexedPathVerts_of_slice h r ht_lt
  have hleft : isoVert h (posVert h.forwardCWord h.forwardUnarySubset idx hidx) =
      ((h.indexedPath r)[idx - pathStart h r.1]'ht_lt).1 := by
    rw [isoVert_posVert h hidx]
    have h1 : h.allIndexedPathVerts[idx]'(by omega) =
        h.allIndexedPathVerts[pathStart h r.1 + (idx - pathStart h r.1)]'hidx_all := by
      congr 1; exact hidx_eq.symm
    rw [h1, hget_t]
  rw [hleft]
  have hchain_all :
      (h.indexedPath r ++ [h.treeLeafVert r]).IsChain h.removedReticulationTree.Adj := by
    have hch_rv := h.isChain_rootVerts (h.treeLeafVert r)
    rw [h.rootVerts_treeLeafVert_eq_fullInternalPath r, List.isChain_cons] at hch_rv
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · rw [h.indexedPath_of_eq_zero hr0]; exact hch_rv.2
    · obtain ⟨pref, hpref, _⟩ := h.indexedPath_suffix_of_pos hrpos
      rw [hpref, List.append_assoc, List.isChain_append] at hch_rv
      exact hch_rv.2.2.1
  by_cases h2 : idx + 1 < rCut h.forwardCWord h.forwardUnarySubset (r.1 + 1)
  · have hsucc_eq : succOfIdx hk h.forwardCWord h.forwardUnarySubset h.forwardKTuple hidx =
        posVert h.forwardCWord h.forwardUnarySubset (idx + 1)
          (h2.trans_le (rCut_end hk h.forwardCWord h.forwardUnarySubset ▸
            rCut_mono h.forwardCWord h.forwardUnarySubset (show r.1 + 1 ≤ n - k by omega))) := by
      have huniq := existsUnique_slice hk h.forwardCWord h.forwardUnarySubset hidx
      have hr1' : rCut h.forwardCWord h.forwardUnarySubset r.1 ≤ idx := by rw [hcut1]; exact hr1
      have hr2' : idx < rCut h.forwardCWord h.forwardUnarySubset (r.1 + 1) := by
        rw [hcut2]; exact hr2
      have hch : huniq.choose = r := huniq.unique huniq.choose_spec.1 ⟨hr1', hr2'⟩
      have h2' : idx + 1 < rCut h.forwardCWord h.forwardUnarySubset (huniq.choose.1 + 1) := by
        rwa [hch]
      exact dite_eq_left h2'
    rw [hsucc_eq, isoVert_posVert h _]
    have ht1_lt : (idx - pathStart h r.1) + 1 < (h.indexedPath r).length := by omega
    obtain ⟨hidx_all1, hget_t1⟩ := getElem_allIndexedPathVerts_of_slice h r ht1_lt
    have hidx1_eq : idx + 1 = pathStart h r.1 + ((idx - pathStart h r.1) + 1) := by omega
    have hright : (h.allIndexedPathVerts[idx + 1]'(by omega)).1 =
        ((h.indexedPath r)[(idx - pathStart h r.1) + 1]'ht1_lt).1 := by
      simp only [hidx1_eq]
      rw [hget_t1]
    rw [hright, ← h.removedReticulationTree_adj]
    rw [List.isChain_iff_getElem] at hchain_all
    have hstep := hchain_all (idx - pathStart h r.1) (by simp; omega)
    rw [List.getElem_append_left ht_lt, List.getElem_append_left ht1_lt] at hstep
    exact hstep
  · have hsucc_eq : succOfIdx hk h.forwardCWord h.forwardUnarySubset h.forwardKTuple hidx =
        .leaf (treeLeafAt hk h.forwardKTuple r) := by
      have huniq := existsUnique_slice hk h.forwardCWord h.forwardUnarySubset hidx
      have hr1' : rCut h.forwardCWord h.forwardUnarySubset r.1 ≤ idx := by rw [hcut1]; exact hr1
      have hr2' : idx < rCut h.forwardCWord h.forwardUnarySubset (r.1 + 1) := by
        rw [hcut2]; exact hr2
      have hch : huniq.choose = r := huniq.unique huniq.choose_spec.1 ⟨hr1', hr2'⟩
      have h2' : ¬ (idx + 1 < rCut h.forwardCWord h.forwardUnarySubset (huniq.choose.1 + 1)) := by
        rwa [hch]
      exact (dite_eq_right h2').trans
        (congrArg (fun x ↦ ReconstructedVert.leaf (treeLeafAt hk h.forwardKTuple x)) hch)
    rw [hsucc_eq]
    have hleaf_eq : isoVert h (.leaf (treeLeafAt hk h.forwardKTuple r)) =
        (h.treeLeafVert r).1 := by
      simp only [isoVert.eq_6]
      exact congrArg leaf (treeLeafAt_forwardKTuple_eq h r)
    rw [hleaf_eq, ← h.removedReticulationTree_adj]
    rw [List.isChain_iff_getElem] at hchain_all
    have ht_last : idx - pathStart h r.1 = (h.indexedPath r).length - 1 := by omega
    have hstep := hchain_all (idx - pathStart h r.1) (by simp; omega)
    rw [List.getElem_append_left ht_lt, List.getElem_append_right (by omega),
      List.getElem_singleton] at hstep
    exact hstep

private theorem isoVert_map_adj (h : IsOneComponentTreeChildDAG D n k leaf) :
    have : k < n := by have := h.1.reticulations_add_one_le; omega
    ∀ u v : ReconstructedVert n k,
      (reconstructedDAG ‹k < n› h.forwardCWord h.forwardUnarySubset h.forwardKTuple).Adj u v →
        D.Adj (isoVert h u) (isoVert h v) := by
  intro hk u v hadj
  cases u with
  | root =>
      rw [reconstructedDAG_adj_root_out_iff] at hadj
      subst hadj
      have hcut1 : rCut h.forwardCWord h.forwardUnarySubset 1 = pathStart h 1 := by
        by_cases h1 : 1 = n - k
        · rw [h1]; exact rCut_forward_end_eq_pathStart h
        · exact rCut_forward_eq_pathStart h ⟨1, by omega⟩
      have hch_rv := h.isChain_rootVerts (h.treeLeafVert ⟨0, by omega⟩)
      rw [h.rootVerts_treeLeafVert_eq_fullInternalPath ⟨0, by omega⟩, List.isChain_cons] at hch_rv
      by_cases h0 : 0 < rCut h.forwardCWord h.forwardUnarySubset 1
      · rw [dite_eq_left h0, isoVert_posVert h _]
        have hlen_pos : 0 < (h.fullInternalPath ⟨0, by omega⟩).length := by
          rw [← h.indexedPath_of_eq_zero rfl]
          have hps : pathStart h 1 = pathStart h 0 + (h.indexedPath ⟨0, by omega⟩).length :=
            pathStart_succ h (by omega)
          rw [pathStart_zero, Nat.zero_add] at hps
          omega
        obtain ⟨hidx0, hget0⟩ := getElem_allIndexedPathVerts_of_slice h ⟨0, by omega⟩
          (t := 0) (by rwa [h.indexedPath_of_eq_zero rfl])
        have hget0' : h.allIndexedPathVerts[0]'(by simpa [pathStart_zero] using hidx0) =
            (h.fullInternalPath ⟨0, by omega⟩)[0]'hlen_pos := by
          have h1 : h.allIndexedPathVerts[0]'(by simpa [pathStart_zero] using hidx0) =
              h.allIndexedPathVerts[pathStart h 0 + 0]'hidx0 := by
            simp only [pathStart_zero, Nat.zero_add]
          rw [h1, hget0]
          simp [h.indexedPath_of_eq_zero (rfl : (⟨0, by omega⟩ : Fin (n - k)).1 = 0)]
        have h0_eq : (h.allIndexedPathVerts[0]'(by simpa [pathStart_zero] using hidx0)).1 =
            ((h.fullInternalPath ⟨0, by omega⟩)[0]'hlen_pos).1 := congrArg Subtype.val hget0'
        simp only [isoVert.eq_1]
        rw [h0_eq, ← h.removedReticulationTree_adj]
        have hne0 : h.fullInternalPath ⟨0, by omega⟩ ≠ [] := List.length_pos_iff.mp hlen_pos
        have hmem_head : (h.fullInternalPath ⟨0, by omega⟩)[0]'hlen_pos ∈
            (h.fullInternalPath ⟨0, by omega⟩ ++ [h.treeLeafVert ⟨0, by omega⟩]).head? := by
          rw [List.head?_append_of_ne_nil _ hne0, List.head?_eq_some_head hne0,
            Option.mem_def, Option.some.injEq, List.head_eq_getElem]
        exact hch_rv.1 _ hmem_head
      · rw [dite_eq_right h0]
        have hnil : h.fullInternalPath ⟨0, by omega⟩ = [] := by
          rw [← List.length_eq_zero_iff, ← h.indexedPath_of_eq_zero rfl]
          have hps : pathStart h 1 = pathStart h 0 + (h.indexedPath ⟨0, by omega⟩).length :=
            pathStart_succ h (by omega)
          rw [pathStart_zero, Nat.zero_add] at hps
          omega
        have hleaf_eq : isoVert h (.leaf (treeLeafAt hk h.forwardKTuple ⟨0, by omega⟩)) =
            (h.treeLeafVert ⟨0, by omega⟩).1 := by
          simp only [isoVert.eq_6]
          exact congrArg leaf (treeLeafAt_forwardKTuple_eq h ⟨0, by omega⟩)
        simp only [isoVert.eq_1]
        rw [hleaf_eq, ← h.removedReticulationTree_adj]
        refine hch_rv.1 _ ?_
        rw [hnil, List.nil_append, List.head?_singleton]
        simp
  | binary j =>
      rw [reconstructedDAG_adj_binary_out_iff] at hadj
      rcases hadj with rfl | rfl
      · have hpv : isoVert h (.binary j) =
            isoVert h (posVert h.forwardCWord h.forwardUnarySubset
              (firstOccIdx h.forwardCWord.1 (binaryLetter h.forwardUnarySubset j))
              (firstOccIdx_binary_lt h.forwardCWord h.forwardUnarySubset j)) := by
          congr 1
          exact ((posVert_eq_binary_iff h.forwardCWord h.forwardUnarySubset j _ _).mpr
            (Or.inl rfl)).symm
        rw [hpv]
        exact isoVert_adj_succOfIdx h (firstOccIdx_binary_lt h.forwardCWord h.forwardUnarySubset j)
      · have hpv : isoVert h (.binary j) =
            isoVert h (posVert h.forwardCWord h.forwardUnarySubset
              (secondOccIdx h.forwardCWord.1 (binaryLetter h.forwardUnarySubset j))
              (secondOccIdx_binary_lt h.forwardCWord h.forwardUnarySubset j)) := by
          congr 1
          exact ((posVert_eq_binary_iff h.forwardCWord h.forwardUnarySubset j _ _).mpr
            (Or.inr rfl)).symm
        rw [hpv]
        exact isoVert_adj_succOfIdx h (secondOccIdx_binary_lt h.forwardCWord h.forwardUnarySubset j)
  | unary i occ =>
      have hadj' := (reconstructedDAG_adj_unary_out_iff hk h.forwardCWord h.forwardUnarySubset
        h.forwardKTuple i occ v).mp hadj
      rcases hadj' with rfl | rfl
      · let idx := if occ then secondOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i)
                   else firstOccIdx h.forwardCWord.1 (unaryLetter h.forwardUnarySubset i)
        have hidx : idx < h.forwardCWord.1.length := by
          have ha2 := count_forwardCWord h (unaryLetter h.forwardUnarySubset i)
          cases occ
          · exact firstOccIdx_lt_length (by omega)
          · exact secondOccIdx_lt_length (by omega)
        have hpv : isoVert h (.unary i occ) =
            isoVert h (posVert h.forwardCWord h.forwardUnarySubset idx hidx) := by
          congr 1
          exact ((posVert_eq_unary_iff h.forwardCWord h.forwardUnarySubset i occ idx hidx).mpr
            rfl).symm
        rw [hpv]
        exact isoVert_adj_succOfIdx h hidx
      · obtain ⟨_, hp, _, hlbl⟩ := isoVert_unary_spec h i occ
        let ret_v := h.retLeafEquiv.symm ⟨h.forwardKTuple i, by
          rw [← h.retLeaves_forwardKTuple]; exact KTuple.mem_retLeaves.mpr ⟨i, rfl⟩⟩
        have hret_leaf : h.retLeaf ret_v = h.forwardKTuple i :=
          Subtype.ext_iff.mp (h.retLeafEquiv.apply_symm_apply _)
        have hrc : h.retChild ⟨isoVert h (.unary i occ), hp⟩ = ret_v :=
          h.retLeaf_injective (hlbl.trans hret_leaf.symm)
        simp only [isoVert.eq_5]
        change D.Adj (isoVert h (.unary i occ)) ret_v.1
        rw [← hrc]
        exact h.adj_retChild ⟨isoVert h (.unary i occ), hp⟩
  | ret i =>
      rw [reconstructedDAG_adj_ret_out_iff] at hadj
      subst hadj
      let ret_v := h.retLeafEquiv.symm ⟨h.forwardKTuple i, by
        rw [← h.retLeaves_forwardKTuple]; exact KTuple.mem_retLeaves.mpr ⟨i, rfl⟩⟩
      have hret_leaf : h.retLeaf ret_v = h.forwardKTuple i :=
        Subtype.ext_iff.mp (h.retLeafEquiv.apply_symm_apply _)
      simp only [isoVert.eq_5, isoVert.eq_6]
      change D.Adj ret_v.1 (leaf (h.forwardKTuple i))
      rw [← hret_leaf]
      exact h.adj_leaf_retLeaf ret_v
  | leaf x =>
      exact (reconstructedDAG_adj_leaf_out_iff hk h.forwardCWord h.forwardUnarySubset
        h.forwardKTuple x v hadj).elim

private theorem isoVert_outDegree_eq (h : IsOneComponentTreeChildDAG D n k leaf)
    (u : ReconstructedVert n k) :
    have : k < n := by have := h.1.reticulations_add_one_le; omega
    D.outDegree (isoVert h u) =
      (reconstructedDAG ‹k < n› h.forwardCWord
        h.forwardUnarySubset h.forwardKTuple).outDegree u := by
  intro hk
  cases u with
  | root =>
      simp only [isoVert.eq_1]
      change D.outDegree h.1.root = _
      rw [h.1.isRootNode_root.2, (isRootNode_reconstructedDAG_root hk _ _ _).2]
  | binary j =>
      have htj := h.isTreeNode_junction (i := ⟨j.1 + 1, by omega⟩) (by simp)
      simp only [isoVert.eq_2]
      rw [((h.isTreeNode_removedReticulationTree_iff.mp htj).1).2,
        (isTreeNode_reconstructedDAG_binary hk _ _ _ j).2]
  | unary i occ =>
      obtain ⟨_, ⟨r, hr, hur⟩, _, _⟩ := isoVert_unary_spec h i occ
      rw [(h.isTreeNode_of_adj_isReticulationNode hr hur).2,
        (isTreeNode_reconstructedDAG_unary hk _ _ _ i occ).2]
  | ret i =>
      let ret_v := h.retLeafEquiv.symm ⟨h.forwardKTuple i, by
        rw [← h.retLeaves_forwardKTuple]; exact KTuple.mem_retLeaves.mpr ⟨i, rfl⟩⟩
      simp only [isoVert.eq_5]
      change D.outDegree ret_v.1 = _
      rw [ret_v.2.2, (isReticulationNode_reconstructedDAG_ret hk _ _ _ i).2]
  | leaf x =>
      simp only [isoVert.eq_6]
      rw [(h.1.isLeafNode_leaf x).2, (isLeafNode_reconstructedDAG_leaf hk _ _ _ x).2]

private noncomputable def isoOfDAG (h : IsOneComponentTreeChildDAG D n k leaf) :
    have : k < n := by have := h.1.reticulations_add_one_le; omega
    (reconstructedDAG ‹k < n› h.forwardCWord h.forwardUnarySubset h.forwardKTuple).Iso D where
  toEquiv := Equiv.ofBijective (isoVert h) (isoVert_bijective h)
  map_rel_iff' {u v} := by
    have hk : k < n := by have := h.1.reticulations_add_one_le; omega
    let D₁ := reconstructedDAG hk h.forwardCWord h.forwardUnarySubset h.forwardKTuple
    have hsub : isoVert h '' D₁.outNeighborSet u ⊆ D.outNeighborSet (isoVert h u) := by
      rintro _ ⟨w, hw, rfl⟩
      exact isoVert_map_adj h u w hw
    have hcard : (isoVert h '' D₁.outNeighborSet u).ncard =
        (D.outNeighborSet (isoVert h u)).ncard := by
      rw [Set.ncard_image_of_injective _ (isoVert_injective h),
        ← Digraph.outDegree_def, ← Digraph.outDegree_def, isoVert_outDegree_eq h u]
    have heq : isoVert h '' D₁.outNeighborSet u = D.outNeighborSet (isoVert h u) :=
      Set.eq_of_subset_of_ncard_le hsub hcard.ge (Set.toFinite _)
    change D.Adj (isoVert h u) (isoVert h v) ↔ D₁.Adj u v
    rw [← Digraph.mem_outNeighborSet_iff, ← heq, Set.mem_image]
    exact ⟨fun ⟨w, hw, hweq⟩ ↦ (isoVert_injective h hweq) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

end LeftInverseProof

/-- Left-inverse identity for Theorem 1 (`arXiv:2110.03842v1`, Section 2):
applying `inverseMap hk` after `forwardMap` recovers every isomorphism class
`N : OneComponentTreeChildNetwork n k` ($\mathcal{OTC}_{n,k}$). -/
theorem inverseMap_forwardMap {n k : ℕ} (hk : k < n)
    (N : OneComponentTreeChildNetwork n k) :
    inverseMap hk (forwardMap N) = N := by
  refine Quotient.inductionOn N fun A ↦ ?_
  have hmk : ⟦A⟧ = OneComponentTreeChildNetwork.ofDAG A.1.1 A.1.2 A.2 := by
    symm
    change Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid n k) _ =
      Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid n k) A
    rw [Quotient.eq]
    exact ⟨(A.1.1.isoMapEquiv _).symm, fun x ↦ Equiv.symm_apply_apply _ (A.1.2 x)⟩
  rw [hmk, forwardMap_ofDAG, inverseMap_def]
  simp only [IsOneComponentTreeChildDAG.hWordEquiv_forwardHWord]
  exact (OneComponentTreeChildNetwork.ofDAG_eq_iff _ A.2).mpr
    ⟨isoOfDAG A.2, fun x ↦ by
      simp only [reconstructedLeafEmb_apply]
      change isoVert A.2 (.leaf x) = (A.1.2 x)
      simp only [isoVert.eq_6]⟩

end Papers.arxiv_2110_03842
