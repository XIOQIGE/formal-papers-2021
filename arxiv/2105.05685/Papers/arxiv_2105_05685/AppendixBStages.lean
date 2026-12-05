module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.AppendixBState
import Mathlib.Tactic

/-!
# Appendix B Topological Filter Stages (Depth, Parent Signature, AHU)

Verifies the operational Depth, Parent-and-Children-Signature, and AHU equivalence-class filter
stages (plus their Deduction Rule 1 closures) of `runPreprocessing` on the 8-node Appendix B
benchmark trees of Ingels–Azaïs (`arXiv:2105.05685v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.annex_depthFilter_stage`,
  `Papers.arxiv_2105_05685.annex_depthRule1_stage`
- `Papers.arxiv_2105_05685.annex_parentSigFilter_raw_stage`,
  `Papers.arxiv_2105_05685.annex_parentSigFilter_stage`
- `Papers.arxiv_2105_05685.annex_ahuFilter_raw_stage`,
  `Papers.arxiv_2105_05685.annex_ahuFilter_stage`,
  `Papers.arxiv_2105_05685.annex_ahuRule1_stage`,
  `Papers.arxiv_2105_05685.annex_postAHU_state`

## Source correspondence

- Appendix B (`annex:example`, Table 1 Depth / Parents / Equiv. class rows,
  `article.tex:963–978, 1007–1021`) of Ingels–Azaïs (`arXiv:2105.05685v1`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2105_05685

public section

/-! ### 4. Operational Table 1 Stage Lemmas & Public Theorems -/

private lemma refineBagsByKey_perm_of_mem_iff {K : Type*} [DecidableEq K]
    {k₁ k₂ : Fin 8 → K} {st st' : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (href : refineBagsByKey k₁ k₂ st = some st')
    {target : List (Bag (Fin 8) (Fin 8))} (hnd : target.Nodup)
    (hmem : ∀ B', (∃ B ∈ st.bags, ∃ k ∈ B.left.image k₁,
      B'.left = B.left.filter (k₁ · = k) ∧ B'.right = B.right.filter (k₂ · = k)) ↔ B' ∈ target) :
    st'.bags.Perm target :=
  (List.perm_ext_iff_of_nodup (refineBagsByKey_structInv hU.structInv href).bags_nodup hnd).mpr
    fun B' ↦ (refineBagsByKey_mem_bags_iff href B').trans (hmem B')

private lemma annex_applyDepthFilter_eval :
    ∃ st₁, applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState = some st₁ ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st₁ ∧
      st₁.nodeBij = PartialBij.empty ∧ st₁.labelBij = PartialBij.empty ∧
      st₁.bags.Perm (depthRootBag annexTree1 annexTree2 :: annexDepthBags) ∧
      st₁.collections = [] := by
  have hU₀ := initAlgoState_universalConsistent annexLabeledTree1 annexLabeledTree2
    (V₁ := Fin 8) (V₂ := Fin 8) rfl
  obtain ⟨st₁, h1⟩ := Option.ne_none_iff_exists'.mp
    fun h ↦ not_cipherIso_of_applyDepthFilter_eq_none hU₀ h cipherIso_annexLabeledTree
  have h1' := h1; rw [applyDepthFilter_def, annexLabeledTree1_toRootedTree,
    annexLabeledTree2_toRootedTree] at h1'
  have hnd : ([depthRootBag annexTree1 annexTree2, annexDepthBag1, annexDepthBag2] :
      List (Bag (Fin 8) (Fin 8))).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    refine ⟨⟨bag_ne_of_left_ne
          (by rw [depthRootBag_left, annexTree1_root, annexDepthBag1_left]; decide),
        bag_ne_of_left_ne
          (by rw [depthRootBag_left, annexTree1_root, annexDepthBag2_left]; decide)⟩,
      bag_ne_of_left_ne (by rw [annexDepthBag1_left, annexDepthBag2_left]; decide)⟩
  have hperm := refineBagsByKey_perm_of_mem_iff hU₀ h1' hnd fun B' ↦ by
    simp only [initAlgoState_bags, exists_eq_left, annexInitBag_eq, annexInitBag_left,
      annexInitBag_right, Finset.mem_image, Finset.mem_univ, true_and, List.mem_cons,
      List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨k, ⟨u, hk⟩, hL, hR⟩
      have hkd : k = 0 ∨ k = 1 ∨ k = 2 := by
        rw [(annexNodeDepth_values u).1] at hk; split_ifs at hk <;> simp [← hk]
      have hL' := hL.trans (annexNodeDepth_filter1 k hkd)
      have hR' := hR.trans (annexNodeDepth_filter2 k hkd)
      rcases hkd with rfl | rfl | rfl
      · exact Or.inl (Bag.ext (by simpa using hL') (by simpa using hR'))
      · exact Or.inr (Or.inl (Bag.ext (by simpa [annexDepthBag1_left] using hL')
          (by simpa [annexDepthBag1_right] using hR')))
      · exact Or.inr (Or.inr (Bag.ext (by simpa [annexDepthBag2_left] using hL')
          (by simpa [annexDepthBag2_right] using hR')))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, ⟨0, (annexNodeDepth_values 0).1⟩,
          by simpa [depthRootBag_left,
            annexTree1_root] using (annexNodeDepth_filter1 0 (.inl rfl)).symm,
          by simpa [depthRootBag_right,
            annexTree2_root] using (annexNodeDepth_filter2 0 (.inl rfl)).symm⟩
      · exact ⟨1, ⟨1, (annexNodeDepth_values 1).1⟩,
          by simpa [annexDepthBag1_left] using (annexNodeDepth_filter1 1 (.inr (.inl rfl))).symm,
          by simpa [annexDepthBag1_right] using (annexNodeDepth_filter2 1 (.inr (.inl rfl))).symm⟩
      · exact ⟨2, ⟨4, (annexNodeDepth_values 4).1⟩,
          by simpa [annexDepthBag2_left] using (annexNodeDepth_filter1 2 (.inr (.inr rfl))).symm,
          by simpa [annexDepthBag2_right] using (annexNodeDepth_filter2 2 (.inr (.inr rfl))).symm⟩
  rw [← annexDepthBags_def] at hperm
  exact ⟨st₁, h1, applyDepthFilter_universalConsistent hU₀ h1,
    (applyDepthFilter_nodeBij h1).trans (initAlgoState_nodeBij rfl),
    (applyDepthFilter_labelBij h1).trans (initAlgoState_labelBij rfl), hperm,
    (applyDepthFilter_collections h1).trans (initAlgoState_collections rfl)⟩

/-- Operational Depth filter stage starting from `initAlgoState`:
produces `st₁` whose bags are a permutation of `[depthRootBag, annexDepthBag1, annexDepthBag2]`,
with `searchSpaceCard st₁.bags st₁.collections = 144` and
`0 < logRatio annexTree1 st₁.bags st₁.collections`. -/
theorem annex_depthFilter_stage :
    let st₀ := initAlgoState (α₁ := Latin3) (α₂ := Greek3) (V₁ := Fin 8) (V₂ := Fin 8) rfl
    ∃ st₁, applyDepthFilter annexLabeledTree1 annexLabeledTree2 st₀ = some st₁ ∧
      st₁.nodeBij = PartialBij.empty ∧ st₁.labelBij = PartialBij.empty ∧
      st₁.bags.Perm (depthRootBag annexTree1 annexTree2 :: annexDepthBags) ∧
      st₁.collections = [] ∧ searchSpaceCard st₁.bags st₁.collections = 144 ∧
      0 < logRatio annexTree1 st₁.bags st₁.collections := by
  obtain ⟨st₁, h1, _, hnb, hlb, hperm, hcol⟩ := annex_applyDepthFilter_eval
  have hcard : searchSpaceCard st₁.bags st₁.collections = 144 := by
    rw [hcol, searchSpaceCard_perm_bags hperm [],
      searchSpaceCard_cons_of_size_eq_one (depthRootBag_size annexTree1 annexTree2) _ [],
      searchSpaceCard_annexDepthBags]
  exact ⟨st₁, h1, hnb, hlb, hperm, hcol, hcard,
    by rw [logRatio_pos_iff, hcard, nbIsom_annexTree1]; decide⟩

private lemma annex_postDepth_state :
    ∃ st₁ st₁', applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState = some st₁ ∧
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₁ = some st₁' ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st₁' ∧
      st₁'.nodeBij = annexAfterDepthNodePartialBij ∧
      st₁'.labelBij = annexAfterDepthLabelPartialBij ∧
      st₁'.bags.Perm annexDepthBags ∧ st₁'.collections = [] := by
  obtain ⟨st₁, h1, hU₁, hnb, hlb, hperm₁, hcol₁⟩ := annex_applyDepthFilter_eval
  obtain ⟨st₁', hloop, hU₁', hdom', hldom', hperm_d, hcol'⟩ :=
    applyRule1Loop_one_singleton_step hU₁ hcol₁ (u := 0) (v := 0) (by simp [annexEquiv1_apply])
      (by rw [hnb, PartialBij.empty_dom]; simp) (depthRootBag annexTree1 annexTree2) annexDepthBags
      hperm₁ (by simp) (by simp)
      (fun B hB ↦ by
        rw [annexDepthBags_def, List.mem_cons, List.mem_singleton] at hB
        rcases hB with rfl | rfl <;> simp [annexDepthBag1_left, annexDepthBag2_left])
      (fun B hB ↦ by
        rw [annexDepthBags_def, List.mem_cons, List.mem_singleton] at hB
        rcases hB with rfl | rfl <;> simp [annexDepthBag1_left, annexDepthBag2_left])
      (Or.inl (by simp)) (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
      (fun B hB ↦ by
        rw [annexDepthBags_def, List.mem_cons, List.mem_singleton] at hB
        rw [annexTree1_children_val 0, annexTree2_children_val 0]
        rcases hB with rfl | rfl
        · left; simp
        · right; simp [annexDepthBag2_left, annexDepthBag2_right])
  exact ⟨st₁, st₁', h1, hloop, hU₁',
    (by
      rw [annexAfterDepthNodePartialBij_def]
      exact annexNodeBij_eq_of_dom hU₁'
        (by rw [hdom', hnb, PartialBij.empty_dom, insert_empty_eq])),
    (by
      rw [annexAfterDepthLabelPartialBij_def]
      exact annexLabelBij_eq_of_dom hU₁'
        (by rw [hldom', hlb, PartialBij.empty_dom, insert_empty_eq, annexLabel1_vals.1])),
    hperm_d, hcol'⟩

/-- Deduction Rule 1 stage after the Depth filter: maps `(0, 0)` (`B ↦ β`) and leaves
`annexDepthBags`. -/
theorem annex_depthRule1_stage {st₁ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (h1 : applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState = some st₁) :
    ∃ st₁', applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₁ = some st₁' ∧
      st₁'.nodeBij = annexAfterDepthNodePartialBij ∧
        st₁'.labelBij = annexAfterDepthLabelPartialBij ∧
      st₁'.bags.Perm annexDepthBags ∧ st₁'.collections = [] ∧
      searchSpaceCard st₁'.bags st₁'.collections = 144 ∧
      0 < logRatio annexTree1 st₁'.bags st₁'.collections := by
  obtain ⟨st₀', st₁', h1', hr1, _, hnb', hlb', hperm', hcol'⟩ := annex_postDepth_state
  obtain rfl : st₁ = st₀' := Option.some.inj (h1.symm.trans h1')
  have hcard : searchSpaceCard st₁'.bags st₁'.collections = 144 := by
    rw [hcol', searchSpaceCard_perm_bags hperm' [], searchSpaceCard_annexDepthBags]
  exact ⟨st₁', hr1, hnb', hlb', hperm', hcol', hcard,
    by rw [logRatio_pos_iff, hcard, nbIsom_annexTree1]; decide⟩

private lemma parentSig_filter_on_bag {B : Bag (Fin 8) (Fin 8)}
    (hB : B = depthRootBag annexTree1 annexTree2 ∨ B ∈ annexDepthBags) :
    ∀ k ∈ B.left.image (fun u ↦ annexTree1.childrenSig (annexTree1.parent u)),
      B.left.filter (fun u ↦ annexTree1.childrenSig (annexTree1.parent u) = k) = B.left ∧
        B.right.filter (fun v ↦ annexTree2.childrenSig (annexTree2.parent v) = k) = B.right := by
  intro k hk; rcases hB with rfl | hBdepth
  · simp only [depthRootBag_left, annexTree1_root, Finset.image_singleton, Finset.mem_singleton,
      annexTree1_parent, annexParent1_apply] at hk; subst hk
    exact ⟨by ext u; simp only [depthRootBag_left, annexTree1_root, Finset.mem_filter,
        Finset.mem_singleton, and_iff_left_iff_imp]; intro hu; subst hu; simp [annexParent1_apply],
      by ext v; simp only [depthRootBag_right, annexTree2_root, Finset.mem_filter,
        Finset.mem_singleton, and_iff_left_iff_imp]; intro hv; subst hv
         simp [annexParent2_apply, annexChildrenSig_root_eq]⟩
  · rw [annexDepthBags_def, List.mem_cons, List.mem_singleton] at hBdepth
    rcases hBdepth with rfl | rfl
    · simp only [annexDepthBag1_left, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at hk
      have hkeq : k = annexTree1.childrenSig 0 := by
        rcases hk with ⟨u, rfl | rfl | rfl, rfl⟩ <;> simp [annexParent1_apply]
      subst hkeq
      exact ⟨by ext x; simp only [annexDepthBag1_left, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, annexTree1_parent, annexParent1_apply]; fin_cases x <;> simp,
        (by
          ext y
          simp only [annexDepthBag1_right, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, annexTree2_parent, annexParent2_apply, annexChildrenSig_root_eq]
          fin_cases y <;> simp)⟩
    · obtain ⟨hs12, hs13, hs21, hs22⟩ := annex_parent_childrenSig_eq
      simp only [annexDepthBag2_left, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hk
      have hkeq : k = {.node [], .node []} := by
        rcases hk with ⟨u, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [annexParent1_apply, hs12, hs13]
      subst hkeq
      exact ⟨(by
          ext x
          simp only [annexDepthBag2_left, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, annexTree1_parent, annexParent1_apply]
          fin_cases x <;> simp [hs12, hs13]),
        (by
          ext y
          simp only [annexDepthBag2_right, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, annexTree2_parent, annexParent2_apply]
          fin_cases y <;> simp [hs21, hs22])⟩

private lemma annex_applyParentSigFilter_of_sub {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hsub : ∀ B ∈ st.bags, B = depthRootBag annexTree1 annexTree2 ∨ B ∈ annexDepthBags) :
    ∃ st₂, applyParentSigFilter annexLabeledTree1 annexLabeledTree2 st = some st₂ ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st₂ ∧
      st₂.nodeBij = st.nodeBij ∧ st₂.labelBij = st.labelBij ∧
      st₂.bags.Perm st.bags ∧ st₂.collections = st.collections := by
  obtain ⟨st₂, h2⟩ := Option.ne_none_iff_exists'.mp
    fun h ↦ not_cipherIso_of_applyParentSigFilter_eq_none hU h cipherIso_annexLabeledTree
  have h2' := h2
  rw [applyParentSigFilter_def, annexLabeledTree1_toRootedTree,
    annexLabeledTree2_toRootedTree] at h2'
  have hperm := refineBagsByKey_perm_of_mem_iff hU h2' hU.structInv.bags_nodup fun B' ↦
    ⟨fun ⟨B, hB, k, hk, hL, hR⟩ ↦
        have hfr := parentSig_filter_on_bag (hsub B hB) k hk
        Bag.ext (hL.trans hfr.1) (hR.trans hfr.2) ▸ hB,
      fun hB' ↦ by
        obtain ⟨u, hu⟩ := B'.nonempty_left
        have hk := Finset.mem_image_of_mem (fun x ↦ annexTree1.childrenSig (annexTree1.parent x)) hu
        have hfr := parentSig_filter_on_bag (hsub B' hB') _ hk
        exact ⟨B', hB', _, hk, hfr.1.symm, hfr.2.symm⟩⟩
  exact ⟨st₂, h2, applyParentSigFilter_universalConsistent hU h2,
    applyParentSigFilter_nodeBij h2, applyParentSigFilter_labelBij h2,
    hperm, applyParentSigFilter_collections h2⟩

/-- Operational Parents-and-children-signature filter stage directly on the post-Depth filter
state `st₁`: leaves all bags unchanged up to permutation (`searchSpaceCard = 144`). -/
theorem annex_parentSigFilter_raw_stage {st₁ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (h1 : applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState = some st₁) :
    ∃ st₂, applyParentSigFilter annexLabeledTree1 annexLabeledTree2 st₁ = some st₂ ∧
      st₂.nodeBij = st₁.nodeBij ∧ st₂.labelBij = st₁.labelBij ∧
      st₂.bags.Perm st₁.bags ∧ st₂.collections = [] ∧
      searchSpaceCard st₂.bags st₂.collections = 144 ∧
      0 < logRatio annexTree1 st₂.bags st₂.collections := by
  obtain ⟨st₀', h1', hU₁, _, _, hperm₁, hcol₁⟩ := annex_applyDepthFilter_eval
  obtain rfl : st₁ = st₀' := Option.some.inj (h1.symm.trans h1')
  obtain ⟨st₂, h2, _, hnb, hlb, hperm₂, hcol₂⟩ :=
    annex_applyParentSigFilter_of_sub hU₁ fun B hB ↦ List.mem_cons.mp (hperm₁.mem_iff.mp hB)
  have hcol_eq : st₂.collections = [] := hcol₂.trans hcol₁
  have hcard : searchSpaceCard st₂.bags st₂.collections = 144 := by
    rw [hcol_eq, searchSpaceCard_perm_bags (hperm₂.trans hperm₁) [],
      searchSpaceCard_cons_of_size_eq_one (depthRootBag_size annexTree1 annexTree2) _ [],
      searchSpaceCard_annexDepthBags]
  exact ⟨st₂, h2, hnb, hlb, hperm₂, hcol_eq, hcard,
    by rw [logRatio_pos_iff, hcard, nbIsom_annexTree1]; decide⟩

private lemma annex_postParentSig_state :
    ∃ st₁' st₂,
      (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
        applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₁' ∧
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 st₁' = some st₂ ∧
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₂ = some st₂ ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st₂ ∧
      st₂.nodeBij = annexAfterDepthNodePartialBij ∧
      st₂.labelBij = annexAfterDepthLabelPartialBij ∧
      st₂.bags.Perm st₁'.bags ∧ st₂.bags.Perm annexDepthBags ∧ st₂.collections = [] := by
  obtain ⟨st₁, st₁', h1, hr1, hU₁', hnb', hlb', hperm', hcol'⟩ := annex_postDepth_state
  obtain ⟨st₂, h2, hU₂, hnb₂, hlb₂, hperm₂, hcol₂⟩ :=
    annex_applyParentSigFilter_of_sub hU₁' fun B hB ↦ Or.inr (hperm'.mem_iff.mp hB)
  have hperm_d : st₂.bags.Perm annexDepthBags := hperm₂.trans hperm'
  have hfind : findSingletonBag st₂.bags = none := by
    rw [findSingletonBag_eq_none_iff]; intro B hB
    have hm := hperm_d.mem_iff.mp hB; rw [annexDepthBags_def, List.mem_cons,
      List.mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp [annexDepthBag1_left, annexDepthBag2_left]
  exact ⟨st₁', st₂, Option.bind_eq_some_iff.mpr ⟨st₁, h1, hr1⟩, h2,
    by rw [applyRule1Loop_def, hfind], hU₂, hnb₂.trans hnb', hlb₂.trans hlb',
    hperm₂, hperm_d, hcol₂.trans hcol'⟩

/-- Operational Parents-and-children-signature filter stage inside `runPreprocessing` (on `st₁'`
after Depth + Rule 1): `st₂.bags.Perm st₁'.bags`, `applyRule1Loop ... st₂ = some st₂`, and
`searchSpaceCard st₂.bags st₂.collections = 144`. -/
theorem annex_parentSigFilter_stage {st₁' : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hpre : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₁') :
    ∃ st₂, applyParentSigFilter annexLabeledTree1 annexLabeledTree2 st₁' = some st₂ ∧
      st₂.nodeBij = annexAfterDepthNodePartialBij ∧
      st₂.labelBij = annexAfterDepthLabelPartialBij ∧
      st₂.bags.Perm st₁'.bags ∧ st₂.bags.Perm annexDepthBags ∧ st₂.collections = [] ∧
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₂ = some st₂ ∧
      searchSpaceCard st₂.bags st₂.collections = 144 ∧
      0 < logRatio annexTree1 st₂.bags st₂.collections := by
  obtain ⟨st₁₀, st₂, hpre₁, h2, hr2, _, hnb, hlb, hperm, hperm_d, hcol⟩ := annex_postParentSig_state
  obtain rfl : st₁' = st₁₀ := Option.some.inj (hpre.symm.trans hpre₁)
  have hcard : searchSpaceCard st₂.bags st₂.collections = 144 := by
    rw [hcol, searchSpaceCard_perm_bags hperm_d [], searchSpaceCard_annexDepthBags]
  exact ⟨st₂, h2, hnb, hlb, hperm, hperm_d, hcol, hr2, hcard,
    by rw [logRatio_pos_iff, hcard, nbIsom_annexTree1]; decide⟩

private lemma ahu_filter_on_root_or_bag2 :
    (∀ k ∈ ({0} : Finset (Fin 8)).image annexTree1.ahuClass,
      ({0} : Finset (Fin 8)).filter (fun u ↦ annexTree1.ahuClass u = k) = {0} ∧
        ({0} : Finset (Fin 8)).filter (fun v ↦ annexTree2.ahuClass v = k) = {0}) ∧
    (∀ k ∈ annexDepthBag2.left.image annexTree1.ahuClass,
      annexDepthBag2.left.filter (fun u ↦ annexTree1.ahuClass u = k) = annexDepthBag2.left ∧
        annexDepthBag2.right.filter (fun v ↦ annexTree2.ahuClass v = k) =
          annexDepthBag2.right) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left] at hk; subst hk
    exact ⟨by ext u; fin_cases u <;> simp, by ext v; fin_cases v <;> simp [ahuClass_root_eq]⟩
  · obtain ⟨_, h14, h15, h16, h17, _, _, _, h24, h25, h26, h27, _, _⟩ := annex_ahuClass_values
    simp only [annexDepthBag2_left, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hk
    have hkeq : k = .node [] := by
      rcases hk with ⟨u, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [h14, h15, h16, h17]
    subst hkeq
    exact ⟨by ext x; simp only [annexDepthBag2_left, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases x <;> simp [h14, h15, h16, h17],
      by ext y; simp only [annexDepthBag2_right, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases y <;> simp [h24, h25, h26, h27]⟩

private lemma annex_applyAHUFilter_of_sub {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hmem1 : annexDepthBag1 ∈ st.bags) (hmem2 : annexDepthBag2 ∈ st.bags)
    (hsub : ∀ B ∈ st.bags,
      B = depthRootBag annexTree1 annexTree2 ∨ B = annexDepthBag1 ∨ B = annexDepthBag2) :
    ∃ st₃, applyAHUFilter annexLabeledTree1 annexLabeledTree2 st = some st₃ ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st₃ ∧
      st₃.nodeBij = st.nodeBij ∧ st₃.labelBij = st.labelBij ∧
      st₃.collections = st.collections ∧
      (∀ B', B' ∈ st₃.bags ↔
        (B' = depthRootBag annexTree1 annexTree2 ∧ depthRootBag annexTree1 annexTree2 ∈ st.bags) ∨
        B' ∈ annexEquivLeafBag :: annexEquivBags) := by
  obtain ⟨st₃, h3⟩ := Option.ne_none_iff_exists'.mp
    fun h ↦ not_cipherIso_of_applyAHUFilter_eq_none hU h cipherIso_annexLabeledTree
  obtain ⟨h11, _, _, _, _, h12, h13, _, _, _, _, _, _, _⟩ := annex_ahuClass_values
  obtain ⟨_, _, hsL1, hsR1, hsLR1, hsRR1⟩ := annex_ahuClassSlice_eq
  have hmem : ∀ B', B' ∈ st₃.bags ↔
      (B' = depthRootBag annexTree1 annexTree2 ∧ depthRootBag annexTree1 annexTree2 ∈ st.bags) ∨
      B' ∈ annexEquivLeafBag :: annexEquivBags := fun B' ↦ by
    have h3' := h3; rw [applyAHUFilter_def, annexLabeledTree1_toRootedTree,
      annexLabeledTree2_toRootedTree] at h3'
    rw [refineBagsByKey_mem_bags_iff h3' B', List.mem_cons, annexEquivBags_def, List.mem_cons,
      List.mem_singleton]
    constructor
    · rintro ⟨B, hB, k, hk, hL, hR⟩; rcases hsub B hB with rfl | rfl | rfl
      · rw [depthRootBag_left, annexTree1_root] at hk hL
        rw [depthRootBag_right, annexTree2_root] at hR
        have hfr := ahu_filter_on_root_or_bag2.1 k hk
        exact Or.inl ⟨Bag.ext (by rw [depthRootBag_left, annexTree1_root]; exact hL.trans hfr.1)
          (by rw [depthRootBag_right, annexTree2_root]; exact hR.trans hfr.2), hB⟩
      · simp only [annexDepthBag1_left, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at hk
        rcases hk with ⟨u, rfl | rfl | rfl, rfl⟩
        · rw [h11] at hL hR; right; left
          exact Bag.ext (by rw [hL, annexEquivLeafBag_left, ← hsL1, ahuClassSlice_def])
            (by rw [hR, annexEquivLeafBag_right, ← hsR1, ahuClassSlice_def])
        · rw [h12] at hL hR; right; right; left
          exact Bag.ext (by rw [hL, annexEquivBagRed_left, ← hsLR1, ahuClassSlice_def])
            (by rw [hR, annexEquivBagRed_right, ← hsRR1, ahuClassSlice_def])
        · rw [h13] at hL hR; right; right; left
          exact Bag.ext (by rw [hL, annexEquivBagRed_left, ← hsLR1, ahuClassSlice_def])
            (by rw [hR, annexEquivBagRed_right, ← hsRR1, ahuClassSlice_def])
      · have hfr := ahu_filter_on_root_or_bag2.2 k hk
        right; right; right; exact Bag.ext (hL.trans hfr.1) (hR.trans hfr.2)
    · rintro (⟨rfl, hBroot⟩ | rfl | rfl | rfl)
      · have hk : annexTree1.ahuClass 0 ∈ ({0} : Finset (Fin 8)).image annexTree1.ahuClass :=
          Finset.mem_image_of_mem _ (Finset.mem_singleton_self 0)
        have hfr := ahu_filter_on_root_or_bag2.1 _ hk
        exact ⟨depthRootBag annexTree1 annexTree2, hBroot, annexTree1.ahuClass 0,
          by simp, by simpa using hfr.1.symm, by simpa using hfr.2.symm⟩
      · exact ⟨annexDepthBag1, hmem1, .node [],
          Finset.mem_image.mpr ⟨1, by simp [annexDepthBag1_left], h11⟩,
          by rw [annexEquivLeafBag_left, ← hsL1, ahuClassSlice_def],
          by rw [annexEquivLeafBag_right, ← hsR1, ahuClassSlice_def]⟩
      · exact ⟨annexDepthBag1, hmem1, .node [.node [], .node []],
          Finset.mem_image.mpr ⟨2, by simp [annexDepthBag1_left], h12⟩,
          by rw [annexEquivBagRed_left, ← hsLR1, ahuClassSlice_def],
          by rw [annexEquivBagRed_right, ← hsRR1, ahuClassSlice_def]⟩
      · have hk' : annexTree1.ahuClass 4 ∈ annexDepthBag2.left.image annexTree1.ahuClass :=
          Finset.mem_image_of_mem _ (by simp [annexDepthBag2_left])
        have hfr := ahu_filter_on_root_or_bag2.2 _ hk'
        exact ⟨annexDepthBag2, hmem2, annexTree1.ahuClass 4, hk', hfr.1.symm, hfr.2.symm⟩
  exact ⟨st₃, h3, applyAHUFilter_universalConsistent hU h3, applyAHUFilter_nodeBij h3,
    applyAHUFilter_labelBij h3, applyAHUFilter_collections h3, hmem⟩

private lemma annex_equiv_nodup :
    ([depthRootBag annexTree1 annexTree2, annexEquivLeafBag, annexEquivBagRed, annexDepthBag2] :
      List (Bag (Fin 8) (Fin 8))).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil,
    not_false_eq_true, and_true, not_or]
  refine ⟨⟨bag_ne_of_left_ne
        (by rw [depthRootBag_left, annexTree1_root, annexEquivLeafBag_left]; decide),
      bag_ne_of_left_ne
        (by rw [depthRootBag_left, annexTree1_root, annexEquivBagRed_left]; decide),
      bag_ne_of_left_ne
        (by rw [depthRootBag_left, annexTree1_root, annexDepthBag2_left]; decide)⟩,
    ⟨bag_ne_of_left_ne (by rw [annexEquivLeafBag_left, annexEquivBagRed_left]; decide),
      bag_ne_of_left_ne (by rw [annexEquivLeafBag_left, annexDepthBag2_left]; decide)⟩,
    bag_ne_of_left_ne (by rw [annexEquivBagRed_left, annexDepthBag2_left]; decide)⟩

/-- Operational AHU equivalence-class filter stage directly on the post-ParentSig state `st₂`
(containing `{0}` and `annexDepthBags`): yields a permutation of
`depthRootBag :: annexEquivLeafBag :: annexEquivBags`, with `searchSpaceCard = 48`. -/
theorem annex_ahuFilter_raw_stage {st₂ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hpre : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2) = some st₂) :
    ∃ st₃, applyAHUFilter annexLabeledTree1 annexLabeledTree2 st₂ = some st₃ ∧
      st₃.nodeBij = st₂.nodeBij ∧ st₃.labelBij = st₂.labelBij ∧
      st₃.bags.Perm (depthRootBag annexTree1 annexTree2 :: annexEquivLeafBag :: annexEquivBags) ∧
      st₃.collections = [] ∧ searchSpaceCard st₃.bags st₃.collections = 48 ∧
      0 < logRatio annexTree1 st₃.bags st₃.collections := by
  obtain ⟨st₁, h1, h2⟩ := Option.bind_eq_some_iff.mp hpre
  obtain ⟨st₀', h1', hU₁, _, _, hperm₁, hcol₁⟩ := annex_applyDepthFilter_eval
  obtain rfl : st₁ = st₀' := Option.some.inj (h1.symm.trans h1')
  obtain ⟨st₂', h2', hU₂, _, _, hperm₂, hcol₂⟩ :=
    annex_applyParentSigFilter_of_sub hU₁ fun B hB ↦ List.mem_cons.mp (hperm₁.mem_iff.mp hB)
  obtain rfl : st₂ = st₂' := Option.some.inj (h2.symm.trans h2')
  have hperm12 := hperm₂.trans hperm₁
  have hmemRoot : depthRootBag annexTree1 annexTree2 ∈ st₂.bags := hperm12.mem_iff.mpr (by simp)
  obtain ⟨st₃, h3, hU₃, hnb, hlb, hcol₃, hmem⟩ :=
    annex_applyAHUFilter_of_sub hU₂ (hperm12.mem_iff.mpr (by simp [annexDepthBags_def]))
      (hperm12.mem_iff.mpr (by simp [annexDepthBags_def])) fun B hB ↦ by
        have hm := hperm12.mem_iff.mp hB
        rw [List.mem_cons, annexDepthBags_def, List.mem_cons, List.mem_singleton] at hm; tauto
  have hperm₃ := (List.perm_ext_iff_of_nodup hU₃.structInv.bags_nodup annex_equiv_nodup).mpr
    fun B' ↦ by
      rw [hmem B']; simp only [hmemRoot, and_true, List.mem_cons, List.mem_nil_iff, or_false,
        annexEquivBags_def]
  rw [← annexEquivBags_def] at hperm₃
  have hcol_eq : st₃.collections = [] := hcol₃.trans (hcol₂.trans hcol₁)
  have hcard : searchSpaceCard st₃.bags st₃.collections = 48 := by
    rw [hcol_eq, searchSpaceCard_perm_bags hperm₃ [],
      searchSpaceCard_cons_of_size_eq_one (depthRootBag_size annexTree1 annexTree2) _ [],
      searchSpaceCard_cons_of_size_eq_one (by rw [Bag.size_def, annexEquivLeafBag_left]; decide)
        _ [], searchSpaceCard_annexEquivBags]
  exact ⟨st₃, h3, hnb, hlb, hperm₃, hcol_eq, hcard,
    by rw [logRatio_pos_iff, hcard, nbIsom_annexTree1]; decide⟩

/-- Combined post-AHU operational state invariant used by the Labels stage in
`AppendixBTrace`. -/
theorem annex_postAHU_state :
    ∃ st₂ st₃ st₃',
      (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
        applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
        applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
        applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₂ ∧
      applyAHUFilter annexLabeledTree1 annexLabeledTree2 st₂ = some st₃ ∧
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₃ = some st₃' ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st₃' ∧
      st₃.nodeBij = annexAfterDepthNodePartialBij ∧
      st₃.labelBij = annexAfterDepthLabelPartialBij ∧
      st₃.bags.Perm (annexEquivLeafBag :: annexEquivBags) ∧ st₃.collections = [] ∧
      st₃'.nodeBij = annexAfterEquivNodePartialBij ∧
      st₃'.labelBij = annexAfterEquivLabelPartialBij ∧
      st₃'.bags.Perm annexEquivBags ∧ st₃'.collections = [] := by
  obtain ⟨st₁', st₂, hpre₁, h2, hr2, hU₂, hnb₂, hlb₂, _, hperm_d, hcol₂⟩ :=
    annex_postParentSig_state
  have hnotRoot : depthRootBag annexTree1 annexTree2 ∉ st₂.bags := fun hm ↦ by
    have hm' := hperm_d.mem_iff.mp hm; rw [annexDepthBags_def, List.mem_cons,
      List.mem_singleton] at hm'
    rcases hm' with heq | heq <;>
      exact bag_ne_of_left_ne (by simp only [depthRootBag_left, annexTree1_root,
        annexDepthBag1_left, annexDepthBag2_left]; decide) heq
  obtain ⟨st₃, h3, hU₃, hnb₃, hlb₃, hcol₃, hmem⟩ :=
    annex_applyAHUFilter_of_sub hU₂ (hperm_d.mem_iff.mpr (by simp [annexDepthBags_def]))
      (hperm_d.mem_iff.mpr (by simp [annexDepthBags_def])) fun B hB ↦ by
        have hm := hperm_d.mem_iff.mp hB
        rw [annexDepthBags_def, List.mem_cons, List.mem_singleton] at hm; exact Or.inr hm
  have hperm₃ := (List.perm_ext_iff_of_nodup hU₃.structInv.bags_nodup
    (List.nodup_cons.mp annex_equiv_nodup).2).mpr fun B' ↦ by
      rw [hmem B']; simp only [hnotRoot, and_false, false_or, annexEquivBags_def, List.mem_cons,
        List.mem_nil_iff, or_false]
  rw [← annexEquivBags_def] at hperm₃
  have hcol₃' := hcol₃.trans hcol₂; have hnb₃' := hnb₃.trans hnb₂; have hlb₃' := hlb₃.trans hlb₂
  obtain ⟨st₃', hr3, hU₃', hdom', hldom', hperm_eqv, hcol'⟩ :=
    applyRule1Loop_one_singleton_step hU₃ hcol₃' (u := 1) (v := 3) (by simp [annexEquiv1_apply])
      (by rw [hnb₃', annexAfterDepthNodePartialBij_dom]; decide)
      annexEquivLeafBag annexEquivBags hperm₃ annexEquivLeafBag_left annexEquivLeafBag_right
      (fun B hB ↦ by
        rw [annexEquivBags_def, List.mem_cons, List.mem_singleton] at hB
        rcases hB with rfl | rfl <;> simp [annexEquivBagRed_left, annexDepthBag2_left])
      (fun B hB ↦ by
        rw [annexEquivBags_def, List.mem_cons, List.mem_singleton] at hB
        rcases hB with rfl | rfl <;> simp [annexEquivBagRed_left, annexDepthBag2_left])
      (Or.inr (by rw [hnb₃', annexAfterDepthNodePartialBij_dom, annexTree1_parent,
        annexParent1_apply]; simp))
      (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
      (fun _ _ ↦ by
        rw [annexTree1_children_val 1, annexTree2_children_val 3]
        right; exact ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩)
  exact ⟨st₂, st₃, st₃',
    Option.bind_eq_some_iff.mpr ⟨st₂, Option.bind_eq_some_iff.mpr ⟨st₁', hpre₁, h2⟩, hr2⟩,
    h3, hr3, hU₃', hnb₃', hlb₃', hperm₃, hcol₃',
    (by
      rw [annexAfterEquivNodePartialBij_def]
      exact annexNodeBij_eq_of_dom hU₃'
        (by rw [hdom', hnb₃', annexAfterDepthNodePartialBij_dom]; exact Finset.pair_comm 1 0)),
    (by
      rw [annexAfterEquivLabelPartialBij_def]
      exact annexLabelBij_eq_of_dom hU₃'
        (by
          rw [hldom', hlb₃', annexAfterDepthLabelPartialBij_dom, annexLabel1_vals.2.1]
          exact Finset.pair_comm Latin3.C Latin3.B)),
    hperm_eqv, hcol'⟩

/-- Operational AHU equivalence-class filter stage inside `runPreprocessing`: produces `st₃` whose
bags are a permutation of `annexEquivLeafBag :: annexEquivBags`, with `searchSpaceCard = 48`. -/
theorem annex_ahuFilter_stage {st₂ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hpre : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₂) :
    ∃ st₃, applyAHUFilter annexLabeledTree1 annexLabeledTree2 st₂ = some st₃ ∧
      st₃.nodeBij = annexAfterDepthNodePartialBij ∧
      st₃.labelBij = annexAfterDepthLabelPartialBij ∧
      st₃.bags.Perm (annexEquivLeafBag :: annexEquivBags) ∧ st₃.collections = [] ∧
      searchSpaceCard st₃.bags st₃.collections = 48 ∧
      0 < logRatio annexTree1 st₃.bags st₃.collections := by
  obtain ⟨st₂₀, st₃, _, hpre₂, h3, _, _, hnb, hlb, hperm, hcol, _⟩ := annex_postAHU_state
  obtain rfl : st₂ = st₂₀ := Option.some.inj (hpre.symm.trans hpre₂)
  have hcard : searchSpaceCard st₃.bags st₃.collections = 48 := by
    rw [hcol, searchSpaceCard_perm_bags hperm [],
      searchSpaceCard_cons_of_size_eq_one (by rw [Bag.size_def, annexEquivLeafBag_left]; decide)
        _ [], searchSpaceCard_annexEquivBags]
  exact ⟨st₃, h3, hnb, hlb, hperm, hcol, hcard,
    by rw [logRatio_pos_iff, hcard, nbIsom_annexTree1]; decide⟩

/-- Deduction Rule 1 stage after the AHU equivalence-class filter: maps `(1, 3)` (`C ↦ γ`) and
leaves `annexEquivBags`. -/
theorem annex_ahuRule1_stage {st₂ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hpre : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₂)
    {st₃ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (h3 : applyAHUFilter annexLabeledTree1 annexLabeledTree2 st₂ = some st₃) :
    ∃ st₃', applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₃ = some st₃' ∧
      st₃'.nodeBij = annexAfterEquivNodePartialBij ∧
      st₃'.labelBij = annexAfterEquivLabelPartialBij ∧
      st₃'.bags.Perm annexEquivBags ∧ st₃'.collections = [] ∧
      searchSpaceCard st₃'.bags st₃'.collections = 48 ∧
      0 < logRatio annexTree1 st₃'.bags st₃'.collections := by
  obtain ⟨st₂₀, st₃₀, st₃', hpre₂, h3', hr3, _, _, _, _, _, hnb', hlb', hperm', hcol'⟩ :=
    annex_postAHU_state
  obtain rfl : st₂ = st₂₀ := Option.some.inj (hpre.symm.trans hpre₂)
  obtain rfl : st₃ = st₃₀ := Option.some.inj (h3.symm.trans h3')
  have hcard : searchSpaceCard st₃'.bags st₃'.collections = 48 := by
    rw [hcol', searchSpaceCard_perm_bags hperm' [], searchSpaceCard_annexEquivBags]
  exact ⟨st₃', hr3, hnb', hlb', hperm', hcol', hcard,
    by rw [logRatio_pos_iff, hcard, nbIsom_annexTree1]; decide⟩


end

end Papers.arxiv_2105_05685
