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

public import Papers.arxiv_2105_05685.AppendixBStages
import Mathlib.Tactic

/-!
# Appendix B Labels Stage, End-to-End Trace, and `article.tex:994` Note

Completes the operational Table 1 and end-to-end `runPreprocessing` verification on the Appendix B
8-node benchmark trees of Ingels–Azaïs (`arXiv:2105.05685v1`), including the Labels filter stage,
Deduction Closure (`applyDeductionClosure`), `annex_table1_trace`, `annex_runPreprocessing_eq`,
`annex_runPreprocessing_spec`, and the operational `mapNodes` trace verification for
`article.tex:994` (`annex_erratum_L994_mapNodes`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.annex_labelFilter_stage`,
  `Papers.arxiv_2105_05685.annex_deductionClosure_stage`,
  `Papers.arxiv_2105_05685.annex_table1_trace`
- `Papers.arxiv_2105_05685.annex_runPreprocessing_eq`,
  `Papers.arxiv_2105_05685.annex_runPreprocessing_spec`
- `Papers.arxiv_2105_05685.annex_erratum_L994_mapNodes`

## Source correspondence

- Appendix B (`annex:example`, Figures 9–10, Table 1 Labels row, `article.tex:980–1129`) of
  Ingels–Azaïs (`arXiv:2105.05685v1`).

## Formalization notes

- Appendix B (`article.tex:994`, `arXiv:2105.05685v1`): After calling `MapNodes(u_4, v_2, φ, f)`,
  the prose states that `B_C = ({u_3, u_4}, {v_2, v_3})` reduces to `(u_3, v_2)` and maps `u_3`
  with `v_2`. Because `v_2` is already mapped to `u_4`, `B_C` actually reduces to `(u_3, v_3)` (in
  agreement with Table 1, line 1023), and attempting to map `(u_3, v_2)` returns `none`; both are
  proved operationally in `annex_erratum_L994_mapNodes`.
- Appendix B (`article.tex:984`, `arXiv:2105.05685v1`): The prose writes `C'(1) = (S_1(A), S_1(α))`
  where the right block is `S_2(α)` (as shown in the display at line 989).
-/

namespace Papers.arxiv_2105_05685

public section

/-! ### 5. Labels Filter and Operational Deduction Closure Stages -/

private lemma annex_collection_eq_of_singleton_level
    {C C₀ : Collection (Fin 8) (Fin 8)} (hWF : C.WellFormed annexLabel1 annexLabel2)
    {n₀ : ℕ} {P Q : Finset (Fin 8)} (hL0 : (C.level n₀).left = {P})
    (hR0 : (C.level n₀).right = {Q}) (hother : ∀ n ≠ n₀, (C.level n).left = ∅ ∧
      (C.level n).right = ∅)
    (hC₀sup : C₀.support = {n₀}) (hC₀L : (C₀.level n₀).left = {P})
    (hC₀R : (C₀.level n₀).right = {Q})
    (hC₀other : ∀ n ≠ n₀, C₀.level n = CollectionLevel.empty n) : C = C₀ := by
  have hsup : C.support = {n₀} := by
    ext n; rw [Finset.mem_singleton]; constructor
    · intro hn; by_contra hne
      have hcnt := hWF.count_pos_of_mem_support hn
      rw [Collection.count_def, CollectionLevel.count_def, (hother n hne).1,
        Finset.card_empty] at hcnt
      omega
    · rintro rfl; exact C.mem_support_of_count_pos
        (by rw [Collection.count_def, CollectionLevel.count_def, hL0,
          Finset.card_singleton]; exact Nat.one_pos)
  refine Collection.ext (hsup.trans hC₀sup.symm) fun n ↦ ?_
  by_cases hn : n = n₀
  · subst hn; exact CollectionLevel.ext (hL0.trans hC₀L.symm) (hR0.trans hC₀R.symm)
  · rw [hC₀other n hn]
    exact CollectionLevel.ext ((hother n hn).1.trans (CollectionLevel.empty_left n).symm)
      ((hother n hn).2.trans (CollectionLevel.empty_right n).symm)

private lemma annex_labelFilter_col_singleton {B : Bag (Fin 8) (Fin 8)}
    {bs : List (Bag (Fin 8) (Fin 8))} {oc : Option (Collection (Fin 8) (Fin 8))}
    (hres : applyLabelFilterToBag annexLabeledTree1 annexLabeledTree2
      annexAfterEquivLabelPartialBij B = some (bs, oc))
    (hfiltL : (B.left.image annexLabel1).filter (· ∉ annexAfterEquivLabelPartialBij.dom) = {.A})
    (hfiltR : (B.right.image annexLabel2).filter (· ∉ annexAfterEquivLabelPartialBij.img) = {.α})
    {C₀ : Collection (Fin 8) (Fin 8)} {n₀ : ℕ} {P Q : Finset (Fin 8)}
    (hP : labelSlice annexLabel1 B.left .A = P) (hQ : labelSlice annexLabel2 B.right .α = Q)
    (hPn : P.card = n₀) (hQn : Q.card = n₀) (hC₀sup : C₀.support = {n₀})
    (hC₀L : (C₀.level n₀).left = {P}) (hC₀R : (C₀.level n₀).right = {Q})
    (hC₀other : ∀ n ≠ n₀, C₀.level n = CollectionLevel.empty n) : oc = some C₀ := by
  have hcol_ne : oc ≠ none := by
    rw [ne_eq, applyLabelFilterToBag_col_none_iff hres]; intro ⟨hL0, _⟩
    have hmem : Latin3.A ∈ (B.left.image annexLabeledTree1.label).filter
        (· ∉ annexAfterEquivLabelPartialBij.dom) := by
      change Latin3.A ∈ (B.left.image annexLabel1).filter (· ∉ annexAfterEquivLabelPartialBij.dom)
      rw [hfiltL]; exact Finset.mem_singleton_self _
    rw [hL0] at hmem; exact Finset.notMem_empty _ hmem
  obtain ⟨C, rfl⟩ := Option.ne_none_iff_exists'.mp hcol_ne
  have hWF := ((applyLabelFilterToBag_struct hres).2.2.2.1 C rfl).1
  obtain ⟨hcL, hcR⟩ := applyLabelFilterToBag_col_some_iff hres
  rw [annexLabeledTree1_label] at hcL
  rw [annexLabeledTree2_label] at hcR
  have hAmem := Finset.mem_filter.mp (hfiltL ▸ Finset.mem_singleton_self Latin3.A)
  have hαmem := Finset.mem_filter.mp (hfiltR ▸ Finset.mem_singleton_self Greek3.α)
  refine congrArg some
    (annex_collection_eq_of_singleton_level hWF ?_ ?_ ?_ hC₀sup hC₀L hC₀R hC₀other)
  · ext X; rw [hcL n₀ X, Finset.mem_singleton]; constructor
    · rintro ⟨_, a, ha_img, ha_not, rfl⟩
      have ha := hfiltL ▸ Finset.mem_filter.mpr ⟨ha_img, ha_not⟩
      rw [Finset.mem_singleton] at ha; subst ha; exact hP
    · rintro rfl; exact ⟨hP ▸ hPn, .A, hAmem.1, hAmem.2, hP⟩
  · ext Y; rw [hcR n₀ Y, Finset.mem_singleton]; constructor
    · rintro ⟨_, b, hb_img, hb_not, rfl⟩
      have hb := hfiltR ▸ Finset.mem_filter.mpr ⟨hb_img, hb_not⟩
      rw [Finset.mem_singleton] at hb; subst hb; exact hQ
    · rintro rfl; exact ⟨hQ ▸ hQn, .α, hαmem.1, hαmem.2, hQ⟩
  · intro n hn; constructor
    · ext X; rw [hcL n X]; simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hc, a, ha, ha_not, rfl⟩
      have ha' := hfiltL ▸ Finset.mem_filter.mpr ⟨ha, ha_not⟩
      rw [Finset.mem_singleton] at ha'; subst ha'; rw [hP, hPn] at hc; exact hn hc.symm
    · ext Y; rw [hcR n Y]; simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hc, b, hb, hb_not, rfl⟩
      have hb' := hfiltR ▸ Finset.mem_filter.mpr ⟨hb, hb_not⟩
      rw [Finset.mem_singleton] at hb'; subst hb'; rw [hQ, hQn] at hc; exact hn hc.symm

private lemma annexAfterEquivLabel_img_mem :
    Greek3.β ∈ annexAfterEquivLabelPartialBij.img ∧
    Greek3.γ ∈ annexAfterEquivLabelPartialBij.img ∧
    Greek3.α ∉ annexAfterEquivLabelPartialBij.img := by
  refine ⟨PartialBij.mem_img_iff_exists.mpr ⟨.B, by simp, by simp [annexCipher_apply]⟩,
    PartialBij.mem_img_iff_exists.mpr ⟨.C, by simp, by simp [annexCipher_apply]⟩, ?_⟩
  rw [PartialBij.mem_img_iff_exists]; push Not; intro a ha
  rw [annexAfterEquivLabelPartialBij_apply a ha]
  rw [annexAfterEquivLabelPartialBij_dom, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> simp [annexCipher_apply]

private lemma annexAfterEquivLabel_extends :
    LabelExtendsBy annexLabeledTree1 annexLabeledTree2 annexCiphering1
      annexAfterEquivLabelPartialBij := by
  rw [labelExtendsBy_def]; intro u ha
  rw [annexAfterEquivLabelPartialBij_apply _ ha, annexCiphering1_apply, annexIsom1_apply]
  have h := (annexCipher_label_eq u).1; rw [annexIsom1_apply] at h; exact h

private lemma annexAfterEquivLabel_dom_sub :
    annexAfterEquivLabelPartialBij.dom ⊆ annexLabeledTree1.alphabet := by
  rw [annexAfterEquivLabelPartialBij_dom]; intro a ha; rw [LabeledTree.mem_alphabet_iff]
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact ⟨0, annexLabel1_vals.1⟩
  · rw [Finset.mem_singleton.mp ha]; exact ⟨1, annexLabel1_vals.2.1⟩

private lemma applyLabelFilterToBag_red_eq :
    applyLabelFilterToBag annexLabeledTree1 annexLabeledTree2 annexAfterEquivLabelPartialBij
      annexEquivBagRed = some ([], some annexRedCollection) := by
  have hBcons : annexEquivBagRed.ConsistentWith annexCiphering1 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexEquivBagRed_left] at hu
    simp only [annexEquivBagRed_right, annexCiphering1_apply, annexIsom1_apply, annexEquiv1_apply]
    fin_cases hu <;> decide
  obtain ⟨bs, oc, hres, _, _⟩ :=
    applyLabelFilterToBag_consistent hBcons annexAfterEquivLabel_extends
      annexAfterEquivLabel_dom_sub
  have himgL : annexEquivBagRed.left.image annexLabel1 = {.A} := by
    ext a; simp only [annexEquivBagRed_left, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, annexLabel1_apply]
    cases a <;> decide
  have himgR : annexEquivBagRed.right.image annexLabel2 = {.α} := by
    ext b; simp only [annexEquivBagRed_right, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, annexLabel2_apply]
    cases b <;> decide
  have hbs : bs = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro B' hB'
    obtain ⟨a, ha, ha_img, _, _⟩ := ((applyLabelFilterToBag_mem_bags_iff hres).2 B').mp hB'
    change a ∈ annexEquivBagRed.left.image annexLabel1 at ha_img
    rw [himgL, Finset.mem_singleton] at ha_img; subst ha_img; simp at ha
  have hfiltL : (annexEquivBagRed.left.image annexLabel1).filter
      (· ∉ annexAfterEquivLabelPartialBij.dom) = {.A} := by
    rw [himgL]; ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp,
      annexAfterEquivLabelPartialBij_dom, Finset.mem_insert]
    rintro rfl; decide
  have hfiltR : (annexEquivBagRed.right.image annexLabel2).filter
      (· ∉ annexAfterEquivLabelPartialBij.img) = {.α} := by
    rw [himgR]; ext b
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact annexAfterEquivLabel_img_mem.2.2
  have hoc := annex_labelFilter_col_singleton hres hfiltL hfiltR annex_labelSlice_eq.1
    annex_labelSlice_eq.2.1 (by decide) (by decide) annexRedCollection_support
    annexRedCollection_level_two_left annexRedCollection_level_two_right
    (fun _ hn ↦ annexRedCollection_level_of_ne hn)
  rw [hres, hbs, hoc]

private lemma applyLabelFilterToBag_depth2_eq :
    ∃ bs₂, bs₂.Perm [annexLabelLeafBag75, annexFinalBag] ∧
      applyLabelFilterToBag annexLabeledTree1 annexLabeledTree2 annexAfterEquivLabelPartialBij
        annexDepthBag2 = some (bs₂, some annexLeafCollection) := by
  have hBcons : annexDepthBag2.ConsistentWith annexCiphering1 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexDepthBag2_left] at hu
    simp only [annexDepthBag2_right, annexCiphering1_apply, annexIsom1_apply, annexEquiv1_apply]
    fin_cases hu <;> decide
  obtain ⟨bs, oc, hres, _, _⟩ :=
    applyLabelFilterToBag_consistent hBcons annexAfterEquivLabel_extends
      annexAfterEquivLabel_dom_sub
  obtain ⟨hnd, hmemB⟩ := applyLabelFilterToBag_mem_bags_iff hres
  obtain ⟨_, _, hs1A, hsB, hsC, hs2α, hsβ, hsγ⟩ := annex_labelSlice_eq
  have hmem_bs : ∀ B', B' ∈ bs ↔ B' ∈ [annexLabelLeafBag75, annexFinalBag] := fun B' ↦ by
    rw [hmemB B', List.mem_cons, List.mem_singleton, annexLabeledTree1_label,
      annexLabeledTree2_label]
    constructor
    · rintro ⟨a, ha, _, hBL, hBR⟩
      rw [annexAfterEquivLabelPartialBij_dom, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · left; exact Bag.ext (by rw [hBL, hsB, annexLabelLeafBag75_left])
          (by rw [hBR, annexAfterEquivLabelPartialBij_apply .B (by simp), annexCipher_apply,
            hsβ, annexLabelLeafBag75_right])
      · right; exact Bag.ext (by rw [hBL, hsC, annexFinalBag_left])
          (by rw [hBR, annexAfterEquivLabelPartialBij_apply .C (by simp), annexCipher_apply,
            hsγ, annexFinalBag_right])
    · rintro (rfl | rfl)
      · exact ⟨.B, by simp, Finset.mem_image.mpr ⟨7, by rw [annexDepthBag2_left]; decide,
          annexLabel1_vals.2.2.2.2.2.2.2⟩, by rw [annexLabelLeafBag75_left, hsB],
          by rw [annexAfterEquivLabelPartialBij_apply .B (by simp), annexCipher_apply, hsβ,
               annexLabelLeafBag75_right]⟩
      · exact ⟨.C, by simp, Finset.mem_image.mpr ⟨4, by rw [annexDepthBag2_left]; decide,
          annexLabel1_vals.2.2.2.2.1⟩, by rw [annexFinalBag_left, hsC],
          by rw [annexAfterEquivLabelPartialBij_apply .C (by simp), annexCipher_apply, hsγ,
               annexFinalBag_right]⟩
  have hnd_target : ([annexLabelLeafBag75, annexFinalBag] : List (Bag (Fin 8) (Fin 8))).Nodup := by
    rw [List.nodup_cons, List.mem_singleton]
    exact ⟨bag_ne_of_left_ne (by rw [annexLabelLeafBag75_left, annexFinalBag_left]; decide),
      List.nodup_singleton _⟩
  have hfiltL : (annexDepthBag2.left.image annexLabel1).filter
      (· ∉ annexAfterEquivLabelPartialBij.dom) = {.A} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_image, annexDepthBag2_left,
      annexAfterEquivLabelPartialBij_dom, Finset.mem_insert, Finset.mem_singleton]
    cases a <;> constructor <;> intro h
    · rfl
    · exact ⟨⟨6, by decide, annexLabel1_vals.2.2.2.2.2.2.1⟩, by decide⟩
    · exact False.elim (h.2 (Or.inl rfl))
    · cases h
    · exact False.elim (h.2 (Or.inr rfl))
    · cases h
  obtain ⟨hβimg, hγimg, hαnot⟩ := annexAfterEquivLabel_img_mem
  have hfiltR : (annexDepthBag2.right.image annexLabel2).filter
      (· ∉ annexAfterEquivLabelPartialBij.img) = {.α} := by
    ext b; simp only [Finset.mem_filter, Finset.mem_image, annexDepthBag2_right, Finset.mem_insert,
      Finset.mem_singleton]
    cases b <;> constructor <;> intro h
    · rfl
    · exact ⟨⟨4, by decide, annexLabel2_vals.2.2.2.2.1⟩, hαnot⟩
    · exact False.elim (h.2 hβimg)
    · cases h
    · exact False.elim (h.2 hγimg)
    · cases h
  have hoc := annex_labelFilter_col_singleton hres hfiltL hfiltR hs1A hs2α (by decide) (by decide)
    annexLeafCollection_support annexLeafCollection_level_one_left
    annexLeafCollection_level_one_right
    (fun _ hn ↦ annexLeafCollection_level_of_ne hn)
  exact ⟨bs, (List.perm_ext_iff_of_nodup hnd hnd_target).mpr hmem_bs, hoc ▸ hres⟩

private lemma annex_postLabel_state :
    ∃ st₃' stL,
      (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
        applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
        applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
        applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
        applyAHUFilter annexLabeledTree1 annexLabeledTree2 >>=
        applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₃' ∧
      applyLabelFilter annexLabeledTree1 annexLabeledTree2 st₃' = some stL ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 stL ∧
      stL.nodeBij = annexAfterEquivNodePartialBij ∧
      stL.labelBij = annexAfterEquivLabelPartialBij ∧
      stL.bags.Perm [annexLabelLeafBag75, annexFinalBag] ∧
      (stL.collections = [annexRedCollection, annexLeafCollection] ∨
        stL.collections = [annexLeafCollection, annexRedCollection]) := by
  obtain ⟨st₂, st₃, st₃', hpre₂, h3, hr3, hU₃', _, _, _, _, hnb, hlb, hperm, hcol⟩ :=
    annex_postAHU_state
  have hpre₃ := Option.bind_eq_some_iff.mpr ⟨st₃, Option.bind_eq_some_iff.mpr ⟨st₂, hpre₂, h3⟩, hr3⟩
  obtain ⟨bs₂, hperm₂, hdepth2⟩ := applyLabelFilterToBag_depth2_eq
  have hred := applyLabelFilterToBag_red_eq; rw [annexEquivBags_def] at hperm
  rcases perm_two_cases hperm with hbags | hbags
  · let stL : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
      ⟨annexAfterEquivNodePartialBij, annexAfterEquivLabelPartialBij, bs₂,
        [annexRedCollection, annexLeafCollection]⟩
    have hm : mapSplitOption
        (applyLabelFilterToBag annexLabeledTree1 annexLabeledTree2 st₃'.labelBij)
        st₃'.bags = some (bs₂, [annexRedCollection, annexLeafCollection]) := by
      rw [hlb, hbags, mapSplitOption_cons, mapSplitOption_cons, mapSplitOption_nil, hred,
        hdepth2]; simp
    have hlab : applyLabelFilter annexLabeledTree1 annexLabeledTree2 st₃' = some stL :=
      applyLabelFilter_eq_some_iff.mpr ⟨bs₂, [annexRedCollection, annexLeafCollection], hm,
        AlgoState.ext hnb.symm hlb.symm rfl (by simp [stL, hcol])⟩
    exact ⟨st₃', stL, hpre₃, hlab, applyLabelFilter_universalConsistent hU₃' hlab,
      rfl, rfl, hperm₂, Or.inl rfl⟩
  · let stL : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
      ⟨annexAfterEquivNodePartialBij, annexAfterEquivLabelPartialBij, bs₂,
        [annexLeafCollection, annexRedCollection]⟩
    have hm : mapSplitOption
        (applyLabelFilterToBag annexLabeledTree1 annexLabeledTree2 st₃'.labelBij)
        st₃'.bags = some (bs₂, [annexLeafCollection, annexRedCollection]) := by
      rw [hlb, hbags, mapSplitOption_cons, mapSplitOption_cons, mapSplitOption_nil, hdepth2,
        hred]; simp
    have hlab : applyLabelFilter annexLabeledTree1 annexLabeledTree2 st₃' = some stL :=
      applyLabelFilter_eq_some_iff.mpr ⟨bs₂, [annexLeafCollection, annexRedCollection], hm,
        AlgoState.ext hnb.symm hlb.symm rfl (by simp [stL, hcol])⟩
    exact ⟨st₃', stL, hpre₃, hlab, applyLabelFilter_universalConsistent hU₃' hlab,
      rfl, rfl, hperm₂, Or.inr rfl⟩

/-- Operational Labels filter stage inside `runPreprocessing`: produces `stL` with
`stL.bags.Perm [annexLabelLeafBag75, annexFinalBag]`,
`stL.collections.Perm [annexRedCollection, annexLeafCollection]`, and
`searchSpaceCard stL.bags stL.collections = 4`. -/
theorem annex_labelFilter_stage {st₃' : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hpre : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyAHUFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₃') :
    ∃ stL, applyLabelFilter annexLabeledTree1 annexLabeledTree2 st₃' = some stL ∧
      stL.nodeBij = annexAfterEquivNodePartialBij ∧
      stL.labelBij = annexAfterEquivLabelPartialBij ∧
      stL.bags.Perm [annexLabelLeafBag75, annexFinalBag] ∧
      stL.collections.Perm [annexRedCollection, annexLeafCollection] ∧
      searchSpaceCard stL.bags stL.collections = 4 := by
  obtain ⟨st₃₀, stL, hpre₃, hlab, _, hnb, hlb, hpermB, hcols⟩ := annex_postLabel_state
  obtain rfl : st₃' = st₃₀ := Option.some.inj (hpre.symm.trans hpre₃)
  have hpermC : stL.collections.Perm [annexRedCollection, annexLeafCollection] := by
    rcases hcols with hc | hc
    · rw [hc]
    · rw [hc]; exact List.Perm.swap _ _ _
  have hcard : searchSpaceCard stL.bags stL.collections = 4 := by
    rw [searchSpaceCard_perm_bags hpermB, searchSpaceCard_perm_collections _ hpermC,
      searchSpaceCard_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      annexRedCollection_searchCard, annexLeafCollection_searchCard]
    rw [Bag.searchCard_def, Bag.size_def, annexLabelLeafBag75_left,
      Bag.searchCard_def, Bag.size_def, annexFinalBag_left]; decide
  exact ⟨stL, hlab, hnb, hlb, hpermB, hpermC, hcard⟩

private lemma annex_rule2Loop_eval {stL : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 stL)
    (hnb : stL.nodeBij = annexAfterEquivNodePartialBij)
    (hlb : stL.labelBij = annexAfterEquivLabelPartialBij)
    (hpermB : stL.bags.Perm [annexLabelLeafBag75, annexFinalBag])
    (hcols : stL.collections = [annexRedCollection, annexLeafCollection] ∨
      stL.collections = [annexLeafCollection, annexRedCollection]) :
    ∃ st_r2, applyRule2Loop annexLabeledTree1 annexLabeledTree2 stL = some st_r2 ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st_r2 ∧
      st_r2.nodeBij = annexAfterEquivNodePartialBij ∧
      st_r2.labelBij = annexFinalLabelPartialBij ∧
      st_r2.bags.Perm [annexLabelLeafBag64, annexLabelLeafBag75, annexEquivBagRed, annexFinalBag] ∧
      st_r2.collections = [] := by
  rcases stL with ⟨nb, lb, bs, cs⟩; dsimp only at hnb hlb hpermB hcols; subst hnb; subst hlb
  have hLab : extBijPred Latin3.A Greek3.α annexAfterEquivLabelPartialBij := by
    rw [extBijPred_def]; refine ⟨fun ha ↦ False.elim (by simp at ha), fun _ s hs ↦ ?_⟩
    rw [annexAfterEquivLabelPartialBij_apply s hs]
    rw [annexAfterEquivLabelPartialBij_dom, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [annexCipher_apply]
  have hlb' : extBijExtend Latin3.A Greek3.α annexAfterEquivLabelPartialBij hLab =
      annexFinalLabelPartialBij := by
    rw [annexFinalLabelPartialBij_def]
    refine partialBij_eq_ofEquiv_of_extendsBy
      (by rw [extBijExtend_dom, annexAfterEquivLabelPartialBij_dom]) ?_
    rw [PartialBij.extendsBy_def]; intro a ha
    rw [extBijExtend_dom] at ha; rcases Finset.mem_insert.mp ha with rfl | ha'
    · rw [extBijExtend_apply_self]; simp [annexCipher_apply]
    · rw [extBijExtend_apply_of_mem _ _ _ _ ha' _, annexAfterEquivLabelPartialBij_apply _ ha']
  have hred_sup : (2 : ℕ) ∈ annexRedCollection.support := by rw [annexRedCollection_support]; decide
  have hleaf_sup : (1 : ℕ) ∈ annexLeafCollection.support := by
    rw [annexLeafCollection_support]; decide
  have hr3_leaf : applyRule3ToCollection annexLabeledTree1 annexLabeledTree2
      annexFinalLabelPartialBij annexLeafCollection = some ([annexLabelLeafBag64], none) :=
    applyRule3ToCollection_eq_some_singleton_none annexLeafCollection_support
      (by rw [annexLeafCollection_level_one_left, annexLabelLeafBag64_left])
      (by rw [annexLeafCollection_level_one_right, annexLabelLeafBag64_right])
      (a := Latin3.A) (by simp)
      (fun u hu ↦ by
        rw [annexLabelLeafBag64_left, Finset.mem_singleton] at hu; subst hu
        exact annexLabel1_vals.2.2.2.2.2.2.1)
      (fun v hv ↦ by
        rw [annexLabelLeafBag64_right, Finset.mem_singleton] at hv; subst hv
        rw [annexFinalLabelPartialBij_apply .A (by simp), annexCipher_apply]
        exact annexLabel2_vals.2.2.2.2.1)
  have hr3_red : applyRule3ToCollection annexLabeledTree1 annexLabeledTree2
      annexFinalLabelPartialBij annexRedCollection = some ([annexEquivBagRed], none) :=
    applyRule3ToCollection_eq_some_singleton_none annexRedCollection_support
      (by rw [annexRedCollection_level_two_left, annexEquivBagRed_left])
      (by rw [annexRedCollection_level_two_right, annexEquivBagRed_right])
      (a := Latin3.A) (by simp)
      (fun u hu ↦ by
        rw [annexEquivBagRed_left, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;>
          first | exact annexLabel1_vals.2.2.1 | exact annexLabel1_vals.2.2.2.1)
      (fun v hv ↦ by
        rw [annexEquivBagRed_right, Finset.mem_insert, Finset.mem_singleton] at hv
        rw [annexFinalLabelPartialBij_apply .A (by simp), annexCipher_apply]
        rcases hv with rfl | rfl <;>
          first | exact annexLabel2_vals.2.1 | exact annexLabel2_vals.2.2.1)
  rcases hcols with rfl | rfl
  · have hsplit :=
      splitSingletonCollection_cons_of_unique hred_sup (by decide) annexRedCollection_count_two
        (fun k hk _ _ ↦ Finset.mem_singleton.mp (annexRedCollection_support ▸ hk))
        [annexLeafCollection]
    have hsup : ¬(annexRedCollection.eraseLevel 2).support.Nonempty := by
      rw [Collection.eraseLevel_support, annexRedCollection_support]; simp
    have hstep := applyRule2Step_of_split_mono (T₁ := annexLabeledTree1) (T₂ := annexLabeledTree2)
      (st := ⟨annexAfterEquivNodePartialBij, annexAfterEquivLabelPartialBij, bs,
        [annexRedCollection, annexLeafCollection]⟩)
      hsplit (P := {2, 3}) (Q := {1, 2}) (a := Latin3.A) (b := Greek3.α)
      annexRedCollection_level_two_left annexRedCollection_level_two_right
      (fun u hu ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;>
          first | exact annexLabel1_vals.2.2.1 | exact annexLabel1_vals.2.2.2.1)
      (fun v hv ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;>
          first | exact annexLabel2_vals.2.1 | exact annexLabel2_vals.2.2.1)
      hLab (Finset.insert_nonempty 2 {3}) (by decide)
    simp only [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsup h)), hlb', List.nil_append] at hstep
    have hbag : ∀ h1 h2, (⟨{2, 3}, {1, 2}, h1, h2⟩ : Bag (Fin 8) (Fin 8)) = annexEquivBagRed :=
      fun _ _ ↦ Bag.ext annexEquivBagRed_left.symm annexEquivBagRed_right.symm
    rw [hbag] at hstep
    let st_r2 : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
      ⟨annexAfterEquivNodePartialBij, annexFinalLabelPartialBij,
        annexLabelLeafBag64 :: annexEquivBagRed :: bs, []⟩
    have hloop : applyRule2Loop annexLabeledTree1 annexLabeledTree2
          ⟨annexAfterEquivNodePartialBij, annexAfterEquivLabelPartialBij, bs,
            [annexRedCollection, annexLeafCollection]⟩ = some st_r2 := by
      rw [applyRule2Loop_step (st₁ := st_r2) (by
          rw [hstep, applyRule3Filter_collections_singleton, hr3_leaf]; rfl),
        applyRule2Loop_collections_nil rfl]
    exact ⟨st_r2, hloop, applyRule2Loop_universalConsistent hU hloop, rfl, rfl,
      (List.Perm.cons annexLabelLeafBag64 (List.Perm.cons annexEquivBagRed hpermB)).trans
        (List.Perm.cons annexLabelLeafBag64
          (List.Perm.swap annexLabelLeafBag75 annexEquivBagRed [annexFinalBag])), rfl⟩
  · have hsplit :=
      splitSingletonCollection_cons_of_unique hleaf_sup (by decide) annexLeafCollection_count_one
        (fun k hk _ _ ↦ Finset.mem_singleton.mp (annexLeafCollection_support ▸ hk))
        [annexRedCollection]
    have hsup : ¬(annexLeafCollection.eraseLevel 1).support.Nonempty := by
      rw [Collection.eraseLevel_support, annexLeafCollection_support]; simp
    have hstep := applyRule2Step_of_split_mono (T₁ := annexLabeledTree1) (T₂ := annexLabeledTree2)
      (st := ⟨annexAfterEquivNodePartialBij, annexAfterEquivLabelPartialBij, bs,
        [annexLeafCollection, annexRedCollection]⟩)
      hsplit (P := {6}) (Q := {4}) (a := Latin3.A) (b := Greek3.α)
      annexLeafCollection_level_one_left annexLeafCollection_level_one_right
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact annexLabel1_vals.2.2.2.2.2.2.1)
      (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact annexLabel2_vals.2.2.2.2.1)
      hLab (Finset.singleton_nonempty 6) (by decide)
    simp only [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsup h)), hlb', List.nil_append] at hstep
    have hbag : ∀ h1 h2, (⟨{6}, {4}, h1, h2⟩ : Bag (Fin 8) (Fin 8)) = annexLabelLeafBag64 :=
      fun _ _ ↦ Bag.ext annexLabelLeafBag64_left.symm annexLabelLeafBag64_right.symm
    rw [hbag] at hstep
    let st_r2 : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
      ⟨annexAfterEquivNodePartialBij, annexFinalLabelPartialBij,
        annexEquivBagRed :: annexLabelLeafBag64 :: bs, []⟩
    have hloop : applyRule2Loop annexLabeledTree1 annexLabeledTree2
          ⟨annexAfterEquivNodePartialBij, annexAfterEquivLabelPartialBij, bs,
            [annexLeafCollection, annexRedCollection]⟩ = some st_r2 := by
      rw [applyRule2Loop_step (st₁ := st_r2) (by
          rw [hstep, applyRule3Filter_collections_singleton, hr3_red]; rfl),
        applyRule2Loop_collections_nil rfl]
    exact ⟨st_r2, hloop, applyRule2Loop_universalConsistent hU hloop, rfl, rfl,
      ((List.Perm.cons annexEquivBagRed (List.Perm.cons annexLabelLeafBag64 hpermB)).trans
        (List.Perm.swap annexLabelLeafBag64 annexEquivBagRed
          [annexLabelLeafBag75, annexFinalBag])).trans
        (List.Perm.cons annexLabelLeafBag64
          (List.Perm.swap annexLabelLeafBag75 annexEquivBagRed [annexFinalBag])), rfl⟩

private lemma annex_finalRule1Loop_of_inv :
    ∀ (n : ℕ) (st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3),
      unmappedNodes st.nodeBij = n →
        AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st →
      st.labelBij = annexFinalLabelPartialBij → st.collections = [] →
      ({0, 1} : Finset (Fin 8)) ⊆ st.nodeBij.dom → st.nodeBij.dom ⊆ {0, 1, 2, 3, 6, 7} →
      ((6 : Fin 8) ∈ st.nodeBij.dom → (3 : Fin 8) ∈ st.nodeBij.dom) →
      ((7 : Fin 8) ∈ st.nodeBij.dom → (3 : Fin 8) ∈ st.nodeBij.dom) →
      (∀ B ∈ st.bags, B = annexFinalBag ∨ B = annexReducedRedBag ∨ B = annexEquivBagRed ∨
        B = annexLabelLeafBag64 ∨ B = annexLabelLeafBag75) →
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st = some annexFinalState := by
  intro n; refine Nat.strong_induction_on n fun n ih st hn hU hlb hcol h01 hsub h63 h73 hbags ↦ ?_
  have hcov : ∀ u : Fin 8, u ∉ st.nodeBij.dom → ∃ B ∈ st.bags, u ∈ B.left := fun u hu ↦ by
    have hmem : u ∈ Finset.univ \ st.nodeBij.dom := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
    rw [← hU.structInv.leftBlocks_biUnion, AlgoState.leftBlocks_biUnion_eq, hcol] at hmem
    simp only [List.foldr_nil, Finset.union_empty, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_map, id_eq] at hmem
    obtain ⟨_, ⟨B, hB, rfl⟩, huB⟩ := hmem; exact ⟨B, hB, huB⟩
  have hnot_dom : ∀ B ∈ st.bags, ∀ u ∈ B.left, u ∉ st.nodeBij.dom := fun B hB u hu hdom ↦ by
    have huL : u ∈ st.leftBlocks.biUnion id := by
      rw [AlgoState.leftBlocks_biUnion_eq, Finset.mem_union]
      exact Or.inl (Finset.mem_biUnion.mpr ⟨B.left, List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨B, hB, rfl⟩), hu⟩)
    rw [hU.structInv.leftBlocks_biUnion, Finset.mem_sdiff] at huL; exact huL.2 hdom
  have huniq : ∀ B₀ ∈ st.bags, ∀ u ∈ B₀.left, ∀ B ∈ st.bags, B ≠ B₀ → u ∉ B.left :=
    fun B₀ hB₀ u hu B hB hne huB ↦ Finset.disjoint_left.mp
      (pairwise_rel_of_symm ⟨fun _ _ h ↦ h.symm⟩ hU.structInv.bags_pairwise_left
        hB₀ hB hne.symm) hu huB
  cases hfind : findSingletonBag st.bags with
  | none =>
    have hno1 := findSingletonBag_eq_none_iff.mp hfind
    have h2or : ∀ B ∈ st.bags, B = annexFinalBag ∨ B = annexEquivBagRed := fun B hB ↦ by
      rcases hbags B hB with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (by simp [annexReducedRedBag_left] : annexReducedRedBag.left.card =
        1) (hno1 _ hB)
      · exact Or.inr rfl
      · exact absurd (by simp [annexLabelLeafBag64_left] : annexLabelLeafBag64.left.card =
        1) (hno1 _ hB)
      · exact absurd (by simp [annexLabelLeafBag75_left] : annexLabelLeafBag75.left.card =
        1) (hno1 _ hB)
    have h6 : (6 : Fin 8) ∈ st.nodeBij.dom := by
      by_contra h6n; obtain ⟨B, hB, huB⟩ := hcov 6 h6n
      rcases h2or B hB with rfl | rfl <;> simp [annexFinalBag_left, annexEquivBagRed_left] at huB
    have h7 : (7 : Fin 8) ∈ st.nodeBij.dom := by
      by_contra h7n; obtain ⟨B, hB, huB⟩ := hcov 7 h7n
      rcases h2or B hB with rfl | rfl <;> simp [annexFinalBag_left, annexEquivBagRed_left] at huB
    have h3 : (3 : Fin 8) ∈ st.nodeBij.dom := h63 h6
    have hnotRed : annexEquivBagRed ∉ st.bags := fun hm ↦
      hnot_dom _ hm 3 (by simp [annexEquivBagRed_left]) h3
    have h2 : (2 : Fin 8) ∈ st.nodeBij.dom := by
      by_contra h2n; obtain ⟨B, hB, huB⟩ := hcov 2 h2n
      rcases h2or B hB with rfl | rfl
      · simp [annexFinalBag_left] at huB
      · exact hnotRed hB
    have hdom_eq : st.nodeBij.dom = {0, 1, 2, 3, 6, 7} := by
      ext x; fin_cases x <;> simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton]
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h01 (by decide)⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h01 (by decide)⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h2⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h3⟩
      · exact ⟨fun h ↦ absurd (hsub h) (by decide), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd (hsub h) (by decide), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h6⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h7⟩
    obtain ⟨B4, hB4, _⟩ := hcov 4 (by rw [hdom_eq]; decide)
    have hB4eq : B4 = annexFinalBag := (h2or B4 hB4).resolve_right fun h ↦ hnotRed (h ▸ hB4)
    have hbags_fin : st.bags = annexFinalBags := by
      rw [annexFinalBags_def]
      exact List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hU.structInv.bags_nodup
        (List.nodup_singleton _)).mpr fun B ↦ by
        rw [List.mem_singleton]
        exact ⟨fun hB ↦ (h2or B hB).resolve_right fun h ↦ hnotRed (h ▸ hB),
          fun hB ↦ hB ▸ hB4eq ▸ hB4⟩)
    have hnb : st.nodeBij = annexFinalNodePartialBij := by
      rw [annexFinalNodePartialBij_def]; exact annexNodeBij_eq_of_dom hU hdom_eq
    have hst : st = annexFinalState :=
      AlgoState.ext (hnb.trans annexFinalState_nodeBij.symm)
        (hlb.trans annexFinalState_labelBij.symm) (hbags_fin.trans annexFinalState_bags.symm)
        (hcol.trans annexFinalState_collections.symm)
    rw [applyRule1Loop_def, hfind, hst]
  | some B =>
    obtain ⟨hBmem, hB1⟩ := findSingletonBag_eq_some hfind
    have hBsing : B = annexReducedRedBag ∨ B = annexLabelLeafBag64 ∨ B = annexLabelLeafBag75 := by
      rcases hbags B hBmem with rfl | rfl | rfl | rfl | rfl
      · simp [annexFinalBag_left] at hB1
      · exact Or.inl rfl
      · simp [annexEquivBagRed_left] at hB1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hrun_sing : ∀ {u₀ v₀ : Fin 8}, annexEquiv1 u₀ = v₀ → B.left = {u₀} → B.right = {v₀} →
        u₀ ∈ ({2, 6, 7} : Finset (Fin 8)) → annexTree1.parent u₀ ∈ st.nodeBij.dom →
        annexEquiv1 (annexTree1.parent u₀) = annexTree2.parent v₀ →
        (∀ B' ∈ st.bags, B' ≠ B →
          (B'.left ⊆ annexTree1.children u₀ ∧ B'.right ⊆ annexTree2.children v₀) ∨
          (Disjoint B'.left (annexTree1.children u₀) ∧
            Disjoint B'.right (annexTree2.children v₀))) →
        applyRule1Loop annexLabeledTree1 annexLabeledTree2 st = some annexFinalState := by
      intro u₀ v₀ huv₀ hL₀ hR₀ hu₀mem hpar hparEq hch
      have hu₀not := hnot_dom B hBmem u₀ (hL₀ ▸ Finset.mem_singleton_self u₀)
      obtain ⟨st', hmap, hU', hdom', hldom', hperm', hcol'⟩ := mapNodes_singleton_step hU hcol
        huv₀ hu₀not B hBmem hL₀ hR₀ (huniq B hBmem u₀ (hL₀ ▸ Finset.mem_singleton_self u₀))
        (Or.inr hpar) hparEq hch
      have hlt : unmappedNodes st'.nodeBij < n := by
        rw [← hn, unmappedNodes_def, unmappedNodes_def, hdom']
        exact Nat.sub_lt_sub_left
          (Finset.card_lt_univ_of_notMem hu₀not |>.trans_le (Finset.card_le_univ _))
          (by rw [Finset.card_insert_of_notMem hu₀not]; omega)
      have hlb' : st'.labelBij = annexFinalLabelPartialBij := by
        rw [annexFinalLabelPartialBij_def]; refine annexLabelBij_eq_of_dom hU' ?_
        rw [hldom', hlb, annexFinalLabelPartialBij_dom]
        exact Finset.insert_eq_self.mpr (by cases annexLabel1 u₀ <;> simp)
      rw [applyRule1Loop_def, hfind]; dsimp only
      rw [choose_singleton_left hL₀, choose_singleton_right hR₀,
        hmap]; dsimp only; rw [dite_eq_left (hn ▸ hlt)]
      exact ih _ hlt st' rfl hU' hlb' hcol' (h01.trans (hdom' ▸ Finset.subset_insert u₀ _))
        (hdom' ▸ Finset.insert_subset_iff.mpr
          ⟨(by decide : ({2, 6, 7} : Finset (Fin 8)) ⊆ {0, 1, 2, 3, 6, 7}) hu₀mem, hsub⟩)
        (fun h6 ↦ by
          rw [hdom', Finset.mem_insert] at h6 ⊢
          rcases h6 with h6eq | h6'
          · rw [← h6eq, annexTree1_parent, annexParent1_apply] at hpar
            exact Or.inr hpar
          · exact Or.inr (h63 h6'))
        (fun h7 ↦ by
          rw [hdom', Finset.mem_insert] at h7 ⊢
          rcases h7 with h7eq | h7'
          · rw [← h7eq, annexTree1_parent, annexParent1_apply] at hpar
            exact Or.inr hpar
          · exact Or.inr (h73 h7'))
        fun B' hB' ↦ hbags B' (hperm'.mem_iff.mp (List.mem_cons_of_mem B hB'))
    have hrun_rec : ∀ {u₀ v₀ : Fin 8}, annexEquiv1 u₀ = v₀ → B.left = {u₀} → B.right = {v₀} →
        u₀ ∈ ({6, 7} : Finset (Fin 8)) → annexTree1.parent u₀ = 3 → annexTree2.parent v₀ = 1 →
        annexTree1.children u₀ = ∅ → annexTree2.children v₀ = ∅ → (3 : Fin 8) ∉ st.nodeBij.dom →
        applyRule1Loop annexLabeledTree1 annexLabeledTree2 st = some annexFinalState := by
      intro u₀ v₀ huv₀ hL₀ hR₀ hu₀mem hpar3 hpar1 hch1 hch2 h3
      have hne3 : u₀ ≠ 3 := by rintro rfl; exact absurd hu₀mem (by decide)
      obtain ⟨B3, hB3, hu3⟩ := hcov 3 h3
      have hB3eq : B3 = annexEquivBagRed := by
        rcases hbags B3 hB3 with rfl | rfl | rfl | rfl | rfl <;>
          simp [annexFinalBag_left, annexReducedRedBag_left, annexEquivBagRed_left,
            annexLabelLeafBag64_left, annexLabelLeafBag75_left] at hu3
        rfl
      have hredMem : annexEquivBagRed ∈ st.bags := hB3eq ▸ hB3
      have hBneRed : B ≠ annexEquivBagRed := fun heq ↦ by
        rw [heq, annexEquivBagRed_left] at hL₀
        exact hne3 (Finset.mem_singleton.mp (hL₀ ▸ (by decide : (3 : Fin 8) ∈ ({2,
          3} : Finset (Fin 8))))).symm
      obtain ⟨bs₁, hbs₁, hperm₁⟩ := deletePairInBags_singleton_perm u₀ v₀ B hL₀ hR₀
        hU.structInv.bags_nodup hBmem (huniq B hBmem u₀ (hL₀ ▸ Finset.mem_singleton_self u₀))
      have hnd₁ := (List.Perm.nodup_iff hperm₁).mpr hU.structInv.bags_nodup
      have hred₁ : annexEquivBagRed ∈ bs₁ :=
        (List.mem_cons.mp (hperm₁.symm.mem_iff.mp hredMem)).resolve_left hBneRed.symm
      obtain ⟨bs₂, hbs₂, hperm₂⟩ := deletePairInBags_shrink_perm 3 1 annexEquivBagRed
        annexReducedRedBag (by simp) (by simp)
        (by rw [annexReducedRedBag_left, annexEquivBagRed_left]; decide)
        (by simp)
        (List.nodup_cons.mp hnd₁).2 hred₁ fun B' hB' hne' ↦
          huniq _ hredMem 3 (by simp) B'
            (hperm₁.mem_iff.mp (List.mem_cons_of_mem B hB')) hne'
      have hredNot1 : annexReducedRedBag ∉ bs₁ := fun hm' ↦
        Finset.disjoint_left.mp
          (pairwise_rel_of_symm ⟨fun _ _ h ↦ h.symm⟩ hU.structInv.bags_pairwise_left
            hredMem (hperm₁.mem_iff.mp (List.mem_cons_of_mem B hm'))
            (bag_ne_of_left_ne (by rw [annexEquivBagRed_left, annexReducedRedBag_left]; decide)))
          (by simp : (2 : Fin 8) ∈ annexEquivBagRed.left)
          (by simp : (2 : Fin 8) ∈ annexReducedRedBag.left)
      have hbags_bs₂ : ∀ B' ∈ bs₂, B' = annexFinalBag ∨ B' = annexReducedRedBag ∨
          B' = annexLabelLeafBag64 ∨ B' = annexLabelLeafBag75 := fun B' hB' ↦ by
        have hnd₂ : (annexEquivBagRed :: bs₂).Nodup :=
          (List.Perm.nodup_iff hperm₂).mpr
            (List.nodup_cons.mpr ⟨hredNot1, (List.nodup_cons.mp hnd₁).2⟩)
        have hm := List.mem_cons.mp (hperm₂.mem_iff.mp (List.mem_cons_of_mem _ hB'))
        rcases hm with rfl | hm₁
        · exact Or.inr (Or.inl rfl)
        · rcases hbags B' (hperm₁.mem_iff.mp (List.mem_cons_of_mem B hm₁)) with
            rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact False.elim ((List.nodup_cons.mp hnd₂).1 hB')
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      have hu₀not := hnot_dom B hBmem u₀ (hL₀ ▸ Finset.mem_singleton_self u₀)
      obtain ⟨st', hmap, hU', hdom', hldom', hbags', hcol'⟩ :=
        mapNodes_rec31_step hU hcol huv₀ hu₀not
        hpar3 hpar1 (by simp [h3, hne3.symm]) (h01 (by decide)) B hBmem hL₀ hR₀ hbs₁ hbs₂
        (fun _ _ ↦ by rw [hch1, hch2]; right; exact ⟨Finset.disjoint_empty_right _,
          Finset.disjoint_empty_right _⟩)
        (fun B' hB' ↦ by
          rcases hbags_bs₂ B' hB' with rfl | rfl | rfl | rfl
          · right; simp
          · right; simp
          · left; simp
          · left; simp)
      have hlt : unmappedNodes st'.nodeBij < n := by
        rw [← hn, unmappedNodes_def, unmappedNodes_def, hdom']
        have h3not' : (3 : Fin 8) ∉ insert u₀ st.nodeBij.dom := by simp [h3, hne3.symm]
        have hc2 : (insert (3 : Fin 8) (insert u₀ st.nodeBij.dom)).card =
          st.nodeBij.dom.card + 2 := by
          rw [Finset.card_insert_of_notMem h3not', Finset.card_insert_of_notMem hu₀not]
        have hle : (insert (3 : Fin 8) (insert u₀ st.nodeBij.dom)).card ≤ Fintype.card (Fin 8) :=
          Finset.card_le_univ _
        omega
      have hlb' : st'.labelBij = annexFinalLabelPartialBij := by
        rw [annexFinalLabelPartialBij_def]; refine annexLabelBij_eq_of_dom hU' ?_
        rw [hldom', hlb, annexFinalLabelPartialBij_dom]
        have hlu : annexLabel1 u₀ ∈ ({Latin3.A, .B, .C} : Finset Latin3) := by
          cases annexLabel1 u₀ <;> decide
        rw [Finset.insert_eq_self.mpr hlu, Finset.insert_eq_self.mpr (by decide : Latin3.A ∈ ({.A,
          .B, .C} : Finset Latin3))]
      rw [applyRule1Loop_def, hfind]; dsimp only
      rw [choose_singleton_left hL₀, choose_singleton_right hR₀,
        hmap]; dsimp only; rw [dite_eq_left (hn ▸ hlt)]
      exact ih _ hlt st' rfl hU' hlb' hcol'
        (h01.trans (hdom' ▸ (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
        (hdom' ▸ Finset.insert_subset_iff.mpr ⟨by decide,
          Finset.insert_subset_iff.mpr
            ⟨(by decide : ({6, 7} : Finset (Fin 8)) ⊆ {0, 1, 2, 3, 6, 7}) hu₀mem, hsub⟩⟩)
        (fun _ ↦ by rw [hdom']; exact Finset.mem_insert_self 3 _)
        (fun _ ↦ by rw [hdom']; exact Finset.mem_insert_self 3 _)
        fun B' hB' ↦ by rcases hbags_bs₂ B' (hbags' ▸ hB') with rfl | rfl | rfl | rfl <;> simp
    rcases hBsing with rfl | rfl | rfl
    · have h3mem : (3 : Fin 8) ∈ st.nodeBij.dom := by
        by_contra h3n; obtain ⟨B', hB', hu3⟩ := hcov 3 h3n
        have hB'eq : B' = annexEquivBagRed := by
          rcases hbags B' hB' with rfl | rfl | rfl | rfl | rfl <;>
            simp [annexFinalBag_left, annexReducedRedBag_left, annexEquivBagRed_left,
              annexLabelLeafBag64_left, annexLabelLeafBag75_left] at hu3
          rfl
        have hne : B' ≠ annexReducedRedBag := fun h ↦ by
          rw [h, annexReducedRedBag_left] at hu3; revert hu3; decide
        exact Finset.disjoint_left.mp
          (pairwise_rel_of_symm ⟨fun _ _ h ↦ h.symm⟩ hU.structInv.bags_pairwise_left
            hBmem hB' hne.symm)
          (by simp : (2 : Fin 8) ∈ annexReducedRedBag.left)
          (by rw [hB'eq]; simp : (2 : Fin 8) ∈ B'.left)
      refine hrun_sing (u₀ := 2) (v₀ := 2) (by simp [annexEquiv1_apply])
        annexReducedRedBag_left annexReducedRedBag_right (by decide)
        (by rw [annexTree1_parent, annexParent1_apply]; exact h01 (by decide))
        (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
        fun B' hB' hne ↦ by
          rw [annexTree1_children_val 2, annexTree2_children_val 2]
          rcases hbags B' hB' with rfl | rfl | rfl | rfl | rfl
          · left; simp [annexFinalBag_left, annexFinalBag_right]
          · exact absurd rfl hne
          · exact False.elim (hnot_dom annexEquivBagRed hB' 3 (by simp) h3mem)
          · right; simp
          · right; simp
    · by_cases h3 : (3 : Fin 8) ∈ st.nodeBij.dom
      · exact hrun_sing (u₀ := 6) (v₀ := 4) (by simp [annexEquiv1_apply])
          annexLabelLeafBag64_left annexLabelLeafBag64_right (by decide)
          (by rw [annexTree1_parent, annexParent1_apply]; exact h3)
          (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
          (fun _ _ _ ↦ by
            rw [annexTree1_children_val 6, annexTree2_children_val 4]; right
            exact ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩)
      · exact hrun_rec (u₀ := 6) (v₀ := 4) (by simp [annexEquiv1_apply])
          annexLabelLeafBag64_left annexLabelLeafBag64_right (by decide)
          (by simp [annexParent1_apply]) (by simp [annexParent2_apply])
          (by rw [annexTree1_children_val]; rfl) (by rw [annexTree2_children_val]; rfl) h3
    · by_cases h3 : (3 : Fin 8) ∈ st.nodeBij.dom
      · exact hrun_sing (u₀ := 7) (v₀ := 5) (by simp [annexEquiv1_apply])
          annexLabelLeafBag75_left annexLabelLeafBag75_right (by decide)
          (by rw [annexTree1_parent, annexParent1_apply]; exact h3)
          (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
          (fun _ _ _ ↦ by
            rw [annexTree1_children_val 7, annexTree2_children_val 5]; right
            exact ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩)
      · exact hrun_rec (u₀ := 7) (v₀ := 5) (by simp [annexEquiv1_apply])
          annexLabelLeafBag75_left annexLabelLeafBag75_right (by decide)
          (by simp [annexParent1_apply]) (by simp [annexParent2_apply])
          (by rw [annexTree1_children_val]; rfl) (by rw [annexTree2_children_val]; rfl) h3

private lemma annex_applyDeductionClosure_eval {stL : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 stL)
    (hnb : stL.nodeBij = annexAfterEquivNodePartialBij)
    (hlb : stL.labelBij = annexAfterEquivLabelPartialBij)
    (hpermB : stL.bags.Perm [annexLabelLeafBag75, annexFinalBag])
    (hcols : stL.collections = [annexRedCollection, annexLeafCollection] ∨
      stL.collections = [annexLeafCollection, annexRedCollection]) :
    applyDeductionClosure annexLabeledTree1 annexLabeledTree2 stL = some annexFinalState := by
  obtain ⟨st_r2, hr2, hU_r2, hnb_r2, hlb_r2, hperm_r2, hcol_r2⟩ :=
    annex_rule2Loop_eval hU hnb hlb hpermB hcols
  have hr1 : applyRule1Loop annexLabeledTree1 annexLabeledTree2 st_r2 = some annexFinalState :=
    annex_finalRule1Loop_of_inv (unmappedNodes st_r2.nodeBij) st_r2 rfl hU_r2 hlb_r2 hcol_r2
      (by rw [hnb_r2, annexAfterEquivNodePartialBij_dom])
      (by rw [hnb_r2, annexAfterEquivNodePartialBij_dom]; decide)
      (fun h6 ↦ by
        rw [hnb_r2, annexAfterEquivNodePartialBij_dom] at h6
        exact absurd h6 (by decide))
      (fun h7 ↦ by
        rw [hnb_r2, annexAfterEquivNodePartialBij_dom] at h7
        exact absurd h7 (by decide))
      fun B hB ↦ by
        have hm := hperm_r2.mem_iff.mp hB
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> simp
  have hlt : unmappedNodes annexFinalState.nodeBij < unmappedNodes stL.nodeBij ∨
      annexFinalState.totalCollectionBlocks < stL.totalCollectionBlocks := by
    left; rw [unmappedNodes_def, unmappedNodes_def, annexFinalState_nodeBij,
      annexFinalNodePartialBij_dom, hnb, annexAfterEquivNodePartialBij_dom]; decide
  have hr2_fin : applyRule2Loop annexLabeledTree1 annexLabeledTree2 annexFinalState =
      some annexFinalState := applyRule2Loop_collections_nil annexFinalState_collections
  have hfind_fin : findSingletonBag annexFinalState.bags = none := by
    rw [findSingletonBag_eq_none_iff]; intro B hB
    rw [annexFinalState_bags, annexFinalBags_def, List.mem_singleton] at hB
    subst hB; simp [annexFinalBag_left]
  have hr1_fin : applyRule1Loop annexLabeledTree1 annexLabeledTree2 annexFinalState =
      some annexFinalState := by rw [applyRule1Loop_def, hfind_fin]
  have hnot_lt : ¬(unmappedNodes annexFinalState.nodeBij < unmappedNodes annexFinalState.nodeBij ∨
      annexFinalState.totalCollectionBlocks < annexFinalState.totalCollectionBlocks) := by
    rintro (h | h) <;> exact lt_irrefl _ h
  have hr3_L : applyRule3Filter annexLabeledTree1 annexLabeledTree2 stL = some stL := by
    have hL0 : ∀ C ∈ stL.collections, ∀ n ∈ C.support, ∀ (a : Latin3)
        (_ha : a ∈ stL.labelBij.dom), leftMonoBlock annexLabel1 C n a = ∅ := by
      intro C hC n hn a ha
      rw [hlb, annexAfterEquivLabelPartialBij_dom, Finset.mem_insert,
        Finset.mem_singleton] at ha
      ext P; simp only [Finset.notMem_empty, iff_false, mem_leftMonoBlock_iff]
      rintro ⟨hP, _, hPa⟩
      rcases hcols with hc | hc <;> rw [hc] at hC <;>
        rcases List.mem_cons.mp hC with rfl | hC'
      · rw [annexRedCollection_support] at hn
        have hn2 := Finset.mem_singleton.mp hn
        subst hn2; rw [annexRedCollection_level_two_left, Finset.mem_singleton] at hP
        subst hP; have := hPa 2 (by decide)
        rw [annexLabel1_vals.2.2.1] at this; rcases ha with rfl | rfl <;> simp at this
      · obtain rfl := List.mem_singleton.mp hC'
        rw [annexLeafCollection_support] at hn
        have hn1 := Finset.mem_singleton.mp hn
        subst hn1; rw [annexLeafCollection_level_one_left, Finset.mem_singleton] at hP
        subst hP; have := hPa 6 (by decide)
        rw [annexLabel1_vals.2.2.2.2.2.2.1] at this
        rcases ha with rfl | rfl <;> simp at this
      · rw [annexLeafCollection_support] at hn
        have hn1 := Finset.mem_singleton.mp hn
        subst hn1; rw [annexLeafCollection_level_one_left, Finset.mem_singleton] at hP
        subst hP; have := hPa 6 (by decide)
        rw [annexLabel1_vals.2.2.2.2.2.2.1] at this
        rcases ha with rfl | rfl <;> simp at this
      · obtain rfl := List.mem_singleton.mp hC'
        rw [annexRedCollection_support] at hn
        have hn2 := Finset.mem_singleton.mp hn
        subst hn2; rw [annexRedCollection_level_two_left, Finset.mem_singleton] at hP
        subst hP; have := hPa 2 (by decide)
        rw [annexLabel1_vals.2.2.1] at this; rcases ha with rfl | rfl <;> simp at this
    have hR0 : ∀ C ∈ stL.collections, ∀ n ∈ C.support, ∀ (a : Latin3)
        (ha : a ∈ stL.labelBij.dom),
        rightMonoBlock annexLabel2 C n (stL.labelBij.apply a ha) = ∅ := by
      have hval : ∀ (lb : PartialBij Latin3 Greek3), lb = annexAfterEquivLabelPartialBij →
          ∀ (a : Latin3) (ha : a ∈ lb.dom), lb.apply a ha = .β ∨ lb.apply a ha = .γ := by
        rintro lb rfl a ha
        rw [annexAfterEquivLabelPartialBij_apply a ha]
        rw [annexAfterEquivLabelPartialBij_dom, Finset.mem_insert,
          Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [annexCipher_apply]
      intro C hC n hn a ha
      have hb := hval stL.labelBij hlb a ha
      ext Q; simp only [Finset.notMem_empty, iff_false, mem_rightMonoBlock_iff]
      rintro ⟨hQ, _, hQb⟩
      rcases hcols with hc | hc <;> rw [hc] at hC <;>
        rcases List.mem_cons.mp hC with rfl | hC'
      · rw [annexRedCollection_support] at hn
        have hn2 := Finset.mem_singleton.mp hn
        subst hn2; rw [annexRedCollection_level_two_right, Finset.mem_singleton] at hQ
        subst hQ; have := hQb 1 (by decide)
        rw [annexLabel2_vals.2.1] at this; rcases hb with hb' | hb' <;> simp [hb'] at this
      · obtain rfl := List.mem_singleton.mp hC'
        rw [annexLeafCollection_support] at hn
        have hn1 := Finset.mem_singleton.mp hn
        subst hn1; rw [annexLeafCollection_level_one_right, Finset.mem_singleton] at hQ
        subst hQ; have := hQb 4 (by decide)
        rw [annexLabel2_vals.2.2.2.2.1] at this
        rcases hb with hb' | hb' <;> simp [hb'] at this
      · rw [annexLeafCollection_support] at hn
        have hn1 := Finset.mem_singleton.mp hn
        subst hn1; rw [annexLeafCollection_level_one_right, Finset.mem_singleton] at hQ
        subst hQ; have := hQb 4 (by decide)
        rw [annexLabel2_vals.2.2.2.2.1] at this
        rcases hb with hb' | hb' <;> simp [hb'] at this
      · obtain rfl := List.mem_singleton.mp hC'
        rw [annexRedCollection_support] at hn
        have hn2 := Finset.mem_singleton.mp hn
        subst hn2; rw [annexRedCollection_level_two_right, Finset.mem_singleton] at hQ
        subst hQ; have := hQb 1 (by decide)
        rw [annexLabel2_vals.2.1] at this; rcases hb with hb' | hb' <;> simp [hb'] at this
    exact applyRule3Filter_eq_self_of_no_singleton hU.structInv
      (fun C hC n hn a ha ↦ by rw [hL0 C hC n hn a ha, hR0 C hC n hn a ha])
      (fun C hC n hn a ha ↦ by rw [hL0 C hC n hn a ha, Finset.card_empty]; decide)
  have hr3_fin : applyRule3Filter annexLabeledTree1 annexLabeledTree2 annexFinalState =
      some annexFinalState := applyRule3Filter_collections_nil annexFinalState_collections
  rw [applyDeductionClosure_def, hr3_L]; dsimp only
  rw [hr2]; dsimp only; rw [hr1]; dsimp only
  rw [dite_eq_left hlt, applyDeductionClosure_def, hr3_fin]; dsimp only
  rw [hr2_fin]; dsimp only; rw [hr1_fin]; dsimp only; rw [dite_eq_right hnot_lt]

/-- Operational Deduction Closure stage inside `runPreprocessing` (`applyDeductionClosure` on the
post-Label-filter state `stL`): reaches `annexFinalState` (`nodeBij = annexFinalNodePartialBij`,
`labelBij = annexFinalLabelPartialBij`, `bags = annexFinalBags`, `collections = []`,
`searchSpaceCard = 2`, `logRatio < 0`). -/
theorem annex_deductionClosure_stage {stL : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hpre : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyAHUFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyLabelFilter annexLabeledTree1 annexLabeledTree2) = some stL) :
    ∃ st₄, applyDeductionClosure annexLabeledTree1 annexLabeledTree2 stL = some st₄ ∧
      st₄.nodeBij = annexFinalNodePartialBij ∧ st₄.labelBij = annexFinalLabelPartialBij ∧
      st₄.bags = annexFinalBags ∧ st₄.collections = [] ∧
      searchSpaceCard st₄.bags st₄.collections = 2 ∧
      logRatio annexTree1 st₄.bags st₄.collections < 0 := by
  obtain ⟨st₃', stL₀, hpre₃, hlab, hU_L, hnb, hlb, hpermB, hcols⟩ := annex_postLabel_state
  have hpreL := Option.bind_eq_some_iff.mpr ⟨st₃', hpre₃, hlab⟩
  obtain rfl : stL = stL₀ := Option.some.inj (hpre.symm.trans hpreL)
  exact ⟨annexFinalState, annex_applyDeductionClosure_eval hU_L hnb hlb hpermB hcols,
    annexFinalState_nodeBij, annexFinalState_labelBij, annexFinalState_bags,
    annexFinalState_collections,
    by rw [annexFinalState_bags, annexFinalState_collections]; exact searchSpaceCard_annexFinalBags,
    by rw [annexFinalState_bags, annexFinalState_collections]
       exact logRatio_annexFinalBags_lt_zero⟩

/-- Unified Table 1 execution trace combining all preprocessing filter stages and Deduction Rule
closures on `annexLabeledTree1` and `annexLabeledTree2`. -/
theorem annex_table1_trace :
    let st₀ := initAlgoState (α₁ := Latin3) (α₂ := Greek3) (V₁ := Fin 8) (V₂ := Fin 8) rfl
    ∃ st₁ st₁' st₂ st₃ st₃' stL st₄,
      applyDepthFilter annexLabeledTree1 annexLabeledTree2 st₀ = some st₁ ∧
      st₁.bags.Perm (depthRootBag annexTree1 annexTree2 :: annexDepthBags) ∧
      searchSpaceCard st₁.bags st₁.collections = 144 ∧
      0 < logRatio annexTree1 st₁.bags st₁.collections ∧
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₁ = some st₁' ∧
      st₁'.bags.Perm annexDepthBags ∧
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 st₁' = some st₂ ∧
      st₂.bags.Perm st₁'.bags ∧
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₂ = some st₂ ∧
      applyAHUFilter annexLabeledTree1 annexLabeledTree2 st₂ = some st₃ ∧
      st₃.bags.Perm (annexEquivLeafBag :: annexEquivBags) ∧
      searchSpaceCard st₃.bags st₃.collections = 48 ∧
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 st₃ = some st₃' ∧
      st₃'.bags.Perm annexEquivBags ∧
      applyLabelFilter annexLabeledTree1 annexLabeledTree2 st₃' = some stL ∧
      stL.bags.Perm [annexLabelLeafBag75, annexFinalBag] ∧
      stL.collections.Perm [annexRedCollection, annexLeafCollection] ∧
      applyDeductionClosure annexLabeledTree1 annexLabeledTree2 stL = some st₄ ∧
      st₄ = annexFinalState ∧
      searchSpaceCard st₄.bags st₄.collections = 2 ∧
      logRatio annexTree1 st₄.bags st₄.collections < 0 := by
  obtain ⟨st₁, h1, _, _, hperm₁, _, hcard₁, hlog₁⟩ := annex_depthFilter_stage
  obtain ⟨st₁', hr1, _, _, hperm₁', _, _, _⟩ := annex_depthRule1_stage h1
  have hpre₁ : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₁' :=
    Option.bind_eq_some_iff.mpr ⟨st₁, h1, hr1⟩
  obtain ⟨st₂, h2, _, _, hperm₂, _, _, hr2, _, _⟩ := annex_parentSigFilter_stage hpre₁
  have hpre₂ : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₂ :=
    Option.bind_eq_some_iff.mpr ⟨st₂, Option.bind_eq_some_iff.mpr ⟨st₁', hpre₁, h2⟩, hr2⟩
  obtain ⟨st₃, h3, _, _, hperm₃, _, hcard₃, _⟩ := annex_ahuFilter_stage hpre₂
  obtain ⟨st₃', hr3, _, _, hperm₃', _, _, _⟩ := annex_ahuRule1_stage hpre₂ h3
  have hpre₃ : (applyDepthFilter annexLabeledTree1 annexLabeledTree2 annexInitState >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyParentSigFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2 >>=
      applyAHUFilter annexLabeledTree1 annexLabeledTree2 >>=
      applyRule1Loop annexLabeledTree1 annexLabeledTree2) = some st₃' :=
    Option.bind_eq_some_iff.mpr ⟨st₃, Option.bind_eq_some_iff.mpr ⟨st₂, hpre₂, h3⟩, hr3⟩
  obtain ⟨stL, hlab, _, _, hpermB, hpermC, _⟩ := annex_labelFilter_stage hpre₃
  obtain ⟨st₄, hclos, hnb₄, hlb₄, hbags₄, hcol₄, hcard₄, hlog₄⟩ :=
    annex_deductionClosure_stage (Option.bind_eq_some_iff.mpr ⟨st₃', hpre₃, hlab⟩)
  exact ⟨st₁, st₁', st₂, st₃, st₃', stL, st₄, h1, hperm₁, hcard₁, hlog₁, hr1, hperm₁', h2,
    hperm₂, hr2, h3, hperm₃, hcard₃, hr3, hperm₃', hlab, hpermB, hpermC, hclos,
    AlgoState.ext (hnb₄.trans annexFinalState_nodeBij.symm)
      (hlb₄.trans annexFinalState_labelBij.symm) (hbags₄.trans annexFinalState_bags.symm)
      (hcol₄.trans annexFinalState_collections.symm),
    hcard₄, hlog₄⟩

/-! ### 6. End-to-End Operational Preprocessing Trace (`runPreprocessing`) -/

/-- Full operational preprocessing pipeline on Appendix B yields `some annexFinalState`. -/
theorem annex_runPreprocessing_eq :
    runPreprocessing annexLabeledTree1 annexLabeledTree2 rfl = some annexFinalState := by
  obtain ⟨st₁, st₁', st₂, st₃, st₃', stL, st₄, h1, _, _, _, hr1, _, h2, _, hr2, h3, _, _, hr3,
    _, hlab, _, _, hclos, hst₄, _, _⟩ := annex_table1_trace
  simp only [runPreprocessing_def, Bind.bind]
  rw [h1, Option.bind_some, hr1, Option.bind_some, h2, Option.bind_some, hr2, Option.bind_some,
    h3, Option.bind_some, hr3, Option.bind_some, hlab, Option.bind_some, hclos, hst₄]

/-- End-to-end operational specification of `runPreprocessing` on Appendix B:
exact final state components, `searchSpaceCard = 2`, `logRatio < 0`, all three global algorithm
invariants (`AlgoStructInv`, `AlgoUniversalConsistent`, `AlgoExecInv`), and extension compatibility
with both `annexCiphering1` and `annexCiphering2`. -/
theorem annex_runPreprocessing_spec :
    ∃ st, runPreprocessing annexLabeledTree1 annexLabeledTree2 rfl = some st ∧
      st.nodeBij = annexFinalNodePartialBij ∧ st.labelBij = annexFinalLabelPartialBij ∧
      st.bags = annexFinalBags ∧ st.collections = [] ∧
      searchSpaceCard st.bags st.collections = 2 ∧ logRatio annexTree1 st.bags st.collections < 0 ∧
      AlgoStructInv annexLabeledTree1 annexLabeledTree2 st ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st ∧
      AlgoExecInv annexLabeledTree1 annexLabeledTree2 st ∧
      st.nodeBij.ExtendsBy annexCiphering1 ∧ st.nodeBij.ExtendsBy annexCiphering2 := by
  have hrun := annex_runPreprocessing_eq
  refine ⟨annexFinalState, hrun, annexFinalState_nodeBij, annexFinalState_labelBij,
    annexFinalState_bags, annexFinalState_collections,
    by rw [annexFinalState_bags, annexFinalState_collections]; exact searchSpaceCard_annexFinalBags,
    by rw [annexFinalState_bags, annexFinalState_collections]
       exact logRatio_annexFinalBags_lt_zero,
    runPreprocessing_structInv annexLabeledTree1 annexLabeledTree2 rfl hrun,
    runPreprocessing_universalConsistent annexLabeledTree1 annexLabeledTree2 rfl hrun,
    runPreprocessing_execInv annexLabeledTree1 annexLabeledTree2 rfl hrun, ?_, ?_⟩
  · rw [PartialBij.extendsBy_def]; intro u hu
    simp [annexCiphering1_apply]
  · rw [PartialBij.extendsBy_def]; intro u hu
    have hu' : u ∈ annexFinalNodePartialBij.dom := annexFinalState_nodeBij ▸ hu
    simpa [annexCiphering2_apply] using annexFinalState_consistent.2.1.apply_eq hu'

/-! ### 7. Operational `mapNodes` Appendix B Trace Note (`article.tex:994`) -/

private lemma annex_universalConsistent_of_state {S : Finset (Fin 8)}
    {bs : List (Bag (Fin 8) (Fin 8))}
    (hS : S ⊆ {0, 1, 2, 3, 6, 7})
    (hpwL : bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left))
    (hpwR : bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right))
    (hunL : (bs.map Bag.left).toFinset.biUnion id = Finset.univ \ S)
    (hunR : (bs.map Bag.right).toFinset.biUnion id = Finset.univ \ S.image annexEquiv1)
    (hcons1 : ∀ B ∈ bs, B.ConsistentWith annexIsom1)
    (hcons2 : ∀ B ∈ bs, B.ConsistentWith annexIsom2) :
    AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2
      ⟨PartialBij.ofEquiv S annexEquiv1, annexFinalLabelPartialBij, bs, []⟩ := by
  rw [algoUniversalConsistent_def]
  have hS_struct : AlgoStructInv annexLabeledTree1 annexLabeledTree2
      ⟨PartialBij.ofEquiv S annexEquiv1, annexFinalLabelPartialBij, bs, []⟩ := by
    rw [algoStructInv_def]
    refine ⟨?_, ?_, hpwL, hpwR, fun _ hC ↦ by simp at hC, List.Pairwise.nil, List.Pairwise.nil,
      fun _ _ _ hC ↦ by simp at hC, ?_, ?_⟩
    · rw [annexFinalLabelPartialBij_dom]; intro a _; rw [LabeledTree.mem_alphabet_iff]
      cases a
      · exact ⟨2, annexLabel1_vals.2.2.1⟩
      · exact ⟨0, annexLabel1_vals.1⟩
      · exact ⟨1, annexLabel1_vals.2.1⟩
    · intro b hb; rw [PartialBij.mem_img_iff_exists] at hb; obtain ⟨a, ha, rfl⟩ := hb
      rw [annexFinalLabelPartialBij_apply a ha, LabeledTree.mem_alphabet_iff]
      cases a <;> simp only [annexCipher_apply]
      · exact ⟨1, annexLabel2_vals.2.1⟩
      · exact ⟨0, annexLabel2_vals.1⟩
      · exact ⟨3, annexLabel2_vals.2.2.2.1⟩
    · rw [AlgoState.leftBlocks_biUnion_eq]; dsimp only
      simp only [List.foldr_nil, Finset.union_empty, PartialBij.ofEquiv_dom]; exact hunL
    · rw [AlgoState.rightBlocks_biUnion_eq]; dsimp only
      simp only [List.foldr_nil, Finset.union_empty]; rw [hunR]; congr 1
      ext v; simp only [PartialBij.mem_img_iff_exists, PartialBij.ofEquiv_dom,
        PartialBij.ofEquiv_apply, Finset.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, heq⟩, fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, heq⟩⟩
  refine ⟨hS_struct, fun φ ↦ ?_⟩
  obtain ⟨h012367, h45, hlab_char⟩ := annex_ciphering_char φ
  rw [algoConsistent_def]
  refine ⟨?_, ?_, fun B hB ↦ ?_, fun _ hC ↦ by simp at hC⟩
  · rw [PartialBij.extendsBy_def]; intro u hu
    rw [PartialBij.ofEquiv_apply S annexEquiv1 hu]
    rw [PartialBij.ofEquiv_dom] at hu
    rw [h012367 u (hS hu)]
  · rw [labelExtendsBy_iff_extendsBy_labelMap hS_struct.labelBij_dom_subset,
    PartialBij.extendsBy_def]
    intro a ha; rw [annexFinalLabelPartialBij_apply a ha, hlab_char a]
  · rw [Bag.consistentWith_def]; intro u hu
    by_cases hu45 : u ∈ ({4, 5} : Finset (Fin 8))
    · have himg := (Bag.consistentWith_def B annexIsom1).mp (hcons1 B hB) u hu
      have himg2 := (Bag.consistentWith_def B annexIsom2).mp (hcons2 B hB) u hu
      rcases Finset.mem_insert.mp hu45 with rfl | hu5
      · have h6 : (6 : Fin 8) ∈ B.right := by simpa [annexIsom1_apply, annexEquiv1_apply] using himg
        have h7 : (7 : Fin 8) ∈ B.right := by
          simpa [annexIsom2_apply, annexEquiv2_apply] using himg2
        rcases Finset.mem_insert.mp (h45 4 (by decide)) with hφ | hφ
        · rw [hφ]; exact h6
        · rw [Finset.mem_singleton.mp hφ]; exact h7
      · obtain rfl : u = 5 := Finset.mem_singleton.mp hu5
        have h7 : (7 : Fin 8) ∈ B.right := by simpa [annexIsom1_apply, annexEquiv1_apply] using himg
        have h6 : (6 : Fin 8) ∈ B.right := by
          simpa [annexIsom2_apply, annexEquiv2_apply] using himg2
        rcases Finset.mem_insert.mp (h45 5 (by decide)) with hφ | hφ
        · rw [hφ]; exact h6
        · rw [Finset.mem_singleton.mp hφ]; exact h7
    · have hu_other : u ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 8)) := by fin_cases u <;> simp at hu45 ⊢
      rw [h012367 u hu_other]
      simpa [annexIsom1_apply] using (Bag.consistentWith_def B annexIsom1).mp (hcons1 B hB) u hu

private lemma annex_step22_to_finalState {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hdom : st.nodeBij.dom = {0, 1, 3, 6, 7}) (hlb : st.labelBij = annexFinalLabelPartialBij)
    (hbags : st.bags = [annexReducedRedBag, annexFinalBag]) (hcol : st.collections = []) :
    mapNodes annexLabeledTree1 annexLabeledTree2 (2 : Fin 8) (2 : Fin 8) st =
      some annexFinalState := by
  have hdel : deletePairInBags (2 : Fin 8) (2 : Fin 8) st.bags = some (true, [annexFinalBag]) := by
    rw [hbags, deletePairInBags_cons, dite_eq_left (by simp [annexReducedRedBag_left]),
      dite_eq_left (by simp [annexReducedRedBag_right]),
        dite_eq_right (by simp [annexReducedRedBag_left])]
  obtain ⟨_, _, stFin, hstFin, _, _, hmap_fn⟩ := mapExtend_split_nil_step hU hcol
    (u := 2) (v := 2) (by simp [annexEquiv1_apply]) (by rw [hdom]; decide) hdel
    (fun B hB ↦ by
      rw [List.mem_singleton.mp hB, annexTree1_children_val 2, annexTree2_children_val 2]
      left; simp [annexFinalBag_left, annexFinalBag_right])
  have hmap := hmap_fn (by
      rw [hstFin]; dsimp only; rw [annexTree1_parent, annexParent1_apply, extBijExtend_dom,
        hdom]; decide)
    (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
  have hUfin := mapNodes_universalConsistent hU
    (fun φ ↦ (annex_ciphering_char φ).1 2 (by decide) ▸ by simp [annexEquiv1_apply]) hmap
  have hnbFin : stFin.nodeBij = annexFinalNodePartialBij := by
    rw [annexFinalNodePartialBij_def]; refine annexNodeBij_eq_of_dom hUfin ?_
    rw [hstFin]; dsimp only; rw [extBijExtend_dom, hdom]; ext x; fin_cases x <;> decide
  have hlbFin : stFin.labelBij = annexFinalLabelPartialBij := by
    rw [annexFinalLabelPartialBij_def]; refine annexLabelBij_eq_of_dom hUfin ?_
    rw [hstFin]; dsimp only; rw [extBijExtend_dom, hlb, annexFinalLabelPartialBij_dom,
      annexLabel1_vals.2.2.1]
    exact Finset.insert_eq_self.mpr (by decide)
  have hstEq : stFin = annexFinalState :=
    AlgoState.ext (hnbFin.trans annexFinalState_nodeBij.symm)
      (hlbFin.trans annexFinalState_labelBij.symm)
      (by rw [hstFin, annexFinalState_bags, annexFinalBags_def])
      (by rw [hstFin, annexFinalState_collections])
  exact hstEq ▸ hmap

/-- **Operational `mapNodes` Appendix B Trace Note (`article.tex:994`, `arXiv:2105.05685v1`)**:
(a) Calling `mapNodes` on `(3, 1)` ($u_4 \mapsto v_2$) from the intermediate Appendix B state
reduces `annexEquivBagRed` ($B_C = (\{2, 3\}, \{1, 2\})$) to `[annexReducedRedBag]`
($(\{2\}, \{2\})$, i.e. $u_3 \mapsto v_3$), and then mapping `(2, 2)` yields `annexFinalState`
(`annexFinalBags`); likewise, starting from `(7, 5)` ($u_8 \mapsto v_6$) before `(3, 1)` triggers
the parent call `(3, 1)`, shrinks $B_C$ to `annexReducedRedBag`, and after `(6, 4)` and `(2, 2)`
yields `annexFinalState`.
(b) Attempting `mapNodes annexLabeledTree1 annexLabeledTree2 2 1 st` on any state `st` extending
`(3, 1)` returns `none` (contradicting `article.tex:994`, which claims $B_C$ reduces to
$(u_3, v_2)$ and maps `u_3` with `v_2`). -/
theorem annex_erratum_L994_mapNodes :
    (let stPre31 : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
      ⟨PartialBij.ofEquiv {0, 1, 6, 7} annexEquiv1, annexFinalLabelPartialBij,
        [annexEquivBagRed, annexFinalBag], []⟩
    ∃ stRed, mapNodes annexLabeledTree1 annexLabeledTree2 (3 : Fin 8) (1 : Fin 8) stPre31 =
        some stRed ∧
      stRed.bags = [annexReducedRedBag, annexFinalBag] ∧
      mapNodes annexLabeledTree1 annexLabeledTree2 (2 : Fin 8) (2 : Fin 8) stRed =
        some annexFinalState) ∧
    (let stPre75 : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
      ⟨annexAfterEquivNodePartialBij, annexFinalLabelPartialBij,
        [annexLabelLeafBag75, annexLabelLeafBag64, annexEquivBagRed, annexFinalBag], []⟩
    ∃ st75 st64,
      mapNodes annexLabeledTree1 annexLabeledTree2 (7 : Fin 8) (5 : Fin 8) stPre75 = some st75 ∧
      st75.bags = [annexLabelLeafBag64, annexReducedRedBag, annexFinalBag] ∧
      mapNodes annexLabeledTree1 annexLabeledTree2 (6 : Fin 8) (4 : Fin 8) st75 = some st64 ∧
      st64.bags = [annexReducedRedBag, annexFinalBag] ∧
      mapNodes annexLabeledTree1 annexLabeledTree2 (2 : Fin 8) (2 : Fin 8) st64 =
        some annexFinalState) ∧
    (∀ st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3,
      (∃ h3 : (3 : Fin 8) ∈ st.nodeBij.dom, st.nodeBij.apply 3 h3 = (1 : Fin 8)) →
      mapNodes annexLabeledTree1 annexLabeledTree2 (2 : Fin 8) (1 : Fin 8) st = none) := by
  have hcons1_red : annexEquivBagRed.ConsistentWith annexIsom1 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexEquivBagRed_left] at hu
    simp only [annexEquivBagRed_right, annexIsom1_apply, annexEquiv1_apply]; fin_cases hu <;> decide
  have hcons2_red : annexEquivBagRed.ConsistentWith annexIsom2 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexEquivBagRed_left] at hu
    simp only [annexEquivBagRed_right, annexIsom2_apply, annexEquiv2_apply]; fin_cases hu <;> decide
  have hcons1_75 : annexLabelLeafBag75.ConsistentWith annexIsom1 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexLabelLeafBag75_left] at hu
    rw [Finset.mem_singleton.mp hu]; simp [annexLabelLeafBag75_right, annexIsom1_apply,
      annexEquiv1_apply]
  have hcons2_75 : annexLabelLeafBag75.ConsistentWith annexIsom2 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexLabelLeafBag75_left] at hu
    rw [Finset.mem_singleton.mp hu]; simp [annexLabelLeafBag75_right, annexIsom2_apply,
      annexEquiv2_apply]
  have hcons1_64 : annexLabelLeafBag64.ConsistentWith annexIsom1 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexLabelLeafBag64_left] at hu
    rw [Finset.mem_singleton.mp hu]; simp [annexLabelLeafBag64_right, annexIsom1_apply,
      annexEquiv1_apply]
  have hcons2_64 : annexLabelLeafBag64.ConsistentWith annexIsom2 := by
    rw [Bag.consistentWith_def]; intro u hu; rw [annexLabelLeafBag64_left] at hu
    rw [Finset.mem_singleton.mp hu]; simp [annexLabelLeafBag64_right, annexIsom2_apply,
      annexEquiv2_apply]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hU31 := annex_universalConsistent_of_state (S := {0, 1, 6, 7})
      (bs := [annexEquivBagRed, annexFinalBag]) (by decide)
      (by simp)
      (by simp)
      (by simp only [List.map_cons, annexEquivBagRed_left, Fin.isValue, annexFinalBag_left,
            List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.biUnion_insert, id_eq, Finset.singleton_biUnion, Finset.union_insert,
            Finset.insert_union, Finset.singleton_union]
          ext x; fin_cases x <;> decide)
      (by simp only [List.map_cons, annexEquivBagRed_right, Fin.isValue, annexFinalBag_right,
            List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.biUnion_insert, id_eq, Finset.singleton_biUnion, Finset.union_insert,
            Finset.insert_union, Finset.singleton_union, Finset.image_insert, annexEquiv1_apply,
            Finset.image_singleton]
          ext y; fin_cases y <;> decide)
      (fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB
                     · exact hcons1_red
                     · rw [List.mem_singleton.mp hB]; exact annexFinalState_consistent.2.2.2.1)
      (fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB
                     · exact hcons2_red
                     · rw [List.mem_singleton.mp hB]; exact annexFinalState_consistent.2.2.2.2.1)
    have hdel31 : deletePairInBags (3 : Fin 8) (1 : Fin 8) [annexEquivBagRed, annexFinalBag] =
        some (true, [annexReducedRedBag, annexFinalBag]) := by
      rw [deletePairInBags_cons, dite_eq_left (by simp),
        dite_eq_left (by simp), dite_eq_left (by rw [annexEquivBagRed_left]; decide)]
      congr 1; simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and]
      exact Bag.ext
        (by simp only [annexEquivBagRed_left, Fin.isValue, annexReducedRedBag_left]; decide)
        (by simp)
    obtain ⟨stRed, hmap31, hUred, hdomRed, hldomRed, hbagsRed, hcolRed⟩ := mapNodes_31_step hU31 rfl
      (by simp [PartialBij.ofEquiv_dom]) (by simp [PartialBij.ofEquiv_dom]) hdel31
      (fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB
                     · right; simp
                     · rw [List.mem_singleton.mp hB]; right; simp)
    have hlbRed : stRed.labelBij = annexFinalLabelPartialBij := by
      rw [annexFinalLabelPartialBij_def]; refine annexLabelBij_eq_of_dom hUred ?_
      rw [hldomRed, annexFinalLabelPartialBij_dom]; decide
    have hdomRed' : stRed.nodeBij.dom = {0, 1, 3, 6, 7} := by
      rw [hdomRed, PartialBij.ofEquiv_dom]; ext x; fin_cases x <;> decide
    exact ⟨stRed, hmap31, hbagsRed,
      annex_step22_to_finalState hUred hdomRed' hlbRed hbagsRed hcolRed⟩
  · dsimp only
    have hU75 : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2
        ⟨annexAfterEquivNodePartialBij, annexFinalLabelPartialBij,
          [annexLabelLeafBag75, annexLabelLeafBag64, annexEquivBagRed, annexFinalBag], []⟩ := by
      rw [annexAfterEquivNodePartialBij_def]
      refine annex_universalConsistent_of_state (by decide)
        (by rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
            refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_, List.pairwise_singleton _ _⟩
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
              rcases h with rfl | rfl | rfl <;> simp
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
              rcases h with rfl | rfl <;> simp
            · rw [List.mem_singleton.mp h]; simp)
        (by rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
            refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_, List.pairwise_singleton _ _⟩
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
              rcases h with rfl | rfl | rfl <;> simp
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
              rcases h with rfl | rfl <;> simp
            · rw [List.mem_singleton.mp h]; simp)
        (by simp only [List.map_cons, annexLabelLeafBag75_left, Fin.isValue,
              annexLabelLeafBag64_left, annexEquivBagRed_left, annexFinalBag_left, List.map_nil,
              List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.biUnion_insert,
              id_eq, Finset.singleton_biUnion, Finset.union_insert, Finset.insert_union,
              Finset.singleton_union]
            ext x; fin_cases x <;> decide)
        (by simp only [List.map_cons, annexLabelLeafBag75_right, Fin.isValue,
              annexLabelLeafBag64_right, annexEquivBagRed_right, annexFinalBag_right, List.map_nil,
              List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.biUnion_insert,
              id_eq, Finset.singleton_biUnion, Finset.union_insert, Finset.insert_union,
              Finset.singleton_union, Finset.image_insert, annexEquiv1_apply,
              Finset.image_singleton]
            ext y; fin_cases y <;> decide)
        (fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB
                       · exact hcons1_75
                       · rcases List.mem_cons.mp hB with rfl | hB
                         · exact hcons1_64
                         · rcases List.mem_cons.mp hB with rfl | hB
                           · exact hcons1_red
                           · rw [List.mem_singleton.mp hB]
                             exact annexFinalState_consistent.2.2.2.1)
        (fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB
                       · exact hcons2_75
                       · rcases List.mem_cons.mp hB with rfl | hB
                         · exact hcons2_64
                         · rcases List.mem_cons.mp hB with rfl | hB
                           · exact hcons2_red
                           · rw [List.mem_singleton.mp hB]
                             exact annexFinalState_consistent.2.2.2.2.1)
    have hdel75 : deletePairInBags (7 : Fin 8) (5 : Fin 8)
        [annexLabelLeafBag75, annexLabelLeafBag64, annexEquivBagRed, annexFinalBag] =
        some (true, [annexLabelLeafBag64, annexEquivBagRed, annexFinalBag]) := by
      rw [deletePairInBags_cons, dite_eq_left (by simp),
        dite_eq_left (by simp), dite_eq_right (by simp)]
    have hdel31' : deletePairInBags (3 : Fin 8) (1 : Fin 8)
        [annexLabelLeafBag64, annexEquivBagRed, annexFinalBag] =
        some (true, [annexLabelLeafBag64, annexReducedRedBag, annexFinalBag]) := by
      rw [deletePairInBags_cons, dite_eq_right (by simp),
        deletePairInBags_cons, dite_eq_left (by simp),
        dite_eq_left (by simp), dite_eq_left (by rw [annexEquivBagRed_left]; decide)]
      dsimp only; congr 1; simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and]
      exact Bag.ext
        (by simp only [annexEquivBagRed_left, Fin.isValue, annexReducedRedBag_left]; decide)
        (by simp)
    obtain ⟨st75, hmap75, hU75', hdom75, hldom75, hbags75, hcol75⟩ := mapNodes_rec31_step hU75 rfl
      (u := 7) (v := 5) (by simp [annexEquiv1_apply]) (by simp [annexAfterEquivNodePartialBij_dom])
      (by simp [annexParent1_apply]) (by simp [annexParent2_apply])
      (by simp [annexAfterEquivNodePartialBij_dom]) (by simp [annexAfterEquivNodePartialBij_dom])
      annexLabelLeafBag75 List.mem_cons_self annexLabelLeafBag75_left annexLabelLeafBag75_right
      hdel75 hdel31'
      (fun _ _ ↦ by rw [annexTree1_children_val 7, annexTree2_children_val 5]; right
                    exact ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩)
      (fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB
                     · left; simp
                     · rcases List.mem_cons.mp hB with rfl | hB
                       · right; simp
                       · rw [List.mem_singleton.mp hB]; right; simp)
    have hdel64 : deletePairInBags (6 : Fin 8) (4 : Fin 8) st75.bags =
        some (true, [annexReducedRedBag, annexFinalBag]) := by
      rw [hbags75, deletePairInBags_cons, dite_eq_left (by simp [annexLabelLeafBag64_left]),
        dite_eq_left (by simp [annexLabelLeafBag64_right]),
          dite_eq_right (by simp [annexLabelLeafBag64_left])]
    obtain ⟨_, _, st64, hst64, _, _, hmap64_fn⟩ := mapExtend_split_nil_step hU75' hcol75
      (u := 6) (v := 4) (by simp [annexEquiv1_apply])
      (by rw [hdom75, annexAfterEquivNodePartialBij_dom]; decide) hdel64
      (fun _ _ ↦ by rw [annexTree1_children_val 6, annexTree2_children_val 4]; right
                    exact ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩)
    have hmap64 := hmap64_fn (by
        rw [hst64]; dsimp only
        rw [annexTree1_parent, annexParent1_apply, extBijExtend_dom, hdom75,
          annexAfterEquivNodePartialBij_dom]; decide)
      (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
    have hU64 := mapNodes_universalConsistent hU75'
      (fun φ ↦ (annex_ciphering_char φ).1 6 (by decide) ▸ by simp [annexEquiv1_apply]) hmap64
    have hdom64 : st64.nodeBij.dom = {0, 1, 3, 6, 7} := by
      rw [hst64]; dsimp only; rw [extBijExtend_dom, hdom75, annexAfterEquivNodePartialBij_dom]
      ext x; fin_cases x <;> decide
    have hlb64 : st64.labelBij = annexFinalLabelPartialBij := by
      rw [annexFinalLabelPartialBij_def]; refine annexLabelBij_eq_of_dom hU64 ?_
      rw [hst64]; dsimp only; rw [extBijExtend_dom, hldom75, annexFinalLabelPartialBij_dom,
        annexLabel1_vals.2.2.2.2.2.2.1, annexLabel1_vals.2.2.2.2.2.2.2]
      exact Finset.insert_eq_self.mpr (by decide)
    have hbags64 : st64.bags = [annexReducedRedBag, annexFinalBag] := by rw [hst64]
    exact ⟨st75, st64, hmap75, hbags75, hmap64, hbags64,
      annex_step22_to_finalState hU64 hdom64 hlb64 hbags64 (by rw [hst64])⟩
  · intro st ⟨h3, h31⟩
    have hNot : ¬extBijPred (2 : Fin 8) (1 : Fin 8) st.nodeBij := by
      intro hpred; rw [extBijPred_def] at hpred
      by_cases h2 : (2 : Fin 8) ∈ st.nodeBij.dom
      · exact absurd (st.nodeBij.eq_of_apply_eq h2 h3 ((hpred.1 h2).trans h31.symm)) (by decide)
      · exact hpred.2 h2 3 h3 h31
    rw [mapNodes_def]
    by_cases hLab : extBijPred (annexLabeledTree1.label 2) (annexLabeledTree2.label 1) st.labelBij
    · rw [dite_eq_left hLab, dite_eq_right hNot]
    · rw [dite_eq_right hLab]

end

end Papers.arxiv_2105_05685
