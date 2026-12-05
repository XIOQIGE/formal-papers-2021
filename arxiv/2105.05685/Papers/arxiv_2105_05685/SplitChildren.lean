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

public import Papers.arxiv_2105_05685.DeletePair
import Mathlib.Tactic

/-!
# Child-Splitting and Search-Space Splitting Ratios

Operational child-splitting helpers inside `\textsc{SplitChildren}` (`article.tex:726–734`) and
their exact links to the bag and collection search-space splitting ratios (`article.tex:815–818`)
from Florian Ingels and Romain Azaïs, *"Isomorphic unordered labeled trees up to substitution
ciphering"* (`arXiv:2105.05685v1`), under standard Lean axioms:

1. **Bag child-splitting (`article.tex:729, 815`)**: `splitChildrenBag` and `splitChildrenBags`.
2. **Collection and state child-splitting (`article.tex:730, 733, 817`)**: `splitBlocks`,
   `splitChildrenCollection`, `splitChildrenCollections`, `splitChildrenState`, and the
   search-space splitting ratios `splitChildrenCollection_searchCard_mul` and
   `splitChildrenCollection_searchCard_eq_mul`.

## Main declarations

- `Papers.arxiv_2105_05685.splitChildrenBag`, `Papers.arxiv_2105_05685.splitChildrenBags`
- `Papers.arxiv_2105_05685.splitChildrenCollection`,
  `Papers.arxiv_2105_05685.splitChildrenCollections`,
  `Papers.arxiv_2105_05685.splitChildrenState`,
  `Papers.arxiv_2105_05685.splitChildrenCollection_searchCard_mul`,
  `Papers.arxiv_2105_05685.splitChildrenCollection_searchCard_eq_mul`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. List-Combinator Helpers -/

private theorem flatMapOption_biUnion_eq {α β X : Type*} [DecidableEq X]
    (f : α → Option (List β)) (g : β → Finset X) (h : α → Finset X) {xs : List α}
    {out : List β} (hrun : flatMapOption f xs = some out)
    (heq : ∀ a ∈ xs, ∀ ys, f a = some ys → (ys.map g).toFinset.biUnion id = h a) :
    (out.map g).toFinset.biUnion id = (xs.map h).toFinset.biUnion id := by
  obtain ⟨hall, hmem⟩ := flatMapOption_mem_iff f hrun
  ext x; simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]; constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hx⟩; obtain ⟨a, ha, ys, hfa, hby⟩ := (hmem b).mp hb
    exact ⟨h a, ⟨a, ha, rfl⟩, heq a ha ys hfa ▸ Finset.mem_biUnion.mpr
      ⟨g b, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hby, rfl⟩), hx⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩; obtain ⟨ys, hfa⟩ := hall a ha
    rw [← heq a ha ys hfa, Finset.mem_biUnion] at hx; rcases hx with ⟨_, hgb, hxb⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hgb) with ⟨b, hby, rfl⟩
    exact ⟨g b, ⟨b, (hmem b).mpr ⟨a, ha, ys, hfa, hby⟩, rfl⟩, hxb⟩


/-! ### 2. Bag Child-Splitting (`article.tex:729, 815`) -/

section SplitBags

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]

theorem Bag.splitBagDiff_card_eq_of_inter {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂}
    (h : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card) :
    (B.splitBagDiffLeft Cu).card = (B.splitBagDiffRight Cv).card := by
  have hL := B.splitBag_card_add Cu
  have hR : (B.splitBagInterRight Cv).card + (B.splitBagDiffRight Cv).card = B.size := by
    rw [Bag.splitBagDiffRight_def, Bag.splitBagInterRight_def, Bag.size_eq_right,
      Finset.sdiff_inter_self_left, Finset.card_inter_add_card_sdiff]
  omega

/-- Split a candidate bag `B` by child sets `(Cu, Cv)` (`article.tex:729`), returning `none`
when `#(P_i ∩ Cu) ≠ #(Q_j ∩ Cv)` and otherwise the nonempty sub-bags among
`((P_i ∩ Cu, Q_j ∩ Cv), (P_i \ Cu, Q_j \ Cv))`. -/
def splitChildrenBag (Cu : Finset V₁) (Cv : Finset V₂) (B : Bag V₁ V₂) :
    Option (List (Bag V₁ V₂)) :=
  if hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card then
    some ((if hne1 : (B.splitBagInterLeft Cu).Nonempty then
        [B.splitBagInter Cu Cv hne1 hcard] else []) ++
      (if hne2 : (B.splitBagDiffLeft Cu).Nonempty then
        [B.splitBagDiff Cu Cv hne2 (Bag.splitBagDiff_card_eq_of_inter hcard)] else []))
  else none

theorem splitChildrenBag_def (Cu : Finset V₁) (Cv : Finset V₂) (B : Bag V₁ V₂) :
    splitChildrenBag Cu Cv B =
      if hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card then
        some ((if hne1 : (B.splitBagInterLeft Cu).Nonempty then
            [B.splitBagInter Cu Cv hne1 hcard] else []) ++
          (if hne2 : (B.splitBagDiffLeft Cu).Nonempty then
            [B.splitBagDiff Cu Cv hne2 (Bag.splitBagDiff_card_eq_of_inter hcard)] else []))
      else none := by rw [splitChildrenBag]

theorem splitChildrenBag_eq_none_iff (Cu : Finset V₁) (Cv : Finset V₂) (B : Bag V₁ V₂) :
    splitChildrenBag Cu Cv B = none ↔
      (B.splitBagInterLeft Cu).card ≠ (B.splitBagInterRight Cv).card := by
  rw [splitChildrenBag_def]
  by_cases hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card
  · simp only [hcard, ↓reduceDIte, ne_eq, not_true_eq_false]; simp
  · simp only [hcard, ↓reduceDIte, ne_eq, not_false_eq_true]

theorem splitChildrenBag_ne_none_of_consistent {Cu : Finset V₁} {Cv : Finset V₂}
    {B : Bag V₁ V₂} {Φ : V₁ → V₂} (hB : B.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) : splitChildrenBag Cu Cv B ≠ none := by
  rw [ne_eq, splitChildrenBag_eq_none_iff, not_not]; exact B.splitBagInter_card_eq hB hΦ hchild

theorem not_consistentWith_of_splitChildrenBag_eq_none {Cu : Finset V₁} {Cv : Finset V₂}
    {B : Bag V₁ V₂} {Φ : V₁ → V₂} (hΦ : Function.Injective Φ)
    (h : splitChildrenBag Cu Cv B = none) :
    ¬(B.ConsistentWith Φ ∧ ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :=
  Bag.not_consistentWith_of_splitBagInter_card_ne hΦ ((splitChildrenBag_eq_none_iff Cu Cv B).mp h)

theorem splitChildrenBag_consistent {Cu : Finset V₁} {Cv : Finset V₂} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} {Φ : V₁ → V₂} (h : splitChildrenBag Cu Cv B = some bs)
    (hB : B.ConsistentWith Φ) (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    ∀ B' ∈ bs, B'.ConsistentWith Φ := by
  by_cases hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card
  swap; · simp only [splitChildrenBag_def, hcard, ↓reduceDIte, reduceCtorEq] at h
  simp only [splitChildrenBag_def, hcard, ↓reduceDIte, Option.some.injEq] at h
  by_cases hne1 : (B.splitBagInterLeft Cu).Nonempty <;>
    by_cases hne2 : (B.splitBagDiffLeft Cu).Nonempty <;>
    simp only [hne1, hne2, ↓reduceDIte, List.nil_append, List.append_nil, List.cons_append] at h <;>
    subst h <;> intro B' hB'
  · rcases List.mem_cons.mp hB' with rfl | hB'
    · exact B.consistentWith_splitBagInter hne1 hcard hB hchild
    · rw [List.mem_singleton.mp hB']; exact B.consistentWith_splitBagDiff hne2 _ hB hchild
  · rw [List.mem_singleton.mp hB']; exact B.consistentWith_splitBagInter hne1 hcard hB hchild
  · rw [List.mem_singleton.mp hB']; exact B.consistentWith_splitBagDiff hne2 _ hB hchild
  · cases hB'

theorem splitChildrenBag_inv {Cu : Finset V₁} {Cv : Finset V₂} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} (h : splitChildrenBag Cu Cv B = some bs) :
    bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
      bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
      (∀ B' ∈ bs, B'.left ⊆ B.left ∧ B'.right ⊆ B.right) ∧
      (bs.map Bag.left).toFinset.biUnion id = B.left ∧
      (bs.map Bag.right).toFinset.biUnion id = B.right := by
  by_cases hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card
  swap; · simp only [splitChildrenBag_def, hcard, ↓reduceDIte, reduceCtorEq] at h
  simp only [splitChildrenBag_def, hcard, ↓reduceDIte, Option.some.injEq] at h
  have hdiff := Bag.splitBagDiff_card_eq_of_inter hcard
  by_cases hne1 : (B.splitBagInterLeft Cu).Nonempty <;>
    by_cases hne2 : (B.splitBagDiffLeft Cu).Nonempty <;>
    simp only [hne1, hne2, ↓reduceDIte, List.nil_append, List.append_nil, List.cons_append] at h <;>
    subst h
  · refine ⟨List.pairwise_cons.mpr ⟨fun B' hB' ↦ ?_, List.pairwise_singleton _ _⟩,
      List.pairwise_cons.mpr ⟨fun B' hB' ↦ ?_, List.pairwise_singleton _ _⟩,
      fun B' hB' ↦ ?_, by simp, by simp⟩
    · rw [List.mem_singleton.mp hB']; simp only [Bag.splitBagInter_left, Bag.splitBagDiff_left,
        Bag.splitBagInterLeft_def, Bag.splitBagDiffLeft_def]
      exact Finset.disjoint_left.mpr fun (_ : V₁) hx₁ hx₂ ↦ (Finset.mem_sdiff.mp hx₂).2 hx₁
    · rw [List.mem_singleton.mp hB']; simp only [Bag.splitBagInter_right, Bag.splitBagDiff_right,
        Bag.splitBagInterRight_def, Bag.splitBagDiffRight_def]
      exact Finset.disjoint_left.mpr fun (_ : V₂) hy₁ hy₂ ↦ (Finset.mem_sdiff.mp hy₂).2 hy₁
    · rcases List.mem_cons.mp hB' with rfl | hB'
      · simp
      · rw [List.mem_singleton.mp hB']; simp [Finset.sdiff_subset]
  · have h2L : B.splitBagDiffLeft Cu = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne2
    have h2R : B.splitBagDiffRight Cv = ∅ :=
      Finset.card_eq_zero.mp (hdiff.symm.trans (Finset.card_eq_zero.mpr h2L))
    rw [Bag.splitBagDiffLeft_def, Finset.sdiff_eq_empty_iff_subset] at h2L
    rw [Bag.splitBagDiffRight_def, Finset.sdiff_eq_empty_iff_subset] at h2R
    refine ⟨by simp, by simp, fun B' hB' ↦ by rw [List.mem_singleton.mp hB']; simp,
      by simp [Finset.Subset.antisymm Finset.inter_subset_left h2L],
      by simp [Finset.Subset.antisymm Finset.inter_subset_left h2R]⟩
  · have h1L : B.splitBagInterLeft Cu = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
    have h1R : B.splitBagInterRight Cv = ∅ :=
      Finset.card_eq_zero.mp (hcard.symm.trans (Finset.card_eq_zero.mpr h1L))
    rw [Bag.splitBagInterLeft_def] at h1L; rw [Bag.splitBagInterRight_def] at h1R
    refine ⟨by simp, by simp,
      fun B' hB' ↦ by rw [List.mem_singleton.mp hB']; simp [Finset.sdiff_subset],
      by simp [h1L], by simp [h1R]⟩
  · have h1 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne1)
    have h2 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne2)
    have := B.splitBag_card_add Cu; have := B.size_pos; omega

theorem splitChildrenBag_eq_pair_of_nonempty {Cu : Finset V₁} {Cv : Finset V₂} {B : Bag V₁ V₂}
    (hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card)
    (hne1 : (B.splitBagInterLeft Cu).Nonempty) (hne2 : (B.splitBagDiffLeft Cu).Nonempty) :
    splitChildrenBag Cu Cv B = some [B.splitBagInter Cu Cv hne1 hcard,
      B.splitBagDiff Cu Cv hne2 (Bag.splitBagDiff_card_eq_of_inter hcard)] := by
  simp only [splitChildrenBag_def, hcard, hne1, hne2, ↓reduceDIte]; rfl

private theorem bag_size_add_of_splitChildrenBag_pair {Cu : Finset V₁} {Cv : Finset V₂}
    {B B₁ B₂ : Bag V₁ V₂} (h : splitChildrenBag Cu Cv B = some [B₁, B₂]) :
    B.size = B₁.size + B₂.size := by
  obtain ⟨hpw, _, _, hun, _⟩ := splitChildrenBag_inv h
  have hdisj : Disjoint B₁.left B₂.left := (List.pairwise_cons.mp hpw).1 B₂ List.mem_cons_self
  have heq : B₁.left ∪ B₂.left = B.left := by
    simpa [List.map_cons, List.toFinset_cons, Finset.biUnion_insert, id_eq] using hun
  rw [Bag.size_def, Bag.size_def, Bag.size_def, ← heq, Finset.card_union_of_disjoint hdisj]

theorem splitChildrenBag_searchCard_mul_choose {Cu : Finset V₁} {Cv : Finset V₂}
    {B B₁ B₂ : Bag V₁ V₂} (h : splitChildrenBag Cu Cv B = some [B₁, B₂]) :
    B₁.searchCard * B₂.searchCard * Nat.choose B.size B₁.size = B.searchCard :=
  have hs := bag_size_add_of_splitChildrenBag_pair h
  hs ▸ Bag.searchCard_split_mul_choose rfl rfl hs

theorem splitChildrenBag_searchSpaceCard_mul_choose {Cu : Finset V₁} {Cv : Finset V₂}
    {B B₁ B₂ : Bag V₁ V₂} (h : splitChildrenBag Cu Cv B = some [B₁, B₂])
    (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) :
    searchSpaceCard (B₁ :: B₂ :: bags) collections * Nat.choose B.size B₁.size =
      searchSpaceCard (B :: bags) collections :=
  have hs := bag_size_add_of_splitChildrenBag_pair h
  hs ▸ searchSpaceCard_bag_split_mul_choose rfl rfl hs bags collections

theorem splitChildrenBag_searchSpaceCard_div_rat {Cu : Finset V₁} {Cv : Finset V₂}
    {B B₁ B₂ : Bag V₁ V₂} (h : splitChildrenBag Cu Cv B = some [B₁, B₂])
    (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) :
    (searchSpaceCard (B :: bags) collections : ℚ) /
        (searchSpaceCard (B₁ :: B₂ :: bags) collections : ℚ) =
      (Nat.choose B.size B₁.size : ℚ) :=
  have hs := bag_size_add_of_splitChildrenBag_pair h
  hs ▸ searchSpaceCard_bag_split_div_rat rfl rfl hs bags collections

/-- Split every bag in `bags` by `(Cu, Cv)` (`article.tex:729`). -/
def splitChildrenBags (Cu : Finset V₁) (Cv : Finset V₂) (bags : List (Bag V₁ V₂)) :
    Option (List (Bag V₁ V₂)) := flatMapOption (splitChildrenBag Cu Cv) bags

theorem splitChildrenBags_def (Cu : Finset V₁) (Cv : Finset V₂) (bags : List (Bag V₁ V₂)) :
    splitChildrenBags Cu Cv bags = flatMapOption (splitChildrenBag Cu Cv) bags := by
  rw [splitChildrenBags]

@[simp] theorem splitChildrenBags_nil (Cu : Finset V₁) (Cv : Finset V₂) :
    splitChildrenBags Cu Cv ([] : List (Bag V₁ V₂)) = some [] := by
  rw [splitChildrenBags_def, flatMapOption_nil]

@[simp] theorem splitChildrenBags_cons (Cu : Finset V₁) (Cv : Finset V₂)
    (B : Bag V₁ V₂) (bs : List (Bag V₁ V₂)) :
    splitChildrenBags Cu Cv (B :: bs) =
      match splitChildrenBag Cu Cv B, splitChildrenBags Cu Cv bs with
      | some ys, some zs => some (ys ++ zs) | _, _ => none := by
  rw [splitChildrenBags_def, flatMapOption_cons, ← splitChildrenBags_def]
  cases splitChildrenBag Cu Cv B <;> cases splitChildrenBags Cu Cv bs <;> rfl

theorem splitChildrenBags_eq_none_iff (Cu : Finset V₁) (Cv : Finset V₂)
    (bags : List (Bag V₁ V₂)) :
    splitChildrenBags Cu Cv bags = none ↔ ∃ B ∈ bags, splitChildrenBag Cu Cv B = none :=
  flatMapOption_eq_none_iff (splitChildrenBag Cu Cv) bags

theorem splitChildrenBags_ne_none_of_consistent {Cu : Finset V₁} {Cv : Finset V₂}
    {bags : List (Bag V₁ V₂)} {Φ : V₁ → V₂} (hcons : ∀ B ∈ bags, B.ConsistentWith Φ)
    (hΦ : Function.Injective Φ) (hchild : ∀ B ∈ bags, ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    splitChildrenBags Cu Cv bags ≠ none := by
  rw [ne_eq, splitChildrenBags_eq_none_iff]; rintro ⟨B, hB, hnone⟩
  exact splitChildrenBag_ne_none_of_consistent (hcons B hB) hΦ (hchild B hB) hnone

theorem not_consistentWith_of_splitChildrenBags_eq_none {Cu : Finset V₁} {Cv : Finset V₂}
    {bags : List (Bag V₁ V₂)} {Φ : V₁ → V₂} (hΦ : Function.Injective Φ)
    (h : splitChildrenBags Cu Cv bags = none) :
    ¬((∀ B ∈ bags, B.ConsistentWith Φ) ∧ ∀ B ∈ bags, ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :=
  fun ⟨hcons, hchild⟩ ↦ splitChildrenBags_ne_none_of_consistent hcons hΦ hchild h

theorem splitChildrenBags_consistent {Cu : Finset V₁} {Cv : Finset V₂}
    {bags bs' : List (Bag V₁ V₂)} {Φ : V₁ → V₂} (h : splitChildrenBags Cu Cv bags = some bs')
    (hcons : ∀ B ∈ bags, B.ConsistentWith Φ)
    (hchild : ∀ B ∈ bags, ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    ∀ B' ∈ bs', B'.ConsistentWith Φ := by
  obtain ⟨_, hmem⟩ := flatMapOption_mem_iff (splitChildrenBag Cu Cv) (h : _)
  intro B' hB'; obtain ⟨B, hB, bs₀, hbs₀, hB'₀⟩ := (hmem B').mp hB'
  exact splitChildrenBag_consistent hbs₀ (hcons B hB) (hchild B hB) B' hB'₀

theorem splitChildrenBags_inv {Cu : Finset V₁} {Cv : Finset V₂}
    {bags bs' : List (Bag V₁ V₂)} (h : splitChildrenBags Cu Cv bags = some bs')
    (hL : bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left))
    (hR : bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right)) :
    bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
      bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
      (∀ B' ∈ bs', ∃ B ∈ bags, B'.left ⊆ B.left ∧ B'.right ⊆ B.right) ∧
      (bs'.map Bag.left).toFinset.biUnion id = (bags.map Bag.left).toFinset.biUnion id ∧
      (bs'.map Bag.right).toFinset.biUnion id = (bags.map Bag.right).toFinset.biUnion id := by
  obtain ⟨_, hmem⟩ := flatMapOption_mem_iff (splitChildrenBag Cu Cv) (h : _)
  refine ⟨flatMapOption_pairwise _ _ h (fun B _ _ hbs ↦ (splitChildrenBag_inv hbs).1)
      (hL.imp fun hdisj _ _ hbs₁ hbs₂ B₁ hB₁ B₂ hB₂ ↦ hdisj.mono
        ((splitChildrenBag_inv hbs₁).2.2.1 B₁ hB₁).1 ((splitChildrenBag_inv hbs₂).2.2.1 B₂ hB₂).1),
    flatMapOption_pairwise _ _ h (fun B _ _ hbs ↦ (splitChildrenBag_inv hbs).2.1)
      (hR.imp fun hdisj _ _ hbs₁ hbs₂ B₁ hB₁ B₂ hB₂ ↦ hdisj.mono
        ((splitChildrenBag_inv hbs₁).2.2.1 B₁ hB₁).2 ((splitChildrenBag_inv hbs₂).2.2.1 B₂ hB₂).2),
    fun B' hB' ↦ let ⟨B, hB, bs₀, hbs₀, hB'₀⟩ := (hmem B').mp hB'
      ⟨B, hB, (splitChildrenBag_inv hbs₀).2.2.1 B' hB'₀⟩,
    flatMapOption_biUnion_eq (splitChildrenBag Cu Cv) Bag.left Bag.left h
      fun _ _ _ hbs ↦ (splitChildrenBag_inv hbs).2.2.2.1,
    flatMapOption_biUnion_eq (splitChildrenBag Cu Cv) Bag.right Bag.right h
      fun _ _ _ hbs ↦ (splitChildrenBag_inv hbs).2.2.2.2⟩

end SplitBags

/-! ### 3. Collection & State Child-Splitting (`article.tex:730, 733, 817`) -/

section SplitCollections

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]

/-- Split every block `P ∈ blocks` by a child set `S`, keeping only nonempty sub-blocks. -/
def splitBlocks {X : Type*} [DecidableEq X] (S : Finset X) (blocks : Finset (Finset X)) :
    Finset (Finset X) :=
  blocks.biUnion fun P ↦ ({P ∩ S, P \ S} : Finset (Finset X)).filter Finset.Nonempty

theorem splitBlocks_def {X : Type*} [DecidableEq X] (S : Finset X) (blocks : Finset (Finset X)) :
    splitBlocks S blocks =
      blocks.biUnion fun P ↦ ({P ∩ S, P \ S} : Finset (Finset X)).filter Finset.Nonempty := by
  rw [splitBlocks]

theorem mem_splitBlocks_iff {X : Type*} [DecidableEq X] {S : Finset X}
    {blocks : Finset (Finset X)} {P' : Finset X} :
    P' ∈ splitBlocks S blocks ↔ P'.Nonempty ∧ ∃ P ∈ blocks, P' = P ∩ S ∨ P' = P \ S := by
  rw [splitBlocks_def, Finset.mem_biUnion]
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨P, hP, hmem, hne⟩ ↦ ⟨hne, P, hP, hmem⟩, fun ⟨hne, P, hP, hmem⟩ ↦ ⟨P, hP, hmem, hne⟩⟩

theorem nonempty_of_mem_splitBlocks {X : Type*} [DecidableEq X] {S : Finset X}
    {blocks : Finset (Finset X)} {P' : Finset X} (h : P' ∈ splitBlocks S blocks) : P'.Nonempty :=
  (mem_splitBlocks_iff.mp h).1

theorem splitBlocks_biUnion_eq {X : Type*} [DecidableEq X] (S : Finset X)
    (blocks : Finset (Finset X)) : (splitBlocks S blocks).biUnion id = blocks.biUnion id := by
  ext x; simp only [Finset.mem_biUnion, id_eq, mem_splitBlocks_iff]; constructor
  · rintro ⟨_, ⟨_, P, hP, rfl | rfl⟩, hx⟩
    exacts [⟨P, hP, (Finset.mem_inter.mp hx).1⟩, ⟨P, hP, (Finset.mem_sdiff.mp hx).1⟩]
  · rintro ⟨P, hP, hx⟩; by_cases hxS : x ∈ S
    · exact ⟨P ∩ S, ⟨⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩, P, hP, Or.inl rfl⟩,
        Finset.mem_inter.mpr ⟨hx, hxS⟩⟩
    · exact ⟨P \ S, ⟨⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩, P, hP, Or.inr rfl⟩,
        Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩

theorem splitBlocks_pairwiseDisjoint {X : Type*} [DecidableEq X] (S : Finset X)
    {blocks : Finset (Finset X)} (hpw : (blocks : Set (Finset X)).Pairwise Disjoint) :
    (splitBlocks S blocks : Set (Finset X)).Pairwise Disjoint := by
  intro A hA B hB hne
  obtain ⟨_, P₁, hP₁, hA_eq⟩ := mem_splitBlocks_iff.mp hA
  obtain ⟨_, P₂, hP₂, hB_eq⟩ := mem_splitBlocks_iff.mp hB
  by_cases hPeq : P₁ = P₂
  · subst hPeq; rcases hA_eq with rfl | rfl <;> rcases hB_eq with rfl | rfl
    · exact absurd rfl hne
    · exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hx₁).2
    · exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
    · exact absurd rfl hne
  · exact (hpw hP₁ hP₂ hPeq).mono
      (hA_eq.elim (· ▸ Finset.inter_subset_left) (· ▸ Finset.sdiff_subset))
      (hB_eq.elim (· ▸ Finset.inter_subset_left) (· ▸ Finset.sdiff_subset))

theorem splitBlocks_wellLabeled {X α : Type*} [DecidableEq X] (l : X → α) (S : Finset X)
    {blocks : Finset (Finset X)} (hl : ∀ P ∈ blocks, ∃ a, ∀ x ∈ P, l x = a) :
    ∀ P' ∈ splitBlocks S blocks, ∃ a, ∀ x ∈ P', l x = a := by
  intro P' hP'; obtain ⟨_, P, hP, hP'eq⟩ := mem_splitBlocks_iff.mp hP'
  obtain ⟨a, ha⟩ := hl P hP; refine ⟨a, fun x hx ↦ ha x ?_⟩
  rcases hP'eq with rfl | rfl; exacts [(Finset.mem_inter.mp hx).1, (Finset.mem_sdiff.mp hx).1]

theorem splitBlocks_image_eq {Cu : Finset V₁} {Cv : Finset V₂} {blocks : Finset (Finset V₁)}
    {Φ : V₁ → V₂} (hchild : ∀ x ∈ blocks.biUnion id, x ∈ Cu ↔ Φ x ∈ Cv) :
    (splitBlocks Cu blocks).image (Finset.image Φ) =
      splitBlocks Cv (blocks.image (Finset.image Φ)) := by
  have himg_inter : ∀ P ∈ blocks, (P ∩ Cu).image Φ = P.image Φ ∩ Cv := fun P hP ↦ by
    ext y; simp only [Finset.mem_image, Finset.mem_inter]; constructor
    · rintro ⟨x, ⟨hxP, hxCu⟩, rfl⟩
      exact ⟨⟨x, hxP, rfl⟩, (hchild x (Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩)).mp hxCu⟩
    · rintro ⟨⟨x, hxP, rfl⟩, hyCv⟩
      exact ⟨x, ⟨hxP, (hchild x (Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩)).mpr hyCv⟩, rfl⟩
  have himg_diff : ∀ P ∈ blocks, (P \ Cu).image Φ = P.image Φ \ Cv := fun P hP ↦ by
    ext y; simp only [Finset.mem_image, Finset.mem_sdiff]; constructor
    · rintro ⟨x, ⟨hxP, hxCu⟩, rfl⟩
      exact ⟨⟨x, hxP, rfl⟩, fun hy ↦ hxCu ((hchild x (Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩)).mpr hy)⟩
    · rintro ⟨⟨x, hxP, rfl⟩, hyCv⟩
      exact ⟨x, ⟨hxP, fun hx ↦ hyCv ((hchild x (Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩)).mp hx)⟩, rfl⟩
  ext Q; simp only [Finset.mem_image, mem_splitBlocks_iff]; constructor
  · rintro ⟨P', ⟨hP'ne, P, hP, hP'eq⟩, rfl⟩
    refine ⟨hP'ne.image Φ, P.image Φ, ⟨P, hP, rfl⟩, ?_⟩
    rcases hP'eq with rfl | rfl; exacts [Or.inl (himg_inter P hP), Or.inr (himg_diff P hP)]
  · rintro ⟨hQne, Q₀, ⟨P, hP, rfl⟩, hQeq⟩; rcases hQeq with rfl | rfl
    · exact ⟨P ∩ Cu, ⟨Finset.image_nonempty.mp (himg_inter P hP ▸ hQne), P, hP, Or.inl rfl⟩,
        himg_inter P hP⟩
    · exact ⟨P \ Cu, ⟨Finset.image_nonempty.mp (himg_diff P hP ▸ hQne), P, hP, Or.inr rfl⟩,
        himg_diff P hP⟩

theorem Collection.rightBlocks_eq_image (C : Collection V₁ V₂) {Φ : V₁ → V₂}
    (hC : C.ConsistentWith Φ) (hΦ : Function.Injective Φ) :
    C.leftBlocks.image (Finset.image Φ) = C.rightBlocks := by
  rw [Collection.leftBlocks_def, Collection.rightBlocks_def, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun n _ ↦ Finset.eq_of_subset_of_card_le ?_ ?_
  · intro Q hQ; rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
    exact (CollectionLevel.consistentWith_def _ Φ).mp
      ((Collection.consistentWith_def _ Φ).mp hC n) P hP
  · rw [Finset.card_image_of_injective _ (Finset.image_injective hΦ), (C.level n).card_eq]

/-- Split all blocks of collection `C` by child sets `(Cu, Cv)` and regroup by block cardinality
(`article.tex:730`), returning `none` if any block-size multiplicity mismatches. -/
def splitChildrenCollection (Cu : Finset V₁) (Cv : Finset V₂) (C : Collection V₁ V₂) :
    Option (Collection V₁ V₂) :=
  let fl := splitBlocks Cu C.leftBlocks
  let fr := splitBlocks Cv C.rightBlocks
  let supp := fl.image Finset.card ∪ fr.image Finset.card
  if hcard : ∀ q ∈ supp, (fl.filter (·.card = q)).card = (fr.filter (·.card = q)).card then
    some
      { support := supp
        level := fun q ↦
          if hq : q ∈ supp then
            { left := fl.filter (·.card = q)
              right := fr.filter (·.card = q)
              card_eq := hcard q hq
              card_left_mem := fun _ hp ↦ (Finset.mem_filter.mp hp).2
              card_right_mem := fun _ hq' ↦ (Finset.mem_filter.mp hq').2 }
          else CollectionLevel.empty q
        count_eq_zero_of_notMem := fun q hq ↦ by simp [hq] }
  else none

theorem splitChildrenCollection_eq_none_iff (Cu : Finset V₁) (Cv : Finset V₂)
    (C : Collection V₁ V₂) :
    splitChildrenCollection Cu Cv C = none ↔
      ∃ q ∈ (splitBlocks Cu C.leftBlocks).image Finset.card ∪
          (splitBlocks Cv C.rightBlocks).image Finset.card,
        ((splitBlocks Cu C.leftBlocks).filter (·.card = q)).card ≠
          ((splitBlocks Cv C.rightBlocks).filter (·.card = q)).card := by
  rw [splitChildrenCollection]; split_ifs with hcard
  · simp only [false_iff, not_exists, not_and, not_not]; exact hcard
  · simp only [true_iff]; push Not at hcard; exact hcard

theorem splitChildrenCollection_support {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (h : splitChildrenCollection Cu Cv C = some C') :
    C'.support = (splitBlocks Cu C.leftBlocks).image Finset.card ∪
      (splitBlocks Cv C.rightBlocks).image Finset.card := by
  rw [splitChildrenCollection] at h; split_ifs at h; cases Option.some.inj h; rfl

theorem splitChildrenCollection_level_left {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (h : splitChildrenCollection Cu Cv C = some C') (q : ℕ) :
    (C'.level q).left = (splitBlocks Cu C.leftBlocks).filter (·.card = q) := by
  rw [splitChildrenCollection] at h; split_ifs at h with hcard; cases Option.some.inj h
  dsimp only; split_ifs with hq
  · rfl
  · rw [CollectionLevel.empty_left]; symm; rw [Finset.filter_eq_empty_iff]
    intro P hP heq; exact hq (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨P, hP, heq⟩))

theorem splitChildrenCollection_level_right {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (h : splitChildrenCollection Cu Cv C = some C') (q : ℕ) :
    (C'.level q).right = (splitBlocks Cv C.rightBlocks).filter (·.card = q) := by
  rw [splitChildrenCollection] at h; split_ifs at h with hcard; cases Option.some.inj h
  dsimp only; split_ifs with hq
  · rfl
  · rw [CollectionLevel.empty_right]; symm; rw [Finset.filter_eq_empty_iff]
    intro Q hQ heq; exact hq (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q, hQ, heq⟩))

theorem splitChildrenCollection_leftBlocks_eq {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (h : splitChildrenCollection Cu Cv C = some C') :
    C'.leftBlocks = splitBlocks Cu C.leftBlocks := by
  ext P; rw [Collection.mem_leftBlocks_iff]; constructor
  · rintro ⟨q, _, hPq⟩; rw [splitChildrenCollection_level_left h q, Finset.mem_filter] at hPq
    exact hPq.1
  · intro hP; refine ⟨P.card, (splitChildrenCollection_support h).symm ▸
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP), ?_⟩
    rw [splitChildrenCollection_level_left h, Finset.mem_filter]; exact ⟨hP, rfl⟩

theorem splitChildrenCollection_rightBlocks_eq {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (h : splitChildrenCollection Cu Cv C = some C') :
    C'.rightBlocks = splitBlocks Cv C.rightBlocks := by
  ext Q; rw [Collection.mem_rightBlocks_iff]; constructor
  · rintro ⟨q, _, hQq⟩; rw [splitChildrenCollection_level_right h q, Finset.mem_filter] at hQq
    exact hQq.1
  · intro hQ; refine ⟨Q.card, (splitChildrenCollection_support h).symm ▸
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ), ?_⟩
    rw [splitChildrenCollection_level_right h, Finset.mem_filter]; exact ⟨hQ, rfl⟩

theorem splitChildrenCollection_leftNodes_eq {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (h : splitChildrenCollection Cu Cv C = some C') :
    C'.leftNodes = C.leftNodes := by
  rw [Collection.leftNodes_def, splitChildrenCollection_leftBlocks_eq h,
    splitBlocks_biUnion_eq, ← Collection.leftNodes_def]

theorem splitChildrenCollection_rightNodes_eq {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (h : splitChildrenCollection Cu Cv C = some C') :
    C'.rightNodes = C.rightNodes := by
  rw [Collection.rightNodes_def, splitChildrenCollection_rightBlocks_eq h,
    splitBlocks_biUnion_eq, ← Collection.rightNodes_def]

theorem splitChildrenCollection_wellFormed {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {Cu : Finset V₁} {Cv : Finset V₂} {C C' : Collection V₁ V₂}
    (h : splitChildrenCollection Cu Cv C = some C') (hWF : C.WellFormed l₁ l₂) :
    C'.WellFormed l₁ l₂ := by
  rw [Collection.wellFormed_def, Collection.wellLabeled_def]
  have hfl_ne : (splitBlocks Cu C.leftBlocks).Nonempty := by
    obtain ⟨x, hx⟩ := hWF.leftNodes_nonempty
    rw [← splitChildrenCollection_leftNodes_eq h, Collection.leftNodes_def,
      splitChildrenCollection_leftBlocks_eq h, Finset.mem_biUnion] at hx
    exact let ⟨P, hP, _⟩ := hx; ⟨P, hP⟩
  have hsupp_ne : C'.support.Nonempty :=
    (splitChildrenCollection_support h).symm ▸ Finset.Nonempty.inl (hfl_ne.image Finset.card)
  have hWL_L : ∀ P ∈ C.leftBlocks, ∃ a, ∀ u ∈ P, l₁ u = a := fun P hP ↦
    let ⟨n, _, hPn⟩ := C.mem_leftBlocks_iff.mp hP
    ((CollectionLevel.wellLabeled_def l₁ l₂ _).mp
      ((Collection.wellLabeled_def l₁ l₂ C).mp hWF.wellLabeled n)).1 P hPn
  have hWL_R : ∀ Q ∈ C.rightBlocks, ∃ b, ∀ v ∈ Q, l₂ v = b := fun Q hQ ↦
    let ⟨n, _, hQn⟩ := C.mem_rightBlocks_iff.mp hQ
    ((CollectionLevel.wellLabeled_def l₁ l₂ _).mp
      ((Collection.wellLabeled_def l₁ l₂ C).mp hWF.wellLabeled n)).2 Q hQn
  refine ⟨hsupp_ne, fun q hq ↦ ⟨?_, ?_⟩, fun q ↦ ?_,
    (splitChildrenCollection_leftBlocks_eq h).symm ▸
      splitBlocks_pairwiseDisjoint Cu hWF.pairwise_leftBlocks,
    (splitChildrenCollection_rightBlocks_eq h).symm ▸
      splitBlocks_pairwiseDisjoint Cv hWF.pairwise_rightBlocks⟩
  · rw [splitChildrenCollection_support h, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hq
    rcases hq with ⟨P, hP, rfl⟩ | ⟨Q, hQ, rfl⟩
    exacts [(nonempty_of_mem_splitBlocks hP).card_pos, (nonempty_of_mem_splitBlocks hQ).card_pos]
  · rw [splitChildrenCollection_support h, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hq
    rw [Collection.count_def, CollectionLevel.count_def]
    rcases hq with ⟨P, hP, hPq⟩ | ⟨Q, hQ, hQq⟩
    · rw [splitChildrenCollection_level_left h q]
      exact Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hPq⟩⟩
    · rw [(C'.level q).card_eq, splitChildrenCollection_level_right h q]
      exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, hQq⟩⟩
  · rw [CollectionLevel.wellLabeled_def, splitChildrenCollection_level_left h,
      splitChildrenCollection_level_right h]
    exact ⟨fun P hP ↦ splitBlocks_wellLabeled l₁ Cu hWL_L P (Finset.mem_filter.mp hP).1,
      fun Q hQ ↦ splitBlocks_wellLabeled l₂ Cv hWL_R Q (Finset.mem_filter.mp hQ).1⟩

private theorem splitBlocks_filter_image_eq {Cu : Finset V₁} {Cv : Finset V₂}
    {C : Collection V₁ V₂} {Φ : V₁ → V₂} (hC : C.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ x ∈ C.leftNodes, x ∈ Cu ↔ Φ x ∈ Cv) (q : ℕ) :
    ((splitBlocks Cu C.leftBlocks).filter (·.card = q)).image (Finset.image Φ) =
      (splitBlocks Cv C.rightBlocks).filter (·.card = q) := by
  have himg := (splitBlocks_image_eq (blocks := C.leftBlocks) (Cu := Cu) (Cv := Cv)
    (Collection.leftNodes_def C ▸ hchild)).trans (by rw [C.rightBlocks_eq_image hC hΦ])
  ext Q; simp only [Finset.mem_image, Finset.mem_filter]; constructor
  · rintro ⟨P, ⟨hP, rfl⟩, rfl⟩
    exact ⟨himg ▸ Finset.mem_image_of_mem _ hP, Finset.card_image_of_injective _ hΦ⟩
  · rintro ⟨hQ, rfl⟩; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hQ)
    exact ⟨P, ⟨hP, (Finset.card_image_of_injective _ hΦ).symm⟩, rfl⟩

theorem splitChildrenCollection_ne_none_of_consistent {Cu : Finset V₁} {Cv : Finset V₂}
    {C : Collection V₁ V₂} {Φ : V₁ → V₂} (hC : C.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ x ∈ C.leftNodes, x ∈ Cu ↔ Φ x ∈ Cv) : splitChildrenCollection Cu Cv C ≠ none := by
  rw [ne_eq, splitChildrenCollection_eq_none_iff]; rintro ⟨q, _, hne⟩; apply hne
  rw [← splitBlocks_filter_image_eq hC hΦ hchild q,
    Finset.card_image_of_injective _ (Finset.image_injective hΦ)]

theorem not_consistentWith_of_splitChildrenCollection_eq_none {Cu : Finset V₁} {Cv : Finset V₂}
    {C : Collection V₁ V₂} {Φ : V₁ → V₂} (hΦ : Function.Injective Φ)
    (h : splitChildrenCollection Cu Cv C = none) :
    ¬(C.ConsistentWith Φ ∧ ∀ x ∈ C.leftNodes, x ∈ Cu ↔ Φ x ∈ Cv) :=
  fun ⟨hC, hchild⟩ ↦ splitChildrenCollection_ne_none_of_consistent hC hΦ hchild h

theorem splitChildrenCollection_consistentWith {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} {Φ : V₁ → V₂}
    (h : splitChildrenCollection Cu Cv C = some C') (hC : C.ConsistentWith Φ)
    (hΦ : Function.Injective Φ) (hchild : ∀ x ∈ C.leftNodes, x ∈ Cu ↔ Φ x ∈ Cv) :
    C'.ConsistentWith Φ := by
  rw [Collection.consistentWith_def]; intro q; rw [CollectionLevel.consistentWith_def]
  intro P hP; rw [splitChildrenCollection_level_left h q] at hP
  rw [splitChildrenCollection_level_right h q, ← splitBlocks_filter_image_eq hC hΦ hchild q]
  exact Finset.mem_image_of_mem _ hP

/-- Split every collection in `cols` by `(Cu, Cv)` (`article.tex:730`). -/
def splitChildrenCollections (Cu : Finset V₁) (Cv : Finset V₂) :
    List (Collection V₁ V₂) → Option (List (Collection V₁ V₂))
  | [] => some []
  | C :: cs =>
    match splitChildrenCollection Cu Cv C, splitChildrenCollections Cu Cv cs with
    | some C', some cs' => some (C' :: cs') | _, _ => none

@[simp] theorem splitChildrenCollections_nil (Cu : Finset V₁) (Cv : Finset V₂) :
    splitChildrenCollections Cu Cv ([] : List (Collection V₁ V₂)) = some [] := by
  rw [splitChildrenCollections]

@[simp] theorem splitChildrenCollections_cons (Cu : Finset V₁) (Cv : Finset V₂)
    (C : Collection V₁ V₂) (cs : List (Collection V₁ V₂)) :
    splitChildrenCollections Cu Cv (C :: cs) =
      match splitChildrenCollection Cu Cv C, splitChildrenCollections Cu Cv cs with
      | some C', some cs' => some (C' :: cs') | _, _ => none := by
  rw [splitChildrenCollections]
  cases splitChildrenCollection Cu Cv C <;> cases splitChildrenCollections Cu Cv cs <;> rfl

theorem splitChildrenCollections_eq_none_iff (Cu : Finset V₁) (Cv : Finset V₂) :
    ∀ cols : List (Collection V₁ V₂),
      splitChildrenCollections Cu Cv cols = none ↔
        ∃ C ∈ cols, splitChildrenCollection Cu Cv C = none
  | [] => by simp
  | C :: cs => by
    rw [splitChildrenCollections_cons]; cases hC : splitChildrenCollection Cu Cv C with
    | none => exact ⟨fun _ ↦ ⟨C, List.mem_cons_self, hC⟩, fun _ ↦ rfl⟩
    | some C' =>
      cases hcs : splitChildrenCollections Cu Cv cs with
      | none =>
        have ⟨C₀, hC₀, hnone⟩ := (splitChildrenCollections_eq_none_iff Cu Cv cs).mp hcs
        exact ⟨fun _ ↦ ⟨C₀, List.mem_cons_of_mem C hC₀, hnone⟩, fun _ ↦ rfl⟩
      | some cs' =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and, List.mem_cons]
        rintro C₀ (rfl | hC₀) hnone
        · simp [hC] at hnone
        · exact absurd ((splitChildrenCollections_eq_none_iff Cu Cv cs).mpr ⟨C₀, hC₀, hnone⟩)
            (by simp [hcs])

theorem splitChildrenCollections_ne_none_of_consistent {Cu : Finset V₁} {Cv : Finset V₂}
    {cols : List (Collection V₁ V₂)} {Φ : V₁ → V₂}
    (hcons : ∀ C ∈ cols, C.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ C ∈ cols, ∀ x ∈ C.leftNodes, x ∈ Cu ↔ Φ x ∈ Cv) :
    splitChildrenCollections Cu Cv cols ≠ none := by
  rw [ne_eq, splitChildrenCollections_eq_none_iff]; rintro ⟨C, hC, hnone⟩
  exact splitChildrenCollection_ne_none_of_consistent (hcons C hC) hΦ (hchild C hC) hnone

theorem not_consistentWith_of_splitChildrenCollections_eq_none {Cu : Finset V₁} {Cv : Finset V₂}
    {cols : List (Collection V₁ V₂)} {Φ : V₁ → V₂} (hΦ : Function.Injective Φ)
    (h : splitChildrenCollections Cu Cv cols = none) :
    ¬((∀ C ∈ cols, C.ConsistentWith Φ) ∧
      ∀ C ∈ cols, ∀ x ∈ C.leftNodes, x ∈ Cu ↔ Φ x ∈ Cv) :=
  fun ⟨hcons, hchild⟩ ↦ splitChildrenCollections_ne_none_of_consistent hcons hΦ hchild h

theorem splitChildrenCollections_consistent {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hΦ : Function.Injective Φ) : ∀ {cols cols' : List (Collection V₁ V₂)},
      splitChildrenCollections Cu Cv cols = some cols' → (∀ C ∈ cols, C.ConsistentWith Φ) →
      (∀ C ∈ cols, ∀ x ∈ C.leftNodes, x ∈ Cu ↔ Φ x ∈ Cv) → ∀ C' ∈ cols', C'.ConsistentWith Φ
  | [], _, h, _, _ => by
    simp only [splitChildrenCollections_nil, Option.some.injEq] at h; subst h; simp
  | C :: cs, cols', h, hcons, hchild => by
    rw [splitChildrenCollections_cons] at h
    cases hC : splitChildrenCollection Cu Cv C with
    | none => simp [hC] at h
    | some C' =>
      cases hcs : splitChildrenCollections Cu Cv cs with
      | none => simp [hC, hcs] at h
      | some cs' =>
        simp only [hC, hcs, Option.some.injEq] at h; subst h
        intro C₁ hC₁; rcases List.mem_cons.mp hC₁ with rfl | hC₁
        · exact splitChildrenCollection_consistentWith hC (hcons C List.mem_cons_self) hΦ
            (hchild C List.mem_cons_self)
        · exact splitChildrenCollections_consistent hΦ hcs
            (fun C₂ h₂ ↦ hcons C₂ (List.mem_cons_of_mem C h₂))
            (fun C₂ h₂ ↦ hchild C₂ (List.mem_cons_of_mem C h₂)) C₁ hC₁

theorem splitChildrenCollections_inv {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {Cu : Finset V₁} {Cv : Finset V₂} :
    ∀ {cols cols' : List (Collection V₁ V₂)},
      splitChildrenCollections Cu Cv cols = some cols' → (∀ C ∈ cols, C.WellFormed l₁ l₂) →
      cols.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) →
      cols.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) →
      (∀ C' ∈ cols', C'.WellFormed l₁ l₂) ∧
        cols'.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) ∧
        cols'.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) ∧
        (∀ C' ∈ cols', ∃ C ∈ cols, C'.leftNodes = C.leftNodes ∧ C'.rightNodes = C.rightNodes) ∧
        cols'.foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅ =
          cols.foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅ ∧
        cols'.foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅ =
          cols.foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅
  | [], _, h, _, _, _ => by
    simp only [splitChildrenCollections_nil, Option.some.injEq] at h; subst h; simp
  | C :: cs, cols', h, hWF, hL, hR => by
    rw [List.pairwise_cons] at hL hR; rw [splitChildrenCollections_cons] at h
    cases hC : splitChildrenCollection Cu Cv C with
    | none => simp [hC] at h
    | some C' =>
      cases hcs : splitChildrenCollections Cu Cv cs with
      | none => simp [hC, hcs] at h
      | some cs' =>
        simp only [hC, hcs, Option.some.injEq] at h; subst h
        obtain ⟨hWF', hL', hR', hsub', hunL, hunR⟩ := splitChildrenCollections_inv hcs
          (fun C₁ h₁ ↦ hWF C₁ (List.mem_cons_of_mem C h₁)) hL.2 hR.2
        have hCL := splitChildrenCollection_leftNodes_eq hC
        have hCR := splitChildrenCollection_rightNodes_eq hC
        refine ⟨fun C₁ h₁ ↦ (List.mem_cons.mp h₁).elim
            (· ▸ splitChildrenCollection_wellFormed hC (hWF C List.mem_cons_self)) (hWF' C₁),
          List.pairwise_cons.mpr ⟨fun C₁ h₁ ↦
            let ⟨C₀, h₀, eL, _⟩ := hsub' C₁ h₁; hCL ▸ eL ▸ hL.1 C₀ h₀, hL'⟩,
          List.pairwise_cons.mpr ⟨fun C₁ h₁ ↦
            let ⟨C₀, h₀, _, eR⟩ := hsub' C₁ h₁; hCR ▸ eR ▸ hR.1 C₀ h₀, hR'⟩,
          fun C₁ h₁ ↦ (List.mem_cons.mp h₁).elim (· ▸ ⟨C, List.mem_cons_self, hCL, hCR⟩)
            (fun h₁' ↦ let ⟨C₀, h₀, eL, eR⟩ := hsub' C₁ h₁'
              ⟨C₀, List.mem_cons_of_mem C h₀, eL, eR⟩),
          by rw [List.foldr_cons, List.foldr_cons, hCL, hunL],
          by rw [List.foldr_cons, List.foldr_cons, hCR, hunR]⟩

end SplitCollections

section SplitState

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

private theorem TreeCiphering.mem_children_iff_of_eq {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} (φ : TreeCiphering T₁ T₂) {u : V₁} {v : V₂} (huv : φ u = v)
    (x : V₁) : x ∈ T₁.children u ↔ φ x ∈ T₂.children v := by
  rw [← huv, ← φ.toTreeIsom_apply, ← φ.toTreeIsom_apply]
  exact φ.toTreeIsom.map_mem_children_iff.symm

/-- Split every bag and collection of `st` by the children of `(u, v)` (`article.tex:726–731`). -/
noncomputable def splitChildrenState (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  match splitChildrenBags (T₁.children u) (T₂.children v) st.bags,
        splitChildrenCollections (T₁.children u) (T₂.children v) st.collections with
  | some bs', some cs' => some ⟨st.nodeBij, st.labelBij, bs', cs'⟩ | _, _ => none

theorem splitChildrenState_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    splitChildrenState T₁ T₂ u v st =
      match splitChildrenBags (T₁.children u) (T₂.children v) st.bags,
            splitChildrenCollections (T₁.children u) (T₂.children v) st.collections with
      | some bs', some cs' => some ⟨st.nodeBij, st.labelBij, bs', cs'⟩ | _, _ => none := by
  rw [splitChildrenState]
  cases splitChildrenBags (T₁.children u) (T₂.children v) st.bags <;>
    cases splitChildrenCollections (T₁.children u) (T₂.children v) st.collections <;> rfl

theorem splitChildrenState_nodeBij_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : splitChildrenState T₁ T₂ u v st = some st') :
    st'.nodeBij = st.nodeBij ∧ st'.labelBij = st.labelBij := by
  rw [splitChildrenState_def] at h
  cases hbs : splitChildrenBags (T₁.children u) (T₂.children v) st.bags <;>
    cases hcs : splitChildrenCollections (T₁.children u) (T₂.children v) st.collections <;>
    simp only [hbs, hcs, reduceCtorEq, Option.some.injEq] at h
  subst h; exact ⟨rfl, rfl⟩

theorem splitChildrenState_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : splitChildrenState T₁ T₂ u v st = some st') (hE : AlgoExecInv T₁ T₂ st) :
    AlgoExecInv T₁ T₂ st' :=
  let ⟨hn, hl⟩ := splitChildrenState_nodeBij_labelBij h; algoExecInv_of_nodeBij_labelBij_eq hE hn hl

theorem splitChildrenState_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : splitChildrenState T₁ T₂ u v st = some st') (hS : AlgoStructInv T₁ T₂ st) :
    AlgoStructInv T₁ T₂ st' := by
  rw [splitChildrenState_def] at h
  cases hbs : splitChildrenBags (T₁.children u) (T₂.children v) st.bags with
  | none => simp [hbs] at h
  | some bs' =>
    cases hcs : splitChildrenCollections (T₁.children u) (T₂.children v) st.collections with
    | none => simp [hbs, hcs] at h
    | some cs' =>
      simp only [hbs, hcs, Option.some.injEq] at h; subst h
      obtain ⟨hbsL, hbsR, hsubB, hunBL, hunBR⟩ :=
        splitChildrenBags_inv hbs hS.bags_pairwise_left hS.bags_pairwise_right
      obtain ⟨hWF', hcsL, hcsR, hsubC, hunCL, hunCR⟩ :=
        splitChildrenCollections_inv hcs (fun C hC ↦ hS.collections_wellFormed hC)
          hS.collections_pairwise_left hS.collections_pairwise_right
      rw [algoStructInv_def]
      refine ⟨hS.labelBij_dom_subset, hS.labelBij_img_subset, hbsL, hbsR, hWF', hcsL, hcsR,
        fun B' hB' C' hC' ↦ ?_, ?_, ?_⟩
      · obtain ⟨B, hB, hBL, hBR⟩ := hsubB B' hB'; obtain ⟨C, hC, eCL, eCR⟩ := hsubC C' hC'
        exact ⟨eCL ▸ (hS.disjoint_bag_collection hB hC).1.mono_left hBL,
          eCR ▸ (hS.disjoint_bag_collection hB hC).2.mono_left hBR⟩
      · simp only [AlgoState.leftBlocks_biUnion_eq]
        rw [hunBL, hunCL, ← st.leftBlocks_biUnion_eq]; exact hS.leftBlocks_biUnion
      · simp only [AlgoState.rightBlocks_biUnion_eq]
        rw [hunBR, hunCR, ← st.rightBlocks_biUnion_eq]; exact hS.rightBlocks_biUnion

theorem splitChildrenState_consistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {φ : TreeCiphering T₁ T₂} {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : splitChildrenState T₁ T₂ u v st = some st')
    (hC : AlgoConsistent T₁ T₂ φ st) (huv : φ u = v) : AlgoConsistent T₁ T₂ φ st' := by
  rw [splitChildrenState_def] at h
  cases hbs : splitChildrenBags (T₁.children u) (T₂.children v) st.bags with
  | none => simp [hbs] at h
  | some bs' =>
    cases hcs : splitChildrenCollections (T₁.children u) (T₂.children v) st.collections with
    | none => simp [hbs, hcs] at h
    | some cs' =>
      simp only [hbs, hcs, Option.some.injEq] at h; subst h
      have hchild : ∀ x : V₁, x ∈ T₁.children u ↔ φ x ∈ T₂.children v :=
        φ.mem_children_iff_of_eq huv
      rw [algoConsistent_def]
      refine ⟨hC.nodeBij_extendsBy, hC.labelExtendsBy,
        splitChildrenBags_consistent hbs (fun B hB ↦ hC.bags_consistentWith hB)
          (fun _ _ x _ ↦ hchild x),
        splitChildrenCollections_consistent (EquivLike.injective φ) hcs
          (fun C hC' ↦ hC.collections_consistentWith hC') (fun _ _ x _ ↦ hchild x)⟩

theorem splitChildrenState_universalConsistent {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : splitChildrenState T₁ T₂ u v st = some st')
    (hU : AlgoUniversalConsistent T₁ T₂ st) (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v) :
    AlgoUniversalConsistent T₁ T₂ st' :=
  (algoUniversalConsistent_def T₁ T₂ st').mpr ⟨splitChildrenState_structInv h hU.structInv,
    fun φ ↦ splitChildrenState_consistent h (hU.consistent φ) (huv φ)⟩

theorem splitChildrenState_ne_none_of_consistent {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂} {u : V₁} {v : V₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (hC : AlgoConsistent T₁ T₂ φ st) (huv : φ u = v) :
    splitChildrenState T₁ T₂ u v st ≠ none := by
  have hchild : ∀ x : V₁, x ∈ T₁.children u ↔ φ x ∈ T₂.children v := φ.mem_children_iff_of_eq huv
  have hnb := splitChildrenBags_ne_none_of_consistent (fun B hB ↦ hC.bags_consistentWith hB)
    (EquivLike.injective φ) (fun _ _ x _ ↦ hchild x)
  have hnc := splitChildrenCollections_ne_none_of_consistent
    (fun C hC' ↦ hC.collections_consistentWith hC') (EquivLike.injective φ)
    (fun _ _ x _ ↦ hchild x)
  rw [splitChildrenState_def]
  cases hbs : splitChildrenBags (T₁.children u) (T₂.children v) st.bags with
  | none => exact absurd hbs hnb
  | some bs' =>
    cases hcs : splitChildrenCollections (T₁.children u) (T₂.children v) st.collections with
    | none => exact absurd hcs hnc | some cs' => simp

theorem splitChildrenState_exists_some_of_cipherIso {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {u : V₁} {v : V₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hiso : CipherIso T₁ T₂) (hU : AlgoUniversalConsistent T₁ T₂ st)
    (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v) :
    ∃ st', splitChildrenState T₁ T₂ u v st = some st' :=
  let ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hiso
  Option.ne_none_iff_exists'.mp
    (splitChildrenState_ne_none_of_consistent (hU.consistent φ) (huv φ))

theorem not_cipherIso_of_splitChildrenState_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {u : V₁} {v : V₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hnone : splitChildrenState T₁ T₂ u v st = none)
    (hU : AlgoUniversalConsistent T₁ T₂ st) (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v) :
    ¬CipherIso T₁ T₂ := fun hiso ↦
  let ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hiso
  splitChildrenState_ne_none_of_consistent (hU.consistent φ) (huv φ) hnone

end SplitState

section CollectionSearchRatio

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]

omit [DecidableEq V₂] in
theorem Collection.level_left_eq_filter_leftBlocks (C : Collection V₁ V₂) (k : ℕ) :
    (C.level k).left = C.leftBlocks.filter (·.card = k) := by
  ext P; rw [Finset.mem_filter, Collection.mem_leftBlocks_iff]; constructor
  · intro hP; have hk : k ∈ C.support := by
      by_contra hk; rw [C.level_left_eq_empty_of_notMem hk] at hP; exact Finset.notMem_empty P hP
    exact ⟨⟨k, hk, hP⟩, (C.level k).card_left_mem P hP⟩
  · rintro ⟨⟨n, _, hPn⟩, hcard⟩
    have hn : n = k := ((C.level n).card_left_mem P hPn).symm.trans hcard; exact hn ▸ hPn

omit [DecidableEq V₂] in
theorem Collection.count_eq_card_filter_leftBlocks (C : Collection V₁ V₂) (k : ℕ) :
    C.count k = (C.leftBlocks.filter (·.card = k)).card := by
  rw [Collection.count_def, CollectionLevel.count_def, C.level_left_eq_filter_leftBlocks]

theorem splitBlocks_eq_insert_insert_erase {X : Type*} [DecidableEq X] {S : Finset X}
    {blocks : Finset (Finset X)} {P₀ : Finset X} (hP₀ : P₀ ∈ blocks)
    (hpw : (blocks : Set (Finset X)).Pairwise Disjoint) (hne : ∀ P ∈ blocks, P.Nonempty)
    (h1 : (P₀ ∩ S).Nonempty) (h2 : (P₀ \ S).Nonempty)
    (hother : ∀ P ∈ blocks, P ≠ P₀ → Disjoint P S ∨ P ⊆ S) :
    splitBlocks S blocks = insert (P₀ ∩ S) (insert (P₀ \ S) (blocks.erase P₀)) ∧
      P₀ ∩ S ≠ P₀ \ S ∧ P₀ ∩ S ∉ blocks.erase P₀ ∧ P₀ \ S ∉ blocks.erase P₀ := by
  have h12 : P₀ ∩ S ≠ P₀ \ S := fun heq ↦ by
    obtain ⟨x, hx⟩ := h1; exact (Finset.mem_sdiff.mp (heq ▸ hx)).2 (Finset.mem_inter.mp hx).2
  have h1_not : P₀ ∩ S ∉ blocks.erase P₀ := fun hmem ↦ by
    rw [Finset.mem_erase] at hmem; obtain ⟨x, hx⟩ := h1
    exact Finset.disjoint_left.mp (hpw hmem.2 hP₀ hmem.1) hx (Finset.mem_inter.mp hx).1
  have h2_not : P₀ \ S ∉ blocks.erase P₀ := fun hmem ↦ by
    rw [Finset.mem_erase] at hmem; obtain ⟨x, hx⟩ := h2
    exact Finset.disjoint_left.mp (hpw hmem.2 hP₀ hmem.1) hx (Finset.mem_sdiff.mp hx).1
  refine ⟨?_, h12, h1_not, h2_not⟩
  ext P'; simp only [mem_splitBlocks_iff, Finset.mem_insert, Finset.mem_erase]; constructor
  · rintro ⟨hP'ne, P, hP, hP'eq⟩; by_cases hPP₀ : P = P₀
    · subst hPP₀; rcases hP'eq with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · rcases hother P hP hPP₀ with hdisj | hsub <;> rcases hP'eq with rfl | rfl
      · exact False.elim (Finset.not_nonempty_empty
          (Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸ hP'ne))
      · rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]; exact Or.inr (Or.inr ⟨hPP₀, hP⟩)
      · rw [Finset.inter_eq_left.mpr hsub]; exact Or.inr (Or.inr ⟨hPP₀, hP⟩)
      · exact False.elim (Finset.not_nonempty_empty
          (Finset.sdiff_eq_empty_iff_subset.mpr hsub ▸ hP'ne))
  · rintro (rfl | rfl | ⟨hPP₀, hP⟩)
    · exact ⟨h1, P₀, hP₀, Or.inl rfl⟩
    · exact ⟨h2, P₀, hP₀, Or.inr rfl⟩
    · rcases hother P' hP hPP₀ with hdisj | hsub
      · exact ⟨hne P' hP, P', hP, Or.inr (Finset.sdiff_eq_self_iff_disjoint.mpr hdisj).symm⟩
      · exact ⟨hne P' hP, P', hP, Or.inl (Finset.inter_eq_left.mpr hsub).symm⟩

private theorem card_filter_insert_of_notMem {X : Type*} [DecidableEq X] (A : Finset X)
    (x : X) (hx : x ∉ A) (p : X → Prop) [DecidablePred p] :
    ((insert x A).filter p).card = if p x then (A.filter p).card + 1 else (A.filter p).card := by
  rw [Finset.filter_insert]; split_ifs with hp
  · exact Finset.card_insert_of_notMem fun h ↦ hx (Finset.mem_filter.mp h).1
  · rfl

private theorem card_filter_erase_of_mem {X : Type*} [DecidableEq X] (A : Finset X)
    (x : X) (hx : x ∈ A) (p : X → Prop) [DecidablePred p] :
    ((A.erase x).filter p).card = if p x then (A.filter p).card - 1 else (A.filter p).card := by
  rw [Finset.filter_erase]; split_ifs with hp
  · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, hp⟩)
  · rw [Finset.erase_eq_of_notMem fun h ↦ hp (Finset.mem_filter.mp h).2]

private theorem splitChildrenCollection_count_step {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (hC : splitChildrenCollection Cu Cv C = some C')
    (hdisj : (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint)
    (hne_blocks : ∀ P ∈ C.leftBlocks, P.Nonempty) {P₀ : Finset V₁} (hP₀ : P₀ ∈ C.leftBlocks)
    (h1 : (P₀ ∩ Cu).Nonempty) (h2 : (P₀ \ Cu).Nonempty)
    (hother : ∀ P ∈ C.leftBlocks, P ≠ P₀ → Disjoint P Cu ∨ P ⊆ Cu) (k : ℕ) :
    C'.count k = (if (P₀ ∩ Cu).card = k then 1 else 0) +
      (if (P₀ \ Cu).card = k then 1 else 0) +
      (if P₀.card = k then C.count k - 1 else C.count k) := by
  obtain ⟨hsb, h12, h1not, h2not⟩ :=
    splitBlocks_eq_insert_insert_erase hP₀ hdisj hne_blocks h1 h2 hother
  rw [Collection.count_def, CollectionLevel.count_def, splitChildrenCollection_level_left hC k,
    hsb, card_filter_insert_of_notMem _ _ (by simp [h12, h1not]),
    card_filter_insert_of_notMem _ _ h2not, card_filter_erase_of_mem _ _ hP₀,
    ← C.count_eq_card_filter_leftBlocks k]
  split_ifs <;> omega

/-- Exact integer search-space splitting ratio for `splitChildrenCollection` when a single block
`P₀ ∈ C.leftBlocks` of size `p + q` (`p ≠ q`, `0 < p`, `0 < q`) splits into `P₀ ∩ Cu` (size `p`)
and `P₀ \ Cu` (size `q`) while every other block of `C.leftBlocks` remains intact
(`article.tex:817`). -/
theorem splitChildrenCollection_searchCard_mul {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (hC : splitChildrenCollection Cu Cv C = some C')
    (hdisj : (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint)
    (hne_blocks : ∀ P ∈ C.leftBlocks, P.Nonempty)
    {P₀ : Finset V₁} (hP₀ : P₀ ∈ C.leftBlocks) {p q : ℕ} (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hpq_ne : p ≠ q) (hcard1 : (P₀ ∩ Cu).card = p) (hcard2 : (P₀ \ Cu).card = q)
    (hother : ∀ P ∈ C.leftBlocks, P ≠ P₀ → Disjoint P Cu ∨ P ⊆ Cu) :
    C.searchCard * ((C.count p + 1) * (C.count q + 1)) =
      C'.searchCard * (Nat.choose (p + q) p * C.count (p + q)) := by
  have h1 : (P₀ ∩ Cu).Nonempty := Finset.card_pos.mp (hcard1 ▸ hp_pos)
  have h2 : (P₀ \ Cu).Nonempty := Finset.card_pos.mp (hcard2 ▸ hq_pos)
  have hP₀card : P₀.card = p + q := by
    rw [← Finset.card_inter_add_card_sdiff P₀ Cu, hcard1, hcard2]
  have hcnt := splitChildrenCollection_count_step hC hdisj hne_blocks hP₀ h1 h2 hother
  have hcpq : 1 ≤ C.count (p + q) := by
    rw [C.count_eq_card_filter_leftBlocks]
    exact Finset.card_pos.mpr ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, hP₀card⟩⟩
  refine collectionSearchCard_split_mul hp_pos hq_pos hpq_ne hcpq ?_ ?_ ?_ ?_
  · rw [hcnt p, hcard1, hcard2, hP₀card]; simp [hpq_ne.symm, hq_pos.ne']; omega
  · rw [hcnt q, hcard1, hcard2, hP₀card]; simp [hpq_ne, hp_pos.ne']; omega
  · rw [hcnt (p + q), hcard1, hcard2, hP₀card]; simp [hq_pos.ne', hp_pos.ne']
  · intro k hkp hkq hkpq
    rw [hcnt k, hcard1, hcard2, hP₀card]; simp [hkp.symm, hkq.symm, hkpq.symm]

/-- Rational search-space splitting ratio for `splitChildrenCollection` (`p ≠ q`,
`article.tex:817`). -/
theorem splitChildrenCollection_searchCard_div_rat {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (hC : splitChildrenCollection Cu Cv C = some C')
    (hdisj : (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint)
    (hne_blocks : ∀ P ∈ C.leftBlocks, P.Nonempty)
    {P₀ : Finset V₁} (hP₀ : P₀ ∈ C.leftBlocks) {p q : ℕ} (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hpq_ne : p ≠ q) (hcard1 : (P₀ ∩ Cu).card = p) (hcard2 : (P₀ \ Cu).card = q)
    (hother : ∀ P ∈ C.leftBlocks, P ≠ P₀ → Disjoint P Cu ∨ P ⊆ Cu) :
    (C.searchCard : ℚ) / (C'.searchCard : ℚ) =
      ((Nat.choose (p + q) p : ℚ) * (C.count (p + q) : ℚ)) /
        (((C.count p : ℚ) + 1) * ((C.count q : ℚ) + 1)) := by
  have hpos' : (C'.searchCard : ℚ) ≠ 0 := by exact_mod_cast (Collection.searchCard_pos C').ne'
  have hdenom : (((C.count p : ℚ) + 1) * ((C.count q : ℚ) + 1)) ≠ 0 := by positivity
  rw [div_eq_div_iff hpos' hdenom, mul_comm _ (C'.searchCard : ℚ)]
  exact_mod_cast splitChildrenCollection_searchCard_mul hC hdisj hne_blocks hP₀ hp_pos hq_pos
    hpq_ne hcard1 hcard2 hother

/-- Repaired integer search-space splitting ratio for `splitChildrenCollection` when `p = q > 0`
(`article.tex:817`). -/
theorem splitChildrenCollection_searchCard_eq_mul {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (hC : splitChildrenCollection Cu Cv C = some C')
    (hdisj : (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint)
    (hne_blocks : ∀ P ∈ C.leftBlocks, P.Nonempty)
    {P₀ : Finset V₁} (hP₀ : P₀ ∈ C.leftBlocks) {p : ℕ} (hp_pos : 0 < p)
    (hcard1 : (P₀ ∩ Cu).card = p) (hcard2 : (P₀ \ Cu).card = p)
    (hother : ∀ P ∈ C.leftBlocks, P ≠ P₀ → Disjoint P Cu ∨ P ⊆ Cu) :
    C.searchCard * ((C.count p + 1) * (C.count p + 2)) =
      C'.searchCard * (Nat.choose (2 * p) p * C.count (2 * p)) := by
  have h1 : (P₀ ∩ Cu).Nonempty := Finset.card_pos.mp (hcard1 ▸ hp_pos)
  have h2 : (P₀ \ Cu).Nonempty := Finset.card_pos.mp (hcard2 ▸ hp_pos)
  have hP₀card : P₀.card = 2 * p := by
    rw [← Finset.card_inter_add_card_sdiff P₀ Cu, hcard1, hcard2, two_mul]
  have hcnt := splitChildrenCollection_count_step hC hdisj hne_blocks hP₀ h1 h2 hother
  have hc2p : 1 ≤ C.count (2 * p) := by
    rw [C.count_eq_card_filter_leftBlocks]
    exact Finset.card_pos.mpr ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, hP₀card⟩⟩
  refine collectionSearchCard_split_eq_mul hp_pos hc2p ?_ ?_ ?_
  · rw [hcnt p, hcard1, hcard2, hP₀card]; simp [show 2 * p ≠ p by omega]; omega
  · rw [hcnt (2 * p), hcard1, hcard2, hP₀card]; simp [show p ≠ 2 * p by omega]
  · intro k hkp hk2p; rw [hcnt k, hcard1, hcard2, hP₀card]; simp [hkp.symm, hk2p.symm]

/-- Repaired rational search-space splitting ratio for `splitChildrenCollection` when `p = q > 0`
(`article.tex:817`). -/
theorem splitChildrenCollection_searchCard_eq_div_rat {Cu : Finset V₁} {Cv : Finset V₂}
    {C C' : Collection V₁ V₂} (hC : splitChildrenCollection Cu Cv C = some C')
    (hdisj : (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint)
    (hne_blocks : ∀ P ∈ C.leftBlocks, P.Nonempty)
    {P₀ : Finset V₁} (hP₀ : P₀ ∈ C.leftBlocks) {p : ℕ} (hp_pos : 0 < p)
    (hcard1 : (P₀ ∩ Cu).card = p) (hcard2 : (P₀ \ Cu).card = p)
    (hother : ∀ P ∈ C.leftBlocks, P ≠ P₀ → Disjoint P Cu ∨ P ⊆ Cu) :
    (C.searchCard : ℚ) / (C'.searchCard : ℚ) =
      ((Nat.choose (2 * p) p : ℚ) * (C.count (2 * p) : ℚ)) /
        (((C.count p : ℚ) + 1) * ((C.count p : ℚ) + 2)) := by
  have hpos' : (C'.searchCard : ℚ) ≠ 0 := by exact_mod_cast (Collection.searchCard_pos C').ne'
  have hdenom : (((C.count p : ℚ) + 1) * ((C.count p : ℚ) + 2)) ≠ 0 := by positivity
  rw [div_eq_div_iff hpos' hdenom, mul_comm _ (C'.searchCard : ℚ)]
  exact_mod_cast splitChildrenCollection_searchCard_eq_mul hC hdisj hne_blocks hP₀ hp_pos
    hcard1 hcard2 hother

end CollectionSearchRatio

end Papers.arxiv_2105_05685
