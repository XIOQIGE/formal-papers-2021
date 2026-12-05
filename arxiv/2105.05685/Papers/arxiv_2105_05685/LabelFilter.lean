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

public import Papers.arxiv_2105_05685.StateInv
import Mathlib.Tactic

/-!
# Label Preprocessing Filter and Bag-Level Deduction Rule 3

Formalizes the label preprocessing filter (`applyLabelFilterToBag`, `applyLabelFilter`) and
bag-level Deduction Rule 3 (`deductionRule3Bag`) from Section 3.4 (`ss:preprocessing`,
`rule:attr`, `article.tex:759–768`) of Florian Ingels and Romain Azaïs, *"Isomorphic unordered
labeled trees up to substitution ciphering"* (`arXiv:2105.05685v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.labelSlice`, `Papers.arxiv_2105_05685.deductionRule3Bag`
- `Papers.arxiv_2105_05685.applyLabelFilterToBag`, `Papers.arxiv_2105_05685.applyLabelFilter`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. Private Helpers -/

private theorem foldr_union_append {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (xs ys : List α) : (xs ++ ys).foldr (fun x acc ↦ f x ∪ acc) ∅ =
      xs.foldr (fun x acc ↦ f x ∪ acc) ∅ ∪ ys.foldr (fun x acc ↦ f x ∪ acc) ∅ := by
  ext y; simp only [Finset.mem_union, mem_foldr_union_iff, List.mem_append]; aesop

private theorem foldr_union_eq_biUnion {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (xs : List α) : xs.foldr (fun x acc ↦ f x ∪ acc) ∅ = (xs.map f).toFinset.biUnion id := by
  ext y
  simp only [mem_foldr_union_iff, Finset.mem_biUnion, id_eq, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hy⟩, fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩

private theorem pairwise_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → (∀ x ∈ l, ∀ y ∈ l, R x y → S x y) → l.Pairwise S
  | [], _, _ => .nil
  | x :: _, hl, h => by
    rw [List.pairwise_cons] at hl ⊢
    exact ⟨fun y hy ↦ h x (.head _) y (.tail x hy) (hl.1 y hy),
      pairwise_imp_of_mem hl.2 fun a ha b hb ↦ h a (.tail x ha) b (.tail x hb)⟩

private theorem biUnion_bag_union_col_eq {V₁ V₂ W : Type*} [DecidableEq W]
    (bagOf : Bag V₁ V₂ → Finset W) (colOf : Collection V₁ V₂ → Finset W)
    {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)} {S : Finset W}
    (hsubB : ∀ B' ∈ bs, bagOf B' ⊆ S) (hsubC : ∀ C, oc = some C → colOf C ⊆ S)
    (hcov : ∀ w ∈ S, (∃ B' ∈ bs, w ∈ bagOf B') ∨ (∃ C, oc = some C ∧ w ∈ colOf C)) :
    (bs.map bagOf).toFinset.biUnion id ∪ oc.elim ∅ colOf = S := by
  ext w; simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, List.mem_toFinset, List.mem_map]
  refine ⟨?_, fun hw ↦ (hcov w hw).elim (fun ⟨B', hB', hwB⟩ ↦ Or.inl ⟨_, ⟨B', hB', rfl⟩, hwB⟩)
    fun ⟨C, hC, hwC⟩ ↦ Or.inr (hC ▸ hwC)⟩
  rintro (⟨_, ⟨B', hB', rfl⟩, hw⟩ | hw)
  · exact hsubB B' hB' hw
  · cases oc with | none => simp at hw | some C => exact hsubC C rfl hw

private theorem mapSplitOption_cons_eq_some {γ V₁ V₂ : Type*}
    {f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))} {x : γ} {xs : List γ}
    {bs' : List (Bag V₁ V₂)} {cs' : List (Collection V₁ V₂)}
    (h : mapSplitOption f (x :: xs) = some (bs', cs')) :
    ∃ bs oc restB restC, f x = some (bs, oc) ∧ mapSplitOption f xs = some (restB, restC) ∧
      bs' = bs ++ restB ∧ cs' = oc.elim restC (· :: restC) := by
  rw [mapSplitOption_cons] at h
  rcases hfx : f x with _ | ⟨bs, oc⟩ <;> [simp [hfx] at h; skip]
  rcases hxs : mapSplitOption f xs with _ | ⟨restB, restC⟩ <;> [simp [hfx, hxs] at h; skip]
  simp only [hfx, hxs, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨bs, oc, restB, restC, rfl, rfl, h.1.symm, by cases oc <;> exact h.2.symm⟩

private theorem mapSplitOption_foldr_union {γ V₁ V₂ W : Type*} [DecidableEq W]
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂)))
    (bagOf : Bag V₁ V₂ → Finset W) (colOf : Collection V₁ V₂ → Finset W) (elemOf : γ → Finset W) :
    ∀ {xs : List γ} {bs' : List (Bag V₁ V₂)} {cs' : List (Collection V₁ V₂)},
      mapSplitOption f xs = some (bs', cs') →
      (∀ x ∈ xs, ∀ bs oc, f x = some (bs, oc) →
        (bs.map bagOf).toFinset.biUnion id ∪ oc.elim ∅ colOf = elemOf x) →
      (bs'.map bagOf).toFinset.biUnion id ∪ cs'.foldr (fun C acc ↦ colOf C ∪ acc) ∅ =
        xs.foldr (fun x acc ↦ elemOf x ∪ acc) ∅
  | [], _, _, h, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | x :: xs, _, _, h, hloc => by
    obtain ⟨bs, oc, restB, restC, hfx, hxs, rfl, rfl⟩ := mapSplitOption_cons_eq_some h
    have ih := mapSplitOption_foldr_union f bagOf colOf elemOf hxs fun y hy ↦ hloc y (.tail x hy)
    rw [List.map_append, List.toFinset_append, Finset.union_biUnion, List.foldr_cons,
      ← hloc x (.head _) bs oc hfx, ← ih]
    cases oc <;> simp only [Option.elim_none, Option.elim_some, Finset.union_empty,
      List.foldr_cons] <;> ac_rfl

private theorem mapSplitOption_struct_props {γ V₁ V₂ α₁ α₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] (l₁ : V₁ → α₁) (l₂ : V₂ → α₂)
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂)))
    (leftOf : γ → Finset V₁) (rightOf : γ → Finset V₂)
    {xs : List γ} {bs' : List (Bag V₁ V₂)} {cs' : List (Collection V₁ V₂)}
    (hm : mapSplitOption f xs = some (bs', cs'))
    (hxL : xs.Pairwise fun x₁ x₂ ↦ Disjoint (leftOf x₁) (leftOf x₂))
    (hxR : xs.Pairwise fun x₁ x₂ ↦ Disjoint (rightOf x₁) (rightOf x₂))
    (hloc : ∀ x ∈ xs, ∀ bs oc, f x = some (bs, oc) →
      bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
      bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
      (∀ B' ∈ bs, B'.left ⊆ leftOf x ∧ B'.right ⊆ rightOf x) ∧
      (∀ C, oc = some C → C.WellFormed l₁ l₂ ∧ C.leftNodes ⊆ leftOf x ∧
        C.rightNodes ⊆ rightOf x ∧
        ∀ B' ∈ bs, Disjoint B'.left C.leftNodes ∧ Disjoint B'.right C.rightNodes) ∧
      ((bs.map Bag.left).toFinset.biUnion id ∪ oc.elim ∅ Collection.leftNodes = leftOf x) ∧
      ((bs.map Bag.right).toFinset.biUnion id ∪ oc.elim ∅ Collection.rightNodes = rightOf x)) :
    bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
      bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
      (∀ C ∈ cs', C.WellFormed l₁ l₂) ∧
      cs'.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) ∧
      cs'.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) ∧
      (∀ B' ∈ bs', ∀ C ∈ cs', Disjoint B'.left C.leftNodes ∧ Disjoint B'.right C.rightNodes) ∧
      (∀ B' ∈ bs', ∃ x ∈ xs, B'.left ⊆ leftOf x ∧ B'.right ⊆ rightOf x) ∧
      (∀ C ∈ cs', ∃ x ∈ xs, C.leftNodes ⊆ leftOf x ∧ C.rightNodes ⊆ rightOf x) ∧
      ((bs'.map Bag.left).toFinset.biUnion id ∪ cs'.foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅ =
        xs.foldr (fun x acc ↦ leftOf x ∪ acc) ∅) ∧
      ((bs'.map Bag.right).toFinset.biUnion id ∪ cs'.foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅ =
        xs.foldr (fun x acc ↦ rightOf x ∪ acc) ∅) := by
  classical
  obtain ⟨_, hmemB, hmemC⟩ := mapSplitOption_mem_iff _ hm
  refine ⟨mapSplitOption_pairwise_bags _ _ hm (fun x hx _ _ hfx ↦ (hloc x hx _ _ hfx).1)
      (pairwise_imp_of_mem hxL fun x₁ hx₁ x₂ hx₂ hd _ _ _ _ hfx₁ hfx₂ B₁ hB₁ B₂ hB₂ ↦
        hd.mono ((hloc x₁ hx₁ _ _ hfx₁).2.2.1 B₁ hB₁).1 ((hloc x₂ hx₂ _ _ hfx₂).2.2.1 B₂ hB₂).1),
    mapSplitOption_pairwise_bags _ _ hm (fun x hx _ _ hfx ↦ (hloc x hx _ _ hfx).2.1)
      (pairwise_imp_of_mem hxR fun x₁ hx₁ x₂ hx₂ hd _ _ _ _ hfx₁ hfx₂ B₁ hB₁ B₂ hB₂ ↦
        hd.mono ((hloc x₁ hx₁ _ _ hfx₁).2.2.1 B₁ hB₁).2 ((hloc x₂ hx₂ _ _ hfx₂).2.2.1 B₂ hB₂).2),
    fun C hC ↦ let ⟨x, hx, _, hfx⟩ := (hmemC C).mp hC; ((hloc x hx _ _ hfx).2.2.2.1 C rfl).1,
    mapSplitOption_pairwise_cols _ _ hm (pairwise_imp_of_mem hxL
      fun x₁ hx₁ x₂ hx₂ hd _ C₁ _ C₂ hfx₁ hfx₂ ↦ hd.mono
        ((hloc x₁ hx₁ _ _ hfx₁).2.2.2.1 C₁ rfl).2.1 ((hloc x₂ hx₂ _ _ hfx₂).2.2.2.1 C₂ rfl).2.1),
    mapSplitOption_pairwise_cols _ _ hm (pairwise_imp_of_mem hxR
      fun x₁ hx₁ x₂ hx₂ hd _ C₁ _ C₂ hfx₁ hfx₂ ↦ hd.mono ((hloc x₁ hx₁ _ _
        hfx₁).2.2.2.1 C₁ rfl).2.2.1 ((hloc x₂ hx₂ _ _ hfx₂).2.2.2.1 C₂ rfl).2.2.1),
    fun B' hB' C hC ↦ ?_,
    fun B' hB' ↦ let ⟨x, hx, _, _, hfx, hmB⟩ := (hmemB B').mp hB'
      ⟨x, hx, (hloc x hx _ _ hfx).2.2.1 B' hmB⟩,
    fun C hC ↦ let ⟨x, hx, _, hfx⟩ := (hmemC C).mp hC
      let hs := (hloc x hx _ _ hfx).2.2.2.1 C rfl; ⟨x, hx, hs.2.1, hs.2.2.1⟩,
    mapSplitOption_foldr_union f Bag.left Collection.leftNodes leftOf hm
      fun x hx bs oc hfx ↦ (hloc x hx bs oc hfx).2.2.2.2.1,
    mapSplitOption_foldr_union f Bag.right Collection.rightNodes rightOf hm
      fun x hx bs oc hfx ↦ (hloc x hx bs oc hfx).2.2.2.2.2⟩
  obtain ⟨x₁, hx₁, bs₁, _, hfx₁, hB'm⟩ := (hmemB B').mp hB'
  obtain ⟨x₂, hx₂, _, hfx₂⟩ := (hmemC C).mp hC
  by_cases hxeq : x₁ = x₂
  · subst hxeq
    rcases Prod.mk.injEq .. |>.mp (Option.some.inj (hfx₁.symm.trans hfx₂)) with ⟨rfl, rfl⟩
    exact ((hloc x₁ hx₁ bs₁ (some C) hfx₁).2.2.2.1 C rfl).2.2.2 B' hB'm
  · have hB := (hloc x₁ hx₁ _ _ hfx₁).2.2.1 B' hB'm
    have hC := (hloc x₂ hx₂ _ _ hfx₂).2.2.2.1 C rfl
    exact ⟨(pairwise_rel_of_symm ⟨fun _ _ hd ↦ hd.symm⟩ hxL hx₁ hx₂ hxeq).mono hB.1 hC.2.1,
      (pairwise_rel_of_symm ⟨fun _ _ hd ↦ hd.symm⟩ hxR hx₁ hx₂ hxeq).mono hB.2 hC.2.2.1⟩

private theorem mapSplitOption_totalBlocks_add_length {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) (countOf : γ → ℕ) :
    ∀ {xs : List γ} {bs' : List (Bag V₁ V₂)} {cs' : List (Collection V₁ V₂)},
      mapSplitOption f xs = some (bs', cs') →
      (∀ x ∈ xs, ∀ bs oc, f x = some (bs, oc) →
        oc.elim 0 Collection.totalBlocks + bs.length = countOf x) →
      (cs'.map Collection.totalBlocks).sum + bs'.length = (xs.map countOf).sum
  | [], _, _, h, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | x :: xs, _, _, h, hloc => by
    obtain ⟨bs, oc, restB, restC, hfx, hxs, rfl, rfl⟩ := mapSplitOption_cons_eq_some h
    have hrec := mapSplitOption_totalBlocks_add_length f countOf hxs
      fun y hy ↦ hloc y (.tail x hy)
    have hx := hloc x (.head _) bs oc hfx
    cases oc <;> simp only [Option.elim_none, zero_add, Option.elim_some, List.length_append,
      List.map_cons, List.sum_cons] at hx ⊢ <;> omega

private theorem mapSplitOption_eq_self_of_bags_nil {V₁ V₂ : Type*}
    (f : Collection V₁ V₂ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    ∀ {xs cs' : List (Collection V₁ V₂)},
      mapSplitOption f xs = some ([], cs') →
      (∀ x ∈ xs, ∀ oc, f x = some ([], oc) → oc = some x) → cs' = xs
  | [], _, h, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | x :: xs, _, h, hself => by
    obtain ⟨bs, oc, restB, restC, hfx, hxs, heqB, rfl⟩ := mapSplitOption_cons_eq_some h
    rcases List.append_eq_nil_iff.mp heqB.symm with ⟨rfl, rfl⟩
    obtain rfl := hself x (.head _) oc hfx
    rw [Option.elim_some,
      mapSplitOption_eq_self_of_bags_nil f hxs fun y hy ↦ hself y (.tail x hy)]

private theorem mapSplitOption_eq_nil_self_of_forall {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂)))
    (g : Collection V₁ V₂ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    ∀ {xs : List γ} {bs' : List (Bag V₁ V₂)} {cs' : List (Collection V₁ V₂)},
      mapSplitOption f xs = some (bs', cs') →
      (∀ x ∈ xs, ∀ bs C', f x = some (bs, some C') → g C' = some ([], some C')) →
      mapSplitOption g cs' = some ([], cs')
  | [], _, _, h, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; simp
  | x :: xs, _, _, h, hfix => by
    obtain ⟨bs, oc, restB, restC, hfx, hxs, _, rfl⟩ := mapSplitOption_cons_eq_some h
    have hrec := mapSplitOption_eq_nil_self_of_forall f g hxs fun y hy ↦ hfix y (.tail x hy)
    cases oc with
    | none => exact hrec
    | some C' => rw [Option.elim_some, mapSplitOption_cons, hfix x (.head _) bs C' hfx, hrec]; rfl

/-! ### 1. Label Slices and Deduction Rule 3 Bags (`article.tex:759–765`) -/

section LabelSlice

variable {V V₁ V₂ α α₁ α₂ : Type*} [DecidableEq α] [DecidableEq α₁] [DecidableEq α₂]

/-- The label slice $S(a) = \{u \in S : \overline{u} = a\}$ of nodes in `S` carrying label `a`. -/
def labelSlice (l : V → α) (S : Finset V) (a : α) : Finset V := S.filter fun u ↦ l u = a

theorem labelSlice_def (l : V → α) (S : Finset V) (a : α) :
    labelSlice l S a = S.filter fun u ↦ l u = a := by rw [labelSlice]

@[simp, grind =]
theorem mem_labelSlice_iff (l : V → α) {S : Finset V} {a : α} {u : V} :
    u ∈ labelSlice l S a ↔ u ∈ S ∧ l u = a := by rw [labelSlice_def, Finset.mem_filter]

theorem isMonoBlock_labelSlice (l : V → α) (S : Finset V) (a : α) :
    IsMonoBlock l (labelSlice l S a).card (labelSlice l S a) :=
  (isMonoBlock_def l _ _).mpr ⟨rfl, a, fun _ hu ↦ ((mem_labelSlice_iff l).mp hu).2⟩

theorem labelSlice_image_eq_of_mem_dom [DecidableEq V₂] {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {B : Bag V₁ V₂} {φ : V₁ → V₂} (hB : B.ConsistentWith φ) (hφ : Function.Injective φ)
    {f : α₁ → α₂} (hf : Set.InjOn f (Set.range l₁))
    (hfl : ∀ u ∈ B.left, f (l₁ u) = l₂ (φ u))
    {ψf : PartialBij α₁ α₂} (hψf : ψf.ExtendsBy f)
    {a : α₁} {b : α₂} (ha : a ∈ ψf.dom) (ha_range : a ∈ Set.range l₁)
    (hab : ψf.apply a ha = b) :
    (labelSlice l₁ B.left a).image φ = labelSlice l₂ B.right b := by
  have hfa : f a = b := (hψf.apply_eq ha).symm.trans hab
  ext v; simp only [Finset.mem_image, mem_labelSlice_iff]
  refine ⟨fun ⟨u, ⟨hu, hlu⟩, hv⟩ ↦ ?_, fun ⟨hv, hlv⟩ ↦ ?_⟩
  · subst hv; exact ⟨(Bag.consistentWith_def B φ).mp hB u hu, by rw [← hfl u hu, hlu, hfa]⟩
  · rcases Finset.mem_image.mp ((hB.image_eq hφ).symm ▸ hv) with ⟨u, hu, rfl⟩
    exact ⟨u, ⟨hu, hf ⟨u, rfl⟩ ha_range (by rw [hfl u hu, hlv, hfa])⟩, rfl⟩

theorem labelSlice_card_eq_of_mem_dom {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {B : Bag V₁ V₂} {φ : V₁ → V₂} (hB : B.ConsistentWith φ) (hφ : Function.Injective φ)
    {f : α₁ → α₂} (hf : Set.InjOn f (Set.range l₁))
    (hfl : ∀ u ∈ B.left, f (l₁ u) = l₂ (φ u))
    {ψf : PartialBij α₁ α₂} (hψf : ψf.ExtendsBy f)
    {a : α₁} {b : α₂} (ha : a ∈ ψf.dom) (ha_range : a ∈ Set.range l₁)
    (hab : ψf.apply a ha = b) :
    (labelSlice l₁ B.left a).card = (labelSlice l₂ B.right b).card := by
  classical
  rw [← labelSlice_image_eq_of_mem_dom hB hφ hf hfl hψf ha ha_range hab,
    Finset.card_image_of_injective _ hφ]

theorem not_consistent_of_labelSlice_card_ne {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {B : Bag V₁ V₂} {φ : V₁ → V₂} (hφ : Function.Injective φ)
    {f : α₁ → α₂} (hf : Set.InjOn f (Set.range l₁))
    {ψf : PartialBij α₁ α₂} {a : α₁} (ha : a ∈ ψf.dom) (ha_range : a ∈ Set.range l₁)
    (hne : (labelSlice l₁ B.left a).card ≠
      (labelSlice l₂ B.right (ψf.apply a ha)).card) :
    ¬(B.ConsistentWith φ ∧ (∀ u ∈ B.left, f (l₁ u) = l₂ (φ u)) ∧ ψf.ExtendsBy f) :=
  fun ⟨hB, hfl, hψf⟩ ↦ hne (labelSlice_card_eq_of_mem_dom hB hφ hf hfl hψf ha ha_range rfl)

/-- The bag `(S₁(a), S₂(ψ_f(a)))` formed by Deduction Rule 3 using guarded `ψf.apply a ha`. -/
def deductionRule3Bag (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (B : Bag V₁ V₂)
    (ψf : PartialBij α₁ α₂) (a : α₁) (ha : a ∈ ψf.dom)
    (hne : (labelSlice l₁ B.left a).Nonempty)
    (hcard : (labelSlice l₁ B.left a).card =
      (labelSlice l₂ B.right (ψf.apply a ha)).card) : Bag V₁ V₂ :=
  ⟨labelSlice l₁ B.left a, labelSlice l₂ B.right (ψf.apply a ha), hne, hcard⟩

@[simp, grind =]
theorem deductionRule3Bag_left (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (B : Bag V₁ V₂)
    (ψf : PartialBij α₁ α₂) (a : α₁) (ha : a ∈ ψf.dom)
    (hne : (labelSlice l₁ B.left a).Nonempty)
    (hcard : (labelSlice l₁ B.left a).card = (labelSlice l₂ B.right (ψf.apply a ha)).card) :
    (deductionRule3Bag l₁ l₂ B ψf a ha hne hcard).left = labelSlice l₁ B.left a := by
  rw [deductionRule3Bag]

@[simp, grind =]
theorem deductionRule3Bag_right (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (B : Bag V₁ V₂)
    (ψf : PartialBij α₁ α₂) (a : α₁) (ha : a ∈ ψf.dom)
    (hne : (labelSlice l₁ B.left a).Nonempty)
    (hcard : (labelSlice l₁ B.left a).card = (labelSlice l₂ B.right (ψf.apply a ha)).card) :
    (deductionRule3Bag l₁ l₂ B ψf a ha hne hcard).right =
      labelSlice l₂ B.right (ψf.apply a ha) := by rw [deductionRule3Bag]

theorem deductionRule3Bag_consistentWith {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {B : Bag V₁ V₂} {φ : V₁ → V₂} (hB : B.ConsistentWith φ)
    {f : α₁ → α₂} (hfl : ∀ u ∈ B.left, f (l₁ u) = l₂ (φ u))
    {ψf : PartialBij α₁ α₂} (hψf : ψf.ExtendsBy f)
    {a : α₁} (ha : a ∈ ψf.dom) (hne : (labelSlice l₁ B.left a).Nonempty)
    (hcard : (labelSlice l₁ B.left a).card = (labelSlice l₂ B.right (ψf.apply a ha)).card) :
    (deductionRule3Bag l₁ l₂ B ψf a ha hne hcard).ConsistentWith φ := by
  rw [Bag.consistentWith_def]; intro u hu
  rw [deductionRule3Bag_left, mem_labelSlice_iff] at hu
  rw [deductionRule3Bag_right, mem_labelSlice_iff]
  exact ⟨(Bag.consistentWith_def B φ).mp hB u hu.1, by rw [← hfl u hu.1, hu.2, hψf.apply_eq ha]⟩

end LabelSlice

section TreeLabelSlice

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

/-- Unmapped left label slice preservation under a consistent ciphering `φ`. -/
theorem labelSlice_unmapped_of_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {ψf : PartialBij α₁ α₂} {B : Bag V₁ V₂}
    (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet)
    (hB : B.ConsistentWith φ) {a : α₁} (ha_img : a ∈ B.left.image T₁.label)
    (ha_not : a ∉ ψf.dom) :
    φ.labelMap a ∈ B.right.image T₂.label ∧ φ.labelMap a ∉ ψf.img ∧
      (labelSlice T₁.label B.left a).image φ = labelSlice T₂.label B.right (φ.labelMap a) := by
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp ha_img
  refine ⟨Finset.mem_image.mpr ⟨φ u₀, (Bag.consistentWith_def B φ).mp hB u₀ hu₀,
    (φ.labelMap_label u₀).symm⟩, fun himg ↦ ?_, ?_⟩
  · obtain ⟨s, hs, hs_eq⟩ := (PartialBij.mem_img_iff_exists).mp himg
    have hseq : φ.labelMap s = φ.labelMap (T₁.label u₀) := by rw [← hL.apply_eq hdom hs, hs_eq]
    exact ha_not ((φ.injOn_labelMap_alphabet (hdom hs) (T₁.labelMemAlphabet u₀) hseq) ▸ hs)
  · ext v; simp only [Finset.mem_image, mem_labelSlice_iff]
    refine ⟨fun ⟨u, ⟨hu, hlu⟩, hv⟩ ↦ ?_, fun ⟨hv, hlv⟩ ↦ ?_⟩
    · subst hv; exact ⟨(Bag.consistentWith_def B φ).mp hB u hu, by rw [← φ.labelMap_label u, hlu]⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ((hB.image_eq (EquivLike.injective φ)).symm ▸ hv)
      rw [← φ.labelMap_label u] at hlv
      exact ⟨u, ⟨hu, φ.injOn_labelMap_alphabet
        (T₁.labelMemAlphabet u) (T₁.labelMemAlphabet u₀) hlv⟩, rfl⟩

/-- Converse unmapped-label witness for `b ∈ B.right.image T₂.label` with `b ∉ ψf.img`. -/
theorem exists_unmapped_label_of_mem_right_image
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {ψf : PartialBij α₁ α₂} {B : Bag V₁ V₂}
    (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet)
    (hB : B.ConsistentWith φ) {b : α₂} (hb_img : b ∈ B.right.image T₂.label)
    (hb_not : b ∉ ψf.img) :
    ∃ a ∈ B.left.image T₁.label, a ∉ ψf.dom ∧ φ.labelMap a = b := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb_img
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ((hB.image_eq (EquivLike.injective φ)).symm ▸ hv)
  refine ⟨T₁.label u, Finset.mem_image_of_mem T₁.label hu, fun ha ↦ hb_not ?_,
    φ.labelMap_label u⟩
  rw [← φ.labelMap_label u, ← hL.apply_eq hdom ha]; exact ψf.apply_mem_img ha

end TreeLabelSlice

/-! ### 2. Bag Label Filter (`article.tex:759–768`) -/

section ApplyLabelFilter

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

private noncomputable def labelFilterMappedBags (l₁ : V₁ → α₁) (l₂ : V₂ → α₂)
    (ψf : PartialBij α₁ α₂) (B : Bag V₁ V₂)
    (hdomCard : ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (labelSlice l₁ B.left a).card = (labelSlice l₂ B.right (ψf.apply a ha)).card) :
    List (Bag V₁ V₂) :=
  (B.left.image l₁ ∩ ψf.dom).attach.toList.map fun a ↦
    deductionRule3Bag l₁ l₂ B ψf a.1 (Finset.mem_inter.mp a.2).2
      (let ⟨u, hu, hlu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp a.2).1
       ⟨u, (mem_labelSlice_iff l₁).mpr ⟨hu, hlu⟩⟩)
      (hdomCard a.1 (Finset.mem_inter.mp a.2).2)

section LabelFilterCol
variable {U₁ U₂ : Type*} (remLeft : Finset (Finset U₁)) (remRight : Finset (Finset U₂))
  (hremCard : ∀ n ∈ remLeft.image Finset.card ∪ remRight.image Finset.card,
    (remLeft.filter (·.card = n)).card = (remRight.filter (·.card = n)).card)

private def labelFilterCol : Collection U₁ U₂ where
  support := remLeft.image Finset.card ∪ remRight.image Finset.card
  level n :=
    { left := remLeft.filter (·.card = n), right := remRight.filter (·.card = n)
      card_eq := by
        by_cases hn : n ∈ remLeft.image Finset.card ∪ remRight.image Finset.card
        · exact hremCard n hn
        · simp [Finset.filter_eq_empty_iff.mpr fun P hP heq ↦ hn (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨P, hP, heq⟩)), Finset.filter_eq_empty_iff.mpr fun Q hQ heq ↦
              hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q, hQ, heq⟩))]
      card_left_mem := fun _ hP ↦ (Finset.mem_filter.mp hP).2
      card_right_mem := fun _ hQ ↦ (Finset.mem_filter.mp hQ).2 }
  count_eq_zero_of_notMem n hn := by
    rw [CollectionLevel.count_def]; simp [Finset.filter_eq_empty_iff.mpr fun P hP heq ↦
      hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨P, hP, heq⟩))]

private theorem mem_labelFilterCol_leftBlocks [DecidableEq U₁] {P : Finset U₁} :
    P ∈ (labelFilterCol remLeft remRight hremCard).leftBlocks ↔ P ∈ remLeft := by
  rw [Collection.mem_leftBlocks_iff]
  exact ⟨fun ⟨_, _, hP⟩ ↦ (Finset.mem_filter.mp hP).1, fun hP ↦
    ⟨P.card, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP),
      Finset.mem_filter.mpr ⟨hP, rfl⟩⟩⟩

private theorem mem_labelFilterCol_rightBlocks [DecidableEq U₂] {Q : Finset U₂} :
    Q ∈ (labelFilterCol remLeft remRight hremCard).rightBlocks ↔ Q ∈ remRight := by
  rw [Collection.mem_rightBlocks_iff]
  exact ⟨fun ⟨_, _, hQ⟩ ↦ (Finset.mem_filter.mp hQ).1, fun hQ ↦
    ⟨Q.card, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ),
      Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩⟩
end LabelFilterCol

/-- Apply the label filter and Deduction Rule 3 (`rule:attr`) to a single bag `B`. -/
noncomputable def applyLabelFilterToBag (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (ψf : PartialBij α₁ α₂) (B : Bag V₁ V₂) :
    Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂)) :=
  if hdomCard : ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (labelSlice T₁.label B.left a).card =
        (labelSlice T₂.label B.right (ψf.apply a ha)).card then
    let mappedBags := labelFilterMappedBags T₁.label T₂.label ψf B hdomCard
    let remLeft :=
      ((B.left.image T₁.label).filter (· ∉ ψf.dom)).image (labelSlice T₁.label B.left)
    let remRight :=
      ((B.right.image T₂.label).filter (· ∉ ψf.img)).image (labelSlice T₂.label B.right)
    let remSizes := remLeft.image Finset.card ∪ remRight.image Finset.card
    if hremCard : ∀ n ∈ remSizes,
        (remLeft.filter (·.card = n)).card = (remRight.filter (·.card = n)).card then
      some (mappedBags, if remSizes.Nonempty then some (labelFilterCol remLeft remRight hremCard)
        else none)
    else none
  else none

/-- Consistency and non-failure of `applyLabelFilterToBag` for consistent `B` and `ψf`. -/
theorem applyLabelFilterToBag_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {ψf : PartialBij α₁ α₂} {B : Bag V₁ V₂}
    (hB : B.ConsistentWith φ) (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet) :
    ∃ bs oc, applyLabelFilterToBag T₁ T₂ ψf B = some (bs, oc) ∧
      (∀ B' ∈ bs, B'.ConsistentWith φ) ∧ (∀ C, oc = some C → C.ConsistentWith φ) := by
  have hdomCard : ∀ (a : α₁) (ha : a ∈ ψf.dom), (labelSlice T₁.label B.left a).card =
      (labelSlice T₂.label B.right (ψf.apply a ha)).card := fun a ha ↦
    let ⟨u, hu⟩ := (T₁.mem_alphabet_iff).mp (hdom ha)
    labelSlice_card_eq_of_mem_dom hB (EquivLike.injective φ) φ.injOn_labelMap_range
      (fun x _ ↦ φ.labelMap_label x) ((labelExtendsBy_iff_extendsBy_labelMap hdom).mp hL)
      ha ⟨u, hu⟩ rfl
  let remLeft :=
    ((B.left.image T₁.label).filter (· ∉ ψf.dom)).image (labelSlice T₁.label B.left)
  let remRight :=
    ((B.right.image T₂.label).filter (· ∉ ψf.img)).image (labelSlice T₂.label B.right)
  have himg_eq : ∀ n : ℕ,
      (remLeft.filter (·.card = n)).image (Finset.image φ) = remRight.filter (·.card = n) := by
    intro n; ext Q; simp only [Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨P, ⟨hP, rfl⟩, rfl⟩
      rcases Finset.mem_image.mp hP with ⟨a, ha, rfl⟩; rw [Finset.mem_filter] at ha
      have hun := labelSlice_unmapped_of_consistent hL hdom hB ha.1 ha.2
      exact ⟨Finset.mem_image.mpr ⟨φ.labelMap a, Finset.mem_filter.mpr ⟨hun.1, hun.2.1⟩,
        hun.2.2.symm⟩, Finset.card_image_of_injective _ (EquivLike.injective φ)⟩
    · rintro ⟨hQ, hcard⟩
      rcases Finset.mem_image.mp hQ with ⟨b, hb, rfl⟩; rw [Finset.mem_filter] at hb
      obtain ⟨a, ha_img, ha_not, hab⟩ :=
        exists_unmapped_label_of_mem_right_image hL hdom hB hb.1 hb.2
      have hun := labelSlice_unmapped_of_consistent hL hdom hB ha_img ha_not
      refine ⟨labelSlice T₁.label B.left a, ⟨Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha_img, ha_not⟩, rfl⟩, ?_⟩, by rw [hun.2.2, hab]⟩
      rw [← Finset.card_image_of_injective _ (EquivLike.injective φ), hun.2.2, hab, hcard]
  have hremCard : ∀ n ∈ remLeft.image Finset.card ∪ remRight.image Finset.card,
      (remLeft.filter (·.card = n)).card = (remRight.filter (·.card = n)).card := fun n _ ↦ by
    rw [← himg_eq n, Finset.card_image_of_injective _
      (Finset.image_injective (EquivLike.injective φ))]
  rw [applyLabelFilterToBag, dite_eq_left_of_eq_true (eq_true hdomCard),
    dite_eq_left_of_eq_true (eq_true hremCard)]
  refine ⟨_, _, rfl, fun B' hB' ↦ ?_, fun C hC ↦ ?_⟩
  · rcases List.mem_map.mp hB' with ⟨a, _, rfl⟩
    exact deductionRule3Bag_consistentWith hB (fun u _ ↦ φ.labelMap_label u)
      ((labelExtendsBy_iff_extendsBy_labelMap hdom).mp hL) (Finset.mem_inter.mp a.2).2 _ _
  · split_ifs at hC; cases hC
    rw [Collection.consistentWith_def]; intro n
    rw [CollectionLevel.consistentWith_def]; intro P hP
    change P ∈ remLeft.filter (·.card = n) at hP; change P.image φ ∈ remRight.filter (·.card = n)
    rw [← himg_eq n]; exact Finset.mem_image_of_mem (Finset.image φ) hP

/-- Structural decomposition of `applyLabelFilterToBag`: disjointness, `WellFormed`, and
exact partitioning of `B.left` and `B.right`. -/
theorem applyLabelFilterToBag_struct
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {B : Bag V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyLabelFilterToBag T₁ T₂ ψf B = some (bs, oc)) :
    bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
      bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
      (∀ B' ∈ bs, B'.left ⊆ B.left ∧ B'.right ⊆ B.right) ∧
      (∀ C, oc = some C → C.WellFormed T₁.label T₂.label ∧
        C.leftNodes ⊆ B.left ∧ C.rightNodes ⊆ B.right ∧
        ∀ B' ∈ bs, Disjoint B'.left C.leftNodes ∧ Disjoint B'.right C.rightNodes) ∧
      ((bs.map Bag.left).toFinset.biUnion id ∪ oc.elim ∅ Collection.leftNodes = B.left) ∧
      ((bs.map Bag.right).toFinset.biUnion id ∪ oc.elim ∅ Collection.rightNodes = B.right) := by
  have hdomCard : ∀ (a : α₁) (ha : a ∈ ψf.dom), (labelSlice T₁.label B.left a).card =
      (labelSlice T₂.label B.right (ψf.apply a ha)).card := by_contra fun hn ↦ by
    rw [applyLabelFilterToBag, dite_eq_right_of_eq_false (eq_false hn)] at h; cases h
  rw [applyLabelFilterToBag, dite_eq_left_of_eq_true (eq_true hdomCard)] at h; dsimp only at h
  set remLeft := ((B.left.image T₁.label).filter (· ∉ ψf.dom)).image (labelSlice T₁.label B.left)
  set remRight :=
    ((B.right.image T₂.label).filter (· ∉ ψf.img)).image (labelSlice T₂.label B.right)
  set remSizes := remLeft.image Finset.card ∪ remRight.image Finset.card
  have hremCard : ∀ n ∈ remSizes,
      (remLeft.filter (·.card = n)).card = (remRight.filter (·.card = n)).card :=
    by_contra fun hn ↦ by rw [dite_eq_right_of_eq_false (eq_false hn)] at h; cases h
  rw [dite_eq_left_of_eq_true (eq_true hremCard)] at h; cases h
  have hpwL : (labelFilterMappedBags T₁.label T₂.label ψf B hdomCard).Pairwise
      (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) :=
    pairwise_map_of_nodup _ _ (Finset.nodup_toList _) fun x _ y _ hxy ↦ by
      rw [deductionRule3Bag_left, deductionRule3Bag_left, Finset.disjoint_left]
      intro u hu₁ hu₂; rw [mem_labelSlice_iff] at hu₁ hu₂
      exact hxy (Subtype.ext (hu₁.2.symm.trans hu₂.2))
  have hpwR : (labelFilterMappedBags T₁.label T₂.label ψf B hdomCard).Pairwise
      (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) :=
    pairwise_map_of_nodup _ _ (Finset.nodup_toList _) fun x _ y _ hxy ↦ by
      rw [deductionRule3Bag_right, deductionRule3Bag_right, Finset.disjoint_left]
      intro v hv₁ hv₂; rw [mem_labelSlice_iff] at hv₁ hv₂
      exact hxy (Subtype.ext (ψf.eq_of_apply_eq
        (Finset.mem_inter.mp x.2).2 (Finset.mem_inter.mp y.2).2 (hv₁.2.symm.trans hv₂.2)))
  have hsubB : ∀ B' ∈ labelFilterMappedBags T₁.label T₂.label ψf B hdomCard,
      B'.left ⊆ B.left ∧ B'.right ⊆ B.right := fun B' hB' ↦ by
    rcases List.mem_map.mp hB' with ⟨_, _, rfl⟩
    rw [deductionRule3Bag_left, deductionRule3Bag_right]
    exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩
  have hremL {P} (hP : P ∈ remLeft) :
      ∃ a ∈ B.left.image T₁.label, a ∉ ψf.dom ∧ P = labelSlice T₁.label B.left a :=
    let ⟨a, ha, hp⟩ := Finset.mem_image.mp hP
    let ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha; ⟨a, ha₁, ha₂, hp.symm⟩
  have hremR {Q} (hQ : Q ∈ remRight) :
      ∃ b ∈ B.right.image T₂.label, b ∉ ψf.img ∧ Q = labelSlice T₂.label B.right b :=
    let ⟨b, hb, hq⟩ := Finset.mem_image.mp hQ
    let ⟨hb₁, hb₂⟩ := Finset.mem_filter.mp hb; ⟨b, hb₁, hb₂, hq.symm⟩
  have hC_prop : ∀ C,
      (if remSizes.Nonempty then some (labelFilterCol remLeft remRight hremCard) else none) =
        some C → C.WellFormed T₁.label T₂.label ∧ C.leftNodes ⊆ B.left ∧
        C.rightNodes ⊆ B.right ∧ ∀ B' ∈ labelFilterMappedBags T₁.label T₂.label ψf B hdomCard,
          Disjoint B'.left C.leftNodes ∧ Disjoint B'.right C.rightNodes := by
    intro C hC; split_ifs at hC with hrem; cases hC
    have hpos : ∀ n ∈ remSizes, 0 < n ∧ 0 < (remLeft.filter (·.card = n)).card := fun n hn ↦ by
      rcases Finset.mem_union.mp hn with hnL | hnR
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hnL
        obtain ⟨a, ha, _, rfl⟩ := hremL hP; obtain ⟨u, hu, hlu⟩ := Finset.mem_image.mp ha
        exact ⟨Finset.card_pos.mpr ⟨u, (mem_labelSlice_iff T₁.label).mpr ⟨hu, hlu⟩⟩,
          Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hP, rfl⟩⟩⟩
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hnR
        obtain ⟨b, hb, _, rfl⟩ := hremR hQ; obtain ⟨v, hv, hlv⟩ := Finset.mem_image.mp hb
        exact ⟨Finset.card_pos.mpr ⟨v, (mem_labelSlice_iff T₂.label).mpr ⟨hv, hlv⟩⟩,
          (hremCard _ hn).symm ▸ Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩⟩
    refine ⟨?_, fun u hu ↦ ?_, fun v hv ↦ ?_, fun B' hB' ↦ ⟨?_, ?_⟩⟩
    · rw [Collection.wellFormed_def, Collection.wellLabeled_def]
      simp only [CollectionLevel.wellLabeled_def, Collection.count_def, CollectionLevel.count_def]
      refine ⟨hrem, hpos, fun n ↦ ⟨fun P hP ↦ let ⟨a, _, _, he⟩ := hremL (Finset.mem_filter.mp
          hP).1; ⟨a, fun _ hu ↦ by rw [he, mem_labelSlice_iff] at hu; exact hu.2⟩,
        fun Q hQ ↦ let ⟨b, _, _, he⟩ := hremR (Finset.mem_filter.mp hQ).1
          ⟨b, fun _ hv ↦ by rw [he, mem_labelSlice_iff] at hv; exact hv.2⟩⟩,
        fun P₁ hP₁ P₂ hP₂ hne ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_⟩
      · obtain ⟨_, _, _, rfl⟩ :=
        hremL ((mem_labelFilterCol_leftBlocks _ _ _).mp (Finset.mem_coe.mp hP₁))
        obtain ⟨_, _, _, rfl⟩ :=
          hremL ((mem_labelFilterCol_leftBlocks _ _ _).mp (Finset.mem_coe.mp hP₂))
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
        rw [mem_labelSlice_iff] at hu₁ hu₂; rw [← hu₁.2, ← hu₂.2]
      · obtain ⟨_, _, _, rfl⟩ :=
        hremR ((mem_labelFilterCol_rightBlocks _ _ _).mp (Finset.mem_coe.mp hQ₁))
        obtain ⟨_, _, _, rfl⟩ :=
          hremR ((mem_labelFilterCol_rightBlocks _ _ _).mp (Finset.mem_coe.mp hQ₂))
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
        rw [mem_labelSlice_iff] at hv₁ hv₂; rw [← hv₁.2, ← hv₂.2]
    · obtain ⟨P, hP, huP⟩ := (Collection.mem_leftNodes_iff _).mp hu
      obtain ⟨_, _, _, rfl⟩ := hremL ((mem_labelFilterCol_leftBlocks _ _ _).mp hP)
      exact ((mem_labelSlice_iff T₁.label).mp huP).1
    · obtain ⟨Q, hQ, hvQ⟩ := (Collection.mem_rightNodes_iff _).mp hv
      obtain ⟨_, _, _, rfl⟩ := hremR ((mem_labelFilterCol_rightBlocks _ _ _).mp hQ)
      exact ((mem_labelSlice_iff T₂.label).mp hvQ).1
    · rcases List.mem_map.mp hB' with ⟨a, _, rfl⟩
      rw [deductionRule3Bag_left, Finset.disjoint_left]; intro u hu huC
      obtain ⟨P, hP, huP⟩ := (Collection.mem_leftNodes_iff _).mp huC
      obtain ⟨_, _, ha', rfl⟩ := hremL ((mem_labelFilterCol_leftBlocks _ _ _).mp hP)
      rw [mem_labelSlice_iff] at hu huP
      exact ha' (huP.2.symm.trans hu.2 ▸ (Finset.mem_inter.mp a.2).2)
    · rcases List.mem_map.mp hB' with ⟨a, _, rfl⟩
      rw [deductionRule3Bag_right, Finset.disjoint_left]; intro v hv hvC
      obtain ⟨Q, hQ, hvQ⟩ := (Collection.mem_rightNodes_iff _).mp hvC
      obtain ⟨_, _, hb', rfl⟩ := hremR ((mem_labelFilterCol_rightBlocks _ _ _).mp hQ)
      rw [mem_labelSlice_iff] at hv hvQ
      exact hb' (hvQ.2.symm.trans hv.2 ▸ ψf.apply_mem_img (Finset.mem_inter.mp a.2).2)
  refine ⟨hpwL, hpwR, hsubB, hC_prop,
    biUnion_bag_union_col_eq Bag.left Collection.leftNodes (fun B' hB' ↦ (hsubB B' hB').1)
      (fun C hC ↦ (hC_prop C hC).2.1) fun u hu ↦ ?_,
    biUnion_bag_union_col_eq Bag.right Collection.rightNodes (fun B' hB' ↦ (hsubB B' hB').2)
      (fun C hC ↦ (hC_prop C hC).2.2.1) fun v hv ↦ ?_⟩
  · by_cases ha : T₁.label u ∈ ψf.dom
    · exact Or.inl ⟨_, List.mem_map.mpr ⟨⟨T₁.label u, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ hu, ha⟩⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩,
        by rw [deductionRule3Bag_left, mem_labelSlice_iff]; exact ⟨hu, rfl⟩⟩
    · have hL : labelSlice T₁.label B.left (T₁.label u) ∈ remLeft :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, ha⟩)
      exact Or.inr ⟨labelFilterCol remLeft remRight hremCard, ite_eq_left_iff.mpr fun hn ↦
        absurd ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hL)⟩ hn,
        (Collection.mem_leftNodes_iff _).mpr ⟨_, (mem_labelFilterCol_leftBlocks _ _ _).mpr hL,
          (mem_labelSlice_iff T₁.label).mpr ⟨hu, rfl⟩⟩⟩
  · by_cases hb : T₂.label v ∈ ψf.img
    · obtain ⟨a, ha, hab⟩ := (PartialBij.mem_img_iff_exists).mp hb
      obtain ⟨u, hu⟩ := Finset.card_pos.mp ((hdomCard a ha).symm ▸
        Finset.card_pos.mpr ⟨v, (mem_labelSlice_iff T₂.label).mpr ⟨hv, hab.symm⟩⟩)
      rw [mem_labelSlice_iff] at hu
      exact Or.inl ⟨_, List.mem_map.mpr ⟨⟨a, Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨u, hu.1, hu.2⟩, ha⟩⟩,
        Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩,
        by rw [deductionRule3Bag_right, mem_labelSlice_iff]; exact ⟨hv, hab.symm⟩⟩
    · have hR : labelSlice T₂.label B.right (T₂.label v) ∈ remRight :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hb⟩)
      exact Or.inr ⟨labelFilterCol remLeft remRight hremCard, ite_eq_left_iff.mpr fun hn ↦
        absurd ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hR)⟩ hn,
        (Collection.mem_rightNodes_iff _).mpr ⟨_, (mem_labelFilterCol_rightBlocks _ _ _).mpr hR,
          (mem_labelSlice_iff T₂.label).mpr ⟨hv, rfl⟩⟩⟩

private theorem applyLabelFilterToBag_eq_some_elim
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {B : Bag V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyLabelFilterToBag T₁ T₂ ψf B = some (bs, oc)) :
    let remLeft :=
      ((B.left.image T₁.label).filter (· ∉ ψf.dom)).image (labelSlice T₁.label B.left)
    let remRight :=
      ((B.right.image T₂.label).filter (· ∉ ψf.img)).image (labelSlice T₂.label B.right)
    let remSizes := remLeft.image Finset.card ∪ remRight.image Finset.card
    ∃ (hdomCard : ∀ (a : α₁) (ha : a ∈ ψf.dom),
        (labelSlice T₁.label B.left a).card =
          (labelSlice T₂.label B.right (ψf.apply a ha)).card)
      (hremCard : ∀ n ∈ remSizes,
        (remLeft.filter (·.card = n)).card = (remRight.filter (·.card = n)).card),
      bs = labelFilterMappedBags T₁.label T₂.label ψf B hdomCard ∧
      oc = if remSizes.Nonempty then some (labelFilterCol remLeft remRight hremCard) else none := by
  have hdomCard : ∀ (a : α₁) (ha : a ∈ ψf.dom), (labelSlice T₁.label B.left a).card =
      (labelSlice T₂.label B.right (ψf.apply a ha)).card := by_contra fun hn ↦ by
    rw [applyLabelFilterToBag, dite_eq_right_of_eq_false (eq_false hn)] at h; cases h
  rw [applyLabelFilterToBag, dite_eq_left_of_eq_true (eq_true hdomCard)] at h; dsimp only at h
  set remLeft := ((B.left.image T₁.label).filter (· ∉ ψf.dom)).image (labelSlice T₁.label B.left)
  set remRight :=
    ((B.right.image T₂.label).filter (· ∉ ψf.img)).image (labelSlice T₂.label B.right)
  set remSizes := remLeft.image Finset.card ∪ remRight.image Finset.card
  have hremCard : ∀ n ∈ remSizes,
      (remLeft.filter (·.card = n)).card = (remRight.filter (·.card = n)).card :=
    by_contra fun hn ↦ by rw [dite_eq_right_of_eq_false (eq_false hn)] at h; cases h
  rw [dite_eq_left_of_eq_true (eq_true hremCard)] at h; cases h
  exact ⟨hdomCard, hremCard, rfl, rfl⟩

/-- `applyLabelFilterToBag` returns `none` iff either a mapped label has unequal left and right
slice cardinalities or some slice cardinality occurs with different multiplicities among unmapped
left and right labels. -/
theorem applyLabelFilterToBag_eq_none_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {B : Bag V₁ V₂} :
    applyLabelFilterToBag T₁ T₂ ψf B = none ↔
      (∃ (a : α₁) (ha : a ∈ ψf.dom),
        (labelSlice T₁.label B.left a).card ≠
          (labelSlice T₂.label B.right (ψf.apply a ha)).card) ∨
      (∃ n : ℕ,
        ((((B.left.image T₁.label).filter (· ∉ ψf.dom)).image
            (labelSlice T₁.label B.left)).filter (·.card = n)).card ≠
        ((((B.right.image T₂.label).filter (· ∉ ψf.img)).image
            (labelSlice T₂.label B.right)).filter (·.card = n)).card) := by
  set remLeft := ((B.left.image T₁.label).filter (· ∉ ψf.dom)).image (labelSlice T₁.label B.left)
  set remRight :=
    ((B.right.image T₂.label).filter (· ∉ ψf.img)).image (labelSlice T₂.label B.right)
  set remSizes := remLeft.image Finset.card ∪ remRight.image Finset.card
  rw [applyLabelFilterToBag]
  by_cases hdomCard : ∀ (a : α₁) (ha : a ∈ ψf.dom), (labelSlice T₁.label B.left a).card =
      (labelSlice T₂.label B.right (ψf.apply a ha)).card
  · rw [dite_eq_left_of_eq_true (eq_true hdomCard)]; dsimp only
    by_cases hremCard : ∀ n ∈ remSizes,
        (remLeft.filter (·.card = n)).card = (remRight.filter (·.card = n)).card
    · rw [dite_eq_left_of_eq_true (eq_true hremCard)]
      refine ⟨fun h ↦ (Option.some_ne_none _ h).elim, fun h ↦ False.elim ?_⟩
      rcases h with ⟨a, ha, hne⟩ | ⟨n, hne⟩
      · exact hne (hdomCard a ha)
      · by_cases hn : n ∈ remSizes
        · exact hne (hremCard n hn)
        · have hL : remLeft.filter (·.card = n) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun P hP heq ↦
              hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨P, hP, heq⟩))
          have hR : remRight.filter (·.card = n) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun Q hQ heq ↦
              hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q, hQ, heq⟩))
          exact hne (by rw [hL, hR, Finset.card_empty, Finset.card_empty])
    · rw [dite_eq_right_of_eq_false (eq_false hremCard)]
      refine ⟨fun _ ↦ Or.inr ?_, fun _ ↦ rfl⟩
      push Not at hremCard
      rcases hremCard with ⟨n, _, hne⟩
      exact ⟨n, hne⟩
  · rw [dite_eq_right_of_eq_false (eq_false hdomCard)]
    refine ⟨fun _ ↦ Or.inl ?_, fun _ ↦ rfl⟩
    push Not at hdomCard
    exact hdomCard

/-- Exact characterization of the output bags `bs` produced by `applyLabelFilterToBag`. -/
theorem applyLabelFilterToBag_mem_bags_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {B : Bag V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyLabelFilterToBag T₁ T₂ ψf B = some (bs, oc)) :
    bs.Nodup ∧ ∀ B' : Bag V₁ V₂, B' ∈ bs ↔
      ∃ (a : α₁) (ha : a ∈ ψf.dom), a ∈ B.left.image T₁.label ∧
        B'.left = labelSlice T₁.label B.left a ∧
        B'.right = labelSlice T₂.label B.right (ψf.apply a ha) := by
  have hnd : bs.Nodup :=
    nodup_of_pairwise_irrefl
      (fun B' _ hd ↦ B'.nonempty_left.ne_empty (Finset.bot_eq_empty ▸ disjoint_self.mp hd))
      (applyLabelFilterToBag_struct h).1
  obtain ⟨hdomCard, _, rfl, _⟩ := applyLabelFilterToBag_eq_some_elim h
  refine ⟨hnd, fun B' ↦ ⟨fun hB' ↦ ?_, fun ⟨a, ha, ha_img, hL, hR⟩ ↦ ?_⟩⟩
  · rcases List.mem_map.mp hB' with ⟨a, _, rfl⟩
    exact ⟨a.1, (Finset.mem_inter.mp a.2).2, (Finset.mem_inter.mp a.2).1,
      deductionRule3Bag_left .., deductionRule3Bag_right ..⟩
  · refine List.mem_map.mpr ⟨⟨a, Finset.mem_inter.mpr ⟨ha_img, ha⟩⟩,
      Finset.mem_toList.mpr (Finset.mem_attach _ _), Bag.ext ?_ ?_⟩
    · rw [deductionRule3Bag_left, hL]
    · rw [deductionRule3Bag_right, hR]

/-- Characterization of when `applyLabelFilterToBag` emits no remainder collection. -/
theorem applyLabelFilterToBag_col_none_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {B : Bag V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyLabelFilterToBag T₁ T₂ ψf B = some (bs, oc)) :
    oc = none ↔
      (B.left.image T₁.label).filter (· ∉ ψf.dom) = ∅ ∧
      (B.right.image T₂.label).filter (· ∉ ψf.img) = ∅ := by
  obtain ⟨_, _, _, rfl⟩ := applyLabelFilterToBag_eq_some_elim h
  split_ifs with hrem
  · simp only [false_iff]
    intro ⟨hL, hR⟩
    exact hrem.ne_empty (by simp [hL, hR])
  · simp only [true_iff]
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hrem
    rw [Finset.union_eq_empty, Finset.image_eq_empty, Finset.image_eq_empty,
      Finset.image_eq_empty, Finset.image_eq_empty] at hempty
    exact hempty

/-- Exact level-wise characterization of the remainder collection emitted by
`applyLabelFilterToBag`. -/
theorem applyLabelFilterToBag_col_some_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {B : Bag V₁ V₂} {bs : List (Bag V₁ V₂)} {C : Collection V₁ V₂}
    (h : applyLabelFilterToBag T₁ T₂ ψf B = some (bs, some C)) :
    (∀ n P, P ∈ (C.level n).left ↔
      P.card = n ∧ ∃ a ∈ B.left.image T₁.label, a ∉ ψf.dom ∧
        labelSlice T₁.label B.left a = P) ∧
    (∀ n Q, Q ∈ (C.level n).right ↔
      Q.card = n ∧ ∃ b ∈ B.right.image T₂.label, b ∉ ψf.img ∧
        labelSlice T₂.label B.right b = Q) := by
  obtain ⟨_, _, _, hoc⟩ := applyLabelFilterToBag_eq_some_elim h
  split_ifs at hoc
  cases hoc
  refine ⟨fun n P ↦ ?_, fun n Q ↦ ?_⟩
  · simp only [labelFilterCol, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨a, ⟨ha, ha_not⟩, hP⟩, hcard⟩ ↦ ⟨hcard, a, ha, ha_not, hP⟩,
      fun ⟨hcard, a, ha, ha_not, hP⟩ ↦ ⟨⟨a, ⟨ha, ha_not⟩, hP⟩, hcard⟩⟩
  · simp only [labelFilterCol, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨b, ⟨hb, hb_not⟩, hQ⟩, hcard⟩ ↦ ⟨hcard, b, hb, hb_not, hQ⟩,
      fun ⟨hcard, b, hb, hb_not, hQ⟩ ↦ ⟨⟨b, ⟨hb, hb_not⟩, hQ⟩, hcard⟩⟩

/-- Apply the label filter across all active bags of `st`. -/
noncomputable def applyLabelFilter (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  match mapSplitOption (applyLabelFilterToBag T₁ T₂ st.labelBij) st.bags with
  | none => none
  | some (bs', cs') => some ⟨st.nodeBij, st.labelBij, bs', cs' ++ st.collections⟩

/-- Definitional unfolding of `applyLabelFilter`. -/
theorem applyLabelFilter_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyLabelFilter T₁ T₂ st =
      match mapSplitOption (applyLabelFilterToBag T₁ T₂ st.labelBij) st.bags with
      | none => none
      | some (bs', cs') => some ⟨st.nodeBij, st.labelBij, bs', cs' ++ st.collections⟩ := by
  rw [applyLabelFilter]; rfl

/-- Exact characterization of `applyLabelFilter T₁ T₂ st = some st'`. -/
theorem applyLabelFilter_eq_some_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} :
    applyLabelFilter T₁ T₂ st = some st' ↔
      ∃ bs' cs', mapSplitOption (applyLabelFilterToBag T₁ T₂ st.labelBij) st.bags =
        some (bs', cs') ∧ st' = ⟨st.nodeBij, st.labelBij, bs', cs' ++ st.collections⟩ := by
  rw [applyLabelFilter]
  rcases mapSplitOption (applyLabelFilterToBag T₁ T₂ st.labelBij) st.bags with _ | ⟨bs', cs'⟩ <;>
    simp [Option.some.injEq, eq_comm]

/-- `applyLabelFilter` fails iff `applyLabelFilterToBag` fails on some active bag of `st`. -/
theorem applyLabelFilter_eq_none_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} :
    applyLabelFilter T₁ T₂ st = none ↔
      ∃ B ∈ st.bags, applyLabelFilterToBag T₁ T₂ st.labelBij B = none := by
  rw [applyLabelFilter_def, ← mapSplitOption_eq_none_iff]
  rcases mapSplitOption (applyLabelFilterToBag T₁ T₂ st.labelBij) st.bags with _ | ⟨bs', cs'⟩ <;>
    simp

theorem applyLabelFilter_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyLabelFilter T₁ T₂ st = some st') :
    st'.nodeBij = st.nodeBij := by obtain ⟨_, _, _, rfl⟩ := applyLabelFilter_eq_some_iff.mp h; rfl

theorem applyLabelFilter_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyLabelFilter T₁ T₂ st = some st') :
    st'.labelBij = st.labelBij := by obtain ⟨_, _, _, rfl⟩ := applyLabelFilter_eq_some_iff.mp h; rfl

/-- `applyLabelFilter` preserves `AlgoExecInv`. -/
theorem applyLabelFilter_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hE : AlgoExecInv T₁ T₂ st)
    (h : applyLabelFilter T₁ T₂ st = some st') : AlgoExecInv T₁ T₂ st' :=
  algoExecInv_of_nodeBij_labelBij_eq hE (applyLabelFilter_nodeBij h) (applyLabelFilter_labelBij h)

/-- `applyLabelFilter` preserves `AlgoStructInv`. -/
theorem applyLabelFilter_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyLabelFilter T₁ T₂ st = some st') : AlgoStructInv T₁ T₂ st' := by
  obtain ⟨bs', cs', hm, rfl⟩ := applyLabelFilter_eq_some_iff.mp h
  obtain ⟨hpwL, hpwR, hwfC', hcpwL', hcpwR', hdisjBC', hBsub, hCsub, hmapL, hmapR⟩ :=
    mapSplitOption_struct_props T₁.label T₂.label _ Bag.left Bag.right hm
      hS.bags_pairwise_left hS.bags_pairwise_right
      fun _ _ _ _ hfx ↦ applyLabelFilterToBag_struct hfx
  rw [algoStructInv_def]
  refine ⟨hS.labelBij_dom_subset, hS.labelBij_img_subset, hpwL, hpwR,
    fun C hC ↦ (List.mem_append.mp hC).elim (hwfC' C) hS.collections_wellFormed,
    List.pairwise_append.mpr ⟨hcpwL', hS.collections_pairwise_left, fun C₁ hC₁ C₂ hC₂ ↦
      let ⟨B, hB, hsub⟩ := hCsub C₁ hC₁; (hS.disjoint_bag_collection hB hC₂).1.mono_left hsub.1⟩,
    List.pairwise_append.mpr ⟨hcpwR', hS.collections_pairwise_right, fun C₁ hC₁ C₂ hC₂ ↦
      let ⟨B, hB, hsub⟩ := hCsub C₁ hC₁; (hS.disjoint_bag_collection hB hC₂).2.mono_left hsub.2⟩,
    fun B' hB' C hC ↦ (List.mem_append.mp hC).elim (hdisjBC' B' hB' C) fun hC' ↦
      let ⟨B, hB, hsub⟩ := hBsub B' hB'; let hd := hS.disjoint_bag_collection hB hC'
      ⟨hd.1.mono_left hsub.1, hd.2.mono_left hsub.2⟩,
    ?_, ?_⟩
  · rw [AlgoState.leftBlocks_biUnion_eq, foldr_union_append, ← Finset.union_assoc, hmapL,
      foldr_union_eq_biUnion, ← AlgoState.leftBlocks_biUnion_eq]; exact hS.leftBlocks_biUnion
  · rw [AlgoState.rightBlocks_biUnion_eq, foldr_union_append, ← Finset.union_assoc, hmapR,
      foldr_union_eq_biUnion, ← AlgoState.rightBlocks_biUnion_eq]; exact hS.rightBlocks_biUnion

/-- `applyLabelFilter` preserves `AlgoUniversalConsistent`. -/
theorem applyLabelFilter_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hU : AlgoUniversalConsistent T₁ T₂ st)
    (h : applyLabelFilter T₁ T₂ st = some st') : AlgoUniversalConsistent T₁ T₂ st' := by
  rw [algoUniversalConsistent_def]; refine ⟨applyLabelFilter_structInv hU.structInv h, ?_⟩
  obtain ⟨bs', cs', hm, rfl⟩ := applyLabelFilter_eq_some_iff.mp h
  obtain ⟨_, hmemB, hmemC⟩ := mapSplitOption_mem_iff _ hm
  intro φ; have hcons := hU.consistent φ; rw [algoConsistent_def]
  have hstep {B} (hB : B ∈ st.bags) := applyLabelFilterToBag_consistent
    (hcons.bags_consistentWith hB) hcons.labelExtendsBy hU.structInv.labelBij_dom_subset
  refine ⟨hcons.nodeBij_extendsBy, hcons.labelExtendsBy, fun B' hB' ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨B, hB, _, _, hfx, hB'mem⟩ := (hmemB B').mp hB'
    obtain ⟨_, _, hfx₀, hconsB, _⟩ := hstep hB
    rcases Prod.mk.injEq .. |>.mp (Option.some.inj (hfx.symm.trans hfx₀)) with ⟨rfl, _⟩
    exact hconsB B' hB'mem
  · rcases List.mem_append.mp hC with hC' | hC'
    · obtain ⟨B, hB, _, hfx⟩ := (hmemC C).mp hC'
      obtain ⟨_, _, hfx₀, _, hconsC⟩ := hstep hB
      rcases Prod.mk.injEq .. |>.mp (Option.some.inj (hfx.symm.trans hfx₀)) with ⟨_, rfl⟩
      exact hconsC C rfl
    · exact hcons.collections_consistentWith hC'

/-- Refutation soundness for `applyLabelFilter`. -/
theorem not_cipherIso_of_applyLabelFilter_eq_none
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hnone : applyLabelFilter T₁ T₂ st = none) : ¬CipherIso T₁ T₂ := by
  refine hU.not_cipherIso_of_not_consistent fun φ hC ↦ ?_
  rw [applyLabelFilter] at hnone
  rcases hm : mapSplitOption (applyLabelFilterToBag T₁ T₂ st.labelBij) st.bags with _ | p <;>
    simp [hm] at hnone
  obtain ⟨B, hB, hBnone⟩ := (mapSplitOption_eq_none_iff _ st.bags).mp hm
  obtain ⟨_, _, hsome, _, _⟩ := applyLabelFilterToBag_consistent
    (hC.bags_consistentWith hB) hC.labelExtendsBy hU.structInv.labelBij_dom_subset
  simp [hsome] at hBnone

end ApplyLabelFilter


end Papers.arxiv_2105_05685
