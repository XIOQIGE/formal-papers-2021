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

public import Papers.arxiv_2105_05685.LabelFilter
import Mathlib.Tactic

/-!
# Deduction Rule 3 on Collections

Formalizes Deduction Rule 3 on collections (`leftMonoBlock`, `rightMonoBlock`,
`applyRule3ToCollection`, `applyRule3Filter`) and its structural, consistency, refutation, and
idempotence properties from Section 3.4 (`ss:preprocessing`, `rule:attr`, `rule:collection`,
`article.tex:759–768`) of Florian Ingels and Romain Azaïs, *"Isomorphic unordered labeled trees up
to substitution ciphering"* (`arXiv:2105.05685v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.leftMonoBlock`, `Papers.arxiv_2105_05685.rightMonoBlock`
- `Papers.arxiv_2105_05685.rule3ExtLeft`, `Papers.arxiv_2105_05685.rule3ExtRight`,
  `Papers.arxiv_2105_05685.rule3RemSupport`, `Papers.arxiv_2105_05685.rule3Pairs`,
  `Papers.arxiv_2105_05685.rule3MkBag`, `Papers.arxiv_2105_05685.rule3RemCollection`
- `Papers.arxiv_2105_05685.applyRule3ToCollection` (with `_def`, `_eq_some_iff`, `_eq_none_iff`,
  `_mem_bags_iff`, `_col_none_iff`, `_col_some_eq`, `_col_some_iff`, and concrete step lemmas)
- `Papers.arxiv_2105_05685.applyRule3Filter` (with `_def`, `_eq_some_iff`, `_eq_none_iff`,
  `_collections_nil`, `_collections_cons`, `_bags`, `_collections`, invariants, and idempotence)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. Private Helpers -/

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
    have hrec := mapSplitOption_totalBlocks_add_length f countOf hxs fun y hy ↦ hloc y (.tail x hy)
    have hx := hloc x (.head _) bs oc hfx
    cases oc <;> simp only [Option.elim_none, zero_add, Option.elim_some, List.length_append,
      List.map_cons, List.sum_cons] at hx ⊢ <;> omega

private theorem mapSplitOption_eq_self_of_bags_nil {V₁ V₂ : Type*}
    (f : Collection V₁ V₂ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    ∀ {xs cs' : List (Collection V₁ V₂)}, mapSplitOption f xs = some ([], cs') →
      (∀ x ∈ xs, ∀ oc, f x = some ([], oc) → oc = some x) → cs' = xs
  | [], _, h, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | x :: xs, _, h, hself => by
    obtain ⟨bs, oc, restB, restC, hfx, hxs, heqB, rfl⟩ := mapSplitOption_cons_eq_some h
    rcases List.append_eq_nil_iff.mp heqB.symm with ⟨rfl, rfl⟩
    obtain rfl := hself x (.head _) oc hfx
    rw [Option.elim_some, mapSplitOption_eq_self_of_bags_nil f hxs fun y hy ↦ hself y (.tail x hy)]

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
    cases oc <;> [exact hrec; (rw [Option.elim_some, mapSplitOption_cons,
      hfix x (.head _) bs _ hfx, hrec]; rfl)]

private noncomputable def singletonElem {α : Type*} {s : Finset α} (h : s.card = 1) : α :=
  Classical.choose (Finset.card_eq_one.mp h)
private theorem singletonElem_eq {α : Type*} {s : Finset α} (h : s.card = 1) :
    s = {singletonElem h} := Classical.choose_spec (Finset.card_eq_one.mp h)
private theorem singletonElem_mem {α : Type*} {s : Finset α} (h : s.card = 1) :
    singletonElem h ∈ s :=
  Eq.mpr (congrArg (singletonElem h ∈ ·) (singletonElem_eq h)) (Finset.mem_singleton_self _)
private theorem eq_singletonElem_of_mem {α : Type*} {s : Finset α} (h : s.card = 1)
    {x : α} (hx : x ∈ s) : x = singletonElem h :=
  Finset.mem_singleton.mp ((singletonElem_eq h) ▸ hx)
private theorem list_eq_singleton_of_nodup {α : Type*} {l : List α} {x : α}
    (hnd : l.Nodup) (hmem : ∀ y, y ∈ l ↔ y = x) : l = [x] := by
  rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
  · exact False.elim ((List.mem_nil_iff x).mp ((hmem x).mpr rfl))
  · simp [(hmem a).mp List.mem_cons_self]
  · exact False.elim ((List.nodup_cons.mp hnd).1 (((hmem b).mp (List.mem_cons_of_mem a
      List.mem_cons_self)).trans ((hmem a).mp List.mem_cons_self).symm ▸ List.mem_cons_self))
private theorem mapSplitOption_eq_self_of_forall {V₁ V₂ : Type*}
    (f : Collection V₁ V₂ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    ∀ {xs : List (Collection V₁ V₂)}, (∀ C ∈ xs, f C = some ([], some C)) →
      mapSplitOption f xs = some ([], xs)
  | [], _ => by rw [mapSplitOption_nil]
  | C :: cs, h => by rw [mapSplitOption_cons, h C (.head _), mapSplitOption_eq_self_of_forall f
      fun C' hC' ↦ h C' (.tail C hC')]; rfl

/-! ### 1. Deduction Rule 3 on Collections (`article.tex:763, 768`) -/

section Rule3Collection

section MonoBlock
variable {V₁ V₂ α₁ α₂ : Type*}

/-- Monochromatic left blocks in level `n` of `C` whose nodes all carry label `a`. -/
def leftMonoBlock [DecidableEq α₁] (l₁ : V₁ → α₁) (C : Collection V₁ V₂) (n : ℕ) (a : α₁) :
    Finset (Finset V₁) := (C.level n).left.filter fun P ↦ P.Nonempty ∧ ∀ u ∈ P, l₁ u = a
theorem leftMonoBlock_def [DecidableEq α₁] (l₁ : V₁ → α₁) (C : Collection V₁ V₂)
    (n : ℕ) (a : α₁) : leftMonoBlock l₁ C n a =
      (C.level n).left.filter fun P ↦ P.Nonempty ∧ ∀ u ∈ P, l₁ u = a := by rw [leftMonoBlock]
@[simp, grind =]
theorem mem_leftMonoBlock_iff [DecidableEq α₁] (l₁ : V₁ → α₁) {C : Collection V₁ V₂}
    {n : ℕ} {a : α₁} {P : Finset V₁} :
    P ∈ leftMonoBlock l₁ C n a ↔ P ∈ (C.level n).left ∧ P.Nonempty ∧ ∀ u ∈ P, l₁ u = a := by
  rw [leftMonoBlock_def, Finset.mem_filter]

/-- Monochromatic right blocks in level `n` of `C` whose nodes all carry label `b`. -/
def rightMonoBlock [DecidableEq α₂] (l₂ : V₂ → α₂) (C : Collection V₁ V₂) (n : ℕ) (b : α₂) :
    Finset (Finset V₂) := (C.level n).right.filter fun Q ↦ Q.Nonempty ∧ ∀ v ∈ Q, l₂ v = b
theorem rightMonoBlock_def [DecidableEq α₂] (l₂ : V₂ → α₂) (C : Collection V₁ V₂)
    (n : ℕ) (b : α₂) : rightMonoBlock l₂ C n b =
      (C.level n).right.filter fun Q ↦ Q.Nonempty ∧ ∀ v ∈ Q, l₂ v = b := by rw [rightMonoBlock]
@[simp, grind =]
theorem mem_rightMonoBlock_iff [DecidableEq α₂] (l₂ : V₂ → α₂) {C : Collection V₁ V₂}
    {n : ℕ} {b : α₂} {Q : Finset V₂} :
    Q ∈ rightMonoBlock l₂ C n b ↔ Q ∈ (C.level n).right ∧ Q.Nonempty ∧ ∀ v ∈ Q, l₂ v = b := by
  rw [rightMonoBlock_def, Finset.mem_filter]

theorem leftMonoBlock_disjoint_of_ne [DecidableEq α₁] (l₁ : V₁ → α₁) (C : Collection V₁ V₂)
    (n : ℕ) {a₁ a₂ : α₁} (hne : a₁ ≠ a₂) :
    Disjoint (leftMonoBlock l₁ C n a₁) (leftMonoBlock l₁ C n a₂) := by
  rw [Finset.disjoint_left]; intro P h₁ h₂; rw [mem_leftMonoBlock_iff] at h₁ h₂
  obtain ⟨u, hu⟩ := h₁.2.1; exact hne ((h₁.2.2 u hu).symm.trans (h₂.2.2 u hu))

theorem rightMonoBlock_disjoint_of_ne [DecidableEq α₂] (l₂ : V₂ → α₂) (C : Collection V₁ V₂)
    (n : ℕ) {b₁ b₂ : α₂} (hne : b₁ ≠ b₂) :
    Disjoint (rightMonoBlock l₂ C n b₁) (rightMonoBlock l₂ C n b₂) := by
  rw [Finset.disjoint_left]; intro Q h₁ h₂; rw [mem_rightMonoBlock_iff] at h₁ h₂
  obtain ⟨v, hv⟩ := h₁.2.1; exact hne ((h₁.2.2 v hv).symm.trans (h₂.2.2 v hv))

theorem leftMonoBlock_eq_empty_of_notMem_support [DecidableEq α₁] (l₁ : V₁ → α₁)
    (C : Collection V₁ V₂) {n : ℕ} (hn : n ∉ C.support) (a : α₁) :
    leftMonoBlock l₁ C n a = ∅ := by
  rw [leftMonoBlock_def, C.level_left_eq_empty_of_notMem hn, Finset.filter_empty]

theorem rightMonoBlock_eq_empty_of_notMem_support [DecidableEq α₂] (l₂ : V₂ → α₂)
    (C : Collection V₁ V₂) {n : ℕ} (hn : n ∉ C.support) (b : α₂) :
    rightMonoBlock l₂ C n b = ∅ := by
  rw [rightMonoBlock_def, C.level_right_eq_empty_of_notMem hn, Finset.filter_empty]
end MonoBlock

section TreeMonoBlock
variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

private theorem collectionLevel_image_eq {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {φ : TreeCiphering T₁ T₂} {C : Collection V₁ V₂} (hC : C.ConsistentWith φ) (n : ℕ) :
    (C.level n).left.image (Finset.image φ) = (C.level n).right := by
  refine Finset.eq_of_subset_of_card_le (fun Q hQ ↦ ?_) ?_
  · rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
    exact (CollectionLevel.consistentWith_def _ _).mp
      ((Collection.consistentWith_def C φ).mp hC n) P hP
  · rw [Finset.card_image_of_injective _ (Finset.image_injective (EquivLike.injective φ)),
      (C.level n).card_eq]

theorem leftMonoBlock_image_eq_of_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂}
    (hC : C.ConsistentWith φ) (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet)
    {n : ℕ} {a : α₁} (ha : a ∈ ψf.dom) :
    (leftMonoBlock T₁.label C n a).image (Finset.image φ) =
      rightMonoBlock T₂.label C n (ψf.apply a ha) := by
  ext Q; simp only [Finset.mem_image, mem_leftMonoBlock_iff, mem_rightMonoBlock_iff]; constructor
  · rintro ⟨P, ⟨hP, ⟨u₀, hu₀⟩, hPa⟩, rfl⟩
    refine ⟨(CollectionLevel.consistentWith_def _ _).mp
      ((Collection.consistentWith_def C φ).mp hC n) P hP,
      ⟨φ u₀, Finset.mem_image_of_mem φ hu₀⟩, fun v hv ↦ ?_⟩
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    rw [← φ.labelMap_label u, hPa u hu, hL.apply_eq hdom ha]
  · rintro ⟨hQ, ⟨v₀, hv₀⟩, hQb⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ((collectionLevel_image_eq hC n).symm ▸ hQ)
    obtain ⟨u₀, hu₀, _⟩ := Finset.mem_image.mp hv₀
    exact ⟨P, ⟨hP, ⟨u₀, hu₀⟩, fun u hu ↦
      (hL.label_eq_iff hdom ha u).mpr (hQb (φ u) (Finset.mem_image_of_mem φ hu))⟩, rfl⟩

theorem monoBlock_card_eq_of_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂}
    (hC : C.ConsistentWith φ) (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet)
    {n : ℕ} {a : α₁} (ha : a ∈ ψf.dom) :
    (leftMonoBlock T₁.label C n a).card = (rightMonoBlock T₂.label C n (ψf.apply a ha)).card := by
  rw [← leftMonoBlock_image_eq_of_consistent hC hL hdom ha,
    Finset.card_image_of_injective _ (Finset.image_injective (EquivLike.injective φ))]

theorem not_consistent_of_monoBlock_card_ne
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂}
    (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet)
    {n : ℕ} {a : α₁} (ha : a ∈ ψf.dom)
    (hne : (leftMonoBlock T₁.label C n a).card ≠
      (rightMonoBlock T₂.label C n (ψf.apply a ha)).card) : ¬C.ConsistentWith φ :=
  fun hC ↦ hne (monoBlock_card_eq_of_consistent hC hL hdom ha)
end TreeMonoBlock

section Rule3Helpers

private theorem monoBlock_sdiff_eq_ite {V α : Type*} [DecidableEq V] [DecidableEq α]
    {S E : Finset (Finset V)} {l : V → α} {a : α} {c : ℕ}
    (hc : (S.filter fun P ↦ P.Nonempty ∧ ∀ u ∈ P, l u = a).card = c)
    (hmemE : ∀ P ∈ S, P.Nonempty → (∀ u ∈ P, l u = a) → (P ∈ E ↔ c = 1)) :
    ((S \ E).filter fun P ↦ P.Nonempty ∧ ∀ u ∈ P, l u = a) =
      if c = 1 then ∅ else S.filter fun P ↦ P.Nonempty ∧ ∀ u ∈ P, l u = a := by
  subst hc; split_ifs with h1
  · exact Finset.filter_eq_empty_iff.mpr fun P hP h ↦
      (Finset.mem_sdiff.mp hP).2 ((hmemE P (Finset.mem_sdiff.mp hP).1 h.1 h.2).mpr h1)
  · ext P; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨hP, _⟩, h⟩ ↦ ⟨hP, h⟩,
      fun ⟨hP, hne, hl⟩ ↦ ⟨⟨hP, fun hE ↦ h1 ((hmemE P hP hne hl).mp hE)⟩, hne, hl⟩⟩

section Rule3Left
variable {V₁ V₂ α₁ α₂ : Type*} [DecidableEq V₁] [DecidableEq α₁]

/-- Left blocks at level `n` of `C` forming the unique monochromatic block of some `a ∈ ψf.dom`. -/
def rule3ExtLeft (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂)
    (n : ℕ) : Finset (Finset V₁) :=
  (ψf.dom.filter fun a ↦ (leftMonoBlock l₁ C n a).card = 1).biUnion (leftMonoBlock l₁ C n)
theorem rule3ExtLeft_def (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) (n : ℕ) :
    rule3ExtLeft l₁ ψf C n =
      (ψf.dom.filter fun a ↦ (leftMonoBlock l₁ C n a).card = 1).biUnion
        (leftMonoBlock l₁ C n) := by rw [rule3ExtLeft]
/-- Membership characterization for `rule3ExtLeft`. -/
theorem mem_rule3ExtLeft_iff {l₁ : V₁ → α₁} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {n : ℕ} {P : Finset V₁} : P ∈ rule3ExtLeft l₁ ψf C n ↔
      ∃ a ∈ ψf.dom, (leftMonoBlock l₁ C n a).card = 1 ∧ P ∈ leftMonoBlock l₁ C n a := by
  rw [rule3ExtLeft_def, Finset.mem_biUnion]; simp only [Finset.mem_filter, and_assoc]
theorem rule3ExtLeft_subset (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂)
    (C : Collection V₁ V₂) (n : ℕ) : rule3ExtLeft l₁ ψf C n ⊆ (C.level n).left :=
  Finset.biUnion_subset.mpr fun _ _ _ hP ↦ ((mem_leftMonoBlock_iff l₁).mp hP).1
theorem rule3ExtLeft_card (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) (n : ℕ) :
    (rule3ExtLeft l₁ ψf C n).card =
      (ψf.dom.filter fun a ↦ (leftMonoBlock l₁ C n a).card = 1).card := by
  rw [rule3ExtLeft_def,
    Finset.card_biUnion fun _ _ _ _ hne ↦ leftMonoBlock_disjoint_of_ne l₁ C n hne]
  exact Finset.card_eq_sum_ones _ ▸ Finset.sum_congr rfl fun _ ha ↦ (Finset.mem_filter.mp ha).2

/-- Remaining support of `C` after removing blocks in `rule3ExtLeft`. -/
def rule3RemSupport (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) : Finset ℕ :=
  C.support.filter fun n ↦ 0 < ((C.level n).left \ rule3ExtLeft l₁ ψf C n).card
theorem rule3RemSupport_def (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) :
    rule3RemSupport l₁ ψf C =
      C.support.filter fun n ↦ 0 < ((C.level n).left \ rule3ExtLeft l₁ ψf C n).card := by
  rw [rule3RemSupport]
theorem mem_rule3RemSupport_iff {l₁ : V₁ → α₁} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {n : ℕ} : n ∈ rule3RemSupport l₁ ψf C ↔
      n ∈ C.support ∧ 0 < ((C.level n).left \ rule3ExtLeft l₁ ψf C n).card := by
  rw [rule3RemSupport_def, Finset.mem_filter]
theorem rule3RemSupport_subset (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂)
    (C : Collection V₁ V₂) : rule3RemSupport l₁ ψf C ⊆ C.support := Finset.filter_subset _ _
theorem rule3RemSupport_eq_empty_iff {l₁ : V₁ → α₁} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} :
    rule3RemSupport l₁ ψf C = ∅ ↔ ∀ n ∈ C.support, (C.level n).left ⊆ rule3ExtLeft l₁ ψf C n := by
  rw [rule3RemSupport_def, Finset.filter_eq_empty_iff]; refine forall₂_congr fun n _ ↦ ?_
  rw [not_lt, Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
end Rule3Left

section Rule3Right
variable {V₁ V₂ α₁ α₂ : Type*} [DecidableEq V₂] [DecidableEq α₂]

/-- Right blocks at level `n` of `C` forming the unique monochromatic block of some `ψf(a)`. -/
def rule3ExtRight (l₂ : V₂ → α₂) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂)
    (n : ℕ) : Finset (Finset V₂) :=
  (ψf.dom.attach.filter fun a ↦
    (rightMonoBlock l₂ C n (ψf.apply a.1 a.2)).card = 1).biUnion
      fun a ↦ rightMonoBlock l₂ C n (ψf.apply a.1 a.2)
theorem rule3ExtRight_def (l₂ : V₂ → α₂) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) (n : ℕ) :
    rule3ExtRight l₂ ψf C n =
      (ψf.dom.attach.filter fun a ↦
        (rightMonoBlock l₂ C n (ψf.apply a.1 a.2)).card = 1).biUnion
          fun a ↦ rightMonoBlock l₂ C n (ψf.apply a.1 a.2) := by rw [rule3ExtRight]
/-- Membership characterization for `rule3ExtRight`. -/
theorem mem_rule3ExtRight_iff {l₂ : V₂ → α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {n : ℕ} {Q : Finset V₂} : Q ∈ rule3ExtRight l₂ ψf C n ↔
      ∃ (a : α₁) (ha : a ∈ ψf.dom), (rightMonoBlock l₂ C n (ψf.apply a ha)).card = 1 ∧
        Q ∈ rightMonoBlock l₂ C n (ψf.apply a ha) := by
  rw [rule3ExtRight_def, Finset.mem_biUnion]
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
theorem rule3ExtRight_subset (l₂ : V₂ → α₂) (ψf : PartialBij α₁ α₂)
    (C : Collection V₁ V₂) (n : ℕ) : rule3ExtRight l₂ ψf C n ⊆ (C.level n).right :=
  Finset.biUnion_subset.mpr fun _ _ _ hQ ↦ ((mem_rightMonoBlock_iff l₂).mp hQ).1
theorem rule3ExtRight_card (l₂ : V₂ → α₂) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) (n : ℕ) :
    (rule3ExtRight l₂ ψf C n).card =
      (ψf.dom.attach.filter fun a ↦ (rightMonoBlock l₂ C n (ψf.apply a.1 a.2)).card = 1).card := by
  rw [rule3ExtRight_def,
    Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ rightMonoBlock_disjoint_of_ne l₂ C n
    fun heq ↦ hne (Subtype.ext (ψf.eq_of_apply_eq a₁.2 a₂.2 heq))]
  exact Finset.card_eq_sum_ones _ ▸ Finset.sum_congr rfl fun _ ha ↦ (Finset.mem_filter.mp ha).2
end Rule3Right

/-- Equal monochromatic block counts across `ψf.dom` yield equal extracted block counts. -/
theorem rule3ExtLeft_card_eq_right {V₁ V₂ α₁ α₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂} {n : ℕ}
    (hcard : ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock l₁ C n a).card = (rightMonoBlock l₂ C n (ψf.apply a ha)).card) :
    (rule3ExtLeft l₁ ψf C n).card = (rule3ExtRight l₂ ψf C n).card := by
  rw [rule3ExtLeft_card, rule3ExtRight_card]
  refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).1⟩) (fun a ha ↦ ?_)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val heq) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_attach _ _, (hcard a ha.1).symm.trans ha.2⟩
  · rw [Finset.mem_filter] at ha
    exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, (hcard a.1 a.2).trans ha.2⟩, rfl⟩

section Rule3Pairs
variable {V₁ V₂ α₁ α₂ : Type*} [DecidableEq α₁]

/-- Pairs `(n, a) ∈ C.support ×ˢ ψf.dom` with a unique left monochromatic block at level `n`. -/
def rule3Pairs (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) :
    Finset (ℕ × α₁) := (C.support ×ˢ ψf.dom).filter fun p ↦ (leftMonoBlock l₁ C p.1 p.2).card = 1
theorem rule3Pairs_def (l₁ : V₁ → α₁) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) :
    rule3Pairs l₁ ψf C =
      (C.support ×ˢ ψf.dom).filter fun p ↦ (leftMonoBlock l₁ C p.1 p.2).card = 1 := by
  rw [rule3Pairs]
/-- Membership characterization for `rule3Pairs`. -/
theorem mem_rule3Pairs_iff {l₁ : V₁ → α₁} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {p : ℕ × α₁} : p ∈ rule3Pairs l₁ ψf C ↔
      p.1 ∈ C.support ∧ p.2 ∈ ψf.dom ∧ (leftMonoBlock l₁ C p.1 p.2).card = 1 := by
  rw [rule3Pairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]
theorem rule3Pairs_eq_empty_iff {l₁ : V₁ → α₁} {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂} :
    rule3Pairs l₁ ψf C = ∅ ↔ ∀ n ∈ C.support, ∀ a ∈ ψf.dom, (leftMonoBlock l₁ C n a).card ≠ 1 := by
  rw [rule3Pairs_def, Finset.filter_eq_empty_iff]
  exact ⟨fun h n hn a ha ↦ h (x := (n, a)) (Finset.mem_product.mpr ⟨hn, ha⟩),
    fun h p hp ↦ h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2⟩
end Rule3Pairs

section MkBag
variable {V₁ V₂ α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]

/-- Extract the singleton bag `(P, Q)` for `p ∈ rule3Pairs l₁ ψf C` under equal block counts. -/
noncomputable def rule3MkBag (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (ψf : PartialBij α₁ α₂)
    (C : Collection V₁ V₂)
    (hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock l₁ C n a).card = (rightMonoBlock l₂ C n (ψf.apply a ha)).card)
    (p : {p // p ∈ rule3Pairs l₁ ψf C}) : Bag V₁ V₂ :=
  let hmem := mem_rule3Pairs_iff.mp p.2
  let hL1 := hmem.2.2; let hR1 := (hcard p.1.1 hmem.1 p.1.2 hmem.2.1).symm.trans hL1
  { left := singletonElem hL1, right := singletonElem hR1
    nonempty_left := ((mem_leftMonoBlock_iff l₁).mp (singletonElem_mem hL1)).2.1
    card_eq := by
      rw [(C.level p.1.1).card_left_mem _ ((mem_leftMonoBlock_iff l₁).mp (singletonElem_mem hL1)).1,
        (C.level p.1.1).card_right_mem _ ((mem_rightMonoBlock_iff l₂).mp
          (singletonElem_mem hR1)).1] }

section
variable {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂}
  {hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
    (leftMonoBlock l₁ C n a).card = (rightMonoBlock l₂ C n (ψf.apply a ha)).card}
private theorem rule3MkBag_left (p : {p // p ∈ rule3Pairs l₁ ψf C}) :
    (rule3MkBag l₁ l₂ ψf C hcard p).left = singletonElem (mem_rule3Pairs_iff.mp p.2).2.2 := rfl
private theorem rule3MkBag_right (p : {p // p ∈ rule3Pairs l₁ ψf C}) :
    (rule3MkBag l₁ l₂ ψf C hcard p).right = singletonElem
      ((hcard p.1.1 (mem_rule3Pairs_iff.mp p.2).1 p.1.2
        (mem_rule3Pairs_iff.mp p.2).2.1).symm.trans (mem_rule3Pairs_iff.mp p.2).2.2) := rfl
theorem rule3MkBag_left_mem (p : {p // p ∈ rule3Pairs l₁ ψf C}) :
    (rule3MkBag l₁ l₂ ψf C hcard p).left ∈ leftMonoBlock l₁ C p.1.1 p.1.2 :=
  rule3MkBag_left p ▸ singletonElem_mem (mem_rule3Pairs_iff.mp p.2).2.2
theorem rule3MkBag_right_mem (p : {p // p ∈ rule3Pairs l₁ ψf C}) :
    (rule3MkBag l₁ l₂ ψf C hcard p).right ∈
      rightMonoBlock l₂ C p.1.1 (ψf.apply p.1.2 (mem_rule3Pairs_iff.mp p.2).2.1) :=
  rule3MkBag_right p ▸ singletonElem_mem ((hcard p.1.1 (mem_rule3Pairs_iff.mp p.2).1 p.1.2
    (mem_rule3Pairs_iff.mp p.2).2.1).symm.trans (mem_rule3Pairs_iff.mp p.2).2.2)
theorem rule3MkBag_left_eq_singleton (p : {p // p ∈ rule3Pairs l₁ ψf C}) :
    leftMonoBlock l₁ C p.1.1 p.1.2 = {(rule3MkBag l₁ l₂ ψf C hcard p).left} :=
  rule3MkBag_left p ▸ singletonElem_eq (mem_rule3Pairs_iff.mp p.2).2.2
theorem rule3MkBag_right_eq_singleton (p : {p // p ∈ rule3Pairs l₁ ψf C}) :
    rightMonoBlock l₂ C p.1.1 (ψf.apply p.1.2 (mem_rule3Pairs_iff.mp p.2).2.1) =
      {(rule3MkBag l₁ l₂ ψf C hcard p).right} :=
  rule3MkBag_right p ▸ singletonElem_eq ((hcard p.1.1 (mem_rule3Pairs_iff.mp p.2).1 p.1.2
    (mem_rule3Pairs_iff.mp p.2).2.1).symm.trans (mem_rule3Pairs_iff.mp p.2).2.2)
theorem rule3MkBag_left_eq (p : {p // p ∈ rule3Pairs l₁ ψf C}) {P : Finset V₁}
    (hP : P ∈ leftMonoBlock l₁ C p.1.1 p.1.2) : (rule3MkBag l₁ l₂ ψf C hcard p).left = P :=
  (eq_singletonElem_of_mem (mem_rule3Pairs_iff.mp p.2).2.2 hP).symm
theorem rule3MkBag_right_eq (p : {p // p ∈ rule3Pairs l₁ ψf C}) {Q : Finset V₂}
    (hQ : Q ∈ rightMonoBlock l₂ C p.1.1 (ψf.apply p.1.2 (mem_rule3Pairs_iff.mp p.2).2.1)) :
    (rule3MkBag l₁ l₂ ψf C hcard p).right = Q :=
  (eq_singletonElem_of_mem ((hcard p.1.1 (mem_rule3Pairs_iff.mp p.2).1 p.1.2
    (mem_rule3Pairs_iff.mp p.2).2.1).symm.trans (mem_rule3Pairs_iff.mp p.2).2.2) hQ).symm
theorem rule3MkBag_eq_iff (p : {p // p ∈ rule3Pairs l₁ ψf C}) (B : Bag V₁ V₂) :
    rule3MkBag l₁ l₂ ψf C hcard p = B ↔
      B.left ∈ leftMonoBlock l₁ C p.1.1 p.1.2 ∧
        B.right ∈ rightMonoBlock l₂ C p.1.1 (ψf.apply p.1.2 (mem_rule3Pairs_iff.mp p.2).2.1) :=
  ⟨fun heq ↦ heq ▸ ⟨rule3MkBag_left_mem p, rule3MkBag_right_mem p⟩,
   fun ⟨hP, hQ⟩ ↦ Bag.ext (rule3MkBag_left_eq p hP) (rule3MkBag_right_eq p hQ)⟩
private theorem rule3MkBag_left_inj {p₁ p₂ : {p // p ∈ rule3Pairs l₁ ψf C}}
    (heq : (rule3MkBag l₁ l₂ ψf C hcard p₁).left = (rule3MkBag l₁ l₂ ψf C hcard p₂).left) :
    p₁ = p₂ := by
  have hx := (mem_leftMonoBlock_iff l₁).mp (rule3MkBag_left_mem (l₂ := l₂) (hcard := hcard) p₁)
  have hy := (mem_leftMonoBlock_iff l₁).mp (heq ▸ rule3MkBag_left_mem (l₂ := l₂) (hcard :=
    hcard) p₂)
  obtain ⟨u, hu⟩ := hx.2.1
  exact Subtype.ext <| Prod.ext
    (by rw [← (C.level p₁.1.1).card_left_mem _ hx.1, (C.level p₂.1.1).card_left_mem _ hy.1])
    ((hx.2.2 u hu).symm.trans (hy.2.2 u hu))
private theorem rule3MkBag_right_inj {p₁ p₂ : {p // p ∈ rule3Pairs l₁ ψf C}}
    (heq : (rule3MkBag l₁ l₂ ψf C hcard p₁).right = (rule3MkBag l₁ l₂ ψf C hcard p₂).right) :
    p₁ = p₂ := by
  have hx := mem_rule3Pairs_iff.mp p₁.2; have hy := mem_rule3Pairs_iff.mp p₂.2
  have hxQ := (mem_rightMonoBlock_iff l₂).mp (rule3MkBag_right_mem (l₁ := l₁) (hcard := hcard) p₁)
  have hyQ := (mem_rightMonoBlock_iff l₂).mp
    (heq ▸ rule3MkBag_right_mem (l₁ := l₁) (hcard := hcard) p₂)
  obtain ⟨v, hv⟩ := hxQ.2.1
  exact Subtype.ext <| Prod.ext
    (by rw [← (C.level p₁.1.1).card_right_mem _ hxQ.1, (C.level p₂.1.1).card_right_mem _ hyQ.1])
    (ψf.eq_of_apply_eq hx.2.1 hy.2.1 ((hxQ.2.2 v hv).symm.trans (hyQ.2.2 v hv)))
theorem rule3MkBag_inj {p₁ p₂ : {p // p ∈ rule3Pairs l₁ ψf C}}
    (heq : rule3MkBag l₁ l₂ ψf C hcard p₁ = rule3MkBag l₁ l₂ ψf C hcard p₂) : p₁ = p₂ :=
  rule3MkBag_left_inj (congrArg Bag.left heq)
end
end MkBag

section RemCollection
variable {V₁ V₂ α₁ α₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
section
variable (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂)
  (hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
    (leftMonoBlock l₁ C n a).card = (rightMonoBlock l₂ C n (ψf.apply a ha)).card)
private def rule3RemLevel (n : ℕ) : CollectionLevel V₁ V₂ n :=
  if hn : n ∈ rule3RemSupport l₁ ψf C then
    { left := (C.level n).left \ rule3ExtLeft l₁ ψf C n
      right := (C.level n).right \ rule3ExtRight l₂ ψf C n
      card_eq := by
        have hl := Finset.card_sdiff_add_card_eq_card (rule3ExtLeft_subset l₁ ψf C n)
        have hr := Finset.card_sdiff_add_card_eq_card (rule3ExtRight_subset l₂ ψf C n)
        have heq := rule3ExtLeft_card_eq_right (hcard n (Finset.mem_filter.mp hn).1)
        have hceq := (C.level n).card_eq; omega
      card_left_mem := fun P hP ↦ (C.level n).card_left_mem P (Finset.mem_sdiff.mp hP).1
      card_right_mem := fun Q hQ ↦ (C.level n).card_right_mem Q (Finset.mem_sdiff.mp hQ).1 }
  else CollectionLevel.empty n

/-- Remaining collection obtained from `C` after extracting singleton monochromatic blocks and
dropping empty levels. -/
def rule3RemCollection : Collection V₁ V₂ where
  support := rule3RemSupport l₁ ψf C
  level := rule3RemLevel l₁ l₂ ψf C hcard
  count_eq_zero_of_notMem n hn := by
    rw [CollectionLevel.count_def, rule3RemLevel, dite_eq_right_of_eq_false (eq_false hn),
      CollectionLevel.empty_left, Finset.card_empty]
end

section
variable {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂}
  {hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
    (leftMonoBlock l₁ C n a).card = (rightMonoBlock l₂ C n (ψf.apply a ha)).card}
theorem rule3RemCollection_support :
    (rule3RemCollection l₁ l₂ ψf C hcard).support = rule3RemSupport l₁ ψf C := by
  rw [rule3RemCollection]
theorem rule3RemCollection_level_left_of_mem {n : ℕ} (hn : n ∈ rule3RemSupport l₁ ψf C) :
    ((rule3RemCollection l₁ l₂ ψf C hcard).level n).left =
      (C.level n).left \ rule3ExtLeft l₁ ψf C n := by
  rw [rule3RemCollection]; change (rule3RemLevel l₁ l₂ ψf C hcard n).left = _
  rw [rule3RemLevel, dite_eq_left_of_eq_true (eq_true hn)]
theorem rule3RemCollection_level_right_of_mem {n : ℕ} (hn : n ∈ rule3RemSupport l₁ ψf C) :
    ((rule3RemCollection l₁ l₂ ψf C hcard).level n).right =
      (C.level n).right \ rule3ExtRight l₂ ψf C n := by
  rw [rule3RemCollection]; change (rule3RemLevel l₁ l₂ ψf C hcard n).right = _
  rw [rule3RemLevel, dite_eq_left_of_eq_true (eq_true hn)]
theorem rule3RemCollection_level_of_notMem {n : ℕ} (hn : n ∉ rule3RemSupport l₁ ψf C) :
    (rule3RemCollection l₁ l₂ ψf C hcard).level n = CollectionLevel.empty n := by
  rw [rule3RemCollection]; change rule3RemLevel l₁ l₂ ψf C hcard n = _
  rw [rule3RemLevel, dite_eq_right_of_eq_false (eq_false hn)]
theorem rule3RemCollection_level_left (n : ℕ) :
    ((rule3RemCollection l₁ l₂ ψf C hcard).level n).left =
      (C.level n).left \ rule3ExtLeft l₁ ψf C n := by
  by_cases hn : n ∈ rule3RemSupport l₁ ψf C
  · exact rule3RemCollection_level_left_of_mem hn
  · rw [rule3RemCollection_level_of_notMem hn, CollectionLevel.empty_left]
    by_cases hnC : n ∈ C.support
    · rw [mem_rule3RemSupport_iff, not_and, not_lt, Nat.le_zero, Finset.card_eq_zero] at hn
      exact (hn hnC).symm
    · rw [C.level_left_eq_empty_of_notMem hnC, Finset.empty_sdiff]
theorem rule3RemCollection_level_right (n : ℕ) :
    ((rule3RemCollection l₁ l₂ ψf C hcard).level n).right =
      (C.level n).right \ rule3ExtRight l₂ ψf C n := by
  by_cases hn : n ∈ rule3RemSupport l₁ ψf C
  · exact rule3RemCollection_level_right_of_mem hn
  · rw [rule3RemCollection_level_of_notMem hn, CollectionLevel.empty_right]
    by_cases hnC : n ∈ C.support
    · rw [mem_rule3RemSupport_iff, not_and, not_lt, Nat.le_zero] at hn; have h0 := hn hnC
      have hl := Finset.card_sdiff_add_card_eq_card (rule3ExtLeft_subset l₁ ψf C n)
      have hr := Finset.card_sdiff_add_card_eq_card (rule3ExtRight_subset l₂ ψf C n)
      have heq := rule3ExtLeft_card_eq_right (hcard n hnC); have hceq := (C.level n).card_eq
      exact (Finset.card_eq_zero.mp (by omega :
        ((C.level n).right \ rule3ExtRight l₂ ψf C n).card = 0)).symm
    · rw [C.level_right_eq_empty_of_notMem hnC, Finset.empty_sdiff]
end
end RemCollection

end Rule3Helpers

section ApplyRule3ToCollection

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

/-- Apply Deduction Rule 3 (`rule:attr`, `rule:collection`) to a single collection `C`: verify
that every level `n ∈ C.support` and mapped label `a ∈ ψf.dom` have equal monochromatic block
counts, extract singleton pairs `(P, Q)` into new bags, and remove extracted blocks and empty
levels from `C`. -/
noncomputable def applyRule3ToCollection (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) :
    Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂)) :=
  if hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock T₁.label C n a).card =
        (rightMonoBlock T₂.label C n (ψf.apply a ha)).card then
    let bs := (rule3Pairs T₁.label ψf C).attach.toList.map
      (rule3MkBag T₁.label T₂.label ψf C hcard)
    let oc := if (rule3RemSupport T₁.label ψf C).Nonempty then
      some (rule3RemCollection T₁.label T₂.label ψf C hcard) else none
    some (bs, oc)
  else none

/-- Definitional unfolding of `applyRule3ToCollection`. -/
theorem applyRule3ToCollection_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (ψf : PartialBij α₁ α₂) (C : Collection V₁ V₂) :
    applyRule3ToCollection T₁ T₂ ψf C =
      if hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
          (leftMonoBlock T₁.label C n a).card =
            (rightMonoBlock T₂.label C n (ψf.apply a ha)).card then
        let bs := (rule3Pairs T₁.label ψf C).attach.toList.map
          (rule3MkBag T₁.label T₂.label ψf C hcard)
        let oc := if (rule3RemSupport T₁.label ψf C).Nonempty then
          some (rule3RemCollection T₁.label T₂.label ψf C hcard) else none
        some (bs, oc)
      else none := by rw [applyRule3ToCollection]

/-- Exact characterization of `applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc)`. -/
theorem applyRule3ToCollection_eq_some_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)} :
    applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc) ↔
      ∃ hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
        (leftMonoBlock T₁.label C n a).card = (rightMonoBlock T₂.label C n (ψf.apply a ha)).card,
        bs = (rule3Pairs T₁.label ψf C).attach.toList.map
          (rule3MkBag T₁.label T₂.label ψf C hcard) ∧
        oc = if (rule3RemSupport T₁.label ψf C).Nonempty then
          some (rule3RemCollection T₁.label T₂.label ψf C hcard) else none := by
  by_cases hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock T₁.label C n a).card = (rightMonoBlock T₂.label C n (ψf.apply a ha)).card
  · rw [applyRule3ToCollection_def, dite_eq_left_of_eq_true (eq_true hcard),
      Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hcard, h₁.symm, h₂.symm⟩, fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩⟩
  · rw [applyRule3ToCollection_def, dite_eq_right_of_eq_false (eq_false hcard)]
    exact ⟨fun h ↦ (by cases h), fun ⟨hc, _⟩ ↦ absurd hc hcard⟩

/-- `applyRule3ToCollection` returns `none` iff some active level `n ∈ C.support` and mapped
label `a ∈ ψf.dom` have unequal left and right monochromatic block counts. -/
theorem applyRule3ToCollection_eq_none_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} :
    applyRule3ToCollection T₁ T₂ ψf C = none ↔
      ∃ n ∈ C.support, ∃ (a : α₁) (ha : a ∈ ψf.dom),
        (leftMonoBlock T₁.label C n a).card ≠
          (rightMonoBlock T₂.label C n (ψf.apply a ha)).card := by
  rw [applyRule3ToCollection_def]; split_ifs with hcard
  · simp only [false_iff, not_exists, not_and, not_not]; exact hcard
  · simp only [true_iff]; push Not at hcard; exact hcard

theorem applyRule3ToCollection_ne_none_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} :
    applyRule3ToCollection T₁ T₂ ψf C ≠ none ↔
      ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
        (leftMonoBlock T₁.label C n a).card =
          (rightMonoBlock T₂.label C n (ψf.apply a ha)).card := by
  rw [ne_eq, applyRule3ToCollection_eq_none_iff]; push Not; rfl

/-- Exact characterization of the extracted singleton bags `bs` produced by
`applyRule3ToCollection`. -/
theorem applyRule3ToCollection_mem_bags_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc)) :
    bs.Nodup ∧ ∀ B' : Bag V₁ V₂, B' ∈ bs ↔
      ∃ n ∈ C.support, ∃ (a : α₁) (ha : a ∈ ψf.dom),
        leftMonoBlock T₁.label C n a = {B'.left} ∧
        rightMonoBlock T₂.label C n (ψf.apply a ha) = {B'.right} := by
  obtain ⟨hcard, rfl, _⟩ := applyRule3ToCollection_eq_some_iff.mp h
  refine ⟨(Finset.nodup_toList _).map fun _ _ heq ↦ rule3MkBag_inj heq, fun B' ↦ ?_⟩
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨?_, fun ⟨n, hn, a, ha, hL, hR⟩ ↦ ?_⟩
  · rintro ⟨⟨n, a⟩, hp, rfl⟩; have hm := mem_rule3Pairs_iff.mp hp
    exact ⟨n, hm.1, a, hm.2.1,
      rule3MkBag_left_eq_singleton (l₂ := T₂.label) (hcard := hcard) ⟨(n, a), hp⟩,
      rule3MkBag_right_eq_singleton (l₁ := T₁.label) (hcard := hcard) ⟨(n, a), hp⟩⟩
  · have hp : (n, a) ∈ rule3Pairs T₁.label ψf C :=
      mem_rule3Pairs_iff.mpr ⟨hn, ha, by rw [hL, Finset.card_singleton]⟩
    exact ⟨(n, a), hp,
      (rule3MkBag_eq_iff (l₁ := T₁.label) (l₂ := T₂.label) (hcard := hcard) ⟨(n, a), hp⟩ B').mpr
        ⟨hL ▸ Finset.mem_singleton_self _, hR ▸ Finset.mem_singleton_self _⟩⟩

/-- `applyRule3ToCollection` extracts no bags (`bs = []`) iff no active level and mapped label
yield a singleton monochromatic block. -/
theorem applyRule3ToCollection_bags_eq_nil_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc)) :
    bs = [] ↔ ∀ n ∈ C.support, ∀ a ∈ ψf.dom, (leftMonoBlock T₁.label C n a).card ≠ 1 := by
  obtain ⟨_, rfl, _⟩ := applyRule3ToCollection_eq_some_iff.mp h
  rw [List.map_eq_nil_iff, ← List.length_eq_zero_iff, Finset.length_toList, Finset.card_attach,
    Finset.card_eq_zero, rule3Pairs_eq_empty_iff]

/-- Exact characterization of when `applyRule3ToCollection` extracts a single bag `[B]`. -/
theorem applyRule3ToCollection_bags_eq_singleton_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc)) (B : Bag V₁ V₂) :
    bs = [B] ↔ ∀ B' : Bag V₁ V₂,
      (∃ n ∈ C.support, ∃ (a : α₁) (ha : a ∈ ψf.dom),
        leftMonoBlock T₁.label C n a = {B'.left} ∧
        rightMonoBlock T₂.label C n (ψf.apply a ha) = {B'.right}) ↔ B' = B := by
  obtain ⟨hnd, hmem⟩ := applyRule3ToCollection_mem_bags_iff h
  refine ⟨fun heq B' ↦ (hmem B').symm.trans (by simp [heq]),
    fun huniq ↦ list_eq_singleton_of_nodup hnd fun B' ↦ (hmem B').trans (huniq B')⟩

/-- Characterization of when `applyRule3ToCollection` emits no remainder collection. -/
theorem applyRule3ToCollection_col_none_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc)) :
    oc = none ↔ ∀ n ∈ C.support, (C.level n).left ⊆ rule3ExtLeft T₁.label ψf C n := by
  obtain ⟨_, _, rfl⟩ := applyRule3ToCollection_eq_some_iff.mp h; split_ifs with hrem
  · simp only [false_iff]; exact fun hsub ↦ hrem.ne_empty (rule3RemSupport_eq_empty_iff.mpr hsub)
  · simp only [true_iff]
    exact rule3RemSupport_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hrem)

/-- Support and level-wise set-difference description of a remainder collection `C'` emitted by
`applyRule3ToCollection`. -/
theorem applyRule3ToCollection_col_some_eq
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C C' : Collection V₁ V₂} {bs : List (Bag V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, some C')) :
    C'.support = rule3RemSupport T₁.label ψf C ∧
      (∀ n, (C'.level n).left = (C.level n).left \ rule3ExtLeft T₁.label ψf C n) ∧
      (∀ n, (C'.level n).right = (C.level n).right \ rule3ExtRight T₂.label ψf C n) := by
  obtain ⟨_, _, hoc⟩ := applyRule3ToCollection_eq_some_iff.mp h; split_ifs at hoc; cases hoc
  exact ⟨rule3RemCollection_support, rule3RemCollection_level_left, rule3RemCollection_level_right⟩

/-- Exact level-wise block membership characterization of a remainder collection `C'` emitted by
`applyRule3ToCollection`. -/
theorem applyRule3ToCollection_col_some_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C C' : Collection V₁ V₂} {bs : List (Bag V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, some C')) :
    (∀ n P, P ∈ (C'.level n).left ↔ P ∈ (C.level n).left ∧
      ¬∃ a ∈ ψf.dom, (leftMonoBlock T₁.label C n a).card = 1 ∧ P ∈ leftMonoBlock T₁.label C n a) ∧
    (∀ n Q, Q ∈ (C'.level n).right ↔ Q ∈ (C.level n).right ∧
      ¬∃ (a : α₁) (ha : a ∈ ψf.dom),
        (rightMonoBlock T₂.label C n (ψf.apply a ha)).card = 1 ∧
        Q ∈ rightMonoBlock T₂.label C n (ψf.apply a ha)) := by
  obtain ⟨_, hL, hR⟩ := applyRule3ToCollection_col_some_eq h
  exact ⟨fun n P ↦ by rw [hL n, Finset.mem_sdiff, mem_rule3ExtLeft_iff],
    fun n Q ↦ by rw [hR n, Finset.mem_sdiff, mem_rule3ExtRight_iff]⟩

private theorem rule3RemCollection_eq_self_of_pairs_empty
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} (hsup : C.support.Nonempty) (hcnt : ∀ n ∈ C.support, 0 < C.count n)
    (hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock T₁.label C n a).card = (rightMonoBlock T₂.label C n (ψf.apply a ha)).card)
    (hp0 : rule3Pairs T₁.label ψf C = ∅) :
    (if (rule3RemSupport T₁.label ψf C).Nonempty then
      some (rule3RemCollection T₁.label T₂.label ψf C hcard) else none) = some C := by
  have hext0 : ∀ n ∈ C.support,
      rule3ExtLeft T₁.label ψf C n = ∅ ∧ rule3ExtRight T₂.label ψf C n = ∅ := fun n hn ↦ by
    have hL0 : (rule3ExtLeft T₁.label ψf C n).card = 0 := by
      rw [rule3ExtLeft_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun a ha h1 ↦ Finset.notMem_empty (n, a) (hp0 ▸ mem_rule3Pairs_iff.mpr ⟨hn, ha, h1⟩)
    exact ⟨Finset.card_eq_zero.mp hL0,
      Finset.card_eq_zero.mp ((rule3ExtLeft_card_eq_right (hcard n hn)).symm.trans hL0)⟩
  have hsup_eq : rule3RemSupport T₁.label ψf C = C.support := by
    ext n; simp only [mem_rule3RemSupport_iff, and_iff_left_iff_imp]; intro hn
    rw [(hext0 n hn).1, Finset.sdiff_empty, ← CollectionLevel.count_def, ← Collection.count_def]
    exact hcnt n hn
  have hrem : (rule3RemSupport T₁.label ψf C).Nonempty := hsup_eq ▸ hsup
  simp only [hrem, ↓reduceIte]
  refine congrArg some (Collection.ext (by rw [rule3RemCollection_support, hsup_eq]) fun n ↦ ?_)
  by_cases hn : n ∈ C.support
  · exact CollectionLevel.ext
      (by rw [rule3RemCollection_level_left, (hext0 n hn).1, Finset.sdiff_empty])
      (by rw [rule3RemCollection_level_right, (hext0 n hn).2, Finset.sdiff_empty])
  · rw [rule3RemCollection_level_of_notMem fun h ↦ hn (hsup_eq ▸ h)]
    exact (CollectionLevel.eq_empty_of_count_eq_zero (C.count_eq_zero_of_notMem n hn)).symm

/-- Sufficient condition for `applyRule3ToCollection` to extract no bags and leave `C` unchanged
when `C.support` is nonempty and every active level has positive multiplicity. -/
theorem applyRule3ToCollection_eq_self_of_forall_ne_one
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂}
    (hsup : C.support.Nonempty) (hcnt : ∀ n ∈ C.support, 0 < C.count n)
    (hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock T₁.label C n a).card =
        (rightMonoBlock T₂.label C n (ψf.apply a ha)).card)
    (hno : ∀ n ∈ C.support, ∀ a ∈ ψf.dom, (leftMonoBlock T₁.label C n a).card ≠ 1) :
    applyRule3ToCollection T₁ T₂ ψf C = some ([], some C) := by
  rw [applyRule3ToCollection_eq_some_iff]
  have hp0 : rule3Pairs T₁.label ψf C = ∅ := rule3Pairs_eq_empty_iff.mpr hno
  exact ⟨hcard, by simp [hp0], (rule3RemCollection_eq_self_of_pairs_empty hsup hcnt hcard hp0).symm⟩

/-- Sufficient condition for `applyRule3ToCollection` to extract no bags and leave a well-formed
collection `C` unchanged when no active level and mapped label yield a singleton monochromatic
block. -/
theorem applyRule3ToCollection_eq_self_of_no_singleton
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} (hWF : C.WellFormed T₁.label T₂.label)
    (hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock T₁.label C n a).card =
        (rightMonoBlock T₂.label C n (ψf.apply a ha)).card)
    (hno : ∀ n ∈ C.support, ∀ a ∈ ψf.dom, (leftMonoBlock T₁.label C n a).card ≠ 1) :
    applyRule3ToCollection T₁ T₂ ψf C = some ([], some C) :=
  applyRule3ToCollection_eq_self_of_forall_ne_one
    hWF.support_nonempty (fun _ hn ↦ hWF.count_pos_of_mem_support hn) hcard hno

/-- If no node in `C.leftNodes` carries a label in `ψf.dom` and no node in `C.rightNodes` carries
a label in `ψf.img`, then `applyRule3ToCollection` leaves a well-formed collection `C` unchanged
with `bs = []`. -/
theorem applyRule3ToCollection_eq_self_of_label_notMem
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} (hWF : C.WellFormed T₁.label T₂.label)
    (hL : ∀ u ∈ C.leftNodes, T₁.label u ∉ ψf.dom)
    (hR : ∀ v ∈ C.rightNodes, T₂.label v ∉ ψf.img) :
    applyRule3ToCollection T₁ T₂ ψf C = some ([], some C) := by
  have hL0 : ∀ n ∈ C.support, ∀ a ∈ ψf.dom, leftMonoBlock T₁.label C n a = ∅ := fun n hn a ha ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
      obtain ⟨hPn, ⟨u, hu⟩, hua⟩ := (mem_leftMonoBlock_iff T₁.label).mp hP
      exact hL u (C.mem_leftNodes_iff.mpr ⟨P, C.mem_leftBlocks_iff.mpr ⟨n, hn, hPn⟩, hu⟩)
        (hua u hu ▸ ha)
  have hR0 : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      rightMonoBlock T₂.label C n (ψf.apply a ha) = ∅ := fun n hn a ha ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
      obtain ⟨hQn, ⟨v, hv⟩, hvb⟩ := (mem_rightMonoBlock_iff T₂.label).mp hQ
      exact hR v (C.mem_rightNodes_iff.mpr ⟨Q, C.mem_rightBlocks_iff.mpr ⟨n, hn, hQn⟩, hv⟩)
        (hvb v hv ▸ ψf.apply_mem_img ha)
  exact applyRule3ToCollection_eq_self_of_no_singleton hWF
    (fun n hn a ha ↦ by rw [hL0 n hn a ha, hR0 n hn a ha]; rfl)
    (fun n hn a ha ↦ by rw [hL0 n hn a ha, Finset.card_empty]; exact Nat.zero_ne_one)

/-- Concrete extraction step for a single-level, single-block collection `C` whose unique pair
`(B.left, B.right)` carries matching mapped labels `(a, ψf(a))` (`a ∈ ψf.dom`). -/
theorem applyRule3ToCollection_eq_some_singleton_none
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {n : ℕ} {B : Bag V₁ V₂} (hsup : C.support = {n})
    (hL : (C.level n).left = {B.left}) (hR : (C.level n).right = {B.right})
    {a : α₁} (ha : a ∈ ψf.dom)
    (hPa : ∀ u ∈ B.left, T₁.label u = a) (hQb : ∀ v ∈ B.right, T₂.label v = ψf.apply a ha) :
    applyRule3ToCollection T₁ T₂ ψf C = some ([B], none) := by
  have hLa : leftMonoBlock T₁.label C n a = {B.left} := by
    ext P; rw [mem_leftMonoBlock_iff, hL, Finset.mem_singleton]
    exact ⟨fun ⟨hP, _⟩ ↦ hP, fun hP ↦ ⟨hP, hP ▸ B.nonempty_left, hP ▸ hPa⟩⟩
  have hRa : rightMonoBlock T₂.label C n (ψf.apply a ha) = {B.right} := by
    ext Q; rw [mem_rightMonoBlock_iff, hR, Finset.mem_singleton]
    exact ⟨fun ⟨hQ, _⟩ ↦ hQ, fun hQ ↦ ⟨hQ, hQ ▸ B.nonempty_right, hQ ▸ hQb⟩⟩
  have hLne : ∀ {a' : α₁}, a' ≠ a → leftMonoBlock T₁.label C n a' = ∅ := fun hne ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
      obtain ⟨hPm, _, hPa'⟩ := (mem_leftMonoBlock_iff T₁.label).mp hP; obtain ⟨u, hu⟩ :=
        B.nonempty_left
      exact hne ((hPa' u (Finset.mem_singleton.mp (hL ▸ hPm) ▸ hu)).symm.trans (hPa u hu))
  have hRne : ∀ {a' : α₁} (ha' : a' ∈ ψf.dom), a' ≠ a →
      rightMonoBlock T₂.label C n (ψf.apply a' ha') = ∅ := fun ha' hne ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
      obtain ⟨hQm, _, hQb'⟩ := (mem_rightMonoBlock_iff T₂.label).mp hQ
      obtain ⟨v, hv⟩ := B.nonempty_right; exact hne (ψf.eq_of_apply_eq ha' ha
        ((hQb' v (Finset.mem_singleton.mp (hR ▸ hQm) ▸ hv)).symm.trans (hQb v hv)))
  rcases hres : applyRule3ToCollection T₁ T₂ ψf C with _ | ⟨bs, oc⟩
  · obtain ⟨n', hn', a', ha', hne⟩ := applyRule3ToCollection_eq_none_iff.mp hres
    obtain rfl : n' = n := Finset.mem_singleton.mp (hsup ▸ hn')
    exfalso; by_cases heq : a' = a
    · subst heq; exact hne (by rw [hLa, hRa, Finset.card_singleton, Finset.card_singleton])
    · exact hne (by rw [hLne heq, hRne ha' heq]; rfl)
  · have hbs : bs = [B] := (applyRule3ToCollection_bags_eq_singleton_iff hres B).mpr fun B' ↦
      ⟨fun ⟨n', hn', a', _, hLB', hRB'⟩ ↦ by
        obtain rfl : n' = n := Finset.mem_singleton.mp (hsup ▸ hn')
        by_cases heq : a' = a
        · subst heq; exact Bag.ext (Finset.singleton_injective (hLB'.symm.trans hLa))
            (Finset.singleton_injective (hRB'.symm.trans hRa))
        · rw [hLne heq] at hLB'; exact False.elim (Finset.singleton_ne_empty _ hLB'.symm),
       fun heq ↦ heq ▸ ⟨n, hsup ▸ Finset.mem_singleton_self n, a, ha, hLa, hRa⟩⟩
    have hoc : oc = none := (applyRule3ToCollection_col_none_iff hres).mpr fun n' hn' ↦ by
      obtain rfl : n' = n := Finset.mem_singleton.mp (hsup ▸ hn')
      rw [hL, Finset.singleton_subset_iff, mem_rule3ExtLeft_iff]
      exact ⟨a, ha, by rw [hLa, Finset.card_singleton], hLa ▸ Finset.mem_singleton_self _⟩
    rw [hbs, hoc]

/-- Consistency and non-failure of `applyRule3ToCollection` when `C` and `ψf` are consistent
with a tree ciphering `φ` (`ψf.dom ⊆ T₁.alphabet`). -/
theorem applyRule3ToCollection_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {ψf : PartialBij α₁ α₂} {C : Collection V₁ V₂}
    (hC : C.ConsistentWith φ) (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet) :
    ∃ bs oc, applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc) ∧
      (∀ B ∈ bs, B.ConsistentWith φ) ∧ (∀ C', oc = some C' → C'.ConsistentWith φ) := by
  have hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock T₁.label C n a).card = (rightMonoBlock T₂.label C n (ψf.apply a ha)).card :=
    fun _ _ _ ha ↦ monoBlock_card_eq_of_consistent hC hL hdom ha
  rw [applyRule3ToCollection, dite_eq_left_of_eq_true (eq_true hcard)]
  refine ⟨_, _, rfl, fun B hB ↦ ?_, fun C' hC' ↦ ?_⟩
  · rcases List.mem_map.mp hB with ⟨p, _, rfl⟩; have hmem := mem_rule3Pairs_iff.mp p.2
    have hR1 : (rightMonoBlock T₂.label C p.1.1 (ψf.apply p.1.2 hmem.2.1)).card = 1 :=
      (hcard p.1.1 hmem.1 p.1.2 hmem.2.1).symm.trans hmem.2.2
    have himg : (singletonElem hmem.2.2).image φ ∈
        rightMonoBlock T₂.label C p.1.1 (ψf.apply p.1.2 hmem.2.1) :=
      (leftMonoBlock_image_eq_of_consistent hC hL hdom hmem.2.1) ▸
        Finset.mem_image_of_mem (Finset.image φ) (singletonElem_mem hmem.2.2)
    rw [Bag.consistentWith_iff_image_eq (EquivLike.injective φ), rule3MkBag_left, rule3MkBag_right]
    exact eq_singletonElem_of_mem hR1 himg
  · split_ifs at hC'; cases hC'
    rw [Collection.consistentWith_def]; intro n; rw [CollectionLevel.consistentWith_def]; intro P hP
    by_cases hn : n ∈ rule3RemSupport T₁.label ψf C
    · rw [rule3RemCollection_level_left_of_mem hn, Finset.mem_sdiff] at hP
      rw [rule3RemCollection_level_right_of_mem hn, Finset.mem_sdiff]
      refine ⟨(CollectionLevel.consistentWith_def _ _).mp
          ((Collection.consistentWith_def C φ).mp hC n) P hP.1, fun hR ↦ hP.2 ?_⟩
      obtain ⟨a, ha, hc, hQa⟩ := mem_rule3ExtRight_iff.mp hR
      have himg : P.image φ ∈ (leftMonoBlock T₁.label C n a).image (Finset.image φ) := by
        rw [leftMonoBlock_image_eq_of_consistent hC hL hdom ha]; exact hQa
      rcases Finset.mem_image.mp himg with ⟨P₀, hP₀, hPeq⟩
      exact mem_rule3ExtLeft_iff.mpr ⟨a, ha, (monoBlock_card_eq_of_consistent hC hL hdom ha).trans
        hc, Finset.image_injective (EquivLike.injective φ) hPeq ▸ hP₀⟩
    · rw [rule3RemCollection_level_of_notMem hn, CollectionLevel.empty_left] at hP; simp at hP

private theorem rule3RemCollection_struct
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} (hWF : C.WellFormed T₁.label T₂.label)
    (hcard : ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      (leftMonoBlock T₁.label C n a).card = (rightMonoBlock T₂.label C n (ψf.apply a ha)).card)
    (hrem : (rule3RemSupport T₁.label ψf C).Nonempty) :
    (rule3RemCollection T₁.label T₂.label ψf C hcard).WellFormed T₁.label T₂.label ∧
      (rule3RemCollection T₁.label T₂.label ψf C hcard).leftNodes ⊆ C.leftNodes ∧
      (rule3RemCollection T₁.label T₂.label ψf C hcard).rightNodes ⊆ C.rightNodes ∧
      ∀ p : {p // p ∈ rule3Pairs T₁.label ψf C},
        Disjoint (rule3MkBag T₁.label T₂.label ψf C hcard p).left
          (rule3RemCollection T₁.label T₂.label ψf C hcard).leftNodes ∧
        Disjoint (rule3MkBag T₁.label T₂.label ψf C hcard p).right
          (rule3RemCollection T₁.label T₂.label ψf C hcard).rightNodes := by
  have hmemL {n P} (hP : P ∈ ((rule3RemCollection T₁.label T₂.label ψf C hcard).level n).left) :
      n ∈ rule3RemSupport T₁.label ψf C ∧ P ∈ (C.level n).left \ rule3ExtLeft T₁.label ψf C n :=
    if hn : n ∈ rule3RemSupport T₁.label ψf C then ⟨hn,
      rule3RemCollection_level_left_of_mem hn ▸ hP⟩
    else by rw [rule3RemCollection_level_of_notMem hn, CollectionLevel.empty_left] at hP; simp at hP
  have hmemR {n Q} (hQ : Q ∈ ((rule3RemCollection T₁.label T₂.label ψf C hcard).level n).right) :
      n ∈ rule3RemSupport T₁.label ψf C ∧ Q ∈ (C.level n).right \ rule3ExtRight T₂.label ψf C n :=
    if hn : n ∈ rule3RemSupport T₁.label ψf C then ⟨hn,
      rule3RemCollection_level_right_of_mem hn ▸ hQ⟩
    else by rw [rule3RemCollection_level_of_notMem hn,
      CollectionLevel.empty_right] at hQ; simp at hQ
  have hsubL : (rule3RemCollection T₁.label T₂.label ψf C hcard).leftBlocks ⊆ C.leftBlocks :=
    fun _ hP ↦ let ⟨n, _, hPn⟩ := (Collection.mem_leftBlocks_iff _).mp hP; let ⟨hn, h⟩ := hmemL hPn
      C.mem_leftBlocks_iff.mpr ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_sdiff.mp h).1⟩
  have hsubR : (rule3RemCollection T₁.label T₂.label ψf C hcard).rightBlocks ⊆ C.rightBlocks :=
    fun _ hQ ↦ let ⟨n, _, hQn⟩ := (Collection.mem_rightBlocks_iff _).mp hQ; let ⟨hn, h⟩ := hmemR hQn
      C.mem_rightBlocks_iff.mpr ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_sdiff.mp h).1⟩
  refine ⟨?_, fun _ hu ↦ let ⟨P, hP, huP⟩ := (Collection.mem_leftNodes_iff _).mp hu
      C.mem_leftNodes_iff.mpr ⟨P, hsubL hP, huP⟩,
    fun _ hv ↦ let ⟨Q, hQ, hvQ⟩ := (Collection.mem_rightNodes_iff _).mp hv
      C.mem_rightNodes_iff.mpr ⟨Q, hsubR hQ, hvQ⟩, fun p ↦ ⟨?_, ?_⟩⟩
  · rw [Collection.wellFormed_def, Collection.wellLabeled_def, rule3RemCollection_support]
    simp only [CollectionLevel.wellLabeled_def, Collection.count_def, CollectionLevel.count_def]
    refine ⟨hrem, fun n hn ↦ ⟨hWF.pos_of_mem_support (Finset.mem_filter.mp hn).1,
        by rw [rule3RemCollection_level_left_of_mem hn]; exact (Finset.mem_filter.mp hn).2⟩,
      fun n ↦ ⟨fun P hP ↦ ((CollectionLevel.wellLabeled_def _ _ _).mp
          ((Collection.wellLabeled_def _ _ _).mp hWF.wellLabeled n)).1 P
          (Finset.mem_sdiff.mp (hmemL hP).2).1,
        fun Q hQ ↦ ((CollectionLevel.wellLabeled_def _ _ _).mp
          ((Collection.wellLabeled_def _ _ _).mp hWF.wellLabeled n)).2 Q
          (Finset.mem_sdiff.mp (hmemR hQ).2).1⟩,
      hWF.pairwise_leftBlocks.mono (Finset.coe_subset.mpr hsubL),
      hWF.pairwise_rightBlocks.mono (Finset.coe_subset.mpr hsubR)⟩
  · rw [Finset.disjoint_left]; intro u hu huC
    obtain ⟨P, hP, huP⟩ := (Collection.mem_leftNodes_iff _).mp huC
    obtain ⟨n₂, _, hPn₂⟩ := (Collection.mem_leftBlocks_iff _).mp hP
    obtain ⟨hn₂, hPs⟩ := hmemL hPn₂; rw [Finset.mem_sdiff] at hPs; have hm :=
      mem_rule3Pairs_iff.mp p.2
    have hPL := rule3MkBag_left_mem (l₂ := T₂.label) (hcard := hcard) p
    refine Finset.disjoint_left.mp (hWF.pairwise_leftBlocks (C.mem_leftBlocks_iff.mpr
      ⟨p.1.1, hm.1, ((mem_leftMonoBlock_iff T₁.label).mp hPL).1⟩)
      (C.mem_leftBlocks_iff.mpr ⟨n₂, (Finset.mem_filter.mp hn₂).1, hPs.1⟩) fun heq ↦ ?_) hu huP
    by_cases hneq : p.1.1 = n₂
    · subst hneq; exact hPs.2 (mem_rule3ExtLeft_iff.mpr ⟨p.1.2, hm.2.1, hm.2.2, heq ▸ hPL⟩)
    · exact hneq (by rw [← (C.level p.1.1).card_left_mem _ ((mem_leftMonoBlock_iff T₁.label).mp
        hPL).1, heq, (C.level n₂).card_left_mem _ hPs.1])
  · rw [Finset.disjoint_left]; intro v hv hvC
    obtain ⟨Q, hQ, hvQ⟩ := (Collection.mem_rightNodes_iff _).mp hvC
    obtain ⟨n₂, _, hQn₂⟩ := (Collection.mem_rightBlocks_iff _).mp hQ
    obtain ⟨hn₂, hQs⟩ := hmemR hQn₂; rw [Finset.mem_sdiff] at hQs; have hm :=
      mem_rule3Pairs_iff.mp p.2
    have hRc : (rightMonoBlock T₂.label C p.1.1 (ψf.apply p.1.2 hm.2.1)).card = 1 :=
      (hcard p.1.1 hm.1 p.1.2 hm.2.1).symm.trans hm.2.2
    have hQR := rule3MkBag_right_mem (l₁ := T₁.label) (hcard := hcard) p
    refine Finset.disjoint_left.mp (hWF.pairwise_rightBlocks (C.mem_rightBlocks_iff.mpr
      ⟨p.1.1, hm.1, ((mem_rightMonoBlock_iff T₂.label).mp hQR).1⟩)
      (C.mem_rightBlocks_iff.mpr ⟨n₂, (Finset.mem_filter.mp hn₂).1, hQs.1⟩) fun heq ↦ ?_) hv hvQ
    by_cases hneq : p.1.1 = n₂
    · subst hneq; exact hQs.2 (mem_rule3ExtRight_iff.mpr ⟨p.1.2, hm.2.1, hRc, heq ▸ hQR⟩)
    · exact hneq (by rw [← (C.level p.1.1).card_right_mem _
        ((mem_rightMonoBlock_iff T₂.label).mp hQR).1, heq, (C.level n₂).card_right_mem _ hQs.1])

/-- Structural decomposition of `applyRule3ToCollection` on a well-formed collection `C`:
produced bags have pairwise disjoint left and right sets, any remaining collection `C'` is
`WellFormed` and disjoint from all extracted bags, and extracted bags together with `C'`
partition `C.leftNodes` and `C.rightNodes`. -/
theorem applyRule3ToCollection_struct
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (hWF : C.WellFormed T₁.label T₂.label)
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc)) :
    bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
      bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
      (∀ B' ∈ bs, B'.left ⊆ C.leftNodes ∧ B'.right ⊆ C.rightNodes) ∧
      (∀ C', oc = some C' → C'.WellFormed T₁.label T₂.label ∧
        C'.leftNodes ⊆ C.leftNodes ∧ C'.rightNodes ⊆ C.rightNodes ∧
        ∀ B' ∈ bs, Disjoint B'.left C'.leftNodes ∧ Disjoint B'.right C'.rightNodes) ∧
      ((bs.map Bag.left).toFinset.biUnion id ∪ oc.elim ∅ Collection.leftNodes = C.leftNodes) ∧
      ((bs.map Bag.right).toFinset.biUnion id ∪ oc.elim ∅ Collection.rightNodes =
        C.rightNodes) := by
  obtain ⟨hcard, rfl, rfl⟩ := applyRule3ToCollection_eq_some_iff.mp h
  let bags := (rule3Pairs T₁.label ψf C).attach.toList.map
    (rule3MkBag T₁.label T₂.label ψf C hcard)
  have hmemBag p : rule3MkBag T₁.label T₂.label ψf C hcard p ∈ bags :=
    List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
  have hB_left : ∀ B' ∈ bags, B'.left ∈ C.leftBlocks := fun B' hB' ↦
    let ⟨p, _, hp⟩ := List.mem_map.mp hB'; hp ▸ C.mem_leftBlocks_iff.mpr ⟨p.1.1,
      (mem_rule3Pairs_iff.mp p.2).1,
      ((mem_leftMonoBlock_iff T₁.label).mp (rule3MkBag_left_mem (hcard := hcard) p)).1⟩
  have hB_right : ∀ B' ∈ bags, B'.right ∈ C.rightBlocks := fun B' hB' ↦
    let ⟨p, _, hp⟩ := List.mem_map.mp hB'; hp ▸ C.mem_rightBlocks_iff.mpr ⟨p.1.1,
      (mem_rule3Pairs_iff.mp p.2).1,
      ((mem_rightMonoBlock_iff T₂.label).mp (rule3MkBag_right_mem (hcard := hcard) p)).1⟩
  have hpwL : bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) :=
    pairwise_map_of_nodup _ _ (Finset.nodup_toList _) fun x _ y _ hxy ↦
      hWF.pairwise_leftBlocks (hB_left _ (hmemBag x)) (hB_left _ (hmemBag y))
        fun heq ↦ hxy (rule3MkBag_left_inj heq)
  have hpwR : bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) :=
    pairwise_map_of_nodup _ _ (Finset.nodup_toList _) fun x _ y _ hxy ↦
      hWF.pairwise_rightBlocks (hB_right _ (hmemBag x)) (hB_right _ (hmemBag y))
        fun heq ↦ hxy (rule3MkBag_right_inj heq)
  have hsubB : ∀ B' ∈ bags, B'.left ⊆ C.leftNodes ∧ B'.right ⊆ C.rightNodes := fun B' hB' ↦
    ⟨fun _ hu ↦ C.mem_leftNodes_iff.mpr ⟨B'.left, hB_left B' hB', hu⟩,
     fun _ hv ↦ C.mem_rightNodes_iff.mpr ⟨B'.right, hB_right B' hB', hv⟩⟩
  have hC'_prop : ∀ C', (if (rule3RemSupport T₁.label ψf C).Nonempty then
      some (rule3RemCollection T₁.label T₂.label ψf C hcard) else none) = some C' →
      C'.WellFormed T₁.label T₂.label ∧ C'.leftNodes ⊆ C.leftNodes ∧ C'.rightNodes ⊆ C.rightNodes ∧
      ∀ B' ∈ bags, Disjoint B'.left C'.leftNodes ∧ Disjoint B'.right C'.rightNodes := by
    intro C' hC'; split_ifs at hC' with hrem; cases hC'
    obtain ⟨hwf, hL, hR, hdisj⟩ := rule3RemCollection_struct hWF hcard hrem
    exact ⟨hwf, hL, hR, fun B' hB' ↦ let ⟨p, _, heq⟩ := List.mem_map.mp hB'; heq ▸ hdisj p⟩
  refine ⟨hpwL, hpwR, hsubB, hC'_prop,
    biUnion_bag_union_col_eq Bag.left Collection.leftNodes (fun B' hB' ↦ (hsubB B' hB').1)
      (fun C' hC' ↦ (hC'_prop C' hC').2.1) fun u hu ↦ ?_,
    biUnion_bag_union_col_eq Bag.right Collection.rightNodes (fun B' hB' ↦ (hsubB B' hB').2)
      (fun C' hC' ↦ (hC'_prop C' hC').2.2.1) fun v hv ↦ ?_⟩
  · obtain ⟨P, hP, huP⟩ := C.mem_leftNodes_iff.mp hu; obtain ⟨n, hn, hPn⟩ :=
    C.mem_leftBlocks_iff.mp hP
    by_cases hPext : P ∈ rule3ExtLeft T₁.label ψf C n
    · obtain ⟨a, ha, hc, hPa⟩ := mem_rule3ExtLeft_iff.mp hPext
      let p : {p // p ∈ rule3Pairs T₁.label ψf C} := ⟨(n, a), mem_rule3Pairs_iff.mpr ⟨hn, ha, hc⟩⟩
      exact Or.inl ⟨_, hmemBag p, by rwa [rule3MkBag_left_eq (l₂ := T₂.label) (hcard :=
        hcard) p hPa]⟩
    · have hPn' := Finset.mem_sdiff.mpr ⟨hPn, hPext⟩
      have hnrem : n ∈ rule3RemSupport T₁.label ψf C :=
        Finset.mem_filter.mpr ⟨hn, Finset.card_pos.mpr ⟨P, hPn'⟩⟩
      exact Or.inr ⟨_, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨n, hnrem⟩ hnot,
        (Collection.mem_leftNodes_iff _).mpr ⟨P, (Collection.mem_leftBlocks_iff _).mpr
          ⟨n, hnrem, rule3RemCollection_level_left_of_mem hnrem ▸ hPn'⟩, huP⟩⟩
  · obtain ⟨Q, hQ, hvQ⟩ := C.mem_rightNodes_iff.mp hv; obtain ⟨n, hn, hQn⟩ :=
    C.mem_rightBlocks_iff.mp hQ
    by_cases hQext : Q ∈ rule3ExtRight T₂.label ψf C n
    · obtain ⟨a, ha, hc, hQa⟩ := mem_rule3ExtRight_iff.mp hQext
      let p : {p // p ∈ rule3Pairs T₁.label ψf C} :=
        ⟨(n, a), mem_rule3Pairs_iff.mpr ⟨hn, ha, (hcard n hn a ha).trans hc⟩⟩
      exact Or.inl ⟨_, hmemBag p, by rwa [rule3MkBag_right_eq (l₁ := T₁.label) (hcard :=
        hcard) p hQa]⟩
    · have hQn' := Finset.mem_sdiff.mpr ⟨hQn, hQext⟩
      have hl := Finset.card_sdiff_add_card_eq_card (rule3ExtLeft_subset T₁.label ψf C n)
      have hr := Finset.card_sdiff_add_card_eq_card (rule3ExtRight_subset T₂.label ψf C n)
      have heq := rule3ExtLeft_card_eq_right (hcard n hn); have hceq := (C.level n).card_eq
      have hposR : 0 < ((C.level n).right \ rule3ExtRight T₂.label ψf C n).card :=
        Finset.card_pos.mpr ⟨Q, hQn'⟩
      have hnrem : n ∈ rule3RemSupport T₁.label ψf C := Finset.mem_filter.mpr ⟨hn, by omega⟩
      exact Or.inr ⟨_, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨n, hnrem⟩ hnot,
        (Collection.mem_rightNodes_iff _).mpr ⟨Q, (Collection.mem_rightBlocks_iff _).mpr
          ⟨n, hnrem, rule3RemCollection_level_right_of_mem hnrem ▸ hQn'⟩, hvQ⟩⟩

/-- Block-count conservation for `applyRule3ToCollection`: the remaining blocks in `oc` plus the
extracted singleton bags equal `C.totalBlocks`. -/
theorem applyRule3ToCollection_totalBlocks_add
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {bs : List (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, oc)) :
    oc.elim 0 Collection.totalBlocks + bs.length = C.totalBlocks := by
  obtain ⟨hcard, rfl, rfl⟩ := applyRule3ToCollection_eq_some_iff.mp h
  have hlen : ((rule3Pairs T₁.label ψf C).attach.toList.map
      (rule3MkBag T₁.label T₂.label ψf C hcard)).length = (rule3Pairs T₁.label ψf C).card := by
    rw [List.length_map, Finset.length_toList, Finset.card_attach]
  have hpairs_eq : (rule3Pairs T₁.label ψf C).card =
      ∑ n ∈ C.support, (rule3ExtLeft T₁.label ψf C n).card := by
    rw [rule3Pairs, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [rule3ExtLeft_card, Finset.card_filter]
  have hsum_all : (∑ n ∈ C.support, ((C.level n).left \ rule3ExtLeft T₁.label ψf C n).card) +
      (rule3Pairs T₁.label ψf C).card = C.totalBlocks := by
    rw [hpairs_eq, ← Finset.sum_add_distrib, Collection.totalBlocks_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Collection.count_def, CollectionLevel.count_def]
    exact Finset.card_sdiff_add_card_eq_card (rule3ExtLeft_subset T₁.label ψf C n)
  split_ifs with hrem
  · rw [Option.elim_some, Collection.totalBlocks_def, rule3RemCollection_support, ← hsum_all, hlen]
    congr 1; refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans
      (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦
        Nat.eq_zero_of_le_zero (Nat.not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hn, hpos⟩)))
    rw [Collection.count_def, CollectionLevel.count_def, rule3RemCollection_level_left_of_mem hn]
  · rw [Option.elim_none, zero_add, hlen, ← hsum_all, Finset.sum_eq_zero (fun n hn ↦
      by_contra fun hnz ↦ hrem ⟨n, Finset.mem_filter.mpr ⟨hn, Nat.pos_of_ne_zero hnz⟩⟩), zero_add]

theorem applyRule3ToCollection_eq_self_of_bags_nil
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C : Collection V₁ V₂} {oc : Option (Collection V₁ V₂)}
    (hWF : C.WellFormed T₁.label T₂.label)
    (h : applyRule3ToCollection T₁ T₂ ψf C = some ([], oc)) : oc = some C := by
  obtain ⟨hcard, hlen_eq, rfl⟩ := applyRule3ToCollection_eq_some_iff.mp h
  have hp0 : rule3Pairs T₁.label ψf C = ∅ := Finset.card_eq_zero.mp <| by
    simpa [List.length_map, Finset.length_toList, Finset.card_attach] using
      congrArg List.length hlen_eq.symm
  exact rule3RemCollection_eq_self_of_pairs_empty hWF.support_nonempty
    (fun _ hn ↦ hWF.count_pos_of_mem_support hn) hcard hp0

theorem applyRule3ToCollection_self_of_some
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {ψf : PartialBij α₁ α₂}
    {C C' : Collection V₁ V₂} {bs : List (Bag V₁ V₂)}
    (h : applyRule3ToCollection T₁ T₂ ψf C = some (bs, some C')) :
    applyRule3ToCollection T₁ T₂ ψf C' = some ([], some C') := by
  obtain ⟨hcard, rfl, hoc⟩ := applyRule3ToCollection_eq_some_iff.mp h
  split_ifs at hoc with hrem; cases hoc
  have hmonoL : ∀ n ∈ rule3RemSupport T₁.label ψf C, ∀ a ∈ ψf.dom,
      leftMonoBlock T₁.label (rule3RemCollection T₁.label T₂.label ψf C hcard) n a =
        if (leftMonoBlock T₁.label C n a).card = 1 then ∅ else leftMonoBlock T₁.label C n a := by
    intro n hn a ha; rw [leftMonoBlock, rule3RemCollection_level_left_of_mem hn]
    refine monoBlock_sdiff_eq_ite rfl fun P hP hPne hPa ↦ ⟨fun hExt ↦ ?_, fun h1 ↦
      mem_rule3ExtLeft_iff.mpr ⟨a, ha, h1, (mem_leftMonoBlock_iff T₁.label).mpr ⟨hP, hPne, hPa⟩⟩⟩
    obtain ⟨_, _, _, hPa'⟩ := mem_rule3ExtLeft_iff.mp hExt; obtain ⟨u, hu⟩ := hPne
    rwa [(hPa u hu).symm.trans (((mem_leftMonoBlock_iff T₁.label).mp hPa').2.2 u hu)]
  have hmonoR : ∀ n ∈ rule3RemSupport T₁.label ψf C, ∀ (a : α₁) (ha : a ∈ ψf.dom),
      rightMonoBlock T₂.label (rule3RemCollection T₁.label T₂.label ψf C hcard) n (ψf.apply a ha) =
        if (rightMonoBlock T₂.label C n (ψf.apply a ha)).card = 1 then ∅
        else rightMonoBlock T₂.label C n (ψf.apply a ha) := by
    intro n hn a ha; rw [rightMonoBlock, rule3RemCollection_level_right_of_mem hn]
    refine monoBlock_sdiff_eq_ite rfl fun Q hQ hQne hQb ↦ ⟨fun hExt ↦ ?_, fun h1 ↦
      mem_rule3ExtRight_iff.mpr ⟨a, ha, h1, (mem_rightMonoBlock_iff T₂.label).mpr ⟨hQ, hQne, hQb⟩⟩⟩
    obtain ⟨_, _, _, hQa'⟩ := mem_rule3ExtRight_iff.mp hExt; obtain ⟨v, hv⟩ := hQne
    rwa [(hQb v hv).symm.trans (((mem_rightMonoBlock_iff T₂.label).mp hQa').2.2 v hv)]
  refine applyRule3ToCollection_eq_self_of_forall_ne_one
    (by rw [rule3RemCollection_support]; exact hrem)
    (fun n hn ↦ by
      rw [rule3RemCollection_support] at hn
      rw [Collection.count_def, CollectionLevel.count_def, rule3RemCollection_level_left_of_mem hn]
      exact (mem_rule3RemSupport_iff.mp hn).2)
    (fun n hn a ha ↦ by
      rw [rule3RemCollection_support] at hn; have heq :=
        hcard n (rule3RemSupport_subset _ _ _ hn) a ha
      rw [hmonoL n hn a ha, hmonoR n hn a ha, heq]; split_ifs <;> [rfl; exact heq])
    (fun n hn a ha ↦ by
      rw [rule3RemCollection_support] at hn; rw [hmonoL n hn a ha]; split_ifs with h1 <;> simp [h1])

end ApplyRule3ToCollection

section ApplyRule3Filter
variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

/-- Apply Deduction Rule 3 across all active collections of `st`, prepending extracted singleton
bags `bs'` to `st.bags` and updating `st.collections` to `cs'`. -/
noncomputable def applyRule3Filter (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  match mapSplitOption (applyRule3ToCollection T₁ T₂ st.labelBij) st.collections with
  | none => none
  | some (bs', cs') => some ⟨st.nodeBij, st.labelBij, bs' ++ st.bags, cs'⟩

/-- Definitional unfolding of `applyRule3Filter`. -/
theorem applyRule3Filter_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : applyRule3Filter T₁ T₂ st =
      match mapSplitOption (applyRule3ToCollection T₁ T₂ st.labelBij) st.collections with
      | none => none | some (bs', cs') => some ⟨st.nodeBij, st.labelBij, bs' ++ st.bags, cs'⟩ := by
  rw [applyRule3Filter]; rfl

/-- Exact characterization of `applyRule3Filter T₁ T₂ st = some st'`. -/
theorem applyRule3Filter_eq_some_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} : applyRule3Filter T₁ T₂ st = some st' ↔
      ∃ bs' cs', mapSplitOption (applyRule3ToCollection T₁ T₂ st.labelBij) st.collections =
        some (bs', cs') ∧ st' = ⟨st.nodeBij, st.labelBij, bs' ++ st.bags, cs'⟩ := by
  rw [applyRule3Filter_def]
  rcases mapSplitOption (applyRule3ToCollection T₁ T₂ st.labelBij) st.collections with
    _ | ⟨bs', cs'⟩ <;> simp [Option.some.injEq, eq_comm]

/-- `applyRule3Filter` fails iff `applyRule3ToCollection` returns `none` on some active
collection of `st`. -/
theorem applyRule3Filter_eq_none_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} : applyRule3Filter T₁ T₂ st = none ↔
      ∃ C ∈ st.collections, applyRule3ToCollection T₁ T₂ st.labelBij C = none := by
  rw [applyRule3Filter_def, ← mapSplitOption_eq_none_iff]
  rcases mapSplitOption (applyRule3ToCollection T₁ T₂ st.labelBij) st.collections with
    _ | ⟨bs', cs'⟩ <;> simp

theorem applyRule3Filter_ne_none_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} : applyRule3Filter T₁ T₂ st ≠ none ↔
      ∀ C ∈ st.collections, applyRule3ToCollection T₁ T₂ st.labelBij C ≠ none := by
  rw [ne_eq, applyRule3Filter_eq_none_iff]; push Not; rfl

/-- When `st.collections = []`, `applyRule3Filter` leaves `st` unchanged. -/
theorem applyRule3Filter_collections_nil {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (hcol : st.collections = []) :
    applyRule3Filter T₁ T₂ st = some st := by
  cases st with | mk nb lb bs cs =>
  dsimp only at hcol; subst hcol; rw [applyRule3Filter_def, mapSplitOption_nil]; rfl

/-- Unfolding of `applyRule3Filter` on a nonempty collection list `C :: cs`. -/
theorem applyRule3Filter_collections_cons (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (nb : PartialBij V₁ V₂) (lb : PartialBij α₁ α₂) (bs : List (Bag V₁ V₂))
    (C : Collection V₁ V₂) (cs : List (Collection V₁ V₂)) :
    applyRule3Filter T₁ T₂ ⟨nb, lb, bs, C :: cs⟩ =
      match applyRule3ToCollection T₁ T₂ lb C,
          mapSplitOption (applyRule3ToCollection T₁ T₂ lb) cs with
      | some (bs₀, oc), some (restB, restC) => some ⟨nb, lb, (bs₀ ++ restB) ++ bs,
          match oc with | some C' => C' :: restC | none => restC⟩
      | _, _ => none := by
  rw [applyRule3Filter_def, mapSplitOption_cons]
  cases applyRule3ToCollection T₁ T₂ lb C <;>
    cases mapSplitOption (applyRule3ToCollection T₁ T₂ lb) cs <;> rfl

/-- Specialization of `applyRule3Filter` to a single active collection `[C]`. -/
theorem applyRule3Filter_collections_singleton (T₁ : LabeledTree V₁ α₁)
    (T₂ : LabeledTree V₂ α₂) (nb : PartialBij V₁ V₂) (lb : PartialBij α₁ α₂)
    (bs : List (Bag V₁ V₂)) (C : Collection V₁ V₂) :
    applyRule3Filter T₁ T₂ ⟨nb, lb, bs, [C]⟩ =
      match applyRule3ToCollection T₁ T₂ lb C with
      | none => none | some (bs₀, oc) =>
        some ⟨nb, lb, bs₀ ++ bs, match oc with | some C' => [C'] | none => []⟩ := by
  rw [applyRule3Filter_collections_cons, mapSplitOption_nil]
  rcases applyRule3ToCollection T₁ T₂ lb C with _ | ⟨bs₀, _ | C'⟩ <;> simp

theorem applyRule3Filter_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st') :
    st'.nodeBij = st.nodeBij := by obtain ⟨_, _, _, rfl⟩ := applyRule3Filter_eq_some_iff.mp h; rfl
theorem applyRule3Filter_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st') :
    st'.labelBij = st.labelBij := by obtain ⟨_, _, _, rfl⟩ := applyRule3Filter_eq_some_iff.mp h; rfl

/-- Output bag-list characterization for `applyRule3Filter`: `st'.bags = bs' ++ st.bags`. -/
theorem applyRule3Filter_bags {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st') :
    ∃ bs' cs', mapSplitOption (applyRule3ToCollection T₁ T₂ st.labelBij) st.collections =
      some (bs', cs') ∧ st'.bags = bs' ++ st.bags := by
  obtain ⟨bs', cs', hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h; exact ⟨bs', cs', hm, rfl⟩

/-- Output collection-list characterization for `applyRule3Filter`: `st'.collections = cs'`. -/
theorem applyRule3Filter_collections {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st') :
    ∃ bs' cs', mapSplitOption (applyRule3ToCollection T₁ T₂ st.labelBij) st.collections =
      some (bs', cs') ∧ st'.collections = cs' := by
  obtain ⟨bs', cs', hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h; exact ⟨bs', cs', hm, rfl⟩

theorem applyRule3Filter_collections_eq_nil {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st')
    (hcol : st.collections = []) : st'.collections = [] := by
  rw [applyRule3Filter_collections_nil hcol] at h; cases h; exact hcol

/-- Exact membership characterization of `st'.bags` after `applyRule3Filter`. -/
theorem applyRule3Filter_mem_bags_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st')
    (B' : Bag V₁ V₂) : B' ∈ st'.bags ↔ B' ∈ st.bags ∨
      ∃ C ∈ st.collections, ∃ bs oc,
        applyRule3ToCollection T₁ T₂ st.labelBij C = some (bs, oc) ∧ B' ∈ bs := by
  obtain ⟨_, _, hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h
  dsimp only; rw [List.mem_append, (mapSplitOption_mem_iff _ hm).2.1 B', or_comm]

/-- Exact membership characterization of `st'.collections` after `applyRule3Filter`. -/
theorem applyRule3Filter_mem_collections_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st')
    (C' : Collection V₁ V₂) : C' ∈ st'.collections ↔
      ∃ C ∈ st.collections, ∃ bs, applyRule3ToCollection T₁ T₂ st.labelBij C = some (bs, some C') :=
  by obtain ⟨_, _, hm, rfl⟩ :=
    applyRule3Filter_eq_some_iff.mp h; exact (mapSplitOption_mem_iff _ hm).2.2 C'

/-- Sufficient condition for `applyRule3Filter` to leave `st` unchanged when no active
collection has a singleton monochromatic block across `st.labelBij.dom`. -/
theorem applyRule3Filter_eq_self_of_no_singleton {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (hcard : ∀ C ∈ st.collections, ∀ n ∈ C.support, ∀ (a : α₁) (ha : a ∈ st.labelBij.dom),
      (leftMonoBlock T₁.label C n a).card =
        (rightMonoBlock T₂.label C n (st.labelBij.apply a ha)).card)
    (hno : ∀ C ∈ st.collections, ∀ n ∈ C.support, ∀ a ∈ st.labelBij.dom,
      (leftMonoBlock T₁.label C n a).card ≠ 1) :
    applyRule3Filter T₁ T₂ st = some st := by
  rw [applyRule3Filter_def, mapSplitOption_eq_self_of_forall _ fun C hC ↦
    applyRule3ToCollection_eq_self_of_no_singleton (hS.collections_wellFormed hC)
      (hcard C hC) (hno C hC)]; cases st; rfl

/-- `applyRule3Filter` preserves `AlgoExecInv` because `nodeBij` and `labelBij` are unchanged. -/
theorem applyRule3Filter_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hE : AlgoExecInv T₁ T₂ st)
    (h : applyRule3Filter T₁ T₂ st = some st') : AlgoExecInv T₁ T₂ st' :=
  algoExecInv_of_nodeBij_labelBij_eq hE (applyRule3Filter_nodeBij h) (applyRule3Filter_labelBij h)

private theorem mapSplitOption_rule3_struct
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) (ψf : PartialBij α₁ α₂) :
    ∀ {cs : List (Collection V₁ V₂)} {bs' cs'},
      mapSplitOption (applyRule3ToCollection T₁ T₂ ψf) cs = some (bs', cs') →
      (∀ C ∈ cs, C.WellFormed T₁.label T₂.label) →
      (cs.Pairwise fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) →
      (cs.Pairwise fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) →
      bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
        bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
        (∀ C ∈ cs', C.WellFormed T₁.label T₂.label) ∧
        (cs'.Pairwise fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) ∧
        (cs'.Pairwise fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) ∧
        (∀ B' ∈ bs', ∀ C ∈ cs', Disjoint B'.left C.leftNodes ∧ Disjoint B'.right C.rightNodes) ∧
        (∀ B' ∈ bs', ∃ C ∈ cs, B'.left ⊆ C.leftNodes ∧ B'.right ⊆ C.rightNodes) ∧
        (∀ C' ∈ cs', ∃ C ∈ cs, C'.leftNodes ⊆ C.leftNodes ∧ C'.rightNodes ⊆ C.rightNodes) ∧
        ((bs'.map Bag.left).toFinset.biUnion id ∪ cs'.foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅ =
          cs.foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅) ∧
        ((bs'.map Bag.right).toFinset.biUnion id ∪ cs'.foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅ =
          cs.foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅)
  | [], _, _, hm, _, _, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; simp
  | C :: cs, _, _, hm, hwf, hxL, hxR => by
    obtain ⟨bs, oc, restB, restC, hfx, hxs, rfl, rfl⟩ := mapSplitOption_cons_eq_some hm
    rw [List.pairwise_cons] at hxL hxR
    obtain ⟨hpwL, hpwR, hsubB, hC'p, huL, huR⟩ :=
      applyRule3ToCollection_struct (hwf C (.head _)) hfx
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9, ih10⟩ :=
      mapSplitOption_rule3_struct T₁ T₂ ψf hxs (fun C' hC' ↦ hwf C' (.tail C hC')) hxL.2 hxR.2
    refine ⟨List.pairwise_append.mpr ⟨hpwL, ih1, fun B₁ hB₁ B₂ hB₂ ↦
        let ⟨C', hC', hsub⟩ := ih7 B₂ hB₂; (hxL.1 C' hC').mono (hsubB B₁ hB₁).1 hsub.1⟩,
      List.pairwise_append.mpr ⟨hpwR, ih2, fun B₁ hB₁ B₂ hB₂ ↦
        let ⟨C', hC', hsub⟩ := ih7 B₂ hB₂; (hxR.1 C' hC').mono (hsubB B₁ hB₁).2 hsub.2⟩,
      ?_, ?_, ?_, ?_,
      fun B' hB' ↦ (List.mem_append.mp hB').elim (fun hB ↦ ⟨C, .head _, hsubB B' hB⟩)
        fun hB ↦ let ⟨C₁, hC₁, hs⟩ := ih7 B' hB; ⟨C₁, .tail C hC₁, hs⟩,
      ?_, ?_, ?_⟩
    · cases oc <;> [exact ih3; exact List.forall_mem_cons.mpr ⟨(hC'p _ rfl).1, ih3⟩]
    · cases oc <;> [exact ih4; exact List.pairwise_cons.mpr ⟨fun C' hC' ↦
        let ⟨C₁, hC₁, hs⟩ := ih8 C' hC'; (hxL.1 C₁ hC₁).mono (hC'p _ rfl).2.1 hs.1, ih4⟩]
    · cases oc <;> [exact ih5; exact List.pairwise_cons.mpr ⟨fun C' hC' ↦
        let ⟨C₁, hC₁, hs⟩ := ih8 C' hC'; (hxR.1 C₁ hC₁).mono (hC'p _ rfl).2.2.1 hs.2, ih5⟩]
    · have hrest : ∀ B' ∈ bs ++ restB, ∀ C' ∈ restC,
          Disjoint B'.left C'.leftNodes ∧ Disjoint B'.right C'.rightNodes := fun B' hB' C' hC' ↦
        (List.mem_append.mp hB').elim (fun hB ↦ let ⟨C₁, hC₁, hs⟩ := ih8 C' hC'
          ⟨(hxL.1 C₁ hC₁).mono (hsubB B' hB).1 hs.1, (hxR.1 C₁ hC₁).mono (hsubB B' hB).2 hs.2⟩)
          fun hB ↦ ih6 B' hB C' hC'
      cases oc
      · exact hrest
      · intro B' hB' C' hC'; rcases List.mem_cons.mp hC' with rfl | hC''
        · exact (List.mem_append.mp hB').elim (fun hB ↦ (hC'p C' rfl).2.2.2 B' hB)
            fun hB ↦ let ⟨C₁, hC₁, hs⟩ := ih7 B' hB
            ⟨(hxL.1 C₁ hC₁).symm.mono hs.1 (hC'p C' rfl).2.1,
             (hxR.1 C₁ hC₁).symm.mono hs.2 (hC'p C' rfl).2.2.1⟩
        · exact hrest B' hB' C' hC''
    · cases oc
      · exact fun C' hC' ↦ let ⟨C₁, hC₁, hs⟩ := ih8 C' hC'; ⟨C₁, .tail C hC₁, hs⟩
      · intro C' hC'; rcases List.mem_cons.mp hC' with rfl | hC''
        · exact ⟨C, .head _, (hC'p C' rfl).2.1, (hC'p C' rfl).2.2.1⟩
        · obtain ⟨C₁, hC₁, hs⟩ := ih8 C' hC''; exact ⟨C₁, .tail C hC₁, hs⟩
    · rw [List.map_append, List.toFinset_append, Finset.union_biUnion, List.foldr_cons, ← huL,
        ← ih9]; cases oc <;> simp only [Option.elim_none, Option.elim_some,
        Finset.union_empty, List.foldr_cons] <;> ac_rfl
    · rw [List.map_append, List.toFinset_append, Finset.union_biUnion, List.foldr_cons, ← huR,
        ← ih10]; cases oc <;> simp only [Option.elim_none, Option.elim_some,
        Finset.union_empty, List.foldr_cons] <;> ac_rfl

/-- `applyRule3Filter` preserves the global structural invariant `AlgoStructInv`. -/
theorem applyRule3Filter_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyRule3Filter T₁ T₂ st = some st') : AlgoStructInv T₁ T₂ st' := by
  obtain ⟨_, _, hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h
  obtain ⟨hpwL', hpwR', hwfC, hcpwL, hcpwR, hdisjBC', hBsub, hCsub, hmapL, hmapR⟩ :=
    mapSplitOption_rule3_struct T₁ T₂ st.labelBij hm (fun _ hC ↦ hS.collections_wellFormed hC)
      hS.collections_pairwise_left hS.collections_pairwise_right
  rw [algoStructInv_def]
  refine ⟨hS.labelBij_dom_subset, hS.labelBij_img_subset,
    List.pairwise_append.mpr ⟨hpwL', hS.bags_pairwise_left, fun B' hB' B hB ↦
      let ⟨C, hC, hsub⟩ := hBsub B' hB'
      (hS.disjoint_bag_collection hB hC).1.symm.mono_left hsub.1⟩,
    List.pairwise_append.mpr ⟨hpwR', hS.bags_pairwise_right, fun B' hB' B hB ↦
      let ⟨C, hC, hsub⟩ := hBsub B' hB'
      (hS.disjoint_bag_collection hB hC).2.symm.mono_left hsub.2⟩,
    hwfC, hcpwL, hcpwR, fun B' hB' C' hC' ↦ (List.mem_append.mp hB').elim
      (fun hB₁ ↦ hdisjBC' B' hB₁ C' hC') fun hB₁ ↦ let ⟨C, hC, hsub⟩ := hCsub C' hC'
      let hd := hS.disjoint_bag_collection hB₁ hC; ⟨hd.1.mono_right hsub.1, hd.2.mono_right hsub.2⟩,
    ?_, ?_⟩
  · rw [AlgoState.leftBlocks_biUnion_eq, List.map_append, List.toFinset_append,
      Finset.union_biUnion, Finset.union_right_comm, hmapL, Finset.union_comm,
      ← AlgoState.leftBlocks_biUnion_eq]; exact hS.leftBlocks_biUnion
  · rw [AlgoState.rightBlocks_biUnion_eq, List.map_append, List.toFinset_append,
      Finset.union_biUnion, Finset.union_right_comm, hmapR, Finset.union_comm,
      ← AlgoState.rightBlocks_biUnion_eq]; exact hS.rightBlocks_biUnion

/-- `applyRule3Filter` preserves `AlgoUniversalConsistent`. -/
theorem applyRule3Filter_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hU : AlgoUniversalConsistent T₁ T₂ st)
    (h : applyRule3Filter T₁ T₂ st = some st') : AlgoUniversalConsistent T₁ T₂ st' := by
  rw [algoUniversalConsistent_def]; refine ⟨applyRule3Filter_structInv hU.structInv h, ?_⟩
  obtain ⟨_, _, hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h
  obtain ⟨_, hmemB, hmemC⟩ := mapSplitOption_mem_iff _ hm
  intro φ; have hcons := hU.consistent φ; rw [algoConsistent_def]
  refine ⟨hcons.nodeBij_extendsBy, hcons.labelExtendsBy, fun B' hB' ↦ ?_, fun C' hC' ↦ ?_⟩
  · rcases List.mem_append.mp hB' with hB₁ | hB₁
    · obtain ⟨C, hC, _, _, hfx, hB'mem⟩ := (hmemB B').mp hB₁
      obtain ⟨_, _, hfx₀, hconsB, _⟩ := applyRule3ToCollection_consistent
        (hcons.collections_consistentWith hC) hcons.labelExtendsBy hU.structInv.labelBij_dom_subset
      rcases Prod.mk.injEq .. |>.mp (Option.some.inj (hfx.symm.trans hfx₀)) with ⟨rfl, _⟩
      exact hconsB B' hB'mem
    · exact hcons.bags_consistentWith hB₁
  · obtain ⟨C, hC, _, hfx⟩ := (hmemC C').mp hC'
    obtain ⟨_, _, hfx₀, _, hconsC⟩ := applyRule3ToCollection_consistent
      (hcons.collections_consistentWith hC) hcons.labelExtendsBy hU.structInv.labelBij_dom_subset
    rcases Prod.mk.injEq .. |>.mp (Option.some.inj (hfx.symm.trans hfx₀)) with ⟨_, rfl⟩
    exact hconsC C' rfl

/-- Refutation soundness: if `applyRule3Filter T₁ T₂ st = none` on a universally consistent state,
then `¬CipherIso T₁ T₂`. -/
theorem not_cipherIso_of_applyRule3Filter_eq_none {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hnone : applyRule3Filter T₁ T₂ st = none) : ¬CipherIso T₁ T₂ := by
  refine hU.not_cipherIso_of_not_consistent fun φ hC ↦ ?_
  obtain ⟨C, hCmem, hCnone⟩ := applyRule3Filter_eq_none_iff.mp hnone
  obtain ⟨_, _, hsome, _, _⟩ := applyRule3ToCollection_consistent
    (hC.collections_consistentWith hCmem) hC.labelExtendsBy hU.structInv.labelBij_dom_subset
  simp [hsome] at hCnone

theorem applyRule3Filter_totalCollectionBlocks_add {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyRule3Filter T₁ T₂ st = some st') :
    st'.totalCollectionBlocks + st'.bags.length = st.totalCollectionBlocks + st.bags.length := by
  obtain ⟨_, _, hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h
  have hsum := mapSplitOption_totalBlocks_add_length (applyRule3ToCollection T₁ T₂ st.labelBij)
    Collection.totalBlocks hm fun _ _ _ _ hfx ↦ applyRule3ToCollection_totalBlocks_add hfx
  simp only [AlgoState.totalCollectionBlocks_def, List.length_append] at hsum ⊢; omega

theorem applyRule3Filter_bags_length_le {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st') :
    st.bags.length ≤ st'.bags.length := by
  obtain ⟨_, _, _, rfl⟩ := applyRule3Filter_eq_some_iff.mp h; simp

theorem applyRule3Filter_totalCollectionBlocks_le {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyRule3Filter T₁ T₂ st = some st') :
    st'.totalCollectionBlocks ≤ st.totalCollectionBlocks := by
  have := applyRule3Filter_totalCollectionBlocks_add h
  have := applyRule3Filter_bags_length_le h; omega

theorem applyRule3Filter_totalCollectionBlocks_lt_of_bags_ne {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyRule3Filter T₁ T₂ st = some st') (hne : st'.bags ≠ st.bags) :
    st'.totalCollectionBlocks < st.totalCollectionBlocks := by
  obtain ⟨bs', _, _, rfl⟩ := applyRule3Filter_eq_some_iff.mp h
  have hpos : 0 < bs'.length := List.length_pos_iff.mpr fun h0 ↦ hne (by simp [h0])
  have hadd := applyRule3Filter_totalCollectionBlocks_add h
  dsimp only at hadd; rw [List.length_append] at hadd; omega

theorem applyRule3Filter_eq_self_iff_bags_eq {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyRule3Filter T₁ T₂ st = some st') : st' = st ↔ st'.bags = st.bags := by
  refine ⟨fun heq ↦ congrArg AlgoState.bags heq, fun hbags ↦ ?_⟩
  obtain ⟨bs', cs', hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h
  have hbs0 : bs' = [] := List.length_eq_zero_iff.mp <| by
    have hl := congrArg List.length hbags; rw [List.length_append] at hl; omega
  subst hbs0
  have hcs := mapSplitOption_eq_self_of_bags_nil (applyRule3ToCollection T₁ T₂ st.labelBij) hm
    fun C hC oc hfx ↦ applyRule3ToCollection_eq_self_of_bags_nil (hS.collections_wellFormed hC) hfx
  subst hcs; cases st; rfl

theorem applyRule3Filter_totalCollectionBlocks_lt {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyRule3Filter T₁ T₂ st = some st') (hne : st' ≠ st) :
    st'.totalCollectionBlocks < st.totalCollectionBlocks :=
  applyRule3Filter_totalCollectionBlocks_lt_of_bags_ne h
    (mt (applyRule3Filter_eq_self_iff_bags_eq hS h).mpr hne)

theorem applyRule3Filter_idempotent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule3Filter T₁ T₂ st = some st') :
    applyRule3Filter T₁ T₂ st' = some st' := by
  obtain ⟨_, _, hm, rfl⟩ := applyRule3Filter_eq_some_iff.mp h
  rw [applyRule3Filter]; simp [mapSplitOption_eq_nil_self_of_forall
    (applyRule3ToCollection T₁ T₂ st.labelBij) (applyRule3ToCollection T₁ T₂ st.labelBij) hm
    fun _ _ _ _ hfx ↦ applyRule3ToCollection_self_of_some hfx]

end ApplyRule3Filter
end Rule3Collection
end Papers.arxiv_2105_05685
