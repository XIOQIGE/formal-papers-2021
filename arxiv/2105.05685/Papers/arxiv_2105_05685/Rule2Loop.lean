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

public import Papers.arxiv_2105_05685.Rule3Filter
import Mathlib.Tactic

/-!
# Operational Deduction Rule 2 (`\textsc{Rule2}`)

Formalizes Operational Deduction Rule 2 (`splitSingletonCollection`,
`searchSpaceCard_deductionRule2_state`, `applyRule2Step`, `applyRule2Loop`), its structural,
universal-consistency, and execution-invariant preservation, refutation soundness, and saturation
(`applyRule2Loop_no_singleton`) for Sections 3.2, 3.4, and 4.2 of Florian Ingels and Romain
Azaïs, *"Isomorphic unordered labeled trees up to substitution ciphering"* (`arXiv:2105.05685v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.splitSingletonCollection` (with `_def`, `_nil`, `_cons`,
  `_eq_none_iff`, `_ne_none_iff`, `_eq_some`, `_eq_some_iff`, and concrete evaluation helpers),
  `Papers.arxiv_2105_05685.searchSpaceCard_deductionRule2_state`
- `Papers.arxiv_2105_05685.applyRule2Pre` (with `_def`, `_eq_some_iff`, `_eq_none_iff`,
  `_ne_none_iff`, `_nodeBij`, `_labelBij`, `_bags`, `_collections`,
  `_totalCollectionBlocks_add`, concrete monochromatic evaluation lemmas, and invariants)
- `Papers.arxiv_2105_05685.applyRule2Step` (with `_def`, `_eq_some_none_iff`,
  `_eq_some_none_of_split_none`, `_collections_nil`, `_of_split_some`, `_eq_some_some_iff`,
  `_eq_none_iff`, `_totalCollectionBlocks_lt`, `_nodeBij`, `_labelBij`, `_bags`, `_collections`,
  concrete monochromatic step lemmas, invariants, and refutation soundness)
- `Papers.arxiv_2105_05685.applyRule2Loop` (with `_def`, `_eq_self_of_step_some_none`,
  `_eq_self_of_split_none`, `_eq_self_of_no_singleton`, `_collections_nil`, `_step`,
  `_eq_none_of_step_none`, invariants, refutation soundness, and saturation
  `applyRule2Loop_no_singleton`)

## Source correspondence

Corresponds to `article.tex`:
- Section 3.2 (`ss:bags`, `rule:collection`, lines 698–700) & Section 3.4 (`ss:preprocessing`,
  line 768): `splitSingletonCollection`, `applyRule2Step`, `applyRule2Loop`, and saturation
  `applyRule2Loop_no_singleton`.
- Section 4.2 (`ss:exp`, line 813): `searchSpaceCard_deductionRule2_state`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. Private List, Execution-Invariant, and `eraseLevel` Helpers -/

private theorem foldr_union_append {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (xs ys : List α) : (xs ++ ys).foldr (fun x acc ↦ f x ∪ acc) ∅ =
      xs.foldr (fun x acc ↦ f x ∪ acc) ∅ ∪ ys.foldr (fun x acc ↦ f x ∪ acc) ∅ := by
  ext y; simp only [Finset.mem_union, mem_foldr_union_iff, List.mem_append]; aesop

private theorem algoExecInv_extBijExtend_label {V₁ V₂ α₁ α₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [DecidableEq α₁] [DecidableEq α₂] {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (hE : AlgoExecInv T₁ T₂ st) {a : α₁} {b : α₂}
    (hLab : extBijPred a b st.labelBij) (bs : List (Bag V₁ V₂)) (cs : List (Collection V₁ V₂)) :
    AlgoExecInv T₁ T₂ ⟨st.nodeBij, extBijExtend a b st.labelBij hLab, bs, cs⟩ := by
  rw [algoExecInv_def] at hE ⊢
  refine ⟨fun u hu ↦ ?_, hE.2⟩
  obtain ⟨hla, heq⟩ := hE.1 u hu
  have hla' : T₁.label u ∈ (extBijExtend a b st.labelBij hLab).dom :=
    extBijExtend_dom a b st.labelBij hLab ▸ Finset.mem_insert_of_mem hla
  exact ⟨hla', by
    change (extBijExtend a b st.labelBij hLab).apply (T₁.label u) hla' = _
    rw [extBijExtend_apply_of_mem a b st.labelBij hLab hla hla', heq]⟩

private theorem eraseLevel_leftBlocks_eq {V₁ V₂ : Type*} [DecidableEq V₁]
    (C : Collection V₁ V₂) {n : ℕ} {P : Finset V₁} (hL : (C.level n).left = {P}) :
    (C.eraseLevel n).leftBlocks = C.leftBlocks.erase P := by
  have hP : P ∈ (C.level n).left := hL ▸ Finset.mem_singleton_self P
  ext B; simp only [Collection.mem_leftBlocks_iff, Finset.mem_erase, C.eraseLevel_support]
  refine ⟨fun ⟨k, hk, hBk⟩ ↦ ?_, fun ⟨hBP, k, hk, hBk⟩ ↦ ?_⟩
  · rw [C.eraseLevel_level_of_ne hk.1] at hBk
    refine ⟨fun hBP ↦ hk.1 ?_, k, hk.2, hBk⟩
    rw [← (C.level k).card_left_mem B hBk, hBP, (C.level n).card_left_mem P hP]
  · have hkn : k ≠ n := fun h ↦ hBP (Finset.mem_singleton.mp (hL ▸ h ▸ hBk))
    exact ⟨k, ⟨hkn, hk⟩, by rwa [C.eraseLevel_level_of_ne hkn]⟩

private theorem eraseLevel_rightBlocks_eq {V₁ V₂ : Type*} [DecidableEq V₂]
    (C : Collection V₁ V₂) {n : ℕ} {Q : Finset V₂} (hR : (C.level n).right = {Q}) :
    (C.eraseLevel n).rightBlocks = C.rightBlocks.erase Q := by
  have hQ : Q ∈ (C.level n).right := hR ▸ Finset.mem_singleton_self Q
  ext B; simp only [Collection.mem_rightBlocks_iff, Finset.mem_erase, C.eraseLevel_support]
  refine ⟨fun ⟨k, hk, hBk⟩ ↦ ?_, fun ⟨hBQ, k, hk, hBk⟩ ↦ ?_⟩
  · rw [C.eraseLevel_level_of_ne hk.1] at hBk
    refine ⟨fun hBQ ↦ hk.1 ?_, k, hk.2, hBk⟩
    rw [← (C.level k).card_right_mem B hBk, hBQ, (C.level n).card_right_mem Q hQ]
  · have hkn : k ≠ n := fun h ↦ hBQ (Finset.mem_singleton.mp (hR ▸ h ▸ hBk))
    exact ⟨k, ⟨hkn, hk⟩, by rwa [C.eraseLevel_level_of_ne hkn]⟩

private theorem biUnion_erase_eq_sdiff {X : Type*} [DecidableEq X] (blocks : Finset (Finset X))
    {P : Finset X} (hP : P ∈ blocks) (hpw : (blocks : Set (Finset X)).Pairwise Disjoint) :
    (blocks.erase P).biUnion id = blocks.biUnion id \ P := by
  ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨fun ⟨B, ⟨hne, hB⟩, hx⟩ ↦ ⟨⟨B, hB, hx⟩, Finset.disjoint_left.mp (hpw hB hP hne) hx⟩,
    fun ⟨⟨B, hB, hx⟩, hxP⟩ ↦ ⟨B, ⟨fun h ↦ hxP (h ▸ hx), hB⟩, hx⟩⟩

private theorem eraseLevel_wellFormed {V₁ V₂ α₁ α₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {C : Collection V₁ V₂} (hWF : C.WellFormed l₁ l₂)
    {n : ℕ} {P : Finset V₁} {Q : Finset V₂} (hL : (C.level n).left = {P})
    (hR : (C.level n).right = {Q}) (hsup : (C.eraseLevel n).support.Nonempty) :
    (C.eraseLevel n).WellFormed l₁ l₂ := by
  rw [Collection.wellFormed_def]
  refine ⟨hsup, fun k hk ↦ ?_, hWF.wellLabeled.eraseLevel n,
    hWF.pairwise_leftBlocks.mono (Finset.coe_subset.mpr (eraseLevel_leftBlocks_eq C hL ▸
      Finset.erase_subset ..)),
    hWF.pairwise_rightBlocks.mono (Finset.coe_subset.mpr (eraseLevel_rightBlocks_eq C hR ▸
      Finset.erase_subset ..))⟩
  rw [C.eraseLevel_support, Finset.mem_erase] at hk; rw [C.eraseLevel_count_of_ne hk.1]
  exact ⟨hWF.pos_of_mem_support hk.2, hWF.count_pos_of_mem_support hk.2⟩

/-! ### 1. Operational Deduction Rule 2 (`rule:collection`, `article.tex:698–700, 768`) -/

section OperationalRule2

variable {V₁ V₂ α₁ α₂ : Type*}

/-- Locate the first collection in `cols` containing a positive-size singleton level `#C(n) = 1`. -/
noncomputable def splitSingletonCollection :
    List (Collection V₁ V₂) →
      Option (List (Collection V₁ V₂) × Collection V₁ V₂ × ℕ × List (Collection V₁ V₂))
  | [] => none
  | C :: cs =>
    let s := C.support.filter fun n ↦ 0 < n ∧ C.count n = 1
    if hne : s.Nonempty then some ([], C, Classical.choose hne, cs)
    else match splitSingletonCollection cs with
      | none => none
      | some (before, C₀, n, after) => some (C :: before, C₀, n, after)

theorem splitSingletonCollection_def (cols : List (Collection V₁ V₂)) :
    splitSingletonCollection cols =
      match cols with
      | [] => none
      | C :: cs =>
        let s := C.support.filter fun n ↦ 0 < n ∧ C.count n = 1
        if hne : s.Nonempty then some ([], C, Classical.choose hne, cs)
        else match splitSingletonCollection cs with
          | none => none
          | some (before, C₀, n, after) => some (C :: before, C₀, n, after) :=
  splitSingletonCollection.eq_def cols

@[simp] theorem splitSingletonCollection_nil :
    splitSingletonCollection ([] : List (Collection V₁ V₂)) = none := by
  rw [splitSingletonCollection_def]

theorem splitSingletonCollection_cons (C : Collection V₁ V₂) (cs : List (Collection V₁ V₂)) :
    splitSingletonCollection (C :: cs) =
      if hne : (C.support.filter fun n ↦ 0 < n ∧ C.count n = 1).Nonempty then
        some ([], C, Classical.choose hne, cs)
      else match splitSingletonCollection cs with
        | none => none
        | some (before, C₀, n, after) => some (C :: before, C₀, n, after) := by
  rw [splitSingletonCollection_def]

/-- Exact characterization of when `splitSingletonCollection cols = none`. -/
theorem splitSingletonCollection_eq_none_iff :
    ∀ {cols : List (Collection V₁ V₂)},
      splitSingletonCollection cols = none ↔
        ∀ C ∈ cols, ∀ n ∈ C.support, ¬(0 < n ∧ C.count n = 1)
  | [] => by simp
  | C :: cs => by
    rw [splitSingletonCollection_cons]
    by_cases hne : (C.support.filter fun n ↦ 0 < n ∧ C.count n = 1).Nonempty
    · rw [dite_eq_left hne]
      exact ⟨fun h ↦ (Option.some_ne_none _ h).elim, fun hall ↦ by
        obtain ⟨n, hn⟩ := hne; rw [Finset.mem_filter] at hn
        exact (hall C List.mem_cons_self n hn.1 hn.2).elim⟩
    · rw [dite_eq_right hne]
      have hC : ∀ n ∈ C.support, ¬(0 < n ∧ C.count n = 1) := fun n hn hcond ↦
        hne ⟨n, Finset.mem_filter.mpr ⟨hn, hcond⟩⟩
      cases hcs : splitSingletonCollection cs with
      | none => exact ⟨fun _ ↦ List.forall_mem_cons.mpr
          ⟨hC, (splitSingletonCollection_eq_none_iff (cols := cs)).mp hcs⟩, fun _ ↦ rfl⟩
      | some _ => exact ⟨fun h ↦ (Option.some_ne_none _ h).elim, fun hall ↦ by
          have := (splitSingletonCollection_eq_none_iff (cols := cs)).mpr
            (List.forall_mem_cons.mp hall).2
          simp [this] at hcs⟩

theorem splitSingletonCollection_ne_none_iff {cols : List (Collection V₁ V₂)} :
    splitSingletonCollection cols ≠ none ↔
      ∃ C ∈ cols, ∃ n ∈ C.support, 0 < n ∧ C.count n = 1 := by
  rw [ne_eq, splitSingletonCollection_eq_none_iff]; push Not; rfl

/-- Exact characterization of `splitSingletonCollection cols = some (before, C, n, after)`. -/
theorem splitSingletonCollection_eq_some_iff :
    ∀ {cols before after : List (Collection V₁ V₂)} {C : Collection V₁ V₂} {n : ℕ},
      splitSingletonCollection cols = some (before, C, n, after) ↔
        cols = before ++ C :: after ∧
        (∀ C₀ ∈ before, ∀ k ∈ C₀.support, ¬(0 < k ∧ C₀.count k = 1)) ∧
        ∃ hne : (C.support.filter fun k ↦ 0 < k ∧ C.count k = 1).Nonempty,
          n = Classical.choose hne
  | [], _, _, _, _ => by simp
  | C₀ :: cs, [], after, C, n => by
    rw [splitSingletonCollection_cons]
    by_cases hne : (C₀.support.filter fun k ↦ 0 < k ∧ C₀.count k = 1).Nonempty
    · rw [dite_eq_left hne, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨by rintro ⟨_, rfl, rfl, rfl⟩; exact ⟨rfl, by simp, hne, rfl⟩,
        by rintro ⟨hcols, _, _, rfl⟩; rcases List.cons.inj hcols with ⟨rfl, rfl⟩; simp⟩
    · rw [dite_eq_right hne]
      exact ⟨fun h ↦ by cases hcs : splitSingletonCollection cs <;> simp [hcs] at h,
        fun ⟨hcols, _, hne', _⟩ ↦ (hne ((List.cons.inj hcols).1 ▸ hne')).elim⟩
  | C₀ :: cs, B :: bef, after, C, n => by
    rw [splitSingletonCollection_cons]
    by_cases hne : (C₀.support.filter fun k ↦ 0 < k ∧ C₀.count k = 1).Nonempty
    · rw [dite_eq_left hne]
      refine ⟨fun h ↦ by simp at h, fun ⟨hcols, hbef, _⟩ ↦ False.elim ?_⟩
      obtain ⟨k, hk⟩ := hne; rw [Finset.mem_filter] at hk
      exact hbef _ ((List.cons.inj hcols).1 ▸ List.mem_cons_self) k hk.1 hk.2
    · rw [dite_eq_right hne]
      have hC₀ : ∀ k ∈ C₀.support, ¬(0 < k ∧ C₀.count k = 1) := fun k hk hc ↦
        hne ⟨k, Finset.mem_filter.mpr ⟨hk, hc⟩⟩
      constructor
      · intro h; cases hcs : splitSingletonCollection cs with
        | none => simp [hcs] at h
        | some res =>
          rcases res with ⟨b', C', n', a'⟩
          simp only [hcs, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hB, rfl, rfl, rfl⟩; rcases List.cons.inj hB with ⟨rfl, rfl⟩
          obtain ⟨hc, hb, hne', hn⟩ := (splitSingletonCollection_eq_some_iff (cols := cs)).mp hcs
          exact ⟨by rw [hc]; rfl, List.forall_mem_cons.mpr ⟨hC₀, hb⟩, hne', hn⟩
      · rintro ⟨hcols, hbef, hne', hn⟩; rcases List.cons.inj hcols with ⟨rfl, hcs_eq⟩
        simp [(splitSingletonCollection_eq_some_iff (cols := cs)).mpr
          ⟨hcs_eq, (List.forall_mem_cons.mp hbef).2, hne', hn⟩]

theorem splitSingletonCollection_eq_some :
    ∀ {cols before after : List (Collection V₁ V₂)} {C : Collection V₁ V₂} {n : ℕ},
      splitSingletonCollection cols = some (before, C, n, after) →
      cols = before ++ C :: after ∧ n ∈ C.support ∧ 0 < n ∧ C.count n = 1
  | _, _, _, _, _, h => by
    obtain ⟨hcols, _, hne, rfl⟩ := splitSingletonCollection_eq_some_iff.mp h
    have hspec := Finset.mem_filter.mp (Classical.choose_spec hne)
    exact ⟨hcols, hspec.1, hspec.2.1, hspec.2.2⟩

/-- Concrete evaluation step when the head collection `C` has no positive-size singleton level. -/
theorem splitSingletonCollection_cons_of_no_singleton {C : Collection V₁ V₂}
    (hno : ∀ n ∈ C.support, ¬(0 < n ∧ C.count n = 1)) (cs : List (Collection V₁ V₂)) :
    splitSingletonCollection (C :: cs) =
      match splitSingletonCollection cs with
      | none => none
      | some (before, C₀, n, after) => some (C :: before, C₀, n, after) := by
  rw [splitSingletonCollection_cons, dite_eq_right fun ⟨n, hn⟩ ↦
    let h := Finset.mem_filter.mp hn; hno n h.1 h.2]

/-- Concrete evaluation step when the head collection `C` has a unique positive-size singleton
level `n`. -/
theorem splitSingletonCollection_cons_of_unique {C : Collection V₁ V₂} {n : ℕ}
    (hn : n ∈ C.support) (hpos : 0 < n) (hcnt : C.count n = 1)
    (huniq : ∀ k ∈ C.support, 0 < k → C.count k = 1 → k = n)
    (cs : List (Collection V₁ V₂)) :
    splitSingletonCollection (C :: cs) = some ([], C, n, cs) := by
  have hne : (C.support.filter fun k ↦ 0 < k ∧ C.count k = 1).Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨hn, hpos, hcnt⟩⟩
  have hsp := Finset.mem_filter.mp (Classical.choose_spec hne)
  rw [splitSingletonCollection_cons, dite_eq_left hne, huniq _ hsp.1 hsp.2.1 hsp.2.2]

/-- Locate a collection `C` with a unique positive-size singleton level `n` past a prefix `before`
containing no positive-size singleton levels. -/
theorem splitSingletonCollection_eq_some_of_unique
    {cols before after : List (Collection V₁ V₂)} {C : Collection V₁ V₂} {n : ℕ}
    (hcols : cols = before ++ C :: after)
    (hbef : ∀ C₀ ∈ before, ∀ k ∈ C₀.support, ¬(0 < k ∧ C₀.count k = 1))
    (hn : n ∈ C.support) (hpos : 0 < n) (hcnt : C.count n = 1)
    (huniq : ∀ k ∈ C.support, 0 < k → C.count k = 1 → k = n) :
    splitSingletonCollection cols = some (before, C, n, after) := by
  have hne : (C.support.filter fun k ↦ 0 < k ∧ C.count k = 1).Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨hn, hpos, hcnt⟩⟩
  have hsp := Finset.mem_filter.mp (Classical.choose_spec hne)
  exact splitSingletonCollection_eq_some_iff.mpr
    ⟨hcols, hbef, hne, (huniq _ hsp.1 hsp.2.1 hsp.2.2).symm⟩

private theorem searchSpaceCard_perm_collections_aux (bags : List (Bag V₁ V₂))
    {cols₁ cols₂ : List (Collection V₁ V₂)} (h : cols₁.Perm cols₂) :
    searchSpaceCard bags cols₁ = searchSpaceCard bags cols₂ := by
  rw [searchSpaceCard_def, searchSpaceCard_def, (h.map Collection.searchCard).prod_eq]

/-- Search-space cardinality invariance for converting `#C(n) = 1` at `before ++ C :: after`. -/
theorem searchSpaceCard_deductionRule2_state {B : Bag V₁ V₂} {C : Collection V₁ V₂} {n : ℕ}
    (hB : B.size = n) (h1 : C.count n = 1)
    (bags : List (Bag V₁ V₂)) (before after : List (Collection V₁ V₂)) :
    searchSpaceCard (B :: bags)
        (before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
          after) =
      searchSpaceCard bags (before ++ C :: after) := by
  have hmain := searchSpaceCard_deductionRule2 hB h1 bags (before ++ after)
  rw [← searchSpaceCard_perm_collections_aux (B :: bags) List.perm_middle,
    ← searchSpaceCard_perm_collections_aux bags List.perm_middle] at hmain
  split_ifs with hne
  · simpa using hmain
  · have hcard1 : (C.eraseLevel n).searchCard = 1 := by
      rw [Collection.searchCard_def, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
    rw [← hmain, searchSpaceCard_def, searchSpaceCard_def]; simp [hcard1]

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

/-- Pre-step of Deduction Rule 2 on a located singleton level `#C(n) = 1`: convert the unique
block pair `(P, Q)` at `C.level n` into a new bag, extend `st.labelBij` by a label pair from
`(P, Q)`, and replace `C` with `C.eraseLevel n` if nonempty. -/
noncomputable def applyRule2Pre (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) (before : List (Collection V₁ V₂)) (C : Collection V₁ V₂)
    (n : ℕ) (after : List (Collection V₁ V₂)) (hpos : 0 < n) (hcnt : C.count n = 1) :
    Option (AlgoState V₁ V₂ α₁ α₂) :=
  have hcnt' : (C.level n).count = 1 := C.count_def n ▸ hcnt
  have hLpos : 0 < (C.level n).left.card :=
    CollectionLevel.count_def _ ▸ hcnt' ▸ Nat.one_pos
  have hRpos : 0 < (C.level n).right.card := (C.level n).card_eq ▸ hLpos
  let P := Classical.choose (Finset.card_pos.mp hLpos)
  have hP : P ∈ (C.level n).left := Classical.choose_spec (Finset.card_pos.mp hLpos)
  let Q := Classical.choose (Finset.card_pos.mp hRpos)
  have hQ : Q ∈ (C.level n).right := Classical.choose_spec (Finset.card_pos.mp hRpos)
  have hPne : P.Nonempty := Finset.card_pos.mp ((C.level n).card_left_mem P hP ▸ hpos)
  have hQne : Q.Nonempty := Finset.card_pos.mp ((C.level n).card_right_mem Q hQ ▸ hpos)
  have hcard : P.card = Q.card :=
    ((C.level n).card_left_mem P hP).trans ((C.level n).card_right_mem Q hQ).symm
  let a := T₁.label (Classical.choose hPne)
  let b := T₂.label (Classical.choose hQne)
  if hLab : extBijPred a b st.labelBij then
    let Bnew : Bag V₁ V₂ := ⟨P, Q, hPne, hcard⟩
    let C' := C.eraseLevel n
    let remCols := if C'.support.Nonempty then [C'] else []
    some ⟨st.nodeBij, extBijExtend a b st.labelBij hLab,
      Bnew :: st.bags, before ++ remCols ++ after⟩
  else none

/-- Definitional unfolding of `applyRule2Pre`. -/
theorem applyRule2Pre_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) (before : List (Collection V₁ V₂)) (C : Collection V₁ V₂)
    (n : ℕ) (after : List (Collection V₁ V₂)) (hpos : 0 < n) (hcnt : C.count n = 1) :
    applyRule2Pre T₁ T₂ st before C n after hpos hcnt =
      have hcnt' : (C.level n).count = 1 := C.count_def n ▸ hcnt
      have hLpos : 0 < (C.level n).left.card := CollectionLevel.count_def _ ▸ hcnt' ▸ Nat.one_pos
      have hRpos : 0 < (C.level n).right.card := (C.level n).card_eq ▸ hLpos
      let P := Classical.choose (Finset.card_pos.mp hLpos)
      have hP : P ∈ (C.level n).left := Classical.choose_spec (Finset.card_pos.mp hLpos)
      let Q := Classical.choose (Finset.card_pos.mp hRpos)
      have hQ : Q ∈ (C.level n).right := Classical.choose_spec (Finset.card_pos.mp hRpos)
      have hPne : P.Nonempty := Finset.card_pos.mp ((C.level n).card_left_mem P hP ▸ hpos)
      have hQne : Q.Nonempty := Finset.card_pos.mp ((C.level n).card_right_mem Q hQ ▸ hpos)
      have hcard : P.card = Q.card :=
        ((C.level n).card_left_mem P hP).trans ((C.level n).card_right_mem Q hQ).symm
      let a := T₁.label (Classical.choose hPne)
      let b := T₂.label (Classical.choose hQne)
      if hLab : extBijPred a b st.labelBij then
        some ⟨st.nodeBij, extBijExtend a b st.labelBij hLab, ⟨P, Q, hPne, hcard⟩ :: st.bags,
          before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
            after⟩
      else none := by rw [applyRule2Pre]

private theorem finset_choose_congr {α : Type*} {p q : Finset α} (hpq : p = q)
    (hp : p.Nonempty) (hq : q.Nonempty) : Classical.choose hp = Classical.choose hq := by
  subst hpq; rfl

private theorem extBijExtend_congr_eq {E F : Type*} [DecidableEq E] [DecidableEq F]
    {a₁ a₂ : E} {b₁ b₂ : F} (ha : a₁ = a₂) (hb : b₁ = b₂) {ψ : PartialBij E F}
    (h₁ : extBijPred a₁ b₁ ψ) (h₂ : extBijPred a₂ b₂ ψ) :
    extBijExtend a₁ b₁ ψ h₁ = extBijExtend a₂ b₂ ψ h₂ := by subst ha hb; rfl

private theorem applyRule2Pre_eq_aux (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) (before : List (Collection V₁ V₂)) (C : Collection V₁ V₂)
    (n : ℕ) (after : List (Collection V₁ V₂)) (hpos : 0 < n) (hcnt : C.count n = 1)
    {P : Finset V₁} {Q : Finset V₂} (hL : (C.level n).left = {P})
    (hR : (C.level n).right = {Q}) (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (hcard : P.card = Q.card) :
    applyRule2Pre T₁ T₂ st before C n after hpos hcnt =
      if hLab : extBijPred (T₁.label (Classical.choose hPne))
          (T₂.label (Classical.choose hQne)) st.labelBij then
        some ⟨st.nodeBij, extBijExtend (T₁.label (Classical.choose hPne))
            (T₂.label (Classical.choose hQne)) st.labelBij hLab,
          ⟨P, Q, hPne, hcard⟩ :: st.bags,
          before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
            after⟩
      else none := by
  have hLpos : 0 < (C.level n).left.card :=
    CollectionLevel.count_def _ ▸ (C.count_def n ▸ hcnt) ▸ Nat.one_pos
  have hRpos : 0 < (C.level n).right.card := (C.level n).card_eq ▸ hLpos
  set P₀ := Classical.choose (Finset.card_pos.mp hLpos)
  set Q₀ := Classical.choose (Finset.card_pos.mp hRpos)
  have hP₀ : P₀ ∈ (C.level n).left := Classical.choose_spec (Finset.card_pos.mp hLpos)
  have hQ₀ : Q₀ ∈ (C.level n).right := Classical.choose_spec (Finset.card_pos.mp hRpos)
  have hP₀ne : P₀.Nonempty := Finset.card_pos.mp ((C.level n).card_left_mem P₀ hP₀ ▸ hpos)
  have hQ₀ne : Q₀.Nonempty := Finset.card_pos.mp ((C.level n).card_right_mem Q₀ hQ₀ ▸ hpos)
  have hPeq : P₀ = P := Finset.mem_singleton.mp (hL ▸ hP₀)
  have hQeq : Q₀ = Q := Finset.mem_singleton.mp (hR ▸ hQ₀)
  have ha := congrArg T₁.label (finset_choose_congr hPeq hP₀ne hPne)
  have hb := congrArg T₂.label (finset_choose_congr hQeq hQ₀ne hQne)
  rw [applyRule2Pre_def]; dsimp only
  by_cases hLab : extBijPred (T₁.label (Classical.choose hPne))
      (T₂.label (Classical.choose hQne)) st.labelBij
  · have hLab₀ : extBijPred (T₁.label (Classical.choose hP₀ne))
        (T₂.label (Classical.choose hQ₀ne)) st.labelBij := ha ▸ hb ▸ hLab
    rw [dite_eq_left hLab₀, dite_eq_left hLab]
    exact congrArg some (AlgoState.ext rfl (extBijExtend_congr_eq ha hb hLab₀ hLab)
      (congrArg (· :: st.bags) (Bag.ext hPeq hQeq)) rfl)
  · rw [dite_eq_right (fun h ↦ hLab (ha ▸ hb ▸ h)), dite_eq_right hLab]

private theorem applyRule2Pre_eq_default (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) (before : List (Collection V₁ V₂)) (C : Collection V₁ V₂)
    (n : ℕ) (after : List (Collection V₁ V₂)) (hpos : 0 < n) (hcnt : C.count n = 1) :
    ∃ (P₀ : Finset V₁) (Q₀ : Finset V₂) (hP₀ne : P₀.Nonempty) (hQ₀ne : Q₀.Nonempty)
      (hcard₀ : P₀.card = Q₀.card),
      (C.level n).left = {P₀} ∧ (C.level n).right = {Q₀} ∧
      applyRule2Pre T₁ T₂ st before C n after hpos hcnt =
        if hLab : extBijPred (T₁.label (Classical.choose hP₀ne))
            (T₂.label (Classical.choose hQ₀ne)) st.labelBij then
          some ⟨st.nodeBij, extBijExtend (T₁.label (Classical.choose hP₀ne))
              (T₂.label (Classical.choose hQ₀ne)) st.labelBij hLab,
            ⟨P₀, Q₀, hP₀ne, hcard₀⟩ :: st.bags,
            before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
              after⟩
        else none := by
  obtain ⟨P₀, Q₀, hL₀, hR₀⟩ := (CollectionLevel.count_eq_one_iff (C.level n)).mp
    (C.count_def n ▸ hcnt)
  have hP₀ne : P₀.Nonempty := Finset.card_pos.mp
    ((C.level n).card_left_mem P₀ (hL₀ ▸ Finset.mem_singleton_self P₀) ▸ hpos)
  have hQ₀ne : Q₀.Nonempty := Finset.card_pos.mp
    ((C.level n).card_right_mem Q₀ (hR₀ ▸ Finset.mem_singleton_self Q₀) ▸ hpos)
  have hcard₀ : P₀.card = Q₀.card :=
    ((C.level n).card_left_mem P₀ (hL₀ ▸ Finset.mem_singleton_self P₀)).trans
      ((C.level n).card_right_mem Q₀ (hR₀ ▸ Finset.mem_singleton_self Q₀)).symm
  exact ⟨P₀, Q₀, hP₀ne, hQ₀ne, hcard₀, hL₀, hR₀,
    applyRule2Pre_eq_aux T₁ T₂ st before C n after hpos hcnt hL₀ hR₀ hP₀ne hQ₀ne hcard₀⟩

/-- Exact characterization of `applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁`. -/
theorem applyRule2Pre_eq_some_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st₁ : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1} :
    applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁ ↔
      ∃ (P : Finset V₁) (Q : Finset V₂) (hPne : P.Nonempty) (hcard : P.card = Q.card)
        (hQne : Q.Nonempty), (C.level n).left = {P} ∧ (C.level n).right = {Q} ∧
        ∃ hLab : extBijPred (T₁.label (Classical.choose hPne))
            (T₂.label (Classical.choose hQne)) st.labelBij,
          st₁ = ⟨st.nodeBij, extBijExtend (T₁.label (Classical.choose hPne))
              (T₂.label (Classical.choose hQne)) st.labelBij hLab,
            ⟨P, Q, hPne, hcard⟩ :: st.bags,
            before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
              after⟩ := by
  obtain ⟨P₀, Q₀, hP₀ne, hQ₀ne, hcard₀, hL₀, hR₀, heq⟩ :=
    applyRule2Pre_eq_default T₁ T₂ st before C n after hpos hcnt
  rw [heq]; constructor
  · intro h
    by_cases hLab : extBijPred (T₁.label (Classical.choose hP₀ne))
        (T₂.label (Classical.choose hQ₀ne)) st.labelBij
    · rw [dite_eq_left hLab, Option.some.injEq] at h
      exact ⟨P₀, Q₀, hP₀ne, hcard₀, hQ₀ne, hL₀, hR₀, hLab, h.symm⟩
    · rw [dite_eq_right hLab] at h; cases h
  · rintro ⟨P, Q, _, _, _, hL, hR, hLab, rfl⟩
    obtain rfl := Finset.singleton_injective (hL.symm.trans hL₀)
    obtain rfl := Finset.singleton_injective (hR.symm.trans hR₀)
    rw [dite_eq_left hLab]

/-- Exact characterization of `applyRule2Pre T₁ T₂ st before C n after hpos hcnt = none`. -/
theorem applyRule2Pre_eq_none_iff {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1} :
    applyRule2Pre T₁ T₂ st before C n after hpos hcnt = none ↔
      ∃ (P : Finset V₁) (Q : Finset V₂) (hPne : P.Nonempty) (hQne : Q.Nonempty),
        (C.level n).left = {P} ∧ (C.level n).right = {Q} ∧
        ¬extBijPred (T₁.label (Classical.choose hPne))
          (T₂.label (Classical.choose hQne)) st.labelBij := by
  obtain ⟨P₀, Q₀, hP₀ne, hQ₀ne, _, hL₀, hR₀, heq⟩ :=
    applyRule2Pre_eq_default T₁ T₂ st before C n after hpos hcnt
  rw [heq]; constructor
  · intro h
    by_cases hLab : extBijPred (T₁.label (Classical.choose hP₀ne))
        (T₂.label (Classical.choose hQ₀ne)) st.labelBij
    · rw [dite_eq_left hLab] at h; cases h
    · exact ⟨P₀, Q₀, hP₀ne, hQ₀ne, hL₀, hR₀, hLab⟩
  · rintro ⟨P, Q, _, _, hL, hR, hNotLab⟩
    obtain rfl := Finset.singleton_injective (hL.symm.trans hL₀)
    obtain rfl := Finset.singleton_injective (hR.symm.trans hR₀)
    rw [dite_eq_right hNotLab]

theorem applyRule2Pre_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st₁ : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1}
    (h : applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁) :
    st₁.nodeBij = st.nodeBij := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := applyRule2Pre_eq_some_iff.mp h; rfl

theorem applyRule2Pre_collections {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st₁ : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1}
    (h : applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁) :
    st₁.collections =
      before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++ after := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := applyRule2Pre_eq_some_iff.mp h; rfl

theorem applyRule2Pre_bags {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st₁ : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1}
    (h : applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁) :
    ∃ (P : Finset V₁) (Q : Finset V₂) (hPne : P.Nonempty) (hcard : P.card = Q.card),
      (C.level n).left = {P} ∧ (C.level n).right = {Q} ∧
      st₁.bags = ⟨P, Q, hPne, hcard⟩ :: st.bags := by
  obtain ⟨P, Q, hPne, hcard, _, hL, hR, _, rfl⟩ := applyRule2Pre_eq_some_iff.mp h
  exact ⟨P, Q, hPne, hcard, hL, hR, rfl⟩

theorem applyRule2Pre_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st₁ : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1}
    (h : applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁) :
    ∃ (P : Finset V₁) (Q : Finset V₂) (hPne : P.Nonempty) (hQne : Q.Nonempty)
      (hLab : extBijPred (T₁.label (Classical.choose hPne))
        (T₂.label (Classical.choose hQne)) st.labelBij),
      (C.level n).left = {P} ∧ (C.level n).right = {Q} ∧
      st₁.labelBij = extBijExtend (T₁.label (Classical.choose hPne))
        (T₂.label (Classical.choose hQne)) st.labelBij hLab := by
  obtain ⟨P, Q, hPne, _, hQne, hL, hR, hLab, rfl⟩ := applyRule2Pre_eq_some_iff.mp h
  exact ⟨P, Q, hPne, hQne, hLab, hL, hR, rfl⟩

theorem applyRule2Pre_totalCollectionBlocks_add {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st₁ : AlgoState V₁ V₂ α₁ α₂}
    {before after : List (Collection V₁ V₂)} {C : Collection V₁ V₂} {n : ℕ}
    {hpos : 0 < n} {hcnt : C.count n = 1}
    (hcols : st.collections = before ++ C :: after)
    (h : applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁) :
    st₁.totalCollectionBlocks + 1 = st.totalCollectionBlocks := by
  have hrem : ((if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []).map
      Collection.totalBlocks).sum = (C.eraseLevel n).totalBlocks := by
    split_ifs with hsup
    · simp
    · rw [List.map_nil, List.sum_nil, Collection.totalBlocks_def,
        Finset.not_nonempty_iff_eq_empty.mp hsup, Finset.sum_empty]
  rw [AlgoState.totalCollectionBlocks_def, AlgoState.totalCollectionBlocks_def,
    applyRule2Pre_collections h, hcols]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hrem]
  have := Collection.totalBlocks_eraseLevel_of_count_eq_one C hcnt; omega

/-- Concrete evaluation of `applyRule2Pre` when `(C.level n).left = {P}` and
`(C.level n).right = {Q}` are monochromatic blocks with labels `a` and `b`. -/
theorem applyRule2Pre_eq_of_mono {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1}
    {P : Finset V₁} {Q : Finset V₂} {a : α₁} {b : α₂}
    (hL : (C.level n).left = {P}) (hR : (C.level n).right = {Q})
    (hPa : ∀ u ∈ P, T₁.label u = a) (hQb : ∀ v ∈ Q, T₂.label v = b)
    (hPne : P.Nonempty := Finset.card_pos.mp
      ((C.level n).card_left_mem P (hL ▸ Finset.mem_singleton_self P) ▸ hpos))
    (hcard : P.card = Q.card :=
      ((C.level n).card_left_mem P (hL ▸ Finset.mem_singleton_self P)).trans
        ((C.level n).card_right_mem Q (hR ▸ Finset.mem_singleton_self Q)).symm) :
    applyRule2Pre T₁ T₂ st before C n after hpos hcnt =
      if hLab : extBijPred a b st.labelBij then
        some ⟨st.nodeBij, extBijExtend a b st.labelBij hLab, ⟨P, Q, hPne, hcard⟩ :: st.bags,
          before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++ after⟩
      else none := by
  have hQne : Q.Nonempty := Finset.card_pos.mp (hcard ▸ hPne.card_pos)
  rw [applyRule2Pre_eq_aux T₁ T₂ st before C n after hpos hcnt hL hR hPne hQne hcard]
  simp only [hPa _ (Classical.choose_spec hPne), hQb _ (Classical.choose_spec hQne)]

/-- Concrete evaluation of a succeeding `applyRule2Pre` step on monochromatic blocks. -/
theorem applyRule2Pre_eq_some_of_mono {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1}
    {P : Finset V₁} {Q : Finset V₂} {a : α₁} {b : α₂}
    (hL : (C.level n).left = {P}) (hR : (C.level n).right = {Q})
    (hPa : ∀ u ∈ P, T₁.label u = a) (hQb : ∀ v ∈ Q, T₂.label v = b)
    (hLab : extBijPred a b st.labelBij)
    (hPne : P.Nonempty := Finset.card_pos.mp
      ((C.level n).card_left_mem P (hL ▸ Finset.mem_singleton_self P) ▸ hpos))
    (hcard : P.card = Q.card :=
      ((C.level n).card_left_mem P (hL ▸ Finset.mem_singleton_self P)).trans
        ((C.level n).card_right_mem Q (hR ▸ Finset.mem_singleton_self Q)).symm) :
    applyRule2Pre T₁ T₂ st before C n after hpos hcnt =
      some ⟨st.nodeBij, extBijExtend a b st.labelBij hLab, ⟨P, Q, hPne, hcard⟩ :: st.bags,
        before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
          after⟩ := by
  rw [applyRule2Pre_eq_of_mono hL hR hPa hQb hPne hcard, dite_eq_left hLab]

/-- Concrete evaluation of a failing `applyRule2Pre` step on monochromatic blocks. -/
theorem applyRule2Pre_eq_none_of_mono {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {hpos : 0 < n} {hcnt : C.count n = 1}
    {P : Finset V₁} {Q : Finset V₂} {a : α₁} {b : α₂}
    (hL : (C.level n).left = {P}) (hR : (C.level n).right = {Q})
    (hPa : ∀ u ∈ P, T₁.label u = a) (hQb : ∀ v ∈ Q, T₂.label v = b)
    (hNotLab : ¬extBijPred a b st.labelBij) :
    applyRule2Pre T₁ T₂ st before C n after hpos hcnt = none := by
  rw [applyRule2Pre_eq_of_mono hL hR hPa hQb, dite_eq_right hNotLab]

private theorem pairwise_replace_middle {α : Type*} {R : α → α → Prop}
    {before after rem : List α} {x : α} (hpw : (before ++ x :: after).Pairwise R)
    (hrem : rem.Pairwise R) (hB : ∀ a ∈ before, ∀ r ∈ rem, R a r)
    (hA : ∀ r ∈ rem, ∀ b ∈ after, R r b) : (before ++ rem ++ after).Pairwise R := by
  obtain ⟨hpwB, hpwCA, hpwBCA⟩ := List.pairwise_append.mp hpw
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hpwB, hrem, hB⟩, (List.pairwise_cons.mp hpwCA).2, fun y hy b hb ↦ ?_⟩
  rcases List.mem_append.mp hy with hyB | hyR
  exacts [hpwBCA y hyB b (List.mem_cons_of_mem x hb), hA y hyR b hb]

omit [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] in
private theorem rule2_biUnion_replace {W : Type*} [DecidableEq W]
    (bagOf : Bag V₁ V₂ → Finset W) (colOf : Collection V₁ V₂ → Finset W)
    (bags : List (Bag V₁ V₂)) (before after : List (Collection V₁ V₂))
    (Bnew : Bag V₁ V₂) (C C' : Collection V₁ V₂)
    (hsub : bagOf Bnew ⊆ colOf C) (hdiff : colOf C' = colOf C \ bagOf Bnew)
    (hempty : ¬C'.support.Nonempty → colOf C' = ∅) :
    ((Bnew :: bags).map bagOf).toFinset.biUnion id ∪
        (before ++ (if C'.support.Nonempty then [C'] else []) ++ after).foldr
          (fun z acc ↦ colOf z ∪ acc) ∅ =
      (bags.map bagOf).toFinset.biUnion id ∪
        (before ++ C :: after).foldr (fun z acc ↦ colOf z ∪ acc) ∅ := by
  have hun : bagOf Bnew ∪ (if C'.support.Nonempty then colOf C' else ∅) = colOf C := by
    split_ifs with hsup
    · rw [hdiff]; exact Finset.union_sdiff_of_subset hsub
    · have h0 := hempty hsup; rw [h0] at hdiff; rw [Finset.union_empty]
      exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hdiff.symm)
  rw [List.map_cons, List.toFinset_cons, Finset.biUnion_insert, id_eq,
    foldr_union_append, foldr_union_append, foldr_union_append, List.foldr_cons]
  have hrem : (if C'.support.Nonempty then [C'] else []).foldr (fun z acc ↦ colOf z ∪ acc) ∅ =
      if C'.support.Nonempty then colOf C' else ∅ := by split_ifs <;> simp
  rw [hrem, ← hun]; ac_rfl

private theorem collections_replace_structInv (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    {st : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    {before after rem : List (Collection V₁ V₂)} {C : Collection V₁ V₂}
    (hcols : st.collections = before ++ C :: after)
    (hrem_wf : ∀ r ∈ rem, r.WellFormed T₁.label T₂.label)
    (hrem_sub : ∀ r ∈ rem, r.leftNodes ⊆ C.leftNodes ∧ r.rightNodes ⊆ C.rightNodes)
    (hrem_pwL : rem.Pairwise (fun x y ↦ Disjoint x.leftNodes y.leftNodes))
    (hrem_pwR : rem.Pairwise (fun x y ↦ Disjoint x.rightNodes y.rightNodes)) :
    (∀ C₀ ∈ before ++ rem ++ after, C₀.WellFormed T₁.label T₂.label) ∧
    (before ++ rem ++ after).Pairwise (fun x y ↦ Disjoint x.leftNodes y.leftNodes) ∧
    (before ++ rem ++ after).Pairwise (fun x y ↦ Disjoint x.rightNodes y.rightNodes) ∧
    (∀ B ∈ st.bags, ∀ C₀ ∈ before ++ rem ++ after,
      Disjoint B.left C₀.leftNodes ∧ Disjoint B.right C₀.rightNodes) := by
  have hCmem : C ∈ st.collections := by rw [hcols]; simp
  have hpwCL := hS.collections_pairwise_left; have hpwCR := hS.collections_pairwise_right
  rw [hcols] at hpwCL hpwCR
  refine ⟨fun C₀ hC₀ ↦ ?_, ?_, ?_, fun B hB C₀ hC₀ ↦ ?_⟩
  · rcases List.mem_append.mp hC₀ with h1 | hA
    · rcases List.mem_append.mp h1 with hB | hR
      · exact hS.collections_wellFormed (by rw [hcols]; exact List.mem_append_left _ hB)
      · exact hrem_wf C₀ hR
    · exact hS.collections_wellFormed
        (by rw [hcols]; exact List.mem_append_right _ (List.mem_cons_of_mem C hA))
  · exact pairwise_replace_middle hpwCL hrem_pwL
      (fun C₀ hC₀ r hr ↦ ((List.pairwise_append.mp hpwCL).2.2 C₀ hC₀ C
        List.mem_cons_self).mono_right (hrem_sub r hr).1)
      (fun r hr C₀ hC₀ ↦ ((List.pairwise_cons.mp
        (List.pairwise_append.mp hpwCL).2.1).1 C₀ hC₀).mono_left (hrem_sub r hr).1)
  · exact pairwise_replace_middle hpwCR hrem_pwR
      (fun C₀ hC₀ r hr ↦ ((List.pairwise_append.mp hpwCR).2.2 C₀ hC₀ C
        List.mem_cons_self).mono_right (hrem_sub r hr).2)
      (fun r hr C₀ hC₀ ↦ ((List.pairwise_cons.mp
        (List.pairwise_append.mp hpwCR).2.1).1 C₀ hC₀).mono_left (hrem_sub r hr).2)
  · rcases List.mem_append.mp hC₀ with h1 | hA
    · rcases List.mem_append.mp h1 with hB' | hR
      · exact hS.disjoint_bag_collection hB (by rw [hcols]; exact List.mem_append_left _ hB')
      · have hd := hS.disjoint_bag_collection hB hCmem
        exact ⟨hd.1.mono_right (hrem_sub C₀ hR).1, hd.2.mono_right (hrem_sub C₀ hR).2⟩
    · exact hS.disjoint_bag_collection hB
        (by rw [hcols]; exact List.mem_append_right _ (List.mem_cons_of_mem C hA))

private theorem applyRule2Pre_props (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    {st : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ}
    (hcols : st.collections = before ++ C :: after) (hn : n ∈ C.support)
    (hpos : 0 < n) (hcnt : C.count n = 1) :
    (∀ st₁, applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁ →
      (AlgoStructInv T₁ T₂ st →
        AlgoStructInv T₁ T₂ st₁ ∧ st₁.totalCollectionBlocks + 1 = st.totalCollectionBlocks) ∧
      (AlgoUniversalConsistent T₁ T₂ st → AlgoUniversalConsistent T₁ T₂ st₁) ∧
      (AlgoExecInv T₁ T₂ st → AlgoExecInv T₁ T₂ st₁) ∧ st₁.nodeBij = st.nodeBij) ∧
    (AlgoUniversalConsistent T₁ T₂ st →
      applyRule2Pre T₁ T₂ st before C n after hpos hcnt = none → ¬CipherIso T₁ T₂) := by
  refine ⟨fun st₁ hpre ↦ ?_, fun hU hpre hiso ↦ ?_⟩
  · obtain ⟨P, Q, hPne, hcard, hQne, hL, hR, hLab, rfl⟩ := applyRule2Pre_eq_some_iff.mp hpre
    have hP : P ∈ (C.level n).left := hL ▸ Finset.mem_singleton_self P
    have hQ : Q ∈ (C.level n).right := hR ▸ Finset.mem_singleton_self Q
    set a := T₁.label (Classical.choose hPne); set b := T₂.label (Classical.choose hQne)
    set Bnew : Bag V₁ V₂ := ⟨P, Q, hPne, hcard⟩; set C' := C.eraseLevel n
    set remCols := if C'.support.Nonempty then [C'] else []
    set st₁ : AlgoState V₁ V₂ α₁ α₂ :=
      ⟨st.nodeBij, extBijExtend a b st.labelBij hLab, Bnew :: st.bags, before ++ remCols ++ after⟩
    have hrem_mem : ∀ C₀ ∈ remCols, C'.support.Nonempty ∧ C₀ = C' := fun C₀ hC₀ ↦ by
      dsimp only [remCols] at hC₀; split_ifs at hC₀ with hsup <;> simp_all
    have hS_fn : AlgoStructInv T₁ T₂ st →
        AlgoStructInv T₁ T₂ st₁ ∧ st₁.totalCollectionBlocks + 1 = st.totalCollectionBlocks := by
      intro hS
      have hCmem : C ∈ st.collections := by rw [hcols]; simp
      have hWFC := hS.collections_wellFormed hCmem
      have hC'L : C'.leftNodes = C.leftNodes \ P := by
        rw [Collection.leftNodes_def, Collection.leftNodes_def, eraseLevel_leftBlocks_eq C hL]
        exact biUnion_erase_eq_sdiff _ (C.mem_leftBlocks_iff.mpr ⟨n, hn, hP⟩)
          hWFC.pairwise_leftBlocks
      have hC'R : C'.rightNodes = C.rightNodes \ Q := by
        rw [Collection.rightNodes_def, Collection.rightNodes_def, eraseLevel_rightBlocks_eq C hR]
        exact biUnion_erase_eq_sdiff _ (C.mem_rightBlocks_iff.mpr ⟨n, hn, hQ⟩)
          hWFC.pairwise_rightBlocks
      have hPC : P ⊆ C.leftNodes :=
        fun _ hx ↦ C.mem_leftNodes_iff.mpr ⟨P, C.mem_leftBlocks_iff.mpr ⟨n, hn, hP⟩, hx⟩
      have hQC : Q ⊆ C.rightNodes :=
        fun _ hy ↦ C.mem_rightNodes_iff.mpr ⟨Q, C.mem_rightBlocks_iff.mpr ⟨n, hn, hQ⟩, hy⟩
      have hrepS := collections_replace_structInv T₁ T₂ hS hcols
        (fun r hr ↦ let ⟨hsup, heq⟩ := hrem_mem r hr; heq ▸ eraseLevel_wellFormed hWFC hL hR hsup)
        (fun r hr ↦ let ⟨_, heq⟩ := hrem_mem r hr
          ⟨heq ▸ hC'L ▸ Finset.sdiff_subset, heq ▸ hC'R ▸ Finset.sdiff_subset⟩)
        (by dsimp only [remCols]; split_ifs <;> simp) (by dsimp only [remCols]; split_ifs <;> simp)
      have hpwCL := hS.collections_pairwise_left; have hpwCR := hS.collections_pairwise_right
      rw [hcols] at hpwCL hpwCR
      refine ⟨?_, applyRule2Pre_totalCollectionBlocks_add hcols hpre⟩
      rw [algoStructInv_def]
      refine ⟨?_, ?_, ?_, ?_, hrepS.1, hrepS.2.1, hrepS.2.2.1, fun B hB C₀ hC₀ ↦ ?_, ?_, ?_⟩
      · rw [extBijExtend_dom, Finset.insert_subset_iff]
        exact ⟨T₁.labelMemAlphabet (Classical.choose hPne), hS.labelBij_dom_subset⟩
      · rw [extBijExtend_img, Finset.insert_subset_iff]
        exact ⟨T₂.labelMemAlphabet (Classical.choose hQne), hS.labelBij_img_subset⟩
      · exact List.pairwise_cons.mpr ⟨fun B hB ↦
          (hS.disjoint_bag_collection hB hCmem).1.symm.mono_left hPC, hS.bags_pairwise_left⟩
      · exact List.pairwise_cons.mpr ⟨fun B hB ↦
          (hS.disjoint_bag_collection hB hCmem).2.symm.mono_left hQC, hS.bags_pairwise_right⟩
      · rcases List.mem_cons.mp hB with rfl | hB
        · rcases List.mem_append.mp hC₀ with h1 | hA
          · rcases List.mem_append.mp h1 with hBef | hR
            · exact ⟨((List.pairwise_append.mp hpwCL).2.2 _ hBef _
                  List.mem_cons_self).symm.mono_left hPC,
                ((List.pairwise_append.mp hpwCR).2.2 _ hBef _
                  List.mem_cons_self).symm.mono_left hQC⟩
            · obtain ⟨_, rfl⟩ := hrem_mem C₀ hR; rw [hC'L, hC'R]
              exact ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩
          · exact ⟨((List.pairwise_cons.mp
                  (List.pairwise_append.mp hpwCL).2.1).1 C₀ hA).mono_left hPC,
              ((List.pairwise_cons.mp
                  (List.pairwise_append.mp hpwCR).2.1).1 C₀ hA).mono_left hQC⟩
        · exact hrepS.2.2.2 B hB C₀ hC₀
      · rw [AlgoState.leftBlocks_biUnion_eq]; dsimp only [st₁, remCols]
        rw [rule2_biUnion_replace Bag.left Collection.leftNodes st.bags before after Bnew C C' hPC
          hC'L fun hsup ↦ by
            simp [Collection.leftNodes_def, Collection.leftBlocks_def,
              Finset.not_nonempty_iff_eq_empty.mp hsup], ← hcols, ← st.leftBlocks_biUnion_eq]
        exact hS.leftBlocks_biUnion
      · rw [AlgoState.rightBlocks_biUnion_eq]; dsimp only [st₁, remCols]
        rw [rule2_biUnion_replace Bag.right Collection.rightNodes st.bags before after Bnew C C' hQC
          hC'R fun hsup ↦ by
            simp [Collection.rightNodes_def, Collection.rightBlocks_def,
              Finset.not_nonempty_iff_eq_empty.mp hsup], ← hcols, ← st.rightBlocks_biUnion_eq]
        exact hS.rightBlocks_biUnion
    refine ⟨hS_fn, fun hU ↦ ?_, fun hE ↦ algoExecInv_extBijExtend_label hE hLab _ _, rfl⟩
    have hS₁ := (hS_fn hU.structInv).1
    have hCmem : C ∈ st.collections := by rw [hcols]; simp
    have hWFC := hU.structInv.collections_wellFormed hCmem
    rw [algoUniversalConsistent_def]; refine ⟨hS₁, fun φ ↦ ?_⟩
    have hcons := hU.consistent φ; rw [algoConsistent_def]
    refine ⟨hcons.nodeBij_extendsBy, ?_, fun B hB ↦ ?_, fun C₀ hC₀ ↦ ?_⟩
    · rw [labelExtendsBy_iff_extendsBy_labelMap hS₁.labelBij_dom_subset]
      have hab : φ.labelMap a = b :=
        CollectionLevel.label_eq_of_singleton_consistent (f := φ.labelMap) hL hR
          ((Collection.consistentWith_def C φ).mp (hcons.collections_consistentWith hCmem) n)
          ((Collection.wellLabeled_def _ _ C).mp hWFC.wellLabeled n) φ.labelMap_label
          (Classical.choose_spec hPne) (Classical.choose_spec hQne)
      exact extBijExtend_extendsBy
        ((labelExtendsBy_iff_extendsBy_labelMap hU.structInv.labelBij_dom_subset).mp
          hcons.labelExtendsBy) hab hLab
    · rcases List.mem_cons.mp hB with rfl | hB
      · rw [Bag.consistentWith_def]; intro u hu
        have himg := CollectionLevel.image_eq_of_singleton_consistent hL hR
          ((Collection.consistentWith_def C φ).mp (hcons.collections_consistentWith hCmem) n)
        change φ u ∈ Q; rw [← himg]; exact Finset.mem_image_of_mem φ hu
      · exact hcons.bags_consistentWith hB
    · rcases List.mem_append.mp hC₀ with h1 | hA
      · rcases List.mem_append.mp h1 with hBef | hR
        · exact hcons.collections_consistentWith (hcols ▸ List.mem_append_left _ hBef)
        · obtain ⟨_, rfl⟩ := hrem_mem C₀ hR
          exact (hcons.collections_consistentWith hCmem).eraseLevel n
      · exact hcons.collections_consistentWith
          (hcols ▸ List.mem_append_right _ (List.mem_cons_of_mem C hA))
  · obtain ⟨P, Q, hPne, hQne, hL, hR, hNotLab⟩ := applyRule2Pre_eq_none_iff.mp hpre
    obtain ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hiso
    have hCmem : C ∈ st.collections := by rw [hcols]; simp
    have hWFC := hU.structInv.collections_wellFormed hCmem
    have hab : φ.labelMap (T₁.label (Classical.choose hPne)) = T₂.label (Classical.choose hQne) :=
      CollectionLevel.label_eq_of_singleton_consistent (f := φ.labelMap) hL hR
        ((Collection.consistentWith_def C φ).mp ((hU.consistent φ).collections_consistentWith hCmem)
          n)
        ((Collection.wellLabeled_def _ _ C).mp hWFC.wellLabeled n) φ.labelMap_label
        (Classical.choose_spec hPne) (Classical.choose_spec hQne)
    exact hNotLab ((hU.consistent φ).labelExtendsBy.extBijPred_of_eq
      hU.structInv.labelBij_dom_subset (T₁.labelMemAlphabet _) hab)

/-- Single operational step of Deduction Rule 2
(`rule:collection`, `article.tex:698–700, 768`). -/
noncomputable def applyRule2Step (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (Option (AlgoState V₁ V₂ α₁ α₂)) :=
  match hsplit : splitSingletonCollection st.collections with
  | none => some none
  | some (before, C, n, after) =>
    have hspec := splitSingletonCollection_eq_some hsplit
    ((applyRule2Pre T₁ T₂ st before C n after hspec.2.2.1 hspec.2.2.2).bind
      (applyRule3Filter T₁ T₂)).map some

/-- Definitional unfolding of `applyRule2Step`. -/
theorem applyRule2Step_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyRule2Step T₁ T₂ st =
      match hsplit : splitSingletonCollection st.collections with
      | none => some none
      | some (before, C, n, after) =>
        have hspec := splitSingletonCollection_eq_some hsplit
        ((applyRule2Pre T₁ T₂ st before C n after hspec.2.2.1 hspec.2.2.2).bind
          (applyRule3Filter T₁ T₂)).map some := by
  rw [applyRule2Step]; rfl

theorem applyRule2Step_eq_some_none_of_split_none
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hsplit : splitSingletonCollection st.collections = none) :
    applyRule2Step T₁ T₂ st = some none := by
  rw [applyRule2Step_def]; split <;> [rfl; (next h => simp [hsplit] at h)]

/-- `applyRule2Step` saturates (`some none`) iff `splitSingletonCollection st.collections = none`.
-/
theorem applyRule2Step_eq_some_none_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂} :
    applyRule2Step T₁ T₂ st = some none ↔ splitSingletonCollection st.collections = none := by
  rw [applyRule2Step_def]; split
  · next h => simp [h]
  · next h =>
    refine ⟨fun heq ↦ ?_, fun hs ↦ by simp [hs] at h⟩
    rcases Option.map_eq_some_iff.mp heq with ⟨_, _, hcon⟩; cases hcon

theorem applyRule2Step_collections_nil
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hcol : st.collections = []) : applyRule2Step T₁ T₂ st = some none :=
  applyRule2Step_eq_some_none_of_split_none (by rw [hcol, splitSingletonCollection_nil])

/-- Evaluation lemma when `splitSingletonCollection st.collections` succeeds. -/
theorem applyRule2Step_of_split_some
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    {before after : List (Collection V₁ V₂)} {C : Collection V₁ V₂} {n : ℕ}
    (hsplit : splitSingletonCollection st.collections = some (before, C, n, after)) :
    applyRule2Step T₁ T₂ st =
      ((applyRule2Pre T₁ T₂ st before C n after (splitSingletonCollection_eq_some hsplit).2.2.1
          (splitSingletonCollection_eq_some hsplit).2.2.2).bind
        (applyRule3Filter T₁ T₂)).map some := by
  rw [applyRule2Step_def]; split
  · next h => simp [hsplit] at h
  · next h => rw [h] at hsplit; rcases Option.some.inj hsplit with ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Exact characterization of `applyRule2Step T₁ T₂ st = some (some st')`. -/
theorem applyRule2Step_eq_some_some_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂} :
    applyRule2Step T₁ T₂ st = some (some st') ↔
      ∃ before C n after st₁, ∃ (hpos : 0 < n) (hcnt : C.count n = 1),
        splitSingletonCollection st.collections = some (before, C, n, after) ∧
        applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁ ∧
        applyRule3Filter T₁ T₂ st₁ = some st' := by
  constructor
  · intro h; rw [applyRule2Step_def] at h; split at h
    · cases h
    · next before C n after hsplit =>
      obtain ⟨_, _, hpos, hcnt⟩ := splitSingletonCollection_eq_some hsplit
      obtain ⟨st₁', hb, hst'⟩ := Option.map_eq_some_iff.mp h; cases Option.some.inj hst'
      obtain ⟨st₁, hpre, h3⟩ := Option.bind_eq_some_iff.mp hb
      exact ⟨before, C, n, after, st₁, hpos, hcnt, hsplit, hpre, h3⟩
  · rintro ⟨before, C, n, after, st₁, _, _, hsplit, hpre, h3⟩
    rw [applyRule2Step_of_split_some hsplit, hpre, Option.bind_some, h3, Option.map_some]

/-- Exact characterization of `applyRule2Step T₁ T₂ st = none`. -/
theorem applyRule2Step_eq_none_iff
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂} :
    applyRule2Step T₁ T₂ st = none ↔
      ∃ before C n after, ∃ (hpos : 0 < n) (hcnt : C.count n = 1),
        splitSingletonCollection st.collections = some (before, C, n, after) ∧
        (applyRule2Pre T₁ T₂ st before C n after hpos hcnt = none ∨
          ∃ st₁, applyRule2Pre T₁ T₂ st before C n after hpos hcnt = some st₁ ∧
            applyRule3Filter T₁ T₂ st₁ = none) := by
  constructor
  · intro h; rw [applyRule2Step_def] at h; split at h
    · cases h
    · next before C n after hsplit =>
      obtain ⟨_, _, hpos, hcnt⟩ := splitSingletonCollection_eq_some hsplit
      rw [Option.map_eq_none_iff] at h
      cases hpre : applyRule2Pre T₁ T₂ st before C n after hpos hcnt with
      | none => exact ⟨before, C, n, after, hpos, hcnt, hsplit, Or.inl hpre⟩
      | some st₁ =>
        rw [hpre, Option.bind_some] at h
        exact ⟨before, C, n, after, hpos, hcnt, hsplit, Or.inr ⟨st₁, hpre, h⟩⟩
  · rintro ⟨before, C, n, after, _, _, hsplit, hpre | ⟨st₁, hpre, h3⟩⟩
    · rw [applyRule2Step_of_split_some hsplit, hpre, Option.bind_none, Option.map_none]
    · rw [applyRule2Step_of_split_some hsplit, hpre, Option.bind_some, h3, Option.map_none]

theorem applyRule2Step_totalCollectionBlocks_lt
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyRule2Step T₁ T₂ st = some (some st')) :
    st'.totalCollectionBlocks < st.totalCollectionBlocks := by
  obtain ⟨_, _, _, _, st₁, _, _, hsplit, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  have htb :=
    applyRule2Pre_totalCollectionBlocks_add (splitSingletonCollection_eq_some hsplit).1 hpre
  exact lt_of_le_of_lt (applyRule3Filter_totalCollectionBlocks_le h3) (by omega)

/-- `applyRule2Step` preserves `AlgoStructInv` and decreases `totalCollectionBlocks`. -/
theorem applyRule2Step_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyRule2Step T₁ T₂ st = some (some st')) :
    AlgoStructInv T₁ T₂ st' ∧ st'.totalCollectionBlocks < st.totalCollectionBlocks := by
  obtain ⟨_, C, n, _, st₁, hpos, hcnt, hsplit, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  obtain ⟨hcols, hn, _, _⟩ := splitSingletonCollection_eq_some hsplit
  have hS₁ := ((applyRule2Pre_props T₁ T₂ hcols hn hpos hcnt).1 st₁ hpre).1 hS
  exact ⟨applyRule3Filter_structInv hS₁.1 h3,
    lt_of_le_of_lt (applyRule3Filter_totalCollectionBlocks_le h3) (by omega)⟩

/-- `applyRule2Step` preserves `AlgoUniversalConsistent`. -/
theorem applyRule2Step_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (h : applyRule2Step T₁ T₂ st = some (some st')) :
    AlgoUniversalConsistent T₁ T₂ st' := by
  obtain ⟨_, C, n, _, st₁, hpos, hcnt, hsplit, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  obtain ⟨hcols, hn, _, _⟩ := splitSingletonCollection_eq_some hsplit
  exact applyRule3Filter_universalConsistent
    (((applyRule2Pre_props T₁ T₂ hcols hn hpos hcnt).1 st₁ hpre).2.1 hU) h3

/-- Refutation soundness for `applyRule2Step`. -/
theorem not_cipherIso_of_applyRule2Step_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hnone : applyRule2Step T₁ T₂ st = none) : ¬CipherIso T₁ T₂ := by
  obtain ⟨_, _, _, _, hpos, hcnt, hsplit, hpre | ⟨st₁, hpre, h3⟩⟩ :=
    applyRule2Step_eq_none_iff.mp hnone
  · obtain ⟨hcols, hn, _, _⟩ := splitSingletonCollection_eq_some hsplit
    exact (applyRule2Pre_props T₁ T₂ hcols hn hpos hcnt).2 hU hpre
  · obtain ⟨hcols, hn, _, _⟩ := splitSingletonCollection_eq_some hsplit
    exact not_cipherIso_of_applyRule3Filter_eq_none
      (((applyRule2Pre_props T₁ T₂ hcols hn hpos hcnt).1 st₁ hpre).2.1 hU) h3

/-- `applyRule2Step` preserves `AlgoExecInv`. -/
theorem applyRule2Step_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hE : AlgoExecInv T₁ T₂ st) (h : applyRule2Step T₁ T₂ st = some (some st')) :
    AlgoExecInv T₁ T₂ st' := by
  obtain ⟨_, C, n, _, st₁, hpos, hcnt, hsplit, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  obtain ⟨hcols, hn, _, _⟩ := splitSingletonCollection_eq_some hsplit
  exact applyRule3Filter_execInv
    (((applyRule2Pre_props T₁ T₂ hcols hn hpos hcnt).1 st₁ hpre).2.2.1 hE) h3

/-- `applyRule2Step` leaves `st.nodeBij` unchanged. -/
theorem applyRule2Step_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Step T₁ T₂ st = some (some st')) :
    st'.nodeBij = st.nodeBij := by
  obtain ⟨_, _, _, _, _, _, _, _, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  exact (applyRule3Filter_nodeBij h3).trans (applyRule2Pre_nodeBij hpre)

/-- `applyRule2Step` extends `st.labelBij` at the located singleton level of `st.collections`. -/
theorem applyRule2Step_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Step T₁ T₂ st = some (some st')) :
    ∃ before C n after P Q, ∃ (hPne : P.Nonempty) (hQne : Q.Nonempty)
      (hLab : extBijPred (T₁.label (Classical.choose hPne))
        (T₂.label (Classical.choose hQne)) st.labelBij),
      splitSingletonCollection st.collections = some (before, C, n, after) ∧
      (C.level n).left = {P} ∧ (C.level n).right = {Q} ∧
      st'.labelBij = extBijExtend (T₁.label (Classical.choose hPne))
        (T₂.label (Classical.choose hQne)) st.labelBij hLab := by
  obtain ⟨before, C, n, after, _, _, _, hsplit, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  obtain ⟨P, Q, hPne, hQne, hLab, hL, hR, hlb⟩ := applyRule2Pre_labelBij hpre
  exact ⟨before, C, n, after, P, Q, hPne, hQne, hLab, hsplit, hL, hR,
    (applyRule3Filter_labelBij h3).trans hlb⟩

/-- Output bag-list characterization for `applyRule2Step`. -/
theorem applyRule2Step_bags {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Step T₁ T₂ st = some (some st')) :
    ∃ before C n after P Q bs' cs', ∃ (hPne : P.Nonempty) (hcard : P.card = Q.card)
      (hQne : Q.Nonempty) (hLab : extBijPred (T₁.label (Classical.choose hPne))
        (T₂.label (Classical.choose hQne)) st.labelBij),
      splitSingletonCollection st.collections = some (before, C, n, after) ∧
      (C.level n).left = {P} ∧ (C.level n).right = {Q} ∧
      mapSplitOption (applyRule3ToCollection T₁ T₂ (extBijExtend
          (T₁.label (Classical.choose hPne)) (T₂.label (Classical.choose hQne)) st.labelBij hLab))
        (before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
          after) = some (bs', cs') ∧
      st'.bags = bs' ++ (⟨P, Q, hPne, hcard⟩ :: st.bags) := by
  obtain ⟨before, C, n, after, _, _, _, hsplit, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  obtain ⟨P, Q, hPne, hcard, hQne, hL, hR, hLab, rfl⟩ := applyRule2Pre_eq_some_iff.mp hpre
  obtain ⟨bs', cs', hm, hbags⟩ := applyRule3Filter_bags h3
  exact ⟨before, C, n, after, P, Q, bs', cs', hPne, hcard, hQne, hLab, hsplit, hL, hR, hm, hbags⟩

/-- Output collection-list characterization for `applyRule2Step`. -/
theorem applyRule2Step_collections {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Step T₁ T₂ st = some (some st')) :
    ∃ before C n after P Q bs' cs', ∃ (hPne : P.Nonempty) (hQne : Q.Nonempty)
      (hLab : extBijPred (T₁.label (Classical.choose hPne))
        (T₂.label (Classical.choose hQne)) st.labelBij),
      splitSingletonCollection st.collections = some (before, C, n, after) ∧
      (C.level n).left = {P} ∧ (C.level n).right = {Q} ∧
      mapSplitOption (applyRule3ToCollection T₁ T₂ (extBijExtend
          (T₁.label (Classical.choose hPne)) (T₂.label (Classical.choose hQne)) st.labelBij hLab))
        (before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
          after) = some (bs', cs') ∧
      st'.collections = cs' := by
  obtain ⟨before, C, n, after, _, _, _, hsplit, hpre, h3⟩ := applyRule2Step_eq_some_some_iff.mp h
  obtain ⟨P, Q, hPne, _, hQne, hL, hR, hLab, rfl⟩ := applyRule2Pre_eq_some_iff.mp hpre
  obtain ⟨bs', cs', hm, hcols⟩ := applyRule3Filter_collections h3
  exact ⟨before, C, n, after, P, Q, bs', cs', hPne, hQne, hLab, hsplit, hL, hR, hm, hcols⟩

/-- Concrete step evaluation on monochromatic singleton blocks `(P, Q)`. -/
theorem applyRule2Step_of_split_mono {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {before after : List (Collection V₁ V₂)}
    {C : Collection V₁ V₂} {n : ℕ} {P : Finset V₁} {Q : Finset V₂} {a : α₁} {b : α₂}
    (hsplit : splitSingletonCollection st.collections = some (before, C, n, after))
    (hL : (C.level n).left = {P}) (hR : (C.level n).right = {Q})
    (hPa : ∀ u ∈ P, T₁.label u = a) (hQb : ∀ v ∈ Q, T₂.label v = b)
    (hLab : extBijPred a b st.labelBij)
    (hPne : P.Nonempty := Finset.card_pos.mp ((C.level n).card_left_mem P
      (hL ▸ Finset.mem_singleton_self P) ▸ (splitSingletonCollection_eq_some hsplit).2.2.1))
    (hcard : P.card = Q.card :=
      ((C.level n).card_left_mem P (hL ▸ Finset.mem_singleton_self P)).trans
        ((C.level n).card_right_mem Q (hR ▸ Finset.mem_singleton_self Q)).symm) :
    applyRule2Step T₁ T₂ st =
      (applyRule3Filter T₁ T₂ ⟨st.nodeBij, extBijExtend a b st.labelBij hLab,
        ⟨P, Q, hPne, hcard⟩ :: st.bags,
        before ++ (if (C.eraseLevel n).support.Nonempty then [C.eraseLevel n] else []) ++
          after⟩).map some := by
  rw [applyRule2Step_of_split_some hsplit,
    applyRule2Pre_eq_some_of_mono hL hR hPa hQb hLab hPne hcard, Option.bind_some]

/-- Concrete failing step evaluation when `extBijPred a b st.labelBij` does not hold. -/
theorem applyRule2Step_eq_none_of_not_extBij_mono {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    {before after : List (Collection V₁ V₂)} {C : Collection V₁ V₂} {n : ℕ}
    {P : Finset V₁} {Q : Finset V₂} {a : α₁} {b : α₂}
    (hsplit : splitSingletonCollection st.collections = some (before, C, n, after))
    (hL : (C.level n).left = {P}) (hR : (C.level n).right = {Q})
    (hPa : ∀ u ∈ P, T₁.label u = a) (hQb : ∀ v ∈ Q, T₂.label v = b)
    (hNotLab : ¬extBijPred a b st.labelBij) : applyRule2Step T₁ T₂ st = none := by
  rw [applyRule2Step_of_split_some hsplit,
    applyRule2Pre_eq_none_of_mono hL hR hPa hQb hNotLab, Option.bind_none, Option.map_none]

/-- Exhaustive operational loop for Deduction Rule 2
(`rule:collection`, `article.tex:698–700, 768`). -/
noncomputable def applyRule2Loop (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  match applyRule2Step T₁ T₂ st with
  | none => none
  | some none => some st
  | some (some st') =>
    if _hlt : st'.totalCollectionBlocks < st.totalCollectionBlocks then
      applyRule2Loop T₁ T₂ st'
    else some st'
termination_by st.totalCollectionBlocks

/-- Unfold lemma `applyRule2Loop_def` for `applyRule2Loop`. -/
theorem applyRule2Loop_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyRule2Loop T₁ T₂ st =
      match applyRule2Step T₁ T₂ st with
      | none => none
      | some none => some st
      | some (some st') =>
        if _hlt : st'.totalCollectionBlocks < st.totalCollectionBlocks then
          applyRule2Loop T₁ T₂ st'
        else some st' := by
  conv_lhs => rw [applyRule2Loop]
  cases applyRule2Step T₁ T₂ st with | none => rfl | some ost => cases ost <;> rfl

theorem applyRule2Loop_eq_self_of_step_some_none {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Step T₁ T₂ st = some none) :
    applyRule2Loop T₁ T₂ st = some st := by rw [applyRule2Loop_def, h]

theorem applyRule2Loop_eq_self_of_split_none {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (h : splitSingletonCollection st.collections = none) :
    applyRule2Loop T₁ T₂ st = some st :=
  applyRule2Loop_eq_self_of_step_some_none (applyRule2Step_eq_some_none_of_split_none h)

theorem applyRule2Loop_eq_self_of_no_singleton {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂}
    (hno : ∀ C ∈ st.collections, ∀ n ∈ C.support, ¬(0 < n ∧ C.count n = 1)) :
    applyRule2Loop T₁ T₂ st = some st :=
  applyRule2Loop_eq_self_of_split_none (splitSingletonCollection_eq_none_iff.mpr hno)

theorem applyRule2Loop_collections_nil {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (h : st.collections = []) :
    applyRule2Loop T₁ T₂ st = some st :=
  applyRule2Loop_eq_self_of_split_none (by rw [h, splitSingletonCollection_nil])

theorem applyRule2Loop_step {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st₁ : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Step T₁ T₂ st = some (some st₁)) :
    applyRule2Loop T₁ T₂ st = applyRule2Loop T₁ T₂ st₁ := by
  rw [applyRule2Loop_def, h]; dsimp only
  rw [dite_eq_left (applyRule2Step_totalCollectionBlocks_lt h)]

theorem applyRule2Loop_eq_none_of_step_none {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Step T₁ T₂ st = none) :
    applyRule2Loop T₁ T₂ st = none := by rw [applyRule2Loop_def, h]

private theorem applyRule2Loop_ind {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    (P : AlgoState V₁ V₂ α₁ α₂ → AlgoState V₁ V₂ α₁ α₂ → Prop)
    (hrefl : ∀ st, P st st) (htrans : ∀ st₁ st₂ st₃, P st₁ st₂ → P st₂ st₃ → P st₁ st₃)
    (hstep : ∀ st st₁, applyRule2Step T₁ T₂ st = some (some st₁) → P st st₁) :
    ∀ st st', applyRule2Loop T₁ T₂ st = some st' → P st st' := by
  suffices ∀ (n : ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      st.totalCollectionBlocks = n → applyRule2Loop T₁ T₂ st = some st' → P st st' from
    fun st st' h ↦ this st.totalCollectionBlocks st st' rfl h
  intro n; refine Nat.strong_induction_on n fun n ih st st' hn hloop ↦ ?_
  cases hs : applyRule2Step T₁ T₂ st with
  | none => rw [applyRule2Loop_eq_none_of_step_none hs] at hloop; cases hloop
  | some ost => cases ost with
    | none =>
      rw [applyRule2Loop_eq_self_of_step_some_none hs, Option.some.injEq] at hloop
      exact hloop ▸ hrefl st
    | some st₁ =>
      rw [applyRule2Loop_step hs] at hloop
      exact htrans _ _ _ (hstep _ _ hs)
        (ih _ (hn ▸ applyRule2Step_totalCollectionBlocks_lt hs) _ _ rfl hloop)

/-- `applyRule2Loop` preserves `AlgoStructInv`. -/
theorem applyRule2Loop_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyRule2Loop T₁ T₂ st = some st') :
    AlgoStructInv T₁ T₂ st' :=
  applyRule2Loop_ind (fun s₁ s₂ ↦ AlgoStructInv T₁ T₂ s₁ → AlgoStructInv T₁ T₂ s₂)
    (fun _ h ↦ h) (fun _ _ _ h₁ h₂ hs ↦ h₂ (h₁ hs))
    (fun _ _ hstep hs ↦ (applyRule2Step_structInv hs hstep).1) st st' h hS

/-- `applyRule2Loop` preserves `AlgoUniversalConsistent`. -/
theorem applyRule2Loop_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (h : applyRule2Loop T₁ T₂ st = some st') :
    AlgoUniversalConsistent T₁ T₂ st' :=
  applyRule2Loop_ind
    (fun s₁ s₂ ↦ AlgoUniversalConsistent T₁ T₂ s₁ → AlgoUniversalConsistent T₁ T₂ s₂)
    (fun _ h ↦ h) (fun _ _ _ h₁ h₂ hu ↦ h₂ (h₁ hu))
    (fun _ _ hstep hu ↦ applyRule2Step_universalConsistent hu hstep) st st' h hU

/-- `applyRule2Loop` preserves `AlgoExecInv`. -/
theorem applyRule2Loop_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hE : AlgoExecInv T₁ T₂ st) (h : applyRule2Loop T₁ T₂ st = some st') :
    AlgoExecInv T₁ T₂ st' :=
  applyRule2Loop_ind (fun s₁ s₂ ↦ AlgoExecInv T₁ T₂ s₁ → AlgoExecInv T₁ T₂ s₂)
    (fun _ h ↦ h) (fun _ _ _ h₁ h₂ he ↦ h₂ (h₁ he))
    (fun _ _ hstep he ↦ applyRule2Step_execInv he hstep) st st' h hE

/-- `applyRule2Loop` leaves `st.nodeBij` unchanged. -/
theorem applyRule2Loop_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule2Loop T₁ T₂ st = some st') :
    st'.nodeBij = st.nodeBij :=
  applyRule2Loop_ind (fun s₁ s₂ ↦ s₂.nodeBij = s₁.nodeBij)
    (fun _ ↦ rfl) (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁)
    (fun _ _ hstep ↦ applyRule2Step_nodeBij hstep) st st' h

/-- Refutation soundness for `applyRule2Loop`. -/
theorem not_cipherIso_of_applyRule2Loop_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hnone : applyRule2Loop T₁ T₂ st = none) : ¬CipherIso T₁ T₂ := by
  suffices ∀ (n : ℕ) (st : AlgoState V₁ V₂ α₁ α₂), st.totalCollectionBlocks = n →
      AlgoUniversalConsistent T₁ T₂ st → applyRule2Loop T₁ T₂ st = none → ¬CipherIso T₁ T₂ from
    this st.totalCollectionBlocks st rfl hU hnone
  intro n; refine Nat.strong_induction_on n fun n ih st hn hU hloop ↦ ?_
  cases hs : applyRule2Step T₁ T₂ st with
  | none => exact not_cipherIso_of_applyRule2Step_eq_none hU hs
  | some ost => cases ost with
    | none => rw [applyRule2Loop_eq_self_of_step_some_none hs] at hloop; cases hloop
    | some st₁ =>
      rw [applyRule2Loop_step hs] at hloop
      exact ih _ (hn ▸ applyRule2Step_totalCollectionBlocks_lt hs) _ rfl
        (applyRule2Step_universalConsistent hU hs) hloop

/-- Saturation of Deduction Rule 2: no positive-size singleton level remains in
`st'.collections`. -/
theorem applyRule2Loop_no_singleton {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyRule2Loop T₁ T₂ st = some st') :
    splitSingletonCollection st'.collections = none := by
  suffices ∀ (n : ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      st.totalCollectionBlocks = n → AlgoStructInv T₁ T₂ st →
      applyRule2Loop T₁ T₂ st = some st' → splitSingletonCollection st'.collections = none from
    this st.totalCollectionBlocks st st' rfl hS h
  intro n; refine Nat.strong_induction_on n fun n ih st st' hn hS hloop ↦ ?_
  cases hs : applyRule2Step T₁ T₂ st with
  | none => rw [applyRule2Loop_eq_none_of_step_none hs] at hloop; cases hloop
  | some ost => cases ost with
    | none =>
      rw [applyRule2Loop_eq_self_of_step_some_none hs, Option.some.injEq] at hloop
      exact hloop ▸ applyRule2Step_eq_some_none_iff.mp hs
    | some st₁ =>
      rw [applyRule2Loop_step hs] at hloop
      obtain ⟨hS₁, hlt⟩ := applyRule2Step_structInv hS hs
      exact ih _ (hn ▸ hlt) _ _ rfl hS₁ hloop

/-- `applyRule2Loop` never increases `totalCollectionBlocks`. -/
theorem applyRule2Loop_totalCollectionBlocks_le {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyRule2Loop T₁ T₂ st = some st') :
    st'.totalCollectionBlocks ≤ st.totalCollectionBlocks :=
  applyRule2Loop_ind (fun s₁ s₂ ↦ s₂.totalCollectionBlocks ≤ s₁.totalCollectionBlocks)
    (fun _ ↦ le_rfl) (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁)
    (fun _ _ hstep ↦ (applyRule2Step_totalCollectionBlocks_lt hstep).le) st st' h

/-- If `applyRule2Loop` does not strictly decrease `totalCollectionBlocks`, it returns `st`
unchanged. -/
theorem applyRule2Loop_eq_self_of_totalCollectionBlocks_le {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyRule2Loop T₁ T₂ st = some st')
    (hle : st.totalCollectionBlocks ≤ st'.totalCollectionBlocks) : st' = st := by
  cases hs : applyRule2Step T₁ T₂ st with
  | none => rw [applyRule2Loop_eq_none_of_step_none hs] at h; cases h
  | some ost => cases ost with
    | none =>
      rw [applyRule2Loop_eq_self_of_step_some_none hs, Option.some.injEq] at h
      exact h.symm
    | some st₁ =>
      rw [applyRule2Loop_step hs] at h
      have hlt := applyRule2Step_totalCollectionBlocks_lt hs
      have hle' := applyRule2Loop_totalCollectionBlocks_le h
      omega

end OperationalRule2

end Papers.arxiv_2105_05685
