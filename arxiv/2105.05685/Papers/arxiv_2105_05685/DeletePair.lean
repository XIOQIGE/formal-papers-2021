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
# Node-Pair Owner Deletion and Partial-Bijection Extension

Formalizes node-pair owner deletion from active bags and collections (`CollectionLevel.eraseBlocks`,
`Collection.eraseBlocks`, `deletePairInBags`, `deletePairInCollections`, `deleteNodePairFromState`)
and synchronized extension/deletion (`mapExtendAndDeletePair`) inside `\textsc{MapNodes}`
(`article.tex:714`) from Florian Ingels and Romain Azaïs, *"Isomorphic unordered labeled trees up
to substitution ciphering"* (`arXiv:2105.05685v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.CollectionLevel.eraseBlocks`,
  `Papers.arxiv_2105_05685.Collection.eraseBlocks`,
  `Papers.arxiv_2105_05685.deletePairInBags`,
  `Papers.arxiv_2105_05685.deletePairInCollections`,
  `Papers.arxiv_2105_05685.deleteNodePairFromState`,
  `Papers.arxiv_2105_05685.mapExtendAndDeletePair`,
  `Papers.arxiv_2105_05685.not_cipherIso_of_mapExtendAndDeletePair_eq_none`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. Finset Helpers -/

private theorem union_erase_of_notMem_left {X : Type*} [DecidableEq X] {A S : Finset X} {x : X}
    (hxA : x ∉ A) : A ∪ S.erase x = (A ∪ S).erase x := by
  ext z; by_cases hz : z = x <;> simp [hz, hxA]

private theorem erase_union_of_notMem_right {X : Type*} [DecidableEq X] {A S : Finset X} {x : X}
    (hxS : x ∉ S) : A.erase x ∪ S = (A ∪ S).erase x := by
  rw [Finset.union_comm, union_erase_of_notMem_left hxS, Finset.union_comm]

private theorem singleton_union_erase_eq {X : Type*} [DecidableEq X] {S : Finset X} {x : X}
    (hxS : x ∉ S) : S = ({x} ∪ S).erase x := by
  rw [Finset.singleton_union, Finset.erase_insert hxS]

private theorem erase_union_sdiff_eq {X : Type*} [DecidableEq X] {P S : Finset X} {x : X}
    (hxP : x ∈ P) (hPS : P ⊆ S) :
    (if (P.erase x).Nonempty then P.erase x else ∅) ∪ (S \ P) = S.erase x := by
  split_ifs with hne
  · rw [erase_union_of_notMem_right fun h ↦ (Finset.mem_sdiff.mp h).2 hxP,
      Finset.union_sdiff_of_subset hPS]
  · have hP : P = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxP, fun x' hx' ↦
      by_contra fun h ↦ hne ⟨x', Finset.mem_erase.mpr ⟨h, hx'⟩⟩⟩
    rw [Finset.empty_union, hP, Finset.sdiff_singleton_eq_erase]

private theorem notMem_biUnion_of_disjoint {X Y : Type*} [DecidableEq Y] {f : X → Finset Y}
    {S : Finset Y} {xs : List X} {y : Y} (hy : y ∈ S) (hd : ∀ B ∈ xs, Disjoint S (f B)) :
    y ∉ (xs.map f).toFinset.biUnion id := by
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
  rintro ⟨_, ⟨B, hB, rfl⟩, hyB⟩; exact Finset.disjoint_left.mp (hd B hB) hy hyB

private theorem notMem_foldr_of_disjoint {α X : Type*} [DecidableEq X] (f : α → Finset X)
    {S : Finset X} {xs : List α} {x : X} (hx : x ∈ S) (hd : ∀ a ∈ xs, Disjoint S (f a)) :
    x ∉ xs.foldr (fun a acc ↦ f a ∪ acc) ∅ := by
  rw [mem_foldr_union_iff f]; rintro ⟨a, ha, hxa⟩; exact Finset.disjoint_left.mp (hd a ha) hx hxa


/-! ### 1. Deleting a Node Pair from Its Owner Bag or Collection (`article.tex:714`) -/

section DeleteNodePair

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]

/-- Remove block `P` from `L.left` and block `Q` from `L.right` at collection level `n`. -/
def CollectionLevel.eraseBlocks {n : ℕ} (L : CollectionLevel V₁ V₂ n)
    (P : Finset V₁) (Q : Finset V₂) (hP : P ∈ L.left) (hQ : Q ∈ L.right) :
    CollectionLevel V₁ V₂ n where
  left := L.left.erase P
  right := L.right.erase Q
  card_eq := by rw [Finset.card_erase_of_mem hP, Finset.card_erase_of_mem hQ, L.card_eq]
  card_left_mem _ hP' := L.card_left_mem _ (Finset.mem_of_mem_erase hP')
  card_right_mem _ hQ' := L.card_right_mem _ (Finset.mem_of_mem_erase hQ')

@[simp, grind =] theorem CollectionLevel.eraseBlocks_left {n : ℕ} (L : CollectionLevel V₁ V₂ n)
    (P : Finset V₁) (Q : Finset V₂) (hP : P ∈ L.left) (hQ : Q ∈ L.right) :
    (L.eraseBlocks P Q hP hQ).left = L.left.erase P := by rw [CollectionLevel.eraseBlocks]

@[simp, grind =] theorem CollectionLevel.eraseBlocks_right {n : ℕ} (L : CollectionLevel V₁ V₂ n)
    (P : Finset V₁) (Q : Finset V₂) (hP : P ∈ L.left) (hQ : Q ∈ L.right) :
    (L.eraseBlocks P Q hP hQ).right = L.right.erase Q := by rw [CollectionLevel.eraseBlocks]

@[simp, grind =] theorem CollectionLevel.eraseBlocks_count {n : ℕ} (L : CollectionLevel V₁ V₂ n)
    (P : Finset V₁) (Q : Finset V₂) (hP : P ∈ L.left) (hQ : Q ∈ L.right) :
    (L.eraseBlocks P Q hP hQ).count = L.count - 1 := by
  rw [CollectionLevel.count_def, CollectionLevel.eraseBlocks_left,
    Finset.card_erase_of_mem hP, CollectionLevel.count_def]

/-- Remove one pair of blocks `(P, Q)` from level `n` of collection `C`, erasing `n` from
`C.support` if the level count drops to `0`. -/
def Collection.eraseBlocks (C : Collection V₁ V₂) (n : ℕ) (P : Finset V₁) (Q : Finset V₂)
    (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) : Collection V₁ V₂ where
  support := if (C.level n).count ≤ 1 then C.support.erase n else C.support
  level k := if hk : k = n then hk ▸ ((C.level n).eraseBlocks P Q hP hQ) else C.level k
  count_eq_zero_of_notMem k hk := by
    by_cases hkn : k = n
    · subst hkn; simp only [↓reduceDIte]; split_ifs at hk with hcnt
      · rw [CollectionLevel.eraseBlocks_count]; exact Nat.sub_eq_zero_of_le hcnt
      · exact False.elim (hk (C.mem_support_of_count_pos (Collection.count_def C k ▸
          CollectionLevel.count_def (C.level k) ▸ Finset.card_pos.mpr ⟨P, hP⟩)))
    · simp only [hkn, ↓reduceDIte]; exact C.count_eq_zero_of_notMem k fun hks ↦
        hk (by split_ifs; exacts [Finset.mem_erase.mpr ⟨hkn, hks⟩, hks])

theorem Collection.eraseBlocks_support (C : Collection V₁ V₂) (n : ℕ) (P : Finset V₁)
    (Q : Finset V₂) (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).support =
      if (C.level n).count ≤ 1 then C.support.erase n else C.support := by
  rw [Collection.eraseBlocks]

@[simp] theorem Collection.eraseBlocks_level_self (C : Collection V₁ V₂) (n : ℕ) (P : Finset V₁)
    (Q : Finset V₂) (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).level n = (C.level n).eraseBlocks P Q hP hQ := by
  rw [Collection.eraseBlocks]; simp

theorem Collection.eraseBlocks_level_of_ne (C : Collection V₁ V₂) {n k : ℕ} (hk : k ≠ n)
    (P : Finset V₁) (Q : Finset V₂) (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).level k = C.level k := by
  rw [Collection.eraseBlocks]; simp [hk]

theorem Collection.eraseBlocks_support_subset (C : Collection V₁ V₂) (n : ℕ) (P : Finset V₁)
    (Q : Finset V₂) (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).support ⊆ C.support := by
  rw [Collection.eraseBlocks_support]; split_ifs
  exacts [Finset.erase_subset n C.support, Finset.Subset.rfl]

private theorem eraseBlocks_blocks_aux {X : Type*} [DecidableEq X] (supp supp' : Finset ℕ)
    (f f' : ℕ → Finset (Finset X)) (n : ℕ) (B : Finset X) (hn : n ∈ supp) (hB : B ∈ f n)
    (hsupp' : supp' = if (f n).card ≤ 1 then supp.erase n else supp)
    (hf'_self : f' n = (f n).erase B) (hf'_ne : ∀ k ≠ n, f' k = f k)
    (hcard : ∀ k B', B' ∈ f k → B'.card = k) :
    supp'.biUnion f' = (supp.biUnion f).erase B := by
  have hsub : supp' ⊆ supp := by
    rw [hsupp']; split_ifs; exacts [Finset.erase_subset .., Finset.Subset.rfl]
  ext B'; simp only [Finset.mem_biUnion, Finset.mem_erase]; constructor
  · rintro ⟨k, hk, hBk⟩; by_cases hkn : k = n
    · subst hkn; rw [hf'_self, Finset.mem_erase] at hBk; exact ⟨hBk.1, k, hn, hBk.2⟩
    · rw [hf'_ne k hkn] at hBk
      exact ⟨fun h ↦ hkn ((hcard k B' hBk).symm.trans (h ▸ hcard n B hB)), k, hsub hk, hBk⟩
  · rintro ⟨hne, k, hk, hBk⟩; by_cases hkn : k = n
    · subst hkn; have hlt := Finset.one_lt_card.mpr ⟨B', hBk, B, hB, hne⟩
      exact ⟨k, by rw [hsupp']; simp [Nat.not_le.mpr hlt, hk],
        by rw [hf'_self]; exact Finset.mem_erase.mpr ⟨hne, hBk⟩⟩
    · refine ⟨k, ?_, by rwa [hf'_ne k hkn]⟩
      rw [hsupp']; split_ifs; exacts [Finset.mem_erase.mpr ⟨hkn, hk⟩, hk]

private theorem eraseBlocks_nodes_aux {X : Type*} [DecidableEq X] (blocks : Finset (Finset X))
    (B : Finset X) (hB : B ∈ blocks) (hpw : (blocks : Set (Finset X)).Pairwise Disjoint) :
    (blocks.erase B).biUnion id = blocks.biUnion id \ B := by
  ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨fun ⟨B', ⟨hne, hB'⟩, hx⟩ ↦ ⟨⟨B', hB', hx⟩, Finset.disjoint_left.mp (hpw hB' hB hne) hx⟩,
    fun ⟨⟨B', hB', hx⟩, hxB⟩ ↦ ⟨B', ⟨fun h ↦ hxB (h ▸ hx), hB'⟩, hx⟩⟩

theorem Collection.eraseBlocks_leftBlocks_eq {C : Collection V₁ V₂} (n : ℕ)
    {P : Finset V₁} {Q : Finset V₂} (hn : n ∈ C.support)
    (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).leftBlocks = C.leftBlocks.erase P := by
  rw [Collection.leftBlocks_def, Collection.leftBlocks_def]
  exact eraseBlocks_blocks_aux C.support _ _ _ n P hn hP
    (by rw [C.eraseBlocks_support, CollectionLevel.count_def])
    (by rw [C.eraseBlocks_level_self, CollectionLevel.eraseBlocks_left])
    (fun k hk ↦ by rw [C.eraseBlocks_level_of_ne hk]) (fun k ↦ (C.level k).card_left_mem)

theorem Collection.eraseBlocks_rightBlocks_eq {C : Collection V₁ V₂} (n : ℕ)
    {P : Finset V₁} {Q : Finset V₂} (hn : n ∈ C.support)
    (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).rightBlocks = C.rightBlocks.erase Q := by
  rw [Collection.rightBlocks_def, Collection.rightBlocks_def]
  exact eraseBlocks_blocks_aux C.support _ _ _ n Q hn hQ
    (by rw [C.eraseBlocks_support, (C.level n).count_eq_right])
    (by rw [C.eraseBlocks_level_self, CollectionLevel.eraseBlocks_right])
    (fun k hk ↦ by rw [C.eraseBlocks_level_of_ne hk]) (fun k ↦ (C.level k).card_right_mem)

theorem Collection.eraseBlocks_leftNodes_eq {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {C : Collection V₁ V₂} (hWF : C.WellFormed l₁ l₂) {n : ℕ} (hn : n ∈ C.support)
    {P : Finset V₁} {Q : Finset V₂} (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).leftNodes = C.leftNodes \ P := by
  rw [Collection.leftNodes_def, Collection.leftNodes_def, C.eraseBlocks_leftBlocks_eq n hn hP hQ]
  exact eraseBlocks_nodes_aux C.leftBlocks P (C.mem_leftBlocks_iff.mpr ⟨n, hn, hP⟩)
    hWF.pairwise_leftBlocks

theorem Collection.eraseBlocks_rightNodes_eq {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {C : Collection V₁ V₂} (hWF : C.WellFormed l₁ l₂) {n : ℕ} (hn : n ∈ C.support)
    {P : Finset V₁} {Q : Finset V₂} (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right) :
    (C.eraseBlocks n P Q hP hQ).rightNodes = C.rightNodes \ Q := by
  rw [Collection.rightNodes_def, Collection.rightNodes_def, C.eraseBlocks_rightBlocks_eq n hn hP hQ]
  exact eraseBlocks_nodes_aux C.rightBlocks Q (C.mem_rightBlocks_iff.mpr ⟨n, hn, hQ⟩)
    hWF.pairwise_rightBlocks

theorem Collection.eraseBlocks_wellFormed {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {C : Collection V₁ V₂} (hWF : C.WellFormed l₁ l₂) {n : ℕ} (hn : n ∈ C.support)
    {P : Finset V₁} {Q : Finset V₂} (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right)
    (hsupp : (C.eraseBlocks n P Q hP hQ).support.Nonempty) :
    (C.eraseBlocks n P Q hP hQ).WellFormed l₁ l₂ := by
  rw [Collection.wellFormed_def, Collection.wellLabeled_def]
  refine ⟨hsupp, fun k hk ↦ ⟨hWF.pos_of_mem_support (C.eraseBlocks_support_subset n P Q hP hQ hk),
      ?_⟩, fun k ↦ ?_,
    hWF.pairwise_leftBlocks.mono (Finset.coe_subset.mpr
      ((C.eraseBlocks_leftBlocks_eq n hn hP hQ).symm ▸ Finset.erase_subset ..)),
    hWF.pairwise_rightBlocks.mono (Finset.coe_subset.mpr
      ((C.eraseBlocks_rightBlocks_eq n hn hP hQ).symm ▸ Finset.erase_subset ..))⟩
  · by_cases hkn : k = n
    · subst hkn; rw [Collection.count_def, C.eraseBlocks_level_self,
        CollectionLevel.eraseBlocks_count, C.eraseBlocks_support] at *
      split_ifs at hk with hcnt
      · exact absurd hk (Finset.notMem_erase k C.support)
      · exact Nat.sub_pos_of_lt (Nat.lt_of_not_le hcnt)
    · rw [Collection.count_def, C.eraseBlocks_level_of_ne hkn, ← Collection.count_def]
      exact hWF.count_pos_of_mem_support (C.eraseBlocks_support_subset n P Q hP hQ hk)
  · have hCWL := (Collection.wellLabeled_def l₁ l₂ C).mp hWF.wellLabeled k
    by_cases hkn : k = n
    · subst hkn; rw [C.eraseBlocks_level_self, CollectionLevel.wellLabeled_def]
      rw [CollectionLevel.wellLabeled_def] at hCWL
      exact ⟨fun _ h ↦ hCWL.1 _ (Finset.mem_of_mem_erase h),
        fun _ h ↦ hCWL.2 _ (Finset.mem_of_mem_erase h)⟩
    · rwa [C.eraseBlocks_level_of_ne hkn]

theorem Collection.eraseBlocks_consistentWith {C : Collection V₁ V₂} {Φ : V₁ → V₂}
    (hC : C.ConsistentWith Φ) (hΦ : Function.Injective Φ) {n : ℕ} {P : Finset V₁}
    {Q : Finset V₂} (hP : P ∈ (C.level n).left) (hQ : Q ∈ (C.level n).right)
    (himg : P.image Φ = Q) : (C.eraseBlocks n P Q hP hQ).ConsistentWith Φ := by
  rw [Collection.consistentWith_def] at hC ⊢; intro k; rw [CollectionLevel.consistentWith_def]
  have hCk := (CollectionLevel.consistentWith_def _ Φ).mp (hC k)
  intro P' hP'; by_cases hkn : k = n
  · subst hkn; simp only [C.eraseBlocks_level_self, CollectionLevel.eraseBlocks_left,
      CollectionLevel.eraseBlocks_right, Finset.mem_erase] at hP' ⊢
    exact ⟨fun h ↦ hP'.1 (Finset.image_injective hΦ (h.trans himg.symm)), hCk P' hP'.2⟩
  · simp only [C.eraseBlocks_level_of_ne hkn] at hP' ⊢; exact hCk P' hP'

/-- Search `bags` for the first bag containing `u`, verify `v` lies in its right block, and
either shrink the bag or remove it when `B.size = 1`. Returns `(found, updatedBags)`. -/
def deletePairInBags (u : V₁) (v : V₂) :
    List (Bag V₁ V₂) → Option (Bool × List (Bag V₁ V₂))
  | [] => some (false, [])
  | B :: bs =>
    if hu : u ∈ B.left then
      if hv : v ∈ B.right then
        if hne : (B.left.erase u).Nonempty then
          some (true, ⟨B.left.erase u, B.right.erase v, hne, by
            rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv, B.card_eq]⟩ :: bs)
        else some (true, bs)
      else none
    else match deletePairInBags u v bs with
      | none => none | some (found, bs') => some (found, B :: bs')

@[simp] theorem deletePairInBags_nil (u : V₁) (v : V₂) :
    deletePairInBags u v ([] : List (Bag V₁ V₂)) = some (false, []) := by rw [deletePairInBags]

theorem deletePairInBags_cons (u : V₁) (v : V₂) (B : Bag V₁ V₂) (bs : List (Bag V₁ V₂)) :
    deletePairInBags u v (B :: bs) =
      if hu : u ∈ B.left then
        if hv : v ∈ B.right then
          if hne : (B.left.erase u).Nonempty then
            some (true, ⟨B.left.erase u, B.right.erase v, hne, by
              rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv, B.card_eq]⟩ :: bs)
          else some (true, bs)
        else none
      else match deletePairInBags u v bs with
        | none => none | some (found, bs') => some (found, B :: bs') := by
  rw [deletePairInBags]
  by_cases hu : u ∈ B.left
  · simp only [hu, ↓reduceDIte]
  · simp only [hu, ↓reduceDIte]
    rcases deletePairInBags u v bs with _ | ⟨_, _⟩ <;> rfl

theorem deletePairInBags_def (u : V₁) (v : V₂) (bags : List (Bag V₁ V₂)) :
    deletePairInBags u v bags =
      match bags with
      | [] => some (false, [])
      | B :: bs =>
        if hu : u ∈ B.left then
          if hv : v ∈ B.right then
            if hne : (B.left.erase u).Nonempty then
              some (true, ⟨B.left.erase u, B.right.erase v, hne, by
                rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv, B.card_eq]⟩ :: bs)
            else some (true, bs)
          else none
        else match deletePairInBags u v bs with
          | none => none | some (found, bs') => some (found, B :: bs') := by
  cases bags with
  | nil => exact deletePairInBags_nil u v
  | cons B bs => exact deletePairInBags_cons u v B bs

theorem deletePairInBags_eq_some_false_iff (u : V₁) (v : V₂) :
    ∀ {bags bs' : List (Bag V₁ V₂)},
      deletePairInBags u v bags = some (false, bs') ↔ bs' = bags ∧ ∀ B ∈ bags, u ∉ B.left
  | [], _ => by simp [deletePairInBags, eq_comm]
  | B :: bs, bs' => by
    rw [deletePairInBags]; by_cases hu : u ∈ B.left
    · simp only [hu, ↓reduceDIte]; split_ifs <;> simp [hu]
    · simp only [hu, ↓reduceDIte]
      rcases hbs : deletePairInBags u v bs with _ | ⟨b, rest⟩
      · dsimp only
        refine ⟨fun h ↦ (by cases h), fun ⟨_, h⟩ ↦ ?_⟩
        have hfalse : deletePairInBags u v bs = some (false, bs) :=
          (deletePairInBags_eq_some_false_iff u v).mpr
            ⟨rfl, fun _ hb ↦ h _ (List.mem_cons_of_mem B hb)⟩
        simp [hbs] at hfalse
      · cases b with
        | false =>
          dsimp only
          have ih := (deletePairInBags_eq_some_false_iff u v).mp hbs
          simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.mem_cons]
          exact ⟨fun h ↦ ⟨by rw [← h, ih.1], fun _ hb ↦ hb.elim (· ▸ hu) (ih.2 _)⟩,
            fun ⟨h, _⟩ ↦ by rw [h, ih.1]⟩
        | true =>
          dsimp only
          refine ⟨fun h ↦ (by cases h), fun ⟨_, h⟩ ↦ ?_⟩
          have hfalse : deletePairInBags u v bs = some (false, bs) :=
            (deletePairInBags_eq_some_false_iff u v).mpr
              ⟨rfl, fun _ hb ↦ h _ (List.mem_cons_of_mem B hb)⟩
          simp [hbs] at hfalse

theorem deletePairInBags_mem_of_eq_none {u : V₁} {v : V₂} :
    ∀ {bags : List (Bag V₁ V₂)}, deletePairInBags u v bags = none →
      ∃ B ∈ bags, u ∈ B.left ∧ v ∉ B.right
  | [], h => by simp [deletePairInBags] at h
  | B :: bs, h => by
    rw [deletePairInBags] at h; by_cases hu : u ∈ B.left
    · simp only [hu, ↓reduceDIte] at h; by_cases hv : v ∈ B.right
      · simp only [hv, ↓reduceDIte] at h; split_ifs at h
      · exact ⟨B, List.mem_cons_self, hu, hv⟩
    · simp only [hu, ↓reduceDIte] at h; rcases hbs : deletePairInBags u v bs with _ | ⟨_, _⟩
      · obtain ⟨B₀, hB₀, hu₀, hv₀⟩ := deletePairInBags_mem_of_eq_none hbs
        exact ⟨B₀, List.mem_cons_of_mem B hB₀, hu₀, hv₀⟩
      · simp [hbs] at h

theorem deletePairInBags_ne_none_of_consistent {u : V₁} {v : V₂} {Φ : V₁ → V₂}
    {bags : List (Bag V₁ V₂)} (hcons : ∀ B ∈ bags, B.ConsistentWith Φ) (huv : Φ u = v) :
    deletePairInBags u v bags ≠ none := fun hnone ↦
  let ⟨B, hB, _, hv⟩ := deletePairInBags_mem_of_eq_none hnone
  hv (huv ▸ (Bag.consistentWith_def B Φ).mp (hcons B hB) u ‹_›)

theorem deletePairInBags_inv {u : V₁} {v : V₂} :
    ∀ {bags bs' : List (Bag V₁ V₂)}, deletePairInBags u v bags = some (true, bs') →
      bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) →
      bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) →
      (∃ B₀ ∈ bags, u ∈ B₀.left ∧ v ∈ B₀.right) ∧
        bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
        bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
        (∀ B' ∈ bs', ∃ B ∈ bags, B'.left ⊆ B.left ∧ B'.right ⊆ B.right) ∧
        (bs'.map Bag.left).toFinset.biUnion id =
          ((bags.map Bag.left).toFinset.biUnion id).erase u ∧
        (bs'.map Bag.right).toFinset.biUnion id =
          ((bags.map Bag.right).toFinset.biUnion id).erase v
  | [], _, h, _, _ => by simp [deletePairInBags] at h
  | B :: bs, bs', h, hL, hR => by
    rw [List.pairwise_cons] at hL hR; rw [deletePairInBags] at h; by_cases hu : u ∈ B.left
    · simp only [hu, ↓reduceDIte] at h; by_cases hv : v ∈ B.right; swap; · simp [hv] at h
      have hu_rest := notMem_biUnion_of_disjoint hu hL.1
      have hv_rest := notMem_biUnion_of_disjoint hv hR.1
      by_cases hne : (B.left.erase u).Nonempty
      · simp only [hv, hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
        exact ⟨⟨B, List.mem_cons_self, hu, hv⟩,
          List.pairwise_cons.mpr ⟨fun _ h₁ ↦ (hL.1 _ h₁).mono_left (Finset.erase_subset ..), hL.2⟩,
          List.pairwise_cons.mpr ⟨fun _ h₁ ↦ (hR.1 _ h₁).mono_left (Finset.erase_subset ..), hR.2⟩,
          fun _ h₁ ↦ (List.mem_cons.mp h₁).elim
            (· ▸ ⟨_, List.mem_cons_self, Finset.erase_subset .., Finset.erase_subset ..⟩)
            (fun hb ↦ ⟨_, List.mem_cons_of_mem B hb, Finset.Subset.rfl, Finset.Subset.rfl⟩),
          by simp [erase_union_of_notMem_right hu_rest],
          by simp [erase_union_of_notMem_right hv_rest]⟩
      · simp only [hv, hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
        have hBL : B.left = {u} := ((Finset.erase_eq_empty_iff B.left u).mp
          (Finset.not_nonempty_iff_eq_empty.mp hne)).resolve_left B.nonempty_left.ne_empty
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [← B.card_eq, hBL, Finset.card_singleton])
        have hBR : B.right = {v} := (Finset.mem_singleton.mp (hw ▸ hv)) ▸ hw
        exact ⟨⟨B, List.mem_cons_self, hu, hv⟩, hL.2, hR.2,
          fun B' hB' ↦ ⟨B', List.mem_cons_of_mem B hB', Finset.Subset.rfl, Finset.Subset.rfl⟩,
          by simpa [hBL] using singleton_union_erase_eq hu_rest,
          by simpa [hBR] using singleton_union_erase_eq hv_rest⟩
    · simp only [hu, ↓reduceDIte] at h
      rcases hbs : deletePairInBags u v bs with _ | ⟨b, rest⟩
      · simp [hbs] at h
      · cases b with
        | false => simp [hbs] at h
        | true =>
          simp only [hbs, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
          obtain ⟨⟨B₀, hB₀, hu₀, hv₀⟩, hrestL, hrestR, hsub, hunL, hunR⟩ :=
            deletePairInBags_inv hbs hL.2 hR.2
          exact ⟨⟨B₀, List.mem_cons_of_mem B hB₀, hu₀, hv₀⟩,
            List.pairwise_cons.mpr ⟨fun B' hB' ↦ (hL.1 _ (hsub B' hB').choose_spec.1).mono_right
              (hsub B' hB').choose_spec.2.1, hrestL⟩,
            List.pairwise_cons.mpr ⟨fun B' hB' ↦ (hR.1 _ (hsub B' hB').choose_spec.1).mono_right
              (hsub B' hB').choose_spec.2.2, hrestR⟩,
            fun B' hB' ↦ (List.mem_cons.mp hB').elim
              (· ▸ ⟨_, List.mem_cons_self, Finset.Subset.rfl, Finset.Subset.rfl⟩)
              (fun hb ↦ let ⟨B₁, hB₁, sL, sR⟩ := hsub B' hb
                ⟨B₁, List.mem_cons_of_mem _ hB₁, sL, sR⟩),
            by simp [hunL, union_erase_of_notMem_left hu],
            by simp [hunR, union_erase_of_notMem_left (Finset.disjoint_right.mp (hR.1 B₀ hB₀) hv₀)]⟩

theorem deletePairInBags_consistent {u : V₁} {v : V₂} {Φ : V₁ → V₂} (hΦ : Function.Injective Φ)
    (huv : Φ u = v) : ∀ {bags bs' : List (Bag V₁ V₂)} {found : Bool},
      deletePairInBags u v bags = some (found, bs') →
      (∀ B ∈ bags, B.ConsistentWith Φ) → ∀ B' ∈ bs', B'.ConsistentWith Φ
  | [], _, _, h, _ => by
    simp only [deletePairInBags_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; simp
  | B :: bs, bs', _, h, hcons => by
    rw [deletePairInBags] at h; by_cases hu : u ∈ B.left
    · simp only [hu, ↓reduceDIte] at h; split_ifs at h with hv hne
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        intro B₁ hB₁; rcases List.mem_cons.mp hB₁ with rfl | hB₁
        · rw [Bag.consistentWith_def]; intro x hx; rw [Finset.mem_erase] at hx ⊢
          exact ⟨fun hfx ↦ hx.1 (hΦ (hfx.trans huv.symm)),
            (Bag.consistentWith_def B Φ).mp (hcons B List.mem_cons_self) x hx.2⟩
        · exact hcons B₁ (List.mem_cons_of_mem B hB₁)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact fun B₁ hB₁ ↦ hcons B₁ (List.mem_cons_of_mem B hB₁)
    · simp only [hu, ↓reduceDIte] at h
      rcases hbs : deletePairInBags u v bs with _ | ⟨_, rest⟩; · simp [hbs] at h
      simp only [hbs, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      intro B₁ hB₁; rcases List.mem_cons.mp hB₁ with rfl | hb
      · exact hcons _ List.mem_cons_self
      · exact deletePairInBags_consistent hΦ huv hbs
          (fun B₀ hB₀ ↦ hcons B₀ (List.mem_cons_of_mem B hB₀)) B₁ hb

private def deletePairInCollectionAtAux (u : V₁) (v : V₂) (C : Collection V₁ V₂) (n : ℕ)
    (P : Finset V₁) (Q : Finset V₂) (hP : P ∈ (C.level n).left) (hu : u ∈ P)
    (hQ : Q ∈ (C.level n).right) (hv : v ∈ Q) :
    Option (Bag V₁ V₂) × Option (Collection V₁ V₂) :=
  let C' := C.eraseBlocks n P Q hP hQ
  (if hne : (P.erase u).Nonempty then
    some ⟨P.erase u, Q.erase v, hne, by
      rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv,
        (C.level n).card_left_mem P hP, (C.level n).card_right_mem Q hQ]⟩
   else none, if C'.support.Nonempty then some C' else none)

private noncomputable def deletePairInCollectionAt (u : V₁) (v : V₂) (C : Collection V₁ V₂)
    (hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P) :
    Option (Option (Bag V₁ V₂) × Option (Collection V₁ V₂)) :=
  let n := Classical.choose hC; have hn := Classical.choose_spec hC
  let P := Classical.choose hn.2; have hP := Classical.choose_spec hn.2
  let _ : Decidable (∃ Q ∈ (C.level n).right, v ∈ Q) := Classical.propDecidable _
  if hQex : ∃ Q ∈ (C.level n).right, v ∈ Q then
    let Q := Classical.choose hQex; have hQ := Classical.choose_spec hQex
    some (deletePairInCollectionAtAux u v C n P Q hP.1 hP.2 hQ.1 hQ.2)
  else none

private theorem deletePairInCollectionAt_ne_none_of_consistent {u : V₁} {v : V₂} {Φ : V₁ → V₂}
    {C : Collection V₁ V₂} (hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P)
    (hcons : C.ConsistentWith Φ) (huv : Φ u = v) :
    deletePairInCollectionAt u v C hC ≠ none := by
  rw [deletePairInCollectionAt]; have hn := Classical.choose_spec hC
  have hP := Classical.choose_spec hn.2
  have hQex : ∃ Q ∈ (C.level (Classical.choose hC)).right, v ∈ Q :=
    ⟨(Classical.choose hn.2).image Φ, (CollectionLevel.consistentWith_def _ Φ).mp
      ((Collection.consistentWith_def _ Φ).mp hcons _) _ hP.1,
      Finset.mem_image.mpr ⟨u, hP.2, huv⟩⟩
  simp [hQex]

private theorem deletePairInCollectionAt_unwrap {u : V₁} {v : V₂} {C : Collection V₁ V₂}
    (hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P)
    {ob : Option (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : deletePairInCollectionAt u v C hC = some (ob, oc)) :
    ∃ (n : ℕ) (P : Finset V₁) (Q : Finset V₂) (_hn : n ∈ C.support)
      (hP : P ∈ (C.level n).left) (hu : u ∈ P) (hQ : Q ∈ (C.level n).right) (hv : v ∈ Q),
      (ob, oc) = deletePairInCollectionAtAux u v C n P Q hP hu hQ hv := by
  rw [deletePairInCollectionAt] at h
  have hn := Classical.choose_spec hC; have hP := Classical.choose_spec hn.2
  by_cases hQex : ∃ Q ∈ (C.level (Classical.choose hC)).right, v ∈ Q
  · simp only [hQex, ↓reduceDIte, Option.some.injEq] at h
    exact ⟨_, _, _, hn.1, hP.1, hP.2, (Classical.choose_spec hQex).1,
      (Classical.choose_spec hQex).2, h.symm⟩
  · simp [hQex] at h

private theorem deletePairInCollectionAt_inv {α₁ α₂ : Type*}
    {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {u : V₁} {v : V₂} {C : Collection V₁ V₂}
    (hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P) (hWF : C.WellFormed l₁ l₂)
    {ob : Option (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : deletePairInCollectionAt u v C hC = some (ob, oc)) :
    u ∈ C.leftNodes ∧ v ∈ C.rightNodes ∧
      (∀ C', oc = some C' →
        C'.WellFormed l₁ l₂ ∧ C'.leftNodes ⊆ C.leftNodes ∧ C'.rightNodes ⊆ C.rightNodes) ∧
      (Option.elim ob (∅ : Finset V₁) Bag.left ∪
        Option.elim oc (∅ : Finset V₁) Collection.leftNodes = C.leftNodes.erase u) ∧
      (Option.elim ob (∅ : Finset V₂) Bag.right ∪
        Option.elim oc (∅ : Finset V₂) Collection.rightNodes = C.rightNodes.erase v) ∧
      (∀ B, ob = some B → B.left ⊆ C.leftNodes ∧ B.right ⊆ C.rightNodes ∧
        ∀ C', oc = some C' → Disjoint B.left C'.leftNodes ∧ Disjoint B.right C'.rightNodes) := by
  obtain ⟨n, P, Q, hn, hP, hu, hQ, hv, heq⟩ := deletePairInCollectionAt_unwrap hC h
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp only [deletePairInCollectionAtAux] at h1 h2; subst h1 h2
  set C' := C.eraseBlocks n P Q hP hQ
  have hCL := Collection.eraseBlocks_leftNodes_eq hWF hn hP hQ
  have hCR := Collection.eraseBlocks_rightNodes_eq hWF hn hP hQ
  have hPC : P ⊆ C.leftNodes :=
    fun _ hx ↦ C.mem_leftNodes_iff.mpr ⟨P, C.mem_leftBlocks_iff.mpr ⟨n, hn, hP⟩, hx⟩
  have hQC : Q ⊆ C.rightNodes :=
    fun _ hy ↦ C.mem_rightNodes_iff.mpr ⟨Q, C.mem_rightBlocks_iff.mpr ⟨n, hn, hQ⟩, hy⟩
  have hEmpty : ¬C'.support.Nonempty → C.leftNodes \ P = ∅ ∧ C.rightNodes \ Q = ∅ := fun hs ↦ by
    rw [← hCL, ← hCR, Collection.leftNodes_def, Collection.rightNodes_def,
      Collection.leftBlocks_def, Collection.rightBlocks_def, Finset.not_nonempty_iff_eq_empty.mp hs]
    simp
  have hEL : (if C'.support.Nonempty then some C' else none).elim ∅ Collection.leftNodes =
      C.leftNodes \ P := by
    split_ifs with hs; exacts [hCL, (hEmpty hs).1.symm]
  have hER : (if C'.support.Nonempty then some C' else none).elim ∅ Collection.rightNodes =
      C.rightNodes \ Q := by
    split_ifs with hs; exacts [hCR, (hEmpty hs).2.symm]
  have hne_iff : (P.erase u).Nonempty ↔ (Q.erase v).Nonempty := by
    simp only [← Finset.card_pos, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv,
      (C.level n).card_left_mem P hP, (C.level n).card_right_mem Q hQ]
  refine ⟨hPC hu, hQC hv, fun C₁ hC₁ ↦ ?_, ?_, ?_, fun B hB ↦ ?_⟩
  · split_ifs at hC₁ with hsupp; cases Option.some.inj hC₁
    exact ⟨Collection.eraseBlocks_wellFormed hWF hn hP hQ hsupp,
      hCL ▸ Finset.sdiff_subset, hCR ▸ Finset.sdiff_subset⟩
  · rw [hEL]; by_cases hne : (P.erase u).Nonempty
    · simpa [hne] using erase_union_sdiff_eq hu hPC
    · have hP : P = {u} := ((Finset.erase_eq_empty_iff P u).mp
        (Finset.not_nonempty_iff_eq_empty.mp hne)).resolve_left
        (Finset.nonempty_iff_ne_empty.mp ⟨u, hu⟩)
      rw [dite_eq_right_of_eq_false (eq_false hne), Option.elim_none, Finset.empty_union, hP,
        Finset.sdiff_singleton_eq_erase]
  · rw [hER]; by_cases hne : (P.erase u).Nonempty
    · have hneR : (Q.erase v).Nonempty := hne_iff.mp hne
      simpa [hne, hneR] using erase_union_sdiff_eq hv hQC
    · have hneR : ¬(Q.erase v).Nonempty := mt hne_iff.mpr hne
      have hQ : Q = {v} := ((Finset.erase_eq_empty_iff Q v).mp
        (Finset.not_nonempty_iff_eq_empty.mp hneR)).resolve_left
        (Finset.nonempty_iff_ne_empty.mp ⟨v, hv⟩)
      rw [dite_eq_right_of_eq_false (eq_false hne), Option.elim_none, Finset.empty_union, hQ,
        Finset.sdiff_singleton_eq_erase]
  · by_cases hne : (P.erase u).Nonempty; swap; · simp [hne] at hB
    simp only [hne, ↓reduceDIte, Option.some.injEq] at hB; subst hB
    refine ⟨(Finset.erase_subset u P).trans hPC, (Finset.erase_subset v Q).trans hQC,
      fun C₁ hC₁ ↦ ?_⟩
    split_ifs at hC₁; cases Option.some.inj hC₁
    exact ⟨Finset.disjoint_left.mpr fun _ hx hc ↦
        (Finset.mem_sdiff.mp (hCL ▸ hc)).2 (Finset.mem_of_mem_erase hx),
      Finset.disjoint_left.mpr fun _ hy hc ↦
        (Finset.mem_sdiff.mp (hCR ▸ hc)).2 (Finset.mem_of_mem_erase hy)⟩

private theorem deletePairInCollectionAt_consistent {α₁ α₂ : Type*}
    {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {u : V₁} {v : V₂} {Φ : V₁ → V₂}
    (hΦ : Function.Injective Φ) (huv : Φ u = v) {C : Collection V₁ V₂}
    (hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P)
    (hWF : C.WellFormed l₁ l₂) (hcons : C.ConsistentWith Φ)
    {ob : Option (Bag V₁ V₂)} {oc : Option (Collection V₁ V₂)}
    (h : deletePairInCollectionAt u v C hC = some (ob, oc)) :
    (∀ B, ob = some B → B.ConsistentWith Φ) ∧ ∀ C', oc = some C' → C'.ConsistentWith Φ := by
  obtain ⟨n, P, Q, hn, hP, hu, hQ, hv, heq⟩ := deletePairInCollectionAt_unwrap hC h
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp only [deletePairInCollectionAtAux] at h1 h2; subst h1 h2
  have himg : P.image Φ = Q := by
    have hPim := (CollectionLevel.consistentWith_def _ Φ).mp
      ((Collection.consistentWith_def _ Φ).mp hcons _) _ hP
    by_contra hne; exact Finset.disjoint_left.mp (hWF.pairwise_rightBlocks
      (C.mem_rightBlocks_iff.mpr ⟨_, hn, hPim⟩) (C.mem_rightBlocks_iff.mpr ⟨_, hn, hQ⟩) hne)
      (Finset.mem_image.mpr ⟨u, hu, huv⟩) hv
  refine ⟨fun B hB ↦ ?_, fun C₁ hC₁ ↦ ?_⟩
  · by_cases hne : (P.erase u).Nonempty; swap; · simp [hne] at hB
    simp only [hne, ↓reduceDIte, Option.some.injEq] at hB; subst hB
    rw [Bag.consistentWith_def]; intro x hx; rw [Finset.mem_erase] at hx ⊢
    exact ⟨fun hfx ↦ hx.1 (hΦ (hfx.trans huv.symm)), himg ▸ Finset.mem_image_of_mem Φ hx.2⟩
  · split_ifs at hC₁
    exact Option.some.inj hC₁ ▸ Collection.eraseBlocks_consistentWith hcons hΦ hP hQ himg

/-- Search `collections` for a collection `C`, level `n ∈ C.support`, and block
`P ∈ (C.level n).left` containing `u`; find a matching `Q ∈ (C.level n).right` containing `v`;
remove `(P, Q)` from `C` (keeping `C'` iff `C'.support.Nonempty`); and return `(P \ {u}, Q \ {v})`
as an optional new bag when `(P.erase u).Nonempty`. -/
noncomputable def deletePairInCollections (u : V₁) (v : V₂) :
    List (Collection V₁ V₂) → Option (Option (Bag V₁ V₂) × List (Collection V₁ V₂))
  | [] => none
  | C :: cs =>
    if hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P then
      match deletePairInCollectionAt u v C hC with
      | none => none
      | some (ob, some C') => some (ob, C' :: cs)
      | some (ob, none) => some (ob, cs)
    else match deletePairInCollections u v cs with
      | none => none | some (ob, cs') => some (ob, C :: cs')

@[simp] theorem deletePairInCollections_nil (u : V₁) (v : V₂) :
    deletePairInCollections u v ([] : List (Collection V₁ V₂)) = none := by
  rw [deletePairInCollections]

theorem deletePairInCollections_cons (u : V₁) (v : V₂) (C : Collection V₁ V₂)
    (cs : List (Collection V₁ V₂)) :
    deletePairInCollections u v (C :: cs) =
      if hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P then
        let n := Classical.choose hC
        let hn := Classical.choose_spec hC
        let P := Classical.choose hn.2
        let hP := Classical.choose_spec hn.2
        if hQex : ∃ Q ∈ (C.level n).right, v ∈ Q then
          let Q := Classical.choose hQex
          let hQ := Classical.choose_spec hQex
          let C' := C.eraseBlocks n P Q hP.1 hQ.1
          let ob : Option (Bag V₁ V₂) :=
            if hne : (P.erase u).Nonempty then
              some ⟨P.erase u, Q.erase v, hne, by
                rw [Finset.card_erase_of_mem hP.2, Finset.card_erase_of_mem hQ.2,
                  (C.level n).card_left_mem P hP.1, (C.level n).card_right_mem Q hQ.1]⟩
            else none
          some (ob, if C'.support.Nonempty then C' :: cs else cs)
        else none
      else match deletePairInCollections u v cs with
        | none => none | some (ob, cs') => some (ob, C :: cs') := by
  rw [deletePairInCollections]
  by_cases hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P
  · simp only [hC, ↓reduceDIte, deletePairInCollectionAt, deletePairInCollectionAtAux]
    by_cases hQex : ∃ Q ∈ (C.level (Classical.choose hC)).right, v ∈ Q
    · simp only [hQex, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [hQex, ↓reduceDIte]
  · simp only [hC, ↓reduceDIte]
    rcases deletePairInCollections u v cs with _ | ⟨_, _⟩ <;> rfl

theorem deletePairInCollections_def (u : V₁) (v : V₂) (cols : List (Collection V₁ V₂)) :
    deletePairInCollections u v cols =
      match cols with
      | [] => none
      | C :: cs =>
        if hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P then
          let n := Classical.choose hC
          let hn := Classical.choose_spec hC
          let P := Classical.choose hn.2
          let hP := Classical.choose_spec hn.2
          if hQex : ∃ Q ∈ (C.level n).right, v ∈ Q then
            let Q := Classical.choose hQex
            let hQ := Classical.choose_spec hQex
            let C' := C.eraseBlocks n P Q hP.1 hQ.1
            let ob : Option (Bag V₁ V₂) :=
              if hne : (P.erase u).Nonempty then
                some ⟨P.erase u, Q.erase v, hne, by
                  rw [Finset.card_erase_of_mem hP.2, Finset.card_erase_of_mem hQ.2,
                    (C.level n).card_left_mem P hP.1, (C.level n).card_right_mem Q hQ.1]⟩
              else none
            some (ob, if C'.support.Nonempty then C' :: cs else cs)
          else none
        else match deletePairInCollections u v cs with
          | none => none | some (ob, cs') => some (ob, C :: cs') := by
  cases cols with
  | nil => exact deletePairInCollections_nil u v
  | cons C cs => exact deletePairInCollections_cons u v C cs

theorem deletePairInCollections_ne_none_of_consistent {u : V₁} {v : V₂} {Φ : V₁ → V₂}
    {cs : List (Collection V₁ V₂)} (hmem : ∃ C ∈ cs, u ∈ C.leftNodes)
    (hcons : ∀ C ∈ cs, C.ConsistentWith Φ) (huv : Φ u = v) :
    deletePairInCollections u v cs ≠ none := by
  induction cs with
  | nil => rcases hmem with ⟨_, h, _⟩; cases h
  | cons C ts ih =>
    rw [deletePairInCollections]; by_cases hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P
    · simp only [hC, ↓reduceDIte]
      have hne :=
        deletePairInCollectionAt_ne_none_of_consistent hC (hcons C List.mem_cons_self) huv
      rcases hres : deletePairInCollectionAt u v C hC with _ | ⟨_, _ | _⟩
      · exact absurd hres hne
      · simp
      · simp
    · simp only [hC, ↓reduceDIte]
      have huC : u ∉ C.leftNodes := fun hu ↦ by
        obtain ⟨P, hPB, huP⟩ := C.mem_leftNodes_iff.mp hu
        obtain ⟨n, hn, hPn⟩ := C.mem_leftBlocks_iff.mp hPB; exact hC ⟨n, hn, P, hPn, huP⟩
      obtain ⟨C', hC', huC'⟩ := hmem
      have hne := ih ((List.mem_cons.mp hC').elim (fun e ↦ absurd (e ▸ huC') huC)
        fun h ↦ ⟨C', h, huC'⟩) (fun C' hC' ↦ hcons C' (List.mem_cons_of_mem C hC'))
      rcases hts : deletePairInCollections u v ts with _ | _
      · exact absurd hts hne
      · simp

theorem deletePairInCollections_inv {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {u : V₁}
    {v : V₂} : ∀ {cs cs' : List (Collection V₁ V₂)} {ob : Option (Bag V₁ V₂)},
      deletePairInCollections u v cs = some (ob, cs') → (∀ C ∈ cs, C.WellFormed l₁ l₂) →
      cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) →
      cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) →
      (∃ C₀ ∈ cs, u ∈ C₀.leftNodes ∧ v ∈ C₀.rightNodes) ∧
        (∀ C' ∈ cs', C'.WellFormed l₁ l₂) ∧
        cs'.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) ∧
        cs'.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) ∧
        (∀ C' ∈ cs', ∃ C ∈ cs, C'.leftNodes ⊆ C.leftNodes ∧ C'.rightNodes ⊆ C.rightNodes) ∧
        (Option.elim ob (∅ : Finset V₁) Bag.left ∪
          cs'.foldr (fun (C : Collection V₁ V₂) acc ↦ C.leftNodes ∪ acc) ∅ =
          (cs.foldr (fun (C : Collection V₁ V₂) acc ↦ C.leftNodes ∪ acc) ∅).erase u) ∧
        (Option.elim ob (∅ : Finset V₂) Bag.right ∪
          cs'.foldr (fun (C : Collection V₁ V₂) acc ↦ C.rightNodes ∪ acc) ∅ =
          (cs.foldr (fun (C : Collection V₁ V₂) acc ↦ C.rightNodes ∪ acc) ∅).erase v) ∧
        (∀ B, ob = some B → (∃ C ∈ cs, B.left ⊆ C.leftNodes ∧ B.right ⊆ C.rightNodes) ∧
          ∀ C' ∈ cs', Disjoint B.left C'.leftNodes ∧ Disjoint B.right C'.rightNodes)
  | [], _, _, h, _, _, _ => by simp at h
  | C :: ts, cs', ob, h, hWF, hL, hR => by
    rw [List.pairwise_cons] at hL hR; have hWFC := hWF C List.mem_cons_self
    have hWFts : ∀ C' ∈ ts, C'.WellFormed l₁ l₂ :=
      fun C' hC' ↦ hWF C' (List.mem_cons_of_mem C hC')
    rw [deletePairInCollections] at h
    by_cases hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P
    · simp only [hC, ↓reduceDIte] at h
      rcases hres : deletePairInCollectionAt u v C hC with _ | ⟨ob₀, oc⟩; · simp [hres] at h
      obtain ⟨huC, hvC, hocWF, hunL, hunR, hBprop⟩ := deletePairInCollectionAt_inv hC hWFC hres
      have hu_ts := notMem_foldr_of_disjoint Collection.leftNodes huC hL.1
      have hv_ts := notMem_foldr_of_disjoint Collection.rightNodes hvC hR.1
      have hmatch : ob = ob₀ ∧ cs' = Option.elim oc ts (· :: ts) := by
        cases oc with
        | none => simp only [hres, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm,
          h.2.symm⟩
        | some C₀ =>
          simp only [hres, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
      rcases hmatch with ⟨rfl, rfl⟩
      have hfL : (Option.elim oc ts (· :: ts)).foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅ =
          Option.elim oc ∅ Collection.leftNodes ∪ ts.foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅ := by
        cases oc <;> simp
      have hfR : (Option.elim oc ts (· :: ts)).foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅ =
          Option.elim oc ∅ Collection.rightNodes ∪ ts.foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅ := by
        cases oc <;> simp
      refine ⟨⟨C, List.mem_cons_self, huC, hvC⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun B hB ↦ ?_⟩
      · cases oc with
        | none => exact fun C₁ h₁ ↦ hWFts C₁ h₁
        | some C₀ => exact fun C₁ h₁ ↦ (List.mem_cons.mp h₁).elim (· ▸ (hocWF C₀ rfl).1) (hWFts C₁)
      · cases oc with
        | none => exact hL.2
        | some C₀ =>
          exact List.pairwise_cons.mpr ⟨fun C₁ h₁ ↦ (hL.1 C₁ h₁).mono_left (hocWF C₀ rfl).2.1, hL.2⟩
      · cases oc with
        | none => exact hR.2
        | some C₀ =>
          exact List.pairwise_cons.mpr ⟨fun C₁ h₁ ↦ (hR.1 C₁ h₁).mono_left (hocWF C₀ rfl).2.2, hR.2⟩
      · cases oc with
        | none => exact fun C₁ h₁ ↦ ⟨C₁, List.mem_cons_of_mem C h₁, Finset.Subset.rfl,
          Finset.Subset.rfl⟩
        | some C₀ =>
          exact fun C₁ h₁ ↦ (List.mem_cons.mp h₁).elim
            (· ▸ ⟨C, List.mem_cons_self, (hocWF C₀ rfl).2.1, (hocWF C₀ rfl).2.2⟩)
            fun h' ↦ ⟨C₁, List.mem_cons_of_mem C h', Finset.Subset.rfl, Finset.Subset.rfl⟩
      · rw [hfL, ← Finset.union_assoc, hunL, List.foldr_cons]
        exact erase_union_of_notMem_right hu_ts
      · rw [hfR, ← Finset.union_assoc, hunR, List.foldr_cons]
        exact erase_union_of_notMem_right hv_ts
      · refine ⟨⟨C, List.mem_cons_self, (hBprop B hB).1, (hBprop B hB).2.1⟩, fun C₁ h₁ ↦ ?_⟩
        cases oc
        · exact ⟨(hL.1 C₁ h₁).mono_left (hBprop B hB).1, (hR.1 C₁ h₁).mono_left (hBprop B hB).2.1⟩
        · exact (List.mem_cons.mp h₁).elim (fun e ↦ e ▸ (hBprop B hB).2.2 _ rfl)
            fun h' ↦ ⟨(hL.1 C₁ h').mono_left (hBprop B hB).1,
              (hR.1 C₁ h').mono_left (hBprop B hB).2.1⟩
    · simp only [hC, ↓reduceDIte] at h
      have huC : u ∉ C.leftNodes := fun hu ↦ by
        obtain ⟨P, hPB, huP⟩ := C.mem_leftNodes_iff.mp hu
        obtain ⟨n, hn, hPn⟩ := C.mem_leftBlocks_iff.mp hPB; exact hC ⟨n, hn, P, hPn, huP⟩
      rcases hts : deletePairInCollections u v ts with _ | ⟨ob₀, ts'⟩; · simp [hts] at h
      simp only [hts, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      obtain ⟨⟨C₀, hC₀, hu₀, hv₀⟩, hWFts', hts'L, hts'R, hsub, hunL, hunR, hBprop⟩ :=
        deletePairInCollections_inv hts hWFts hL.2 hR.2
      refine ⟨⟨C₀, List.mem_cons_of_mem C hC₀, hu₀, hv₀⟩,
        fun C₁ h₁ ↦ (List.mem_cons.mp h₁).elim (· ▸ hWFC) (hWFts' C₁),
        List.pairwise_cons.mpr ⟨fun C₁ h₁ ↦ (hL.1 _ (hsub C₁ h₁).choose_spec.1).mono_right
          (hsub C₁ h₁).choose_spec.2.1, hts'L⟩,
        List.pairwise_cons.mpr ⟨fun C₁ h₁ ↦ (hR.1 _ (hsub C₁ h₁).choose_spec.1).mono_right
          (hsub C₁ h₁).choose_spec.2.2, hts'R⟩,
        fun C₁ h₁ ↦ (List.mem_cons.mp h₁).elim
          (· ▸ ⟨_, List.mem_cons_self, Finset.Subset.rfl, Finset.Subset.rfl⟩)
          (fun h' ↦ let ⟨C₂, hC₂, hL', hR'⟩ := hsub C₁ h'
            ⟨C₂, List.mem_cons_of_mem _ hC₂, hL', hR'⟩),
        by rw [List.foldr_cons, Finset.union_left_comm, hunL, List.foldr_cons]
           exact union_erase_of_notMem_left huC,
        by rw [List.foldr_cons, Finset.union_left_comm, hunR, List.foldr_cons]
           exact union_erase_of_notMem_left (Finset.disjoint_right.mp (hR.1 C₀ hC₀) hv₀),
        fun B hB ↦ let ⟨⟨C₁, hC₁, hBL, hBR⟩, hdisj⟩ := hBprop B hB
          ⟨⟨C₁, List.mem_cons_of_mem C hC₁, hBL, hBR⟩, fun C₂ h₂ ↦ (List.mem_cons.mp h₂).elim
            (fun e ↦ e ▸ ⟨(hL.1 C₁ hC₁).symm.mono_left hBL, (hR.1 C₁ hC₁).symm.mono_left hBR⟩)
            (hdisj C₂)⟩⟩

theorem deletePairInCollections_consistent {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {u : V₁} {v : V₂} {Φ : V₁ → V₂} (hΦ : Function.Injective Φ) (huv : Φ u = v) :
    ∀ {cs cs' : List (Collection V₁ V₂)} {ob : Option (Bag V₁ V₂)},
      deletePairInCollections u v cs = some (ob, cs') →
      (∀ C ∈ cs, C.WellFormed l₁ l₂) → (∀ C ∈ cs, C.ConsistentWith Φ) →
      (∀ B, ob = some B → B.ConsistentWith Φ) ∧ ∀ C' ∈ cs', C'.ConsistentWith Φ
  | [], _, _, h, _, _ => by simp at h
  | C :: ts, cs', ob, h, hWF, hcons => by
    have hWFC := hWF C List.mem_cons_self; have hconsC := hcons C List.mem_cons_self
    rw [deletePairInCollections] at h
    by_cases hC : ∃ n ∈ C.support, ∃ P ∈ (C.level n).left, u ∈ P
    · simp only [hC, ↓reduceDIte] at h
      rcases hres : deletePairInCollectionAt u v C hC with _ | ⟨ob₀, oc⟩; · simp [hres] at h
      obtain ⟨hB, hC'⟩ := deletePairInCollectionAt_consistent hΦ huv hC hWFC hconsC hres
      have hm : ob = ob₀ ∧ cs' = Option.elim oc ts (· :: ts) := by
        cases oc with
        | none => simp only [hres, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm,
          h.2.symm⟩
        | some C₀ =>
          simp only [hres, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
      rcases hm with ⟨rfl, rfl⟩; refine ⟨hB, ?_⟩; cases oc <;> intro C₁ h₁
      · exact hcons C₁ (List.mem_cons_of_mem C h₁)
      · exact (List.mem_cons.mp h₁).elim (· ▸ hC' _ rfl) fun h' ↦ hcons C₁ (.tail C h')
    · simp only [hC, ↓reduceDIte] at h
      rcases hts : deletePairInCollections u v ts with _ | ⟨ob₀, ts'⟩; · simp [hts] at h
      simp only [hts, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      obtain ⟨hB, hts_cons⟩ := deletePairInCollections_consistent hΦ huv hts
        (fun C₁ h₁ ↦ hWF C₁ (List.mem_cons_of_mem C h₁))
        (fun C₁ h₁ ↦ hcons C₁ (List.mem_cons_of_mem C h₁))
      exact ⟨hB, fun C₁ h₁ ↦ (List.mem_cons.mp h₁).elim (· ▸ hconsC) (hts_cons C₁)⟩

/-- Remove the mapped node pair `(u, v)` from its owning bag or collection in `st`
(`article.tex:714`). -/
noncomputable def deleteNodePairFromState {α₁ α₂ : Type*} (u : V₁) (v : V₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  match deletePairInBags u v st.bags with
  | none => none
  | some (true, bs') => some ⟨st.nodeBij, st.labelBij, bs', st.collections⟩
  | some (false, _) =>
    match deletePairInCollections u v st.collections with
    | none => none
    | some (some Bnew, cs') => some ⟨st.nodeBij, st.labelBij, Bnew :: st.bags, cs'⟩
    | some (none, cs') => some ⟨st.nodeBij, st.labelBij, st.bags, cs'⟩

theorem deleteNodePairFromState_def {α₁ α₂ : Type*} (u : V₁) (v : V₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    deleteNodePairFromState u v st =
      match deletePairInBags u v st.bags with
      | none => none
      | some (true, bs') => some ⟨st.nodeBij, st.labelBij, bs', st.collections⟩
      | some (false, _) =>
        match deletePairInCollections u v st.collections with
        | none => none
        | some (some Bnew, cs') => some ⟨st.nodeBij, st.labelBij, Bnew :: st.bags, cs'⟩
        | some (none, cs') => some ⟨st.nodeBij, st.labelBij, st.bags, cs'⟩ := by
  rw [deleteNodePairFromState]
  rcases deletePairInBags u v st.bags with _ | ⟨_ | _, _⟩
  · rfl
  · rcases deletePairInCollections u v st.collections with _ | ⟨_ | _, _⟩ <;> rfl
  · rfl

theorem deleteNodePairFromState_eq_map {α₁ α₂ : Type*} {u : V₁} {v : V₂}
    (nb' nb : PartialBij V₁ V₂) (lb' lb : PartialBij α₁ α₂)
    (bs : List (Bag V₁ V₂)) (cs : List (Collection V₁ V₂)) :
    deleteNodePairFromState u v ⟨nb', lb', bs, cs⟩ =
      (deleteNodePairFromState u v ⟨nb, lb, bs, cs⟩).map
        fun s ↦ ⟨nb', lb', s.bags, s.collections⟩ := by
  simp only [deleteNodePairFromState_def]
  rcases deletePairInBags u v bs with _ | ⟨_ | _, _⟩
  · rfl
  · rcases deletePairInCollections u v cs with _ | ⟨_ | _, _⟩ <;> rfl
  · rfl

theorem deleteNodePairFromState_nodeBij_labelBij {α₁ α₂ : Type*} {u : V₁} {v : V₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : deleteNodePairFromState u v st = some st') :
    st'.nodeBij = st.nodeBij ∧ st'.labelBij = st.labelBij := by
  have h' : deleteNodePairFromState u v ⟨st.nodeBij, st.labelBij, st.bags, st.collections⟩ =
      some st' := h
  rw [deleteNodePairFromState_eq_map st.nodeBij st.nodeBij st.labelBij st.labelBij,
    Option.map_eq_some_iff] at h'
  rcases h' with ⟨s, _, rfl⟩; exact ⟨rfl, rfl⟩

end DeleteNodePair

section MapExtend

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

theorem deleteNodePairFromState_ne_none_of_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂} (hu : u ∉ st.nodeBij.dom)
    (hS : AlgoStructInv T₁ T₂ st) (hC : AlgoConsistent T₁ T₂ φ st) (huv : φ u = v) :
    deleteNodePairFromState u v st ≠ none := by
  rw [deleteNodePairFromState_def]
  have hnb := deletePairInBags_ne_none_of_consistent (fun B hB ↦ hC.bags_consistentWith hB) huv
  cases hbs : deletePairInBags u v st.bags with
  | none => exact absurd hbs hnb
  | some p =>
    rcases p with ⟨_ | _, _⟩
    · obtain ⟨rfl, hnot⟩ := (deletePairInBags_eq_some_false_iff u v).mp hbs
      have hu_in : u ∈ st.leftBlocks.biUnion id :=
        hS.leftBlocks_biUnion.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      rw [st.leftBlocks_biUnion_eq, Finset.mem_union] at hu_in; rcases hu_in with huB | huC
      · simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq] at huB
        obtain ⟨_, ⟨B, hB, rfl⟩, huB'⟩ := huB; exact absurd huB' (hnot B hB)
      · rw [mem_foldr_union_iff Collection.leftNodes] at huC
        have hnc := deletePairInCollections_ne_none_of_consistent huC
          (fun C hC' ↦ hC.collections_consistentWith hC') huv
        cases hcs : deletePairInCollections u v st.collections with
        | none => exact absurd hcs hnc | some q => rcases q with ⟨_ | _, _⟩ <;> simp
    · simp

theorem deleteNodePairFromState_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂}
    (h : deleteNodePairFromState u v st = some st')
    (hS : AlgoStructInv T₁ T₂ st) (hC : AlgoConsistent T₁ T₂ φ st) (huv : φ u = v) :
    (∀ B ∈ st'.bags, B.ConsistentWith φ) ∧ (∀ C ∈ st'.collections, C.ConsistentWith φ) := by
  rw [deleteNodePairFromState_def] at h; cases hbs : deletePairInBags u v st.bags with
  | none => simp [hbs] at h
  | some p =>
    rcases p with ⟨_ | _, bs'⟩
    · simp only [hbs] at h; cases hcs : deletePairInCollections u v st.collections with
      | none => simp [hcs] at h
      | some q =>
        rcases q with ⟨ob, cs'⟩
        obtain ⟨hBnew, hcs_cons⟩ := deletePairInCollections_consistent (EquivLike.injective φ) huv
          hcs (fun C hC' ↦ hS.collections_wellFormed hC')
          (fun C hC' ↦ hC.collections_consistentWith hC')
        cases ob with
        | none =>
          simp only [hcs, Option.some.injEq] at h; subst h
          exact ⟨fun _ hB' ↦ hC.bags_consistentWith hB', hcs_cons⟩
        | some Bnew =>
          simp only [hcs, Option.some.injEq] at h; subst h
          exact ⟨fun _ hB' ↦ (List.mem_cons.mp hB').elim
            (· ▸ hBnew Bnew rfl) (fun hb ↦ hC.bags_consistentWith hb), hcs_cons⟩
    · simp only [hbs, Option.some.injEq] at h; subst h
      exact ⟨deletePairInBags_consistent (EquivLike.injective φ) huv hbs
        (fun B hB' ↦ hC.bags_consistentWith hB'), fun C hC' ↦ hC.collections_consistentWith hC'⟩

private theorem deleteNodePairFromState_struct_parts
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂}
    (h : deleteNodePairFromState u v st = some st') (hS : AlgoStructInv T₁ T₂ st) :
    st'.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
      st'.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
      (∀ C ∈ st'.collections, C.WellFormed T₁.label T₂.label) ∧
      st'.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) ∧
      st'.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) ∧
      (∀ B ∈ st'.bags, ∀ C ∈ st'.collections,
        Disjoint B.left C.leftNodes ∧ Disjoint B.right C.rightNodes) ∧
      st'.leftBlocks.biUnion id = (st.leftBlocks.biUnion id).erase u ∧
      st'.rightBlocks.biUnion id = (st.rightBlocks.biUnion id).erase v := by
  rw [deleteNodePairFromState_def] at h; cases hbs : deletePairInBags u v st.bags with
  | none => simp [hbs] at h
  | some p =>
    rcases p with ⟨_ | _, bs'⟩
    · simp only [hbs] at h; obtain ⟨rfl, hu_bags⟩ := (deletePairInBags_eq_some_false_iff u v).mp hbs
      cases hcs : deletePairInCollections u v st.collections with
      | none => simp [hcs] at h
      | some q =>
        rcases q with ⟨ob, cs'⟩
        obtain ⟨⟨C₀, hC₀, _, hv₀⟩, hWF', hcs'L, hcs'R, hsubC, hunL, hunR, hBprop⟩ :=
          deletePairInCollections_inv hcs (fun C hC' ↦ hS.collections_wellFormed hC')
            hS.collections_pairwise_left hS.collections_pairwise_right
        have hu_bags_un := notMem_biUnion_of_disjoint (Finset.mem_singleton_self u)
          fun B hB ↦ Finset.disjoint_singleton_left.mpr (hu_bags B hB)
        have hv_bags_un := notMem_biUnion_of_disjoint hv₀
          fun B hB ↦ (hS.disjoint_bag_collection hB hC₀).2.symm
        cases ob with
        | none =>
          simp only [hcs, Option.some.injEq] at h; subst h
          simp only [Option.elim_none, Finset.empty_union] at hunL hunR
          exact ⟨hS.bags_pairwise_left, hS.bags_pairwise_right, hWF', hcs'L, hcs'R,
            fun B hB C' hC' ↦ let ⟨C₁, hC₁, hL, hR⟩ := hsubC C' hC'
              ⟨(hS.disjoint_bag_collection hB hC₁).1.mono_right hL,
               (hS.disjoint_bag_collection hB hC₁).2.mono_right hR⟩,
            by simp only [AlgoState.leftBlocks_biUnion_eq, hunL]
               exact union_erase_of_notMem_left hu_bags_un,
            by simp only [AlgoState.rightBlocks_biUnion_eq, hunR]
               exact union_erase_of_notMem_left hv_bags_un⟩
        | some Bnew =>
          simp only [hcs, Option.some.injEq] at h; subst h
          obtain ⟨⟨C₁, hC₁, hBL, hBR⟩, hBdisj⟩ := hBprop Bnew rfl
          simp only [Option.elim_some] at hunL hunR
          refine ⟨List.pairwise_cons.mpr ⟨fun B hB ↦
              (hS.disjoint_bag_collection hB hC₁).1.symm.mono_left hBL, hS.bags_pairwise_left⟩,
            List.pairwise_cons.mpr ⟨fun B hB ↦
              (hS.disjoint_bag_collection hB hC₁).2.symm.mono_left hBR, hS.bags_pairwise_right⟩,
            hWF', hcs'L, hcs'R, fun B hB C' hC' ↦ (List.mem_cons.mp hB).elim (· ▸ hBdisj C' hC')
              fun hb ↦ let ⟨C₂, hC₂, hL, hR⟩ := hsubC C' hC'
                ⟨(hS.disjoint_bag_collection hb hC₂).1.mono_right hL,
                 (hS.disjoint_bag_collection hb hC₂).2.mono_right hR⟩,
            ?_, ?_⟩
          · simp only [AlgoState.leftBlocks_biUnion_eq, List.map_cons, List.toFinset_cons,
              Finset.biUnion_insert, id_eq]
            rw [Finset.union_right_comm, hunL, Finset.union_comm]
            exact union_erase_of_notMem_left hu_bags_un
          · simp only [AlgoState.rightBlocks_biUnion_eq, List.map_cons, List.toFinset_cons,
              Finset.biUnion_insert, id_eq]
            rw [Finset.union_right_comm, hunR, Finset.union_comm]
            exact union_erase_of_notMem_left hv_bags_un
    · simp only [hbs, Option.some.injEq] at h; subst h
      obtain ⟨⟨B₀, hB₀, hu₀, hv₀⟩, hbsL, hbsR, hsub, hunL, hunR⟩ :=
        deletePairInBags_inv hbs hS.bags_pairwise_left hS.bags_pairwise_right
      have hu_cols := notMem_foldr_of_disjoint Collection.leftNodes hu₀
        fun C hC ↦ (hS.disjoint_bag_collection hB₀ hC).1
      have hv_cols := notMem_foldr_of_disjoint Collection.rightNodes hv₀
        fun C hC ↦ (hS.disjoint_bag_collection hB₀ hC).2
      exact ⟨hbsL, hbsR, fun C hC ↦ hS.collections_wellFormed hC,
        hS.collections_pairwise_left, hS.collections_pairwise_right,
        fun B' hB' C hC ↦ let ⟨B, hB, hL, hR⟩ := hsub B' hB'
          ⟨(hS.disjoint_bag_collection hB hC).1.mono_left hL,
           (hS.disjoint_bag_collection hB hC).2.mono_left hR⟩,
        by simp only [AlgoState.leftBlocks_biUnion_eq, hunL]
           exact erase_union_of_notMem_right hu_cols,
        by simp only [AlgoState.rightBlocks_biUnion_eq, hunR]
           exact erase_union_of_notMem_right hv_cols⟩

/-- Extend `st.nodeBij` by `(u, v)` and `st.labelBij` by `(T₁.label u, T₂.label v)`, then
delete `(u, v)` from its owning bag or collection (`article.tex:714`). -/
noncomputable def mapExtendAndDeletePair (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) (hNode : extBijPred u v st.nodeBij)
    (hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij) :
    Option (AlgoState V₁ V₂ α₁ α₂) :=
  deleteNodePairFromState u v
    ⟨extBijExtend u v st.nodeBij hNode,
     extBijExtend (T₁.label u) (T₂.label v) st.labelBij hLab, st.bags, st.collections⟩

theorem mapExtendAndDeletePair_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) (hNode : extBijPred u v st.nodeBij)
    (hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij) :
    mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = deleteNodePairFromState u v
      ⟨extBijExtend u v st.nodeBij hNode,
       extBijExtend (T₁.label u) (T₂.label v) st.labelBij hLab, st.bags, st.collections⟩ := by
  rw [mapExtendAndDeletePair]

private theorem mapExtendAndDeletePair_unwrap {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st') :
    st'.nodeBij = extBijExtend u v st.nodeBij hNode ∧
      st'.labelBij = extBijExtend (T₁.label u) (T₂.label v) st.labelBij hLab ∧
      deleteNodePairFromState u v st =
        some ⟨st.nodeBij, st.labelBij, st'.bags, st'.collections⟩ := by
  rw [mapExtendAndDeletePair_def, deleteNodePairFromState_eq_map _ st.nodeBij _ st.labelBij,
    Option.map_eq_some_iff] at h
  rcases h with ⟨s, hs, rfl⟩; have hs' : deleteNodePairFromState u v st = some s := hs
  have ⟨hnb, hlb⟩ := deleteNodePairFromState_nodeBij_labelBij hs'
  have hseq : s = ⟨st.nodeBij, st.labelBij, s.bags, s.collections⟩ := AlgoState.ext hnb hlb rfl rfl
  refine ⟨rfl, rfl, ?_⟩
  change deleteNodePairFromState u v st = some ⟨st.nodeBij, st.labelBij, s.bags, s.collections⟩
  rw [← hseq]; exact hs'

theorem mapExtendAndDeletePair_nodeBij_labelBij {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st') :
    st'.nodeBij = extBijExtend u v st.nodeBij hNode ∧
      st'.labelBij = extBijExtend (T₁.label u) (T₂.label v) st.labelBij hLab :=
  let ⟨hn, hl, _⟩ := mapExtendAndDeletePair_unwrap h; ⟨hn, hl⟩

theorem mapExtendAndDeletePair_dom {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st') :
    st'.nodeBij.dom = insert u st.nodeBij.dom ∧ st'.nodeBij.img = insert v st.nodeBij.img ∧
      st'.labelBij.dom = insert (T₁.label u) st.labelBij.dom ∧
      st'.labelBij.img = insert (T₂.label v) st.labelBij.img := by
  obtain ⟨hn, hl⟩ := mapExtendAndDeletePair_nodeBij_labelBij h; rw [hn, hl]
  exact ⟨extBijExtend_dom .., extBijExtend_img .., extBijExtend_dom .., extBijExtend_img ..⟩

theorem mapExtendAndDeletePair_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st')
    (hS : AlgoStructInv T₁ T₂ st) : AlgoStructInv T₁ T₂ st' := by
  obtain ⟨hn, hl, hst⟩ := mapExtendAndDeletePair_unwrap h
  let st₁ : AlgoState V₁ V₂ α₁ α₂ := ⟨st.nodeBij, st.labelBij, st'.bags, st'.collections⟩
  obtain ⟨hBL, hBR, hWF, hCL, hCR, hdisj, hunL, hunR⟩ := deleteNodePairFromState_struct_parts hst hS
  have hlb : st'.leftBlocks = st₁.leftBlocks := by simp only [AlgoState.leftBlocks_def, st₁]
  have hrb : st'.rightBlocks = st₁.rightBlocks := by simp only [AlgoState.rightBlocks_def, st₁]
  rw [algoStructInv_def]; refine ⟨?_, ?_, hBL, hBR, hWF, hCL, hCR, hdisj, ?_, ?_⟩
  · rw [hl, extBijExtend_dom, Finset.insert_subset_iff]
    exact ⟨T₁.labelMemAlphabet u, hS.labelBij_dom_subset⟩
  · rw [hl, extBijExtend_img, Finset.insert_subset_iff]
    exact ⟨T₂.labelMemAlphabet v, hS.labelBij_img_subset⟩
  · rw [hlb, hunL, hS.leftBlocks_biUnion, hn, extBijExtend_dom, Finset.sdiff_insert]
  · rw [hrb, hunR, hS.rightBlocks_biUnion, hn, extBijExtend_img, Finset.sdiff_insert]

theorem mapExtendAndDeletePair_consistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {φ : TreeCiphering T₁ T₂} {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st')
    (hS : AlgoStructInv T₁ T₂ st) (hC : AlgoConsistent T₁ T₂ φ st) (huv : φ u = v) :
    AlgoConsistent T₁ T₂ φ st' := by
  obtain ⟨hn, hl, hst⟩ := mapExtendAndDeletePair_unwrap h
  obtain ⟨hBcons, hCcons⟩ := deleteNodePairFromState_consistent hst hS hC huv
  rw [algoConsistent_def]; refine ⟨?_, ?_, hBcons, hCcons⟩
  · rw [hn]; exact extBijExtend_extendsBy hC.nodeBij_extendsBy huv hNode
  · have hdom' : st'.labelBij.dom ⊆ T₁.alphabet := by
      rw [hl, extBijExtend_dom, Finset.insert_subset_iff]
      exact ⟨T₁.labelMemAlphabet u, hS.labelBij_dom_subset⟩
    rw [labelExtendsBy_iff_extendsBy_labelMap hdom', hl]
    exact extBijExtend_extendsBy
      ((labelExtendsBy_iff_extendsBy_labelMap hS.labelBij_dom_subset).mp hC.labelExtendsBy)
      (huv ▸ φ.labelMap_label u) hLab

theorem mapExtendAndDeletePair_universalConsistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {u : V₁} {v : V₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st')
    (hU : AlgoUniversalConsistent T₁ T₂ st) (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v) :
    AlgoUniversalConsistent T₁ T₂ st' :=
  (algoUniversalConsistent_def T₁ T₂ st').mpr ⟨mapExtendAndDeletePair_structInv h hU.structInv,
    fun φ ↦ mapExtendAndDeletePair_consistent h hU.structInv (hU.consistent φ) (huv φ)⟩

theorem mapExtendAndDeletePair_ne_none_of_consistent
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
    {u : V₁} {v : V₂} {st : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (hu : u ∉ st.nodeBij.dom) (hS : AlgoStructInv T₁ T₂ st)
    (hC : AlgoConsistent T₁ T₂ φ st) (huv : φ u = v) :
    mapExtendAndDeletePair T₁ T₂ u v st hNode hLab ≠ none := by
  rw [mapExtendAndDeletePair_def, deleteNodePairFromState_eq_map _ st.nodeBij _ st.labelBij]
  simpa using deleteNodePairFromState_ne_none_of_consistent hu hS hC huv

theorem mapExtendAndDeletePair_exists_some_of_cipherIso
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {u : V₁} {v : V₂}
    {st : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (hiso : CipherIso T₁ T₂) (hu : u ∉ st.nodeBij.dom)
    (hU : AlgoUniversalConsistent T₁ T₂ st) (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v) :
    ∃ st', mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st' :=
  let ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hiso
  Option.ne_none_iff_exists'.mp
    (mapExtendAndDeletePair_ne_none_of_consistent hu hU.structInv (hU.consistent φ) (huv φ))

theorem not_cipherIso_of_mapExtendAndDeletePair_eq_none
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {u : V₁} {v : V₂}
    {st : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij} {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (hnone : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = none)
    (hu : u ∉ st.nodeBij.dom) (hU : AlgoUniversalConsistent T₁ T₂ st)
    (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v) : ¬CipherIso T₁ T₂ := fun hiso ↦
  let ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hiso
  mapExtendAndDeletePair_ne_none_of_consistent hu hU.structInv (hU.consistent φ) (huv φ) hnone

end MapExtend


end Papers.arxiv_2105_05685
