module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, János Pach, Dömötör
   Pálvölgyi, "Exchange properties of finite set-systems", arXiv:2103.14358v3,
   https://arxiv.org/abs/2103.14358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.UpperLower.Basic

/-!
# Set-System Foundations for Exchange Properties (under standard Lean axioms)

This module establishes the shared standard Lean axioms combinatorial foundations for our
formalization of *Exchange properties of finite set-systems* (Frankl, Pach, and Pálvölgyi,
`arXiv:2103.14358v3`) inside `namespace Papers.arxiv_2103_14358`, covering atomicity, set-system
rank, downward closure, the hierarchy of six disjoint exchange properties (including the Section 1
Remark equal-cardinality union-enlargement condition), AAK set-systems and the extremal function
`aakMinCard`, contravariant pullbacks along injective embeddings, the inductive exact-cardinality
Lemma 2.1, and concrete non-vacuity and separation witnesses.

## Main declarations (in `Papers.arxiv_2103_14358`)

1. **Atomicity (`IsAtomicFamily`)**:
   - `IsAtomicFamily`: `∅ ∈ ℱ ∧ ∀ a : α, {a} ∈ ℱ`, with `isAtomicFamily_def`, `isAtomicFamily_iff`,
     `IsAtomicFamily.empty_mem`, `IsAtomicFamily.singleton_mem`, `IsAtomicFamily.nonempty`,
     `IsAtomicFamily.mono`, `isAtomicFamily_univ`, `isAtomicFamily_powerset_univ`, and
     `card_add_one_le_of_isAtomicFamily`.
2. **Set-system rank and downward closure (`setSystemRank`, `IsLowerSet`)**:
   - `setSystemRank`: `ℱ.sup Finset.card`, with `setSystemRank_def`, `setSystemRank_empty`,
     `setSystemRank_singleton`, `setSystemRank_insert`, `setSystemRank_union`,
     `setSystemRank_powerset`, `setSystemRank_univ`, `setSystemRank_powerset_univ`,
     `card_le_setSystemRank`, `setSystemRank_le_iff`, `setSystemRank_mono`,
     `exists_mem_card_eq_setSystemRank`, `IsAtomicFamily.exists_mem_card_eq_setSystemRank`.
   - `isLowerSet_coe_iff_powerset_subset`, `isLowerSet_powerset`, `isLowerSet_powerset_univ`,
     `two_pow_card_le_card_of_isLowerSet`, `two_pow_setSystemRank_le_card_of_isLowerSet`,
     `card_le_sum_choose_setSystemRank`.
3. **Disjoint exchange properties and implication hierarchy**:
   - `HasEqualCardUnionExchange`, `HasAAKExchange`, `hasAAKExchange_iff_union_sdiff`,
     `HasWeakExchange`, `HasWeakExchange.hasEqualCardUnionExchange`,
     `IsAtomicFamily.hasWeakExchange_iff_union_nonempty`, `HasDirectedExchange`,
     `IsAtomicFamily.exists_insert_of_hasDirectedExchange_of_card_lt`,
     `IsAtomicFamily.hasDirectedExchange_iff_unrestricted_lt`, `HasSizeExchange`,
     `IsAtomicFamily.hasSizeExchange_iff_right_nonempty`,
     `IsAtomicFamily.hasSizeExchange_iff_union_nonempty`, `HasBilateralExchange`,
     `HasBilateralExchange.hasAAKExchange_of_isLowerSet`, and full powerset satisfaction
     (`has*_powerset_univ`).
4. **AAK systems and minimum cardinality `aakMinCard`**:
   - `IsAAKSystem`, scoped decidability instances (`instDecidableIsAtomicFamily`,
     `instDecidableHasAAKExchange`, `instDecidableIsAAKSystem`), `aakSystems`, `aakMinCard`,
     `IsAAKSystem.aakMinCard_le`, `exists_isAAKSystem_card_eq_aakMinCard`, `add_one_le_aakMinCard`,
     `aakMinCard_le_two_pow`, `aakMinCard_zero`, `aakMinCard_one`.
5. **Pullbacks along embeddings (`pullbackEmb`)**:
   - `pullbackEmb`, functoriality, cardinality and rank bounds, `isLowerSet_pullbackEmb`,
     preservation and equivalence transfer for all predicates,
     `IsAAKSystem.aakMinCard_le_of_fintype`, and `aakMinCard_mono`.
6. **Inductive exact-cardinality Lemma 2.1 and rank lower bound**:
   - `exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange`,
     `exists_mem_card_eq_of_choose_two_lt`,
     `le_setSystemRank_of_choose_two_lt_of_hasEqualCardUnionExchange`,
     `le_setSystemRank_of_choose_two_lt`,
     `exists_mem_subset_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange`,
     `exists_mem_subset_card_eq_of_choose_two_lt`, and `exists_mem_subset_card_ge_of_choose_two_lt`.
7. **Non-vacuity and separation witnesses**:
   - `exists_nontrivial_isAAKSystem_hasSizeExchange_not_hasBilateralExchange`,
     `exists_nontrivial_hasEqualCardUnionExchange_not_hasWeakExchange`.

## Source correspondence

From `main.tex` (`arXiv:2103.14358v3`):

* Section 1 (lines 98–107): `IsAtomicFamily`, `IsLowerSet`, `HasAAKExchange`,
  `hasAAKExchange_iff_union_sdiff`, `IsAAKSystem`, `aakMinCard`.
* Section 1 (line 138): `setSystemRank`.
* Section 1 (Theorem 1 condition, line 143): `HasWeakExchange`.
* Section 1 (line 151): `two_pow_setSystemRank_le_card_of_isLowerSet`.
* Section 1 (Remark condition, lines 158–160): `HasEqualCardUnionExchange`.
* Section 1 (Theorem 2 condition, line 175): `HasDirectedExchange`.
* Section 1 (Theorem 3 condition, line 190): `HasSizeExchange`.
* Section 2 (Lemma 2.1, lines 207–217):
  `exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange`,
  `exists_mem_card_eq_of_choose_two_lt`, `le_setSystemRank_of_choose_two_lt`,
  `exists_mem_subset_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange`,
  `exists_mem_subset_card_ge_of_choose_two_lt`.
* Section 4 (line 377): `card_le_sum_choose_setSystemRank`.
* Section 5 (line 499): `HasBilateralExchange`.
-/

public section

namespace Papers.arxiv_2103_14358

open Finset

/-! ### 1. Atomicity -/

section Atomic

variable {α : Type*}

/-- A finite set-system `ℱ` on `α` is *atomic* if it contains the empty set and every singleton
`{a}` for `a : α`. -/
@[expose] def IsAtomicFamily (ℱ : Finset (Finset α)) : Prop :=
  ∅ ∈ ℱ ∧ ∀ a : α, {a} ∈ ℱ

/-- Definitional unfolding of `IsAtomicFamily`. -/
theorem isAtomicFamily_def (ℱ : Finset (Finset α)) :
    IsAtomicFamily ℱ ↔ ∅ ∈ ℱ ∧ ∀ a : α, {a} ∈ ℱ :=
  Iff.rfl

@[simp, grind =]
theorem isAtomicFamily_iff {ℱ : Finset (Finset α)} :
    IsAtomicFamily ℱ ↔ ∅ ∈ ℱ ∧ ∀ a : α, {a} ∈ ℱ :=
  Iff.rfl

/-- An atomic set-system contains the empty set. -/
theorem IsAtomicFamily.empty_mem {ℱ : Finset (Finset α)} (h : IsAtomicFamily ℱ) : ∅ ∈ ℱ :=
  h.1

/-- An atomic set-system contains every singleton `{a}`. -/
theorem IsAtomicFamily.singleton_mem {ℱ : Finset (Finset α)} (h : IsAtomicFamily ℱ) (a : α) :
    {a} ∈ ℱ :=
  h.2 a

/-- Every atomic set-system is nonempty (since it contains `∅`). -/
theorem IsAtomicFamily.nonempty {ℱ : Finset (Finset α)} (h : IsAtomicFamily ℱ) : ℱ.Nonempty :=
  ⟨∅, h.empty_mem⟩

/-- Monotonicity of atomicity under family inclusion. -/
theorem IsAtomicFamily.mono {ℱ 𝒢 : Finset (Finset α)} (h : IsAtomicFamily ℱ) (hsub : ℱ ⊆ 𝒢) :
    IsAtomicFamily 𝒢 :=
  ⟨hsub h.empty_mem, fun a ↦ hsub (h.singleton_mem a)⟩

/-- The empty set-system is not atomic. -/
theorem isAtomicFamily_empty : ¬ IsAtomicFamily (∅ : Finset (Finset α)) :=
  fun h ↦ notMem_empty ∅ h.empty_mem

/-- `Finset.univ` is an atomic family when `α` is finite. -/
theorem isAtomicFamily_univ [Fintype α] : IsAtomicFamily (univ : Finset (Finset α)) :=
  ⟨mem_univ ∅, fun a ↦ mem_univ {a}⟩

/-- The full powerset of `Finset.univ` is an atomic family. -/
theorem isAtomicFamily_powerset_univ [Fintype α] :
    IsAtomicFamily (univ : Finset α).powerset := by
  rw [powerset_univ]
  exact isAtomicFamily_univ

/-- Every atomic family on a finite ground type `α` has at least `Fintype.card α + 1` members
(accounting for `∅` and the `Fintype.card α` distinct singletons `{a}`). -/
theorem card_add_one_le_of_isAtomicFamily [Fintype α] {ℱ : Finset (Finset α)}
    (hℱ : IsAtomicFamily ℱ) : Fintype.card α + 1 ≤ #ℱ := by
  let singletons : Finset (Finset α) := (univ : Finset α).map ⟨singleton, singleton_injective⟩
  have hnot : ∅ ∉ singletons := by
    simp only [singletons, mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨a, -, ha⟩
    exact singleton_ne_empty a ha
  have hsub : cons ∅ singletons hnot ⊆ ℱ := by
    intro A hA
    rcases mem_cons.mp hA with rfl | hmem
    · exact hℱ.empty_mem
    · obtain ⟨a, -, rfl⟩ := mem_map.mp hmem
      exact hℱ.singleton_mem a
  calc
    Fintype.card α + 1 = #singletons + 1 := by simp [singletons]
    _ = #(cons ∅ singletons hnot) := (card_cons hnot).symm
    _ ≤ #ℱ := card_le_card hsub

end Atomic

/-! ### 2. Set-System Rank and Downward Closure -/

section RankAndLowerSet

variable {α : Type*}

/-- The *rank* of a finite set-system `ℱ` is the maximum cardinality of a member of `ℱ`
(defaulting to `0` when `ℱ = ∅`). -/
@[expose] def setSystemRank (ℱ : Finset (Finset α)) : ℕ :=
  ℱ.sup Finset.card

/-- Definitional unfolding of `setSystemRank`. -/
theorem setSystemRank_def (ℱ : Finset (Finset α)) :
    setSystemRank ℱ = ℱ.sup Finset.card :=
  rfl

@[simp]
theorem setSystemRank_empty : setSystemRank (∅ : Finset (Finset α)) = 0 := by
  simp [setSystemRank]

@[simp]
theorem setSystemRank_singleton (A : Finset α) :
    setSystemRank ({A} : Finset (Finset α)) = #A := by
  simp [setSystemRank]

@[simp]
theorem setSystemRank_insert [DecidableEq α] (A : Finset α) (ℱ : Finset (Finset α)) :
    setSystemRank (insert A ℱ) = max #A (setSystemRank ℱ) := by
  simp [setSystemRank, sup_insert]

/-- The rank of a union of two set-systems is the maximum of their ranks. -/
theorem setSystemRank_union [DecidableEq α] (ℱ 𝒢 : Finset (Finset α)) :
    setSystemRank (ℱ ∪ 𝒢) = max (setSystemRank ℱ) (setSystemRank 𝒢) := by
  simp [setSystemRank, sup_union]

/-- Every member of `ℱ` has cardinality at most `setSystemRank ℱ`. -/
theorem card_le_setSystemRank {ℱ : Finset (Finset α)} {A : Finset α} (hA : A ∈ ℱ) :
    #A ≤ setSystemRank ℱ :=
  Finset.le_sup (f := Finset.card) hA

@[simp]
theorem setSystemRank_le_iff {ℱ : Finset (Finset α)} {k : ℕ} :
    setSystemRank ℱ ≤ k ↔ ∀ A ∈ ℱ, #A ≤ k :=
  Finset.sup_le_iff

/-- Monotonicity of `setSystemRank` under family inclusion. -/
theorem setSystemRank_mono {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    setSystemRank ℱ ≤ setSystemRank 𝒢 :=
  Finset.sup_mono h

@[simp]
theorem setSystemRank_powerset (A : Finset α) : setSystemRank A.powerset = #A :=
  le_antisymm
    (setSystemRank_le_iff.mpr fun _ hB ↦ card_le_card (mem_powerset.mp hB))
    (card_le_setSystemRank (mem_powerset.mpr Subset.rfl))

@[simp]
theorem setSystemRank_univ [Fintype α] :
    setSystemRank (univ : Finset (Finset α)) = Fintype.card α := by
  rw [← powerset_univ, setSystemRank_powerset, card_univ]

/-- The rank of `(univ : Finset α).powerset` equals `Fintype.card α`. -/
theorem setSystemRank_powerset_univ [Fintype α] :
    setSystemRank (univ : Finset α).powerset = Fintype.card α := by
  rw [powerset_univ, setSystemRank_univ]

/-- On a finite ground type `α`, the rank of any set-system is at most `Fintype.card α`. -/
theorem setSystemRank_le_fintype_card [Fintype α] (ℱ : Finset (Finset α)) :
    setSystemRank ℱ ≤ Fintype.card α :=
  setSystemRank_le_iff.mpr fun A _ ↦ card_le_univ A

/-- Every nonempty set-system contains a member whose cardinality equals `setSystemRank ℱ`. -/
theorem exists_mem_card_eq_setSystemRank {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) :
    ∃ A ∈ ℱ, #A = setSystemRank ℱ := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup ℱ hℱ Finset.card
  exact ⟨A, hA, hcard.symm⟩

/-- Every atomic set-system contains a member attaining `setSystemRank ℱ`. -/
theorem IsAtomicFamily.exists_mem_card_eq_setSystemRank {ℱ : Finset (Finset α)}
    (hℱ : IsAtomicFamily ℱ) : ∃ A ∈ ℱ, #A = setSystemRank ℱ :=
  Papers.arxiv_2103_14358.exists_mem_card_eq_setSystemRank hℱ.nonempty

/-- An atomic set-system on a nonempty type has rank at least `1`. -/
theorem IsAtomicFamily.one_le_setSystemRank [Nonempty α] {ℱ : Finset (Finset α)}
    (hℱ : IsAtomicFamily ℱ) : 1 ≤ setSystemRank ℱ := by
  obtain ⟨a⟩ := ‹Nonempty α›
  simpa using card_le_setSystemRank (hℱ.singleton_mem a)

/-- A finite set-system `ℱ` is downward closed (`IsLowerSet`) iff it contains the powerset
of each of its members. -/
theorem isLowerSet_coe_iff_powerset_subset {ℱ : Finset (Finset α)} :
    IsLowerSet (ℱ : Set (Finset α)) ↔ ∀ A ∈ ℱ, A.powerset ⊆ ℱ := by
  refine ⟨fun h A hA B hB ↦ h (mem_powerset.mp hB) hA, fun h A B hBA hA ↦ ?_⟩
  exact h A hA (mem_powerset.mpr hBA)

/-- The powerset of any finite set `A` is downward closed. -/
theorem isLowerSet_powerset (A : Finset α) :
    IsLowerSet (A.powerset : Set (Finset α)) :=
  isLowerSet_coe_iff_powerset_subset.mpr fun _ hB _ hC ↦
    mem_powerset.mpr ((mem_powerset.mp hC).trans (mem_powerset.mp hB))

/-- The full universe `Finset.univ` of finite subsets is downward closed. -/
theorem isLowerSet_univ [Fintype α] :
    IsLowerSet ((univ : Finset (Finset α)) : Set (Finset α)) :=
  fun _ _ _ _ ↦ mem_univ _

/-- The powerset of `Finset.univ` is downward closed. -/
theorem isLowerSet_powerset_univ [Fintype α] :
    IsLowerSet ((univ : Finset α).powerset : Set (Finset α)) := by
  rw [powerset_univ]
  exact isLowerSet_univ

/-- The union of two downward-closed finite set-systems is downward closed. -/
theorem isLowerSet_union [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : IsLowerSet (ℱ : Set (Finset α))) (h𝒢 : IsLowerSet (𝒢 : Set (Finset α))) :
    IsLowerSet ((ℱ ∪ 𝒢 : Finset (Finset α)) : Set (Finset α)) := by
  rw [coe_union]
  exact hℱ.union h𝒢

/-- A finite indexed union of downward-closed set-systems is downward closed. -/
theorem isLowerSet_biUnion [DecidableEq α] {ι : Type*} {s : Finset ι}
    {f : ι → Finset (Finset α)} (hf : ∀ i ∈ s, IsLowerSet (f i : Set (Finset α))) :
    IsLowerSet ((s.biUnion f : Finset (Finset α)) : Set (Finset α)) := by
  intro A B hBA hA
  rw [mem_coe, mem_biUnion] at hA ⊢
  obtain ⟨i, hi, hAi⟩ := hA
  exact ⟨i, hi, hf i hi hBA hAi⟩

/-- Any nonempty downward-closed set-system contains the empty set. -/
theorem empty_mem_of_isLowerSet {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty)
    (hlow : IsLowerSet (ℱ : Set (Finset α))) : ∅ ∈ ℱ := by
  obtain ⟨A, hA⟩ := hne
  exact hlow (empty_subset A) hA

/-- In a downward-closed set-system `ℱ`, any member `A ∈ ℱ` yields `#ℱ ≥ 2 ^ #A`. -/
theorem two_pow_card_le_card_of_isLowerSet {ℱ : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ ℱ) (hlow : IsLowerSet (ℱ : Set (Finset α))) : 2 ^ #A ≤ #ℱ := by
  rw [← card_powerset]
  exact card_le_card (isLowerSet_coe_iff_powerset_subset.mp hlow A hA)

/-- Any nonempty downward-closed set-system `ℱ` satisfies `#ℱ ≥ 2 ^ setSystemRank ℱ`. -/
theorem two_pow_setSystemRank_le_card_of_isLowerSet {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty)
    (hlow : IsLowerSet (ℱ : Set (Finset α))) : 2 ^ setSystemRank ℱ ≤ #ℱ := by
  obtain ⟨A, hA, hcard⟩ := exists_mem_card_eq_setSystemRank hne
  simpa [hcard] using two_pow_card_le_card_of_isLowerSet hA hlow

/-- Every finite set-system `ℱ` on a finite type `α` satisfies
`#ℱ ≤ ∑ i ∈ range (setSystemRank ℱ + 1), (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_setSystemRank [Fintype α] (ℱ : Finset (Finset α)) :
    #ℱ ≤ ∑ i ∈ range (setSystemRank ℱ + 1), (Fintype.card α).choose i := by
  classical
  let ball : Finset (Finset α) :=
    (range (setSystemRank ℱ + 1)).biUnion fun i ↦ (univ : Finset α).powersetCard i
  have hsub : ℱ ⊆ ball := fun A hA ↦ mem_biUnion.mpr
    ⟨#A, mem_range.mpr (Nat.lt_succ_of_le (card_le_setSystemRank hA)),
      mem_powersetCard.mpr ⟨subset_univ A, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (range (setSystemRank ℱ + 1) : Set ℕ)
      fun i ↦ (univ : Finset α).powersetCard i := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun A hAi hAj ↦
      hij ((mem_powersetCard.mp hAi).2.symm.trans (mem_powersetCard.mp hAj).2)
  calc
    #ℱ ≤ #ball := card_le_card hsub
    _ = ∑ i ∈ range (setSystemRank ℱ + 1), #((univ : Finset α).powersetCard i) :=
      card_biUnion hdisj
    _ = ∑ i ∈ range (setSystemRank ℱ + 1), (Fintype.card α).choose i := by
      simp [card_powersetCard, card_univ]

end RankAndLowerSet

/-! ### 3. Disjoint Exchange Properties and Hierarchy -/

section ExchangeProperties

variable {α : Type*} [DecidableEq α]

/-- The AAK exchange condition on nonempty disjoint members of `ℱ`: for any nonempty disjoint
`A, B ∈ ℱ`, there exist `a ∈ A` and `b ∈ B` such that either `insert a B ∈ ℱ` and
`insert b (A.erase a) ∈ ℱ`, or `insert b A ∈ ℱ` and `insert a (B.erase b) ∈ ℱ`. -/
@[expose] def HasAAKExchange (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
    ∃ a ∈ A, ∃ b ∈ B,
      (insert a B ∈ ℱ ∧ insert b (A.erase a) ∈ ℱ) ∨
      (insert b A ∈ ℱ ∧ insert a (B.erase b) ∈ ℱ)

/-- Definitional unfolding of `HasAAKExchange`. -/
theorem hasAAKExchange_def (ℱ : Finset (Finset α)) :
    HasAAKExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        ∃ a ∈ A, ∃ b ∈ B,
          (insert a B ∈ ℱ ∧ insert b (A.erase a) ∈ ℱ) ∨
          (insert b A ∈ ℱ ∧ insert a (B.erase b) ∈ ℱ) := Iff.rfl

theorem hasAAKExchange_iff {ℱ : Finset (Finset α)} :
    HasAAKExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        ∃ a ∈ A, ∃ b ∈ B,
          (insert a B ∈ ℱ ∧ insert b (A.erase a) ∈ ℱ) ∨
          (insert b A ∈ ℱ ∧ insert a (B.erase b) ∈ ℱ) := Iff.rfl

private lemma insert_erase_eq_union_sdiff {A : Finset α} {a b : α} (hab : a ≠ b) :
    insert b (A.erase a) = (A ∪ {b}) \ {a} := by
  ext x
  simp only [mem_insert, mem_erase, mem_sdiff, mem_union, mem_singleton]
  constructor
  · rintro (rfl | ⟨hxa, hxA⟩)
    · exact ⟨Or.inr rfl, hab.symm⟩
    · exact ⟨Or.inl hxA, hxa⟩
  · rintro ⟨hxA | rfl, hxa⟩
    · exact Or.inr ⟨hxa, hxA⟩
    · exact Or.inl rfl

/-- Exact correspondence between `HasAAKExchange` and the union/set-difference formulation
`B ∪ {a} ∈ ℱ ∧ (A ∪ {b}) \ {a} ∈ ℱ` (or symmetrically `A ∪ {b} ∈ ℱ ∧ (B ∪ {a}) \ {b} ∈ ℱ`). -/
theorem hasAAKExchange_iff_union_sdiff {ℱ : Finset (Finset α)} :
    HasAAKExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        ∃ a ∈ A, ∃ b ∈ B,
          (B ∪ {a} ∈ ℱ ∧ (A ∪ {b}) \ {a} ∈ ℱ) ∨
          (A ∪ {b} ∈ ℱ ∧ (B ∪ {a}) \ {b} ∈ ℱ) := by
  refine forall₅_congr fun A _ B _ _ ↦ forall₂_congr fun _ hdisj ↦
    exists_congr fun a ↦ and_congr_right fun ha ↦
    exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  have hab : a ≠ b := fun heq ↦ disjoint_left.mp hdisj ha (heq ▸ hb)
  simp [union_singleton, insert_erase_eq_union_sdiff hab, insert_erase_eq_union_sdiff hab.symm]

/-- The weak exchange condition: for any nonempty disjoint `A, B ∈ ℱ`, either there exists
`a ∈ A` with `insert a B ∈ ℱ`, or there exists `b ∈ B` with `insert b A ∈ ℱ`. -/
@[expose] def HasWeakExchange (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
    (∃ a ∈ A, insert a B ∈ ℱ) ∨ (∃ b ∈ B, insert b A ∈ ℱ)

/-- Definitional unfolding of `HasWeakExchange`. -/
theorem hasWeakExchange_def (ℱ : Finset (Finset α)) :
    HasWeakExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        (∃ a ∈ A, insert a B ∈ ℱ) ∨ (∃ b ∈ B, insert b A ∈ ℱ) := Iff.rfl

theorem hasWeakExchange_iff {ℱ : Finset (Finset α)} :
    HasWeakExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        (∃ a ∈ A, insert a B ∈ ℱ) ∨ (∃ b ∈ B, insert b A ∈ ℱ) := Iff.rfl

/-- Every set-system with AAK exchange satisfies weak exchange. -/
theorem HasAAKExchange.hasWeakExchange {ℱ : Finset (Finset α)} (h : HasAAKExchange ℱ) :
    HasWeakExchange ℱ := fun A hA B hB hAne hBne hdisj ↦ by
  obtain ⟨a, ha, b, hb, ⟨haB, -⟩ | ⟨hbA, -⟩⟩ := h A hA B hB hAne hBne hdisj
  · exact Or.inl ⟨a, ha, haB⟩
  · exact Or.inr ⟨b, hb, hbA⟩

/-- The weaker equal-cardinality union-enlargement condition from the Section 1 Remark:
for any nonempty disjoint `A, B ∈ ℱ` with `#A = #B`, there exists `C ∈ ℱ` such that
`C ⊆ A ∪ B` and `#C = #A + 1`. -/
@[expose] def HasEqualCardUnionExchange (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B → #A = #B →
    ∃ C ∈ ℱ, C ⊆ A ∪ B ∧ #C = #A + 1

/-- Definitional unfolding of `HasEqualCardUnionExchange`. -/
theorem hasEqualCardUnionExchange_def (ℱ : Finset (Finset α)) :
    HasEqualCardUnionExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B → #A = #B →
        ∃ C ∈ ℱ, C ⊆ A ∪ B ∧ #C = #A + 1 := Iff.rfl

theorem hasEqualCardUnionExchange_iff {ℱ : Finset (Finset α)} :
    HasEqualCardUnionExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B → #A = #B →
        ∃ C ∈ ℱ, C ⊆ A ∪ B ∧ #C = #A + 1 := Iff.rfl

/-- Weak exchange implies the Section 1 Remark equal-cardinality union-enlargement condition. -/
theorem HasWeakExchange.hasEqualCardUnionExchange {ℱ : Finset (Finset α)}
    (h : HasWeakExchange ℱ) : HasEqualCardUnionExchange ℱ :=
  fun A hA B hB hAne hBne hdisj hcard ↦ by
    rcases h A hA B hB hAne hBne hdisj with ⟨a, ha, haB⟩ | ⟨b, hb, hbA⟩
    · refine ⟨insert a B, haB, insert_subset (mem_union_left B ha) subset_union_right, ?_⟩
      rw [card_insert_of_notMem (disjoint_left.mp hdisj ha), ← hcard]
    · refine ⟨insert b A, hbA, insert_subset (mem_union_right A hb) subset_union_left, ?_⟩
      rw [card_insert_of_notMem (disjoint_right.mp hdisj hb)]

/-- On an atomic set-system, `HasWeakExchange` is equivalent to requiring weak exchange for all
disjoint pairs `A, B ∈ ℱ` with `(A ∪ B).Nonempty`. -/
theorem IsAtomicFamily.hasWeakExchange_iff_union_nonempty {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) :
    HasWeakExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∪ B).Nonempty → Disjoint A B →
        (∃ a ∈ A, insert a B ∈ ℱ) ∨ (∃ b ∈ B, insert b A ∈ ℱ) := by
  constructor
  · intro h A hA B hB hAB hdisj
    by_cases hAne : A.Nonempty
    · by_cases hBne : B.Nonempty
      · exact h A hA B hB hAne hBne hdisj
      · obtain rfl := not_nonempty_iff_eq_empty.mp hBne
        obtain ⟨a, ha⟩ := by simpa using hAB
        exact Or.inl ⟨a, ha, by simpa using hatom.singleton_mem a⟩
    · obtain rfl := not_nonempty_iff_eq_empty.mp hAne
      obtain ⟨b, hb⟩ := by simpa using hAB
      exact Or.inr ⟨b, hb, by simpa using hatom.singleton_mem b⟩
  · intro h A hA B hB hAne _ hdisj
    exact h A hA B hB (hAne.mono subset_union_left) hdisj

/-- The directed exchange condition: `HasWeakExchange` together with the requirement that if
`#A < #B` for nonempty disjoint `A, B ∈ ℱ`, then some `b ∈ B` satisfies `insert b A ∈ ℱ`. -/
@[expose] def HasDirectedExchange (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
    (((∃ a ∈ A, insert a B ∈ ℱ) ∨ (∃ b ∈ B, insert b A ∈ ℱ)) ∧
      (#A < #B → ∃ b ∈ B, insert b A ∈ ℱ))

/-- Definitional unfolding of `HasDirectedExchange`. -/
theorem hasDirectedExchange_def (ℱ : Finset (Finset α)) :
    HasDirectedExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        (((∃ a ∈ A, insert a B ∈ ℱ) ∨ (∃ b ∈ B, insert b A ∈ ℱ)) ∧
          (#A < #B → ∃ b ∈ B, insert b A ∈ ℱ)) := Iff.rfl

theorem hasDirectedExchange_iff {ℱ : Finset (Finset α)} :
    HasDirectedExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        (((∃ a ∈ A, insert a B ∈ ℱ) ∨ (∃ b ∈ B, insert b A ∈ ℱ)) ∧
          (#A < #B → ∃ b ∈ B, insert b A ∈ ℱ)) := Iff.rfl

/-- Directed exchange implies weak exchange. -/
theorem HasDirectedExchange.hasWeakExchange {ℱ : Finset (Finset α)}
    (h : HasDirectedExchange ℱ) : HasWeakExchange ℱ :=
  fun A hA B hB hAne hBne hdisj ↦ (h A hA B hB hAne hBne hdisj).1

/-- Under directed exchange, if `A, B ∈ ℱ` are disjoint with `A.Nonempty` and `#A < #B`, then
some `b ∈ B` satisfies `insert b A ∈ ℱ`. -/
theorem HasDirectedExchange.exists_insert_of_card_lt {ℱ : Finset (Finset α)}
    (h : HasDirectedExchange ℱ) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ)
    (hAne : A.Nonempty) (hdisj : Disjoint A B) (hlt : #A < #B) :
    ∃ b ∈ B, insert b A ∈ ℱ :=
  (h A hA B hB hAne (card_pos.mp (Nat.zero_le _ |>.trans_lt hlt)) hdisj).2 hlt

/-- On an atomic set-system with directed exchange, `#A < #B` for any disjoint `A, B ∈ ℱ`
(without needing `A.Nonempty` or `B.Nonempty`) guarantees `∃ b ∈ B, insert b A ∈ ℱ`. -/
theorem IsAtomicFamily.exists_insert_of_hasDirectedExchange_of_card_lt
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasDirectedExchange ℱ)
    {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hdisj : Disjoint A B) (hlt : #A < #B) :
    ∃ b ∈ B, insert b A ∈ ℱ := by
  by_cases hAne : A.Nonempty
  · exact hex.exists_insert_of_card_lt hA hB hAne hdisj hlt
  · obtain rfl := not_nonempty_iff_eq_empty.mp hAne
    obtain ⟨b, hb⟩ := card_pos.mp hlt
    exact ⟨b, hb, by simpa using hatom.singleton_mem b⟩

/-- On an atomic set-system, `HasDirectedExchange` is equivalent to `HasWeakExchange` together
with the unrestricted strict-cardinality extension clause (`Disjoint A B → #A < #B → ...`). -/
theorem IsAtomicFamily.hasDirectedExchange_iff_unrestricted_lt {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) :
    HasDirectedExchange ℱ ↔
      HasWeakExchange ℱ ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, Disjoint A B → #A < #B →
        ∃ b ∈ B, insert b A ∈ ℱ := by
  refine ⟨fun hex ↦ ⟨hex.hasWeakExchange, fun A hA B hB hdisj hlt ↦
    hatom.exists_insert_of_hasDirectedExchange_of_card_lt hex hA hB hdisj hlt⟩, ?_⟩
  rintro ⟨hwe, hlt⟩ A hA B hB hAne hBne hdisj
  exact ⟨hwe A hA B hB hAne hBne hdisj, fun hcard ↦ hlt A hA B hB hdisj hcard⟩

/-- The size-ordered exchange condition: for any nonempty disjoint `A, B ∈ ℱ` with `#A ≤ #B`,
there exists `b ∈ B` such that `insert b A ∈ ℱ`. -/
@[expose] def HasSizeExchange (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B → #A ≤ #B →
    ∃ b ∈ B, insert b A ∈ ℱ

/-- Definitional unfolding of `HasSizeExchange`. -/
theorem hasSizeExchange_def (ℱ : Finset (Finset α)) :
    HasSizeExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B → #A ≤ #B →
        ∃ b ∈ B, insert b A ∈ ℱ := Iff.rfl

theorem hasSizeExchange_iff {ℱ : Finset (Finset α)} :
    HasSizeExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B → #A ≤ #B →
        ∃ b ∈ B, insert b A ∈ ℱ := Iff.rfl

/-- Size exchange implies weak exchange. -/
theorem HasSizeExchange.hasWeakExchange {ℱ : Finset (Finset α)} (h : HasSizeExchange ℱ) :
    HasWeakExchange ℱ := fun A hA B hB hAne hBne hdisj ↦ by
  rcases le_total #A #B with hle | hle
  · exact Or.inr (h A hA B hB hAne hBne hdisj hle)
  · exact Or.inl (h B hB A hA hBne hAne hdisj.symm hle)

/-- Size exchange implies directed exchange. -/
theorem HasSizeExchange.hasDirectedExchange {ℱ : Finset (Finset α)} (h : HasSizeExchange ℱ) :
    HasDirectedExchange ℱ := fun A hA B hB hAne hBne hdisj ↦
  ⟨h.hasWeakExchange A hA B hB hAne hBne hdisj,
    fun hlt ↦ h A hA B hB hAne hBne hdisj hlt.le⟩

/-- On an atomic set-system, `HasSizeExchange` is equivalent to requiring only `B.Nonempty`. -/
theorem IsAtomicFamily.hasSizeExchange_iff_right_nonempty {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) :
    HasSizeExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, B.Nonempty → Disjoint A B → #A ≤ #B →
        ∃ b ∈ B, insert b A ∈ ℱ := by
  refine ⟨fun h A hA B hB hBne hdisj hle ↦ ?_,
    fun h A hA B hB _ hBne hdisj hle ↦ h A hA B hB hBne hdisj hle⟩
  by_cases hAne : A.Nonempty
  · exact h A hA B hB hAne hBne hdisj hle
  · obtain rfl := not_nonempty_iff_eq_empty.mp hAne
    obtain ⟨b, hb⟩ := hBne
    exact ⟨b, hb, by simpa using hatom.singleton_mem b⟩

/-- On an atomic set-system, `HasSizeExchange` is equivalent to requiring `(A ∪ B).Nonempty`. -/
theorem IsAtomicFamily.hasSizeExchange_iff_union_nonempty {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) :
    HasSizeExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∪ B).Nonempty → Disjoint A B → #A ≤ #B →
        ∃ b ∈ B, insert b A ∈ ℱ := by
  rw [hatom.hasSizeExchange_iff_right_nonempty]
  refine ⟨fun h A hA B hB hAB hdisj hle ↦ ?_,
    fun h A hA B hB hBne hdisj hle ↦ h A hA B hB (hBne.mono subset_union_right) hdisj hle⟩
  have hBne : B.Nonempty := by
    by_contra hBempty
    obtain rfl := not_nonempty_iff_eq_empty.mp hBempty
    have hA0 : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    simp [hA0] at hAB
  exact h A hA B hB hBne hdisj hle

/-- The bilateral exchange condition: for any nonempty disjoint `A, B ∈ ℱ`, there exist both
`a ∈ A` with `insert a B ∈ ℱ` and `b ∈ B` with `insert b A ∈ ℱ`. -/
@[expose] def HasBilateralExchange (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
    (∃ a ∈ A, insert a B ∈ ℱ) ∧ (∃ b ∈ B, insert b A ∈ ℱ)

/-- Definitional unfolding of `HasBilateralExchange`. -/
theorem hasBilateralExchange_def (ℱ : Finset (Finset α)) :
    HasBilateralExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        (∃ a ∈ A, insert a B ∈ ℱ) ∧ (∃ b ∈ B, insert b A ∈ ℱ) := Iff.rfl

theorem hasBilateralExchange_iff {ℱ : Finset (Finset α)} :
    HasBilateralExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
        (∃ a ∈ A, insert a B ∈ ℱ) ∧ (∃ b ∈ B, insert b A ∈ ℱ) := Iff.rfl

/-- Bilateral exchange implies size exchange. -/
theorem HasBilateralExchange.hasSizeExchange {ℱ : Finset (Finset α)}
    (h : HasBilateralExchange ℱ) : HasSizeExchange ℱ :=
  fun A hA B hB hAne hBne hdisj _ ↦ (h A hA B hB hAne hBne hdisj).2

/-- Bilateral exchange implies directed exchange. -/
theorem HasBilateralExchange.hasDirectedExchange {ℱ : Finset (Finset α)}
    (h : HasBilateralExchange ℱ) : HasDirectedExchange ℱ :=
  h.hasSizeExchange.hasDirectedExchange

/-- Bilateral exchange implies weak exchange. -/
theorem HasBilateralExchange.hasWeakExchange {ℱ : Finset (Finset α)}
    (h : HasBilateralExchange ℱ) : HasWeakExchange ℱ :=
  h.hasSizeExchange.hasWeakExchange

/-- On a downward-closed set-system, bilateral exchange implies AAK exchange. -/
theorem HasBilateralExchange.hasAAKExchange_of_isLowerSet {ℱ : Finset (Finset α)}
    (h : HasBilateralExchange ℱ) (hlow : IsLowerSet (ℱ : Set (Finset α))) :
    HasAAKExchange ℱ := fun A hA B hB hAne hBne hdisj ↦ by
  obtain ⟨⟨a, ha, haB⟩, ⟨b, hb, hbA⟩⟩ := h A hA B hB hAne hBne hdisj
  exact ⟨a, ha, b, hb, Or.inl ⟨haB, hlow (insert_subset_insert b (erase_subset a A)) hbA⟩⟩

@[simp]
theorem hasBilateralExchange_univ [Fintype α] :
    HasBilateralExchange (univ : Finset (Finset α)) :=
  fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ ⟨⟨a, ha, mem_univ _⟩, ⟨b, hb, mem_univ _⟩⟩

@[simp]
theorem hasSizeExchange_univ [Fintype α] :
    HasSizeExchange (univ : Finset (Finset α)) :=
  hasBilateralExchange_univ.hasSizeExchange

@[simp]
theorem hasDirectedExchange_univ [Fintype α] :
    HasDirectedExchange (univ : Finset (Finset α)) :=
  hasBilateralExchange_univ.hasDirectedExchange

@[simp]
theorem hasWeakExchange_univ [Fintype α] :
    HasWeakExchange (univ : Finset (Finset α)) :=
  hasBilateralExchange_univ.hasWeakExchange

@[simp]
theorem hasAAKExchange_univ [Fintype α] :
    HasAAKExchange (univ : Finset (Finset α)) :=
  hasBilateralExchange_univ.hasAAKExchange_of_isLowerSet isLowerSet_univ

/-- The full powerset of `Finset.univ` satisfies bilateral exchange. -/
theorem hasBilateralExchange_powerset_univ [Fintype α] :
    HasBilateralExchange (univ : Finset α).powerset := by
  rw [powerset_univ]
  exact hasBilateralExchange_univ

/-- The full powerset of `Finset.univ` satisfies size exchange. -/
theorem hasSizeExchange_powerset_univ [Fintype α] :
    HasSizeExchange (univ : Finset α).powerset :=
  hasBilateralExchange_powerset_univ.hasSizeExchange

/-- The full powerset of `Finset.univ` satisfies directed exchange. -/
theorem hasDirectedExchange_powerset_univ [Fintype α] :
    HasDirectedExchange (univ : Finset α).powerset :=
  hasBilateralExchange_powerset_univ.hasDirectedExchange

/-- The full powerset of `Finset.univ` satisfies weak exchange. -/
theorem hasWeakExchange_powerset_univ [Fintype α] :
    HasWeakExchange (univ : Finset α).powerset :=
  hasBilateralExchange_powerset_univ.hasWeakExchange

/-- The full powerset of `Finset.univ` satisfies AAK exchange. -/
theorem hasAAKExchange_powerset_univ [Fintype α] :
    HasAAKExchange (univ : Finset α).powerset :=
  hasBilateralExchange_powerset_univ.hasAAKExchange_of_isLowerSet isLowerSet_powerset_univ

@[simp]
theorem hasEqualCardUnionExchange_univ [Fintype α] :
    HasEqualCardUnionExchange (univ : Finset (Finset α)) :=
  hasWeakExchange_univ.hasEqualCardUnionExchange

/-- The full powerset of `Finset.univ` satisfies equal-cardinality union exchange. -/
theorem hasEqualCardUnionExchange_powerset_univ [Fintype α] :
    HasEqualCardUnionExchange (univ : Finset α).powerset :=
  hasWeakExchange_powerset_univ.hasEqualCardUnionExchange

end ExchangeProperties

/-! ### 4. AAK Systems and Minimum Size `aakMinCard` -/

section AAKSystems

/-- An *AAK system* on `α` is a finite set-system that is atomic, downward closed (`IsLowerSet`),
and satisfies `HasAAKExchange`. -/
@[expose] def IsAAKSystem {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  IsAtomicFamily ℱ ∧ IsLowerSet (ℱ : Set (Finset α)) ∧ HasAAKExchange ℱ

/-- Definitional unfolding of `IsAAKSystem`. -/
theorem isAAKSystem_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    IsAAKSystem ℱ ↔ IsAtomicFamily ℱ ∧ IsLowerSet (ℱ : Set (Finset α)) ∧ HasAAKExchange ℱ :=
  Iff.rfl

@[simp]
theorem isAAKSystem_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} :
    IsAAKSystem ℱ ↔ IsAtomicFamily ℱ ∧ IsLowerSet (ℱ : Set (Finset α)) ∧ HasAAKExchange ℱ :=
  Iff.rfl

/-- An AAK system is atomic. -/
theorem IsAAKSystem.isAtomicFamily {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : IsAAKSystem ℱ) : IsAtomicFamily ℱ :=
  h.1

/-- An AAK system is downward closed. -/
theorem IsAAKSystem.isLowerSet {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : IsAAKSystem ℱ) : IsLowerSet (ℱ : Set (Finset α)) :=
  h.2.1

/-- An AAK system satisfies AAK exchange. -/
theorem IsAAKSystem.hasAAKExchange {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : IsAAKSystem ℱ) : HasAAKExchange ℱ :=
  h.2.2

/-- An AAK system satisfies weak exchange. -/
theorem IsAAKSystem.hasWeakExchange {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : IsAAKSystem ℱ) : HasWeakExchange ℱ :=
  h.hasAAKExchange.hasWeakExchange

/-- The full universe `Finset.univ` of subsets of `α` is an AAK system. -/
theorem isAAKSystem_univ {α : Type*} [Fintype α] [DecidableEq α] :
    IsAAKSystem (univ : Finset (Finset α)) :=
  ⟨isAtomicFamily_univ, isLowerSet_univ, hasAAKExchange_univ⟩

/-- The full powerset of `Finset.univ` is an AAK system. -/
theorem isAAKSystem_powerset_univ {α : Type*} [Fintype α] [DecidableEq α] :
    IsAAKSystem (univ : Finset α).powerset :=
  ⟨isAtomicFamily_powerset_univ, isLowerSet_powerset_univ, hasAAKExchange_powerset_univ⟩

/-- Decidability of `IsAtomicFamily` over a finite type. -/
scoped instance instDecidableIsAtomicFamily {α : Type*} [Fintype α] [DecidableEq α]
    (ℱ : Finset (Finset α)) : Decidable (IsAtomicFamily ℱ) :=
  decidable_of_iff (∅ ∈ ℱ ∧ ∀ a : α, {a} ∈ ℱ) isAtomicFamily_iff.symm

/-- Decidability of `HasAAKExchange`. -/
scoped instance instDecidableHasAAKExchange {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) : Decidable (HasAAKExchange ℱ) :=
  decidable_of_iff
    (∀ A ∈ ℱ, ∀ B ∈ ℱ, A.Nonempty → B.Nonempty → Disjoint A B →
      ∃ a ∈ A, ∃ b ∈ B,
        (insert a B ∈ ℱ ∧ insert b (A.erase a) ∈ ℱ) ∨
        (insert b A ∈ ℱ ∧ insert a (B.erase b) ∈ ℱ))
    hasAAKExchange_iff.symm

/-- Decidability of `IsAAKSystem` over a finite type. -/
scoped instance instDecidableIsAAKSystem {α : Type*} [Fintype α] [DecidableEq α]
    (ℱ : Finset (Finset α)) : Decidable (IsAAKSystem ℱ) :=
  decidable_of_iff
    (IsAtomicFamily ℱ ∧ (∀ A ∈ ℱ, A.powerset ⊆ ℱ) ∧ HasAAKExchange ℱ)
    (by simp only [isAAKSystem_iff, isLowerSet_coe_iff_powerset_subset])

/-- The finite collection of all AAK systems on `Fin n`. -/
def aakSystems (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  univ.filter IsAAKSystem

/-- Definitional unfolding of `aakSystems`. -/
theorem aakSystems_def (n : ℕ) : aakSystems n = univ.filter IsAAKSystem := by
  rw [aakSystems]

@[simp]
theorem mem_aakSystems_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ ∈ aakSystems n ↔ IsAAKSystem ℱ := by
  simp [aakSystems]

/-- The full powerset of `Fin n` belongs to `aakSystems n`. -/
theorem powerset_univ_mem_aakSystems (n : ℕ) :
    (univ : Finset (Fin n)).powerset ∈ aakSystems n :=
  mem_aakSystems_iff.mpr isAAKSystem_powerset_univ

/-- For every `n : ℕ`, `aakSystems n` is nonempty. -/
theorem aakSystems_nonempty (n : ℕ) : (aakSystems n).Nonempty :=
  ⟨(univ : Finset (Fin n)).powerset, powerset_univ_mem_aakSystems n⟩

/-- The extremal function `f(n)`: minimum cardinality of an AAK system on `Fin n`. -/
def aakMinCard (n : ℕ) : ℕ :=
  ((aakSystems n).image Finset.card).min' ((aakSystems_nonempty n).image Finset.card)

/-- Definitional unfolding of `aakMinCard`. -/
theorem aakMinCard_def (n : ℕ) :
    aakMinCard n =
      ((aakSystems n).image Finset.card).min' ((aakSystems_nonempty n).image Finset.card) := by
  rw [aakMinCard]

/-- Every AAK system on `Fin n` has cardinality at least `aakMinCard n`. -/
theorem IsAAKSystem.aakMinCard_le {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : IsAAKSystem ℱ) :
    aakMinCard n ≤ #ℱ :=
  min'_le _ _ (mem_image_of_mem Finset.card (mem_aakSystems_iff.mpr hℱ))

/-- For every `n : ℕ`, there exists an AAK system on `Fin n` attaining cardinality
`aakMinCard n`. -/
theorem exists_isAAKSystem_card_eq_aakMinCard (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsAAKSystem ℱ ∧ #ℱ = aakMinCard n := by
  obtain ⟨ℱ, hℱ, hcard⟩ :=
    mem_image.mp (min'_mem _ ((aakSystems_nonempty n).image Finset.card))
  exact ⟨ℱ, mem_aakSystems_iff.mp hℱ, hcard⟩

/-- Trivial linear lower bound `n + 1 ≤ aakMinCard n` from atomicity. -/
theorem add_one_le_aakMinCard (n : ℕ) : n + 1 ≤ aakMinCard n := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAAKSystem_card_eq_aakMinCard n
  simpa [hcard, Fintype.card_fin] using card_add_one_le_of_isAtomicFamily hℱ.isAtomicFamily

/-- Trivial exponential upper bound `aakMinCard n ≤ 2 ^ n` from the full powerset. -/
theorem aakMinCard_le_two_pow (n : ℕ) : aakMinCard n ≤ 2 ^ n := by
  simpa [card_powerset, card_univ, Fintype.card_fin] using isAAKSystem_powerset_univ.aakMinCard_le

@[simp]
theorem aakMinCard_zero : aakMinCard 0 = 1 :=
  le_antisymm (by simpa using aakMinCard_le_two_pow 0) (by simpa using add_one_le_aakMinCard 0)

@[simp]
theorem aakMinCard_one : aakMinCard 1 = 2 :=
  le_antisymm (by simpa using aakMinCard_le_two_pow 1) (by simpa using add_one_le_aakMinCard 1)

end AAKSystems

/-! ### 5. Pullback Along Embeddings -/

section Pullback

variable {α β : Type*}

/-- Contravariant pullback of a finite set-system `ℱ` on `α` along an embedding `e : β ↪ α`:
all finite subsets `A` of `β` whose image `A.map e` belongs to `ℱ`. -/
noncomputable def pullbackEmb (e : β ↪ α) (ℱ : Finset (Finset α)) : Finset (Finset β) :=
  ℱ.preimage (Finset.map e) (Finset.map_injective e).injOn

/-- Definitional unfolding of `pullbackEmb`. -/
theorem pullbackEmb_def (e : β ↪ α) (ℱ : Finset (Finset α)) :
    pullbackEmb e ℱ = ℱ.preimage (Finset.map e) (Finset.map_injective e).injOn := by
  rw [pullbackEmb]

@[simp]
theorem mem_pullbackEmb_iff {e : β ↪ α} {ℱ : Finset (Finset α)} {A : Finset β} :
    A ∈ pullbackEmb e ℱ ↔ A.map e ∈ ℱ :=
  mem_preimage

@[simp]
theorem pullbackEmb_empty (e : β ↪ α) : pullbackEmb e ∅ = ∅ := by
  ext A
  simp

@[simp]
theorem pullbackEmb_refl (ℱ : Finset (Finset α)) :
    pullbackEmb (Function.Embedding.refl α) ℱ = ℱ := by
  ext A
  simp

/-- Pullback along a composition of embeddings factors contravariantly. -/
theorem pullbackEmb_trans {γ : Type*} (e₁ : γ ↪ β) (e₂ : β ↪ α) (ℱ : Finset (Finset α)) :
    pullbackEmb (e₁.trans e₂) ℱ = pullbackEmb e₁ (pullbackEmb e₂ ℱ) := by
  ext A
  simp [Finset.map_map]

/-- Monotonicity of `pullbackEmb` in the family argument. -/
theorem pullbackEmb_mono (e : β ↪ α) {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    pullbackEmb e ℱ ⊆ pullbackEmb e 𝒢 := fun _ hA ↦
  mem_pullbackEmb_iff.mpr (h (mem_pullbackEmb_iff.mp hA))

@[simp]
theorem pullbackEmb_symm_apply_of_equiv (e : β ≃ α) (ℱ : Finset (Finset α)) :
    pullbackEmb e.symm.toEmbedding (pullbackEmb e.toEmbedding ℱ) = ℱ := by
  ext A
  simp [Finset.map_map]

/-- Pullback along an embedding cannot increase cardinality. -/
theorem card_pullbackEmb_le (e : β ↪ α) (ℱ : Finset (Finset α)) :
    #(pullbackEmb e ℱ) ≤ #ℱ := by
  rw [← card_map ⟨Finset.map e, Finset.map_injective e⟩]
  refine card_le_card fun _ hA ↦ ?_
  obtain ⟨A, hA', rfl⟩ := mem_map.mp hA
  exact mem_pullbackEmb_iff.mp hA'

/-- Pullback along an equivalence preserves cardinality. -/
theorem card_pullbackEmb_equiv (e : β ≃ α) (ℱ : Finset (Finset α)) :
    #(pullbackEmb e.toEmbedding ℱ) = #ℱ := by
  refine le_antisymm (card_pullbackEmb_le e.toEmbedding ℱ) ?_
  calc
    #ℱ = #(pullbackEmb e.symm.toEmbedding (pullbackEmb e.toEmbedding ℱ)) := by
      rw [pullbackEmb_symm_apply_of_equiv]
    _ ≤ #(pullbackEmb e.toEmbedding ℱ) := card_pullbackEmb_le _ _

/-- Pullback along an embedding cannot increase `setSystemRank`. -/
theorem setSystemRank_pullbackEmb_le (e : β ↪ α) (ℱ : Finset (Finset α)) :
    setSystemRank (pullbackEmb e ℱ) ≤ setSystemRank ℱ :=
  setSystemRank_le_iff.mpr fun A hA ↦ by
    simpa [card_map] using card_le_setSystemRank (mem_pullbackEmb_iff.mp hA)

/-- Pullback along an equivalence preserves `setSystemRank`. -/
theorem setSystemRank_pullbackEmb_equiv (e : β ≃ α) (ℱ : Finset (Finset α)) :
    setSystemRank (pullbackEmb e.toEmbedding ℱ) = setSystemRank ℱ := by
  refine le_antisymm (setSystemRank_pullbackEmb_le e.toEmbedding ℱ) ?_
  calc
    setSystemRank ℱ
      = setSystemRank (pullbackEmb e.symm.toEmbedding (pullbackEmb e.toEmbedding ℱ)) := by
        rw [pullbackEmb_symm_apply_of_equiv]
    _ ≤ setSystemRank (pullbackEmb e.toEmbedding ℱ) := setSystemRank_pullbackEmb_le _ _

/-- Atomicity pulls back along any embedding. -/
theorem IsAtomicFamily.pullbackEmb {ℱ : Finset (Finset α)} (h : IsAtomicFamily ℱ)
    (e : β ↪ α) : IsAtomicFamily (pullbackEmb e ℱ) :=
  ⟨mem_pullbackEmb_iff.mpr (by simpa using h.empty_mem),
    fun b ↦ mem_pullbackEmb_iff.mpr (by simpa using h.singleton_mem (e b))⟩

/-- Equivalence invariance of `IsAtomicFamily` under `pullbackEmb`. -/
theorem isAtomicFamily_pullbackEmb_equiv_iff (e : β ≃ α) (ℱ : Finset (Finset α)) :
    IsAtomicFamily (pullbackEmb e.toEmbedding ℱ) ↔ IsAtomicFamily ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

/-- Downward closure (`IsLowerSet`) pulls back along any embedding. -/
theorem isLowerSet_pullbackEmb {ℱ : Finset (Finset α)}
    (h : IsLowerSet (ℱ : Set (Finset α))) (e : β ↪ α) :
    IsLowerSet ((pullbackEmb e ℱ : Finset (Finset β)) : Set (Finset β)) :=
  fun _ _ hBA hA ↦ mem_coe.mpr (mem_pullbackEmb_iff.mpr
    (h (map_subset_map.mpr hBA) (mem_pullbackEmb_iff.mp (mem_coe.mp hA))))

/-- Equivalence invariance of downward closure under `pullbackEmb`. -/
theorem isLowerSet_pullbackEmb_equiv_iff (e : β ≃ α) (ℱ : Finset (Finset α)) :
    IsLowerSet ((pullbackEmb e.toEmbedding ℱ : Finset (Finset β)) : Set (Finset β)) ↔
      IsLowerSet (ℱ : Set (Finset α)) :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ isLowerSet_pullbackEmb h e.symm.toEmbedding,
    fun h ↦ isLowerSet_pullbackEmb h e.toEmbedding⟩

private lemma exists_insert_mem_pullbackEmb [DecidableEq α] [DecidableEq β]
    {e : β ↪ α} {ℱ : Finset (Finset α)} {A B : Finset β}
    (h : ∃ x ∈ A.map e, insert x (B.map e) ∈ ℱ) :
    ∃ a ∈ A, insert a B ∈ pullbackEmb e ℱ := by
  obtain ⟨x, hx, hxmem⟩ := h
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  exact ⟨a, ha, mem_pullbackEmb_iff.mpr (by simpa [map_insert] using hxmem)⟩

private lemma insert_erase_mem_pullbackEmb [DecidableEq α] [DecidableEq β]
    {e : β ↪ α} {ℱ : Finset (Finset α)} {A : Finset β} {a b : β}
    (h : insert (e b) ((A.map e).erase (e a)) ∈ ℱ) :
    insert b (A.erase a) ∈ pullbackEmb e ℱ :=
  mem_pullbackEmb_iff.mpr (by simpa [map_insert, map_erase] using h)

/-- AAK exchange pulls back along any embedding. -/
theorem HasAAKExchange.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : HasAAKExchange ℱ) (e : β ↪ α) :
    HasAAKExchange (pullbackEmb e ℱ) := by
  intro A hA B hB hAne hBne hdisj
  obtain ⟨x, hx, y, hy, ⟨hxB, hyA⟩ | ⟨hyA, hxB⟩⟩ := h (A.map e) (mem_pullbackEmb_iff.mp hA)
    (B.map e) (mem_pullbackEmb_iff.mp hB) hAne.map hBne.map (disjoint_map e |>.mpr hdisj)
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    refine ⟨a, ha, b, hb, Or.inl ⟨mem_pullbackEmb_iff.mpr (by simpa [map_insert] using hxB),
      insert_erase_mem_pullbackEmb hyA⟩⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    refine ⟨a, ha, b, hb, Or.inr ⟨mem_pullbackEmb_iff.mpr (by simpa [map_insert] using hyA),
      insert_erase_mem_pullbackEmb hxB⟩⟩

/-- Equivalence invariance of `HasAAKExchange` under `pullbackEmb`. -/
theorem hasAAKExchange_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    HasAAKExchange (pullbackEmb e.toEmbedding ℱ) ↔ HasAAKExchange ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

/-- Weak exchange pulls back along any embedding. -/
theorem HasWeakExchange.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : HasWeakExchange ℱ) (e : β ↪ α) :
    HasWeakExchange (pullbackEmb e ℱ) := by
  intro A hA B hB hAne hBne hdisj
  rcases h (A.map e) (mem_pullbackEmb_iff.mp hA) (B.map e) (mem_pullbackEmb_iff.mp hB)
      hAne.map hBne.map (disjoint_map e |>.mpr hdisj) with hAB | hBA
  · exact Or.inl (exists_insert_mem_pullbackEmb hAB)
  · exact Or.inr (exists_insert_mem_pullbackEmb hBA)

/-- Equivalence invariance of `HasWeakExchange` under `pullbackEmb`. -/
theorem hasWeakExchange_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    HasWeakExchange (pullbackEmb e.toEmbedding ℱ) ↔ HasWeakExchange ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

/-- Directed exchange pulls back along any embedding. -/
theorem HasDirectedExchange.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : HasDirectedExchange ℱ) (e : β ↪ α) :
    HasDirectedExchange (pullbackEmb e ℱ) := by
  intro A hA B hB hAne hBne hdisj
  refine ⟨h.hasWeakExchange.pullbackEmb e A hA B hB hAne hBne hdisj, fun hlt ↦ ?_⟩
  exact exists_insert_mem_pullbackEmb
    (h.exists_insert_of_card_lt (mem_pullbackEmb_iff.mp hA) (mem_pullbackEmb_iff.mp hB)
      hAne.map (disjoint_map e |>.mpr hdisj) (by simpa [card_map] using hlt))

/-- Equivalence invariance of `HasDirectedExchange` under `pullbackEmb`. -/
theorem hasDirectedExchange_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    HasDirectedExchange (pullbackEmb e.toEmbedding ℱ) ↔ HasDirectedExchange ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

/-- Size exchange pulls back along any embedding. -/
theorem HasSizeExchange.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : HasSizeExchange ℱ) (e : β ↪ α) :
    HasSizeExchange (pullbackEmb e ℱ) := by
  intro A hA B hB hAne hBne hdisj hle
  exact exists_insert_mem_pullbackEmb
    (h (A.map e) (mem_pullbackEmb_iff.mp hA) (B.map e) (mem_pullbackEmb_iff.mp hB)
      hAne.map hBne.map (disjoint_map e |>.mpr hdisj) (by simpa [card_map] using hle))

/-- Equivalence invariance of `HasSizeExchange` under `pullbackEmb`. -/
theorem hasSizeExchange_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    HasSizeExchange (pullbackEmb e.toEmbedding ℱ) ↔ HasSizeExchange ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

/-- Bilateral exchange pulls back along any embedding. -/
theorem HasBilateralExchange.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : HasBilateralExchange ℱ) (e : β ↪ α) :
    HasBilateralExchange (pullbackEmb e ℱ) := by
  intro A hA B hB hAne hBne hdisj
  have hmap := h (A.map e) (mem_pullbackEmb_iff.mp hA) (B.map e) (mem_pullbackEmb_iff.mp hB)
    hAne.map hBne.map (disjoint_map e |>.mpr hdisj)
  exact ⟨exists_insert_mem_pullbackEmb hmap.1, exists_insert_mem_pullbackEmb hmap.2⟩

/-- Equivalence invariance of `HasBilateralExchange` under `pullbackEmb`. -/
theorem hasBilateralExchange_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    HasBilateralExchange (pullbackEmb e.toEmbedding ℱ) ↔ HasBilateralExchange ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

/-- Being an AAK system pulls back along any embedding. -/
theorem IsAAKSystem.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : IsAAKSystem ℱ) (e : β ↪ α) :
    IsAAKSystem (pullbackEmb e ℱ) :=
  ⟨h.isAtomicFamily.pullbackEmb e, isLowerSet_pullbackEmb h.isLowerSet e,
    h.hasAAKExchange.pullbackEmb e⟩

/-- Equivalence invariance of `IsAAKSystem` under `pullbackEmb`. -/
theorem isAAKSystem_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    IsAAKSystem (pullbackEmb e.toEmbedding ℱ) ↔ IsAAKSystem ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

/-- Equal-cardinality union exchange pulls back along any embedding. -/
theorem HasEqualCardUnionExchange.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : HasEqualCardUnionExchange ℱ) (e : β ↪ α) :
    HasEqualCardUnionExchange (pullbackEmb e ℱ) := by
  intro A hA B hB hAne hBne hdisj hcard
  obtain ⟨C, hC, hCsub, hCcard⟩ := h (A.map e) (mem_pullbackEmb_iff.mp hA)
    (B.map e) (mem_pullbackEmb_iff.mp hB) hAne.map hBne.map (disjoint_map e |>.mpr hdisj)
    (by simpa [card_map] using hcard)
  let C' : Finset β := (A ∪ B).filter fun b ↦ e b ∈ C
  have hC'map : C'.map e = C := by
    ext x
    simp only [C', mem_map, mem_filter, mem_union]
    constructor
    · rintro ⟨b, ⟨_, hbC⟩, rfl⟩
      exact hbC
    · intro hxC
      have hxAB : x ∈ A.map e ∪ B.map e := hCsub hxC
      rcases mem_union.mp hxAB with hxA | hxB
      · obtain ⟨b, hbA, rfl⟩ := mem_map.mp hxA
        exact ⟨b, ⟨Or.inl hbA, hxC⟩, rfl⟩
      · obtain ⟨b, hbB, rfl⟩ := mem_map.mp hxB
        exact ⟨b, ⟨Or.inr hbB, hxC⟩, rfl⟩
  refine ⟨C', mem_pullbackEmb_iff.mpr (hC'map.symm ▸ hC), filter_subset _ _, ?_⟩
  have hlen : #C' = #C := by simpa [card_map] using congrArg Finset.card hC'map
  simpa [card_map] using hlen.trans hCcard

/-- Equivalence invariance of `HasEqualCardUnionExchange` under `pullbackEmb`. -/
theorem hasEqualCardUnionExchange_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    HasEqualCardUnionExchange (pullbackEmb e.toEmbedding ℱ) ↔ HasEqualCardUnionExchange ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

end Pullback

section MinCardTransfer

/-- Every AAK system on an arbitrary finite type `α` has at least `aakMinCard (Fintype.card α)`
members. -/
theorem IsAAKSystem.aakMinCard_le_of_fintype {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : IsAAKSystem ℱ) :
    aakMinCard (Fintype.card α) ≤ #ℱ := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  calc
    aakMinCard (Fintype.card α) ≤ #(Papers.arxiv_2103_14358.pullbackEmb e.toEmbedding ℱ) :=
      (hℱ.pullbackEmb e.toEmbedding).aakMinCard_le
    _ = #ℱ := card_pullbackEmb_equiv e ℱ

/-- Monotonicity of `aakMinCard`: enlarging the ground set cannot decrease the minimum
size of an AAK system. -/
theorem aakMinCard_mono : Monotone aakMinCard := by
  intro m n hmn
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAAKSystem_card_eq_aakMinCard n
  calc
    aakMinCard m ≤ #(pullbackEmb (Fin.castLEEmb hmn) ℱ) :=
      (hℱ.pullbackEmb (Fin.castLEEmb hmn)).aakMinCard_le
    _ ≤ #ℱ := card_pullbackEmb_le _ _
    _ = aakMinCard n := hcard

end MinCardTransfer

/-! ### 6. Inductive Exact-Cardinality Lemma 2.1 and Rank Lower Bound -/

section RankLowerBound

private lemma exists_mem_card_eq_of_choose_two_lt_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)},
      k.choose 2 < Fintype.card α → IsAtomicFamily ℱ → HasEqualCardUnionExchange ℱ →
      ∃ F ∈ ℱ, #F = k := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro α _ _ ℱ hn hatom _
    have hpos : 0 < Fintype.card α := by simpa using hn
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨{a}, hatom.singleton_mem a, card_singleton a⟩
  | succ k hk ih =>
    intro α _ _ ℱ hn hatom hex
    have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    have hk_lt : k.choose 2 < Fintype.card α := by omega
    obtain ⟨A, hA, hAcard⟩ := ih hk_lt hatom hex
    let e : {x : α // x ∉ A} ↪ α := Function.Embedding.subtype (· ∉ A)
    let ℱ' : Finset (Finset {x : α // x ∉ A}) := pullbackEmb e ℱ
    have hcard' : k.choose 2 < Fintype.card {x : α // x ∉ A} := by
      rw [Fintype.card_subtype_compl (· ∈ A), Fintype.card_coe]
      omega
    have hatom' : IsAtomicFamily ℱ' := hatom.pullbackEmb e
    obtain ⟨B', hB', hB'card⟩ := ih hcard' hatom' (hex.pullbackEmb e)
    let B : Finset α := B'.map e
    have hB : B ∈ ℱ := mem_pullbackEmb_iff.mp hB'
    have hBcard : #B = k := by simpa [B, card_map] using hB'card
    have hAne : A.Nonempty := card_pos.mp (by omega)
    have hBne : B.Nonempty := card_pos.mp (by omega)
    have hdisj : Disjoint A B := by
      rw [disjoint_left]
      intro x hxA hxB
      obtain ⟨y, -, rfl⟩ := mem_map.mp hxB
      exact y.2 hxA
    obtain ⟨C, hC, -, hCcard⟩ := hex A hA B hB hAne hBne hdisj (hAcard.trans hBcard.symm)
    exact ⟨C, hC, hAcard ▸ hCcard⟩

/-- Lemma 2.1 (`arXiv:2103.14358v3`) under the Section 1 Remark condition: if `k ≥ 1` and
`k.choose 2 < Fintype.card α`, then any atomic set-system on `α` satisfying
`HasEqualCardUnionExchange` contains a member of exact cardinality `k`. -/
theorem exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    ∃ F ∈ ℱ, #F = k :=
  exists_mem_card_eq_of_choose_two_lt_aux hk hn hatom hex

/-- Lemma 2.1 (`arXiv:2103.14358v3`) under weak exchange: if `k ≥ 1` and
`k.choose 2 < Fintype.card α`, then any atomic set-system on `α` satisfying `HasWeakExchange`
contains a member of exact cardinality `k`. -/
theorem exists_mem_card_eq_of_choose_two_lt {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    ∃ F ∈ ℱ, #F = k :=
  exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange
    hk hn hatom hex.hasEqualCardUnionExchange

/-- If `k ≥ 1` and `k.choose 2 < Fintype.card α`, then any atomic set-system on `α` satisfying
`HasEqualCardUnionExchange` has rank at least `k`. -/
theorem le_setSystemRank_of_choose_two_lt_of_hasEqualCardUnionExchange
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    k ≤ setSystemRank ℱ := by
  obtain ⟨F, hF, hFcard⟩ :=
    exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange hk hn hatom hex
  exact hFcard ▸ card_le_setSystemRank hF

/-- If `k ≥ 1` and `k.choose 2 < Fintype.card α`, then any atomic set-system on `α` satisfying
weak exchange has rank at least `k`. -/
theorem le_setSystemRank_of_choose_two_lt {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    k ≤ setSystemRank ℱ :=
  le_setSystemRank_of_choose_two_lt_of_hasEqualCardUnionExchange
    hk hn hatom hex.hasEqualCardUnionExchange

/-- Localized exact-cardinality Lemma 2.1 on an arbitrary (possibly infinite) type `α` under
`HasEqualCardUnionExchange`: if `k ≥ 1` and `k.choose 2 < #S`, then `ℱ` contains a subset `F ⊆ S`
of exact cardinality `k`. -/
theorem exists_mem_subset_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange
    {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α} {k : ℕ}
    (hk : 1 ≤ k) (hS : k.choose 2 < #S)
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    ∃ F ∈ ℱ, F ⊆ S ∧ #F = k := by
  let e : ↥S ↪ α := Function.Embedding.subtype (· ∈ S)
  let ℱ' : Finset (Finset ↥S) := pullbackEmb e ℱ
  have hcard : k.choose 2 < Fintype.card ↥S := by simpa using hS
  obtain ⟨F', hF', hF'card⟩ :=
    exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange
      hk hcard (hatom.pullbackEmb e) (hex.pullbackEmb e)
  refine ⟨F'.map e, mem_pullbackEmb_iff.mp hF', fun x hx ↦ ?_, by simpa [card_map] using hF'card⟩
  obtain ⟨y, -, rfl⟩ := mem_map.mp hx
  exact y.2

/-- Localized exact-cardinality Lemma 2.1 under weak exchange: if `k ≥ 1` and `k.choose 2 < #S`,
then `ℱ` contains a subset `F ⊆ S` of exact cardinality `k`. -/
theorem exists_mem_subset_card_eq_of_choose_two_lt {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S : Finset α} {k : ℕ} (hk : 1 ≤ k) (hS : k.choose 2 < #S)
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    ∃ F ∈ ℱ, F ⊆ S ∧ #F = k :=
  exists_mem_subset_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange
    hk hS hatom hex.hasEqualCardUnionExchange

/-- Localized rank lower bound on an arbitrary (possibly infinite) type `α`: if `k ≥ 1` and
`k.choose 2 < #S`, then any atomic set-system satisfying weak exchange contains a subset
`F ⊆ S` of cardinality at least `k`. -/
theorem exists_mem_subset_card_ge_of_choose_two_lt {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S : Finset α} {k : ℕ} (hk : 1 ≤ k) (hS : k.choose 2 < #S)
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    ∃ F ∈ ℱ, F ⊆ S ∧ k ≤ #F := by
  obtain ⟨F, hF, hFS, hFcard⟩ := exists_mem_subset_card_eq_of_choose_two_lt hk hS hatom hex
  exact ⟨F, hF, hFS, hFcard.ge⟩

end RankLowerBound

/-! ### 7. Non-Vacuity and Separation Witnesses -/

section Witnesses

private def leTwoFinThree : Finset (Finset (Fin 3)) :=
  univ.filter fun A ↦ #A ≤ 2

private lemma mem_leTwoFinThree_iff {A : Finset (Fin 3)} :
    A ∈ leTwoFinThree ↔ #A ≤ 2 := by
  simp [leTwoFinThree]

private lemma card_add_card_le_three_of_disjoint {A B : Finset (Fin 3)} (hdisj : Disjoint A B) :
    #A + #B ≤ 3 := by
  rw [← card_union_of_disjoint hdisj]
  simpa [Fintype.card_fin] using card_le_univ (A ∪ B)

private lemma insert_mem_leTwoFinThree_of_card_one {A : Finset (Fin 3)} {b : Fin 3}
    (hA : #A = 1) (hbA : b ∉ A) : insert b A ∈ leTwoFinThree := by
  rw [mem_leTwoFinThree_iff, card_insert_of_notMem hbA, hA]

private lemma insert_erase_mem_leTwoFinThree {B : Finset (Fin 3)} (hB : #B ≤ 2) {a b : Fin 3}
    (hb : b ∈ B) : insert a (B.erase b) ∈ leTwoFinThree := by
  rw [mem_leTwoFinThree_iff]
  have hsub : #(B.erase b) = #B - 1 := card_erase_of_mem hb
  have hle : #(insert a (B.erase b)) ≤ #(B.erase b) + 1 := card_insert_le a (B.erase b)
  omega

/-- Concrete non-vacuity and separation witness on `Fin 3`: the 7-element family of subsets of
cardinality at most `2` is a proper AAK system satisfying size exchange with rank `2`, yet failing
bilateral exchange. -/
theorem exists_nontrivial_isAAKSystem_hasSizeExchange_not_hasBilateralExchange :
    ∃ ℱ : Finset (Finset (Fin 3)),
      IsAAKSystem ℱ ∧ HasSizeExchange ℱ ∧ ¬ HasBilateralExchange ℱ ∧
      setSystemRank ℱ = 2 ∧ #ℱ = 7 := by
  refine ⟨leTwoFinThree,
    ⟨⟨by simp [mem_leTwoFinThree_iff], fun a ↦ by simp [mem_leTwoFinThree_iff]⟩,
      fun _ _ hBA hA ↦ mem_coe.mpr (mem_leTwoFinThree_iff.mpr
        ((card_le_card hBA).trans (mem_leTwoFinThree_iff.mp (mem_coe.mp hA)))), ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro A hA B hB hAne hBne hdisj
    rw [mem_leTwoFinThree_iff] at hA hB
    have hsum := card_add_card_le_three_of_disjoint hdisj
    have hposA := hAne.card_pos
    have hposB := hBne.card_pos
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    rcases le_total #A #B with hle | hle
    · exact ⟨a, ha, b, hb, Or.inr
        ⟨insert_mem_leTwoFinThree_of_card_one (by omega) (disjoint_right.mp hdisj hb),
         insert_erase_mem_leTwoFinThree hB hb⟩⟩
    · exact ⟨a, ha, b, hb, Or.inl
        ⟨insert_mem_leTwoFinThree_of_card_one (by omega) (disjoint_left.mp hdisj ha),
         insert_erase_mem_leTwoFinThree hA ha⟩⟩
  · intro A hA B hB hAne hBne hdisj hle
    rw [mem_leTwoFinThree_iff] at hA hB
    have hsum := card_add_card_le_three_of_disjoint hdisj
    have hposA := hAne.card_pos
    have hposB := hBne.card_pos
    obtain ⟨b, hb⟩ := hBne
    exact ⟨b, hb, insert_mem_leTwoFinThree_of_card_one (by omega) (disjoint_right.mp hdisj hb)⟩
  · intro hbi
    have h0 : ({0} : Finset (Fin 3)) ∈ leTwoFinThree := by simp [mem_leTwoFinThree_iff]
    have h12 : ({1, 2} : Finset (Fin 3)) ∈ leTwoFinThree := by rw [mem_leTwoFinThree_iff]; decide
    obtain ⟨⟨a, ha, ha12⟩, -⟩ :=
      hbi {0} h0 {1, 2} h12 (singleton_nonempty 0) ⟨1, by simp⟩ (by decide)
    rw [mem_singleton.mp ha, mem_leTwoFinThree_iff] at ha12
    revert ha12; decide
  · refine le_antisymm (setSystemRank_le_iff.mpr fun A hA ↦ mem_leTwoFinThree_iff.mp hA) ?_
    have h12 : ({1, 2} : Finset (Fin 3)) ∈ leTwoFinThree := by rw [mem_leTwoFinThree_iff]; decide
    exact (by decide : #({1, 2} : Finset (Fin 3)) = 2) ▸ card_le_setSystemRank h12
  · have hcompl : (univ : Finset (Finset (Fin 3))) \ leTwoFinThree = {univ} := by
      ext A
      simp only [mem_sdiff, mem_univ, true_and, mem_leTwoFinThree_iff, not_le, mem_singleton]
      refine ⟨fun hgt ↦ eq_univ_of_card A ?_, by rintro rfl; simp [Fintype.card_fin]⟩
      have hle : #A ≤ 3 := by simpa [Fintype.card_fin] using card_le_univ A
      rw [Fintype.card_fin]
      omega
    have hsub : leTwoFinThree ⊆ univ := subset_univ _
    have hsdiff : #(univ \ leTwoFinThree) = 8 - #leTwoFinThree := by
      rw [card_sdiff_of_subset hsub]; simp [Fintype.card_fin]
    rw [hcompl, card_singleton] at hsdiff
    have hle8 : #leTwoFinThree ≤ 8 := by simpa [Fintype.card_fin] using card_le_card hsub
    omega

private def unionExchangeFinSix : Finset (Finset (Fin 6)) :=
  univ.filter fun S ↦
    #S ≤ 3 ∨ (#S = 4 ∧ ¬ ({0, 1, 2} ⊆ S) ∧ ¬ ({3, 4, 5} ⊆ S))

private lemma mem_unionExchangeFinSix_iff {S : Finset (Fin 6)} :
    S ∈ unionExchangeFinSix ↔
      #S ≤ 3 ∨ (#S = 4 ∧ ¬ ({0, 1, 2} ⊆ S) ∧ ¬ ({3, 4, 5} ⊆ S)) := by
  simp [unionExchangeFinSix]

/-- Concrete separation witness on `Fin 6`: `unionExchangeFinSix` is an atomic set-system
satisfying the Section 1 Remark condition `HasEqualCardUnionExchange`, yet failing
`HasWeakExchange` on the disjoint pair `{0, 1, 2}` and `{3, 4, 5}`. -/
theorem exists_nontrivial_hasEqualCardUnionExchange_not_hasWeakExchange :
    ∃ ℱ : Finset (Finset (Fin 6)),
      IsAtomicFamily ℱ ∧ HasEqualCardUnionExchange ℱ ∧ ¬ HasWeakExchange ℱ := by
  refine ⟨unionExchangeFinSix,
    ⟨by simp [mem_unionExchangeFinSix_iff], fun a ↦ by simp [mem_unionExchangeFinSix_iff]⟩,
    ?_, ?_⟩
  · intro A _ B _ hAne _ hdisj hcard
    have hunion_card : #(A ∪ B) = #A + #B := card_union_of_disjoint hdisj
    have hle6 : #(A ∪ B) ≤ 6 := by simpa [Fintype.card_fin] using card_le_univ (A ∪ B)
    have hposA : 0 < #A := hAne.card_pos
    have hAle3 : #A ≤ 3 := by omega
    by_cases hA3 : #A = 3
    · have huniv : A ∪ B = univ := eq_univ_of_card (A ∪ B) (by rw [Fintype.card_fin]; omega)
      refine ⟨({0, 1, 3, 4} : Finset (Fin 6)), ?_, by rw [huniv]; exact subset_univ _,
        by rw [hA3]; decide⟩
      rw [mem_unionExchangeFinSix_iff]
      exact Or.inr (by decide)
    · obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq (s := A ∪ B) (n := #A + 1) (by omega)
      exact ⟨C, mem_unionExchangeFinSix_iff.mpr (Or.inl (by omega)), hCsub, hCcard⟩
  · intro hwe
    have hA : ({0, 1, 2} : Finset (Fin 6)) ∈ unionExchangeFinSix := by
      rw [mem_unionExchangeFinSix_iff]; exact Or.inl (by decide)
    have hB : ({3, 4, 5} : Finset (Fin 6)) ∈ unionExchangeFinSix := by
      rw [mem_unionExchangeFinSix_iff]; exact Or.inl (by decide)
    rcases hwe {0, 1, 2} hA {3, 4, 5} hB ⟨0, by simp⟩ ⟨3, by simp⟩ (by decide) with
      ⟨a, ha, haB⟩ | ⟨b, hb, hbA⟩
    · rw [mem_unionExchangeFinSix_iff] at haB
      have hcard4 : #(insert a ({3, 4, 5} : Finset (Fin 6))) = 4 := by
        rw [card_insert_of_notMem (disjoint_left.mp (by decide : Disjoint ({0, 1,
          2} : Finset (Fin 6))
          {3, 4, 5}) ha)]
        decide
      rcases haB with hle3 | ⟨-, -, hnot⟩
      · omega
      · exact hnot (subset_insert a _)
    · rw [mem_unionExchangeFinSix_iff] at hbA
      have hcard4 : #(insert b ({0, 1, 2} : Finset (Fin 6))) = 4 := by
        rw [card_insert_of_notMem (disjoint_right.mp (by decide : Disjoint ({0, 1,
          2} : Finset (Fin 6))
          {3, 4, 5}) hb)]
        decide
      rcases hbA with hle3 | ⟨-, hnot, -⟩
      · omega
      · exact hnot (subset_insert b _)

end Witnesses

end Papers.arxiv_2103_14358
