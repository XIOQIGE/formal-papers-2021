module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.Birkhoff

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Rings of Sets, Birkhoff Representation, and Minimal Differences

This module formalizes the finite ring-of-sets theory used in Section 3 (`main.tex:112-119`) and
Section 4 (`main.tex:181-189`) of Changyong Hu and Vijay K. Garg,
*Characterization of Super-stable Matchings* (`arXiv:2105.09602`), citing Birkhoff (1937) and
Gusfield and Irving (1989):

* **Theorem 4** (`main.tex:116-119`): Birkhoff's representation theorem for rings of sets via
  irreducible elements `I(ℱ)` (proved both for rings containing `∅` and for general nonempty
  rings via nonempty lower sets of `I(ℱ)` and all lower sets of join-irreducibles
  `I(ℱ) \ {F₀}`).
* **Theorem 9** (`main.tex:183-185`): every saturated chain from `F` to `F'` in `ℱ` contains the
  exact same set of minimal differences.
* **Theorem 10** (`main.tex:187-189`): the minimal differences `D(ℱ)` ordered by appearing-before
  on every maximal chain form a poset whose closed subsets (lower sets) are in order-preserving
  one-to-one correspondence with `ℱ`.

## Main definitions

* `Papers.arxiv_2105_09602.RingOfSets`: a nonempty finite family of subsets of a finite base
  set closed under union and intersection.
* `Papers.arxiv_2105_09602.RingOfSets.botElem`,
  `Papers.arxiv_2105_09602.RingOfSets.topElem`,
  `Papers.arxiv_2105_09602.RingOfSets.minContaining`,
  `Papers.arxiv_2105_09602.RingOfSets.irreducibles`,
  `Papers.arxiv_2105_09602.RingOfSets.joinIrreducibles`.
* `Papers.arxiv_2105_09602.RingOfSets.IsCover`,
  `Papers.arxiv_2105_09602.RingOfSets.IsSaturatedChain`,
  `Papers.arxiv_2105_09602.RingOfSets.IsMaximalChain`,
  `Papers.arxiv_2105_09602.RingOfSets.minimalDifferences`,
  `Papers.arxiv_2105_09602.RingOfSets.DiffPrec`,
  `Papers.arxiv_2105_09602.RingOfSets.MinimalDiff`.

## Main results

* `Papers.arxiv_2105_09602.RingOfSets.orderIsoLowerSetIrreducibles_of_empty_mem`,
  `Papers.arxiv_2105_09602.RingOfSets.orderIsoNonemptyLowerSetIrreducibles`,
  `Papers.arxiv_2105_09602.RingOfSets.orderIsoLowerSetJoinIrreducibles`.
* `Papers.arxiv_2105_09602.RingOfSets.chainDiffs_eq_of_saturatedChain`.
* `Papers.arxiv_2105_09602.RingOfSets.orderIsoLowerSetMinimalDifferences`.
-/

public section

namespace Papers.arxiv_2105_09602

/-- Transport an order isomorphism `α ≃o γ` to an order isomorphism `LowerSet α ≃o LowerSet γ`. -/
def lowerSetCongr {α γ : Type*} [Preorder α] [Preorder γ] (e : α ≃o γ) :
    LowerSet α ≃o LowerSet γ where
  toFun S := ⟨e '' (S : Set α), fun _ _ hle ⟨a, ha, hya⟩ =>
    ⟨e.symm _, S.lower (e.le_iff_le.1 (by simpa [hya] using hle)) ha, e.apply_symm_apply _⟩⟩
  invFun T := ⟨e.symm '' (T : Set γ), fun _ _ hle ⟨c, hc, hxc⟩ =>
    ⟨e _, T.lower (e.symm.le_iff_le.1 (by simpa [hxc] using hle)) hc, e.symm_apply_apply _⟩⟩
  left_inv S := by
    ext a
    simp only [SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hba⟩
      rw [← hba, e.symm_apply_apply]
      exact hb
    · intro ha
      exact ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩
  right_inv T := by
    ext c
    simp only [SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hdc⟩
      rw [← hdc, e.apply_symm_apply]
      exact hd
    · intro hc
      exact ⟨e.symm c, ⟨c, hc, rfl⟩, e.apply_symm_apply c⟩
  map_rel_iff' := by
    intro S₁ S₂
    constructor
    · intro hle a ha
      obtain ⟨b, hb, hab⟩ := hle (Set.mem_image_of_mem e ha)
      exact (e.injective hab) ▸ hb
    · intro hle c ⟨a, ha, hac⟩
      exact ⟨a, hle ha, hac⟩

/-- A finite ring of sets over a base type `β`: a nonempty finite family of finite subsets of `β`
closed under binary union and intersection. -/
@[ext]
structure RingOfSets (β : Type*) [DecidableEq β] where
  /-- The finite family `ℱ` of subsets of `β`. -/
  sets : Finset (Finset β)
  /-- The family is nonempty. -/
  nonempty : sets.Nonempty
  /-- Closure under binary union. -/
  union_mem : ∀ {s t}, s ∈ sets → t ∈ sets → s ∪ t ∈ sets
  /-- Closure under binary intersection. -/
  inter_mem : ∀ {s t}, s ∈ sets → t ∈ sets → s ∩ t ∈ sets

namespace RingOfSets

variable {β : Type*} [DecidableEq β] (ℱ : RingOfSets β)

/-- Finite nonempty union of elements of `ℱ` remains in `ℱ`. -/
theorem biUnion_mem {S : Finset (Finset β)} (hSne : S.Nonempty) (hS : S ⊆ ℱ.sets) :
    S.biUnion id ∈ ℱ.sets := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hSne)
  | insert a T ha ih =>
    rw [Finset.biUnion_insert]
    have haF : a ∈ ℱ.sets := hS (Finset.mem_insert_self a T)
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simpa using haF
    · exact ℱ.union_mem haF (ih hTne (fun x hx => hS (Finset.mem_insert_of_mem hx)))

/-- Finite nonempty intersection of elements of `ℱ` remains in `ℱ`. -/
theorem inf'_mem {S : Finset (Finset β)} (hSne : S.Nonempty) (hS : S ⊆ ℱ.sets) :
    S.inf' hSne id ∈ ℱ.sets := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hSne)
  | insert a T ha ih =>
    have haF : a ∈ ℱ.sets := hS (Finset.mem_insert_self a T)
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simpa using haF
    · rw [Finset.inf'_insert hTne]
      exact ℱ.inter_mem haF (ih hTne (fun x hx => hS (Finset.mem_insert_of_mem hx)))

/-- The unique minimal element `F₀ = ⋂ ℱ` of `ℱ`. -/
def botElem : Finset β := ℱ.sets.inf' ℱ.nonempty id

/-- The unique maximal element `F_z = ⋃ ℱ` of `ℱ`. -/
def topElem : Finset β := ℱ.sets.biUnion id

/-- `botElem ℱ` belongs to `ℱ`. -/
theorem botElem_mem : ℱ.botElem ∈ ℱ.sets :=
  ℱ.inf'_mem ℱ.nonempty Finset.Subset.rfl

/-- `topElem ℱ` belongs to `ℱ`. -/
theorem topElem_mem : ℱ.topElem ∈ ℱ.sets :=
  ℱ.biUnion_mem ℱ.nonempty Finset.Subset.rfl

/-- `botElem ℱ` is contained in every element of `ℱ`. -/
theorem botElem_subset {s : Finset β} (hs : s ∈ ℱ.sets) : ℱ.botElem ⊆ s :=
  Finset.inf'_le id hs

/-- Every element of `ℱ` is contained in `topElem ℱ`. -/
theorem subset_topElem {s : Finset β} (hs : s ∈ ℱ.sets) : s ⊆ ℱ.topElem :=
  Finset.subset_biUnion_of_mem id hs

/-- Subfamily `ℱ(a) = {F ∈ ℱ | a ∈ F}` of elements containing `a`. -/
def containing (a : β) : Finset (Finset β) :=
  ℱ.sets.filter fun s => a ∈ s

/-- Membership in `containing ℱ a`. -/
@[simp] theorem mem_containing {a : β} {s : Finset β} :
    s ∈ ℱ.containing a ↔ s ∈ ℱ.sets ∧ a ∈ s := by
  simp [containing]

/-- When `ℱ(a)` is nonempty, `minContaining ℱ a h` is the unique minimal element `F(a) ∈ ℱ(a)`. -/
def minContaining (a : β) (ha : (ℱ.containing a).Nonempty) : Finset β :=
  (ℱ.containing a).inf' ha id

/-- `minContaining ℱ a ha` belongs to `ℱ`. -/
theorem minContaining_mem (a : β) (ha : (ℱ.containing a).Nonempty) :
    ℱ.minContaining a ha ∈ ℱ.sets :=
  ℱ.inf'_mem ha (Finset.filter_subset _ _)

/-- `a ∈ minContaining ℱ a ha`. -/
theorem mem_minContaining (a : β) (ha : (ℱ.containing a).Nonempty) :
    a ∈ ℱ.minContaining a ha := by
  have h : ∀ s ∈ ℱ.containing a, ({a} : Finset β) ⊆ s := fun s hs =>
    Finset.singleton_subset_iff.2 (ℱ.mem_containing.1 hs).2
  have hle : ({a} : Finset β) ≤ ℱ.minContaining a ha := Finset.le_inf' ha _ h
  exact Finset.singleton_subset_iff.1 hle

/-- `minContaining ℱ a ha` is contained in every `s ∈ ℱ` containing `a`. -/
theorem minContaining_subset {a : β} (ha : (ℱ.containing a).Nonempty)
    {s : Finset β} (hs : s ∈ ℱ.sets) (has : a ∈ s) :
    ℱ.minContaining a ha ⊆ s :=
  Finset.inf'_le id (ℱ.mem_containing.2 ⟨hs, has⟩)

/-- The set `I(ℱ)` of all irreducible elements `F(a)` (for `a ∈ topElem ℱ`). -/
def irreducibles : Finset (Finset β) :=
  ℱ.sets.filter fun s => ∃ a ∈ s, ∀ t ∈ ℱ.sets, a ∈ t → s ⊆ t

/-- The set `I*(ℱ) = I(ℱ) \ {F₀}` of non-minimal (join-irreducible) elements of `ℱ`. -/
def joinIrreducibles : Finset (Finset β) :=
  ℱ.irreducibles.erase ℱ.botElem

/-- Characterization of `irreducibles ℱ`: `s ∈ I(ℱ)` iff `s = F(a)` for some `a` with
`ℱ(a)` nonempty. -/
theorem mem_irreducibles_iff {s : Finset β} :
    s ∈ ℱ.irreducibles ↔ ∃ (a : β) (ha : (ℱ.containing a).Nonempty), s = ℱ.minContaining a ha := by
  constructor
  · intro hs
    obtain ⟨hsF, a, has, hmin⟩ := Finset.mem_filter.1 hs
    have ha : (ℱ.containing a).Nonempty := ⟨s, ℱ.mem_containing.2 ⟨hsF, has⟩⟩
    refine ⟨a, ha, Finset.Subset.antisymm (hmin _ (ℱ.minContaining_mem a ha)
      (ℱ.mem_minContaining a ha)) (ℱ.minContaining_subset ha hsF has)⟩
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_filter.2 ⟨ℱ.minContaining_mem a ha, a, ℱ.mem_minContaining a ha,
      fun t ht hat => ℱ.minContaining_subset ha ht hat⟩

/-- Every `s ∈ I(ℱ)` belongs to `ℱ`. -/
theorem subset_of_mem_irreducibles : ℱ.irreducibles ⊆ ℱ.sets :=
  Finset.filter_subset _ _

/-- Every `s ∈ I*(ℱ)` belongs to `ℱ` and is distinct from `botElem ℱ`. -/
theorem mem_joinIrreducibles_iff {s : Finset β} :
    s ∈ ℱ.joinIrreducibles ↔ s ∈ ℱ.irreducibles ∧ s ≠ ℱ.botElem := by
  simp [joinIrreducibles, and_comm]

/-- A subset `s ∈ ℱ` belongs to `joinIrreducibles ℱ` iff `s = F(a)` for some
`a ∈ topElem ℱ \ botElem ℱ`. -/
theorem mem_joinIrreducibles_iff_exists {s : Finset β} :
    s ∈ ℱ.joinIrreducibles ↔
      ∃ (a : β) (ha : (ℱ.containing a).Nonempty), a ∉ ℱ.botElem ∧ s = ℱ.minContaining a ha := by
  rw [mem_joinIrreducibles_iff, mem_irreducibles_iff]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hne⟩
    refine ⟨a, ha, fun hbot => hne ?_, rfl⟩
    exact Finset.Subset.antisymm
      (ℱ.minContaining_subset ha ℱ.botElem_mem hbot)
      (ℱ.botElem_subset (ℱ.minContaining_mem a ha))
  · rintro ⟨a, ha, hnotbot, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, fun heq => hnotbot (heq ▸ ℱ.mem_minContaining a ha)⟩

/-- Join-irreducibility property: if `p ∈ joinIrreducibles ℱ` and `p ⊆ s ∪ t` with `s, t ∈ ℱ`,
then `p ⊆ s` or `p ⊆ t`. -/
theorem subset_union_iff_of_mem_joinIrreducibles {p s t : Finset β}
    (hp : p ∈ ℱ.joinIrreducibles) (hs : s ∈ ℱ.sets) (ht : t ∈ ℱ.sets) :
    p ⊆ s ∪ t ↔ p ⊆ s ∨ p ⊆ t := by
  constructor
  · intro hsub
    obtain ⟨a, ha, -, rfl⟩ := ℱ.mem_joinIrreducibles_iff_exists.1 hp
    rcases Finset.mem_union.1 (hsub (ℱ.mem_minContaining a ha)) with has | hat
    · exact Or.inl (ℱ.minContaining_subset ha hs has)
    · exact Or.inr (ℱ.minContaining_subset ha ht hat)
  · rintro (h | h)
    · exact h.trans Finset.subset_union_left
    · exact h.trans Finset.subset_union_right

/-- Prime property for `p ∈ irreducibles ℱ` and any finite subset `S ⊆ ℱ`. -/
theorem subset_biUnion_iff_of_mem_irreducibles {p : Finset β} {S : Finset (Finset β)}
    (hp : p ∈ ℱ.irreducibles) (hS : S ⊆ ℱ.sets) :
    p ⊆ S.biUnion id ↔ ∃ q ∈ S, p ⊆ q := by
  constructor
  · intro hsub
    obtain ⟨a, ha, rfl⟩ := ℱ.mem_irreducibles_iff.1 hp
    obtain ⟨q, hqS, haq⟩ := Finset.mem_biUnion.1 (hsub (ℱ.mem_minContaining a ha))
    exact ⟨q, hqS, ℱ.minContaining_subset ha (hS hqS) haq⟩
  · rintro ⟨q, hqS, hpq⟩
    exact hpq.trans (Finset.subset_biUnion_of_mem id hqS)

/-! ### Theorem 4: Birkhoff Representation for Rings of Sets (`main.tex:116-119`) -/

/-- **Theorem 4 (General form, via join-irreducibles `I*(ℱ) = I(ℱ) \ {F₀}`)**
(Birkhoff 1937; Gusfield–Irving 1989; Section 3, `main.tex:116-119`):
there is an order isomorphism between the lower sets of `(I*(ℱ), ⊆)` and `(ℱ, ⊆)`, given by
`S ↦ F₀ ∪ ⋃ S` and `F ↦ {p ∈ I*(ℱ) | p ⊆ F}`. -/
noncomputable def orderIsoLowerSetJoinIrreducibles :
    LowerSet {p : Finset β // p ∈ ℱ.joinIrreducibles} ≃o {s : Finset β // s ∈ ℱ.sets} := by
  classical
  refine Equiv.toOrderIso
    { toFun := fun S =>
        ⟨ℱ.botElem ∪ (S : Set {p // p ∈ ℱ.joinIrreducibles}).toFinset.biUnion Subtype.val, by
          rcases (S : Set {p // p ∈ ℱ.joinIrreducibles}).toFinset.eq_empty_or_nonempty
            with hempty | hne
          · rw [hempty, Finset.biUnion_empty, Finset.union_empty]
            exact ℱ.botElem_mem
          · refine ℱ.union_mem ℱ.botElem_mem ?_
            have hbi : (S : Set {p // p ∈ ℱ.joinIrreducibles}).toFinset.biUnion Subtype.val =
                ((S : Set {p // p ∈ ℱ.joinIrreducibles}).toFinset.image
                  Subtype.val).biUnion id := by
              ext x; simp
            rw [hbi]
            exact ℱ.biUnion_mem (hne.image _) (fun q hq => by
              obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 hq
              exact ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hp).1)⟩
      invFun := fun s =>
        ⟨{p : {p // p ∈ ℱ.joinIrreducibles} | p.1 ⊆ s.1},
         fun p q hqp hps => Finset.Subset.trans hqp hps⟩
      left_inv := fun S => by
        ext ⟨p, hp⟩
        change p ⊆ ℱ.botElem ∪
          (S : Set {p // p ∈ ℱ.joinIrreducibles}).toFinset.biUnion Subtype.val ↔ ⟨p, hp⟩ ∈ S
        constructor
        · intro hsub
          obtain ⟨a, ha, hnotbot, rfl⟩ := ℱ.mem_joinIrreducibles_iff_exists.1 hp
          have ha_mem := hsub (ℱ.mem_minContaining a ha)
          rcases Finset.mem_union.1 ha_mem with hbot | hbi
          · exact False.elim (hnotbot hbot)
          · obtain ⟨⟨q, hq⟩, hqS, haq⟩ := Finset.mem_biUnion.1 hbi
            have hle : (⟨ℱ.minContaining a ha, hp⟩ : {p // p ∈ ℱ.joinIrreducibles}) ≤ ⟨q, hq⟩ :=
              ℱ.minContaining_subset ha
                (ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hq).1) haq
            exact S.lower hle (Set.mem_toFinset.1 hqS)
        · intro hpS
          exact (Finset.subset_biUnion_of_mem Subtype.val
            (Set.mem_toFinset.2 hpS)).trans Finset.subset_union_right
      right_inv := fun ⟨s, hs⟩ => by
        ext a
        simp only [Finset.mem_union, Finset.mem_biUnion, Set.mem_toFinset, SetLike.mem_coe]
        constructor
        · rintro (hbot | ⟨⟨p, hp⟩, hpS, hap⟩)
          · exact ℱ.botElem_subset hs hbot
          · exact hpS hap
        · intro has
          by_cases hbot : a ∈ ℱ.botElem
          · exact Or.inl hbot
          · right
            have ha : (ℱ.containing a).Nonempty := ⟨s, ℱ.mem_containing.2 ⟨hs, has⟩⟩
            have hp : ℱ.minContaining a ha ∈ ℱ.joinIrreducibles :=
              ℱ.mem_joinIrreducibles_iff_exists.2 ⟨a, ha, hbot, rfl⟩
            exact ⟨⟨ℱ.minContaining a ha, hp⟩, ℱ.minContaining_subset ha hs has,
              ℱ.mem_minContaining a ha⟩ }
    ?_ ?_
  · intro S₁ S₂ hle
    change ℱ.botElem ∪ _ ⊆ ℱ.botElem ∪ _
    refine Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
    intro p hp
    exact Set.mem_toFinset.2 (hle (Set.mem_toFinset.1 hp))
  · intro s₁ s₂ hle p hp
    exact Finset.Subset.trans hp hle

/-- **Theorem 4 (Rings containing `∅`)** (`main.tex:116-119`):
when `∅ ∈ ℱ` (so `botElem ℱ = ∅`), `joinIrreducibles ℱ = irreducibles ℱ` and `S ↦ ⋃ S` is an
order isomorphism between all closed subsets (lower sets) of `I(ℱ)` and `ℱ`, satisfying
`⋃ S ⊆ ⋃ S' ↔ S ⊆ S'`. -/
noncomputable def orderIsoLowerSetIrreducibles_of_empty_mem (h0 : ∅ ∈ ℱ.sets) :
    LowerSet {p : Finset β // p ∈ ℱ.irreducibles} ≃o {s : Finset β // s ∈ ℱ.sets} := by
  have hbot : ℱ.botElem = ∅ := Finset.subset_empty.1 (ℱ.botElem_subset h0)
  have hiff : ∀ p, p ∈ ℱ.irreducibles ↔ p ∈ ℱ.joinIrreducibles := fun p => by
    rw [ℱ.mem_joinIrreducibles_iff]
    refine ⟨fun hp => ⟨hp, fun heq => ?_⟩, And.left⟩
    obtain ⟨a, ha, hpeq⟩ := ℱ.mem_irreducibles_iff.1 hp
    have := ℱ.mem_minContaining a ha
    rw [← hpeq, heq, hbot] at this
    exact Finset.notMem_empty a this
  let e : {p : Finset β // p ∈ ℱ.irreducibles} ≃o {p : Finset β // p ∈ ℱ.joinIrreducibles} :=
    { toFun := fun p => ⟨p.1, (hiff p.1).1 p.2⟩
      invFun := fun p => ⟨p.1, (hiff p.1).2 p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact (lowerSetCongr e).trans ℱ.orderIsoLowerSetJoinIrreducibles

/-- Explicit union formula for `orderIsoLowerSetIrreducibles_of_empty_mem` (`main.tex:118`):
`F = ⋃ S` and `F ⊆ F' ↔ S ⊆ S'`. -/
theorem orderIsoLowerSetIrreducibles_of_empty_mem_apply (h0 : ∅ ∈ ℱ.sets)
    (S : LowerSet {p : Finset β // p ∈ ℱ.irreducibles}) :
    (ℱ.orderIsoLowerSetIrreducibles_of_empty_mem h0 S).1 =
      (by
        classical
        exact (S : Set {p // p ∈ ℱ.irreducibles}).toFinset.biUnion Subtype.val) := by
  classical
  have hbot : ℱ.botElem = ∅ := Finset.subset_empty.1 (ℱ.botElem_subset h0)
  ext a
  change a ∈ ℱ.botElem ∪ _ ↔ a ∈ _
  rw [hbot, Finset.empty_union]
  simp only [Finset.mem_biUnion, Set.mem_toFinset, SetLike.mem_coe, Subtype.exists]
  constructor
  · rintro ⟨p, hp, hmem, hap⟩
    obtain ⟨⟨q, hq⟩, hqS, hqp⟩ := hmem
    have hqp' : q = p := congrArg Subtype.val hqp
    subst hqp'
    exact ⟨q, hq, hqS, hap⟩
  · rintro ⟨p, hp, hpS, hap⟩
    have hpj : p ∈ ℱ.joinIrreducibles := by
      refine ℱ.mem_joinIrreducibles_iff.2 ⟨hp, fun heq => ?_⟩
      obtain ⟨b, hb, hbeq⟩ := ℱ.mem_irreducibles_iff.1 hp
      have := ℱ.mem_minContaining b hb
      rw [← hbeq, heq, hbot] at this
      exact Finset.notMem_empty b this
    exact ⟨p, hpj, ⟨⟨p, hp⟩, hpS, rfl⟩, hap⟩

/-- **Theorem 4 (General nonempty ring, nonempty closed subsets of `I(ℱ)`)** (`main.tex:116-119`):
when `botElem ℱ ≠ ∅`, `botElem ℱ ∈ I(ℱ)` is the minimum element of `I(ℱ)`, and `S ↦ ⋃ S` is an
order isomorphism between nonempty lower sets of `I(ℱ)` and `ℱ`, with `⋃ S ⊆ ⋃ S' ↔ S ⊆ S'`. -/
noncomputable def orderIsoNonemptyLowerSetIrreducibles (hbot_ne : ℱ.botElem.Nonempty) :
    {S : LowerSet {p : Finset β // p ∈ ℱ.irreducibles} //
      (S : Set {p : Finset β // p ∈ ℱ.irreducibles}).Nonempty} ≃o
      {s : Finset β // s ∈ ℱ.sets} := by
  classical
  have hbot_irr : ℱ.botElem ∈ ℱ.irreducibles := by
    obtain ⟨a, ha_bot⟩ := hbot_ne
    exact Finset.mem_filter.2 ⟨ℱ.botElem_mem, a, ha_bot, fun t ht _ => ℱ.botElem_subset ht⟩
  refine Equiv.toOrderIso
    { toFun := fun S =>
        ⟨(S.1 : Set {p // p ∈ ℱ.irreducibles}).toFinset.biUnion Subtype.val, by
          have hne : (S.1 : Set {p // p ∈ ℱ.irreducibles}).toFinset.Nonempty := by
            obtain ⟨x, hx⟩ := S.2
            exact ⟨x, Set.mem_toFinset.2 hx⟩
          have hbi : (S.1 : Set {p // p ∈ ℱ.irreducibles}).toFinset.biUnion Subtype.val =
              ((S.1 : Set {p // p ∈ ℱ.irreducibles}).toFinset.image Subtype.val).biUnion id := by
            ext x; simp
          rw [hbi]
          exact ℱ.biUnion_mem (hne.image _) (fun q hq => by
            obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 hq
            exact ℱ.subset_of_mem_irreducibles hp)⟩
      invFun := fun s =>
        ⟨⟨{p : {p // p ∈ ℱ.irreducibles} | p.1 ⊆ s.1},
          fun _ _ hqp hps => Finset.Subset.trans hqp hps⟩,
         ⟨⟨ℱ.botElem, hbot_irr⟩, ℱ.botElem_subset s.2⟩⟩
      left_inv := fun ⟨S, hSne⟩ => by
        ext ⟨p, hp⟩
        change p ⊆ (S : Set {p // p ∈ ℱ.irreducibles}).toFinset.biUnion Subtype.val ↔ ⟨p, hp⟩ ∈ S
        constructor
        · intro hsub
          obtain ⟨a, ha, rfl⟩ := ℱ.mem_irreducibles_iff.1 hp
          obtain ⟨⟨q, hq⟩, hqS, haq⟩ := Finset.mem_biUnion.1 (hsub (ℱ.mem_minContaining a ha))
          have hle : (⟨ℱ.minContaining a ha, hp⟩ : {p // p ∈ ℱ.irreducibles}) ≤ ⟨q, hq⟩ :=
            ℱ.minContaining_subset ha (ℱ.subset_of_mem_irreducibles hq) haq
          exact S.lower hle (Set.mem_toFinset.1 hqS)
        · intro hpS
          exact Finset.subset_biUnion_of_mem Subtype.val (Set.mem_toFinset.2 hpS)
      right_inv := fun ⟨s, hs⟩ => by
        ext a
        simp only [Finset.mem_biUnion, Set.mem_toFinset, SetLike.mem_coe]
        constructor
        · rintro ⟨⟨p, hp⟩, hpS, hap⟩
          exact hpS hap
        · intro has
          have ha : (ℱ.containing a).Nonempty := ⟨s, ℱ.mem_containing.2 ⟨hs, has⟩⟩
          have hp : ℱ.minContaining a ha ∈ ℱ.irreducibles :=
            ℱ.mem_irreducibles_iff.2 ⟨a, ha, rfl⟩
          exact ⟨⟨ℱ.minContaining a ha, hp⟩, ℱ.minContaining_subset ha hs has,
            ℱ.mem_minContaining a ha⟩ }
    ?_ ?_
  · intro S₁ S₂ hle
    refine Finset.biUnion_subset_biUnion_of_subset_left _ fun p hp =>
      Set.mem_toFinset.2 (hle (Set.mem_toFinset.1 hp))
  · intro s₁ s₂ hle p hp
    exact Finset.Subset.trans hp hle

/-! ### Saturated Chains, Minimal Differences, and Theorems 9 & 10 (`main.tex:181-189`) -/

omit [DecidableEq β] in
private theorem exists_subset_minimal {C : Finset (Finset β)} (hC : C.Nonempty) :
    ∃ p ∈ C, ∀ q ∈ C, q ⊆ p → p ⊆ q := by
  obtain ⟨p, hpC, hpmin⟩ := Finset.exists_min_image C Finset.card hC
  refine ⟨p, hpC, fun q hqC hqp => ?_⟩
  have hle : p.card ≤ q.card := hpmin q hqC
  exact (Finset.eq_of_subset_of_card_le hqp hle).symm.subset

/-- `s` is an immediate predecessor of `t` in `ℱ` (`s ⋖_ℱ t`) if `s, t ∈ ℱ`, `s ⊂ t`, and no
element of `ℱ` lies strictly between `s` and `t`. -/
@[expose] def IsCover (s t : Finset β) : Prop :=
  s ∈ ℱ.sets ∧ t ∈ ℱ.sets ∧ s ⊂ t ∧ ∀ u ∈ ℱ.sets, s ⊂ u → u ⊂ t → False

/-- For a join-irreducible `p ∈ joinIrreducibles ℱ`, its unique maximal strict subset in `ℱ`. -/
def joinIrredPred (p : Finset β) : Finset β :=
  ℱ.botElem ∪ (ℱ.sets.filter fun s => s ⊂ p).biUnion id

/-- `joinIrredPred ℱ p` lies in `ℱ` and is strictly contained in `p`. -/
theorem joinIrredPred_spec {p : Finset β} (hp : p ∈ ℱ.joinIrreducibles) :
    ℱ.joinIrredPred p ∈ ℱ.sets ∧ ℱ.joinIrredPred p ⊂ p ∧
    ∀ s ∈ ℱ.sets, s ⊂ p → s ⊆ ℱ.joinIrredPred p := by
  have hpF : p ∈ ℱ.sets := ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hp).1
  have hmem : ℱ.joinIrredPred p ∈ ℱ.sets := by
    unfold joinIrredPred
    rcases (ℱ.sets.filter fun s => s ⊂ p).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.biUnion_empty, Finset.union_empty]
      exact ℱ.botElem_mem
    · exact ℱ.union_mem ℱ.botElem_mem (ℱ.biUnion_mem hne (Finset.filter_subset _ _))
  have hsub : ℱ.joinIrredPred p ⊆ p := by
    refine Finset.union_subset (ℱ.botElem_subset hpF) ?_
    refine Finset.biUnion_subset.2 fun s hs => (Finset.mem_filter.1 hs).2.subset
  have hssub : ℱ.joinIrredPred p ⊂ p := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩
    obtain ⟨a, ha, hnotbot, hp_eq⟩ := ℱ.mem_joinIrreducibles_iff_exists.1 hp
    have hap : a ∈ p := hp_eq ▸ ℱ.mem_minContaining a ha
    rw [← heq] at hap
    rcases Finset.mem_union.1 hap with hbot | hbi
    · exact hnotbot hbot
    · obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.1 hbi
      obtain ⟨hsF, hsp⟩ := Finset.mem_filter.1 hs
      have hps : p ⊆ s := hp_eq ▸ ℱ.minContaining_subset ha hsF has
      exact hsp.not_subset hps
  have hmax : ∀ s ∈ ℱ.sets, s ⊂ p → s ⊆ ℱ.joinIrredPred p := fun s hs hsp =>
    (Finset.subset_biUnion_of_mem id (Finset.mem_filter.2 ⟨hs, hsp⟩)).trans
      Finset.subset_union_right
  exact ⟨hmem, hssub, hmax⟩

/-- The canonical minimal difference `Δ(p) = p \ joinIrredPred ℱ p` associated to a
join-irreducible `p ∈ joinIrreducibles ℱ`. -/
def joinIrredDiff (p : Finset β) : Finset β :=
  p \ ℱ.joinIrredPred p

/-- `a ∈ joinIrredDiff ℱ p` iff `ℱ(a)` is nonempty and `F(a) = p`. -/
theorem mem_joinIrredDiff_iff {p : Finset β} (hp : p ∈ ℱ.joinIrreducibles) {a : β} :
    a ∈ ℱ.joinIrredDiff p ↔ ∃ ha : (ℱ.containing a).Nonempty, ℱ.minContaining a ha = p := by
  have hpF : p ∈ ℱ.sets := ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hp).1
  obtain ⟨hpredF, hpred_ssub, hpred_max⟩ := ℱ.joinIrredPred_spec hp
  constructor
  · intro ha_mem
    obtain ⟨hap, hanot⟩ := Finset.mem_sdiff.1 ha_mem
    have ha : (ℱ.containing a).Nonempty := ⟨p, ℱ.mem_containing.2 ⟨hpF, hap⟩⟩
    refine ⟨ha, Finset.Subset.antisymm (ℱ.minContaining_subset ha hpF hap) ?_⟩
    by_contra hnot
    have hssub : ℱ.minContaining a ha ⊂ p := Finset.ssubset_iff_subset_ne.2
      ⟨ℱ.minContaining_subset ha hpF hap, fun heq => hnot heq.symm.subset⟩
    exact hanot (hpred_max _ (ℱ.minContaining_mem a ha) hssub (ℱ.mem_minContaining a ha))
  · rintro ⟨ha, hmin⟩
    refine Finset.mem_sdiff.2 ⟨hmin ▸ ℱ.mem_minContaining a ha, fun hpred => ?_⟩
    have hle : p ⊆ ℱ.joinIrredPred p :=
      calc p = ℱ.minContaining a ha := hmin.symm
        _ ⊆ ℱ.joinIrredPred p := ℱ.minContaining_subset ha hpredF hpred
    exact hpred_ssub.not_subset hle

/-- Every `joinIrredDiff ℱ p` for `p ∈ joinIrreducibles ℱ` is nonempty. -/
theorem joinIrredDiff_nonempty {p : Finset β} (hp : p ∈ ℱ.joinIrreducibles) :
    (ℱ.joinIrredDiff p).Nonempty := by
  obtain ⟨a, ha, -, rfl⟩ := ℱ.mem_joinIrreducibles_iff_exists.1 hp
  exact ⟨a, (ℱ.mem_joinIrredDiff_iff hp).2 ⟨ha, rfl⟩⟩

/-- `joinIrredDiff` is injective on `joinIrreducibles ℱ`. -/
theorem joinIrredDiff_injective {p q : Finset β}
    (hp : p ∈ ℱ.joinIrreducibles) (hq : q ∈ ℱ.joinIrreducibles)
    (heq : ℱ.joinIrredDiff p = ℱ.joinIrredDiff q) : p = q := by
  obtain ⟨a, hap⟩ := ℱ.joinIrredDiff_nonempty hp
  have haq : a ∈ ℱ.joinIrredDiff q := heq ▸ hap
  obtain ⟨ha₁, h₁⟩ := (ℱ.mem_joinIrredDiff_iff hp).1 hap
  obtain ⟨ha₂, h₂⟩ := (ℱ.mem_joinIrredDiff_iff hq).1 haq
  exact h₁.symm.trans h₂

/-- Exact lower-set characterization of covering relations `s ⋖_ℱ t`: `s ⋖_ℱ t` holds iff
there is a unique `p ∈ joinIrreducibles ℱ` with `p ⊆ t` and `¬ (p ⊆ s)`. -/
theorem isCover_iff_exists_unique_joinIrred {s t : Finset β} (hs : s ∈ ℱ.sets) (ht : t ∈ ℱ.sets) :
    ℱ.IsCover s t ↔
      s ⊆ t ∧ ∃! p, p ∈ ℱ.joinIrreducibles ∧ p ⊆ t ∧ ¬ p ⊆ s := by
  constructor
  · rintro ⟨-, -, hst, hcov⟩
    refine ⟨hst.subset, ?_⟩
    have hdiff_ne : (t \ s).Nonempty := Finset.sdiff_nonempty.2 (fun h => hst.not_subset h)
    let C : Finset (Finset β) := ℱ.joinIrreducibles.filter fun p => p ⊆ t ∧ ¬ p ⊆ s
    have hCne : C.Nonempty := by
      obtain ⟨a, ha⟩ := hdiff_ne
      obtain ⟨hat, has⟩ := Finset.mem_sdiff.1 ha
      have hha : (ℱ.containing a).Nonempty := ⟨t, ℱ.mem_containing.2 ⟨ht, hat⟩⟩
      have hnotbot : a ∉ ℱ.botElem := fun hb => has (ℱ.botElem_subset hs hb)
      refine ⟨ℱ.minContaining a hha, Finset.mem_filter.2
        ⟨ℱ.mem_joinIrreducibles_iff_exists.2 ⟨a, hha, hnotbot, rfl⟩,
         ℱ.minContaining_subset hha ht hat,
         fun hps => has (hps (ℱ.mem_minContaining a hha))⟩⟩
    obtain ⟨p, hpC, hpmin⟩ := exists_subset_minimal hCne
    obtain ⟨hpJ, hpt, hnps⟩ := Finset.mem_filter.1 hpC
    refine ⟨p, ⟨hpJ, hpt, hnps⟩, ?_⟩
    intro q ⟨hqJ, hqt, hnqs⟩
    by_contra hqp
    have hpF : p ∈ ℱ.sets := ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hpJ).1
    have hsp_mem : s ∪ p ∈ ℱ.sets := ℱ.union_mem hs hpF
    have hsp_gt : s ⊂ s ∪ p := Finset.ssubset_iff_subset_ne.2
      ⟨Finset.subset_union_left, fun heq => hnps (heq ▸ Finset.subset_union_right)⟩
    have hsp_le : s ∪ p ⊆ t := Finset.union_subset hst.subset hpt
    have hsp_eq : s ∪ p = t := by
      by_contra hne
      exact hcov (s ∪ p) hsp_mem hsp_gt (Finset.ssubset_iff_subset_ne.2 ⟨hsp_le, hne⟩)
    have hq_sub_sp : q ⊆ s ∪ p := hsp_eq ▸ hqt
    rcases (ℱ.subset_union_iff_of_mem_joinIrreducibles hqJ hs hpF).1 hq_sub_sp
      with hqs | hqp_sub
    · exact hnqs hqs
    · have hqC : q ∈ C := Finset.mem_filter.2 ⟨hqJ, hqt, hnqs⟩
      exact hqp (Finset.Subset.antisymm hqp_sub (hpmin q hqC hqp_sub))
  · rintro ⟨hst, p, ⟨hpJ, hpt, hnps⟩, huniq⟩
    refine ⟨hs, ht, Finset.ssubset_iff_subset_ne.2 ⟨hst, fun heq => hnps (heq ▸ hpt)⟩, ?_⟩
    intro u hu hsu hut
    have h1 : ∃ q ∈ ℱ.joinIrreducibles, q ⊆ u ∧ ¬ q ⊆ s := by
      obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.2 (fun h => hsu.not_subset h)
      obtain ⟨hau, has⟩ := Finset.mem_sdiff.1 ha
      have hha : (ℱ.containing a).Nonempty := ⟨u, ℱ.mem_containing.2 ⟨hu, hau⟩⟩
      refine ⟨ℱ.minContaining a hha,
        ℱ.mem_joinIrreducibles_iff_exists.2 ⟨a, hha, fun hb => has (ℱ.botElem_subset hs hb), rfl⟩,
        ℱ.minContaining_subset hha hu hau,
        fun hsub => has (hsub (ℱ.mem_minContaining a hha))⟩
    have h2 : ∃ r ∈ ℱ.joinIrreducibles, r ⊆ t ∧ ¬ r ⊆ u := by
      obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.2 (fun h => hut.not_subset h)
      obtain ⟨hat, hau⟩ := Finset.mem_sdiff.1 ha
      have hha : (ℱ.containing a).Nonempty := ⟨t, ℱ.mem_containing.2 ⟨ht, hat⟩⟩
      refine ⟨ℱ.minContaining a hha,
        ℱ.mem_joinIrreducibles_iff_exists.2 ⟨a, hha, fun hb => hau (ℱ.botElem_subset hu hb), rfl⟩,
        ℱ.minContaining_subset hha ht hat,
        fun hsub => hau (hsub (ℱ.mem_minContaining a hha))⟩
    obtain ⟨q, hqJ, hqu, hnqs⟩ := h1
    obtain ⟨r, hrJ, hrt, hnru⟩ := h2
    have hqp : q = p := huniq q ⟨hqJ, hqu.trans hut.subset, hnqs⟩
    have hrp : r = p := huniq r ⟨hrJ, hrt, fun hrs => hnru (hrs.trans hsu.subset)⟩
    rw [hqp] at hqu
    rw [hrp] at hnru
    exact hnru hqu

/-- For a covering pair `s ⋖_ℱ t` with unique new join-irreducible `p`, the minimal difference
`t \ s` equals `joinIrredDiff ℱ p`. -/
theorem sdiff_eq_joinIrredDiff_of_isCover {s t p : Finset β}
    (hcov : ℱ.IsCover s t) (hpJ : p ∈ ℱ.joinIrreducibles) (hpt : p ⊆ t) (hnps : ¬ p ⊆ s) :
    t \ s = ℱ.joinIrredDiff p := by
  have hs := hcov.1
  have ht := hcov.2.1
  obtain ⟨hst, p₀, hp₀, huniq⟩ := (ℱ.isCover_iff_exists_unique_joinIrred hs ht).1 hcov
  have hpeq : p = p₀ := huniq p ⟨hpJ, hpt, hnps⟩
  subst hpeq
  ext a
  rw [Finset.mem_sdiff, ℱ.mem_joinIrredDiff_iff hpJ]
  constructor
  · rintro ⟨hat, has⟩
    have hha : (ℱ.containing a).Nonempty := ⟨t, ℱ.mem_containing.2 ⟨ht, hat⟩⟩
    have hqJ : ℱ.minContaining a hha ∈ ℱ.joinIrreducibles :=
      ℱ.mem_joinIrreducibles_iff_exists.2 ⟨a, hha, fun hb => has (ℱ.botElem_subset hs hb), rfl⟩
    exact ⟨hha, huniq _ ⟨hqJ, ℱ.minContaining_subset hha ht hat,
      fun hsub => has (hsub (ℱ.mem_minContaining a hha))⟩⟩
  · rintro ⟨hha, hmin⟩
    refine ⟨hpt (hmin ▸ ℱ.mem_minContaining a hha), fun has => ?_⟩
    exact hnps (hmin ▸ ℱ.minContaining_subset hha hs has)

/-- A saturated chain `l = [C₀, C₁, ..., C_q]` in `ℱ`: nonempty list whose consecutive elements
satisfy `IsCover ℱ`. -/
@[expose] def IsSaturatedChain (l : List (Finset β)) : Prop :=
  l ≠ [] ∧ (∀ s ∈ l, s ∈ ℱ.sets) ∧
    ∀ i : ℕ, ∀ hi : i + 1 < l.length, ℱ.IsCover l[i] l[i + 1]

/-- A maximal chain in `ℱ` is a saturated chain starting at `botElem ℱ` and ending at
`topElem ℱ`. -/
@[expose] def IsMaximalChain (l : List (Finset β)) : Prop :=
  ℱ.IsSaturatedChain l ∧ l.head? = some ℱ.botElem ∧ l.getLast? = some ℱ.topElem

/-- The list of consecutive minimal differences `[C₁ \ C₀, ..., C_q \ C_{q-1}]` along a chain
`l`. -/
def chainDiffList : List (Finset β) → List (Finset β)
  | [] => []
  | [_] => []
  | s :: t :: rest => (t \ s) :: chainDiffList (t :: rest)

/-- Length of `chainDiffList l` equals `l.length - 1`. -/
theorem length_chainDiffList (l : List (Finset β)) :
    (chainDiffList l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [chainDiffList, List.length_cons, ih]
      omega

/-- Indexing into `chainDiffList l`. -/
theorem getElem_chainDiffList (l : List (Finset β)) (k : ℕ) (hk : k < (chainDiffList l).length) :
    (chainDiffList l)[k] =
      l[k + 1]'(by have := length_chainDiffList l; omega) \
      l[k]'(by have := length_chainDiffList l; omega) := by
  induction l generalizing k with
  | nil => simp [chainDiffList] at hk
  | cons a rest ih =>
    cases rest with
    | nil => simp [chainDiffList] at hk
    | cons b rest' =>
      cases k with
      | zero => rfl
      | succ k =>
        exact ih k (by simpa [chainDiffList] using hk)

/-- The set of minimal differences occurring on a chain `l`. -/
def chainDiffSet (l : List (Finset β)) : Finset (Finset β) :=
  (chainDiffList l).toFinset

/-- The set `D(ℱ)` of all minimal differences of `ℱ` (differences `t \ s` of covering pairs
`s ⋖_ℱ t`). -/
def minimalDifferences : Finset (Finset β) :=
  ℱ.joinIrreducibles.image ℱ.joinIrredDiff

/-- Membership in `chainDiffList l`. -/
theorem mem_chainDiffList_iff {l : List (Finset β)} {D : Finset β} :
    D ∈ chainDiffList l ↔ ∃ i : ℕ, ∃ hi : i + 1 < l.length, l[i + 1] \ l[i] = D := by
  induction l with
  | nil => simp [chainDiffList]
  | cons s rest ih =>
    cases rest with
    | nil => simp [chainDiffList]
    | cons t rest' =>
      simp only [chainDiffList, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, heq⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩
      · rintro ⟨i, hi, heq⟩
        cases i with
        | zero => exact Or.inl heq.symm
        | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, heq⟩

/-- Every covering difference `t \ s` belongs to `minimalDifferences ℱ`, and conversely every
`D ∈ minimalDifferences ℱ` is `t \ s` for some covering pair `s ⋖_ℱ t`. -/
theorem mem_minimalDifferences_iff {D : Finset β} :
    D ∈ ℱ.minimalDifferences ↔ ∃ s t, ℱ.IsCover s t ∧ t \ s = D := by
  constructor
  · intro hD
    obtain ⟨p, hpJ, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨hpredF, hpred_ssub, hpred_max⟩ := ℱ.joinIrredPred_spec hpJ
    have hpF : p ∈ ℱ.sets := ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hpJ).1
    refine ⟨ℱ.joinIrredPred p, p, ⟨hpredF, hpF, hpred_ssub, fun u hu h1 h2 => ?_⟩, rfl⟩
    exact h1.not_subset (hpred_max u hu h2)
  · rintro ⟨s, t, hcov, rfl⟩
    have hs := hcov.1
    have ht := hcov.2.1
    obtain ⟨-, p, ⟨hpJ, hpt, hnps⟩, -⟩ := (ℱ.isCover_iff_exists_unique_joinIrred hs ht).1 hcov
    rw [ℱ.sdiff_eq_joinIrredDiff_of_isCover hcov hpJ hpt hnps]
    exact Finset.mem_image_of_mem _ hpJ

/-- Monotonicity along a saturated chain. -/
theorem saturatedChain_mono {l : List (Finset β)} (hl : ℱ.IsSaturatedChain l)
    {i j : ℕ} (hi : i ≤ j) (hj : j < l.length) : l[i] ⊆ l[j] := by
  induction j with
  | zero =>
    have : i = 0 := Nat.le_zero.1 hi
    subst this
    exact Finset.Subset.rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.1 hlt) (Nat.lt_of_succ_lt hj)).trans (hl.2.2 j hj).2.2.1.subset

/-- **Theorem 9** (Gusfield–Irving 1989; Section 4, `main.tex:183-185`):
if `F ⊆ F'` in `ℱ`, then every saturated chain from `F` to `F'` in `ℱ` contains the exact same
set of minimal differences (namely `{joinIrredDiff ℱ p | p ∈ I*(ℱ), p ⊆ F', ¬ (p ⊆ F)}`). -/
theorem chainDiffs_eq_of_saturatedChain {l : List (Finset β)} {F F' : Finset β}
    (hl : ℱ.IsSaturatedChain l) (hhead : l.head? = some F) (hlast : l.getLast? = some F') :
    chainDiffSet l =
      (ℱ.joinIrreducibles.filter fun p => p ⊆ F' ∧ ¬ p ⊆ F).image ℱ.joinIrredDiff := by
  have hlen : 0 < l.length := List.length_pos_iff.2 hl.1
  have h0 : l[0] = F := by
    rw [List.head?_eq_getElem?] at hhead
    simp only [List.getElem?_eq_getElem hlen, Option.some.injEq] at hhead
    exact hhead
  have hlast_eq : l[l.length - 1] = F' := by
    rw [List.getLast?_eq_getElem?] at hlast
    have hlt : l.length - 1 < l.length := Nat.sub_lt hlen Nat.one_pos
    simp only [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlast
    exact hlast
  ext D
  simp only [chainDiffSet, List.mem_toFinset, mem_chainDiffList_iff, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hcov := hl.2.2 i hi
    have hs := hcov.1
    have ht := hcov.2.1
    obtain ⟨-, p, ⟨hpJ, hpt, hnps⟩, -⟩ := (ℱ.isCover_iff_exists_unique_joinIrred hs ht).1 hcov
    refine ⟨p, ⟨hpJ, ?_, ?_⟩, (ℱ.sdiff_eq_joinIrredDiff_of_isCover hcov hpJ hpt hnps).symm⟩
    · exact hpt.trans (hlast_eq ▸ ℱ.saturatedChain_mono hl (by omega) (by omega))
    · intro hpF
      exact hnps (hpF.trans (h0 ▸ ℱ.saturatedChain_mono hl (Nat.zero_le i) (by omega)))
  · rintro ⟨p, ⟨hpJ, hpF', hnpF⟩, rfl⟩
    let S : Finset (Fin l.length) := Finset.univ.filter fun j => p ⊆ l[j.1]
    have hSne : S.Nonempty := ⟨⟨l.length - 1, Nat.sub_lt hlen Nat.one_pos⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast_eq.symm ▸ hpF'⟩⟩
    let k := S.min' hSne
    have hk_sub : p ⊆ l[k.1] := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
    have hk_pos : 0 < k.1 := by
      by_contra h0k
      have hk0 : k.1 = 0 := by omega
      exact hnpF (by simpa [hk0, h0] using hk_sub)
    let i := k.1 - 1
    have hi : i + 1 < l.length := by omega
    have hi1_eq : i + 1 = k.1 := by omega
    have hnp_i : ¬ p ⊆ l[i] := fun hpi => by
      have hi_mem : (⟨i, by omega⟩ : Fin l.length) ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hpi⟩
      have hle : k ≤ ⟨i, by omega⟩ := Finset.min'_le S _ hi_mem
      have : k.1 ≤ i := hle
      omega
    have hcov := hl.2.2 i hi
    refine ⟨i, hi, ℱ.sdiff_eq_joinIrredDiff_of_isCover hcov hpJ
      (by simpa [hi1_eq] using hk_sub) hnp_i⟩

/-- Corollary (Theorem 9 comparison form): any two saturated chains between `F` and `F'` have the
exact same set of minimal differences. -/
theorem chainDiffSet_eq_of_saturatedChains {l₁ l₂ : List (Finset β)} {F F' : Finset β}
    (h₁ : ℱ.IsSaturatedChain l₁) (hh₁ : l₁.head? = some F) (hl₁ : l₁.getLast? = some F')
    (h₂ : ℱ.IsSaturatedChain l₂) (hh₂ : l₂.head? = some F) (hl₂ : l₂.getLast? = some F') :
    chainDiffSet l₁ = chainDiffSet l₂ :=
  (ℱ.chainDiffs_eq_of_saturatedChain h₁ hh₁ hl₁).trans
    (ℱ.chainDiffs_eq_of_saturatedChain h₂ hh₂ hl₂).symm

/-- Every pair `F ⊆ F'` in `ℱ` is connected by a saturated chain in `ℱ`. -/
theorem exists_saturatedChain {F F' : Finset β} (hF : F ∈ ℱ.sets) (hF' : F' ∈ ℱ.sets)
    (hsub : F ⊆ F') :
    ∃ l, ℱ.IsSaturatedChain l ∧ l.head? = some F ∧ l.getLast? = some F' := by
  let gap (s t : Finset β) : Finset (Finset β) :=
    ℱ.joinIrreducibles.filter fun p => p ⊆ t ∧ ¬ p ⊆ s
  suffices ∀ n (s : Finset β), s ∈ ℱ.sets → s ⊆ F' → (gap s F').card = n →
      ∃ l, ℱ.IsSaturatedChain l ∧ l.head? = some s ∧ l.getLast? = some F' by
    exact this (gap F F').card F hF hsub rfl
  intro n
  induction n with
  | zero =>
    intro s hs hsF' hcard
    have heq : s = F' := by
      refine Finset.Subset.antisymm hsF' fun a haF' => ?_
      by_contra has
      have hha : (ℱ.containing a).Nonempty := ⟨F', ℱ.mem_containing.2 ⟨hF', haF'⟩⟩
      have hpJ : ℱ.minContaining a hha ∈ ℱ.joinIrreducibles :=
        ℱ.mem_joinIrreducibles_iff_exists.2 ⟨a, hha, fun hb => has (ℱ.botElem_subset hs hb), rfl⟩
      have hmem : ℱ.minContaining a hha ∈ gap s F' :=
        Finset.mem_filter.2 ⟨hpJ, ℱ.minContaining_subset hha hF' haF',
          fun hps => has (hps (ℱ.mem_minContaining a hha))⟩
      have : 0 < (gap s F').card := Finset.card_pos.2 ⟨_, hmem⟩
      omega
    subst heq
    refine ⟨[s], ⟨by simp, fun x hx => ?_, fun i hi => by simp at hi⟩, rfl, rfl⟩
    rw [List.mem_singleton.1 hx]
    exact hs
  | succ n ih =>
    intro s hs hsF' hcard
    have hne : (gap s F').Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hpG, hpmin⟩ := exists_subset_minimal hne
    obtain ⟨hpJ, hpF', hnps⟩ := Finset.mem_filter.1 hpG
    have hpF : p ∈ ℱ.sets := ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hpJ).1
    let s₁ := s ∪ p
    have hs₁ : s₁ ∈ ℱ.sets := ℱ.union_mem hs hpF
    have hs₁F' : s₁ ⊆ F' := Finset.union_subset hsF' hpF'
    have hcov : ℱ.IsCover s s₁ := by
      refine (ℱ.isCover_iff_exists_unique_joinIrred hs hs₁).2
        ⟨Finset.subset_union_left, p, ⟨hpJ, Finset.subset_union_right, hnps⟩, ?_⟩
      intro q ⟨hqJ, hqs₁, hnqs⟩
      rcases (ℱ.subset_union_iff_of_mem_joinIrreducibles hqJ hs hpF).1 hqs₁ with hqs | hqp
      · exact False.elim (hnqs hqs)
      · have hqG : q ∈ gap s F' := Finset.mem_filter.2 ⟨hqJ, hqp.trans hpF', hnqs⟩
        exact Finset.Subset.antisymm hqp (hpmin q hqG hqp)
    have hgap_eq : gap s₁ F' = (gap s F').erase p := by
      ext q
      simp only [gap, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hqJ, hqF', hnqs₁⟩
        refine ⟨fun hqp => hnqs₁ (hqp ▸ Finset.subset_union_right), hqJ, hqF',
          fun hqs => hnqs₁ (hqs.trans Finset.subset_union_left)⟩
      · rintro ⟨hne_qp, hqJ, hqF', hnqs⟩
        refine ⟨hqJ, hqF', fun hqs₁ => ?_⟩
        rcases (ℱ.subset_union_iff_of_mem_joinIrreducibles hqJ hs hpF).1 hqs₁ with hqs | hqp
        · exact hnqs hqs
        · have hqG : q ∈ gap s F' := Finset.mem_filter.2 ⟨hqJ, hqF', hnqs⟩
          exact hne_qp (Finset.Subset.antisymm hqp (hpmin q hqG hqp))
    have hcard₁ : (gap s₁ F').card = n := by
      rw [hgap_eq, Finset.card_erase_of_mem hpG, hcard]
      omega
    obtain ⟨l, hl_sat, hl_head, hl_last⟩ := ih s₁ hs₁ hs₁F' hcard₁
    have hl_ne : l ≠ [] := hl_sat.1
    have hl0 : l[0]'(List.length_pos_iff.2 hl_ne) = s₁ := by
      rw [List.head?_eq_getElem?] at hl_head
      have hpos : 0 < l.length := List.length_pos_iff.2 hl_ne
      simp only [List.getElem?_eq_getElem hpos, Option.some.injEq] at hl_head
      exact hl_head
    refine ⟨s :: l, ?_, rfl, ?_⟩
    · refine ⟨by simp, fun x hx => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact hs
        · exact hl_sat.2.1 x hx'
      · cases i with
        | zero => simpa [hl0] using hcov
        | succ i => exact hl_sat.2.2 i (Nat.lt_of_succ_lt_succ hi)
    · rw [List.getLast?_cons_of_ne_nil hl_ne]
      exact hl_last

/-- Every saturated chain has duplicate-free `chainDiffList`. -/
theorem chainDiffList_nodup_of_saturatedChain {l : List (Finset β)}
    (hl : ℱ.IsSaturatedChain l) : (chainDiffList l).Nodup := by
  have hlen_diff := length_chainDiffList l
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have heq : l[i.1 + 1]'(by omega) \ l[i.1]'(by omega) =
      l[j.1 + 1]'(by omega) \ l[j.1]'(by omega) := by
    rw [← getElem_chainDiffList l i.1 i.2, ← getElem_chainDiffList l j.1 j.2]
    exact hij
  by_contra hne
  have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this hij.symm heq.symm (Ne.symm hne) (Ne.symm hne_val) (by omega)
  have hsub_ij : l[i.1 + 1]'(by omega) ⊆ l[j.1]'(by omega) :=
    ℱ.saturatedChain_mono hl (by omega) (by omega)
  have hcov_i := hl.2.2 i.1 (by omega)
  obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.2 (fun h => hcov_i.2.2.1.not_subset h)
  have ha' : a ∈ l[j.1 + 1]'(by omega) \ l[j.1]'(by omega) := heq ▸ ha
  exact (Finset.mem_sdiff.1 ha').2 (hsub_ij (Finset.mem_sdiff.1 ha).1)

/-- Strict precedence `D₁ ≺ D₂` on minimal differences `D(ℱ)` (Section 4, `main.tex:188`):
`D₁` and `D₂` belong to `D(ℱ)` and `D₁` appears strictly before `D₂` on every maximal chain in
`ℱ`. -/
@[expose] def DiffPrec (D₁ D₂ : Finset β) : Prop :=
  D₁ ∈ ℱ.minimalDifferences ∧ D₂ ∈ ℱ.minimalDifferences ∧
    ∀ l, ℱ.IsMaximalChain l →
      (chainDiffList l).idxOf D₁ < (chainDiffList l).idxOf D₂

/-- Characterization of `DiffPrec`: for `p₁, p₂ ∈ joinIrreducibles ℱ`,
`DiffPrec ℱ (joinIrredDiff ℱ p₁) (joinIrredDiff ℱ p₂) ↔ p₁ ⊂ p₂`. -/
theorem diffPrec_joinIrredDiff_iff {p₁ p₂ : Finset β}
    (hp₁ : p₁ ∈ ℱ.joinIrreducibles) (hp₂ : p₂ ∈ ℱ.joinIrreducibles) :
    ℱ.DiffPrec (ℱ.joinIrredDiff p₁) (ℱ.joinIrredDiff p₂) ↔ p₁ ⊂ p₂ := by
  have hD₁ : ℱ.joinIrredDiff p₁ ∈ ℱ.minimalDifferences := Finset.mem_image_of_mem _ hp₁
  have hD₂ : ℱ.joinIrredDiff p₂ ∈ ℱ.minimalDifferences := Finset.mem_image_of_mem _ hp₂
  have hp₂F : p₂ ∈ ℱ.sets := ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hp₂).1
  have hdiff_at : ∀ {l : List (Finset β)}, ℱ.IsMaximalChain l →
      ∀ {p : Finset β}, p ∈ ℱ.joinIrreducibles →
      ∃ i : ℕ, ∃ hi : i + 1 < l.length,
        l[i + 1] \ l[i] = ℱ.joinIrredDiff p ∧ p ⊆ l[i + 1] ∧ ¬ p ⊆ l[i] ∧
        (chainDiffList l).idxOf (ℱ.joinIrredDiff p) = i := by
    intro l hl p hpJ
    have hset := ℱ.chainDiffs_eq_of_saturatedChain hl.1 hl.2.1 hl.2.2
    have hmem_set : ℱ.joinIrredDiff p ∈ chainDiffSet l := by
      rw [hset]
      refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpJ,
        ℱ.subset_topElem (ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hpJ).1),
        fun hbot => (ℱ.mem_joinIrreducibles_iff.1 hpJ).2
          (Finset.Subset.antisymm hbot
            (ℱ.botElem_subset
              (ℱ.subset_of_mem_irreducibles (ℱ.mem_joinIrreducibles_iff.1 hpJ).1)))⟩,
        rfl⟩
    have hmem_list : ℱ.joinIrredDiff p ∈ chainDiffList l := List.mem_toFinset.1 hmem_set
    have hlen_diff := length_chainDiffList l
    let idx := (chainDiffList l).idxOf (ℱ.joinIrredDiff p)
    have hidx_lt : idx < (chainDiffList l).length := List.idxOf_lt_length_iff.2 hmem_list
    have hidx_eq : (chainDiffList l)[idx] = ℱ.joinIrredDiff p := List.getElem_idxOf hidx_lt
    have hi : idx + 1 < l.length := by omega
    have hsdiff : l[idx + 1] \ l[idx] = ℱ.joinIrredDiff p := by
      rw [← getElem_chainDiffList l idx hidx_lt, hidx_eq]
    have hcov := hl.1.2.2 idx hi
    obtain ⟨-, q, ⟨hqJ, hqt, hnqs⟩, -⟩ :=
      (ℱ.isCover_iff_exists_unique_joinIrred hcov.1 hcov.2.1).1 hcov
    have hqp : q = p := ℱ.joinIrredDiff_injective hqJ hpJ
      ((ℱ.sdiff_eq_joinIrredDiff_of_isCover hcov hqJ hqt hnqs).symm.trans hsdiff)
    subst hqp
    exact ⟨idx, hi, hsdiff, hqt, hnqs, rfl⟩
  constructor
  · rintro ⟨-, -, hall⟩
    by_contra hnot
    obtain ⟨l₁, hl₁_sat, hl₁_head, hl₁_last⟩ :=
      ℱ.exists_saturatedChain ℱ.botElem_mem hp₂F (ℱ.botElem_subset hp₂F)
    obtain ⟨l₂, hl₂_sat, hl₂_head, hl₂_last⟩ :=
      ℱ.exists_saturatedChain hp₂F ℱ.topElem_mem (ℱ.subset_topElem hp₂F)
    have hl₁_ne : l₁ ≠ [] := hl₁_sat.1
    have hl₂_ne : l₂ ≠ [] := hl₂_sat.1
    let l := l₁ ++ l₂.tail
    have hl_max : ℱ.IsMaximalChain l := by
      have hl₂_len : l₂.tail.length + 1 = l₂.length := by
        cases l₂ with
        | nil => exact False.elim (hl₂_ne rfl)
        | cons _ _ => simp
      have hl₂_zero : l₂[0]'(List.length_pos_iff.2 hl₂_ne) = p₂ := by
        rw [List.head?_eq_getElem?] at hl₂_head
        have hpos₂ : 0 < l₂.length := List.length_pos_iff.2 hl₂_ne
        simp only [List.getElem?_eq_getElem hpos₂, Option.some.injEq] at hl₂_head
        exact hl₂_head
      have hl₁_last_eq :
          l₁[l₁.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hl₁_ne) Nat.one_pos) = p₂ := by
        rw [List.getLast?_eq_getElem?] at hl₁_last
        have hlt₁ : l₁.length - 1 < l₁.length :=
          Nat.sub_lt (List.length_pos_iff.2 hl₁_ne) Nat.one_pos
        simp only [List.getElem?_eq_getElem hlt₁, Option.some.injEq] at hl₁_last
        exact hl₁_last
      refine ⟨⟨by simp [l, hl₁_ne], fun x hx => ?_, fun i hi => ?_⟩, ?_, ?_⟩
      · rcases List.mem_append.1 hx with h1 | h2
        · exact hl₁_sat.2.1 x h1
        · exact hl₂_sat.2.1 x (List.mem_of_mem_tail h2)
      · by_cases hi1 : i + 1 < l₁.length
        · have h1 : l[i] = l₁[i] := List.getElem_append_left (by omega)
          have h2 : l[i + 1] = l₁[i + 1] := List.getElem_append_left hi1
          rw [h1, h2]
          exact hl₁_sat.2.2 i hi1
        · by_cases hi_eq : i + 1 = l₁.length
          · have hlt_t : 0 < l₂.tail.length := by
              simp only [l, List.length_append] at hi; omega
            have h1 : l[i] = l₂[0]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
              have : i = l₁.length - 1 := by omega
              subst this
              exact hl₁_last_eq.trans hl₂_zero.symm
            have h2 : l[i + 1] = l₂[1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              have hsub0 : i + 1 - l₁.length = 0 := by omega
              simp only [hsub0, List.getElem_tail]
            rw [h1, h2]
            exact hl₂_sat.2.2 0 (by omega)
          · have hj : i - l₁.length + 1 < l₂.tail.length := by
              simp only [l, List.length_append] at hi; omega
            have h1 : l[i] = l₂[i - l₁.length + 1]'(by omega) := by
              rw [List.getElem_append_right (by omega), List.getElem_tail]
            have h2 : l[i + 1] = l₂[i - l₁.length + 2]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              have hidx : i + 1 - l₁.length = i - l₁.length + 1 := by omega
              simp only [hidx, List.getElem_tail]
            rw [h1, h2]
            exact hl₂_sat.2.2 (i - l₁.length + 1) (by omega)
      · rw [List.head?_append_of_ne_nil _ hl₁_ne]
        exact hl₁_head
      · cases htail : l₂.tail with
        | nil =>
          have hl2_s : l₂ = [p₂] := by
            cases l₂ with
            | nil => exact False.elim (hl₂_ne rfl)
            | cons x xs =>
              simp only [List.tail_cons] at htail
              subst htail
              simp only [List.head?_cons, Option.some.injEq] at hl₂_head
              subst hl₂_head
              rfl
          have hp₂_top : p₂ = ℱ.topElem := by
            rw [hl2_s] at hl₂_last
            exact Option.some.inj hl₂_last
          simpa [l, htail, hp₂_top] using hl₁_last
        | cons y ys =>
          have hne_t : l₂.tail ≠ [] := by simp [htail]
          rw [List.getLast?_append_of_ne_nil _ hne_t]
          have hl₂_cons : l₂ = p₂ :: y :: ys := by
            cases l₂ with
            | nil => exact False.elim (hl₂_ne rfl)
            | cons x xs =>
              simp only [List.tail_cons] at htail
              subst htail
              simp only [List.head?_cons, Option.some.injEq] at hl₂_head
              subst hl₂_head
              rfl
          rw [hl₂_cons] at hl₂_last
          simpa [htail] using hl₂_last
    have hlt_idx := hall l hl_max
    obtain ⟨i₁, hi₁, -, hp₁_sub, hnp₁_sub, hidx₁⟩ := hdiff_at hl_max hp₁
    obtain ⟨i₂, hi₂, -, hp₂_sub, hnp₂_sub, hidx₂⟩ := hdiff_at hl_max hp₂
    have hi₁_lt_i₂ : i₁ < i₂ := by omega
    have hl_mid : l[l₁.length - 1]'(by
        have := List.length_pos_iff.2 hl₁_ne
        simp only [l, List.length_append]
        omega) = p₂ := by
      rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_iff.2 hl₁_ne) Nat.one_pos)]
      rw [List.getLast?_eq_getElem?] at hl₁_last
      have hlt₁ := Nat.sub_lt (List.length_pos_iff.2 hl₁_ne) Nat.one_pos
      simp only [List.getElem?_eq_getElem hlt₁, Option.some.injEq] at hl₁_last
      exact hl₁_last
    have hi₂_le : i₂ < l₁.length - 1 := by
      by_contra hge
      push Not at hge
      have hsub := ℱ.saturatedChain_mono hl_max.1 hge (by omega)
      rw [hl_mid] at hsub
      exact hnp₂_sub hsub
    have hp₁_le_p₂ : p₁ ⊆ p₂ :=
      hp₁_sub.trans (hl_mid ▸ ℱ.saturatedChain_mono hl_max.1 (by omega) (by
        have := List.length_pos_iff.2 hl₁_ne; simp only [l, List.length_append]; omega))
    have hp₁_ne_p₂ : p₁ ≠ p₂ := fun heq => by
      subst heq
      omega
    exact hnot (Finset.ssubset_iff_subset_ne.2 ⟨hp₁_le_p₂, hp₁_ne_p₂⟩)
  · intro hssub
    refine ⟨hD₁, hD₂, fun l hl => ?_⟩
    obtain ⟨i₁, hi₁, -, hp₁_sub, hnp₁_sub, hidx₁⟩ := hdiff_at hl hp₁
    obtain ⟨i₂, hi₂, -, hp₂_sub, hnp₂_sub, hidx₂⟩ := hdiff_at hl hp₂
    rw [hidx₁, hidx₂]
    by_contra hge
    push Not at hge
    by_cases heq : i₁ = i₂
    · subst heq
      have hcov := hl.1.2.2 i₁ hi₁
      obtain ⟨-, p₀, -, huniq⟩ :=
        (ℱ.isCover_iff_exists_unique_joinIrred hcov.1 hcov.2.1).1 hcov
      have h1 := huniq p₁ ⟨hp₁, hp₁_sub, hnp₁_sub⟩
      have h2 := huniq p₂ ⟨hp₂, hp₂_sub, hnp₂_sub⟩
      exact hssub.ne (h1.trans h2.symm)
    · have hlt : i₂ + 1 ≤ i₁ := by omega
      have hsub := ℱ.saturatedChain_mono hl.1 hlt (by omega)
      exact hnp₁_sub (hssub.subset.trans (hp₂_sub.trans hsub))

/-- A minimal difference of `ℱ`, packaged as a dedicated structure so its canonical partial order
is the chain-precedence order `DiffPrec` (avoiding any diamond with `Finset.subset`). -/
@[ext]
structure MinimalDiff (ℱ : RingOfSets β) where
  /-- Underlying subset `D ⊆ β`. -/
  val : Finset β
  /-- Membership proof `D ∈ D(ℱ)`. -/
  mem : val ∈ ℱ.minimalDifferences

/-- Partial order `(D(ℱ), ⪯)` given by `D₁ ≤ D₂ ↔ D₁ = D₂ ∨ DiffPrec ℱ D₁ D₂`. -/
instance instPartialOrderMinimalDiff : PartialOrder (MinimalDiff ℱ) where
  le D₁ D₂ := D₁.val = D₂.val ∨ ℱ.DiffPrec D₁.val D₂.val
  lt D₁ D₂ := ℱ.DiffPrec D₁.val D₂.val
  le_refl _ := Or.inl rfl
  le_trans D₁ D₂ D₃ h₁₂ h₂₃ := by
    rcases h₁₂ with h1 | h1
    · rcases h₂₃ with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1 ▸ h2)
    · rcases h₂₃ with h2 | h2
      · exact Or.inr (h2 ▸ h1)
      · exact Or.inr ⟨h1.1, h2.2.1, fun l hl => lt_trans (h1.2.2 l hl) (h2.2.2 l hl)⟩
  le_antisymm D₁ D₂ h₁₂ h₂₁ := by
    rcases h₁₂ with h1 | h1
    · exact MinimalDiff.ext h1
    · rcases h₂₁ with h2 | h2
      · exact MinimalDiff.ext h2.symm
      · obtain ⟨l, hl_sat, hl_head, hl_last⟩ :=
          ℱ.exists_saturatedChain ℱ.botElem_mem ℱ.topElem_mem (ℱ.botElem_subset ℱ.topElem_mem)
        exact False.elim (lt_asymm (h1.2.2 l ⟨hl_sat, hl_head, hl_last⟩)
          (h2.2.2 l ⟨hl_sat, hl_head, hl_last⟩))
  lt_iff_le_not_ge D₁ D₂ := by
    obtain ⟨l, hl_sat, hl_head, hl_last⟩ :=
      ℱ.exists_saturatedChain ℱ.botElem_mem ℱ.topElem_mem (ℱ.botElem_subset ℱ.topElem_mem)
    have hl : ℱ.IsMaximalChain l := ⟨hl_sat, hl_head, hl_last⟩
    constructor
    · intro hlt
      refine ⟨Or.inr hlt, ?_⟩
      rintro (heq | hgt)
      · exact Nat.lt_irrefl _ (heq ▸ hlt.2.2 l hl)
      · exact lt_asymm (hlt.2.2 l hl) (hgt.2.2 l hl)
    · rintro ⟨heq | hlt, hnot⟩
      · exact False.elim (hnot (Or.inl heq.symm))
      · exact hlt

/-- Order isomorphism between `(I*(ℱ), ⊆)` and `(D(ℱ), ⪯)`. -/
noncomputable def orderIsoJoinIrreduciblesMinimalDiff :
    {p : Finset β // p ∈ ℱ.joinIrreducibles} ≃o MinimalDiff ℱ := by
  refine RelIso.ofSurjective
    { toFun := fun p => ⟨ℱ.joinIrredDiff p.1, Finset.mem_image_of_mem _ p.2⟩
      inj' := fun p₁ p₂ h =>
        Subtype.ext (ℱ.joinIrredDiff_injective p₁.2 p₂.2 (congrArg MinimalDiff.val h))
      map_rel_iff' := by
        intro p₁ p₂
        change (ℱ.joinIrredDiff p₁.1 = ℱ.joinIrredDiff p₂.1 ∨
          ℱ.DiffPrec (ℱ.joinIrredDiff p₁.1) (ℱ.joinIrredDiff p₂.1)) ↔ p₁.1 ⊆ p₂.1
        rw [ℱ.diffPrec_joinIrredDiff_iff p₁.2 p₂.2]
        constructor
        · rintro (heq | hssub)
          · exact (ℱ.joinIrredDiff_injective p₁.2 p₂.2 heq).subset
          · exact hssub.subset
        · intro hsub
          by_cases heq : p₁.1 = p₂.1
          · exact Or.inl (congrArg _ heq)
          · exact Or.inr (Finset.ssubset_iff_subset_ne.2 ⟨hsub, heq⟩) } ?_
  intro ⟨D, hD⟩
  obtain ⟨p, hpJ, rfl⟩ := Finset.mem_image.1 hD
  exact ⟨⟨p, hpJ⟩, rfl⟩

/-- **Theorem 10** (Gusfield–Irving 1989; Section 4, `main.tex:187-189`):
there is an order-preserving one-to-one correspondence between the elements of `ℱ` and the closed
subsets (lower sets) of `(D(ℱ), ≺)`. -/
noncomputable def orderIsoLowerSetMinimalDifferences :
    LowerSet (MinimalDiff ℱ) ≃o {s : Finset β // s ∈ ℱ.sets} :=
  (lowerSetCongr ℱ.orderIsoJoinIrreduciblesMinimalDiff.symm).trans
    ℱ.orderIsoLowerSetJoinIrreducibles

end RingOfSets

end Papers.arxiv_2105_09602
