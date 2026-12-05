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

public import PaperLib.Combinatorics.Matroid.Rank
public import Papers.arxiv_2103_14358.Basic

/-!
# Bilateral Exchange Triviality and Matroid Characterization

This module formalizes the concluding remarks of Frankl, Pach, and Pálvölgyi, *Exchange properties
of finite set-systems* (`arXiv:2103.14358v3`), under standard Lean axioms inside
`namespace Papers.arxiv_2103_14358`, covering the triviality of atomic set-systems with
bilateral disjoint exchange, the strict augmentation witness (`b ∈ B \ A` vs `b ∈ B` when
`#A < #B` and `A, B` may overlap), the sharp common-generalization exchange characterization of
matroids without disjoint generators (together with its geometric flat reformulations and loopless
specialization), positive-rank sharpness witnesses, and the uniform matroid benchmark witnesses
$U_{2,3}$ and $U_{2,4}$.

## Main declarations (in `Papers.arxiv_2103_14358`)

1. **Bilateral exchange triviality**:
   - `mem_of_isAtomicFamily_of_hasBilateralExchange`,
     `eq_univ_of_isAtomicFamily_of_hasBilateralExchange`,
     `card_eq_two_pow_of_isAtomicFamily_of_hasBilateralExchange`,
     `isAtomicFamily_and_hasBilateralExchange_iff_eq_univ`.
2. **Matroid-size exchange (`HasMatroidSizeExchange`)**:
   - `HasMatroidSizeExchange`, `hasMatroidSizeExchange_def`, `hasMatroidSizeExchange_iff`,
     `HasMatroidSizeExchange.augment`, `HasMatroidSizeExchange.disjoint_eq_card`,
     `HasMatroidSizeExchange.hasSizeExchange`, `HasMatroidSizeExchange.hasDirectedExchange`,
     `HasMatroidSizeExchange.hasWeakExchange`, `hasMatroidSizeExchange_univ`,
     `hasMatroidSizeExchange_powerset_univ`, `HasMatroidSizeExchange.pullbackEmb`,
     `hasMatroidSizeExchange_pullbackEmb_equiv_iff`.
3. **Strict augmentation witness (`b ∈ B \ A` vs `b ∈ B` when `#A < #B`)**:
   - `HasUnstrictMatroidExchange`, `hasUnstrictMatroidExchange_def`,
     `hasUnstrictMatroidExchange_iff`, `HasMatroidSizeExchange.hasUnstrictMatroidExchange`,
     `fin5NonMatroidFamily`, `fin5NonMatroidFamily_def`, `mem_fin5NonMatroidFamily_iff`,
     `isAtomicFamily_fin5NonMatroidFamily`, `isLowerSet_fin5NonMatroidFamily`,
     `hasUnstrictMatroidExchange_fin5NonMatroidFamily`,
     `not_exists_matroid_indep_iff_fin5NonMatroidFamily`,
     `not_forall_atomic_isLowerSet_hasUnstrictMatroidExchange_iff_matroid`.
4. **Matroids without disjoint generators and geometric flat reformulation**:
   - `HasNoDisjointGenerators`, `hasNoDisjointGenerators_def`, `hasNoDisjointGenerators_iff`,
     `hasNoDisjointGenerators_iff_forall_isFlat`, `hasNoDisjointGenerators_iff_not_exists_isFlat`,
     `hasNoDisjointGenerators_iff_of_loopless`, `hasNoDisjointGenerators_iff_of_univ_of_loopless`,
     `hasNoDisjointGenerators_iff_forall_isFlat_of_loopless`.
5. **Independent-set finset bridge and sharp matroid characterization**:
   - `indepFinset`, `indepFinset_def`, `mem_indepFinset_iff`, `empty_mem_indepFinset`,
     `indepFinset_nonempty`, `isLowerSet_indepFinset`, `setSystemRank_indepFinset`,
     `isAtomicFamily_indepFinset_iff`, `hasMatroidSizeExchange_indepFinset_iff`,
     `nonempty_isLowerSet_hasMatroidSizeExchange_iff`,
     `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff`,
     `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff_isFlat`.
6. **Positive-rank sharpness witnesses and uniform matroid benchmarks ($U_{2,3}$ vs $U_{2,4}$)**:
   - `singleton_empty_loopyOn_fin2_witness`,
     `not_exists_univ_indep_singleton_empty_no_disjoint_rk_eq`, `unif_loopless`,
     `hasNoDisjointGenerators_unif_two_three`, `isAtomicFamily_indepFinset_unif_two_three`,
     `hasMatroidSizeExchange_indepFinset_unif_two_three`,
     `setSystemRank_indepFinset_unif_two_three`, `card_indepFinset_unif_two_three`,
     `not_hasBilateralExchange_indepFinset_unif_two_three`, `unif_two_three_benchmark`,
     `loopless_unif_two_four`, `unif_two_four_disjoint_rk_eq`,
     `not_hasNoDisjointGenerators_unif_two_four`,
     `not_hasMatroidSizeExchange_indepFinset_unif_two_four`, `unif_two_four_benchmark`.

## Source correspondence

From `main.tex` (`arXiv:2103.14358v3`):

* Section 5 (line 499): `mem_of_isAtomicFamily_of_hasBilateralExchange`,
  `eq_univ_of_isAtomicFamily_of_hasBilateralExchange`,
  `card_eq_two_pow_of_isAtomicFamily_of_hasBilateralExchange`,
  `isAtomicFamily_and_hasBilateralExchange_iff_eq_univ`.
* Section 5 (lines 505–508): `HasMatroidSizeExchange`, `HasNoDisjointGenerators`,
  `hasNoDisjointGenerators_iff_not_exists_isFlat`, `nonempty_isLowerSet_hasMatroidSizeExchange_iff`,
  `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff`,
  `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff_isFlat`.

## Formalization notes

* **Strict augmentation witness (`b ∈ B \ A` vs `b ∈ B` when `#A < #B`, `main.tex` line 506)**:
  In `main.tex` (Section 5, line 506), the common generalization asks that for `A, B ∈ ℱ` with
  either `|A| = |B|` and `A ∩ B = ∅` (with `A, B` nonempty) or `|A| < |B|`, there exist `b ∈ B`
  with `A ∪ {b} ∈ ℱ`, leaving the strict requirement `b ∉ A` implicit when `A` and `B` may
  overlap. Taken literally with `b ∈ B` (`HasUnstrictMatroidExchange`), `fin5NonMatroidFamily` on
  `Fin 5` (all subsets of size at most `3` together with `{0, 1, 3, 4}`) is atomic, downward
  closed, and satisfies `HasUnstrictMatroidExchange` (every `3`-subset and `4`-subset of `Fin 5`
  intersect, so choosing `b ∈ A ∩ B` yields `insert b A = A ∈ fin5NonMatroidFamily`), yet is not
  the independent-set family of any matroid on `Fin 5`
  (`not_exists_matroid_indep_iff_fin5NonMatroidFamily`,
  `not_forall_atomic_isLowerSet_hasUnstrictMatroidExchange_iff_matroid`). Requiring `b ∈ B \ A`
  (`HasMatroidSizeExchange`) yields the exact matroid characterization.
-/

public section

namespace Papers.arxiv_2103_14358

open Finset Set

/-! ### 1. Bilateral Exchange Triviality -/

section BilateralTriviality

variable {α : Type*} [DecidableEq α]

/-- Every finite subset `F : Finset α` belongs to an atomic set-system `ℱ` satisfying
`HasBilateralExchange`, built sequentially by inserting singletons. -/
theorem mem_of_isAtomicFamily_of_hasBilateralExchange {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) (hbi : HasBilateralExchange ℱ) (F : Finset α) :
    F ∈ ℱ := by
  induction F using Finset.induction_on with
  | empty => exact hatom.empty_mem
  | insert x s hxs ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨-, b, hb, hb_mem⟩ :=
        hasBilateralExchange_iff.mp hbi s ih {x} (hatom.singleton_mem x) hs
          (singleton_nonempty x) (disjoint_singleton_right.mpr hxs)
      rwa [mem_singleton.mp hb] at hb_mem
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, insert_empty_eq]
      exact hatom.singleton_mem x

/-- On a finite ground type `α`, any atomic set-system satisfying bilateral disjoint exchange
equals `Finset.univ` (containing every subset of `α`). -/
theorem eq_univ_of_isAtomicFamily_of_hasBilateralExchange [Fintype α] {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) (hbi : HasBilateralExchange ℱ) :
    ℱ = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr (mem_of_isAtomicFamily_of_hasBilateralExchange hatom hbi)

/-- On a finite ground type `α`, any atomic set-system satisfying bilateral disjoint exchange
has cardinality `2 ^ Fintype.card α`. -/
theorem card_eq_two_pow_of_isAtomicFamily_of_hasBilateralExchange [Fintype α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hbi : HasBilateralExchange ℱ) :
    #ℱ = 2 ^ Fintype.card α := by
  rw [eq_univ_of_isAtomicFamily_of_hasBilateralExchange hatom hbi]
  simp

/-- A set-system on a finite ground type `α` is both atomic and satisfies bilateral disjoint
exchange if and only if it is the full powerset `Finset.univ`. -/
theorem isAtomicFamily_and_hasBilateralExchange_iff_eq_univ [Fintype α]
    {ℱ : Finset (Finset α)} :
    IsAtomicFamily ℱ ∧ HasBilateralExchange ℱ ↔ ℱ = Finset.univ :=
  ⟨fun ⟨hatom, hbi⟩ ↦ eq_univ_of_isAtomicFamily_of_hasBilateralExchange hatom hbi,
    by rintro rfl; exact ⟨isAtomicFamily_univ, hasBilateralExchange_univ⟩⟩

end BilateralTriviality

/-! ### 2. Common-Generalization Exchange Property -/

section MatroidSizeExchange

variable {α β : Type*}

/-- The strict common-generalization matroid-size exchange property on a finite set-system `ℱ`:
for any `A, B ∈ ℱ`, if either `A` and `B` are nonempty disjoint sets of equal cardinality or
`#A < #B`, then there exists `b ∈ B \ A` such that `insert b A ∈ ℱ`. -/
def HasMatroidSizeExchange [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ,
    ((A.Nonempty ∧ B.Nonempty ∧ #A = #B ∧ Disjoint A B) ∨ #A < #B) →
      ∃ b ∈ B \ A, insert b A ∈ ℱ

/-- Definitional unfolding of `HasMatroidSizeExchange`. -/
theorem hasMatroidSizeExchange_def [DecidableEq α] (ℱ : Finset (Finset α)) :
    HasMatroidSizeExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ,
        ((A.Nonempty ∧ B.Nonempty ∧ #A = #B ∧ Disjoint A B) ∨ #A < #B) →
          ∃ b ∈ B \ A, insert b A ∈ ℱ :=
  Iff.rfl

/-- Equivalence characterization of `HasMatroidSizeExchange` with implicit family binder. -/
theorem hasMatroidSizeExchange_iff [DecidableEq α] {ℱ : Finset (Finset α)} :
    HasMatroidSizeExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ,
        ((A.Nonempty ∧ B.Nonempty ∧ #A = #B ∧ Disjoint A B) ∨ #A < #B) →
          ∃ b ∈ B \ A, insert b A ∈ ℱ :=
  Iff.rfl

/-- Strict-cardinality augmentation under `HasMatroidSizeExchange`. -/
theorem HasMatroidSizeExchange.augment [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : HasMatroidSizeExchange ℱ) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hlt : #A < #B) :
    ∃ b ∈ B \ A, insert b A ∈ ℱ :=
  h A hA B hB (Or.inr hlt)

/-- Equal-cardinality nonempty disjoint exchange under `HasMatroidSizeExchange`. -/
theorem HasMatroidSizeExchange.disjoint_eq_card [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : HasMatroidSizeExchange ℱ) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (heq : #A = #B) (hdisj : Disjoint A B) :
    ∃ b ∈ B \ A, insert b A ∈ ℱ :=
  h A hA B hB (Or.inl ⟨hAne, hBne, heq, hdisj⟩)

/-- Every set-system with `HasMatroidSizeExchange` satisfies `HasSizeExchange`. -/
theorem HasMatroidSizeExchange.hasSizeExchange [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : HasMatroidSizeExchange ℱ) : HasSizeExchange ℱ :=
  hasSizeExchange_iff.mpr fun A hA B hB hAne hBne hdisj hle ↦ by
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨b, hb, hins⟩ := h.augment hA hB hlt; exact ⟨b, (mem_sdiff.mp hb).1, hins⟩
    · obtain ⟨b, hb, hins⟩ := h.disjoint_eq_card hA hB hAne hBne heq hdisj
      exact ⟨b, (mem_sdiff.mp hb).1, hins⟩

/-- Every set-system satisfying `HasMatroidSizeExchange` satisfies `HasDirectedExchange`. -/
theorem HasMatroidSizeExchange.hasDirectedExchange [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : HasMatroidSizeExchange ℱ) : HasDirectedExchange ℱ :=
  h.hasSizeExchange.hasDirectedExchange

/-- Every set-system with `HasMatroidSizeExchange` satisfies `HasWeakExchange`. -/
theorem HasMatroidSizeExchange.hasWeakExchange [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : HasMatroidSizeExchange ℱ) : HasWeakExchange ℱ :=
  h.hasSizeExchange.hasWeakExchange

@[simp]
theorem hasMatroidSizeExchange_univ [Fintype α] [DecidableEq α] :
    HasMatroidSizeExchange (Finset.univ : Finset (Finset α)) := by
  rintro A - B - (⟨-, ⟨b, hb⟩, -, hdisj⟩ | hlt)
  · exact ⟨b, mem_sdiff.mpr ⟨hb, disjoint_right.mp hdisj hb⟩, Finset.mem_univ _⟩
  · obtain ⟨b, hbB, hbA⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨b, mem_sdiff.mpr ⟨hbB, hbA⟩, Finset.mem_univ _⟩

/-- The full powerset of `Finset.univ` satisfies `HasMatroidSizeExchange`. -/
theorem hasMatroidSizeExchange_powerset_univ [Fintype α] [DecidableEq α] :
    HasMatroidSizeExchange (Finset.univ : Finset α).powerset := by
  rw [Finset.powerset_univ]; exact hasMatroidSizeExchange_univ

/-- `HasMatroidSizeExchange` pulls back contravariantly along any injective embedding. -/
theorem HasMatroidSizeExchange.pullbackEmb [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (h : HasMatroidSizeExchange ℱ) (e : β ↪ α) :
    HasMatroidSizeExchange (pullbackEmb e ℱ) := by
  intro A hA B hB hcond
  have hcond_map :
      ((A.map e).Nonempty ∧ (B.map e).Nonempty ∧ #(A.map e) = #(B.map e) ∧
        Disjoint (A.map e) (B.map e)) ∨ #(A.map e) < #(B.map e) := by
    rcases hcond with ⟨hAne, hBne, heq, hdisj⟩ | hlt
    · exact Or.inl ⟨hAne.map, hBne.map, by simpa [card_map] using heq, (disjoint_map e).mpr hdisj⟩
    · exact Or.inr (by simpa [card_map] using hlt)
  obtain ⟨x, hx, hins⟩ := h (A.map e) (mem_pullbackEmb_iff.mp hA)
    (B.map e) (mem_pullbackEmb_iff.mp hB) hcond_map
  obtain ⟨hxB, hxA⟩ := mem_sdiff.mp hx
  obtain ⟨b, hbB, rfl⟩ := mem_map.mp hxB
  have hbA : b ∉ A := fun hb ↦ hxA (mem_map_of_mem e hb)
  exact ⟨b, mem_sdiff.mpr ⟨hbB, hbA⟩, mem_pullbackEmb_iff.mpr (by simpa [map_insert] using hins)⟩

/-- Equivalence invariance of `HasMatroidSizeExchange` under `pullbackEmb`. -/
theorem hasMatroidSizeExchange_pullbackEmb_equiv_iff [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (ℱ : Finset (Finset α)) :
    HasMatroidSizeExchange (pullbackEmb e.toEmbedding ℱ) ↔ HasMatroidSizeExchange ℱ :=
  ⟨fun h ↦ pullbackEmb_symm_apply_of_equiv e ℱ ▸ h.pullbackEmb e.symm.toEmbedding,
    fun h ↦ h.pullbackEmb e.toEmbedding⟩

end MatroidSizeExchange

/-! ### 3. Strict Augmentation Witness (`b ∈ B` vs `b ∈ B \ A`) on `Fin 5` -/

section StrictAugmentationWitness

variable {α : Type*} [DecidableEq α]

/-- Common-generalization exchange predicate requiring `b ∈ B` rather than `b ∈ B \ A`
(matching `HasMatroidSizeExchange` identically except omitting `b ∉ A`), witnessing the role of
strict augmentation when `#A < #B` (`main.tex`, Section 5, line 506). -/
def HasUnstrictMatroidExchange (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ,
    ((A.Nonempty ∧ B.Nonempty ∧ #A = #B ∧ Disjoint A B) ∨ #A < #B) →
      ∃ b ∈ B, insert b A ∈ ℱ

/-- Definitional unfolding of `HasUnstrictMatroidExchange`. -/
theorem hasUnstrictMatroidExchange_def (ℱ : Finset (Finset α)) :
    HasUnstrictMatroidExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ,
        ((A.Nonempty ∧ B.Nonempty ∧ #A = #B ∧ Disjoint A B) ∨ #A < #B) →
          ∃ b ∈ B, insert b A ∈ ℱ :=
  Iff.rfl

@[simp, grind =]
theorem hasUnstrictMatroidExchange_iff {ℱ : Finset (Finset α)} :
    HasUnstrictMatroidExchange ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ,
        ((A.Nonempty ∧ B.Nonempty ∧ #A = #B ∧ Disjoint A B) ∨ #A < #B) →
          ∃ b ∈ B, insert b A ∈ ℱ :=
  Iff.rfl

/-- `HasMatroidSizeExchange` implies `HasUnstrictMatroidExchange`. -/
theorem HasMatroidSizeExchange.hasUnstrictMatroidExchange {ℱ : Finset (Finset α)}
    (h : HasMatroidSizeExchange ℱ) : HasUnstrictMatroidExchange ℱ := fun A hA B hB hc ↦ by
  obtain ⟨b, hb, hins⟩ := h A hA B hB hc
  exact ⟨b, (mem_sdiff.mp hb).1, hins⟩

/-- Finite set-system on `Fin 5` consisting of all subsets of cardinality at most `3` together with
the single `4`-element subset `{0, 1, 3, 4}`. -/
def fin5NonMatroidFamily : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun S ↦ #S ≤ 3 ∨ S = {0, 1, 3, 4}

/-- Definitional unfolding of `fin5NonMatroidFamily`. -/
theorem fin5NonMatroidFamily_def :
    fin5NonMatroidFamily =
      Finset.univ.filter fun S : Finset (Fin 5) ↦ #S ≤ 3 ∨ S = {0, 1, 3, 4} := by
  rfl

@[simp, grind =]
theorem mem_fin5NonMatroidFamily_iff {S : Finset (Fin 5)} :
    S ∈ fin5NonMatroidFamily ↔ #S ≤ 3 ∨ S = {0, 1, 3, 4} := by
  simp [fin5NonMatroidFamily]

private lemma card_four_fin5_target : #({0, 1, 3, 4} : Finset (Fin 5)) = 4 := by
  decide

private lemma card_le_four_of_mem_fin5NonMatroidFamily {S : Finset (Fin 5)}
    (hS : S ∈ fin5NonMatroidFamily) : #S ≤ 4 := by
  rcases mem_fin5NonMatroidFamily_iff.mp hS with hle | rfl
  · omega
  · exact card_four_fin5_target.le

/-- `fin5NonMatroidFamily` is an atomic family on `Fin 5`. -/
theorem isAtomicFamily_fin5NonMatroidFamily : IsAtomicFamily fin5NonMatroidFamily :=
  isAtomicFamily_iff.mpr ⟨by simp, fun a ↦ by simp⟩

/-- `fin5NonMatroidFamily` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_fin5NonMatroidFamily :
    IsLowerSet (fin5NonMatroidFamily : Set (Finset (Fin 5))) := by
  intro A B hBA hA
  rw [mem_coe, mem_fin5NonMatroidFamily_iff] at hA ⊢
  rcases hA with hle | rfl
  · exact Or.inl ((Finset.card_le_card hBA).trans hle)
  · by_cases hEq : B = {0, 1, 3, 4}
    · exact Or.inr hEq
    · have hlt : #B < #({0, 1, 3, 4} : Finset (Fin 5)) :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hEq⟩)
      rw [card_four_fin5_target] at hlt
      exact Or.inl (by omega)

/-- `fin5NonMatroidFamily` satisfies `HasUnstrictMatroidExchange` (when `b ∈ B` is not required to
lie outside `A`), because every `3`-subset and `4`-subset of `Fin 5` intersect, allowing
`b ∈ A ∩ B` with `insert b A = A`. -/
theorem hasUnstrictMatroidExchange_fin5NonMatroidFamily :
    HasUnstrictMatroidExchange fin5NonMatroidFamily := by
  intro A hA B hB hcond
  have hB4 : #B ≤ 4 := card_le_four_of_mem_fin5NonMatroidFamily hB
  by_cases hA2 : #A ≤ 2
  · have hBne : B.Nonempty := by
      rcases hcond with ⟨_, hBne, -, -⟩ | hlt
      · exact hBne
      · exact card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hBne
    refine ⟨b, hb, mem_fin5NonMatroidFamily_iff.mpr (Or.inl ?_)⟩
    have hins : #(insert b A) ≤ #A + 1 := card_insert_le b A
    omega
  · rcases hcond with ⟨-, -, heq, hdisj⟩ | hlt
    · have hunion : #A + #B ≤ 5 := by
        rw [← card_union_of_disjoint hdisj]
        simpa [Fintype.card_fin] using card_le_univ (A ∪ B)
      omega
    · have hA3 : #A = 3 := by omega
      have hB_eq4 : #B = 4 := by omega
      have hunion_le : #(A ∪ B) ≤ 5 := by simpa [Fintype.card_fin] using card_le_univ (A ∪ B)
      have hsum : #(A ∪ B) + #(A ∩ B) = #A + #B := card_union_add_card_inter A B
      have hinter_pos : 0 < #(A ∩ B) := by omega
      obtain ⟨b, hb⟩ := card_pos.mp hinter_pos
      obtain ⟨hbA, hbB⟩ := mem_inter.mp hb
      exact ⟨b, hbB, by rwa [Finset.insert_eq_of_mem hbA]⟩

/-- Despite being atomic, downward closed, and satisfying `HasUnstrictMatroidExchange`,
`fin5NonMatroidFamily` is not the independent-set family of any matroid on `Fin 5`. -/
theorem not_exists_matroid_indep_iff_fin5NonMatroidFamily :
    ¬ ∃ M : Matroid (Fin 5),
      ∀ I : Finset (Fin 5), I ∈ fin5NonMatroidFamily ↔ M.Indep (I : Set (Fin 5)) := by
  rintro ⟨M, hM⟩
  let I₀ : Finset (Fin 5) := {0, 1, 2}
  let J₀ : Finset (Fin 5) := {0, 1, 3, 4}
  have hI₀_card : #I₀ = 3 := by decide
  have hI₀ : M.Indep (I₀ : Set (Fin 5)) :=
    (hM I₀).mp (mem_fin5NonMatroidFamily_iff.mpr (Or.inl hI₀_card.le))
  have hJ₀ : M.Indep (J₀ : Set (Fin 5)) :=
    (hM J₀).mp (mem_fin5NonMatroidFamily_iff.mpr (Or.inr rfl))
  have hlt : (I₀ : Set (Fin 5)).encard < (J₀ : Set (Fin 5)).encard := by
    rw [← I₀.finite_toSet.cast_ncard_eq, ← J₀.finite_toSet.cast_ncard_eq,
      Set.ncard_coe_finset, Set.ncard_coe_finset, hI₀_card, card_four_fin5_target]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨e, he, hins⟩ := hI₀.exists_insert_of_encard_lt hJ₀ hlt
  have heI₀ : e ∉ I₀ := fun hmem ↦ he.2 (mem_coe.mpr hmem)
  have hins_mem : insert e I₀ ∈ fin5NonMatroidFamily :=
    (hM (insert e I₀)).mpr (by simpa [coe_insert] using hins)
  have hins_card : #(insert e I₀) = 4 := by
    rw [card_insert_of_notMem heI₀, hI₀_card]
  rcases mem_fin5NonMatroidFamily_iff.mp hins_mem with hle | hEq
  · omega
  · have h2 : (2 : Fin 5) ∈ insert e I₀ := mem_insert_of_mem (by decide)
    rw [hEq] at h2
    revert h2
    decide

/-- Strict augmentation witness on `Fin 5` (`main.tex`, Section 5, line 506): even restricted to
atomic downward-closed set-systems `ℱ` on `Fin 5`, satisfying `HasUnstrictMatroidExchange ℱ`
(with `b ∈ B` rather than `b ∈ B \ A`) is not equivalent to being the independent-set family of a
matroid `M` on `Set.univ`. -/
theorem not_forall_atomic_isLowerSet_hasUnstrictMatroidExchange_iff_matroid :
    ¬ ∀ ℱ : Finset (Finset (Fin 5)),
      IsAtomicFamily ℱ → IsLowerSet (ℱ : Set (Finset (Fin 5))) →
        (HasUnstrictMatroidExchange ℱ ↔
          ∃ M : Matroid (Fin 5), M.E = Set.univ ∧
            ∀ I : Finset (Fin 5), I ∈ ℱ ↔ M.Indep (I : Set (Fin 5))) := by
  intro hall
  obtain ⟨M, -, hM⟩ :=
    (hall fin5NonMatroidFamily isAtomicFamily_fin5NonMatroidFamily
      isLowerSet_fin5NonMatroidFamily).mp hasUnstrictMatroidExchange_fin5NonMatroidFamily
  exact not_exists_matroid_indep_iff_fin5NonMatroidFamily ⟨M, hM⟩

end StrictAugmentationWitness

/-! ### 4. Matroids Without Disjoint Generators and Geometric Flat Equivalence -/

section DisjointGenerators

variable {α : Type*}

/-- A matroid `M` has *no disjoint generators* (`HasNoDisjointGenerators M`) if no two disjoint
subsets `A, B ⊆ M.E` with `1 ≤ M.rk A` satisfy `M.rk A = M.rk B = M.rk (A ∪ B)`. -/
def HasNoDisjointGenerators (M : Matroid α) : Prop :=
  ∀ A B : Set α, A ⊆ M.E → B ⊆ M.E → Disjoint A B → 1 ≤ M.rk A →
    ¬ (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B))

/-- Definitional unfolding of `HasNoDisjointGenerators`. -/
theorem hasNoDisjointGenerators_def (M : Matroid α) :
    HasNoDisjointGenerators M ↔
      ∀ A B : Set α, A ⊆ M.E → B ⊆ M.E → Disjoint A B → 1 ≤ M.rk A →
        ¬ (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)) :=
  Iff.rfl

@[simp, grind =]
theorem hasNoDisjointGenerators_iff {M : Matroid α} :
    HasNoDisjointGenerators M ↔
      ∀ A B : Set α, A ⊆ M.E → B ⊆ M.E → Disjoint A B → 1 ≤ M.rk A →
        ¬ (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)) :=
  Iff.rfl

private lemma closure_eq_of_subset_of_rk_eq {M : Matroid α} [Matroid.RankFinite M] {X Y : Set α}
    (hXY : X ⊆ Y) (hrk : M.rk X = M.rk Y) :
    M.closure X = M.closure Y := by
  refine (M.closure_subset_closure hXY).antisymm fun e he ↦ ?_
  have heE : e ∈ M.E := M.closure_subset_ground Y he
  have hle₁ : M.rk (M.closure X) ≤ M.rk (insert e (M.closure X)) :=
    M.rk_mono (subset_insert e (M.closure X))
  have hle₂ : M.rk (insert e (M.closure X)) ≤ M.rk (M.closure Y) :=
    M.rk_mono (insert_subset he (M.closure_subset_closure hXY))
  rw [M.rk_closure_eq] at hle₁
  rw [M.rk_closure_eq, ← hrk] at hle₂
  have hEq : M.rk (insert e (M.closure X)) = M.rk (M.closure X) := by
    rw [M.rk_closure_eq]
    omega
  have he_cl := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set (M.closure X)) heE).mpr hEq
  rwa [M.closure_closure] at he_cl

/-- Geometric flat reformulation (universal form): for any finite-rank matroid `M`,
`HasNoDisjointGenerators M` holds if and only if for every flat `F` of `M` with `1 ≤ M.rk F`,
no two disjoint subsets `A, B ⊆ F` satisfy `M.closure A = F` and `M.closure B = F`. -/
theorem hasNoDisjointGenerators_iff_forall_isFlat {M : Matroid α} [Matroid.RankFinite M] :
    HasNoDisjointGenerators M ↔
      ∀ F : Set α, M.IsFlat F → 1 ≤ M.rk F →
        ∀ A B : Set α, A ⊆ F → B ⊆ F → Disjoint A B →
          ¬ (M.closure A = F ∧ M.closure B = F) := by
  constructor
  · rintro hno F hF hrkF A B hAF hBF hdisj ⟨hclA, hclB⟩
    have hrkA : M.rk A = M.rk F := by rw [← M.rk_closure_eq, hclA]
    have hrkB : M.rk B = M.rk F := by rw [← M.rk_closure_eq, hclB]
    have hclAB : M.closure (A ∪ B) = F := subset_antisymm
      ((M.closure_subset_closure (union_subset hAF hBF)).trans_eq hF.closure)
      (hclA ▸ M.closure_subset_closure subset_union_left)
    have hrkAB : M.rk (A ∪ B) = M.rk F := by rw [← M.rk_closure_eq, hclAB]
    exact hno A B (hAF.trans hF.subset_ground) (hBF.trans hF.subset_ground) hdisj
      (hrkA ▸ hrkF) ⟨hrkA.trans hrkB.symm, hrkB.trans hrkAB.symm⟩
  · intro hflat A B hAE hBE hdisj hrkA ⟨hrkAB, hrkBU⟩
    let F : Set α := M.closure (A ∪ B)
    have hABE : A ∪ B ⊆ M.E := union_subset hAE hBE
    have hAF : A ⊆ F := M.subset_closure_of_subset subset_union_left hABE
    have hBF : B ⊆ F := M.subset_closure_of_subset subset_union_right hABE
    have hrkF : 1 ≤ M.rk F := by rw [M.rk_closure_eq, ← hrkBU, ← hrkAB]; exact hrkA
    exact hflat F (M.isFlat_closure (A ∪ B)) hrkF A B hAF hBF hdisj
      ⟨closure_eq_of_subset_of_rk_eq subset_union_left (hrkAB.trans hrkBU),
       closure_eq_of_subset_of_rk_eq subset_union_right hrkBU⟩

/-- Geometric flat reformulation (negated-existential subspace form): for any finite-rank matroid
`M`, `HasNoDisjointGenerators M` holds if and only if no flat `F` of `M` of rank at least `1`
admits two disjoint subsets `A, B ⊆ F` with `M.closure A = F ∧ M.closure B = F`. -/
theorem hasNoDisjointGenerators_iff_not_exists_isFlat {M : Matroid α} [Matroid.RankFinite M] :
    HasNoDisjointGenerators M ↔
      ¬ ∃ F : Set α, M.IsFlat F ∧ 1 ≤ M.rk F ∧
        ∃ A B : Set α, A ⊆ F ∧ B ⊆ F ∧ Disjoint A B ∧ M.closure A = F ∧ M.closure B = F := by
  rw [hasNoDisjointGenerators_iff_forall_isFlat]; push Not; rfl

private lemma one_le_rk_of_loopless {M : Matroid α} [Matroid.RankFinite M] [M.Loopless] {A : Set α}
    (hAE : A ⊆ M.E) (hAne : A.Nonempty) : 1 ≤ M.rk A := by
  obtain ⟨a, ha⟩ := hAne
  have ha_ind : M.Indep {a} := Matroid.indep_singleton.mpr (M.isNonloop_of_loopless (hAE ha))
  have ha_rk : M.rk {a} = 1 := by rw [ha_ind.rk_eq_ncard, ncard_singleton]
  exact ha_rk ▸ M.rk_mono (singleton_subset_iff.mpr ha)

/-- In a loopless finite-rank matroid `M`, `HasNoDisjointGenerators M` is equivalent to forbidding
`M.rk A = M.rk B = M.rk (A ∪ B)` for all nonempty disjoint subsets `A, B ⊆ M.E` (with no explicit
`1 ≤ M.rk A` side-condition required). -/
theorem hasNoDisjointGenerators_iff_of_loopless {M : Matroid α} [Matroid.RankFinite M]
    [M.Loopless] :
    HasNoDisjointGenerators M ↔
      ∀ A B : Set α, A ⊆ M.E → B ⊆ M.E → A.Nonempty → B.Nonempty → Disjoint A B →
        ¬ (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)) := by
  refine ⟨fun hno A B hAE hBE hAne _ hdisj ↦
    hno A B hAE hBE hdisj (one_le_rk_of_loopless hAE hAne), ?_⟩
  intro hfor A B hAE hBE hdisj hrkA hrk
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr fun hA0 ↦ by simp [hA0] at hrkA
  have hBne : B.Nonempty := nonempty_iff_ne_empty.mpr fun hB0 ↦ by
    have : M.rk A = 0 := by simpa [hB0] using hrk.1
    omega
  exact hfor A B hAE hBE hAne hBne hdisj hrk

/-- In a loopless finite-rank matroid with `M.E = Set.univ`, `HasNoDisjointGenerators M` is
equivalent to forbidding `M.rk A = M.rk B = M.rk (A ∪ B)` for all nonempty disjoint sets
`A, B : Set α`. -/
theorem hasNoDisjointGenerators_iff_of_univ_of_loopless {M : Matroid α} [Matroid.RankFinite M]
    [M.Loopless] (hE : M.E = univ) :
    HasNoDisjointGenerators M ↔
      ∀ A B : Set α, A.Nonempty → B.Nonempty → Disjoint A B →
        ¬ (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)) := by
  rw [hasNoDisjointGenerators_iff_of_loopless]; simp [hE]

/-- In a loopless finite-rank matroid `M`, `HasNoDisjointGenerators M` holds if and only if no
nonempty flat `F` admits two disjoint subsets `A, B ⊆ F` with `M.closure A = F ∧ M.closure B = F`.
-/
theorem hasNoDisjointGenerators_iff_forall_isFlat_of_loopless {M : Matroid α} [Matroid.RankFinite M]
    [M.Loopless] :
    HasNoDisjointGenerators M ↔
      ∀ F : Set α, M.IsFlat F → F.Nonempty →
        ∀ A B : Set α, A ⊆ F → B ⊆ F → Disjoint A B →
          ¬ (M.closure A = F ∧ M.closure B = F) := by
  rw [hasNoDisjointGenerators_iff_forall_isFlat]
  refine forall₂_congr fun F hF ↦ ?_
  have hiff : 1 ≤ M.rk F ↔ F.Nonempty :=
    ⟨fun h ↦ nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at h,
      fun h ↦ one_le_rk_of_loopless hF.subset_ground h⟩
  rw [hiff]

end DisjointGenerators

/-! ### 5. Independent-Set Finset Bridge and Sharp Exchange Equivalence -/

section IndepFinset

variable {α : Type*}

/-- The finite set-system `indepFinset M : Finset (Finset α)` consisting of all finite subsets
`I : Finset α` whose coercion `(I : Set α)` is independent in `M`. -/
noncomputable def indepFinset [Fintype α] (M : Matroid α) : Finset (Finset α) :=
  @Finset.filter (Finset α) (fun I ↦ M.Indep (I : Set α)) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `indepFinset`. -/
theorem indepFinset_def [Fintype α] (M : Matroid α) :
    indepFinset M =
      @Finset.filter (Finset α) (fun I ↦ M.Indep (I : Set α)) (Classical.decPred _)
        Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_indepFinset_iff [Fintype α] {M : Matroid α} {I : Finset α} :
    I ∈ indepFinset M ↔ M.Indep (I : Set α) := by
  simp [indepFinset]

/-- The empty finset belongs to `indepFinset M` for every matroid `M`. -/
theorem empty_mem_indepFinset [Fintype α] (M : Matroid α) : ∅ ∈ indepFinset M := by
  simp

/-- `indepFinset M` is always nonempty. -/
theorem indepFinset_nonempty [Fintype α] (M : Matroid α) : (indepFinset M).Nonempty :=
  ⟨∅, empty_mem_indepFinset M⟩

/-- `indepFinset M` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_indepFinset [Fintype α] (M : Matroid α) :
    IsLowerSet (indepFinset M : Set (Finset α)) := by
  intro A B hBA hA
  rw [Finset.mem_coe, mem_indepFinset_iff] at hA ⊢
  exact hA.subset (Finset.coe_subset.mpr hBA)

/-- The set-system rank `setSystemRank (indepFinset M)` agrees with the matroid rank `M.rank`. -/
@[simp]
theorem setSystemRank_indepFinset [Fintype α] (M : Matroid α) :
    setSystemRank (indepFinset M) = M.rank := by
  refine le_antisymm ?_ ?_
  · refine setSystemRank_le_iff.mpr fun I hI ↦ ?_
    have hI_ind : M.Indep (I : Set α) := mem_indepFinset_iff.mp hI
    have hrk : M.rk (I : Set α) = #I := by
      rw [hI_ind.rk_eq_ncard, ncard_coe_finset]
    exact hrk ▸ M.rk_le_rank (I : Set α)
  · obtain ⟨B, hB⟩ := M.exists_isBase
    let I : Finset α := B.toFinite.toFinset
    have hIB : (I : Set α) = B := B.toFinite.coe_toFinset
    have hImem : I ∈ indepFinset M := mem_indepFinset_iff.mpr (hIB ▸ hB.indep)
    have hIcard : #I = M.rank := by
      rw [← ncard_coe_finset, hIB, hB.ncard_eq_rank]
    exact hIcard ▸ card_le_setSystemRank hImem

/-- When `M.E = Set.univ`, `indepFinset M` is atomic if and only if `M` is loopless. -/
theorem isAtomicFamily_indepFinset_iff [Fintype α] {M : Matroid α} (hE : M.E = univ) :
    IsAtomicFamily (indepFinset M) ↔ M.Loopless := by
  rw [isAtomicFamily_iff, Matroid.loopless_iff_forall_isNonloop]
  simp only [mem_indepFinset_iff, Finset.coe_empty, M.empty_indep, true_and,
    Finset.coe_singleton, Matroid.indep_singleton, hE, mem_univ, forall_true_left]

/-- For every matroid `M` on a finite type `α`, `indepFinset M` satisfies `HasMatroidSizeExchange`
if and only if `M` satisfies `HasNoDisjointGenerators`. -/
theorem hasMatroidSizeExchange_indepFinset_iff [Fintype α] [DecidableEq α] (M : Matroid α) :
    HasMatroidSizeExchange (indepFinset M) ↔ HasNoDisjointGenerators M := by
  constructor
  · intro hex A B hAE hBE hdisj hrkA ⟨hrkAB, hrkBU⟩
    obtain ⟨IA, hIA⟩ := M.exists_isBasis A
    obtain ⟨IB, hIB⟩ := M.exists_isBasis B
    let I₁ : Finset α := IA.toFinite.toFinset
    let I₂ : Finset α := IB.toFinite.toFinset
    have hI₁ : (I₁ : Set α) = IA := IA.toFinite.coe_toFinset
    have hI₂ : (I₂ : Set α) = IB := IB.toFinite.coe_toFinset
    have hcard₁ : #I₁ = M.rk A := by rw [← ncard_coe_finset, hI₁, hIA.rk_eq_ncard]
    have hcard₂ : #I₂ = M.rk B := by rw [← ncard_coe_finset, hI₂, hIB.rk_eq_ncard]
    have hI₁_ne : I₁.Nonempty := Finset.card_pos.mp (by omega)
    have hI₂_ne : I₂.Nonempty := Finset.card_pos.mp (by omega)
    have hdisj₁₂ : Disjoint I₁ I₂ := Finset.disjoint_coe.mp <| by
      rw [hI₁, hI₂]
      exact hdisj.mono hIA.subset hIB.subset
    obtain ⟨b, hb, hins⟩ := hex.disjoint_eq_card
      (mem_indepFinset_iff.mpr (hI₁ ▸ hIA.indep))
      (mem_indepFinset_iff.mpr (hI₂ ▸ hIB.indep))
      hI₁_ne hI₂_ne (by omega) hdisj₁₂
    obtain ⟨hb₂, hb₁⟩ := Finset.mem_sdiff.mp hb
    have hins_ind : M.Indep ((insert b I₁ : Finset α) : Set α) := mem_indepFinset_iff.mp hins
    have hins_sub : ((insert b I₁ : Finset α) : Set α) ⊆ A ∪ B := by
      rw [Finset.coe_insert, hI₁]
      refine insert_subset (Or.inr (hIB.subset ?_)) (hIA.subset.trans subset_union_left)
      simpa [hI₂] using Finset.mem_coe.mpr hb₂
    have hins_rk : M.rk ((insert b I₁ : Finset α) : Set α) = M.rk A + 1 := by
      rw [hins_ind.rk_eq_ncard, ncard_coe_finset, Finset.card_insert_of_notMem hb₁, hcard₁]
    have hle : M.rk ((insert b I₁ : Finset α) : Set α) ≤ M.rk (A ∪ B) := M.rk_mono hins_sub
    omega
  · intro hno A hA B hB hcond
    have hAI : M.Indep (A : Set α) := mem_indepFinset_iff.mp hA
    have hBI : M.Indep (B : Set α) := mem_indepFinset_iff.mp hB
    rcases hcond with ⟨hAne, _, heq, hdisj⟩ | hlt
    · have hrkA : M.rk (A : Set α) = #A := by rw [hAI.rk_eq_ncard, ncard_coe_finset]
      have hrkB : M.rk (B : Set α) = #B := by rw [hBI.rk_eq_ncard, ncard_coe_finset]
      have hrkA_pos : 1 ≤ M.rk (A : Set α) := hrkA ▸ hAne.card_pos
      have hne_rk : M.rk (B : Set α) ≠ M.rk ((A : Set α) ∪ (B : Set α)) := fun heqU ↦
        hno (A : Set α) (B : Set α) hAI.subset_ground hBI.subset_ground
          (Finset.disjoint_coe.mpr hdisj) hrkA_pos ⟨by omega, heqU⟩
      have hle_rk : M.rk (B : Set α) ≤ M.rk ((A : Set α) ∪ (B : Set α)) :=
        M.rk_mono subset_union_right
      have hlt_rk : #A < M.rk ((A : Set α) ∪ (B : Set α)) := by omega
      obtain ⟨J, hJ⟩ := M.exists_isBasis' ((A : Set α) ∪ (B : Set α))
      have hJfin : J.Finite := J.toFinite
      have hJcard : J.ncard = M.rk ((A : Set α) ∪ (B : Set α)) := hJ.rk_eq_ncard.symm
      have hlt_enc : (A : Set α).encard < J.encard := by
        rw [← A.finite_toSet.cast_ncard_eq, ncard_coe_finset, ← hJfin.cast_ncard_eq, hJcard]
        exact Nat.cast_lt.mpr hlt_rk
      obtain ⟨b, hbJ, hins⟩ := hAI.exists_insert_of_encard_lt hJ.indep hlt_enc
      have hbAB : b ∈ (A : Set α) ∪ (B : Set α) := hJ.subset hbJ.1
      have hbB : b ∈ B := by
        rcases hbAB with hbA | hbB
        · exact (hbJ.2 hbA).elim
        · exact Finset.mem_coe.mp hbB
      have hbA : b ∉ A := fun hmem ↦ hbJ.2 (Finset.mem_coe.mpr hmem)
      exact ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩,
        mem_indepFinset_iff.mpr (by simpa [Finset.coe_insert] using hins)⟩
    · have hlt_enc : (A : Set α).encard < (B : Set α).encard := by
        rw [← A.finite_toSet.cast_ncard_eq, ← B.finite_toSet.cast_ncard_eq,
          ncard_coe_finset, ncard_coe_finset]
        exact Nat.cast_lt.mpr hlt
      obtain ⟨b, hb, hins⟩ := hAI.exists_insert_of_encard_lt hBI hlt_enc
      exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hb.1, fun hmem ↦ hb.2 hmem⟩,
        mem_indepFinset_iff.mpr (by simpa [Finset.coe_insert] using hins)⟩

end IndepFinset

section Characterization

variable {α : Type*} [Finite α] [DecidableEq α]

/-- **General downward-closed matroid characterization**: on a finite ground type `α`, a finite
set-system `ℱ` is nonempty, downward closed (`IsLowerSet`), and satisfies `HasMatroidSizeExchange`
if and only if `ℱ` is the independent-set family of a matroid `M` on `Set.univ` satisfying
`HasNoDisjointGenerators`. -/
theorem nonempty_isLowerSet_hasMatroidSizeExchange_iff {ℱ : Finset (Finset α)} :
    (ℱ.Nonempty ∧ IsLowerSet (ℱ : Set (Finset α)) ∧ HasMatroidSizeExchange ℱ) ↔
      ∃ M : Matroid α, M.E = Set.univ ∧
        (∀ I : Finset α, I ∈ ℱ ↔ M.Indep (I : Set α)) ∧ HasNoDisjointGenerators M := by
  cases nonempty_fintype α
  constructor
  · rintro ⟨hne, hlow, hex⟩
    let M' : IndepMatroid α :=
      IndepMatroid.ofFinset (Set.univ : Set α) (· ∈ ℱ)
        (empty_mem_of_isLowerSet hne hlow)
        (fun I J hJ hIJ ↦ hlow hIJ hJ)
        (fun I J hI hJ hlt ↦ by
          obtain ⟨e, he, hins⟩ := hex.augment hI hJ hlt
          exact ⟨e, (mem_sdiff.mp he).1, (mem_sdiff.mp he).2, hins⟩)
        (fun _ _ ↦ Set.subset_univ _)
    have hind : ∀ I : Finset α, I ∈ ℱ ↔ M'.matroid.Indep (I : Set α) := fun I ↦ by
      rw [IndepMatroid.matroid_indep_iff]
      exact (IndepMatroid.ofFinset_indep _ _ _ _ _ _).symm
    have hℱ_eq : ℱ = indepFinset M'.matroid := by ext I; simp [hind I]
    exact ⟨M'.matroid, rfl, hind,
      (hasMatroidSizeExchange_indepFinset_iff M'.matroid).mp (hℱ_eq ▸ hex)⟩
  · rintro ⟨M, _, hind, hno⟩
    have hℱ_eq : ℱ = indepFinset M := by ext I; simp [hind I]
    rw [hℱ_eq]
    exact ⟨indepFinset_nonempty M, isLowerSet_indepFinset M,
      (hasMatroidSizeExchange_indepFinset_iff M).mpr hno⟩

/-- **Atomic (loopless) matroid characterization**: on a finite ground type `α`, a finite
set-system `ℱ` is atomic, downward closed (`IsLowerSet`), and satisfies `HasMatroidSizeExchange` if
and only if `ℱ` is the independent-set family of a loopless matroid `M` on `Set.univ` in which no
two nonempty disjoint subsets `A, B : Set α` satisfy
`M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)`. -/
theorem isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff {ℱ : Finset (Finset α)} :
    (IsAtomicFamily ℱ ∧ IsLowerSet (ℱ : Set (Finset α)) ∧ HasMatroidSizeExchange ℱ) ↔
      ∃ M : Matroid α, M.E = Set.univ ∧ M.Loopless ∧
        (∀ I : Finset α, I ∈ ℱ ↔ M.Indep (I : Set α)) ∧
        ∀ A B : Set α, A.Nonempty → B.Nonempty → Disjoint A B →
          ¬ (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)) := by
  cases nonempty_fintype α
  constructor
  · rintro ⟨hatom, hlow, hex⟩
    obtain ⟨M, hE, hind, hno⟩ :=
      nonempty_isLowerSet_hasMatroidSizeExchange_iff.mp ⟨hatom.nonempty, hlow, hex⟩
    have hℱ_eq : ℱ = indepFinset M := by ext I; simp [hind I]
    have hloop : M.Loopless := (isAtomicFamily_indepFinset_iff hE).mp (hℱ_eq ▸ hatom)
    exact ⟨M, hE, hloop, hind,
      (@hasNoDisjointGenerators_iff_of_univ_of_loopless α M _ hloop hE).mp hno⟩
  · rintro ⟨M, hE, hloop, hind, hfor⟩
    have hℱ_eq : ℱ = indepFinset M := by ext I; simp [hind I]
    have hno : HasNoDisjointGenerators M :=
      (@hasNoDisjointGenerators_iff_of_univ_of_loopless α M _ hloop hE).mpr hfor
    rw [hℱ_eq]
    exact ⟨(isAtomicFamily_indepFinset_iff hE).mpr hloop, isLowerSet_indepFinset M,
      (hasMatroidSizeExchange_indepFinset_iff M).mpr hno⟩

/-- **Geometric flat matroid characterization**: on a finite ground type `α`, a finite set-system
`ℱ` is atomic, downward closed (`IsLowerSet`), and satisfies `HasMatroidSizeExchange` if and only
if `ℱ` is the independent-set family of a loopless matroid `M` on `Set.univ` in which no nonempty
flat `F` is generated by two disjoint subsets `A, B ⊆ F`. -/
theorem isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff_isFlat {ℱ : Finset (Finset α)} :
    (IsAtomicFamily ℱ ∧ IsLowerSet (ℱ : Set (Finset α)) ∧ HasMatroidSizeExchange ℱ) ↔
      ∃ M : Matroid α, M.E = Set.univ ∧ M.Loopless ∧
        (∀ I : Finset α, I ∈ ℱ ↔ M.Indep (I : Set α)) ∧
        ¬ ∃ F : Set α, M.IsFlat F ∧ F.Nonempty ∧
          ∃ A B : Set α, A ⊆ F ∧ B ⊆ F ∧ Disjoint A B ∧ M.closure A = F ∧ M.closure B = F := by
  cases nonempty_fintype α
  rw [isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff]
  refine exists_congr fun M ↦ and_congr_right fun hE ↦ and_congr_right fun hloop ↦
    and_congr_right fun _ ↦ ?_
  rw [← @hasNoDisjointGenerators_iff_of_univ_of_loopless α M _ hloop hE,
    @hasNoDisjointGenerators_iff_forall_isFlat_of_loopless α M _ hloop]
  push Not
  rfl

end Characterization

/-! ### 6. Positive-Rank Sharpness Witnesses and Uniform Benchmarks ($U_{2,3}$ vs $U_{2,4}$) -/

section SharpnessWitnesses

/-- Positive-rank sharpness witness on `Fin 2`: when `ℱ` is not assumed atomic, the singleton
family `{∅}` is nonempty, downward closed, satisfies `HasMatroidSizeExchange`, and represents
the rank-`0` matroid `Matroid.loopyOn (Set.univ : Set (Fin 2))`, where `A = {0}` and `B = {1}` are
nonempty disjoint subsets of rank `0` (`rk A = rk B = rk (A ∪ B) = 0`), illustrating why
`1 ≤ M.rk A` is needed in `HasNoDisjointGenerators` when loops may be present. -/
theorem singleton_empty_loopyOn_fin2_witness :
    let ℱ : Finset (Finset (Fin 2)) := {∅}
    let M : Matroid (Fin 2) := Matroid.loopyOn (univ : Set (Fin 2))
    let A : Set (Fin 2) := {0}
    let B : Set (Fin 2) := {1}
    ℱ.Nonempty ∧ IsLowerSet (ℱ : Set (Finset (Fin 2))) ∧ HasMatroidSizeExchange ℱ ∧
      M.E = univ ∧ (∀ I : Finset (Fin 2), I ∈ ℱ ↔ M.Indep (I : Set (Fin 2))) ∧
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      M.rk A = 0 ∧ M.rk B = 0 ∧ M.rk (A ∪ B) = 0 ∧
      (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)) := by
  have hrk0 : ∀ X : Set (Fin 2), (Matroid.loopyOn (univ : Set (Fin 2))).rk X = 0 := fun X ↦ by
    rw [← Matroid.unifOn_zero, Matroid.unifOn_rk_eq finite_univ]
    simp
  refine ⟨Finset.singleton_nonempty ∅, ?_, ?_, rfl, ?_, singleton_nonempty 0,
    singleton_nonempty 1, disjoint_singleton.mpr (by decide),
    hrk0 _, hrk0 _, hrk0 _, ⟨by rw [hrk0, hrk0], by rw [hrk0, hrk0]⟩⟩
  · simpa using isLowerSet_powerset (∅ : Finset (Fin 2))
  · intro X hX Y hY hcond
    rw [Finset.mem_singleton] at hX hY
    subst hX hY
    rcases hcond with ⟨hXne, -⟩ | hlt
    · exact (Finset.not_nonempty_empty hXne).elim
    · simp at hlt
  · intro I
    simp

/-- Sharpness witness for the `1 ≤ M.rk A` guard in `HasNoDisjointGenerators`: no matroid
`M : Matroid (Fin 2)` with `M.E = Set.univ` whose independent finsets are `{∅}` can forbid
`M.rk A = M.rk B = M.rk (A ∪ B)` across all nonempty disjoint subsets `A, B ⊆ M.E`. -/
theorem not_exists_univ_indep_singleton_empty_no_disjoint_rk_eq :
    ¬ ∃ M : Matroid (Fin 2), M.E = univ ∧
      (∀ I : Finset (Fin 2), I ∈ ({∅} : Finset (Finset (Fin 2))) ↔ M.Indep (I : Set (Fin 2))) ∧
      ∀ A B : Set (Fin 2), A ⊆ M.E → B ⊆ M.E → A.Nonempty → B.Nonempty → Disjoint A B →
        ¬ (M.rk A = M.rk B ∧ M.rk B = M.rk (A ∪ B)) := by
  rintro ⟨M, hE, hind, hfor⟩
  have hrk_zero : ∀ X : Set (Fin 2), M.rk X = 0 := by
    intro X
    obtain ⟨I, hI⟩ := M.exists_isBasis' X
    let Ifin : Finset (Fin 2) := I.toFinite.toFinset
    have hI_mem : Ifin ∈ ({∅} : Finset (Finset (Fin 2))) :=
      (hind Ifin).mpr (by simpa [Ifin, I.toFinite.coe_toFinset] using hI.indep)
    have hI_empty : I = ∅ := by
      have htf : Ifin = ∅ := Finset.mem_singleton.mp hI_mem
      rw [← I.toFinite.coe_toFinset]
      exact congrArg (fun S : Finset (Fin 2) ↦ (S : Set (Fin 2))) htf |>.trans Finset.coe_empty
    rw [hI.rk_eq_ncard, hI_empty, ncard_empty]
  exact hfor {0} {1} (by simp [hE]) (by simp [hE]) (singleton_nonempty 0) (singleton_nonempty 1)
    (disjoint_singleton.mpr (by decide)) ⟨by simp [hrk_zero], by simp [hrk_zero]⟩

end SharpnessWitnesses

section UniformBenchmarks

/-- Every canonical uniform matroid `Matroid.unif k n` with `1 ≤ k` is loopless. -/
theorem unif_loopless {k n : ℕ} (hk : 1 ≤ k) : (Matroid.unif k n).Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e _
  rw [← Matroid.indep_singleton, Matroid.unif_indep_iff, encard_singleton]
  exact Nat.cast_le.mpr hk

/-- Positive uniform-matroid benchmark: `Matroid.unif 2 3` ($U_{2,3}$) satisfies
`HasNoDisjointGenerators`. -/
theorem hasNoDisjointGenerators_unif_two_three :
    HasNoDisjointGenerators (Matroid.unif 2 3) := by
  intro A B _ _ hdisj hrkA ⟨hrkAB, hrkBU⟩
  simp only [Matroid.unif_rk_eq] at hrkA hrkAB hrkBU
  have hunion : (A ∪ B).ncard = A.ncard + B.ncard := ncard_union_eq hdisj A.toFinite B.toFinite
  have hle3 : A.ncard + B.ncard ≤ 3 := by
    rw [← hunion]
    have hle := ncard_le_ncard (subset_univ (A ∪ B)) finite_univ
    simpa using hle
  rw [hunion] at hrkBU
  omega

/-- The independent-set family of $U_{2,3}$ (`Matroid.unif 2 3`) is atomic. -/
theorem isAtomicFamily_indepFinset_unif_two_three :
    IsAtomicFamily (indepFinset (Matroid.unif 2 3)) :=
  (isAtomicFamily_indepFinset_iff (Matroid.unif_ground 2 3)).mpr (unif_loopless (by decide))

/-- The independent-set family of $U_{2,3}$ (`Matroid.unif 2 3`) satisfies
`HasMatroidSizeExchange`. -/
theorem hasMatroidSizeExchange_indepFinset_unif_two_three :
    HasMatroidSizeExchange (indepFinset (Matroid.unif 2 3)) :=
  (hasMatroidSizeExchange_indepFinset_iff (Matroid.unif 2 3)).mpr
    hasNoDisjointGenerators_unif_two_three

/-- The independent-set family of $U_{2,3}$ has set-system rank `2`. -/
theorem setSystemRank_indepFinset_unif_two_three :
    setSystemRank (indepFinset (Matroid.unif 2 3)) = 2 := by
  rw [setSystemRank_indepFinset, Matroid.unif_rank_eq]
  decide

/-- The independent-set family of $U_{2,3}$ has cardinality `7` (all proper subsets of `Fin 3`). -/
@[simp]
theorem card_indepFinset_unif_two_three :
    #(indepFinset (Matroid.unif 2 3)) = 7 := by
  have heq : indepFinset (Matroid.unif 2 3) = Finset.univ.erase Finset.univ := by
    ext I
    have hcard_enc : (I : Set (Fin 3)).encard = (#I : ℕ∞) := by
      rw [← I.finite_toSet.cast_ncard_eq, ncard_coe_finset]
    simp only [mem_indepFinset_iff, Matroid.unif_indep_iff, hcard_enc, Nat.cast_le,
      Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    refine ⟨fun hle hI ↦ ?_, fun hne ↦ ?_⟩
    · subst hI
      revert hle
      decide
    · have hlt : #I < #(Finset.univ : Finset (Fin 3)) :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hne⟩)
      have huniv : #(Finset.univ : Finset (Fin 3)) = 3 := by decide
      omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

/-- The independent-set family of $U_{2,3}$ does not satisfy bilateral disjoint exchange. -/
theorem not_hasBilateralExchange_indepFinset_unif_two_three :
    ¬ HasBilateralExchange (indepFinset (Matroid.unif 2 3)) := by
  intro hbi
  have hcard := card_eq_two_pow_of_isAtomicFamily_of_hasBilateralExchange
    isAtomicFamily_indepFinset_unif_two_three hbi
  rw [card_indepFinset_unif_two_three, Fintype.card_fin] at hcard
  omega

/-- Combined intended-domain positive benchmark for $U_{2,3}$ (`Matroid.unif 2 3`): its
independent-set family is atomic, downward closed, proper (`#ℱ = 7 < 8`, rank `2`), satisfies
`HasMatroidSizeExchange` while failing `HasBilateralExchange`, and `Matroid.unif 2 3` satisfies
`HasNoDisjointGenerators`. -/
theorem unif_two_three_benchmark :
    let ℱ := indepFinset (Matroid.unif 2 3)
    IsAtomicFamily ℱ ∧ IsLowerSet (ℱ : Set (Finset (Fin 3))) ∧
      HasMatroidSizeExchange ℱ ∧ ¬ HasBilateralExchange ℱ ∧
      #ℱ = 7 ∧ setSystemRank ℱ = 2 ∧ HasNoDisjointGenerators (Matroid.unif 2 3) :=
  ⟨isAtomicFamily_indepFinset_unif_two_three,
    isLowerSet_indepFinset (Matroid.unif 2 3),
    hasMatroidSizeExchange_indepFinset_unif_two_three,
    not_hasBilateralExchange_indepFinset_unif_two_three,
    card_indepFinset_unif_two_three,
    setSystemRank_indepFinset_unif_two_three,
    hasNoDisjointGenerators_unif_two_three⟩

/-- `Matroid.unif 2 4` ($U_{2,4}$) is loopless. -/
theorem loopless_unif_two_four : (Matroid.unif 2 4).Loopless :=
  unif_loopless (by decide)

/-- In $U_{2,4}$ (`Matroid.unif 2 4`), the disjoint subsets `A = {0, 1}` and `B = {2, 3}` are
nonempty and both generate the full matroid of rank `2` (`rk A = rk B = rk (A ∪ B) = 2`). -/
theorem unif_two_four_disjoint_rk_eq :
    let A : Set (Fin 4) := ({0, 1} : Finset (Fin 4))
    let B : Set (Fin 4) := ({2, 3} : Finset (Fin 4))
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (Matroid.unif 2 4).rk A = 2 ∧ (Matroid.unif 2 4).rk B = 2 ∧
      (Matroid.unif 2 4).rk (A ∪ B) = 2 := by
  let A₀ : Finset (Fin 4) := {0, 1}
  let B₀ : Finset (Fin 4) := {2, 3}
  have hdisj : Disjoint (A₀ : Set (Fin 4)) (B₀ : Set (Fin 4)) :=
    Finset.disjoint_coe.mpr (by decide)
  have hA_card : (A₀ : Set (Fin 4)).ncard = 2 := by rw [ncard_coe_finset]; decide
  have hB_card : (B₀ : Set (Fin 4)).ncard = 2 := by rw [ncard_coe_finset]; decide
  have hAB_card : ((A₀ : Set (Fin 4)) ∪ (B₀ : Set (Fin 4))).ncard = 4 := by
    rw [ncard_union_eq hdisj A₀.finite_toSet B₀.finite_toSet, hA_card, hB_card]
  refine ⟨by simp, by simp, hdisj, ?_, ?_, ?_⟩
  · rw [Matroid.unif_rk_eq, hA_card]; decide
  · rw [Matroid.unif_rk_eq, hB_card]; decide
  · rw [Matroid.unif_rk_eq, hAB_card]; decide

/-- Negative uniform-matroid benchmark: `Matroid.unif 2 4` ($U_{2,4}$) fails
`HasNoDisjointGenerators`. -/
theorem not_hasNoDisjointGenerators_unif_two_four :
    ¬ HasNoDisjointGenerators (Matroid.unif 2 4) := by
  intro hno
  obtain ⟨_, _, hdisj, hrkA, hrkB, hrkAB⟩ := unif_two_four_disjoint_rk_eq
  exact hno (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
    (({2, 3} : Finset (Fin 4)) : Set (Fin 4))
    (subset_univ _) (subset_univ _) hdisj (by omega) ⟨by omega, by omega⟩

/-- The independent-set family of $U_{2,4}$ (`Matroid.unif 2 4`) fails
`HasMatroidSizeExchange`. -/
theorem not_hasMatroidSizeExchange_indepFinset_unif_two_four :
    ¬ HasMatroidSizeExchange (indepFinset (Matroid.unif 2 4)) := by
  rw [hasMatroidSizeExchange_indepFinset_iff]
  exact not_hasNoDisjointGenerators_unif_two_four

/-- Combined negative matroid benchmark for $U_{2,4}$ (`Matroid.unif 2 4`): it is a loopless
matroid whose independent-set family is atomic and downward closed, yet fails both
`HasMatroidSizeExchange` and `HasNoDisjointGenerators`. -/
theorem unif_two_four_benchmark :
    (Matroid.unif 2 4).Loopless ∧ IsAtomicFamily (indepFinset (Matroid.unif 2 4)) ∧
      IsLowerSet (indepFinset (Matroid.unif 2 4) : Set (Finset (Fin 4))) ∧
      ¬ HasMatroidSizeExchange (indepFinset (Matroid.unif 2 4)) ∧
      ¬ HasNoDisjointGenerators (Matroid.unif 2 4) :=
  ⟨loopless_unif_two_four,
    (isAtomicFamily_indepFinset_iff (Matroid.unif_ground 2 4)).mpr loopless_unif_two_four,
    isLowerSet_indepFinset (Matroid.unif 2 4),
    not_hasMatroidSizeExchange_indepFinset_unif_two_four,
    not_hasNoDisjointGenerators_unif_two_four⟩

end UniformBenchmarks

end Papers.arxiv_2103_14358
