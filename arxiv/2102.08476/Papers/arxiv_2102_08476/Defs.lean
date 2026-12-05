module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Maximum Coverage and Maximum Unique Coverage

This module defines the combinatorial objects, parameters, and streaming specifications from
Section 2.1 of McGregor, Tench, and Vu, *Maximum Coverage in the Data Stream Model: Parameterized
and Generalized* (`arXiv:2102.08476`, `main.tex`, Section 2.1, lines 207–220).

## Main definitions

* `Papers.arxiv_2102_08476.covered`: elements covered by at least one set in a collection `C`
  (written `\psi(C)` in the paper).
* `Papers.arxiv_2102_08476.uniquelyCovered`: elements covered by exactly one set in `C`
  (written `\tilde{\psi}(C)` in the paper).
* `Papers.arxiv_2102_08476.maxCoverage`, `Papers.arxiv_2102_08476.maxUniqueCoverage`: optimal
  coverage `f(C)` and unique coverage `g(C)` achievable by at most `k` sets from `C`.
* `Papers.arxiv_2102_08476.indexedCovered`, `Papers.arxiv_2102_08476.indexedUniquelyCovered`:
  indexed-family counterparts avoiding collisions under universe subsampling.
* `Papers.arxiv_2102_08476.maxSetSize`, `Papers.arxiv_2102_08476.maxMultiplicity`: maximum set
  size `d` and maximum element multiplicity `r`.
* `Papers.arxiv_2102_08476.StreamUpdate`, `Papers.arxiv_2102_08476.activeSets`: insert-delete
  (turnstile) stream model over sets.
* `Papers.arxiv_2102_08476.MaxCoverageApproxRel`,
  `Papers.arxiv_2102_08476.MaxUniqueCoverageApproxRel`,
  `Papers.arxiv_2102_08476.ParamSetCoverRel`: streaming approximation relations on
  `Cslib.Streaming` (with indexed list-lookup helpers `getD_eq_getElem_of_lt` and
  `getD_eq_default_of_le` used across stream subcollection proofs).

## Main results

* `Papers.arxiv_2102_08476.uniquelyCovered_subset_covered`,
  `Papers.arxiv_2102_08476.maxUniqueCoverage_le_maxCoverage`: unique coverage never exceeds
  ordinary coverage.
* `Papers.arxiv_2102_08476.card_uniquelyCovered_insert_le`: adding a set `S` increases unique
  coverage by at most `#S`.
* `Papers.arxiv_2102_08476.indexedMaxCoverage_eq_maxCoverage_image`,
  `Papers.arxiv_2102_08476.indexedMaxUniqueCoverage_eq_maxUniqueCoverage_image`: duplicate sets in
  an indexed family never improve optimal coverage or unique coverage.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Streaming

section SetCollections

variable {α : Type*}

/-- Subcollections of `M` of cardinality at most `k`. -/
def feasibleCollections (k : ℕ) (M : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  M.powerset.filter fun C => C.card ≤ k

theorem mem_feasibleCollections {k : ℕ} {M C : Finset (Finset α)} :
    C ∈ feasibleCollections k M ↔ C ⊆ M ∧ C.card ≤ k := by
  simp [feasibleCollections]

theorem empty_mem_feasibleCollections (k : ℕ) (M : Finset (Finset α)) :
    ∅ ∈ feasibleCollections k M := by
  simp [feasibleCollections]

/-- Maximum cardinality `d = max_{S ∈ M} |S|` of a set in `M`. -/
def maxSetSize (M : Finset (Finset α)) : ℕ :=
  M.sup Finset.card

theorem card_le_maxSetSize {M : Finset (Finset α)} {S : Finset α} (hS : S ∈ M) :
    S.card ≤ maxSetSize M :=
  le_sup (f := Finset.card) hS

variable [DecidableEq α]

/-- The set of elements covered by at least one set in a collection `C` (`\psi(C)`). -/
def covered (C : Finset (Finset α)) : Finset α :=
  C.biUnion id

/-- The multiplicity of an element `x` in a collection of sets `C`: the number of sets in `C`
containing `x`. -/
def multiplicity (C : Finset (Finset α)) (x : α) : ℕ :=
  (C.filter fun S => x ∈ S).card

/-- The set of elements uniquely covered by a collection `C`, i.e., appearing in exactly one set
of `C` (`\tilde{\psi}(C)`). -/
def uniquelyCovered (C : Finset (Finset α)) : Finset α :=
  (covered C).filter fun x => multiplicity C x = 1

/-- Membership in `covered C`. -/
@[simp]
theorem mem_covered {C : Finset (Finset α)} {x : α} :
    x ∈ covered C ↔ ∃ S ∈ C, x ∈ S := by
  simp [covered]

/-- Membership in `uniquelyCovered C`. -/
theorem mem_uniquelyCovered {C : Finset (Finset α)} {x : α} :
    x ∈ uniquelyCovered C ↔ multiplicity C x = 1 := by
  simp only [uniquelyCovered, mem_filter, mem_covered, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < (C.filter fun S => x ∈ S).card := by rw [← multiplicity]; omega
  obtain ⟨S, hS⟩ := card_pos.mp hpos
  exact ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩

/-- Membership in `uniquelyCovered C` as unique existence of a containing set. -/
theorem mem_uniquelyCovered_iff_existsUnique {C : Finset (Finset α)} {x : α} :
    x ∈ uniquelyCovered C ↔ ∃! S, S ∈ C ∧ x ∈ S := by
  rw [mem_uniquelyCovered, multiplicity, card_eq_one]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_, fun T hT => ?_⟩
    · have hmem : S ∈ C.filter fun U => x ∈ U := hS ▸ mem_singleton_self S
      exact mem_filter.mp hmem
    · have hmem : T ∈ C.filter fun U => x ∈ U := mem_filter.mpr hT
      rw [hS, mem_singleton] at hmem
      exact hmem
  · rintro ⟨S, hS, huniq⟩
    refine ⟨S, ext fun T => ?_⟩
    simp only [mem_filter, mem_singleton]
    exact ⟨huniq T, fun h => h ▸ hS⟩

@[simp]
theorem covered_empty : covered (∅ : Finset (Finset α)) = ∅ := by
  simp [covered]

@[simp]
theorem uniquelyCovered_empty : uniquelyCovered (∅ : Finset (Finset α)) = ∅ := by
  simp [uniquelyCovered]

@[simp]
theorem covered_singleton (S : Finset α) : covered ({S} : Finset (Finset α)) = S := by
  simp [covered]

@[simp]
theorem uniquelyCovered_singleton (S : Finset α) :
    uniquelyCovered ({S} : Finset (Finset α)) = S := by
  ext x
  rw [mem_uniquelyCovered_iff_existsUnique]
  constructor
  · rintro ⟨T, ⟨hT, hx⟩, -⟩
    rwa [mem_singleton.mp hT] at hx
  · intro hx
    exact ⟨S, ⟨mem_singleton_self S, hx⟩, fun T ⟨hT, _⟩ => mem_singleton.mp hT⟩

theorem covered_insert (S : Finset α) (C : Finset (Finset α)) :
    covered (insert S C) = S ∪ covered C := by
  simp [covered]

theorem covered_union (C₁ C₂ : Finset (Finset α)) :
    covered (C₁ ∪ C₂) = covered C₁ ∪ covered C₂ := by
  ext x
  simp only [mem_covered, mem_union]
  constructor
  · rintro ⟨S, hS | hS, hx⟩
    · exact Or.inl ⟨S, hS, hx⟩
    · exact Or.inr ⟨S, hS, hx⟩
  · rintro (⟨S, hS, hx⟩ | ⟨S, hS, hx⟩)
    · exact ⟨S, Or.inl hS, hx⟩
    · exact ⟨S, Or.inr hS, hx⟩

@[gcongr]
theorem covered_mono {C₁ C₂ : Finset (Finset α)} (h : C₁ ⊆ C₂) :
    covered C₁ ⊆ covered C₂ := by
  intro x hx
  obtain ⟨S, hS, hxS⟩ := mem_covered.mp hx
  exact mem_covered.mpr ⟨S, h hS, hxS⟩

theorem uniquelyCovered_subset_covered (C : Finset (Finset α)) :
    uniquelyCovered C ⊆ covered C :=
  filter_subset _ _

theorem card_uniquelyCovered_le_card_covered (C : Finset (Finset α)) :
    (uniquelyCovered C).card ≤ (covered C).card :=
  card_le_card (uniquelyCovered_subset_covered C)

theorem card_covered_le_sum_card (C : Finset (Finset α)) :
    (covered C).card ≤ ∑ S ∈ C, S.card :=
  card_biUnion_le

theorem multiplicity_eq_zero_of_notMem_covered {C : Finset (Finset α)} {x : α}
    (hx : x ∉ covered C) : multiplicity C x = 0 := by
  rw [multiplicity, card_eq_zero, filter_eq_empty_iff]
  intro S hS hxS
  exact hx (mem_covered.mpr ⟨S, hS, hxS⟩)

theorem multiplicity_eq_card_filter (C : Finset (Finset α)) (x : α) :
    multiplicity C x = (C.filter fun S => x ∈ S).card := by
  rw [multiplicity]

theorem multiplicity_insert_of_notMem {C : Finset (Finset α)} {S : Finset α} (hS : S ∉ C) (x : α) :
    multiplicity (insert S C) x = multiplicity C x + if x ∈ S then 1 else 0 := by
  simp only [multiplicity, filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (fun h => hS (mem_filter.mp h).1)]
  · rfl

theorem multiplicity_union_of_disjoint {C₁ C₂ : Finset (Finset α)} (hd : Disjoint C₁ C₂) (x : α) :
    multiplicity (C₁ ∪ C₂) x = multiplicity C₁ x + multiplicity C₂ x := by
  simp only [multiplicity, filter_union]
  exact card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))

/-- Adding a set `S` to a collection `C` can increase the number of uniquely covered elements by at
most `#S`. -/
theorem card_uniquelyCovered_insert_le (C : Finset (Finset α)) (S : Finset α) :
    (uniquelyCovered (insert S C)).card ≤ (uniquelyCovered C).card + S.card := by
  have hsub : uniquelyCovered (insert S C) ⊆ uniquelyCovered C ∪ S := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact mem_union_right _ hxS
    · refine mem_union_left _ ?_
      by_cases hSC : S ∈ C
      · rwa [insert_eq_of_mem hSC] at hx
      · rw [mem_uniquelyCovered] at hx ⊢
        rw [multiplicity_insert_of_notMem hSC, ite_eq_right hxS, add_zero] at hx
        exact hx
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Adding a collection `D` to `C` increases unique coverage by at most `∑ S ∈ D, #S`. -/
theorem card_uniquelyCovered_union_le (C D : Finset (Finset α)) :
    (uniquelyCovered (C ∪ D)).card ≤ (uniquelyCovered C).card + ∑ S ∈ D, S.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert S D hSD ih =>
    rw [union_insert, sum_insert hSD]
    calc (uniquelyCovered (insert S (C ∪ D))).card
        ≤ (uniquelyCovered (C ∪ D)).card + S.card := card_uniquelyCovered_insert_le _ _
      _ ≤ (uniquelyCovered C).card + ∑ T ∈ D, T.card + S.card := by linarith
      _ = (uniquelyCovered C).card + (S.card + ∑ T ∈ D, T.card) := by ring

/-- Adding a set `S` disjoint from `covered C` increases coverage by `#S`. -/
theorem card_covered_insert_of_disjoint {C : Finset (Finset α)} {S : Finset α}
    (hdisj : Disjoint S (covered C)) :
    (covered (insert S C)).card = (covered C).card + S.card := by
  rw [covered_insert, card_union_of_disjoint hdisj, add_comm]

/-- Adding a set `S` disjoint from `covered C` increases unique coverage by `#S`. -/
theorem card_uniquelyCovered_insert_of_disjoint {C : Finset (Finset α)} {S : Finset α}
    (hdisj : Disjoint S (covered C)) :
    (uniquelyCovered (insert S C)).card = (uniquelyCovered C).card + S.card := by
  by_cases hS : S = ∅
  · subst hS
    have heq : uniquelyCovered (insert (∅ : Finset α) C) = uniquelyCovered C := by
      ext x
      simp only [mem_uniquelyCovered, multiplicity]
      have hfil : ((insert (∅ : Finset α) C).filter fun T => x ∈ T) = C.filter fun T => x ∈ T := by
        ext T
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hT, hx⟩
          · exact (notMem_empty x hx).elim
          · exact ⟨hT, hx⟩
        · rintro ⟨hT, hx⟩
          exact ⟨Or.inr hT, hx⟩
      rw [hfil]
    simp [heq]
  · have hSnotC : S ∉ C := by
      intro hSC
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hS
      exact disjoint_left.mp hdisj hx (mem_covered.mpr ⟨S, hSC, hx⟩)
    have heq : uniquelyCovered (insert S C) = uniquelyCovered C ∪ S := by
      ext x
      rw [mem_uniquelyCovered, mem_union, mem_uniquelyCovered,
        multiplicity_insert_of_notMem hSnotC]
      by_cases hxS : x ∈ S
      · have hnot : x ∉ covered C := disjoint_left.mp hdisj hxS
        simp [hxS, multiplicity_eq_zero_of_notMem_covered hnot]
      · simp [hxS]
    rw [heq, card_union_of_disjoint]
    exact hdisj.symm.mono_left (uniquelyCovered_subset_covered C)

/-- Removing the empty set from a collection changes neither `covered` nor `uniquelyCovered`. -/
theorem covered_erase_empty (C : Finset (Finset α)) :
    covered (C.erase ∅) = covered C := by
  ext x
  simp only [mem_covered, mem_erase]
  constructor
  · rintro ⟨S, ⟨_, hS⟩, hx⟩
    exact ⟨S, hS, hx⟩
  · rintro ⟨S, hS, hx⟩
    exact ⟨S, ⟨ne_empty_of_mem hx, hS⟩, hx⟩

theorem uniquelyCovered_erase_empty (C : Finset (Finset α)) :
    uniquelyCovered (C.erase ∅) = uniquelyCovered C := by
  ext x
  simp only [mem_uniquelyCovered, multiplicity]
  have hfil : ((C.erase ∅).filter fun S => x ∈ S) = C.filter fun S => x ∈ S := by
    ext S
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hS⟩, hx⟩ => ⟨hS, hx⟩, fun ⟨hS, hx⟩ => ⟨⟨ne_empty_of_mem hx, hS⟩, hx⟩⟩
  rw [hfil]

/-- Every element uniquely covered by `C₁ ∪ C₂` is uniquely covered by at least one of `C₁` or
`C₂`. -/
theorem uniquelyCovered_union_subset (C₁ C₂ : Finset (Finset α)) :
    uniquelyCovered (C₁ ∪ C₂) ⊆ uniquelyCovered C₁ ∪ uniquelyCovered C₂ := by
  intro x hx
  obtain ⟨S, ⟨hS, hxS⟩, huniq⟩ := mem_uniquelyCovered_iff_existsUnique.mp hx
  rcases mem_union.mp hS with h1 | h2
  · refine mem_union_left _ (mem_uniquelyCovered_iff_existsUnique.mpr ⟨S, ⟨h1, hxS⟩, ?_⟩)
    intro T ⟨hT, hxT⟩
    exact huniq T ⟨mem_union_left _ hT, hxT⟩
  · refine mem_union_right _ (mem_uniquelyCovered_iff_existsUnique.mpr ⟨S, ⟨h2, hxS⟩, ?_⟩)
    intro T ⟨hT, hxT⟩
    exact huniq T ⟨mem_union_right _ hT, hxT⟩

/-- Pointwise unique-coverage lower bound for a union of two collections: an element uniquely
covered in `C₁` or `C₂` stays uniquely covered in `C₁ ∪ C₂` unless it lies in `covered C₁ ∩
covered C₂`. -/
theorem card_uniquelyCovered_union_ge (C₁ C₂ : Finset (Finset α)) :
    (uniquelyCovered C₁).card + (uniquelyCovered C₂).card ≤
      (uniquelyCovered (C₁ ∪ C₂)).card + 2 * (covered C₁ ∩ covered C₂).card := by
  have h1 : uniquelyCovered C₁ \ (covered C₁ ∩ covered C₂) ⊆ uniquelyCovered (C₁ ∪ C₂) := by
    intro x hx
    obtain ⟨hx1, hnot⟩ := mem_sdiff.mp hx
    have hxnot2 : x ∉ covered C₂ := fun hx2 =>
      hnot (mem_inter.mpr ⟨uniquelyCovered_subset_covered C₁ hx1, hx2⟩)
    obtain ⟨S, ⟨hS, hxS⟩, huniq⟩ := mem_uniquelyCovered_iff_existsUnique.mp hx1
    refine mem_uniquelyCovered_iff_existsUnique.mpr ⟨S, ⟨mem_union_left _ hS, hxS⟩, ?_⟩
    intro T ⟨hT, hxT⟩
    rcases mem_union.mp hT with hT1 | hT2
    · exact huniq T ⟨hT1, hxT⟩
    · exact (hxnot2 (mem_covered.mpr ⟨T, hT2, hxT⟩)).elim
  have h2 : uniquelyCovered C₂ \ (covered C₁ ∩ covered C₂) ⊆ uniquelyCovered (C₁ ∪ C₂) := by
    intro x hx
    obtain ⟨hx2, hnot⟩ := mem_sdiff.mp hx
    have hxnot1 : x ∉ covered C₁ := fun hx1 =>
      hnot (mem_inter.mpr ⟨hx1, uniquelyCovered_subset_covered C₂ hx2⟩)
    obtain ⟨S, ⟨hS, hxS⟩, huniq⟩ := mem_uniquelyCovered_iff_existsUnique.mp hx2
    refine mem_uniquelyCovered_iff_existsUnique.mpr ⟨S, ⟨mem_union_right _ hS, hxS⟩, ?_⟩
    intro T ⟨hT, hxT⟩
    rcases mem_union.mp hT with hT1 | hT2
    · exact (hxnot1 (mem_covered.mpr ⟨T, hT1, hxT⟩)).elim
    · exact huniq T ⟨hT2, hxT⟩
  have hdisj : Disjoint (uniquelyCovered C₁ \ (covered C₁ ∩ covered C₂))
      (uniquelyCovered C₂ \ (covered C₁ ∩ covered C₂)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_inter.mpr
      ⟨uniquelyCovered_subset_covered C₁ (mem_sdiff.mp hx1).1,
       uniquelyCovered_subset_covered C₂ (mem_sdiff.mp hx2).1⟩)
  have hsub : (uniquelyCovered C₁ \ (covered C₁ ∩ covered C₂)) ∪
      (uniquelyCovered C₂ \ (covered C₁ ∩ covered C₂)) ⊆ uniquelyCovered (C₁ ∪ C₂) :=
    union_subset h1 h2
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hcard
  have hc1 := card_sdiff_add_card_inter (uniquelyCovered C₁) (covered C₁ ∩ covered C₂)
  have hc2 := card_sdiff_add_card_inter (uniquelyCovered C₂) (covered C₁ ∩ covered C₂)
  have hi1 : (uniquelyCovered C₁ ∩ (covered C₁ ∩ covered C₂)).card ≤
      (covered C₁ ∩ covered C₂).card := card_le_card inter_subset_right
  have hi2 : (uniquelyCovered C₂ ∩ (covered C₁ ∩ covered C₂)).card ≤
      (covered C₁ ∩ covered C₂).card := card_le_card inter_subset_right
  omega

/-- The optimal `Max Coverage` value `f_k(M)`: maximum number of elements covered by at most `k`
sets from `M`. -/
def maxCoverage (k : ℕ) (M : Finset (Finset α)) : ℕ :=
  (feasibleCollections k M).sup fun C => (covered C).card

/-- The optimal `Max Unique Coverage` value `g_k(M)`: maximum number of elements uniquely covered
by at most `k` sets from `M`. -/
def maxUniqueCoverage (k : ℕ) (M : Finset (Finset α)) : ℕ :=
  (feasibleCollections k M).sup fun C => (uniquelyCovered C).card

theorem card_covered_le_maxCoverage {k : ℕ} {M C : Finset (Finset α)}
    (hCM : C ⊆ M) (hCk : C.card ≤ k) :
    (covered C).card ≤ maxCoverage k M :=
  le_sup (f := fun D => (covered D).card) (mem_feasibleCollections.mpr ⟨hCM, hCk⟩)

theorem card_uniquelyCovered_le_maxUniqueCoverage {k : ℕ} {M C : Finset (Finset α)}
    (hCM : C ⊆ M) (hCk : C.card ≤ k) :
    (uniquelyCovered C).card ≤ maxUniqueCoverage k M :=
  le_sup (f := fun D => (uniquelyCovered D).card) (mem_feasibleCollections.mpr ⟨hCM, hCk⟩)

theorem exists_opt_maxCoverage (k : ℕ) (M : Finset (Finset α)) :
    ∃ C, C ⊆ M ∧ C.card ≤ k ∧ (covered C).card = maxCoverage k M := by
  obtain ⟨C, hC, hEq⟩ := exists_mem_eq_sup (feasibleCollections k M)
    ⟨∅, empty_mem_feasibleCollections k M⟩ (fun D => (covered D).card)
  obtain ⟨hCM, hCk⟩ := mem_feasibleCollections.mp hC
  exact ⟨C, hCM, hCk, hEq.symm⟩

theorem exists_opt_maxUniqueCoverage (k : ℕ) (M : Finset (Finset α)) :
    ∃ C, C ⊆ M ∧ C.card ≤ k ∧ (uniquelyCovered C).card = maxUniqueCoverage k M := by
  obtain ⟨C, hC, hEq⟩ := exists_mem_eq_sup (feasibleCollections k M)
    ⟨∅, empty_mem_feasibleCollections k M⟩ (fun D => (uniquelyCovered D).card)
  obtain ⟨hCM, hCk⟩ := mem_feasibleCollections.mp hC
  exact ⟨C, hCM, hCk, hEq.symm⟩

theorem maxUniqueCoverage_le_maxCoverage (k : ℕ) (M : Finset (Finset α)) :
    maxUniqueCoverage k M ≤ maxCoverage k M :=
  Finset.sup_le fun C hC =>
    (card_uniquelyCovered_le_card_covered C).trans
      (le_sup (f := fun D => (covered D).card) hC)

@[gcongr]
theorem maxCoverage_mono {k : ℕ} {M₁ M₂ : Finset (Finset α)} (h : M₁ ⊆ M₂) :
    maxCoverage k M₁ ≤ maxCoverage k M₂ :=
  Finset.sup_le fun _ hC => by
    obtain ⟨hCM, hCk⟩ := mem_feasibleCollections.mp hC
    exact card_covered_le_maxCoverage (hCM.trans h) hCk

@[gcongr]
theorem maxUniqueCoverage_mono {k : ℕ} {M₁ M₂ : Finset (Finset α)} (h : M₁ ⊆ M₂) :
    maxUniqueCoverage k M₁ ≤ maxUniqueCoverage k M₂ :=
  Finset.sup_le fun _ hC => by
    obtain ⟨hCM, hCk⟩ := mem_feasibleCollections.mp hC
    exact card_uniquelyCovered_le_maxUniqueCoverage (hCM.trans h) hCk

theorem card_le_maxUniqueCoverage_of_mem {k : ℕ} (hk : 1 ≤ k) {M : Finset (Finset α)}
    {S : Finset α} (hS : S ∈ M) : S.card ≤ maxUniqueCoverage k M := by
  have h := card_uniquelyCovered_le_maxUniqueCoverage (k := k) (M := M) (C := {S})
    (singleton_subset_iff.mpr hS) (by simpa using hk)
  simpa only [uniquelyCovered_singleton] using h

theorem card_le_maxCoverage_of_mem {k : ℕ} (hk : 1 ≤ k) {M : Finset (Finset α)}
    {S : Finset α} (hS : S ∈ M) : S.card ≤ maxCoverage k M :=
  (card_le_maxUniqueCoverage_of_mem hk hS).trans (maxUniqueCoverage_le_maxCoverage k M)

/-- Maximum multiplicity `r = max_x |{S ∈ M : x ∈ S}|` of an element in `M`. -/
def maxMultiplicity (M : Finset (Finset α)) : ℕ :=
  (covered M).sup (multiplicity M)

theorem multiplicity_le_maxMultiplicity (M : Finset (Finset α)) (x : α) :
    multiplicity M x ≤ maxMultiplicity M := by
  by_cases hx : x ∈ covered M
  · exact le_sup (f := multiplicity M) hx
  · rw [multiplicity_eq_zero_of_notMem_covered hx]
    exact Nat.zero_le _

/-- Sum of intersection sizes of `S` with all other sets in `K` is at most `(r - 1) * #S` when
every element appears in at most `r` sets of `K`. -/
theorem sum_card_inter_erase_le {K : Finset (Finset α)} {r : ℕ}
    (hr : ∀ x, multiplicity K x ≤ r) {S : Finset α} (hS : S ∈ K) :
    ∑ T ∈ K.erase S, (S ∩ T).card ≤ (r - 1) * S.card := by
  have hswap : ∑ T ∈ K.erase S, (S ∩ T).card =
      ∑ x ∈ S, ((K.erase S).filter fun T => x ∈ T).card := by
    have h1 : ∀ T ∈ K.erase S, (S ∩ T).card = ∑ x ∈ S, if x ∈ T then 1 else 0 := by
      intro T _
      rw [← sum_filter, card_eq_sum_ones]
      rfl
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, Nat.cast_id]
  rw [hswap]
  calc ∑ x ∈ S, ((K.erase S).filter fun T => x ∈ T).card
      ≤ ∑ _x ∈ S, (r - 1) := by
        refine sum_le_sum fun x hx => ?_
        have hmem : S ∈ K.filter fun T => x ∈ T := mem_filter.mpr ⟨hS, hx⟩
        have hfil : (K.erase S).filter (fun T => x ∈ T) = (K.filter fun T => x ∈ T).erase S := by
          ext T
          simp only [mem_filter, mem_erase]
          tauto
        rw [hfil, card_erase_of_mem hmem]
        have hle := hr x
        rw [multiplicity] at hle
        omega
    _ = S.card * (r - 1) := by simp
    _ = (r - 1) * S.card := mul_comm _ _

end SetCollections

section IndexedFamilies

variable {ι α : Type*} [DecidableEq α]

/-- Elements covered by an indexed family `S : ι → Finset α` restricted to index set `I`. -/
def indexedCovered (S : ι → Finset α) (I : Finset ι) : Finset α :=
  I.biUnion S

/-- Multiplicity of `x` in an indexed family `S` restricted to index set `I`. -/
def indexedMultiplicity (S : ι → Finset α) (I : Finset ι) (x : α) : ℕ :=
  (I.filter fun i => x ∈ S i).card

/-- Elements uniquely covered by an indexed family `S` restricted to index set `I`. -/
def indexedUniquelyCovered (S : ι → Finset α) (I : Finset ι) : Finset α :=
  (indexedCovered S I).filter fun x => indexedMultiplicity S I x = 1

theorem mem_indexedCovered {S : ι → Finset α} {I : Finset ι} {x : α} :
    x ∈ indexedCovered S I ↔ ∃ i ∈ I, x ∈ S i := by
  simp [indexedCovered]

theorem mem_indexedUniquelyCovered {S : ι → Finset α} {I : Finset ι} {x : α} :
    x ∈ indexedUniquelyCovered S I ↔ indexedMultiplicity S I x = 1 := by
  simp only [indexedUniquelyCovered, mem_filter, mem_indexedCovered, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < (I.filter fun i => x ∈ S i).card := by rw [← indexedMultiplicity]; omega
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

theorem indexedMultiplicity_eq_card_filter (S : ι → Finset α) (I : Finset ι) (x : α) :
    indexedMultiplicity S I x = (I.filter fun i => x ∈ S i).card := by
  rw [indexedMultiplicity]

theorem indexedUniquelyCovered_subset_indexedCovered (S : ι → Finset α) (I : Finset ι) :
    indexedUniquelyCovered S I ⊆ indexedCovered S I :=
  filter_subset _ _

theorem card_indexedCovered_le_sum_card (S : ι → Finset α) (I : Finset ι) :
    (indexedCovered S I).card ≤ ∑ i ∈ I, (S i).card :=
  card_biUnion_le

/-- Deduplicating an indexed subcollection can only preserve or increase the set of uniquely
covered elements. -/
theorem indexedUniquelyCovered_subset_uniquelyCovered_image (S : ι → Finset α) (I : Finset ι) :
    indexedUniquelyCovered S I ⊆ uniquelyCovered (I.image S) := by
  classical
  intro x hx
  rw [mem_indexedUniquelyCovered, indexedMultiplicity, card_eq_one] at hx
  obtain ⟨i, hi⟩ := hx
  have hiI : i ∈ I ∧ x ∈ S i := mem_filter.mp (hi ▸ mem_singleton_self i)
  rw [mem_uniquelyCovered, multiplicity, card_eq_one]
  refine ⟨S i, ?_⟩
  ext T
  simp only [mem_filter, mem_image, mem_singleton]
  constructor
  · rintro ⟨⟨j, hjI, rfl⟩, hxSj⟩
    have hj : j ∈ I.filter fun l => x ∈ S l := mem_filter.mpr ⟨hjI, hxSj⟩
    rw [hi, mem_singleton] at hj
    rw [hj]
  · rintro rfl
    exact ⟨⟨i, hiI.1, rfl⟩, hiI.2⟩

/-- Restricting every set in an indexed family to a subsampled universe `U'` commutes with
`indexedCovered`. -/
theorem indexedCovered_inter (S : ι → Finset α) (I : Finset ι) (U' : Finset α) :
    indexedCovered (fun i => S i ∩ U') I = indexedCovered S I ∩ U' := by
  ext x
  simp only [mem_indexedCovered, mem_inter]
  constructor
  · rintro ⟨i, hi, hxS, hxU⟩
    exact ⟨⟨i, hi, hxS⟩, hxU⟩
  · rintro ⟨⟨i, hi, hxS⟩, hxU⟩
    exact ⟨i, hi, hxS, hxU⟩

/-- Restricting every set in an indexed family to a subsampled universe `U'` commutes with
`indexedUniquelyCovered` (even when distinct sets collide after intersecting with `U'`). -/
theorem indexedUniquelyCovered_inter (S : ι → Finset α) (I : Finset ι) (U' : Finset α) :
    indexedUniquelyCovered (fun i => S i ∩ U') I = indexedUniquelyCovered S I ∩ U' := by
  ext x
  simp only [mem_indexedUniquelyCovered, mem_inter, indexedMultiplicity]
  by_cases hxU : x ∈ U' <;> simp [hxU]

/-- Optimal `Max Coverage` over an indexed family `S` on index domain `Ω`. -/
def indexedMaxCoverage (k : ℕ) (S : ι → Finset α) (Ω : Finset ι) : ℕ :=
  (Ω.powerset.filter fun I => I.card ≤ k).sup fun I => (indexedCovered S I).card

/-- Optimal `Max Unique Coverage` over an indexed family `S` on index domain `Ω`. -/
def indexedMaxUniqueCoverage (k : ℕ) (S : ι → Finset α) (Ω : Finset ι) : ℕ :=
  (Ω.powerset.filter fun I => I.card ≤ k).sup fun I => (indexedUniquelyCovered S I).card

theorem indexedCovered_empty (S : ι → Finset α) : indexedCovered S ∅ = ∅ := by
  simp [indexedCovered]

theorem indexedCovered_singleton (S : ι → Finset α) (i : ι) :
    indexedCovered S {i} = S i := by
  simp [indexedCovered]

theorem indexedUniquelyCovered_empty (S : ι → Finset α) : indexedUniquelyCovered S ∅ = ∅ := by
  simp [indexedUniquelyCovered, indexedCovered]

theorem indexedUniquelyCovered_singleton (S : ι → Finset α) (i : ι) :
    indexedUniquelyCovered S {i} = S i := by
  ext x
  simp only [mem_indexedUniquelyCovered, indexedMultiplicity, filter_singleton]
  by_cases hx : x ∈ S i <;> simp [hx]

theorem indexedMaxCoverage_eq_sup (k : ℕ) (S : ι → Finset α) (Ω : Finset ι) :
    indexedMaxCoverage k S Ω =
      (Ω.powerset.filter fun I => I.card ≤ k).sup fun I => (indexedCovered S I).card := by
  rw [indexedMaxCoverage]

theorem indexedMaxUniqueCoverage_eq_sup (k : ℕ) (S : ι → Finset α) (Ω : Finset ι) :
    indexedMaxUniqueCoverage k S Ω =
      (Ω.powerset.filter fun I => I.card ≤ k).sup fun I => (indexedUniquelyCovered S I).card := by
  rw [indexedMaxUniqueCoverage]

theorem le_indexedMaxCoverage {k : ℕ} {S : ι → Finset α} {Ω I : Finset ι}
    (hIΩ : I ⊆ Ω) (hIk : I.card ≤ k) :
    (indexedCovered S I).card ≤ indexedMaxCoverage k S Ω :=
  le_sup (f := fun J => (indexedCovered S J).card) (mem_filter.mpr ⟨mem_powerset.mpr hIΩ, hIk⟩)

theorem le_indexedMaxUniqueCoverage {k : ℕ} {S : ι → Finset α} {Ω I : Finset ι}
    (hIΩ : I ⊆ Ω) (hIk : I.card ≤ k) :
    (indexedUniquelyCovered S I).card ≤ indexedMaxUniqueCoverage k S Ω :=
  le_sup (f := fun J => (indexedUniquelyCovered S J).card)
    (mem_filter.mpr ⟨mem_powerset.mpr hIΩ, hIk⟩)

theorem indexedMaxCoverage_zero (S : ι → Finset α) (Ω : Finset ι) :
    indexedMaxCoverage 0 S Ω = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun I hI => ?_)
  have hIe : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp hI).2)
  simp [hIe, indexedCovered]

theorem indexedMaxUniqueCoverage_zero (S : ι → Finset α) (Ω : Finset ι) :
    indexedMaxUniqueCoverage 0 S Ω = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun I hI => ?_)
  have hIe : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp hI).2)
  simp [hIe, indexedUniquelyCovered, indexedCovered]

theorem indexedMaxCoverage_le_card [Fintype α] (k : ℕ) (S : ι → Finset α) (Ω : Finset ι) :
    indexedMaxCoverage k S Ω ≤ Fintype.card α :=
  Finset.sup_le fun _ _ => card_le_univ _

theorem indexedMaxUniqueCoverage_le_card [Fintype α] (k : ℕ) (S : ι → Finset α) (Ω : Finset ι) :
    indexedMaxUniqueCoverage k S Ω ≤ Fintype.card α :=
  Finset.sup_le fun _ _ => card_le_univ _

/-- Deduplicating identical sets in an indexed family preserves optimal `Max Coverage`. -/
theorem indexedMaxCoverage_eq_maxCoverage_image (k : ℕ) (S : ι → Finset α) (Ω : Finset ι) :
    indexedMaxCoverage k S Ω = maxCoverage k (Ω.image S) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun I hI => ?_
    obtain ⟨hIΩ, hIk⟩ := mem_filter.mp hI
    rw [mem_powerset] at hIΩ
    have hcov : indexedCovered S I = covered (I.image S) := by
      ext x
      simp only [mem_indexedCovered, mem_covered, mem_image]
      exact ⟨fun ⟨i, hi, hx⟩ => ⟨S i, ⟨i, hi, rfl⟩, hx⟩,
        fun ⟨T, ⟨i, hi, hTi⟩, hx⟩ => ⟨i, hi, hTi ▸ hx⟩⟩
    rw [hcov]
    exact card_covered_le_maxCoverage (image_subset_image hIΩ) (card_image_le.trans hIk)
  · refine Finset.sup_le fun C hC => ?_
    obtain ⟨hCsub, hCk⟩ := mem_feasibleCollections.mp hC
    have hex : ∀ T ∈ C, ∃ i ∈ Ω, S i = T := fun T hT => mem_image.mp (hCsub hT)
    choose f hfΩ hfEq using hex
    let I : Finset ι := C.attach.image fun T => f T.1 T.2
    have hIΩ : I ⊆ Ω := by
      intro i hi
      obtain ⟨T, -, rfl⟩ := mem_image.mp hi
      exact hfΩ T.1 T.2
    have hIk : I.card ≤ k := (card_image_le.trans (by simp)).trans hCk
    have hcov : covered C = indexedCovered S I := by
      ext x
      simp only [mem_covered, mem_indexedCovered, I, mem_image, mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨T, hT, hxT⟩
        exact ⟨f T hT, ⟨T, hT, rfl⟩, (hfEq T hT).symm ▸ hxT⟩
      · rintro ⟨i, ⟨T, hT, rfl⟩, hx⟩
        exact ⟨T, hT, (hfEq T hT) ▸ hx⟩
    rw [hcov]
    exact le_sup (f := fun J => (indexedCovered S J).card)
      (mem_filter.mpr ⟨mem_powerset.mpr hIΩ, hIk⟩)

/-- Deduplicating identical sets in an indexed family never decreases unique coverage, so optimal
`Max Unique Coverage` over an indexed family equals optimal `Max Unique Coverage` over its image
set collection. -/
theorem indexedMaxUniqueCoverage_eq_maxUniqueCoverage_image (k : ℕ) (S : ι → Finset α)
    (Ω : Finset ι) :
    indexedMaxUniqueCoverage k S Ω = maxUniqueCoverage k (Ω.image S) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun I hI => ?_
    obtain ⟨hIΩ, hIk⟩ := mem_filter.mp hI
    rw [mem_powerset] at hIΩ
    have hsub : indexedUniquelyCovered S I ⊆ uniquelyCovered (I.image S) := by
      intro x hx
      rw [mem_indexedUniquelyCovered, indexedMultiplicity, card_eq_one] at hx
      obtain ⟨i, hi⟩ := hx
      have himem : i ∈ I ∧ x ∈ S i := mem_filter.mp (hi ▸ mem_singleton_self i)
      refine mem_uniquelyCovered_iff_existsUnique.mpr
        ⟨S i, ⟨mem_image_of_mem S himem.1, himem.2⟩, ?_⟩
      rintro T ⟨hT, hxT⟩
      obtain ⟨j, hjI, rfl⟩ := mem_image.mp hT
      have hjmem : j ∈ I.filter fun l => x ∈ S l := mem_filter.mpr ⟨hjI, hxT⟩
      rw [hi, mem_singleton] at hjmem
      rw [hjmem]
    exact (card_le_card hsub).trans
      (card_uniquelyCovered_le_maxUniqueCoverage (image_subset_image hIΩ) (card_image_le.trans hIk))
  · refine Finset.sup_le fun C hC => ?_
    obtain ⟨hCsub, hCk⟩ := mem_feasibleCollections.mp hC
    have hex : ∀ T ∈ C, ∃ i ∈ Ω, S i = T := fun T hT => mem_image.mp (hCsub hT)
    choose f hfΩ hfEq using hex
    let I : Finset ι := C.attach.image fun T => f T.1 T.2
    have hIΩ : I ⊆ Ω := by
      intro i hi
      obtain ⟨T, -, rfl⟩ := mem_image.mp hi
      exact hfΩ T.1 T.2
    have hIk : I.card ≤ k := (card_image_le.trans (by simp)).trans hCk
    have hsub : uniquelyCovered C ⊆ indexedUniquelyCovered S I := by
      intro x hx
      obtain ⟨T, ⟨hTC, hxT⟩, huniq⟩ := mem_uniquelyCovered_iff_existsUnique.mp hx
      rw [mem_indexedUniquelyCovered, indexedMultiplicity, card_eq_one]
      refine ⟨f T hTC, ext fun i => ?_⟩
      simp only [mem_filter, mem_singleton, I, mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨T', hT', rfl⟩, hxi⟩
        have hEqT : T' = T := huniq T' ⟨hT', (hfEq T' hT') ▸ hxi⟩
        subst hEqT
        rfl
      · rintro rfl
        exact ⟨⟨T, hTC, rfl⟩, (hfEq T hTC).symm ▸ hxT⟩
    exact (card_le_card hsub).trans
      (le_sup (f := fun J => (indexedUniquelyCovered S J).card)
        (mem_filter.mpr ⟨mem_powerset.mpr hIΩ, hIk⟩))

end IndexedFamilies

section StreamingSpecs

variable {α : Type*}

/-- A stream of subsets `s : List (Finset α)` has set sizes bounded by `d`. -/
@[expose] def StreamSizeLE (d : ℕ) (s : List (Finset α)) : Prop :=
  ∀ S ∈ s, S.card ≤ d

variable [DecidableEq α]

/-- A stream of subsets `s : List (Finset α)` has element multiplicity bounded by `r` (counted
with repetition via `s.countP`). -/
@[expose] def StreamMultLE (r : ℕ) (s : List (Finset α)) : Prop :=
  ∀ x : α, (s.countP fun S => decide (x ∈ S)) ≤ r

theorem card_filter_toFinset_le_countP (s : List (Finset α)) (x : α) :
    (s.toFinset.filter fun S => x ∈ S).card ≤ s.countP (fun S => decide (x ∈ S)) := by
  induction s with
  | nil => simp
  | cons S rest ih =>
    simp only [List.toFinset_cons, filter_insert, List.countP_cons]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, decide_true]
      by_cases hmem : S ∈ rest.toFinset.filter fun T => x ∈ T
      · rw [insert_eq_of_mem hmem]
        exact ih.trans (Nat.le_succ _)
      · rw [card_insert_of_notMem hmem]
        exact Nat.succ_le_succ ih
    · simp only [hx, ↓reduceIte, decide_false, Bool.false_eq_true, add_zero]
      exact ih

theorem multiplicity_toFinset_le_of_streamMultLE {r : ℕ} {s : List (Finset α)}
    (hs : StreamMultLE r s) (x : α) :
    multiplicity s.toFinset x ≤ r :=
  (card_filter_toFinset_le_countP s x).trans (hs x)

/-- Relation requiring a returned collection `C` to be a feasible `α_approx`-approximation to
`Max Coverage` on stream `s` (for streams satisfying predicate `P`). -/
@[expose] def MaxCoverageApproxRel (k : ℕ) (α_approx : ℝ) (P : List (Finset α) → Prop) :
    List (Finset α) → Finset (Finset α) → Prop :=
  fun s C =>
    P s → C ⊆ s.toFinset ∧ C.card ≤ k ∧
      (maxCoverage k s.toFinset : ℝ) ≤ α_approx * (covered C).card

/-- Relation requiring a returned collection `C` to be a feasible `α_approx`-approximation to
`Max Unique Coverage` on stream `s` (for streams satisfying predicate `P`). -/
@[expose] def MaxUniqueCoverageApproxRel (k : ℕ) (α_approx : ℝ) (P : List (Finset α) → Prop) :
    List (Finset α) → Finset (Finset α) → Prop :=
  fun s C =>
    P s → C ⊆ s.toFinset ∧ C.card ≤ k ∧
      (maxUniqueCoverage k s.toFinset : ℝ) ≤ α_approx * (uniquelyCovered C).card

/-- Exact `Max Coverage` relation on streams satisfying `P`. -/
@[expose] def MaxCoverageExactRel (k : ℕ) (P : List (Finset α) → Prop) :
    List (Finset α) → Finset (Finset α) → Prop :=
  fun s C =>
    P s → C ⊆ s.toFinset ∧ C.card ≤ k ∧ (covered C).card = maxCoverage k s.toFinset

/-- Exact `Max Unique Coverage` relation on streams satisfying `P`. -/
@[expose] def MaxUniqueCoverageExactRel (k : ℕ) (P : List (Finset α) → Prop) :
    List (Finset α) → Finset (Finset α) → Prop :=
  fun s C =>
    P s → C ⊆ s.toFinset ∧ C.card ≤ k ∧ (uniquelyCovered C).card = maxUniqueCoverage k s.toFinset

/-- Parameterized Set Cover relation (Section 4.4, `main.tex:487`): given universe `U` and budget
`k`, if there exists a set cover of `U` of size at most `k`, output `some C` with `C` covering `U`
and `#C ≤ bound`; whenever `some C` is output, `C` is a valid cover of `U` of size at most `bound`;
if `none` is output, no set cover of size at most `k` exists. -/
@[expose] def ParamSetCoverRel (U : Finset α) (k bound : ℕ) (P : List (Finset α) → Prop) :
    List (Finset α) → Option (Finset (Finset α)) → Prop :=
  fun s out =>
    P s →
      match out with
      | some C => C ⊆ s.toFinset ∧ C.card ≤ bound ∧ U ⊆ covered C
      | none => ¬∃ C ⊆ s.toFinset, C.card ≤ k ∧ U ⊆ covered C

/-- The subcollection of stream `s` indexed by `I : Finset ℕ` (taking `s.getD i ∅` for each
index `i ∈ I`). -/
def streamSubcollection (s : List (Finset α)) (I : Finset ℕ) : Finset (Finset α) :=
  I.image fun i => s.getD i ∅

theorem mem_streamSubcollection {s : List (Finset α)} {I : Finset ℕ} {T : Finset α} :
    T ∈ streamSubcollection s I ↔ ∃ i ∈ I, s.getD i ∅ = T := by
  simp [streamSubcollection]

/-- Helper lemma: `List.getD` at an in-bounds index equals `List.getElem`. -/
theorem getD_eq_getElem_of_lt {β : Type*} (s : List β) (d : β) {i : ℕ} (hi : i < s.length) :
    s.getD i d = s[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Helper lemma: `List.getD` at an out-of-bounds index equals the default value. -/
theorem getD_eq_default_of_le {β : Type*} (s : List β) (d : β) {i : ℕ} (hi : s.length ≤ i) :
    s.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem streamSubcollection_subset_toFinset {s : List (Finset α)} {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < s.length) : streamSubcollection s I ⊆ s.toFinset := by
  intro T hT
  obtain ⟨i, hiI, rfl⟩ := mem_image.mp hT
  have hlt := hI i hiI
  rw [List.mem_toFinset, getD_eq_getElem_of_lt _ _ hlt]
  exact List.getElem_mem hlt

theorem streamSubcollection_card_le (s : List (Finset α)) (I : Finset ℕ) :
    (streamSubcollection s I).card ≤ I.card :=
  card_image_le

theorem covered_streamSubcollection (s : List (Finset α)) (I : Finset ℕ) :
    covered (streamSubcollection s I) = indexedCovered (fun i => s.getD i ∅) I := by
  ext x
  simp [mem_covered, mem_indexedCovered, streamSubcollection]

theorem indexedUniquelyCovered_subset_uniquelyCovered_streamSubcollection
    (s : List (Finset α)) (I : Finset ℕ) :
    indexedUniquelyCovered (fun i => s.getD i ∅) I ⊆ uniquelyCovered (streamSubcollection s I) :=
  indexedUniquelyCovered_subset_uniquelyCovered_image (fun i => s.getD i ∅) I

/-- Index-based streaming relation for `α_approx`-approximate `Max Coverage`: on streams satisfying
`P`, the output index set `I` identifies at most `k` stream sets whose union covers at least
`maxCoverage k s.toFinset / α_approx` elements. -/
@[expose] def MaxCoverageIdxApproxRel (k : ℕ) (α_approx : ℝ)
    (P : List (Finset α) → Prop) : List (Finset α) → Finset ℕ → Prop :=
  fun s I =>
    P s → (∀ i ∈ I, i < s.length) ∧ I.card ≤ k ∧
      (maxCoverage k s.toFinset : ℝ) ≤ α_approx * (covered (streamSubcollection s I)).card

/-- Index-based streaming relation for `α_approx`-approximate `Max Unique Coverage`: on streams
satisfying `P`, the output index set `I` identifies at most `k` stream sets whose unique coverage
is at least `maxUniqueCoverage k s.toFinset / α_approx`. -/
@[expose] def MaxUniqueCoverageIdxApproxRel (k : ℕ) (α_approx : ℝ)
    (P : List (Finset α) → Prop) : List (Finset α) → Finset ℕ → Prop :=
  fun s I =>
    P s → (∀ i ∈ I, i < s.length) ∧ I.card ≤ k ∧
      (maxUniqueCoverage k s.toFinset : ℝ) ≤
        α_approx * (uniquelyCovered (streamSubcollection s I)).card

/-- Index-based streaming relation for Parameterized Set Cover (Section 4.4, `main.tex:487`). -/
@[expose] def ParamSetCoverIdxRel (U : Finset α) (k bound : ℕ)
    (P : List (Finset α) → Prop) : List (Finset α) → Option (Finset ℕ) → Prop :=
  fun s out =>
    P s →
      match out with
      | some I => (∀ i ∈ I, i < s.length) ∧ I.card ≤ bound ∧ U ⊆ covered (streamSubcollection s I)
      | none => ¬∃ C ⊆ s.toFinset, C.card ≤ k ∧ U ⊆ covered C

/-- Value-estimation streaming relation for `α_approx`-approximate `Max Coverage` (`α_approx ≥ 1`):
the output `est : ℝ` lies in `[OPT / α_approx, OPT]`. -/
@[expose] def MaxCoverageValApproxRel (k : ℕ) (α_approx : ℝ)
    (P : List (Finset α) → Prop) : List (Finset α) → ℝ → Prop :=
  fun s est =>
    P s → (maxCoverage k s.toFinset : ℝ) ≤ α_approx * est ∧ est ≤ maxCoverage k s.toFinset

/-- Value-estimation streaming relation for `α_approx`-approximate `Max Unique Coverage`
(`α_approx ≥ 1`): the output `est : ℝ` lies in `[OPT / α_approx, OPT]`. -/
@[expose] def MaxUniqueCoverageValApproxRel (k : ℕ) (α_approx : ℝ)
    (P : List (Finset α) → Prop) : List (Finset α) → ℝ → Prop :=
  fun s est =>
    P s → (maxUniqueCoverage k s.toFinset : ℝ) ≤ α_approx * est ∧
      est ≤ maxUniqueCoverage k s.toFinset

/-- Exact value-estimation streaming relation for `Max Coverage`. -/
@[expose] def MaxCoverageValExactRel (k : ℕ) (P : List (Finset α) → Prop) :
    List (Finset α) → ℕ → Prop :=
  fun s est => P s → est = maxCoverage k s.toFinset

/-- Exact value-estimation streaming relation for `Max Unique Coverage`. -/
@[expose] def MaxUniqueCoverageValExactRel (k : ℕ) (P : List (Finset α) → Prop) :
    List (Finset α) → ℕ → Prop :=
  fun s est => P s → est = maxUniqueCoverage k s.toFinset

/-- An update in an insertion-deletion (turnstile) set stream: `(true, S)` inserts set `S` and
`(false, S)` deletes set `S`. -/
abbrev StreamUpdate (α : Type*) : Type _ :=
  Bool × Finset α

/-- Signed net multiplicity of set `S` in an insert-delete stream `s`. -/
def netMultiplicity (s : List (StreamUpdate α)) (S : Finset α) : ℤ :=
  (s.map fun u => if u.2 = S then (if u.1 then (1 : ℤ) else -1) else 0).sum

/-- Validity of a strict turnstile insert-delete stream: at the end of the stream every set has
nonnegative net multiplicity. -/
@[expose] def ValidTurnstileStream (s : List (StreamUpdate α)) : Prop :=
  ∀ S : Finset α, 0 ≤ netMultiplicity s S

/-- The collection of active sets (net multiplicity strictly positive) at the end of an
insert-delete stream `s`. -/
def activeSets (s : List (StreamUpdate α)) : Finset (Finset α) :=
  (s.map Prod.snd).toFinset.filter fun S => 0 < netMultiplicity s S

theorem mem_activeSets_iff {s : List (StreamUpdate α)} {S : Finset α} :
    S ∈ activeSets s ↔ 0 < netMultiplicity s S := by
  simp only [activeSets, mem_filter, List.mem_toFinset, List.mem_map, and_iff_right_iff_imp]
  intro hpos
  by_contra hnot
  have hzero : netMultiplicity s S = 0 := by
    unfold netMultiplicity
    have hall : ∀ u ∈ s, (if u.2 = S then (if u.1 then (1 : ℤ) else -1) else 0) = 0 := by
      intro u hu
      have hne : u.2 ≠ S := fun h => hnot ⟨u, hu, h⟩
      simp [hne]
    rw [List.sum_eq_zero]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact hall u hu
  omega

theorem netMultiplicity_nil (S : Finset α) :
    netMultiplicity ([] : List (StreamUpdate α)) S = 0 := by
  simp [netMultiplicity]

theorem netMultiplicity_append (s t : List (StreamUpdate α)) (S : Finset α) :
    netMultiplicity (s ++ t) S = netMultiplicity s S + netMultiplicity t S := by
  simp [netMultiplicity, List.map_append, List.sum_append]

theorem netMultiplicity_cons (u : StreamUpdate α) (s : List (StreamUpdate α)) (S : Finset α) :
    netMultiplicity (u :: s) S =
      (if u.2 = S then (if u.1 then (1 : ℤ) else -1) else 0) + netMultiplicity s S := by
  simp [netMultiplicity]

theorem netMultiplicity_singleton (u : StreamUpdate α) (S : Finset α) :
    netMultiplicity [u] S = if u.2 = S then (if u.1 then (1 : ℤ) else -1) else 0 := by
  simp [netMultiplicity]

theorem netMultiplicity_eq_zero_of_forall_ne {s : List (StreamUpdate α)} {S : Finset α}
    (hne : ∀ u ∈ s, u.2 ≠ S) : netMultiplicity s S = 0 := by
  unfold netMultiplicity
  rw [List.sum_eq_zero]
  intro z hz
  obtain ⟨u, hus, rfl⟩ := List.mem_map.mp hz
  simp [hne u hus]

end StreamingSpecs

end Papers.arxiv_2102_08476
