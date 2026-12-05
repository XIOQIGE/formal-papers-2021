module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Witczak, "Negotiation sets: a
   general framework", arXiv:2102.04982, https://arxiv.org/abs/2102.04982. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04982.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# Negotiation Sets: Concrete Examples, Counterexamples, and Errata

This module formalizes all concrete worked examples, algebraic counterexamples, and
empty-index boundary counterexamples for negotiation sets under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_04982.Ex28Elem`, `Papers.arxiv_2102_04982.ex28A`,
  `Papers.arxiv_2102_04982.ex28B`: 7-element universe and negotiation sets witnessing strictness
  of the four binary weak De Morgan inclusions.
* `Papers.arxiv_2102_04982.TripItem`, `Papers.arxiv_2102_04982.tripA`,
  `Papers.arxiv_2102_04982.tripB`, `Papers.arxiv_2102_04982.tripC`: 11-element car-trip
  scenario verifying `(tripA ⊙ tripB) ⊙ tripC` and `tripA ⊕ tripB`, while proving the corrected
  necessity ranges for `(tripA ⊕ tripB) ⊕ tripC`, `tripB ⊕ tripC`, and `(tripB ⊕ tripC) ⊙ tripA`
  and refuting the miscomputed values in the source text.
* `Papers.arxiv_2102_04982.complexA`, `Papers.arxiv_2102_04982.complexB`,
  `Papers.arxiv_2102_04982.complexC`: infinite-universe example on `ℂ` involving `ℕ`, `ℤ`, `ℝ`,
  and `{1, 2, 3}`.
* `Papers.arxiv_2102_04982.fin5_distrib_counterexample`,
  `Papers.arxiv_2102_04982.fin4_distrib_counterexample`,
  `Papers.arxiv_2102_04982.fin2_absorption_counterexample`: finite counterexamples to
  distributivity of `⊕` over `⊙`, distributivity of `⊙` over `⊕`, and `⊙⊕`-absorption.
* `Papers.arxiv_2102_04982.emptyIndex_rawMinimalization_fails` through
  `Papers.arxiv_2102_04982.emptyIndex_theorem27_part4_fails`: counterexamples on `Bool` for the
  empty index type `Empty` demonstrating that nonemptiness of the index type is necessary for
  generalized minimalization, the lower bound of generalized relative maximalization, and all four
  generalized weak De Morgan inclusions.

## Source correspondence

Corresponds to the worked examples in Section 2.1, the counterexamples in the proof of
non-distributivity and non-absorption in Section 2.2, and the implicit index-nonemptiness
hypotheses in Section 2.1 of Tomasz Witczak, *Negotiation sets: a general framework*
(`arXiv:2102.04982`).

## Formalization Notes

* In the 11-element car-trip example (Section 2.1), the source text omits `d` from the necessity
  ranges of `(A ⊕ B) ⊕ C`, `B ⊕ C`, and `(B ⊕ C) ⊙ A`, writing `[{a}, {a, d}]`, `[{a}, {a, d}]`,
  and `[{a}, {a, d, f, g, h}]` instead of `[{a, d}, {a, d}]`, `[{a, d}, {a, d}]`, and
  `[{a, d}, {a, d, f, g, h}]` (since `d` lies in `A¹`, `B¹`, and `C²`).
* In Section 2.1, the generalized minimalization definition, the order-comparison lemma, and the
  multi-agent De Morgan theorem state `J` as an arbitrary set, whereas for `J = ∅` on a nonempty
  universe `X`, `⋂ j ∈ ∅, A_j¹ = X` fails to be contained in `⋃ j ∈ ∅, A_j² = ∅`, invalidating
  generalized minimalization as a negotiation set as well as the `B ⊆ ⊕_{j ∈ J} A_j` bound and
  all four generalized De Morgan inclusions.
-/

@[expose] public section

namespace Papers.arxiv_2102_04982

open scoped Papers.arxiv_2102_04982

private theorem ne_of_necessity_mem_left {X : Type*} {A B : NegotiationSet X} {x : X}
    (hA : x ∈ A.necessity) (hB : x ∉ B.necessity) : A ≠ B :=
  fun h ↦ hB (h ▸ hA)

/-! ### Seven-element De Morgan strictness example -/

/-- Seven-element universe for the De Morgan strictness counterexample. -/
inductive Ex28Elem : Type
  | a | b | c | d | e | f | g
  deriving DecidableEq

/-- Fintype instance for `Ex28Elem`. -/
instance : Fintype Ex28Elem := derive_fintype% _

/-- Nonempty instance for `Ex28Elem`. -/
instance : Nonempty Ex28Elem := ⟨.a⟩

/-- First negotiation set `[{a, b}, {a, b, c, d}]` on `Ex28Elem`. -/
def ex28A : NegotiationSet Ex28Elem :=
  ⟨{.a, .b}, {.a, .b, .c, .d}, by simp⟩

/-- Second negotiation set `[{c, d}, {c, d, g}]` on `Ex28Elem`. -/
def ex28B : NegotiationSet Ex28Elem :=
  ⟨{.c, .d}, {.c, .d, .g}, by simp⟩

/-- Binary minimalization `ex28A ⊙ ex28B = [∅, {a, b, c, d, g}]`. -/
theorem ex28_minimalization :
    ex28A ⊙ ex28B = ⟨∅, {.a, .b, .c, .d, .g}, Set.empty_subset _⟩ := by
  ext x <;> cases x <;> simp [ex28A, ex28B]

/-- Complement of binary minimalization `-(ex28A ⊙ ex28B) = [{e, f}, Set.univ]`. -/
theorem ex28_neg_minimalization :
    -(ex28A ⊙ ex28B) = ⟨{.e, .f}, Set.univ, Set.subset_univ _⟩ := by
  ext x <;> cases x <;> simp [ex28A, ex28B]

/-- Complement `-ex28A = [{e, f, g}, {c, d, e, f, g}]`. -/
theorem ex28_neg_A :
    -ex28A = ⟨{.e, .f, .g}, {.c, .d, .e, .f, .g},
      by intro x hx; rcases hx with rfl | rfl | rfl <;> simp⟩ := by
  ext x <;> cases x <;> simp [ex28A]

/-- Complement `-ex28B = [{a, b, e, f}, {a, b, e, f, g}]`. -/
theorem ex28_neg_B :
    -ex28B = ⟨{.a, .b, .e, .f}, {.a, .b, .e, .f, .g}, by simp⟩ := by
  ext x <;> cases x <;> simp [ex28B]

/-- Binary relative maximalization of complements `(-ex28A) ⊕ (-ex28B) = [{e, f, g}, {e, f, g}]`. -/
theorem ex28_neg_relativeMaximalization :
    ((-ex28A) ⊕ (-ex28B) : NegotiationSet Ex28Elem) =
      ⟨{.e, .f, .g}, {.e, .f, .g}, Set.Subset.rfl⟩ := by
  ext x <;> cases x <;> simp [ex28A, ex28B]

/-- Failure of the reverse first weak De Morgan inclusion:
`((-ex28A) ⊕ (-ex28B)) ⊈¹ -(ex28A ⊙ ex28B)`. -/
theorem ex28_not_subNecessity :
    ¬ (((-ex28A) ⊕ (-ex28B)) ⊆¹ -(ex28A ⊙ ex28B)) := by
  rw [ex28_neg_relativeMaximalization, ex28_neg_minimalization, subNecessity_def]
  intro h
  have hg : Ex28Elem.g ∈ ({.e, .f} : Set Ex28Elem) := h (by simp)
  simp at hg

/-- Failure of the reverse second weak De Morgan inclusion:
`-(ex28A ⊙ ex28B) ⊈² ((-ex28A) ⊕ (-ex28B))`. -/
theorem ex28_not_subAdmissibility :
    ¬ (-(ex28A ⊙ ex28B) ⊆² ((-ex28A) ⊕ (-ex28B))) := by
  rw [ex28_neg_minimalization, ex28_neg_relativeMaximalization, subAdmissibility_def]
  intro h
  have ha : Ex28Elem.a ∈ ({.e, .f, .g} : Set Ex28Elem) := h (by simp)
  simp at ha

/-- Failure of the reverse third weak De Morgan inclusion on complements:
`-((-ex28A) ⊕ (-ex28B)) ⊈¹ (-(-ex28A)) ⊙ (-(-ex28B))`. -/
theorem ex28_neg_relativeMaximalization_not_subNecessity :
    ¬ (-((-ex28A) ⊕ (-ex28B)) ⊆¹ (-(-ex28A)) ⊙ (-(-ex28B))) := by
  rw [ex28_neg_relativeMaximalization, neg_neg, neg_neg, ex28_minimalization, subNecessity_def]
  intro h
  have ha : Ex28Elem.a ∈ (∅ : Set Ex28Elem) := h (by simp)
  simp at ha

/-- Failure of the reverse fourth weak De Morgan inclusion on complements:
`(-(-ex28A)) ⊙ (-(-ex28B)) ⊈² -((-ex28A) ⊕ (-ex28B))`. -/
theorem ex28_minimalization_not_subAdmissibility :
    ¬ ((-(-ex28A)) ⊙ (-(-ex28B)) ⊆² -((-ex28A) ⊕ (-ex28B))) := by
  rw [neg_neg, neg_neg, ex28_minimalization, ex28_neg_relativeMaximalization,
    subAdmissibility_def]
  intro h
  have hg : Ex28Elem.g ∈ (-(⟨{.e, .f, .g}, {.e, .f, .g}, Set.Subset.rfl⟩ :
      NegotiationSet Ex28Elem)).admissibility := h (by simp)
  simp at hg

/-! ### Eleven-element car-trip example and arithmetic errata -/

/-- Eleven-element universe of packing items for the three-agent car-trip example. -/
inductive TripItem : Type
  | a | b | c | d | e | f | g | h | i | k | l
  deriving DecidableEq

/-- Fintype instance for `TripItem`. -/
instance : Fintype TripItem := derive_fintype% _

/-- Nonempty instance for `TripItem`. -/
instance : Nonempty TripItem := ⟨.a⟩

/-- First agent's negotiation set `[{a, d}, {a, d, f, g, h}]`. -/
def tripA : NegotiationSet TripItem :=
  ⟨{.a, .d}, {.a, .d, .f, .g, .h}, by simp⟩

/-- Second agent's negotiation set `[{a, b, d}, {a, b, d, f, i, l}]`. -/
def tripB : NegotiationSet TripItem :=
  ⟨{.a, .b, .d}, {.a, .b, .d, .f, .i, .l}, by simp⟩

/-- Third agent's negotiation set `[{a, h}, {a, d, h, k}]`. -/
def tripC : NegotiationSet TripItem :=
  ⟨{.a, .h}, {.a, .d, .h, .k}, by simp⟩

/-- Iterated minimalization `(tripA ⊙ tripB) ⊙ tripC = [{a}, {a, b, d, f, g, h, i, k, l}]`. -/
theorem trip_minimalization_assoc :
    (tripA ⊙ tripB) ⊙ tripC =
      ⟨{.a}, {.a, .b, .d, .f, .g, .h, .i, .k, .l}, by simp⟩ := by
  ext x <;> cases x <;> simp [tripA, tripB, tripC]

/-- Binary relative maximalization `tripA ⊕ tripB = [{a, d}, {a, d, f}]`. -/
theorem trip_A_oplus_B :
    (tripA ⊕ tripB : NegotiationSet TripItem) = ⟨{.a, .d}, {.a, .d, .f}, by simp⟩ := by
  ext x <;> cases x <;> simp [tripA, tripB]

/-- Corrected iterated relative maximalization `(tripA ⊕ tripB) ⊕ tripC = [{a, d}, {a, d}]`. -/
theorem trip_oplus_assoc_corrected :
    ((tripA ⊕ tripB) ⊕ tripC : NegotiationSet TripItem) =
      ⟨{.a, .d}, {.a, .d}, Set.Subset.rfl⟩ := by
  ext x <;> cases x <;> simp [tripA, tripB, tripC]

/-- Refutation of the miscomputed expression `[{a}, {a, d}]` for `(tripA ⊕ tripB) ⊕ tripC`. -/
theorem trip_oplus_assoc_ne_paper :
    ((tripA ⊕ tripB) ⊕ tripC : NegotiationSet TripItem) ≠ ⟨{.a}, {.a, .d}, by simp⟩ := by
  rw [trip_oplus_assoc_corrected]
  exact ne_of_necessity_mem_left (x := .d) (by simp) (by simp)

/-- Corrected binary relative maximalization `tripB ⊕ tripC = [{a, d}, {a, d}]`. -/
theorem trip_B_oplus_C_corrected :
    (tripB ⊕ tripC : NegotiationSet TripItem) = ⟨{.a, .d}, {.a, .d}, Set.Subset.rfl⟩ := by
  ext x <;> cases x <;> simp [tripB, tripC]

/-- Refutation of the miscomputed intermediate value `[{a}, {a, d}]` for `tripB ⊕ tripC`. -/
theorem trip_B_oplus_C_ne_paper :
    (tripB ⊕ tripC : NegotiationSet TripItem) ≠ ⟨{.a}, {.a, .d}, by simp⟩ := by
  rw [trip_B_oplus_C_corrected]
  exact ne_of_necessity_mem_left (x := .d) (by simp) (by simp)

/-- Corrected mixed coalition `(tripB ⊕ tripC) ⊙ tripA = [{a, d}, {a, d, f, g, h}]`. -/
theorem trip_coalition_corrected :
    (tripB ⊕ tripC) ⊙ tripA = ⟨{.a, .d}, {.a, .d, .f, .g, .h}, by simp⟩ := by
  ext x <;> cases x <;> simp [tripA, tripB, tripC]

/-- Refutation of the miscomputed coalition `[{a}, {a, d, f, g, h}]` for
`(tripB ⊕ tripC) ⊙ tripA`. -/
theorem trip_coalition_ne_paper :
    (tripB ⊕ tripC) ⊙ tripA ≠ ⟨{.a}, {.a, .d, .f, .g, .h}, by simp⟩ := by
  rw [trip_coalition_corrected]
  exact ne_of_necessity_mem_left (x := .d) (by simp) (by simp)

/-! ### Complex-number universe example -/

/-- Natural numbers embedded as a subset of `ℂ`. -/
def natSubsetC : Set ℂ := Set.range ((↑) : ℕ → ℂ)

/-- Integers embedded as a subset of `ℂ`. -/
def intSubsetC : Set ℂ := Set.range ((↑) : ℤ → ℂ)

/-- Real numbers embedded as a subset of `ℂ`. -/
def realSubsetC : Set ℂ := Set.range ((↑) : ℝ → ℂ)

/-- Every natural number embedded in `ℂ` belongs to `realSubsetC`. -/
theorem natSubsetC_subset_realSubsetC : natSubsetC ⊆ realSubsetC := by
  rintro z ⟨n, rfl⟩
  exact ⟨n, Complex.ofReal_natCast n⟩

/-- Every natural number embedded in `ℂ` belongs to `intSubsetC`. -/
theorem natSubsetC_subset_intSubsetC : natSubsetC ⊆ intSubsetC := by
  rintro z ⟨n, rfl⟩
  exact ⟨n, by norm_cast⟩

/-- The finite set `{1, 2, 3}` in `ℂ` is contained in `natSubsetC`. -/
theorem oneTwoThree_subset_natSubsetC : {(1 : ℂ), 2, 3} ⊆ natSubsetC := by
  intro z hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

/-- Negotiation set `[ℕ, ℝ]` on `ℂ`. -/
def complexA : NegotiationSet ℂ :=
  ⟨natSubsetC, realSubsetC, natSubsetC_subset_realSubsetC⟩

/-- Negotiation set `[{1, 2, 3}, ℕ]` on `ℂ`. -/
def complexB : NegotiationSet ℂ :=
  ⟨{(1 : ℂ), 2, 3}, natSubsetC, oneTwoThree_subset_natSubsetC⟩

/-- Negotiation set `[ℤ, ℂ]` on `ℂ`. -/
def complexC : NegotiationSet ℂ :=
  ⟨intSubsetC, Set.univ, Set.subset_univ _⟩

/-- Minimalization `complexA ⊙ complexB = [{1, 2, 3}, ℝ]` on `ℂ`. -/
theorem complex_A_odot_B :
    complexA ⊙ complexB =
      ⟨{(1 : ℂ), 2, 3}, realSubsetC,
        oneTwoThree_subset_natSubsetC.trans natSubsetC_subset_realSubsetC⟩ := by
  ext z
  · simp [complexA, complexB, Set.inter_eq_right.mpr oneTwoThree_subset_natSubsetC]
  · simp [complexA, complexB, Set.union_eq_left.mpr natSubsetC_subset_realSubsetC]

/-- Relative maximalization `complexB ⊕ complexC = [ℕ, ℕ]` on `ℂ`. -/
theorem complex_B_oplus_C :
    (complexB ⊕ complexC : NegotiationSet ℂ) = ⟨natSubsetC, natSubsetC, Set.Subset.rfl⟩ := by
  ext z
  · simp [complexB, complexC,
      Set.inter_eq_right.mpr (natSubsetC_subset_intSubsetC.trans Set.subset_union_right)]
  · simp [complexB, complexC]

/-- Relative maximalization `complexA ⊕ complexB = [ℕ, ℕ]` on `ℂ`. -/
theorem complex_A_oplus_B :
    (complexA ⊕ complexB : NegotiationSet ℂ) = ⟨natSubsetC, natSubsetC, Set.Subset.rfl⟩ := by
  ext z
  · simp only [relativeMaximalization_necessity, complexA, complexB]
    rw [Set.inter_eq_right.mpr natSubsetC_subset_realSubsetC,
      Set.inter_eq_right.mpr Set.subset_union_left]
  · simp [complexA, complexB, Set.inter_eq_right.mpr natSubsetC_subset_realSubsetC]

/-- Mixed composition `(complexA ⊕ complexB) ⊙ complexC = [ℕ, ℂ]` on `ℂ`. -/
theorem complex_coalition :
    (complexA ⊕ complexB) ⊙ complexC = ⟨natSubsetC, Set.univ, Set.subset_univ _⟩ := by
  rw [complex_A_oplus_B]
  ext z
  · simp [complexC, Set.inter_eq_left.mpr natSubsetC_subset_intSubsetC]
  · simp [complexC]

/-! ### Finite counterexamples to distributivity and absorption -/

/-- Five-element counterexample showing that `⊕` does not distribute over `⊙`. -/
theorem fin5_distrib_counterexample :
    ∃ A B C : NegotiationSet (Fin 5), (A ⊕ (B ⊙ C) : NegotiationSet (Fin 5)) ≠
      (A ⊕ B) ⊙ (A ⊕ C) := by
  let A : NegotiationSet (Fin 5) := ⟨{0}, {0, 1}, by simp⟩
  let B : NegotiationSet (Fin 5) := ⟨{2}, {2, 4}, by simp⟩
  let C : NegotiationSet (Fin 5) := ⟨{3}, {0, 3}, by simp⟩
  refine ⟨A, B, C, fun h ↦ ?_⟩
  have h0 : (0 : Fin 5) ∈ (A ⊕ (B ⊙ C)).necessity := by simp [A, B, C]
  rw [h] at h0
  simp [A, B, C] at h0

/-- Four-element counterexample showing that `⊙` does not distribute over `⊕`. -/
theorem fin4_distrib_counterexample :
    ∃ A B C : NegotiationSet (Fin 4), A ⊙ (B ⊕ C) ≠ (A ⊙ B) ⊕ (A ⊙ C) := by
  let A : NegotiationSet (Fin 4) := ⟨{0}, {0}, Set.Subset.rfl⟩
  let B : NegotiationSet (Fin 4) := ⟨{1}, {1, 2}, by simp⟩
  let C : NegotiationSet (Fin 4) := ⟨{0, 1}, {0, 1, 3}, by simp⟩
  refine ⟨A, B, C, fun h ↦ ?_⟩
  have h0 : (0 : Fin 4) ∈ ((A ⊙ B) ⊕ (A ⊙ C)).necessity := by simp [A, B, C]
  rw [← h] at h0
  simp [A, B, C] at h0

/-- Two-element counterexample showing that `A ⊙ (A ⊕ B) = A` fails in general. -/
theorem fin2_absorption_counterexample :
    ∃ A B : NegotiationSet (Fin 2), A ⊙ (A ⊕ B) ≠ A := by
  let A : NegotiationSet (Fin 2) := ⟨{0}, {0}, Set.Subset.rfl⟩
  let B : NegotiationSet (Fin 2) := ⟨{1}, {1}, Set.Subset.rfl⟩
  refine ⟨A, B, fun h ↦ ?_⟩
  have h0 : (0 : Fin 2) ∈ A.necessity := by simp [A]
  rw [← h] at h0
  simp [A, B] at h0

/-! ### Empty-index counterexamples on `Bool` -/

private theorem true_mem_rawIMinimalizationPair_fst
    (A : Empty → NegotiationSet Bool) :
    true ∈ (rawIMinimalizationPair A).1 :=
  Set.mem_iInter.mpr fun j ↦ j.elim

private theorem not_mem_rawIMinimalizationPair_snd
    (A : Empty → NegotiationSet Bool) (x : Bool) :
    x ∉ (rawIMinimalizationPair A).2 := by
  intro hx
  rcases Set.mem_iUnion.mp hx with ⟨j, _⟩
  exact j.elim

/-- For an empty index type on `Bool`, `rawIMinimalizationPair` fails
`necessity ⊆ admissibility`. -/
theorem emptyIndex_rawMinimalization_fails :
    ¬ ((rawIMinimalizationPair (Empty.elim : Empty → NegotiationSet Bool)).1 ⊆
      (rawIMinimalizationPair (Empty.elim : Empty → NegotiationSet Bool)).2) :=
  rawIMinimalizationPair_not_subset_of_isEmpty _

/-- For an empty index type on `Bool`, the empty-indexed necessity intersection fails to be
contained in a vacuous upper bound `B = ⊥`. -/
theorem emptyIndex_lemma25_part1_fails :
    ∃ B : NegotiationSet Bool,
      (∀ j, (Empty.elim : Empty → NegotiationSet Bool) j ⊆ B) ∧
        ¬ ((rawIMinimalizationPair (Empty.elim : Empty → NegotiationSet Bool)).1 ⊆
          B.necessity) := by
  refine ⟨⊥, fun j ↦ j.elim, fun h ↦ ?_⟩
  have ht : true ∈ (⊥ : NegotiationSet Bool).necessity :=
    h (true_mem_rawIMinimalizationPair_fst _)
  simp at ht

/-- For an empty index type on `Bool`, a vacuous lower bound `B = ⊤` fails to be contained in
`iRelativeMaximalization`. -/
theorem emptyIndex_lemma25_part2_fails :
    ∃ B : NegotiationSet Bool,
      (∀ j, B ⊆ (Empty.elim : Empty → NegotiationSet Bool) j) ∧
        ¬ (B ⊆ iRelativeMaximalization (Empty.elim : Empty → NegotiationSet Bool)) := by
  refine ⟨⊤, fun j ↦ j.elim, fun h ↦ ?_⟩
  have ht :
      true ∈ (iRelativeMaximalization (Empty.elim : Empty → NegotiationSet Bool)).necessity :=
    h.1 (by simp)
  simp at ht

/-- For an empty index type on `Bool`, the first generalized weak De Morgan inclusion fails. -/
theorem emptyIndex_theorem27_part1_fails :
    ¬ ((rawIMinimalizationPair (Empty.elim : Empty → NegotiationSet Bool)).2ᶜ ⊆
      (iRelativeMaximalization
        (fun j ↦ -((Empty.elim : Empty → NegotiationSet Bool) j))).necessity) := by
  intro h
  have ht := h (not_mem_rawIMinimalizationPair_snd _ true)
  simp at ht

/-- For an empty index type on `Bool`, the second generalized weak De Morgan inclusion fails. -/
theorem emptyIndex_theorem27_part2_fails :
    ¬ ((iRelativeMaximalization
        (fun j ↦ -((Empty.elim : Empty → NegotiationSet Bool) j))).admissibility ⊆
      (rawIMinimalizationPair (Empty.elim : Empty → NegotiationSet Bool)).1ᶜ) := by
  intro h
  have ht : true ∈ (rawIMinimalizationPair (Empty.elim : Empty → NegotiationSet Bool)).1ᶜ :=
    h (by simp)
  exact ht (true_mem_rawIMinimalizationPair_fst _)

/-- For an empty index type on `Bool`, the third generalized weak De Morgan inclusion fails. -/
theorem emptyIndex_theorem27_part3_fails :
    ¬ ((rawIMinimalizationPair
        (fun j ↦ -((Empty.elim : Empty → NegotiationSet Bool) j))).1 ⊆
      (-(iRelativeMaximalization (Empty.elim : Empty → NegotiationSet Bool))).necessity) := by
  intro h
  have ht := h (true_mem_rawIMinimalizationPair_fst _)
  simp at ht

/-- For an empty index type on `Bool`, the fourth generalized weak De Morgan inclusion fails. -/
theorem emptyIndex_theorem27_part4_fails :
    ¬ ((-(iRelativeMaximalization
        (Empty.elim : Empty → NegotiationSet Bool))).admissibility ⊆
      (rawIMinimalizationPair
        (fun j ↦ -((Empty.elim : Empty → NegotiationSet Bool) j))).2) := by
  intro h
  have ht := @h true (by simp)
  exact not_mem_rawIMinimalizationPair_snd _ true ht

end Papers.arxiv_2102_04982
