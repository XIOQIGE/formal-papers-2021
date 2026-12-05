module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nastaran Haghparast, Morteza Hasanvand,
   Yumiko Ohno, "The existence of uniform hypergraphs for which interpolation property of
   complete coloring fails", arXiv:2103.02034, https://arxiv.org/abs/2103.02034. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompleteColoring
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor

import Mathlib.Tactic.FinCases

/-!
# Small 3-Uniform Counterexamples and the Edwards–Rzazewski Problems

This module formalizes Section 3.1, Section 3.2, and Section 1 Problems A and B from Haghparast,
Hasanvand, and Ohno, *The existence of uniform hypergraphs for which interpolation property of
complete coloring fails* (`arXiv:2103.02034`), using canonical `Hypergraph` and complete-coloring
APIs under standard Lean axioms.

## Main declarations

- **Section 3.1 (9-vertex counterexample)**: `small9Hypergraph`, `small9Hypergraph_isUniform`,
  `small9Hypergraph_order`, `small9Hypergraph_size`, `small9Coloring3`, `small9Coloring5`,
  `small9Hypergraph_strongChromaticNumber`, `small9Hypergraph_achromaticNumber`,
  `small9_not_hasCompleteColoring_four`, `small9_not_hasCompleteInterpolation`, `thm_9v`.
- **Section 3.2 (15-vertex 3-regular counterexample)**: `cubic15Edge`, `cubic15Hypergraph`,
  `cubic15Hypergraph_isUniform`, `cubic15Hypergraph_order`, `cubic15Hypergraph_size`,
  `cubic15Hypergraph_isRegularOfDegree`, `cubic15Coloring3`, `cubic15Coloring5`,
  `cubic15Hypergraph_strongChromaticNumber`, `cubic15Hypergraph_achromaticNumber`,
  `cubic15_not_hasCompleteColoring_four`, `cubic15_not_hasCompleteInterpolation`,
  `sec3_2_cubic_3_regular_interpolation_failure`.
- **Section 1 (Edwards–Rzazewski problems)**: `edwards_rzazewski_problem_3`,
  `edwards_rzazewski_problem_4`.

## Source correspondence

- `\label{prob:3}` (`Manuscript.tex`):
  `edwards_rzazewski_problem_3`.
- `\label{prob:4}` (`Manuscript.tex`):
  `edwards_rzazewski_problem_4`.
- `\label{thm:9v}` (Section 3.1, Figures `9-small-c3.pdf` and `9-small-c5.pdf`):
  `small9Hypergraph`, `small9Coloring3`, `small9Coloring5`,
  `small9_not_hasCompleteColoring_four`, `thm_9v`.
- Section 3.2 (Figures `cubic-c3.pdf` and `cubic-c6.pdf`):
  `cubic15Edge`, `cubic15Hypergraph`, `cubic15Coloring3`, `cubic15Coloring5`,
  `cubic15Hypergraph_isRegularOfDegree`, `cubic15_not_hasCompleteColoring_four`,
  `sec3_2_cubic_3_regular_interpolation_failure`.

## Formalization notes

None.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2103_02034

/-! ### Section 3.1: A 3-uniform hypergraph of order 9 -/

section Section3_1

private def small9EdgeFinsets : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {0, 2, 4}, {1, 2, 5}, {0, 3, 4}, {2, 4, 5},
   {1, 5, 6}, {3, 7, 8}, {2, 4, 7}, {2, 5, 8}, {6, 7, 8}}

/-- The 9-vertex, 10-edge, 3-uniform hypergraph from Section 3.1 (`\label{thm:9v}`). -/
def small9Hypergraph : Hypergraph (Fin 9) where
  vertexSet := Set.univ
  edgeSet :=
    {({0, 1, 2} : Set (Fin 9)), {0, 2, 4}, {1, 2, 5}, {0, 3, 4}, {2, 4, 5},
     {1, 5, 6}, {3, 7, 8}, {2, 4, 7}, {2, 5, 8}, {6, 7, 8}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `small9Hypergraph`. -/
lemma small9Hypergraph_def :
    small9Hypergraph =
      { vertexSet := Set.univ
        edgeSet :=
          {({0, 1, 2} : Set (Fin 9)), {0, 2, 4}, {1, 2, 5}, {0, 3, 4}, {2, 4, 5},
           {1, 5, 6}, {3, 7, 8}, {2, 4, 7}, {2, 5, 8}, {6, 7, 8}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

/-- The vertex set of `small9Hypergraph` is `Set.univ`. -/
@[simp]
theorem small9Hypergraph_vertexSet : V(small9Hypergraph) = Set.univ := by rfl

private lemma small9_edgeSet_eq :
    E(small9Hypergraph) =
      (fun f : Finset (Fin 9) ↦ (f : Set (Fin 9))) ''
        (small9EdgeFinsets : Set (Finset (Fin 9))) := by
  rw [small9Hypergraph_def]
  ext e
  simp only [small9EdgeFinsets, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.coe_insert, Finset.coe_singleton, exists_eq_or_imp, exists_eq_left]
  constructor <;> rintro (h | h | h | h | h | h | h | h | h | h) <;> simp [h]

private lemma small9_mem_edgeSet {e : Finset (Fin 9)} (he : e ∈ small9EdgeFinsets) :
    (e : Set (Fin 9)) ∈ E(small9Hypergraph) := by
  rw [small9_edgeSet_eq]
  exact ⟨e, he, rfl⟩

private lemma small9_mem_edgeSet_iff {e : Set (Fin 9)} :
    e ∈ E(small9Hypergraph) ↔ ∃ f ∈ small9EdgeFinsets, (f : Set (Fin 9)) = e := by
  rw [small9_edgeSet_eq]
  rfl

/-- `small9Hypergraph` is 3-uniform. -/
theorem small9Hypergraph_isUniform : small9Hypergraph.IsUniform 3 := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := small9_mem_edgeSet_iff.mp he
  refine ⟨f.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  simp only [small9EdgeFinsets, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `small9Hypergraph` has order `9`. -/
theorem small9Hypergraph_order : small9Hypergraph.order = 9 := by
  rw [Hypergraph.order_def, small9Hypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `small9Hypergraph` has `10` hyperedges. -/
theorem small9Hypergraph_size : small9Hypergraph.size = 10 := by
  rw [Hypergraph.size_def, small9_edgeSet_eq,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  decide

/-- The complete 3-coloring of `small9Hypergraph` (`{2,3,6} ↦ 0`, `{0,5,7} ↦ 1`, `{1,4,8} ↦ 2`). -/
def small9Coloring3 : Fin 9 → Fin 3 :=
  ![1, 2, 0, 0, 2, 1, 0, 1, 2]

/-- Definitional unfolding of `small9Coloring3`. -/
lemma small9Coloring3_def : small9Coloring3 = ![1, 2, 0, 0, 2, 1, 0, 1, 2] := by rfl

/-- `small9Coloring3` is a complete 3-coloring of `small9Hypergraph`. -/
theorem small9Coloring3_isCompleteColoring :
    small9Hypergraph.IsCompleteColoring 3 3 small9Coloring3 := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin small9Hypergraph_vertexSet ?_ ?_ ?_
  · intro c
    fin_cases c
    · exact ⟨2, by rw [small9Coloring3_def]; decide⟩
    · exact ⟨0, by rw [small9Coloring3_def]; decide⟩
    · exact ⟨1, by rw [small9Coloring3_def]; decide⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := small9_mem_edgeSet_iff.mp he
    have hcard : (f.image small9Coloring3).card = f.card := by
      rw [small9Coloring3_def]
      simp only [small9EdgeFinsets, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact Finset.card_image_iff.mp hcard
  · intro s hs
    have hsuniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs)
    refine ⟨({0, 1, 2} : Finset (Fin 9)), small9_mem_edgeSet (by decide), ?_⟩
    rw [hsuniv, Finset.coe_univ]
    intro c _
    fin_cases c
    · exact ⟨2, by simp, by rw [small9Coloring3_def]; decide⟩
    · exact ⟨0, by simp, by rw [small9Coloring3_def]; decide⟩
    · exact ⟨1, by simp, by rw [small9Coloring3_def]; decide⟩

/-- The complete 5-coloring of `small9Hypergraph` (`![1, 2, 0, 4, 3, 4, 3, 2, 1]`). -/
def small9Coloring5 : Fin 9 → Fin 5 :=
  ![1, 2, 0, 4, 3, 4, 3, 2, 1]

/-- Definitional unfolding of `small9Coloring5`. -/
lemma small9Coloring5_def : small9Coloring5 = ![1, 2, 0, 4, 3, 4, 3, 2, 1] := by rfl

private def small9Witness5 (s : Finset (Fin 5)) : Finset (Fin 9) :=
  if s = {0, 1, 2} then {0, 1, 2}
  else if s = {0, 1, 3} then {0, 2, 4}
  else if s = {0, 1, 4} then {2, 5, 8}
  else if s = {0, 2, 3} then {2, 4, 7}
  else if s = {0, 2, 4} then {1, 2, 5}
  else if s = {0, 3, 4} then {2, 4, 5}
  else if s = {1, 2, 3} then {6, 7, 8}
  else if s = {1, 2, 4} then {3, 7, 8}
  else if s = {1, 3, 4} then {0, 3, 4}
  else {1, 5, 6}

/-- `small9Coloring5` is a complete 5-coloring of `small9Hypergraph`. -/
theorem small9Coloring5_isCompleteColoring :
    small9Hypergraph.IsCompleteColoring 3 5 small9Coloring5 := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin small9Hypergraph_vertexSet ?_ ?_ ?_
  · intro c
    fin_cases c
    · exact ⟨2, by rw [small9Coloring5_def]; decide⟩
    · exact ⟨0, by rw [small9Coloring5_def]; decide⟩
    · exact ⟨1, by rw [small9Coloring5_def]; decide⟩
    · exact ⟨4, by rw [small9Coloring5_def]; decide⟩
    · exact ⟨3, by rw [small9Coloring5_def]; decide⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := small9_mem_edgeSet_iff.mp he
    have hcard : (f.image small9Coloring5).card = f.card := by
      rw [small9Coloring5_def]
      simp only [small9EdgeFinsets, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact Finset.card_image_iff.mp hcard
  · intro s hs
    have hmem : ∀ t : Finset (Fin 5), t.card = 3 → small9Witness5 t ∈ small9EdgeFinsets := by
      decide
    have hsub : ∀ t : Finset (Fin 5), t.card = 3 →
        t ⊆ (small9Witness5 t).image ![1, 2, 0, 4, 3, 4, 3, 2, 1] := by
      decide
    refine ⟨small9Witness5 s, small9_mem_edgeSet (hmem s hs), ?_⟩
    rw [small9Coloring5_def]
    simpa [Finset.coe_image] using Finset.coe_subset.mpr (hsub s hs)

/-- The strong chromatic number of `small9Hypergraph` is `3`. -/
theorem small9Hypergraph_strongChromaticNumber :
    small9Hypergraph.strongChromaticNumber = 3 := by
  refine le_antisymm small9Coloring3_isCompleteColoring.strongChromaticNumber_le ?_
  have hV : V(small9Hypergraph).Finite := small9Hypergraph_vertexSet ▸ Set.finite_univ
  exact small9Hypergraph_isUniform.le_strongChromaticNumber hV
    ⟨({0, 1, 2} : Finset (Fin 9)), small9_mem_edgeSet (by decide)⟩

/-- The 3-uniform achromatic number of `small9Hypergraph` is `5`. -/
theorem small9Hypergraph_achromaticNumber :
    small9Hypergraph.achromaticNumber 3 = 5 := by
  have hV : V(small9Hypergraph).Finite := small9Hypergraph_vertexSet ▸ Set.finite_univ
  refine le_antisymm ?_ ?_
  · refine small9Hypergraph_isUniform.achromaticNumber_le_of_size_lt_choose (Set.toFinite _) ?_
    rw [small9Hypergraph_size]
    decide
  · exact Hypergraph.le_achromaticNumber hV
      (Hypergraph.hasCompleteColoring_of_isCompleteColoring small9Coloring5_isCompleteColoring)

private lemma small9_indep_ne {S : Set (Fin 9)} (hS : small9Hypergraph.IsPairwiseIndepSet S)
    {e : Finset (Fin 9)} (he : e ∈ small9EdgeFinsets) {u v : Fin 9}
    (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) (huS : u ∈ S) : v ∉ S := by
  intro hvS
  exact huv (hS.2 (e : Set (Fin 9)) (small9_mem_edgeSet he) ⟨hu, huS⟩ ⟨hv, hvS⟩)

private lemma ncard_le_two_of_subset_pair {α : Type*} {S : Set α} {a b : α}
    (h : S ⊆ {a, b}) : S.ncard ≤ 2 := by
  classical
  have hle : S.ncard ≤ ({a, b} : Finset α).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (by simpa using h) (Finset.finite_toSet _)
  exact hle.trans Finset.card_le_two

private lemma small9_indep_classify {S : Set (Fin 9)} (hS : small9Hypergraph.IsPairwiseIndepSet S) :
    S ⊆ ({2, 3, 6} : Set (Fin 9)) ∨ S ⊆ ({0, 5, 7} : Set (Fin 9)) ∨
      S ⊆ ({1, 4, 8} : Set (Fin 9)) ∨ S.ncard ≤ 2 := by
  by_cases h2 : (2 : Fin 9) ∈ S
  · refine Or.inl fun x hx ↦ ?_
    fin_cases x
    · exact absurd hx (small9_indep_ne hS (e := {0, 1, 2}) (by decide)
        (by decide) (by decide) (by decide) h2)
    · exact absurd hx (small9_indep_ne hS (e := {0, 1, 2}) (by decide)
        (by decide) (by decide) (by decide) h2)
    · simp
    · simp
    · exact absurd hx (small9_indep_ne hS (e := {0, 2, 4}) (by decide)
        (by decide) (by decide) (by decide) h2)
    · exact absurd hx (small9_indep_ne hS (e := {1, 2, 5}) (by decide)
        (by decide) (by decide) (by decide) h2)
    · simp
    · exact absurd hx (small9_indep_ne hS (e := {2, 4, 7}) (by decide)
        (by decide) (by decide) (by decide) h2)
    · exact absurd hx (small9_indep_ne hS (e := {2, 5, 8}) (by decide)
        (by decide) (by decide) (by decide) h2)
  · by_cases h0 : (0 : Fin 9) ∈ S
    · by_cases h6 : (6 : Fin 9) ∈ S
      · refine Or.inr (Or.inr (Or.inr
          (ncard_le_two_of_subset_pair (a := 0) (b := 6) fun x hx ↦ ?_)))
        fin_cases x
        · simp
        · exact absurd hx (small9_indep_ne hS (e := {0, 1, 2}) (by decide)
            (by decide) (by decide) (by decide) h0)
        · exact absurd hx h2
        · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
            (by decide) (by decide) (by decide) h0)
        · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
            (by decide) (by decide) (by decide) h0)
        · exact absurd hx (small9_indep_ne hS (e := {1, 5, 6}) (by decide)
            (by decide) (by decide) (by decide) h6)
        · simp
        · exact absurd hx (small9_indep_ne hS (e := {6, 7, 8}) (by decide)
            (by decide) (by decide) (by decide) h6)
        · exact absurd hx (small9_indep_ne hS (e := {6, 7, 8}) (by decide)
            (by decide) (by decide) (by decide) h6)
      · by_cases h8 : (8 : Fin 9) ∈ S
        · refine Or.inr (Or.inr (Or.inr
            (ncard_le_two_of_subset_pair (a := 0) (b := 8) fun x hx ↦ ?_)))
          fin_cases x
          · simp
          · exact absurd hx (small9_indep_ne hS (e := {0, 1, 2}) (by decide)
              (by decide) (by decide) (by decide) h0)
          · exact absurd hx h2
          · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
              (by decide) (by decide) (by decide) h0)
          · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
              (by decide) (by decide) (by decide) h0)
          · exact absurd hx (small9_indep_ne hS (e := {2, 5, 8}) (by decide)
              (by decide) (by decide) (by decide) h8)
          · exact absurd hx h6
          · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
              (by decide) (by decide) (by decide) h8)
          · simp
        · refine Or.inr (Or.inl fun x hx ↦ ?_)
          fin_cases x
          · simp
          · exact absurd hx (small9_indep_ne hS (e := {0, 1, 2}) (by decide)
              (by decide) (by decide) (by decide) h0)
          · exact absurd hx h2
          · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
              (by decide) (by decide) (by decide) h0)
          · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
              (by decide) (by decide) (by decide) h0)
          · simp
          · exact absurd hx h6
          · simp
          · exact absurd hx h8
    · by_cases h1 : (1 : Fin 9) ∈ S
      · by_cases h3 : (3 : Fin 9) ∈ S
        · refine Or.inr (Or.inr (Or.inr
            (ncard_le_two_of_subset_pair (a := 1) (b := 3) fun x hx ↦ ?_)))
          fin_cases x
          · exact absurd hx h0
          · simp
          · exact absurd hx h2
          · simp
          · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
              (by decide) (by decide) (by decide) h3)
          · exact absurd hx (small9_indep_ne hS (e := {1, 2, 5}) (by decide)
              (by decide) (by decide) (by decide) h1)
          · exact absurd hx (small9_indep_ne hS (e := {1, 5, 6}) (by decide)
              (by decide) (by decide) (by decide) h1)
          · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
              (by decide) (by decide) (by decide) h3)
          · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
              (by decide) (by decide) (by decide) h3)
        · by_cases h7 : (7 : Fin 9) ∈ S
          · refine Or.inr (Or.inr (Or.inr
              (ncard_le_two_of_subset_pair (a := 1) (b := 7) fun x hx ↦ ?_)))
            fin_cases x
            · exact absurd hx h0
            · simp
            · exact absurd hx h2
            · exact absurd hx h3
            · exact absurd hx (small9_indep_ne hS (e := {2, 4, 7}) (by decide)
                (by decide) (by decide) (by decide) h7)
            · exact absurd hx (small9_indep_ne hS (e := {1, 2, 5}) (by decide)
                (by decide) (by decide) (by decide) h1)
            · exact absurd hx (small9_indep_ne hS (e := {1, 5, 6}) (by decide)
                (by decide) (by decide) (by decide) h1)
            · simp
            · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
                (by decide) (by decide) (by decide) h7)
          · refine Or.inr (Or.inr (Or.inl fun x hx ↦ ?_))
            fin_cases x
            · exact absurd hx h0
            · simp
            · exact absurd hx h2
            · exact absurd hx h3
            · simp
            · exact absurd hx (small9_indep_ne hS (e := {1, 2, 5}) (by decide)
                (by decide) (by decide) (by decide) h1)
            · exact absurd hx (small9_indep_ne hS (e := {1, 5, 6}) (by decide)
                (by decide) (by decide) (by decide) h1)
            · exact absurd hx h7
            · simp
      · refine Or.inr (Or.inr (Or.inr ?_))
        by_cases h3 : (3 : Fin 9) ∈ S
        · by_cases h5 : (5 : Fin 9) ∈ S
          · refine ncard_le_two_of_subset_pair (a := 3) (b := 5) fun x hx ↦ ?_
            fin_cases x
            · exact absurd hx h0
            · exact absurd hx h1
            · exact absurd hx h2
            · simp
            · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
                (by decide) (by decide) (by decide) h3)
            · simp
            · exact absurd hx (small9_indep_ne hS (e := {1, 5, 6}) (by decide)
                (by decide) (by decide) (by decide) h5)
            · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
                (by decide) (by decide) (by decide) h3)
            · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
                (by decide) (by decide) (by decide) h3)
          · refine ncard_le_two_of_subset_pair (a := 3) (b := 6) fun x hx ↦ ?_
            fin_cases x
            · exact absurd hx h0
            · exact absurd hx h1
            · exact absurd hx h2
            · simp
            · exact absurd hx (small9_indep_ne hS (e := {0, 3, 4}) (by decide)
                (by decide) (by decide) (by decide) h3)
            · exact absurd hx h5
            · simp
            · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
                (by decide) (by decide) (by decide) h3)
            · exact absurd hx (small9_indep_ne hS (e := {3, 7, 8}) (by decide)
                (by decide) (by decide) (by decide) h3)
        · by_cases h4 : (4 : Fin 9) ∈ S
          · by_cases h6 : (6 : Fin 9) ∈ S
            · refine ncard_le_two_of_subset_pair (a := 4) (b := 6) fun x hx ↦ ?_
              fin_cases x
              · exact absurd hx h0
              · exact absurd hx h1
              · exact absurd hx h2
              · exact absurd hx h3
              · simp
              · exact absurd hx (small9_indep_ne hS (e := {2, 4, 5}) (by decide)
                  (by decide) (by decide) (by decide) h4)
              · simp
              · exact absurd hx (small9_indep_ne hS (e := {6, 7, 8}) (by decide)
                  (by decide) (by decide) (by decide) h6)
              · exact absurd hx (small9_indep_ne hS (e := {6, 7, 8}) (by decide)
                  (by decide) (by decide) (by decide) h6)
            · refine ncard_le_two_of_subset_pair (a := 4) (b := 8) fun x hx ↦ ?_
              fin_cases x
              · exact absurd hx h0
              · exact absurd hx h1
              · exact absurd hx h2
              · exact absurd hx h3
              · simp
              · exact absurd hx (small9_indep_ne hS (e := {2, 4, 5}) (by decide)
                  (by decide) (by decide) (by decide) h4)
              · exact absurd hx h6
              · exact absurd hx (small9_indep_ne hS (e := {2, 4, 7}) (by decide)
                  (by decide) (by decide) (by decide) h4)
              · simp
          · by_cases h5 : (5 : Fin 9) ∈ S
            · refine ncard_le_two_of_subset_pair (a := 5) (b := 7) fun x hx ↦ ?_
              fin_cases x
              · exact absurd hx h0
              · exact absurd hx h1
              · exact absurd hx h2
              · exact absurd hx h3
              · exact absurd hx h4
              · simp
              · exact absurd hx (small9_indep_ne hS (e := {1, 5, 6}) (by decide)
                  (by decide) (by decide) (by decide) h5)
              · simp
              · exact absurd hx (small9_indep_ne hS (e := {2, 5, 8}) (by decide)
                  (by decide) (by decide) (by decide) h5)
            · by_cases h6 : (6 : Fin 9) ∈ S
              · refine ncard_le_two_of_subset_pair (a := 6) (b := 6) fun x hx ↦ ?_
                fin_cases x
                · exact absurd hx h0
                · exact absurd hx h1
                · exact absurd hx h2
                · exact absurd hx h3
                · exact absurd hx h4
                · exact absurd hx h5
                · simp
                · exact absurd hx (small9_indep_ne hS (e := {6, 7, 8}) (by decide)
                    (by decide) (by decide) (by decide) h6)
                · exact absurd hx (small9_indep_ne hS (e := {6, 7, 8}) (by decide)
                    (by decide) (by decide) (by decide) h6)
              · refine ncard_le_two_of_subset_pair (a := 7) (b := 8) fun x hx ↦ ?_
                fin_cases x
                · exact absurd hx h0
                · exact absurd hx h1
                · exact absurd hx h2
                · exact absurd hx h3
                · exact absurd hx h4
                · exact absurd hx h5
                · exact absurd hx h6
                · simp
                · simp

private lemma small9_indep_three_eq {S : Set (Fin 9)}
    (hS : small9Hypergraph.IsPairwiseIndepSet S) (hcard : 3 ≤ S.ncard) :
    S = {2, 3, 6} ∨ S = {0, 5, 7} ∨ S = {1, 4, 8} := by
  rcases small9_indep_classify hS with h | h | h | hle
  · refine Or.inl (Set.eq_of_subset_of_ncard_le h ?_ (Set.toFinite _))
    have hc : ({2, 3, 6} : Set (Fin 9)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    omega
  · refine Or.inr (Or.inl (Set.eq_of_subset_of_ncard_le h ?_ (Set.toFinite _)))
    have hc : ({0, 5, 7} : Set (Fin 9)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    omega
  · refine Or.inr (Or.inr (Set.eq_of_subset_of_ncard_le h ?_ (Set.toFinite _)))
    have hc : ({1, 4, 8} : Set (Fin 9)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    omega
  · omega

private lemma small9_isVertexCover_triples :
    small9Hypergraph.IsVertexCover {2, 3, 6} ∧
    small9Hypergraph.IsVertexCover {0, 5, 7} ∧
    small9Hypergraph.IsVertexCover {1, 4, 8} := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro e he
    obtain ⟨f, hf, rfl⟩ := small9_mem_edgeSet_iff.mp he
    simp only [small9EdgeFinsets, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals solve
      | refine ⟨0, ?_⟩; simp | refine ⟨1, ?_⟩; simp | refine ⟨2, ?_⟩; simp
      | refine ⟨3, ?_⟩; simp | refine ⟨4, ?_⟩; simp | refine ⟨5, ?_⟩; simp
      | refine ⟨6, ?_⟩; simp | refine ⟨7, ?_⟩; simp | refine ⟨8, ?_⟩; simp

/-- `small9Hypergraph` admits no complete 4-coloring. -/
theorem small9_not_hasCompleteColoring_four :
    ¬ small9Hypergraph.HasCompleteColoring 3 4 := by
  intro h4
  obtain ⟨c, hc⟩ := (Hypergraph.hasCompleteColoring_iff_fin (by decide : 1 ≤ 4)).mp h4
  have hex : ∃ a : Fin 4, 3 ≤ (Finset.univ.filter fun v : Fin 9 ↦ c v = a).card := by
    by_contra hlt
    push Not at hlt
    have hsum : ∑ a : Fin 4, (Finset.univ.filter fun v : Fin 9 ↦ c v = a).card = 9 := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : ∑ a : Fin 4, (Finset.univ.filter fun v : Fin 9 ↦ c v = a).card ≤
        ∑ _a : Fin 4, 2 := Finset.sum_le_sum fun a _ ↦ Nat.lt_succ_iff.mp (hlt a)
    simp at hle
    omega
  obtain ⟨a, ha⟩ := hex
  let S : Set (Fin 9) := V(small9Hypergraph) ∩ c ⁻¹' {a}
  have hSindep : small9Hypergraph.IsPairwiseIndepSet S := hc.2.1.isPairwiseIndepSet_preimage a
  have hScard : 3 ≤ S.ncard := by
    have hEq : (Finset.univ.filter fun v : Fin 9 ↦ c v = a : Set (Fin 9)) = S := by
      ext v
      simp [S]
    rwa [← Set.ncard_coe_finset, hEq] at ha
  have hcov : small9Hypergraph.IsVertexCover S := by
    rcases small9_indep_three_eq hSindep hScard with hS | hS | hS <;> rw [hS]
    · exact small9_isVertexCover_triples.1
    · exact small9_isVertexCover_triples.2.1
    · exact small9_isVertexCover_triples.2.2
  have hImg : (c '' S).encard ≤ (1 : ℕ∞) := by
    refine (Set.encard_le_encard (t := {a}) ?_).trans_eq (Set.encard_singleton a)
    rintro _ ⟨v, hv, rfl⟩
    exact hv.2
  exact hc.not_isVertexCover_of_encard_image_add_le small9Hypergraph_isUniform hcov hImg (by decide)

/-- Complete coloring interpolation fails for `small9Hypergraph`. -/
theorem small9_not_hasCompleteInterpolation :
    ¬ small9Hypergraph.HasCompleteInterpolation 3 := by
  intro hint
  have h3 : small9Hypergraph.HasCompleteColoring 3 3 :=
    Hypergraph.hasCompleteColoring_of_isCompleteColoring small9Coloring3_isCompleteColoring
  have h4 := hint 3 4 h3 small9Hypergraph_strongChromaticNumber.le (by decide)
    (by rw [small9Hypergraph_achromaticNumber]; decide)
  exact small9_not_hasCompleteColoring_four h4

/-- **Theorem (`\label{thm:9v}`, Section 3.1).** There exists a 3-uniform hypergraph `H` of
order `9` admitting a complete `χ(H)`-coloring and a complete `ψ(H)`-coloring with
`ψ(H) ≥ χ(H) + 2`, yet no complete `t`-coloring for any `t` with `χ(H) < t < ψ(H)`. -/
theorem thm_9v :
    ∃ (V : Type) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform 3 ∧
      H.order = 9 ∧
      H.HasCompleteColoring 3 H.strongChromaticNumber ∧
      H.HasCompleteColoring 3 (H.achromaticNumber 3) ∧
      H.strongChromaticNumber + 2 ≤ H.achromaticNumber 3 ∧
      (∀ t : ℕ, H.strongChromaticNumber < t → t < H.achromaticNumber 3 →
        ¬ H.HasCompleteColoring 3 t) ∧
      ¬ H.HasCompleteInterpolation 3 := by
  refine ⟨Fin 9, small9Hypergraph, small9Hypergraph_vertexSet ▸ Set.finite_univ,
    small9Hypergraph_isUniform, small9Hypergraph_order, ?_, ?_, ?_, ?_,
    small9_not_hasCompleteInterpolation⟩
  · rw [small9Hypergraph_strongChromaticNumber]
    exact Hypergraph.hasCompleteColoring_of_isCompleteColoring small9Coloring3_isCompleteColoring
  · rw [small9Hypergraph_achromaticNumber]
    exact Hypergraph.hasCompleteColoring_of_isCompleteColoring small9Coloring5_isCompleteColoring
  · rw [small9Hypergraph_strongChromaticNumber, small9Hypergraph_achromaticNumber]
  · intro t ht1 ht2
    rw [small9Hypergraph_strongChromaticNumber] at ht1
    rw [small9Hypergraph_achromaticNumber] at ht2
    have ht4 : t = 4 := by omega
    subst ht4
    exact small9_not_hasCompleteColoring_four

end Section3_1

/-! ### Section 1: Edwards–Rzazewski Problems A and B -/

section Section1Problems

/-- **Problem A (`\label{prob:3}`, Edwards–Rzazewski 2020).** Positive answer: there exists a
finite 3-uniform hypergraph admitting complete `χ(H)`- and `ψ(H)`-colorings for which the
complete coloring interpolation property fails. -/
theorem edwards_rzazewski_problem_3 :
    ∃ (V : Type) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform 3 ∧
      H.HasCompleteColoring 3 H.strongChromaticNumber ∧
      H.HasCompleteColoring 3 (H.achromaticNumber 3) ∧
      ¬ H.HasCompleteInterpolation 3 := by
  obtain ⟨V, H, hV, hu, -, hχ, hψ, -, -, hno⟩ := thm_9v
  exact ⟨V, H, hV, hu, hχ, hψ, hno⟩

/-- **Problem B (`\label{prob:4}`, Edwards–Rzazewski 2020).** Positive answer: there exists a
finite `k`-uniform hypergraph `H` (`k ≥ 2`) admitting complete `χ(H)`- and `ψ(H)`-colorings
with `ψ(H) ≥ χ(H) + 2` and no complete `t`-coloring for every `t` satisfying
`χ(H) < t < ψ(H)`. -/
theorem edwards_rzazewski_problem_4 :
    ∃ (V : Type) (H : Hypergraph V) (k : ℕ),
      V(H).Finite ∧
      2 ≤ k ∧
      H.IsUniform k ∧
      H.HasCompleteColoring k H.strongChromaticNumber ∧
      H.HasCompleteColoring k (H.achromaticNumber k) ∧
      H.strongChromaticNumber + 2 ≤ H.achromaticNumber k ∧
      ∀ t : ℕ, H.strongChromaticNumber < t → t < H.achromaticNumber k →
        ¬ H.HasCompleteColoring k t := by
  obtain ⟨V, H, hV, hu, -, hχ, hψ, hgap, hno, -⟩ := thm_9v
  exact ⟨V, H, 3, hV, by decide, hu, hχ, hψ, hgap, hno⟩

end Section1Problems

/-! ### Section 3.2: A 3-regular 3-uniform hypergraph of order 15 -/

section Section3_2

/-- The hyperedge `e_{i,j} = {(i, j + 1)} ∪ {(t, j) | t ≠ i}` on `Fin 3 × Fin 5`. -/
def cubic15Edge (i : Fin 3) (j : Fin 5) : Set (Fin 3 × Fin 5) :=
  {(i, j + 1)} ∪ {(t, j) | t ≠ i}

/-- Definitional unfolding of `cubic15Edge`. -/
lemma cubic15Edge_def (i : Fin 3) (j : Fin 5) :
    cubic15Edge i j = {(i, j + 1)} ∪ {(t, j) | t ≠ i} := by rfl

/-- Membership characterization for `cubic15Edge i j`. -/
@[simp, grind =]
theorem mem_cubic15Edge_iff {i : Fin 3} {j : Fin 5} {p : Fin 3 × Fin 5} :
    p ∈ cubic15Edge i j ↔ p = (i, j + 1) ∨ (p.2 = j ∧ p.1 ≠ i) := by
  rw [cubic15Edge_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨hj, hi⟩
    exact ⟨p.1, hi, Prod.ext rfl hj.symm⟩

private def cubic15EdgeFinset (i : Fin 3) (j : Fin 5) : Finset (Fin 3 × Fin 5) :=
  insert (i, j + 1) ((Finset.univ.filter (· ≠ i)).image (·, j))

private lemma coe_cubic15EdgeFinset (i : Fin 3) (j : Fin 5) :
    (cubic15EdgeFinset i j : Set (Fin 3 × Fin 5)) = cubic15Edge i j := by
  ext p
  simp only [Finset.mem_coe, cubic15EdgeFinset, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_cubic15Edge_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨hj, hi⟩
    exact ⟨p.1, hi, Prod.ext rfl hj.symm⟩

private lemma fin5_add_one_ne_self (j : Fin 5) : j + 1 ≠ j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one] at hval
  omega

private lemma card_cubic15EdgeFinset (i : Fin 3) (j : Fin 5) :
    #(cubic15EdgeFinset i j) = 3 := by
  have hnot : (i, j + 1) ∉ (Finset.univ.filter (· ≠ i)).image (·, j) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    rintro ⟨t, -, -, h⟩
    exact fin5_add_one_ne_self j h.symm
  have hinj : Function.Injective (fun t : Fin 3 ↦ (t, j)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hcard : #(Finset.univ.filter (· ≠ i)) = 2 := by
    fin_cases i <;> decide
  rw [cubic15EdgeFinset, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    hcard]

private lemma cubic15Edge_injective :
    Function.Injective (fun p : Fin 3 × Fin 5 ↦ cubic15Edge p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  have hmem : (i₁, j₁ + 1) ∈ cubic15Edge i₂ j₂ :=
    heq ▸ (mem_cubic15Edge_iff.mpr (Or.inl rfl))
  rcases mem_cubic15Edge_iff.mp hmem with h1 | ⟨h2, _⟩
  · obtain ⟨rfl, hj⟩ := Prod.ext_iff.mp h1
    exact Prod.ext rfl (add_right_cancel hj)
  · dsimp only at h2
    have hmem2 : ∃ t : Fin 3, t ≠ i₁ := by
      fin_cases i₁
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨t, ht⟩ := hmem2
    have ht_mem : (t, j₁) ∈ cubic15Edge i₂ j₂ :=
      heq ▸ (mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, ht⟩))
    rcases mem_cubic15Edge_iff.mp ht_mem with h1 | ⟨h3, _⟩
    · have hj : j₁ = j₂ + 1 := (Prod.ext_iff.mp h1).2
      have hbad : j₁ + 1 + 1 = j₁ := by rw [h2, hj]
      have hval := congrArg Fin.val hbad
      simp only [Fin.val_add, Fin.val_one] at hval
      omega
    · dsimp only at h3
      have hj : j₁ = j₂ := h3
      exact absurd (h2.trans hj.symm) (fin5_add_one_ne_self j₁)

/-- The 15-vertex, 15-edge, 3-regular, 3-uniform hypergraph from Section 3.2. -/
def cubic15Hypergraph : Hypergraph (Fin 3 × Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.range (fun p : Fin 3 × Fin 5 ↦ cubic15Edge p.1 p.2)
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `cubic15Hypergraph` is `Set.univ`. -/
@[simp]
theorem cubic15Hypergraph_vertexSet : V(cubic15Hypergraph) = Set.univ := by rfl

/-- The hyperedge set of `cubic15Hypergraph` is the range of `cubic15Edge`. -/
theorem cubic15Hypergraph_edgeSet :
    E(cubic15Hypergraph) = Set.range (fun p : Fin 3 × Fin 5 ↦ cubic15Edge p.1 p.2) := by rfl

/-- Membership characterization for hyperedges of `cubic15Hypergraph`. -/
@[simp, grind =]
theorem mem_cubic15Hypergraph_edgeSet {e : Set (Fin 3 × Fin 5)} :
    e ∈ E(cubic15Hypergraph) ↔ ∃ (i : Fin 3) (j : Fin 5), cubic15Edge i j = e := by
  rw [cubic15Hypergraph_edgeSet]
  simp

/-- `cubic15Hypergraph` is 3-uniform. -/
theorem cubic15Hypergraph_isUniform : cubic15Hypergraph.IsUniform 3 := by
  intro e he
  obtain ⟨i, j, rfl⟩ := mem_cubic15Hypergraph_edgeSet.mp he
  rw [← coe_cubic15EdgeFinset i j]
  exact ⟨(cubic15EdgeFinset i j).finite_toSet, by rw [Set.ncard_coe_finset, card_cubic15EdgeFinset]⟩

/-- `cubic15Hypergraph` has order `15`. -/
theorem cubic15Hypergraph_order : cubic15Hypergraph.order = 15 := by
  rw [Hypergraph.order_def, cubic15Hypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- `cubic15Hypergraph` has `15` hyperedges. -/
theorem cubic15Hypergraph_size : cubic15Hypergraph.size = 15 := by
  rw [Hypergraph.size_def, cubic15Hypergraph_edgeSet, ← Set.image_univ,
    Set.ncard_image_of_injective _ cubic15Edge_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- `cubic15Hypergraph` is 3-regular. -/
theorem cubic15Hypergraph_isRegularOfDegree : cubic15Hypergraph.IsRegularOfDegree 3 := by
  rw [Hypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ cubic15Hypergraph_vertexSet]
  rintro ⟨a, b⟩
  let incIdx : Finset (Fin 3 × Fin 5) :=
    insert (a, b - 1) ((Finset.univ.filter (· ≠ a)).image (·, b))
  have hnot : (a, b - 1) ∉ (Finset.univ.filter (· ≠ a)).image (·, b) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    rintro ⟨t, -, -, h⟩
    have h1 : b + 1 = b - 1 + 1 := congrArg (· + 1) h
    rw [sub_add_cancel] at h1
    exact fin5_add_one_ne_self b h1
  have hinj : Function.Injective (fun t : Fin 3 ↦ (t, b)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hcard : #(Finset.univ.filter (· ≠ a)) = 2 := by
    fin_cases a <;> decide
  have hinc_card : #incIdx = 3 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, hcard]
  have hinc_eq : cubic15Hypergraph.incEdges (a, b) =
      (fun p : Fin 3 × Fin 5 ↦ cubic15Edge p.1 p.2) '' (incIdx : Set (Fin 3 × Fin 5)) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_cubic15Hypergraph_edgeSet, Set.mem_image,
      Finset.mem_coe, incIdx, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, j, rfl⟩, hab⟩
      rcases mem_cubic15Edge_iff.mp hab with h1 | ⟨h2, hne⟩
      · obtain ⟨rfl, hj⟩ := Prod.ext_iff.mp h1
        dsimp only at hj
        have hj' : j = b - 1 := eq_sub_of_add_eq hj.symm
        exact ⟨(a, b - 1), Or.inl rfl, by rw [hj']⟩
      · exact ⟨(i, j), Or.inr ⟨i, hne.symm, Prod.ext rfl h2⟩, rfl⟩
    · rintro ⟨p, (h1 | ⟨t, ht, h2⟩), rfl⟩
      · subst h1
        refine ⟨⟨a, b - 1, rfl⟩, mem_cubic15Edge_iff.mpr (Or.inl ?_)⟩
        simp [sub_add_cancel]
      · subst h2
        exact ⟨⟨t, b, rfl⟩, mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, ht.symm⟩)⟩
  rw [Hypergraph.degree_def, hinc_eq, Set.ncard_image_of_injective _ cubic15Edge_injective,
    Set.ncard_coe_finset, hinc_card]

/-- The complete 3-coloring `p ↦ p.1` of `cubic15Hypergraph`. -/
def cubic15Coloring3 : Fin 3 × Fin 5 → Fin 3 :=
  fun p ↦ p.1

/-- Definitional unfolding of `cubic15Coloring3`. -/
lemma cubic15Coloring3_def : cubic15Coloring3 = fun p : Fin 3 × Fin 5 ↦ p.1 := by rfl

/-- Evaluation of `cubic15Coloring3`. -/
@[simp, grind =]
theorem cubic15Coloring3_apply (p : Fin 3 × Fin 5) : cubic15Coloring3 p = p.1 := by rfl

/-- `cubic15Coloring3` is a complete 3-coloring of `cubic15Hypergraph`. -/
theorem cubic15Coloring3_isCompleteColoring :
    cubic15Hypergraph.IsCompleteColoring 3 3 cubic15Coloring3 := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin cubic15Hypergraph_vertexSet
    (fun i ↦ ⟨(i, 0), rfl⟩) ?_ ?_
  · intro e he p hp q hq hpq
    obtain ⟨i, j, rfl⟩ := mem_cubic15Hypergraph_edgeSet.mp he
    simp only [cubic15Coloring3_apply] at hpq
    rcases mem_cubic15Edge_iff.mp hp with hp1 | ⟨hp2, hpi⟩ <;>
      rcases mem_cubic15Edge_iff.mp hq with hq1 | ⟨hq2, hqi⟩
    · exact hp1.trans hq1.symm
    · rw [hp1] at hpq
      exact absurd hpq hqi.symm
    · rw [hq1] at hpq
      exact absurd hpq hpi
    · exact Prod.ext hpq (hp2.trans hq2.symm)
  · intro s hs
    have hsuniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs)
    refine ⟨cubic15Edge 0 0, mem_cubic15Hypergraph_edgeSet.mpr ⟨0, 0, rfl⟩, ?_⟩
    rw [hsuniv, Finset.coe_univ]
    intro c _
    fin_cases c
    · exact ⟨(0, 1), mem_cubic15Edge_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨(1, 0), mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, by decide⟩), rfl⟩
    · exact ⟨(2, 0), mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, by decide⟩), rfl⟩

/-- The complete 5-coloring of `cubic15Hypergraph` (columns `(0,1,2), (0,3,4), (2,3,1),
(4,0,1), (4,3,2)`). -/
def cubic15Coloring5 : Fin 3 × Fin 5 → Fin 5 :=
  fun p ↦ (![![0, 1, 2], ![0, 3, 4], ![2, 3, 1], ![4, 0, 1], ![4, 3, 2]] :
    Fin 5 → Fin 3 → Fin 5) p.2 p.1

/-- Definitional unfolding of `cubic15Coloring5`. -/
lemma cubic15Coloring5_def :
    cubic15Coloring5 = fun p : Fin 3 × Fin 5 ↦
      (![![0, 1, 2], ![0, 3, 4], ![2, 3, 1], ![4, 0, 1], ![4, 3, 2]] :
        Fin 5 → Fin 3 → Fin 5) p.2 p.1 := by rfl

private def cubic15Witness5 (s : Finset (Fin 5)) : Fin 3 × Fin 5 :=
  if s = {0, 1, 2} then (0, 0)
  else if s = {0, 1, 3} then (2, 1)
  else if s = {0, 1, 4} then (2, 0)
  else if s = {0, 2, 3} then (1, 0)
  else if s = {0, 2, 4} then (2, 3)
  else if s = {0, 3, 4} then (1, 1)
  else if s = {1, 2, 3} then (2, 2)
  else if s = {1, 2, 4} then (1, 4)
  else if s = {1, 3, 4} then (0, 2)
  else (0, 1)

/-- `cubic15Coloring5` is a complete 5-coloring of `cubic15Hypergraph`. -/
theorem cubic15Coloring5_isCompleteColoring :
    cubic15Hypergraph.IsCompleteColoring 3 5 cubic15Coloring5 := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin cubic15Hypergraph_vertexSet ?_ ?_ ?_
  · intro c
    fin_cases c
    · exact ⟨(0, 0), by rw [cubic15Coloring5_def]; decide⟩
    · exact ⟨(1, 0), by rw [cubic15Coloring5_def]; decide⟩
    · exact ⟨(2, 0), by rw [cubic15Coloring5_def]; decide⟩
    · exact ⟨(1, 1), by rw [cubic15Coloring5_def]; decide⟩
    · exact ⟨(2, 1), by rw [cubic15Coloring5_def]; decide⟩
  · intro e he
    obtain ⟨i, j, rfl⟩ := mem_cubic15Hypergraph_edgeSet.mp he
    rw [← coe_cubic15EdgeFinset i j]
    have hcard : ∀ p : Fin 3 × Fin 5,
        ((cubic15EdgeFinset p.1 p.2).image
          (fun q : Fin 3 × Fin 5 ↦ (![![0, 1, 2], ![0, 3, 4], ![2, 3, 1], ![4, 0, 1],
            ![4, 3, 2]] : Fin 5 → Fin 3 → Fin 5) q.2 q.1)).card = 3 := by
      decide
    have hfin : ((cubic15EdgeFinset i j).image cubic15Coloring5).card =
        (cubic15EdgeFinset i j).card := by
      rw [cubic15Coloring5_def, hcard (i, j), card_cubic15EdgeFinset]
    exact Finset.card_image_iff.mp hfin
  · intro s hs
    have hsub : ∀ t : Finset (Fin 5), t.card = 3 →
        t ⊆ (cubic15EdgeFinset (cubic15Witness5 t).1 (cubic15Witness5 t).2).image
          (fun q : Fin 3 × Fin 5 ↦ (![![0, 1, 2], ![0, 3, 4], ![2, 3, 1], ![4, 0, 1],
            ![4, 3, 2]] : Fin 5 → Fin 3 → Fin 5) q.2 q.1) := by
      decide
    refine ⟨cubic15Edge (cubic15Witness5 s).1 (cubic15Witness5 s).2,
      mem_cubic15Hypergraph_edgeSet.mpr ⟨_, _, rfl⟩, ?_⟩
    rw [← coe_cubic15EdgeFinset, cubic15Coloring5_def]
    simpa [Finset.coe_image] using Finset.coe_subset.mpr (hsub s hs)

/-- The strong chromatic number of `cubic15Hypergraph` is `3`. -/
theorem cubic15Hypergraph_strongChromaticNumber :
    cubic15Hypergraph.strongChromaticNumber = 3 := by
  refine le_antisymm cubic15Coloring3_isCompleteColoring.strongChromaticNumber_le ?_
  have hV : V(cubic15Hypergraph).Finite := cubic15Hypergraph_vertexSet ▸ Set.finite_univ
  exact cubic15Hypergraph_isUniform.le_strongChromaticNumber hV
    ⟨cubic15Edge 0 0, mem_cubic15Hypergraph_edgeSet.mpr ⟨0, 0, rfl⟩⟩

/-- The 3-uniform achromatic number of `cubic15Hypergraph` is `5`. -/
theorem cubic15Hypergraph_achromaticNumber :
    cubic15Hypergraph.achromaticNumber 3 = 5 := by
  have hV : V(cubic15Hypergraph).Finite := cubic15Hypergraph_vertexSet ▸ Set.finite_univ
  refine le_antisymm ?_ ?_
  · refine cubic15Hypergraph_isUniform.achromaticNumber_le_of_size_lt_choose (Set.toFinite _) ?_
    rw [cubic15Hypergraph_size]
    decide
  · exact Hypergraph.le_achromaticNumber hV
      (Hypergraph.hasCompleteColoring_of_isCompleteColoring cubic15Coloring5_isCompleteColoring)

/-- The `i`-th row part `X_i = {(i, j) | j : Fin 5}` of `cubic15Hypergraph`. -/
def cubic15Part (i : Fin 3) : Set (Fin 3 × Fin 5) :=
  {p | p.1 = i}

/-- Definitional unfolding of `cubic15Part`. -/
lemma cubic15Part_def (i : Fin 3) : cubic15Part i = {p | p.1 = i} := by rfl

/-- Membership characterization for `cubic15Part`. -/
@[simp, grind =]
theorem mem_cubic15Part_iff {i : Fin 3} {p : Fin 3 × Fin 5} :
    p ∈ cubic15Part i ↔ p.1 = i := by
  rw [cubic15Part_def]
  rfl

/-- The `j`-th column `Y_j = {(i, j) | i : Fin 3}` of `cubic15Hypergraph`. -/
def cubic15Col (j : Fin 5) : Set (Fin 3 × Fin 5) :=
  {p | p.2 = j}

/-- Definitional unfolding of `cubic15Col`. -/
lemma cubic15Col_def (j : Fin 5) : cubic15Col j = {p | p.2 = j} := by rfl

/-- Membership characterization for `cubic15Col`. -/
@[simp, grind =]
theorem mem_cubic15Col_iff {j : Fin 5} {p : Fin 3 × Fin 5} :
    p ∈ cubic15Col j ↔ p.2 = j := by
  rw [cubic15Col_def]
  rfl

private lemma cubic15_indep_col_subsingleton {S : Set (Fin 3 × Fin 5)}
    (hS : cubic15Hypergraph.IsPairwiseIndepSet S) (j : Fin 5) :
    (S ∩ cubic15Col j).Subsingleton := by
  rintro ⟨t₁, j₁⟩ ⟨ht₁, hj₁⟩ ⟨t₂, j₂⟩ ⟨ht₂, hj₂⟩
  simp only [mem_cubic15Col_iff] at hj₁ hj₂
  subst hj₁ hj₂
  by_contra hne
  have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg (·, j₂) h)
  have hex : ∃ i : Fin 3, i ≠ t₁ ∧ i ≠ t₂ := by
    fin_cases t₁ <;> fin_cases t₂
    · exact absurd rfl htne
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl htne
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl htne
  obtain ⟨i, hi1, hi2⟩ := hex
  have he : cubic15Edge i j₂ ∈ E(cubic15Hypergraph) :=
    mem_cubic15Hypergraph_edgeSet.mpr ⟨i, j₂, rfl⟩
  have h1 : (t₁, j₂) ∈ cubic15Edge i j₂ := mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, hi1.symm⟩)
  have h2 : (t₂, j₂) ∈ cubic15Edge i j₂ := mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, hi2.symm⟩)
  exact hne (hS.2 _ he ⟨h1, ht₁⟩ ⟨h2, ht₂⟩)

private lemma cubic15_indep_consecutive_row_eq {S : Set (Fin 3 × Fin 5)}
    (hS : cubic15Hypergraph.IsPairwiseIndepSet S) {t i : Fin 3} {j : Fin 5}
    (ht : (t, j) ∈ S) (hi : (i, j + 1) ∈ S) : t = i := by
  by_contra hne
  have he : cubic15Edge i j ∈ E(cubic15Hypergraph) :=
    mem_cubic15Hypergraph_edgeSet.mpr ⟨i, j, rfl⟩
  have h1 : (t, j) ∈ cubic15Edge i j := mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, hne⟩)
  have h2 : (i, j + 1) ∈ cubic15Edge i j := mem_cubic15Edge_iff.mpr (Or.inl rfl)
  have heq := hS.2 _ he ⟨h1, ht⟩ ⟨h2, hi⟩
  exact fin5_add_one_ne_self j (Prod.ext_iff.mp heq).2.symm

private lemma cubic15_indep_four_subset_part {S : Set (Fin 3 × Fin 5)}
    (hS : cubic15Hypergraph.IsPairwiseIndepSet S) (h4 : 4 ≤ S.ncard) :
    ∃ i : Fin 3, S ⊆ cubic15Part i := by
  let Sfin : Finset (Fin 3 × Fin 5) := (Set.toFinite S).toFinset
  let J : Finset (Fin 5) := Sfin.image Prod.snd
  have hinj : Set.InjOn Prod.snd S := by
    rintro ⟨t₁, j₁⟩ h1 ⟨t₂, j₂⟩ h2 hj
    exact cubic15_indep_col_subsingleton hS j₂ ⟨h1, hj⟩ ⟨h2, rfl⟩
  have hJcard : #J = S.ncard := by
    dsimp only [J]
    rw [Finset.card_image_of_injOn (by simpa [Sfin] using hinj),
      ← Set.ncard_coe_finset Sfin, Set.Finite.coe_toFinset]
  have hJ4 : 4 ≤ #J := by omega
  have hcomp_card : #(Finset.univ \ J) ≤ 1 := by
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) J
    have huniv : #(Finset.univ : Finset (Fin 5)) = 5 := Fintype.card_fin 5
    have hinter : (Finset.univ ∩ J) = J := Finset.univ_inter J
    rw [huniv, hinter] at hle
    omega
  have hex_k : ∃ k : Fin 5, ∀ j : Fin 5, j ≠ k → j ∈ J := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcomp_card with h0 | h1
    · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact ⟨0, fun j _ ↦ h0 (Finset.mem_univ j)⟩
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      refine ⟨k, fun j hj ↦ ?_⟩
      by_contra hnot
      have hmem : j ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩
      rw [hk, Finset.mem_singleton] at hmem
      exact hj hmem
  obtain ⟨k, hk⟩ := hex_k
  have hk1 : k + 1 ∈ J := hk (k + 1) (fin5_add_one_ne_self k)
  have hk2 : k + 2 ∈ J := hk (k + 2) (fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_add] at hv
    omega)
  have hk3 : k + 3 ∈ J := hk (k + 3) (fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_add] at hv
    omega)
  have hk4 : k + 4 ∈ J := hk (k + 4) (fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_add] at hv
    omega)
  have memJ_iff : ∀ j : Fin 5, j ∈ J ↔ ∃ i : Fin 3, (i, j) ∈ S := fun j ↦ by
    simp only [J, Finset.mem_image, Sfin, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨p, hp, hj⟩ ↦ ⟨p.1, by rw [← hj]; exact hp⟩, fun ⟨i, hi⟩ ↦ ⟨(i, j), hi, rfl⟩⟩
  obtain ⟨i₁, hi₁⟩ := (memJ_iff (k + 1)).mp hk1
  obtain ⟨i₂, hi₂⟩ := (memJ_iff (k + 2)).mp hk2
  obtain ⟨i₃, hi₃⟩ := (memJ_iff (k + 3)).mp hk3
  obtain ⟨i₄, hi₄⟩ := (memJ_iff (k + 4)).mp hk4
  have h12 : i₁ = i₂ :=
    cubic15_indep_consecutive_row_eq hS hi₁ (by simpa [add_assoc] using hi₂)
  have h23 : i₂ = i₃ :=
    cubic15_indep_consecutive_row_eq hS hi₂ (by simpa [add_assoc] using hi₃)
  have h34 : i₃ = i₄ :=
    cubic15_indep_consecutive_row_eq hS hi₃ (by simpa [add_assoc] using hi₄)
  refine ⟨i₁, fun ⟨t, j⟩ ht ↦ ?_⟩
  simp only [mem_cubic15Part_iff]
  have hjeq : j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 ∨ j = k + 4 := by
    fin_cases j <;> fin_cases k <;> decide
  rcases hjeq with hj0 | hj1 | hj2 | hj3 | hj4
  · have h4k : k + 4 + 1 = j := by
      calc k + 4 + 1 = k + (4 + 1 : Fin 5) := add_assoc k 4 1
        _ = j := by rw [← hj0]; simp
    have h4t : i₄ = t :=
      cubic15_indep_consecutive_row_eq hS hi₄ (h4k.symm ▸ ht)
    exact (h4t.symm.trans (h34.symm.trans (h23.symm.trans h12.symm)))
  · rw [hj1] at ht
    exact (Prod.ext_iff.mp (cubic15_indep_col_subsingleton hS (k + 1) ⟨ht, rfl⟩ ⟨hi₁, rfl⟩)).1
  · rw [hj2] at ht
    exact (Prod.ext_iff.mp
      (cubic15_indep_col_subsingleton hS (k + 2) ⟨ht, rfl⟩ ⟨hi₂, rfl⟩)).1.trans h12.symm
  · rw [hj3] at ht
    exact (Prod.ext_iff.mp
      (cubic15_indep_col_subsingleton hS (k + 3) ⟨ht, rfl⟩ ⟨hi₃, rfl⟩)).1.trans
        (h23.symm.trans h12.symm)
  · rw [hj4] at ht
    exact (Prod.ext_iff.mp
      (cubic15_indep_col_subsingleton hS (k + 4) ⟨ht, rfl⟩ ⟨hi₄, rfl⟩)).1.trans
        (h34.symm.trans (h23.symm.trans h12.symm))

private lemma cubic15Part_isVertexCover (i : Fin 3) :
    cubic15Hypergraph.IsVertexCover (cubic15Part i) := by
  intro e he
  obtain ⟨a, j, rfl⟩ := mem_cubic15Hypergraph_edgeSet.mp he
  by_cases hia : i = a
  · subst hia
    exact ⟨(i, j + 1), mem_cubic15Edge_iff.mpr (Or.inl rfl), by simp⟩
  · exact ⟨(i, j), mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, hia⟩), by simp⟩

private lemma cubic15Part_ncard (i : Fin 3) : (cubic15Part i).ncard = 5 := by
  have heq : cubic15Part i = (fun j : Fin 5 ↦ (i, j)) '' Set.univ := by
    ext ⟨a, b⟩
    simp only [mem_cubic15Part_iff, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨b, h.symm, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha.symm⟩
  have hinj : Function.Injective (fun j : Fin 5 ↦ (i, j)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
  rw [heq, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma fin_five_three_consecutive {S : Finset (Fin 5)} (hS : #S = 3) :
    ∃ x ∈ S, x + 1 ∈ S := by
  by_contra hno
  push Not at hno
  have hdisj : Disjoint S (S.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro y hy hym
    rw [Finset.mem_image] at hym
    obtain ⟨x, hx, rfl⟩ := hym
    exact hno x hx hy
  have hinj : Function.Injective (fun x : Fin 5 ↦ x + 1) := fun _ _ h ↦ add_right_cancel h
  have hle : #(S ∪ S.image (· + 1)) ≤ #(Finset.univ : Finset (Fin 5)) :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, hS,
    Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- `cubic15Hypergraph` admits no complete 4-coloring. -/
theorem cubic15_not_hasCompleteColoring_four :
    ¬ cubic15Hypergraph.HasCompleteColoring 3 4 := by
  intro h4
  obtain ⟨c, hc⟩ := (Hypergraph.hasCompleteColoring_iff_fin (by decide : 1 ≤ 4)).mp h4
  let fib (a : Fin 4) : Finset (Fin 3 × Fin 5) := Finset.univ.filter fun p ↦ c p = a
  have hsum : ∑ a : Fin 4, #(fib a) = 15 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hle4 : ∀ a : Fin 4, #(fib a) ≤ 4 := by
    intro a
    by_contra hge5
    have h5 : 5 ≤ #(fib a) := by omega
    let Ca : Set (Fin 3 × Fin 5) := V(cubic15Hypergraph) ∩ c ⁻¹' {a}
    have hCa_eq : (fib a : Set (Fin 3 × Fin 5)) = Ca := by
      ext p
      simp [fib, Ca]
    have hCa_ncard : 5 ≤ Ca.ncard := by
      rwa [← Set.ncard_coe_finset, hCa_eq] at h5
    have hCa_indep : cubic15Hypergraph.IsPairwiseIndepSet Ca := hc.2.1.isPairwiseIndepSet_preimage a
    obtain ⟨i, hi⟩ := cubic15_indep_four_subset_part hCa_indep (by omega)
    have hCa_eq_part : Ca = cubic15Part i :=
      Set.eq_of_subset_of_ncard_le hi (by rw [cubic15Part_ncard]; omega) (Set.toFinite _)
    have hImg : (c '' cubic15Part i).encard ≤ (1 : ℕ∞) := by
      rw [← hCa_eq_part]
      refine (Set.encard_le_encard (t := {a}) ?_).trans_eq (Set.encard_singleton a)
      rintro _ ⟨p, hp, rfl⟩
      exact hp.2
    exact hc.not_isVertexCover_of_encard_image_add_le cubic15Hypergraph_isUniform
      (cubic15Part_isVertexCover i) hImg (by decide)
  have hex3 : ∃ a₀ : Fin 4, #(fib a₀) ≤ 3 := by
    by_contra hge4
    push Not at hge4
    have h16 : 16 ≤ ∑ a : Fin 4, #(fib a) := by
      calc (16 : ℕ) = ∑ _a : Fin 4, 4 := by simp
        _ ≤ ∑ a : Fin 4, #(fib a) := Finset.sum_le_sum fun a _ ↦ hge4 a
    omega
  obtain ⟨a₀, ha₀_le⟩ := hex3
  have hrest_eq4 : ∀ a : Fin 4, a ≠ a₀ → #(fib a) = 4 := by
    intro a ha
    by_contra hne
    have ha_le3 : #(fib a) ≤ 3 := by
      have := hle4 a
      omega
    have hsum_le : ∑ b : Fin 4, #(fib b) ≤ 14 := by
      have hsplit : ∀ b : Fin 4, #(fib b) ≤
          if b = a₀ then 3 else if b = a then 3 else 4 := fun b ↦ by
        split_ifs with hb0 hba
        · exact hb0 ▸ ha₀_le
        · exact hba ▸ ha_le3
        · exact hle4 b
      have hsum_if : ∑ b : Fin 4, (if b = a₀ then 3 else if b = a then 3 else 4) = 14 := by
        have hs1 : ∑ b ∈ Finset.univ.erase a₀, (if b = a then 3 else 4) = 11 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)]
          simp only [ite_true]
          have hcard_er : #((Finset.univ.erase a₀).erase a) = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
          have hsum_er : ∑ b ∈ (Finset.univ.erase a₀).erase a, (if b = a then 3 else 4) =
              ∑ _b ∈ (Finset.univ.erase a₀).erase a, 4 := Finset.sum_congr rfl fun b hb ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hb).1]
          rw [hsum_er, Finset.sum_const, hcard_er, smul_eq_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        simp only [ite_true]
        have hcongr : ∑ b ∈ Finset.univ.erase a₀,
            (if b = a₀ then 3 else if b = a then 3 else 4) =
            ∑ b ∈ Finset.univ.erase a₀, (if b = a then 3 else 4) :=
          Finset.sum_congr rfl fun b hb ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hb).1]
        rw [hcongr, hs1]
      exact (Finset.sum_le_sum fun b _ ↦ hsplit b).trans_eq hsum_if
    omega
  have ha₀_eq3 : #(fib a₀) = 3 := by
    have hsplit : ∑ b : Fin 4, #(fib b) = #(fib a₀) + 12 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have hcongr : ∑ b ∈ Finset.univ.erase a₀, #(fib b) =
          ∑ _b ∈ Finset.univ.erase a₀, 4 := Finset.sum_congr rfl fun b hb ↦
        hrest_eq4 b (Finset.mem_erase.mp hb).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hrest_part : ∀ a : Fin 4, a ≠ a₀ →
      ∃ i : Fin 3, (fib a : Set (Fin 3 × Fin 5)) ⊆ cubic15Part i := by
    intro a ha
    let Ca : Set (Fin 3 × Fin 5) := V(cubic15Hypergraph) ∩ c ⁻¹' {a}
    have hCa_eq : (fib a : Set (Fin 3 × Fin 5)) = Ca := by
      ext p; simp [fib, Ca]
    have hCa_ncard : 4 ≤ Ca.ncard := by
      rw [← hCa_eq, Set.ncard_coe_finset, hrest_eq4 a ha]
    rw [hCa_eq]
    exact cubic15_indep_four_subset_part (hc.2.1.isPairwiseIndepSet_preimage a) hCa_ncard
  have hpart_disj_diff : ∀ {a₁ a₂ : Fin 4} {i : Fin 3}, a₁ ≠ a₀ → a₂ ≠ a₀ →
      (fib a₁ : Set (Fin 3 × Fin 5)) ⊆ cubic15Part i →
      (fib a₂ : Set (Fin 3 × Fin 5)) ⊆ cubic15Part i → a₁ = a₂ := by
    intro a₁ a₂ i h1 h2 hs1 hs2
    by_contra hne
    have hdisj : Disjoint (fib a₁) (fib a₂) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [fib, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
    have hsub : ((fib a₁ ∪ fib a₂ : Finset (Fin 3 × Fin 5)) : Set (Fin 3 × Fin 5)) ⊆
        cubic15Part i := by
      rw [Finset.coe_union]
      exact Set.union_subset hs1 hs2
    have hcard_le : #(fib a₁ ∪ fib a₂) ≤ 5 := by
      calc #(fib a₁ ∪ fib a₂)
          = ((fib a₁ ∪ fib a₂ : Finset (Fin 3 × Fin 5)) : Set (Fin 3 × Fin 5)).ncard :=
              (Set.ncard_coe_finset _).symm
        _ ≤ (cubic15Part i).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 5 := cubic15Part_ncard i
    rw [Finset.card_union_of_disjoint hdisj, hrest_eq4 a₁ h1, hrest_eq4 a₂ h2] at hcard_le
    omega
  have hfib_a₀_row : ∀ i : Fin 3, ∃ p ∈ fib a₀, p.1 = i := by
    have h_exists_color_in_part : ∀ i : Fin 3, ∃ a : Fin 4,
        a ≠ a₀ ∧ (fib a : Set (Fin 3 × Fin 5)) ⊆ cubic15Part i := by
      choose f hf using fun a : {a : Fin 4 // a ≠ a₀} ↦ hrest_part a.1 a.2
      have hinj : Function.Injective f := by
        rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
        exact Subtype.ext (hpart_disj_diff ha₁ ha₂ (hf ⟨a₁, ha₁⟩) (heq ▸ hf ⟨a₂, ha₂⟩))
      have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by simp [Fintype.card_subtype_compl]⟩
      have hsurj : Function.Surjective f := hbij.2
      intro i
      obtain ⟨⟨a, ha⟩, rfl⟩ := hsurj i
      exact ⟨a, ha, hf ⟨a, ha⟩⟩
    intro i
    obtain ⟨a, ha, hsub⟩ := h_exists_color_in_part i
    let Pi : Finset (Fin 3 × Fin 5) := Finset.univ.filter fun p ↦ p.1 = i
    have hPi_card : #Pi = 5 := by
      have hPi_eq : (Pi : Set (Fin 3 × Fin 5)) = cubic15Part i := by
        ext p; simp [Pi]
      rw [← Set.ncard_coe_finset, hPi_eq, cubic15Part_ncard]
    have hfib_sub_Pi : fib a ⊆ Pi := fun p hp ↦ by
      simp only [Pi, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsub (Finset.mem_coe.mpr hp)
    have hsdiff_card : #(Pi \ fib a) = 1 := by
      rw [Finset.card_sdiff_of_subset hfib_sub_Pi, hPi_card, hrest_eq4 a ha]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hsdiff_card
    have hp_in_diff : p ∈ Pi \ fib a := hp ▸ Finset.mem_singleton_self p
    have hp_Pi : p ∈ Pi := (Finset.mem_sdiff.mp hp_in_diff).1
    have hp_not_a : c p ≠ a := fun hcp ↦
      (Finset.mem_sdiff.mp hp_in_diff).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩)
    have hp_not_other : ∀ b : Fin 4, b ≠ a₀ → c p ≠ b := fun b hb hcp ↦ by
      obtain ⟨j, hj⟩ := hrest_part b hb
      have hp_part : p.1 = j := hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩)
      have hp_i : p.1 = i := (Finset.mem_filter.mp hp_Pi).2
      have hji : j = i := hp_part.symm.trans hp_i
      have hba : b = a := hpart_disj_diff hb ha (hji ▸ hj) hsub
      exact hp_not_a (hcp.trans hba)
    have hcp_a₀ : c p = a₀ := by
      by_contra hne
      exact hp_not_other (c p) hne rfl
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp_a₀⟩, (Finset.mem_filter.mp hp_Pi).2⟩
  let cols : Finset (Fin 5) := (fib a₀).image Prod.snd
  have hCa₀_indep : cubic15Hypergraph.IsPairwiseIndepSet (fib a₀ : Set (Fin 3 × Fin 5)) := by
    have hEq : (fib a₀ : Set (Fin 3 × Fin 5)) = V(cubic15Hypergraph) ∩ c ⁻¹' {a₀} := by
      ext p; simp [fib]
    rw [hEq]
    exact hc.2.1.isPairwiseIndepSet_preimage a₀
  have hinj_snd : Set.InjOn Prod.snd (fib a₀ : Set (Fin 3 × Fin 5)) := by
    rintro ⟨t₁, j₁⟩ h1 ⟨t₂, j₂⟩ h2 hj
    exact cubic15_indep_col_subsingleton hCa₀_indep j₂ ⟨h1, hj⟩ ⟨h2, rfl⟩
  have hcols_card : #cols = 3 := by
    rw [Finset.card_image_of_injOn hinj_snd, ha₀_eq3]
  obtain ⟨x, hx, hx1⟩ := fin_five_three_consecutive hcols_card
  rw [Finset.mem_image] at hx hx1
  obtain ⟨⟨a, ja⟩, ha_mem, hja⟩ := hx
  obtain ⟨⟨b, jb⟩, hb_mem, hjb⟩ := hx1
  dsimp only at hja hjb
  rw [hja] at ha_mem
  rw [hjb] at hb_mem
  have hab : a ≠ b := by
    intro h
    subst h
    have heq : (a, x) = (a, x + 1) := by
      have himg_card : #((fib a₀).image Prod.fst) = 3 := by
        have hsurj : ∀ i : Fin 3, i ∈ (fib a₀).image Prod.fst := fun i ↦ by
          obtain ⟨p, hp, hpi⟩ := hfib_a₀_row i
          exact Finset.mem_image.mpr ⟨p, hp, hpi⟩
        have huniv : (fib a₀).image Prod.fst = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr hsurj
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hinj_fst : Set.InjOn Prod.fst (fib a₀ : Set (Fin 3 × Fin 5)) :=
        (Finset.card_image_iff (f := Prod.fst) (s := fib a₀)).mp (by omega)
      exact hinj_fst ha_mem hb_mem rfl
    exact fin5_add_one_ne_self x (Prod.ext_iff.mp heq).2.symm
  have he : cubic15Edge b x ∈ E(cubic15Hypergraph) :=
    mem_cubic15Hypergraph_edgeSet.mpr ⟨b, x, rfl⟩
  have h1 : (a, x) ∈ cubic15Edge b x := mem_cubic15Edge_iff.mpr (Or.inr ⟨rfl, hab⟩)
  have h2 : (b, x + 1) ∈ cubic15Edge b x := mem_cubic15Edge_iff.mpr (Or.inl rfl)
  have hca : c (a, x) = a₀ := (Finset.mem_filter.mp ha_mem).2
  have hcb : c (b, x + 1) = a₀ := (Finset.mem_filter.mp hb_mem).2
  have heq := hc.2.1 _ he h1 h2 (hca.trans hcb.symm)
  exact fin5_add_one_ne_self x (Prod.ext_iff.mp heq).2.symm

/-- Complete coloring interpolation fails for `cubic15Hypergraph`. -/
theorem cubic15_not_hasCompleteInterpolation :
    ¬ cubic15Hypergraph.HasCompleteInterpolation 3 := by
  intro hint
  have h3 : cubic15Hypergraph.HasCompleteColoring 3 3 :=
    Hypergraph.hasCompleteColoring_of_isCompleteColoring cubic15Coloring3_isCompleteColoring
  have h4 := hint 3 4 h3 cubic15Hypergraph_strongChromaticNumber.le (by decide)
    (by rw [cubic15Hypergraph_achromaticNumber]; decide)
  exact cubic15_not_hasCompleteColoring_four h4

/-- **Theorem (Section 3.2).** There exists a 3-uniform 3-regular hypergraph `H` of order `15`
admitting a complete `χ(H)`-coloring and a complete `ψ(H)`-coloring with `ψ(H) ≥ χ(H) + 2`, yet
no complete `t`-coloring for any `t` with `χ(H) < t < ψ(H)`. -/
theorem sec3_2_cubic_3_regular_interpolation_failure :
    ∃ (V : Type) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform 3 ∧
      H.IsRegularOfDegree 3 ∧
      H.order = 15 ∧
      H.HasCompleteColoring 3 H.strongChromaticNumber ∧
      H.HasCompleteColoring 3 (H.achromaticNumber 3) ∧
      H.strongChromaticNumber + 2 ≤ H.achromaticNumber 3 ∧
      (∀ t : ℕ, H.strongChromaticNumber < t → t < H.achromaticNumber 3 →
        ¬ H.HasCompleteColoring 3 t) ∧
      ¬ H.HasCompleteInterpolation 3 := by
  refine ⟨Fin 3 × Fin 5, cubic15Hypergraph, cubic15Hypergraph_vertexSet ▸ Set.finite_univ,
    cubic15Hypergraph_isUniform, cubic15Hypergraph_isRegularOfDegree, cubic15Hypergraph_order,
    ?_, ?_, ?_, ?_, cubic15_not_hasCompleteInterpolation⟩
  · rw [cubic15Hypergraph_strongChromaticNumber]
    exact Hypergraph.hasCompleteColoring_of_isCompleteColoring cubic15Coloring3_isCompleteColoring
  · rw [cubic15Hypergraph_achromaticNumber]
    exact Hypergraph.hasCompleteColoring_of_isCompleteColoring cubic15Coloring5_isCompleteColoring
  · rw [cubic15Hypergraph_strongChromaticNumber, cubic15Hypergraph_achromaticNumber]
  · intro t ht1 ht2
    rw [cubic15Hypergraph_strongChromaticNumber] at ht1
    rw [cubic15Hypergraph_achromaticNumber] at ht2
    have ht4 : t = 4 := by omega
    subst ht4
    exact cubic15_not_hasCompleteColoring_four

end Section3_2

end Papers.arxiv_2103_02034
