module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Hermann Haeusler, "Yet another
   argument in favour of NP=CoNP", arXiv:2101.00003, https://arxiv.org/abs/2101.00003. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected

/-!
# Finite Symmetric-Difference Invariance and Complement Symmetry (`Fact:InvFinito`)

Formalizes the sound complexity-theoretic background results of Section 3 of
Edward Hermann Haeusler, *Yet another argument in favour of NP=CoNP* (`arXiv:2101.00003`,
`Dez14-MainNPcoNP.tex`):

* **Fact 1** (`\label{Fact:InvFinito}`, `Dez14-MainNPcoNP.tex:348-349`): languages with finite
  symmetric difference `(L \ L') ∪ (L' \ L)` have identical membership in `P`, `NP`, `coNP`, and
  `PSPACE` (and any complexity class closed under intersection and union with `P`).
* **Fact 2** (`\label{Fact:CoNPsubNP}`, `Dez14-MainNPcoNP.tex:363-377`): `coNP ⊆ NP` implies
  `coNP = NP`, both for a fixed encoding and universally across all encodings.
* **Non-Hamiltonicity**: the complement `NonHamCycle := HamCycleᶜ` is `coNP`-complete on the
  canonical `CslibFrontier` undirected-graph encoding (`Dez14-MainNPcoNP.tex:398, 449`).

## Main results

* `Papers.«arxiv-2101.00003».mem_iff_of_finite_symmDiff`: generic finite-invariance principle.
* `Papers.«arxiv-2101.00003».fact_invFinito_P`, `fact_invFinito_NP`, `fact_invFinito_coNP`,
  `fact_invFinito_PSPACE`: **Fact 1** (`\label{Fact:InvFinito}`).
* `Papers.«arxiv-2101.00003».fact_coNP_subset_NP`,
  `fact_coNP_subset_NP_all`: **Fact 2** (`\label{Fact:CoNPsubNP}`).
* `Papers.«arxiv-2101.00003».nonHamCycle_coNPComplete`: `coNP`-completeness of non-Hamiltonicity.
-/

public section

namespace Papers.arxiv_2101_00003

open Cslib.Complexity

/-! ### Fact 1 (`\label{Fact:InvFinito}`, `Dez14-MainNPcoNP.tex:348-349`) -/

/-- Any set `L'` can be reconstructed from `L` by removing `L \ L'` and adding `L' \ L`. -/
private theorem eq_diff_union_of_symmDiff {α : Type*} (L L' : Set α) :
    L' = (L ∩ (L \ L')ᶜ) ∪ (L' \ L) := by
  ext x
  by_cases h1 : x ∈ L <;> by_cases h2 : x ∈ L' <;> simp [h1, h2]

/-- **Generic finite symmetric-difference invariance**: any class of languages over `α` closed
under intersection and union with `P enc` is invariant under finite symmetric differences. -/
theorem mem_iff_of_finite_symmDiff {α : Type} {enc : α ↪ List Bool} {C : Set (Set α)}
    (hInter : ∀ {A B : Set α}, A ∈ C → B ∈ P enc → A ∩ B ∈ C)
    (hUnion : ∀ {A B : Set α}, A ∈ C → B ∈ P enc → A ∪ B ∈ C)
    {L L' : Set α} (hfin : ((L \ L') ∪ (L' \ L)).Finite) : L ∈ C ↔ L' ∈ C := by
  have h1 : (L \ L').Finite := hfin.subset Set.subset_union_left
  have h2 : (L' \ L).Finite := hfin.subset Set.subset_union_right
  have step : ∀ {A B : Set α}, (A \ B).Finite → (B \ A).Finite → A ∈ C → B ∈ C := by
    intro A B hAB hBA hA
    rw [eq_diff_union_of_symmDiff A B]
    exact hUnion (hInter hA (compl_mem_P hAB.mem_P)) hBA.mem_P
  exact ⟨step h1 h2, step h2 h1⟩

/-- **Fact 1 (`\label{Fact:InvFinito}`, `Dez14-MainNPcoNP.tex:348-349`) for `P`**: languages with
finite symmetric difference have identical membership in `P enc`. -/
theorem fact_invFinito_P {α : Type} {enc : α ↪ List Bool} {L L' : Set α}
    (hfin : ((L \ L') ∪ (L' \ L)).Finite) : L ∈ P enc ↔ L' ∈ P enc :=
  mem_iff_of_finite_symmDiff (fun hA hB => inter_mem_P hA hB) (fun hA hB => union_mem_P hA hB) hfin

/-- **Fact 1 (`\label{Fact:InvFinito}`, `Dez14-MainNPcoNP.tex:348-349`) for `NP`**: languages with
finite symmetric difference have identical membership in `NP enc`. -/
theorem fact_invFinito_NP {α : Type} {enc : α ↪ List Bool} {L L' : Set α}
    (hfin : ((L \ L') ∪ (L' \ L)).Finite) : L ∈ NP enc ↔ L' ∈ NP enc :=
  mem_iff_of_finite_symmDiff (fun hA hB => inter_mem_NP hA (P_subset_NP hB))
    (fun hA hB => union_mem_NP hA (P_subset_NP hB)) hfin

/-- **Fact 1 (`\label{Fact:InvFinito}`, `Dez14-MainNPcoNP.tex:348-349`) for `coNP`**: languages
with finite symmetric difference have identical membership in `coNP enc`. -/
theorem fact_invFinito_coNP {α : Type} {enc : α ↪ List Bool} {L L' : Set α}
    (hfin : ((L \ L') ∪ (L' \ L)).Finite) : L ∈ coNP enc ↔ L' ∈ coNP enc :=
  mem_iff_of_finite_symmDiff (fun hA hB => inter_mem_coNP hA (P_subset_coNP hB))
    (fun hA hB => union_mem_coNP hA (P_subset_coNP hB)) hfin

/-- **Fact 1 (`\label{Fact:InvFinito}`, `Dez14-MainNPcoNP.tex:348-349`) for `PSPACE`**: languages
with finite symmetric difference have identical membership in `PSPACE enc`. -/
theorem fact_invFinito_PSPACE {α : Type} {enc : α ↪ List Bool} {L L' : Set α}
    (hfin : ((L \ L') ∪ (L' \ L)).Finite) : L ∈ PSPACE enc ↔ L' ∈ PSPACE enc :=
  mem_iff_of_finite_symmDiff (fun hA hB => inter_mem_PSPACE hA (P_subset_PSPACE hB))
    (fun hA hB => union_mem_PSPACE hA (P_subset_PSPACE hB)) hfin

/-- Cofinite membership corollary (`Dez14-MainNPcoNP.tex:344`): if `L` and `L'` agree outside a
finite set and `L' ∈ NP enc`, then `L ∈ NP enc`. -/
theorem mem_NP_of_cofinite_eq {α : Type} {enc : α ↪ List Bool} {L L' : Set α}
    (hfin : ((L \ L') ∪ (L' \ L)).Finite) (hL' : L' ∈ NP enc) : L ∈ NP enc :=
  (fact_invFinito_NP hfin).mpr hL'

/-! ### Fact 2 (`\label{Fact:CoNPsubNP}`, `Dez14-MainNPcoNP.tex:363-377`) -/

/-- **Fact 2 (`\label{Fact:CoNPsubNP}`, `Dez14-MainNPcoNP.tex:363-377`)** for a fixed encoding:
if `coNP enc ⊆ NP enc`, then `coNP enc = NP enc`. -/
theorem fact_coNP_subset_NP {α : Type} (enc : α ↪ List Bool) (h : coNP enc ⊆ NP enc) :
    coNP enc = NP enc := by
  refine Set.Subset.antisymm h fun A hA => ?_
  rw [mem_coNP]
  exact h (by rwa [mem_coNP, compl_compl])

/-- **Fact 2 (`\label{Fact:CoNPsubNP}`, `Dez14-MainNPcoNP.tex:363-377`)** across all encodings:
`(∀ enc, coNP enc ⊆ NP enc) → (∀ enc, coNP enc = NP enc)`, recalling
`Cslib.Complexity.NP_eq_coNP_iff_coNP_subset_NP`. -/
theorem fact_coNP_subset_NP_all (h : ∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC ⊆ NP encC) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC = NP encC :=
  fun encC => ((NP_eq_coNP_iff_coNP_subset_NP.mpr h) encC).symm

/-! ### Non-Hamiltonicity (`Dez14-MainNPcoNP.tex:398, 449`) -/

/-- The language of non-Hamiltonian finite undirected graphs, defined as the complement of
`Cslib.Complexity.HamCycle`. -/
abbrev NonHamCycle : Set Graph := HamCycleᶜ

/-- Non-Hamiltonicity is `coNP`-complete (`Dez14-MainNPcoNP.tex:398, 449`), directly from the
`NP`-completeness of `Cslib.Complexity.HamCycle`. -/
theorem nonHamCycle_coNPComplete : coNPComplete encGraph NonHamCycle :=
  HamCycle_npComplete.compl

/-- If `NonHamCycle ∈ NP encGraph`, then `coNP enc ⊆ NP enc` for every encoding, and hence
`coNP = NP` (`Dez14-MainNPcoNP.tex:449`). -/
theorem coNP_eq_NP_of_nonHamCycle_mem_NP (h : NonHamCycle ∈ NP encGraph) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC = NP encC := by
  refine fact_coNP_subset_NP_all fun encC A hA => ?_
  exact (nonHamCycle_coNPComplete.2 encC A hA).mem_NP h

end Papers.arxiv_2101_00003
