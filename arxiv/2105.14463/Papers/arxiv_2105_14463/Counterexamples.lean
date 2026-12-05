module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication with
   d-Separation", arXiv:2105.14463 (v1), https://arxiv.org/abs/2105.14463. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14463.ExactImplication
public import PaperLib.InformationTheory.Entropy.IMeasure

import PaperLib.InformationTheory.Entropy.Polymatroid

/-!
# Polymatroid Counterexamples for Covering, Recursive, and Marginal-Covering Statements

Concrete counterexamples over `IsPolymatroidRank` and `IsPositivePolymatroid` on `Fin 2` and
`Fin 3` illustrating the exact hypotheses required for the covering, recursive-set, and
marginal-covering statements in Batya Kenig, *"Approximate Implication with d-Separation"*
(`arXiv:2105.14463v1`).

## Main declarations

- `Papers.arxiv_2105_14463.counterexample_implicationCovers_selfTriples`,
  `Papers.arxiv_2105_14463.not_implicationCovers_literal`,
  `Papers.arxiv_2105_14463.counterexample_implicationCovers_trivialTau`,
  `Papers.arxiv_2105_14463.counterexample_implicationCovers_emptyRhs`: counterexamples to the
  unrestricted covering statement using self-marginal antecedents on a non-degenerate consequent
  and empty-antecedent degenerate consequents.
- `Papers.arxiv_2105_14463.counterexample_marginalExistsSigma_symmetry`,
  `Papers.arxiv_2105_14463.not_marginalExistsSigma_literal`: symmetry counterexample to the
  literal marginal-covering equivalence on disjoint elemental marginals.
- `Papers.arxiv_2105_14463.counterexample_marginalExistsSigma_cond`,
  `Papers.arxiv_2105_14463.not_marginalExistsSigma_symm_disjoint_literal`: conditioning-overlap
  counterexample showing `a ∉ C ∧ b ∉ C` is needed even after symmetrizing endpoints.
- `Papers.arxiv_2105_14463.counterexample_marginalExistsSigma_selfTriples`,
  `Papers.arxiv_2105_14463.not_marginalExistsSigma_symm_literal`,
  `Papers.arxiv_2105_14463.counterexample_marginalExistsSigma_diag`: self-marginal and diagonal
  (`a = b`) counterexamples showing `Disjoint σ.lhs σ.rhs` is needed even with symmetry and
  `a ∉ C ∧ b ∉ C`.
- `Papers.arxiv_2105_14463.counterexample_marginalExistsSigma_nonemptyCond`,
  `Papers.arxiv_2105_14463.not_marginalExistsSigma_symm_disjoint_nonemptyCond`: `Fin 3`
  counterexample showing the single-triple existential characterization still fails for nonempty
  conditioning sets `C = {2}` even on disjoint marginals with symmetry, `a ≠ b`, `a ∉ C`, and
  `b ∉ C`.
- `Papers.arxiv_2105_14463.counterexample_recursiveCIs_collider_xor`,
  `Papers.arxiv_2105_14463.not_recursiveCIs_deltaSet_literal`: `Fin 3` collider-basis XOR
  counterexample showing `ModelsEI (deltaSet (Fin 3)) Σ τ` does not imply
  `ModelsEI (gammaSet (Fin 3)) Σ τ` (or `1`-approximation over `gammaSet (Fin 3)`).

## Source correspondence

In `mainNoFDs.tex` (`arXiv:2105.14463v1`):
- Section 4.1 & Section 6 (``, Theorem 4.1):
  `counterexample_recursiveCIs_collider_xor`, `not_recursiveCIs_deltaSet_literal`.
- Section 5.2 (``, Lemma 5.6):
  `counterexample_implicationCovers_selfTriples`, `not_implicationCovers_literal`,
  `counterexample_implicationCovers_trivialTau`, `counterexample_implicationCovers_emptyRhs`.
- Section 7 (``, Lemma 7.1):
  `counterexample_marginalExistsSigma_symmetry`, `not_marginalExistsSigma_literal`,
  `counterexample_marginalExistsSigma_cond`, `not_marginalExistsSigma_symm_disjoint_literal`,
  `counterexample_marginalExistsSigma_selfTriples`, `not_marginalExistsSigma_symm_literal`,
  `counterexample_marginalExistsSigma_diag`, `counterexample_marginalExistsSigma_nonemptyCond`,
  `not_marginalExistsSigma_symm_disjoint_nonemptyCond`.

## Formalization notes

Documents statement discrepancies in ``, ``,
and `` of `arXiv:2105.14463v1`; see
`Papers/arxiv_2105_14463/README.md` (`## Formalization Notes`).
-/

public section

open Finset InformationTheory

namespace Papers.arxiv_2105_14463

private lemma modelsEI_selfTriples_zero_one :
    ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h}
      ({⟨{0}, {0}, ∅⟩, ⟨{1}, {1}, ∅⟩} : Finset (CITriple (Fin 2))) ⟨{0}, {1}, ∅⟩ := by
  rw [modelsEI_iff]
  intro h hh hS0
  have hne : (⟨{0}, {0}, ∅⟩ : CITriple (Fin 2)) ≠ ⟨{1}, {1}, ∅⟩ := by decide
  rw [ciSetEval_def, Finset.sum_pair hne, CITriple.eval_mk, CITriple.eval_mk,
    condMutualInfo_self_eq, condMutualInfo_self_eq, hh.map_empty, sub_zero] at hS0
  simp only [Finset.union_empty] at hS0
  have hle : (⟨{0}, {1}, ∅⟩ : CITriple (Fin 2)).eval h ≤ 0 := by
    rw [CITriple.eval_mk, condMutualInfo_def, hh.map_empty, sub_zero]
    simp only [Finset.union_empty]
    linarith [hh.nonneg ({0} ∪ {1})]
  exact le_antisymm hle (CITriple.eval_nonneg hh _)

/-! ### 1. Counterexamples to the Literal Covering Statement -/

/-- Counterexample to the literal covering statement over polymatroids on `Fin 2`: taking
`S = {({0}; {0} | ∅), ({1}; {1} | ∅)}` and `τ = ({0}; {1} | ∅)`, `τ` is elemental, marginal, and
disjoint, `S` consists of elemental marginal triples, and exact implication holds over all
polymatroid rank functions, yet no `σ ∈ S` covers `τ.vars`. -/
theorem counterexample_implicationCovers_selfTriples :
    let S : Finset (CITriple (Fin 2)) := {⟨{0}, {0}, ∅⟩, ⟨{1}, {1}, ∅⟩}
    let τ : CITriple (Fin 2) := ⟨{0}, {1}, ∅⟩
    (∀ σ ∈ S, σ.isMarginal ∧ σ.isElemental) ∧
      τ.isElemental ∧ τ.isMarginal ∧ Disjoint τ.lhs τ.rhs ∧
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧ ¬ Disjoint τ.vars σ.lhs ∧ ¬ Disjoint τ.vars σ.rhs := by
  refine ⟨?_, ?_, ?_, by decide, modelsEI_selfTriples_zero_one, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      CITriple.isMarginal_iff, CITriple.isElemental_iff]
    decide
  · simp only [CITriple.isElemental_iff]
    decide
  · simp only [CITriple.isMarginal_iff]
  · simp only [CITriple.vars_mk]
    decide

/-- Negation of the literal covering statement over `IsPolymatroidRank` on `Fin 2`. -/
theorem not_implicationCovers_literal :
    ¬ ∀ (S : Finset (CITriple (Fin 2))) (τ : CITriple (Fin 2)),
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ →
        ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧ ¬ Disjoint τ.vars σ.lhs ∧ ¬ Disjoint τ.vars σ.rhs := by
  intro h
  obtain ⟨_, _, _, _, hEI, hno⟩ := counterexample_implicationCovers_selfTriples
  exact hno (h _ _ hEI)

/-- Degenerate-consequent counterexample to the literal covering statement: with `S = ∅` and
`τ = ({0}; {0} | {0})`, `τ` is elemental and exact implication holds identically over all
polymatroids since `{0} ⊆ {0}`, while `S` is empty. -/
theorem counterexample_implicationCovers_trivialTau :
    let S : Finset (CITriple (Fin 2)) := ∅
    let τ : CITriple (Fin 2) := ⟨{0}, {0}, {0}⟩
    τ.isElemental ∧
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧ ¬ Disjoint τ.vars σ.lhs ∧ ¬ Disjoint τ.vars σ.rhs := by
  refine ⟨by simp, ?_, by simp⟩
  rw [modelsEI_iff]
  intro h hh _
  rw [CITriple.eval_mk]
  exact condMutualInfo_of_subset_left hh Subset.rfl

/-- Empty-side counterexample to the literal covering statement: with `S = ∅` and
`τ = ({0}; ∅ | ∅)`, `τ` has pairwise disjoint components and exact implication holds identically,
while `S` is empty. -/
theorem counterexample_implicationCovers_emptyRhs :
    let S : Finset (CITriple (Fin 2)) := ∅
    let τ : CITriple (Fin 2) := ⟨{0}, ∅, ∅⟩
    Disjoint τ.lhs τ.rhs ∧ Disjoint τ.lhs τ.cond ∧ Disjoint τ.rhs τ.cond ∧
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧ ¬ Disjoint τ.vars σ.lhs ∧ ¬ Disjoint τ.vars σ.rhs := by
  refine ⟨by decide, by decide, by decide, ?_, by simp⟩
  rw [modelsEI_iff]
  intro h _ _
  simp

/-! ### 2. Counterexamples to the Literal Marginal-Covering Equivalence -/

/-- Symmetry counterexample to the literal marginal-covering equivalence on `Fin 2`: taking
`S = {({1}; {0} | ∅)}` (disjoint, elemental, marginal) and `τ = ({0}; {1} | ∅)` (`a = 0`, `b = 1`,
`C = ∅`), exact implication holds by symmetry of mutual information, yet no `σ ∈ S` satisfies
`0 ∈ σ.lhs ∧ 1 ∈ σ.rhs`. -/
theorem counterexample_marginalExistsSigma_symmetry :
    let S : Finset (CITriple (Fin 2)) := {⟨{1}, {0}, ∅⟩}
    let a : Fin 2 := 0
    let b : Fin 2 := 1
    let C : Finset (Fin 2) := ∅
    let τ : CITriple (Fin 2) := ⟨{a}, {b}, C⟩
    (∀ σ ∈ S, σ.isMarginal ∧ σ.isElemental ∧ Disjoint σ.lhs σ.rhs) ∧
      τ.isElemental ∧ a ≠ b ∧ a ∉ C ∧ b ∉ C ∧
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧ a ∈ σ.lhs ∧ b ∈ σ.rhs := by
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [Finset.mem_singleton, forall_eq, CITriple.isMarginal_iff,
      CITriple.isElemental_iff]
    decide
  · simp only [CITriple.isElemental_iff]
    decide
  · rw [modelsEI_iff]
    intro h _ hS0
    rw [ciSetEval_singleton, CITriple.eval_mk, condMutualInfo_comm] at hS0
    simpa using hS0
  · simp only [CITriple.vars_mk]
    decide

/-- Negation of the literal marginal-covering equivalence over `IsPolymatroidRank` on `Fin 2`. -/
theorem not_marginalExistsSigma_literal :
    ¬ ∀ (S : Finset (CITriple (Fin 2))) (a b : Fin 2) (C : Finset (Fin 2)),
      (∀ σ ∈ S, σ.isMarginal) →
      (ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S ⟨{a}, {b}, C⟩ ↔
        ∃ σ ∈ S, (⟨{a}, {b}, C⟩ : CITriple (Fin 2)).vars ⊆ σ.vars ∧
          a ∈ σ.lhs ∧ b ∈ σ.rhs) := by
  intro h
  obtain ⟨hmarg, _, _, _, _, hEI, hno⟩ := counterexample_marginalExistsSigma_symmetry
  exact hno ((h _ _ _ _ fun σ hσ ↦ (hmarg σ hσ).1).mp hEI)

/-- Conditioning-overlap counterexample to the marginal-covering equivalence even after symmetrizing
the endpoint condition: with `S = ∅` and `τ = ({0}; {1} | {0})` (`a = 0`, `b = 1`, `C = {0}`),
exact implication holds identically since `{0} ⊆ {0}`, while `S` is empty. -/
theorem counterexample_marginalExistsSigma_cond :
    let S : Finset (CITriple (Fin 2)) := ∅
    let a : Fin 2 := 0
    let b : Fin 2 := 1
    let C : Finset (Fin 2) := {0}
    let τ : CITriple (Fin 2) := ⟨{a}, {b}, C⟩
    (∀ σ ∈ S, σ.isMarginal ∧ Disjoint σ.lhs σ.rhs) ∧
      τ.isElemental ∧ a ≠ b ∧
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧
        ((a ∈ σ.lhs ∧ b ∈ σ.rhs) ∨ (b ∈ σ.lhs ∧ a ∈ σ.rhs)) := by
  refine ⟨by simp, by simp, by decide, ?_, by simp⟩
  rw [modelsEI_iff]
  intro h hh _
  rw [CITriple.eval_mk]
  exact condMutualInfo_of_subset_left hh Subset.rfl

/-- Negation of the symmetrized marginal-covering equivalence even when `S` consists of disjoint
marginals and `a ≠ b`, showing the necessity of `a ∉ C ∧ b ∉ C`. -/
theorem not_marginalExistsSigma_symm_disjoint_literal :
    ¬ ∀ (S : Finset (CITriple (Fin 2))) (a b : Fin 2) (C : Finset (Fin 2)),
      (∀ σ ∈ S, σ.isMarginal ∧ Disjoint σ.lhs σ.rhs) → a ≠ b →
      (ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S ⟨{a}, {b}, C⟩ ↔
        ∃ σ ∈ S, (⟨{a}, {b}, C⟩ : CITriple (Fin 2)).vars ⊆ σ.vars ∧
          ((a ∈ σ.lhs ∧ b ∈ σ.rhs) ∨ (b ∈ σ.lhs ∧ a ∈ σ.rhs))) := by
  intro h
  obtain ⟨hmarg, _, hne, hEI, hno⟩ := counterexample_marginalExistsSigma_cond
  exact hno ((h _ _ _ _ hmarg hne).mp hEI)

/-- Self-marginal counterexample to the marginal-covering equivalence even with `a ≠ b`, `a ∉ C`,
and `b ∉ C`: with `S = {({0}; {0} | ∅), ({1}; {1} | ∅)}` and `τ = ({0}; {1} | ∅)` (`a = 0`, `b = 1`,
`C = ∅`), exact implication holds over all polymatroids, yet no `σ ∈ S` covers `τ.vars`. -/
theorem counterexample_marginalExistsSigma_selfTriples :
    let S : Finset (CITriple (Fin 2)) := {⟨{0}, {0}, ∅⟩, ⟨{1}, {1}, ∅⟩}
    let a : Fin 2 := 0
    let b : Fin 2 := 1
    let C : Finset (Fin 2) := ∅
    let τ : CITriple (Fin 2) := ⟨{a}, {b}, C⟩
    (∀ σ ∈ S, σ.isMarginal ∧ σ.isElemental) ∧
      τ.isElemental ∧ a ≠ b ∧ a ∉ C ∧ b ∉ C ∧
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars := by
  refine ⟨?_, ?_, by decide, by decide, by decide, modelsEI_selfTriples_zero_one, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      CITriple.isMarginal_iff, CITriple.isElemental_iff]
    decide
  · simp only [CITriple.isElemental_iff]
    decide
  · simp only [CITriple.vars_mk]
    decide

/-- Negation of the symmetrized marginal-covering equivalence even under `a ≠ b`, `a ∉ C`, and
`b ∉ C`, showing the necessity of excluding self-marginals (`Disjoint σ.lhs σ.rhs`) from `S`. -/
theorem not_marginalExistsSigma_symm_literal :
    ¬ ∀ (S : Finset (CITriple (Fin 2))) (a b : Fin 2) (C : Finset (Fin 2)),
      (∀ σ ∈ S, σ.isMarginal) → a ≠ b → a ∉ C → b ∉ C →
      (ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S ⟨{a}, {b}, C⟩ ↔
        ∃ σ ∈ S, (⟨{a}, {b}, C⟩ : CITriple (Fin 2)).vars ⊆ σ.vars ∧
          ((a ∈ σ.lhs ∧ b ∈ σ.rhs) ∨ (b ∈ σ.lhs ∧ a ∈ σ.rhs))) := by
  intro h
  obtain ⟨hmarg, _, hne, haC, hbC, hEI, hno⟩ := counterexample_marginalExistsSigma_selfTriples
  obtain ⟨σ, hσ, hsub, _⟩ := (h _ _ _ _ (fun σ hσ ↦ (hmarg σ hσ).1) hne haC hbC).mp hEI
  exact hno ⟨σ, hσ, hsub⟩

/-- Diagonal counterexample (`a = b`) to the marginal-covering equivalence when self-marginals are
permitted: with `S = {({0}; {0} | ∅)}` and `τ = ({0}; {0} | {1})` (`a = b = 0`, `C = {1}`), `a ∉ C`
and `b ∉ C` hold and exact implication holds over all polymatroids by submodularity, yet no `σ ∈ S`
covers `τ.vars`. -/
theorem counterexample_marginalExistsSigma_diag :
    let S : Finset (CITriple (Fin 2)) := {⟨{0}, {0}, ∅⟩}
    let a : Fin 2 := 0
    let b : Fin 2 := 0
    let C : Finset (Fin 2) := {1}
    let τ : CITriple (Fin 2) := ⟨{a}, {b}, C⟩
    (∀ σ ∈ S, σ.isMarginal ∧ σ.isElemental) ∧
      τ.isElemental ∧ a ∉ C ∧ b ∉ C ∧
      ModelsEI {h : Finset (Fin 2) → ℝ | IsPolymatroidRank h} S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars := by
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
  · simp only [Finset.mem_singleton, forall_eq, CITriple.isMarginal_iff,
      CITriple.isElemental_iff]
    decide
  · simp only [CITriple.isElemental_iff]
    decide
  · rw [modelsEI_iff]
    intro h hh hS0
    rw [ciSetEval_singleton, CITriple.eval_mk, condMutualInfo_self_eq, Finset.union_empty,
      hh.map_empty, sub_zero] at hS0
    have hsub := hh.submodular {0} {1}
    have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
    rw [hinter, hh.map_empty, add_zero, hS0, zero_add] at hsub
    have hle : (⟨{0}, {0}, {1}⟩ : CITriple (Fin 2)).eval h ≤ 0 := by
      rw [CITriple.eval_mk, condMutualInfo_self_eq]
      linarith
    exact le_antisymm hle (CITriple.eval_nonneg hh _)
  · simp only [CITriple.vars_mk]
    decide

/-- Nonempty-conditioning counterexample to the single-triple marginal-covering equivalence on
`Fin 3`: taking disjoint marginals `S = {({0, 1}; {2} | ∅), ({0}; {1} | ∅)}` and
`τ = ({0}; {1} | {2})` (`a = 0`, `b = 1`, `C = {2}`), exact implication holds over `gammaSet` by
the chain rule, yet no single `σ ∈ S` both covers `τ.vars` and separates `0` from `1`. -/
theorem counterexample_marginalExistsSigma_nonemptyCond :
    let S : Finset (CITriple (Fin 3)) := {⟨{0, 1}, {2}, ∅⟩, ⟨{0}, {1}, ∅⟩}
    let a : Fin 3 := 0
    let b : Fin 3 := 1
    let C : Finset (Fin 3) := {2}
    let τ : CITriple (Fin 3) := ⟨{a}, {b}, C⟩
    (∀ σ ∈ S, σ.isMarginal ∧ Disjoint σ.lhs σ.rhs) ∧
      τ.isElemental ∧ a ≠ b ∧ a ∉ C ∧ b ∉ C ∧
      ModelsEI (gammaSet (Fin 3)) S τ ∧
      ¬ ∃ σ ∈ S, τ.vars ⊆ σ.vars ∧
        ((a ∈ σ.lhs ∧ b ∈ σ.rhs) ∨ (b ∈ σ.lhs ∧ a ∈ σ.rhs)) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      CITriple.isMarginal_iff]
    decide
  · simp only [CITriple.isElemental_iff]
    decide
  · rw [modelsEI_iff]
    intro h hh hS0
    have hne : (⟨{0, 1}, {2}, ∅⟩ : CITriple (Fin 3)) ≠ ⟨{0}, {1}, ∅⟩ := by decide
    rw [ciSetEval_def, Finset.sum_pair hne] at hS0
    have h1 : 0 ≤ (⟨{0, 1}, {2}, ∅⟩ : CITriple (Fin 3)).eval h := CITriple.eval_nonneg hh _
    have h2 : 0 ≤ (⟨{0}, {1}, ∅⟩ : CITriple (Fin 3)).eval h := CITriple.eval_nonneg hh _
    have h10 : (⟨{0, 1}, {2}, ∅⟩ : CITriple (Fin 3)).eval h = 0 := by linarith
    have h20 : (⟨{0}, {1}, ∅⟩ : CITriple (Fin 3)).eval h = 0 := by linarith
    have hle1 : (⟨{0}, {2}, {1}⟩ : CITriple (Fin 3)).eval h ≤
        (⟨{0, 1}, {2}, ∅⟩ : CITriple (Fin 3)).eval h :=
      eval_le_of_subset (τ := ⟨{0}, {2}, {1}⟩) (σ := ⟨{0, 1}, {2}, ∅⟩)
        (by decide) Subset.rfl (Finset.empty_subset _) (by decide) hh
    have hchain : (⟨{0}, {1}, {2}⟩ : CITriple (Fin 3)).eval h ≤
        (⟨{0}, {1}, ∅⟩ : CITriple (Fin 3)).eval h +
          (⟨{0}, {2}, {1}⟩ : CITriple (Fin 3)).eval h := by
      rw [CITriple.eval_mk, CITriple.eval_mk, CITriple.eval_mk]
      have h12 : ({1} : Finset (Fin 3)) ∪ {2} = {2} ∪ {1} := Finset.union_comm _ _
      have hu1 := condMutualInfo_union_right h {0} {1} {2} ∅
      have hu2 := condMutualInfo_union_right h {0} {2} {1} ∅
      rw [Finset.union_empty] at hu1 hu2
      rw [h12] at hu1
      linarith [condMutualInfo_nonneg hh {0} {2} ∅]
    exact le_antisymm (by linarith) (CITriple.eval_nonneg hh _)
  · simp only [CITriple.vars_mk]
    decide

/-- Negation of the single-triple marginal-covering equivalence on `Fin 3` even for disjoint
marginals with symmetrized endpoints and `a ≠ b`, `a ∉ C`, `b ∉ C`. -/
theorem not_marginalExistsSigma_symm_disjoint_nonemptyCond :
    ¬ ∀ (S : Finset (CITriple (Fin 3))) (a b : Fin 3) (C : Finset (Fin 3)),
      (∀ σ ∈ S, σ.isMarginal ∧ Disjoint σ.lhs σ.rhs) → a ≠ b → a ∉ C → b ∉ C →
      (ModelsEI (gammaSet (Fin 3)) S ⟨{a}, {b}, C⟩ ↔
        ∃ σ ∈ S, (⟨{a}, {b}, C⟩ : CITriple (Fin 3)).vars ⊆ σ.vars ∧
          ((a ∈ σ.lhs ∧ b ∈ σ.rhs) ∨ (b ∈ σ.lhs ∧ a ∈ σ.rhs))) := by
  intro h
  obtain ⟨hmarg, _, hne, haC, hbC, hEI, hno⟩ := counterexample_marginalExistsSigma_nonemptyCond
  exact hno ((h _ _ _ _ hmarg hne haC hbC).mp hEI)

/-! ### 3. Counterexample to the Literal Positive-Polymatroid Recursive Implication Statement -/

/-- Counterexample on `Fin 3` to the literal `Δ_n`-to-`Γ_n` recursive implication equivalence:
for the collider recursive basis `S = {({0}; ∅ | ∅), ({1}; {0} | ∅), ({2}; ∅ | {0, 1})}` and
`τ = ({0}; {1} | {2})`, positive-polymatroid exact implication `ModelsEI (deltaSet (Fin 3)) S τ`
holds, yet Bernstein's 3-bit parity distribution `parityMeasure Finset.univ` belongs to
`gammaSet (Fin 3)` with `ciSetEval h S = 0` and `τ.eval h = Real.log 2 > 0`, refuting
`ModelsEI`, `1`-approximation, and finite `ModelsAI` over `gammaSet (Fin 3)`. -/
theorem counterexample_recursiveCIs_collider_xor :
    let S : Finset (CITriple (Fin 3)) :=
      {⟨{0}, ∅, ∅⟩, ⟨{1}, {0}, ∅⟩, ⟨{2}, ∅, {0, 1}⟩}
    let τ : CITriple (Fin 3) := ⟨{0}, {1}, {2}⟩
    ModelsEI (deltaSet (Fin 3)) S τ ∧
      (∃ h ∈ gammaSet (Fin 3), ciSetEval h S = 0 ∧ 0 < τ.eval h) ∧
      ¬ ModelsEI (gammaSet (Fin 3)) S τ ∧
      ¬ ModelsApprox (gammaSet (Fin 3)) 1 S τ ∧
      ¬ ModelsAI (gammaSet (Fin 3)) S τ := by
  intro S τ
  have hEI_delta : ModelsEI (deltaSet (Fin 3)) S τ := by
    rw [modelsEI_deltaSet_iff_atomSet_subset]
    intro a ha
    rw [CITriple.mem_atomSet_iff] at ha
    rw [mem_ciSetAtomSet_iff]
    refine ⟨⟨{1}, {0}, ∅⟩, by simp [S], ?_⟩
    rw [CITriple.mem_atomSet_iff]
    exact ⟨ha.2.1, ha.1, Finset.disjoint_empty_right _⟩
  let hP : Finset (Fin 3) → ℝ := subsetEntropyReal (parityMeasure (Finset.univ : Finset (Fin 3)))
  have hhP : hP ∈ gammaSet (Fin 3) := isPolymatroidRank_parityMeasure _
  have hV : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hS0 : ciSetEval hP S = 0 := by
    have h12 : (⟨{0}, ∅, ∅⟩ : CITriple (Fin 3)) ∉ ({⟨{1}, {0}, ∅⟩, ⟨{2}, ∅, {0, 1}⟩} :
        Finset (CITriple (Fin 3))) := by decide
    have h23 : (⟨{1}, {0}, ∅⟩ : CITriple (Fin 3)) ≠ ⟨{2}, ∅, {0, 1}⟩ := by decide
    rw [ciSetEval_insert _ h12, ciSetEval_def, Finset.sum_pair h23]
    have he1 : (⟨{0}, ∅, ∅⟩ : CITriple (Fin 3)).eval hP = 0 := by
      simp [CITriple.eval_mk]
    have he3 : (⟨{2}, ∅, {0, 1}⟩ : CITriple (Fin 3)).eval hP = 0 := by
      simp [CITriple.eval_mk]
    have he2 : (⟨{1}, {0}, ∅⟩ : CITriple (Fin 3)).eval hP = 0 := by
      rw [CITriple.eval_mk, condMutualInfo_def]
      simp only [Finset.union_empty]
      dsimp only [hP]
      rw [subsetEntropyReal_parityMeasure hV {1}, subsetEntropyReal_parityMeasure hV {0},
        subsetEntropyReal_parityMeasure hV ({1} ∪ {0}), subsetEntropyReal_parityMeasure hV ∅]
      have hn1 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {1} := by decide
      have hn0 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {0} := by decide
      have hn01 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {1} ∪ {0} := by decide
      have hne : ¬ (Finset.univ : Finset (Fin 3)) ⊆ ∅ := by decide
      simp only [hn1, hn0, hn01, hne, ↓reduceIte]
      have hc1 : ({1} : Finset (Fin 3)).card = 1 := by decide
      have hc0 : ({0} : Finset (Fin 3)).card = 1 := by decide
      have hc01 : (({1} : Finset (Fin 3)) ∪ {0}).card = 2 := by decide
      rw [hc1, hc0, hc01, Finset.card_empty]
      push_cast
      ring
    rw [he1, he2, he3]
    ring
  have hτ_pos : 0 < τ.eval hP := by
    have hτ_eq : τ.eval hP = Real.log 2 := by
      rw [CITriple.eval_mk, condMutualInfo_def]
      dsimp only [hP]
      rw [subsetEntropyReal_parityMeasure hV ({0} ∪ {2}),
        subsetEntropyReal_parityMeasure hV ({1} ∪ {2}),
        subsetEntropyReal_parityMeasure hV ({0} ∪ {1} ∪ {2}),
        subsetEntropyReal_parityMeasure hV {2}]
      have hn02 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {0} ∪ {2} := by decide
      have hn12 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {1} ∪ {2} := by decide
      have h012 : (Finset.univ : Finset (Fin 3)) ⊆ {0} ∪ {1} ∪ {2} := by decide
      have hn2 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {2} := by decide
      simp only [hn02, hn12, h012, hn2, ↓reduceIte]
      have hc02 : (({0} : Finset (Fin 3)) ∪ {2}).card = 2 := by decide
      have hc12 : (({1} : Finset (Fin 3)) ∪ {2}).card = 2 := by decide
      have hc012 : (({0} : Finset (Fin 3)) ∪ {1} ∪ {2}).card = 3 := by decide
      have hc2 : ({2} : Finset (Fin 3)).card = 1 := by decide
      rw [hc02, hc12, hc012, hc2]
      norm_num
      ring
    rw [hτ_eq]
    exact Real.log_pos one_lt_two
  have hnotEI : ¬ ModelsEI (gammaSet (Fin 3)) S τ := fun hEI ↦
    hτ_pos.ne' (hEI hP hhP hS0)
  have hnotAI : ¬ ModelsAI (gammaSet (Fin 3)) S τ := fun ⟨_, happrox⟩ ↦
    hnotEI (modelsApprox_imp_modelsEI (fun _ hh ↦ hh) happrox)
  have hnotOne : ¬ ModelsApprox (gammaSet (Fin 3)) 1 S τ := fun h1 ↦
    hnotAI ⟨1, h1⟩
  exact ⟨hEI_delta, ⟨hP, hhP, hS0, hτ_pos⟩, hnotEI, hnotOne, hnotAI⟩

/-- Negation of the literal `Δ_n`-to-`1`-approximation implication on `Fin 3` recursive sets. -/
theorem not_recursiveCIs_deltaSet_literal :
    ¬ ∀ (R B : Fin 3 → Finset (Fin 3)),
      (∀ i : Fin 3, R i ∪ B i = Finset.univ.filter (· < i)) →
      ∀ τ : CITriple (Fin 3),
        ModelsEI (deltaSet (Fin 3)) (Finset.univ.image fun i ↦ ⟨{i}, R i, B i⟩) τ →
        ModelsApprox (gammaSet (Fin 3)) 1 (Finset.univ.image fun i ↦ ⟨{i}, R i, B i⟩) τ := by
  intro hall
  let R : Fin 3 → Finset (Fin 3) := fun i ↦ if i = 1 then {0} else ∅
  let B : Fin 3 → Finset (Fin 3) := fun i ↦ if i = 2 then {0, 1} else ∅
  have hcov : ∀ i : Fin 3, R i ∪ B i = Finset.univ.filter (· < i) := by
    intro i
    fin_cases i <;> decide
  have hSeq : (Finset.univ.image fun i : Fin 3 ↦ (⟨{i}, R i, B i⟩ : CITriple (Fin 3))) =
      {⟨{0}, ∅, ∅⟩, ⟨{1}, {0}, ∅⟩, ⟨{2}, ∅, {0, 1}⟩} := by
    decide
  obtain ⟨hEI_delta, _, _, hnotOne, _⟩ := counterexample_recursiveCIs_collider_xor
  exact hnotOne (hSeq ▸ hall R B hcov ⟨{0}, {1}, {2}⟩ (hSeq.symm ▸ hEI_delta))

end Papers.arxiv_2105_14463
