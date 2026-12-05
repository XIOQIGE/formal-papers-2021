module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Latapy, Thi Ha Duong Phan,
   Christophe Crespelle, Thanh Qui Nguyen, "Termination of Multipartite Graph Series Arising
   from Complex Network Modelling", arXiv:2103.04447 (v1), https://arxiv.org/abs/2103.04447, DOI:
   https://doi.org/10.1007/978-3-642-17458-2_1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04447.SizeBound
public import Papers.arxiv_2103_04447.Projection
public import Papers.arxiv_2103_04447.ProjectionErrata

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Section 4 Counterexamples and Joint Intended-Domain Non-Vacuity Checks

This module formalizes counterexamples to statements in Section 4 of
`Multipartis.tex` (`arXiv:2103.04447v1`) and verifies joint
intended-domain non-vacuity across all headline theorems on genuine non-degenerate finite graphs:

1. **Clique family `C` (`\label{DefOK}`)**: on `g12 : SimpleGraph (Fin 12)` (with six maximal
   cliques sharing `{0, 1}`), `cliqueFamilyOfIntersections g12` is not closed under binary
   intersection (`not_inter_mem_cliqueFamilyOfIntersections`: both `∅` and singleton `{C₁}` arise).
2. **Characterising sequence codomain (`\label{DefCharSeq}` and `\label{ThCharSeq}`)**:
   - `exists_cfsLevelVertex_four_last_eq_univ` exhibits `x ∈ CFSLevelVertex g12 4` whose final
     entry `charSeqElem g12 4 (by omega) x 2` equals `Finset.univ` (`O_3(x) = V(g12) ∉ O'`).
   - `exists_cfsLevelVertex_four_last_eq_g9C1` exhibits `x ∈ CFSLevelVertex g9 4` (on the
     `9`-vertex graph `g9`) whose final entry `charSeqElem g9 4 (by omega) x 2` is the single
     maximal clique `g9C1 = {0, 1, 2, 3, 4, 5} ∈ nontrivialCliqueClosureFamily g9 \
     cliqueIntersections g9`, showing that `O_{k-1}(x)` need not belong to `O'` even when `V_1(x)`
     is nonempty.
   - `exists_cfsLevelVertex_five_not_mem_nontrivialCliqueIntersections` exhibits
     `w ∈ CFSLevelVertex g13 5` (on the `13`-vertex graph `g13`) whose `(k - 2)`-th entry
     `charSeqElem g13 5 (by omega) w 2` is the single maximal clique
     `g13C1 = {0, 1, 2, 3, 4, 5} ∈ nontrivialCliqueClosureFamily g13 \
     nontrivialCliqueIntersections g13`.
3. **Joint intended-domain non-vacuity (`g12_nonVacuity_check`, `wheel4Graph_nonVacuity_check`)**:
   verifies on `g12` and `wheel4Graph` that all main-theorem hypotheses are jointly inhabited on
   non-degenerate graphs with nontrivial clean factor series up to level `4`.

## Main declarations

- `g12`, `not_inter_mem_cliqueFamilyOfIntersections`,
  `not_forall_inter_mem_cliqueFamilyOfIntersections`
- `exists_cfsLevelVertex_four_last_eq_univ`,
  `not_forall_charSeqElem_last_mem_cliqueIntersections`
- `g9`, `exists_cfsLevelVertex_four_last_eq_g9C1`
- `g13`, `exists_cfsLevelVertex_five_not_mem_nontrivialCliqueIntersections`,
  `not_forall_charSeqElem_pred_mem_nontrivialCliqueIntersections`
- `g12_nonVacuity_check`, `wheel4Graph_nonVacuity_check`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4, `\label{DefOK}`,
`\label{DefCharSeq}`, `\label{ThCharSeq}`, `\label{CFSstop}`, `\label{th:size}`,
`arXiv:2103.04447v1`).
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section SectionFourErrata

/-! ### 1. Finite `12`-Vertex Graph `g12` with Six Maximal Cliques -/

/-- Maximal clique `C₁ = {0, 1, 2, 3, 4, 5}` of `g12`. -/
def g12C1 : Finset (Fin 12) := {0, 1, 2, 3, 4, 5}
/-- Maximal clique `C₂ = {0, 1, 2, 3, 4, 6}` of `g12`. -/
def g12C2 : Finset (Fin 12) := {0, 1, 2, 3, 4, 6}
/-- Maximal clique `C₃ = {0, 1, 2, 3, 5, 7}` of `g12`. -/
def g12C3 : Finset (Fin 12) := {0, 1, 2, 3, 5, 7}
/-- Maximal clique `C₄ = {0, 1, 2, 8, 9}` of `g12`. -/
def g12C4 : Finset (Fin 12) := {0, 1, 2, 8, 9}
/-- Maximal clique `C₅ = {0, 1, 2, 8, 10}` of `g12`. -/
def g12C5 : Finset (Fin 12) := {0, 1, 2, 8, 10}
/-- Maximal clique `C₆ = {0, 1, 11}` of `g12`. -/
def g12C6 : Finset (Fin 12) := {0, 1, 11}

/-- Decidable adjacency on `Fin 12` whose maximal cliques are `g12C1, ..., g12C6`. -/
def g12AdjBool (u v : Fin 12) : Bool :=
  u != v &&
    ((u ∈ g12C1 && v ∈ g12C1) ||
     (u ∈ g12C2 && v ∈ g12C2) ||
     (u ∈ g12C3 && v ∈ g12C3) ||
     (u ∈ g12C4 && v ∈ g12C4) ||
     (u ∈ g12C5 && v ∈ g12C5) ||
     (u ∈ g12C6 && v ∈ g12C6))

/-- Finite `12`-vertex graph `g12` with six maximal cliques sharing `{0, 1}`. -/
def g12 : SimpleGraph (Fin 12) where
  Adj u v := g12AdjBool u v = true
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by intro u h; fin_cases u <;> revert h <;> decide⟩

private instance instDecidableRelG12Adj : DecidableRel g12.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (g12AdjBool _ _ = true))

private lemma g12_max_helper {D : Finset (Fin 12)}
    (hcl : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → g12.Adj a b)
    (hext : ∀ x : Fin 12, x ∉ D → ∃ y ∈ D, ¬g12.Adj x y) :
    D ∈ g12.maximalCliquesFinset := by
  rw [SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  exact ⟨fun a ha b hb hab ↦ hcl a ha b hb hab,
    fun x hx ↦ hext x (Finset.mem_coe.not.mp hx)⟩

private lemma g12C1_mem : g12C1 ∈ g12.maximalCliquesFinset :=
  g12_max_helper (by decide) (by decide)

private lemma g12C2_mem : g12C2 ∈ g12.maximalCliquesFinset :=
  g12_max_helper (by decide) (by decide)

private lemma g12C3_mem : g12C3 ∈ g12.maximalCliquesFinset :=
  g12_max_helper (by decide) (by decide)

private lemma g12C4_mem : g12C4 ∈ g12.maximalCliquesFinset :=
  g12_max_helper (by decide) (by decide)

private lemma g12C5_mem : g12C5 ∈ g12.maximalCliquesFinset :=
  g12_max_helper (by decide) (by decide)

private lemma g12C6_mem : g12C6 ∈ g12.maximalCliquesFinset :=
  g12_max_helper (by decide) (by decide)

private lemma subset_of_isClique_mem_except {n : ℕ} {G : SimpleGraph (Fin n)}
    {C D E : Finset (Fin n)} (hcl : G.IsClique (C : Set (Fin n)))
    {a : Fin n} (ha : a ∈ C) (hE : ∀ v ∈ E, v ∉ C)
    (hclosed : ∀ v : Fin n, v ∉ D → v ∈ E ∨ (a ≠ v ∧ ¬G.Adj a v)) :
    C ⊆ D := by
  intro v hv
  by_contra hvD
  rcases hclosed v hvD with hvE | ⟨hne, hnadj⟩
  · exact hE v hvE hv
  · exact hnadj (hcl ha hv hne)

private lemma g12_clique_sub_one (C : Finset (Fin 12)) (hcl : g12.IsClique (C : Set (Fin 12))) :
    C ⊆ g12C1 ∨ C ⊆ g12C2 ∨ C ⊆ g12C3 ∨ C ⊆ g12C4 ∨ C ⊆ g12C5 ∨ C ⊆ g12C6 := by
  by_cases h11 : (11 : Fin 12) ∈ C
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (subset_of_isClique_mem_except (E := (∅ : Finset (Fin 12))) hcl h11 (by simp) (by decide))))))
  · by_cases h8 : (8 : Fin 12) ∈ C
    · by_cases h9 : (9 : Fin 12) ∈ C
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (subset_of_isClique_mem_except
            (E := (∅ : Finset (Fin 12))) hcl h9 (by simp) (by decide)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (subset_of_isClique_mem_except
            (E := ({9} : Finset (Fin 12))) hcl h8 (by simpa) (by decide))))))
    · by_cases h9 : (9 : Fin 12) ∈ C
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (subset_of_isClique_mem_except
            (E := (∅ : Finset (Fin 12))) hcl h9 (by simp) (by decide)))))
      · by_cases h10 : (10 : Fin 12) ∈ C
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (subset_of_isClique_mem_except
              (E := (∅ : Finset (Fin 12))) hcl h10 (by simp) (by decide))))))
        · by_cases h6 : (6 : Fin 12) ∈ C
          · exact Or.inr (Or.inl
              (subset_of_isClique_mem_except
                (E := (∅ : Finset (Fin 12))) hcl h6 (by simp) (by decide)))
          · by_cases h7 : (7 : Fin 12) ∈ C
            · exact Or.inr (Or.inr (Or.inl
                (subset_of_isClique_mem_except
                  (E := (∅ : Finset (Fin 12))) hcl h7 (by simp) (by decide))))
            · exact Or.inl fun v hv ↦ by
                fin_cases v <;> first
                  | decide | exact absurd hv h6 | exact absurd hv h7
                  | exact absurd hv h8 | exact absurd hv h9
                  | exact absurd hv h10 | exact absurd hv h11

private lemma mem_maximalCliquesFinset_g12_iff (C : Finset (Fin 12)) :
    C ∈ g12.maximalCliquesFinset ↔
      C = g12C1 ∨ C = g12C2 ∨ C = g12C3 ∨ C = g12C4 ∨ C = g12C5 ∨ C = g12C6 := by
  constructor
  · intro hC
    rw [SimpleGraph.mem_maximalCliquesFinset_iff] at hC
    have hsub := g12_clique_sub_one C hC.1
    rcases hsub with h | h | h | h | h | h
    · left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g12.isClique_of_mem_maximalCliquesFinset g12C1_mem) (Finset.coe_subset.mpr h)))
    · right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g12.isClique_of_mem_maximalCliquesFinset g12C2_mem) (Finset.coe_subset.mpr h)))
    · right; right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g12.isClique_of_mem_maximalCliquesFinset g12C3_mem) (Finset.coe_subset.mpr h)))
    · right; right; right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g12.isClique_of_mem_maximalCliquesFinset g12C4_mem) (Finset.coe_subset.mpr h)))
    · right; right; right; right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g12.isClique_of_mem_maximalCliquesFinset g12C5_mem) (Finset.coe_subset.mpr h)))
    · right; right; right; right; right; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g12.isClique_of_mem_maximalCliquesFinset g12C6_mem) (Finset.coe_subset.mpr h)))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact g12C1_mem
    · exact g12C2_mem
    · exact g12C3_mem
    · exact g12C4_mem
    · exact g12C5_mem
    · exact g12C6_mem

private lemma g12_mem_O {O : Finset (Fin 12)} {A B : Finset (Fin 12)}
    (hA : A ∈ g12.maximalCliquesFinset) (hB : B ∈ g12.maximalCliquesFinset) (hAB : A ≠ B)
    (hO_eq : A ∩ B = O) (hO2 : 2 ≤ O.card) :
    O ∈ nontrivialCliqueIntersections g12 := by
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(mem_cliqueIntersections_iff g12).mpr ⟨{A, B}, ?_, ?_, ?_⟩, hO2⟩
  · intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> assumption
  · exact le_of_eq (Finset.card_pair hAB).symm
  · rw [cliqueSetOfCliques_def, Finset.inf_insert, Finset.inf_singleton]; exact hO_eq.symm

private lemma g12_O1_mem : ({0, 1} : Finset (Fin 12)) ∈ nontrivialCliqueIntersections g12 :=
  g12_mem_O g12C1_mem g12C6_mem (by decide) (by decide) (by decide)

private lemma g12_O2_mem : ({0, 1, 2} : Finset (Fin 12)) ∈ nontrivialCliqueIntersections g12 :=
  g12_mem_O g12C1_mem g12C4_mem (by decide) (by decide) (by decide)

private lemma g12_O3_mem :
    ({0, 1, 2, 3} : Finset (Fin 12)) ∈ nontrivialCliqueIntersections g12 := by
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(mem_cliqueIntersections_iff g12).mpr ⟨{g12C1, g12C2, g12C3}, ?_, ?_, ?_⟩, by decide⟩
  · intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact g12C1_mem
    · exact g12C2_mem
    · exact g12C3_mem
  · decide
  · rw [cliqueSetOfCliques_def, Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton]
    decide

private lemma g12_P1_mem :
    ({0, 1, 2, 3, 4} : Finset (Fin 12)) ∈ nontrivialCliqueIntersections g12 :=
  g12_mem_O g12C1_mem g12C2_mem (by decide) (by decide) (by decide)

private lemma g12_P2_mem :
    ({0, 1, 2, 3, 5} : Finset (Fin 12)) ∈ nontrivialCliqueIntersections g12 :=
  g12_mem_O g12C1_mem g12C3_mem (by decide) (by decide) (by decide)

private lemma g12_Q2_mem : ({0, 1, 2, 8} : Finset (Fin 12)) ∈ nontrivialCliqueIntersections g12 :=
  g12_mem_O g12C4_mem g12C5_mem (by decide) (by decide) (by decide)

private lemma g12_containingCliques_P1 :
    containingCliques g12 {0, 1, 2, 3, 4} = {g12C1, g12C2} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g12_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩

private lemma g12_containingCliques_P2 :
    containingCliques g12 {0, 1, 2, 3, 5} = {g12C1, g12C3} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g12_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩

private lemma g12_containingCliques_Q2 :
    containingCliques g12 {0, 1, 2, 8} = {g12C4, g12C5} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g12_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide⟩

/-- **Erratum counterexample (non-closure of `C` under binary intersection)**:
The family `C = cliqueFamilyOfIntersections g12 = {K(O) | O ∈ O'}` is *not* closed under binary
intersection: `K({0, 1, 2, 3, 4}) ∈ C` and `K({0, 1, 2, 3, 5}) ∈ C`, yet their intersection is
the singleton `{g12C1} ∉ C` (and `K({0, 1, 2, 3, 4}) ∩ K({0, 1, 2, 8}) = ∅ ∉ C`). -/
theorem not_inter_mem_cliqueFamilyOfIntersections :
    ∃ Y₁ ∈ cliqueFamilyOfIntersections g12, ∃ Y₂ ∈ cliqueFamilyOfIntersections g12,
      Y₁ ∩ Y₂ ∉ cliqueFamilyOfIntersections g12 := by
  refine ⟨containingCliques g12 {0, 1, 2, 3, 4},
    (mem_cliqueFamilyOfIntersections_iff g12).mpr
      ⟨{0, 1, 2, 3, 4}, ((mem_nontrivialCliqueIntersections_iff g12).mp g12_P1_mem).1, rfl⟩,
    containingCliques g12 {0, 1, 2, 3, 5},
    (mem_cliqueFamilyOfIntersections_iff g12).mpr
      ⟨{0, 1, 2, 3, 5}, ((mem_nontrivialCliqueIntersections_iff g12).mp g12_P2_mem).1, rfl⟩, ?_⟩
  rw [g12_containingCliques_P1, g12_containingCliques_P2, mem_cliqueFamilyOfIntersections_iff]
  rintro ⟨O, hO, hEq⟩
  have h2 := two_le_card_containingCliques_of_mem_cliqueIntersections g12 hO
  rw [← hEq] at h2
  have hcard : ({g12C1, g12C2} ∩ ({g12C1, g12C3} : Finset (Finset (Fin 12)))).card = 1 := by decide
  omega

/-- Literal universal negation of binary-intersection closure of `cliqueFamilyOfIntersections G`
under all standing hypotheses (`[Fintype V] [DecidableEq V] [Nonempty V]`). -/
theorem not_forall_inter_mem_cliqueFamilyOfIntersections :
    ¬∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      {Y₁ Y₂ : Finset (Finset V)},
      Y₁ ∈ cliqueFamilyOfIntersections G → Y₂ ∈ cliqueFamilyOfIntersections G →
        Y₁ ∩ Y₂ ∈ cliqueFamilyOfIntersections G := by
  intro h
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hnot⟩ := not_inter_mem_cliqueFamilyOfIntersections
  exact hnot (h (Fin 12) g12 hY₁ hY₂)

private lemma exists_cfsLevelVertex_pair_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ)
    {y₁ y₂ : CFSLevelVertex G (n + 3)} (hy12 : y₁ ≠ y₂)
    {z₁ z₂ : CFSLevelVertex G (n + 2)} (hz12 : z₁ ≠ z₂)
    (hz1_y1 : z₁ ∈ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) y₁)
    (hz1_y2 : z₁ ∈ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) y₂)
    (hz2_y1 : z₂ ∈ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) y₁)
    (hz2_y2 : z₂ ∈ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) y₂)
    (hclean : ∀ p : Fin (n + 4), p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ n + 1) →
      (cleanFactorSeries G (n + 2)).levelNeighbors p (cfsToStage G (n + 3) (n + 2) le_rfl y₁) =
        (cleanFactorSeries G (n + 2)).levelNeighbors p (cfsToStage G (n + 3) (n + 2) le_rfl y₂)) :
    ∃ x : CFSLevelVertex G (n + 4),
      y₁ ∈ cfsLevelNeighbors G (n + 4) (n + 3) (by omega) x ∧
      y₂ ∈ cfsLevelNeighbors G (n + 4) (n + 3) (by omega) x ∧
      z₁ ∈ cfsLevelNeighbors G (n + 4) (n + 2) (by omega) x ∧
      z₂ ∈ cfsLevelNeighbors G (n + 4) (n + 2) (by omega) x ∧
      (∀ u : cleanFactorSeriesVertex G (n + 2),
        (cleanFactorSeries G (n + 2)).graph.Adj (cfsToStage G (n + 3) (n + 2) le_rfl y₁) u →
        (cleanFactorSeries G (n + 2)).graph.Adj (cfsToStage G (n + 3) (n + 2) le_rfl y₂) u →
        u ∈ x.1) := by
  classical
  let S : Finset (cleanFactorSeriesVertex G (n + 2)) :=
    {cfsToStage G (n + 3) (n + 2) le_rfl y₁, cfsToStage G (n + 3) (n + 2) le_rfl y₂}
  let X : Finset (cleanFactorSeriesVertex G (n + 2)) :=
    S ∪ S.inf (cleanFactorSeries G (n + 2)).neighbors
  have hSsub : S ⊆ (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3)) := by
    intro u hu; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;>
      exact (MultipartiteGraph.mem_level_iff _).mpr (cfsToStage_part ..)
  have hSne : S.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hS2 : 2 ≤ S.card :=
    le_of_eq
      (Finset.card_pair (fun h ↦ hy12 (cfsToStage_injective G (n + 3) (n + 2) le_rfl h))).symm
  let Z : Finset (cleanFactorSeriesVertex G (n + 2)) :=
    {cfsToStage G (n + 2) (n + 2) (by omega) z₁, cfsToStage G (n + 2) (n + 2) (by omega) z₂}
  have hZ_sub : Z ⊆ S.inf (cleanFactorSeries G (n + 2)).neighbors := by
    intro u hu; rw [MultipartiteGraph.mem_inf_neighbors_iff hSne]
    simp only [S, Z, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> rintro a (rfl | rfl)
    · exact (mem_cfsLevelNeighbors_succ_iff G (by omega) y₁ z₁).mp hz1_y1
    · exact (mem_cfsLevelNeighbors_succ_iff G (by omega) y₂ z₁).mp hz1_y2
    · exact (mem_cfsLevelNeighbors_succ_iff G (by omega) y₁ z₂).mp hz2_y1
    · exact (mem_cfsLevelNeighbors_succ_iff G (by omega) y₂ z₂).mp hz2_y2
  have hZ_card : Z.card = 2 :=
    Finset.card_pair (fun h ↦ hz12 (cfsToStage_injective G (n + 2) (n + 2) (by omega) h))
  have hX_mem : X ∈ (cleanFactorSeries G (n + 2)).cleanFactorSet := by
    rw [MultipartiteGraph.mem_cleanFactorSet_iff]; refine ⟨?_, ?_⟩
    · rw [MultipartiteGraph.mem_factorSet_iff]; refine ⟨?_, ?_⟩
      · rw [MultipartiteGraph.mem_weakFactorSet_iff]; refine ⟨S, hSsub, hS2, ?_, rfl⟩
        exact le_of_eq_of_le hZ_card.symm (Finset.card_le_card hZ_sub)
      · rw [sdiff_level_last_eq_inf_neighbors _ hSsub hSne]
        have hZ_inter : Z ⊆ S.inf (cleanFactorSeries G (n + 2)).neighbors ∩
            (cleanFactorSeries G (n + 2)).level (⟨n + 2, by omega⟩ : Fin (n + 4)) := by
          intro u hu
          rw [Finset.mem_inter]
          refine ⟨hZ_sub hu, ?_⟩
          simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;>
            exact (MultipartiteGraph.mem_level_iff _).mpr (cfsToStage_part ..)
        exact le_of_eq_of_le hZ_card.symm (Finset.card_le_card hZ_inter)
    · intro u1 hu1 u2 hu2 p hp
      rw [MultipartiteGraph.weakFactorSet_inter_level_last hSsub hSne] at hu1 hu2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
      · rfl
      · exact hclean p hp
      · exact (hclean p hp).symm
      · rfl
  obtain ⟨Y, hY_max, hXY⟩ := MultipartiteGraph.exists_mem_maximalElements_superset hX_mem
  let x : CFSLevelVertex G (n + 4) := ⟨Y, hY_max⟩
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x y₁, cfsToStage_succ_top,
      cfsToStage_succ_of_lt G (n + 1) (n + 2) (by omega), cfsStepInr_adj_cfsStepInl_iff]
    exact hXY (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  · rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x y₂, cfsToStage_succ_top,
      cfsToStage_succ_of_lt G (n + 1) (n + 2) (by omega), cfsStepInr_adj_cfsStepInl_iff]
    exact hXY (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  · rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z₁, cfsToStage_succ_top,
      cfsToStage_succ_of_lt G n (n + 2) (by omega), cfsStepInr_adj_cfsStepInl_iff]
    exact hXY (Finset.mem_union_right _ (hZ_sub (Finset.mem_insert_self _ _)))
  · rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z₂, cfsToStage_succ_top,
      cfsToStage_succ_of_lt G n (n + 2) (by omega), cfsStepInr_adj_cfsStepInl_iff]
    exact hXY (Finset.mem_union_right _
      (hZ_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  · intro u hu1 hu2
    refine hXY (Finset.mem_union_right _ ((MultipartiteGraph.mem_inf_neighbors_iff hSne).mpr ?_))
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hu1
    · exact hu2

/-- **Erratum counterexample (top entry `O_{k-1}(x) = V(G)` at `k = 4`)**:
At `k = 4`, `CFSLevelVertex g12 4` contains a vertex `x` whose last characterising-sequence entry
`O_3(x) = charSeqElem g12 4 (by omega) x 2` equals `Finset.univ` (`V(g12)`), outside `O'`. -/
theorem exists_cfsLevelVertex_four_last_eq_univ :
    ∃ x : CFSLevelVertex g12 4, charSeqElem g12 4 (by omega) x 2 = Finset.univ := by
  classical
  let s₁ : Fin 2 → Finset (Fin 12) := ![{0, 1}, {0, 1, 2, 3, 4}]
  let s₂ : Fin 2 → Finset (Fin 12) := ![{0, 1}, {0, 1, 2, 8}]
  obtain ⟨y₁, hy₁⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g12 (by omega : 2 ≤ 3) s₁
    (fun i ↦ by fin_cases i <;> [exact g12_O1_mem; exact g12_P1_mem])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [s₁]; decide))
  obtain ⟨y₂, hy₂⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g12 (by omega : 2 ≤ 3) s₂
    (fun i ↦ by fin_cases i <;> [exact g12_O1_mem; exact g12_Q2_mem])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [s₂]; decide))
  obtain ⟨z₁, hz₁⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g12 (by omega : 2 ≤ 2)
    (fun _ ↦ {0, 1}) (fun _ ↦ g12_O1_mem) (fun _ _ h ↦ by omega)
  obtain ⟨z₂, hz₂⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g12 (by omega : 2 ≤ 2)
    (fun _ ↦ {0, 1, 2}) (fun _ ↦ g12_O2_mem) (fun _ _ h ↦ by omega)
  have hy1_0 : charSeqElem g12 3 (by omega) y₁ 0 = {0, 1} := by
    change charSeq g12 3 (by omega) y₁ ⟨0, by omega⟩ = {0, 1}; rw [hy₁]; rfl
  have hy1_1 : charSeqElem g12 3 (by omega) y₁ 1 = {0, 1, 2, 3, 4} := by
    change charSeq g12 3 (by omega) y₁ ⟨1, by omega⟩ = {0, 1, 2, 3, 4}; rw [hy₁]; rfl
  have hy2_0 : charSeqElem g12 3 (by omega) y₂ 0 = {0, 1} := by
    change charSeq g12 3 (by omega) y₂ ⟨0, by omega⟩ = {0, 1}; rw [hy₂]; rfl
  have hy2_1 : charSeqElem g12 3 (by omega) y₂ 1 = {0, 1, 2, 8} := by
    change charSeq g12 3 (by omega) y₂ ⟨1, by omega⟩ = {0, 1, 2, 8}; rw [hy₂]; rfl
  have hz1_0 : charSeqElem g12 2 (by omega) z₁ 0 = {0, 1} := by
    change charSeq g12 2 (by omega) z₁ ⟨0, by omega⟩ = {0, 1}; rw [hz₁]
  have hz2_0 : charSeqElem g12 2 (by omega) z₂ 0 = {0, 1, 2} := by
    change charSeq g12 2 (by omega) z₂ ⟨0, by omega⟩ = {0, 1, 2}; rw [hz₂]
  have hy12_ne : y₁ ≠ y₂ := fun h ↦ by
    have := congrArg (fun w ↦ charSeqElem g12 3 (by omega) w 1) h
    rw [hy1_1, hy2_1] at this; revert this; decide
  have hz12_ne : z₁ ≠ z₂ := fun h ↦ by
    have := congrArg (fun w ↦ charSeqElem g12 2 (by omega) w 0) h
    rw [hz1_0, hz2_0] at this; revert this; decide
  obtain ⟨x, hy1_mem_V3, hy2_mem_V3, _, _, _⟩ :=
    exists_cfsLevelVertex_pair_step g12 0 hy12_ne hz12_ne
      (by rw [cfsLevelNeighbors_eq_chainFilter g12 (by omega) (by omega) y₁ z₁, hz1_0, hy1_0, hy1_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g12 (by omega) (by omega) y₂ z₁, hz1_0, hy2_0, hy2_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g12 (by omega) (by omega) y₁ z₂, hz2_0, hy1_0, hy1_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g12 (by omega) (by omega) y₂ z₂, hz2_0, hy2_0, hy2_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (fun p hp ↦ by
        have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by rcases hp with h0 | ⟨h2, hle⟩ <;> omega)
        subst hp0
        ext w
        rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
        refine and_congr_left fun hpart ↦ ?_
        obtain ⟨v, hv⟩ := (mem_level_cfsToStage_iff g12 2 (by omega)).mp
          ((MultipartiteGraph.mem_level_iff _).mpr hpart)
        rw [← hv, ← mem_cfsLevelNeighbors_succ_iff g12 (m := 2) (j := 0) (by omega) y₁ v,
          ← mem_cfsLevelNeighbors_succ_iff g12 (m := 2) (j := 0) (by omega) y₂ v]
        change (v : Fin 12) ∈ charSeqElem g12 3 (by omega) y₁ 0 ↔
          (v : Fin 12) ∈ charSeqElem g12 3 (by omega) y₂ 0
        rw [hy1_0, hy2_0])
  refine ⟨x, ?_⟩
  rw [charSeqElem_last_eq]
  have hemp : cfsLevelOneCliques g12 4 (by omega) x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    have h1 := ((mem_cfsLevelOneCliques_succ_iff g12 1 x).mp hC).2 y₁ hy1_mem_V3
    have h2 := ((mem_cfsLevelOneCliques_succ_iff g12 1 x).mp hC).2 y₂ hy2_mem_V3
    rw [((charSeqInvariant g12 3 (by omega)).last_closed y₁).2.symm, hy1_1,
      g12_containingCliques_P1] at h1
    rw [((charSeqInvariant g12 3 (by omega)).last_closed y₂).2.symm, hy2_1,
      g12_containingCliques_Q2] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> revert h <;> decide
  rw [hemp, cliqueSetOfCliques_empty]

/-- Literal universal negation of `O_{k-1}(x) ∈ O'` under all standing hypotheses
(`[Fintype V] [DecidableEq V] [Nonempty V]`). -/
theorem not_forall_charSeqElem_last_mem_cliqueIntersections :
    ¬∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      {k : ℕ} (hk : 2 ≤ k) (x : CFSLevelVertex G k),
      charSeqElem G k hk x (k - 2) ∈ cliqueIntersections G := by
  intro h
  obtain ⟨x, hx⟩ := exists_cfsLevelVertex_four_last_eq_univ
  have hmem : (Finset.univ : Finset (Fin 12)) ∈ cliqueIntersections g12 := by
    rw [← hx]
    exact h (Fin 12) g12 (k := 4) (by omega) x
  have h2 := two_le_card_containingCliques_of_mem_cliqueIntersections g12 hmem
  have hmax2 : 2 ≤ g12.maximalCliquesFinset.card :=
    two_le_card_maximalCliques_of_cfsLevelVertex g12 (by omega) x
  rw [containingCliques_univ_eq_empty_of_two_le_card g12 hmax2, Finset.card_empty] at h2
  omega

/-- Maximal clique `C₁ = {0, 1, 2, 3, 4, 5}` of `g9`. -/
def g9C1 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}

/-- Maximal clique `C₂ = {0, 1, 2, 3, 4, 6}` of `g9`. -/
def g9C2 : Finset (Fin 9) := {0, 1, 2, 3, 4, 6}

/-- Maximal clique `C₃ = {0, 1, 2, 3, 5, 7}` of `g9`. -/
def g9C3 : Finset (Fin 9) := {0, 1, 2, 3, 5, 7}

/-- Maximal clique `C₄ = {0, 1, 8}` of `g9`. -/
def g9C4 : Finset (Fin 9) := {0, 1, 8}

/-- Finite `9`-vertex simple graph whose maximal cliques are `g9C1`, `g9C2`, `g9C3`, `g9C4`. -/
def g9 : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ ((u ∈ g9C1 ∧ v ∈ g9C1) ∨ (u ∈ g9C2 ∧ v ∈ g9C2) ∨
    (u ∈ g9C3 ∧ v ∈ g9C3) ∨ (u ∈ g9C4 ∧ v ∈ g9C4))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm
    (fun h2 ↦ h2.imp And.symm (fun h3 ↦ h3.imp And.symm And.symm))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelG9Adj : DecidableRel g9.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private lemma g9_max_helper {C : Finset (Fin 9)}
    (hcl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → g9.Adj u v)
    (hmax : ∀ w : Fin 9, w ∉ C → ∃ u ∈ C, ¬g9.Adj u w) :
    C ∈ g9.maximalCliquesFinset := by
  rw [SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨fun u hu v hv huv ↦ hcl u hu v hv huv, ?_⟩
  intro w hw
  obtain ⟨u, hu, hnadj⟩ := hmax w hw
  exact ⟨u, hu, fun hadj ↦ hnadj (g9.symm.1 _ _ hadj)⟩

private lemma g9C1_mem : g9C1 ∈ g9.maximalCliquesFinset := g9_max_helper (by decide) (by decide)
private lemma g9C2_mem : g9C2 ∈ g9.maximalCliquesFinset := g9_max_helper (by decide) (by decide)
private lemma g9C3_mem : g9C3 ∈ g9.maximalCliquesFinset := g9_max_helper (by decide) (by decide)
private lemma g9C4_mem : g9C4 ∈ g9.maximalCliquesFinset := g9_max_helper (by decide) (by decide)

private lemma g9_clique_sub_one (C : Finset (Fin 9)) (hcl : g9.IsClique (C : Set (Fin 9))) :
    C ⊆ g9C1 ∨ C ⊆ g9C2 ∨ C ⊆ g9C3 ∨ C ⊆ g9C4 := by
  by_cases h8 : (8 : Fin 9) ∈ C
  · exact Or.inr (Or.inr (Or.inr
      (subset_of_isClique_mem_except (E := (∅ : Finset (Fin 9))) hcl h8 (by simp) (by decide))))
  · by_cases h6 : (6 : Fin 9) ∈ C
    · exact Or.inr (Or.inl
        (subset_of_isClique_mem_except (E := (∅ : Finset (Fin 9))) hcl h6 (by simp) (by decide)))
    · by_cases h7 : (7 : Fin 9) ∈ C
      · exact Or.inr (Or.inr (Or.inl
          (subset_of_isClique_mem_except (E := (∅ : Finset (Fin 9))) hcl h7 (by simp) (by decide))))
      · exact Or.inl fun v hv ↦ by
          fin_cases v <;> first
            | decide | exact absurd hv h6 | exact absurd hv h7 | exact absurd hv h8

private lemma mem_maximalCliquesFinset_g9_iff (C : Finset (Fin 9)) :
    C ∈ g9.maximalCliquesFinset ↔ C = g9C1 ∨ C = g9C2 ∨ C = g9C3 ∨ C = g9C4 := by
  constructor
  · intro hC
    rw [SimpleGraph.mem_maximalCliquesFinset_iff] at hC
    rcases g9_clique_sub_one C hC.1 with h | h | h | h
    · left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g9.isClique_of_mem_maximalCliquesFinset g9C1_mem) (Finset.coe_subset.mpr h)))
    · right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g9.isClique_of_mem_maximalCliquesFinset g9C2_mem) (Finset.coe_subset.mpr h)))
    · right; right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g9.isClique_of_mem_maximalCliquesFinset g9C3_mem) (Finset.coe_subset.mpr h)))
    · right; right; right; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g9.isClique_of_mem_maximalCliquesFinset g9C4_mem) (Finset.coe_subset.mpr h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact g9C1_mem
    · exact g9C2_mem
    · exact g9C3_mem
    · exact g9C4_mem

private lemma g9_mem_O {O A B : Finset (Fin 9)}
    (hA : A ∈ g9.maximalCliquesFinset) (hB : B ∈ g9.maximalCliquesFinset) (hAB : A ≠ B)
    (hO_eq : A ∩ B = O) (hO2 : 2 ≤ O.card) :
    O ∈ nontrivialCliqueIntersections g9 := by
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(mem_cliqueIntersections_iff g9).mpr ⟨{A, B}, ?_, ?_, ?_⟩, hO2⟩
  · intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> assumption
  · exact le_of_eq (Finset.card_pair hAB).symm
  · rw [cliqueSetOfCliques_def, Finset.inf_insert, Finset.inf_singleton]; exact hO_eq.symm

private lemma g9_O1_mem : ({0, 1} : Finset (Fin 9)) ∈ nontrivialCliqueIntersections g9 :=
  g9_mem_O g9C1_mem g9C4_mem (by decide) (by decide) (by decide)

private lemma g9_O2_mem : ({0, 1, 2, 3} : Finset (Fin 9)) ∈ nontrivialCliqueIntersections g9 := by
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(mem_cliqueIntersections_iff g9).mpr ⟨{g9C1, g9C2, g9C3}, ?_, ?_, ?_⟩, by decide⟩
  · intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact g9C1_mem
    · exact g9C2_mem
    · exact g9C3_mem
  · decide
  · rw [cliqueSetOfCliques_def, Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton]
    decide

private lemma g9_P1_mem :
    ({0, 1, 2, 3, 4} : Finset (Fin 9)) ∈ nontrivialCliqueIntersections g9 :=
  g9_mem_O g9C1_mem g9C2_mem (by decide) (by decide) (by decide)

private lemma g9_P2_mem :
    ({0, 1, 2, 3, 5} : Finset (Fin 9)) ∈ nontrivialCliqueIntersections g9 :=
  g9_mem_O g9C1_mem g9C3_mem (by decide) (by decide) (by decide)

private lemma g9_containingCliques_P1 :
    containingCliques g9 {0, 1, 2, 3, 4} = {g9C1, g9C2} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g9_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩

private lemma g9_containingCliques_P2 :
    containingCliques g9 {0, 1, 2, 3, 5} = {g9C1, g9C3} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g9_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩

private lemma g9_subset_g9C1_of_mem_O {O : Finset (Fin 9)}
    (hO : O ∈ nontrivialCliqueIntersections g9) : O ⊆ g9C1 := by
  have hK2 := two_le_card_containingCliques_of_mem_cliqueIntersections g9
    ((mem_nontrivialCliqueIntersections_iff g9).mp hO).1
  obtain ⟨D₁, hD₁, D₂, hD₂, hD12⟩ := Finset.one_lt_card.mp hK2
  obtain ⟨hD₁m, hsub₁⟩ := (mem_containingCliques_iff g9).mp hD₁
  obtain ⟨hD₂m, hsub₂⟩ := (mem_containingCliques_iff g9).mp hD₂
  intro v hv
  have hv1 := hsub₁ hv
  have hv2 := hsub₂ hv
  rcases (mem_maximalCliquesFinset_g9_iff D₁).mp hD₁m with rfl | rfl | rfl | rfl <;>
    rcases (mem_maximalCliquesFinset_g9_iff D₂).mp hD₂m with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hD12
    | (fin_cases v <;> revert hv1 hv2 <;> decide)

private lemma exists_g9_level4_C1 :
    ∃ x : CFSLevelVertex g9 4,
      charSeq g9 4 (by omega) x = ![{0, 1}, {0, 1, 2, 3}, g9C1] := by
  classical
  let s₁ : Fin 2 → Finset (Fin 9) := ![{0, 1}, {0, 1, 2, 3, 4}]
  let s₂ : Fin 2 → Finset (Fin 9) := ![{0, 1}, {0, 1, 2, 3, 5}]
  obtain ⟨y₁, hy₁⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g9 (by omega : 2 ≤ 3) s₁
    (fun i ↦ by fin_cases i <;> [exact g9_O1_mem; exact g9_P1_mem])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [s₁]; decide))
  obtain ⟨y₂, hy₂⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g9 (by omega : 2 ≤ 3) s₂
    (fun i ↦ by fin_cases i <;> [exact g9_O1_mem; exact g9_P2_mem])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [s₂]; decide))
  obtain ⟨z₁, hz₁⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g9 (by omega : 2 ≤ 2)
    (fun _ ↦ {0, 1}) (fun _ ↦ g9_O1_mem) (fun _ _ h ↦ by omega)
  obtain ⟨z₂, hz₂⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g9 (by omega : 2 ≤ 2)
    (fun _ ↦ {0, 1, 2, 3}) (fun _ ↦ g9_O2_mem) (fun _ _ h ↦ by omega)
  have hy1_0 : charSeqElem g9 3 (by omega) y₁ 0 = {0, 1} := by
    change charSeq g9 3 (by omega) y₁ ⟨0, by omega⟩ = {0, 1}; rw [hy₁]; rfl
  have hy1_1 : charSeqElem g9 3 (by omega) y₁ 1 = {0, 1, 2, 3, 4} := by
    change charSeq g9 3 (by omega) y₁ ⟨1, by omega⟩ = {0, 1, 2, 3, 4}; rw [hy₁]; rfl
  have hy2_0 : charSeqElem g9 3 (by omega) y₂ 0 = {0, 1} := by
    change charSeq g9 3 (by omega) y₂ ⟨0, by omega⟩ = {0, 1}; rw [hy₂]; rfl
  have hy2_1 : charSeqElem g9 3 (by omega) y₂ 1 = {0, 1, 2, 3, 5} := by
    change charSeq g9 3 (by omega) y₂ ⟨1, by omega⟩ = {0, 1, 2, 3, 5}; rw [hy₂]; rfl
  have hz1_0 : charSeqElem g9 2 (by omega) z₁ 0 = {0, 1} := by
    change charSeq g9 2 (by omega) z₁ ⟨0, by omega⟩ = {0, 1}; rw [hz₁]
  have hz2_0 : charSeqElem g9 2 (by omega) z₂ 0 = {0, 1, 2, 3} := by
    change charSeq g9 2 (by omega) z₂ ⟨0, by omega⟩ = {0, 1, 2, 3}; rw [hz₂]
  have hy12_ne : y₁ ≠ y₂ := fun h ↦ by
    have := congrArg (fun w ↦ charSeqElem g9 3 (by omega) w 1) h
    rw [hy1_1, hy2_1] at this; revert this; decide
  have hz12_ne : z₁ ≠ z₂ := fun h ↦ by
    have := congrArg (fun w ↦ charSeqElem g9 2 (by omega) w 0) h
    rw [hz1_0, hz2_0] at this; revert this; decide
  obtain ⟨x, hy1_mem_V3, hy2_mem_V3, _, hz2_mem_V2, _⟩ :=
    exists_cfsLevelVertex_pair_step g9 0 hy12_ne hz12_ne
      (by rw [cfsLevelNeighbors_eq_chainFilter g9 (by omega) (by omega) y₁ z₁, hz1_0, hy1_0, hy1_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g9 (by omega) (by omega) y₂ z₁, hz1_0, hy2_0, hy2_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g9 (by omega) (by omega) y₁ z₂, hz2_0, hy1_0, hy1_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g9 (by omega) (by omega) y₂ z₂, hz2_0, hy2_0, hy2_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (fun p hp ↦ by
        have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by rcases hp with h0 | ⟨h2, hle⟩ <;> omega)
        subst hp0
        ext w
        rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
        refine and_congr_left fun hpart ↦ ?_
        obtain ⟨v, hv⟩ := (mem_level_cfsToStage_iff g9 2 (by omega)).mp
          ((MultipartiteGraph.mem_level_iff _).mpr hpart)
        rw [← hv, ← mem_cfsLevelNeighbors_succ_iff g9 (m := 2) (j := 0) (by omega) y₁ v,
          ← mem_cfsLevelNeighbors_succ_iff g9 (m := 2) (j := 0) (by omega) y₂ v]
        change (v : Fin 9) ∈ charSeqElem g9 3 (by omega) y₁ 0 ↔
          (v : Fin 9) ∈ charSeqElem g9 3 (by omega) y₂ 0
        rw [hy1_0, hy2_0])
  have hO0_eq : charSeqElem g9 4 (by omega) x 0 = {0, 1} := by
    have h0 := cfsLevelNeighbors_eq_of_mem_top_clean g9 0 x hy1_mem_V3 (Or.inl rfl)
    rw [← hy1_0]
    ext v
    have h0' : (v : CFSLevelVertex g9 0) ∈ cfsLevelNeighbors g9 4 0 (by omega) x ↔
        (v : CFSLevelVertex g9 0) ∈ cfsLevelNeighbors g9 3 0 (by omega) y₁ := by
      rw [h0]
    exact h0'
  have hO1_eq : charSeqElem g9 4 (by omega) x 1 = {0, 1, 2, 3} := by
    apply Finset.Subset.antisymm
    · have hsub1 :=
        ((cfsLevelNeighbors_eq_chainFilter g9 (by omega) (by omega) x y₁).mp hy1_mem_V3).1
      have hsub2 :=
        ((cfsLevelNeighbors_eq_chainFilter g9 (by omega) (by omega) x y₂).mp hy2_mem_V3).1
      rw [hy1_1] at hsub1
      rw [hy2_1] at hsub2
      intro v hv
      have hv1 : v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := hsub1 hv
      have hv2 : v ∈ ({0, 1, 2, 3, 5} : Finset (Fin 9)) := hsub2 hv
      fin_cases v <;> revert hv1 hv2 <;> decide
    · rw [charSeqElem_succ_of_lt g9 (m := 0) (by omega) (by omega) x]
      have hFsub : (g9.maximalCliquesFinset.filter fun C ↦
          ∀ t ∈ cfsLevelNeighbors g9 4 2 (by omega) x, C ∈ cfsLevelOneCliques g9 2 (by omega) t) ⊆
          cfsLevelOneCliques g9 2 (by omega) z₂ := fun C hC ↦
        (Finset.mem_filter.mp hC).2 z₂ hz2_mem_V2
      intro v hv
      rw [mem_cliqueSetOfCliques_iff]
      intro C hC
      have hCz₂ : C ∈ containingCliques g9 {0, 1, 2, 3} := by
        have hcl := ((charSeqInvariant g9 2 (by omega)).last_closed z₂).2
        simp only [Nat.sub_self, hz2_0] at hcl
        rw [hcl]
        exact hFsub hC
      exact ((mem_containingCliques_iff g9).mp hCz₂).2 hv
  have hV1_eq : cfsLevelOneCliques g9 4 (by omega) x = {g9C1} := by
    ext C; rw [mem_cfsLevelOneCliques_succ_iff g9 1 x]; simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨_, hall⟩
      have h1 := hall y₁ hy1_mem_V3
      have h2 := hall y₂ hy2_mem_V3
      rw [((charSeqInvariant g9 3 (by omega)).last_closed y₁).2.symm, hy1_1,
        g9_containingCliques_P1] at h1
      rw [((charSeqInvariant g9 3 (by omega)).last_closed y₂).2.symm, hy2_1,
        g9_containingCliques_P2] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        first | exact rfl | (exfalso; revert h; decide)
    · rintro rfl; refine ⟨g9C1_mem, fun y _ ↦ ?_⟩
      have hcl := ((charSeqInvariant g9 (1 + 2) (by omega)).last_closed y).2
      simp only [show (1 : ℕ) + 2 - 2 = 1 from rfl] at hcl
      rw [← hcl]
      exact (mem_containingCliques_iff g9).mpr ⟨g9C1_mem, g9_subset_g9C1_of_mem_O
        ((charSeqInvariant g9 (1 + 2) (by omega)).last_mem_O_of_eq_three rfl y)⟩
  have hO3_eq : charSeqElem g9 4 (by omega) x 2 = g9C1 := by
    rw [charSeqElem_last_eq, hV1_eq, cliqueSetOfCliques_singleton]
  refine ⟨x, ?_⟩
  funext i
  fin_cases i
  · exact hO0_eq
  · exact hO1_eq
  · exact hO3_eq

/-- **Erratum counterexample (`O_{k-1}(x) = C₁ ∉ O'` at `k = 4`)**:
At `k = 4`, `CFSLevelVertex g9 4` contains a vertex `x` whose last entry
`O_3(x) = charSeqElem g9 4 (by omega) x 2` equals the single maximal clique `g9C1`, which
belongs to `nontrivialCliqueClosureFamily g9` and NOT to `O' = cliqueIntersections g9`. -/
theorem exists_cfsLevelVertex_four_last_eq_g9C1 :
    ∃ x : CFSLevelVertex g9 4,
      charSeqElem g9 4 (by omega) x 2 = g9C1 ∧
        charSeqElem g9 4 (by omega) x 2 ∉ cliqueIntersections g9 := by
  obtain ⟨x, hx⟩ := exists_g9_level4_C1
  have hO3_eq : charSeqElem g9 4 (by omega) x 2 = g9C1 := by
    change charSeq g9 4 (by omega) x ⟨2, by omega⟩ = g9C1; rw [hx]; rfl
  refine ⟨x, hO3_eq, fun hmem ↦ ?_⟩
  rw [hO3_eq] at hmem
  have h2 := two_le_card_containingCliques_of_mem_cliqueIntersections g9 hmem
  rw [containingCliques_of_mem_maximalCliques g9 g9C1_mem, Finset.card_singleton] at h2
  omega

/-- Maximal clique `C₁ = {0, 1, 2, 3, 4, 5}` of `g13`. -/
def g13C1 : Finset (Fin 13) := {0, 1, 2, 3, 4, 5}
/-- Maximal clique `C₂ = {0, 1, 2, 3, 4, 6}` of `g13`. -/
def g13C2 : Finset (Fin 13) := {0, 1, 2, 3, 4, 6}
/-- Maximal clique `C₃ = {0, 1, 2, 3, 5, 7}` of `g13`. -/
def g13C3 : Finset (Fin 13) := {0, 1, 2, 3, 5, 7}
/-- Maximal clique `C₄ = {0, 1, 2, 8, 9}` of `g13`. -/
def g13C4 : Finset (Fin 13) := {0, 1, 2, 8, 9}
/-- Maximal clique `C₅ = {0, 1, 2, 3, 10, 11}` of `g13`. -/
def g13C5 : Finset (Fin 13) := {0, 1, 2, 3, 10, 11}
/-- Maximal clique `C₆ = {0, 1, 2, 3, 10, 12}` of `g13`. -/
def g13C6 : Finset (Fin 13) := {0, 1, 2, 3, 10, 12}

/-- Decidable adjacency on `Fin 13` whose maximal cliques are `g13C1, ..., g13C6`. -/
def g13AdjBool (u v : Fin 13) : Bool :=
  u != v &&
    ((u ∈ g13C1 && v ∈ g13C1) ||
     (u ∈ g13C2 && v ∈ g13C2) ||
     (u ∈ g13C3 && v ∈ g13C3) ||
     (u ∈ g13C4 && v ∈ g13C4) ||
     (u ∈ g13C5 && v ∈ g13C5) ||
     (u ∈ g13C6 && v ∈ g13C6))

/-- Finite `13`-vertex simple graph used for the `k = 5` counterexample `O_3(w) = g13C1 ∉ O`. -/
def g13 : SimpleGraph (Fin 13) where
  Adj u v := g13AdjBool u v = true
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by intro u h; fin_cases u <;> revert h <;> decide⟩

private instance instDecidableRelG13Adj : DecidableRel g13.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (g13AdjBool _ _ = true))

private lemma g13_max_helper {C : Finset (Fin 13)}
    (hcl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → g13.Adj u v)
    (hmax : ∀ w : Fin 13, w ∉ C → ∃ u ∈ C, ¬g13.Adj u w) :
    C ∈ g13.maximalCliquesFinset := by
  rw [SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨fun u hu v hv huv ↦ hcl u hu v hv huv, ?_⟩
  intro w hw
  obtain ⟨u, hu, hnadj⟩ := hmax w hw
  exact ⟨u, hu, fun hadj ↦ hnadj (g13.symm.1 _ _ hadj)⟩

private lemma g13C1_mem : g13C1 ∈ g13.maximalCliquesFinset := g13_max_helper (by decide) (by decide)
private lemma g13C2_mem : g13C2 ∈ g13.maximalCliquesFinset := g13_max_helper (by decide) (by decide)
private lemma g13C3_mem : g13C3 ∈ g13.maximalCliquesFinset := g13_max_helper (by decide) (by decide)
private lemma g13C4_mem : g13C4 ∈ g13.maximalCliquesFinset := g13_max_helper (by decide) (by decide)
private lemma g13C5_mem : g13C5 ∈ g13.maximalCliquesFinset := g13_max_helper (by decide) (by decide)
private lemma g13C6_mem : g13C6 ∈ g13.maximalCliquesFinset := g13_max_helper (by decide) (by decide)

private lemma g13_clique_sub_one (C : Finset (Fin 13)) (hcl : g13.IsClique (C : Set (Fin 13))) :
    C ⊆ g13C1 ∨ C ⊆ g13C2 ∨ C ⊆ g13C3 ∨ C ⊆ g13C4 ∨ C ⊆ g13C5 ∨ C ⊆ g13C6 := by
  by_cases h8 : (8 : Fin 13) ∈ C
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (subset_of_isClique_mem_except (E := (∅ : Finset (Fin 13))) hcl h8 (by simp) (by decide)))))
  · by_cases h9 : (9 : Fin 13) ∈ C
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (subset_of_isClique_mem_except (E := (∅ : Finset (Fin 13))) hcl h9 (by simp) (by decide)))))
    · by_cases h11 : (11 : Fin 13) ∈ C
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (subset_of_isClique_mem_except
            (E := (∅ : Finset (Fin 13))) hcl h11 (by simp) (by decide))))))
      · by_cases h12 : (12 : Fin 13) ∈ C
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (subset_of_isClique_mem_except
              (E := (∅ : Finset (Fin 13))) hcl h12 (by simp) (by decide))))))
        · by_cases h10 : (10 : Fin 13) ∈ C
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (subset_of_isClique_mem_except
                (E := ({12} : Finset (Fin 13))) hcl h10 (by simpa) (by decide))))))
          · by_cases h6 : (6 : Fin 13) ∈ C
            · exact Or.inr (Or.inl
                (subset_of_isClique_mem_except
                  (E := (∅ : Finset (Fin 13))) hcl h6 (by simp) (by decide)))
            · by_cases h7 : (7 : Fin 13) ∈ C
              · exact Or.inr (Or.inr (Or.inl
                  (subset_of_isClique_mem_except
                    (E := (∅ : Finset (Fin 13))) hcl h7 (by simp) (by decide))))
              · exact Or.inl fun v hv ↦ by
                  fin_cases v <;> first
                    | decide | exact absurd hv h6 | exact absurd hv h7
                    | exact absurd hv h8 | exact absurd hv h9
                    | exact absurd hv h10 | exact absurd hv h11
                    | exact absurd hv h12

private lemma mem_maximalCliquesFinset_g13_iff (C : Finset (Fin 13)) :
    C ∈ g13.maximalCliquesFinset ↔
      C = g13C1 ∨ C = g13C2 ∨ C = g13C3 ∨ C = g13C4 ∨ C = g13C5 ∨ C = g13C6 := by
  constructor
  · intro hC
    rw [SimpleGraph.mem_maximalCliquesFinset_iff] at hC
    rcases g13_clique_sub_one C hC.1 with h | h | h | h | h | h
    · left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g13.isClique_of_mem_maximalCliquesFinset g13C1_mem) (Finset.coe_subset.mpr h)))
    · right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g13.isClique_of_mem_maximalCliquesFinset g13C2_mem) (Finset.coe_subset.mpr h)))
    · right; right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g13.isClique_of_mem_maximalCliquesFinset g13C3_mem) (Finset.coe_subset.mpr h)))
    · right; right; right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g13.isClique_of_mem_maximalCliquesFinset g13C4_mem) (Finset.coe_subset.mpr h)))
    · right; right; right; right; left; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g13.isClique_of_mem_maximalCliquesFinset g13C5_mem) (Finset.coe_subset.mpr h)))
    · right; right; right; right; right; exact Finset.Subset.antisymm h (Finset.coe_subset.mp
        (hC.2 (g13.isClique_of_mem_maximalCliquesFinset g13C6_mem) (Finset.coe_subset.mpr h)))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact g13C1_mem
    · exact g13C2_mem
    · exact g13C3_mem
    · exact g13C4_mem
    · exact g13C5_mem
    · exact g13C6_mem

private lemma g13_mem_O {D₁ D₂ : Finset (Fin 13)}
    (hD₁ : D₁ ∈ g13.maximalCliquesFinset) (hD₂ : D₂ ∈ g13.maximalCliquesFinset)
    (hne : D₁ ≠ D₂) (hcard : 2 ≤ (D₁ ∩ D₂).card)
    {O : Finset (Fin 13)} (hO : D₁ ∩ D₂ = O) :
    O ∈ nontrivialCliqueIntersections g13 := by
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(mem_cliqueIntersections_iff g13).mpr ⟨{D₁, D₂}, ?_, ?_, ?_⟩, hO ▸ hcard⟩
  · intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> assumption
  · rw [Finset.card_pair hne]
  · rw [cliqueSetOfCliques_def, Finset.inf_insert, Finset.inf_singleton]
    exact hO.symm

private lemma g13_O1_mem : ({0, 1, 2} : Finset (Fin 13)) ∈ nontrivialCliqueIntersections g13 :=
  g13_mem_O g13C1_mem g13C4_mem (by decide) (by decide) (by decide)

private lemma g13_O2_mem : ({0, 1, 2, 3} : Finset (Fin 13)) ∈ nontrivialCliqueIntersections g13 :=
  g13_mem_O g13C1_mem g13C5_mem (by decide) (by decide) (by decide)

private lemma g13_P1_mem :
    ({0, 1, 2, 3, 4} : Finset (Fin 13)) ∈ nontrivialCliqueIntersections g13 :=
  g13_mem_O g13C1_mem g13C2_mem (by decide) (by decide) (by decide)

private lemma g13_P2_mem :
    ({0, 1, 2, 3, 5} : Finset (Fin 13)) ∈ nontrivialCliqueIntersections g13 :=
  g13_mem_O g13C1_mem g13C3_mem (by decide) (by decide) (by decide)

private lemma g13_Q_mem :
    ({0, 1, 2, 3, 10} : Finset (Fin 13)) ∈ nontrivialCliqueIntersections g13 :=
  g13_mem_O g13C5_mem g13C6_mem (by decide) (by decide) (by decide)

private lemma g13_containingCliques_P1 :
    containingCliques g13 {0, 1, 2, 3, 4} = {g13C1, g13C2} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g13_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩

private lemma g13_containingCliques_P2 :
    containingCliques g13 {0, 1, 2, 3, 5} = {g13C1, g13C3} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g13_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩

private lemma g13_containingCliques_Q :
    containingCliques g13 {0, 1, 2, 3, 10} = {g13C5, g13C6} := by
  ext D; rw [mem_containingCliques_iff, mem_maximalCliquesFinset_g13_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩ <;>
      first | simp | (exfalso; revert hsub; decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩

/-- **Erratum counterexample (`O_{k-2}(w) = C₁ ∉ O` at `k = 5`)**:
At `k = 5`, `CFSLevelVertex g13 5` contains a vertex `w` whose `(k - 2)`-th entry
`O_3(w) = charSeqElem g13 5 (by omega) w 2` equals the single maximal clique `g13C1`, which
belongs to `nontrivialCliqueClosureFamily g13` and NOT to
`O = nontrivialCliqueIntersections g13`. -/
theorem exists_cfsLevelVertex_five_not_mem_nontrivialCliqueIntersections :
    ∃ w : CFSLevelVertex g13 5,
      charSeqElem g13 5 (by omega) w 2 = g13C1 ∧
        charSeqElem g13 5 (by omega) w 2 ∉ nontrivialCliqueIntersections g13 := by
  classical
  let s₁ : Fin 2 → Finset (Fin 13) := ![{0, 1, 2}, {0, 1, 2, 3, 4}]
  let s₂ : Fin 2 → Finset (Fin 13) := ![{0, 1, 2}, {0, 1, 2, 3, 5}]
  let s₃ : Fin 2 → Finset (Fin 13) := ![{0, 1, 2}, {0, 1, 2, 3, 10}]
  obtain ⟨y₁, hy₁⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g13 (by omega : 2 ≤ 3) s₁
    (fun i ↦ by fin_cases i <;> [exact g13_O1_mem; exact g13_P1_mem])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [s₁]; decide))
  obtain ⟨y₂, hy₂⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g13 (by omega : 2 ≤ 3) s₂
    (fun i ↦ by fin_cases i <;> [exact g13_O1_mem; exact g13_P2_mem])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [s₂]; decide))
  obtain ⟨y₃, hy₃⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g13 (by omega : 2 ≤ 3) s₃
    (fun i ↦ by fin_cases i <;> [exact g13_O1_mem; exact g13_Q_mem])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [s₃]; decide))
  obtain ⟨z₀₁, hz₀₁⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g13 (by omega : 2 ≤ 2)
    (fun _ ↦ {0, 1, 2}) (fun _ ↦ g13_O1_mem) (fun _ _ h ↦ by omega)
  obtain ⟨z₀₂, hz₀₂⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g13 (by omega : 2 ≤ 2)
    (fun _ ↦ {0, 1, 2, 3}) (fun _ ↦ g13_O2_mem) (fun _ _ h ↦ by omega)
  have hy1_0 : charSeqElem g13 3 (by omega) y₁ 0 = {0, 1, 2} := by
    change charSeq g13 3 (by omega) y₁ ⟨0, by omega⟩ = {0, 1, 2}; rw [hy₁]; rfl
  have hy1_1 : charSeqElem g13 3 (by omega) y₁ 1 = {0, 1, 2, 3, 4} := by
    change charSeq g13 3 (by omega) y₁ ⟨1, by omega⟩ = {0, 1, 2, 3, 4}; rw [hy₁]; rfl
  have hy2_0 : charSeqElem g13 3 (by omega) y₂ 0 = {0, 1, 2} := by
    change charSeq g13 3 (by omega) y₂ ⟨0, by omega⟩ = {0, 1, 2}; rw [hy₂]; rfl
  have hy2_1 : charSeqElem g13 3 (by omega) y₂ 1 = {0, 1, 2, 3, 5} := by
    change charSeq g13 3 (by omega) y₂ ⟨1, by omega⟩ = {0, 1, 2, 3, 5}; rw [hy₂]; rfl
  have hy3_0 : charSeqElem g13 3 (by omega) y₃ 0 = {0, 1, 2} := by
    change charSeq g13 3 (by omega) y₃ ⟨0, by omega⟩ = {0, 1, 2}; rw [hy₃]; rfl
  have hy3_1 : charSeqElem g13 3 (by omega) y₃ 1 = {0, 1, 2, 3, 10} := by
    change charSeq g13 3 (by omega) y₃ ⟨1, by omega⟩ = {0, 1, 2, 3, 10}; rw [hy₃]; rfl
  have hz01_0 : charSeqElem g13 2 (by omega) z₀₁ 0 = {0, 1, 2} := by
    change charSeq g13 2 (by omega) z₀₁ ⟨0, by omega⟩ = {0, 1, 2}; rw [hz₀₁]
  have hz02_0 : charSeqElem g13 2 (by omega) z₀₂ 0 = {0, 1, 2, 3} := by
    change charSeq g13 2 (by omega) z₀₂ ⟨0, by omega⟩ = {0, 1, 2, 3}; rw [hz₀₂]
  have hy12_ne : y₁ ≠ y₂ := fun h ↦ by
    have := congrArg (fun u ↦ charSeqElem g13 3 (by omega) u 1) h
    rw [hy1_1, hy2_1] at this; revert this; decide
  have hy13_ne : y₁ ≠ y₃ := fun h ↦ by
    have := congrArg (fun u ↦ charSeqElem g13 3 (by omega) u 1) h
    rw [hy1_1, hy3_1] at this; revert this; decide
  have hz012_ne : z₀₁ ≠ z₀₂ := fun h ↦ by
    have := congrArg (fun u ↦ charSeqElem g13 2 (by omega) u 0) h
    rw [hz01_0, hz02_0] at this; revert this; decide
  have hclean_y12 : ∀ p : Fin 4, p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ 1) →
      (cleanFactorSeries g13 2).levelNeighbors p (cfsToStage g13 3 2 le_rfl y₁) =
        (cleanFactorSeries g13 2).levelNeighbors p (cfsToStage g13 3 2 le_rfl y₂) := by
    intro p hp
    have hp0 : p = 0 := Fin.ext (by rcases hp with h0 | ⟨h2, hle⟩ <;> omega)
    rw [hp0]; ext u
    rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
    refine and_congr_left fun hpart ↦ ?_
    obtain ⟨v, hv⟩ := (mem_level_cfsToStage_iff g13 2 (by omega)).mp
      ((MultipartiteGraph.mem_level_iff _).mpr hpart)
    rw [← hv, ← mem_cfsLevelNeighbors_succ_iff g13 (m := 2) (j := 0) (by omega) y₁ v,
      ← mem_cfsLevelNeighbors_succ_iff g13 (m := 2) (j := 0) (by omega) y₂ v]
    change (v : Fin 13) ∈ charSeqElem g13 3 (by omega) y₁ 0 ↔
      (v : Fin 13) ∈ charSeqElem g13 3 (by omega) y₂ 0
    rw [hy1_0, hy2_0]
  have hclean_y13 : ∀ p : Fin 4, p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ 1) →
      (cleanFactorSeries g13 2).levelNeighbors p (cfsToStage g13 3 2 le_rfl y₁) =
        (cleanFactorSeries g13 2).levelNeighbors p (cfsToStage g13 3 2 le_rfl y₃) := by
    intro p hp
    have hp0 : p = 0 := Fin.ext (by rcases hp with h0 | ⟨h2, hle⟩ <;> omega)
    rw [hp0]; ext u
    rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
    refine and_congr_left fun hpart ↦ ?_
    obtain ⟨v, hv⟩ := (mem_level_cfsToStage_iff g13 2 (by omega)).mp
      ((MultipartiteGraph.mem_level_iff _).mpr hpart)
    rw [← hv, ← mem_cfsLevelNeighbors_succ_iff g13 (m := 2) (j := 0) (by omega) y₁ v,
      ← mem_cfsLevelNeighbors_succ_iff g13 (m := 2) (j := 0) (by omega) y₃ v]
    change (v : Fin 13) ∈ charSeqElem g13 3 (by omega) y₁ 0 ↔
      (v : Fin 13) ∈ charSeqElem g13 3 (by omega) y₃ 0
    rw [hy1_0, hy3_0]
  obtain ⟨a₁, ha1_y1, ha1_y2, _, ha1_z02, ha1_inf⟩ :
      ∃ a₁ : CFSLevelVertex g13 4,
        y₁ ∈ cfsLevelNeighbors g13 4 3 (by omega) a₁ ∧
        y₂ ∈ cfsLevelNeighbors g13 4 3 (by omega) a₁ ∧
        z₀₁ ∈ cfsLevelNeighbors g13 4 2 (by omega) a₁ ∧
        z₀₂ ∈ cfsLevelNeighbors g13 4 2 (by omega) a₁ ∧
        (∀ u : cleanFactorSeriesVertex g13 2,
          (cleanFactorSeries g13 2).graph.Adj (cfsToStage g13 3 2 le_rfl y₁) u →
          (cleanFactorSeries g13 2).graph.Adj (cfsToStage g13 3 2 le_rfl y₂) u →
          u ∈ a₁.1) :=
    exists_cfsLevelVertex_pair_step g13 0 hy12_ne hz012_ne
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₁ z₀₁,
            hz01_0, hy1_0, hy1_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₂ z₀₁,
            hz01_0, hy2_0, hy2_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₁ z₀₂,
            hz02_0, hy1_0, hy1_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₂ z₀₂,
            hz02_0, hy2_0, hy2_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      hclean_y12
  obtain ⟨a₂, ha2_y1, ha2_y3, _, ha2_z02, _⟩ :
      ∃ a₂ : CFSLevelVertex g13 4,
        y₁ ∈ cfsLevelNeighbors g13 4 3 (by omega) a₂ ∧
        y₃ ∈ cfsLevelNeighbors g13 4 3 (by omega) a₂ ∧
        z₀₁ ∈ cfsLevelNeighbors g13 4 2 (by omega) a₂ ∧
        z₀₂ ∈ cfsLevelNeighbors g13 4 2 (by omega) a₂ ∧
        (∀ u : cleanFactorSeriesVertex g13 2,
          (cleanFactorSeries g13 2).graph.Adj (cfsToStage g13 3 2 le_rfl y₁) u →
          (cleanFactorSeries g13 2).graph.Adj (cfsToStage g13 3 2 le_rfl y₃) u →
          u ∈ a₂.1) :=
    exists_cfsLevelVertex_pair_step g13 0 hy13_ne hz012_ne
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₁ z₀₁,
            hz01_0, hy1_0, hy1_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₃ z₀₁,
            hz01_0, hy3_0, hy3_1]
          exact ⟨Finset.Subset.rfl, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₁ z₀₂,
            hz02_0, hy1_0, hy1_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) y₃ z₀₂,
            hz02_0, hy3_0, hy3_1]
          exact ⟨by decide, by decide, fun r hr ↦ absurd hr (by omega)⟩)
      hclean_y13
  have ha1_0 : charSeqElem g13 4 (by omega) a₁ 0 = {0, 1, 2} := by
    have h0 := cfsLevelNeighbors_eq_of_mem_top_clean g13 0 a₁ ha1_y1 (Or.inl rfl)
    rw [← hy1_0]; ext v
    have h0' : (v : CFSLevelVertex g13 0) ∈ cfsLevelNeighbors g13 4 0 (by omega) a₁ ↔
        (v : CFSLevelVertex g13 0) ∈ cfsLevelNeighbors g13 3 0 (by omega) y₁ := by rw [h0]
    exact h0'
  have ha2_0 : charSeqElem g13 4 (by omega) a₂ 0 = {0, 1, 2} := by
    have h0 := cfsLevelNeighbors_eq_of_mem_top_clean g13 0 a₂ ha2_y1 (Or.inl rfl)
    rw [← hy1_0]; ext v
    have h0' : (v : CFSLevelVertex g13 0) ∈ cfsLevelNeighbors g13 4 0 (by omega) a₂ ↔
        (v : CFSLevelVertex g13 0) ∈ cfsLevelNeighbors g13 3 0 (by omega) y₁ := by rw [h0]
    exact h0'
  have ha1_1 : charSeqElem g13 4 (by omega) a₁ 1 = {0, 1, 2, 3} := by
    apply Finset.Subset.antisymm
    · have h1 := ((cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₁ y₁).mp ha1_y1).1
      have h2 := ((cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₁ y₂).mp ha1_y2).1
      rw [hy1_1] at h1; rw [hy2_1] at h2
      intro v hv
      have hv1 : v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 13)) := h1 hv
      have hv2 : v ∈ ({0, 1, 2, 3, 5} : Finset (Fin 13)) := h2 hv
      fin_cases v <;> revert hv1 hv2 <;> decide
    · rw [charSeqElem_succ_of_lt g13 (m := 0) (by omega) (by omega) a₁]
      have hFsub : (g13.maximalCliquesFinset.filter fun C ↦
          ∀ t ∈ cfsLevelNeighbors g13 4 2 (by omega) a₁,
            C ∈ cfsLevelOneCliques g13 2 (by omega) t) ⊆
          cfsLevelOneCliques g13 2 (by omega) z₀₂ := fun C hC ↦
        (Finset.mem_filter.mp hC).2 z₀₂ ha1_z02
      intro v hv
      rw [mem_cliqueSetOfCliques_iff]; intro C hC
      have hCz : C ∈ containingCliques g13 {0, 1, 2, 3} := by
        have hcl := ((charSeqInvariant g13 2 (by omega)).last_closed z₀₂).2
        simp only [Nat.sub_self, hz02_0] at hcl; rw [hcl]; exact hFsub hC
      exact ((mem_containingCliques_iff g13).mp hCz).2 hv
  have ha2_1 : charSeqElem g13 4 (by omega) a₂ 1 = {0, 1, 2, 3} := by
    apply Finset.Subset.antisymm
    · have h1 := ((cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₂ y₁).mp ha2_y1).1
      have h3 := ((cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₂ y₃).mp ha2_y3).1
      rw [hy1_1] at h1; rw [hy3_1] at h3
      intro v hv
      have hv1 : v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 13)) := h1 hv
      have hv3 : v ∈ ({0, 1, 2, 3, 10} : Finset (Fin 13)) := h3 hv
      fin_cases v <;> revert hv1 hv3 <;> decide
    · rw [charSeqElem_succ_of_lt g13 (m := 0) (by omega) (by omega) a₂]
      have hFsub : (g13.maximalCliquesFinset.filter fun C ↦
          ∀ t ∈ cfsLevelNeighbors g13 4 2 (by omega) a₂,
            C ∈ cfsLevelOneCliques g13 2 (by omega) t) ⊆
          cfsLevelOneCliques g13 2 (by omega) z₀₂ := fun C hC ↦
        (Finset.mem_filter.mp hC).2 z₀₂ ha2_z02
      intro v hv
      rw [mem_cliqueSetOfCliques_iff]; intro C hC
      have hCz : C ∈ containingCliques g13 {0, 1, 2, 3} := by
        have hcl := ((charSeqInvariant g13 2 (by omega)).last_closed z₀₂).2
        simp only [Nat.sub_self, hz02_0] at hcl; rw [hcl]; exact hFsub hC
      exact ((mem_containingCliques_iff g13).mp hCz).2 hv
  have ha1_V1 : cfsLevelOneCliques g13 4 (by omega) a₁ = {g13C1} := by
    ext C
    simp only [Finset.mem_singleton]
    constructor
    · intro hC
      rw [mem_cfsLevelOneCliques_succ_iff g13 1 a₁] at hC
      have h1 := hC.2 y₁ ha1_y1
      have h2 := hC.2 y₂ ha1_y2
      rw [((charSeqInvariant g13 3 (by omega)).last_closed y₁).2.symm, hy1_1,
        g13_containingCliques_P1] at h1
      rw [((charSeqInvariant g13 3 (by omega)).last_closed y₂).2.symm, hy2_1,
        g13_containingCliques_P2] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        first | exact rfl | (exfalso; revert h; decide)
    · rintro rfl
      rw [mem_cfsLevelOneCliques_iff g13 (by omega) a₁]
      refine ⟨g13C1_mem, ?_⟩
      let c₁ : CFSLevelVertex g13 1 := ⟨g13C1, g13C1_mem⟩
      change c₁ ∈ cfsLevelNeighbors g13 (3 + 1) 1 (by omega) a₁
      rw [mem_cfsLevelNeighbors_succ_iff g13 (m := 3) (j := 1) (by omega) a₁ c₁,
        cfsToStage_succ_top, cfsToStage_one_succ, cfsStepInr_adj_cfsStepInl_iff]
      apply ha1_inf
      · rw [← mem_cfsLevelNeighbors_succ_iff g13 (m := 2) (j := 1) (by omega) y₁ c₁]
        have h1 : g13C1 ∈ cfsLevelOneCliques g13 3 (by omega) y₁ := by
          rw [← ((charSeqInvariant g13 3 (by omega)).last_closed y₁).2, hy1_1,
            g13_containingCliques_P1]
          simp
        exact ((mem_cfsLevelOneCliques_iff g13 (by omega) y₁).mp h1).2
      · rw [← mem_cfsLevelNeighbors_succ_iff g13 (m := 2) (j := 1) (by omega) y₂ c₁]
        have h2 : g13C1 ∈ cfsLevelOneCliques g13 3 (by omega) y₂ := by
          rw [← ((charSeqInvariant g13 3 (by omega)).last_closed y₂).2, hy2_1,
            g13_containingCliques_P2]
          simp
        exact ((mem_cfsLevelOneCliques_iff g13 (by omega) y₂).mp h2).2
  have ha1_2 : charSeqElem g13 4 (by omega) a₁ 2 = g13C1 := by
    rw [charSeqElem_last_eq, ha1_V1, cliqueSetOfCliques_singleton]
  have ha2_V1 : cfsLevelOneCliques g13 4 (by omega) a₂ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    have h1 := ((mem_cfsLevelOneCliques_succ_iff g13 1 a₂).mp hC).2 y₁ ha2_y1
    have h3 := ((mem_cfsLevelOneCliques_succ_iff g13 1 a₂).mp hC).2 y₃ ha2_y3
    rw [((charSeqInvariant g13 3 (by omega)).last_closed y₁).2.symm, hy1_1,
      g13_containingCliques_P1] at h1
    rw [((charSeqInvariant g13 3 (by omega)).last_closed y₃).2.symm, hy3_1,
      g13_containingCliques_Q] at h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
    rcases h1 with rfl | rfl <;> rcases h3 with h | h <;> revert h <;> decide
  have ha2_2 : charSeqElem g13 4 (by omega) a₂ 2 = Finset.univ := by
    rw [charSeqElem_last_eq, ha2_V1, cliqueSetOfCliques_empty]
  have ha12_ne : a₁ ≠ a₂ := fun h ↦ by
    have := congrArg (fun u ↦ charSeqElem g13 4 (by omega) u 2) h
    rw [ha1_2, ha2_2] at this; revert this; decide
  have hclean_a12 : ∀ p : Fin 5, p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ 2) →
      (cleanFactorSeries g13 3).levelNeighbors p (cfsToStage g13 4 3 le_rfl a₁) =
        (cleanFactorSeries g13 3).levelNeighbors p (cfsToStage g13 4 3 le_rfl a₂) := by
    intro p hp
    rcases hp with h0 | ⟨h2, hle⟩
    · have hp0 : p = 0 := Fin.ext h0
      rw [hp0]; ext u
      rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
      refine and_congr_left fun hpart ↦ ?_
      obtain ⟨v, hv⟩ := (mem_level_cfsToStage_iff g13 3 (by omega)).mp
        ((MultipartiteGraph.mem_level_iff _).mpr hpart)
      rw [← hv, ← mem_cfsLevelNeighbors_succ_iff g13 (m := 3) (j := 0) (by omega) a₁ v,
        ← mem_cfsLevelNeighbors_succ_iff g13 (m := 3) (j := 0) (by omega) a₂ v]
      change (v : Fin 13) ∈ charSeqElem g13 4 (by omega) a₁ 0 ↔
        (v : Fin 13) ∈ charSeqElem g13 4 (by omega) a₂ 0
      rw [ha1_0, ha2_0]
    · have hp2 : p = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
      rw [hp2]; ext u
      rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
      refine and_congr_left fun hpart ↦ ?_
      obtain ⟨z, hz⟩ := (mem_level_cfsToStage_iff g13 3 (i := 2) (by omega)).mp
        ((MultipartiteGraph.mem_level_iff _).mpr hpart)
      rw [← hz, ← mem_cfsLevelNeighbors_succ_iff g13 (m := 3) (j := 2) (by omega) a₁ z,
        ← mem_cfsLevelNeighbors_succ_iff g13 (m := 3) (j := 2) (by omega) a₂ z,
        cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₁ z,
        cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₂ z]
      simp [ha1_0, ha1_1, ha2_0, ha2_1]
  obtain ⟨w, hw_a1, _, hw_y1, hw_y2, _⟩ :=
    exists_cfsLevelVertex_pair_step g13 1 ha12_ne hy12_ne
      ha1_y1
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₂ y₁]
          simp only [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl,
            ha2_1, ha2_2, hy1_1]
          exact ⟨by decide, Finset.subset_univ _, fun r hr ↦ by
            have hr0 : r = 0 := by omega
            subst hr0; rw [hy1_0, ha2_0]⟩)
      ha1_y2
      (by rw [cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) a₂ y₂]
          simp only [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl,
            ha2_1, ha2_2, hy2_1]
          exact ⟨by decide, Finset.subset_univ _, fun r hr ↦ by
            have hr0 : r = 0 := by omega
            subst hr0; rw [hy2_0, ha2_0]⟩)
      hclean_a12
  have hw_2 : charSeqElem g13 5 (by omega) w 2 = g13C1 := by
    apply Finset.Subset.antisymm
    · have hsub := ((cfsLevelNeighbors_eq_chainFilter g13 (by omega) (by omega) w a₁).mp hw_a1).1
      rw [ha1_2] at hsub
      exact hsub
    · rw [charSeqElem_succ_of_lt g13 (m := 1) (by omega) (by omega) w]
      intro v hv
      rw [mem_cliqueSetOfCliques_iff]
      intro C hC
      have hCy1 := (Finset.mem_filter.mp hC).2 y₁ hw_y1
      have hCy2 := (Finset.mem_filter.mp hC).2 y₂ hw_y2
      rw [← ((charSeqInvariant g13 3 (by omega)).last_closed y₁).2, hy1_1,
        g13_containingCliques_P1] at hCy1
      rw [← ((charSeqInvariant g13 3 (by omega)).last_closed y₂).2, hy2_1,
        g13_containingCliques_P2] at hCy2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCy1 hCy2
      have hCeq : C = g13C1 := by
        rcases hCy1 with rfl | rfl <;> rcases hCy2 with h | h <;>
          first | exact rfl | (exfalso; revert h; decide)
      subst hCeq
      exact hv
  refine ⟨w, hw_2, fun hmem ↦ ?_⟩
  rw [hw_2, mem_nontrivialCliqueIntersections_iff] at hmem
  have h2 := two_le_card_containingCliques_of_mem_cliqueIntersections g13 hmem.1
  rw [containingCliques_of_mem_maximalCliques g13 g13C1_mem, Finset.card_singleton] at h2
  omega

/-- Literal universal negation of `O_{k-2}(x) ∈ O` for `k ≥ 4` under all standing hypotheses
(`[Fintype V] [DecidableEq V] [Nonempty V]`). -/
theorem not_forall_charSeqElem_pred_mem_nontrivialCliqueIntersections :
    ¬∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      {k : ℕ} (hk : 4 ≤ k) (x : CFSLevelVertex G k),
      charSeqElem G k (by omega) x (k - 3) ∈ nontrivialCliqueIntersections G := by
  intro h
  obtain ⟨w, _, hnot⟩ := exists_cfsLevelVertex_five_not_mem_nontrivialCliqueIntersections
  exact hnot (h (Fin 13) g13 (k := 5) (by omega) w)

/-! ### 2. Joint Intended-Domain Non-Vacuity Checks -/

/-- Joint intended-domain non-vacuity check on `g12 : SimpleGraph (Fin 12)`:
all headline hypotheses and conclusions (`cleanFactorSeries_terminates`, `charSeq_strictMono`,
`charSeq_injective`, `charSeq_surjective_of_nontrivialCliqueIntersections`,
`cleanFactorSeries_iterProject_iso`, and `card_cfsTotalVertexCard_le` with `k = 6, c = 6`) are
jointly satisfied on a genuine non-degenerate graph with nonempty level `4`. -/
theorem g12_nonVacuity_check :
    Nonempty (CFSLevelVertex g12 4) ∧
    IsFiniteCleanFactorSeries g12 ∧
    IsEmpty (CFSLevelVertex g12 13) ∧
    (∀ x : CFSLevelVertex g12 4, StrictMono (charSeq g12 4 (by omega) x)) ∧
    Function.Injective (charSeq g12 4 (by omega)) ∧
    Nonempty ((cliqueIncidenceGraph g12).Iso (iterProject 3 (cleanFactorSeries g12 3)).2) ∧
    cfsTotalVertexCard g12 ≤
      4 * min (6 * 2 ^ 6 * Nat.factorial 6) (2 ^ 6 * Nat.factorial 6) * Fintype.card (Fin 12) := by
  obtain ⟨x4, _⟩ := exists_cfsLevelVertex_four_last_eq_univ
  refine ⟨⟨x4⟩, cleanFactorSeries_terminates g12,
    isEmpty_cfsLevelVertex_of_card_le g12 (by decide) (show 13 ≤ 13 from le_rfl),
    charSeq_strictMono g12 (by omega),
    charSeq_injective g12 (by omega),
    cleanFactorSeries_iterProject_iso g12 3, ?_⟩
  refine card_cfsTotalVertexCard_le g12 (k := 6) (c := 6) (fun v ↦ ?_) (fun C hC ↦ ?_)
  · rw [← card_containingCliques_singleton_eq_cliqueDegree]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by
      have hsub : g12.maximalCliquesFinset ⊆ {g12C1, g12C2, g12C3, g12C4, g12C5, g12C6} := by
        intro D hD
        rcases (mem_maximalCliquesFinset_g12_iff D).mp hD with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
      exact (Finset.card_le_card hsub).trans (by decide))
  · rcases (mem_maximalCliquesFinset_g12_iff C).mp hC with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-- Joint separation and non-vacuity check on `wheel4Graph : SimpleGraph (Fin 5)`:
`WFS(wheel4Graph)` is infinite whereas `CFS(wheel4Graph)` terminates and satisfies the linear
size bound (`k = 4, c = 3`). -/
theorem wheel4Graph_nonVacuity_check :
    ¬IsFiniteWeakFactorSeries wheel4Graph ∧
    IsFiniteCleanFactorSeries wheel4Graph ∧
    cfsTotalVertexCard wheel4Graph ≤
      4 * min (4 * 2 ^ 3 * Nat.factorial 3) (2 ^ 4 * Nat.factorial 4) * Fintype.card (Fin 5) := by
  refine ⟨wheel4Graph_infinite_weakFactorSeries, cleanFactorSeries_terminates wheel4Graph, ?_⟩
  refine card_cfsTotalVertexCard_le wheel4Graph (k := 4) (c := 3) (fun v ↦ ?_) (fun C hC ↦ ?_)
  · rw [← card_containingCliques_singleton_eq_cliqueDegree]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by
      have hsub : wheel4Graph.maximalCliquesFinset ⊆
          (Finset.univ : Finset (Fin 4)).image wheel4Clique := by
        intro D hD; obtain ⟨i, rfl⟩ := (mem_maximalCliquesFinset_wheel4Graph_iff D).mp hD
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide)))
  · obtain ⟨i, rfl⟩ := (mem_maximalCliquesFinset_wheel4Graph_iff C).mp hC
    fin_cases i <;> decide

end SectionFourErrata

end Papers.arxiv_2103_04447
