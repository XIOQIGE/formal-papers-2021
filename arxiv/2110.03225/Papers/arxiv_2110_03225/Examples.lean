module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinglensana Phanjoubam, Sainkupar Mn
   Mawiong, "On general Sombor index", arXiv:2110.03225, https://arxiv.org/abs/2110.03225, DOI:
   https://doi.org/10.1142/S1793557123500523. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03225.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit General Sombor Index Formulas and Path-Graph Erratum (`arXiv:2110.03225v1`, Example 3.1)

This module formalizes all four parts of Example 3.1 in Section 3 of Phanjoubam and Mawiong,
*On general Sombor index* (`arXiv:2110.03225v1`, `main.tex` lines 144–151), under standard Lean
axioms:

1. **Complete and edgeless graphs**: exact closed forms for `completeGraph (Fin n)` ($K_n$) in
   terms of `(n : ℝ)` (for `2 ≤ n`, with sharpness witness at `n = 1, α = -1`) and in terms of
   `#(completeGraph (Fin n)).edgeFinset` (for all `n : ℕ`), together with vanishing on the
   edgeless graph `⊥ : SimpleGraph (Fin n)` and `(completeGraph (Fin n))ᶜ` ($\overline{K_n}$).
2. **Cycle graphs**: exact formula $SO_\alpha(C_n) = 2^{3\alpha/2} n$ for `3 ≤ n`, together with
   degenerate `n ≤ 1` and `n = 2` boundary evaluations showing sharpness of `3 ≤ n`.
3. **Two-vertex path and complete graph**: $SO_\alpha(P_2) = SO_\alpha(K_2) = 2^{\alpha/2}$.
4. **Path graphs (`3 ≤ n`), sharp repair, and Case 1 erratum**: the repaired closed form
   $SO_\alpha(P_n) = 2 \cdot 5^{\alpha/2} + (n - 3) \cdot 2^{3\alpha/2}$, together with the
   concrete counterexample `P_4` at `α = 2` (`18 ≠ 14`), general counterexamples for all `4 ≤ n`
   and `α ≠ 1`, and the exact coincidence characterization (`n = 3 ∨ α = 1`).

## Main declarations

- **Complete and edgeless graphs**:
  `Papers.arxiv_2110_03225.generalSomborIndex_completeGraph_edgeFinset`,
  `Papers.arxiv_2110_03225.generalSomborIndex_completeGraph`,
  `Papers.arxiv_2110_03225.generalSomborIndex_completeGraph_of_le_one`,
  `Papers.arxiv_2110_03225.generalSomborIndex_completeGraph_one_neg_one_sharp`,
  `Papers.arxiv_2110_03225.generalSomborIndex_edgeless`,
  `Papers.arxiv_2110_03225.generalSomborIndex_compl_completeGraph`.
- **Cycle graphs**:
  `Papers.arxiv_2110_03225.generalSomborIndex_cycleGraph`,
  `Papers.arxiv_2110_03225.generalSomborIndex_cycleGraph_of_le_one`,
  `Papers.arxiv_2110_03225.generalSomborIndex_cycleGraph_two`,
  `Papers.arxiv_2110_03225.generalSomborIndex_cycleGraph_two_ne_formula`.
- **Path graph $P_2$ and $K_2$**:
  `Papers.arxiv_2110_03225.generalSomborIndex_completeGraph_two`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_two_eq`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_two`.
- **Path graphs $P_n$ (`3 ≤ n`) and erratum counterexamples**:
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_of_le_one`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_three`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_four_two`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_four_erratum_counterexample`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_erratum_counterexample_general`,
  `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_eq_source_iff`.

## Source correspondence

- `main.tex` line 146 (Example 3.1(1)): `generalSomborIndex_completeGraph`,
  `generalSomborIndex_completeGraph_edgeFinset`, `generalSomborIndex_edgeless`,
  `generalSomborIndex_compl_completeGraph`.
- `main.tex` line 147 (Example 3.1(2)): `generalSomborIndex_cycleGraph`.
- `main.tex` line 148 (Example 3.1(3)): `generalSomborIndex_pathGraph_two`,
  `generalSomborIndex_pathGraph_two_eq`, `generalSomborIndex_completeGraph_two`.
- `main.tex` line 149 (Example 3.1(4)): `generalSomborIndex_pathGraph` (sharp repair),
  `generalSomborIndex_pathGraph_four_erratum_counterexample`,
  `generalSomborIndex_pathGraph_erratum_counterexample_general`,
  `generalSomborIndex_pathGraph_eq_source_iff`.

## Formalization Notes

- **Case 1 discrepancy in `main.tex` line 149 (Example 3.1(4))**: The compiled preprint asserts
  $SO_\alpha(P_n) = 2 \cdot 5^{\alpha/2} + 2(n - 3) 2^{\alpha/2}$ for $n \ge 3$. Each of the
  $n - 3$ interior edges of $P_n$ joins two degree-$2$ vertices and therefore contributes
  $(2^2 + 2^2)^{\alpha/2} = 8^{\alpha/2} = 2^{3\alpha/2}$ rather than $2 \cdot 2^{\alpha/2}$.
  The sharp formula is $2 \cdot 5^{\alpha/2} + (n - 3) 2^{3\alpha/2}$, verified in
  `generalSomborIndex_pathGraph`; the asserted formula fails for all $n \ge 4$ and $\alpha \ne 1$
  (for instance $SO_2(P_4) = 18 \ne 14$), coinciding only when $n = 3$ or $\alpha = 1$.
- **Boundary guard for `main.tex` line 146 (Example 3.1(1))**: The vertex-count closed form
  $2^{-1+\alpha/2} n (n - 1)^{\alpha+1}$ requires $n \ge 2$ (at $n = 1, \alpha = -1$,
  $0^0 = 1$ makes the right-hand side positive while $SO_{-1}(K_1) = 0$), whereas the edge-count
  form $2^{\alpha/2} |E(K_n)| (n - 1)^\alpha$ holds for all $n \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2110_03225

open SimpleGraph
open scoped Finset

/-! ### 1. Complete and Edgeless Graphs -/

section CompleteAndEdgeless

/-- Edge-count closed form of the general Sombor index on the complete graph `completeGraph (Fin n)`
for every `n : ℕ` and `α : ℝ`:
$$SO_\alpha(K_n) = 2^{\alpha / 2} |E(K_n)| (n - 1)^\alpha.$$ -/
theorem generalSomborIndex_completeGraph_edgeFinset (n : ℕ) (α : ℝ) :
    generalSomborIndex (completeGraph (Fin n)) α =
      (2 : ℝ) ^ (α / 2) * (#(completeGraph (Fin n)).edgeFinset : ℝ) * ((n : ℝ) - 1) ^ α := by
  rcases le_or_gt n 1 with hn | hn
  · have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
    have hbot : completeGraph (Fin n) = (⊥ : SimpleGraph (Fin n)) := Subsingleton.elim _ _
    have hcard : #(completeGraph (Fin n)).edgeFinset = 0 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
    rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot, hcard]
    simp
  · have hreg : (completeGraph (Fin n)).IsRegularOfDegree (n - 1) := by
      simpa only [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin n))
    have hSO := generalSomborIndex_of_isRegularOfDegree (completeGraph (Fin n)) hreg (by omega) α
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rwa [hsub] at hSO

/-- When `n ≤ 1`, the complete graph `completeGraph (Fin n)` has no edges and its general Sombor
index vanishes for all `α : ℝ`. -/
theorem generalSomborIndex_completeGraph_of_le_one {n : ℕ} (hn : n ≤ 1) (α : ℝ) :
    generalSomborIndex (completeGraph (Fin n)) α = 0 := by
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have hbot : completeGraph (Fin n) = (⊥ : SimpleGraph (Fin n)) := Subsingleton.elim _ _
  rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot]

/-- Vertex-count closed form of the general Sombor index on the complete graph
`completeGraph (Fin n)` for `2 ≤ n` and `α : ℝ`:
$$SO_\alpha(K_n) = 2^{-1 + \alpha / 2} n (n - 1)^{\alpha + 1}.$$ -/
theorem generalSomborIndex_completeGraph {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    generalSomborIndex (completeGraph (Fin n)) α =
      (2 : ℝ) ^ (-1 + α / 2) * (n : ℝ) * ((n : ℝ) - 1) ^ (α + 1) := by
  rw [generalSomborIndex_completeGraph_edgeFinset]
  have hedge : (#(completeGraph (Fin n)).edgeFinset : ℝ) =
      (2 : ℝ) ^ (-1 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
      rw [Nat.choose_two_right, hk]
      omega
    have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      exact hcast
    rw [show (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hedge]
  calc (2 : ℝ) ^ (α / 2) * ((2 : ℝ) ^ (-1 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ) - 1) ^ α
      = ((2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (α / 2)) * (n : ℝ) *
          (((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
    _ = (2 : ℝ) ^ (-1 + α / 2) * (n : ℝ) * ((n : ℝ) - 1) ^ (α + 1) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2), ← Real.rpow_add hn1]

/-- Sharpness witness for the `2 ≤ n` hypothesis in the vertex-count formula on
`completeGraph (Fin n)`: at `n = 1` and `α = -1`, `generalSomborIndex (completeGraph (Fin 1)) (-1)`
equals `0`, whereas the closed-form expression evaluates to a strictly positive real number because
`(1 - 1) ^ (-1 + 1) = 0 ^ 0 = 1`. -/
theorem generalSomborIndex_completeGraph_one_neg_one_sharp :
    generalSomborIndex (completeGraph (Fin 1)) (-1) = 0 ∧
      generalSomborIndex (completeGraph (Fin 1)) (-1) ≠
        (2 : ℝ) ^ (-1 + (-1 : ℝ) / 2) * ((1 : ℕ) : ℝ) *
          (((1 : ℕ) : ℝ) - 1) ^ ((-1 : ℝ) + 1) := by
  have hzero : generalSomborIndex (completeGraph (Fin 1)) (-1) = 0 :=
    generalSomborIndex_completeGraph_of_le_one (by decide : 1 ≤ 1) (-1)
  refine ⟨hzero, ?_⟩
  rw [hzero]
  norm_num
  positivity

/-- The general Sombor index of the edgeless graph `(⊥ : SimpleGraph (Fin n))` vanishes for every
`n : ℕ` and `α : ℝ`. -/
theorem generalSomborIndex_edgeless (n : ℕ) (α : ℝ) :
    generalSomborIndex (⊥ : SimpleGraph (Fin n)) α = 0 :=
  generalSomborIndex_bot α

/-- The general Sombor index of the complement of `completeGraph (Fin n)` vanishes for every
`n : ℕ` and `α : ℝ`. -/
theorem generalSomborIndex_compl_completeGraph (n : ℕ) (α : ℝ) :
    generalSomborIndex (completeGraph (Fin n))ᶜ α = 0 := by
  rw [generalSomborIndex_eq_of_eq (compl_top : (completeGraph (Fin n))ᶜ = ⊥) α,
    generalSomborIndex_bot]

end CompleteAndEdgeless

/-! ### 2. Cycle Graphs -/

section CycleGraphs

private lemma isRegularOfDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- Closed form of the general Sombor index on the cycle graph `cycleGraph n` for `3 ≤ n` and
`α : ℝ`:
$$SO_\alpha(C_n) = 2^{3\alpha / 2} n.$$ -/
theorem generalSomborIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    generalSomborIndex (cycleGraph n) α = (2 : ℝ) ^ (3 * α / 2) * (n : ℝ) := by
  rw [generalSomborIndex_of_isRegularOfDegree (cycleGraph n)
    (isRegularOfDegree_cycleGraph hn) (by omega) α, card_edgeFinset_cycleGraph hn]
  calc (2 : ℝ) ^ (α / 2) * (n : ℝ) * (2 : ℝ) ^ α
      = ((2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ α) * (n : ℝ) := by ring
    _ = (2 : ℝ) ^ (α / 2 + α) * (n : ℝ) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    _ = (2 : ℝ) ^ (3 * α / 2) * (n : ℝ) := by ring_nf

/-- When `n ≤ 1`, `cycleGraph n` is edgeless and its general Sombor index vanishes. -/
theorem generalSomborIndex_cycleGraph_of_le_one {n : ℕ} (hn : n ≤ 1) (α : ℝ) :
    generalSomborIndex (cycleGraph n) α = 0 := by
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have hbot : cycleGraph n = (⊥ : SimpleGraph (Fin n)) := Subsingleton.elim _ _
  rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot]

/-- Boundary evaluation on `cycleGraph 2` (which coincides with `completeGraph (Fin 2)`):
$SO_\alpha(C_2) = 2^{\alpha / 2}$. -/
theorem generalSomborIndex_cycleGraph_two (α : ℝ) :
    generalSomborIndex (cycleGraph 2) α = (2 : ℝ) ^ (α / 2) := by
  rw [generalSomborIndex_eq_of_eq cycleGraph_two_eq_top α,
    generalSomborIndex_completeGraph_edgeFinset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num,
    show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.one_rpow, mul_one, mul_one]

/-- Sharpness witness for the `3 ≤ n` hypothesis on `cycleGraph n`: at `n = 2` and `α = 0`,
`generalSomborIndex (cycleGraph 2) 0 = 1 ≠ 2 = 2 ^ (3 * 0 / 2) * 2`. -/
theorem generalSomborIndex_cycleGraph_two_ne_formula :
    generalSomborIndex (cycleGraph 2) 0 ≠ (2 : ℝ) ^ (3 * (0 : ℝ) / 2) * (2 : ℝ) := by
  rw [generalSomborIndex_cycleGraph_two]
  norm_num

end CycleGraphs

/-! ### 3. Two-Vertex Path and Complete Graph -/

section PathAndCompleteTwo

/-- Explicit value of the general Sombor index on `completeGraph (Fin 2)` for any `α : ℝ`:
$SO_\alpha(K_2) = 2^{\alpha / 2}$. -/
theorem generalSomborIndex_completeGraph_two (α : ℝ) :
    generalSomborIndex (completeGraph (Fin 2)) α = (2 : ℝ) ^ (α / 2) := by
  rw [generalSomborIndex_completeGraph_edgeFinset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num,
    show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.one_rpow, mul_one, mul_one]

/-- Explicit value of the general Sombor index on `pathGraph 2` for any `α : ℝ`:
$SO_\alpha(P_2) = 2^{\alpha / 2}$. -/
theorem generalSomborIndex_pathGraph_two_eq (α : ℝ) :
    generalSomborIndex (pathGraph 2) α = (2 : ℝ) ^ (α / 2) := by
  rw [generalSomborIndex_eq_of_eq pathGraph_two_eq_top α,
    generalSomborIndex_completeGraph_two α]

/-- Coincidence of the general Sombor index on `pathGraph 2` and `completeGraph (Fin 2)` for any
`α : ℝ`: $SO_\alpha(P_2) = SO_\alpha(K_2) = 2^{\alpha / 2}$. -/
theorem generalSomborIndex_pathGraph_two (α : ℝ) :
    generalSomborIndex (pathGraph 2) α = generalSomborIndex (completeGraph (Fin 2)) α ∧
      generalSomborIndex (completeGraph (Fin 2)) α = (2 : ℝ) ^ (α / 2) :=
  ⟨generalSomborIndex_eq_of_eq pathGraph_two_eq_top α, generalSomborIndex_completeGraph_two α⟩

end PathAndCompleteTwo

/-! ### 4. Path Graphs (`3 ≤ n`), Sharp Repair, and Erratum Counterexamples -/

section PathGraphs

private lemma degree_pathGraph_zero {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).degree ⟨0, by omega⟩ = 1 := by
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs with h0 hlast <;> dsimp at * <;> omega

private lemma degree_pathGraph_last {l : ℕ} (hl : 2 ≤ l) :
    (pathGraph l).degree ⟨l - 1, by omega⟩ = 1 := by
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs with h0 hlast <;> dsimp at * <;> omega

private lemma degree_pathGraph_of_interior {l : ℕ} {i : Fin l} (h0 : 0 < i.1)
    (hl : i.1 + 1 < l) : (pathGraph l).degree i = 2 := by
  rw [← leftDegree_add_rightDegree, leftDegree_pathGraph, rightDegree_pathGraph]
  split_ifs <;> omega

private lemma sum_fin_add_two {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (k + 2) → α) :
    ∑ i : Fin (k + 2), f i =
      f ⟨0, by omega⟩ + (∑ j : Fin k, f ⟨j.1 + 1, by omega⟩) + f ⟨k + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

/-- Sharp repaired closed form of the general Sombor index on the path graph `pathGraph n` for
`3 ≤ n` and `α : ℝ`:
$$SO_\alpha(P_n) = 2 \cdot 5^{\alpha / 2} + (n - 3) \cdot 2^{3\alpha / 2}.$$ -/
theorem generalSomborIndex_pathGraph {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    generalSomborIndex (pathGraph n) α =
      2 * (5 : ℝ) ^ (α / 2) + ((n : ℝ) - 3) * (2 : ℝ) ^ (3 * α / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hk2 : 2 ≤ k + 3 := by omega
  rw [generalSomborIndex_eq_sum_edgeFinset, edgeFinset_pathGraph, Finset.sum_map]
  have hsimp : ∑ i : Fin (k + 3 - 1),
      Sym2.lift ⟨fun u v ↦
          (((pathGraph (k + 3)).degree u : ℝ) ^ 2 +
            ((pathGraph (k + 3)).degree v : ℝ) ^ 2) ^ (α / 2),
        fun _ _ ↦ by dsimp only; rw [add_comm]⟩ (pathGraphEdgeEmb (k + 3) i) =
      ∑ i : Fin (k + 2),
        (((pathGraph (k + 3)).degree ⟨i.1, by omega⟩ : ℝ) ^ 2 +
          ((pathGraph (k + 3)).degree ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2) ^ (α / 2) := rfl
  rw [hsimp, sum_fin_add_two, degree_pathGraph_zero hk2,
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨1, by omega⟩)
      (show 0 < 1 by omega) (show 1 + 1 < k + 3 by omega),
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨k + 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega),
    show (⟨k + 1 + 1, by omega⟩ : Fin (k + 3)) = ⟨k + 3 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (i := ⟨j.1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        degree_pathGraph_of_interior (i := ⟨j.1 + 1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5a : ((1 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 5 := by norm_num
  have h5b : ((2 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2 = 5 := by norm_num
  have h8 : (((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2) ^ (α / 2) = (2 : ℝ) ^ (3 * α / 2) := by
    rw [show ((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [h5a, h5b, h8]
  push_cast
  ring

/-- When `n ≤ 1`, `pathGraph n` has no edges and its general Sombor index vanishes. -/
theorem generalSomborIndex_pathGraph_of_le_one {n : ℕ} (hn : n ≤ 1) (α : ℝ) :
    generalSomborIndex (pathGraph n) α = 0 := by
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have hbot : pathGraph n = (⊥ : SimpleGraph (Fin n)) := Subsingleton.elim _ _
  rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot]

/-- Evaluation on `pathGraph 3` (where there are no interior edges):
$SO_\alpha(P_3) = 2 \cdot 5^{\alpha / 2}$. -/
theorem generalSomborIndex_pathGraph_three (α : ℝ) :
    generalSomborIndex (pathGraph 3) α = 2 * (5 : ℝ) ^ (α / 2) := by
  rw [generalSomborIndex_pathGraph (by decide : 3 ≤ 3) α]
  norm_num

/-- Concrete evaluation of the general Sombor index on `pathGraph 4` at `α = 2`:
$SO_2(P_4) = F(P_4) = (1^2 + 2^2) + (2^2 + 2^2) + (2^2 + 1^2) = 18$. -/
theorem generalSomborIndex_pathGraph_four_two :
    generalSomborIndex (pathGraph 4) 2 = 18 := by
  rw [generalSomborIndex_pathGraph (by decide : 3 ≤ 4) 2]
  norm_num

/-- Concrete counterexample on `pathGraph 4` at `α = 2` refuting the unadjusted formula
`2 * 5 ^ (α / 2) + 2 * (n - 3) * 2 ^ (α / 2)` (`18 ≠ 14`). -/
theorem generalSomborIndex_pathGraph_four_erratum_counterexample :
    generalSomborIndex (pathGraph 4) 2 ≠
      2 * (5 : ℝ) ^ ((2 : ℝ) / 2) + 2 * ((4 : ℝ) - 3) * (2 : ℝ) ^ ((2 : ℝ) / 2) := by
  rw [generalSomborIndex_pathGraph_four_two]
  norm_num

/-- Exact characterization of when the unadjusted source formula
`2 * 5 ^ (α / 2) + 2 * (n - 3) * 2 ^ (α / 2)` agrees with `generalSomborIndex (pathGraph n) α`
for `3 ≤ n`: agreement holds if and only if `n = 3` (no interior edges) or `α = 1`
(the ordinary Sombor index, where $8^{1/2} = 2 \cdot 2^{1/2}$). -/
theorem generalSomborIndex_pathGraph_eq_source_iff {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    generalSomborIndex (pathGraph n) α =
      2 * (5 : ℝ) ^ (α / 2) + 2 * ((n : ℝ) - 3) * (2 : ℝ) ^ (α / 2) ↔ n = 3 ∨ α = 1 := by
  rw [generalSomborIndex_pathGraph hn α]
  have h2pow : 2 * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ (1 + α / 2) := by
    rw [Real.rpow_add (by positivity : (0 : ℝ) < 2), Real.rpow_one]
  constructor
  · intro heq
    by_cases hn3 : n = 3
    · exact Or.inl hn3
    · refine Or.inr ?_
      have hn4 : (n : ℝ) - 3 ≠ 0 := by
        have hlt : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
        linarith
      have hmul : ((n : ℝ) - 3) * (2 : ℝ) ^ (3 * α / 2) =
          ((n : ℝ) - 3) * (2 * (2 : ℝ) ^ (α / 2)) := by
        linarith
      have hpow : (2 : ℝ) ^ (3 * α / 2) = (2 : ℝ) ^ (1 + α / 2) :=
        (mul_left_cancel₀ hn4 hmul).trans h2pow
      have hexp : 3 * α / 2 = 1 + α / 2 :=
        (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective hpow
      linarith
  · rintro (rfl | rfl)
    · norm_num
    · rw [show (3 * (1 : ℝ) / 2 : ℝ) = 1 + 1 / 2 by ring, ← h2pow]
      ring

/-- General counterexample family for `4 ≤ n` and `α ≠ 1`: the unadjusted source formula
`2 * 5 ^ (α / 2) + 2 * (n - 3) * 2 ^ (α / 2)` differs from `generalSomborIndex (pathGraph n) α`.
-/
theorem generalSomborIndex_pathGraph_erratum_counterexample_general {n : ℕ} (hn : 4 ≤ n)
    {α : ℝ} (hα : α ≠ 1) :
    generalSomborIndex (pathGraph n) α ≠
      2 * (5 : ℝ) ^ (α / 2) + 2 * ((n : ℝ) - 3) * (2 : ℝ) ^ (α / 2) := by
  intro heq
  rcases (generalSomborIndex_pathGraph_eq_source_iff (by omega) α).mp heq with rfl | rfl
  · omega
  · exact hα rfl

end PathGraphs

end Papers.arxiv_2110_03225
