module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gomathi C S, Mohanapriya N, Vernold Vivin
   J, "On $r$-dynamic coloring on lexicographic product of star graphs", arXiv:2105.08225,
   https://arxiv.org/abs/2105.08225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08225.CompletePath
public import Papers.arxiv_2105_08225.PathStarFamily

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module provides compiling witnesses on canonical `SimpleGraph` carriers for each statement and
proof discrepancy documented in `README.md#formalization-notes`, alongside concrete
intended-domain evaluations across all parameter regimes of `P_l[K_{1,m}]`, `P_l[K_{1,m,m}]`,
`P_l[K_{1,m,m,m}]`, and `K_m[P_n]`.

## Main declarations

- `Papers.arxiv_2105_08225.errata_theorem_2_case_6_l_eq_2`,
  `Papers.arxiv_2105_08225.errata_theorem_3_case_6_l_eq_2`,
  `Papers.arxiv_2105_08225.errata_theorem_4_case_6_l_eq_2`
- `Papers.arxiv_2105_08225.errata_theorem_2_order_formula`,
  `Papers.arxiv_2105_08225.errata_theorem_2_case_6_color_overlap`
- `Papers.arxiv_2105_08225.errata_remark_1_l_eq_2`
- `Papers.arxiv_2105_08225.errata_lemma_5_maxDegree_bound_insufficient`,
  `Papers.arxiv_2105_08225.errata_remark_2_subscript_n_eq_2`
- `Papers.arxiv_2105_08225.sanity_path_star_regimes`,
  `Papers.arxiv_2105_08225.sanity_path_double_triple_star_regimes`,
  `Papers.arxiv_2105_08225.sanity_complete_path_regimes`

## Source correspondence

Corresponds to the source notes recorded in `README.md#formalization-notes` for
`main.tex` (`arXiv:2105.08225`):
- Case 6 condition `l ≤ 2` vs `l ≠ 2` in Theorems 2, 3, and 4 (lines 158, 237, 263, 341, 364):
  `errata_theorem_2_case_6_l_eq_2`, `errata_theorem_3_case_6_l_eq_2`,
  `errata_theorem_4_case_6_l_eq_2`.
- Order formula `(l - 1) * (m - 1)` and overlapping color `m` in `c_6` (lines 167, 242–243):
  `errata_theorem_2_order_formula`, `errata_theorem_2_case_6_color_overlap`.
- Remark 1 at `l = 2, m = 2` (lines 250–252): `errata_remark_1_l_eq_2`.
- Maximum-degree lower bound in Lemma 5 proof (line 386) and Remark 2 subscript `K_n` vs `K_m`
  (line 441): `errata_lemma_5_maxDegree_bound_insufficient`, `errata_remark_2_subscript_n_eq_2`.

## Formalization Notes

Documents all compiled-source discrepancies repaired in `PathStarFamily.lean` and
`CompletePath.lean`; see `README.md#formalization-notes`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2105_08225

/-! ### 1. Compiling Counterexamples for Source Discrepancies -/

section DiscrepancyWitnesses

/-- At `l = 2`, `m = 3`, `r = 4` (satisfying `2 ≤ l ≤ 2`, `3 ≤ m`, `1 ≤ r`, and
`Δ - m + 2 = 4 ≤ r ≤ 5 = Δ`), `P_2[K_{1,3}]` has `χ_4 = 6 ≠ 9 = 3 * 3`, showing that Case 6 of
the star product formula requires `l ≠ 2` rather than `l ≤ 2`. -/
theorem errata_theorem_2_case_6_l_eq_2 :
    let G := (pathGraph 2).lexProd (starGraph (0 : Fin 3))
    G.maxDegree - 3 + 2 ≤ 4 ∧ 4 ≤ G.maxDegree ∧
      G.rDynamicChromaticNumber 4 = 6 ∧ G.rDynamicChromaticNumber 4 ≠ 3 * 3 := by
  intro G
  have h0 : (0 : Fin 3) = ⟨0, by omega⟩ := rfl
  have hΔ : G.maxDegree = 5 := by
    dsimp [G]
    rw [h0, maxDegree_pathGraph_lexProd_starGraph (l := 2) (m := 3) le_rfl (by omega)]
    decide
  have hχ : G.rDynamicChromaticNumber 4 = 6 := by
    dsimp [G]
    rw [h0, paper_theorem_2 (l := 2) (m := 3) (r := 4) le_rfl le_rfl (by omega)]
    decide
  rw [hΔ, hχ]
  decide

/-- At `l = 2`, `m = 3`, `r = 9` (satisfying `2 ≤ l ≤ 2`, `3 ≤ m`, `1 ≤ r`, and
`Δ - m + 2 = 9 ≤ r ≤ 10 = Δ`), `P_2[K_{1,3,3}]` has `χ_9 = 14 ≠ 21 = 3 * (2 * 3 + 1)`. -/
theorem errata_theorem_3_case_6_l_eq_2 :
    let G := (pathGraph 2).lexProd (doubleStarGraph 3)
    G.maxDegree - 3 + 2 ≤ 9 ∧ 9 ≤ G.maxDegree ∧
      G.rDynamicChromaticNumber 9 = 14 ∧
      G.rDynamicChromaticNumber 9 ≠ ((3 * (2 * 3 + 1) : ℕ) : ℕ∞) := by
  intro G
  have hΔ : G.maxDegree = 10 :=
    maxDegree_pathGraph_lexProd_doubleStarGraph (l := 2) (m := 3) le_rfl (by omega)
  have hχ : G.rDynamicChromaticNumber 9 = 14 := by
    dsimp [G]
    rw [paper_theorem_3 (l := 2) (m := 3) (r := 9) le_rfl le_rfl (by omega)]
    decide
  rw [hΔ, hχ]
  decide

/-- At `l = 2`, `m = 3`, `r = 12` (satisfying `2 ≤ l ≤ 2`, `3 ≤ m`, `1 ≤ r`, and
`Δ - m + 2 = 12 ≤ r ≤ 13 = Δ`), `P_2[K_{1,3,3,3}]` has `χ_{12} = 20 ≠ 30 = 3 * (3 * 3 + 1)`. -/
theorem errata_theorem_4_case_6_l_eq_2 :
    let G := (pathGraph 2).lexProd (tripleStarGraph 3)
    G.maxDegree - 3 + 2 ≤ 12 ∧ 12 ≤ G.maxDegree ∧
      G.rDynamicChromaticNumber 12 = 20 ∧
      G.rDynamicChromaticNumber 12 ≠ ((3 * (3 * 3 + 1) : ℕ) : ℕ∞) := by
  intro G
  have hΔ : G.maxDegree = 13 :=
    maxDegree_pathGraph_lexProd_tripleStarGraph (l := 2) (m := 3) le_rfl (by omega)
  have hχ : G.rDynamicChromaticNumber 12 = 20 := by
    dsimp [G]
    rw [paper_theorem_4 (l := 2) (m := 3) (r := 12) le_rfl le_rfl (by omega)]
    decide
  rw [hΔ, hχ]
  decide

/-- For `l = 2` and `m = 3`, the vertex set `Fin 2 × Fin 3` of `P_2[K_{1,3}]` has cardinality
`6 = 2 * 3`, rather than `(2 - 1) * (3 - 1) = 2`. -/
theorem errata_theorem_2_order_formula :
    Fintype.card (Fin 2 × Fin 3) = 6 ∧ Fintype.card (Fin 2 × Fin 3) ≠ (2 - 1) * (3 - 1) := by
  decide

/-- Any vertex map `c` on `P_3[K_{1,3}]` that reuses the same color on fiber `0` and fiber `1`
(`c (0, w₀) = c (1, w₁)`) fails to be a proper coloring of `P_3[K_{1,3}]`. -/
theorem errata_theorem_2_case_6_color_overlap {C : Type*} (c : Fin 3 × Fin 3 → C)
    (w₀ w₁ : Fin 3) (heq : c (0, w₀) = c (1, w₁)) :
    ¬ ((pathGraph 3).lexProd (starGraph (0 : Fin 3))).IsProperColoring c := by
  intro hprop
  have hadj : ((pathGraph 3).lexProd (starGraph (0 : Fin 3))).Adj (0, w₀) (1, w₁) :=
    lexProd_adj.mpr (Or.inl (pathGraph_adj.mpr (Or.inl rfl)))
  exact hprop hadj heq

/-- At `l = 2` and `m = 2`, `P_2[K_{1,2}]` has `maxDegree = 3 ≠ 5`, `χ_4 = 4 ≠ 5`, and
`χ_5 = 4 ≠ 6`, demonstrating that the `Δ = 5`, `χ_4 = 5`, `χ_5 = 6` values require `3 ≤ l`. -/
theorem errata_remark_1_l_eq_2 :
    let G := (pathGraph 2).lexProd (starGraph (0 : Fin 2))
    G.minDegree = 3 ∧ G.maxDegree = 3 ∧ G.maxDegree ≠ 5 ∧
      G.rDynamicChromaticNumber 4 = 4 ∧ G.rDynamicChromaticNumber 4 ≠ 5 ∧
      G.rDynamicChromaticNumber 5 = 4 ∧ G.rDynamicChromaticNumber 5 ≠ 6 := by
  intro G
  obtain ⟨hmin, hmax⟩ := paper_remark_1_degrees (l := 2) le_rfl
  have h4 : G.rDynamicChromaticNumber 4 = 4 :=
    (paper_remark_1 (l := 2) le_rfl).2.1 rfl (r := 4) (by omega)
  have h5 : G.rDynamicChromaticNumber 5 = 4 :=
    (paper_remark_1 (l := 2) le_rfl).2.1 rfl (r := 5) (by omega)
  dsimp [G] at *
  rw [hmin, hmax, h4, h5]
  decide

/-- On `K_3[P_4]` (`m = 3`, `n = 4`) at `r = 10 = Δ(K_3[P_4])`, the generic maximum-degree lower
bound `min r Δ + 1` equals `11`, which is strictly below `χ_{10}(K_3[P_4]) = 12 = 3 * 4`. -/
theorem errata_lemma_5_maxDegree_bound_insufficient :
    let G := (⊤ : SimpleGraph (Fin 3)).lexProd (pathGraph 4)
    G.maxDegree = 10 ∧ min 10 G.maxDegree + 1 = 11 ∧
      G.rDynamicChromaticNumber 10 = 12 ∧
      ((min 10 G.maxDegree + 1 : ℕ) : ℕ∞) < G.rDynamicChromaticNumber 10 := by
  intro G
  have hmax : G.maxDegree = 10 :=
    maxDegree_top_lexProd_pathGraph (m := 3) (n := 4) (by omega) (by omega)
  have hχ : G.rDynamicChromaticNumber 10 = 12 := by
    dsimp [G]
    rw [paper_theorem_5 (m := 3) (n := 4) (by omega) (by omega) 10]
    decide
  rw [hmax, hχ]
  decide

/-- For `m = 3`, `n = 2`, and `r = 1`, `χ_1(K_3[P_2]) = 6` whereas `χ_1(P_2[K_2]) = 4 ≠ 6`,
confirming that the right-hand side of `χ_r(K_m[P_2]) = χ_r(P_2[K_m])` uses `K_m` rather than
`K_n`. -/
theorem errata_remark_2_subscript_n_eq_2 :
    ((⊤ : SimpleGraph (Fin 3)).lexProd (pathGraph 2)).rDynamicChromaticNumber 1 = 6 ∧
    ((pathGraph 2).lexProd (⊤ : SimpleGraph (Fin 2))).rDynamicChromaticNumber 1 = 4 ∧
    ((⊤ : SimpleGraph (Fin 3)).lexProd (pathGraph 2)).rDynamicChromaticNumber 1 ≠
      ((pathGraph 2).lexProd (⊤ : SimpleGraph (Fin 2))).rDynamicChromaticNumber 1 := by
  have h3 := (paper_remark_2 3 1).1
  have h2 := (paper_remark_2 2 1).1.symm.trans (paper_remark_2 2 1).2
  rw [h3, ← h2]
  norm_num

end DiscrepancyWitnesses

/-! ### 2. Concrete Non-Degenerate Intended-Domain Evaluations -/

section NonVacuityChecks

/-- Concrete evaluation of `P_4[K_{1,4}]` (`l = 4`, `m = 4`, `δ = 5`, `Δ = 11`) across all five
`l ≥ 3` regimes: `χ_2 = 4`, `χ_4 = 6`, `χ_5 = 8`, `χ_7 = 10`, and `χ_9 = 12`. -/
theorem sanity_path_star_regimes :
    let G := (pathGraph 4).lexProd (starGraph (0 : Fin 4))
    G.minDegree = 5 ∧ G.maxDegree = 11 ∧
      G.rDynamicChromaticNumber 2 = 4 ∧
      G.rDynamicChromaticNumber 4 = 6 ∧
      G.rDynamicChromaticNumber 5 = 8 ∧
      G.rDynamicChromaticNumber 7 = 10 ∧
      G.rDynamicChromaticNumber 9 = 12 := by
  intro G
  have h0 : (0 : Fin 4) = ⟨0, by omega⟩ := rfl
  have hmin : G.minDegree = 5 := by
    dsimp [G]
    rw [h0, minDegree_pathGraph_lexProd_starGraph (l := 4) (m := 4) (by omega) (by omega)]
  have hmax : G.maxDegree = 11 := by
    dsimp [G]
    rw [h0, maxDegree_pathGraph_lexProd_starGraph (l := 4) (m := 4) (by omega) (by omega)]
    decide
  have eval_r : ∀ r : ℕ, 1 ≤ r →
      G.rDynamicChromaticNumber r =
        ((if r ≤ 3 then 4 else if r ≤ 4 then r + (r - 2) else if 4 = 2 then 8
          else if r = 5 then 8 else if r ≤ 8 then 8 + (r - 5) else 12 : ℕ) : ℕ∞) := by
    intro r hr
    dsimp [G]
    rw [h0]
    exact paper_theorem_2 (l := 4) (m := 4) (r := r) (by omega) (by omega) hr
  rw [hmin, hmax, eval_r 2 (by omega), eval_r 4 (by omega), eval_r 5 (by omega),
    eval_r 7 (by omega), eval_r 9 (by omega)]
  decide

/-- Concrete evaluations on `P_4[K_{1,3,3}]` (`δ = 8`, `Δ = 17`) and `P_4[K_{1,3,3,3}]`
(`δ = 11`, `Δ = 23`), witnessing both trees, degrees, and interior/high `r`-dynamic regimes. -/
theorem sanity_path_double_triple_star_regimes :
    (doubleStarGraph 3).IsTree ∧ (tripleStarGraph 3).IsTree ∧
    ((pathGraph 4).lexProd (doubleStarGraph 3)).rDynamicChromaticNumber 5 = 8 ∧
    ((pathGraph 4).lexProd (doubleStarGraph 3)).rDynamicChromaticNumber 10 = 16 ∧
    ((pathGraph 4).lexProd (doubleStarGraph 3)).rDynamicChromaticNumber 16 = 21 ∧
    ((pathGraph 4).lexProd (tripleStarGraph 3)).rDynamicChromaticNumber 6 = 10 ∧
    ((pathGraph 4).lexProd (tripleStarGraph 3)).rDynamicChromaticNumber 14 = 23 ∧
    ((pathGraph 4).lexProd (tripleStarGraph 3)).rDynamicChromaticNumber 22 = 30 := by
  refine ⟨isTree_doubleStarGraph 3, isTree_tripleStarGraph 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [paper_theorem_3 (by omega) (by omega) (by omega)]; decide
  · rw [paper_theorem_3 (by omega) (by omega) (by omega)]; decide
  · rw [paper_theorem_3 (by omega) (by omega) (by omega)]; decide
  · rw [paper_theorem_4 (by omega) (by omega) (by omega)]; decide
  · rw [paper_theorem_4 (by omega) (by omega) (by omega)]; decide
  · rw [paper_theorem_4 (by omega) (by omega) (by omega)]; decide

/-- Concrete evaluation of `K_4[P_5]` (`m = 4`, `n = 5`, `δ = 16`, `Δ = 17`) across low,
`(m - 1)`-repeating middle (`i = 2` on `r = 8, 9, 10`; `i = 3` on `r = 11, 12, 13`), and
saturated high (`r = 17`) regimes. -/
theorem sanity_complete_path_regimes :
    let G := (⊤ : SimpleGraph (Fin 4)).lexProd (pathGraph 5)
    G.minDegree = 16 ∧ G.maxDegree = 17 ∧
      G.rDynamicChromaticNumber 5 = 8 ∧
      G.rDynamicChromaticNumber 8 = 10 ∧
      G.rDynamicChromaticNumber 10 = 12 ∧
      G.rDynamicChromaticNumber 11 = 14 ∧
      G.rDynamicChromaticNumber 17 = 20 := by
  intro G
  have hmin : G.minDegree = 16 :=
    minDegree_top_lexProd_pathGraph (m := 4) (n := 5) (by omega) (by omega)
  have hmax : G.maxDegree = 17 :=
    maxDegree_top_lexProd_pathGraph (m := 4) (n := 5) (by omega) (by omega)
  have eval_r : ∀ r : ℕ, G.rDynamicChromaticNumber r = _ :=
    paper_theorem_5 (m := 4) (n := 5) (by omega) (by omega)
  rw [hmin, hmax, eval_r 5, eval_r 8, eval_r 10, eval_r 11, eval_r 17]
  decide

end NonVacuityChecks

end Papers.arxiv_2105_08225
