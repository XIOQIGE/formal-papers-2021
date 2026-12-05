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

public import Papers.arxiv_2105_08225.PathStarGeneral

/-!
# $r$-Dynamic Coloring of $P_l[K_{1,m}]$, $P_l[K_{1,m,m}]$, and $P_l[K_{1,m,m,m}]$

This module instantiates the general $P_l[H]$ $r$-dynamic coloring theorem of
`PathStarGeneral.lean` on the star graph `starGraph (⟨0, _⟩ : Fin m)`, the double star graph
`doubleStarGraph m`, and the triple star graph `tripleStarGraph m`, formalizing Theorems 2, 3,
and 4 and Remark 1 of Section 3 of `arXiv:2105.08225` together with their minimum/maximum degree
formulas and six-branch degree-indexed characterizations.

## Main declarations

- `Papers.arxiv_2105_08225.minDegree_pathGraph_lexProd_starGraph`,
  `Papers.arxiv_2105_08225.maxDegree_pathGraph_lexProd_starGraph`,
  `Papers.arxiv_2105_08225.rDynamicChromaticNumber_pathGraph_lexProd_starGraph`,
  `Papers.arxiv_2105_08225.paper_theorem_2`,
  `Papers.arxiv_2105_08225.paper_theorem_2_by_degree`
- `Papers.arxiv_2105_08225.paper_remark_1_degrees`,
  `Papers.arxiv_2105_08225.paper_remark_1`
- `Papers.arxiv_2105_08225.minDegree_pathGraph_lexProd_doubleStarGraph`,
  `Papers.arxiv_2105_08225.maxDegree_pathGraph_lexProd_doubleStarGraph`,
  `Papers.arxiv_2105_08225.paper_theorem_3`,
  `Papers.arxiv_2105_08225.paper_theorem_3_by_degree`
- `Papers.arxiv_2105_08225.minDegree_pathGraph_lexProd_tripleStarGraph`,
  `Papers.arxiv_2105_08225.maxDegree_pathGraph_lexProd_tripleStarGraph`,
  `Papers.arxiv_2105_08225.paper_theorem_4`,
  `Papers.arxiv_2105_08225.paper_theorem_4_by_degree`

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2105.08225`):
- Theorem 2 and its degree formulas (lines 149–248):
  `minDegree_pathGraph_lexProd_starGraph`, `maxDegree_pathGraph_lexProd_starGraph`,
  `paper_theorem_2`, `paper_theorem_2_by_degree`.
- Remark 1 (lines 250–252): `paper_remark_1_degrees`, `paper_remark_1`.
- Theorem 3 and its degree formulas (lines 254–353):
  `minDegree_pathGraph_lexProd_doubleStarGraph`, `maxDegree_pathGraph_lexProd_doubleStarGraph`,
  `paper_theorem_3`, `paper_theorem_3_by_degree`.
- Theorem 4 and its degree formulas (lines 355–367):
  `minDegree_pathGraph_lexProd_tripleStarGraph`, `maxDegree_pathGraph_lexProd_tripleStarGraph`,
  `paper_theorem_4`, `paper_theorem_4_by_degree`.

## Formalization Notes

- In Case 6 of Theorems 2, 3, and 4 (lines 158, 237, 263, 341, 364), the condition `l ≤ 2` is a
  typographical error for `l ≠ 2` (i.e., `3 ≤ l`); at `l = 2` the product has only `2 * |V(H)|`
  vertices and Case 3 already gives `2 * |V(H)|` on `δ ≤ r ≤ Δ` (counterexamples in
  `ErrataCounterexamples.lean`).
- In Case 2 (`4 ≤ r ≤ δ - 1`) and Case 5 (`δ + 1 ≤ r ≤ Δ - m + 1`), the unbound parameter `i` in
  `r + i` and `2 * |V(H)| + i` equals `i = r - 2` and `i = r - δ`, respectively.
- In Remark 1 (`m = 2`, lines 250–252), `δ = 3` and `χ_r(P_l[K_{1,2}]) = 4` (`1 ≤ r ≤ 3`) hold
  for all `2 ≤ l`, whereas `Δ = 5`, `χ_4 = 5`, and `χ_5 = 6` require `3 ≤ l` (at `l = 2`,
  `P_2[K_{1,2}] ≃g K_4` has `Δ = 3` and `χ_4 = χ_5 = 4`; see `ErrataCounterexamples.lean`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2105_08225

private lemma pathLexProd_six_cases {W : Type*} {H : SimpleGraph W} [Fintype W]
    [DecidableRel H.Adj] (hbip : H.IsBipartite) (hdeg : ∀ w : W, 1 ≤ H.degree w)
    (hleaf : ∃ w₀ : W, H.degree w₀ = 1) {l m r M : ℕ} (hl : 2 ≤ l) (hr : 1 ≤ r)
    (hM3 : 3 ≤ M) (hM : Fintype.card W = M) (hδ : ((pathGraph l).lexProd H).minDegree = M + 1)
    (hΔ_bound : l ≠ 2 →
      2 * M ≤ ((pathGraph l).lexProd H).maxDegree - m + 1 ∧
      ((pathGraph l).lexProd H).maxDegree - m + 1 ≤ 2 * M + 1 ∧
      2 * M + 1 ≤ ((pathGraph l).lexProd H).maxDegree - m + 2) :
    let G := (pathGraph l).lexProd H
    let δ := G.minDegree
    let Δ := G.maxDegree
    (r ≤ 3 → G.rDynamicChromaticNumber r = 4) ∧
    (4 ≤ r → r ≤ δ - 1 → G.rDynamicChromaticNumber r = ((r + (r - 2) : ℕ) : ℕ∞)) ∧
    (δ ≤ r → r ≤ Δ → l = 2 → G.rDynamicChromaticNumber r = ((2 * M : ℕ) : ℕ∞)) ∧
    (r = δ → l ≠ 2 → G.rDynamicChromaticNumber r = ((2 * M : ℕ) : ℕ∞)) ∧
    (δ + 1 ≤ r → r ≤ Δ - m + 1 → l ≠ 2 →
      G.rDynamicChromaticNumber r = ((2 * M + (r - δ) : ℕ) : ℕ∞)) ∧
    (Δ - m + 2 ≤ r → r ≤ Δ → l ≠ 2 → G.rDynamicChromaticNumber r = ((3 * M : ℕ) : ℕ∞)) := by
  intro G δ Δ
  have hmain : G.rDynamicChromaticNumber r = _ :=
    rDynamicChromaticNumber_pathGraph_lexProd hbip hdeg hleaf hl hr
  rw [hM] at hmain
  have hδ' : δ = M + 1 := hδ
  refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 _ hl2 ↦ ?_, fun h1 hl2 ↦ ?_,
    fun h1 h2 hl2 ↦ ?_, fun h1 _ hl2 ↦ ?_⟩
  · simp only [hmain, h1, ↓reduceIte, Nat.cast_ofNat]
  · rw [hδ'] at h2
    rw [hmain]
    congr 1
    split_ifs <;> omega
  · rw [hδ'] at h1
    rw [hmain]
    congr 1
    split_ifs <;> omega
  · rw [hδ'] at h1
    rw [hmain]
    congr 1
    split_ifs <;> omega
  · obtain ⟨hb1, hb2, _⟩ := hΔ_bound hl2
    change Δ - m + 1 ≤ 2 * M + 1 at hb2
    rw [hδ'] at h1 ⊢
    rw [hmain]
    congr 1
    split_ifs <;> omega
  · obtain ⟨_, _, hb3⟩ := hΔ_bound hl2
    change 2 * M + 1 ≤ Δ - m + 2 at hb3
    rw [hmain]
    congr 1
    split_ifs <;> omega

/-! ### 1. Lexicographic Product of Path and Star Graph $P_l[K_{1,m}]$ -/

section PathStar

/-- Minimum degree of `P_l[K_{1,m}]` for `2 ≤ l` and `2 ≤ m`: equals `m + 1`. -/
theorem minDegree_pathGraph_lexProd_starGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) :
    ((pathGraph l).lexProd (starGraph (⟨0, by omega⟩ : Fin m))).minDegree = m + 1 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [minDegree_pathGraph_lexProd _ hl (minDegree_starGraph hm), Fintype.card_fin]

/-- Maximum degree of `P_l[K_{1,m}]` for `2 ≤ l` and `2 ≤ m`: equals `2 * m - 1` when `l = 2`
and `3 * m - 1` when `3 ≤ l`. -/
theorem maxDegree_pathGraph_lexProd_starGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) :
    ((pathGraph l).lexProd (starGraph (⟨0, by omega⟩ : Fin m))).maxDegree =
      if l = 2 then 2 * m - 1 else 3 * m - 1 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [maxDegree_pathGraph_lexProd _ hl, maxDegree_starGraph hm, Fintype.card_fin]
  split_ifs <;> omega

/-- Exact `r`-dynamic chromatic number of `P_l[K_{1,m}]` for all `2 ≤ l`, `2 ≤ m`, and `1 ≤ r`. -/
theorem rDynamicChromaticNumber_pathGraph_lexProd_starGraph {l m r : ℕ}
    (hl : 2 ≤ l) (hm : 2 ≤ m) (hr : 1 ≤ r) :
    ((pathGraph l).lexProd (starGraph (⟨0, by omega⟩ : Fin m))).rDynamicChromaticNumber r =
      ((if r ≤ 3 then 4
        else if r ≤ m then 2 * r - 2
        else if l = 2 then 2 * m
        else if r ≤ 2 * m + 1 then m + r - 1
        else 3 * m : ℕ) : ℕ∞) := by
  have h := rDynamicChromaticNumber_pathGraph_lexProd
    (H := starGraph (⟨0, by omega⟩ : Fin m))
    (IsBipartite.starGraph _) (degree_pos_starGraph hm)
    ⟨⟨1, by omega⟩, degree_starGraph_one hm⟩ hl hr
  rw [Fintype.card_fin] at h
  exact h

/-- Exact piecewise `r`-dynamic chromatic number of `P_l[K_{1,m}]` for `2 ≤ l`, `3 ≤ m`, and
`1 ≤ r`, with `r + (r - 2)` on `4 ≤ r ≤ m`, `2 * m` at `r = m + 1` (or `m + 1 ≤ r` when
`l = 2`), `2 * m + (r - (m + 1))` on `m + 2 ≤ r ≤ 2 * m` (`l ≠ 2`), and `3 * m` for
`2 * m + 1 ≤ r` (`l ≠ 2`). -/
theorem paper_theorem_2 {l m r : ℕ} (hl : 2 ≤ l) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    ((pathGraph l).lexProd (starGraph (⟨0, by omega⟩ : Fin m))).rDynamicChromaticNumber r =
      ((if r ≤ 3 then 4
        else if r ≤ m then r + (r - 2)
        else if l = 2 then 2 * m
        else if r = m + 1 then 2 * m
        else if r ≤ 2 * m then 2 * m + (r - (m + 1))
        else 3 * m : ℕ) : ℕ∞) := by
  rw [rDynamicChromaticNumber_pathGraph_lexProd_starGraph hl (by omega) hr]
  congr 1
  split_ifs <;> omega

/-- Six-branch degree-indexed form of the `r`-dynamic chromatic number of `P_l[K_{1,m}]`
(`2 ≤ l`, `3 ≤ m`, `1 ≤ r`) in terms of `δ = G.minDegree` (`m + 1`) and `Δ = G.maxDegree`
(`2 * m - 1` if `l = 2`, `3 * m - 1` if `l ≠ 2`), with Case 6 stated for `l ≠ 2`. -/
theorem paper_theorem_2_by_degree {l m r : ℕ} (hl : 2 ≤ l) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    let G := (pathGraph l).lexProd (starGraph (⟨0, by omega⟩ : Fin m))
    let δ := G.minDegree
    let Δ := G.maxDegree
    (r ≤ 3 → G.rDynamicChromaticNumber r = 4) ∧
    (4 ≤ r → r ≤ δ - 1 → G.rDynamicChromaticNumber r = ((r + (r - 2) : ℕ) : ℕ∞)) ∧
    (δ ≤ r → r ≤ Δ → l = 2 → G.rDynamicChromaticNumber r = ((2 * m : ℕ) : ℕ∞)) ∧
    (r = δ → l ≠ 2 → G.rDynamicChromaticNumber r = ((2 * m : ℕ) : ℕ∞)) ∧
    (δ + 1 ≤ r → r ≤ Δ - m + 1 → l ≠ 2 →
      G.rDynamicChromaticNumber r = ((2 * m + (r - δ) : ℕ) : ℕ∞)) ∧
    (Δ - m + 2 ≤ r → r ≤ Δ → l ≠ 2 → G.rDynamicChromaticNumber r = ((3 * m : ℕ) : ℕ∞)) :=
  pathLexProd_six_cases (IsBipartite.starGraph _) (degree_pos_starGraph (by omega))
    ⟨⟨1, by omega⟩, degree_starGraph_one (by omega)⟩ hl hr hm (Fintype.card_fin m)
    (minDegree_pathGraph_lexProd_starGraph hl (by omega)) fun hl2 ↦ by
      rw [maxDegree_pathGraph_lexProd_starGraph hl (by omega)]
      simp only [hl2, ↓reduceIte]
      omega

/-- Minimum and maximum degrees of `P_l[K_{1,2}]` (`2 ≤ l`): `minDegree = 3`, while
`maxDegree = 3` for `l = 2` and `maxDegree = 5` for `3 ≤ l`. -/
theorem paper_remark_1_degrees {l : ℕ} (hl : 2 ≤ l) :
    ((pathGraph l).lexProd (starGraph (0 : Fin 2))).minDegree = 3 ∧
    ((pathGraph l).lexProd (starGraph (0 : Fin 2))).maxDegree =
      if l = 2 then 3 else 5 := by
  have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
  rw [h0, minDegree_pathGraph_lexProd_starGraph hl (m := 2) le_rfl,
    maxDegree_pathGraph_lexProd_starGraph hl (m := 2) le_rfl]
  refine ⟨rfl, ?_⟩
  split_ifs <;> rfl

/-- Boundary evaluation of `χ_r(P_l[K_{1,2}])` (`2 ≤ l`, `1 ≤ r`):
- for `1 ≤ r ≤ 3` (and all `2 ≤ l`), `χ_r(P_l[K_{1,2}]) = 4`;
- for `l = 2` and all `1 ≤ r`, `χ_r(P_2[K_{1,2}]) = 4`;
- for `3 ≤ l`, `χ_4(P_l[K_{1,2}]) = 5` and `χ_r(P_l[K_{1,2}]) = 6` for all `5 ≤ r`
  (in particular `r = 5`). -/
theorem paper_remark_1 {l : ℕ} (hl : 2 ≤ l) :
    (∀ {r : ℕ}, 1 ≤ r → r ≤ 3 →
      ((pathGraph l).lexProd (starGraph (0 : Fin 2))).rDynamicChromaticNumber r = 4) ∧
    (l = 2 → ∀ {r : ℕ}, 1 ≤ r →
      ((pathGraph l).lexProd (starGraph (0 : Fin 2))).rDynamicChromaticNumber r = 4) ∧
    (3 ≤ l →
      ((pathGraph l).lexProd (starGraph (0 : Fin 2))).rDynamicChromaticNumber 4 = 5 ∧
      ∀ {r : ℕ}, 5 ≤ r →
        ((pathGraph l).lexProd (starGraph (0 : Fin 2))).rDynamicChromaticNumber r = 6) := by
  have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
  refine ⟨fun {r} hr1 hr3 ↦ ?_, fun hl2 {r} hr1 ↦ ?_, fun hl3 ↦ ⟨?_, fun {r} hr5 ↦ ?_⟩⟩
  · rw [h0, rDynamicChromaticNumber_pathGraph_lexProd_starGraph hl (m := 2) le_rfl hr1]
    simp only [hr3, ↓reduceIte, Nat.cast_ofNat]
  · rw [h0, rDynamicChromaticNumber_pathGraph_lexProd_starGraph hl (m := 2) le_rfl hr1]
    change _ = ((4 : ℕ) : ℕ∞)
    congr 1
    split_ifs <;> omega
  · rw [h0, rDynamicChromaticNumber_pathGraph_lexProd_starGraph hl (m := 2) le_rfl
      (r := 4) (by omega)]
    change _ = ((5 : ℕ) : ℕ∞)
    congr 1
    split_ifs <;> omega
  · rw [h0, rDynamicChromaticNumber_pathGraph_lexProd_starGraph hl (m := 2) le_rfl
      (r := r) (by omega)]
    change _ = ((6 : ℕ) : ℕ∞)
    congr 1
    split_ifs <;> omega

end PathStar

/-! ### 2. Lexicographic Product of Path and Double Star Graph $P_l[K_{1,m,m}]$ -/

section PathDoubleStar

/-- Minimum degree of `P_l[K_{1,m,m}]` for `2 ≤ l` and `1 ≤ m`: equals `2 * m + 2`. -/
theorem minDegree_pathGraph_lexProd_doubleStarGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) :
    ((pathGraph l).lexProd (doubleStarGraph m)).minDegree = 2 * m + 2 := by
  rw [minDegree_pathGraph_lexProd _ hl (minDegree_doubleStarGraph hm), Fintype.card_fin]

/-- Maximum degree of `P_l[K_{1,m,m}]` for `2 ≤ l` and `2 ≤ m`: equals `3 * m + 1` when `l = 2`
and `5 * m + 2` when `3 ≤ l`. -/
theorem maxDegree_pathGraph_lexProd_doubleStarGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) :
    ((pathGraph l).lexProd (doubleStarGraph m)).maxDegree =
      if l = 2 then 3 * m + 1 else 5 * m + 2 := by
  rw [maxDegree_pathGraph_lexProd _ hl, maxDegree_doubleStarGraph hm, Fintype.card_fin]
  split_ifs <;> omega

/-- Exact piecewise `r`-dynamic chromatic number of `P_l[K_{1,m,m}]` for `2 ≤ l`, `3 ≤ m`, and
`1 ≤ r`. -/
theorem paper_theorem_3 {l m r : ℕ} (hl : 2 ≤ l) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    ((pathGraph l).lexProd (doubleStarGraph m)).rDynamicChromaticNumber r =
      ((if r ≤ 3 then 4
        else if r ≤ 2 * m + 1 then r + (r - 2)
        else if l = 2 then 2 * (2 * m + 1)
        else if r = 2 * m + 2 then 2 * (2 * m + 1)
        else if r ≤ 4 * m + 3 then 2 * (2 * m + 1) + (r - (2 * m + 2))
        else 3 * (2 * m + 1) : ℕ) : ℕ∞) := by
  have h := rDynamicChromaticNumber_pathGraph_lexProd
    (H := doubleStarGraph m)
    (isBipartite_doubleStarGraph m) (degree_pos_doubleStarGraph (by omega))
    ⟨⟨m + 1, by omega⟩, degree_doubleStarGraph_leaf (by omega)⟩ hl hr
  rw [Fintype.card_fin] at h
  rw [h]
  congr 1
  split_ifs <;> omega

/-- Six-branch degree-indexed form of the `r`-dynamic chromatic number of `P_l[K_{1,m,m}]`
(`2 ≤ l`, `3 ≤ m`, `1 ≤ r`) in terms of `δ = G.minDegree` (`2 * m + 2`) and `Δ = G.maxDegree`
(`3 * m + 1` if `l = 2`, `5 * m + 2` if `l ≠ 2`), with Case 6 stated for `l ≠ 2`. -/
theorem paper_theorem_3_by_degree {l m r : ℕ} (hl : 2 ≤ l) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    let G := (pathGraph l).lexProd (doubleStarGraph m)
    let δ := G.minDegree
    let Δ := G.maxDegree
    (r ≤ 3 → G.rDynamicChromaticNumber r = 4) ∧
    (4 ≤ r → r ≤ δ - 1 → G.rDynamicChromaticNumber r = ((r + (r - 2) : ℕ) : ℕ∞)) ∧
    (δ ≤ r → r ≤ Δ → l = 2 → G.rDynamicChromaticNumber r = ((2 * (2 * m + 1) : ℕ) : ℕ∞)) ∧
    (r = δ → l ≠ 2 → G.rDynamicChromaticNumber r = ((2 * (2 * m + 1) : ℕ) : ℕ∞)) ∧
    (δ + 1 ≤ r → r ≤ Δ - m + 1 → l ≠ 2 →
      G.rDynamicChromaticNumber r = ((2 * (2 * m + 1) + (r - δ) : ℕ) : ℕ∞)) ∧
    (Δ - m + 2 ≤ r → r ≤ Δ → l ≠ 2 →
      G.rDynamicChromaticNumber r = ((3 * (2 * m + 1) : ℕ) : ℕ∞)) :=
  pathLexProd_six_cases (isBipartite_doubleStarGraph m) (degree_pos_doubleStarGraph (by omega))
    ⟨⟨m + 1, by omega⟩, degree_doubleStarGraph_leaf (by omega)⟩ hl hr (by omega)
    (Fintype.card_fin (2 * m + 1)) (minDegree_pathGraph_lexProd_doubleStarGraph hl (by omega))
    fun hl2 ↦ by
      rw [maxDegree_pathGraph_lexProd_doubleStarGraph hl (by omega)]
      simp only [hl2, ↓reduceIte]
      omega

end PathDoubleStar

/-! ### 3. Lexicographic Product of Path and Triple Star Graph $P_l[K_{1,m,m,m}]$ -/

section PathTripleStar

/-- Minimum degree of `P_l[K_{1,m,m,m}]` for `2 ≤ l` and `1 ≤ m`: equals `3 * m + 2`. -/
theorem minDegree_pathGraph_lexProd_tripleStarGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) :
    ((pathGraph l).lexProd (tripleStarGraph m)).minDegree = 3 * m + 2 := by
  rw [minDegree_pathGraph_lexProd _ hl (minDegree_tripleStarGraph hm), Fintype.card_fin]

/-- Maximum degree of `P_l[K_{1,m,m,m}]` for `2 ≤ l` and `2 ≤ m`: equals `4 * m + 1` when `l = 2`
and `7 * m + 2` when `3 ≤ l`. -/
theorem maxDegree_pathGraph_lexProd_tripleStarGraph {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) :
    ((pathGraph l).lexProd (tripleStarGraph m)).maxDegree =
      if l = 2 then 4 * m + 1 else 7 * m + 2 := by
  rw [maxDegree_pathGraph_lexProd _ hl, maxDegree_tripleStarGraph hm, Fintype.card_fin]
  split_ifs <;> omega

/-- Exact piecewise `r`-dynamic chromatic number of `P_l[K_{1,m,m,m}]` for `2 ≤ l`, `3 ≤ m`, and
`1 ≤ r`. -/
theorem paper_theorem_4 {l m r : ℕ} (hl : 2 ≤ l) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    ((pathGraph l).lexProd (tripleStarGraph m)).rDynamicChromaticNumber r =
      ((if r ≤ 3 then 4
        else if r ≤ 3 * m + 1 then r + (r - 2)
        else if l = 2 then 2 * (3 * m + 1)
        else if r = 3 * m + 2 then 2 * (3 * m + 1)
        else if r ≤ 6 * m + 3 then 2 * (3 * m + 1) + (r - (3 * m + 2))
        else 3 * (3 * m + 1) : ℕ) : ℕ∞) := by
  have h := rDynamicChromaticNumber_pathGraph_lexProd
    (H := tripleStarGraph m)
    (isBipartite_tripleStarGraph m) (degree_pos_tripleStarGraph (by omega))
    ⟨⟨2 * m + 1, by omega⟩, degree_tripleStarGraph_leaf (by omega)⟩ hl hr
  rw [Fintype.card_fin] at h
  rw [h]
  congr 1
  split_ifs <;> omega

/-- Six-branch degree-indexed form of the `r`-dynamic chromatic number of `P_l[K_{1,m,m,m}]`
(`2 ≤ l`, `3 ≤ m`, `1 ≤ r`) in terms of `δ = G.minDegree` (`3 * m + 2`) and `Δ = G.maxDegree`
(`4 * m + 1` if `l = 2`, `7 * m + 2` if `l ≠ 2`), with Case 6 stated for `l ≠ 2`. -/
theorem paper_theorem_4_by_degree {l m r : ℕ} (hl : 2 ≤ l) (hm : 3 ≤ m) (hr : 1 ≤ r) :
    let G := (pathGraph l).lexProd (tripleStarGraph m)
    let δ := G.minDegree
    let Δ := G.maxDegree
    (r ≤ 3 → G.rDynamicChromaticNumber r = 4) ∧
    (4 ≤ r → r ≤ δ - 1 → G.rDynamicChromaticNumber r = ((r + (r - 2) : ℕ) : ℕ∞)) ∧
    (δ ≤ r → r ≤ Δ → l = 2 → G.rDynamicChromaticNumber r = ((2 * (3 * m + 1) : ℕ) : ℕ∞)) ∧
    (r = δ → l ≠ 2 → G.rDynamicChromaticNumber r = ((2 * (3 * m + 1) : ℕ) : ℕ∞)) ∧
    (δ + 1 ≤ r → r ≤ Δ - m + 1 → l ≠ 2 →
      G.rDynamicChromaticNumber r = ((2 * (3 * m + 1) + (r - δ) : ℕ) : ℕ∞)) ∧
    (Δ - m + 2 ≤ r → r ≤ Δ → l ≠ 2 →
      G.rDynamicChromaticNumber r = ((3 * (3 * m + 1) : ℕ) : ℕ∞)) :=
  pathLexProd_six_cases (isBipartite_tripleStarGraph m) (degree_pos_tripleStarGraph (by omega))
    ⟨⟨2 * m + 1, by omega⟩, degree_tripleStarGraph_leaf (by omega)⟩ hl hr (by omega)
    (Fintype.card_fin (3 * m + 1)) (minDegree_pathGraph_lexProd_tripleStarGraph hl (by omega))
    fun hl2 ↦ by
      rw [maxDegree_pathGraph_lexProd_tripleStarGraph hl (by omega)]
      simp only [hl2, ↓reduceIte]
      omega

end PathTripleStar

end Papers.arxiv_2105_08225
