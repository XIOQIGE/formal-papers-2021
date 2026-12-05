module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel S. Joslin, Paul C. Kainen, Shannon
   Overbay, "On dispersability of some products of cycles", arXiv:2108.11839 (v1),
   https://arxiv.org/abs/2108.11839. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingBookEmbedding
public import PaperLib.Combinatorics.SimpleGraph.MatchingBookProduct
public import Papers.arxiv_2108_11839.BaseEmbeddings
public import Papers.arxiv_2108_11839.ExtensibleLayout
public import Papers.arxiv_2108_11839.ExtensibleTheorem
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Corollaries 3.2–3.4, Main Odd-Cycle Product Theorem, and Section 4 Remark

This module formalizes the remaining Section 3 corollaries (`Corollary 3.2`–`3.4`), the abstract
and introduction odd-cycle product characterizations, seed-exhaustiveness notes for Figures 1–2,
and the Section 4 `C_7 □ C_n` conditional remark of Joslin–Kainen–Overbay (*On dispersability of
some products of cycles*, `arXiv:2108.11839v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_11839.lemma1_all_blocks_isExtensibleSeed`,
  `Papers.arxiv_2108_11839.lemma2_other_blocks_isExtensibleSeed`,
  `Papers.arxiv_2108_11839.lemma2_block2_not_isExtensibleSeed`: exact Section 3 seed
  classification for Figures 1 and 2.
- `Papers.arxiv_2108_11839.corollary_3_2`: for all `n ≥ 3`, `C_3 □ C_n` is nearly dispersable.
- `Papers.arxiv_2108_11839.corollary_3_3`: for all `n ≥ 3`, `C_5 □ C_n` is nearly dispersable.
- `Papers.arxiv_2108_11839.isNearlyDispersable_cycleGraph_boxProd_of_min_le_five`,
  `Papers.arxiv_2108_11839.matchingBookThickness_cycleGraph_boxProd_eq_five`,
  `Papers.arxiv_2108_11839.matchingBookThickness_cycleGraph_three_or_five_boxProd`: if `m, n ≥ 3`
  with `m ∈ {3, 5}` (or both odd and `min m n ≤ 5`), then `C_m □ C_n` is nearly dispersable with
  `mbt(C_m □ C_n) = 5`.
- `Papers.arxiv_2108_11839.corollary_3_4_upper_bound`,
  `Papers.arxiv_2108_11839.corollary_3_4_upper_bound_right`,
  `Papers.arxiv_2108_11839.corollary_3_4`,
  `Papers.arxiv_2108_11839.corollary_3_4_right`,
  `Papers.arxiv_2108_11839.corollary_3_4_matchingBookThickness`,
  `Papers.arxiv_2108_11839.corollary_3_4_matchingBookThickness_right`,
  `Papers.arxiv_2108_11839.corollary_3_4_witness`,
  `Papers.arxiv_2108_11839.prose_bipartite_boxProd_bound`,
  `Papers.arxiv_2108_11839.prose_bipartite_dispersable_boxProd`: unconditional upper bound and
  verified bipartite finite-product statements, sharp repaired Corollary 3.4 (including exact
  `mbt = d + 5` evaluations), and a concrete non-vacuity witness on `H = C_4`.
- `Papers.arxiv_2108_11839.remark_cycleGraph_seven_of_isExtensibleMBE`,
  `Papers.arxiv_2108_11839.remark_cycleGraph_seven_matchingBookThickness`: Section 4 conditional
  extension from an extensible drawing of `C_7 □ C_7` to `C_7 □ C_n` (`mbt = 5`) for odd `n ≥ 7`.

## Source correspondence

- `MJMS-mbt-prod-odd-cycles_final.tex`:
  - Abstract (line 62) and Introduction (line 104).
  - Section 3 seed remarks (lines 194–196).
  - Corollaries 3.2, 3.3, and 3.4 (lines 219–235).
  - Section 4 remark on `C_7 □ C_7` (lines 240–241).

## Formalization notes

- As formalized in `Papers/arxiv_2108_11839/Counterexamples.lean`, the literal statement of
  Corollary 3.4 (lines 230–232) and the accompanying product remark (lines 234–235) require `H` to
  be nonempty and regular (not merely bipartite and dispersable); here we prove both the
  unconditional upper bound `mbt ≤ Δ + 1` (requiring only `[Nonempty W]`) and the sharp repaired
  `corollary_3_4` / `corollary_3_4_right` assuming `H.IsRegularOfDegree d`. See
  `## Formalization Notes` in `Papers/arxiv_2108_11839/README.md`.
-/

public section

namespace Papers.arxiv_2108_11839

open SimpleGraph

/-! ### Helper lemmas -/

private lemma isRegularOfDegree_cycleGraph_three_le {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).IsRegularOfDegree 2 := by
  intro v
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma not_isBipartite_cycleGraph_of_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    ¬ (cycleGraph k).IsBipartite := by
  intro hbip
  have hle : (cycleGraph k).chromaticNumber ≤ 2 :=
    chromaticNumber_le_two_iff_isBipartite.mpr hbip
  have h3 : (cycleGraph k).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd k (by omega) ho
  rw [h3] at hle
  exact absurd hle (by decide)

private lemma iso_maxDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') : G.maxDegree = G'.maxDegree := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have : IsEmpty W := ⟨fun w ↦ hV.false (e.symm w)⟩
    rw [maxDegree_of_subsingleton, maxDegree_of_subsingleton]
  | inr hV =>
    have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := G'.exists_maximal_degree_vertex
    have hdeg1 : G.degree v = G'.degree (e v) := by
      simpa only [← card_neighborSet_eq_degree] using Fintype.card_congr (e.mapNeighborSet v)
    have hdeg2 : G'.degree w = G.degree (e.symm w) := by
      simpa only [← card_neighborSet_eq_degree] using
        Fintype.card_congr (e.symm.mapNeighborSet w)
    refine le_antisymm ?_ ?_
    · rw [hv, hdeg1]
      exact G'.degree_le_maxDegree (e v)
    · rw [hw, hdeg2]
      exact G.degree_le_maxDegree (e.symm w)

/-! ### Exact Section 3 seed classification for Figures 1 and 2 -/

/-- All three blocks of Lemma 1 (`C_3 □ C_3`, Figure 1) are extensible seeds. -/
theorem lemma1_all_blocks_isExtensibleSeed (j : Fin 3) :
    IsExtensibleSeed (cycleGraph 3) 2 3 lemma1Coloring j :=
  isExtensibleSeed_iff.mpr (lemma1Coloring_block_seed j)

/-- Blocks `0, 1, 3, 4` of Lemma 2 (`C_5 □ C_5`, Figure 2) are extensible seeds. -/
theorem lemma2_other_blocks_isExtensibleSeed (j : Fin 5) (hj : j ≠ 2) :
    IsExtensibleSeed (cycleGraph 5) 2 5 lemma2Coloring j :=
  isExtensibleSeed_iff.mpr (lemma2Coloring_block_seed j hj)

/-- Block `2` of Lemma 2 (`C_5 □ C_5`, Figure 2, vertices `11,12,13,15,14`) uses four distinct
colors internally and therefore fails seed condition `(a)`. -/
theorem lemma2_block2_not_isExtensibleSeed :
    ¬ IsExtensibleSeed (cycleGraph 5) 2 5 lemma2Coloring 2 := by
  intro hseed
  obtain ⟨c₁, c₂, hcne, hint, _⟩ := isExtensibleSeed_iff.mp hseed
  have h1 : ∀ κ ∈ ({0, 1, 2, 4} : Set (Fin 5)), κ ≠ c₁ ∧ κ ≠ c₂ := fun κ hκ ↦ by
    obtain ⟨i₁, i₂, hadj, rfl⟩ := lemma2Coloring_block2_uses_four_colors κ hκ
    exact hint i₁ i₂ hadj
  have hmem : ∀ κ : Fin 5, κ ≠ 3 → κ ∈ ({0, 1, 2, 4} : Set (Fin 5)) := fun κ hκ ↦ by
    fin_cases κ <;> simp_all
  have hc1 : c₁ = 3 := by
    by_contra hc
    exact (h1 c₁ (hmem c₁ hc)).1 rfl
  have hc2 : c₂ = 3 := by
    by_contra hc
    exact (h1 c₂ (hmem c₂ hc)).2 rfl
  exact hcne (hc1.trans hc2.symm)

/-! ### Corollaries 3.2 and 3.3 and Main Odd-Cycle Product Theorem -/

/-- **Corollary 3.2 (`co:C3`)**: for every `n ≥ 3`, `C_3 □ C_n` is nearly dispersable. -/
theorem corollary_3_2 {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (cycleGraph 3 □ cycleGraph n).Adj] :
    (cycleGraph 3 □ cycleGraph n).IsNearlyDispersable := by
  rcases Nat.even_or_odd n with he | ho
  · exact isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even
      (le_refl 3) ⟨1, rfl⟩ (by omega) he
  · have hreg := isRegularOfDegree_cycleGraph_three_le (le_refl 3)
    have hnb := not_isBipartite_cycleGraph_of_odd (le_refl 3) ⟨1, rfl⟩
    have heven : Even (n - 3) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k - 1, by omega⟩
    obtain ⟨ω', c', hext'⟩ :=
      extends_isExtensibleMBE_iter hreg hnb (le_refl 3) lemma1_isExtensibleMBE hn heven
    exact isNearlyDispersable_of_isExtensibleMBE hreg hnb hn hext'

/-- **Corollary 3.3**: for every `n ≥ 3`, `C_5 □ C_n` is nearly dispersable. -/
theorem corollary_3_3 {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (cycleGraph 5 □ cycleGraph n).Adj] :
    (cycleGraph 5 □ cycleGraph n).IsNearlyDispersable := by
  rcases Nat.even_or_odd n with he | ho
  · exact isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even
      (by omega) ⟨2, rfl⟩ (by omega) he
  · rcases lt_or_ge n 5 with hlt | hn5
    · have hn3 : n = 3 := by
        obtain ⟨k, hk⟩ := ho
        omega
      subst hn3
      classical
      exact ((boxProdComm (cycleGraph 5) (cycleGraph 3)).isNearlyDispersable_iff).mpr
        (corollary_3_2 (by omega))
    · have hreg := isRegularOfDegree_cycleGraph_three_le (by omega : 3 ≤ 5)
      have hnb := not_isBipartite_cycleGraph_of_odd (by omega : 3 ≤ 5) ⟨2, rfl⟩
      have heven : Even (n - 5) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨k - 2, by omega⟩
      obtain ⟨ω', c', hext'⟩ :=
        extends_isExtensibleMBE_iter hreg hnb (by omega : 3 ≤ 5)
          lemma2_isExtensibleMBE hn5 heven
      exact isNearlyDispersable_of_isExtensibleMBE hreg hnb hn hext'

/-- Main Introduction theorem: if `m, n ≥ 3` are odd with `min m n ≤ 5`, then `C_m □ C_n` is
nearly dispersable. -/
theorem isNearlyDispersable_cycleGraph_boxProd_of_min_le_five {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hom : Odd m) (hon : Odd n) (hmin : min m n ≤ 5)
    [DecidableRel (cycleGraph m □ cycleGraph n).Adj] :
    (cycleGraph m □ cycleGraph n).IsNearlyDispersable := by
  have h35 : m = 3 ∨ m = 5 ∨ n = 3 ∨ n = 5 := by
    obtain ⟨k, hk⟩ := hom
    obtain ⟨l, hl⟩ := hon
    omega
  rcases h35 with rfl | rfl | rfl | rfl
  · exact corollary_3_2 hn
  · exact corollary_3_3 hn
  · classical
    exact ((boxProdComm (cycleGraph m) (cycleGraph 3)).isNearlyDispersable_iff).mpr
      (corollary_3_2 hm)
  · classical
    exact ((boxProdComm (cycleGraph m) (cycleGraph 5)).isNearlyDispersable_iff).mpr
      (corollary_3_3 hm)

/-- Main Abstract theorem: if `m, n ≥ 3` are both odd and at least one of `m, n` equals `3` or
`5`, then `mbt(C_m □ C_n) = 5`. -/
theorem matchingBookThickness_cycleGraph_boxProd_eq_five {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hom : Odd m) (hon : Odd n)
    (h35 : m = 3 ∨ m = 5 ∨ n = 3 ∨ n = 5) :
    (cycleGraph m □ cycleGraph n).matchingBookThickness = 5 := by
  classical
  have hmin : min m n ≤ 5 := by rcases h35 with rfl | rfl | rfl | rfl <;> omega
  have hnd := isNearlyDispersable_cycleGraph_boxProd_of_min_le_five hm hn hom hon hmin
  rw [isNearlyDispersable_iff, maxDegree_cycleGraph_boxProd hm hn] at hnd
  exact hnd

/-- Main Abstract/Corollary 3.2–3.3 evaluation: if `m ∈ {3, 5}` and `n ≥ 3`, then
`mbt(C_m □ C_n) = 5`. -/
theorem matchingBookThickness_cycleGraph_three_or_five_boxProd {m n : ℕ}
    (hm : m = 3 ∨ m = 5) (hn : 3 ≤ n) :
    (cycleGraph m □ cycleGraph n).matchingBookThickness = 5 := by
  classical
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl <;> decide
  have hnd : (cycleGraph m □ cycleGraph n).IsNearlyDispersable := by
    rcases hm with rfl | rfl
    · exact corollary_3_2 hn
    · exact corollary_3_3 hn
  rw [isNearlyDispersable_iff, maxDegree_cycleGraph_boxProd hm3 hn] at hnd
  exact hnd

/-! ### Corollary 3.4 (unconditional upper bound, sharp repaired form, and witness) -/

/-- Unconditional upper bound for left-associated **Corollary 3.4**: if `m ∈ {3, 5}`, `n ≥ 3`,
and `H` is nonempty, bipartite, and dispersable, then
`mbt((C_m □ C_n) □ H) ≤ Δ((C_m □ C_n) □ H) + 1`. -/
theorem corollary_3_4_upper_bound {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hbip : H.IsBipartite) (hdisp : H.IsDispersable)
    {m n : ℕ} [DecidableRel ((cycleGraph m □ cycleGraph n) □ H).Adj]
    (hm : m = 3 ∨ m = 5) (hn : 3 ≤ n) :
    ((cycleGraph m □ cycleGraph n) □ H).matchingBookThickness ≤
      ((cycleGraph m □ cycleGraph n) □ H).maxDegree + 1 := by
  have : Nonempty (Fin m × Fin n) := by
    rcases hm with rfl | rfl <;> exact ⟨(⟨0, by decide⟩, ⟨0, by omega⟩)⟩
  have hG : (cycleGraph m □ cycleGraph n).IsNearlyDispersable := by
    rcases hm with rfl | rfl
    · exact corollary_3_2 hn
    · exact corollary_3_3 hn
  exact hG.matchingBookThickness_boxProd_le_of_isBipartite hdisp hbip

/-- Unconditional upper bound for right-associated **Corollary 3.4**:
`mbt(C_m □ (C_n □ H)) ≤ Δ(C_m □ (C_n □ H)) + 1`. -/
theorem corollary_3_4_upper_bound_right {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hbip : H.IsBipartite) (hdisp : H.IsDispersable)
    {m n : ℕ} [DecidableRel (cycleGraph m □ (cycleGraph n □ H)).Adj]
    (hm : m = 3 ∨ m = 5) (hn : 3 ≤ n) :
    (cycleGraph m □ (cycleGraph n □ H)).matchingBookThickness ≤
      (cycleGraph m □ (cycleGraph n □ H)).maxDegree + 1 := by
  let _ : DecidableRel ((cycleGraph m □ cycleGraph n) □ H).Adj := Classical.decRel _
  let e := SimpleGraph.boxProdAssoc (cycleGraph m) (cycleGraph n) H
  rw [← e.matchingBookThickness_eq, ← iso_maxDegree_eq e]
  exact corollary_3_4_upper_bound hbip hdisp hm hn

/-- Sharp repaired **Corollary 3.4** (left-associated): if `m ∈ {3, 5}`, `n ≥ 3`, and `H` is a
nonempty, `d`-regular, bipartite, and dispersable finite graph, then `(C_m □ C_n) □ H` is nearly
dispersable. (Without regularity of `H`, this fails for `H = K_{1,4}` in `Counterexamples.lean`.)
-/
theorem corollary_3_4 {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hbip : H.IsBipartite) (hdisp : H.IsDispersable)
    {m n : ℕ} [DecidableRel ((cycleGraph m □ cycleGraph n) □ H).Adj]
    (hm : m = 3 ∨ m = 5) (hn : 3 ≤ n) :
    ((cycleGraph m □ cycleGraph n) □ H).IsNearlyDispersable := by
  have : Nonempty (Fin m × Fin n) := by
    rcases hm with rfl | rfl <;> exact ⟨(⟨0, by decide⟩, ⟨0, by omega⟩)⟩
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl <;> decide
  have hom : Odd m := by rcases hm with rfl | rfl <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  have hnbG : ¬ (cycleGraph m □ cycleGraph n).IsBipartite :=
    not_isBipartite_cycleGraph_boxProd_left hm3 hom (by omega)
  have hG : (cycleGraph m □ cycleGraph n).IsNearlyDispersable := by
    rcases hm with rfl | rfl
    · exact corollary_3_2 hn
    · exact corollary_3_3 hn
  have hregG : @SimpleGraph.IsRegularOfDegree (Fin m × Fin n) (cycleGraph m □ cycleGraph n)
      (fun _ ↦ Subtype.fintype _) 4 :=
    @isRegularOfDegree_cycleGraph_boxProd m n hm3 hn (fun _ ↦ Subtype.fintype _)
  exact hregG.isNearlyDispersable_boxProd_of_isBipartite hreg hnbG hG hdisp hbip

/-- Sharp repaired **Corollary 3.4** (right-associated): if `m ∈ {3, 5}`, `n ≥ 3`, and `H` is a
nonempty, `d`-regular, bipartite, and dispersable finite graph, then `C_m □ (C_n □ H)` is nearly
dispersable. -/
theorem corollary_3_4_right {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hbip : H.IsBipartite) (hdisp : H.IsDispersable)
    {m n : ℕ} [DecidableRel (cycleGraph m □ (cycleGraph n □ H)).Adj]
    (hm : m = 3 ∨ m = 5) (hn : 3 ≤ n) :
    (cycleGraph m □ (cycleGraph n □ H)).IsNearlyDispersable := by
  let _ : DecidableRel ((cycleGraph m □ cycleGraph n) □ H).Adj := Classical.decRel _
  exact ((SimpleGraph.boxProdAssoc (cycleGraph m) (cycleGraph n) H).isNearlyDispersable_iff).mp
    (corollary_3_4 hreg hbip hdisp hm hn)

/-- Exact matching book thickness evaluation for left-associated **Corollary 3.4**:
`mbt((C_m □ C_n) □ H) = d + 5` whenever `H` is nonempty, `d`-regular, bipartite, and dispersable.
-/
theorem corollary_3_4_matchingBookThickness {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hbip : H.IsBipartite) (hdisp : H.IsDispersable)
    {m n : ℕ} (hm : m = 3 ∨ m = 5) (hn : 3 ≤ n) :
    ((cycleGraph m □ cycleGraph n) □ H).matchingBookThickness = d + 5 := by
  let _ : DecidableRel (cycleGraph m □ cycleGraph n).Adj := Classical.decRel _
  let _ : DecidableRel ((cycleGraph m □ cycleGraph n) □ H).Adj := Classical.decRel _
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl <;> decide
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hnd := corollary_3_4 hreg hbip hdisp hm hn
  rw [isNearlyDispersable_iff, maxDegree_boxProd, maxDegree_cycleGraph_boxProd hm3 hn,
    IsRegularOfDegree.maxDegree_eq H hreg] at hnd
  omega

/-- Exact matching book thickness evaluation for right-associated **Corollary 3.4**:
`mbt(C_m □ (C_n □ H)) = d + 5`. -/
theorem corollary_3_4_matchingBookThickness_right {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hbip : H.IsBipartite) (hdisp : H.IsDispersable)
    {m n : ℕ} (hm : m = 3 ∨ m = 5) (hn : 3 ≤ n) :
    (cycleGraph m □ (cycleGraph n □ H)).matchingBookThickness = d + 5 := by
  rw [← (SimpleGraph.boxProdAssoc (cycleGraph m) (cycleGraph n) H).matchingBookThickness_eq]
  exact corollary_3_4_matchingBookThickness hreg hbip hdisp hm hn

/-- Non-vacuity witness for repaired Corollary 3.4: taking `H = cycleGraph 4` (`2`-regular,
bipartite, and dispersable), both `(C_3 □ C_5) □ C_4` and `C_3 □ (C_5 □ C_4)` are nearly
dispersable. -/
theorem corollary_3_4_witness :
    ((cycleGraph 3 □ cycleGraph 5) □ cycleGraph 4).IsNearlyDispersable ∧
    (cycleGraph 3 □ (cycleGraph 5 □ cycleGraph 4)).IsNearlyDispersable := by
  have hreg4 : (cycleGraph 4).IsRegularOfDegree 2 :=
    isRegularOfDegree_cycleGraph_three_le (by omega)
  have hbip4 : (cycleGraph 4).IsBipartite := isBipartite_cycleGraph_of_even ⟨2, rfl⟩
  exact ⟨corollary_3_4 hreg4 hbip4 isDispersable_cycleGraph_four (Or.inl rfl) (by decide),
    corollary_3_4_right hreg4 hbip4 isDispersable_cycleGraph_four (Or.inl rfl) (by decide)⟩

/-- Verified bipartite Cartesian-product subadditivity (`MJMS-mbt-prod-odd-cycles_final.tex:234`):
if `H` is bipartite, then `mbt(G □ H) ≤ mbt(G) + mbt(H)` for every finite graph `G`. -/
theorem prose_bipartite_boxProd_bound {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hbip : H.IsBipartite) :
    (G □ H).matchingBookThickness ≤ G.matchingBookThickness + H.matchingBookThickness :=
  matchingBookThickness_boxProd_le_of_isBipartite hbip

/-- Verified bipartite dispersable product claim (`MJMS-mbt-prod-odd-cycles_final.tex:234–235`):
the Cartesian product of a dispersable graph `G` and a bipartite dispersable graph `H` is
dispersable. -/
theorem prose_bipartite_dispersable_boxProd {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj]
    (hG : G.IsDispersable) (hH : H.IsDispersable) (hbip : H.IsBipartite) :
    (G □ H).IsDispersable :=
  hG.boxProd_of_isBipartite hH hbip

/-! ### Section 4 remark on `C_7 □ C_7` -/

/-- Section 4 remark (`Remarks`, lines 240–241): if `C_7 □ C_7` admits an extensible `5`-page
matching book embedding, then replicating its seed yields near dispersability of `C_7 □ C_n` for
every odd `n ≥ 7`. -/
theorem remark_cycleGraph_seven_of_isExtensibleMBE
    {ω : Fin 7 × Fin 7 ≃ Fin (Fintype.card (Fin 7 × Fin 7))}
    {c : (cycleGraph 7 □ cycleGraph 7).EdgeLabeling (Fin 5)}
    (hext : IsExtensibleMBE (cycleGraph 7) 2 7 ω c)
    {n : ℕ} (hn : 7 ≤ n) (hn_odd : Odd n)
    [DecidableRel (cycleGraph 7 □ cycleGraph n).Adj] :
    (cycleGraph 7 □ cycleGraph n).IsNearlyDispersable := by
  have hreg := isRegularOfDegree_cycleGraph_three_le (by omega : 3 ≤ 7)
  have hnb := not_isBipartite_cycleGraph_of_odd (by omega : 3 ≤ 7) ⟨3, rfl⟩
  have heven : Even (n - 7) := by
    obtain ⟨k, hk⟩ := hn_odd
    exact ⟨k - 3, by omega⟩
  obtain ⟨ω', c', hext'⟩ :=
    extends_isExtensibleMBE_iter hreg hnb (by omega : 3 ≤ 7) hext hn heven
  exact isNearlyDispersable_of_isExtensibleMBE hreg hnb (by omega : 3 ≤ n) hext'

/-- Conditional Section 4 thickness evaluation: under the hypothesis of
`remark_cycleGraph_seven_of_isExtensibleMBE`, `mbt(C_7 □ C_n) = 5` for every odd `n ≥ 7`. -/
theorem remark_cycleGraph_seven_matchingBookThickness
    {ω : Fin 7 × Fin 7 ≃ Fin (Fintype.card (Fin 7 × Fin 7))}
    {c : (cycleGraph 7 □ cycleGraph 7).EdgeLabeling (Fin 5)}
    (hext : IsExtensibleMBE (cycleGraph 7) 2 7 ω c)
    {n : ℕ} (hn : 7 ≤ n) (hn_odd : Odd n) :
    (cycleGraph 7 □ cycleGraph n).matchingBookThickness = 5 := by
  classical
  have hnd := remark_cycleGraph_seven_of_isExtensibleMBE hext hn hn_odd
  rw [isNearlyDispersable_iff,
    maxDegree_cycleGraph_boxProd (by decide : 3 ≤ 7) (by omega)] at hnd
  exact hnd

end Papers.arxiv_2108_11839
