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

public import Papers.arxiv_2105_08225.Preliminaries

import Mathlib.Data.Nat.ModEq

/-!
# General $r$-Dynamic Coloring Theorem for $P_l[H]$

This module proves the unified exact formula for the $r$-dynamic chromatic number
`((pathGraph l).lexProd H).rDynamicChromaticNumber r` (`2 ≤ l`, `1 ≤ r`) whenever
`H : SimpleGraph W` is finite, bipartite, has minimum degree at least `1`, and possesses at
least one vertex of degree `1` (covering `starGraph`, `doubleStarGraph`, and `tripleStarGraph`
simultaneously).

## Main declarations

- `Papers.arxiv_2105_08225.minDegree_pathGraph_lexProd`,
  `Papers.arxiv_2105_08225.maxDegree_pathGraph_lexProd`
- `Papers.arxiv_2105_08225.rDynamicChromaticNumber_pathGraph_lexProd`

## Source correspondence

Captures the common proof structure across Theorems 2, 3, and 4 and Remark 1 of
`main.tex` (`arXiv:2105.08225`).

## Formalization Notes

None (individual paper theorem statements and errata are instantiated in `PathStarFamily.lean` and
`ErrataCounterexamples.lean`).
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2105_08225

section Degrees

variable {W : Type*}

/-- Minimum degree of `(pathGraph l).lexProd H` when `2 ≤ l`, `H` is finite nonempty, and
`H.minDegree = 1`: equals `Fintype.card W + 1`. -/
theorem minDegree_pathGraph_lexProd (H : SimpleGraph W) [Fintype W] [Nonempty W]
    [DecidableRel H.Adj] {l : ℕ} (hl : 2 ≤ l) (hmin : H.minDegree = 1) :
    ((pathGraph l).lexProd H).minDegree = Fintype.card W + 1 := by
  have _ : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
  rw [minDegree_lexProd, minDegree_pathGraph hl, hmin, mul_one]

/-- Maximum degree of `(pathGraph l).lexProd H` when `2 ≤ l` and `H` is finite nonempty:
equals `Fintype.card W + H.maxDegree` for `l = 2`, and `2 * Fintype.card W + H.maxDegree` for
`3 ≤ l`. -/
theorem maxDegree_pathGraph_lexProd (H : SimpleGraph W) [Fintype W] [Nonempty W]
    [DecidableRel H.Adj] {l : ℕ} (hl : 2 ≤ l) :
    ((pathGraph l).lexProd H).maxDegree =
      if l = 2 then Fintype.card W + H.maxDegree else 2 * Fintype.card W + H.maxDegree := by
  have _ : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
  rw [maxDegree_lexProd]
  split_ifs with hl2
  · subst hl2
    rw [maxDegree_pathGraph_two, mul_one]
  · rw [maxDegree_pathGraph_of_three_le (by omega), mul_comm 2 (Fintype.card W)]

end Degrees

section GeneralPathLexProd

variable {W : Type*}

private lemma nonempty_and_ne_bot_of_degree_one {H : SimpleGraph W} [Fintype W]
    [DecidableRel H.Adj] (hleaf : ∃ w₀ : W, H.degree w₀ = 1) :
    Nonempty W ∧ H ≠ ⊥ ∧ 2 ≤ Fintype.card W := by
  obtain ⟨w₀, hw₀⟩ := hleaf
  have hne : (H.neighborFinset w₀).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree, hw₀]
    omega
  obtain ⟨w₁, hw₁⟩ := hne
  rw [mem_neighborFinset] at hw₁
  have hcard : 2 ≤ Fintype.card W := by
    have hlt := H.degree_lt_card_verts w₀
    omega
  exact ⟨⟨w₀⟩, ne_bot_iff_exists_adj.mpr ⟨w₀, w₁, hw₁⟩, hcard⟩

/-- Lower bound `4 ≤ χ_r(P_l[H])` via Geller–Stahl (`Lemma 2`) and monotonicity (`Lemma 1`). -/
private lemma four_le_rDynamicChromaticNumber_pathGraph_lexProd {H : SimpleGraph W}
    [Fintype W] [DecidableRel H.Adj] (hbip : H.IsBipartite) (hleaf : ∃ w₀ : W, H.degree w₀ = 1)
    {l : ℕ} (hl : 2 ≤ l) (r : ℕ) :
    (4 : ℕ∞) ≤ ((pathGraph l).lexProd H).rDynamicChromaticNumber r := by
  obtain ⟨hW, hHne, _⟩ := nonempty_and_ne_bot_of_degree_one hleaf
  have hP : (pathGraph l).chromaticNumber = 2 :=
    chromaticNumber_eq_two_iff.mpr ⟨IsBipartite.pathGraph l, pathGraph_ne_bot hl⟩
  have hH : H.chromaticNumber = 2 := chromaticNumber_eq_two_iff.mpr ⟨hbip, hHne⟩
  have hgs := chromaticNumber_add_two_mul_le_lexProd_add_two (G := pathGraph l) (H := H)
    (pathGraph_ne_bot hl)
  rw [hP, hH] at hgs
  have h4le : (4 : ℕ∞) ≤ ((pathGraph l).lexProd H).chromaticNumber := by
    by_contra! hlt
    have hne_top : ((pathGraph l).lexProd H).chromaticNumber ≠ ⊤ := (hlt.trans_le le_top).ne
    rw [← ENat.natCast_toNat hne_top] at hgs hlt
    have hlt_nat : ((pathGraph l).lexProd H).chromaticNumber.toNat < 4 := Nat.cast_lt.mp hlt
    have hle_nat : 6 ≤ ((pathGraph l).lexProd H).chromaticNumber.toNat + 2 := by
      exact_mod_cast hgs
    omega
  exact h4le.trans (chromaticNumber_le_rDynamicChromaticNumber _ r)

/-- Any finite bipartite graph `H` with at least one edge admits a surjective proper coloring
onto `Fin t` whenever `2 ≤ t ≤ |V(H)|`. -/
private lemma exists_surjective_properColoring_of_isBipartite {H : SimpleGraph W} [Fintype W]
    (hbip : H.IsBipartite) (hHne : H ≠ ⊥) {t : ℕ} (ht2 : 2 ≤ t) (htW : t ≤ Fintype.card W) :
    ∃ φ : W → Fin t, H.IsProperColoring φ ∧ Function.Surjective φ := by
  classical
  obtain ⟨col⟩ := hbip
  obtain ⟨u₀, v₀, huv₀⟩ := ne_bot_iff_exists_adj.mp hHne
  let S₀ : Finset W := Finset.univ.filter fun w ↦ col w = 0
  let S₁ : Finset W := Finset.univ.filter fun w ↦ col w = 1
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  have hpart : S₀.card + S₁.card = Fintype.card W := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro w h0 h1
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hunion : S₀ ∪ S₁ = Finset.univ := by
      ext w
      simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hfin2 (col w)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hS₀_pos : 1 ≤ S₀.card := by
    have hcol : col u₀ ≠ col v₀ := col.valid huv₀
    have hmem : u₀ ∈ S₀ ∨ v₀ ∈ S₀ := by
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hfin2 (col u₀) with h1 | h1 <;> rcases hfin2 (col v₀) with h2 | h2
      · exact absurd (h1.trans h2.symm) hcol
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd (h1.trans h2.symm) hcol
    rcases hmem with h | h <;> exact Finset.card_pos.mpr ⟨_, h⟩
  have hS₁_pos : 1 ≤ S₁.card := by
    have hcol : col u₀ ≠ col v₀ := col.valid huv₀
    have hmem : u₀ ∈ S₁ ∨ v₀ ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hfin2 (col u₀) with h1 | h1 <;> rcases hfin2 (col v₀) with h2 | h2
      · exact absurd (h1.trans h2.symm) hcol
      · exact Or.inr h2
      · exact Or.inl h1
      · exact absurd (h1.trans h2.symm) hcol
    rcases hmem with h | h <;> exact Finset.card_pos.mpr ⟨_, h⟩
  let t₀ : ℕ := min S₀.card (t - 1)
  let t₁ : ℕ := t - t₀
  have ht₀_pos : 1 ≤ t₀ := le_min hS₀_pos (by omega)
  have ht₀_le : t₀ ≤ S₀.card := min_le_left _ _
  have ht₁_pos : 1 ≤ t₁ := by dsimp [t₁, t₀]; omega
  have ht₁_le : t₁ ≤ S₁.card := by dsimp [t₁, t₀]; omega
  have ht_sum : t₀ + t₁ = t := by dsimp [t₁, t₀]; omega
  let e₀ := (Fintype.equivFin S₀).trans (finCongr (Fintype.card_coe S₀))
  let e₁ := (Fintype.equivFin S₁).trans (finCongr (Fintype.card_coe S₁))
  let φ : W → Fin t := fun w ↦
    if hw : col w = 0 then
      ⟨min (e₀ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩).val (t₀ - 1), by omega⟩
    else
      ⟨t₀ + min (e₁ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        (hfin2 (col w)).resolve_left hw⟩⟩).val (t₁ - 1), by omega⟩
  refine ⟨φ, fun w₁ w₂ hadj heq ↦ ?_, fun a ↦ ?_⟩
  · have hcol : col w₁ ≠ col w₂ := col.valid hadj
    by_cases h1 : col w₁ = 0 <;> by_cases h2 : col w₂ = 0
    · exact absurd (h1.trans h2.symm) hcol
    · dsimp only [φ] at heq
      rw [dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_right_of_eq_false (eq_false h2), Fin.ext_iff] at heq
      dsimp only at heq
      have hle : min (e₀ ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, h1⟩⟩).val (t₀ - 1) ≤
          t₀ - 1 := min_le_right _ _
      omega
    · dsimp only [φ] at heq
      rw [dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_left_of_eq_true (eq_true h2), Fin.ext_iff] at heq
      dsimp only at heq
      have hle : min (e₀ ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, h2⟩⟩).val (t₀ - 1) ≤
          t₀ - 1 := min_le_right _ _
      omega
    · have h1' : col w₁ = 1 := (hfin2 (col w₁)).resolve_left h1
      have h2' : col w₂ = 1 := (hfin2 (col w₂)).resolve_left h2
      exact absurd (h1'.trans h2'.symm) hcol
  · by_cases ha : a.val < t₀
    · let s := e₀.symm ⟨a.val, by omega⟩
      refine ⟨s.1, ?_⟩
      have hs0 : col s.1 = 0 := (Finset.mem_filter.mp s.2).2
      have hmin : (e₀ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ s.1, hs0⟩⟩).val = a.val := by
        have hsub : (⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ s.1, hs0⟩⟩ : S₀) = s := rfl
        rw [hsub, Equiv.apply_symm_apply]
      ext
      simp only [φ, hs0, ↓reduceDIte, hmin]
      omega
    · let s := e₁.symm ⟨a.val - t₀, by omega⟩
      refine ⟨s.1, ?_⟩
      have hs1 : col s.1 = 1 := (Finset.mem_filter.mp s.2).2
      have hs0 : col s.1 ≠ 0 := by rw [hs1]; decide
      have hmin : (e₁ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ s.1,
          (hfin2 (col s.1)).resolve_left hs0⟩⟩).val = a.val - t₀ := by
        have hsub : (⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ s.1,
            (hfin2 (col s.1)).resolve_left hs0⟩⟩ : S₁) = s := rfl
        rw [hsub, Equiv.apply_symm_apply]
      ext
      simp only [φ, hs0, ↓reduceDIte, hmin]
      omega

/-- Alternating-fiber `2 * (r - 1)`-coloring upper bound for `3 ≤ r ≤ |W| + 1`. -/
private lemma rDynamicChromaticNumber_pathGraph_lexProd_le_two_mul_sub_two {H : SimpleGraph W}
    [Fintype W] [DecidableRel H.Adj] (hbip : H.IsBipartite) (hdeg : ∀ w : W, 1 ≤ H.degree w)
    (hleaf : ∃ w₀ : W, H.degree w₀ = 1) {l r : ℕ} (hl : 2 ≤ l) (hr3 : 3 ≤ r)
    (hrM : r ≤ Fintype.card W + 1) :
    ((pathGraph l).lexProd H).rDynamicChromaticNumber r ≤ ((2 * r - 2 : ℕ) : ℕ∞) := by
  obtain ⟨_, hHne, _⟩ := nonempty_and_ne_bot_of_degree_one hleaf
  let t := r - 1
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  have htW : t ≤ Fintype.card W := by dsimp [t]; omega
  obtain ⟨φ, hφ_prop, hφ_surj⟩ :=
    exists_surjective_properColoring_of_isBipartite hbip hHne ht2 htW
  have heq_colors : 2 * t = 2 * r - 2 := by dsimp [t]; omega
  rw [← heq_colors, rDynamicChromaticNumber_le_iff, rDynamicColorable_iff]
  let c : Fin l × W → Fin (2 * t) := fun p ↦
    if p.1.val % 2 = 0 then ⟨(φ p.2).val, by omega⟩ else ⟨t + (φ p.2).val, by omega⟩
  have hc_prop : ((pathGraph l).lexProd H).IsProperColoring c := by
    intro p₁ p₂ hadj heq
    rcases lexProd_adj.mp hadj with hP | ⟨hfst, hH⟩
    · rw [pathGraph_adj] at hP
      have hmod : p₁.1.val % 2 ≠ p₂.1.val % 2 := by omega
      dsimp only [c] at heq
      split_ifs at heq with h1 h2 <;> simp only [Fin.ext_iff] at heq <;> omega
    · dsimp only [c] at heq
      rw [hfst] at heq
      have hne : φ p₁.2 ≠ φ p₂.2 := hφ_prop hH
      split_ifs at heq <;> simp only [Fin.ext_iff] at heq
      · exact hne (Fin.ext heq)
      · exact hne (Fin.ext (by omega))
  refine ⟨c, isRDynamicColoring_iff.mpr ⟨hc_prop, fun ⟨j, w⟩ ↦ ?_⟩⟩
  rw [isRDynamicAt_lexProd_iff hc_prop j w]
  have hjdeg : 1 ≤ (pathGraph l).degree j := degree_pos_pathGraph hl j
  have hjnb : ((pathGraph l).neighborFinset j).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    omega
  obtain ⟨j', hj'⟩ := hjnb
  have hjadj : (pathGraph l).Adj j j' := (mem_neighborFinset _ _ _).mp hj'
  have hmod_ne : j.val % 2 ≠ j'.val % 2 := by
    rw [pathGraph_adj] at hjadj
    omega
  let g : Fin t → Fin (2 * t) := fun a ↦
    if j'.val % 2 = 0 then ⟨a.val, by omega⟩ else ⟨t + a.val, by omega⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab <;> simp only [Fin.ext_iff] at hab <;> exact Fin.ext (by omega)
  have hg_sub : Finset.univ.image g ⊆ ((pathGraph l).neighborFinset j).biUnion (fiberColors c) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w', hw'⟩ := hφ_surj a
    refine Finset.mem_biUnion.mpr ⟨j', hj', mem_fiberColors_iff.mpr ⟨w', ?_⟩⟩
    dsimp only [c, g]
    split_ifs <;> simp only [hw']
  have hcross : t ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card := by
    calc t = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card :=
          Finset.card_le_card hg_sub
  have hw_nb : (H.neighborFinset w).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    exact hdeg w
  have hsame : 1 ≤ ((H.neighborFinset w).image (fun w' ↦ c (j, w'))).card :=
    Finset.card_pos.mpr (hw_nb.image _)
  have hr_eq : r = t + 1 := by dsimp [t]; omega
  calc min r (Fintype.card W * (pathGraph l).degree j + H.degree w)
      ≤ r := min_le_left _ _
    _ = t + 1 := hr_eq
    _ ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card +
          ((H.neighborFinset w).image (fun w' ↦ c (j, w'))).card := Nat.add_le_add hcross hsame

/-- Leaf-fiber lower bound `2 * r - 2 ≤ χ_r(P_l[H])` for `1 ≤ r ≤ |W| + 1` and `2 ≤ l`. -/
private lemma two_mul_sub_two_le_rDynamicChromaticNumber_pathGraph_lexProd {H : SimpleGraph W}
    [Fintype W] [DecidableRel H.Adj] (hleaf : ∃ w₀ : W, H.degree w₀ = 1) {l r : ℕ}
    (hl : 2 ≤ l) (hr1 : 1 ≤ r) (hrM : r ≤ Fintype.card W + 1) :
    ((2 * r - 2 : ℕ) : ℕ∞) ≤ ((pathGraph l).lexProd H).rDynamicChromaticNumber r := by
  obtain ⟨w₀, hw₀⟩ := hleaf
  rw [le_rDynamicChromaticNumber_iff]
  intro k hk hcol
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  let j₀ : Fin l := ⟨0, by omega⟩
  let j₁ : Fin l := ⟨1, by omega⟩
  have h0 := card_biUnion_fiberColors_ge_of_degree_one hc (u := j₀) hw₀
  rw [pathGraph_degree_zero hl, mul_one, min_eq_left hrM] at h0
  have h0_eq : ((pathGraph l).neighborFinset j₀).biUnion (fiberColors c) = fiberColors c j₁ := by
    rw [pathGraph_neighborFinset_zero hl, Finset.singleton_biUnion]
  rw [h0_eq] at h0
  have h1 := card_biUnion_fiberColors_ge_of_degree_one hc (u := j₁) hw₀
  have hj₁_deg : Fintype.card W * 1 + 1 ≤ Fintype.card W * (pathGraph l).degree j₁ + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (degree_pos_pathGraph hl j₁)) 1
  rw [mul_one] at hj₁_deg
  rw [min_eq_left (hrM.trans hj₁_deg)] at h1
  have hdisj : Disjoint (fiberColors c j₁)
      (((pathGraph l).neighborFinset j₁).biUnion (fiberColors c)) := by
    rw [Finset.disjoint_biUnion_right]
    intro v hv
    exact disjoint_fiberColors_of_adj hc.isProperColoring ((mem_neighborFinset _ _ _).mp hv)
  have hcard : (fiberColors c j₁).card +
      (((pathGraph l).neighborFinset j₁).biUnion (fiberColors c)).card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  omega

/-- Interior-vertex lower bound `|W| + r - 1 ≤ χ_r(P_l[H])` for `3 ≤ l` and
`|W| + 1 ≤ r ≤ 2 * |W| + 1`. -/
private lemma card_add_sub_one_le_rDynamicChromaticNumber_pathGraph_lexProd {H : SimpleGraph W}
    [Fintype W] [DecidableRel H.Adj] (hleaf : ∃ w₀ : W, H.degree w₀ = 1) {l r : ℕ}
    (hl : 3 ≤ l) (hrM1 : Fintype.card W + 1 ≤ r) (hrM2 : r ≤ 2 * Fintype.card W + 1) :
    ((Fintype.card W + r - 1 : ℕ) : ℕ∞) ≤ ((pathGraph l).lexProd H).rDynamicChromaticNumber r := by
  obtain ⟨w₀, hw₀⟩ := hleaf
  rw [le_rDynamicChromaticNumber_iff]
  intro k hk hcol
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  let j₀ : Fin l := ⟨0, by omega⟩
  let j₁ : Fin l := ⟨1, by omega⟩
  have h0 := card_biUnion_fiberColors_ge_of_degree_one hc (u := j₀) hw₀
  rw [pathGraph_degree_zero (by omega), mul_one, min_eq_right hrM1] at h0
  have h0_eq : ((pathGraph l).neighborFinset j₀).biUnion (fiberColors c) = fiberColors c j₁ := by
    rw [pathGraph_neighborFinset_zero (by omega), Finset.singleton_biUnion]
  rw [h0_eq] at h0
  have h1 := card_biUnion_fiberColors_ge_of_degree_one hc (u := j₁) hw₀
  have hj₁_deg : (pathGraph l).degree j₁ = 2 :=
    pathGraph_degree_interior (l := l) (j := 1) (by omega) (by omega)
  rw [hj₁_deg, mul_comm (Fintype.card W) 2, min_eq_left hrM2] at h1
  have hdisj : Disjoint (fiberColors c j₁)
      (((pathGraph l).neighborFinset j₁).biUnion (fiberColors c)) := by
    rw [Finset.disjoint_biUnion_right]
    intro v hv
    exact disjoint_fiberColors_of_adj hc.isProperColoring ((mem_neighborFinset _ _ _).mp hv)
  have hcard : (fiberColors c j₁).card +
      (((pathGraph l).neighborFinset j₁).biUnion (fiberColors c)).card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  omega

/-- Sliding cyclic coloring upper bound `χ_r(P_l[H]) ≤ |W| + r - 1` for `3 ≤ l` and
`|W| + 2 ≤ r ≤ 2 * |W| + 1`. -/
private lemma rDynamicChromaticNumber_pathGraph_lexProd_le_card_add_sub_one {H : SimpleGraph W}
    [Fintype W] [DecidableRel H.Adj] (hdeg : ∀ w : W, 1 ≤ H.degree w)
    (hleaf : ∃ w₀ : W, H.degree w₀ = 1) {l r : ℕ} (hl : 3 ≤ l)
    (hrM1 : Fintype.card W + 2 ≤ r) (hrM2 : r ≤ 2 * Fintype.card W + 1) :
    ((pathGraph l).lexProd H).rDynamicChromaticNumber r ≤ ((Fintype.card W + r - 1 : ℕ) : ℕ∞) := by
  obtain ⟨_, _, hM2⟩ := nonempty_and_ne_bot_of_degree_one hleaf
  let M := Fintype.card W
  let a := r - M - 1
  have ha1 : 1 ≤ a := by dsimp [a, M]; omega
  have haM : a ≤ M := by dsimp [a, M]; omega
  let N := 2 * M + a
  have hN_eq : N = M + r - 1 := by dsimp [N, a, M]; omega
  rw [← hN_eq, rDynamicChromaticNumber_le_iff, rDynamicColorable_iff]
  let e : W ≃ Fin M := Fintype.equivFin W
  let c : Fin l × W → Fin N := fun p ↦
    ⟨(p.1.val * M + (e p.2).val) % N, Nat.mod_lt _ (by dsimp [N]; omega)⟩
  have hM_lt_N : M < N := by dsimp [N]; omega
  have hsame_inj : ∀ j : Fin l, Function.Injective (fun w ↦ c (j, w)) := by
    intro j w₁ w₂ heq
    have hmod : j.val * M + (e w₁).val ≡ j.val * M + (e w₂).val [MOD N] := by
      simpa [c, Fin.ext_iff, Nat.ModEq] using heq
    have hmod' : (e w₁).val ≡ (e w₂).val [MOD N] := Nat.ModEq.add_left_cancel' (j.val * M) hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt ((e w₁).isLt.trans hM_lt_N),
      Nat.mod_eq_of_lt ((e w₂).isLt.trans hM_lt_N)] at hmod'
    exact e.injective (Fin.ext hmod')
  have hc_prop : ((pathGraph l).lexProd H).IsProperColoring c := by
    intro p₁ p₂ hadj heq
    rcases lexProd_adj.mp hadj with hP | ⟨hfst, hH⟩
    · rw [pathGraph_adj] at hP
      have hadj_aux : ∀ {j₁ j₂ : Fin l} {w₁ w₂ : W}, j₂.val = j₁.val + 1 →
          c (j₁, w₁) ≠ c (j₂, w₂) := by
        intro j₁ j₂ w₁ w₂ hj heq'
        have hmod : j₁.val * M + (e w₁).val ≡ j₁.val * M + (M + (e w₂).val) [MOD N] := by
          have h1 : (j₁.val * M + (e w₁).val) % N = (j₂.val * M + (e w₂).val) % N :=
            congrArg Fin.val heq'
          rwa [hj, Nat.add_mul, one_mul, add_assoc] at h1
        have hmod' : (e w₁).val ≡ M + (e w₂).val [MOD N] :=
          Nat.ModEq.add_left_cancel' (j₁.val * M) hmod
        have h1 : (e w₁).val < N := (e w₁).isLt.trans hM_lt_N
        have h2 : M + (e w₂).val < N := by
          have := (e w₂).isLt
          dsimp [N]
          omega
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
        omega
      rcases hP with h | h
      · exact hadj_aux h.symm heq
      · exact hadj_aux h.symm heq.symm
    · have hceq : c (p₁.1, p₁.2) = c (p₁.1, p₂.2) := by
        change c p₁ = c (p₁.1, p₂.2)
        rw [heq, hfst]
      exact H.ne_of_adj hH (hsame_inj p₁.1 hceq)
  refine ⟨c, isRDynamicColoring_iff.mpr ⟨hc_prop, fun ⟨j, w⟩ ↦ ?_⟩⟩
  rw [isRDynamicAt_lexProd_iff hc_prop j w]
  by_cases hj0 : j.val = 0 ∨ j.val = l - 1
  · have hdeg1 : (pathGraph l).degree j = 1 := by
      rcases hj0 with h | h
      · rw [show j = ⟨0, by omega⟩ from Fin.ext h]
        exact pathGraph_degree_zero (by omega)
      · rw [show j = ⟨l - 1, by omega⟩ from Fin.ext h]
        exact pathGraph_degree_last (by omega)
    have hjnb : ((pathGraph l).neighborFinset j).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree, hdeg1]
      omega
    obtain ⟨j', hj'⟩ := hjnb
    have hcross : M ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card := by
      calc M = (fiberColors c j').card := by
            rw [fiberColors_def, Finset.card_image_of_injective _ (hsame_inj j'),
              Finset.card_univ]
        _ ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card :=
            Finset.card_le_card (Finset.subset_biUnion_of_mem _ hj')
    have hsame : H.degree w ≤ ((H.neighborFinset w).image (fun w' ↦ c (j, w'))).card := by
      rw [Finset.card_image_of_injective _ (hsame_inj j), card_neighborFinset_eq_degree]
    rw [hdeg1, mul_one]
    exact (min_le_right _ _).trans (Nat.add_le_add hcross hsame)
  · have hj_int : 0 < j.val ∧ j.val + 1 < l := by omega
    let jprev : Fin l := ⟨j.val - 1, by omega⟩
    let jnext : Fin l := ⟨j.val + 1, by omega⟩
    have hjprev : jprev ∈ (pathGraph l).neighborFinset j := by
      rw [mem_neighborFinset, pathGraph_adj]
      dsimp [jprev]
      omega
    have hjnext : jnext ∈ (pathGraph l).neighborFinset j := by
      rw [mem_neighborFinset, pathGraph_adj]
      dsimp [jnext]
      omega
    let g : Fin (M + a) → Fin N := fun t ↦
      ⟨((j.val - 1) * M + if t.val < M then t.val else 2 * M + (t.val - M)) % N,
        Nat.mod_lt _ (by dsimp [N]; omega)⟩
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ heq
      have hmod : (j.val - 1) * M + (if t₁.val < M then t₁.val else 2 * M + (t₁.val - M)) ≡
          (j.val - 1) * M + (if t₂.val < M then t₂.val else 2 * M + (t₂.val - M)) [MOD N] := by
        simpa [g, Fin.ext_iff, Nat.ModEq] using heq
      have hmod' := Nat.ModEq.add_left_cancel' ((j.val - 1) * M) hmod
      have hb1 : (if t₁.val < M then t₁.val else 2 * M + (t₁.val - M)) < N := by
        split_ifs <;> dsimp [N] <;> omega
      have hb2 : (if t₂.val < M then t₂.val else 2 * M + (t₂.val - M)) < N := by
        split_ifs <;> dsimp [N] <;> omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmod'
      ext
      split_ifs at hmod' <;> omega
    have hg_sub :
        Finset.univ.image g ⊆ ((pathGraph l).neighborFinset j).biUnion (fiberColors c) := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases ht : t.val < M
      · let w' := e.symm ⟨t.val, ht⟩
        refine Finset.mem_biUnion.mpr ⟨jprev, hjprev, mem_fiberColors_iff.mpr ⟨w', ?_⟩⟩
        have hew : (e w').val = t.val := by simp [w']
        simp only [c, g, ht, ↓reduceIte, jprev, hew]
      · let w' := e.symm ⟨t.val - M, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨jnext, hjnext, mem_fiberColors_iff.mpr ⟨w', ?_⟩⟩
        have hew : (e w').val = t.val - M := by simp [w']
        have hnat : jnext.val * M + (e w').val =
            (j.val - 1) * M + (2 * M + (t.val - M)) := by
          have hj1 : j.val ≥ 1 := hj_int.1
          have hsub : jnext.val = (j.val - 1) + 2 := by dsimp [jnext]; omega
          rw [hsub, Nat.add_mul, hew]
          ring
        simp only [c, g, ht, ↓reduceIte, hnat]
    have hcross : M + a ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card := by
      calc M + a = (Finset.univ.image g).card := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card :=
            Finset.card_le_card hg_sub
    have hw_nb : (H.neighborFinset w).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree]
      exact hdeg w
    have hsame : 1 ≤ ((H.neighborFinset w).image (fun w' ↦ c (j, w'))).card :=
      Finset.card_pos.mpr (hw_nb.image _)
    have hr_eq : r = (M + a) + 1 := by dsimp [a]; omega
    calc min r (Fintype.card W * (pathGraph l).degree j + H.degree w)
        ≤ r := min_le_left _ _
      _ = (M + a) + 1 := hr_eq
      _ ≤ (((pathGraph l).neighborFinset j).biUnion (fiberColors c)).card +
            ((H.neighborFinset w).image (fun w' ↦ c (j, w'))).card := Nat.add_le_add hcross hsame

/-- Block modulo-3 coloring upper bound `χ_r(P_l[H]) ≤ 3 * |W|` for all `l ≥ 2` and all `r : ℕ`. -/
private lemma rDynamicChromaticNumber_pathGraph_lexProd_le_three_mul {H : SimpleGraph W}
    [Fintype W] (l r : ℕ) :
    ((pathGraph l).lexProd H).rDynamicChromaticNumber r ≤ ((3 * Fintype.card W : ℕ) : ℕ∞) := by
  classical
  let M := Fintype.card W
  rw [rDynamicChromaticNumber_le_iff, rDynamicColorable_iff]
  let e : W ≃ Fin M := Fintype.equivFin W
  let c : Fin l × W → Fin (3 * M) := fun p ↦
    ⟨(p.1.val % 3) * M + (e p.2).val, by
      have h1 : p.1.val % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
      have h2 := (e p.2).isLt
      nlinarith⟩
  have hmod_ne : ∀ {j₁ j₂ : Fin l}, (pathGraph l).Adj j₁ j₂ → j₁.val % 3 ≠ j₂.val % 3 := by
    intro j₁ j₂ hP
    rw [pathGraph_adj] at hP
    omega
  have hc_prop : ((pathGraph l).lexProd H).IsProperColoring c := by
    intro p₁ p₂ hadj heq
    rcases lexProd_adj.mp hadj with hP | ⟨hfst, hH⟩
    · have hmod := hmod_ne hP
      simp only [c, Fin.ext_iff] at heq
      have h1 := (e p₁.2).isLt
      have h2 := (e p₂.2).isLt
      have hdiv : p₁.1.val % 3 = p₂.1.val % 3 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      exact hmod hdiv
    · simp only [c, hfst, Fin.ext_iff] at heq
      have hval : (e p₁.2).val = (e p₂.2).val := by omega
      exact H.ne_of_adj hH (e.injective (Fin.ext hval))
  refine ⟨c, isRDynamicColoring_iff.mpr ⟨hc_prop, fun p ↦ ?_⟩⟩
  rw [isRDynamicAt_iff_card_image]
  have hinj : Set.InjOn c (((pathGraph l).lexProd H).neighborFinset p) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, mem_neighborFinset] at hq₁ hq₂
    have hmod_same : q₁.1.val % 3 = q₂.1.val % 3 := by
      simp only [c, Fin.ext_iff] at heq
      have h1 := (e q₁.2).isLt
      have h2 := (e q₂.2).isLt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hq1_fst : q₁.1 = p.1 ∨ (pathGraph l).Adj p.1 q₁.1 := by
      rcases lexProd_adj.mp hq₁ with h | ⟨hfst, _⟩
      · exact Or.inr h
      · exact Or.inl hfst.symm
    have hq2_fst : q₂.1 = p.1 ∨ (pathGraph l).Adj p.1 q₂.1 := by
      rcases lexProd_adj.mp hq₂ with h | ⟨hfst, _⟩
      · exact Or.inr h
      · exact Or.inl hfst.symm
    have hq_fst : q₁.1 = q₂.1 := by
      rcases hq1_fst with h1 | h1 <;> rcases hq2_fst with h2 | h2
      · exact h1.trans h2.symm
      · exfalso; exact hmod_ne h2 (h1 ▸ hmod_same)
      · exfalso; exact hmod_ne h1 (h2 ▸ hmod_same.symm)
      · rw [pathGraph_adj] at h1 h2
        ext
        omega
    have hq_snd : q₁.2 = q₂.2 := by
      simp only [c, hq_fst, Fin.ext_iff] at heq
      exact e.injective (Fin.ext (by omega))
    exact Prod.ext hq_fst hq_snd
  rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree]
  exact min_le_right _ _

/-- Unified exact theorem for the `r`-dynamic chromatic number of `(pathGraph l).lexProd H`
(`2 ≤ l`, `1 ≤ r`) when `H` is finite, bipartite, has no isolated vertices (`∀ w, 1 ≤ H.degree w`),
and has at least one leaf (`∃ w₀, H.degree w₀ = 1`).
With `M = Fintype.card W` (so `δ = M + 1`):
- `1 ≤ r ≤ 3`: `4`
- `4 ≤ r ≤ M`: `2 * r - 2`
- `l = 2` and `M + 1 ≤ r`: `2 * M`
- `3 ≤ l` and `M + 1 ≤ r ≤ 2 * M + 1`: `M + r - 1`
- `3 ≤ l` and `2 * M + 1 ≤ r`: `3 * M`. -/
theorem rDynamicChromaticNumber_pathGraph_lexProd {H : SimpleGraph W}
    [Fintype W] [DecidableRel H.Adj] (hbip : H.IsBipartite) (hdeg : ∀ w : W, 1 ≤ H.degree w)
    (hleaf : ∃ w₀ : W, H.degree w₀ = 1) {l r : ℕ} (hl : 2 ≤ l) (hr : 1 ≤ r) :
    ((pathGraph l).lexProd H).rDynamicChromaticNumber r =
      if r ≤ 3 then 4
      else if r ≤ Fintype.card W then 2 * r - 2
      else if l = 2 then 2 * Fintype.card W
      else if r ≤ 2 * Fintype.card W + 1 then Fintype.card W + r - 1
      else 3 * Fintype.card W := by
  let M := Fintype.card W
  split_ifs with hr3 hrM hl2 hr2M
  · refine le_antisymm ?_ (four_le_rDynamicChromaticNumber_pathGraph_lexProd hbip hleaf hl r)
    have hle := rDynamicChromaticNumber_pathGraph_lexProd_le_two_mul_sub_two hbip hdeg hleaf hl
      (r := 3) le_rfl (by
        obtain ⟨_, _, hM2⟩ := nonempty_and_ne_bot_of_degree_one hleaf
        omega)
    exact ((pathGraph l).lexProd H).rDynamicChromaticNumber_mono hr3 |>.trans (by simpa using hle)
  · refine le_antisymm ?_ ?_
    · exact rDynamicChromaticNumber_pathGraph_lexProd_le_two_mul_sub_two hbip hdeg hleaf hl
        (by omega) (by omega)
    · exact two_mul_sub_two_le_rDynamicChromaticNumber_pathGraph_lexProd hleaf hl hr (by omega)
  · subst hl2
    refine le_antisymm ?_ ?_
    · calc ((pathGraph 2).lexProd H).rDynamicChromaticNumber r
          ≤ Fintype.card (Fin 2 × W) := rDynamicChromaticNumber_le_card _ r
        _ = ((2 * M : ℕ) : ℕ∞) := by rw [Fintype.card_prod, Fintype.card_fin]
    · have hmono := ((pathGraph 2).lexProd H).rDynamicChromaticNumber_mono (r := M + 1) (s := r)
        (by omega)
      have hlow := two_mul_sub_two_le_rDynamicChromaticNumber_pathGraph_lexProd hleaf (l := 2)
        le_rfl (by omega) le_rfl
      have h2M : 2 * (M + 1) - 2 = 2 * M := by omega
      rw [h2M] at hlow
      exact hlow.trans hmono
  · by_cases hrM1 : r = M + 1
    · subst hrM1
      have h2eq : M + (M + 1) - 1 = 2 * (M + 1) - 2 := by omega
      rw [h2eq]
      refine le_antisymm ?_ ?_
      · exact rDynamicChromaticNumber_pathGraph_lexProd_le_two_mul_sub_two hbip hdeg hleaf hl
          (by
            obtain ⟨_, _, hM2⟩ := nonempty_and_ne_bot_of_degree_one hleaf
            omega)
          le_rfl
      · exact two_mul_sub_two_le_rDynamicChromaticNumber_pathGraph_lexProd hleaf hl
          (by omega) le_rfl
    · refine le_antisymm ?_ ?_
      · exact rDynamicChromaticNumber_pathGraph_lexProd_le_card_add_sub_one hdeg hleaf
          (by omega) (by omega) hr2M
      · exact card_add_sub_one_le_rDynamicChromaticNumber_pathGraph_lexProd hleaf
          (by omega) (by omega) hr2M
  · refine le_antisymm (rDynamicChromaticNumber_pathGraph_lexProd_le_three_mul l r) ?_
    have hmono := ((pathGraph l).lexProd H).rDynamicChromaticNumber_mono (r := 2 * M + 1) (s := r)
      (by omega)
    have hlow := card_add_sub_one_le_rDynamicChromaticNumber_pathGraph_lexProd hleaf
      (l := l) (by omega) (by omega) le_rfl
    have h3M : M + (2 * M + 1) - 1 = 3 * M := by omega
    rw [h3M] at hlow
    exact hlow.trans hmono

end GeneralPathLexProd

end Papers.arxiv_2105_08225
