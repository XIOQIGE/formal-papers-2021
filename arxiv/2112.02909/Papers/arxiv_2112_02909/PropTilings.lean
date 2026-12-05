module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.Defs
public import Papers.arxiv_2112_02909.Properties
public import Papers.arxiv_2112_02909.Bottlegraphs
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph

import Papers.arxiv_2112_02909.OrderedKomlos
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional Ordered Tilings: Ordered Komlós Theorem, Sharpness, and Linear Regimes

This module formalizes Theorem 1.12 and its sharpness construction (Section 1.4), Section 12,
and Propositions 13.1 and 13.2 (Section 13) of Andrea Freschi and Andrew Treglown
(*Dirac-type results for tilings and coverings in ordered graphs*, `arXiv:2112.02909`), all under
standard Lean axioms.

## Main declarations

- Bottlegraph & tiling transfer helpers: `orderedPropCriticalChromaticNumber_le_of_isXBottlegraph`,
  `orderedPropTilingThreshold_le_of_isXBottlegraph`,
  `isXBottlegraph_of_hasPropOrderedTiling_of_isXBottlegraph_one`,
  `orderedPropCriticalChromaticNumber_le_of_hasPropOrderedTiling`,
  `orderedPropTilingThreshold_le_of_hasPropOrderedTiling`,
  `exists_orderedTiling_orderedCompleteMultipartite_of_isIntervalColoring`.
- Theorem 1.12 & sharpness: `ordered_komlos_threshold`,
  `ordered_komlos_threshold_of_intervalChromaticNumber_le_one`, `ordered_komlos_threshold_sharp`.
- Propositions 13.1 & 13.2: `orderedPropTilingThreshold_eq_of_intervalChromaticNumber_eq_two`,
  `linearThresholdCutoff`, `linearThresholdCutoff_def`, `linearThresholdCutoff_pos`,
  `linearThresholdCutoff_le_one`, `orderedPropTilingThreshold_eq_linear_of_le_cutoff`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
- Theorem 1.12 (`\label{OrderedKomlos}`, lines 433–438) & sharpness (lines 439–448).
- Proposition 13.1 (`\label{linear}`, lines 2022–2095) & Proposition 13.2 (`\label{linearresult}`,
  lines 2099–2147).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

/-! ### 1. Proportional bottlegraph bounds and tiling composition helpers -/

section PropBottlegraphHelpers

private lemma le_of_forall_nat_ge_add_div {A B C : ℝ} (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N → A ≤ B + C / (N : ℝ)) : A ≤ B := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set N : ℕ := max N₀ (⌈C / ε⌉₊ + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hlt : C / ε < (N : ℝ) := (Nat.le_ceil _).trans_lt
    (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hdiv : C / (N : ℝ) < ε := by rwa [div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ hε]
  exact (h N (le_max_left _ _)).trans_lt (by linarith)

private lemma bddBelow_xBottlegraph_set_loc {h : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hx : 0 < x) :
    BddBelow {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), IsXBottlegraph H x sizes ∧
      c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber} := by
  refine ⟨(H.intervalChromaticNumber : ℝ) - 1, fun _ ⟨k, sizes, hb, hEq⟩ ↦ hEq ▸ ?_⟩
  have hrk : (H.intervalChromaticNumber : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hb.intervalChromaticNumber_le hx
  have hχB := chromaticNumber_toNat_completeMultipartite sizes (isXBottlegraph_iff.mp hb).2.1
  have hlt := chromaticNumber_sub_one_lt_criticalChromaticNumber
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i)))
    (by have := hb.intervalChromaticNumber_le hx; omega)
  rw [hχB] at hlt; linarith

/-- Any `x`-bottlegraph `sizes` of `H` (`2 ≤ χ_<(H)`, `0 < x`) upper-bounds `χ_cr^*(x, H)`. -/
theorem orderedPropCriticalChromaticNumber_le_of_isXBottlegraph {h k : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) {x : ℝ} (hx : 0 < x)
    {sizes : Fin k → ℕ} (hb : IsXBottlegraph H x sizes) :
    orderedPropCriticalChromaticNumber H x ≤
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber := by
  rw [orderedPropCriticalChromaticNumber_def]
  exact csInf_le (bddBelow_xBottlegraph_set_loc hχ hx) ⟨k, sizes, hb, rfl⟩

/-- Any `x`-bottlegraph `sizes` of `H` (`2 ≤ χ_<(H)`, `0 < x ≤ 1`) upper-bounds `f(x, H)`. -/
theorem orderedPropTilingThreshold_le_of_isXBottlegraph {h k : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) {sizes : Fin k → ℕ} (hb : IsXBottlegraph H x sizes) :
    orderedPropTilingThreshold H x ≤
      1 - 1 /
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber := by
  rw [orderedPropTilingThreshold_def]
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hcx : (1 : ℝ) ≤ orderedPropCriticalChromaticNumber H x := by
    linarith [intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ hx0 hx1]
  linarith [one_div_le_one_div_of_le (by linarith)
    (orderedPropCriticalChromaticNumber_le_of_isXBottlegraph hχ hx0 hb)]

private lemma isOrderedTiling_map_copy_loc {h h' n : ℕ} {H : SimpleGraph (Fin h)}
    {H' : SimpleGraph (Fin h')} {G : SimpleGraph (Fin n)} (g : OrderedCopy H' G)
    {ℳ : Finset (Finset (Fin h'))} (hℳ : H.IsOrderedTiling H' ℳ) :
    H.IsOrderedTiling G (ℳ.image (Finset.image g)) ∧
      (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g ∧
      #((ℳ.image (Finset.image g)).biUnion id) = #(ℳ.biUnion id) := by
  rcases isOrderedTiling_iff.mp hℳ with ⟨hdisj, hcopy⟩
  have hbi : (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g := by
    ext v; simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦
        let ⟨a, ha, hEq⟩ := mem_image.mp hv; ⟨a, ⟨S, hS, ha⟩, hEq⟩,
      fun ⟨a, ⟨S, hS, ha⟩, hEq⟩ ↦ ⟨S.image g, ⟨S, hS, rfl⟩, mem_image.mpr ⟨a, ha, hEq⟩⟩⟩
  refine ⟨isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩,
    hbi, by rw [hbi, card_image_of_injective _ g.injective]⟩
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_image.mp hv₁ with ⟨a, ha, rfl⟩; rcases mem_image.mp hv₂ with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hdisj hS hT fun hST ↦ hne (hST ▸ rfl)) ha (g.injective hEq ▸ hb)
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hcopy S hS) with ⟨f, hf⟩
    refine spansOrderedCopy_iff.mpr ⟨g.comp f, ?_⟩
    ext v; simp only [Set.mem_range, OrderedCopy.comp_apply, coe_image, Set.mem_image, mem_coe]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨f w, mem_coe.mp (hf ▸ Set.mem_range_self w), hw⟩,
      fun ⟨a, ha, hga⟩ ↦ let ⟨w, hw⟩ := hf.symm ▸ mem_coe.mpr ha; ⟨w, hw ▸ hga⟩⟩

private lemma hasPropOrderedTiling_of_hasPerfectOrderedTiling_right {h h' n : ℕ}
    {H : SimpleGraph (Fin h)} {H' : SimpleGraph (Fin h')} {G : SimpleGraph (Fin n)} {x : ℝ}
    (h1 : H.HasPropOrderedTiling H' x) (h2 : H'.HasPerfectOrderedTiling G) :
    H.HasPropOrderedTiling G x := by
  classical
  rcases hasPropOrderedTiling_iff.mp h1 with ⟨ℳ₁, hℳ₁, hcov₁⟩
  rcases hasPerfectOrderedTiling_iff.mp h2 with ⟨ℳ₂, hℳ₂_pair, hℳ₂_u⟩
  choose g_fn hg_fn using fun S (hS : S ∈ ℳ₂) ↦
    spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ₂_pair).2 S hS)
  let F : Finset (Fin n) → Finset (Finset (Fin n)) := fun S ↦
    if hS : S ∈ ℳ₂ then ℳ₁.image (Finset.image (g_fn S hS)) else ∅
  have hFS : ∀ {S} (hS : S ∈ ℳ₂), F S = ℳ₁.image (Finset.image (g_fn S hS)) := fun _ ↦ by
    dsimp only [F]; split_ifs; rfl
  have hF_sub : ∀ S ∈ ℳ₂, (F S).biUnion id ⊆ S := fun S hS v hv ↦ by
    rw [hFS hS, (isOrderedTiling_map_copy_loc (g_fn S hS) hℳ₁).2.1] at hv
    rcases mem_image.mp hv with ⟨a, -, rfl⟩
    exact mem_coe.mp (hg_fn S hS ▸ Set.mem_range_self a)
  have hdisj_FS : (ℳ₂ : Set (Finset (Fin n))).PairwiseDisjoint (fun S ↦ (F S).biUnion id) :=
    fun S hS T hT hne ↦
      ((isOrderedTiling_iff.mp hℳ₂_pair).1 hS hT hne).mono (hF_sub S hS) (hF_sub T hT)
  have htil_tot : H.IsOrderedTiling G (ℳ₂.biUnion F) := by
    refine isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩
    · rcases mem_biUnion.mp hA with ⟨S, hS, hAS⟩; rcases mem_biUnion.mp hB with ⟨T, hT, hBT⟩
      by_cases hST : S = T
      · subst hST; rw [hFS hS] at hAS hBT
        exact (isOrderedTiling_iff.mp
          (isOrderedTiling_map_copy_loc (g_fn S hS) hℳ₁).1).1 hAS hBT hne
      · exact (hdisj_FS hS hT hST).mono
          (subset_biUnion_of_mem id hAS) (subset_biUnion_of_mem id hBT)
    · rcases mem_biUnion.mp hA with ⟨S, hS, hAS⟩; rw [hFS hS] at hAS
      exact (isOrderedTiling_iff.mp (isOrderedTiling_map_copy_loc (g_fn S hS) hℳ₁).1).2 A hAS
  have hbi_eq : (ℳ₂.biUnion F).biUnion id = ℳ₂.biUnion (fun S ↦ (F S).biUnion id) := by
    ext v; simp only [mem_biUnion, id_eq]
    exact ⟨fun ⟨A, ⟨S, hS, hAS⟩, hvA⟩ ↦ ⟨S, hS, ⟨A, hAS, hvA⟩⟩,
      fun ⟨S, hS, A, hAS, hvA⟩ ↦ ⟨A, ⟨S, hS, hAS⟩, hvA⟩⟩
  have hcard_tot : #((ℳ₂.biUnion F).biUnion id) = #ℳ₂ * #(ℳ₁.biUnion id) := by
    rw [hbi_eq, card_biUnion hdisj_FS, sum_congr rfl fun S hS ↦ by
      rw [hFS hS]; exact (isOrderedTiling_map_copy_loc (g_fn S hS) hℳ₁).2.2,
      sum_const, smul_eq_mul]
  have hn_cast : (n : ℝ) = (#ℳ₂ : ℝ) * (h' : ℝ) := by
    have h1 := hℳ₂_pair.card_biUnion
    rw [hℳ₂_u, card_univ, Fintype.card_fin, Fintype.card_fin] at h1; exact_mod_cast h1
  refine hasPropOrderedTiling_iff.mpr ⟨ℳ₂.biUnion F, htil_tot, ?_⟩
  rw [Fintype.card_fin] at hcov₁ ⊢; rw [hcard_tot, hn_cast, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hcov₁ (Nat.cast_nonneg #ℳ₂)]

/-- If `H'` admits an `(x, H)`-tiling, every `1`-bottlegraph of `H'` is an `x`-bottlegraph of
`H`. -/
theorem isXBottlegraph_of_hasPropOrderedTiling_of_isXBottlegraph_one {h h' k : ℕ}
    {H : SimpleGraph (Fin h)} {H' : SimpleGraph (Fin h')} {x : ℝ}
    (htil : H.HasPropOrderedTiling H' x) {sizes : Fin k → ℕ} (hb : IsXBottlegraph H' 1 sizes) :
    IsXBottlegraph H x sizes := by
  have hs := hb.isSimpleBottlegraph_of_one
  rcases isXBottlegraph_iff.mp hb with ⟨hk, hpos, hshape, -⟩
  exact isXBottlegraph_iff.mpr ⟨hk, hpos, hshape,
    fun σ ↦ hasPropOrderedTiling_of_hasPerfectOrderedTiling_right htil (hs.2.2 σ)⟩

/-- If `H'` admits an `(x, H)`-tiling (`0 < x`, `2 ≤ χ_<(H)`, `2 ≤ χ_<(H')`), then
`χ_cr^*(x, H) ≤ χ_cr^*(H')`. -/
theorem orderedPropCriticalChromaticNumber_le_of_hasPropOrderedTiling {h h' : ℕ}
    {H : SimpleGraph (Fin h)} {H' : SimpleGraph (Fin h')}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hχ' : 2 ≤ H'.intervalChromaticNumber)
    {x : ℝ} (hx0 : 0 < x) (htil : H.HasPropOrderedTiling H' x) :
    orderedPropCriticalChromaticNumber H x ≤ H'.orderedCriticalChromaticNumber := by
  rw [orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one,
    orderedPropCriticalChromaticNumber_def, orderedPropCriticalChromaticNumber_def]
  have hh'1 : 1 ≤ h' := by
    have := hχ'.trans ((intervalChromaticNumber_le_card H').trans_eq (Fintype.card_fin h')); omega
  exact csInf_le_csInf (bddBelow_xBottlegraph_set_loc hχ hx0)
    ⟨_, h', fun _ ↦ 1, isXBottlegraph_const_one hh'1 H' le_rfl, rfl⟩
    fun _ ⟨k, sizes, hb1, hEq⟩ ↦
      ⟨k, sizes, isXBottlegraph_of_hasPropOrderedTiling_of_isXBottlegraph_one htil hb1, hEq⟩

/-- If `H'` admits an `(x, H)`-tiling (`0 < x ≤ 1`, `2 ≤ χ_<(H)`, `2 ≤ χ_<(H')`), then
`orderedPropTilingThreshold H x ≤ 1 - 1 / H'.orderedCriticalChromaticNumber`. -/
theorem orderedPropTilingThreshold_le_of_hasPropOrderedTiling {h h' : ℕ}
    {H : SimpleGraph (Fin h)} {H' : SimpleGraph (Fin h')}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hχ' : 2 ≤ H'.intervalChromaticNumber)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (htil : H.HasPropOrderedTiling H' x) :
    orderedPropTilingThreshold H x ≤ 1 - 1 / H'.orderedCriticalChromaticNumber := by
  rw [orderedPropTilingThreshold_def]
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hcx : (1 : ℝ) ≤ orderedPropCriticalChromaticNumber H x := by
    linarith [intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ hx0 hx1]
  linarith [one_div_le_one_div_of_le (by linarith)
    (orderedPropCriticalChromaticNumber_le_of_hasPropOrderedTiling hχ hχ' hx0 htil)]

/-- Given an interval `r`-coloring `c` of `H` and part sizes `sizes : Fin r → ℕ` with
`N * #(univ.filter (c · = j)) ≤ sizes j` for all `j`, `orderedCompleteMultipartite sizes`
contains `N` vertex-disjoint ordered copies of `H` covering `N * h` vertices. -/
theorem exists_orderedTiling_orderedCompleteMultipartite_of_isIntervalColoring {h r : ℕ}
    {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c) (N : ℕ)
    {sizes : Fin r → ℕ}
    (hsz : ∀ j : Fin r, N * #(univ.filter fun u : Fin h ↦ c u = j) ≤ sizes j) :
    ∃ ℳ : Finset (Finset (Fin (∑ j : Fin r, sizes j))),
      H.IsOrderedTiling (orderedCompleteMultipartite sizes) ℳ ∧
      #(ℳ.biUnion id) = N * h := by
  classical
  let s₀ : Fin r → ℕ := fun j ↦ #(univ.filter fun u : Fin h ↦ c u = j)
  let posIn : Fin h → ℕ := fun u ↦ #(univ.filter fun w : Fin h ↦ c w = c u ∧ w < u)
  have hpos_lt : ∀ u : Fin h, posIn u < s₀ (c u) := fun u ↦
    card_lt_card ⟨fun w hw ↦ mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.1⟩,
      fun hsub ↦ (lt_irrefl u) (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ u, rfl⟩))).2.2⟩
  have hidx_lt : ∀ (a : Fin N) (u : Fin h), a.1 * s₀ (c u) + posIn u < sizes (c u) :=
    fun a u ↦ (Nat.add_lt_add_left (hpos_lt u) _).trans_le
      ((by ring : a.1 * s₀ (c u) + s₀ (c u) = (a.1 + 1) * s₀ (c u)).le.trans
        ((Nat.mul_le_mul_right _ a.isLt).trans (hsz (c u))))
  let copyFn : Fin N → OrderedCopy H (orderedCompleteMultipartite sizes) := fun a ↦
    OrderedCopy.ofStrictMono
      (fun u ↦ intervalSigmaEquiv sizes ⟨c u, ⟨a.1 * s₀ (c u) + posIn u, hidx_lt a u⟩⟩)
      (fun u v huv ↦ by
        rcases eq_or_lt_of_le ((isMonotoneIntervalColoring_iff.mp hc).1 huv.le) with hcu | hcu
        · have hplt : posIn u < posIn v := card_lt_card
            ⟨fun w hw ↦ mem_filter.mpr ⟨mem_univ w,
                (mem_filter.mp hw).2.1.trans hcu, (mem_filter.mp hw).2.2.trans huv⟩,
              fun hsub ↦ (lt_irrefl u) (mem_filter.mp
                (hsub (mem_filter.mpr ⟨mem_univ u, hcu, huv⟩))).2.2⟩
          rw [Fin.lt_def, intervalSigmaEquiv_apply_val, intervalSigmaEquiv_apply_val]
          dsimp only; rw [hcu]; omega
        · exact lt_of_mem_intervalBlock sizes hcu
            ((mem_intervalBlock sizes _ _).mpr (intervalPart_intervalSigmaEquiv sizes _))
            ((mem_intervalBlock sizes _ _).mpr (intervalPart_intervalSigmaEquiv sizes _)))
      (fun {u v} hadj ↦ by
        rw [orderedCompleteMultipartite_adj]
        simpa only [intervalPart_intervalSigmaEquiv] using
          (isMonotoneIntervalColoring_iff.mp hc).2 hadj)
  let blk : Fin N → Finset (Fin (∑ j : Fin r, sizes j)) := fun a ↦ univ.image (copyFn a)
  have hblk_disj : Pairwise fun a₁ a₂ : Fin N ↦ Disjoint (blk a₁) (blk a₂) :=
    fun a₁ a₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases mem_image.mp hv₁ with ⟨u₁, -, rfl⟩; rcases mem_image.mp hv₂ with ⟨u₂, -, hEq⟩
      have hsig := (intervalSigmaEquiv sizes).injective hEq
      have hc_eq : c u₂ = c u₁ := congrArg Sigma.fst hsig
      have hval_eq : a₂.1 * s₀ (c u₁) + posIn u₂ = a₁.1 * s₀ (c u₁) + posIn u₁ := by
        have hv_snd := congrArg (fun p : Σ j : Fin r, Fin (sizes j) ↦ (p.2 : ℕ)) hsig
        dsimp only at hv_snd; rwa [hc_eq] at hv_snd
      have hp₁ := hpos_lt u₁; have hp₂ : posIn u₂ < s₀ (c u₁) := hc_eq ▸ hpos_lt u₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : a₁.1 * s₀ (c u₁) + s₀ (c u₁) ≤ a₂.1 * s₀ (c u₁) := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hlt
        omega
      · have : a₂.1 * s₀ (c u₁) + s₀ (c u₁) ≤ a₁.1 * s₀ (c u₁) := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ hlt
        omega
  refine ⟨univ.image blk, isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp hA with ⟨a₁, -, rfl⟩; rcases mem_image.mp hB with ⟨a₂, -, rfl⟩
    exact hblk_disj fun hEq ↦ hne (congrArg blk hEq)
  · rcases mem_image.mp hA with ⟨a, -, rfl⟩
    exact spansOrderedCopy_iff.mpr ⟨copyFn a, by ext v; simp [blk]⟩
  · have hbi : (univ.image blk).biUnion id = univ.biUnion blk := by ext v; simp
    have hcard : ∀ a : Fin N, #(blk a) = h := fun a ↦ by
      rw [card_image_of_injective _ (copyFn a).injective, card_univ, Fintype.card_fin]
    rw [hbi, card_biUnion (fun _ _ _ _ hne ↦ hblk_disj hne)]
    simp_rw [hcard]; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end PropBottlegraphHelpers

/-! ### 2. Theorem 1.12 and Sharpness -/

section OrderedKomlosAndSharpness

/-- Proportional ordered Komlós tiling threshold theorem: for every ordered graph `H` on `Fin h`
with `2 ≤ H.intervalChromaticNumber`, `x ∈ (0, 1)`, and `η > 0`, there exists `n₀ : ℕ` such that
every `G` on `Fin n` (`n ≥ n₀`) with `(f(x, H) + η) * n ≤ G.minDegree` admits an `(x, H)`-tiling.
-/
theorem ordered_komlos_threshold {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {x η : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (orderedPropTilingThreshold H x + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G x := by
  rw [orderedPropTilingThreshold_def]; exact ordered_komlos_tiling H hχ hx0 hx1 hη

/-- Edgeless proportional tiling theorem (`χ_<(H) ≤ 1`): when `1 ≤ h`, `χ_<(H) ≤ 1`, and
`x < 1`, every sufficiently large ordered graph `G` on `Fin n` admits an `(x, H)`-tiling. -/
theorem ordered_komlos_threshold_of_intervalChromaticNumber_le_one {h : ℕ} (hh : 1 ≤ h)
    (H : SimpleGraph (Fin h)) (hχ : H.intervalChromaticNumber ≤ 1) {x : ℝ} (hx1 : x < 1) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)), H.HasPropOrderedTiling G x := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have h1 : H.intervalChromaticNumber = 1 := le_antisymm hχ (one_le_intervalChromaticNumber H)
  exact ordered_komlos_tiling_of_eq_bot hh H (intervalChromaticNumber_eq_one_iff.mp h1) hx1

private lemma hasPropOrderedTiling_map_orderIso_iff_loc {h n₁ n₂ : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n₁)} (e : Fin n₁ ≃o Fin n₂) {x : ℝ} :
    H.HasPropOrderedTiling (G.map e.toEquiv) x ↔ H.HasPropOrderedTiling G x := by
  classical
  have hn : n₁ = n₂ := by simpa using Fintype.card_congr e.toEquiv
  refine ⟨fun ⟨ℳ', hℳ', hcov'⟩ ↦ ?_, fun ⟨ℳ, hℳ, hcov⟩ ↦ ?_⟩
  · obtain ⟨hℳ, -, hcard⟩ := isOrderedTiling_map_copy_loc (OrderedCopy.mapOrderIsoSymm G e) hℳ'
    exact ⟨_, hℳ, by rw [Fintype.card_fin] at hcov' ⊢; rwa [hcard, hn]⟩
  · obtain ⟨hℳ', -, hcard⟩ := isOrderedTiling_map_copy_loc (OrderedCopy.mapOrderIso G e) hℳ
    exact ⟨_, hℳ', by rw [Fintype.card_fin] at hcov ⊢; rwa [hcard, ← hn]⟩

/-- Sharpness of the proportional ordered Komlós tiling threshold: for any `H` on `Fin h` with
`2 ≤ χ_<(H)`, `x ∈ (0, 1)`, and `0 < a < f(x, H)`, for all large `n` there exist `k ≥ 2`, `m ≥ 1`,
canonical bottlegraph part sizes `sizes : Fin k → ℕ` summing to `n`, `σ : Equiv.Perm (Fin k)`, and
an ordered complete `k`-partite graph `G` on `Fin n` order-isomorphic to
`orderedCompleteMultipartite (sizes ∘ σ)` with `a * n < G.minDegree < f(x, H) * n` and
`¬ H.HasPropOrderedTiling G x`. -/
theorem ordered_komlos_threshold_sharp {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {x a : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (ha0 : 0 < a) (ha : a < orderedPropTilingThreshold H x) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∃ (k m : ℕ) (_ : 2 ≤ k) (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
        (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
        (e : Fin (∑ i : Fin k, sizes (σ i)) ≃o Fin n),
        1 ≤ m ∧ (∀ i : Fin k, 0 < sizes i) ∧ sizes ⟨0, by omega⟩ ≤ m ∧
        (∀ i : Fin k, i ≠ ⟨0, by omega⟩ → sizes i = m) ∧ ∑ i : Fin k, sizes i = n ∧
        (∀ u v, (orderedCompleteMultipartite (fun i ↦ sizes (σ i))).Adj u v ↔
          G.Adj (e u) (e v)) ∧
        a * (n : ℝ) < (G.minDegree : ℝ) ∧
        (G.minDegree : ℝ) < orderedPropTilingThreshold H x * (n : ℝ) ∧
        ¬ H.HasPropOrderedTiling G x := by
  classical
  set f := orderedPropTilingThreshold H x; set cx := orderedPropCriticalChromaticNumber H x
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hcx_pos : 0 < cx := by
    linarith [intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ hx0 hx1.le]
  have hfa_pos : 0 < f - a := sub_pos.mpr ha
  refine ⟨⌈1 / (f - a)⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_gt_inv : 1 / (f - a) < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hn)
  have hfan_gt1 : 1 < (f - a) * (n : ℝ) := (div_lt_iff₀' hfa_pos).mp hn_gt_inv
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_gt_inv
  set m : ℕ := ⌊(n : ℝ) / cx⌋₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt : (n : ℝ) / cx < (m : ℝ) := by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ (n : ℝ) / cx + 1 := by
    dsimp only [m]; push_cast; linarith [Nat.floor_le (div_nonneg hn_pos_r.le hcx_pos.le)]
  have hfn : f * (n : ℝ) = (n : ℝ) - (n : ℝ) / cx := by
    change (1 - 1 / cx) * (n : ℝ) = _; field_simp [hcx_pos.ne']
  have han_lt_nm : a * (n : ℝ) < (n : ℝ) - (m : ℝ) := by linarith
  have hm_lt_n : m < n := by
    exact_mod_cast (show (m : ℝ) < (n : ℝ) by linarith [mul_pos ha0 hn_pos_r])
  suffices hshape : ∃ (k : ℕ) (hk : 2 ≤ k) (sizes : Fin k → ℕ),
      (∀ i : Fin k, 0 < sizes i) ∧ sizes ⟨0, by omega⟩ ≤ m ∧
      (∀ i : Fin k, i ≠ ⟨0, by omega⟩ → sizes i = m) ∧ ∑ i : Fin k, sizes i = n by
    obtain ⟨k, hk, sizes, hpos, h0_le, hrest, hsum⟩ := hshape
    have hcr_eq :
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber =
          (n : ℝ) / (m : ℝ) := by
      rw [criticalChromaticNumber_completeMultipartite_bottlegraph hk ⟨0, by omega⟩ sizes hm1
        (hpos _) h0_le hrest]; congr 1; exact_mod_cast hsum
    have hnot_bot : ¬ IsXBottlegraph H x sizes := fun hb ↦ by
      have hle := orderedPropCriticalChromaticNumber_le_of_isXBottlegraph hχ hx0 hb
      rw [hcr_eq] at hle
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have : (m : ℝ) ≤ (n : ℝ) / cx :=
        (le_div_iff₀ hcx_pos).mpr (by linarith [(le_div_iff₀ hm_pos_r).mp hle])
      linarith
    have hnot_all : ¬ ∀ σ : Equiv.Perm (Fin k),
        H.HasPropOrderedTiling (orderedCompleteMultipartite (fun i ↦ sizes (σ i))) x :=
      fun hall ↦ hnot_bot (isXBottlegraph_iff.mpr
        ⟨by omega, hpos, ⟨m, ⟨0, by omega⟩, h0_le, hrest⟩, hall⟩)
    push Not at hnot_all; obtain ⟨σ, hσ_not⟩ := hnot_all
    have hsum_σ : ∑ i : Fin k, sizes (σ i) = n :=
      (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).trans hsum
    let e : Fin (∑ i : Fin k, sizes (σ i)) ≃o Fin n := Fin.castOrderIso hsum_σ
    let G₀ := orderedCompleteMultipartite (fun i ↦ sizes (σ i))
    let G : SimpleGraph (Fin n) := G₀.map e.toEquiv
    have hsup : Finset.univ.sup (fun i : Fin k ↦ sizes (σ i)) = m := le_antisymm
      (Finset.sup_le fun i _ ↦ by
        by_cases hi : σ i = ⟨0, by omega⟩
        · rw [hi]; exact h0_le
        · rw [hrest (σ i) hi])
      (by
        let j₁ : Fin k := σ.symm ⟨1, by omega⟩
        have hj₁ : σ j₁ ≠ ⟨0, by omega⟩ := by
          simp only [j₁, Equiv.apply_symm_apply, ne_eq, Fin.ext_iff]; omega
        exact (hrest (σ j₁) hj₁) ▸ Finset.le_sup (f := fun i : Fin k ↦ sizes (σ i)) (mem_univ j₁))
    have hdeg_cast : (G.minDegree : ℝ) = (n : ℝ) - (m : ℝ) := by
      have hdeg_eq : G.minDegree = n - m := by
        rw [SimpleGraph.Iso.minDegree_eq (SimpleGraph.Iso.map e.toEquiv G₀).symm,
          minDegree_orderedCompleteMultipartite (by omega) (fun i ↦ hpos (σ i)), hsum_σ, hsup]
      rw [hdeg_eq, Nat.cast_sub hm_lt_n.le]
    exact ⟨k, m, hk, sizes, σ, G, inferInstance, e, hm1, hpos, h0_le, hrest, hsum,
      fun u v ↦ (SimpleGraph.Iso.map e.toEquiv G₀).map_rel_iff.symm, by linarith, by linarith,
      fun htil ↦ hσ_not ((hasPropOrderedTiling_map_orderIso_iff_loc e).mp htil)⟩
  set q : ℕ := n / m; set rem : ℕ := n % m
  have hdiv_mod : q * m + rem = n := Nat.div_add_mod' n m
  by_cases hrem0 : rem = 0
  · have hqm : q * m = n := by omega
    have hq2 : 2 ≤ q := by_contra fun hlt ↦ by
      have : q * m ≤ m := by simpa using Nat.mul_le_mul_right m (show q ≤ 1 by omega)
      omega
    exact ⟨q, hq2, fun _ ↦ m, fun _ ↦ hm1, le_rfl, fun _ _ ↦ rfl, by simp [hqm]⟩
  · have hrem_lt : rem < m := Nat.mod_lt n hm1
    have hq1 : 1 ≤ q := Nat.div_pos hm_lt_n.le hm1
    let sizes : Fin (q + 1) → ℕ := fun i ↦ if i = 0 then rem else m
    refine ⟨q + 1, by omega, sizes, fun i ↦ by dsimp only [sizes]; split_ifs <;> omega,
      by simp [sizes, hrem_lt.le], fun i hi ↦ by have hi0 : i ≠ 0 := hi; simp [sizes, hi0], ?_⟩
    rw [Fin.sum_univ_succ]; simp only [sizes, ↓reduceIte, Fin.succ_ne_zero, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]; omega

end OrderedKomlosAndSharpness

/-! ### 3. Linear threshold for `χ_<(H) = 2` (Proposition 13.1) -/

section BipartiteLinear

private lemma alphaPlus_mem_loc {h : ℕ} (H : SimpleGraph (Fin h)) :
    alphaPlus H ≤ h ∧ H.IsIndepSet {u : Fin h | u.1 < alphaPlus H} :=
  Nat.sSup_mem (s := {t : ℕ | t ≤ h ∧ H.IsIndepSet {u : Fin h | u.1 < t}})
    ⟨0, Nat.zero_le h, fun _ hu _ _ ↦ absurd hu (by simp)⟩ ⟨h, fun _ ht ↦ ht.1⟩

private lemma le_alphaPlus_of_isIndepSet_loc {h t : ℕ} {H : SimpleGraph (Fin h)} (ht : t ≤ h)
    (hind : H.IsIndepSet {u : Fin h | u.1 < t}) : t ≤ alphaPlus H :=
  le_csSup ⟨h, fun _ ht' ↦ ht'.1⟩ ⟨ht, hind⟩

private lemma le_alphaMinus_of_isIndepSet_loc {h t : ℕ} {H : SimpleGraph (Fin h)} (ht : t ≤ h)
    (hind : H.IsIndepSet {u : Fin h | h - t ≤ u.1}) : t ≤ alphaMinus H :=
  le_csSup ⟨h, fun _ ht' ↦ ht'.1⟩ ⟨ht, hind⟩

private lemma alphaMinus_eq_alphaPlus_reverse_loc {h : ℕ} (H : SimpleGraph (Fin h)) :
    alphaMinus H = alphaPlus (reverseOrderedGraph H) := by
  rw [alphaMinus_def, alphaPlus_def]; congr 1; ext t
  refine and_congr_right fun _ ↦ ⟨fun hind u hu v hv _ hadj ↦ ?_,
    fun hind u hu v hv _ hadj ↦ ?_⟩
  · change u.1 < t at hu; change v.1 < t at hv
    exact hind (show h - t ≤ u.rev.1 by simp only [Fin.val_rev]; omega)
      (show h - t ≤ v.rev.1 by simp only [Fin.val_rev]; omega)
      (Fin.rev_inj.ne.mpr hadj.ne) (by simpa using hadj)
  · change h - t ≤ u.1 at hu; change h - t ≤ v.1 at hv
    exact hind (show u.rev.1 < t by simp only [Fin.val_rev]; omega)
      (show v.rev.1 < t by simp only [Fin.val_rev]; omega)
      (Fin.rev_inj.ne.mpr hadj.ne) (by simpa using hadj)

private lemma card_filter_lt_eq_loc {h t : ℕ} (ht : t ≤ h) :
    #(univ.filter fun u : Fin h ↦ u.1 < t) = t := by
  have himg : univ.image (Fin.castLE ht) = univ.filter fun v : Fin h ↦ v.1 < t := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.isLt, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩⟩
  rw [← himg, card_image_of_injective _ (Fin.castLE_injective ht), card_univ, Fintype.card_fin]

private lemma downward_closed_eq_lt_card {h : ℕ} {P : Fin h → Prop} [DecidablePred P]
    (hdown : ∀ {a b : Fin h}, a ≤ b → P b → P a) (u : Fin h) :
    P u ↔ u.1 < #(univ.filter P) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by_contra fun hnu ↦ ?_⟩
  · have hu1 : u.1 + 1 ≤ h := u.isLt
    have hle : u.1 + 1 ≤ #(univ.filter P) := by
      rw [← card_filter_lt_eq_loc hu1]
      exact card_le_card fun w hw ↦
        mem_filter.mpr ⟨mem_univ w, hdown (Nat.lt_succ_iff.mp (mem_filter.mp hw).2) hu⟩
    omega
  · have hle : #(univ.filter P) ≤ u.1 := by
      rw [← card_filter_lt_eq_loc u.isLt.le]
      exact card_le_card fun w hw ↦ mem_filter.mpr
        ⟨mem_univ w, not_le.mp fun hge ↦ hnu (hdown hge (mem_filter.mp hw).2)⟩
    omega

private lemma bipartite_alpha_structure {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : H.intervalChromaticNumber = 2) :
    1 ≤ alphaPlus H ∧ alphaPlus H < h ∧ 1 ≤ alphaMinus H ∧ alphaMinus H < h ∧
    h ≤ alphaPlus H + alphaMinus H ∧
    (∀ ⦃u v : Fin h⦄, u < v → H.Adj u v → u.1 < h - alphaMinus H ∧ alphaPlus H ≤ v.1) := by
  have hh2 : 2 ≤ h := by
    have := hχ.symm.le.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
    omega
  have htail_indep : ∀ {H' : SimpleGraph (Fin h)}, H'.intervalChromaticNumber = 2 →
      1 ≤ alphaPlus H' ∧ alphaPlus H' < h ∧ H'.IsIndepSet {u : Fin h | alphaPlus H' ≤ u.1} := by
    intro H' hχ'
    have h1 : 1 ≤ alphaPlus H' := le_alphaPlus_of_isIndepSet_loc (by omega)
      fun u hu v hv hne _ ↦ hne (Fin.ext (by change u.1 < 1 at hu; change v.1 < 1 at hv; omega))
    have hlt : alphaPlus H' < h := by_contra fun hge ↦ by
      obtain ⟨u, v, hadj⟩ := two_le_intervalChromaticNumber_iff.mp hχ'.symm.le
      exact (alphaPlus_mem_loc H').2 (u.isLt.trans_le (Nat.le_of_not_lt hge))
        (v.isLt.trans_le (Nat.le_of_not_lt hge)) hadj.ne hadj
    obtain ⟨c₀, hc₀⟩ := (exists_isMonotoneIntervalColoring_intervalChromaticNumber H')
    let c : Fin h → Fin 2 := fun u ↦ Fin.cast hχ' (c₀ u)
    have hc : H'.IsMonotoneIntervalColoring c :=
      ⟨fun _ _ huv ↦ (isMonotoneIntervalColoring_iff.mp hc₀).1 huv,
        fun _ _ hadj hEq ↦ (isMonotoneIntervalColoring_iff.mp hc₀).2 hadj
          (Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) hEq))⟩
    let P : Fin h → Prop := fun u ↦ (c u : ℕ) = 0
    have hiff := downward_closed_eq_lt_card (P := P)
      (fun hab hb ↦ Nat.eq_zero_of_le_zero (hb ▸ (isMonotoneIntervalColoring_iff.mp hc).1 hab))
    have ht_le : #(univ.filter P) ≤ alphaPlus H' :=
      le_alphaPlus_of_isIndepSet_loc ((card_le_univ _).trans_eq (Fintype.card_fin h))
        fun u hu v hv _ hadj ↦ (isMonotoneIntervalColoring_iff.mp hc).2 hadj
          (Fin.ext (((hiff u).mpr hu).trans ((hiff v).mpr hv).symm))
    refine ⟨h1, hlt, fun u hu v hv _ hadj ↦
      (isMonotoneIntervalColoring_iff.mp hc).2 hadj (Fin.ext ?_)⟩
    have hu0 : ¬ P u := fun hpu ↦ not_lt.mpr (ht_le.trans hu) ((hiff u).mp hpu)
    have hv0 : ¬ P v := fun hpv ↦ not_lt.mpr (ht_le.trans hv) ((hiff v).mp hpv)
    have := (c u).isLt; have := (c v).isLt; dsimp only [P] at hu0 hv0; omega
  obtain ⟨h1p, hltp, _⟩ := htail_indep hχ
  obtain ⟨h1m, hltm, htailm⟩ := htail_indep (H' := reverseOrderedGraph H)
    (by rw [intervalChromaticNumber_reverseOrderedGraph, hχ])
  rw [← alphaMinus_eq_alphaPlus_reverse_loc] at h1m hltm htailm
  have hpref_minus : H.IsIndepSet {u : Fin h | u.1 < h - alphaMinus H} :=
    fun u hu v hv hne hadj ↦ htailm
      (show alphaMinus H ≤ u.rev.1 by
        change u.1 < h - alphaMinus H at hu; simp only [Fin.val_rev]; omega)
      (show alphaMinus H ≤ v.rev.1 by
        change v.1 < h - alphaMinus H at hv; simp only [Fin.val_rev]; omega)
      (Fin.rev_inj.ne.mpr hne) (by simpa using hadj)
  have hsum_ge : h ≤ alphaPlus H + alphaMinus H := by
    have := le_alphaPlus_of_isIndepSet_loc (Nat.sub_le h _) hpref_minus; omega
  have hsuff_minus : H.IsIndepSet {u : Fin h | h - alphaMinus H ≤ u.1} := by
    have hm_mem := alphaPlus_mem_loc (reverseOrderedGraph H)
    rw [← alphaMinus_eq_alphaPlus_reverse_loc] at hm_mem
    exact fun u hu v hv hne hadj ↦ hm_mem.2
      (show u.rev.1 < alphaMinus H by
        change h - alphaMinus H ≤ u.1 at hu; simp only [Fin.val_rev]; omega)
      (show v.rev.1 < alphaMinus H by
        change h - alphaMinus H ≤ v.1 at hv; simp only [Fin.val_rev]; omega)
      (Fin.rev_inj.ne.mpr hne) (by simpa using hadj)
  refine ⟨h1p, hltp, h1m, hltm, hsum_ge, fun u v huv hadj ↦ ⟨by_contra fun hge ↦
    hsuff_minus (Nat.le_of_not_lt hge) ((Nat.le_of_not_lt hge).trans huv.le) hadj.ne hadj,
    by_contra fun hlt ↦ (alphaPlus_mem_loc H).2
      (lt_trans (show u.1 < v.1 from huv) (Nat.lt_of_not_ge hlt))
      (Nat.lt_of_not_ge hlt) hadj.ne hadj⟩⟩

private def bipartitePadGraph (h' d₁ m_mid : ℕ) : SimpleGraph (Fin h') where
  Adj u v := u ≠ v ∧ ((u.1 < d₁ ∧ m_mid ≤ v.1) ∨ (v.1 < d₁ ∧ m_mid ≤ u.1))
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private lemma bipartitePadGraph_properties {h' d₁ m_mid : ℕ}
    (hd₁ : 1 ≤ d₁) (hdmid : d₁ ≤ m_mid) (hmid_lt : m_mid < h') :
    (bipartitePadGraph h' d₁ m_mid).intervalChromaticNumber = 2 ∧
    alphaMin (bipartitePadGraph h' d₁ m_mid) = min m_mid (h' - d₁) := by
  set H' := bipartitePadGraph h' d₁ m_mid
  have hadj0 : H'.Adj ⟨0, by omega⟩ ⟨m_mid, hmid_lt⟩ :=
    ⟨Fin.ne_of_val_ne (by dsimp only; omega), Or.inl ⟨hd₁, le_rfl⟩⟩
  have hcol : H'.IsMonotoneIntervalColoring
      (fun w : Fin h' ↦ if w.1 < d₁ then (0 : Fin 2) else 1) := by
    refine isMonotoneIntervalColoring_iff.mpr ⟨fun u v huv ↦ ?_, fun u v hadj hEq ↦ ?_⟩
    · have : u.1 ≤ v.1 := huv
      by_cases hu : u.1 < d₁ <;> by_cases hv : v.1 < d₁ <;> simp [hu, hv]; omega
    · rcases hadj.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · simp [hu, show ¬ v.1 < d₁ by omega] at hEq
      · simp [hv, show ¬ u.1 < d₁ by omega] at hEq
  have hχ_eq : H'.intervalChromaticNumber = 2 :=
    le_antisymm (intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring.mpr ⟨_, hcol⟩)
      (two_le_intervalChromaticNumber_iff.mpr ⟨_, _, hadj0⟩)
  have hαp : alphaPlus H' = m_mid := le_antisymm
    (by_contra fun hgt ↦ (alphaPlus_mem_loc H').2 (show 0 < alphaPlus H' by omega)
      (show m_mid < alphaPlus H' by omega) hadj0.1 hadj0)
    (le_alphaPlus_of_isIndepSet_loc hmid_lt.le fun u hu v hv _ hadj ↦ by
      change u.1 < m_mid at hu; change v.1 < m_mid at hv
      rcases hadj.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
  have hαm : alphaMinus H' = h' - d₁ := le_antisymm
    (by_contra fun hgt ↦ by
      have hm_mem := alphaPlus_mem_loc (reverseOrderedGraph H')
      rw [← alphaMinus_eq_alphaPlus_reverse_loc] at hm_mem
      let u₀ : Fin h' := ⟨d₁ - 1, by omega⟩; let v₀ : Fin h' := ⟨m_mid, hmid_lt⟩
      have hadj_uv : H'.Adj u₀ v₀ :=
        ⟨Fin.ne_of_val_ne (by dsimp [u₀, v₀]; omega), Or.inl ⟨by dsimp [u₀]; omega, le_rfl⟩⟩
      exact hm_mem.2 (show u₀.rev.1 < alphaMinus H' by simp only [u₀, Fin.val_rev]; omega)
        (show v₀.rev.1 < alphaMinus H' by simp only [v₀, Fin.val_rev]; omega)
        (Fin.rev_inj.ne.mpr hadj_uv.ne) (by simpa using hadj_uv))
    (le_alphaMinus_of_isIndepSet_loc (Nat.sub_le h' d₁) fun u hu v hv _ hadj ↦ by
      change h' - (h' - d₁) ≤ u.1 at hu; change h' - (h' - d₁) ≤ v.1 at hv
      rcases hadj.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
  exact ⟨hχ_eq, by rw [alphaMin_def, hαp, hαm]⟩

private lemma orderedPropTilingThreshold_le_bipartite {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : H.intervalChromaticNumber = 2) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    orderedPropTilingThreshold H x ≤ x * ((h : ℝ) - (alphaMin H : ℝ)) / (h : ℝ) := by
  obtain ⟨h1p, hltp, h1m, hltm, hsum_ge, hadj_str⟩ := bipartite_alpha_structure hχ
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  suffices hmul_le : orderedPropTilingThreshold H x * (h : ℝ) ≤ x * ((h : ℝ) - (alphaMin H : ℝ)) by
    rwa [le_div_iff₀ hh_pos]
  refine le_of_forall_nat_ge_add_div (C := orderedPropTilingThreshold H x * x) 2 fun N hN2 ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨s₁, hs₁_def⟩ : ∃ s, s = h - alphaMinus H := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂_def⟩ : ∃ s, s = alphaPlus H + alphaMinus H - h := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃_def⟩ : ∃ s, s = h - alphaPlus H := ⟨_, rfl⟩
  have hs_sum : s₁ + s₂ + s₃ = h := by omega
  obtain ⟨d₃, hd₃_def⟩ : ∃ d, d = ⌊(1 - x) * (N : ℝ) * (h : ℝ) / x⌋₊ := ⟨_, rfl⟩
  let d₁ := N * s₁; let d₂ := N * s₂; let d₄ := N * s₃
  let m_mid := d₁ + d₂ + d₃; let h' := m_mid + d₄
  have hh'_eq : h' = N * h + d₃ := by
    have : N * s₁ + N * s₂ + N * s₃ = N * (s₁ + s₂ + s₃) := by ring
    rw [hs_sum] at this; dsimp only [h', m_mid, d₁, d₂, d₄]; omega
  let H' := bipartitePadGraph h' d₁ m_mid
  have hd₁_pos : 1 ≤ d₁ := Nat.mul_pos (by omega) (by omega)
  have hd₄_pos : 1 ≤ d₄ := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hχ', hα_H'⟩ := bipartitePadGraph_properties (h' := h') (d₁ := d₁) (m_mid := m_mid)
    hd₁_pos (by dsimp only [m_mid]; omega) (by dsimp only [h']; omega)
  have hα_H'_eq : alphaMin H' = h' - N * (h - alphaMin H) := by
    rw [hα_H', alphaMin_def]
    have hd₁_eq : h' - d₁ = d₂ + d₃ + d₄ := by dsimp only [h', m_mid]; omega
    rw [hd₁_eq]
    rcases le_total (alphaPlus H) (alphaMinus H) with hle | hle
    · have : d₁ ≤ d₄ := Nat.mul_le_mul_left N (by omega)
      rw [min_eq_left hle, min_eq_left (by dsimp only [m_mid]; omega), ← hs₃_def]
      change m_mid = h' - d₄; dsimp only [h']; omega
    · have : d₄ ≤ d₁ := Nat.mul_le_mul_left N (by omega)
      rw [min_eq_right hle, min_eq_right (by dsimp only [m_mid]; omega), ← hs₁_def]
      exact hd₁_eq.symm
  let embVal (j : Fin N) (u : Fin h) : ℕ :=
    if u.1 < s₁ then j.1 * s₁ + u.1
    else if u.1 < alphaPlus H then d₁ + (j.1 * s₂ + (u.1 - s₁))
    else m_mid + (j.1 * s₃ + (u.1 - alphaPlus H))
  have hemb_reg : ∀ (j : Fin N) (u : Fin h),
      (u.1 < s₁ → embVal j u < d₁) ∧
      (¬ u.1 < s₁ → u.1 < alphaPlus H → d₁ ≤ embVal j u ∧ embVal j u < d₁ + d₂) ∧
      (¬ u.1 < alphaPlus H → m_mid ≤ embVal j u ∧ embVal j u < h') := fun j u ↦ by
    have hj₁ : j.1 * s₁ + s₁ ≤ d₁ := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right s₁ j.isLt
    have hj₂ : j.1 * s₂ + s₂ ≤ d₂ := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right s₂ j.isLt
    have hj₃ : j.1 * s₃ + s₃ ≤ d₄ := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right s₃ j.isLt
    refine ⟨fun h1 ↦ by dsimp only [embVal]; split_ifs; omega,
      fun h1 h2 ↦ by
        have : u.1 - s₁ < s₂ := by omega
        dsimp only [embVal]; split_ifs; exact ⟨by omega, by omega⟩,
      fun h2 ↦ by
        have h1 : ¬ u.1 < s₁ := by omega
        have : u.1 - alphaPlus H < s₃ := by have := u.isLt; omega
        dsimp only [embVal]; split_ifs; exact ⟨by omega, by dsimp only [h']; omega⟩⟩
  have hemb_lt : ∀ (j : Fin N) (u : Fin h), embVal j u < h' := fun j u ↦ by
    have hr := hemb_reg j u
    by_cases h1 : u.1 < s₁
    · exact (hr.1 h1).trans_le (by dsimp only [h', m_mid]; omega)
    · by_cases h2 : u.1 < alphaPlus H
      · exact (hr.2.1 h1 h2).2.trans_le (by dsimp only [h', m_mid]; omega)
      · exact (hr.2.2 h2).2
  let copyH : Fin N → OrderedCopy H H' := fun j ↦
    OrderedCopy.ofStrictMono (fun u ↦ ⟨embVal j u, hemb_lt j u⟩)
      (fun u v huv ↦ by
        have huv_val : u.1 < v.1 := huv
        have hru := hemb_reg j u; have hrv := hemb_reg j v
        rw [Fin.lt_def]; dsimp only
        by_cases hu1 : u.1 < s₁
        · by_cases hv1 : v.1 < s₁
          · dsimp only [embVal]; split_ifs; omega
          · by_cases hv2 : v.1 < alphaPlus H
            · exact lt_of_lt_of_le (hru.1 hu1) (hrv.2.1 hv1 hv2).1
            · exact lt_of_lt_of_le (hru.1 hu1)
                (by have := (hrv.2.2 hv2).1; dsimp only [m_mid] at this; omega)
        · have hv1 : ¬ v.1 < s₁ := by omega
          by_cases hu2 : u.1 < alphaPlus H
          · by_cases hv2 : v.1 < alphaPlus H
            · dsimp only [embVal]; split_ifs; omega
            · exact lt_of_lt_of_le (hru.2.1 hu1 hu2).2
                (by have := (hrv.2.2 hv2).1; dsimp only [m_mid] at this; omega)
          · have hv2 : ¬ v.1 < alphaPlus H := by omega
            dsimp only [embVal]; split_ifs; omega)
      (fun {u v} hadj ↦ by
        rcases lt_or_gt_of_ne hadj.ne with huv | hvu
        · obtain ⟨hu_lt, hv_ge⟩ := hadj_str huv hadj; rw [← hs₁_def] at hu_lt
          have h1 := (hemb_reg j u).1 hu_lt; have h2 := (hemb_reg j v).2.2 (not_lt.mpr hv_ge)
          exact ⟨Fin.ne_of_val_ne (by dsimp only; dsimp only [m_mid] at h2; omega),
            Or.inl ⟨h1, h2.1⟩⟩
        · obtain ⟨hv_lt, hu_ge⟩ := hadj_str hvu hadj.symm; rw [← hs₁_def] at hv_lt
          have h1 := (hemb_reg j v).1 hv_lt; have h2 := (hemb_reg j u).2.2 (not_lt.mpr hu_ge)
          exact ⟨Fin.ne_of_val_ne (by dsimp only; dsimp only [m_mid] at h2; omega),
            Or.inr ⟨h1, h2.1⟩⟩)
  let blk : Fin N → Finset (Fin h') := fun j ↦ univ.image (copyH j)
  have hblk_disj : Pairwise fun j₁ j₂ : Fin N ↦ Disjoint (blk j₁) (blk j₂) :=
    fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rcases mem_image.mp hw₁ with ⟨u₁, -, rfl⟩; rcases mem_image.mp hw₂ with ⟨u₂, -, hEq⟩
      have hv : embVal j₂ u₂ = embVal j₁ u₁ := congrArg Fin.val hEq
      have hr₁ := hemb_reg j₁ u₁; have hr₂ := hemb_reg j₂ u₂
      have same_j : ∀ (s r₁ r₂ : ℕ), r₁ < s → r₂ < s → j₂.1 * s + r₂ = j₁.1 * s + r₁ → False := by
        intro s r₁ r₂ h1 h2 heq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have : j₁.1 * s + s ≤ j₂.1 * s := by
            rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right s hlt
          omega
        · have : j₂.1 * s + s ≤ j₁.1 * s := by
            rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right s hlt
          omega
      by_cases ha₁ : u₁.1 < s₁ <;> by_cases ha₂ : u₂.1 < s₁
      · dsimp only [embVal] at hv; split_ifs at hv; exact same_j s₁ u₁.1 u₂.1 ha₁ ha₂ hv
      · have hlt₁ := hr₁.1 ha₁
        by_cases hb₂ : u₂.1 < alphaPlus H
        · have := (hr₂.2.1 ha₂ hb₂).1; omega
        · have := (hr₂.2.2 hb₂).1; dsimp only [m_mid] at this; omega
      · have hlt₂ := hr₂.1 ha₂
        by_cases hb₁ : u₁.1 < alphaPlus H
        · have := (hr₁.2.1 ha₁ hb₁).1; omega
        · have := (hr₁.2.2 hb₁).1; dsimp only [m_mid] at this; omega
      · by_cases hb₁ : u₁.1 < alphaPlus H <;> by_cases hb₂ : u₂.1 < alphaPlus H
        · dsimp only [embVal] at hv; split_ifs at hv
          exact same_j s₂ (u₁.1 - s₁) (u₂.1 - s₁) (by omega) (by omega) (by omega)
        · have := (hr₁.2.1 ha₁ hb₁).2; have := (hr₂.2.2 hb₂).1; dsimp only [m_mid] at *; omega
        · have := (hr₂.2.1 ha₂ hb₂).2; have := (hr₁.2.2 hb₁).1; dsimp only [m_mid] at *; omega
        · dsimp only [embVal] at hv; split_ifs at hv
          exact same_j s₃ (u₁.1 - alphaPlus H) (u₂.1 - alphaPlus H)
            (by have := u₁.isLt; omega) (by have := u₂.isLt; omega) (by omega)
  have htil_H' : H.HasPropOrderedTiling H' x := by
    refine hasPropOrderedTiling_iff.mpr ⟨univ.image blk,
      isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
    · rcases mem_image.mp hA with ⟨j₁, -, rfl⟩; rcases mem_image.mp hB with ⟨j₂, -, rfl⟩
      exact hblk_disj fun hEq ↦ hne (congrArg blk hEq)
    · rcases mem_image.mp hA with ⟨j, -, rfl⟩
      exact spansOrderedCopy_iff.mpr ⟨copyH j, by ext w; simp [blk]⟩
    · have hbi : (univ.image blk).biUnion id = univ.biUnion blk := by ext w; simp
      have hcard : ∀ j : Fin N, #(blk j) = h := fun j ↦ by
        rw [card_image_of_injective _ (copyH j).injective, card_univ, Fintype.card_fin]
      rw [Fintype.card_fin, hbi, card_biUnion (fun _ _ _ _ hne ↦ hblk_disj hne)]
      simp_rw [hcard]; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hh'_eq]
      push_cast
      have hd₃_le : (d₃ : ℝ) ≤ (1 - x) * (N : ℝ) * (h : ℝ) / x := by
        rw [hd₃_def]; exact Nat.floor_le (by have := sub_pos.mpr hx1; positivity)
      linarith [(le_div_iff₀ hx0).mp hd₃_le]
  have hthresh_le := orderedPropTilingThreshold_le_of_hasPropOrderedTiling
    hχ.symm.le hχ'.symm.le hx0 hx1.le htil_H'
  rw [orderedCriticalChromaticNumber_eq_of_intervalChromaticNumber_eq_two hχ'] at hthresh_le
  have hα_le_h : alphaMin H ≤ h := (min_le_left _ _).trans hltp.le
  have hsub_le_h' : N * (h - alphaMin H) ≤ h' := by
    have := Nat.mul_le_mul_left N (Nat.sub_le h (alphaMin H)); omega
  have hh'_pos : (0 : ℝ) < (h' : ℝ) := by exact_mod_cast (show 0 < h' by dsimp only [h']; omega)
  have hsimp_H' : 1 - 1 / ((h' : ℝ) / (alphaMin H' : ℝ)) =
      (N : ℝ) * ((h : ℝ) - (alphaMin H : ℝ)) / (h' : ℝ) := by
    rw [hα_H'_eq, Nat.cast_sub hsub_le_h', Nat.cast_mul, Nat.cast_sub hα_le_h]
    field_simp [hh'_pos.ne']; ring
  rw [hsimp_H'] at hthresh_le
  have hh'_gt : (N : ℝ) * (h : ℝ) / x - 1 < (h' : ℝ) := by
    have hd₃_gt : (1 - x) * (N : ℝ) * (h : ℝ) / x - 1 < (d₃ : ℝ) := by
      rw [hd₃_def]; exact Nat.sub_one_lt_floor _
    have hid : (N : ℝ) * (h : ℝ) + (1 - x) * (N : ℝ) * (h : ℝ) / x =
        (N : ℝ) * (h : ℝ) / x := by field_simp [hx0.ne']; ring
    rw [hh'_eq]; push_cast; linarith
  have hf_nn := orderedPropTilingThreshold_nonneg hχ.symm.le hx0 hx1.le
  have hmul1 : orderedPropTilingThreshold H x * ((N : ℝ) * (h : ℝ) / x - 1) ≤
      (N : ℝ) * ((h : ℝ) - (alphaMin H : ℝ)) :=
    (mul_le_mul_of_nonneg_left hh'_gt.le hf_nn).trans ((le_div_iff₀ hh'_pos).mp hthresh_le)
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (div_pos hx0 hN_pos).le
  have hid1 : orderedPropTilingThreshold H x * ((N : ℝ) * (h : ℝ) / x - 1) * (x / (N : ℝ)) =
      orderedPropTilingThreshold H x * (h : ℝ) -
        orderedPropTilingThreshold H x * x / (N : ℝ) := by field_simp [hx0.ne', hN_pos.ne']
  have hid2 : (N : ℝ) * ((h : ℝ) - (alphaMin H : ℝ)) * (x / (N : ℝ)) =
      x * ((h : ℝ) - (alphaMin H : ℝ)) := by field_simp [hN_pos.ne']
  linarith

private def bipartiteSplitGraph (n u_sz : ℕ) : SimpleGraph (Fin n) where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧ (u_sz ≤ w₁.1 ∨ u_sz ≤ w₂.1)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelBipartiteSplitGraph (n u_sz : ℕ) :
    DecidableRel (bipartiteSplitGraph n u_sz).Adj :=
  fun _ _ ↦ by dsimp only [bipartiteSplitGraph]; exact inferInstance

private lemma minDegree_bipartiteSplitGraph {n u_sz : ℕ} (hu : 1 ≤ u_sz) (hun : u_sz < n) :
    (bipartiteSplitGraph n u_sz).minDegree = n - u_sz := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg_lt : ∀ w : Fin n, w.1 < u_sz → (bipartiteSplitGraph n u_sz).degree w = n - u_sz :=
    fun w hw ↦ by
      have hnf : (bipartiteSplitGraph n u_sz).neighborFinset w =
          (univ.filter fun z : Fin n ↦ z.1 < u_sz)ᶜ := by
        ext z; rw [mem_neighborFinset, mem_compl, mem_filter]
        simp only [mem_univ, true_and, not_lt, bipartiteSplitGraph]
        exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left (by omega),
          fun hz ↦ ⟨Fin.ne_of_val_ne (by omega), Or.inr hz⟩⟩
      rw [← card_neighborFinset_eq_degree, hnf, card_compl, Fintype.card_fin,
        card_filter_lt_eq_loc hun.le]
  have hdeg_ge : ∀ w : Fin n, u_sz ≤ w.1 → (bipartiteSplitGraph n u_sz).degree w = n - 1 :=
    fun w hw ↦ by
      have hnf : (bipartiteSplitGraph n u_sz).neighborFinset w = univ.erase w := by
        ext z; rw [mem_neighborFinset, mem_erase]
        simp only [mem_univ, and_true, bipartiteSplitGraph]
        exact ⟨fun h ↦ h.1.symm, fun hne ↦ ⟨hne.symm, Or.inl hw⟩⟩
      rw [← card_neighborFinset_eq_degree, hnf, card_erase_of_mem (mem_univ w), card_univ,
        Fintype.card_fin]
  refine le_antisymm (((bipartiteSplitGraph n u_sz).minDegree_le_degree ⟨0, by omega⟩).trans_eq
    (hdeg_lt ⟨0, by omega⟩ hu)) ?_
  obtain ⟨w, hmin⟩ := exists_minimal_degree_vertex (bipartiteSplitGraph n u_sz); rw [hmin]
  by_cases hw : w.1 < u_sz
  · rw [hdeg_lt w hw]
  · rw [hdeg_ge w (Nat.le_of_not_lt hw)]; omega

private lemma bipartite_lower_of_alphaPlus {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : H.intervalChromaticNumber = 2) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * ((h : ℝ) - (alphaPlus H : ℝ)) / (h : ℝ) ≤ orderedPropTilingThreshold H x := by
  obtain ⟨h1p, hltp, -, -, -, -⟩ := bipartite_alpha_structure hχ
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  set a := alphaPlus H
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨n₀, hn₀⟩ := ordered_komlos_threshold H hχ.symm.le hx0 hx1 (half_pos hη)
  suffices hmul : x * ((h : ℝ) - (a : ℝ)) ≤
      (orderedPropTilingThreshold H x + η / 2) * (h : ℝ) by
    linarith [(div_le_iff₀ hh_pos).mpr hmul]
  refine le_of_forall_nat_ge_add_div (max n₀ 2)
    (C := (orderedPropTilingThreshold H x + η / 2 + 1) * x) fun N hN_max ↦ ?_
  have hN2 : 2 ≤ N := (le_max_right n₀ 2).trans hN_max
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set c_ceil : ℕ := ⌈(1 - x) / x * (N : ℝ) * (h : ℝ)⌉₊
  set u_sz : ℕ := N * a + c_ceil + 1; set v_sz : ℕ := N * (h - a) - 1
  set n : ℕ := u_sz + v_sz
  have hva_pos : 1 ≤ N * (h - a) := Nat.mul_pos (by omega) (by omega)
  have hn_eq : n = N * h + c_ceil := by
    have : N * a + N * (h - a) = N * h := by rw [← Nat.mul_add]; congr 1; omega
    dsimp [n, u_sz, v_sz]; omega
  have hn_ge_n₀ : n₀ ≤ n := by
    have := (le_max_left n₀ 2).trans hN_max; have := Nat.le_mul_of_pos_right N (by omega : 0 < h)
    omega
  let G := bipartiteSplitGraph n u_sz
  have hv_pos : 1 ≤ v_sz := by
    have : 2 ≤ N * (h - a) := (by omega : 2 ≤ N * 1).trans (Nat.mul_le_mul_left N (by omega))
    dsimp [v_sz]; omega
  have hdeg_G : G.minDegree = v_sz := by
    rw [minDegree_bipartiteSplitGraph (by dsimp [u_sz]; omega) (by dsimp [n]; omega)]
    dsimp [n]; omega
  have hnot_til : ¬ H.HasPropOrderedTiling G x := by
    rintro ⟨ℳ, hℳ, hcov⟩; rw [Fintype.card_fin] at hcov
    have hc_ge : (1 - x) / x * (N : ℝ) * (h : ℝ) ≤ (c_ceil : ℝ) := Nat.le_ceil _
    have hxn_ge : ((N * h : ℕ) : ℝ) ≤ x * (n : ℝ) := by
      rw [hn_eq]; push_cast
      have : x * ((1 - x) / x * (N : ℝ) * (h : ℝ)) = (1 - x) * (N : ℝ) * (h : ℝ) := by
        field_simp [hx0.ne']
      linarith [mul_le_mul_of_nonneg_left hc_ge hx0.le]
    have hN_le_card : N ≤ #ℳ := by
      have hbi_eq : #(ℳ.biUnion id) = #ℳ * h := by simpa using hℳ.card_biUnion
      exact Nat.le_of_mul_le_mul_right
        (by exact_mod_cast (hxn_ge.trans (hbi_eq ▸ hcov))) (by omega)
    obtain ⟨ℳ', hℳ'_sub, hℳ'_card⟩ := exists_subset_card_eq hN_le_card
    have hℳ'_til : H.IsOrderedTiling G ℳ' :=
      isOrderedTiling_iff.mpr ⟨(isOrderedTiling_iff.mp hℳ).1.subset hℳ'_sub,
        fun S hS ↦ (isOrderedTiling_iff.mp hℳ).2 S (hℳ'_sub hS)⟩
    let U : Finset (Fin n) := univ.filter (fun w : Fin n ↦ w.1 < u_sz)
    have hU_card : #U = u_sz := card_filter_lt_eq_loc (by dsimp [n]; omega)
    have hS_inter_le : ∀ S ∈ ℳ', #(S ∩ U) ≤ a := fun S hS ↦ by
      rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ'_til).2 S hS) with ⟨f, hf⟩
      let Q : Finset (Fin h) := univ.filter (fun q : Fin h ↦ (f q).1 < u_sz)
      have hQ_img : Q.image f = S ∩ U := by
        ext w; simp only [Q, U, mem_image, mem_filter, mem_univ, true_and, mem_inter]
        exact ⟨fun ⟨q, hq, hfq⟩ ↦ ⟨mem_coe.mp (hf ▸ ⟨q, hfq⟩), hfq ▸ hq⟩, fun ⟨hwS, hwU⟩ ↦
          let ⟨q, hq⟩ := hf.symm ▸ mem_coe.mpr hwS; ⟨q, hq ▸ hwU, hq⟩⟩
      have hiff := downward_closed_eq_lt_card (P := fun q : Fin h ↦ (f q).1 < u_sz)
        (fun hle hq₂ ↦ lt_of_le_of_lt (f.monotone hle) hq₂)
      rw [← hQ_img, card_image_of_injective _ f.injective]
      exact le_alphaPlus_of_isIndepSet_loc ((card_le_univ Q).trans_eq (Fintype.card_fin h))
        fun q₁ hq₁ q₂ hq₂ _ hadj ↦ by
          have hfq₁ : (f q₁).1 < u_sz := (hiff q₁).mpr hq₁
          have hfq₂ : (f q₂).1 < u_sz := (hiff q₂).mpr hq₂
          rcases (f.map_adj hadj).2 with hge | hge <;> omega
    set C := ℳ'.biUnion id
    have hC_card : #C = N * h := by
      have := hℳ'_til.card_biUnion; rwa [Fintype.card_fin, hℳ'_card] at this
    have hCU_eq : C ∩ U = ℳ'.biUnion (fun S ↦ S ∩ U) := by
      ext w; simp only [C, mem_inter, mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨S, hS, hwS⟩, hwU⟩ ↦ ⟨S, hS, hwS, hwU⟩,
        fun ⟨S, hS, hwS, hwU⟩ ↦ ⟨⟨S, hS, hwS⟩, hwU⟩⟩
    have hCU_disj : (ℳ' : Set (Finset (Fin n))).PairwiseDisjoint (fun S ↦ S ∩ U) :=
      fun S hS T hT hne ↦
        ((isOrderedTiling_iff.mp hℳ'_til).1 hS hT hne).mono inter_subset_left inter_subset_left
    have hCU_le : #(C ∩ U) ≤ N * a := by
      rw [hCU_eq, card_biUnion hCU_disj]
      exact (sum_le_sum hS_inter_le).trans_eq (by rw [sum_const, hℳ'_card, smul_eq_mul])
    have hU_sdiff_le : #(U \ C) ≤ c_ceil := by
      calc #(U \ C) ≤ #(univ \ C) := card_le_card (sdiff_subset_sdiff (subset_univ U) Subset.rfl)
        _ = c_ceil := by
          rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hC_card, hn_eq]
          omega
    have hU_split : u_sz = #(C ∩ U) + #(U \ C) := by
      rw [← hU_card, inter_comm]; exact (card_inter_add_card_sdiff U C).symm
    dsimp [u_sz] at hU_split; omega
  have hdeg_lt : (G.minDegree : ℝ) < (orderedPropTilingThreshold H x + η / 2) * (n : ℝ) :=
    not_le.mp fun hge ↦ hnot_til (hn₀ n hn_ge_n₀ G hge)
  have hn_lt : (n : ℝ) < (N : ℝ) * (h : ℝ) / x + 1 := by
    have hc_lt : (c_ceil : ℝ) < (1 - x) / x * (N : ℝ) * (h : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by have := sub_pos.mpr hx1; positivity)
    have hid : (N : ℝ) * (h : ℝ) + (1 - x) / x * (N : ℝ) * (h : ℝ) =
        (N : ℝ) * (h : ℝ) / x := by field_simp [hx0.ne']; ring
    rw [hn_eq]; push_cast; linarith
  have hdeg_val : (G.minDegree : ℝ) = (N : ℝ) * ((h : ℝ) - (a : ℝ)) - 1 := by
    rw [hdeg_G]; dsimp [v_sz]; rw [Nat.cast_sub hva_pos, Nat.cast_mul, Nat.cast_sub hltp.le]
    norm_num
  have hf_pos : 0 ≤ orderedPropTilingThreshold H x + η / 2 := by
    linarith [orderedPropTilingThreshold_nonneg hχ.symm.le hx0 hx1.le]
  have hstep1 : (N : ℝ) * ((h : ℝ) - (a : ℝ)) - 1 ≤
      (orderedPropTilingThreshold H x + η / 2) * ((N : ℝ) * (h : ℝ) / x + 1) := by
    linarith [mul_le_mul_of_nonneg_left hn_lt.le hf_pos]
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 (div_pos hx0 hN_pos).le
  have hid_l : ((N : ℝ) * ((h : ℝ) - (a : ℝ)) - 1) * (x / (N : ℝ)) =
      x * ((h : ℝ) - (a : ℝ)) - x / (N : ℝ) := by field_simp [hN_pos.ne']
  have hid_r : (orderedPropTilingThreshold H x + η / 2) * ((N : ℝ) * (h : ℝ) / x + 1) *
      (x / (N : ℝ)) = (orderedPropTilingThreshold H x + η / 2) * (h : ℝ) +
        (orderedPropTilingThreshold H x + η / 2) * x / (N : ℝ) := by
    field_simp [hx0.ne', hN_pos.ne']
  have hcomb : (orderedPropTilingThreshold H x + η / 2) * x / (N : ℝ) + x / (N : ℝ) =
      ((orderedPropTilingThreshold H x + η / 2 + 1) * x) / (N : ℝ) := by ring
  linarith

/-- Linear formula for interval `2`-colorable graphs: for every ordered graph `H` on `Fin h`
with `H.intervalChromaticNumber = 2` and every `x ∈ (0, 1]`,
`orderedPropTilingThreshold H x = x * (h - alphaMin H) / h`. -/
theorem orderedPropTilingThreshold_eq_of_intervalChromaticNumber_eq_two {h : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : H.intervalChromaticNumber = 2) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    orderedPropTilingThreshold H x = x * ((h : ℝ) - (alphaMin H : ℝ)) / (h : ℝ) := by
  obtain ⟨_, hltp, _, _, _, -⟩ := bipartite_alpha_structure hχ
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  rcases lt_or_eq_of_le hx1 with hxlt | rfl
  · apply le_antisymm (orderedPropTilingThreshold_le_bipartite hχ hx0 hxlt)
    rw [alphaMin_def]
    rcases le_total (alphaPlus H) (alphaMinus H) with hle | hle
    · rw [min_eq_left hle]; exact bipartite_lower_of_alphaPlus hχ hx0 hxlt
    · rw [min_eq_right hle, alphaMinus_eq_alphaPlus_reverse_loc,
        ← orderedPropTilingThreshold_reverseOrderedGraph H x]
      exact bipartite_lower_of_alphaPlus
        (by rw [intervalChromaticNumber_reverseOrderedGraph, hχ]) hx0 hxlt
  · rw [orderedPropTilingThreshold_one,
      orderedCriticalChromaticNumber_eq_of_intervalChromaticNumber_eq_two hχ]
    field_simp [hh_pos.ne']

end BipartiteLinear

/-! ### 4. Small-proportion linear regime for general `H` (Prop 13.2) -/

section SmallProportionLinear

/-- Cutoff proportion `x_0 := h / ((χ_<(H) - 1) * J + T)` below which
`orderedPropTilingThreshold H x` is linear in `x`. -/
noncomputable def linearThresholdCutoff {h : ℕ} (H : SimpleGraph (Fin h)) : ℝ :=
  (h : ℝ) /
    (((H.intervalChromaticNumber : ℝ) - 1) * (maxMaxClassSize H : ℝ) + (maxMinClassSize H : ℝ))

/-- Definitional unfolding of `linearThresholdCutoff`. -/
theorem linearThresholdCutoff_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    linearThresholdCutoff H =
      (h : ℝ) / (((H.intervalChromaticNumber : ℝ) - 1) * (maxMaxClassSize H : ℝ) +
        (maxMinClassSize H : ℝ)) := by rfl

/-- Positivity `0 < linearThresholdCutoff H` when `2 ≤ H.intervalChromaticNumber`. -/
theorem linearThresholdCutoff_pos {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) : 0 < linearThresholdCutoff H := by
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hT : (1 : ℝ) ≤ (maxMinClassSize H : ℝ) := by
    exact_mod_cast one_le_maxMinClassSize (by omega) H
  have hJ : (0 : ℝ) ≤ (maxMaxClassSize H : ℝ) := Nat.cast_nonneg _
  rw [linearThresholdCutoff_def]
  exact div_pos (by exact_mod_cast (by omega : 0 < h)) (by nlinarith)

/-- Upper bound `linearThresholdCutoff H ≤ 1` when `2 ≤ H.intervalChromaticNumber`. -/
theorem linearThresholdCutoff_le_one {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) : linearThresholdCutoff H ≤ 1 := by
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hT : (1 : ℝ) ≤ (maxMinClassSize H : ℝ) := by
    exact_mod_cast one_le_maxMinClassSize (by omega) H
  have hJ : (0 : ℝ) ≤ (maxMaxClassSize H : ℝ) := Nat.cast_nonneg _
  have hcard := card_le_pred_mul_maxMaxClassSize_add_maxMinClassSize (by omega) H
  have hcast : (h : ℝ) ≤ ((H.intervalChromaticNumber : ℝ) - 1) * (maxMaxClassSize H : ℝ) +
      (maxMinClassSize H : ℝ) := by
    have : (((H.intervalChromaticNumber - 1) * maxMaxClassSize H + maxMinClassSize H : ℕ) : ℝ) =
        ((H.intervalChromaticNumber : ℝ) - 1) * (maxMaxClassSize H : ℝ) +
          (maxMinClassSize H : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ H.intervalChromaticNumber),
        Nat.cast_one]
    rw [← this]; exact_mod_cast hcard
  rwa [linearThresholdCutoff_def, div_le_one (by nlinarith)]

private lemma sum_ite_eq_loc {r : ℕ} (i₀ : Fin r) (a b : ℕ) :
    ∑ i : Fin r, (if i = i₀ then a else b) = a + (r - 1) * b := by
  rw [← add_sum_erase univ (fun i : Fin r ↦ if i = i₀ then a else b) (mem_univ i₀)]
  have hc : ∑ i ∈ univ.erase i₀, (if i = i₀ then a else b) = ∑ _i ∈ univ.erase i₀, b :=
    sum_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1]
  rw [hc, sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, smul_eq_mul]
  simp

/-- Small-`x` linear regime: for every ordered graph `H` on `Fin h` with
`2 ≤ H.intervalChromaticNumber` and every `x ∈ (0, linearThresholdCutoff H]` with `x < 1`,
`orderedPropTilingThreshold H x = 1 - (h - x * maxMinClassSize H) / (h * (χ_<(H) - 1))`. -/
theorem orderedPropTilingThreshold_eq_linear_of_le_cutoff {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {x : ℝ}
    (hx0 : 0 < x) (hxcut : x ≤ linearThresholdCutoff H) (hx1 : x < 1) :
    orderedPropTilingThreshold H x =
      1 - ((h : ℝ) - x * (maxMinClassSize H : ℝ)) /
        ((h : ℝ) * ((H.intervalChromaticNumber : ℝ) - 1)) := by
  classical
  set r := H.intervalChromaticNumber; set T := maxMinClassSize H; set J := maxMaxClassSize H
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hχ
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hT1 : 1 ≤ T := one_le_maxMinClassSize hh1 H
  have hTJ : T ≤ J := maxMinClassSize_le_maxMaxClassSize H
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (hT1.trans hTJ)
  have hden_cut_pos : 0 < ((r : ℝ) - 1) * (J : ℝ) + (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    nlinarith
  have hhx_ge : ((r : ℝ) - 1) * (J : ℝ) + (T : ℝ) ≤ (h : ℝ) / x := by
    rw [linearThresholdCutoff_def, le_div_iff₀ hden_cut_pos] at hxcut
    rw [le_div_iff₀ hx0]; linarith
  have hJ_le_slope : (J : ℝ) ≤ ((h : ℝ) / x - (T : ℝ)) / ((r : ℝ) - 1) := by
    rw [le_div_iff₀ hr1_pos]; linarith
  have hslope_ge1 : 1 ≤ ((h : ℝ) / x - (T : ℝ)) / ((r : ℝ) - 1) := hJ_ge1.trans hJ_le_slope
  have hhxT_nn : 0 ≤ (h : ℝ) / x - (T : ℝ) := by nlinarith
  apply le_antisymm
  · refine le_of_forall_nat_ge_add_div 2 (C := x / (h : ℝ)) fun N hN2 ↦ ?_
    have hN1 : 0 < N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    set m : ℕ := ⌊(N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ))⌋₊
    have hNJ_le_m : N * J ≤ m := Nat.le_floor <| by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hJ_le_slope hN_pos.le).trans_eq (by ring)
    have hNT_le_m : N * T ≤ m := (Nat.mul_le_mul_left N hTJ).trans hNJ_le_m
    have hm1 : 1 ≤ m := (Nat.mul_pos hN1 hT1).trans_le hNT_le_m
    let B_sizes : Fin r → ℕ := fun i ↦ if i = ⟨0, by omega⟩ then N * T else m
    have hB_pos : ∀ i : Fin r, 0 < B_sizes i := fun i ↦ by
      dsimp only [B_sizes]; split_ifs; exacts [Nat.mul_pos hN1 hT1, hm1]
    have hB_sum : ∑ i : Fin r, B_sizes i = N * T + (r - 1) * m :=
      sum_ite_eq_loc ⟨0, by omega⟩ (N * T) m
    have hB_sum_le : ∑ i : Fin r, (B_sizes i : ℝ) ≤ (N : ℝ) * (h : ℝ) / x := by
      have hm_le : (m : ℝ) ≤ (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) :=
        Nat.floor_le (by positivity)
      have hrm : ((r : ℝ) - 1) * (m : ℝ) ≤ (N : ℝ) * ((h : ℝ) / x - (T : ℝ)) :=
        (mul_le_mul_of_nonneg_left hm_le hr1_pos.le).trans_eq (by field_simp [hr1_pos.ne'])
      have hcast_sum : ∑ i : Fin r, (B_sizes i : ℝ) =
          (N : ℝ) * (T : ℝ) + ((r : ℝ) - 1) * (m : ℝ) := by
        rw [← Nat.cast_sum, hB_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      linarith [show (N : ℝ) * (T : ℝ) + (N : ℝ) * ((h : ℝ) / x - (T : ℝ)) =
        (N : ℝ) * (h : ℝ) / x by ring]
    have hB_bot : IsXBottlegraph H x B_sizes := by
      refine isXBottlegraph_iff.mpr ⟨by omega, hB_pos,
        ⟨m, ⟨0, by omega⟩, by simp [B_sizes, hNT_le_m], fun i hi ↦ by simp [B_sizes, hi]⟩,
        fun σ ↦ ?_⟩
      let j₀ : Fin r := σ.symm ⟨0, by omega⟩
      obtain ⟨c, hc, hc_j₀⟩ := exists_isIntervalColoring_card_at_eq_minClassSizeAt H j₀
      have hsz_σ : ∀ j : Fin r, N * #(univ.filter fun u : Fin h ↦ c u = j) ≤ B_sizes (σ j) :=
        fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; rw [Equiv.apply_symm_apply, hc_j₀]; simp only [B_sizes, ↓reduceIte]
            exact Nat.mul_le_mul_left N (minClassSizeAt_le_maxMinClassSize H j₀)
          · have hσj : σ j ≠ ⟨0, by omega⟩ := fun h0 ↦
              hj (σ.injective (h0.trans (Equiv.apply_symm_apply σ _).symm))
            simp only [B_sizes, hσj, ↓reduceIte]
            exact (Nat.mul_le_mul_left N (card_filter_le_maxMaxClassSize hc j)).trans hNJ_le_m
      obtain ⟨ℳ, hℳ_til, hℳ_card⟩ :=
        exists_orderedTiling_orderedCompleteMultipartite_of_isIntervalColoring hc N hsz_σ
      refine hasPropOrderedTiling_iff.mpr ⟨ℳ, hℳ_til, ?_⟩
      rw [Fintype.card_fin, hℳ_card, Nat.cast_mul, Nat.cast_sum]
      have hsum_σ : ∑ j : Fin r, (B_sizes (σ j) : ℝ) = ∑ i : Fin r, (B_sizes i : ℝ) := by
        exact_mod_cast Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      rw [hsum_σ]
      have hx_id : x * ((N : ℝ) * (h : ℝ) / x) = (N : ℝ) * (h : ℝ) := by field_simp [hx0.ne']
      linarith [mul_le_mul_of_nonneg_left hB_sum_le hx0.le]
    have hle_B := orderedPropTilingThreshold_le_of_isXBottlegraph hχ hx0 hx1.le hB_bot
    rw [criticalChromaticNumber_completeMultipartite_bottlegraph hχ ⟨0, by omega⟩ B_sizes hm1
      (hB_pos _) (by simp [B_sizes, hNT_le_m]) (fun i hi ↦ by simp [B_sizes, hi])] at hle_B
    have hsum_pos : 0 < ∑ i : Fin r, (B_sizes i : ℝ) := by
      exact_mod_cast (show 0 < ∑ i : Fin r, B_sizes i by rw [hB_sum]; positivity)
    have hinv_eq : 1 - 1 / ((∑ i : Fin r, (B_sizes i : ℝ)) / (m : ℝ)) =
        1 - (m : ℝ) / (∑ i : Fin r, (B_sizes i : ℝ)) := by field_simp [hsum_pos.ne']
    rw [hinv_eq] at hle_B
    have hm_gt : (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) - 1 < (m : ℝ) :=
      Nat.sub_one_lt_floor _
    have hnum_pos : 0 < (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) - 1 := by
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have := (mul_le_mul_of_nonneg_left hslope_ge1 hN_pos.le).trans_eq
        (by ring : (N : ℝ) * (((h : ℝ) / x - (T : ℝ)) / ((r : ℝ) - 1)) =
          (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)))
      linarith
    have hdiv_ge : ((N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) - 1) /
        ((N : ℝ) * (h : ℝ) / x) ≤ (m : ℝ) / (∑ i : Fin r, (B_sizes i : ℝ)) :=
      (div_le_div_of_nonneg_left hnum_pos.le hsum_pos hB_sum_le).trans
        (div_le_div_of_nonneg_right hm_gt.le hsum_pos.le)
    have hsimp_alg : ((N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) - 1) /
        ((N : ℝ) * (h : ℝ) / x) =
        ((h : ℝ) - x * (T : ℝ)) / ((h : ℝ) * ((r : ℝ) - 1)) -
          (x / (h : ℝ)) / (N : ℝ) := by
      field_simp [hx0.ne', hN_pos.ne', hh_pos.ne', hr1_pos.ne']
    linarith
  · obtain ⟨i_star, hi_star⟩ := exists_i_minClassSizeAt_eq hh1 H
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨n₀, hn₀⟩ := ordered_komlos_threshold H hχ hx0 hx1 (half_pos hη)
    suffices hle_half : 1 - ((h : ℝ) - x * (T : ℝ)) / ((h : ℝ) * ((r : ℝ) - 1)) ≤
        orderedPropTilingThreshold H x + η / 2 by linarith
    refine le_of_forall_nat_ge_add_div (max n₀ 2) (C := 2 * x / (h : ℝ)) fun N hN_max ↦ ?_
    have hN2 : 2 ≤ N := (le_max_right n₀ 2).trans hN_max
    have hN1 : 0 < N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    set m_ceil : ℕ := ⌈(N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ))⌉₊ + 1
    have hNT_le_mc : N * T ≤ m_ceil := by
      have hTJ_r : (T : ℝ) ≤ (J : ℝ) := by exact_mod_cast hTJ
      have h1 : ((N * T : ℕ) : ℝ) ≤ (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (hTJ_r.trans hJ_le_slope) hN_pos.le).trans_eq (by ring)
      have h2 : N * T ≤ ⌈(N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ))⌉₊ := by
        exact_mod_cast h1.trans (Nat.le_ceil _)
      dsimp [m_ceil]; omega
    let G_sizes : Fin r → ℕ := fun i ↦ if i = i_star then N * T else m_ceil
    have hG_pos : ∀ i : Fin r, 0 < G_sizes i := fun i ↦ by
      dsimp only [G_sizes]; split_ifs
      exacts [Nat.mul_pos hN1 hT1, (Nat.mul_pos hN1 hT1).trans_le hNT_le_mc]
    set n : ℕ := ∑ i : Fin r, G_sizes i
    have hn_eq : n = N * T + (r - 1) * m_ceil := sum_ite_eq_loc i_star (N * T) m_ceil
    have hn_ge_n₀ : n₀ ≤ n := by
      have := (le_max_left n₀ 2).trans hN_max; have := Nat.le_mul_of_pos_right N hT1; omega
    let G := orderedCompleteMultipartite G_sizes
    have hsup_G : Finset.univ.sup G_sizes = m_ceil := le_antisymm
      (Finset.sup_le fun i _ ↦ by dsimp only [G_sizes]; split_ifs; exacts [hNT_le_mc, le_rfl])
      (by
        let i₁ : Fin r := if (i_star : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hi₁ : i₁ ≠ i_star := by
          dsimp only [i₁]; split_ifs with h0 <;> intro hEq
          · have := congrArg Fin.val hEq; simp [h0] at this
          · exact h0 (congrArg Fin.val hEq.symm)
        exact (show G_sizes i₁ = m_ceil by simp [G_sizes, hi₁]) ▸
          Finset.le_sup (f := G_sizes) (mem_univ i₁))
    have hdeg_G : G.minDegree = n - m_ceil := by
      rw [minDegree_orderedCompleteMultipartite (by omega) hG_pos, hsup_G]
    have hmc_gt : (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) + 1 ≤ (m_ceil : ℝ) := by
      dsimp [m_ceil]; push_cast
      linarith [Nat.le_ceil ((N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)))]
    have hn_gt : (N : ℝ) * (h : ℝ) / x < (n : ℝ) := by
      have hcast_n : (n : ℝ) = (N : ℝ) * (T : ℝ) + ((r : ℝ) - 1) * (m_ceil : ℝ) := by
        rw [hn_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
          Nat.cast_one]
      have hrm : (N : ℝ) * ((h : ℝ) / x - (T : ℝ)) + ((r : ℝ) - 1) ≤
          ((r : ℝ) - 1) * (m_ceil : ℝ) :=
        (by field_simp [hr1_pos.ne'] :
          (N : ℝ) * ((h : ℝ) / x - (T : ℝ)) + ((r : ℝ) - 1) =
            ((r : ℝ) - 1) * ((N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) + 1)).le.trans
          (mul_le_mul_of_nonneg_left hmc_gt hr1_pos.le)
      rw [hcast_n]
      linarith [show (N : ℝ) * (T : ℝ) + (N : ℝ) * ((h : ℝ) / x - (T : ℝ)) =
        (N : ℝ) * (h : ℝ) / x by ring]
    have hnot_til : ¬ H.HasPropOrderedTiling G x := by
      rintro ⟨ℳ, hℳ, hcov⟩; rw [Fintype.card_fin] at hcov
      let B_star := intervalBlock G_sizes i_star
      have hB_star_card : #B_star = N * T := by rw [card_intervalBlock]; simp [G_sizes]
      have hT_le_inter : ∀ S ∈ ℳ, T ≤ #(S ∩ B_star) := fun S hS ↦ by
        rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ).2 S hS) with ⟨f, hf⟩
        have hc_f := (isMonotoneIntervalColoring_intervalPart G_sizes).comp_orderedCopy f
        have hle := hi_star ▸ minClassSizeAt_le_card_filter hc_f i_star
        have himg : (univ.filter fun u : Fin h ↦ (intervalPart G_sizes ∘ f) u = i_star).image f =
            S ∩ B_star := by
          ext w; simp only [B_star, mem_image, mem_filter, mem_univ, true_and, Function.comp_apply,
            mem_inter, mem_intervalBlock]
          exact ⟨fun ⟨u, hu, hfu⟩ ↦ ⟨mem_coe.mp (hf ▸ ⟨u, hfu⟩), hfu ▸ hu⟩, fun ⟨hwS, hwB⟩ ↦
            let ⟨u, hu⟩ := hf.symm ▸ mem_coe.mpr hwS; ⟨u, hu ▸ hwB, hu⟩⟩
        rwa [← himg, card_image_of_injective _ f.injective]
      have hdisj_inter : (ℳ : Set (Finset (Fin n))).PairwiseDisjoint (fun S ↦ S ∩ B_star) :=
        fun S hS S' hS' hne ↦
          ((isOrderedTiling_iff.mp hℳ).1 hS hS' hne).mono inter_subset_left inter_subset_left
      have hM_mul_T : #ℳ * T ≤ N * T :=
        (by rw [sum_const, smul_eq_mul] : #ℳ * T = ∑ _S ∈ ℳ, T).trans_le
          ((sum_le_sum hT_le_inter).trans
            ((card_biUnion hdisj_inter).symm.le.trans
              ((card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)).trans_eq
                hB_star_card)))
      have hbi_le_Nh : #(ℳ.biUnion id) ≤ N * h := by
        have hbi := hℳ.card_biUnion; rw [Fintype.card_fin] at hbi; rw [hbi]
        exact Nat.mul_le_mul_right h (Nat.le_of_mul_le_mul_right hM_mul_T hT1)
      have hxn_gt : ((N * h : ℕ) : ℝ) < x * (n : ℝ) := by
        rw [Nat.cast_mul]
        have hx_id : x * ((N : ℝ) * (h : ℝ) / x) = (N : ℝ) * (h : ℝ) := by field_simp [hx0.ne']
        linarith [mul_lt_mul_of_pos_left hn_gt hx0]
      have hbi_real : (#(ℳ.biUnion id) : ℝ) ≤ ((N * h : ℕ) : ℝ) := by exact_mod_cast hbi_le_Nh
      linarith
    have hdeg_lt : (G.minDegree : ℝ) < (orderedPropTilingThreshold H x + η / 2) * (n : ℝ) :=
      not_le.mp fun hge ↦ hnot_til (hn₀ n hn_ge_n₀ G hge)
    have hmc_le_n : m_ceil ≤ n := by
      have : 1 * m_ceil ≤ (r - 1) * m_ceil := Nat.mul_le_mul_right m_ceil (by omega); omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_gt
    have hdiv_lt : 1 - (m_ceil : ℝ) / (n : ℝ) < orderedPropTilingThreshold H x + η / 2 := by
      have hdeg_eq : (G.minDegree : ℝ) / (n : ℝ) = 1 - (m_ceil : ℝ) / (n : ℝ) := by
        rw [hdeg_G, Nat.cast_sub hmc_le_n]; field_simp [hn_pos_r.ne']
      rwa [← hdeg_eq, div_lt_iff₀ hn_pos_r]
    have hmc_lt : (m_ceil : ℝ) < (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) + 2 := by
      dsimp [m_ceil]; push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ))
        by positivity)]
    have hNhx_pos : 0 < (N : ℝ) * (h : ℝ) / x := by positivity
    have hdiv_le : (m_ceil : ℝ) / (n : ℝ) ≤
        ((N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) + 2) / ((N : ℝ) * (h : ℝ) / x) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNhx_pos hn_gt.le).trans
        (div_le_div_of_nonneg_right hmc_lt.le hNhx_pos.le)
    have hsimp_alg : ((N : ℝ) / ((r : ℝ) - 1) * ((h : ℝ) / x - (T : ℝ)) + 2) /
        ((N : ℝ) * (h : ℝ) / x) =
        ((h : ℝ) - x * (T : ℝ)) / ((h : ℝ) * ((r : ℝ) - 1)) +
          (2 * x / (h : ℝ)) / (N : ℝ) := by
      field_simp [hx0.ne', hN_pos.ne', hh_pos.ne', hr1_pos.ne']
    linarith

end SmallProportionLinear

/-! ### 5. Concrete witnesses on `pathGraph 2` and `orderedCompleteMultipartite ![1, 2, 1]` -/

section ConcreteWitnesses

/-- Concrete witness for interval `2`-colorable graphs: on `pathGraph 2`, `f(x, P_2) = x / 2`
for `x ∈ (0, 1]`. -/
theorem orderedPropTilingThreshold_pathGraph_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    orderedPropTilingThreshold (pathGraph 2) x = x / 2 := by
  have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  have hχ : (pathGraph 2).intervalChromaticNumber = 2 :=
    le_antisymm ((intervalChromaticNumber_le_card (pathGraph 2)).trans_eq (Fintype.card_fin 2))
      (two_le_intervalChromaticNumber_iff.mpr ⟨0, 1, hadj⟩)
  obtain ⟨h1p, hltp, h1m, hltm, -, -⟩ := bipartite_alpha_structure hχ
  have hα : alphaMin (pathGraph 2) = 1 := by rw [alphaMin_def]; omega
  rw [orderedPropTilingThreshold_eq_of_intervalChromaticNumber_eq_two hχ hx0 hx1, hα]; ring

/-- Concrete witness for `linearThresholdCutoff`: on `orderedCompleteMultipartite ![1, 2, 1]`,
`r = 3`, `T = 2`, `J = 2`, and `linearThresholdCutoff = 2 / 3`. -/
theorem linearThresholdCutoff_orderedCompleteMultipartite_121 :
    linearThresholdCutoff (orderedCompleteMultipartite (![1, 2, 1] : Fin 3 → ℕ)) = 2 / 3 := by
  rw [linearThresholdCutoff_def, intervalChromaticNumber_orderedCompleteMultipartite_121,
    maxMaxClassSize_orderedCompleteMultipartite_121,
    maxMinClassSize_orderedCompleteMultipartite_121]
  have hsum : (∑ i : Fin 3, (![1, 2, 1] : Fin 3 → ℕ) i) = 4 := by decide
  rw [hsum]; norm_num

/-- Concrete witness for the small-`x` linear regime: on
`orderedCompleteMultipartite ![1, 2, 1]` at `x = 1 / 2 ≤ 2 / 3`, `f(1 / 2, H) = 5 / 8`. -/
theorem orderedPropTilingThreshold_orderedCompleteMultipartite_121_half :
    orderedPropTilingThreshold (orderedCompleteMultipartite (![1, 2, 1] : Fin 3 → ℕ)) (1 / 2) =
      5 / 8 := by
  have hχ : 2 ≤ (orderedCompleteMultipartite (![1, 2, 1] : Fin 3 → ℕ)).intervalChromaticNumber := by
    rw [intervalChromaticNumber_orderedCompleteMultipartite_121]; norm_num
  have hcut : (1 / 2 : ℝ) ≤
      linearThresholdCutoff (orderedCompleteMultipartite (![1, 2, 1] : Fin 3 → ℕ)) := by
    rw [linearThresholdCutoff_orderedCompleteMultipartite_121]; norm_num
  rw [orderedPropTilingThreshold_eq_linear_of_le_cutoff hχ (by norm_num) hcut (by norm_num),
    intervalChromaticNumber_orderedCompleteMultipartite_121,
    maxMinClassSize_orderedCompleteMultipartite_121]
  have hsum : (∑ i : Fin 3, (![1, 2, 1] : Fin 3 → ℕ) i) = 4 := by decide
  rw [hsum]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2112_02909
