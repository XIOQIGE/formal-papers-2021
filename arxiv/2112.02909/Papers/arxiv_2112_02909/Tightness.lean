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
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph

import Papers.arxiv_2112_02909.Absorbing
import Papers.arxiv_2112_02909.Bottlegraphs
import Papers.arxiv_2112_02909.ExtremalConstructions
import Papers.arxiv_2112_02909.Flexibility
import PaperLib.Combinatorics.OrderedGraph.AlmostPerfectTiling
import PaperLib.Combinatorics.OrderedGraph.IntervalColoring
import PaperLib.Combinatorics.OrderedGraph.Tiling
import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosFractional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Balogh–Li–Treglown Almost-Perfect Tiling Threshold (Section 11)

Formalization of Section 11 of Andrea Freschi and Andrew Treglown
(*Dirac-type results for tilings and coverings in ordered graphs*, `arXiv:2112.02909`):

1. **Direct upper bound**: for `2 ≤ χ_<(H)`, the Balogh–Li–Treglown
   almost-perfect ordered tiling theorem yields `c_<(H) ≤ 1 - 1 / χ_cr^*(H)`
   (`almostPerfectOrderedTilingConst_le_orderedCriticalChromaticNumber`), while for `1 ≤ h` and
   `χ_<(H) ≤ 1` (`H = ⊥`), `c_<(H) = 0`
   (`almostPerfectOrderedTilingConst_eq_zero_of_intervalChromaticNumber_le_one`).
2. **Tightness theorem**: `almostPerfectOrderedTilingConst_eq_of_two_le` proves
   `c_<(H) = 1 - 1 / χ_cr^*(H)` for every ordered graph `H` with `2 ≤ χ_<(H)` by splitting into
   three cases:
   - Case 1 (`χ_<(H) < χ_cr^*(H)`): combine `blt_absorbing_theorem` with a `(1 - ν^3)`-tiling on
     `V(G) \ Abs` to beat `δ_<(H, n) ≥ (1 - 1 / χ_cr^*(H)) * n` (`ExtremalConstructions.lean`).
   - Case 2 (`χ_cr^*(H) ≤ χ_<(H)` and `IsFlexible H`): construct a simple bottlegraph `B` of `H`
     with `χ_cr(B) < χ_cr^*(H)` by removing `η_nat * flexibleBaseSizes` vertices, tiling the
     remainder almost perfectly, and completing the leftover via
     `hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat`.
   - Case 3 (`χ_cr^*(H) ≤ χ_<(H)` and `¬ IsFlexible H`): force `χ_cr^*(H) = χ_<(H)` via
     `IsFlexible.of_orderedCriticalChromaticNumber_lt` and construct unbalanced complete
     `r`-partite graphs blocking `(1 - η / 2)`-tilings via
     `exists_fixed_prefix_card_of_not_isFlexible` (passing to `reverseOrderedGraph H` when needed).

## Main declarations

- `almostPerfectOrderedTilingConst_le_orderedCriticalChromaticNumber`
- `almostPerfectOrderedTilingConst_eq_zero_of_intervalChromaticNumber_le_one`
- `almostPerfectOrderedTilingConst_eq_of_two_le`

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`), Section 11
(`\label{lowersec}`, lines 1849–1942):
- Equation `\label{cbound}` (line 1853):
  `almostPerfectOrderedTilingConst_le_orderedCriticalChromaticNumber`.
- Theorem `\label{aptsthm}` (lines 1858–1940): `almostPerfectOrderedTilingConst_eq_of_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

/-! ### 1. Tiling transfer and induced subgraph degree helpers -/

section TilingHelpers

private lemma isOrderedTiling_map_orderedCopy {W V₁ V₂ : Type*} [Preorder W] [Preorder V₁]
    [Preorder V₂] [DecidableEq V₁] [DecidableEq V₂] {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (g : OrderedCopy G₁ G₂)
    {ℳ : Finset (Finset V₁)} (hℳ : H.IsOrderedTiling G₁ ℳ) :
    H.IsOrderedTiling G₂ (ℳ.image (Finset.image g)) ∧
      (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g ∧
      #((ℳ.image (Finset.image g)).biUnion id) = #(ℳ.biUnion id) := by
  rcases isOrderedTiling_iff.mp hℳ with ⟨hdisj, hcopy⟩
  have hbi : (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g := by
    ext v; simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦ let ⟨x, hx, hEq⟩ := mem_image.mp hv
        ⟨x, ⟨S, hS, hx⟩, hEq⟩,
      fun ⟨x, ⟨S, hS, hx⟩, hEq⟩ ↦ ⟨S.image g, ⟨S, hS, rfl⟩, mem_image.mpr ⟨x, hx, hEq⟩⟩⟩
  refine ⟨isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩,
    hbi, by rw [hbi, card_image_of_injective _ g.injective]⟩
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_image.mp hv₁ with ⟨x, hx, rfl⟩; rcases mem_image.mp hv₂ with ⟨y, hy, hEq⟩
    exact Finset.disjoint_left.mp (hdisj hS hT fun hST ↦ hne (hST ▸ rfl)) hx
      (g.injective hEq ▸ hy)
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hcopy S hS) with ⟨f, hf⟩
    refine spansOrderedCopy_iff.mpr ⟨g.comp f, ?_⟩
    ext v; simp only [Set.mem_range, OrderedCopy.comp_apply, coe_image, Set.mem_image, mem_coe]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨f w, mem_coe.mp (hf ▸ Set.mem_range_self w), hw⟩,
      fun ⟨x, hx, hgx⟩ ↦ let ⟨w, hw⟩ := hf.symm ▸ mem_coe.mpr hx; ⟨w, hw ▸ hgx⟩⟩

private lemma minDegree_comap_orderEmbOfFin_ge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {U : Finset (Fin n)} (hU : U.Nonempty) :
    (G.minDegree : ℝ) - ((n : ℝ) - (#U : ℝ)) ≤
      ((G.comap (U.orderEmbOfFin rfl)).minDegree : ℝ) := by
  let emb := U.orderEmbOfFin rfl
  let G' : SimpleGraph (Fin #U) := G.comap emb
  have hne : Nonempty (Fin #U) := Fin.pos_iff_nonempty.mp hU.card_pos
  obtain ⟨i₀, hi₀⟩ := G'.exists_minimal_degree_vertex
  let v₀ : Fin n := emb i₀
  have hsub : G.neighborFinset v₀ ⊆ (G'.neighborFinset i₀).map emb.toEmbedding ∪ Uᶜ := fun w hw ↦ by
    rw [mem_union, mem_compl]
    by_cases hwU : w ∈ U
    · have hw_rng : w ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
      rcases hw_rng with ⟨j, rfl⟩
      exact Or.inl (mem_map.mpr ⟨j, (G'.mem_neighborFinset i₀ j).mpr
        ((G.mem_neighborFinset v₀ (emb j)).mp hw), rfl⟩)
    · exact Or.inr hwU
  have hdeg_le : G.degree v₀ ≤ G'.degree i₀ + (n - #U) := by
    calc G.degree v₀ = #(G.neighborFinset v₀) := (G.card_neighborFinset_eq_degree v₀).symm
      _ ≤ #((G'.neighborFinset i₀).map emb.toEmbedding) + #Uᶜ :=
        (card_le_card hsub).trans (card_union_le _ _)
      _ = G'.degree i₀ + (n - #U) := by
        rw [card_map, G'.card_neighborFinset_eq_degree i₀, card_compl, Fintype.card_fin]
  have hmin_nat : G.minDegree ≤ G'.minDegree + (n - #U) :=
    hi₀ ▸ (G.minDegree_le_degree v₀).trans hdeg_le
  have hU_le : #U ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
  have hcast : (G.minDegree : ℝ) ≤ (G'.minDegree : ℝ) + ((n : ℝ) - (#U : ℝ)) := by
    rw [← Nat.cast_sub hU_le, ← Nat.cast_add]; exact Nat.cast_le.mpr hmin_nat
  linarith

private lemma hasPerfectOrderedTilingOn_of_comap_orderEmb {h n : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (htil : H.HasPerfectOrderedTiling (G.comap (U.orderEmbOfFin rfl))) :
    H.HasPerfectOrderedTilingOn G U := by
  classical
  let emb := U.orderEmbOfFin rfl
  let g : OrderedCopy (G.comap emb) G := OrderedCopy.ofStrictMono emb emb.strictMono fun h ↦ h
  rcases hasPerfectOrderedTiling_iff.mp htil with ⟨ℳ, hℳ_til, hℳ_u⟩
  obtain ⟨hℳ'_til, hℳ'_bi, -⟩ := isOrderedTiling_map_orderedCopy g hℳ_til
  refine hasPerfectOrderedTilingOn_iff.mpr ⟨ℳ.image (Finset.image g), hℳ'_til, ?_⟩
  rw [hℳ'_bi, hℳ_u]; exact Finset.image_orderEmbOfFin_univ U rfl

private lemma map_eq_of_orderIso_loc {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) : G₁.map e.toEquiv = G₂ := by
  ext x y
  have heq : (G₁.map e.toEquiv).Adj (e (e.symm x)) (e (e.symm y)) ↔
      G₁.Adj (e.symm x) (e.symm y) :=
    (SimpleGraph.Iso.map e.toEquiv G₁).map_rel_iff
  simp only [OrderIso.apply_symm_apply] at heq
  rw [heq, hadj, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

private lemma hasPerfectOrderedTiling_of_orderIso {h n₁ n₂ : ℕ} {H : SimpleGraph (Fin h)}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (htil : H.HasPerfectOrderedTiling G₁) : H.HasPerfectOrderedTiling G₂ := by
  rw [← map_eq_of_orderIso_loc e hadj]
  exact (hasPerfectOrderedTiling_mapOrderIso_iff (H := H) (G := G₁) e).mpr htil

private lemma hasPropOrderedTiling_of_orderIso {h n₁ n₂ : ℕ} {H : SimpleGraph (Fin h)}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} {x : ℝ} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (htil : H.HasPropOrderedTiling G₁ x) : H.HasPropOrderedTiling G₂ x := by
  classical
  rcases hasPropOrderedTiling_iff.mp htil with ⟨ℳ, hℳ, hcov⟩
  let g : OrderedCopy G₁ G₂ := OrderedCopy.ofStrictMono e e.strictMono fun h ↦ (hadj _ _).mp h
  obtain ⟨hℳ', -, hcard⟩ := isOrderedTiling_map_orderedCopy g hℳ
  have hn_eq : n₁ = n₂ := by simpa using Fintype.card_congr e.toEquiv
  refine hasPropOrderedTiling_iff.mpr ⟨ℳ.image (Finset.image g), hℳ', ?_⟩
  rw [Fintype.card_fin] at hcov ⊢
  rw [hcard, ← hn_eq]
  exact hcov

end TilingHelpers

/-! ### 2. Direct upper bound and edgeless constant -/

section DirectBounds

/-- Upper bound on the almost-perfect tiling constant: for every ordered graph `H` on `Fin h`
with `2 ≤ H.intervalChromaticNumber`,
`almostPerfectOrderedTilingConst H ≤ 1 - 1 / H.orderedCriticalChromaticNumber`. -/
theorem almostPerfectOrderedTilingConst_le_orderedCriticalChromaticNumber {h : ℕ}
    (H : SimpleGraph (Fin h)) (hχ : 2 ≤ H.intervalChromaticNumber) :
    almostPerfectOrderedTilingConst H ≤ 1 - 1 / H.orderedCriticalChromaticNumber := by
  have hc0 : 0 ≤ 1 - 1 / H.orderedCriticalChromaticNumber := by
    have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    have h1 : 1 < H.orderedCriticalChromaticNumber := by
      linarith [intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ]
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h1.le
  exact almostPerfectOrderedTilingConst_le_of_forall hc0 fun _ hη ↦
    blt_almost_perfect_ordered_tiling H hχ hη

/-- **Edgeless almost-perfect tiling constant**: for `1 ≤ h` and `H.intervalChromaticNumber ≤ 1`
(i.e. `H = ⊥`), `almostPerfectOrderedTilingConst H = 0`. -/
theorem almostPerfectOrderedTilingConst_eq_zero_of_intervalChromaticNumber_le_one {h : ℕ}
    (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) (hχ : H.intervalChromaticNumber ≤ 1) :
    almostPerfectOrderedTilingConst H = 0 := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have h1 : H.intervalChromaticNumber = 1 :=
    le_antisymm hχ (one_le_intervalChromaticNumber H)
  have hbot : H = ⊥ := intervalChromaticNumber_eq_one_iff.mp h1
  refine le_antisymm (almostPerfectOrderedTilingConst_le_of_forall le_rfl fun _ hη ↦ ?_)
    (almostPerfectOrderedTilingConst_nonneg H)
  obtain ⟨n₀, hn₀⟩ := blt_almost_perfect_ordered_tiling_of_eq_bot hh H hbot hη
  exact ⟨n₀, fun n hn G _ _ ↦ hn₀ n hn G⟩

end DirectBounds

/-! ### 3. Contradiction arguments for Cases 1–3 of Theorem `\label{aptsthm}` -/

section TightnessCases

/-- **Case 1**: `H.intervalChromaticNumber < H.orderedCriticalChromaticNumber` precludes
`almostPerfectOrderedTilingConst H < 1 - 1 / H.orderedCriticalChromaticNumber`. -/
private lemma not_almostPerfectConst_lt_of_intervalChromaticNumber_lt {h : ℕ}
    (H : SimpleGraph (Fin h)) (hχ : 2 ≤ H.intervalChromaticNumber)
    (hr_lt : (H.intervalChromaticNumber : ℝ) < H.orderedCriticalChromaticNumber)
    (hc_lt : almostPerfectOrderedTilingConst H < 1 - 1 / H.orderedCriticalChromaticNumber) :
    False := by
  classical
  set r := H.intervalChromaticNumber
  set c := almostPerfectOrderedTilingConst H
  set χstar := H.orderedCriticalChromaticNumber
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hχ
  have hr_lt' : (r : ℝ) < χstar := hr_lt
  have hχ_gt1 : 1 < χstar := by linarith
  have h1r_lt : 1 - 1 / (r : ℝ) < 1 - 1 / χstar := by
    have := one_div_lt_one_div_of_lt (by linarith : (0 : ℝ) < (r : ℝ)) hr_lt'
    linarith
  set c_max : ℝ := max (1 - 1 / (r : ℝ)) c
  have hcmax_lt : c_max < 1 - 1 / χstar := max_lt h1r_lt hc_lt
  set η : ℝ := ((1 - 1 / χstar) - c_max) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hη_lt_q : η < 1 / 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
      have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2
      linarith
    have hcmax_ge : (1 / 2 : ℝ) ≤ c_max := hhalf.trans (le_max_left _ _)
    have h1χ_lt : 1 - 1 / χstar < 1 := by linarith [one_div_pos.mpr (by linarith : 0 < χstar)]
    dsimp only [η]; linarith
  set c' : ℝ := c_max + η
  have hc'_nonneg : 0 ≤ c' := by
    dsimp only [c']; linarith [le_max_right (1 - 1 / (r : ℝ)) c,
      almostPerfectOrderedTilingConst_nonneg H]
  obtain ⟨n₀, ν, hν_pos, hν_le, habs⟩ := blt_absorbing_theorem (by omega : 1 ≤ h) H hη_pos
  obtain ⟨n₁, hn₁⟩ := exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_le
    (H := H) (c := c) (η := ν ^ 3) le_rfl (pow_pos hν_pos 3)
  set K : ℕ := max n₀ (max (2 * n₁) (max (⌈1 / η⌉₊ + 1) 4))
  set n : ℕ := h * K
  have hK_le_n : K ≤ n := Nat.le_mul_of_pos_left K (by omega)
  have hn_pos : 1 ≤ n := le_trans (by omega : 1 ≤ 4) (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_trans (le_max_right _ _) hK_le_n)))
  have hthresh_le : orderedTilingThreshold H n ≤ ⌈c' * (n : ℝ)⌉₊ := by
    refine orderedTilingThreshold_le_of_forall fun G _ hdeg ↦ ?_
    have hdeg_real : c' * (n : ℝ) ≤ (G.minDegree : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hdeg)
    have hdeg_abs : (1 - 1 / (r : ℝ) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) := by
      have h1 : 1 - 1 / (r : ℝ) + η ≤ c' := by
        dsimp only [c']; linarith [le_max_left (1 - 1 / (r : ℝ)) c]
      exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)).trans hdeg_real
    obtain ⟨Abs, hAbs_le, hAbs_spec⟩ := habs n
      (le_trans (le_max_left _ _) hK_le_n) G hdeg_abs
    have hAbs_empty : H.IsOrderedAbsorbingSet G Abs ∅ :=
      hAbs_spec ∅ (Finset.disjoint_empty_left Abs) (dvd_zero h)
        (by rw [Finset.card_empty, Nat.cast_zero]; positivity)
    have hdvd_Abs : h ∣ #Abs := by
      simpa using (isOrderedAbsorbingSet_iff.mp hAbs_empty).1.dvd_card
    let U : Finset (Fin n) := Finset.univ \ Abs
    have hU_add : #U + #Abs = n := by
      simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Abs)
    have hU_real : (#U : ℝ) + (#Abs : ℝ) = (n : ℝ) := by exact_mod_cast hU_add
    have hU_ge_34 : (3 / 4 : ℝ) * (n : ℝ) ≤ (#U : ℝ) := by
      have hν_lt : ν < 1 / 4 := lt_of_le_of_lt hν_le hη_lt_q
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hU_ge_n1 : n₁ ≤ #U := by
      have h2n1 : (2 * n₁ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK_le_n)
      have hn1_r : (n₁ : ℝ) ≤ (#U : ℝ) := by linarith
      exact_mod_cast hn1_r
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hK_le_n))
      have : (0 : ℝ) < (#U : ℝ) := by linarith
      exact_mod_cast this)
    let emb := U.orderEmbOfFin rfl
    let G' : SimpleGraph (Fin #U) := G.comap emb
    have hG'_min : c * (#U : ℝ) ≤ (G'.minDegree : ℝ) := by
      have hmin_ge := minDegree_comap_orderEmbOfFin_ge G hU_ne
      have hAbs_η : (#Abs : ℝ) ≤ η * (n : ℝ) :=
        hAbs_le.trans (mul_le_mul_of_nonneg_right hν_le (Nat.cast_nonneg n))
      have hc_le_cmax : c ≤ c_max := le_max_right _ _
      have hUn : (#U : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
      have hc_nonneg : 0 ≤ c := almostPerfectOrderedTilingConst_nonneg H
      dsimp only [c'] at hdeg_real
      nlinarith
    obtain ⟨ℳ₁, hℳ₁_til, hℳ₁_cov⟩ := hasPropOrderedTiling_iff.mp (hn₁ #U hU_ge_n1 G' hG'_min)
    let g : OrderedCopy G' G := OrderedCopy.ofStrictMono emb emb.strictMono fun h ↦ h
    obtain ⟨hℳ₁'_til, hℳ₁'_bi, hℳ₁'_card⟩ := isOrderedTiling_map_orderedCopy g hℳ₁_til
    let ℳ₁' := ℳ₁.image (Finset.image g)
    let C := ℳ₁'.biUnion id
    have hC_sub : C ⊆ U := fun v hv ↦ by
      change v ∈ ℳ₁'.biUnion id at hv
      dsimp only [ℳ₁'] at hv
      rw [hℳ₁'_bi] at hv
      rcases Finset.mem_image.mp hv with ⟨a, -, rfl⟩
      exact Finset.orderEmbOfFin_mem U rfl a
    let W := U \ C
    have hW_disj_Abs : Disjoint W Abs := Finset.disjoint_left.mpr fun v hv hAbs ↦
      (Finset.mem_sdiff.mp (Finset.sdiff_subset hv)).2 hAbs
    have hdvd_U : h ∣ #U := (Nat.dvd_add_left hdvd_Abs).mp (hU_add.symm ▸ ⟨K, rfl⟩)
    have hdvd_C : h ∣ #C := ⟨#ℳ₁', by
      rw [mul_comm]; simpa [C, Fintype.card_fin] using hℳ₁'_til.card_biUnion⟩
    have hCW_add : #C + #W = #U := by
      have hcard := Finset.card_sdiff_add_card_eq_card hC_sub
      change #W + #C = #U at hcard
      omega
    have hdvd_W : h ∣ #W := (Nat.dvd_add_right hdvd_C).mp (hCW_add.symm ▸ hdvd_U)
    have hW_le : (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) := by
      have hCW_r : (#C : ℝ) + (#W : ℝ) = (#U : ℝ) := by exact_mod_cast hCW_add
      have hC_r : (1 - ν ^ 3) * (#U : ℝ) ≤ (#C : ℝ) := by
        dsimp only [C, ℳ₁']; rw [hℳ₁'_card]
        simpa only [Fintype.card_fin] using hℳ₁_cov
      have hUn : (#U : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
      have hν3_nn : 0 ≤ ν ^ 3 := pow_nonneg hν_pos.le 3
      nlinarith
    have hWAbs_til : H.HasPerfectOrderedTilingOn G (W ∪ Abs) :=
      (isOrderedAbsorbingSet_iff.mp (hAbs_spec W hW_disj_Abs hdvd_W hW_le)).2
    have hC_disj : Disjoint C (W ∪ Abs) := Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ (Finset.mem_sdiff.mp hv₂).2 hv₁,
        Finset.disjoint_left.mpr fun _ hvC hvAbs ↦ (Finset.mem_sdiff.mp (hC_sub hvC)).2 hvAbs⟩
    have hunion : C ∪ (W ∪ Abs) = Finset.univ := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hC_sub]
      exact Finset.sdiff_union_of_subset (Finset.subset_univ Abs)
    exact hasPerfectOrderedTiling_iff.mpr <| hunion ▸
      HasPerfectOrderedTilingOn.union ⟨ℳ₁', hℳ₁'_til, rfl⟩ hWAbs_til hC_disj
  have hceil_lt : (orderedTilingThreshold H n : ℝ) < c' * (n : ℝ) + 1 := by
    have h1 : (orderedTilingThreshold H n : ℝ) ≤ (⌈c' * (n : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast hthresh_le
    have h2 : (⌈c' * (n : ℝ)⌉₊ : ℝ) < c' * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hc'_nonneg (Nat.cast_nonneg n))
    linarith
  have hlb : (1 - 1 / χstar) * (n : ℝ) ≤ (orderedTilingThreshold H n : ℝ) :=
    (orderedTilingThreshold_ge_orderedCriticalChromaticNumber hχ hn_pos).2
  have hn_ceil : 1 / η < (n : ℝ) := by
    have h1 : (⌈1 / η⌉₊ + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hK_le_n))
    linarith [Nat.le_ceil (1 / η)]
  have h1_lt : 1 < η * (n : ℝ) := by linarith [(div_lt_iff₀ hη_pos).mp hn_ceil]
  have hdiff_η : (1 - 1 / χstar) - c' = η := by dsimp only [c', η]; ring
  have hmul_eq : (1 - 1 / χstar) * (n : ℝ) - c' * (n : ℝ) = η * (n : ℝ) := by
    rw [← sub_mul, hdiff_η]
  linarith

/-- Choice of `D, p, q : ℕ` for Case 2 (`IsFlexible H` and `χ_cr^*(H) ≤ r`). -/
private lemma exists_flexible_tightness_constants {r h : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    {c χstar : ℝ} (hc_lt : c < 1 - 1 / χstar) (hr_gt : (r : ℝ) - 1 < χstar)
    (hχ_le : χstar ≤ (r : ℝ)) :
    let F_sum : ℕ := 2 * r * (r - 1) * h ^ 2
    ∃ (D p q : ℕ), 1 ≤ D ∧ 0 < p ∧ p < q ∧
      (1 / (D : ℝ)) * (F_sum : ℝ) ≤ 1 / 2 ∧
      c + (1 / (D : ℝ)) + (1 / (D : ℝ)) * (F_sum : ℝ) ≤ 1 - 1 / χstar ∧
      ((r : ℝ) - 1) / (1 - (1 / (D : ℝ)) * (F_sum : ℝ)) <
        (((r - 1) * q + p : ℕ) : ℝ) / (q : ℝ) ∧
      χstar / (1 + (1 / (D : ℝ)) * χstar) < (((r - 1) * q + p : ℕ) : ℝ) / (q : ℝ) ∧
      (((r - 1) * q + p : ℕ) : ℝ) / (q : ℝ) < χstar := by
  set F_sum : ℕ := 2 * r * (r - 1) * h ^ 2
  have hF_pos : (0 : ℝ) < (F_sum : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega))
      (by omega : 0 < r - 1)) (Nat.pow_pos (by omega : 0 < h))
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hχ_pos : 0 < χstar := by linarith
  set δ : ℝ := 1 - 1 / χstar - c
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set M : ℝ := ((r : ℝ) - 1 + χstar) / 2
  have hM_gt : (r : ℝ) - 1 < M := by dsimp only [M]; linarith
  have hM_lt : M < χstar := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  set η₀ : ℝ := min (1 / (2 * (F_sum : ℝ)))
    (min (δ / (1 + (F_sum : ℝ)))
      (min ((M - ((r : ℝ) - 1)) / (2 * M * (F_sum : ℝ))) ((χstar - M) / (M * χstar))))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (div_pos (by linarith) (by positivity))
      (div_pos (by linarith) (by positivity))))
  set D : ℕ := ⌈1 / η₀⌉₊ + 1
  have hD1 : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  set η : ℝ := 1 / (D : ℝ)
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < η₀ := by
    have hceil : 1 / η₀ < (D : ℝ) := by
      have : 1 / η₀ ≤ (⌈1 / η₀⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [D]; push_cast; linarith
    rw [show η = 1 / (D : ℝ) from rfl, one_div_lt hD_pos hη₀_pos]
    exact hceil
  have hη_F : η * (F_sum : ℝ) ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * (F_sum : ℝ)) := hη_lt.le.trans (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (F_sum : ℝ))).mp h1
    linarith
  have hη_c : c + η + η * (F_sum : ℝ) ≤ 1 - 1 / χstar := by
    have h1 : η ≤ δ / (1 + (F_sum : ℝ)) :=
      hη_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (F_sum : ℝ))).mp h1
    dsimp only [δ] at this; linarith
  have h_lhs_M : ((r : ℝ) - 1) / (1 - η * (F_sum : ℝ)) < M := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : η < (M - ((r : ℝ) - 1)) / (2 * M * (F_sum : ℝ)) :=
      hη_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : η * (2 * M * (F_sum : ℝ)) < M - ((r : ℝ) - 1) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M * (F_sum : ℝ))).mp h1
    have h3 : 0 < η * M * (F_sum : ℝ) := by positivity
    nlinarith
  have h_M_rhs : M ≤ χstar / (1 + η * χstar) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : η ≤ (χstar - M) / (M * χstar) :=
      hη_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < M * χstar)).mp h1
    nlinarith
  have h_rhs_lt : χstar / (1 + η * χstar) < χstar := by
    have hηχ : 0 < η * χstar := mul_pos hη_pos hχ_pos
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨q_rat, hq_lo, hq_hi⟩ := exists_rat_btwn h_rhs_lt
  set z : ℚ := q_rat - ((r : ℚ) - 1)
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := by
    have h1 : (r : ℝ) - 1 < ((r : ℝ) - 1) / (1 - η * (F_sum : ℝ)) :=
      (lt_div_iff₀ (by linarith : 0 < 1 - η * (F_sum : ℝ))).mpr
        (by nlinarith [show 0 < η * (F_sum : ℝ) by positivity])
    dsimp only [z]; push_cast; linarith
  have hz_lt1_r : (z : ℝ) < 1 := by dsimp only [z]; push_cast; linarith
  have hz_pos : 0 < z := by exact_mod_cast hz_pos_r
  have hz_lt1 : z < 1 := by exact_mod_cast hz_lt1_r
  have hnum_pos : 0 < z.num := Rat.num_pos.mpr hz_pos
  set p : ℕ := z.num.toNat
  set q : ℕ := z.den
  have hq_pos : 0 < q := Nat.pos_of_ne_zero z.den_nz
  have hp_pos : 0 < p := by omega
  have hz_eq : (p : ℚ) / (q : ℚ) = z := by
    have hp_z : (p : ℤ) = z.num := Int.toNat_of_nonneg hnum_pos.le
    rw [show (p : ℚ) = ((p : ℤ) : ℚ) from (Int.cast_natCast p).symm, hp_z]
    exact Rat.num_div_den z
  have hp_lt_q : p < q := by
    have : (p : ℚ) / (q : ℚ) < 1 := hz_eq.symm ▸ hz_lt1
    have hlt : (p : ℚ) < (q : ℚ) := (div_lt_one (by exact_mod_cast hq_pos)).mp this
    exact_mod_cast hlt
  have hrat_eq : (((r - 1) * q + p : ℕ) : ℝ) / (q : ℝ) = (q_rat : ℝ) := by
    have hq_r : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hz_r : (p : ℝ) / (q : ℝ) = (q_rat : ℝ) - ((r : ℝ) - 1) := by
      have : ((p : ℚ) : ℝ) / ((q : ℚ) : ℝ) = (z : ℝ) := by exact_mod_cast hz_eq
      dsimp only [z] at this; push_cast at this; exact this
    have hz_mul : (p : ℝ) = ((q_rat : ℝ) - ((r : ℝ) - 1)) * (q : ℝ) := (div_eq_iff hq_r).mp hz_r
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    field_simp [hq_r]; linarith
  refine ⟨D, p, q, hD1, hp_pos, hp_lt_q, hη_F, hη_c, ?_, ?_, ?_⟩
  · rw [hrat_eq]; linarith
  · rw [hrat_eq]; exact hq_lo
  · rw [hrat_eq]; exact hq_hi

private lemma hasPerfectOrderedTilingOn_flexible_union_block_subset {h : ℕ}
    {H : SimpleGraph (Fin h)} (hflex : IsFlexible H)
    {sσ : Fin H.intervalChromaticNumber → ℕ} {X W : Finset (Fin (∑ j, sσ j))}
    (hdisj_XW : Disjoint X W) {η_nat ℓ : ℕ} (hℓ_le : ℓ ≤ η_nat) (hW_eq_ℓ : #W = ℓ * h)
    (hX_inter : ∀ k : Fin H.intervalChromaticNumber,
      #(X ∩ intervalBlock sσ k) = η_nat * flexibleBaseSizes H k) :
    H.HasPerfectOrderedTilingOn (orderedCompleteMultipartite sσ) (X ∪ W) := by
  classical
  let r := H.intervalChromaticNumber
  let B_σ := orderedCompleteMultipartite sσ
  let XW := X ∪ W
  let embXW := XW.orderEmbOfFin rfl
  let B_XW := B_σ.comap embXW
  let V : Fin r → Finset (Fin #XW) := fun k ↦
    Finset.univ.filter fun a ↦ intervalPart sσ (embXW a) = k
  have hV_cov : Finset.univ.biUnion V = Finset.univ := by
    ext a; simp only [V, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨intervalPart sσ (embXW a), rfl⟩
  have hV_ord : ∀ i j : Fin r, i < j → ∀ a ∈ V i, ∀ b ∈ V j, a < b := by
    intro i j hij a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact embXW.lt_iff_lt.mp (lt_of_mem_intervalBlock sσ hij
      ((mem_intervalBlock sσ i _).mpr ha.2) ((mem_intervalBlock sσ j _).mpr hb.2))
  have hV_adj : ∀ u v : Fin #XW, B_XW.Adj u v ↔ ∀ k : Fin r, ¬ (u ∈ V k ∧ v ∈ V k) := by
    intro u v; simp only [B_XW, B_σ, SimpleGraph.comap_adj, orderedCompleteMultipartite_adj, V,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne k ⟨hu, hv⟩ ↦ hne (hu.trans hv.symm),
      fun h hEq ↦ h (intervalPart sσ (embXW u)) ⟨rfl, hEq.symm⟩⟩
  obtain ⟨eXW, heXW⟩ :=
    orderedCompleteMultipartite_orderIso_of_partition B_XW V hV_cov hV_ord hV_adj
  let s_ex : Fin r → ℕ := fun k ↦ #(W ∩ intervalBlock sσ k)
  have hV_card : ∀ k : Fin r, #(V k) = η_nat * flexibleBaseSizes H k + s_ex k := fun k ↦ by
    have hV_img : (V k).image embXW = XW ∩ intervalBlock sσ k := by
      ext v; simp only [Finset.mem_image, V, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_intervalBlock]
      refine ⟨fun ⟨a, ha, hv⟩ ↦ ⟨hv ▸ Finset.orderEmbOfFin_mem XW rfl a, hv ▸ ha⟩,
        fun ⟨hvXW, hpart⟩ ↦ ?_⟩
      have hv_rng : v ∈ Set.range embXW := by
        simpa [embXW, Finset.range_orderEmbOfFin] using hvXW
      obtain ⟨a, ha⟩ := hv_rng
      exact ⟨a, by simpa [embXW, ha] using hpart, ha⟩
    have hpart_int : XW ∩ intervalBlock sσ k =
        (X ∩ intervalBlock sσ k) ∪ (W ∩ intervalBlock sσ k) :=
      Finset.union_inter_distrib_right X W _
    have hdisj_int : Disjoint (X ∩ intervalBlock sσ k) (W ∩ intervalBlock sσ k) :=
      hdisj_XW.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_image_of_injective (V k) embXW.injective, hV_img, hpart_int,
      Finset.card_union_of_disjoint hdisj_int, hX_inter k]
  have hs_ex_sum : ∑ k : Fin r, s_ex k = ℓ * h := by
    have hdisj_blk : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun k ↦ W ∩ intervalBlock sσ k) :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ hij
        (((mem_intervalBlock sσ i v).mp (Finset.mem_inter.mp hvi).2).symm.trans
          ((mem_intervalBlock sσ j v).mp (Finset.mem_inter.mp hvj).2))
    have hbi_W : Finset.univ.biUnion (fun k : Fin r ↦ W ∩ intervalBlock sσ k) = W := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        mem_intervalBlock]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨intervalPart sσ v, hv, rfl⟩⟩
    calc ∑ k : Fin r, s_ex k = #(Finset.univ.biUnion fun k : Fin r ↦ W ∩ intervalBlock sσ k) :=
          (Finset.card_biUnion (fun i hi j hj hij ↦ hdisj_blk hi hj hij)).symm
      _ = #W := by rw [hbi_W]
      _ = ℓ * h := hW_eq_ℓ
  have htil_flex := hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat hflex hℓ_le hs_ex_sum
  have htil_V : H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun k ↦ #(V k))) :=
    (funext hV_card) ▸ htil_flex
  have htil_BXW : H.HasPerfectOrderedTiling B_XW :=
    hasPerfectOrderedTiling_of_orderIso eXW.symm (fun u v ↦ by
      have hadj := (heXW (eXW.symm u) (eXW.symm v)).symm
      simpa only [OrderIso.apply_symm_apply] using hadj) htil_V
  exact hasPerfectOrderedTilingOn_of_comap_orderEmb htil_BXW

private lemma exists_flexibleBaseSizes_subset {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) {sσ : Fin H.intervalChromaticNumber → ℕ} {η_nat : ℕ}
    (hk_le_sσ : ∀ k : Fin H.intervalChromaticNumber, η_nat * flexibleBaseSizes H k ≤ sσ k) :
    ∃ X : Finset (Fin (∑ j, sσ j)),
      #X = η_nat * (2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2) ∧
      ∀ k : Fin H.intervalChromaticNumber,
        #(X ∩ intervalBlock sσ k) = η_nat * flexibleBaseSizes H k := by
  classical
  let r := H.intervalChromaticNumber
  let fX (k : Fin r) (a : Fin (η_nat * flexibleBaseSizes H k)) : Fin (∑ j, sσ j) :=
    intervalSigmaEquiv sσ ⟨k, ⟨a.1, lt_of_lt_of_le a.isLt (hk_le_sσ k)⟩⟩
  have hfX_inj : ∀ k : Fin r, Function.Injective (fX k) := fun k a b hEq ↦ by
    have hval := congrArg Fin.val hEq
    simp only [fX, intervalSigmaEquiv_apply_val] at hval
    exact Fin.ext (by omega)
  let X_blk (k : Fin r) : Finset (Fin (∑ j, sσ j)) := Finset.univ.image (fX k)
  let X : Finset (Fin (∑ j, sσ j)) := Finset.univ.biUnion X_blk
  have hX_blk_card : ∀ k : Fin r, #(X_blk k) = η_nat * flexibleBaseSizes H k := fun k ↦ by
    rw [Finset.card_image_of_injective _ (hfX_inj k), Finset.card_univ, Fintype.card_fin]
  have hX_disj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint X_blk :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ by
      rcases Finset.mem_image.mp hvi with ⟨a, -, rfl⟩
      rcases Finset.mem_image.mp hvj with ⟨b, -, hEq⟩
      have hp := congrArg (intervalPart sσ) hEq
      simp only [fX, intervalPart_intervalSigmaEquiv] at hp
      exact hij hp.symm
  have hX_card : #X = η_nat * (2 * r * (r - 1) * h ^ 2) := by
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hX_disj hi hj hij)]
    simp_rw [hX_blk_card]
    rw [← Finset.mul_sum, sum_flexibleBaseSizes hflex]
  have hX_inter : ∀ k : Fin r, #(X ∩ intervalBlock sσ k) = η_nat * flexibleBaseSizes H k :=
    fun k ↦ by
      have hEq : X ∩ intervalBlock sσ k = X_blk k := by
        ext v; simp only [X, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          mem_intervalBlock]
        refine ⟨fun ⟨⟨j, hvj⟩, hvk⟩ ↦ ?_, fun hv ↦ ⟨⟨k, hv⟩, ?_⟩⟩
        · rcases Finset.mem_image.mp hvj with ⟨a, -, rfl⟩
          have hj : j = k := by simpa [fX] using hvk
          exact hj ▸ hvj
        · rcases Finset.mem_image.mp hv with ⟨a, -, rfl⟩
          exact intervalPart_intervalSigmaEquiv sσ _
      rw [hEq, hX_blk_card]
  exact ⟨X, hX_card, hX_inter⟩

private lemma twoSize_perm_sum_and_minDegree {r s m : ℕ} (hr : 2 ≤ r) (hs : 0 < s)
    (hsm : s ≤ m) (σ : Equiv.Perm (Fin r)) :
    let sizes : Fin r → ℕ := fun i ↦ if i.1 = 0 then s else m
    let sσ : Fin r → ℕ := fun k ↦ sizes (σ k)
    ∑ k : Fin r, sσ k = (r - 1) * m + s ∧
      (orderedCompleteMultipartite sσ).minDegree = (r - 1) * m + s - m := by
  let sizes : Fin r → ℕ := fun i ↦ if i.1 = 0 then s else m
  let sσ : Fin r → ℕ := fun k ↦ sizes (σ k)
  have hsum_sizes : ∑ i : Fin r, sizes i = (r - 1) * m + s := by
    let i₀ : Fin r := ⟨0, by omega⟩
    have hsplit := (Finset.add_sum_erase Finset.univ sizes (Finset.mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, sizes i = (r - 1) * m := by
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, sizes i = ∑ _i ∈ Finset.univ.erase i₀, m :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          simp [sizes, hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hi₀ : sizes i₀ = s := by simp [sizes, i₀]
    rw [hsplit, hi₀, herase]; ring
  have hsum_sσ : ∑ k : Fin r, sσ k = (r - 1) * m + s :=
    (Fintype.sum_equiv σ sσ sizes fun _ ↦ rfl).trans hsum_sizes
  refine ⟨hsum_sσ, ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hs hsm
  have hsσ_pos : ∀ k : Fin r, 0 < sσ k := fun k ↦ by
    dsimp only [sσ, sizes]; split_ifs <;> [exact hs; exact hm_pos]
  rw [minDegree_orderedCompleteMultipartite (by omega : 0 < r) hsσ_pos, hsum_sσ]
  congr 1
  let k₁ := σ.symm ⟨1, hr⟩
  have hk₁ : sσ k₁ = m := by simp [sσ, sizes, k₁]
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (hk₁ ▸ Finset.le_sup (Finset.mem_univ k₁))
  dsimp only [sσ, sizes]; split_ifs <;> [exact hsm; exact le_rfl]

/-- **Case 2 bottlegraph step**: given `n = (r - 1) * m + s = η_nat * D` with `η_nat * F_sum < s`
and `c * n ≤ (1 - m / n - η_nat * F_sum / n) * n` and `n / 2 ≥ n₁`, every ordering `σ` of
`sizes := fun i ↦ if i.1 = 0 then s else m` admits a perfect ordered `H`-tiling. -/
private lemma hasPerfectOrderedTiling_flexible_bottlegraph_step {h D p q K₀ n₁ : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) (hflex : IsFlexible H)
    (hD1 : 1 ≤ D) (hp0 : 0 < p) (hpq : p < q) (hK0 : 1 ≤ K₀) (hn1_K0 : n₁ ≤ K₀)
    {η : ℝ} (hη_def : η = 1 / (D : ℝ))
    (hη_F : η * ((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2 : ℕ) :
      ℝ) ≤ 1 / 2)
    (hc_min : almostPerfectOrderedTilingConst H *
        ((((H.intervalChromaticNumber - 1) * q + p) * h * D * K₀ : ℕ) : ℝ) ≤
      ((((H.intervalChromaticNumber - 1) * q + p) * h * D * K₀ : ℕ) : ℝ) -
        ((q * h * D * K₀ : ℕ) : ℝ) -
        ((((H.intervalChromaticNumber - 1) * q + p) * h * K₀ : ℕ) : ℝ) *
          ((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2 : ℕ) : ℝ))
    (hs_gt : (((H.intervalChromaticNumber - 1) * q + p) * h * K₀) *
      (2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2) <
      p * h * D * K₀)
    (hn₁ : ∀ (n : ℕ), n₁ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      almostPerfectOrderedTilingConst H * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G (1 - η * (h : ℝ)))
    (σ : Equiv.Perm (Fin H.intervalChromaticNumber)) :
    let r := H.intervalChromaticNumber
    let m := q * h * D * K₀
    let s := p * h * D * K₀
    let sizes : Fin r → ℕ := fun i ↦ if i.1 = 0 then s else m
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun k ↦ sizes (σ k))) := by
  classical
  let r := H.intervalChromaticNumber
  set m := q * h * D * K₀
  set s := p * h * D * K₀
  set n := ((r - 1) * q + p) * h * D * K₀
  set η_nat := ((r - 1) * q + p) * h * K₀
  set F_sum := 2 * r * (r - 1) * h ^ 2
  let sizes : Fin r → ℕ := fun i ↦ if i.1 = 0 then s else m
  let sσ : Fin r → ℕ := fun k ↦ sizes (σ k)
  let B_σ := orderedCompleteMultipartite sσ
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hs_pos : 0 < s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp0 (by omega)) hD1) hK0
  have hs_le_m : s ≤ m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpq.le))
  obtain ⟨hsum_raw, hmin_raw⟩ := twoSize_perm_sum_and_minDegree hχ hs_pos hs_le_m σ
  have hn_eq : (r - 1) * m + s = n := by dsimp only [m, s, n]; ring
  have hsum_sσ : ∑ k : Fin r, sσ k = n := hsum_raw.trans hn_eq
  have hBσ_min : B_σ.minDegree = n - m := hmin_raw.trans (hn_eq ▸ rfl)
  have hk_le_sσ : ∀ k : Fin r, η_nat * flexibleBaseSizes H k ≤ sσ k := fun k ↦ by
    have h1 : flexibleBaseSizes H k ≤ F_sum := by
      dsimp only [F_sum]; rw [← sum_flexibleBaseSizes hflex]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    have h2 : η_nat * flexibleBaseSizes H k ≤ η_nat * F_sum := Nat.mul_le_mul_left _ h1
    have h3 : s ≤ sσ k := by dsimp only [sσ, sizes]; split_ifs <;> [exact le_rfl; exact hs_le_m]
    exact h2.trans (hs_gt.le.trans h3)
  obtain ⟨X, hX_card, hX_inter⟩ := exists_flexibleBaseSizes_subset hflex hk_le_sσ
  let U : Finset (Fin (∑ j, sσ j)) := Finset.univ \ X
  have hU_add : #U + #X = n := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    change #U + #X = ∑ j, sσ j at hcard
    exact hcard.trans hsum_sσ
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hn_r : (n : ℝ) = (η_nat : ℝ) * (D : ℝ) := by
    dsimp only [n, η_nat]; push_cast; ring
  have hη_eq : (η_nat : ℝ) = η * (n : ℝ) := by
    rw [hη_def, hn_r]; field_simp [hD_ne]
  have hX_half : (#X : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    rw [show (#X : ℝ) = (η_nat : ℝ) * (F_sum : ℝ) by exact_mod_cast hX_card, hη_eq]
    have hmul := mul_le_mul_of_nonneg_right hη_F (Nat.cast_nonneg (α := ℝ) n)
    rwa [mul_right_comm] at hmul
  have hfac : 2 ≤ (r - 1) * q + p := by
    have h1 : 1 ≤ r - 1 := by omega
    have h2 : 1 ≤ (r - 1) * q := Nat.mul_pos h1 (by omega : 0 < q)
    omega
  have hU_ge_n1 : n₁ ≤ #U := by
    have h4 : 4 * n₁ ≤ n := calc
      4 * n₁ ≤ 2 * 2 * 1 * K₀ := by nlinarith
      _ ≤ ((r - 1) * q + p) * h * D * K₀ :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hfac hh2) hD1) le_rfl
    have hU_r : (#U : ℝ) + (#X : ℝ) = (n : ℝ) := by exact_mod_cast hU_add
    have h1 : (n₁ : ℝ) ≤ (#U : ℝ) := by
      have : (4 * n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      linarith
    exact_mod_cast h1
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by
    have hU_r : (#U : ℝ) + (#X : ℝ) = (n : ℝ) := by exact_mod_cast hU_add
    have hn_pos_nat : 1 ≤ n := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
      (by omega)) hD1) hK0
    have hn_pos_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
    have : (0 : ℝ) < (#U : ℝ) := by linarith
    exact_mod_cast this)
  let embU := U.orderEmbOfFin rfl
  let B' := B_σ.comap embU
  have hB'_min : almostPerfectOrderedTilingConst H * (#U : ℝ) ≤ (B'.minDegree : ℝ) := by
    have hmin_ge := minDegree_comap_orderEmbOfFin_ge B_σ hU_ne
    have hm_le_n : m ≤ n := by
      have hq_le : q ≤ (r - 1) * q + p :=
        Nat.le_trans (Nat.le_mul_of_pos_left q (by omega : 0 < r - 1)) (Nat.le_add_right _ p)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq_le))
    have hBσ_r : (B_σ.minDegree : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [hBσ_min, Nat.cast_sub hm_le_n]
    have hU_r : (#U : ℝ) + (#X : ℝ) = (n : ℝ) := by exact_mod_cast hU_add
    have hsum_r : ((∑ j : Fin r, sσ j : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsum_sσ
    have hX_r : (#X : ℝ) = (η_nat : ℝ) * (F_sum : ℝ) := by exact_mod_cast hX_card
    have hUn : (#U : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ U).trans_eq (by rw [Fintype.card_fin, hsum_sσ])
    have hc_nn : 0 ≤ almostPerfectOrderedTilingConst H := almostPerfectOrderedTilingConst_nonneg H
    have hmul := mul_le_mul_of_nonneg_left hUn hc_nn
    linarith
  obtain ⟨ℳ₁, hℳ₁_til, hℳ₁_cov⟩ := hasPropOrderedTiling_iff.mp (hn₁ #U hU_ge_n1 B' hB'_min)
  let gU : OrderedCopy B' B_σ := OrderedCopy.ofStrictMono embU embU.strictMono fun h ↦ h
  obtain ⟨hℳ₁'_til, hℳ₁'_bi, hℳ₁'_card⟩ := isOrderedTiling_map_orderedCopy gU hℳ₁_til
  let ℳ₁' := ℳ₁.image (Finset.image gU)
  let C := ℳ₁'.biUnion id
  have hC_sub : C ⊆ U := fun v hv ↦ by
    change v ∈ ℳ₁'.biUnion id at hv
    dsimp only [ℳ₁'] at hv
    rw [hℳ₁'_bi] at hv
    rcases Finset.mem_image.mp hv with ⟨a, -, rfl⟩
    exact Finset.orderEmbOfFin_mem U rfl a
  let W := U \ C
  have hCW_add : #C + #W = #U := by
    have hcard := Finset.card_sdiff_add_card_eq_card hC_sub
    change #W + #C = #U at hcard
    omega
  have hdvd_n : h ∣ n := ⟨((r - 1) * q + p) * D * K₀, by dsimp only [n]; ring⟩
  have hdvd_X : h ∣ #X := by
    rw [hX_card]
    exact dvd_mul_of_dvd_left ⟨((r - 1) * q + p) * K₀, by dsimp only [η_nat]; ring⟩ _
  have hdvd_U : h ∣ #U := (Nat.dvd_add_left hdvd_X).mp (hU_add.symm ▸ hdvd_n)
  have hdvd_C : h ∣ #C := ⟨#ℳ₁', by
    rw [mul_comm]; simpa [C, Fintype.card_fin] using hℳ₁'_til.card_biUnion⟩
  have hdvd_W : h ∣ #W := (Nat.dvd_add_right hdvd_C).mp (hCW_add.symm ▸ hdvd_U)
  have hW_le : #W ≤ η_nat * h := by
    have hCW_r : (#C : ℝ) + (#W : ℝ) = (#U : ℝ) := by exact_mod_cast hCW_add
    have hC_r : (1 - η * (h : ℝ)) * (#U : ℝ) ≤ (#C : ℝ) := by
      dsimp only [C, ℳ₁']; rw [hℳ₁'_card]
      simpa only [Fintype.card_fin] using hℳ₁_cov
    have hUn : (#U : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ U).trans_eq (by rw [Fintype.card_fin, hsum_sσ])
    have hW_r : (#W : ℝ) ≤ (η_nat : ℝ) * (h : ℝ) := by
      have hηh_nn : 0 ≤ η * (h : ℝ) := by rw [hη_def]; positivity
      have hmul := mul_le_mul_of_nonneg_left hUn hηh_nn
      have hring : η * (h : ℝ) * (n : ℝ) = (η_nat : ℝ) * (h : ℝ) := by rw [mul_right_comm, ← hη_eq]
      linarith
    exact_mod_cast hW_r
  obtain ⟨ℓ, hW_eq_ℓ⟩ := hdvd_W
  have hℓ_le : ℓ ≤ η_nat := by
    have : h * ℓ ≤ h * η_nat := by rw [← hW_eq_ℓ, mul_comm]; exact hW_le
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hdisj_XW : Disjoint X W := Finset.disjoint_left.mpr fun v hvX hvW ↦
    (Finset.mem_sdiff.mp (Finset.sdiff_subset hvW)).2 hvX
  have hXW_til := hasPerfectOrderedTilingOn_flexible_union_block_subset hflex hdisj_XW hℓ_le
    (by rw [hW_eq_ℓ, mul_comm]) hX_inter
  have hC_disj : Disjoint C (X ∪ W) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_left.mpr fun _ hvC hvX ↦ (Finset.mem_sdiff.mp (hC_sub hvC)).2 hvX,
      Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ (Finset.mem_sdiff.mp hv₂).2 hv₁⟩
  have hunion : C ∪ (X ∪ W) = Finset.univ := by
    rw [Finset.union_left_comm C X W, Finset.union_sdiff_of_subset hC_sub]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ X)
  exact hasPerfectOrderedTiling_iff.mpr <| hunion ▸
    HasPerfectOrderedTilingOn.union ⟨ℳ₁', hℳ₁'_til, rfl⟩ hXW_til hC_disj

/-- **Case 2**: `IsFlexible H` precludes
`almostPerfectOrderedTilingConst H < 1 - 1 / H.orderedCriticalChromaticNumber`. -/
private lemma not_almostPerfectConst_lt_of_isFlexible {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) (hflex : IsFlexible H)
    (hχ_le : H.orderedCriticalChromaticNumber ≤ (H.intervalChromaticNumber : ℝ))
    (hc_lt : almostPerfectOrderedTilingConst H < 1 - 1 / H.orderedCriticalChromaticNumber) :
    False := by
  set r := H.intervalChromaticNumber
  set χstar := H.orderedCriticalChromaticNumber
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hr_gt := intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ
  have hχ_pos : 0 < χstar := by
    have hr2 : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    change (H.intervalChromaticNumber : ℝ) - 1 < χstar at hr_gt
    linarith
  obtain ⟨D, p, q, hD1, hp0, hpq, hη_F, hη_c, hs_bound, hq_lo, hq_hi⟩ :=
    exists_flexible_tightness_constants hχ hh2 hc_lt hr_gt hχ_le
  set η : ℝ := 1 / (D : ℝ)
  have hη_pos : 0 < η := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_le
    (H := H) (c := almostPerfectOrderedTilingConst H) (η := η * (h : ℝ)) le_rfl (by positivity)
  set K₀ : ℕ := max n₁ 1
  have hK0 : 1 ≤ K₀ := le_max_right _ _
  have hn1_K0 : n₁ ≤ K₀ := le_max_left _ _
  set m := q * h * D * K₀
  set s := p * h * D * K₀
  set n := ((r - 1) * q + p) * h * D * K₀
  set η_nat := ((r - 1) * q + p) * h * K₀
  set F_sum := 2 * r * (r - 1) * h ^ 2
  let sizes : Fin r → ℕ := fun i ↦ if i.1 = 0 then s else m
  have hm_pos : 0 < m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hD1) hK0
  have hs_pos : 0 < s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp0 (by omega)) hD1) hK0
  have hs_le_m : s ≤ m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpq.le))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hn_r : (n : ℝ) = (η_nat : ℝ) * (D : ℝ) := by
    dsimp only [n, η_nat]; push_cast; ring
  have hη_eq : (η_nat : ℝ) = η * (n : ℝ) := by
    rw [show η = 1 / (D : ℝ) from rfl, hn_r]; field_simp [hD_pos.ne']
  have hn_split : (n : ℝ) = ((r : ℝ) - 1) * (m : ℝ) + (s : ℝ) := by
    dsimp only [n, m, s]; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
  have hnm_eq : (n : ℝ) / (m : ℝ) = (((r - 1) * q + p : ℕ) : ℝ) / (q : ℝ) := by
    dsimp only [n, m]; push_cast; field_simp [hq_pos.ne', hD_pos.ne',
      show (h : ℝ) ≠ 0 by exact_mod_cast (by omega : h ≠ 0),
      show (K₀ : ℝ) ≠ 0 by exact_mod_cast (by omega : K₀ ≠ 0)]
  have hs_gt_real : (η_nat : ℝ) * (F_sum : ℝ) < (s : ℝ) := by
    have h1 : ((r : ℝ) - 1) * (m : ℝ) < (n : ℝ) * (1 - η * (F_sum : ℝ)) := by
      have h2 := (div_lt_iff₀ (by linarith : 0 < 1 - η * (F_sum : ℝ))).mp
        (hs_bound.trans_eq hnm_eq.symm)
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by exact_mod_cast hm_pos : (0 : ℝ) < (m : ℝ))] at h2
      exact h2
    nlinarith
  have hs_gt : η_nat * F_sum < s := by exact_mod_cast hs_gt_real
  have hq_inv : 1 / ((((r - 1) * q + p : ℕ) : ℝ) / (q : ℝ)) < 1 / χstar + η := by
    have h1 : (1 + η * χstar) / χstar = 1 / χstar + η := by field_simp [hχ_pos.ne']
    rw [← h1, ← one_div_div χstar (1 + η * χstar)]
    exact one_div_lt_one_div_of_lt (by positivity) hq_lo
  have hc_min : almostPerfectOrderedTilingConst H * (n : ℝ) ≤
      (n : ℝ) - (m : ℝ) - (η_nat : ℝ) * (F_sum : ℝ) := by
    have hm_n : (m : ℝ) / (n : ℝ) = 1 / ((((r - 1) * q + p : ℕ) : ℝ) / (q : ℝ)) := by
      rw [← hnm_eq, one_div_div]
    have hfac_pos : 0 < (r - 1) * q + p := by
      have h1 : 1 ≤ r - 1 := by omega
      have h2 : 1 ≤ (r - 1) * q := Nat.mul_pos h1 (by omega)
      omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hfac_pos (by omega)) hD1) hK0
    have hdiv : (m : ℝ) < (1 / χstar + η) * (n : ℝ) := by
      have := mul_lt_mul_of_pos_right (hm_n ▸ hq_inv) hn_pos_r
      rwa [div_mul_cancel₀ _ hn_pos_r.ne'] at this
    have hc_le : almostPerfectOrderedTilingConst H ≤ 1 - 1 / χstar - η - η * (F_sum : ℝ) := by
      linarith
    have h_ub : almostPerfectOrderedTilingConst H * (n : ℝ) ≤
        (1 - 1 / χstar - η - η * (F_sum : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)
    nlinarith
  have hbot : H.IsSimpleBottlegraph sizes := by
    refine isSimpleBottlegraph_iff.mpr ⟨by omega, fun i ↦ by
      dsimp only [sizes]; split_ifs <;> [exact hs_pos; exact hm_pos], fun σ ↦ ?_⟩
    exact hasPerfectOrderedTiling_flexible_bottlegraph_step hχ hflex hD1 hp0 hpq hK0 hn1_K0
      rfl hη_F hc_min hs_gt hn₁ σ
  have hcr_le := orderedCriticalChromaticNumber_le_of_isBottlegraph hχ hbot.isBottlegraph
  have hsum_sizes : (∑ i : Fin r, (sizes i : ℝ)) = (n : ℝ) := by
    let i₀ : Fin r := ⟨0, by omega⟩
    have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ (sizes i : ℝ))
      (Finset.mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, (sizes i : ℝ) = ((r : ℝ) - 1) * (m : ℝ) := by
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, (sizes i : ℝ) =
          ∑ _i ∈ Finset.univ.erase i₀, (m : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          simp [sizes, hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r),
        Nat.cast_one]
    have hi₀ : (sizes i₀ : ℝ) = (s : ℝ) := by simp [sizes, i₀]
    rw [hsplit, hi₀, herase, hn_split]; ring
  have hcr_B : (completeMultipartiteGraph fun i : Fin r ↦ Fin (sizes i)).criticalChromaticNumber =
      (n : ℝ) / (m : ℝ) := by
    rw [criticalChromaticNumber_completeMultipartite_bottlegraph hχ ⟨0, by omega⟩ sizes hm_pos
        (by simp [sizes, hs_pos]) (by simp [sizes, hs_le_m])
        (fun i hi ↦ by simp [sizes, show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]),
      hsum_sizes]
  rw [hcr_B, hnm_eq] at hcr_le
  linarith

private lemma card_biUnion_le_of_prefix_hit {h r K M y : ℕ} {H : SimpleGraph (Fin h)}
    (i : Fin (r - 1)) (hy0 : 0 < y) (hge : (i.1 + 1) * h ≤ r * y)
    (hfixed : ∀ c : Fin h → Fin r, H.IsMonotoneIntervalColoring c →
      y ≤ #(Finset.univ.filter fun u : Fin h ↦ (c u : ℕ) ≤ i.1))
    {sizes : Fin r → ℕ}
    (hsizes_pref : ∀ j : Fin r, j.1 < r - 1 → sizes j = (K - 1) * M)
    {ℳ : Finset (Finset (Fin (∑ j : Fin r, sizes j)))}
    (hℳ_til : H.IsOrderedTiling (orderedCompleteMultipartite sizes) ℳ) :
    #(ℳ.biUnion id) ≤ r * (K - 1) * M := by
  classical
  let pref : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1
  let P : Finset (Fin (∑ j : Fin r, sizes j)) :=
    Finset.univ.filter fun v ↦ (intervalPart sizes v).1 ≤ i.1
  have hP_card : #P = (i.1 + 1) * ((K - 1) * M) := by
    have hEq : P = pref.biUnion (intervalBlock sizes) := by ext v; simp [P, pref]
    have hdisj : (pref : Set (Fin r)).PairwiseDisjoint (intervalBlock sizes) :=
      fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun v hva hvb ↦ hab
        (((mem_intervalBlock sizes a v).mp hva).symm.trans ((mem_intervalBlock sizes b v).mp hvb))
    have hcongr : ∀ j ∈ pref, #(intervalBlock sizes j) = (K - 1) * M := fun j hj ↦ by
      have hj_lt : j.1 < r - 1 := lt_of_le_of_lt (Finset.mem_filter.mp hj).2 i.isLt
      rw [card_intervalBlock, hsizes_pref j hj_lt]
    have hpref_card : #pref = i.1 + 1 := by
      have hmap : pref = Finset.univ.map ⟨fun k : Fin (i.1 + 1) ↦ ⟨k.1, by have := i.isLt; omega⟩,
          fun _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq)⟩ := by
        ext j; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, Fin.ext rfl⟩,
          fun ⟨k, hk⟩ ↦ by rw [← congrArg Fin.val hk]; exact Nat.le_of_lt_succ k.isLt⟩
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hEq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcongr, Finset.sum_const,
      hpref_card, smul_eq_mul]
  have htile_hit : ∀ S ∈ ℳ, y ≤ #(S ∩ P) := fun S hS ↦ by
    rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ_til).2 S hS) with ⟨f, hf⟩
    have hcS : H.IsMonotoneIntervalColoring (intervalPart sizes ∘ f) :=
      (isMonotoneIntervalColoring_intervalPart sizes).comp_orderedCopy f
    have himg : (Finset.univ.filter fun w : Fin h ↦ ((intervalPart sizes ∘ f) w : ℕ) ≤ i.1).image
        (f : Fin h → _) ⊆ S ∩ P := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      rw [Finset.mem_filter] at hw
      exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp (hf ▸ Set.mem_range_self w),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩
    calc y ≤ #(Finset.univ.filter fun w : Fin h ↦ ((intervalPart sizes ∘ f) w : ℕ) ≤ i.1) :=
          hfixed _ hcS
      _ = #((Finset.univ.filter fun w : Fin h ↦ ((intervalPart sizes ∘ f) w : ℕ) ≤ i.1).image
            (f : Fin h → _)) := (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ #(S ∩ P) := Finset.card_le_card himg
  have hsum_hit : #ℳ * y ≤ #P := by
    have hdisj : (ℳ : Set (Finset _)).PairwiseDisjoint (fun S ↦ S ∩ P) :=
      fun A hA B hB hne ↦ Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        ((isOrderedTiling_iff.mp hℳ_til).1 hA hB hne)
    have hsub : ℳ.biUnion (fun S ↦ S ∩ P) ⊆ P :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
    calc #ℳ * y = ∑ _S ∈ ℳ, y := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ S ∈ ℳ, #(S ∩ P) := Finset.sum_le_sum htile_hit
      _ = #(ℳ.biUnion (fun S ↦ S ∩ P)) := (Finset.card_biUnion hdisj).symm
      _ ≤ #P := Finset.card_le_card hsub
  have hmul : y * #(ℳ.biUnion id) ≤ y * (r * (K - 1) * M) := by
    calc y * #(ℳ.biUnion id) = (#ℳ * y) * h := by
          rw [hℳ_til.card_biUnion, Fintype.card_fin]; ring
      _ ≤ #P * h := Nat.mul_le_mul_right h hsum_hit
      _ = ((i.1 + 1) * h) * ((K - 1) * M) := by rw [hP_card]; ring
      _ ≤ (r * y) * ((K - 1) * M) := Nat.mul_le_mul_right _ hge
      _ = y * (r * (K - 1) * M) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hy0

/-- **Case 3 directional lower bound**: if every minimum interval coloring of `H` places at least
`y ≥ ((i + 1) * h) / r` vertices in colors `≤ i`, then `1 - 1 / r ≤ c_<(H)`. -/
private lemma one_sub_inv_le_almostPerfectOrderedTilingConst_of_prefix_ge {h r : ℕ}
    (H : SimpleGraph (Fin h)) (hr2 : 2 ≤ r)
    (i : Fin (r - 1)) {y : ℕ} (hy0 : 0 < y) (hge : (i.1 + 1) * h ≤ r * y)
    (hfixed : ∀ c : Fin h → Fin r, H.IsMonotoneIntervalColoring c →
      y ≤ #(Finset.univ.filter fun u : Fin h ↦ (c u : ℕ) ≤ i.1)) :
    1 - 1 / (r : ℝ) ≤ almostPerfectOrderedTilingConst H := by
  classical
  refine le_almostPerfectOrderedTilingConst_of_counterexamples fun c' hc' ↦ ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdiff_pos : 0 < 1 - 1 / (r : ℝ) - c' := sub_pos.mpr hc'
  set K : ℕ := max 2 ⌈((r : ℝ) - 1) / ((r : ℝ) * (1 - 1 / (r : ℝ) - c'))⌉₊
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (2 * (K : ℝ)), by positivity, fun n₀ ↦ ?_⟩
  set M : ℕ := max n₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  set n : ℕ := r * K * M
  have hn_ge : n₀ ≤ n := le_trans (le_max_left _ _)
    (Nat.le_mul_of_pos_left M (Nat.mul_pos (by omega) (by omega)))
  let sizes : Fin r → ℕ := fun j ↦ if j.1 < r - 1 then (K - 1) * M else (K + (r - 1)) * M
  have hs_pos : ∀ j : Fin r, 0 < sizes j := fun j ↦ by
    dsimp only [sizes]; split_ifs
    · exact Nat.mul_pos (by omega) hM1
    · exact Nat.mul_pos (by omega) hM1
  have hsum_sizes : ∑ j : Fin r, sizes j = n := by
    let jLast : Fin r := ⟨r - 1, by omega⟩
    have hsplit := (Finset.add_sum_erase Finset.univ sizes (Finset.mem_univ jLast)).symm
    have herase : ∑ j ∈ Finset.univ.erase jLast, sizes j = (r - 1) * ((K - 1) * M) := by
      have hcongr : ∑ j ∈ Finset.univ.erase jLast, sizes j =
          ∑ _j ∈ Finset.univ.erase jLast, (K - 1) * M :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj_lt : j.1 < r - 1 := by
            have hne : j ≠ jLast := (Finset.mem_erase.mp hj).1
            have := j.isLt
            exact lt_of_le_of_ne (by omega) (fun hEq ↦ hne (Fin.ext hEq))
          simp [sizes, hj_lt]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jLast),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hjLast : sizes jLast = (K + (r - 1)) * M := by simp [sizes, jLast]
    rw [hsplit, hjLast, herase]
    have hmul : (r - 1) * (K - 1) + (K + (r - 1)) = r * K := by
      calc (r - 1) * (K - 1) + (K + (r - 1))
          = (r - 1) * ((K - 1) + 1) + K := by ring
        _ = (r - 1) * K + K := by rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
        _ = r * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    calc (K + (r - 1)) * M + (r - 1) * ((K - 1) * M)
        = ((r - 1) * (K - 1) + (K + (r - 1))) * M := by ring
      _ = n := by rw [hmul]
  let e : Fin n ≃o Fin (∑ j : Fin r, sizes j) := Fin.castOrderIso hsum_sizes.symm
  let G : SimpleGraph (Fin n) := (orderedCompleteMultipartite sizes).comap e
  have hadj : ∀ u v : Fin n, G.Adj u v ↔ (orderedCompleteMultipartite sizes).Adj (e u) (e v) :=
    fun _ _ ↦ Iff.rfl
  have hG_iso : G ≃g orderedCompleteMultipartite sizes :=
    { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  have hmin_eq : G.minDegree = n - (K + (r - 1)) * M := by
    rw [SimpleGraph.Iso.minDegree_eq hG_iso,
      minDegree_orderedCompleteMultipartite (by omega : 0 < r) hs_pos, hsum_sizes]
    congr 1
    let jLast : Fin r := ⟨r - 1, by omega⟩
    have hjLast : sizes jLast = (K + (r - 1)) * M := by simp [sizes, jLast]
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_)
      (hjLast ▸ Finset.le_sup (Finset.mem_univ jLast))
    dsimp only [sizes]; split_ifs
    · exact Nat.mul_le_mul_right M (by omega)
    · exact le_rfl
  have hdeg_ge : c' * (n : ℝ) ≤ (G.minDegree : ℝ) := by
    have hK_ceil : ((r : ℝ) - 1) / ((r : ℝ) * (1 - 1 / (r : ℝ) - c')) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
    have hK_bnd : ((r : ℝ) - 1) / ((r : ℝ) * (K : ℝ)) ≤ 1 - 1 / (r : ℝ) - c' := by
      rw [div_le_iff₀ (mul_pos hr_pos hK_pos)]
      have h1 := (div_le_iff₀ (mul_pos hr_pos hdiff_pos)).mp hK_ceil
      linarith
    have hkr_le : K + (r - 1) ≤ r * K := by
      have hr1 : 1 ≤ r := by omega
      calc K + (r - 1) ≤ K + (r - 1) * K :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right (r - 1) (by omega)) K
        _ = (1 + (r - 1)) * K := by ring
        _ = r * K := by rw [Nat.add_comm 1 (r - 1), Nat.sub_add_cancel hr1]
    have hmin_le : (K + (r - 1)) * M ≤ n := by
      calc (K + (r - 1)) * M ≤ (r * K) * M := Nat.mul_le_mul_right M hkr_le
        _ = n := rfl
    have hmin_r : (G.minDegree : ℝ) =
        (1 - 1 / (r : ℝ) - ((r : ℝ) - 1) / ((r : ℝ) * (K : ℝ))) * (n : ℝ) := by
      rw [hmin_eq, Nat.cast_sub hmin_le]
      dsimp only [n]; push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      field_simp [hr_pos.ne', hK_pos.ne']; ring
    rw [hmin_r]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  refine ⟨n, hn_ge, G, inferInstance, hdeg_ge, fun hprop ↦ ?_⟩
  obtain ⟨ℳ, hℳ_til, hℳ_cov⟩ := hasPropOrderedTiling_iff.mp
    (hasPropOrderedTiling_of_orderIso e hadj hprop)
  have hbi_nat : #(ℳ.biUnion id) ≤ r * (K - 1) * M :=
    card_biUnion_le_of_prefix_hit i hy0 hge hfixed
      (fun j hj_lt ↦ by simp [sizes, hj_lt]) hℳ_til
  have hsum_r : ((∑ j : Fin r, sizes j : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsum_sizes
  rw [Fintype.card_fin, hsum_r] at hℳ_cov
  have hcov_ub : (#(ℳ.biUnion id) : ℝ) ≤ (1 - 1 / (K : ℝ)) * (n : ℝ) := by
    have h1 : (#(ℳ.biUnion id) : ℝ) ≤ ((r * (K - 1) * M : ℕ) : ℝ) := by exact_mod_cast hbi_nat
    have h2 : ((r * (K - 1) * M : ℕ) : ℝ) = (1 - 1 / (K : ℝ)) * (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      dsimp only [n]; push_cast; field_simp [hK_pos.ne']
    linarith
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1
  have hlt_frac : 1 - 1 / (K : ℝ) < 1 - 1 / (2 * (K : ℝ)) := by
    have : 1 / (2 * (K : ℝ)) < 1 / (K : ℝ) :=
      one_div_lt_one_div_of_lt hK_pos (by linarith)
    linarith
  nlinarith

/-- **Case 3**: `¬ IsFlexible H` and `H.orderedCriticalChromaticNumber ≤ r` preclude
`almostPerfectOrderedTilingConst H < 1 - 1 / H.orderedCriticalChromaticNumber`. -/
private lemma not_almostPerfectConst_lt_of_not_isFlexible {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) (hnf : ¬ IsFlexible H)
    (hχ_le : H.orderedCriticalChromaticNumber ≤ (H.intervalChromaticNumber : ℝ))
    (hc_lt : almostPerfectOrderedTilingConst H < 1 - 1 / H.orderedCriticalChromaticNumber) :
    False := by
  have hcr_eq : H.orderedCriticalChromaticNumber = (H.intervalChromaticNumber : ℝ) := by
    refine le_antisymm hχ_le ?_
    by_contra hlt; push Not at hlt
    exact hnf (IsFlexible.of_orderedCriticalChromaticNumber_lt hχ hlt)
  rw [hcr_eq] at hc_lt
  obtain ⟨i, y, hy0, hy_lt_h, hy_fixed⟩ := exists_fixed_prefix_card_of_not_isFlexible hχ hnf
  by_cases hle : (i.1 + 1) * h ≤ H.intervalChromaticNumber * y
  · have hbound := one_sub_inv_le_almostPerfectOrderedTilingConst_of_prefix_ge H hχ i hy0 hle
      fun c hc ↦ (hy_fixed c hc).ge
    linarith
  · push Not at hle
    have hge_rev : (i.rev.1 + 1) * h ≤ H.intervalChromaticNumber * (h - y) := by
      have hi_lt : i.1 < H.intervalChromaticNumber - 1 := i.isLt
      have hval : i.rev.1 + 1 = H.intervalChromaticNumber - (i.1 + 1) := by
        rw [Fin.val_rev]; omega
      rw [hval, Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
      omega
    have hy'_pos : 0 < h - y := Nat.sub_pos_of_lt hy_lt_h
    have hfixed_rev : ∀ c : Fin h → Fin H.intervalChromaticNumber,
        (reverseOrderedGraph H).IsMonotoneIntervalColoring c →
        h - y ≤ #(Finset.univ.filter fun u : Fin h ↦ (c u : ℕ) ≤ i.rev.1) := fun c hc ↦ by
      let c₀ : Fin h → Fin H.intervalChromaticNumber := fun u ↦ (c u.rev).rev
      have hc₀ : H.IsMonotoneIntervalColoring c₀ := by
        simpa only [reverseOrderedGraph_reverseOrderedGraph, c₀] using hc.reverse
      have hsplit : #(Finset.univ.filter fun u : Fin h ↦ (c₀ u : ℕ) ≤ i.1) +
          #(Finset.univ.filter fun u : Fin h ↦ ¬ ((c₀ u : ℕ) ≤ i.1)) = h := by
        simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h)))
          fun u ↦ (c₀ u : ℕ) ≤ i.1
      have himg : (Finset.univ.filter fun u : Fin h ↦ ¬ ((c₀ u : ℕ) ≤ i.1)).map
            Fin.revPerm.toEmbedding =
          Finset.univ.filter fun v : Fin h ↦ (c v : ℕ) ≤ i.rev.1 := by
        ext v; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding, Fin.revPerm_apply]
        have hi_lt : i.1 < H.intervalChromaticNumber - 1 := i.isLt
        have hcond : ∀ w : Fin h, (¬ ((c₀ w : ℕ) ≤ i.1)) ↔ (c w.rev : ℕ) ≤ i.rev.1 := fun w ↦ by
          have hw_lt : (c w.rev : ℕ) < H.intervalChromaticNumber := (c w.rev).isLt
          simp only [c₀, Fin.val_rev]; omega
        exact ⟨fun ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ (by simpa using (hcond u).mp hu),
          fun hv ↦ ⟨v.rev, (hcond v.rev).mpr (by simpa using hv), by simp⟩⟩
      have hy_compl : #(Finset.univ.filter fun u : Fin h ↦ ¬ ((c₀ u : ℕ) ≤ i.1)) = h - y := by
        have := hy_fixed c₀ hc₀; omega
      rw [← himg, Finset.card_map, hy_compl]
    have hbound := one_sub_inv_le_almostPerfectOrderedTilingConst_of_prefix_ge
      (reverseOrderedGraph H) hχ i.rev hy'_pos hge_rev hfixed_rev
    rw [almostPerfectOrderedTilingConst_reverseOrderedGraph] at hbound
    linarith

end TightnessCases

/-! ### 4. Main Tightness Theorem -/

section MainTheorem

/-- **Tightness of the Balogh–Li–Treglown almost-perfect ordered tiling threshold**: for every
ordered graph `H` on `Fin h` with `2 ≤ H.intervalChromaticNumber`,
`almostPerfectOrderedTilingConst H = 1 - 1 / H.orderedCriticalChromaticNumber`. -/
theorem almostPerfectOrderedTilingConst_eq_of_two_le {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    almostPerfectOrderedTilingConst H = 1 - 1 / H.orderedCriticalChromaticNumber := by
  refine le_antisymm (almostPerfectOrderedTilingConst_le_orderedCriticalChromaticNumber H hχ) ?_
  by_contra hc_lt
  push Not at hc_lt
  rcases lt_or_ge (H.intervalChromaticNumber : ℝ) H.orderedCriticalChromaticNumber with hlt | hle
  · exact not_almostPerfectConst_lt_of_intervalChromaticNumber_lt H hχ hlt hc_lt
  · by_cases hflex : IsFlexible H
    · exact not_almostPerfectConst_lt_of_isFlexible H hχ hflex hle hc_lt
    · exact not_almostPerfectConst_lt_of_not_isFlexible H hχ hflex hle hc_lt

end MainTheorem

end Papers.arxiv_2112_02909
