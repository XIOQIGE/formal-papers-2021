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
public import Papers.arxiv_2112_02909.LocalBarrier
public import Mathlib.Data.Finset.Sort

import Papers.arxiv_2112_02909.Absorbing
import Papers.arxiv_2112_02909.ExtremalConstructions
import Papers.arxiv_2112_02909.Flexibility
import Papers.arxiv_2112_02909.Properties
import PaperLib.Combinatorics.OrderedGraph.AlmostPerfectTiling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Dirac-Type Theorems for Ordered Graph Tilings and Vertex Covers

Asymptotic minimum-degree thresholds for perfect `H`-tilings and vertex `H`-covers in ordered
graphs proved by Andrea Freschi and Andrew Treglown (*Dirac-type results for tilings and coverings
in ordered graphs*, `arXiv:2112.02909`) under standard Lean axioms:

1. **Perfection engine & general upper bound**: combining an absorbing set with an almost-perfect
   tiling on `V(G) \ Abs` (`hasPerfectOrderedTiling_of_absorbing_and_almost_perfect`), the upper
   bound `orderedTilingThreshold_le_max_bound`, and
   `orderedTilingThreshold_eq_zero_of_intervalChromaticNumber_le_one`.
2. **Perfect ordered tiling trichotomy**: sharp bounds in all three regimes
   (`orderedTilingThreshold_case_one`, `orderedTilingThreshold_case_two`,
   `orderedTilingThreshold_case_three`) and `orderedTilingThreshold_asymptotics`.
3. **Ordered vertex-cover dichotomy**: upper bound via ordered absorbing sets
   (`hasOrderedCover_of_minDegree_ge_intervalChromaticNumber`,
   `orderedCoverThreshold_le_of_hasLocalBarrier`), sharp bounds without and with local barriers,
   `orderedCoverThreshold_asymptotics`, and
   `orderedCoverThreshold_eq_zero_of_intervalChromaticNumber_le_one`.
4. **Explicit complete multipartite tiling thresholds**: closed-form asymptotics when the first or
   last part is smallest and for all complete `3`-partite ordered graphs, plus concrete witnesses.

## Main declarations

- `blt_almost_perfect_tiling`, `hasPerfectOrderedTiling_of_absorbing_and_almost_perfect`,
  `orderedTilingThreshold_le_max_bound`,
  `orderedTilingThreshold_eq_zero_of_intervalChromaticNumber_le_one`,
  `orderedTilingThreshold_case_one`, `orderedTilingThreshold_case_two`,
  `orderedTilingThreshold_case_three`, `orderedTilingThreshold_asymptotics`.
- `hasOrderedCover_of_minDegree_ge_intervalChromaticNumber`,
  `orderedCoverThreshold_le_of_hasLocalBarrier`,
  `orderedCoverThreshold_bounds_of_not_hasLocalBarrier`,
  `orderedCoverThreshold_bounds_of_hasLocalBarrier`, `orderedCoverThreshold_asymptotics`,
  `orderedCoverThreshold_eq_zero_of_intervalChromaticNumber_le_one`.
- `orderedTilingThreshold_orderedCompleteMultipartite_first_min`,
  `orderedTilingThreshold_orderedCompleteMultipartite_last_min`,
  `orderedTilingThreshold_orderedCompleteMultipartite_three_left`,
  `orderedTilingThreshold_orderedCompleteMultipartite_three_right`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
- `\label{BalLiTre1}` (lines 215–219): `blt_almost_perfect_tiling`.
- `\label{mainthm}` & Section 4 (lines 252–263, 817–824, 843–876):
  `hasPerfectOrderedTiling_of_absorbing_and_almost_perfect`, `orderedTilingThreshold_le_max_bound`,
  `orderedTilingThreshold_case_one`, `orderedTilingThreshold_case_two`,
  `orderedTilingThreshold_case_three`, `orderedTilingThreshold_asymptotics`.
- `\label{thmcover}` & Section 9.2 (lines 294–302, 1516–1529):
  `orderedCoverThreshold_le_of_hasLocalBarrier`,
  `orderedCoverThreshold_bounds_of_not_hasLocalBarrier`,
  `orderedCoverThreshold_bounds_of_hasLocalBarrier`, `orderedCoverThreshold_asymptotics`.
- Section 10 explicit threshold theorem (lines 1814–1826):
  `orderedTilingThreshold_orderedCompleteMultipartite_first_min`,
  `orderedTilingThreshold_orderedCompleteMultipartite_last_min`,
  `orderedTilingThreshold_orderedCompleteMultipartite_three_left`,
  `orderedTilingThreshold_orderedCompleteMultipartite_three_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

/-! ### 1. Absorbing + almost-perfect-tiling perfection engine and general upper bound -/

section PerfectionEngine

/-- **Balogh–Li–Treglown almost-perfect ordered tiling**: for every nonempty ordered graph `H` on
`Fin h` (`1 ≤ h`) and every `η > 0`, every sufficiently large ordered graph `G` on `Fin n` with
`(1 - 1 / χ_cr^*(H)) * n ≤ G.minDegree` contains an ordered `H`-tiling covering at least
`(1 - η) * n` vertices. -/
theorem blt_almost_perfect_tiling {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G (1 - η) := by
  by_cases hχ : 2 ≤ H.intervalChromaticNumber
  · exact SimpleGraph.blt_almost_perfect_ordered_tiling H hχ hη
  · have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
    have hr1 := le_antisymm (by omega) (one_le_intervalChromaticNumber H)
    obtain ⟨n₀, hn₀⟩ := SimpleGraph.blt_almost_perfect_ordered_tiling_of_eq_bot hh H
      (intervalChromaticNumber_eq_one_iff.mp hr1) hη
    exact ⟨n₀, fun n hn G _ _ ↦ hn₀ n hn G⟩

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
    exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦
        let ⟨x, hx, hEq⟩ := mem_image.mp hv; ⟨x, ⟨S, hS, hx⟩, hEq⟩,
      fun ⟨x, ⟨S, hS, hx⟩, hEq⟩ ↦ ⟨S.image g, ⟨S, hS, rfl⟩, mem_image.mpr ⟨x, hx, hEq⟩⟩⟩
  refine ⟨isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩,
    hbi, by rw [hbi, card_image_of_injective _ g.injective]⟩
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_image.mp hv₁ with ⟨x, hx, rfl⟩; rcases mem_image.mp hv₂ with ⟨y, hy, hEq⟩
    exact Finset.disjoint_left.mp (hdisj hS hT fun hST ↦ hne (hST ▸ rfl)) hx (g.injective hEq ▸ hy)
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
  have : Nonempty (Fin #U) := Fin.pos_iff_nonempty.mp hU.card_pos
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

/-- **Absorbing + almost-perfect-tiling perfection principle**: if `h ∣ n`, `Abs` is an ordered
`H`-absorbing set in `G` for all disjoint `W` with `h ∣ #W` and `#W ≤ ν ^ 3 * n` (`0 ≤ ν`), and
`G[Finset.univ \ Abs]` admits a `(1 - ν ^ 3)`-proportional ordered `H`-tiling, then `G` admits a
perfect ordered `H`-tiling. -/
theorem hasPerfectOrderedTiling_of_absorbing_and_almost_perfect {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} (hdvd : h ∣ n)
    {Abs : Finset (Fin n)} {ν : ℝ} (hν : 0 ≤ ν)
    (hAbs : ∀ W : Finset (Fin n), Disjoint W Abs → h ∣ #W →
      (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) → H.IsOrderedAbsorbingSet G Abs W)
    (hprop : H.HasPropOrderedTiling
      (G.comap ((Finset.univ \ Abs).orderEmbOfFin rfl)) (1 - ν ^ 3)) :
    H.HasPerfectOrderedTiling G := by
  have hAbs0 := hAbs ∅ (disjoint_empty_left Abs) (dvd_zero h)
    (by rw [card_empty, Nat.cast_zero]; positivity)
  have hdvd_Abs : h ∣ #Abs := by simpa using (isOrderedAbsorbingSet_iff.mp hAbs0).1.dvd_card
  let U : Finset (Fin n) := Finset.univ \ Abs
  have hU_add : #U + #Abs = n := by simpa [U] using card_sdiff_add_card_eq_card (subset_univ Abs)
  let emb := U.orderEmbOfFin rfl
  let g : OrderedCopy (G.comap emb) G := OrderedCopy.ofStrictMono emb emb.strictMono fun h ↦ h
  obtain ⟨ℳ₁, hℳ₁_til, hℳ₁_cov⟩ := hasPropOrderedTiling_iff.mp hprop
  obtain ⟨hℳ₁'_til, hℳ₁'_bi, hℳ₁'_card⟩ := isOrderedTiling_map_orderedCopy g hℳ₁_til
  let ℳ₁' := ℳ₁.image (Finset.image g)
  let C := ℳ₁'.biUnion id
  have hC_sub : C ⊆ U := fun v hv ↦ by
    change v ∈ ℳ₁'.biUnion id at hv; dsimp only [ℳ₁'] at hv; rw [hℳ₁'_bi] at hv
    rcases mem_image.mp hv with ⟨a, -, rfl⟩; exact orderEmbOfFin_mem U rfl a
  let W := U \ C
  have hW_disj : Disjoint W Abs := disjoint_left.mpr fun _ hv ↦ (mem_sdiff.mp (sdiff_subset hv)).2
  have hdvd_U : h ∣ #U := (Nat.dvd_add_left hdvd_Abs).mp (hU_add.symm ▸ hdvd)
  have hdvd_C : h ∣ #C :=
    ⟨#ℳ₁', by rw [mul_comm]; simpa [C, Fintype.card_fin] using hℳ₁'_til.card_biUnion⟩
  have hCW_add : #C + #W = #U := by
    have hcard := card_sdiff_add_card_eq_card hC_sub; change #W + #C = #U at hcard; omega
  have hdvd_W : h ∣ #W := (Nat.dvd_add_right hdvd_C).mp (hCW_add.symm ▸ hdvd_U)
  have hW_le : (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) := by
    have hCW_r : (#C : ℝ) + (#W : ℝ) = (#U : ℝ) := by exact_mod_cast hCW_add
    have hC_r : (1 - ν ^ 3) * (#U : ℝ) ≤ (#C : ℝ) := by
      dsimp only [C, ℳ₁']; rw [hℳ₁'_card]; simpa only [Fintype.card_fin] using hℳ₁_cov
    have hUn : (#U : ℝ) ≤ (n : ℝ) :=
      by exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin n)
    nlinarith [pow_nonneg hν 3]
  have hWAbs_til := (isOrderedAbsorbingSet_iff.mp (hAbs W hW_disj hdvd_W hW_le)).2
  have hC_disj : Disjoint C (W ∪ Abs) := disjoint_union_right.mpr
    ⟨disjoint_left.mpr fun _ hv₁ hv₂ ↦ (mem_sdiff.mp hv₂).2 hv₁,
      disjoint_left.mpr fun _ hvC hvAbs ↦ (mem_sdiff.mp (hC_sub hvC)).2 hvAbs⟩
  have hunion : C ∪ (W ∪ Abs) = Finset.univ := by
    rw [← union_assoc, union_sdiff_of_subset hC_sub]; exact sdiff_union_of_subset (subset_univ Abs)
  exact hasPerfectOrderedTiling_iff.mpr <| hunion ▸
    HasPerfectOrderedTilingOn.union ⟨ℳ₁', hℳ₁'_til, rfl⟩ hWAbs_til hC_disj

private lemma orderedTilingThreshold_le_of_absorbing_family {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {c : ℝ}
    (hc_cr : 1 - 1 / H.orderedCriticalChromaticNumber ≤ c)
    (habs_fam : ∀ {η' : ℝ}, 0 < η' → ∃ (n₀ : ℕ) (ν : ℝ), 0 < ν ∧ ν ≤ η' ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (c + η') * (n : ℝ) ≤ (G.minDegree : ℝ) →
        ∃ Abs : Finset (Fin n), (#Abs : ℝ) ≤ ν * (n : ℝ) ∧
          ∀ W : Finset (Fin n), Disjoint W Abs → h ∣ #W →
            (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) → H.IsOrderedAbsorbingSet G Abs W)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → h ∣ n →
      (orderedTilingThreshold H n : ℝ) ≤ (c + η) * (n : ℝ) := by
  classical
  have hcr_gt1 : 1 < H.orderedCriticalChromaticNumber := by
    have : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    linarith [intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ]
  have hc_cr_nn : 0 ≤ 1 - 1 / H.orderedCriticalChromaticNumber := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hcr_gt1.le
  set η₁ : ℝ := min (η / 2) (1 / 2)
  have hη₁_pos : 0 < η₁ := lt_min (half_pos hη) (by norm_num)
  obtain ⟨n_abs, ν, hν_pos, hν_le, habs⟩ := habs_fam hη₁_pos
  obtain ⟨n_apt, hapt⟩ := SimpleGraph.blt_almost_perfect_ordered_tiling H hχ (pow_pos hν_pos 3)
  refine ⟨max (max n_abs (2 * n_apt)) (max 2 ⌈2 / η⌉₊), fun n hn hdvd ↦ ?_⟩
  let thr : ℕ := ⌈(c + η₁) * (n : ℝ)⌉₊
  have hthr_le : orderedTilingThreshold H n ≤ thr := orderedTilingThreshold_le_of_forall
    fun G _ hdeg ↦ by
      obtain ⟨Abs, hAbs_le, hAbs_spec⟩ := habs n
        ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) G
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hdeg))
      let U : Finset (Fin n) := Finset.univ \ Abs
      have hU_nat : #U + #Abs = n := by
        simpa [U] using card_sdiff_add_card_eq_card (subset_univ Abs)
      have hU_add : (#U : ℝ) + (#Abs : ℝ) = (n : ℝ) := by exact_mod_cast hU_nat
      have hν_half : ν ≤ 1 / 2 := hν_le.trans (min_le_right _ _)
      have hU_half : (1 / 2 : ℝ) * (n : ℝ) ≤ (#U : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hU_ne : U.Nonempty := card_pos.mp <| Nat.cast_pos (α := ℝ).mp <| by
        have : (2 : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
        linarith
      have hU_apt : n_apt ≤ #U := Nat.cast_le (α := ℝ).mp <| by
        have : (2 * n_apt : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
        linarith
      have hG'_deg : (1 - 1 / H.orderedCriticalChromaticNumber) * (#U : ℝ) ≤
          ((G.comap (U.orderEmbOfFin rfl)).minDegree : ℝ) := by
        have hmin := minDegree_comap_orderEmbOfFin_ge G hU_ne
        have hdeg_r : (c + η₁) * (n : ℝ) ≤ (G.minDegree : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hdeg)
        have hUn : (#U : ℝ) ≤ (n : ℝ) :=
          by exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin n)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact hasPerfectOrderedTiling_of_absorbing_and_almost_perfect hdvd hν_pos.le hAbs_spec
        (hapt #U hU_apt (G.comap (U.orderEmbOfFin rfl)) hG'_deg)
  have hthr_lt : (thr : ℝ) < (c + η₁) * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith [hc_cr_nn, hc_cr, hη₁_pos]) (Nat.cast_nonneg n))
  have h1_le : 1 ≤ (η / 2) * (n : ℝ) := by
    linarith [(div_le_iff₀ hη).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))]
  have hle_cast : (orderedTilingThreshold H n : ℝ) ≤ (thr : ℝ) := Nat.cast_le.mpr hthr_le
  nlinarith [min_le_left (η / 2) (1 / 2), Nat.cast_nonneg (α := ℝ) n]

/-- **General perfect ordered tiling upper bound**: for every ordered graph `H` on `Fin h` with
`2 ≤ H.intervalChromaticNumber` and every `η > 0`, `orderedTilingThreshold H n ≤
(1 - 1 / max (χ_<(H)) (χ_cr^*(H)) + η) * n` for all sufficiently large `n` divisible by `h`. -/
theorem orderedTilingThreshold_le_max_bound {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → h ∣ n →
      (orderedTilingThreshold H n : ℝ) ≤
        (1 - 1 / max (H.intervalChromaticNumber : ℝ) H.orderedCriticalChromaticNumber + η) *
          (n : ℝ) := by
  have hh1 : 1 ≤ h := (by omega : 1 ≤ H.intervalChromaticNumber).trans
    ((H.intervalChromaticNumber_le_card).trans_eq (Fintype.card_fin h))
  have hr_pos : (0 : ℝ) < (H.intervalChromaticNumber : ℝ) := by exact_mod_cast (by omega : 0 < _)
  have hcr_pos : 0 < H.orderedCriticalChromaticNumber := by
    have : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    linarith [intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ]
  set M := max (H.intervalChromaticNumber : ℝ) H.orderedCriticalChromaticNumber
  have hc_cr : 1 - 1 / H.orderedCriticalChromaticNumber ≤ 1 - 1 / M := by
    linarith [one_div_le_one_div_of_le hcr_pos
      (le_max_right (H.intervalChromaticNumber : ℝ) H.orderedCriticalChromaticNumber)]
  have hc_r : 1 - 1 / (H.intervalChromaticNumber : ℝ) ≤ 1 - 1 / M := by
    linarith [one_div_le_one_div_of_le hr_pos
      (le_max_left (H.intervalChromaticNumber : ℝ) H.orderedCriticalChromaticNumber)]
  refine orderedTilingThreshold_le_of_absorbing_family H hχ hc_cr (fun {η'} hη' ↦ ?_) hη
  obtain ⟨n₀, ν, hν_pos, hν_le, habs⟩ := blt_absorbing_theorem hh1 H hη'
  exact ⟨n₀, ν, hν_pos, hν_le, fun n hn G _ hdeg ↦ habs n hn G <|
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hdeg⟩

/-- Every edgeless ordered graph `H` (`1 ≤ h`, `H.intervalChromaticNumber ≤ 1`) satisfies
`orderedTilingThreshold H n = 0` whenever `h ∣ n`. -/
theorem orderedTilingThreshold_eq_zero_of_intervalChromaticNumber_le_one {h n : ℕ}
    {H : SimpleGraph (Fin h)} (hh : 1 ≤ h) (hr : H.intervalChromaticNumber ≤ 1)
    (hdvd : h ∣ n) : orderedTilingThreshold H n = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero <| orderedTilingThreshold_le_of_forall fun G _ _ ↦ ?_
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hbot : H = ⊥ := intervalChromaticNumber_eq_one_iff.mp
    (le_antisymm hr (one_le_intervalChromaticNumber H))
  rcases hdvd with ⟨q, hq⟩
  let blockEmb (i : Fin q) : Fin h ↪ Fin n :=
    ⟨fun j ↦ ⟨h * i.1 + j.1, by have := i.isLt; have := j.isLt; nlinarith⟩,
      fun j₁ j₂ hEq ↦ Fin.ext (by simpa using Fin.ext_iff.mp hEq)⟩
  let block (i : Fin q) : Finset (Fin n) := Finset.univ.map (blockEmb i)
  have hdiv_eq : ∀ {i : Fin q} {v : Fin n}, v ∈ block i → v.1 / h = i.1 := fun {i v} hv ↦ by
    rcases mem_map.mp hv with ⟨j, -, rfl⟩; change (h * i.1 + j.1) / h = i.1
    rw [Nat.mul_add_div hh, Nat.div_eq_zero_iff.mpr (Or.inr j.isLt), add_zero]
  refine hasPerfectOrderedTiling_iff.mpr
    ⟨Finset.univ.image block, isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp hA with ⟨i₁, -, rfl⟩; rcases mem_image.mp hB with ⟨i₂, -, rfl⟩
    exact disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne <| congrArg block <| Fin.ext <|
      (hdiv_eq hv₁).symm.trans (hdiv_eq hv₂)
  · rcases mem_image.mp hA with ⟨i, -, rfl⟩
    refine spansOrderedCopy_iff.mpr ⟨OrderedCopy.ofStrictMono (blockEmb i)
      (fun a b hab ↦ show h * i.1 + a.1 < h * i.1 + b.1 from Nat.add_lt_add_left hab _)
      (fun hadj ↦ (hbot ▸ hadj).elim), ?_⟩
    ext v; simp only [Set.mem_range, mem_coe, block, mem_map, mem_univ, true_and]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy⟩⟩
  · ext v; simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq, iff_true]
    have hv_div : v.1 / h < q := (Nat.div_lt_iff_lt_mul hh).mpr (by linarith [v.isLt])
    refine ⟨block ⟨v.1 / h, hv_div⟩, ⟨⟨v.1 / h, hv_div⟩, rfl⟩, mem_map.mpr
      ⟨⟨v.1 % h, Nat.mod_lt _ hh⟩, mem_univ _, Fin.ext ?_⟩⟩
    exact Nat.div_add_mod v.1 h

end PerfectionEngine

/-! ### 2. Asymptotic resolution of the perfect ordered tiling problem -/

section MainTilingTheorem

/-- **Case (i) of the ordered tiling threshold trichotomy**: if `2 ≤ χ_<(H)` and
`χ_<(H) ≤ χ_cr^*(H)`, then `(1 - 1 / χ_cr^*(H)) * n ≤ δ_<(H, n) ≤ (1 - 1 / χ_cr^*(H) + η) * n`
for all sufficiently large `n` divisible by `h`. -/
theorem orderedTilingThreshold_case_one {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber)
    (hle : (H.intervalChromaticNumber : ℝ) ≤ H.orderedCriticalChromaticNumber)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → h ∣ n →
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤
        (orderedTilingThreshold H n : ℝ) ∧
      (orderedTilingThreshold H n : ℝ) ≤
        (1 - 1 / H.orderedCriticalChromaticNumber + η) * (n : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := orderedTilingThreshold_le_max_bound H hχ hη
  refine ⟨max n₁ 1, fun n hn hdvd ↦ ⟨(orderedTilingThreshold_ge_orderedCriticalChromaticNumber hχ
    ((le_max_right _ _).trans hn)).2, ?_⟩⟩
  simpa only [max_eq_right hle] using hn₁ n ((le_max_left _ _).trans hn) hdvd

/-- **Case (ii) of the ordered tiling threshold trichotomy**: if `χ_cr^*(H) < χ_<(H)` and `H` has
a local barrier, then `(1 - 1 / χ_<(H)) * n < δ_<(H, n) ≤ (1 - 1 / χ_<(H) + η) * n` for all
sufficiently large `n` divisible by `h`. -/
theorem orderedTilingThreshold_case_two {h : ℕ} (H : SimpleGraph (Fin h))
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ))
    (hbar : HasLocalBarrier H) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → h ∣ n →
      (1 - 1 / (H.intervalChromaticNumber : ℝ)) * (n : ℝ) <
        (orderedTilingThreshold H n : ℝ) ∧
      (orderedTilingThreshold H n : ℝ) ≤
        (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ) := by
  have hχ := two_le_intervalChromaticNumber_of_hasLocalBarrier hbar
  obtain ⟨n₁, hn₁⟩ := orderedTilingThreshold_le_max_bound H hχ hη
  refine ⟨max n₁ 1, fun n hn hdvd ↦ ⟨orderedTilingThreshold_gt_of_hasLocalBarrier
    ((le_max_right _ _).trans hn) hbar, ?_⟩⟩
  simpa only [max_eq_left hlt.le] using hn₁ n ((le_max_left _ _).trans hn) hdvd

/-- **Case (iii) of the ordered tiling threshold trichotomy**: if `3 ≤ χ_<(H)`,
`χ_cr^*(H) < χ_<(H)`, and `H` has no local barrier, then
`(1 - 1 / χ_cr^*(H)) * n ≤ δ_<(H, n) ≤ (1 - 1 / χ_cr^*(H) + η) * n` for all sufficiently large
`n` divisible by `h`. -/
theorem orderedTilingThreshold_case_three {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 3 ≤ H.intervalChromaticNumber)
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ))
    (hnbar : ¬ HasLocalBarrier H) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → h ∣ n →
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤
        (orderedTilingThreshold H n : ℝ) ∧
      (orderedTilingThreshold H n : ℝ) ≤
        (1 - 1 / H.orderedCriticalChromaticNumber + η) * (n : ℝ) := by
  have hχ2 : 2 ≤ H.intervalChromaticNumber := by omega
  have hr1_pos : 0 < (H.intervalChromaticNumber : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    linarith
  have hc_sub1 : 1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) ≤
      1 - 1 / H.orderedCriticalChromaticNumber := by
    linarith [one_div_le_one_div_of_le hr1_pos
      (intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber hχ2).le]
  obtain ⟨n₁, hn₁⟩ := orderedTilingThreshold_le_of_absorbing_family H hχ2 le_rfl (fun {η'} hη' ↦ by
    obtain ⟨n₀, ν, hν_pos, hν_le, habs⟩ := absorbing_non_local_barrier H hχ hnbar hlt hη'
    exact ⟨n₀, ν, hν_pos, hν_le, fun n hn G _ hdeg ↦ habs n hn G <|
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hdeg⟩) hη
  exact ⟨max n₁ 1, fun n hn hdvd ↦ ⟨(orderedTilingThreshold_ge_orderedCriticalChromaticNumber hχ2
    ((le_max_right _ _).trans hn)).2, hn₁ n ((le_max_left _ _).trans hn) hdvd⟩⟩

/-- **Asymptotic minimum-degree threshold for perfect ordered tilings**: for every ordered graph
`H` on `Fin h` with `3 ≤ χ_<(H)` and every `η > 0`, there exists `n₀ : ℕ` such that all three
regimes hold simultaneously whenever `n ≥ n₀` and `h ∣ n`. -/
theorem orderedTilingThreshold_asymptotics {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 3 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → h ∣ n →
      ((H.intervalChromaticNumber : ℝ) ≤ H.orderedCriticalChromaticNumber →
        (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤ (orderedTilingThreshold H n : ℝ) ∧
        (orderedTilingThreshold H n : ℝ) ≤
          (1 - 1 / H.orderedCriticalChromaticNumber + η) * (n : ℝ)) ∧
      (H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ) → HasLocalBarrier H →
        (1 - 1 / (H.intervalChromaticNumber : ℝ)) * (n : ℝ) < (orderedTilingThreshold H n : ℝ) ∧
        (orderedTilingThreshold H n : ℝ) ≤
          (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ)) ∧
      (H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ) → ¬ HasLocalBarrier H →
        (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤ (orderedTilingThreshold H n : ℝ) ∧
        (orderedTilingThreshold H n : ℝ) ≤
          (1 - 1 / H.orderedCriticalChromaticNumber + η) * (n : ℝ)) := by
  rcases le_or_gt (H.intervalChromaticNumber : ℝ) H.orderedCriticalChromaticNumber with hle | hlt
  · obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_case_one H (by omega) hle hη
    exact ⟨n₀, fun n hn hdvd ↦ ⟨fun _ ↦ hn₀ n hn hdvd,
      fun hlt' _ ↦ absurd hlt' (not_lt_of_ge hle), fun hlt' _ ↦ absurd hlt' (not_lt_of_ge hle)⟩⟩
  · by_cases hbar : HasLocalBarrier H
    · obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_case_two H hlt hbar hη
      exact ⟨n₀, fun n hn hdvd ↦ ⟨fun hle' ↦ absurd hlt (not_lt_of_ge hle'),
        fun _ _ ↦ hn₀ n hn hdvd, fun _ hnbar ↦ absurd hbar hnbar⟩⟩
    · obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_case_three H hχ hlt hbar hη
      exact ⟨n₀, fun n hn hdvd ↦ ⟨fun hle' ↦ absurd hlt (not_lt_of_ge hle'),
        fun _ hbar' ↦ absurd hbar' hbar, fun _ _ ↦ hn₀ n hn hdvd⟩⟩

end MainTilingTheorem

/-! ### 3. Dirac-type dichotomy for ordered vertex covers -/

section OrderedCoverTheorem

private lemma exists_orderedCopy_mem_of_hasPerfectOrderedTilingOn {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (htil : H.HasPerfectOrderedTilingOn G U) {x : Fin n} (hx : x ∈ U) :
    ∃ f : H.OrderedCopy G, x ∈ Set.range f := by
  rcases hasPerfectOrderedTilingOn_iff.mp htil with ⟨ℳ, hℳ, hU⟩
  rcases mem_biUnion.mp (hU ▸ hx) with ⟨S, hS, hxS⟩
  rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ).2 S hS) with ⟨f, hf⟩
  exact ⟨f, hf ▸ Finset.mem_coe.mpr hxS⟩

/-- Every sufficiently large ordered graph `G` on `Fin n` with minimum degree at least
`(1 - 1 / χ_<(H) + η) * n` admits an ordered `H`-cover whenever `2 ≤ χ_<(H)` and `η > 0`, by
covering vertices inside an ordered `H`-absorbing set `Abs` directly and absorbing `insert x S`
(`#S = h - 1`) for any `x ∉ Abs`. -/
theorem hasOrderedCover_of_minDegree_ge_intervalChromaticNumber {h : ℕ}
    (H : SimpleGraph (Fin h)) (hχ : 2 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasOrderedCover G := by
  classical
  have hh2 : 2 ≤ h := hχ.trans ((H.intervalChromaticNumber_le_card).trans_eq (Fintype.card_fin h))
  set η₁ : ℝ := min η (1 / 2)
  obtain ⟨n_abs, ν, hν_pos, hν_le, habs⟩ :=
    blt_absorbing_theorem (by omega) H (lt_min hη (by norm_num) : 0 < η₁)
  refine ⟨max n_abs (max (2 * h) ⌈(h : ℝ) / ν ^ 3⌉₊), fun n hn G _ hdeg x ↦ ?_⟩
  have hdeg₁ : (1 - 1 / (H.intervalChromaticNumber : ℝ) + η₁) * (n : ℝ) ≤ (G.minDegree : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left η (1 / 2)])
      (Nat.cast_nonneg n)).trans hdeg
  obtain ⟨Abs, hAbs_le, hAbs_spec⟩ := habs n ((le_max_left _ _).trans hn) G hdeg₁
  by_cases hxAbs : x ∈ Abs
  · have hAbs0 := hAbs_spec ∅ (disjoint_empty_left Abs) (dvd_zero h)
      (by rw [card_empty, Nat.cast_zero]; positivity)
    exact exists_orderedCopy_mem_of_hasPerfectOrderedTilingOn
      (isOrderedAbsorbingSet_iff.mp hAbs0).1 hxAbs
  · have hν_half : ν ≤ 1 / 2 := hν_le.trans (min_le_right _ _)
    have h2h : 2 * h ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hAbs_card : #Abs + h ≤ n := Nat.cast_le (α := ℝ).mp <| by
      have h2h_r : (2 * (h : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h2h
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hrem : h - 1 ≤ #(Finset.univ \ insert x Abs) := by
      have hadd := card_sdiff_add_card_eq_card (subset_univ (insert x Abs))
      rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxAbs] at hadd; omega
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hrem
    have hxS : x ∉ S := fun hx ↦ (mem_sdiff.mp (hS_sub hx)).2 (mem_insert_self x Abs)
    let W : Finset (Fin n) := insert x S
    have hW_card : #W = h := by rw [card_insert_of_notMem hxS, hS_card]; omega
    have hW_disj : Disjoint W Abs := disjoint_left.mpr fun u hu hA ↦ by
      rcases mem_insert.mp hu with rfl | huS
      · exact hxAbs hA
      · exact (mem_sdiff.mp (hS_sub huS)).2 (mem_insert_of_mem hA)
    have hW_le : (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) := by
      rw [hW_card]
      have hceil : (h : ℝ) / ν ^ 3 ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      linarith [(div_le_iff₀ (pow_pos hν_pos 3)).mp hceil]
    have htil := (isOrderedAbsorbingSet_iff.mp
      (hAbs_spec W hW_disj ⟨1, by rw [hW_card, mul_one]⟩ hW_le)).2
    exact exists_orderedCopy_mem_of_hasPerfectOrderedTilingOn htil
      (mem_union_left Abs (mem_insert_self x S))

/-- Asymptotic upper bound on the ordered cover threshold when `H` has a local barrier:
`δ_{cov}(H, n) ≤ (1 - 1 / χ_<(H) + η) * n` for all sufficiently large `n`. -/
theorem orderedCoverThreshold_le_of_hasLocalBarrier {h : ℕ} (H : SimpleGraph (Fin h))
    (hbar : HasLocalBarrier H) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (orderedCoverThreshold H n : ℝ) ≤
        (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ) := by
  have hχ := two_le_intervalChromaticNumber_of_hasLocalBarrier hbar
  obtain ⟨n₁, hn₁⟩ := hasOrderedCover_of_minDegree_ge_intervalChromaticNumber H hχ (half_pos hη)
  refine ⟨max n₁ ⌈2 / η⌉₊, fun n hn ↦ ?_⟩
  set r := H.intervalChromaticNumber
  let thr : ℕ := ⌈(1 - 1 / (r : ℝ) + η / 2) * (n : ℝ)⌉₊
  have hthr_le : orderedCoverThreshold H n ≤ thr := orderedCoverThreshold_le_of_forall
    fun G _ hdeg ↦ hn₁ n ((le_max_left _ _).trans hn) G
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hdeg))
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hχ
  have h1 : 1 / (r : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hthr_lt : (thr : ℝ) < (1 - 1 / (r : ℝ) + η / 2) * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  have h1_le : 1 ≤ (η / 2) * (n : ℝ) := by
    linarith [(div_le_iff₀ hη).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))]
  have hle_cast : (orderedCoverThreshold H n : ℝ) ≤ (thr : ℝ) := Nat.cast_le.mpr hthr_le
  linarith

/-- Sharp two-sided asymptotic bounds on `δ_{cov}(H, n)` when `2 ≤ χ_<(H)` and `H` has no local
barrier: `(1 - 1 / (χ_<(H) - 1)) * n < δ_{cov}(H, n) ≤ (1 - 1 / (χ_<(H) - 1) + η) * n`. -/
theorem orderedCoverThreshold_bounds_of_not_hasLocalBarrier {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) (hnbar : ¬ HasLocalBarrier H) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1)) * (n : ℝ) < (orderedCoverThreshold H n : ℝ) ∧
      (orderedCoverThreshold H n : ℝ) ≤
        (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (n : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := orderedCoverThreshold_le_of_not_hasLocalBarrier H hχ hnbar hη
  exact ⟨max n₁ 1, fun n hn ↦ ⟨orderedCoverThreshold_gt_of_two_le hχ ((le_max_right _ _).trans hn),
    hn₁ n ((le_max_left _ _).trans hn)⟩⟩

/-- Sharp two-sided asymptotic bounds on `δ_{cov}(H, n)` when `H` has a local barrier:
`(1 - 1 / χ_<(H)) * n < δ_{cov}(H, n) ≤ (1 - 1 / χ_<(H) + η) * n`. -/
theorem orderedCoverThreshold_bounds_of_hasLocalBarrier {h : ℕ} (H : SimpleGraph (Fin h))
    (hbar : HasLocalBarrier H) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 - 1 / (H.intervalChromaticNumber : ℝ)) * (n : ℝ) < (orderedCoverThreshold H n : ℝ) ∧
      (orderedCoverThreshold H n : ℝ) ≤
        (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := orderedCoverThreshold_le_of_hasLocalBarrier H hbar hη
  exact ⟨max n₁ 1, fun n hn ↦ ⟨orderedCoverThreshold_gt_of_hasLocalBarrier
    ((le_max_right _ _).trans hn) hbar, hn₁ n ((le_max_left _ _).trans hn)⟩⟩

/-- **Asymptotic minimum-degree threshold for ordered vertex covers**: for every ordered graph `H`
with `2 ≤ χ_<(H)` and every `η > 0`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`, the
non-local-barrier and local-barrier cover bounds hold simultaneously. -/
theorem orderedCoverThreshold_asymptotics {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (¬ HasLocalBarrier H →
        (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1)) * (n : ℝ) <
          (orderedCoverThreshold H n : ℝ) ∧
        (orderedCoverThreshold H n : ℝ) ≤
          (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (n : ℝ)) ∧
      (HasLocalBarrier H →
        (1 - 1 / (H.intervalChromaticNumber : ℝ)) * (n : ℝ) < (orderedCoverThreshold H n : ℝ) ∧
        (orderedCoverThreshold H n : ℝ) ≤
          (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ)) := by
  by_cases hbar : HasLocalBarrier H
  · obtain ⟨n₀, hn₀⟩ := orderedCoverThreshold_bounds_of_hasLocalBarrier H hbar hη
    exact ⟨n₀, fun n hn ↦ ⟨fun hnbar ↦ absurd hbar hnbar, fun _ ↦ hn₀ n hn⟩⟩
  · obtain ⟨n₀, hn₀⟩ := orderedCoverThreshold_bounds_of_not_hasLocalBarrier H hχ hbar hη
    exact ⟨n₀, fun n hn ↦ ⟨fun _ ↦ hn₀ n hn, fun hbar' ↦ absurd hbar' hbar⟩⟩

/-- For any edgeless ordered graph `H` on `Fin h` (`1 ≤ h`, `H.intervalChromaticNumber ≤ 1`) and
every `n ≥ h`, `orderedCoverThreshold H n = 0`. -/
theorem orderedCoverThreshold_eq_zero_of_intervalChromaticNumber_le_one {h n : ℕ}
    {H : SimpleGraph (Fin h)} (hh : 1 ≤ h) (hr : H.intervalChromaticNumber ≤ 1) (hn : h ≤ n) :
    orderedCoverThreshold H n = 0 :=
  Nat.eq_zero_of_le_zero <| orderedCoverThreshold_le_of_forall fun G _ _ ↦
    hasOrderedCover_of_intervalChromaticNumber_le_one hh hr hn G

end OrderedCoverTheorem

/-! ### 4. Explicit tiling thresholds for complete multipartite ordered graphs -/

section CompleteMultipartiteThresholds

private lemma orderedTilingThreshold_orderedCompleteMultipartite_one {sizes : Fin 1 → ℕ}
    (hpos : ∀ i : Fin 1, 0 < sizes i) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hdvd : (∑ i : Fin 1, sizes i) ∣ n) (i₀ : Fin 1) :
    (1 - (sizes i₀ : ℝ) / (∑ i : Fin 1, sizes i : ℝ)) * (n : ℝ) ≤
      (orderedTilingThreshold (orderedCompleteMultipartite sizes) n : ℝ) ∧
    (orderedTilingThreshold (orderedCompleteMultipartite sizes) n : ℝ) ≤
      (1 - (sizes i₀ : ℝ) / (∑ i : Fin 1, sizes i : ℝ) + η) * (n : ℝ) := by
  have hi₀ : i₀ = 0 := Subsingleton.elim _ _; subst hi₀
  have hsum : ∑ i : Fin 1, sizes i = sizes 0 := Fin.sum_univ_one sizes
  have hχ_eq := intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
  have h0 := orderedTilingThreshold_eq_zero_of_intervalChromaticNumber_le_one
    (hsum.symm ▸ hpos 0) hχ_eq.le hdvd
  have hdiv1 : (sizes 0 : ℝ) / (∑ i : Fin 1, sizes i : ℝ) = 1 := by
    rw [show (∑ i : Fin 1, sizes i : ℝ) = (sizes 0 : ℝ) by exact_mod_cast hsum]
    exact div_self (Nat.cast_ne_zero.mpr (hpos 0).ne')
  rw [h0, Nat.cast_zero, hdiv1, sub_self, zero_mul, zero_add]; exact ⟨le_rfl, by positivity⟩

/-- **Explicit tiling threshold when the first part is smallest**: if `H` is a complete `r`-partite
ordered graph (`1 ≤ r`) with positive part sizes `sizes` and `sizes 0 ≤ sizes i` for all `i`, then
`(1 - h₁ / h) * n ≤ δ_<(H, n) ≤ (1 - h₁ / h + η) * n` for large `n` divisible by `∑ i, sizes i`. -/
theorem orderedTilingThreshold_orderedCompleteMultipartite_first_min {r : ℕ} (hr : 1 ≤ r)
    {sizes : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < sizes i)
    (hmin : ∀ i : Fin r, sizes ⟨0, hr⟩ ≤ sizes i) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (∑ i : Fin r, sizes i) ∣ n →
      (1 - (sizes ⟨0, hr⟩ : ℝ) / (∑ i : Fin r, sizes i : ℝ)) * (n : ℝ) ≤
        (orderedTilingThreshold (orderedCompleteMultipartite sizes) n : ℝ) ∧
      (orderedTilingThreshold (orderedCompleteMultipartite sizes) n : ℝ) ≤
        (1 - (sizes ⟨0, hr⟩ : ℝ) / (∑ i : Fin r, sizes i : ℝ) + η) * (n : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact ⟨0, fun n _ hdvd ↦ orderedTilingThreshold_orderedCompleteMultipartite_one hpos hη hdvd _⟩
  · set H := orderedCompleteMultipartite sizes
    have hχ_eq := intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
    obtain ⟨hcr, hr_le⟩ := orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min
      hr2 hpos hmin
    obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_case_one H (hχ_eq.symm ▸ hr2) (by rwa [hχ_eq]) hη
    have hinv : 1 / H.orderedCriticalChromaticNumber =
        (sizes ⟨0, hr⟩ : ℝ) / (∑ i : Fin r, sizes i : ℝ) := by rw [hcr, one_div_div]
    exact ⟨n₀, fun n hn hdvd ↦ by simpa only [hinv] using hn₀ n hn hdvd⟩

/-- **Explicit tiling threshold when the last part is smallest**: if `H` is a complete `r`-partite
ordered graph (`1 ≤ r`) with positive part sizes `sizes` and `sizes (r - 1) ≤ sizes i` for all `i`,
then `(1 - h_r / h) * n ≤ δ_<(H, n) ≤ (1 - h_r / h + η) * n` for large `n` divisible by `h`. -/
theorem orderedTilingThreshold_orderedCompleteMultipartite_last_min {r : ℕ} (hr : 1 ≤ r)
    {sizes : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < sizes i)
    (hmin : ∀ i : Fin r, sizes ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≤ sizes i)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (∑ i : Fin r, sizes i) ∣ n →
      (1 - (sizes ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℝ) / (∑ i : Fin r, sizes i : ℝ)) *
          (n : ℝ) ≤ (orderedTilingThreshold (orderedCompleteMultipartite sizes) n : ℝ) ∧
      (orderedTilingThreshold (orderedCompleteMultipartite sizes) n : ℝ) ≤
        (1 - (sizes ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℝ) / (∑ i : Fin r, sizes i : ℝ) + η) *
          (n : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact ⟨0, fun n _ hdvd ↦ orderedTilingThreshold_orderedCompleteMultipartite_one hpos hη hdvd _⟩
  · set H := orderedCompleteMultipartite sizes
    have hχ_eq := intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
    obtain ⟨hcr, hr_le⟩ := orderedCriticalChromaticNumber_orderedCompleteMultipartite_last_min
      hr2 hpos hmin
    obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_case_one H (hχ_eq.symm ▸ hr2) (by rwa [hχ_eq]) hη
    have hinv : 1 / H.orderedCriticalChromaticNumber =
        (sizes ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℝ) / (∑ i : Fin r, sizes i : ℝ) := by
      rw [hcr, one_div_div]
    exact ⟨n₀, fun n hn hdvd ↦ by simpa only [hinv] using hn₀ n hn hdvd⟩

private lemma orderedTilingThreshold_orderedCompleteMultipartite_three {h₁ h₂ h₃ : ℕ}
    (hh1 : 0 < h₁) (hh2 : 0 < h₂) (hh3 : 0 < h₃) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (h₁ + h₂ + h₃) ∣ n →
      (1 - 1 / threePartiteCritFormula h₁ h₂ h₃) * (n : ℝ) ≤
        (orderedTilingThreshold (orderedCompleteMultipartite ![h₁, h₂, h₃]) n : ℝ) ∧
      (orderedTilingThreshold (orderedCompleteMultipartite ![h₁, h₂, h₃]) n : ℝ) ≤
        (1 - 1 / threePartiteCritFormula h₁ h₂ h₃ + η) * (n : ℝ) := by
  let H := orderedCompleteMultipartite ![h₁, h₂, h₃]
  have hpos : ∀ i : Fin 3, 0 < (![h₁, h₂, h₃]) i := fun i ↦ by fin_cases i <;> simp [*]
  have hχ_eq : H.intervalChromaticNumber = 3 :=
    intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
  have hχ2 : 2 ≤ H.intervalChromaticNumber := by rw [hχ_eq]; decide
  have hle : (H.intervalChromaticNumber : ℝ) ≤ H.orderedCriticalChromaticNumber := by
    by_contra! hlt
    exact not_isFlexible_orderedCompleteMultipartite (by decide : 2 ≤ 3) hpos
      (IsFlexible.of_orderedCriticalChromaticNumber_lt hχ2 hlt)
  have hcr : H.orderedCriticalChromaticNumber = threePartiteCritFormula h₁ h₂ h₃ :=
    orderedCriticalChromaticNumber_orderedCompleteMultipartite_three hh1 hh2 hh3
  obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_case_one H hχ2 hle hη
  have hsum : ∑ i : Fin 3, (![h₁, h₂, h₃]) i = h₁ + h₂ + h₃ := by simp [Fin.sum_univ_three]
  refine ⟨n₀, fun n hn hdvd ↦ ?_⟩; have h := hn₀ n hn (hsum.symm ▸ hdvd); rwa [hcr] at h

/-- **Explicit `3`-partite tiling threshold when `h₂ ≤ h₁ ≤ h₃`**: for positive `h₁, h₂, h₃` with
`h₂ ≤ h₁ ≤ h₃` and every `η > 0`, `(1 - h₁^2 / ((2 * h₁ - h₂) * h)) * n ≤ δ_<(H, n) ≤
(1 - h₁^2 / ((2 * h₁ - h₂) * h) + η) * n` for large `n` divisible by `h := h₁ + h₂ + h₃`. -/
theorem orderedTilingThreshold_orderedCompleteMultipartite_three_left {h₁ h₂ h₃ : ℕ}
    (hh1 : 0 < h₁) (hh2 : 0 < h₂) (hh3 : 0 < h₃) (h21 : h₂ ≤ h₁) (h13 : h₁ ≤ h₃)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (h₁ + h₂ + h₃) ∣ n →
      (1 - (h₁ : ℝ) ^ 2 / ((2 * (h₁ : ℝ) - (h₂ : ℝ)) * ((h₁ : ℝ) + (h₂ : ℝ) + (h₃ : ℝ)))) *
          (n : ℝ) ≤ (orderedTilingThreshold (orderedCompleteMultipartite ![h₁, h₂, h₃]) n : ℝ) ∧
      (orderedTilingThreshold (orderedCompleteMultipartite ![h₁, h₂, h₃]) n : ℝ) ≤
        (1 - (h₁ : ℝ) ^ 2 / ((2 * (h₁ : ℝ) - (h₂ : ℝ)) * ((h₁ : ℝ) + (h₂ : ℝ) + (h₃ : ℝ))) +
          η) * (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_orderedCompleteMultipartite_three hh1 hh2 hh3 hη
  have hx : (h₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh1.ne'
  have hinv : 1 / threePartiteCritFormula h₁ h₂ h₃ =
      (h₁ : ℝ) ^ 2 / ((2 * (h₁ : ℝ) - (h₂ : ℝ)) * ((h₁ : ℝ) + (h₂ : ℝ) + (h₃ : ℝ))) := by
    rw [threePartiteCritFormula_def,
      show (min h₁ h₃ : ℝ) = (h₁ : ℝ) by exact_mod_cast min_eq_left h13,
      show (min h₁ (min h₂ h₃) : ℝ) = (h₂ : ℝ) by
        exact_mod_cast (congrArg (min h₁) (min_eq_left (h21.trans h13))).trans (min_eq_right h21)]
    field_simp
  exact ⟨n₀, fun n hn hdvd ↦ by simpa only [hinv] using hn₀ n hn hdvd⟩

/-- **Explicit `3`-partite tiling threshold when `h₂ ≤ h₃ ≤ h₁`**: for positive `h₁, h₂, h₃` with
`h₂ ≤ h₃ ≤ h₁` and every `η > 0`, `(1 - h₃^2 / ((2 * h₃ - h₂) * h)) * n ≤ δ_<(H, n) ≤
(1 - h₃^2 / ((2 * h₃ - h₂) * h) + η) * n` for large `n` divisible by `h := h₁ + h₂ + h₃`. -/
theorem orderedTilingThreshold_orderedCompleteMultipartite_three_right {h₁ h₂ h₃ : ℕ}
    (hh1 : 0 < h₁) (hh2 : 0 < h₂) (hh3 : 0 < h₃) (h23 : h₂ ≤ h₃) (h31 : h₃ ≤ h₁)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (h₁ + h₂ + h₃) ∣ n →
      (1 - (h₃ : ℝ) ^ 2 / ((2 * (h₃ : ℝ) - (h₂ : ℝ)) * ((h₁ : ℝ) + (h₂ : ℝ) + (h₃ : ℝ)))) *
          (n : ℝ) ≤ (orderedTilingThreshold (orderedCompleteMultipartite ![h₁, h₂, h₃]) n : ℝ) ∧
      (orderedTilingThreshold (orderedCompleteMultipartite ![h₁, h₂, h₃]) n : ℝ) ≤
        (1 - (h₃ : ℝ) ^ 2 / ((2 * (h₃ : ℝ) - (h₂ : ℝ)) * ((h₁ : ℝ) + (h₂ : ℝ) + (h₃ : ℝ))) +
          η) * (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_orderedCompleteMultipartite_three hh1 hh2 hh3 hη
  have hz : (h₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh3.ne'
  have hinv : 1 / threePartiteCritFormula h₁ h₂ h₃ =
      (h₃ : ℝ) ^ 2 / ((2 * (h₃ : ℝ) - (h₂ : ℝ)) * ((h₁ : ℝ) + (h₂ : ℝ) + (h₃ : ℝ))) := by
    rw [threePartiteCritFormula_def,
      show (min h₁ h₃ : ℝ) = (h₃ : ℝ) by exact_mod_cast min_eq_right h31,
      show (min h₁ (min h₂ h₃) : ℝ) = (h₂ : ℝ) by
        exact_mod_cast (congrArg (min h₁) (min_eq_left h23)).trans (min_eq_right (h23.trans h31))]
    field_simp
  exact ⟨n₀, fun n hn hdvd ↦ by simpa only [hinv] using hn₀ n hn hdvd⟩

end CompleteMultipartiteThresholds

/-! ### 5. Concrete intended-domain non-vacuity witnesses -/

section ConcreteWitnesses

private lemma orderedCriticalChromaticNumber_top_three :
    (⊤ : SimpleGraph (Fin 3)).orderedCriticalChromaticNumber = 3 := by
  have hχ : 2 ≤ (⊤ : SimpleGraph (Fin 3)).intervalChromaticNumber := by
    rw [intervalChromaticNumber_top]; decide
  apply le_antisymm (by simpa using orderedCriticalChromaticNumber_le_card hχ)
  obtain ⟨c, hc, hcard⟩ := exists_isIntervalColoring_card_zero_eq_lowerClassBound
    (⊤ : SimpleGraph (Fin 3))
  have hle1 : lowerClassBound (⊤ : SimpleGraph (Fin 3)) ≤ 1 := hcard ▸
    Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra hne
      exact (isMonotoneIntervalColoring_iff.mp hc).2
        (show (⊤ : SimpleGraph (Fin 3)).Adj u v from hne)
        (Fin.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
  have hlow := le_antisymm hle1 (one_le_lowerClassBound (by decide) _)
  simpa [hlow] using orderedCriticalChromaticNumber_ge_card_div_lowerClassBound hχ

/-- Concrete tiling witness on `K_3 = (⊤ : SimpleGraph (Fin 3))`:
`(2 / 3) * n ≤ δ_<(K_3, n) ≤ (2 / 3 + η) * n` when `3 ∣ n`. -/
theorem orderedTilingThreshold_top_three {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ∣ n →
      (2 / 3 : ℝ) * (n : ℝ) ≤ (orderedTilingThreshold (⊤ : SimpleGraph (Fin 3)) n : ℝ) ∧
      (orderedTilingThreshold (⊤ : SimpleGraph (Fin 3)) n : ℝ) ≤ (2 / 3 + η) * (n : ℝ) := by
  have hχ := intervalChromaticNumber_top 3; have hcr := orderedCriticalChromaticNumber_top_three
  obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_asymptotics (⊤ : SimpleGraph (Fin 3)) (by omega) hη
  refine ⟨n₀, fun n hn hdvd ↦ ?_⟩
  have h := (hn₀ n hn hdvd).1 (by rw [hχ, hcr]; norm_num); rw [hcr] at h; norm_num at h ⊢; exact h

/-- Concrete cover witness on `K_3 = (⊤ : SimpleGraph (Fin 3))` (`¬ HasLocalBarrier`):
`(1 / 2) * n < δ_{cov}(K_3, n) ≤ (1 / 2 + η) * n`. -/
theorem orderedCoverThreshold_top_three {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 / 2 : ℝ) * (n : ℝ) < (orderedCoverThreshold (⊤ : SimpleGraph (Fin 3)) n : ℝ) ∧
      (orderedCoverThreshold (⊤ : SimpleGraph (Fin 3)) n : ℝ) ≤ (1 / 2 + η) * (n : ℝ) := by
  have hχ := intervalChromaticNumber_top 3
  obtain ⟨n₀, hn₀⟩ := orderedCoverThreshold_asymptotics (⊤ : SimpleGraph (Fin 3)) (by omega) hη
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h := (hn₀ n hn).1 not_hasLocalBarrier_top_three; rw [hχ] at h; norm_num at h ⊢; exact h

/-- Concrete local-barrier cover witness on `orderedCompleteMultipartite ![2, 2, 2]`:
`(2 / 3) * n < δ_{cov}(H, n) ≤ (2 / 3 + η) * n`. -/
theorem orderedCoverThreshold_orderedCompleteMultipartite_222 {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (2 / 3 : ℝ) * (n : ℝ) <
        (orderedCoverThreshold (orderedCompleteMultipartite (![2, 2, 2] : Fin 3 → ℕ)) n : ℝ) ∧
      (orderedCoverThreshold (orderedCompleteMultipartite (![2, 2, 2] : Fin 3 → ℕ)) n : ℝ) ≤
        (2 / 3 + η) * (n : ℝ) := by
  let H := orderedCompleteMultipartite (![2, 2, 2] : Fin 3 → ℕ)
  have hχ : H.intervalChromaticNumber = 3 :=
    intervalChromaticNumber_orderedCompleteMultipartite_of_pos fun i ↦ by fin_cases i <;> decide
  have hbar : HasLocalBarrier H := hasLocalBarrier_orderedCompleteMultipartite (by decide)
    fun k ↦ by fin_cases k <;> decide
  obtain ⟨n₀, hn₀⟩ := orderedCoverThreshold_asymptotics H (by omega) hη
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h := (hn₀ n hn).2 hbar; rw [hχ] at h; norm_num at h ⊢; exact h

/-- Concrete `3`-partite tiling witness on `orderedCompleteMultipartite ![2, 1, 2]`:
`(11 / 15) * n ≤ δ_<(H, n) ≤ (11 / 15 + η) * n` when `5 ∣ n`. -/
theorem orderedTilingThreshold_orderedCompleteMultipartite_212 {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 5 ∣ n →
      (11 / 15 : ℝ) * (n : ℝ) ≤
        (orderedTilingThreshold (orderedCompleteMultipartite (![2, 1, 2] : Fin 3 → ℕ)) n : ℝ) ∧
      (orderedTilingThreshold (orderedCompleteMultipartite (![2, 1, 2] : Fin 3 → ℕ)) n : ℝ) ≤
        (11 / 15 + η) * (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := orderedTilingThreshold_orderedCompleteMultipartite_three_left
    (h₁ := 2) (h₂ := 1) (h₃ := 2) (by decide) (by decide) (by decide) (by decide) (by decide) hη
  refine ⟨n₀, fun n hn hdvd ↦ ?_⟩; have h := hn₀ n hn hdvd; norm_num at h ⊢; exact h

end ConcreteWitnesses

end Papers.arxiv_2112_02909
