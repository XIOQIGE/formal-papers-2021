module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Li, Chung-Wei Liang, Chun-Yen Shen, "A
   weak type estimate for regular fractional sparse operators", arXiv:2109.01977,
   https://arxiv.org/abs/2109.01977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_01977.DyadicSparse
public import Papers.arxiv_2109_01977.YoungOrliczMaximal

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Layer Decomposition and Endpoint Weak-Type Estimate for Sparse Fractional Operators

This module formalizes, under standard Lean axioms, the dyadic level slicing, inductive layer
decomposition on scale-truncated collections, and the critical Orlicz–sparse slice estimate on
`EuclideanSpace ℝ (Fin d)`:

1. **Level slicing (`sparseSlice`)**: partitions cubes `Q ∈ 𝒮` with positive fractional cube
   averages bounded by `Λ₁⁻¹` into dyadic-geometric slices
   `Λ₁ ^ (-k - 1) < ⟨f⟩_{α, Q} ≤ Λ₁ ^ (-k)` (`k ≥ 1`), giving countable `ℓ^ν` subadditivity of
   `fractionalSparseOp`.
2. **Inductive layer decomposition (`maximalCubes`, `layerSet`, `layerRem`, `layerBottom`)**:
   iterated extraction of inclusion-maximal cubes on scale-truncated collections
   `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K`, proving finite termination (`layerSet 𝒯 v = ∅` for
   `v > 2 * K`), exhaustion `⋃ v, layerSet 𝒯 v = 𝒯`, exact child identification
   `{P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q} = dyadicChildren 𝒯 Q`, global pairwise disjointness of the
   dense remainders `layerRem 𝒯 v Q`, geometric measure contraction `|Q_u| ≤ Λ₀ ^ u * |Q|` for
   `layerBottom d 𝒯 v u Q`, and the covering decomposition of `Q` into bottom and `u`-step layer
   parts.
3. **Critical slice estimate (`lintegral_fractionalSparseOp_scaleTruncatedSparse_step_le`,
   `lintegral_fractionalSparseOp_scaleTruncatedSparse_le`,
   `lintegral_fractionalSparseOp_sparseSlice_step_le`,
   `lintegral_fractionalSparseOp_sparseSlice_le`)**: combines the `u = m * 2 ^ (k + 1)` layer-part
   disjointness bound with localized Orlicz–Hölder domination on `ε ∩ Q_u`, transfers the Orlicz
   maximal integral to the pairwise disjoint remainders `layerRem 𝒯 v Q`, and pulls the sum up to
   the disjoint maximal cubes `Q₀ ∈ maximalCubes 𝒯`, then passes `K → ∞` by monotone convergence.
   This requires neither `N`-regularity nor any contractive hypothesis
   `Λ₁ * N ^ (α / d) * Λ₀ ^ (1 - α / d) < 1`.

## Main declarations

* `Papers.arxiv_2109_01977.sparseSlice`,
  `Papers.arxiv_2109_01977.iUnion_sparseSlice_succ_eq`,
  `Papers.arxiv_2109_01977.iUnion_sparseSlice_succ_eq_pos`,
  `Papers.arxiv_2109_01977.fractionalSparseOp_le_tsum_sparseSlice_succ`.
* `Papers.arxiv_2109_01977.maximalCubes`, `Papers.arxiv_2109_01977.layerSet`,
  `Papers.arxiv_2109_01977.layerRem`, `Papers.arxiv_2109_01977.layerBottom`,
  `Papers.arxiv_2109_01977.layerSet_eq_empty_of_gt`,
  `Papers.arxiv_2109_01977.iUnion_layerSet_eq`,
  `Papers.arxiv_2109_01977.layerSet_succ_ssubset_eq_dyadicChildren`,
  `Papers.arxiv_2109_01977.disjoint_layerRem`,
  `Papers.arxiv_2109_01977.volume_layerBottom_le`,
  `Papers.arxiv_2109_01977.subset_layerBottom_union_biUnion_layerRem`.
* `Papers.arxiv_2109_01977.criticalLemmaConst`,
  `Papers.arxiv_2109_01977.lintegral_fractionalSparseOp_scaleTruncatedSparse_step_le`,
  `Papers.arxiv_2109_01977.lintegral_fractionalSparseOp_scaleTruncatedSparse_le`,
  `Papers.arxiv_2109_01977.lintegral_fractionalSparseOp_sparseSlice_step_le`,
  `Papers.arxiv_2109_01977.lintegral_fractionalSparseOp_sparseSlice_le`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 214–302):
* Lines 221–239 (Chebyshev reduction, maximal-function cube elimination, and level slices `𝒮_k`):
  `sparseSlice`, `iUnion_sparseSlice_succ_eq`, `fractionalSparseOp_le_tsum_sparseSlice_succ`.
* Lines 248–268 (Layer Decomposition, pairwise disjoint remainders `E_Q`, and bottom sets `Q_u`):
  `maximalCubes`, `layerSet`, `layerRem`, `layerBottom`, `iUnion_layerSet_eq`,
  `layerSet_succ_ssubset_eq_dyadicChildren`, `disjoint_layerRem`, `volume_layerBottom_le`,
  `subset_layerBottom_union_biUnion_layerRem`.
* Lines 241–302 (Lemma 3.1, Layer Part and Bottom Part estimates): `criticalLemmaConst`,
  `lintegral_fractionalSparseOp_scaleTruncatedSparse_le`,
  `lintegral_fractionalSparseOp_sparseSlice_le`.

## Formalization notes

* Lemma 3.1 (`lintegral_fractionalSparseOp_sparseSlice_le`) and the step-parameterized slice
  estimate (`lintegral_fractionalSparseOp_sparseSlice_step_le`) hold for arbitrary `Λ₀`-sparse
  collections without `N`-regularity or the contractive hypothesis `Λ₁ * N^(α/d) * Λ₀^(1-α/d) < 1`,
  by pairing the Orlicz–Hölder estimate on `ε ∩ Q_u` with the sparse remainder measure lower
  bound `|E_Q| ≥ (1 - Λ₀) * |Q|` and pulling the sum up to the pairwise disjoint maximal cubes
  `maximalCubes 𝒯`.
-/

public section

open Filter Function MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2109_01977

/-! ### 1. Dyadic-Geometric Level Slicing (`sparseSlice`) -/

section LevelSlicing

/-- The `k`-th geometric level slice
`{Q ∈ 𝒮 | Λ₁ ^ (-k - 1) < ⟨f⟩_{α, Q} ≤ Λ₁ ^ (-k)}` of a cube family `𝒮`. -/
noncomputable def sparseSlice (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (Λ₁ : ℝ) (k : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {Q ∈ 𝒮 | ENNReal.ofReal (Λ₁ ^ (-(k : ℤ) - 1)) < fractionalCubeAvg d α f Q ∧
    fractionalCubeAvg d α f Q ≤ ENNReal.ofReal (Λ₁ ^ (-(k : ℤ)))}

/-- Definitional unfolding of `sparseSlice`. -/
theorem sparseSlice_def (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (Λ₁ : ℝ) (k : ℕ) :
    sparseSlice d 𝒮 α f Λ₁ k =
      {Q ∈ 𝒮 | ENNReal.ofReal (Λ₁ ^ (-(k : ℤ) - 1)) < fractionalCubeAvg d α f Q ∧
        fractionalCubeAvg d α f Q ≤ ENNReal.ofReal (Λ₁ ^ (-(k : ℤ)))} := by rfl

/-- Membership characterization for `sparseSlice`. -/
@[simp, grind =]
theorem mem_sparseSlice {d : ℕ} {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {α : ℝ} {F : Type*} [ENorm F] {f : EuclideanSpace ℝ (Fin d) → F} {Λ₁ : ℝ} {k : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} :
    Q ∈ sparseSlice d 𝒮 α f Λ₁ k ↔
      Q ∈ 𝒮 ∧ ENNReal.ofReal (Λ₁ ^ (-(k : ℤ) - 1)) < fractionalCubeAvg d α f Q ∧
        fractionalCubeAvg d α f Q ≤ ENNReal.ofReal (Λ₁ ^ (-(k : ℤ))) := by rfl

/-- Every level slice `sparseSlice d 𝒮 α f Λ₁ k` is contained in `𝒮`. -/
theorem sparseSlice_subset (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (Λ₁ : ℝ) (k : ℕ) :
    sparseSlice d 𝒮 α f Λ₁ k ⊆ 𝒮 := fun _ h ↦ h.1

/-- Level slicing preserves `Λ₀`-sparsity. -/
theorem IsSparseCollectionWith.sparseSlice {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ}
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (α : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (Λ₁ : ℝ) (k : ℕ) :
    IsSparseCollectionWith d 𝒟 (Papers.arxiv_2109_01977.sparseSlice d 𝒮 α f Λ₁ k) Λ₀ :=
  hsp.mono (sparseSlice_subset d 𝒮 α f Λ₁ k)

/-- Distinct level slices `sparseSlice d 𝒮 α f Λ₁ k` (`1 ≤ Λ₁`) are pairwise disjoint. -/
theorem disjoint_sparseSlice_of_ne {d : ℕ} {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {α : ℝ} {F : Type*} [ENorm F] {f : EuclideanSpace ℝ (Fin d) → F} {Λ₁ : ℝ}
    (hΛ₁ : 1 ≤ Λ₁) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (sparseSlice d 𝒮 α f Λ₁ k₁) (sparseSlice d 𝒮 α f Λ₁ k₂) := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ ?_
  have hzpow : Λ₁ ^ (-(k₂ : ℤ)) ≤ Λ₁ ^ (-(k₁ : ℤ) - 1) :=
    zpow_le_zpow_right₀ hΛ₁ (by omega : -(k₂ : ℤ) ≤ -(k₁ : ℤ) - 1)
  exact (hQ₁.2.1.trans_le ((ENNReal.ofReal_le_ofReal hzpow).trans' hQ₂.2.2)).false

/-- For `1 ≤ Λ₁` and `k : ℕ`, restricting `𝒮` to cubes with `⟨f⟩_{α, Q} ≤ Λ₁⁻¹` does not change
`sparseSlice d _ α f Λ₁ (k + 1)`. -/
@[simp]
theorem sparseSlice_filter_le_inv_eq {d : ℕ} (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) {Λ₁ : ℝ} (hΛ₁ : 1 ≤ Λ₁)
    (k : ℕ) :
    sparseSlice d {Q ∈ 𝒮 | fractionalCubeAvg d α f Q ≤ ENNReal.ofReal Λ₁⁻¹} α f Λ₁ (k + 1) =
      sparseSlice d 𝒮 α f Λ₁ (k + 1) := by
  ext Q; simp only [mem_sparseSlice, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hQ, _⟩, hlo, hhi⟩ ↦ ⟨hQ, hlo, hhi⟩, fun ⟨hQ, hlo, hhi⟩ ↦ ⟨⟨hQ, ?_⟩, hlo, hhi⟩⟩
  have hzpow : Λ₁ ^ (-((k + 1 : ℕ) : ℤ)) ≤ Λ₁⁻¹ :=
    zpow_neg_one Λ₁ ▸ zpow_le_zpow_right₀ hΛ₁ (by omega)
  exact hhi.trans (ENNReal.ofReal_le_ofReal hzpow)

/-- For `1 < Λ₁`, the union `⋃ k : ℕ, sparseSlice d 𝒮 α f Λ₁ (k + 1)` equals the set of cubes in
`𝒮` satisfying `0 < ⟨f⟩_{α, Q} ≤ Λ₁⁻¹`. -/
theorem iUnion_sparseSlice_succ_eq {d : ℕ} (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) {Λ₁ : ℝ} (hΛ₁ : 1 < Λ₁) :
    (⋃ k : ℕ, sparseSlice d 𝒮 α f Λ₁ (k + 1)) =
      {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q ∧
        fractionalCubeAvg d α f Q ≤ ENNReal.ofReal Λ₁⁻¹} := by
  have hΛ₁_pos : 0 < Λ₁ := zero_lt_one.trans hΛ₁
  ext Q; simp only [Set.mem_iUnion, mem_sparseSlice, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hQ, hlo, hhi⟩
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ) - 1)) :=
      ENNReal.ofReal_pos.mpr (zpow_pos hΛ₁_pos _)
    have hzpow : Λ₁ ^ (-((k + 1 : ℕ) : ℤ)) ≤ Λ₁⁻¹ :=
      zpow_neg_one Λ₁ ▸ zpow_le_zpow_right₀ hΛ₁.le (by omega)
    exact ⟨hQ, hpos.trans hlo, hhi.trans (ENNReal.ofReal_le_ofReal hzpow)⟩
  · rintro ⟨hQ, hpos, hle⟩
    classical
    have hfin : fractionalCubeAvg d α f Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    let r : ℝ := (fractionalCubeAvg d α f Q).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hpos.ne' hfin
    have hr_ofReal : ENNReal.ofReal r = fractionalCubeAvg d α f Q := ENNReal.ofReal_toReal hfin
    have hr_le : r ≤ Λ₁⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hΛ₁_pos.le)).mp (hr_ofReal.symm ▸ hle)
    have htend : Tendsto (fun k : ℕ ↦ (Λ₁⁻¹) ^ (k + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hΛ₁_pos.le)
        (inv_lt_one_of_one_lt₀ hΛ₁)).comp (tendsto_add_atTop_nat 2)
    have hex : ∃ k : ℕ, Λ₁ ^ (-((k + 1 : ℕ) : ℤ) - 1) < r := by
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hr_pos)).exists
      refine ⟨k, ?_⟩
      have heq : Λ₁ ^ (-((k + 1 : ℕ) : ℤ) - 1) = (Λ₁⁻¹) ^ (k + 2) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]; exact congrArg (Λ₁ ^ ·) (by omega)
      rwa [heq]
    have hk₀_lt : Λ₁ ^ (-((Nat.find hex + 1 : ℕ) : ℤ) - 1) < r := Nat.find_spec hex
    have hk₀_le : r ≤ Λ₁ ^ (-((Nat.find hex + 1 : ℕ) : ℤ)) := by
      rcases hk₀ : Nat.find hex with _ | k'
      · simpa [zpow_neg_one] using hr_le
      · have hnot : ¬ Λ₁ ^ (-((k' + 1 : ℕ) : ℤ) - 1) < r := Nat.find_min hex (by omega)
        have hexp_eq : -((k' + 1 : ℕ) : ℤ) - 1 = -((k' + 1 + 1 : ℕ) : ℤ) := by omega
        exact hexp_eq ▸ not_lt.mp hnot
    exact ⟨Nat.find hex, hQ, hr_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hk₀_lt,
      hr_ofReal ▸ ENNReal.ofReal_le_ofReal hk₀_le⟩

/-- When every `Q ∈ 𝒮` satisfies `⟨f⟩_{α, Q} ≤ Λ₁⁻¹` and `1 < Λ₁`, the slices
`sparseSlice d 𝒮 α f Λ₁ (k + 1)` (`k : ℕ`) exhaust `{Q ∈ 𝒮 | 0 < ⟨f⟩_{α, Q}}`. -/
theorem iUnion_sparseSlice_succ_eq_pos {d : ℕ} {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {α : ℝ} {F : Type*} [ENorm F] {f : EuclideanSpace ℝ (Fin d) → F} {Λ₁ : ℝ} (hΛ₁ : 1 < Λ₁)
    (hbound : ∀ Q ∈ 𝒮, fractionalCubeAvg d α f Q ≤ ENNReal.ofReal Λ₁⁻¹) :
    (⋃ k : ℕ, sparseSlice d 𝒮 α f Λ₁ (k + 1)) = {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q} := by
  rw [iUnion_sparseSlice_succ_eq 𝒮 α f hΛ₁]; ext Q; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨hQ, hpos, _⟩ ↦ ⟨hQ, hpos⟩, fun ⟨hQ, hpos⟩ ↦ ⟨hQ, hpos, hbound Q hQ⟩⟩

/-- Discarding cubes with zero fractional average leaves `fractionalSparseOp` unchanged (`0 < ν`).
-/
theorem fractionalSparseOp_posAvg_eq {d : ℕ} (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {ν : ℝ} (hν : 0 < ν) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q} α ν f x =
      fractionalSparseOp d 𝒮 α ν f x := by
  rw [fractionalSparseOp_def, fractionalSparseOp_def]; congr 1
  let g : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun Q ↦ fractionalCubeAvg d α f Q ^ ν * Q.indicator 1 x
  change (∑' Q : {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q}, g Q.1) = ∑' Q : 𝒮, g Q.1
  rw [tsum_subtype {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q} g, tsum_subtype 𝒮 g]
  refine tsum_congr fun Q ↦ ?_
  by_cases hQ : Q ∈ 𝒮
  · by_cases hpos : 0 < fractionalCubeAvg d α f Q
    · have hmem : Q ∈ {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q} := ⟨hQ, hpos⟩
      simp [hQ, hmem]
    · have hzero : fractionalCubeAvg d α f Q = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
      have hnot : Q ∉ {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q} := fun h ↦ hpos h.2
      simp [g, hQ, hnot, hzero, ENNReal.zero_rpow_of_pos hν]
  · have hnot : Q ∉ {Q ∈ 𝒮 | 0 < fractionalCubeAvg d α f Q} := fun h ↦ hQ h.1
    simp [hQ, hnot]

/-- If `1 < Λ₁`, `1 ≤ ν`, and every `Q ∈ 𝒮` satisfies `⟨f⟩_{α, Q} ≤ Λ₁⁻¹`, then
`fractionalSparseOp d 𝒮 α ν f x` is bounded by the sum over `k : ℕ` of
`fractionalSparseOp d (sparseSlice d 𝒮 α f Λ₁ (k + 1)) α ν f x`. -/
theorem fractionalSparseOp_le_tsum_sparseSlice_succ {d : ℕ}
    {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {α ν : ℝ} (hν : 1 ≤ ν) {Λ₁ : ℝ} (hΛ₁ : 1 < Λ₁)
    {F : Type*} [ENorm F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hbound : ∀ Q ∈ 𝒮, fractionalCubeAvg d α f Q ≤ ENNReal.ofReal Λ₁⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν f x ≤
      ∑' k : ℕ, fractionalSparseOp d (sparseSlice d 𝒮 α f Λ₁ (k + 1)) α ν f x := by
  rw [← fractionalSparseOp_posAvg_eq 𝒮 α (zero_lt_one.trans_le hν) f x]
  exact fractionalSparseOp_biUnion_le_tsum hν (iUnion_sparseSlice_succ_eq_pos hΛ₁ hbound).symm f x

end LevelSlicing

/-! ### 2. Inductive Layer Decomposition (`maximalCubes`, `layerSet`, `layerRem`, `layerBottom`) -/

section LayerDecomposition

/-- The inclusion-maximal sets `{Q ∈ 𝒯 | ∀ R ∈ 𝒯, Q ⊆ R → Q = R}` of a set family `𝒯`. -/
def maximalCubes {α : Type*} (𝒯 : Set (Set α)) : Set (Set α) :=
  {Q ∈ 𝒯 | ∀ R ∈ 𝒯, Q ⊆ R → Q = R}

/-- Definitional unfolding of `maximalCubes`. -/
theorem maximalCubes_def {α : Type*} (𝒯 : Set (Set α)) :
    maximalCubes 𝒯 = {Q ∈ 𝒯 | ∀ R ∈ 𝒯, Q ⊆ R → Q = R} := by rfl

/-- Membership characterization for `maximalCubes`. -/
@[simp, grind =]
theorem mem_maximalCubes {α : Type*} {𝒯 : Set (Set α)} {Q : Set α} :
    Q ∈ maximalCubes 𝒯 ↔ Q ∈ 𝒯 ∧ ∀ R ∈ 𝒯, Q ⊆ R → Q = R := by rfl

/-- Every maximal element of `𝒯` belongs to `𝒯`. -/
theorem maximalCubes_subset {α : Type*} (𝒯 : Set (Set α)) : maximalCubes 𝒯 ⊆ 𝒯 :=
  fun _ h ↦ h.1

/-- Inside any dyadic grid `𝒟`, the maximal cubes of `𝒯 ⊆ 𝒟` are pairwise disjoint. -/
theorem pairwiseDisjoint_maximalCubes {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟) :
    (maximalCubes 𝒯).PairwiseDisjoint id := by
  rintro Q₁ ⟨hQ₁, hmax₁⟩ Q₂ ⟨hQ₂, hmax₂⟩ hne
  rcases h𝒟.subset_or_subset_or_disjoint (h𝒯 hQ₁) (h𝒯 hQ₂) with hsub | hsub | hdisj
  · exact absurd (hmax₁ Q₂ hQ₂ hsub) hne
  · exact absurd (hmax₂ Q₁ hQ₁ hsub).symm hne
  · exact hdisj

/-- If the dyadic scales in `𝒯 ⊆ 𝒟` are bounded above, every `Q ∈ 𝒯` is contained in some
`M ∈ maximalCubes 𝒯`. -/
theorem exists_mem_maximalCubes_of_scale_le {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {B : ℤ} (hB : ∀ R ∈ 𝒯, dyadicScale d R ≤ B)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒯) :
    ∃ M ∈ maximalCubes 𝒯, Q ⊆ M := by
  have hbdd : ∃ B' : ℤ, ∀ j : ℤ, (∃ R ∈ 𝒯, dyadicScale d R = j ∧ Q ⊆ R) → j ≤ B' :=
    ⟨B, fun _ ⟨R, hR𝒯, hsc, _⟩ ↦ hsc ▸ hB R hR𝒯⟩
  obtain ⟨j₀, ⟨M, hM𝒯, rfl, hQM⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j : ℤ ↦ ∃ R ∈ 𝒯, dyadicScale d R = j ∧ Q ⊆ R)
    hbdd ⟨dyadicScale d Q, Q, hQ, rfl, Subset.rfl⟩
  refine ⟨M, ⟨hM𝒯, fun R hR𝒯 hMR ↦ ?_⟩, hQM⟩
  by_contra hne
  have hlt := h𝒟.dyadicScale_strictMono (h𝒯 hM𝒯) (h𝒯 hR𝒯) (ssubset_of_subset_of_ne hMR hne)
  have hle := hmax (dyadicScale d R) ⟨R, hR𝒯, rfl, hQM.trans hMR⟩
  omega

/-- Inductive layer decomposition of a set family `𝒯`: layer `0` consists of `maximalCubes 𝒯`, and
layer `v + 1` consists of `maximalCubes (𝒯 \ ⋃ l ≤ v, layerSet 𝒯 l)`. -/
def layerSet {α : Type*} (𝒯 : Set (Set α)) : ℕ → Set (Set α)
  | 0 => maximalCubes 𝒯
  | v + 1 => maximalCubes (𝒯 \ ⋃ l ≤ v, layerSet 𝒯 l)
termination_by v => v
decreasing_by omega

/-- Layer `0` of `layerSet 𝒯` is `maximalCubes 𝒯`. -/
@[simp, grind =]
theorem layerSet_zero {α : Type*} (𝒯 : Set (Set α)) : layerSet 𝒯 0 = maximalCubes 𝒯 := by
  rw [layerSet]

/-- Layer `v + 1` of `layerSet 𝒯` is `maximalCubes (𝒯 \ ⋃ l ≤ v, layerSet 𝒯 l)`. -/
@[simp]
theorem layerSet_succ {α : Type*} (𝒯 : Set (Set α)) (v : ℕ) :
    layerSet 𝒯 (v + 1) = maximalCubes (𝒯 \ ⋃ l ≤ v, layerSet 𝒯 l) := by
  rw [layerSet]

/-- Unified characterization of `layerSet 𝒯 v` for all `v : ℕ` as maximal elements of
`𝒯 \ ⋃ l < v, layerSet 𝒯 l`. -/
theorem layerSet_eq_maximalCubes_sdiff {α : Type*} (𝒯 : Set (Set α)) (v : ℕ) :
    layerSet 𝒯 v = maximalCubes (𝒯 \ ⋃ l < v, layerSet 𝒯 l) := by
  rcases v with _ | v
  · simp
  · rw [layerSet_succ]; congr 2; ext Q; simp only [Set.mem_iUnion]
    exact exists_congr fun l ↦ ⟨fun ⟨hl, hQ⟩ ↦ ⟨Nat.lt_succ_of_le hl, hQ⟩,
      fun ⟨hl, hQ⟩ ↦ ⟨Nat.le_of_lt_succ hl, hQ⟩⟩

/-- Every layer `layerSet 𝒯 v` is a subset of `𝒯`. -/
theorem layerSet_subset {α : Type*} (𝒯 : Set (Set α)) (v : ℕ) : layerSet 𝒯 v ⊆ 𝒯 := by
  rw [layerSet_eq_maximalCubes_sdiff]
  exact (maximalCubes_subset _).trans Set.sdiff_subset

/-- Distinct layers `layerSet 𝒯 v₁` and `layerSet 𝒯 v₂` (`v₁ ≠ v₂`) are disjoint as cube families.
-/
theorem disjoint_layerSet_of_ne {α : Type*} (𝒯 : Set (Set α)) {v₁ v₂ : ℕ} (hne : v₁ ≠ v₂) :
    Disjoint (layerSet 𝒯 v₁) (layerSet 𝒯 v₂) := by
  wlog hlt : v₁ < v₂ generalizing v₁ v₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [layerSet_eq_maximalCubes_sdiff 𝒯 v₂]
  exact Set.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ hQ₂.1.2 (Set.mem_iUnion₂.mpr ⟨v₁, hlt, hQ₁⟩)

/-- Inside a dyadic grid `𝒟`, each layer `layerSet 𝒯 v` of `𝒯 ⊆ 𝒟` consists of pairwise disjoint
cubes. -/
theorem pairwiseDisjoint_layerSet {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    (v : ℕ) :
    (layerSet 𝒯 v).PairwiseDisjoint id := by
  rw [layerSet_eq_maximalCubes_sdiff]
  exact pairwiseDisjoint_maximalCubes h𝒟 (Set.sdiff_subset.trans h𝒯)

/-- Any proper subcube `R ∈ 𝒯` of `Q ∈ layerSet 𝒯 v` cannot belong to `layerSet 𝒯 l` for any
`l ≤ v`. -/
private lemma notMem_layerSet_of_ssubset_of_le {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {v l : ℕ} (hlv : l ≤ v) {Q R : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ layerSet 𝒯 v) (hR : R ∈ 𝒯) (hRQ : R ⊂ Q) :
    R ∉ layerSet 𝒯 l := by
  intro hRl
  rcases eq_or_lt_of_le hlv with rfl | hlt
  · have hdisj := pairwiseDisjoint_layerSet h𝒟 h𝒯 l hRl hQ hRQ.ne
    exact (h𝒟.nonempty (h𝒯 hR)).ne_empty (hdisj.eq_bot_of_le hRQ.subset)
  · rw [layerSet_eq_maximalCubes_sdiff] at hQ hRl
    have hQ_rem : Q ∈ 𝒯 \ ⋃ m < l, layerSet 𝒯 m :=
      ⟨hQ.1.1, fun hmem ↦ hQ.1.2 (by
        obtain ⟨m, hm, hQm⟩ := Set.mem_iUnion₂.mp hmem
        exact Set.mem_iUnion₂.mpr ⟨m, hm.trans hlt, hQm⟩)⟩
    exact hRQ.ne (hRl.2 Q hQ_rem hRQ.subset)

/-- For `Q ∈ layerSet 𝒯 v`, the cubes of `layerSet 𝒯 (v + 1)` strictly contained in `Q` are
precisely the immediate children `dyadicChildren 𝒯 Q`. -/
theorem layerSet_succ_ssubset_eq_dyadicChildren {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 v) :
    {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q} = dyadicChildren 𝒯 Q := by
  ext P
  simp only [mem_ofPred_eq, layerSet_succ, mem_maximalCubes, Set.mem_sdiff, Set.mem_iUnion,
    not_exists, mem_dyadicChildren]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨hP𝒯, _⟩, hmax⟩, hPQ⟩
    exact ⟨hP𝒯, hPQ, fun R hR𝒯 hPR hRQ ↦
      hmax R ⟨hR𝒯, fun l hl ↦ notMem_layerSet_of_ssubset_of_le h𝒟 h𝒯 hl hQ hR𝒯 hRQ⟩ hPR⟩
  · rintro ⟨hP𝒯, hPQ, hch⟩
    refine ⟨⟨⟨hP𝒯, fun l hl ↦ notMem_layerSet_of_ssubset_of_le h𝒟 h𝒯 hl hQ hP𝒯 hPQ⟩,
      fun R ⟨hR𝒯, hRnot⟩ hPR ↦ ?_⟩, hPQ⟩
    have hQ𝒯 : Q ∈ 𝒯 := layerSet_subset 𝒯 v hQ
    rcases h𝒟.subset_or_subset_or_disjoint (h𝒯 hR𝒯) (h𝒯 hQ𝒯) with hRQ | hQR | hdisj
    · exact hch R hR𝒯 hPR
        (ssubset_of_subset_of_ne hRQ fun heq ↦ hRnot v le_rfl (heq ▸ hQ))
    · exfalso
      have hQv := hQ; rw [layerSet_eq_maximalCubes_sdiff] at hQv
      have hR_rem : R ∈ 𝒯 \ ⋃ m < v, layerSet 𝒯 m :=
        ⟨hR𝒯, fun hmem ↦ let ⟨m, hm, hRm⟩ := Set.mem_iUnion₂.mp hmem; hRnot m hm.le hRm⟩
      exact hRnot v le_rfl (hQv.2 R hR_rem hQR ▸ hQ)
    · exfalso
      obtain ⟨x, hxP⟩ := h𝒟.nonempty (h𝒯 hP𝒯)
      exact Set.disjoint_left.mp hdisj (hPR hxP) (hPQ.subset hxP)

/-- If the dyadic scales in `𝒯 ⊆ 𝒟` are bounded above by `B`, every cube in `𝒯 \ ⋃ l ≤ v, ...` is
strictly contained in some cube of `layerSet 𝒯 v`. -/
private lemma exists_ssupset_mem_layerSet_of_scale_le {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {B : ℤ} (hB : ∀ R ∈ 𝒯, dyadicScale d R ≤ B) (v : ℕ)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : P ∈ 𝒯 \ ⋃ l ≤ v, layerSet 𝒯 l) :
    ∃ Q ∈ layerSet 𝒯 v, P ⊂ Q := by
  have hP_lt : P ∈ 𝒯 \ ⋃ l < v, layerSet 𝒯 l :=
    ⟨hP.1, fun hmem ↦ hP.2 (by
      obtain ⟨l, hl, hPl⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion₂.mpr ⟨l, hl.le, hPl⟩)⟩
  obtain ⟨Q, hQmax, hPQ⟩ := exists_mem_maximalCubes_of_scale_le h𝒟
    (Set.sdiff_subset.trans h𝒯) (fun R hR ↦ hB R hR.1) hP_lt
  rw [← layerSet_eq_maximalCubes_sdiff] at hQmax
  exact ⟨Q, hQmax, ssubset_of_subset_of_ne hPQ fun heq ↦
    hP.2 (Set.mem_iUnion₂.mpr ⟨v, le_rfl, heq ▸ hQmax⟩)⟩

/-- On a scale-truncated family `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K`, every `Q ∈ layerSet 𝒯 v` has
dyadic scale at most `K - v`. -/
theorem dyadicScale_le_sub_of_mem_layerSet {d K : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K) :
    ∀ {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}, Q ∈ layerSet 𝒯 v →
      dyadicScale d Q ≤ (K : ℤ) - (v : ℤ)
  | 0, Q, hQ => by
      have hsc := (mem_scaleTruncatedSparse.mp (h𝒯 (layerSet_subset 𝒯 0 hQ))).2.2; omega
  | v + 1, Q, hQ => by
      have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯.trans (scaleTruncatedSparse_subset d 𝒟 K)
      have hB : ∀ R ∈ 𝒯, dyadicScale d R ≤ (K : ℤ) :=
        fun R hR ↦ (mem_scaleTruncatedSparse.mp (h𝒯 hR)).2.2
      have hQ_rem : Q ∈ 𝒯 \ ⋃ l ≤ v, layerSet 𝒯 l := (layerSet_succ 𝒯 v ▸ hQ).1
      obtain ⟨Q₀, hQ₀, hQQ₀⟩ := exists_ssupset_mem_layerSet_of_scale_le h𝒟 h𝒯_𝒟 hB v hQ_rem
      have hlt := h𝒟.dyadicScale_strictMono (h𝒯_𝒟 (layerSet_subset 𝒯 (v + 1) hQ))
        (h𝒯_𝒟 (layerSet_subset 𝒯 v hQ₀)) hQQ₀
      have hih := dyadicScale_le_sub_of_mem_layerSet h𝒟 h𝒯 hQ₀
      omega

/-- For `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K`, all layers `layerSet 𝒯 v` with `v > 2 * K` are empty. -/
theorem layerSet_eq_empty_of_gt {d K v : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K) (hv : 2 * K < v) :
    layerSet 𝒯 v = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ ?_
  have hlo := (mem_scaleTruncatedSparse.mp (h𝒯 (layerSet_subset 𝒯 v hQ))).2.1
  have hhi := dyadicScale_le_sub_of_mem_layerSet h𝒟 h𝒯 hQ
  omega

/-- Exhaustion of any scale-truncated collection `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K` by its layers:
`⋃ v : ℕ, layerSet 𝒯 v = 𝒯`. -/
theorem iUnion_layerSet_eq {d K : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K) :
    (⋃ v : ℕ, layerSet 𝒯 v) = 𝒯 := by
  refine le_antisymm (Set.iUnion_subset (layerSet_subset 𝒯)) fun Q hQ ↦ ?_
  by_contra hnot
  have hQ_rem : Q ∈ 𝒯 \ ⋃ l ≤ 2 * K, layerSet 𝒯 l := ⟨hQ, fun hmem ↦ by
    obtain ⟨l, -, hQl⟩ := Set.mem_iUnion₂.mp hmem
    exact hnot (Set.mem_iUnion.mpr ⟨l, hQl⟩)⟩
  have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯.trans (scaleTruncatedSparse_subset d 𝒟 K)
  obtain ⟨M, hM, -⟩ := exists_mem_maximalCubes_of_scale_le h𝒟 (Set.sdiff_subset.trans h𝒯_𝒟)
    (fun R hR ↦ (mem_scaleTruncatedSparse.mp (h𝒯 hR.1)).2.2) hQ_rem
  rw [← layerSet_succ, layerSet_eq_empty_of_gt h𝒟 h𝒯 (by omega : 2 * K < 2 * K + 1)] at hM
  exact hM

/-- The dense remainder `E_Q = Q \ ⋃ P ∈ {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q}, P` of `Q` at layer
`v`. -/
def layerRem {α : Type*} (𝒯 : Set (Set α)) (v : ℕ) (Q : Set α) : Set α :=
  Q \ ⋃ P ∈ {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q}, P

/-- Definitional unfolding of `layerRem`. -/
theorem layerRem_def {α : Type*} (𝒯 : Set (Set α)) (v : ℕ) (Q : Set α) :
    layerRem 𝒯 v Q = Q \ ⋃ P ∈ {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q}, P := by rfl

/-- Every remainder `layerRem 𝒯 v Q` is a subset of `Q`. -/
theorem layerRem_subset {α : Type*} (𝒯 : Set (Set α)) (v : ℕ) (Q : Set α) :
    layerRem 𝒯 v Q ⊆ Q := Set.sdiff_subset

/-- For `Q ∈ layerSet 𝒯 v` (`𝒯 ⊆ 𝒟`), `layerRem 𝒯 v Q` equals `Q \ ⋃ P ∈ dyadicChildren 𝒯 Q, P`. -/
theorem layerRem_eq_sdiff_dyadicChildren {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 v) :
    layerRem 𝒯 v Q = Q \ ⋃ P ∈ dyadicChildren 𝒯 Q, P := by
  rw [layerRem_def, layerSet_succ_ssubset_eq_dyadicChildren h𝒟 h𝒯 hQ]

/-- For `Q ∈ layerSet 𝒯 v` (`𝒯 ⊆ 𝒟`), `layerRem 𝒯 v Q` equals
`Q \ ⋃ P ∈ properDyadicSubcubes 𝒯 Q, P`. -/
theorem layerRem_eq_sdiff_properDyadicSubcubes {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 v) :
    layerRem 𝒯 v Q = Q \ ⋃ P ∈ properDyadicSubcubes 𝒯 Q, P := by
  rw [layerRem_eq_sdiff_dyadicChildren h𝒟 h𝒯 hQ,
    biUnion_dyadicChildren_eq h𝒟 h𝒯 (h𝒯 (layerSet_subset 𝒯 v hQ))]

/-- Borel measurability of `layerRem 𝒯 v Q` for `Q ∈ 𝒟` and `𝒯 ⊆ 𝒟`. -/
theorem measurableSet_layerRem {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    (v : ℕ) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    MeasurableSet (layerRem 𝒯 v Q) := by
  rw [layerRem_def]
  have hsub : {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q} ⊆ 𝒟 :=
    fun P hP ↦ h𝒯 (layerSet_subset 𝒯 (v + 1) hP.1)
  exact (h𝒟.measurableSet hQ).diff
    (MeasurableSet.biUnion (h𝒟.countable.mono hsub) fun P hP ↦ h𝒟.measurableSet (hsub hP))

/-- Pairwise disjointness of `layerRem 𝒯 v Q` across all pairs `(v, Q)` with `Q ∈ layerSet 𝒯 v`. -/
theorem disjoint_layerRem {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {v₁ v₂ : ℕ} {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hQ₁ : Q₁ ∈ layerSet 𝒯 v₁) (hQ₂ : Q₂ ∈ layerSet 𝒯 v₂)
    (hne : (v₁, Q₁) ≠ (v₂, Q₂)) :
    Disjoint (layerRem 𝒯 v₁ Q₁) (layerRem 𝒯 v₂ Q₂) := by
  have hQne : Q₁ ≠ Q₂ := fun heq ↦ by
    subst heq
    exact Set.disjoint_left.mp
      (disjoint_layerSet_of_ne 𝒯 fun hv ↦ hne (by subst hv; rfl)) hQ₁ hQ₂
  have hQ₁𝒯 : Q₁ ∈ 𝒯 := layerSet_subset 𝒯 v₁ hQ₁
  have hQ₂𝒯 : Q₂ ∈ 𝒯 := layerSet_subset 𝒯 v₂ hQ₂
  rcases h𝒟.subset_or_subset_or_disjoint (h𝒯 hQ₁𝒯) (h𝒯 hQ₂𝒯) with hsub | hsub | hdisj
  · rw [layerRem_eq_sdiff_properDyadicSubcubes h𝒟 h𝒯 hQ₂]
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr
      ⟨Q₁, mem_properDyadicSubcubes.mpr ⟨hQ₁𝒯, ssubset_of_subset_of_ne hsub hQne⟩,
        layerRem_subset 𝒯 v₁ Q₁ hx₁⟩)
  · rw [layerRem_eq_sdiff_properDyadicSubcubes h𝒟 h𝒯 hQ₁]
    exact Set.disjoint_right.mpr fun x hx₂ hx₁ ↦ hx₁.2 (Set.mem_iUnion₂.mpr
      ⟨Q₂, mem_properDyadicSubcubes.mpr ⟨hQ₂𝒯, ssubset_of_subset_of_ne hsub hQne.symm⟩,
        layerRem_subset 𝒯 v₂ Q₂ hx₂⟩)
  · exact hdisj.mono (layerRem_subset 𝒯 v₁ Q₁) (layerRem_subset 𝒯 v₂ Q₂)

/-- Sigma-indexed pairwise disjointness of `layerRem` across `(v : ℕ) × layerSet 𝒯 v`. -/
theorem pairwiseDisjoint_layerRem_sigma {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟) :
    Pairwise (Disjoint on fun p : (v : ℕ) × layerSet 𝒯 v ↦ layerRem 𝒯 p.1 p.2.1) := by
  rintro ⟨v₁, Q₁, hQ₁⟩ ⟨v₂, Q₂, hQ₂⟩ hne
  refine disjoint_layerRem h𝒟 h𝒯 hQ₁ hQ₂ fun heq ↦ hne ?_
  injection heq with hv hQ; subst hv hQ; rfl

/-- The `u`-step bottom union `Q_u = ⋃ P ∈ {P ∈ layerSet 𝒯 (v + u) | P ⊆ Q}, P` for `Q` at layer
`v`. -/
def layerBottom (d : ℕ) (𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))) (v u : ℕ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ P ∈ {P ∈ layerSet 𝒯 (v + u) | P ⊆ Q}, P

/-- Definitional unfolding of `layerBottom`. -/
theorem layerBottom_def (d : ℕ) (𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))) (v u : ℕ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) :
    layerBottom d 𝒯 v u Q = ⋃ P ∈ {P ∈ layerSet 𝒯 (v + u) | P ⊆ Q}, P := by rfl

/-- `layerBottom d 𝒯 v u Q` is always a subset of `Q`. -/
theorem layerBottom_subset (d : ℕ) (𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))) (v u : ℕ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) :
    layerBottom d 𝒯 v u Q ⊆ Q := by
  rw [layerBottom_def]; exact Set.iUnion₂_subset fun _ hP ↦ hP.2

/-- Borel measurability of `layerBottom d 𝒯 v u Q` for `𝒯 ⊆ 𝒟`. -/
theorem measurableSet_layerBottom {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    (v u : ℕ) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet (layerBottom d 𝒯 v u Q) := by
  rw [layerBottom_def]
  have hsub : {P ∈ layerSet 𝒯 (v + u) | P ⊆ Q} ⊆ 𝒟 :=
    fun P hP ↦ h𝒯 (layerSet_subset 𝒯 (v + u) hP.1)
  exact MeasurableSet.biUnion (h𝒟.countable.mono hsub) fun P hP ↦ h𝒟.measurableSet (hsub hP)

/-- Geometric volume contraction of `layerBottom`: if `𝒯` is `Λ₀`-sparse in `𝒟` and
`Q ∈ layerSet 𝒯 v`, then `volume (layerBottom d 𝒯 v u Q) ≤ ENNReal.ofReal (Λ₀ ^ u) * volume Q`. -/
theorem volume_layerBottom_le {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ}
    (h𝒟 : IsDyadicGrid d 𝒟) (hsp : IsSparseCollectionWith d 𝒟 𝒯 Λ₀) (u : ℕ) :
    ∀ {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}, Q ∈ layerSet 𝒯 v →
      volume (layerBottom d 𝒯 v u Q) ≤ ENNReal.ofReal (Λ₀ ^ u) * volume Q := by
  induction u with
  | zero =>
    intro v Q _; simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    exact measure_mono (layerBottom_subset d 𝒯 v 0 Q)
  | succ u ih =>
    intro v Q hQ
    have hsub : layerBottom d 𝒯 v (u + 1) Q ⊆
        ⋃ R ∈ dyadicChildren 𝒯 Q, layerBottom d 𝒯 (v + 1) u R := by
      rw [layerBottom_def]
      refine Set.iUnion₂_subset fun P ⟨hP_layer, hPQ⟩ ↦ ?_
      have hPQ_ne : P ≠ Q := fun heq ↦ Set.disjoint_left.mp
        (disjoint_layerSet_of_ne 𝒯 (by omega : v ≠ v + (u + 1))) hQ (heq ▸ hP_layer)
      obtain ⟨R, hRCh, hPR⟩ := exists_mem_dyadicChildren_of_ssubset h𝒟 hsp.subset
        (hsp.subset (layerSet_subset 𝒯 v hQ)) (layerSet_subset 𝒯 (v + (u + 1)) hP_layer)
        (ssubset_of_subset_of_ne hPQ hPQ_ne)
      have hP_layer' : P ∈ layerSet 𝒯 ((v + 1) + u) := by
        rwa [show (v + 1) + u = v + (u + 1) by omega]
      refine (Set.subset_biUnion_of_mem (u := fun R ↦ layerBottom d 𝒯 (v + 1) u R) hRCh).trans' ?_
      rw [layerBottom_def]; exact Set.subset_biUnion_of_mem (u := id) ⟨hP_layer', hPR⟩
    have hcnt : (dyadicChildren 𝒯 Q).Countable :=
      h𝒟.countable.mono (dyadicChildren_subset.trans hsp.subset)
    have hch_eq := layerSet_succ_ssubset_eq_dyadicChildren h𝒟 hsp.subset hQ
    calc volume (layerBottom d 𝒯 v (u + 1) Q)
      _ ≤ volume (⋃ R ∈ dyadicChildren 𝒯 Q, layerBottom d 𝒯 (v + 1) u R) := measure_mono hsub
      _ ≤ ∑' R : dyadicChildren 𝒯 Q, volume (layerBottom d 𝒯 (v + 1) u R.1) :=
          measure_biUnion_le volume hcnt _
      _ ≤ ∑' R : dyadicChildren 𝒯 Q, ENNReal.ofReal (Λ₀ ^ u) * volume R.1 :=
          tsum_le_tsum fun R ↦ ih ((hch_eq.symm ▸ R.2 : R.1 ∈ {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q}).1)
      _ = ENNReal.ofReal (Λ₀ ^ u) * ∑' R : dyadicChildren 𝒯 Q, volume R.1 := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Λ₀ ^ u) * (ENNReal.ofReal Λ₀ * volume Q) :=
          mul_le_mul_of_nonneg_left
            (hsp.tsum_volume_dyadicChildren_le h𝒟 (layerSet_subset 𝒯 v hQ)) zero_le
      _ = ENNReal.ofReal (Λ₀ ^ (u + 1)) * volume Q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hsp.pos.le u), ← pow_succ]

/-- Decomposition of any `Q ∈ layerSet 𝒯 v` into `layerBottom d 𝒯 v u Q` and the `u` layers of
dense remainders `layerRem 𝒯 (v + l) Q'` (`l < u`, `Q' ⊆ Q`). -/
theorem subset_layerBottom_union_biUnion_layerRem {d : ℕ}
    {𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} {v : ℕ} (u : ℕ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 v) :
    Q ⊆ layerBottom d 𝒯 v u Q ∪
      ⋃ l < u, ⋃ Q' ∈ {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q}, layerRem 𝒯 (v + l) Q' := by
  induction u with
  | zero =>
    intro x hx; refine Set.mem_union_left _ ?_; rw [layerBottom_def]
    exact Set.mem_iUnion₂.mpr ⟨Q, ⟨by simpa using hQ, Subset.rfl⟩, hx⟩
  | succ u ih =>
    intro x hx
    rcases ih hx with hx_bot | hx_rem
    · rw [layerBottom_def] at hx_bot
      obtain ⟨Q', ⟨hQ'_layer, hQ'Q⟩, hxQ'⟩ := Set.mem_iUnion₂.mp hx_bot
      by_cases hx_rem' : x ∈ layerRem 𝒯 (v + u) Q'
      · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨u, Nat.lt_succ_self u,
          Set.mem_iUnion₂.mpr ⟨Q', ⟨hQ'_layer, hQ'Q⟩, hx_rem'⟩⟩)
      · rw [layerRem_def, Set.mem_sdiff, not_and, not_not] at hx_rem'
        obtain ⟨P, ⟨hP_layer, hPQ'⟩, hxP⟩ := Set.mem_iUnion₂.mp (hx_rem' hxQ')
        refine Set.mem_union_left _ ?_; rw [layerBottom_def]
        have hP_layer' : P ∈ layerSet 𝒯 (v + (u + 1)) := by
          rwa [show v + (u + 1) = v + u + 1 by omega]
        exact Set.mem_iUnion₂.mpr ⟨P, ⟨hP_layer', hPQ'.subset.trans hQ'Q⟩, hxP⟩
    · obtain ⟨l, hlu, hx_l⟩ := Set.mem_iUnion₂.mp hx_rem
      exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, Nat.lt_succ_of_lt hlu, hx_l⟩)

/-- Exact set equality corresponding to `subset_layerBottom_union_biUnion_layerRem`. -/
theorem eq_layerBottom_union_biUnion_layerRem {d : ℕ}
    {𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} {v : ℕ} (u : ℕ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 v) :
    Q = layerBottom d 𝒯 v u Q ∪
      ⋃ l < u, ⋃ Q' ∈ {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q}, layerRem 𝒯 (v + l) Q' := by
  refine le_antisymm (subset_layerBottom_union_biUnion_layerRem u hQ)
    (Set.union_subset (layerBottom_subset d 𝒯 v u Q) ?_)
  exact Set.iUnion₂_subset fun l _ ↦
    Set.iUnion₂_subset fun Q' hQ' ↦ (layerRem_subset 𝒯 (v + l) Q').trans hQ'.2

end LayerDecomposition

/-! ### 3. Critical Orlicz–Sparse Slice Estimate -/

section CriticalLemma

/-- Explicit constant `(Λ₁ / (1 - Λ₀)) * (2 * cubeOrliczDomConst d α)` governing the bottom-part
estimate on each level slice. -/
noncomputable def criticalLemmaConst (d : ℕ) (α Λ₀ Λ₁ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Λ₁ / (1 - Λ₀) * (2 * cubeOrliczDomConst d α))

/-- Definitional unfolding of `criticalLemmaConst`. -/
theorem criticalLemmaConst_def (d : ℕ) (α Λ₀ Λ₁ : ℝ) :
    criticalLemmaConst d α Λ₀ Λ₁ =
      ENNReal.ofReal (Λ₁ / (1 - Λ₀) * (2 * cubeOrliczDomConst d α)) := by rfl

private lemma tsum_finset_sum_comm {α β : Type*} (s : Finset β) (f : α → β → ℝ≥0∞) :
    (∑' a, ∑ b ∈ s, f a b) = ∑ b ∈ s, ∑' a, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b₀ s hb₀ ih => simp_rw [Finset.sum_insert hb₀, tsum_add, ih]

/-- Sparse remainder measure lower bound: for `Q ∈ layerSet 𝒯 v` inside a `Λ₀`-sparse family
`𝒯 ⊆ 𝒟`, `ENNReal.ofReal (1 - Λ₀) * volume Q ≤ volume (layerRem 𝒯 v Q)`. -/
private lemma mul_volume_le_volume_layerRem {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ}
    (h𝒟 : IsDyadicGrid d 𝒟) (hsp : IsSparseCollectionWith d 𝒟 𝒯 Λ₀)
    {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 v) :
    ENNReal.ofReal (1 - Λ₀) * volume Q ≤ volume (layerRem 𝒯 v Q) := by
  have hQ𝒯 : Q ∈ 𝒯 := layerSet_subset 𝒯 v hQ
  have hQ𝒟 : Q ∈ 𝒟 := hsp.subset hQ𝒯
  have hQm : MeasurableSet Q := h𝒟.measurableSet hQ𝒟
  have hQt : volume Q ≠ ∞ := h𝒟.volume_ne_top hQ𝒟
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ P ∈ properDyadicSubcubes 𝒯 Q, P
  have hU_sub : U ⊆ Q := Set.iUnion₂_subset fun _ hP ↦ (mem_properDyadicSubcubes.mp hP).2.subset
  have hcnt : (properDyadicSubcubes 𝒯 Q).Countable :=
    h𝒟.countable.mono (fun _ hP ↦ hsp.subset (mem_properDyadicSubcubes.mp hP).1)
  have hUm : MeasurableSet U := MeasurableSet.biUnion hcnt fun _ hP ↦
    h𝒟.measurableSet (hsp.subset (mem_properDyadicSubcubes.mp hP).1)
  have hU_vol : volume U ≤ ENNReal.ofReal Λ₀ * volume Q :=
    hsp.volume_biUnion_properDyadicSubcubes_le hQ𝒯
  have hadd : volume U + volume (Q \ U) = volume Q := by
    have hsplit := measure_inter_add_sdiff Q hUm (μ := volume)
    rwa [Set.inter_eq_right.mpr hU_sub] at hsplit
  have hsum_le : ENNReal.ofReal Λ₀ * volume Q + ENNReal.ofReal (1 - Λ₀) * volume Q ≤
      ENNReal.ofReal Λ₀ * volume Q + volume (Q \ U) := by
    calc ENNReal.ofReal Λ₀ * volume Q + ENNReal.ofReal (1 - Λ₀) * volume Q
      _ = (ENNReal.ofReal Λ₀ + ENNReal.ofReal (1 - Λ₀)) * volume Q := by rw [add_mul]
      _ = ENNReal.ofReal (Λ₀ + (1 - Λ₀)) * volume Q := by
          rw [ENNReal.ofReal_add hsp.pos.le (sub_nonneg.mpr hsp.lt_one.le)]
      _ = volume Q := by rw [add_sub_cancel, ENNReal.ofReal_one, one_mul]
      _ = volume U + volume (Q \ U) := hadd.symm
      _ ≤ ENNReal.ofReal Λ₀ * volume Q + volume (Q \ U) := add_le_add hU_vol le_rfl
  rw [layerRem_eq_sdiff_properDyadicSubcubes h𝒟 hsp.subset hQ]
  exact (ENNReal.add_le_add_iff_left
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQt)).mp hsum_le

/-- Pointwise domination of `orliczSetNorm volume φ w Q` by `M_φ w` on `Q ∈ 𝒟`. -/
private lemma orliczSetNorm_le_const_mul_orliczMaximalFunction {d : ℕ}
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Q) :
    orliczSetNorm volume φ w Q ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (Real.sqrt d + 1) ^ d) * orliczMaximalFunction volume φ w y := by
  have hQ0 : 0 < volume Q := h𝒟.volume_pos hQ
  have hQtop : volume Q ≠ ∞ := h𝒟.volume_ne_top hQ
  have hQvol := h𝒟.volume_eq_dyadicScale hQ
  have hs_pos : 0 < Real.sqrt d + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg d) one_pos
  have h2k_pos : 0 < (2 : ℝ) ^ dyadicScale d Q := zpow_pos two_pos _
  let r : ℝ := (Real.sqrt d + 1) * (2 : ℝ) ^ dyadicScale d Q
  have hr_pos : 0 < r := mul_pos hs_pos h2k_pos
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hω_ofReal : ENNReal.ofReal ω = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let C₁ : ℝ := ω * (Real.sqrt d + 1) ^ d
  have hC₁_pos : 0 < C₁ := mul_pos hω_pos (pow_pos hs_pos d)
  have hball_vol : volume (Metric.ball y r) = ENNReal.ofReal C₁ * volume Q := by
    rw [Measure.addHaar_ball_of_pos volume y hr_pos, finrank_euclideanSpace_fin, ← hω_ofReal,
      hQvol, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le d), ← ENNReal.ofReal_mul hC₁_pos.le]
    congr 1; dsimp only [r, C₁]; rw [mul_pow]; ring
  have hsub := hφ.orliczSetNorm_subset_le w ((h𝒟.isEuclideanCube hQ).subset_ball_of_mem hQvol hy)
    hQ0 measure_ball_lt_top.ne
  rw [hball_vol, ENNReal.mul_div_cancel_right hQ0.ne' hQtop] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left
    (orliczSetNorm_ball_le_orliczMaximalFunction volume φ w y hr_pos) zero_le)

/-- Cube-to-fractional-maximal bound for the integral of `M_φ w` over `Q ∈ 𝒟` at any `x ∈ Q`. -/
private lemma rpow_volume_sub_one_mul_lintegral_orlicz_le {d : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ))
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    {φ : ℝ → ℝ} (_hφ : IsPaperYoungFunction φ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Q) :
    (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in Q, orliczMaximalFunction volume φ w y ∂volume ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (Real.sqrt d + 1) ^ d * (Real.sqrt d + 1) ^ (-α)) *
        MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) x := by
  have hd_pos : 0 < (d : ℝ) := hα0.trans_lt hαd
  have hQ0 : volume Q ≠ 0 := (h𝒟.volume_pos hQ).ne'
  have hQt : volume Q ≠ ∞ := h𝒟.volume_ne_top hQ
  have hQvol := h𝒟.volume_eq_dyadicScale hQ
  have hs_pos : 0 < Real.sqrt d + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg d) one_pos
  have h2k_pos : 0 < (2 : ℝ) ^ dyadicScale d Q := zpow_pos two_pos _
  let r : ℝ := (Real.sqrt d + 1) * (2 : ℝ) ^ dyadicScale d Q
  have hr_pos : 0 < r := mul_pos hs_pos h2k_pos
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hω_ofReal : ENNReal.ofReal ω = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let C₁ : ℝ := ω * (Real.sqrt d + 1) ^ d
  have hC₁_pos : 0 < C₁ := mul_pos hω_pos (pow_pos hs_pos d)
  have hball_vol : volume (Metric.ball x r) = ENNReal.ofReal C₁ * volume Q := by
    rw [Measure.addHaar_ball_of_pos volume x hr_pos, finrank_euclideanSpace_fin, ← hω_ofReal,
      hQvol, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le d), ← ENNReal.ofReal_mul hC₁_pos.le]
    congr 1; dsimp only [r, C₁]; rw [mul_pow]; ring
  have havg_le : (volume Q)⁻¹ * ∫⁻ y in Q, orliczMaximalFunction volume φ w y ∂volume ≤
      ENNReal.ofReal C₁ * ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume := by
    have hball_avg : ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume =
        (ENNReal.ofReal C₁ * volume Q)⁻¹ *
          ∫⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume := by
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul, hball_vol]
    rw [hball_avg,
      ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr hC₁_pos).ne') (.inl ENNReal.ofReal_ne_top),
      ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC₁_pos).ne'
        ENNReal.ofReal_ne_top, one_mul]
    exact mul_le_mul_of_nonneg_left
      (lintegral_mono_set ((h𝒟.isEuclideanCube hQ).subset_ball_of_mem hQvol hx)) zero_le
  have hrpow_Q : (volume Q) ^ (α / (d : ℝ)) =
      ENNReal.ofReal ((Real.sqrt d + 1) ^ (-α)) * ENNReal.ofReal (r ^ α) := by
    rw [hQvol, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg h2k_pos.le d) (div_nonneg hα0 hd_pos.le),
      ← Real.rpow_natCast ((2 : ℝ) ^ dyadicScale d Q) d, ← Real.rpow_mul h2k_pos.le,
      mul_div_cancel₀ α hd_pos.ne', ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _)]
    congr 1; dsimp only [r]
    rw [Real.mul_rpow hs_pos.le h2k_pos.le, ← mul_assoc, ← Real.rpow_add hs_pos,
      neg_add_cancel, Real.rpow_zero, one_mul]
  calc (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in Q, orliczMaximalFunction volume φ w y ∂volume
    _ = (volume Q) ^ (α / (d : ℝ)) *
          ((volume Q)⁻¹ * ∫⁻ y in Q, orliczMaximalFunction volume φ w y ∂volume) := by
        rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hQ0 hQt, ENNReal.rpow_neg_one, mul_assoc]
    _ ≤ (volume Q) ^ (α / (d : ℝ)) *
          (ENNReal.ofReal C₁ *
            ⨍⁻ y in Metric.ball x r, orliczMaximalFunction volume φ w y ∂volume) :=
        mul_le_mul_of_nonneg_left havg_le zero_le
    _ = ENNReal.ofReal (C₁ * (Real.sqrt d + 1) ^ (-α)) *
          (ENNReal.ofReal (r ^ α) *
            ⨍⁻ y in Metric.ball x r, ‖orliczMaximalFunction volume φ w y‖ₑ ∂volume) := by
        rw [hrpow_Q, ENNReal.ofReal_mul hC₁_pos.le]; simp only [eNorm_eq_self]; ring
    _ ≤ ENNReal.ofReal (C₁ * (Real.sqrt d + 1) ^ (-α)) *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) x :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction volume α _ x hr_pos) zero_le

/-- Layer-part estimate: for any measure `μ`, measurable `ε`, and `𝒯 ⊆ 𝒟`, summing
`μ (ε ∩ layerRem 𝒯 (v + l) Q')` over `v : ℕ`, `Q ∈ layerSet 𝒯 v`, `l < u`, and
`Q' ∈ {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q}` is bounded by `u * μ ε`. -/
private lemma tsum_layerPart_le {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {ε : Set (EuclideanSpace ℝ (Fin d))}
    (hε : MeasurableSet ε) (u : ℕ) :
    (∑' v : ℕ, ∑' Q : layerSet 𝒯 v, ∑ l ∈ Finset.range u,
        ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1}, μ (ε ∩ layerRem 𝒯 (v + l) Q'.1)) ≤
      (u : ℝ≥0∞) * μ ε := by
  have hstep_l : ∀ l : ℕ, (∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
      ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1}, μ (ε ∩ layerRem 𝒯 (v + l) Q'.1)) ≤ μ ε := by
    intro l
    have hstep_v : ∀ v : ℕ, (∑' Q : layerSet 𝒯 v,
        ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1}, μ (ε ∩ layerRem 𝒯 (v + l) Q'.1)) ≤
        ∑' Q' : layerSet 𝒯 (v + l), μ (ε ∩ layerRem 𝒯 (v + l) Q'.1) := fun v ↦ by
      let f_sig : (Q : layerSet 𝒯 v) × {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1} → ℝ≥0∞ :=
        fun p ↦ μ (ε ∩ layerRem 𝒯 (v + l) p.2.1)
      rw [← tsum_sigma' f_sig]
      let emb : ((Q : layerSet 𝒯 v) × {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1}) →
          layerSet 𝒯 (v + l) := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      have hemb : Function.Injective emb := by
        rintro ⟨⟨Q₁, hQ₁⟩, ⟨Q'₁, hQ'₁, hsub₁⟩⟩ ⟨⟨Q₂, hQ₂⟩, ⟨Q'₂, _, hsub₂⟩⟩ heq
        have hQ'_eq : Q'₁ = Q'₂ := congrArg Subtype.val heq; subst hQ'_eq
        have hQ_eq : Q₁ = Q₂ := by
          by_contra hne
          obtain ⟨x, hx⟩ := h𝒟.nonempty (h𝒯 (layerSet_subset 𝒯 (v + l) hQ'₁))
          exact Set.disjoint_left.mp (pairwiseDisjoint_layerSet h𝒟 h𝒯 v hQ₁ hQ₂ hne)
            (hsub₁ hx) (hsub₂ hx)
        subst hQ_eq; rfl
      exact tsum_comp_le_tsum_of_injective hemb
        (fun Q' : layerSet 𝒯 (v + l) ↦ μ (ε ∩ layerRem 𝒯 (v + l) Q'.1))
    have hcnt_layer : ∀ m : ℕ, Countable (layerSet 𝒯 m) := fun m ↦
      (h𝒟.countable.mono ((layerSet_subset 𝒯 m).trans h𝒯)).to_subtype
    have : Countable ((v : ℕ) × layerSet 𝒯 (v + l)) := by infer_instance
    have hdisj_sig : Pairwise (Disjoint on fun p : (v : ℕ) × layerSet 𝒯 (v + l) ↦
        ε ∩ layerRem 𝒯 (p.1 + l) p.2.1) := by
      rintro ⟨v₁, Q₁, hQ₁⟩ ⟨v₂, Q₂, hQ₂⟩ hne
      refine (disjoint_layerRem h𝒟 h𝒯 hQ₁ hQ₂ ?_).inter_left' ε |>.inter_right' ε
      intro heq; apply hne; injection heq with hv hQ
      have hv_eq : v₁ = v₂ := by omega
      subst hv_eq hQ; rfl
    have hmeas_sig : ∀ p : (v : ℕ) × layerSet 𝒯 (v + l),
        MeasurableSet (ε ∩ layerRem 𝒯 (p.1 + l) p.2.1) := fun p ↦
      hε.inter (measurableSet_layerRem h𝒟 h𝒯 (p.1 + l)
        (h𝒯 (layerSet_subset 𝒯 (p.1 + l) p.2.2)))
    let f_vl : (v : ℕ) × layerSet 𝒯 (v + l) → ℝ≥0∞ :=
      fun p ↦ μ (ε ∩ layerRem 𝒯 (p.1 + l) p.2.1)
    exact (tsum_le_tsum hstep_v).trans (((tsum_sigma' f_vl).symm.trans
      (measure_iUnion hdisj_sig hmeas_sig).symm).trans_le
      (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)))
  calc ∑' v : ℕ, ∑' Q : layerSet 𝒯 v, ∑ l ∈ Finset.range u,
        ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1}, μ (ε ∩ layerRem 𝒯 (v + l) Q'.1)
    _ = ∑ l ∈ Finset.range u, ∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
          ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1}, μ (ε ∩ layerRem 𝒯 (v + l) Q'.1) :=
        (tsum_congr fun _ ↦ tsum_finset_sum_comm (Finset.range u) _).trans
          (tsum_finset_sum_comm (Finset.range u) _)
    _ ≤ ∑ _l ∈ Finset.range u, μ ε := Finset.sum_le_sum fun l _ ↦ hstep_l l
    _ = (u : ℝ≥0∞) * μ ε := by simp

/-- **Step-parameterized critical slice estimate on scale-truncated families**: for
`𝒯 = scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K` (`𝒮' ⊆ 𝒮`), `1 ≤ ν`,
`1 ≤ m` with `Λ₀ ^ m ≤ 1 / 2`, and `1 < Λ₁`, the `w`-weighted integral of `𝒜^𝒯_{α, ν} f` over any
measurable `ε` splits into `(m * 2 ^ (k + 1) / Λ₁ ^ (k + 1)) * w(ε)` plus an Orlicz–fractional term
with factor `1 / ψ⁻¹(2 ^ (2 ^ (k + 1)))`, with no regularity or contractive hypothesis. -/
theorem lintegral_fractionalSparseOp_scaleTruncatedSparse_step_le {d K k m : ℕ} {α ν Λ₀ Λ₁ : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒮 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (h𝒮' : 𝒮' ⊆ 𝒮)
    {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    (hΛ₁ : 1 < Λ₁) (hΛ₀m : Λ₀ ^ m ≤ 1 / 2)
    (hν : 1 ≤ ν) (f : EuclideanSpace ℝ (Fin d) → F)
    {ε : Set (EuclideanSpace ℝ (Fin d))} (hε : MeasurableSet ε) :
    ∫⁻ x in ε,
        fractionalSparseOp d (scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K) α ν f x *
          ‖w x‖ₑ ∂volume ≤
      ENNReal.ofReal (((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1)) *
          (volume.withDensity (fun x ↦ ‖w x‖ₑ)) ε +
        criticalLemmaConst d α Λ₀ Λ₁ *
          ENNReal.ofReal
            (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) y ∂volume := by
  let 𝒯 := scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K
  let w_μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun x ↦ ‖w x‖ₑ)
  let u : ℕ := m * 2 ^ (k + 1)
  let M : ℝ := (2 : ℝ) ^ (2 ^ (k + 1))
  let ψ_term : ℝ≥0∞ := ENNReal.ofReal (1 / youngInv (complementaryYoung φ) M)
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ‖f y‖ₑ * MeasureTheory.fractionalMaximalFunction volume α
      (orliczMaximalFunction volume φ w) y
  have hΛ₁_pos : 0 < Λ₁ := zero_lt_one.trans hΛ₁
  have h𝒯_slice : 𝒯 ⊆ sparseSlice d 𝒮' α f Λ₁ (k + 1) := scaleTruncatedSparse_subset d _ K
  have h𝒯_𝒮 : 𝒯 ⊆ 𝒮 := h𝒯_slice.trans ((sparseSlice_subset d 𝒮' α f Λ₁ (k + 1)).trans h𝒮')
  have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯_𝒮.trans hsp.subset
  have h𝒯_trunc : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K := fun Q hQ ↦
    mem_scaleTruncatedSparse.mpr ⟨h𝒯_𝒟 hQ, (mem_scaleTruncatedSparse.mp hQ).2⟩
  have hsp_𝒯 : IsSparseCollectionWith d 𝒟 𝒯 Λ₀ := hsp.mono h𝒯_𝒮
  have : Countable 𝒯 := (h𝒟.countable.mono h𝒯_𝒟).to_subtype
  have hlhs_le : ∫⁻ x in ε, fractionalSparseOp d 𝒯 α ν f x * ‖w x‖ₑ ∂volume ≤
      ∑' v : ℕ, ∑' Q : layerSet 𝒯 v, fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ Q.1) := by
    have hpt : ∀ x, fractionalSparseOp d 𝒯 α ν f x * ‖w x‖ₑ ≤
        ∑' Q : 𝒯, fractionalCubeAvg d α f Q.1 * Q.1.indicator (fun z ↦ ‖w z‖ₑ) x := fun x ↦ by
      refine (mul_le_mul_of_nonneg_right
        (fractionalSparseOp_le_tsum 𝒯 α hν f x) zero_le).trans_eq ?_
      rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun Q ↦ ?_
      by_cases hx : x ∈ Q.1 <;> simp [hx]
    have htsum_int : ∫⁻ x in ε,
        (∑' Q : 𝒯, fractionalCubeAvg d α f Q.1 * Q.1.indicator (fun z ↦ ‖w z‖ₑ) x) ∂volume =
        ∑' Q : 𝒯, fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ Q.1) := by
      rw [lintegral_tsum fun Q ↦ (hw.eNorm.indicator
        (h𝒟.measurableSet (h𝒯_𝒟 Q.2))).restrict.const_mul _]
      refine tsum_congr fun Q ↦ ?_
      have hQm : MeasurableSet Q.1 := h𝒟.measurableSet (h𝒯_𝒟 Q.2)
      rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (mem_sparseSlice.mp (h𝒯_slice Q.2)).2.2),
        setLIntegral_indicator hQm, Set.inter_comm Q.1 ε, ← withDensity_apply _ (hε.inter hQm)]
    have hlayer_eq : (∑' Q : 𝒯, fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ Q.1)) =
        ∑' Q : (⋃ v : ℕ, layerSet 𝒯 v), fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ Q.1) := by
      rw [iUnion_layerSet_eq h𝒟 h𝒯_trunc]
    exact (lintegral_mono hpt).trans ((htsum_int.trans hlayer_eq).trans_le
      (tsum_iUnion_le_tsum (fun Q ↦ fractionalCubeAvg d α f Q * w_μ (ε ∩ Q)) (layerSet 𝒯)))
  have hQ_split : ∀ (v : ℕ) (Q : layerSet 𝒯 v),
      fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ Q.1) ≤
        fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerBottom d 𝒯 v u Q.1) +
          ∑ l ∈ Finset.range u, ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1},
            fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerRem 𝒯 (v + l) Q'.1) := fun v Q ↦ by
    have hcov : ε ∩ Q.1 ⊆ (ε ∩ layerBottom d 𝒯 v u Q.1) ∪
        ⋃ l ∈ Finset.range u, ⋃ Q' ∈ {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1},
          ε ∩ layerRem 𝒯 (v + l) Q' := fun x ⟨hxε, hxQ⟩ ↦ by
      rcases subset_layerBottom_union_biUnion_layerRem u Q.2 hxQ with hbot | hrem
      · exact Set.mem_union_left _ ⟨hxε, hbot⟩
      · obtain ⟨l, hlu, hx_l⟩ := Set.mem_iUnion₂.mp hrem
        obtain ⟨Q', hQ', hxQ'⟩ := Set.mem_iUnion₂.mp hx_l
        exact Set.mem_union_right _ (Set.mem_biUnion (Finset.mem_range.mpr hlu)
          (Set.mem_iUnion₂.mpr ⟨Q', hQ', hxε, hxQ'⟩))
    have hmeas_le : w_μ (ε ∩ Q.1) ≤ w_μ (ε ∩ layerBottom d 𝒯 v u Q.1) +
        ∑ l ∈ Finset.range u, ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1},
          w_μ (ε ∩ layerRem 𝒯 (v + l) Q'.1) := by
      refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
      refine (measure_biUnion_finset_le (Finset.range u) _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have hsub_l : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1} ⊆ 𝒟 :=
        fun Q' hQ' ↦ h𝒯_𝒟 (layerSet_subset 𝒯 (v + l) hQ'.1)
      exact measure_biUnion_le w_μ (h𝒟.countable.mono hsub_l) _
    refine (mul_le_mul_of_nonneg_left hmeas_le zero_le).trans_eq ?_
    rw [mul_add, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ ENNReal.tsum_mul_left.symm
  have hlayer_bound :
      (∑' v : ℕ, ∑' Q : layerSet 𝒯 v, ∑ l ∈ Finset.range u,
        ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1},
          fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerRem 𝒯 (v + l) Q'.1)) ≤
        ENNReal.ofReal (((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1)) * w_μ ε := by
    let Λ_pow : ℝ≥0∞ := ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ)))
    have hcoeff : Λ_pow * (u : ℝ≥0∞) =
        ENNReal.ofReal (((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1)) := by
      have hu_eq : (u : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) * (2 ^ (k + 1) : ℝ)) := by
        dsimp only [u]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_mul (Nat.cast_nonneg m),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      rw [hu_eq, ← ENNReal.ofReal_mul (zpow_nonneg hΛ₁_pos.le _)]
      congr 1; rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
    calc ∑' v : ℕ, ∑' Q : layerSet 𝒯 v, ∑ l ∈ Finset.range u,
          ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1},
            fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerRem 𝒯 (v + l) Q'.1)
      _ ≤ ∑' v : ℕ, ∑' Q : layerSet 𝒯 v, ∑ l ∈ Finset.range u,
            ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1},
              Λ_pow * w_μ (ε ∩ layerRem 𝒯 (v + l) Q'.1) :=
          tsum_le_tsum fun v ↦ tsum_le_tsum fun Q ↦
            Finset.sum_le_sum fun _ _ ↦ tsum_le_tsum fun _ ↦
              mul_le_mul_of_nonneg_right
                (mem_sparseSlice.mp (h𝒯_slice (layerSet_subset 𝒯 v Q.2))).2.2 zero_le
      _ = Λ_pow * ∑' v : ℕ, ∑' Q : layerSet 𝒯 v, ∑ l ∈ Finset.range u,
            ∑' Q' : {Q' ∈ layerSet 𝒯 (v + l) | Q' ⊆ Q.1},
              w_μ (ε ∩ layerRem 𝒯 (v + l) Q'.1) := by
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun _ ↦ ?_
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.tsum_mul_left
      _ ≤ Λ_pow * ((u : ℝ≥0∞) * w_μ ε) :=
          mul_le_mul_of_nonneg_left (tsum_layerPart_le h𝒟 h𝒯_𝒟 w_μ hε u) zero_le
      _ = ENNReal.ofReal (((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1)) * w_μ ε := by
          rw [← mul_assoc, hcoeff]
  have hbottom_bound :
      (∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
        fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerBottom d 𝒯 v u Q.1)) ≤
        criticalLemmaConst d α Λ₀ Λ₁ * ψ_term * ∫⁻ y, G y ∂volume := by
    let C₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      (Real.sqrt d + 1) ^ d
    have hC₁_nn : 0 ≤ C₁ := mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by positivity) d)
    have h1Λ₀_pos : 0 < 1 - Λ₀ := sub_pos.mpr hsp.lt_one
    let Λ_pow : ℝ≥0∞ := ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ)))
    have hterm : ∀ (v : ℕ) (Q : layerSet 𝒯 v),
        fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerBottom d 𝒯 v u Q.1) ≤
          (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
            ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume := fun v Q ↦ by
      have hQ_𝒟 : Q.1 ∈ 𝒟 := h𝒯_𝒟 (layerSet_subset 𝒯 v Q.2)
      have hQ0 : 0 < volume Q.1 := h𝒟.volume_pos hQ_𝒟
      have hQt : volume Q.1 ≠ ∞ := h𝒟.volume_ne_top hQ_𝒟
      let E' := ε ∩ layerBottom d 𝒯 v u Q.1
      have hE'm : MeasurableSet E' := hε.inter (measurableSet_layerBottom h𝒟 h𝒯_𝒟 v u Q.1)
      have hE'Q : E' ⊆ Q.1 := Set.inter_subset_right.trans (layerBottom_subset d 𝒯 v u Q.1)
      have hME' : ENNReal.ofReal M * volume E' ≤ volume Q.1 := by
        have hΛ₀_pow : Λ₀ ^ u ≤ (1 / 2 : ℝ) ^ (2 ^ (k + 1)) := by
          dsimp only [u]
          rw [pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg hsp.pos.le m) hΛ₀m _
        have hvol_bot : volume E' ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 ^ (k + 1))) * volume Q.1 :=
          (measure_mono Set.inter_subset_right).trans ((volume_layerBottom_le h𝒟 hsp_𝒯 u Q.2).trans
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hΛ₀_pow) zero_le))
        calc ENNReal.ofReal M * volume E'
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 ^ (k + 1))) *
                (ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 ^ (k + 1))) * volume Q.1) :=
              mul_le_mul_of_nonneg_left hvol_bot zero_le
          _ = ENNReal.ofReal (((2 : ℝ) * (1 / 2)) ^ (2 ^ (k + 1))) * volume Q.1 := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two _), ← mul_pow]
          _ = volume Q.1 := by norm_num
      have hloc := hφ.setLIntegral_div_le_youngInv_mul_orliczSetNorm hE'm hE'Q hQ0 hQt
        hw.restrict (pow_pos two_pos _) hME'
      have hwE' : w_μ E' ≤
          ENNReal.ofReal 2 * ψ_term * (volume Q.1 * orliczSetNorm volume φ w Q.1) := by
        rw [withDensity_apply _ hE'm]
        have hmulQ := mul_le_mul_of_nonneg_right hloc zero_le (a := volume Q.1)
        rw [ENNReal.div_mul_cancel hQ0.ne' hQt] at hmulQ
        have h2ψ : ENNReal.ofReal (2 / youngInv (complementaryYoung φ) M) =
            ENNReal.ofReal 2 * ψ_term := by
          dsimp only [ψ_term]
          rw [div_eq_mul_inv, ENNReal.ofReal_mul zero_le_two, one_div]
        rw [h2ψ] at hmulQ
        exact hmulQ.trans_eq (by ring)
      have hrem_meas : MeasurableSet (layerRem 𝒯 v Q.1) :=
        measurableSet_layerRem h𝒟 h𝒯_𝒟 v hQ_𝒟
      have hrem_int : volume (layerRem 𝒯 v Q.1) * orliczSetNorm volume φ w Q.1 ≤
          ENNReal.ofReal C₁ *
            ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume := by
        rw [mul_comm (volume (layerRem 𝒯 v Q.1)),
          ← setLIntegral_const (layerRem 𝒯 v Q.1) (orliczSetNorm volume φ w Q.1),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' hrem_meas fun y hy ↦
          orliczSetNorm_le_const_mul_orliczMaximalFunction h𝒟 hφ w hQ_𝒟
            (layerRem_subset 𝒯 v Q.1 hy)
      have hQ_int : volume Q.1 * orliczSetNorm volume φ w Q.1 ≤
          ENNReal.ofReal (C₁ / (1 - Λ₀)) *
            ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume := by
        have hvol_rem := mul_volume_le_volume_layerRem h𝒟 hsp_𝒯 Q.2
        calc volume Q.1 * orliczSetNorm volume φ w Q.1
          _ = ENNReal.ofReal (1 - Λ₀)⁻¹ *
                ((ENNReal.ofReal (1 - Λ₀) * volume Q.1) * orliczSetNorm volume φ w Q.1) := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1Λ₀_pos.le),
                inv_mul_cancel₀ h1Λ₀_pos.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal (1 - Λ₀)⁻¹ *
                (volume (layerRem 𝒯 v Q.1) * orliczSetNorm volume φ w Q.1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol_rem zero_le) zero_le
          _ ≤ ENNReal.ofReal (1 - Λ₀)⁻¹ * (ENNReal.ofReal C₁ *
                ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume) :=
              mul_le_mul_of_nonneg_left hrem_int zero_le
          _ = ENNReal.ofReal (C₁ / (1 - Λ₀)) *
                ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1Λ₀_pos.le),
                div_eq_mul_inv, mul_comm C₁]
      have havg_le : fractionalCubeAvg d α f Q.1 ≤ Λ_pow :=
        (mem_sparseSlice.mp (h𝒯_slice (layerSet_subset 𝒯 v Q.2))).2.2
      have hconst_prod : ENNReal.ofReal 2 * ψ_term * ENNReal.ofReal (C₁ / (1 - Λ₀)) =
          ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀)) := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul zero_le_two,
          show 2 * (C₁ / (1 - Λ₀)) = 2 * C₁ / (1 - Λ₀) by ring, mul_comm (ENNReal.ofReal _)]
      calc fractionalCubeAvg d α f Q.1 * w_μ E'
        _ ≤ Λ_pow * (ENNReal.ofReal 2 * ψ_term * (volume Q.1 * orliczSetNorm volume φ w Q.1)) :=
            mul_le_mul havg_le hwE' zero_le zero_le
        _ ≤ Λ_pow * (ENNReal.ofReal 2 * ψ_term * (ENNReal.ofReal (C₁ / (1 - Λ₀)) *
              ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_int zero_le) zero_le
        _ = Λ_pow * (ENNReal.ofReal 2 * ψ_term * ENNReal.ofReal (C₁ / (1 - Λ₀))) *
              ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume := by ring
        _ = (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
              ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume := by
            rw [hconst_prod]; ring
    have hcnt_layer : ∀ n : ℕ, Countable (layerSet 𝒯 n) := fun n ↦
      (h𝒟.countable.mono ((layerSet_subset 𝒯 n).trans h𝒯_𝒟)).to_subtype
    have : Countable ((v : ℕ) × layerSet 𝒯 v) := by infer_instance
    have : Countable (maximalCubes 𝒯) :=
      (h𝒟.countable.mono ((maximalCubes_subset 𝒯).trans h𝒯_𝒟)).to_subtype
    let f_rem : (v : ℕ) × layerSet 𝒯 v → ℝ≥0∞ :=
      fun p ↦ ∫⁻ y in layerRem 𝒯 p.1 p.2.1, orliczMaximalFunction volume φ w y ∂volume
    have hB_scale : ∀ R ∈ 𝒯, dyadicScale d R ≤ (K : ℤ) := fun R hR ↦
      (mem_scaleTruncatedSparse.mp hR).2.2
    let parentMax (p : (v : ℕ) × layerSet 𝒯 v) : maximalCubes 𝒯 :=
      ⟨Classical.choose (exists_mem_maximalCubes_of_scale_le h𝒟 h𝒯_𝒟 hB_scale
          (layerSet_subset 𝒯 p.1 p.2.2)),
        (Classical.choose_spec (exists_mem_maximalCubes_of_scale_le h𝒟 h𝒯_𝒟 hB_scale
          (layerSet_subset 𝒯 p.1 p.2.2))).1⟩
    have hparent_sub : ∀ p : (v : ℕ) × layerSet 𝒯 v, p.2.1 ⊆ (parentMax p).1 := fun p ↦
      (Classical.choose_spec (exists_mem_maximalCubes_of_scale_le h𝒟 h𝒯_𝒟 hB_scale
        (layerSet_subset 𝒯 p.1 p.2.2))).2
    have hsum_sig : (∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
        (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
          ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume) =
        (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
          ∑' Q₀ : maximalCubes 𝒯, ∑' p : (v : ℕ) × layerSet 𝒯 v,
            if parentMax p = Q₀ then f_rem p else 0 := by
      have hsig : (∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
          (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
            ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume) =
          ∑' p : (v : ℕ) × layerSet 𝒯 v,
            (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) * f_rem p :=
        (tsum_sigma' (fun p : (v : ℕ) × layerSet 𝒯 v ↦
          (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) * f_rem p)).symm
      rw [hsig, ENNReal.tsum_mul_left]
      congr 1
      rw [tsum_comm]
      exact tsum_congr fun p ↦ (by
        simp [eq_comm])
    have hQ₀_int : ∀ Q₀ : maximalCubes 𝒯,
        (∑' p : (v : ℕ) × layerSet 𝒯 v, if parentMax p = Q₀ then f_rem p else 0) ≤
          ∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume := fun Q₀ ↦ by
      let S_p : (v : ℕ) × layerSet 𝒯 v → Set (EuclideanSpace ℝ (Fin d)) :=
        fun p ↦ if parentMax p = Q₀ then layerRem 𝒯 p.1 p.2.1 else ∅
      have hS_meas : ∀ p, MeasurableSet (S_p p) := fun p ↦ by
        dsimp only [S_p]; split_ifs
        · exact measurableSet_layerRem h𝒟 h𝒯_𝒟 p.1 (h𝒯_𝒟 (layerSet_subset 𝒯 p.1 p.2.2))
        · exact MeasurableSet.empty
      have hS_disj : Pairwise (Disjoint on S_p) := fun p₁ p₂ hne ↦ by
        dsimp only [Function.onFun, S_p]; split_ifs with h1 h2
        · exact pairwiseDisjoint_layerRem_sigma h𝒟 h𝒯_𝒟 hne
        · exact disjoint_bot_right
        · exact disjoint_bot_left
        · exact disjoint_bot_left
      have hS_sub : (⋃ p, S_p p) ⊆ Q₀.1 := Set.iUnion_subset fun p ↦ by
        dsimp only [S_p]; split_ifs with hp
        · exact (layerRem_subset 𝒯 p.1 p.2.1).trans ((hparent_sub p).trans (by rw [hp]))
        · exact Set.empty_subset _
      have hite_eq : ∀ p, (if parentMax p = Q₀ then f_rem p else 0) =
          ∫⁻ y in S_p p, orliczMaximalFunction volume φ w y ∂volume := fun p ↦ by
        dsimp only [S_p, f_rem]; split_ifs <;> simp
      simp_rw [hite_eq]
      rw [← lintegral_iUnion hS_meas hS_disj]
      exact lintegral_mono_set hS_sub
    have hQ₀_pull : ∀ Q₀ : maximalCubes 𝒯,
        (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
          ∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume ≤
          criticalLemmaConst d α Λ₀ Λ₁ * ψ_term * ∫⁻ y in Q₀.1, G y ∂volume := fun Q₀ ↦ by
      have hQ₀_slice : Q₀.1 ∈ sparseSlice d 𝒮' α f Λ₁ (k + 1) :=
        h𝒯_slice (maximalCubes_subset 𝒯 Q₀.2)
      have hQ₀_𝒟 : Q₀.1 ∈ 𝒟 := h𝒯_𝒟 (maximalCubes_subset 𝒯 Q₀.2)
      have hΛ_pull : Λ_pow ≤ ENNReal.ofReal Λ₁ * fractionalCubeAvg d α f Q₀.1 := by
        have hexp : Λ₁ ^ (-((k + 1 : ℕ) : ℤ)) = Λ₁ * Λ₁ ^ (-((k + 1 : ℕ) : ℤ) - 1) := by
          rw [← zpow_one_add₀ hΛ₁_pos.ne']; exact congrArg (Λ₁ ^ ·) (by omega)
        dsimp only [Λ_pow]
        rw [hexp, ENNReal.ofReal_mul hΛ₁_pos.le]
        exact mul_le_mul_of_nonneg_left (mem_sparseSlice.mp hQ₀_slice).2.1.le zero_le
      have hpt_G : (volume Q₀.1) ^ (α / (d : ℝ) - 1) *
            (∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume) *
            ∫⁻ x in Q₀.1, ‖f x‖ₑ ∂volume ≤
          ENNReal.ofReal (C₁ * (Real.sqrt d + 1) ^ (-α)) * ∫⁻ x in Q₀.1, G x ∂volume := by
        rw [mul_comm _ (∫⁻ x in Q₀.1, ‖f x‖ₑ ∂volume)]
        refine (lintegral_mul_const_le _ _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' (h𝒟.measurableSet hQ₀_𝒟) fun x hx ↦
          (mul_le_mul_of_nonneg_left
            (rpow_volume_sub_one_mul_lintegral_orlicz_le hα0 hαd h𝒟 hφ w hQ₀_𝒟 hx)
            zero_le).trans_eq (by dsimp [G]; ring)
      have hconst_eq : ENNReal.ofReal Λ₁ * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀)) *
            ENNReal.ofReal (C₁ * (Real.sqrt d + 1) ^ (-α)) =
          criticalLemmaConst d α Λ₀ Λ₁ * ψ_term := by
        rw [mul_right_comm _ ψ_term, mul_right_comm _ ψ_term, ← ENNReal.ofReal_mul hΛ₁_pos.le,
          ← ENNReal.ofReal_mul (by positivity), criticalLemmaConst_def, cubeOrliczDomConst_def]
        congr 2; dsimp only [C₁]; ring
      calc (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
            ∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume
        _ ≤ ((ENNReal.ofReal Λ₁ * fractionalCubeAvg d α f Q₀.1) * ψ_term *
              ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
              ∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ_pull zero_le) zero_le)
              zero_le
        _ = (ENNReal.ofReal Λ₁ * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
              ((volume Q₀.1) ^ (α / (d : ℝ) - 1) *
                (∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume) *
                ∫⁻ x in Q₀.1, ‖f x‖ₑ ∂volume) := by
            rw [fractionalCubeAvg_def]; ring
        _ ≤ (ENNReal.ofReal Λ₁ * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
              (ENNReal.ofReal (C₁ * (Real.sqrt d + 1) ^ (-α)) * ∫⁻ x in Q₀.1, G x ∂volume) :=
            mul_le_mul_of_nonneg_left hpt_G zero_le
        _ = criticalLemmaConst d α Λ₀ Λ₁ * ψ_term * ∫⁻ x in Q₀.1, G x ∂volume := by
            rw [← mul_assoc, hconst_eq]
    have hdisj_max : Pairwise (Disjoint on fun Q₀ : maximalCubes 𝒯 ↦ Q₀.1) := fun Q₁ Q₂ hne ↦
      pairwiseDisjoint_maximalCubes h𝒟 h𝒯_𝒟 Q₁.2 Q₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hmeas_max : ∀ Q₀ : maximalCubes 𝒯, MeasurableSet Q₀.1 := fun Q₀ ↦
      h𝒟.measurableSet (h𝒯_𝒟 (maximalCubes_subset 𝒯 Q₀.2))
    have hmax_int : (∑' Q₀ : maximalCubes 𝒯, ∫⁻ x in Q₀.1, G x ∂volume) ≤
        ∫⁻ x, G x ∂volume :=
      (lintegral_iUnion hmeas_max hdisj_max G).symm.trans_le
        ((lintegral_mono_set (Set.subset_univ _)).trans_eq (setLIntegral_univ G))
    calc ∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
          fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerBottom d 𝒯 v u Q.1)
      _ ≤ ∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
            (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
              ∫⁻ y in layerRem 𝒯 v Q.1, orliczMaximalFunction volume φ w y ∂volume :=
          tsum_le_tsum fun v ↦ tsum_le_tsum fun Q ↦ hterm v Q
      _ = (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
            ∑' Q₀ : maximalCubes 𝒯, ∑' p : (v : ℕ) × layerSet 𝒯 v,
              if parentMax p = Q₀ then f_rem p else 0 := hsum_sig
      _ ≤ (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
            ∑' Q₀ : maximalCubes 𝒯, ∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume :=
          mul_le_mul_of_nonneg_left (tsum_le_tsum hQ₀_int) zero_le
      _ = ∑' Q₀ : maximalCubes 𝒯, (Λ_pow * ψ_term * ENNReal.ofReal (2 * C₁ / (1 - Λ₀))) *
            ∫⁻ y in Q₀.1, orliczMaximalFunction volume φ w y ∂volume := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' Q₀ : maximalCubes 𝒯,
            criticalLemmaConst d α Λ₀ Λ₁ * ψ_term * ∫⁻ x in Q₀.1, G x ∂volume :=
          tsum_le_tsum hQ₀_pull
      _ = criticalLemmaConst d α Λ₀ Λ₁ * ψ_term * ∑' Q₀ : maximalCubes 𝒯,
            ∫⁻ x in Q₀.1, G x ∂volume := ENNReal.tsum_mul_left
      _ ≤ criticalLemmaConst d α Λ₀ Λ₁ * ψ_term * ∫⁻ y, G y ∂volume :=
          mul_le_mul_of_nonneg_left hmax_int zero_le
  refine hlhs_le.trans ((tsum_le_tsum fun v ↦ tsum_le_tsum fun Q ↦ hQ_split v Q).trans ?_)
  simp_rw [tsum_add]
  exact (add_le_add hbottom_bound hlayer_bound).trans_eq (add_comm _ _)

/-- **Critical slice estimate on scale-truncated families (`Λ₀ ≤ 1 / 2`)**: specializes
`lintegral_fractionalSparseOp_scaleTruncatedSparse_step_le` to `m = 1` when `Λ₀ ≤ 1 / 2`. -/
theorem lintegral_fractionalSparseOp_scaleTruncatedSparse_le {d K k : ℕ} {α ν Λ₀ Λ₁ : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒮 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (h𝒮' : 𝒮' ⊆ 𝒮)
    {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    (hΛ₁ : 1 < Λ₁) (hΛ₀ : Λ₀ ≤ 1 / 2)
    (hν : 1 ≤ ν) (f : EuclideanSpace ℝ (Fin d) → F)
    {ε : Set (EuclideanSpace ℝ (Fin d))} (hε : MeasurableSet ε) :
    ∫⁻ x in ε,
        fractionalSparseOp d (scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K) α ν f x *
          ‖w x‖ₑ ∂volume ≤
      ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / Λ₁ ^ (k + 1)) *
          (volume.withDensity (fun x ↦ ‖w x‖ₑ)) ε +
        criticalLemmaConst d α Λ₀ Λ₁ *
          ENNReal.ofReal
            (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) y ∂volume := by
  simpa using lintegral_fractionalSparseOp_scaleTruncatedSparse_step_le (m := 1) hα0 hαd h𝒟 hsp h𝒮'
    hφ hw hΛ₁ (by simpa using hΛ₀) hν f hε

/-- **Step-parameterized critical slice estimate (`K → ∞` limit)**: monotone convergence along
`scaleTruncatedSparse` removes the truncation `K`, yielding the full level-slice estimate on
`sparseSlice d 𝒮' α f Λ₁ (k + 1)` (`𝒮' ⊆ 𝒮`) for any `m` with `Λ₀ ^ m ≤ 1 / 2`. -/
theorem lintegral_fractionalSparseOp_sparseSlice_step_le {d k m : ℕ} {α ν Λ₀ Λ₁ : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒮 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (h𝒮' : 𝒮' ⊆ 𝒮)
    {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    (hΛ₁ : 1 < Λ₁) (hΛ₀m : Λ₀ ^ m ≤ 1 / 2)
    (hν : 1 ≤ ν) (f : EuclideanSpace ℝ (Fin d) → F)
    {ε : Set (EuclideanSpace ℝ (Fin d))} (hε : MeasurableSet ε) :
    ∫⁻ x in ε,
        fractionalSparseOp d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) α ν f x * ‖w x‖ₑ ∂volume ≤
      ENNReal.ofReal (((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1)) *
          (volume.withDensity (fun x ↦ ‖w x‖ₑ)) ε +
        criticalLemmaConst d α Λ₀ Λ₁ *
          ENNReal.ofReal
            (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) y ∂volume := by
  let S := sparseSlice d 𝒮' α f Λ₁ (k + 1)
  have hS_𝒟 : S ⊆ 𝒟 := ((sparseSlice_subset d 𝒮' α f Λ₁ (k + 1)).trans h𝒮').trans hsp.subset
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν
  have heq : (fun x ↦ fractionalSparseOp d S α ν f x * ‖w x‖ₑ) =
      fun x ↦ ⨆ K : ℕ, fractionalSparseOp d (scaleTruncatedSparse d S K) α ν f x * ‖w x‖ₑ := by
    ext x; rw [fractionalSparseOp_eq_iSup_scaleTruncatedSparse S α hν_pos f x, ENNReal.iSup_mul]
  have haemeas : ∀ K : ℕ, AEMeasurable
      (fun x ↦ fractionalSparseOp d (scaleTruncatedSparse d S K) α ν f x * ‖w x‖ₑ)
      (volume.restrict ε) := fun K ↦
    ((measurable_fractionalSparseOp h𝒟 ((scaleTruncatedSparse_subset d S K).trans hS_𝒟)
      α ν f).aemeasurable.mul hw.eNorm).restrict
  have hmono : ∀ x, Monotone fun K : ℕ ↦
      fractionalSparseOp d (scaleTruncatedSparse d S K) α ν f x * ‖w x‖ₑ :=
    fun x _ _ hle ↦ mul_le_mul_of_nonneg_right
      (fractionalSparseOp_mono_set (monotone_scaleTruncatedSparse d S hle) hν_pos.le f x) zero_le
  rw [heq, lintegral_iSup' haemeas (ae_of_all _ hmono)]
  exact iSup_le fun K ↦ lintegral_fractionalSparseOp_scaleTruncatedSparse_step_le hα0 hαd h𝒟 hsp
    h𝒮' hφ hw hΛ₁ hΛ₀m hν f hε

/-- **Critical slice estimate (`K → ∞` limit, `Λ₀ ≤ 1 / 2`)**: monotone convergence along
`scaleTruncatedSparse` removes the truncation `K`, yielding the full level-slice estimate on
`sparseSlice d 𝒮' α f Λ₁ (k + 1)` (`𝒮' ⊆ 𝒮`). -/
theorem lintegral_fractionalSparseOp_sparseSlice_le {d k : ℕ} {α ν Λ₀ Λ₁ : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒮 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (h𝒮' : 𝒮' ⊆ 𝒮)
    {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    (hΛ₁ : 1 < Λ₁) (hΛ₀ : Λ₀ ≤ 1 / 2)
    (hν : 1 ≤ ν) (f : EuclideanSpace ℝ (Fin d) → F)
    {ε : Set (EuclideanSpace ℝ (Fin d))} (hε : MeasurableSet ε) :
    ∫⁻ x in ε,
        fractionalSparseOp d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) α ν f x * ‖w x‖ₑ ∂volume ≤
      ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / Λ₁ ^ (k + 1)) *
          (volume.withDensity (fun x ↦ ‖w x‖ₑ)) ε +
        criticalLemmaConst d α Λ₀ Λ₁ *
          ENNReal.ofReal
            (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) y ∂volume := by
  simpa using lintegral_fractionalSparseOp_sparseSlice_step_le (m := 1) hα0 hαd h𝒟 hsp h𝒮' hφ hw hΛ₁
    (by simpa using hΛ₀) hν f hε

end CriticalLemma

end Papers.arxiv_2109_01977
