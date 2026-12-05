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

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2109_01977.DyadicSparse
public import Papers.arxiv_2109_01977.YoungOrliczMaximal

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Layer Decomposition and Endpoint Weak-Type Estimate for Small-Sparsity Regular Operators

This module formalizes, under standard Lean axioms, the dyadic level slicing, inductive layer
decomposition on scale-truncated collections, the critical Orlicz–sparse integration bound, and the
endpoint weighted weak-type `(1, 1)` inequality in the small-sparsity regime on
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
3. **Critical slice estimate (`lintegral_fractionalSparseOp_scaleTruncatedSparse_le`,
   `lintegral_fractionalSparseOp_sparseSlice_le`)**: combines the `u = 2 ^ (k + 1)` layer-part
   disjointness bound, the `N`-regular antichain Hölder remainder lower bound, and localized
   Orlicz–Hölder domination on `ε ∩ Q_u`, then passes `K → ∞` by monotone convergence.
4. **Small-sparsity weak-type endpoint (`weakType_fractionalSparseOp_of_small`)**: absorbs the
   geometric tail on compactly supported ball truncations `ε ∩ Metric.ball 0 R` for locally
   integrable weights `w` at `Λ₁ = 3` whenever `(N : ℝ) ^ (α / d) * Λ₀ ^ (1 - α / d) < 1 / 3` and
   `Λ₀ ≤ 1 / 2`, instantiated on the infinite `1`-regular sparse dyadic tower in `ℝ³`.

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
  `Papers.arxiv_2109_01977.lintegral_fractionalSparseOp_scaleTruncatedSparse_le`,
  `Papers.arxiv_2109_01977.lintegral_fractionalSparseOp_sparseSlice_le`.
* `Papers.arxiv_2109_01977.weakTypeSmallConst`,
  `Papers.arxiv_2109_01977.weakType_fractionalSparseOp_of_small`,
  `Papers.arxiv_2109_01977.weakType_standardDyadicTower_dim3_benchmark`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 214–319):
* Lines 221–239 (Chebyshev reduction, maximal-function cube elimination, and level slices `𝒮_k`):
  `sparseSlice`, `iUnion_sparseSlice_succ_eq`, `fractionalSparseOp_le_tsum_sparseSlice_succ`.
* Lines 248–268 (Layer Decomposition, pairwise disjoint remainders `E_Q`, and bottom sets `Q_u`):
  `maximalCubes`, `layerSet`, `layerRem`, `layerBottom`, `iUnion_layerSet_eq`,
  `layerSet_succ_ssubset_eq_dyadicChildren`, `disjoint_layerRem`, `volume_layerBottom_le`,
  `subset_layerBottom_union_biUnion_layerRem`.
* Lines 241–302 (Lemma 3.1, Layer Part and Bottom Part estimates): `criticalLemmaConst`,
  `lintegral_fractionalSparseOp_scaleTruncatedSparse_le`,
  `lintegral_fractionalSparseOp_sparseSlice_le`.
* Lines 303–319 (Completion of the proof of Theorem 1.1 under Eq. (3.3)):
  `weakTypeSmallConst`, `weakType_fractionalSparseOp_of_small`.

## Formalization notes

None.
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
      ⟨Q₁, ⟨hQ₁𝒯, ssubset_of_subset_of_ne hsub hQne⟩, layerRem_subset 𝒯 v₁ Q₁ hx₁⟩)
  · rw [layerRem_eq_sdiff_properDyadicSubcubes h𝒟 h𝒯 hQ₁]
    exact Set.disjoint_right.mpr fun x hx₂ hx₁ ↦ hx₁.2 (Set.mem_iUnion₂.mpr
      ⟨Q₂, ⟨hQ₂𝒯, ssubset_of_subset_of_ne hsub hQne.symm⟩, layerRem_subset 𝒯 v₂ Q₂ hx₂⟩)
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

/-- Explicit constant `(1 - Λ₁ * N ^ (α / d) * Λ₀ ^ (1 - α / d))⁻¹ * (2 * cubeOrliczDomConst d α)`
governing the bottom-part estimate on each level slice. -/
noncomputable def criticalLemmaConst (d N : ℕ) (α Λ₀ Λ₁ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)))⁻¹ *
    (2 * cubeOrliczDomConst d α))

/-- Definitional unfolding of `criticalLemmaConst`. -/
theorem criticalLemmaConst_def (d N : ℕ) (α Λ₀ Λ₁ : ℝ) :
    criticalLemmaConst d N α Λ₀ Λ₁ =
      ENNReal.ofReal ((1 - Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)))⁻¹ *
        (2 * cubeOrliczDomConst d α)) := by rfl

private lemma tsum_finset_sum_comm {α β : Type*} (s : Finset β) (f : α → β → ℝ≥0∞) :
    (∑' a, ∑ b ∈ s, f a b) = ∑ b ∈ s, ∑' a, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b₀ s hb₀ ih => simp_rw [Finset.sum_insert hb₀, tsum_add, ih]

/-- Countable decomposition of `fractionalCubeAvg d α f Q` along `layerRem 𝒯 v Q` and
`dyadicChildren 𝒯 Q` for `Q ∈ layerSet 𝒯 v`. -/
private lemma fractionalCubeAvg_eq_layerRem_add_tsum_children {d : ℕ} {α : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟) {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ layerSet 𝒯 v) (f : EuclideanSpace ℝ (Fin d) → F) :
    (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in layerRem 𝒯 v Q, ‖f y‖ₑ ∂volume +
        ∑' P : dyadicChildren 𝒯 Q,
          (volume P.1 / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P.1 =
      fractionalCubeAvg d α f Q := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ P ∈ dyadicChildren 𝒯 Q, P
  have hQ_𝒟 : Q ∈ 𝒟 := h𝒯 (layerSet_subset 𝒯 v hQ)
  have hU_sub : U ⊆ Q := Set.iUnion₂_subset fun _ hP ↦ hP.2.1.subset
  have hcnt : (dyadicChildren 𝒯 Q).Countable :=
    h𝒟.countable.mono (dyadicChildren_subset.trans h𝒯)
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion hcnt fun P hP ↦ h𝒟.measurableSet (h𝒯 hP.1)
  have htsum : ∑' P : dyadicChildren 𝒯 Q,
      (volume P.1 / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P.1 =
      (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in U, ‖f y‖ₑ ∂volume := by
    calc ∑' P : dyadicChildren 𝒯 Q,
          (volume P.1 / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P.1
      _ = ∑' P : dyadicChildren 𝒯 Q,
            (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in P.1, ‖f y‖ₑ ∂volume :=
          tsum_congr fun P ↦ rpow_volume_div_mul_fractionalCubeAvg h𝒟 (h𝒯 P.2.1) hQ_𝒟 f
      _ = (volume Q) ^ (α / (d : ℝ) - 1) * ∑' P : dyadicChildren 𝒯 Q,
            ∫⁻ y in P.1, ‖f y‖ₑ ∂volume := ENNReal.tsum_mul_left
      _ = (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in U, ‖f y‖ₑ ∂volume := by
          congr 1
          exact (lintegral_biUnion hcnt (fun P hP ↦ h𝒟.measurableSet (h𝒯 hP.1))
            (pairwiseDisjoint_dyadicChildren h𝒟 h𝒯 Q) (fun y ↦ ‖f y‖ₑ)).symm
  rw [layerRem_eq_sdiff_dyadicChildren h𝒟 h𝒯 hQ, htsum, ← mul_add, fractionalCubeAvg_def]
  congr 1
  rw [← lintegral_union hU_meas disjoint_sdiff_self_left, sdiff_union_of_subset hU_sub]

/-- Lower bound on the remainder integral `(volume Q) ^ (α / d - 1) * ∫_{E_Q} ‖f‖ₑ` for any cube
`Q ∈ layerSet 𝒯 v` of a scale-truncated level slice. -/
private lemma fractionalCubeAvg_le_const_mul_layerRem {d N K k : ℕ} {α Λ₀ Λ₁ : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒮 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hreg : IsRegularSparse N 𝒮)
    (h𝒮' : 𝒮' ⊆ 𝒮) (hΛ₁ : 1 < Λ₁)
    (hγ : Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) < 1)
    {f : EuclideanSpace ℝ (Fin d) → F} {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ layerSet (scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K) v) :
    fractionalCubeAvg d α f Q ≤
      ENNReal.ofReal ((1 - Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)))⁻¹) *
        ((volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in
          layerRem (scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K) v Q,
          ‖f y‖ₑ ∂volume) := by
  let 𝒯 := scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K
  have hΛ₁_pos : 0 < Λ₁ := zero_lt_one.trans hΛ₁
  have h𝒯_slice : 𝒯 ⊆ sparseSlice d 𝒮' α f Λ₁ (k + 1) := scaleTruncatedSparse_subset d _ K
  have h𝒯_𝒮 : 𝒯 ⊆ 𝒮 := h𝒯_slice.trans ((sparseSlice_subset d 𝒮' α f Λ₁ (k + 1)).trans h𝒮')
  have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯_𝒮.trans hsp.subset
  have hQ𝒯 : Q ∈ 𝒯 := layerSet_subset 𝒯 v hQ
  have hQ_slice : Q ∈ sparseSlice d 𝒮' α f Λ₁ (k + 1) := h𝒯_slice hQ𝒯
  let γ₀ : ℝ := (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ))
  let γ : ℝ := Λ₁ * γ₀
  have hγ₀_nn : 0 ≤ γ₀ := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (Real.rpow_nonneg hsp.pos.le _)
  have hγ_nn : 0 ≤ γ := mul_nonneg hΛ₁_pos.le hγ₀_nn
  have hγ_lt : γ < 1 := by simpa [γ, γ₀, mul_assoc] using hγ
  have h𝒜_sub : dyadicChildren 𝒯 Q ⊆ properDyadicSubcubes 𝒮 Q :=
    fun P hP ↦ ⟨h𝒯_𝒮 hP.1, hP.2.1⟩
  have hholder := tsum_rpow_volume_div_le_of_isRegularSparse hα0 hαd h𝒟 hsp hreg (by nlinarith)
    (h𝒯_𝒮 hQ𝒯) h𝒜_sub (pairwiseDisjoint_dyadicChildren h𝒟 h𝒯_𝒟 Q)
    ⟨-(K : ℤ), fun P hP ↦ (mem_scaleTruncatedSparse.mp hP.1).2.1⟩
  have hchild_sum : ∑' P : dyadicChildren 𝒯 Q,
      (volume P.1 / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P.1 ≤
      ENNReal.ofReal γ * fractionalCubeAvg d α f Q := by
    have hexp_id : γ₀ * Λ₁ ^ (-((k + 1 : ℕ) : ℤ)) = γ * Λ₁ ^ (-((k + 1 : ℕ) : ℤ) - 1) := by
      have hz : Λ₁ ^ (-((k + 1 : ℕ) : ℤ)) = Λ₁ * Λ₁ ^ (-((k + 1 : ℕ) : ℤ) - 1) := by
        rw [← zpow_one_add₀ hΛ₁_pos.ne']; exact congrArg (Λ₁ ^ ·) (by omega)
      rw [hz]; dsimp only [γ]; ring
    calc ∑' P : dyadicChildren 𝒯 Q,
          (volume P.1 / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P.1
      _ ≤ ∑' P : dyadicChildren 𝒯 Q, (volume P.1 / volume Q) ^ (1 - α / (d : ℝ)) *
            ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ))) :=
          tsum_le_tsum fun P ↦
            mul_le_mul_of_nonneg_left (mem_sparseSlice.mp (h𝒯_slice P.2.1)).2.2 zero_le
      _ = (∑' P : dyadicChildren 𝒯 Q, (volume P.1 / volume Q) ^ (1 - α / (d : ℝ))) *
            ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ))) := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal γ₀ * ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_right hholder zero_le
      _ = ENNReal.ofReal γ * ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ) - 1)) := by
          rw [← ENNReal.ofReal_mul hγ₀_nn, hexp_id, ENNReal.ofReal_mul hγ_nn]
      _ ≤ ENNReal.ofReal γ * fractionalCubeAvg d α f Q :=
          mul_le_mul_of_nonneg_left (mem_sparseSlice.mp hQ_slice).2.1.le zero_le
  have havg_fin : fractionalCubeAvg d α f Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mem_sparseSlice.mp hQ_slice).2.2
  have hadd_le : ENNReal.ofReal (1 - γ) * fractionalCubeAvg d α f Q +
      ENNReal.ofReal γ * fractionalCubeAvg d α f Q ≤
      (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in layerRem 𝒯 v Q, ‖f y‖ₑ ∂volume +
        ENNReal.ofReal γ * fractionalCubeAvg d α f Q := by
    have hlhs : ENNReal.ofReal (1 - γ) * fractionalCubeAvg d α f Q +
        ENNReal.ofReal γ * fractionalCubeAvg d α f Q = fractionalCubeAvg d α f Q := by
      rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hγ_lt.le) hγ_nn, sub_add_cancel,
        ENNReal.ofReal_one, one_mul]
    rw [hlhs]
    conv_lhs => rw [← fractionalCubeAvg_eq_layerRem_add_tsum_children h𝒟 h𝒯_𝒟 hQ f]
    exact add_le_add le_rfl hchild_sum
  have hsub_le : ENNReal.ofReal (1 - γ) * fractionalCubeAvg d α f Q ≤
      (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in layerRem 𝒯 v Q, ‖f y‖ₑ ∂volume :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top havg_fin)).mp hadd_le
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  calc fractionalCubeAvg d α f Q
    _ = ENNReal.ofReal ((1 - γ)⁻¹) * (ENNReal.ofReal (1 - γ) * fractionalCubeAvg d α f Q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1γ_pos.le),
          inv_mul_cancel₀ h1γ_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((1 - γ)⁻¹) *
          ((volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in layerRem 𝒯 v Q, ‖f y‖ₑ ∂volume) :=
        mul_le_mul_of_nonneg_left hsub_le zero_le
    _ = ENNReal.ofReal ((1 - Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)))⁻¹) *
          ((volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ y in
            layerRem (scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K) v Q,
            ‖f y‖ₑ ∂volume) := by dsimp only [𝒯, γ, γ₀]; rw [mul_assoc]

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

/-- **Critical slice estimate on scale-truncated families**: for `𝒯 = scaleTruncatedSparse d
(sparseSlice d 𝒮' α f Λ₁ (k + 1)) K` (`𝒮' ⊆ 𝒮`), `1 ≤ ν`, `Λ₀ ≤ 1 / 2`, `1 < Λ₁`, and
`Λ₁ * N ^ (α / d) * Λ₀ ^ (1 - α / d) < 1`, the `w`-weighted integral of `𝒜^𝒯_{α, ν} f` over any
measurable `ε` splits into `(2 ^ (k + 1) / Λ₁ ^ (k + 1)) * w(ε)` plus an Orlicz–fractional term
with factor `1 / ψ⁻¹(2 ^ (2 ^ (k + 1)))`. -/
theorem lintegral_fractionalSparseOp_scaleTruncatedSparse_le {d N K k : ℕ} {α ν Λ₀ Λ₁ : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒮 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hreg : IsRegularSparse N 𝒮)
    (h𝒮' : 𝒮' ⊆ 𝒮) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    (hΛ₁ : 1 < Λ₁) (hΛ₀ : Λ₀ ≤ 1 / 2)
    (hγ : Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) < 1)
    (hν : 1 ≤ ν) (f : EuclideanSpace ℝ (Fin d) → F)
    {ε : Set (EuclideanSpace ℝ (Fin d))} (hε : MeasurableSet ε) :
    ∫⁻ x in ε,
        fractionalSparseOp d (scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K) α ν f x *
          ‖w x‖ₑ ∂volume ≤
      ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / Λ₁ ^ (k + 1)) *
          (volume.withDensity (fun x ↦ ‖w x‖ₑ)) ε +
        criticalLemmaConst d N α Λ₀ Λ₁ *
          ENNReal.ofReal
            (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) y ∂volume := by
  let 𝒯 := scaleTruncatedSparse d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) K
  let w_μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun x ↦ ‖w x‖ₑ)
  let u : ℕ := 2 ^ (k + 1)
  let M : ℝ := (2 : ℝ) ^ u
  let ψ_term : ℝ≥0∞ := ENNReal.ofReal (1 / youngInv (complementaryYoung φ) M)
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ‖f y‖ₑ * MeasureTheory.fractionalMaximalFunction volume α
      (orliczMaximalFunction volume φ w) y
  have hΛ₁_pos : 0 < Λ₁ := zero_lt_one.trans hΛ₁
  have h𝒯_slice : 𝒯 ⊆ sparseSlice d 𝒮' α f Λ₁ (k + 1) := scaleTruncatedSparse_subset d _ K
  have h𝒯_𝒮 : 𝒯 ⊆ 𝒮 := h𝒯_slice.trans ((sparseSlice_subset d 𝒮' α f Λ₁ (k + 1)).trans h𝒮')
  have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯_𝒮.trans hsp.subset
  have h𝒯_trunc : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K := fun Q hQ ↦
    ⟨h𝒯_𝒟 hQ, (mem_scaleTruncatedSparse.mp hQ).2⟩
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
        ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / Λ₁ ^ (k + 1)) * w_μ ε := by
    let Λ_pow : ℝ≥0∞ := ENNReal.ofReal (Λ₁ ^ (-((k + 1 : ℕ) : ℤ)))
    have hcoeff : Λ_pow * (u : ℝ≥0∞) = ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / Λ₁ ^ (k + 1)) := by
      have hu_eq : (u : ℝ≥0∞) = ENNReal.ofReal ((2 ^ (k + 1) : ℝ)) := by
        dsimp only [u]
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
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
      _ = ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / Λ₁ ^ (k + 1)) * w_μ ε := by rw [← mul_assoc, hcoeff]
  have hbottom_bound :
      (∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
        fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerBottom d 𝒯 v u Q.1)) ≤
        criticalLemmaConst d N α Λ₀ Λ₁ * ψ_term * ∫⁻ y, G y ∂volume := by
    have hterm : ∀ (v : ℕ) (Q : layerSet 𝒯 v),
        fractionalCubeAvg d α f Q.1 * w_μ (ε ∩ layerBottom d 𝒯 v u Q.1) ≤
          criticalLemmaConst d N α Λ₀ Λ₁ * ψ_term *
            ∫⁻ y in layerRem 𝒯 v Q.1, G y ∂volume := fun v Q ↦ by
      have hQ_𝒟 : Q.1 ∈ 𝒟 := h𝒯_𝒟 (layerSet_subset 𝒯 v Q.2)
      have hQm : MeasurableSet Q.1 := h𝒟.measurableSet hQ_𝒟
      have hQ0 : volume Q.1 ≠ 0 := (h𝒟.volume_pos hQ_𝒟).ne'
      have hQt : volume Q.1 ≠ ∞ := h𝒟.volume_ne_top hQ_𝒟
      let E' := ε ∩ layerBottom d 𝒯 v u Q.1
      have hE'm : MeasurableSet E' := hε.inter (measurableSet_layerBottom h𝒟 h𝒯_𝒟 v u Q.1)
      have hE'Q : E' ⊆ Q.1 := Set.inter_subset_right.trans (layerBottom_subset d 𝒯 v u Q.1)
      have hME' : ENNReal.ofReal M * volume E' ≤ volume Q.1 := by
        have hvol_bot : volume E' ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ u) * volume Q.1 :=
          (measure_mono Set.inter_subset_right).trans ((volume_layerBottom_le h𝒟 hsp_𝒯 u Q.2).trans
            (mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hsp.pos.le hΛ₀ u)) zero_le))
        calc ENNReal.ofReal M * volume E'
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ u) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ u) * volume Q.1) :=
              mul_le_mul_of_nonneg_left hvol_bot zero_le
          _ = ENNReal.ofReal (((2 : ℝ) * (1 / 2)) ^ u) * volume Q.1 := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two u), ← mul_pow]
          _ = volume Q.1 := by norm_num
      have hQvol := h𝒟.volume_eq_dyadicScale hQ_𝒟
      have hQball : ∀ y ∈ Q.1, Q.1 ⊆
          Metric.ball y ((Real.sqrt d + 1) * (2 : ℝ) ^ dyadicScale d Q.1) :=
        fun y hy ↦ (h𝒟.isEuclideanCube hQ_𝒟).subset_ball_of_mem hQvol hy
      have hrpow_id : (volume Q.1) ^ (α / (d : ℝ) - 1) * ∫⁻ z in E', ‖w z‖ₑ ∂volume =
          (volume Q.1) ^ (α / (d : ℝ)) * ((∫⁻ z in E', ‖w z‖ₑ ∂volume) / volume Q.1) := by
        rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hQ0 hQt, ENNReal.rpow_neg_one, mul_assoc,
          ENNReal.div_eq_inv_mul]
      have hpt_rem : ∀ y ∈ layerRem 𝒯 v Q.1,
          (volume Q.1) ^ (α / (d : ℝ) - 1) * ∫⁻ z in E', ‖w z‖ₑ ∂volume ≤
            ENNReal.ofReal (2 * cubeOrliczDomConst d α) * ψ_term *
              MeasureTheory.fractionalMaximalFunction volume α
                (orliczMaximalFunction volume φ w) y := fun y hy ↦ by
        rw [hrpow_id]
        exact rpow_volume_mul_setLIntegral_div_le_fractionalMaximalFunction hα0 hαd hφ hw
          hQm hE'm hE'Q hQvol hQball (pow_pos two_pos u) hME' (layerRem_subset 𝒯 v Q.1 hy)
      have havg_le := fractionalCubeAvg_le_const_mul_layerRem hα0 hαd h𝒟 hsp hreg h𝒮' hΛ₁ hγ Q.2
      let C_inv := (1 - Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)))⁻¹
      have hc_eq : ENNReal.ofReal C_inv *
          (ENNReal.ofReal (2 * cubeOrliczDomConst d α) * ψ_term) =
          criticalLemmaConst d N α Λ₀ Λ₁ * ψ_term := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hγ.le)),
          criticalLemmaConst_def]
      calc fractionalCubeAvg d α f Q.1 * w_μ E'
        _ ≤ (ENNReal.ofReal C_inv *
              ((volume Q.1) ^ (α / (d : ℝ) - 1) * ∫⁻ y in layerRem 𝒯 v Q.1, ‖f y‖ₑ ∂volume)) *
              ∫⁻ z in E', ‖w z‖ₑ ∂volume := by
            rw [withDensity_apply _ hE'm]; exact mul_le_mul_of_nonneg_right havg_le zero_le
        _ = ENNReal.ofReal C_inv * ((∫⁻ y in layerRem 𝒯 v Q.1, ‖f y‖ₑ ∂volume) *
              ((volume Q.1) ^ (α / (d : ℝ) - 1) * ∫⁻ z in E', ‖w z‖ₑ ∂volume)) := by ring
        _ ≤ ENNReal.ofReal C_inv * ∫⁻ y in layerRem 𝒯 v Q.1,
              (ENNReal.ofReal (2 * cubeOrliczDomConst d α) * ψ_term) * G y ∂volume :=
            mul_le_mul_of_nonneg_left ((lintegral_mul_const_le _ _).trans
              (setLIntegral_mono' (measurableSet_layerRem h𝒟 h𝒯_𝒟 v hQ_𝒟) fun y hy ↦
                (mul_le_mul_of_nonneg_left (hpt_rem y hy) zero_le).trans_eq (by dsimp [G]; ring)))
              zero_le
        _ = criticalLemmaConst d N α Λ₀ Λ₁ * ψ_term * ∫⁻ y in layerRem 𝒯 v Q.1, G y ∂volume := by
            rw [lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ← mul_assoc, hc_eq]
    have hcnt_layer : ∀ m : ℕ, Countable (layerSet 𝒯 m) := fun m ↦
      (h𝒟.countable.mono ((layerSet_subset 𝒯 m).trans h𝒯_𝒟)).to_subtype
    have : Countable ((v : ℕ) × layerSet 𝒯 v) := by infer_instance
    have hmeas_rem : ∀ p : (v : ℕ) × layerSet 𝒯 v,
        MeasurableSet (layerRem 𝒯 p.1 p.2.1) := fun p ↦
      measurableSet_layerRem h𝒟 h𝒯_𝒟 p.1 (h𝒯_𝒟 (layerSet_subset 𝒯 p.1 p.2.2))
    let f_rem : (v : ℕ) × layerSet 𝒯 v → ℝ≥0∞ :=
      fun p ↦ ∫⁻ y in layerRem 𝒯 p.1 p.2.1, G y ∂volume
    have hrem_sum : (∑' v : ℕ, ∑' Q : layerSet 𝒯 v,
        criticalLemmaConst d N α Λ₀ Λ₁ * ψ_term * ∫⁻ y in layerRem 𝒯 v Q.1, G y ∂volume) =
        criticalLemmaConst d N α Λ₀ Λ₁ * ψ_term * ∑' p : (v : ℕ) × layerSet 𝒯 v, f_rem p := by
      rw [tsum_sigma' f_rem, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left
    have hrem_int : (∑' p : (v : ℕ) × layerSet 𝒯 v, f_rem p) ≤ ∫⁻ y, G y ∂volume :=
      (lintegral_iUnion hmeas_rem (pairwiseDisjoint_layerRem_sigma h𝒟 h𝒯_𝒟) G).symm.trans_le
        ((lintegral_mono_set (Set.subset_univ _)).trans_eq (setLIntegral_univ G))
    exact (tsum_le_tsum fun v ↦ tsum_le_tsum fun Q ↦ hterm v Q).trans
      (hrem_sum.trans_le (mul_le_mul_of_nonneg_left hrem_int zero_le))
  refine hlhs_le.trans ((tsum_le_tsum fun v ↦ tsum_le_tsum fun Q ↦ hQ_split v Q).trans ?_)
  simp_rw [tsum_add]
  exact (add_le_add hbottom_bound hlayer_bound).trans_eq (add_comm _ _)

/-- **Critical slice estimate (`K → ∞` limit)**: monotone convergence along
`scaleTruncatedSparse` removes the truncation `K`, yielding the full level-slice estimate on
`sparseSlice d 𝒮' α f Λ₁ (k + 1)` (`𝒮' ⊆ 𝒮`). -/
theorem lintegral_fractionalSparseOp_sparseSlice_le {d N k : ℕ} {α ν Λ₀ Λ₁ : ℝ}
    {F : Type*} [ENorm F] {𝒟 𝒮 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hreg : IsRegularSparse N 𝒮)
    (h𝒮' : 𝒮' ⊆ 𝒮) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w volume)
    (hΛ₁ : 1 < Λ₁) (hΛ₀ : Λ₀ ≤ 1 / 2)
    (hγ : Λ₁ * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) < 1)
    (hν : 1 ≤ ν) (f : EuclideanSpace ℝ (Fin d) → F)
    {ε : Set (EuclideanSpace ℝ (Fin d))} (hε : MeasurableSet ε) :
    ∫⁻ x in ε,
        fractionalSparseOp d (sparseSlice d 𝒮' α f Λ₁ (k + 1)) α ν f x * ‖w x‖ₑ ∂volume ≤
      ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / Λ₁ ^ (k + 1)) *
          (volume.withDensity (fun x ↦ ‖w x‖ₑ)) ε +
        criticalLemmaConst d N α Λ₀ Λ₁ *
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
  exact iSup_le fun K ↦ lintegral_fractionalSparseOp_scaleTruncatedSparse_le hα0 hαd h𝒟 hsp hreg
    h𝒮' hφ hw hΛ₁ hΛ₀ hγ hν f hε

end CriticalLemma

/-! ### 4. Small-Sparsity Weighted Weak-Type Endpoint (`weakType_fractionalSparseOp_of_small`) -/

section WeakTypeSmallSparsity

/-- Explicit constant governing `weakType_fractionalSparseOp_of_small` at threshold `Λ₁ = 3`. -/
noncomputable def weakTypeSmallConst (d N : ℕ) (α Λ₀ : ℝ) : ℝ≥0∞ :=
  3 * criticalLemmaConst d N α Λ₀ 3 +
    ENNReal.ofReal (9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) * (2 ^ (d + 3))

/-- Definitional unfolding of `weakTypeSmallConst`. -/
theorem weakTypeSmallConst_def (d N : ℕ) (α Λ₀ : ℝ) :
    weakTypeSmallConst d N α Λ₀ =
      3 * criticalLemmaConst d N α Λ₀ 3 +
        ENNReal.ofReal (9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
          (2 ^ (d + 3)) := by rfl

/-- Strict positivity of `weakTypeSmallConst d N α Λ₀`. -/
theorem weakTypeSmallConst_pos (d N : ℕ) (α Λ₀ : ℝ) :
    0 < weakTypeSmallConst d N α Λ₀ := by
  rw [weakTypeSmallConst_def]
  refine lt_of_lt_of_le ?_ le_add_self
  have hc : 0 < 9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α) :=
    mul_pos (mul_pos (by norm_num) (cubeBallDomConst_pos d α))
      (Real.rpow_pos_of_pos (by norm_num) _)
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (pow_ne_zero _ two_ne_zero))

/-- Finiteness (`≠ ∞`) of `weakTypeSmallConst d N α Λ₀`. -/
theorem weakTypeSmallConst_ne_top (d N : ℕ) (α Λ₀ : ℝ) :
    weakTypeSmallConst d N α Λ₀ ≠ ∞ := by
  rw [weakTypeSmallConst_def]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩

private lemma tsum_two_div_three_succ :
    (∑' k : ℕ, ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / (3 : ℝ) ^ (k + 1))) = 2 := by
  simp_rw [← div_pow, pow_succ']
  have hsum : HasSum (fun k : ℕ ↦ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ k)
      ((2 / 3 : ℝ) * (1 - 2 / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3 : ℝ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq]
  norm_num

private lemma fractionalSparseOp_const_mul_ennreal {d : ℕ}
    (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) (α : ℝ) {ν : ℝ} (hν : 0 < ν)
    {c : ℝ≥0∞} (hc_top : c ≠ ∞) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν (fun y ↦ c * ‖f y‖ₑ) x =
      c * fractionalSparseOp d 𝒮 α ν f x := by
  have havg : ∀ Q, fractionalCubeAvg d α (fun y ↦ c * ‖f y‖ₑ) Q =
      c * fractionalCubeAvg d α f Q := fun Q ↦ by
    rw [fractionalCubeAvg_def, fractionalCubeAvg_def]; simp only [eNorm_eq_self]
    rw [lintegral_const_mul' _ _ hc_top, mul_left_comm]
  rw [fractionalSparseOp_def, fractionalSparseOp_def]
  have htsum : (∑' Q : 𝒮, fractionalCubeAvg d α (fun y ↦ c * ‖f y‖ₑ) Q.1 ^ ν *
      Q.1.indicator 1 x) =
      c ^ ν * ∑' Q : 𝒮, fractionalCubeAvg d α f Q.1 ^ ν * Q.1.indicator 1 x := by
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun Q ↦ ?_
    rw [havg Q.1, ENNReal.mul_rpow_of_nonneg _ _ hν.le, mul_assoc]
  rw [htsum, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hν.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hν.ne', ENNReal.rpow_one]

/-- Degenerate `c_φ = ∞` handler: when `youngDoubleExpConst φ = ∞`, the endpoint weak-type
inequality holds unconditionally. -/
private lemma weakType_of_youngDoubleExpConst_eq_top {d : ℕ} {α ν : ℝ} (hν : 0 < ν)
    {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    (hcφ : youngDoubleExpConst φ = ∞) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : AEStronglyMeasurable w volume) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) {C : ℝ≥0∞} (hC : 0 < C) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 α ν f x} ≤
      C * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
  let h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w)
  let I : ℝ≥0∞ := ∫⁻ y, ‖f y‖ₑ * h y ∂volume
  rcases ne_or_eq I 0 with hI_ne | hI0
  · rw [hcφ, ENNReal.mul_top hC.ne', ENNReal.top_mul hI_ne]; exact le_top
  · by_cases hw0 : w =ᵐ[volume] 0
    · have hw_enorm : (fun x ↦ ‖w x‖ₑ) =ᵐ[volume] 0 := hw0.mono fun x hx ↦ by simp [hx]
      rw [withDensity_congr_ae hw_enorm, withDensity_zero]; simp
    · have h_pos : ∀ y, 0 < h y := by
        have hex_ball : ∃ n : ℕ, ¬ w =ᵐ[volume.restrict (Metric.ball 0 ((n : ℝ) + 1))] 0 := by
          by_contra! hall
          have hnull : ∀ n : ℕ, volume ({x | w x ≠ 0} ∩ Metric.ball 0 ((n : ℝ) + 1)) = 0 :=
            fun n ↦ by
              have hn := ae_iff.mp (hall n)
              rwa [Measure.restrict_apply' measurableSet_ball] at hn
          have hunion : {x : EuclideanSpace ℝ (Fin d) | w x ≠ 0} =
              ⋃ n : ℕ, {x | w x ≠ 0} ∩ Metric.ball 0 ((n : ℝ) + 1) := by
            ext x; simp only [mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball]
            exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge (dist x 0); ⟨n, hx, by linarith⟩,
              fun ⟨_, hx, _⟩ ↦ hx⟩
          exact hw0 (ae_iff.mpr (hunion ▸ measure_iUnion_null_iff.mpr hnull))
        obtain ⟨n₀, hn₀⟩ := hex_ball
        have horlicz_pos : ∀ z, 0 < orliczMaximalFunction volume φ w z := fun z ↦ by
          let r : ℝ := dist z 0 + ((n₀ : ℝ) + 1)
          have hr_pos : 0 < r := add_pos_of_nonneg_of_pos dist_nonneg (by positivity)
          have hsub : Metric.ball 0 ((n₀ : ℝ) + 1) ⊆ Metric.ball z r := fun u hu ↦ by
            rw [Metric.mem_ball] at hu ⊢; linarith [dist_triangle u 0 z, dist_comm z 0]
          have hnorm_ne : orliczSetNorm volume φ w (Metric.ball z r) ≠ 0 := fun h0 ↦ by
            rw [orliczSetNorm_def, MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero
              hφ.isYoungFunction_ofRealYoung (hw.restrict.smul_measure _)] at h0
            have h0_null := ae_iff.mp h0
            rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0_null
            have h0_rest : w =ᵐ[volume.restrict (Metric.ball z r)] 0 :=
              ae_iff.mpr (h0_null.resolve_left (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne))
            exact hn₀ (ae_mono (Measure.restrict_mono hsub le_rfl) h0_rest)
          exact (pos_iff_ne_zero.mpr hnorm_ne).trans_le
            (orliczSetNorm_ball_le_orliczMaximalFunction volume φ w z hr_pos)
        intro y
        have havg_ne :
            (⨍⁻ z in Metric.ball y 1, orliczMaximalFunction volume φ w z ∂volume) ≠ 0 := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
          refine mul_ne_zero (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne) fun hint0 ↦ ?_
          have hae0 := (lintegral_eq_zero_iff (measurable_orliczMaximalFunction hφ w)).mp hint0
          have hball_ne : volume.restrict (Metric.ball y 1) ≠ 0 := fun hzero ↦ by
            have hself := Measure.restrict_apply_self volume (Metric.ball y 1)
            rw [hzero, FunLike.coe_zero, Pi.zero_apply] at hself
            exact (measure_ball_pos volume y one_pos).ne' hself.symm
          have : Filter.NeBot (ae (volume.restrict (Metric.ball y 1))) := ae_neBot.mpr hball_ne
          obtain ⟨z, hz0⟩ := hae0.exists
          exact (horlicz_pos z).ne' hz0
        have hle := MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction volume α
          (orliczMaximalFunction volume φ w) y one_pos
        simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul, eNorm_eq_self] at hle
        exact (pos_iff_ne_zero.mpr havg_ne).trans_le hle
      obtain ⟨g, hgm, hgle, hg_eq⟩ :=
        exists_measurable_le_forall_setLIntegral_eq volume (fun y ↦ ‖f y‖ₑ)
      have hgh0 : ∫⁻ y, g y * h y ∂volume = 0 :=
        nonpos_iff_eq_zero.mp ((lintegral_mono fun y ↦ mul_le_mul_of_nonneg_right (hgle y) zero_le)
          |>.trans (le_of_eq hI0))
      have hm_h : Measurable h :=
        (MeasureTheory.lowerSemicontinuous_fractionalMaximalFunction volume α
          (orliczMaximalFunction volume φ w)).measurable
      have hg_ae0 : ∀ᵐ y ∂volume, g y = 0 := by
        filter_upwards [(lintegral_eq_zero_iff (hgm.mul hm_h)).mp hgh0] with y hy
        exact (mul_eq_zero.mp hy).resolve_right (h_pos y).ne'
      have havg0 : ∀ Q, fractionalCubeAvg d α f Q = 0 := fun Q ↦ by
        have hint0 : ∫⁻ y in Q, g y ∂volume = 0 :=
          nonpos_iff_eq_zero.mp ((lintegral_mono_set (Set.subset_univ Q)).trans_eq
            ((setLIntegral_univ g).trans (by rw [lintegral_congr_ae hg_ae0, lintegral_zero])))
        rw [fractionalCubeAvg_def, hg_eq Q, hint0, mul_zero]
      have hop0 : ∀ x, fractionalSparseOp d 𝒮 α ν f x = 0 := fun x ↦ by
        rw [fractionalSparseOp_def]
        simp only [havg0, ENNReal.zero_rpow_of_pos hν, zero_mul, tsum_zero,
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr hν)]
      have hemp : {x | t < fractionalSparseOp d 𝒮 α ν f x} = ∅ := by ext x; simp [hop0]
      rw [hemp]; simp

/-- Threshold-`3` weak-type bound when `youngDoubleExpConst φ < ∞`. -/
private lemma weakType_at_three_of_lt_top {d N : ℕ} {α ν Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hreg : IsRegularSparse N 𝒮)
    (hΛ₀ : Λ₀ ≤ 1 / 2) (hsmall : (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) < 1 / 3)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    (hcφ : youngDoubleExpConst φ < ∞) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : LocallyIntegrable w volume) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    3 * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | 3 < fractionalSparseOp d 𝒮 α ν g x} ≤
      weakTypeSmallConst d N α Λ₀ * youngDoubleExpConst φ *
        ∫⁻ y, g y *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
  have hw_meas : AEStronglyMeasurable w volume := hw.aestronglyMeasurable
  let w_μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun x ↦ ‖w x‖ₑ)
  let I : ℝ≥0∞ := ∫⁻ y, g y *
    MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) y ∂volume
  let t_max : ℝ≥0∞ := ENNReal.ofReal (((3 : ℝ) * cubeBallDomConst d α)⁻¹)
  let E_bad : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | t_max < MeasureTheory.fractionalMaximalFunction volume α g x}
  let 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {Q ∈ 𝒮 | fractionalCubeAvg d α g Q ≤ ENNReal.ofReal (3 : ℝ)⁻¹}
  have hE_bad_meas : MeasurableSet E_bad :=
    ((MeasureTheory.lowerSemicontinuous_fractionalMaximalFunction volume α g).isOpen_preimage
      t_max).measurableSet
  have hbad_bound : 3 * w_μ E_bad ≤
      (ENNReal.ofReal (9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) * (2 ^ (d + 3))) *
        youngDoubleExpConst φ * I := by
    have hmax := mul_withDensity_enorm_lt_fractionalMaximalFunction_le_orlicz α hφ hcφ hw_meas g
      t_max
    simp only [eNorm_eq_self] at hmax
    have hc_pos : 0 < cubeBallDomConst d α := cubeBallDomConst_pos d α
    have h3_eq : (3 : ℝ≥0∞) = ENNReal.ofReal (9 * cubeBallDomConst d α) * t_max := by
      dsimp only [t_max]; rw [← ENNReal.ofReal_mul (by positivity)]
      have hmul : 9 * cubeBallDomConst d α * ((3 : ℝ) * cubeBallDomConst d α)⁻¹ = 3 := by
        field_simp [hc_pos.ne']; ring
      rw [hmul, ENNReal.ofReal_ofNat]
    calc 3 * w_μ E_bad
      _ = ENNReal.ofReal (9 * cubeBallDomConst d α) * (t_max * w_μ E_bad) := by
          rw [← mul_assoc, ← h3_eq]
      _ ≤ ENNReal.ofReal (9 * cubeBallDomConst d α) *
            (ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) * (2 ^ (d + 3)) *
              youngDoubleExpConst φ * I) := mul_le_mul_of_nonneg_left hmax zero_le
      _ = (ENNReal.ofReal (9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
            (2 ^ (d + 3))) * youngDoubleExpConst φ * I := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  let ε : Set (EuclideanSpace ℝ (Fin d)) := {x | 3 < fractionalSparseOp d 𝒮 α ν g x} \ E_bad
  have hε_meas : MeasurableSet ε :=
    (measurableSet_lt measurable_const (measurable_fractionalSparseOp h𝒟 hsp.subset α ν g)).diff
      hE_bad_meas
  have hop_eq_on_ε : ∀ x ∈ ε,
      fractionalSparseOp d 𝒮 α ν g x = fractionalSparseOp d 𝒮' α ν g x := fun x hx ↦ by
    have hx_not_bad : MeasureTheory.fractionalMaximalFunction volume α g x ≤ t_max :=
      not_lt.mp hx.2
    rw [fractionalSparseOp_def, fractionalSparseOp_def]; congr 1
    let term : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun Q ↦ fractionalCubeAvg d α g Q ^ ν * Q.indicator 1 x
    change (∑' Q : 𝒮, term Q.1) = ∑' Q : 𝒮', term Q.1
    rw [tsum_subtype 𝒮 term, tsum_subtype 𝒮' term]; refine tsum_congr fun Q ↦ ?_
    by_cases hQ𝒮 : Q ∈ 𝒮
    · by_cases hQ𝒮' : Q ∈ 𝒮'
      · simp [hQ𝒮, hQ𝒮']
      · have hxQ : x ∉ Q := fun hxQ ↦ hQ𝒮' ⟨hQ𝒮, by
          have hc_pos : 0 < cubeBallDomConst d α := cubeBallDomConst_pos d α
          calc fractionalCubeAvg d α g Q
            _ ≤ ENNReal.ofReal (cubeBallDomConst d α) *
                  MeasureTheory.fractionalMaximalFunction volume α g x :=
                fractionalCubeAvg_le_fractionalMaximalFunction hα0 hαd h𝒟 (hsp.subset hQ𝒮) g hxQ
            _ ≤ ENNReal.ofReal (cubeBallDomConst d α) * t_max :=
                mul_le_mul_of_nonneg_left hx_not_bad zero_le
            _ = ENNReal.ofReal (3 : ℝ)⁻¹ := by
                dsimp only [t_max]; rw [← ENNReal.ofReal_mul hc_pos.le]
                congr 1; field_simp [hc_pos.ne']⟩
        simp [term, hQ𝒮, hQ𝒮', hxQ]
    · have hnot' : Q ∉ 𝒮' := fun h ↦ hQ𝒮 h.1
      simp [hQ𝒮, hnot']
  have h𝒮'_sub : 𝒮' ⊆ 𝒮 := fun _ h ↦ h.1
  have h𝒮'_le : ∀ Q ∈ 𝒮', fractionalCubeAvg d α g Q ≤ ENNReal.ofReal (3 : ℝ)⁻¹ := fun _ h ↦ h.2
  have hε_R_bound : ∀ R : ℕ, w_μ (ε ∩ Metric.ball 0 (R : ℝ)) ≤
      criticalLemmaConst d N α Λ₀ 3 * youngDoubleExpConst φ * I := fun R ↦ by
    let ε_R := ε ∩ Metric.ball 0 (R : ℝ)
    have hε_R_meas : MeasurableSet ε_R := hε_meas.inter measurableSet_ball
    have hε_R_fin : w_μ ε_R ≠ ∞ := by
      have hint_cb := (hw.integrableOn_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))).2
      refine ne_top_of_le_ne_top hint_cb.ne ?_
      rw [withDensity_apply _ hε_R_meas]
      exact lintegral_mono_set (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
    have hγ3 : (3 : ℝ) * (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) < 1 := by linarith
    have hcheb : 3 * w_μ ε_R ≤
        ∫⁻ x in ε_R, fractionalSparseOp d 𝒮' α ν g x * ‖w x‖ₑ ∂volume := by
      rw [withDensity_apply _ hε_R_meas, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact setLIntegral_mono' hε_R_meas fun x hx ↦
        mul_le_mul_of_nonneg_right (by rw [← hop_eq_on_ε x hx.1]; exact hx.1.1.le) zero_le
    have hsum_slices : ∫⁻ x in ε_R, fractionalSparseOp d 𝒮' α ν g x * ‖w x‖ₑ ∂volume ≤
        2 * w_μ ε_R + criticalLemmaConst d N α Λ₀ 3 * youngDoubleExpConst φ * I := by
      have hpt_sub : ∀ x, fractionalSparseOp d 𝒮' α ν g x * ‖w x‖ₑ ≤
          ∑' k : ℕ, fractionalSparseOp d (sparseSlice d 𝒮' α g 3 (k + 1)) α ν g x * ‖w x‖ₑ :=
        fun x ↦ (mul_le_mul_of_nonneg_right
          (fractionalSparseOp_le_tsum_sparseSlice_succ hν (by norm_num : (1 : ℝ) < 3) h𝒮'_le x)
          zero_le).trans_eq ENNReal.tsum_mul_right.symm
      have haemeas_k : ∀ k : ℕ, AEMeasurable
          (fun x ↦ fractionalSparseOp d (sparseSlice d 𝒮' α g 3 (k + 1)) α ν g x * ‖w x‖ₑ)
          (volume.restrict ε_R) := fun k ↦
        ((measurable_fractionalSparseOp h𝒟
          (((sparseSlice_subset d 𝒮' α g 3 (k + 1)).trans h𝒮'_sub).trans hsp.subset)
          α ν g).aemeasurable.mul hw_meas.eNorm).restrict
      have htsum_bound : (∑' k : ℕ, ∫⁻ x in ε_R,
          fractionalSparseOp d (sparseSlice d 𝒮' α g 3 (k + 1)) α ν g x * ‖w x‖ₑ ∂volume) ≤
          ∑' k : ℕ, (ENNReal.ofReal ((2 ^ (k + 1) : ℝ) / (3 : ℝ) ^ (k + 1)) * w_μ ε_R +
            criticalLemmaConst d N α Λ₀ 3 *
              ENNReal.ofReal
                (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) * I) :=
        tsum_le_tsum fun k ↦ by
          simpa [eNorm_eq_self, I] using lintegral_fractionalSparseOp_sparseSlice_le hα0 hαd h𝒟
            hsp hreg h𝒮'_sub hφ hw_meas (by norm_num) hΛ₀ hγ3 hν g hε_R_meas
      refine (lintegral_mono hpt_sub).trans ((lintegral_tsum haemeas_k).trans_le ?_)
      refine htsum_bound.trans_eq ?_
      rw [tsum_add, ENNReal.tsum_mul_right, tsum_two_div_three_succ,
        ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← youngDoubleExpConst_def]
    have habsorb : w_μ ε_R + 2 * w_μ ε_R ≤
        criticalLemmaConst d N α Λ₀ 3 * youngDoubleExpConst φ * I + 2 * w_μ ε_R := by
      rw [show w_μ ε_R + 2 * w_μ ε_R = 3 * w_μ ε_R by
          rw [show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul],
        add_comm (criticalLemmaConst d N α Λ₀ 3 * youngDoubleExpConst φ * I)]
      exact hcheb.trans hsum_slices
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hε_R_fin)).mp
      habsorb
  have hε_bound : w_μ ε ≤ criticalLemmaConst d N α Λ₀ 3 * youngDoubleExpConst φ * I := by
    have hcov : (⋃ R : ℕ, ε ∩ Metric.ball 0 (R : ℝ)) = ε := by
      refine le_antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) fun x hx ↦ ?_
      obtain ⟨R, hR⟩ := exists_nat_gt (dist x 0)
      exact Set.mem_iUnion.mpr ⟨R, hx, Metric.mem_ball.mpr hR⟩
    have hmono : Monotone fun R : ℕ ↦ ε ∩ Metric.ball 0 (R : ℝ) := fun _ _ hle ↦
      Set.inter_subset_inter_right ε (Metric.ball_subset_ball (Nat.cast_le.mpr hle))
    rw [← hcov, hmono.measure_iUnion]; exact iSup_le hε_R_bound
  have hset_cov : {x | 3 < fractionalSparseOp d 𝒮 α ν g x} ⊆ ε ∪ E_bad :=
    fun x hx ↦ by by_cases h : x ∈ E_bad; exacts [.inr h, .inl ⟨hx, h⟩]
  calc 3 * w_μ {x | 3 < fractionalSparseOp d 𝒮 α ν g x}
    _ ≤ 3 * w_μ ε + 3 * w_μ E_bad :=
        (mul_le_mul_of_nonneg_left ((measure_mono hset_cov).trans (measure_union_le _ _))
          zero_le).trans_eq (mul_add _ _ _)
    _ ≤ 3 * (criticalLemmaConst d N α Λ₀ 3 * youngDoubleExpConst φ * I) +
          (ENNReal.ofReal (9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
            (2 ^ (d + 3))) * youngDoubleExpConst φ * I :=
        add_le_add (mul_le_mul_of_nonneg_left hε_bound zero_le) hbad_bound
    _ = weakTypeSmallConst d N α Λ₀ * youngDoubleExpConst φ * I := by
        rw [weakTypeSmallConst_def]; ring

/-- **Endpoint weighted weak-type `(1, 1)` inequality in the small-sparsity regime**: if
`0 ≤ α < d`, `𝒮` is `N`-regular and `Λ₀`-sparse in a dyadic grid `𝒟` with `Λ₀ ≤ 1 / 2` and
`N ^ (α / d) * Λ₀ ^ (1 - α / d) < 1 / 3`, `1 ≤ ν`, `φ` is a superlinear Young function, and `w` is
locally integrable on `EuclideanSpace ℝ (Fin d)`, then for every `t : ℝ≥0∞`,
`t * w({x | t < 𝒜^𝒮_{α, ν} f(x)}) ≤ C(d, N, α, Λ₀) * c_φ * ∫ ‖f‖ₑ * M_α(M_φ w)`. -/
theorem weakType_fractionalSparseOp_of_small {d N : ℕ} {α ν Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hreg : IsRegularSparse N 𝒮)
    (hΛ₀ : Λ₀ ≤ 1 / 2) (hsmall : (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) < 1 / 3)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : LocallyIntegrable w volume)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 α ν f x} ≤
      weakTypeSmallConst d N α Λ₀ * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν
  rcases lt_or_eq_of_le (le_top (a := youngDoubleExpConst φ)) with hcφ | hcφ_top
  · rcases eq_or_ne t 0 with rfl | ht0
    · simp
    rcases eq_or_ne t ∞ with rfl | htt
    · have hemp : {x | ∞ < fractionalSparseOp d 𝒮 α ν f x} = ∅ := by ext x; simp
      rw [hemp]; simp
    let c : ℝ≥0∞ := 3 / t
    have hc0 : c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, htt⟩
    have hct : c ≠ ∞ := ENNReal.div_ne_top (by norm_num) ht0
    have hct_eq : c * t = 3 := ENNReal.div_mul_cancel ht0 htt
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ c * ‖f y‖ₑ
    have hset_eq : {x | 3 < fractionalSparseOp d 𝒮 α ν g x} =
        {x | t < fractionalSparseOp d 𝒮 α ν f x} := by
      ext x; simp only [mem_ofPred_eq, g]
      rw [fractionalSparseOp_const_mul_ennreal 𝒮 α hν_pos hct f x, ← hct_eq]
      exact ⟨fun hlt ↦ lt_of_not_ge fun hge ↦ hlt.not_ge (mul_le_mul_of_nonneg_left hge zero_le),
        fun hlt ↦ lt_of_not_ge fun hge ↦
          hlt.not_ge ((ENNReal.mul_le_mul_iff_right hc0 hct).mp hge)⟩
    have hbase := weakType_at_three_of_lt_top hα0 hαd h𝒟 hsp hreg hΛ₀ hsmall hν hφ hcφ hw g
    have hrhs_eq : ∫⁻ y, g y *
        MeasureTheory.fractionalMaximalFunction volume α
          (orliczMaximalFunction volume φ w) y ∂volume =
        c * ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
      dsimp only [g]; simp_rw [mul_assoc]; exact lintegral_const_mul' _ _ hct
    rw [hset_eq, ← hct_eq, hrhs_eq] at hbase
    refine (ENNReal.mul_le_mul_iff_right hc0 hct).mp ?_
    exact ((mul_assoc c t _).symm.trans_le hbase).trans_eq (by ring)
  · exact weakType_of_youngDoubleExpConst_eq_top hν_pos hφ hcφ_top hw.aestronglyMeasurable f
      (weakTypeSmallConst_pos d N α Λ₀) t

/-- Non-vacuity benchmark: the infinite `1`-regular `(1 / 8)`-sparse origin dyadic tower
`standardDyadicTower 3` in `ℝ³` with strictly fractional order `α = 1`, quadratic Young profile
`φ(t) = t ^ 2` (`c_φ < ∞`), and non-integrable locally integrable constant weight `w ≡ 1`
jointly satisfies all hypotheses of `weakType_fractionalSparseOp_of_small`. -/
theorem weakType_standardDyadicTower_dim3_benchmark {ν : ℝ} (hν : 1 ≤ ν)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin 3) → F) (t : ℝ≥0∞) :
    (standardDyadicTower 3).Infinite ∧
      youngDoubleExpConst (fun s : ℝ ↦ s ^ 2) < ∞ ∧
      t * (volume.withDensity (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ‖(1 : ℝ)‖ₑ))
          {x | t < fractionalSparseOp 3 (standardDyadicTower 3) 1 ν f x} ≤
        weakTypeSmallConst 3 1 1 ((2 : ℝ) ^ (-(3 : ℤ))) *
          youngDoubleExpConst (fun s : ℝ ↦ s ^ 2) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume 1
              (orliczMaximalFunction volume (fun s : ℝ ↦ s ^ 2) (fun _ ↦ 1)) y ∂volume := by
  refine ⟨infinite_standardDyadicTower (by decide), youngDoubleExpConst_sq_lt_top, ?_⟩
  have hsmall : ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)) *
      ((2 : ℝ) ^ (-((3 : ℕ) : ℤ))) ^ (1 - (1 : ℝ) / ((3 : ℕ) : ℝ)) < 1 / 3 := by
    have h18 : ((2 : ℝ) ^ (-((3 : ℕ) : ℤ))) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h18, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact weakType_fractionalSparseOp_of_small (by norm_num) (by norm_num)
    (isDyadicGrid_standardDyadicGrid 3) (isSparseCollectionWith_standardDyadicTower (by decide))
    (isRegularSparse_standardDyadicTower (by decide)) (by norm_num) hsmall hν
    isPaperYoungFunction_sq (locallyIntegrable_const 1) f t

end WeakTypeSmallSparsity

end Papers.arxiv_2109_01977
