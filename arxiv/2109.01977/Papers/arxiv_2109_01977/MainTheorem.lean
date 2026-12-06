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
public import Papers.arxiv_2109_01977.LayerDecomposition

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Unconditional Weighted Weak-Type `(1, 1)` Estimate for Sparse Fractional Operators

This module completes the endpoint weighted weak-type `(1, 1)` theory for `Λ₀`-sparse (and in
particular `N`-regular `Λ₀`-sparse) fractional operators on `EuclideanSpace ℝ (Fin d)` under
standard Lean axioms, establishing Theorem 1.1 of `arXiv:2109.01977` unconditionally across the
entire range `0 ≤ α < d` and `Λ₀ ∈ (0, 1)` without any contractive hypothesis on
`N ^ (α / d) * Λ₀ ^ (1 - α / d)`:

1. **Modulo-`m` layer subfamilies (`layerModSub`)**: partitions any scale-truncated collection
   `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K` into `m` residue-class subfamilies
   `layerModSub 𝒯 m j = ⋃ n : ℕ, layerSet 𝒯 (n * m + j)` (`0 ≤ j < m`), upgrading
   `Λ₀`-sparsity to `(Λ₀ ^ m)`-sparsity (`IsSparseCollectionWith.layerModSub`) while preserving
   regularity as `(N ^ m)`-regularity (`IsRegularSparse.layerModSub`).
2. **Step-parameterized and small-sparsity endpoints (`weakType_fractionalSparseOp_of_step`,
   `weakType_fractionalSparseOp_of_small`)**: applies the regularity-free maximal-cube pull-up
   slice estimate (`lintegral_fractionalSparseOp_sparseSlice_step_le`) at threshold `Λ₁ = 2 * m + 3`
   (or `Λ₁ = 3` when `Λ₀ ≤ 1 / 2`), absorbs the `w_μ ε_R` tail by monotone exhaustion over
   `Metric.ball 0 R` for locally integrable weights `w`, combines with the Fefferman–Stein bound
   for `M_α`, and rescales to arbitrary `t : ℝ≥0∞`, instantiated on `standardDyadicTower 3`.
3. **Unconditional Theorem 1.1 (`weakType_fractionalSparseOp_of_isSparseCollection`,
   `weakType_fractionalSparseOp`, `weakType_fractionalSparseOp_alpha_zero`)**: chooses
   `m = sparsityHalfStep Λ₀ ≥ 1` with `Λ₀ ^ m ≤ 1 / 2` for arbitrary `Λ₀ ∈ (0, 1)` and invokes
   `weakType_fractionalSparseOp_of_step` with structural constant `weakTypeConst d α Λ₀`
   independent of `N, 𝒮, φ, w, f, ν, t`.
4. **Multi-branching intended-domain benchmark (`quinaryCantorSparse`,
   `weakType_quinaryCantorSparse_dim3_benchmark`)**: constructs an infinite `5`-regular
   `(5 / 8)`-sparse Cantor tree in `standardDyadicGrid 3` on `ℝ³` at strictly fractional order
   `α = 1 / 2`, where `Λ₀ = 5 / 8 > 1 / 2` (forcing `2 ≤ sparsityHalfStep (5 / 8)`).

## Main declarations

* `Papers.arxiv_2109_01977.layerModSub`,
  `Papers.arxiv_2109_01977.iUnion_range_layerModSub_eq`,
  `Papers.arxiv_2109_01977.IsSparseCollectionWith.layerModSub`,
  `Papers.arxiv_2109_01977.IsRegularSparse.layerModSub`.
* `Papers.arxiv_2109_01977.weakTypeStepConst`,
  `Papers.arxiv_2109_01977.weakTypeSmallConst`,
  `Papers.arxiv_2109_01977.weakType_fractionalSparseOp_of_step`,
  `Papers.arxiv_2109_01977.weakType_fractionalSparseOp_of_small`,
  `Papers.arxiv_2109_01977.weakType_standardDyadicTower_dim3_benchmark`.
* `Papers.arxiv_2109_01977.exists_pow_le_half`,
  `Papers.arxiv_2109_01977.sparsityHalfStep`,
  `Papers.arxiv_2109_01977.weakTypeConst`,
  `Papers.arxiv_2109_01977.weakType_fractionalSparseOp_of_isSparseCollection`,
  `Papers.arxiv_2109_01977.weakType_fractionalSparseOp`,
  `Papers.arxiv_2109_01977.weakType_fractionalSparseOp_alpha_zero`.
* `Papers.arxiv_2109_01977.quinaryCantorSparse`,
  `Papers.arxiv_2109_01977.isSparseCollectionWith_quinaryCantorSparse`,
  `Papers.arxiv_2109_01977.isRegularSparse_quinaryCantorSparse`,
  `Papers.arxiv_2109_01977.weakType_quinaryCantorSparse_dim3_benchmark`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1, Theorem 1.1 (`main.tex` lines 126–136): `weakType_fractionalSparseOp`,
  `weakType_fractionalSparseOp_alpha_zero`.
* Section 3, completion of the proof of Theorem 1.1 (`main.tex` lines 303–319):
  `weakType_fractionalSparseOp_of_step`, `weakType_fractionalSparseOp_of_small`, `layerModSub`,
  `sparsityHalfStep`, `weakTypeConst`.

## Formalization notes

* In `arXiv:2109.01977v1`, Section 3 (`main.tex` lines 290–293, 314–318), the source proof's
  antichain remainder lower bound omits the Hölder factor `N ^ (α / d)` and invokes a small-sparsity
  reduction (line 318) that fails when `0 < α < d` and `N ^ (α / d) * Λ₀ ^ (1 - α / d) ≥ 1` (see
  `Counterexamples.lean` and `CantorCounterexample.lean`). Nevertheless, Theorem 1.1 itself holds
  unconditionally for all `0 ≤ α < d`, all `Λ₀ ∈ (0, 1)`, and all `Λ₀`-sparse collections (without
  even needing `N`-regularity) via the maximal-cube pull-up slice bound in
  `LayerDecomposition.lean` paired with `m = sparsityHalfStep Λ₀` in
  `weakType_fractionalSparseOp_of_isSparseCollection` and `weakType_fractionalSparseOp`.
-/

public section

open Filter Function MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2109_01977

/-! ### 1. Modulo-`m` Layer Subfamilies and Sparsity / Regularity Upgrade -/

section LayerModSub

/-- The `(j mod m)` residue-class layer subfamily `⋃ n : ℕ, layerSet 𝒯 (n * m + j)` of `𝒯`. -/
def layerModSub {α : Type*} (𝒯 : Set (Set α)) (m j : ℕ) : Set (Set α) :=
  ⋃ n : ℕ, layerSet 𝒯 (n * m + j)

/-- Definitional unfolding of `layerModSub`. -/
theorem layerModSub_def {α : Type*} (𝒯 : Set (Set α)) (m j : ℕ) :
    layerModSub 𝒯 m j = ⋃ n : ℕ, layerSet 𝒯 (n * m + j) := by rfl

/-- Membership characterization for `layerModSub`. -/
@[simp, grind =]
theorem mem_layerModSub {α : Type*} {𝒯 : Set (Set α)} {m j : ℕ} {Q : Set α} :
    Q ∈ layerModSub 𝒯 m j ↔ ∃ n : ℕ, Q ∈ layerSet 𝒯 (n * m + j) :=
  Set.mem_iUnion

/-- Every residue-class layer subfamily `layerModSub 𝒯 m j` is contained in `𝒯`. -/
theorem layerModSub_subset {α : Type*} (𝒯 : Set (Set α)) (m j : ℕ) :
    layerModSub 𝒯 m j ⊆ 𝒯 :=
  Set.iUnion_subset fun n ↦ layerSet_subset 𝒯 (n * m + j)

/-- For `0 < m`, any scale-truncated collection `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K` is exhausted by
its `m` modulo-`m` layer subfamilies `layerModSub 𝒯 m j` (`j ∈ Finset.range m`). -/
theorem iUnion_range_layerModSub_eq {d K : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K) {m : ℕ} (hm : 0 < m) :
    (⋃ j ∈ Finset.range m, layerModSub 𝒯 m j) = 𝒯 := by
  refine le_antisymm (Set.iUnion₂_subset fun j _ ↦ layerModSub_subset 𝒯 m j) fun Q hQ ↦ ?_
  have hQ_union : Q ∈ ⋃ v : ℕ, layerSet 𝒯 v := (iUnion_layerSet_eq h𝒟 h𝒯).symm ▸ hQ
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hQ_union
  refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt v hm)) ?_
  refine mem_layerModSub.mpr ⟨v / m, ?_⟩
  have hdiv : v / m * m + v % m = v := by
    rw [mul_comm]
    exact Nat.div_add_mod v m
  rwa [hdiv]

/-- No proper subcube `R ∈ 𝒯` of `Q ∈ layerSet 𝒯 v` can belong to `layerSet 𝒯 l` for `l ≤ v`. -/
private lemma notMem_layerSet_of_ssubset_of_le' {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {v l : ℕ} (hlv : l ≤ v) {Q R : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ layerSet 𝒯 v) (hR : R ∈ 𝒯) (hRQ : R ⊂ Q) :
    R ∉ layerSet 𝒯 l := by
  intro hRl
  rcases eq_or_lt_of_le hlv with rfl | hlt
  · have hdisj := pairwiseDisjoint_layerSet h𝒟 h𝒯 l hRl hQ hRQ.ne
    exact (h𝒟.nonempty (h𝒯 hR)).ne_empty (hdisj.eq_bot_of_le hRQ.subset)
  · rw [layerSet_eq_maximalCubes_sdiff] at hQ hRl
    obtain ⟨⟨hQ𝒯, hQnot⟩, _⟩ := mem_maximalCubes.mp hQ
    obtain ⟨_, hRl_max⟩ := mem_maximalCubes.mp hRl
    have hQ_rem : Q ∈ 𝒯 \ ⋃ k < l, layerSet 𝒯 k :=
      ⟨hQ𝒯, fun hmem ↦ hQnot (by
        obtain ⟨k, hk, hQk⟩ := Set.mem_iUnion₂.mp hmem
        exact Set.mem_iUnion₂.mpr ⟨k, hk.trans hlt, hQk⟩)⟩
    exact hRQ.ne (hRl_max Q hQ_rem hRQ.subset)

/-- If `Q ∈ layerSet 𝒯 v`, `R ∈ layerSet 𝒯 u` with `v < u`, and `R` and `Q` both contain a grid
cube `P ∈ 𝒟`, then `R ⊂ Q`. -/
private lemma ssubset_of_mem_layerSet_of_lt {d : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    {v u : ℕ} (hvu : v < u) {P R Q : Set (EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ 𝒟) (hR : R ∈ layerSet 𝒯 u) (hQ : Q ∈ layerSet 𝒯 v)
    (hPR : P ⊆ R) (hPQ : P ⊆ Q) :
    R ⊂ Q := by
  have hR𝒯 : R ∈ 𝒯 := layerSet_subset 𝒯 u hR
  have hQ𝒯 : Q ∈ 𝒯 := layerSet_subset 𝒯 v hQ
  have hne : R ≠ Q := fun heq ↦
    Set.disjoint_left.mp (disjoint_layerSet_of_ne 𝒯 hvu.ne) hQ (heq ▸ hR)
  rcases h𝒟.subset_or_subset_or_disjoint (h𝒯 hR𝒯) (h𝒯 hQ𝒯) with hRQ | hQR | hdisj
  · exact ssubset_of_subset_of_ne hRQ hne
  · exfalso
    exact notMem_layerSet_of_ssubset_of_le' h𝒟 h𝒯 hvu.le hR hQ𝒯
      (ssubset_of_subset_of_ne hQR hne.symm) hQ
  · exfalso
    obtain ⟨x, hxP⟩ := h𝒟.nonempty hP
    exact Set.disjoint_left.mp hdisj (hPR hxP) (hPQ hxP)

/-- On a scale-truncated family `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K`, every cube
`P ∈ layerSet 𝒯 (u + t)` is contained in some ancestor `R ∈ layerSet 𝒯 u`; moreover, whenever
`P ⊂ Q` with `Q ∈ layerSet 𝒯 v` and `v < u`, any such `R` satisfies `R ⊂ Q`. -/
theorem exists_mem_layerSet_subset_of_add {d K : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K) {u t : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : P ∈ layerSet 𝒯 (u + t)) :
    ∃ R ∈ layerSet 𝒯 u, P ⊆ R ∧
      ∀ {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))},
        Q ∈ layerSet 𝒯 v → v < u → P ⊂ Q → R ⊂ Q := by
  have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯.trans (scaleTruncatedSparse_subset d 𝒟 K)
  have hP𝒟 : P ∈ 𝒟 := h𝒯_𝒟 (layerSet_subset 𝒯 (u + t) hP)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨P, hP, Subset.rfl, fun hQ hvu hPQ ↦ ?_⟩
    exact ssubset_of_mem_layerSet_of_lt h𝒟 h𝒯_𝒟 hvu hP𝒟 hP hQ Subset.rfl hPQ.subset
  · have hP_sdiff : P ∈ 𝒯 \ ⋃ l < u, layerSet 𝒯 l := by
      refine ⟨layerSet_subset 𝒯 (u + t) hP, fun hmem ↦ ?_⟩
      obtain ⟨l, hlu, hPl⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp (disjoint_layerSet_of_ne 𝒯 (by omega : l ≠ u + t)) hPl hP
    obtain ⟨R, hRmax, hPR⟩ := exists_mem_maximalCubes_of_scale_le h𝒟
      (Set.sdiff_subset.trans h𝒯_𝒟)
      (fun S hS ↦ (mem_scaleTruncatedSparse.mp (h𝒯 hS.1)).2.2) hP_sdiff
    rw [← layerSet_eq_maximalCubes_sdiff] at hRmax
    refine ⟨R, hRmax, hPR, fun hQ hvu hPQ ↦ ?_⟩
    exact ssubset_of_mem_layerSet_of_lt h𝒟 h𝒯_𝒟 hvu hP𝒟 hRmax hQ hPR hPQ.subset

/-- For `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K`, `0 < m`, and `Q ∈ layerSet 𝒯 (n * m + j)`, every proper
subcube `P ∈ properDyadicSubcubes (layerModSub 𝒯 m j) Q` is contained in the `m`-step bottom union
`layerBottom d 𝒯 (n * m + j) m Q`. -/
theorem properDyadicSubcubes_layerModSub_subset_layerBottom {d K : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K) {m n j : ℕ} (hm : 0 < m)
    {Q P : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 (n * m + j))
    (hP : P ∈ properDyadicSubcubes (layerModSub 𝒯 m j) Q) :
    P ⊆ layerBottom d 𝒯 (n * m + j) m Q := by
  have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯.trans (scaleTruncatedSparse_subset d 𝒟 K)
  obtain ⟨hP_mod, hPQ⟩ := mem_properDyadicSubcubes.mp hP
  obtain ⟨k, hPk⟩ := mem_layerModSub.mp hP_mod
  have hnk : n < k := by
    by_contra! hle
    have hle_idx : k * m + j ≤ n * m + j := Nat.add_le_add_right (Nat.mul_le_mul_right m hle) j
    exact notMem_layerSet_of_ssubset_of_le' h𝒟 h𝒯_𝒟 hle_idx hQ
      (layerSet_subset 𝒯 (k * m + j) hPk) hPQ hPk
  have hk_eq : k * m + j = (n * m + j + m) + (k - (n + 1)) * m := by
    have h1 : n + 1 ≤ k := hnk
    calc k * m + j
      _ = ((n + 1) + (k - (n + 1))) * m + j := by rw [Nat.add_sub_of_le h1]
      _ = (n + 1) * m + (k - (n + 1)) * m + j := by rw [Nat.add_mul]
      _ = (n * m + j + m) + (k - (n + 1)) * m := by ring
  rw [hk_eq] at hPk
  obtain ⟨R, hR_layer, hPR, hRQ_fn⟩ := exists_mem_layerSet_subset_of_add h𝒟 h𝒯 hPk
  have hRQ : R ⊂ Q := hRQ_fn hQ (by omega : n * m + j < n * m + j + m) hPQ
  rw [layerBottom_def]
  exact hPR.trans (Set.subset_biUnion_of_mem (u := id) ⟨hR_layer, hRQ.subset⟩)

/-- Modulo-`m` layer splitting upgrades `Λ₀`-sparsity to `(Λ₀ ^ m)`-sparsity on any scale-truncated
collection `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K` for `1 ≤ m`. -/
theorem IsSparseCollectionWith.layerModSub {d K : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ}
    (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ Papers.arxiv_2109_01977.scaleTruncatedSparse d 𝒟 K)
    (hsp : IsSparseCollectionWith d 𝒟 𝒯 Λ₀) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    IsSparseCollectionWith d 𝒟 (Papers.arxiv_2109_01977.layerModSub 𝒯 m j) (Λ₀ ^ m) := by
  have hm_pos : 0 < m := hm
  have hsub_𝒟 : Papers.arxiv_2109_01977.layerModSub 𝒯 m j ⊆ 𝒟 :=
    (layerModSub_subset 𝒯 m j).trans hsp.subset
  rw [isSparseCollectionWith_iff]
  refine ⟨hsub_𝒟, ⟨pow_pos hsp.pos m, pow_lt_one₀ hsp.pos.le hsp.lt_one hm_pos.ne'⟩, ?_⟩
  intro Q hQ_mod
  obtain ⟨n, hQ⟩ := mem_layerModSub.mp hQ_mod
  rw [properDyadicSubcubes_inter_eq hsub_𝒟]
  have hcov : (⋃ P ∈ properDyadicSubcubes (Papers.arxiv_2109_01977.layerModSub 𝒯 m j) Q, P) ⊆
      layerBottom d 𝒯 (n * m + j) m Q :=
    Set.iUnion₂_subset fun P hP ↦ properDyadicSubcubes_layerModSub_subset_layerBottom h𝒟 h𝒯 hm_pos
      hQ hP
  exact (measure_mono hcov).trans (volume_layerBottom_le h𝒟 hsp m hQ)

/-- For `Q ∈ layerSet 𝒯 (n * m + j)` (`1 ≤ m`) on `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K`, every child of
`Q` inside `layerModSub 𝒯 m j` belongs to `{R ∈ layerSet 𝒯 (n * m + j + m) | R ⊂ Q}`. -/
theorem dyadicChildren_layerModSub_subset {d K : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ scaleTruncatedSparse d 𝒟 K) {m n j : ℕ} (hm : 1 ≤ m)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ layerSet 𝒯 (n * m + j)) :
    dyadicChildren (layerModSub 𝒯 m j) Q ⊆ {R ∈ layerSet 𝒯 (n * m + j + m) | R ⊂ Q} := by
  have h𝒯_𝒟 : 𝒯 ⊆ 𝒟 := h𝒯.trans (scaleTruncatedSparse_subset d 𝒟 K)
  rintro P hP
  obtain ⟨hP_mod, hPQ, hmax⟩ := mem_dyadicChildren.mp hP
  obtain ⟨k, hPk⟩ := mem_layerModSub.mp hP_mod
  have hnk : n < k := by
    by_contra! hle
    have hle_idx : k * m + j ≤ n * m + j := Nat.add_le_add_right (Nat.mul_le_mul_right m hle) j
    exact notMem_layerSet_of_ssubset_of_le' h𝒟 h𝒯_𝒟 hle_idx hQ
      (layerSet_subset 𝒯 (k * m + j) hPk) hPQ hPk
  have hk_eq : k * m + j = (n * m + j + m) + (k - (n + 1)) * m := by
    have h1 : n + 1 ≤ k := hnk
    calc k * m + j
      _ = ((n + 1) + (k - (n + 1))) * m + j := by rw [Nat.add_sub_of_le h1]
      _ = (n + 1) * m + (k - (n + 1)) * m + j := by rw [Nat.add_mul]
      _ = (n * m + j + m) + (k - (n + 1)) * m := by ring
  rw [hk_eq] at hPk
  obtain ⟨R, hR_layer, hPR, hRQ_fn⟩ := exists_mem_layerSet_subset_of_add h𝒟 h𝒯 hPk
  have hRQ : R ⊂ Q := hRQ_fn hQ (by omega : n * m + j < n * m + j + m) hPQ
  have hR_mod : R ∈ layerModSub 𝒯 m j := by
    refine mem_layerModSub.mpr ⟨n + 1, ?_⟩
    rwa [show (n + 1) * m + j = n * m + j + m by ring]
  have hPR_eq : P = R := hmax R hR_mod hPR hRQ
  exact ⟨hPR_eq ▸ hR_layer, hPR_eq ▸ hRQ⟩

private lemma encard_biUnion_finset_le {ι α : Type*} (I : Finset ι) (S : ι → Set α) :
    (⋃ i ∈ I, S i).encard ≤ ∑ i ∈ I, (S i).encard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)

/-- For an `N`-regular family `𝒯 ⊆ 𝒟` and `Q ∈ layerSet 𝒯 v`, at most `N ^ m` cubes of
`layerSet 𝒯 (v + m)` are strictly contained in `Q`. -/
theorem encard_layerSet_add_ssubset_le {d N : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒯 : 𝒯 ⊆ 𝒟)
    (hreg : IsRegularSparse N 𝒯) (m : ℕ) :
    ∀ {v : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}, Q ∈ layerSet 𝒯 v →
      {R ∈ layerSet 𝒯 (v + m) | R ⊂ Q}.encard ≤ ((N ^ m : ℕ) : ℕ∞) := by
  induction m with
  | zero =>
    intro v Q hQ
    have hemp : {R ∈ layerSet 𝒯 (v + 0) | R ⊂ Q} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun R ⟨hR_layer, hRQ⟩ ↦ ?_
      exact notMem_layerSet_of_ssubset_of_le' h𝒟 h𝒯 le_rfl hQ
        (layerSet_subset 𝒯 v hR_layer) hRQ hR_layer
    rw [hemp]
    simp
  | succ m ih =>
    intro v Q hQ
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.zero_add, pow_one]
      rw [layerSet_succ_ssubset_eq_dyadicChildren h𝒟 h𝒯 hQ]
      exact hreg.encard_dyadicChildren_le (layerSet_subset 𝒯 v hQ)
    · have ⟨hCh_fin, hCh_card⟩ :=
        (isRegularSparse_iff_finite_ncard.mp hreg) Q (layerSet_subset 𝒯 v hQ)
      let I : Finset (Set (EuclideanSpace ℝ (Fin d))) := hCh_fin.toFinset
      have hI_card : I.card ≤ N := by rwa [← Set.ncard_eq_toFinset_card _ hCh_fin]
      have hch_eq := layerSet_succ_ssubset_eq_dyadicChildren h𝒟 h𝒯 hQ
      have hcov : {R ∈ layerSet 𝒯 (v + (m + 1)) | R ⊂ Q} ⊆
          ⋃ C ∈ I, {R ∈ layerSet 𝒯 ((v + 1) + m) | R ⊂ C} := by
        rintro R ⟨hR_layer, hRQ⟩
        obtain ⟨C, hC_ch, hRC⟩ := exists_mem_dyadicChildren_of_ssubset h𝒟 h𝒯
          (h𝒯 (layerSet_subset 𝒯 v hQ)) (layerSet_subset 𝒯 (v + (m + 1)) hR_layer) hRQ
        have hC_layer : C ∈ layerSet 𝒯 (v + 1) :=
          (hch_eq.symm ▸ hC_ch : C ∈ {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q}).1
        have hRC_ne : R ≠ C := fun heq ↦ Set.disjoint_left.mp
          (disjoint_layerSet_of_ne 𝒯 (by omega : v + 1 ≠ v + (m + 1))) hC_layer (heq ▸ hR_layer)
        have hR_layer' : R ∈ layerSet 𝒯 ((v + 1) + m) := by
          rwa [show (v + 1) + m = v + (m + 1) by omega]
        exact Set.mem_biUnion (hCh_fin.mem_toFinset.mpr hC_ch)
          ⟨hR_layer', ssubset_of_subset_of_ne hRC hRC_ne⟩
      calc {R ∈ layerSet 𝒯 (v + (m + 1)) | R ⊂ Q}.encard
        _ ≤ (⋃ C ∈ I, {R ∈ layerSet 𝒯 ((v + 1) + m) | R ⊂ C}).encard :=
            Set.encard_le_encard hcov
        _ ≤ ∑ C ∈ I, {R ∈ layerSet 𝒯 ((v + 1) + m) | R ⊂ C}.encard :=
            encard_biUnion_finset_le I _
        _ ≤ ∑ _C ∈ I, ((N ^ m : ℕ) : ℕ∞) := by
            refine Finset.sum_le_sum fun C hCI ↦ ?_
            have hC_ch : C ∈ dyadicChildren 𝒯 Q := hCh_fin.mem_toFinset.mp hCI
            exact ih ((hch_eq.symm ▸ hC_ch : C ∈ {P ∈ layerSet 𝒯 (v + 1) | P ⊂ Q}).1)
        _ = (I.card : ℕ∞) * ((N ^ m : ℕ) : ℕ∞) := by simp
        _ ≤ (N : ℕ∞) * ((N ^ m : ℕ) : ℕ∞) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI_card) zero_le
        _ = ((N ^ (m + 1) : ℕ) : ℕ∞) := by rw [pow_succ', Nat.cast_mul]

/-- Modulo-`m` layer splitting preserves regularity as `(N ^ m)`-regularity on any scale-truncated
collection `𝒯 ⊆ scaleTruncatedSparse d 𝒟 K` for `1 ≤ m`. -/
theorem IsRegularSparse.layerModSub {d K N : ℕ}
    {𝒟 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    (h𝒯 : 𝒯 ⊆ Papers.arxiv_2109_01977.scaleTruncatedSparse d 𝒟 K)
    (hreg : IsRegularSparse N 𝒯) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    IsRegularSparse (N ^ m) (Papers.arxiv_2109_01977.layerModSub 𝒯 m j) := by
  rw [isRegularSparse_iff]
  intro Q hQ_mod
  obtain ⟨n, hQ⟩ := mem_layerModSub.mp hQ_mod
  exact (Set.encard_le_encard (dyadicChildren_layerModSub_subset h𝒟 h𝒯 hm hQ)).trans
    (encard_layerSet_add_ssubset_le h𝒟
      (h𝒯.trans (Papers.arxiv_2109_01977.scaleTruncatedSparse_subset d 𝒟 K)) hreg m hQ)

end LayerModSub

/-! ### 2. Step-Parameterized and Small-Sparsity Weighted Weak-Type Endpoints -/

section WeakTypeEndpoints

/-- Explicit structural constant governing `weakType_fractionalSparseOp_of_step` at threshold
`Λ₁ = 2 * m + 3`. -/
noncomputable def weakTypeStepConst (d m : ℕ) (α Λ₀ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (m : ℝ) + 3) * criticalLemmaConst d α Λ₀ (2 * (m : ℝ) + 3) +
    ENNReal.ofReal ((2 * (m : ℝ) + 3) ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
      (2 ^ (d + 3))

/-- Definitional unfolding of `weakTypeStepConst`. -/
theorem weakTypeStepConst_def (d m : ℕ) (α Λ₀ : ℝ) :
    weakTypeStepConst d m α Λ₀ =
      ENNReal.ofReal (2 * (m : ℝ) + 3) * criticalLemmaConst d α Λ₀ (2 * (m : ℝ) + 3) +
        ENNReal.ofReal ((2 * (m : ℝ) + 3) ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
          (2 ^ (d + 3)) := by rfl

/-- Strict positivity of `weakTypeStepConst d m α Λ₀`. -/
theorem weakTypeStepConst_pos (d m : ℕ) (α Λ₀ : ℝ) :
    0 < weakTypeStepConst d m α Λ₀ := by
  rw [weakTypeStepConst_def]
  refine lt_of_lt_of_le ?_ le_add_self
  have hc : 0 < (2 * (m : ℝ) + 3) ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α) :=
    mul_pos (mul_pos (by positivity) (cubeBallDomConst_pos d α))
      (Real.rpow_pos_of_pos (by norm_num) _)
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (pow_ne_zero _ two_ne_zero))

/-- Finiteness (`≠ ∞`) of `weakTypeStepConst d m α Λ₀`. -/
theorem weakTypeStepConst_ne_top (d m : ℕ) (α Λ₀ : ℝ) :
    weakTypeStepConst d m α Λ₀ ≠ ∞ := by
  rw [weakTypeStepConst_def, criticalLemmaConst_def]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩

/-- Explicit constant governing `weakType_fractionalSparseOp_of_small` at threshold `Λ₁ = 3`. -/
noncomputable def weakTypeSmallConst (d : ℕ) (α Λ₀ : ℝ) : ℝ≥0∞ :=
  3 * criticalLemmaConst d α Λ₀ 3 +
    ENNReal.ofReal (9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) * (2 ^ (d + 3))

/-- Definitional unfolding of `weakTypeSmallConst`. -/
theorem weakTypeSmallConst_def (d : ℕ) (α Λ₀ : ℝ) :
    weakTypeSmallConst d α Λ₀ =
      3 * criticalLemmaConst d α Λ₀ 3 +
        ENNReal.ofReal (9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
          (2 ^ (d + 3)) := by rfl

/-- Strict positivity of `weakTypeSmallConst d α Λ₀`. -/
theorem weakTypeSmallConst_pos (d : ℕ) (α Λ₀ : ℝ) :
    0 < weakTypeSmallConst d α Λ₀ := by
  rw [weakTypeSmallConst_def]
  refine lt_of_lt_of_le ?_ le_add_self
  have hc : 0 < 9 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α) :=
    mul_pos (mul_pos (by norm_num) (cubeBallDomConst_pos d α))
      (Real.rpow_pos_of_pos (by norm_num) _)
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (pow_ne_zero _ two_ne_zero))

/-- Finiteness (`≠ ∞`) of `weakTypeSmallConst d α Λ₀`. -/
theorem weakTypeSmallConst_ne_top (d : ℕ) (α Λ₀ : ℝ) :
    weakTypeSmallConst d α Λ₀ ≠ ∞ := by
  rw [weakTypeSmallConst_def, criticalLemmaConst_def]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩

private lemma tsum_mul_two_div_pow_succ (m : ℕ) {Λ₁ : ℝ} (hΛ₁ : 2 < Λ₁) :
    (∑' k : ℕ, ENNReal.ofReal (((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1))) =
      ENNReal.ofReal ((m : ℝ) * 2 / (Λ₁ - 2)) := by
  have hΛ₁_pos : 0 < Λ₁ := by linarith
  have hq0 : 0 ≤ 2 / Λ₁ := div_nonneg zero_le_two hΛ₁_pos.le
  have hq1 : 2 / Λ₁ < 1 := (div_lt_one hΛ₁_pos).mpr hΛ₁
  have hterm : ∀ k : ℕ,
      ((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1) = (m : ℝ) * (2 / Λ₁) * (2 / Λ₁) ^ k := by
    intro k; rw [mul_div_assoc, ← div_pow, pow_succ']; ring
  simp_rw [hterm]
  have hsum : HasSum (fun k : ℕ ↦ (m : ℝ) * (2 / Λ₁) * (2 / Λ₁) ^ k)
      ((m : ℝ) * (2 / Λ₁) * (1 - 2 / Λ₁)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((m : ℝ) * (2 / Λ₁))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq]
  congr 1
  have hne : Λ₁ - 2 ≠ 0 := sub_ne_zero.mpr hΛ₁.ne'
  field_simp [hΛ₁_pos.ne', hne]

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

/-- Unified threshold-`Λ₁` weak-type bound when `youngDoubleExpConst φ < ∞`, `Λ₀ ^ m ≤ 1 / 2`,
and `1 + m * 2 / (Λ₁ - 2) ≤ Λ₁`. -/
private lemma weakType_at_threshold_of_lt_top {d m : ℕ} {α ν Λ₀ Λ₁ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hm : 1 ≤ m) (hΛ₀m : Λ₀ ^ m ≤ 1 / 2)
    (hΛ₁ : 2 < Λ₁) (hsum_le : 1 + (m : ℝ) * 2 / (Λ₁ - 2) ≤ Λ₁)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    (hcφ : youngDoubleExpConst φ < ∞) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : LocallyIntegrable w volume) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ENNReal.ofReal Λ₁ *
        (volume.withDensity (fun x ↦ ‖w x‖ₑ))
          {x | ENNReal.ofReal Λ₁ < fractionalSparseOp d 𝒮 α ν g x} ≤
      (ENNReal.ofReal Λ₁ * criticalLemmaConst d α Λ₀ Λ₁ +
        ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
          (2 ^ (d + 3))) * youngDoubleExpConst φ *
        ∫⁻ y, g y *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
  have hΛ₁_gt1 : 1 < Λ₁ := by linarith
  have hΛ₁_pos : 0 < Λ₁ := by linarith
  have hw_meas : AEStronglyMeasurable w volume := hw.aestronglyMeasurable
  let w_μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun x ↦ ‖w x‖ₑ)
  let I : ℝ≥0∞ := ∫⁻ y, g y *
    MeasureTheory.fractionalMaximalFunction volume α (orliczMaximalFunction volume φ w) y ∂volume
  let t_max : ℝ≥0∞ := ENNReal.ofReal ((Λ₁ * cubeBallDomConst d α)⁻¹)
  let E_bad : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | t_max < MeasureTheory.fractionalMaximalFunction volume α g x}
  let 𝒮' : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {Q ∈ 𝒮 | fractionalCubeAvg d α g Q ≤ ENNReal.ofReal Λ₁⁻¹}
  have hE_bad_meas : MeasurableSet E_bad :=
    ((MeasureTheory.lowerSemicontinuous_fractionalMaximalFunction volume α g).isOpen_preimage
      t_max).measurableSet
  have hbad_bound : ENNReal.ofReal Λ₁ * w_μ E_bad ≤
      (ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) * (2 ^ (d + 3))) *
        youngDoubleExpConst φ * I := by
    have hmax := mul_withDensity_enorm_lt_fractionalMaximalFunction_le_orlicz α hφ hcφ hw_meas g
      t_max
    simp only [eNorm_eq_self] at hmax
    have hc_pos : 0 < cubeBallDomConst d α := cubeBallDomConst_pos d α
    have hΛ₁_eq : ENNReal.ofReal Λ₁ = ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α) * t_max := by
      dsimp only [t_max]; rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hc_pos.ne', hΛ₁_pos.ne']
    calc ENNReal.ofReal Λ₁ * w_μ E_bad
      _ = ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α) * (t_max * w_μ E_bad) := by
          rw [← mul_assoc, ← hΛ₁_eq]
      _ ≤ ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α) *
            (ENNReal.ofReal ((5 : ℝ) ^ ((d : ℝ) - α)) * (2 ^ (d + 3)) *
              youngDoubleExpConst φ * I) := mul_le_mul_of_nonneg_left hmax zero_le
      _ = (ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
            (2 ^ (d + 3))) * youngDoubleExpConst φ * I := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  let ε : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ENNReal.ofReal Λ₁ < fractionalSparseOp d 𝒮 α ν g x} \ E_bad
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
            _ = ENNReal.ofReal Λ₁⁻¹ := by
                dsimp only [t_max]; rw [← ENNReal.ofReal_mul hc_pos.le]
                congr 1; field_simp [hc_pos.ne', hΛ₁_pos.ne']⟩
        simp [term, hQ𝒮, hQ𝒮', hxQ]
    · have hnot' : Q ∉ 𝒮' := fun h ↦ hQ𝒮 h.1
      simp [hQ𝒮, hnot']
  have h𝒮'_sub : 𝒮' ⊆ 𝒮 := fun _ h ↦ h.1
  have h𝒮'_le : ∀ Q ∈ 𝒮', fractionalCubeAvg d α g Q ≤ ENNReal.ofReal Λ₁⁻¹ := fun _ h ↦ h.2
  let tailRatio : ℝ := (m : ℝ) * 2 / (Λ₁ - 2)
  have htail_nn : 0 ≤ tailRatio := by
    have : 0 < Λ₁ - 2 := sub_pos.mpr hΛ₁
    positivity
  have hε_R_bound : ∀ R : ℕ, w_μ (ε ∩ Metric.ball 0 (R : ℝ)) ≤
      criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I := fun R ↦ by
    let ε_R := ε ∩ Metric.ball 0 (R : ℝ)
    have hε_R_meas : MeasurableSet ε_R := hε_meas.inter measurableSet_ball
    have hε_R_fin : w_μ ε_R ≠ ∞ := by
      have hint_cb := (hw.integrableOn_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))).2
      refine ne_top_of_le_ne_top hint_cb.ne ?_
      rw [withDensity_apply _ hε_R_meas]
      exact lintegral_mono_set (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
    have hcheb : ENNReal.ofReal Λ₁ * w_μ ε_R ≤
        ∫⁻ x in ε_R, fractionalSparseOp d 𝒮' α ν g x * ‖w x‖ₑ ∂volume := by
      rw [withDensity_apply _ hε_R_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' hε_R_meas fun x hx ↦
        mul_le_mul_of_nonneg_right (by rw [← hop_eq_on_ε x hx.1]; exact hx.1.1.le) zero_le
    have hsum_slices : ∫⁻ x in ε_R, fractionalSparseOp d 𝒮' α ν g x * ‖w x‖ₑ ∂volume ≤
        ENNReal.ofReal tailRatio * w_μ ε_R +
          criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I := by
      have hpt_sub : ∀ x, fractionalSparseOp d 𝒮' α ν g x * ‖w x‖ₑ ≤
          ∑' k : ℕ, fractionalSparseOp d (sparseSlice d 𝒮' α g Λ₁ (k + 1)) α ν g x * ‖w x‖ₑ :=
        fun x ↦ (mul_le_mul_of_nonneg_right
          (fractionalSparseOp_le_tsum_sparseSlice_succ hν hΛ₁_gt1 h𝒮'_le x)
          zero_le).trans_eq ENNReal.tsum_mul_right.symm
      have haemeas_k : ∀ k : ℕ, AEMeasurable
          (fun x ↦ fractionalSparseOp d (sparseSlice d 𝒮' α g Λ₁ (k + 1)) α ν g x * ‖w x‖ₑ)
          (volume.restrict ε_R) := fun k ↦
        ((measurable_fractionalSparseOp h𝒟
          (((sparseSlice_subset d 𝒮' α g Λ₁ (k + 1)).trans h𝒮'_sub).trans hsp.subset)
          α ν g).aemeasurable.mul hw_meas.eNorm).restrict
      have htsum_bound : (∑' k : ℕ, ∫⁻ x in ε_R,
          fractionalSparseOp d (sparseSlice d 𝒮' α g Λ₁ (k + 1)) α ν g x * ‖w x‖ₑ ∂volume) ≤
          ∑' k : ℕ, (ENNReal.ofReal (((m : ℝ) * (2 ^ (k + 1) : ℝ)) / Λ₁ ^ (k + 1)) * w_μ ε_R +
            criticalLemmaConst d α Λ₀ Λ₁ *
              ENNReal.ofReal
                (1 / youngInv (complementaryYoung φ) ((2 : ℝ) ^ (2 ^ (k + 1)))) * I) :=
        tsum_le_tsum fun k ↦ by
          simpa [eNorm_eq_self, I] using lintegral_fractionalSparseOp_sparseSlice_step_le hα0 hαd h𝒟
            hsp h𝒮'_sub hφ hw_meas hΛ₁_gt1 hΛ₀m hν g hε_R_meas
      refine (lintegral_mono hpt_sub).trans ((lintegral_tsum haemeas_k).trans_le ?_)
      refine htsum_bound.trans_eq ?_
      rw [tsum_add, ENNReal.tsum_mul_right, tsum_mul_two_div_pow_succ m hΛ₁,
        ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← youngDoubleExpConst_def]
    have hrem_ge_one : 1 ≤ Λ₁ - tailRatio := by dsimp only [tailRatio]; linarith
    have habsorb : ENNReal.ofReal (Λ₁ - tailRatio) * w_μ ε_R +
        ENNReal.ofReal tailRatio * w_μ ε_R ≤
        criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I +
          ENNReal.ofReal tailRatio * w_μ ε_R := by
      calc ENNReal.ofReal (Λ₁ - tailRatio) * w_μ ε_R + ENNReal.ofReal tailRatio * w_μ ε_R
        _ = (ENNReal.ofReal (Λ₁ - tailRatio) + ENNReal.ofReal tailRatio) * w_μ ε_R := by
            rw [add_mul]
        _ = ENNReal.ofReal Λ₁ * w_μ ε_R := by
            rw [← ENNReal.ofReal_add (by linarith) htail_nn, sub_add_cancel]
        _ ≤ criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I +
              ENNReal.ofReal tailRatio * w_μ ε_R := by
            rw [add_comm (criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I)]
            exact hcheb.trans hsum_slices
    have hcancel := (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hε_R_fin)).mp habsorb
    calc w_μ ε_R
      _ = ENNReal.ofReal 1 * w_μ ε_R := by simp
      _ ≤ ENNReal.ofReal (Λ₁ - tailRatio) * w_μ ε_R :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrem_ge_one) zero_le
      _ ≤ criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I := hcancel
  have hε_bound : w_μ ε ≤ criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I := by
    have hcov : (⋃ R : ℕ, ε ∩ Metric.ball 0 (R : ℝ)) = ε := by
      refine le_antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) fun x hx ↦ ?_
      obtain ⟨R, hR⟩ := exists_nat_gt (dist x 0)
      exact Set.mem_iUnion.mpr ⟨R, hx, Metric.mem_ball.mpr hR⟩
    have hmono : Monotone fun R : ℕ ↦ ε ∩ Metric.ball 0 (R : ℝ) := fun _ _ hle ↦
      Set.inter_subset_inter_right ε (Metric.ball_subset_ball (Nat.cast_le.mpr hle))
    rw [← hcov, hmono.measure_iUnion]; exact iSup_le hε_R_bound
  have hset_cov : {x | ENNReal.ofReal Λ₁ < fractionalSparseOp d 𝒮 α ν g x} ⊆ ε ∪ E_bad :=
    fun x hx ↦ by by_cases h : x ∈ E_bad; exacts [.inr h, .inl ⟨hx, h⟩]
  calc ENNReal.ofReal Λ₁ * w_μ {x | ENNReal.ofReal Λ₁ < fractionalSparseOp d 𝒮 α ν g x}
    _ ≤ ENNReal.ofReal Λ₁ * w_μ ε + ENNReal.ofReal Λ₁ * w_μ E_bad :=
        (mul_le_mul_of_nonneg_left ((measure_mono hset_cov).trans (measure_union_le _ _))
          zero_le).trans_eq (mul_add _ _ _)
    _ ≤ ENNReal.ofReal Λ₁ * (criticalLemmaConst d α Λ₀ Λ₁ * youngDoubleExpConst φ * I) +
          (ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
            (2 ^ (d + 3))) * youngDoubleExpConst φ * I :=
        add_le_add (mul_le_mul_of_nonneg_left hε_bound zero_le) hbad_bound
    _ = (ENNReal.ofReal Λ₁ * criticalLemmaConst d α Λ₀ Λ₁ +
          ENNReal.ofReal (Λ₁ ^ 2 * cubeBallDomConst d α * (5 : ℝ) ^ ((d : ℝ) - α)) *
            (2 ^ (d + 3))) * youngDoubleExpConst φ * I := by ring

/-- Scaling reduction from threshold `ENNReal.ofReal Λ₁` (`0 < Λ₁`) to arbitrary `t : ℝ≥0∞`. -/
private lemma weakType_scale_from_threshold {d : ℕ} {α ν Λ₁ : ℝ}
    {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hν : 1 ≤ ν) (hΛ₁ : 0 < Λ₁) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : LocallyIntegrable w volume)
    {C : ℝ≥0∞} (hC : 0 < C)
    (hbase : youngDoubleExpConst φ < ∞ → ∀ g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      ENNReal.ofReal Λ₁ *
          (volume.withDensity (fun x ↦ ‖w x‖ₑ))
            {x | ENNReal.ofReal Λ₁ < fractionalSparseOp d 𝒮 α ν g x} ≤
        C * youngDoubleExpConst φ *
          ∫⁻ y, g y *
            MeasureTheory.fractionalMaximalFunction volume α
              (orliczMaximalFunction volume φ w) y ∂volume)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 α ν f x} ≤
      C * youngDoubleExpConst φ *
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
    let c : ℝ≥0∞ := ENNReal.ofReal Λ₁ / t
    have hc0 : c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr hΛ₁).ne', htt⟩
    have hct : c ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top ht0
    have hct_eq : c * t = ENNReal.ofReal Λ₁ := ENNReal.div_mul_cancel ht0 htt
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ c * ‖f y‖ₑ
    have hset_eq : {x | ENNReal.ofReal Λ₁ < fractionalSparseOp d 𝒮 α ν g x} =
        {x | t < fractionalSparseOp d 𝒮 α ν f x} := by
      ext x; simp only [mem_ofPred_eq, g]
      rw [fractionalSparseOp_const_mul_ennreal 𝒮 α hν_pos hct f x, ← hct_eq]
      exact ⟨fun hlt ↦ lt_of_not_ge fun hge ↦ hlt.not_ge (mul_le_mul_of_nonneg_left hge zero_le),
        fun hlt ↦ lt_of_not_ge fun hge ↦
          hlt.not_ge ((ENNReal.mul_le_mul_iff_right hc0 hct).mp hge)⟩
    have hg := hbase hcφ g
    have hrhs_eq : ∫⁻ y, g y *
        MeasureTheory.fractionalMaximalFunction volume α
          (orliczMaximalFunction volume φ w) y ∂volume =
        c * ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
      dsimp only [g]; simp_rw [mul_assoc]; exact lintegral_const_mul' _ _ hct
    rw [hset_eq, ← hct_eq, hrhs_eq] at hg
    refine (ENNReal.mul_le_mul_iff_right hc0 hct).mp ?_
    exact ((mul_assoc c t _).symm.trans_le hg).trans_eq (by ring)
  · exact weakType_of_youngDoubleExpConst_eq_top hν_pos hφ hcφ_top hw.aestronglyMeasurable f hC t

/-- **Step-parameterized weighted weak-type `(1, 1)` inequality**: if `0 ≤ α < d`, `𝒮` is
`Λ₀`-sparse in `𝒟`, `1 ≤ m` with `Λ₀ ^ m ≤ 1 / 2`, `1 ≤ ν`, `φ` is a superlinear Young function,
and `w` is locally integrable on `EuclideanSpace ℝ (Fin d)`, then for every `t : ℝ≥0∞`,
`t * w({x | t < 𝒜^𝒮_{α, ν} f(x)}) ≤ weakTypeStepConst d m α Λ₀ * c_φ * ∫ ‖f‖ₑ * M_α(M_φ w)`. -/
theorem weakType_fractionalSparseOp_of_step {d m : ℕ} {α ν Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hm : 1 ≤ m) (hΛ₀m : Λ₀ ^ m ≤ 1 / 2)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : LocallyIntegrable w volume)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 α ν f x} ≤
      weakTypeStepConst d m α Λ₀ * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
  let Λ₁ : ℝ := 2 * (m : ℝ) + 3
  have hΛ₁_gt2 : 2 < Λ₁ := by
    dsimp only [Λ₁]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsum_le : 1 + (m : ℝ) * 2 / (Λ₁ - 2) ≤ Λ₁ := by
    have hden_pos : 0 < 2 * (m : ℝ) + 1 := by positivity
    have hfrac_le : (m : ℝ) * 2 / (2 * (m : ℝ) + 1) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    dsimp only [Λ₁]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsub : 2 * (m : ℝ) + 3 - 2 = 2 * (m : ℝ) + 1 := by ring
    rw [hsub]; linarith
  refine weakType_scale_from_threshold (Λ₁ := Λ₁) hν (by linarith) hφ hw
    (weakTypeStepConst_pos d m α Λ₀) (fun hcφ g ↦ ?_) f t
  simpa only [weakTypeStepConst_def] using
    weakType_at_threshold_of_lt_top hα0 hαd h𝒟 hsp hm hΛ₀m hΛ₁_gt2 hsum_le hν hφ hcφ hw g

/-- **Endpoint weighted weak-type `(1, 1)` inequality in the small-sparsity regime (`Λ₀ ≤ 1 / 2`)**:
if `0 ≤ α < d`, `𝒮` is `Λ₀`-sparse in a dyadic grid `𝒟` with `Λ₀ ≤ 1 / 2`, `1 ≤ ν`, `φ` is a
superlinear Young function, and `w` is locally integrable on `EuclideanSpace ℝ (Fin d)`, then for
every `t : ℝ≥0∞`, `t * w({x | t < 𝒜^𝒮_{α, ν} f(x)}) ≤ C(d, α, Λ₀) * c_φ * ∫ ‖f‖ₑ * M_α(M_φ w)`.
-/
theorem weakType_fractionalSparseOp_of_small {d : ℕ} {α ν Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hΛ₀ : Λ₀ ≤ 1 / 2)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : LocallyIntegrable w volume)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 α ν f x} ≤
      weakTypeSmallConst d α Λ₀ * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
  refine weakType_scale_from_threshold hν (by norm_num : (0 : ℝ) < 3) hφ hw
    (weakTypeSmallConst_pos d α Λ₀) (fun hcφ g ↦ ?_) f t
  have hbase := weakType_at_threshold_of_lt_top (m := 1) (Λ₁ := 3) hα0 hαd h𝒟 hsp (le_refl 1)
    (by simpa using hΛ₀) (by norm_num) (by norm_num) hν hφ hcφ hw g
  simpa only [weakTypeSmallConst_def, ENNReal.ofReal_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num]
    using hbase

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
        weakTypeSmallConst 3 1 ((2 : ℝ) ^ (-(3 : ℤ))) *
          youngDoubleExpConst (fun s : ℝ ↦ s ^ 2) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume 1
              (orliczMaximalFunction volume (fun s : ℝ ↦ s ^ 2) (fun _ ↦ 1)) y ∂volume := by
  refine ⟨infinite_standardDyadicTower (by decide), youngDoubleExpConst_sq_lt_top, ?_⟩
  exact weakType_fractionalSparseOp_of_small (by norm_num) (by norm_num)
    (isDyadicGrid_standardDyadicGrid 3) (isSparseCollectionWith_standardDyadicTower (by decide))
    (by norm_num) hν isPaperYoungFunction_sq (locallyIntegrable_const 1) f t

end WeakTypeEndpoints

/-! ### 3. Unconditional Endpoint Weak-Type Estimate (Theorem 1.1) -/

section UnconditionalWeakType

/-- Whenever `Λ₀ ∈ (0, 1)`, some positive integer power `m ≥ 1` forces `Λ₀ ^ m ≤ 1 / 2`. -/
theorem exists_pow_le_half {Λ₀ : ℝ} (hΛ₀ : Λ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m : ℕ, 1 ≤ m ∧ Λ₀ ^ m ≤ 1 / 2 := by
  have hΛ_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one hΛ₀.1.le hΛ₀.2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hΛ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact ⟨max 1 M, le_max_left 1 M, (hM (max 1 M) (le_max_right 1 M)).le⟩

/-- Canonical step exponent `m ≥ 1` forcing `Λ₀ ^ m ≤ 1 / 2` for arbitrary `Λ₀ ∈ (0, 1)`. -/
noncomputable def sparsityHalfStep (Λ₀ : ℝ) : ℕ :=
  max 1 (sInf {m : ℕ | 1 ≤ m ∧ Λ₀ ^ m ≤ 1 / 2})

/-- Definitional unfolding of `sparsityHalfStep`. -/
theorem sparsityHalfStep_def (Λ₀ : ℝ) :
    sparsityHalfStep Λ₀ = max 1 (sInf {m : ℕ | 1 ≤ m ∧ Λ₀ ^ m ≤ 1 / 2}) := by rfl

/-- Unconditional lower bound `1 ≤ sparsityHalfStep Λ₀`. -/
theorem one_le_sparsityHalfStep (Λ₀ : ℝ) : 1 ≤ sparsityHalfStep Λ₀ :=
  le_max_left 1 _

private lemma sparsityHalfStep_spec {Λ₀ : ℝ} (hΛ₀ : Λ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ sparsityHalfStep Λ₀ ∧ Λ₀ ^ sparsityHalfStep Λ₀ ≤ 1 / 2 := by
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ Λ₀ ^ m ≤ 1 / 2}
  have hmem : sInf S ∈ S := Nat.sInf_mem (exists_pow_le_half hΛ₀)
  have heq : sparsityHalfStep Λ₀ = sInf S := max_eq_right hmem.1
  rwa [heq]

private lemma rpow_pow_comm_of_nonneg {x y : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    (x ^ m) ^ y = (x ^ y) ^ m := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [zero_pow (by omega), Real.zero_rpow hy0, zero_pow (by omega)]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, mul_comm,
      Real.rpow_mul hx_pos.le, Real.rpow_natCast]

/-- Whenever `0 ≤ α < d`, `Λ₀ ∈ (0, 1)`, and `(N : ℝ) ^ (α / d) * Λ₀ ^ (1 - α / d) < 1`, some
positive integer power `m ≥ 1` simultaneously forces `Λ₀ ^ m ≤ 1 / 2` and
`((N ^ m : ℕ) : ℝ) ^ (α / d) * (Λ₀ ^ m) ^ (1 - α / d) < 1 / 3`. -/
theorem exists_pow_le_half_and_contr_lt_third {d N : ℕ} {α Λ₀ : ℝ}
    (_hα0 : 0 ≤ α) (_hαd : α < (d : ℝ)) (hΛ₀ : Λ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ Λ₀ ^ m ≤ 1 / 2 ∧
      ((N ^ m : ℕ) : ℝ) ^ (α / (d : ℝ)) * (Λ₀ ^ m) ^ (1 - α / (d : ℝ)) < 1 / 3 := by
  let γ : ℝ := (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ))
  have hγ_nonneg : 0 ≤ γ :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg hΛ₀.1.le _)
  have hΛ_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one hΛ₀.1.le hΛ₀.2
  have hγ_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one hγ_nonneg hcontr
  obtain ⟨M₁, hM₁⟩ := (Filter.eventually_atTop.mp
    (hΛ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  obtain ⟨M₂, hM₂⟩ := (Filter.eventually_atTop.mp
    (hγ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))))
  let m : ℕ := max 1 (max M₁ M₂)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmM₁ : M₁ ≤ m := (le_max_left M₁ M₂).trans (le_max_right 1 _)
  have hmM₂ : M₂ ≤ m := (le_max_right M₁ M₂).trans (le_max_right 1 _)
  refine ⟨m, hm1, (hM₁ m hmM₁).le, ?_⟩
  have hpow_eq : ((N ^ m : ℕ) : ℝ) ^ (α / (d : ℝ)) * (Λ₀ ^ m) ^ (1 - α / (d : ℝ)) = γ ^ m := by
    rw [Nat.cast_pow, rpow_pow_comm_of_nonneg (Nat.cast_nonneg N) hm1,
      rpow_pow_comm_of_nonneg hΛ₀.1.le hm1, ← mul_pow]
  rw [hpow_eq]
  exact hM₂ m hmM₂

/-- Canonical modulo-splitting step count `m ≥ 1` driving `Λ₀ ^ m ≤ 1 / 2` and
`(N ^ m) ^ (α / d) * (Λ₀ ^ m) ^ (1 - α / d) < 1 / 3` across the contractive regime. -/
noncomputable def weakTypeStep (d N : ℕ) (α Λ₀ : ℝ) : ℕ :=
  max 1 (sInf {m : ℕ | 1 ≤ m ∧ Λ₀ ^ m ≤ 1 / 2 ∧
    ((N ^ m : ℕ) : ℝ) ^ (α / (d : ℝ)) * (Λ₀ ^ m) ^ (1 - α / (d : ℝ)) < 1 / 3})

/-- Definitional unfolding of `weakTypeStep`. -/
theorem weakTypeStep_def (d N : ℕ) (α Λ₀ : ℝ) :
    weakTypeStep d N α Λ₀ =
      max 1 (sInf {m : ℕ | 1 ≤ m ∧ Λ₀ ^ m ≤ 1 / 2 ∧
        ((N ^ m : ℕ) : ℝ) ^ (α / (d : ℝ)) * (Λ₀ ^ m) ^ (1 - α / (d : ℝ)) < 1 / 3}) := by rfl

/-- Unconditional lower bound `1 ≤ weakTypeStep d N α Λ₀`. -/
theorem one_le_weakTypeStep (d N : ℕ) (α Λ₀ : ℝ) :
    1 ≤ weakTypeStep d N α Λ₀ :=
  le_max_left 1 _

/-- Scale-free structural constant governing `weakType_fractionalSparseOp` and
`weakType_fractionalSparseOp_of_isSparseCollection`, depending only on `d, α, Λ₀`. -/
noncomputable def weakTypeConst (d : ℕ) (α Λ₀ : ℝ) : ℝ≥0∞ :=
  weakTypeStepConst d (sparsityHalfStep Λ₀) α Λ₀

/-- Definitional unfolding of `weakTypeConst`. -/
theorem weakTypeConst_def (d : ℕ) (α Λ₀ : ℝ) :
    weakTypeConst d α Λ₀ = weakTypeStepConst d (sparsityHalfStep Λ₀) α Λ₀ := by rfl

/-- Unconditional strict positivity of `weakTypeConst d α Λ₀`. -/
theorem weakTypeConst_pos (d : ℕ) (α Λ₀ : ℝ) : 0 < weakTypeConst d α Λ₀ :=
  weakTypeStepConst_pos d (sparsityHalfStep Λ₀) α Λ₀

/-- Unconditional finiteness (`≠ ∞`) of `weakTypeConst d α Λ₀`. -/
theorem weakTypeConst_ne_top (d : ℕ) (α Λ₀ : ℝ) : weakTypeConst d α Λ₀ ≠ ∞ :=
  weakTypeStepConst_ne_top d (sparsityHalfStep Λ₀) α Λ₀

/-- **Unconditional weighted weak-type `(1, 1)` inequality for arbitrary sparse families**:
without any `N`-regularity or contractive hypothesis, if `0 ≤ α < d`, `𝒮` is `Λ₀`-sparse in a
dyadic grid `𝒟` with `Λ₀ ∈ (0, 1)`, `1 ≤ ν`, `φ` is a superlinear Young function, and `w` is
locally integrable on `EuclideanSpace ℝ (Fin d)`, then for every `f` and `t : ℝ≥0∞`,
`t * w({x | t < 𝒜^𝒮_{α, ν} f(x)}) ≤ weakTypeConst d α Λ₀ * c_φ * ∫ ‖f‖ₑ * M_α(M_φ w)`. -/
theorem weakType_fractionalSparseOp_of_isSparseCollection {d : ℕ} {α ν Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : LocallyIntegrable w volume)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 α ν f x} ≤
      weakTypeConst d α Λ₀ * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume := by
  obtain ⟨hm1, hΛm⟩ := sparsityHalfStep_spec hsp.mem_Ioo
  exact weakType_fractionalSparseOp_of_step hα0 hαd h𝒟 hsp hm1 hΛm hν hφ hw f t

/-- **Theorem 1.1 (`arXiv:2109.01977`): unconditional endpoint weighted weak-type `(1, 1)`
inequality**: for all `0 ≤ α < d`, every `N`-regular `Λ₀`-sparse collection `𝒮` in a dyadic grid
`𝒟` (`Λ₀ ∈ (0, 1)`), every `1 ≤ ν`, every superlinear Young function `φ`, and every locally
integrable weight `w` on `EuclideanSpace ℝ (Fin d)`,
`t * w({x | t < 𝒜^𝒮_{α, ν} f(x)}) ≤ weakTypeConst d α Λ₀ * c_φ * ∫ ‖f‖ₑ * M_α(M_φ w)`. -/
theorem weakType_fractionalSparseOp {d N : ℕ} {α ν Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (_hreg : IsRegularSparse N 𝒮)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : LocallyIntegrable w volume)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 α ν f x} ≤
      weakTypeConst d α Λ₀ * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume α
            (orliczMaximalFunction volume φ w) y ∂volume :=
  weakType_fractionalSparseOp_of_isSparseCollection hα0 hαd h𝒟 hsp hν hφ hw f t

/-- **Unconditional non-fractional (`α = 0`) endpoint weak-type inequality**: specialization of
`weakType_fractionalSparseOp` to `α = 0` in positive dimension `1 ≤ d`. -/
theorem weakType_fractionalSparseOp_alpha_zero {d N : ℕ} {ν Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hd : 1 ≤ d) (h𝒟 : IsDyadicGrid d 𝒟)
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hreg : IsRegularSparse N 𝒮)
    (hν : 1 ≤ ν) {φ : ℝ → ℝ} (hφ : IsPaperYoungFunction φ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : LocallyIntegrable w volume)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * (volume.withDensity (fun x ↦ ‖w x‖ₑ)) {x | t < fractionalSparseOp d 𝒮 0 ν f x} ≤
      weakTypeConst d 0 Λ₀ * youngDoubleExpConst φ *
        ∫⁻ y, ‖f y‖ₑ *
          MeasureTheory.fractionalMaximalFunction volume 0
            (orliczMaximalFunction volume φ w) y ∂volume :=
  weakType_fractionalSparseOp le_rfl (Nat.cast_pos.mpr hd) h𝒟 hsp hreg hν hφ hw f t

end UnconditionalWeakType

/-! ### 4. Multi-Branching Fractional Intended-Domain Benchmark (`quinaryCantorSparse`) -/

section QuinaryCantorBenchmark

/-- Five distinct binary child-offset vectors in `{0, 1} ^ 3` defining the quinary Cantor branching
rule inside `standardDyadicGrid 3`. -/
@[expose] def quinaryDigitFn : Fin 5 → Fin 3 → ℤ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ => 0
  | 2, 1 => 1
  | 2, _ => 0
  | 3, 2 => 1
  | 3, _ => 0
  | 4, 0 => 1
  | 4, 1 => 1
  | 4, _ => 0

private lemma quinaryDigitFn_bounds (k : Fin 5) (i : Fin 3) :
    0 ≤ quinaryDigitFn k i ∧ quinaryDigitFn k i < 2 := by
  fin_cases k <;> fin_cases i <;> simp [quinaryDigitFn]

private lemma injective_quinaryDigitFn : Function.Injective quinaryDigitFn := by
  intro k₁ k₂ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all [quinaryDigitFn]

/-- Recursive index predicate characterizing the `5 ^ n` admissible integer coordinate vectors at
scale `-n` of the quinary Cantor tree in `[0, 1) ^ 3`. -/
@[expose] def isQuinaryCube : ℕ → (Fin 3 → ℤ) → Prop
  | 0, m => m = 0
  | n + 1, m => isQuinaryCube n (fun i ↦ m i / 2) ∧ (fun i ↦ m i % 2) ∈ Set.range quinaryDigitFn

private lemma isQuinaryCube_zero : isQuinaryCube 0 0 := by simp [isQuinaryCube]

private lemma isQuinaryCube_zero_vec : ∀ n : ℕ, isQuinaryCube n 0
  | 0 => isQuinaryCube_zero
  | n + 1 =>
    ⟨by change isQuinaryCube n 0; exact isQuinaryCube_zero_vec n,
      ⟨0, by ext i; fin_cases i <;> rfl⟩⟩

/-- The infinite `5`-regular `(5 / 8)`-sparse quinary Cantor cube collection in
`standardDyadicGrid 3` on `EuclideanSpace ℝ (Fin 3)`. -/
def quinaryCantorSparse : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  {Q | ∃ (n : ℕ) (m : Fin 3 → ℤ), isQuinaryCube n m ∧ Q = standardDyadicCube 3 (-(n : ℤ)) m}

/-- Definitional unfolding of `quinaryCantorSparse`. -/
theorem quinaryCantorSparse_def :
    quinaryCantorSparse =
      {Q | ∃ (n : ℕ) (m : Fin 3 → ℤ),
        isQuinaryCube n m ∧ Q = standardDyadicCube 3 (-(n : ℤ)) m} := by rfl

/-- `quinaryCantorSparse` is countably infinite. -/
theorem infinite_quinaryCantorSparse : quinaryCantorSparse.Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ standardDyadicCube 3 (-(n : ℤ)) 0)
    (fun n₁ n₂ h ↦ by
      have hs := congrArg (dyadicScale 3) h
      simp only [dyadicScale_standardDyadicCube (by decide : 1 ≤ 3)] at hs
      omega)
    fun n ↦ ⟨n, 0, isQuinaryCube_zero_vec n, rfl⟩

private lemma standardDyadicCube_pred_subset_iff {d : ℕ} (k : ℤ) (m m' : Fin d → ℤ) :
    standardDyadicCube d (k - 1) m' ⊆ standardDyadicCube d k m ↔
      (fun i ↦ m' i / 2) = m := by
  refine ⟨fun hsub ↦ ?_, fun hdiv x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty (k - 1) m'
    have hy' : WithLp.toLp 2 y ∈ standardDyadicCube d (k - 1) m' :=
      mem_standardDyadicCube.mpr hy
    have hx_sub : WithLp.toLp 2 y ∈ standardDyadicCube d k m := hsub hy'
    have hidx_k : TauCeti.dyadicIndex k y = m :=
      TauCeti.mem_dyadicCube.mp (mem_standardDyadicCube.mp hx_sub)
    have hidx_pred : TauCeti.dyadicIndex (k - 1) y = m' := TauCeti.mem_dyadicCube.mp hy
    have hstep := TauCeti.dyadicIndex_add_one (k - 1) y
    rw [show k - 1 + 1 = k by omega, hidx_k, hidx_pred] at hstep
    exact hstep.symm
  · rw [mem_standardDyadicCube, TauCeti.mem_dyadicCube]
    have hx' : TauCeti.dyadicIndex (k - 1) (WithLp.ofLp x) = m' :=
      TauCeti.mem_dyadicCube.mp (mem_standardDyadicCube.mp hx)
    have hstep := TauCeti.dyadicIndex_add_one (k - 1) (WithLp.ofLp x)
    rwa [show k - 1 + 1 = k by omega, hx', hdiv] at hstep

private lemma quinaryChild_mem {n : ℕ} {m : Fin 3 → ℤ} (hm : isQuinaryCube n m) (k : Fin 5) :
    isQuinaryCube (n + 1) (fun i ↦ 2 * m i + quinaryDigitFn k i) := by
  refine ⟨?_, ⟨k, ?_⟩⟩
  · have hdiv : (fun i : Fin 3 ↦ (2 * m i + quinaryDigitFn k i) / 2) = m := by
      ext i
      obtain ⟨h0, h2⟩ := quinaryDigitFn_bounds k i
      omega
    rwa [hdiv]
  · ext i
    obtain ⟨h0, h2⟩ := quinaryDigitFn_bounds k i
    dsimp only
    omega

private lemma quinaryChild_ssubset (n : ℕ) (m : Fin 3 → ℤ) (k : Fin 5) :
    standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i) ⊂
      standardDyadicCube 3 (-(n : ℤ)) m := by
  have hsub : standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i) ⊆
      standardDyadicCube 3 (-(n : ℤ)) m := by
    rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega, standardDyadicCube_pred_subset_iff]
    ext i
    obtain ⟨h0, h2⟩ := quinaryDigitFn_bounds k i
    omega
  refine ssubset_of_subset_of_ne hsub fun heq ↦ ?_
  have hsc := congrArg (dyadicScale 3) heq
  simp only [dyadicScale_standardDyadicCube (by decide : 1 ≤ 3)] at hsc
  omega

private lemma exists_quinaryChild_subset (n : ℕ) (m : Fin 3 → ℤ) :
    ∀ (t l : ℕ) (m' : Fin 3 → ℤ),
      l = (n + 1) + t → isQuinaryCube l m' →
      standardDyadicCube 3 (-(l : ℤ)) m' ⊆ standardDyadicCube 3 (-(n : ℤ)) m →
      ∃ k : Fin 5, standardDyadicCube 3 (-(l : ℤ)) m' ⊆
        standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i) := by
  intro t
  induction t with
  | zero =>
    intro l m' hl hm' hsub
    subst hl
    simp only [Nat.add_zero] at hm' hsub ⊢
    obtain ⟨_, ⟨k, hk⟩⟩ := hm'
    have hdiv : (fun i ↦ m' i / 2) = m := by
      rwa [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega,
        standardDyadicCube_pred_subset_iff] at hsub
    refine ⟨k, ?_⟩
    have hm'_eq : m' = fun i ↦ 2 * m i + quinaryDigitFn k i := by
      ext i
      have hdi := congrFun hdiv i
      have hmi := congrFun hk i
      omega
    rw [hm'_eq]
  | succ t ih =>
    intro l m' hl hm' hsub
    let l₀ : ℕ := (n + 1) + t
    have hl_eq : l = l₀ + 1 := by omega
    subst hl_eq
    have hm'₀ : isQuinaryCube l₀ (fun i ↦ m' i / 2) := hm'.1
    let P := standardDyadicCube 3 (-((l₀ + 1 : ℕ) : ℤ)) m'
    let P₀ := standardDyadicCube 3 (-(l₀ : ℤ)) (fun i ↦ m' i / 2)
    have hPP₀ : P ⊆ P₀ := by
      dsimp only [P, P₀]
      rw [show -((l₀ + 1 : ℕ) : ℤ) = -(l₀ : ℤ) - 1 by omega, standardDyadicCube_pred_subset_iff]
    have hGrid := isDyadicGrid_standardDyadicGrid 3
    have hP₀_grid : P₀ ∈ standardDyadicGrid 3 := standardDyadicCube_mem_standardDyadicGrid 3 _ _
    have hQ_grid : standardDyadicCube 3 (-(n : ℤ)) m ∈ standardDyadicGrid 3 :=
      standardDyadicCube_mem_standardDyadicGrid 3 _ _
    have hP₀Q : P₀ ⊆ standardDyadicCube 3 (-(n : ℤ)) m := by
      rcases hGrid.subset_or_subset_or_disjoint hP₀_grid hQ_grid with h1 | h2 | hdisj
      · exact h1
      · exfalso
        rcases eq_or_ssubset_of_subset h2 with heq | hssub
        · have hsc := congrArg (dyadicScale 3) heq
          simp only [P₀, dyadicScale_standardDyadicCube (by decide : 1 ≤ 3)] at hsc
          omega
        · have hsc := hGrid.dyadicScale_strictMono hQ_grid hP₀_grid hssub
          simp only [P₀, dyadicScale_standardDyadicCube (by decide : 1 ≤ 3)] at hsc
          omega
      · exfalso
        obtain ⟨x, hxP⟩ := hGrid.nonempty (standardDyadicCube_mem_standardDyadicGrid 3 _ _)
        exact Set.disjoint_left.mp hdisj (hPP₀ hxP) (hsub hxP)
    obtain ⟨k, hk_sub⟩ := ih l₀ (fun i ↦ m' i / 2) rfl hm'₀ hP₀Q
    exact ⟨k, hPP₀.trans hk_sub⟩

private lemma biUnion_properDyadicSubcubes_quinary_eq {n : ℕ} {m : Fin 3 → ℤ}
    (hm : isQuinaryCube n m) :
    (⋃ P ∈ properDyadicSubcubes quinaryCantorSparse (standardDyadicCube 3 (-(n : ℤ)) m), P) =
      ⋃ k : Fin 5,
        standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i) := by
  let Q := standardDyadicCube 3 (-(n : ℤ)) m
  let child : Fin 5 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i)
  refine le_antisymm ?_ ?_
  · refine Set.iUnion₂_subset ?_
    rintro P hP
    obtain ⟨⟨l, m', hm', rfl⟩, hPQ⟩ := mem_properDyadicSubcubes.mp hP
    have hlt_sc := (isDyadicGrid_standardDyadicGrid 3).dyadicScale_strictMono
      (standardDyadicCube_mem_standardDyadicGrid 3 _ _)
      (standardDyadicCube_mem_standardDyadicGrid 3 _ _) hPQ
    simp only [dyadicScale_standardDyadicCube (by decide : 1 ≤ 3)] at hlt_sc
    obtain ⟨k, hk⟩ := exists_quinaryChild_subset n m (l - (n + 1)) l m' (by omega) hm' hPQ.subset
    exact hk.trans (Set.subset_iUnion child k)
  · refine Set.iUnion_subset fun k ↦ ?_
    have hmem : child k ∈ properDyadicSubcubes quinaryCantorSparse Q :=
      mem_properDyadicSubcubes.mpr
        ⟨⟨n + 1, _, quinaryChild_mem hm k, rfl⟩, quinaryChild_ssubset n m k⟩
    exact Set.subset_biUnion_of_mem (u := id) hmem

private lemma dyadicChildren_quinary_eq_range {n : ℕ} {m : Fin 3 → ℤ} (hm : isQuinaryCube n m) :
    dyadicChildren quinaryCantorSparse (standardDyadicCube 3 (-(n : ℤ)) m) =
      Set.range (fun k : Fin 5 ↦
        standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i)) := by
  let Q := standardDyadicCube 3 (-(n : ℤ)) m
  let child : Fin 5 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i)
  have hGrid := isDyadicGrid_standardDyadicGrid 3
  refine le_antisymm ?_ ?_
  · rintro P hP
    obtain ⟨⟨l, m', hm', rfl⟩, hPQ, hmax⟩ := mem_dyadicChildren.mp hP
    have hlt_sc := hGrid.dyadicScale_strictMono
      (standardDyadicCube_mem_standardDyadicGrid 3 _ _)
      (standardDyadicCube_mem_standardDyadicGrid 3 _ _) hPQ
    simp only [dyadicScale_standardDyadicCube (by decide : 1 ≤ 3)] at hlt_sc
    obtain ⟨k, hk⟩ := exists_quinaryChild_subset n m (l - (n + 1)) l m' (by omega) hm' hPQ.subset
    have hck_mem : child k ∈ quinaryCantorSparse := ⟨n + 1, _, quinaryChild_mem hm k, rfl⟩
    exact ⟨k, (hmax (child k) hck_mem hk (quinaryChild_ssubset n m k)).symm⟩
  · rintro _ ⟨k, rfl⟩
    rw [mem_dyadicChildren]
    refine ⟨⟨n + 1, _, quinaryChild_mem hm k, rfl⟩, quinaryChild_ssubset n m k, ?_⟩
    rintro R ⟨l, m', hm', rfl⟩ hckR hRQ
    rcases eq_or_ssubset_of_subset hckR with heq | hssub
    · exact heq
    · exfalso
      have hsc₁ := hGrid.dyadicScale_strictMono
        (standardDyadicCube_mem_standardDyadicGrid 3 _ _)
        (standardDyadicCube_mem_standardDyadicGrid 3 _ _) hssub
      have hsc₂ := hGrid.dyadicScale_strictMono
        (standardDyadicCube_mem_standardDyadicGrid 3 _ _)
        (standardDyadicCube_mem_standardDyadicGrid 3 _ _) hRQ
      simp only [dyadicScale_standardDyadicCube (by decide : 1 ≤ 3)] at hsc₁ hsc₂
      omega

private lemma volume_biUnion_properDyadicSubcubes_quinary_eq {n : ℕ} {m : Fin 3 → ℤ}
    (hm : isQuinaryCube n m) :
    volume (⋃ P ∈ properDyadicSubcubes quinaryCantorSparse (standardDyadicCube 3 (-(n : ℤ)) m), P) =
      ENNReal.ofReal (5 / 8) * volume (standardDyadicCube 3 (-(n : ℤ)) m) := by
  let child : Fin 5 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i)
  have hdisj : Pairwise (Disjoint on child) := by
    intro k₁ k₂ hne
    have hvec_ne : (fun i ↦ 2 * m i + quinaryDigitFn k₁ i) ≠
        (fun i ↦ 2 * m i + quinaryDigitFn k₂ i) := by
      intro heq
      apply hne (injective_quinaryDigitFn ?_)
      ext i
      have hi := congrFun heq i
      omega
    exact disjoint_standardDyadicCube hvec_ne
  rw [biUnion_properDyadicSubcubes_quinary_eq hm,
    measure_iUnion hdisj fun k ↦ (isDyadicGrid_standardDyadicGrid 3).measurableSet
      (standardDyadicCube_mem_standardDyadicGrid 3 _ _),
    tsum_fintype]
  simp only [child, volume_standardDyadicCube, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega, zpow_sub_one₀ two_ne_zero]
    ring
  rw [h2]
  ring

/-- `quinaryCantorSparse` is `(5 / 8)`-sparse in `standardDyadicGrid 3`. -/
theorem isSparseCollectionWith_quinaryCantorSparse :
    IsSparseCollectionWith 3 (standardDyadicGrid 3) quinaryCantorSparse (5 / 8) := by
  have hsub : quinaryCantorSparse ⊆ standardDyadicGrid 3 := by
    rintro Q ⟨n, m, _, rfl⟩
    exact standardDyadicCube_mem_standardDyadicGrid 3 _ _
  rw [isSparseCollectionWith_iff]
  refine ⟨hsub, by norm_num, ?_⟩
  rintro Q ⟨n, m, hm, rfl⟩
  rw [properDyadicSubcubes_inter_eq hsub, volume_biUnion_properDyadicSubcubes_quinary_eq hm]

/-- Sharpness of `5 / 8`-sparsity on `quinaryCantorSparse`: `quinaryCantorSparse` is not
`Λ'`-sparse for any `Λ' < 5 / 8` (in particular, never for `Λ' ≤ 1 / 2`). -/
theorem not_isSparseCollectionWith_quinaryCantorSparse_of_lt {Λ' : ℝ} (hΛ' : Λ' < 5 / 8) :
    ¬ IsSparseCollectionWith 3 (standardDyadicGrid 3) quinaryCantorSparse Λ' := by
  intro hsp
  have hQ : standardDyadicCube 3 0 0 ∈ quinaryCantorSparse := ⟨0, 0, isQuinaryCube_zero, rfl⟩
  have hle := hsp.volume_biUnion_properDyadicSubcubes_le hQ
  have hvol_eq :=
    volume_biUnion_properDyadicSubcubes_quinary_eq (n := 0) (m := 0) isQuinaryCube_zero
  simp only [Nat.cast_zero, neg_zero] at hvol_eq
  rw [hvol_eq] at hle
  simp only [volume_standardDyadicCube, zpow_zero, one_pow, ENNReal.ofReal_one, mul_one] at hle
  have h58 : (5 / 8 : ℝ) ≤ Λ' := (ENNReal.ofReal_le_ofReal_iff hsp.pos.le).mp hle
  linarith

/-- `quinaryCantorSparse` is `5`-regular sparse. -/
theorem isRegularSparse_quinaryCantorSparse :
    IsRegularSparse 5 quinaryCantorSparse := by
  rw [isRegularSparse_iff]
  rintro Q ⟨n, m, hm, rfl⟩
  rw [dyadicChildren_quinary_eq_range hm]
  let child : Fin 5 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ standardDyadicCube 3 (-((n + 1 : ℕ) : ℤ)) (fun i ↦ 2 * m i + quinaryDigitFn k i)
  have hcov : Set.range child ⊆ ↑(Finset.univ.image child) := fun _ ⟨k, hk⟩ ↦
    hk ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem child (Finset.mem_univ k))
  calc (Set.range child).encard
    _ ≤ (↑(Finset.univ.image child) : Set (Set (EuclideanSpace ℝ (Fin 3)))).encard :=
        Set.encard_le_encard hcov
    _ = ((Finset.univ.image child).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((Finset.univ : Finset (Fin 5)).card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = (5 : ℕ∞) := by simp

/-- Sharpness of `5`-regularity on `quinaryCantorSparse`: every cube in `quinaryCantorSparse` has
exactly `5` immediate children, so `quinaryCantorSparse` is not `4`-regular. -/
theorem not_isRegularSparse_four_quinaryCantorSparse :
    ¬ IsRegularSparse 4 quinaryCantorSparse := by
  intro hreg
  have hQ : standardDyadicCube 3 0 0 ∈ quinaryCantorSparse := ⟨0, 0, isQuinaryCube_zero, rfl⟩
  have hle := hreg.encard_dyadicChildren_le hQ
  have hch_eq := dyadicChildren_quinary_eq_range (n := 0) (m := 0) isQuinaryCube_zero
  simp only [Nat.cast_zero, neg_zero] at hch_eq
  rw [hch_eq] at hle
  let child : Fin 5 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ standardDyadicCube 3 (-((0 + 1 : ℕ) : ℤ)) (fun i ↦ 2 * (0 : Fin 3 → ℤ) i +
      quinaryDigitFn k i)
  have hinj : Function.Injective child := by
    intro k₁ k₂ heq
    by_contra hne
    have hvec_ne : (fun i ↦ 2 * (0 : Fin 3 → ℤ) i + quinaryDigitFn k₁ i) ≠
        (fun i ↦ 2 * (0 : Fin 3 → ℤ) i + quinaryDigitFn k₂ i) := by
      intro hv
      apply hne (injective_quinaryDigitFn ?_)
      ext i
      simpa using congrFun hv i
    have hdisj : Disjoint (child k₁) (child k₂) :=
      disjoint_standardDyadicCube hvec_ne
    rw [heq, disjoint_self] at hdisj
    exact ((isDyadicGrid_standardDyadicGrid 3).nonempty
      (standardDyadicCube_mem_standardDyadicGrid 3 _ _)).ne_empty hdisj
  have hcard : (Set.range child).encard = (5 : ℕ∞) := by
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  change (Set.range child).encard ≤ (4 : ℕ∞) at hle
  rw [hcard] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

private lemma quinary_contractive_bounds :
    1 / 3 < (5 : ℝ) ^ ((1 / 2 : ℝ) / (3 : ℝ)) * (5 / 8 : ℝ) ^ (1 - (1 / 2 : ℝ) / (3 : ℝ)) ∧
      (5 : ℝ) ^ ((1 / 2 : ℝ) / (3 : ℝ)) * (5 / 8 : ℝ) ^ (1 - (1 / 2 : ℝ) / (3 : ℝ)) < 1 := by
  let γ : ℝ := (5 : ℝ) ^ ((1 / 2 : ℝ) / (3 : ℝ)) * (5 / 8 : ℝ) ^ (1 - (1 / 2 : ℝ) / (3 : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hγ6 : γ ^ (6 : ℕ) = 15625 / 32768 := by
    dsimp only [γ]
    rw [mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ _) 6, ← Real.rpow_natCast ((5 / 8 : ℝ) ^ _) 6,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    rw [show ((1 / 2 : ℝ) / (3 : ℝ)) * ((6 : ℕ) : ℝ) = 1 by norm_num,
      show (1 - (1 / 2 : ℝ) / (3 : ℝ)) * ((6 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_one, Real.rpow_natCast]
    norm_num
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hp := pow_le_pow_left₀ hγ_pos.le hle 6
    rw [hγ6] at hp
    norm_num at hp
  · by_contra! hge
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hge 6
    rw [hγ6] at hp
    norm_num at hp

/-- Intended-domain multi-branching non-vacuity benchmark: on `EuclideanSpace ℝ (Fin 3)` at
strictly fractional order `α = 1 / 2`, the infinite `5`-regular `(5 / 8)`-sparse collection
`quinaryCantorSparse` violates `Λ₀ ≤ 1 / 2` (no `Λ' ≤ 1 / 2` is admissible, forcing
`2 ≤ sparsityHalfStep (5 / 8)`), produces a strictly positive operator value on the unit-cube
indicator at the origin, and satisfies the full weighted weak-type `(1, 1)` inequality with
quadratic Young profile `φ(s) = s ^ 2` and non-integrable locally integrable weight `w ≡ 1`. -/
theorem weakType_quinaryCantorSparse_dim3_benchmark {ν : ℝ} (hν : 1 ≤ ν)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin 3) → F) (t : ℝ≥0∞) :
    quinaryCantorSparse.Infinite ∧
      (¬ ∃ Λ' ≤ 1 / 2, IsSparseCollectionWith 3 (standardDyadicGrid 3) quinaryCantorSparse Λ') ∧
      ¬ IsRegularSparse 4 quinaryCantorSparse ∧
      1 / 3 < (5 : ℝ) ^ ((1 / 2 : ℝ) / (3 : ℝ)) * (5 / 8 : ℝ) ^ (1 - (1 / 2 : ℝ) / (3 : ℝ)) ∧
      2 ≤ sparsityHalfStep (5 / 8) ∧
      0 < fractionalSparseOp 3 quinaryCantorSparse (1 / 2) ν
        ((standardDyadicCube 3 0 0).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) 0 ∧
      youngDoubleExpConst (fun s : ℝ ↦ s ^ 2) < ∞ ∧
      t * (volume.withDensity (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ‖(1 : ℝ)‖ₑ))
          {x | t < fractionalSparseOp 3 quinaryCantorSparse (1 / 2) ν f x} ≤
        weakTypeConst 3 (1 / 2) (5 / 8) *
          youngDoubleExpConst (fun s : ℝ ↦ s ^ 2) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume (1 / 2)
              (orliczMaximalFunction volume (fun s : ℝ ↦ s ^ 2) (fun _ ↦ 1)) y ∂volume := by
  obtain ⟨hgt_third, _hlt_one⟩ := quinary_contractive_bounds
  have hstep_ge : 2 ≤ sparsityHalfStep (5 / 8) := by
    obtain ⟨hm1, hΛm⟩ := sparsityHalfStep_spec (Λ₀ := 5 / 8) (by norm_num)
    by_contra! hlt2
    have hm_eq : sparsityHalfStep (5 / 8) = 1 := by omega
    rw [hm_eq, pow_one] at hΛm
    norm_num at hΛm
  have hop_pos : 0 < fractionalSparseOp 3 quinaryCantorSparse (1 / 2) ν
      ((standardDyadicCube 3 0 0).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) 0 := by
    let Q₀ := standardDyadicCube 3 0 0
    have hQ₀ : Q₀ ∈ quinaryCantorSparse := ⟨0, 0, isQuinaryCube_zero, rfl⟩
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q₀ := by
      rw [mem_standardDyadicCube, TauCeti.mem_dyadicCube]
      ext i
      simp
    have hvol_Q₀ : volume Q₀ = 1 := by simp [Q₀]
    have havg_one : fractionalCubeAvg 3 (1 / 2)
        (Q₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) Q₀ = 1 := by
      rw [fractionalCubeAvg_def, hvol_Q₀, ENNReal.one_rpow, one_mul]
      have hmeas_Q₀ : MeasurableSet Q₀ :=
        (isDyadicGrid_standardDyadicGrid 3).measurableSet
          (standardDyadicCube_mem_standardDyadicGrid 3 0 0)
      have hind_eq : ∀ x ∈ Q₀, ‖Q₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ₑ = 1 :=
        fun x hx ↦ by simp [Set.indicator_of_mem hx]
      rw [setLIntegral_congr_fun hmeas_Q₀ hind_eq, setLIntegral_one, hvol_Q₀]
    have hν_pos : 0 < ν := zero_lt_one.trans_le hν
    have hone_le : (1 : ℝ≥0∞) ≤ fractionalSparseOp 3 quinaryCantorSparse (1 / 2) ν
        (Q₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) 0 := by
      have hsub : {Q₀} ⊆ quinaryCantorSparse := Set.singleton_subset_iff.mpr hQ₀
      refine le_trans ?_ (fractionalSparseOp_mono_set hsub hν_pos.le _ 0)
      rw [fractionalSparseOp_def, tsum_singleton Q₀
        (fun Q : Set (EuclideanSpace ℝ (Fin 3)) ↦
          fractionalCubeAvg 3 (1 / 2)
            (Q₀.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) Q ^ ν * Q.indicator 1 0),
        havg_one, ENNReal.one_rpow, Set.indicator_of_mem h0_mem, Pi.one_apply, mul_one,
        ENNReal.one_rpow]
    exact zero_lt_one.trans_le hone_le
  refine ⟨infinite_quinaryCantorSparse,
    fun ⟨Λ', hΛ'le, hsp'⟩ ↦
      not_isSparseCollectionWith_quinaryCantorSparse_of_lt (by linarith) hsp',
    not_isRegularSparse_four_quinaryCantorSparse, hgt_third, hstep_ge, hop_pos,
    youngDoubleExpConst_sq_lt_top, ?_⟩
  exact weakType_fractionalSparseOp (by norm_num) (by norm_num)
    (isDyadicGrid_standardDyadicGrid 3) isSparseCollectionWith_quinaryCantorSparse
    isRegularSparse_quinaryCantorSparse hν isPaperYoungFunction_sq
    (locallyIntegrable_const 1) f t

end QuinaryCantorBenchmark

end Papers.arxiv_2109_01977
