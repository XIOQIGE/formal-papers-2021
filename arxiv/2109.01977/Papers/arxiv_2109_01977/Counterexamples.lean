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

public import Papers.arxiv_2109_01977.LayerDecomposition

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Counterexamples on Canonical Euclidean Dyadic Grids (Part I: Tower & Four-Child)

This module constructs the first two explicit counterexamples under standard Lean axioms on
`EuclideanSpace ℝ (Fin 2)` equipped with Lebesgue `volume` and `standardDyadicGrid 2`, satisfying
every standing hypothesis of `arXiv:2109.01977v1` (`IsDyadicGrid`, `IsSparseCollectionWith`,
`IsRegularSparse`, `0 ≤ α < d`, and `Integrable` / `HasCompactSupport` test functions), and
provides shared 2D dyadic helper lemmas for `CantorCounterexample.lean`:

1. **Unbounded layer depth without scale truncation** (`towerAnnulus`, `towerCounterFn`,
   `layerSet_sparseSlice_towerCounterFn_eq`, `errata_layerSet_nonempty_beyond_bounds`): on the
   `1`-regular, `(1 / 4)`-sparse origin dyadic tower `standardDyadicTower 2` with `d = 2`, `α = 1`,
   `Λ₁ = 3`, and `k = 1`, a nonnegative compactly supported integrable function `towerCounterFn`
   makes every layer `layerSet (sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1) v`
   nonempty (`= {standardDyadicCube 2 (1 - v) 0}` for all `v : ℕ`), in particular at
   `v = 4 ^ (1 + 1) + 1` and `v = 3 ^ (1 + 2) + 1`.
2. **Necessity of the `N ^ (α / d)` Hölder factor in the remainder lower bound**
   (`fourChildSparse`, `fourChildFn`, `errata_fourChild_remainder_lower_bound_false`): on a
   `4`-regular, `(1 / 16)`-sparse collection `fourChildSparse` in `standardDyadicGrid 2` with
   `d = 2`, `α = 1`, `Λ₁ = 3`, and `k = 1` satisfying `3 > 2`,
   `(1 / 3) * ∑' n, 2 ^ (n + 1) / 3 ^ (n + 1) < 1`, and `3 * (1 / 16) ^ (1 - 1 / 2) < 1`, the
   dense remainder `layerRem` of the top cube `fourChildQ` carries zero integral of `fourChildFn`,
   whereas `(1 - 3 * (1 / 16) ^ (1 - 1 / 2)) * ⟨fourChildFn⟩_{1, fourChildQ} > 0`.

## Main declarations

* `Papers.arxiv_2109_01977.towerAnnulus`, `Papers.arxiv_2109_01977.towerCounterFn`,
  `Papers.arxiv_2109_01977.integrable_towerCounterFn`,
  `Papers.arxiv_2109_01977.sparseSlice_towerCounterFn_eq`,
  `Papers.arxiv_2109_01977.layerSet_sparseSlice_towerCounterFn_eq`,
  `Papers.arxiv_2109_01977.nonempty_layerSet_sparseSlice_towerCounterFn`,
  `Papers.arxiv_2109_01977.errata_layerSet_nonempty_beyond_bounds`.
* `Papers.arxiv_2109_01977.fourChildQ`, `Papers.arxiv_2109_01977.fourChildP`,
  `Papers.arxiv_2109_01977.fourChildSparse`, `Papers.arxiv_2109_01977.fourChildFn`,
  `Papers.arxiv_2109_01977.isSparseCollectionWith_fourChildSparse`,
  `Papers.arxiv_2109_01977.isRegularSparse_fourChildSparse`,
  `Papers.arxiv_2109_01977.fourChild_eq33_conditions`,
  `Papers.arxiv_2109_01977.errata_fourChild_remainder_lower_bound_false`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.01977v1`), Section 3:
* Lines 252 and 272 (finite layer termination claim on un-truncated slices `𝒮_k`).
* Lines 288–293 and 315–316 (remainder fractional average lower bound and parameter inequality
  Eq. (3.3)).

## Formalization notes

* In `arXiv:2109.01977v1`, Section 3 (`main.tex` lines 252 and 272), the proof writes
  `𝒮_{k, v} = ∅` for `v > 4 ^ (k + 1)` and truncates the layer sum at `v = Λ₁ ^ (k + 2)` directly
  on `𝒮_k` without first truncating dyadic scales: `errata_layerSet_nonempty_beyond_bounds` shows
  that every layer `v : ℕ` can be nonempty for a compactly supported `L¹` function, which is
  repaired in `LayerDecomposition.lean` by working on `scaleTruncatedSparse` and passing `K → ∞`
  via monotone convergence.
* In `arXiv:2109.01977v1`, Section 3 (`main.tex` lines 290–292 and Eq. (3.3) on lines 315–316),
  applying Hölder's inequality with exponent `1 - α / d` across `Ch_{𝒮}(Q)` of cardinality `≤ N`
  picks up the factor `N ^ (α / d)`, which is omitted in the displayed inequality:
  `errata_fourChild_remainder_lower_bound_false` exhibits a `4`-regular `(1 / 16)`-sparse family
  satisfying Eq. (3.3) where the literal remainder bound fails (`0` on the left vs positive on the
  right).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2109_01977

/-! ### Shared Two-Dimensional Dyadic Helpers -/

private lemma enorm_real_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖x‖ₑ = ENNReal.ofReal x :=
  Real.eNorm_eq_ofReal hx

private lemma standardDyadicCube_zero_subset_two {j k : ℤ} (hjk : j ≤ k) :
    standardDyadicCube 2 j 0 ⊆ standardDyadicCube 2 k 0 := by
  intro x hx
  rw [mem_standardDyadicCube, TauCeti.mem_dyadicCube]
  have h0_mem : (0 : Fin 2 → ℝ) ∈ TauCeti.dyadicCube j 0 := by
    rw [TauCeti.mem_dyadicCube]; ext i; simp
  have h0_idx : TauCeti.dyadicIndex k (0 : Fin 2 → ℝ) = 0 := by ext i; simp
  rw [← h0_idx, ← TauCeti.mem_dyadicCube]
  exact TauCeti.dyadicCube_subset_dyadicCube hjk h0_mem (mem_standardDyadicCube.mp hx)

private lemma volume_standardDyadicCube_two_rpow_half_sub_one (k : ℤ) (m : Fin 2 → ℤ) :
    volume (standardDyadicCube 2 k m) ^ ((1 : ℝ) / 2 - 1) =
      ENNReal.ofReal ((2 : ℝ) ^ (-k)) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hrpow : ENNReal.ofReal (((2 : ℝ) ^ k) ^ 2) ^ ((1 : ℝ) / 2 - 1) =
      ENNReal.ofReal ((((2 : ℝ) ^ k) ^ 2) ^ ((1 : ℝ) / 2 - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (pow_pos h2k 2)]
  rw [volume_standardDyadicCube, hrpow]
  congr 1
  rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul h2k.le]
  have hexp : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2 - 1) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, ← zpow_neg]

/-- Volume ratio `(volume Q₁ / volume Q₂) ^ (1 - 1 / 2)` for two standard dyadic cubes in `ℝ²`
equals `2 ^ (k₁ - k₂)`. -/
theorem volume_div_standardDyadicCube_two_rpow (k₁ k₂ : ℤ) (m₁ m₂ : Fin 2 → ℤ) :
    (volume (standardDyadicCube 2 k₁ m₁) / volume (standardDyadicCube 2 k₂ m₂)) ^
      (1 - (1 : ℝ) / 2) = ENNReal.ofReal ((2 : ℝ) ^ (k₁ - k₂)) := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos two_pos k₁
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k₂ := zpow_pos two_pos k₂
  rw [volume_standardDyadicCube, volume_standardDyadicCube,
    ← ENNReal.ofReal_div_of_pos (pow_pos h2 2), ← div_pow, ← zpow_sub₀ two_ne_zero]
  have hsub : (0 : ℝ) < (2 : ℝ) ^ (k₁ - k₂) := zpow_pos two_pos _
  have hrpow : ENNReal.ofReal (((2 : ℝ) ^ (k₁ - k₂)) ^ 2) ^ (1 - (1 : ℝ) / 2) =
      ENNReal.ofReal ((((2 : ℝ) ^ (k₁ - k₂)) ^ 2) ^ (1 - (1 : ℝ) / 2)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (pow_pos hsub 2)]
  rw [hrpow]
  congr 1
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (k₁ - k₂)) 2, ← Real.rpow_mul hsub.le]
  have hexp : ((2 : ℕ) : ℝ) * (1 - (1 : ℝ) / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-! ### 1. Infinite Layer Depth on `standardDyadicTower 2` -/

section TowerLayerCounterexample

/-- The `n`-th dyadic origin annulus
`standardDyadicCube 2 (-n) 0 \ standardDyadicCube 2 (-(n + 1)) 0` inside `[0, 1)²`. -/
def towerAnnulus (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  standardDyadicCube 2 (-(n : ℤ)) 0 \ standardDyadicCube 2 (-((n + 1 : ℕ) : ℤ)) 0

/-- Definitional unfolding of `towerAnnulus`. -/
theorem towerAnnulus_def (n : ℕ) :
    towerAnnulus n =
      standardDyadicCube 2 (-(n : ℤ)) 0 \ standardDyadicCube 2 (-((n + 1 : ℕ) : ℤ)) 0 := by rfl

private lemma measurableSet_towerAnnulus (n : ℕ) : MeasurableSet (towerAnnulus n) := by
  have hGrid := isDyadicGrid_standardDyadicGrid 2
  exact (hGrid.measurableSet (standardDyadicCube_mem_standardDyadicGrid 2 _ 0)).diff
    (hGrid.measurableSet (standardDyadicCube_mem_standardDyadicGrid 2 _ 0))

private lemma towerAnnulus_subset (n : ℕ) :
    towerAnnulus n ⊆ standardDyadicCube 2 (-(n : ℤ)) 0 := Set.sdiff_subset

private lemma disjoint_towerAnnulus {m n : ℕ} (hne : m ≠ n) :
    Disjoint (towerAnnulus m) (towerAnnulus n) := by
  wlog hlt : m < n generalizing m n
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun x hxm hxn ↦ hxm.2 ?_
  exact standardDyadicCube_zero_subset_two (by omega : -(n : ℤ) ≤ -((m + 1 : ℕ) : ℤ)) hxn.1

private lemma volume_towerAnnulus (n : ℕ) :
    volume (towerAnnulus n) = ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := by
  have hGrid := isDyadicGrid_standardDyadicGrid 2
  have hsub : standardDyadicCube 2 (-((n + 1 : ℕ) : ℤ)) 0 ⊆
      standardDyadicCube 2 (-(n : ℤ)) 0 :=
    standardDyadicCube_zero_subset_two (by omega)
  have hmeas : MeasurableSet (standardDyadicCube 2 (-((n + 1 : ℕ) : ℤ)) 0) :=
    hGrid.measurableSet (standardDyadicCube_mem_standardDyadicGrid 2 _ 0)
  have hfin : volume (standardDyadicCube 2 (-((n + 1 : ℕ) : ℤ)) 0) ≠ ∞ :=
    hGrid.volume_ne_top (standardDyadicCube_mem_standardDyadicGrid 2 _ 0)
  rw [towerAnnulus_def, measure_sdiff hsub hmeas.nullMeasurableSet hfin, volume_standardDyadicCube,
    volume_standardDyadicCube, ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  have hpow : ∀ k : ℕ, (((2 : ℝ) ^ (-(k : ℤ))) ^ 2) = (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow, ← pow_mul, mul_comm, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_pow]
  rw [hpow n, hpow (n + 1), pow_succ]
  ring

/-- Nonnegative compactly supported test function on `EuclideanSpace ℝ (Fin 2)` taking value
`(2 / 9) * 2 ^ n` on each dyadic annulus `towerAnnulus n`, so that every origin cube
`standardDyadicCube 2 (-n) 0` (`n : ℕ`) has `1`-fractional average `1 / 3`. -/
noncomputable def towerCounterFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' n : ℕ, (towerAnnulus n).indicator (fun _ ↦ (2 / 9 : ℝ) * (2 : ℝ) ^ n) x

/-- Definitional unfolding of `towerCounterFn`. -/
theorem towerCounterFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    towerCounterFn x =
      ∑' n : ℕ, (towerAnnulus n).indicator (fun _ ↦ (2 / 9 : ℝ) * (2 : ℝ) ^ n) x := by rfl

/-- The origin dyadic tower `standardDyadicTower 2` is `(1 / 4)`-sparse in
`standardDyadicGrid 2`. -/
theorem isSparseCollectionWith_standardDyadicTower_two :
    IsSparseCollectionWith 2 (standardDyadicGrid 2) (standardDyadicTower 2) (1 / 4) := by
  convert isSparseCollectionWith_standardDyadicTower (d := 2) (by decide) using 1
  norm_num

private lemma towerCounterFn_eq_of_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ towerAnnulus n) :
    towerCounterFn x = (2 / 9 : ℝ) * (2 : ℝ) ^ n := by
  rw [towerCounterFn_def, tsum_eq_single n]
  · exact Set.indicator_of_mem hx _
  · intro m hmn
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_towerAnnulus hmn.symm) hx) _

private lemma towerCounterFn_eq_zero_of_forall_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ n : ℕ, x ∉ towerAnnulus n) :
    towerCounterFn x = 0 := by
  rw [towerCounterFn_def]
  simp [Set.indicator_of_notMem (hx _)]

/-- `towerCounterFn` is pointwise nonnegative on `EuclideanSpace ℝ (Fin 2)`. -/
theorem towerCounterFn_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ towerCounterFn x := by
  by_cases hx : ∃ n : ℕ, x ∈ towerAnnulus n
  · obtain ⟨n, hxn⟩ := hx
    rw [towerCounterFn_eq_of_mem hxn]
    positivity
  · push Not at hx
    rw [towerCounterFn_eq_zero_of_forall_notMem hx]

private lemma enorm_towerCounterFn_eq_tsum (x : EuclideanSpace ℝ (Fin 2)) :
    ‖towerCounterFn x‖ₑ =
      ∑' n : ℕ, (towerAnnulus n).indicator
        (fun _ ↦ ENNReal.ofReal ((2 / 9 : ℝ) * (2 : ℝ) ^ n)) x := by
  by_cases hx : ∃ n : ℕ, x ∈ towerAnnulus n
  · obtain ⟨n, hxn⟩ := hx
    rw [towerCounterFn_eq_of_mem hxn, enorm_real_of_nonneg (by positivity),
      tsum_eq_single n (f := fun m : ℕ ↦
        (towerAnnulus m).indicator (fun _ ↦ ENNReal.ofReal ((2 / 9 : ℝ) * (2 : ℝ) ^ m)) x)]
    · exact (Set.indicator_of_mem hxn (fun _ ↦ ENNReal.ofReal ((2 / 9 : ℝ) * (2 : ℝ) ^ n))).symm
    · intro m hmn
      exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_towerAnnulus hmn.symm) hxn) _
  · push Not at hx
    rw [towerCounterFn_eq_zero_of_forall_notMem hx]
    simp [Set.indicator_of_notMem (hx _)]

private lemma measurable_towerCounterFn : Measurable towerCounterFn := by
  refine measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ n ∈ Finset.range N,
      (towerAnnulus n).indicator (fun _ ↦ (2 / 9 : ℝ) * (2 : ℝ) ^ n) x)
    (fun N ↦ Finset.measurable_sum _ fun n _ ↦
      measurable_const.indicator (measurableSet_towerAnnulus n))
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : ∃ n : ℕ, x ∈ towerAnnulus n
  · obtain ⟨n₀, hxn₀⟩ := hx
    rw [towerCounterFn_eq_of_mem hxn₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n₀] with N hN
    symm
    rw [Finset.sum_eq_single n₀]
    · exact Set.indicator_of_mem hxn₀ _
    · intro m _ hmn
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_towerAnnulus hmn.symm) hxn₀) _
    · intro hn₀
      exact absurd (Finset.mem_range.mpr hN) hn₀
  · push Not at hx
    rw [towerCounterFn_eq_zero_of_forall_notMem hx]
    simp [Set.indicator_of_notMem (hx _)]

/-- `towerCounterFn` has compact support in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasCompactSupport_towerCounterFn : HasCompactSupport towerCounterFn := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 2) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hxQ0 : x ∈ standardDyadicCube 2 0 0 := by
    by_contra hx0
    refine hx (towerCounterFn_eq_zero_of_forall_notMem fun n hxn ↦ hx0 ?_)
    exact standardDyadicCube_zero_subset_two (by omega : -(n : ℤ) ≤ 0) hxn.1
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdist := TauCeti.dist_toLp_lt_of_mem_dyadicCube (mem_standardDyadicCube.mp hxQ0)
    (show (0 : Fin 2 → ℝ) ∈ TauCeti.dyadicCube 0 0 by rw [TauCeti.mem_dyadicCube]; ext i; simp)
  have htoLp_x : (WithLp.toLp 2 (WithLp.ofLp x) : EuclideanSpace ℝ (Fin 2)) = x := rfl
  have htoLp_0 : (WithLp.toLp 2 (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
  rw [htoLp_x, htoLp_0, Fintype.card_fin, dist_zero_right] at hdist
  have hsqrt : (2 : ℝ) ^ (0 : ℤ) * Real.sqrt 2 ≤ 2 := by
    rw [zpow_zero, one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact hdist.le.trans hsqrt

private lemma lintegral_towerAnnulus_term (n : ℕ) :
    ENNReal.ofReal ((2 / 9 : ℝ) * (2 : ℝ) ^ n) * volume (towerAnnulus n) =
      ENNReal.ofReal ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  rw [volume_towerAnnulus n, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hmul : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  calc (2 / 9 : ℝ) * (2 : ℝ) ^ n * ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n)
    _ = (2 / 9 : ℝ) * (3 / 4 : ℝ) * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) := by ring
    _ = (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [hmul]; ring

private lemma lintegral_enorm_towerCounterFn_neg (k : ℕ) :
    ∫⁻ x in standardDyadicCube 2 (-(k : ℤ)) 0, ‖towerCounterFn x‖ₑ ∂volume =
      ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) := by
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun n ↦ (towerAnnulus n).indicator (fun _ ↦ ENNReal.ofReal ((2 / 9 : ℝ) * (2 : ℝ) ^ n))
  have hg_meas : ∀ n, Measurable (g n) :=
    fun n ↦ measurable_const.indicator (measurableSet_towerAnnulus n)
  simp_rw [enorm_towerCounterFn_eq_tsum]
  rw [lintegral_tsum fun n ↦ (hg_meas n).aemeasurable]
  have hterm : ∀ n : ℕ,
      ∫⁻ x in standardDyadicCube 2 (-(k : ℤ)) 0, g n x ∂volume =
        if k ≤ n then ENNReal.ofReal ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ n) else 0 := fun n ↦ by
    dsimp only [g]
    rw [setLIntegral_indicator (measurableSet_towerAnnulus n), lintegral_const,
      Measure.restrict_apply_univ]
    split_ifs with hkn
    · have hinter : towerAnnulus n ∩ standardDyadicCube 2 (-(k : ℤ)) 0 = towerAnnulus n :=
        Set.inter_eq_left.mpr ((towerAnnulus_subset n).trans
          (standardDyadicCube_zero_subset_two (by omega)))
      rw [hinter, lintegral_towerAnnulus_term n]
    · have hdisj : Disjoint (towerAnnulus n) (standardDyadicCube 2 (-(k : ℤ)) 0) :=
        Set.disjoint_left.mpr fun x hxn hxk ↦ hxn.2
          (standardDyadicCube_zero_subset_two (by omega : -(k : ℤ) ≤ -((n + 1 : ℕ) : ℤ)) hxk)
      rw [hdisj.inter_eq, measure_empty, mul_zero]
  simp_rw [hterm]
  let f : ℕ → ℝ≥0∞ := fun n ↦
    if k ≤ n then ENNReal.ofReal ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ n) else 0
  have hsplit : (∑' n : ℕ, f n) = (∑ i ∈ Finset.range k, f i) + ∑' j : ℕ, f (j + k) :=
    ((CompleteLattice.summable (f := fun j : ℕ ↦ f (j + k))).sum_add_tsum_nat_add').symm
  have hsum0 : (∑ i ∈ Finset.range k, f i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hlt : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [f, hlt]
  have htail : (∑' j : ℕ, f (j + k)) = ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    have hsimp : (fun j : ℕ ↦ f (j + k)) =
        fun j : ℕ ↦ ENNReal.ofReal (((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ j) := by
      ext j
      have hle : k ≤ j + k := Nat.le_add_left k j
      simp only [f, hle, ↓reduceIte]
      congr 1
      rw [pow_add]
      ring
    rw [hsimp]
    have hsumm : Summable (fun j : ℕ ↦ ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1
    ring
  rw [hsplit, hsum0, zero_add, htail]

/-- `towerCounterFn` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_towerCounterFn : Integrable towerCounterFn volume := by
  refine ⟨measurable_towerCounterFn.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ x, ‖towerCounterFn x‖ₑ ∂volume =
      ∫⁻ x in standardDyadicCube 2 0 0, ‖towerCounterFn x‖ₑ ∂volume := by
    have hmeasQ0 : MeasurableSet (standardDyadicCube 2 0 0) :=
      (isDyadicGrid_standardDyadicGrid 2).measurableSet
        (standardDyadicCube_mem_standardDyadicGrid 2 0 0)
    rw [← setLIntegral_univ, ← Set.union_compl_self (standardDyadicCube 2 0 0),
      lintegral_union hmeasQ0.compl disjoint_compl_right]
    have hcompl0 : ∫⁻ x in (standardDyadicCube 2 0 0)ᶜ, ‖towerCounterFn x‖ₑ ∂volume = 0 := by
      refine (setLIntegral_congr_fun hmeasQ0.compl fun x hx ↦ ?_).trans lintegral_zero
      have hfn0 : towerCounterFn x = 0 :=
        towerCounterFn_eq_zero_of_forall_notMem fun n hxn ↦
          hx (standardDyadicCube_zero_subset_two (by omega : -(n : ℤ) ≤ 0) hxn.1)
      simp [hfn0]
    rw [hcompl0, add_zero]
  rw [heq]
  simpa using (lintegral_enorm_towerCounterFn_neg 0).trans_lt ENNReal.ofReal_lt_top

/-- `towerCounterFn` is locally integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyIntegrable_towerCounterFn : LocallyIntegrable towerCounterFn volume :=
  integrable_towerCounterFn.locallyIntegrable

/-- Every nonpositive-scale cube `standardDyadicCube 2 (-n) 0` (`n : ℕ`) in `standardDyadicTower 2`
has `1`-fractional average `1 / 3` with respect to `towerCounterFn`. -/
theorem fractionalCubeAvg_towerCounterFn_neg (n : ℕ) :
    fractionalCubeAvg 2 1 towerCounterFn (standardDyadicCube 2 (-(n : ℤ)) 0) =
      ENNReal.ofReal (1 / 3) := by
  rw [fractionalCubeAvg_def, Nat.cast_ofNat, volume_standardDyadicCube_two_rpow_half_sub_one,
    lintegral_enorm_towerCounterFn_neg n, neg_neg, zpow_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hmul : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ n * ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n)
    _ = (1 / 3 : ℝ) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by ring
    _ = 1 / 3 := by rw [hmul, mul_one]

/-- Every positive-scale cube `standardDyadicCube 2 (j + 1) 0` (`j : ℕ`) in `standardDyadicTower 2`
has `1`-fractional average `(1 / 3) * 2 ^ (-(j + 1))` with respect to `towerCounterFn`. -/
theorem fractionalCubeAvg_towerCounterFn_pos (j : ℕ) :
    fractionalCubeAvg 2 1 towerCounterFn (standardDyadicCube 2 ((j : ℤ) + 1) 0) =
      ENNReal.ofReal ((1 / 3 : ℝ) * (2 : ℝ) ^ (-((j : ℤ) + 1))) := by
  have hmeasQ0 : MeasurableSet (standardDyadicCube 2 0 0) :=
    (isDyadicGrid_standardDyadicGrid 2).measurableSet
      (standardDyadicCube_mem_standardDyadicGrid 2 0 0)
  have hsub : standardDyadicCube 2 0 0 ⊆ standardDyadicCube 2 ((j : ℤ) + 1) 0 :=
    standardDyadicCube_zero_subset_two (by omega)
  have hlint : ∫⁻ x in standardDyadicCube 2 ((j : ℤ) + 1) 0, ‖towerCounterFn x‖ₑ ∂volume =
      ENNReal.ofReal (1 / 3) := by
    rw [← sdiff_union_of_subset hsub, lintegral_union hmeasQ0 disjoint_sdiff_self_left]
    have hsdiff : ∫⁻ x in standardDyadicCube 2 ((j : ℤ) + 1) 0 \ standardDyadicCube 2 0 0,
        ‖towerCounterFn x‖ₑ ∂volume = 0 := by
      have hmeas_diff :
          MeasurableSet (standardDyadicCube 2 ((j : ℤ) + 1) 0 \ standardDyadicCube 2 0 0) :=
        ((isDyadicGrid_standardDyadicGrid 2).measurableSet
          (standardDyadicCube_mem_standardDyadicGrid 2 _ 0)).diff hmeasQ0
      refine (setLIntegral_congr_fun hmeas_diff fun x hx ↦ ?_).trans lintegral_zero
      have hfn0 : towerCounterFn x = 0 :=
        towerCounterFn_eq_zero_of_forall_notMem fun n hxn ↦
          hx.2 (standardDyadicCube_zero_subset_two (by omega : -(n : ℤ) ≤ 0) hxn.1)
      simp [hfn0]
    rw [hsdiff, zero_add]
    simpa using lintegral_enorm_towerCounterFn_neg 0
  rw [fractionalCubeAvg_def, Nat.cast_ofNat, volume_standardDyadicCube_two_rpow_half_sub_one,
    hlint, ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma mem_standardDyadicTower_two {Q : Set (EuclideanSpace ℝ (Fin 2))} :
    Q ∈ standardDyadicTower 2 ↔ ∃ k : ℤ, Q = standardDyadicCube 2 k 0 := Iff.rfl

private lemma sparseSlice_towerCounterFn_eq_le_one :
    sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1 =
      {Q | ∃ k : ℤ, k ≤ 1 ∧ Q = standardDyadicCube 2 k 0} := by
  ext Q
  simp only [mem_sparseSlice, mem_standardDyadicTower_two, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, rfl⟩, hlo, hhi⟩
    refine ⟨k, ?_, rfl⟩
    by_contra hk_gt
    have hk2 : 2 ≤ k := by omega
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have hj1 : 1 ≤ j := by omega
    rw [fractionalCubeAvg_towerCounterFn_pos j] at hlo
    have hlt_real : (3 : ℝ) ^ (-((1 : ℕ) : ℤ) - 1) < (1 / 3 : ℝ) * (2 : ℝ) ^ (-((j : ℤ) + 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlo
    have hpow_le : (2 : ℝ) ^ (-((j : ℤ) + 1)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have h19 : (3 : ℝ) ^ (-((1 : ℕ) : ℤ) - 1) = 1 / 9 := by norm_num
    have h22 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h19] at hlt_real
    rw [h22] at hpow_le
    linarith
  · rintro ⟨k, hk1, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    have h19 : (3 : ℝ) ^ (-((1 : ℕ) : ℤ) - 1) = 1 / 9 := by norm_num
    have h13 : (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 3 := by norm_num
    rw [h19, h13]
    rcases le_or_gt k 0 with hk0 | hk_pos
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
      rw [fractionalCubeAvg_towerCounterFn_neg n]
      exact ⟨ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num), le_rfl⟩
    · have hk_eq : k = ((0 : ℕ) : ℤ) + 1 := by omega
      rw [hk_eq, fractionalCubeAvg_towerCounterFn_pos 0]
      have hval : (1 / 3 : ℝ) * (2 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)) = 1 / 6 := by norm_num
      rw [hval]
      exact ⟨ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num),
        ENNReal.ofReal_le_ofReal (by norm_num)⟩

/-- Explicit characterization of the level slice
`sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1`: it consists of
`standardDyadicCube 2 1 0` together with all cubes `standardDyadicCube 2 (-n) 0` (`n : ℕ`). -/
theorem sparseSlice_towerCounterFn_eq :
    sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1 =
      {standardDyadicCube 2 1 0} ∪ {Q | ∃ n : ℕ, Q = standardDyadicCube 2 (-(n : ℤ)) 0} := by
  rw [sparseSlice_towerCounterFn_eq_le_one]
  ext Q
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk1, rfl⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk0
    · exact .inl rfl
    · exact .inr ⟨(-k).toNat, congrArg (fun z ↦ standardDyadicCube 2 z 0) (by omega)⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨1, le_rfl, rfl⟩
    · exact ⟨-(n : ℤ), by omega, rfl⟩

/-- Exact layer decomposition of `sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1`: for
every `v : ℕ`, the `v`-th layer is the singleton `{standardDyadicCube 2 (1 - v) 0}`. -/
theorem layerSet_sparseSlice_towerCounterFn_eq (v : ℕ) :
    layerSet (sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1) v =
      {standardDyadicCube 2 (1 - (v : ℤ)) 0} := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    let 𝒯 := sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1
    change layerSet 𝒯 v = {standardDyadicCube 2 (1 - (v : ℤ)) 0}
    rw [layerSet_eq_maximalCubes_sdiff]
    have hsdiff : 𝒯 \ (⋃ l < v, layerSet 𝒯 l) =
        {Q | ∃ k : ℤ, k ≤ 1 - (v : ℤ) ∧ Q = standardDyadicCube 2 k 0} := by
      ext Q
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
      have h𝒯 : Q ∈ 𝒯 ↔ ∃ k : ℤ, k ≤ 1 ∧ Q = standardDyadicCube 2 k 0 := by
        change Q ∈ sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1 ↔ _
        rw [sparseSlice_towerCounterFn_eq_le_one]; rfl
      rw [h𝒯]
      simp only [Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨k, hk1, rfl⟩, hnot⟩
        refine ⟨k, ?_, rfl⟩
        by_contra hk_gt
        let l : ℕ := (1 - k).toNat
        have hl_lt : l < v := by omega
        have hk_eq : k = 1 - (l : ℤ) := by omega
        have hmem : standardDyadicCube 2 k 0 ∈ layerSet 𝒯 l := by
          rw [ih l hl_lt, hk_eq]; rfl
        exact hnot l hl_lt hmem
      · rintro ⟨k, hkv, rfl⟩
        refine ⟨⟨k, by omega, rfl⟩, fun l hl hmem ↦ ?_⟩
        rw [ih l hl, Set.mem_singleton_iff] at hmem
        have hsc := congrArg (dyadicScale 2) hmem
        simp only [dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hsc
        omega
    rw [hsdiff]
    ext Q
    simp only [mem_maximalCubes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k, hkv, rfl⟩, hmax⟩
      exact hmax (standardDyadicCube 2 (1 - (v : ℤ)) 0) ⟨1 - (v : ℤ), le_rfl, rfl⟩
        (standardDyadicCube_zero_subset_two hkv)
    · rintro rfl
      refine ⟨⟨1 - (v : ℤ), le_rfl, rfl⟩, ?_⟩
      rintro _ ⟨k, hkv, rfl⟩ hsub
      by_contra hne
      have hlt := (isDyadicGrid_standardDyadicGrid 2).dyadicScale_strictMono
        (standardDyadicCube_mem_standardDyadicGrid 2 _ 0)
        (standardDyadicCube_mem_standardDyadicGrid 2 _ 0)
        (ssubset_of_subset_of_ne hsub hne)
      simp only [dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hlt
      omega

/-- Every layer `v : ℕ` of `sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1` is
nonempty. -/
theorem nonempty_layerSet_sparseSlice_towerCounterFn (v : ℕ) :
    (layerSet (sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1) v).Nonempty := by
  rw [layerSet_sparseSlice_towerCounterFn_eq v]
  exact Set.singleton_nonempty _

/-- Genuine Euclidean counterexample showing that on `standardDyadicTower 2` (`1`-regular and
`(1 / 4)`-sparse in `standardDyadicGrid 2`) with compactly supported integrable `towerCounterFn`,
the un-truncated level slice at `d = 2, α = 1, Λ₁ = 3, k = 1` has nonempty layers for all `v : ℕ`,
including `v = 4 ^ (1 + 1) + 1` and `v = 3 ^ (1 + 2) + 1`. -/
theorem errata_layerSet_nonempty_beyond_bounds :
    IsDyadicGrid 2 (standardDyadicGrid 2) ∧
      IsSparseCollectionWith 2 (standardDyadicGrid 2) (standardDyadicTower 2) (1 / 4) ∧
      IsRegularSparse 1 (standardDyadicTower 2) ∧
      Integrable towerCounterFn volume ∧
      HasCompactSupport towerCounterFn ∧
      (∀ v : ℕ,
        (layerSet (sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1) v).Nonempty) ∧
      (layerSet (sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1)
        (4 ^ (1 + 1) + 1)).Nonempty ∧
      (layerSet (sparseSlice 2 (standardDyadicTower 2) 1 towerCounterFn 3 1)
        (3 ^ (1 + 2) + 1)).Nonempty :=
  ⟨isDyadicGrid_standardDyadicGrid 2,
    isSparseCollectionWith_standardDyadicTower_two,
    isRegularSparse_standardDyadicTower (by decide),
    integrable_towerCounterFn,
    hasCompactSupport_towerCounterFn,
    nonempty_layerSet_sparseSlice_towerCounterFn,
    nonempty_layerSet_sparseSlice_towerCounterFn _,
    nonempty_layerSet_sparseSlice_towerCounterFn _⟩

end TowerLayerCounterexample

/-! ### 2. Necessity of the `N ^ (α / d)` Hölder Factor in the Remainder Lower Bound -/

section FourChildCounterexample

/-- Top scale-`3` origin dyadic cube `[0, 8)²` in `EuclideanSpace ℝ (Fin 2)`. -/
def fourChildQ : Set (EuclideanSpace ℝ (Fin 2)) :=
  standardDyadicCube 2 3 0

/-- Definitional unfolding of `fourChildQ`. -/
theorem fourChildQ_def : fourChildQ = standardDyadicCube 2 3 0 := by rfl

/-- Four separated unit dyadic subcubes `[2i, 2i + 1) × [0, 1)` (`i : Fin 4`) inside
`fourChildQ`. -/
def fourChildP (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  standardDyadicCube 2 0 (fun j ↦ if j = 0 then 2 * (i : ℤ) else 0)

/-- Definitional unfolding of `fourChildP`. -/
theorem fourChildP_def (i : Fin 4) :
    fourChildP i = standardDyadicCube 2 0 (fun j ↦ if j = 0 then 2 * (i : ℤ) else 0) := by rfl

/-- Five-cube sparse collection `{fourChildQ} ∪ Set.range fourChildP` in `standardDyadicGrid 2`. -/
def fourChildSparse : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {fourChildQ} ∪ Set.range fourChildP

/-- Definitional unfolding of `fourChildSparse`. -/
theorem fourChildSparse_def :
    fourChildSparse = {fourChildQ} ∪ Set.range fourChildP := by rfl

/-- Nonnegative compactly supported test function taking constant value `1 / 3` on each of the four
unit children `fourChildP i` and `0` elsewhere. -/
noncomputable def fourChildFn : EuclideanSpace ℝ (Fin 2) → ℝ :=
  ∑ i : Fin 4, (fourChildP i).indicator (fun _ ↦ (1 / 3 : ℝ))

/-- Definitional unfolding of `fourChildFn`. -/
theorem fourChildFn_def :
    fourChildFn = ∑ i : Fin 4, (fourChildP i).indicator (fun _ ↦ (1 / 3 : ℝ)) := by rfl

private lemma disjoint_fourChildP {i₁ i₂ : Fin 4} (hne : i₁ ≠ i₂) :
    Disjoint (fourChildP i₁) (fourChildP i₂) := by
  have hm : (fun j : Fin 2 ↦ if j = 0 then 2 * (i₁ : ℤ) else 0) ≠
      (fun j : Fin 2 ↦ if j = 0 then 2 * (i₂ : ℤ) else 0) := by
    intro heq
    have h0 := congrFun heq 0
    simp only [↓reduceIte] at h0
    exact hne (Fin.ext (by omega))
  exact (TauCeti.disjoint_dyadicCube.mpr hm).preimage WithLp.ofLp

private lemma fourChildP_ssubset_fourChildQ (i : Fin 4) :
    fourChildP i ⊂ fourChildQ := by
  have hsub : fourChildP i ⊆ fourChildQ := by
    intro x hx
    rw [fourChildP_def, mem_standardDyadicCube, TauCeti.dyadicCube_eq_pi] at hx
    rw [fourChildQ_def, mem_standardDyadicCube, TauCeti.dyadicCube_eq_pi]
    intro j _
    have hxj := hx j (Set.mem_univ j)
    have hi_lt : (i : ℕ) < 4 := i.isLt
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
      zpow_zero, mul_one, Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul,
      Set.mem_Ico] at hxj ⊢
    · have h0 : (0 : ℝ) ≤ (2 * (i : ℕ) : ℝ) := by positivity
      have h7 : (2 * (i : ℕ) : ℝ) + 1 ≤ 8 := by
        have hnat : 2 * (i : ℕ) + 1 ≤ 8 := by omega
        exact_mod_cast hnat
      push_cast at hxj
      constructor <;> norm_num <;> linarith
    · constructor <;> norm_num <;> linarith
  refine ssubset_of_subset_of_ne hsub fun heq ↦ ?_
  have hsc := congrArg (dyadicScale 2) heq
  simp only [fourChildP_def, fourChildQ_def,
    dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hsc
  omega

private lemma fourChildSparse_subset_grid : fourChildSparse ⊆ standardDyadicGrid 2 := by
  rintro R (rfl | ⟨i, rfl⟩)
  · exact standardDyadicCube_mem_standardDyadicGrid 2 3 0
  · exact standardDyadicCube_mem_standardDyadicGrid 2 0 _

private lemma properDyadicSubcubes_fourChildP_empty (i : Fin 4) :
    properDyadicSubcubes fourChildSparse (fourChildP i) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun P ⟨hP, hPPi⟩ ↦ ?_
  have hlt := (isDyadicGrid_standardDyadicGrid 2).dyadicScale_strictMono
    (fourChildSparse_subset_grid hP) (standardDyadicCube_mem_standardDyadicGrid 2 0 _) hPPi
  rcases hP with rfl | ⟨i', rfl⟩
  · simp only [fourChildQ_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hlt
    omega
  · simp only [fourChildP_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hlt
    omega

private lemma properDyadicSubcubes_fourChildQ_eq :
    properDyadicSubcubes fourChildSparse fourChildQ = Set.range fourChildP := by
  ext P
  simp only [mem_properDyadicSubcubes, fourChildSparse_def, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | ⟨i, rfl⟩, hPQ⟩
    · exact False.elim (hPQ.ne rfl)
    · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨.inr ⟨i, rfl⟩, fourChildP_ssubset_fourChildQ i⟩

private lemma dyadicChildren_fourChildQ_eq :
    dyadicChildren fourChildSparse fourChildQ = Set.range fourChildP := by
  ext P
  simp only [mem_dyadicChildren]
  refine ⟨fun ⟨hP, hPQ, _⟩ ↦ properDyadicSubcubes_fourChildQ_eq ▸ ⟨hP, hPQ⟩, ?_⟩
  rintro ⟨i, rfl⟩
  refine ⟨.inr ⟨i, rfl⟩, fourChildP_ssubset_fourChildQ i, fun R hR hPR hRQ ↦ ?_⟩
  have ⟨i', hi'⟩ : R ∈ Set.range fourChildP := properDyadicSubcubes_fourChildQ_eq ▸ ⟨hR, hRQ⟩
  subst hi'
  by_contra hne
  have hii' : i ≠ i' := fun h ↦ hne (congrArg fourChildP h)
  exact ((isDyadicGrid_standardDyadicGrid 2).nonempty
    (standardDyadicCube_mem_standardDyadicGrid 2 0 _)).ne_empty
    ((disjoint_fourChildP hii').eq_bot_of_le hPR)

/-- `fourChildSparse` is `(1 / 16)`-sparse in `standardDyadicGrid 2`. -/
theorem isSparseCollectionWith_fourChildSparse :
    IsSparseCollectionWith 2 (standardDyadicGrid 2) fourChildSparse (1 / 16) := by
  refine ⟨fourChildSparse_subset_grid, by norm_num, fun R hR ↦ ?_⟩
  rw [properDyadicSubcubes_inter_eq fourChildSparse_subset_grid]
  rcases hR with rfl | ⟨i, rfl⟩
  · rw [properDyadicSubcubes_fourChildQ_eq]
    have hbiU : (⋃ P ∈ Set.range fourChildP, P) = ⋃ i : Fin 4, fourChildP i := by ext x; simp
    have hvol_union : volume (⋃ i : Fin 4, fourChildP i) =
        ∑ i : Fin 4, volume (fourChildP i) := by
      have heq : (⋃ i : Fin 4, fourChildP i) = ⋃ i ∈ (Finset.univ : Finset (Fin 4)), fourChildP i :=
        by simp
      rw [heq]
      exact measure_biUnion_finset
        (fun i₁ _ i₂ _ hne ↦ disjoint_fourChildP hne)
        (fun i _ ↦ (isDyadicGrid_standardDyadicGrid 2).measurableSet
          (standardDyadicCube_mem_standardDyadicGrid 2 0 _))
    rw [hbiU, hvol_union]
    have hvolP : ∀ i : Fin 4, volume (fourChildP i) = 1 := fun i ↦ by
      rw [fourChildP_def, volume_standardDyadicCube]; norm_num
    have hvolQ : volume fourChildQ = ENNReal.ofReal 64 := by
      rw [fourChildQ_def, volume_standardDyadicCube]; norm_num
    simp_rw [hvolP]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, hvolQ,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [properDyadicSubcubes_fourChildP_empty i]
    simp

/-- `fourChildSparse` is `4`-regular sparse. -/
theorem isRegularSparse_fourChildSparse : IsRegularSparse 4 fourChildSparse := by
  rintro R (rfl | ⟨i, rfl⟩)
  · rw [dyadicChildren_fourChildQ_eq]
    have heq : Set.range fourChildP =
        (↑(Finset.univ.image fourChildP) : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
      ext P; simp
    rw [heq, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))
  · have hemp : dyadicChildren fourChildSparse (fourChildP i) = ∅ :=
      Set.eq_empty_of_subset (dyadicChildren_subset_properDyadicSubcubes _ _)
        (properDyadicSubcubes_fourChildP_empty i)
    simp [hemp]

/-- Verification that `Λ₁ = 3, Λ₀ = 1 / 16, d = 2, α = 1` jointly satisfy `3 > 2`,
`(1 / 3) * ∑' n, 2 ^ (n + 1) / 3 ^ (n + 1) < 1`, and `3 * (1 / 16) ^ (1 - 1 / 2) < 1`. -/
theorem fourChild_eq33_conditions :
    (3 : ℝ) > 2 ∧
      (1 / 3 : ℝ) * (∑' n : ℕ, (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1)) < 1 ∧
      (3 : ℝ) * (1 / 16 : ℝ) ^ (1 - (1 : ℝ) / 2) < 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hterm : (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1)) =
        fun n : ℕ ↦ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
      ext n; rw [← div_pow, pow_succ']
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · have h16 : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]
    norm_num

/-- `fourChildFn` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_fourChildFn : Integrable fourChildFn volume := by
  rw [fourChildFn_def]
  refine integrable_finsetSum (f := fun i : Fin 4 ↦ (fourChildP i).indicator (fun _ ↦ (1 / 3 : ℝ)))
    Finset.univ fun i _ ↦ ?_
  have hfin : volume (fourChildP i) < ∞ :=
    ((isDyadicGrid_standardDyadicGrid 2).volume_ne_top
      (standardDyadicCube_mem_standardDyadicGrid 2 0 _)).lt_top
  exact (integrableOn_const hfin.ne).integrable_indicator
    ((isDyadicGrid_standardDyadicGrid 2).measurableSet
      (standardDyadicCube_mem_standardDyadicGrid 2 0 _))

/-- `fourChildFn` has compact support in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasCompactSupport_fourChildFn : HasCompactSupport fourChildFn := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 16) ?_
  intro x hx
  rw [Function.mem_support, fourChildFn_def, Finset.sum_apply] at hx
  obtain ⟨i, _, hxi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 4)),
      (fourChildP i).indicator (fun _ ↦ (1 / 3 : ℝ)) x ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (Finset.sum_eq_zero hall)
  have hxP : x ∈ fourChildP i := by
    by_contra hnot
    exact hxi (Set.indicator_of_notMem hnot _)
  have hxQ := (fourChildP_ssubset_fourChildQ i).subset hxP
  rw [fourChildQ_def, mem_standardDyadicCube, TauCeti.dyadicCube_eq_pi] at hxQ
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hxi_sq : ∀ j : Fin 2, ‖x j‖ ^ 2 ≤ 64 := fun j ↦ by
    have hj := hxQ j (Set.mem_univ j)
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, one_mul, zero_mul, Set.mem_Ico] at hj
    have h8 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
    rw [h8] at hj
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hsum : ∑ j : Fin 2, ‖x j‖ ^ 2 ≤ 128 := by
    rw [Fin.sum_univ_two]; linarith [hxi_sq 0, hxi_sq 1]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

private lemma enorm_fourChildFn_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fourChildFn x‖ₑ =
      ∑ i : Fin 4, (fourChildP i).indicator (fun _ ↦ ENNReal.ofReal (1 / 3)) x := by
  rw [fourChildFn_def, Finset.sum_apply]
  by_cases hx : ∃ i : Fin 4, x ∈ fourChildP i
  · obtain ⟨i₀, hxi₀⟩ := hx
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hxi₀, Set.indicator_of_mem hxi₀,
        enorm_real_of_nonneg (by norm_num)]
    · intro i _ hne
      exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_fourChildP hne.symm) hxi₀) _
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    · intro i _ hne
      exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_fourChildP hne.symm) hxi₀) _
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  · push Not at hx
    simp [Set.indicator_of_notMem (hx _)]

/-- Each child `fourChildP i` has `1`-fractional average `1 / 3` with respect to `fourChildFn`. -/
theorem fractionalCubeAvg_fourChildFn_P (i : Fin 4) :
    fractionalCubeAvg 2 1 fourChildFn (fourChildP i) = ENNReal.ofReal (1 / 3) := by
  have hmeasP : ∀ j : Fin 4, MeasurableSet (fourChildP j) :=
    fun j ↦ (isDyadicGrid_standardDyadicGrid 2).measurableSet
      (standardDyadicCube_mem_standardDyadicGrid 2 0 _)
  rw [fractionalCubeAvg_def, Nat.cast_ofNat]
  simp_rw [enorm_fourChildFn_eq]
  rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hmeasP j)]
  rw [Finset.sum_eq_single i]
  · rw [setLIntegral_indicator (hmeasP i), lintegral_const,
      Measure.restrict_apply_univ, Set.inter_self,
      fourChildP_def, volume_standardDyadicCube_two_rpow_half_sub_one,
      volume_standardDyadicCube]
    norm_num
  · intro j _ hji
    rw [setLIntegral_indicator (hmeasP j), lintegral_const,
      Measure.restrict_apply_univ, (disjoint_fourChildP hji).inter_eq]
    simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The top cube `fourChildQ` has `1`-fractional average `1 / 6` with respect to `fourChildFn`. -/
theorem fractionalCubeAvg_fourChildFn_Q :
    fractionalCubeAvg 2 1 fourChildFn fourChildQ = ENNReal.ofReal (1 / 6) := by
  have hmeasP : ∀ j : Fin 4, MeasurableSet (fourChildP j) :=
    fun j ↦ (isDyadicGrid_standardDyadicGrid 2).measurableSet
      (standardDyadicCube_mem_standardDyadicGrid 2 0 _)
  rw [fractionalCubeAvg_def, Nat.cast_ofNat]
  simp_rw [enorm_fourChildFn_eq]
  rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hmeasP j)]
  have hterm : ∀ j : Fin 4,
      ∫⁻ x in fourChildQ,
        (fourChildP j).indicator (fun _ ↦ ENNReal.ofReal (1 / 3)) x ∂volume =
        ENNReal.ofReal (1 / 3) := fun j ↦ by
    rw [setLIntegral_indicator (hmeasP j), lintegral_const,
      Measure.restrict_apply_univ,
      Set.inter_eq_left.mpr (fourChildP_ssubset_fourChildQ j).subset,
      fourChildP_def, volume_standardDyadicCube]
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, fourChildQ_def,
    volume_standardDyadicCube_two_rpow_half_sub_one]
  have hnsmul : (4 : ℕ) • ENNReal.ofReal (1 / 3) = ENNReal.ofReal (4 / 3) := by
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hnsmul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num

/-- Every cube of `fourChildSparse` lies in the level slice
`sparseSlice 2 fourChildSparse 1 fourChildFn 3 1`. -/
theorem sparseSlice_fourChildSparse_eq :
    fourChildSparse = sparseSlice 2 fourChildSparse 1 fourChildFn 3 1 := by
  refine le_antisymm (fun R hR ↦ ?_) (sparseSlice_subset 2 fourChildSparse 1 fourChildFn 3 1)
  rw [mem_sparseSlice]
  have h19 : (3 : ℝ) ^ (-((1 : ℕ) : ℤ) - 1) = 1 / 9 := by norm_num
  have h13 : (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 3 := by norm_num
  rw [h19, h13]
  refine ⟨hR, ?_⟩
  rcases hR with rfl | ⟨i, rfl⟩
  · rw [fractionalCubeAvg_fourChildFn_Q]
    exact ⟨ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num),
      ENNReal.ofReal_le_ofReal (by norm_num)⟩
  · rw [fractionalCubeAvg_fourChildFn_P i]
    exact ⟨ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num), le_rfl⟩

/-- `fourChildQ` belongs to layer `0` of `sparseSlice 2 fourChildSparse 1 fourChildFn 3 1`. -/
theorem fourChildQ_mem_layerSet_zero :
    fourChildQ ∈ layerSet (sparseSlice 2 fourChildSparse 1 fourChildFn 3 1) 0 := by
  rw [← sparseSlice_fourChildSparse_eq, layerSet_zero, mem_maximalCubes]
  refine ⟨.inl rfl, ?_⟩
  rintro R (rfl | ⟨i, rfl⟩) hsub
  · rfl
  · exfalso
    have hle : volume fourChildQ ≤ volume (fourChildP i) := measure_mono hsub
    rw [fourChildQ_def, fourChildP_def, volume_standardDyadicCube,
      volume_standardDyadicCube] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    norm_num at hreal

/-- On `fourChildSparse` with `fourChildFn` (`d = 2, α = 1, N = 4, Λ₀ = 1 / 16, Λ₁ = 3, k = 1`),
the remainder fractional integral over `layerRem` of `fourChildQ` vanishes, whereas
`(1 - 3 * (1 / 16) ^ (1 - 1 / 2)) * ⟨fourChildFn⟩_{1, fourChildQ}` is strictly positive. -/
theorem errata_fourChild_remainder_lower_bound_false :
    (volume fourChildQ) ^ ((1 : ℝ) / 2 - 1) *
        ∫⁻ y in layerRem (sparseSlice 2 fourChildSparse 1 fourChildFn 3 1) 0 fourChildQ,
          ‖fourChildFn y‖ₑ ∂volume = 0 ∧
      0 < ENNReal.ofReal (1 - 3 * (1 / 16 : ℝ) ^ (1 - (1 : ℝ) / 2)) *
        fractionalCubeAvg 2 1 fourChildFn fourChildQ := by
  refine ⟨?_, ?_⟩
  · have hQ0 := fourChildQ_mem_layerSet_zero
    rw [← sparseSlice_fourChildSparse_eq] at hQ0 ⊢
    rw [layerRem_eq_sdiff_dyadicChildren (isDyadicGrid_standardDyadicGrid 2)
      fourChildSparse_subset_grid hQ0, dyadicChildren_fourChildQ_eq]
    have hmeas_rem : MeasurableSet (fourChildQ \ ⋃ P ∈ Set.range fourChildP, P) := by
      have hGrid := isDyadicGrid_standardDyadicGrid 2
      refine (hGrid.measurableSet (standardDyadicCube_mem_standardDyadicGrid 2 3 0)).diff ?_
      have heq : (⋃ P ∈ Set.range fourChildP, P) = ⋃ i : Fin 4, fourChildP i := by ext x; simp
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦
        hGrid.measurableSet (standardDyadicCube_mem_standardDyadicGrid 2 0 _)
    have hlint0 : ∫⁻ y in fourChildQ \ (⋃ P ∈ Set.range fourChildP, P),
        ‖fourChildFn y‖ₑ ∂volume = 0 := by
      refine (setLIntegral_congr_fun hmeas_rem fun y hy ↦ ?_).trans lintegral_zero
      rw [enorm_fourChildFn_eq]
      exact Finset.sum_eq_zero fun i _ ↦
        Set.indicator_of_notMem (fun hyi ↦ hy.2
          (Set.mem_iUnion₂.mpr ⟨fourChildP i, ⟨i, rfl⟩, hyi⟩)) _
    rw [hlint0, mul_zero]
  · rw [fractionalCubeAvg_fourChildFn_Q]
    have h16 : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]
    have hpos : (0 : ℝ) < (1 - 3 * (1 / 4 : ℝ) ^ ((2 : ℝ) * (1 - (1 : ℝ) / 2))) * (1 / 6) := by
      norm_num
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_pos.mpr hpos

end FourChildCounterexample

end Papers.arxiv_2109_01977
