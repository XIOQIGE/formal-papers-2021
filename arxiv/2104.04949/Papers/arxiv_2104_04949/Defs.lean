module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jianjun Jin and Shuan Tang, "Generalized Hilbert series operators", arXiv:2104.04949 (v1; Filomat
35 (2021), no. 13, 4577-4586), https://arxiv.org/abs/2104.04949. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Definitions for Generalized Hilbert Series Operators

This module defines the weighted sequence spaces $l_\alpha^p$, positive Borel measures on $[0, 1)$,
moments $\mu[n]$, $s$-Carleson measures, the generalized Hilbert series operators $H_\mu$, the
classical Hilbert series operator $H$, and the density-induced operators $H_g$, together with
their foundational APIs and isometric bridge to Mathlib's `MeasureTheory.Lp`.

## Main declarations

- `Papers.arxiv_2104_04949.weightedSeqMeasure`: the counting measure on `ℕ+` weighted by `n ^ α`.
- `Papers.arxiv_2104_04949.WeightedSeqLp`: the Banach space $l_\alpha^p$ as
  `MeasureTheory.Lp ℝ p` over `weightedSeqMeasure α` (with `fact_one_le_ofReal` for `1 ≤ p`).
- `Papers.arxiv_2104_04949.MemWeightedLp`, `Papers.arxiv_2104_04949.weightedLpNorm`,
  `Papers.arxiv_2104_04949.toWeightedSeqLp`: coordinate-level membership, norm, and canonical
  isometric identification with `WeightedSeqLp`.
- `Papers.arxiv_2104_04949.borelMoment`, `Papers.arxiv_2104_04949.IsSCarlesonMeasure`,
  `Papers.arxiv_2104_04949.genHilbertOp`, `Papers.arxiv_2104_04949.IsBoundedGenHilbertOp`:
  moments $\mu[n]$, $s$-Carleson measures on $[0, 1)$, and boundedness of generalized Hilbert
  series operators $H_\mu : l_\alpha^p \to l_\beta^p$.
- `Papers.arxiv_2104_04949.unitIcoVolume`, `Papers.arxiv_2104_04949.hilbertOp`,
  `Papers.arxiv_2104_04949.densityMeasure`, `Papers.arxiv_2104_04949.lambdaMoment`,
  `Papers.arxiv_2104_04949.densityHilbertOp`, `Papers.arxiv_2104_04949.supNormIco`:
  Lebesgue measure on $[0, 1)$, the classical Hilbert operator $H$, density measures $g(t)\,dt$,
  moments $\Lambda_g[n]$, and density-induced operators $H_g$.

## Source correspondence

Corresponds to the definitions in Section 1 and Section 3 of `arXiv:2104.04949v1`
(`main.tex`, lines 107–172 and 269–296).
-/

public section

namespace Papers.arxiv_2104_04949

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Discrete Measurable Space on `ℕ+` and Positive-Integer Helpers -/

/-- Discrete measurable space structure on `ℕ+`, scoped to `Papers.arxiv_2104_04949`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Every set of positive integers is measurable, scoped to `Papers.arxiv_2104_04949`. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ :=
  ⟨fun _ ↦ trivial⟩

private lemma pnat_coe_pos (n : ℕ+) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast n.pos

private lemma pnat_rpow_pos (n : ℕ+) (α : ℝ) : (0 : ℝ) < (n : ℝ) ^ α :=
  Real.rpow_pos_of_pos (pnat_coe_pos n) α

private lemma pnat_rpow_nonneg (n : ℕ+) (α : ℝ) : (0 : ℝ) ≤ (n : ℝ) ^ α :=
  (pnat_rpow_pos n α).le

private lemma summable_iff_tsum_ofReal_lt_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ (∑' i, ENNReal.ofReal (f i)) < ⊤ := by
  constructor
  · exact Summable.tsum_ofReal_lt_top
  · intro hlt
    have hne : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤ := hlt.ne
    have hnn : Summable (fun i ↦ (f i).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa [ENNReal.ofReal] using hne
    have hcoe : Summable (fun i ↦ ((f i).toNNReal : ℝ)) := NNReal.summable_coe.mpr hnn
    refine hcoe.congr fun i ↦ ?_
    exact Real.coe_toNNReal (f i) (hf i)

/-- `Fact (1 ≤ ENNReal.ofReal p)` constructor from `1 ≤ p`, used with `WeightedSeqLp` Banach-space
instances. -/
theorem fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

/-! ### Weighted Sequence Spaces $l_\alpha^p$ on `ℕ+` -/

/-- The weighted counting measure on `ℕ+` assigning mass `n ^ α` to `{n}`. -/
noncomputable def weightedSeqMeasure (α : ℝ) : Measure ℕ+ :=
  Measure.count.withDensity fun n : ℕ+ ↦ ENNReal.ofReal ((n : ℝ) ^ α)

/-- Definitional unfolding of `weightedSeqMeasure`. -/
theorem weightedSeqMeasure_def (α : ℝ) :
    weightedSeqMeasure α =
      Measure.count.withDensity fun n : ℕ+ ↦ ENNReal.ofReal ((n : ℝ) ^ α) := by
  rw [weightedSeqMeasure]

/-- `weightedSeqMeasure α` is σ-finite on `ℕ+`. -/
scoped instance instSigmaFiniteWeightedSeqMeasure (α : ℝ) : SigmaFinite (weightedSeqMeasure α) := by
  refine ⟨⟨⟨fun k ↦ {n : ℕ+ | (n : ℕ) ≤ k}, fun _ ↦ trivial, fun k ↦ ?_, ?_⟩⟩⟩
  · rw [weightedSeqMeasure_def, withDensity_apply _ (MeasurableSet.of_discrete)]
    have hfin : {n : ℕ+ | (n : ℕ) ≤ k}.Finite := by
      refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
      refine (Set.finite_le_nat k).subset ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hn
    let _ : Fintype {n : ℕ+ | (n : ℕ) ≤ k} := hfin.fintype
    rw [lintegral_countable _ hfin.countable, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun x _ ↦ by
      rw [Measure.count_singleton, mul_one]
      exact ENNReal.ofReal_lt_top
  · ext n
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨n, le_rfl⟩

/-- The measure of a singleton `{n}` under `weightedSeqMeasure α` is `ENNReal.ofReal (n ^ α)`. -/
@[simp]
theorem weightedSeqMeasure_singleton (α : ℝ) (n : ℕ+) :
    weightedSeqMeasure α {n} = ENNReal.ofReal ((n : ℝ) ^ α) := by
  rw [weightedSeqMeasure_def, withDensity_apply _ (MeasurableSet.singleton n),
    lintegral_singleton, Measure.count_singleton, mul_one]

/-- A set has zero `weightedSeqMeasure α` measure iff it is empty. -/
@[simp]
theorem weightedSeqMeasure_zero (α : ℝ) (s : Set ℕ+) :
    weightedSeqMeasure α s = 0 ↔ s = ∅ := by
  constructor
  · intro hs
    by_contra hne
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨n, hn⟩
    have hle : weightedSeqMeasure α {n} ≤ weightedSeqMeasure α s :=
      measure_mono (Set.singleton_subset_iff.mpr hn)
    rw [hs, weightedSeqMeasure_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact (pnat_rpow_pos n α).not_ge hle
  · rintro rfl
    exact measure_empty

/-- Almost everywhere with respect to `weightedSeqMeasure α` is equivalent to everywhere on `ℕ+`. -/
@[simp]
theorem weightedSeqMeasure_ae_iff (α : ℝ) {P : ℕ+ → Prop} :
    (∀ᵐ n ∂weightedSeqMeasure α, P n) ↔ ∀ n : ℕ+, P n := by
  rw [ae_iff, weightedSeqMeasure_zero, Set.eq_empty_iff_forall_notMem]
  simp

/-- Almost everywhere equality with respect to `weightedSeqMeasure α` is pointwise equality. -/
theorem weightedSeqMeasure_ae_eq_iff (α : ℝ) {β : Type*} {f g : ℕ+ → β} :
    f =ᵐ[weightedSeqMeasure α] g ↔ ∀ n : ℕ+, f n = g n :=
  weightedSeqMeasure_ae_iff α

/-- Lebesgue integration against `weightedSeqMeasure α` is a weighted `tsum` over `ℕ+`. -/
theorem lintegral_weightedSeqMeasure (α : ℝ) (f : ℕ+ → ℝ≥0∞) :
    ∫⁻ n, f n ∂weightedSeqMeasure α = ∑' n : ℕ+, ENNReal.ofReal ((n : ℝ) ^ α) * f n := by
  rw [weightedSeqMeasure_def, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count]
  rfl

/-- The weighted sequence Banach space $l_\alpha^p$ realized canonically as
`MeasureTheory.Lp ℝ p (weightedSeqMeasure α)`. -/
abbrev WeightedSeqLp (p : ℝ≥0∞) (α : ℝ) : Type :=
  MeasureTheory.Lp ℝ p (weightedSeqMeasure α)

/-- Coordinate-level membership in the weighted sequence space $l_\alpha^p$:
$\sum_{n=1}^\infty n^\alpha |a_n|^p < \infty$. -/
def MemWeightedLp (p α : ℝ) (a : ℕ+ → ℝ) : Prop :=
  Summable fun n : ℕ+ ↦ (n : ℝ) ^ α * |a n| ^ p

/-- Definitional unfolding of `MemWeightedLp`. -/
theorem memWeightedLp_def (p α : ℝ) (a : ℕ+ → ℝ) :
    MemWeightedLp p α a ↔ Summable fun n : ℕ+ ↦ (n : ℝ) ^ α * |a n| ^ p :=
  Iff.rfl

/-- The zero sequence belongs to $l_\alpha^p$ for `p > 0`. -/
theorem MemWeightedLp.zero {p : ℝ} (hp : 0 < p) (α : ℝ) :
    MemWeightedLp p α 0 := by
  rw [memWeightedLp_def]
  simp [Real.zero_rpow hp.ne']

/-- Membership in $l_\alpha^p$ is preserved under negation. -/
theorem MemWeightedLp.neg {p α : ℝ} {a : ℕ+ → ℝ} (ha : MemWeightedLp p α a) :
    MemWeightedLp p α (-a) := by
  simpa [memWeightedLp_def] using ha

/-- Membership in $l_\alpha^p$ is preserved under scalar multiplication. -/
theorem MemWeightedLp.smul {p α : ℝ} (c : ℝ) {a : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) : MemWeightedLp p α (c • a) := by
  rw [memWeightedLp_def] at ha ⊢
  have h : (fun n : ℕ+ ↦ (n : ℝ) ^ α * |(c • a) n| ^ p) =
      fun n : ℕ+ ↦ |c| ^ p * ((n : ℝ) ^ α * |a n| ^ p) := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [h]
  exact ha.mul_left (|c| ^ p)

/-- Membership in $l_\alpha^p$ is preserved under taking pointwise absolute values. -/
theorem MemWeightedLp.abs {p α : ℝ} {a : ℕ+ → ℝ} (ha : MemWeightedLp p α a) :
    MemWeightedLp p α (fun n ↦ |a n|) := by
  simpa [memWeightedLp_def] using ha

/-- Pointwise domination by a sequence in $l_\alpha^p$ implies membership in $l_\alpha^p$. -/
theorem MemWeightedLp.of_le {p : ℝ} (hp : 0 < p) {α : ℝ} {a b : ℕ+ → ℝ}
    (hb : MemWeightedLp p α b) (h : ∀ n : ℕ+, |a n| ≤ |b n|) :
    MemWeightedLp p α a := by
  rw [memWeightedLp_def] at hb ⊢
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hb
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (h n) hp.le)
    (pnat_rpow_nonneg n α)

/-- A single-coordinate sequence `Pi.single n c` belongs to $l_\alpha^p$ for `p > 0`. -/
theorem MemWeightedLp.single {p : ℝ} (hp : 0 < p) (α : ℝ) (n : ℕ+) (c : ℝ) :
    MemWeightedLp p α (Pi.single n c) := by
  rw [memWeightedLp_def]
  refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
  have hne : k ≠ n := by simpa using hk
  simp [Pi.single_eq_of_ne hne, Real.zero_rpow hp.ne']

/-- Membership in $l_\alpha^p$ is closed under addition for `1 ≤ p`. -/
theorem MemWeightedLp.add {p : ℝ} (hp : 1 ≤ p) {α : ℝ} {a b : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) (hb : MemWeightedLp p α b) :
    MemWeightedLp p α (a + b) := by
  rw [memWeightedLp_def] at ha hb ⊢
  have hp0 : 0 ≤ p := by linarith
  have hsum : Summable fun n : ℕ+ ↦
      (2 : ℝ) ^ p * ((n : ℝ) ^ α * |a n| ^ p + (n : ℝ) ^ α * |b n| ^ p) :=
    (ha.add hb).mul_left ((2 : ℝ) ^ p)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
  have htri : |a n + b n| ≤ 2 * max |a n| |b n| := by
    calc |a n + b n| ≤ |a n| + |b n| := abs_add_le _ _
      _ ≤ max |a n| |b n| + max |a n| |b n| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a n| |b n| := (two_mul _).symm
  have hrpow : |a n + b n| ^ p ≤ (2 : ℝ) ^ p * (|a n| ^ p + |b n| ^ p) := by
    calc |a n + b n| ^ p
        ≤ (2 * max |a n| |b n|) ^ p := Real.rpow_le_rpow (abs_nonneg _) htri hp0
      _ = (2 : ℝ) ^ p * (max |a n| |b n|) ^ p :=
          Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
      _ ≤ (2 : ℝ) ^ p * (|a n| ^ p + |b n| ^ p) := by
          gcongr
          rcases le_total |a n| |b n| with hle | hle
          · rw [max_eq_right hle]
            exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
          · rw [max_eq_left hle]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  calc (n : ℝ) ^ α * |(a + b) n| ^ p
      ≤ (n : ℝ) ^ α * ((2 : ℝ) ^ p * (|a n| ^ p + |b n| ^ p)) :=
        mul_le_mul_of_nonneg_left hrpow (pnat_rpow_nonneg n α)
    _ = (2 : ℝ) ^ p * ((n : ℝ) ^ α * |a n| ^ p + (n : ℝ) ^ α * |b n| ^ p) := by ring

/-- The weighted $l_\alpha^p$-norm $\|a\|_{p,\alpha} = (\sum_{n=1}^\infty n^\alpha |a_n|^p)^{1/p}$.
-/
noncomputable def weightedLpNorm (p α : ℝ) (a : ℕ+ → ℝ) : ℝ :=
  (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) ^ (1 / p)

/-- Definitional unfolding of `weightedLpNorm`. -/
theorem weightedLpNorm_def (p α : ℝ) (a : ℕ+ → ℝ) :
    weightedLpNorm p α a = (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) ^ (1 / p) := by
  rw [weightedLpNorm]

/-- `weightedLpNorm` is always nonnegative. -/
theorem weightedLpNorm_nonneg (p α : ℝ) (a : ℕ+ → ℝ) :
    0 ≤ weightedLpNorm p α a :=
  Real.rpow_nonneg (tsum_nonneg fun n ↦ mul_nonneg (pnat_rpow_nonneg n α)
    (Real.rpow_nonneg (abs_nonneg _) p)) (1 / p)

/-- Raising `weightedLpNorm p α a` to the `p`-th power recovers the weighted sum for `p > 0`. -/
theorem weightedLpNorm_rpow_eq_tsum {p : ℝ} (hp : 0 < p) (α : ℝ) (a : ℕ+ → ℝ) :
    weightedLpNorm p α a ^ p = ∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p := by
  rw [weightedLpNorm_def, ← Real.rpow_mul (tsum_nonneg fun n ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The weighted norm of the zero sequence is `0` for `p > 0`. -/
@[simp]
theorem weightedLpNorm_zero {p : ℝ} (hp : 0 < p) (α : ℝ) :
    weightedLpNorm p α 0 = 0 := by
  rw [weightedLpNorm_def]
  have h1p : (1 / p) ≠ 0 := one_div_ne_zero hp.ne'
  simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne', mul_zero, tsum_zero,
    Real.zero_rpow h1p]

/-- `weightedLpNorm` is invariant under negation. -/
@[simp]
theorem weightedLpNorm_neg (p α : ℝ) (a : ℕ+ → ℝ) :
    weightedLpNorm p α (-a) = weightedLpNorm p α a := by
  simp [weightedLpNorm_def]

/-- `weightedLpNorm` is invariant under taking pointwise absolute values. -/
@[simp]
theorem weightedLpNorm_abs (p α : ℝ) (a : ℕ+ → ℝ) :
    weightedLpNorm p α (fun n ↦ |a n|) = weightedLpNorm p α a := by
  simp [weightedLpNorm_def]

/-- `weightedLpNorm` is positively homogeneous of degree `1` for `p > 0`. -/
theorem weightedLpNorm_smul {p : ℝ} (hp : 0 < p) (α : ℝ) (c : ℝ) (a : ℕ+ → ℝ) :
    weightedLpNorm p α (c • a) = |c| * weightedLpNorm p α a := by
  rw [weightedLpNorm_def, weightedLpNorm_def]
  have h : (∑' n : ℕ+, (n : ℝ) ^ α * |(c • a) n| ^ p) =
      |c| ^ p * ∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [h, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (tsum_nonneg fun n ↦ mul_nonneg (pnat_rpow_nonneg n α) (Real.rpow_nonneg (abs_nonneg _) p)),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- A sequence in $l_\alpha^p$ has zero weighted norm iff it is the zero sequence. -/
theorem weightedLpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {α : ℝ} {a : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) :
    weightedLpNorm p α a = 0 ↔ a = 0 := by
  constructor
  · intro h0
    have htsum : (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) = 0 := by
      rw [← weightedLpNorm_rpow_eq_tsum hp, h0, Real.zero_rpow hp.ne']
    ext n
    have hle : (n : ℝ) ^ α * |a n| ^ p ≤ ∑' k : ℕ+, (k : ℝ) ^ α * |a k| ^ p :=
      Summable.le_tsum ha n fun k _ ↦ by positivity
    rw [htsum] at hle
    have hterm : (n : ℝ) ^ α * |a n| ^ p = 0 := le_antisymm hle (by positivity)
    rcases mul_eq_zero.mp hterm with hpos | habs
    · exact absurd hpos (pnat_rpow_pos n α).ne'
    · rw [Real.rpow_eq_zero (abs_nonneg _) hp.ne'] at habs
      exact abs_eq_zero.mp habs
  · rintro rfl
    exact weightedLpNorm_zero hp α

/-- The weighted norm of a single-coordinate sequence `Pi.single n c`. -/
@[simp]
theorem weightedLpNorm_single {p : ℝ} (hp : 0 < p) (α : ℝ) (n : ℕ+) (c : ℝ) :
    weightedLpNorm p α (Pi.single n c) = (n : ℝ) ^ (α / p) * |c| := by
  rw [weightedLpNorm_def]
  have htsum : (∑' k : ℕ+, (k : ℝ) ^ α * |(Pi.single n c : ℕ+ → ℝ) k| ^ p) =
      (n : ℝ) ^ α * |c| ^ p := by
    rw [tsum_eq_single n]
    · simp
    · intro k hne
      simp [Pi.single_eq_of_ne hne, Real.zero_rpow hp.ne']
  rw [htsum, Real.mul_rpow (pnat_rpow_nonneg n α) (Real.rpow_nonneg (abs_nonneg c) p),
    ← Real.rpow_mul (pnat_coe_pos n).le,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, mul_one_div]

/-- Monotonicity of `weightedLpNorm` under pointwise absolute-value domination. -/
theorem weightedLpNorm_le_of_le {p : ℝ} (hp : 0 < p) {α : ℝ} {a b : ℕ+ → ℝ}
    (hb : MemWeightedLp p α b) (h : ∀ n : ℕ+, |a n| ≤ |b n|) :
    weightedLpNorm p α a ≤ weightedLpNorm p α b := by
  have ha : MemWeightedLp p α a := hb.of_le hp h
  rw [weightedLpNorm_def, weightedLpNorm_def]
  refine Real.rpow_le_rpow (tsum_nonneg fun n ↦ by positivity) ?_ (by positivity)
  exact Summable.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (h n) hp.le) (pnat_rpow_nonneg n α)) ha hb

/-- Specialization of `weightedLpNorm` to the unweighted case `α = 0`. -/
theorem weightedLpNorm_alpha_zero (p : ℝ) (a : ℕ+ → ℝ) :
    weightedLpNorm p 0 a = (∑' n : ℕ+, |a n| ^ p) ^ (1 / p) := by
  simp [weightedLpNorm_def]

/-! ### Canonical Isometric Bridge to Mathlib `MeasureTheory.Lp` -/

/-- The `eLpNorm` of a sequence over `weightedSeqMeasure α` equals the `ENNReal` weighted $l^p$
sum raised to `1 / p`. -/
theorem eLpNorm_weightedSeqMeasure_eq {p : ℝ} (hp : 0 < p) (α : ℝ) (a : ℕ+ → ℝ) :
    eLpNorm a (ENNReal.ofReal p) (weightedSeqMeasure α) =
      (∑' n : ℕ+, ENNReal.ofReal ((n : ℝ) ^ α * |a n| ^ p)) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable a (weightedSeqMeasure α) :=
    (measurable_of_countable a).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp.le,
    lintegral_weightedSeqMeasure]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
    ← ENNReal.ofReal_mul (pnat_rpow_nonneg n α)]

/-- Membership in `MeasureTheory.MemLp` over `weightedSeqMeasure α` is equivalent to
`MemWeightedLp`. -/
theorem memLp_weightedSeqMeasure_iff {p : ℝ} (hp : 0 < p) (α : ℝ) (a : ℕ+ → ℝ) :
    MemLp a (ENNReal.ofReal p) (weightedSeqMeasure α) ↔ MemWeightedLp p α a := by
  rw [MemLp, eLpNorm_weightedSeqMeasure_eq hp α a, memWeightedLp_def,
    summable_iff_tsum_ofReal_lt_top (fun n ↦ mul_nonneg (pnat_rpow_nonneg n α)
      (Real.rpow_nonneg (abs_nonneg _) p))]
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  constructor
  · intro h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos h1p] at h
    exact lt_irrefl ⊤ h
  · intro h
    exact ENNReal.rpow_lt_top_of_nonneg h1p.le h.ne

/-- Under `MemWeightedLp p α a`, `eLpNorm` equals `ENNReal.ofReal (weightedLpNorm p α a)`. -/
theorem eLpNorm_weightedSeqMeasure_eq_ofReal {p : ℝ} (hp : 0 < p) {α : ℝ} {a : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) :
    eLpNorm a (ENNReal.ofReal p) (weightedSeqMeasure α) =
      ENNReal.ofReal (weightedLpNorm p α a) := by
  rw [eLpNorm_weightedSeqMeasure_eq hp α a, weightedLpNorm_def,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) ha,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun n ↦ by positivity) (by positivity)]

/-- Triangle inequality (Minkowski's inequality) for `weightedLpNorm` when `1 ≤ p`. -/
theorem weightedLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {α : ℝ} {a b : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) (hb : MemWeightedLp p α b) :
    weightedLpNorm p α (a + b) ≤ weightedLpNorm p α a + weightedLpNorm p α b := by
  have hp0 : 0 < p := by linarith
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (a + b) (ENNReal.ofReal p) (weightedSeqMeasure α) ≤
      eLpNorm a (ENNReal.ofReal p) (weightedSeqMeasure α) +
        eLpNorm b (ENNReal.ofReal p) (weightedSeqMeasure α) :=
    eLpNorm_add_le h1
  rw [eLpNorm_weightedSeqMeasure_eq_ofReal hp0 (ha.add hp hb),
    eLpNorm_weightedSeqMeasure_eq_ofReal hp0 ha,
    eLpNorm_weightedSeqMeasure_eq_ofReal hp0 hb,
    ← ENNReal.ofReal_add (weightedLpNorm_nonneg p α a) (weightedLpNorm_nonneg p α b)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (weightedLpNorm_nonneg p α a)
    (weightedLpNorm_nonneg p α b))).mp htri

/-- Canonical embedding of a sequence `a` satisfying `MemWeightedLp p α a` into
`WeightedSeqLp (ENNReal.ofReal p) α`. -/
noncomputable def toWeightedSeqLp {p : ℝ} (hp : 0 < p) (α : ℝ) (a : ℕ+ → ℝ)
    (ha : MemWeightedLp p α a) : WeightedSeqLp (ENNReal.ofReal p) α :=
  ((memLp_weightedSeqMeasure_iff hp α a).mpr ha).toLp a

/-- Definitional unfolding of `toWeightedSeqLp`. -/
theorem toWeightedSeqLp_def {p : ℝ} (hp : 0 < p) (α : ℝ) (a : ℕ+ → ℝ)
    (ha : MemWeightedLp p α a) :
    toWeightedSeqLp hp α a ha = ((memLp_weightedSeqMeasure_iff hp α a).mpr ha).toLp a := by
  rw [toWeightedSeqLp]

/-- Evaluating the underlying function of `toWeightedSeqLp hp α a ha` recovers `a` everywhere. -/
@[simp]
theorem toWeightedSeqLp_apply {p : ℝ} (hp : 0 < p) (α : ℝ) (a : ℕ+ → ℝ)
    (ha : MemWeightedLp p α a) (n : ℕ+) :
    (toWeightedSeqLp hp α a ha : ℕ+ → ℝ) n = a n := by
  have hae := ((memLp_weightedSeqMeasure_iff hp α a).mpr ha).coeFn_toLp
  exact (weightedSeqMeasure_ae_eq_iff α).mp hae n

/-- `toWeightedSeqLp` is an isometry: `‖toWeightedSeqLp hp α a ha‖ = weightedLpNorm p α a`. -/
@[simp]
theorem norm_toWeightedSeqLp {p : ℝ} (hp : 0 < p) (α : ℝ) (a : ℕ+ → ℝ)
    (ha : MemWeightedLp p α a) :
    ‖toWeightedSeqLp hp α a ha‖ = weightedLpNorm p α a := by
  rw [toWeightedSeqLp_def, Lp.norm_toLp, eLpNorm_weightedSeqMeasure_eq_ofReal hp ha,
    ENNReal.toReal_ofReal (weightedLpNorm_nonneg p α a)]

/-- Every element of `WeightedSeqLp (ENNReal.ofReal p) α` satisfies `MemWeightedLp p α`. -/
theorem memWeightedLp_of_weightedSeqLp {p : ℝ} (hp : 0 < p) {α : ℝ}
    (x : WeightedSeqLp (ENNReal.ofReal p) α) :
    MemWeightedLp p α (x : ℕ+ → ℝ) :=
  (memLp_weightedSeqMeasure_iff hp α (x : ℕ+ → ℝ)).mp (Lp.memLp x)

/-- The `Lp` norm of `x : WeightedSeqLp (ENNReal.ofReal p) α` equals `weightedLpNorm` of its
underlying sequence. -/
theorem weightedLpNorm_coeFn_eq_norm {p : ℝ} (hp : 0 < p) {α : ℝ}
    (x : WeightedSeqLp (ENNReal.ofReal p) α) :
    weightedLpNorm p α (x : ℕ+ → ℝ) = ‖x‖ := by
  rw [Lp.norm_def, eLpNorm_weightedSeqMeasure_eq_ofReal hp (memWeightedLp_of_weightedSeqLp hp x),
    ENNReal.toReal_ofReal (weightedLpNorm_nonneg p α _)]

/-- Re-embedding the underlying sequence of `x : WeightedSeqLp` recovers `x`. -/
@[simp]
theorem toWeightedSeqLp_coeFn {p : ℝ} (hp : 0 < p) {α : ℝ}
    (x : WeightedSeqLp (ENNReal.ofReal p) α) :
    toWeightedSeqLp hp α (x : ℕ+ → ℝ) (memWeightedLp_of_weightedSeqLp hp x) = x := by
  apply Lp.ext
  rw [weightedSeqMeasure_ae_eq_iff]
  intro n
  exact toWeightedSeqLp_apply hp α (x : ℕ+ → ℝ) (memWeightedLp_of_weightedSeqLp hp x) n

/-- `toWeightedSeqLp` sends the zero sequence to `0`. -/
@[simp]
theorem toWeightedSeqLp_zero {p : ℝ} (hp : 0 < p) (α : ℝ) :
    toWeightedSeqLp hp α 0 (MemWeightedLp.zero hp α) = 0 := by
  apply Lp.ext
  filter_upwards [((memLp_weightedSeqMeasure_iff hp α 0).mpr (MemWeightedLp.zero hp α)).coeFn_toLp,
    Lp.coeFn_zero ℝ (ENNReal.ofReal p) (weightedSeqMeasure α)] with n h1 h2
  rw [toWeightedSeqLp_def, h1, h2]

/-- `toWeightedSeqLp` preserves addition for `1 ≤ p`. -/
theorem toWeightedSeqLp_add {p : ℝ} (hp : 1 ≤ p) (α : ℝ) {a b : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) (hb : MemWeightedLp p α b) :
    toWeightedSeqLp (by linarith) α (a + b) (ha.add hp hb) =
      toWeightedSeqLp (by linarith) α a ha + toWeightedSeqLp (by linarith) α b hb := by
  have hp0 : 0 < p := by linarith
  apply Lp.ext
  have hae := Lp.coeFn_add (toWeightedSeqLp hp0 α a ha) (toWeightedSeqLp hp0 α b hb)
  rw [weightedSeqMeasure_ae_eq_iff] at hae ⊢
  intro n
  rw [toWeightedSeqLp_apply, hae n, Pi.add_apply, Pi.add_apply,
    toWeightedSeqLp_apply, toWeightedSeqLp_apply]

/-- `toWeightedSeqLp` preserves scalar multiplication. -/
theorem toWeightedSeqLp_smul {p : ℝ} (hp : 0 < p) (α : ℝ) (c : ℝ) {a : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) :
    toWeightedSeqLp hp α (c • a) (ha.smul c) = c • toWeightedSeqLp hp α a ha := by
  apply Lp.ext
  have hae := Lp.coeFn_smul c (toWeightedSeqLp hp α a ha)
  rw [weightedSeqMeasure_ae_eq_iff] at hae ⊢
  intro n
  rw [toWeightedSeqLp_apply, hae n, Pi.smul_apply, Pi.smul_apply, toWeightedSeqLp_apply]

/-- `toWeightedSeqLp hp α a ha = 0` iff `a = 0`. -/
@[simp]
theorem toWeightedSeqLp_eq_zero_iff {p : ℝ} (hp : 0 < p) (α : ℝ) {a : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) :
    toWeightedSeqLp hp α a ha = 0 ↔ a = 0 := by
  constructor
  · intro h0
    have hnorm : weightedLpNorm p α a = 0 := by
      rw [← norm_toWeightedSeqLp hp α a ha, h0, Lp.norm_zero]
    exact (weightedLpNorm_eq_zero_iff hp ha).mp hnorm
  · rintro rfl
    exact toWeightedSeqLp_zero hp α

/-- Lower bound on the operator norm of a bounded linear map between weighted sequence spaces
evaluated on any nonzero sequence in $l_\alpha^p$. -/
theorem le_opNorm_of_weightedLpNorm {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {α β : ℝ}
    (T : WeightedSeqLp (ENNReal.ofReal p) α →L[ℝ] WeightedSeqLp (ENNReal.ofReal p) β)
    {a : ℕ+ → ℝ} (ha : MemWeightedLp p α a) (ha0 : a ≠ 0) :
    weightedLpNorm p β (T (toWeightedSeqLp (by linarith) α a ha) : ℕ+ → ℝ) /
      weightedLpNorm p α a ≤ ‖T‖ := by
  have hp0 : 0 < p := by linarith
  have hpos : 0 < weightedLpNorm p α a :=
    lt_of_le_of_ne (weightedLpNorm_nonneg p α a)
      (Ne.symm (mt (weightedLpNorm_eq_zero_iff hp0 ha).mp ha0))
  rw [div_le_iff₀ hpos, weightedLpNorm_coeFn_eq_norm hp0, ← norm_toWeightedSeqLp hp0 α a ha]
  exact T.le_opNorm _

/-- Upper bound on the operator norm from a uniform weighted $l^p$-norm estimate. -/
theorem opNorm_le_of_weightedLpNorm {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {α β : ℝ}
    (T : WeightedSeqLp (ENNReal.ofReal p) α →L[ℝ] WeightedSeqLp (ENNReal.ofReal p) β)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (a : ℕ+ → ℝ) (ha : MemWeightedLp p α a),
      weightedLpNorm p β (T (toWeightedSeqLp (by linarith) α a ha) : ℕ+ → ℝ) ≤
        C * weightedLpNorm p α a) :
    ‖T‖ ≤ C := by
  have hp0 : 0 < p := by linarith
  refine ContinuousLinearMap.opNorm_le_bound T hC fun x ↦ ?_
  have hx := memWeightedLp_of_weightedSeqLp hp0 x
  have hkey := h (x : ℕ+ → ℝ) hx
  rw [toWeightedSeqLp_coeFn, weightedLpNorm_coeFn_eq_norm hp0,
    weightedLpNorm_coeFn_eq_norm hp0] at hkey
  exact hkey

/-- Characterization of the operator norm on `WeightedSeqLp` as the supremum of ratios
`‖T a‖_{p, β} / ‖a‖_{p, α}` over nonzero sequences `a ∈ l_α^p`. -/
theorem opNorm_eq_sSup_weightedLpNorm {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {α β : ℝ}
    (T : WeightedSeqLp (ENNReal.ofReal p) α →L[ℝ] WeightedSeqLp (ENNReal.ofReal p) β) :
    ‖T‖ = sSup {r : ℝ | ∃ (a : ℕ+ → ℝ) (ha : MemWeightedLp p α a), a ≠ 0 ∧
      r = weightedLpNorm p β (T (toWeightedSeqLp (by linarith) α a ha) : ℕ+ → ℝ) /
        weightedLpNorm p α a} := by
  have hp0 : 0 < p := by linarith
  set S : Set ℝ := {r : ℝ | ∃ (a : ℕ+ → ℝ) (ha : MemWeightedLp p α a), a ≠ 0 ∧
    r = weightedLpNorm p β (T (toWeightedSeqLp hp0 α a ha) : ℕ+ → ℝ) / weightedLpNorm p α a}
  have hne : S.Nonempty := by
    refine ⟨weightedLpNorm p β (T (toWeightedSeqLp hp0 α (Pi.single 1 1)
      (MemWeightedLp.single hp0 α 1 1)) : ℕ+ → ℝ) / weightedLpNorm p α (Pi.single 1 1),
      Pi.single 1 1, MemWeightedLp.single hp0 α 1 1, ?_, rfl⟩
    intro h0
    have h1 : (Pi.single (1 : ℕ+) (1 : ℝ) : ℕ+ → ℝ) 1 = (0 : ℕ+ → ℝ) 1 := congr_fun h0 1
    simp at h1
  have hbdd : BddAbove S := by
    refine ⟨‖T‖, ?_⟩
    rintro r ⟨a, ha, ha0, rfl⟩
    exact le_opNorm_of_weightedLpNorm hp T ha ha0
  apply le_antisymm
  · have hsSup_nonneg : 0 ≤ sSup S := by
      rcases hne with ⟨r, a, ha, ha0, rfl⟩
      exact (div_nonneg (weightedLpNorm_nonneg p β _) (weightedLpNorm_nonneg p α _)).trans
        (le_csSup hbdd ⟨a, ha, ha0, rfl⟩)
    refine opNorm_le_of_weightedLpNorm hp T hsSup_nonneg fun a ha ↦ ?_
    by_cases ha0 : a = 0
    · subst ha0
      rw [toWeightedSeqLp_zero, map_zero, weightedLpNorm_coeFn_eq_norm hp0, norm_zero,
        weightedLpNorm_zero hp0, mul_zero]
    · have hpos : 0 < weightedLpNorm p α a :=
        lt_of_le_of_ne (weightedLpNorm_nonneg p α a)
          (Ne.symm (mt (weightedLpNorm_eq_zero_iff hp0 ha).mp ha0))
      rw [← div_le_iff₀ hpos]
      exact le_csSup hbdd ⟨a, ha, ha0, rfl⟩
  · exact csSup_le hne fun r ⟨a, ha, ha0, hr⟩ ↦ hr ▸ le_opNorm_of_weightedLpNorm hp T ha ha0

/-! ### Borel Measures on `[0, 1)`, Moments $\mu[n]$, $s$-Carleson Measures, and $H_\mu$ -/

/-- The `n`-th moment $\mu[n] = \int_0^1 t^{n-1}\,d\mu(t)$ of a Borel measure `μ` on `[0, 1)`,
valued in `ℝ≥0∞`. -/
noncomputable def borelMoment (μ : Measure (Set.Ico (0 : ℝ) 1)) (n : ℕ+) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal ((t : ℝ) ^ ((n : ℕ) - 1)) ∂μ

/-- Definitional unfolding of `borelMoment`. -/
theorem borelMoment_def (μ : Measure (Set.Ico (0 : ℝ) 1)) (n : ℕ+) :
    borelMoment μ n = ∫⁻ t, ENNReal.ofReal ((t : ℝ) ^ ((n : ℕ) - 1)) ∂μ := by
  rw [borelMoment]

/-- The first moment `borelMoment μ 1` equals the total mass `μ Set.univ`. -/
@[simp]
theorem borelMoment_one (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    borelMoment μ 1 = μ Set.univ := by
  simp [borelMoment_def]

/-- Every moment `borelMoment μ n` is bounded above by the total mass `μ Set.univ`. -/
theorem borelMoment_le_measure_univ (μ : Measure (Set.Ico (0 : ℝ) 1)) (n : ℕ+) :
    borelMoment μ n ≤ μ Set.univ := by
  rw [borelMoment_def, ← lintegral_one]
  refine lintegral_mono fun t ↦ ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_one₀ t.2.1 t.2.2.le)

/-- The sequence of moments `n ↦ borelMoment μ n` is antitone in `n : ℕ+`. -/
theorem borelMoment_anti (μ : Measure (Set.Ico (0 : ℝ) 1)) {m n : ℕ+} (hmn : m ≤ n) :
    borelMoment μ n ≤ borelMoment μ m := by
  rw [borelMoment_def, borelMoment_def]
  refine lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
  have hsub : (m : ℕ) - 1 ≤ (n : ℕ) - 1 := Nat.sub_le_sub_right hmn 1
  exact pow_le_pow_of_le_one t.2.1 t.2.2.le hsub

/-- Every moment of a finite Borel measure on `[0, 1)` is finite. -/
theorem borelMoment_lt_top_of_isFiniteMeasure (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsFiniteMeasure μ] (n : ℕ+) :
    borelMoment μ n < ⊤ :=
  (borelMoment_le_measure_univ μ n).trans_lt (measure_lt_top μ Set.univ)

/-- For a finite Borel measure `μ` on `[0, 1)`, `borelMoment μ n` is the `ENNReal.ofReal` of the
Bochner integral `∫ t, t ^ (n - 1) ∂μ`. -/
theorem borelMoment_eq_ofReal_integral (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsFiniteMeasure μ] (n : ℕ+) :
    borelMoment μ n = ENNReal.ofReal (∫ t, (t : ℝ) ^ ((n : ℕ) - 1) ∂μ) := by
  have hint : Integrable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((n : ℕ) - 1)) μ := by
    refine Integrable.of_bound (continuous_subtype_val.pow _).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg t.2.1 _)]
    exact pow_le_one₀ t.2.1 t.2.2.le
  rw [borelMoment_def, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t ↦ pow_nonneg t.2.1 _)]

/-- For a finite Borel measure `μ` on `[0, 1)`, `(borelMoment μ n).toReal` equals the Bochner
integral `∫ t, t ^ (n - 1) ∂μ`. -/
theorem borelMoment_toReal_eq_integral (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsFiniteMeasure μ] (n : ℕ+) :
    (borelMoment μ n).toReal = ∫ t, (t : ℝ) ^ ((n : ℕ) - 1) ∂μ := by
  rw [borelMoment_eq_ofReal_integral μ n,
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ pow_nonneg t.2.1 _)]

/-- A Borel measure `μ` on `[0, 1)` is an `s`-Carleson measure if there exists `C > 0` such that
`μ([t, 1)) ≤ C (1 - t)^s` for every `t ∈ [0, 1)`. -/
def IsSCarlesonMeasure (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : Set.Ico (0 : ℝ) 1,
    μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} ≤ ENNReal.ofReal (C * (1 - (t : ℝ)) ^ s)

/-- Definitional unfolding of `IsSCarlesonMeasure`. -/
theorem isSCarlesonMeasure_def (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    IsSCarlesonMeasure s μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ t : Set.Ico (0 : ℝ) 1,
        μ {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} ≤ ENNReal.ofReal (C * (1 - (t : ℝ)) ^ s) :=
  Iff.rfl

/-- Every `s`-Carleson measure on `[0, 1)` is a finite measure. -/
theorem IsSCarlesonMeasure.isFiniteMeasure {s : ℝ} {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (h : IsSCarlesonMeasure s μ) : IsFiniteMeasure μ := by
  rcases h with ⟨C, _, hC⟩
  have h0 := hC ⟨0, left_mem_Ico.mpr zero_lt_one⟩
  have huniv : {x : Set.Ico (0 : ℝ) 1 | (0 : ℝ) ≤ (x : ℝ)} = Set.univ := by
    ext x
    simp [x.2.1]
  rw [huniv, sub_zero, Real.one_rpow, mul_one] at h0
  exact ⟨h0.trans_lt ENNReal.ofReal_lt_top⟩

/-- The generalized Hilbert series operator $H_\mu(a)(m) = \sum_{n=1}^\infty \mu[m + n] a_n$. -/
noncomputable def genHilbertOp (μ : Measure (Set.Ico (0 : ℝ) 1)) (a : ℕ+ → ℝ) (m : ℕ+) : ℝ :=
  ∑' n : ℕ+, (borelMoment μ (m + n)).toReal * a n

/-- Definitional unfolding of `genHilbertOp`. -/
theorem genHilbertOp_def (μ : Measure (Set.Ico (0 : ℝ) 1)) (a : ℕ+ → ℝ) (m : ℕ+) :
    genHilbertOp μ a m = ∑' n : ℕ+, (borelMoment μ (m + n)).toReal * a n := by
  rw [genHilbertOp]

/-- `genHilbertOp μ` maps the zero sequence to the zero sequence. -/
@[simp]
theorem genHilbertOp_zero (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    genHilbertOp μ 0 = 0 := by
  ext m
  simp [genHilbertOp_def]

/-- `genHilbertOp μ` commutes with scalar multiplication. -/
theorem genHilbertOp_smul (μ : Measure (Set.Ico (0 : ℝ) 1)) (c : ℝ) (a : ℕ+ → ℝ) :
    genHilbertOp μ (c • a) = c • genHilbertOp μ a := by
  ext m
  simp only [genHilbertOp_def, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  congr 1
  ext n
  ring

/-- `genHilbertOp μ` preserves nonnegativity of sequences. -/
theorem genHilbertOp_nonneg (μ : Measure (Set.Ico (0 : ℝ) 1)) {a : ℕ+ → ℝ}
    (ha : ∀ n : ℕ+, 0 ≤ a n) (m : ℕ+) :
    0 ≤ genHilbertOp μ a m :=
  tsum_nonneg fun n ↦ mul_nonneg ENNReal.toReal_nonneg (ha n)

/-- Boundedness of the generalized Hilbert series operator $H_\mu : l_\alpha^p \to l_\beta^p$:
for every `a ∈ l_\alpha^p`, the defining series converges absolutely in `ℝ≥0∞` (ensuring finite
moments and absolute convergence), `H_μ a ∈ l_β^p`, and `‖H_μ a‖_{p, β} ≤ C ‖a‖_{p, α}` for a
uniform constant `C ≥ 0`. -/
def IsBoundedGenHilbertOp (μ : Measure (Set.Ico (0 : ℝ) 1)) (p α β : ℝ) : Prop :=
  (∀ (a : ℕ+ → ℝ), MemWeightedLp p α a →
    (∀ m : ℕ+, (∑' n : ℕ+, borelMoment μ (m + n) * ENNReal.ofReal |a n|) < ⊤) ∧
      MemWeightedLp p β (genHilbertOp μ a)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ+ → ℝ), MemWeightedLp p α a →
    weightedLpNorm p β (genHilbertOp μ a) ≤ C * weightedLpNorm p α a

/-- Definitional unfolding of `IsBoundedGenHilbertOp`. -/
theorem isBoundedGenHilbertOp_def (μ : Measure (Set.Ico (0 : ℝ) 1)) (p α β : ℝ) :
    IsBoundedGenHilbertOp μ p α β ↔
      (∀ (a : ℕ+ → ℝ), MemWeightedLp p α a →
        (∀ m : ℕ+, (∑' n : ℕ+, borelMoment μ (m + n) * ENNReal.ofReal |a n|) < ⊤) ∧
          MemWeightedLp p β (genHilbertOp μ a)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ+ → ℝ), MemWeightedLp p α a →
        weightedLpNorm p β (genHilbertOp μ a) ≤ C * weightedLpNorm p α a :=
  Iff.rfl

/-- If $H_\mu : l_\alpha^p \to l_\beta^p$ is bounded (`0 < p`), every shifted moment
`borelMoment μ (m + n)` is finite. -/
theorem IsBoundedGenHilbertOp.borelMoment_lt_top {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 0 < p) (h : IsBoundedGenHilbertOp μ p α β) (m n : ℕ+) :
    borelMoment μ (m + n) < ⊤ := by
  have hsingle := (h.1 (Pi.single n (1 : ℝ)) (MemWeightedLp.single hp α n 1)).1 m
  have hle : borelMoment μ (m + n) ≤
      ∑' k : ℕ+, borelMoment μ (m + k) * ENNReal.ofReal |(Pi.single n (1 : ℝ) : ℕ+ → ℝ) k| := by
    have hterm : borelMoment μ (m + n) * ENNReal.ofReal |(Pi.single n (1 : ℝ) : ℕ+ → ℝ) n| =
        borelMoment μ (m + n) := by
      simp
    rw [← hterm]
    exact le_tsum (fun k : ℕ+ ↦
      borelMoment μ (m + k) * ENNReal.ofReal |(Pi.single n (1 : ℝ) : ℕ+ → ℝ) k|) n
  exact hle.trans_lt hsingle

/-- Absolute summability of the defining series of `genHilbertOp μ a m` when $H_\mu$ is bounded. -/
theorem IsBoundedGenHilbertOp.summable_abs {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 0 < p) (h : IsBoundedGenHilbertOp μ p α β) {a : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) (m : ℕ+) :
    Summable fun n : ℕ+ ↦ (borelMoment μ (m + n)).toReal * |a n| := by
  rw [summable_iff_tsum_ofReal_lt_top (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
  have hlt := (h.1 a ha).1 m
  have heq : (∑' n : ℕ+, ENNReal.ofReal ((borelMoment μ (m + n)).toReal * |a n|)) =
      ∑' n : ℕ+, borelMoment μ (m + n) * ENNReal.ofReal |a n| := by
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (h.borelMoment_lt_top hp m n).ne]
  rwa [heq]

/-- Summability of the defining series of `genHilbertOp μ a m` when $H_\mu$ is bounded. -/
theorem IsBoundedGenHilbertOp.summable {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 0 < p) (h : IsBoundedGenHilbertOp μ p α β) {a : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) (m : ℕ+) :
    Summable fun n : ℕ+ ↦ (borelMoment μ (m + n)).toReal * a n := by
  refine (h.summable_abs hp ha m).of_norm_bounded
    (g := fun n ↦ (borelMoment μ (m + n)).toReal * |a n|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Additivity of `genHilbertOp μ` on $l_\alpha^p$ when $H_\mu$ is bounded. -/
theorem IsBoundedGenHilbertOp.genHilbertOp_add {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 0 < p) (h : IsBoundedGenHilbertOp μ p α β) {a b : ℕ+ → ℝ}
    (ha : MemWeightedLp p α a) (hb : MemWeightedLp p α b) :
    genHilbertOp μ (a + b) = genHilbertOp μ a + genHilbertOp μ b := by
  ext m
  simp only [genHilbertOp_def, Pi.add_apply, mul_add]
  exact (h.summable hp ha m).tsum_add (h.summable hp hb m)

/-- Bundling a bounded generalized Hilbert operator $H_\mu : l_\alpha^p \to l_\beta^p$ as a
`ContinuousLinearMap` between `WeightedSeqLp` Banach spaces (`1 ≤ p`). -/
noncomputable def IsBoundedGenHilbertOp.toCLM {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (h : IsBoundedGenHilbertOp μ p α β) :
    WeightedSeqLp (ENNReal.ofReal p) α →L[ℝ] WeightedSeqLp (ENNReal.ofReal p) β := by
  have hp0 : 0 < p := by linarith
  let L : WeightedSeqLp (ENNReal.ofReal p) α →ₗ[ℝ] WeightedSeqLp (ENNReal.ofReal p) β :=
    { toFun := fun x ↦
        toWeightedSeqLp hp0 β (genHilbertOp μ (x : ℕ+ → ℝ))
          ((h.1 (x : ℕ+ → ℝ) (memWeightedLp_of_weightedSeqLp hp0 x)).2)
      map_add' := fun x y ↦ by
        have hx := memWeightedLp_of_weightedSeqLp hp0 x
        have hy := memWeightedLp_of_weightedSeqLp hp0 y
        have hxy : ((x + y : WeightedSeqLp (ENNReal.ofReal p) α) : ℕ+ → ℝ) =
            (x : ℕ+ → ℝ) + (y : ℕ+ → ℝ) := by
          ext n
          exact (weightedSeqMeasure_ae_eq_iff α).mp (Lp.coeFn_add x y) n
        apply Lp.ext
        have hae := Lp.coeFn_add
          (toWeightedSeqLp hp0 β (genHilbertOp μ (x : ℕ+ → ℝ)) (h.1 _ hx).2)
          (toWeightedSeqLp hp0 β (genHilbertOp μ (y : ℕ+ → ℝ)) (h.1 _ hy).2)
        rw [weightedSeqMeasure_ae_eq_iff] at hae ⊢
        intro m
        rw [toWeightedSeqLp_apply, hae m, Pi.add_apply, toWeightedSeqLp_apply,
          toWeightedSeqLp_apply, hxy, h.genHilbertOp_add hp0 hx hy, Pi.add_apply]
      map_smul' := fun c x ↦ by
        have hx := memWeightedLp_of_weightedSeqLp hp0 x
        have hcx : ((c • x : WeightedSeqLp (ENNReal.ofReal p) α) : ℕ+ → ℝ) =
            c • (x : ℕ+ → ℝ) := by
          ext n
          exact (weightedSeqMeasure_ae_eq_iff α).mp (Lp.coeFn_smul c x) n
        apply Lp.ext
        have hae := Lp.coeFn_smul c
          (toWeightedSeqLp hp0 β (genHilbertOp μ (x : ℕ+ → ℝ)) (h.1 _ hx).2)
        rw [weightedSeqMeasure_ae_eq_iff] at hae ⊢
        intro m
        rw [RingHom.id_apply, toWeightedSeqLp_apply, hae m, Pi.smul_apply,
          toWeightedSeqLp_apply, hcx, genHilbertOp_smul, Pi.smul_apply] }
  let C : ℝ := Classical.choose h.2
  have hC : 0 ≤ C ∧ ∀ (a : ℕ+ → ℝ), MemWeightedLp p α a →
      weightedLpNorm p β (genHilbertOp μ a) ≤ C * weightedLpNorm p α a :=
    Classical.choose_spec h.2
  refine L.mkContinuous C fun x ↦ ?_
  have hx := memWeightedLp_of_weightedSeqLp hp0 x
  change ‖toWeightedSeqLp hp0 β (genHilbertOp μ (x : ℕ+ → ℝ)) (h.1 _ hx).2‖ ≤ C * ‖x‖
  rw [norm_toWeightedSeqLp, ← weightedLpNorm_coeFn_eq_norm hp0 x]
  exact hC.2 (x : ℕ+ → ℝ) hx

/-- Coordinatewise action of `IsBoundedGenHilbertOp.toCLM`. -/
@[simp]
theorem IsBoundedGenHilbertOp.toCLM_apply {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (h : IsBoundedGenHilbertOp μ p α β)
    (x : WeightedSeqLp (ENNReal.ofReal p) α) (m : ℕ+) :
    (h.toCLM hp x : ℕ+ → ℝ) m = genHilbertOp μ (x : ℕ+ → ℝ) m := by
  have hp0 : 0 < p := by linarith
  exact toWeightedSeqLp_apply hp0 β (genHilbertOp μ (x : ℕ+ → ℝ))
    (h.1 (x : ℕ+ → ℝ) (memWeightedLp_of_weightedSeqLp hp0 x)).2 m

/-- Upper bound on the operator norm of `h.toCLM hp` from a weighted $l^p$-norm bound on
`genHilbertOp`. -/
theorem IsBoundedGenHilbertOp.norm_toCLM_le {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (h : IsBoundedGenHilbertOp μ p α β)
    {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ (a : ℕ+ → ℝ), MemWeightedLp p α a →
      weightedLpNorm p β (genHilbertOp μ a) ≤ C * weightedLpNorm p α a) :
    ‖h.toCLM hp‖ ≤ C := by
  have hp0 : 0 < p := by linarith
  refine opNorm_le_of_weightedLpNorm hp (h.toCLM hp) hC fun a ha ↦ ?_
  have hfun : (h.toCLM hp (toWeightedSeqLp hp0 α a ha) : ℕ+ → ℝ) = genHilbertOp μ a := by
    ext m
    rw [h.toCLM_apply hp]
    congr 1
    ext n
    exact toWeightedSeqLp_apply hp0 α a ha n
  rw [hfun]
  exact hle a ha

/-- The operator norm of `h.toCLM hp` equals the supremum of `‖H_μ a‖_{p, β} / ‖a‖_{p, α}`
over nonzero sequences `a ∈ l_α^p`. -/
theorem IsBoundedGenHilbertOp.norm_toCLM_eq_sSup {μ : Measure (Set.Ico (0 : ℝ) 1)}
    {p α β : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (h : IsBoundedGenHilbertOp μ p α β) :
    ‖h.toCLM hp‖ = sSup {r : ℝ | ∃ (a : ℕ+ → ℝ), MemWeightedLp p α a ∧ a ≠ 0 ∧
      r = weightedLpNorm p β (genHilbertOp μ a) / weightedLpNorm p α a} := by
  have hp0 : 0 < p := by linarith
  rw [opNorm_eq_sSup_weightedLpNorm hp (h.toCLM hp)]
  congr 1
  ext r
  constructor
  · rintro ⟨a, ha, ha0, rfl⟩
    refine ⟨a, ha, ha0, ?_⟩
    have hfun : (h.toCLM hp (toWeightedSeqLp hp0 α a ha) : ℕ+ → ℝ) = genHilbertOp μ a := by
      ext m
      rw [h.toCLM_apply hp]
      congr 1
      ext n
      exact toWeightedSeqLp_apply hp0 α a ha n
    rw [hfun]
  · rintro ⟨a, ha, ha0, rfl⟩
    refine ⟨a, ha, ha0, ?_⟩
    have hfun : (h.toCLM hp (toWeightedSeqLp hp0 α a ha) : ℕ+ → ℝ) = genHilbertOp μ a := by
      ext m
      rw [h.toCLM_apply hp]
      congr 1
      ext n
      exact toWeightedSeqLp_apply hp0 α a ha n
    rw [hfun]

/-! ### Lebesgue Measure on `[0, 1)`, Classical Hilbert Operator $H$, and $H_g$ -/

/-- Canonical Lebesgue measure on `[0, 1)`, pulled back from `volume` on `ℝ`. -/
noncomputable def unitIcoVolume : Measure (Set.Ico (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `unitIcoVolume`. -/
theorem unitIcoVolume_def :
    unitIcoVolume = Measure.comap Subtype.val volume := by
  rw [unitIcoVolume]

private lemma measurableEmbedding_ico_val :
    MeasurableEmbedding (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ico

/-- The `unitIcoVolume` measure of any set `s ⊆ [0, 1)` equals the Lebesgue measure of its image
in `ℝ`. -/
theorem unitIcoVolume_apply (s : Set (Set.Ico (0 : ℝ) 1)) :
    unitIcoVolume s = volume (Subtype.val '' s) :=
  measurableEmbedding_ico_val.comap_apply volume s

/-- The total mass of `unitIcoVolume` is `1`. -/
theorem unitIcoVolume_univ :
    unitIcoVolume Set.univ = 1 := by
  rw [unitIcoVolume_apply, Set.image_univ, Subtype.range_coe, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]

/-- `unitIcoVolume` is a probability measure on `[0, 1)`. -/
scoped instance instIsProbabilityMeasureUnitIcoVolume : IsProbabilityMeasure unitIcoVolume :=
  ⟨unitIcoVolume_univ⟩

/-- `unitIcoVolume` is a finite measure on `[0, 1)`. -/
scoped instance instIsFiniteMeasureUnitIcoVolume : IsFiniteMeasure unitIcoVolume :=
  inferInstance

/-- `unitIcoVolume` is locally finite on `[0, 1)`. -/
scoped instance instIsLocallyFiniteMeasureUnitIcoVolume : IsLocallyFiniteMeasure unitIcoVolume :=
  inferInstance

/-- The tail set `{x ∈ [0, 1) | t ≤ x}` has `unitIcoVolume` measure `ENNReal.ofReal (1 - t)`. -/
theorem unitIcoVolume_tail (t : Set.Ico (0 : ℝ) 1) :
    unitIcoVolume {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} =
      ENNReal.ofReal (1 - (t : ℝ)) := by
  rw [unitIcoVolume_apply]
  have himg : Subtype.val '' {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} =
      Set.Ico (t : ℝ) 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨x, hx0, hx1⟩, htx, rfl⟩
      exact ⟨htx, hx1⟩
    · rintro ⟨hty, hy1⟩
      exact ⟨⟨y, t.2.1.trans hty, hy1⟩, hty, rfl⟩
  rw [himg, Real.volume_Ico]

/-- Lebesgue integration against `unitIcoVolume` agrees with Lebesgue integration over
`Set.Ico (0 : ℝ) 1` in `ℝ`. -/
theorem lintegral_unitIcoVolume (f : Set.Ico (0 : ℝ) 1 → ℝ≥0∞) :
    ∫⁻ t, f t ∂unitIcoVolume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, (if h : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, h⟩ else 0) := by
  have hmap : unitIcoVolume.map (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
    rw [unitIcoVolume_def, map_comap_subtype_coe measurableSet_Ico]
  rw [← hmap, measurableEmbedding_ico_val.lintegral_map]
  refine lintegral_congr fun t ↦ ?_
  simp [t.2]

/-- Bochner integration against `unitIcoVolume` agrees with Bochner integration over
`Set.Ico (0 : ℝ) 1` in `ℝ`. -/
theorem integral_unitIcoVolume (f : Set.Ico (0 : ℝ) 1 → ℝ) :
    ∫ t, f t ∂unitIcoVolume =
      ∫ x in Set.Ico (0 : ℝ) 1, (if h : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, h⟩ else 0) := by
  have hmap : unitIcoVolume.map (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
    rw [unitIcoVolume_def, map_comap_subtype_coe measurableSet_Ico]
  rw [← hmap, measurableEmbedding_ico_val.integral_map]
  congr 1
  ext t
  simp [t.2]

/-- Bochner integration against `unitIcoVolume` expressed as an interval integral from `0` to `1`.
-/
theorem integral_unitIcoVolume_eq_intervalIntegral (f : Set.Ico (0 : ℝ) 1 → ℝ) :
    ∫ t, f t ∂unitIcoVolume =
      ∫ x in (0 : ℝ)..1, (if h : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, h⟩ else 0) := by
  rw [integral_unitIcoVolume, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]

/-- The `n`-th moment of Lebesgue measure on `[0, 1)` is `1 / n`. -/
@[simp]
theorem borelMoment_unitIcoVolume (n : ℕ+) :
    borelMoment unitIcoVolume n = ENNReal.ofReal (1 / (n : ℝ)) := by
  rw [borelMoment_eq_ofReal_integral unitIcoVolume n,
    integral_unitIcoVolume_eq_intervalIntegral]
  have heq : (∫ x in (0 : ℝ)..1,
      (if _ : x ∈ Set.Ico (0 : ℝ) 1 then x ^ ((n : ℕ) - 1) else 0)) =
      ∫ x in (0 : ℝ)..1, x ^ ((n : ℕ) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    simp [hx]
  rw [heq, integral_pow]
  have hsub : (n : ℕ) - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel n.pos
  rw [hsub, one_pow, zero_pow n.pos.ne', sub_zero]
  simp [one_div]

/-- Lebesgue measure on `[0, 1)` is a `1`-Carleson measure. -/
theorem isSCarlesonMeasure_unitIcoVolume :
    IsSCarlesonMeasure 1 unitIcoVolume := by
  refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
  rw [unitIcoVolume_tail, one_mul, Real.rpow_one]

/-- The classical Hilbert series operator $H(a)(m) = \sum_{n=1}^\infty \frac{a_n}{m + n}$. -/
noncomputable def hilbertOp (a : ℕ+ → ℝ) (m : ℕ+) : ℝ :=
  ∑' n : ℕ+, a n / ((m : ℝ) + (n : ℝ))

/-- Definitional unfolding of `hilbertOp`. -/
theorem hilbertOp_def (a : ℕ+ → ℝ) (m : ℕ+) :
    hilbertOp a m = ∑' n : ℕ+, a n / ((m : ℝ) + (n : ℝ)) := by
  rw [hilbertOp]

/-- The generalized Hilbert operator induced by `unitIcoVolume` is the classical Hilbert operator.
-/
theorem genHilbertOp_unitIcoVolume :
    genHilbertOp unitIcoVolume = hilbertOp := by
  ext a m
  rw [genHilbertOp_def, hilbertOp_def]
  refine tsum_congr fun n ↦ ?_
  rw [borelMoment_unitIcoVolume (m + n), PNat.add_coe, Nat.cast_add,
    ENNReal.toReal_ofReal (by positivity), one_div_mul_eq_div]

/-- The Borel measure `g(t) dt` on `[0, 1)` induced by a density function `g : [0, 1) → ℝ`. -/
noncomputable def densityMeasure (g : Set.Ico (0 : ℝ) 1 → ℝ) : Measure (Set.Ico (0 : ℝ) 1) :=
  unitIcoVolume.withDensity fun t ↦ ENNReal.ofReal (g t)

/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def (g : Set.Ico (0 : ℝ) 1 → ℝ) :
    densityMeasure g = unitIcoVolume.withDensity fun t ↦ ENNReal.ofReal (g t) := by
  rw [densityMeasure]

/-- The `n`-th weighted moment $\Lambda_g[n] = \int_0^1 t^{n-1} g(t)\,dt$. -/
noncomputable def lambdaMoment (g : Set.Ico (0 : ℝ) 1 → ℝ) (n : ℕ+) : ℝ :=
  ∫ t, (t : ℝ) ^ ((n : ℕ) - 1) * g t ∂unitIcoVolume

/-- Definitional unfolding of `lambdaMoment`. -/
theorem lambdaMoment_def (g : Set.Ico (0 : ℝ) 1 → ℝ) (n : ℕ+) :
    lambdaMoment g n = ∫ t, (t : ℝ) ^ ((n : ℕ) - 1) * g t ∂unitIcoVolume := by
  rw [lambdaMoment]

/-- The density-induced generalized Hilbert series operator
$H_g(a)(m) = \sum_{n=1}^\infty \Lambda_g[m+n] a_n$. -/
noncomputable def densityHilbertOp (g : Set.Ico (0 : ℝ) 1 → ℝ) (a : ℕ+ → ℝ) (m : ℕ+) : ℝ :=
  ∑' n : ℕ+, lambdaMoment g (m + n) * a n

/-- Definitional unfolding of `densityHilbertOp`. -/
theorem densityHilbertOp_def (g : Set.Ico (0 : ℝ) 1 → ℝ) (a : ℕ+ → ℝ) (m : ℕ+) :
    densityHilbertOp g a m = ∑' n : ℕ+, lambdaMoment g (m + n) * a n := by
  rw [densityHilbertOp]

/-- The supremum norm $\sup_{t \in [0, 1)} |g(t)|$ of a function `g : [0, 1) → ℝ`. -/
noncomputable def supNormIco (g : Set.Ico (0 : ℝ) 1 → ℝ) : ℝ :=
  sSup (Set.range fun t : Set.Ico (0 : ℝ) 1 ↦ |g t|)

/-- Definitional unfolding of `supNormIco`. -/
theorem supNormIco_def (g : Set.Ico (0 : ℝ) 1 → ℝ) :
    supNormIco g = sSup (Set.range fun t : Set.Ico (0 : ℝ) 1 ↦ |g t|) := by
  rw [supNormIco]

/-- For `g ≡ 1`, `lambdaMoment (fun _ ↦ 1) n = 1 / n`. -/
@[simp]
theorem lambdaMoment_const_one (n : ℕ+) :
    lambdaMoment (fun _ ↦ (1 : ℝ)) n = 1 / (n : ℝ) := by
  have h := borelMoment_toReal_eq_integral unitIcoVolume n
  rw [borelMoment_unitIcoVolume n, ENNReal.toReal_ofReal (by positivity)] at h
  simpa [lambdaMoment_def] using h.symm

/-- For `g ≡ 1`, `densityHilbertOp` coincides with the classical Hilbert operator `hilbertOp`. -/
@[simp]
theorem densityHilbertOp_const_one :
    densityHilbertOp (fun _ ↦ (1 : ℝ)) = hilbertOp := by
  ext a m
  rw [densityHilbertOp_def, hilbertOp_def]
  refine tsum_congr fun n ↦ ?_
  rw [lambdaMoment_const_one (m + n), PNat.add_coe, Nat.cast_add, one_div_mul_eq_div]

/-- The supremum norm of the constant function `1` on `[0, 1)` is `1`. -/
@[simp]
theorem supNormIco_const_one :
    supNormIco (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [supNormIco_def]
  have : Nonempty (Set.Ico (0 : ℝ) 1) := ⟨⟨0, left_mem_Ico.mpr zero_lt_one⟩⟩
  simp

/-- For a nonnegative bounded function `g` on `[0, 1)`, `supNormIco g` equals `sSup (Set.range g)`.
-/
theorem supNormIco_eq_sSup_range {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t) :
    supNormIco g = sSup (Set.range g) := by
  rw [supNormIco_def]
  congr 1
  ext y
  simp [abs_of_nonneg (hg_nonneg _)]

/-- For a nonnegative bounded function `g` on `[0, 1)`, `g t ≤ supNormIco g` for every `t`. -/
theorem le_supNormIco {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bdd : BddAbove (Set.range g)) (t : Set.Ico (0 : ℝ) 1) :
    g t ≤ supNormIco g := by
  rw [supNormIco_eq_sSup_range hg_nonneg]
  exact le_csSup hg_bdd ⟨t, rfl⟩

/-- `supNormIco g` is nonnegative for any nonnegative bounded function `g` on `[0, 1)`. -/
theorem supNormIco_nonneg {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bdd : BddAbove (Set.range g)) :
    0 ≤ supNormIco g :=
  (hg_nonneg ⟨0, left_mem_Ico.mpr zero_lt_one⟩).trans (le_supNormIco hg_nonneg hg_bdd _)

/-- If `g t ≤ M` for all `t ∈ [0, 1)` and `g ≥ 0`, then `supNormIco g ≤ M`. -/
theorem supNormIco_le {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t) {M : ℝ}
    (hM : ∀ t, g t ≤ M) :
    supNormIco g ≤ M := by
  rw [supNormIco_eq_sSup_range hg_nonneg]
  refine csSup_le ⟨g ⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨⟨0, left_mem_Ico.mpr zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, rfl⟩
  exact hM t

/-- For a nonnegative, bounded, monotone function `g` on `[0, 1)`, the essential supremum
`eLpNorm g ⊤ unitIcoVolume` equals `ENNReal.ofReal (supNormIco g)`. -/
theorem supNormIco_eq_essSup {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bdd : BddAbove (Set.range g)) (hg_mono : Monotone g) :
    eLpNorm g ⊤ unitIcoVolume = ENNReal.ofReal (supNormIco g) := by
  rw [eLpNorm_exponent_top hg_mono.measurable.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  have hle : essSup (fun t ↦ ‖g t‖ₑ) unitIcoVolume ≤ ENNReal.ofReal (supNormIco g) := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun t ↦ ?_)
    change ‖g t‖ₑ ≤ ENNReal.ofReal (supNormIco g)
    rw [Real.eNorm_eq_ofReal (hg_nonneg t)]
    exact ENNReal.ofReal_le_ofReal (le_supNormIco hg_nonneg hg_bdd t)
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hfin : essSup (fun t ↦ ‖g t‖ₑ) unitIcoVolume < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  set S : ℝ := (essSup (fun t ↦ ‖g t‖ₑ) unitIcoVolume).toReal
  have hsup_pos : 0 < supNormIco g := by
    by_contra hle0
    push Not at hle0
    rw [ENNReal.ofReal_eq_zero.mpr hle0] at hlt
    exact not_lt_zero hlt
  have hS_lt : S < supNormIco g := by
    have h1 : ENNReal.ofReal S < ENNReal.ofReal (supNormIco g) := by
      rwa [ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hsup_pos).mp h1
  rw [supNormIco_eq_sSup_range hg_nonneg] at hS_lt
  have hne : (Set.range g).Nonempty := ⟨g ⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨_, rfl⟩⟩
  rcases exists_lt_of_lt_csSup hne hS_lt with ⟨_, ⟨t₀, rfl⟩, ht₀⟩
  have hae : ∀ᵐ t ∂unitIcoVolume, ‖g t‖ₑ ≤ essSup (fun t ↦ ‖g t‖ₑ) unitIcoVolume :=
    ae_le_essSup
  have hnull : unitIcoVolume {t : Set.Ico (0 : ℝ) 1 | (t₀ : ℝ) ≤ (t : ℝ)} = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae)
    simp only [Set.mem_ofPred_eq, not_le]
    rw [Real.eNorm_eq_ofReal (hg_nonneg t), ← ENNReal.ofReal_toReal hfin.ne]
    have hgt : S < g t := ht₀.trans_le (hg_mono ht)
    have hgt_pos : 0 < g t := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
    exact (ENNReal.ofReal_lt_ofReal_iff hgt_pos).mpr hgt
  rw [unitIcoVolume_tail, ENNReal.ofReal_eq_zero, sub_nonpos] at hnull
  exact t₀.2.2.not_ge hnull

/-- The `n`-th moment of `densityMeasure g` equals `ENNReal.ofReal (lambdaMoment g n)` for any
nonnegative, bounded, measurable function `g` on `[0, 1)`. -/
theorem borelMoment_densityMeasure {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bdd : BddAbove (Set.range g)) (hg_meas : Measurable g) (n : ℕ+) :
    borelMoment (densityMeasure g) n = ENNReal.ofReal (lambdaMoment g n) := by
  have hmeas_pow : Measurable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((n : ℕ) - 1)) :=
    (continuous_subtype_val.pow _).measurable
  have hint : Integrable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((n : ℕ) - 1) * g t)
      unitIcoVolume := by
    refine Integrable.of_bound (hmeas_pow.mul hg_meas).aestronglyMeasurable (supNormIco g) ?_
    refine ae_of_all _ fun t ↦ ?_
    have hnonneg : 0 ≤ (t : ℝ) ^ ((n : ℕ) - 1) * g t :=
      mul_nonneg (pow_nonneg t.2.1 _) (hg_nonneg t)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc (t : ℝ) ^ ((n : ℕ) - 1) * g t
        ≤ 1 * supNormIco g :=
          mul_le_mul (pow_le_one₀ t.2.1 t.2.2.le) (le_supNormIco hg_nonneg hg_bdd t)
            (hg_nonneg t) zero_le_one
      _ = supNormIco g := one_mul _
  rw [borelMoment_def, densityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hg_meas.ennreal_ofReal hmeas_pow.ennreal_ofReal,
    lambdaMoment_def, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t ↦ mul_nonneg (pow_nonneg t.2.1 _) (hg_nonneg t))]
  refine lintegral_congr fun t ↦ ?_
  simp only [Pi.mul_apply, mul_comm (ENNReal.ofReal (g t)),
    ← ENNReal.ofReal_mul (pow_nonneg t.2.1 _)]

/-- Nonnegativity of `lambdaMoment g n` for nonnegative `g`. -/
theorem lambdaMoment_nonneg {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t) (n : ℕ+) :
    0 ≤ lambdaMoment g n :=
  integral_nonneg fun t ↦ mul_nonneg (pow_nonneg t.2.1 _) (hg_nonneg t)

/-- The generalized Hilbert operator induced by `densityMeasure g` coincides with
`densityHilbertOp g`. -/
theorem genHilbertOp_densityMeasure {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bdd : BddAbove (Set.range g)) (hg_meas : Measurable g) :
    genHilbertOp (densityMeasure g) = densityHilbertOp g := by
  ext a m
  rw [genHilbertOp_def, densityHilbertOp_def]
  refine tsum_congr fun n ↦ ?_
  rw [borelMoment_densityMeasure hg_nonneg hg_bdd hg_meas (m + n),
    ENNReal.toReal_ofReal (lambdaMoment_nonneg hg_nonneg (m + n))]

/-- For a nonnegative bounded function `g` on `[0, 1)`, `densityMeasure g` is a
`1`-Carleson measure. -/
theorem isSCarlesonMeasure_densityMeasure {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bdd : BddAbove (Set.range g)) :
    IsSCarlesonMeasure 1 (densityMeasure g) := by
  refine ⟨supNormIco g + 1, by linarith [supNormIco_nonneg hg_nonneg hg_bdd], fun t ↦ ?_⟩
  have hmeas_set : MeasurableSet {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} :=
    measurableSet_le measurable_const measurable_subtype_coe
  rw [densityMeasure_def, withDensity_apply _ hmeas_set, Real.rpow_one]
  calc ∫⁻ x in {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)}, ENNReal.ofReal (g x) ∂unitIcoVolume
      ≤ ∫⁻ _ in {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)},
          ENNReal.ofReal (supNormIco g + 1) ∂unitIcoVolume := by
        refine setLIntegral_mono_ae' hmeas_set (ae_of_all _ fun x _ ↦ ENNReal.ofReal_le_ofReal ?_)
        linarith [le_supNormIco hg_nonneg hg_bdd x]
    _ = ENNReal.ofReal (supNormIco g + 1) *
          unitIcoVolume {x : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ (x : ℝ)} :=
        setLIntegral_const _ _
    _ = ENNReal.ofReal ((supNormIco g + 1) * (1 - (t : ℝ))) := by
        rw [unitIcoVolume_tail,
          ENNReal.ofReal_mul (by linarith [supNormIco_nonneg hg_nonneg hg_bdd])]

/-- Upper bound `lambdaMoment g n ≤ supNormIco g / n` for nonnegative bounded measurable `g`. -/
theorem lambdaMoment_le_supNormIco_div {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bdd : BddAbove (Set.range g)) (hg_meas : Measurable g) (n : ℕ+) :
    lambdaMoment g n ≤ supNormIco g / (n : ℝ) := by
  have hmeas_pow : Measurable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((n : ℕ) - 1)) :=
    (continuous_subtype_val.pow _).measurable
  have hint_g : Integrable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((n : ℕ) - 1) * g t)
      unitIcoVolume := by
    refine Integrable.of_bound (hmeas_pow.mul hg_meas).aestronglyMeasurable (supNormIco g) ?_
    refine ae_of_all _ fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg t.2.1 _) (hg_nonneg t))]
    calc (t : ℝ) ^ ((n : ℕ) - 1) * g t
        ≤ 1 * supNormIco g := mul_le_mul (pow_le_one₀ t.2.1 t.2.2.le)
          (le_supNormIco hg_nonneg hg_bdd t) (hg_nonneg t) zero_le_one
      _ = supNormIco g := one_mul _
  have hint_c : Integrable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((n : ℕ) - 1) * supNormIco g)
      unitIcoVolume := by
    refine Integrable.of_bound (hmeas_pow.mul measurable_const).aestronglyMeasurable
      (supNormIco g) ?_
    refine ae_of_all _ fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg t.2.1 _)
      (supNormIco_nonneg hg_nonneg hg_bdd))]
    calc (t : ℝ) ^ ((n : ℕ) - 1) * supNormIco g
        ≤ 1 * supNormIco g := mul_le_mul_of_nonneg_right (pow_le_one₀ t.2.1 t.2.2.le)
          (supNormIco_nonneg hg_nonneg hg_bdd)
      _ = supNormIco g := one_mul _
  calc lambdaMoment g n
      = ∫ t, (t : ℝ) ^ ((n : ℕ) - 1) * g t ∂unitIcoVolume := rfl
    _ ≤ ∫ t, (t : ℝ) ^ ((n : ℕ) - 1) * supNormIco g ∂unitIcoVolume :=
        integral_mono hint_g hint_c fun t ↦
          mul_le_mul_of_nonneg_left (le_supNormIco hg_nonneg hg_bdd t) (pow_nonneg t.2.1 _)
    _ = (∫ t, (t : ℝ) ^ ((n : ℕ) - 1) ∂unitIcoVolume) * supNormIco g :=
        integral_mul_const _ _
    _ = (1 / (n : ℝ)) * supNormIco g := by
        rw [← borelMoment_toReal_eq_integral unitIcoVolume n, borelMoment_unitIcoVolume n,
          ENNReal.toReal_ofReal (by positivity)]
    _ = supNormIco g / (n : ℝ) := by rw [one_div_mul_eq_div]

end Papers.arxiv_2104_04949
