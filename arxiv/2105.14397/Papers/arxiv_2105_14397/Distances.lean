module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ferguson and Francois G. Meyer,
   "On the Number of Edges of the Frechet Mean and Median Graphs", arXiv:2105.14397,
   https://arxiv.org/abs/2105.14397. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralDistance
public import Mathlib.InformationTheory.Hamming
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
import TauCeti.MeasureTheory.Measure.FrechetMean.Selection

/-!
# Graph Distances, Sample Fréchet Objectives, and Sample Edge Statistics

This module formalizes the foundational definitions, distance identities, measure-theoretic
Fréchet barycenter bridge, sample edge statistics, and spectral/combinatorial edge-count bounds
for simple graphs on a finite vertex set from Daniel Ferguson and François G. Meyer,
*On the Number of Edges of the Fréchet Mean and Median Graphs* (`arXiv:2105.14397`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2105_14397`:

- **Sample Fréchet objectives, minimizers, and empirical-measure bridge**:
  `sampleFrechetFun`, `sampleFrechetFun_def`, `sampleFrechetFun_one`, `sampleFrechetFun_two`,
  `sampleFrechetFun_nonneg`, `sampleFrechetFun_congr_dist`, `IsSampleFrechetMinimizer`,
  `isSampleFrechetMinimizer_def`, `isSampleFrechetMinimizer_iff`,
  `isSampleFrechetMinimizer_iff_sum_le`, `IsSampleFrechetMean`, `isSampleFrechetMean_def`,
  `isSampleFrechetMean_iff`, `isSampleFrechetMean_iff_sum_le`, `IsSampleFrechetMedian`,
  `isSampleFrechetMedian_def`, `isSampleFrechetMedian_iff`, `isSampleFrechetMedian_iff_sum_le`,
  `exists_isSampleFrechetMinimizer`, `exists_isSampleFrechetMean`,
  `exists_isSampleFrechetMedian`, `empiricalBarycenterMeasure`, `empiricalBarycenterMeasure_def`,
  `isProbabilityMeasure_empiricalBarycenterMeasure`,
  `isSampleFrechetMinimizer_dist_iff_isFrechetBarycenter`.
- **Adjacency-matrix edge sums and sample edge mean, variance, and standard deviation**:
  `sum_sum_adjMatrix_eq_two_mul_card_edgeFinset`, `card_edgeFinset_eq_half_sum_adjMatrix`,
  `card_edgeFinset_eq_sum_lt_adjMatrix`, `card_inter_edgeFinset_eq_sum_lt_mul_adjMatrix`,
  `sampleEdgeMean`, `sampleEdgeMean_def`, `sampleEdgeMean_nonneg`,
  `sampleEdgeMean_le_of_forall_le`, `sampleEdgeMean_bot`,
  `exists_card_edgeFinset_le_sampleEdgeMean`, `sampleEdgeVar`, `sampleEdgeVar_def`,
  `sampleEdgeVar_eq_centered`, `sampleEdgeVar_nonneg`, `sampleEdgeVar_eq_zero_iff`,
  `sampleEdgeVar_bot`, `sampleEdgeVar_le_of_forall_le`, `sampleEdgeStd`, `sampleEdgeStd_def`,
  `sampleEdgeStd_nonneg`, `sq_sampleEdgeStd`, `sampleEdgeStd_eq_zero_iff`, `sampleEdgeStd_bot`,
  `sampleEdgeStd_le_of_forall_le`.
- **Graph Hamming distance and edge-count lower bound**:
  `graphHammingDist`, `graphHammingDist_def`, `graphHammingDistReal`, `graphHammingDistReal_def`,
  `graphHammingDist_self`, `graphHammingDist_comm`, `graphHammingDist_eq_zero_iff`,
  `graphHammingDist_triangle`, `graphHammingDist_bot_left`, `graphHammingDist_bot_right`,
  `graphHammingDist_add_two_mul_inter`, `graphHammingDistReal_nonneg`, `graphHammingDistReal_self`,
  `graphHammingDistReal_comm`, `graphHammingDistReal_eq_zero_iff`,
  `graphHammingDistReal_triangle`, `graphHammingDistReal_eq_sub`,
  `graphHammingDistReal_eq_sum_lt`, `graphHammingDist_eq_hammingDist`,
  `abs_sub_card_edgeFinset_le_graphHammingDist`,
  `abs_sub_card_edgeFinset_le_graphHammingDistReal`.
- **Adjacency spectral pseudometric, cospectral witnesses, and spectral edge identity**:
  `adjEigenvec`, `adjEigenvec_def`, `adjEigenvec_eq_toLp`, `ofLp_adjEigenvec`, `adjEigenvec_bot`,
  `adjEigenvec_eq_of_iso`, `adjSpectralDist`, `adjSpectralDist_def`,
  `adjSpectralDist_eq_spectralDist`, `adjSpectralDist_eq_norm_sub`, `adjSpectralDist_sq`,
  `adjSpectralDist_nonneg`, `adjSpectralDist_self`, `adjSpectralDist_comm`,
  `adjSpectralDist_triangle`, `adjSpectralDist_bot_left`, `adjSpectralDist_bot_right`,
  `adjSpectralDist_eq_zero_iff_charpoly_eq`, `adjSpectralDist_eq_zero_iff_adjEigenvec_eq`,
  `exists_ne_adjSpectralDist_eq_zero_fin_three`,
  `exists_not_iso_adjSpectralDist_eq_zero_fin_five`,
  `two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec`,
  `card_edgeFinset_eq_half_norm_sq_adjEigenvec`.

## Source correspondence

Corresponds to `arXiv:2105.14397` (`sparsity.tex`, §§1–3, §4.2, §4.4):
- `\label{sample-frechet-mean}`, `\label{sample-frechet-median}`, `\label{sampleFrechetFunction}`,
  `\label{def-mean-spectral}`, `\label{def-median-spectral}`: `sampleFrechetFun`,
  `IsSampleFrechetMinimizer`, `IsSampleFrechetMean`, `IsSampleFrechetMedian`,
  `exists_isSampleFrechetMinimizer`, `exists_isSampleFrechetMean`, `exists_isSampleFrechetMedian`,
  `empiricalBarycenterMeasure`, `isSampleFrechetMinimizer_dist_iff_isFrechetBarycenter`.
- `\label{adjacency_matrices}` and §2 edge-volume equation:
  `sum_sum_adjMatrix_eq_two_mul_card_edgeFinset`, `card_edgeFinset_eq_half_sum_adjMatrix`,
  `card_edgeFinset_eq_sum_lt_adjMatrix`.
- `\label{Hamming_edges}`: `graphHammingDist`, `graphHammingDistReal`,
  `graphHammingDist_add_two_mul_inter`, `graphHammingDistReal_eq_sub`,
  `graphHammingDistReal_eq_sum_lt`, `graphHammingDist_eq_hammingDist`.
- `\label{distance}` and `\label{realisable}`: `adjEigenvec`, `adjSpectralDist`,
  `adjSpectralDist_eq_norm_sub`, `adjSpectralDist_self`, `adjSpectralDist_comm`,
  `adjSpectralDist_triangle`, `exists_ne_adjSpectralDist_eq_zero_fin_three`,
  `exists_not_iso_adjSpectralDist_eq_zero_fin_five`.
- `\label{ebar}`: `sampleEdgeMean`, `sampleEdgeVar`, `sampleEdgeVar_eq_centered`, `sampleEdgeStd`.
- `\label{lower-bound-hamming}`: `abs_sub_card_edgeFinset_le_graphHammingDist`,
  `abs_sub_card_edgeFinset_le_graphHammingDistReal`.
- `\label{edges-eigenval}`: `two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec`,
  `card_edgeFinset_eq_half_norm_sq_adjEigenvec`.
-/

public section

namespace Papers.arxiv_2105_14397

open SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Sample Fréchet Dispersion Functions, Minimizers, and Measure-Theoretic Bridge -/

section SampleFrechet

/-- The sample Fréchet dispersion function `(Fintype.card ι : ℝ)⁻¹ * ∑ k, d x (sample k) ^ q`
of a finite sample `sample : ι → X` with respect to a dissimilarity `d : X → X → ℝ` and
exponent `q : ℕ`. -/
noncomputable def sampleFrechetFun {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℕ)
    (sample : ι → X) (x : X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, d x (sample k) ^ q

/-- Definitional expansion of `sampleFrechetFun`. -/
theorem sampleFrechetFun_def {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℕ)
    (sample : ι → X) (x : X) :
    sampleFrechetFun d q sample x = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, d x (sample k) ^ q := by
  rfl

/-- At exponent `q = 1`, `sampleFrechetFun` evaluates to the sample average dissimilarity
`(Fintype.card ι : ℝ)⁻¹ * ∑ k, d x (sample k)`. -/
theorem sampleFrechetFun_one {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (sample : ι → X)
    (x : X) :
    sampleFrechetFun d 1 sample x = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, d x (sample k) := by
  simp [sampleFrechetFun_def]

/-- At exponent `q = 2`, `sampleFrechetFun` evaluates to the sample average squared dissimilarity
`(Fintype.card ι : ℝ)⁻¹ * ∑ k, d x (sample k) ^ 2`. -/
theorem sampleFrechetFun_two {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (sample : ι → X)
    (x : X) :
    sampleFrechetFun d 2 sample x = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, d x (sample k) ^ 2 := by
  rfl

/-- When `d x (sample k)` is nonnegative for every sample index `k`, `sampleFrechetFun d q sample x`
is nonnegative. -/
theorem sampleFrechetFun_nonneg {X ι : Type*} [Fintype ι] {d : X → X → ℝ} (q : ℕ)
    (sample : ι → X) (x : X) (hd : ∀ k : ι, 0 ≤ d x (sample k)) :
    0 ≤ sampleFrechetFun d q sample x := by
  rw [sampleFrechetFun_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ pow_nonneg (hd k) q)

/-- Congruence of `sampleFrechetFun` under pointwise agreement of dissimilarities along the
sample. -/
theorem sampleFrechetFun_congr_dist {X ι : Type*} [Fintype ι] {d₁ d₂ : X → X → ℝ} (q : ℕ)
    (sample : ι → X) (x : X) (h : ∀ k : ι, d₁ x (sample k) = d₂ x (sample k)) :
    sampleFrechetFun d₁ q sample x = sampleFrechetFun d₂ q sample x := by
  rw [sampleFrechetFun_def, sampleFrechetFun_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]

/-- A point `x : X` is a sample Fréchet minimizer of order `q` for `sample : ι → X` under `d`
if `sampleFrechetFun d q sample x ≤ sampleFrechetFun d q sample y` for every `y : X`. -/
def IsSampleFrechetMinimizer {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℕ)
    (sample : ι → X) (x : X) : Prop :=
  ∀ y : X, sampleFrechetFun d q sample x ≤ sampleFrechetFun d q sample y

/-- Definitional expansion of `IsSampleFrechetMinimizer`. -/
theorem isSampleFrechetMinimizer_def {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℕ)
    (sample : ι → X) (x : X) :
    IsSampleFrechetMinimizer d q sample x =
      (∀ y : X, sampleFrechetFun d q sample x ≤ sampleFrechetFun d q sample y) := by
  rfl

@[simp, grind =]
theorem isSampleFrechetMinimizer_iff {X ι : Type*} [Fintype ι] {d : X → X → ℝ} {q : ℕ}
    {sample : ι → X} {x : X} :
    IsSampleFrechetMinimizer d q sample x ↔
      ∀ y : X, sampleFrechetFun d q sample x ≤ sampleFrechetFun d q sample y :=
  Iff.rfl

/-- On a nonempty sample index type `ι`, `x` minimizes `sampleFrechetFun d q sample` if and only if
`x` minimizes the unnormalized sum `∑ k, d · (sample k) ^ q`. -/
theorem isSampleFrechetMinimizer_iff_sum_le {X ι : Type*} [Fintype ι] [Nonempty ι]
    {d : X → X → ℝ} {q : ℕ} {sample : ι → X} {x : X} :
    IsSampleFrechetMinimizer d q sample x ↔
      ∀ y : X, ∑ k : ι, d x (sample k) ^ q ≤ ∑ k : ι, d y (sample k) ^ q := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [isSampleFrechetMinimizer_iff]
  refine forall_congr' fun y ↦ ?_
  rw [sampleFrechetFun_def, sampleFrechetFun_def, inv_mul_le_iff₀ hpos,
    mul_inv_cancel_left₀ hpos.ne']

/-- A point `x : X` is a **sample Fréchet mean** of `sample : ι → X` under `d` if it minimizes
`sampleFrechetFun d 2 sample`. -/
def IsSampleFrechetMean {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (sample : ι → X) (x : X) :
    Prop :=
  IsSampleFrechetMinimizer d 2 sample x

/-- Definitional expansion of `IsSampleFrechetMean`. -/
theorem isSampleFrechetMean_def {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (sample : ι → X)
    (x : X) :
    IsSampleFrechetMean d sample x = IsSampleFrechetMinimizer d 2 sample x := by
  rfl

@[simp, grind =]
theorem isSampleFrechetMean_iff {X ι : Type*} [Fintype ι] {d : X → X → ℝ} {sample : ι → X}
    {x : X} :
    IsSampleFrechetMean d sample x ↔
      ∀ y : X, sampleFrechetFun d 2 sample x ≤ sampleFrechetFun d 2 sample y :=
  Iff.rfl

/-- On a nonempty sample index type `ι`, `x` is a sample Fréchet mean if and only if `x` minimizes
`∑ k, d · (sample k) ^ 2`. -/
theorem isSampleFrechetMean_iff_sum_le {X ι : Type*} [Fintype ι] [Nonempty ι]
    {d : X → X → ℝ} {sample : ι → X} {x : X} :
    IsSampleFrechetMean d sample x ↔
      ∀ y : X, ∑ k : ι, d x (sample k) ^ 2 ≤ ∑ k : ι, d y (sample k) ^ 2 := by
  rw [isSampleFrechetMean_def, isSampleFrechetMinimizer_iff_sum_le]

/-- A point `x : X` is a **sample Fréchet median** of `sample : ι → X` under `d` if it minimizes
`sampleFrechetFun d 1 sample`. -/
def IsSampleFrechetMedian {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (sample : ι → X) (x : X) :
    Prop :=
  IsSampleFrechetMinimizer d 1 sample x

/-- Definitional expansion of `IsSampleFrechetMedian`. -/
theorem isSampleFrechetMedian_def {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (sample : ι → X)
    (x : X) :
    IsSampleFrechetMedian d sample x = IsSampleFrechetMinimizer d 1 sample x := by
  rfl

@[simp, grind =]
theorem isSampleFrechetMedian_iff {X ι : Type*} [Fintype ι] {d : X → X → ℝ} {sample : ι → X}
    {x : X} :
    IsSampleFrechetMedian d sample x ↔
      ∀ y : X, sampleFrechetFun d 1 sample x ≤ sampleFrechetFun d 1 sample y :=
  Iff.rfl

/-- On a nonempty sample index type `ι`, `x` is a sample Fréchet median if and only if `x`
minimizes `∑ k, d · (sample k)`. -/
theorem isSampleFrechetMedian_iff_sum_le {X ι : Type*} [Fintype ι] [Nonempty ι]
    {d : X → X → ℝ} {sample : ι → X} {x : X} :
    IsSampleFrechetMedian d sample x ↔
      ∀ y : X, ∑ k : ι, d x (sample k) ≤ ∑ k : ι, d y (sample k) := by
  rw [isSampleFrechetMedian_def, isSampleFrechetMinimizer_iff_sum_le]
  simp only [pow_one]

/-- Every nonempty finite carrier `X` admits a sample Fréchet minimizer of order `q` for any
dissimilarity `d` and finite sample `sample : ι → X`. -/
theorem exists_isSampleFrechetMinimizer {X ι : Type*} [Finite X] [Nonempty X] [Fintype ι]
    (d : X → X → ℝ) (q : ℕ) (sample : ι → X) :
    ∃ x : X, IsSampleFrechetMinimizer d q sample x := by
  cases nonempty_fintype X
  obtain ⟨x, -, hx⟩ :=
    Finset.exists_min_image Finset.univ (sampleFrechetFun d q sample) Finset.univ_nonempty
  exact ⟨x, fun y ↦ hx y (Finset.mem_univ y)⟩

/-- Every nonempty finite carrier `X` admits a sample Fréchet mean for any dissimilarity `d` and
finite sample `sample : ι → X`. -/
theorem exists_isSampleFrechetMean {X ι : Type*} [Finite X] [Nonempty X] [Fintype ι]
    (d : X → X → ℝ) (sample : ι → X) :
    ∃ x : X, IsSampleFrechetMean d sample x :=
  exists_isSampleFrechetMinimizer d 2 sample

/-- Every nonempty finite carrier `X` admits a sample Fréchet median for any dissimilarity `d` and
finite sample `sample : ι → X`. -/
theorem exists_isSampleFrechetMedian {X ι : Type*} [Finite X] [Nonempty X] [Fintype ι]
    (d : X → X → ℝ) (sample : ι → X) :
    ∃ x : X, IsSampleFrechetMedian d sample x :=
  exists_isSampleFrechetMinimizer d 1 sample

/-- The uniform empirical measure `(Fintype.card ι : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (sample k)`
associated with a finite sample `sample : ι → X` in a measurable space `X`. -/
noncomputable def empiricalBarycenterMeasure {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (sample : ι → X) : MeasureTheory.Measure X :=
  ((Fintype.card ι : ℝ≥0)⁻¹) • ∑ k : ι, MeasureTheory.Measure.dirac (sample k)

/-- Definitional expansion of `empiricalBarycenterMeasure`. -/
theorem empiricalBarycenterMeasure_def {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (sample : ι → X) :
    empiricalBarycenterMeasure sample =
      ((Fintype.card ι : ℝ≥0)⁻¹) • ∑ k : ι, MeasureTheory.Measure.dirac (sample k) := by
  rfl

/-- For a nonempty finite index type `ι`, `empiricalBarycenterMeasure sample` is a probability
measure. -/
instance isProbabilityMeasure_empiricalBarycenterMeasure {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [Nonempty ι] (sample : ι → X) :
    MeasureTheory.IsProbabilityMeasure (empiricalBarycenterMeasure sample) := by
  rw [empiricalBarycenterMeasure_def, Finset.smul_sum]
  refine TauCeti.isProbabilityMeasure_sum_smul_dirac ?_ sample
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- In a pseudometric space whose open sets are measurable, a point `x` minimizes the sample
Fréchet objective `sampleFrechetFun Dist.dist q sample` (with `1 ≤ q` and nonempty finite index
type `ι`) if and only if `x` is a measure-theoretic `q`-Fréchet barycenter of
`empiricalBarycenterMeasure sample` in the sense of `TauCeti.IsFrechetBarycenter`. -/
theorem isSampleFrechetMinimizer_dist_iff_isFrechetBarycenter {X ι : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype ι] [Nonempty ι]
    (sample : ι → X) {q : ℕ} (hq : 1 ≤ q) (x : X) :
    IsSampleFrechetMinimizer Dist.dist q sample x ↔
      TauCeti.IsFrechetBarycenter (q : ℝ≥0∞) (empiricalBarycenterMeasure sample) x := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hq)
  have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hq_ge : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := Nat.one_le_cast.mpr hq
  let w : ι → ℝ≥0 := fun _ ↦ (Fintype.card ι : ℝ≥0)⁻¹
  have hmeas_eq :
      empiricalBarycenterMeasure sample =
        ∑ k : ι, w k • MeasureTheory.Measure.dirac (sample k) := by
    rw [empiricalBarycenterMeasure_def, Finset.smul_sum]
  have hm (z : X) :
      AEMeasurable (fun y ↦ EDist.edist z y) (empiricalBarycenterMeasure sample) :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hrad_x₀ :
      TauCeti.frechetRadius (q : ℝ≥0∞) (empiricalBarycenterMeasure sample) x ≠ ⊤ := by
    rw [hmeas_eq]
    exact TauCeti.frechetRadius_sum_smul_dirac_ne_top w sample x
  have hrad :
      TauCeti.frechetRadius (q : ℝ≥0∞) (empiricalBarycenterMeasure sample) x ≠ ⊤ :=
    TauCeti.frechetRadius_ne_top_of_ne_top hq_ge (empiricalBarycenterMeasure sample) hrad_x₀ x
  let valNN (z : X) : ℝ≥0 := (Fintype.card ι : ℝ≥0)⁻¹ * ∑ k : ι, nndist z (sample k) ^ q
  have hpow_eq (z : X) :
      TauCeti.frechetPower (q : ℝ≥0∞) (empiricalBarycenterMeasure sample) z =
        ((valNN z : ℝ≥0) : ℝ≥0∞) := by
    rw [hmeas_eq, TauCeti.frechetPower_sum_smul_dirac]
    simp only [valNN, Finset.mul_sum, ENNReal.smul_def, smul_eq_mul, w, edist_nndist,
      ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    push_cast
    rfl
  have hreal_eq (z : X) : sampleFrechetFun Dist.dist q sample z = (valNN z : ℝ) := by
    simp only [sampleFrechetFun_def, valNN, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
      NNReal.coe_sum, NNReal.coe_pow, coe_nndist]
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le hq0 hq_top hm,
    and_iff_right hrad, isSampleFrechetMinimizer_iff]
  refine forall_congr' fun y ↦ ?_
  rw [hpow_eq x, hpow_eq y, hreal_eq x, hreal_eq y, ENNReal.coe_le_coe, NNReal.coe_le_coe]

end SampleFrechet

/-! ### 2. Edge Counts, Adjacency-Matrix Identities, and Sample Edge Statistics -/

section EdgeMatrixIdentities

private lemma card_edgeFinset_congr {V : Type*} (G : SimpleGraph V)
    (i₁ i₂ : Fintype G.edgeSet) :
    (@edgeFinset V G i₁).card = (@edgeFinset V G i₂).card := by
  congr 1
  ext e
  simp

private lemma sum_sum_eq_two_nsmul_sum_lt {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → Fin n → M) (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 2 • ∑ i : Fin n, ∑ j : Fin n with i < j, f i j := by
  have hrow (i : Fin n) :
      ∑ j : Fin n, f i j =
        (∑ j : Fin n with i < j, f i j) + ∑ j : Fin n with j < i, f i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ i < j)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun j : Fin n ↦ ¬ i < j) (fun j : Fin n ↦ j = i)]
    have hdiag_sum :
        ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ ¬ i < j).filter (fun j ↦ j = i), f i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hj
        exact hdiag j
    have hlt_filter :
        (Finset.univ.filter fun j : Fin n ↦ ¬ i < j).filter (fun j ↦ ¬ j = i) =
          Finset.univ.filter (fun j : Fin n ↦ j < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hdiag_sum, zero_add, hlt_filter]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n with j < i, f i j) =
        ∑ i : Fin n, ∑ j : Fin n with i < j, f i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i < j <;> simp [hij, hsymm j i]
  simp_rw [hrow, Finset.sum_add_distrib, hswap, two_nsmul]

private lemma map_adjMatrix_natCast {V R : Type*} [Semiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    ((G.adjMatrix ℕ u v : ℕ) : R) = G.adjMatrix R u v := by
  simp only [adjMatrix_apply]
  split_ifs <;> simp

/-- Over any semiring `R`, the sum of all entries of the adjacency matrix `G.adjMatrix R` equals
twice the number of edges of `G`. -/
theorem sum_sum_adjMatrix_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, G.adjMatrix R u v = 2 * (G.edgeFinset.card : R) := by
  have hdeg (u : V) : ∑ v : V, G.adjMatrix R u v = (G.degree u : R) := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    simp [adjMatrix_apply, Finset.sum_boole]
  simp_rw [hdeg, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- Over `ℝ`, the number of edges of a finite simple graph `G` equals half the sum of all entries
of `G.adjMatrix ℝ`. -/
theorem card_edgeFinset_eq_half_sum_adjMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) = (∑ u : V, ∑ v : V, G.adjMatrix ℝ u v) / 2 := by
  have h := sum_sum_adjMatrix_eq_two_mul_card_edgeFinset G ℝ
  linarith

/-- For a simple graph `G` on `Fin n` and any semiring `R`, the number of edges of `G` (cast to
`R`) equals the strict upper-triangular sum `∑ i, ∑ j with i < j, G.adjMatrix R i j`. -/
theorem card_edgeFinset_eq_sum_lt_adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (R : Type*)
    [Semiring R] [DecidableRel G.Adj] :
    (G.edgeFinset.card : R) = ∑ i : Fin n, ∑ j : Fin n with i < j, G.adjMatrix R i j := by
  have hnat : G.edgeFinset.card = ∑ i : Fin n, ∑ j : Fin n with i < j, G.adjMatrix ℕ i j := by
    have h2 := sum_sum_adjMatrix_eq_two_mul_card_edgeFinset G ℕ
    rw [sum_sum_eq_two_nsmul_sum_lt (G.adjMatrix ℕ)
      (fun i j ↦ by simp [adjMatrix_apply, adj_comm])
      (fun i ↦ by simp [adjMatrix_apply]), smul_eq_mul, Nat.cast_id] at h2
    omega
  calc
    (G.edgeFinset.card : R)
        = ((∑ i : Fin n, ∑ j : Fin n with i < j, G.adjMatrix ℕ i j : ℕ) : R) := by rw [hnat]
    _ = ∑ i : Fin n, ∑ j : Fin n with i < j, G.adjMatrix R i j := by
          simp only [Nat.cast_sum, map_adjMatrix_natCast]

/-- For two simple graphs `G` and `H` on `Fin n` and any semiring `R`, the cardinality of the edge
intersection `G.edgeFinset ∩ H.edgeFinset` (cast to `R`) equals the strict upper-triangular sum
`∑ i, ∑ j with i < j, G.adjMatrix R i j * H.adjMatrix R i j`. -/
theorem card_inter_edgeFinset_eq_sum_lt_mul_adjMatrix {n : ℕ} (G H : SimpleGraph (Fin n))
    (R : Type*) [Semiring R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G.edgeFinset ∩ H.edgeFinset).card : R) =
      ∑ i : Fin n, ∑ j : Fin n with i < j, G.adjMatrix R i j * H.adjMatrix R i j := by
  let instInf : DecidableRel (G ⊓ H).Adj := Classical.decRel (G ⊓ H).Adj
  have h1 : (G.edgeFinset ∩ H.edgeFinset).card = (G ⊓ H).edgeFinset.card := by
    congr 1
    ext e
    simp
  have h2 := @card_edgeFinset_eq_sum_lt_adjMatrix n (G ⊓ H) R _ instInf
  refine (congrArg (Nat.cast (R := R)) (h1.trans (card_edgeFinset_congr (G ⊓ H) _ _))).trans
    (h2.trans ?_)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjMatrix_apply, adjMatrix_apply, adjMatrix_apply]
  by_cases hG : G.Adj i j <;> by_cases hH : H.Adj i j <;> simp [hG, hH]

end EdgeMatrixIdentities

section SampleEdgeStats

/-- The sample mean number of edges `(Fintype.card ι : ℝ)⁻¹ * ∑ k, #(sample k).edgeFinset` of a
finite sample of simple graphs `sample : ι → SimpleGraph V`. -/
noncomputable def sampleEdgeMean {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι,
    ((@edgeFinset V (sample k)
      (let _inst : DecidableRel (sample k).Adj := Classical.decRel (sample k).Adj
       inferInstance)).card : ℝ)

/-- Expansion of `sampleEdgeMean` in terms of `(sample k).edgeFinset.card`. -/
theorem sampleEdgeMean_def {V ι : Type*} [Fintype V] [Fintype ι] (sample : ι → SimpleGraph V)
    [∀ k, Fintype (sample k).edgeSet] :
    sampleEdgeMean sample =
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ((sample k).edgeFinset.card : ℝ) := by
  dsimp only [sampleEdgeMean]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [card_edgeFinset_congr (sample k)]

/-- The sample mean number of edges is always nonnegative. -/
theorem sampleEdgeMean_nonneg {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    0 ≤ sampleEdgeMean sample := by
  classical
  rw [sampleEdgeMean_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- On a nonempty sample index type `ι`, if every sampled graph has at most `c` edges, then
`sampleEdgeMean sample ≤ c`. -/
theorem sampleEdgeMean_le_of_forall_le {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] {c : ℝ}
    (h : ∀ k : ι, ((sample k).edgeFinset.card : ℝ) ≤ c) :
    sampleEdgeMean sample ≤ c := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [sampleEdgeMean_def, inv_mul_le_iff₀ hpos]
  calc
    ∑ k : ι, ((sample k).edgeFinset.card : ℝ)
        ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ ↦ h k
    _ = (Fintype.card ι : ℝ) * c := by simp

/-- The sample mean number of edges of an identically edgeless sample is `0`. -/
@[simp]
theorem sampleEdgeMean_bot {V ι : Type*} [Fintype V] [Fintype ι] :
    sampleEdgeMean (fun _ : ι ↦ (⊥ : SimpleGraph V)) = 0 := by
  rw [sampleEdgeMean_def]
  simp

/-- In any nonempty finite sample of simple graphs, at least one sampled graph has edge count at
most `sampleEdgeMean sample`. -/
theorem exists_card_edgeFinset_le_sampleEdgeMean {V ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] :
    ∃ k : ι, ((sample k).edgeFinset.card : ℝ) ≤ sampleEdgeMean sample := by
  by_contra! hlt
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_lt :
      ∑ _k : ι, sampleEdgeMean sample < ∑ k : ι, ((sample k).edgeFinset.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hlt k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleEdgeMean_def,
    mul_inv_cancel_left₀ hne] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- The sample variance of the number of edges
`(Fintype.card ι : ℝ)⁻¹ * ∑ k, (#(sample k).edgeFinset : ℝ) ^ 2 - sampleEdgeMean sample ^ 2`. -/
noncomputable def sampleEdgeVar {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι,
    ((@edgeFinset V (sample k)
      (let _inst : DecidableRel (sample k).Adj := Classical.decRel (sample k).Adj
       inferInstance)).card : ℝ) ^ 2 -
    sampleEdgeMean sample ^ 2

/-- Expansion of `sampleEdgeVar` in terms of `(sample k).edgeFinset.card`. -/
theorem sampleEdgeVar_def {V ι : Type*} [Fintype V] [Fintype ι] (sample : ι → SimpleGraph V)
    [∀ k, Fintype (sample k).edgeSet] :
    sampleEdgeVar sample =
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ((sample k).edgeFinset.card : ℝ) ^ 2 -
        sampleEdgeMean sample ^ 2 := by
  dsimp only [sampleEdgeVar]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by rw [card_edgeFinset_congr (sample k)]

/-- Centered second-moment identity expressing `sampleEdgeVar sample` as
`(Fintype.card ι : ℝ)⁻¹ * ∑ k, ((#(sample k).edgeFinset : ℝ) - sampleEdgeMean sample) ^ 2`. -/
theorem sampleEdgeVar_eq_centered {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] :
    sampleEdgeVar sample =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ k : ι, (((sample k).edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp [sampleEdgeVar_def, sampleEdgeMean_def]
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum :
        ∑ k : ι, ((sample k).edgeFinset.card : ℝ) =
          (Fintype.card ι : ℝ) * sampleEdgeMean sample := by
      rw [sampleEdgeMean_def, mul_inv_cancel_left₀ hN]
    have hexp :
        ∑ k : ι, (((sample k).edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 =
          (∑ k : ι, ((sample k).edgeFinset.card : ℝ) ^ 2) -
            2 * sampleEdgeMean sample * (∑ k : ι, ((sample k).edgeFinset.card : ℝ)) +
              (Fintype.card ι : ℝ) * sampleEdgeMean sample ^ 2 := by
      have hterm (k : ι) :
          (((sample k).edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 =
            ((sample k).edgeFinset.card : ℝ) ^ 2 -
              2 * sampleEdgeMean sample * ((sample k).edgeFinset.card : ℝ) +
                sampleEdgeMean sample ^ 2 := by
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [sampleEdgeVar_def, hexp, hsum]
    field_simp [hN]
    ring

/-- The sample variance of the number of edges is always nonnegative. -/
theorem sampleEdgeVar_nonneg {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    0 ≤ sampleEdgeVar sample := by
  classical
  rw [sampleEdgeVar_eq_centered]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a nonempty sample index type `ι`, `sampleEdgeVar sample = 0` if and only if every sampled
graph has edge count equal to `sampleEdgeMean sample`. -/
theorem sampleEdgeVar_eq_zero_iff {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] :
    sampleEdgeVar sample = 0 ↔
      ∀ k : ι, ((sample k).edgeFinset.card : ℝ) = sampleEdgeMean sample := by
  have hinv_ne : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [sampleEdgeVar_eq_centered, mul_eq_zero, or_iff_right hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k))),
    fun h k _ ↦ by rw [h k, sub_self, zero_pow two_ne_zero]⟩

/-- The sample variance of the number of edges of an identically edgeless sample is `0`. -/
@[simp]
theorem sampleEdgeVar_bot {V ι : Type*} [Fintype V] [Fintype ι] :
    sampleEdgeVar (fun _ : ι ↦ (⊥ : SimpleGraph V)) = 0 := by
  rw [sampleEdgeVar_def]
  simp

/-- If every sampled graph has edge count at most `c`, then `sampleEdgeVar sample ≤ c ^ 2`. -/
theorem sampleEdgeVar_le_of_forall_le {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] {c : ℝ}
    (h : ∀ k : ι, ((sample k).edgeFinset.card : ℝ) ≤ c) :
    sampleEdgeVar sample ≤ c ^ 2 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [sampleEdgeVar_def, sampleEdgeMean_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    exact sq_nonneg c
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsq_le :
        (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ((sample k).edgeFinset.card : ℝ) ^ 2 ≤ c ^ 2 := by
      rw [inv_mul_le_iff₀ hpos]
      calc
        ∑ k : ι, ((sample k).edgeFinset.card : ℝ) ^ 2
            ≤ ∑ _k : ι, c ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (h k) 2
        _ = (Fintype.card ι : ℝ) * c ^ 2 := by simp
    rw [sampleEdgeVar_def]
    linarith [sq_nonneg (sampleEdgeMean sample)]

/-- The sample standard deviation `√(sampleEdgeVar sample)` of the number of edges of a finite
sample of simple graphs. -/
noncomputable def sampleEdgeStd {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) : ℝ :=
  Real.sqrt (sampleEdgeVar sample)

/-- Definitional expansion of `sampleEdgeStd`. -/
theorem sampleEdgeStd_def {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    sampleEdgeStd sample = Real.sqrt (sampleEdgeVar sample) := by
  rfl

/-- The sample standard deviation of the number of edges is always nonnegative. -/
theorem sampleEdgeStd_nonneg {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    0 ≤ sampleEdgeStd sample :=
  Real.sqrt_nonneg _

/-- Squaring `sampleEdgeStd sample` recovers `sampleEdgeVar sample`. -/
@[simp]
theorem sq_sampleEdgeStd {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    sampleEdgeStd sample ^ 2 = sampleEdgeVar sample :=
  Real.sq_sqrt (sampleEdgeVar_nonneg sample)

/-- On a nonempty sample index type `ι`, `sampleEdgeStd sample = 0` if and only if every sampled
graph has edge count equal to `sampleEdgeMean sample`. -/
theorem sampleEdgeStd_eq_zero_iff {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] :
    sampleEdgeStd sample = 0 ↔
      ∀ k : ι, ((sample k).edgeFinset.card : ℝ) = sampleEdgeMean sample := by
  rw [sampleEdgeStd_def, Real.sqrt_eq_zero (sampleEdgeVar_nonneg sample),
    sampleEdgeVar_eq_zero_iff]

/-- The sample standard deviation of the number of edges of an identically edgeless sample is `0`.
-/
@[simp]
theorem sampleEdgeStd_bot {V ι : Type*} [Fintype V] [Fintype ι] :
    sampleEdgeStd (fun _ : ι ↦ (⊥ : SimpleGraph V)) = 0 := by
  simp [sampleEdgeStd_def]

/-- If `0 ≤ c` and every sampled graph has edge count at most `c`, then
`sampleEdgeStd sample ≤ c`. -/
theorem sampleEdgeStd_le_of_forall_le {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k : ι, ((sample k).edgeFinset.card : ℝ) ≤ c) :
    sampleEdgeStd sample ≤ c := by
  rw [sampleEdgeStd_def, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt (sampleEdgeVar_le_of_forall_le sample h)

end SampleEdgeStats

/-! ### 3. Graph Hamming Distance and Edge-Count Lower Bound -/

section GraphHammingDist

/-- The graph Hamming distance `#(symmDiff G.edgeFinset H.edgeFinset)` between two simple graphs
`G` and `H` on a finite vertex type `V`, counting unordered vertex pairs whose adjacency differs
between `G` and `H`. -/
noncomputable def graphHammingDist {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℕ :=
  let _instV : DecidableEq V := Classical.decEq V
  let _instG : DecidableRel G.Adj := Classical.decRel G.Adj
  let _instH : DecidableRel H.Adj := Classical.decRel H.Adj
  (symmDiff G.edgeFinset H.edgeFinset).card

/-- Real-valued graph Hamming distance `(graphHammingDist G H : ℝ)`. -/
noncomputable def graphHammingDistReal {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℝ :=
  (graphHammingDist G H : ℝ)

/-- Expansion of `graphHammingDist` as `(symmDiff G.edgeFinset H.edgeFinset).card`
under arbitrary `DecidableEq` and `DecidableRel` instances. -/
theorem graphHammingDist_def {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphHammingDist G H = (symmDiff G.edgeFinset H.edgeFinset).card := by
  dsimp only [graphHammingDist]
  congr 1
  ext e
  simp only [@Finset.mem_symmDiff, mem_edgeFinset]

/-- Definitional expansion of `graphHammingDistReal`. -/
theorem graphHammingDistReal_def {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphHammingDistReal G H = (graphHammingDist G H : ℝ) := by
  rfl

@[simp]
theorem graphHammingDist_self {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphHammingDist G G = 0 := by
  classical
  rw [graphHammingDist_def, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]

/-- Symmetry of the graph Hamming distance. -/
theorem graphHammingDist_comm {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphHammingDist G H = graphHammingDist H G := by
  classical
  rw [graphHammingDist_def, graphHammingDist_def, symmDiff_comm]

/-- The graph Hamming distance between `G` and `H` vanishes if and only if `G = H`. -/
@[simp, grind =]
theorem graphHammingDist_eq_zero_iff {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphHammingDist G H = 0 ↔ G = H := by
  classical
  rw [graphHammingDist_def, Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot,
    edgeFinset_inj]

/-- Triangle inequality for the graph Hamming distance. -/
theorem graphHammingDist_triangle {V : Type*} [Fintype V] (G H K : SimpleGraph V) :
    graphHammingDist G K ≤ graphHammingDist G H + graphHammingDist H K := by
  classical
  rw [graphHammingDist_def, graphHammingDist_def, graphHammingDist_def]
  exact (Finset.card_le_card (symmDiff_triangle G.edgeFinset H.edgeFinset K.edgeFinset)).trans
    (Finset.card_union_le _ _)

/-- The graph Hamming distance from the edgeless graph `⊥` to `G` equals `#G.edgeFinset`. -/
@[simp]
theorem graphHammingDist_bot_left {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphHammingDist ⊥ G = G.edgeFinset.card := by
  classical
  rw [graphHammingDist_def]
  congr 1
  ext e
  simp [@Finset.mem_symmDiff]

/-- The graph Hamming distance from `G` to the edgeless graph `⊥` equals `#G.edgeFinset`. -/
@[simp]
theorem graphHammingDist_bot_right {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphHammingDist G ⊥ = G.edgeFinset.card := by
  rw [graphHammingDist_comm, graphHammingDist_bot_left]

/-- Symmetric-difference cardinality identity relating `graphHammingDist G H` and the number of
common edges `#(G.edgeFinset ∩ H.edgeFinset)` to `#G.edgeFinset + #H.edgeFinset`. -/
theorem graphHammingDist_add_two_mul_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphHammingDist G H + 2 * (G.edgeFinset ∩ H.edgeFinset).card =
      G.edgeFinset.card + H.edgeFinset.card := by
  rw [graphHammingDist_def, Finset.symmDiff_def,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hG := Finset.card_sdiff_add_card_inter G.edgeFinset H.edgeFinset
  have hH := Finset.card_sdiff_add_card_inter H.edgeFinset G.edgeFinset
  rw [Finset.inter_comm H.edgeFinset G.edgeFinset] at hH
  omega

/-- The real-valued graph Hamming distance is always nonnegative. -/
theorem graphHammingDistReal_nonneg {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    0 ≤ graphHammingDistReal G H :=
  Nat.cast_nonneg _

@[simp]
theorem graphHammingDistReal_self {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphHammingDistReal G G = 0 := by
  simp [graphHammingDistReal_def]

/-- Symmetry of the real-valued graph Hamming distance. -/
theorem graphHammingDistReal_comm {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphHammingDistReal G H = graphHammingDistReal H G := by
  rw [graphHammingDistReal_def, graphHammingDistReal_def, graphHammingDist_comm]

@[simp, grind =]
theorem graphHammingDistReal_eq_zero_iff {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphHammingDistReal G H = 0 ↔ G = H := by
  rw [graphHammingDistReal_def, Nat.cast_eq_zero, graphHammingDist_eq_zero_iff]

/-- Triangle inequality for the real-valued graph Hamming distance. -/
theorem graphHammingDistReal_triangle {V : Type*} [Fintype V] (G H K : SimpleGraph V) :
    graphHammingDistReal G K ≤ graphHammingDistReal G H + graphHammingDistReal H K := by
  rw [graphHammingDistReal_def, graphHammingDistReal_def, graphHammingDistReal_def]
  exact_mod_cast graphHammingDist_triangle G H K

/-- Real identity expressing `graphHammingDistReal G H` as
`(#G.edgeFinset : ℝ) + (#H.edgeFinset : ℝ) - 2 * (#(G.edgeFinset ∩ H.edgeFinset) : ℝ)`. -/
theorem graphHammingDistReal_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphHammingDistReal G H =
      (G.edgeFinset.card : ℝ) + (H.edgeFinset.card : ℝ) -
        2 * ((G.edgeFinset ∩ H.edgeFinset).card : ℝ) := by
  have h :
      (graphHammingDist G H : ℝ) + 2 * ((G.edgeFinset ∩ H.edgeFinset).card : ℝ) =
        (G.edgeFinset.card : ℝ) + (H.edgeFinset.card : ℝ) := by
    exact_mod_cast graphHammingDist_add_two_mul_inter G H
  rw [graphHammingDistReal_def]
  linarith

/-- For two simple graphs `G` and `H` on `Fin n`, `graphHammingDistReal G H` equals the strict
upper-triangular sum `∑ i, ∑ j with i < j, |G.adjMatrix ℝ i j - H.adjMatrix ℝ i j|`. -/
theorem graphHammingDistReal_eq_sum_lt {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphHammingDistReal G H =
      ∑ i : Fin n, ∑ j : Fin n with i < j, |G.adjMatrix ℝ i j - H.adjMatrix ℝ i j| := by
  classical
  have hsd_edge :
      (symmDiff G H).edgeFinset = symmDiff G.edgeFinset H.edgeFinset := by
    ext e
    simp only [mem_edgeFinset, @Finset.mem_symmDiff]
    rcases Sym2.mk_surjective e with ⟨⟨i, j⟩, rfl⟩
    simp [symmDiff_def]
  rw [graphHammingDistReal_def, graphHammingDist_def, ← hsd_edge,
    card_edgeFinset_eq_sum_lt_adjMatrix (symmDiff G H) ℝ]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjMatrix_apply, adjMatrix_apply, adjMatrix_apply]
  have hsd : (symmDiff G H).Adj i j ↔ (G.Adj i j ∧ ¬ H.Adj i j) ∨ (H.Adj i j ∧ ¬ G.Adj i j) := by
    simp [symmDiff_def]
  by_cases hG : G.Adj i j <;> by_cases hH : H.Adj i j <;> simp [hsd, hG, hH]

/-- `graphHammingDist G H` coincides with Mathlib's `hammingDist` on the boolean edge-indicator
tuples `{e : Sym2 V // ¬ e.IsDiag} → Bool`. -/
theorem graphHammingDist_eq_hammingDist {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphHammingDist G H =
      hammingDist (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ decide (e.1 ∈ G.edgeSet))
        (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ decide (e.1 ∈ H.edgeSet)) := by
  rw [graphHammingDist_def, hammingDist]
  have hmap :
      ((Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦
          decide (e.1 ∈ G.edgeSet) ≠ decide (e.1 ∈ H.edgeSet)).map
        (Function.Embedding.subtype fun e : Sym2 V ↦ ¬ e.IsDiag)) =
        symmDiff G.edgeFinset H.edgeFinset := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, @Finset.mem_symmDiff, mem_edgeFinset,
      ne_eq, decide_eq_decide]
    constructor
    · rintro ⟨a, _, hiff, rfl⟩
      by_cases hG : a ∈ G.edgeSet
      · exact Or.inl ⟨hG, fun hH ↦ hiff ⟨fun _ ↦ hH, fun _ ↦ hG⟩⟩
      · exact Or.inr ⟨by by_contra hH; exact hiff ⟨fun h ↦ absurd h hG, fun h ↦ absurd h hH⟩, hG⟩
    · rintro (⟨hG, hH⟩ | ⟨hH, hG⟩)
      · exact ⟨e, G.not_isDiag_of_mem_edgeSet hG, fun h ↦ hH (h.mp hG), rfl⟩
      · exact ⟨e, H.not_isDiag_of_mem_edgeSet hH, fun h ↦ hG (h.mpr hH), rfl⟩
  rw [← hmap, Finset.card_map]

private lemma abs_sub_card_edgeFinset_le_aux {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    |(G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)| ≤ (graphHammingDist G H : ℝ) := by
  let _instV : DecidableEq V := Classical.decEq V
  have hid :
      (graphHammingDist G H : ℝ) + 2 * ((G.edgeFinset ∩ H.edgeFinset).card : ℝ) =
        (G.edgeFinset.card : ℝ) + (H.edgeFinset.card : ℝ) := by
    exact_mod_cast graphHammingDist_add_two_mul_inter G H
  have hleG : ((G.edgeFinset ∩ H.edgeFinset).card : ℝ) ≤ (G.edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hleH : ((G.edgeFinset ∩ H.edgeFinset).card : ℝ) ≤ (H.edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The absolute difference between the edge counts of two finite simple graphs is bounded above
by their graph Hamming distance. -/
theorem abs_sub_card_edgeFinset_le_graphHammingDist {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [Fintype G.edgeSet] [Fintype H.edgeSet] :
    |(G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)| ≤ (graphHammingDist G H : ℝ) := by
  let instDG : DecidableRel G.Adj := Classical.decRel G.Adj
  let instDH : DecidableRel H.Adj := Classical.decRel H.Adj
  have h := @abs_sub_card_edgeFinset_le_aux V _ G H instDG instDH
  rwa [card_edgeFinset_congr G _ _, card_edgeFinset_congr H _ _] at h

/-- Real-valued form of `abs_sub_card_edgeFinset_le_graphHammingDist` with `graphHammingDistReal`.
-/
theorem abs_sub_card_edgeFinset_le_graphHammingDistReal {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [Fintype G.edgeSet] [Fintype H.edgeSet] :
    |(G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)| ≤ graphHammingDistReal G H := by
  rw [graphHammingDistReal_def]
  exact abs_sub_card_edgeFinset_le_graphHammingDist G H

end GraphHammingDist

/-! ### 4. Adjacency Spectral Pseudometric, Cospectral Witnesses, and Spectral Edge Identity -/

section AdjacencySpectralPseudometric

section GeneralVertex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered real adjacency eigenvalue vector `λ(G) ∈ EuclideanSpace ℝ (Fin (Fintype.card V))`
of a finite simple graph `G`. -/
noncomputable def adjEigenvec (G : SimpleGraph V) :
    EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  WithLp.toLp 2 (@SimpleGraph.adjEigenvalues V _ _ G (Classical.decRel G.Adj))

/-- Definitional expansion of `adjEigenvec`. -/
theorem adjEigenvec_def (G : SimpleGraph V) :
    adjEigenvec G =
      WithLp.toLp 2 (@SimpleGraph.adjEigenvalues V _ _ G (Classical.decRel G.Adj)) := by
  rfl

/-- `adjEigenvec G` coincides with `WithLp.toLp 2 G.adjEigenvalues` for any `DecidableRel G.Adj`
instance. -/
theorem adjEigenvec_eq_toLp (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjEigenvec G = WithLp.toLp 2 G.adjEigenvalues := by
  rw [adjEigenvec_def, adjEigenvalues_congr_decidable G (Classical.decRel G.Adj) _]

/-- Underlying coordinate tuple of `adjEigenvec G`. -/
@[simp, grind =]
theorem ofLp_adjEigenvec (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjEigenvec G).ofLp = G.adjEigenvalues := by
  rw [adjEigenvec_eq_toLp, WithLp.ofLp_toLp]

/-- The adjacency eigenvalue vector of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem adjEigenvec_bot : adjEigenvec (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [adjEigenvec_eq_toLp]
  ext i
  simp

/-- Isomorphic simple graphs on the same finite vertex type have identical `adjEigenvec`. -/
theorem adjEigenvec_eq_of_iso {G H : SimpleGraph V} (e : G ≃g H) :
    adjEigenvec G = adjEigenvec H := by
  classical
  rw [adjEigenvec_eq_toLp, adjEigenvec_eq_toLp]
  have hev := e.adjEigenvalues_eq
  ext i
  have hi := congrFun hev i
  simpa only [Function.comp_apply, finCongr_apply, Fin.cast_eq_self] using hi

/-- The adjacency spectral pseudometric `d_λ(G, H) = ‖λ(G) - λ(H)‖₂` between two simple graphs on
a finite vertex type `V`. -/
noncomputable def adjSpectralDist (G H : SimpleGraph V) : ℝ :=
  @SimpleGraph.spectralDist V V _ _ _ _ G H
    (Classical.decRel G.Adj) (Classical.decRel H.Adj) rfl 2

/-- Definitional expansion of `adjSpectralDist`. -/
theorem adjSpectralDist_def (G H : SimpleGraph V) :
    adjSpectralDist G H =
      @SimpleGraph.spectralDist V V _ _ _ _ G H
        (Classical.decRel G.Adj) (Classical.decRel H.Adj) rfl 2 := by
  rfl

/-- `adjSpectralDist G H` coincides with `G.spectralDist H rfl 2` for any `DecidableRel` instances
on `G` and `H`. -/
theorem adjSpectralDist_eq_spectralDist (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    adjSpectralDist G H = G.spectralDist H rfl 2 := by
  rw [adjSpectralDist_def]
  exact spectralDist_congr_decidable G H _ _ _ _ rfl 2

/-- `adjSpectralDist G H` equals the Euclidean norm `‖adjEigenvec G - adjEigenvec H‖`. -/
theorem adjSpectralDist_eq_norm_sub (G H : SimpleGraph V) :
    adjSpectralDist G H = ‖adjEigenvec G - adjEigenvec H‖ := by
  classical
  rw [adjSpectralDist_eq_spectralDist, spectralDist_two, spectralDistPow_two,
    adjEigenvec_eq_toLp, adjEigenvec_eq_toLp, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared adjacency spectral distance as the sum of squared ordered eigenvalue differences. -/
theorem adjSpectralDist_sq (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    adjSpectralDist G H ^ 2 =
      ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i - H.adjEigenvalues i) ^ 2 := by
  rw [adjSpectralDist_eq_spectralDist, spectralDist_two,
    Real.sq_sqrt (G.spectralDistPow_nonneg H rfl 2), spectralDistPow_two]
  rfl

/-- Nonnegativity of `adjSpectralDist`. -/
theorem adjSpectralDist_nonneg (G H : SimpleGraph V) :
    0 ≤ adjSpectralDist G H := by
  rw [adjSpectralDist_eq_norm_sub]
  exact norm_nonneg _

@[simp]
theorem adjSpectralDist_self (G : SimpleGraph V) :
    adjSpectralDist G G = 0 := by
  rw [adjSpectralDist_eq_norm_sub, sub_self, norm_zero]

/-- Symmetry of `adjSpectralDist`. -/
theorem adjSpectralDist_comm (G H : SimpleGraph V) :
    adjSpectralDist G H = adjSpectralDist H G := by
  rw [adjSpectralDist_eq_norm_sub, adjSpectralDist_eq_norm_sub, norm_sub_rev]

/-- Triangle inequality for `adjSpectralDist`. -/
theorem adjSpectralDist_triangle (G H K : SimpleGraph V) :
    adjSpectralDist G K ≤ adjSpectralDist G H + adjSpectralDist H K := by
  rw [adjSpectralDist_eq_norm_sub, adjSpectralDist_eq_norm_sub, adjSpectralDist_eq_norm_sub]
  exact norm_sub_le_norm_sub_add_norm_sub (adjEigenvec G) (adjEigenvec H) (adjEigenvec K)

/-- Twice the number of edges of a finite simple graph `G` equals the squared Euclidean norm
`‖adjEigenvec G‖ ^ 2` of its adjacency eigenvalue vector. -/
theorem two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    2 * (G.edgeFinset.card : ℝ) = ‖adjEigenvec G‖ ^ 2 := by
  let instDG : DecidableRel G.Adj := Classical.decRel G.Adj
  have hsum := @sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset V _ _ G instDG
  rw [card_edgeFinset_congr G _ _, ← hsum, @adjEigenvec_eq_toLp V _ _ G instDG,
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The number of edges of a finite simple graph `G` equals half the squared Euclidean norm
`‖adjEigenvec G‖ ^ 2 / 2` of its adjacency eigenvalue vector. -/
theorem card_edgeFinset_eq_half_norm_sq_adjEigenvec (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.edgeFinset.card : ℝ) = ‖adjEigenvec G‖ ^ 2 / 2 := by
  linarith [two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec G]

/-- The adjacency spectral distance from `⊥` to `G` equals `√(2 * #G.edgeFinset)`. -/
@[simp]
theorem adjSpectralDist_bot_left (G : SimpleGraph V) [Fintype G.edgeSet] :
    adjSpectralDist ⊥ G = Real.sqrt (2 * (G.edgeFinset.card : ℝ)) := by
  rw [adjSpectralDist_eq_norm_sub, adjEigenvec_bot, zero_sub, norm_neg,
    two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec, Real.sqrt_sq (norm_nonneg _)]

/-- The adjacency spectral distance from `G` to `⊥` equals `√(2 * #G.edgeFinset)`. -/
@[simp]
theorem adjSpectralDist_bot_right (G : SimpleGraph V) [Fintype G.edgeSet] :
    adjSpectralDist G ⊥ = Real.sqrt (2 * (G.edgeFinset.card : ℝ)) := by
  rw [adjSpectralDist_comm, adjSpectralDist_bot_left]

/-- `adjSpectralDist G H = 0` if and only if `adjEigenvec G = adjEigenvec H`. -/
theorem adjSpectralDist_eq_zero_iff_adjEigenvec_eq (G H : SimpleGraph V) :
    adjSpectralDist G H = 0 ↔ adjEigenvec G = adjEigenvec H := by
  rw [adjSpectralDist_eq_norm_sub, norm_eq_zero, sub_eq_zero]

/-- `adjSpectralDist G H = 0` if and only if `G` and `H` have identical real adjacency
characteristic polynomials. -/
theorem adjSpectralDist_eq_zero_iff_charpoly_eq (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    adjSpectralDist G H = 0 ↔ (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  rw [adjSpectralDist_eq_spectralDist, spectralDist_eq_zero_iff_charpoly_eq G H rfl two_pos]

end GeneralVertex

section SpectralPseudometricWitnesses

/-- On `Fin 3`, there exist two distinct labeled simple graphs `G ≠ H` at zero adjacency spectral
distance (`adjSpectralDist G H = 0`), witnessing that `adjSpectralDist` fails the metric identity
axiom on labeled graphs. -/
theorem exists_ne_adjSpectralDist_eq_zero_fin_three :
    ∃ G H : SimpleGraph (Fin 3), G ≠ H ∧ adjSpectralDist G H = 0 := by
  let G : SimpleGraph (Fin 3) := fromEdgeSet {s((0 : Fin 3), 1)}
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let H : SimpleGraph (Fin 3) := G.map σ.toEmbedding
  let hiso : G ≃g H := Iso.map σ G
  refine ⟨G, H, ?_, ?_⟩
  · intro hGH
    have hadjG : G.Adj 0 1 := by simp [G]
    have hadjH : H.Adj 0 1 := hGH ▸ hadjG
    have h2 : hiso 2 = 0 := by change Equiv.swap (0 : Fin 3) 2 2 = 0; decide
    have h1 : hiso 1 = 1 := by change Equiv.swap (0 : Fin 3) 2 1 = 1; decide
    rw [← h2, ← h1] at hadjH
    have hadj21 : G.Adj 2 1 := hiso.map_adj_iff.mp hadjH
    have hnot21 : ¬ G.Adj 2 1 := by simp [G]
    exact hnot21 hadj21
  · rw [adjSpectralDist_eq_zero_iff_adjEigenvec_eq]
    exact adjEigenvec_eq_of_iso hiso

/-- On `Fin 5`, there exist two non-isomorphic simple graphs `G` and `H` (isomorphic to the star
`completeBipartiteGraph (Fin 1) (Fin 4)` and the disjoint union
`cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))`, respectively) satisfying `adjSpectralDist G H = 0`,
witnessing that `adjSpectralDist` fails the metric identity axiom even modulo graph isomorphism. -/
theorem exists_not_iso_adjSpectralDist_eq_zero_fin_five :
    ∃ G H : SimpleGraph (Fin 5), ¬ Nonempty (G ≃g H) ∧ adjSpectralDist G H = 0 := by
  let G₀ : SimpleGraph (Fin 1 ⊕ Fin 4) := completeBipartiteGraph (Fin 1) (Fin 4)
  let H₀ : SimpleGraph (Fin 4 ⊕ Fin 1) := cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))
  let e₁ : Fin 1 ⊕ Fin 4 ≃ Fin 5 := finSumFinEquiv
  let e₂ : Fin 4 ⊕ Fin 1 ≃ Fin 5 := finSumFinEquiv
  let G : SimpleGraph (Fin 5) := G₀.map e₁.toEmbedding
  let H : SimpleGraph (Fin 5) := H₀.map e₂.toEmbedding
  let iso₁ : G₀ ≃g G := Iso.map e₁ G₀
  let iso₂ : H₀ ≃g H := Iso.map e₂ H₀
  classical
  refine ⟨G, H, ?_, ?_⟩
  · rintro ⟨f⟩
    exact isEmpty_iso_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot.false
      ((iso₁.trans f).trans iso₂.symm)
  · rw [adjSpectralDist_eq_zero_iff_charpoly_eq, ← areCospectral_def]
    exact (iso₁.symm.areCospectral.trans
      areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot).trans
        iso₂.areCospectral

end SpectralPseudometricWitnesses

end AdjacencySpectralPseudometric

end Papers.arxiv_2105_14397
