module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.Defs

import PaperLib.Probability.Distributions.BivariateGaussian.Comparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Tail-Proportion Variance Bound, MAC Monotonicity, and Grid Reachability

This module proves the variance bound for the empirical null two-sided tail proportion `W̄_p(t)`
under arbitrary multivariate Gaussian covariance dependence (`lemma:Var(bar_W)`), the submatrix
monotonicity inequality for the mean absolute correlation (MAC) across the null index set
`I₀ = I₁ᶜ`, the sparse signal mean vector `signalMean` and its Gaussian centering property, and
automatic logarithmic-grid reachability whenever `θ > 2 / 5`.

## Main declarations

* `Papers.arxiv_2102_09053.meanAbsCorr_submatrix_le`: non-strict MAC submatrix inequality
  `(1 - π)² * ρ̄_{S₀} ≤ ρ̄_S`.
* `Papers.arxiv_2102_09053.meanAbsCorr_submatrix_lt`: strict MAC submatrix inequality
  `(1 - π)² * ρ̄_{S₀} < ρ̄_S` when both `I₁` and `I₁ᶜ` are nonempty and `S` has unit diagonal.
* `Papers.arxiv_2102_09053.hasLaw_submatrix_of_hasLaw_multivariateGaussian`: reindexed
  coordinate vectors of a multivariate Gaussian vector have the submatrix Gaussian law.
* `Papers.arxiv_2102_09053.variance_empTailProp_le`: variance bound
  `Var[W̄_p(t); P] ≤ ρ̄_S * exp (-t² / 2)` for `W ~ N_p(0, S)` with `S.PosSemidef` and unit
  diagonal (`t ≥ 0`), proved directly from `ProbabilityTheory.cov_abs_gt_multivariateGaussian_le`.
* `Papers.arxiv_2102_09053.variance_empTailProp_pi_le`,
  `Papers.arxiv_2102_09053.variance_empTailProp_submatrix_le`,
  `Papers.arxiv_2102_09053.variance_empTailProp_pi_submatrix_le`: coordinate-function and
  index-subset forms of the variance bound.
* `Papers.arxiv_2102_09053.signalMean`, `Papers.arxiv_2102_09053.hasLaw_sub_signalMean`:
  sparse signal mean vector `μ_j = A · 1_{j ∈ I₁}` (`model:joint_normal`) and centering
  `Z - μ ~ N_p(0, S)`.
* `Papers.arxiv_2102_09053.one_div_le_signalProp_of_nonempty`,
  `Papers.arxiv_2102_09053.tendsto_p_atTop_of_signalProp_tendsto`,
  `Papers.arxiv_2102_09053.discreteGrid_reachability_of_gt_two_fifths`: lower bound
  `1 / p ≤ π` for nonempty `I₁`, dimension divergence `p → ∞`, and automatic grid reachability
  `c_n * [Φ̄(⌊√(5 log p_n)⌋)]^θ / π_n → 0` for all `θ > 2 / 5`.

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`):
  - Section 2.2 (`model:joint_normal`, lines 220–223): `signalMean`, `hasLaw_sub_signalMean`.
  - Section 5.2 (`sec:proof_discrete0.5`, line 712): `meanAbsCorr_submatrix_lt`.
  - Section 5.2 (`lemma:Var(bar_W)`, lines 734–739, proof at lines 767–779):
    `variance_empTailProp_le`, `variance_empTailProp_pi_le`, `variance_empTailProp_submatrix_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_09053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Mean Absolute Correlation Across the Null Submatrix -/

private lemma sum_submatrix_abs_eq {p : ℕ} (s : Finset (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i : Fin s.card, ∑ j : Fin s.card, |S (subsetEnum s i) (subsetEnum s j)|) =
      ∑ i ∈ s, ∑ j ∈ s, |S i j| := by
  have hinner : ∀ i : Fin s.card,
      (∑ j : Fin s.card, |S (subsetEnum s i) (subsetEnum s j)|) =
        ∑ j ∈ s, |S (subsetEnum s i) j| :=
    fun i ↦ sum_subsetEnum s (fun j ↦ |S (subsetEnum s i) j|)
  simp_rw [hinner]
  exact sum_subsetEnum s (fun i ↦ ∑ j ∈ s, |S i j|)

/-- Non-strict mean absolute correlation inequality across the null submatrix `I₁ᶜ`:
`(1 - signalProp p I₁) ^ 2 * meanAbsCorr (S.submatrix (subsetEnum (I₁ᶜ)) (subsetEnum (I₁ᶜ))) ≤
  meanAbsCorr S`. -/
theorem meanAbsCorr_submatrix_le {p : ℕ} (I₁ : Finset (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    (1 - signalProp p I₁) ^ 2 *
        meanAbsCorr (S.submatrix (subsetEnum (I₁ᶜ)) (subsetEnum (I₁ᶜ))) ≤
      meanAbsCorr S := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hc : ((I₁ᶜ : Finset (Fin 0)).card : ℝ) = 0 := by
      simp [Finset.eq_empty_of_isEmpty (I₁ᶜ)]
    have hsub : meanAbsCorr (S.submatrix (subsetEnum (I₁ᶜ)) (subsetEnum (I₁ᶜ))) = 0 := by
      rw [meanAbsCorr_def, hc]
      simp
    rw [hsub]
    simp [meanAbsCorr_def]
  · rcases (I₁ᶜ : Finset (Fin p)).eq_empty_or_nonempty with hI0 | hI0
    · have hcard : ((I₁ᶜ : Finset (Fin p)).card : ℝ) = 0 := by simp [hI0]
      rw [one_sub_signalProp hp I₁, hcard]
      simp [meanAbsCorr_nonneg]
    · have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hp0R : (0 : ℝ) < (I₁ᶜ : Finset (Fin p)).card :=
        Nat.cast_pos.mpr (Finset.Nonempty.card_pos hI0)
      rw [one_sub_signalProp hp I₁, meanAbsCorr_def, meanAbsCorr_def]
      simp only [Matrix.submatrix_apply]
      rw [sum_submatrix_abs_eq (I₁ᶜ) S]
      have hrewrite :
          (((I₁ᶜ : Finset (Fin p)).card : ℝ) / (p : ℝ)) ^ 2 *
              ((∑ i ∈ I₁ᶜ, ∑ j ∈ I₁ᶜ, |S i j|) / ((I₁ᶜ : Finset (Fin p)).card : ℝ) ^ 2) =
            (∑ i ∈ I₁ᶜ, ∑ j ∈ I₁ᶜ, |S i j|) / (p : ℝ) ^ 2 := by
        field_simp [hpR.ne', hp0R.ne']
      rw [hrewrite]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      calc
        ∑ i ∈ I₁ᶜ, ∑ j ∈ I₁ᶜ, |S i j|
            ≤ ∑ i ∈ I₁ᶜ, ∑ j : Fin p, |S i j| := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact Finset.sum_le_univ_sum_of_nonneg (fun j ↦ abs_nonneg (S i j))
        _ ≤ ∑ i : Fin p, ∑ j : Fin p, |S i j| :=
            Finset.sum_le_univ_sum_of_nonneg (fun i ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)

/-- Strict mean absolute correlation inequality across the null submatrix `I₁ᶜ`: when `p > 0`,
both `I₁` and `I₁ᶜ` are nonempty, and `S` has unit diagonal,
`(1 - signalProp p I₁) ^ 2 * meanAbsCorr (S.submatrix (subsetEnum (I₁ᶜ)) (subsetEnum (I₁ᶜ))) <
  meanAbsCorr S`. -/
theorem meanAbsCorr_submatrix_lt {p : ℕ} {I₁ : Finset (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) (hdiag : ∀ i, S i i = 1) :
    (1 - signalProp p I₁) ^ 2 *
        meanAbsCorr (S.submatrix (subsetEnum (I₁ᶜ)) (subsetEnum (I₁ᶜ))) <
      meanAbsCorr S := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp0R : (0 : ℝ) < (I₁ᶜ : Finset (Fin p)).card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos hI0)
  have hp1R : (0 : ℝ) < I₁.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hI1)
  rw [one_sub_signalProp hp I₁, meanAbsCorr_def, meanAbsCorr_def]
  simp only [Matrix.submatrix_apply]
  rw [sum_submatrix_abs_eq (I₁ᶜ) S]
  have hrewrite :
      (((I₁ᶜ : Finset (Fin p)).card : ℝ) / (p : ℝ)) ^ 2 *
          ((∑ i ∈ I₁ᶜ, ∑ j ∈ I₁ᶜ, |S i j|) / ((I₁ᶜ : Finset (Fin p)).card : ℝ) ^ 2) =
        (∑ i ∈ I₁ᶜ, ∑ j ∈ I₁ᶜ, |S i j|) / (p : ℝ) ^ 2 := by
    field_simp [hpR.ne', hp0R.ne']
  rw [hrewrite]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hpR)
  have hsplit :
      (∑ i : Fin p, ∑ j : Fin p, |S i j|) =
        (∑ i ∈ I₁ᶜ, ∑ j : Fin p, |S i j|) + ∑ i ∈ I₁, ∑ j : Fin p, |S i j| :=
    (Finset.sum_compl_add_sum I₁ (fun i ↦ ∑ j : Fin p, |S i j|)).symm
  have hI0_le :
      (∑ i ∈ I₁ᶜ, ∑ j ∈ I₁ᶜ, |S i j|) ≤ ∑ i ∈ I₁ᶜ, ∑ j : Fin p, |S i j| :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg (fun j ↦ abs_nonneg (S i j))
  have hI1_ge : (I₁.card : ℝ) ≤ ∑ i ∈ I₁, ∑ j : Fin p, |S i j| := by
    calc
      (I₁.card : ℝ) = ∑ i ∈ I₁, |S i i| := by simp [hdiag]
      _ ≤ ∑ i ∈ I₁, ∑ j : Fin p, |S i j| :=
          Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (f := fun j ↦ |S i j|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i)
  linarith

/-! ### 2. Submatrix Law and Empirical Tail-Proportion Variance Bounds -/

/-- Reindexing a multivariate Gaussian vector `W ~ N(μ, S)` along `f : κ → ι` produces a
multivariate Gaussian vector with mean `k ↦ μ (f k)` and covariance matrix `S.submatrix f f`. -/
theorem hasLaw_submatrix_of_hasLaw_multivariateGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (f : κ → ι) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun k ↦ W ω (f k))
      (multivariateGaussian (WithLp.toLp 2 fun k ↦ μ (f k)) (S.submatrix f f)) P := by
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun x ↦ WithLp.toLp 2 fun k ↦ x (f k)
  have hT_meas : Measurable T := by fun_prop
  have hT_law : HasLaw T
      (multivariateGaussian (WithLp.toLp 2 fun k ↦ μ (f k)) (S.submatrix f f))
      (multivariateGaussian μ S) :=
    ⟨hT_meas.aemeasurable,
      TauCeti.Probability.map_comp_multivariateGaussian μ hS f⟩
  exact hT_law.fun_comp hW

private lemma memLp_indicator_abs_gt {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → EuclideanSpace ℝ (Fin p)}
    (hW : AEMeasurable W P) (t : ℝ) (i : Fin p) :
    MemLp (fun ω ↦ Set.indicator {ω | t < |W ω i|} (1 : Ω → ℝ) ω) 2 P := by
  have hcoord : AEMeasurable (fun ω ↦ W ω i) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).measurable.comp_aemeasurable hW
  have hg : Measurable (fun x : ℝ ↦ if t < |x| then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const
  have hX_meas : AEStronglyMeasurable
      (fun ω ↦ Set.indicator {ω | t < |W ω i|} (1 : Ω → ℝ) ω) P := by
    have hcomp :
        (fun ω ↦ Set.indicator {ω | t < |W ω i|} (1 : Ω → ℝ) ω) =
          fun ω ↦ if t < |W ω i| then (1 : ℝ) else 0 := by
      ext ω
      simp [Set.indicator]
    rw [hcomp]
    exact (hg.comp_aemeasurable hcoord).aestronglyMeasurable
  refine MemLp.of_bound hX_meas 1 (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : t < |W ω i| <;> simp [hω]

/-- **Empirical null tail-proportion variance bound**: for a centered multivariate Gaussian vector
`W ~ N_p(0, S)` with `S.PosSemidef` and unit diagonal `S i i = 1`, for every `t ≥ 0`,
`Var[W̄_p(t); P] ≤ meanAbsCorr S * exp (-t ^ 2 / 2)`. -/
theorem variance_empTailProp_le {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i = 1) {t : ℝ} (ht : 0 ≤ t) :
    Var[fun ω ↦ empTailProp (fun i ↦ W ω i) t; P] ≤ meanAbsCorr S * Real.exp (-t ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hzero : (fun ω ↦ empTailProp (fun i : Fin 0 ↦ W ω i) t) = 0 := by
      ext ω
      simp [empTailProp_def]
    rw [hzero, variance_zero, meanAbsCorr_def]
    simp
  · let X : Fin p → Ω → ℝ := fun i ω ↦ Set.indicator {ω | t < |W ω i|} 1 ω
    have hemp_eq :
        (fun ω ↦ empTailProp (fun i ↦ W ω i) t) =
          fun ω ↦ (p : ℝ)⁻¹ * ∑ i : Fin p, X i ω := by
      ext ω
      simp [empTailProp_def, X, Set.indicator]
    have hX_lp : ∀ i : Fin p, MemLp (X i) 2 P :=
      fun i ↦ memLp_indicator_abs_gt hW.aemeasurable t i
    have hvar :
        Var[fun ω ↦ empTailProp (fun i ↦ W ω i) t; P] =
          (p : ℝ)⁻¹ ^ 2 * ∑ i : Fin p, ∑ j : Fin p, cov[X i, X j; P] := by
      rw [hemp_eq, variance_const_mul, variance_fun_sum hX_lp]
    have hcov_le : ∀ i j : Fin p, cov[X i, X j; P] ≤ |S i j| * Real.exp (-t ^ 2 / 2) :=
      fun i j ↦ cov_abs_gt_multivariateGaussian_le hW hS hdiag i j ht
    have hsum_le :
        ∑ i : Fin p, ∑ j : Fin p, cov[X i, X j; P] ≤
          (∑ i : Fin p, ∑ j : Fin p, |S i j|) * Real.exp (-t ^ 2 / 2) := by
      calc
        ∑ i : Fin p, ∑ j : Fin p, cov[X i, X j; P]
            ≤ ∑ i : Fin p, ∑ j : Fin p, |S i j| * Real.exp (-t ^ 2 / 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcov_le i j
        _ = (∑ i : Fin p, ∑ j : Fin p, |S i j|) * Real.exp (-t ^ 2 / 2) := by
              simp_rw [← Finset.sum_mul]
    rw [hvar, meanAbsCorr_def]
    calc
      (p : ℝ)⁻¹ ^ 2 * ∑ i : Fin p, ∑ j : Fin p, cov[X i, X j; P]
          ≤ (p : ℝ)⁻¹ ^ 2 * ((∑ i : Fin p, ∑ j : Fin p, |S i j|) * Real.exp (-t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = ((∑ i : Fin p, ∑ j : Fin p, |S i j|) / (p : ℝ) ^ 2) * Real.exp (-t ^ 2 / 2) := by
            rw [inv_pow, div_eq_mul_inv]
            ring

/-- Coordinate-function (`Fin p → ℝ`) form of the empirical null tail-proportion variance
bound. -/
theorem variance_empTailProp_pi_le {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → Fin p → ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw (fun ω ↦ WithLp.toLp 2 (W ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) {t : ℝ} (ht : 0 ≤ t) :
    Var[fun ω ↦ empTailProp (W ω) t; P] ≤ meanAbsCorr S * Real.exp (-t ^ 2 / 2) :=
  variance_empTailProp_le hW hS hdiag ht

/-- Empirical tail-proportion variance bound for any index-subset restriction of a centered
multivariate Gaussian vector `W ~ N_p(0, S)` with `S.PosSemidef` and unit diagonal. -/
theorem variance_empTailProp_submatrix_le {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i = 1) (s : Finset (Fin p)) {t : ℝ} (ht : 0 ≤ t) :
    Var[fun ω ↦ empTailProp (fun i ↦ W ω (subsetEnum s i)) t; P] ≤
      meanAbsCorr (S.submatrix (subsetEnum s) (subsetEnum s)) * Real.exp (-t ^ 2 / 2) := by
  have hsub_law := hasLaw_submatrix_of_hasLaw_multivariateGaussian hW hS (subsetEnum s)
  have h0 : (WithLp.toLp 2 fun k : Fin s.card ↦ (0 : EuclideanSpace ℝ (Fin p)) (subsetEnum s k)) =
      0 := by
    ext k
    rfl
  rw [h0] at hsub_law
  exact variance_empTailProp_le hsub_law (hS.submatrix (subsetEnum s))
    (fun k ↦ hdiag (subsetEnum s k)) ht

/-- Coordinate-function (`Fin p → ℝ`) form of the empirical tail-proportion variance bound for any
index-subset restriction `s : Finset (Fin p)`. -/
theorem variance_empTailProp_pi_submatrix_le {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Fin p → ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw (fun ω ↦ WithLp.toLp 2 (W ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) (s : Finset (Fin p)) {t : ℝ} (ht : 0 ≤ t) :
    Var[fun ω ↦ empTailProp (fun i ↦ W ω (subsetEnum s i)) t; P] ≤
      meanAbsCorr (S.submatrix (subsetEnum s) (subsetEnum s)) * Real.exp (-t ^ 2 / 2) :=
  variance_empTailProp_submatrix_le hW hS hdiag s ht

/-! ### 3. Sparse Signal Mean Vector, Centering, and Automatic Grid Reachability -/

/-- Sparse signal mean vector `μ_j = A · 1_{j ∈ I₁}` (`model:joint_normal`). -/
def signalMean {p : ℕ} (I₁ : Finset (Fin p)) (A : ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j ↦ if j ∈ I₁ then A else 0)

/-- Defining formula for `signalMean`. -/
theorem signalMean_def {p : ℕ} (I₁ : Finset (Fin p)) (A : ℝ) :
    signalMean I₁ A = WithLp.toLp 2 (fun j ↦ if j ∈ I₁ then A else 0) := by
  rfl

/-- Coordinate evaluation of `signalMean`. -/
@[simp]
theorem signalMean_apply {p : ℕ} (I₁ : Finset (Fin p)) (A : ℝ) (j : Fin p) :
    signalMean I₁ A j = if j ∈ I₁ then A else 0 := by
  rfl

/-- Subtracting `signalMean I₁ A` from `Z ~ N_p(signalMean I₁ A, S)` yields a centered Gaussian
vector `Z - μ ~ N_p(0, S)` matching `Z` on every null coordinate `j ∈ I₁ᶜ`. -/
theorem hasLaw_sub_signalMean {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I₁ : Finset (Fin p)} {A : ℝ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian (signalMean I₁ A) S) P) :
    HasLaw (fun ω ↦ Z ω - signalMean I₁ A) (multivariateGaussian 0 S) P := by
  have hT : Measurable (fun z : EuclideanSpace ℝ (Fin p) ↦ -signalMean I₁ A + z) := by fun_prop
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (signalMean I₁ A) hS (-signalMean I₁ A) (1 : ℝ)
  simp only [one_smul, one_pow, neg_add_cancel] at hmap
  have hT_law : HasLaw (fun z : EuclideanSpace ℝ (Fin p) ↦ -signalMean I₁ A + z)
      (multivariateGaussian 0 S) (multivariateGaussian (signalMean I₁ A) S) :=
    ⟨hT.aemeasurable, hmap⟩
  simpa [sub_eq_neg_add] using hT_law.fun_comp hZ

/-- Lower bound `(p : ℝ)⁻¹ ≤ signalProp p I₁` whenever `I₁` is nonempty (`0 < signalProp p I₁`). -/
theorem one_div_le_signalProp_of_nonempty {p : ℕ} {I₁ : Finset (Fin p)}
    (hI1 : 0 < I₁.card) : (p : ℝ)⁻¹ ≤ signalProp p I₁ := by
  rw [signalProp_def, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hI1) (Nat.cast_nonneg p)

/-- If `signalProp (p n) (I₁ n) ∈ (0, 1)` eventually and `signalProp (p n) (I₁ n) → 0`, then
necessarily `p n → ∞`. -/
theorem tendsto_p_atTop_of_signalProp_tendsto {p : ℕ → ℕ} {I₁ : ∀ n, Finset (Fin (p n))}
    (hπ_mem : ∀ᶠ n in atTop, signalProp (p n) (I₁ n) ∈ Set.Ioo 0 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0)) :
    Tendsto p atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [hπ_mem, hπ_tend.eventually (gt_mem_nhds
    (by positivity : (0 : ℝ) < ((max M 1 : ℕ) : ℝ)⁻¹))] with n hπn hlt
  have hI1 : 0 < (I₁ n).card := Nat.pos_of_ne_zero fun hc0 ↦ by
    have := hπn.1
    rw [signalProp_def, hc0] at this
    simp at this
  have hp_pos : 0 < p n := Fin.pos (Finset.card_pos.mp hI1).choose
  have hinv : (p n : ℝ)⁻¹ ≤ signalProp (p n) (I₁ n) :=
    one_div_le_signalProp_of_nonempty hI1
  have hlt_inv : (p n : ℝ)⁻¹ < ((max M 1 : ℕ) : ℝ)⁻¹ := hinv.trans_lt hlt
  have hlt_cast : ((max M 1 : ℕ) : ℝ) < (p n : ℝ) :=
    (inv_lt_inv₀ (Nat.cast_pos.mpr hp_pos) (by positivity)).mp hlt_inv
  have hlt_nat : max M 1 < p n := Nat.cast_lt.mp hlt_cast
  exact (le_max_left M 1).trans hlt_nat.le

/-- Automatic logarithmic-grid reachability for `θ > 2 / 5`: since `0 < π_n` forces
`1 / p_n ≤ π_n`, `p_n * [Φ̄(⌊√(5 log p_n)⌋)]^θ` decays like `p_n^(1 - 5θ/2)` and absorbs any
polylogarithmic bounding sequence `0 ≤ c_n ≤ C (log p_n)^r`. -/
theorem discreteGrid_reachability_of_gt_two_fifths {θ : ℝ} (hθ : 2 / 5 < θ) {p : ℕ → ℕ}
    {I₁ : ∀ n, Finset (Fin (p n))} {c : ℕ → ℝ} (hc_nonneg : ∀ᶠ n in atTop, 0 ≤ c n)
    {C r : ℝ} (hC : 0 ≤ C)
    (hc_bound : ∀ᶠ n in atTop, c n ≤ C * (Real.log (p n)) ^ r)
    (hπ_mem : ∀ᶠ n in atTop, signalProp (p n) (I₁ n) ∈ Set.Ioo 0 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ c n * (stdGaussianSurv (Nat.floor (Real.sqrt (5 * Real.log (p n))))) ^ θ /
      signalProp (p n) (I₁ n)) atTop (𝓝 0) := by
  have hp_top : Tendsto p atTop atTop := tendsto_p_atTop_of_signalProp_tendsto hπ_mem hπ_tend
  have hlog_top : Tendsto (fun n ↦ Real.log (p n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hθ_pos : 0 < θ := by linarith
  let η : ℝ := (5 * θ / 2 - 1) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  refine squeeze_zero' ?_ ?_ (mul_zero C ▸
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r η hη).comp hlog_top).const_mul C)
  · filter_upwards [hc_nonneg, hπ_mem] with n hcn hπn
    exact div_nonneg (mul_nonneg hcn (Real.rpow_nonneg (stdGaussianSurv_nonneg _) _)) hπn.1.le
  · filter_upwards [hp_top.eventually (eventually_ge_atTop 3), hlog_top.eventually
      (eventually_ge_atTop (max 1 (θ ^ 2 * 5 / η ^ 2))), hc_nonneg, hc_bound, hπ_mem] with
        n hn3 hbig hcn hcb hπn
    let L := Real.log (p n)
    let M := Nat.floor (Real.sqrt (5 * L))
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hbig
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr (by omega)
    have hI1 : 0 < (I₁ n).card := Nat.pos_of_ne_zero fun hc0 ↦ by
      have := hπn.1
      rw [signalProp_def, hc0] at this
      simp at this
    have hpi_inv : (signalProp (p n) (I₁ n))⁻¹ ≤ Real.exp L := by
      rw [inv_le_iff_one_le_mul₀ hπn.1]
      calc (1 : ℝ) = (p n : ℝ)⁻¹ * (p n : ℝ) := (inv_mul_cancel₀ hp_pos.ne').symm
        _ ≤ signalProp (p n) (I₁ n) * (p n : ℝ) :=
          mul_le_mul_of_nonneg_right (one_div_le_signalProp_of_nonempty hI1) hp_pos.le
        _ = Real.exp L * signalProp (p n) (I₁ n) := by rw [Real.exp_log hp_pos, mul_comm]
    have hpow_surv : (stdGaussianSurv (M : ℝ)) ^ θ ≤
        Real.exp (θ * Real.sqrt (5 * L) - (5 * θ / 2) * L) := by
      have hsub := (Nat.sub_one_lt_floor (Real.sqrt (5 * L))).le
      have hsqrt1 : 1 ≤ Real.sqrt (5 * L) := Real.one_le_sqrt.mpr (by linarith)
      have hsq : -(M : ℝ) ^ 2 / 2 ≤ Real.sqrt (5 * L) - (5 / 2) * L := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 5 * L)]
      have hsurv := (stdGaussianSurv_le_half_exp (Nat.cast_nonneg M)).trans
        (by linarith [Real.exp_pos (-(M : ℝ) ^ 2 / 2)]) |>.trans (Real.exp_le_exp.mpr hsq)
      exact (Real.rpow_le_rpow (stdGaussianSurv_nonneg _) hsurv hθ_pos.le).trans_eq
        (by rw [← Real.exp_mul]; ring_nf)
    have hsqrt_le : θ * Real.sqrt (5 * L) ≤ η * L := by
      have h1 : θ ^ 2 * 5 ≤ L * η ^ 2 := by
        simpa [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hη)).mp ((le_max_right _ _).trans hbig)
      refine le_of_sq_le_sq ?_ (mul_nonneg hη.le hL_pos.le)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hexp_comb : Real.exp (θ * Real.sqrt (5 * L) - (5 * θ / 2) * L) * Real.exp L ≤
        Real.exp (-η * L) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      dsimp [η] at hsqrt_le ⊢
      linarith
    have hmul_le : c n * (stdGaussianSurv (M : ℝ)) ^ θ ≤
        (C * L ^ r) * Real.exp (θ * Real.sqrt (5 * L) - (5 * θ / 2) * L) :=
      mul_le_mul hcb hpow_surv (Real.rpow_nonneg (stdGaussianSurv_nonneg _) _)
        (mul_nonneg hC (Real.rpow_nonneg hL_pos.le _))
    rw [div_eq_mul_inv]
    calc c n * (stdGaussianSurv (M : ℝ)) ^ θ * (signalProp (p n) (I₁ n))⁻¹
        ≤ (C * L ^ r) * Real.exp (θ * Real.sqrt (5 * L) - (5 * θ / 2) * L) * Real.exp L :=
          mul_le_mul hmul_le hpi_inv (inv_nonneg.mpr hπn.1.le)
            (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hL_pos.le _)) (Real.exp_pos _).le)
      _ = C * L ^ r * (Real.exp (θ * Real.sqrt (5 * L) - (5 * θ / 2) * L) * Real.exp L) := by
          ring
      _ ≤ C * L ^ r * Real.exp (-η * L) := by
          gcongr
      _ = C * ((fun x ↦ x ^ r * Real.exp (-η * x)) ∘ fun n ↦ Real.log (p n)) n := by
          dsimp [L]; ring

end Papers.arxiv_2102_09053
