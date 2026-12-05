module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Inés Samengo,
   "Inferring a property of a large system from a small number of samples", arXiv:2112.00671
   (v1), https://arxiv.org/abs/2112.00671, DOI: https://doi.org/10.3390/e24010125. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2112_00671.FactorizedBivariate

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mutual Information Estimation on Bivariate Models

This module formalizes the bivariate mutual information formulation and no-coincidence marginal
likelihood invariance of Section 3.2 (`sec:mi`, Eqs. 22–26) of Damián G. Hernández and Inés
Samengo, *Inferring a property of a large system from a small number of samples*
(`arXiv:2112.00671v1`).

## Main declarations

- `binarySymmetricMI`, `bivariateMutualInfo`, `bivariateMutualInfo_eq_double_sum`: Single-state
  binary symmetric mutual information `I_x(p) = log 2 + p log p + (1 - p) log(1 - p)` and system
  mutual information `I(q) = k⁻¹ ∑_x I_x(q_x)` (Eq. 22 / `eq16:infodef`).
- `exp_mul_binarySymmetricMI_eq_rpow`, `priorPartition_bivariateMutualInfo_eq_prod`,
  `maxEntPrior_bivariateMutualInfo_eq_withDensity`,
  `posteriorPartition_bivariateMutualInfo_eq_prod`, and
  `maxEntPosterior_bivariateMutualInfo_eq_withDensity`: Exponential power representation and
  factorized prior and posterior distributions (Eqs. 23–25 / `eq17:priorInfo`,
  `eq18:indpriorInfo`, `eq19:posteriorq1xInfo`).
- `log_marginalLikelihood_bivariateMutualInfo_eq_sum`,
  `log_marginalLikelihood_bivariateMutualInfo_eq_sum_coincidences`,
  `marginalLikelihood_bivariateMutualInfo_const_of_no_coincidences`,
  `deriv_log_marginalLikelihood_bivariateMutualInfo_eq_zero_of_no_coincidences`, and
  `memberPosteriorMean_eq_priorMean_of_isLocalMax_bivariateMutualInfo`: Log marginal likelihood
  decomposition (Eq. 26 / `eq20:marglikZx`), coincidence-only dependence, and MAP equilibrium.

## Source correspondence

- Section 3.2 (`eq16:infodef`): `binarySymmetricMI`, `bivariateMutualInfo`,
  `bivariateMutualInfo_eq_double_sum`.
- Section 3.2 (`eq17:priorInfo`, `eq18:indpriorInfo`): `exp_mul_binarySymmetricMI_eq_rpow`,
  `priorPartition_bivariateMutualInfo_eq_prod`, `maxEntPrior_bivariateMutualInfo_eq_withDensity`.
- Section 3.2 (`eq19:posteriorq1xInfo`): `posteriorPartition_bivariateMutualInfo_eq_prod`,
  `maxEntPosterior_bivariateMutualInfo_eq_withDensity`.
- Section 3.2 (`eq20:marglikZx`, `template.tex:485–492`):
  `log_marginalLikelihood_bivariateMutualInfo_eq_sum`,
  `log_marginalLikelihood_bivariateMutualInfo_eq_sum_coincidences`,
  `marginalLikelihood_bivariateMutualInfo_const_of_no_coincidences`,
  `deriv_log_marginalLikelihood_bivariateMutualInfo_eq_zero_of_no_coincidences`,
  `memberPosteriorMean_eq_priorMean_of_isLocalMax_bivariateMutualInfo`.

## Formalization Notes

None for Section 3.2.
-/

public section

namespace Papers.arxiv_2112_00671

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

section MutualInformationFactorization

/-- Single-state binary symmetric mutual information contribution
`I_x(p) = log 2 + p log p + (1 - p) log(1 - p)`. -/
noncomputable def binarySymmetricMI (p : ℝ) : ℝ :=
  Real.log 2 - Real.negMulLog p - Real.negMulLog (1 - p)

/-- Definitional unfolding of `binarySymmetricMI`. -/
theorem binarySymmetricMI_def (p : ℝ) :
    binarySymmetricMI p = Real.log 2 - Real.negMulLog p - Real.negMulLog (1 - p) := by rfl

/-- Symmetry `I_x(1 - p) = I_x(p)`. -/
@[simp]
theorem binarySymmetricMI_symm (p : ℝ) :
    binarySymmetricMI (1 - p) = binarySymmetricMI p := by
  rw [binarySymmetricMI_def, binarySymmetricMI_def, sub_sub_cancel]
  ring

/-- At `p = 1 / 2`, the conditional distribution equals the uniform marginal so `I_x(1 / 2) = 0`. -/
theorem binarySymmetricMI_half : binarySymmetricMI (1 / 2) = 0 := by
  rw [binarySymmetricMI_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.negMulLog,
    one_div, Real.log_inv]
  ring

/-- At `p = 0`, `I_x(0) = log 2`. -/
theorem binarySymmetricMI_zero : binarySymmetricMI 0 = Real.log 2 := by
  simp [binarySymmetricMI_def]

/-- At `p = 1`, `I_x(1) = log 2`. -/
theorem binarySymmetricMI_one : binarySymmetricMI 1 = Real.log 2 := by
  rw [← binarySymmetricMI_symm, sub_self, binarySymmetricMI_zero]

/-- Continuity of `binarySymmetricMI` on `ℝ`. -/
theorem continuous_binarySymmetricMI : Continuous binarySymmetricMI := by
  have h : binarySymmetricMI = fun p ↦ Real.log 2 - Real.negMulLog p - Real.negMulLog (1 - p) :=
    funext binarySymmetricMI_def
  rw [h]
  exact (continuous_const.sub Real.continuous_negMulLog).sub
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

/-- Logarithmic expansion `I_x(p) = log 2 + p log p + (1 - p) log(1 - p)`. -/
theorem binarySymmetricMI_eq_log (p : ℝ) :
    binarySymmetricMI p = Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) := by
  rw [binarySymmetricMI_def, Real.negMulLog, Real.negMulLog]
  ring

private lemma mul_log_div_half (t : ℝ) :
    t * Real.log (t / (1 / 2)) = t * Real.log 2 + t * Real.log t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [show t / (1 / 2 : ℝ) = 2 * t by ring, Real.log_mul two_ne_zero ht]
    ring

/-- Representation of `binarySymmetricMI p` as the discrete KL divergence
`D_KL((p, 1 - p) ‖ (1/2, 1/2))`. -/
theorem binarySymmetricMI_eq_discreteKLDiv {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    binarySymmetricMI p =
      discreteKLDiv (fun b : Bool ↦ if b then p else 1 - p) (fun _ : Bool ↦ 1 / 2) := by
  rw [discreteKLDiv_eq_sum, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, mul_log_div_half]
  rw [binarySymmetricMI_eq_log]
  ring

/-- Nonnegativity of `binarySymmetricMI p` for `p ∈ [0, 1]`. -/
theorem binarySymmetricMI_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binarySymmetricMI p := by
  rw [binarySymmetricMI_eq_discreteKLDiv hp0 hp1]
  refine discreteKLDiv_nonneg (Bool.rec (sub_nonneg.mpr hp1) hp0) (fun _ ↦ by norm_num)
    (by simp) (by simp) (fun _ h ↦ by norm_num at h)

/-- Mutual information `I(q) = k⁻¹ ∑_x I_x(q_x)` of the equiprobable bivariate system (Eq. 22). -/
noncomputable def bivariateMutualInfo (k : ℕ) (q : Fin k → ℝ) : ℝ :=
  additiveProperty (k := k) binarySymmetricMI q

/-- Definitional unfolding of `bivariateMutualInfo`. -/
theorem bivariateMutualInfo_def (k : ℕ) (q : Fin k → ℝ) :
    bivariateMutualInfo k q = additiveProperty binarySymmetricMI q := by rfl

/-- Double-sum identity for mutual information (Eq. 22 / `eq16:infodef`):
`I(q) = ∑_x ∑_{y ∈ {0,1}} (k⁻¹ q_{y|x}) log(q_{y|x} / (1/2))`. -/
theorem bivariateMutualInfo_eq_double_sum (k : ℕ) (q : Fin k → ℝ) :
    bivariateMutualInfo k q =
      ∑ x : Fin k, ∑ y : Bool,
        ((k : ℝ)⁻¹ * (if y then q x else 1 - q x)) *
          Real.log ((if y then q x else 1 - q x) / (1 / 2)) := by
  rw [bivariateMutualInfo_def, additiveProperty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, mul_assoc, mul_log_div_half]
  rw [binarySymmetricMI_eq_log]
  ring

/-- Power-form identity for the exponential of scaled mutual information (Eq. 24 /
`eq18:indpriorInfo`): `exp(γ I_x(p)) = 2^γ (p^p (1 - p)^{1 - p})^γ`. -/
theorem exp_mul_binarySymmetricMI_eq_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (γ : ℝ) :
    Real.exp (γ * binarySymmetricMI p) =
      (2 : ℝ) ^ γ * (p ^ p * (1 - p) ^ (1 - p)) ^ γ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [binarySymmetricMI_zero, Real.rpow_def_of_pos two_pos, mul_comm]
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt
    · simp [binarySymmetricMI_one, Real.rpow_def_of_pos two_pos, mul_comm]
    · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt
      have hbase_pos : 0 < p ^ p * (1 - p) ^ (1 - p) :=
        mul_pos (Real.rpow_pos_of_pos hp_pos p) (Real.rpow_pos_of_pos h1p_pos (1 - p))
      rw [binarySymmetricMI_eq_log, Real.rpow_def_of_pos two_pos,
        Real.rpow_def_of_pos hbase_pos, Real.log_mul (Real.rpow_pos_of_pos hp_pos p).ne'
          (Real.rpow_pos_of_pos h1p_pos (1 - p)).ne',
        Real.log_rpow hp_pos, Real.log_rpow h1p_pos, ← Real.exp_add]
      congr 1
      ring

/-- Exact factorization of the prior partition function for mutual information (Eq. 23):
`Z₀(β) = Z_I(0, 0, β / k)^k`. -/
theorem priorPartition_bivariateMutualInfo_eq_prod (k : ℕ) (β : ℝ) :
    priorPartition (unitCubeMeasure k) (bivariateMutualInfo k) β =
      (oneDimFactorPartition binarySymmetricMI 0 0 (β / k)) ^ k :=
  priorPartition_additiveProperty_eq_prod β

/-- Explicit density representation of the maximum-entropy prior for mutual information
(Eqs. 23–24 / `eq17:priorInfo`, `eq18:indpriorInfo`). -/
theorem maxEntPrior_bivariateMutualInfo_eq_withDensity (k : ℕ) (β : ℝ) :
    maxEntPrior (unitCubeMeasure k) (bivariateMutualInfo k) β =
      (unitCubeMeasure k).withDensity fun q ↦ ENNReal.ofReal
        (∏ x : Fin k, (2 : ℝ) ^ (β / k) * (q x ^ q x * (1 - q x) ^ (1 - q x)) ^ (β / k) /
          oneDimFactorPartition binarySymmetricMI 0 0 (β / k)) := by
  ext s hs
  rw [maxEntPrior_def, tilted_apply' _ _ hs, withDensity_apply _ hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_mem_Icc_unitCubeMeasure k] with q hq
  congr 1
  have hZ0 : ∫ y, Real.exp (β * bivariateMutualInfo k y) ∂(unitCubeMeasure k) =
      (oneDimFactorPartition binarySymmetricMI 0 0 (β / k)) ^ k := by
    rw [← priorPartition_eq_integral, priorPartition_bivariateMutualInfo_eq_prod]
  have hexp : Real.exp (β * bivariateMutualInfo k q) =
      ∏ x : Fin k, (2 : ℝ) ^ (β / k) * (q x ^ q x * (1 - q x) ^ (1 - q x)) ^ (β / k) := by
    rw [bivariateMutualInfo_def, additiveProperty_def, ← mul_assoc, ← div_eq_mul_inv,
      Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun x _ ↦
      exp_mul_binarySymmetricMI_eq_rpow (hq x).1 (hq x).2 (β / k)
  rw [hZ0, hexp, Finset.prod_div_distrib]
  simp

/-- Exact factorization of the posterior partition function for mutual information (Eq. 25 /
`eq19:posteriorq1xInfo`): `Z(n, β) = ∏_x Z_I(n_{1x}, n_{0x}, β / k)`. -/
theorem posteriorPartition_bivariateMutualInfo_eq_prod {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β =
      ∏ x : Fin k, oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) :=
  posteriorPartition_additiveProperty_eq_prod n₁ n₀ β

/-- Explicit density representation of the maximum-entropy posterior for mutual information
(Eq. 25 / `eq19:posteriorq1xInfo`):
`p(q | n, β) =
  ∏_x q_x^{n_{1x}} (1 - q_x)^{n_{0x}} exp((β / k) I_x(q_x)) / Z_I(n_{1x}, n_{0x}, β / k)`. -/
theorem maxEntPosterior_bivariateMutualInfo_eq_withDensity
    {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    maxEntPosterior (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β =
      (unitCubeMeasure k).withDensity fun q ↦ ENNReal.ofReal
        (∏ x : Fin k, q x ^ n₁ x * (1 - q x) ^ n₀ x *
          Real.exp ((β / k) * binarySymmetricMI (q x)) /
            oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k)) := by
  ext s hs
  have hF_meas : Measurable (bivariateMutualInfo k) := by
    have h : bivariateMutualInfo k =
        fun q : Fin k → ℝ ↦ (k : ℝ)⁻¹ * ∑ x : Fin k, binarySymmetricMI (q x) := by
      ext q
      rw [bivariateMutualInfo_def, additiveProperty_def]
    rw [h]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun x _ ↦
        continuous_binarySymmetricMI.measurable.comp (measurable_pi_apply x))
  rw [maxEntPosterior_def, tilted_apply' _ _ hs, weightedBaseMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul (unitCubeMeasure k)
      (measurable_bivariateLikelihood n₁ n₀).ennreal_ofReal
      ((hF_meas.const_mul β).exp.div_const _).ennreal_ofReal hs,
    withDensity_apply _ hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_mem_Icc_unitCubeMeasure k] with q hq
  simp only [Pi.mul_apply]
  have hZ_eq : ∫ y, Real.exp (β * bivariateMutualInfo k y)
      ∂((unitCubeMeasure k).withDensity fun z ↦ ENNReal.ofReal (bivariateLikelihood n₁ n₀ z)) =
      posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β := by
    rw [posteriorPartition_def, mgf, weightedBaseMeasure_def]
  rw [hZ_eq, ← ENNReal.ofReal_mul (bivariateLikelihood_nonneg n₁ n₀ hq)]
  congr 1
  rw [mul_div_assoc', mul_comm (bivariateLikelihood n₁ n₀ q),
    posteriorPartition_bivariateMutualInfo_eq_prod]
  have hexp : Real.exp (β * bivariateMutualInfo k q) =
      ∏ x : Fin k, Real.exp ((β / k) * binarySymmetricMI (q x)) := by
    rw [bivariateMutualInfo_def, additiveProperty_def, ← mul_assoc, ← div_eq_mul_inv,
      Finset.mul_sum, Real.exp_sum]
  rw [hexp, bivariateLikelihood_def, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  ring

/-- Additive decomposition of the log marginal likelihood for mutual information (Eq. 26 /
`eq20:marglikZx`). -/
theorem log_marginalLikelihood_bivariateMutualInfo_eq_sum {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    Real.log (marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β) =
      ∑ x : Fin k, Real.log (oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) /
        oneDimFactorPartition binarySymmetricMI 0 0 (β / k)) :=
  log_marginalLikelihood_additiveProperty_eq_sum n₁ n₀ continuous_binarySymmetricMI.continuousOn β

private lemma oneDimFactorPartition_eq_intervalIntegral (φ : ℝ → ℝ) (a b : ℕ) (γ : ℝ) :
    oneDimFactorPartition φ a b γ =
      ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b * Real.exp (γ * φ t) := by
  rw [oneDimFactorPartition_def, unitIntervalMeasure_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume) (x := (0 : ℝ)) (y := 1),
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Symmetry of the one-dimensional mutual-information partition function under swapping counts:
`Z_I(a, b, γ) = Z_I(b, a, γ)`. -/
theorem oneDimFactorPartition_binarySymmetricMI_symm (a b : ℕ) (γ : ℝ) :
    oneDimFactorPartition binarySymmetricMI a b γ =
      oneDimFactorPartition binarySymmetricMI b a γ := by
  rw [oneDimFactorPartition_eq_intervalIntegral, oneDimFactorPartition_eq_intervalIntegral]
  have hsub : (∫ t in (0 : ℝ)..1, (1 - t) ^ a * (1 - (1 - t)) ^ b *
      Real.exp (γ * binarySymmetricMI (1 - t))) =
      ∫ t in (1 - 1 : ℝ)..(1 - 0), t ^ a * (1 - t) ^ b * Real.exp (γ * binarySymmetricMI t) :=
    intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ a * (1 - t) ^ b * Real.exp (γ * binarySymmetricMI t)) 1
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [binarySymmetricMI_symm, sub_sub_cancel]
  ring

/-- Single-sample partition identity `Z_I(1, 0, γ) = (1 / 2) Z_I(0, 0, γ)`. -/
theorem oneDimFactorPartition_binarySymmetricMI_one_zero (γ : ℝ) :
    oneDimFactorPartition binarySymmetricMI 1 0 γ =
      (1 / 2 : ℝ) * oneDimFactorPartition binarySymmetricMI 0 0 γ := by
  have hsymm := oneDimFactorPartition_binarySymmetricMI_symm 1 0 γ
  have hint : ∀ m n : ℕ, Integrable
      (fun t : ℝ ↦ t ^ m * (1 - t) ^ n * Real.exp (γ * binarySymmetricMI t))
      unitIntervalMeasure := fun m n ↦
    integrable_unitIntervalMeasure_of_continuousOn <|
      ((continuousOn_id.pow m).mul ((continuousOn_const.sub continuousOn_id).pow n)).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuous_binarySymmetricMI.continuousOn))
  have hsum : oneDimFactorPartition binarySymmetricMI 1 0 γ +
      oneDimFactorPartition binarySymmetricMI 0 1 γ =
      oneDimFactorPartition binarySymmetricMI 0 0 γ := by
    simp only [oneDimFactorPartition_def]
    rw [← integral_add (hint 1 0) (hint 0 1)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
  linarith

/-- Single-sample partition identity `Z_I(0, 1, γ) = (1 / 2) Z_I(0, 0, γ)`. -/
theorem oneDimFactorPartition_binarySymmetricMI_zero_one (γ : ℝ) :
    oneDimFactorPartition binarySymmetricMI 0 1 γ =
      (1 / 2 : ℝ) * oneDimFactorPartition binarySymmetricMI 0 0 γ := by
  rw [oneDimFactorPartition_binarySymmetricMI_symm,
    oneDimFactorPartition_binarySymmetricMI_one_zero]

/-- Whenever `a + b ≤ 1`, the partition ratio `Z_I(a, b, γ) / Z_I(0, 0, γ)` is independent
of `γ`. -/
theorem oneDimFactorPartition_binarySymmetricMI_ratio_of_sum_le_one
    {a b : ℕ} (hab : a + b ≤ 1) (γ : ℝ) :
    oneDimFactorPartition binarySymmetricMI a b γ /
        oneDimFactorPartition binarySymmetricMI 0 0 γ =
      if a + b = 0 then 1 else 1 / 2 := by
  have hpos : 0 < oneDimFactorPartition binarySymmetricMI 0 0 γ :=
    oneDimFactorPartition_pos continuous_binarySymmetricMI.continuousOn 0 0 γ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hab with h0 | h1
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    simp [div_self hpos.ne']
  · simp only [h1, one_ne_zero, ↓reduceIte]
    rcases (by omega : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [oneDimFactorPartition_binarySymmetricMI_one_zero, mul_div_cancel_right₀ _ hpos.ne']
    · rw [oneDimFactorPartition_binarySymmetricMI_zero_one, mul_div_cancel_right₀ _ hpos.ne']

/-- Reduction of the log marginal likelihood (Eq. 26) to coincidence states `n_{1x} + n_{0x} ≥ 2`
minus `(card {x | n_{1x} + n_{0x} = 1}) * log 2`. -/
theorem log_marginalLikelihood_bivariateMutualInfo_eq_sum_coincidences
    {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    Real.log (marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin k ↦ 2 ≤ n₁ x + n₀ x),
        Real.log (oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) /
          oneDimFactorPartition binarySymmetricMI 0 0 (β / k))) -
      ((Finset.univ.filter (fun x : Fin k ↦ n₁ x + n₀ x = 1)).card : ℝ) * Real.log 2 := by
  classical
  rw [log_marginalLikelihood_bivariateMutualInfo_eq_sum]
  set f : Fin k → ℝ := fun x ↦
    Real.log (oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) /
      oneDimFactorPartition binarySymmetricMI 0 0 (β / k))
  have hpoint : ∀ x : Fin k, f x =
      (if 2 ≤ n₁ x + n₀ x then f x else 0) +
        (if n₁ x + n₀ x = 1 then -Real.log 2 else 0) := fun x ↦ by
    rcases lt_or_ge (n₁ x + n₀ x) 2 with hlt | hge
    · have hle : n₁ x + n₀ x ≤ 1 := by omega
      have hrat := oneDimFactorPartition_binarySymmetricMI_ratio_of_sum_le_one hle (β / k)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [f, hrat, h0]
      · simp [f, hrat, h1, Real.log_inv]
    · have hne1 : n₁ x + n₀ x ≠ 1 := by omega
      simp [f, hge, hne1]
  rw [Finset.sum_congr rfl fun x _ ↦ hpoint x, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- When no state has a coincidence (`∀ x, n_{1x} + n_{0x} ≤ 1`), the marginal likelihood is
constant in `β` and equals `(1 / 2) ^ (∑ x, (n_{1x} + n_{0x}))`. -/
theorem marginalLikelihood_bivariateMutualInfo_const_of_no_coincidences
    {k : ℕ} {n₁ n₀ : Fin k → ℕ} (hno : ∀ x : Fin k, n₁ x + n₀ x ≤ 1) (β : ℝ) :
    marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β =
      (1 / 2 : ℝ) ^ (∑ x : Fin k, (n₁ x + n₀ x)) := by
  have hbiv : bivariateMutualInfo k = additiveProperty binarySymmetricMI := rfl
  rw [hbiv, marginalLikelihood_additiveProperty_eq_prod]
  have hterm : ∀ x : Fin k,
      oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) /
        oneDimFactorPartition binarySymmetricMI 0 0 (β / k) =
      (1 / 2 : ℝ) ^ (n₁ x + n₀ x) := fun x ↦ by
    rw [oneDimFactorPartition_binarySymmetricMI_ratio_of_sum_le_one (hno x) (β / k)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hno x) with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hterm, Finset.prod_pow_eq_pow_sum]

/-- When no state has a coincidence, the logarithmic derivative of the marginal likelihood
vanishes everywhere in `β`. -/
theorem deriv_log_marginalLikelihood_bivariateMutualInfo_eq_zero_of_no_coincidences
    {k : ℕ} {n₁ n₀ : Fin k → ℕ} (hno : ∀ x : Fin k, n₁ x + n₀ x ≤ 1) (β : ℝ) :
    deriv (fun b ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
      (bivariateLikelihood n₁ n₀) (bivariateMutualInfo k) b)) β = 0 := by
  have hconst : (fun b ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
      (bivariateLikelihood n₁ n₀) (bivariateMutualInfo k) b)) =
      fun _ ↦ Real.log ((1 / 2 : ℝ) ^ (∑ x : Fin k, (n₁ x + n₀ x))) := by
    ext b
    rw [marginalLikelihood_bivariateMutualInfo_const_of_no_coincidences hno b]
  rw [hconst, deriv_const]

/-- Optimal hyperparameter equilibrium for mutual information (`template.tex:485`): at any local
maximizer `β₀` of `p(n | β)`, posterior and prior mean mutual information coincide
(`⟨I | n, β₀⟩ = ⟨I | β₀⟩`). -/
theorem memberPosteriorMean_eq_priorMean_of_isLocalMax_bivariateMutualInfo
    {k : ℕ} (n₁ n₀ : Fin k → ℕ) {β₀ : ℝ}
    (hmax : IsLocalMax (marginalLikelihood (unitCubeMeasure k)
      (bivariateLikelihood n₁ n₀) (bivariateMutualInfo k)) β₀) :
    memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β₀ =
      priorMean (unitCubeMeasure k) (bivariateMutualInfo k) β₀ := by
  refine memberPosteriorMean_eq_priorMean_of_isLocalMax
    (measurable_bivariateLikelihood n₁ n₀).aemeasurable
    (bivariateLikelihood_ae_nonneg n₁ n₀) ?_ ?_ (weightedBaseMeasure_bivariate_ne_zero n₁ n₀) hmax
  · change β₀ ∈ interior (integrableExpSet (additiveProperty binarySymmetricMI)
      (unitCubeMeasure k))
    rw [integrableExpSet_additiveProperty_eq_univ continuous_binarySymmetricMI.measurable
      continuous_binarySymmetricMI.continuousOn, interior_univ]
    trivial
  · change β₀ ∈ interior (integrableExpSet (additiveProperty binarySymmetricMI)
      (weightedBaseMeasure (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)))
    rw [integrableExpSet_additiveProperty_weighted_eq_univ n₁ n₀
      continuous_binarySymmetricMI.measurable continuous_binarySymmetricMI.continuousOn,
      interior_univ]
    trivial

end MutualInformationFactorization

end Papers.arxiv_2112_00671
