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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_00671.MaxEntPrior

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Compactness.Compact

/-!
# Factorized Bivariate Models on the Unit Hypercube

This module provides the shared bivariate model (`k` equiprobable `x`-states and binary
`y ∈ {0, 1}`, parametrized by conditional probabilities `q ∈ [0, 1]^k`) and exact factorization
theorems for additive properties `F(q) = k⁻¹ ∑_x φ(q_x)` used in Sections 3.1 and 3.2 of
Damián G. Hernández and Inés Samengo, *Inferring a property of a large system from a small number
of samples* (`arXiv:2112.00671v1`).

## Main declarations

- `unitIntervalMeasure` and `unitCubeMeasure`: Uniform Lebesgue measures on `[0, 1]` and
  `[0, 1]^k`.
- `bivariateLikelihood`: Multinomial conditional-probability likelihood
  `∏_x q_x^{n_{1x}} (1 - q_x)^{n_{0x}}`.
- `additiveProperty`: Additive system property `k⁻¹ ∑_x φ(q_x)`.
- `oneDimFactorPartition` and `oneDimFactorMean`: One-dimensional coordinate partition function
  and expectation.
- `priorPartition_additiveProperty_eq_prod`, `posteriorPartition_additiveProperty_eq_prod`,
  `marginalLikelihood_additiveProperty_eq_prod`, `log_marginalLikelihood_additiveProperty_eq_sum`,
  `memberPosteriorMean_additiveProperty_eq_avg`, `priorMean_additiveProperty_eq_oneDim`: Exact
  factorization of partition functions, marginal likelihoods, and expectations into one-dimensional
  integrals.

## Source correspondence

- Sections 3.1–3.2 (`eq12:priorq1`, `eq17:priorInfo`, `eq19:posteriorq1xInfo`,
  `eq20:marglikZx`): general factorization framework instantiated by `MarginalProbability`,
  `MutualInformation`, and `MutualInformationSharpness`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2112_00671

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Uniform Lebesgue measure restricted to the unit interval `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- `unitIntervalMeasure` is a probability measure. -/
instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- Uniform Lebesgue measure on the `k`-dimensional unit hypercube `[0, 1]^k`. -/
noncomputable def unitCubeMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ unitIntervalMeasure

/-- Definitional unfolding of `unitCubeMeasure`. -/
theorem unitCubeMeasure_def (k : ℕ) :
    unitCubeMeasure k = Measure.pi fun _ : Fin k ↦ unitIntervalMeasure := by rfl

/-- `unitCubeMeasure k` is a probability measure. -/
instance isProbabilityMeasure_unitCubeMeasure (k : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure k) := by
  rw [unitCubeMeasure_def]
  infer_instance

/-- Almost every point under `unitCubeMeasure k` lies in `[0, 1]^k`. -/
theorem ae_mem_Icc_unitCubeMeasure (k : ℕ) :
    ∀ᵐ q ∂(unitCubeMeasure k), ∀ x : Fin k, q x ∈ Set.Icc (0 : ℝ) 1 := by
  have : ∀ _ : Fin k, IsProbabilityMeasure unitIntervalMeasure :=
    fun _ ↦ isProbabilityMeasure_unitIntervalMeasure
  have hpi : unitCubeMeasure k (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitCubeMeasure_def, Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
      Real.volume_Icc]
    simp
  have hcompl : unitCubeMeasure k (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    have : IsProbabilityMeasure (unitCubeMeasure k) := isProbabilityMeasure_unitCubeMeasure k
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
      measure_univ, hpi, tsub_self]
  have hae : ∀ᵐ q ∂(unitCubeMeasure k),
      q ∈ Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact hcompl
  filter_upwards [hae] with q hq x
  exact hq x (Set.mem_univ x)

/-- Bivariate conditional-probability likelihood `∏_x q_x^{n_{1x}} (1 - q_x)^{n_{0x}}`. -/
def bivariateLikelihood {k : ℕ} (n₁ n₀ : Fin k → ℕ) (q : Fin k → ℝ) : ℝ :=
  ∏ x : Fin k, q x ^ n₁ x * (1 - q x) ^ n₀ x

/-- Definitional unfolding of `bivariateLikelihood`. -/
theorem bivariateLikelihood_def {k : ℕ} (n₁ n₀ : Fin k → ℕ) (q : Fin k → ℝ) :
    bivariateLikelihood n₁ n₀ q = ∏ x : Fin k, q x ^ n₁ x * (1 - q x) ^ n₀ x := by rfl

/-- Measurability of `bivariateLikelihood`. -/
theorem measurable_bivariateLikelihood {k : ℕ} (n₁ n₀ : Fin k → ℕ) :
    Measurable (bivariateLikelihood n₁ n₀) := by
  have h : bivariateLikelihood n₁ n₀ = fun q ↦ ∏ x : Fin k, q x ^ n₁ x * (1 - q x) ^ n₀ x := by
    ext q; exact bivariateLikelihood_def n₁ n₀ q
  rw [h]
  refine Finset.measurable_prod _ fun x _ ↦ ?_
  exact ((measurable_pi_apply x).pow_const _).mul
    ((measurable_const.sub (measurable_pi_apply x)).pow_const _)

/-- Nonnegativity of `bivariateLikelihood` on `[0, 1]^k`. -/
theorem bivariateLikelihood_nonneg {k : ℕ} (n₁ n₀ : Fin k → ℕ) {q : Fin k → ℝ}
    (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bivariateLikelihood n₁ n₀ q := by
  rw [bivariateLikelihood_def]
  refine Finset.prod_nonneg fun x _ ↦ mul_nonneg (pow_nonneg (hq x).1 _) ?_
  exact pow_nonneg (sub_nonneg.mpr (hq x).2) _

/-- Almost-everywhere nonnegativity of `bivariateLikelihood` under `unitCubeMeasure k`. -/
theorem bivariateLikelihood_ae_nonneg {k : ℕ} (n₁ n₀ : Fin k → ℕ) :
    0 ≤ᵐ[unitCubeMeasure k] bivariateLikelihood n₁ n₀ := by
  filter_upwards [ae_mem_Icc_unitCubeMeasure k] with q hq
  exact bivariateLikelihood_nonneg n₁ n₀ hq

/-- Upper bound `bivariateLikelihood n₁ n₀ q ≤ 1` on `[0, 1]^k`. -/
theorem bivariateLikelihood_le_one {k : ℕ} (n₁ n₀ : Fin k → ℕ) {q : Fin k → ℝ}
    (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    bivariateLikelihood n₁ n₀ q ≤ 1 := by
  rw [bivariateLikelihood_def]
  have hterm : ∀ x : Fin k, 0 ≤ q x ^ n₁ x * (1 - q x) ^ n₀ x ∧
      q x ^ n₁ x * (1 - q x) ^ n₀ x ≤ 1 := fun x ↦ by
    have h1 : 0 ≤ q x ^ n₁ x := pow_nonneg (hq x).1 _
    have h2 : 0 ≤ (1 - q x) ^ n₀ x := pow_nonneg (sub_nonneg.mpr (hq x).2) _
    have h1' : q x ^ n₁ x ≤ 1 := pow_le_one₀ (hq x).1 (hq x).2
    have h2' : (1 - q x) ^ n₀ x ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (hq x).2) (by linarith [(hq x).1])
    exact ⟨mul_nonneg h1 h2, by nlinarith⟩
  exact (Finset.prod_induction (f := fun x : Fin k ↦ q x ^ n₁ x * (1 - q x) ^ n₀ x)
    (p := fun a : ℝ ↦ 0 ≤ a ∧ a ≤ 1)
    (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ (fun x _ ↦ hterm x)).2

/-- Additive property `F(q) = k⁻¹ ∑_x φ(q_x)` on `[0, 1]^k`. -/
noncomputable def additiveProperty {k : ℕ} (φ : ℝ → ℝ) (q : Fin k → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ x : Fin k, φ (q x)

/-- Definitional unfolding of `additiveProperty`. -/
theorem additiveProperty_def {k : ℕ} (φ : ℝ → ℝ) (q : Fin k → ℝ) :
    additiveProperty φ q = (k : ℝ)⁻¹ * ∑ x : Fin k, φ (q x) := by rfl

/-- One-dimensional coordinate partition function
`Z_φ(a, b, γ) = ∫_{[0,1]} t^a (1 - t)^b exp(γ φ(t)) dt`. -/
noncomputable def oneDimFactorPartition (φ : ℝ → ℝ) (a b : ℕ) (γ : ℝ) : ℝ :=
  ∫ t, t ^ a * (1 - t) ^ b * Real.exp (γ * φ t) ∂unitIntervalMeasure

/-- Definitional unfolding of `oneDimFactorPartition`. -/
theorem oneDimFactorPartition_def (φ : ℝ → ℝ) (a b : ℕ) (γ : ℝ) :
    oneDimFactorPartition φ a b γ =
      ∫ t, t ^ a * (1 - t) ^ b * Real.exp (γ * φ t) ∂unitIntervalMeasure := by rfl

/-- One-dimensional coordinate posterior mean under weight `t^a (1 - t)^b exp(γ φ(t))`. -/
noncomputable def oneDimFactorMean (φ : ℝ → ℝ) (a b : ℕ) (γ : ℝ) : ℝ :=
  (∫ t, φ t * (t ^ a * (1 - t) ^ b * Real.exp (γ * φ t)) ∂unitIntervalMeasure) /
    oneDimFactorPartition φ a b γ

/-- Definitional unfolding of `oneDimFactorMean`. -/
theorem oneDimFactorMean_def (φ : ℝ → ℝ) (a b : ℕ) (γ : ℝ) :
    oneDimFactorMean φ a b γ =
      (∫ t, φ t * (t ^ a * (1 - t) ^ b * Real.exp (γ * φ t)) ∂unitIntervalMeasure) /
        oneDimFactorPartition φ a b γ := by rfl

/-- Integrability on `unitIntervalMeasure` of any function continuous on `[0, 1]`. -/
theorem integrable_unitIntervalMeasure_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Integrable g unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact hg.integrableOn_Icc

/-- Strict positivity of `oneDimFactorPartition φ a b γ` for any `φ` continuous on `[0, 1]`. -/
theorem oneDimFactorPartition_pos {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (0 : ℝ) 1))
    (a b : ℕ) (γ : ℝ) :
    0 < oneDimFactorPartition φ a b γ := by
  rw [oneDimFactorPartition_def, unitIntervalMeasure_def]
  set g : ℝ → ℝ := fun t ↦ t ^ a * (1 - t) ^ b * Real.exp (γ * φ t)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine (((continuousOn_id.pow a).mul ((continuousOn_const.sub continuousOn_id).pow b)).mul ?_)
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ)
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := hg_cont.integrableOn_Icc
  have hsub : Set.Icc ((1 : ℝ) / 4) (3 / 4) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := fun t ht ↦
    mul_nonneg (mul_nonneg (pow_nonneg ht.1 a) (pow_nonneg (sub_nonneg.mpr ht.2) b))
      (Real.exp_pos _).le
  have hle : ∫ t in Set.Icc ((1 : ℝ) / 4) (3 / 4), g t ≤ ∫ t in Set.Icc (0 : ℝ) 1, g t :=
    setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem measurableSet_Icc hg_nn)
      (Filter.Eventually.of_forall hsub)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4))
    (hg_cont.mono hsub)
  have hm_pos : 0 < g t₀ := by
    have h1 : 0 < t₀ := by linarith [ht₀.1]
    have h2 : 0 < 1 - t₀ := by linarith [ht₀.2]
    exact mul_pos (mul_pos (pow_pos h1 a) (pow_pos h2 b)) (Real.exp_pos _)
  have hconst_le : ∫ _t in Set.Icc ((1 : ℝ) / 4) (3 / 4), g t₀ ≤
      ∫ t in Set.Icc ((1 : ℝ) / 4) (3 / 4), g t := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hg_int.mono_set hsub)
      measurableSet_Icc fun t ht ↦ hmin ht
  have hconst_val : ∫ _t in Set.Icc ((1 : ℝ) / 4) (3 / 4), g t₀ = ((1 : ℝ) / 2) * g t₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]
    norm_num
  linarith

/-- Any continuous function `φ` on `[0, 1]` induces bounded `additiveProperty φ` on `[0, 1]^k`,
so `integrableExpSet (additiveProperty φ) (unitCubeMeasure k) = Set.univ`. -/
theorem integrableExpSet_additiveProperty_eq_univ {k : ℕ} {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) :
    integrableExpSet (additiveProperty φ) (unitCubeMeasure k) = Set.univ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hM' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ M := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hM t ht
  ext β
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hF_meas : Measurable (additiveProperty (k := k) φ) := by
    have h : additiveProperty (k := k) φ = fun q ↦ (k : ℝ)⁻¹ * ∑ x : Fin k, φ (q x) := by
      ext q; exact additiveProperty_def φ q
    rw [h]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun x _ ↦ hφ_meas.comp (measurable_pi_apply x))
  refine Integrable.of_bound ((hF_meas.const_mul β).exp.aestronglyMeasurable)
    (Real.exp (|β| * M)) ?_
  filter_upwards [ae_mem_Icc_unitCubeMeasure k] with q hq
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hF_le : |additiveProperty φ q| ≤ M := by
    rw [additiveProperty_def, abs_mul, abs_inv, Nat.abs_cast]
    have hsum : |∑ x : Fin k, φ (q x)| ≤ (k : ℝ) * M := by
      calc |∑ x : Fin k, φ (q x)|
          ≤ ∑ x : Fin k, |φ (q x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Fin k, M := Finset.sum_le_sum fun x _ ↦ hM' (q x) (hq x)
        _ = (k : ℝ) * M := by simp
    by_cases hk : k = 0
    · subst hk
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg (φ 0)) (hM' 0 ⟨le_rfl, zero_le_one⟩)
      simpa using hM_nn
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      rw [inv_mul_le_iff₀ hk_pos]
      exact hsum
  calc β * additiveProperty φ q ≤ |β * additiveProperty φ q| := le_abs_self _
    _ = |β| * |additiveProperty φ q| := abs_mul _ _
    _ ≤ |β| * M := mul_le_mul_of_nonneg_left hF_le (abs_nonneg β)

/-- Likewise, `integrableExpSet` for the likelihood-weighted cube measure is all of `ℝ`. -/
theorem integrableExpSet_additiveProperty_weighted_eq_univ {k : ℕ} (n₁ n₀ : Fin k → ℕ) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) :
    integrableExpSet (additiveProperty φ)
      (weightedBaseMeasure (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)) = Set.univ := by
  ext β
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hβ_cube : Integrable (fun q ↦ Real.exp (β * additiveProperty φ q)) (unitCubeMeasure k) := by
    have hmem : β ∈ integrableExpSet (additiveProperty φ) (unitCubeMeasure k) := by
      rw [integrableExpSet_additiveProperty_eq_univ hφ_meas hφ_cont]
      trivial
    exact hmem
  rw [weightedBaseMeasure_def,
    integrable_withDensity_iff (measurable_bivariateLikelihood n₁ n₀).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hβ_cube.mono'
    ((hβ_cube.aestronglyMeasurable.mul
      ((measurable_bivariateLikelihood n₁ n₀).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable)))
    ?_
  filter_upwards [ae_mem_Icc_unitCubeMeasure k] with q hq
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal (bivariateLikelihood_nonneg n₁ n₀ hq)]
  have hle : bivariateLikelihood n₁ n₀ q ≤ 1 := bivariateLikelihood_le_one n₁ n₀ hq
  nlinarith [Real.exp_pos (β * additiveProperty φ q)]

/-- Exact factorization of the posterior partition function into `k` one-dimensional integrals:
`Z(n, β) = ∏_x Z_φ(n_{1x}, n_{0x}, β / k)`. -/
theorem posteriorPartition_additiveProperty_eq_prod {k : ℕ} (n₁ n₀ : Fin k → ℕ) {φ : ℝ → ℝ}
    (β : ℝ) :
    posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (additiveProperty φ) β =
      ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k) := by
  rw [posteriorPartition_eq_integral (measurable_bivariateLikelihood n₁ n₀).aemeasurable
    (bivariateLikelihood_ae_nonneg n₁ n₀), unitCubeMeasure_def]
  have hprod : (fun q : Fin k → ℝ ↦
      Real.exp (β * additiveProperty φ q) * bivariateLikelihood n₁ n₀ q) =
      fun q ↦ ∏ x : Fin k, q x ^ n₁ x * (1 - q x) ^ n₀ x * Real.exp ((β / k) * φ (q x)) := by
    ext q
    rw [additiveProperty_def, bivariateLikelihood_def, ← mul_assoc, ← div_eq_mul_inv,
      Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    ring
  rw [hprod, integral_fintype_prod_eq_prod
    (f := fun x t ↦ t ^ n₁ x * (1 - t) ^ n₀ x * Real.exp ((β / k) * φ t))]
  rfl

/-- Exact factorization of the prior partition function:
`Z₀(β) = ∏_x Z_φ(0, 0, β / k) = Z_φ(0, 0, β / k)^k`. -/
theorem priorPartition_additiveProperty_eq_prod {k : ℕ} {φ : ℝ → ℝ} (β : ℝ) :
    priorPartition (unitCubeMeasure k) (additiveProperty φ) β =
      (oneDimFactorPartition φ 0 0 (β / k)) ^ k := by
  rw [priorPartition_eq_integral, unitCubeMeasure_def]
  have hprod : (fun q : Fin k → ℝ ↦ Real.exp (β * additiveProperty φ q)) =
      fun q ↦ ∏ x : Fin k, (q x ^ 0 * (1 - q x) ^ 0 * Real.exp ((β / k) * φ (q x))) := by
    ext q
    rw [additiveProperty_def, ← mul_assoc, ← div_eq_mul_inv, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    simp
  rw [hprod, integral_fintype_prod_eq_prod
    (f := fun _ t ↦ t ^ 0 * (1 - t) ^ 0 * Real.exp ((β / k) * φ t))]
  simp [oneDimFactorPartition_def]

/-- The likelihood-weighted hypercube measure is nonzero for any count vectors `n₁, n₀`. -/
theorem weightedBaseMeasure_bivariate_ne_zero {k : ℕ} (n₁ n₀ : Fin k → ℕ) :
    weightedBaseMeasure (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) ≠ 0 := by
  intro h0
  have hZ : posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
      (additiveProperty (fun _ ↦ (0 : ℝ))) 0 = 0 := by
    rw [posteriorPartition_def, h0, mgf]
    simp
  rw [posteriorPartition_additiveProperty_eq_prod] at hZ
  have hpos : 0 < ∏ x : Fin k, oneDimFactorPartition (fun _ ↦ (0 : ℝ)) (n₁ x) (n₀ x) (0 / k) :=
    Finset.prod_pos fun x _ ↦ oneDimFactorPartition_pos continuousOn_const _ _ _
  linarith

/-- Exact factorization of the marginal likelihood:
`p(n | β) = ∏_x (Z_φ(n_{1x}, n_{0x}, β / k) / Z_φ(0, 0, β / k))`. -/
theorem marginalLikelihood_additiveProperty_eq_prod {k : ℕ} (n₁ n₀ : Fin k → ℕ) {φ : ℝ → ℝ}
    (β : ℝ) :
    marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (additiveProperty φ) β =
      ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k) /
        oneDimFactorPartition φ 0 0 (β / k) := by
  rw [marginalLikelihood_eq_div_partition (measurable_bivariateLikelihood n₁ n₀).aemeasurable
      (bivariateLikelihood_ae_nonneg n₁ n₀),
    posteriorPartition_additiveProperty_eq_prod, priorPartition_additiveProperty_eq_prod,
    Finset.prod_div_distrib]
  simp

/-- Exact additive decomposition of the log marginal likelihood:
`log p(n | β) = ∑_x log (Z_φ(n_{1x}, n_{0x}, β / k) / Z_φ(0, 0, β / k))`. -/
theorem log_marginalLikelihood_additiveProperty_eq_sum {k : ℕ} (n₁ n₀ : Fin k → ℕ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) (β : ℝ) :
    Real.log (marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (additiveProperty φ) β) =
      ∑ x : Fin k, Real.log (oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k) /
        oneDimFactorPartition φ 0 0 (β / k)) := by
  rw [marginalLikelihood_additiveProperty_eq_prod, Real.log_prod]
  intro x _
  exact (div_pos (oneDimFactorPartition_pos hφ _ _ _) (oneDimFactorPartition_pos hφ 0 0 _)).ne'

/-- Exact factorization of the member posterior mean as the average of one-dimensional coordinate
expectations: `⟨F | n, β⟩ = k⁻¹ ∑_x oneDimFactorMean φ (n_{1x}) (n_{0x}) (β / k)`. -/
theorem memberPosteriorMean_additiveProperty_eq_avg {k : ℕ} (n₁ n₀ : Fin k → ℕ) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) (β : ℝ) :
    memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (additiveProperty φ) β =
      (k : ℝ)⁻¹ * ∑ x : Fin k, oneDimFactorMean φ (n₁ x) (n₀ x) (β / k) := by
  set w : Fin k → ℝ → ℝ := fun x t ↦
    t ^ n₁ x * (1 - t) ^ n₀ x * Real.exp ((β / k) * φ t)
  have hw_int : ∀ x : Fin k, Integrable (w x) unitIntervalMeasure := fun x ↦
    integrable_unitIntervalMeasure_of_continuousOn <|
      (((continuousOn_id.pow _).mul ((continuousOn_const.sub continuousOn_id).pow _)).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)))
  have hφw_int : ∀ x : Fin k, Integrable (fun t ↦ φ t * w x t) unitIntervalMeasure := fun x ↦
    integrable_unitIntervalMeasure_of_continuousOn <|
      hφ_cont.mul (((continuousOn_id.pow _).mul
        ((continuousOn_const.sub continuousOn_id).pow _)).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont)))
  have hZ_eq : posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
      (additiveProperty φ) β = ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k) :=
    posteriorPartition_additiveProperty_eq_prod n₁ n₀ β
  have hZ_pos : ∀ x : Fin k, 0 < oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k) :=
    fun x ↦ oneDimFactorPartition_pos hφ_cont _ _ _
  have hZ_prod_pos : 0 < ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k) :=
    Finset.prod_pos fun x _ ↦ hZ_pos x
  rw [memberPosteriorMean_def, maxEntPosterior_def, integral_tilted]
  have hZ_mgf : ∫ q, Real.exp (β * additiveProperty φ q)
      ∂(weightedBaseMeasure (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)) =
      posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (additiveProperty φ) β := by
    rw [posteriorPartition_def, mgf]
  rw [hZ_mgf, weightedBaseMeasure_def]
  have hmeas_L : AEMeasurable (fun q ↦ ENNReal.ofReal (bivariateLikelihood n₁ n₀ q))
      (unitCubeMeasure k) := (measurable_bivariateLikelihood n₁ n₀).ennreal_ofReal.aemeasurable
  have hlt_L : ∀ᵐ q ∂(unitCubeMeasure k),
      ENNReal.ofReal (bivariateLikelihood n₁ n₀ q) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_L hlt_L]
  have hae_integrand : (fun q ↦ (ENNReal.ofReal (bivariateLikelihood n₁ n₀ q)).toReal •
      (Real.exp (β * additiveProperty φ q) /
        posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
          (additiveProperty φ) β) • additiveProperty φ q) =ᵐ[unitCubeMeasure k]
      fun q ↦ ((k : ℝ)⁻¹ / ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k)) *
        ∑ x : Fin k, ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y) := by
    filter_upwards [ae_mem_Icc_unitCubeMeasure k] with q hq
    rw [ENNReal.toReal_ofReal (bivariateLikelihood_nonneg n₁ n₀ hq), smul_eq_mul, smul_eq_mul,
      hZ_eq, additiveProperty_def]
    have hprod_w : Real.exp (β * ((k : ℝ)⁻¹ * ∑ x : Fin k, φ (q x))) *
        bivariateLikelihood n₁ n₀ q = ∏ y : Fin k, w y (q y) := by
      rw [bivariateLikelihood_def, ← mul_assoc, ← div_eq_mul_inv, Finset.mul_sum, Real.exp_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      simp only [w]
      ring
    have hsum_prod : (∑ x : Fin k, φ (q x)) * ∏ y : Fin k, w y (q y) =
        ∑ x : Fin k, ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ w y (q y)) (Finset.mem_univ x),
        ← Finset.mul_prod_erase Finset.univ
          (fun y ↦ if y = x then φ (q y) * w y (q y) else w y (q y)) (Finset.mem_univ x)]
      simp only [↓reduceIte]
      rw [← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [hne]
    calc bivariateLikelihood n₁ n₀ q *
          ((Real.exp (β * ((k : ℝ)⁻¹ * ∑ x : Fin k, φ (q x))) /
            ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k)) *
            ((k : ℝ)⁻¹ * ∑ x : Fin k, φ (q x)))
        = ((k : ℝ)⁻¹ / ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k)) *
            ((∑ x : Fin k, φ (q x)) *
              (Real.exp (β * ((k : ℝ)⁻¹ * ∑ x : Fin k, φ (q x))) *
                bivariateLikelihood n₁ n₀ q)) := by ring
      _ = ((k : ℝ)⁻¹ / ∏ x : Fin k, oneDimFactorPartition φ (n₁ x) (n₀ x) (β / k)) *
            ∑ x : Fin k, ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y) := by
          rw [hprod_w, hsum_prod]
  rw [integral_congr_ae hae_integrand, integral_const_mul]
  have hint_term : ∀ x ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun q : Fin k → ℝ ↦
        ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y)) (unitCubeMeasure k) := by
    intro x _
    rw [unitCubeMeasure_def]
    refine Integrable.fintype_prod (f := fun y t ↦ if y = x then φ t * w y t else w y t) fun y ↦ ?_
    by_cases hyx : y = x
    · subst hyx
      simpa using hφw_int y
    · simpa [hyx] using hw_int y
  have hint_sum : ∀ (s : Finset (Fin k)),
      (∀ x ∈ s, Integrable (fun q : Fin k → ℝ ↦
        ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y)) (unitCubeMeasure k)) →
      Integrable (fun q : Fin k → ℝ ↦
        ∑ x ∈ s, ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y))
        (unitCubeMeasure k) ∧
      ∫ q, (∑ x ∈ s, ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y))
        ∂(unitCubeMeasure k) =
      ∑ x ∈ s, ∫ q, (∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y))
        ∂(unitCubeMeasure k) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hs
      have h1 := hs a (Finset.mem_insert_self a s)
      obtain ⟨h2, h2_eq⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
      have hsum_fn : (fun q : Fin k → ℝ ↦
          ∑ x ∈ insert a s, ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y)) =
          fun q ↦ (∏ y : Fin k, if y = a then φ (q y) * w y (q y) else w y (q y)) +
            (∑ x ∈ s, ∏ y : Fin k, if y = x then φ (q y) * w y (q y) else w y (q y)) := by
        ext q
        exact Finset.sum_insert ha
      rw [hsum_fn]
      exact ⟨h1.add h2, by rw [integral_add h1 h2, Finset.sum_insert ha, h2_eq]⟩
  rw [(hint_sum Finset.univ hint_term).2, unitCubeMeasure_def]
  have hterm_eq : ∀ x : Fin k,
      (∫ q : Fin k → ℝ, ∏ y : Fin k, (if y = x then φ (q y) * w y (q y) else w y (q y))
        ∂(Measure.pi fun _ : Fin k ↦ unitIntervalMeasure)) =
      oneDimFactorMean φ (n₁ x) (n₀ x) (β / k) *
        ∏ y : Fin k, oneDimFactorPartition φ (n₁ y) (n₀ y) (β / k) := by
    intro x
    rw [integral_fintype_prod_eq_prod (f := fun y t ↦ if y = x then φ t * w y t else w y t)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase Finset.univ (fun y ↦ oneDimFactorPartition φ (n₁ y) (n₀ y) (β / k))
        (Finset.mem_univ x)]
    simp only [↓reduceIte]
    have herase : ∏ y ∈ Finset.univ.erase x,
        (∫ t, (if y = x then φ t * w y t else w y t) ∂unitIntervalMeasure) =
        ∏ y ∈ Finset.univ.erase x, oneDimFactorPartition φ (n₁ y) (n₀ y) (β / k) := by
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      simp only [hne, ↓reduceIte, oneDimFactorPartition_def, w]
    rw [herase, oneDimFactorMean_def, ← mul_assoc, div_mul_cancel₀ _ (hZ_pos x).ne']
  simp_rw [hterm_eq, ← Finset.sum_mul]
  field_simp [hZ_prod_pos.ne']

/-- Exact one-dimensional reduction of the prior mean for an additive property (for `k > 0`):
`⟨F | β⟩ = oneDimFactorMean φ 0 0 (β / k)`. -/
theorem priorMean_additiveProperty_eq_oneDim {k : ℕ} (hk : 0 < k) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) (β : ℝ) :
    priorMean (unitCubeMeasure k) (additiveProperty φ) β =
      oneDimFactorMean φ 0 0 (β / k) := by
  have hL1 : bivariateLikelihood (fun _ : Fin k ↦ 0) (fun _ : Fin k ↦ 0) = fun _ ↦ 1 := by
    ext q
    simp [bivariateLikelihood_def]
  have hwt : weightedBaseMeasure (unitCubeMeasure k)
      (bivariateLikelihood (fun _ : Fin k ↦ 0) (fun _ : Fin k ↦ 0)) = unitCubeMeasure k := by
    rw [weightedBaseMeasure_def, hL1]
    simp
  have hprior : priorMean (unitCubeMeasure k) (additiveProperty φ) β =
      memberPosteriorMean (unitCubeMeasure k)
        (bivariateLikelihood (fun _ : Fin k ↦ 0) (fun _ : Fin k ↦ 0))
        (additiveProperty φ) β := by
    rw [priorMean_def, maxEntPrior_def, memberPosteriorMean_def, maxEntPosterior_def, hwt]
  rw [hprior, memberPosteriorMean_additiveProperty_eq_avg _ _ hφ_cont β]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]

end Papers.arxiv_2112_00671
