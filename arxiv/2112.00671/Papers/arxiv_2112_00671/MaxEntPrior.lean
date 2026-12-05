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

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2112_00671.BayesianFramework

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted

/-!
# Maximum-Entropy Exponential Base Priors and Optimal Hyperparameter Selection

This module formalizes Sections 2.4–2.6 of Damián G. Hernández and Inés Samengo,
*Inferring a property of a large system from a small number of samples* (`arXiv:2112.00671v1`).

## Main declarations

- `maxEntPrior`, `priorPartition`, `priorMean`: The maximum-entropy exponential base family
  `p(q | β) = exp(β F(q)) / Z₀(β)`, its partition function `Z₀(β) = ∫ exp(β F(q)) dν(q)`, and
  its prior mean `⟨F | β⟩ = ∫ F(q) dp(q | β)`.
- `relDiffEntropy_eq_maxEnt_sub_klDiv`, `relDiffEntropy_le_maxEntPrior`, and
  `relDiffEntropy_eq_maxEntPrior_iff`: Maximum-entropy variational principle — among all
  probability measures with a prescribed expectation of `F`, `maxEntPrior ν F β` uniquely
  maximizes the relative differential entropy `relDiffEntropy ν μ`.
- `hasDerivAt_log_priorPartition`, `hasDerivAt_priorMean`, `strictMonoOn_priorMean`, and
  `existsUnique_beta_of_priorMean_mem_Ioo`: Cumulant derivatives of `log Z₀(β)`, strict
  monotonicity, and bijective correspondence between exponential coordinate `β` and mixed mean
  coordinate `f = ⟨F | β⟩` when `F` has positive variance.
- `weightedBaseMeasure`, `posteriorPartition`, `maxEntPosterior`, `memberPosteriorMean`,
  `marginalLikelihood`: The posterior distribution `p(q | n, β)` for a fixed member `β`, its
  partition function `Z(n, β)`, member estimate `⟨F | n, β⟩`, and marginal likelihood `p(n | β)`.
- `maxEntPosterior_eq_posteriorMeasure`, `memberPosteriorMean_eq_deriv_log_posteriorPartition`,
  `variance_maxEntPosterior_eq_iteratedDeriv_two`: Bayes' rule equivalence and cumulant
  generating function identities for the posterior mean and variance.
- `marginalLikelihood_eq_div_partition`, `hasDerivAt_log_marginalLikelihood`, and
  `memberPosteriorMean_eq_priorMean_of_isLocalMax`: Marginal likelihood as partition-function
  ratio `Z(n, β) / Z₀(β)` and the stationary-point equilibrium `⟨F | n, β₀⟩ = ⟨F | β₀⟩`.

## Source correspondence

- Section 2.4 (`eq06:condFprior`, `eq07:priorMaxEnt`): `maxEntPrior`, `priorPartition`,
  `priorMean`, `relDiffEntropy_le_maxEntPrior`, `relDiffEntropy_eq_maxEntPrior_iff`,
  `strictMonoOn_priorMean`, `existsUnique_beta_of_priorMean_mem_Ioo`, `maxEntPrior_zero`.
- Section 2.5 (`eq08:posterior`, `eq09:memberPostGuess`, variance formula): `maxEntPosterior`,
  `posteriorPartition`, `memberPosteriorMean`, `maxEntPosterior_eq_posteriorMeasure`,
  `hasDerivAt_log_posteriorPartition`, `memberPosteriorMean_eq_deriv_log_posteriorPartition`,
  `variance_maxEntPosterior_eq_iteratedDeriv_two`.
- Section 2.6 (`eq10:posteriorEvidence`, `eq11:peakMargLik`): `marginalLikelihood`,
  `marginalLikelihood_eq_div_partition`, `log_marginalLikelihood_eq_sub`,
  `hasDerivAt_log_marginalLikelihood`, `memberPosteriorMean_eq_priorMean_of_isLocalMax`.

## Formalization Notes

None for Sections 2.4–2.6.
-/

public section

namespace Papers.arxiv_2112_00671

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {Q : Type*} [MeasurableSpace Q]

section MaxEntBaseFamily

/-- Maximum-entropy exponential base prior `p(q | β) dq = (exp(β F(q)) / Z₀(β)) dν(q)` with
canonical exponential tilting `ν.tilted (β * F ·)`. -/
noncomputable def maxEntPrior (ν : Measure Q) (F : Q → ℝ) (β : ℝ) : Measure Q :=
  ν.tilted (fun q ↦ β * F q)

/-- Definitional unfolding of `maxEntPrior`. -/
theorem maxEntPrior_def (ν : Measure Q) (F : Q → ℝ) (β : ℝ) :
    maxEntPrior ν F β = ν.tilted (fun q ↦ β * F q) := by rfl

/-- Prior partition function `Z₀(β) = ∫ exp(β F(q)) dν(q)` (canonical `mgf F ν β`). -/
noncomputable def priorPartition (ν : Measure Q) (F : Q → ℝ) (β : ℝ) : ℝ :=
  mgf F ν β

/-- Definitional unfolding of `priorPartition`. -/
theorem priorPartition_def (ν : Measure Q) (F : Q → ℝ) (β : ℝ) :
    priorPartition ν F β = mgf F ν β := by rfl

/-- Prior partition function written as a Bochner integral. -/
theorem priorPartition_eq_integral (ν : Measure Q) (F : Q → ℝ) (β : ℝ) :
    priorPartition ν F β = ∫ q, Real.exp (β * F q) ∂ν := by
  rw [priorPartition_def, mgf]

/-- Prior mean of the property `⟨F | β⟩ = ∫ F(q) dp(q | β)`. -/
noncomputable def priorMean (ν : Measure Q) (F : Q → ℝ) (β : ℝ) : ℝ :=
  ∫ q, F q ∂(maxEntPrior ν F β)

/-- Definitional unfolding of `priorMean`. -/
theorem priorMean_def (ν : Measure Q) (F : Q → ℝ) (β : ℝ) :
    priorMean ν F β = ∫ q, F q ∂(maxEntPrior ν F β) := by rfl

/-- At `β = 0`, the maximum-entropy prior reduces to the uniform probability measure
`(ν univ)⁻¹ • ν` on the reference space. -/
theorem maxEntPrior_zero (ν : Measure Q) (F : Q → ℝ) :
    maxEntPrior ν F 0 = (ν Set.univ)⁻¹ • ν := by
  rw [maxEntPrior_def]
  have h0 : (fun q : Q ↦ (0 : ℝ) * F q) = 0 := by ext q; simp
  rw [h0, tilted_zero']

/-- At `β = 0`, the prior mean equals the uniform average `(ν.real univ)⁻¹ * ∫ F dν`. -/
theorem priorMean_zero (ν : Measure Q) (F : Q → ℝ) :
    priorMean ν F 0 = (ν.real Set.univ)⁻¹ * ∫ q, F q ∂ν := by
  rw [priorMean_def, maxEntPrior_zero, integral_smul_measure, ENNReal.toReal_inv,
    measureReal_def, smul_eq_mul]

/-- The maximum-entropy prior `maxEntPrior ν F β` is a probability measure whenever `ν ≠ 0` and
`exp(β F)` is `ν`-integrable. -/
theorem isProbabilityMeasure_maxEntPrior {ν : Measure Q} [NeZero ν] {F : Q → ℝ} {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν) :
    IsProbabilityMeasure (maxEntPrior ν F β) := by
  rw [maxEntPrior_def]
  exact isProbabilityMeasure_tilted hβ

/-- Positivity of the prior partition function `Z₀(β) > 0` when `ν ≠ 0` and `exp(β F)` is
`ν`-integrable. -/
theorem priorPartition_pos {ν : Measure Q} [NeZero ν] {F : Q → ℝ} {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν) :
    0 < priorPartition ν F β := by
  rw [priorPartition_def]
  exact mgf_pos' (NeZero.ne ν) hβ

/-- Pointwise a.e. relation between the log-likelihood ratio against `maxEntPrior ν F β` and the
log-likelihood ratio against the reference measure `ν`. -/
private lemma llr_maxEntPrior_ae {ν μ : Measure Q} [IsFiniteMeasure ν] [NeZero ν]
    [IsProbabilityMeasure μ] {F : Q → ℝ} {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν) (hμν : μ ≪ ν) :
    llr μ (maxEntPrior ν F β) =ᵐ[μ]
      fun q ↦ llr μ ν q - β * F q + Real.log (priorPartition ν F β) := by
  have hZ : 0 < priorPartition ν F β := priorPartition_pos hβ
  have hrn : (fun q ↦ (μ.rnDeriv (maxEntPrior ν F β) q).toReal) =ᵐ[ν]
      fun q ↦ Real.exp (-(β * F q)) * priorPartition ν F β * (μ.rnDeriv ν q).toReal := by
    rw [maxEntPrior_def, priorPartition_eq_integral]
    exact toReal_rnDeriv_tilted_right μ ν hβ
  have hrn_μ : (fun q ↦ (μ.rnDeriv (maxEntPrior ν F β) q).toReal) =ᵐ[μ]
      fun q ↦ Real.exp (-(β * F q)) * priorPartition ν F β * (μ.rnDeriv ν q).toReal :=
    hμν hrn
  have hpos_μ : ∀ᵐ q ∂μ, 0 < (μ.rnDeriv ν q).toReal := by
    filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with q h0 hlt
    exact ENNReal.toReal_pos h0.ne' hlt.ne
  filter_upwards [hrn_μ, hpos_μ] with q hq hqpos
  change Real.log (μ.rnDeriv (maxEntPrior ν F β) q).toReal =
    Real.log (μ.rnDeriv ν q).toReal - β * F q + Real.log (priorPartition ν F β)
  rw [hq, Real.log_mul (mul_pos (Real.exp_pos _) hZ).ne' hqpos.ne',
    Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  ring

/-- Helper: `relDiffEntropy ν μ` for a probability measure `μ ≪ ν` when `llr μ ν` is not
`μ`-integrable equals `⊥`. -/
private lemma relDiffEntropy_eq_bot_of_not_integrable_llr {ν μ : Measure Q}
    [IsFiniteMeasure ν] [NeZero ν] [IsProbabilityMeasure μ]
    (hμν : μ ≪ ν) (hnot : ¬ Integrable (llr μ ν) μ) :
    relDiffEntropy ν μ = ⊥ := by
  rw [relDiffEntropy_eq_log_measureReal_univ_sub_klDiv ν μ]
  have hconst : (ν Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)
  have htop : (ν Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (NeZero.ne (ν Set.univ))
  set c : ℝ≥0 := (ν Set.univ)⁻¹.toNNReal
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hconst
    rw [← ENNReal.coe_toNNReal htop]
    exact_mod_cast h0
  have hsmul_eq : (ν Set.univ)⁻¹ • ν = c • ν := by
    change (ν Set.univ)⁻¹ • ν = ((c : ℝ≥0∞) • ν)
    rw [ENNReal.coe_toNNReal htop]
  have hkl_top : klDiv μ ((ν Set.univ)⁻¹ • ν) = ∞ := by
    by_contra hne
    rw [hsmul_eq, klDiv_smul_right_eq_smul_left hc_ne] at hne
    have hmul_ne : klDiv (c⁻¹ • μ) ν ≠ ∞ := by
      intro hinf
      apply hne
      rw [hinf, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc_ne)]
    have hll : Integrable (llr (c⁻¹ • μ) ν) (c⁻¹ • μ) := (klDiv_ne_top_iff.mp hmul_ne).2
    have hll_μ : Integrable (llr (c⁻¹ • μ) ν) μ := by
      have h1 := hll.smul_measure_nnreal (c := c)
      simpa [smul_smul, mul_inv_cancel₀ hc_ne] using h1
    have hrn_ae : llr (c⁻¹ • μ) ν =ᵐ[μ] fun q ↦ llr μ ν q + Real.log (c⁻¹ : ℝ) := by
      have h1 : (c⁻¹ • μ).rnDeriv ν =ᵐ[ν] fun q ↦ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * μ.rnDeriv ν q := by
        filter_upwards [Measure.rnDeriv_smul_left_of_ne_top
          μ ν (r := ((c⁻¹ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top] with q hq
        simpa [Measure.nnreal_smul_coe_apply, Pi.smul_apply, smul_eq_mul] using hq
      have hpos : ∀ᵐ q ∂μ, 0 < (μ.rnDeriv ν q).toReal := by
        filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with q h0 hlt
        exact ENNReal.toReal_pos h0.ne' hlt.ne
      filter_upwards [hμν h1, hpos] with q hq hqpos
      change Real.log (((c⁻¹ • μ).rnDeriv ν q).toReal) =
        Real.log (μ.rnDeriv ν q).toReal + Real.log (c⁻¹ : ℝ)
      have hc_inv_pos : (0 : ℝ) < (c : ℝ)⁻¹ :=
        inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc_ne))
      rw [hq, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
        Real.log_mul hc_inv_pos.ne' hqpos.ne', add_comm]
    have hllr_int : Integrable (llr μ ν) μ := by
      have hsub : llr μ ν =ᵐ[μ] fun q ↦ llr (c⁻¹ • μ) ν q - Real.log (c⁻¹ : ℝ) := by
        filter_upwards [hrn_ae] with q hq; linarith
      exact (hll_μ.sub (integrable_const _)).congr hsub.symm
    exact hnot hllr_int
  rw [hkl_top]
  simp

/-- Exact entropy–KL decomposition: for any finite nonzero reference measure `ν`, any
`β` with `exp(β F)` `ν`-integrable, and any probability measure `μ` with `Integrable F μ`,
`relDiffEntropy ν μ = (log Z₀(β) - β ∫ F dμ) - D_KL(μ ‖ maxEntPrior ν F β)`. -/
theorem relDiffEntropy_eq_maxEnt_sub_klDiv {ν μ : Measure Q} [IsFiniteMeasure ν] [NeZero ν]
    [IsProbabilityMeasure μ] {F : Q → ℝ} {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν) (hFμ : Integrable F μ) :
    relDiffEntropy ν μ =
      ((Real.log (priorPartition ν F β) - β * ∫ q, F q ∂μ : ℝ) : EReal) -
        (klDiv μ (maxEntPrior ν F β) : EReal) := by
  have : IsProbabilityMeasure (maxEntPrior ν F β) := isProbabilityMeasure_maxEntPrior hβ
  have hπν : maxEntPrior ν F β ≪ ν := tilted_absolutelyContinuous ν _
  have hνπ : ν ≪ maxEntPrior ν F β := absolutelyContinuous_tilted hβ
  by_cases hμν : μ ≪ ν
  · have hμπ : μ ≪ maxEntPrior ν F β := hμν.trans hνπ
    have hllr_ae := llr_maxEntPrior_ae hβ hμν
    by_cases hint : Integrable (llr μ ν) μ
    · have hint_sub : Integrable (fun q ↦ llr μ ν q - β * F q) μ :=
        hint.sub (hFμ.const_mul β)
      have hint_π : Integrable (llr μ (maxEntPrior ν F β)) μ :=
        (hint_sub.add (integrable_const _)).congr hllr_ae.symm
      have hint_eval : ∫ q, llr μ (maxEntPrior ν F β) q ∂μ =
          (∫ q, llr μ ν q ∂μ) - β * (∫ q, F q ∂μ) + Real.log (priorPartition ν F β) := by
        rw [integral_congr_ae hllr_ae]
        have hadd : ∫ q, (llr μ ν q - β * F q) + Real.log (priorPartition ν F β) ∂μ =
            (∫ q, (llr μ ν q - β * F q) ∂μ) + ∫ _q, Real.log (priorPartition ν F β) ∂μ :=
          integral_add hint_sub (integrable_const _)
        rw [hadd, integral_sub hint (hFμ.const_mul β), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      have hkl : klDiv μ (maxEntPrior ν F β) =
          ENNReal.ofReal ((∫ q, llr μ ν q ∂μ) - β * (∫ q, F q ∂μ) +
            Real.log (priorPartition ν F β)) := by
        rw [klDiv_of_ac_of_integrable hμπ hint_π, probReal_univ, probReal_univ,
          add_sub_cancel_right, hint_eval]
      have hkl_nn : 0 ≤ (∫ q, llr μ ν q ∂μ) - β * (∫ q, F q ∂μ) +
          Real.log (priorPartition ν F β) := by
        have h0 := integral_llr_add_sub_measure_univ_nonneg hμπ hint_π
        rw [probReal_univ, probReal_univ, add_sub_cancel_right, hint_eval] at h0
        exact h0
      have hrn_int : Integrable (fun q ↦ (μ.rnDeriv ν q).toReal *
          Real.log (μ.rnDeriv ν q).toReal) ν := by
        simpa [llr, smul_eq_mul] using (integrable_rnDeriv_smul_iff hμν).mpr hint
      rw [relDiffEntropy_eq_neg_integral_llr hμν hrn_int, hkl,
        EReal.coe_ennreal_ofReal, max_eq_left hkl_nn, ← EReal.coe_sub]
      congr 1
      ring
    · have hnot_π : ¬ Integrable (llr μ (maxEntPrior ν F β)) μ := by
        intro hint_π
        apply hint
        have hback : llr μ ν =ᵐ[μ] fun q ↦ llr μ (maxEntPrior ν F β) q + β * F q -
            Real.log (priorPartition ν F β) := by
          filter_upwards [hllr_ae] with q hq
          linarith
        exact ((hint_π.add (hFμ.const_mul β)).sub (integrable_const _)).congr hback.symm
      rw [klDiv_of_not_integrable hnot_π, relDiffEntropy_eq_bot_of_not_integrable_llr hμν hint]
      simp
  · have hnot_μπ : ¬ μ ≪ maxEntPrior ν F β := fun h ↦ hμν (h.trans hπν)
    rw [relDiffEntropy_of_not_absolutelyContinuous hμν, klDiv_of_not_ac hnot_μπ]
    simp

/-- Closed-form relative differential entropy of the maximum-entropy prior:
`H[p(· | β)] = log Z₀(β) - β ⟨F | β⟩`. -/
theorem relDiffEntropy_maxEntPrior_eq {ν : Measure Q} [IsFiniteMeasure ν] [NeZero ν]
    {F : Q → ℝ} {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν)
    (hFπ : Integrable F (maxEntPrior ν F β)) :
    relDiffEntropy ν (maxEntPrior ν F β) =
      ((Real.log (priorPartition ν F β) - β * priorMean ν F β : ℝ) : EReal) := by
  have : IsProbabilityMeasure (maxEntPrior ν F β) := isProbabilityMeasure_maxEntPrior hβ
  rw [relDiffEntropy_eq_maxEnt_sub_klDiv hβ hFπ, klDiv_self, priorMean_def]
  simp

/-- Maximum-entropy variational inequality: among all probability measures `μ` with
`∫ F dμ = ⟨F | β⟩`, the exponential base prior `maxEntPrior ν F β` maximizes relative differential
entropy `relDiffEntropy ν μ`. -/
theorem relDiffEntropy_le_maxEntPrior {ν μ : Measure Q} [IsFiniteMeasure ν] [NeZero ν]
    [IsProbabilityMeasure μ] {F : Q → ℝ} {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν)
    (hFπ : Integrable F (maxEntPrior ν F β))
    (hFμ : Integrable F μ) (hmean : ∫ q, F q ∂μ = priorMean ν F β) :
    relDiffEntropy ν μ ≤ relDiffEntropy ν (maxEntPrior ν F β) := by
  rw [relDiffEntropy_eq_maxEnt_sub_klDiv hβ hFμ, hmean, relDiffEntropy_maxEntPrior_eq hβ hFπ]
  set c : ℝ := Real.log (priorPartition ν F β) - β * priorMean ν F β
  cases hkl : klDiv μ (maxEntPrior ν F β) with
  | top => simp
  | coe r =>
    have hcoe : (((r : ℝ≥0∞) : EReal)) = ((r : ℝ) : EReal) := rfl
    rw [hcoe, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (sub_le_self c r.coe_nonneg)

/-- Uniqueness of the maximum-entropy prior: under the mean constraint `∫ F dμ = ⟨F | β⟩`,
equality `relDiffEntropy ν μ = relDiffEntropy ν (maxEntPrior ν F β)` holds if and only if
`μ = maxEntPrior ν F β`. -/
theorem relDiffEntropy_eq_maxEntPrior_iff {ν μ : Measure Q} [IsFiniteMeasure ν] [NeZero ν]
    [IsProbabilityMeasure μ] {F : Q → ℝ} {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν)
    (hFπ : Integrable F (maxEntPrior ν F β))
    (hFμ : Integrable F μ) (hmean : ∫ q, F q ∂μ = priorMean ν F β) :
    relDiffEntropy ν μ = relDiffEntropy ν (maxEntPrior ν F β) ↔ μ = maxEntPrior ν F β := by
  have : IsProbabilityMeasure (maxEntPrior ν F β) := isProbabilityMeasure_maxEntPrior hβ
  rw [relDiffEntropy_eq_maxEnt_sub_klDiv hβ hFμ, hmean, relDiffEntropy_maxEntPrior_eq hβ hFπ]
  set c : ℝ := Real.log (priorPartition ν F β) - β * priorMean ν F β
  constructor
  · intro h
    have hkl0 : klDiv μ (maxEntPrior ν F β) = 0 := by
      cases hkl : klDiv μ (maxEntPrior ν F β) with
      | top =>
        rw [hkl] at h
        simp at h
      | coe r =>
        rw [hkl] at h
        have hcoe : (((r : ℝ≥0∞) : EReal)) = ((r : ℝ) : EReal) := rfl
        rw [hcoe, ← EReal.coe_sub] at h
        have hr : c - (r : ℝ) = c := EReal.coe_eq_coe_iff.mp h
        have hr0 : (r : ℝ) = 0 := by linarith
        exact_mod_cast NNReal.eq hr0
    exact klDiv_eq_zero_iff.mp hkl0
  · intro hμ
    rw [hμ, klDiv_self]
    simp

/-- The derivative of `log Z₀(β)` equals the prior mean `⟨F | β⟩`. -/
theorem hasDerivAt_log_priorPartition {ν : Measure Q} {F : Q → ℝ} {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet F ν)) :
    HasDerivAt (fun b ↦ Real.log (priorPartition ν F b)) (priorMean ν F β) β := by
  have heq : (fun b ↦ Real.log (priorPartition ν F b)) = cgf F ν := by
    ext b
    rw [priorPartition_def, cgf]
  rw [heq, priorMean_def, maxEntPrior_def, integral_tilted_mul_self hβ]
  exact (analyticAt_cgf hβ).differentiableAt.hasDerivAt

/-- The derivative of the prior mean `β ↦ ⟨F | β⟩` equals the prior variance
`Var[F; maxEntPrior ν F β]`. -/
theorem hasDerivAt_priorMean {ν : Measure Q} {F : Q → ℝ} {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet F ν)) :
    HasDerivAt (priorMean ν F) (Var[F; maxEntPrior ν F β]) β := by
  have hfun : priorMean ν F = fun θ ↦ ∫ ω, F ω ∂(ν.tilted fun x ↦ θ * F x) := by
    ext θ
    rw [priorMean_def, maxEntPrior_def]
  rw [hfun, maxEntPrior_def]
  exact InformationTheory.hasDerivAt_integral_tilted_mul_self hβ

/-- Strict monotonicity of the exponential-to-mixed coordinate map `β ↦ ⟨F | β⟩` on any convex
subset `s ⊆ interior (integrableExpSet F ν)` whenever `F` has strictly positive variance under
every `maxEntPrior ν F β` for `β ∈ s`. In particular, the map `β ↦ f = ⟨F | β⟩` is injective. -/
theorem strictMonoOn_priorMean {ν : Measure Q} {F : Q → ℝ} {s : Set ℝ}
    (hs_conv : Convex ℝ s) (hs_sub : s ⊆ interior (integrableExpSet F ν))
    (hvar : ∀ β ∈ s, 0 < Var[F; maxEntPrior ν F β]) :
    StrictMonoOn (priorMean ν F) s := by
  refine strictMonoOn_of_deriv_pos hs_conv ?_ ?_
  · exact fun β hβ ↦ (hasDerivAt_priorMean (hs_sub hβ)).continuousAt.continuousWithinAt
  · intro β hβ
    have hmem : β ∈ s := interior_subset hβ
    rw [(hasDerivAt_priorMean (hs_sub hmem)).deriv]
    exact hvar β hmem

/-- Bijective correspondence between the exponential coordinate `β` and the mixed mean coordinate
`f = ⟨F | β⟩`: on any closed interval `[a, b] ⊆ interior (integrableExpSet F ν)` where `F` has
strictly positive variance under `maxEntPrior ν F β`, every intermediate mean value
`f ∈ (⟨F | a⟩, ⟨F | b⟩)` is attained at a unique `β ∈ (a, b)`. -/
theorem existsUnique_beta_of_priorMean_mem_Ioo {ν : Measure Q} {F : Q → ℝ} {a b : ℝ}
    (hab : a < b) (hsub : Set.Icc a b ⊆ interior (integrableExpSet F ν))
    (hvar : ∀ β ∈ Set.Icc a b, 0 < Var[F; maxEntPrior ν F β])
    {f : ℝ} (hf : f ∈ Set.Ioo (priorMean ν F a) (priorMean ν F b)) :
    ∃! β ∈ Set.Ioo a b, priorMean ν F β = f := by
  have hmono : StrictMonoOn (priorMean ν F) (Set.Icc a b) :=
    strictMonoOn_priorMean (convex_Icc a b) hsub hvar
  have hcont : ContinuousOn (priorMean ν F) (Set.Icc a b) :=
    fun β hβ ↦ (hasDerivAt_priorMean (hsub hβ)).continuousAt.continuousWithinAt
  obtain ⟨β, hβ_icc, hβ_eq⟩ := intermediate_value_Icc hab.le hcont (Set.Ioo_subset_Icc_self hf)
  have hβ_ioo : β ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hβ_icc.1 ?_, lt_of_le_of_ne hβ_icc.2 ?_⟩
    · intro h
      rw [h, hβ_eq] at hf
      exact lt_irrefl f hf.1
    · intro h
      rw [← h, hβ_eq] at hf
      exact lt_irrefl f hf.2
  refine ⟨β, ⟨hβ_ioo, hβ_eq⟩, fun β' ⟨hβ'_ioo, hβ'_eq⟩ ↦ ?_⟩
  exact hmono.injOn (Set.Ioo_subset_Icc_self hβ'_ioo) hβ_icc (hβ'_eq.trans hβ_eq.symm)

end MaxEntBaseFamily

section MaxEntPosteriorAndEvidence

/-- Likelihood-weighted base measure `L(q) dν(q)` used to form the posterior partition function
and posterior exponential family. -/
noncomputable def weightedBaseMeasure (ν : Measure Q) (L : Q → ℝ) : Measure Q :=
  ν.withDensity fun q ↦ ENNReal.ofReal (L q)

/-- Definitional unfolding of `weightedBaseMeasure`. -/
theorem weightedBaseMeasure_def (ν : Measure Q) (L : Q → ℝ) :
    weightedBaseMeasure ν L = ν.withDensity fun q ↦ ENNReal.ofReal (L q) := by rfl

/-- Posterior partition function `Z(n, β) = ∫ exp(β F(q)) L(q) dν(q)` expressed canonically as
`mgf F (weightedBaseMeasure ν L) β`. -/
noncomputable def posteriorPartition (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) : ℝ :=
  mgf F (weightedBaseMeasure ν L) β

/-- Definitional unfolding of `posteriorPartition`. -/
theorem posteriorPartition_def (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) :
    posteriorPartition ν L F β = mgf F (weightedBaseMeasure ν L) β := by rfl

/-- Posterior partition function written explicitly as `∫ exp(β F(q)) L(q) dν(q)`. -/
theorem posteriorPartition_eq_integral {ν : Measure Q} {L F : Q → ℝ}
    (hL_meas : AEMeasurable L ν) (hL_nn : 0 ≤ᵐ[ν] L) (β : ℝ) :
    posteriorPartition ν L F β = ∫ q, Real.exp (β * F q) * L q ∂ν := by
  rw [posteriorPartition_def, mgf, weightedBaseMeasure_def]
  have h_meas : AEMeasurable (fun q ↦ ENNReal.ofReal (L q)) ν := hL_meas.ennreal_ofReal
  have h_lt : ∀ᵐ q ∂ν, ENNReal.ofReal (L q) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ h_meas h_lt]
  refine integral_congr_ae ?_
  filter_upwards [hL_nn] with q hq
  rw [ENNReal.toReal_ofReal hq, smul_eq_mul, mul_comm]

/-- Posterior distribution `p(q | n, β) dq = (exp(β F(q)) L(q) / Z(n, β)) dν(q)` for a fixed
member `β` of the exponential base family. -/
noncomputable def maxEntPosterior (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) : Measure Q :=
  (weightedBaseMeasure ν L).tilted (fun q ↦ β * F q)

/-- Definitional unfolding of `maxEntPosterior`. -/
theorem maxEntPosterior_def (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) :
    maxEntPosterior ν L F β = (weightedBaseMeasure ν L).tilted (fun q ↦ β * F q) := by rfl

/-- Member posterior mean estimator `⟨F | n, β⟩ = ∫ F(q) dp(q | n, β)`. -/
noncomputable def memberPosteriorMean (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) : ℝ :=
  ∫ q, F q ∂(maxEntPosterior ν L F β)

/-- Definitional unfolding of `memberPosteriorMean`. -/
theorem memberPosteriorMean_def (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) :
    memberPosteriorMean ν L F β = ∫ q, F q ∂(maxEntPosterior ν L F β) := by rfl

/-- Marginal likelihood `p(n | β) = ∫ L(q) dp(q | β)` of the data under the `β`-th base prior. -/
noncomputable def marginalLikelihood (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) : ℝ :=
  evidence (maxEntPrior ν F β) L

/-- Definitional unfolding of `marginalLikelihood`. -/
theorem marginalLikelihood_def (ν : Measure Q) (L F : Q → ℝ) (β : ℝ) :
    marginalLikelihood ν L F β = evidence (maxEntPrior ν F β) L := by rfl

/-- The marginal likelihood equals the ratio of posterior and prior partition functions:
`p(n | β) = Z(n, β) / Z₀(β)`. -/
theorem marginalLikelihood_eq_div_partition {ν : Measure Q} {L F : Q → ℝ}
    (hL_meas : AEMeasurable L ν) (hL_nn : 0 ≤ᵐ[ν] L) (β : ℝ) :
    marginalLikelihood ν L F β = posteriorPartition ν L F β / priorPartition ν F β := by
  rw [marginalLikelihood_def, evidence_def, maxEntPrior_def, integral_tilted,
    posteriorPartition_eq_integral hL_meas hL_nn, priorPartition_eq_integral]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]

/-- Bayes' rule equivalence: updating the maximum-entropy prior `maxEntPrior ν F β` by the
likelihood `L` yields `maxEntPosterior ν L F β`. -/
theorem maxEntPosterior_eq_posteriorMeasure {ν : Measure Q} [NeZero ν] {L F : Q → ℝ}
    (hL_meas : Measurable L) (hL_nn : ∀ q, 0 ≤ L q) (hF_meas : Measurable F) {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν)
    (hZ_pos : 0 < posteriorPartition ν L F β) :
    maxEntPosterior ν L F β = posteriorMeasure (maxEntPrior ν F β) L := by
  have hZ0_pos : 0 < priorPartition ν F β := priorPartition_pos hβ
  have hev_eq : evidence (maxEntPrior ν F β) L =
      posteriorPartition ν L F β / priorPartition ν F β :=
    marginalLikelihood_eq_div_partition hL_meas.aemeasurable
      (Filter.Eventually.of_forall hL_nn) β
  ext s hs
  rw [maxEntPosterior_def, tilted_apply' _ _ hs, weightedBaseMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul ν hL_meas.ennreal_ofReal
      (((hF_meas.const_mul β).exp.div_const _).ennreal_ofReal) hs]
  rw [posteriorMeasure_def, withDensity_apply _ hs, maxEntPrior_def,
    setLIntegral_tilted' _ _ hs]
  refine setLIntegral_congr_fun hs (fun q _ ↦ ?_)
  have hZ_eq : ∫ x, Real.exp (β * F x) ∂(ν.withDensity fun q ↦ ENNReal.ofReal (L q)) =
      posteriorPartition ν L F β := rfl
  have hZ0_eq : ∫ x, Real.exp (β * F x) ∂ν = priorPartition ν F β :=
    (priorPartition_eq_integral ν F β).symm
  change ENNReal.ofReal (L q) *
      ENNReal.ofReal (Real.exp (β * F q) /
        ∫ x, Real.exp (β * F x) ∂(ν.withDensity fun q ↦ ENNReal.ofReal (L q))) =
    ENNReal.ofReal (Real.exp (β * F q) / ∫ x, Real.exp (β * F x) ∂ν) *
      ENNReal.ofReal (L q / evidence (ν.tilted fun q ↦ β * F q) L)
  rw [hZ_eq, hZ0_eq, ← maxEntPrior_def, hev_eq, ← ENNReal.ofReal_mul (hL_nn q),
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ0_pos.le)]
  congr 1
  field_simp [hZ_pos.ne', hZ0_pos.ne']

/-- The member posterior mean equals the posterior mean under `maxEntPrior ν F β`. -/
theorem memberPosteriorMean_eq_posteriorMean {ν : Measure Q} [NeZero ν] {L F : Q → ℝ}
    (hL_meas : Measurable L) (hL_nn : ∀ q, 0 ≤ L q) (hF_meas : Measurable F) {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν)
    (hZ_pos : 0 < posteriorPartition ν L F β) :
    memberPosteriorMean ν L F β = posteriorMean (maxEntPrior ν F β) L F := by
  rw [memberPosteriorMean_def, posteriorMean_def,
    maxEntPosterior_eq_posteriorMeasure hL_meas hL_nn hF_meas hβ hZ_pos]

/-- First cumulant identity for the posterior partition function:
`∂_β log Z(n, β) = ⟨F | n, β⟩`. -/
theorem hasDerivAt_log_posteriorPartition {ν : Measure Q} {L F : Q → ℝ} {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet F (weightedBaseMeasure ν L))) :
    HasDerivAt (fun b ↦ Real.log (posteriorPartition ν L F b))
      (memberPosteriorMean ν L F β) β := by
  have heq : (fun b ↦ Real.log (posteriorPartition ν L F b)) =
      cgf F (weightedBaseMeasure ν L) := by
    ext b
    rw [posteriorPartition_def, cgf]
  rw [heq, memberPosteriorMean_def, maxEntPosterior_def, integral_tilted_mul_self hβ]
  exact (analyticAt_cgf hβ).differentiableAt.hasDerivAt

/-- Derivative form of the member posterior mean:
`⟨F | n, β⟩ = deriv (fun b ↦ log Z(n, b)) β`. -/
theorem memberPosteriorMean_eq_deriv_log_posteriorPartition {ν : Measure Q} {L F : Q → ℝ} {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet F (weightedBaseMeasure ν L))) :
    memberPosteriorMean ν L F β =
      deriv (fun b ↦ Real.log (posteriorPartition ν L F b)) β :=
  (hasDerivAt_log_posteriorPartition hβ).deriv.symm

/-- Second cumulant identity for the posterior variance:
`Var[F; p(· | n, β)] = ∂²_β log Z(n, β)`. -/
theorem variance_maxEntPosterior_eq_iteratedDeriv_two {ν : Measure Q} {L F : Q → ℝ} {β : ℝ}
    (hβ : β ∈ interior (integrableExpSet F (weightedBaseMeasure ν L))) :
    Var[F; maxEntPosterior ν L F β] =
      iteratedDeriv 2 (fun b ↦ Real.log (posteriorPartition ν L F b)) β := by
  have heq : (fun b ↦ Real.log (posteriorPartition ν L F b)) =
      cgf F (weightedBaseMeasure ν L) := by
    ext b
    rw [posteriorPartition_def, cgf]
  rw [heq, maxEntPosterior_def]
  exact variance_tilted_mul hβ

/-- Log marginal likelihood equals the difference of log partition functions:
`log p(n | β) = log Z(n, β) - log Z₀(β)`. -/
theorem log_marginalLikelihood_eq_sub {ν : Measure Q} [NeZero ν] {L F : Q → ℝ}
    (hL_meas : AEMeasurable L ν) (hL_nn : 0 ≤ᵐ[ν] L) {β : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν)
    (hZ_pos : 0 < posteriorPartition ν L F β) :
    Real.log (marginalLikelihood ν L F β) =
      Real.log (posteriorPartition ν L F β) - Real.log (priorPartition ν F β) := by
  rw [marginalLikelihood_eq_div_partition hL_meas hL_nn,
    Real.log_div hZ_pos.ne' (priorPartition_pos hβ).ne']

/-- Log posterior evidence for hyperparameter `β` under a prior density `p_β(β)` differs from
`log p_β(β) + log (Z(n, β) / Z₀(β))` by the `β`-independent normalizing constant `-log p(n)`. -/
theorem log_posteriorEvidence_eq_add_sub {ν : Measure Q} [NeZero ν] {L F : Q → ℝ}
    (hL_meas : AEMeasurable L ν) (hL_nn : 0 ≤ᵐ[ν] L) {β pβ pn : ℝ}
    (hβ : Integrable (fun q ↦ Real.exp (β * F q)) ν)
    (hZ_pos : 0 < posteriorPartition ν L F β)
    (hpβ : 0 < pβ) (hpn : 0 < pn) :
    Real.log (pβ * marginalLikelihood ν L F β / pn) =
      Real.log pβ + Real.log (posteriorPartition ν L F β / priorPartition ν F β) -
        Real.log pn := by
  have hml_pos : 0 < marginalLikelihood ν L F β := by
    rw [marginalLikelihood_eq_div_partition hL_meas hL_nn]
    exact div_pos hZ_pos (priorPartition_pos hβ)
  rw [Real.log_div (mul_pos hpβ hml_pos).ne' hpn.ne', Real.log_mul hpβ.ne' hml_pos.ne',
    marginalLikelihood_eq_div_partition hL_meas hL_nn]

/-- Derivative of the log marginal likelihood equals the difference between posterior and prior
expectations of the property:
`∂_β log p(n | β) = ⟨F | n, β⟩ - ⟨F | β⟩`. -/
theorem hasDerivAt_log_marginalLikelihood {ν : Measure Q} [NeZero ν] {L F : Q → ℝ}
    (hL_meas : AEMeasurable L ν) (hL_nn : 0 ≤ᵐ[ν] L) {β : ℝ}
    (hβ0 : β ∈ interior (integrableExpSet F ν))
    (hβL : β ∈ interior (integrableExpSet F (weightedBaseMeasure ν L)))
    (hνL_ne : weightedBaseMeasure ν L ≠ 0) :
    HasDerivAt (fun b ↦ Real.log (marginalLikelihood ν L F b))
      (memberPosteriorMean ν L F β - priorMean ν F β) β := by
  have hdiff : HasDerivAt
      (fun b ↦ Real.log (posteriorPartition ν L F b) - Real.log (priorPartition ν F b))
      (memberPosteriorMean ν L F β - priorMean ν F β) β :=
    (hasDerivAt_log_posteriorPartition hβL).sub (hasDerivAt_log_priorPartition hβ0)
  have hopen : IsOpen (interior (integrableExpSet F ν) ∩
      interior (integrableExpSet F (weightedBaseMeasure ν L))) :=
    isOpen_interior.inter isOpen_interior
  have hev : (fun b ↦ Real.log (marginalLikelihood ν L F b)) =ᶠ[nhds β]
      fun b ↦ Real.log (posteriorPartition ν L F b) - Real.log (priorPartition ν F b) := by
    filter_upwards [hopen.mem_nhds ⟨hβ0, hβL⟩] with b ⟨hb0, hbL⟩
    have hb0_int : Integrable (fun q ↦ Real.exp (b * F q)) ν := interior_subset hb0
    have hbL_int : Integrable (fun q ↦ Real.exp (b * F q)) (weightedBaseMeasure ν L) :=
      interior_subset hbL
    have hZb : 0 < posteriorPartition ν L F b := mgf_pos' hνL_ne hbL_int
    exact log_marginalLikelihood_eq_sub hL_meas hL_nn hb0_int hZb
  exact hdiff.congr_of_eventuallyEq hev

/-- Optimal hyperparameter energy-equilibrium condition: at any local maximizer `β₀` of the
marginal likelihood `p(n | β)` inside the interior of the exponential domains, the posterior mean
and prior mean of the property coincide (`⟨F | n, β₀⟩ = ⟨F | β₀⟩`). -/
theorem memberPosteriorMean_eq_priorMean_of_isLocalMax {ν : Measure Q} [NeZero ν] {L F : Q → ℝ}
    (hL_meas : AEMeasurable L ν) (hL_nn : 0 ≤ᵐ[ν] L) {β₀ : ℝ}
    (hβ0 : β₀ ∈ interior (integrableExpSet F ν))
    (hβL : β₀ ∈ interior (integrableExpSet F (weightedBaseMeasure ν L)))
    (hνL_ne : weightedBaseMeasure ν L ≠ 0)
    (hmax : IsLocalMax (marginalLikelihood ν L F) β₀) :
    memberPosteriorMean ν L F β₀ = priorMean ν F β₀ := by
  have hlog_max : IsLocalMax (fun b ↦ Real.log (marginalLikelihood ν L F b)) β₀ := by
    have hopen : IsOpen (interior (integrableExpSet F ν) ∩
        interior (integrableExpSet F (weightedBaseMeasure ν L))) :=
      isOpen_interior.inter isOpen_interior
    filter_upwards [hmax, hopen.mem_nhds ⟨hβ0, hβL⟩] with b hble ⟨hb0, hbL⟩
    have hpos_b : 0 < marginalLikelihood ν L F b := by
      rw [marginalLikelihood_eq_div_partition hL_meas hL_nn]
      exact div_pos (mgf_pos' hνL_ne (interior_subset hbL))
        (priorPartition_pos (interior_subset hb0))
    exact Real.log_le_log hpos_b hble
  have hderiv0 : deriv (fun b ↦ Real.log (marginalLikelihood ν L F b)) β₀ = 0 :=
    hlog_max.deriv_eq_zero
  rw [(hasDerivAt_log_marginalLikelihood hL_meas hL_nn hβ0 hβL hνL_ne).deriv] at hderiv0
  linarith

end MaxEntPosteriorAndEvidence

end Papers.arxiv_2112_00671
