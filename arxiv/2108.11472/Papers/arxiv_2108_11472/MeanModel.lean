module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Baccelli, Sanket S. Kalamkar,
   "Bandwidth Allocation and Service Differentiation in D2D Wireless Networks", arXiv:2108.11472
   (v1), https://arxiv.org/abs/2108.11472, DOI:
   https://doi.org/10.1109/INFOCOM41043.2020.9155469. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2108_11472.BandwidthAllocation
public import Papers.arxiv_2108_11472.NetworkModel
public import Papers.arxiv_2108_11472.RadialIntegrals

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The Mean Model, Service Differentiation, and Section VI Analytical Properties

This module formalizes Sections V and VI of Baccelli and Kalamkar (`arXiv:2108.11472v1`):

1. **Mean Signal & Mean Interference Balancing (Section V-A)**:
   - Mean signal power `\bar{S} = P \ell(x_0) \sum_{k=1}^K p_k k` (`eq:mean_sig_bwp`) and power
     adjustment `P'` (`eq:eq:_power`) equating mean signal powers across two BA configurations.
   - Campbell's theorem for conditional mean interference power `\mathbb{E}[I_k]`
     (`eq:cond_mean_intf`), unconditional mean interference `\bar{I}` (`eq:mean_intf`), and
     intensity adjustment `\lambda'` (`eq:eq_lambda`) equating mean interference powers.
2. **Service Differentiation (Section V-B, Proposition 1)**:
   - Under Random BA, both `\mathbb{E}[I_k] = k \cdot \mathbb{E}[I_1]` and
     `\mathbb{E}[S_k] = k \cdot \mathbb{E}[S_1]` scale linearly with user type `k`, so the mean
     signal-to-mean interference ratio (`MSMIR`) is invariant in `k` (egalitarian service per
     Hertz) while the mean-model aggregate Shannon throughput scales linearly in `k`.
3. **Section VI Analytical Ordering & Benchmark Witnesses**:
   - Type-1 vs. type-`K` interference-factor ordering `(i/K) ≤ (i/K)^δ` for `δ = 2/α ∈ (0, 1)`,
     explaining why type-1 users achieve higher success probability and Shannon throughput per
     Joule than type-`K` users, and non-vacuity instantiation on the Section VI benchmark
     parameters (`K = 3, λ = 0.2, α = 4, c₀ = 1, R = 1, P = 2`).
-/

namespace Papers.arxiv_2108_11472

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal BigOperators

private theorem integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hint : ∀ x ∈ s, Integrable f (μ x)) :
    Integrable f (∑ x ∈ s, μ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MeasureTheory.Integrable.add_measure
      (hint a (Finset.mem_insert_self _ _))
      (ih fun x hx ↦ hint x (Finset.mem_insert_of_mem hx))

private theorem integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hint : ∀ x ∈ s, Integrable f (μ x)) :
    (∫ a, f a ∂∑ x ∈ s, μ x) = ∑ x ∈ s, ∫ a, f a ∂μ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      MeasureTheory.integral_add_measure
        (hint a (Finset.mem_insert_self _ _))
        (integrable_finset_sum_measure s μ f fun x hx ↦ hint x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hint x (Finset.mem_insert_of_mem hx)]

public section

noncomputable section

/-! ### Mean Signal Power and Power Equalization (Section V-A, `eq:mean_sig_bwp`, `eq:eq:_power`) -/

/-- Conditional mean signal power `\mathbb{E}[S_k] = k P \ell(x_0)` for a type-`k` user
(since `\mathbb{E}[h_{x_0}] = 1` for `h_{x_0} ~ Exp(1)`). -/
def condMeanSignalPower (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ) : ℝ :=
  (k : ℝ) * net.P * ℓ x₀

theorem condMeanSignalPower_def (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ) :
    condMeanSignalPower net ℓ x₀ k = (k : ℝ) * net.P * ℓ x₀ := by
  unfold condMeanSignalPower
  rfl

theorem condMeanSignalPower_eq_mul_one (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ) :
    condMeanSignalPower net ℓ x₀ k = (k : ℝ) * condMeanSignalPower net ℓ x₀ 1 := by
  rw [condMeanSignalPower_def, condMeanSignalPower_def]
  simp [mul_assoc]

/-- Unconditional mean signal power `\bar{S} = P \ell(x_0) \sum_{k=1}^K p_k k`
(Section V-A, `eq:mean_sig_bwp`). -/
def meanSignalPower (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) : ℝ :=
  net.P * ℓ x₀ * ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * (k : ℝ)

theorem meanSignalPower_def (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) :
    meanSignalPower net ℓ x₀ =
      net.P * ℓ x₀ * ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * (k : ℝ) := by
  unfold meanSignalPower
  rfl

theorem meanSignalPower_eq_sum_condMeanSignalPower (net : D2DNetworkParams)
    (ℓ : ℂ → ℝ) (x₀ : ℂ) :
    meanSignalPower net ℓ x₀ =
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * condMeanSignalPower net ℓ x₀ k := by
  rw [meanSignalPower_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condMeanSignalPower_def]
  ring

/-- Adjusted per-chunk transmit power `P'` equating mean signal powers between `(P, p)` and
`(P', p')` (Section V-A, `eq:eq:_power`). -/
def powerForEqualMeanSignal (net : D2DNetworkParams) (p' : TypePMF net.K) : ℝ :=
  net.P * (∑ k ∈ Finset.Icc 1 net.K, (k : ℝ) * net.typeProb.prob k) /
    (∑ k ∈ Finset.Icc 1 net.K, (k : ℝ) * p'.prob k)

theorem powerForEqualMeanSignal_def (net : D2DNetworkParams) (p' : TypePMF net.K) :
    powerForEqualMeanSignal net p' =
      net.P * (∑ k ∈ Finset.Icc 1 net.K, (k : ℝ) * net.typeProb.prob k) /
        (∑ k ∈ Finset.Icc 1 net.K, (k : ℝ) * p'.prob k) := by
  unfold powerForEqualMeanSignal
  rfl

/-- Substituting `P'` from `eq:eq:_power` equates the mean signal powers `\bar{S}' = \bar{S}`
(Section V-A, line 451). -/
theorem meanSignalPower_eq_of_powerForEqualMeanSignal (net : D2DNetworkParams)
    (p' : TypePMF net.K) (ℓ : ℂ → ℝ) (x₀ : ℂ)
    (hden : ∑ k ∈ Finset.Icc 1 net.K, (k : ℝ) * p'.prob k ≠ 0) :
    powerForEqualMeanSignal net p' * ℓ x₀ *
      (∑ k ∈ Finset.Icc 1 net.K, p'.prob k * (k : ℝ)) =
      meanSignalPower net ℓ x₀ := by
  rw [powerForEqualMeanSignal_def, meanSignalPower_def]
  have hcomm1 : (∑ k ∈ Finset.Icc 1 net.K, (k : ℝ) * p'.prob k) =
      ∑ k ∈ Finset.Icc 1 net.K, p'.prob k * (k : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm2 : (∑ k ∈ Finset.Icc 1 net.K, (k : ℝ) * net.typeProb.prob k) =
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * (k : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm1] at hden ⊢
  rw [hcomm2]
  calc
    net.P * (∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * (k : ℝ)) /
        (∑ k ∈ Finset.Icc 1 net.K, p'.prob k * (k : ℝ)) * ℓ x₀ *
        (∑ k ∈ Finset.Icc 1 net.K, p'.prob k * (k : ℝ))
      = net.P * (∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * (k : ℝ)) * ℓ x₀ := by
        rw [mul_right_comm, div_mul_cancel₀ _ hden]
    _ = net.P * ℓ x₀ * ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * (k : ℝ) := by ring

/-! ### Mean Interference Power via Campbell's Theorem (Section V-A, `eq:cond_mean_intf`,
`eq:mean_intf`, `eq:eq_lambda`) -/

/-- Closed-form conditional mean interference power `\mathbb{E}[I_k]` for bounded path loss
`\ell(x) = (c_0 + \|x\|^\alpha)^{-1}` with `c_0 > 0` and `\delta = 2/\alpha`
(Section V-A, `eq:cond_mean_intf`). -/
def condMeanInterferenceClosedForm (net : D2DNetworkParams) (c₀ : ℝ) (k : ℕ) : ℝ :=
  net.lam * Real.pi * net.delta * c₀ ^ (net.delta - 1) *
    Real.Gamma net.delta * Real.Gamma (1 - net.delta) * net.P *
    ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
      ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * net.scheme.overlapProb k i t

theorem condMeanInterferenceClosedForm_def (net : D2DNetworkParams) (c₀ : ℝ) (k : ℕ) :
    condMeanInterferenceClosedForm net c₀ k =
      net.lam * Real.pi * net.delta * c₀ ^ (net.delta - 1) *
        Real.Gamma net.delta * Real.Gamma (1 - net.delta) * net.P *
        ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            (t : ℝ) * net.scheme.overlapProb k i t := by
  unfold condMeanInterferenceClosedForm
  rfl

/-- Integrability of the identity on `Exp(1)`. -/
private theorem integrable_id_expMeasure_one :
    Integrable (fun h : ℝ ↦ h) (ProbabilityTheory.expMeasure 1) := by
  simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1

/-- Mean of the standard exponential distribution `Exp(1)`: `∫ h, h ∂(expMeasure 1) = 1`. -/
private theorem integral_id_expMeasure_one :
    (∫ h : ℝ, h ∂ProbabilityTheory.expMeasure 1) = 1 := by
  simp [TauCeti.Probability.integral_id_expMeasure zero_lt_one]

/-- Integrability of `p ↦ (p.2 : ℝ)` under `typeOverlapDiscreteMeasure net k`. -/
theorem integrable_snd_typeOverlapDiscreteMeasure (net : D2DNetworkParams) (k : ℕ) :
    Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (typeOverlapDiscreteMeasure net k) := by
  rw [typeOverlapDiscreteMeasure_def]
  refine integrable_finset_sum_measure _ _ _ fun i _ ↦ ?_
  refine integrable_finset_sum_measure _ _ _ fun t _ ↦ ?_
  exact (MeasureTheory.integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top

/-- Expectation of `t` under `typeOverlapDiscreteMeasure net k`:
`∫ p, (p.2 : ℝ) ∂(typeOverlapDiscreteMeasure net k) = ∑ i, p_i ∑ t, t p_{k,i}^{(t)}`. -/
theorem integral_snd_typeOverlapDiscreteMeasure (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) :
    (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂typeOverlapDiscreteMeasure net k) =
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * net.scheme.overlapProb k i t := by
  rw [typeOverlapDiscreteMeasure_def]
  rw [integral_finset_sum_measure _ _ _ fun i _ ↦
    integrable_finset_sum_measure _ _ _ fun t _ ↦
      (MeasureTheory.integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [integral_finset_sum_measure _ _ _ fun t _ ↦
    (MeasureTheory.integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hw : 0 ≤ net.typeProb.prob i * net.scheme.overlapProb k i t :=
    mul_nonneg (net.typeProb.nonneg i hi.1 hi.2) (net.scheme.nonneg hk1 hkK hi.1 hi.2 t)
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hw,
    MeasureTheory.integral_dirac' _ _ (StronglyMeasurable.of_discrete)]
  ring

/-- Proof of Equation `(13)` (`\label{eq:cond_mean_intf}`, Section V-A): under a marked PPP `M`
with intensity `net.intensityMeasure.prod (interfererMarkMeasure net k)` and bounded path loss
`\ell(x) = (c_0 + \|x\|^\alpha)^{-1}` (`c_0 > 0, \alpha > 2`), Campbell's theorem
(`IsPoissonRandomMeasure.integral_shotNoise`) gives
`\mathbb{E}[I_k] = condMeanInterferenceClosedForm`. -/
theorem expectation_totalInterference_boundedPathLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    (∫ ω, totalInterference M net.P (boundedPathLoss c₀ net.alpha) ω ∂P) =
      condMeanInterferenceClosedForm net c₀ k := by
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  have : IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) :=
    isProbabilityMeasure_typeOverlapDiscreteMeasure net hk1 hkK
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let f : MarkedInterferer → ℝ :=
    fun m ↦ interferenceKernel net.P (boundedPathLoss c₀ net.alpha) m 0
  have hf_meas : Measurable f := by
    have hfun : f = fun m : MarkedInterferer ↦
        (m.2.1.2 : ℝ) * net.P * m.2.2 * (c₀ + ‖m.1‖ ^ net.alpha)⁻¹ := by
      ext m
      dsimp only [f]
      rw [interferenceKernel_def, boundedPathLoss_def]
    rw [hfun]
    fun_prop
  have hf_prod : f = fun m : MarkedInterferer ↦
      boundedPathLoss c₀ net.alpha m.1 * (net.P * ((m.2.1.2 : ℝ) * m.2.2)) := by
    ext m
    dsimp only [f]
    rw [interferenceKernel_def]
    ring
  have hint_space : Integrable (boundedPathLoss c₀ net.alpha) net.intensityMeasure := by
    rw [net.intensityMeasure_def]
    have hcongr : boundedPathLoss c₀ net.alpha = fun x : ℂ ↦ (c₀ + ‖x‖ ^ net.alpha)⁻¹ := by
      ext x
      rw [boundedPathLoss_def]
    rw [hcongr]
    exact (integrable_complex_inv_const_add_rpow net.halpha hc₀).smul_measure ENNReal.ofReal_ne_top
  have hint_mark : Integrable (fun z : InterfererMark ↦ net.P * ((z.1.2 : ℝ) * z.2))
      (interfererMarkMeasure net k) := by
    rw [interfererMarkMeasure_def]
    exact ((integrable_snd_typeOverlapDiscreteMeasure net k).mul_prod
      integrable_id_expMeasure_one).const_mul net.P
  have hint_f : Integrable f (net.intensityMeasure.prod (interfererMarkMeasure net k)) := by
    rw [hf_prod]
    exact hint_space.mul_prod hint_mark
  have hcampbell :
      (∫ ω, totalInterference M net.P (boundedPathLoss c₀ net.alpha) ω ∂P) =
        ∫ m, f m ∂(net.intensityMeasure.prod (interfererMarkMeasure net k)) := by
    simpa [totalInterference_def, f] using hM.integral_shotNoise hf_meas hint_f
  rw [hcampbell, hf_prod, MeasureTheory.integral_prod _ (by rwa [← hf_prod])]
  simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  have hspace_val :
      (∫ x, boundedPathLoss c₀ net.alpha x ∂net.intensityMeasure) =
        net.lam * Real.pi * net.delta * c₀ ^ (net.delta - 1) *
          Real.Gamma net.delta * Real.Gamma (1 - net.delta) := by
    rw [net.intensityMeasure_def, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal net.hlam.le]
    have hcongr : boundedPathLoss c₀ net.alpha = fun x : ℂ ↦ (c₀ + ‖x‖ ^ net.alpha)⁻¹ := by
      ext x
      rw [boundedPathLoss_def]
    rw [hcongr, integral_complex_inv_const_add_rpow hc₀ net.halpha, net.delta_def]
    ring
  have hmark_val :
      (∫ z : InterfererMark, (z.1.2 : ℝ) * z.2 ∂interfererMarkMeasure net k) =
        ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * net.scheme.overlapProb k i t := by
    rw [interfererMarkMeasure_def,
      MeasureTheory.integral_prod _
        ((integrable_snd_typeOverlapDiscreteMeasure net k).mul_prod integrable_id_expMeasure_one)]
    have hinner : ∀ a : ℕ × ℕ,
        (∫ b : ℝ, (a.2 : ℝ) * b ∂ProbabilityTheory.expMeasure 1) = (a.2 : ℝ) := by
      intro a
      rw [MeasureTheory.integral_const_mul, integral_id_expMeasure_one, mul_one]
    simp_rw [hinner]
    exact integral_snd_typeOverlapDiscreteMeasure net hk1 hkK
  rw [hspace_val, hmark_val, condMeanInterferenceClosedForm_def]
  ring

/-- Unconditional mean interference power `\bar{I} = \sum_{k=1}^K p_k \mathbb{E}[I_k]`
(Section V-A, `eq:mean_intf`). -/
def meanInterferenceClosedForm (net : D2DNetworkParams) (c₀ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * condMeanInterferenceClosedForm net c₀ k

theorem meanInterferenceClosedForm_def (net : D2DNetworkParams) (c₀ : ℝ) :
    meanInterferenceClosedForm net c₀ =
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * condMeanInterferenceClosedForm net c₀ k := by
  unfold meanInterferenceClosedForm
  rfl

/-- Adjusted intensity `\lambda'` equating mean interference powers between `(λ, P, p)` and
`(λ', P', p')` (Section V-A, `eq:eq_lambda`). -/
def intensityForEqualMeanInterference (net : D2DNetworkParams) (P' : ℝ) (p' : TypePMF net.K) : ℝ :=
  (net.lam * net.P *
    ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k *
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * net.scheme.overlapProb k i t) /
  (P' *
    ∑ k ∈ Finset.Icc 1 net.K, p'.prob k *
      ∑ i ∈ Finset.Icc 1 net.K, p'.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * net.scheme.overlapProb k i t)

theorem intensityForEqualMeanInterference_def (net : D2DNetworkParams)
    (P' : ℝ) (p' : TypePMF net.K) :
    intensityForEqualMeanInterference net P' p' =
      (net.lam * net.P *
        ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k *
          ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
            ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
              (t : ℝ) * net.scheme.overlapProb k i t) /
      (P' *
        ∑ k ∈ Finset.Icc 1 net.K, p'.prob k *
          ∑ i ∈ Finset.Icc 1 net.K, p'.prob i *
            ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
              (t : ℝ) * net.scheme.overlapProb k i t) := by
  unfold intensityForEqualMeanInterference
  rfl

/-- Substituting `\lambda'` from `eq:eq_lambda` equates the mean interference powers
`\bar{I}' = \bar{I}` (Section V-A, line 532). -/
theorem meanInterferenceClosedForm_eq_of_intensityForEqualMeanInterference
    (net : D2DNetworkParams) (c₀ P' : ℝ) (hP' : 0 < P') (p' : TypePMF net.K)
    (hlam' : 0 < intensityForEqualMeanInterference net P' p')
    (hden : P' *
      ∑ k ∈ Finset.Icc 1 net.K, p'.prob k *
        ∑ i ∈ Finset.Icc 1 net.K, p'.prob i *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * net.scheme.overlapProb k i t ≠ 0) :
    meanInterferenceClosedForm
      { net with
        lam := intensityForEqualMeanInterference net P' p'
        hlam := hlam'
        P := P'
        hP := hP'
        typeProb := p' } c₀ = meanInterferenceClosedForm net c₀ := by
  let net' : D2DNetworkParams :=
    { net with
      lam := intensityForEqualMeanInterference net P' p'
      hlam := hlam'
      P := P'
      hP := hP'
      typeProb := p' }
  have hfactor : ∀ (m : D2DNetworkParams),
      meanInterferenceClosedForm m c₀ =
        (Real.pi * m.delta * c₀ ^ (m.delta - 1) *
          Real.Gamma m.delta * Real.Gamma (1 - m.delta)) *
        (m.lam * m.P *
          ∑ k ∈ Finset.Icc (1 : ℕ) m.K, m.typeProb.prob k *
            ∑ i ∈ Finset.Icc (1 : ℕ) m.K, m.typeProb.prob i *
              ∑ t ∈ Finset.Icc (i + k - m.K) (min k i),
                (t : ℝ) * m.scheme.overlapProb k i t) := by
    intro m
    rw [meanInterferenceClosedForm_def]
    simp_rw [condMeanInterferenceClosedForm_def]
    calc
      ∑ k ∈ Finset.Icc (1 : ℕ) m.K, m.typeProb.prob k *
          (m.lam * Real.pi * m.delta * c₀ ^ (m.delta - 1) *
            Real.Gamma m.delta * Real.Gamma (1 - m.delta) * m.P *
            ∑ i ∈ Finset.Icc (1 : ℕ) m.K, m.typeProb.prob i *
              ∑ t ∈ Finset.Icc (i + k - m.K) (min k i),
                (t : ℝ) * m.scheme.overlapProb k i t)
        = ∑ k ∈ Finset.Icc (1 : ℕ) m.K,
            (Real.pi * m.delta * c₀ ^ (m.delta - 1) *
              Real.Gamma m.delta * Real.Gamma (1 - m.delta)) *
            (m.lam * m.P * (m.typeProb.prob k *
              ∑ i ∈ Finset.Icc (1 : ℕ) m.K, m.typeProb.prob i *
                ∑ t ∈ Finset.Icc (i + k - m.K) (min k i),
                  (t : ℝ) * m.scheme.overlapProb k i t)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (Real.pi * m.delta * c₀ ^ (m.delta - 1) *
            Real.Gamma m.delta * Real.Gamma (1 - m.delta)) *
          (m.lam * m.P *
            ∑ k ∈ Finset.Icc (1 : ℕ) m.K, m.typeProb.prob k *
              ∑ i ∈ Finset.Icc (1 : ℕ) m.K, m.typeProb.prob i *
                ∑ t ∈ Finset.Icc (i + k - m.K) (min k i),
                  (t : ℝ) * m.scheme.overlapProb k i t) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hdelta : net'.delta = net.delta := by
    rw [D2DNetworkParams.delta_def, D2DNetworkParams.delta_def]
  have hcancel :
      net'.lam * net'.P *
        ∑ k ∈ Finset.Icc 1 net'.K, net'.typeProb.prob k *
          ∑ i ∈ Finset.Icc 1 net'.K, net'.typeProb.prob i *
            ∑ t ∈ Finset.Icc (i + k - net'.K) (min k i),
              (t : ℝ) * net'.scheme.overlapProb k i t =
      net.lam * net.P *
        ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k *
          ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
            ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
              (t : ℝ) * net.scheme.overlapProb k i t := by
    change intensityForEqualMeanInterference net P' p' * P' *
        ∑ k ∈ Finset.Icc 1 net.K, p'.prob k *
          ∑ i ∈ Finset.Icc 1 net.K, p'.prob i *
            ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
              (t : ℝ) * net.scheme.overlapProb k i t = _
    rw [intensityForEqualMeanInterference_def, mul_assoc, div_mul_cancel₀ _ hden]
  calc
    meanInterferenceClosedForm net' c₀
      = (Real.pi * net'.delta * c₀ ^ (net'.delta - 1) *
          Real.Gamma net'.delta * Real.Gamma (1 - net'.delta)) *
        (net'.lam * net'.P *
          ∑ k ∈ Finset.Icc 1 net'.K, net'.typeProb.prob k *
            ∑ i ∈ Finset.Icc 1 net'.K, net'.typeProb.prob i *
              ∑ t ∈ Finset.Icc (i + k - net'.K) (min k i),
                (t : ℝ) * net'.scheme.overlapProb k i t) := hfactor net'
    _ = (Real.pi * net.delta * c₀ ^ (net.delta - 1) *
          Real.Gamma net.delta * Real.Gamma (1 - net.delta)) *
        (net.lam * net.P *
          ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k *
            ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
              ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
                (t : ℝ) * net.scheme.overlapProb k i t) := by
          rw [hdelta, hcancel]
    _ = meanInterferenceClosedForm net c₀ := (hfactor net).symm

/-! ### Service Differentiation in the Mean Model (Section V-B, Proposition 1) -/

/-- Under Random BA, the conditional mean interference power scales linearly with user type `k`:
`\mathbb{E}[I_k] = k \cdot \mathbb{E}[I_1]` (Section V-B, line 539). -/
theorem condMeanInterference_randomBA_eq_mul_one (net : D2DNetworkParams)
    (hscheme : net.scheme = randomBAScheme net.K) (c₀ : ℝ)
    {k : ℕ} (hkK : k ≤ net.K) :
    condMeanInterferenceClosedForm net c₀ k =
      (k : ℝ) * condMeanInterferenceClosedForm net c₀ 1 := by
  rw [condMeanInterferenceClosedForm_def, condMeanInterferenceClosedForm_def, hscheme]
  simp only [randomBAScheme_overlapProb]
  have hsum_k :
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * randomOverlapProb net.K k i t =
      ((k : ℝ) / (net.K : ℝ)) *
        ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i * (i : ℝ) := by
    calc
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), (t : ℝ) * randomOverlapProb net.K k i t
        = ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
            ((i : ℝ) * (k : ℝ) / (net.K : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [sum_mul_randomOverlapProb_eq hkK hi.2]
      _ = ((k : ℝ) / (net.K : ℝ)) *
            ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i * (i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_1 :
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + 1 - net.K) (min 1 i), (t : ℝ) * randomOverlapProb net.K 1 i t =
      ((1 : ℝ) / (net.K : ℝ)) *
        ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i * (i : ℝ) := by
    calc
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
          ∑ t ∈ Finset.Icc (i + 1 - net.K) (min 1 i), (t : ℝ) * randomOverlapProb net.K 1 i t
        = ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
            ((i : ℝ) * (1 : ℝ) / (net.K : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [sum_mul_randomOverlapProb_eq net.hK hi.2]
          push_cast
          ring
      _ = ((1 : ℝ) / (net.K : ℝ)) *
            ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i * (i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_k, hsum_1]
  ring

/-- Mean signal-to-mean interference ratio (`MSMIR`) for a type-`k` user in the mean model
(Section V-B, line 539). -/
def meanSignalToMeanInterference (net : D2DNetworkParams) (c₀ : ℝ) (k : ℕ) : ℝ :=
  condMeanSignalPower net (boundedPathLoss c₀ net.alpha) net.typicalTx k /
    condMeanInterferenceClosedForm net c₀ k

theorem meanSignalToMeanInterference_def (net : D2DNetworkParams) (c₀ : ℝ) (k : ℕ) :
    meanSignalToMeanInterference net c₀ k =
      condMeanSignalPower net (boundedPathLoss c₀ net.alpha) net.typicalTx k /
        condMeanInterferenceClosedForm net c₀ k := by
  unfold meanSignalToMeanInterference
  rfl

/-- Mean-model aggregate Shannon throughput `(k / K) * log₂(1 + MSMIR_k)` (Section V-B). -/
def meanModelShannonThroughput (net : D2DNetworkParams) (c₀ : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / (net.K : ℝ)) * Real.logb 2 (1 + meanSignalToMeanInterference net c₀ k)

theorem meanModelShannonThroughput_def (net : D2DNetworkParams) (c₀ : ℝ) (k : ℕ) :
    meanModelShannonThroughput net c₀ k =
      ((k : ℝ) / (net.K : ℝ)) * Real.logb 2 (1 + meanSignalToMeanInterference net c₀ k) := by
  unfold meanModelShannonThroughput
  rfl

/-- **Proposition 1** (Section V-B, line 536): under Random BA, every user type `k ∈ {1, ..., K}`
has the exact same mean signal-to-mean interference ratio (`MSMIR_k = MSMIR_1`), giving
egalitarian mean-model Shannon throughput per Hertz and linear service differentiation
`meanModelShannonThroughput net c₀ k = k * meanModelShannonThroughput net c₀ 1` in aggregate
Shannon throughput. -/
theorem proposition1_randomBA_service_differentiation (net : D2DNetworkParams)
    (hscheme : net.scheme = randomBAScheme net.K) (c₀ : ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) :
    meanSignalToMeanInterference net c₀ k = meanSignalToMeanInterference net c₀ 1 ∧
      meanModelShannonThroughput net c₀ k = (k : ℝ) * meanModelShannonThroughput net c₀ 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmsmir : meanSignalToMeanInterference net c₀ k = meanSignalToMeanInterference net c₀ 1 := by
    rw [meanSignalToMeanInterference_def, meanSignalToMeanInterference_def,
      condMeanSignalPower_eq_mul_one, condMeanInterference_randomBA_eq_mul_one net hscheme c₀ hkK,
      mul_div_mul_left _ _ hk_ne]
  refine ⟨hmsmir, ?_⟩
  rw [meanModelShannonThroughput_def, meanModelShannonThroughput_def, hmsmir]
  ring

/-! ### Section VI Analytical Ordering & Benchmark Non-Vacuity Witnesses -/

/-- Section VI-A interference-factor inequality: for `1 ≤ i ≤ K` and `δ = 2 / α ∈ (0, 1)`,
type-`1` users experience strictly smaller (or equal for `i = K`) interference factor
`i / K ≤ (i / K) ^ δ` than type-`K` users. -/
theorem randomBA_type1_le_typeK_interference_factor {K i : ℕ} (hK : 0 < K)
    (hi1 : 1 ≤ i) (hiK : i ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (i : ℝ) / (K : ℝ) ≤ ((i : ℝ) / (K : ℝ)) ^ δ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 ≤ (i : ℝ) / (K : ℝ) := div_nonneg hi_pos.le hK_pos.le
  have hq1 : (i : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hiK)
  simpa using Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 hδ0.le hδ1.le

/-- Section VI baseline network parameters (`K = 3, λ = 0.2, α = 4, R = 1, P = 2, p_k = 1/3`,
line 546), witnessing joint satisfiability of all network assumptions on a genuine domain object. -/
def sectionVIBenchmarkParams : D2DNetworkParams where
  K := 3
  hK := by norm_num
  lam := 1 / 5
  hlam := by norm_num
  R := 1
  hR := by norm_num
  alpha := 4
  halpha := by norm_num
  P := 2
  hP := by norm_num
  typeProb :=
    { prob := fun k ↦ if 1 ≤ k ∧ k ≤ 3 then 1 / 3 else 0
      nonneg := fun k hk1 hk3 ↦ by simp [hk1, hk3]
      sum_eq_one := by
        have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
        rw [hIcc]
        norm_num }
  scheme := randomBAScheme 3

end

end

end Papers.arxiv_2108_11472
