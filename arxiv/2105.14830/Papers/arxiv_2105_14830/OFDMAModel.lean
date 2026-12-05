module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, H. Vincent Poor, "Advantages
   of NOMA for Multi-User BackCom Networks", arXiv:2105.14830 (v1),
   https://arxiv.org/abs/2105.14830. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianLogDet
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.Independence.Integration

/-!
# OFDMA-Based Ambient BackCom Networks (Sections 4 and 5)

This module formalizes Section 4 (*Extension to OFDMA-Based Legacy Systems*) and the Section 5
performance metric and monotonicity analysis of Zhiguo Ding and H. Vincent Poor,
*"Advantages of NOMA for Multi-User BackCom Networks"* (`arXiv:2105.14830v1`).

## Main declarations

- **System carrier (`OFDMASystemModel`)**:
  `OFDMABackComSystem` (`@[ext] structure` carrying `K` subcarriers, `M` BackCom devices,
  transmit power `P₀ > 0`, noise variance `σ² > 0`, residual self-interference factor
  `α ∈ [0, 1]`, and complex subcarrier channel gains `G_k`, `H_{m,k}`, `G_{m,k}`, `F_{m,k}`,
  `h_{\mathrm{SI}}^k`).
- **Downlink signal & interference (`OFDMADownlink`)**:
  `ofdmaDownlinkInterference` (`I_{o,k}`), `ofdmaDownlinkRxSignal` (`y_k^{\mathrm{D}}`),
  `integral_normSq_ofdmaDownlinkInterference` (`𝔼[‖I_{o,k}‖²] = P₀ ∑_m η_m ‖G_{m,k}‖² ‖H_{m,k}‖²`),
  `ofdmaDownlinkSINR`, `ofdmaDownlinkRate` (`R_k^{\mathrm{D}}`), and
  `ofdmaDownlinkRate_ge_iff_interference_le`.
- **Uplink pre-whitening & stacked model (`OFDMAUplinkWhitening`)**:
  `ofdmaUplinkBSObservation` (`y_k^{\mathrm{BS}}`), `ofdmaSubcarrierNoiseVar` (`w_k > 0`),
  `ofdmaWhiteningScale` (`w_k^{-1/2}`), `ofdmaWhitenedNoise` (`n̆_k^{\mathrm{BS}}`),
  `ofdmaWhitenedSubcarrierVec` (`h̆_k`), `ofdmaWhitenedSubcarrierObs` (`y̆_k^{\mathrm{BS}}`),
  `ofdmaWhitenedChannelMatrix` (`H̆`), `ofdmaStackedWhitenedBS` (`y̆^{\mathrm{BS}}`),
  `ofdmaStackedWhitenedBS_eq` (`y̆^{\mathrm{BS}} = √P₀ D_x H̆^H η^{1/2} s + n̆^{\mathrm{BS}}`), and
  `ofdmaWhitenedNoise_covariance_eq_one`
  (`W_{\mathrm{OFDMA}} C_{\mathrm{SI+N}} W_{\mathrm{OFDMA}}^H = I_K`).
- **Uplink MAC capacity & SIC (`OFDMAMACCapacity`)**:
  `ofdmaEffectiveChannelMatrix` (`H̄ = √P₀ D_x H̆^H`), `ofdmaEffectiveChannelCol` (`h̄_m`),
  `ofdmaMACInterferenceNoiseCov`, `ofdmaMACSICDetector`, `ofdmaMACSICDetectorSINR`,
  `ofdmaMACDeviceRate` (`R_m^{\mathrm{MAC}}`),
  `ofdmaMACDeviceRate_eq_logb_one_add_detector_sinr`, `ofdmaMACDeviceRate_last`,
  `ofdmaMACDeviceRatePerm`, `ofdmaMACSumCapacity` (`R_{\mathrm{sum}}^{\mathrm{MAC}}`),
  `sum_ofdmaMACDeviceRate_eq_ofdmaMACSumCapacity`,
  `sum_ofdmaMACDeviceRatePerm_eq_ofdmaMACSumCapacity`,
  `ofdmaMACSumCapacity_eq_logb_det_re_one_add_mul`, and `ofdmaNormalizedSumRate`
  (`R_{\mathrm{sum}}^{\mathrm{MAC}} / K`).
- **Throughput maximization, monotonicity & OMA dominance (`OFDMAOptimization`)**:
  `ofdmaFeasibleSet`, `convex_ofdmaFeasibleSet`, `isCompact_ofdmaFeasibleSet`,
  `concaveOn_ofdmaMACSumCapacity`, `exists_isMaxOn_ofdmaMACSumCapacity`,
  `ofdmaMACSumCapacity_mono_reflection`, `ofdmaNormalizedSumRate_mono_reflection`,
  `OFDMABackComSystem.withSIFactor`, `ofdmaMACSumCapacity_anti_siFactor`,
  `ofdmaNormalizedSumRate_anti_siFactor`, `ofdmaOMASumRate`, and
  `ofdmaOMASumRate_le_ofdmaMACSumCapacity`.

## Source correspondence

- `draft_single.tex` (`arXiv:2105.14830v1`, Sections 4 and 5):
  - Section 4 unnumbered downlink display (`y_k^{\mathrm{D}}`): `ofdmaDownlinkRxSignal`,
    `ofdmaDownlinkRxSignal_eq`.
  - Inline interference power identity: `ofdmaDownlinkInterference`,
    `integral_normSq_ofdmaDownlinkInterference` (normalizing the stray superscript in `G_{m,k}^k`
    in the inline display to `G_{m,k}` as in the `y_k^{\mathrm{D}}` display).
  - Eq. (16) (`R_k^{\mathrm{D}}`) & QoS threshold: `ofdmaDownlinkSINR`, `ofdmaDownlinkRate`,
    `ofdmaDownlinkRate_ge_iff_interference_le`.
  - Eq. (17) (``, `y_k^{\mathrm{BS}}`): `ofdmaUplinkBSObservation`.
  - Eq. (18) (``, `y̆_k^{\mathrm{BS}}`): `ofdmaSubcarrierNoiseVar`,
    `ofdmaWhiteningScale`, `ofdmaWhitenedSubcarrierVec`, `ofdmaWhitenedSubcarrierObs`,
    `ofdmaWhitenedSubcarrierObs_eq`.
  - Eq. (19) (``, `y̆^{\mathrm{BS}}`): `ofdmaWhitenedChannelMatrix`,
    `ofdmaStackedWhitenedBS`, `ofdmaStackedWhitenedBS_eq`,
    `ofdmaWhitenedNoise_covariance_eq_one`.
  - Section 4 MMSE-SIC detector & unnumbered display for `R_m^{\mathrm{MAC}}` (`1 ≤ m ≤ M - 1` and
    `m = M`): `ofdmaEffectiveChannelMatrix`, `ofdmaEffectiveChannelCol`,
    `ofdmaMACInterferenceNoiseCov`, `ofdmaMACSICDetector`, `ofdmaMACSICDetectorSINR`,
    `ofdmaMACDeviceRate`, `ofdmaMACDeviceRate_eq_logb_one_add_detector_sinr`,
    `ofdmaMACDeviceRate_last`, `ofdmaMACDeviceRatePerm` (normalizing the `m` subscript typo in the
    `m = M` display of `R_M^{\mathrm{MAC}}` to `M`).
  - Eq. (20) (`R_{\mathrm{sum}}^{\mathrm{MAC}}`): `ofdmaMACSumCapacity`,
    `sum_ofdmaMACDeviceRate_eq_ofdmaMACSumCapacity`,
    `sum_ofdmaMACDeviceRatePerm_eq_ofdmaMACSumCapacity`,
    `ofdmaMACSumCapacity_eq_logb_det_re_one_add_mul`.
  - Problem (P4) (``): `ofdmaFeasibleSet`, `convex_ofdmaFeasibleSet`,
    `isCompact_ofdmaFeasibleSet`, `concaveOn_ofdmaMACSumCapacity`,
    `exists_isMaxOn_ofdmaMACSumCapacity`.
  - Section 5 normalized sum-rate, monotonicity properties & NOMA vs. OMA comparison:
    `ofdmaNormalizedSumRate`, `ofdmaMACSumCapacity_mono_reflection`,
    `ofdmaNormalizedSumRate_mono_reflection`, `OFDMABackComSystem.withSIFactor`,
    `ofdmaMACSumCapacity_anti_siFactor`, `ofdmaNormalizedSumRate_anti_siFactor`,
    `ofdmaOMASumRate`, `ofdmaOMASumRate_le_ofdmaMACSumCapacity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2105_14830

open scoped ComplexOrder Matrix

/-! ### OFDMA Ambient BackCom System Model -/

section OFDMASystemModel

/-- An OFDMA-based ambient backscatter communication (BackCom) network with `K` orthogonal
subcarriers (serving `K` legacy downlink users) and `M` simultaneous uplink BackCom devices,
operating with full-duplex self-interference at the base station. -/
@[ext]
structure OFDMABackComSystem where
  /-- Number of orthogonal OFDMA subcarriers (and legacy downlink users). -/
  K : ℕ
  /-- Number of uplink BackCom devices. -/
  M : ℕ
  /-- Base station transmit power `P₀`. -/
  power : ℝ
  /-- Receiver additive white Gaussian noise variance `σ²`. -/
  noiseVar : ℝ
  /-- Residual full-duplex self-interference factor `α ∈ [0, 1]`. -/
  siFactor : ℝ
  /-- Downlink channel gains `G_k` from the base station to user `k` at subcarrier `k`. -/
  dlSubcarrierGain : Fin K → ℂ
  /-- Forward channel gains `H_{m,k}` from the base station to device `m` at subcarrier `k`. -/
  fwdChannel : Fin M → Fin K → ℂ
  /-- Channel gains `G_{m,k}` between downlink user `k` and device `m` at subcarrier `k`. -/
  bdUserGain : Fin M → Fin K → ℂ
  /-- Backward channel gains `F_{m,k}` from device `m` to the base station at subcarrier `k`. -/
  bwdChannel : Fin M → Fin K → ℂ
  /-- Self-interference channel gains `h_{\mathrm{SI}}^k` at subcarrier `k`. -/
  siChannel : Fin K → ℂ
  /-- Positivity of base station transmit power `0 < P₀`. -/
  power_pos : 0 < power
  /-- Positivity of receiver noise variance `0 < σ²`. -/
  noiseVar_pos : 0 < noiseVar
  /-- Nonnegativity of residual self-interference factor `0 ≤ α`. -/
  siFactor_nonneg : 0 ≤ siFactor
  /-- Upper bound on residual self-interference factor `α ≤ 1`. -/
  siFactor_le_one : siFactor ≤ 1

end OFDMASystemModel

/-! ### Downlink Signal Model, Interference Power Identity, and QoS Threshold -/

section OFDMADownlink

/-- Backscatter-induced co-channel interference `I_{o,k}` experienced by downlink user `k` at
subcarrier `k`. -/
def ofdmaDownlinkInterference (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (k : Fin sys.K) : ℂ :=
  ((Real.sqrt sys.power : ℝ) : ℂ) *
    ∑ m : Fin sys.M, ((Real.sqrt (η m) : ℝ) : ℂ) *
      sys.bdUserGain m k * sys.fwdChannel m k * x k * s m

lemma ofdmaDownlinkInterference_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (k : Fin sys.K) :
    ofdmaDownlinkInterference sys η x s k =
      ((Real.sqrt sys.power : ℝ) : ℂ) *
        ∑ m : Fin sys.M, ((Real.sqrt (η m) : ℝ) : ℂ) *
          sys.bdUserGain m k * sys.fwdChannel m k * x k * s m :=
  rfl

/-- Frequency-domain baseband signal `y_k^{\mathrm{D}}` received by downlink user `k` at
subcarrier `k`. -/
def ofdmaDownlinkRxSignal (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (nD : Fin sys.K → ℂ) (k : Fin sys.K) : ℂ :=
  ((Real.sqrt sys.power : ℝ) : ℂ) * sys.dlSubcarrierGain k * x k +
    ofdmaDownlinkInterference sys η x s k + nD k

lemma ofdmaDownlinkRxSignal_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (nD : Fin sys.K → ℂ) (k : Fin sys.K) :
    ofdmaDownlinkRxSignal sys η x s nD k =
      ((Real.sqrt sys.power : ℝ) : ℂ) * sys.dlSubcarrierGain k * x k +
        ofdmaDownlinkInterference sys η x s k + nD k :=
  rfl

/-- Expanded form of the received downlink signal `y_k^{\mathrm{D}}` at subcarrier `k`. -/
theorem ofdmaDownlinkRxSignal_eq (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (nD : Fin sys.K → ℂ) (k : Fin sys.K) :
    ofdmaDownlinkRxSignal sys η x s nD k =
      ((Real.sqrt sys.power : ℝ) : ℂ) * sys.dlSubcarrierGain k * x k +
        ((Real.sqrt sys.power : ℝ) : ℂ) *
          (∑ m : Fin sys.M, ((Real.sqrt (η m) : ℝ) : ℂ) *
            sys.bdUserGain m k * sys.fwdChannel m k * x k * s m) + nD k :=
  rfl

private lemma complex_normSq_eq_mul_star_re (z : ℂ) :
    ‖z‖ ^ 2 = (z * star z).re := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma complex_normSq_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * star (f j)).re := by
  rw [complex_normSq_eq_mul_star_re, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

private lemma integrable_normSq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {f : Ω → ℂ} (hf : MeasureTheory.MemLp f 2 μ) :
    MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
  simpa [Real.rpow_two] using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **OFDMA downlink interference power identity**: for mutually independent BackCom symbols `s_m`
(zero-mean, unit-variance) and unit-variance downlink symbol `x_k`, the expected interference
power at subcarrier `k` equals `P₀ ∑_m η_m ‖G_{m,k}‖² ‖H_{m,k}‖²`. -/
theorem integral_normSq_ofdmaDownlinkInterference {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m)
    {x : Fin sys.K → Ω → ℂ} {s : Fin sys.M → Ω → ℂ} (k : Fin sys.K)
    (hIndep : ProbabilityTheory.iIndepFun (Sum.elim x s) μ)
    (hx_mem : MeasureTheory.MemLp (x k) 2 μ)
    (hs_mem : ∀ m, MeasureTheory.MemLp (s m) 2 μ)
    (hx_var : ∫ ω, ‖x k ω‖ ^ 2 ∂μ = 1)
    (hs_mean : ∀ m, ∫ ω, s m ω ∂μ = 0)
    (hs_var : ∀ m, ∫ ω, ‖s m ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖ofdmaDownlinkInterference sys η (fun k' ↦ x k' ω) (fun m ↦ s m ω) k‖ ^ 2 ∂μ =
      sys.power * ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2 := by
  have hprob : MeasureTheory.IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  let c : Fin sys.M → ℂ := fun m ↦
    ((Real.sqrt sys.power : ℝ) : ℂ) * ((Real.sqrt (η m) : ℝ) : ℂ) *
      sys.bdUserGain m k * sys.fwdChannel m k
  have hpoint : ∀ ω : Ω,
      ‖ofdmaDownlinkInterference sys η (fun k' ↦ x k' ω) (fun m ↦ s m ω) k‖ ^ 2 =
        ∑ m : Fin sys.M, ∑ m' : Fin sys.M,
          ((c m * star (c m')) * (((‖x k ω‖ ^ 2 : ℝ) : ℂ) * (s m ω * star (s m' ω)))).re := by
    intro ω
    have hsum :
        ofdmaDownlinkInterference sys η (fun k' ↦ x k' ω) (fun m ↦ s m ω) k =
          ∑ m : Fin sys.M, c m * x k ω * s m ω := by
      rw [ofdmaDownlinkInterference_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [c]
      ring
    rw [hsum, complex_normSq_sum_eq]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
    have hx_conj : x k ω * star (x k ω) = ((‖x k ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hprod : (c m * x k ω * s m ω) * star (c m' * x k ω * s m' ω) =
        (c m * star (c m')) * (((‖x k ω‖ ^ 2 : ℝ) : ℂ) * (s m ω * star (s m' ω))) := by
      simp only [star_mul]
      calc c m * x k ω * s m ω * (star (s m' ω) * (star (x k ω) * star (c m')))
          = (c m * star (c m')) * ((x k ω * star (x k ω)) * (s m ω * star (s m' ω))) := by ring
        _ = (c m * star (c m')) * (((‖x k ω‖ ^ 2 : ℝ) : ℂ) * (s m ω * star (s m' ω))) := by
            rw [hx_conj]
    rw [hprod]
  simp_rw [hpoint]
  let X : Fin sys.M → Fin sys.M → Ω → ℂ := fun m m' ω ↦
    ((‖x k ω‖ ^ 2 : ℝ) : ℂ) * (s m ω * star (s m' ω))
  let g : Fin sys.M → Fin sys.M → Ω → ℝ := fun m m' ω ↦
    ((c m * star (c m')) * X m m' ω).re
  have hx_sq_int : MeasureTheory.Integrable (fun ω ↦ ‖x k ω‖ ^ 2) μ :=
    integrable_normSq_of_memLp_two hx_mem
  have hs_sq_int : ∀ m, MeasureTheory.Integrable (fun ω ↦ ‖s m ω‖ ^ 2) μ := fun m ↦
    integrable_normSq_of_memLp_two (hs_mem m)
  have hx_aem : AEMeasurable (x k) μ := hx_mem.aestronglyMeasurable.aemeasurable
  have hs_aem : ∀ m, AEMeasurable (s m) μ := fun m ↦
    (hs_mem m).aestronglyMeasurable.aemeasurable
  have hX_int : ∀ m m', MeasureTheory.Integrable (X m m') μ := by
    intro m m'
    by_cases hmm : m = m'
    · subst hmm
      have hXeq : X m m = fun ω ↦ ((‖x k ω‖ ^ 2 * ‖s m ω‖ ^ 2 : ℝ) : ℂ) := by
        ext ω
        simp [X, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hXeq]
      have hind : ProbabilityTheory.IndepFun (fun ω ↦ ‖x k ω‖ ^ 2) (fun ω ↦ ‖s m ω‖ ^ 2) μ :=
        (hIndep.indepFun Sum.inl_ne_inr).comp
          (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
      exact Complex.ofRealCLM.integrable_comp (hind.integrable_mul hx_sq_int (hs_sq_int m))
    · have hind_xm' : ProbabilityTheory.IndepFun
          (fun ω ↦ ((‖x k ω‖ ^ 2 : ℝ) : ℂ)) (fun ω ↦ star (s m' ω)) μ :=
        (hIndep.indepFun Sum.inl_ne_inr).comp
          (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
          continuous_star.measurable
      have hY_int : MeasureTheory.Integrable
          (fun ω ↦ ((‖x k ω‖ ^ 2 : ℝ) : ℂ) * star (s m' ω)) μ :=
        hind_xm'.integrable_mul (Complex.ofRealCLM.integrable_comp hx_sq_int)
          (Complex.conjCLE.toContinuousLinearMap.integrable_comp
            ((hs_mem m').integrable one_le_two))
      let idx : Fin 3 → Fin sys.K ⊕ Fin sys.M := ![Sum.inl k, Sum.inr m', Sum.inr m]
      have hidx_inj : Function.Injective idx := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [idx, hmm, Ne.symm hmm] at hab ⊢
      have hIndep3 : ProbabilityTheory.iIndepFun (fun i ↦ Sum.elim x s (idx i)) μ :=
        hIndep.precomp hidx_inj
      have hae3 : ∀ i : Fin 3, AEMeasurable (fun ω ↦ Sum.elim x s (idx i) ω) μ := by
        intro i
        fin_cases i
        · exact hx_aem
        · exact hs_aem m'
        · exact hs_aem m
      have hind_pair : ProbabilityTheory.IndepFun
          (fun ω ↦ (x k ω, s m' ω)) (s m) μ :=
        hIndep3.indepFun_prodMk₀ hae3 0 1 2 (by decide) (by decide)
      have hφ_meas : Measurable (fun p : ℂ × ℂ ↦ ((‖p.1‖ ^ 2 : ℝ) : ℂ) * star p.2) :=
        ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst |>.pow 2)).mul
          (continuous_star.comp continuous_snd)).measurable
      have hind_Ym : ProbabilityTheory.IndepFun
          (fun ω ↦ ((‖x k ω‖ ^ 2 : ℝ) : ℂ) * star (s m' ω)) (s m) μ :=
        hind_pair.comp hφ_meas measurable_id
      have hXeq : X m m' = (fun ω ↦ ((‖x k ω‖ ^ 2 : ℝ) : ℂ) * star (s m' ω)) * s m := by
        ext ω
        simp only [X, Pi.mul_apply]
        ring
      rw [hXeq]
      exact hind_Ym.integrable_mul hY_int ((hs_mem m).integrable one_le_two)
  have hg_int : ∀ m m', MeasureTheory.Integrable (g m m') μ := fun m m' ↦
    Complex.reCLM.integrable_comp ((hX_int m m').const_mul (c m * star (c m')))
  have hsum_int : ∀ m, MeasureTheory.Integrable (fun ω ↦ ∑ m' : Fin sys.M, g m m' ω) μ :=
    fun m ↦ integrable_finset_sum' Finset.univ fun m' _ ↦ hg_int m m'
  change (∫ ω, ∑ m : Fin sys.M, ∑ m' : Fin sys.M, g m m' ω ∂μ) = _
  rw [integral_finset_sum' Finset.univ fun m _ ↦ hsum_int m]
  have hterm : ∀ m m' : Fin sys.M,
      ∫ ω, g m m' ω ∂μ =
        if m' = m then sys.power * η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2
        else 0 := by
    intro m m'
    have hre : ∫ ω, g m m' ω ∂μ = ((c m * star (c m')) * ∫ ω, X m m' ω ∂μ).re :=
      (Complex.reCLM.integral_comp_comm ((hX_int m m').const_mul _)).trans
        (by rw [MeasureTheory.integral_const_mul]; rfl)
    rw [hre]
    by_cases hmm : m' = m
    · subst hmm
      simp only [↓reduceIte]
      have hXeq : X m' m' = fun ω ↦ ((‖x k ω‖ ^ 2 * ‖s m' ω‖ ^ 2 : ℝ) : ℂ) := by
        ext ω
        simp [X, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hind : ProbabilityTheory.IndepFun (fun ω ↦ ‖x k ω‖ ^ 2) (fun ω ↦ ‖s m' ω‖ ^ 2) μ :=
        (hIndep.indepFun Sum.inl_ne_inr).comp
          (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
      have hXint_val : ∫ ω, X m' m' ω ∂μ = 1 := by
        have hreal_int : ∫ ω, ‖x k ω‖ ^ 2 * ‖s m' ω‖ ^ 2 ∂μ = 1 := by
          change (∫ ω, ((fun ω ↦ ‖x k ω‖ ^ 2) * (fun ω ↦ ‖s m' ω‖ ^ 2)) ω ∂μ) = 1
          rw [hind.integral_mul_eq_mul_integral hx_sq_int.aestronglyMeasurable
            (hs_sq_int m').aestronglyMeasurable, hx_var, hs_var m', mul_one]
        rw [hXeq]
        exact (Complex.ofRealCLM.integral_comp_comm
          (hind.integrable_mul hx_sq_int (hs_sq_int m'))).trans (by simp [hreal_int])
      rw [hXint_val, mul_one, ← complex_normSq_eq_mul_star_re]
      simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt sys.power_pos.le, Real.sq_sqrt (hη m')]
    · simp only [hmm, ↓reduceIte]
      have hmm' : m ≠ m' := Ne.symm hmm
      let idx : Fin 3 → Fin sys.K ⊕ Fin sys.M := ![Sum.inl k, Sum.inr m', Sum.inr m]
      have hidx_inj : Function.Injective idx := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [idx, hmm, hmm'] at hab ⊢
      have hIndep3 : ProbabilityTheory.iIndepFun (fun i ↦ Sum.elim x s (idx i)) μ :=
        hIndep.precomp hidx_inj
      have hae3 : ∀ i : Fin 3, AEMeasurable (fun ω ↦ Sum.elim x s (idx i) ω) μ := by
        intro i
        fin_cases i
        · exact hx_aem
        · exact hs_aem m'
        · exact hs_aem m
      have hind_pair : ProbabilityTheory.IndepFun (fun ω ↦ (x k ω, s m' ω)) (s m) μ :=
        hIndep3.indepFun_prodMk₀ hae3 0 1 2 (by decide) (by decide)
      have hφ_meas : Measurable (fun p : ℂ × ℂ ↦ ((‖p.1‖ ^ 2 : ℝ) : ℂ) * star p.2) :=
        ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst |>.pow 2)).mul
          (continuous_star.comp continuous_snd)).measurable
      have hind_Ym : ProbabilityTheory.IndepFun
          (fun ω ↦ ((‖x k ω‖ ^ 2 : ℝ) : ℂ) * star (s m' ω)) (s m) μ :=
        hind_pair.comp hφ_meas measurable_id
      have hXeq : X m m' = (fun ω ↦ ((‖x k ω‖ ^ 2 : ℝ) : ℂ) * star (s m' ω)) * s m := by
        ext ω
        simp only [X, Pi.mul_apply]
        ring
      have hY_aem : MeasureTheory.AEStronglyMeasurable
          (fun ω ↦ ((‖x k ω‖ ^ 2 : ℝ) : ℂ) * star (s m' ω)) μ :=
        ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aemeasurable.comp_aemeasurable
          hx_aem).mul (continuous_star.aemeasurable.comp_aemeasurable (hs_aem m'))
          |>.aestronglyMeasurable
      have hXzero : ∫ ω, X m m' ω ∂μ = 0 := by
        rw [hXeq, hind_Ym.integral_mul_eq_mul_integral hY_aem (hs_mem m).aestronglyMeasurable,
          hs_mean m, mul_zero]
      rw [hXzero, mul_zero, Complex.zero_re]
  calc ∑ m : Fin sys.M, ∫ ω, ∑ m' : Fin sys.M, g m m' ω ∂μ
      = ∑ m : Fin sys.M, ∑ m' : Fin sys.M, ∫ ω, g m m' ω ∂μ := by
        refine Finset.sum_congr rfl fun m _ ↦
          integral_finset_sum' Finset.univ fun m' _ ↦ hg_int m m'
    _ = ∑ m : Fin sys.M,
          sys.power * η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [hterm]
        simp
    _ = sys.power * ∑ m : Fin sys.M,
          η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring

/-- Downlink signal-to-interference-plus-noise ratio (SINR) at user `k` on subcarrier `k`. -/
def ofdmaDownlinkSINR (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ) (k : Fin sys.K) : ℝ :=
  (sys.power * ‖sys.dlSubcarrierGain k‖ ^ 2) /
    (sys.power * (∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) +
      sys.noiseVar)

lemma ofdmaDownlinkSINR_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ) (k : Fin sys.K) :
    ofdmaDownlinkSINR sys η k =
      (sys.power * ‖sys.dlSubcarrierGain k‖ ^ 2) /
        (sys.power *
          (∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) +
          sys.noiseVar) :=
  rfl

/-- Achievable downlink data rate `R_k^{\mathrm{D}}` (in bits per channel use) of user `k` at
subcarrier `k`. -/
def ofdmaDownlinkRate (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ) (k : Fin sys.K) : ℝ :=
  Real.logb 2 (1 + ofdmaDownlinkSINR sys η k)

lemma ofdmaDownlinkRate_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ) (k : Fin sys.K) :
    ofdmaDownlinkRate sys η k = Real.logb 2 (1 + ofdmaDownlinkSINR sys η k) :=
  rfl

/-- Downlink QoS threshold equivalence: for nonnegative reflection coefficients `η` and a strictly
positive target rate `targetRate > 0`, `targetRate ≤ ofdmaDownlinkRate sys η k` holds if and only
if the BackCom interference power factor at subcarrier `k` is at most
`‖G_k‖² / (2^targetRate - 1) - σ² / P₀`. -/
theorem ofdmaDownlinkRate_ge_iff_interference_le (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (k : Fin sys.K)
    {targetRate : ℝ} (hR : 0 < targetRate) :
    targetRate ≤ ofdmaDownlinkRate sys η k ↔
      ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2 ≤
        ‖sys.dlSubcarrierGain k‖ ^ 2 / ((2 : ℝ) ^ targetRate - 1) -
          sys.noiseVar / sys.power := by
  let S : ℝ := ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ by
    exact mul_nonneg (mul_nonneg (hη m) (sq_nonneg _)) (sq_nonneg _)
  have hden : 0 < sys.power * S + sys.noiseVar := by
    have h1 : 0 ≤ sys.power * S := mul_nonneg sys.power_pos.le hS
    linarith [sys.noiseVar_pos]
  have hsinr : 0 ≤ ofdmaDownlinkSINR sys η k := by
    rw [ofdmaDownlinkSINR_def]
    exact div_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _)) hden.le
  have harg : 0 < 1 + ofdmaDownlinkSINR sys η k := by linarith
  have htwo_pos : 0 < (2 : ℝ) ^ targetRate := Real.rpow_pos_of_pos (by norm_num) targetRate
  have heps_pos : 0 < (2 : ℝ) ^ targetRate - 1 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ targetRate := Real.one_lt_rpow (by norm_num) hR
    linarith
  rw [ofdmaDownlinkRate_def]
  have hlog_iff : targetRate ≤ Real.logb 2 (1 + ofdmaDownlinkSINR sys η k) ↔
      (2 : ℝ) ^ targetRate ≤ 1 + ofdmaDownlinkSINR sys η k := by
    conv_lhs => rw [← Real.logb_rpow (b := 2) (x := targetRate) (by norm_num) (by norm_num)]
    rw [Real.logb, Real.logb, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))]
    exact Real.log_le_log_iff htwo_pos harg
  rw [hlog_iff, ofdmaDownlinkSINR_def]
  change (2 : ℝ) ^ targetRate ≤ 1 + (sys.power * ‖sys.dlSubcarrierGain k‖ ^ 2) /
      (sys.power * S + sys.noiseVar) ↔
    S ≤ ‖sys.dlSubcarrierGain k‖ ^ 2 / ((2 : ℝ) ^ targetRate - 1) - sys.noiseVar / sys.power
  have h1 : (2 : ℝ) ^ targetRate ≤
      1 + (sys.power * ‖sys.dlSubcarrierGain k‖ ^ 2) / (sys.power * S + sys.noiseVar) ↔
      ((2 : ℝ) ^ targetRate - 1) * (sys.power * S + sys.noiseVar) ≤
        sys.power * ‖sys.dlSubcarrierGain k‖ ^ 2 := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hden]
  rw [h1]
  have hp : sys.power ≠ 0 := sys.power_pos.ne'
  have heps : (2 : ℝ) ^ targetRate - 1 ≠ 0 := heps_pos.ne'
  constructor
  · intro hmul
    rw [le_sub_iff_add_le, le_div_iff₀ heps_pos]
    have h2 : (S + sys.noiseVar / sys.power) * ((2 : ℝ) ^ targetRate - 1) =
        (((2 : ℝ) ^ targetRate - 1) * (sys.power * S + sys.noiseVar)) / sys.power := by
      field_simp
    rw [h2, div_le_iff₀ sys.power_pos]
    linarith
  · intro hle
    rw [le_sub_iff_add_le, le_div_iff₀ heps_pos] at hle
    have h2 : ((2 : ℝ) ^ targetRate - 1) * (sys.power * S + sys.noiseVar) =
        sys.power * ((S + sys.noiseVar / sys.power) * ((2 : ℝ) ^ targetRate - 1)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left hle sys.power_pos.le

end OFDMADownlink

/-! ### Uplink BS Observation, Pre-Whitening, and Stacked Vector Model -/

section OFDMAUplinkWhitening

/-- Frequency-domain baseband signal `y_k^{\mathrm{BS}}` received at the base station on
subcarrier `k`. -/
def ofdmaUplinkBSObservation (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ)
    (k : Fin sys.K) : ℂ :=
  ((Real.sqrt sys.power : ℝ) : ℂ) *
    (∑ m : Fin sys.M, ((Real.sqrt (η m) : ℝ) : ℂ) *
      sys.bwdChannel m k * sys.fwdChannel m k * x k * s m) + sSI k + nBS k

lemma ofdmaUplinkBSObservation_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ)
    (k : Fin sys.K) :
    ofdmaUplinkBSObservation sys η x s sSI nBS k =
      ((Real.sqrt sys.power : ℝ) : ℂ) *
        (∑ m : Fin sys.M, ((Real.sqrt (η m) : ℝ) : ℂ) *
          sys.bwdChannel m k * sys.fwdChannel m k * x k * s m) + sSI k + nBS k :=
  rfl

/-- Combined self-interference plus thermal noise variance
`w_k = α P₀ ‖h_{\mathrm{SI}}^k‖² + σ²` at subcarrier `k`. -/
def ofdmaSubcarrierNoiseVar (sys : OFDMABackComSystem) (k : Fin sys.K) : ℝ :=
  sys.siFactor * sys.power * ‖sys.siChannel k‖ ^ 2 + sys.noiseVar

lemma ofdmaSubcarrierNoiseVar_def (sys : OFDMABackComSystem) (k : Fin sys.K) :
    ofdmaSubcarrierNoiseVar sys k =
      sys.siFactor * sys.power * ‖sys.siChannel k‖ ^ 2 + sys.noiseVar :=
  rfl

/-- Strict positivity of the combined subcarrier noise variance `0 < w_k`. -/
lemma ofdmaSubcarrierNoiseVar_pos (sys : OFDMABackComSystem) (k : Fin sys.K) :
    0 < ofdmaSubcarrierNoiseVar sys k := by
  rw [ofdmaSubcarrierNoiseVar_def]
  have h1 : 0 ≤ sys.siFactor * sys.power * ‖sys.siChannel k‖ ^ 2 :=
    mul_nonneg (mul_nonneg sys.siFactor_nonneg sys.power_pos.le) (sq_nonneg _)
  linarith [sys.noiseVar_pos]

/-- Pre-whitening scalar factor `w_k^{-1/2} = (α P₀ ‖h_{\mathrm{SI}}^k‖² + σ²)^{-1/2}` at
subcarrier `k`. -/
def ofdmaWhiteningScale (sys : OFDMABackComSystem) (k : Fin sys.K) : ℝ :=
  (Real.sqrt (ofdmaSubcarrierNoiseVar sys k))⁻¹

lemma ofdmaWhiteningScale_def (sys : OFDMABackComSystem) (k : Fin sys.K) :
    ofdmaWhiteningScale sys k = (Real.sqrt (ofdmaSubcarrierNoiseVar sys k))⁻¹ :=
  rfl

lemma ofdmaWhiteningScale_pos (sys : OFDMABackComSystem) (k : Fin sys.K) :
    0 < ofdmaWhiteningScale sys k :=
  inv_pos.mpr (Real.sqrt_pos.mpr (ofdmaSubcarrierNoiseVar_pos sys k))

lemma ofdmaWhiteningScale_sq (sys : OFDMABackComSystem) (k : Fin sys.K) :
    ofdmaWhiteningScale sys k ^ 2 = (ofdmaSubcarrierNoiseVar sys k)⁻¹ := by
  rw [ofdmaWhiteningScale_def, inv_pow, Real.sq_sqrt (ofdmaSubcarrierNoiseVar_pos sys k).le]

/-- Pre-whitened effective noise `n̆_k^{\mathrm{BS}} = w_k^{-1/2} (s_k^{\mathrm{SI}} +
n_k^{\mathrm{BS}})` at subcarrier `k`. -/
def ofdmaWhitenedNoise (sys : OFDMABackComSystem) (sSI nBS : Fin sys.K → ℂ)
    (k : Fin sys.K) : ℂ :=
  ((ofdmaWhiteningScale sys k : ℝ) : ℂ) * (sSI k + nBS k)

lemma ofdmaWhitenedNoise_def (sys : OFDMABackComSystem) (sSI nBS : Fin sys.K → ℂ)
    (k : Fin sys.K) :
    ofdmaWhitenedNoise sys sSI nBS k =
      ((ofdmaWhiteningScale sys k : ℝ) : ℂ) * (sSI k + nBS k) :=
  rfl

/-- Pre-whitened BackCom channel vector `h̆_k ∈ ℂ^M` at subcarrier `k`, defined as
`w_k^{-1/2} [F_{1,k} H_{1,k}, ..., F_{M,k} H_{M,k}]^H`. -/
def ofdmaWhitenedSubcarrierVec (sys : OFDMABackComSystem) (k : Fin sys.K) : Fin sys.M → ℂ :=
  fun m ↦ ((ofdmaWhiteningScale sys k : ℝ) : ℂ) *
    star (sys.bwdChannel m k * sys.fwdChannel m k)

@[simp, grind =]
lemma ofdmaWhitenedSubcarrierVec_apply (sys : OFDMABackComSystem) (k : Fin sys.K) (m : Fin sys.M) :
    ofdmaWhitenedSubcarrierVec sys k m =
      ((ofdmaWhiteningScale sys k : ℝ) : ℂ) *
        star (sys.bwdChannel m k * sys.fwdChannel m k) :=
  rfl

/-- Pre-whitened base-station observation `y̆_k^{\mathrm{BS}} = w_k^{-1/2} y_k^{\mathrm{BS}}` at
subcarrier `k`. -/
def ofdmaWhitenedSubcarrierObs (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ)
    (k : Fin sys.K) : ℂ :=
  ((ofdmaWhiteningScale sys k : ℝ) : ℂ) * ofdmaUplinkBSObservation sys η x s sSI nBS k

lemma ofdmaWhitenedSubcarrierObs_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ)
    (k : Fin sys.K) :
    ofdmaWhitenedSubcarrierObs sys η x s sSI nBS k =
      ((ofdmaWhiteningScale sys k : ℝ) : ℂ) * ofdmaUplinkBSObservation sys η x s sSI nBS k :=
  rfl

/-- Scalar pre-whitening identity at subcarrier `k`:
`y̆_k^{\mathrm{BS}} = √P₀ x_k h̆_k^H η^{1/2} s + n̆_k^{\mathrm{BS}}`. -/
theorem ofdmaWhitenedSubcarrierObs_eq (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ) (k : Fin sys.K) :
    ofdmaWhitenedSubcarrierObs sys η x s sSI nBS k =
      ((Real.sqrt sys.power : ℝ) : ℂ) * x k *
        (∑ m : Fin sys.M, star (ofdmaWhitenedSubcarrierVec sys k m) *
          ((Real.sqrt (η m) : ℝ) : ℂ) * s m) +
        ofdmaWhitenedNoise sys sSI nBS k := by
  rw [ofdmaWhitenedSubcarrierObs_def, ofdmaUplinkBSObservation_def, ofdmaWhitenedNoise_def]
  simp only [ofdmaWhitenedSubcarrierVec_apply, star_mul, RCLike.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hsum :
      (∑ m : Fin sys.M, ((ofdmaWhiteningScale sys k : ℝ) : ℂ) *
        (((Real.sqrt sys.power : ℝ) : ℂ) * (((Real.sqrt (η m) : ℝ) : ℂ) *
          sys.bwdChannel m k * sys.fwdChannel m k * x k * s m))) =
      ∑ m : Fin sys.M, ((Real.sqrt sys.power : ℝ) : ℂ) * x k *
        (sys.bwdChannel m k * sys.fwdChannel m k * ((ofdmaWhiteningScale sys k : ℝ) : ℂ) *
          ((Real.sqrt (η m) : ℝ) : ℂ) * s m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Pre-whitened BackCom channel matrix `H̆ = [h̆_1 ... h̆_K] ∈ ℂ^{M × K}`. -/
def ofdmaWhitenedChannelMatrix (sys : OFDMABackComSystem) :
    Matrix (Fin sys.M) (Fin sys.K) ℂ :=
  Matrix.of fun m k ↦ ofdmaWhitenedSubcarrierVec sys k m

@[simp, grind =]
lemma ofdmaWhitenedChannelMatrix_apply (sys : OFDMABackComSystem) (m : Fin sys.M) (k : Fin sys.K) :
    ofdmaWhitenedChannelMatrix sys m k = ofdmaWhitenedSubcarrierVec sys k m :=
  rfl

/-- Stacked pre-whitened base-station observation vector `y̆^{\mathrm{BS}} ∈ ℂ^K`. -/
def ofdmaStackedWhitenedBS (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ) : Fin sys.K → ℂ :=
  fun k ↦ ofdmaWhitenedSubcarrierObs sys η x s sSI nBS k

@[simp, grind =]
lemma ofdmaStackedWhitenedBS_apply (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ) (k : Fin sys.K) :
    ofdmaStackedWhitenedBS sys η x s sSI nBS k =
      ofdmaWhitenedSubcarrierObs sys η x s sSI nBS k :=
  rfl

/-- **Stacked vector pre-whitening identity**:
`y̆^{\mathrm{BS}} = √P₀ D_x H̆^H η^{1/2} s + n̆^{\mathrm{BS}}`. -/
theorem ofdmaStackedWhitenedBS_eq (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (sSI nBS : Fin sys.K → ℂ) :
    ofdmaStackedWhitenedBS sys η x s sSI nBS =
      (((Real.sqrt sys.power : ℝ) : ℂ) •
        (Matrix.diagonal x * (ofdmaWhitenedChannelMatrix sys)ᴴ *
          Matrix.diagonal (fun m ↦ ((Real.sqrt (η m) : ℝ) : ℂ)))) *ᵥ s +
        ofdmaWhitenedNoise sys sSI nBS := by
  ext k
  rw [ofdmaStackedWhitenedBS_apply, ofdmaWhitenedSubcarrierObs_eq, Pi.add_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, add_right_cancel_iff, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    ofdmaWhitenedChannelMatrix_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner :
      (∑ x_1 : Fin sys.M, (if m = x_1 then ((Real.sqrt (η m) : ℝ) : ℂ) else 0) * s x_1) =
        ((Real.sqrt (η m) : ℝ) : ℂ) * s m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  rw [hinner]
  ring

/-- Diagonal pre-whitening matrix `W_{\mathrm{OFDMA}} = \mathrm{diag}(w_1^{-1/2}, ...,
w_K^{-1/2}) ∈ ℂ^{K × K}`. -/
def ofdmaWhiteningMatrix (sys : OFDMABackComSystem) :
    Matrix (Fin sys.K) (Fin sys.K) ℂ :=
  Matrix.diagonal fun k ↦ ((ofdmaWhiteningScale sys k : ℝ) : ℂ)

lemma ofdmaWhiteningMatrix_def (sys : OFDMABackComSystem) :
    ofdmaWhiteningMatrix sys =
      Matrix.diagonal fun k ↦ ((ofdmaWhiteningScale sys k : ℝ) : ℂ) :=
  rfl

/-- Unwhitened total self-interference plus thermal noise covariance matrix
`C_{\mathrm{SI+N}} = \mathrm{diag}(w_1, ..., w_K) ∈ ℂ^{K × K}`. -/
def ofdmaTotalNoiseCov (sys : OFDMABackComSystem) :
    Matrix (Fin sys.K) (Fin sys.K) ℂ :=
  Matrix.diagonal fun k ↦ ((ofdmaSubcarrierNoiseVar sys k : ℝ) : ℂ)

lemma ofdmaTotalNoiseCov_def (sys : OFDMABackComSystem) :
    ofdmaTotalNoiseCov sys =
      Matrix.diagonal fun k ↦ ((ofdmaSubcarrierNoiseVar sys k : ℝ) : ℂ) :=
  rfl

/-- **Whitened subcarrier noise covariance identity**:
`W_{\mathrm{OFDMA}} C_{\mathrm{SI+N}} W_{\mathrm{OFDMA}}^H = I_K`. -/
theorem ofdmaWhitenedNoise_covariance_eq_one (sys : OFDMABackComSystem) :
    ofdmaWhiteningMatrix sys * ofdmaTotalNoiseCov sys * (ofdmaWhiteningMatrix sys)ᴴ = 1 := by
  rw [ofdmaWhiteningMatrix_def, ofdmaTotalNoiseCov_def, Matrix.diagonal_conjTranspose]
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  refine congr_arg Matrix.diagonal (funext fun k ↦ ?_)
  have hpos : (ofdmaSubcarrierNoiseVar sys k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ofdmaSubcarrierNoiseVar_pos sys k).ne'
  have hsq : ((ofdmaWhiteningScale sys k : ℝ) : ℂ) *
      ((ofdmaWhiteningScale sys k : ℝ) : ℂ) =
      ((ofdmaSubcarrierNoiseVar sys k : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, ofdmaWhiteningScale_sq, Complex.ofReal_inv]
  calc ((ofdmaWhiteningScale sys k : ℝ) : ℂ) * ((ofdmaSubcarrierNoiseVar sys k : ℝ) : ℂ) *
        ((ofdmaWhiteningScale sys k : ℝ) : ℂ)
      = (((ofdmaWhiteningScale sys k : ℝ) : ℂ) * ((ofdmaWhiteningScale sys k : ℝ) : ℂ)) *
          ((ofdmaSubcarrierNoiseVar sys k : ℝ) : ℂ) := by ring
    _ = ((ofdmaSubcarrierNoiseVar sys k : ℝ) : ℂ)⁻¹ *
          ((ofdmaSubcarrierNoiseVar sys k : ℝ) : ℂ) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ hpos

end OFDMAUplinkWhitening

/-! ### Effective Channel Matrix, MAC Sum Capacity, and SIC Telescoping -/

section OFDMAMACCapacity

/-- Effective pre-whitened MAC channel matrix `H̄ = √P₀ D_x H̆^H ∈ ℂ^{K × M}`. -/
def ofdmaEffectiveChannelMatrix (sys : OFDMABackComSystem) (x : Fin sys.K → ℂ) :
    Matrix (Fin sys.K) (Fin sys.M) ℂ :=
  ((Real.sqrt sys.power : ℝ) : ℂ) • (Matrix.diagonal x * (ofdmaWhitenedChannelMatrix sys)ᴴ)

lemma ofdmaEffectiveChannelMatrix_def (sys : OFDMABackComSystem) (x : Fin sys.K → ℂ) :
    ofdmaEffectiveChannelMatrix sys x =
      ((Real.sqrt sys.power : ℝ) : ℂ) • (Matrix.diagonal x * (ofdmaWhitenedChannelMatrix sys)ᴴ) :=
  rfl

/-- Column `h̄_m ∈ ℂ^K` of the effective pre-whitened MAC channel matrix corresponding to
BackCom device `m`. -/
def ofdmaEffectiveChannelCol (sys : OFDMABackComSystem) (x : Fin sys.K → ℂ)
    (m : Fin sys.M) : Fin sys.K → ℂ :=
  fun k ↦ ofdmaEffectiveChannelMatrix sys x k m

@[simp, grind =]
lemma ofdmaEffectiveChannelCol_apply (sys : OFDMABackComSystem) (x : Fin sys.K → ℂ)
    (m : Fin sys.M) (k : Fin sys.K) :
    ofdmaEffectiveChannelCol sys x m k = ofdmaEffectiveChannelMatrix sys x k m :=
  rfl

/-- Residual interference-plus-noise covariance matrix
`I_K + ∑_{i > m} η_i h̄_i h̄_i^H` at stage `m` of successive interference cancellation (SIC). -/
def ofdmaMACInterferenceNoiseCov (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) : Matrix (Fin sys.K) (Fin sys.K) ℂ :=
  1 + ∑ i ∈ Finset.Ioi m, (η i : ℂ) •
    Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i) (star (ofdmaEffectiveChannelCol sys x i))

lemma ofdmaMACInterferenceNoiseCov_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    ofdmaMACInterferenceNoiseCov sys η x m =
      1 + ∑ i ∈ Finset.Ioi m, (η i : ℂ) •
        Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i)
          (star (ofdmaEffectiveChannelCol sys x i)) :=
  rfl

/-- Positive definiteness of the residual interference-plus-noise covariance matrix at stage `m`
of SIC for nonnegative reflection coefficients `η`. -/
theorem ofdmaMACInterferenceNoiseCov_posDef (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ i, 0 ≤ η i) (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    (ofdmaMACInterferenceNoiseCov sys η x m).PosDef := by
  have hsum :
      (∑ i ∈ Finset.Ioi m, (η i : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i)
        (star (ofdmaEffectiveChannelCol sys x i))) =
      ∑ i : Fin sys.M, ((if m < i then η i else 0 : ℝ) : ℂ) •
        Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i)
          (star (ofdmaEffectiveChannelCol sys x i)) := by
    have hite :
        (∑ i : Fin sys.M, ((if m < i then η i else 0 : ℝ) : ℂ) •
          Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i)
            (star (ofdmaEffectiveChannelCol sys x i))) =
        ∑ i : Fin sys.M, if m < i then (η i : ℂ) •
          Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i)
            (star (ofdmaEffectiveChannelCol sys x i)) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun i _ ↦ rfl
  rw [ofdmaMACInterferenceNoiseCov_def, hsum]
  have hnonneg : ∀ i, 0 ≤ if m < i then η i else 0 := by
    intro i
    split_ifs
    · exact hη i
    · exact le_rfl
  exact Matrix.PosDef.one_add_sum_smul_vecMulVec hnonneg _

/-- Linear MMSE-SIC receive beamforming vector
`h̄_m^H (I_K + ∑_{i > m} η_i h̄_i h̄_i^H)^{-1}` for decoding BackCom device `m` at stage `m` of
SIC. -/
def ofdmaMACSICDetector (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) : Fin sys.K → ℂ :=
  star (ofdmaEffectiveChannelCol sys x m) ᵥ* (ofdmaMACInterferenceNoiseCov sys η x m)⁻¹

lemma ofdmaMACSICDetector_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    ofdmaMACSICDetector sys η x m =
      star (ofdmaEffectiveChannelCol sys x m) ᵥ* (ofdmaMACInterferenceNoiseCov sys η x m)⁻¹ :=
  rfl

/-- Effective post-detection SINR `η_m h̄_m^H (I_K + ∑_{i > m} η_i h̄_i h̄_i^H)^{-1} h̄_m` of
BackCom device `m` under the MMSE-SIC detector. -/
def ofdmaMACSICDetectorSINR (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) : ℝ :=
  η m * (ofdmaMACSICDetector sys η x m ⬝ᵥ ofdmaEffectiveChannelCol sys x m).re

lemma ofdmaMACSICDetectorSINR_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    ofdmaMACSICDetectorSINR sys η x m =
      η m * (ofdmaMACSICDetector sys η x m ⬝ᵥ ofdmaEffectiveChannelCol sys x m).re :=
  rfl

/-- Nonnegativity of the post-detection MMSE-SIC SINR for nonnegative reflection coefficients
`η`. -/
theorem ofdmaMACSICDetectorSINR_nonneg (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ i, 0 ≤ η i) (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    0 ≤ ofdmaMACSICDetectorSINR sys η x m := by
  rw [ofdmaMACSICDetectorSINR_def, ofdmaMACSICDetector_def]
  have hC : (ofdmaMACInterferenceNoiseCov sys η x m).PosDef :=
    ofdmaMACInterferenceNoiseCov_posDef sys hη x m
  let h : Fin sys.K → ℂ := ofdmaEffectiveChannelCol sys x m
  let B : Matrix (Fin sys.K) Unit ℂ := Matrix.of fun k _ ↦ h k
  have hB_psd : (Bᴴ * (ofdmaMACInterferenceNoiseCov sys η x m)⁻¹ * B).PosSemidef :=
    hC.inv.posSemidef.conjTranspose_mul_mul_same B
  have hdiag : 0 ≤ (Bᴴ * (ofdmaMACInterferenceNoiseCov sys η x m)⁻¹ * B) () () :=
    hB_psd.diag_nonneg
  have hentry :
      (Bᴴ * (ofdmaMACInterferenceNoiseCov sys η x m)⁻¹ * B) () () =
        (star h ᵥ* (ofdmaMACInterferenceNoiseCov sys η x m)⁻¹) ⬝ᵥ h := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
      Matrix.vecMul, Pi.star_apply, B, h]
  rw [hentry, Complex.nonneg_iff] at hdiag
  exact mul_nonneg (hη m) hdiag.1

/-- Achievable uplink data rate `R_m^{\mathrm{MAC}}` (in bits per channel use) of BackCom
device `m` at stage `m` of successive interference cancellation (SIC). -/
def ofdmaMACDeviceRate (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ) (x : Fin sys.K → ℂ)
    (m : Fin sys.M) : ℝ :=
  Real.logb 2 (1 + (1 + ∑ i ∈ Finset.Ioi m, (η i : ℂ) •
    Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i)
      (star (ofdmaEffectiveChannelCol sys x i)))⁻¹ *
    ((η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m)))).det.re

lemma ofdmaMACDeviceRate_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ) (x : Fin sys.K → ℂ)
    (m : Fin sys.M) :
    ofdmaMACDeviceRate sys η x m =
      Real.logb 2 (1 + (1 + ∑ i ∈ Finset.Ioi m, (η i : ℂ) •
        Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x i)
          (star (ofdmaEffectiveChannelCol sys x i)))⁻¹ *
        ((η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
          (star (ofdmaEffectiveChannelCol sys x m)))).det.re :=
  rfl

/-- Equivalence between the log-det SIC rate of BackCom device `m` and the scalar rate
`\log_2(1 + \mathrm{SINR}_m)` achieved by the linear MMSE-SIC detector
`h̄_m^H (I_K + ∑_{i > m} η_i h̄_i h̄_i^H)^{-1}` via Sylvester's determinant identity. -/
theorem ofdmaMACDeviceRate_eq_logb_one_add_detector_sinr (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ i, 0 ≤ η i) (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    ofdmaMACDeviceRate sys η x m = Real.logb 2 (1 + ofdmaMACSICDetectorSINR sys η x m) := by
  have hC : (ofdmaMACInterferenceNoiseCov sys η x m).PosDef :=
    ofdmaMACInterferenceNoiseCov_posDef sys hη x m
  let Cinv : Matrix (Fin sys.K) (Fin sys.K) ℂ := (ofdmaMACInterferenceNoiseCov sys η x m)⁻¹
  let h : Fin sys.K → ℂ := ofdmaEffectiveChannelCol sys x m
  let B : Matrix (Fin sys.K) Unit ℂ := Matrix.of fun k _ ↦ h k
  have hB_psd : (Bᴴ * Cinv * B).PosSemidef :=
    hC.inv.posSemidef.conjTranspose_mul_mul_same B
  have hdiag : 0 ≤ (Bᴴ * Cinv * B) () () := hB_psd.diag_nonneg
  have hentry : (Bᴴ * Cinv * B) () () = (star h ᵥ* Cinv) ⬝ᵥ h := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
      Matrix.vecMul, Pi.star_apply, B, h]
  rw [hentry, Complex.nonneg_iff] at hdiag
  have hquad_real : (((star h ᵥ* Cinv) ⬝ᵥ h).re : ℂ) = (star h ᵥ* Cinv) ⬝ᵥ h :=
    Complex.ext rfl hdiag.2
  let U : Matrix (Fin sys.K) Unit ℂ := Matrix.of fun k _ ↦ (Cinv *ᵥ h) k
  let V : Matrix Unit (Fin sys.K) ℂ := Matrix.of fun _ k ↦ (η m : ℂ) * star (h k)
  have hUV : U * V = Cinv * ((η m : ℂ) • Matrix.vecMulVec h (star h)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, U, V]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hVU :
      (1 + V * U : Matrix Unit Unit ℂ) () () =
        ((1 + ofdmaMACSICDetectorSINR sys η x m : ℝ) : ℂ) := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply, U, V,
      ofdmaMACSICDetectorSINR_def, ofdmaMACSICDetector_def, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul]
    rw [hquad_real, ← Matrix.dotProduct_mulVec]
    simp only [dotProduct, Pi.star_apply, Cinv, h]
    rw [Finset.mul_sum]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    ring
  have hdet :
      (1 + Cinv * ((η m : ℂ) • Matrix.vecMulVec h (star h))).det =
        ((1 + ofdmaMACSICDetectorSINR sys η x m : ℝ) : ℂ) := by
    rw [← hUV, Matrix.det_one_add_mul_comm U V, Matrix.det_unique]
    exact hVU
  rw [ofdmaMACDeviceRate_def]
  change Real.logb 2 (1 + Cinv * ((η m : ℂ) • Matrix.vecMulVec h (star h))).det.re =
    Real.logb 2 (1 + ofdmaMACSICDetectorSINR sys η x m)
  rw [hdet, Complex.ofReal_re]

/-- Final SIC stage rate `R_M^{\mathrm{MAC}} = \log_2 \det(I_K + η_M h̄_M h̄_M^H)` when no
subsequent devices remain (`∀ i, ¬ m < i`). -/
theorem ofdmaMACDeviceRate_last (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) (hm : ∀ i, ¬ m < i) :
    ofdmaMACDeviceRate sys η x m =
      Real.logb 2 (1 + (η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
        (star (ofdmaEffectiveChannelCol sys x m))).det.re := by
  have hIoi : Finset.Ioi m = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i hi ↦ hm i (Finset.mem_Ioi.mp hi)
  rw [ofdmaMACDeviceRate_def, hIoi, Finset.sum_empty, add_zero, inv_one, one_mul]

/-- Achievable uplink data rate (in bits per channel use) at stage `m` of SIC under device
decoding permutation `π : Equiv.Perm (Fin sys.M)`. -/
def ofdmaMACDeviceRatePerm (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (π : Equiv.Perm (Fin sys.M)) (m : Fin sys.M) : ℝ :=
  Real.logb 2 (1 + (1 + ∑ i ∈ Finset.Ioi m, (η (π i) : ℂ) •
    Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x (π i))
      (star (ofdmaEffectiveChannelCol sys x (π i))))⁻¹ *
    ((η (π m) : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x (π m))
      (star (ofdmaEffectiveChannelCol sys x (π m))))).det.re

lemma ofdmaMACDeviceRatePerm_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (π : Equiv.Perm (Fin sys.M)) (m : Fin sys.M) :
    ofdmaMACDeviceRatePerm sys η x π m =
      Real.logb 2 (1 + (1 + ∑ i ∈ Finset.Ioi m, (η (π i) : ℂ) •
        Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x (π i))
          (star (ofdmaEffectiveChannelCol sys x (π i))))⁻¹ *
        ((η (π m) : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x (π m))
          (star (ofdmaEffectiveChannelCol sys x (π m))))).det.re :=
  rfl

@[simp]
lemma ofdmaMACDeviceRatePerm_refl (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    ofdmaMACDeviceRatePerm sys η x (Equiv.refl _) m = ofdmaMACDeviceRate sys η x m :=
  rfl

/-- Uplink BackCom multiple-access channel sum capacity `R_{\mathrm{sum}}^{\mathrm{MAC}}` (in bits
per channel use). -/
def ofdmaMACSumCapacity (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) : ℝ :=
  Real.logb 2 (1 + ∑ m : Fin sys.M, (η m : ℂ) •
    Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m))).det.re

lemma ofdmaMACSumCapacity_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) :
    ofdmaMACSumCapacity sys η x =
      Real.logb 2 (1 + ∑ m : Fin sys.M, (η m : ℂ) •
        Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
          (star (ofdmaEffectiveChannelCol sys x m))).det.re :=
  rfl

private lemma posSemidef_eta_smul_outer (sys : OFDMABackComSystem) {η : Fin sys.M → ℝ}
    (hη : ∀ m, 0 ≤ η m) (x : Fin sys.K → ℂ) (m : Fin sys.M) :
    ((η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m))).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (RCLike.ofReal_nonneg.mpr (hη m))

/-- **OFDMA SIC telescoping theorem**: for nonnegative reflection coefficients `η`, the sum of
per-device SIC rates equals the MAC sum capacity `R_{\mathrm{sum}}^{\mathrm{MAC}}`. -/
theorem sum_ofdmaMACDeviceRate_eq_ofdmaMACSumCapacity (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (x : Fin sys.K → ℂ) :
    ∑ m : Fin sys.M, ofdmaMACDeviceRate sys η x m = ofdmaMACSumCapacity sys η x := by
  let B : Fin sys.M → Matrix (Fin sys.K) (Fin sys.K) ℂ := fun m ↦
    (η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m))
  have hB : ∀ m, (B m).PosSemidef := posSemidef_eta_smul_outer sys hη x
  have hlog := Matrix.log_det_re_one_add_sum_eq_sum_sic hB
  simp only [ofdmaMACDeviceRate_def, ofdmaMACSumCapacity_def, Real.logb, ← Finset.sum_div]
  exact congrArg (· / Real.log 2) hlog

/-- **OFDMA SIC decoding order invariance**: for any permutation `π` of the BackCom devices, the
sum of per-device SIC rates under decoding order `π` equals `R_{\mathrm{sum}}^{\mathrm{MAC}}`. -/
theorem sum_ofdmaMACDeviceRatePerm_eq_ofdmaMACSumCapacity (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (x : Fin sys.K → ℂ)
    (π : Equiv.Perm (Fin sys.M)) :
    ∑ m : Fin sys.M, ofdmaMACDeviceRatePerm sys η x π m = ofdmaMACSumCapacity sys η x := by
  let B : Fin sys.M → Matrix (Fin sys.K) (Fin sys.K) ℂ := fun m ↦
    (η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m))
  have hB : ∀ m, (B m).PosSemidef := posSemidef_eta_smul_outer sys hη x
  have hperm := Matrix.sum_log_det_re_sic_perm_eq hB π
  have hsum :
      ∑ m : Fin sys.M, Real.log (1 + (1 + ∑ i ∈ Finset.Ioi m, B (π i))⁻¹ * B (π m)).det.re =
        ∑ m : Fin sys.M, Real.log (1 + (1 + ∑ i ∈ Finset.Ioi m, B i)⁻¹ * B m).det.re := hperm
  have hdiv :
      (∑ m : Fin sys.M, Real.log (1 + (1 + ∑ i ∈ Finset.Ioi m, B (π i))⁻¹ * B (π m)).det.re) /
          Real.log 2 =
        (∑ m : Fin sys.M, Real.log (1 + (1 + ∑ i ∈ Finset.Ioi m, B i)⁻¹ * B m).det.re) /
          Real.log 2 :=
    congrArg (· / Real.log 2) hsum
  simp only [Finset.sum_div] at hdiv
  rw [← sum_ofdmaMACDeviceRate_eq_ofdmaMACSumCapacity sys hη x]
  simpa only [ofdmaMACDeviceRatePerm_def, ofdmaMACDeviceRate_def, Real.logb] using hdiv

/-- Matrix form of the OFDMA MAC sum capacity:
`R_{\mathrm{sum}}^{\mathrm{MAC}} = \log_2 \det(I_K + H̄ \mathrm{diag}(η) H̄^H)`. -/
theorem ofdmaMACSumCapacity_eq_logb_det_re_one_add_mul (sys : OFDMABackComSystem)
    (η : Fin sys.M → ℝ) (x : Fin sys.K → ℂ) :
    ofdmaMACSumCapacity sys η x =
      Real.logb 2 (1 + ofdmaEffectiveChannelMatrix sys x *
        Matrix.diagonal (fun m ↦ (η m : ℂ)) *
        (ofdmaEffectiveChannelMatrix sys x)ᴴ).det.re := by
  have hmat :
      (∑ m : Fin sys.M, (η m : ℂ) •
        Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
          (star (ofdmaEffectiveChannelCol sys x m))) =
      ofdmaEffectiveChannelMatrix sys x * Matrix.diagonal (fun m ↦ (η m : ℂ)) *
        (ofdmaEffectiveChannelMatrix sys x)ᴴ := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, ofdmaEffectiveChannelCol_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinner :
        (∑ x_1 : Fin sys.M, ofdmaEffectiveChannelMatrix sys x i x_1 *
          if x_1 = m then (η x_1 : ℂ) else 0) =
        ofdmaEffectiveChannelMatrix sys x i m * (η m : ℂ) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    rw [hinner]
    ring
  rw [ofdmaMACSumCapacity_def, hmat]

/-- Subcarrier-normalized uplink sum rate `R_{\mathrm{sum}}^{\mathrm{MAC}} / K` (in bits per
channel use per subcarrier). -/
def ofdmaNormalizedSumRate (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) : ℝ :=
  ofdmaMACSumCapacity sys η x / sys.K

lemma ofdmaNormalizedSumRate_def (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) :
    ofdmaNormalizedSumRate sys η x = ofdmaMACSumCapacity sys η x / sys.K :=
  rfl

end OFDMAMACCapacity

/-! ### Throughput Maximization Problem and OFDMA-NOMA vs. OFDMA-OMA Dominance -/

section OFDMAOptimization

/-- Feasible set of BackCom reflection coefficient vectors `η : Fin sys.M → ℝ` subject to box
constraints `0 ≤ η_m ≤ 1` and per-subcarrier downlink interference thresholds `τ_k`. -/
def ofdmaFeasibleSet (sys : OFDMABackComSystem) (τ : Fin sys.K → ℝ) :
    Set (Fin sys.M → ℝ) :=
  {η | (∀ m, 0 ≤ η m ∧ η m ≤ 1) ∧
    ∀ k, ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2 ≤ τ k}

lemma ofdmaFeasibleSet_def (sys : OFDMABackComSystem) (τ : Fin sys.K → ℝ) :
    ofdmaFeasibleSet sys τ =
      {η | (∀ m, 0 ≤ η m ∧ η m ≤ 1) ∧
        ∀ k, ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2 ≤ τ k} :=
  rfl

/-- The feasible set `ofdmaFeasibleSet sys τ` is convex over `ℝ`. -/
theorem convex_ofdmaFeasibleSet (sys : OFDMABackComSystem) (τ : Fin sys.K → ℝ) :
    Convex ℝ (ofdmaFeasibleSet sys τ) := by
  intro η₁ hη₁ η₂ hη₂ a b ha hb hab
  refine ⟨fun m ↦ ⟨?_, ?_⟩, fun k ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hη₁.1 m).1) (mul_nonneg hb (hη₂.1 m).1)
  · have h1 : a * η₁ m ≤ a * 1 := mul_le_mul_of_nonneg_left (hη₁.1 m).2 ha
    have h2 : b * η₂ m ≤ b * 1 := mul_le_mul_of_nonneg_left (hη₂.1 m).2 hb
    change a * η₁ m + b * η₂ m ≤ 1
    linarith
  · have hsum :
        (∑ m : Fin sys.M, (a * η₁ m + b * η₂ m) *
          ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) =
        a * (∑ m : Fin sys.M, η₁ m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) +
          b * (∑ m : Fin sys.M, η₂ m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    change ∑ m : Fin sys.M, (a * η₁ m + b * η₂ m) *
      ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2 ≤ τ k
    rw [hsum]
    have h1 : a * (∑ m : Fin sys.M, η₁ m *
        ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) ≤ a * τ k :=
      mul_le_mul_of_nonneg_left (hη₁.2 k) ha
    have h2 : b * (∑ m : Fin sys.M, η₂ m *
        ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) ≤ b * τ k :=
      mul_le_mul_of_nonneg_left (hη₂.2 k) hb
    calc a * (∑ m : Fin sys.M, η₁ m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) +
          b * (∑ m : Fin sys.M, η₂ m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2)
        ≤ a * τ k + b * τ k := add_le_add h1 h2
      _ = (a + b) * τ k := by ring
      _ = τ k := by rw [hab, one_mul]

/-- The feasible set `ofdmaFeasibleSet sys τ` is compact. -/
theorem isCompact_ofdmaFeasibleSet (sys : OFDMABackComSystem) (τ : Fin sys.K → ℝ) :
    IsCompact (ofdmaFeasibleSet sys τ) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin sys.M ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : ofdmaFeasibleSet sys τ ⊆
      Set.pi Set.univ fun _ : Fin sys.M ↦ Set.Icc (0 : ℝ) 1 := by
    intro η hη m _
    exact hη.1 m
  have hclosed : IsClosed (ofdmaFeasibleSet sys τ) := by
    have heq : ofdmaFeasibleSet sys τ =
        (⋂ m : Fin sys.M, (fun η : Fin sys.M → ℝ ↦ η m) ⁻¹' Set.Icc 0 1) ∩
          (⋂ k : Fin sys.K, (fun η : Fin sys.M → ℝ ↦
            ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 * ‖sys.fwdChannel m k‖ ^ 2) ⁻¹'
              Set.Iic (τ k)) := by
      ext η
      simp [ofdmaFeasibleSet_def, Set.mem_Icc, Set.mem_Iic]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun m ↦ isClosed_Icc.preimage (continuous_apply m))
      (isClosed_iInter fun k ↦ isClosed_Iic.preimage ?_)
    fun_prop
  exact hbox.of_isClosed_subset hclosed hsub

private def ofdmaCovMatrix (sys : OFDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) : Matrix (Fin sys.K) (Fin sys.K) ℂ :=
  1 + ∑ m : Fin sys.M, (η m : ℂ) •
    Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m))

private lemma ofdmaCovMatrix_posDef (sys : OFDMABackComSystem) {η : Fin sys.M → ℝ}
    (hη : ∀ m, 0 ≤ η m) (x : Fin sys.K → ℂ) :
    (ofdmaCovMatrix sys η x).PosDef :=
  Matrix.PosDef.one_add_sum_smul_vecMulVec hη _

private lemma ofdmaCovMatrix_affine (sys : OFDMABackComSystem) (η₁ η₂ : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) {a b : ℝ} (hab : a + b = 1) :
    ofdmaCovMatrix sys (a • η₁ + b • η₂) x =
      a • ofdmaCovMatrix sys η₁ x + b • ofdmaCovMatrix sys η₂ x := by
  simp only [ofdmaCovMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add]
  have h1 : (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) =
      a • (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) +
        b • (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) := by
    rw [← add_smul, hab, one_smul]
  rw [Finset.smul_sum, Finset.smul_sum]
  calc (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) +
        ∑ m : Fin sys.M, ((a * η₁ m + b * η₂ m : ℝ) : ℂ) •
          Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
            (star (ofdmaEffectiveChannelCol sys x m))
      = (a • (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) +
          b • (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ)) +
          ∑ m : Fin sys.M,
            (((a : ℂ) * (η₁ m : ℂ)) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
                (star (ofdmaEffectiveChannelCol sys x m)) +
              ((b : ℂ) * (η₂ m : ℂ)) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
                (star (ofdmaEffectiveChannelCol sys x m))) := by
        conv_lhs => rw [h1]
        rw [add_left_cancel_iff]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, add_smul]
    _ = (a • (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) +
          ∑ m : Fin sys.M, a • ((η₁ m : ℂ) •
            Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
              (star (ofdmaEffectiveChannelCol sys x m)))) +
          (b • (1 : Matrix (Fin sys.K) (Fin sys.K) ℂ) +
          ∑ m : Fin sys.M, b • ((η₂ m : ℂ) •
            Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
              (star (ofdmaEffectiveChannelCol sys x m)))) := by
        rw [Finset.sum_add_distrib]
        have hsmul : ∀ (r : ℝ) (M : Matrix (Fin sys.K) (Fin sys.K) ℂ),
            (r : ℂ) • M = r • M := fun r M ↦ Complex.coe_smul r M
        simp_rw [← smul_smul, hsmul]
        abel

/-- The OFDMA MAC sum capacity `η ↦ R_{\mathrm{sum}}^{\mathrm{MAC}}(η)` is concave on
`ofdmaFeasibleSet sys τ`. -/
theorem concaveOn_ofdmaMACSumCapacity (sys : OFDMABackComSystem) (τ : Fin sys.K → ℝ)
    (x : Fin sys.K → ℂ) :
    ConcaveOn ℝ (ofdmaFeasibleSet sys τ) (fun η ↦ ofdmaMACSumCapacity sys η x) := by
  refine ⟨convex_ofdmaFeasibleSet sys τ, fun η₁ hη₁ η₂ hη₂ a b ha hb hab ↦ ?_⟩
  have hpd1 := ofdmaCovMatrix_posDef sys (fun m ↦ (hη₁.1 m).1) x
  have hpd2 := ofdmaCovMatrix_posDef sys (fun m ↦ (hη₂.1 m).1) x
  have hconc := Matrix.log_det_re_convex_combination_ge hpd1 hpd2 ha hb hab
  rw [← ofdmaCovMatrix_affine sys η₁ η₂ x hab] at hconc
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hdiv := mul_le_mul_of_nonneg_left hconc hlog2
  change (Real.log 2)⁻¹ * (a * Real.log (ofdmaCovMatrix sys η₁ x).det.re +
      b * Real.log (ofdmaCovMatrix sys η₂ x).det.re) ≤
    (Real.log 2)⁻¹ * Real.log (ofdmaCovMatrix sys (a • η₁ + b • η₂) x).det.re at hdiv
  change a * (Real.log (ofdmaCovMatrix sys η₁ x).det.re / Real.log 2) +
      b * (Real.log (ofdmaCovMatrix sys η₂ x).det.re / Real.log 2) ≤
    Real.log (ofdmaCovMatrix sys (a • η₁ + b • η₂) x).det.re / Real.log 2
  rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  linarith

/-- Attainment of the global maximum of the OFDMA MAC sum capacity over `ofdmaFeasibleSet sys τ`
whenever the interference thresholds `τ_k` are nonnegative. -/
theorem exists_isMaxOn_ofdmaMACSumCapacity (sys : OFDMABackComSystem) (τ : Fin sys.K → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (x : Fin sys.K → ℂ) :
    ∃ ηStar ∈ ofdmaFeasibleSet sys τ,
      IsMaxOn (fun η ↦ ofdmaMACSumCapacity sys η x) (ofdmaFeasibleSet sys τ) ηStar := by
  have hne : (ofdmaFeasibleSet sys τ).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun k ↦ by
    simpa using hτ k⟩
  have hcont : ContinuousOn (fun η ↦ ofdmaMACSumCapacity sys η x) (ofdmaFeasibleSet sys τ) := by
    intro η hη
    have hpd := ofdmaCovMatrix_posDef sys (fun m ↦ (hη.1 m).1) x
    have hdet_pos : 0 < (ofdmaCovMatrix sys η x).det.re := by
      have h0 := hpd.det_pos
      rcases Complex.nonneg_iff.mp h0.le with ⟨hre, him⟩
      exact lt_of_le_of_ne hre fun h0re ↦ h0.ne' (Complex.ext h0re.symm him.symm)
    have hmat_cont : Continuous (fun η' : Fin sys.M → ℝ ↦ ofdmaCovMatrix sys η' x) := by
      dsimp only [ofdmaCovMatrix]
      fun_prop
    have hdet_cont : Continuous (fun η' : Fin sys.M → ℝ ↦ (ofdmaCovMatrix sys η' x).det.re) :=
      Complex.continuous_re.comp hmat_cont.matrix_det
    have hlog_cont : ContinuousAt
        (fun η' : Fin sys.M → ℝ ↦ Real.log (ofdmaCovMatrix sys η' x).det.re) η :=
      (Real.continuousAt_log hdet_pos.ne').comp
        (f := fun η' : Fin sys.M → ℝ ↦ (ofdmaCovMatrix sys η' x).det.re)
        hdet_cont.continuousAt
    have hlogb_cont : ContinuousAt (fun η' ↦ ofdmaMACSumCapacity sys η' x) η := by
      simpa only [ofdmaMACSumCapacity_def, ofdmaCovMatrix, Real.logb] using
        hlog_cont.div_const (Real.log 2)
    exact hlogb_cont.continuousWithinAt
  exact (isCompact_ofdmaFeasibleSet sys τ).exists_isMaxOn hne hcont

/-- Time-division OMA uplink sum rate `∑ m, θ_m \log_2 \det(I_K + η_m h̄_m h̄_m^H)` for
time-slot sharing weights `θ : Fin sys.M → ℝ`. -/
def ofdmaOMASumRate (sys : OFDMABackComSystem) (η θ : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) : ℝ :=
  ∑ m : Fin sys.M, θ m * Real.logb 2
    (1 + (η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m))).det.re

lemma ofdmaOMASumRate_def (sys : OFDMABackComSystem) (η θ : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) :
    ofdmaOMASumRate sys η θ x =
      ∑ m : Fin sys.M, θ m * Real.logb 2
        (1 + (η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
          (star (ofdmaEffectiveChannelCol sys x m))).det.re :=
  rfl

/-- **OFDMA-NOMA vs. OFDMA-OMA Dominance Theorem**: for any nonnegative reflection coefficients `η`
and any time-division weights `θ` satisfying `0 ≤ θ_m` and `∑ m, θ_m ≤ 1`, the OFDMA-NOMA MAC sum
capacity dominates the OFDMA-OMA sum rate. -/
theorem ofdmaOMASumRate_le_ofdmaMACSumCapacity (sys : OFDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m)
    {θ : Fin sys.M → ℝ} (hθ : ∀ m, 0 ≤ θ m) (hθ_sum : ∑ m : Fin sys.M, θ m ≤ 1)
    (x : Fin sys.K → ℂ) :
    ofdmaOMASumRate sys η θ x ≤ ofdmaMACSumCapacity sys η x := by
  let B : Fin sys.M → Matrix (Fin sys.K) (Fin sys.K) ℂ := fun m ↦
    (η m : ℂ) • Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
      (star (ofdmaEffectiveChannelCol sys x m))
  have hB : ∀ m, (B m).PosSemidef := posSemidef_eta_smul_outer sys hη x
  have hle := Matrix.sum_smul_log_det_re_one_add_le hθ hθ_sum hB
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hdiv := mul_le_mul_of_nonneg_left hle hlog2
  rw [Finset.mul_sum] at hdiv
  simp only [ofdmaOMASumRate_def, ofdmaMACSumCapacity_def, Real.logb, div_eq_inv_mul]
  refine le_trans (Finset.sum_le_sum fun m _ ↦ le_of_eq ?_) hdiv
  change θ m * ((Real.log 2)⁻¹ * Real.log (1 + (η m : ℂ) •
      Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
        (star (ofdmaEffectiveChannelCol sys x m))).det.re) =
    (Real.log 2)⁻¹ * (θ m * Real.log (1 + (η m : ℂ) •
      Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
        (star (ofdmaEffectiveChannelCol sys x m))).det.re)
  ring

/-- **Monotonicity of OFDMA MAC sum capacity in reflection coefficients**: if `0 ≤ η₁ m ≤ η₂ m`
for every BackCom device `m`, then `R_{\mathrm{sum}}^{\mathrm{MAC}}(η₁) ≤
R_{\mathrm{sum}}^{\mathrm{MAC}}(η₂)`. -/
theorem ofdmaMACSumCapacity_mono_reflection (sys : OFDMABackComSystem)
    {η₁ η₂ : Fin sys.M → ℝ} (hη₁ : ∀ m, 0 ≤ η₁ m) (hle : ∀ m, η₁ m ≤ η₂ m)
    (x : Fin sys.K → ℂ) :
    ofdmaMACSumCapacity sys η₁ x ≤ ofdmaMACSumCapacity sys η₂ x := by
  have hpd1 : (ofdmaCovMatrix sys η₁ x).PosDef := ofdmaCovMatrix_posDef sys hη₁ x
  have hsub_eq :
      ofdmaCovMatrix sys η₂ x - ofdmaCovMatrix sys η₁ x =
        ∑ m : Fin sys.M, ((η₂ m - η₁ m : ℝ) : ℂ) •
          Matrix.vecMulVec (ofdmaEffectiveChannelCol sys x m)
            (star (ofdmaEffectiveChannelCol sys x m)) := by
    simp only [ofdmaCovMatrix, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_smul, Complex.ofReal_sub]
  have hsub_psd : (ofdmaCovMatrix sys η₂ x - ofdmaCovMatrix sys η₁ x).PosSemidef := by
    rw [hsub_eq]
    exact Matrix.posSemidef_sum Finset.univ fun m _ ↦
      posSemidef_eta_smul_outer sys (fun m' ↦ sub_nonneg.mpr (hle m')) x m
  have hlog := Matrix.PosDef.log_re_det_le_of_sub_posSemidef hpd1 hsub_psd
  simp only [ofdmaMACSumCapacity_def, Real.logb]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le

/-- **Monotonicity of subcarrier-normalized OFDMA sum rate in reflection coefficients**:
if `0 ≤ η₁ m ≤ η₂ m` for every BackCom device `m`, then
`R_{\mathrm{sum}}^{\mathrm{MAC}}(η₁) / K ≤ R_{\mathrm{sum}}^{\mathrm{MAC}}(η₂) / K`. -/
theorem ofdmaNormalizedSumRate_mono_reflection (sys : OFDMABackComSystem)
    {η₁ η₂ : Fin sys.M → ℝ} (hη₁ : ∀ m, 0 ≤ η₁ m) (hle : ∀ m, η₁ m ≤ η₂ m)
    (x : Fin sys.K → ℂ) :
    ofdmaNormalizedSumRate sys η₁ x ≤ ofdmaNormalizedSumRate sys η₂ x := by
  rw [ofdmaNormalizedSumRate_def, ofdmaNormalizedSumRate_def]
  exact div_le_div_of_nonneg_right
    (ofdmaMACSumCapacity_mono_reflection sys hη₁ hle x) (Nat.cast_nonneg sys.K)

/-- Replace the residual full-duplex self-interference factor `α` of an `OFDMABackComSystem` with
a new factor `α ∈ [0, 1]`, keeping all dimensions, power, noise variance, and channel gains
unchanged. -/
@[reducible] def OFDMABackComSystem.withSIFactor (sys : OFDMABackComSystem) (α : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) : OFDMABackComSystem :=
  { sys with siFactor := α, siFactor_nonneg := h0, siFactor_le_one := h1 }

lemma OFDMABackComSystem.withSIFactor_def (sys : OFDMABackComSystem) (α : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    sys.withSIFactor α h0 h1 =
      { sys with siFactor := α, siFactor_nonneg := h0, siFactor_le_one := h1 } :=
  rfl

/-- **Anti-monotonicity of OFDMA MAC sum capacity in the self-interference factor `α`**:
increasing the residual self-interference factor from `sys.siFactor` to `α₂` degrades (never
increases) the uplink BackCom MAC sum capacity `R_{\mathrm{sum}}^{\mathrm{MAC}}`. -/
theorem ofdmaMACSumCapacity_anti_siFactor (sys : OFDMABackComSystem)
    {α₂ : ℝ} (hα : sys.siFactor ≤ α₂) (hα0 : 0 ≤ α₂) (hα1 : α₂ ≤ 1)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (x : Fin sys.K → ℂ) :
    ofdmaMACSumCapacity (sys.withSIFactor α₂ hα0 hα1) η x ≤
      ofdmaMACSumCapacity sys η x := by
  let sys₂ : OFDMABackComSystem := sys.withSIFactor α₂ hα0 hα1
  let U : Matrix (Fin sys.K) (Fin sys.M) ℂ :=
    Matrix.of fun k m ↦
      ((Real.sqrt sys.power : ℝ) : ℂ) * x k * (sys.bwdChannel m k * sys.fwdChannel m k)
  let Dsqrt : Matrix (Fin sys.M) (Fin sys.M) ℂ :=
    Matrix.diagonal fun m ↦ ((Real.sqrt (η m) : ℝ) : ℂ)
  let B : Matrix (Fin sys.K) (Fin sys.M) ℂ := U * Dsqrt
  have hW1_eff : ofdmaEffectiveChannelMatrix sys x = ofdmaWhiteningMatrix sys * U := by
    ext k m
    rw [ofdmaEffectiveChannelMatrix_def, ofdmaWhiteningMatrix_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      ofdmaWhitenedChannelMatrix_apply, ofdmaWhitenedSubcarrierVec_apply, star_mul, RCLike.star_def,
      Complex.conj_ofReal, Complex.conj_conj, Matrix.of_apply, U]
    rw [Finset.sum_eq_single k]
    · simp
      ring
    · intro k' _ hk'
      simp [hk'.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hW2_eff : ofdmaEffectiveChannelMatrix sys₂ x = ofdmaWhiteningMatrix sys₂ * U := by
    ext k m
    rw [ofdmaEffectiveChannelMatrix_def, ofdmaWhiteningMatrix_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      ofdmaWhitenedChannelMatrix_apply, ofdmaWhitenedSubcarrierVec_apply, star_mul, RCLike.star_def,
      Complex.conj_ofReal, Complex.conj_conj, Matrix.of_apply, U, sys₂,
      OFDMABackComSystem.withSIFactor]
    rw [Finset.sum_eq_single k]
    · simp
      ring
    · intro k' _ hk'
      simp [hk'.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hDsqrt_sq : Dsqrt * Dsqrtᴴ = Matrix.diagonal fun m ↦ (η m : ℂ) := by
    simp only [Dsqrt, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Pi.star_apply,
      RCLike.star_def, Complex.conj_ofReal]
    refine congrArg Matrix.diagonal (funext fun m ↦ ?_)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hη m)]
  have hGram1 :
      ofdmaEffectiveChannelMatrix sys x * Matrix.diagonal (fun m ↦ (η m : ℂ)) *
          (ofdmaEffectiveChannelMatrix sys x)ᴴ =
        (ofdmaWhiteningMatrix sys * B) * (ofdmaWhiteningMatrix sys * B)ᴴ := by
    rw [← hDsqrt_sq, hW1_eff]
    simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hGram2 :
      ofdmaEffectiveChannelMatrix sys₂ x * Matrix.diagonal (fun m ↦ (η m : ℂ)) *
          (ofdmaEffectiveChannelMatrix sys₂ x)ᴴ =
        (ofdmaWhiteningMatrix sys₂ * B) * (ofdmaWhiteningMatrix sys₂ * B)ᴴ := by
    rw [← hDsqrt_sq, hW2_eff]
    simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hdet1 :
      (1 + ofdmaEffectiveChannelMatrix sys x * Matrix.diagonal (fun m ↦ (η m : ℂ)) *
          (ofdmaEffectiveChannelMatrix sys x)ᴴ).det =
        (1 + Bᴴ * ((ofdmaWhiteningMatrix sys)ᴴ * ofdmaWhiteningMatrix sys) * B).det := by
    rw [hGram1, Matrix.det_one_add_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hdet2 :
      (1 + ofdmaEffectiveChannelMatrix sys₂ x * Matrix.diagonal (fun m ↦ (η m : ℂ)) *
          (ofdmaEffectiveChannelMatrix sys₂ x)ᴴ).det =
        (1 + Bᴴ * ((ofdmaWhiteningMatrix sys₂)ᴴ * ofdmaWhiteningMatrix sys₂) * B).det := by
    rw [hGram2, Matrix.det_one_add_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hW1_sq :
      (ofdmaWhiteningMatrix sys)ᴴ * ofdmaWhiteningMatrix sys =
        Matrix.diagonal fun k ↦ (((ofdmaSubcarrierNoiseVar sys k)⁻¹ : ℝ) : ℂ) := by
    rw [ofdmaWhiteningMatrix_def, Matrix.diagonal_conjTranspose]
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
    rw [← Complex.ofReal_mul, ← sq, ofdmaWhiteningScale_sq]
  have hW2_sq :
      (ofdmaWhiteningMatrix sys₂)ᴴ * ofdmaWhiteningMatrix sys₂ =
        Matrix.diagonal fun k ↦ (((ofdmaSubcarrierNoiseVar sys₂ k)⁻¹ : ℝ) : ℂ) := by
    rw [ofdmaWhiteningMatrix_def, Matrix.diagonal_conjTranspose]
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
    rw [← Complex.ofReal_mul, ← sq, ofdmaWhiteningScale_sq]
  let W1sq : Matrix (Fin sys.K) (Fin sys.K) ℂ :=
    (ofdmaWhiteningMatrix sys)ᴴ * ofdmaWhiteningMatrix sys
  let W2sq : Matrix (Fin sys.K) (Fin sys.K) ℂ :=
    (ofdmaWhiteningMatrix sys₂)ᴴ * ofdmaWhiteningMatrix sys₂
  have hsub_diag :
      W1sq - W2sq =
        Matrix.diagonal fun k ↦
          (((ofdmaSubcarrierNoiseVar sys k)⁻¹ - (ofdmaSubcarrierNoiseVar sys₂ k)⁻¹ : ℝ) : ℂ) := by
    ext i j
    simp only [W1sq, W2sq, hW1_sq, hW2_sq, Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [Complex.ofReal_sub]
    · simp
  have hdiag_psd : (W1sq - W2sq).PosSemidef := by
    rw [hsub_diag, Matrix.posSemidef_diagonal_iff]
    intro k
    have hvar_le : ofdmaSubcarrierNoiseVar sys k ≤ ofdmaSubcarrierNoiseVar sys₂ k := by
      simp only [ofdmaSubcarrierNoiseVar_def, sys₂, OFDMABackComSystem.withSIFactor]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα sys.power_pos.le)
          (sq_nonneg _)) _
    have hinv_le : (ofdmaSubcarrierNoiseVar sys₂ k)⁻¹ ≤ (ofdmaSubcarrierNoiseVar sys k)⁻¹ :=
      inv_anti₀ (ofdmaSubcarrierNoiseVar_pos sys k) hvar_le
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hinv_le)
  have hsub_psd :
      ((1 + Bᴴ * W1sq * B) - (1 + Bᴴ * W2sq * B)).PosSemidef := by
    have hdiff :
        (1 + Bᴴ * W1sq * B) - (1 + Bᴴ * W2sq * B) = Bᴴ * (W1sq - W2sq) * B := by
      rw [add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact hdiag_psd.conjTranspose_mul_mul_same B
  have hpd2 : (1 + Bᴴ * W2sq * B).PosDef := by
    have hcomm : 1 + Bᴴ * W2sq * B = 1 + (ofdmaWhiteningMatrix sys₂ * B)ᴴ *
        (ofdmaWhiteningMatrix sys₂ * B) := by
      simp only [W2sq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hcomm]
    exact Matrix.PosDef.one_add_conjTranspose_mul_self _
  have hlog := Matrix.PosDef.log_re_det_le_of_sub_posSemidef hpd2 hsub_psd
  rw [ofdmaMACSumCapacity_eq_logb_det_re_one_add_mul,
    ofdmaMACSumCapacity_eq_logb_det_re_one_add_mul]
  change Real.logb 2 (1 + ofdmaEffectiveChannelMatrix sys₂ x *
      Matrix.diagonal (fun m ↦ (η m : ℂ)) * (ofdmaEffectiveChannelMatrix sys₂ x)ᴴ).det.re ≤
    Real.logb 2 (1 + ofdmaEffectiveChannelMatrix sys x *
      Matrix.diagonal (fun m ↦ (η m : ℂ)) * (ofdmaEffectiveChannelMatrix sys x)ᴴ).det.re
  rw [hdet1, hdet2]
  simp only [Real.logb]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le

/-- **Anti-monotonicity of subcarrier-normalized OFDMA sum rate in the self-interference factor
`α`**: increasing the residual self-interference factor from `sys.siFactor` to `α₂` degrades
(never increases) `R_{\mathrm{sum}}^{\mathrm{MAC}} / K`. -/
theorem ofdmaNormalizedSumRate_anti_siFactor (sys : OFDMABackComSystem)
    {α₂ : ℝ} (hα : sys.siFactor ≤ α₂) (hα0 : 0 ≤ α₂) (hα1 : α₂ ≤ 1)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (x : Fin sys.K → ℂ) :
    ofdmaNormalizedSumRate (sys.withSIFactor α₂ hα0 hα1) η x ≤
      ofdmaNormalizedSumRate sys η x := by
  rw [ofdmaNormalizedSumRate_def, ofdmaNormalizedSumRate_def]
  change ofdmaMACSumCapacity (sys.withSIFactor α₂ hα0 hα1) η x / sys.K ≤
    ofdmaMACSumCapacity sys η x / sys.K
  exact div_le_div_of_nonneg_right
    (ofdmaMACSumCapacity_anti_siFactor sys hα hα0 hα1 hη x) (Nat.cast_nonneg sys.K)

end OFDMAOptimization

end Papers.arxiv_2105_14830
