module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iméne Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# RIS System Model with Quantized Phase Errors

This module formalizes the system model, channel statistics, instantaneous SNR, and average BPSK
bit error rate (BER) from Section 2 of Trigui, Agbogla, Benjillali, Ajib, and Zhu,
*Bit Error Rate Analysis for Reconfigurable Intelligent Surfaces with Phase Errors*
(`arXiv:2101.03162v1`), in Lean with standard axioms.

## Main definitions

* `Papers.«arxiv-2101.03162».rayleighUnitPDFReal` and
  `Papers.«arxiv-2101.03162».rayleighUnitMeasure` — the unit-second-moment Rayleigh fading law
  with density $2 x \mathrm{e}^{-x^2}$ on $(0, \infty)$.
* `Papers.«arxiv-2101.03162».phaseErrorMeasure` — the uniform phase quantization error law on
  $(-\pi / L, \pi / L]$.
* `Papers.«arxiv-2101.03162».IsRISPhaseErrorChannel` — typeclass packaging mutual independence
  and marginal distributions of the $N$ incident channel amplitudes $h_i$, reflected channel
  amplitudes $g_i$, and phase quantization errors $\theta_i^{\mathcal{E}}$.
* `Papers.«arxiv-2101.03162».canonicalRISMeasure`,
  `Papers.«arxiv-2101.03162».canonicalChannelH`, `Papers.«arxiv-2101.03162».canonicalChannelG`,
  `Papers.«arxiv-2101.03162».canonicalPhaseErr` — canonical product probability space
  instantiating `IsRISPhaseErrorChannel` for arbitrary $N \in \mathbb{N}$ and $L > 0$.
* `Papers.«arxiv-2101.03162».receivedSignal`, `Papers.«arxiv-2101.03162».phaseError`,
  `Papers.«arxiv-2101.03162».phaseCosine`, `Papers.«arxiv-2101.03162».elementGain`,
  `Papers.«arxiv-2101.03162».combinedAmplitude`, `Papers.«arxiv-2101.03162».instSNR`,
  `Papers.«arxiv-2101.03162».sqrtSNR`, `Papers.«arxiv-2101.03162».avgBER` — the baseband
  received signal, phase error, per-element effective gain, combined amplitude, instantaneous SNR,
  and average BPSK BER.

## Source correspondence

Formalizes Section 2 of `RIS_TWCL.tex` (`arXiv:2101.03162v1`):
* Complex baseband received signal and phase error model (`receivedSignal`, `phaseError`);
* Real-part reduction for BPSK signaling (`receivedSignal_re_eq`);
* Instantaneous SNR (`instSNR`) and average BPSK BER over fading and phase noise (`avgBER`);
* Equivalence between the BPSK error probability under centered real AWGN of variance
  $(2\rho)^{-1}$ and `avgBER` (`bpskErrorProb_eq_avgBER`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2101_03162

/-! ### Unit-second-moment Rayleigh fading law -/

/-- Real-valued probability density function of the unit-second-moment Rayleigh fading law,
equal to `2 * x * Real.exp (-x ^ 2)` for `0 < x` and `0` for `x ≤ 0`. -/
def rayleighUnitPDFReal (x : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal 2 1 x

/-- Unit-second-moment Rayleigh fading probability measure on `ℝ`. -/
def rayleighUnitMeasure : Measure ℝ :=
  TauCeti.Probability.weibullMeasure 2 1

/-- Defining equation for `rayleighUnitPDFReal`. -/
theorem rayleighUnitPDFReal_def (x : ℝ) :
    rayleighUnitPDFReal x = TauCeti.Probability.weibullPDFReal 2 1 x :=
  by rfl

/-- Defining equation for `rayleighUnitMeasure`. -/
theorem rayleighUnitMeasure_def :
    rayleighUnitMeasure = TauCeti.Probability.weibullMeasure 2 1 :=
  by rfl

/-- On the positive half-line, `rayleighUnitPDFReal x` equals `2 * x * Real.exp (-x ^ 2)`. -/
@[simp]
theorem rayleighUnitPDFReal_of_pos {x : ℝ} (hx : 0 < x) :
    rayleighUnitPDFReal x = 2 * x * Real.exp (-x ^ 2) := by
  rw [rayleighUnitPDFReal_def, TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos hx]
  norm_num

/-- On the nonpositive half-line, `rayleighUnitPDFReal x` vanishes. -/
@[simp]
theorem rayleighUnitPDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    rayleighUnitPDFReal x = 0 :=
  TauCeti.Probability.weibullPDFReal_of_nonpos hx 2 1

/-- The unit-second-moment Rayleigh density is nonnegative everywhere. -/
theorem rayleighUnitPDFReal_nonneg (x : ℝ) : 0 ≤ rayleighUnitPDFReal x :=
  TauCeti.Probability.weibullPDFReal_nonneg 2 1 x

/-- The unit-second-moment Rayleigh density is Borel measurable. -/
@[fun_prop]
theorem measurable_rayleighUnitPDFReal : Measurable rayleighUnitPDFReal :=
  TauCeti.Probability.measurable_weibullPDFReal 2 1

/-- The unit-second-moment Rayleigh measure is a probability measure. -/
instance instIsProbabilityMeasureRayleighUnitMeasure :
    IsProbabilityMeasure rayleighUnitMeasure :=
  TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos one_pos

/-- The unit-second-moment Rayleigh measure assigns zero mass to the nonpositive half-line. -/
@[simp]
theorem rayleighUnitMeasure_Iic_zero : rayleighUnitMeasure (Set.Iic 0) = 0 :=
  TauCeti.Probability.weibullMeasure_Iic_zero 2 1

/-- A random variable with the unit-second-moment Rayleigh law is almost surely positive. -/
theorem ae_pos_rayleighUnitMeasure : ∀ᵐ x ∂rayleighUnitMeasure, 0 < x :=
  TauCeti.Probability.ae_pos_weibullMeasure 2 1

/-- A function is integrable against `rayleighUnitMeasure` iff its product with
`rayleighUnitPDFReal` is Lebesgue integrable. -/
theorem integrable_rayleighUnitMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} :
    Integrable f rayleighUnitMeasure ↔ Integrable (fun x ↦ rayleighUnitPDFReal x • f x) :=
  TauCeti.Probability.integrable_weibullMeasure_iff 2 1

/-- Integration against `rayleighUnitMeasure` transfers to Lebesgue integration weighted by
`rayleighUnitPDFReal`. -/
theorem integral_rayleighUnitMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x, f x ∂rayleighUnitMeasure = ∫ x, rayleighUnitPDFReal x • f x :=
  TauCeti.Probability.integral_weibullMeasure_eq 2 1 f

/-- Integration against `rayleighUnitMeasure` transfers to a set integral over `(0, ∞)` with
weight `2 * x * Real.exp (-x ^ 2)`. -/
theorem integral_rayleighUnitMeasure_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x, f x ∂rayleighUnitMeasure =
      ∫ x in Set.Ioi 0, (2 * x * Real.exp (-x ^ 2)) • f x := by
  rw [integral_rayleighUnitMeasure_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [rayleighUnitPDFReal_of_pos hx]
  · intro x hx
    rw [rayleighUnitPDFReal_of_nonpos (not_lt.mp hx), zero_smul]

/-- The unit-second-moment Rayleigh law coincides with the two-degree chi law of scale
`Real.sqrt (1 / 2)`. -/
theorem rayleighUnitMeasure_eq_chiMeasure :
    rayleighUnitMeasure = TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2)) := by
  rw [rayleighUnitMeasure_def, TauCeti.Probability.weibullMeasure_def,
    TauCeti.Probability.chiMeasure_eq_withDensity two_pos]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : 0 < x
  · have hs : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)
    have hs2 : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    rw [TauCeti.Probability.weibullPDF_of_pos two_pos one_pos hx,
      TauCeti.Probability.chiPDF_of_pos two_pos hs hx]
    congr 1
    have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
    have hsub1 : (1 : ℝ) - 1 = 0 := by norm_num
    have hsub2 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hdiv, hsub1, hsub2, Real.rpow_zero, Real.Gamma_one, Real.rpow_one, Real.rpow_one,
      Real.rpow_two, div_one, div_one, div_one, one_mul, div_pow, hs2]
    field_simp
    rw [hs2]
    ring
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [TauCeti.Probability.weibullPDF_of_nonpos hx' 2 1,
      TauCeti.Probability.chiPDF_of_nonpos hx']

/-! ### Uniform phase quantization error law -/

/-- Uniform probability measure on `(-Real.pi / L, Real.pi / L]` modeling the phase quantization
error of an `L`-level uniform phase quantizer. -/
def phaseErrorMeasure (L : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)

/-- Defining equation for `phaseErrorMeasure`. -/
theorem phaseErrorMeasure_def (L : ℝ) :
    phaseErrorMeasure L = TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L) :=
  by rfl

private lemma neg_pi_div_lt_pi_div {L : ℝ} (hL : 0 < L) : -Real.pi / L < Real.pi / L :=
  div_lt_div_of_pos_right (neg_lt_self Real.pi_pos) hL

/-- For a nonpositive quantization level parameter `L ≤ 0`, `phaseErrorMeasure L` is the zero
measure. -/
@[simp]
theorem phaseErrorMeasure_of_nonpos {L : ℝ} (hL : L ≤ 0) :
    phaseErrorMeasure L = 0 := by
  rw [phaseErrorMeasure_def]
  refine TauCeti.Probability.uniformMeasure_eq_zero_of_le ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right (neg_le_self Real.pi_pos.le) (inv_nonpos.mpr hL)

/-- For `0 < L`, `phaseErrorMeasure L` is a probability measure. -/
theorem isProbabilityMeasure_phaseErrorMeasure {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (phaseErrorMeasure L) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (neg_pi_div_lt_pi_div hL)

/-- For `0 < L`, a phase error drawn from `phaseErrorMeasure L` lies almost surely in
`(-Real.pi / L, Real.pi / L]`. -/
theorem ae_mem_Ioc_phaseErrorMeasure {L : ℝ} (hL : 0 < L) :
    ∀ᵐ θ ∂phaseErrorMeasure L, θ ∈ Set.Ioc (-Real.pi / L) (Real.pi / L) := by
  have hlt := neg_pi_div_lt_pi_div hL
  exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure

/-- For `0 < L`, a phase error drawn from `phaseErrorMeasure L` has absolute value at most
`Real.pi / L` almost surely. -/
theorem ae_abs_le_phaseErrorMeasure {L : ℝ} (hL : 0 < L) :
    ∀ᵐ θ ∂phaseErrorMeasure L, |θ| ≤ Real.pi / L := by
  filter_upwards [ae_mem_Ioc_phaseErrorMeasure hL] with θ hθ
  have h1 : -(Real.pi / L) ≤ θ := by
    rw [← neg_div]
    exact hθ.1.le
  exact abs_le.mpr ⟨h1, hθ.2⟩

/-- Integration against `phaseErrorMeasure L` for `0 < L` equals the normalized interval
integral over `(-Real.pi / L)..(Real.pi / L)`. -/
theorem integral_phaseErrorMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (f : ℝ → E) :
    ∫ θ, f θ ∂phaseErrorMeasure L =
      (L / (2 * Real.pi)) • ∫ θ in (-Real.pi / L)..(Real.pi / L), f θ := by
  have hlen : (Real.pi / L - -Real.pi / L)⁻¹ = L / (2 * Real.pi) := by
    field_simp
    ring
  rw [phaseErrorMeasure_def,
    TauCeti.Probability.integral_uniformMeasure (neg_pi_div_lt_pi_div hL).le f, hlen]

/-! ### Channel model typeclass and independence properties -/

/-- Typeclass asserting that `(h, g, θ)` forms an `N`-element RIS fading and phase-error channel
under probability measure `P` with `L`-level quantization: all `3 * N` random variables are
mutually independent, `h i` and `g i` follow `rayleighUnitMeasure`, and `θ i` follows
`phaseErrorMeasure L`. -/
class IsRISPhaseErrorChannel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : outParam ℕ} (L : outParam ℝ) (h g θ : outParam (Fin N → Ω → ℝ)) : Prop where
  indep : ProbabilityTheory.iIndepFun
    (fun k : Fin N ⊕ Fin N ⊕ Fin N ↦ Sum.elim h (Sum.elim g θ) k) P
  law_h : ∀ i, ProbabilityTheory.HasLaw (h i) rayleighUnitMeasure P
  law_g : ∀ i, ProbabilityTheory.HasLaw (g i) rayleighUnitMeasure P
  law_theta : ∀ i, ProbabilityTheory.HasLaw (θ i) (phaseErrorMeasure L) P

/-- The ambient measure of an RIS phase-error channel is a probability measure. -/
theorem isProbabilityMeasure_of_channel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θ] :
    IsProbabilityMeasure P :=
  ch.indep.isProbabilityMeasure

/-- Dot-notation accessor for the ambient probability-measure instance of an RIS phase-error
channel. -/
theorem IsRISPhaseErrorChannel.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ}
    (ch : IsRISPhaseErrorChannel P L h g θ) :
    IsProbabilityMeasure P :=
  ch.indep.isProbabilityMeasure

private def elementTripleIdx {N : ℕ} (i : Fin N) : Fin 3 → Fin N ⊕ Fin N ⊕ Fin N
  | ⟨0, _⟩ => Sum.inl i
  | ⟨1, _⟩ => Sum.inr (Sum.inl i)
  | ⟨2, _⟩ => Sum.inr (Sum.inr i)

private lemma injective_elementTripleIdx {N : ℕ} (i : Fin N) :
    Function.Injective (elementTripleIdx i) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [elementTripleIdx] at hab ⊢

/-- For a single RIS element `i`, the three random variables `h i`, `g i`, and `θ i` form a
mutually independent triple. -/
theorem iIndepFun_h_g_theta_element {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ProbabilityTheory.iIndepFun ![h i, g i, θ i] P := by
  have hpre := ch.indep.precomp (injective_elementTripleIdx i)
  refine hpre.congr fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  fin_cases k <;> rfl

/-- For a single RIS element `i`, the incident and reflected amplitudes `h i` and `g i` are
independent. -/
theorem indepFun_h_g_element {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ProbabilityTheory.IndepFun (h i) (g i) P :=
  ch.indep.indepFun (by simp : (Sum.inl i : Fin N ⊕ Fin N ⊕ Fin N) ≠ Sum.inr (Sum.inl i))

/-- For a single RIS element `i`, the incident amplitude `h i` and phase error `θ i` are
independent. -/
theorem indepFun_h_theta_element {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ProbabilityTheory.IndepFun (h i) (θ i) P :=
  ch.indep.indepFun (by simp : (Sum.inl i : Fin N ⊕ Fin N ⊕ Fin N) ≠ Sum.inr (Sum.inr i))

/-- For a single RIS element `i`, the reflected amplitude `g i` and phase error `θ i` are
independent. -/
theorem indepFun_g_theta_element {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ProbabilityTheory.IndepFun (g i) (θ i) P :=
  ch.indep.indepFun
    (by simp : (Sum.inr (Sum.inl i) : Fin N ⊕ Fin N ⊕ Fin N) ≠ Sum.inr (Sum.inr i))

/-- For a single RIS element `i`, the random variables `h i`, `g i`, and `θ i` are pairwise
independent. -/
theorem indepFun_h_g_theta_element {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ProbabilityTheory.IndepFun (h i) (g i) P ∧
      ProbabilityTheory.IndepFun (h i) (θ i) P ∧
      ProbabilityTheory.IndepFun (g i) (θ i) P :=
  ⟨indepFun_h_g_element i, indepFun_h_theta_element i, indepFun_g_theta_element i⟩

private def elementBlock {N : ℕ} (i : Fin N) : Set (Fin N ⊕ Fin N ⊕ Fin N) :=
  {Sum.inl i, Sum.inr (Sum.inl i), Sum.inr (Sum.inr i)}

private lemma disjoint_elementBlock {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Disjoint (elementBlock i) (elementBlock j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [elementBlock, Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
  rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h <;> simp_all

/-- The per-element effective gains `ω ↦ h i ω * g i ω * Real.cos (θ i ω)` are mutually
independent across `i : Fin N`. -/
theorem iIndepFun_elementGain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θ] :
    ProbabilityTheory.iIndepFun (fun i ω ↦ h i ω * g i ω * Real.cos (θ i ω)) P := by
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  let X : Fin N ⊕ Fin N ⊕ Fin N → Ω → ℝ := Sum.elim h (Sum.elim g θ)
  have hX_ae : ∀ k, AEMeasurable (X k) P := by
    rintro (i | i | i)
    · exact (ch.law_h i).aemeasurable
    · exact (ch.law_g i).aemeasurable
    · exact (ch.law_theta i).aemeasurable
  let X' : Fin N ⊕ Fin N ⊕ Fin N → Ω → ℝ := fun k ↦ (hX_ae k).mk (X k)
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hX_ae k).measurable_mk
  have hX_eq : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hX_ae k).ae_eq_mk
  have hX'_indep : ProbabilityTheory.iIndepFun X' P := ch.indep.congr hX_eq
  let Z : Fin N → Ω → ℝ := fun i ω ↦
    X' (Sum.inl i) ω * X' (Sum.inr (Sum.inl i)) ω *
      Real.cos (X' (Sum.inr (Sum.inr i)) ω)
  have hZ_eq : ∀ i, (fun ω ↦ h i ω * g i ω * Real.cos (θ i ω)) =ᵐ[P] Z i := by
    intro i
    filter_upwards [hX_eq (Sum.inl i), hX_eq (Sum.inr (Sum.inl i)),
      hX_eq (Sum.inr (Sum.inr i))] with ω hh hg hθ
    simp only [Z, X, Sum.elim_inl, Sum.elim_inr] at hh hg hθ ⊢
    rw [hh, hg, hθ]
  refine (iIndepFun_congr hZ_eq).mpr ?_
  have hZ_meas_block : ∀ i, Measurable[TauCeti.Probability.blockSigma X' (elementBlock i)]
      (Z i) := by
    intro i
    have hm1 : Measurable[TauCeti.Probability.blockSigma X' (elementBlock i)]
        (X' (Sum.inl i)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (by simp [elementBlock])
    have hm2 : Measurable[TauCeti.Probability.blockSigma X' (elementBlock i)]
        (X' (Sum.inr (Sum.inl i))) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (by simp [elementBlock])
    have hm3 : Measurable[TauCeti.Probability.blockSigma X' (elementBlock i)]
        (X' (Sum.inr (Sum.inr i))) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (by simp [elementBlock])
    exact (hm1.mul hm2).mul (Real.continuous_cos.measurable.comp hm3)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (elementBlock a) (⋃ i ∈ S, elementBlock i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact disjoint_elementBlock (fun hia ↦ ha (hia ▸ hi))
    have hindep_blocks := TauCeti.Probability.indep_blockSigma_of_disjoint hX'_indep hX'_meas hdisj
    have hm_a : MeasurableSet[TauCeti.Probability.blockSigma X' (elementBlock a)]
        (Z a ⁻¹' sets a) :=
      (hZ_meas_block a) (hsets a (Finset.mem_insert_self a S))
    have hm_S : MeasurableSet[TauCeti.Probability.blockSigma X' (⋃ i ∈ S, elementBlock i)]
        (⋂ i ∈ S, Z i ⁻¹' sets i) := by
      refine Finset.measurableSet_biInter S fun i hi ↦ ?_
      have hle : TauCeti.Probability.blockSigma X' (elementBlock i) ≤
          TauCeti.Probability.blockSigma X' (⋃ j ∈ S, elementBlock j) :=
        TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi)
      exact hle _ ((hZ_meas_block i) (hsets i (Finset.mem_insert_of_mem hi)))
    rw [(Indep_iff _ _ _).1 hindep_blocks _ _ hm_a hm_S,
      ih (fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi))]

/-- The per-element effective gains `ω ↦ h i ω * g i ω * Real.cos (θ i ω)` are identically
distributed across all RIS elements `i, j : Fin N`. -/
theorem identDistrib_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (i j : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ProbabilityTheory.IdentDistrib
      (fun ω ↦ h i ω * g i ω * Real.cos (θ i ω))
      (fun ω ↦ h j ω * g j ω * Real.cos (θ j ω)) P P := by
  let μ3 : Fin 3 → Measure ℝ := ![rayleighUnitMeasure, rayleighUnitMeasure, phaseErrorMeasure L]
  have hlaw : ∀ idx : Fin N, ProbabilityTheory.HasLaw
      (fun ω (k : Fin 3) ↦ ![h idx, g idx, θ idx] k ω) (Measure.pi μ3) P := by
    intro idx
    have hae : ∀ k : Fin 3, AEMeasurable (![h idx, g idx, θ idx] k) P := by
      intro k
      fin_cases k
      · exact (ch.law_h idx).aemeasurable
      · exact (ch.law_g idx).aemeasurable
      · exact (ch.law_theta idx).aemeasurable
    refine ⟨AEMeasurable.of_eval hae, ?_⟩
    rw [(iIndepFun_h_g_theta_element idx).map_fun_eq_pi_map hae]
    congr 1
    ext k
    fin_cases k
    · simp [(ch.law_h idx).map_eq, μ3]
    · simp [(ch.law_g idx).map_eq, μ3]
    · simp [(ch.law_theta idx).map_eq, μ3]
  have hid3 : ProbabilityTheory.IdentDistrib
      (fun ω (k : Fin 3) ↦ ![h i, g i, θ i] k ω)
      (fun ω (k : Fin 3) ↦ ![h j, g j, θ j] k ω) P P :=
    (hlaw i).identDistrib (hlaw j)
  let φ : (Fin 3 → ℝ) → ℝ := fun v ↦ v 0 * v 1 * Real.cos (v 2)
  have hφ : Measurable φ := by fun_prop
  exact hid3.comp hφ

/-! ### Canonical product probability space -/

/-- Canonical product probability measure on `(Fin N ⊕ Fin N ⊕ Fin N → ℝ)` with `N` independent
unit-second-moment Rayleigh incident gains, `N` independent unit-second-moment Rayleigh reflected
gains, and `N` independent uniform phase errors on `(-Real.pi / L, Real.pi / L]`. -/
def canonicalRISMeasure (N : ℕ) (L : ℝ) : Measure (Fin N ⊕ Fin N ⊕ Fin N → ℝ) :=
  Measure.pi (Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure)
    (Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure) (fun _ : Fin N ↦ phaseErrorMeasure L)))

/-- Defining product representation of `canonicalRISMeasure`. -/
theorem canonicalRISMeasure_def (N : ℕ) (L : ℝ) :
    canonicalRISMeasure N L =
      Measure.pi (Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure)
        (Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure)
          (fun _ : Fin N ↦ phaseErrorMeasure L))) :=
  by rfl

/-- Canonical incident channel amplitude coordinate `h_i` on the product sample space. -/
def canonicalChannelH (N : ℕ) (i : Fin N) (ω : Fin N ⊕ Fin N ⊕ Fin N → ℝ) : ℝ :=
  ω (Sum.inl i)

/-- Canonical reflected channel amplitude coordinate `g_i` on the product sample space. -/
def canonicalChannelG (N : ℕ) (i : Fin N) (ω : Fin N ⊕ Fin N ⊕ Fin N → ℝ) : ℝ :=
  ω (Sum.inr (Sum.inl i))

/-- Canonical phase quantization error coordinate `θ_i^{\mathcal{E}}` on the product sample
space. -/
def canonicalPhaseErr (N : ℕ) (i : Fin N) (ω : Fin N ⊕ Fin N ⊕ Fin N → ℝ) : ℝ :=
  ω (Sum.inr (Sum.inr i))

/-- Defining equation for `canonicalChannelH`. -/
theorem canonicalChannelH_def (N : ℕ) :
    canonicalChannelH N = fun i ω ↦ ω (Sum.inl i) :=
  by rfl

/-- Defining equation for `canonicalChannelG`. -/
theorem canonicalChannelG_def (N : ℕ) :
    canonicalChannelG N = fun i ω ↦ ω (Sum.inr (Sum.inl i)) :=
  by rfl

/-- Defining equation for `canonicalPhaseErr`. -/
theorem canonicalPhaseErr_def (N : ℕ) :
    canonicalPhaseErr N = fun i ω ↦ ω (Sum.inr (Sum.inr i)) :=
  by rfl

/-- Evaluation of `canonicalChannelH` at a sample point. -/
@[simp]
theorem canonicalChannelH_apply (N : ℕ) (i : Fin N) (ω : Fin N ⊕ Fin N ⊕ Fin N → ℝ) :
    canonicalChannelH N i ω = ω (Sum.inl i) :=
  by rfl

/-- Evaluation of `canonicalChannelG` at a sample point. -/
@[simp]
theorem canonicalChannelG_apply (N : ℕ) (i : Fin N) (ω : Fin N ⊕ Fin N ⊕ Fin N → ℝ) :
    canonicalChannelG N i ω = ω (Sum.inr (Sum.inl i)) :=
  by rfl

/-- Evaluation of `canonicalPhaseErr` at a sample point. -/
@[simp]
theorem canonicalPhaseErr_apply (N : ℕ) (i : Fin N) (ω : Fin N ⊕ Fin N ⊕ Fin N → ℝ) :
    canonicalPhaseErr N i ω = ω (Sum.inr (Sum.inr i)) :=
  by rfl

/-- For `0 < L` and arbitrary `N : ℕ`, `canonicalRISMeasure N L` is a probability measure. -/
theorem instIsProbabilityMeasureCanonicalRISMeasure (N : ℕ) {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (canonicalRISMeasure N L) := by
  rw [canonicalRISMeasure_def]
  let hprob : ∀ k : Fin N ⊕ Fin N ⊕ Fin N, IsProbabilityMeasure
      (Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure)
        (Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure)
          (fun _ : Fin N ↦ phaseErrorMeasure L)) k) := by
    rintro (i | i | i)
    · exact instIsProbabilityMeasureRayleighUnitMeasure
    · exact instIsProbabilityMeasureRayleighUnitMeasure
    · exact isProbabilityMeasure_phaseErrorMeasure hL
  infer_instance

/-- For `0 < L` and arbitrary `N : ℕ`, the canonical coordinate processes on
`canonicalRISMeasure N L` satisfy `IsRISPhaseErrorChannel`. -/
theorem isRISPhaseErrorChannel_canonical (N : ℕ) {L : ℝ} (hL : 0 < L) :
    IsRISPhaseErrorChannel (canonicalRISMeasure N L) L
      (canonicalChannelH N) (canonicalChannelG N) (canonicalPhaseErr N) := by
  rw [canonicalRISMeasure_def]
  let μ : Fin N ⊕ Fin N ⊕ Fin N → Measure ℝ :=
    Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure)
      (Sum.elim (fun _ : Fin N ↦ rayleighUnitMeasure) (fun _ : Fin N ↦ phaseErrorMeasure L))
  let hprob : ∀ k, IsProbabilityMeasure (μ k) := by
    rintro (i | i | i)
    · exact instIsProbabilityMeasureRayleighUnitMeasure
    · exact instIsProbabilityMeasureRayleighUnitMeasure
    · exact isProbabilityMeasure_phaseErrorMeasure hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hind := ProbabilityTheory.iIndepFun_pi (μ := μ)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
    refine hind.congr fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    rcases k with (i | i | i) <;> rfl
  · intro i
    exact (MeasureTheory.measurePreserving_eval μ (Sum.inl i)).hasLaw
  · intro i
    exact (MeasureTheory.measurePreserving_eval μ (Sum.inr (Sum.inl i))).hasLaw
  · intro i
    exact (MeasureTheory.measurePreserving_eval μ (Sum.inr (Sum.inr i))).hasLaw

/-! ### Baseband signal model, instantaneous SNR, and average BPSK BER -/

/-- Complex baseband received signal of an `N`-element RIS-assisted link with incident amplitudes
`h`, reflected amplitudes `g`, channel phases `θ`, quantized RIS phase shifts `θQ`, real baseband
symbol `α`, and complex AWGN sample `nTilde`. -/
def receivedSignal {N : ℕ} (h g θ θQ : Fin N → ℝ) (α : ℝ) (nTilde : ℂ) : ℂ :=
  (∑ i : Fin N, (h i : ℂ) * (g i : ℂ) *
    Complex.exp (Complex.I * ((θ i - θQ i : ℝ) : ℂ)) * (α : ℂ)) + nTilde

/-- Defining equation for `receivedSignal`. -/
theorem receivedSignal_def {N : ℕ} (h g θ θQ : Fin N → ℝ) (α : ℝ) (nTilde : ℂ) :
    receivedSignal h g θ θQ α nTilde =
      (∑ i : Fin N, (h i : ℂ) * (g i : ℂ) *
        Complex.exp (Complex.I * ((θ i - θQ i : ℝ) : ℂ)) * (α : ℂ)) + nTilde :=
  by rfl

/-- When `N = 0`, the received signal reduces to the additive noise sample `nTilde`. -/
@[simp]
theorem receivedSignal_zero (h g θ θQ : Fin 0 → ℝ) (α : ℝ) (nTilde : ℂ) :
    receivedSignal h g θ θQ α nTilde = nTilde := by
  simp [receivedSignal_def]

/-- When the transmitted symbol `α` is zero, the received signal reduces to `nTilde`. -/
@[simp]
theorem receivedSignal_zero_symbol {N : ℕ} (h g θ θQ : Fin N → ℝ) (nTilde : ℂ) :
    receivedSignal h g θ θQ 0 nTilde = nTilde := by
  simp [receivedSignal_def]

/-- Phase quantization error `θ i - θQ i` at the `i`-th RIS element. -/
def phaseError {N : ℕ} (θ θQ : Fin N → ℝ) (i : Fin N) : ℝ :=
  θ i - θQ i

/-- Defining equation for `phaseError`. -/
theorem phaseError_def {N : ℕ} (θ θQ : Fin N → ℝ) (i : Fin N) :
    phaseError θ θQ i = θ i - θQ i :=
  by rfl

/-- Exact phase compensation (`θQ = θ`) yields zero phase error. -/
@[simp]
theorem phaseError_self {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    phaseError θ θ i = 0 := by
  simp [phaseError_def]

/-- Zero quantized phase shift leaves the channel phase unchanged. -/
@[simp]
theorem phaseError_zero {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    phaseError θ 0 i = θ i := by
  simp [phaseError_def]

/-- Cosine attenuation factor `Real.cos (θE i)` induced by phase error `θE i`. -/
def phaseCosine {N : ℕ} (θE : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.cos (θE i)

/-- Defining equation for `phaseCosine`. -/
theorem phaseCosine_def {N : ℕ} (θE : Fin N → ℝ) (i : Fin N) :
    phaseCosine θE i = Real.cos (θE i) :=
  by rfl

/-- Zero phase error gives unit cosine factor. -/
@[simp]
theorem phaseCosine_zero {N : ℕ} (i : Fin N) :
    phaseCosine (0 : Fin N → ℝ) i = 1 := by
  simp [phaseCosine_def]

/-- The cosine factor is even in the phase error vector. -/
@[simp]
theorem phaseCosine_neg {N : ℕ} (θE : Fin N → ℝ) (i : Fin N) :
    phaseCosine (-θE) i = phaseCosine θE i := by
  simp [phaseCosine_def]

/-- Effective real channel gain `h i * g i * Real.cos (θE i)` of the `i`-th RIS element. -/
def elementGain {N : ℕ} (h g θE : Fin N → ℝ) (i : Fin N) : ℝ :=
  h i * g i * Real.cos (θE i)

/-- Defining equation for `elementGain`. -/
theorem elementGain_def {N : ℕ} (h g θE : Fin N → ℝ) (i : Fin N) :
    elementGain h g θE i = h i * g i * Real.cos (θE i) :=
  by rfl

/-- Zero incident amplitude yields zero element gain. -/
@[simp]
theorem elementGain_zero_left {N : ℕ} (g θE : Fin N → ℝ) (i : Fin N) :
    elementGain 0 g θE i = 0 := by
  simp [elementGain_def]

/-- Zero reflected amplitude yields zero element gain. -/
@[simp]
theorem elementGain_zero_right {N : ℕ} (h θE : Fin N → ℝ) (i : Fin N) :
    elementGain h 0 θE i = 0 := by
  simp [elementGain_def]

/-- Combined effective channel amplitude `∑ i : Fin N, elementGain h g θE i` across the RIS. -/
def combinedAmplitude {N : ℕ} (h g θE : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, elementGain h g θE i

/-- Defining equation for `combinedAmplitude`. -/
theorem combinedAmplitude_def {N : ℕ} (h g θE : Fin N → ℝ) :
    combinedAmplitude h g θE = ∑ i : Fin N, elementGain h g θE i :=
  by rfl

/-- With zero RIS elements, the combined amplitude vanishes. -/
@[simp]
theorem combinedAmplitude_zero_dim (h g θE : Fin 0 → ℝ) :
    combinedAmplitude h g θE = 0 := by
  simp [combinedAmplitude_def]

/-- Zero incident channel amplitudes yield zero combined amplitude. -/
@[simp]
theorem combinedAmplitude_zero_left {N : ℕ} (g θE : Fin N → ℝ) :
    combinedAmplitude 0 g θE = 0 := by
  simp [combinedAmplitude_def]

/-- Zero reflected channel amplitudes yield zero combined amplitude. -/
@[simp]
theorem combinedAmplitude_zero_right {N : ℕ} (h θE : Fin N → ℝ) :
    combinedAmplitude h 0 θE = 0 := by
  simp [combinedAmplitude_def]

/-- Instantaneous received SNR `ρ * (combinedAmplitude h g θE) ^ 2` at transmit SNR `ρ`. -/
def instSNR {N : ℕ} (ρ : ℝ) (h g θE : Fin N → ℝ) : ℝ :=
  ρ * (combinedAmplitude h g θE) ^ 2

/-- Defining equation for `instSNR`. -/
theorem instSNR_def {N : ℕ} (ρ : ℝ) (h g θE : Fin N → ℝ) :
    instSNR ρ h g θE = ρ * (combinedAmplitude h g θE) ^ 2 :=
  by rfl

/-- At zero transmit SNR, the instantaneous SNR vanishes. -/
@[simp]
theorem instSNR_zero {N : ℕ} (h g θE : Fin N → ℝ) :
    instSNR 0 h g θE = 0 := by
  simp [instSNR_def]

/-- With zero RIS elements, the instantaneous SNR vanishes. -/
@[simp]
theorem instSNR_zero_dim (ρ : ℝ) (h g θE : Fin 0 → ℝ) :
    instSNR ρ h g θE = 0 := by
  simp [instSNR_def]

/-- Square root `Real.sqrt (instSNR ρ h g θE)` of the instantaneous SNR. -/
def sqrtSNR {N : ℕ} (ρ : ℝ) (h g θE : Fin N → ℝ) : ℝ :=
  Real.sqrt (instSNR ρ h g θE)

/-- Defining equation for `sqrtSNR`. -/
theorem sqrtSNR_def {N : ℕ} (ρ : ℝ) (h g θE : Fin N → ℝ) :
    sqrtSNR ρ h g θE = Real.sqrt (instSNR ρ h g θE) :=
  by rfl

/-- At zero transmit SNR, `sqrtSNR` vanishes. -/
@[simp]
theorem sqrtSNR_zero {N : ℕ} (h g θE : Fin N → ℝ) :
    sqrtSNR 0 h g θE = 0 := by
  simp [sqrtSNR_def]

/-- With zero RIS elements, `sqrtSNR` vanishes. -/
@[simp]
theorem sqrtSNR_zero_dim (ρ : ℝ) (h g θE : Fin 0 → ℝ) :
    sqrtSNR ρ h g θE = 0 := by
  simp [sqrtSNR_def]

/-- Average bit error rate (BER) of BPSK signaling over the fading and phase-error distribution
`P` at transmit SNR `ρ`. -/
def avgBER {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (ρ : ℝ) (h g θE : Fin N → Ω → ℝ) : ℝ :=
  ∫ ω, TauCeti.Real.erfc
    (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2 ∂P

/-- Defining equation for `avgBER`. -/
theorem avgBER_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (ρ : ℝ) (h g θE : Fin N → Ω → ℝ) :
    avgBER P ρ h g θE = ∫ ω, TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2 ∂P :=
  by rfl

/-- At zero transmit SNR on a probability space, the average BPSK BER equals `1 / 2`. -/
@[simp]
theorem avgBER_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (h g θE : Fin N → Ω → ℝ) :
    avgBER P 0 h g θE = 1 / 2 := by
  simp [avgBER_def]

/-- Real part of the complex baseband received signal under real BPSK symbol `α`. -/
theorem receivedSignal_re_eq {N : ℕ} (h g θ θQ : Fin N → ℝ) (α : ℝ) (nTilde : ℂ) :
    (receivedSignal h g θ θQ α nTilde).re =
      (∑ i : Fin N, h i * g i * phaseCosine (phaseError θ θQ) i * α) + nTilde.re := by
  rw [receivedSignal_def, Complex.add_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : Complex.exp (Complex.I * ((θ i - θQ i : ℝ) : ℂ)) =
      (Real.cos (θ i - θQ i) : ℂ) + (Real.sin (θ i - θQ i) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, phaseCosine_def, phaseError_def]
  ring

/-- Real part of the received signal expressed via `combinedAmplitude`. -/
theorem receivedSignal_re_eq_combinedAmplitude {N : ℕ} (h g θ θQ : Fin N → ℝ)
    (α : ℝ) (nTilde : ℂ) :
    (receivedSignal h g θ θQ α nTilde).re =
      combinedAmplitude h g (phaseError θ θQ) * α + nTilde.re := by
  rw [receivedSignal_re_eq, combinedAmplitude_def, Finset.sum_mul]
  refine congrArg (· + nTilde.re) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [elementGain_def, phaseCosine_def]

/-- When `2 ≤ L`, the per-element effective gain `elementGain` is almost surely nonnegative. -/
theorem ae_nonneg_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 ≤ L) (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ∀ᵐ ω ∂P, 0 ≤ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i := by
  have hLpos : 0 < L := by linarith
  have hh : ∀ᵐ ω ∂P, 0 < h i ω :=
    ae_of_ae_map (ch.law_h i).aemeasurable
      ((ch.law_h i).map_eq ▸ ae_pos_rayleighUnitMeasure)
  have hg : ∀ᵐ ω ∂P, 0 < g i ω :=
    ae_of_ae_map (ch.law_g i).aemeasurable
      ((ch.law_g i).map_eq ▸ ae_pos_rayleighUnitMeasure)
  have hθ : ∀ᵐ ω ∂P, |θ i ω| ≤ Real.pi / L :=
    ae_of_ae_map (ch.law_theta i).aemeasurable
      ((ch.law_theta i).map_eq ▸ ae_abs_le_phaseErrorMeasure hLpos)
  filter_upwards [hh, hg, hθ] with ω hω1 hω2 hω3
  have hpi : Real.pi / L ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hL
  have habs : |θ i ω| ≤ Real.pi / 2 := hω3.trans hpi
  have hcos : 0 ≤ Real.cos (θ i ω) := Real.cos_nonneg_of_mem_Icc (abs_le.mp habs)
  rw [elementGain_def]
  exact mul_nonneg (mul_nonneg hω1.le hω2.le) hcos

/-- When `2 ≤ L`, the combined channel amplitude is almost surely nonnegative. -/
theorem ae_nonneg_combinedAmplitude {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 ≤ L)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ∀ᵐ ω ∂P, 0 ≤ combinedAmplitude (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin N,
      0 ≤ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i :=
    ae_all_iff.2 fun i ↦ ae_nonneg_elementGain hL i
  filter_upwards [hall] with ω hω
  rw [combinedAmplitude_def]
  exact Finset.sum_nonneg fun i _ ↦ hω i

/-- For `0 ≤ ρ` and nonnegative combined amplitude, `sqrtSNR` factors as
`Real.sqrt ρ * combinedAmplitude h g θE`. -/
theorem sqrtSNR_eq_sqrt_mul_combinedAmplitude {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {h g θE : Fin N → ℝ} (hamp : 0 ≤ combinedAmplitude h g θE) :
    sqrtSNR ρ h g θE = Real.sqrt ρ * combinedAmplitude h g θE := by
  rw [sqrtSNR_def, instSNR_def, Real.sqrt_mul hρ, Real.sqrt_sq hamp]

/-- For `0 ≤ ρ` and `2 ≤ L`, `sqrtSNR` almost surely equals `Real.sqrt ρ` times the combined
amplitude. -/
theorem ae_sqrtSNR_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 2 ≤ L)
    {h g θ : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θ] :
    ∀ᵐ ω ∂P, sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) =
      Real.sqrt ρ * combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) := by
  filter_upwards [ae_nonneg_combinedAmplitude hL] with ω hω
  exact sqrtSNR_eq_sqrt_mul_combinedAmplitude hρ hω

private lemma aemeasurable_combinedAmplitude {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {h g θE : Fin N → Ω → ℝ}
    (hh : ∀ i, AEMeasurable (h i) P) (hg : ∀ i, AEMeasurable (g i) P)
    (hθ : ∀ i, AEMeasurable (θE i) P) :
    AEMeasurable (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω))
      P := by
  simp_rw [combinedAmplitude_def, elementGain_def]
  refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  exact ((hh i).mul (hg i)).mul (Real.continuous_cos.measurable.comp_aemeasurable (hθ i))

private lemma aemeasurable_sqrtSNR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (ρ : ℝ) {h g θE : Fin N → Ω → ℝ}
    (hh : ∀ i, AEMeasurable (h i) P) (hg : ∀ i, AEMeasurable (g i) P)
    (hθ : ∀ i, AEMeasurable (θE i) P) :
    AEMeasurable (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) P := by
  simp_rw [sqrtSNR_def, instSNR_def]
  exact Real.continuous_sqrt.measurable.comp_aemeasurable
    (aemeasurable_const.mul ((aemeasurable_combinedAmplitude P hh hg hθ).pow_const 2))

/-- On a finite measure space, the conditional BPSK BER integrand
`ω ↦ TauCeti.Real.erfc (sqrtSNR ρ ...) / 2` is integrable whenever the channel and phase-error
processes are a.e. measurable. -/
theorem integrable_erfc_sqrtSNR_div_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N : ℕ} (ρ : ℝ) {h g θE : Fin N → Ω → ℝ}
    (hh : ∀ i, AEMeasurable (h i) P) (hg : ∀ i, AEMeasurable (g i) P)
    (hθ : ∀ i, AEMeasurable (θE i) P) :
    Integrable (fun ω ↦ TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2) P :=
    ((TauCeti.Real.continuous_erfc.measurable.comp_aemeasurable
      (aemeasurable_sqrtSNR P ρ hh hg hθ)).div_const 2).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpos := TauCeti.Real.erfc_pos
    (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω))
  have hlt := TauCeti.Real.erfc_lt_two
    (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith

/-- Channel-typeclass specialization of `integrable_erfc_sqrtSNR_div_two`. -/
theorem integrable_erfc_sqrtSNR_div_two_of_channel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (ρ L : ℝ) {h g θE : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θE] :
    Integrable (fun ω ↦ TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2) P := by
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  exact integrable_erfc_sqrtSNR_div_two P ρ (fun i ↦ (ch.law_h i).aemeasurable)
    (fun i ↦ (ch.law_g i).aemeasurable) (fun i ↦ (ch.law_theta i).aemeasurable)

/-- The average BPSK BER is always nonnegative. -/
theorem avgBER_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (ρ : ℝ) (h g θE : Fin N → Ω → ℝ) :
    0 ≤ avgBER P ρ h g θE := by
  rw [avgBER_def]
  refine integral_nonneg fun ω ↦ ?_
  exact div_nonneg (TauCeti.Real.erfc_pos _).le zero_le_two

/-- On a probability space, the average BPSK BER is at most `1 / 2`. -/
theorem avgBER_le_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (ρ : ℝ) {h g θE : Fin N → Ω → ℝ}
    (hh : ∀ i, AEMeasurable (h i) P) (hg : ∀ i, AEMeasurable (g i) P)
    (hθ : ∀ i, AEMeasurable (θE i) P) :
    avgBER P ρ h g θE ≤ 1 / 2 := by
  rw [avgBER_def]
  have hint : Integrable (fun ω ↦ TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2) P :=
    integrable_erfc_sqrtSNR_div_two P ρ hh hg hθ
  have hle : (fun ω ↦ TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2) ≤ᵐ[P]
      fun _ ↦ (1 / 2 : ℝ) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only
    have hsqrt : 0 ≤ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω) :=
      Real.sqrt_nonneg _
    have herf : 0 ≤ TauCeti.Real.erf
        (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) :=
      TauCeti.Real.erf_nonneg hsqrt
    rw [TauCeti.Real.erfc_def]
    linarith
  calc
    ∫ ω, TauCeti.Real.erfc
        (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2 ∂P
      ≤ ∫ _ : Ω, (1 / 2 : ℝ) ∂P :=
        integral_mono_ae hint (integrable_const (1 / 2 : ℝ)) hle
    _ = 1 / 2 := by simp

/-- Channel-typeclass specialization of `avgBER_le_half`. -/
theorem avgBER_le_half_of_channel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (ρ L : ℝ) {h g θE : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θE] :
    avgBER P ρ h g θE ≤ 1 / 2 := by
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  exact avgBER_le_half P ρ (fun i ↦ (ch.law_h i).aemeasurable)
    (fun i ↦ (ch.law_g i).aemeasurable) (fun i ↦ (ch.law_theta i).aemeasurable)

/-- General BPSK error-probability identity for an almost surely nonnegative combined amplitude
process independent of centered real AWGN of variance `(2 * ρ)⁻¹`. -/
theorem bpskErrorProb_eq_avgBER_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {h g θE : Fin N → Ω → ℝ}
    (hA : AEMeasurable
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) P)
    (hamp : ∀ᵐ ω ∂P,
      0 ≤ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω))
    {nRe : Ω → ℝ}
    (hnRe : ProbabilityTheory.HasLaw nRe
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * ρ)⁻¹, by positivity⟩) P)
    (hindep : ProbabilityTheory.IndepFun
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) nRe P) :
    P.real {ω | combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω) + nRe ω < 0} =
      avgBER P ρ h g θE := by
  let A : Ω → ℝ := fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)
  let v : ℝ≥0 := ⟨(2 * ρ)⁻¹, by positivity⟩
  have hv : v ≠ 0 :=
    NNReal.coe_ne_zero.mp (inv_pos.mpr (mul_pos two_pos hρ)).ne'
  let ν : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  let μA : Measure ℝ := P.map A
  let hμA : IsProbabilityMeasure μA := ⟨by
    rw [Measure.map_apply_of_aemeasurable hA MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod : P.map (fun ω ↦ (A ω, nRe ω)) = μA.prod ν := by
    rw [hindep.map_prod_eq_prod_map_map hA hnRe.aemeasurable, hnRe.map_eq]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 < 0}
  have hS : MeasurableSet S := measurableSet_Iio.preimage (measurable_fst.add measurable_snd)
  have hpre : {ω | A ω + nRe ω < 0} = (fun ω ↦ (A ω, nRe ω)) ⁻¹' S := rfl
  have hslice : ∀ a : ℝ, ν (Prod.mk a ⁻¹' S) =
      ENNReal.ofReal (TauCeti.Real.erfc (Real.sqrt ρ * a) / 2) := by
    intro a
    have hset : Prod.mk a ⁻¹' S = (fun y : ℝ ↦ -y) ⁻¹' Set.Ioi a := by
      ext y
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor <;> intro hy <;> linarith
    have hmap_neg : ν ((fun y : ℝ ↦ -y) ⁻¹' Set.Ioi a) = ν (Set.Ioi a) := by
      rw [← Measure.map_apply measurable_neg measurableSet_Ioi]
      have hneg := ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
      rw [neg_zero] at hneg
      rw [hneg]
    have htail : ν.real (Set.Ioi a) = TauCeti.Real.erfc (Real.sqrt ρ * a) / 2 := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv a]
      have harg : (a - 0) / Real.sqrt (2 * (v : ℝ)) = Real.sqrt ρ * a := by
        have hv2 : 2 * (v : ℝ) = ρ⁻¹ := by
          change 2 * (2 * ρ)⁻¹ = ρ⁻¹
          field_simp [hρ.ne']
        rw [sub_zero, hv2, Real.sqrt_inv, div_inv_eq_mul, mul_comm]
      rw [harg]
    rw [hset, hmap_neg, ← htail, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  let f : ℝ → ℝ := fun a ↦ TauCeti.Real.erfc (Real.sqrt ρ * a) / 2
  have hf_meas : AEStronglyMeasurable f μA :=
    ((TauCeti.Real.continuous_erfc.measurable.comp
      (measurable_const.mul measurable_id)).div_const 2).aestronglyMeasurable
  have hf_nonneg : ∀ a : ℝ, 0 ≤ f a := fun a ↦ div_nonneg (TauCeti.Real.erfc_pos _).le zero_le_two
  have hf_int : Integrable f μA := by
    refine Integrable.of_bound hf_meas 1 (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (TauCeti.Real.erfc_pos _).le zero_le_two)]
    linarith [TauCeti.Real.erfc_lt_two (Real.sqrt ρ * a)]
  have hmain : P.real {ω | A ω + nRe ω < 0} = ∫ ω, f (A ω) ∂P := by
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable (hA.prodMk hnRe.aemeasurable) hS,
      hprod, Measure.prod_apply hS]
    simp_rw [hslice]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hf_nonneg), integral_map hA hf_meas]
  rw [hmain, avgBER_def]
  refine integral_congr_ae ?_
  filter_upwards [hamp] with ω hω
  simp only [f, A]
  rw [← sqrtSNR_eq_sqrt_mul_combinedAmplitude hρ.le hω]

/-- For BPSK transmission of `+1` over an RIS phase-error channel (`0 < ρ`, `2 ≤ L`) with
independent centered real AWGN `nRe` of variance `(2 * ρ)⁻¹`, the probability of bit error
`P.real {ω | combinedAmplitude ... + nRe ω < 0}` equals `avgBER P ρ h g θE`. -/
theorem bpskErrorProb_eq_avgBER {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L)
    {h g θE : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θE]
    {nRe : Ω → ℝ}
    (hnRe : ProbabilityTheory.HasLaw nRe
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * ρ)⁻¹, by positivity⟩) P)
    (hindep : ProbabilityTheory.IndepFun
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) nRe P) :
    P.real {ω | combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω) + nRe ω < 0} =
      avgBER P ρ h g θE := by
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  have hA := aemeasurable_combinedAmplitude P (fun i ↦ (ch.law_h i).aemeasurable)
    (fun i ↦ (ch.law_g i).aemeasurable) (fun i ↦ (ch.law_theta i).aemeasurable)
  exact bpskErrorProb_eq_avgBER_of_ae_nonneg P hρ hA
    (ae_nonneg_combinedAmplitude hL) hnRe hindep

/-- Corollary of `bpskErrorProb_eq_avgBER` when independence is stated against the full
channel tuple `ω ↦ fun i ↦ (h i ω, g i ω, θE i ω)`. -/
theorem bpskErrorProb_eq_avgBER_of_indep_channel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L)
    {h g θE : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θE]
    {nRe : Ω → ℝ}
    (hnRe : ProbabilityTheory.HasLaw nRe
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * ρ)⁻¹, by positivity⟩) P)
    (hindep : ProbabilityTheory.IndepFun
      (fun ω (i : Fin N) ↦ (h i ω, g i ω, θE i ω)) nRe P) :
    P.real {ω | combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω) + nRe ω < 0} =
      avgBER P ρ h g θE := by
  let ψ : (Fin N → ℝ × ℝ × ℝ) → ℝ := fun u ↦
    ∑ i : Fin N, (u i).1 * (u i).2.1 * Real.cos (u i).2.2
  have hψ : Measurable ψ := by fun_prop
  exact bpskErrorProb_eq_avgBER P hρ hL hnRe (hindep.comp hψ measurable_id)

/-- For BPSK transmission of `-1` over an RIS phase-error channel (`0 < ρ`, `2 ≤ L`) with
independent centered real AWGN `nRe` of variance `(2 * ρ)⁻¹`, the probability of bit error
`P.real {ω | 0 < -combinedAmplitude ... + nRe ω}` equals `avgBER P ρ h g θE`. -/
theorem bpskErrorProb_neg_one_eq_avgBER {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L)
    {h g θE : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θE]
    {nRe : Ω → ℝ}
    (hnRe : ProbabilityTheory.HasLaw nRe
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * ρ)⁻¹, by positivity⟩) P)
    (hindep : ProbabilityTheory.IndepFun
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) nRe P) :
    P.real {ω | 0 < -combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω) +
      nRe ω} = avgBER P ρ h g θE := by
  have hneg_law : ProbabilityTheory.HasLaw (fun ω ↦ -nRe ω)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * ρ)⁻¹, by positivity⟩) P := by
    have hmap := ProbabilityTheory.hasLaw_map (X := fun x : ℝ ↦ -x)
      (P := ProbabilityTheory.gaussianReal 0 ⟨(2 * ρ)⁻¹, by positivity⟩)
      measurable_neg.aemeasurable
    have hg := ProbabilityTheory.gaussianReal_map_neg
      (μ := 0) (v := (⟨(2 * ρ)⁻¹, by positivity⟩ : ℝ≥0))
    rw [neg_zero] at hg
    rw [hg] at hmap
    exact hmap.fun_comp hnRe
  have hset : {ω | 0 < -combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω) +
      nRe ω} =
      {ω | combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω) +
        (-nRe ω) < 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hω <;> linarith
  rw [hset]
  exact bpskErrorProb_eq_avgBER P hρ hL hneg_law hindep.neg_right

/-- BPSK error probability expressed directly in terms of the real part of `receivedSignal`
for transmitted symbol `+1` and phase error `phaseError (fun i ↦ θ i ω) (fun i ↦ θQ i ω)`. -/
theorem receivedSignal_bpskErrorProb_eq_avgBER {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L)
    {h g θ θQ : Fin N → Ω → ℝ}
    [IsRISPhaseErrorChannel P L h g (fun i ω ↦ phaseError (fun j ↦ θ j ω) (fun j ↦ θQ j ω) i)]
    {nTilde : Ω → ℂ}
    (hnRe : ProbabilityTheory.HasLaw (fun ω ↦ (nTilde ω).re)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * ρ)⁻¹, by positivity⟩) P)
    (hindep : ProbabilityTheory.IndepFun
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω)
        (phaseError (fun j ↦ θ j ω) (fun j ↦ θQ j ω)))
      (fun ω ↦ (nTilde ω).re) P) :
    P.real {ω | (receivedSignal (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)
        (fun i ↦ θQ i ω) 1 (nTilde ω)).re < 0} =
      avgBER P ρ h g (fun i ω ↦ phaseError (fun j ↦ θ j ω) (fun j ↦ θQ j ω) i) := by
  have hset : {ω | (receivedSignal (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)
      (fun i ↦ θQ i ω) 1 (nTilde ω)).re < 0} =
      {ω | combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω)
        (fun i ↦ phaseError (fun j ↦ θ j ω) (fun j ↦ θQ j ω) i) + (nTilde ω).re < 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [receivedSignal_re_eq_combinedAmplitude, mul_one]
  rw [hset]
  exact bpskErrorProb_eq_avgBER P hρ hL hnRe hindep

end Papers.arxiv_2101_03162
