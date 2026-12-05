module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Barbara Ripani, Andrea Modenini, Roberto Garello, Gabriel
Maiolini Capez, Guido Montorsi, "On the use of PN Ranging with High-rate
Spectrally-efficient Modulations", arXiv:2104.14397 (v1),
https://arxiv.org/abs/2104.14397. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2104_14397.SystemModel
public import Papers.arxiv_2104_14397.ChipTrackingLoop
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Probability.BrownianMotion.Integral.Wiener
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Independence.Integration

/-!
# Telemetry Envelope Power Fluctuation, Jacobi-Anger Linearization, and Timing Jitter

This module formalizes Section 4 of `arXiv:2104.14397v1`, connecting `SystemModel` to
`ChipTrackingLoop`:

1. Envelope power fluctuation $\mathcal{P}(t) = \|x_{\mathrm{TM}}(t)\|^2 - 1$, zero-mean property,
   canonical `ProbabilityTheory.variance`, $\sigma_P^2 = \mathbb{E}[\|X\|^4] - 1$, and an
   unconditional witness refuting the literal line-142 formula
   $\sigma_P^2 = \mathbb{E}[|x_{\mathrm{TM}}(t)|^2]$.
2. Telemetry cancellation decomposition $y(t) x_{\mathrm{TM}}^*(t) =
   r_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) + \mathcal{W}(t) +
   r_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) \mathcal{P}(t)$ (Equation (6)).
3. Exact Jacobi-Anger series of $r_{\mathrm{RG}}(t)$ for `sinChipPulse`, first-harmonic
   linearization $J_0(m_{\mathrm{RG}}) + j (2 J_1(m_{\mathrm{RG}}) / m_{\mathrm{RG}})
   \Phi_{\mathrm{RG}}(t)$, and an unconditional disproof ($J_1(1/2) > 0$) of the printed Footnote 2
   / Figure 3 slope missing $1 / m_{\mathrm{RG}}$.
4. Direct derivation of $\mathbb{E}[\mathcal{D}(t)^2] = P \sigma_P^2$ from `IndepFun`, Fubini
   self-noise bound $\mathbb{E}[\zeta^2] \le P \sigma_P^2 T_c^2$ (Equation (8)), the Wiener
   integral thermal noise model `wienerMidPhaseThermalNoise`, the end-to-end bound
   $\sigma_\tau^2 \le B_L T_c^2 (N_0 / (8P) + \sigma_P^2 T_c / 8)$ (Equations (8)–(11)), and an
   intended-domain witness with `MeasureTheory.projectiveLimit BrownianReal.projectiveFamily`,
   `sinChipPulse`, `srrcPulse`, and a two-ring APSK telemetry process.

## Formalization Notes

See `Papers/arxiv_2104_14397/README.md` (`## Formalization Notes`) for details on: (1) Section 4
(`arxiv.tex` line 142) printing $\sigma_P^2 = \mathbb{E}[|x_{\mathrm{TM}}(t)|^2]$ instead of
$\mathrm{Var}(\mathcal{P}(t)) = \mathbb{E}[\|X\|^4] - 1$, and (2) Footnote 2 (`arxiv.tex` line 172)
and Figure 3 (``) printing $2 J_1(m_{\mathrm{RG}}) \Phi_{\mathrm{RG}}(t)$ instead of
$(2 J_1(m_{\mathrm{RG}}) / m_{\mathrm{RG}}) \Phi_{\mathrm{RG}}(t)$.
-/

public section

namespace Papers.arxiv_2104_14397

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped BigOperators Topology NNReal

/-! ### Telemetry envelope power fluctuation and its variance -/

/-- Telemetry envelope power fluctuation $\mathcal{P}(t) = \|x_{\mathrm{TM}}(t)\|^2 - 1$. -/
noncomputable def envelopePowerFluctuation (x_TM : ℝ → ℂ) (t : ℝ) : ℝ := ‖x_TM t‖ ^ 2 - 1

/-- Definitional expansion of `envelopePowerFluctuation`. -/
theorem envelopePowerFluctuation_def (x_TM : ℝ → ℂ) (t : ℝ) :
    envelopePowerFluctuation x_TM t = ‖x_TM t‖ ^ 2 - 1 := by rw [envelopePowerFluctuation]

/-- At a zero telemetry waveform, the envelope power fluctuation equals $-1$. -/
@[simp, grind =]
theorem envelopePowerFluctuation_zero (t : ℝ) :
    envelopePowerFluctuation (fun _ ↦ 0) t = -1 := by simp [envelopePowerFluctuation]

/-- Whenever $\|x_{\mathrm{TM}}(t)\| = 1$ at instant $t$, $\mathcal{P}(t) = 0$. -/
theorem envelopePowerFluctuation_of_norm_eq_one {x_TM : ℝ → ℂ} {t : ℝ} (h : ‖x_TM t‖ = 1) :
    envelopePowerFluctuation x_TM t = 0 := by
  rw [envelopePowerFluctuation_def, h, one_pow, sub_self]

/-- Instantaneous squared norm decomposition $\|x_{\mathrm{TM}}(t)\|^2 = 1 + \mathcal{P}(t)$. -/
theorem norm_sq_eq_one_add_envelopePowerFluctuation (x_TM : ℝ → ℂ) (t : ℝ) :
    ‖x_TM t‖ ^ 2 = 1 + envelopePowerFluctuation x_TM t := by
  rw [envelopePowerFluctuation_def]; ring

/-- Under unitary average power $\mathbb{E}[\|X\|^2] = 1$, $\|X(\omega)\|^2 - 1$ has zero mean. -/
theorem integral_envelopePowerFluctuation_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℂ)
    (hInt : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hUnit : (∫ ω, ‖X ω‖ ^ 2 ∂μ) = 1) :
    (∫ ω, (‖X ω‖ ^ 2 - 1) ∂μ) = 0 := by
  rw [integral_sub hInt (integrable_const (1 : ℝ)), hUnit, integral_const, probReal_univ,
    one_smul, sub_self]

/-- Under unitary average power $\mathbb{E}[\|x_{\mathrm{TM}}(t)\|^2] = 1$,
$\mathcal{P}(\omega, t)$ has zero mean. -/
theorem integral_envelopePowerFluctuation_process_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x_TM : Ω → ℝ → ℂ) (t : ℝ)
    (hInt : Integrable (fun ω ↦ ‖x_TM ω t‖ ^ 2) μ) (hUnit : (∫ ω, ‖x_TM ω t‖ ^ 2 ∂μ) = 1) :
    (∫ ω, envelopePowerFluctuation (x_TM ω) t ∂μ) = 0 := by
  simp_rw [envelopePowerFluctuation_def]
  exact integral_envelopePowerFluctuation_eq_zero μ (fun ω ↦ x_TM ω t) hInt hUnit

/-- Envelope power fluctuation variance
$\sigma_P^2 = \int (\|X(\omega)\|^2 - 1)^2 \, \mathrm{d}\mu(\omega)$. -/
noncomputable def envelopePowerVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℂ) : ℝ :=
  ∫ ω, (‖X ω‖ ^ 2 - 1) ^ 2 ∂μ

/-- Definitional expansion of `envelopePowerVariance`. -/
theorem envelopePowerVariance_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℂ) :
    envelopePowerVariance μ X = ∫ ω, (‖X ω‖ ^ 2 - 1) ^ 2 ∂μ := by rw [envelopePowerVariance]

/-- Process evaluation of `envelopePowerVariance` via `envelopePowerFluctuation`. -/
theorem envelopePowerVariance_process_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x_TM : Ω → ℝ → ℂ) (t : ℝ) :
    envelopePowerVariance μ (fun ω ↦ x_TM ω t) =
      ∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ := by
  simp_rw [envelopePowerVariance_def, envelopePowerFluctuation_def]

/-- The telemetry envelope power variance $\sigma_P^2$ is nonnegative. -/
theorem envelopePowerVariance_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℂ) : 0 ≤ envelopePowerVariance μ X := by
  rw [envelopePowerVariance_def]; exact integral_nonneg (fun _ ↦ sq_nonneg _)

/-- For a constant-envelope unit-modulus signal ($\|X(\omega)\| = 1$), $\sigma_P^2 = 0$. -/
theorem envelopePowerVariance_eq_zero_of_unit_norm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℂ) (hUnitNorm : ∀ ω, ‖X ω‖ = 1) :
    envelopePowerVariance μ X = 0 := by
  rw [envelopePowerVariance_def]
  have hzero : (fun ω ↦ (‖X ω‖ ^ 2 - 1) ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext ω; rw [hUnitNorm ω, one_pow, sub_self, zero_pow two_ne_zero]
  rw [hzero, integral_zero]

/-- Under $\mathbb{E}[\|X\|^2] = 1$ with finite fourth moment, `envelopePowerVariance μ X` equals
canonical `ProbabilityTheory.variance (fun ω ↦ ‖X ω‖ ^ 2 - 1) μ`. -/
theorem envelopePowerVariance_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℂ)
    (hX2 : MemLp (fun ω ↦ ‖X ω‖ ^ 2) 2 μ) (hUnit : (∫ ω, ‖X ω‖ ^ 2 ∂μ) = 1) :
    envelopePowerVariance μ X = ProbabilityTheory.variance (fun ω ↦ ‖X ω‖ ^ 2 - 1) μ := by
  have hP_mem : MemLp (fun ω ↦ ‖X ω‖ ^ 2 - 1) 2 μ := hX2.sub (memLp_const (1 : ℝ))
  have hP_zero : (∫ ω, (‖X ω‖ ^ 2 - 1) ∂μ) = 0 :=
    integral_envelopePowerFluctuation_eq_zero μ X (hX2.integrable one_le_two) hUnit
  rw [envelopePowerVariance_def,
    ProbabilityTheory.variance_of_integral_eq_zero hP_mem.aestronglyMeasurable.aemeasurable hP_zero]

/-- Under $\mathbb{E}[\|X\|^2] = 1$, $\sigma_P^2 = \mathbb{E}[\|X\|^4] - 1$. -/
theorem envelopePowerVariance_eq_fourth_moment_sub_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℂ)
    (hInt4 : Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ)
    (hInt2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hUnit : (∫ ω, ‖X ω‖ ^ 2 ∂μ) = 1) :
    envelopePowerVariance μ X = (∫ ω, ‖X ω‖ ^ 4 ∂μ) - 1 := by
  rw [envelopePowerVariance_def]
  have h_expand : (fun ω ↦ (‖X ω‖ ^ 2 - 1) ^ 2) =
      fun ω ↦ (‖X ω‖ ^ 4 - 2 * ‖X ω‖ ^ 2) + 1 := by ext ω; ring
  have hInt2_mul : Integrable (fun ω ↦ 2 * ‖X ω‖ ^ 2) μ := hInt2.const_mul 2
  rw [h_expand,
    integral_add (f := fun ω ↦ ‖X ω‖ ^ 4 - 2 * ‖X ω‖ ^ 2) (g := fun _ ↦ (1 : ℝ))
      (hInt4.sub hInt2_mul) (integrable_const (1 : ℝ)),
    integral_sub (f := fun ω ↦ ‖X ω‖ ^ 4) (g := fun ω ↦ 2 * ‖X ω‖ ^ 2) hInt4 hInt2_mul,
    integral_const_mul, hUnit, integral_const, probReal_univ, one_smul]
  ring

/-- Counterexample to $\sigma_P^2 = \mathbb{E}[|x_{\mathrm{TM}}(t)|^2]$ for unit-modulus signals. -/
theorem envelopePowerVariance_ne_second_moment_of_unit_norm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℂ) (hUnitNorm : ∀ ω, ‖X ω‖ = 1) :
    envelopePowerVariance μ X ≠ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  rw [envelopePowerVariance_eq_zero_of_unit_norm μ X hUnitNorm]
  have hsq : (fun ω ↦ ‖X ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := by ext ω; rw [hUnitNorm ω, one_pow]
  rw [hsq, integral_const, probReal_univ, one_smul]; exact zero_ne_one

/-- General disproof of $\sigma_P^2 = \mathbb{E}[|x_{\mathrm{TM}}(t)|^2]$ under unitary average
power whenever $\mathbb{E}[\|X\|^4] \ne 2$. -/
theorem envelopePowerVariance_ne_second_moment_of_fourth_moment_ne_two
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℂ)
    (hInt4 : Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ) (hInt2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hUnit : (∫ ω, ‖X ω‖ ^ 2 ∂μ) = 1) (hFourth : (∫ ω, ‖X ω‖ ^ 4 ∂μ) ≠ 2) :
    envelopePowerVariance μ X ≠ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  rw [envelopePowerVariance_eq_fourth_moment_sub_one μ X hInt4 hInt2 hUnit, hUnit]
  intro hEq; apply hFourth; linarith

private noncomputable def twoPointProbMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_twoPointProbMeasure :
    IsProbabilityMeasure twoPointProbMeasure := by
  refine ⟨?_⟩
  rw [twoPointProbMeasure, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, one_div, show (1 : ENNReal) + 1 = 2 by norm_num,
    ENNReal.inv_mul_cancel two_ne_zero (by simp)]

private lemma integrable_twoPointProbMeasure (f : Bool → ℝ) :
    Integrable f twoPointProbMeasure := by
  rw [twoPointProbMeasure]
  exact ((integrable_dirac eNorm_lt_top).add_measure
    (integrable_dirac eNorm_lt_top)).smul_measure (by simp)

private lemma integral_twoPointProbMeasure (f : Bool → ℝ) :
    (∫ b : Bool, f b ∂twoPointProbMeasure) = (1 / 2 : ℝ) * (f true + f false) := by
  rw [twoPointProbMeasure, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  simp [smul_eq_mul, ENNReal.toReal_inv]

private noncomputable def twoRingSym (b : Bool) : ℂ :=
  if b then (Real.sqrt (1 / 2) : ℂ) else (Real.sqrt (3 / 2) : ℂ)

private lemma norm_sq_twoRingSym_true : ‖twoRingSym true‖ ^ 2 = 1 / 2 := by
  rw [twoRingSym, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private lemma norm_sq_twoRingSym_false : ‖twoRingSym false‖ ^ 2 = 3 / 2 := by
  rw [twoRingSym, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private lemma integral_norm_sq_twoRingSym :
    (∫ ω, ‖twoRingSym ω‖ ^ 2 ∂twoPointProbMeasure) = 1 := by
  rw [integral_twoPointProbMeasure, norm_sq_twoRingSym_true, norm_sq_twoRingSym_false]; norm_num

private lemma envelopePowerVariance_twoRingSym :
    envelopePowerVariance twoPointProbMeasure twoRingSym = 1 / 4 := by
  rw [envelopePowerVariance_def, integral_twoPointProbMeasure,
    norm_sq_twoRingSym_true, norm_sq_twoRingSym_false]; norm_num

/-- Unconditional concrete witness disproving the literal Section 4 line-142 variance formula
$\sigma_P^2 = \mathbb{E}[|x_{\mathrm{TM}}(t)|^2]$ on a two-ring signal taking values $\sqrt{1/2}$
and $\sqrt{3/2}$ with equal probability ($\mathbb{E}[\|X\|^2] = 1$, $\sigma_P^2 = 1/4 > 0$). -/
theorem exists_nonconstant_unitPower_envelopePowerVariance_ne_second_moment :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → ℂ),
      Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ ∧ Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ ∧
      (∃ ω₁ ω₂, ‖X ω₁‖ ≠ ‖X ω₂‖) ∧ (∫ ω, ‖X ω‖ ^ 2 ∂μ) = 1 ∧
      envelopePowerVariance μ X = 1 / 4 ∧ 0 < envelopePowerVariance μ X ∧
      envelopePowerVariance μ X ≠ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  have : IsProbabilityMeasure twoPointProbMeasure := isProbabilityMeasure_twoPointProbMeasure
  refine ⟨Bool, inferInstance, twoPointProbMeasure, inferInstance, twoRingSym,
    integrable_twoPointProbMeasure _, integrable_twoPointProbMeasure _, ⟨true, false, ?_⟩,
    integral_norm_sq_twoRingSym, envelopePowerVariance_twoRingSym, ?_, ?_⟩
  · intro hEq
    have hsq : ‖twoRingSym true‖ ^ 2 = ‖twoRingSym false‖ ^ 2 := by rw [hEq]
    rw [norm_sq_twoRingSym_true, norm_sq_twoRingSym_false] at hsq; norm_num at hsq
  · rw [envelopePowerVariance_twoRingSym]; norm_num
  · rw [envelopePowerVariance_twoRingSym, integral_norm_sq_twoRingSym]; norm_num

/-! ### Telemetry cancellation output decomposition with envelope self-noise -/

/-- Decomposition of the telemetry cancellation output (Equation (6), ``). -/
theorem telemetryCancellation_eq_add_envelopeNoise (x_TM : ℝ → ℂ) (Φ_RG : ℝ → ℝ)
    (τ_RG : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    telemetryCancellation x_TM Φ_RG τ_RG w t =
      rangingSignal Φ_RG (t - τ_RG) + telemetryCancelledNoise x_TM w t +
        rangingSignal Φ_RG (t - τ_RG) * (envelopePowerFluctuation x_TM t : ℂ) := by
  rw [telemetryCancellation_eq_rangingSignal_mul_norm_sq_add, envelopePowerFluctuation_def]
  push_cast; ring

/-- When $\|x_{\mathrm{TM}}(t)\| = 1$ at instant $t$, the envelope self-noise term vanishes. -/
theorem telemetryCancellation_of_norm_eq_one {x_TM : ℝ → ℂ} (Φ_RG : ℝ → ℝ)
    (τ_RG : ℝ) (w : ℝ → ℂ) {t : ℝ} (h : ‖x_TM t‖ = 1) :
    telemetryCancellation x_TM Φ_RG τ_RG w t =
      rangingSignal Φ_RG (t - τ_RG) + telemetryCancelledNoise x_TM w t := by
  rw [telemetryCancellation_eq_add_envelopeNoise,
    envelopePowerFluctuation_of_norm_eq_one h, Complex.ofReal_zero, mul_zero, add_zero]

/-! ### Jacobi-Anger expansion, linearization, and Footnote 2 / Figure 3 scaling -/

/-- First-order Jacobi-Anger linearized ranging waveform $J_0 + j \alpha \Phi_{\mathrm{RG}}(t)$. -/
def linearizedRangingSignal (J₀ α : ℝ) (Φ_RG : ℝ → ℝ) (t : ℝ) : ℂ :=
  (J₀ : ℂ) + Complex.I * (α : ℂ) * (Φ_RG t : ℂ)

/-- Definitional expansion of `linearizedRangingSignal`. -/
theorem linearizedRangingSignal_def (J₀ α : ℝ) (Φ_RG : ℝ → ℝ) (t : ℝ) :
    linearizedRangingSignal J₀ α Φ_RG t = (J₀ : ℂ) + Complex.I * (α : ℂ) * (Φ_RG t : ℂ) := by
  rw [linearizedRangingSignal]

/-- Real part of the Jacobi-Anger linearized ranging waveform. -/
@[simp, grind =]
theorem linearizedRangingSignal_re (J₀ α : ℝ) (Φ_RG : ℝ → ℝ) (t : ℝ) :
    (linearizedRangingSignal J₀ α Φ_RG t).re = J₀ := by simp [linearizedRangingSignal]

/-- Imaginary part of the Jacobi-Anger linearized ranging waveform. -/
@[simp, grind =]
theorem linearizedRangingSignal_im (J₀ α : ℝ) (Φ_RG : ℝ → ℝ) (t : ℝ) :
    (linearizedRangingSignal J₀ α Φ_RG t).im = α * Φ_RG t := by simp [linearizedRangingSignal]

private lemma rangingPhase_sinChipPulse_eq_sin {m_RG T_c : ℝ} (hT : 0 < T_c)
    (c : ℤ → ℝ) (t : ℝ) :
    rangingPhase m_RG c (sinChipPulse T_c) T_c t =
      m_RG * (c ⌊t / T_c⌋ * Real.sin (Real.pi * (t - (⌊t / T_c⌋ : ℝ) * T_c) / T_c)) := by
  rw [rangingPhase_sinChipPulse_eq hT]
  have hmem : t - (⌊t / T_c⌋ : ℝ) * T_c ∈ Set.Icc 0 T_c := by
    have hfl : (⌊t / T_c⌋ : ℝ) ≤ t / T_c := Int.floor_le (t / T_c)
    have hceil : t / T_c < (⌊t / T_c⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T_c)
    exact ⟨by rw [le_div_iff₀ hT] at hfl; linarith,
      by rw [div_lt_iff₀ hT] at hceil; linarith⟩
  rw [sinChipPulse_of_mem_Icc hmem]

/-- Exact Jacobi-Anger series of $r_{\mathrm{RG}}(t) = e^{j \Phi_{\mathrm{RG}}(t)}$ for
`sinChipPulse`: $\sum_{n \in \mathbb{Z}} J_n(m_{\mathrm{RG}} c_k) e^{j n \theta} =
r_{\mathrm{RG}}(t)$ with $k = \lfloor t / T_c \rfloor$ and $\theta = \pi (t - k T_c) / T_c$. -/
theorem hasSum_rangingSignal_sinChipPulse_jacobiAnger (m_RG : ℝ) (c : ℤ → ℝ)
    {T_c : ℝ} (hT : 0 < T_c) (t : ℝ) :
    let k : ℤ := ⌊t / T_c⌋
    let θ : ℝ := Real.pi * (t - (k : ℝ) * T_c) / T_c
    HasSum
      (fun n : ℤ ↦ Complex.besselJ n ((m_RG * c k : ℝ) : ℂ) * Complex.exp (Complex.I * n * θ))
      (rangingSignal (rangingPhase m_RG c (sinChipPulse T_c) T_c) t) := by
  intro k θ
  have hJ := Complex.hasSum_jacobiAnger ((m_RG * c k : ℝ) : ℂ) θ
  have h_eq : Complex.exp (Complex.I * ((m_RG * c k : ℝ) : ℂ) * Real.sin θ) =
      rangingSignal (rangingPhase m_RG c (sinChipPulse T_c) T_c) t := by
    rw [rangingSignal_def, rangingPhase_sinChipPulse_eq_sin hT c t]
    change Complex.exp (Complex.I * ((m_RG * c k : ℝ) : ℂ) * (Real.sin θ : ℂ)) =
      Complex.exp (Complex.I * ((m_RG * (c k * Real.sin θ) : ℝ) : ℂ))
    simp only [Complex.ofReal_mul]; congr 1; ring
  rwa [h_eq] at hJ

/-- Exact first-harmonic Jacobi-Anger truncation over $n \in \{-1, 0, 1\}$: for binary chips
$c_{\lfloor t / T_c \rfloor} \in \{1, -1\}$ and $m_{\mathrm{RG}} \ne 0$, the partial sum equals
`linearizedRangingSignal` with $J_0(m_{\mathrm{RG}})$ and exact slope
$\alpha = 2 J_1(m_{\mathrm{RG}}) / m_{\mathrm{RG}}$. -/
theorem jacobiAnger_firstHarmonic_eq_linearizedRangingSignal
    {m_RG T_c : ℝ} (hT : 0 < T_c) (hm : m_RG ≠ 0) {c : ℤ → ℝ} {t : ℝ}
    (hc : c ⌊t / T_c⌋ = 1 ∨ c ⌊t / T_c⌋ = -1) :
    let k : ℤ := ⌊t / T_c⌋
    let θ : ℝ := Real.pi * (t - (k : ℝ) * T_c) / T_c
    (∑ n ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.besselJ n ((m_RG * c k : ℝ) : ℂ) * Complex.exp (Complex.I * n * θ)) =
      linearizedRangingSignal (Real.besselJ 0 m_RG) (2 * Real.besselJ 1 m_RG / m_RG)
        (rangingPhase m_RG c (sinChipPulse T_c) T_c) t := by
  intro k θ
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  have hneg1 : Complex.besselJ ((-1 : ℤ) : ℂ) ((m_RG * c k : ℝ) : ℂ) =
      ((-Real.besselJ 1 (m_RG * c k) : ℝ) : ℂ) := by
    rw [← Real.ofReal_besselJ_intCast (-1) (m_RG * c k), Real.besselJ_neg_int 1 (m_RG * c k)]
    simp
  have h0 : Complex.besselJ ((0 : ℤ) : ℂ) ((m_RG * c k : ℝ) : ℂ) =
      (Real.besselJ 0 (m_RG * c k) : ℂ) := by
    simpa using (Real.ofReal_besselJ_intCast 0 (m_RG * c k)).symm
  have h1 : Complex.besselJ ((1 : ℤ) : ℂ) ((m_RG * c k : ℝ) : ℂ) =
      (Real.besselJ 1 (m_RG * c k) : ℂ) := by
    simpa using (Real.ofReal_besselJ_intCast 1 (m_RG * c k)).symm
  have hexp0 : Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * θ) = 1 := by simp
  have hexp1 : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * θ) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [show Complex.I * ((1 : ℤ) : ℂ) * θ = (θ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg1 : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * θ) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show Complex.I * ((-1 : ℤ) : ℂ) * θ = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [hneg1, h0, h1, hexp_neg1, hexp0, hexp1, linearizedRangingSignal_def,
    rangingPhase_sinChipPulse_eq_sin hT c t]
  change _ = (Real.besselJ 0 m_RG : ℂ) +
    Complex.I * ((2 * Real.besselJ 1 m_RG / m_RG : ℝ) : ℂ) * ((m_RG * (c k * Real.sin θ) : ℝ) : ℂ)
  rcases hc with hc1 | hc1
  · rw [hc1, mul_one, one_mul]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hm]; ring
  · have hJ0 : Real.besselJ 0 (m_RG * (-1)) = Real.besselJ 0 m_RG := by
      have h := Real.besselJ_int_neg 0 m_RG
      simp only [Int.cast_zero, zpow_zero, one_mul] at h; rw [mul_neg_one, h]
    have hJ1 : Real.besselJ 1 (m_RG * (-1)) = -Real.besselJ 1 m_RG := by
      have h := Real.besselJ_int_neg 1 m_RG
      simp only [Int.cast_one, zpow_one, neg_one_mul] at h; rw [mul_neg_one, h]
    rw [hc1, hJ0, hJ1]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    field_simp [hm]; ring

/-- Disproof of the literal Footnote 2 / Figure 3 scaling whenever $T_c > 0$,
$m_{\mathrm{RG}} \notin \{0, 1\}$, $J_1(m_{\mathrm{RG}}) \ne 0$, and $c_0 = 1$ at $t = T_c / 2$. -/
theorem jacobiAnger_printed_slope_ne_exact {m_RG T_c : ℝ} {c : ℤ → ℝ}
    (hT : 0 < T_c) (hm0 : m_RG ≠ 0) (hm1 : m_RG ≠ 1)
    (hJ : Real.besselJ 1 m_RG ≠ 0) (hc0 : c 0 = 1) :
    (2 * Real.besselJ 1 m_RG) * rangingPhase m_RG c (sinChipPulse T_c) T_c (T_c / 2) ≠
      (2 * Real.besselJ 1 m_RG / m_RG) *
        rangingPhase m_RG c (sinChipPulse T_c) T_c (T_c / 2) ∧
    linearizedRangingSignal (Real.besselJ 0 m_RG) (2 * Real.besselJ 1 m_RG)
        (rangingPhase m_RG c (sinChipPulse T_c) T_c) (T_c / 2) ≠
      ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
        Complex.besselJ n ((m_RG * c ⌊(T_c / 2) / T_c⌋ : ℝ) : ℂ) *
          Complex.exp (Complex.I * n *
            ((Real.pi * (T_c / 2 - (⌊(T_c / 2) / T_c⌋ : ℝ) * T_c) / T_c : ℝ) : ℂ)) := by
  have hfl : (⌊(T_c / 2) / T_c⌋ : ℤ) = 0 := by
    rw [show (T_c / 2) / T_c = (1 / 2 : ℝ) by field_simp [hT.ne']]
    exact Int.floor_eq_iff.mpr (by norm_num)
  have hΦ : rangingPhase m_RG c (sinChipPulse T_c) T_c (T_c / 2) = m_RG := by
    rw [rangingPhase_sinChipPulse_eq hT, hfl, hc0, Int.cast_zero, zero_mul, sub_zero,
      sinChipPulse_half hT, mul_one, mul_one]
  have h_im_ne :
      (2 * Real.besselJ 1 m_RG) * rangingPhase m_RG c (sinChipPulse T_c) T_c (T_c / 2) ≠
        (2 * Real.besselJ 1 m_RG / m_RG) *
          rangingPhase m_RG c (sinChipPulse T_c) T_c (T_c / 2) := by
    rw [hΦ]
    intro hEq
    have hdiv : 2 * Real.besselJ 1 m_RG * m_RG = 2 * Real.besselJ 1 m_RG := by
      rwa [div_mul_cancel₀ _ hm0] at hEq
    rcases mul_eq_zero.mp (by linarith : 2 * Real.besselJ 1 m_RG * (m_RG - 1) = 0) with
      h2J | hm1_eq
    · exact hJ (by linarith)
    · exact hm1 (sub_eq_zero.mp hm1_eq)
  refine ⟨h_im_ne, ?_⟩
  rw [jacobiAnger_firstHarmonic_eq_linearizedRangingSignal hT hm0 (Or.inl (hfl.symm ▸ hc0))]
  intro hEq
  have h_im := congrArg Complex.im hEq
  rw [linearizedRangingSignal_im, linearizedRangingSignal_im] at h_im
  exact h_im_ne h_im

/-- Strict positivity $J_1(1 / 2) > 0$ proved via Poisson's integral representation. -/
theorem besselJ_one_half_pos : 0 < Real.besselJ 1 (1 / 2) := by
  rw [Real.besselJ_eq_poisson_integral (by norm_num : (-1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpref : 0 < ((1 / 2 : ℝ) / 2) ^ (1 : ℝ) /
      (Real.sqrt Real.pi * Real.Gamma ((1 : ℝ) + 1 / 2)) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by norm_num)))
  have hint_pos :
      0 < ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos ((1 / 2) * t) := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨0, by norm_num, ?_⟩
    · exact ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).mul
        (by fun_prop)).continuousOn
    · intro t ht
      have h1t : 0 ≤ (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) :=
        Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      exact mul_nonneg h1t
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · norm_num
  exact mul_pos hpref hint_pos

/-- Unconditional witness refuting the literal Footnote 2 / Figure 3 scaling
$2 J_1(m_{\mathrm{RG}}) \Phi_{\mathrm{RG}}(t)$ at $m_{\mathrm{RG}} = 1 / 2$, $T_c =
  1$, $c \equiv 1$. -/
theorem exists_jacobiAnger_printed_slope_ne_exact :
    ∃ (m_RG T_c : ℝ) (c : ℤ → ℝ),
      0 < T_c ∧ m_RG ≠ 0 ∧ m_RG ≠ 1 ∧ Real.besselJ 1 m_RG ≠ 0 ∧ c 0 = 1 ∧
      (2 * Real.besselJ 1 m_RG) * rangingPhase m_RG c (sinChipPulse T_c) T_c (T_c / 2) ≠
        (2 * Real.besselJ 1 m_RG / m_RG) *
          rangingPhase m_RG c (sinChipPulse T_c) T_c (T_c / 2) ∧
      linearizedRangingSignal (Real.besselJ 0 m_RG) (2 * Real.besselJ 1 m_RG)
          (rangingPhase m_RG c (sinChipPulse T_c) T_c) (T_c / 2) ≠
        ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
          Complex.besselJ n ((m_RG * c ⌊(T_c / 2) / T_c⌋ : ℝ) : ℂ) *
            Complex.exp (Complex.I * n *
              ((Real.pi * (T_c / 2 - (⌊(T_c / 2) / T_c⌋ : ℝ) * T_c) / T_c : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, fun _ ↦ 1, zero_lt_one, by norm_num, by norm_num,
    besselJ_one_half_pos.ne', rfl,
    jacobiAnger_printed_slope_ne_exact zero_lt_one (by norm_num) (by norm_num)
      besselJ_one_half_pos.ne' rfl⟩

/-! ### CTL imaginary input and self-noise second moment -/

/-- Imaginary component $\mathcal{N}(t) = \mathrm{Im}(\mathcal{W}(t))$ at the CTL input. -/
def ctlNoiseIm (W : ℝ → ℂ) (t : ℝ) : ℝ := (W t).im

/-- Definitional expansion of `ctlNoiseIm`. -/
theorem ctlNoiseIm_def (W : ℝ → ℂ) (t : ℝ) : ctlNoiseIm W t = (W t).im := by rw [ctlNoiseIm]

@[simp, grind =]
theorem ctlNoiseIm_apply (W : ℝ → ℂ) (t : ℝ) : ctlNoiseIm W t = (W t).im := by rw [ctlNoiseIm_def]

/-- Non-constant-envelope self-noise
$\mathcal{D}(t) = \alpha \Phi_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) \mathcal{P}(t)$. -/
noncomputable def ctlSelfNoise (α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ) (x_TM : ℝ → ℂ) (t : ℝ) : ℝ :=
  α * Φ_RG (t - τ_RG) * envelopePowerFluctuation x_TM t

/-- Definitional expansion of `ctlSelfNoise`. -/
theorem ctlSelfNoise_def (α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ) (x_TM : ℝ → ℂ) (t : ℝ) :
    ctlSelfNoise α Φ_RG τ_RG x_TM t =
      α * Φ_RG (t - τ_RG) * envelopePowerFluctuation x_TM t := by rw [ctlSelfNoise]

/-- When $\|x_{\mathrm{TM}}(t)\| = 1$, the envelope self-noise $\mathcal{D}(t)$ vanishes. -/
theorem ctlSelfNoise_of_norm_eq_one (α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    {x_TM : ℝ → ℂ} {t : ℝ} (h : ‖x_TM t‖ = 1) :
    ctlSelfNoise α Φ_RG τ_RG x_TM t = 0 := by
  rw [ctlSelfNoise_def, envelopePowerFluctuation_of_norm_eq_one h, mul_zero]

/-- Total imaginary component
$\alpha \Phi_{\mathrm{RG}}(t - \tau_{\mathrm{RG}}) + \mathcal{N}(t) + \mathcal{D}(t)$ at the CTL
input. -/
noncomputable def ctlImaginaryInput (α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (x_TM W : ℝ → ℂ) (t : ℝ) : ℝ :=
  α * Φ_RG (t - τ_RG) + ctlNoiseIm W t + ctlSelfNoise α Φ_RG τ_RG x_TM t

/-- Definitional expansion of `ctlImaginaryInput`. -/
theorem ctlImaginaryInput_def (α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (x_TM W : ℝ → ℂ) (t : ℝ) :
    ctlImaginaryInput α Φ_RG τ_RG x_TM W t =
      α * Φ_RG (t - τ_RG) + ctlNoiseIm W t + ctlSelfNoise α Φ_RG τ_RG x_TM t := by
  rw [ctlImaginaryInput]

/-- Extracting the imaginary part of the linearized cancellation output yields `ctlImaginaryInput`
(Equation (7), ``). -/
theorem im_linearized_ctl_input_eq_ctlImaginaryInput (J₀ α : ℝ) (Φ_RG : ℝ → ℝ)
    (τ_RG : ℝ) (x_TM w : ℝ → ℂ) (t : ℝ) :
    (linearizedRangingSignal J₀ α Φ_RG (t - τ_RG) + telemetryCancelledNoise x_TM w t +
        linearizedRangingSignal J₀ α Φ_RG (t - τ_RG) *
          (envelopePowerFluctuation x_TM t : ℂ)).im =
      ctlImaginaryInput α Φ_RG τ_RG x_TM (telemetryCancelledNoise x_TM w) t := by
  rw [ctlImaginaryInput_def, ctlNoiseIm_def, ctlSelfNoise_def]
  simp [Complex.add_im, Complex.mul_im, linearizedRangingSignal_im]

/-- Second moment $\mathbb{E}[\mathcal{D}(\omega, t)^2] = P \sigma_P^2$ under uncorrelated
squared ranging and envelope-fluctuation components. -/
theorem integral_ctlSelfNoise_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (α τ_RG t P σ_P_sq : ℝ) (Φ_RG : Ω → ℝ → ℝ) (x_TM : Ω → ℝ → ℂ)
    (h_uncorr :
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 * envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) =
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) *
        (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ))
    (hP : (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) = P)
    (hσ : (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) = σ_P_sq) :
    (∫ ω, ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t ^ 2 ∂μ) = P * σ_P_sq := by
  have h_sq : (fun ω ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t ^ 2) =
      fun ω ↦ (α * Φ_RG ω (t - τ_RG)) ^ 2 * envelopePowerFluctuation (x_TM ω) t ^ 2 := by
    ext ω; rw [ctlSelfNoise_def, mul_pow]
  rw [h_sq, h_uncorr, hP, hσ]

/-- Direct derivation of $\mathbb{E}[\mathcal{D}(\omega, t)^2] = P \sigma_P^2$ from `IndepFun`
of $\Phi_{\mathrm{RG}}(\omega, t - \tau_{\mathrm{RG}})$ and $x_{\mathrm{TM}}(\omega, t)$. -/
theorem integral_ctlSelfNoise_sq_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (α τ_RG t P σ_P_sq : ℝ) (Φ_RG : Ω → ℝ → ℝ) (x_TM : Ω → ℝ → ℂ)
    (h_indep : IndepFun (fun ω ↦ Φ_RG ω (t - τ_RG)) (fun ω ↦ x_TM ω t) μ)
    (hΦm : AEStronglyMeasurable (fun ω ↦ Φ_RG ω (t - τ_RG)) μ)
    (hxm : AEStronglyMeasurable (fun ω ↦ x_TM ω t) μ)
    (hP : (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) = P)
    (hσ : (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) = σ_P_sq) :
    (∫ ω, ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t ^ 2 ∂μ) = P * σ_P_sq := by
  have hsq_indep :
      IndepFun (fun ω ↦ (α * Φ_RG ω (t - τ_RG)) ^ 2) (fun ω ↦ (‖x_TM ω t‖ ^ 2 - 1) ^ 2) μ :=
    h_indep.comp (φ := fun u : ℝ ↦ (α * u) ^ 2) (ψ := fun z : ℂ ↦ (‖z‖ ^ 2 - 1) ^ 2)
      (by fun_prop) (by fun_prop)
  have h_uncorr :
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 * envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) =
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) *
        (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) := by
    simp_rw [envelopePowerFluctuation_def]
    exact hsq_indep.integral_fun_mul_eq_mul_integral ((hΦm.const_mul α).pow 2)
      (((hxm.norm.pow 2).sub aestronglyMeasurable_const).pow 2)
  exact integral_ctlSelfNoise_sq_eq μ α τ_RG t P σ_P_sq Φ_RG x_TM h_uncorr hP hσ

/-- Second moment of `ctlSelfNoise` in terms of `envelopePowerVariance`. -/
theorem integral_ctlSelfNoise_sq_eq_mul_envelopePowerVariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (α τ_RG t P : ℝ)
    (Φ_RG : Ω → ℝ → ℝ) (x_TM : Ω → ℝ → ℂ)
    (h_uncorr :
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 * envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) =
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) *
        (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ))
    (hP : (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) = P) :
    (∫ ω, ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t ^ 2 ∂μ) =
      P * envelopePowerVariance μ (fun ω ↦ x_TM ω t) :=
  integral_ctlSelfNoise_sq_eq μ α τ_RG t P (envelopePowerVariance μ (fun ω ↦ x_TM ω t))
    Φ_RG x_TM h_uncorr hP (envelopePowerVariance_process_eq μ x_TM t).symm

/-- Autocorrelation upper bound $\mathbb{E}[\mathcal{D}(t_1) \mathcal{D}(t_2)] \le P \sigma_P^2$. -/
theorem integral_ctlSelfNoise_mul_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (α τ_RG t₁ t₂ P σ_P_sq : ℝ) (Φ_RG : Ω → ℝ → ℝ) (x_TM : Ω → ℝ → ℂ)
    (h1 : Integrable (fun ω ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₁ ^ 2) μ)
    (h2 : Integrable (fun ω ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₂ ^ 2) μ)
    (h12 : Integrable (fun ω ↦
      ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₁ *
        ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₂) μ)
    (hb1 : (∫ ω, ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₁ ^ 2 ∂μ) ≤ P * σ_P_sq)
    (hb2 : (∫ ω, ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₂ ^ 2 ∂μ) ≤ P * σ_P_sq) :
    (∫ ω, ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₁ *
      ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₂ ∂μ) ≤ P * σ_P_sq :=
  integral_mul_le_of_second_moment_le μ
    (fun ω ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₁)
    (fun ω ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t₂)
    (P * σ_P_sq) h1 h2 h12 hb1 hb2

/-! ### Mid-phase integrator noise outputs and Wiener thermal noise model -/

/-- Mid-phase thermal noise output $n = \int_0^{T_c} \mathcal{N}(t) \, \mathrm{d}t$. -/
noncomputable def midPhaseThermalNoise (T_c : ℝ) (W : ℝ → ℂ) : ℝ :=
  midPhaseIntegral T_c (ctlNoiseIm W)

/-- Definitional expansion of `midPhaseThermalNoise`. -/
theorem midPhaseThermalNoise_def (T_c : ℝ) (W : ℝ → ℂ) :
    midPhaseThermalNoise T_c W = midPhaseIntegral T_c (ctlNoiseIm W) := by rw [midPhaseThermalNoise]

@[simp, grind =]
theorem midPhaseThermalNoise_zero (W : ℝ → ℂ) : midPhaseThermalNoise 0 W = 0 := by
  rw [midPhaseThermalNoise_def, midPhaseIntegral_zero]

/-- Mid-phase envelope self-noise output $\zeta = \int_0^{T_c} \mathcal{D}(t) \, \mathrm{d}t$. -/
noncomputable def midPhaseSelfNoise (T_c α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ) (x_TM : ℝ → ℂ) : ℝ :=
  midPhaseIntegral T_c (ctlSelfNoise α Φ_RG τ_RG x_TM)

/-- Definitional expansion of `midPhaseSelfNoise`. -/
theorem midPhaseSelfNoise_def (T_c α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ) (x_TM : ℝ → ℂ) :
    midPhaseSelfNoise T_c α Φ_RG τ_RG x_TM =
      midPhaseIntegral T_c (ctlSelfNoise α Φ_RG τ_RG x_TM) := by rw [midPhaseSelfNoise]

@[simp, grind =]
theorem midPhaseSelfNoise_zero (α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ) (x_TM : ℝ → ℂ) :
    midPhaseSelfNoise 0 α Φ_RG τ_RG x_TM = 0 := by
  rw [midPhaseSelfNoise_def, midPhaseIntegral_zero]

/-- Additive decomposition of the mid-phase integral of `ctlImaginaryInput`. -/
theorem midPhaseIntegral_ctlImaginaryInput (T_c α : ℝ) (Φ_RG : ℝ → ℝ) (τ_RG : ℝ)
    (x_TM W : ℝ → ℂ)
    (hΦ : IntervalIntegrable (fun t ↦ α * Φ_RG (t - τ_RG)) volume 0 T_c)
    (hN : IntervalIntegrable (ctlNoiseIm W) volume 0 T_c)
    (hD : IntervalIntegrable (ctlSelfNoise α Φ_RG τ_RG x_TM) volume 0 T_c) :
    midPhaseIntegral T_c (ctlImaginaryInput α Φ_RG τ_RG x_TM W) =
      midPhaseIntegral T_c (fun t ↦ α * Φ_RG (t - τ_RG)) +
        midPhaseThermalNoise T_c W + midPhaseSelfNoise T_c α Φ_RG τ_RG x_TM := by
  have h_eq : ctlImaginaryInput α Φ_RG τ_RG x_TM W =
      fun t ↦ (α * Φ_RG (t - τ_RG) + ctlNoiseIm W t) + ctlSelfNoise α Φ_RG τ_RG x_TM t := by
    ext t; rw [ctlImaginaryInput_def]
  rw [h_eq, midPhaseIntegral_add T_c (hΦ.add hN) hD, midPhaseIntegral_add T_c hΦ hN,
    midPhaseThermalNoise_def, midPhaseSelfNoise_def]

/-- Proved upper bound $\int \zeta(\omega)^2 \, \mathrm{d}\mu(\omega) \le P \sigma_P^2 T_c^2$
(Equation (8)) via `midPhaseIntegral_sq_le_of_second_moment_le` and `IndepFun`. -/
theorem midPhaseSelfNoise_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (T_c α τ_RG P σ_P_sq : ℝ) (Φ_RG : Ω → ℝ → ℝ) (x_TM : Ω → ℝ → ℂ) (hT : 0 ≤ T_c)
    (hD_L2 : MemLp
      (Function.uncurry (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t))
      2 (μ.prod (volume.restrict (Set.Ioc 0 T_c))))
    (h_indep : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      IndepFun (fun ω ↦ Φ_RG ω (t - τ_RG)) (fun ω ↦ x_TM ω t) μ)
    (hΦm : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      AEStronglyMeasurable (fun ω ↦ Φ_RG ω (t - τ_RG)) μ)
    (hxm : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      AEStronglyMeasurable (fun ω ↦ x_TM ω t) μ)
    (hP_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) ≤ P)
    (hσ_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) ≤ σ_P_sq) :
    (∫ ω, midPhaseSelfNoise T_c α (Φ_RG ω) τ_RG (x_TM ω) ^ 2 ∂μ) ≤
      P * σ_P_sq * T_c ^ 2 := by
  have hBound : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      (∫ ω, ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t ^ 2 ∂μ) ≤ P * σ_P_sq := by
    filter_upwards [h_indep, hΦm, hxm, hP_le, hσ_le] with t hi hΦ hx hPt hσt
    rw [integral_ctlSelfNoise_sq_eq_of_indepFun μ α τ_RG t
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ)
      (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) Φ_RG x_TM hi hΦ hx rfl rfl]
    exact mul_le_mul hPt hσt (integral_nonneg (fun _ ↦ sq_nonneg _))
      ((integral_nonneg (fun _ ↦ sq_nonneg _)).trans hPt)
  simp_rw [midPhaseSelfNoise_def]
  exact midPhaseIntegral_sq_le_of_second_moment_le μ T_c P σ_P_sq
    (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t) hT hD_L2 hBound

/-- Wiener-integral mid-phase thermal noise output
$n(\omega) = \sqrt{N_0} \int_0^{T_c} \mathrm{d}B_t(\omega)$ modeled via
`IsPreBrownianReal.wienerIntegral` on `TauCeti.Probability.timeMeasure T_c`. -/
noncomputable def wienerMidPhaseThermalNoise {Ω_n : Type*} [MeasurableSpace Ω_n]
    {μ_n : Measure Ω_n} {B : NNReal → Ω_n → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B μ_n) (T_c : NNReal) (N_0 : ℝ) (ω : Ω_n) : ℝ :=
  Real.sqrt N_0 * hB.wienerIntegral T_c (Lp.const 2 (TauCeti.Probability.timeMeasure T_c) 1) ω

/-- Definitional expansion of `wienerMidPhaseThermalNoise`. -/
theorem wienerMidPhaseThermalNoise_def {Ω_n : Type*} [MeasurableSpace Ω_n]
    {μ_n : Measure Ω_n} {B : NNReal → Ω_n → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B μ_n) (T_c : NNReal) (N_0 : ℝ) (ω : Ω_n) :
    wienerMidPhaseThermalNoise hB T_c N_0 ω =
      Real.sqrt N_0 *
        hB.wienerIntegral T_c (Lp.const 2 (TauCeti.Probability.timeMeasure T_c) 1) ω := by
  rw [wienerMidPhaseThermalNoise]

/-- Mean-zero property $\mathbb{E}[n(\omega)] = 0$ of `wienerMidPhaseThermalNoise`. -/
theorem integral_wienerMidPhaseThermalNoise_eq_zero {Ω_n : Type*} [MeasurableSpace Ω_n]
    {μ_n : Measure Ω_n} {B : NNReal → Ω_n → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B μ_n) (T_c : NNReal) (N_0 : ℝ) :
    (∫ ω, wienerMidPhaseThermalNoise hB T_c N_0 ω ∂μ_n) = 0 := by
  simp_rw [wienerMidPhaseThermalNoise_def]
  rw [integral_const_mul, hB.integral_wienerIntegral, mul_zero]

/-- Exact variance $\mathbb{E}[n(\omega)^2] = T_c N_0$ of `wienerMidPhaseThermalNoise` for
$N_0 \ge 0$. -/
theorem integral_wienerMidPhaseThermalNoise_sq {Ω_n : Type*} [MeasurableSpace Ω_n]
    {μ_n : Measure Ω_n} {B : NNReal → Ω_n → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B μ_n) (T_c : NNReal) {N_0 : ℝ} (hN : 0 ≤ N_0) :
    (∫ ω, wienerMidPhaseThermalNoise hB T_c N_0 ω ^ 2 ∂μ_n) = (T_c : ℝ) * N_0 := by
  have hL2_sq :
      (∫ ω,
        hB.wienerIntegral T_c (Lp.const 2 (TauCeti.Probability.timeMeasure T_c) 1) ω ^ 2
          ∂μ_n) = (T_c : ℝ) := by
    rw [hB.wienerIntegral_const T_c 1, one_smul]
    have hin := hB.inner_toL2 T_c T_c
    rw [min_self, L2.inner_def] at hin
    simpa [RCLike.inner_apply, sq] using hin
  have hsq : (fun ω ↦ wienerMidPhaseThermalNoise hB T_c N_0 ω ^ 2) = fun ω ↦
      N_0 * hB.wienerIntegral T_c (Lp.const 2 (TauCeti.Probability.timeMeasure T_c) 1) ω ^ 2 := by
    ext ω; rw [wienerMidPhaseThermalNoise_def, mul_pow, Real.sq_sqrt hN]
  rw [hsq, integral_const_mul, hL2_sq, mul_comm]

/-- Product-space uncorrelatedness $\mathbb{E}[n(\omega_n) \zeta(\omega_s)] = 0$. -/
theorem integral_wienerMidPhaseThermalNoise_mul_eq_zero
    {Ω_s Ω_n : Type*} [MeasurableSpace Ω_s] [MeasurableSpace Ω_n]
    (μ_s : Measure Ω_s) [SFinite μ_s]
    {μ_n : Measure Ω_n} {B : NNReal → Ω_n → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B μ_n) (T_c : NNReal) (N_0 : ℝ) (ζ : Ω_s → ℝ) :
    (∫ p : Ω_s × Ω_n,
      wienerMidPhaseThermalNoise hB T_c N_0 p.2 * ζ p.1 ∂(μ_s.prod μ_n)) = 0 := by
  have : IsProbabilityMeasure μ_n := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hswap : (fun p : Ω_s × Ω_n ↦ wienerMidPhaseThermalNoise hB T_c N_0 p.2 * ζ p.1) =
      fun p ↦ ζ p.1 * wienerMidPhaseThermalNoise hB T_c N_0 p.2 := by ext p; ring
  rw [hswap, integral_prod_mul ζ (wienerMidPhaseThermalNoise hB T_c N_0),
    integral_wienerMidPhaseThermalNoise_eq_zero, mul_zero]

private lemma integrable_midPhaseIntegral_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T_c : ℝ) (D : Ω → ℝ → ℝ) (hT : 0 ≤ T_c)
    (hD_L2 : MemLp (Function.uncurry D) 2 (μ.prod (volume.restrict (Set.Ioc 0 T_c)))) :
    Integrable (fun ω ↦ midPhaseIntegral T_c (D ω)) μ ∧
      Integrable (fun ω ↦ midPhaseIntegral T_c (D ω) ^ 2) μ := by
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 T_c)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hmeas_int : AEStronglyMeasurable (fun ω ↦ midPhaseIntegral T_c (D ω)) μ := by
    have heq : (fun ω ↦ midPhaseIntegral T_c (D ω)) = fun ω ↦ ∫ t : ℝ, D ω t ∂ν := by
      ext ω; rw [midPhaseIntegral_def, intervalIntegral.integral_of_le hT]
    rw [heq]; exact hD_L2.aestronglyMeasurable.integral_prod_right'
  have hL2_sq := hD_L2.integrable_sq
  have h_cs : ∀ᵐ ω ∂μ, midPhaseIntegral T_c (D ω) ^ 2 ≤ T_c * ∫ t : ℝ, D ω t ^ 2 ∂ν := by
    filter_upwards [hL2_sq.prod_right_ae, (hD_L2.integrable one_le_two).prod_right_ae]
      with ω hω2 hω1
    rw [midPhaseIntegral_def, intervalIntegral.integral_of_le hT]
    rcases hT.eq_or_lt with rfl | hTpos
    · simp [ν]
    · set m : ℝ := ∫ t : ℝ, D ω t ∂ν
      have hquad : 0 ≤ ∫ t : ℝ, (D ω t - m / T_c) ^ 2 ∂ν := integral_nonneg (fun _ ↦ sq_nonneg _)
      have hν_real : ν.real Set.univ = T_c := by
        simp [ν, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT]
      have hsub : (∫ t : ℝ, (D ω t - m / T_c) ^ 2 ∂ν) =
          (∫ t : ℝ, D ω t ^ 2 ∂ν) - 2 * (m / T_c) * m + T_c * (m / T_c) ^ 2 := by
        have heq : (fun t : ℝ ↦ (D ω t - m / T_c) ^ 2) =
            fun t ↦ (D ω t ^ 2 - 2 * (m / T_c) * D ω t) + (m / T_c) ^ 2 := by ext t; ring
        rw [heq,
          integral_add (f := fun t ↦ D ω t ^ 2 - 2 * (m / T_c) * D ω t) (g := fun _ ↦ (m / T_c) ^ 2)
            (hω2.sub (hω1.const_mul _)) (integrable_const _),
          integral_sub (f := fun t ↦ D ω t ^ 2) (g := fun t ↦ 2 * (m / T_c) * D ω t)
            hω2 (hω1.const_mul _),
          integral_const_mul, integral_const, smul_eq_mul, hν_real]
      rw [hsub] at hquad
      have hsimp : -2 * (m / T_c) * m + T_c * (m / T_c) ^ 2 = -(m ^ 2 / T_c) := by
        field_simp [hTpos.ne']; ring
      exact (div_le_iff₀' hTpos).mp (by linarith)
  have h2 : Integrable (fun ω ↦ midPhaseIntegral T_c (D ω) ^ 2) μ := by
    refine (hL2_sq.integral_prod_left.const_mul T_c).mono' (hmeas_int.pow 2) ?_
    filter_upwards [h_cs] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω
  have h1 : Integrable (fun ω ↦ midPhaseIntegral T_c (D ω)) μ := by
    refine (h2.add (integrable_const (1 : ℝ))).mono hmeas_int (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ midPhaseIntegral T_c (D ω) ^ 2 + 1), abs_le]
    constructor <;> nlinarith [sq_nonneg (midPhaseIntegral T_c (D ω) - 1),
      sq_nonneg (midPhaseIntegral T_c (D ω) + 1)]
  exact ⟨h1, h2⟩

private lemma endToEnd_wienerNoise_loopError_eq
    {Ω_s Ω_n : Type*} [MeasurableSpace Ω_s] [MeasurableSpace Ω_n]
    (μ_s : Measure Ω_s) [IsProbabilityMeasure μ_s]
    {μ_n : Measure Ω_n} {B : NNReal → Ω_n → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B μ_n)
    (T_c : NNReal) (α τ_RG N_0 P ε_k : ℝ) (Φ_RG : Ω_s → ℝ → ℝ) (x_TM : Ω_s → ℝ → ℂ)
    (hT : 0 ≤ (T_c : ℝ)) (hN : 0 ≤ N_0)
    (hD_L2 : MemLp (Function.uncurry (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t))
      2 (μ_s.prod (volume.restrict (Set.Ioc 0 (T_c : ℝ))))) :
    (∫ p : Ω_s × Ω_n, (loopError ε_k (wienerMidPhaseThermalNoise hB T_c N_0 p.2)
      (midPhaseSelfNoise (T_c : ℝ) α (Φ_RG p.1) τ_RG (x_TM p.1))
      (midPhaseGain P) - ε_k) ^ 2 ∂(μ_s.prod μ_n)) =
      loopErrorVariance ((T_c : ℝ) * N_0)
        (∫ ω, midPhaseSelfNoise (T_c : ℝ) α (Φ_RG ω) τ_RG (x_TM ω) ^ 2 ∂μ_s)
        (midPhaseGain P) := by
  have : IsProbabilityMeasure μ_n := (hB.hasLaw_eval 0).isProbabilityMeasure
  let n : Ω_n → ℝ := wienerMidPhaseThermalNoise hB T_c N_0
  let ζ : Ω_s → ℝ := fun ω ↦ midPhaseSelfNoise (T_c : ℝ) α (Φ_RG ω) τ_RG (x_TM ω)
  have hn_L2 : MemLp n 2 μ_n := by
    have hY := Lp.memLp
      (hB.wienerIntegral T_c (Lp.const 2 (TauCeti.Probability.timeMeasure T_c) 1))
    have heq : n = fun ω ↦ Real.sqrt N_0 *
        hB.wienerIntegral T_c (Lp.const 2 (TauCeti.Probability.timeMeasure T_c) 1) ω :=
      funext (wienerMidPhaseThermalNoise_def hB T_c N_0)
    rw [heq]; exact hY.const_mul (Real.sqrt N_0)
  have hζ_int := integrable_midPhaseIntegral_sq_of_memLp μ_s (T_c : ℝ)
    (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t) hT hD_L2
  have hζ1 : Integrable ζ μ_s := by simpa only [ζ, midPhaseSelfNoise_def] using hζ_int.1
  have hζ2 : Integrable (fun ω ↦ ζ ω ^ 2) μ_s := by
    simpa only [ζ, midPhaseSelfNoise_def] using hζ_int.2
  have hnζ : Integrable (fun p : Ω_s × Ω_n ↦ n p.2 * ζ p.1) (μ_s.prod μ_n) := by
    simpa only [mul_comm] using hζ1.mul_prod (hn_L2.integrable one_le_two)
  rw [integral_loopError_sub_sq_eq (μ_s.prod μ_n) ε_k (midPhaseGain P)
    (fun p ↦ n p.2) (fun p ↦ ζ p.1) (hn_L2.integrable_sq.comp_snd μ_s) (hζ2.comp_fst μ_n)
    hnζ (integral_wienerMidPhaseThermalNoise_mul_eq_zero μ_s hB T_c N_0 ζ)]
  have hvn : (∫ p : Ω_s × Ω_n, n p.2 ^ 2 ∂(μ_s.prod μ_n)) = (T_c : ℝ) * N_0 := by
    have h1 : (fun p : Ω_s × Ω_n ↦ n p.2 ^ 2) = fun p ↦ (1 : ℝ) * n p.2 ^ 2 := by ext p; ring
    rw [h1, integral_prod_mul (fun _ : Ω_s ↦ (1 : ℝ)) (fun ω ↦ n ω ^ 2),
      integral_const, probReal_univ, one_smul, one_mul]
    exact integral_wienerMidPhaseThermalNoise_sq hB T_c hN
  have hvζ : (∫ p : Ω_s × Ω_n, ζ p.1 ^ 2 ∂(μ_s.prod μ_n)) = ∫ ω, ζ ω ^ 2 ∂μ_s := by
    have h1 : (fun p : Ω_s × Ω_n ↦ ζ p.1 ^ 2) = fun p ↦ ζ p.1 ^ 2 * (1 : ℝ) := by ext p; ring
    rw [h1, integral_prod_mul (fun ω ↦ ζ ω ^ 2) (fun _ : Ω_n ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one]
  rw [hvn, hvζ]

/-! ### End-to-end ranging timing jitter bounds -/

/-- End-to-end ranging timing jitter bound (Equations (8)–(11)) on `(Ω_s × Ω_n, μ_s.prod μ_n)`
driven by `wienerMidPhaseThermalNoise hB T_c N_0` and independent $\Phi_{\mathrm{RG}}$ and
$x_{\mathrm{TM}}$, with zero unproved variance, Fubini, or uncorrelatedness assumptions. -/
theorem endToEnd_wienerNoise_filteredTimingVariance_le_rangingJitterUpperBound
    {Ω_s Ω_n : Type*} [MeasurableSpace Ω_s] [MeasurableSpace Ω_n]
    (μ_s : Measure Ω_s) [IsProbabilityMeasure μ_s]
    {μ_n : Measure Ω_n} {B : NNReal → Ω_n → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B μ_n)
    (T_c : NNReal) (α τ_RG N_0 P σ_P_sq ε_k : ℝ) (H : ℝ → ℂ)
    (Φ_RG : Ω_s → ℝ → ℝ) (x_TM : Ω_s → ℝ → ℂ)
    (hT : 0 < (T_c : ℝ)) (hN : 0 ≤ N_0) (hP : 0 < P)
    (hIntH : IntervalIntegrable
      (fun f ↦ ‖ctlClosedLoopTransfer (midPhaseGain P) H f‖ ^ 2) volume 0 (1 / (T_c : ℝ)))
    (hD_L2 : MemLp (Function.uncurry (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t))
      2 (μ_s.prod (volume.restrict (Set.Ioc 0 (T_c : ℝ)))))
    (h_indep : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (T_c : ℝ))),
      IndepFun (fun ω ↦ Φ_RG ω (t - τ_RG)) (fun ω ↦ x_TM ω t) μ_s)
    (hΦm : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (T_c : ℝ))),
      AEStronglyMeasurable (fun ω ↦ Φ_RG ω (t - τ_RG)) μ_s)
    (hxm : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (T_c : ℝ))),
      AEStronglyMeasurable (fun ω ↦ x_TM ω t) μ_s)
    (hP_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (T_c : ℝ))),
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ_s) ≤ P)
    (hσ_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (T_c : ℝ))),
      (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ_s) ≤ σ_P_sq) :
    filteredTimingVariance (T_c : ℝ) (midPhaseGain P) H
      (∫ p : Ω_s × Ω_n, (loopError ε_k (wienerMidPhaseThermalNoise hB T_c N_0 p.2)
        (midPhaseSelfNoise (T_c : ℝ) α (Φ_RG p.1) τ_RG (x_TM p.1))
        (midPhaseGain P) - ε_k) ^ 2 ∂(μ_s.prod μ_n)) ≤
      rangingJitterUpperBound
        (loopNoiseBandwidth (T_c : ℝ) (midPhaseGain P) H) (T_c : ℝ) N_0 P σ_P_sq := by
  rw [endToEnd_wienerNoise_loopError_eq μ_s hB T_c α τ_RG N_0 P ε_k Φ_RG x_TM hT.le hN hD_L2]
  have hvζ := midPhaseSelfNoise_sq_integral_le μ_s (T_c : ℝ) α τ_RG P σ_P_sq Φ_RG x_TM
    hT.le hD_L2 h_indep hΦm hxm hP_le hσ_le
  exact filteredTimingVariance_le_rangingJitterUpperBound H hT hP hIntH rfl hvζ

/-- End-to-end ranging timing jitter bound connecting a general mid-phase thermal noise process
and Fubini-proved self-noise bound to `rangingJitterUpperBound`. -/
theorem endToEnd_filteredTimingVariance_le_rangingJitterUpperBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T_c α τ_RG N_0 P σ_P_sq ε_k : ℝ) (H : ℝ → ℂ)
    (Φ_RG : Ω → ℝ → ℝ) (x_TM w : Ω → ℝ → ℂ) (hT : 0 < T_c) (hP : 0 < P)
    (hIntH : IntervalIntegrable
      (fun f ↦ ‖ctlClosedLoopTransfer (midPhaseGain P) H f‖ ^ 2) volume 0 (1 / T_c))
    (hn_int : Integrable
      (fun ω ↦ midPhaseThermalNoise T_c (telemetryCancelledNoise (x_TM ω) (w ω)) ^ 2) μ)
    (hζ_int : Integrable (fun ω ↦ midPhaseSelfNoise T_c α (Φ_RG ω) τ_RG (x_TM ω) ^ 2) μ)
    (hnζ_int : Integrable
      (fun ω ↦ midPhaseThermalNoise T_c (telemetryCancelledNoise (x_TM ω) (w ω)) *
        midPhaseSelfNoise T_c α (Φ_RG ω) τ_RG (x_TM ω)) μ)
    (h_uncorr_nζ :
      (∫ ω, midPhaseThermalNoise T_c (telemetryCancelledNoise (x_TM ω) (w ω)) *
        midPhaseSelfNoise T_c α (Φ_RG ω) τ_RG (x_TM ω) ∂μ) = 0)
    (hvn :
      (∫ ω, midPhaseThermalNoise T_c (telemetryCancelledNoise (x_TM ω) (w ω)) ^ 2 ∂μ) =
        T_c * N_0)
    (hD_L2 : MemLp (Function.uncurry (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t))
      2 (μ.prod (volume.restrict (Set.Ioc 0 T_c))))
    (h_indep : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      IndepFun (fun ω ↦ Φ_RG ω (t - τ_RG)) (fun ω ↦ x_TM ω t) μ)
    (hΦm : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      AEStronglyMeasurable (fun ω ↦ Φ_RG ω (t - τ_RG)) μ)
    (hxm : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      AEStronglyMeasurable (fun ω ↦ x_TM ω t) μ)
    (hP_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂μ) ≤ P)
    (hσ_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)),
      (∫ ω, envelopePowerFluctuation (x_TM ω) t ^ 2 ∂μ) ≤ σ_P_sq) :
    filteredTimingVariance T_c (midPhaseGain P) H
      (∫ ω, (loopError ε_k
        (midPhaseThermalNoise T_c (telemetryCancelledNoise (x_TM ω) (w ω)))
        (midPhaseSelfNoise T_c α (Φ_RG ω) τ_RG (x_TM ω))
        (midPhaseGain P) - ε_k) ^ 2 ∂μ) ≤
      rangingJitterUpperBound (loopNoiseBandwidth T_c (midPhaseGain P) H) T_c N_0 P σ_P_sq := by
  rw [integral_loopError_sub_sq_eq μ ε_k (midPhaseGain P)
    (fun ω ↦ midPhaseThermalNoise T_c (telemetryCancelledNoise (x_TM ω) (w ω)))
    (fun ω ↦ midPhaseSelfNoise T_c α (Φ_RG ω) τ_RG (x_TM ω))
    hn_int hζ_int hnζ_int h_uncorr_nζ]
  have hvζ := midPhaseSelfNoise_sq_integral_le μ T_c α τ_RG P σ_P_sq Φ_RG x_TM hT.le
    hD_L2 h_indep hΦm hxm hP_le hσ_le
  exact filteredTimingVariance_le_rangingJitterUpperBound H hT hP hIntH hvn hvζ

/-! ### Unconditional intended-domain end-to-end Wiener and APSK witness -/

private lemma ctlClosedLoopTransfer_const_one (K_ε f : ℝ) :
    ctlClosedLoopTransfer K_ε (fun _ ↦ 1) f = (K_ε : ℂ) / (1 + (K_ε : ℂ)) := by
  rw [ctlClosedLoopTransfer_def, mul_one]

private lemma loopNoiseBandwidth_const_one_pos' {T_c K_ε : ℝ} (hT : 0 < T_c) (hK : 0 < K_ε) :
    0 < loopNoiseBandwidth T_c K_ε (fun _ ↦ 1) := by
  rw [loopNoiseBandwidth_def]
  simp_rw [ctlClosedLoopTransfer_const_one]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h1K_ne : 1 + (K_ε : ℂ) ≠ 0 := fun heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hdiv : 0 < ‖(K_ε : ℂ) / (1 + (K_ε : ℂ))‖ :=
    norm_pos_iff.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr hK.ne') h1K_ne)
  positivity

/-- Unconditional intended-domain non-vacuity witness instantiating
`endToEnd_wienerNoise_filteredTimingVariance_le_rangingJitterUpperBound` with
`MeasureTheory.projectiveLimit ProbabilityTheory.BrownianReal.projectiveFamily`, `sinChipPulse`,
`srrcPulse`, a two-ring APSK telemetry process ($\mathbb{E}[\|x_{\mathrm{TM}}\|^2] = 1$,
$\sigma_P^2 = 1/4$), and $H \equiv 1$, exhibiting $0 < T_c, P, \sigma_P^2, N_0, B_L$ and
`theoreticalRangingJitter < rangingJitterUpperBound`. -/
theorem exists_intendedDomain_endToEnd_wiener_witness :
    ∃ (Ω_s Ω_n : Type) (_ : MeasurableSpace Ω_s) (_ : MeasurableSpace Ω_n)
      (μ_s : Measure Ω_s) (_ : IsProbabilityMeasure μ_s)
      (μ_n : Measure Ω_n) (B : NNReal → Ω_n → ℝ)
      (hB : ProbabilityTheory.IsPreBrownianReal B μ_n)
      (T_c : NNReal) (α τ_RG N_0 P σ_P_sq ε_k : ℝ) (H : ℝ → ℂ)
      (Φ_RG : Ω_s → ℝ → ℝ) (x_TM : Ω_s → ℝ → ℂ) (radii : Finset ℝ) (Ω_c : Set ℂ),
      0 < (T_c : ℝ) ∧ 0 < N_0 ∧ 0 < P ∧ 0 < σ_P_sq ∧
      0 < loopNoiseBandwidth (T_c : ℝ) (midPhaseGain P) H ∧
      IsAPSKConstellation radii Ω_c ∧ ¬ IsPSKConstellation Ω_c ∧
      (∀ ω t, x_TM ω t ∈ Ω_c) ∧
      (∀ t, (∫ ω, ‖x_TM ω t‖ ^ 2 ∂μ_s) = 1) ∧
      (∀ t, envelopePowerVariance μ_s (fun ω ↦ x_TM ω t) = σ_P_sq) ∧
      (∀ ω, Continuous (telemetrySignal (fun _ ↦ x_TM ω 0) (srrcPulse (1 / 2) 1) 1)) ∧
      0 < (∫ u : ℝ, srrcPulse (1 / 2) 1 u ^ 2) ∧
      Φ_RG = (fun _ t ↦ rangingPhase (1 / 2) (fun _ ↦ 1) (sinChipPulse (T_c : ℝ)) (T_c : ℝ) t) ∧
      H = (fun _ ↦ 1) ∧
      0 < filteredTimingVariance (T_c : ℝ) (midPhaseGain P) H
        (∫ p : Ω_s × Ω_n, (loopError ε_k (wienerMidPhaseThermalNoise hB T_c N_0 p.2)
          (midPhaseSelfNoise (T_c : ℝ) α (Φ_RG p.1) τ_RG (x_TM p.1))
          (midPhaseGain P) - ε_k) ^ 2 ∂(μ_s.prod μ_n)) ∧
      filteredTimingVariance (T_c : ℝ) (midPhaseGain P) H
        (∫ p : Ω_s × Ω_n, (loopError ε_k (wienerMidPhaseThermalNoise hB T_c N_0 p.2)
          (midPhaseSelfNoise (T_c : ℝ) α (Φ_RG p.1) τ_RG (x_TM p.1))
          (midPhaseGain P) - ε_k) ^ 2 ∂(μ_s.prod μ_n)) ≤
        rangingJitterUpperBound
          (loopNoiseBandwidth (T_c : ℝ) (midPhaseGain P) H) (T_c : ℝ) N_0 P σ_P_sq ∧
      theoreticalRangingJitter
        (loopNoiseBandwidth (T_c : ℝ) (midPhaseGain P) H) (T_c : ℝ) N_0 P <
        rangingJitterUpperBound
          (loopNoiseBandwidth (T_c : ℝ) (midPhaseGain P) H) (T_c : ℝ) N_0 P σ_P_sq := by
  have : IsProbabilityMeasure twoPointProbMeasure := isProbabilityMeasure_twoPointProbMeasure
  let μ_n : Measure (NNReal → ℝ) :=
    MeasureTheory.projectiveLimit ProbabilityTheory.BrownianReal.projectiveFamily
      ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  let B : NNReal → (NNReal → ℝ) → ℝ := fun t ω ↦ ω t
  have hB : IsPreBrownianReal B μ_n :=
    ⟨fun I ↦ ⟨(Finset.measurable_restrict I).aemeasurable,
      MeasureTheory.isProjectiveLimit_projectiveLimit
        ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily I⟩⟩
  let T_c : NNReal := 1; let m_RG : ℝ := 1 / 2
  let α : ℝ := 2 * Real.besselJ 1 m_RG / m_RG
  let τ_RG : ℝ := 0; let N_0 : ℝ := 1; let P : ℝ := (α * m_RG) ^ 2; let σ_P_sq : ℝ := 1 / 4
  let ε_k : ℝ := 0; let H : ℝ → ℂ := fun _ ↦ 1
  let Φ_RG : Bool → ℝ → ℝ := fun _ t ↦ rangingPhase m_RG (fun _ ↦ 1) (sinChipPulse 1) 1 t
  let x_TM : Bool → ℝ → ℂ := fun b _ ↦ twoRingSym b
  let radii : Finset ℝ := {Real.sqrt (1 / 2), Real.sqrt (3 / 2)}
  let Ω_c : Set ℂ := {(Real.sqrt (1 / 2) : ℂ), (Real.sqrt (3 / 2) : ℂ)}
  have hT : 0 < (T_c : ℝ) := zero_lt_one
  have hJ_pos : 0 < Real.besselJ 1 m_RG := besselJ_one_half_pos
  have hP_pos : 0 < P := by
    dsimp [P]; rw [show α * m_RG = 2 * Real.besselJ 1 m_RG by dsimp [α, m_RG]; norm_num]
    positivity
  have hBL_pos : 0 < loopNoiseBandwidth (T_c : ℝ) (midPhaseGain P) H :=
    loopNoiseBandwidth_const_one_pos' hT (midPhaseGain_pos hP_pos)
  have hAPSK : IsAPSKConstellation radii Ω_c := by
    rw [isAPSKConstellation_iff]
    refine ⟨⟨(Real.sqrt (1 / 2) : ℂ), by simp [Ω_c]⟩, ?_, ?_⟩
    · intro r hr; simp only [radii, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> positivity
    · intro z hz; simp only [Ω_c, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;>
        · rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; simp [radii]
  have hNotPSK : ¬ IsPSKConstellation Ω_c := by
    rw [isPSKConstellation_iff]; rintro ⟨_, hnorm⟩
    have h1 := hnorm (Real.sqrt (1 / 2) : ℂ) (by simp [Ω_c])
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    have hsq : Real.sqrt (1 / 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [h1]
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hIntH : IntervalIntegrable
      (fun f ↦ ‖ctlClosedLoopTransfer (midPhaseGain P) H f‖ ^ 2) volume 0 (1 / (T_c : ℝ)) := by
    simp_rw [H, ctlClosedLoopTransfer_const_one]; exact intervalIntegrable_const
  have hD_L2 : MemLp (Function.uncurry (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t))
      2 (twoPointProbMeasure.prod (volume.restrict (Set.Ioc 0 (T_c : ℝ)))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (T_c : ℝ))) := ⟨by simp⟩
    have hm_Φ : Measurable (fun p : Bool × ℝ ↦ Φ_RG p.1 (p.2 - τ_RG)) :=
      ((continuous_rangingPhase_sinChipPulse m_RG (fun _ ↦ 1) hT).comp
        ((continuous_snd : Continuous (fun p : Bool × ℝ ↦ p.2)).sub continuous_const)).measurable
    have hm_x : Measurable (fun p : Bool × ℝ ↦ twoRingSym p.1) :=
      (measurable_from_top : Measurable twoRingSym).comp measurable_fst
    have hm_D : AEStronglyMeasurable
        (Function.uncurry (fun ω t ↦ ctlSelfNoise α (Φ_RG ω) τ_RG (x_TM ω) t))
        (twoPointProbMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) (T_c : ℝ)))) :=
      ((measurable_const.mul hm_Φ).mul
        ((hm_x.norm.pow_const 2).sub measurable_const)).aestronglyMeasurable
    refine MemLp.of_bound hm_D (|α| * m_RG * (1 / 2)) (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, ctlSelfNoise_def, Real.norm_eq_abs, abs_mul, abs_mul]
    have hΦb : |Φ_RG p.1 (p.2 - τ_RG)| ≤ m_RG :=
      abs_rangingPhase_sinChipPulse_le (by norm_num [m_RG]) hT (fun _ ↦ by norm_num) _
    have hPb : |envelopePowerFluctuation (x_TM p.1) p.2| ≤ 1 / 2 := by
      rw [envelopePowerFluctuation_def]
      cases p.1
      · change |‖twoRingSym false‖ ^ 2 - 1| ≤ 1 / 2; rw [norm_sq_twoRingSym_false]; norm_num
      · change |‖twoRingSym true‖ ^ 2 - 1| ≤ 1 / 2; rw [norm_sq_twoRingSym_true]; norm_num
    calc |α| * |Φ_RG p.1 (p.2 - τ_RG)| * |envelopePowerFluctuation (x_TM p.1) p.2|
        ≤ (|α| * m_RG) * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΦb (abs_nonneg _)) hPb
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by norm_num [m_RG]))
      _ = |α| * m_RG * (1 / 2) := by ring
  have hP_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (T_c : ℝ))),
      (∫ ω, (α * Φ_RG ω (t - τ_RG)) ^ 2 ∂twoPointProbMeasure) ≤ P := by
    refine ae_of_all _ fun t ↦ ?_
    have hΦb : |Φ_RG true (t - τ_RG)| ≤ m_RG :=
      abs_rangingPhase_sinChipPulse_le (by norm_num [m_RG]) hT (fun _ ↦ by norm_num) _
    have hpt : (α * Φ_RG true (t - τ_RG)) ^ 2 ≤ P := by
      dsimp only [P]; rw [← sq_abs (α * Φ_RG true (t - τ_RG)), ← sq_abs (α * m_RG)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num [m_RG] : 0 ≤ m_RG)]
      exact mul_le_mul_of_nonneg_left hΦb (abs_nonneg _)
    rw [show (fun ω ↦ (α * Φ_RG ω (t - τ_RG)) ^ 2) =
        fun _ : Bool ↦ (α * Φ_RG true (t - τ_RG)) ^ 2 from rfl,
      integral_const, probReal_univ, one_smul]
    exact hpt
  have hbound := endToEnd_wienerNoise_filteredTimingVariance_le_rangingJitterUpperBound
    twoPointProbMeasure hB T_c α τ_RG N_0 P σ_P_sq ε_k H Φ_RG x_TM hT zero_le_one hP_pos
    hIntH hD_L2 (ae_of_all _ fun t ↦ indepFun_const_left _ (fun ω ↦ x_TM ω t))
    (ae_of_all _ fun _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ measurable_from_top.aestronglyMeasurable) hP_le
    (ae_of_all _ fun _ ↦ by
      rw [← envelopePowerVariance_process_eq]; exact envelopePowerVariance_twoRingSym.le)
  have hpos_var :
      0 < filteredTimingVariance (T_c : ℝ) (midPhaseGain P) H
        (∫ p : Bool × (NNReal → ℝ), (loopError ε_k
          (wienerMidPhaseThermalNoise hB T_c N_0 p.2)
          (midPhaseSelfNoise (T_c : ℝ) α (Φ_RG p.1) τ_RG (x_TM p.1))
          (midPhaseGain P) - ε_k) ^ 2 ∂(twoPointProbMeasure.prod μ_n)) := by
    rw [endToEnd_wienerNoise_loopError_eq twoPointProbMeasure hB T_c α τ_RG N_0 P ε_k Φ_RG x_TM
      hT.le zero_le_one hD_L2, filteredTimingVariance_eq_loopNoiseBandwidth_mul,
      loopErrorVariance_def, midPhaseGain_sq hP_pos.le]
    exact mul_pos (mul_pos hBL_pos hT) (div_pos (add_pos_of_pos_of_nonneg (mul_pos hT zero_lt_one)
      (integral_nonneg (fun _ ↦ sq_nonneg _))) (by positivity))
  refine ⟨Bool, NNReal → ℝ, inferInstance, inferInstance,
    twoPointProbMeasure, inferInstance, μ_n, B, hB, T_c, α, τ_RG, N_0, P, σ_P_sq, ε_k, H,
    Φ_RG, x_TM, radii, Ω_c, hT, zero_lt_one, hP_pos, by norm_num [σ_P_sq], hBL_pos, hAPSK,
    hNotPSK, ?_, fun _ ↦ integral_norm_sq_twoRingSym, fun _ ↦ envelopePowerVariance_twoRingSym,
    ?_, integral_srrcPulse_sq_pos (by norm_num) zero_lt_one, rfl, rfl, hpos_var, hbound, ?_⟩
  · intro ω _; cases ω <;> simp [x_TM, twoRingSym, Ω_c]
  · intro ω; exact continuous_telemetrySignal_srrc (by norm_num) zero_lt_one
      (fun _ ↦ le_refl ‖x_TM ω 0‖)
  · rw [rangingJitterUpperBound_eq_theoretical_add_floor, lt_add_iff_pos_right,
      envelopeJitterFloor_def]
    have hσ_pos : 0 < σ_P_sq := by norm_num [σ_P_sq]
    positivity

end Papers.arxiv_2104_14397
