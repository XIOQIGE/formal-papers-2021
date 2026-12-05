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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Chip Tracking Loop Linearized Model and Ranging Timing Jitter Bounds

This module formalizes the mid-phase integrator autocorrelation bound, the
linearized Chip Tracking Loop (CTL) closed-loop feedback and Parseval variance
equations, the loop noise bandwidth $B_L$, and the filtered ranging timing
variance upper bounds from Section 4 of `arXiv:2104.14397v1`.

## Main declarations

* `midPhaseIntegral`: mid-phase integration operator $\int_0^{T_c} f(t)\,\mathrm{d}t$.
* `integral_mul_le_of_second_moment_le`,
  `midPhaseIntegral_sq_eq_double_integral`, and
  `midPhaseIntegral_sq_le_of_second_moment_le`: Fubini double-integral variance
  identity and autocorrelation ceiling
  $\mathbb{E}[(\int_0^{T_c} D(\omega, t)\,\mathrm{d}t)^2] \le P \sigma_P^2 T_c^2$
  (Equation (8), ``).
* `midPhaseGain`, `loopError`, `loopErrorVariance`,
  `integral_loopError_sub_sq_eq`, and `loopErrorVariance_le`: integrator gain
  $K_\varepsilon = 2\sqrt{2P}$, linearized CTL error
  $\eta_k = \varepsilon_k + n_k / K_\varepsilon + \zeta_k / K_\varepsilon$
  (Equation (9), Figure 4), and loop error variance bound.
* `ctlClosedLoopTransfer`, `eq_ctlClosedLoopTransfer_mul_of_feedback`,
  `ctlImpulseTap`, `hasSum_norm_sq_ctlImpulseTap`, `loopNoiseBandwidth`,
  `filteredTimingVariance`, and
  `tendsto_filteredNoise_finset_secondMoment`: Figure 4 closed-loop response
  $\hat{\tau} = K_\varepsilon H / (1 + K_\varepsilon H) \cdot (\tau + v)$,
  Parseval spectral-tap identity via `hasSum_sq_fourierCoeffOn`, and
  filtered timing variance $\sigma_\tau^2$ (Equation (10), ``).
* `rangingJitterUpperBound`, `theoreticalRangingJitter`, `envelopeJitterFloor`,
  `filteredTimingVariance_le_rangingJitterUpperBound`, and
  `normalizedJitterUpperBound`: closed-form upper bound
  $\sigma_\tau^2 \le B_L T_c^2 (N_0 / (8P) + \sigma_P^2 T_c / 8)$
  (Equation (11), ``).

## Source correspondence

* Section 4 (``), Equation (8) (``):
  `midPhaseIntegral`, `integral_mul_le_of_second_moment_le`,
  `midPhaseIntegral_sq_eq_double_integral`,
  `double_intervalIntegral_autocorrelation_le`,
  `midPhaseIntegral_sq_le_of_second_moment_le`.
* Section 4, Equation (9) and Figure 4 (``):
  `midPhaseGain`, `midPhaseGain_sq`, `loopError`, `loopErrorVariance`,
  `integral_loopError_sub_sq_eq`, `loopErrorVariance_le`,
  `eq_ctlClosedLoopTransfer_mul_of_feedback`.
* Section 4, Equation (10) (``):
  `ctlClosedLoopTransfer`, `ctlImpulseTap`, `hasSum_norm_sq_ctlImpulseTap`,
  `filteredTimingVariance`, `tendsto_filteredNoise_finset_secondMoment`,
  `filteredTimingVariance_le_integral_bound`.
* Section 4, Equation (11) (``) and Section 5:
  `loopNoiseBandwidth`, `rangingJitterUpperBound`, `theoreticalRangingJitter`,
  `envelopeJitterFloor`, `filteredTimingVariance_le_rangingJitterUpperBound`,
  `normalizedJitterUpperBound_eq_inv_loopSNR_add_floor`,
  `envelopeJitterFloor_strictMono_bandwidth`,
  `rangingJitterUpperBound_sub_theoretical_mono_powerVariance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14397

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Mid-phase integrator and Fubini autocorrelation upper bound -/

/-- Mid-phase integration operator over one chip period $[0, T_c]$, modeling
$n = \int_0^{T_c} \mathcal{N}(t) \, \mathrm{d}t$ and
$\zeta = \int_0^{T_c} \mathcal{D}(t) \, \mathrm{d}t$. -/
noncomputable def midPhaseIntegral (T_c : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T_c, f t

/-- Definitional unfolding of `midPhaseIntegral`. -/
theorem midPhaseIntegral_def (T_c : ℝ) (f : ℝ → ℝ) :
    midPhaseIntegral T_c f = ∫ t in (0 : ℝ)..T_c, f t := by
  rw [midPhaseIntegral]

@[simp, grind =]
theorem midPhaseIntegral_zero (f : ℝ → ℝ) :
    midPhaseIntegral 0 f = 0 := by
  simp [midPhaseIntegral]

/-- Linearity of `midPhaseIntegral` under addition of interval-integrable signals. -/
theorem midPhaseIntegral_add (T_c : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T_c) (hg : IntervalIntegrable g volume 0 T_c) :
    midPhaseIntegral T_c (fun t ↦ f t + g t) =
      midPhaseIntegral T_c f + midPhaseIntegral T_c g :=
  intervalIntegral.integral_add hf hg

/-- Mid-phase integral of a constant signal $c$ over $[0, T_c]$ equals $T_c c$. -/
@[simp]
theorem midPhaseIntegral_const (T_c c : ℝ) :
    midPhaseIntegral T_c (fun _ ↦ c) = T_c * c := by
  simp [midPhaseIntegral]

/-- Cross-correlation upper bound: if two real-valued random variables $D_1, D_2$ on $(\Omega, \mu)$
each have second moment bounded by $C$, then their correlation
$\int_\Omega D_1(\omega) D_2(\omega) \, \mathrm{d}\mu(\omega)$ is also bounded by $C$. -/
theorem integral_mul_le_of_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D₁ D₂ : Ω → ℝ) (C : ℝ)
    (h1 : Integrable (fun ω ↦ D₁ ω ^ 2) μ)
    (h2 : Integrable (fun ω ↦ D₂ ω ^ 2) μ)
    (h12 : Integrable (fun ω ↦ D₁ ω * D₂ ω) μ)
    (hb1 : (∫ ω, D₁ ω ^ 2 ∂μ) ≤ C)
    (hb2 : (∫ ω, D₂ ω ^ 2 ∂μ) ≤ C) :
    (∫ ω, D₁ ω * D₂ ω ∂μ) ≤ C := by
  have h_pt : ∀ ω, 2 * (D₁ ω * D₂ ω) ≤ D₁ ω ^ 2 + D₂ ω ^ 2 := by
    intro ω
    have h_sq : 0 ≤ (D₁ ω - D₂ ω) ^ 2 := sq_nonneg (D₁ ω - D₂ ω)
    linarith
  have h_int_le : (∫ ω, 2 * (D₁ ω * D₂ ω) ∂μ) ≤ ∫ ω, (D₁ ω ^ 2 + D₂ ω ^ 2) ∂μ :=
    integral_mono (h12.const_mul 2) (h1.add h2) h_pt
  rw [integral_const_mul, integral_add h1 h2] at h_int_le
  linarith

/-- Double interval integral of the constant ceiling $C$ over $[0, T_c]^2$
equals $C \cdot T_c^2$. -/
theorem double_intervalIntegral_const (T_c C : ℝ) :
    (∫ _t₁ in (0 : ℝ)..T_c, ∫ _t₂ in (0 : ℝ)..T_c, C) = C * T_c ^ 2 := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Double-integral autocorrelation upper bound: if the autocorrelation kernel
$R_{\mathcal{D}}$ is bounded pointwise by $P \sigma_P^2$ on $[0, T_c]^2$ with
$0 \le T_c$, then its double integral over $[0, T_c]^2$ is bounded by
$P \sigma_P^2 T_c^2$. -/
theorem double_intervalIntegral_autocorrelation_le (T_c P σ_P_sq : ℝ) (R_D : ℝ → ℝ → ℝ)
    (hT : 0 ≤ T_c)
    (hIntOuter : IntervalIntegrable (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..T_c, R_D t₁ t₂) volume 0 T_c)
    (hIntInner : ∀ t₁ ∈ Set.Icc 0 T_c, IntervalIntegrable (fun t₂ ↦ R_D t₁ t₂) volume 0 T_c)
    (hBound : ∀ t₁ ∈ Set.Icc 0 T_c, ∀ t₂ ∈ Set.Icc 0 T_c, R_D t₁ t₂ ≤ P * σ_P_sq) :
    (∫ t₁ in (0 : ℝ)..T_c, ∫ t₂ in (0 : ℝ)..T_c, R_D t₁ t₂) ≤ P * σ_P_sq * T_c ^ 2 := by
  rw [← double_intervalIntegral_const T_c (P * σ_P_sq)]
  apply intervalIntegral.integral_mono_on hT hIntOuter intervalIntegrable_const
  intro t₁ ht₁
  exact intervalIntegral.integral_mono_on hT (hIntInner t₁ ht₁) intervalIntegrable_const
    (hBound t₁ ht₁)

private lemma integrable_triple_prod_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T_c : ℝ) (D : Ω → ℝ → ℝ)
    (hD_L2 : MemLp (Function.uncurry D) 2 (μ.prod (volume.restrict (Set.Ioc 0 T_c)))) :
    Integrable (fun q : Ω × ℝ × ℝ ↦ D q.1 q.2.1 * D q.1 q.2.2)
      (μ.prod ((volume.restrict (Set.Ioc 0 T_c)).prod (volume.restrict (Set.Ioc 0 T_c)))) := by
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 T_c)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hsq : Integrable (fun p : Ω × ℝ ↦ D p.1 p.2 ^ 2) (μ.prod ν) := hD_L2.integrable_sq
  have h1_assoc : Integrable (fun q : (Ω × ℝ) × ℝ ↦ D q.1.1 q.1.2 ^ 2) ((μ.prod ν).prod ν) :=
    hsq.comp_fst ν
  let e : (Ω × ℝ) × ℝ ≃ᵐ Ω × ℝ × ℝ := MeasurableEquiv.prodAssoc
  have he_mp : MeasurePreserving e ((μ.prod ν).prod ν) (μ.prod (ν.prod ν)) :=
    measurePreserving_prodAssoc μ ν ν
  have h1 : Integrable (fun q : Ω × ℝ × ℝ ↦ D q.1 q.2.1 ^ 2) (μ.prod (ν.prod ν)) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mp h1_assoc
  let sw : Ω × ℝ × ℝ ≃ᵐ Ω × ℝ × ℝ :=
    (MeasurableEquiv.refl Ω).prodCongr MeasurableEquiv.prodComm
  have hsw_mp : MeasurePreserving sw (μ.prod (ν.prod ν)) (μ.prod (ν.prod ν)) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have h2 : Integrable (fun q : Ω × ℝ × ℝ ↦ D q.1 q.2.2 ^ 2) (μ.prod (ν.prod ν)) :=
    (hsw_mp.integrable_comp_emb sw.measurableEmbedding).mpr h1
  have hm1 : AEStronglyMeasurable (fun q : Ω × ℝ × ℝ ↦ D q.1 q.2.1) (μ.prod (ν.prod ν)) :=
    hD_L2.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp he_mp.symm.quasiMeasurePreserving)
  have hm2 : AEStronglyMeasurable (fun q : Ω × ℝ × ℝ ↦ D q.1 q.2.2) (μ.prod (ν.prod ν)) :=
    hm1.comp_quasiMeasurePreserving hsw_mp.quasiMeasurePreserving
  refine (h1.add h2).mono (hm1.mul hm2) (ae_of_all _ fun q ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_of_nonneg (by positivity)]
  constructor <;> nlinarith [sq_nonneg (D q.1 q.2.1 - D q.1 q.2.2),
    sq_nonneg (D q.1 q.2.1 + D q.1 q.2.2)]

/-- Fubini second-moment identity for the mid-phase integral: for any jointly
square-integrable process $D$ on $\Omega \times (0, T_c]$,
$\mathbb{E}[(\int_0^{T_c} D(\omega, t)\,\mathrm{d}t)^2] =
\int_0^{T_c} \int_0^{T_c} \mathbb{E}[D(\omega, t_1) D(\omega, t_2)]\,\mathrm{d}t_2\,\mathrm{d}t_1$.
-/
theorem midPhaseIntegral_sq_eq_double_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T_c : ℝ) (D : Ω → ℝ → ℝ) (hT : 0 ≤ T_c)
    (hD_L2 : MemLp (Function.uncurry D) 2 (μ.prod (volume.restrict (Set.Ioc 0 T_c)))) :
    (∫ ω, midPhaseIntegral T_c (D ω) ^ 2 ∂μ) =
      ∫ t₁ in (0 : ℝ)..T_c, ∫ t₂ in (0 : ℝ)..T_c, ∫ ω, D ω t₁ * D ω t₂ ∂μ := by
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 T_c)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have htriple : Integrable (fun q : Ω × ℝ × ℝ ↦ D q.1 q.2.1 * D q.1 q.2.2) (μ.prod (ν.prod ν)) :=
    integrable_triple_prod_of_memLp μ T_c D hD_L2
  have hL : (∫ ω, midPhaseIntegral T_c (D ω) ^ 2 ∂μ) =
      ∫ ω, ∫ p : ℝ × ℝ, D ω p.1 * D ω p.2 ∂(ν.prod ν) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [midPhaseIntegral_def, intervalIntegral.integral_of_le hT, sq, ← integral_prod_mul]
  have hR_int : Integrable (fun p : ℝ × ℝ ↦ ∫ ω, D ω p.1 * D ω p.2 ∂μ) (ν.prod ν) :=
    htriple.integral_prod_right
  have hswap : (∫ ω, ∫ p : ℝ × ℝ, D ω p.1 * D ω p.2 ∂(ν.prod ν) ∂μ) =
      ∫ p : ℝ × ℝ, ∫ ω, D ω p.1 * D ω p.2 ∂μ ∂(ν.prod ν) :=
    integral_integral_swap htriple
  rw [hL, hswap, integral_prod _ hR_int]
  dsimp only [ν]
  simp_rw [← intervalIntegral.integral_of_le hT]

/-- Proved autocorrelation upper bound (Equation (8), ``):
for any jointly square-integrable process $D$ on $\Omega \times (0, T_c]$ whose
pointwise second moments on $(0, T_c]$ are almost everywhere bounded by $P \sigma_P^2$,
the second moment of $\zeta = \int_0^{T_c} D(\omega, t)\,\mathrm{d}t$ satisfies
$\mathbb{E}[\zeta^2] \le P \sigma_P^2 T_c^2$. -/
theorem midPhaseIntegral_sq_le_of_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T_c P σ_P_sq : ℝ) (D : Ω → ℝ → ℝ) (hT : 0 ≤ T_c)
    (hD_L2 : MemLp (Function.uncurry D) 2 (μ.prod (volume.restrict (Set.Ioc 0 T_c))))
    (hBound : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T_c)), (∫ ω, D ω t ^ 2 ∂μ) ≤ P * σ_P_sq) :
    (∫ ω, midPhaseIntegral T_c (D ω) ^ 2 ∂μ) ≤ P * σ_P_sq * T_c ^ 2 := by
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 T_c)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have htriple : Integrable (fun q : Ω × ℝ × ℝ ↦ D q.1 q.2.1 * D q.1 q.2.2) (μ.prod (ν.prod ν)) :=
    integrable_triple_prod_of_memLp μ T_c D hD_L2
  have hL : (∫ ω, midPhaseIntegral T_c (D ω) ^ 2 ∂μ) =
      ∫ p : ℝ × ℝ, ∫ ω, D ω p.1 * D ω p.2 ∂μ ∂(ν.prod ν) := by
    calc (∫ ω, midPhaseIntegral T_c (D ω) ^ 2 ∂μ)
        = ∫ ω, ∫ p : ℝ × ℝ, D ω p.1 * D ω p.2 ∂(ν.prod ν) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [midPhaseIntegral_def, intervalIntegral.integral_of_le hT, sq, ← integral_prod_mul]
      _ = ∫ p : ℝ × ℝ, ∫ ω, D ω p.1 * D ω p.2 ∂μ ∂(ν.prod ν) :=
          integral_integral_swap htriple
  have hsq_ae : ∀ᵐ t ∂ν, Integrable (fun ω ↦ D ω t ^ 2) μ := hD_L2.integrable_sq.prod_left_ae
  have h1_ae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν),
      Integrable (fun ω ↦ D ω p.1 ^ 2) μ ∧ (∫ ω, D ω p.1 ^ 2 ∂μ) ≤ P * σ_P_sq :=
    Measure.quasiMeasurePreserving_fst.ae (hsq_ae.and hBound)
  have h2_ae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν),
      Integrable (fun ω ↦ D ω p.2 ^ 2) μ ∧ (∫ ω, D ω p.2 ^ 2 ∂μ) ≤ P * σ_P_sq :=
    Measure.quasiMeasurePreserving_snd.ae (hsq_ae.and hBound)
  have h12_ae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), Integrable (fun ω ↦ D ω p.1 * D ω p.2) μ :=
    htriple.prod_left_ae
  have hae_le : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), (∫ ω, D ω p.1 * D ω p.2 ∂μ) ≤ P * σ_P_sq := by
    filter_upwards [h1_ae, h2_ae, h12_ae] with p ⟨hi1, hb1⟩ ⟨hi2, hb2⟩ hi12
    exact integral_mul_le_of_second_moment_le μ (fun ω ↦ D ω p.1) (fun ω ↦ D ω p.2)
      (P * σ_P_sq) hi1 hi2 hi12 hb1 hb2
  have hmono : (∫ p : ℝ × ℝ, ∫ ω, D ω p.1 * D ω p.2 ∂μ ∂(ν.prod ν)) ≤
      ∫ _ : ℝ × ℝ, P * σ_P_sq ∂(ν.prod ν) :=
    integral_mono_ae htriple.integral_prod_right (integrable_const _) hae_le
  have hconst : (∫ _ : ℝ × ℝ, P * σ_P_sq ∂(ν.prod ν)) = P * σ_P_sq * T_c ^ 2 := by
    rw [integral_const, smul_eq_mul, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod]
    have hν_vol : ν Set.univ = ENNReal.ofReal T_c := by
      simp [ν, Real.volume_Ioc, sub_zero]
    rw [hν_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT]
    ring
  rw [hL]
  exact hmono.trans_eq hconst

/-! ### Linearized CTL model and loop error variance -/

/-- Mid-phase integrator gain $K_\varepsilon = 2\sqrt{2P}$ as a function of the useful received
ranging power $P$ at the input of the CTL. -/
noncomputable def midPhaseGain (P : ℝ) : ℝ :=
  2 * Real.sqrt (2 * P)

/-- Definitional unfolding of `midPhaseGain`. -/
theorem midPhaseGain_def (P : ℝ) :
    midPhaseGain P = 2 * Real.sqrt (2 * P) := by
  rw [midPhaseGain]

/-- The mid-phase integrator gain $K_\varepsilon = 2\sqrt{2P}$ is always nonnegative. -/
theorem midPhaseGain_nonneg (P : ℝ) :
    0 ≤ midPhaseGain P := by
  rw [midPhaseGain_def]
  positivity

/-- For strictly positive ranging power $P > 0$, the mid-phase integrator gain
$K_\varepsilon = 2\sqrt{2P}$ is strictly positive. -/
theorem midPhaseGain_pos {P : ℝ} (hP : 0 < P) :
    0 < midPhaseGain P := by
  rw [midPhaseGain_def]
  positivity

/-- For strictly positive ranging power $P > 0$, the mid-phase integrator gain is nonzero. -/
theorem midPhaseGain_ne_zero {P : ℝ} (hP : 0 < P) :
    midPhaseGain P ≠ 0 :=
  (midPhaseGain_pos hP).ne'

/-- For nonnegative ranging power $P \ge 0$, the squared mid-phase integrator gain satisfies
$K_\varepsilon^2 = 8P$. -/
@[simp, grind =]
theorem midPhaseGain_sq {P : ℝ} (hP : 0 ≤ P) :
    midPhaseGain P ^ 2 = 8 * P := by
  have h2P : 0 ≤ 2 * P := by positivity
  calc
    midPhaseGain P ^ 2 = 4 * Real.sqrt (2 * P) ^ 2 := by
      rw [midPhaseGain_def]
      ring
    _ = 4 * (2 * P) := by rw [Real.sq_sqrt h2P]
    _ = 8 * P := by ring

/-- Linearized CTL loop error
$\eta_k = \varepsilon_k + n_k / K_\varepsilon + \zeta_k / K_\varepsilon$ at the $k$-th step, where
$\varepsilon_k$ is the phase detector output, $n_k$ is the thermal noise sample, $\zeta_k$ is the
envelope self-noise sample, and $K_\varepsilon$ is the mid-phase integrator gain. -/
noncomputable def loopError (ε_k n_k ζ_k K_ε : ℝ) : ℝ :=
  ε_k + n_k / K_ε + ζ_k / K_ε

/-- Definitional unfolding of `loopError`. -/
theorem loopError_def (ε_k n_k ζ_k K_ε : ℝ) :
    loopError ε_k n_k ζ_k K_ε = ε_k + n_k / K_ε + ζ_k / K_ε := by
  rw [loopError]

@[simp, grind =]
theorem loopError_sub_phaseDetector (ε_k n_k ζ_k K_ε : ℝ) :
    loopError ε_k n_k ζ_k K_ε - ε_k = (n_k + ζ_k) / K_ε := by
  rw [loopError_def]
  ring

/-- Linearized CTL loop error variance $\sigma_\eta^2 = (\mathrm{Var}(n_k) + \mathrm{Var}(\zeta_k))
/ K_\varepsilon^2$ for uncorrelated noise components $n_k$ and $\zeta_k$. -/
noncomputable def loopErrorVariance (var_n var_ζ K_ε : ℝ) : ℝ :=
  (var_n + var_ζ) / K_ε ^ 2

/-- Definitional unfolding of `loopErrorVariance`. -/
theorem loopErrorVariance_def (var_n var_ζ K_ε : ℝ) :
    loopErrorVariance var_n var_ζ K_ε = (var_n + var_ζ) / K_ε ^ 2 := by
  rw [loopErrorVariance]

/-- Second moment of the loop error deviation $\eta_k - \varepsilon_k$ for uncorrelated thermal
noise $n_k$ and envelope self-noise $\zeta_k$: if $\int_\Omega n_k(\omega) \zeta_k(\omega) \,
\mathrm{d}\mu(\omega) = 0$, then
$\int_\Omega (\eta_k(\omega) - \varepsilon_k)^2 \, \mathrm{d}\mu(\omega) =
(\int_\Omega n_k(\omega)^2 \, \mathrm{d}\mu(\omega) +
\int_\Omega \zeta_k(\omega)^2 \, \mathrm{d}\mu(\omega)) / K_\varepsilon^2$. -/
theorem integral_loopError_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ε_k K_ε : ℝ) (n_k ζ_k : Ω → ℝ)
    (hn : Integrable (fun ω ↦ n_k ω ^ 2) μ)
    (hζ : Integrable (fun ω ↦ ζ_k ω ^ 2) μ)
    (hnζ : Integrable (fun ω ↦ n_k ω * ζ_k ω) μ)
    (h_uncorr : (∫ ω, n_k ω * ζ_k ω ∂μ) = 0) :
    (∫ ω, (loopError ε_k (n_k ω) (ζ_k ω) K_ε - ε_k) ^ 2 ∂μ) =
      loopErrorVariance (∫ ω, n_k ω ^ 2 ∂μ) (∫ ω, ζ_k ω ^ 2 ∂μ) K_ε := by
  have h_expand :
      (fun ω ↦ (loopError ε_k (n_k ω) (ζ_k ω) K_ε - ε_k) ^ 2) =
        fun ω ↦ ((n_k ω ^ 2 + ζ_k ω ^ 2) + 2 * (n_k ω * ζ_k ω)) / K_ε ^ 2 := by
    ext ω
    rw [loopError_sub_phaseDetector]
    ring
  have hn_add_hζ : Integrable (fun ω ↦ n_k ω ^ 2 + ζ_k ω ^ 2) μ := hn.add hζ
  have h2nζ : Integrable (fun ω ↦ 2 * (n_k ω * ζ_k ω)) μ := hnζ.const_mul 2
  rw [h_expand, integral_div, integral_add hn_add_hζ h2nζ,
    integral_add hn hζ, integral_const_mul, h_uncorr, mul_zero, add_zero,
    loopErrorVariance_def]

/-- Upper bound on the CTL loop error variance $\sigma_\eta^2$ when the thermal noise variance is
$\mathrm{Var}(n_k) = T_c N_0$, the envelope self-noise variance satisfies
$\mathrm{Var}(\zeta_k) \le P \sigma_P^2 T_c^2$, and the mid-phase integrator gain is
$K_\varepsilon = 2\sqrt{2P}$ with $P > 0$. -/
theorem loopErrorVariance_le {var_n var_ζ T_c N_0 P σ_P_sq : ℝ}
    (hP : 0 < P) (hvn : var_n = T_c * N_0) (hvζ : var_ζ ≤ P * σ_P_sq * T_c ^ 2) :
    loopErrorVariance var_n var_ζ (midPhaseGain P) ≤
      T_c * (N_0 / (8 * P) + σ_P_sq * T_c / 8) := by
  rw [loopErrorVariance_def, midPhaseGain_sq hP.le]
  have h8P : 0 < 8 * P := by positivity
  have hP_ne : P ≠ 0 := hP.ne'
  calc
    (var_n + var_ζ) / (8 * P) ≤ (T_c * N_0 + P * σ_P_sq * T_c ^ 2) / (8 * P) := by
      rw [hvn]
      exact div_le_div_of_nonneg_right (by linarith) h8P.le
    _ = T_c * (N_0 / (8 * P) + σ_P_sq * T_c / 8) := by
      field_simp [hP_ne]

/-! ### Closed-loop CTL transfer function, Parseval variance, and timing jitter bounds -/

/-- Closed-loop transfer function $K_\varepsilon H(f) / (1 + K_\varepsilon H(f))$ of the linearized
Chip Tracking Loop (Figure 4) with mid-phase integrator gain $K_\varepsilon$ and loop filter
transfer function $H : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def ctlClosedLoopTransfer (K_ε : ℝ) (H : ℝ → ℂ) (f : ℝ) : ℂ :=
  ((K_ε : ℂ) * H f) / (1 + (K_ε : ℂ) * H f)

/-- Definitional unfolding of `ctlClosedLoopTransfer`. -/
theorem ctlClosedLoopTransfer_def (K_ε : ℝ) (H : ℝ → ℂ) (f : ℝ) :
    ctlClosedLoopTransfer K_ε H f = ((K_ε : ℂ) * H f) / (1 + (K_ε : ℂ) * H f) := by
  rw [ctlClosedLoopTransfer]

@[simp, grind =]
theorem ctlClosedLoopTransfer_zero_gain (H : ℝ → ℂ) (f : ℝ) :
    ctlClosedLoopTransfer 0 H f = 0 := by
  simp [ctlClosedLoopTransfer]

/-- Derivation of the closed-loop CTL transfer function from the Figure 4 feedback diagram:
solving $\hat{\tau}(f) = K_\varepsilon H(f) (\tau(f) - \hat{\tau}(f) + v(f))$ yields
$\hat{\tau}(f) = \frac{K_\varepsilon H(f)}{1 + K_\varepsilon H(f)} (\tau(f) + v(f))$. -/
theorem eq_ctlClosedLoopTransfer_mul_of_feedback (K_ε : ℝ) (H : ℝ → ℂ) (f : ℝ)
    (τ τ_hat v : ℂ) (hden : 1 + (K_ε : ℂ) * H f ≠ 0)
    (hfb : τ_hat = (K_ε : ℂ) * H f * (τ - τ_hat + v)) :
    τ_hat = ctlClosedLoopTransfer K_ε H f * (τ + v) := by
  rw [ctlClosedLoopTransfer_def]
  have h1 : (1 + (K_ε : ℂ) * H f) * τ_hat = (K_ε : ℂ) * H f * (τ + v) := by
    linear_combination hfb
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  simpa [mul_comm] using h1

/-- Discrete-time closed-loop CTL impulse response coefficients $g_m$ obtained as the
Fourier coefficients of $G(f) = K_\varepsilon H(f) / (1 + K_\varepsilon H(f))$ on
$(0, 1 / T_c]$. -/
noncomputable def ctlImpulseTap (T_c K_ε : ℝ) (H : ℝ → ℂ) (hT : 0 < T_c) (m : ℤ) : ℂ :=
  fourierCoeffOn (one_div_pos.mpr hT) (ctlClosedLoopTransfer K_ε H) m

/-- Definitional expansion of `ctlImpulseTap`. -/
theorem ctlImpulseTap_def (T_c K_ε : ℝ) (H : ℝ → ℂ) (hT : 0 < T_c) (m : ℤ) :
    ctlImpulseTap T_c K_ε H hT m =
      fourierCoeffOn (one_div_pos.mpr hT) (ctlClosedLoopTransfer K_ε H) m := by
  rw [ctlImpulseTap]

/-- Parseval identity for the closed-loop CTL impulse response: when
$G(f) = K_\varepsilon H(f) / (1 + K_\varepsilon H(f))$ is square-integrable on
$(0, 1 / T_c]$, $\sum_{m \in \mathbb{Z}} \|g_m\|^2 = T_c \int_0^{1/T_c} \|G(f)\|^2\,\mathrm{d}f$. -/
theorem hasSum_norm_sq_ctlImpulseTap {T_c K_ε : ℝ} {H : ℝ → ℂ} (hT : 0 < T_c)
    (hL2 : MemLp (ctlClosedLoopTransfer K_ε H) 2 (volume.restrict (Set.Ioc 0 (1 / T_c)))) :
    HasSum (fun m : ℤ ↦ ‖ctlImpulseTap T_c K_ε H hT m‖ ^ 2)
      (T_c * ∫ f in (0 : ℝ)..(1 / T_c), ‖ctlClosedLoopTransfer K_ε H f‖ ^ 2) := by
  have hP := hasSum_sq_fourierCoeffOn (one_div_pos.mpr hT) hL2
  simpa only [ctlImpulseTap_def, sub_zero, one_div, inv_inv, smul_eq_mul] using hP

/-- One-sided CTL loop noise bandwidth
$B_L = \int_0^{1/T_c} |K_\varepsilon H(f) / (1 + K_\varepsilon H(f))|^2 \, \mathrm{d}f$. -/
noncomputable def loopNoiseBandwidth (T_c K_ε : ℝ) (H : ℝ → ℂ) : ℝ :=
  ∫ f in (0 : ℝ)..(1 / T_c), ‖ctlClosedLoopTransfer K_ε H f‖ ^ 2

/-- Definitional unfolding of `loopNoiseBandwidth`. -/
theorem loopNoiseBandwidth_def (T_c K_ε : ℝ) (H : ℝ → ℂ) :
    loopNoiseBandwidth T_c K_ε H =
      ∫ f in (0 : ℝ)..(1 / T_c), ‖ctlClosedLoopTransfer K_ε H f‖ ^ 2 := by
  rw [loopNoiseBandwidth]

/-- For positive chip period $T_c > 0$, the CTL loop noise bandwidth $B_L$ is nonnegative. -/
theorem loopNoiseBandwidth_nonneg {T_c : ℝ} (K_ε : ℝ) (H : ℝ → ℂ) (hT : 0 < T_c) :
    0 ≤ loopNoiseBandwidth T_c K_ε H := by
  rw [loopNoiseBandwidth_def]
  have h_inv : 0 ≤ 1 / T_c := by positivity
  exact intervalIntegral.integral_nonneg h_inv (fun f _ ↦ sq_nonneg _)

/-- Filtered ranging timing variance
$\sigma_\tau^2 = T_c \int_0^{1/T_c} |K_\varepsilon H(f) / (1 + K_\varepsilon H(f))|^2
\sigma_\eta^2 \, \mathrm{d}f$ obtained by passing a white loop-error process of variance
$\sigma_\eta^2$ through the linearized CTL. -/
noncomputable def filteredTimingVariance (T_c K_ε : ℝ) (H : ℝ → ℂ) (σ_η_sq : ℝ) : ℝ :=
  T_c * ∫ f in (0 : ℝ)..(1 / T_c), ‖ctlClosedLoopTransfer K_ε H f‖ ^ 2 * σ_η_sq

/-- Definitional unfolding of `filteredTimingVariance`. -/
theorem filteredTimingVariance_def (T_c K_ε : ℝ) (H : ℝ → ℂ) (σ_η_sq : ℝ) :
    filteredTimingVariance T_c K_ε H σ_η_sq =
      T_c * ∫ f in (0 : ℝ)..(1 / T_c), ‖ctlClosedLoopTransfer K_ε H f‖ ^ 2 * σ_η_sq := by
  rw [filteredTimingVariance]

/-- Factoring the constant loop-error variance $\sigma_\eta^2$ out of `filteredTimingVariance`
expresses the ranging timing variance directly as $B_L T_c \sigma_\eta^2$. -/
theorem filteredTimingVariance_eq_loopNoiseBandwidth_mul (T_c K_ε : ℝ) (H : ℝ → ℂ)
    (σ_η_sq : ℝ) :
    filteredTimingVariance T_c K_ε H σ_η_sq =
      loopNoiseBandwidth T_c K_ε H * T_c * σ_η_sq := by
  rw [filteredTimingVariance_def, intervalIntegral.integral_mul_const, ← loopNoiseBandwidth_def]
  ring

/-- Second moment of a finite closed-loop tap filter output $\sum_{m \in s} g_m v_m$
for an uncorrelated stationary white loop-error sequence $v_m$ of variance $\sigma_\eta^2$. -/
theorem integral_finset_sum_ctlImpulseTap_mul_noise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {T_c K_ε σ_η_sq : ℝ} (H : ℝ → ℂ) (hT : 0 < T_c)
    (v : ℤ → Ω → ℝ) (s : Finset ℤ)
    (hv_int : ∀ m ∈ s, ∀ n ∈ s, Integrable (fun ω ↦ v m ω * v n ω) μ)
    (hv_sq : ∀ m ∈ s, (∫ ω, v m ω ^ 2 ∂μ) = σ_η_sq)
    (hv_uncorr : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → (∫ ω, v m ω * v n ω ∂μ) = 0) :
    (∫ ω, ‖∑ m ∈ s, ctlImpulseTap T_c K_ε H hT m * (v m ω : ℂ)‖ ^ 2 ∂μ) =
      (∑ m ∈ s, ‖ctlImpulseTap T_c K_ε H hT m‖ ^ 2) * σ_η_sq := by
  set g : ℤ → ℂ := ctlImpulseTap T_c K_ε H hT
  have hnorm : ∀ ω, ‖∑ m ∈ s, g m * (v m ω : ℂ)‖ ^ 2 =
      ∑ m ∈ s, ∑ n ∈ s, (g m * star (g n)).re * (v m ω * v n ω) := by
    intro ω
    have hns : (‖∑ m ∈ s, g m * (v m ω : ℂ)‖ ^ 2 : ℝ) =
        ((∑ m ∈ s, g m * (v m ω : ℂ)) * star (∑ n ∈ s, g n * (v n ω : ℂ))).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hns, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [star_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmul : g m * (v m ω : ℂ) * star (g n * (v n ω : ℂ)) =
        (g m * star (g n)) * (((v m ω * v n ω : ℝ) : ℂ)) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hnorm]
  have hint_inner : ∀ m ∈ s, Integrable
      (fun ω ↦ ∑ n ∈ s, (g m * star (g n)).re * (v m ω * v n ω)) μ := fun m hm ↦
    integrable_finsetSum s fun n hn ↦ (hv_int m hm n hn).const_mul _
  rw [integral_finsetSum s hint_inner]
  have hdiag : ∀ m ∈ s, (∫ ω, ∑ n ∈ s, (g m * star (g n)).re * (v m ω * v n ω) ∂μ) =
      ‖g m‖ ^ 2 * σ_η_sq := by
    intro m hm
    rw [integral_finsetSum s fun n hn ↦ (hv_int m hm n hn).const_mul _]
    have hterm : ∀ n ∈ s,
        (∫ ω, (g m * star (g n)).re * (v m ω * v n ω) ∂μ) =
          if n = m then ‖g m‖ ^ 2 * σ_η_sq else 0 := by
      intro n hn
      rw [integral_const_mul]
      by_cases hnm : n = m
      · subst hnm
        have hsq : (fun ω ↦ v n ω * v n ω) = fun ω ↦ v n ω ^ 2 := by ext ω; ring
        have hgre : (g n * star (g n)).re = ‖g n‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hgre, hsq, hv_sq n hn]
        simp
      · simp [hnm, hv_uncorr m hm n hn (Ne.symm hnm)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hm]
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul]

/-- Derivation of Equation (10) (``) via Parseval's identity:
the finite-tap filtered variances of an uncorrelated white loop-error sequence
`v` of variance `σ_η_sq` converge along `s : Finset ℤ` to
`filteredTimingVariance T_c K_ε H σ_η_sq`. -/
theorem tendsto_filteredNoise_finset_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {T_c K_ε σ_η_sq : ℝ} (H : ℝ → ℂ) (hT : 0 < T_c)
    (hL2 : MemLp (ctlClosedLoopTransfer K_ε H) 2 (volume.restrict (Set.Ioc 0 (1 / T_c))))
    (v : ℤ → Ω → ℝ)
    (hv_int : ∀ m n : ℤ, Integrable (fun ω ↦ v m ω * v n ω) μ)
    (hv_sq : ∀ m : ℤ, (∫ ω, v m ω ^ 2 ∂μ) = σ_η_sq)
    (hv_uncorr : ∀ m n : ℤ, m ≠ n → (∫ ω, v m ω * v n ω ∂μ) = 0) :
    Tendsto
      (fun s : Finset ℤ ↦
        ∫ ω, ‖∑ m ∈ s, ctlImpulseTap T_c K_ε H hT m * (v m ω : ℂ)‖ ^ 2 ∂μ)
      atTop (𝓝 (filteredTimingVariance T_c K_ε H σ_η_sq)) := by
  have hsum := (hasSum_norm_sq_ctlImpulseTap hT hL2).mul_right σ_η_sq
  have heq : (T_c * ∫ f in (0 : ℝ)..(1 / T_c), ‖ctlClosedLoopTransfer K_ε H f‖ ^ 2) * σ_η_sq =
      filteredTimingVariance T_c K_ε H σ_η_sq := by
    rw [filteredTimingVariance_eq_loopNoiseBandwidth_mul, loopNoiseBandwidth_def]
    ring
  rw [heq] at hsum
  refine hsum.congr' (Eventually.of_forall fun s ↦ ?_)
  rw [← Finset.sum_mul]
  exact (integral_finset_sum_ctlImpulseTap_mul_noise μ H hT v s
    (fun m _ n _ ↦ hv_int m n) (fun m _ ↦ hv_sq m) (fun m _ n _ h ↦ hv_uncorr m n h)).symm

/-- Integral upper bound on the filtered ranging timing variance $\sigma_\tau^2$:
under $\mathrm{Var}(n_k) = T_c N_0$, $\mathrm{Var}(\zeta_k) \le P \sigma_P^2 T_c^2$, and
$K_\varepsilon = 2\sqrt{2P}$,
$\sigma_\tau^2 \le T_c \int_0^{1/T_c} |K_\varepsilon H(f) / (1 + K_\varepsilon H(f))|^2 \cdot
T_c (N_0 / (8P) + \sigma_P^2 T_c / 8) \, \mathrm{d}f$. -/
theorem filteredTimingVariance_le_integral_bound {T_c N_0 P σ_P_sq var_n var_ζ : ℝ}
    (H : ℝ → ℂ) (hT : 0 < T_c) (hP : 0 < P)
    (hInt : IntervalIntegrable
      (fun f ↦ ‖ctlClosedLoopTransfer (midPhaseGain P) H f‖ ^ 2) volume 0 (1 / T_c))
    (hvn : var_n = T_c * N_0) (hvζ : var_ζ ≤ P * σ_P_sq * T_c ^ 2) :
    filteredTimingVariance T_c (midPhaseGain P) H
        (loopErrorVariance var_n var_ζ (midPhaseGain P)) ≤
      T_c * ∫ f in (0 : ℝ)..(1 / T_c),
        ‖ctlClosedLoopTransfer (midPhaseGain P) H f‖ ^ 2 *
          (T_c * (N_0 / (8 * P) + σ_P_sq * T_c / 8)) := by
  rw [filteredTimingVariance_def]
  apply mul_le_mul_of_nonneg_left _ hT.le
  have h_inv : 0 ≤ 1 / T_c := by positivity
  have h_var :
      loopErrorVariance var_n var_ζ (midPhaseGain P) ≤
        T_c * (N_0 / (8 * P) + σ_P_sq * T_c / 8) :=
    loopErrorVariance_le hP hvn hvζ
  apply intervalIntegral.integral_mono_on h_inv (hInt.mul_const _) (hInt.mul_const _)
  intro f _
  exact mul_le_mul_of_nonneg_left h_var (sq_nonneg _)

/-- Closed-form upper bound $B_L T_c^2 (N_0 / (8P) + \sigma_P^2 T_c / 8)$ on the ranging timing
variance $\sigma_\tau^2$ in the presence of thermal noise and non-constant-envelope self-noise. -/
noncomputable def rangingJitterUpperBound (B_L T_c N_0 P σ_P_sq : ℝ) : ℝ :=
  B_L * T_c ^ 2 * (N_0 / (8 * P) + σ_P_sq * T_c / 8)

/-- Definitional unfolding of `rangingJitterUpperBound`. -/
theorem rangingJitterUpperBound_def (B_L T_c N_0 P σ_P_sq : ℝ) :
    rangingJitterUpperBound B_L T_c N_0 P σ_P_sq =
      B_L * T_c ^ 2 * (N_0 / (8 * P) + σ_P_sq * T_c / 8) := by
  rw [rangingJitterUpperBound]

/-- Classical constant-envelope theoretical PN ranging timing variance
$B_L T_c^2 (N_0 / (8P))$ due solely to AWGN thermal noise. -/
noncomputable def theoreticalRangingJitter (B_L T_c N_0 P : ℝ) : ℝ :=
  B_L * T_c ^ 2 * (N_0 / (8 * P))

/-- Definitional unfolding of `theoreticalRangingJitter`. -/
theorem theoreticalRangingJitter_def (B_L T_c N_0 P : ℝ) :
    theoreticalRangingJitter B_L T_c N_0 P = B_L * T_c ^ 2 * (N_0 / (8 * P)) := by
  rw [theoreticalRangingJitter]

/-- Non-constant-envelope self-noise ranging timing jitter floor
$B_L T_c^2 (\sigma_P^2 T_c / 8)$ proportional to the normalized power variance $\sigma_P^2$ and
loop noise bandwidth $B_L$. -/
noncomputable def envelopeJitterFloor (B_L T_c σ_P_sq : ℝ) : ℝ :=
  B_L * T_c ^ 2 * (σ_P_sq * T_c / 8)

/-- Definitional unfolding of `envelopeJitterFloor`. -/
theorem envelopeJitterFloor_def (B_L T_c σ_P_sq : ℝ) :
    envelopeJitterFloor B_L T_c σ_P_sq = B_L * T_c ^ 2 * (σ_P_sq * T_c / 8) := by
  rw [envelopeJitterFloor]

/-- The spectral-integral upper bound on $\sigma_\tau^2$ evaluates in closed form to
`rangingJitterUpperBound` with $B_L = \mathrm{loopNoiseBandwidth}(T_c, K_\varepsilon, H)$. -/
theorem integral_bound_eq_rangingJitterUpperBound (T_c N_0 P σ_P_sq K_ε : ℝ) (H : ℝ → ℂ) :
    (T_c * ∫ f in (0 : ℝ)..(1 / T_c),
        ‖ctlClosedLoopTransfer K_ε H f‖ ^ 2 *
          (T_c * (N_0 / (8 * P) + σ_P_sq * T_c / 8))) =
      rangingJitterUpperBound (loopNoiseBandwidth T_c K_ε H) T_c N_0 P σ_P_sq := by
  rw [intervalIntegral.integral_mul_const, ← loopNoiseBandwidth_def, rangingJitterUpperBound_def]
  ring

/-- Main closed-form upper bound on the filtered ranging timing variance:
$\sigma_\tau^2 \le B_L T_c^2 (N_0 / (8P) + \sigma_P^2 T_c / 8)$. -/
theorem filteredTimingVariance_le_rangingJitterUpperBound
    {T_c N_0 P σ_P_sq var_n var_ζ : ℝ} (H : ℝ → ℂ) (hT : 0 < T_c) (hP : 0 < P)
    (hInt : IntervalIntegrable
      (fun f ↦ ‖ctlClosedLoopTransfer (midPhaseGain P) H f‖ ^ 2) volume 0 (1 / T_c))
    (hvn : var_n = T_c * N_0) (hvζ : var_ζ ≤ P * σ_P_sq * T_c ^ 2) :
    filteredTimingVariance T_c (midPhaseGain P) H
        (loopErrorVariance var_n var_ζ (midPhaseGain P)) ≤
      rangingJitterUpperBound (loopNoiseBandwidth T_c (midPhaseGain P) H) T_c N_0 P σ_P_sq := by
  rw [← integral_bound_eq_rangingJitterUpperBound]
  exact filteredTimingVariance_le_integral_bound H hT hP hInt hvn hvζ

/-! ### Additive decomposition, normalized jitter, and bandwidth/modulation scaling -/

/-- Additive decomposition of `rangingJitterUpperBound` into the classical constant-envelope
thermal ranging jitter and the non-constant-envelope self-noise jitter floor. -/
theorem rangingJitterUpperBound_eq_theoretical_add_floor (B_L T_c N_0 P σ_P_sq : ℝ) :
    rangingJitterUpperBound B_L T_c N_0 P σ_P_sq =
      theoreticalRangingJitter B_L T_c N_0 P + envelopeJitterFloor B_L T_c σ_P_sq := by
  rw [rangingJitterUpperBound_def, theoreticalRangingJitter_def, envelopeJitterFloor_def]
  ring

/-- When the normalized power variance vanishes ($\sigma_P^2 = 0$, constant-envelope modulation),
the ranging timing jitter upper bound reduces identically to the classical theoretical PN ranging
jitter $B_L T_c^2 N_0 / (8P)$. -/
@[simp, grind =]
theorem rangingJitterUpperBound_zero_powerVariance (B_L T_c N_0 P : ℝ) :
    rangingJitterUpperBound B_L T_c N_0 P 0 = theoreticalRangingJitter B_L T_c N_0 P := by
  rw [rangingJitterUpperBound_def, theoreticalRangingJitter_def]
  ring

/-- Chip-period-normalized ranging timing jitter upper bound
$\sigma_\tau^2 / T_c^2 \le B_L (N_0 / (8P) + \sigma_P^2 T_c / 8)$. -/
noncomputable def normalizedJitterUpperBound (B_L T_c N_0 P σ_P_sq : ℝ) : ℝ :=
  B_L * (N_0 / (8 * P) + σ_P_sq * T_c / 8)

/-- Definitional unfolding of `normalizedJitterUpperBound`. -/
theorem normalizedJitterUpperBound_def (B_L T_c N_0 P σ_P_sq : ℝ) :
    normalizedJitterUpperBound B_L T_c N_0 P σ_P_sq =
      B_L * (N_0 / (8 * P) + σ_P_sq * T_c / 8) := by
  rw [normalizedJitterUpperBound]

/-- Dividing `rangingJitterUpperBound` by $T_c^2$ (for $T_c \ne 0$) yields
`normalizedJitterUpperBound`. -/
theorem rangingJitterUpperBound_div_chipPeriod_sq {B_L T_c N_0 P σ_P_sq : ℝ} (hT : T_c ≠ 0) :
    rangingJitterUpperBound B_L T_c N_0 P σ_P_sq / T_c ^ 2 =
      normalizedJitterUpperBound B_L T_c N_0 P σ_P_sq := by
  rw [rangingJitterUpperBound_def, normalizedJitterUpperBound_def]
  have hT2 : T_c ^ 2 ≠ 0 := pow_ne_zero 2 hT
  field_simp [hT2]

/-- Expression of the chip-period-normalized jitter upper bound in terms of the loop
signal-to-noise ratio $\mathrm{SNR}_L = P / (N_0 B_L)$:
$\sigma_\tau^2 / T_c^2 \le 1 / (8 \cdot (P / (N_0 B_L))) + B_L T_c \sigma_P^2 / 8$. -/
theorem normalizedJitterUpperBound_eq_inv_loopSNR_add_floor {B_L T_c N_0 P σ_P_sq : ℝ}
    (hB : B_L ≠ 0) (hN : N_0 ≠ 0) :
    normalizedJitterUpperBound B_L T_c N_0 P σ_P_sq =
      1 / (8 * (P / (N_0 * B_L))) + B_L * T_c * σ_P_sq / 8 := by
  have hNB : N_0 * B_L ≠ 0 := mul_ne_zero hN hB
  rw [normalizedJitterUpperBound_def,
    ← mul_div_mul_right 1 (8 * (P / (N_0 * B_L))) hNB,
    mul_assoc 8 (P / (N_0 * B_L)) (N_0 * B_L),
    div_mul_cancel₀ P hNB]
  ring

/-- For positive chip period $T_c > 0$ and strictly positive envelope power variance
$\sigma_P^2 > 0$, the non-constant-envelope self-noise jitter floor is strictly increasing in the
loop noise bandwidth $B_L$ (so narrowing $B_L$ strictly reduces the jitter floor). -/
theorem envelopeJitterFloor_strictMono_bandwidth {B₁ B₂ T_c σ_P_sq : ℝ}
    (hT : 0 < T_c) (hσ : 0 < σ_P_sq) (hB : B₁ < B₂) :
    envelopeJitterFloor B₁ T_c σ_P_sq < envelopeJitterFloor B₂ T_c σ_P_sq := by
  rw [envelopeJitterFloor_def, envelopeJitterFloor_def]
  have h_factor : 0 < T_c ^ 2 * (σ_P_sq * T_c / 8) := by positivity
  calc
    B₁ * T_c ^ 2 * (σ_P_sq * T_c / 8) = B₁ * (T_c ^ 2 * (σ_P_sq * T_c / 8)) := by ring
    _ < B₂ * (T_c ^ 2 * (σ_P_sq * T_c / 8)) := mul_lt_mul_of_pos_right hB h_factor
    _ = B₂ * T_c ^ 2 * (σ_P_sq * T_c / 8) := by ring

/-- Monotonicity of the excess ranging jitter gap above the constant-envelope theoretical jitter in
the normalized power variance $\sigma_P^2$: smaller $\sigma_P^2$ yields a tighter upper bound
relative to the constant-envelope theoretical curve. -/
theorem rangingJitterUpperBound_sub_theoretical_mono_powerVariance
    {B_L T_c N_0 P σ₁ σ₂ : ℝ} (hB : 0 ≤ B_L) (hT : 0 ≤ T_c) (hσ : σ₁ ≤ σ₂) :
    rangingJitterUpperBound B_L T_c N_0 P σ₁ - theoreticalRangingJitter B_L T_c N_0 P ≤
      rangingJitterUpperBound B_L T_c N_0 P σ₂ - theoreticalRangingJitter B_L T_c N_0 P := by
  rw [rangingJitterUpperBound_eq_theoretical_add_floor,
    rangingJitterUpperBound_eq_theoretical_add_floor, add_sub_cancel_left, add_sub_cancel_left,
    envelopeJitterFloor_def, envelopeJitterFloor_def]
  have hBT : 0 ≤ B_L * T_c ^ 2 := by positivity
  apply mul_le_mul_of_nonneg_left _ hBT
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσ hT) (by norm_num)

end Papers.arxiv_2104_14397
