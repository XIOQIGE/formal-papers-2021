module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Papers.arxiv_2111_00908.BetheSalpeter
public import Papers.arxiv_2111_00908.IterativeSpinFlipBasic

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Two-Point Approximation in a One-Band Model and Momentum-Matsubara Reduction

Formalization of Sec. III.C ("Two-point approximation in a one-band model") of Sjöstrand and
Aryasetiawan (`arXiv:2111.00908v1`): BZ averages `\label{Wloc}`–`\label{Wcool}`, polarization
`\label{conpol}`–`\label{locG}`, KMS cancellation, thermal Green's function `\label{ost}`–
`\label{finalG}`, two-point contraction `\label{najsestnew}`–`\label{secondd}`, two-point BSE
`\label{eqgreatnew}`–`\label{littler}`, and Fourier-Matsubara reductions `\label{eqgreatnew2}`–
`\label{najsestnew3}` under standard Lean axioms.

## Main declarations

* `avgBzCorrW`, `integral_halfPeriod_eq_zero_to_period`, `localTMatrixWdot`,
  `twoPointFactorizedPolarization`, `integral_neg_period_to_period_eq_zero_of_antiperiodic_Icc`
* `thermalFreeGreen`, `thermalFreeGreen_add_period`,
  `integral_thermalFreeGreen_neg_beta_beta_eq_zero`, `fermiWeightFromOst2`,
  `fermiWeightFromOst2_eq_fermiDistribution_sub_half_div_abs`, `abs_avgLocalGreen_le`
* `localHubbardShiftU'`, `spinFlipCorrCorrection`, `twoPointReducedSpinFlipVertex`,
  `twoPointReducedSpinFlipVertex_eq_contraction`
* `fockTwoPointBSE`, `renormTwoPointBSE`, `renormTwoPointBSE_of_betheSalpeter`,
  `dft_renormTwoPointBSE_eq_renormSusceptRatio`, `spinFlipSelfEnergyMatsubara_eq_dft_matsubara`

## Source correspondence

* `arXiv:2111.00908v1`, Sec. III.C (`\label{twopoint}`, lines 491–554):
  `\label{Wloc}`–`\label{Wcool}`, `\label{conpol}`–`\label{locG}`, `\label{ost}`–`\label{finalG}`,
  `\label{najsestnew}`–`\label{secondd}`, `\label{eqgreatnew}`–`\label{littler}`,
  `\label{eqgreatnew2}`, and `\label{najsestnew3}`.

-/

public section

namespace Papers.arxiv_2111_00908

open Complex Matrix MeasureTheory
open scoped BigOperators

/-! ### 1. Imaginary-Time Two-Point Averages, Periodicity, and KMS Cancellation -/

/-- Brillouin-zone and half-period imaginary-time average $\overline{\mathcal{W}}_c$
(`\label{Wcool}`). -/
noncomputable def avgBzCorrW {K : Type*} [MeasurableSpace K]
    (μBZ : Measure K) (β : ℝ) (Wc : K → ℝ → ℂ) : ℂ :=
  ∫ τ in (-β / 2)..(β / 2), ∫ k, Wc k τ ∂μBZ

theorem avgBzCorrW_def {K : Type*} [MeasurableSpace K] (μBZ : Measure K) (β : ℝ) (Wc : K → ℝ → ℂ) :
    avgBzCorrW μBZ β Wc = ∫ τ in (-β / 2)..(β / 2), ∫ k, Wc k τ ∂μBZ := (rfl)

@[simp] theorem avgBzCorrW_apply {K : Type*} [MeasurableSpace K]
    (μBZ : Measure K) (β : ℝ) (Wc : K → ℝ → ℂ) :
    avgBzCorrW μBZ β Wc = ∫ τ in (-β / 2)..(β / 2), ∫ k, Wc k τ ∂μBZ := (rfl)

/-- For any $\beta$-periodic function $f : \mathbb{R} \to E$, $\int_{-\beta/2}^{\beta/2} f(\tau)
\,d\tau = \int_0^\beta f(\tau)\,d\tau$ (`\label{Wcool}`). -/
theorem integral_halfPeriod_eq_zero_to_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {β : ℝ} (hper : ∀ τ : ℝ, f (τ + β) = f τ) :
    ∫ τ in (-β / 2)..(β / 2), f τ = ∫ τ in (0 : ℝ)..β, f τ := by
  have hp : Function.Periodic f β := hper
  simpa [show -β / 2 + β = β / 2 by ring, zero_add] using hp.intervalIntegral_add_eq (-β / 2) 0

/-- Local one-point T-matrix replacement $\delta_{12}(\mathcal{U} + \overline{\mathcal{W}}_c)$
(`\label{Wloc}`). -/
def localTMatrixWdot {X : Type*} [DecidableEq X] (U Wbar : ℂ) : Matrix X X ℂ :=
  Matrix.of fun x₁ x₂ ↦ if x₁ = x₂ then U + Wbar else 0

theorem localTMatrixWdot_def {X : Type*} [DecidableEq X] (U Wbar : ℂ) :
    localTMatrixWdot (X := X) U Wbar =
      Matrix.of fun x₁ x₂ ↦ if x₁ = x₂ then U + Wbar else 0 := (rfl)

@[simp] theorem localTMatrixWdot_apply {X : Type*} [DecidableEq X] (U Wbar : ℂ) (x₁ x₂ : X) :
    localTMatrixWdot U Wbar x₁ x₂ = if x₁ = x₂ then U + Wbar else 0 := (rfl)

/-- Two-point factorized free electron-hole polarization kernel
$\delta_{12} \delta_{34} \overline{\mathcal{G}}_\sigma \overline{\mathcal{G}}_{\sigma'}$
(`\label{conpol}`). -/
def twoPointFactorizedPolarization {X : Type*} [DecidableEq X]
    (Gbar : Spin → ℝ) : FourPointKernel X :=
  Matrix.of fun ⟨⟨x₁, σ₁⟩, ⟨x₃, σ₂⟩⟩ ⟨⟨x₂, σ₃⟩, ⟨x₄, σ₄⟩⟩ ↦
    if x₁ = x₂ ∧ x₃ = x₄ ∧ σ₁ = σ₃ ∧ σ₂ = σ₄ then (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) else 0

theorem twoPointFactorizedPolarization_def {X : Type*} [DecidableEq X] (Gbar : Spin → ℝ) :
    twoPointFactorizedPolarization (X := X) Gbar =
      Matrix.of fun ⟨⟨x₁, σ₁⟩, ⟨x₃, σ₂⟩⟩ ⟨⟨x₂, σ₃⟩, ⟨x₄, σ₄⟩⟩ ↦
        if x₁ = x₂ ∧ x₃ = x₄ ∧ σ₁ = σ₃ ∧ σ₂ = σ₄ then (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) else 0 := (rfl)

@[simp] theorem twoPointFactorizedPolarization_apply {X : Type*} [DecidableEq X]
    (Gbar : Spin → ℝ) (x₁ x₂ x₃ x₄ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    twoPointFactorizedPolarization Gbar ((x₁, σ₁), (x₃, σ₂)) ((x₂, σ₃), (x₄, σ₄)) =
      if x₁ = x₂ ∧ x₃ = x₄ ∧ σ₁ = σ₃ ∧ σ₂ = σ₄ then (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) else 0 := (rfl)

/-- KMS antiperiodicity cancellation (line 506): if $\beta \ge 0$, $G(\tau + \beta) = -G(\tau)$ on
$(-\beta, 0)$, and $G$ is interval-integrable on $[-\beta, \beta]$, then
$\int_{-\beta}^{\beta} G(\tau)\,d\tau = 0$. -/
theorem integral_neg_period_to_period_eq_zero_of_antiperiodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} {β : ℝ} (hβ : 0 ≤ β) (hanti : ∀ τ ∈ Set.Ioo (-β) 0, G (τ + β) = -G τ)
    (hint : IntervalIntegrable G volume (-β) β) :
    ∫ τ in (-β)..β, G τ = 0 := by
  have hmem0 : (0 : ℝ) ∈ Set.uIcc (-β) β := Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hβ⟩)
  have hshift : ∫ τ in (0 : ℝ)..β, G τ = -∫ τ in (-β)..0, G τ := by
    have hcomp : ∫ τ in (-β)..0, G (τ + β) = ∫ τ in (0 : ℝ)..β, G τ := by
      simp [intervalIntegral.integral_comp_add_right]
    rw [← hcomp]
    have hne : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    have hae : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (-β) 0 → G (τ + β) = -G τ := by
      filter_upwards [hne] with τ hτ0 hτ
      rw [Set.uIoc_of_le (by linarith)] at hτ
      exact hanti τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ0⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left hmem0))
      (hint.mono_set (Set.uIcc_subset_uIcc_right hmem0)), hshift, add_neg_cancel]

/-- Closed-interval KMS antiperiodicity cancellation corollary when $G(\tau + \beta) = -G(\tau)$
on $[-\beta, 0]$ (line 506). -/
theorem integral_neg_period_to_period_eq_zero_of_antiperiodic_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} {β : ℝ} (hβ : 0 ≤ β) (hanti : ∀ τ ∈ Set.Icc (-β) 0, G (τ + β) = -G τ)
    (hint : IntervalIntegrable G volume (-β) β) :
    ∫ τ in (-β)..β, G τ = 0 :=
  integral_neg_period_to_period_eq_zero_of_antiperiodic hβ
    (fun τ hτ ↦ hanti τ ⟨hτ.1.le, hτ.2.le⟩) hint

/-! ### 2. Thermal Single-Particle Green's Function and Local Average Bound -/

/-- Free single-particle imaginary-time thermal Green's function (`\label{ost}`). -/
noncomputable def thermalFreeGreen (β ξ τ : ℝ) : ℝ :=
  (Real.exp (-ξ * τ) / (Real.exp (ξ * β) + 1)) * Real.symHeaviside (-τ) -
    (Real.exp (ξ * (β - τ)) / (Real.exp (ξ * β) + 1)) * Real.symHeaviside τ

theorem thermalFreeGreen_def (β ξ τ : ℝ) :
    thermalFreeGreen β ξ τ =
      (Real.exp (-ξ * τ) / (Real.exp (ξ * β) + 1)) * Real.symHeaviside (-τ) -
        (Real.exp (ξ * (β - τ)) / (Real.exp (ξ * β) + 1)) * Real.symHeaviside τ := (rfl)

@[simp] theorem thermalFreeGreen_apply (β ξ τ : ℝ) :
    thermalFreeGreen β ξ τ =
      (Real.exp (-ξ * τ) / (Real.exp (ξ * β) + 1)) * Real.symHeaviside (-τ) -
        (Real.exp (ξ * (β - τ)) / (Real.exp (ξ * β) + 1)) * Real.symHeaviside τ := (rfl)

/-- KMS antiperiodicity of `thermalFreeGreen` on $(-\beta, 0)$. -/
theorem thermalFreeGreen_add_period (β ξ : ℝ) {τ : ℝ} (hτ1 : -β < τ) (hτ2 : τ < 0) :
    thermalFreeGreen β ξ (τ + β) = -thermalFreeGreen β ξ τ := by
  rw [thermalFreeGreen_apply, thermalFreeGreen_apply,
    Real.symHeaviside_of_neg (by linarith), Real.symHeaviside_of_pos (by linarith),
    Real.symHeaviside_of_pos (neg_pos.mpr hτ2), Real.symHeaviside_of_neg hτ2,
    show ξ * (β - (τ + β)) = -ξ * τ by ring]
  ring

/-- `thermalFreeGreen β ξ` is interval-integrable on $[-\beta, \beta]$. -/
theorem intervalIntegrable_thermalFreeGreen (β ξ : ℝ) :
    IntervalIntegrable (thermalFreeGreen β ξ) volume (-β) β := by
  let f₁ : ℝ → ℝ := fun τ ↦ Real.exp (-ξ * τ) / (Real.exp (ξ * β) + 1)
  let f₂ : ℝ → ℝ := fun τ ↦ -(Real.exp (ξ * (β - τ)) / (Real.exp (ξ * β) + 1))
  have hf₁ : IntervalIntegrable f₁ volume (-β) β := ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).div_const _).intervalIntegrable (-β) β
  have hf₂ : IntervalIntegrable f₂ volume (-β) β :=
    (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).div_const _).neg).intervalIntegrable (-β) β
  have hi₁ : IntervalIntegrable ((Set.Iio (0 : ℝ)).indicator f₁) volume (-β) β :=
    ⟨hf₁.1.indicator measurableSet_Iio, hf₁.2.indicator measurableSet_Iio⟩
  have hi₂ : IntervalIntegrable ((Set.Ioi (0 : ℝ)).indicator f₂) volume (-β) β :=
    ⟨hf₂.1.indicator measurableSet_Ioi, hf₂.2.indicator measurableSet_Ioi⟩
  have hne : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  refine (hi₁.add hi₂).congr_ae ?_
  filter_upwards [ae_restrict_of_ae hne] with τ hτ0
  rcases lt_or_gt_of_ne hτ0 with hlt | hgt
  · simp [f₁, hlt, not_lt.mpr hlt.le,
      Real.symHeaviside_of_pos (neg_pos.mpr hlt), Real.symHeaviside_of_neg hlt]
  · simp [f₂, hgt, not_lt.mpr hgt.le,
      Real.symHeaviside_of_neg (neg_lt_zero.mpr hgt), Real.symHeaviside_of_pos hgt]

/-- Vanishing of $\int_{-\beta}^{\beta} \mathcal{G}(\beta, \xi, \tau)\,d\tau = 0$
(`\label{ost}`, line 506). -/
theorem integral_thermalFreeGreen_neg_beta_beta_eq_zero {β : ℝ} (hβ : 0 ≤ β) (ξ : ℝ) :
    ∫ τ in (-β)..β, thermalFreeGreen β ξ τ = 0 :=
  integral_neg_period_to_period_eq_zero_of_antiperiodic hβ
    (fun _ hτ ↦ thermalFreeGreen_add_period β ξ hτ.1 hτ.2)
    (intervalIntegrable_thermalFreeGreen β ξ)

/-- Vanishing of the Brillouin-zone averaged thermal Green's function integral over
$[-\beta, \beta]$ (line 506). -/
theorem integral_avgBZThermalFreeGreen_neg_beta_beta_eq_zero
    {K : Type*} [MeasurableSpace K] (μBZ : Measure K) {β : ℝ} (hβ : 0 ≤ β) (ξ : Spin → K → ℝ)
    (σ : Spin)
    (hint : IntervalIntegrable (fun τ ↦ ∫ k, thermalFreeGreen β (ξ σ k) τ ∂μBZ) volume (-β) β) :
    ∫ τ in (-β)..β, ∫ k, thermalFreeGreen β (ξ σ k) τ ∂μBZ = 0 := by
  refine integral_neg_period_to_period_eq_zero_of_antiperiodic hβ (fun τ hτ ↦ ?_) hint
  rw [show (fun k ↦ thermalFreeGreen β (ξ σ k) (τ + β)) =
      fun k ↦ -thermalFreeGreen β (ξ σ k) τ from
    funext fun k ↦ thermalFreeGreen_add_period β (ξ σ k) hτ.1 hτ.2, integral_neg]

/-- Delta-approximation thermal weight appearing in `\label{ost2}`. -/
noncomputable def fermiWeightFromOst2 (β ξ : ℝ) : ℝ :=
  (1 / 2) * (Real.symHeaviside (-ξ) / (Real.exp (ξ * β) + 1)) *
      (∫ τ in (-β)..0, Real.exp (-ξ * τ)) -
    (1 / 2) * (Real.exp (ξ * β) * Real.symHeaviside ξ / (Real.exp (ξ * β) + 1)) *
      (∫ τ in (0 : ℝ)..β, Real.exp (-ξ * τ))

theorem fermiWeightFromOst2_def (β ξ : ℝ) :
    fermiWeightFromOst2 β ξ =
      (1 / 2) * (Real.symHeaviside (-ξ) / (Real.exp (ξ * β) + 1)) *
          (∫ τ in (-β)..0, Real.exp (-ξ * τ)) -
        (1 / 2) * (Real.exp (ξ * β) * Real.symHeaviside ξ / (Real.exp (ξ * β) + 1)) *
          (∫ τ in (0 : ℝ)..β, Real.exp (-ξ * τ)) := (rfl)

@[simp] theorem fermiWeightFromOst2_apply (β ξ : ℝ) :
    fermiWeightFromOst2 β ξ =
      (1 / 2) * (Real.symHeaviside (-ξ) / (Real.exp (ξ * β) + 1)) *
          (∫ τ in (-β)..0, Real.exp (-ξ * τ)) -
        (1 / 2) * (Real.exp (ξ * β) * Real.symHeaviside ξ / (Real.exp (ξ * β) + 1)) *
          (∫ τ in (0 : ℝ)..β, Real.exp (-ξ * τ)) := (rfl)

/-- Exact evaluation of `fermiWeightFromOst2` to $(n_{\mathrm{F}}(\beta, \xi) - 1/2) / |\xi|$
(`\label{ost2}`, `\label{finalG}`). -/
theorem fermiWeightFromOst2_eq_fermiDistribution_sub_half_div_abs (β ξ : ℝ) :
    fermiWeightFromOst2 β ξ = (Real.fermiDistribution β ξ - 1 / 2) / |ξ| :=
  Real.integral_exp_symHeaviside_eq_fermiDistribution_sub_half_div_abs β ξ

/-- Equivalence between `avgLocalGreen` (`\label{finalG}`) and the BZ integral of
`fermiWeightFromOst2` (`\label{ost2}`). -/
theorem avgLocalGreen_eq_integral_fermiWeightFromOst2 {K : Type*} [MeasurableSpace K]
    (μBZ : Measure K) (β : ℝ) (ξ : Spin → K → ℝ) (σ : Spin) :
    avgLocalGreen μBZ β ξ σ = ∫ k, fermiWeightFromOst2 β (ξ σ k) ∂μBZ := by
  rw [avgLocalGreen_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦
    (fermiWeightFromOst2_eq_fermiDistribution_sub_half_div_abs β (ξ σ k)).symm)

/-- Integrability of $k \mapsto (n_{\mathrm{F}}(\beta, \xi_\sigma(k)) - 1/2) / |\xi_\sigma(k)|$
on any finite-measure Brillouin zone (`\label{finalG}`). -/
theorem integrable_fermiDistribution_sub_half_div_abs {K : Type*} [MeasurableSpace K]
    (μBZ : Measure K) [IsFiniteMeasure μBZ] {β : ℝ} (hβ : 0 ≤ β) {ξ : Spin → K → ℝ}
    {σ : Spin} (hξ : AEMeasurable (ξ σ) μBZ) :
    Integrable (fun k ↦ (Real.fermiDistribution β (ξ σ k) - 1 / 2) / |ξ σ k|) μBZ := by
  have hmeas_g : Measurable fun x : ℝ ↦ (Real.fermiDistribution β x - 1 / 2) / |x| := by
    have hF : Measurable fun x : ℝ ↦ Real.fermiDistribution β x := by
      simp_rw [Real.fermiDistribution_apply]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).add
        measurable_const).inv
    exact (hF.sub measurable_const).div continuous_abs.measurable
  refine Integrable.of_bound (hmeas_g.comp_aemeasurable hξ).aestronglyMeasurable (β / 4) ?_
  exact Filter.Eventually.of_forall fun k ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_fermiDistribution_sub_half_div_abs_le hβ (ξ σ k)

/-- Global non-divergence bound $|\overline{\mathcal{G}}_\sigma| \le (\beta / 4)\,
\mu_{\mathrm{BZ}}(\Omega_{\mathrm{BZ}})$ (`\label{finalG}`). -/
theorem abs_avgLocalGreen_le {K : Type*} [MeasurableSpace K]
    (μBZ : Measure K) [IsFiniteMeasure μBZ] {β : ℝ} (hβ : 0 ≤ β) {ξ : Spin → K → ℝ}
    {σ : Spin} (hξ : AEMeasurable (ξ σ) μBZ) :
    |avgLocalGreen μBZ β ξ σ| ≤ (β / 4) * (μBZ Set.univ).toReal := by
  have hint := integrable_fermiDistribution_sub_half_div_abs μBZ hβ hξ
  calc
    |avgLocalGreen μBZ β ξ σ|
      = ‖∫ k, (Real.fermiDistribution β (ξ σ k) - 1 / 2) / |ξ σ k| ∂μBZ‖ := by
        rw [avgLocalGreen_def, Real.norm_eq_abs]
    _ ≤ ∫ k, ‖(Real.fermiDistribution β (ξ σ k) - 1 / 2) / |ξ σ k|‖ ∂μBZ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _k, (β / 4) ∂μBZ :=
        integral_mono hint.norm (integrable_const (β / 4)) fun k ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_fermiDistribution_sub_half_div_abs_le hβ (ξ σ k)
    _ = (β / 4) * (μBZ Set.univ).toReal := by simp [Measure.real, mul_comm]

/-! ### 3. Two-Point Contraction of the Second-Iteration Spin-Flip Vertex -/

/-- Local spin-diagonal Green's function $\delta_{x_1 x_2}\delta_{\sigma_1 \sigma_2}
\overline{\mathcal{G}}_{\sigma_1}$. -/
noncomputable def localSpinDiagGreen {X : Type*} [DecidableEq X] (Gbar : Spin → ℝ) :
    TwoPointField X :=
  Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦ if x₁ = x₂ ∧ σ₁ = σ₂ then (Gbar σ₁ : ℂ) else 0

theorem localSpinDiagGreen_def {X : Type*} [DecidableEq X] (Gbar : Spin → ℝ) :
    localSpinDiagGreen (X := X) Gbar =
      Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦ if x₁ = x₂ ∧ σ₁ = σ₂ then (Gbar σ₁ : ℂ) else 0 := (rfl)

@[simp] theorem localSpinDiagGreen_apply {X : Type*} [DecidableEq X] (Gbar : Spin → ℝ)
    (x₁ x₂ : X) (σ₁ σ₂ : Spin) :
    localSpinDiagGreen Gbar (x₁, σ₁) (x₂, σ₂) =
      if x₁ = x₂ ∧ σ₁ = σ₂ then (Gbar σ₁ : ℂ) else 0 := (rfl)

/-- `localSpinDiagGreen Gbar` is spin-diagonal. -/
theorem isSpinDiagonal_localSpinDiagGreen {X : Type*} [DecidableEq X] (Gbar : Spin → ℝ) :
    IsSpinDiagonal (localSpinDiagGreen (X := X) Gbar) := by
  rw [isSpinDiagonal_def]; intro x₁ x₂ σ₁ σ₂ hne; simp [localSpinDiagGreen_apply, hne]

/-- `freePairPropagator (localSpinDiagGreen Gbar)` equals `twoPointFactorizedPolarization Gbar`
(`\label{conpol}`). -/
theorem freePairPropagator_localSpinDiagGreen_eq {X : Type*} [DecidableEq X] (Gbar : Spin → ℝ) :
    freePairPropagator (localSpinDiagGreen (X := X) Gbar) =
      twoPointFactorizedPolarization Gbar := by
  ext ⟨⟨x₁, σ₁⟩, ⟨x₃, σ₂⟩⟩ ⟨⟨x₂, σ₃⟩, ⟨x₄, σ₄⟩⟩
  rw [freePairPropagator_apply, localSpinDiagGreen_apply, localSpinDiagGreen_apply,
    twoPointFactorizedPolarization_apply]
  by_cases h12 : x₁ = x₂ <;> by_cases h34 : x₃ = x₄ <;>
    by_cases h13 : σ₁ = σ₃ <;> by_cases h24 : σ₂ = σ₄ <;>
    simp [*, eq_comm]

/-- Effective local Hubbard interaction correction $\mathcal{U}'$ using `pauliFour 1` for
$\sigma^x$ (`\label{secondd}`). -/
noncomputable def localHubbardShiftU' {X : Type*} (U Wbar : ℂ) (Gbar : Spin → ℝ)
    (Wc : TwoPointSpinKernel X) (x : X) : ℂ :=
  U * ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
    (pauliFour 1 σ₁ σ₂ * Wc (x, spinDown, spinUp) (x, spinDown, spinUp) -
      Wc (x, σ₁, σ₁) (x, σ₂, σ₂)) + Wbar

theorem localHubbardShiftU'_def {X : Type*} (U Wbar : ℂ) (Gbar : Spin → ℝ)
    (Wc : TwoPointSpinKernel X) (x : X) :
    localHubbardShiftU' U Wbar Gbar Wc x =
      U * ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
        (pauliFour 1 σ₁ σ₂ * Wc (x, spinDown, spinUp) (x, spinDown, spinUp) -
          Wc (x, σ₁, σ₁) (x, σ₂, σ₂)) + Wbar := (rfl)

@[simp] theorem localHubbardShiftU'_apply {X : Type*} (U Wbar : ℂ) (Gbar : Spin → ℝ)
    (Wc : TwoPointSpinKernel X) (x : X) :
    localHubbardShiftU' U Wbar Gbar Wc x =
      U * ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
        (pauliFour 1 σ₁ σ₂ * Wc (x, spinDown, spinUp) (x, spinDown, spinUp) -
          Wc (x, σ₁, σ₁) (x, σ₂, σ₂)) + Wbar := (rfl)

/-- Two-point spin-flip correlation correction
$\Delta^{\downarrow\uparrow}_{\downarrow\uparrow}(x_1, x_2)$ (`\label{najsestnew2}`). -/
noncomputable def spinFlipCorrCorrection {X : Type*} [DecidableEq X] (U Wbar : ℂ)
    (Gbar : Spin → ℝ) (Wc : TwoPointSpinKernel X) : Matrix X X ℂ :=
  Matrix.of fun x₁ x₂ ↦ -(if x₁ = x₂ then localHubbardShiftU' U Wbar Gbar Wc x₁ else 0) -
    ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
      Wc (x₁, spinDown, spinUp) (x₂, spinDown, spinUp) * Wc (x₁, σ₁, σ₁) (x₂, σ₂, σ₂)

theorem spinFlipCorrCorrection_def {X : Type*} [DecidableEq X] (U Wbar : ℂ)
    (Gbar : Spin → ℝ) (Wc : TwoPointSpinKernel X) :
    spinFlipCorrCorrection U Wbar Gbar Wc =
      Matrix.of fun x₁ x₂ ↦ -(if x₁ = x₂ then localHubbardShiftU' U Wbar Gbar Wc x₁ else 0) -
        ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
          Wc (x₁, spinDown, spinUp) (x₂, spinDown, spinUp) * Wc (x₁, σ₁, σ₁) (x₂, σ₂, σ₂) := (rfl)

@[simp] theorem spinFlipCorrCorrection_apply {X : Type*} [DecidableEq X] (U Wbar : ℂ)
    (Gbar : Spin → ℝ) (Wc : TwoPointSpinKernel X) (x₁ x₂ : X) :
    spinFlipCorrCorrection U Wbar Gbar Wc x₁ x₂ =
      -(if x₁ = x₂ then localHubbardShiftU' U Wbar Gbar Wc x₁ else 0) -
        ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
          Wc (x₁, spinDown, spinUp) (x₂, spinDown, spinUp) * Wc (x₁, σ₁, σ₁) (x₂, σ₂, σ₂) := (rfl)

/-- Two-point approximation to the spin-flip collective vertex (`\label{najsestnew}`). -/
def twoPointReducedSpinFlipVertex {X : Type*} [DecidableEq X]
    (U : ℂ) (Δ : Matrix X X ℂ) (x₁ x₂ x₃ x₄ : X) : ℂ :=
  -(if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then U else 0) +
    if x₁ = x₂ ∧ x₃ = x₄ then Δ x₁ x₃ else 0

theorem twoPointReducedSpinFlipVertex_def {X : Type*} [DecidableEq X]
    (U : ℂ) (Δ : Matrix X X ℂ) (x₁ x₂ x₃ x₄ : X) :
    twoPointReducedSpinFlipVertex U Δ x₁ x₂ x₃ x₄ =
      -(if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then U else 0) +
        if x₁ = x₂ ∧ x₃ = x₄ then Δ x₁ x₃ else 0 := (rfl)

@[simp] theorem twoPointReducedSpinFlipVertex_apply {X : Type*} [DecidableEq X]
    (U : ℂ) (Δ : Matrix X X ℂ) (x₁ x₂ x₃ x₄ : X) :
    twoPointReducedSpinFlipVertex U Δ x₁ x₂ x₃ x₄ =
      -(if x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ then U else 0) +
        if x₁ = x₂ ∧ x₃ = x₄ then Δ x₁ x₃ else 0 := (rfl)

/-- Exact two-point contraction theorem deriving `\label{najsestnew}`, `\label{najsestnew2}`, and
`\label{secondd}` from `secondIterSpinFlipVertex` (`\label{najsest0}`) under `\label{Wloc}`,
`\label{conpol}`, and $\mathcal{W}^\bullet = \mathcal{V}^\bullet + \mathcal{W}_c^\bullet$. -/
theorem twoPointReducedSpinFlipVertex_eq_contraction {X : Type*} [DecidableEq X]
    (U Wbar : ℂ) (Gbar : Spin → ℝ) (Wc : TwoPointSpinKernel X) (x₁ x₂ x₃ x₄ : X) :
    let Vdot := firstIterTwoPoint (fun _ : X ↦ U)
    let Wdot := Vdot + Wc
    secondIterSpinFlipVertex (localSpinDiagGreen Gbar) Vdot Wdot x₁ x₂ x₃ x₄ +
        (if x₁ = x₃ ∧ x₂ = x₄ then
          Wdot (x₁, spinDown, spinDown) (x₂, spinUp, spinUp) - localTMatrixWdot U Wbar x₁ x₂
        else 0) =
      twoPointReducedSpinFlipVertex U (spinFlipCorrCorrection U Wbar Gbar Wc) x₁ x₂ x₃ x₄ := by
  intro Vdot Wdot
  simp only [secondIterSpinFlipVertex_def, twoPointReducedSpinFlipVertex_apply,
    spinFlipCorrCorrection_apply, localHubbardShiftU'_apply, localTMatrixWdot_apply,
    freePairPropagator_localSpinDiagGreen_eq, twoPointFactorizedPolarization_apply,
    Matrix.add_apply, Vdot, Wdot, firstIterTwoPoint_self_eq_zero,
    firstIterTwoPoint_down_up, firstIterTwoPoint_down_down_up_up,
    firstIterTwoPoint_up_up_down_down, zero_add]
  by_cases h12 : x₁ = x₂
  · subst h12
    by_cases h34 : x₃ = x₄
    · subst h34
      by_cases h13 : x₁ = x₃
      · subst h13
        simp only [Fin.sum_univ_two, pauliFour_one_apply, spinUp_def, spinDown_def, Fin.isValue,
          zero_ne_one, one_ne_zero, ↓reduceIte, and_self, zero_mul, sub_zero, one_mul]
        ring
      · simp only [h13, ↓reduceIte, and_self, and_false, false_and, neg_zero, Fin.sum_univ_two,
          spinUp_def, spinDown_def, Fin.isValue, zero_add, add_zero]
        ring
    · by_cases hpair : x₁ = x₃ ∧ x₁ = x₄
      · exact absurd (hpair.1.symm.trans hpair.2) h34
      · simp [h34, hpair]
  · by_cases hpair : x₁ = x₃ ∧ x₂ = x₄
    · rcases hpair with ⟨rfl, rfl⟩; simp [h12]
    · simp [h12, hpair]

/-- Contracted-endpoint specialization ($x_2 = x_1$, $x_4 = x_3$) of
`twoPointReducedSpinFlipVertex_eq_contraction`. -/
theorem twoPointReducedSpinFlipVertex_eq_contraction_diag {X : Type*} [DecidableEq X]
    (U Wbar : ℂ) (Gbar : Spin → ℝ) (Wc : TwoPointSpinKernel X) (x₁ x₃ : X) :
    let Vdot := firstIterTwoPoint (fun _ : X ↦ U)
    let Wdot := Vdot + Wc
    secondIterSpinFlipVertex (localSpinDiagGreen Gbar) Vdot Wdot x₁ x₁ x₃ x₃ +
        (if x₁ = x₃ then
          Wdot (x₁, spinDown, spinDown) (x₁, spinUp, spinUp) - localTMatrixWdot U Wbar x₁ x₁
        else 0) =
      -(if x₁ = x₃ then U else 0) + spinFlipCorrCorrection U Wbar Gbar Wc x₁ x₃ := by
  have h := twoPointReducedSpinFlipVertex_eq_contraction U Wbar Gbar Wc x₁ x₁ x₃ x₃
  simpa only [twoPointReducedSpinFlipVertex_apply, and_self, true_and, and_true,
    ↓reduceIte] using h

/-! ### 4. Two-Point Bethe-Salpeter Reduction and Momentum-Matsubara DFT -/

/-- Spin-flip component $(x_1 \downarrow, x_1 \uparrow; x_3 \downarrow, x_3 \uparrow)$ of
`contractFourPoint K`. -/
def contractSpinFlip {X : Type*} (K : FourPointKernel X) : Matrix X X ℂ :=
  Matrix.of fun x₁ x₃ ↦ contractFourPoint K (x₁, spinDown, spinUp) (x₃, spinDown, spinUp)

theorem contractSpinFlip_def {X : Type*} (K : FourPointKernel X) :
    contractSpinFlip K =
      Matrix.of fun x₁ x₃ ↦
        contractFourPoint K (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) := (rfl)

@[simp] theorem contractSpinFlip_apply {X : Type*} (K : FourPointKernel X) (x₁ x₃ : X) :
    contractSpinFlip K x₁ x₃ =
      contractFourPoint K (x₁, spinDown, spinUp) (x₃, spinDown, spinUp) := (rfl)

/-- Unperturbed Fock two-point Bethe-Salpeter equation $r = P - \mathcal{U} P * r$
(`\label{littler}`). -/
def fockTwoPointBSE {X : Type*} [Fintype X] (U : ℂ) (P r : Matrix X X ℂ) : Prop :=
  r = P - U • (P * r)

theorem fockTwoPointBSE_def {X : Type*} [Fintype X] (U : ℂ) (P r : Matrix X X ℂ) :
    fockTwoPointBSE U P r ↔ r = P - U • (P * r) := Iff.rfl

/-- Renormalized two-point Bethe-Salpeter equation $\mathcal{R} = r + r * \Delta * \mathcal{R}$
(`\label{eqgreatnew}`). -/
def renormTwoPointBSE {X : Type*} [Fintype X] (r Δ R : Matrix X X ℂ) : Prop :=
  R = r + r * Δ * R

theorem renormTwoPointBSE_def {X : Type*} [Fintype X] (r Δ R : Matrix X X ℂ) :
    renormTwoPointBSE r Δ R ↔ R = r + r * Δ * R := Iff.rfl

/-- Closed two-point Bethe-Salpeter equation for `contractSpinFlip R` derived from
`betheSalpeter_spinFlip_sector` (`\label{eqgreat}`). -/
theorem contractSpinFlip_bse_of_twoPointReduced {X : Type*} [Fintype X] [DecidableEq X]
    {R P V : FourPointKernel X}
    (hP : IsSpinConservingFourPoint P) (hR : IsSpinConservingFourPoint R)
    (hBSE : R = P + P * V * R) (U : ℂ) (Δ : Matrix X X ℂ)
    (hV : ∀ x₁ x₂ x₃ x₄ : X,
      V ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) =
        twoPointReducedSpinFlipVertex U Δ x₁ x₂ x₃ x₄) :
    contractSpinFlip R =
      contractSpinFlip P - U • (contractSpinFlip P * contractSpinFlip R) +
        contractSpinFlip P * Δ * contractSpinFlip R := by
  ext x₁ x₃
  have hb := betheSalpeter_spinFlip_sector hP hR hBSE x₁ x₁ x₃ x₃
  simp only [contractSpinFlip_apply, contractFourPoint_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine hb.trans ?_
  let p : X → X → ℂ := fun a b ↦ P ((x₁, spinDown), (x₁, spinUp)) ((a, spinDown), (b, spinUp))
  let r : X → X → ℂ := fun a b ↦ R ((a, spinDown), (b, spinUp)) ((x₃, spinDown), (x₃, spinUp))
  have hterm : ∀ x₅ x₆ x₇ x₈ : X,
      p x₅ x₆ * V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) * r x₇ x₈ =
        -(if x₅ = x₆ ∧ x₆ = x₇ ∧ x₇ = x₈ then p x₅ x₅ * U * r x₅ x₅ else 0) +
          (if x₅ = x₆ ∧ x₇ = x₈ then p x₅ x₅ * Δ x₅ x₇ * r x₇ x₇ else 0) := fun x₅ x₆ x₇ x₈ ↦ by
    rw [hV x₅ x₆ x₇ x₈, twoPointReducedSpinFlipVertex_apply]
    by_cases h56 : x₅ = x₆ <;> by_cases h78 : x₇ = x₈
    · subst h56 h78; by_cases h57 : x₅ = x₇
      · subst h57; simp; ring
      · simp [h57]
    all_goals simp [h56, h78]
  have hsplit : (∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
      p x₅ x₆ * V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) * r x₇ x₈) =
      -(∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
          if x₅ = x₆ ∧ x₆ = x₇ ∧ x₇ = x₈ then p x₅ x₅ * U * r x₅ x₅ else 0) +
        (∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
          if x₅ = x₆ ∧ x₇ = x₈ then p x₅ x₅ * Δ x₅ x₇ * r x₇ x₇ else 0) := by
    simp_rw [hterm]; simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hs1 : (∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
      if x₅ = x₆ ∧ x₆ = x₇ ∧ x₇ = x₈ then p x₅ x₅ * U * r x₅ x₅ else 0) =
      U * ∑ x₅, p x₅ x₅ * r x₅ x₅ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₅ _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem x₅ (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm],
      Finset.sum_eq_single_of_mem x₅ (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm],
      Finset.sum_eq_single_of_mem x₅ (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm]]
    simp only [↓reduceIte, and_self]; ring
  have hs2 : (∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
      if x₅ = x₆ ∧ x₇ = x₈ then p x₅ x₅ * Δ x₅ x₇ * r x₇ x₇ else 0) =
      ∑ x₇, (∑ x₅, p x₅ x₅ * Δ x₅ x₇) * r x₇ x₇ := by
    have hinner : ∀ x₅, (∑ x₆, ∑ x₇, ∑ x₈,
        if x₅ = x₆ ∧ x₇ = x₈ then p x₅ x₅ * Δ x₅ x₇ * r x₇ x₇ else 0) =
        ∑ x₇, p x₅ x₅ * Δ x₅ x₇ * r x₇ x₇ := fun x₅ ↦ by
      rw [Finset.sum_eq_single_of_mem x₅ (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm]]
      refine Finset.sum_congr rfl fun x₇ _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem x₇ (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm]]
      simp only [↓reduceIte, and_self]
    simp_rw [hinner]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have htot : (∑ x₅, ∑ x₆, ∑ x₇, ∑ x₈,
      p x₅ x₆ * V ((x₅, spinDown), (x₆, spinUp)) ((x₇, spinDown), (x₈, spinUp)) * r x₇ x₈) =
      -(U * ∑ x₅, p x₅ x₅ * r x₅ x₅) + ∑ x₇, (∑ x₅, p x₅ x₅ * Δ x₅ x₇) * r x₇ x₇ := by
    rw [hsplit, hs1, hs2]
  dsimp only [p, r] at htot; rw [htot]; ring

/-- Elimination of the Fock bubble $P$: deriving `renormTwoPointBSE` (`\label{eqgreatnew}`) from
`fockTwoPointBSE` (`\label{littler}`) and `IsUnit (1 + U • P)`. -/
theorem renormTwoPointBSE_of_twoPointBSE {X : Type*} [Fintype X] [DecidableEq X]
    {U : ℂ} {P r Δ R : Matrix X X ℂ}
    (hR : R = P - U • (P * R) + P * Δ * R) (hr : fockTwoPointBSE U P r)
    (hUnit : IsUnit (1 + U • P)) :
    renormTwoPointBSE r Δ R := by
  rw [renormTwoPointBSE_def]
  have hPr : (1 + U • P) * r = P := by
    have hr' := (fockTwoPointBSE_def U P r).mp hr
    rw [add_mul, one_mul, smul_mul_assoc]; nth_rw 1 [hr']; exact sub_add_cancel P (U • (P * r))
  have hPR : (1 + U • P) * R = (1 + U • P) * (r + r * Δ * R) := by
    calc
      (1 + U • P) * R = R + U • (P * R) := by rw [add_mul, one_mul, smul_mul_assoc]
      _ = (P - U • (P * R) + P * Δ * R) + U • (P * R) := by nth_rw 1 [hR]
      _ = P + P * Δ * R := by abel
      _ = ((1 + U • P) * r) + ((1 + U • P) * r) * Δ * R := by rw [hPr]
      _ = (1 + U • P) * (r + r * Δ * R) := by noncomm_ring
  exact hUnit.mul_left_cancel hPR

/-- Derivation of `\label{eqgreatnew}` (`renormTwoPointBSE`) from `betheSalpeter_spinFlip_sector`
(`\label{eqgreat}`) and `\label{littler}` (`fockTwoPointBSE`). -/
theorem renormTwoPointBSE_of_betheSalpeter {X : Type*} [Fintype X] [DecidableEq X]
    {R P V : FourPointKernel X}
    (hP : IsSpinConservingFourPoint P) (hR : IsSpinConservingFourPoint R)
    (hBSE : R = P + P * V * R) (U : ℂ) (Δ : Matrix X X ℂ)
    (hV : ∀ x₁ x₂ x₃ x₄ : X,
      V ((x₁, spinDown), (x₂, spinUp)) ((x₃, spinDown), (x₄, spinUp)) =
        twoPointReducedSpinFlipVertex U Δ x₁ x₂ x₃ x₄)
    {r : Matrix X X ℂ} (hr : fockTwoPointBSE U (contractSpinFlip P) r)
    (hUnit : IsUnit (1 + U • contractSpinFlip P)) :
    renormTwoPointBSE r Δ (contractSpinFlip R) :=
  renormTwoPointBSE_of_twoPointBSE
    (contractSpinFlip_bse_of_twoPointReduced hP hR hBSE U Δ hV) hr hUnit

/-- Matrix multiplication of translation-invariant kernels reduces to `AddChar.discreteConv`. -/
theorem matrix_mul_eq_discreteConv {X : Type*} [AddCommGroup X] [Fintype X]
    {A B : Matrix X X ℂ} {a b : X → ℂ}
    (hA : ∀ x y : X, A x y = a (x - y)) (hB : ∀ x y : X, B x y = b (x - y)) (x y : X) :
    (A * B) x y = AddChar.discreteConv a b (x - y) := by
  rw [Matrix.mul_apply, AddChar.discreteConv_apply]; simp_rw [hA, hB]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z ↦ ?_
  rw [Equiv.subLeft_apply]; congr 2; abel

/-- Fourier transformation of `renormTwoPointBSE` (`\label{eqgreatnew}`) via `AddChar.dft` and
`AddChar.dft_discreteConv_apply` into `renormSusceptRatio` (`\label{eqgreatnew2}`). -/
theorem dft_renormTwoPointBSE_eq_renormSusceptRatio {X : Type*} [AddCommGroup X] [Fintype X]
    {r Δ R : Matrix X X ℂ} {r₀ Δ₀ R₀ : X → ℂ}
    (hr_ti : ∀ x y : X, r x y = r₀ (x - y)) (hΔ_ti : ∀ x y : X, Δ x y = Δ₀ (x - y))
    (hR_ti : ∀ x y : X, R x y = R₀ (x - y)) (hBSE : renormTwoPointBSE r Δ R) (χ : AddChar X ℂ)
    (hden : 1 - AddChar.dft r₀ χ * AddChar.dft Δ₀ χ ≠ 0) :
    AddChar.dft R₀ χ = renormSusceptRatio (AddChar.dft r₀ χ) (AddChar.dft Δ₀ χ) := by
  have hrΔ_ti := matrix_mul_eq_discreteConv hr_ti hΔ_ti
  have hfun : R₀ = r₀ + AddChar.discreteConv (AddChar.discreteConv r₀ Δ₀) R₀ := by
    ext x
    have hx := congrFun (congrFun ((renormTwoPointBSE_def r Δ R).mp hBSE) x) 0
    rwa [Matrix.add_apply, hR_ti x 0, hr_ti x 0,
      matrix_mul_eq_discreteConv hrΔ_ti hR_ti x 0, sub_zero] at hx
  have hdft := congrArg (fun f : X → ℂ ↦ AddChar.dft f χ) hfun
  rw [AddChar.dft_add, Pi.add_apply, AddChar.dft_discreteConv_apply,
    AddChar.dft_discreteConv_apply] at hdft
  rw [renormSusceptRatio_apply, eq_div_iff hden]; linear_combination hdft

/-- Shift-invariant corollary of `dft_renormTwoPointBSE_eq_renormSusceptRatio`. -/
theorem dft_renormTwoPointBSE_of_shiftInvariant {X : Type*} [AddCommGroup X] [Fintype X]
    {r Δ R : Matrix X X ℂ}
    (hr_inv : ∀ x y z : X, r (x + z) (y + z) = r x y)
    (hΔ_inv : ∀ x y z : X, Δ (x + z) (y + z) = Δ x y)
    (hR_inv : ∀ x y z : X, R (x + z) (y + z) = R x y)
    (hBSE : renormTwoPointBSE r Δ R) (χ : AddChar X ℂ)
    (hden : 1 - AddChar.dft (fun x ↦ r x 0) χ * AddChar.dft (fun x ↦ Δ x 0) χ ≠ 0) :
    AddChar.dft (fun x ↦ R x 0) χ =
      renormSusceptRatio (AddChar.dft (fun x ↦ r x 0) χ) (AddChar.dft (fun x ↦ Δ x 0) χ) := by
  have ti : ∀ M : Matrix X X ℂ, (∀ x y z : X, M (x + z) (y + z) = M x y) →
      ∀ x y : X, M x y = M (x - y) 0 :=
    fun M hM x y ↦ by simpa [sub_add_cancel, zero_add] using hM (x - y) 0 y
  exact dft_renormTwoPointBSE_eq_renormSusceptRatio
    (ti r hr_inv) (ti Δ hΔ_inv) (ti R hR_inv) hBSE χ hden

/-- Imaginary-time orthogonality of bosonic Matsubara modes on $[0, \beta]$:
$\int_0^\beta e^{(i\omega_m - i\omega_n)\tau}\,d\tau = \beta \delta_{m, n}$. -/
theorem integral_exp_matsubaraBosonFreq_diff {β : ℝ} (hβ : β ≠ 0) (m n : ℤ) :
    ∫ τ in (0 : ℝ)..β, Complex.exp ((Complex.matsubaraBosonFreq β m -
        Complex.matsubaraBosonFreq β n) * (τ : ℂ)) =
      if m = n then (β : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    set c : ℂ := Complex.matsubaraBosonFreq β (m - n)
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have him := congrArg Complex.im hc0
      simp only [c, Complex.matsubaraBosonFreq_im, Complex.zero_im] at him
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn))) hβ him
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) β,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (τ : ℂ))) τ := fun τ _ ↦ by
      have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) τ := by
        simpa using (hasDerivAt_id τ).ofReal_comp
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (τ : ℂ)) * c) τ := by simpa using (hid.const_mul c).cexp
      simpa [mul_div_cancel_right₀ _ hc_ne] using hexp.div_const c
    have hint : IntervalIntegrable (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ))) volume 0 β :=
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).intervalIntegrable 0 β
    rw [(Complex.matsubaraBosonFreq_sub β m n).symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      mul_comm c (β : ℂ), Complex.exp_mul_matsubaraBosonFreq hβ (m - n)]
    simp

/-- Matsubara convolution of an interval-integrable kernel `f` with a summable Matsubara Fourier
series `g` on $[0, \beta]$ ($\beta > 0$). -/
theorem integral_matsubara_product_eq_tsum {β : ℝ} (hβ : 0 < β) {f g : ℝ → ℂ} {gHat : ℤ → ℂ}
    (hf : IntervalIntegrable f volume 0 β) (hg_sum : Summable fun n : ℤ ↦ ‖gHat n‖)
    (hg : ∀ τ : ℝ, HasSum (fun n : ℤ ↦ (β : ℂ)⁻¹ * gHat n *
        Complex.exp (-Complex.matsubaraBosonFreq β n * (τ : ℂ))) (g τ)) (m : ℤ) :
    ∫ τ in (0 : ℝ)..β, f τ * g τ * Complex.exp (Complex.matsubaraBosonFreq β m * (τ : ℂ)) =
      (β : ℂ)⁻¹ * ∑' n : ℤ,
        (∫ τ in (0 : ℝ)..β, f τ * Complex.exp (Complex.matsubaraBosonFreq β (m - n) * (τ : ℂ))) *
          gHat n := by
  let F : ℤ → ℝ → ℂ := fun n τ ↦ f τ * ((β : ℂ)⁻¹ * gHat n *
    Complex.exp (-Complex.matsubaraBosonFreq β n * (τ : ℂ))) *
    Complex.exp (Complex.matsubaraBosonFreq β m * (τ : ℂ))
  let bound : ℤ → ℝ → ℝ := fun n τ ↦ ‖f τ‖ * (β⁻¹ * ‖gHat n‖)
  have hF_meas : ∀ n : ℤ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc 0 β)) := fun n ↦
    (hf.aestronglyMeasurable_restrict_uIoc.mul (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have h_bound : ∀ n : ℤ, ∀ᵐ τ ∂volume, τ ∈ Set.uIoc 0 β → ‖F n τ‖ ≤ bound n τ := fun n ↦
    Filter.Eventually.of_forall fun τ _ ↦ by simp [F, bound, abs_of_pos hβ, Complex.norm_exp]
  have bound_int : IntervalIntegrable (fun τ : ℝ ↦ ∑' n : ℤ, bound n τ) volume 0 β := by
    rw [show (fun τ : ℝ ↦ ∑' n : ℤ, bound n τ) = fun τ ↦ ‖f τ‖ * ∑' n : ℤ, β⁻¹ * ‖gHat n‖ from
      funext fun _ ↦ tsum_mul_left]
    exact hf.norm.mul_const _
  have hswap := (intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    (Filter.Eventually.of_forall fun τ _ ↦ (hg_sum.mul_left β⁻¹).mul_left ‖f τ‖) bound_int
    (Filter.Eventually.of_forall fun τ _ ↦ ((hg τ).mul_left (f τ)).mul_right _)).tsum_eq.symm
  rw [hswap, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  have hrew : (fun τ : ℝ ↦ F n τ) = fun τ ↦ ((β : ℂ)⁻¹ * gHat n) *
      (f τ * Complex.exp (Complex.matsubaraBosonFreq β (m - n) * (τ : ℂ))) := funext fun τ ↦ by
    have hexp : Complex.exp (-Complex.matsubaraBosonFreq β n * (τ : ℂ)) *
        Complex.exp (Complex.matsubaraBosonFreq β m * (τ : ℂ)) =
        Complex.exp (Complex.matsubaraBosonFreq β (m - n) * (τ : ℂ)) := by
      rw [← Complex.exp_add, Complex.matsubaraBosonFreq_sub]; congr 1; ring
    dsimp only [F]; rw [← hexp]; ring
  rw [hrew, intervalIntegral.integral_const_mul]; ring

/-- Exact recovery of Matsubara Fourier coefficients from a summable bosonic Fourier series. -/
theorem matsubaraTransform_series_eq {β : ℝ} (hβ : 0 < β) {f : ℝ → ℂ} {fHat : ℤ → ℂ}
    (hf_sum : Summable fun n : ℤ ↦ ‖fHat n‖)
    (hf : ∀ τ : ℝ, HasSum (fun n : ℤ ↦ (β : ℂ)⁻¹ * fHat n *
        Complex.exp (-Complex.matsubaraBosonFreq β n * (τ : ℂ))) (f τ)) (m : ℤ) :
    ∫ τ in (0 : ℝ)..β, f τ * Complex.exp (Complex.matsubaraBosonFreq β m * (τ : ℂ)) = fHat m := by
  have h := integral_matsubara_product_eq_tsum hβ (intervalIntegrable_const (c := (1 : ℂ)))
    hf_sum hf m
  simp only [one_mul] at h; rw [h]
  have hterm : ∀ n : ℤ,
      (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.matsubaraBosonFreq β (m - n) * (τ : ℂ))) * fHat n =
        if m = n then (β : ℂ) * fHat m else 0 := fun n ↦ by
    rw [Complex.matsubaraBosonFreq_sub, integral_exp_matsubaraBosonFreq_diff hβ.ne' m n]
    split_ifs with hmn <;> [subst hmn; simp]; rfl
  simp_rw [hterm]; rw [tsum_eq_single m (fun _ hn ↦ by simp [hn.symm])]; simp only [↓reduceIte]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hβ.ne') (fHat m)

/-- Spatial `AddChar.dft` of a pointwise product equals the normalized momentum convolution. -/
theorem dft_mul_eq_sum_dft {L : Type*} [AddCommGroup L] [Fintype L]
    (f g : L → ℂ) (k : AddChar L ℂ) :
    AddChar.dft (fun r : L ↦ f r * g r) k =
      (Fintype.card (AddChar L ℂ) : ℂ)⁻¹ *
        ∑ q : AddChar L ℂ, AddChar.dft f (k - q) * AddChar.dft g q := by
  have hg_inv : ∀ r : L, g r = (Fintype.card L : ℂ)⁻¹ * ∑ q : AddChar L ℂ, q r * AddChar.dft g q :=
    fun r ↦ by simpa [AddChar.dftInv_apply] using (AddChar.dftInv_dft_apply g r).symm
  rw [AddChar.dft_apply]
  have hpt : ∀ r : L, k (-r) * (f r * g r) =
      (Fintype.card L : ℂ)⁻¹ * ∑ q : AddChar L ℂ, ((k - q) (-r) * f r) * AddChar.dft g q := by
    intro r
    calc k (-r) * (f r * g r)
        = (Fintype.card L : ℂ)⁻¹ * (k (-r) * f r * ∑ q : AddChar L ℂ, q r * AddChar.dft g q) := by
          rw [hg_inv r]; ring
      _ = (Fintype.card L : ℂ)⁻¹ * ∑ q : AddChar L ℂ, ((k - q) (-r) * f r) * AddChar.dft g q := by
          rw [Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun q _ ↦ by rw [AddChar.sub_apply, neg_neg]; ring
  have hrew : (∑ r : L, k (-r) • (f r * g r)) =
      (Fintype.card L : ℂ)⁻¹ *
        ∑ q : AddChar L ℂ, (∑ r : L, (k - q) (-r) • f r) * AddChar.dft g q := by
    simp only [smul_eq_mul, hpt]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  rw [hrew, AddChar.card_eq]; simp [AddChar.dft_apply]

/-- On a translation-invariant lattice `L`, `localHubbardShiftU'` (`\label{secondd}`) is constant.
-/
theorem localHubbardShiftU'_eq_of_translationInvariant {L : Type*} [AddCommGroup L]
    (U Wbar : ℂ) (Gbar : Spin → ℝ) {Wc : TwoPointSpinKernel L}
    (hTI : ∀ x y : L, ∀ σ₁ σ₂ σ₃ σ₄ : Spin,
      Wc (x, σ₁, σ₂) (y, σ₃, σ₄) = Wc (x - y, σ₁, σ₂) (0, σ₃, σ₄)) (x : L) :
    localHubbardShiftU' U Wbar Gbar Wc x = localHubbardShiftU' U Wbar Gbar Wc 0 := by
  simp only [localHubbardShiftU'_apply, hTI x x, sub_self, hTI 0 0]

private lemma intervalIntegrable_finsetSum_fn {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ i ∈ s, f i τ) volume a b := by
  rw [show (fun τ ↦ ∑ i ∈ s, f i τ) = ∑ i ∈ s, f i from
    funext fun τ ↦ (Finset.sum_apply τ s f).symm]
  exact IntervalIntegrable.sum s h

private lemma summable_norm_dftInv {L : Type*} [AddCommGroup L] [Fintype L]
    (F : AddChar L ℂ → ℤ → ℂ) (hSum : ∀ q : AddChar L ℂ, Summable fun n : ℤ ↦ ‖F q n‖)
    (r : L) : Summable fun n : ℤ ↦ ‖AddChar.dftInv (fun q ↦ F q n) r‖ := by
  refine Summable.of_norm_bounded (g := fun n ↦ (Fintype.card L : ℝ)⁻¹ *
      ∑ q : AddChar L ℂ, ‖F q n‖) ((summable_sum fun q _ ↦ hSum q).mul_left _) fun n ↦ ?_
  rw [norm_norm, AddChar.dftInv_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ ↦ by
    rw [smul_eq_mul, norm_mul, q.norm_apply r, one_mul])

private lemma dft_integral_exp_matsubara {L : Type*} [AddCommGroup L] [Fintype L]
    {β : ℝ} (WcTransRT : L → ℝ → ℂ) (hInt : ∀ r : L, IntervalIntegrable (WcTransRT r) volume 0 β)
    (q : AddChar L ℂ) (l : ℤ) :
    (∫ τ in (0 : ℝ)..β, AddChar.dft (fun r ↦ WcTransRT r τ) q *
        Complex.exp (Complex.matsubaraBosonFreq β l * (τ : ℂ))) =
      ∑ r : L, q (-r) * ∫ τ in (0 : ℝ)..β, WcTransRT r τ *
        Complex.exp (Complex.matsubaraBosonFreq β l * (τ : ℂ)) := by
  simp only [AddChar.dft_apply, smul_eq_mul, Finset.sum_mul]
  have hrew : ∀ r : L, (fun τ ↦ q (-r) * WcTransRT r τ *
      Complex.exp (Complex.matsubaraBosonFreq β l * (τ : ℂ))) =
      fun τ ↦ q (-r) * (WcTransRT r τ *
        Complex.exp (Complex.matsubaraBosonFreq β l * (τ : ℂ))) := fun _ ↦ funext fun _ ↦ by ring
  rw [intervalIntegral.integral_finsetSum fun r _ ↦ ?_]
  · exact Finset.sum_congr rfl fun r _ ↦ by rw [hrew r, intervalIntegral.integral_const_mul]
  · rw [hrew r]; exact ((hInt r).mul_continuousOn (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn).const_mul _

private lemma intervalIntegrable_mul_of_hasSum_matsubara {β : ℝ} (hβ : 0 < β)
    {f g : ℝ → ℂ} {gHat : ℤ → ℂ}
    (hf : IntervalIntegrable f volume 0 β) (hg_sum : Summable fun n : ℤ ↦ ‖gHat n‖)
    (hg : ∀ τ : ℝ, HasSum (fun n : ℤ ↦ (β : ℂ)⁻¹ * gHat n *
        Complex.exp (-Complex.matsubaraBosonFreq β n * (τ : ℂ))) (g τ)) :
    IntervalIntegrable (fun τ : ℝ ↦ f τ * g τ) volume 0 β := by
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.uIoc 0 β)) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun N ↦ (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun τ ↦
        ((Equiv.intEquivNat.symm.hasSum_iff).mpr (hg τ)).tendsto_sum_nat)
  have hbound : ∀ τ : ℝ, ‖g τ‖ ≤ β⁻¹ * ∑' n : ℤ, ‖gHat n‖ := fun τ ↦ by
    rw [← (hg τ).tsum_eq]
    have htn : ∀ n : ℤ, ‖(β : ℂ)⁻¹ * gHat n *
        Complex.exp (-Complex.matsubaraBosonFreq β n * (τ : ℂ))‖ = β⁻¹ * ‖gHat n‖ := fun n ↦ by
      simp [norm_inv, abs_of_pos hβ, Complex.norm_exp]
    exact (norm_tsum_le_tsum_norm (by simp_rw [htn]; exact hg_sum.mul_left β⁻¹)).trans_eq
      (by simp_rw [htn, tsum_mul_left])
  refine (hf.norm.mul_const (β⁻¹ * ∑' n : ℤ, ‖gHat n‖)).mono_fun'
    (hf.aestronglyMeasurable_restrict_uIoc.mul hmeas) (Filter.Eventually.of_forall fun τ ↦ ?_)
  dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound τ) (norm_nonneg _)

/-- Momentum- and Matsubara-frequency derivation of `spinFlipSelfEnergyMatsubara`
(`\label{najsestnew3}`) via spatial `AddChar.dft` and imaginary-time Matsubara convolution. -/
theorem spinFlipSelfEnergyMatsubara_eq_dft_matsubara {L : Type*} [AddCommGroup L] [Fintype L]
    [DecidableEq L] {β : ℝ} (hβ : 0 < β) (U' : ℂ) (Gbar : Spin → ℝ)
    (WcTransRT : L → ℝ → ℂ) (WcLongRT : Spin → Spin → L → ℝ → ℂ)
    (WcLong : Spin → Spin → AddChar L ℂ → ℤ → ℂ)
    (hInt : ∀ r : L, IntervalIntegrable (WcTransRT r) volume 0 β)
    (hSum : ∀ σ₁ σ₂ : Spin, ∀ q : AddChar L ℂ, Summable fun n : ℤ ↦ ‖WcLong σ₁ σ₂ q n‖)
    (hLong : ∀ σ₁ σ₂ : Spin, ∀ r : L, ∀ τ : ℝ,
      HasSum (fun n : ℤ ↦ (β : ℂ)⁻¹ * AddChar.dftInv (fun q ↦ WcLong σ₁ σ₂ q n) r *
        Complex.exp (-Complex.matsubaraBosonFreq β n * (τ : ℂ))) (WcLongRT σ₁ σ₂ r τ))
    (k : AddChar L ℂ) (m : ℤ) :
    let WcTrans : AddChar L ℂ → ℤ → ℂ := fun q l ↦
      ∫ τ in (0 : ℝ)..β, AddChar.dft (fun r ↦ WcTransRT r τ) q *
        Complex.exp (Complex.matsubaraBosonFreq β l * (τ : ℂ))
    AddChar.dft (fun r : L ↦ if r = 0 then -U' else 0) k -
      ∫ τ in (0 : ℝ)..β, AddChar.dft (fun r : L ↦ ∑ σ₁ : Spin, ∑ σ₂ : Spin,
          (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * WcTransRT r τ * WcLongRT σ₁ σ₂ r τ) k *
        Complex.exp (Complex.matsubaraBosonFreq β m * (τ : ℂ)) =
      spinFlipSelfEnergyMatsubara β U' Gbar WcTrans WcLong k m := by
  intro WcTrans
  let E : ℤ → ℝ → ℂ := fun l τ ↦ Complex.exp (Complex.matsubaraBosonFreq β l * (τ : ℂ))
  let T : L → ℤ → ℂ := fun r l ↦ ∫ τ in (0 : ℝ)..β, WcTransRT r τ * E l τ
  let LInv : Spin → Spin → ℤ → L → ℂ := fun σ₁ σ₂ n r ↦ AddChar.dftInv (fun q ↦ WcLong σ₁ σ₂ q n) r
  have hloc : AddChar.dft (fun r : L ↦ if r = 0 then -U' else 0) k = -U' := by
    rw [AddChar.dft_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      fun _ _ h ↦ by simp [h]]
    simp
  have hLong_sum : ∀ σ₁ σ₂ : Spin, ∀ r : L, Summable fun n : ℤ ↦ ‖LInv σ₁ σ₂ n r‖ :=
    fun σ₁ σ₂ r ↦ summable_norm_dftInv (WcLong σ₁ σ₂) (hSum σ₁ σ₂) r
  have hprod_int : ∀ σ₁ σ₂ : Spin, ∀ r : L,
      IntervalIntegrable (fun τ : ℝ ↦ WcTransRT r τ * WcLongRT σ₁ σ₂ r τ) volume 0 β :=
    fun σ₁ σ₂ r ↦ intervalIntegrable_mul_of_hasSum_matsubara hβ (hInt r)
      (hLong_sum σ₁ σ₂ r) (hLong σ₁ σ₂ r)
  have hsum_int : (∫ τ in (0 : ℝ)..β, AddChar.dft (fun r : L ↦ ∑ σ₁ : Spin, ∑ σ₂ : Spin,
        (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * WcTransRT r τ * WcLongRT σ₁ σ₂ r τ) k * E m τ) =
      ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
        ∑ r : L, k (-r) * ∫ τ in (0 : ℝ)..β, WcTransRT r τ * WcLongRT σ₁ σ₂ r τ * E m τ := by
    have hi : ∀ σ₁ σ₂ : Spin, IntervalIntegrable (fun τ ↦ (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
        (AddChar.dft (fun r ↦ WcTransRT r τ * WcLongRT σ₁ σ₂ r τ) k * E m τ)) volume 0 β :=
      fun σ₁ σ₂ ↦ by
        simp_rw [AddChar.dft_apply, smul_eq_mul]
        exact ((intervalIntegrable_finsetSum_fn _ fun r _ ↦
          (hprod_int σ₁ σ₂ r).const_mul (k (-r))).mul_continuousOn (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).continuousOn).const_mul _
    have hrew : ∀ τ : ℝ, AddChar.dft (fun r : L ↦ ∑ σ₁ : Spin, ∑ σ₂ : Spin,
          (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * WcTransRT r τ * WcLongRT σ₁ σ₂ r τ) k * E m τ =
        ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
          (AddChar.dft (fun r ↦ WcTransRT r τ * WcLongRT σ₁ σ₂ r τ) k * E m τ) := fun τ ↦ by
      simp only [AddChar.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum fun σ₁ _ ↦
      intervalIntegrable_finsetSum_fn _ fun σ₂ _ ↦ hi σ₁ σ₂]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun σ₂ _ ↦ hi σ₁ σ₂]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      dft_integral_exp_matsubara (fun r τ ↦ WcTransRT r τ * WcLongRT σ₁ σ₂ r τ)
        (hprod_int σ₁ σ₂) k m]
  have hbound_T : ∀ r : L, ∃ C : ℝ, ∀ l : ℤ, ‖T r l‖ ≤ C := fun r ↦
    ⟨∫ τ in (0 : ℝ)..β, ‖WcTransRT r τ‖, fun l ↦ (intervalIntegral.norm_integral_le_integral_norm
      hβ.le).trans_eq (intervalIntegral.integral_congr fun τ _ ↦ by
        rw [norm_mul, Complex.norm_exp]; simp)⟩
  have hspin_eval : ∀ σ₁ σ₂ : Spin,
      (∑ r : L, k (-r) * ∫ τ in (0 : ℝ)..β, WcTransRT r τ * WcLongRT σ₁ σ₂ r τ * E m τ) =
        ((Fintype.card (AddChar L ℂ) : ℂ) * (β : ℂ))⁻¹ *
          ∑ q : AddChar L ℂ, ∑' n : ℤ, WcTrans (k - q) (m - n) * WcLong σ₁ σ₂ q n := by
    intro σ₁ σ₂
    have hconv_r : ∀ r : L, (∫ τ in (0 : ℝ)..β, WcTransRT r τ * WcLongRT σ₁ σ₂ r τ * E m τ) =
        (β : ℂ)⁻¹ * ∑' n : ℤ, T r (m - n) * LInv σ₁ σ₂ n r := fun r ↦
      integral_matsubara_product_eq_tsum hβ (hInt r) (hLong_sum σ₁ σ₂ r) (hLong σ₁ σ₂ r) m
    have hsum_r : ∀ r : L, Summable fun n : ℤ ↦ k (-r) * (T r (m - n) * LInv σ₁ σ₂ n r) :=
      fun r ↦ by
        obtain ⟨C, hC⟩ := hbound_T r
        refine Summable.of_norm_bounded (g := fun n ↦ C * ‖LInv σ₁ σ₂ n r‖)
          ((hLong_sum σ₁ σ₂ r).mul_left C) fun n ↦ ?_
        rw [norm_mul, k.norm_apply (-r), one_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hC (m - n)) (norm_nonneg _)
    have hpull_r : (∑ r : L, k (-r) * ((β : ℂ)⁻¹ * ∑' n : ℤ, T r (m - n) * LInv σ₁ σ₂ n r)) =
        (β : ℂ)⁻¹ * ∑' n : ℤ, ∑ r : L, k (-r) * (T r (m - n) * LInv σ₁ σ₂ n r) := by
      simp_rw [mul_left_comm _ (β : ℂ)⁻¹]; rw [← Finset.mul_sum]; congr 1
      simp_rw [← tsum_mul_left]; exact (Summable.tsum_finsetSum fun r _ ↦ hsum_r r).symm
    have hdft_n : ∀ n : ℤ, (∑ r : L, k (-r) * (T r (m - n) * LInv σ₁ σ₂ n r)) =
        (Fintype.card (AddChar L ℂ) : ℂ)⁻¹ *
          ∑ q : AddChar L ℂ, WcTrans (k - q) (m - n) * WcLong σ₁ σ₂ q n := fun n ↦ by
      have hconv := dft_mul_eq_sum_dft (fun r ↦ T r (m - n)) (fun r ↦ LInv σ₁ σ₂ n r) k
      have hf_dft : ∀ q : AddChar L ℂ, AddChar.dft (fun r ↦ T r (m - n)) q = WcTrans q (m - n) :=
        fun q ↦ by
          simp only [AddChar.dft_apply, smul_eq_mul, T, E]
          exact (dft_integral_exp_matsubara WcTransRT hInt q (m - n)).symm
      rw [AddChar.dft_dftInv] at hconv
      simp_rw [hf_dft, AddChar.dft_apply, smul_eq_mul] at hconv; exact hconv
    have hsum_q : ∀ q : AddChar L ℂ,
        Summable fun n : ℤ ↦ WcTrans (k - q) (m - n) * WcLong σ₁ σ₂ q n := fun q ↦ by
      choose C hC using hbound_T
      refine Summable.of_norm_bounded (g := fun n ↦ (∑ r : L, C r) * ‖WcLong σ₁ σ₂ q n‖)
        ((hSum σ₁ σ₂ q).mul_left _) fun n ↦ ?_
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show WcTrans (k - q) (m - n) = ∑ r : L, (k - q) (-r) * T r (m - n) from
        dft_integral_exp_matsubara WcTransRT hInt (k - q) (m - n)]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
        rw [norm_mul, (k - q).norm_apply (-r), one_mul]; exact hC r (m - n))
    simp_rw [hconv_r]; rw [hpull_r]
    simp_rw [hdft_n, tsum_mul_left, Summable.tsum_finsetSum fun q _ ↦ hsum_q q]; ring
  rw [hloc, hsum_int, spinFlipSelfEnergyMatsubara_def]
  simp_rw [hspin_eval, mul_left_comm ((Gbar _ : ℂ) * _), ← Finset.mul_sum]; congr 2
  simp_rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

end Papers.arxiv_2111_00908
