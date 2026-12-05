module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo R. Laing, "The effects of degree
   distributions in random networks of Type-I neurons", arXiv:2104.14666,
   https://arxiv.org/abs/2104.14666, DOI: https://doi.org/10.1103/PhysRevE.103.052305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Poisson.Series

/-!
# Theta Neuron Dynamics, Lorentzian Residue Evaluation, and Ott/Antonsen Reduction

This module formalizes under standard Lean axioms the single-neuron, discrete-network, and
Ott/Antonsen continuum-reduction foundations of Carlo R. Laing, *"The effects of degree
distributions in random networks of Type-I neurons"*, Phys. Rev. E 103, 052305 (`arXiv:2104.14666`).

## Main declarations

* `lorentzianPdf`, `integral_lorentzianPdf`, `integral_uhp_mul_lorentzianPdf`: Lorentzian
  heterogeneity density, normalization, and upper-half-plane residue / Poisson integral theorem.
* `thetaVelocity`, `qifVelocity`, `thetaStableEq`, `thetaUnstableEq`, `thetaOscillationFreq`,
  `thetaOscillationPeriod`, `thetaOscillationSolution`: SNIC bifurcation trichotomy across
  subthreshold, critical, and suprathreshold regimes, plus QIF equivalence (`V = tan (θ / 2)`).
* `ottAntonsenPhaseDensity`, `ottAntonsenJointDensity`, `firstHarmonicVelocity`,
  `gapJunctionPhaseVelocity`, `ottAntonsen_continuity_pde`: Poisson-kernel invariant manifold,
  Fourier moments, Lorentzian order-parameter evaluation, and pointwise continuity PDE.
* `firingRateFromOrderParam`, `integral_thetaFlux_pi`,
  `integral_ottAntonsenJointDensity_pi_ne_firingRate`: firing-rate probability flux through `θ = π`
  and formalization note on the omitted factor `v(π) = 2` in the unscaled marginal integral.

## Source correspondence

* `revised.tex` lines 134–167: `thetaVelocity`, `discreteSynapticCurrent`, `lorentzianPdf`,
  `thetaVelocity_eq_zero_iff_of_neg`, `hasDerivAt_thetaOscillationSolution`.
* `revised.tex` lines 186–217: `ottAntonsenPhaseDensity`, `ottAntonsenJointDensity`,
  `ottAntonsen_theta_continuity_pde`, `integral_ottAntonsenJointDensity_orderParam`,
  `firingRateFromOrderParam`, `integral_thetaFlux_pi`.
* `revised.tex` lines 506–607 (`eq:dVdta`, `eq:dth1`, `eq:dth2`, `eq:cont`, `eq:v`, `eq:dzdt`):
  `cos_half_ne_zero_iff`, `tan_half_eq_sin_div_one_add_cos`, `hasDerivAt_tan_half_of_theta`,
  `hasDerivAt_two_arctan_of_qif`, `continuous_regularizedGapPulse`,
  `discreteGapJunctionQif_to_theta`, `ottAntonsen_gapJunction_continuity_pde`.

## Formalization Notes

* In `revised.tex` line 215 (Sec. II.A), the middle integral `∫_{-∞}^∞ f(π, η | k, t) dη` omits the
  threshold phase velocity `v(π, k, η, t) = 2`; both the prose flux definition and `(1 / π)
  Re((1 - b̄) / (1 + b̄))` equal `2 ∫_{-∞}^∞ f(π, η | k, t) dη`
  (`integral_ottAntonsenJointDensity_pi`, `integral_thetaFlux_pi`,
  `integral_ottAntonsenJointDensity_pi_ne_firingRate`).
-/

public section

namespace Papers.arxiv_2104_14666

open Complex Filter MeasureTheory Metric Real Set
open scoped Topology

/-! ### Section 1: Lorentzian Heterogeneity Distribution and Upper-Half-Plane Residue Theorem -/

/-- Lorentzian probability density with center `η₀` and half-width-at-half-maximum `Δ`. -/
noncomputable def lorentzianPdf (η₀ Δ η : ℝ) : ℝ := (Δ / Real.pi) / ((η - η₀) ^ 2 + Δ ^ 2)
theorem lorentzianPdf_def (η₀ Δ η : ℝ) :
    lorentzianPdf η₀ Δ η = (Δ / Real.pi) / ((η - η₀) ^ 2 + Δ ^ 2) := by rfl

/-- For `0 < Δ`, the Lorentzian density is strictly positive everywhere on `ℝ`. -/
theorem lorentzianPdf_pos {η₀ Δ : ℝ} (hΔ : 0 < Δ) (η : ℝ) : 0 < lorentzianPdf η₀ Δ η := by
  rw [lorentzianPdf_def]; positivity

/-- For `0 ≤ Δ`, the Lorentzian density is nonnegative everywhere on `ℝ`. -/
theorem lorentzianPdf_nonneg {η₀ Δ : ℝ} (hΔ : 0 ≤ Δ) (η : ℝ) : 0 ≤ lorentzianPdf η₀ Δ η := by
  rw [lorentzianPdf_def]; positivity

/-- Reflection symmetry of the Lorentzian density across its center `η₀`. -/
@[simp]
theorem lorentzianPdf_reflect (η₀ Δ η : ℝ) :
    lorentzianPdf η₀ Δ (2 * η₀ - η) = lorentzianPdf η₀ Δ η := by
  rw [lorentzianPdf_def, lorentzianPdf_def]; congr 2; ring

/-- Peak value of the Lorentzian density at its center `η = η₀` for `Δ ≠ 0`. -/
theorem lorentzianPdf_self {η₀ Δ : ℝ} (hΔ : Δ ≠ 0) :
    lorentzianPdf η₀ Δ η₀ = 1 / (Real.pi * Δ) := by
  have := Real.pi_ne_zero; rw [lorentzianPdf_def]; field_simp; ring

/-- Exact half-maximum value of the Lorentzian density at `η₀ + Δ` for `0 < Δ`. -/
theorem lorentzianPdf_add_hwhm {η₀ Δ : ℝ} (hΔ : 0 < Δ) :
    lorentzianPdf η₀ Δ (η₀ + Δ) = lorentzianPdf η₀ Δ η₀ / 2 := by
  have := hΔ.ne'; have := Real.pi_ne_zero
  rw [lorentzianPdf_self hΔ.ne', lorentzianPdf_def]; field_simp; ring

/-- Exact half-maximum value of the Lorentzian density at `η₀ - Δ` for `0 < Δ`. -/
theorem lorentzianPdf_sub_hwhm {η₀ Δ : ℝ} (hΔ : 0 < Δ) :
    lorentzianPdf η₀ Δ (η₀ - Δ) = lorentzianPdf η₀ Δ η₀ / 2 := by
  have hsym : η₀ - Δ = 2 * η₀ - (η₀ + Δ) := by ring
  rw [hsym, lorentzianPdf_reflect, lorentzianPdf_add_hwhm hΔ]

/-- Continuity of `lorentzianPdf η₀ Δ` on `ℝ` when `Δ ≠ 0`. -/
theorem continuous_lorentzianPdf (η₀ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Continuous (lorentzianPdf η₀ Δ) := by
  rw [funext (lorentzianPdf_def η₀ Δ)]
  refine Continuous.div continuous_const (by fun_prop) fun η ↦ ?_
  have := sq_pos_of_ne_zero hΔ; positivity

private noncomputable abbrev lorentzianSub (η₀ Δ ψ : ℝ) : ℝ := η₀ + Δ * Real.tan (ψ / 2)

private lemma half_mem_Ioo_pi_div_two {ψ : ℝ} (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    ψ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩

private lemma exp_ofReal_mul_I_eq (θ : ℝ) :
    Complex.exp (↑θ * Complex.I) = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma cos_eq_double_half (θ : ℝ) : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
  rw [← Real.cos_two_mul]; congr 1; ring

private lemma sin_eq_double_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  rw [← Real.sin_two_mul]; congr 1; ring

private lemma hasDerivWithinAt_lorentzianSub (η₀ Δ : ℝ) {ψ : ℝ}
    (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivWithinAt (lorentzianSub η₀ Δ) (Δ / (2 * Real.cos (ψ / 2) ^ 2))
      (Ioo (-Real.pi) Real.pi) ψ := by
  have hcos : Real.cos (ψ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (half_mem_Ioo_pi_div_two hψ)).ne'
  have htan := (Real.hasDerivAt_tan hcos).comp ψ ((hasDerivAt_id ψ).div_const 2)
  convert ((hasDerivAt_const ψ η₀).add (htan.const_mul Δ)).hasDerivWithinAt using 1
  · ext x; rfl
  · ring

private lemma injOn_lorentzianSub (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    InjOn (lorentzianSub η₀ Δ) (Ioo (-Real.pi) Real.pi) := by
  intro ψ₁ h₁ ψ₂ h₂ heq
  have htan : Real.tan (ψ₁ / 2) = Real.tan (ψ₂ / 2) := mul_left_cancel₀ hΔ.ne' (by linarith)
  have h₁' := half_mem_Ioo_pi_div_two h₁; have h₂' := half_mem_Ioo_pi_div_two h₂
  have harc : ψ₁ / 2 = ψ₂ / 2 := by
    rw [← Real.arctan_tan h₁'.1 h₁'.2, ← Real.arctan_tan h₂'.1 h₂'.2, htan]
  linarith

private lemma image_lorentzianSub (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    lorentzianSub η₀ Δ '' Ioo (-Real.pi) Real.pi = univ := by
  refine eq_univ_iff_forall.mpr fun η ↦ ⟨2 * Real.arctan ((η - η₀) / Δ), ?_, ?_⟩
  · have harc := Real.arctan_mem_Ioo ((η - η₀) / Δ)
    exact ⟨by linarith [harc.1], by linarith [harc.2]⟩
  · have hhalf : 2 * Real.arctan ((η - η₀) / Δ) / 2 = Real.arctan ((η - η₀) / Δ) := by ring
    have := hΔ.ne'; dsimp [lorentzianSub]; rw [hhalf, Real.tan_arctan]; field_simp; ring

private lemma abs_deriv_mul_lorentzianPdf_sub (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {ψ : ℝ} (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    |Δ / (2 * Real.cos (ψ / 2) ^ 2)| * lorentzianPdf η₀ Δ (lorentzianSub η₀ Δ ψ) =
      1 / (2 * Real.pi) := by
  have hcos : 0 < Real.cos (ψ / 2) := Real.cos_pos_of_mem_Ioo (half_mem_Ioo_pi_div_two hψ)
  rw [abs_of_pos (by positivity), lorentzianPdf_def]; dsimp [lorentzianSub]
  rw [Real.tan_eq_sin_div_cos]
  have := hcos.ne'; have := hΔ.ne'; have := Real.pi_ne_zero
  have hden : (η₀ + Δ * (Real.sin (ψ / 2) / Real.cos (ψ / 2)) - η₀) ^ 2 + Δ ^ 2 =
      Δ ^ 2 / Real.cos (ψ / 2) ^ 2 := by
    field_simp; linear_combination Δ ^ 2 * Real.sin_sq_add_cos_sq (ψ / 2)
  rw [hden]; field_simp

/-- The Lorentzian density is integrable on `ℝ` whenever `0 < Δ`. -/
theorem integrable_lorentzianPdf (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (lorentzianPdf η₀ Δ) := by
  rw [← integrableOn_univ, ← image_lorentzianSub η₀ hΔ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun ψ hψ ↦ hasDerivWithinAt_lorentzianSub η₀ Δ hψ) (injOn_lorentzianSub η₀ hΔ)]
  refine (integrableOn_const (C := 1 / (2 * Real.pi)) (hs := measure_Ioo_lt_top.ne)).congr_fun
    (fun ψ hψ ↦ ?_) measurableSet_Ioo
  simp [smul_eq_mul, abs_deriv_mul_lorentzianPdf_sub η₀ hΔ hψ]

/-- Total mass normalization `∫ η : ℝ, lorentzianPdf η₀ Δ η = 1` for `0 < Δ`. -/
theorem integral_lorentzianPdf (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (∫ η : ℝ, lorentzianPdf η₀ Δ η) = 1 := by
  rw [← setIntegral_univ, ← image_lorentzianSub η₀ hΔ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun ψ hψ ↦ hasDerivWithinAt_lorentzianSub η₀ Δ hψ) (injOn_lorentzianSub η₀ hΔ)]
  have hcongr : EqOn (fun ψ ↦ |Δ / (2 * Real.cos (ψ / 2) ^ 2)| •
        lorentzianPdf η₀ Δ (lorentzianSub η₀ Δ ψ))
      (fun _ ↦ 1 / (2 * Real.pi)) (Ioo (-Real.pi) Real.pi) :=
    fun ψ hψ ↦ by simp [smul_eq_mul, abs_deriv_mul_lorentzianPdf_sub η₀ hΔ hψ]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Real.volume_real_Ioo,
    sub_neg_eq_add, ← two_mul, smul_eq_mul, max_eq_left (by positivity : 0 ≤ 2 * Real.pi)]
  have := Real.pi_ne_zero; field_simp

private noncomputable abbrev cayleyUhp (η₀ Δ : ℝ) (w : ℂ) : ℂ :=
  ↑η₀ + Complex.I * ↑Δ * (1 + w) / (1 - w)

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have hw1 : w = 1 := (sub_eq_zero.mp h).symm
  rw [hw1, norm_one] at hw; exact lt_irrefl 1 hw

private lemma cayleyUhp_im_pos (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (cayleyUhp η₀ Δ w).im := by
  have hrew : cayleyUhp η₀ Δ w = ↑η₀ + ↑Δ * (Complex.I * ((1 + w) / (1 - w))) := by
    dsimp [cayleyUhp]; ring
  have hkern : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)) 1
    simpa [poissonKernel_def, herglotzRieszKernel_def, add_comm] using hp.symm
  rw [hrew]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, hkern]
  have := sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw))
  have hnw : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  positivity

private lemma one_add_exp_ne_zero_of_mem_Ioo {ψ : ℝ} (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    (1 : ℂ) + Complex.exp (↑ψ * Complex.I) ≠ 0 := by
  have hcos : 0 < Real.cos (ψ / 2) := Real.cos_pos_of_mem_Ioo (half_mem_Ioo_pi_div_two hψ)
  have hre : ((1 : ℂ) + Complex.exp (↑ψ * Complex.I)).re = 2 * Real.cos (ψ / 2) ^ 2 := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, cos_eq_double_half]; ring
  intro h0
  have hre0 : ((1 : ℂ) + Complex.exp (↑ψ * Complex.I)).re = 0 := by simp [h0]
  have : 0 < 2 * Real.cos (ψ / 2) ^ 2 := by positivity
  linarith

private lemma cayleyUhp_boundary_eq (η₀ Δ : ℝ) {ψ : ℝ} (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    cayleyUhp η₀ Δ (-Complex.exp (↑ψ * Complex.I)) = ↑(lorentzianSub η₀ Δ ψ) := by
  have hexp_ne := one_add_exp_ne_zero_of_mem_Ioo hψ
  have hcos : Real.cos (ψ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (half_mem_Ioo_pi_div_two hψ)).ne'
  have hkey : Complex.I * (1 + -Complex.exp (↑ψ * Complex.I)) /
      (1 - -Complex.exp (↑ψ * Complex.I)) = ↑(Real.tan (ψ / 2)) := by
    rw [sub_neg_eq_add, Real.tan_eq_sin_div_cos, Complex.ofReal_div,
      div_eq_div_iff hexp_ne (Complex.ofReal_ne_zero.mpr hcos), exp_ofReal_mul_I_eq,
      cos_eq_double_half ψ, sin_eq_double_half ψ]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, pow_two] <;>
      grind [Real.sin_sq_add_cos_sq (ψ / 2)]
  dsimp [cayleyUhp, lorentzianSub]
  have hmul : Complex.I * ↑Δ * (1 + -Complex.exp (↑ψ * Complex.I)) /
      (1 - -Complex.exp (↑ψ * Complex.I)) =
      ↑Δ * (Complex.I * (1 + -Complex.exp (↑ψ * Complex.I)) /
        (1 - -Complex.exp (↑ψ * Complex.I))) := by ring
  rw [hmul, hkey]; push_cast; rfl

private lemma circleAverage_cayley_eq (η₀ : ℝ) {Δ r : ℝ} (hΔ : 0 < Δ)
    (hr0 : 0 < r) (hr1 : r < 1) {α : ℂ → ℂ} (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im}) :
    (2 * Real.pi)⁻¹ • (∫ ψ in Ioo (-Real.pi) Real.pi,
        α (cayleyUhp η₀ Δ (-↑r * Complex.exp (↑ψ * Complex.I)))) =
      α (↑η₀ + ↑Δ * Complex.I) := by
  have hd_closed : ∀ w ∈ closedBall (0 : ℂ) |-r|,
      DifferentiableAt ℂ (fun z ↦ α (cayleyUhp η₀ Δ z)) w := fun w hw ↦ by
    rw [abs_neg, abs_of_pos hr0, mem_closedBall_zero_iff] at hw
    have hw1 : ‖w‖ < 1 := hw.trans_lt hr1
    have hsub := one_sub_ne_zero_of_norm_lt_one hw1
    have hcay : DifferentiableAt ℂ (cayleyUhp η₀ Δ) w := by fun_prop (disch := exact hsub)
    have him : cayleyUhp η₀ Δ w ∈ {z : ℂ | 0 < z.im} := cayleyUhp_im_pos η₀ hΔ hw1
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    exact ((hdiff _ him).differentiableAt (hopen.mem_nhds him)).comp w hcay
  have havg : Real.circleAverage (fun z ↦ α (cayleyUhp η₀ Δ z)) 0 (-r) =
      α (↑η₀ + ↑Δ * Complex.I) := by
    rw [circleAverage_of_differentiable_on_off_countable countable_empty
      (fun w hw ↦ (hd_closed w hw).continuousAt.continuousWithinAt)
      fun w hw ↦ hd_closed w (ball_subset_closedBall hw.1)]
    exact congrArg α (by simp [cayleyUhp, mul_comm])
  rw [Real.circleAverage_def] at havg
  have hper : Function.Periodic
      (fun ψ : ℝ ↦ α (cayleyUhp η₀ Δ (circleMap 0 (-r) ψ))) (2 * Real.pi) :=
    fun ψ ↦ by simp [periodic_circleMap 0 (-r) ψ]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [(by ring : -Real.pi + 2 * Real.pi = Real.pi),
    (by ring : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi)] at hshift
  rw [← hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at havg
  convert havg using 3; ext ψ; simp [circleMap]

/-- Bochner integrability of `η ↦ α η * lorentzianPdf η₀ Δ η` on `ℝ` for any function `α`
continuous and bounded on `{z : ℂ | 0 ≤ z.im}`. -/
theorem integrable_uhp_mul_lorentzianPdf (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {α : ℂ → ℂ}
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hbdd : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ M) :
    Integrable (fun η : ℝ ↦ α ↑η * (lorentzianPdf η₀ Δ η : ℂ)) := by
  obtain ⟨M, hM⟩ := hbdd
  rw [← integrableOn_univ, ← image_lorentzianSub η₀ hΔ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun ψ hψ ↦ hasDerivWithinAt_lorentzianSub η₀ Δ hψ) (injOn_lorentzianSub η₀ hΔ)]
  have hsub_cont : ContinuousOn (fun ψ : ℝ ↦ α ↑(lorentzianSub η₀ Δ ψ))
      (Ioo (-Real.pi) Real.pi) :=
    hcont.comp (Complex.continuous_ofReal.comp_continuousOn <| continuousOn_const.add <|
      continuousOn_const.mul <| Real.continuousOn_tan.comp
        (continuous_id.div_const 2).continuousOn
        fun ψ hψ ↦ (Real.cos_pos_of_mem_Ioo (half_mem_Ioo_pi_div_two hψ)).ne')
      fun ψ _ ↦ le_of_eq (Complex.ofReal_im _).symm
  have hint_sub : IntegrableOn
      (fun ψ : ℝ ↦ (1 / (2 * Real.pi) : ℝ) • α ↑(lorentzianSub η₀ Δ ψ))
      (Ioo (-Real.pi) Real.pi) := by
    refine Integrable.mono'
      (integrableOn_const (C := (1 / (2 * Real.pi)) * max M 0) (hs := measure_Ioo_lt_top.ne))
      ((hsub_cont.const_smul (1 / (2 * Real.pi) : ℝ)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    gcongr; exact (hM _ (le_of_eq (Complex.ofReal_im _).symm)).trans (le_max_left M 0)
  refine hint_sub.congr_fun (fun ψ hψ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [real_smul, real_smul, ← abs_deriv_mul_lorentzianPdf_sub η₀ hΔ hψ]
  push_cast; ring

/-- **Upper-Half-Plane Lorentzian Residue / Poisson Theorem**: for `0 < Δ` and any `α : ℂ → ℂ`
continuous and bounded on `{z : ℂ | 0 ≤ z.im}` and holomorphic on `{z : ℂ | 0 < z.im}`,
integrating `α(η)` against `lorentzianPdf η₀ Δ η` over `ℝ` evaluates `α` at `η₀ + i Δ`. -/
theorem integral_uhp_mul_lorentzianPdf (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {α : ℂ → ℂ}
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ M) :
    (∫ η : ℝ, α ↑η * (lorentzianPdf η₀ Δ η : ℂ)) = α (↑η₀ + ↑Δ * Complex.I) := by
  obtain ⟨M, hM⟩ := hbdd
  rw [← setIntegral_univ, ← image_lorentzianSub η₀ hΔ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun ψ hψ ↦ hasDerivWithinAt_lorentzianSub η₀ Δ hψ) (injOn_lorentzianSub η₀ hΔ)]
  have hcongr : EqOn
      (fun ψ ↦ |Δ / (2 * Real.cos (ψ / 2) ^ 2)| •
        (α ↑(lorentzianSub η₀ Δ ψ) * (lorentzianPdf η₀ Δ (lorentzianSub η₀ Δ ψ) : ℂ)))
      (fun ψ ↦ (2 * Real.pi)⁻¹ • α ↑(lorentzianSub η₀ Δ ψ)) (Ioo (-Real.pi) Real.pi) := by
    intro ψ hψ; dsimp only
    rw [real_smul, real_smul, ← one_div, ← abs_deriv_mul_lorentzianPdf_sub η₀ hΔ hψ]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_smul]
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n : ℕ, 0 < r n := fun n ↦ by
    dsimp [r]; rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr1 : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp [r]; have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  let F : ℕ → ℝ → ℂ := fun n ψ ↦ α (cayleyUhp η₀ Δ (-↑(r n) * Complex.exp (↑ψ * Complex.I)))
  have hnorm_rn : ∀ n (ψ : ℝ), ‖-↑(r n) * Complex.exp (↑ψ * Complex.I)‖ < 1 := fun n ψ ↦ by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0 n),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1 n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
    fun n ↦ Continuous.aestronglyMeasurable <|
      hcont.comp_continuous
        (continuous_const.add ((continuous_const.mul (by fun_prop)).div (by fun_prop)
          fun ψ ↦ one_sub_ne_zero_of_norm_lt_one (hnorm_rn n ψ)))
        fun ψ ↦ (cayleyUhp_im_pos η₀ hΔ (hnorm_rn n ψ)).le
  have hF_bound : ∀ n : ℕ, ∀ᵐ ψ ∂volume.restrict (Ioo (-Real.pi) Real.pi), ‖F n ψ‖ ≤ max M 0 :=
    fun n ↦ Eventually.of_forall fun ψ ↦
      (hM _ (cayleyUhp_im_pos η₀ hΔ (hnorm_rn n ψ)).le).trans (le_max_left M 0)
  have hF_lim : ∀ᵐ ψ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      Tendsto (fun n : ℕ ↦ F n ψ) atTop (𝓝 (α ↑(lorentzianSub η₀ Δ ψ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
    have hw_lim : Tendsto (fun n : ℕ ↦ -↑(r n) * Complex.exp (↑ψ * Complex.I))
        atTop (𝓝 (-Complex.exp (↑ψ * Complex.I))) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hr_tendsto).neg.mul_const
        (Complex.exp (↑ψ * Complex.I))
    have hne : (1 : ℂ) - -Complex.exp (↑ψ * Complex.I) ≠ 0 := by
      simpa [sub_neg_eq_add] using one_add_exp_ne_zero_of_mem_Ioo hψ
    have hcay_at : ContinuousAt (cayleyUhp η₀ Δ) (-Complex.exp (↑ψ * Complex.I)) := by
      fun_prop (disch := exact hne)
    have hz_lim : Tendsto (fun n : ℕ ↦ cayleyUhp η₀ Δ (-↑(r n) * Complex.exp (↑ψ * Complex.I)))
        atTop (𝓝 ↑(lorentzianSub η₀ Δ ψ)) := by
      rw [← cayleyUhp_boundary_eq η₀ Δ hψ]; exact hcay_at.tendsto.comp hw_lim
    have hz_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (s := {z : ℂ | 0 ≤ z.im}) _ hz_lim
      (Eventually.of_forall fun n ↦ (cayleyUhp_im_pos η₀ hΔ (hnorm_rn n ψ)).le)
    exact (hcont _ (le_of_eq (Complex.ofReal_im _).symm)).tendsto.comp hz_within
  have hdct := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ max M 0)
    hF_meas (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hF_bound hF_lim
  have hconst_lim : Tendsto
      (fun n : ℕ ↦ (2 * Real.pi)⁻¹ • ∫ ψ in Ioo (-Real.pi) Real.pi, F n ψ)
      atTop (𝓝 (α (↑η₀ + ↑Δ * Complex.I))) := by
    simp_rw [F, circleAverage_cayley_eq η₀ hΔ (hr0 _) (hr1 _) hdiff]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hdct.const_smul (2 * Real.pi)⁻¹) hconst_lim

/-! ### Section 2: Single Theta Neuron, SNIC Bifurcation, Oscillations, and QIF Equivalence -/

/-- Phase velocity `1 - cos θ + (1 + cos θ) * drive` of a single theta neuron. -/
noncomputable def thetaVelocity (drive θ : ℝ) : ℝ := 1 - Real.cos θ + (1 + Real.cos θ) * drive
theorem thetaVelocity_def (drive θ : ℝ) :
    thetaVelocity drive θ = 1 - Real.cos θ + (1 + Real.cos θ) * drive := by rfl

/-- Voltage velocity `drive + V ^ 2` of a quadratic integrate-and-fire (QIF) neuron. -/
def qifVelocity (drive V : ℝ) : ℝ := drive + V ^ 2
theorem qifVelocity_def (drive V : ℝ) : qifVelocity drive V = drive + V ^ 2 := by rfl

@[simp]
theorem thetaVelocity_pi (drive : ℝ) : thetaVelocity drive Real.pi = 2 := by
  rw [thetaVelocity_def, Real.cos_pi]; ring

@[simp]
theorem thetaVelocity_neg_pi (drive : ℝ) : thetaVelocity drive (-Real.pi) = 2 := by
  rw [thetaVelocity_def, Real.cos_neg, Real.cos_pi]; ring

@[simp]
theorem thetaVelocity_zero (drive : ℝ) : thetaVelocity drive 0 = 2 * drive := by
  rw [thetaVelocity_def, Real.cos_zero]; ring

/-- The theta-neuron velocity is `2π`-periodic in `θ`. -/
theorem periodic_thetaVelocity (drive : ℝ) :
    Function.Periodic (thetaVelocity drive) (2 * Real.pi) := fun θ ↦ by
  simp [thetaVelocity_def, Real.cos_add_two_pi]

/-- Derivative of `thetaVelocity drive` with respect to phase `θ`. -/
theorem hasDerivAt_thetaVelocity (drive θ : ℝ) :
    HasDerivAt (thetaVelocity drive) ((1 - drive) * Real.sin θ) θ := by
  have hcos := Real.hasDerivAt_cos θ
  convert ((hasDerivAt_const θ (1 : ℝ)).sub hcos).add
    (((hasDerivAt_const θ (1 : ℝ)).add hcos).mul_const drive) using 1
  · ext φ; exact thetaVelocity_def drive φ
  · ring

/-- Stable equilibrium phase `-2 arctan (√(-drive))` of the subthreshold theta neuron. -/
noncomputable def thetaStableEq (drive : ℝ) : ℝ := -2 * Real.arctan (Real.sqrt (-drive))
theorem thetaStableEq_def (drive : ℝ) :
    thetaStableEq drive = -2 * Real.arctan (Real.sqrt (-drive)) := by rfl

/-- Unstable equilibrium phase `2 arctan (√(-drive))` of the subthreshold theta neuron. -/
noncomputable def thetaUnstableEq (drive : ℝ) : ℝ := 2 * Real.arctan (Real.sqrt (-drive))
theorem thetaUnstableEq_def (drive : ℝ) :
    thetaUnstableEq drive = 2 * Real.arctan (Real.sqrt (-drive)) := by rfl

/-- For `drive < 0`, the stable equilibrium lies strictly in `(-π, 0)`. -/
theorem thetaStableEq_mem_Ioo {drive : ℝ} (h : drive < 0) :
    thetaStableEq drive ∈ Ioo (-Real.pi) 0 := by
  rw [thetaStableEq_def]
  have harc0 : 0 < Real.arctan (Real.sqrt (-drive)) := by
    simpa using Real.arctan_strictMono (Real.sqrt_pos.mpr (neg_pos.mpr h))
  have harc_pi := Real.arctan_lt_pi_div_two (Real.sqrt (-drive))
  exact ⟨by linarith, by linarith⟩

/-- For `drive < 0`, the unstable equilibrium lies strictly in `(0, π)`. -/
theorem thetaUnstableEq_mem_Ioo {drive : ℝ} (h : drive < 0) :
    thetaUnstableEq drive ∈ Ioo 0 Real.pi := by
  rw [thetaUnstableEq_def]
  have harc0 : 0 < Real.arctan (Real.sqrt (-drive)) := by
    simpa using Real.arctan_strictMono (Real.sqrt_pos.mpr (neg_pos.mpr h))
  have harc_pi := Real.arctan_lt_pi_div_two (Real.sqrt (-drive))
  exact ⟨by linarith, by linarith⟩

/-- For `drive < 0`, the stable and unstable equilibria are distinct. -/
theorem thetaStableEq_ne_thetaUnstableEq {drive : ℝ} (h : drive < 0) :
    thetaStableEq drive ≠ thetaUnstableEq drive := by
  linarith [(thetaStableEq_mem_Ioo h).2, (thetaUnstableEq_mem_Ioo h).1]

private lemma thetaVelocity_two_arctan_eq (drive x : ℝ) :
    thetaVelocity drive (2 * Real.arctan x) = 2 * (x ^ 2 + drive) / (1 + x ^ 2) := by
  rw [thetaVelocity_def, Real.cos_two_mul, Real.cos_sq_arctan]
  have : 0 < 1 + x ^ 2 := by positivity
  field_simp; ring

/-- For `drive ≤ 0`, `thetaStableEq drive` is a fixed point of `thetaVelocity drive`. -/
theorem thetaVelocity_thetaStableEq {drive : ℝ} (h : drive ≤ 0) :
    thetaVelocity drive (thetaStableEq drive) = 0 := by
  have hrw : thetaStableEq drive = 2 * Real.arctan (-Real.sqrt (-drive)) := by
    rw [thetaStableEq_def, Real.arctan_neg]; ring
  rw [hrw, thetaVelocity_two_arctan_eq, neg_sq, Real.sq_sqrt (neg_nonneg.mpr h)]; ring

/-- For `drive ≤ 0`, `thetaUnstableEq drive` is a fixed point of `thetaVelocity drive`. -/
theorem thetaVelocity_thetaUnstableEq {drive : ℝ} (h : drive ≤ 0) :
    thetaVelocity drive (thetaUnstableEq drive) = 0 := by
  rw [thetaUnstableEq_def, thetaVelocity_two_arctan_eq, Real.sq_sqrt (neg_nonneg.mpr h)]; ring

/-- In the subthreshold regime `drive < 0`, `thetaVelocity drive` has exactly two fixed points in
`[-π, π)`, namely `thetaStableEq drive` and `thetaUnstableEq drive`. -/
theorem thetaVelocity_eq_zero_iff_of_neg {drive θ : ℝ} (h : drive < 0)
    (hθ : θ ∈ Ico (-Real.pi) Real.pi) :
    thetaVelocity drive θ = 0 ↔ θ = thetaStableEq drive ∨ θ = thetaUnstableEq drive := by
  refine ⟨fun hvel ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hθ.1 with rfl | hgt
    · rw [thetaVelocity_neg_pi] at hvel; norm_num at hvel
    · have hhalf := half_mem_Ioo_pi_div_two ⟨hgt, hθ.2⟩
      have hcne : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hhalf).ne'
      have htan_eq : Real.tan (θ / 2) ^ 2 = Real.sqrt (-drive) ^ 2 := by
        rw [Real.sq_sqrt (neg_nonneg.mpr h.le), Real.tan_eq_sin_div_cos]
        rw [thetaVelocity_def, cos_eq_double_half θ] at hvel
        field_simp; rw [Real.sin_sq (θ / 2)]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp htan_eq with hpos | hneg
      · right
        have harc := congrArg Real.arctan hpos
        rw [Real.arctan_tan hhalf.1 hhalf.2] at harc; rw [thetaUnstableEq_def]; linarith
      · left
        have harc := congrArg Real.arctan hneg
        rw [Real.arctan_tan hhalf.1 hhalf.2, Real.arctan_neg] at harc
        rw [thetaStableEq_def]; linarith
  · rintro (rfl | rfl)
    · exact thetaVelocity_thetaStableEq h.le
    · exact thetaVelocity_thetaUnstableEq h.le

/-- Exact negative linearization derivative `-2 √(-drive)` at `thetaStableEq drive`
(`drive < 0`). -/
theorem hasDerivAt_thetaVelocity_stableEq {drive : ℝ} (h : drive < 0) :
    HasDerivAt (thetaVelocity drive) (-2 * Real.sqrt (-drive)) (thetaStableEq drive) := by
  convert hasDerivAt_thetaVelocity drive (thetaStableEq drive) using 1
  have hneg : -2 * Real.arctan (Real.sqrt (-drive)) =
      -(2 * Real.arctan (Real.sqrt (-drive))) := by ring
  rw [thetaStableEq_def, hneg, Real.sin_neg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1d : 0 < 1 + Real.sqrt (-drive) ^ 2 := by positivity
  have := (Real.sqrt_pos.mpr h1d).ne'
  field_simp; rw [Real.sq_sqrt h1d.le, Real.sq_sqrt (neg_nonneg.mpr h.le)]; ring

/-- Strict negativity of the linearization eigenvalue at `thetaStableEq drive` for `drive < 0`. -/
theorem deriv_thetaVelocity_stableEq_neg {drive : ℝ} (h : drive < 0) :
    deriv (thetaVelocity drive) (thetaStableEq drive) < 0 := by
  rw [(hasDerivAt_thetaVelocity_stableEq h).deriv]; linarith [Real.sqrt_pos.mpr (neg_pos.mpr h)]

/-- Exact positive linearization derivative `2 √(-drive)` at `thetaUnstableEq drive`
(`drive < 0`). -/
theorem hasDerivAt_thetaVelocity_unstableEq {drive : ℝ} (h : drive < 0) :
    HasDerivAt (thetaVelocity drive) (2 * Real.sqrt (-drive)) (thetaUnstableEq drive) := by
  convert hasDerivAt_thetaVelocity drive (thetaUnstableEq drive) using 1
  rw [thetaUnstableEq_def, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1d : 0 < 1 + Real.sqrt (-drive) ^ 2 := by positivity
  have := (Real.sqrt_pos.mpr h1d).ne'
  field_simp; rw [Real.sq_sqrt h1d.le, Real.sq_sqrt (neg_nonneg.mpr h.le)]; ring

/-- Strict positivity of the linearization eigenvalue at `thetaUnstableEq drive` for `drive < 0`. -/
theorem deriv_thetaVelocity_unstableEq_pos {drive : ℝ} (h : drive < 0) :
    0 < deriv (thetaVelocity drive) (thetaUnstableEq drive) := by
  rw [(hasDerivAt_thetaVelocity_unstableEq h).deriv]; linarith [Real.sqrt_pos.mpr (neg_pos.mpr h)]

/-- At `drive = 0`, the phase velocity is nonnegative everywhere. -/
theorem thetaVelocity_zero_drive_nonneg (θ : ℝ) : 0 ≤ thetaVelocity 0 θ := by
  rw [thetaVelocity_def]; linarith [Real.cos_le_one θ]

/-- At `drive = 0`, the equilibria coalesce into the unique fixed point `θ = 0` in `[-π, π)`. -/
theorem thetaVelocity_zero_drive_eq_zero_iff {θ : ℝ} (hθ : θ ∈ Ico (-Real.pi) Real.pi) :
    thetaVelocity 0 θ = 0 ↔ θ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · rw [thetaVelocity_neg_pi] at h0; norm_num at h0
  · have hhalf : θ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      Ioo_subset_Icc_self (half_mem_Ioo_pi_div_two ⟨hgt, hθ.2⟩)
    rw [thetaVelocity_def, cos_eq_double_half θ] at h0
    have hsin_sq : Real.sin (θ / 2) ^ 2 = 0 := by linarith [Real.sin_sq (θ / 2)]
    have h0mem : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith [Real.strictMonoOn_sin.injOn hhalf h0mem (by simpa using sq_eq_zero_iff.mp hsin_sq)]

/-- Equilibrium condition `thetaVelocity 0 0 = 0` at the SNIC bifurcation point. -/
theorem thetaVelocity_zero_zero : thetaVelocity 0 0 = 0 := by simp

/-- Degeneracy condition `deriv (thetaVelocity 0) 0 = 0` at the SNIC bifurcation point. -/
theorem deriv_thetaVelocity_zero_zero : deriv (thetaVelocity 0) 0 = 0 := by
  rw [(hasDerivAt_thetaVelocity 0 0).deriv]; simp

/-- Non-degeneracy quadratic coefficient `deriv (deriv (thetaVelocity 0)) 0 = 1` at the SNIC
saddle-node equilibrium on the circle. -/
theorem deriv_deriv_thetaVelocity_zero_zero : deriv (deriv (thetaVelocity 0)) 0 = 1 := by
  have hderiv : deriv (thetaVelocity 0) = Real.sin := by
    ext θ; simpa using (hasDerivAt_thetaVelocity 0 θ).deriv
  rw [hderiv, Real.deriv_sin, Real.cos_zero]

/-- In the suprathreshold regime `0 < drive`, `thetaVelocity drive θ` is strictly positive. -/
theorem thetaVelocity_pos {drive : ℝ} (h : 0 < drive) (θ : ℝ) : 0 < thetaVelocity drive θ := by
  rw [thetaVelocity_def]
  have hc1 : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  rcases eq_or_lt_of_le (Real.cos_le_one θ) with hc2 | hc2
  · rw [hc2]; linarith
  · linarith [mul_nonneg hc1 h.le]

/-- In the suprathreshold regime `0 < drive`, `thetaVelocity drive` has no fixed points. -/
theorem thetaVelocity_ne_zero {drive : ℝ} (h : 0 < drive) (θ : ℝ) :
    thetaVelocity drive θ ≠ 0 := (thetaVelocity_pos h θ).ne'

/-- Suprathreshold oscillation frequency `√drive / π` of the theta neuron. -/
noncomputable def thetaOscillationFreq (drive : ℝ) : ℝ := Real.sqrt drive / Real.pi
theorem thetaOscillationFreq_def (drive : ℝ) :
    thetaOscillationFreq drive = Real.sqrt drive / Real.pi := by rfl

/-- Suprathreshold oscillation period `π / √drive` of the theta neuron. -/
noncomputable def thetaOscillationPeriod (drive : ℝ) : ℝ := Real.pi / Real.sqrt drive
theorem thetaOscillationPeriod_def (drive : ℝ) :
    thetaOscillationPeriod drive = Real.pi / Real.sqrt drive := by rfl

/-- Positivity of `thetaOscillationFreq drive` for `0 < drive`. -/
theorem thetaOscillationFreq_pos {drive : ℝ} (h : 0 < drive) : 0 < thetaOscillationFreq drive := by
  rw [thetaOscillationFreq_def]; have := Real.sqrt_pos.mpr h; positivity

/-- Positivity of `thetaOscillationPeriod drive` for `0 < drive`. -/
theorem thetaOscillationPeriod_pos {drive : ℝ} (h : 0 < drive) :
    0 < thetaOscillationPeriod drive := by
  rw [thetaOscillationPeriod_def]; have := Real.sqrt_pos.mpr h; positivity

/-- Reciprocal relation `thetaOscillationFreq drive = 1 / thetaOscillationPeriod drive`. -/
theorem thetaOscillationFreq_eq_inv_period (drive : ℝ) :
    thetaOscillationFreq drive = 1 / thetaOscillationPeriod drive := by
  rw [thetaOscillationFreq_def, thetaOscillationPeriod_def, one_div_div]

/-- Global smooth phase solution on `ℝ` of `dθ/dt = thetaVelocity drive θ` with `θ(0) = 0`
for `0 < drive`. -/
noncomputable def thetaOscillationSolution (drive t : ℝ) : ℝ :=
  2 * Real.sqrt drive * t +
    2 * Real.arctan
      (((Real.sqrt drive - 1) * Real.sin (Real.sqrt drive * t) * Real.cos (Real.sqrt drive * t)) /
        (Real.cos (Real.sqrt drive * t) ^ 2 +
          Real.sqrt drive * Real.sin (Real.sqrt drive * t) ^ 2))
theorem thetaOscillationSolution_def (drive t : ℝ) :
    thetaOscillationSolution drive t =
      2 * Real.sqrt drive * t +
        2 * Real.arctan
          (((Real.sqrt drive - 1) * Real.sin (Real.sqrt drive * t) *
              Real.cos (Real.sqrt drive * t)) /
            (Real.cos (Real.sqrt drive * t) ^ 2 +
              Real.sqrt drive * Real.sin (Real.sqrt drive * t) ^ 2)) := by rfl

@[simp]
theorem thetaOscillationSolution_zero (drive : ℝ) : thetaOscillationSolution drive 0 = 0 := by
  simp [thetaOscillationSolution_def]

private lemma oscDenom_pos {s : ℝ} (hs : 0 < s) (ψ : ℝ) :
    0 < Real.cos ψ ^ 2 + s * Real.sin ψ ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq ψ
  rcases lt_or_ge s 1 with hs1 | hs1 <;>
    nlinarith [sq_nonneg (Real.cos ψ), sq_nonneg (Real.sin ψ),
      mul_nonneg hs.le (sq_nonneg (Real.sin ψ))]

/-- For `0 < drive`, `thetaOscillationSolution drive` solves `dθ/dt = thetaVelocity drive (θ(t))`
at every `t : ℝ`. -/
theorem hasDerivAt_thetaOscillationSolution {drive : ℝ} (h : 0 < drive) (t : ℝ) :
    HasDerivAt (thetaOscillationSolution drive)
      (thetaVelocity drive (thetaOscillationSolution drive t)) t := by
  set s := Real.sqrt drive
  have hs : 0 < s := Real.sqrt_pos.mpr h
  have hsq : s ^ 2 = drive := Real.sq_sqrt h.le
  set ψ := s * t
  have hψ_d : HasDerivAt (fun τ : ℝ ↦ s * τ) s t := by simpa using (hasDerivAt_id t).const_mul s
  have hsin_d : HasDerivAt (fun τ : ℝ ↦ Real.sin (s * τ)) (Real.cos ψ * s) t :=
    (Real.hasDerivAt_sin ψ).comp t hψ_d
  have hcos_d : HasDerivAt (fun τ : ℝ ↦ Real.cos (s * τ)) (-Real.sin ψ * s) t :=
    (Real.hasDerivAt_cos ψ).comp t hψ_d
  set num : ℝ → ℝ := fun τ ↦ (s - 1) * Real.sin (s * τ) * Real.cos (s * τ)
  set den : ℝ → ℝ := fun τ ↦ Real.cos (s * τ) ^ 2 + s * Real.sin (s * τ) ^ 2
  have hnum_d : HasDerivAt num
      (((s - 1) * (Real.cos ψ * s)) * Real.cos ψ +
        ((s - 1) * Real.sin ψ) * (-Real.sin ψ * s)) t :=
    (hsin_d.const_mul (s - 1)).mul hcos_d
  have hden_d : HasDerivAt den
      (2 * Real.cos ψ ^ (2 - 1) * (-Real.sin ψ * s) +
        s * (2 * Real.sin ψ ^ (2 - 1) * (Real.cos ψ * s))) t :=
    (hcos_d.pow 2).add ((hsin_d.pow 2).const_mul s)
  have hden_pos : 0 < den t := oscDenom_pos hs ψ
  have harc_d := (hnum_d.fun_div hden_d hden_pos.ne').arctan
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * s * τ) (2 * s) t := by
    simpa [mul_assoc] using (hasDerivAt_id t).const_mul (2 * s)
  convert hlin.add (harc_d.const_mul 2) using 1
  · ext τ; exact thetaOscillationSolution_def drive τ
  · have hsc : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
    have hsum_sq : den t ^ 2 + num t ^ 2 = Real.cos ψ ^ 2 + drive * Real.sin ψ ^ 2 := by
      dsimp [num, den]
      calc (Real.cos ψ ^ 2 + s * Real.sin ψ ^ 2) ^ 2 + ((s - 1) * Real.sin ψ * Real.cos ψ) ^ 2
          = (Real.cos ψ ^ 2 + s ^ 2 * Real.sin ψ ^ 2) * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
        _ = Real.cos ψ ^ 2 + drive * Real.sin ψ ^ 2 := by rw [hsc, hsq, mul_one]
    have hdne : den t ≠ 0 := hden_pos.ne'
    have hsp_ne : Real.cos ψ ^ 2 + drive * Real.sin ψ ^ 2 ≠ 0 := (oscDenom_pos h ψ).ne'
    have hsp_ne' : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 * drive ≠ 0 := by
      linarith [oscDenom_pos h ψ]
    have h1u_eq : 1 + (num t / den t) ^ 2 =
        (Real.cos ψ ^ 2 + drive * Real.sin ψ ^ 2) / den t ^ 2 := by
      field_simp; exact hsum_sq
    have hcos_sol : Real.cos (thetaOscillationSolution drive t) =
        (Real.cos ψ ^ 2 - drive * Real.sin ψ ^ 2) / (Real.cos ψ ^ 2 + drive * Real.sin ψ ^ 2) := by
      have h2 : thetaOscillationSolution drive t = 2 * (ψ + Real.arctan (num t / den t)) := by
        rw [thetaOscillationSolution_def]; dsimp [num, den, s, ψ]; ring
      rw [h2, Real.cos_two_mul, Real.cos_add]
      set u := num t / den t
      have htan_u : Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) := by
        rw [← Real.tan_mul_cos (Real.cos_arctan_pos u).ne', Real.tan_arctan]
      have hcsq : (Real.cos ψ * Real.cos (Real.arctan u) -
          Real.sin ψ * Real.sin (Real.arctan u)) ^ 2 =
          (Real.cos ψ - Real.sin ψ * u) ^ 2 * Real.cos (Real.arctan u) ^ 2 := by
        rw [htan_u]; ring
      have hnum_id : Real.cos ψ * den t - Real.sin ψ * num t = Real.cos ψ := by
        dsimp [num, den, ψ]; linear_combination Real.cos ψ * hsc
      rw [hcsq, Real.cos_sq_arctan]; dsimp [u]; rw [h1u_eq]; field_simp; rw [hnum_id]; ring
    rw [thetaVelocity_def, hcos_sol, h1u_eq]
    field_simp; dsimp [num, den, ψ]; rw [← hsq]
    grind [Real.sin_sq_add_cos_sq (s * t)]

/-- Strict monotonicity of `thetaOscillationSolution drive` on `ℝ` for `0 < drive`. -/
theorem strictMono_thetaOscillationSolution {drive : ℝ} (h : 0 < drive) :
    StrictMono (thetaOscillationSolution drive) :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_thetaOscillationSolution h t).deriv]; exact thetaVelocity_pos h _

/-- Advancing time by `thetaOscillationPeriod drive` advances `thetaOscillationSolution drive`
by `2π`. -/
theorem thetaOscillationSolution_add_period {drive : ℝ} (h : 0 < drive) (t : ℝ) :
    thetaOscillationSolution drive (t + thetaOscillationPeriod drive) =
      thetaOscillationSolution drive t + 2 * Real.pi := by
  rw [thetaOscillationSolution_def, thetaOscillationSolution_def, thetaOscillationPeriod_def]
  have hs : Real.sqrt drive ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  rw [(by field_simp : Real.sqrt drive * (t + Real.pi / Real.sqrt drive) =
      Real.sqrt drive * t + Real.pi), Real.sin_add_pi, Real.cos_add_pi,
    (by field_simp : 2 * Real.sqrt drive * (t + Real.pi / Real.sqrt drive) =
      2 * Real.sqrt drive * t + 2 * Real.pi)]
  have hfrac : ((Real.sqrt drive - 1) * -Real.sin (Real.sqrt drive * t) *
        -Real.cos (Real.sqrt drive * t)) /
      ((-Real.cos (Real.sqrt drive * t)) ^ 2 +
        Real.sqrt drive * (-Real.sin (Real.sqrt drive * t)) ^ 2) =
      ((Real.sqrt drive - 1) * Real.sin (Real.sqrt drive * t) *
        Real.cos (Real.sqrt drive * t)) /
      (Real.cos (Real.sqrt drive * t) ^ 2 +
        Real.sqrt drive * Real.sin (Real.sqrt drive * t) ^ 2) := by ring
  rw [hfrac]; ring

/-- On the unit circle `t ↦ exp (i θ(t))`, `thetaOscillationSolution drive` is periodic with
period `thetaOscillationPeriod drive = π / √drive`. -/
theorem periodic_exp_thetaOscillationSolution {drive : ℝ} (h : 0 < drive) :
    Function.Periodic
      (fun t : ℝ ↦ Complex.exp (Complex.I * ↑(thetaOscillationSolution drive t)))
      (thetaOscillationPeriod drive) := by
  intro t; dsimp only
  rw [thetaOscillationSolution_add_period h t, Complex.ofReal_add, mul_add, Complex.exp_add,
    (by push_cast; ring : Complex.I * ↑(2 * Real.pi) = 2 * ↑Real.pi * Complex.I),
    Complex.exp_two_pi_mul_I, mul_one]

/-- Minimality of the oscillation period `π / √drive`: for `0 < s < thetaOscillationPeriod drive`,
`exp (i θ(s)) ≠ 1`. -/
theorem exp_thetaOscillationSolution_ne_one_of_mem_Ioo {drive s : ℝ} (h : 0 < drive)
    (hs : s ∈ Ioo 0 (thetaOscillationPeriod drive)) :
    Complex.exp (Complex.I * ↑(thetaOscillationSolution drive s)) ≠ 1 := by
  have hmono := strictMono_thetaOscillationSolution h
  have h0 : 0 < thetaOscillationSolution drive s := by
    simpa [thetaOscillationSolution_zero] using hmono hs.1
  have h2pi : thetaOscillationSolution drive s < 2 * Real.pi := by
    have hlt := hmono hs.2
    have hper := thetaOscillationSolution_add_period h 0
    simp only [zero_add, thetaOscillationSolution_zero] at hper; linarith
  intro hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hn' : (↑(thetaOscillationSolution drive s) : ℂ) * Complex.I =
      ↑((n : ℝ) * (2 * Real.pi)) * Complex.I := by push_cast; linear_combination hn
  have hreal : thetaOscillationSolution drive s = (n : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hn')
  have h2pos : 0 < 2 * Real.pi := by positivity
  rcases le_or_gt n 0 with hn0 | hn0
  · linarith [mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hn0) h2pos.le]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    nlinarith

/-- Half-angle nonvanishing equivalence `cos (θ / 2) ≠ 0 ↔ 1 + cos θ ≠ 0`. -/
theorem cos_half_ne_zero_iff {θ : ℝ} : Real.cos (θ / 2) ≠ 0 ↔ 1 + Real.cos θ ≠ 0 := by
  rw [(by rw [cos_eq_double_half]; ring : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2)]; simp

/-- Half-angle tangent identity `tan (θ / 2) = sin θ / (1 + cos θ)` away from `θ ≡ π (mod 2π)`. -/
theorem tan_half_eq_sin_div_one_add_cos {θ : ℝ} (h : Real.cos (θ / 2) ≠ 0) :
    Real.tan (θ / 2) = Real.sin θ / (1 + Real.cos θ) := by
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff h (cos_half_ne_zero_iff.mp h),
    sin_eq_double_half θ, cos_eq_double_half θ]; ring

/-- **Theta-to-QIF Chain Rule Equivalence**: if `θ` solves the theta-neuron equation and
`cos (θ(t) / 2) ≠ 0`, then `V(s) = tan (θ(s) / 2)` solves the QIF equation. -/
theorem hasDerivAt_tan_half_of_theta {θ I_cur : ℝ → ℝ} {η t : ℝ}
    (hθ : HasDerivAt θ (thetaVelocity (η + I_cur t) (θ t)) t)
    (hcos : Real.cos (θ t / 2) ≠ 0) :
    HasDerivAt (fun s ↦ Real.tan (θ s / 2))
      (qifVelocity (η + I_cur t) (Real.tan (θ t / 2))) t := by
  convert (Real.hasDerivAt_tan hcos).comp t (hθ.div_const 2) using 1
  · rfl
  · rw [qifVelocity_def, thetaVelocity_def, Real.tan_eq_sin_div_cos, cos_eq_double_half (θ t)]
    field_simp; rw [Real.sin_sq (θ t / 2)]; ring

/-- **QIF-to-Theta Chain Rule Equivalence**: if `V` solves the QIF equation, then
`θ(s) = 2 arctan (V(s))` satisfies `tan (θ(t) / 2) = V(t)`, `cos (θ(t) / 2) ≠ 0`, and solves the
theta-neuron equation. -/
theorem hasDerivAt_two_arctan_of_qif {V I_cur : ℝ → ℝ} {η t : ℝ}
    (hV : HasDerivAt V (qifVelocity (η + I_cur t) (V t)) t) :
    Real.tan ((2 * Real.arctan (V t)) / 2) = V t ∧
      Real.cos ((2 * Real.arctan (V t)) / 2) ≠ 0 ∧
      HasDerivAt (fun s ↦ 2 * Real.arctan (V s))
        (thetaVelocity (η + I_cur t) (2 * Real.arctan (V t))) t := by
  have hhalf : 2 * Real.arctan (V t) / 2 = Real.arctan (V t) := by ring
  refine ⟨by rw [hhalf, Real.tan_arctan],
    by rw [hhalf]; exact (Real.cos_arctan_pos (V t)).ne', ?_⟩
  convert hV.arctan.const_mul 2 using 1
  rw [thetaVelocity_two_arctan_eq, qifVelocity_def]; ring

/-! ### Discrete Finite-Network Coupling Identities (`revised.tex` lines 134–152, 520–563) -/

/-- Discrete synaptic input current `(K / kBar) * ∑ j, A i j * u j` to neuron `i`. -/
noncomputable def discreteSynapticCurrent {N : ℕ} (K kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  (K / kBar) * ∑ j : Fin N, A i j * u j
theorem discreteSynapticCurrent_def {N : ℕ} (K kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (i : Fin N) :
    discreteSynapticCurrent K kBar A u i = (K / kBar) * ∑ j : Fin N, A i j * u j := by rfl

/-- Between spike times, `u(t) = u₀ * exp (-(t - t₀) / τ)` solves `τ * du/dt = -u(t)`. -/
theorem hasDerivAt_synapticInterspikeDecay (u₀ t₀ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u₀ * Real.exp (-(s - t₀) / τ))
      (-(u₀ * Real.exp (-(t - t₀) / τ)) / τ) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s - t₀) / τ) (-1 / τ) t := by
    convert (((hasDerivAt_id t).sub_const t₀).neg).div_const τ using 1
    ext s; simp only [Pi.neg_apply, id_eq]
  convert hlin.exp.const_mul u₀ using 1; field_simp

/-- Discrete gap-junction QIF velocity `η_j + V_j^2 + (g / kBar) * ∑ l, A_{jl} (V_l - V_j)`. -/
noncomputable def discreteGapJunctionQifVelocity {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η V : Fin N → ℝ) (j : Fin N) : ℝ :=
  η j + V j ^ 2 + (g / kBar) * ∑ l : Fin N, A j l * (V l - V j)
theorem discreteGapJunctionQifVelocity_def {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η V : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionQifVelocity g kBar A η V j =
      η j + V j ^ 2 + (g / kBar) * ∑ l : Fin N, A j l * (V l - V j) := by rfl

/-- Discrete gap-junction theta velocity with degree `k_j = ∑ l, A_{jl}`. -/
noncomputable def discreteGapJunctionThetaVelocity {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  1 - Real.cos (θ j) - (g * (∑ l : Fin N, A j l) / kBar) * Real.sin (θ j) +
    (1 + Real.cos (θ j)) * (η j + (g / kBar) * ∑ l : Fin N, A j l * Real.tan (θ l / 2))
theorem discreteGapJunctionThetaVelocity_def {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionThetaVelocity g kBar A η θ j =
      1 - Real.cos (θ j) - (g * (∑ l : Fin N, A j l) / kBar) * Real.sin (θ j) +
        (1 + Real.cos (θ j)) * (η j + (g / kBar) * ∑ l : Fin N, A j l * Real.tan (θ l / 2)) := by
  rfl

/-- Regularized gap-junction pulse `q(θ) = sin θ / (1 + cos θ + ε)`. -/
noncomputable def regularizedGapPulse (ε θ : ℝ) : ℝ := Real.sin θ / (1 + Real.cos θ + ε)
theorem regularizedGapPulse_def (ε θ : ℝ) :
    regularizedGapPulse ε θ = Real.sin θ / (1 + Real.cos θ + ε) := by rfl

/-- For `0 < ε`, `regularizedGapPulse ε` is globally continuous on `ℝ`, regularizing the
singularity at `θ ≡ π (mod 2π)`. -/
theorem continuous_regularizedGapPulse {ε : ℝ} (hε : 0 < ε) :
    Continuous (regularizedGapPulse ε) := by
  rw [funext (regularizedGapPulse_def ε)]
  exact Real.continuous_sin.div (by fun_prop) fun θ ↦ (by linarith [Real.neg_one_le_cos θ])

/-- Away from `θ ≡ π (mod 2π)`, `regularizedGapPulse ε θ` converges to `tan (θ / 2)` as `ε → 0`. -/
theorem tendsto_regularizedGapPulse_zero {θ : ℝ} (h : Real.cos (θ / 2) ≠ 0) :
    Tendsto (fun ε : ℝ ↦ regularizedGapPulse ε θ) (𝓝 0) (𝓝 (Real.tan (θ / 2))) := by
  rw [tan_half_eq_sin_div_one_add_cos h]
  have h1c : 1 + Real.cos θ + 0 ≠ 0 := by simpa using cos_half_ne_zero_iff.mp h
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sin θ / (1 + Real.cos θ + ε)) 0 := by
    fun_prop (disch := exact h1c)
  simpa [regularizedGapPulse_def] using hcont.tendsto

/-- Exact transformation of the discrete gap-junction theta ODE into the QIF gap-junction ODE
under `V_l = tan (θ_l / 2)`. -/
theorem discreteGapJunctionQif_to_theta {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) (θ : Fin N → ℝ → ℝ)
    {j : Fin N} {t : ℝ} (hcos : Real.cos (θ j t / 2) ≠ 0)
    (hθ : HasDerivAt (θ j)
      (discreteGapJunctionThetaVelocity g kBar A η (fun l ↦ θ l t) j) t) :
    HasDerivAt (fun s ↦ Real.tan (θ j s / 2))
      (discreteGapJunctionQifVelocity g kBar A η (fun l ↦ Real.tan (θ l t / 2)) j) t := by
  convert (Real.hasDerivAt_tan hcos).comp t (hθ.div_const 2) using 1
  · rfl
  · rw [discreteGapJunctionQifVelocity_def, discreteGapJunctionThetaVelocity_def]
    have hsum : ∑ l : Fin N, A j l * (Real.tan (θ l t / 2) - Real.tan (θ j t / 2)) =
        (∑ l : Fin N, A j l * Real.tan (θ l t / 2)) -
          (∑ l : Fin N, A j l) * Real.tan (θ j t / 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum, Real.tan_eq_sin_div_cos, sin_eq_double_half (θ j t), cos_eq_double_half (θ j t)]
    field_simp; rw [Real.sin_sq (θ j t / 2)]; ring

/-! ### Section 3: Ott/Antonsen Manifold, Fourier Moments, and Continuity PDE -/

/-- Wrapped-Cauchy / Poisson-kernel phase density on `[0, 2π)` parameterized by `α : ℂ` (`‖α‖ < 1`)
on the Ott/Antonsen invariant manifold. -/
noncomputable def ottAntonsenPhaseDensity (α : ℂ) (θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 - ‖α‖ ^ 2) / ‖1 - α * Complex.exp (-Complex.I * ↑θ)‖ ^ 2)
theorem ottAntonsenPhaseDensity_def (α : ℂ) (θ : ℝ) :
    ottAntonsenPhaseDensity α θ =
      (1 / (2 * Real.pi)) * ((1 - ‖α‖ ^ 2) / ‖1 - α * Complex.exp (-Complex.I * ↑θ)‖ ^ 2) := by rfl

/-- Joint `(θ, η)` probability density `g(η) P(α(η), θ)` with Lorentzian heterogeneity. -/
noncomputable def ottAntonsenJointDensity (η₀ Δ : ℝ) (α : ℝ → ℂ) (θ η : ℝ) : ℝ :=
  lorentzianPdf η₀ Δ η * ottAntonsenPhaseDensity (α η) θ
theorem ottAntonsenJointDensity_def (η₀ Δ : ℝ) (α : ℝ → ℂ) (θ η : ℝ) :
    ottAntonsenJointDensity η₀ Δ α θ η =
      lorentzianPdf η₀ Δ η * ottAntonsenPhaseDensity (α η) θ := by rfl

private lemma norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * ↑θ)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_one_sub_mul_exp_neg (α : ℂ) (θ : ℝ) :
    ‖1 - α * Complex.exp (-Complex.I * ↑θ)‖ = ‖Complex.exp (Complex.I * ↑θ) - α‖ := by
  have hmul : Complex.exp (Complex.I * ↑θ) * (1 - α * Complex.exp (-Complex.I * ↑θ)) =
      Complex.exp (Complex.I * ↑θ) - α := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Complex.exp (Complex.I * ↑θ)) α, mul_assoc,
      ← Complex.exp_add, (by ring : Complex.I * ↑θ + -Complex.I * ↑θ = 0), Complex.exp_zero,
      mul_one]
  calc ‖1 - α * Complex.exp (-Complex.I * ↑θ)‖
      = ‖Complex.exp (Complex.I * ↑θ)‖ * ‖1 - α * Complex.exp (-Complex.I * ↑θ)‖ := by
        rw [norm_exp_I_mul_ofReal, one_mul]
    _ = ‖Complex.exp (Complex.I * ↑θ) * (1 - α * Complex.exp (-Complex.I * ↑θ))‖ :=
        (norm_mul _ _).symm
    _ = ‖Complex.exp (Complex.I * ↑θ) - α‖ := by rw [hmul]

private lemma norm_one_sub_mul_exp_neg_eq_star (α : ℂ) (θ : ℝ) :
    ‖1 - α * Complex.exp (-Complex.I * ↑θ)‖ = ‖1 - star α * Complex.exp (Complex.I * ↑θ)‖ := by
  have hexp : star (Complex.exp (-Complex.I * ↑θ)) = Complex.exp (Complex.I * ↑θ) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
  have hconj : star (1 - α * Complex.exp (-Complex.I * ↑θ)) =
      1 - star α * Complex.exp (Complex.I * ↑θ) := by
    rw [star_sub, star_one, star_mul, hexp, mul_comm]
  rw [← norm_star (1 - α * Complex.exp (-Complex.I * ↑θ)), hconj]

private lemma one_sub_star_mul_exp_ne_zero {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    1 - star α * Complex.exp (Complex.I * ↑θ) ≠ 0 := by
  intro h0
  have hn := congrArg (‖·‖) (sub_eq_zero.mp h0)
  rw [norm_one, norm_mul, norm_star, norm_exp_I_mul_ofReal, mul_one] at hn; linarith

private lemma ottAntonsenPhaseDensity_eq_poissonKernel (α : ℂ) (θ : ℝ) :
    ottAntonsenPhaseDensity α θ = (1 / (2 * Real.pi)) * poissonKernel 0 α (circleMap 0 1 θ) := by
  rw [ottAntonsenPhaseDensity_def, poissonKernel_def, norm_one_sub_mul_exp_neg]
  have hcm : circleMap 0 1 θ = Complex.exp (Complex.I * ↑θ) := by simp [circleMap, mul_comm]
  simp [hcm]

/-- Strict positivity of `ottAntonsenPhaseDensity α θ` when `‖α‖ < 1`. -/
theorem ottAntonsenPhaseDensity_pos {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    0 < ottAntonsenPhaseDensity α θ := by
  rw [ottAntonsenPhaseDensity_def, norm_one_sub_mul_exp_neg_eq_star]
  have := sq_pos_of_pos (norm_pos_iff.mpr (one_sub_star_mul_exp_ne_zero hα θ))
  have : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  positivity

/-- Nonnegativity of `ottAntonsenPhaseDensity α θ` when `‖α‖ ≤ 1`. -/
theorem ottAntonsenPhaseDensity_nonneg {α : ℂ} (hα : ‖α‖ ≤ 1) (θ : ℝ) :
    0 ≤ ottAntonsenPhaseDensity α θ := by
  rw [ottAntonsenPhaseDensity_def]
  have : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  positivity

/-- `2π`-periodicity of `ottAntonsenPhaseDensity α`. -/
theorem periodic_ottAntonsenPhaseDensity (α : ℂ) :
    Function.Periodic (ottAntonsenPhaseDensity α) (2 * Real.pi) := fun θ ↦ by
  rw [ottAntonsenPhaseDensity_eq_poissonKernel, ottAntonsenPhaseDensity_eq_poissonKernel,
    periodic_circleMap 0 1 θ]

/-- Holomorphic Herglotz representation of the Ott/Antonsen phase density. -/
theorem ottAntonsenPhaseDensity_eq_re (α : ℂ) (θ : ℝ) :
    ottAntonsenPhaseDensity α θ =
      (1 / (2 * Real.pi)) *
        ((1 + star α * Complex.exp (Complex.I * ↑θ)) /
          (1 - star α * Complex.exp (Complex.I * ↑θ))).re := by
  rw [ottAntonsenPhaseDensity_def, norm_one_sub_mul_exp_neg_eq_star]; congr 1
  have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel
    (c := 0) (w := star α * Complex.exp (Complex.I * ↑θ))) 1
  simpa [poissonKernel_def, herglotzRieszKernel_def, norm_mul, norm_exp_I_mul_ofReal] using hp

/-- Geometric Fourier series expansion of `ottAntonsenPhaseDensity α θ` for `‖α‖ < 1`. -/
theorem hasSum_ottAntonsenPhaseDensity {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    HasSum
      (fun n : ℕ ↦ (1 / Real.pi) * ((star α * Complex.exp (Complex.I * ↑θ)) ^ (n + 1)).re)
      (ottAntonsenPhaseDensity α θ - 1 / (2 * Real.pi)) := by
  have hw : ‖star α * Complex.exp (Complex.I * ↑θ) - 0‖ < ‖(1 : ℂ) - 0‖ := by simp [hα]
  convert (TauCeti.hasSum_poissonKernel hw).mul_left (1 / (2 * Real.pi)) using 1
  · ext n; simp only [sub_zero, div_one]; ring
  · rw [ottAntonsenPhaseDensity_def, norm_one_sub_mul_exp_neg_eq_star, poissonKernel_def]
    simp only [sub_zero, norm_one, one_pow, norm_mul, norm_star, norm_exp_I_mul_ofReal, mul_one]
    ring

/-- **Exact Fourier Moments of the Ott/Antonsen Phase Density**: for `‖α‖ < 1` and `n : ℕ`,
`∫ θ in 0..(2π), P(α, θ) e^{i n θ} = α^n`. -/
theorem integral_ottAntonsenPhaseDensity_mul_exp {α : ℂ} (hα : ‖α‖ < 1) (n : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ottAntonsenPhaseDensity α θ : ℂ) * Complex.exp (Complex.I * ↑n * ↑θ)) = α ^ n := by
  have hf : DiffContOnCl ℂ (fun z : ℂ ↦ z ^ n) (ball 0 1) :=
    (differentiable_id.pow n).diffContOnCl
  have hp := hf.circleAverage_poissonKernel_smul (by simpa using hα : α ∈ ball (0 : ℂ) 1)
  rw [Real.circleAverage_def] at hp
  have hsmul : (2 * Real.pi)⁻¹ •
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 α (circleMap 0 1 θ) • circleMap 0 1 θ ^ n) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ottAntonsenPhaseDensity α θ : ℂ) * Complex.exp (Complex.I * ↑n * ↑θ) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [ottAntonsenPhaseDensity_eq_poissonKernel]
    have hpow : circleMap 0 1 θ ^ n = Complex.exp (Complex.I * ↑n * ↑θ) := by
      simp [circleMap, ← Complex.exp_nat_mul]; ring_nf
    rw [hpow, real_smul, real_smul]; push_cast; ring
  exact hsmul.symm.trans hp

/-- Normalization `∫ θ in 0..(2π), ottAntonsenPhaseDensity α θ = 1` for `‖α‖ < 1`. -/
theorem integral_ottAntonsenPhaseDensity {α : ℂ} (hα : ‖α‖ < 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ottAntonsenPhaseDensity α θ) = 1 := by
  have h0 := integral_ottAntonsenPhaseDensity_mul_exp hα 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, pow_zero] at h0
  rw [intervalIntegral.integral_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- First circular moment `∫ θ in 0..(2π), P(α, θ) e^{i θ} = α` for `‖α‖ < 1`. -/
theorem integral_ottAntonsenPhaseDensity_first_moment {α : ℂ} (hα : ‖α‖ < 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ottAntonsenPhaseDensity α θ : ℂ) * Complex.exp (Complex.I * ↑θ)) = α := by
  simpa using integral_ottAntonsenPhaseDensity_mul_exp hα 1

/-- Conjugate Fourier moments `∫ θ in 0..(2π), P(α, θ) e^{-i n θ} = ᾱ^n` for `‖α‖ < 1`. -/
theorem integral_ottAntonsenPhaseDensity_mul_exp_neg {α : ℂ} (hα : ‖α‖ < 1) (n : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ottAntonsenPhaseDensity α θ : ℂ) * Complex.exp (-Complex.I * ↑n * ↑θ)) = star α ^ n := by
  have hm := congrArg (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (integral_ottAntonsenPhaseDensity_mul_exp hα n)
  rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm] at hm
  · convert hm using 1
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp
    · simp
  · refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    have hcont_P : Continuous (ottAntonsenPhaseDensity α) := by
      rw [funext (ottAntonsenPhaseDensity_def α)]
      refine continuous_const.mul (continuous_const.div (by fun_prop) fun θ ↦ ?_)
      rw [norm_one_sub_mul_exp_neg_eq_star]
      exact (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_star_mul_exp_ne_zero hα θ))).ne'
    exact (Complex.continuous_ofReal.comp hcont_P).mul (by fun_prop)

/-- Iterated normalization `∫ η : ℝ, ∫ θ in 0..(2π), ottAntonsenJointDensity η₀ Δ α θ η = 1`
whenever `0 < Δ` and `‖α η‖ < 1` for all `η : ℝ`. -/
theorem integral_ottAntonsenJointDensity (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {α : ℝ → ℂ}
    (hα : ∀ η : ℝ, ‖α η‖ < 1) :
    (∫ η : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), ottAntonsenJointDensity η₀ Δ α θ η) = 1 := by
  have hinner : ∀ η : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ottAntonsenJointDensity η₀ Δ α θ η) =
        lorentzianPdf η₀ Δ η := fun η ↦ by
    simp_rw [ottAntonsenJointDensity_def, intervalIntegral.integral_const_mul,
      integral_ottAntonsenPhaseDensity (hα η), mul_one]
  simp_rw [hinner]; exact integral_lorentzianPdf η₀ hΔ

/-- Any upper-half-plane order-parameter profile uniformly bounded by `r < 1` satisfies
`‖α (η₀ + i Δ)‖ < 1` at the Lorentzian pole (`0 < Δ`). -/
theorem norm_uhp_orderParam_lt_one (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {α : ℂ → ℂ}
    (hbdd : ∃ r < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r) :
    ‖α (↑η₀ + ↑Δ * Complex.I)‖ < 1 := by
  obtain ⟨r, hr1, hr⟩ := hbdd; exact (hr _ (by simp [hΔ.le])).trans_lt hr1

/-- **Order Parameter Lorentzian Residue Evaluation**: when `α : ℂ → ℂ` is continuous on
`{0 ≤ z.im}`, holomorphic on `{0 < z.im}`, and uniformly bounded in norm by `r < 1`, the expected
order parameter `∫ η, ∫ θ in 0..(2π), f(θ, η) e^{i θ} dθ dη` equals `α (η₀ + i Δ)`. -/
theorem integral_ottAntonsenJointDensity_orderParam (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {α : ℂ → ℂ}
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ r < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r) :
    (∫ η : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) θ η : ℂ) *
        Complex.exp (Complex.I * ↑θ)) = α (↑η₀ + ↑Δ * Complex.I) := by
  obtain ⟨r, hr1, hr⟩ := hbdd
  have hinner : ∀ η : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) θ η : ℂ) *
          Complex.exp (Complex.I * ↑θ)) = α ↑η * (lorentzianPdf η₀ Δ η : ℂ) := by
    intro η
    have hlt : ‖α ↑η‖ < 1 := (hr ↑η (by simp)).trans_lt hr1
    have hcongr : (fun θ : ℝ ↦
        (ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) θ η : ℂ) *
          Complex.exp (Complex.I * ↑θ)) =
        fun θ : ℝ ↦ (lorentzianPdf η₀ Δ η : ℂ) *
          ((ottAntonsenPhaseDensity (α ↑η) θ : ℂ) * Complex.exp (Complex.I * ↑θ)) := by
      ext θ; rw [ottAntonsenJointDensity_def]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_ottAntonsenPhaseDensity_first_moment hlt, mul_comm]
  simp_rw [hinner]; exact integral_uhp_mul_lorentzianPdf η₀ hΔ hcont hdiff ⟨r, hr⟩

/-! ### Exact Pointwise Continuity PDE on the Ott/Antonsen Manifold -/

/-- General first-harmonic real phase velocity `ω + Re (A e^{i θ})`. -/
noncomputable def firstHarmonicVelocity (ω : ℝ) (A : ℂ) (θ : ℝ) : ℝ :=
  ω + (A * Complex.exp (Complex.I * ↑θ)).re
theorem firstHarmonicVelocity_def (ω : ℝ) (A : ℂ) (θ : ℝ) :
    firstHarmonicVelocity ω A θ = ω + (A * Complex.exp (Complex.I * ↑θ)).re := by rfl

/-- Gap-junction continuum phase velocity `1 - cos θ - γ sin θ + (1 + cos θ) drive`. -/
noncomputable def gapJunctionPhaseVelocity (γ drive θ : ℝ) : ℝ :=
  1 - Real.cos θ - γ * Real.sin θ + (1 + Real.cos θ) * drive
theorem gapJunctionPhaseVelocity_def (γ drive θ : ℝ) :
    gapJunctionPhaseVelocity γ drive θ =
      1 - Real.cos θ - γ * Real.sin θ + (1 + Real.cos θ) * drive := by rfl

private lemma hasDerivAt_herglotz_re {u : ℝ → ℂ} {u' : ℂ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hden : 1 - u x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (1 / (2 * Real.pi)) * ((1 + u y) / (1 - u y)).re)
      ((1 / (2 * Real.pi)) * (2 * u' / (1 - u x) ^ 2).re) x := by
  have hH : HasDerivAt (fun y : ℝ ↦ (1 + u y) / (1 - u y)) (2 * u' / (1 - u x) ^ 2) x := by
    convert ((hasDerivAt_const x (1 : ℂ)).add hu).fun_div
      ((hasDerivAt_const x (1 : ℂ)).sub hu) hden using 1
    dsimp; field_simp [hden]; ring
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hH).const_mul (1 / (2 * Real.pi))

private lemma ofReal_re_eq_avg_conj (w : ℂ) : (w.re : ℂ) = (w + star w) / 2 := by
  apply Complex.ext <;> simp [RCLike.star_def]

/-- **Pointwise Ott/Antonsen Continuity PDE Theorem**: if `α : ℝ → ℂ` satisfies `‖α(t)‖ < 1` and
`dα/dt = i (ω(t) α + (A(t)/2) α^2 + Ā(t)/2)` at time `t`, then at every phase `θ : ℝ` the
Poisson-kernel density `P(s, φ) = ottAntonsenPhaseDensity (α s) φ` and velocity
`v(φ) = firstHarmonicVelocity (ω t) (A t) φ` satisfy `∂P/∂t + ∂(v P)/∂θ = 0`. -/
theorem ottAntonsen_continuity_pde {α A : ℝ → ℂ} {ω : ℝ → ℝ} {t : ℝ}
    (hα_norm : ‖α t‖ < 1)
    (hα_deriv : HasDerivAt α
      (Complex.I * (↑(ω t) * α t + (A t / 2) * α t ^ 2 + star (A t) / 2)) t)
    (θ : ℝ) :
    ∃ dP_dt dFlux_dθ : ℝ,
      HasDerivAt (fun s : ℝ ↦ ottAntonsenPhaseDensity (α s) θ) dP_dt t ∧
      HasDerivAt (fun φ : ℝ ↦ firstHarmonicVelocity (ω t) (A t) φ *
        ottAntonsenPhaseDensity (α t) φ) dFlux_dθ θ ∧
      dP_dt + dFlux_dθ = 0 := by
  set ζ : ℂ := Complex.exp (Complex.I * ↑θ)
  set ζbar : ℂ := Complex.exp (-Complex.I * ↑θ)
  set α' : ℂ := Complex.I * (↑(ω t) * α t + (A t / 2) * α t ^ 2 + star (A t) / 2)
  have hden : 1 - star (α t) * ζ ≠ 0 := one_sub_star_mul_exp_ne_zero hα_norm θ
  have hden2 : (1 - star (α t) * ζ) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hstar_t : HasDerivAt (fun s : ℝ ↦ star (α s)) (star α') t := by
    change HasDerivAt (fun s : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (α s)) (Complex.conjCLE α') t
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hα_deriv
  have hP_t : HasDerivAt (fun s : ℝ ↦ ottAntonsenPhaseDensity (α s) θ)
      ((1 / (2 * Real.pi)) * (2 * (star α' * ζ) / (1 - star (α t) * ζ) ^ 2).re) t := by
    convert hasDerivAt_herglotz_re (hstar_t.mul_const ζ) hden using 1
    ext s; exact ottAntonsenPhaseDensity_eq_re (α s) θ
  have hexp_θ : HasDerivAt (fun φ : ℝ ↦ Complex.exp (Complex.I * ↑φ)) (Complex.I * ζ) θ := by
    convert ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).cexp using 1
    · rfl
    · dsimp [ζ]; ring
  have hv_θ : HasDerivAt (firstHarmonicVelocity (ω t) (A t)) ((A t * (Complex.I * ζ)).re) θ := by
    convert (hasDerivAt_const θ (ω t)).add
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hexp_θ.const_mul (A t))) using 1
    · ext φ; exact firstHarmonicVelocity_def (ω t) (A t) φ
    · simp
  have hP_θ : HasDerivAt (ottAntonsenPhaseDensity (α t))
      ((1 / (2 * Real.pi)) *
        (2 * (star (α t) * (Complex.I * ζ)) / (1 - star (α t) * ζ) ^ 2).re) θ := by
    convert hasDerivAt_herglotz_re (hexp_θ.const_mul (star (α t))) hden using 1
    ext φ; exact ottAntonsenPhaseDensity_eq_re (α t) φ
  refine ⟨_, _, hP_t, hv_θ.mul hP_θ, ?_⟩
  rw [ottAntonsenPhaseDensity_eq_re (α t) θ, firstHarmonicVelocity_def]
  change (1 / (2 * Real.pi)) * (2 * (star α' * ζ) / (1 - star (α t) * ζ) ^ 2).re +
      ((A t * (Complex.I * ζ)).re * ((1 / (2 * Real.pi)) *
        ((1 + star (α t) * ζ) / (1 - star (α t) * ζ)).re) +
      (ω t + (A t * ζ).re) * ((1 / (2 * Real.pi)) *
        (2 * (star (α t) * (Complex.I * ζ)) / (1 - star (α t) * ζ) ^ 2).re)) = 0
  suffices hholo :
      2 * (star α' * ζ) / (1 - star (α t) * ζ) ^ 2 +
        ↑((A t * (Complex.I * ζ)).re) * ((1 + star (α t) * ζ) / (1 - star (α t) * ζ)) +
        ↑(ω t + (A t * ζ).re) *
          (2 * (star (α t) * (Complex.I * ζ)) / (1 - star (α t) * ζ) ^ 2) =
      -Complex.I * ↑((A t * ζ).re) by
    have hre := congrArg Complex.re hholo
    have hrhs0 : (-Complex.I * ↑((A t * ζ).re)).re = 0 := by simp
    rw [hrhs0, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
    linear_combination (1 / (2 * Real.pi)) * hre
  suffices hpoly :
      2 * (star α' * ζ) +
        ↑((A t * (Complex.I * ζ)).re) * ((1 + star (α t) * ζ) * (1 - star (α t) * ζ)) +
        ↑(ω t + (A t * ζ).re) * (2 * (star (α t) * (Complex.I * ζ))) =
      -Complex.I * ↑((A t * ζ).re) * (1 - star (α t) * ζ) ^ 2 by
    have hdiv := congrArg (· / (1 - star (α t) * ζ) ^ 2) hpoly
    rw [mul_div_cancel_right₀ _ hden2] at hdiv
    exact (by field_simp : _ = _ / (1 - star (α t) * ζ) ^ 2).trans hdiv
  have hζ_mul : ζ * ζbar = 1 := by
    dsimp [ζ, ζbar]; rw [← Complex.exp_add, (by ring : Complex.I * ↑θ + -Complex.I * ↑θ = 0),
      Complex.exp_zero]
  have hstar_ζ : star ζ = ζbar := by
    rw [RCLike.star_def]; dsimp [ζ, ζbar]; rw [← Complex.exp_conj]; congr 1; simp
  have hstar_I : star (Complex.I : ℂ) = -Complex.I := by rw [RCLike.star_def, Complex.conj_I]
  have hstar_2 : star (2 : ℂ) = 2 := by simp
  have hstar_ω : star (↑(ω t) : ℂ) = ↑(ω t) := by simp
  rw [Complex.ofReal_add, ofReal_re_eq_avg_conj (A t * (Complex.I * ζ)),
    ofReal_re_eq_avg_conj (A t * ζ)]
  dsimp only [α']
  simp only [star_mul, star_add, star_div₀, star_pow, star_star, hstar_I, hstar_2, hstar_ω, hstar_ζ]
  linear_combination Complex.I * star (A t) * star (α t) ^ 2 * ζ * hζ_mul

/-- Derivative-operator form of `ottAntonsen_continuity_pde`. -/
theorem deriv_ottAntonsen_continuity_pde {α A : ℝ → ℂ} {ω : ℝ → ℝ} {t : ℝ}
    (hα_norm : ‖α t‖ < 1)
    (hα_deriv : HasDerivAt α
      (Complex.I * (↑(ω t) * α t + (A t / 2) * α t ^ 2 + star (A t) / 2)) t)
    (θ : ℝ) :
    deriv (fun s : ℝ ↦ ottAntonsenPhaseDensity (α s) θ) t +
      deriv (fun φ : ℝ ↦ firstHarmonicVelocity (ω t) (A t) φ *
        ottAntonsenPhaseDensity (α t) φ) θ = 0 := by
  obtain ⟨dP_dt, dFlux_dθ, h1, h2, hsum⟩ := ottAntonsen_continuity_pde hα_norm hα_deriv θ
  rw [h1.deriv, h2.deriv, hsum]

/-- First-harmonic representation of `thetaVelocity`. -/
theorem thetaVelocity_eq_firstHarmonicVelocity (drive θ : ℝ) :
    thetaVelocity drive θ = firstHarmonicVelocity (1 + drive) ↑(drive - 1) θ := by
  rw [thetaVelocity_def, firstHarmonicVelocity_def, mul_comm Complex.I ↑θ, exp_ofReal_mul_I_eq]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring

/-- Pointwise continuity PDE specialized to the synaptic theta-neuron velocity `thetaVelocity`. -/
theorem ottAntonsen_theta_continuity_pde {α : ℝ → ℂ} {drive : ℝ → ℝ} {t : ℝ}
    (hα_norm : ‖α t‖ < 1)
    (hα_deriv : HasDerivAt α
      (-Complex.I * (α t - 1) ^ 2 / 2 + Complex.I * (α t + 1) ^ 2 / 2 * ↑(drive t)) t)
    (θ : ℝ) :
    ∃ dP_dt dFlux_dθ : ℝ,
      HasDerivAt (fun s : ℝ ↦ ottAntonsenPhaseDensity (α s) θ) dP_dt t ∧
      HasDerivAt (fun φ : ℝ ↦ thetaVelocity (drive t) φ *
        ottAntonsenPhaseDensity (α t) φ) dFlux_dθ θ ∧
      dP_dt + dFlux_dθ = 0 := by
  have hrhs : -Complex.I * (α t - 1) ^ 2 / 2 + Complex.I * (α t + 1) ^ 2 / 2 * ↑(drive t) =
      Complex.I * (↑(1 + drive t) * α t + ((↑(drive t - 1) : ℂ) / 2) * α t ^ 2 +
        star (↑(drive t - 1) : ℂ) / 2) := by
    rw [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hrhs] at hα_deriv
  obtain ⟨dP_dt, dFlux_dθ, h1, h2, hsum⟩ :=
    ottAntonsen_continuity_pde (A := fun s ↦ ↑(drive s - 1)) (ω := fun s ↦ 1 + drive s)
      hα_norm hα_deriv θ
  refine ⟨dP_dt, dFlux_dθ, h1, ?_, hsum⟩
  convert h2 using 1; ext φ; rw [thetaVelocity_eq_firstHarmonicVelocity]

/-- Pointwise continuity PDE for `ottAntonsenJointDensity η₀ Δ` under
`thetaVelocity (η + I_cur t) θ`. -/
theorem ottAntonsen_joint_theta_continuity_pde (η₀ Δ : ℝ) {α : ℝ → ℝ → ℂ} {I_cur : ℝ → ℝ}
    {η t : ℝ} (hα_norm : ‖α η t‖ < 1)
    (hα_deriv : HasDerivAt (α η)
      (-Complex.I * (α η t - 1) ^ 2 / 2 +
        Complex.I * (α η t + 1) ^ 2 / 2 * ↑(η + I_cur t)) t)
    (θ : ℝ) :
    ∃ df_dt dFlux_dθ : ℝ,
      HasDerivAt (fun s : ℝ ↦ ottAntonsenJointDensity η₀ Δ (fun x ↦ α x s) θ η) df_dt t ∧
      HasDerivAt (fun φ : ℝ ↦ thetaVelocity (η + I_cur t) φ *
        ottAntonsenJointDensity η₀ Δ (fun x ↦ α x t) φ η) dFlux_dθ θ ∧
      df_dt + dFlux_dθ = 0 := by
  obtain ⟨dP_dt, dFlux_dθ, h1, h2, hsum⟩ :=
    ottAntonsen_theta_continuity_pde (drive := fun s ↦ η + I_cur s) hα_norm hα_deriv θ
  refine ⟨lorentzianPdf η₀ Δ η * dP_dt, lorentzianPdf η₀ Δ η * dFlux_dθ, ?_, ?_, ?_⟩
  · simpa [ottAntonsenJointDensity_def] using h1.const_mul (lorentzianPdf η₀ Δ η)
  · convert h2.const_mul (lorentzianPdf η₀ Δ η) using 1
    ext φ; rw [ottAntonsenJointDensity_def]; ring
  · linear_combination lorentzianPdf η₀ Δ η * hsum

/-- First-harmonic representation of `gapJunctionPhaseVelocity`. -/
theorem gapJunctionPhaseVelocity_eq_firstHarmonicVelocity (γ drive θ : ℝ) :
    gapJunctionPhaseVelocity γ drive θ =
      firstHarmonicVelocity (1 + drive) (↑(drive - 1) + Complex.I * ↑γ) θ := by
  rw [gapJunctionPhaseVelocity_def, firstHarmonicVelocity_def, mul_comm Complex.I ↑θ,
    exp_ofReal_mul_I_eq]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring

/-- Pointwise continuity PDE specialized to `gapJunctionPhaseVelocity`. -/
theorem ottAntonsen_gapJunction_continuity_pde {α : ℝ → ℂ} {γ drive : ℝ → ℝ} {t : ℝ}
    (hα_norm : ‖α t‖ < 1)
    (hα_deriv : HasDerivAt α
      ((Complex.I * ↑(drive t) * (1 + α t) ^ 2 - Complex.I * (1 - α t) ^ 2 +
        ↑(γ t) * (1 - α t ^ 2)) / 2) t)
    (θ : ℝ) :
    ∃ dP_dt dFlux_dθ : ℝ,
      HasDerivAt (fun s : ℝ ↦ ottAntonsenPhaseDensity (α s) θ) dP_dt t ∧
      HasDerivAt (fun φ : ℝ ↦ gapJunctionPhaseVelocity (γ t) (drive t) φ *
        ottAntonsenPhaseDensity (α t) φ) dFlux_dθ θ ∧
      dP_dt + dFlux_dθ = 0 := by
  set A_gj : ℝ → ℂ := fun s ↦ ↑(drive s - 1) + Complex.I * ↑(γ s)
  have hrhs : (Complex.I * ↑(drive t) * (1 + α t) ^ 2 - Complex.I * (1 - α t) ^ 2 +
        ↑(γ t) * (1 - α t ^ 2)) / 2 =
      Complex.I * (↑(1 + drive t) * α t + (A_gj t / 2) * α t ^ 2 + star (A_gj t) / 2) := by
    dsimp [A_gj]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination -((α t ^ 2 - 1) * ↑(γ t) / 2) * Complex.I_sq
  rw [hrhs] at hα_deriv
  obtain ⟨dP_dt, dFlux_dθ, h1, h2, hsum⟩ :=
    ottAntonsen_continuity_pde (A := A_gj) (ω := fun s ↦ 1 + drive s) hα_norm hα_deriv θ
  refine ⟨dP_dt, dFlux_dθ, h1, ?_, hsum⟩
  convert h2 using 1; ext φ; rw [gapJunctionPhaseVelocity_eq_firstHarmonicVelocity]

/-- Evaluation of the complexified synaptic Riccati vector field at `z = η₀ + i Δ`. -/
theorem synapticRiccati_at_uhp_pole (η₀ Δ I_val : ℝ) (b : ℂ) :
    -Complex.I * (b - 1) ^ 2 / 2 +
      Complex.I * (b + 1) ^ 2 / 2 * ((↑η₀ + ↑Δ * Complex.I) + ↑I_val) =
      -Complex.I * (b - 1) ^ 2 / 2 +
        (b + 1) ^ 2 / 2 * (-↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I_val) := by
  linear_combination ((b + 1) ^ 2 / 2 * ↑Δ) * Complex.I_mul_I

/-- Evaluation of the complexified gap-junction Riccati vector field at `z = η₀ + i Δ`. -/
theorem gapJunctionRiccati_at_uhp_pole (η₀ Δ γ gT : ℝ) (b : ℂ) :
    (Complex.I * ((↑η₀ + ↑Δ * Complex.I) + ↑gT) * (1 + b) ^ 2 -
      Complex.I * (1 - b) ^ 2 + ↑γ * (1 - b ^ 2)) / 2 =
      ((Complex.I * ↑η₀ - ↑Δ) * (1 + b) ^ 2 - Complex.I * (1 - b) ^ 2) / 2 +
        (Complex.I * (1 + b) ^ 2 * ↑gT + ↑γ * (1 - b ^ 2)) / 2 := by
  linear_combination ((1 + b) ^ 2 * ↑Δ / 2) * Complex.I_mul_I

/-! ### Section 4: Firing-Rate Flux through `θ = π` and Source Discrepancy (Erratum 1) -/

/-- Firing-rate map `F(b) = (1 / π) * Re ((1 - b̄) / (1 + b̄))` from the order parameter `b`. -/
noncomputable def firingRateFromOrderParam (b : ℂ) : ℝ :=
  (1 / Real.pi) * ((1 - star b) / (1 + star b)).re
theorem firingRateFromOrderParam_def (b : ℂ) :
    firingRateFromOrderParam b = (1 / Real.pi) * ((1 - star b) / (1 + star b)).re := by rfl

/-- Complex conjugation leaves `firingRateFromOrderParam` invariant. -/
theorem firingRateFromOrderParam_star (b : ℂ) :
    firingRateFromOrderParam (star b) = firingRateFromOrderParam b := by
  rw [firingRateFromOrderParam_def, firingRateFromOrderParam_def, star_star]; congr 1
  have hconj : star ((1 - b) / (1 + b)) = (1 - star b) / (1 + star b) := by simp
  rw [← hconj, RCLike.star_def, Complex.conj_re]

@[simp]
theorem firingRateFromOrderParam_conj (b : ℂ) :
    firingRateFromOrderParam ((starRingEnd ℂ) b) = firingRateFromOrderParam b := by
  rw [← RCLike.star_def, firingRateFromOrderParam_star]

@[simp]
theorem firingRateFromOrderParam_zero : firingRateFromOrderParam 0 = 1 / Real.pi := by
  simp [firingRateFromOrderParam_def]

/-- Norm-quotient representation `(1 / π) * ((1 - ‖b‖^2) / ‖1 + b‖^2)` of
`firingRateFromOrderParam b` whenever `1 + b ≠ 0`. -/
theorem firingRateFromOrderParam_eq_norm {b : ℂ} (hb : 1 + b ≠ 0) :
    firingRateFromOrderParam b = (1 / Real.pi) * ((1 - ‖b‖ ^ 2) / ‖1 + b‖ ^ 2) := by
  rw [firingRateFromOrderParam_def]; congr 1
  have hmul := (mul_div_mul_right (1 - star b) (1 + star b) hb).symm
  have h1b : (1 : ℂ) + star b = star (1 + b) := by simp
  have hden : (1 + star b) * (1 + b) = ↑(‖1 + b‖ ^ 2) := by
    rw [h1b, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, hden, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, ← div_eq_mul_inv]
  congr 1
  calc ((1 - star b) * (1 + b)).re
      = 1 - (b.re * b.re + b.im * b.im) := by simp [RCLike.star_def]; ring
    _ = 1 - ‖b‖ ^ 2 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

/-- Strict positivity of `firingRateFromOrderParam b` inside the open unit disk `‖b‖ < 1`. -/
theorem firingRateFromOrderParam_pos {b : ℂ} (hb : ‖b‖ < 1) :
    0 < firingRateFromOrderParam b := by
  have h1b : 1 + b ≠ 0 := fun h0 ↦ by
    have hbeq : b = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hbeq, norm_neg, norm_one] at hb; exact lt_irrefl 1 hb
  rw [firingRateFromOrderParam_eq_norm h1b]
  have : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have := sq_pos_of_pos (norm_pos_iff.mpr h1b)
  positivity

/-- At `θ = π`, `ottAntonsenPhaseDensity α π = (1 / 2) * firingRateFromOrderParam α` (`‖α‖ < 1`). -/
theorem ottAntonsenPhaseDensity_pi {α : ℂ} (hα : ‖α‖ < 1) :
    ottAntonsenPhaseDensity α Real.pi = (1 / 2) * firingRateFromOrderParam α := by
  have h1a : 1 + α ≠ 0 := fun h0 ↦ by
    have haeq : α = -1 := eq_neg_of_add_eq_zero_right h0
    rw [haeq, norm_neg, norm_one] at hα; exact lt_irrefl 1 hα
  rw [ottAntonsenPhaseDensity_def, firingRateFromOrderParam_eq_norm h1a]
  have hexp : Complex.exp (-Complex.I * ↑Real.pi) = -1 := by
    rw [(by ring : -Complex.I * ↑Real.pi = -(↑Real.pi * Complex.I)), Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp, (by ring : 1 - α * (-1 : ℂ) = 1 + α)]; ring

private lemma uhp_firing_holomorphic_aux {α : ℂ → ℂ} {r : ℝ} (hr1 : r < 1)
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hr : ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r) :
    ContinuousOn (fun z : ℂ ↦ (1 / (2 * ↑Real.pi)) * ((1 - α z) / (1 + α z)))
        {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ (1 / (2 * ↑Real.pi)) * ((1 - α z) / (1 + α z)))
        {z : ℂ | 0 < z.im} ∧
      ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im →
        ‖(1 / (2 * ↑Real.pi)) * ((1 - α z) / (1 + α z))‖ ≤ M := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden_ge : ∀ z : ℂ, 0 ≤ z.im → 1 - r ≤ ‖1 + α z‖ := fun z hz ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (-α z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith [hr z hz]
  have hden_ne : ∀ z : ℂ, 0 ≤ z.im → 1 + α z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (h1r.trans_le (hden_ge z hz))
  refine ⟨continuousOn_const.mul
      ((continuousOn_const.sub hcont).div (continuousOn_const.add hcont) hden_ne),
    differentiableOn_const _ |>.mul ((differentiableOn_const _ |>.sub hdiff).div
      (differentiableOn_const _ |>.add hdiff) fun z hz ↦ hden_ne z (le_of_lt hz)),
    ⟨(1 / (2 * Real.pi)) * ((1 + max r 0) / (1 - r)), fun z hz ↦ ?_⟩⟩
  have hconst : ‖(1 / (2 * ↑Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by simp
  rw [norm_mul, hconst, norm_div]
  gcongr
  · calc ‖1 - α z‖ ≤ ‖(1 : ℂ)‖ + ‖α z‖ := norm_sub_le 1 (α z)
      _ ≤ 1 + max r 0 := by rw [norm_one]; linarith [(hr z hz).trans (le_max_left r 0)]
  · exact hden_ge z hz

/-- **Marginal Phase Density at `θ = π`**: for any UHP-holomorphic `α : ℂ → ℂ` uniformly bounded
by `r < 1` (`0 < Δ`), the marginal density at `θ = π` equals `(1 / 2) * firingRateFromOrderParam b`
where `b = α (η₀ + i Δ)`. -/
theorem integral_ottAntonsenJointDensity_pi (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {α : ℂ → ℂ}
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ r < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r) :
    (∫ η : ℝ, ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) Real.pi η) =
      (1 / 2) * firingRateFromOrderParam (α (↑η₀ + ↑Δ * Complex.I)) := by
  obtain ⟨r, hr1, hr⟩ := hbdd
  obtain ⟨hG_cont, hG_diff, hG_bdd⟩ := uhp_firing_holomorphic_aux hr1 hcont hdiff hr
  set G : ℂ → ℂ := fun z ↦ (1 / (2 * ↑Real.pi)) * ((1 - α z) / (1 + α z))
  have hint := integrable_uhp_mul_lorentzianPdf η₀ hΔ hG_cont hG_bdd
  have hval := integral_uhp_mul_lorentzianPdf η₀ hΔ hG_cont hG_diff hG_bdd
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  have hre : (∫ η : ℝ, (G ↑η * (lorentzianPdf η₀ Δ η : ℂ)).re) =
      (G (↑η₀ + ↑Δ * Complex.I)).re := by rw [hcomm, hval]
  have h1 : (1 / (2 * ↑Real.pi) : ℂ) = ↑(1 / (2 * Real.pi)) := by push_cast; rfl
  have hlhs : (fun η : ℝ ↦ (G ↑η * (lorentzianPdf η₀ Δ η : ℂ)).re) =
      fun η : ℝ ↦ ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) Real.pi η := by
    ext η
    have hlt : ‖α ↑η‖ < 1 := (hr ↑η (by simp)).trans_lt hr1
    rw [ottAntonsenJointDensity_def, ottAntonsenPhaseDensity_pi hlt,
      ← firingRateFromOrderParam_star, firingRateFromOrderParam_def, star_star]
    dsimp [G]; rw [h1, Complex.re_mul_ofReal, Complex.re_ofReal_mul]; ring
  have hrhs : (G (↑η₀ + ↑Δ * Complex.I)).re =
      (1 / 2) * firingRateFromOrderParam (α (↑η₀ + ↑Δ * Complex.I)) := by
    rw [← firingRateFromOrderParam_star, firingRateFromOrderParam_def, star_star]
    dsimp [G]; rw [h1, Complex.re_ofReal_mul]; ring
  rwa [hlhs, hrhs] at hre

/-- **Repaired Firing-Rate Probability Flux Theorem**: the expected probability flux
`∫ η, v(π, η) f(π, η) dη` through `θ = π` equals `firingRateFromOrderParam (α (η₀ + i Δ))` for
every input `I_val : ℝ`. -/
theorem integral_thetaFlux_pi (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (I_val : ℝ) {α : ℂ → ℂ}
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ r < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r) :
    (∫ η : ℝ, thetaVelocity (η + I_val) Real.pi *
      ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) Real.pi η) =
      firingRateFromOrderParam (α (↑η₀ + ↑Δ * Complex.I)) := by
  simp_rw [thetaVelocity_pi, MeasureTheory.integral_const_mul,
    integral_ottAntonsenJointDensity_pi η₀ hΔ hcont hdiff hbdd]; ring

/-- **Disproof of Unscaled Marginal Formula**: for every `η₀ : ℝ`, `0 < Δ`, and UHP-holomorphic
`α : ℂ → ℂ` uniformly bounded by `r < 1`, the unscaled marginal integral `∫ η, f(π, η) dη` never
equals `firingRateFromOrderParam (α (η₀ + i Δ))`. -/
theorem integral_ottAntonsenJointDensity_pi_ne_firingRate (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {α : ℂ → ℂ} (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ r < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r) :
    (∫ η : ℝ, ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) Real.pi η) ≠
      firingRateFromOrderParam (α (↑η₀ + ↑Δ * Complex.I)) := by
  rw [integral_ottAntonsenJointDensity_pi η₀ hΔ hcont hdiff hbdd]
  have hpos := firingRateFromOrderParam_pos (norm_uhp_orderParam_lt_one η₀ hΔ hbdd)
  linarith

/-- Concrete benchmark counterexample at `η₀ = 1`, `Δ = 1 / 20`, and uniform phase density
`α = 0`: the marginal density at `θ = π` is `1 / (2π)`, whereas the true firing-rate flux is
`1 / π`. -/
theorem erratum1_uniform_counterexample :
    (∫ η : ℝ, ottAntonsenJointDensity 1 (1 / 20) (fun _ : ℝ ↦ 0) Real.pi η) =
      1 / (2 * Real.pi) ∧
    firingRateFromOrderParam 0 = 1 / Real.pi ∧
    (∫ η : ℝ, ottAntonsenJointDensity 1 (1 / 20) (fun _ : ℝ ↦ 0) Real.pi η) ≠
      firingRateFromOrderParam 0 := by
  have hΔ : (0 : ℝ) < 1 / 20 := by norm_num
  have hbdd : ∃ r < (1 : ℝ), ∀ z : ℂ, 0 ≤ z.im → ‖(0 : ℂ)‖ ≤ r :=
    ⟨0, zero_lt_one, fun _ _ ↦ by simp⟩
  have hmarg := integral_ottAntonsenJointDensity_pi 1 hΔ
    (α := fun _ : ℂ ↦ 0) continuousOn_const (differentiableOn_const 0) hbdd
  have hne := integral_ottAntonsenJointDensity_pi_ne_firingRate 1 hΔ
    (α := fun _ : ℂ ↦ 0) continuousOn_const (differentiableOn_const 0) hbdd
  refine ⟨by rw [hmarg, firingRateFromOrderParam_zero]; ring, firingRateFromOrderParam_zero, hne⟩

end Papers.arxiv_2104_14666
