module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Ho Tsai, "Prescribing Oscillation
   Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its
   Average Integral", arXiv:2103.06448 (v1), https://arxiv.org/abs/2103.06448. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mellin--Gaussian Logarithmic Oscillatory Kernels and Dimensional Specializations

This module formalizes the normalized Mellin--Gaussian logarithmic oscillatory integrals and their
Euclidean dimensional specializations from Dong-Ho Tsai, *Prescribing Oscillation Behavior of
Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its Average Integral*
(`arXiv:2103.06448v1`), under standard Lean axioms.

## Mathematical overview

1. **General normalized Mellin--Gaussian kernels (`mellinGaussCos`, `mellinGaussSin`)**: for real
   exponent `k > -1` and frequency `m : ℝ`, we define the normalized integrals
   `(2 / Γ((k + 1) / 2)) * ∫ z in (0, ∞), exp(-z²) z^k cos(m log z)` and
   `(2 / Γ((k + 1) / 2)) * ∫ z in (0, ∞), exp(-z²) z^k sin(m log z)`, prove their complex Euler
   Gamma identity `Γ((k + 1)/2 + i m/2) / Γ((k + 1)/2)`, continuity on `ℝ`, evaluation at `m = 0`,
   strict unit-annulus bounds `0 < I_cos(k, m)^2 + I_sin(k, m)^2 < 1` for `m ≠ 0`, high-frequency
   Riemann--Lebesgue decay as `m → ∞`, intermediate-value surjectivity onto `(0, 1)`, and shifted
   logarithmic integral asymptotics for `log(√(4t) z + 1)` as `t → ∞`.
2. **Euclidean dimensional specializations (`mellinA`, `mellinB`, `mellinTildeA`, `mellinTildeB`)**:
   on a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` with
   unit-ball volume `ω_n = volume.real (Metric.ball (0 : E) 1)`, we establish the volume-Gamma
   identities bridging `2 ω_n / π^(n/2)` and `n ω_n / π^(n/2)` to `2 / Γ((n + 2)/2)` and
   `2 / Γ(n/2)`, define the four oscillatory integrals `A(m)`, `B(m)`, `\tilde{A}(m)`, and
   `\tilde{B}(m)`, and derive all limit, strict bound, intermediate-value, and shifted-logarithmic
   asymptotic theorems used in Sections 2 and 3 of `arXiv:2103.06448v1`.

## Main declarations

* `Papers.«arxiv-2103.06448».mellinGaussCos`, `Papers.«arxiv-2103.06448».mellinGaussSin`:
  general normalized cosine and sine Mellin--Gaussian logarithmic oscillatory kernels.
* `Papers.«arxiv-2103.06448».mellinGaussCos_add_I_mul_mellinGaussSin`: complex Gamma identity
  `(mellinGaussCos k m : ℂ) + I * (mellinGaussSin k m : ℂ) = Γ((k + 1)/2 + I*(m/2)) / Γ((k + 1)/2)`.
* `Papers.«arxiv-2103.06448».mellinGauss_sq_add_sq_pos`,
  `Papers.«arxiv-2103.06448».mellinGauss_sq_add_sq_lt_one`: strict unit-annulus bounds for `m ≠ 0`.
* `Papers.«arxiv-2103.06448».tendsto_mellinGaussCos_atTop`,
  `Papers.«arxiv-2103.06448».tendsto_mellinGaussSin_atTop`: Riemann--Lebesgue decay as `m → ∞`.
* `Papers.«arxiv-2103.06448».exists_pos_mellinGauss_sqrt_eq`: intermediate-value surjectivity onto
  `Set.Ioo 0 1`.
* `Papers.«arxiv-2103.06448».mellinA`, `Papers.«arxiv-2103.06448».mellinB`,
  `Papers.«arxiv-2103.06448».mellinTildeA`, `Papers.«arxiv-2103.06448».mellinTildeB`:
  dimensional Mellin--Gaussian oscillatory functions on `E`, together with `lem_m` and their strict
  unit-annulus, limit, intermediate-value, and shifted-logarithmic asymptotic theorems.

## Source correspondence

* `main.tex` (`arXiv:2103.06448v1`):
  * Eqs. (26)–(29) (lines 577–625): `mellinA`, `mellinB`,
    `tendsto_integral_cos_log_add_inv_sqrt_mellinA`,
    `tendsto_integral_sin_log_add_inv_sqrt_mellinB`, `mellinA_mem_Ioo`, `mellinB_mem_Ioo`,
    `mellinA_sq_add_mellinB_sq_mem_Ioo`,
    `tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinA_mellinB`.
  * Lemma 11, Eq. (31) (lines 640–683):
    `tendsto_mellinGaussCos_atTop`, `tendsto_mellinGaussSin_atTop`, `tendsto_mellinA_atTop`,
    `tendsto_mellinB_atTop`, `lem_m`.
  * Eq. (35) (lines 694–702): `continuous_mellinA`, `continuous_mellinB`,
    `mellinA_mellinB_limits`.
  * Eqs. (17) and (36) (lines 377–385, 702–708):
    `exists_pos_mellinGauss_sqrt_eq`, `exists_pos_mellinA_mellinB_sqrt_eq`,
    `exists_pos_mellinA_mellinB_sq_eq`.
  * Eqs. (52)–(53) (lines 1100–1128): `mellinTildeA`, `mellinTildeB`,
    `mellinTildeA_mem_Ioo`, `mellinTildeB_mem_Ioo`, `mellinTildeA_sq_add_mellinTildeB_sq_mem_Ioo`,
    `tendsto_mellinTildeA_atTop`, `tendsto_mellinTildeB_atTop`,
    `exists_pos_mellinTildeA_mellinTildeB_sqrt_eq`,
    `tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinTildeA_mellinTildeB`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_06448

open Filter MeasureTheory Metric Module Real Set
open scoped Topology

/-! ### Part 1: General normalized Mellin--Gaussian logarithmic oscillatory kernels -/

/-- Normalized cosine Mellin--Gaussian logarithmic oscillatory kernel: for `k, m : ℝ`,
`(2 / Γ((k + 1) / 2)) * ∫ z in (0, ∞), exp(-z²) z^k cos(m log z)`. -/
def mellinGaussCos (k m : ℝ) : ℝ :=
  (2 / Real.Gamma ((k + 1) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z)

theorem mellinGaussCos_def :
    mellinGaussCos = fun k m ↦
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z) := by
  ext k m; rw [mellinGaussCos]

@[simp, grind =]
theorem mellinGaussCos_apply (k m : ℝ) :
    mellinGaussCos k m =
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z) := by
  rw [mellinGaussCos]

/-- Normalized sine Mellin--Gaussian logarithmic oscillatory kernel: for `k, m : ℝ`,
`(2 / Γ((k + 1) / 2)) * ∫ z in (0, ∞), exp(-z²) z^k sin(m log z)`. -/
def mellinGaussSin (k m : ℝ) : ℝ :=
  (2 / Real.Gamma ((k + 1) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z)

theorem mellinGaussSin_def :
    mellinGaussSin = fun k m ↦
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z) := by
  ext k m; rw [mellinGaussSin]

@[simp, grind =]
theorem mellinGaussSin_apply (k m : ℝ) :
    mellinGaussSin k m =
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z) := by
  rw [mellinGaussSin]

/-- For `k > -1`, the Gaussian power weight `z ↦ exp(-z²) * z^k` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_sq_mul_rpow {k : ℝ} (hk : -1 < k) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos hk).congr_fun (fun z _ ↦ ?_)
    measurableSet_Ioi
  dsimp only; rw [neg_one_mul, mul_comm]

/-- For `k > -1`, the Gaussian power moment on `(0, ∞)` evaluates to `Γ((k + 1) / 2) / 2`. -/
theorem integral_exp_neg_sq_mul_rpow {k : ℝ} (hk : -1 < k) :
    (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k) = Real.Gamma ((k + 1) / 2) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := k) two_pos hk
  have hcongr :
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k) =
        ∫ z in Set.Ioi (0 : ℝ), z ^ k * Real.exp (-z ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [Real.rpow_two, mul_comm]
  rw [hcongr, h]; ring

private lemma integrableOn_exp_neg_sq_mul_rpow_mul_of_bound {k B : ℝ} (hk : -1 < k)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg_le : ∀ z > 0, |g z| ≤ B) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k * g z) (Set.Ioi (0 : ℝ)) := by
  have hw_cont : ContinuousOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k) (Set.Ioi 0) :=
    (Real.continuous_exp.comp (continuous_pow 2).neg).continuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ (hz : 0 < _) ↦ Or.inl hz.ne')
  refine ((integrableOn_exp_neg_sq_mul_rpow hk).mul_const B).mono'
    ((hw_cont.mul hg_cont).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hw0 : 0 ≤ Real.exp (-z ^ 2) * z ^ k :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hz.le _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_left (hg_le z hz) hw0

private lemma integrableOn_mellinGauss_osc {k : ℝ} (hk : -1 < k) {osc : ℝ → ℝ}
    (hosc_cont : Continuous osc) (hosc_le : ∀ θ : ℝ, |osc θ| ≤ 1) (m : ℝ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log z)) (Set.Ioi 0) :=
  integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := 1) hk
    (hosc_cont.comp_continuousOn
      (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hz ↦ ne_of_gt hz)))
    fun _ _ ↦ hosc_le _

/-- **Complex Euler Gamma identity** for the normalized Mellin--Gaussian kernels: for `k > -1` and
`m : ℝ`, `(mellinGaussCos k m : ℂ) + I * (mellinGaussSin k m : ℂ)` equals
`Γ((k + 1) / 2 + I * (m / 2)) / Γ((k + 1) / 2)`. -/
theorem mellinGaussCos_add_I_mul_mellinGaussSin {k : ℝ} (hk : -1 < k) (m : ℝ) :
    (mellinGaussCos k m : ℂ) + Complex.I * (mellinGaussSin k m : ℂ) =
      Complex.Gamma (((k + 1) / 2 : ℝ) + Complex.I * (m / 2 : ℝ)) /
        Complex.Gamma (((k + 1) / 2 : ℝ)) := by
  let s : ℂ := ((k + 1 : ℝ) : ℂ) + Complex.I * (m : ℂ)
  have hs_re : 0 < s.re := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_self, add_zero]
    linarith
  have hcm := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi
    (α := 2) (s := s) (z := 1) two_pos hs_re (by simp)
  rw [Complex.one_cpow, mul_one] at hcm
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ),
          (u : ℂ) ^ (s - 1) * Complex.exp (-((u : ℂ) ^ ((2 : ℝ) : ℂ)) * 1)) =
        ∫ u in Set.Ioi (0 : ℝ),
          (((Real.exp (-u ^ 2) * u ^ k * Real.cos (m * Real.log u) : ℝ) : ℂ) +
            Complex.I * ((Real.exp (-u ^ 2) * u ^ k * Real.sin (m * Real.log u) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hs1 : s - 1 = (k : ℂ) + Complex.I * (m : ℂ) := by dsimp only [s]; push_cast; ring
    have hpow : (u : ℂ) ^ (s - 1) =
        ((u ^ k : ℝ) : ℂ) *
          ((Real.cos (m * Real.log u) : ℂ) + (Real.sin (m * Real.log u) : ℂ) * Complex.I) := by
      rw [hs1, Complex.cpow_add _ _ huC, ← Complex.ofReal_cpow hu.le k]
      congr 1
      rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu.le]
      have harg : (Real.log u : ℂ) * (Complex.I * (m : ℂ)) =
          ((m * Real.log u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp : Complex.exp (-((u : ℂ) ^ ((2 : ℝ) : ℂ)) * 1) = (Real.exp (-u ^ 2) : ℂ) := by
      rw [mul_one, ← Complex.ofReal_cpow hu.le 2, Real.rpow_two, ← Complex.ofReal_neg,
        Complex.ofReal_exp]
    rw [hpow, hexp]; push_cast; ring
  have hrcos := integrableOn_mellinGauss_osc hk Real.continuous_cos Real.abs_cos_le_one m
  have hrsin := integrableOn_mellinGauss_osc hk Real.continuous_sin Real.abs_sin_le_one m
  have hint_cos : IntegrableOn
      (fun u : ℝ ↦ ((Real.exp (-u ^ 2) * u ^ k * Real.cos (m * Real.log u) : ℝ) : ℂ))
      (Set.Ioi 0) := hrcos.ofReal
  have hint_sin : IntegrableOn
      (fun u : ℝ ↦ Complex.I * ((Real.exp (-u ^ 2) * u ^ k * Real.sin (m * Real.log u) : ℝ) : ℂ))
      (Set.Ioi 0) := hrsin.ofReal.const_mul Complex.I
  set Ic : ℝ := ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z)
  set Is : ℝ := ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z)
  have hofr_cos :
      (∫ a in Set.Ioi (0 : ℝ),
        ((Real.exp (-a ^ 2) * a ^ k * Real.cos (m * Real.log a) : ℝ) : ℂ)) = (Ic : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hrcos
  have hofr_sin :
      (∫ a in Set.Ioi (0 : ℝ),
        ((Real.exp (-a ^ 2) * a ^ k * Real.sin (m * Real.log a) : ℝ) : ℂ)) = (Is : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hrsin
  rw [hcongr, MeasureTheory.integral_add hint_cos hint_sin,
    MeasureTheory.integral_const_mul, hofr_cos, hofr_sin] at hcm
  have hgamC_ne : (Real.Gamma ((k + 1) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hs_div :
      s / ((2 : ℝ) : ℂ) = (((k + 1) / 2 : ℝ) : ℂ) + Complex.I * ((m / 2 : ℝ) : ℂ) := by
    dsimp only [s]; push_cast; ring
  have h2C : (((2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by norm_num
  rw [hs_div, h2C] at hcm
  have hcos_eq : (mellinGaussCos k m : ℂ) =
      ((2 : ℂ) / (Real.Gamma ((k + 1) / 2) : ℂ)) * (Ic : ℂ) := by
    rw [mellinGaussCos_apply]; push_cast; rfl
  have hsin_eq : (mellinGaussSin k m : ℂ) =
      ((2 : ℂ) / (Real.Gamma ((k + 1) / 2) : ℂ)) * (Is : ℂ) := by
    rw [mellinGaussSin_apply]; push_cast; rfl
  rw [hcos_eq, hsin_eq]
  rw [← Complex.Gamma_ofReal ((k + 1) / 2)] at hgamC_ne ⊢
  calc (2 : ℂ) / Complex.Gamma (((k + 1) / 2 : ℝ) : ℂ) * (Ic : ℂ) +
        Complex.I * ((2 : ℂ) / Complex.Gamma (((k + 1) / 2 : ℝ) : ℂ) * (Is : ℂ))
      = ((2 : ℂ) / Complex.Gamma (((k + 1) / 2 : ℝ) : ℂ)) *
          ((Ic : ℂ) + Complex.I * (Is : ℂ)) := by ring
    _ = ((2 : ℂ) / Complex.Gamma (((k + 1) / 2 : ℝ) : ℂ)) *
          ((2 : ℂ)⁻¹ *
            Complex.Gamma ((((k + 1) / 2 : ℝ) : ℂ) + Complex.I * ((m / 2 : ℝ) : ℂ))) := by
        rw [hcm]
    _ = Complex.Gamma ((((k + 1) / 2 : ℝ) : ℂ) + Complex.I * ((m / 2 : ℝ) : ℂ)) /
          Complex.Gamma (((k + 1) / 2 : ℝ) : ℂ) := by field_simp [hgamC_ne]

/-- For `k > -1`, `mellinGaussCos k 0 = 1`. -/
theorem mellinGaussCos_zero {k : ℝ} (hk : -1 < k) : mellinGaussCos k 0 = 1 := by
  rw [mellinGaussCos_apply]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [integral_exp_neg_sq_mul_rpow hk]
  have hgam : Real.Gamma ((k + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hgam]

/-- At zero frequency, `mellinGaussSin k 0 = 0`. -/
theorem mellinGaussSin_zero (k : ℝ) : mellinGaussSin k 0 = 0 := by simp [mellinGaussSin_apply]

/-- Cosine Mellin--Gaussian kernel is even in `m`. -/
theorem mellinGaussCos_neg (k m : ℝ) : mellinGaussCos k (-m) = mellinGaussCos k m := by
  simp only [mellinGaussCos_apply, neg_mul, Real.cos_neg]

/-- Sine Mellin--Gaussian kernel is odd in `m`. -/
theorem mellinGaussSin_neg (k m : ℝ) : mellinGaussSin k (-m) = -mellinGaussSin k m := by
  rw [mellinGaussSin_apply, mellinGaussSin_apply]
  have hcongr :
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (-m * Real.log z)) =
        -(∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z)) := by
    rw [← MeasureTheory.integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul, Real.sin_neg, mul_neg]
  rw [hcongr, mul_neg]

private lemma continuous_mellinGauss_osc {k : ℝ} (hk : -1 < k) {osc : ℝ → ℝ}
    (hosc_cont : Continuous osc) (hosc_le : ∀ θ : ℝ, |osc θ| ≤ 1) :
    Continuous fun m : ℝ ↦
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log z) := by
  refine Continuous.const_mul ?_ _
  refine MeasureTheory.continuous_of_dominated
    (bound := fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k)
    (fun m ↦ (integrableOn_mellinGauss_osc hk hosc_cont hosc_le m).aestronglyMeasurable)
    (fun _ ↦ ?_) (integrableOn_exp_neg_sq_mul_rpow hk) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    have hw0 : 0 ≤ Real.exp (-z ^ 2) * z ^ k :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hz.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    exact mul_le_of_le_one_right hw0 (hosc_le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _
    exact continuous_const.mul (hosc_cont.comp (continuous_id.mul continuous_const))

/-- For `k > -1`, `m ↦ mellinGaussCos k m` is continuous on `ℝ`. -/
theorem continuous_mellinGaussCos {k : ℝ} (hk : -1 < k) : Continuous (mellinGaussCos k) := by
  rw [mellinGaussCos_def]
  exact continuous_mellinGauss_osc hk Real.continuous_cos Real.abs_cos_le_one

/-- For `k > -1`, `m ↦ mellinGaussSin k m` is continuous on `ℝ`. -/
theorem continuous_mellinGaussSin {k : ℝ} (hk : -1 < k) : Continuous (mellinGaussSin k) := by
  rw [mellinGaussSin_def]
  exact continuous_mellinGauss_osc hk Real.continuous_sin Real.abs_sin_le_one

/-- For `k > -1` and every `m : ℝ`, `mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 > 0`. -/
theorem mellinGauss_sq_add_sq_pos {k : ℝ} (hk : -1 < k) (m : ℝ) :
    0 < mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 := by
  have hne : (mellinGaussCos k m : ℂ) + Complex.I * (mellinGaussSin k m : ℂ) ≠ 0 := by
    rw [mellinGaussCos_add_I_mul_mellinGaussSin hk m]
    exact div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  by_contra! hle
  have hc2 : 0 ≤ mellinGaussCos k m ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ mellinGaussSin k m ^ 2 := sq_nonneg _
  have hc0 : mellinGaussCos k m = 0 := by nlinarith
  have hs0 : mellinGaussSin k m = 0 := by nlinarith
  apply hne; rw [hc0, hs0]; simp

private lemma setIntegral_Ioi_pos_of_cont_nonneg {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_nonneg : ∀ z > 0, 0 ≤ f z) {z₀ : ℝ} (hz₀ : 0 < z₀) (hf_pos : 0 < f z₀) :
    0 < ∫ z in Set.Ioi (0 : ℝ), f z := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hz₀)) (f z₀ / 2) (half_pos hf_pos)
  let δ' : ℝ := min (δ / 2) (z₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hz₀)
  have hsub : Set.Ioc z₀ (z₀ + δ') ⊆ Set.Ioi (0 : ℝ) := fun _ hz ↦ hz₀.trans hz.1
  have hlow : ∀ z ∈ Set.Ioc z₀ (z₀ + δ'), f z₀ / 2 ≤ f z := fun z hz ↦ by
    have hdist : dist z z₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      exact (le_trans (by linarith [hz.2] : z - z₀ ≤ δ') (min_le_left _ _)).trans_lt
        (half_lt_self hδ_pos)
    have hclose := hδ_ball hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hle_sub : (∫ z in Set.Ioc z₀ (z₀ + δ'), f z) ≤ ∫ z in Set.Ioi (0 : ℝ), f z := by
    refine setIntegral_mono_set hf_int ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using hf_nonneg z hz
  have hlow_int : (∫ _ in Set.Ioc z₀ (z₀ + δ'), f z₀ / 2) ≤ ∫ z in Set.Ioc z₀ (z₀ + δ'), f z :=
    setIntegral_mono_on (integrableOn_const (hs := by simp)) (hf_int.mono_set hsub)
      measurableSet_Ioc hlow
  have hpos_const : 0 < ∫ _ in Set.Ioc z₀ (z₀ + δ'), f z₀ / 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hδ'_pos.le]
    exact mul_pos hδ'_pos (half_pos hf_pos)
  exact hpos_const.trans_le (hlow_int.trans hle_sub)

private lemma sq_mellinGauss_lt_integral_sq_of_exists_ne {k : ℝ} (hk : -1 < k) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_le : ∀ z > 0, |f z| ≤ 1)
    (hne : ∃ z₀ > (0 : ℝ),
      f z₀ ≠ (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z) :
    ((2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z) ^ 2 <
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z ^ 2 := by
  set c := 2 / Real.Gamma ((k + 1) / 2)
  set μ := c * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z
  have hc_pos : 0 < c := div_pos two_pos (Real.Gamma_pos_of_pos (by linarith))
  let g : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2) * z ^ k * (f z - μ) ^ 2
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_pow 2).neg).continuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ (hz : 0 < _) ↦ Or.inl hz.ne')).mul
      ((hf_cont.sub continuousOn_const).pow 2)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    refine integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := (1 + |μ|) ^ 2) hk
      ((hf_cont.sub continuousOn_const).pow 2) fun z hz ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hf_le z hz) le_rfl)) 2
  obtain ⟨z₀, hz₀, hfz₀⟩ := hne
  have hint_pos : 0 < c * ∫ z in Set.Ioi (0 : ℝ), g z :=
    mul_pos hc_pos (setIntegral_Ioi_pos_of_cont_nonneg hg_int hg_cont
      (fun _ hz ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hz.le _))
        (sq_nonneg _)) hz₀
      (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hz₀ _))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hfz₀))))
  have hint_f2 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k * f z ^ 2) (Set.Ioi 0) :=
    integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := 1) hk (hf_cont.pow 2) fun z hz ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf_le z hz) 2
  have hint_f := integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := 1) hk hf_cont hf_le
  have hint_w := integrableOn_exp_neg_sq_mul_rpow hk
  have hexpand :
      (∫ z in Set.Ioi (0 : ℝ), g z) =
        (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z ^ 2) -
          2 * μ * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z) +
          μ ^ 2 * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k) := by
    have hdiff : IntegrableOn
        (fun z ↦ Real.exp (-z ^ 2) * z ^ k * f z ^ 2 -
          2 * μ * (Real.exp (-z ^ 2) * z ^ k * f z)) (Set.Ioi 0) :=
      hint_f2.sub (hint_f.const_mul (2 * μ))
    have hpt :
        (∫ z in Set.Ioi (0 : ℝ), g z) =
          ∫ z in Set.Ioi (0 : ℝ),
            ((Real.exp (-z ^ 2) * z ^ k * f z ^ 2 -
                2 * μ * (Real.exp (-z ^ 2) * z ^ k * f z)) +
              μ ^ 2 * (Real.exp (-z ^ 2) * z ^ k)) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [g]; ring
    rw [hpt, MeasureTheory.integral_add hdiff (hint_w.const_mul (μ ^ 2)),
      MeasureTheory.integral_sub hint_f2 (hint_f.const_mul (2 * μ)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hc_w : c * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k) = 1 := by
    have h0 := mellinGaussCos_zero hk; rw [mellinGaussCos_apply] at h0; simpa [c] using h0
  have hid : c * (∫ z in Set.Ioi (0 : ℝ), g z) =
      c * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z ^ 2) - μ ^ 2 := by
    rw [hexpand]
    calc c * ((∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z ^ 2) -
            2 * μ * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z) +
            μ ^ 2 * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k))
        = c * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z ^ 2) -
            2 * μ * (c * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z)) +
            μ ^ 2 * (c * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k)) := by ring
      _ = c * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z ^ 2) - μ ^ 2 := by
          rw [show c * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * f z) = μ from rfl,
            hc_w]; ring
  linarith

/-- Strict Cauchy--Schwarz bound for `mellinGaussCos`: for `k > -1` and `m ≠ 0`,
`mellinGaussCos k m ^ 2 < (2 / Γ((k + 1) / 2)) * ∫ z in (0, ∞), exp(-z²) z^k cos²(m log z)`. -/
theorem mellinGaussCos_sq_lt_integral_cos_sq {k : ℝ} (hk : -1 < k) {m : ℝ} (hm : m ≠ 0) :
    mellinGaussCos k m ^ 2 <
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z) ^ 2 := by
  rw [mellinGaussCos_apply]
  refine sq_mellinGauss_lt_integral_sq_of_exists_ne hk
    (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hz ↦ ne_of_gt hz)))
    (fun _ _ ↦ Real.abs_cos_le_one _) ?_
  set A := (2 / Real.Gamma ((k + 1) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z)
  by_cases hA : A = 1
  · refine ⟨Real.exp (Real.pi / m), Real.exp_pos _, ?_⟩
    rw [Real.log_exp, mul_div_cancel₀ _ hm, Real.cos_pi, hA]; norm_num
  · refine ⟨1, one_pos, ?_⟩
    rw [Real.log_one, mul_zero, Real.cos_zero]; exact Ne.symm hA

/-- Strict Cauchy--Schwarz bound for `mellinGaussSin`: for `k > -1` and `m ≠ 0`,
`mellinGaussSin k m ^ 2 < (2 / Γ((k + 1) / 2)) * ∫ z in (0, ∞), exp(-z²) z^k sin²(m log z)`. -/
theorem mellinGaussSin_sq_lt_integral_sin_sq {k : ℝ} (hk : -1 < k) {m : ℝ} (hm : m ≠ 0) :
    mellinGaussSin k m ^ 2 <
      (2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z) ^ 2 := by
  rw [mellinGaussSin_apply]
  refine sq_mellinGauss_lt_integral_sq_of_exists_ne hk
    (Real.continuous_sin.comp_continuousOn
      (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hz ↦ ne_of_gt hz)))
    (fun _ _ ↦ Real.abs_sin_le_one _) ?_
  set B := (2 / Real.Gamma ((k + 1) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z)
  by_cases hB : B = 0
  · refine ⟨Real.exp (Real.pi / (2 * m)), Real.exp_pos _, ?_⟩
    have harg : m * Real.log (Real.exp (Real.pi / (2 * m))) = Real.pi / 2 := by
      rw [Real.log_exp]; field_simp [hm]
    rw [harg, Real.sin_pi_div_two, hB]; norm_num
  · refine ⟨1, one_pos, ?_⟩
    rw [Real.log_one, mul_zero, Real.sin_zero]; exact Ne.symm hB

/-- For `k > -1` and `m ≠ 0`, `mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 < 1`. -/
theorem mellinGauss_sq_add_sq_lt_one {k : ℝ} (hk : -1 < k) {m : ℝ} (hm : m ≠ 0) :
    mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 < 1 := by
  have hcos := mellinGaussCos_sq_lt_integral_cos_sq hk hm
  have hsin := mellinGaussSin_sq_lt_integral_sin_sq hk hm
  have hint_cos2 : IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z) ^ 2) (Set.Ioi 0) :=
    integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := 1) hk
      ((Real.continuous_cos.comp_continuousOn
        (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hz ↦ ne_of_gt hz))).pow 2)
      fun z _ ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one (m * Real.log z)
  have hint_sin2 : IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z) ^ 2) (Set.Ioi 0) :=
    integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := 1) hk
      ((Real.continuous_sin.comp_continuousOn
        (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hz ↦ ne_of_gt hz))).pow 2)
      fun z _ ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one (m * Real.log z)
  have hsum :
      (2 / Real.Gamma ((k + 1) / 2)) *
          (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z) ^ 2) +
        (2 / Real.Gamma ((k + 1) / 2)) *
          (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z) ^ 2) =
        1 := by
    rw [← mul_add, ← MeasureTheory.integral_add hint_cos2 hint_sin2]
    have hcongr :
        (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z) ^ 2 +
              Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z) ^ 2) =
          ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      calc Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log z) ^ 2 +
            Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log z) ^ 2
          = Real.exp (-z ^ 2) * z ^ k *
              (Real.cos (m * Real.log z) ^ 2 + Real.sin (m * Real.log z) ^ 2) := by ring
        _ = Real.exp (-z ^ 2) * z ^ k := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hcongr, integral_exp_neg_sq_mul_rpow hk]
    have hgam : Real.Gamma ((k + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hgam]
  linarith

/-- Strict unit-annulus membership: for `k > -1` and `m ≠ 0`,
`mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 ∈ Set.Ioo 0 1`. -/
theorem mellinGauss_sq_add_sq_mem_Ioo {k : ℝ} (hk : -1 < k) {m : ℝ} (hm : m ≠ 0) :
    mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mellinGauss_sq_add_sq_pos hk m, mellinGauss_sq_add_sq_lt_one hk hm⟩

/-- For `k > -1` and `m ≠ 0`, `mellinGaussCos k m ∈ Set.Ioo (-1) 1`. -/
theorem mellinGaussCos_mem_Ioo {k : ℝ} (hk : -1 < k) {m : ℝ} (hm : m ≠ 0) :
    mellinGaussCos k m ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hlt : mellinGaussCos k m ^ 2 < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) (mellinGauss_sq_add_sq_lt_one hk hm)
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `k > -1` and every `m : ℝ`, `mellinGaussSin k m ∈ Set.Ioo (-1) 1`. -/
theorem mellinGaussSin_mem_Ioo {k : ℝ} (hk : -1 < k) (m : ℝ) :
    mellinGaussSin k m ∈ Set.Ioo (-1 : ℝ) 1 := by
  by_cases hm : m = 0
  · subst hm; rw [mellinGaussSin_zero]; exact ⟨by norm_num, by norm_num⟩
  · have hlt : mellinGaussSin k m ^ 2 < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) (mellinGauss_sq_add_sq_lt_one hk hm)
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### High-frequency Riemann--Lebesgue decay, IVT surjectivity, and shifted-log asymptotics -/

private lemma abs_intervalIntegral_log_osc_le (k : ℝ) {δ B m : ℝ}
    (hδ : 0 < δ) (hδB : δ ≤ B)
    {osc prim : ℝ → ℝ} (hosc_cont : Continuous osc) (hprim_cont : Continuous prim)
    (hprim_deriv : ∀ x : ℝ, HasDerivAt prim (osc (m * x)) x)
    (hprim_bound : ∀ x : ℝ, |prim x| ≤ m⁻¹) :
    |∫ z in δ..B, Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log z)| ≤
      (|Real.exp (-Real.exp (2 * Real.log B) + (k + 1) * Real.log B)| +
        |Real.exp (-Real.exp (2 * Real.log δ) + (k + 1) * Real.log δ)| +
        ∫ x in Real.log δ..Real.log B,
          |(-2 * Real.exp (2 * x) + (k + 1)) *
            Real.exp (-Real.exp (2 * x) + (k + 1) * x)|) / m := by
  set a := Real.log δ
  set b := Real.log B
  have hab : a ≤ b := Real.log_le_log hδ hδB
  let F : ℝ → ℝ := fun x ↦ Real.exp (-Real.exp (2 * x) + (k + 1) * x)
  let F' : ℝ → ℝ := fun x ↦ (-2 * Real.exp (2 * x) + (k + 1)) * F x
  let g : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log z)
  have hg_cont : ContinuousOn g (Real.exp '' Set.uIcc a b) := by
    refine ((Real.continuous_exp.comp (continuous_pow 2).neg).continuousOn.mul ?_).mul ?_
    · refine ContinuousOn.rpow_const continuousOn_id fun _ hz ↦ Or.inl ?_
      rcases hz with ⟨x, -, rfl⟩; exact (Real.exp_pos x).ne'
    · refine hosc_cont.comp_continuousOn (continuousOn_const.mul (Real.continuousOn_log.mono ?_))
      intro _ hz; rcases hz with ⟨x, -, rfl⟩; exact (Real.exp_pos x).ne'
  have hsub : (∫ z in δ..B, g z) = ∫ x in a..b, F x * osc (m * x) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
      (f := Real.exp) (f' := Real.exp) (g := g)
      (fun x _ ↦ Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hg_cont
    rw [Real.exp_log hδ, Real.exp_log (hδ.trans_le hδB)] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply, g, F]
    have h2 : -(Real.exp x) ^ 2 = -Real.exp (2 * x) := by rw [sq, ← Real.exp_add]; ring_nf
    have hk_exp : (Real.exp x) ^ k = Real.exp (k * x) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm]
    rw [Real.log_exp, h2, hk_exp]
    calc Real.exp (-Real.exp (2 * x)) * Real.exp (k * x) * osc (m * x) * Real.exp x
        = (Real.exp (-Real.exp (2 * x)) * Real.exp (k * x) * Real.exp x) * osc (m * x) := by ring
      _ = Real.exp (-Real.exp (2 * x) + (k + 1) * x) * osc (m * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp (2 * t) + (k + 1) * t)
        (-2 * Real.exp (2 * x) + (k + 1)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (k + 1) * t) (k + 1) x := by
        simpa using (hasDerivAt_id x).const_mul (k + 1)
      convert h1.exp.neg.add hlin using 1; ring
    convert h2.exp using 1; dsimp only [F', F]; ring
  have hF'_cont : Continuous F' :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      continuous_const).mul
      (Real.continuous_exp.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.add
          (continuous_const.mul continuous_id)))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) (u := F) (v := prim) (u' := F') (v' := fun x ↦ osc (m * x))
    (fun x _ ↦ hF_deriv x) (fun x _ ↦ hprim_deriv x)
    (hF'_cont.intervalIntegrable a b)
    ((hosc_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
  have hint_le : |∫ x in a..b, F' x * prim x| ≤ (∫ x in a..b, |F' x|) * m⁻¹ := by
    calc |∫ x in a..b, F' x * prim x|
        = ‖∫ x in a..b, F' x * prim x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in a..b, ‖F' x * prim x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ x in a..b, |F' x| * m⁻¹ := by
          refine intervalIntegral.integral_mono_on hab
            ((hF'_cont.mul hprim_cont).norm.intervalIntegrable a b)
            ((hF'_cont.abs.mul continuous_const).intervalIntegrable a b) fun x _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hprim_bound x) (abs_nonneg _)
      _ = (∫ x in a..b, |F' x|) * m⁻¹ := intervalIntegral.integral_mul_const _ _
  have hfb : |F b * prim b| ≤ |F b| * m⁻¹ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hprim_bound b) (abs_nonneg _)
  have hfa : |F a * prim a| ≤ |F a| * m⁻¹ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hprim_bound a) (abs_nonneg _)
  rw [hsub, hibp]
  calc |F b * prim b - F a * prim a - ∫ x in a..b, F' x * prim x|
      ≤ |F b * prim b - F a * prim a| + |∫ x in a..b, F' x * prim x| := abs_sub _ _
    _ ≤ (|F b * prim b| + |F a * prim a|) + (∫ x in a..b, |F' x|) * m⁻¹ :=
        add_le_add (abs_sub _ _) hint_le
    _ ≤ (|F b| * m⁻¹ + |F a| * m⁻¹) + (∫ x in a..b, |F' x|) * m⁻¹ := by gcongr
    _ = (|F b| + |F a| + ∫ x in a..b, |F' x|) / m := by rw [div_eq_mul_inv]; ring

private lemma tendsto_exhaustion_tail_zero {k : ℝ} (hk : -1 < k) :
    Tendsto
      (fun N : ℕ ↦
        (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k) -
          ∫ z in Set.Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 2), Real.exp (-z ^ 2) * z ^ k)
      atTop (𝓝 0) := by
  let w : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2) * z ^ k
  have hw : IntegrableOn w (Set.Ioi 0) := integrableOn_exp_neg_sq_mul_rpow hk
  have htend :
      Tendsto
        (fun N : ℕ ↦
          ∫ z in Set.Ioi (0 : ℝ),
            (Set.Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 2)).indicator w z)
        atTop (𝓝 (∫ z in Set.Ioi (0 : ℝ), w z)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence w
      (Eventually.of_forall fun _ ↦ hw.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun N ↦ ?_) hw ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hw0 : 0 ≤ w z := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hz.le _)
      by_cases hzS : z ∈ Set.Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 2)
      · rw [Set.indicator_of_mem hzS, Real.norm_eq_abs, abs_of_nonneg hw0]
      · rw [Set.indicator_of_notMem hzS, norm_zero]; exact hw0
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (z⁻¹)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt z
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with N hN
      have hN₁' : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hN
      have hN₂' : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hN
      have hleft : 1 / ((N : ℝ) + 1) < z := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (N₁ : ℝ) * z := (inv_lt_iff_one_lt_mul₀ hz).mp hN₁
        nlinarith
      have hz_mem : z ∈ Set.Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 2) := ⟨hleft, by linarith⟩
      exact (Set.indicator_of_mem hz_mem w).symm
  have hsub := (tendsto_const_nhds (x := ∫ z in Set.Ioi (0 : ℝ), w z)).sub htend
  rw [sub_self] at hsub
  refine hsub.congr fun N ↦ ?_
  have hsub_set : Set.Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 2) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hz ↦ lt_trans (by positivity) hz.1
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_set]

private lemma tendsto_mellinGauss_osc_atTop {k : ℝ} (hk : -1 < k) {osc : ℝ → ℝ}
    (hosc_cont : Continuous osc) (hosc_le : ∀ θ : ℝ, |osc θ| ≤ 1)
    (hprim : ∀ m > (0 : ℝ), ∃ prim : ℝ → ℝ, Continuous prim ∧
      (∀ x : ℝ, HasDerivAt prim (osc (m * x)) x) ∧ ∀ x : ℝ, |prim x| ≤ m⁻¹) :
    Tendsto
      (fun m : ℝ ↦
        (2 / Real.Gamma ((k + 1) / 2)) *
          ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log z))
      atTop (𝓝 0) := by
  have hlim_raw :
      Tendsto
        (fun m : ℝ ↦ ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log z))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let w : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2) * z ^ k
    have hw : IntegrableOn w (Set.Ioi 0) := integrableOn_exp_neg_sq_mul_rpow hk
    have htail_ev := (Metric.tendsto_nhds.mp (tendsto_exhaustion_tail_zero hk))
      (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at htail_ev
    obtain ⟨N, hN⟩ := htail_ev
    set δ : ℝ := 1 / ((N : ℝ) + 1)
    set B : ℝ := (N : ℝ) + 2
    have hδ_pos : 0 < δ := by positivity
    have hδB : δ ≤ B :=
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)).trans
        (by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) N])
    have hsub_set : Set.Ioc δ B ⊆ Set.Ioi (0 : ℝ) := fun _ hz ↦ hδ_pos.trans hz.1
    have htail_lt : (∫ z in Set.Ioi (0 : ℝ), w z) - (∫ z in Set.Ioc δ B, w z) < ε / 2 := by
      have hN0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero] at hN0
      exact (le_abs_self _).trans_lt hN0
    set C : ℝ :=
      |Real.exp (-Real.exp (2 * Real.log B) + (k + 1) * Real.log B)| +
        |Real.exp (-Real.exp (2 * Real.log δ) + (k + 1) * Real.log δ)| +
        ∫ x in Real.log δ..Real.log B,
          |(-2 * Real.exp (2 * x) + (k + 1)) *
            Real.exp (-Real.exp (2 * x) + (k + 1) * x)|
    have hmid_tend : Tendsto (fun m : ℝ ↦ C / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Metric.tendsto_nhds.mp hmid_tend) (ε / 2) (half_pos hε)] with m hm hmid
    rw [Real.dist_eq, sub_zero]
    let fm : ℝ → ℝ := fun z ↦ w z * osc (m * Real.log z)
    set μ := volume.restrict (Set.Ioi (0 : ℝ))
    have hfm_int : Integrable fm μ := integrableOn_mellinGauss_osc hk hosc_cont hosc_le m
    have hw_int : Integrable w μ := hw
    have hsplit_fm :
        (∫ z, fm z ∂μ) = (∫ z in Set.Ioc δ B, fm z ∂μ) + (∫ z in (Set.Ioc δ B)ᶜ, fm z ∂μ) :=
      (MeasureTheory.integral_add_compl measurableSet_Ioc hfm_int).symm
    have hsplit_w :
        (∫ z, w z ∂μ) = (∫ z in Set.Ioc δ B, w z ∂μ) + (∫ z in (Set.Ioc δ B)ᶜ, w z ∂μ) :=
      (MeasureTheory.integral_add_compl measurableSet_Ioc hw_int).symm
    have hrestr : μ.restrict (Set.Ioc δ B) = volume.restrict (Set.Ioc δ B) := by
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub_set]
    have hcompl_le : |∫ z in (Set.Ioc δ B)ᶜ, fm z ∂μ| < ε / 2 := by
      calc |∫ z in (Set.Ioc δ B)ᶜ, fm z ∂μ|
          = ‖∫ z in (Set.Ioc δ B)ᶜ, fm z ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in (Set.Ioc δ B)ᶜ, ‖fm z‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ z in (Set.Ioc δ B)ᶜ, w z ∂μ := by
            refine MeasureTheory.integral_mono_ae hfm_int.restrict.norm hw_int.restrict ?_
            refine ae_restrict_of_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
            have hw0 : 0 ≤ w z := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hz.le _)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
            exact mul_le_of_le_one_right hw0 (hosc_le _)
        _ = (∫ z in Set.Ioi (0 : ℝ), w z) - (∫ z in Set.Ioc δ B, w z) := by
            have h1 : ∫ z in Set.Ioc δ B, w z ∂μ = ∫ z in Set.Ioc δ B, w z := by rw [hrestr]
            linarith [hsplit_w, h1]
        _ < ε / 2 := htail_lt
    obtain ⟨prim, hprim_c, hprim_d, hprim_b⟩ := hprim m hm
    have hmid_le : |∫ z in Set.Ioc δ B, fm z ∂μ| < ε / 2 := by
      rw [hrestr, ← intervalIntegral.integral_of_le hδB]
      have hibp_le :=
        abs_intervalIntegral_log_osc_le k hδ_pos hδB hosc_cont hprim_c hprim_d hprim_b
      rw [Real.dist_eq, sub_zero] at hmid
      exact hibp_le.trans_lt ((le_abs_self _).trans_lt hmid)
    calc |∫ z, fm z ∂μ|
        = |(∫ z in Set.Ioc δ B, fm z ∂μ) + (∫ z in (Set.Ioc δ B)ᶜ, fm z ∂μ)| := by rw [hsplit_fm]
      _ ≤ |∫ z in Set.Ioc δ B, fm z ∂μ| + |∫ z in (Set.Ioc δ B)ᶜ, fm z ∂μ| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hmid_le hcompl_le
      _ = ε := add_halves ε
  have hmul := hlim_raw.const_mul (2 / Real.Gamma ((k + 1) / 2))
  rwa [mul_zero] at hmul

/-- **Riemann--Lebesgue high-frequency decay** for `mellinGaussCos`: for `k > -1`,
`mellinGaussCos k m → 0` as `m → ∞`. -/
theorem tendsto_mellinGaussCos_atTop {k : ℝ} (hk : -1 < k) :
    Tendsto (mellinGaussCos k) atTop (𝓝 0) := by
  rw [mellinGaussCos_def]
  refine tendsto_mellinGauss_osc_atTop hk Real.continuous_cos Real.abs_cos_le_one fun m hm ↦ ?_
  refine ⟨fun x ↦ Real.sin (m * x) / m,
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const m,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ m * t) m x := by
      simpa using (hasDerivAt_id x).const_mul m
    convert h1.sin.div_const m using 1; field_simp [hm.ne']
  · rw [abs_div, abs_of_pos hm, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hm.le) (Real.abs_sin_le_one _)

/-- **Riemann--Lebesgue high-frequency decay** for `mellinGaussSin`: for `k > -1`,
`mellinGaussSin k m → 0` as `m → ∞`. -/
theorem tendsto_mellinGaussSin_atTop {k : ℝ} (hk : -1 < k) :
    Tendsto (mellinGaussSin k) atTop (𝓝 0) := by
  rw [mellinGaussSin_def]
  refine tendsto_mellinGauss_osc_atTop hk Real.continuous_sin Real.abs_sin_le_one fun m hm ↦ ?_
  refine ⟨fun x ↦ -Real.cos (m * x) / m,
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg).div_const m,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ m * t) m x := by
      simpa using (hasDerivAt_id x).const_mul m
    convert h1.cos.neg.div_const m using 1; field_simp [hm.ne']
  · rw [abs_div, abs_neg, abs_of_pos hm, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hm.le) (Real.abs_cos_le_one _)

/-- **Intermediate-value surjectivity** of the normalized Mellin--Gaussian modulus onto `(0, 1)`:
for `k > -1` and `γ ∈ Set.Ioo 0 1`, there exists `m > 0` such that
`√(mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2) = γ`. -/
theorem exists_pos_mellinGauss_sqrt_eq {k : ℝ} (hk : -1 < k) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m > 0, √(mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2) = γ := by
  let ρ : ℝ → ℝ := fun m ↦ √(mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2)
  have hρ_cont : Continuous ρ :=
    Real.continuous_sqrt.comp
      (((continuous_mellinGaussCos hk).pow 2).add ((continuous_mellinGaussSin hk).pow 2))
  have hρ0 : ρ 0 = 1 := by
    dsimp only [ρ]; rw [mellinGaussCos_zero hk, mellinGaussSin_zero]; norm_num
  have hρ_top : Tendsto ρ atTop (𝓝 0) := by
    have hsq : Tendsto (fun m ↦ mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2) atTop (𝓝 0) := by
      have h := ((tendsto_mellinGaussCos_atTop hk).pow 2).add
        ((tendsto_mellinGaussSin_atTop hk).pow 2)
      norm_num at h; exact h
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hsq
  have hev := (tendsto_order.mp hρ_top).2 γ hγ.1
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let M : ℝ := max M₀ 1
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_right M₀ 1)
  have hmem : γ ∈ Set.Icc (ρ M) (ρ 0) := ⟨(hM₀ M (le_max_left M₀ 1)).le, hρ0 ▸ hγ.2.le⟩
  obtain ⟨m, hmIcc, hm_eq⟩ := intermediate_value_Icc' hM_nonneg hρ_cont.continuousOn hmem
  have hm_ne : m ≠ 0 := by rintro rfl; linarith [hγ.2]
  exact ⟨m, lt_of_le_of_ne hmIcc.1 (Ne.symm hm_ne), hm_eq⟩

/-- Squared-modulus form of `exists_pos_mellinGauss_sqrt_eq`: for `k > -1` and `γ ∈ Set.Ioo 0 1`,
there exists `m > 0` such that `mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 = γ ^ 2`. -/
theorem exists_pos_mellinGauss_sq_eq {k : ℝ} (hk : -1 < k) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m > 0, mellinGaussCos k m ^ 2 + mellinGaussSin k m ^ 2 = γ ^ 2 := by
  obtain ⟨m, hm, hsqrt⟩ := exists_pos_mellinGauss_sqrt_eq hk hγ
  exact ⟨m, hm, by rw [← hsqrt, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]⟩

private lemma tendsto_integral_osc_log_add_inv_sqrt {k : ℝ} (hk : -1 < k) {osc : ℝ → ℝ}
    (hosc_cont : Continuous osc) (hosc_le : ∀ θ : ℝ, |osc θ| ≤ 1) (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (2 / Real.Gamma ((k + 1) / 2)) *
          ∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log (z + (√(4 * t))⁻¹)))
      atTop
      (𝓝 ((2 / Real.Gamma ((k + 1) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log z))) := by
  refine Tendsto.const_mul _ ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k) ?_ ?_ (integrableOn_exp_neg_sq_mul_rpow hk) ?_
  · refine (eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_
    refine (integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := 1) hk ?_
      fun _ _ ↦ hosc_le _).aestronglyMeasurable
    refine hosc_cont.comp_continuousOn (continuousOn_const.mul ?_)
    exact (continuousOn_id.add continuousOn_const).log fun _ (hz : 0 < _) ↦
      (add_pos_of_pos_of_nonneg hz (inv_nonneg.mpr (Real.sqrt_nonneg _))).ne'
  · refine Eventually.of_forall fun _ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    have hw0 : 0 ≤ Real.exp (-z ^ 2) * z ^ k :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hz.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    exact mul_le_of_le_one_right hw0 (hosc_le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    have hinv : Tendsto (fun t : ℝ ↦ (√(4 * t))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_id))
    have hadd : Tendsto (fun t : ℝ ↦ z + (√(4 * t))⁻¹) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.add hinv
    exact tendsto_const_nhds.mul
      ((hosc_cont.tendsto _).comp
        (tendsto_const_nhds.mul ((Real.continuousAt_log hz.ne').tendsto.comp hadd)))

/-- Dominated-convergence limit for the shifted cosine Mellin--Gaussian coefficient as `t → ∞`. -/
theorem tendsto_integral_cos_log_add_inv_sqrt_mellinGaussCos {k : ℝ} (hk : -1 < k) (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (2 / Real.Gamma ((k + 1) / 2)) *
          ∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log (z + (√(4 * t))⁻¹)))
      atTop (𝓝 (mellinGaussCos k m)) := by
  rw [mellinGaussCos_apply]
  exact tendsto_integral_osc_log_add_inv_sqrt hk Real.continuous_cos Real.abs_cos_le_one m

/-- Dominated-convergence limit for the shifted sine Mellin--Gaussian coefficient as `t → ∞`. -/
theorem tendsto_integral_sin_log_add_inv_sqrt_mellinGaussSin {k : ℝ} (hk : -1 < k) (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (2 / Real.Gamma ((k + 1) / 2)) *
          ∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log (z + (√(4 * t))⁻¹)))
      atTop (𝓝 (mellinGaussSin k m)) := by
  rw [mellinGaussSin_apply]
  exact tendsto_integral_osc_log_add_inv_sqrt hk Real.continuous_sin Real.abs_sin_le_one m

private lemma shifted_log_integrableOn {k : ℝ} (hk : -1 < k) {osc : ℝ → ℝ}
    (hosc_cont : Continuous osc) (hosc_le : ∀ θ : ℝ, |osc θ| ≤ 1) (m : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log (z + (√(4 * t))⁻¹)))
      (Set.Ioi 0) :=
  have hs_pos : 0 < √(4 * t) := Real.sqrt_pos.mpr (by positivity)
  integrableOn_exp_neg_sq_mul_rpow_mul_of_bound (B := 1) hk
    (hosc_cont.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_id.add continuousOn_const).log fun _ (hz : 0 < _) ↦
        (add_pos hz (inv_pos.mpr hs_pos)).ne')))
    fun _ _ ↦ hosc_le _

private lemma tendsto_shifted_log_coeff_err {k : ℝ} (hk : -1 < k) (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |(2 / Real.Gamma ((k + 1) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log (z + (√(4 * t))⁻¹))) -
          mellinGaussCos k m| +
        |(2 / Real.Gamma ((k + 1) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log (z + (√(4 * t))⁻¹))) -
          mellinGaussSin k m|)
      atTop (𝓝 0) := by
  have hcCos := ((tendsto_integral_cos_log_add_inv_sqrt_mellinGaussCos hk m).sub_const
    (mellinGaussCos k m)).abs
  have hcSin := ((tendsto_integral_sin_log_add_inv_sqrt_mellinGaussSin hk m).sub_const
    (mellinGaussSin k m)).abs
  rw [sub_self, abs_zero] at hcCos hcSin
  have h := hcCos.add hcSin; rwa [add_zero] at h

private lemma tendsto_abs_integral_shifted_log_lincomb {k : ℝ} (hk : -1 < k) (m : ℝ)
    {osc s₁ s₂ : ℝ → ℝ} (hs₁ : ∀ t, |s₁ t| ≤ 1) (hs₂ : ∀ t, |s₂ t| ≤ 1)
    (hadd : ∀ θ₁ θ₂, osc (m * (θ₁ + θ₂)) = Real.cos (m * θ₂) * s₁ θ₁ + Real.sin (m * θ₂) * s₂ θ₁) :
    Tendsto
      (fun t : ℝ ↦
        |(2 / Real.Gamma ((k + 1) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log (√(4 * t) * z + 1))) -
          (mellinGaussCos k m * s₁ (Real.log √(4 * t)) +
            mellinGaussSin k m * s₂ (Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_shifted_log_coeff_err hk m) (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs_pos : 0 < √(4 * t) := Real.sqrt_pos.mpr (by positivity)
  have hint_c := shifted_log_integrableOn hk Real.continuous_cos Real.abs_cos_le_one m ht
  have hint_s := shifted_log_integrableOn hk Real.continuous_sin Real.abs_sin_le_one m ht
  set cCos := (2 / Real.Gamma ((k + 1) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log (z + (√(4 * t))⁻¹))
  set cSin := (2 / Real.Gamma ((k + 1) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log (z + (√(4 * t))⁻¹))
  set θ := Real.log √(4 * t)
  have hexpand :
      (2 / Real.Gamma ((k + 1) / 2)) *
          (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log (√(4 * t) * z + 1))) =
        cCos * s₁ θ + cSin * s₂ θ := by
    have hcongr :
        (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ k * osc (m * Real.log (√(4 * t) * z + 1))) =
          ∫ z in Set.Ioi (0 : ℝ),
            ((Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log (z + (√(4 * t))⁻¹))) * s₁ θ +
              (Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log (z + (√(4 * t))⁻¹))) * s₂ θ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have hfac : √(4 * t) * z + 1 = √(4 * t) * (z + (√(4 * t))⁻¹) := by
        rw [mul_add, mul_inv_cancel₀ hs_pos.ne']
      rw [hfac, Real.log_mul hs_pos.ne' (add_pos hz (inv_pos.mpr hs_pos)).ne', hadd]
      dsimp only [θ]; ring
    rw [hcongr, MeasureTheory.integral_add (hint_c.mul_const _) (hint_s.mul_const _),
      MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
    dsimp only [cCos, cSin]; ring
  rw [hexpand]
  calc |cCos * s₁ θ + cSin * s₂ θ - (mellinGaussCos k m * s₁ θ + mellinGaussSin k m * s₂ θ)|
      = |(cCos - mellinGaussCos k m) * s₁ θ + (cSin - mellinGaussSin k m) * s₂ θ| := by ring_nf
    _ ≤ |(cCos - mellinGaussCos k m) * s₁ θ| + |(cSin - mellinGaussSin k m) * s₂ θ| :=
        abs_add_le _ _
    _ ≤ |cCos - mellinGaussCos k m| + |cSin - mellinGaussSin k m| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hs₁ θ))
          (mul_le_of_le_one_right (abs_nonneg _) (hs₂ θ))

/-- **Shifted logarithmic sine integral asymptotic**: for `k > -1` and `m : ℝ`, the normalized
Gaussian moment of `sin(m log(√(4t) z + 1))` is asymptotic as `t → ∞` to
`mellinGaussCos k m * sin(m log √(4t)) + mellinGaussSin k m * cos(m log √(4t))`. -/
theorem tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinGauss {k : ℝ} (hk : -1 < k) (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |(2 / Real.Gamma ((k + 1) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ k * Real.sin (m * Real.log (√(4 * t) * z + 1))) -
          (mellinGaussCos k m * Real.sin (m * Real.log √(4 * t)) +
            mellinGaussSin k m * Real.cos (m * Real.log √(4 * t)))|)
      atTop (𝓝 0) :=
  tendsto_abs_integral_shifted_log_lincomb hk m
    (s₁ := fun θ ↦ Real.sin (m * θ)) (s₂ := fun θ ↦ Real.cos (m * θ))
    (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
    (fun θ₁ θ₂ ↦ by rw [mul_add, Real.sin_add]; ring)

/-- **Shifted logarithmic cosine integral asymptotic**: for `k > -1` and `m : ℝ`, the normalized
Gaussian moment of `cos(m log(√(4t) z + 1))` is asymptotic as `t → ∞` to
`mellinGaussCos k m * cos(m log √(4t)) - mellinGaussSin k m * sin(m log √(4t))`. -/
theorem tendsto_abs_integral_cos_log_sqrt_four_mul_sub_mellinGauss {k : ℝ} (hk : -1 < k) (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |(2 / Real.Gamma ((k + 1) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ k * Real.cos (m * Real.log (√(4 * t) * z + 1))) -
          (mellinGaussCos k m * Real.cos (m * Real.log √(4 * t)) -
            mellinGaussSin k m * Real.sin (m * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  have h := tendsto_abs_integral_shifted_log_lincomb hk m (osc := Real.cos)
    (s₁ := fun θ ↦ Real.cos (m * θ)) (s₂ := fun θ ↦ -Real.sin (m * θ))
    (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _)
    (fun θ₁ θ₂ ↦ by rw [mul_add, Real.cos_add]; ring)
  refine h.congr fun t ↦ ?_
  congr 1
  ring

/-! ### Part 2: Euclidean dimensional specializations on `E` -/

private lemma neg_one_lt_natCast (n : ℕ) : (-1 : ℝ) < (n : ℝ) := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma setIntegral_exp_neg_sq_mul_pow_eq_rpow (n : ℕ) (f : ℝ → ℝ) :
    (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ n * f z) =
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (n : ℝ) * f z :=
  setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [Real.rpow_natCast]

section Dimensional

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gamma-function normalization of the unit-ball volume in `E`:
`volume.real (Metric.ball 0 1) / π ^ (finrank ℝ E / 2) = (Γ(finrank ℝ E / 2 + 1))⁻¹`. -/
theorem volume_unitBall_div_pi_rpow :
    volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) =
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1))⁻¹ := by
  have hgauss : ∫ x : E, Real.exp (-‖x‖ ^ (2 : ℝ)) =
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    simpa [Real.rpow_two] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) one_pos
  have hvol := MeasureTheory.measure_unitBall_eq_integral_div_gamma (volume : Measure E) two_pos
  have hgam : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [hgauss] at hvol
  have hreal : volume.real (Metric.ball (0 : E) 1) =
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  rw [hreal]; field_simp [hgam.ne']

/-- Volume-Gamma bridge for exponent `n + 1`:
`2 * volume.real (Metric.ball 0 1) / π ^ (n / 2) = 2 / Γ((n + 2) / 2)`. -/
theorem two_mul_volume_unitBall_div_pi_rpow :
    2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) =
      2 / Real.Gamma (((Module.finrank ℝ E : ℝ) + 2) / 2) := by
  have harg : (Module.finrank ℝ E : ℝ) / 2 + 1 = ((Module.finrank ℝ E : ℝ) + 2) / 2 := by ring
  rw [mul_div_assoc, volume_unitBall_div_pi_rpow E, harg, ← div_eq_mul_inv]

/-- Volume-Gamma bridge for exponent `n - 1` on a nontrivial space `E`:
`n * volume.real (Metric.ball 0 1) / π ^ (n / 2) = 2 / Γ(n / 2)`. -/
theorem finrank_mul_volume_unitBall_div_pi_rpow [Nontrivial E] :
    (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
        Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) =
      2 / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hgam_ne : Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [mul_div_assoc, volume_unitBall_div_pi_rpow E, Real.Gamma_add_one (by positivity)]
  field_simp [hn_pos.ne', hgam_ne]

/-- Dimensional cosine Mellin--Gaussian integral `A(m)` on `E` with radial power `z ^ (n + 1)`:
`(2 ω_n / π^(n / 2)) * ∫ z in (0, ∞), exp(-z²) z^(n + 1) cos(m log z)`. -/
def mellinA (m : ℝ) : ℝ :=
  (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ),
      Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * Real.cos (m * Real.log z)

theorem mellinA_def :
    mellinA E = fun m ↦
      (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * Real.cos (m * Real.log z) := by
  ext m; rw [mellinA]

@[simp, grind =]
theorem mellinA_apply (m : ℝ) :
    mellinA E m =
      (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * Real.cos (m * Real.log z) := by
  rw [mellinA]

/-- Dimensional sine Mellin--Gaussian integral `B(m)` on `E` with radial power `z ^ (n + 1)`:
`(2 ω_n / π^(n / 2)) * ∫ z in (0, ∞), exp(-z²) z^(n + 1) sin(m log z)`. -/
def mellinB (m : ℝ) : ℝ :=
  (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ),
      Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * Real.sin (m * Real.log z)

theorem mellinB_def :
    mellinB E = fun m ↦
      (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * Real.sin (m * Real.log z) := by
  ext m; rw [mellinB]

@[simp, grind =]
theorem mellinB_apply (m : ℝ) :
    mellinB E m =
      (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * Real.sin (m * Real.log z) := by
  rw [mellinB]

/-- Dimensional cosine Mellin--Gaussian integral `\tilde{A}(m)` on `E` with radial power
`z ^ (n - 1)`: `(n ω_n / π^(n / 2)) * ∫ z in (0, ∞), exp(-z²) z^(n - 1) cos(m log z)`. -/
def mellinTildeA (m : ℝ) : ℝ :=
  ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ),
      Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * Real.cos (m * Real.log z)

theorem mellinTildeA_def :
    mellinTildeA E = fun m ↦
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
          Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * Real.cos (m * Real.log z) := by
  ext m; rw [mellinTildeA]

@[simp, grind =]
theorem mellinTildeA_apply (m : ℝ) :
    mellinTildeA E m =
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
          Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * Real.cos (m * Real.log z) := by
  rw [mellinTildeA]

/-- Dimensional sine Mellin--Gaussian integral `\tilde{B}(m)` on `E` with radial power
`z ^ (n - 1)`: `(n ω_n / π^(n / 2)) * ∫ z in (0, ∞), exp(-z²) z^(n - 1) sin(m log z)`. -/
def mellinTildeB (m : ℝ) : ℝ :=
  ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
    ∫ z in Set.Ioi (0 : ℝ),
      Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * Real.sin (m * Real.log z)

theorem mellinTildeB_def :
    mellinTildeB E = fun m ↦
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
          Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * Real.sin (m * Real.log z) := by
  ext m; rw [mellinTildeB]

@[simp, grind =]
theorem mellinTildeB_apply (m : ℝ) :
    mellinTildeB E m =
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
          Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * Real.sin (m * Real.log z) := by
  rw [mellinTildeB]

/-- Bridge identifying `mellinA E m` with `mellinGaussCos (finrank ℝ E + 1 : ℕ) m`. -/
theorem mellinA_eq_mellinGaussCos (m : ℝ) :
    mellinA E m = mellinGaussCos ((Module.finrank ℝ E + 1 : ℕ) : ℝ) m := by
  rw [mellinA_apply, mellinGaussCos_apply, two_mul_volume_unitBall_div_pi_rpow E,
    setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 2; push_cast; ring

/-- Bridge identifying `mellinB E m` with `mellinGaussSin (finrank ℝ E + 1 : ℕ) m`. -/
theorem mellinB_eq_mellinGaussSin (m : ℝ) :
    mellinB E m = mellinGaussSin ((Module.finrank ℝ E + 1 : ℕ) : ℝ) m := by
  rw [mellinB_apply, mellinGaussSin_apply, two_mul_volume_unitBall_div_pi_rpow E,
    setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 2; push_cast; ring

/-- Bridge identifying `mellinTildeA E m` with `mellinGaussCos (finrank ℝ E - 1 : ℕ) m` on a
nontrivial space `E`. -/
theorem mellinTildeA_eq_mellinGaussCos [Nontrivial E] (m : ℝ) :
    mellinTildeA E m = mellinGaussCos ((Module.finrank ℝ E - 1 : ℕ) : ℝ) m := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rw [mellinTildeA_apply, mellinGaussCos_apply, finrank_mul_volume_unitBall_div_pi_rpow E,
    setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 2; rw [Nat.cast_sub hn]; push_cast; ring

/-- Bridge identifying `mellinTildeB E m` with `mellinGaussSin (finrank ℝ E - 1 : ℕ) m` on a
nontrivial space `E`. -/
theorem mellinTildeB_eq_mellinGaussSin [Nontrivial E] (m : ℝ) :
    mellinTildeB E m = mellinGaussSin ((Module.finrank ℝ E - 1 : ℕ) : ℝ) m := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rw [mellinTildeB_apply, mellinGaussSin_apply, finrank_mul_volume_unitBall_div_pi_rpow E,
    setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 2; rw [Nat.cast_sub hn]; push_cast; ring

/-- At zero frequency, `mellinA E 0 = 1`. -/
theorem mellinA_zero : mellinA E 0 = 1 := by
  rw [mellinA_eq_mellinGaussCos, mellinGaussCos_zero (neg_one_lt_natCast _)]

/-- At zero frequency, `mellinB E 0 = 0`. -/
theorem mellinB_zero : mellinB E 0 = 0 := by
  rw [mellinB_eq_mellinGaussSin, mellinGaussSin_zero]

/-- Continuity of `mellinA E : ℝ → ℝ`. -/
theorem continuous_mellinA : Continuous (mellinA E) := by
  rw [show mellinA E = mellinGaussCos ((Module.finrank ℝ E + 1 : ℕ) : ℝ) from
    funext (mellinA_eq_mellinGaussCos E)]
  exact continuous_mellinGaussCos (neg_one_lt_natCast _)

/-- Continuity of `mellinB E : ℝ → ℝ`. -/
theorem continuous_mellinB : Continuous (mellinB E) := by
  rw [show mellinB E = mellinGaussSin ((Module.finrank ℝ E + 1 : ℕ) : ℝ) from
    funext (mellinB_eq_mellinGaussSin E)]
  exact continuous_mellinGaussSin (neg_one_lt_natCast _)

/-- For `m ≠ 0`, `mellinA E m ∈ Set.Ioo (-1) 1`. -/
theorem mellinA_mem_Ioo {m : ℝ} (hm : m ≠ 0) : mellinA E m ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mellinA_eq_mellinGaussCos]
  exact mellinGaussCos_mem_Ioo (neg_one_lt_natCast _) hm

/-- For every `m : ℝ`, `mellinB E m ∈ Set.Ioo (-1) 1`. -/
theorem mellinB_mem_Ioo (m : ℝ) : mellinB E m ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mellinB_eq_mellinGaussSin]
  exact mellinGaussSin_mem_Ioo (neg_one_lt_natCast _) m

/-- For every `m : ℝ`, `0 < mellinA E m ^ 2 + mellinB E m ^ 2`. -/
theorem mellinA_sq_add_mellinB_sq_pos (m : ℝ) : 0 < mellinA E m ^ 2 + mellinB E m ^ 2 := by
  rw [mellinA_eq_mellinGaussCos, mellinB_eq_mellinGaussSin]
  exact mellinGauss_sq_add_sq_pos (neg_one_lt_natCast _) m

/-- For `m ≠ 0`, `mellinA E m ^ 2 + mellinB E m ^ 2 < 1`. -/
theorem mellinA_sq_add_mellinB_sq_lt_one {m : ℝ} (hm : m ≠ 0) :
    mellinA E m ^ 2 + mellinB E m ^ 2 < 1 := by
  rw [mellinA_eq_mellinGaussCos, mellinB_eq_mellinGaussSin]
  exact mellinGauss_sq_add_sq_lt_one (neg_one_lt_natCast _) hm

/-- Strict unit-annulus bound for `mellinA` and `mellinB`: for `m > 0`,
`mellinA E m ^ 2 + mellinB E m ^ 2 ∈ Set.Ioo 0 1`. -/
theorem mellinA_sq_add_mellinB_sq_mem_Ioo {m : ℝ} (hm : 0 < m) :
    mellinA E m ^ 2 + mellinB E m ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mellinA_sq_add_mellinB_sq_pos E m, mellinA_sq_add_mellinB_sq_lt_one E hm.ne'⟩

/-- High-frequency decay of `mellinA E`: `mellinA E m → 0` as `m → ∞`. -/
theorem tendsto_mellinA_atTop : Tendsto (mellinA E) atTop (𝓝 0) := by
  rw [show mellinA E = mellinGaussCos ((Module.finrank ℝ E + 1 : ℕ) : ℝ) from
    funext (mellinA_eq_mellinGaussCos E)]
  exact tendsto_mellinGaussCos_atTop (neg_one_lt_natCast _)

/-- High-frequency decay of `mellinB E`: `mellinB E m → 0` as `m → ∞`. -/
theorem tendsto_mellinB_atTop : Tendsto (mellinB E) atTop (𝓝 0) := by
  rw [show mellinB E = mellinGaussSin ((Module.finrank ℝ E + 1 : ℕ) : ℝ) from
    funext (mellinB_eq_mellinGaussSin E)]
  exact tendsto_mellinGaussSin_atTop (neg_one_lt_natCast _)

/-- Both `mellinA E m` and `mellinB E m` converge to `0` as `m → ∞`. -/
theorem lem_m : Tendsto (mellinA E) atTop (𝓝 0) ∧ Tendsto (mellinB E) atTop (𝓝 0) :=
  ⟨tendsto_mellinA_atTop E, tendsto_mellinB_atTop E⟩

/-- Right-hand zero-frequency limit `lim_{m → 0⁺} mellinA E m = 1`. -/
theorem tendsto_mellinA_nhdsWithin_zero_right : Tendsto (mellinA E) (𝓝[>] 0) (𝓝 1) := by
  rw [← mellinA_zero E]
  exact ((continuous_mellinA E).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand zero-frequency limit `lim_{m → 0⁺} mellinB E m = 0`. -/
theorem tendsto_mellinB_nhdsWithin_zero_right : Tendsto (mellinB E) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuous_mellinB E).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [mellinB_zero E] at h

/-- Combined boundary limits of `mellinA E` and `mellinB E` at `∞` and `0⁺`. -/
theorem mellinA_mellinB_limits :
    Tendsto (mellinA E) atTop (𝓝 0) ∧
      Tendsto (mellinB E) atTop (𝓝 0) ∧
      Tendsto (mellinA E) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (mellinB E) (𝓝[>] 0) (𝓝 0) :=
  ⟨tendsto_mellinA_atTop E, tendsto_mellinB_atTop E,
    tendsto_mellinA_nhdsWithin_zero_right E, tendsto_mellinB_nhdsWithin_zero_right E⟩

/-- Intermediate-value existence for `mellinA` and `mellinB`: for `γ ∈ Set.Ioo 0 1`, there exists
`m > 0` such that `√(mellinA E m ^ 2 + mellinB E m ^ 2) = γ`. -/
theorem exists_pos_mellinA_mellinB_sqrt_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m > 0, √(mellinA E m ^ 2 + mellinB E m ^ 2) = γ := by
  obtain ⟨m, hm, hsqrt⟩ := exists_pos_mellinGauss_sqrt_eq (neg_one_lt_natCast _) hγ
  exact ⟨m, hm, by rwa [mellinA_eq_mellinGaussCos, mellinB_eq_mellinGaussSin]⟩

/-- Squared-modulus intermediate-value identity for `mellinA` and `mellinB`: for `γ ∈ Set.Ioo 0 1`,
there exists `m > 0` such that `mellinA E m ^ 2 + mellinB E m ^ 2 = γ ^ 2`. -/
theorem exists_pos_mellinA_mellinB_sq_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m > 0, mellinA E m ^ 2 + mellinB E m ^ 2 = γ ^ 2 := by
  obtain ⟨m, hm, hsq⟩ := exists_pos_mellinGauss_sq_eq (neg_one_lt_natCast _) hγ
  exact ⟨m, hm, by rwa [mellinA_eq_mellinGaussCos, mellinB_eq_mellinGaussSin]⟩

/-- Dominated-convergence limit of the shifted cosine integral on `E` toward `mellinA E m`. -/
theorem tendsto_integral_cos_log_add_inv_sqrt_mellinA (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          ∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
              Real.cos (m * Real.log (z + (√(4 * t))⁻¹)))
      atTop (𝓝 (mellinA E m)) := by
  rw [mellinA_eq_mellinGaussCos]
  refine (tendsto_integral_cos_log_add_inv_sqrt_mellinGaussCos
    (neg_one_lt_natCast (Module.finrank ℝ E + 1)) m).congr fun t ↦ ?_
  rw [two_mul_volume_unitBall_div_pi_rpow E, setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 2; push_cast; ring

/-- Dominated-convergence limit of the shifted sine integral on `E` toward `mellinB E m`. -/
theorem tendsto_integral_sin_log_add_inv_sqrt_mellinB (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          ∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
              Real.sin (m * Real.log (z + (√(4 * t))⁻¹)))
      atTop (𝓝 (mellinB E m)) := by
  rw [mellinB_eq_mellinGaussSin]
  refine (tendsto_integral_sin_log_add_inv_sqrt_mellinGaussSin
    (neg_one_lt_natCast (Module.finrank ℝ E + 1)) m).congr fun t ↦ ?_
  rw [two_mul_volume_unitBall_div_pi_rpow E, setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 2; push_cast; ring

/-- Shifted logarithmic sine integral asymptotic on `E` in terms of `mellinA E m` and
`mellinB E m`. -/
theorem tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinA_mellinB (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |(2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
                Real.sin (m * Real.log (√(4 * t) * z + 1))) -
          (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
            mellinB E m * Real.cos (m * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  refine (tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinGauss
    (neg_one_lt_natCast (Module.finrank ℝ E + 1)) m).congr fun t ↦ ?_
  rw [mellinA_eq_mellinGaussCos, mellinB_eq_mellinGaussSin, two_mul_volume_unitBall_div_pi_rpow E,
    setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 3; congr 1; push_cast; ring

/-- Shifted logarithmic cosine integral asymptotic on `E` in terms of `mellinA E m` and
`mellinB E m`. -/
theorem tendsto_abs_integral_cos_log_sqrt_four_mul_sub_mellinA_mellinB (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |(2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
                Real.cos (m * Real.log (√(4 * t) * z + 1))) -
          (mellinA E m * Real.cos (m * Real.log √(4 * t)) -
            mellinB E m * Real.sin (m * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  refine (tendsto_abs_integral_cos_log_sqrt_four_mul_sub_mellinGauss
    (neg_one_lt_natCast (Module.finrank ℝ E + 1)) m).congr fun t ↦ ?_
  rw [mellinA_eq_mellinGaussCos, mellinB_eq_mellinGaussSin, two_mul_volume_unitBall_div_pi_rpow E,
    setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 3; congr 1; push_cast; ring

/-- On a nontrivial space `E`, `mellinTildeA E 0 = 1`. -/
theorem mellinTildeA_zero [Nontrivial E] : mellinTildeA E 0 = 1 := by
  rw [mellinTildeA_eq_mellinGaussCos, mellinGaussCos_zero (neg_one_lt_natCast _)]

/-- At zero frequency, `mellinTildeB E 0 = 0`. -/
theorem mellinTildeB_zero : mellinTildeB E 0 = 0 := by simp [mellinTildeB_apply]

/-- On a nontrivial space `E`, `mellinTildeA E : ℝ → ℝ` is continuous. -/
theorem continuous_mellinTildeA [Nontrivial E] : Continuous (mellinTildeA E) := by
  rw [show mellinTildeA E = mellinGaussCos ((Module.finrank ℝ E - 1 : ℕ) : ℝ) from
    funext (mellinTildeA_eq_mellinGaussCos E)]
  exact continuous_mellinGaussCos (neg_one_lt_natCast _)

/-- On a nontrivial space `E`, `mellinTildeB E : ℝ → ℝ` is continuous. -/
theorem continuous_mellinTildeB [Nontrivial E] : Continuous (mellinTildeB E) := by
  rw [show mellinTildeB E = mellinGaussSin ((Module.finrank ℝ E - 1 : ℕ) : ℝ) from
    funext (mellinTildeB_eq_mellinGaussSin E)]
  exact continuous_mellinGaussSin (neg_one_lt_natCast _)

/-- On a nontrivial space `E`, for `m ≠ 0`, `mellinTildeA E m ∈ Set.Ioo (-1) 1`. -/
theorem mellinTildeA_mem_Ioo [Nontrivial E] {m : ℝ} (hm : m ≠ 0) :
    mellinTildeA E m ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mellinTildeA_eq_mellinGaussCos]
  exact mellinGaussCos_mem_Ioo (neg_one_lt_natCast _) hm

/-- On a nontrivial space `E`, for every `m : ℝ`, `mellinTildeB E m ∈ Set.Ioo (-1) 1`. -/
theorem mellinTildeB_mem_Ioo [Nontrivial E] (m : ℝ) :
    mellinTildeB E m ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mellinTildeB_eq_mellinGaussSin]
  exact mellinGaussSin_mem_Ioo (neg_one_lt_natCast _) m

/-- On a nontrivial space `E`, for every `m : ℝ`,
`0 < mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2`. -/
theorem mellinTildeA_sq_add_mellinTildeB_sq_pos [Nontrivial E] (m : ℝ) :
    0 < mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2 := by
  rw [mellinTildeA_eq_mellinGaussCos, mellinTildeB_eq_mellinGaussSin]
  exact mellinGauss_sq_add_sq_pos (neg_one_lt_natCast _) m

/-- On a nontrivial space `E`, for `m ≠ 0`,
`mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2 < 1`. -/
theorem mellinTildeA_sq_add_mellinTildeB_sq_lt_one [Nontrivial E] {m : ℝ} (hm : m ≠ 0) :
    mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2 < 1 := by
  rw [mellinTildeA_eq_mellinGaussCos, mellinTildeB_eq_mellinGaussSin]
  exact mellinGauss_sq_add_sq_lt_one (neg_one_lt_natCast _) hm

/-- Strict unit-annulus bound for `mellinTildeA` and `mellinTildeB` on a nontrivial space `E`:
for `m > 0`, `mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2 ∈ Set.Ioo 0 1`. -/
theorem mellinTildeA_sq_add_mellinTildeB_sq_mem_Ioo [Nontrivial E] {m : ℝ} (hm : 0 < m) :
    mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mellinTildeA_sq_add_mellinTildeB_sq_pos E m,
    mellinTildeA_sq_add_mellinTildeB_sq_lt_one E hm.ne'⟩

/-- High-frequency decay of `mellinTildeA E` on a nontrivial space `E`. -/
theorem tendsto_mellinTildeA_atTop [Nontrivial E] : Tendsto (mellinTildeA E) atTop (𝓝 0) := by
  rw [show mellinTildeA E = mellinGaussCos ((Module.finrank ℝ E - 1 : ℕ) : ℝ) from
    funext (mellinTildeA_eq_mellinGaussCos E)]
  exact tendsto_mellinGaussCos_atTop (neg_one_lt_natCast _)

/-- High-frequency decay of `mellinTildeB E` on a nontrivial space `E`. -/
theorem tendsto_mellinTildeB_atTop [Nontrivial E] : Tendsto (mellinTildeB E) atTop (𝓝 0) := by
  rw [show mellinTildeB E = mellinGaussSin ((Module.finrank ℝ E - 1 : ℕ) : ℝ) from
    funext (mellinTildeB_eq_mellinGaussSin E)]
  exact tendsto_mellinGaussSin_atTop (neg_one_lt_natCast _)

/-- Right-hand zero-frequency limit `lim_{m → 0⁺} mellinTildeA E m = 1` on a nontrivial
space `E`. -/
theorem tendsto_mellinTildeA_nhdsWithin_zero_right [Nontrivial E] :
    Tendsto (mellinTildeA E) (𝓝[>] 0) (𝓝 1) := by
  rw [← mellinTildeA_zero E]
  exact ((continuous_mellinTildeA E).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand zero-frequency limit `lim_{m → 0⁺} mellinTildeB E m = 0` on a nontrivial
space `E`. -/
theorem tendsto_mellinTildeB_nhdsWithin_zero_right [Nontrivial E] :
    Tendsto (mellinTildeB E) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuous_mellinTildeB E).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [mellinTildeB_zero E] at h

/-- Intermediate-value existence for `mellinTildeA` and `mellinTildeB` on a nontrivial space `E`:
for `γ ∈ Set.Ioo 0 1`, there exists `m > 0` such that
`√(mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2) = γ`. -/
theorem exists_pos_mellinTildeA_mellinTildeB_sqrt_eq [Nontrivial E] {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m > 0, √(mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2) = γ := by
  obtain ⟨m, hm, hsqrt⟩ := exists_pos_mellinGauss_sqrt_eq (neg_one_lt_natCast _) hγ
  exact ⟨m, hm, by rwa [mellinTildeA_eq_mellinGaussCos, mellinTildeB_eq_mellinGaussSin]⟩

/-- Squared-modulus intermediate-value identity for `mellinTildeA` and `mellinTildeB` on a
nontrivial space `E`: for `γ ∈ Set.Ioo 0 1`, there exists `m > 0` such that
`mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2 = γ ^ 2`. -/
theorem exists_pos_mellinTildeA_mellinTildeB_sq_eq [Nontrivial E] {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m > 0, mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2 = γ ^ 2 := by
  obtain ⟨m, hm, hsq⟩ := exists_pos_mellinGauss_sq_eq (neg_one_lt_natCast _) hγ
  exact ⟨m, hm, by rwa [mellinTildeA_eq_mellinGaussCos, mellinTildeB_eq_mellinGaussSin]⟩

/-- Shifted logarithmic sine integral asymptotic on a nontrivial space `E` in terms of
`mellinTildeA E m` and `mellinTildeB E m`. -/
theorem tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinTildeA_mellinTildeB [Nontrivial E]
    (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
              Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) *
                Real.sin (m * Real.log (√(4 * t) * z + 1))) -
          (mellinTildeA E m * Real.sin (m * Real.log √(4 * t)) +
            mellinTildeB E m * Real.cos (m * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  refine (tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinGauss
    (neg_one_lt_natCast (Module.finrank ℝ E - 1)) m).congr fun t ↦ ?_
  rw [mellinTildeA_eq_mellinGaussCos, mellinTildeB_eq_mellinGaussSin,
    finrank_mul_volume_unitBall_div_pi_rpow E, setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 3; congr 1; rw [Nat.cast_sub hn]; push_cast; ring

/-- Shifted logarithmic cosine integral asymptotic on a nontrivial space `E` in terms of
`mellinTildeA E m` and `mellinTildeB E m`. -/
theorem tendsto_abs_integral_cos_log_sqrt_four_mul_sub_mellinTildeA_mellinTildeB [Nontrivial E]
    (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
              Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            (∫ z in Set.Ioi (0 : ℝ),
              Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) *
                Real.cos (m * Real.log (√(4 * t) * z + 1))) -
          (mellinTildeA E m * Real.cos (m * Real.log √(4 * t)) -
            mellinTildeB E m * Real.sin (m * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  refine (tendsto_abs_integral_cos_log_sqrt_four_mul_sub_mellinGauss
    (neg_one_lt_natCast (Module.finrank ℝ E - 1)) m).congr fun t ↦ ?_
  rw [mellinTildeA_eq_mellinGaussCos, mellinTildeB_eq_mellinGaussSin,
    finrank_mul_volume_unitBall_div_pi_rpow E, setIntegral_exp_neg_sq_mul_pow_eq_rpow]
  congr 3; congr 1; rw [Nat.cast_sub hn]; push_cast; ring

end Dimensional

end Papers.arxiv_2103_06448
