module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2106_13307.Basic
public import Papers.arxiv_2106_13307.DuhamelKernel
public import Papers.arxiv_2106_13307.LaplaceAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Saddle-Point Change of Variables, Jacobian Weight, and Transition Coefficients

Formalizes the factored half-line Laplace asymptotic (`\label{Fl}`), the saddle-point change of
variables `σ(τ)` and Jacobian weight `h(τ)` (`\label{Ig}`, `\label{h0}`), and the transition
factors and leading amplitude coefficients `b`, `γ₁`, and `γ₂` (`\label{C5}`, `\label{ga1}`,
`\label{ga2}`) from Section 2 and the Section 3 Appendix of Koralov and Vainberg, *Global Limit
Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307`).

## Main declarations
* `halfLineGaussianIntegral_asymptotic_factored`: factored form (`\label{Fl}`) of Lemma 2.1.
* `sigmaSaddle`, `hSaddle`: saddle-point map `σ(τ)` and Jacobian weight `h(τ)` (`\label{Ig}`,
  `\label{h0}`), with `hSaddle_zero`, `sigmaSaddle_gCone`, `hSaddle_gCone`, `contDiff_hSaddle`,
  `exists_hSaddle_subGaussian_growth`, `exists_hSaddle_neg_tail`, `integral_p0_mul_exp_eq_saddle`.
* `bTransition`, `gamma1Coeff`, `gamma2Coeff`: transition exponential factor and leading
  coefficients (`\label{C5}`, `\label{ga1}`, `\label{ga2}`), together with
  `continuous_bTransition`, `gamma1Coeff_of_le`, `gamma2Coeff_of_ne`, and
  `gamma2Coeff_partial_fraction`.

## Formalization notes
* In equation `(\ref{ga2})` (`main.tex` line 816), an uncancelled prefactor `(2π)^{-d/2}` appears
  in front of `ψ(y) θ^{-d/2}`; when substituting `(\ref{C})` (`F_2 = (2π)^{d/2} p_0(t, x - y) ...`)
  into `(\ref{A})` (`A = (2π)^{-d/2} ψ(y) ∫ F v ψ dz`), `(2π)^{-d/2}` and `(2π)^{d/2}` cancel,
  matching the Appendix formula for `γ_2` (`main.tex` line 865) without `(2π)^{-d/2}`. We define
  `gamma2Coeff` without this spurious `(2π)^{-d/2}` factor so both `(\ref{AC})` and the Appendix
  partial-fraction formula hold verbatim. Proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Real Set
open scoped ContDiff Nat RealInnerProductSpace Topology

/-! ### Part 1: Factored Lemma 2.1 (`\label{Fl}`) and Saddle-Point Substitution (`\label{Ig}`) -/

/-- Factored two-remainder form (`\label{Fl}`) of the uniform half-line Laplace asymptotic. -/
theorem halfLineGaussianIntegral_asymptotic_factored {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hgrowth : ∃ C0 > 0, ∀ τ, |h τ| ≤ C0 * Real.exp (τ ^ 2))
    (htail : ∃ T0 > 0, ∃ c0 > 0, ∃ C1 > 0, ∀ τ ≤ -T0,
      c0 * |τ| ^ (-2 : ℝ) ≤ h τ ∧ |deriv h τ| ≤ C1 * |τ| * h τ) :
    ∃ w0 > 0, ∃ C > 0, ∀ w ≥ w0, ∀ l : ℝ, ∃ r1 r2 : ℝ,
      |r1| ≤ C / w ∧ |r2| ≤ C / w ∧
      halfLineGaussianIntegral h w l =
        (Real.sqrt Real.pi / (2 * Real.sqrt w)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt w)) * (h 0 + r1) +
        (-(dslope h 0 l) / (2 * w)) * Real.exp (-w * l ^ 2) * (1 + r2) := by
  obtain ⟨w0, hw0, C, hC, hbound⟩ := halfLineGaussianIntegral_asymptotic_uniform hh hgrowth htail
  refine ⟨w0, hw0, C, hC, fun w hw l => ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le hw0 hw
  let A1 := (Real.sqrt Real.pi / (2 * Real.sqrt w)) * (1 + TauCeti.Real.erf (l * Real.sqrt w))
  let B2 := (-(dslope h 0 l) / (2 * w)) * Real.exp (-w * l ^ 2)
  let Δ := halfLineGaussianIntegral h w l - laplaceHalfLineApprox h w l
  have hA1 : 0 < A1 := mul_pos
    (div_pos (Real.sqrt_pos.mpr Real.pi_pos) (mul_pos zero_lt_two (Real.sqrt_pos.mpr hw_pos)))
    (by linarith [TauCeti.Real.neg_one_lt_erf (l * Real.sqrt w)])
  have hΔ : |Δ| ≤ (C / w) * (A1 + |B2|) := by
    have hB2 : |B2| = |-(dslope h 0 l) / (2 * w)| * Real.exp (-w * l ^ 2) := by
      dsimp only [B2]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp only [Δ, A1]; rw [hB2]; exact hbound w hw l
  have hexp : laplaceHalfLineApprox h w l = A1 * h 0 + B2 := laplaceHalfLineApprox_def h w l
  by_cases hB0 : B2 = 0
  · refine ⟨Δ / A1, 0, ?_, by rw [abs_zero]; positivity, ?_⟩
    · rw [abs_div, abs_of_pos hA1, div_le_iff₀ hA1]; simpa [hB0] using hΔ
    · have hmul := mul_div_cancel₀ Δ hA1.ne'; dsimp only [A1, B2] at hexp hmul ⊢
      linarith [show Δ = halfLineGaussianIntegral h w l - laplaceHalfLineApprox h w l from rfl]
  · have hden : 0 < A1 + |B2| := add_pos_of_pos_of_nonneg hA1 (abs_nonneg _)
    set q := Δ / (A1 + |B2|)
    have hq : |q| ≤ C / w := by rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]; exact hΔ
    refine ⟨q, q * (|B2| / B2), hq, ?_, ?_⟩
    · rw [abs_mul, abs_div |B2| B2, abs_abs, div_self (abs_ne_zero.mpr hB0), mul_one]; exact hq
    · have hcomb : A1 * q + B2 * (q * (|B2| / B2)) = Δ := by
        calc A1 * q + B2 * (q * (|B2| / B2)) = q * (A1 + B2 * (|B2| / B2)) := by ring
          _ = q * (A1 + |B2|) := by rw [mul_div_cancel₀ |B2| hB0]
          _ = Δ := div_mul_cancel₀ Δ hden.ne'
      dsimp only [A1, B2] at hexp hcomb ⊢
      linarith [show Δ = halfLineGaussianIntegral h w l - laplaceHalfLineApprox h w l from rfl]

/-- Exact saddle-point rescaled time variable `σ(τ)` solving `(√(2λ₀) σ - 1) / √(2σ) = τ`
(`\label{Ig}`). -/
def sigmaSaddle (lam0 τ : ℝ) : ℝ :=
  (τ + Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) ^ 2 / (4 * lam0)

/-- Defining formula for `sigmaSaddle`. -/
theorem sigmaSaddle_def (lam0 τ : ℝ) :
    sigmaSaddle lam0 τ =
      (τ + Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) ^ 2 / (4 * lam0) := by rfl

/-- Exact saddle-point Jacobian weight `h(τ) = σ'(τ) / σ(τ)^{d/2}` (`\label{Ig}`). -/
def hSaddle (d : ℕ) (lam0 τ : ℝ) : ℝ :=
  2 * (sigmaSaddle lam0 τ) ^ (1 - (d : ℝ) / 2) / Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))

/-- Defining formula for `hSaddle`. -/
theorem hSaddle_def (d : ℕ) (lam0 τ : ℝ) :
    hSaddle d lam0 τ = 2 * (sigmaSaddle lam0 τ) ^ (1 - (d : ℝ) / 2) /
      Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)) := by rfl

private lemma saddle_rad_pos {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) :
    0 < τ ^ 2 + 2 * Real.sqrt (2 * lam0) := by
  nlinarith [sq_nonneg τ, Real.sqrt_pos.mpr (show 0 < 2 * lam0 by positivity)]

private lemma saddle_sum_pos {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) :
    0 < τ + Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)) := by
  have hs : 0 < Real.sqrt (2 * lam0) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : -τ < Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)) :=
    (le_abs_self (-τ)).trans_lt <| (Real.sqrt_sq_eq_abs (-τ)).symm ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

private lemma saddle_sum_mul_diff {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) :
    (τ + Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) *
      (Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)) - τ) = 2 * Real.sqrt (2 * lam0) := by
  calc _ = (Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) ^ 2 - τ ^ 2 := by ring
    _ = 2 * Real.sqrt (2 * lam0) := by rw [Real.sq_sqrt (saddle_rad_pos hlam τ).le]; ring

/-- Positivity `0 < sigmaSaddle lam0 τ` for `0 < lam0`. -/
theorem sigmaSaddle_pos {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) : 0 < sigmaSaddle lam0 τ := by
  rw [sigmaSaddle_def]; exact div_pos (sq_pos_of_pos (saddle_sum_pos hlam τ)) (by positivity)

/-- Positivity `0 < hSaddle d lam0 τ` for `0 < lam0`. -/
theorem hSaddle_pos (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) : 0 < hSaddle d lam0 τ := by
  rw [hSaddle_def]
  exact div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (sigmaSaddle_pos hlam τ) _))
    (Real.sqrt_pos.mpr (saddle_rad_pos hlam τ))

/-- Defining inverse identity `(√(2λ₀) σ(τ) - 1) / √(2 σ(τ)) = τ` (`\label{Ig}`). -/
theorem sigmaSaddle_inv_eq {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) :
    (Real.sqrt (2 * lam0) * sigmaSaddle lam0 τ - 1) / Real.sqrt (2 * sigmaSaddle lam0 τ) = τ := by
  set s := Real.sqrt (2 * lam0); set R := Real.sqrt (τ ^ 2 + 2 * s); set u := τ + R
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hu : 0 < u := saddle_sum_pos hlam τ
  have hsig : sigmaSaddle lam0 τ = u ^ 2 / (2 * s ^ 2) := by
    rw [sigmaSaddle_def, Real.sq_sqrt (by positivity)]; ring
  have hsqrt : Real.sqrt (2 * sigmaSaddle lam0 τ) = u / s := by
    rw [show 2 * sigmaSaddle lam0 τ = (u / s) ^ 2 by rw [hsig]; field_simp,
      Real.sqrt_sq (div_pos hu hs).le]
  have hu_sq : u ^ 2 - 2 * s = 2 * u * τ := by
    have hmul : u * (R - τ) = 2 * s := saddle_sum_mul_diff hlam τ
    have hR : R = u - τ := by dsimp [u]; ring
    rw [hR] at hmul; linarith
  rw [hsqrt, hsig]; field_simp; linarith

/-- Saddle-point phase completion `1 / (2 σ(τ)) + λ₀ σ(τ) = √(2λ₀) + τ²` (`\label{Ig}`). -/
theorem sigmaSaddle_phase_eq {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) :
    1 / (2 * sigmaSaddle lam0 τ) + lam0 * sigmaSaddle lam0 τ = Real.sqrt (2 * lam0) + τ ^ 2 := by
  have hsig := sigmaSaddle_pos hlam τ
  have h1 := congr_arg (fun x => x ^ 2) (sigmaSaddle_inv_eq hlam τ)
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * sigmaSaddle lam0 τ)] at h1
  have h2lam : 0 ≤ 2 * lam0 := by positivity
  field_simp; nlinarith [(div_eq_iff (by positivity)).mp h1, Real.sq_sqrt h2lam]

/-- Derivative `σ'(τ) = 2 σ(τ) / √(τ² + 2√(2λ₀))` (`\label{Ig}`). -/
theorem hasDerivAt_sigmaSaddle {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) :
    HasDerivAt (sigmaSaddle lam0)
      (2 * sigmaSaddle lam0 τ / Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) τ := by
  have hrad_pos := saddle_rad_pos hlam τ
  have hu_d : HasDerivAt (fun x => x + Real.sqrt (x ^ 2 + 2 * Real.sqrt (2 * lam0)))
      (1 + 2 * τ / (2 * Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)))) τ :=
    (hasDerivAt_id τ).add
      (((by simpa using (hasDerivAt_pow 2 τ).add_const (2 * Real.sqrt (2 * lam0))) :
        HasDerivAt (fun x : ℝ => x ^ 2 + 2 * Real.sqrt (2 * lam0)) (2 * τ) τ).sqrt hrad_pos.ne')
  rw [show sigmaSaddle lam0 = _ from funext (sigmaSaddle_def lam0)]
  refine ((hu_d.pow 2).div_const (4 * lam0)).congr_deriv ?_
  have hR : 0 < Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)) := Real.sqrt_pos.mpr hrad_pos
  dsimp only; field_simp; ring

/-- Stationary-point value `hSaddle d lam0 0 = hConeZero d lam0` (`\label{h0}`). -/
@[simp]
theorem hSaddle_zero (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) :
    hSaddle d lam0 0 = hConeZero d lam0 := by
  have h2lam : 0 < 2 * lam0 := by positivity
  have hs_pos : 0 < Real.sqrt (2 * lam0) := Real.sqrt_pos.mpr h2lam
  have hsig0 : sigmaSaddle lam0 0 = (2 * lam0) ^ (-(1 / 2 : ℝ)) := by
    rw [sigmaSaddle_def, show (0 : ℝ) ^ 2 + 2 * Real.sqrt (2 * lam0) =
      2 * Real.sqrt (2 * lam0) by ring, zero_add, Real.sq_sqrt (by positivity),
      show 4 * lam0 = 2 * (Real.sqrt (2 * lam0)) ^ 2 by rw [Real.sq_sqrt h2lam.le]; ring,
      show 2 * Real.sqrt (2 * lam0) / (2 * (Real.sqrt (2 * lam0)) ^ 2) =
        (Real.sqrt (2 * lam0))⁻¹ by field_simp, Real.sqrt_eq_rpow, ← Real.rpow_neg h2lam.le]
  have hrad0 : Real.sqrt ((0 : ℝ) ^ 2 + 2 * Real.sqrt (2 * lam0)) =
      Real.sqrt 2 * (2 * lam0) ^ ((1 / 4 : ℝ)) := by
    rw [show (0 : ℝ) ^ 2 + 2 * Real.sqrt (2 * lam0) = 2 * Real.sqrt (2 * lam0) by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (Real.sqrt (2 * lam0)),
      Real.sqrt_eq_rpow (2 * lam0), ← Real.rpow_mul h2lam.le]; ring_nf
  have hsqrt2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 :=
    (div_eq_iff (Real.sqrt_pos.mpr zero_lt_two).ne').mpr (Real.mul_self_sqrt zero_le_two).symm
  rw [hSaddle_def, hsig0, hrad0, show hConeZero d lam0 =
      Real.sqrt 2 * (2 * lam0) ^ (((d : ℝ) - 3) / 4) from rfl, ← Real.rpow_mul h2lam.le,
    show 2 * (2 * lam0) ^ (-(1 / 2 : ℝ) * (1 - (d : ℝ) / 2)) /
      (Real.sqrt 2 * (2 * lam0) ^ (1 / 4 : ℝ)) = (2 / Real.sqrt 2) *
      ((2 * lam0) ^ (-(1 / 2 : ℝ) * (1 - (d : ℝ) / 2)) / (2 * lam0) ^ (1 / 4 : ℝ)) by ring,
    hsqrt2, ← Real.rpow_sub h2lam]; congr 2; ring

private lemma sqrt_gCone_rad {lam0 theta : ℝ} (hlam : 0 < lam0) (htheta : 0 < theta) :
    Real.sqrt ((gCone lam0 theta) ^ 2 + 2 * Real.sqrt (2 * lam0)) =
      (Real.sqrt (2 * lam0) + theta) / Real.sqrt (2 * theta) := by
  have hs : 0 < Real.sqrt (2 * lam0) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < Real.sqrt (2 * theta) := Real.sqrt_pos.mpr (by positivity)
  rw [show (gCone lam0 theta) ^ 2 + 2 * Real.sqrt (2 * lam0) =
      ((Real.sqrt (2 * lam0) + theta) / Real.sqrt (2 * theta)) ^ 2 by
    change ((Real.sqrt (2 * lam0) - theta) / Real.sqrt (2 * theta)) ^ 2 + _ = _
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * theta)]; field_simp; ring,
    Real.sqrt_sq (by positivity)]

/-- Evaluating `sigmaSaddle lam0` at `gCone lam0 theta` yields `theta⁻¹` (`\label{Ig}`). -/
@[simp]
theorem sigmaSaddle_gCone {lam0 theta : ℝ} (hlam : 0 < lam0) (htheta : 0 < theta) :
    sigmaSaddle lam0 (gCone lam0 theta) = theta⁻¹ := by
  have hr : 0 < Real.sqrt (2 * theta) := Real.sqrt_pos.mpr (by positivity)
  rw [sigmaSaddle_def, sqrt_gCone_rad hlam htheta,
    show gCone lam0 theta = (Real.sqrt (2 * lam0) - theta) / Real.sqrt (2 * theta) from rfl,
    show (Real.sqrt (2 * lam0) - theta) / Real.sqrt (2 * theta) +
      (Real.sqrt (2 * lam0) + theta) / Real.sqrt (2 * theta) =
      2 * Real.sqrt (2 * lam0) / Real.sqrt (2 * theta) by ring,
    div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp; ring

/-- Evaluating `hSaddle d lam0` at `gCone lam0 theta` yields `hConeAtG d lam0 theta`
(`\label{Ig}`). -/
@[simp]
theorem hSaddle_gCone (d : ℕ) {lam0 theta : ℝ} (hlam : 0 < lam0) (htheta : 0 < theta) :
    hSaddle d lam0 (gCone lam0 theta) = hConeAtG d lam0 theta := by
  have hs : 0 < Real.sqrt (2 * lam0) := Real.sqrt_pos.mpr (by positivity)
  have hpow : (theta⁻¹) ^ (1 - (d : ℝ) / 2) * theta ^ ((1 / 2 : ℝ)) =
      theta ^ (((d : ℝ) - 1) / 2) := by
    rw [Real.inv_rpow htheta.le, ← Real.rpow_neg htheta.le, ← Real.rpow_add htheta]; congr 1; ring
  rw [hSaddle_def, sigmaSaddle_gCone hlam htheta, sqrt_gCone_rad hlam htheta,
    Real.sqrt_mul zero_le_two theta, Real.sqrt_eq_rpow theta,
    show hConeAtG d lam0 theta =
      2 * Real.sqrt 2 * theta ^ (((d : ℝ) - 1) / 2) / (theta + Real.sqrt (2 * lam0)) from rfl,
    show 2 * theta⁻¹ ^ (1 - (d : ℝ) / 2) /
      ((Real.sqrt (2 * lam0) + theta) / (Real.sqrt 2 * theta ^ (1 / 2 : ℝ))) =
      2 * Real.sqrt 2 * (theta⁻¹ ^ (1 - (d : ℝ) / 2) * theta ^ (1 / 2 : ℝ)) /
      (theta + Real.sqrt (2 * lam0)) by field_simp; ring, hpow]

/-- Smoothness `ContDiff ℝ ∞ (hSaddle d lam0)` for `0 < lam0` (`\label{Ig}`). -/
theorem contDiff_hSaddle (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) :
    ContDiff ℝ ∞ (hSaddle d lam0) := by
  have hsqrt_cd : ContDiff ℝ ∞ (fun τ : ℝ => Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun τ => (saddle_rad_pos hlam τ).ne'
  have hsig_cd : ContDiff ℝ ∞ (sigmaSaddle lam0) := by
    rw [show sigmaSaddle lam0 = _ from funext (sigmaSaddle_def lam0)]
    exact ((contDiff_id.add hsqrt_cd).pow 2).div_const (4 * lam0)
  rw [show hSaddle d lam0 = _ from funext (hSaddle_def d lam0)]
  exact (contDiff_const.mul (hsig_cd.rpow_const_of_ne fun τ => (sigmaSaddle_pos hlam τ).ne')).div
    hsqrt_cd fun τ => (Real.sqrt_pos.mpr (saddle_rad_pos hlam τ)).ne'

/-- Sub-Gaussian growth bound `|hSaddle d lam0 τ| ≤ C0 * exp(τ²)` on `ℝ`. -/
theorem exists_hSaddle_subGaussian_growth (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ C0 > 0, ∀ τ : ℝ, |hSaddle d lam0 τ| ≤ C0 * Real.exp (τ ^ 2) := by
  set s := Real.sqrt (2 * lam0); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * lam0 := Real.sq_sqrt (by positivity)
  let B := max 1 (max ((4 + 4 * s) / (4 * lam0)) ((4 + 4 * s) / 2))
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hsig_bd : ∀ τ : ℝ,
      sigmaSaddle lam0 τ ≤ B * (1 + τ ^ 2) ∧ (sigmaSaddle lam0 τ)⁻¹ ≤ B * (1 + τ ^ 2) := by
    intro τ; set R := Real.sqrt (τ ^ 2 + 2 * s)
    have hR_sq : R ^ 2 = τ ^ 2 + 2 * s := Real.sq_sqrt (saddle_rad_pos hlam τ).le
    have hsum_sq : (τ + R) ^ 2 ≤ (4 + 4 * s) * (1 + τ ^ 2) := by
      nlinarith [sq_nonneg (τ - R), sq_nonneg τ, hs, hR_sq]
    have hdiff_sq : (R - τ) ^ 2 ≤ (4 + 4 * s) * (1 + τ ^ 2) := by
      nlinarith [sq_nonneg (τ + R), sq_nonneg τ, hs, hR_sq]
    refine ⟨?_, ?_⟩
    · calc sigmaSaddle lam0 τ = (τ + R) ^ 2 / (4 * lam0) := sigmaSaddle_def lam0 τ
        _ ≤ ((4 + 4 * s) / (4 * lam0)) * (1 + τ ^ 2) := by rw [← mul_div_right_comm]; gcongr
        _ ≤ B * (1 + τ ^ 2) := by gcongr; exact (le_max_left _ _).trans (le_max_right 1 _)
    · have hinv_eq : (sigmaSaddle lam0 τ)⁻¹ = (R - τ) ^ 2 / 2 := by
        have hp : (τ + R) ^ 2 * (R - τ) ^ 2 = 8 * lam0 := by
          rw [← mul_pow, saddle_sum_mul_diff hlam τ]; linarith [hs_sq]
        have hu_pos : 0 < τ + R := saddle_sum_pos hlam τ
        rw [sigmaSaddle_def, inv_div]; change 4 * lam0 / (τ + R) ^ 2 = _; field_simp; linarith
      calc (sigmaSaddle lam0 τ)⁻¹ = (R - τ) ^ 2 / 2 := hinv_eq
        _ ≤ ((4 + 4 * s) / 2) * (1 + τ ^ 2) := by rw [← mul_div_right_comm]; gcongr
        _ ≤ B * (1 + τ ^ 2) := by gcongr; exact (le_max_right _ _).trans (le_max_right 1 _)
  let k : ℕ := d + 1; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos d)
  let C0 := 2 * B ^ k * (k : ℝ) ^ k / Real.sqrt (2 * s)
  refine ⟨C0, by positivity, fun τ => ?_⟩
  rw [abs_of_pos (hSaddle_pos d hlam τ), hSaddle_def]
  have h1_le : 1 ≤ B * (1 + τ ^ 2) := by nlinarith [sq_nonneg τ]
  have hrpow_le : (sigmaSaddle lam0 τ) ^ (1 - (d : ℝ) / 2) ≤ (B * (1 + τ ^ 2)) ^ k := by
    have hsig_pos := sigmaSaddle_pos hlam τ; obtain ⟨hub, hlb⟩ := hsig_bd τ
    rcases le_or_gt 0 (1 - (d : ℝ) / 2) with hp | hp
    · exact ((Real.rpow_le_rpow hsig_pos.le hub hp).trans
        (Real.rpow_le_rpow_of_exponent_le h1_le (by dsimp [k]; push_cast; linarith))).trans_eq
        (Real.rpow_natCast _ k)
    · rw [show 1 - (d : ℝ) / 2 = -((d : ℝ) / 2 - 1) by ring, Real.rpow_neg hsig_pos.le,
        ← Real.inv_rpow hsig_pos.le]
      exact ((Real.rpow_le_rpow (inv_pos.mpr hsig_pos).le hlb (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le h1_le (by dsimp [k]; push_cast; linarith))).trans_eq
        (Real.rpow_natCast _ k)
  have hexp : (1 + τ ^ 2) ^ k ≤ (k : ℝ) ^ k * Real.exp (τ ^ 2) := by
    have h1 : (1 + τ ^ 2) / (k : ℝ) ≤ Real.exp (τ ^ 2 / k) := by
      rw [add_div]
      linarith [div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos d)) hk_pos.le,
        Real.add_one_le_exp (τ ^ 2 / k)]
    have hpow := (pow_le_pow_left₀ (by positivity) h1 k).trans_eq <|
      (Real.exp_nat_mul _ k).symm.trans (by rw [mul_div_cancel₀ _ hk_pos.ne'])
    rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)] at hpow; linarith
  have hR_lb : Real.sqrt (2 * s) ≤ Real.sqrt (τ ^ 2 + 2 * s) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ])
  calc 2 * (sigmaSaddle lam0 τ) ^ (1 - (d : ℝ) / 2) / Real.sqrt (τ ^ 2 + 2 * s)
      ≤ 2 * (B * (1 + τ ^ 2)) ^ k / Real.sqrt (2 * s) := by gcongr
    _ = (2 * B ^ k / Real.sqrt (2 * s)) * (1 + τ ^ 2) ^ k := by rw [mul_pow]; ring
    _ ≤ (2 * B ^ k / Real.sqrt (2 * s)) * ((k : ℝ) ^ k * Real.exp (τ ^ 2)) := by gcongr
    _ = C0 * Real.exp (τ ^ 2) := by dsimp [C0]; ring

private lemma hasDerivAt_hSaddle (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) (τ : ℝ) :
    HasDerivAt (hSaddle d lam0) (hSaddle d lam0 τ *
      ((2 * (1 - (d : ℝ) / 2) - τ / Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) /
        Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)))) τ := by
  set p := 1 - (d : ℝ) / 2; set R := Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))
  have hrad_pos := saddle_rad_pos hlam τ; have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hsig_pos := sigmaSaddle_pos hlam τ
  have hrpow_d := (hasDerivAt_sigmaSaddle hlam τ).rpow_const (p := p) (Or.inl hsig_pos.ne')
  have hR_d : HasDerivAt (fun x => Real.sqrt (x ^ 2 + 2 * Real.sqrt (2 * lam0)))
      ((2 * τ) / (2 * R)) τ :=
    ((by simpa using (hasDerivAt_pow 2 τ).add_const (2 * Real.sqrt (2 * lam0))) :
      HasDerivAt (fun x : ℝ => x ^ 2 + 2 * Real.sqrt (2 * lam0)) (2 * τ) τ).sqrt hrad_pos.ne'
  rw [show hSaddle d lam0 = _ from funext (hSaddle_def d lam0)]
  refine ((hrpow_d.const_mul 2).div hR_d hR_pos.ne').congr_deriv ?_
  have hp_sub : (sigmaSaddle lam0 τ) ^ (p - 1) * sigmaSaddle lam0 τ = (sigmaSaddle lam0 τ) ^ p :=
    Real.rpow_sub_one hsig_pos.ne' p ▸ inv_mul_cancel_right₀ hsig_pos.ne' _
  dsimp only; change (2 * (2 * sigmaSaddle lam0 τ / R * p * (sigmaSaddle lam0 τ) ^ (p - 1)) * R -
      2 * (sigmaSaddle lam0 τ) ^ p * (2 * τ / (2 * R))) / R ^ 2 =
    (2 * (sigmaSaddle lam0 τ) ^ p / R) * ((2 * p - τ / R) / R)
  field_simp; linear_combination 2 * R * p * hp_sub

/-- Negative-tail lower and logarithmic-derivative bounds (`htail` of Lemma 2.1) for `hSaddle`. -/
theorem exists_hSaddle_neg_tail (d : ℕ) [NeZero d] {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ c0 > 0, ∃ C1 > 0, ∀ τ ≤ -1,
      c0 * |τ| ^ (-2 : ℝ) ≤ hSaddle d lam0 τ ∧
      |deriv (hSaddle d lam0) τ| ≤ C1 * |τ| * hSaddle d lam0 τ := by
  set s := Real.sqrt (2 * lam0); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * lam0 := Real.sq_sqrt (by positivity)
  let c0 := min (2 * Real.sqrt 2 / ((2 + Real.sqrt (2 * s)) * (1 + Real.sqrt (2 * s))))
    (2 / (1 + Real.sqrt (2 * s)))
  let C1 := 2 * |1 - (d : ℝ) / 2| + 1
  refine ⟨c0, by positivity, C1, by positivity, fun τ hτ => ?_⟩
  have habs : |τ| = -τ := abs_of_neg (by linarith); have habs1 : 1 ≤ |τ| := by linarith
  set R := Real.sqrt (τ ^ 2 + 2 * s)
  have hR_ge_abs : |τ| ≤ R :=
    (Real.sqrt_sq_eq_abs τ).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hR_le : R ≤ (1 + Real.sqrt (2 * s)) * |τ| := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [mul_pow, sq_abs, add_sq, Real.sq_sqrt (by positivity)]
    have hτ2 : 1 ≤ τ ^ 2 := by nlinarith [habs1, sq_abs τ]
    nlinarith [Real.sqrt_nonneg (2 * s)]
  refine ⟨?_, ?_⟩
  · have hu_pos : 0 < τ + R := saddle_sum_pos hlam τ
    have hu_eq : τ + R = 2 * s / (R - τ) :=
      eq_div_of_mul_eq (by linarith) (saddle_sum_mul_diff hlam τ)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg τ),
      Real.rpow_natCast, hSaddle_def]
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) with hd1 | hd2
    · subst hd1
      have hu_lb : 2 * s / ((2 + Real.sqrt (2 * s)) * |τ|) ≤ τ + R :=
        hu_eq ▸ div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      have hsig_sqrt : (sigmaSaddle lam0 τ) ^ (1 - (1 : ℕ) / (2 : ℝ)) =
          (τ + R) / (Real.sqrt 2 * s) := by
        rw [show (1 : ℝ) - (1 : ℕ) / (2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          sigmaSaddle_def, show 4 * lam0 = (Real.sqrt 2 * s) ^ 2 by
            rw [mul_pow, Real.sq_sqrt zero_le_two, hs_sq]; ring,
          ← div_pow, Real.sqrt_sq (div_pos hu_pos (by positivity)).le]
      rw [hsig_sqrt]
      calc c0 * (|τ| ^ 2)⁻¹
          ≤ (2 * Real.sqrt 2 / ((2 + Real.sqrt (2 * s)) * (1 + Real.sqrt (2 * s)))) *
              (|τ| ^ 2)⁻¹ := by gcongr; exact min_le_left _ _
        _ = 2 * ((2 * s / ((2 + Real.sqrt (2 * s)) * |τ|)) / (Real.sqrt 2 * s)) /
              ((1 + Real.sqrt (2 * s)) * |τ|) := by field_simp; nlinarith [Real.sq_sqrt zero_le_two]
        _ ≤ 2 * ((τ + R) / (Real.sqrt 2 * s)) / R := by gcongr
    · have hu_ub : τ + R ≤ s := by
        rw [hu_eq]
        calc 2 * s / (R - τ) ≤ 2 * s / (2 * |τ|) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ = s / |τ| := by field_simp
          _ ≤ s / 1 := div_le_div_of_nonneg_left hs.le zero_lt_one habs1
          _ = s := div_one s
      have hsig_le1 : sigmaSaddle lam0 τ ≤ 1 := by
        rw [sigmaSaddle_def, div_le_one (by positivity)]
        nlinarith [pow_le_pow_left₀ hu_pos.le hu_ub 2, hs_sq, sq_pos_of_pos hs]
      have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hd2
      have hrpow_ge1 : 1 ≤ (sigmaSaddle lam0 τ) ^ (1 - (d : ℝ) / 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sigmaSaddle_pos hlam τ) hsig_le1
          (by linarith [hd2_real])
      have hinv2 : (|τ| ^ 2)⁻¹ ≤ |τ|⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
      calc c0 * (|τ| ^ 2)⁻¹ ≤ (2 / (1 + Real.sqrt (2 * s))) * |τ|⁻¹ :=
            mul_le_mul (min_le_right _ _) hinv2 (by positivity) (by positivity)
        _ = 2 * 1 / ((1 + Real.sqrt (2 * s)) * |τ|) := by field_simp
        _ ≤ 2 * (sigmaSaddle lam0 τ) ^ (1 - (d : ℝ) / 2) / R := by gcongr
  · rw [(hasDerivAt_hSaddle d hlam τ).deriv, abs_mul, abs_of_pos (hSaddle_pos d hlam τ),
      abs_div, abs_of_pos (by positivity : 0 < R)]
    have hτR : |τ / R| ≤ 1 := by
      rwa [abs_div, abs_of_pos (by positivity : 0 < R), div_le_one (by positivity)]
    have hnum : |2 * (1 - (d : ℝ) / 2) - τ / R| ≤ C1 := by
      calc _ ≤ |2 * (1 - (d : ℝ) / 2)| + |τ / R| := abs_sub _ _
        _ ≤ C1 := by rw [abs_mul, abs_of_pos zero_lt_two]; dsimp [C1]; linarith
    have hdiv : |2 * (1 - (d : ℝ) / 2) - τ / R| / R ≤ C1 * |τ| :=
      (div_le_div₀ (by positivity) hnum zero_lt_one (habs1.trans hR_ge_abs)).trans
        ((div_one C1).le.trans (le_mul_of_one_le_right (by positivity) habs1))
    linarith [mul_le_mul_of_nonneg_left hdiv (hSaddle_pos d hlam τ).le]

/-- Exact saddle-point change-of-variables identity (`\label{Ig}`). -/
theorem integral_p0_mul_exp_eq_saddle {d : ℕ} {lam0 t : ℝ} (hlam : 0 < lam0) (ht : 0 < t)
    {x z : EuclideanSpace ℝ (Fin d)} (hxz : x ≠ z) :
    ∫ s in (0 : ℝ)..t, p0 (t - s) (x - z) * Real.exp (lam0 * s) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x - z‖ ^ (1 - (d : ℝ) / 2) *
        Real.exp (lam0 * t - Real.sqrt (2 * lam0) * ‖x - z‖) *
        halfLineGaussianIntegral (hSaddle d lam0) ‖x - z‖
          (gCone lam0 (velocityParam t (x - z))) := by
  set w := ‖x - z‖; set θ' := velocityParam t (x - z); set l := gCone lam0 θ'
  have hw : 0 < w := norm_pos_iff.mpr (sub_ne_zero.mpr hxz); have hθ' : 0 < θ' := div_pos hw ht
  let f : ℝ → ℝ := fun τ => w * sigmaSaddle lam0 τ
  let f' : ℝ → ℝ := fun τ =>
    w * (2 * sigmaSaddle lam0 τ / Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0)))
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := fun τ =>
    (hasDerivAt_sigmaSaddle hlam τ).const_mul w
  have hf_strict : StrictMono f := strictMono_of_deriv_pos fun τ => by
    rw [(hf_deriv τ).deriv]
    exact mul_pos hw (div_pos (mul_pos zero_lt_two (sigmaSaddle_pos hlam τ))
      (Real.sqrt_pos.mpr (saddle_rad_pos hlam τ)))
  have hfl : f l = t := by
    dsimp [f, l]; rw [sigmaSaddle_gCone hlam hθ']; change w * (w / t)⁻¹ = t; field_simp
  have himage : f '' Iio l = Ioo 0 t := by
    ext u; simp only [mem_image, mem_Iio, mem_Ioo]; constructor
    · rintro ⟨τ, hτ, rfl⟩; exact ⟨mul_pos hw (sigmaSaddle_pos hlam τ), hfl ▸ hf_strict hτ⟩
    · intro ⟨hu0, hut⟩
      have hfu : f (gCone lam0 (w / u)) = u := by
        dsimp only [f]; rw [sigmaSaddle_gCone hlam (div_pos hw hu0)]; field_simp
      exact ⟨gCone lam0 (w / u), hf_strict.lt_iff_lt.mp (by rw [hfu, hfl]; exact hut), hfu⟩
  have hsub1 : ∫ s in (0 : ℝ)..t, p0 (t - s) (x - z) * Real.exp (lam0 * s) =
      ∫ u in Ioo 0 t, p0 u (x - z) * Real.exp (lam0 * (t - u)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => p0 u (x - z) * Real.exp (lam0 * (t - u))) t (a := 0) (b := t)
    simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
    rw [hcomp, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  rw [hsub1, ← himage,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Iio
      (fun τ _ => (hf_deriv τ).hasDerivWithinAt) (hf_strict.monotone.monotoneOn _),
    halfLineGaussianIntegral_def, ← setIntegral_congr_set Iio_ae_eq_Iic, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iio fun τ _ => ?_
  dsimp only [smul_eq_mul, f, f']; set σ := sigmaSaddle lam0 τ
  have hσ : 0 < σ := sigmaSaddle_pos hlam τ
  rw [p0_eq (w * σ) (x - z), hSaddle_def]
  have hpow_split : (2 * Real.pi * (w * σ)) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * w ^ (-(d : ℝ) / 2) * σ ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hw.le hσ.le, Real.rpow_neg (by positivity), Real.rpow_neg hw.le,
      Real.rpow_neg hσ.le]; field_simp
  have hw_pow : w * w ^ (-(d : ℝ) / 2) = w ^ (1 - (d : ℝ) / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hw.ne']; ring_nf
  have hσ_pow : σ * σ ^ (-(d : ℝ) / 2) = σ ^ (1 - (d : ℝ) / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hσ.ne']; ring_nf
  have hexp_eq : Real.exp (-w ^ 2 / (2 * (w * σ))) * Real.exp (lam0 * (t - w * σ)) =
      Real.exp (lam0 * t - Real.sqrt (2 * lam0) * w) * Real.exp (-w * τ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [show -w ^ 2 / (2 * (w * σ)) + lam0 * (t - w * σ) =
      lam0 * t - w * (1 / (2 * σ) + lam0 * σ) by field_simp; ring, sigmaSaddle_phase_eq hlam τ]
    ring
  rw [hpow_split]
  calc w * (2 * σ / Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * w ^ (-(d : ℝ) / 2) * σ ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - z‖ ^ 2 / (2 * (w * σ))) * Real.exp (lam0 * (t - w * σ)))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (w * w ^ (-(d : ℝ) / 2)) *
          (2 * (σ * σ ^ (-(d : ℝ) / 2)) / Real.sqrt (τ ^ 2 + 2 * Real.sqrt (2 * lam0))) *
          (Real.exp (-w ^ 2 / (2 * (w * σ))) * Real.exp (lam0 * (t - w * σ))) := by
        change _ = _ * (Real.exp (-‖x - z‖ ^ 2 / (2 * (w * σ))) * _); ring
    _ = _ := by rw [hw_pow, hσ_pow, hexp_eq]; ring

/-! ### Part 2: Transition Coefficients (`\label{ga1}`, `\label{ga2}`) and Partial Fractions -/

/-- Transition exponential factor `b(θ, x̂, y, z)` across the critical cone `θ = √(2λ₀)`
(`\label{C5}`). -/
def bTransition {d : ℕ} (lam0 theta : ℝ) (xhat y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if theta ≤ Real.sqrt (2 * lam0) then 1
  else Real.exp ((theta - Real.sqrt (2 * lam0)) * ⟪xhat, z - y⟫_ℝ)

/-- Defining formula for `bTransition`. -/
theorem bTransition_def {d : ℕ} (lam0 theta : ℝ) (xhat y z : EuclideanSpace ℝ (Fin d)) :
    bTransition lam0 theta xhat y z = if theta ≤ Real.sqrt (2 * lam0) then 1
      else Real.exp ((theta - Real.sqrt (2 * lam0)) * ⟪xhat, z - y⟫_ℝ) := by rfl

/-- Below or on the critical cone (`θ ≤ √(2λ₀)`), `bTransition` equals `1`. -/
theorem bTransition_of_le {d : ℕ} {lam0 theta : ℝ} (h : theta ≤ Real.sqrt (2 * lam0))
    (xhat y z : EuclideanSpace ℝ (Fin d)) : bTransition lam0 theta xhat y z = 1 := by
  rw [bTransition_def, ite_eq_left_iff]; intro hn; exact (hn h).elim

/-- Outside the critical cone (`θ > √(2λ₀)`), `bTransition` is exponential in `⟪xhat, z - y⟫`. -/
theorem bTransition_of_gt {d : ℕ} {lam0 theta : ℝ} (h : Real.sqrt (2 * lam0) < theta)
    (xhat y z : EuclideanSpace ℝ (Fin d)) :
    bTransition lam0 theta xhat y z =
      Real.exp ((theta - Real.sqrt (2 * lam0)) * ⟪xhat, z - y⟫_ℝ) := by
  rw [bTransition_def, ite_eq_right_iff]; intro hle; exact (not_le.mpr h hle).elim

/-- Global joint continuity of `bTransition` across the cone `theta = √(2λ₀)`. -/
theorem continuous_bTransition {d : ℕ} (lam0 : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) => bTransition lam0 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) => bTransition lam0 p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p => if p.1 ≤ Real.sqrt (2 * lam0) then 1
        else Real.exp ((p.1 - Real.sqrt (2 * lam0)) * ⟪p.2.1, p.2.2.2 - p.2.2.1⟫_ℝ) from
    funext fun p => bTransition_def lam0 p.1 p.2.1 p.2.2.1 p.2.2.2]
  refine Continuous.if_le continuous_const ?_ continuous_fst continuous_const fun p hp => by
    simp [hp]
  exact Real.continuous_exp.comp ((continuous_fst.sub continuous_const).mul
    (continuous_snd.fst.inner (continuous_snd.snd.snd.sub continuous_snd.snd.fst)))

/-- First transition amplitude coefficient `γ₁(θ, x̂, y)` (`\label{ga1}`). -/
def gamma1Coeff (d : ℕ) (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (xhat y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam0 *
    ∫ z, Real.exp (Real.sqrt (2 * lam0) * ⟪xhat, z⟫_ℝ) *
      bTransition lam0 theta xhat y z * v z * ψ z

/-- Defining formula for `gamma1Coeff`. -/
theorem gamma1Coeff_def (d : ℕ) (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (xhat y : EuclideanSpace ℝ (Fin d)) :
    gamma1Coeff d lam0 v ψ theta xhat y =
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam0 *
        ∫ z, Real.exp (Real.sqrt (2 * lam0) * ⟪xhat, z⟫_ℝ) *
          bTransition lam0 theta xhat y z * v z * ψ z := by rfl

/-- Below the critical cone (`θ ≤ √(2λ₀)`), `γ₁` reduces to `(1/2) C(x̂)` (`main.tex` line 819). -/
theorem gamma1Coeff_of_le (d : ℕ) {lam0 theta : ℝ} (_hlam : 0 < lam0)
    (htheta : theta ≤ Real.sqrt (2 * lam0)) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xhat y : EuclideanSpace ℝ (Fin d)) :
    gamma1Coeff d lam0 v ψ theta xhat y =
      (1 / 2) * (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * lam0) ^ (((d : ℝ) - 3) / 4) *
        ∫ z, Real.exp (Real.sqrt (2 * lam0) * ⟪xhat, z⟫_ℝ) * v z * ψ z := by
  have hpow2 : (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt 2 = 1 / 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two,
      show -(3 : ℝ) / 2 + 1 / 2 = -1 by ring, Real.rpow_neg_one]; ring
  rw [gamma1Coeff_def, show hConeZero d lam0 =
    Real.sqrt 2 * (2 * lam0) ^ (((d : ℝ) - 3) / 4) from rfl]
  simp_rw [bTransition_of_le htheta, mul_one]
  linear_combination (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * lam0) ^ (((d : ℝ) - 3) / 4) *
    (∫ z, Real.exp (Real.sqrt (2 * lam0) * ⟪xhat, z⟫_ℝ) * v z * ψ z) * hpow2

/-- Second transition amplitude coefficient `γ₂(θ, α, y)` (`\label{ga2}`, `main.tex` line 865),
smooth across `θ = √(2λ₀)` via `dslope (hSaddle d lam0) 0 (gCone lam0 theta)`. -/
def gamma2Coeff (d : ℕ) (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ψ y * theta ^ (-(d : ℝ) / 2) * (-(dslope (hSaddle d lam0) 0 (gCone lam0 theta)) / 2) *
    ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z

/-- Defining formula for `gamma2Coeff`. -/
theorem gamma2Coeff_def (d : ℕ) (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) :
    gamma2Coeff d lam0 v ψ theta alpha y =
      ψ y * theta ^ (-(d : ℝ) / 2) * (-(dslope (hSaddle d lam0) 0 (gCone lam0 theta)) / 2) *
        ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z := by rfl

/-- Off the cone (`θ ≠ √(2λ₀)`), `gamma2Coeff` equals the quotient formula in `\label{ga2}`. -/
theorem gamma2Coeff_of_ne (d : ℕ) {lam0 theta : ℝ} (hlam : 0 < lam0) (htheta : 0 < theta)
    (hne : theta ≠ Real.sqrt (2 * lam0)) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (alpha y : EuclideanSpace ℝ (Fin d)) :
    gamma2Coeff d lam0 v ψ theta alpha y =
      ψ y * theta ^ (-(d : ℝ) / 2) *
        ((hConeZero d lam0 - hConeAtG d lam0 theta) / (2 * gCone lam0 theta)) *
        ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z := by
  have hg_ne : gCone lam0 theta ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm)
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gamma2Coeff_def, dslope_of_ne _ hg_ne, slope_def_field, sub_zero,
    hSaddle_zero d hlam, hSaddle_gCone d hlam htheta]
  congr 2; field_simp; ring

/-- Appendix partial-fraction identity for `gamma2Coeff` (`main.tex` line 865). -/
theorem gamma2Coeff_partial_fraction (d : ℕ) {lam0 theta : ℝ} (hlam : 0 < lam0)
    (htheta : 0 < theta) (hne : theta ≠ Real.sqrt (2 * lam0))
    (v ψ : EuclideanSpace ℝ (Fin d) → ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) :
    gamma2Coeff d lam0 v ψ theta alpha y =
      ((theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
          (Real.sqrt (2 * lam0) * (Real.sqrt (2 * lam0) - theta)) +
        2 / (theta ^ 2 - 2 * lam0)) * ψ y *
        ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z := by
  have hpf0 := hCone_quotient_partial_fraction d hlam htheta hne
  rw [mul_assoc ((2 * Real.pi) ^ (-(d : ℝ) / 2))] at hpf0
  have hpf := mul_left_cancel₀
    (Real.rpow_pos_of_pos (show 0 < 2 * Real.pi by positivity) (-(d : ℝ) / 2)).ne' hpf0
  rw [gamma2Coeff_of_ne d hlam htheta hne]
  calc _ = (theta ^ (-(d : ℝ) / 2) *
          ((hConeZero d lam0 - hConeAtG d lam0 theta) / (2 * gCone lam0 theta))) * ψ y *
          ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z := by ring
    _ = _ := by rw [hpf]

end Papers.arxiv_2106_13307
