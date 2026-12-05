module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_11272.LogCoshDecomposition
public import Papers.arxiv_2105_11272.ZeroSNRBounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuity and Unconditional Strict Convexity of Low-Level QPSK Mutual Information

This module formalizes Gaussian integration by parts (Stein's lemma for $\mathcal{N}(0, 1/2)$),
first and second derivatives of the one-dimensional Gaussian log-cosh expectation
$\mathcal{E}_{\mathrm{BPSK}}(\gamma)$ and of the low-level QPSK AWGN mutual information
$\mathcal{I}^L(\gamma)$, continuity of $\mathcal{I}^L$ on $[0, \infty)$, and unconditional
strict convexity of $\mathcal{I}^L$ on the zero-SNR interval $[0, 1/16]$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2105_11272.continuousOn_qpskLowMutualInfo`: continuity of $\mathcal{I}^L$ on
  $[0, \infty)$.
- `Papers.arxiv_2105_11272.hasDerivAt_qpskLowMutualInfo`: first-derivative identity for
  $\mathcal{I}^L(\gamma)$ at $\gamma > 0$.
- `Papers.arxiv_2105_11272.hasDerivAt_deriv_qpskLowMutualInfo`: second-derivative Gaussian
  $\mathrm{sech}^4$ representation for $(\mathcal{I}^L)''(\gamma)$ at $\gamma > 0$.
- `Papers.arxiv_2105_11272.strictConvexOn_qpskLowMutualInfo_Icc`: unconditional strict convexity
  of $\mathcal{I}^L$ on $[0, 1/16]$.

## Source correspondence

Formalizes Section II-A of `arXiv:2105.11272v1`
(`convex-09.tex`, lines 180–210):

- Continuity, first and second derivative representations, and strict convexity of the low-level
  QPSK AWGN mutual information $\mathcal{I}^L$ in the zero-SNR region:
  `continuousOn_qpskLowMutualInfo`, `hasDerivAt_qpskLowMutualInfo`,
  `hasDerivAt_deriv_qpskLowMutualInfo`, `strictConvexOn_qpskLowMutualInfo_Icc`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

/-! ### Gaussian Integration by Parts, Derivatives, and Unconditional Strict Convexity -/

section StrictConvexityProof

private lemma gaussianPDFReal_zero_half_eq (z : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) z = (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  congr 1
  · congr 2; ring
  · congr 1; ring

private lemma hasDerivAt_gaussianPDFReal_zero_half (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 (1 / 2 : ℝ≥0))
      (-2 * z * gaussianPDFReal 0 (1 / 2 : ℝ≥0) z) z := by
  have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 (1 / 2 : ℝ≥0) z
  simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hd
  convert hd using 1; ring

private lemma tendsto_gaussianPDFReal_zero_half_atTop :
    Tendsto (gaussianPDFReal 0 (1 / 2 : ℝ≥0)) atTop (𝓝 0) := by
  rw [show gaussianPDFReal 0 (1 / 2 : ℝ≥0) =
      fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) from
      funext gaussianPDFReal_zero_half_eq,
    show (0 : ℝ) = (Real.sqrt Real.pi)⁻¹ * 0 by ring]
  exact tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))

private lemma tendsto_gaussianPDFReal_zero_half_atBot :
    Tendsto (gaussianPDFReal 0 (1 / 2 : ℝ≥0)) atBot (𝓝 0) := by
  rw [show gaussianPDFReal 0 (1 / 2 : ℝ≥0) =
      fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) from
      funext gaussianPDFReal_zero_half_eq,
    show (0 : ℝ) = (Real.sqrt Real.pi)⁻¹ * 0 by ring]
  refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp ?_))
  rw [show (fun z : ℝ ↦ z ^ 2) = fun z : ℝ ↦ (-z) ^ 2 from funext fun z ↦ by ring]
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Filter.tendsto_neg_atBot_atTop

private lemma stein_abstract {P f f' : ℝ → ℝ}
    (hP_meas : Measurable P) (hP_nonneg : ∀ z : ℝ, 0 ≤ P z)
    (hP_deriv : ∀ z : ℝ, HasDerivAt P (-2 * z * P z) z)
    (hP_bot : Tendsto P atBot (𝓝 0)) (hP_top : Tendsto P atTop (𝓝 0))
    (hint_P : Integrable P) (hint_zP : Integrable (fun z : ℝ ↦ |z| * P z))
    (hf : ∀ z : ℝ, HasDerivAt f (f' z) z) (hf'_meas : Measurable f')
    {Cf Cf' : ℝ} (hCf : ∀ z : ℝ, |f z| ≤ Cf) (hCf' : ∀ z : ℝ, |f' z| ≤ Cf') :
    ∫ z : ℝ, P z * (z * f z) = (1 / 2 : ℝ) * ∫ z : ℝ, P z * f' z := by
  have hf_meas : Measurable f :=
    (continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt).measurable
  have hbound_pf : ∀ z : ℝ, ‖(P * f) z‖ ≤ P z * Cf := fun z ↦ by
    dsimp [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (hP_nonneg z)]
    exact mul_le_mul_of_nonneg_left (hCf z) (hP_nonneg z)
  have hbot : Tendsto (P * f) atBot (𝓝 0) :=
    squeeze_zero_norm hbound_pf (by simpa using hP_bot.mul_const Cf)
  have htop : Tendsto (P * f) atTop (𝓝 0) :=
    squeeze_zero_norm hbound_pf (by simpa using hP_top.mul_const Cf)
  have huv : Integrable ((fun z : ℝ ↦ -2 * z * P z) * f + P * f') := by
    refine ((hint_zP.const_mul (2 * Cf)).add (hint_P.const_mul Cf')).mono'
      ((((by fun_prop : Measurable fun z : ℝ ↦ -2 * z * P z).mul hf_meas).add
        (hP_meas.mul hf'_meas)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply, Pi.mul_apply]; rw [Real.norm_eq_abs]
    have hP0 := hP_nonneg z
    have h1 : |(-2 * z * P z) * f z| ≤ (2 * Cf) * (|z| * P z) := by
      rw [show |(-2 * z * P z) * f z| = 2 * (|z| * P z) * |f z| by
        rw [abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
          abs_of_nonneg hP0]; ring]
      exact (mul_le_mul_of_nonneg_left (hCf z) (by positivity)).trans_eq (by ring)
    have h2 : |P z * f' z| ≤ Cf' * P z := by
      rw [abs_mul, abs_of_nonneg hP0, mul_comm]; exact mul_le_mul_of_nonneg_right (hCf' z) hP0
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hibp := MeasureTheory.integral_deriv_mul_eq_sub
    (fun z _ ↦ hP_deriv z) (fun z _ ↦ hf z) huv hbot htop
  rw [sub_self] at hibp
  have hint1 : Integrable (fun z : ℝ ↦ P z * (z * f z)) := by
    refine (hint_zP.const_mul Cf).mono'
      ((hP_meas.mul (measurable_id.mul hf_meas)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    have hP0 := hP_nonneg z
    rw [show ‖P z * (z * f z)‖ = (|z| * P z) * |f z| by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hP0]; ring]
    exact (mul_le_mul_of_nonneg_left (hCf z) (mul_nonneg (abs_nonneg z) hP0)).trans_eq
      (mul_comm _ _)
  have hint2 : Integrable (fun z : ℝ ↦ P z * f' z) := by
    refine (hint_P.const_mul Cf').mono' ((hP_meas.mul hf'_meas).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hP0 := hP_nonneg z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCf' z) hP0
  have hrew : (fun z : ℝ ↦ (-2 * z * P z) * f z + P z * f' z) =
      fun z : ℝ ↦ (-2 : ℝ) * (P z * (z * f z)) + P z * f' z := by ext z; ring
  rw [hrew, integral_add (f := fun z : ℝ ↦ (-2 : ℝ) * (P z * (z * f z)))
      (g := fun z : ℝ ↦ P z * f' z) (hint1.const_mul (-2)) hint2, integral_const_mul] at hibp
  linarith

private lemma stein_gaussianReal_half {f f' : ℝ → ℝ}
    (hf : ∀ z : ℝ, HasDerivAt f (f' z) z) (hf'_meas : Measurable f')
    (hf_bdd : ∃ C : ℝ, ∀ z : ℝ, |f z| ≤ C) (hf'_bdd : ∃ C : ℝ, ∀ z : ℝ, |f' z| ≤ C) :
    ∫ z : ℝ, z * f z ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
      (1 / 2 : ℝ) * ∫ z : ℝ, f' z ∂gaussianReal 0 (1 / 2 : ℝ≥0) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rcases hf_bdd with ⟨Cf, hCf⟩; rcases hf'_bdd with ⟨Cf', hCf'⟩
  have hint_zP : Integrable (fun z : ℝ ↦ |z| * gaussianPDFReal 0 (1 / 2 : ℝ≥0) z) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) hv).mp integrable_id_gaussianReal_half.norm
    refine h.congr (ae_of_all _ fun z ↦ ?_); dsimp [smul_eq_mul]; ring
  have hint_P : Integrable (gaussianPDFReal 0 (1 / 2 : ℝ≥0)) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) hv).mp (integrable_const (1 : ℝ))
    refine h.congr (ae_of_all _ fun z ↦ ?_); dsimp [smul_eq_mul]; ring
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  dsimp only [smul_eq_mul]
  exact stein_abstract (by fun_prop) (gaussianPDFReal_nonneg 0 (1 / 2 : ℝ≥0))
    hasDerivAt_gaussianPDFReal_zero_half tendsto_gaussianPDFReal_zero_half_atBot
    tendsto_gaussianPDFReal_zero_half_atTop hint_P hint_zP hf hf'_meas hCf hCf'

private lemma integral_eq_zero_of_odd (h : ℝ → ℝ) (hodd : ∀ u : ℝ, h (-u) = -h u) :
    ∫ u : ℝ, h u = 0 := by
  have hneg : ∫ u : ℝ, h (-u) = ∫ u : ℝ, h u := integral_neg_eq_self h volume
  rw [show (fun u : ℝ ↦ h (-u)) = fun u : ℝ ↦ -h u from funext hodd, integral_neg] at hneg
  linarith

private lemma odd_shift_integral_eq_zero {γ : ℝ} (hγ : 0 ≤ γ) {g : ℝ → ℝ}
    (hg_odd : ∀ u : ℝ, g (-u) = -g u) :
    ∫ z : ℝ, Real.exp (-(2 * Real.sqrt γ * z + 2 * γ)) * g (2 * Real.sqrt γ * z + 2 * γ)
      ∂gaussianReal 0 (1 / 2 : ℝ≥0) = 0 := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul hv]; dsimp only [smul_eq_mul]
  let s : ℝ := Real.sqrt γ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ
  let h : ℝ → ℝ := fun u ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 - γ) * g (2 * s * u)
  have heq : (fun z : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) z *
      (Real.exp (-(2 * s * z + 2 * γ)) * g (2 * s * z + 2 * γ))) = fun z : ℝ ↦ h (z + s) := by
    ext z; dsimp [h]; rw [gaussianPDFReal_zero_half_eq]
    calc ((Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)) *
          (Real.exp (-(2 * s * z + 2 * γ)) * g (2 * s * z + 2 * γ))
        = (Real.sqrt Real.pi)⁻¹ * (Real.exp (-z ^ 2) * Real.exp (-(2 * s * z + 2 * γ))) *
            g (2 * s * z + 2 * γ) := by ring
      _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(z + s) ^ 2 - γ) * g (2 * s * (z + s)) := by
            rw [← Real.exp_add, show -z ^ 2 + -(2 * s * z + 2 * γ) = -(z + s) ^ 2 - γ by
              rw [← hs2]; ring, show 2 * s * z + 2 * γ = 2 * s * (z + s) by rw [← hs2]; ring]
  rw [heq, integral_add_right_eq_self h s]
  exact integral_eq_zero_of_odd h fun u ↦ by
    dsimp [h]; rw [show 2 * s * -u = -(2 * s * u) by ring, hg_odd, neg_sq]; ring

private lemma exp_neg_mul_tanh_div_cosh_eq (t : ℝ) :
    Real.exp (-t) * (Real.tanh t / Real.cosh t) =
      (Real.cosh t)⁻¹ ^ 2 - (1 - Real.tanh t) := by
  have hcs : Real.exp (-t) = Real.cosh t - Real.sinh t := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hsq : (1 : ℝ) = Real.cosh t ^ 2 - Real.sinh t ^ 2 := (Real.cosh_sq_sub_sinh_sq t).symm
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh, hcs, inv_pow]; field_simp [hc]
  rw [hsq]; ring

private lemma exp_neg_mul_tanh_div_cosh_cube_eq (t : ℝ) :
    Real.exp (-t) * (Real.tanh t / Real.cosh t ^ 3) =
      (Real.cosh t)⁻¹ ^ 4 - (Real.cosh t)⁻¹ ^ 2 * (1 - Real.tanh t) := by
  have h := congrArg (fun x ↦ (Real.cosh t)⁻¹ ^ 2 * x) (exp_neg_mul_tanh_div_cosh_eq t)
  calc Real.exp (-t) * (Real.tanh t / Real.cosh t ^ 3)
      = (Real.cosh t)⁻¹ ^ 2 * (Real.exp (-t) * (Real.tanh t / Real.cosh t)) := by
          rw [inv_pow]; ring
    _ = (Real.cosh t)⁻¹ ^ 4 - (Real.cosh t)⁻¹ ^ 2 * (1 - Real.tanh t) := by rw [h]; ring

private lemma integral_tanh_gaussianReal {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ z : ℝ, Real.tanh (2 * Real.sqrt γ * z + 2 * γ) ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
      1 - ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2
        ∂gaussianReal 0 (1 / 2 : ℝ≥0) := by
  have hodd := odd_shift_integral_eq_zero hγ (g := fun t ↦ Real.tanh t / Real.cosh t)
    (fun u ↦ by rw [Real.tanh_neg, Real.cosh_neg]; ring)
  simp_rw [exp_neg_mul_tanh_div_cosh_eq] at hodd
  rw [integral_sub (f := fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2)
      (g := fun z : ℝ ↦ 1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ))
      (integrable_inv_cosh_pow_gaussianReal _ _ 2)
      ((integrable_const (1 : ℝ)).sub (integrable_tanh_gaussianReal _ _)),
    integral_sub (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun z : ℝ ↦ Real.tanh (2 * Real.sqrt γ * z + 2 * γ))
      (integrable_const (1 : ℝ)) (integrable_tanh_gaussianReal _ _),
    integral_const_gaussianReal_half] at hodd
  linarith

private lemma integral_inv_cosh_sq_mul_one_sub_tanh {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
        (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
      ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4
        ∂gaussianReal 0 (1 / 2 : ℝ≥0) := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hodd := odd_shift_integral_eq_zero hγ (g := fun t ↦ Real.tanh t / Real.cosh t ^ 3)
    (fun u ↦ by rw [Real.tanh_neg, Real.cosh_neg]; ring)
  simp_rw [exp_neg_mul_tanh_div_cosh_cube_eq] at hodd
  have hint2 : Integrable (fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
      (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ))) μ₀ := by
    refine (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 ≤ 1 := inv_cosh_pow_le_one _ 2
    have h2 : |1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ)| ≤ 2 := by
      rw [abs_le]; constructor <;>
        linarith [(abs_le.mp (abs_tanh_le_one (2 * Real.sqrt γ * z + 2 * γ))).1,
          (abs_le.mp (abs_tanh_le_one (2 * Real.sqrt γ * z + 2 * γ))).2]
    nlinarith [sq_nonneg (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹,
      abs_nonneg (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ))]
  rw [integral_sub (f := fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4)
      (g := fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
        (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ)))
      (integrable_inv_cosh_pow_gaussianReal _ _ 4) hint2] at hodd
  linarith

private lemma hasDerivAt_two_sqrt_mul_add {x : ℝ} (hx : 0 < x) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t * z + 2 * t) (z / Real.sqrt x + 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t * z) (z / Real.sqrt x) x := by
    convert (((Real.hasDerivAt_sqrt hx.ne').const_mul 2).mul_const z) using 1
    field_simp [Real.sqrt_ne_zero'.mpr hx]
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  exact h1.add h2

private lemma abs_div_sqrt_add_two_le {γ x : ℝ} (hγ : 0 < γ) (hx : γ / 2 < x) (z : ℝ) :
    |z / Real.sqrt x + 2| ≤ |z| / Real.sqrt (γ / 2) + 2 := by
  have hx0 : 0 < x := by linarith
  calc |z / Real.sqrt x + 2| ≤ |z / Real.sqrt x| + |2| := abs_add_le _ _
    _ = |z| / Real.sqrt x + 2 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hx0), abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ |z| / Real.sqrt (γ / 2) + 2 := by
        linarith [div_le_div_of_nonneg_left (abs_nonneg z)
          (Real.sqrt_pos.mpr (half_pos hγ)) (Real.sqrt_le_sqrt hx.le)]

private lemma abs_inv_cosh_sq_mul_tanh_le_one (t : ℝ) :
    |(Real.cosh t)⁻¹ ^ 2 * Real.tanh t| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc (Real.cosh t)⁻¹ ^ 2 * |Real.tanh t|
      ≤ 1 * 1 := mul_le_mul (inv_cosh_pow_le_one _ 2) (abs_tanh_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma bpskLogCoshExp_integral_hasDerivAt {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ z : ℝ, Real.logb 2 (Real.cosh (2 * Real.sqrt x * z + 2 * x))
        ∂gaussianReal 0 (1 / 2 : ℝ≥0))
      (∫ z : ℝ, (1 / Real.log 2) *
        (Real.tanh (2 * Real.sqrt γ * z + 2 * γ) * (z / Real.sqrt γ + 2))
        ∂gaussianReal 0 (1 / 2 : ℝ≥0)) γ := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let F : ℝ → ℝ → ℝ := fun x z ↦ Real.logb 2 (Real.cosh (2 * Real.sqrt x * z + 2 * x))
  let F' : ℝ → ℝ → ℝ := fun x z ↦
    (1 / Real.log 2) * (Real.tanh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2))
  let B : ℝ → ℝ := fun z ↦ (1 / Real.log 2) * (|z| / Real.sqrt (γ / 2) + 2)
  have hs_mem : Set.Ioo (γ / 2) (2 * γ) ∈ 𝓝 γ := Ioo_mem_nhds (by linarith) (by linarith)
  have hB_int : Integrable B μ₀ :=
    ((integrable_id_gaussianReal_half.norm.div_const (Real.sqrt (γ / 2))).add
      (integrable_const 2)).const_mul (1 / Real.log 2)
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) μ₀ := fun x ↦
    ((Measurable.log (Real.continuous_cosh.measurable.comp (by fun_prop))).div_const
      (Real.log 2)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' γ) μ₀ :=
    (((Real.continuous_tanh.measurable.comp (by fun_prop)).mul
      ((measurable_id.div_const (Real.sqrt γ)).add measurable_const)).const_mul
      (1 / Real.log 2)).aestronglyMeasurable
  have hdiff : ∀ x ∈ Set.Ioo (γ / 2) (2 * γ), ∀ z : ℝ, HasDerivAt (F · z) (F' x z) x := by
    intro x hx z
    have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (2 * Real.sqrt t * z + 2 * t))
        (Real.sinh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2)) x :=
      (Real.hasDerivAt_cosh _).comp x (hasDerivAt_two_sqrt_mul_add (by linarith [hx.1]) z)
    have hlog : HasDerivAt (F · z)
        ((Real.sinh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2)) /
          Real.cosh (2 * Real.sqrt x * z + 2 * x) / Real.log 2) x := by
      dsimp [F, Real.logb]; exact (hcosh.log (Real.cosh_pos _).ne').div_const (Real.log 2)
    convert hlog using 1
    dsimp [F']; rw [Real.tanh_eq_sinh_div_cosh]; ring
  have hbound : ∀ x ∈ Set.Ioo (γ / 2) (2 * γ), ∀ z : ℝ, ‖F' x z‖ ≤ B z := by
    intro x hx z
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    change |(1 / Real.log 2) * (Real.tanh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2))| ≤
      (1 / Real.log 2) * (|z| / Real.sqrt (γ / 2) + 2)
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hlog2_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |Real.tanh (2 * Real.sqrt x * z + 2 * x)| * |z / Real.sqrt x + 2|
        ≤ 1 * (|z| / Real.sqrt (γ / 2) + 2) :=
          mul_le_mul (abs_tanh_le_one _) (abs_div_sqrt_add_two_le hγ hx.1 z)
            (abs_nonneg _) zero_le_one
      _ = |z| / Real.sqrt (γ / 2) + 2 := one_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (Filter.Eventually.of_forall hF_meas) (integrable_logb_cosh_gaussianReal _ _) hF'_meas
    (Filter.Eventually.of_forall fun z x hx ↦ hbound x hx z) hB_int
    (Filter.Eventually.of_forall fun z x hx ↦ hdiff x hx z)).2

private lemma bpskLogCoshExp_deriv_integral_eq {γ : ℝ} (hγ : 0 < γ) :
    ∫ z : ℝ, (1 / Real.log 2) *
        (Real.tanh (2 * Real.sqrt γ * z + 2 * γ) * (z / Real.sqrt γ + 2))
        ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
      (1 / Real.log 2) * (2 - ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2
        ∂gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hstein := stein_gaussianReal_half
    (f := fun z : ℝ ↦ Real.tanh (2 * Real.sqrt γ * z + 2 * γ))
    (f' := fun z : ℝ ↦ 2 * Real.sqrt γ * (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2)
    (fun z ↦ by
      have ha : HasDerivAt (fun w : ℝ ↦ 2 * Real.sqrt γ * w + 2 * γ) (2 * Real.sqrt γ) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 * Real.sqrt γ)).add_const (2 * γ)
      convert (Real.hasDerivAt_tanh _).comp z ha using 1
      · rfl
      · rw [one_div, inv_pow, mul_comm])
    (by fun_prop)
    ⟨1, fun z ↦ abs_tanh_le_one _⟩
    ⟨2 * Real.sqrt γ, fun z ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (inv_cosh_pow_le_one _ 2)⟩
  have hint_ztanh : Integrable (fun z : ℝ ↦ z * Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) μ₀ := by
    refine integrable_id_gaussianReal_half.norm.mono'
      ((measurable_id.mul (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one _)
  have hsplit : (fun z : ℝ ↦ (1 / Real.log 2) *
      (Real.tanh (2 * Real.sqrt γ * z + 2 * γ) * (z / Real.sqrt γ + 2))) = fun z : ℝ ↦
      (1 / Real.log 2) * ((Real.sqrt γ)⁻¹ * (z * Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) +
        2 * Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) := funext fun z ↦ by ring
  rw [hsplit, integral_const_mul,
    integral_add (f := fun z : ℝ ↦ (Real.sqrt γ)⁻¹ * (z * Real.tanh (2 * Real.sqrt γ * z + 2 * γ)))
      (g := fun z : ℝ ↦ 2 * Real.tanh (2 * Real.sqrt γ * z + 2 * γ))
      (hint_ztanh.const_mul _) ((integrable_tanh_gaussianReal _ _).const_mul 2),
    integral_const_mul, integral_const_mul, hstein, integral_const_mul,
    integral_tanh_gaussianReal hγ.le]
  have hs_ne : Real.sqrt γ ≠ 0 := Real.sqrt_ne_zero'.mpr hγ
  field_simp [hs_ne]; ring

private lemma hasDerivAt_bpskLogCoshExp {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt bpskLogCoshExp
      ((1 / Real.log 2) * (2 - ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2
        ∂gaussianReal 0 (1 / 2 : ℝ≥0))) γ := by
  rw [show bpskLogCoshExp = fun x : ℝ ↦ ∫ z : ℝ,
      Real.logb 2 (Real.cosh (2 * Real.sqrt x * z + 2 * x)) ∂gaussianReal 0 (1 / 2 : ℝ≥0) from
    funext bpskLogCoshExp_def]
  exact (bpskLogCoshExp_integral_hasDerivAt hγ).congr_deriv (bpskLogCoshExp_deriv_integral_eq hγ)

private lemma hasDerivAt_deriv_bpskLogCoshExp {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (deriv bpskLogCoshExp)
      ((2 / Real.log 2) * ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4
        ∂gaussianReal 0 (1 / 2 : ℝ≥0)) γ := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let g₁ : ℝ → ℝ := fun x ↦
    (1 / Real.log 2) * (2 - ∫ z : ℝ, (Real.cosh (2 * Real.sqrt x * z + 2 * x))⁻¹ ^ 2 ∂μ₀)
  have hev : deriv bpskLogCoshExp =ᶠ[𝓝 γ] g₁ := by
    filter_upwards [Ioi_mem_nhds hγ] with x hx
    exact (hasDerivAt_bpskLogCoshExp hx).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  let H : ℝ → ℝ → ℝ := fun x z ↦ (Real.cosh (2 * Real.sqrt x * z + 2 * x))⁻¹ ^ 2
  let H' : ℝ → ℝ → ℝ := fun x z ↦
    -2 * (Real.cosh (2 * Real.sqrt x * z + 2 * x))⁻¹ ^ 2 *
      Real.tanh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2)
  let B : ℝ → ℝ := fun z ↦ 2 * (|z| / Real.sqrt (γ / 2) + 2)
  have hs_mem : Set.Ioo (γ / 2) (2 * γ) ∈ 𝓝 γ := Ioo_mem_nhds (by linarith) (by linarith)
  have hB_int : Integrable B μ₀ :=
    ((integrable_id_gaussianReal_half.norm.div_const (Real.sqrt (γ / 2))).add
      (integrable_const 2)).const_mul 2
  have hdiff : ∀ x ∈ Set.Ioo (γ / 2) (2 * γ), ∀ z : ℝ, HasDerivAt (H · z) (H' x z) x := by
    intro x hx z
    have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (2 * Real.sqrt t * z + 2 * t))
        (Real.sinh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2)) x :=
      (Real.hasDerivAt_cosh _).comp x (hasDerivAt_two_sqrt_mul_add (by linarith [hx.1]) z)
    have hsq : HasDerivAt (H · z)
        (2 * (Real.cosh (2 * Real.sqrt x * z + 2 * x))⁻¹ ^ (2 - 1) *
          (-(Real.sinh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2)) /
            Real.cosh (2 * Real.sqrt x * z + 2 * x) ^ 2)) x :=
      (hcosh.inv (Real.cosh_pos _).ne').pow 2
    convert hsq using 1
    dsimp [H']; rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh (2 * Real.sqrt x * z + 2 * x) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hc]
  have hbound : ∀ x ∈ Set.Ioo (γ / 2) (2 * γ), ∀ z : ℝ, ‖H' x z‖ ≤ B z := by
    intro x hx z
    change |-2 * (Real.cosh (2 * Real.sqrt x * z + 2 * x))⁻¹ ^ 2 *
      Real.tanh (2 * Real.sqrt x * z + 2 * x) * (z / Real.sqrt x + 2)| ≤
      2 * (|z| / Real.sqrt (γ / 2) + 2)
    rw [abs_mul, abs_mul, abs_mul, show |-2| = (2 : ℝ) by norm_num, abs_of_nonneg (sq_nonneg _)]
    have hsech : (Real.cosh (2 * Real.sqrt x * z + 2 * x))⁻¹ ^ 2 ≤ 1 := inv_cosh_pow_le_one _ 2
    have htanh : |Real.tanh (2 * Real.sqrt x * z + 2 * x)| ≤ 1 := abs_tanh_le_one _
    have hlin : |z / Real.sqrt x + 2| ≤ |z| / Real.sqrt (γ / 2) + 2 :=
      abs_div_sqrt_add_two_le hγ hx.1 z
    calc 2 * (Real.cosh (2 * Real.sqrt x * z + 2 * x))⁻¹ ^ 2 *
          |Real.tanh (2 * Real.sqrt x * z + 2 * x)| * |z / Real.sqrt x + 2|
        ≤ 2 * 1 * 1 * (|z| / Real.sqrt (γ / 2) + 2) := by gcongr
      _ = 2 * (|z| / Real.sqrt (γ / 2) + 2) := by ring
  have hderivH := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_mem (Filter.Eventually.of_forall fun _ ↦ by unfold H; fun_prop)
    (integrable_inv_cosh_pow_gaussianReal _ _ 2)
    (by unfold H'; fun_prop)
    (Filter.Eventually.of_forall fun z x hx ↦ hbound x hx z) hB_int
    (Filter.Eventually.of_forall fun z x hx ↦ hdiff x hx z)).2
  have hstein := stein_gaussianReal_half
    (f := fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
      Real.tanh (2 * Real.sqrt γ * z + 2 * γ))
    (f' := fun z : ℝ ↦ 2 * Real.sqrt γ *
      (3 * (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4 -
        2 * (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2))
    (fun z ↦ by
      set t : ℝ := 2 * Real.sqrt γ * z + 2 * γ
      have ha : HasDerivAt (fun w : ℝ ↦ 2 * Real.sqrt γ * w + 2 * γ) (2 * Real.sqrt γ) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 * Real.sqrt γ)).add_const (2 * γ)
      have hc : HasDerivAt (fun w : ℝ ↦ Real.cosh (2 * Real.sqrt γ * w + 2 * γ))
          (Real.sinh t * (2 * Real.sqrt γ)) z := (Real.hasDerivAt_cosh _).comp z ha
      have hsech2 : HasDerivAt (fun w : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * w + 2 * γ))⁻¹ ^ 2)
          (-2 * (Real.cosh t)⁻¹ ^ 2 * Real.tanh t * (2 * Real.sqrt γ)) z := by
        refine ((hc.inv (Real.cosh_pos t).ne').pow 2).congr_deriv ?_
        have hcp : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
        rw [Real.tanh_eq_sinh_div_cosh]
        simp only [Pi.inv_apply, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat,
          show 2 * Real.sqrt γ * z + 2 * γ = t from rfl]
        field_simp [hcp]
      have htanh : HasDerivAt (fun w : ℝ ↦ Real.tanh (2 * Real.sqrt γ * w + 2 * γ))
          ((Real.cosh t)⁻¹ ^ 2 * (2 * Real.sqrt γ)) z := by
        convert (Real.hasDerivAt_tanh _).comp z ha using 1
        · rfl
        · rw [show 2 * Real.sqrt γ * z + 2 * γ = t from rfl, one_div, inv_pow]
      refine (hsech2.mul htanh).congr_deriv ?_
      have htsq : Real.tanh t ^ 2 = 1 - (Real.cosh t)⁻¹ ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow]
        have hcp : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
        field_simp [hcp]; linarith [Real.cosh_sq_sub_sinh_sq t]
      calc (-2 * (Real.cosh t)⁻¹ ^ 2 * Real.tanh t * (2 * Real.sqrt γ)) * Real.tanh t +
            (Real.cosh t)⁻¹ ^ 2 * ((Real.cosh t)⁻¹ ^ 2 * (2 * Real.sqrt γ))
          = 2 * Real.sqrt γ * ((Real.cosh t)⁻¹ ^ 4 -
              2 * (Real.cosh t)⁻¹ ^ 2 * Real.tanh t ^ 2) := by ring
        _ = 2 * Real.sqrt γ * (3 * (Real.cosh t)⁻¹ ^ 4 - 2 * (Real.cosh t)⁻¹ ^ 2) := by
              rw [htsq]; ring)
    (by fun_prop)
    ⟨1, fun z ↦ abs_inv_cosh_sq_mul_tanh_le_one _⟩
    ⟨10 * Real.sqrt γ, fun z ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hbd : |3 * (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4 -
          2 * (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2| ≤ 5 := by
        have h2 := inv_cosh_pow_le_one (2 * Real.sqrt γ * z + 2 * γ) 2
        have h4 := inv_cosh_pow_le_one (2 * Real.sqrt γ * z + 2 * γ) 4
        have hn2 : 0 ≤ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 := sq_nonneg _
        have hn4 : 0 ≤ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4 :=
          pow_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le) 4
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)⟩
  have hint_zq : Integrable (fun z : ℝ ↦ z *
      ((Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
        Real.tanh (2 * Real.sqrt γ * z + 2 * γ))) μ₀ := by
    refine integrable_id_gaussianReal_half.norm.mono'
      ((measurable_id.mul (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) (abs_inv_cosh_sq_mul_tanh_le_one _)
  have hint_q : Integrable (fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
      Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) μ₀ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_inv_cosh_sq_mul_tanh_le_one _
  have hint2 := integrable_inv_cosh_pow_gaussianReal (2 * Real.sqrt γ) (2 * γ) 2
  have hint4 := integrable_inv_cosh_pow_gaussianReal (2 * Real.sqrt γ) (2 * γ) 4
  have hint_diff : Integrable (fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
      (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ))) μ₀ := by
    have heq : (fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
        (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ))) =
        fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 -
          (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
            Real.tanh (2 * Real.sqrt γ * z + 2 * γ) := by ext z; ring
    rw [heq]; exact hint2.sub hint_q
  have hH'_eq : ∫ z : ℝ, H' γ z ∂μ₀ =
      -2 * ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4 ∂μ₀ := by
    have hsplit : (fun z : ℝ ↦ H' γ z) = fun z : ℝ ↦
        (-2 * (Real.sqrt γ)⁻¹) * (z * ((Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
          Real.tanh (2 * Real.sqrt γ * z + 2 * γ))) +
        (-4) * ((Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
          Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) := by ext z; dsimp [H']; ring
    rw [hsplit,
      integral_add
        (f := fun z : ℝ ↦ (-2 * (Real.sqrt γ)⁻¹) *
          (z * ((Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
            Real.tanh (2 * Real.sqrt γ * z + 2 * γ))))
        (g := fun z : ℝ ↦ (-4) * ((Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
          Real.tanh (2 * Real.sqrt γ * z + 2 * γ)))
        (hint_zq.const_mul _) (hint_q.const_mul (-4)),
      integral_const_mul, integral_const_mul, hstein, integral_const_mul,
      integral_sub
        (f := fun z : ℝ ↦ 3 * (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4)
        (g := fun z : ℝ ↦ 2 * (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2)
        (hint4.const_mul 3) (hint2.const_mul 2),
      integral_const_mul, integral_const_mul]
    have hrel : ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
        Real.tanh (2 * Real.sqrt γ * z + 2 * γ) ∂μ₀ =
        ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 ∂μ₀ -
          ∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4 ∂μ₀ := by
      have hid2 : (fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
          Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) =
          fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 -
            (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
              (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ)) := by ext z; ring
      rw [hid2,
        integral_sub (f := fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2)
          (g := fun z : ℝ ↦ (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 2 *
            (1 - Real.tanh (2 * Real.sqrt γ * z + 2 * γ)))
          hint2 hint_diff,
        integral_inv_cosh_sq_mul_one_sub_tanh hγ.le]
    rw [hrel]
    have hs_ne : Real.sqrt γ ≠ 0 := Real.sqrt_ne_zero'.mpr hγ
    field_simp [hs_ne]; ring
  have hg₁_deriv : HasDerivAt g₁ ((1 / Real.log 2) * (0 - ∫ z : ℝ, H' γ z ∂μ₀)) γ :=
    ((hasDerivAt_const γ 2).sub hderivH).const_mul (1 / Real.log 2)
  convert hg₁_deriv using 1
  rw [hH'_eq]; ring

private lemma continuousOn_bpskLogCoshExp : ContinuousOn bpskLogCoshExp (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨γ, hγ⟩ ↦ ?_
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
    let B : ℝ → ℝ := fun z ↦ (2 * |z| + 2) / Real.log 2
    have hB_int : Integrable B μ₀ :=
      ((integrable_id_gaussianReal_half.norm.const_mul 2).add
        (integrable_const 2)).div_const (Real.log 2)
    have hlim : Tendsto (fun x : ℝ ↦ ∫ z : ℝ, Real.logb 2 (Real.cosh (2 * Real.sqrt x * z + 2 * x))
        ∂μ₀) (𝓝 0) (𝓝 (∫ z : ℝ, Real.logb 2 (Real.cosh (2 * Real.sqrt 0 * z + 2 * 0)) ∂μ₀)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B
        (Filter.Eventually.of_forall fun _ ↦
          ((Measurable.log (Real.continuous_cosh.measurable.comp (by fun_prop))).div_const
            (Real.log 2)).aestronglyMeasurable)
        ?_ hB_int (Filter.Eventually.of_forall fun z ↦ ?_)
      · filter_upwards [Ioo_mem_nhds neg_one_lt_zero zero_lt_one] with x hx
        refine ae_of_all _ fun z ↦ ?_
        have hnonneg : 0 ≤ Real.logb 2 (Real.cosh (2 * Real.sqrt x * z + 2 * x)) :=
          Real.logb_nonneg one_lt_two (Real.one_le_cosh _)
        rw [Real.norm_of_nonneg hnonneg, Real.logb]
        refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
        have hcosh_le : Real.cosh (2 * Real.sqrt x * z + 2 * x) ≤
            Real.exp |2 * Real.sqrt x * z + 2 * x| := by
          rw [Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (le_abs_self (2 * Real.sqrt x * z + 2 * x)),
            Real.exp_le_exp.mpr (neg_le_abs (2 * Real.sqrt x * z + 2 * x))]
        have hlog := (Real.log_le_log (Real.cosh_pos _) hcosh_le).trans_eq (Real.log_exp _)
        have hs_le : Real.sqrt x ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx.2.le
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
        have habs : |2 * Real.sqrt x * z + 2 * x| ≤ 2 * |z| + 2 := by
          calc |2 * Real.sqrt x * z + 2 * x| ≤ |2 * Real.sqrt x * z| + |2 * x| := abs_add_le _ _
            _ = 2 * Real.sqrt x * |z| + 2 * |x| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
                  abs_of_nonneg (Real.sqrt_nonneg x)]
            _ ≤ 2 * 1 * |z| + 2 * 1 := by
                have hz0 := abs_nonneg z; nlinarith
            _ = 2 * |z| + 2 := by ring
        exact hlog.trans habs
      · have hcont : Continuous (fun x : ℝ ↦
            Real.logb 2 (Real.cosh (2 * Real.sqrt x * z + 2 * x))) := by
          unfold Real.logb
          exact (Real.continuous_cosh.comp (by fun_prop)).log (fun _ ↦ (Real.cosh_pos _).ne')
            |>.div_const _
        exact hcont.continuousAt
    rw [Metric.tendsto_nhds] at hlim
    have hev := hlim ε hε
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    exact ⟨δ, hδ, fun y hy ↦ hball (by simpa [Subtype.dist_eq] using hy)⟩
  · exact ((hasDerivAt_bpskLogCoshExp hγ_pos).continuousAt.comp continuousAt_subtype_val)

/-- Continuity of the low-level QPSK AWGN mutual information
`Papers.arxiv_2105_11272.qpskLowMutualInfo` on $[0, \infty)$. -/
theorem continuousOn_qpskLowMutualInfo : ContinuousOn qpskLowMutualInfo (Set.Ici 0) := by
  have heq : Set.EqOn qpskLowMutualInfo
      (fun γ : ℝ ↦ bpskLogCoshExp γ - 2 * bpskLogCoshExp (γ / 2)) (Set.Ici 0) :=
    fun γ hγ ↦ qpskLowMutualInfo_eq_bpskLogCoshExp hγ
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_bpskLogCoshExp.sub (ContinuousOn.const_mul ?_ 2)
  exact continuousOn_bpskLogCoshExp.comp (by fun_prop) fun γ hγ ↦ div_nonneg hγ zero_le_two

/-- First-derivative identity for `Papers.arxiv_2105_11272.qpskLowMutualInfo` at
$\gamma > 0$. -/
theorem hasDerivAt_qpskLowMutualInfo {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt qpskLowMutualInfo (deriv bpskLogCoshExp γ - deriv bpskLogCoshExp (γ / 2)) γ := by
  let g : ℝ → ℝ := fun x ↦ bpskLogCoshExp x - 2 * bpskLogCoshExp (x / 2)
  have h1 := hasDerivAt_bpskLogCoshExp hγ
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) γ := by
    simpa using (hasDerivAt_id γ).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ bpskLogCoshExp (t / 2))
      (deriv bpskLogCoshExp (γ / 2) * (1 / 2 : ℝ)) γ := by
    convert (hasDerivAt_bpskLogCoshExp (half_pos hγ)).comp γ hhalf using 1
    · rfl
    · rw [(hasDerivAt_bpskLogCoshExp (half_pos hγ)).deriv]
  have hderiv_g : HasDerivAt g (deriv bpskLogCoshExp γ - deriv bpskLogCoshExp (γ / 2)) γ := by
    convert h1.sub (h2.const_mul 2) using 1
    rw [h1.deriv]; ring
  have hev : qpskLowMutualInfo =ᶠ[𝓝 γ] g := by
    filter_upwards [Ioi_mem_nhds hγ] with y hy
    exact qpskLowMutualInfo_eq_bpskLogCoshExp hy.le
  exact hderiv_g.congr_of_eventuallyEq hev

/-- Second-derivative Gaussian $\mathrm{sech}^4$ representation for
`Papers.arxiv_2105_11272.qpskLowMutualInfo` at $\gamma > 0$. -/
theorem hasDerivAt_deriv_qpskLowMutualInfo {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (deriv qpskLowMutualInfo)
      ((2 / Real.log 2) * (∫ z : ℝ, (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))⁻¹ ^ 4
        ∂gaussianReal 0 (1 / 2 : ℝ≥0) -
        (1 / 2 : ℝ) * ∫ z : ℝ, (Real.cosh (2 * Real.sqrt (γ / 2) * z + 2 * (γ / 2)))⁻¹ ^ 4
          ∂gaussianReal 0 (1 / 2 : ℝ≥0))) γ := by
  have hev_deriv : deriv qpskLowMutualInfo =ᶠ[𝓝 γ]
      fun x : ℝ ↦ deriv bpskLogCoshExp x - deriv bpskLogCoshExp (x / 2) := by
    filter_upwards [eventually_mem_nhds_iff.mpr (Ioi_mem_nhds hγ)] with x hx
    exact (hasDerivAt_qpskLowMutualInfo (mem_of_mem_nhds hx)).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev_deriv
  have hd1 := hasDerivAt_deriv_bpskLogCoshExp hγ
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) γ := by
    simpa using (hasDerivAt_id γ).div_const 2
  have hd2 := (hasDerivAt_deriv_bpskLogCoshExp (half_pos hγ)).comp γ hhalf
  convert hd1.sub hd2 using 1
  · ext x; simp
  · ring

private lemma one_sub_two_sq_le_inv_cosh_pow_four (t : ℝ) :
    1 - 2 * t ^ 2 ≤ (Real.cosh t)⁻¹ ^ 4 := by
  have hcosh_le : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
    calc Real.cosh t = Real.exp (Real.log (Real.cosh t)) := (Real.exp_log (Real.cosh_pos t)).symm
      _ ≤ Real.exp (t ^ 2 / 2) := Real.exp_le_exp.mpr (log_cosh_le_sq_div_two t)
  have hinv_ge : Real.exp (-(t ^ 2 / 2)) ≤ (Real.cosh t)⁻¹ := by
    rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.cosh_pos t) hcosh_le
  have hpow : Real.exp (-2 * t ^ 2) ≤ (Real.cosh t)⁻¹ ^ 4 := by
    calc Real.exp (-2 * t ^ 2) = (Real.exp (-(t ^ 2 / 2))) ^ 4 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (Real.cosh t)⁻¹ ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hinv_ge 4
  exact (by linarith [Real.add_one_le_exp (-2 * t ^ 2)] : 1 - 2 * t ^ 2 ≤
    Real.exp (-2 * t ^ 2)).trans hpow

private lemma deriv_deriv_qpskLowMutualInfo_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 16) :
    0 < deriv (deriv qpskLowMutualInfo) γ := by
  rw [(hasDerivAt_deriv_qpskLowMutualInfo hγ0).deriv]
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hub : ∫ z : ℝ, (Real.cosh (2 * Real.sqrt (γ / 2) * z + 2 * (γ / 2)))⁻¹ ^ 4 ∂μ₀ ≤ 1 := by
    calc ∫ z : ℝ, (Real.cosh (2 * Real.sqrt (γ / 2) * z + 2 * (γ / 2)))⁻¹ ^ 4 ∂μ₀
        ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ₀ :=
          integral_mono (integrable_inv_cosh_pow_gaussianReal _ _ 4) (integrable_const 1)
            (fun z ↦ inv_cosh_pow_le_one _ 4)
      _ = 1 := integral_const_gaussianReal_half 1
  let s : ℝ := Real.sqrt γ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ0.le
  let q : ℝ → ℝ := fun z ↦ 1 - 2 * (2 * s * z + 2 * γ) ^ 2
  have hq_eq : q = fun z : ℝ ↦ (1 - 8 * γ ^ 2) - 8 * γ * z ^ 2 - 16 * s * γ * z := by
    ext z; dsimp [q]
    calc 1 - 2 * (2 * s * z + 2 * γ) ^ 2
        = (1 - 8 * γ ^ 2) - 8 * (s ^ 2) * z ^ 2 - 16 * s * γ * z := by ring
      _ = (1 - 8 * γ ^ 2) - 8 * γ * z ^ 2 - 16 * s * γ * z := by rw [hs2]
  have hint_q : Integrable q μ₀ := by
    rw [hq_eq]
    exact ((integrable_const (1 - 8 * γ ^ 2)).sub
      (integrable_sq_gaussianReal_half.const_mul (8 * γ))).sub
      (integrable_id_gaussianReal_half.const_mul (16 * s * γ))
  have hint_q_val : ∫ z : ℝ, q z ∂μ₀ = 1 - 4 * γ - 8 * γ ^ 2 := by
    rw [hq_eq,
      integral_sub (f := fun z : ℝ ↦ (1 - 8 * γ ^ 2) - 8 * γ * z ^ 2)
        (g := fun z : ℝ ↦ 16 * s * γ * z)
        ((integrable_const (1 - 8 * γ ^ 2)).sub (integrable_sq_gaussianReal_half.const_mul (8 * γ)))
        (integrable_id_gaussianReal_half.const_mul (16 * s * γ)),
      integral_sub (f := fun _ : ℝ ↦ 1 - 8 * γ ^ 2) (g := fun z : ℝ ↦ 8 * γ * z ^ 2)
        (integrable_const (1 - 8 * γ ^ 2)) (integrable_sq_gaussianReal_half.const_mul (8 * γ)),
      integral_const_gaussianReal_half, integral_const_mul, integral_sq_gaussianReal_half,
      integral_const_mul, integral_id_gaussianReal]
    ring
  have hlb : 1 - 4 * γ - 8 * γ ^ 2 ≤
      ∫ z : ℝ, (Real.cosh (2 * s * z + 2 * γ))⁻¹ ^ 4 ∂μ₀ := by
    rw [← hint_q_val]
    exact integral_mono hint_q (integrable_inv_cosh_pow_gaussianReal _ _ 4)
      (fun z ↦ one_sub_two_sq_le_inv_cosh_pow_four (2 * s * z + 2 * γ))
  have hpoly : (1 / 2 : ℝ) < 1 - 4 * γ - 8 * γ ^ 2 := by nlinarith
  have hdiff : 0 < ∫ z : ℝ, (Real.cosh (2 * s * z + 2 * γ))⁻¹ ^ 4 ∂μ₀ -
      (1 / 2 : ℝ) * ∫ z : ℝ, (Real.cosh (2 * Real.sqrt (γ / 2) * z + 2 * (γ / 2)))⁻¹ ^ 4 ∂μ₀ := by
    linarith
  exact mul_pos (div_pos two_pos hlog2) hdiff

/-- Unconditional strict convexity of the low-level QPSK AWGN mutual information
`Papers.arxiv_2105_11272.qpskLowMutualInfo` on the zero-SNR interval $[0, 1 / 16]$. -/
theorem strictConvexOn_qpskLowMutualInfo_Icc :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 16)) qpskLowMutualInfo := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc (0 : ℝ) (1 / 16))
    (continuousOn_qpskLowMutualInfo.mono (Set.Icc_subset_Ici_self)) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_deriv_qpskLowMutualInfo_pos hx.1 hx.2.le

end StrictConvexityProof

end Papers.arxiv_2105_11272
