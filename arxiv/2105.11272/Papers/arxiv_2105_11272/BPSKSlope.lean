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

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-Level Conditional BPSK Channel Mutual Information and Linear Zero-SNR Slope

This module formalizes the high-level conditional BPSK AWGN channel mutual information
$\mathcal{I}^H(\gamma)$ (in bits) at SNR $\gamma = A^2 / \sigma^2$, its decomposition in terms of
the 1D Gaussian log-cosh expectation $\mathcal{E}_{\mathrm{BPSK}}(\gamma)$, its basic properties
(vanishing at $\gamma = 0$ and nonnegativity for $\gamma \ge 0$), analytical zero-SNR bounds, and
its linear zero-SNR slope $\lim_{\gamma \to 0^+} \mathcal{I}^H(\gamma) / \gamma = 1 / \ln 2$.

## Main declarations

- `Papers.arxiv_2105_11272.bpskMutualInfo`,
  `Papers.arxiv_2105_11272.bpskMutualInfo_def`: definition and unfolding of the high-level
  conditional BPSK mutual information $\mathcal{I}^H(\gamma)$.
- `Papers.arxiv_2105_11272.bpskMutualInfo_eq_sub`: exact identity
  $\mathcal{I}^H(\gamma) = \frac{2\gamma}{\ln 2} - \mathcal{E}_{\mathrm{BPSK}}(\gamma)$.
- `Papers.arxiv_2105_11272.bpskMutualInfo_zero`,
  `Papers.arxiv_2105_11272.bpskMutualInfo_nonneg`: vanishing at zero SNR and nonnegativity for
  all $\gamma \ge 0$.
- `Papers.arxiv_2105_11272.bpskMutualInfo_bounds`,
  `Papers.arxiv_2105_11272.tendsto_bpskMutualInfo_div_nhdsWithin_zero`: analytical zero-SNR
  bounds and linear zero-SNR slope $1 / \ln 2$.

## Source correspondence

Formalizes the high-level conditional BPSK channel mutual information and linear zero-SNR slope in
Section II-A of `arXiv:2105.11272v1` (`convex-09.tex`, line 212,
citing Wu–Guo–Verdú 2011):

- Conditional BPSK mutual information $\mathcal{I}^H(\gamma)$: `bpskMutualInfo`,
  `bpskMutualInfo_def`, `bpskMutualInfo_eq_sub`, `bpskMutualInfo_zero`, `bpskMutualInfo_nonneg`.
- Analytical zero-SNR bounds and linear slope $1 / \ln 2$: `bpskMutualInfo_bounds`,
  `tendsto_bpskMutualInfo_div_nhdsWithin_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open MeasureTheory ProbabilityTheory Real Filter
open scoped ComplexOrder ENNReal NNReal Topology

/-! ### High-Level Conditional BPSK Channel Mutual Information and Linear Zero-SNR Slope -/

section HighLevelBPSKSlope

/-- High-level conditional BPSK AWGN mutual information $\mathcal{I}^H(\gamma)$ (in bits) at SNR
$\gamma = A^2 / \sigma^2$, corresponding to the two antipodal conditional constellations in
Fig. 1c (`qpskHighChannel`). -/
@[expose] def bpskMutualInfo (γ : ℝ) : ℝ :=
  1 - ∫ z : ℝ, Real.logb 2 (1 + Real.exp (-(4 * Real.sqrt γ * z + 4 * γ)))
    ∂gaussianReal 0 (1 / 2 : ℝ≥0)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.bpskMutualInfo`. -/
theorem bpskMutualInfo_def (γ : ℝ) :
    bpskMutualInfo γ =
      1 - ∫ z : ℝ, Real.logb 2 (1 + Real.exp (-(4 * Real.sqrt γ * z + 4 * γ)))
        ∂gaussianReal 0 (1 / 2 : ℝ≥0) := rfl

private lemma one_add_exp_neg_eq (t : ℝ) :
    1 + Real.exp (-t) = 2 * Real.exp (-t / 2) * Real.cosh (t / 2) := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
  have h2 : Real.exp (-t / 2) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 1 + Real.exp (-t) = Real.exp (-t / 2) * Real.exp (t / 2) +
      Real.exp (-t / 2) * Real.exp (-(t / 2)) := by rw [h1, h2]
    _ = 2 * Real.exp (-t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by ring

private lemma integrable_logb_one_add_exp_bpsk (γ : ℝ) :
    Integrable (fun z : ℝ ↦ Real.logb 2 (1 + Real.exp (-(4 * Real.sqrt γ * z + 4 * γ))))
      (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint_z : Integrable (fun z : ℝ ↦ (2 * Real.sqrt γ * z + 2 * γ) / Real.log 2)
      (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
    ((integrable_id_gaussianReal_half.const_mul (2 * Real.sqrt γ)).add
      (integrable_const (2 * γ))).div_const (Real.log 2)
  have hint_lc : Integrable (fun z : ℝ ↦ Real.logb 2 (Real.cosh (2 * Real.sqrt γ * z + 2 * γ)))
      (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
    integrable_logb_cosh_gaussianReal _ _
  have hpt : (fun z : ℝ ↦ Real.logb 2 (1 + Real.exp (-(4 * Real.sqrt γ * z + 4 * γ)))) =
      fun z : ℝ ↦ (1 - (2 * Real.sqrt γ * z + 2 * γ) / Real.log 2) +
        Real.logb 2 (Real.cosh (2 * Real.sqrt γ * z + 2 * γ)) := by
    ext z
    set t : ℝ := 2 * Real.sqrt γ * z + 2 * γ
    have h2t : 4 * Real.sqrt γ * z + 4 * γ = 2 * t := by dsimp [t]; ring
    rw [h2t, one_add_exp_neg_eq (2 * t), show -(2 * t) / 2 = -t by ring,
      show 2 * t / 2 = t by ring, Real.logb, Real.logb,
      Real.log_mul (by positivity) (Real.cosh_pos t).ne',
      Real.log_mul two_ne_zero (Real.exp_ne_zero (-t)), Real.log_exp]
    field_simp [hlog2.ne']; ring
  rw [hpt]
  exact ((integrable_const (1 : ℝ)).sub hint_z).add hint_lc

/-- Exact log-cosh decomposition of the high-level conditional BPSK mutual information:
$\mathcal{I}^H(\gamma) = \frac{2\gamma}{\ln 2} - \mathcal{E}_{\mathrm{BPSK}}(\gamma)$. -/
theorem bpskMutualInfo_eq_sub (γ : ℝ) :
    bpskMutualInfo γ = 2 * γ / Real.log 2 - bpskLogCoshExp γ := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint_z : Integrable (fun z : ℝ ↦ (2 * Real.sqrt γ * z + 2 * γ) / Real.log 2) μ₀ :=
    ((integrable_id_gaussianReal_half.const_mul (2 * Real.sqrt γ)).add
      (integrable_const (2 * γ))).div_const (Real.log 2)
  have hint_lc : Integrable (fun z : ℝ ↦ Real.logb 2 (Real.cosh (2 * Real.sqrt γ * z +
    2 * γ))) μ₀ :=
    integrable_logb_cosh_gaussianReal _ _
  have hpt : (fun z : ℝ ↦ Real.logb 2 (1 + Real.exp (-(4 * Real.sqrt γ * z + 4 * γ)))) =
      fun z : ℝ ↦ (1 - (2 * Real.sqrt γ * z + 2 * γ) / Real.log 2) +
        Real.logb 2 (Real.cosh (2 * Real.sqrt γ * z + 2 * γ)) := by
    ext z
    set t : ℝ := 2 * Real.sqrt γ * z + 2 * γ
    have h2t : 4 * Real.sqrt γ * z + 4 * γ = 2 * t := by dsimp [t]; ring
    rw [h2t, one_add_exp_neg_eq (2 * t), show -(2 * t) / 2 = -t by ring,
      show 2 * t / 2 = t by ring, Real.logb, Real.logb,
      Real.log_mul (by positivity) (Real.cosh_pos t).ne',
      Real.log_mul two_ne_zero (Real.exp_ne_zero (-t)), Real.log_exp]
    field_simp [hlog2.ne']; ring
  rw [bpskMutualInfo_def, hpt,
    integral_add (f := fun z : ℝ ↦ 1 - (2 * Real.sqrt γ * z + 2 * γ) / Real.log 2)
      (g := fun z : ℝ ↦ Real.logb 2 (Real.cosh (2 * Real.sqrt γ * z + 2 * γ)))
      ((integrable_const (1 : ℝ)).sub hint_z) hint_lc,
    integral_sub (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun z : ℝ ↦ (2 * Real.sqrt γ * z + 2 * γ) / Real.log 2)
      (integrable_const (1 : ℝ)) hint_z,
    integral_const_gaussianReal_half, integral_div,
    integral_add (f := fun z : ℝ ↦ 2 * Real.sqrt γ * z) (g := fun _ : ℝ ↦ 2 * γ)
      (integrable_id_gaussianReal_half.const_mul (2 * Real.sqrt γ)) (integrable_const (2 * γ)),
    integral_const_mul, integral_id_gaussianReal, mul_zero, zero_add,
    integral_const_gaussianReal_half, ← bpskLogCoshExp_def]
  ring

/-- Vanishing of `Papers.arxiv_2105_11272.bpskMutualInfo` at zero SNR. -/
@[simp] theorem bpskMutualInfo_zero : bpskMutualInfo 0 = 0 := by
  rw [bpskMutualInfo_eq_sub, mul_zero, zero_div, bpskLogCoshExp_zero, sub_zero]

/-- Nonnegativity of `Papers.arxiv_2105_11272.bpskMutualInfo γ` for all $\gamma \ge 0$. -/
theorem bpskMutualInfo_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ bpskMutualInfo γ := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let s : ℝ := Real.sqrt γ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ
  let g : ℝ → ℝ := fun z ↦ Real.logb 2 (1 + Real.exp (-(4 * s * z + 4 * γ)))
  let f : ℝ → ℝ := fun y ↦ Real.logb 2 (2 / (1 + Real.exp (-(4 * s * y))))
  have hint_g : Integrable g μ₀ := integrable_logb_one_add_exp_bpsk γ
  have h1_sub_g : (fun z : ℝ ↦ 1 - g z) = fun z : ℝ ↦ f (z + s) := by
    ext z
    have h4 : 4 * s * (z + s) = 4 * s * z + 4 * γ := by
      calc 4 * s * (z + s) = 4 * s * z + 4 * s ^ 2 := by ring
        _ = 4 * s * z + 4 * γ := by rw [hs2]
    dsimp [g, f]
    rw [h4, Real.logb_div two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two]
  have hint_f_shift : Integrable (fun z : ℝ ↦ f (z + s)) μ₀ := by
    rw [← h1_sub_g]
    exact (integrable_const (1 : ℝ)).sub hint_g
  have hI_eq : bpskMutualInfo γ = ∫ z : ℝ, f (z + s) ∂μ₀ := by
    rw [bpskMutualInfo_def]
    change 1 - ∫ z : ℝ, g z ∂μ₀ = ∫ z : ℝ, f (z + s) ∂μ₀
    rw [← integral_const_gaussianReal_half (1 : ℝ),
      ← integral_sub (integrable_const (1 : ℝ)) hint_g, h1_sub_g]
  let p : ℝ → ℝ := gaussianPDFReal s (1 / 2 : ℝ≥0)
  let q : ℝ → ℝ := gaussianPDFReal (-s) (1 / 2 : ℝ≥0)
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hI_p : bpskMutualInfo γ = ∫ y : ℝ, p y * f y := by
    rw [hI_eq, integral_gaussianReal_eq_integral_smul hv]
    simp_rw [smul_eq_mul]
    rw [← integral_sub_right_eq_self (fun z : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) z * f (z + s)) s]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [p]
    rw [gaussianPDFReal_sub, zero_add, sub_add_cancel]
  have hI_q : bpskMutualInfo γ = ∫ y : ℝ, q y * f (-y) := by
    rw [hI_p, ← integral_neg_eq_self (fun y : ℝ ↦ p y * f y)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [p, q]
    rw [TauCeti.Probability.gaussianPDFReal_neg]
  have hint_pf_shift : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) z * f (z + s)) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
        hint_f_shift
  have hint_pf : Integrable (fun y : ℝ ↦ p y * f y) := by
    have hcomp := hint_pf_shift.comp_sub_right s
    simpa [p, gaussianPDFReal_sub] using hcomp
  have hint_qf : Integrable (fun y : ℝ ↦ q y * f (-y)) := by
    have hcomp := hint_pf.comp_neg
    simpa [p, q, TauCeti.Probability.gaussianPDFReal_neg] using hcomp
  have h2I : 2 * bpskMutualInfo γ = ∫ y : ℝ, (p y * f y + q y * f (-y)) := by
    calc 2 * bpskMutualInfo γ = bpskMutualInfo γ + bpskMutualInfo γ := by ring
      _ = (∫ y : ℝ, p y * f y) + ∫ y : ℝ, q y * f (-y) := by rw [← hI_p, ← hI_q]
      _ = ∫ y : ℝ, (p y * f y + q y * f (-y)) := (integral_add hint_pf hint_qf).symm
  have hnonneg : 0 ≤ 2 * bpskMutualInfo γ := by
    rw [h2I]
    refine integral_nonneg fun y ↦ ?_
    have hp : 0 < p y := gaussianPDFReal_pos s (1 / 2 : ℝ≥0) y hv
    have hq : 0 < q y := gaussianPDFReal_pos (-s) (1 / 2 : ℝ≥0) y hv
    have hm : 0 < (p y + q y) / 2 := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc_ne : (√(2 * Real.pi * (1 / 2 : ℝ)))⁻¹ ≠ 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hqp : q y / p y = Real.exp (-(4 * s * y)) := by
      dsimp only [p, q]
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      rw [mul_div_mul_left _ _ hc_ne, ← Real.exp_sub]
      congr 1; ring
    have hpq : p y / q y = Real.exp (-(4 * s * (-y))) := by
      rw [show -(4 * s * (-y)) = -(-(4 * s * y)) by ring, Real.exp_neg, ← hqp, inv_div]
    have hfy : f y = Real.log (p y / ((p y + q y) / 2)) / Real.log 2 := by
      dsimp only [f]
      rw [Real.logb, ← hqp]
      congr 2; field_simp
    have hfny : f (-y) = Real.log (q y / ((p y + q y) / 2)) / Real.log 2 := by
      dsimp only [f]
      rw [Real.logb, ← hpq]
      congr 2; field_simp; ring
    rw [hfy, hfny, show p y * (Real.log (p y / ((p y + q y) / 2)) / Real.log 2) +
        q y * (Real.log (q y / ((p y + q y) / 2)) / Real.log 2) =
      (p y * Real.log (p y / ((p y + q y) / 2)) +
        q y * Real.log (q y / ((p y + q y) / 2))) / Real.log 2 by ring]
    refine div_nonneg ?_ hlog2.le
    set m : ℝ := (p y + q y) / 2
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hp)) hp.le
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hq)) hq.le
    have hl1 : Real.log (m / p y) = -Real.log (p y / m) := by
      rw [Real.log_div hm.ne' hp.ne', Real.log_div hp.ne' hm.ne']; ring
    have hl2 : Real.log (m / q y) = -Real.log (q y / m) := by
      rw [Real.log_div hm.ne' hq.ne', Real.log_div hq.ne' hm.ne']; ring
    rw [hl1, show p y * (m / p y - 1) = m - p y by field_simp] at h1
    rw [hl2, show q y * (m / q y - 1) = m - q y by field_simp] at h2
    linarith [show 2 * m = p y + q y by dsimp [m]; ring]
  linarith

/-- Analytical zero-SNR bounds for the high-level conditional BPSK mutual information
$\mathcal{I}^H(\gamma)$:
$\frac{\gamma}{\ln 2} - \frac{2 \gamma^2}{\ln 2} \le \mathcal{I}^H(\gamma) \le
\frac{\gamma}{\ln 2} - \frac{\gamma^2}{\ln 2} + \frac{4 \gamma^3}{\ln 2} +
\frac{4 \gamma^4}{3 \ln 2}$
for all $\gamma \ge 0$, establishing the linear zero-SNR slope $1 / \ln 2$ of Section II-A
(p. 3). -/
theorem bpskMutualInfo_bounds {γ : ℝ} (hγ : 0 ≤ γ) :
    γ / Real.log 2 - (2 / Real.log 2) * γ ^ 2 ≤ bpskMutualInfo γ ∧
      bpskMutualInfo γ ≤
        γ / Real.log 2 - (1 / Real.log 2) * γ ^ 2 + (4 / Real.log 2) * γ ^ 3 +
          (4 / (3 * Real.log 2)) * γ ^ 4 := by
  rw [bpskMutualInfo_eq_sub]
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let s : ℝ := Real.sqrt γ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ
  have hs4 : s ^ 4 = γ ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  have hint_v4 : Integrable (fun z : ℝ ↦ z ^ 4) μ₀ := integrable_pow_four_gaussianReal_half
  have hv4 : ∫ z : ℝ, z ^ 4 ∂μ₀ = 3 / 4 := by
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal (0 : ℝ) (1 / 2 : ℝ≥0)
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h4; linarith
  have hint_lc : Integrable (fun z : ℝ ↦ Real.logb 2 (Real.cosh (2 * s * z + 2 * γ))) μ₀ :=
    integrable_logb_cosh_gaussianReal _ _
  have hub_exp : bpskLogCoshExp γ ≤ (γ + 2 * γ ^ 2) / Real.log 2 := by
    let g : ℝ → ℝ := fun z ↦ (4 * s ^ 2 * z ^ 2 + 8 * s * γ * z + 4 * γ ^ 2) / (2 * Real.log 2)
    have hint_g : Integrable g μ₀ :=
      (((integrable_sq_gaussianReal_half.const_mul (4 * s ^ 2)).add
        (integrable_id_gaussianReal_half.const_mul (8 * s * γ))).add
        (integrable_const (4 * γ ^ 2))).div_const (2 * Real.log 2)
    have hpt : ∀ z : ℝ, Real.logb 2 (Real.cosh (2 * s * z + 2 * γ)) ≤ g z := fun z ↦ by
      rw [Real.logb]
      have h1 := log_cosh_le_sq_div_two (2 * s * z + 2 * γ)
      rw [show g z = ((2 * s * z + 2 * γ) ^ 2 / 2) / Real.log 2 by dsimp [g]; ring]
      exact div_le_div_of_nonneg_right h1 hlog2.le
    have hle := integral_mono hint_lc hint_g hpt
    have hg_val : ∫ z : ℝ, g z ∂μ₀ = (γ + 2 * γ ^ 2) / Real.log 2 := by
      have ha := integrable_sq_gaussianReal_half.const_mul (4 * s ^ 2)
      have hb := integrable_id_gaussianReal_half.const_mul (8 * s * γ)
      rw [show (∫ z : ℝ, g z ∂μ₀) =
          ∫ z : ℝ, ((4 * s ^ 2 * z ^ 2 + 8 * s * γ * z) + 4 * γ ^ 2) * (2 * Real.log 2)⁻¹ ∂μ₀
          from integral_congr_ae (ae_of_all _ fun z ↦ by dsimp [g]; ring),
        integral_mul_const,
        integral_add (f := fun z : ℝ ↦ 4 * s ^ 2 * z ^ 2 + 8 * s * γ * z)
          (g := fun _ : ℝ ↦ 4 * γ ^ 2) (ha.add hb) (integrable_const (4 * γ ^ 2)),
        integral_add (f := fun z : ℝ ↦ 4 * s ^ 2 * z ^ 2) (g := fun z : ℝ ↦ 8 * s * γ * z) ha hb,
        integral_const_mul, integral_sq_gaussianReal_half, integral_const_mul,
        integral_id_gaussianReal, integral_const_gaussianReal_half, hs2]
      ring
    rwa [← bpskLogCoshExp_def, hg_val] at hle
  have hlb_exp : (γ + γ ^ 2 - 4 * γ ^ 3 - (4 / 3 : ℝ) * γ ^ 4) / Real.log 2 ≤
      bpskLogCoshExp γ := by
    let h : ℝ → ℝ := fun z ↦
      ((2 * s * z + 2 * γ) ^ 2 / 2 - (2 * s * z + 2 * γ) ^ 4 / 12) / Real.log 2
    have hh_eq : h = fun z : ℝ ↦
        ((((2 * γ - 8 * γ ^ 3) * z ^ 2 + (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3) * z) +
          (2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4)) - (16 / 3 : ℝ) * s ^ 3 * γ * z ^ 3 -
          (4 / 3 : ℝ) * γ ^ 2 * z ^ 4) * (Real.log 2)⁻¹ := by
      ext z; dsimp [h]
      calc ((2 * s * z + 2 * γ) ^ 2 / 2 - (2 * s * z + 2 * γ) ^ 4 / 12) / Real.log 2
          = ((((2 * s ^ 2 - 8 * s ^ 2 * γ ^ 2) * z ^ 2 +
              (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3) * z) +
              (2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4)) - (16 / 3 : ℝ) * s ^ 3 * γ * z ^ 3 -
              (4 / 3 : ℝ) * s ^ 4 * z ^ 4) * (Real.log 2)⁻¹ := by ring
        _ = ((((2 * γ - 8 * γ ^ 3) * z ^ 2 + (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3) * z) +
              (2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4)) - (16 / 3 : ℝ) * s ^ 3 * γ * z ^ 3 -
              (4 / 3 : ℝ) * γ ^ 2 * z ^ 4) * (Real.log 2)⁻¹ := by rw [hs2, hs4]; ring
    have hint_z3 : Integrable (fun z : ℝ ↦ z ^ 3) μ₀ :=
      (((integrable_exp_mul_gaussianReal 1).add
        (integrable_exp_mul_gaussianReal (-1))).const_mul 6).mono' (by fun_prop)
        (ae_of_all _ fun v ↦ ?_)
    · have hint_h : Integrable h μ₀ := by
        rw [hh_eq]
        exact (((((integrable_sq_gaussianReal_half.const_mul (2 * γ - 8 * γ ^ 3)).add
          (integrable_id_gaussianReal_half.const_mul
            (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3))).add
          (integrable_const (2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4))).sub
          (hint_z3.const_mul ((16 / 3 : ℝ) * s ^ 3 * γ))).sub
          (hint_v4.const_mul ((4 / 3 : ℝ) * γ ^ 2))).mul_const (Real.log 2)⁻¹
      have hpt : ∀ z : ℝ, h z ≤ Real.logb 2 (Real.cosh (2 * s * z + 2 * γ)) := fun z ↦ by
        rw [Real.logb]; exact div_le_div_of_nonneg_right
          (sq_div_two_sub_pow_four_div_twelve_le_log_cosh (2 * s * z + 2 * γ)) hlog2.le
      have hle := integral_mono hint_h hint_lc hpt
      have hz3_val : ∫ z : ℝ, z ^ 3 ∂μ₀ = 0 := by
        have hodd : ∀ z : ℝ, (-z) ^ 3 = -(z ^ 3) := fun z ↦ by ring
        have hneg : ∫ z : ℝ, (-z) ^ 3 ∂μ₀ = ∫ z : ℝ, z ^ 3 ∂μ₀ := by
          have hm : μ₀.map (fun x : ℝ ↦ -x) = μ₀ := by
            simpa [μ₀] using gaussianReal_map_neg (μ := 0) (v := (1 / 2 : ℝ≥0))
          conv_rhs => rw [← hm]
          exact (integral_map measurable_neg.aemeasurable
            (measurable_id.pow_const 3).aestronglyMeasurable).symm
        simp_rw [hodd, integral_neg] at hneg
        linarith
      have hh_val : ∫ z : ℝ, h z ∂μ₀ =
          (γ + γ ^ 2 - 4 * γ ^ 3 - (4 / 3 : ℝ) * γ ^ 4) / Real.log 2 := by
        have t1 := integrable_sq_gaussianReal_half.const_mul (2 * γ - 8 * γ ^ 3)
        have t2 := integrable_id_gaussianReal_half.const_mul
          (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3)
        have t3 : Integrable (fun _ : ℝ ↦ 2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4) μ₀ :=
          integrable_const _
        have t4 := hint_z3.const_mul ((16 / 3 : ℝ) * s ^ 3 * γ)
        have t5 := hint_v4.const_mul ((4 / 3 : ℝ) * γ ^ 2)
        rw [hh_eq, integral_mul_const,
          integral_sub
            (f := fun z : ℝ ↦ (((2 * γ - 8 * γ ^ 3) * z ^ 2 +
              (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3) * z) +
              (2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4)) - (16 / 3 : ℝ) * s ^ 3 * γ * z ^ 3)
            (g := fun z : ℝ ↦ (4 / 3 : ℝ) * γ ^ 2 * z ^ 4) (((t1.add t2).add t3).sub t4) t5,
          integral_sub
            (f := fun z : ℝ ↦ ((2 * γ - 8 * γ ^ 3) * z ^ 2 +
              (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3) * z) +
              (2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4))
            (g := fun z : ℝ ↦ (16 / 3 : ℝ) * s ^ 3 * γ * z ^ 3) ((t1.add t2).add t3) t4,
          integral_add
            (f := fun z : ℝ ↦ (2 * γ - 8 * γ ^ 3) * z ^ 2 +
              (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3) * z)
            (g := fun _ : ℝ ↦ 2 * γ ^ 2 - (4 / 3 : ℝ) * γ ^ 4) (t1.add t2) t3,
          integral_add
            (f := fun z : ℝ ↦ (2 * γ - 8 * γ ^ 3) * z ^ 2)
            (g := fun z : ℝ ↦ (4 * s * γ - (16 / 3 : ℝ) * s * γ ^ 3) * z) t1 t2,
          integral_const_mul, integral_sq_gaussianReal_half, integral_const_mul,
          integral_id_gaussianReal, integral_const_gaussianReal_half, integral_const_mul, hz3_val,
          integral_const_mul, hv4]
        ring
      rwa [← bpskLogCoshExp_def, hh_val] at hle
    · dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      have hpow3 : ∀ z : ℝ, 0 ≤ z → z ^ 3 ≤ 6 * Real.exp z := fun z hz ↦ by
        have hsum := Real.sum_le_exp_of_nonneg hz 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
          Nat.factorial_succ, Nat.reduceMul] at hsum
        linarith [show (0 : ℝ) ≤ z ^ 2 / 2 by positivity]
      rcases le_total 0 v with hv | hv
      · have hle := hpow3 v hv
        rw [abs_of_nonneg (pow_nonneg hv 3)]
        calc v ^ 3 ≤ 6 * Real.exp (1 * v) := by simpa using hle
          _ ≤ 6 * (Real.exp (1 * v) + Real.exp ((-1) * v)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by norm_num)
      · have hle := hpow3 (-v) (neg_nonneg.mpr hv)
        have hv3_nonpos : v ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hv
        rw [abs_of_nonpos hv3_nonpos]
        calc -v ^ 3 = (-v) ^ 3 := by ring
          _ ≤ 6 * Real.exp ((-1) * v) := by simpa [show (-1 : ℝ) * v = -v by ring] using hle
          _ ≤ 6 * (Real.exp (1 * v) + Real.exp ((-1) * v)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (by norm_num)
  constructor
  · linarith [show 2 * γ / Real.log 2 - (γ + 2 * γ ^ 2) / Real.log 2 =
      γ / Real.log 2 - (2 / Real.log 2) * γ ^ 2 by ring]
  · linarith [show 2 * γ / Real.log 2 -
        (γ + γ ^ 2 - 4 * γ ^ 3 - (4 / 3 : ℝ) * γ ^ 4) / Real.log 2 =
      γ / Real.log 2 - (1 / Real.log 2) * γ ^ 2 + (4 / Real.log 2) * γ ^ 3 +
        (4 / (3 * Real.log 2)) * γ ^ 4 by ring]

/-- Linear zero-SNR asymptotics of the high-level conditional BPSK mutual information
$\mathcal{I}^H(\gamma)$:
$\lim_{\gamma \to 0^+} \frac{\mathcal{I}^H(\gamma)}{\gamma} = \frac{1}{\ln 2}$
(Section II-A, p. 3, citing Wu–Guo–Verdú 2011). -/
theorem tendsto_bpskMutualInfo_div_nhdsWithin_zero :
    Tendsto (fun γ : ℝ ↦ bpskMutualInfo γ / γ) (𝓝[>] 0) (𝓝 (1 / Real.log 2)) := by
  have hlo : Tendsto (fun γ : ℝ ↦ 1 / Real.log 2 - (2 / Real.log 2) * γ)
      (𝓝[>] 0) (𝓝 (1 / Real.log 2)) := by
    have hc : Continuous (fun γ : ℝ ↦ 1 / Real.log 2 - (2 / Real.log 2) * γ) := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
    rw [mul_zero, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun γ : ℝ ↦ 1 / Real.log 2 - (1 / Real.log 2) * γ +
      (4 / Real.log 2) * γ ^ 2 + (4 / (3 * Real.log 2)) * γ ^ 3)
      (𝓝[>] 0) (𝓝 (1 / Real.log 2)) := by
    have hc : Continuous (fun γ : ℝ ↦ 1 / Real.log 2 - (1 / Real.log 2) * γ +
        (4 / Real.log 2) * γ ^ 2 + (4 / (3 * Real.log 2)) * γ ^ 3) := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
    simp only [mul_zero, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hb := (bpskMutualInfo_bounds hγ.le).1
    have hdiv := div_le_div_of_nonneg_right hb hγ.le
    rw [show (γ / Real.log 2 - (2 / Real.log 2) * γ ^ 2) / γ =
        1 / Real.log 2 - (2 / Real.log 2) * γ by field_simp [hγ.ne']] at hdiv
    exact hdiv
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hb := (bpskMutualInfo_bounds hγ.le).2
    have hdiv := div_le_div_of_nonneg_right hb hγ.le
    rw [show (γ / Real.log 2 - (1 / Real.log 2) * γ ^ 2 + (4 / Real.log 2) * γ ^ 3 +
        (4 / (3 * Real.log 2)) * γ ^ 4) / γ =
        1 / Real.log 2 - (1 / Real.log 2) * γ + (4 / Real.log 2) * γ ^ 2 +
          (4 / (3 * Real.log 2)) * γ ^ 3 by field_simp [hγ.ne']] at hdiv
    exact hdiv

end HighLevelBPSKSlope

end Papers.arxiv_2105_11272
