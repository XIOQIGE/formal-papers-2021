module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2108_06694.GaussianHeat
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Two-Scale Time-Dependent Martingale Transformations of Brownian Motion

This module formalizes the two-volatility characterizations of continuous space-time functions
$f : \mathbb{R}_{\ge 0} \times \mathbb{R} \to \mathbb{R}$ whose volatility-scaled Brownian
transformations are martingales, corresponding to Section 4 of M. Mania and R. Tevzadze,
*"Martingale Transformations of Brownian Motion with Application to Functional Equations"*
(`arXiv:2108.06694v1`):

1. **Additive two-scale characterization**: for continuous $f$ and an $\mathcal{F}$-filtered
   pre-Brownian motion $W$, $f(t, \sigma W_t) - \mathbb{E}[f(t, \sigma W_t)]$ is a martingale for
   all $\sigma \in \mathbb{R}$ iff it is a martingale for two nonzero $\sigma_1, \sigma_2$ with
   $\sigma_1^2 \ne \sigma_2^2$, iff $f(t, x) = a x^2 + b x + f(t, 0)$.
2. **Uncompensated two-scale characterization**: for continuous $f$, $f(t, \sigma W_t)$ is a
   martingale for all $\sigma \ne 0$ iff it is a martingale for two nonzero $\sigma_1, \sigma_2$
   with $\sigma_1^2 \ne \sigma_2^2$, iff $f(t, x) = b x + c$.
3. **Multiplicative two-scale characterization**: for continuous strictly positive $f$ (without
   temporal differentiability of $t \mapsto f(t, x)$), $f(t, \sigma W_t) / \mathbb{E}[f(t, \sigma
   W_t)]$ is a martingale for all $\sigma \in \mathbb{R}$ iff it is for two nonzero
   $\sigma_1, \sigma_2$ with $\sigma_1^2 \ne \sigma_2^2$, iff $f(t, x) = a f(t, 0) e^{\lambda x} +
   b f(t, 0) e^{-\lambda x}$ with $a, b \ge 0$ and $a + b = 1$.
4. **Sharpness counterexamples and concrete witnesses**: counterexamples and positive witnesses on
   `(gluedWienerNaturalFiltration, gluedWienerProcess, stdWienerInfinitePi)`.

## Main declarations

* `twoScale_sub_integral_martingale_tfae`,
  `twoScale_sub_integral_martingale_iff`, `forall_scale_sub_integral_martingale_iff`.
* `twoScale_martingale_tfae`,
  `twoScale_martingale_iff`, `forall_scale_martingale_iff`.
* `twoScale_div_integral_martingale_tfae`,
  `twoScale_div_integral_martingale_iff`, `forall_scale_div_integral_martingale_iff`.
* `Papers.«arxiv-2108.06694».exists_twoScale_sub_integral_martingale_neg_scale_counterexample`,
  `Papers.«arxiv-2108.06694».exists_twoScale_div_integral_martingale_neg_scale_counterexample`,
  `Papers.«arxiv-2108.06694».exists_twoScale_div_integral_martingale_not_mul_ne_zero`,
  `Papers.«arxiv-2108.06694».exists_nontrivial_twoScale_sub_integral_martingale`,
  `Papers.«arxiv-2108.06694».exists_nontrivial_twoScale_martingale`,
  `Papers.«arxiv-2108.06694».exists_nontrivial_twoScale_div_integral_martingale`.

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`), Section 4:
  * Theorem 6 (Eqs. (48)–(53)): `twoScale_sub_integral_martingale_tfae`,
    `twoScale_sub_integral_martingale_iff`, `forall_scale_sub_integral_martingale_iff`.
  * Corollary 3 (Eq. (54)): `twoScale_martingale_tfae`, `twoScale_martingale_iff`,
    `forall_scale_martingale_iff`.
  * Theorem 7 (Eqs. (55)–(68)): `twoScale_div_integral_martingale_tfae`,
    `twoScale_div_integral_martingale_iff`, `forall_scale_div_integral_martingale_iff`.

## Formalization notes

* Statement discrepancies in Section 4 (`main.tex`, `arXiv:2108.06694v1`, lines 829, 893, 922, 928):
  1. Condition `b)` in Theorem 6 (Eq. (48)), Corollary 3 (Eq. (54)), and Theorem 7 (Eq. (55))
     writes $\sigma_1 \ne \sigma_2 \ne 0$, whereas Eqs. (51), (53), and (59) divide by
     $\sigma_1^2 - \sigma_2^2$. At $\sigma_1 = 1$, $\sigma_2 = -1$ ($\sigma_1^2 = \sigma_2^2 = 1$),
     spatially even martingale generators refute literal `b) → c)`: `scaledHermite 4 t x` in
     Theorem 6 (Eq. (48)) and Corollary 3 (Eq. (54))
     (`exists_twoScale_sub_integral_martingale_neg_scale_counterexample`), and $\frac{1}{4}(e^{x -
     t/2} + e^{-x - t/2}) + \frac{1}{4}(e^{2x - 2t} + e^{-2x - 2t})$ in Theorem 7 (Eq. (55))
     (`exists_twoScale_div_integral_martingale_neg_scale_counterexample`). Requiring
     $\sigma_1^2 \ne \sigma_2^2$ alongside $\sigma_1 \ne 0$, $\sigma_2 \ne 0$ restores equivalence.
  2. Condition `c)` in Theorem 7 (Eq. (55), line 928) includes $a b \ne 0$, excluding
     $f(t, x) = e^x$ ($a = 1, b = 0, \lambda = 1$) which satisfies `a)` for all $\sigma \in
     \mathbb{R}$ (`exists_twoScale_div_integral_martingale_not_mul_ne_zero`). Omitting $a b \ne 0$
     restores exact equivalence, and temporal differentiability of $f$ is unnecessary.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_06694

/-! ### 1. Analytical and Pre-Brownian Helper Lemmas -/

section Helpers

private lemma tfae_three {P₁ P₂ P₃ : Prop} (h₁₂ : P₁ → P₂) (h₂₃ : P₂ → P₃) (h₃₁ : P₃ → P₁) :
    [P₁, P₂, P₃].TFAE := by
  refine List.tfae_of_forall (b := P₃) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨fun h ↦ h₂₃ (h₁₂ h), h₃₁⟩
  · exact ⟨h₂₃, fun h ↦ h₁₂ (h₃₁ h)⟩
  · exact Iff.rfl

private lemma eq_on_Ioi_of_mul_hasDerivAt {φ : ℝ → ℝ}
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ s * φ s) (φ t) t)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) : φ t₁ = φ t₂ := by
  have hderiv_zero : ∀ t : ℝ, 0 < t → HasDerivAt φ 0 t := fun t ht ↦ by
    have hdiv : HasDerivAt (fun s : ℝ ↦ (s * φ s) / s) ((φ t * t - t * φ t * 1) / t ^ 2) t :=
      (hφ t ht).div (hasDerivAt_id t) ht.ne'
    have hev : φ =ᶠ[𝓝 t] fun s : ℝ ↦ (s * φ s) / s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact (mul_div_cancel_left₀ (φ s) hs.ne').symm
    exact (hdiv.congr_of_eventuallyEq hev).congr_deriv (by ring)
  let ψ : ℝ → ℝ := fun u ↦ φ (Real.exp u)
  have hψ : ∀ u : ℝ, HasDerivAt ψ 0 u := fun u ↦
    ((hderiv_zero (Real.exp u) (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u)).congr_deriv
      (zero_mul _)
  simpa only [ψ, Real.exp_log ht₁, Real.exp_log ht₂] using
    is_const_of_deriv_eq_zero (fun u ↦ (hψ u).differentiableAt) (fun u ↦ (hψ u).deriv)
      (Real.log t₁) (Real.log t₂)

private lemma eq_at_zero_of_forall_pos_of_continuous {g₁ g₂ : ℝ≥0 → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hpos : ∀ t : ℝ≥0, 0 < t → g₁ t = g₂ t) :
    g₁ 0 = g₂ 0 := by
  let u : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [NNReal.coe_zero] using hinv.congr fun n ↦ by simp [u]
  exact tendsto_nhds_unique ((hg₁.tendsto 0).comp hu_tendsto)
    (((hg₂.tendsto 0).comp hu_tendsto).congr fun n ↦ (hpos (u n) (by dsimp [u]; positivity)).symm)

private lemma toNNReal_coe_eq (u : ℝ≥0) : (u : ℝ).toNNReal = u := by
  ext; exact Real.coe_toNNReal (u : ℝ) u.coe_nonneg

private lemma martingale_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) (c : ℝ) :
    Martingale (fun t ω ↦ c * X t ω) ℱ P := hX.smul c

end Helpers


private lemma integral_sq_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (t : ℝ≥0) :
    ∫ ω, W t ω ^ 2 ∂P = (t : ℝ) := by
  simpa [TauCeti.Probability.integral_sq_gaussianReal] using
    (hW.hasLaw_eval t).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).aestronglyMeasurable

private lemma integrable_quad_comp_mul_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (a b c σ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ a * (σ * W t ω) ^ 2 + b * (σ * W t ω) + c) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hsq : Integrable (fun ω ↦ W t ω ^ 2) P := (hW.memLp_eval t (p := 2) (by simp)).integrable_sq
  rw [show (fun ω ↦ a * (σ * W t ω) ^ 2 + b * (σ * W t ω) + c) =
      fun ω ↦ (a * σ ^ 2) * W t ω ^ 2 + (b * σ) * W t ω + c by ext ω; ring]
  exact ((hsq.const_mul (a * σ ^ 2)).add ((hW.integrable_eval t).const_mul (b * σ))).add
    (integrable_const c)

private lemma integral_quad_comp_mul_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (a b c σ : ℝ) (t : ℝ≥0) :
    ∫ ω, (a * (σ * W t ω) ^ 2 + b * (σ * W t ω) + c) ∂P = a * σ ^ 2 * (t : ℝ) + c := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hsq : Integrable (fun ω ↦ W t ω ^ 2) P := (hW.memLp_eval t (p := 2) (by simp)).integrable_sq
  have hlin : Integrable (W t) P := hW.integrable_eval t
  let Q1 : Ω → ℝ := fun ω ↦ (a * σ ^ 2) * W t ω ^ 2
  let Q2 : Ω → ℝ := fun ω ↦ (b * σ) * W t ω
  rw [show (fun ω ↦ a * (σ * W t ω) ^ 2 + b * (σ * W t ω) + c) = fun ω ↦ (Q1 + Q2) ω + c by
      ext ω; dsimp [Q1, Q2]; ring,
    integral_add ((hsq.const_mul _).add (hlin.const_mul _)) (integrable_const c),
    show (∫ ω, (Q1 + Q2) ω ∂P) = ∫ ω, (Q1 ω + Q2 ω) ∂P from rfl,
    integral_add (hsq.const_mul _) (hlin.const_mul _),
    integral_const_mul, integral_const_mul, integral_sq_eval hW t, hW.integral_eval t,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]; ring

private lemma integral_exp_mul_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (θ : ℝ) (t : ℝ≥0) :
    ∫ ω, Real.exp (θ * W t ω) ∂P = Real.exp (θ ^ 2 * (t : ℝ) / 2) := by
  rw [show (fun ω ↦ Real.exp (θ * W t ω)) =
      fun ω ↦ Real.exp (θ ^ 2 * (t : ℝ) / 2) * exponentialMartingale θ W t ω by
    ext ω; rw [exponentialMartingale_def, ← Real.exp_add]; ring_nf,
    integral_const_mul, hW.integral_exponentialMartingale θ t, mul_one]


/-! ### 2. Additive Two-Scale Martingale Characterization -/


section AdditiveTwoScale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma sub_integral_eq_backwardHeatConv (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {σ : ℝ} (hσ : σ ≠ 0)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P)
    (hmart : Martingale (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) ℱ P)
    {t T : ℝ≥0} (ht : 0 < t) (htT : t < T) (x : ℝ) :
    f t x - (∫ ω', f t (σ * W t ω') ∂P) =
      backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) x - ∫ ω', f T (σ * W T ω') ∂P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hf_cont : ∀ s : ℝ≥0, Continuous (f s) := fun s ↦
    hf.comp (continuous_const.prodMk continuous_id)
  have hT_pos : 0 < T := ht.trans htT
  have hgauss : Integrable (f T) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)) :=
    integrable_gaussianReal_of_integrable_comp_mul_eval
      hW.toIsPreBrownianReal (hf_cont T).measurable (hInt T)
  have hce_mart := hmart.condExp_ae_eq htT.le
  have hce_sub := MeasureTheory.condExp_sub (m := ℱ t) (hInt T)
    (integrable_const (∫ ω', f T (σ * W T ω') ∂P))
  have hce_conv := condExp_comp_mul_eval_ae_eq_backwardHeatConv hW hσ (hf_cont T).measurable htT
    (hInt T)
  have hae : (fun ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) =ᵐ[P]
      fun ω ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) (σ * W t ω) -
        ∫ ω', f T (σ * W T ω') ∂P := by
    filter_upwards [hce_mart, hce_sub, hce_conv] with ω hm hs hc
    change P[fun ω' ↦ f T (σ * W T ω') - ∫ ω'', f T (σ * W T ω'') ∂P | ℱ t] ω =
      P[fun ω' ↦ f T (σ * W T ω') | ℱ t] ω -
        P[fun _ ↦ ∫ ω'', f T (σ * W T ω'') ∂P | ℱ t] ω at hs
    rw [← hm, hs, hc, condExp_const (ℱ.le t)]
  have hconv_cont : Continuous (fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y -
      ∫ ω', f T (σ * W T ω') ∂P) :=
    ((contDiff_backwardHeatConv_mul_space hT_pos hσ (hf_cont T).measurable hgauss
      (NNReal.coe_pos.mpr ht) (NNReal.coe_lt_coe.mpr htT)).continuous).sub continuous_const
  exact eq_of_ae_eq_comp_mul_eval_of_continuous hW.toIsPreBrownianReal ht hσ
    ((hf_cont t).sub continuous_const) hconv_cont hae x

private lemma smooth_and_hasDerivAt_sub_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {σ : ℝ} (hσ : σ ≠ 0)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P)
    (hmart : Martingale (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) ℱ P) :
    (∀ u : ℝ≥0, 0 < u → Differentiable ℝ (f u) ∧ Differentiable ℝ (deriv (f u))) ∧
      ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
        HasDerivAt (fun s : ℝ ↦ f s.toNNReal x - ∫ ω', f s.toNNReal (σ * W s.toNNReal ω') ∂P)
          (-(σ ^ 2 / 2 : ℝ) * deriv (deriv (f t.toNNReal)) x) t := by
  have hf_cont : ∀ s : ℝ≥0, Continuous (f s) := fun s ↦
    hf.comp (continuous_const.prodMk continuous_id)
  have hsmooth : ∀ u : ℝ≥0, 0 < u → ContDiff ℝ (⊤ : ℕ∞) (f u) := fun u hu ↦ by
    let T : ℝ≥0 := u + 1
    have huT : u < T := lt_add_of_pos_right u zero_lt_one
    have hgauss := integrable_gaussianReal_of_integrable_comp_mul_eval hW.toIsPreBrownianReal
      (hf_cont T).measurable (hInt T)
    rw [show f u = fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - u)) y +
        ((∫ ω', f u (σ * W u ω') ∂P) - ∫ ω', f T (σ * W T ω') ∂P) by
      ext y; linarith [sub_integral_eq_backwardHeatConv hW hf hσ hInt hmart hu huT y]]
    exact (contDiff_backwardHeatConv_mul_space (hu.trans huT) hσ (hf_cont T).measurable hgauss
      (NNReal.coe_pos.mpr hu) (NNReal.coe_lt_coe.mpr huT)).add contDiff_const
  refine ⟨fun u hu ↦ ⟨(hsmooth u hu).differentiable (by simp), ?_⟩, fun {t} ht x ↦ ?_⟩
  · simpa only [Function.iterate_one] using
      ((hsmooth u hu).iterate_deriv 1).differentiable (by simp)
  let T : ℝ≥0 := t.toNNReal + 1
  have ht_nn_pos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have htT_nn : t.toNNReal < T := lt_add_of_pos_right _ zero_lt_one
  have hT_pos : 0 < T := ht_nn_pos.trans htT_nn
  have htT : t < (T : ℝ) := by
    simpa only [Real.coe_toNNReal t ht.le] using NNReal.coe_lt_coe.mpr htT_nn
  have hgauss := integrable_gaussianReal_of_integrable_comp_mul_eval hW.toIsPreBrownianReal
    (hf_cont T).measurable (hInt T)
  have htime := (differentiableAt_backwardHeatConv_mul_time hT_pos hσ (hf_cont T).measurable
    hgauss ht htT x).hasDerivAt.sub_const (∫ ω', f T (σ * W T ω') ∂P)
  have hpde := backwardHeatConv_mul_heat_eq hT_pos hσ (hf_cont T).measurable hgauss ht htT x
  have hxx : deriv (deriv (fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y)) x =
      deriv (deriv (f t.toNNReal)) x := by
    have hfun : f t.toNNReal = fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y +
        ((∫ ω', f t.toNNReal (σ * W t.toNNReal ω') ∂P) - ∫ ω', f T (σ * W T ω') ∂P) := by
      ext y; have hy := sub_integral_eq_backwardHeatConv hW hf hσ hInt hmart ht_nn_pos htT_nn y
      rw [Real.coe_toNNReal t ht.le] at hy; linarith
    rw [hfun, show deriv (fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y +
        ((∫ ω', f t.toNNReal (σ * W t.toNNReal ω') ∂P) - ∫ ω', f T (σ * W T ω') ∂P)) =
        deriv (fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y) from
      funext fun _ ↦ deriv_add_const _]
  have hev : (fun s : ℝ ↦ f s.toNNReal x - ∫ ω', f s.toNNReal (σ * W s.toNNReal ω') ∂P) =ᶠ[𝓝 t]
      fun s : ℝ ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - s)) x -
        ∫ ω', f T (σ * W T ω') ∂P := by
    filter_upwards [Ioo_mem_nhds ht htT] with s hs
    have hsT_nn : s.toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2
    simpa only [Real.coe_toNNReal s hs.1.le] using sub_integral_eq_backwardHeatConv hW hf hσ
      hInt hmart (Real.toNNReal_pos.mpr hs.1) hsT_nn x
  exact (htime.congr_of_eventuallyEq hev).congr_deriv (by rw [← hxx]; linarith)

private lemma exists_quadratic_of_twoScale_sub_integral_martingale
    (hW : IsFilteredPreBrownianReal ℱ W P) {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hσ₁₂ : σ₁ ^ 2 ≠ σ₂ ^ 2)
    (hInt₁ : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * W t ω)) P)
    (hInt₂ : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * W t ω)) P)
    (hmart₁ : Martingale (fun t ω ↦ f t (σ₁ * W t ω) - ∫ ω', f t (σ₁ * W t ω') ∂P) ℱ P)
    (hmart₂ : Martingale (fun t ω ↦ f t (σ₂ * W t ω) - ∫ ω', f t (σ₂ * W t ω') ∂P) ℱ P) :
    ∃ a b : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = a * x ^ 2 + b * x + f t 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hsmooth₁, hderiv₁⟩ := smooth_and_hasDerivAt_sub_integral hW hf hσ₁ hInt₁ hmart₁
  obtain ⟨_, hderiv₂⟩ := smooth_and_hasDerivAt_sub_integral hW hf hσ₂ hInt₂ hmart₂
  let g (σ : ℝ) (u : ℝ≥0) : ℝ := ∫ ω', f u (σ * W u ω') ∂P
  have hdiff_g : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ g σ₁ s.toNNReal - g σ₂ s.toNNReal)
        (((σ₁ ^ 2 - σ₂ ^ 2) / 2) * deriv (deriv (f t.toNNReal)) x) t := fun {t} ht x ↦ by
    have hsub := (hderiv₂ ht x).sub (hderiv₁ ht x)
    have hfun : ((fun s : ℝ ↦ f s.toNNReal x - g σ₂ s.toNNReal) -
        fun s : ℝ ↦ f s.toNNReal x - g σ₁ s.toNNReal) =
        fun s : ℝ ↦ g σ₁ s.toNNReal - g σ₂ s.toNNReal := by
      ext s; simp only [Pi.sub_apply]; ring
    rw [hfun] at hsub; exact hsub.congr_deriv (by ring)
  have hdiff_ne : σ₁ ^ 2 - σ₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hσ₁₂
  let a_fn : ℝ≥0 → ℝ := fun u ↦ deriv (deriv (f u)) 0 / 2
  let b_fn : ℝ≥0 → ℝ := fun u ↦ (f u 1 - f u (-1)) / 2
  have hquad_pos : ∀ u : ℝ≥0, 0 < u → ∀ x : ℝ,
      f u x = a_fn u * x ^ 2 + b_fn u * x + f u 0 := fun u hu x ↦ by
    have hu_real : 0 < (u : ℝ) := NNReal.coe_pos.mpr hu
    have hxx_const : ∀ y : ℝ, deriv (deriv (f u)) y = 2 * a_fn u := fun y ↦ by
      have huniq := (hdiff_g hu_real y).unique (hdiff_g hu_real 0)
      rw [toNNReal_coe_eq] at huniq
      have h1 : deriv (deriv (f u)) y = deriv (deriv (f u)) 0 :=
        mul_left_cancel₀ (div_ne_zero hdiff_ne two_ne_zero) huniq
      dsimp [a_fn]; linarith
    obtain ⟨b₀, c₀, hbc⟩ := exists_quadratic_of_deriv_deriv_eq_const
      (hsmooth₁ u hu).1 (hsmooth₁ u hu).2 hxx_const
    have hc₀ : c₀ = f u 0 := by simpa using (hbc 0).symm
    have hb₀ : b₀ = b_fn u := by dsimp [b_fn]; rw [hbc 1, hbc (-1)]; ring
    rw [hbc x, hb₀, hc₀]
  have hg_pos : ∀ σ : ℝ, ∀ u : ℝ≥0, 0 < u → g σ u = a_fn u * σ ^ 2 * (u : ℝ) + f u 0 :=
    fun σ u hu ↦ by
      dsimp [g]
      rw [show (fun ω ↦ f u (σ * W u ω)) = _ from funext fun ω ↦ hquad_pos u hu (σ * W u ω)]
      exact integral_quad_comp_mul_eval hW.toIsPreBrownianReal (a_fn u) (b_fn u) (f u 0) σ u
  have ha_deriv : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ s * a_fn s.toNNReal)
      (a_fn t.toNNReal) t := fun t ht ↦ by
    have hd0 := (hdiff_g ht 0).div_const (σ₁ ^ 2 - σ₂ ^ 2)
    have hev : (fun s : ℝ ↦ (g σ₁ s.toNNReal - g σ₂ s.toNNReal) / (σ₁ ^ 2 - σ₂ ^ 2)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ s * a_fn s.toNNReal := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs_nn : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs
      rw [hg_pos σ₁ s.toNNReal hs_nn, hg_pos σ₂ s.toNNReal hs_nn, Real.coe_toNNReal s hs.le]
      field_simp [hdiff_ne]; ring
    exact (hd0.congr_of_eventuallyEq hev.symm).congr_deriv (by dsimp [a_fn]; field_simp [hdiff_ne])
  let a : ℝ := a_fn 1
  have ha_const : ∀ u : ℝ≥0, 0 < u → a_fn u = a := fun u hu ↦ by
    have hc := eq_on_Ioi_of_mul_hasDerivAt (φ := fun s : ℝ ↦ a_fn s.toNNReal) ha_deriv
      (NNReal.coe_pos.mpr hu) zero_lt_one
    rwa [toNNReal_coe_eq, Real.toNNReal_one] at hc
  have hb_le : ∀ {s u : ℝ≥0}, 0 < s → s ≤ u → b_fn s = b_fn u := fun {s u} hs hsu ↦ by
    have hu : 0 < u := hs.trans_le hsu
    have hM_eq : ∀ v : ℝ≥0, 0 < v → (fun ω ↦ f v (σ₁ * W v ω) - g σ₁ v) =
        fun ω ↦ (a * σ₁ ^ 2) * (W v ω ^ 2 - (v : ℝ)) + (σ₁ * b_fn v) * W v ω := fun v hv ↦ by
      ext ω; rw [hquad_pos v hv (σ₁ * W v ω), hg_pos σ₁ v hv, ha_const v hv]; ring
    have hN : Martingale (fun v ω ↦ (a * σ₁ ^ 2) * (W v ω ^ 2 - (v : ℝ)) +
        (σ₁ * b_fn u) * W v ω) ℱ P :=
      (martingale_const_mul hW.martingale_sq_sub (a * σ₁ ^ 2)).add
        (martingale_const_mul hW.martingale (σ₁ * b_fn u))
    have hce₁ := hmart₁.condExp_ae_eq hsu; rw [hM_eq u hu] at hce₁
    have hae_lin : (fun ω ↦ σ₁ * (b_fn u - b_fn s) * W s ω) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hce₁, hN.condExp_ae_eq hsu] with ω h1 h2
      linarith [congrFun (hM_eq s hs) ω]
    have heval := eq_of_ae_eq_comp_eval_of_continuous hW.toIsPreBrownianReal hs
      (continuous_id.const_mul (σ₁ * (b_fn u - b_fn s))) continuous_const hae_lin 1
    dsimp only [id_eq] at heval
    linarith [mul_eq_zero.mp (show σ₁ * (b_fn u - b_fn s) = 0 by linarith) |>.resolve_left hσ₁]
  let b : ℝ := b_fn 1
  have hb_const : ∀ u : ℝ≥0, 0 < u → b_fn u = b := fun u hu ↦
    (hb_le hu (le_max_left u 1)).trans (hb_le zero_lt_one (le_max_right u 1)).symm
  have hpos_all : ∀ u : ℝ≥0, 0 < u → ∀ x : ℝ, f u x = a * x ^ 2 + b * x + f u 0 := fun u hu x ↦ by
    rw [hquad_pos u hu x, ha_const u hu, hb_const u hu]
  have hf_time : ∀ y : ℝ, Continuous (fun u : ℝ≥0 ↦ f u y) := fun y ↦
    hf.comp (continuous_id.prodMk continuous_const)
  refine ⟨a, b, fun t x ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · exact eq_at_zero_of_forall_pos_of_continuous
      (g₁ := fun u ↦ f u x) (g₂ := fun u ↦ a * x ^ 2 + b * x + f u 0)
      (hf_time x) ((hf_time 0).const_add (a * x ^ 2 + b * x)) fun u hu ↦ hpos_all u hu x
  · exact hpos_all t ht_pos x

private lemma sub_integral_martingale_of_quadratic (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} {a b : ℝ} (hf_eq : ∀ (t : ℝ≥0) (x : ℝ), f t x = a * x ^ 2 + b * x + f t 0)
    (σ : ℝ) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) ℱ P := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [show (fun ω ↦ f t (σ * W t ω)) = _ from funext fun ω ↦ hf_eq t (σ * W t ω)]
    exact integrable_quad_comp_mul_eval hW.toIsPreBrownianReal a b (f t 0) σ t
  · rw [show (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) =
        fun t ω ↦ (a * σ ^ 2) * (W t ω ^ 2 - (t : ℝ)) + (b * σ) * W t ω by
      ext t ω
      have hint : (∫ ω', f t (σ * W t ω') ∂P) = a * σ ^ 2 * (t : ℝ) + f t 0 := by
        rw [show (fun ω' ↦ f t (σ * W t ω')) = _ from funext fun ω' ↦ hf_eq t (σ * W t ω')]
        exact integral_quad_comp_mul_eval hW.toIsPreBrownianReal a b (f t 0) σ t
      rw [hint, hf_eq t (σ * W t ω)]; ring]
    exact (martingale_const_mul hW.martingale_sq_sub (a * σ ^ 2)).add
      (martingale_const_mul hW.martingale (b * σ))

/-- **Two-scale characterization of additive mean-compensated Brownian martingales (`TFAE`)**: for
an `ℱ`-filtered pre-Brownian motion `W` and continuous `f : ℝ≥0 → ℝ → ℝ` (`Continuous
(Function.uncurry f)`), the following are equivalent: (1) for every `σ : ℝ`, `f t (σ * W t)` is
`P`-integrable and `t ↦ f t (σ * W t) - E[f t (σ * W t)]` is a martingale; (2) the same holds for
two nonzero `σ₁, σ₂` with `σ₁ ^ 2 ≠ σ₂ ^ 2`; (3) `f t x = a * x ^ 2 + b * x + f t 0` for some
`a, b : ℝ`. -/
theorem twoScale_sub_integral_martingale_tfae (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    [∀ σ : ℝ, (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) ℱ P,
      ∃ σ₁ σ₂ : ℝ, σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ^ 2 ≠ σ₂ ^ 2 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * W t ω)) P) ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ₁ * W t ω) - ∫ ω', f t (σ₁ * W t ω') ∂P) ℱ P ∧
        Martingale (fun t ω ↦ f t (σ₂ * W t ω) - ∫ ω', f t (σ₂ * W t ω') ∂P) ℱ P,
      ∃ a b : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = a * x ^ 2 + b * x + f t 0].TFAE :=
  tfae_three
    (fun hall ↦ ⟨1, 2, one_ne_zero, two_ne_zero, by norm_num,
      (hall 1).1, (hall 2).1, (hall 1).2, (hall 2).2⟩)
    (fun ⟨σ₁, σ₂, hσ₁, hσ₂, hσ₁₂, hI₁, hI₂, hm₁, hm₂⟩ ↦
      exists_quadratic_of_twoScale_sub_integral_martingale hW hf hσ₁ hσ₂ hσ₁₂ hI₁ hI₂ hm₁ hm₂)
    (fun ⟨a, b, hab⟩ σ ↦ sub_integral_martingale_of_quadratic hW hab σ)

/-- Equivalence between the two-volatility compensated martingale condition (`σ₁ ≠ 0`, `σ₂ ≠ 0`,
`σ₁ ^ 2 ≠ σ₂ ^ 2`) and `f t x = a * x ^ 2 + b * x + f t 0` for continuous `f`. -/
theorem twoScale_sub_integral_martingale_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∃ σ₁ σ₂ : ℝ, σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ^ 2 ≠ σ₂ ^ 2 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * W t ω)) P) ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ₁ * W t ω) - ∫ ω', f t (σ₁ * W t ω') ∂P) ℱ P ∧
        Martingale (fun t ω ↦ f t (σ₂ * W t ω) - ∫ ω', f t (σ₂ * W t ω') ∂P) ℱ P) ↔
      ∃ a b : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = a * x ^ 2 + b * x + f t 0 :=
  (twoScale_sub_integral_martingale_tfae hW hf).out 2 3

/-- Equivalence between the all-volatility compensated martingale condition (`∀ σ : ℝ`) and
`f t x = a * x ^ 2 + b * x + f t 0` for continuous `f`. -/
theorem forall_scale_sub_integral_martingale_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∀ σ : ℝ, (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) ℱ P) ↔
      ∃ a b : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = a * x ^ 2 + b * x + f t 0 :=
  (twoScale_sub_integral_martingale_tfae hW hf).out 1 3

end AdditiveTwoScale

/-! ### 3. Uncompensated Two-Scale Martingale Characterization -/

section UncompensatedTwoScale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma integral_martingale_comp_mul_eval_eq_zero_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} {σ : ℝ} (hmart : Martingale (fun t ω ↦ f t (σ * W t ω)) ℱ P) (t : ℝ≥0) :
    ∫ ω, f t (σ * W t ω) ∂P = f 0 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hset; rw [← hset]
  have hae : (fun ω ↦ f 0 (σ * W 0 ω)) =ᵐ[P] fun _ ↦ f 0 0 := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω; rw [hω, mul_zero]
  rw [integral_congr_ae hae, integral_const]; simp only [probReal_univ, smul_eq_mul, one_mul]

/-- **Two-scale characterization of uncompensated time-dependent Brownian martingales (`TFAE`)**:
for an `ℱ`-filtered pre-Brownian motion `W` and a continuous function
`f : ℝ≥0 → ℝ → ℝ` (`Continuous (Function.uncurry f)`), the following are equivalent:
1. For every `σ ≠ 0`, `t ↦ f t (σ * W t)` is an `(ℱ, P)`-martingale;
2. There exist `σ₁ ≠ 0` and `σ₂ ≠ 0` with `σ₁ ^ 2 ≠ σ₂ ^ 2` such that `t ↦ f t (σ₁ * W t)` and
   `t ↦ f t (σ₂ * W t)` are `(ℱ, P)`-martingales;
3. There exist constants `b, c : ℝ` such that `f t x = b * x + c` for all `t : ℝ≥0` and `x : ℝ`. -/
theorem twoScale_martingale_tfae (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    [∀ σ : ℝ, σ ≠ 0 → Martingale (fun t ω ↦ f t (σ * W t ω)) ℱ P,
      ∃ σ₁ σ₂ : ℝ, σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ^ 2 ≠ σ₂ ^ 2 ∧
        Martingale (fun t ω ↦ f t (σ₁ * W t ω)) ℱ P ∧
        Martingale (fun t ω ↦ f t (σ₂ * W t ω)) ℱ P,
      ∃ b c : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = b * x + c].TFAE := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  refine tfae_three
    (fun hall ↦ ⟨1, 2, one_ne_zero, two_ne_zero, by norm_num, hall 1 one_ne_zero,
      hall 2 two_ne_zero⟩)
    (fun ⟨σ₁, σ₂, hσ₁, hσ₂, hσ₁₂, hm₁, hm₂⟩ ↦ ?_) (fun ⟨b, c, hbc⟩ σ _ ↦ ?_)
  · have hm_sub : ∀ {σ : ℝ}, Martingale (fun t ω ↦ f t (σ * W t ω)) ℱ P →
        Martingale (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) ℱ P := fun {σ} hm ↦ by
      rw [show (fun t ω ↦ f t (σ * W t ω) - ∫ ω', f t (σ * W t ω') ∂P) =
          fun t ω ↦ f t (σ * W t ω) - f 0 0 by
        ext t ω; rw [integral_martingale_comp_mul_eval_eq_zero_zero hW hm t]]
      exact hm.sub (martingale_const ℱ P (f 0 0))
    obtain ⟨a, b, hab⟩ := (twoScale_sub_integral_martingale_iff hW hf).mp
      ⟨σ₁, σ₂, hσ₁, hσ₂, hσ₁₂, hm₁.integrable, hm₂.integrable, hm_sub hm₁, hm_sub hm₂⟩
    have hmean : ∀ {σ : ℝ}, Martingale (fun t ω ↦ f t (σ * W t ω)) ℱ P →
        ∀ t : ℝ≥0, a * σ ^ 2 * (t : ℝ) + f t 0 = f 0 0 := fun {σ} hm t ↦ by
      have h1 := integral_martingale_comp_mul_eval_eq_zero_zero hW hm t
      have h2 : ∫ ω, f t (σ * W t ω) ∂P = a * σ ^ 2 * (t : ℝ) + f t 0 := by
        rw [show (fun ω ↦ f t (σ * W t ω)) = _ from funext fun ω ↦ hab t (σ * W t ω)]
        exact integral_quad_comp_mul_eval hW.toIsPreBrownianReal a b (f t 0) σ t
      linarith
    have ha_zero : a = 0 := by
      have h1 := hmean hm₁ 1; have h2 := hmean hm₂ 1
      simp only [NNReal.coe_one, mul_one] at h1 h2
      exact mul_eq_zero.mp (show a * (σ₁ ^ 2 - σ₂ ^ 2) = 0 by linarith) |>.resolve_right
        (sub_ne_zero.mpr hσ₁₂)
    refine ⟨b, f 0 0, fun t x ↦ ?_⟩
    have ht := hmean hm₁ t; rw [ha_zero] at ht; rw [hab t x, ha_zero]; linarith
  · rw [show (fun t ω ↦ f t (σ * W t ω)) = fun t ω ↦ (b * σ) * W t ω + c by
      ext t ω; rw [hbc t (σ * W t ω)]; ring]
    exact (martingale_const_mul hW.martingale (b * σ)).add (martingale_const ℱ P c)

/-- Equivalence between the two-volatility uncompensated martingale condition (`σ₁ ≠ 0`, `σ₂ ≠ 0`,
`σ₁ ^ 2 ≠ σ₂ ^ 2`) and the time-independent affine form `f t x = b * x + c` for continuous
`f : ℝ≥0 → ℝ → ℝ`. -/
theorem twoScale_martingale_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∃ σ₁ σ₂ : ℝ, σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ^ 2 ≠ σ₂ ^ 2 ∧
        Martingale (fun t ω ↦ f t (σ₁ * W t ω)) ℱ P ∧
        Martingale (fun t ω ↦ f t (σ₂ * W t ω)) ℱ P) ↔
      ∃ b c : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = b * x + c :=
  (twoScale_martingale_tfae hW hf).out 2 3

/-- Equivalence between the all-nonzero-volatility uncompensated martingale condition (`∀ σ ≠ 0`)
and the time-independent affine form `f t x = b * x + c` for continuous `f : ℝ≥0 → ℝ → ℝ`. -/
theorem forall_scale_martingale_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∀ σ : ℝ, σ ≠ 0 → Martingale (fun t ω ↦ f t (σ * W t ω)) ℱ P) ↔
      ∃ b c : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = b * x + c :=
  (twoScale_martingale_tfae hW hf).out 1 3

end UncompensatedTwoScale

/-! ### 4. Multiplicative Two-Scale Martingale Characterization -/

section MultiplicativeTwoScale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma div_integral_eq_backwardHeatConv (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {σ : ℝ} (hσ : σ ≠ 0)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P)
    (hmart : Martingale (fun t ω ↦ f t (σ * W t ω) / ∫ ω', f t (σ * W t ω') ∂P) ℱ P)
    {t T : ℝ≥0} (ht : 0 < t) (htT : t < T) (x : ℝ) :
    f t x / (∫ ω', f t (σ * W t ω') ∂P) =
      backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) x / ∫ ω', f T (σ * W T ω') ∂P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hf_cont : ∀ s : ℝ≥0, Continuous (f s) := fun s ↦
    hf.comp (continuous_const.prodMk continuous_id)
  have hgauss := integrable_gaussianReal_of_integrable_comp_mul_eval hW.toIsPreBrownianReal
    (hf_cont T).measurable (hInt T)
  let cT : ℝ := (∫ ω', f T (σ * W T ω') ∂P)⁻¹
  have hae : (fun ω ↦ f t (σ * W t ω) / ∫ ω', f t (σ * W t ω') ∂P) =ᵐ[P]
      fun ω ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) (σ * W t ω) /
        ∫ ω', f T (σ * W T ω') ∂P := by
    filter_upwards [hmart.condExp_ae_eq htT.le,
      condExp_smul (μ := P) cT (fun ω ↦ f T (σ * W T ω)) (ℱ t),
      condExp_comp_mul_eval_ae_eq_backwardHeatConv hW hσ (hf_cont T).measurable htT (hInt T)]
      with ω hm hs hc
    rw [show (fun ω' ↦ f T (σ * W T ω') / ∫ ω'', f T (σ * W T ω'') ∂P) =
        cT • fun ω' ↦ f T (σ * W T ω') by
      ext ω'; simp only [cT, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]] at hm
    dsimp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [← hm, hs, hc]; simp only [cT, div_eq_inv_mul]
  have hconv_cont : Continuous (fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y /
      ∫ ω', f T (σ * W T ω') ∂P) :=
    ((contDiff_backwardHeatConv_mul_space (ht.trans htT) hσ (hf_cont T).measurable hgauss
      (NNReal.coe_pos.mpr ht) (NNReal.coe_lt_coe.mpr htT)).continuous).div_const _
  exact eq_of_ae_eq_comp_mul_eval_of_continuous hW.toIsPreBrownianReal ht hσ
    ((hf_cont t).div_const _) hconv_cont hae x

private lemma smooth_and_hasDerivAt_log_div_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) {σ : ℝ} (hσ : σ ≠ 0)
    (hInt : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P)
    (hmart : Martingale (fun t ω ↦ f t (σ * W t ω) / ∫ ω', f t (σ * W t ω') ∂P) ℱ P) :
    (∀ u : ℝ≥0, 0 < u → Differentiable ℝ (f u) ∧ Differentiable ℝ (deriv (f u))) ∧
      ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
        HasDerivAt
          (fun s : ℝ ↦ Real.log (f s.toNNReal x / ∫ ω', f s.toNNReal (σ * W s.toNNReal ω') ∂P))
          (-(σ ^ 2 / 2 : ℝ) * (deriv (deriv (f t.toNNReal)) x / f t.toNNReal x)) t := by
  have hf_cont : ∀ s : ℝ≥0, Continuous (f s) := fun s ↦
    hf.comp (continuous_const.prodMk continuous_id)
  let g : ℝ≥0 → ℝ := fun u ↦ ∫ ω', f u (σ * W u ω') ∂P
  have hg_pos : ∀ u : ℝ≥0, 0 < g u := fun u ↦
    integral_comp_eval_pos
      hW.toIsPreBrownianReal (f := fun z ↦ f u (σ * z)) (fun z ↦ hf_pos u (σ * z)) (hInt u)
  have hsmooth : ∀ u : ℝ≥0, 0 < u → ContDiff ℝ (⊤ : ℕ∞) (f u) := fun u hu ↦ by
    let T : ℝ≥0 := u + 1
    have huT : u < T := lt_add_of_pos_right u zero_lt_one
    have hgauss := integrable_gaussianReal_of_integrable_comp_mul_eval hW.toIsPreBrownianReal
      (hf_cont T).measurable (hInt T)
    rw [show f u = fun y ↦ (g u / g T) * backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - u)) y by
      ext y; have hy := div_integral_eq_backwardHeatConv hW hf hσ hInt hmart hu huT y
      change f u y / g u = backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - u)) y / g T at hy
      rw [div_eq_iff (hg_pos u).ne'] at hy; rw [hy]; ring]
    exact contDiff_const.mul (contDiff_backwardHeatConv_mul_space (hu.trans huT) hσ
      (hf_cont T).measurable hgauss (NNReal.coe_pos.mpr hu) (NNReal.coe_lt_coe.mpr huT))
  refine ⟨fun u hu ↦ ⟨(hsmooth u hu).differentiable (by simp), ?_⟩, fun {t} ht x ↦ ?_⟩
  · simpa only [Function.iterate_one] using
      ((hsmooth u hu).iterate_deriv 1).differentiable (by simp)
  let T : ℝ≥0 := t.toNNReal + 1
  have ht_nn_pos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have htT_nn : t.toNNReal < T := lt_add_of_pos_right _ zero_lt_one
  have hT_pos : 0 < T := ht_nn_pos.trans htT_nn
  have htT : t < (T : ℝ) := by
    simpa only [Real.coe_toNNReal t ht.le] using NNReal.coe_lt_coe.mpr htT_nn
  have hgauss := integrable_gaussianReal_of_integrable_comp_mul_eval hW.toIsPreBrownianReal
    (hf_cont T).measurable (hInt T)
  have hval_t : backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) x / g T =
      f t.toNNReal x / g t.toNNReal := by
    simpa only [Real.coe_toNNReal t ht.le] using
      (div_integral_eq_backwardHeatConv hW hf hσ hInt hmart ht_nn_pos htT_nn x).symm
  have hpos_val : 0 < backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) x / g T := by
    rw [hval_t]; exact div_pos (hf_pos t.toNNReal x) (hg_pos t.toNNReal)
  have htime_div := ((differentiableAt_backwardHeatConv_mul_time hT_pos hσ (hf_cont T).measurable
    hgauss ht htT x).hasDerivAt).div_const (g T)
  have hpde := backwardHeatConv_mul_heat_eq hT_pos hσ (hf_cont T).measurable hgauss ht htT x
  have hxx : deriv (deriv (fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y)) x =
      (g T / g t.toNNReal) * deriv (deriv (f t.toNNReal)) x := by
    have hfun : (fun y ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y) =
        fun y ↦ (g T / g t.toNNReal) * f t.toNNReal y := by
      ext y; have hy := div_integral_eq_backwardHeatConv hW hf hσ hInt hmart ht_nn_pos htT_nn y
      rw [Real.coe_toNNReal t ht.le] at hy
      change f t.toNNReal y / g t.toNNReal =
        backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - t)) y / g T at hy
      have hneT : g T ≠ 0 := (hg_pos T).ne'
      field_simp [hneT] at hy ⊢; linarith
    rw [hfun, deriv_const_mul_field', deriv_const_mul_field]
  have hev : (fun s : ℝ ↦ Real.log (f s.toNNReal x / g s.toNNReal)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.log (backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - s)) x / g T) := by
    filter_upwards [Ioo_mem_nhds ht htT] with s hs
    have hsT_nn : s.toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2
    congr 1; simpa only [Real.coe_toNNReal s hs.1.le] using
      div_integral_eq_backwardHeatConv hW hf hσ hInt hmart (Real.toNNReal_pos.mpr hs.1) hsT_nn x
  refine ((htime_div.log hpos_val.ne').congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show deriv (fun s : ℝ ↦ backwardHeatConv (f T) (σ ^ 2 * ((T : ℝ) - s)) x) t =
      -(σ ^ 2 / 2 : ℝ) * ((g T / g t.toNNReal) * deriv (deriv (f t.toNNReal)) x) by
    rw [← hxx]; linarith, hval_t]
  have hne_gT : g T ≠ 0 := (hg_pos T).ne'; have hne_gt : g t.toNNReal ≠ 0 := (hg_pos t.toNNReal).ne'
  have hne_f : f t.toNNReal x ≠ 0 := (hf_pos t.toNNReal x).ne'
  field_simp [hne_gT, hne_gt, hne_f]

private lemma exists_const_eigenvalue_of_twoScale_div_integral
    (hW : IsFilteredPreBrownianReal ℱ W P) {f : ℝ≥0 → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hσ₁₂ : σ₁ ^ 2 ≠ σ₂ ^ 2)
    (hInt₁ : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * W t ω)) P)
    (hInt₂ : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * W t ω)) P)
    (hmart₁ : Martingale (fun t ω ↦ f t (σ₁ * W t ω) / ∫ ω', f t (σ₁ * W t ω') ∂P) ℱ P)
    (hmart₂ : Martingale (fun t ω ↦ f t (σ₂ * W t ω) / ∫ ω', f t (σ₂ * W t ω') ∂P) ℱ P) :
    ∃ q₀ ≥ (0 : ℝ), ∀ u : ℝ≥0, 0 < u →
      (∫ ω', f u (σ₁ * W u ω') ∂P = f u 0 * Real.exp (σ₁ ^ 2 * q₀ * (u : ℝ) / 2)) ∧
      ∃ A ≥ 0, ∃ B ≥ 0, A + B = f u 0 ∧
        ∀ x : ℝ, f u x = A * Real.exp (√q₀ * x) + B * Real.exp (-√q₀ * x) := by
  obtain ⟨hsmooth₁, hlog₁⟩ := smooth_and_hasDerivAt_log_div_integral hW hf hf_pos hσ₁ hInt₁ hmart₁
  obtain ⟨_, hlog₂⟩ := smooth_and_hasDerivAt_log_div_integral hW hf hf_pos hσ₂ hInt₂ hmart₂
  let g (σ : ℝ) (u : ℝ≥0) : ℝ := ∫ ω', f u (σ * W u ω') ∂P
  have hg₁_pos : ∀ u : ℝ≥0, 0 < g σ₁ u := fun u ↦
    integral_comp_eval_pos
      hW.toIsPreBrownianReal (f := fun z ↦ f u (σ₁ * z)) (fun z ↦ hf_pos u (σ₁ * z)) (hInt₁ u)
  have hg₂_pos : ∀ u : ℝ≥0, 0 < g σ₂ u := fun u ↦
    integral_comp_eval_pos
      hW.toIsPreBrownianReal (f := fun z ↦ f u (σ₂ * z)) (fun z ↦ hf_pos u (σ₂ * z)) (hInt₂ u)
  have hdiff_log : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.log (g σ₁ s.toNNReal) - Real.log (g σ₂ s.toNNReal))
        (((σ₁ ^ 2 - σ₂ ^ 2) / 2) * (deriv (deriv (f t.toNNReal)) x / f t.toNNReal x)) t :=
    fun {t} ht x ↦ by
      have hsub := (hlog₂ ht x).sub (hlog₁ ht x)
      have hev : (fun s : ℝ ↦ Real.log (g σ₁ s.toNNReal) - Real.log (g σ₂ s.toNNReal)) =ᶠ[𝓝 t]
          ((fun s : ℝ ↦ Real.log (f s.toNNReal x / g σ₂ s.toNNReal)) -
            fun s : ℝ ↦ Real.log (f s.toNNReal x / g σ₁ s.toNNReal)) := by
        filter_upwards with s; dsimp only [Pi.sub_apply]
        rw [Real.log_div (hf_pos s.toNNReal x).ne' (hg₂_pos s.toNNReal).ne',
          Real.log_div (hf_pos s.toNNReal x).ne' (hg₁_pos s.toNNReal).ne']; ring
      exact (hsub.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hdiff_ne : σ₁ ^ 2 - σ₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hσ₁₂
  let q_fn : ℝ≥0 → ℝ := fun u ↦ deriv (deriv (f u)) 0 / f u 0
  have hode_pos : ∀ u : ℝ≥0, 0 < u → ∀ x : ℝ, deriv (deriv (f u)) x = q_fn u * f u x :=
    fun u hu x ↦ by
      have huniq := (hdiff_log (NNReal.coe_pos.mpr hu) x).unique
        (hdiff_log (NNReal.coe_pos.mpr hu) 0)
      rw [toNNReal_coe_eq] at huniq
      exact (div_eq_iff (hf_pos u x).ne').mp
        (mul_left_cancel₀ (div_ne_zero hdiff_ne two_ne_zero) huniq)
  have hexp_pos : ∀ u : ℝ≥0, 0 < u → 0 ≤ q_fn u ∧ ∃ A ≥ 0, ∃ B ≥ 0, A + B = f u 0 ∧
      ∀ x : ℝ, f u x = A * Real.exp (√(q_fn u) * x) + B * Real.exp (-√(q_fn u) * x) :=
    fun u hu ↦ exists_exp_comb_of_deriv_deriv_eq_mul_of_pos (hsmooth₁ u hu).1 (hsmooth₁ u hu).2
      (hf_pos u) (hode_pos u hu)
  have hg_formula : ∀ σ : ℝ, ∀ u : ℝ≥0, 0 < u →
      g σ u = f u 0 * Real.exp (σ ^ 2 * q_fn u * (u : ℝ) / 2) := fun σ u hu ↦ by
    obtain ⟨hq_nn, A, _, B, _, hAB, hfu⟩ := hexp_pos u hu; dsimp [g]
    rw [show (fun ω ↦ f u (σ * W u ω)) = fun ω ↦ A * Real.exp ((√(q_fn u) * σ) * W u ω) +
        B * Real.exp ((-√(q_fn u) * σ) * W u ω) by ext ω; rw [hfu (σ * W u ω)]; ring_nf,
      integral_add ((hW.integrable_exp_mul_eval _ u).const_mul A)
        ((hW.integrable_exp_mul_eval _ u).const_mul B), integral_const_mul, integral_const_mul,
      integral_exp_mul_eval hW.toIsPreBrownianReal _ u, integral_exp_mul_eval
        hW.toIsPreBrownianReal _ u]
    have hsq1 : (√(q_fn u) * σ) ^ 2 = σ ^ 2 * q_fn u := by
      rw [mul_pow, Real.sq_sqrt hq_nn, mul_comm]
    rw [neg_mul, neg_sq, hsq1, ← add_mul, hAB]
  have hq_deriv : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ s * q_fn s.toNNReal)
      (q_fn t.toNNReal) t := fun t ht ↦ by
    have hd0 := (hdiff_log ht 0).div_const ((σ₁ ^ 2 - σ₂ ^ 2) / 2)
    have hev : (fun s : ℝ ↦ (Real.log (g σ₁ s.toNNReal) - Real.log (g σ₂ s.toNNReal)) /
        ((σ₁ ^ 2 - σ₂ ^ 2) / 2)) =ᶠ[𝓝 t] fun s : ℝ ↦ s * q_fn s.toNNReal := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs_nn : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs
      rw [hg_formula σ₁ s.toNNReal hs_nn, hg_formula σ₂ s.toNNReal hs_nn,
        Real.log_mul (hf_pos s.toNNReal 0).ne' (Real.exp_pos _).ne',
        Real.log_mul (hf_pos s.toNNReal 0).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, Real.coe_toNNReal s hs.le]
      field_simp [hdiff_ne]; ring
    exact (hd0.congr_of_eventuallyEq hev.symm).congr_deriv (by dsimp [q_fn]; field_simp [hdiff_ne])
  let q₀ : ℝ := q_fn 1
  have hq_const : ∀ u : ℝ≥0, 0 < u → q_fn u = q₀ := fun u hu ↦ by
    have hc := eq_on_Ioi_of_mul_hasDerivAt (φ := fun s : ℝ ↦ q_fn s.toNNReal) hq_deriv
      (NNReal.coe_pos.mpr hu) zero_lt_one
    rwa [toNNReal_coe_eq, Real.toNNReal_one] at hc
  refine ⟨q₀, (hexp_pos 1 zero_lt_one).1, fun u hu ↦
    ⟨by simpa only [hq_const u hu] using hg_formula σ₁ u hu, ?_⟩⟩
  obtain ⟨_, A, hA, B, hB, hAB, hfu⟩ := hexp_pos u hu
  exact ⟨A, hA, B, hB, hAB, fun x ↦ by simpa only [hq_const u hu] using hfu x⟩

private lemma exists_exp_comb_of_twoScale_div_integral_martingale
    (hW : IsFilteredPreBrownianReal ℱ W P) {f : ℝ≥0 → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hσ₁₂ : σ₁ ^ 2 ≠ σ₂ ^ 2)
    (hInt₁ : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * W t ω)) P)
    (hInt₂ : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * W t ω)) P)
    (hmart₁ : Martingale (fun t ω ↦ f t (σ₁ * W t ω) / ∫ ω', f t (σ₁ * W t ω') ∂P) ℱ P)
    (hmart₂ : Martingale (fun t ω ↦ f t (σ₂ * W t ω) / ∫ ω', f t (σ₂ * W t ω') ∂P) ℱ P) :
    ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b = 1 ∧ ∀ (t : ℝ≥0) (x : ℝ),
      f t x = a * f t 0 * Real.exp (lam * x) + b * f t 0 * Real.exp (-lam * x) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨q₀, hq₀_nn, hq₀_spec⟩ := exists_const_eigenvalue_of_twoScale_div_integral hW
    hf hf_pos hσ₁ hσ₂ hσ₁₂ hInt₁ hInt₂ hmart₁ hmart₂
  let g₁ (u : ℝ≥0) : ℝ := ∫ ω', f u (σ₁ * W u ω') ∂P
  let lam : ℝ := √q₀
  rcases (Real.sqrt_nonneg q₀).eq_or_lt with hlam_zero | hlam_pos
  · have hpos_const : ∀ u : ℝ≥0, 0 < u → ∀ x : ℝ, f u x = f u 0 := fun u hu x ↦ by
      obtain ⟨_, A, _, B, _, hAB, hfu⟩ := hq₀_spec u hu
      rw [hfu x, show √q₀ = 0 from hlam_zero.symm]
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, hAB]
    refine ⟨1 / 2, by positivity, 1 / 2, by positivity, 0, by ring, fun t x ↦ ?_⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    have hf_time : ∀ y : ℝ, Continuous (fun u : ℝ≥0 ↦ f u y) := fun y ↦
      hf.comp (continuous_id.prodMk continuous_const)
    have hft : f t x = f t 0 := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
      · exact eq_at_zero_of_forall_pos_of_continuous (g₁ := fun u ↦ f u x) (g₂ := fun u ↦ f u 0)
          (hf_time x) (hf_time 0) fun u hu ↦ hpos_const u hu x
      · exact hpos_const t ht_pos x
    linarith
  · have hexp_diff_ne : Real.exp lam - Real.exp (-lam) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_strictMono (by linarith : -lam < lam)).ne'
    let α_fn : ℝ≥0 → ℝ := fun u ↦
      (f u 1 / f u 0 - Real.exp (-lam)) / (Real.exp lam - Real.exp (-lam))
    have hα_spec : ∀ u : ℝ≥0, 0 < u → 0 ≤ α_fn u ∧ 0 ≤ 1 - α_fn u ∧
        ∀ x : ℝ, f u x = α_fn u * f u 0 * Real.exp (lam * x) +
          (1 - α_fn u) * f u 0 * Real.exp (-lam * x) := fun u hu ↦ by
      obtain ⟨_, A, hA, B, hB, hAB, hfu⟩ := hq₀_spec u hu
      change ∀ x : ℝ, f u x = A * Real.exp (lam * x) + B * Real.exp (-lam * x) at hfu
      have hf0_ne : f u 0 ≠ 0 := (hf_pos u 0).ne'
      have hα_eq : α_fn u = A / f u 0 := by
        dsimp [α_fn]; rw [hfu 1, mul_one, mul_one, show B = f u 0 - A by linarith]
        field_simp [hf0_ne, hexp_diff_ne]; ring
      have hβ_eq : 1 - α_fn u = B / f u 0 := by rw [hα_eq]; field_simp [hf0_ne]; linarith
      refine ⟨hα_eq ▸ div_nonneg hA (hf_pos u 0).le, hβ_eq ▸ div_nonneg hB (hf_pos u 0).le,
        fun x ↦ ?_⟩
      rw [hβ_eq, hα_eq, div_mul_cancel₀ A hf0_ne, div_mul_cancel₀ B hf0_ne]; exact hfu x
    have hα_le : ∀ {s u : ℝ≥0}, 0 < s → s ≤ u → α_fn s = α_fn u := fun {s u} hs hsu ↦ by
      have hu : 0 < u := hs.trans_le hsu
      have hN_eq : ∀ v : ℝ≥0, 0 < v → (fun ω ↦ f v (σ₁ * W v ω) / g₁ v) = fun ω ↦
          α_fn v * exponentialMartingale (lam * σ₁) W v ω +
            (1 - α_fn v) * exponentialMartingale (-(lam * σ₁)) W v ω := fun v hv ↦ by
        ext ω; rw [(hα_spec v hv).2.2 (σ₁ * W v ω), show g₁ v = _ from (hq₀_spec v hv).1]
        have h1 : (lam * σ₁) ^ 2 = σ₁ ^ 2 * q₀ := by rw [mul_pow, Real.sq_sqrt hq₀_nn, mul_comm]
        rw [exponentialMartingale_def, exponentialMartingale_def, Real.exp_sub, Real.exp_sub,
          neg_sq, h1, show lam * (σ₁ * W v ω) = lam * σ₁ * W v ω by ring,
          show -lam * (σ₁ * W v ω) = -(lam * σ₁) * W v ω by ring]
        have hf0_ne : f v 0 ≠ 0 := (hf_pos v 0).ne'
        have hexp_ne : Real.exp (σ₁ ^ 2 * q₀ * (v : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hf0_ne, hexp_ne]
      have hM_comb : Martingale (fun v ω ↦ α_fn u * exponentialMartingale (lam * σ₁) W v ω +
          (1 - α_fn u) * exponentialMartingale (-(lam * σ₁)) W v ω) ℱ P :=
        (martingale_const_mul (hW.martingale_exponentialMartingale (lam * σ₁)) (α_fn u)).add
          (martingale_const_mul (hW.martingale_exponentialMartingale (-(lam * σ₁))) (1 - α_fn u))
      have hce₁ := hmart₁.condExp_ae_eq hsu
      change P[fun ω ↦ f u (σ₁ * W u ω) / g₁ u | ℱ s] =ᵐ[P]
        fun ω ↦ f s (σ₁ * W s ω) / g₁ s at hce₁
      rw [hN_eq u hu] at hce₁
      have hae_diff : (fun ω ↦ (α_fn u - α_fn s) *
          (Real.exp (lam * σ₁ * W s ω - (lam * σ₁) ^ 2 * (s : ℝ) / 2) -
            Real.exp (-(lam * σ₁) * W s ω - (-(lam * σ₁)) ^ 2 * (s : ℝ) / 2))) =ᵐ[P]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hce₁, hM_comb.condExp_ae_eq hsu] with ω h1 h2
        rw [congrFun (hN_eq s hs) ω] at h1
        rw [exponentialMartingale_def, exponentialMartingale_def] at h1 h2; linarith
      let φ : ℝ → ℝ := fun x ↦ (α_fn u - α_fn s) *
        (Real.exp (lam * σ₁ * x - (lam * σ₁) ^ 2 * (s : ℝ) / 2) -
          Real.exp (-(lam * σ₁) * x - (-(lam * σ₁)) ^ 2 * (s : ℝ) / 2))
      have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
      have heval := eq_of_ae_eq_comp_eval_of_continuous
        hW.toIsPreBrownianReal hs hφ_cont continuous_const hae_diff 1
      dsimp only [φ] at heval
      have hexp_ne_at_one : Real.exp (lam * σ₁ * 1 - (lam * σ₁) ^ 2 * (s : ℝ) / 2) -
          Real.exp (-(lam * σ₁) * 1 - (-(lam * σ₁)) ^ 2 * (s : ℝ) / 2) ≠ 0 := by
        refine sub_ne_zero.mpr (Real.exp_injective.ne ?_)
        rw [neg_sq]; intro heq; exact mul_ne_zero hlam_pos.ne' hσ₁ (by linarith)
      linarith [mul_eq_zero.mp heval |>.resolve_right hexp_ne_at_one]
    let a : ℝ := α_fn 1; let b : ℝ := 1 - α_fn 1
    have ha_const : ∀ u : ℝ≥0, 0 < u → α_fn u = a := fun u hu ↦
      (hα_le hu (le_max_left u 1)).trans (hα_le zero_lt_one (le_max_right u 1)).symm
    have hpos_all : ∀ u : ℝ≥0, 0 < u → ∀ x : ℝ,
        f u x = a * f u 0 * Real.exp (lam * x) + b * f u 0 * Real.exp (-lam * x) := fun u hu x ↦ by
      have hx := (hα_spec u hu).2.2 x; rwa [ha_const u hu] at hx
    have hf_time : ∀ y : ℝ, Continuous (fun u : ℝ≥0 ↦ f u y) := fun y ↦
      hf.comp (continuous_id.prodMk continuous_const)
    refine ⟨a, (hα_spec 1 zero_lt_one).1, b, (hα_spec 1 zero_lt_one).2.1, lam,
      by dsimp [a, b]; ring, fun t x ↦ ?_⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · exact eq_at_zero_of_forall_pos_of_continuous (g₁ := fun u ↦ f u x)
        (g₂ := fun u ↦ a * f u 0 * Real.exp (lam * x) + b * f u 0 * Real.exp (-lam * x))
        (hf_time x) (((hf_time 0).const_mul a).mul continuous_const |>.add
          (((hf_time 0).const_mul b).mul continuous_const)) fun u hu ↦ hpos_all u hu x
    · exact hpos_all t ht_pos x

private lemma div_integral_martingale_of_exp_comb (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) {a b lam : ℝ} (hab : a + b = 1)
    (hf_eq : ∀ (t : ℝ≥0) (x : ℝ),
      f t x = a * f t 0 * Real.exp (lam * x) + b * f t 0 * Real.exp (-lam * x)) (σ : ℝ) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (σ * W t ω) / ∫ ω', f t (σ * W t ω') ∂P) ℱ P := by
  have hrew : ∀ t : ℝ≥0, (fun ω ↦ f t (σ * W t ω)) = fun ω ↦
      (a * f t 0) * Real.exp ((lam * σ) * W t ω) +
        (b * f t 0) * Real.exp ((-(lam * σ)) * W t ω) := fun t ↦ by
    ext ω; rw [hf_eq t (σ * W t ω)]; ring_nf
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [hrew t]
    exact ((hW.integrable_exp_mul_eval (lam * σ) t).const_mul (a * f t 0)).add
      ((hW.integrable_exp_mul_eval (-(lam * σ)) t).const_mul (b * f t 0))
  · rw [show (fun t ω ↦ f t (σ * W t ω) / ∫ ω', f t (σ * W t ω') ∂P) =
        fun t ω ↦ a * exponentialMartingale (lam * σ) W t ω +
          b * exponentialMartingale (-(lam * σ)) W t ω by
      ext t ω
      have hmean : (∫ ω', f t (σ * W t ω') ∂P) =
          f t 0 * Real.exp ((lam * σ) ^ 2 * (t : ℝ) / 2) := by
        rw [hrew t, integral_add ((hW.integrable_exp_mul_eval (lam * σ) t).const_mul _)
          ((hW.integrable_exp_mul_eval (-(lam * σ)) t).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_exp_mul_eval hW.toIsPreBrownianReal (lam * σ) t, integral_exp_mul_eval
            hW.toIsPreBrownianReal (-(lam * σ)) t, neg_sq]
        linear_combination f t 0 * Real.exp ((lam * σ) ^ 2 * (t : ℝ) / 2) * hab
      rw [hmean, hf_eq t (σ * W t ω), exponentialMartingale_def, exponentialMartingale_def,
        neg_sq, Real.exp_sub, Real.exp_sub, show lam * (σ * W t ω) = lam * σ * W t ω by ring,
        show -lam * (σ * W t ω) = -(lam * σ) * W t ω by ring]
      have hf0_ne : f t 0 ≠ 0 := (hf_pos t 0).ne'
      have hexp_ne : Real.exp ((lam * σ) ^ 2 * (t : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hf0_ne, hexp_ne]]
    exact (martingale_const_mul (hW.martingale_exponentialMartingale (lam * σ)) a).add
      (martingale_const_mul (hW.martingale_exponentialMartingale (-(lam * σ))) b)

/-- **Two-scale characterization of multiplicative mean-normalized Brownian martingales (`TFAE`)**:
for an `ℱ`-filtered pre-Brownian motion `W` and continuous strictly positive `f : ℝ≥0 → ℝ → ℝ`
(without temporal differentiability), the following are equivalent: (1) for every `σ : ℝ`,
`f t (σ * W t)` is `P`-integrable and `t ↦ f t (σ * W t) / E[f t (σ * W t)]` is a martingale;
(2) the same holds for two nonzero `σ₁, σ₂` with `σ₁ ^ 2 ≠ σ₂ ^ 2`; (3) `f t x =
a * f t 0 * exp (lam * x) + b * f t 0 * exp (-lam * x)` for some `a, b ≥ 0` (`a + b = 1`) and
`lam : ℝ`. -/
theorem twoScale_div_integral_martingale_tfae (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) :
    [∀ σ : ℝ, (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ * W t ω) / ∫ ω', f t (σ * W t ω') ∂P) ℱ P,
      ∃ σ₁ σ₂ : ℝ, σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ^ 2 ≠ σ₂ ^ 2 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * W t ω)) P) ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ₁ * W t ω) / ∫ ω', f t (σ₁ * W t ω') ∂P) ℱ P ∧
        Martingale (fun t ω ↦ f t (σ₂ * W t ω) / ∫ ω', f t (σ₂ * W t ω') ∂P) ℱ P,
      ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b = 1 ∧ ∀ (t : ℝ≥0) (x : ℝ),
        f t x = a * f t 0 * Real.exp (lam * x) + b * f t 0 * Real.exp (-lam * x)].TFAE :=
  tfae_three
    (fun hall ↦ ⟨1, 2, one_ne_zero, two_ne_zero, by norm_num,
      (hall 1).1, (hall 2).1, (hall 1).2, (hall 2).2⟩)
    (fun ⟨σ₁, σ₂, hσ₁, hσ₂, hσ₁₂, hI₁, hI₂, hm₁, hm₂⟩ ↦
      exists_exp_comb_of_twoScale_div_integral_martingale hW hf hf_pos hσ₁ hσ₂ hσ₁₂ hI₁ hI₂ hm₁ hm₂)
    (fun ⟨a, _, b, _, lam, hab, hfeq⟩ σ ↦ div_integral_martingale_of_exp_comb hW hf_pos hab hfeq σ)

/-- Equivalence between the two-volatility normalized martingale condition (`σ₁ ≠ 0`, `σ₂ ≠ 0`,
`σ₁ ^ 2 ≠ σ₂ ^ 2`) and `f t x = a * f t 0 * exp (lam * x) + b * f t 0 * exp (-lam * x)`
(`a, b ≥ 0`, `a + b = 1`) for continuous strictly positive `f`. -/
theorem twoScale_div_integral_martingale_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) :
    (∃ σ₁ σ₂ : ℝ, σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ^ 2 ≠ σ₂ ^ 2 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * W t ω)) P) ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ₁ * W t ω) / ∫ ω', f t (σ₁ * W t ω') ∂P) ℱ P ∧
        Martingale (fun t ω ↦ f t (σ₂ * W t ω) / ∫ ω', f t (σ₂ * W t ω') ∂P) ℱ P) ↔
      ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b = 1 ∧ ∀ (t : ℝ≥0) (x : ℝ),
        f t x = a * f t 0 * Real.exp (lam * x) + b * f t 0 * Real.exp (-lam * x) :=
  (twoScale_div_integral_martingale_tfae hW hf hf_pos).out 2 3

/-- Equivalence between the all-volatility normalized martingale condition (`∀ σ : ℝ`) and
`f t x = a * f t 0 * exp (lam * x) + b * f t 0 * exp (-lam * x)` (`a, b ≥ 0`, `a + b = 1`) for
continuous strictly positive `f`. -/
theorem forall_scale_div_integral_martingale_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) :
    (∀ σ : ℝ, (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * W t ω)) P) ∧
        Martingale (fun t ω ↦ f t (σ * W t ω) / ∫ ω', f t (σ * W t ω') ∂P) ℱ P) ↔
      ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b = 1 ∧ ∀ (t : ℝ≥0) (x : ℝ),
        f t x = a * f t 0 * Real.exp (lam * x) + b * f t 0 * Real.exp (-lam * x) :=
  (twoScale_div_integral_martingale_tfae hW hf hf_pos).out 1 3

end MultiplicativeTwoScale


/-! ### 5. Sharpness Counterexamples and Concrete Witnesses on Standard Wiener Space -/


section WienerCounterexamplesAndWitnesses

/-- **Opposite-sign volatility counterexample (`σ₁ = 1`, `σ₂ = -1`) on standard Wiener space for
the additive and uncompensated two-scale characterizations**: `f t x = scaledHermite 4 t x` is
continuous on `ℝ≥0 × ℝ`, and for `σ₁ = 1`, `σ₂ = -1` (`σ₁ ≠ σ₂`, both nonzero, `σ₁ ^ 2 = σ₂ ^ 2`),
both `f t (σᵢ * W t)` and `f t (σᵢ * W t) - E[f t (σᵢ * W t)]` are martingales on
`(gluedWienerNaturalFiltration, gluedWienerProcess, stdWienerInfinitePi)`, yet `f` has neither the
quadratic form `a * x ^ 2 + b * x + f t 0` nor the affine form `b * x + c`. -/
theorem exists_twoScale_sub_integral_martingale_neg_scale_counterexample :
    ∃ (f : ℝ≥0 → ℝ → ℝ) (σ₁ σ₂ : ℝ),
      Continuous (Function.uncurry f) ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ≠ σ₂ ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      Martingale (fun t ω ↦ f t (σ₁ * gluedWienerProcess t ω))
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ f t (σ₂ * gluedWienerProcess t ω))
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ f t (σ₁ * gluedWienerProcess t ω) -
          ∫ ω', f t (σ₁ * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ f t (σ₂ * gluedWienerProcess t ω) -
          ∫ ω', f t (σ₂ * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      (¬ ∃ a b : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = a * x ^ 2 + b * x + f t 0) ∧
      (¬ ∃ b c : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = b * x + c) := by
  let f : ℝ≥0 → ℝ → ℝ := fun t x ↦ scaledHermite 4 (t : ℝ) x
  have hf_cont : Continuous (Function.uncurry f) :=
    (contDiff_scaledHermite 4).continuous.comp (NNReal.continuous_coe.prodMap continuous_id)
  have hm := martingale_hermiteProcess_gluedWienerProcess 4
  have hmean : ∀ t : ℝ≥0,
      ∫ ω', hermiteProcess 4 gluedWienerProcess t ω' ∂stdWienerInfinitePi = 0 := fun t ↦ by
    simpa using isPreBrownianReal_gluedWienerProcess.integral_hermiteProcess 4 t
  have hproc : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      (fun t ω ↦ f t (σ * gluedWienerProcess t ω)) = hermiteProcess 4 gluedWienerProcess := by
    rintro σ (rfl | rfl) <;> ext t ω
    · simp [f, hermiteProcess_apply]
    · simp only [f, hermiteProcess_apply, neg_one_mul, scaledHermite_neg_right]; ring
  have hcomp : ∀ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1),
      (fun t ω ↦ f t (σ * gluedWienerProcess t ω) -
        ∫ ω', f t (σ * gluedWienerProcess t ω') ∂stdWienerInfinitePi) =
      hermiteProcess 4 gluedWienerProcess := fun {σ} hσ ↦ by
    ext t ω; have hi := congrFun (hproc hσ) t; rw [congrFun hi ω, hi, hmean t, sub_zero]
  refine ⟨f, 1, -1, hf_cont, one_ne_zero, neg_ne_zero.mpr one_ne_zero, by norm_num,
    fun t ↦ congrFun (hproc (.inl rfl)) t ▸ hm.integrable t,
    fun t ↦ congrFun (hproc (.inr rfl)) t ▸ hm.integrable t,
    hproc (.inl rfl) ▸ hm, hproc (.inr rfl) ▸ hm,
    hcomp (.inl rfl) ▸ hm, hcomp (.inr rfl) ▸ hm, ?_, ?_⟩
  · rintro ⟨a, b, hab⟩; have h0 : ∀ x : ℝ, f 0 x = x ^ 4 := fun x ↦ by simp [f]
    have e1 := hab 0 1; have em1 := hab 0 (-1); have e2 := hab 0 2
    rw [h0 1, h0 0] at e1; rw [h0 (-1), h0 0] at em1; rw [h0 2, h0 0] at e2; linarith
  · rintro ⟨b, c, hbc⟩; have h0 : ∀ x : ℝ, f 0 x = x ^ 4 := fun x ↦ by simp [f]
    have e0 := hbc 0 0; have e1 := hbc 0 1; have em1 := hbc 0 (-1)
    rw [h0 0] at e0; rw [h0 1] at e1; rw [h0 (-1)] at em1; linarith

/-- **Opposite-sign volatility counterexample (`σ₁ = 1`, `σ₂ = -1`) on standard Wiener space for
the multiplicative two-scale characterization**: there exists a strictly positive $C^\infty$
space-time function `F : ℝ → ℝ → ℝ` whose restriction `f t x = F t x` to `ℝ≥0 × ℝ` satisfies
the normalized martingale property for `σ₁ = 1` and `σ₂ = -1` (`σ₁ ≠ σ₂`, both nonzero, with
`σ₁ ^ 2 = σ₂ ^ 2 = 1`) on `(gluedWienerNaturalFiltration, gluedWienerProcess, stdWienerInfinitePi)`,
yet `f` is not of the single-frequency exponential form
`a * f t 0 * exp (lam * x) + b * f t 0 * exp (-lam * x)` for any `a, b, lam : ℝ`. -/
theorem exists_twoScale_div_integral_martingale_neg_scale_counterexample :
    ∃ (F : ℝ → ℝ → ℝ) (f : ℝ≥0 → ℝ → ℝ) (σ₁ σ₂ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧ (∀ (t : ℝ≥0) (x : ℝ), f t x = F (t : ℝ) x) ∧
      Continuous (Function.uncurry f) ∧ (∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) ∧
      σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁ ≠ σ₂ ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₁ * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ₂ * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      Martingale (fun t ω ↦ f t (σ₁ * gluedWienerProcess t ω) /
          ∫ ω', f t (σ₁ * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ f t (σ₂ * gluedWienerProcess t ω) /
          ∫ ω', f t (σ₂ * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      ¬ ∃ a b lam : ℝ, ∀ (t : ℝ≥0) (x : ℝ),
          f t x = a * f t 0 * Real.exp (lam * x) + b * f t 0 * Real.exp (-lam * x) := by
  let F : ℝ → ℝ → ℝ := fun s x ↦
    (1 / 4 : ℝ) * (Real.exp (x - s / 2) + Real.exp (-x - s / 2)) +
      (1 / 4 : ℝ) * (Real.exp (2 * x - 2 * s) + Real.exp (-2 * x - 2 * s))
  let f : ℝ≥0 → ℝ → ℝ := fun t x ↦ F (t : ℝ) x
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    dsimp [Function.uncurry, F]; fun_prop
  have hf_cont : Continuous (Function.uncurry f) :=
    hF_smooth.continuous.comp (NNReal.continuous_coe.prodMap continuous_id)
  have hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x := fun t x ↦ by dsimp [f, F]; positivity
  let hW := isFilteredPreBrownianReal_gluedWienerProcess
  let C (θ : ℝ) (t : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
    (1 / 2 : ℝ) * exponentialMartingale θ gluedWienerProcess t ω +
      (1 / 2 : ℝ) * exponentialMartingale (-θ) gluedWienerProcess t ω
  have hC_mart (θ : ℝ) : Martingale (C θ) gluedWienerNaturalFiltration stdWienerInfinitePi :=
    (martingale_const_mul (hW.martingale_exponentialMartingale θ) (1 / 2)).add
      (martingale_const_mul (hW.martingale_exponentialMartingale (-θ)) (1 / 2))
  have hC_mean (θ : ℝ) (t : ℝ≥0) : ∫ ω', C θ t ω' ∂stdWienerInfinitePi = 1 := by
    have hI := isPreBrownianReal_gluedWienerProcess.integrable_exponentialMartingale
    have hE := isPreBrownianReal_gluedWienerProcess.integral_exponentialMartingale
    dsimp [C]; rw [integral_add ((hI θ t).const_mul _) ((hI (-θ) t).const_mul _),
      integral_const_mul, integral_const_mul, hE θ t, hE (-θ) t]; ring
  let M : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    (1 / 2 : ℝ) * C 1 t ω + (1 / 2 : ℝ) * C 2 t ω
  have hM_mart : Martingale M gluedWienerNaturalFiltration stdWienerInfinitePi :=
    (martingale_const_mul (hC_mart 1) (1 / 2)).add (martingale_const_mul (hC_mart 2) (1 / 2))
  have hM_mean : ∀ t : ℝ≥0, ∫ ω', M t ω' ∂stdWienerInfinitePi = 1 := fun t ↦ by
    dsimp [M]; rw [integral_add (((hC_mart 1).integrable t).const_mul _)
      (((hC_mart 2).integrable t).const_mul _), integral_const_mul, integral_const_mul,
      hC_mean 1 t, hC_mean 2 t]; ring
  have hproc : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      (fun t ω ↦ f t (σ * gluedWienerProcess t ω)) = M := by
    rintro σ (rfl | rfl)
    · ext t ω; dsimp [f, F, M, C]; simp only [exponentialMartingale_def]; ring_nf
    · ext t ω; dsimp [f, F, M, C]; simp only [exponentialMartingale_def]; ring_nf
  have hdiv : ∀ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1),
      (fun t ω ↦ f t (σ * gluedWienerProcess t ω) /
        ∫ ω', f t (σ * gluedWienerProcess t ω') ∂stdWienerInfinitePi) = M := fun {σ} hσ ↦ by
    ext t ω; have hi := congrFun (hproc hσ) t; rw [congrFun hi ω, hi, hM_mean t, div_one]
  refine ⟨F, f, 1, -1, hF_smooth, fun _ _ ↦ rfl, hf_cont, hf_pos, one_ne_zero,
    neg_ne_zero.mpr one_ne_zero, by norm_num,
    fun t ↦ congrFun (hproc (.inl rfl)) t ▸ hM_mart.integrable t,
    fun t ↦ congrFun (hproc (.inr rfl)) t ▸ hM_mart.integrable t,
    hdiv (.inl rfl) ▸ hM_mart, hdiv (.inr rfl) ▸ hM_mart, ?_⟩
  rintro ⟨a, b, lam, hrep⟩; have hf00 : f 0 0 = 1 := by simp [f, F]; ring
  let x₀ : ℝ := Real.log 2
  have hexp_x₀ : Real.exp x₀ = 2 := Real.exp_log two_pos
  have hexp_nx₀ : Real.exp (-x₀) = 1 / 2 := by rw [Real.exp_neg, hexp_x₀]; ring
  have hexp_2x₀ : Real.exp (2 * x₀) = 4 := by
    rw [show 2 * x₀ = x₀ + x₀ by ring, Real.exp_add, hexp_x₀]; ring
  have hexp_n2x₀ : Real.exp (-2 * x₀) = 1 / 4 := by
    rw [show -2 * x₀ = -(2 * x₀) by ring, Real.exp_neg, hexp_2x₀]; ring
  have hexp_4x₀ : Real.exp (2 * (2 * x₀)) = 16 := by
    rw [show 2 * (2 * x₀) = 2 * x₀ + 2 * x₀ by ring, Real.exp_add, hexp_2x₀]; ring
  have hexp_n4x₀ : Real.exp (-2 * (2 * x₀)) = 1 / 16 := by
    rw [show -2 * (2 * x₀) = -(2 * (2 * x₀)) by ring, Real.exp_neg, hexp_4x₀]; ring
  have hval_x₀ : f 0 x₀ = 27 / 16 := by
    change F 0 x₀ = 27 / 16; dsimp [F]; simp only [zero_div, mul_zero, sub_zero]
    rw [hexp_x₀, hexp_nx₀, hexp_2x₀, hexp_n2x₀]; ring
  have hval_2x₀ : f 0 (2 * x₀) = 325 / 64 := by
    change F 0 (2 * x₀) = 325 / 64; dsimp [F]; simp only [zero_div, mul_zero, sub_zero]
    rw [hexp_2x₀, show -(2 * x₀) = -2 * x₀ by ring, hexp_n2x₀, hexp_4x₀, hexp_n4x₀]; ring
  have hab1 : a + b = 1 := by
    have h0 := hrep 0 0; rw [hf00] at h0; simp only [mul_zero, Real.exp_zero, mul_one] at h0
    linarith
  have heven_rep : ∀ y : ℝ, f 0 y = (Real.exp (lam * y) + Real.exp (-lam * y)) / 2 := fun y ↦ by
    have hp := hrep 0 y; have hm := hrep 0 (-y)
    have hev : f 0 (-y) = f 0 y := by dsimp [f, F]; ring_nf
    rw [hf00] at hp hm
    rw [show lam * -y = -lam * y by ring, show -lam * -y = lam * y by ring] at hm
    have hsum : 2 * f 0 y = (a + b) * (Real.exp (lam * y) + Real.exp (-lam * y)) := by linarith
    rw [hab1, one_mul] at hsum; linarith
  let u : ℝ := (Real.exp (lam * x₀) + Real.exp (-lam * x₀)) / 2
  have hu_val : u = 27 / 16 := by dsimp [u]; linarith [heven_rep x₀, hval_x₀]
  have hdouble : (Real.exp (lam * (2 * x₀)) + Real.exp (-lam * (2 * x₀))) / 2 = 2 * u ^ 2 - 1 := by
    dsimp [u]
    have hprod : Real.exp (lam * x₀) * Real.exp (-lam * x₀) = 1 := by rw [← Real.exp_add]; simp
    rw [show Real.exp (lam * (2 * x₀)) = Real.exp (lam * x₀) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring,
      show Real.exp (-lam * (2 * x₀)) = Real.exp (-lam * x₀) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring]
    linear_combination -hprod
  linarith [heven_rep (2 * x₀), hval_2x₀, hdouble,
    show 2 * u ^ 2 - 1 = 601 / 128 by rw [hu_val]; ring]

/-- **Boundary-weight counterexample (`a = 1`, `b = 0`) on standard Wiener space for the
multiplicative two-scale characterization**: the strictly positive $C^\infty$ space-time function
`f t x = exp x` satisfies the normalized martingale condition
`Martingale (fun t ω ↦ f t (σ * W t ω) / E[f t (σ * W t)])` for **every** `σ : ℝ` on
`(gluedWienerNaturalFiltration, gluedWienerProcess, stdWienerInfinitePi)`, yet admits no
representation `f t x = a * f t 0 * exp (lam * x) + b * f t 0 * exp (-lam * x)` with `a ≥ 0`,
`b ≥ 0`, `a + b = 1`, and `a * b ≠ 0`. -/
theorem exists_twoScale_div_integral_martingale_not_mul_ne_zero :
    ∃ (F : ℝ → ℝ → ℝ) (f : ℝ≥0 → ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧ (∀ (t : ℝ≥0) (x : ℝ), f t x = F (t : ℝ) x) ∧
      Continuous (Function.uncurry f) ∧ (∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) ∧
      (∀ σ : ℝ,
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (σ * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
        Martingale (fun t ω ↦ f t (σ * gluedWienerProcess t ω) /
            ∫ ω', f t (σ * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
          gluedWienerNaturalFiltration stdWienerInfinitePi) ∧
      ¬ ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ lam : ℝ, a + b = 1 ∧ a * b ≠ 0 ∧
          ∀ (t : ℝ≥0) (x : ℝ),
            f t x = a * f t 0 * Real.exp (lam * x) + b * f t 0 * Real.exp (-lam * x) := by
  let F : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp x
  let f : ℝ≥0 → ℝ → ℝ := fun _ x ↦ Real.exp x
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    dsimp [Function.uncurry, F]; fun_prop
  have hf_cont : Continuous (Function.uncurry f) := by dsimp [Function.uncurry, f]; fun_prop
  have hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x := fun _ x ↦ Real.exp_pos x
  have hall :=
    (forall_scale_div_integral_martingale_iff isFilteredPreBrownianReal_gluedWienerProcess
      hf_cont hf_pos).mpr ⟨1, zero_le_one, 0, le_rfl, 1, by ring, fun _ x ↦ by simp [f]⟩
  refine ⟨F, f, hF_smooth, fun _ _ ↦ rfl, hf_cont, hf_pos, hall, ?_⟩
  rintro ⟨a, ha_nn, b, hb_nn, lam, _, hab_ne, hrep⟩
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (mul_ne_zero_iff.mp hab_ne).1.symm
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (mul_ne_zero_iff.mp hab_ne).2.symm
  have hfx : ∀ x : ℝ, Real.exp x = a * Real.exp (lam * x) + b * Real.exp (-lam * x) := fun x ↦ by
    simpa [f] using hrep 0 x
  rcases lt_trichotomy lam 0 with hlam_neg | rfl | hlam_pos
  · let x : ℝ := 1 / (a * lam)
    have hx_neg : x < 0 := div_neg_of_pos_of_neg zero_lt_one (mul_neg_of_pos_of_neg ha_pos hlam_neg)
    have hge : 1 + a ≤ a * Real.exp (lam * x) := by
      rw [show lam * x = 1 / a by dsimp [x]; field_simp [ha_pos.ne', hlam_neg.ne]]
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / a)) ha_pos.le
      rw [mul_add, mul_one_div_cancel ha_pos.ne', mul_one] at h1; linarith
    linarith [hfx x, Real.exp_lt_one_iff.mpr hx_neg,
      mul_nonneg hb_pos.le (Real.exp_nonneg (-lam * x))]
  · have h1 := hfx 1; simp only [neg_zero, Real.exp_zero, mul_one] at h1
    linarith [Real.add_one_le_exp (1 : ℝ)]
  · let x : ℝ := -(1 / (b * lam))
    have hx_neg : x < 0 := neg_neg_of_pos (by positivity)
    have hge : 1 + b ≤ b * Real.exp (-lam * x) := by
      rw [show -lam * x = 1 / b by dsimp [x]; field_simp [hb_pos.ne', hlam_pos.ne']]
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / b)) hb_pos.le
      rw [mul_add, mul_one_div_cancel hb_pos.ne', mul_one] at h1; linarith
    linarith [hfx x, Real.exp_lt_one_iff.mpr hx_neg,
      mul_nonneg ha_pos.le (Real.exp_nonneg (lam * x))]

/-- Concrete intended-domain witness on standard Wiener space for the additive two-scale martingale
characterization: `f t x = 3 * x ^ 2 - 2 * x + |t - 1|` (continuous on `ℝ≥0 × ℝ`, with a
nondifferentiable temporal drift `|t - 1|` at `t = 1` and nonzero quadratic and linear terms)
satisfies the compensated martingale condition for `σ₁ = 1` and `σ₂ = 2` (`σ₁ ^ 2 ≠ σ₂ ^ 2`) as
well as for every `σ : ℝ`. -/
theorem exists_nontrivial_twoScale_sub_integral_martingale :
    ∃ f : ℝ≥0 → ℝ → ℝ,
      Continuous (Function.uncurry f) ∧ f 0 1 ≠ f 0 (-1) ∧ f 0 0 ≠ f 1 0 ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (1 * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (2 * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      Martingale (fun t ω ↦ f t (1 * gluedWienerProcess t ω) -
          ∫ ω', f t (1 * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ f t (2 * gluedWienerProcess t ω) -
          ∫ ω', f t (2 * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi := by
  let f : ℝ≥0 → ℝ → ℝ := fun t x ↦ 3 * x ^ 2 - 2 * x + |(t : ℝ) - 1|
  have hf_cont : Continuous (Function.uncurry f) := by dsimp [Function.uncurry, f]; fun_prop
  have hall :=
    (forall_scale_sub_integral_martingale_iff isFilteredPreBrownianReal_gluedWienerProcess
      hf_cont).mpr ⟨3, -2, fun t x ↦ by dsimp [f]; ring⟩
  exact ⟨f, hf_cont, by dsimp [f]; norm_num, by dsimp [f]; norm_num,
    (hall 1).1, (hall 2).1, (hall 1).2, (hall 2).2⟩

/-- Concrete intended-domain witness on standard Wiener space for the uncompensated two-scale
martingale characterization: the nonconstant affine function `f t x = 3 * x + 5` satisfies the
martingale condition `Martingale (fun t ω ↦ f t (σ * W t ω))` at `σ₁ = 1` and `σ₂ = 2`
(`σ₁ ^ 2 ≠ σ₂ ^ 2`) as well as for all `σ ≠ 0`. -/
theorem exists_nontrivial_twoScale_martingale :
    ∃ f : ℝ≥0 → ℝ → ℝ,
      Continuous (Function.uncurry f) ∧ f 0 1 ≠ f 0 0 ∧
      Martingale (fun t ω ↦ f t (1 * gluedWienerProcess t ω))
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ f t (2 * gluedWienerProcess t ω))
        gluedWienerNaturalFiltration stdWienerInfinitePi := by
  let f : ℝ≥0 → ℝ → ℝ := fun _ x ↦ 3 * x + 5
  have hf_cont : Continuous (Function.uncurry f) := by dsimp [Function.uncurry, f]; fun_prop
  have hall := (forall_scale_martingale_iff isFilteredPreBrownianReal_gluedWienerProcess
    hf_cont).mpr ⟨3, 5, fun _ _ ↦ rfl⟩
  exact ⟨f, hf_cont, by dsimp [f]; norm_num, hall 1 one_ne_zero, hall 2 two_ne_zero⟩

/-- Concrete intended-domain witness on standard Wiener space for the multiplicative two-scale
martingale characterization: the asymmetric strictly positive space-time function
`f t x = (1 + t) * ((1 / 3) * exp (2 * x) + (2 / 3) * exp (-2 * x))` (`a = 1 / 3 > 0`,
`b = 2 / 3 > 0`, `lam = 2 > 0`, `f t 0 = 1 + t`) satisfies the normalized martingale condition at
`σ₁ = 1` and `σ₂ = 2` (`σ₁ ^ 2 ≠ σ₂ ^ 2`) as well as for every `σ : ℝ`. -/
theorem exists_nontrivial_twoScale_div_integral_martingale :
    ∃ f : ℝ≥0 → ℝ → ℝ,
      Continuous (Function.uncurry f) ∧ (∀ (t : ℝ≥0) (x : ℝ), 0 < f t x) ∧
      f 0 1 ≠ f 0 (-1) ∧ f 0 0 ≠ f 1 0 ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (1 * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (2 * gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      Martingale (fun t ω ↦ f t (1 * gluedWienerProcess t ω) /
          ∫ ω', f t (1 * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ f t (2 * gluedWienerProcess t ω) /
          ∫ ω', f t (2 * gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi := by
  let f : ℝ≥0 → ℝ → ℝ := fun t x ↦
    (1 + (t : ℝ)) * ((1 / 3 : ℝ) * Real.exp (2 * x) + (2 / 3 : ℝ) * Real.exp (-2 * x))
  have hf_cont : Continuous (Function.uncurry f) := by dsimp [Function.uncurry, f]; fun_prop
  have hf_pos : ∀ (t : ℝ≥0) (x : ℝ), 0 < f t x := fun t x ↦ by dsimp [f]; positivity
  have hall :=
    (forall_scale_div_integral_martingale_iff isFilteredPreBrownianReal_gluedWienerProcess
      hf_cont hf_pos).mpr ⟨1 / 3, by positivity, 2 / 3, by positivity, 2, by ring, fun t x ↦ by
        dsimp [f]; simp only [mul_zero, Real.exp_zero, mul_one]; ring⟩
  refine ⟨f, hf_cont, hf_pos, ?_, ?_, (hall 1).1, (hall 2).1, (hall 1).2, (hall 2).2⟩
  · dsimp [f]; intro heq; linarith [Real.exp_strictMono (show (-2 : ℝ) < 2 by norm_num)]
  · change (1 + (0 : ℝ)) * _ ≠ (1 + (1 : ℝ)) * _; simp only [mul_zero, Real.exp_zero]; norm_num

end WienerCounterexamplesAndWitnesses


end Papers.arxiv_2108_06694
