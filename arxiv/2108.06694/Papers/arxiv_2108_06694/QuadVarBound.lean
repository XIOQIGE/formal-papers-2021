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

public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Papers.arxiv_2108_06694.GaussianHeat

import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Backward-Heat Smoothing and Spatial-Gradient Parabolic Bounds from Quadratic Variation

This module proves backward-heat regularity and spatial-derivative polynomial growth bounds for
centered Brownian martingale transformations whose predictable quadratic variation obeys a parabolic
growth monotonicity condition, supporting Section 4 of M. Mania and R. Tevzadze, *"Martingale
Transformations of Brownian Motion with Application to Functional Equations"*
(`arXiv:2108.06694v1`):
1. **Horizon-independent backward-heat smoothing**: when `M t ω = f t (W t ω) - E[f(t, W_t)]` is an
   `ℱ`-martingale with Borel-measurable slices `f t` (`0 < t`), `f t (W t ·)` is `P`-integrable for
   all `t ≥ 0` and `backwardHeatConv (f T) (T - t) x - E[f(T, W_T)]` defines a smooth solution `u`
   of $\partial_t u + \frac{1}{2}\partial_{xx} u = 0$ on `(0, ∞) × ℝ` satisfying the semigroup law
   `u t x = backwardHeatConv (u (t + r)) r x` and agreeing `volume`-a.e. (everywhere if `f t` is
   continuous) with `x ↦ f t x - E[f(t, W_t)]`.
2. **Spatial-gradient parabolic bound**: if `A` is a predictable quadratic variation of `M` with
   `t ↦ A t ω - C ∫_{(0, t]} (1 + s + W_s(ω)^2)^m ds` a.s. antitone (`0 ≤ C`), localizing on
   `{W'_{s_0} ∈ (x_0 - δ, x_0 + δ)}` for a strongly predictable Brownian version `W'` and applying
   Fatou's lemma yields `(deriv (u t) x)^2 ≤ C (1 + t + x^2)^m` on `(0, ∞) × ℝ`.

## Main declarations

* `Papers.«arxiv-2108.06694».exists_smooth_backwardHeat_and_sq_deriv_le_of_isPredictableQuadVar`,
  `Papers.«arxiv-2108.06694».exists_smooth_backwardHeat_and_sq_deriv_le_of_continuous`.

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`), Section 4 (Theorem 5,
  Eqs. (45)–(46); Corollary 2, Eq. (47); lines 749–802):
  `Papers.«arxiv-2108.06694».exists_smooth_backwardHeat_and_sq_deriv_le_of_isPredictableQuadVar`,
  `Papers.«arxiv-2108.06694».exists_smooth_backwardHeat_and_sq_deriv_le_of_continuous`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2108_06694


/-! ### 1. Horizon-independent backward-heat smoothing of centered Brownian martingales -/

section BackwardHeatSmoothing
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {f : ℝ≥0 → ℝ → ℝ}

private def smoothedMartingale (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ → ℝ) (t x : ℝ) : ℝ :=
  let hor : ℝ≥0 := (⌊t⌋₊ : ℝ≥0) + 2
  if 0 < t then backwardHeatConv (f hor) ((hor : ℝ) - t) x - ∫ ω', f hor (W hor ω') ∂P else 0

private lemma integrable_comp_eval_of_sub_integral_martingale
    (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P) (t : ℝ≥0) :
    Integrable (fun ω ↦ f t (W t ω)) P := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  exact ((hM.integrable t).add (integrable_const (∫ ω', f t (W t ω') ∂P))).congr
    (.of_forall fun _ ↦ by simp [Pi.add_apply])

private lemma integrable_gaussianReal_of_martingale (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P) {T : ℝ≥0} (hT : 0 < T) :
    Integrable (f T) (gaussianReal 0 T) :=
  integrable_gaussianReal_of_integrable_comp_eval hWF.toIsPreBrownianReal (hf_meas T hT)
    (integrable_comp_eval_of_sub_integral_martingale hWF hM T)

private lemma sub_integral_ae_eq_backwardHeatConv_sub (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P) {s T : ℝ≥0}
    (hsT : s < T) : (fun ω ↦ f s (W s ω) - ∫ ω', f s (W s ω') ∂P) =ᵐ[P]
      fun ω ↦ backwardHeatConv (f T) ((T : ℝ) - s) (W s ω) - ∫ ω', f T (W T ω') ∂P := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have hIntT := integrable_comp_eval_of_sub_integral_martingale hWF hM T
  let cT : ℝ := ∫ ω', f T (W T ω') ∂P
  filter_upwards [hM.condExp_ae_eq hsT.le,
    MeasureTheory.condExp_sub (m := ℱ s) hIntT (integrable_const cT),
    condExp_comp_eval_ae_eq_backwardHeatConv hWF (hf_meas T (zero_le.trans_lt hsT)) hsT hIntT]
    with ω hm hs hc
  change P[fun ω' ↦ f T (W T ω') - cT | ℱ s] ω =
    P[fun ω' ↦ f T (W T ω') | ℱ s] ω - P[fun _ ↦ cT | ℱ s] ω at hs
  change f s (W s ω) - ∫ ω', f s (W s ω') ∂P = backwardHeatConv (f T) ((T : ℝ) - s) (W s ω) - cT
  rw [← hm, hs, hc, condExp_const (ℱ.le s)]

private lemma smoothedMartingale_eq (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P)
    {t : ℝ} (ht : 0 < t) {T : ℝ≥0} (htT : t < (T : ℝ)) (x : ℝ) :
    smoothedMartingale P W f t x =
      backwardHeatConv (f T) ((T : ℝ) - t) x - ∫ ω', f T (W T ω') ∂P := by
  let T₁ : ℝ≥0 := (⌊t⌋₊ : ℝ≥0) + 2
  have ht₁ : t < (T₁ : ℝ) := by have := Nat.lt_floor_add_one t; change t < (⌊t⌋₊ : ℝ) + 2; linarith
  dsimp [smoothedMartingale]; rw [ite_eq_left ht]
  let s : ℝ≥0 := t.toNNReal; have hs_coe : (s : ℝ) = t := Real.coe_toNNReal t ht.le
  have hs_pos : 0 < s := Real.toNNReal_pos.mpr ht
  have hsT₁ : s < T₁ := NNReal.coe_lt_coe.mp (hs_coe.trans_lt ht₁)
  have hsT : s < T := NNReal.coe_lt_coe.mp (hs_coe.trans_lt htT)
  have hT₁ : 0 < T₁ := hs_pos.trans hsT₁; have hT : 0 < T := hs_pos.trans hsT
  have hae := (sub_integral_ae_eq_backwardHeatConv_sub hWF hf_meas hM hsT₁).symm.trans
    (sub_integral_ae_eq_backwardHeatConv_sub hWF hf_meas hM hsT)
  rw [hs_coe] at hae; exact eq_of_ae_eq_comp_eval_of_continuous hWF.toIsPreBrownianReal hs_pos
    ((continuous_backwardHeatConv_space hT₁ (hf_meas T₁ hT₁)
      (integrable_gaussianReal_of_martingale hWF hf_meas hM hT₁) ht ht₁).sub continuous_const)
    ((continuous_backwardHeatConv_space hT (hf_meas T hT)
      (integrable_gaussianReal_of_martingale hWF hf_meas hM hT) ht htT).sub continuous_const) hae x

private lemma smoothedMartingale_ae_eq (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P) {t : ℝ≥0} (ht : 0 < t) :
    (fun x ↦ f t x - ∫ ω', f t (W t ω') ∂P) =ᵐ[volume] smoothedMartingale P W f (t : ℝ) := by
  let T : ℝ≥0 := t + 1; have htT : t < T := lt_add_of_pos_right t zero_lt_one
  have hT : 0 < T := ht.trans htT
  have hu_t := funext (smoothedMartingale_eq hWF hf_meas hM (NNReal.coe_pos.mpr ht)
    (NNReal.coe_lt_coe.mpr htT))
  have hae : (fun ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) =ᵐ[P]
      fun ω ↦ smoothedMartingale P W f (t : ℝ) (W t ω) := by
    simpa only [hu_t] using sub_integral_ae_eq_backwardHeatConv_sub hWF hf_meas hM htT
  have hu_meas : Measurable (smoothedMartingale P W f (t : ℝ)) := by
    rw [hu_t]; exact ((continuous_backwardHeatConv_space hT (hf_meas T hT)
      (integrable_gaussianReal_of_martingale hWF hf_meas hM hT)
      (NNReal.coe_pos.mpr ht) (NNReal.coe_lt_coe.mpr htT)).sub continuous_const).measurable
  exact ae_eq_volume_of_ae_eq_comp_eval hWF.toIsPreBrownianReal ht
    ((hf_meas t ht).sub measurable_const) hu_meas hae

private lemma contDiff_smoothedMartingale (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedMartingale P W f t) := by
  let T : ℝ≥0 := (⌊t⌋₊ : ℝ≥0) + 2
  have htT : t < (T : ℝ) := by have := Nat.lt_floor_add_one t; change t < (⌊t⌋₊ : ℝ) + 2; linarith
  have hT : 0 < T := NNReal.coe_pos.mp (ht.trans htT)
  rw [funext (smoothedMartingale_eq hWF hf_meas hM ht htT)]
  exact (contDiff_backwardHeatConv_space hT (hf_meas T hT)
    (integrable_gaussianReal_of_martingale hWF hf_meas hM hT) ht htT).sub contDiff_const

private lemma differentiableAt_and_heat_eq_smoothedMartingale
    (hWF : IsFilteredPreBrownianReal ℱ W P) (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P) {t : ℝ} (ht : 0 < t)
    (x : ℝ) : DifferentiableAt ℝ (fun s ↦ smoothedMartingale P W f s x) t ∧
      deriv (fun s ↦ smoothedMartingale P W f s x) t +
        (1 / 2 : ℝ) * deriv (deriv (smoothedMartingale P W f t)) x = 0 := by
  let T : ℝ≥0 := (⌊t⌋₊ : ℝ≥0) + 2
  have htT : t < (T : ℝ) := by have := Nat.lt_floor_add_one t; change t < (⌊t⌋₊ : ℝ) + 2; linarith
  have hT : 0 < T := NNReal.coe_pos.mp (ht.trans htT)
  have hg := integrable_gaussianReal_of_martingale hWF hf_meas hM hT
  let cT : ℝ := ∫ ω', f T (W T ω') ∂P
  have hev : (fun s ↦ smoothedMartingale P W f s x) =ᶠ[𝓝 t]
      fun s ↦ backwardHeatConv (f T) ((T : ℝ) - s) x - cT := by
    filter_upwards [Ioo_mem_nhds ht htT] with s hs using
      smoothedMartingale_eq hWF hf_meas hM hs.1 hs.2 x
  rw [show deriv (fun s ↦ smoothedMartingale P W f s x) t =
        deriv (fun s ↦ backwardHeatConv (f T) ((T : ℝ) - s) x) t by
      rw [hev.deriv_eq, deriv_sub_const],
    show deriv (smoothedMartingale P W f t) =
        deriv (fun y ↦ backwardHeatConv (f T) ((T : ℝ) - t) y) by
      rw [funext (smoothedMartingale_eq hWF hf_meas hM ht htT)]; ext y; exact deriv_sub_const cT]
  exact ⟨((differentiableAt_backwardHeatConv_time hT (hf_meas T hT) hg ht htT x).sub_const
    cT).congr_of_eventuallyEq hev, backwardHeatConv_heat_eq hT (hf_meas T hT) hg ht htT x⟩

private lemma smoothedMartingale_semigroup (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
    smoothedMartingale P W f t x =
      backwardHeatConv (smoothedMartingale P W f (t + r)) r x := by
  let T : ℝ≥0 := (t + r).toNNReal
  have hT_coe : (T : ℝ) = t + r := Real.coe_toNNReal (t + r) (add_pos ht hr).le
  have hT : 0 < T := Real.toNNReal_pos.mpr (add_pos ht hr); have htT : t < (T : ℝ) := by linarith
  have hsub : (T : ℝ) - t = r := by linarith
  let cT : ℝ := ∫ ω', f T (W T ω') ∂P
  have hae_T : (fun y ↦ f T y - cT) =ᵐ[volume] smoothedMartingale P W f (t + r) := by
    simpa only [hT_coe] using smoothedMartingale_ae_eq hWF hf_meas hM hT
  have hint_f : Integrable (fun y ↦ gaussianPDFReal x r.toNNReal y * f T y) volume := by
    simpa only [hsub] using integrable_gaussianPDFReal_mul_of_integrable_gaussianReal hT
      (hf_meas T hT) (integrable_gaussianReal_of_martingale hWF hf_meas hM hT) ht htT x
  have hint_c : Integrable (fun y ↦ gaussianPDFReal x r.toNNReal y * cT) volume := by
    simpa only [hsub] using integrable_gaussianPDFReal_mul_of_integrable_gaussianReal hT
      measurable_const (integrable_const cT) ht htT x
  calc smoothedMartingale P W f t x = backwardHeatConv (f T) r x - cT := by
        rw [smoothedMartingale_eq hWF hf_meas hM ht htT x, hsub]
    _ = (∫ y : ℝ, gaussianPDFReal x r.toNNReal y * f T y) -
          ∫ y : ℝ, gaussianPDFReal x r.toNNReal y * cT := by
        rw [backwardHeatConv_apply, integral_mul_const,
          integral_gaussianPDFReal_eq_one x (Real.toNNReal_pos.mpr hr).ne', one_mul]
    _ = ∫ y : ℝ, gaussianPDFReal x r.toNNReal y * (f T y - cT) := by
        rw [← integral_sub hint_f hint_c]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
    _ = backwardHeatConv (smoothedMartingale P W f (t + r)) r x := by
        rw [backwardHeatConv_apply]; exact integral_congr_ae (hae_T.mono
          fun y (hy : f T y - cT = smoothedMartingale P W f (t + r) y) ↦ by dsimp only; rw [hy])
end BackwardHeatSmoothing

/-! ### 2. Space-time continuity of the spatial gradient and parabolic difference-quotient limit -/

section ParabolicQuotient
private lemma abs_mul_exp_neg_sq_le {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    |z| * Real.exp (-δ * z ^ 2) ≤ max 1 δ⁻¹ := by
  rcases le_or_gt |z| 1 with hz | hz
  · exact ((mul_le_mul hz (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
      (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans (le_max_left _ _)
  · have hz_sq : |z| ≤ z ^ 2 := by
      simpa [sq_abs, sq] using mul_le_mul_of_nonneg_left hz.le (abs_nonneg z)
    have h1 : δ * z ^ 2 ≤ Real.exp (δ * z ^ 2) := by linarith [Real.add_one_le_exp (δ * z ^ 2)]
    have hexp_le : (δ * z ^ 2) * Real.exp (-(δ * z ^ 2)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    calc |z| * Real.exp (-δ * z ^ 2) ≤ δ⁻¹ * ((δ * z ^ 2) * Real.exp (-(δ * z ^ 2))) := by
          rw [show -δ * z ^ 2 = -(δ * z ^ 2) by ring, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hz_sq.trans_eq (by field_simp [hδ.ne']))
            (Real.exp_nonneg _)
      _ ≤ max 1 δ⁻¹ := (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hδ.le)).trans
          (by rw [mul_one]; exact le_max_right _ _)

private lemma abs_sub_div_mul_gaussianPDFReal_le_near {T : ℝ≥0} (hT : 0 < T) (M : ℝ) :
    ∃ K : ℝ, ∀ ⦃s y : ℝ⦄, s ∈ Ioo ((5 / 8 : ℝ) * (T : ℝ)) ((7 / 8 : ℝ) * (T : ℝ)) → |y| ≤ M →
      ∀ w : ℝ, |(w - y) / ((T : ℝ) - s)| * gaussianPDFReal y (Real.toNNReal ((T : ℝ) - s)) w ≤
        K * gaussianPDFReal 0 T w := by
  have hT_r : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  let r₀ : ℝ := (1 / 8 : ℝ) * (T : ℝ); have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  let B₁ : ℝ := max 1 (3 * (T : ℝ)); have hB₁ : 0 < B₁ := zero_lt_one.trans_le (le_max_left _ _)
  let K : ℝ := r₀⁻¹ * ((√(2 * π * r₀))⁻¹ / (√(2 * π * (T : ℝ)))⁻¹) * B₁ * Real.exp (M ^ 2 / T)
  refine ⟨K, fun s y hs hy w ↦ ?_⟩
  have hTs_gt : r₀ < (T : ℝ) - s := by dsimp [r₀]; linarith [hs.2]
  have hTs_lt : (T : ℝ) - s < (3 / 8 : ℝ) * (T : ℝ) := by linarith [hs.1]
  have hTs_pos : 0 < (T : ℝ) - s := hr₀.trans hTs_gt
  have hdiv_le : ((T : ℝ) - s)⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hTs_gt.le
  have hinv_le : (√(2 * π * ((T : ℝ) - s)))⁻¹ ≤ (√(2 * π * r₀))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hTs_gt.le (by positivity)))
  have hexp_le : -(w - y) ^ 2 / (2 * ((T : ℝ) - s)) ≤
      -((3 * (T : ℝ))⁻¹) * (w - y) ^ 2 + M ^ 2 / (T : ℝ) + (-w ^ 2 / (2 * (T : ℝ))) := by
    have h1 : (4 / (3 * (T : ℝ))) * (w - y) ^ 2 ≤ (w - y) ^ 2 / (2 * ((T : ℝ) - s)) := by
      rw [show (w - y) ^ 2 / (2 * ((T : ℝ) - s)) = (2 * ((T : ℝ) - s))⁻¹ * (w - y) ^ 2 by
        rw [div_eq_inv_mul]]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (w - y))
      rw [show (4 / (3 * (T : ℝ))) = ((3 / 4 : ℝ) * (T : ℝ))⁻¹ by field_simp [hT_r.ne']]
      exact inv_anti₀ (by positivity) (by linarith)
    have h2 : w ^ 2 / 2 - y ^ 2 ≤ (w - y) ^ 2 := by nlinarith [sq_nonneg (w - 2 * y)]
    have hy2 : y ^ 2 ≤ M ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
    have hdiv := div_le_div_of_nonneg_right h2 hT_r.le
    have hy_div := div_le_div_of_nonneg_right hy2 hT_r.le; rw [sub_div, div_div] at hdiv
    have hsplit : (4 / (3 * (T : ℝ))) * (w - y) ^ 2 =
        (3 * (T : ℝ))⁻¹ * (w - y) ^ 2 + (w - y) ^ 2 / (T : ℝ) := by field_simp [hT_r.ne']; ring
    rw [neg_div, neg_div]; linarith
  have hexp_tot : Real.exp (-(w - y) ^ 2 / (2 * ((T : ℝ) - s))) ≤
      Real.exp (-((3 * (T : ℝ))⁻¹) * (w - y) ^ 2) * Real.exp (M ^ 2 / T) *
        Real.exp (-w ^ 2 / (2 * (T : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_le
  have hpoly : |w - y| * Real.exp (-((3 * (T : ℝ))⁻¹) * (w - y) ^ 2) ≤ B₁ := by
    simpa only [B₁, inv_inv] using
      abs_mul_exp_neg_sq_le (inv_pos.mpr (by positivity : 0 < 3 * (T : ℝ))) (w - y)
  rw [abs_div, abs_of_pos hTs_pos, congrFun (gaussianPDFReal_def y _) w,
    Real.coe_toNNReal _ hTs_pos.le, congrFun (gaussianPDFReal_def 0 T) w, sub_zero, div_eq_inv_mul]
  have hspT : (√(2 * π * (T : ℝ)))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  calc ((T : ℝ) - s)⁻¹ * |w - y| *
        ((√(2 * π * ((T : ℝ) - s)))⁻¹ * Real.exp (-(w - y) ^ 2 / (2 * ((T : ℝ) - s))))
      ≤ r₀⁻¹ * |w - y| * ((√(2 * π * r₀))⁻¹ * (Real.exp (-((3 * (T : ℝ))⁻¹) * (w - y) ^ 2) *
          Real.exp (M ^ 2 / T) * Real.exp (-w ^ 2 / (2 * (T : ℝ))))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _))
          (mul_le_mul hinv_le hexp_tot (Real.exp_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = r₀⁻¹ * (√(2 * π * r₀))⁻¹ * (|w - y| * Real.exp (-((3 * (T : ℝ))⁻¹) * (w - y) ^ 2)) *
          Real.exp (M ^ 2 / T) * Real.exp (-w ^ 2 / (2 * (T : ℝ))) := by ring
    _ ≤ r₀⁻¹ * (√(2 * π * r₀))⁻¹ * B₁ * Real.exp (M ^ 2 / T) *
          Real.exp (-w ^ 2 / (2 * (T : ℝ))) := by gcongr
    _ = K * ((√(2 * π * (T : ℝ)))⁻¹ * Real.exp (-w ^ 2 / (2 * (T : ℝ)))) := by
        dsimp [K]; field_simp [hspT]

private lemma deriv_backwardHeatConv_eq_integral {T : ℝ≥0} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : Measurable g) (hInt : Integrable g (gaussianReal 0 T))
    {s : ℝ} (hs₀ : 0 < s) (hsT : s < (T : ℝ)) (y : ℝ) :
    deriv (fun z ↦ backwardHeatConv g ((T : ℝ) - s) z) y = ∫ w : ℝ, ((w - y) / ((T : ℝ) - s)) *
      gaussianPDFReal y (Real.toNNReal ((T : ℝ) - s)) w * g w := by
  have hr : 0 < (T : ℝ) - s := sub_pos.mpr hsT
  have hsr_ne : √((T : ℝ) - s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hid := iteratedDeriv_backwardHeatConv_space hT hg hInt hs₀ hsT 1 y
  rw [iteratedDeriv_one] at hid; rw [hid]
  refine integral_congr_ae (.of_forall fun w ↦ ?_); dsimp only
  rw [iteratedDeriv_gaussianPDFReal_mean hr 1 y w, Polynomial.hermite_succ, Polynomial.hermite_zero]
  simp only [Polynomial.derivative_one, sub_zero, map_one, mul_one, Polynomial.aeval_X, pow_one]
  congr 2
  calc (√((T : ℝ) - s))⁻¹ * ((w - y) / √((T : ℝ) - s))
      = (w - y) / (√((T : ℝ) - s) * √((T : ℝ) - s)) := by field_simp [hsr_ne]
    _ = (w - y) / ((T : ℝ) - s) := by rw [Real.mul_self_sqrt hr.le]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {f : ℝ≥0 → ℝ → ℝ}

private lemma continuousAt_deriv_smoothedMartingale (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (x₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (smoothedMartingale P W f p.1) p.2) (s₀, x₀) := by
  let T : ℝ≥0 := ((4 / 3 : ℝ) * s₀).toNNReal
  have hT_coe : (T : ℝ) = (4 / 3 : ℝ) * s₀ := Real.coe_toNNReal _ (by positivity)
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr (by positivity)
  have hgauss := integrable_gaussianReal_of_martingale hWF hf_meas hM hT_pos
  obtain ⟨K, hK⟩ := abs_sub_div_mul_gaussianPDFReal_le_near hT_pos (|x₀| + 1)
  let U : Set (ℝ × ℝ) := Ioo ((5 / 8 : ℝ) * (T : ℝ)) ((7 / 8 : ℝ) * (T : ℝ)) ×ˢ Metric.ball x₀ 1
  have hU_nhds : U ∈ 𝓝 (s₀, x₀) := prod_mem_nhds
    (Ioo_mem_nhds (by rw [hT_coe]; linarith) (by rw [hT_coe]; linarith))
    (Metric.ball_mem_nhds x₀ zero_lt_one)
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p w ↦
    ((w - p.2) / ((T : ℝ) - p.1)) * gaussianPDFReal p.2 (Real.toNNReal ((T : ℝ) - p.1)) w * f T w
  have hev_eq : (fun p : ℝ × ℝ ↦ deriv (smoothedMartingale P W f p.1) p.2) =ᶠ[𝓝 (s₀, x₀)]
      fun p : ℝ × ℝ ↦ ∫ w : ℝ, F p w := by
    filter_upwards [hU_nhds] with p hp
    have hp1_pos : 0 < p.1 := by linarith [hp.1.1, hT_coe]
    have hp1_lt : p.1 < (T : ℝ) := by linarith [hp.1.2, hT_coe]
    rw [funext (smoothedMartingale_eq hWF hf_meas hM hp1_pos hp1_lt), deriv_sub_const]
    exact deriv_backwardHeatConv_eq_integral hT_pos (hf_meas T hT_pos) hgauss hp1_pos hp1_lt p.2
  have hdom_int : Integrable (fun w : ℝ ↦ K * gaussianPDFReal 0 T w * |f T w|) volume := by
    have hg0 : Integrable (fun w : ℝ ↦ gaussianPDFReal 0 T w * |f T w|) volume := by
      simpa only [Real.norm_eq_abs, smul_eq_mul] using
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          hT_pos.ne').mp hgauss.norm
    simpa only [mul_assoc] using hg0.const_mul K
  refine (MeasureTheory.continuousAt_of_dominated ?_ ?_ hdom_int (.of_forall fun w ↦ ?_)).congr
    hev_eq.symm
  · filter_upwards [hU_nhds] with p _ using ((((measurable_id.sub_const p.2).div_const _).mul
      (measurable_gaussianPDFReal _ _)).mul (hf_meas T hT_pos)).aestronglyMeasurable
  · filter_upwards [hU_nhds] with p hp; refine .of_forall fun w ↦ ?_
    have hball := Metric.mem_ball.mp hp.2; rw [Real.dist_eq] at hball
    rw [Real.norm_eq_abs]; dsimp [F]
    rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (hK hp.1 (by linarith [abs_sub_abs_le_abs_sub p.2 x₀]) w) (abs_nonneg _)
  · have hev_F : (fun p : ℝ × ℝ ↦ F p w) =ᶠ[𝓝 (s₀, x₀)] fun p : ℝ × ℝ ↦
        ((w - p.2) / ((T : ℝ) - p.1)) * ((√(2 * π * ((T : ℝ) - p.1)))⁻¹ *
          Real.exp (-(w - p.2) ^ 2 / (2 * ((T : ℝ) - p.1)))) * f T w := by
      filter_upwards [hU_nhds] with p hp
      have hr : 0 < (T : ℝ) - p.1 := by linarith [hp.1.2, hT_coe]
      dsimp [F]; rw [congrFun (gaussianPDFReal_def p.2 _) w, Real.coe_toNNReal _ hr.le]
    have hr₀_pos : 0 < (T : ℝ) - s₀ := by linarith [hT_coe]
    have hsub_t : ContinuousAt (fun p : ℝ × ℝ ↦ (T : ℝ) - p.1) (s₀, x₀) :=
      continuousAt_const.sub continuousAt_fst
    have hsub_y : ContinuousAt (fun p : ℝ × ℝ ↦ w - p.2) (s₀, x₀) :=
      continuousAt_const.sub continuousAt_snd
    exact (((hsub_y.div hsub_t hr₀_pos.ne').mul
      (((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hsub_t)).inv₀
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * ((T : ℝ) - s₀))).ne').mul
        (Real.continuous_exp.continuousAt.comp (((hsub_y.pow 2).neg).div
          (continuousAt_const.mul hsub_t) (mul_ne_zero two_ne_zero hr₀_pos.ne'))))).mul
      continuousAt_const).congr hev_F.symm

private lemma tendsto_smoothedMartingale_quotient (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (x z : ℝ) :
    let u := smoothedMartingale P W f
    Tendsto (fun h : ℝ ↦ (u (s₀ + h) (x + √h * z) - u s₀ x) / √h)
      (𝓝[>] 0) (𝓝 (deriv (u s₀) x * z)) := by
  intro u
  have hspace : Tendsto (fun h : ℝ ↦ (u (s₀ + h) (x + √h * z) - u (s₀ + h) x) / √h)
      (𝓝[>] 0) (𝓝 (deriv (u s₀) x * z)) := by
    by_cases hz : z = 0
    · simp only [hz, mul_zero, add_zero, sub_self, zero_div]; exact tendsto_const_nhds
    · rw [Metric.tendsto_nhds]; intro ε hε
      have habs_pos : 0 < |z| := abs_pos.mpr hz
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
        (continuousAt_deriv_smoothedMartingale hWF hf_meas hM hs₀ x) (ε / |z|) (div_pos hε habs_pos)
      let η : ℝ := min (δ₀ / 2) ((δ₀ / (2 * |z|)) ^ 2)
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < η)] with h hh
      have hh_pos : 0 < h := hh.1; have hsr_pos : 0 < √h := Real.sqrt_pos.mpr hh_pos
      have hh_lt : h < δ₀ := lt_of_lt_of_le (hh.2.trans_le (min_le_left _ _)) (by linarith)
      have hshz_lt : √h * |z| < δ₀ := by
        have hrt := (Real.sqrt_lt_sqrt hh_pos.le (hh.2.trans_le (min_le_right _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
        have hmul : √h * |z| < δ₀ / 2 := (mul_lt_mul_of_pos_right hrt habs_pos).trans_eq
          (by field_simp [habs_pos.ne'])
        linarith
      have hcd := contDiff_smoothedMartingale hWF hf_meas hM (add_pos hs₀ hh_pos)
      have hex : ∃ ξ, |ξ - x| < √h * |z| ∧
          (u (s₀ + h) (x + √h * z) - u (s₀ + h) x) / √h = deriv (u (s₀ + h)) ξ * z := by
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (u (s₀ + h))
            (by nlinarith : x + √h * z < x)
            hcd.continuous.continuousOn (hcd.differentiable (by simp)).differentiableOn
          have hz_abs : |z| = -z := abs_of_neg hneg
          exact ⟨ξ, abs_lt.mpr ⟨by nlinarith [hξ.1], by nlinarith [hξ.2]⟩, by
            rw [hd, show x - (x + √h * z) = -(√h * z) by ring]; field_simp [hsr_pos.ne', hz]; ring⟩
        · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (u (s₀ + h))
            (by nlinarith : x < x + √h * z)
            hcd.continuous.continuousOn (hcd.differentiable (by simp)).differentiableOn
          have hz_abs : |z| = z := abs_of_pos hpos
          exact ⟨ξ, abs_lt.mpr ⟨by nlinarith [hξ.1], by nlinarith [hξ.2]⟩,
            by rw [hd, add_sub_cancel_left]; field_simp [hsr_pos.ne', hz]⟩
      obtain ⟨ξ, hξ_bd, hξ_eq⟩ := hex
      have hp_dist : dist (s₀ + h, ξ) (s₀, x) < δ₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]; exact hh_lt,
          by rw [Real.dist_eq]; linarith⟩
      have hclose := hδ₀ hp_dist; rw [Real.dist_eq] at hclose ⊢
      rw [hξ_eq, ← sub_mul, abs_mul]
      exact (mul_lt_mul_of_pos_right hclose habs_pos).trans_eq (div_mul_cancel₀ ε habs_pos.ne')
  have htime : Tendsto (fun h : ℝ ↦ (u (s₀ + h) x - u s₀ x) / √h) (𝓝[>] 0) (𝓝 0) := by
    have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono 0 fun y (hy : y ∈ Ioi (0 : ℝ)) ↦ mem_compl_singleton_iff.mpr hy.ne'
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (u (s₀ + h) x - u s₀ x))
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ u s x) s₀)) :=
      ((hasDerivAt_iff_tendsto_slope_zero.mp
        (differentiableAt_and_heat_eq_smoothedMartingale hWF hf_meas hM hs₀ x).1.hasDerivAt
          ).mono_left hsub_nhds).congr fun y ↦ by simp [u, smul_eq_mul]
    have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have hprod := hsqrt0.mul hslope; rw [zero_mul] at hprod; refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hsr : √h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    calc √h * (h⁻¹ * (u (s₀ + h) x - u s₀ x))
        = √h * ((√h * √h)⁻¹ * (u (s₀ + h) x - u s₀ x)) := by rw [Real.mul_self_sqrt hh.le]
      _ = (u (s₀ + h) x - u s₀ x) / √h := by field_simp [hsr]
  simpa only [add_zero] using (hspace.add htime).congr fun h ↦ by ring
end ParabolicQuotient

/-! ### 3. Predictable-bracket increment identity and parabolic moment bound -/

section BracketIncrementBound
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma memLp_of_isPredictableQuadVar
    {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hqv : IsPredictableQuadVar ℱ P M A) (t : ℝ≥0) :
    MemLp (M t) 2 P :=
  (memLp_two_iff_integrable_sq ((hM.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable).mpr
    (((hqv.martingale_sq_sub.integrable t).add (hqv.integrable t)).congr
      (.of_forall fun _ ↦ by simp [Pi.add_apply]))

private lemma setIntegral_sq_sub_eq_of_isPredictableQuadVar [IsProbabilityMeasure P]
    {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hqv : IsPredictableQuadVar ℱ P M A)
    {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω} (hB : MeasurableSet[ℱ s] B) :
    ∫ ω in B, (M t ω - M s ω) ^ 2 ∂P = ∫ ω in B, (A t ω - A s ω) ∂P := by
  let D : Ω → ℝ := M t - M s; have hS : MemLp (M s) 2 P := memLp_of_isPredictableQuadVar hM hqv s
  have hD : MemLp D 2 P := (memLp_of_isPredictableQuadVar hM hqv t).sub hS
  have hD_ce : P[D | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ s) (hM.integrable t) (hM.integrable s),
      hM.condExp_ae_eq hst] with ω hsub hmt
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)] at hsub
    dsimp [D] at hsub ⊢; linarith
  have hcross_ce : P[M s * D | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM.stronglyAdapted s)
      (hS.integrable_mul hD) ((hM.integrable t).sub (hM.integrable s)), hD_ce] with ω hp hz
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hcross_zero : ∫ ω in B, M s ω * D ω ∂P = 0 :=
    (setIntegral_condExp (ℱ.le s) (hS.integrable_mul hD) hB).symm.trans
      (setIntegral_eq_zero_of_ae_eq_zero (hcross_ce.mono fun _ hω _ ↦ hω))
  let G1 : Ω → ℝ := fun ω ↦ M t ω ^ 2 - A t ω; let G2 : Ω → ℝ := fun ω ↦ M s ω ^ 2 - A s ω
  let G3 : Ω → ℝ := A t - A s; let G4 : Ω → ℝ := fun ω ↦ 2 * (M s ω * D ω)
  have hG1 : IntegrableOn G1 B P := (hqv.martingale_sq_sub.integrable t).integrableOn
  have hG2 : IntegrableOn G2 B P := (hqv.martingale_sq_sub.integrable s).integrableOn
  have hG3 : IntegrableOn G3 B P := ((hqv.integrable t).sub (hqv.integrable s)).integrableOn
  have hG4 : IntegrableOn G4 B P := ((hS.integrable_mul hD).const_mul 2).integrableOn
  have hdecomp : (fun ω ↦ (M t ω - M s ω) ^ 2) = fun ω ↦ (G1 - G2) ω + (G3 - G4) ω := by
    ext ω; dsimp [G1, G2, G3, G4, D]; ring
  calc ∫ ω in B, (M t ω - M s ω) ^ 2 ∂P
      = (∫ ω in B, (G1 ω - G2 ω) ∂P) + ∫ ω in B, (G3 ω - G4 ω) ∂P := by
        rw [hdecomp, integral_add (hG1.sub hG2) (hG3.sub hG4)]; rfl
    _ = ((∫ ω in B, G1 ω ∂P) - ∫ ω in B, G2 ω ∂P) + ((∫ ω in B, G3 ω ∂P) - ∫ ω in B, G4 ω ∂P) := by
        rw [integral_sub hG1 hG2, integral_sub hG3 hG4]
    _ = ∫ ω in B, (A t ω - A s ω) ∂P := by
        rw [hqv.martingale_sq_sub.setIntegral_eq hst hB, sub_self, zero_add,
          show (∫ ω in B, G4 ω ∂P) = 2 * ∫ ω in B, M s ω * D ω ∂P from integral_const_mul 2 _,
          hcross_zero, mul_zero, sub_zero]; rfl

private lemma sq_add_le_one_add_mul {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
  have hnonneg : 0 ≤ η * ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 - (a + b) ^ 2) := by
    rw [show η * ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 - (a + b) ^ 2) = (η * a - b) ^ 2 by
      have := mul_inv_cancel₀ hη.ne'; linear_combination b ^ 2 * this]
    exact sq_nonneg _
  nlinarith

private lemma add_pow_le_one_add_mul (m : ℕ) {η u v : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ m ≤ (1 + η) ^ m * u ^ m + ((min m 1 : ℕ) : ℝ) * (1 + η⁻¹) ^ m * v ^ max m 1 := by
  rcases m with _ | k; · simp
  simp only [Nat.min_eq_right (Nat.succ_pos k), Nat.cast_one, one_mul,
    Nat.max_eq_left (Nat.succ_pos k)]
  rcases le_or_gt v (η * u) with hle | hgt
  · have h1 : (u + v) ^ (k + 1) ≤ (1 + η) ^ (k + 1) * u ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have hu_le : u ≤ η⁻¹ * v := by
      have := (lt_div_iff₀' hη).mpr hgt; rw [div_eq_inv_mul] at this; exact this.le
    have h2 : (u + v) ^ (k + 1) ≤ (1 + η⁻¹) ^ (k + 1) * v ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    exact h2.trans (le_add_of_nonneg_left (by positivity))

private lemma integrable_pow_two_mul_gaussianReal (v : ℝ≥0) (j : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ (2 * j)) (gaussianReal 0 v) := by
  rcases j with _ | i; · exact integrable_const 1
  exact ((memLp_id_gaussianReal (μ := 0) (v := v)
    ((2 * (i + 1) : ℕ) : ℝ≥0)).integrable_norm_pow (by positivity)).congr
    (.of_forall fun y ↦ by simp [Real.norm_eq_abs, pow_mul, sq_abs])

private lemma ofReal_inv_mul_setIntegral_quadVar_sub_le {W W' A : ℝ≥0 → Ω → ℝ}
    (hW'_pred : IsStronglyPredictable ℱ W') (hW'_bm : IsBrownianReal W' P)
    (hW'_filt : IsFilteredPreBrownianReal ℱ W' P) (hW'_ind : W' ≡ᵐ[P] W)
    (hA_int : ∀ t : ℝ≥0, Integrable (A t) P) (hA_mono : ∀ᵐ ω ∂P, Monotone (A · ω))
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hanti : ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ m ∂nnvolume))
    (s₀ : ℝ≥0) (x₀ : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {h : ℝ≥0} (hh : 0 < h) :
    let B : Set Ω := W' s₀ ⁻¹' Ioo (x₀ - δ) (x₀ + δ)
    let K : ℝ := 1 + (s₀ : ℝ) + (h : ℝ) + (1 + η) * (|x₀| + δ) ^ 2
    let q : ℕ := max m 1
    ENNReal.ofReal (((h : ℝ))⁻¹ * ∫ ω in B, (A (s₀ + h) ω - A s₀ ω) ∂P) ≤
      ENNReal.ofReal ((P B).toReal * C * ((1 + η) ^ m * K ^ m +
        ((min m 1 : ℕ) : ℝ) * (1 + η⁻¹) ^ (m + q) * ((h : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ)))) := by
  have := (hW'_filt.hasLaw_eval 0).isProbabilityMeasure
  intro B K q; have hB_fs : MeasurableSet[ℱ s₀] B := (hW'_filt.adapted s₀) measurableSet_Ioo
  have hh_pos : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh
  let c₀ : ℝ := (1 + η) ^ m * K ^ m; let c₁ : ℝ := ((min m 1 : ℕ) : ℝ) * (1 + η⁻¹) ^ (m + q)
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀, K]; positivity
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  let μ_t : Measure ℝ≥0 := nnvolume.restrict (Ioc s₀ (s₀ + h))
  have hμt_eq : μ_t univ = ENNReal.ofReal (h : ℝ) := by
    rw [Measure.restrict_apply_univ, nnvolume_Ioc, add_tsub_cancel_left,
      ENNReal.ofReal_coe_nnreal]
  have hae_bound : ∀ᵐ ω ∂(P.restrict B), ENNReal.ofReal (A (s₀ + h) ω - A s₀ ω) ≤
      ENNReal.ofReal C * (ENNReal.ofReal ((h : ℝ) * c₀) + ENNReal.ofReal c₁ *
        ∫⁻ r, ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) ∂μ_t) := by
    filter_upwards [ae_restrict_of_ae hanti, ae_restrict_of_ae hW'_ind,
      ae_restrict_of_ae hW'_bm.cont, ae_restrict_mem (ℱ.le s₀ B hB_fs)] with ω hantiω hindω _ hωB
    have hstep : A (s₀ + h) ω - C * (∫ s in Ioc 0 (s₀ + h), (1 + (s : ℝ) + W s ω ^ 2) ^ m ∂nnvolume)
        ≤ A s₀ ω - C * ∫ s in Ioc 0 s₀, (1 + (s : ℝ) + W s ω ^ 2) ^ m ∂nnvolume :=
      hantiω (le_self_add : s₀ ≤ s₀ + h)
    have hind_int (T : ℝ≥0) : ∫ r in Ioc 0 T, (1 + (r : ℝ) + W r ω ^ 2) ^ m ∂nnvolume =
        ∫ r in Ioc 0 T, (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by rw [hindω r]
    rw [hind_int s₀, hind_int (s₀ + h)] at hstep
    have hpoly_int (T : ℝ≥0) :
        IntegrableOn (fun r : ℝ≥0 ↦ (1 + (r : ℝ) + W' r ω ^ 2) ^ m) (Ioc 0 T) nnvolume :=
      (by fun_prop : Continuous (fun r : ℝ≥0 ↦
        (1 + (r : ℝ) + W' r ω ^ 2) ^ m)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsplit : (∫ r in Ioc 0 (s₀ + h), (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume) -
        ∫ r in Ioc 0 s₀, (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume =
        ∫ r in Ioc s₀ (s₀ + h), (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le (le_self_add : s₀ ≤ s₀ + h), setIntegral_union
        (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s₀) (h2 : _ ∈ Ioc s₀ (s₀ + h)) ↦
          h1.2.not_gt h2.1) measurableSet_Ioc (hpoly_int s₀)
        ((hpoly_int (s₀ + h)).mono_set (Ioc_subset_Ioc_left zero_le)), add_sub_cancel_left]
    have hA_le : A (s₀ + h) ω - A s₀ ω ≤
        C * ∫ r in Ioc s₀ (s₀ + h), (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume := by
      have : C * (∫ r in Ioc 0 (s₀ + h), (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume) -
          C * (∫ r in Ioc 0 s₀, (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume) =
          C * ∫ r in Ioc s₀ (s₀ + h), (1 + (r : ℝ) + W' r ω ^ 2) ^ m ∂nnvolume := by
        rw [← mul_sub, hsplit]
      linarith
    have hWs₀_bd : (W' s₀ ω) ^ 2 ≤ (|x₀| + δ) ^ 2 := by
      have habs : |W' s₀ ω| ≤ |x₀| + δ := abs_le.mpr
        ⟨by linarith [hωB.1, neg_abs_le x₀], by linarith [hωB.2, le_abs_self x₀]⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hp_le : ∀ r ∈ Ioc s₀ (s₀ + h),
        ENNReal.ofReal ((1 + (r : ℝ) + W' r ω ^ 2) ^ m) ≤ ENNReal.ofReal c₀ +
          ENNReal.ofReal c₁ * ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) := fun r hr ↦ by
      have hr_coe : (r : ℝ) ≤ (s₀ : ℝ) + (h : ℝ) := by exact_mod_cast hr.2
      have h1 := sq_add_le_one_add_mul hη (W' s₀ ω) (W' r ω - W' s₀ ω); rw [add_sub_cancel] at h1
      have hbase : 1 + (r : ℝ) + W' r ω ^ 2 ≤ K + (1 + η⁻¹) * (W' r ω - W' s₀ ω) ^ 2 := by
        dsimp [K]; nlinarith
      have hreal : (1 + (r : ℝ) + W' r ω ^ 2) ^ m ≤ c₀ + c₁ * (W' r ω - W' s₀ ω) ^ (2 * q) :=
        (pow_le_pow_left₀ (by positivity) hbase m).trans
          ((add_pow_le_one_add_mul m hη (by dsimp [K]; positivity) (by positivity)).trans_eq
            (by dsimp [c₀, c₁]; rw [mul_pow, ← pow_mul, pow_add]; ring))
      have hpow_nn : 0 ≤ (W' r ω - W' s₀ ω) ^ (2 * q) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq
        (by rw [ENNReal.ofReal_add hc₀_nn (mul_nonneg hc₁_nn hpow_nn), ENNReal.ofReal_mul hc₁_nn])
    calc ENNReal.ofReal (A (s₀ + h) ω - A s₀ ω)
        ≤ ENNReal.ofReal C * ∫⁻ r, ENNReal.ofReal ((1 + (r : ℝ) + W' r ω ^ 2) ^ m) ∂μ_t := by
          refine (ENNReal.ofReal_le_ofReal hA_le).trans_eq ?_
          rw [ENNReal.ofReal_mul hC, ofReal_integral_eq_lintegral_ofReal
            ((hpoly_int (s₀ + h)).mono_set (Ioc_subset_Ioc_left zero_le))
            (.of_forall fun _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal C * ∫⁻ r, (ENNReal.ofReal c₀ +
            ENNReal.ofReal c₁ * ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q))) ∂μ_t :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hp_le) _
      _ = ENNReal.ofReal C * (ENNReal.ofReal ((h : ℝ) * c₀) + ENNReal.ofReal c₁ *
            ∫⁻ r, ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) ∂μ_t) := by
          have hmeas : Measurable (fun r : ℝ≥0 ↦ ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q))) :=
            by fun_prop
          rw [lintegral_add_left measurable_const, lintegral_const, hμt_eq,
            mul_comm (ENNReal.ofReal c₀), ← ENNReal.ofReal_mul hh_pos.le,
            lintegral_const_mul _ hmeas]
  have hG_meas : Measurable
      (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((W' p.1 p.2 - W' s₀ p.2) ^ (2 * q))) :=
    ENNReal.measurable_ofReal.comp (((hW'_pred.measurable.mono ℱ.predictable_le_prod le_rfl).sub
      (((hW'_filt.adapted s₀).mono (ℱ.le s₀) le_rfl).comp measurable_snd)).pow_const (2 * q))
  have htonelli : (∫⁻ ω in B, (∫⁻ r, ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) ∂μ_t) ∂P) ≤
      ENNReal.ofReal ((h : ℝ) * ((P B).toReal * ((h : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ)))) := by
    rw [← lintegral_prod_symm _ hG_meas.aemeasurable, lintegral_prod _ hG_meas.aemeasurable]
    have hslice : ∀ᵐ r ∂μ_t, (∫⁻ ω in B, ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) ∂P) ≤
        ENNReal.ofReal ((P B).toReal * ((h : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      let Y : Ω → ℝ := W' r - W' s₀
      have hY_meas : Measurable Y := ((hW'_filt.adapted r).mono (ℱ.le r) le_rfl).sub
        ((hW'_filt.adapted s₀).mono (ℱ.le s₀) le_rfl)
      have hlaw := hW'_filt.toIsPreBrownianReal.hasLaw_sub_of_le hr.1.le
      have hint_P : Integrable (fun ω ↦ Y ω ^ (2 * q)) P := by
        have hg := integrable_pow_two_mul_gaussianReal (r - s₀) q
        rwa [← hlaw.map_eq, integrable_map_measure (continuous_pow (2 * q)).aestronglyMeasurable
          hY_meas.aemeasurable] at hg
      have hmap_r : (P.restrict B).map Y = P B • gaussianReal 0 (r - s₀) := by
        ext S hS; rw [Measure.map_apply hY_meas hS, Measure.restrict_apply (hY_meas hS),
          smul_apply, smul_eq_mul, ← hlaw.map_eq, Measure.map_apply hY_meas hS, mul_comm]
        exact (Indep_iff _ _ P).mp (hW'_filt.indep_sub hr.1.le) _ _ ⟨S, hS, rfl⟩ hB_fs
      change (∫⁻ ω in B, ENNReal.ofReal (Y ω ^ (2 * q)) ∂P) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_P.integrableOn
        (.of_forall fun ω ↦ by dsimp [Y]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heval : ∫ ω in B, Y ω ^ (2 * q) ∂P =
          (P B).toReal * (((r - s₀ : ℝ≥0) : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ)) := by
        rw [← integral_map hY_meas.aemeasurable (continuous_pow (2 * q)).aestronglyMeasurable,
          hmap_r, integral_smul_measure, smul_eq_mul]
        simpa only [sub_zero] using congrArg ((P B).toReal * ·)
          (TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (r - s₀) q)
      rw [heval]
      have hr_le : ((r - s₀ : ℝ≥0) : ℝ) ≤ (h : ℝ) := by exact_mod_cast tsub_le_iff_left.mpr hr.2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (NNReal.coe_nonneg _) hr_le q) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
    refine (lintegral_mono_ae hslice).trans_eq ?_
    rw [lintegral_const, hμt_eq, mul_comm, ← ENNReal.ofReal_mul hh_pos.le]
  have hA_nn : 0 ≤ᵐ[P.restrict B] fun ω ↦ A (s₀ + h) ω - A s₀ ω :=
    (ae_restrict_of_ae hA_mono).mono fun _ hω ↦ sub_nonneg.mpr (hω (le_self_add : s₀ ≤ s₀ + h))
  have hPB_eq : P.restrict B univ = ENNReal.ofReal (P B).toReal := by
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal (measure_ne_top P B)]
  have hA_sub_int : IntegrableOn (fun ω ↦ A (s₀ + h) ω - A s₀ ω) B P :=
    ((hA_int (s₀ + h)).sub (hA_int s₀)).integrableOn
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le),
    ofReal_integral_eq_lintegral_ofReal hA_sub_int hA_nn]
  calc ENNReal.ofReal ((h : ℝ))⁻¹ * ∫⁻ ω in B, ENNReal.ofReal (A (s₀ + h) ω - A s₀ ω) ∂P
      ≤ ENNReal.ofReal ((h : ℝ))⁻¹ * ∫⁻ ω in B, (ENNReal.ofReal C * (ENNReal.ofReal ((h : ℝ) * c₀) +
          ENNReal.ofReal c₁ * ∫⁻ r, ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) ∂μ_t)) ∂P :=
        mul_le_mul_right (lintegral_mono_ae hae_bound) _
    _ ≤ ENNReal.ofReal ((h : ℝ))⁻¹ * (ENNReal.ofReal C *
          (ENNReal.ofReal ((h : ℝ) * c₀) * ENNReal.ofReal (P B).toReal + ENNReal.ofReal c₁ *
            ENNReal.ofReal
              ((h : ℝ) * ((P B).toReal * ((h : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ)))))) := by
        have hm_int : Measurable
            (fun ω : Ω ↦ ∫⁻ r, ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) ∂μ_t) :=
          hG_meas.lintegral_prod_left'
        have hm_sum : Measurable (fun ω : Ω ↦ ENNReal.ofReal ((h : ℝ) * c₀) +
            ENNReal.ofReal c₁ * ∫⁻ r, ENNReal.ofReal ((W' r ω - W' s₀ ω) ^ (2 * q)) ∂μ_t) :=
          measurable_const.add (measurable_const.mul hm_int)
        rw [lintegral_const_mul _ hm_sum, lintegral_add_left measurable_const, lintegral_const,
          hPB_eq, lintegral_const_mul _ hm_int]
        gcongr
    _ = ENNReal.ofReal ((P B).toReal * C * (c₀ + c₁ * ((h : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc₁_nn,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le)]
        congr 1; field_simp [hh_pos.ne']
end BracketIncrementBound

/-! ### 4. Fatou lower bound and global spatial-gradient polynomial bound -/

section SpatialGradientHelpers
private lemma map_restrict_preimage_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) {X : Ω → α} (hX : Measurable X) {S : Set α} (hS : MeasurableSet S) :
    (μ.restrict (X ⁻¹' S)).map X = (μ.map X).restrict S := by
  ext E hE; rw [Measure.map_apply hX hE, Measure.restrict_apply (hX hE), ← Set.preimage_inter,
    Measure.restrict_apply hE, Measure.map_apply hX (hE.inter hS)]

private lemma gaussianReal_map_inv_sqrt_mul' {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).map (fun x : ℝ ↦ (√(v : ℝ))⁻¹ * x) = gaussianReal 0 1 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  rw [gaussianReal_map_const_mul]; congr 1; · ring
  apply Subtype.ext; change ((√(v : ℝ))⁻¹) ^ 2 * (v : ℝ) = 1
  rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']

private def parabolicQuotient (u : ℝ → ℝ → ℝ) (s₀ h : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  ((u ((s₀ : ℝ) + (h : ℝ)) (p.1 + √(h : ℝ) * p.2) - u (s₀ : ℝ) p.1) / √(h : ℝ)) ^ 2

private lemma continuous_parabolicQuotient {u : ℝ → ℝ → ℝ}
    (hu_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t)) {s₀ h : ℝ≥0} (hs₀ : 0 < s₀) :
    Continuous (parabolicQuotient u s₀ h) := by
  have hs₀_r : 0 < (s₀ : ℝ) := NNReal.coe_pos.mpr hs₀
  exact (((((hu_smooth _ (add_pos_of_pos_of_nonneg hs₀_r h.coe_nonneg)).continuous).comp
    (continuous_fst.add (continuous_const.mul continuous_snd))).sub
    (((hu_smooth _ hs₀_r).continuous).comp continuous_fst)).div_const _).pow 2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W W' A : ℝ≥0 → Ω → ℝ} {f : ℝ≥0 → ℝ → ℝ}

private lemma lintegral_Ioo_sq_deriv_le (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hW'_pred : IsStronglyPredictable ℱ W') (hW'_bm : IsBrownianReal W' P)
    (hW'_filt : IsFilteredPreBrownianReal ℱ W' P) (hW'_ind : W' ≡ᵐ[P] W) (m : ℕ)
    (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P)
    (hqv : IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A)
    {C : ℝ} (hC : 0 ≤ C)
    (hanti : ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ m ∂nnvolume))
    {s₀ : ℝ≥0} (hs₀ : 0 < s₀) (x₀ : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let B : Set Ω := W' s₀ ⁻¹' Ioo (x₀ - δ) (x₀ + δ)
    (∫⁻ x in Ioo (x₀ - δ) (x₀ + δ),
        ENNReal.ofReal ((deriv (smoothedMartingale P W f (s₀ : ℝ)) x) ^ 2) ∂(gaussianReal 0 s₀)) ≤
      ENNReal.ofReal
        ((P B).toReal * C * ((1 + η) ^ m * (1 + (s₀ : ℝ) + (1 + η) * (|x₀| + δ) ^ 2) ^ m)) := by
  have := (hW'_filt.hasLaw_eval 0).isProbabilityMeasure
  intro B; let u := smoothedMartingale P W f
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P
  let μ_XZ : Measure (ℝ × ℝ) :=
    ((gaussianReal 0 s₀).restrict (Ioo (x₀ - δ) (x₀ + δ))).prod (gaussianReal 0 1)
  have hs₀_r : 0 < (s₀ : ℝ) := NNReal.coe_pos.mpr hs₀
  have hM_ae_u {t : ℝ≥0} (ht : 0 < t) : M t =ᵐ[P] fun ω ↦ u (t : ℝ) (W' t ω) := by
    filter_upwards [ae_eq_comp_eval_of_ae_eq_volume hWF.toIsPreBrownianReal ht
      (smoothedMartingale_ae_eq hWF hf_meas hM ht), hW'_ind] with ω hω1 hω2
    dsimp [M, u]; rw [hω1, hω2 t]
  have hQ_eq {h : ℝ≥0} (hh : 0 < h) :
      ∫⁻ p, ENNReal.ofReal (parabolicQuotient u s₀ h p) ∂μ_XZ =
        ENNReal.ofReal (((h : ℝ))⁻¹ * ∫ ω in B, (M (s₀ + h) ω - M s₀ ω) ^ 2 ∂P) := by
    have hh_pos : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh
    let X : Ω → ℝ := W' s₀; let Z : Ω → ℝ := fun ω ↦ (√(h : ℝ))⁻¹ * (W' (s₀ + h) ω - W' s₀ ω)
    have hX_fs : Measurable[ℱ s₀] X := hW'_filt.adapted s₀
    have hX_meas : Measurable X := hX_fs.mono (ℱ.le s₀) le_rfl
    have hsub_meas : Measurable (W' (s₀ + h) - W' s₀) :=
      ((hW'_filt.adapted (s₀ + h)).mono (ℱ.le (s₀ + h)) le_rfl).sub hX_meas
    have hZ_meas : Measurable Z := (measurable_const_mul _).comp hsub_meas
    have hZ_indep : Indep (MeasurableSpace.comap Z inferInstance) (ℱ s₀) P := by
      refine indep_of_indep_of_le_left (hW'_filt.indep_sub (le_self_add : s₀ ≤ s₀ + h)) ?_
      change MeasurableSpace.comap ((fun y : ℝ ↦ (√(h : ℝ))⁻¹ * y) ∘ (W' (s₀ + h) - W' s₀))
        inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_const_mul _).comap_le
    have hmap_X : (P.restrict B).map X = (gaussianReal 0 s₀).restrict (Ioo (x₀ - δ) (x₀ + δ)) := by
      rw [map_restrict_preimage_eq P hX_meas measurableSet_Ioo,
        (hW'_filt.toIsPreBrownianReal.hasLaw_eval s₀).map_eq]
    have hmap_Z : P.map Z = gaussianReal 0 1 := by
      have hlaw := hW'_filt.toIsPreBrownianReal.hasLaw_sub_of_le (le_self_add : s₀ ≤ s₀ + h)
      rw [add_tsub_cancel_left] at hlaw
      change P.map ((fun y : ℝ ↦ (√(h : ℝ))⁻¹ * y) ∘ (W' (s₀ + h) - W' s₀)) = _
      rw [← Measure.map_map (measurable_const_mul _) hsub_meas, hlaw.map_eq,
        gaussianReal_map_inv_sqrt_mul' hh]
    dsimp [μ_XZ]
    rw [← hmap_X, ← hmap_Z, ← TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le s₀)
        hX_fs hZ_meas hZ_indep (hX_fs measurableSet_Ioo),
      lintegral_map (f := fun p ↦ ENNReal.ofReal (parabolicQuotient u s₀ h p))
        (ENNReal.measurable_ofReal.comp
          (continuous_parabolicQuotient
            (fun _ ht ↦ contDiff_smoothedMartingale hWF hf_meas hM ht) hs₀).measurable)
        (hX_meas.prodMk hZ_meas)]
    have hae_B : (fun ω ↦ ENNReal.ofReal (parabolicQuotient u s₀ h (X ω, Z ω))) =ᵐ[P.restrict B]
        fun ω ↦ ENNReal.ofReal (((h : ℝ))⁻¹ * (M (s₀ + h) ω - M s₀ ω) ^ 2) := by
      filter_upwards [ae_restrict_of_ae (hM_ae_u (add_pos_of_pos_of_nonneg hs₀ h.coe_nonneg)),
        ae_restrict_of_ae (hM_ae_u hs₀)] with ω h1 h2
      have hXZ : X ω + √(h : ℝ) * Z ω = W' (s₀ + h) ω := by
        dsimp [X, Z]; field_simp [(Real.sqrt_pos.mpr hh_pos).ne']; ring
      change ENNReal.ofReal (((u ((s₀ : ℝ) + (h : ℝ)) (X ω + √(h : ℝ) * Z ω) - u (s₀ : ℝ) (W' s₀ ω))
        / √(h : ℝ)) ^ 2) = _
      rw [NNReal.coe_add] at h1
      rw [hXZ, ← h1, ← h2, div_pow, Real.sq_sqrt hh_pos.le, div_eq_inv_mul]
    rw [lintegral_congr_ae hae_B]
    have hint_diff : IntegrableOn (fun ω ↦ ((h : ℝ))⁻¹ * (M (s₀ + h) ω - M s₀ ω) ^ 2) B P :=
      (((memLp_of_isPredictableQuadVar hM hqv (s₀ + h)).sub
        (memLp_of_isPredictableQuadVar hM hqv s₀)).integrable_sq.const_mul _).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff
      (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hh_pos.le) (sq_nonneg _)), integral_const_mul]
  let hk : ℕ → ℝ≥0 := fun k ↦ ((k + 1 : ℕ) : ℝ≥0)⁻¹
  have hhk_pos (k : ℕ) : 0 < hk k := by dsimp [hk]; positivity
  have hhk_tendsto : Tendsto (fun k : ℕ ↦ (hk k : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
        (fun k ↦ by dsimp [hk]; push_cast; rfl), .of_forall fun k ↦ NNReal.coe_pos.mpr (hhk_pos k)⟩
  let q : ℕ := max m 1
  let R : ℕ → ℝ := fun k ↦ (P B).toReal * C *
    ((1 + η) ^ m * (1 + (s₀ : ℝ) + (hk k : ℝ) + (1 + η) * (|x₀| + δ) ^ 2) ^ m +
      ((min m 1 : ℕ) : ℝ) * (1 + η⁻¹) ^ (m + q) * ((hk k : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ)))
  have hQ_le_R (k : ℕ) :
      ∫⁻ p, ENNReal.ofReal (parabolicQuotient u s₀ (hk k) p) ∂μ_XZ ≤ ENNReal.ofReal (R k) := by
    rw [hQ_eq (hhk_pos k),
      setIntegral_sq_sub_eq_of_isPredictableQuadVar hM hqv (le_self_add : s₀ ≤ s₀ + hk k)
        ((hW'_filt.adapted s₀) measurableSet_Ioo)]
    exact ofReal_inv_mul_setIntegral_quadVar_sub_le hW'_pred hW'_bm hW'_filt hW'_ind hqv.integrable
      (hqv.ae_continuous_and_monotone.mono fun _ h ↦ h.2) m hC hanti s₀ x₀ hδ hη (hhk_pos k)
  have hR_lim : Tendsto (fun k ↦ ENNReal.ofReal (R k)) atTop (𝓝 (ENNReal.ofReal
      ((P B).toReal * C * ((1 + η) ^ m * (1 + (s₀ : ℝ) + (1 + η) * (|x₀| + δ) ^ 2) ^ m)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    let ψ : ℝ → ℝ := fun r ↦ (P B).toReal * C *
      ((1 + η) ^ m * (1 + (s₀ : ℝ) + r + (1 + η) * (|x₀| + δ) ^ 2) ^ m +
        ((min m 1 : ℕ) : ℝ) * (1 + η⁻¹) ^ (m + q) * (r ^ q * ((2 * q - 1 : ℕ)‼ : ℝ)))
    have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1))
    rw [← show ψ 0 =
        (P B).toReal * C * ((1 + η) ^ m * (1 + (s₀ : ℝ) + (1 + η) * (|x₀| + δ) ^ 2) ^ m) by
      dsimp [ψ]; simp [zero_pow hq_ne]]
    exact ((by dsimp [ψ]; fun_prop : Continuous ψ).tendsto 0).comp
      (tendsto_nhds_of_tendsto_nhdsWithin hhk_tendsto)
  have hpt_lim (p : ℝ × ℝ) : liminf (fun k ↦ ENNReal.ofReal (parabolicQuotient u s₀ (hk k) p))
      atTop = ENNReal.ofReal ((deriv (u (s₀ : ℝ)) p.1) ^ 2 * p.2 ^ 2) := by
    refine Tendsto.liminf_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_)
    have hq := ((tendsto_smoothedMartingale_quotient hWF hf_meas hM hs₀_r p.1 p.2).pow 2).comp
      hhk_tendsto
    rw [mul_pow] at hq; exact hq.congr fun _ ↦ rfl
  have hfatou := (lintegral_congr fun p ↦ (hpt_lim p).symm).le.trans
    ((MeasureTheory.lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp
        (continuous_parabolicQuotient
          (fun _ ht ↦ contDiff_smoothedMartingale hWF hf_meas hM ht) hs₀).measurable).trans
      ((liminf_le_liminf (.of_forall hQ_le_R)).trans_eq hR_lim.liminf_eq))
  have hdu_cont : Continuous (fun x : ℝ ↦ (deriv (u (s₀ : ℝ)) x) ^ 2) :=
    ((contDiff_smoothedMartingale hWF hf_meas hM hs₀_r).continuous_deriv (by simp)).pow 2
  have hfg_meas : Measurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((deriv (u (s₀ : ℝ)) p.1) ^ 2 * p.2 ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hdu_cont.comp continuous_fst).mul ((continuous_pow 2).comp continuous_snd)).measurable
  have hz_one : (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂(gaussianReal 0 1)) = 1 := by
    have hz_int : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
      simpa using integrable_pow_two_mul_gaussianReal 1 1
    rw [← ofReal_integral_eq_lintegral_ofReal hz_int (.of_forall sq_nonneg),
      TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one, sq, mul_zero, add_zero,
      ENNReal.ofReal_one]
  dsimp [μ_XZ] at hfatou; rw [lintegral_prod _ hfg_meas.aemeasurable] at hfatou
  simpa only [ENNReal.ofReal_mul (sq_nonneg _),
    lintegral_const_mul (f := fun z : ℝ ↦ ENNReal.ofReal (z ^ 2)) _
      (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable), hz_one, mul_one] using hfatou

private lemma sq_deriv_le_of_lintegral_Ioo_le {u : ℝ → ℝ → ℝ} (hW' : IsPreBrownianReal W' P)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (hu_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    {s₀ : ℝ≥0} (hs₀ : 0 < s₀) (x₀ : ℝ) (hbd : ∀ ⦃δ η : ℝ⦄, 0 < δ → 0 < η →
      (∫⁻ x in Ioo (x₀ - δ) (x₀ + δ), ENNReal.ofReal ((deriv (u (s₀ : ℝ)) x) ^ 2)
        ∂(gaussianReal 0 s₀)) ≤
      ENNReal.ofReal ((P (W' s₀ ⁻¹' Ioo (x₀ - δ) (x₀ + δ))).toReal * C *
        ((1 + η) ^ m * (1 + (s₀ : ℝ) + (1 + η) * (|x₀| + δ) ^ 2) ^ m))) :
    (deriv (u (s₀ : ℝ)) x₀) ^ 2 ≤ C * (1 + (s₀ : ℝ) + x₀ ^ 2) ^ m := by
  have := (hW'.hasLaw_eval 0).isProbabilityMeasure
  have hdu_cont : Continuous (fun x : ℝ ↦ (deriv (u (s₀ : ℝ)) x) ^ 2) :=
    ((hu_smooth (s₀ : ℝ) (NNReal.coe_pos.mpr hs₀)).continuous_deriv (by simp)).pow 2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hdu_cont.continuousAt (x := x₀)) ε hε
  let a : ℝ := max ((deriv (u (s₀ : ℝ)) x₀) ^ 2 - ε) 0
  have ha_le_all {δ η : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ δ₁) (hη : 0 < η) :
      a ≤ C * ((1 + η) ^ m * (1 + (s₀ : ℝ) + (1 + η) * (|x₀| + δ) ^ 2) ^ m) := by
    let I : Set ℝ := Ioo (x₀ - δ) (x₀ + δ)
    have hPB_eq : P (W' s₀ ⁻¹' I) = gaussianReal 0 s₀ I := by
      have hlaw := hW'.hasLaw_eval s₀
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioo, hlaw.map_eq]
    have hI_pos : 0 < gaussianReal 0 s₀ I := by
      have hp := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 hs₀.ne'
        (l := ((x₀ - δ : ℝ) : EReal)) (r := ((x₀ + δ : ℝ) : EReal))
        (EReal.coe_lt_coe_iff.mpr (by linarith))
      rwa [show ((↑) : ℝ → EReal) ⁻¹' Ioo ((x₀ - δ : ℝ) : EReal) ((x₀ + δ : ℝ) : EReal) = I by
        ext y; simp only [mem_preimage, mem_Ioo, I, EReal.coe_lt_coe_iff]] at hp
    have hI_lt_top : gaussianReal 0 s₀ I < ⊤ := measure_lt_top _ _
    let p : ℝ := (gaussianReal 0 s₀ I).toReal
    have hp_pos : 0 < p := ENNReal.toReal_pos hI_pos.ne' hI_lt_top.ne
    have ha_le_on : ∀ x ∈ I, a ≤ (deriv (u (s₀ : ℝ)) x) ^ 2 := fun x hx ↦ by
      refine max_le ?_ (sq_nonneg _)
      have hdist : dist x x₀ < δ₁ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hclose := hδ₁ hdist; rw [Real.dist_eq, abs_lt] at hclose; linarith [hclose.1]
    have hlow : ENNReal.ofReal (a * p) ≤
        ∫⁻ x in I, ENNReal.ofReal ((deriv (u (s₀ : ℝ)) x) ^ 2) ∂(gaussianReal 0 s₀) := by
      rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal hI_lt_top.ne,
        ← setLIntegral_const I (ENNReal.ofReal a)]
      exact setLIntegral_mono (ENNReal.measurable_ofReal.comp hdu_cont.measurable)
        fun x hx ↦ ENNReal.ofReal_le_ofReal (ha_le_on x hx)
    have hcomb := hlow.trans (hbd hδ hη); rw [hPB_eq] at hcomb
    have hrhs_nn : 0 ≤ p * C * ((1 + η) ^ m * (1 + (s₀ : ℝ) + (1 + η) * (|x₀| + δ) ^ 2) ^ m) :=
      mul_nonneg (mul_nonneg hp_pos.le hC) (by positivity)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hcomb; nlinarith
  have ha_lim : a ≤ C * (1 + (s₀ : ℝ) + x₀ ^ 2) ^ m := by
    let ηk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹; let δk : ℕ → ℝ := fun k ↦ min δ₁ (ηk k)
    have hinv0 : Tendsto ηk atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hδk0 : Tendsto δk atTop (𝓝 0) := by
      simpa only [min_eq_right hδ₁_pos.le] using (tendsto_const_nhds (x := δ₁)).min hinv0
    have htend : Tendsto (fun k : ℕ ↦
        C * ((1 + ηk k) ^ m * (1 + (s₀ : ℝ) + (1 + ηk k) * (|x₀| + δk k) ^ 2) ^ m))
        atTop (𝓝 (C * (1 + (s₀ : ℝ) + x₀ ^ 2) ^ m)) := by
      rw [← show C * ((1 + 0) ^ m * (1 + (s₀ : ℝ) + (1 + 0) * (|x₀| + 0) ^ 2) ^ m) =
          C * (1 + (s₀ : ℝ) + x₀ ^ 2) ^ m by simp [sq_abs]]
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.add hinv0).pow m).mul
        ((tendsto_const_nhds.add ((tendsto_const_nhds.add hinv0).mul
          ((tendsto_const_nhds.add hδk0).pow 2))).pow m))
    exact ge_of_tendsto htend (.of_forall fun k ↦
      ha_le_all (lt_min hδ₁_pos (by dsimp [ηk]; positivity)) (min_le_left _ _)
        (by dsimp [ηk]; positivity))
  linarith [le_max_left ((deriv (u (s₀ : ℝ)) x₀) ^ 2 - ε) 0]
end SpatialGradientHelpers

/-- **Backward-heat smoothing and spatial-gradient parabolic bound from predictable quadratic
variation**: let `W` be a real Brownian motion on `(Ω, ℱ, P)` (`hW : IsBrownianReal W P`,
`hWF : IsFilteredPreBrownianReal ℱ W P`), `m : ℕ`, and `f : ℝ≥0 → ℝ → ℝ` have Borel-measurable
slices `f t` for `0 < t`. If `M t ω = f t (W t ω) - ∫ ω', f t (W t ω') ∂P` is an `(ℱ, P)`-martingale
admitting a predictable quadratic variation `A` (`IsPredictableQuadVar ℱ P M A`) such that
`t ↦ A t ω - C * ∫ s in Ioc 0 t, (1 + s + W s ω ^ 2) ^ m ∂nnvolume` is `P`-almost surely antitone
for some `C ≥ 0`, then `f t (W t ·)` is `P`-integrable at every `t : ℝ≥0` and there exists
`u : ℝ → ℝ → ℝ` agreeing `volume`-a.e. with `x ↦ f t x - ∫ ω', f t (W t ω') ∂P` for `t > 0`, such
that on `(0, ∞) × ℝ`, `u` is spatially $C^\infty$, temporally differentiable, solves
$\partial_t u + \frac{1}{2}\partial_{xx} u = 0$, satisfies
`u t x = backwardHeatConv (u (t + r)) r x` (`t > 0`, `r > 0`), and obeys
`(deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m`. -/
theorem exists_smooth_backwardHeat_and_sq_deriv_le_of_isPredictableQuadVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    (m : ℕ) {f : ℝ≥0 → ℝ → ℝ} (hf_meas : ∀ t : ℝ≥0, 0 < t → Measurable (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P)
    {A : ℝ≥0 → Ω → ℝ}
    (hqv : IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A)
    {C : ℝ} (hC : 0 ≤ C)
    (hanti : ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ m ∂TauCeti.nnvolume)) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
    ∃ u : ℝ → ℝ → ℝ,
      (∀ t : ℝ≥0, 0 < t → (fun x ↦ f t x - ∫ ω', f t (W t ω') ∂P) =ᵐ[volume] u (t : ℝ)) ∧
      (∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t)) ∧
      (∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ u s x) t + (1 / 2 : ℝ) * deriv (deriv (u t)) x = 0) ∧
      (∀ t > 0, ∀ r > 0, ∀ x : ℝ, u t x = backwardHeatConv (u (t + r)) r x) ∧
      (∀ t > 0, ∀ x : ℝ, (deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m) := by
  obtain ⟨W', hW'_pred, hW'_bm, hW'_filt, hW'_ind⟩ :=
    hWF.exists_isStronglyPredictable_isBrownianReal_indist hW.cont
  refine ⟨integrable_comp_eval_of_sub_integral_martingale hWF hM, smoothedMartingale P W f,
    fun t ht ↦ smoothedMartingale_ae_eq hWF hf_meas hM ht,
    fun t ht ↦ contDiff_smoothedMartingale hWF hf_meas hM ht,
    fun t ht x ↦ (differentiableAt_and_heat_eq_smoothedMartingale hWF hf_meas hM ht x).1,
    fun t ht x ↦ (differentiableAt_and_heat_eq_smoothedMartingale hWF hf_meas hM ht x).2,
    fun t ht r hr x ↦ smoothedMartingale_semigroup hWF hf_meas hM ht hr x, fun t ht x ↦ ?_⟩
  rw [← Real.coe_toNNReal t ht.le]
  exact sq_deriv_le_of_lintegral_Ioo_le hW'_bm.toIsPreBrownianReal m hC
    (fun _ hs ↦ contDiff_smoothedMartingale hWF hf_meas hM hs) (Real.toNNReal_pos.mpr ht) x
    fun δ η hδ hη ↦ lintegral_Ioo_sq_deriv_le hWF hW'_pred hW'_bm hW'_filt hW'_ind m hf_meas hM
      hqv hC hanti (Real.toNNReal_pos.mpr ht) x hδ hη

/-- **Continuous-slice specialization of
`exists_smooth_backwardHeat_and_sq_deriv_le_of_isPredictableQuadVar`**: when every positive-time
slice `f t` (`0 < t`) is continuous on `ℝ`, the smooth backward-heat solution `u` agrees pointwise
everywhere on `ℝ` with `x ↦ f t x - ∫ ω', f t (W t ω') ∂P` for all `0 < t`. -/
theorem exists_smooth_backwardHeat_and_sq_deriv_le_of_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    (m : ℕ) {f : ℝ≥0 → ℝ → ℝ} (hf_cont : ∀ t : ℝ≥0, 0 < t → Continuous (f t))
    (hM : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P)
    {A : ℝ≥0 → Ω → ℝ}
    (hqv : IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A)
    {C : ℝ} (hC : 0 ≤ C)
    (hanti : ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ m ∂TauCeti.nnvolume)) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
    ∃ u : ℝ → ℝ → ℝ,
      (∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, f t x - ∫ ω', f t (W t ω') ∂P = u (t : ℝ) x) ∧
      (∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t)) ∧
      (∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ u s x) t + (1 / 2 : ℝ) * deriv (deriv (u t)) x = 0) ∧
      (∀ t > 0, ∀ r > 0, ∀ x : ℝ, u t x = backwardHeatConv (u (t + r)) r x) ∧
      (∀ t > 0, ∀ x : ℝ, (deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m) := by
  obtain ⟨hInt, u, hu_ae, hu_smooth, hu_time, hu_pde, hu_semi, hu_bd⟩ :=
    exists_smooth_backwardHeat_and_sq_deriv_le_of_isPredictableQuadVar hW hWF m
      (fun t ht ↦ (hf_cont t ht).measurable) hM hqv hC hanti
  refine ⟨hInt, u, fun t ht x ↦ ?_, hu_smooth, hu_time, hu_pde, hu_semi, hu_bd⟩
  exact congrFun (Measure.eq_of_ae_eq (hu_ae t ht) ((hf_cont t ht).sub continuous_const)
    (hu_smooth (t : ℝ) (NNReal.coe_pos.mpr ht)).continuous) x

end Papers.arxiv_2108_06694

end
end
