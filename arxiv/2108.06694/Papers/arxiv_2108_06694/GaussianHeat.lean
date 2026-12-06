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

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.CondExp

/-!
# Backward Heat Convolutions, Brownian Conditioning, and Sample-Path Rigidity

This module develops the analytical and probabilistic infrastructure underlying
M. Mania and R. Tevzadze, *"Martingale Transformations of Brownian Motion with Application to
Functional Equations"* (`arXiv:2108.06694v1`):

1. **Backward heat convolution and Hermite–Rodrigues spatial regularity**
   (`Papers.arxiv_2108_06694.backwardHeatConv`): Gaussian kernel domination against a terminal
   `gaussianReal 0 T`-integrable boundary function, strict positivity, explicit Hermite–Rodrigues
   spatial derivatives of all orders, spatial $C^\infty$ smoothness, temporal differentiability,
   and the backward heat equation $\partial_t u + \frac{1}{2} \partial_{xx} u = 0$ (together with
   its volatility-scaled counterpart $\partial_t u + \frac{\sigma^2}{2} \partial_{xx} u = 0$).
2. **Brownian conditional expectations and Lebesgue transfer**: representation of
   $\mathbb{E}[f(\sigma W_T) \mid \mathcal{F}_s]$ via `backwardHeatConv` and equivalence between
   $P$-almost-sure equality on $W_t$ ($t > 0$) and Lebesgue almost-everywhere equality on
   $\mathbb{R}$.
3. **Reflected Brownian bridge symmetry**: distribution and conditional expectation identities for
   $2 W_s - W_t$ and $W_t - 2 W_s$ when $s \le t$.
4. **Right-continuous Brownian sample-path rigidity**: almost-sure surjectivity of continuous
   Brownian sample paths onto $\mathbb{R}$, Borel measurability of $f$ from almost-sure right
   continuity of $t \mapsto f(W_t)$, and upgrade from Lebesgue almost-everywhere equality to
   pointwise equality everywhere under right continuity of $s \mapsto f(W_s)$ on $(0, \infty)$.
5. **Second-order ordinary differential equation classification**: explicit quadratic solutions of
   $f'' = 2a$ and strictly positive exponential-combination solutions of $f'' = c f$.

## Main declarations

* `Papers.arxiv_2108_06694.backwardHeatConv`, `backwardHeatConv_def`, `backwardHeatConv_apply`,
  `backwardHeatConv_of_nonpos`, `backwardHeatConv_comp_mul_left`,
  `integrable_gaussianPDFReal_mul_of_integrable_gaussianReal`, `backwardHeatConv_pos`,
  `integral_comp_eval_pos`, `iteratedDeriv_gaussianPDFReal_mean`,
  `iteratedDeriv_backwardHeatConv_space`, `integral_iteratedDeriv_succ_gaussianPDFReal_mean`,
  `contDiff_backwardHeatConv_space`, `continuous_backwardHeatConv_space`,
  `differentiable_backwardHeatConv_space`, `differentiable_deriv_backwardHeatConv_space`,
  `continuous_deriv_backwardHeatConv_space`, `differentiableAt_backwardHeatConv_time`,
  `backwardHeatConv_heat_eq`, `contDiff_backwardHeatConv_mul_space`,
  `differentiableAt_backwardHeatConv_mul_time`, `backwardHeatConv_mul_heat_eq`.
* `integrable_gaussianReal_of_integrable_comp_eval`,
  `integrable_gaussianReal_of_integrable_comp_mul_eval`,
  `condExp_comp_eval_ae_eq_backwardHeatConv`,
  `condExp_comp_mul_eval_ae_eq_backwardHeatConv`,
  `ae_eq_volume_of_ae_eq_comp_mul_eval`,
  `ae_eq_volume_of_ae_eq_comp_eval`,
  `eq_of_ae_eq_comp_mul_eval_of_continuous`,
  `eq_of_ae_eq_comp_eval_of_continuous`,
  `ae_eq_comp_eval_of_ae_eq_volume`.
* `hasLaw_two_mul_sub_of_le`, `hasLaw_sub_two_mul_of_le`,
  `integrable_comp_two_mul_sub_iff`, `integrable_comp_sub_two_mul_iff`,
  `condExp_comp_two_mul_sub_ae_eq`,
  `integral_comp_sub_two_mul_eq`, `integral_comp_two_mul_sub_eq`,
  `integral_comp_sub_two_mul_eq_eval`, `integral_comp_sub_two_mul_and_two_mul_sub_eq`.
* `ae_range_eq_univ`, `measurable_of_ae_isRightContinuous_comp`,
  `eq_of_ae_eq_of_ae_rightContinuous_comp_pos`,
  `Papers.arxiv_2108_06694.exists_quadratic_of_deriv_deriv_eq_const`,
  `Papers.arxiv_2108_06694.exists_exp_comb_of_deriv_deriv_eq_mul_of_pos`.

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`):
  * Section 2 (Eqs. (6)–(7), (9)–(10), (14)–(19)): `backwardHeatConv`, `backwardHeatConv_heat_eq`,
    `condExp_comp_eval_ae_eq_backwardHeatConv`, `ae_eq_volume_of_ae_eq_comp_eval`,
    `measurable_of_ae_isRightContinuous_comp`,
    `eq_of_ae_eq_of_ae_rightContinuous_comp_pos`,
    `Papers.arxiv_2108_06694.exists_quadratic_of_deriv_deriv_eq_const`,
    `Papers.arxiv_2108_06694.exists_exp_comb_of_deriv_deriv_eq_mul_of_pos`.
  * Section 3, Lemma 1 (Eqs. (22)–(23)):
    `hasLaw_two_mul_sub_of_le`, `hasLaw_sub_two_mul_of_le`,
    `condExp_comp_two_mul_sub_ae_eq`,
    `integral_comp_sub_two_mul_eq`,
    `integral_comp_two_mul_sub_eq`,
    `integral_comp_sub_two_mul_and_two_mul_sub_eq`.
  * Section 4 (Eqs. (46), (49), (56)):
    `iteratedDeriv_backwardHeatConv_space`, `condExp_comp_mul_eval_ae_eq_backwardHeatConv`,
    `backwardHeatConv_mul_heat_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_06694

/-! ### 1. Backward Heat Convolution, Hermite–Rodrigues Derivatives, and Heat Equation -/

section BackwardHeatConv
/-- Spatial convolution of `f : ℝ → ℝ` against the centered-at-`x` Gaussian density of variance
`r.toNNReal`, vanishing for `r ≤ 0`. For `0 < t < T`, `backwardHeatConv f (T - t) x` represents
the conditional expectation $\mathbb{E}[f(W_T) \mid W_t = x]$. -/
noncomputable def backwardHeatConv (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∫ y : ℝ, gaussianPDFReal x r.toNNReal y * f y

/-- Unfolding identity for `backwardHeatConv`. -/
theorem backwardHeatConv_def (f : ℝ → ℝ) :
    backwardHeatConv f = fun r x ↦ ∫ y : ℝ, gaussianPDFReal x r.toNNReal y * f y := by
  unfold backwardHeatConv; rfl

/-- Evaluation formula for `backwardHeatConv`. -/
theorem backwardHeatConv_apply (f : ℝ → ℝ) (r x : ℝ) :
    backwardHeatConv f r x = ∫ y : ℝ, gaussianPDFReal x r.toNNReal y * f y := by
  unfold backwardHeatConv; rfl

/-- `backwardHeatConv` vanishes identically whenever `r ≤ 0`. -/
theorem backwardHeatConv_of_nonpos {f : ℝ → ℝ} {r : ℝ} (hr : r ≤ 0) (x : ℝ) :
    backwardHeatConv f r x = 0 := by
  simp [backwardHeatConv_apply, Real.toNNReal_of_nonpos hr]

/-- Volatility-scaling identity for `backwardHeatConv`: convolving `z ↦ f (σ * z)` at variance `r`
and state `x` equals convolving `f` at variance `σ ^ 2 * r` and state `σ * x`. -/
theorem backwardHeatConv_comp_mul_left {f : ℝ → ℝ} (hf : Measurable f) {σ : ℝ} (hσ : σ ≠ 0)
    (r x : ℝ) :
    backwardHeatConv (fun z ↦ f (σ * z)) r x = backwardHeatConv f (σ ^ 2 * r) (σ * x) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [backwardHeatConv_of_nonpos hr,
      backwardHeatConv_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hr)]
  · have hr_ne : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
    have hσr_pos : 0 < σ ^ 2 * r := mul_pos (sq_pos_of_ne_zero hσ) hr
    have hσr_ne : (σ ^ 2 * r).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσr_pos).ne'
    have hnn : NNReal.mk (σ ^ 2) (sq_nonneg σ) * r.toNNReal = (σ ^ 2 * r).toNNReal := by
      ext; simp [Real.coe_toNNReal r hr.le, Real.coe_toNNReal (σ ^ 2 * r) hσr_pos.le]
    calc
      backwardHeatConv (fun z ↦ f (σ * z)) r x
          = ∫ z : ℝ, f (σ * z) ∂(gaussianReal x r.toNNReal) := by
            rw [backwardHeatConv_apply, integral_gaussianReal_eq_integral_smul hr_ne]; rfl
      _ = ∫ y : ℝ, f y ∂((gaussianReal x r.toNNReal).map (σ * ·)) :=
            (integral_map (measurable_const_mul σ).aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, f y ∂(gaussianReal (σ * x) (σ ^ 2 * r).toNNReal) := by
            rw [gaussianReal_map_const_mul, hnn]
      _ = backwardHeatConv f (σ ^ 2 * r) (σ * x) := by
            rw [backwardHeatConv_apply, integral_gaussianReal_eq_integral_smul hσr_ne]; rfl

private lemma pow_mul_exp_neg_le_factorial (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ m * Real.exp (-u) ≤ (Nat.factorial m : ℝ) := by
  have hsum : u ^ m / (Nat.factorial m : ℝ) ≤ Real.exp u :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (Real.sum_le_exp_of_nonneg hu (m + 1))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hsum
  nlinarith

private lemma abs_pow_mul_exp_neg_sq_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    |u| ^ m * Real.exp (-δ * u ^ 2) ≤ max 1 (δ⁻¹ ^ m * (Nat.factorial m : ℝ)) := by
  rcases le_or_gt |u| 1 with hu | hu
  · have hpow : |u| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have hexp : Real.exp (-δ * u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    exact ((mul_le_mul hpow hexp (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans
      (le_max_left _ _)
  · have hu_sq : |u| ≤ u ^ 2 := by
      simpa [sq_abs, sq] using mul_le_mul_of_nonneg_left hu.le (abs_nonneg u)
    have hpow : |u| ^ m ≤ δ⁻¹ ^ m * (δ * u ^ 2) ^ m := by
      calc |u| ^ m ≤ (u ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg u) hu_sq m
        _ = (δ⁻¹ * (δ * u ^ 2)) ^ m := by congr 1; field_simp [hδ.ne']
        _ = δ⁻¹ ^ m * (δ * u ^ 2) ^ m := mul_pow _ _ m
    calc |u| ^ m * Real.exp (-δ * u ^ 2)
        ≤ δ⁻¹ ^ m * ((δ * u ^ 2) ^ m * Real.exp (-(δ * u ^ 2))) := by
          rw [show -δ * u ^ 2 = -(δ * u ^ 2) by ring, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ ≤ δ⁻¹ ^ m * (Nat.factorial m : ℝ) := mul_le_mul_of_nonneg_left
            (pow_mul_exp_neg_le_factorial m (mul_nonneg hδ.le (sq_nonneg u)))
            (pow_nonneg (inv_nonneg.mpr hδ.le) m)
      _ ≤ max 1 (δ⁻¹ ^ m * (Nat.factorial m : ℝ)) := le_max_right _ _

private lemma gaussian_exponent_sub_eq {s R x y : ℝ} (hs : 0 < s) (hsR : s < R) :
    (y - x) ^ 2 / (2 * (R - s)) - y ^ 2 / (2 * R) =
      s / (2 * R * (R - s)) * (y - R / s * x) ^ 2 - x ^ 2 / (2 * s) := by
  have hR : 0 < R := hs.trans hsR
  have hRs : 0 < R - s := sub_pos.mpr hsR; field_simp [hs.ne', hR.ne', hRs.ne']; ring

private lemma abs_sub_pow_mul_gaussianPDFReal_le {T : ℝ≥0} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < (T : ℝ)) (M : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃t x : ℝ⦄, t ∈ Icc t₁ t₂ → |x| ≤ M → ∀ y : ℝ,
      |y - x| ^ m * gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y ≤
        C * gaussianPDFReal 0 T y := by
  have hT_pos : 0 < (T : ℝ) := ht₁.trans (ht₁₂.trans_lt ht₂)
  let R : ℝ := (T : ℝ) - t₁ / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hTt₁_pos : 0 < (T : ℝ) - t₁ := by linarith
  have hTt₂_pos : 0 < (T : ℝ) - t₂ := sub_pos.mpr ht₂
  let δ : ℝ := 1 / (2 * ((T : ℝ) - t₁)) - 1 / (2 * R)
  have hδ_pos : 0 < δ :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by dsimp [R]; linarith))
  let Bm : ℝ := max 1 (δ⁻¹ ^ m * (Nat.factorial m : ℝ))
  let K : ℝ := (√(2 * π * ((T : ℝ) - t₂)))⁻¹ / (√(2 * π * (T : ℝ)))⁻¹ * Bm * Real.exp (M ^ 2 / t₁)
  refine ⟨K, by positivity, fun t x ht hx y ↦ ?_⟩
  have hTt_pos : 0 < (T : ℝ) - t := hTt₂_pos.trans_le (sub_le_sub_left ht.2 _)
  have hinv_le : (√(2 * π * ((T : ℝ) - t)))⁻¹ ≤ (√(2 * π * ((T : ℝ) - t₂)))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2 _) (by positivity)))
  have hexp_split : -(y - x) ^ 2 / (2 * ((T : ℝ) - t)) ≤
      -δ * (y - x) ^ 2 + (-(y - x) ^ 2 / (2 * R)) := by
    have hdiv : (y - x) ^ 2 / (2 * ((T : ℝ) - t₁)) ≤ (y - x) ^ 2 / (2 * ((T : ℝ) - t)) := by
      simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by linarith [ht.1])) (sq_nonneg (y - x))
    rw [show -δ * (y - x) ^ 2 + (-(y - x) ^ 2 / (2 * R)) = -((y - x) ^ 2 / (2 * ((T : ℝ) - t₁)))
      by dsimp [δ]; ring, neg_div]
    linarith
  have hexp_dom : -(y - x) ^ 2 / (2 * R) ≤ -y ^ 2 / (2 * (T : ℝ)) + M ^ 2 / t₁ := by
    have hid := gaussian_exponent_sub_eq (s := t₁ / 2) (R := (T : ℝ)) (x := x) (y := y)
      (by positivity) (by linarith)
    change (y - x) ^ 2 / (2 * R) - y ^ 2 / (2 * (T : ℝ)) = _ at hid
    have hnonneg : 0 ≤ (t₁ / 2) / (2 * (T : ℝ) * R) * (y - (T : ℝ) / (t₁ / 2) * x) ^ 2 := by
      positivity
    have hx_sq : x ^ 2 ≤ M ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hx_div : x ^ 2 / (2 * (t₁ / 2)) ≤ M ^ 2 / t₁ := by
      rw [show 2 * (t₁ / 2) = t₁ by ring]; exact div_le_div_of_nonneg_right hx_sq ht₁.le
    rw [neg_div, neg_div]; linarith
  rw [congrFun (gaussianPDFReal_def x _) y, Real.coe_toNNReal _ hTt_pos.le,
    congrFun (gaussianPDFReal_def 0 T) y, sub_zero]
  have hexp_total : Real.exp (-(y - x) ^ 2 / (2 * ((T : ℝ) - t))) ≤
      Real.exp (-δ * (y - x) ^ 2) * Real.exp (M ^ 2 / t₁) * Real.exp (-y ^ 2 / (2 * (T : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hpoly_bd : |y - x| ^ m * Real.exp (-δ * (y - x) ^ 2) ≤ Bm :=
    abs_pow_mul_exp_neg_sq_le m hδ_pos (y - x)
  have hspT : (√(2 * π * (T : ℝ)))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  calc |y - x| ^ m * ((√(2 * π * ((T : ℝ) - t)))⁻¹ *
        Real.exp (-(y - x) ^ 2 / (2 * ((T : ℝ) - t))))
      ≤ |y - x| ^ m * ((√(2 * π * ((T : ℝ) - t₂)))⁻¹ * (Real.exp (-δ * (y - x) ^ 2) *
          Real.exp (M ^ 2 / t₁) * Real.exp (-y ^ 2 / (2 * (T : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinv_le hexp_total (Real.exp_nonneg _)
          (by positivity)) (pow_nonneg (abs_nonneg _) m)
    _ = (√(2 * π * ((T : ℝ) - t₂)))⁻¹ * (|y - x| ^ m * Real.exp (-δ * (y - x) ^ 2)) *
          Real.exp (M ^ 2 / t₁) * Real.exp (-y ^ 2 / (2 * (T : ℝ))) := by ring
    _ ≤ (√(2 * π * ((T : ℝ) - t₂)))⁻¹ * Bm * Real.exp (M ^ 2 / t₁) *
          Real.exp (-y ^ 2 / (2 * (T : ℝ))) := by gcongr
    _ = K * ((√(2 * π * (T : ℝ)))⁻¹ * Real.exp (-y ^ 2 / (2 * (T : ℝ)))) := by
        dsimp [K]; field_simp [hspT]

private lemma integrable_gaussianPDFReal_zero_mul {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hInt : Integrable f (gaussianReal 0 T)) :
    Integrable (fun y : ℝ ↦ gaussianPDFReal 0 T y * f y) volume :=
  (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hT.ne').mp hInt

private lemma integrable_of_le_mul_gaussianPDFReal_zero {T : ℝ≥0} (hT : 0 < T)
    {f K : ℝ → ℝ} (hf : Measurable f) (hK : Measurable K)
    (hInt : Integrable f (gaussianReal 0 T)) (C : ℝ)
    (hbd : ∀ y : ℝ, |K y| ≤ C * gaussianPDFReal 0 T y) :
    Integrable (fun y ↦ K y * f y) volume := by
  refine ((integrable_gaussianPDFReal_zero_mul hT hInt.norm).const_mul C).mono'
    (hK.mul hf).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hbd y) (abs_nonneg _)).trans_eq (by ring)

/-- If `f` is Borel measurable and integrable with respect to `gaussianReal 0 T` (`0 < T`), then
for every `0 < t < T` and `x : ℝ`, the product `y ↦ gaussianPDFReal x (T - t).toNNReal y * f y`
is Lebesgue integrable on `ℝ`. -/
theorem integrable_gaussianPDFReal_mul_of_integrable_gaussianReal {T : ℝ≥0} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (x : ℝ) :
    Integrable (fun y ↦ gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y * f y) volume := by
  obtain ⟨C, _, hC⟩ := abs_sub_pow_mul_gaussianPDFReal_le ht₀ le_rfl htT |x| 0
  refine integrable_of_le_mul_gaussianPDFReal_zero hT hf (measurable_gaussianPDFReal _ _) hInt C
    fun y ↦ ?_
  rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  simpa only [pow_zero, one_mul] using hC ⟨le_rfl, le_rfl⟩ le_rfl y

/-- If `f` is Borel measurable, strictly positive everywhere, and integrable against
`gaussianReal 0 T` (`0 < T`), then `backwardHeatConv f (T - t) x > 0` for all `0 < t < T` and
`x : ℝ`. -/
theorem backwardHeatConv_pos {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 T)) (hf_pos : ∀ y : ℝ, 0 < f y)
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (x : ℝ) :
    0 < backwardHeatConv f ((T : ℝ) - t) x := by
  rw [backwardHeatConv_apply]
  have hr_ne : Real.toNNReal ((T : ℝ) - t) ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr htT)).ne'
  have hpos : ∀ y : ℝ, 0 < gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y * f y := fun y ↦
    mul_pos (gaussianPDFReal_pos x _ y hr_ne) (hf_pos y)
  have hsupp : Function.support
      (fun y ↦ gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y * f y) = univ :=
    eq_univ_iff_forall.mpr fun y ↦ (hpos y).ne'
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hpos y).le)
    (integrable_gaussianPDFReal_mul_of_integrable_gaussianReal hT hf hInt ht₀ htT x), hsupp,
    Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- For any pre-Brownian motion `W` under `P` and any everywhere strictly positive function `f`
such that `ω ↦ f (W t ω)` is `P`-integrable, the expectation `∫ ω, f (W t ω) ∂P` is strictly
positive for every `t : ℝ≥0` (including `t = 0`). -/
theorem integral_comp_eval_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {f : ℝ → ℝ}
    (hf_pos : ∀ y : ℝ, 0 < f y) {t : ℝ≥0} (hInt : Integrable (fun ω ↦ f (W t ω)) P) :
    0 < ∫ ω, f (W t ω) ∂P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hsupp : Function.support (fun ω ↦ f (W t ω)) = univ :=
    eq_univ_iff_forall.mpr fun ω ↦ (hf_pos (W t ω)).ne'
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hf_pos (W t ω)).le) hInt, hsupp, measure_univ]
  exact zero_lt_one

private lemma hasDerivAt_gaussianPDFReal_mean {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    HasDerivAt (fun z ↦ gaussianPDFReal z r.toNNReal y)
      (((y - x) / r) * gaussianPDFReal x r.toNNReal y) x := by
  have hfun : (fun z ↦ gaussianPDFReal z r.toNNReal y) =
      fun z ↦ (√(2 * π * r))⁻¹ * Real.exp (-(y - z) ^ 2 / (2 * r)) := by
    ext z; rw [congrFun (gaussianPDFReal_def z r.toNNReal) y, Real.coe_toNNReal r hr.le]
  rw [hfun, congrFun (gaussianPDFReal_def x r.toNNReal) y, Real.coe_toNNReal r hr.le]
  have hq : HasDerivAt (fun z : ℝ ↦ -(y - z) ^ 2 / (2 * r)) ((y - x) / r) x :=
    ((((hasDerivAt_id' x).const_sub y).pow 2).neg.div_const (2 * r)).congr_deriv
      (by field_simp [hr.ne']; ring)
  exact (hq.exp.const_mul (√(2 * π * r))⁻¹).congr_deriv (by ring)

/-- Explicit Hermite–Rodrigues formula for the `k`-th derivative of the Gaussian kernel
`z ↦ gaussianPDFReal z r.toNNReal y` with respect to its mean parameter `z` (`0 < r`):
`∂_x^k G_r(x, y) = r^{-k/2} H_k((y - x) / √r) G_r(x, y)`. -/
theorem iteratedDeriv_gaussianPDFReal_mean {r : ℝ} (hr : 0 < r) (k : ℕ) (x y : ℝ) :
    iteratedDeriv k (fun z ↦ gaussianPDFReal z r.toNNReal y) x =
      (√r)⁻¹ ^ k * Polynomial.aeval ((y - x) / √r) (Polynomial.hermite k) *
        gaussianPDFReal x r.toNNReal y := by
  have hsr_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hφ : HasDerivAt (fun z : ℝ ↦ (y - z) / √r) (-(√r)⁻¹) x :=
      (((hasDerivAt_id' x).const_sub y).div_const (√r)).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun z ↦ Polynomial.aeval ((y - z) / √r) (Polynomial.hermite k))
        (Polynomial.aeval ((y - x) / √r) (Polynomial.derivative (Polynomial.hermite k)) *
          (-(√r)⁻¹)) x := by
      have hp : HasDerivAt (fun u : ℝ ↦ Polynomial.aeval u (Polynomial.hermite k))
          (Polynomial.aeval ((y - x) / √r) (Polynomial.derivative (Polynomial.hermite k)))
          ((y - x) / √r) := (Polynomial.hermite k).hasDerivAt_aeval ((y - x) / √r)
      exact hp.comp x hφ
    have hprod : HasDerivAt
        (fun z ↦ (√r)⁻¹ ^ k * Polynomial.aeval ((y - z) / √r) (Polynomial.hermite k) *
          gaussianPDFReal z r.toNNReal y)
        ((√r)⁻¹ ^ k * (Polynomial.aeval ((y - x) / √r)
          (Polynomial.derivative (Polynomial.hermite k)) * (-(√r)⁻¹)) *
          gaussianPDFReal x r.toNNReal y +
          (√r)⁻¹ ^ k * Polynomial.aeval ((y - x) / √r) (Polynomial.hermite k) *
          (((y - x) / r) * gaussianPDFReal x r.toNNReal y)) x :=
      (hpoly.const_mul ((√r)⁻¹ ^ k)).mul (hasDerivAt_gaussianPDFReal_mean hr x y)
    rw [hprod.deriv]
    have hr_split : (y - x) / r = (√r)⁻¹ * ((y - x) / √r) := by
      have hsq : √r * √r = r := Real.mul_self_sqrt hr.le
      calc (y - x) / r = (y - x) / (√r * √r) := by rw [hsq]
        _ = (√r)⁻¹ * ((y - x) / √r) := by field_simp [hsr_ne]
    rw [hr_split, Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X, pow_succ]; ring

private lemma hasDerivAt_iteratedDeriv_gaussianPDFReal_mean {r : ℝ} (hr : 0 < r) (k : ℕ)
    (x y : ℝ) :
    HasDerivAt (fun z ↦ iteratedDeriv k (fun w ↦ gaussianPDFReal w r.toNNReal y) z)
      (iteratedDeriv (k + 1) (fun w ↦ gaussianPDFReal w r.toNNReal y) x) x := by
  have hdiff : DifferentiableAt ℝ
      (fun z ↦ iteratedDeriv k (fun w ↦ gaussianPDFReal w r.toNNReal y) z) x := by
    rw [show (fun z ↦ iteratedDeriv k (fun w ↦ gaussianPDFReal w r.toNNReal y) z) =
      fun z ↦ (√r)⁻¹ ^ k * Polynomial.aeval ((y - z) / √r) (Polynomial.hermite k) *
        gaussianPDFReal z r.toNNReal y from
      funext fun z ↦ iteratedDeriv_gaussianPDFReal_mean hr k z y]
    have hφ : DifferentiableAt ℝ (fun z : ℝ ↦ (y - z) / √r) x :=
      ((differentiableAt_id.const_sub y).div_const (√r))
    exact ((((Polynomial.hermite k).differentiableAt_aeval.comp x hφ).const_mul _).mul
      (hasDerivAt_gaussianPDFReal_mean hr x y).differentiableAt)
  rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt

private lemma abs_aeval_hermite_le (k : ℕ) (u : ℝ) :
    |Polynomial.aeval u (Polynomial.hermite k)| ≤
      ∑ j ∈ Finset.range (k + 1), |((Polynomial.hermite k).coeff j : ℝ)| * |u| ^ j := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_hermite]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  simp [Algebra.smul_def, abs_mul, mul_comm]

private lemma abs_iteratedDeriv_gaussianPDFReal_mean_le {T : ℝ≥0} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < (T : ℝ)) (M : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃t x : ℝ⦄, t ∈ Icc t₁ t₂ → |x| ≤ M → ∀ y : ℝ,
      |iteratedDeriv k (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x| ≤
        C * gaussianPDFReal 0 T y := by
  have hTt₂ : 0 < (T : ℝ) - t₂ := sub_pos.mpr ht₂
  choose Cj hCj_nn hCj using fun j : ℕ ↦ abs_sub_pow_mul_gaussianPDFReal_le ht₁ ht₁₂ ht₂ M j
  let R₀ : ℝ := √((T : ℝ) - t₂)
  have hR₀ : 0 < R₀ := Real.sqrt_pos.mpr hTt₂
  let C : ℝ := R₀⁻¹ ^ k * ∑ j ∈ Finset.range (k + 1),
    |((Polynomial.hermite k).coeff j : ℝ)| * R₀⁻¹ ^ j * Cj j
  have hC_nn : 0 ≤ C :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hR₀.le) k) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hR₀.le) j)) (hCj_nn j))
  refine ⟨C, hC_nn, fun t x ht hx y ↦ ?_⟩
  have hr : 0 < (T : ℝ) - t := hTt₂.trans_le (sub_le_sub_left ht.2 _)
  have hinv_le : (√((T : ℝ) - t))⁻¹ ≤ R₀⁻¹ :=
    inv_anti₀ hR₀ (Real.sqrt_le_sqrt (sub_le_sub_left ht.2 _))
  rw [iteratedDeriv_gaussianPDFReal_mean hr k x y, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) k),
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  have hpow_k : (√((T : ℝ) - t))⁻¹ ^ k ≤ R₀⁻¹ ^ k :=
    pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hinv_le k
  have hpdf_nn : 0 ≤ gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y :=
    gaussianPDFReal_nonneg _ _ _
  have hsum_le : |Polynomial.aeval ((y - x) / √((T : ℝ) - t)) (Polynomial.hermite k)| *
      gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y ≤
      (∑ j ∈ Finset.range (k + 1),
        |((Polynomial.hermite k).coeff j : ℝ)| * R₀⁻¹ ^ j * Cj j) *
        gaussianPDFReal 0 T y := by
    calc |Polynomial.aeval ((y - x) / √((T : ℝ) - t)) (Polynomial.hermite k)| *
          gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y
        ≤ (∑ j ∈ Finset.range (k + 1), |((Polynomial.hermite k).coeff j : ℝ)| *
            |(y - x) / √((T : ℝ) - t)| ^ j) * gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y :=
          mul_le_mul_of_nonneg_right (abs_aeval_hermite_le k _) hpdf_nn
      _ = ∑ j ∈ Finset.range (k + 1), |((Polynomial.hermite k).coeff j : ℝ)| *
            (√((T : ℝ) - t))⁻¹ ^ j *
            (|y - x| ^ j * gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hr), div_pow, div_eq_mul_inv, inv_pow]; ring
      _ ≤ ∑ j ∈ Finset.range (k + 1), |((Polynomial.hermite k).coeff j : ℝ)| * R₀⁻¹ ^ j *
            (Cj j * gaussianPDFReal 0 T y) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
              hinv_le j) (abs_nonneg _))
            (hCj j ht hx y) (mul_nonneg (pow_nonneg (abs_nonneg _) j) hpdf_nn)
            (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hR₀.le) j))
      _ = (∑ j ∈ Finset.range (k + 1),
            |((Polynomial.hermite k).coeff j : ℝ)| * R₀⁻¹ ^ j * Cj j) * gaussianPDFReal 0 T y := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc (√((T : ℝ) - t))⁻¹ ^ k *
        |Polynomial.aeval ((y - x) / √((T : ℝ) - t)) (Polynomial.hermite k)| *
        gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y
      = (√((T : ℝ) - t))⁻¹ ^ k * (|Polynomial.aeval ((y - x) / √((T : ℝ) - t))
          (Polynomial.hermite k)| * gaussianPDFReal x (Real.toNNReal ((T : ℝ) - t)) y) := by ring
    _ ≤ R₀⁻¹ ^ k * ((∑ j ∈ Finset.range (k + 1), |((Polynomial.hermite k).coeff j : ℝ)| *
          R₀⁻¹ ^ j * Cj j) * gaussianPDFReal 0 T y) :=
        mul_le_mul hpow_k hsum_le (mul_nonneg (abs_nonneg _) hpdf_nn)
          (pow_nonneg (inv_nonneg.mpr hR₀.le) k)
    _ = C * gaussianPDFReal 0 T y := by dsimp [C]; ring

private lemma measurable_iteratedDeriv_gaussianPDFReal_mean {r : ℝ} (hr : 0 < r) (k : ℕ)
    (x : ℝ) :
    Measurable (fun y ↦ iteratedDeriv k (fun z ↦ gaussianPDFReal z r.toNNReal y) x) := by
  rw [show (fun y ↦ iteratedDeriv k (fun z ↦ gaussianPDFReal z r.toNNReal y) x) =
    fun y ↦ (√r)⁻¹ ^ k * Polynomial.aeval ((y - x) / √r) (Polynomial.hermite k) *
      gaussianPDFReal x r.toNNReal y from
    funext fun y ↦ iteratedDeriv_gaussianPDFReal_mean hr k x y]
  exact ((((Polynomial.hermite k).differentiable_aeval.continuous.measurable.comp
    ((measurable_id.sub_const x).div_const _)).const_mul _).mul (measurable_gaussianPDFReal _ _))

private lemma hasDerivAt_integral_iteratedDeriv_gaussianPDFReal_space {T : ℝ≥0} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt
      (fun x ↦ ∫ y : ℝ,
        iteratedDeriv k (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x * f y)
      (∫ y : ℝ,
        iteratedDeriv (k + 1) (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x₀ *
          f y) x₀ := by
  have hr : 0 < (T : ℝ) - t := sub_pos.mpr htT
  let M : ℝ := |x₀| + 1
  obtain ⟨C₀, _, hC₀⟩ := abs_iteratedDeriv_gaussianPDFReal_mean_le ht₀ le_rfl htT M k
  obtain ⟨C₁, _, hC₁⟩ := abs_iteratedDeriv_gaussianPDFReal_mean_le ht₀ le_rfl htT M (k + 1)
  have hball_le : ∀ x ∈ Metric.ball x₀ 1, |x| ≤ M := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hx; dsimp [M]; linarith [abs_sub_abs_le_abs_sub x x₀]
  have hF_int := integrable_of_le_mul_gaussianPDFReal_zero hT hf
    (measurable_iteratedDeriv_gaussianPDFReal_mean hr k x₀) hInt C₀
    (fun y ↦ hC₀ ⟨le_rfl, le_rfl⟩ (by dsimp [M]; linarith) y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦
      ((measurable_iteratedDeriv_gaussianPDFReal_mean hr k x).mul hf).aestronglyMeasurable)
    hF_int
    ((measurable_iteratedDeriv_gaussianPDFReal_mean hr (k + 1) x₀).mul hf).aestronglyMeasurable
    (Eventually.of_forall fun y x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hC₁ ⟨le_rfl, le_rfl⟩ (hball_le x hx) y)
        (abs_nonneg _)).trans_eq (by ring))
    ((integrable_gaussianPDFReal_zero_mul hT hInt.norm).const_mul C₁)
    (Eventually.of_forall fun y x _ ↦
      (hasDerivAt_iteratedDeriv_gaussianPDFReal_mean hr k x y).mul_const (f y))).2

private lemma iteratedDeriv_backwardHeatConv_space_and_diff {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (k : ℕ) :
    (∀ x : ℝ, iteratedDeriv k (fun z ↦ backwardHeatConv f ((T : ℝ) - t) z) x =
      ∫ y : ℝ,
        iteratedDeriv k (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x * f y) ∧
    Differentiable ℝ (iteratedDeriv k (fun z ↦ backwardHeatConv f ((T : ℝ) - t) z)) := by
  induction k with
  | zero =>
    have heq : ∀ x : ℝ, iteratedDeriv 0 (fun z ↦ backwardHeatConv f ((T : ℝ) - t) z) x =
        ∫ y : ℝ,
          iteratedDeriv 0 (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x * f y :=
      fun x ↦ by simp [backwardHeatConv_apply, iteratedDeriv_zero]
    refine ⟨heq, fun x ↦ ?_⟩
    rw [funext heq]
    exact (hasDerivAt_integral_iteratedDeriv_gaussianPDFReal_space hT hf hInt ht₀ htT 0
      x).differentiableAt
  | succ k ih =>
    have heq : ∀ x : ℝ, iteratedDeriv (k + 1) (fun z ↦ backwardHeatConv f ((T : ℝ) - t) z) x =
        ∫ y : ℝ,
          iteratedDeriv (k + 1) (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x *
            f y := fun x ↦ by
      rw [iteratedDeriv_succ, funext ih.1]
      exact (hasDerivAt_integral_iteratedDeriv_gaussianPDFReal_space hT hf hInt ht₀ htT k
        x).deriv
    refine ⟨heq, fun x ↦ ?_⟩
    rw [funext heq]
    exact (hasDerivAt_integral_iteratedDeriv_gaussianPDFReal_space hT hf hInt ht₀ htT (k + 1)
      x).differentiableAt

/-- Differentiation under the integral sign of arbitrary spatial order `k` for `backwardHeatConv`
when `f` is `gaussianReal 0 T`-integrable (`0 < t < T`). -/
theorem iteratedDeriv_backwardHeatConv_space {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 T)) {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ))
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun z ↦ backwardHeatConv f ((T : ℝ) - t) z) x =
      ∫ y : ℝ,
        iteratedDeriv k (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x * f y :=
  (iteratedDeriv_backwardHeatConv_space_and_diff hT hf hInt ht₀ htT k).1 x

/-- Every positive-order spatial derivative (`k + 1 ≥ 1`) of `z ↦ gaussianPDFReal z r.toNNReal y`
(`0 < r`) has total integral `0` over `y : ℝ`. -/
theorem integral_iteratedDeriv_succ_gaussianPDFReal_mean {r : ℝ} (hr : 0 < r) (k : ℕ) (x : ℝ) :
    ∫ y : ℝ, iteratedDeriv (k + 1) (fun z ↦ gaussianPDFReal z r.toNNReal y) x = 0 := by
  let T : ℝ≥0 := NNReal.mk (r + 1) (by linarith)
  have hT : 0 < T := NNReal.coe_pos.mp (by change (0 : ℝ) < r + 1; linarith)
  have hsub : (T : ℝ) - 1 = r := by change (r + 1) - 1 = r; ring
  have hconv_one : (fun z : ℝ ↦ backwardHeatConv (fun _ ↦ (1 : ℝ)) ((T : ℝ) - 1) z) =
      fun _ ↦ (1 : ℝ) := by
    ext z; rw [backwardHeatConv_apply, hsub]; simp_rw [mul_one]
    exact integral_gaussianPDFReal_eq_one z (Real.toNNReal_pos.mpr hr).ne'
  have hid := iteratedDeriv_backwardHeatConv_space hT measurable_const
    (integrable_const (1 : ℝ)) zero_lt_one (by change (1 : ℝ) < r + 1; linarith) (k + 1) x
  rw [hconv_one] at hid
  simp only [hsub, mul_one, iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte] at hid
  exact hid.symm

/-- Spatial $C^\infty$ smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `y ↦ backwardHeatConv f (T - t) y`
for `0 < t < T` whenever `f` is Borel measurable and integrable under `gaussianReal 0 T`. -/
theorem contDiff_backwardHeatConv_space {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 T)) {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ backwardHeatConv f ((T : ℝ) - t) y) :=
  contDiff_of_differentiable_iteratedDeriv fun k _ ↦
    (iteratedDeriv_backwardHeatConv_space_and_diff hT hf hInt ht₀ htT k).2

/-- Spatial continuity of `y ↦ backwardHeatConv f (T - t) y` for `0 < t < T`. -/
theorem continuous_backwardHeatConv_space {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 T)) {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) :
    Continuous (fun y ↦ backwardHeatConv f ((T : ℝ) - t) y) :=
  (contDiff_backwardHeatConv_space hT hf hInt ht₀ htT).continuous

/-- Spatial differentiability of `y ↦ backwardHeatConv f (T - t) y` for `0 < t < T`. -/
theorem differentiable_backwardHeatConv_space {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) :
    Differentiable ℝ (fun y ↦ backwardHeatConv f ((T : ℝ) - t) y) := by
  simpa only [iteratedDeriv_zero] using
    (iteratedDeriv_backwardHeatConv_space_and_diff hT hf hInt ht₀ htT 0).2

/-- Differentiability of the first spatial derivative of `y ↦ backwardHeatConv f (T - t) y` for
`0 < t < T`. -/
theorem differentiable_deriv_backwardHeatConv_space {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) :
    Differentiable ℝ (deriv (fun y ↦ backwardHeatConv f ((T : ℝ) - t) y)) := by
  simpa only [iteratedDeriv_one] using
    (iteratedDeriv_backwardHeatConv_space_and_diff hT hf hInt ht₀ htT 1).2

/-- Continuity of the first spatial derivative of `y ↦ backwardHeatConv f (T - t) y` for
`0 < t < T`. -/
theorem continuous_deriv_backwardHeatConv_space {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) :
    Continuous (deriv (fun y ↦ backwardHeatConv f ((T : ℝ) - t) y)) :=
  (differentiable_deriv_backwardHeatConv_space hT hf hInt ht₀ htT).continuous

private lemma hasDerivAt_gaussianPDFReal_var_pos {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ gaussianPDFReal x u.toNNReal y)
      ((1 / 2 : ℝ) * iteratedDeriv 2 (fun z ↦ gaussianPDFReal z r.toNNReal y) x) r := by
  have hev : (fun u : ℝ ↦ gaussianPDFReal x u.toNNReal y) =ᶠ[𝓝 r]
      fun u : ℝ ↦ (√(2 * π * u))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * u)) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    rw [congrFun (gaussianPDFReal_def x u.toNNReal) y, Real.coe_toNNReal u hu.le]
  have h2pi_pos : 0 < 2 * π * r := by positivity
  have hsr_ne : √(2 * π * r) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ (√(2 * π * u))⁻¹) (-(π / (√(2 * π * r) ^ 3))) r := by
    have hm : HasDerivAt (fun u : ℝ ↦ 2 * π * u) (2 * π) r :=
      ((hasDerivAt_id' r).const_mul (2 * π)).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun u : ℝ ↦ √(2 * π * u)) (π / √(2 * π * r)) r :=
      (hm.sqrt h2pi_pos.ne').congr_deriv (by field_simp [hsr_ne])
    exact (hsqrt.inv hsr_ne).congr_deriv (by
      rw [show √(2 * π * r) ^ 3 = √(2 * π * r) ^ 2 * √(2 * π * r) by ring,
        Real.sq_sqrt h2pi_pos.le]
      field_simp [hsr_ne])
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(y - x) ^ 2 / (2 * u)))
      (((y - x) ^ 2 / (2 * r ^ 2)) * Real.exp (-(y - x) ^ 2 / (2 * r))) r := by
    have hm : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 r :=
      ((hasDerivAt_id' r).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hq : HasDerivAt (fun u : ℝ ↦ -(y - x) ^ 2 * (2 * u)⁻¹)
        ((y - x) ^ 2 / (2 * r ^ 2)) r :=
      ((hm.inv (by positivity : 2 * r ≠ 0)).const_mul (-(y - x) ^ 2)).congr_deriv
        (by field_simp [hr.ne'])
    have hq' : HasDerivAt (fun u : ℝ ↦ -(y - x) ^ 2 / (2 * u))
        ((y - x) ^ 2 / (2 * r ^ 2)) r := by simpa only [div_eq_mul_inv] using hq
    exact hq'.exp.congr_deriv (by ring)
  refine ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
  have hH2 : Polynomial.aeval ((y - x) / √r) (Polynomial.hermite 2) =
      ((y - x) / √r) ^ 2 - 1 := by
    rw [Polynomial.hermite_succ, Polynomial.hermite_succ, Polynomial.hermite_zero]; simp [sq]
  rw [iteratedDeriv_gaussianPDFReal_mean hr 2 x y, hH2,
    congrFun (gaussianPDFReal_def x r.toNNReal) y, Real.coe_toNNReal r hr.le]
  have hsq_2pi : √(2 * π * r) ^ 2 = 2 * π * r := Real.sq_sqrt h2pi_pos.le
  have hsq_r : √r ^ 2 = r := Real.sq_sqrt hr.le
  rw [div_pow, hsq_r, show -(π / √(2 * π * r) ^ 3) = -(1 / (2 * r)) * (√(2 * π * r))⁻¹ by
    rw [pow_succ, hsq_2pi]; field_simp [hr.ne', Real.pi_pos.ne', hsr_ne], inv_pow, hsq_r]
  field_simp [hr.ne', hsr_ne]; ring

private lemma hasDerivAt_backwardHeatConv_time_aux {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (x : ℝ) :
    HasDerivAt (fun s ↦ backwardHeatConv f ((T : ℝ) - s) x)
      (∫ y : ℝ, -(1 / 2 : ℝ) *
        iteratedDeriv 2 (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x * f y)
      t := by
  let ε : ℝ := min (t / 2) (((T : ℝ) - t) / 2)
  have hε : 0 < ε := lt_min (half_pos ht₀) (half_pos (sub_pos.mpr htT))
  let t₁ : ℝ := t - ε
  let t₂ : ℝ := t + ε
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith [min_le_left (t / 2) (((T : ℝ) - t) / 2)]
  have ht₁₂ : t₁ ≤ t₂ := by dsimp [t₁, t₂]; linarith
  have ht₂_lt : t₂ < (T : ℝ) := by dsimp [t₂]; linarith [min_le_right (t / 2) (((T : ℝ) - t) / 2)]
  obtain ⟨C₂, _, hC₂⟩ := abs_iteratedDeriv_gaussianPDFReal_mean_le ht₁_pos ht₁₂ ht₂_lt |x| 2
  have hmem_Icc : ∀ s ∈ Metric.ball t ε, s ∈ Icc t₁ t₂ := fun s hs ↦ by
    obtain ⟨hl, hu⟩ := abs_lt.mp (Metric.mem_ball.mp hs)
    exact ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith⟩
  have hr_t : 0 < (T : ℝ) - t := sub_pos.mpr htT
  let F' : ℝ → ℝ → ℝ := fun s y ↦ -(1 / 2 : ℝ) *
    iteratedDeriv 2 (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - s)) y) x * f y
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (((measurable_iteratedDeriv_gaussianPDFReal_mean hr_t 2 x).const_mul
      (-(1 / 2 : ℝ))).mul hf).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s y ↦
      gaussianPDFReal x (Real.toNNReal ((T : ℝ) - s)) y * f y)
    (s := Metric.ball t ε) (Metric.ball_mem_nhds t hε)
    (Eventually.of_forall fun s ↦ ((measurable_gaussianPDFReal _ _).mul hf).aestronglyMeasurable)
    (integrable_gaussianPDFReal_mul_of_integrable_gaussianReal hT hf hInt ht₀ htT x)
    (F' := F') hF'_meas
    (Eventually.of_forall fun y s hs ↦ by
      rw [Real.norm_eq_abs]; dsimp [F']
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC₂ (hmem_Icc s hs) le_rfl y) (by positivity))
        (abs_nonneg _)).trans_eq (by ring))
    ((integrable_gaussianPDFReal_zero_mul hT hInt.norm).const_mul ((1 / 2 : ℝ) * C₂))
    (Eventually.of_forall fun y s hs ↦ by
      have hrs : 0 < (T : ℝ) - s :=
        (sub_pos.mpr ht₂_lt).trans_le (sub_le_sub_left (hmem_Icc s hs).2 _)
      have hsub : HasDerivAt (fun u : ℝ ↦ (T : ℝ) - u) (-1) s :=
        ((hasDerivAt_id' s).const_sub (T : ℝ)).congr_deriv (by ring)
      have hcomp := ((hasDerivAt_gaussianPDFReal_var_pos hrs x y).comp s hsub).mul_const (f y)
      exact hcomp.congr_deriv (by dsimp [F']; ring))).2

/-- Temporal differentiability of `s ↦ backwardHeatConv f (T - s) x` at every `t ∈ (0, T)` whenever
`f` is Borel measurable and integrable with respect to `gaussianReal 0 T`. -/
theorem differentiableAt_backwardHeatConv_time {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hInt : Integrable f (gaussianReal 0 T))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ backwardHeatConv f ((T : ℝ) - s) x) t :=
  (hasDerivAt_backwardHeatConv_time_aux hT hf hInt ht₀ htT x).differentiableAt

/-- Backward heat equation $\partial_t u + \frac{1}{2}\partial_{xx} u = 0$ on $(0, T) \times
\mathbb{R}$ for $u(t, x) = \mathrm{backwardHeatConv}\,f\,(T - t)\,x$ whenever $f$ is Borel
measurable and integrable against `gaussianReal 0 T`. -/
theorem backwardHeatConv_heat_eq {T : ℝ≥0} (hT : 0 < T) {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 T)) {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ))
    (x : ℝ) :
    deriv (fun s ↦ backwardHeatConv f ((T : ℝ) - s) x) t +
      (1 / 2 : ℝ) * deriv (deriv (fun y ↦ backwardHeatConv f ((T : ℝ) - t) y)) x = 0 := by
  have ht_deriv := (hasDerivAt_backwardHeatConv_time_aux hT hf hInt ht₀ htT x).deriv
  have hx_deriv := iteratedDeriv_backwardHeatConv_space hT hf hInt ht₀ htT 2 x
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hx_deriv; rw [ht_deriv, hx_deriv]
  have hpull : (∫ y : ℝ, -(1 / 2 : ℝ) *
      iteratedDeriv 2 (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x * f y) =
      -(1 / 2 : ℝ) * ∫ y : ℝ,
        iteratedDeriv 2 (fun z ↦ gaussianPDFReal z (Real.toNNReal ((T : ℝ) - t)) y) x * f y := by
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  rw [hpull]; ring

/-- Spatial $C^\infty$ smoothness of the volatility-scaled convolution
`y ↦ backwardHeatConv f (σ ^ 2 * (T - t)) y` for `σ ≠ 0` and `0 < t < T`. -/
theorem contDiff_backwardHeatConv_mul_space {T : ℝ≥0} (hT : 0 < T) {σ : ℝ} (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - t)) y) := by
  let Tσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) * T
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hTσ : 0 < Tσ := mul_pos (NNReal.coe_pos.mp hσ2) hT
  have heq : σ ^ 2 * ((T : ℝ) - t) = (Tσ : ℝ) - σ ^ 2 * t := by
    change σ ^ 2 * ((T : ℝ) - t) = σ ^ 2 * (T : ℝ) - σ ^ 2 * t; ring
  rw [heq]; exact contDiff_backwardHeatConv_space hTσ hf hInt (mul_pos hσ2 ht₀)
    (by change σ ^ 2 * t < σ ^ 2 * (T : ℝ); exact mul_lt_mul_of_pos_left htT hσ2)

/-- Temporal differentiability of the volatility-scaled convolution
`s ↦ backwardHeatConv f (σ ^ 2 * (T - s)) x` at every `t ∈ (0, T)` for `σ ≠ 0`. -/
theorem differentiableAt_backwardHeatConv_mul_time {T : ℝ≥0} (hT : 0 < T) {σ : ℝ} (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - s)) x) t := by
  let Tσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) * T
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hTσ : 0 < Tσ := mul_pos (NNReal.coe_pos.mp hσ2) hT
  rw [show (fun s ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - s)) x) =
      (fun u ↦ backwardHeatConv f ((Tσ : ℝ) - u) x) ∘ (fun s ↦ σ ^ 2 * s) by
    ext s; simp only [Function.comp_apply, Tσ, NNReal.coe_mul, NNReal.coe_mk]; congr 1; ring]
  exact (differentiableAt_backwardHeatConv_time hTσ hf hInt (mul_pos hσ2 ht₀)
    (by change σ ^ 2 * t < σ ^ 2 * (T : ℝ); exact mul_lt_mul_of_pos_left htT hσ2) x).comp t
    (differentiableAt_id.const_mul (σ ^ 2))

/-- Volatility-scaled backward heat equation
$\partial_t u + \frac{\sigma^2}{2}\partial_{xx} u = 0$ on $(0, T) \times \mathbb{R}$ for
$u(t, x) = \mathrm{backwardHeatConv}\,f\,(\sigma^2 (T - t))\,x$ (`\sigma \neq 0`). -/
theorem backwardHeatConv_mul_heat_eq {T : ℝ≥0} (hT : 0 < T) {σ : ℝ} (hσ : σ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hInt : Integrable f (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)))
    {t : ℝ} (ht₀ : 0 < t) (htT : t < (T : ℝ)) (x : ℝ) :
    deriv (fun s ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - s)) x) t +
      (σ ^ 2 / 2 : ℝ) *
        deriv (deriv (fun y ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - t)) y)) x = 0 := by
  let Tσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) * T
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hTσ : 0 < Tσ := mul_pos (NNReal.coe_pos.mp hσ2) hT
  have htσ_pos : 0 < σ ^ 2 * t := mul_pos hσ2 ht₀
  have htσ_lt : σ ^ 2 * t < (Tσ : ℝ) := by
    change σ ^ 2 * t < σ ^ 2 * (T : ℝ); exact mul_lt_mul_of_pos_left htT hσ2
  have hchain : HasDerivAt (fun s ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - s)) x)
      (deriv (fun u ↦ backwardHeatConv f ((Tσ : ℝ) - u) x) (σ ^ 2 * t) * σ ^ 2) t := by
    rw [show (fun s ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - s)) x) =
        (fun u ↦ backwardHeatConv f ((Tσ : ℝ) - u) x) ∘ (fun s ↦ σ ^ 2 * s) by
      ext s; simp only [Function.comp_apply, Tσ, NNReal.coe_mul, NNReal.coe_mk]; congr 1; ring]
    exact (differentiableAt_backwardHeatConv_time hTσ hf hInt htσ_pos htσ_lt x).hasDerivAt.comp t
      (((hasDerivAt_id' t).const_mul (σ ^ 2)).congr_deriv (by ring))
  have harg : σ ^ 2 * ((T : ℝ) - t) = (Tσ : ℝ) - σ ^ 2 * t := by
    change σ ^ 2 * ((T : ℝ) - t) = σ ^ 2 * (T : ℝ) - σ ^ 2 * t; ring
  have hpde := backwardHeatConv_heat_eq hTσ hf hInt htσ_pos htσ_lt x; rw [hchain.deriv, harg]
  linear_combination σ ^ 2 * hpde

end BackwardHeatConv


/-! ### 2. Conditional Expectation and Volatility-Scaled Bridges -/

section PreBrownianBridges
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- If `f` is Borel measurable and `ω ↦ f (W T ω)` is `P`-integrable for a pre-Brownian motion `W`,
then `f` is integrable against `gaussianReal 0 T`. -/
theorem integrable_gaussianReal_of_integrable_comp_eval
    (hW : IsPreBrownianReal W P) {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ≥0}
    (hInt : Integrable (fun ω ↦ f (W T ω)) P) : Integrable f (gaussianReal 0 T) := by
  rw [← (hW.hasLaw_eval T).map_eq, integrable_map_measure hf.aestronglyMeasurable
    (hW.aemeasurable T)]; exact hInt

/-- If `f` is Borel measurable and `ω ↦ f (σ * W T ω)` is `P`-integrable for a pre-Brownian motion
`W`, then `f` is integrable against `gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)`. -/
theorem integrable_gaussianReal_of_integrable_comp_mul_eval
    (hW : IsPreBrownianReal W P) {σ : ℝ} {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ≥0}
    (hInt : Integrable (fun ω ↦ f (σ * W T ω)) P) :
    Integrable f (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)) := by
  have hlaw : HasLaw (fun ω ↦ σ * W T ω)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)) P := by
    simpa only [mul_zero] using gaussianReal_const_mul (hW.hasLaw_eval T) σ
  rw [← hlaw.map_eq, integrable_map_measure hf.aestronglyMeasurable hlaw.aemeasurable]; exact hInt

/-- If `f (σ * W t ·) =ᵐ[P] g (σ * W t ·)` for a pre-Brownian motion `W`, positive time `0 < t`,
nonzero scale `σ ≠ 0`, and Borel measurable `f, g : ℝ → ℝ`, then `f =ᵐ[volume] g`. -/
theorem ae_eq_volume_of_ae_eq_comp_mul_eval (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : 0 < t) {σ : ℝ} (hσ : σ ≠ 0) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hae : (fun ω ↦ f (σ * W t ω)) =ᵐ[P] (fun ω ↦ g (σ * W t ω))) :
    f =ᵐ[volume] g := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) * t
  have hv : v ≠ 0 := mul_ne_zero (NNReal.coe_ne_zero.mp (sq_pos_of_ne_zero hσ).ne') ht.ne'
  have hlaw : HasLaw (fun ω ↦ σ * W t ω) (gaussianReal 0 v) P := by
    simpa only [mul_zero] using gaussianReal_const_mul (hW.hasLaw_eval t) σ
  have hS : MeasurableSet {y : ℝ | f y ≠ g y} := (measurableSet_eq_fun hf hg).compl
  have hgauss_zero : gaussianReal 0 v {y : ℝ | f y ≠ g y} = 0 := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS]; exact ae_iff.mp hae
  exact ae_iff.mpr (gaussianReal_absolutelyContinuous' 0 hv hgauss_zero)

/-- Specialization of `ae_eq_volume_of_ae_eq_comp_mul_eval` to unit volatility `σ = 1`: if
`f (W t ·) =ᵐ[P] g (W t ·)` at `0 < t` for Borel measurable `f, g`, then `f =ᵐ[volume] g`. -/
theorem ae_eq_volume_of_ae_eq_comp_eval (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : 0 < t) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hae : (fun ω ↦ f (W t ω)) =ᵐ[P] (fun ω ↦ g (W t ω))) : f =ᵐ[volume] g :=
  ae_eq_volume_of_ae_eq_comp_mul_eval hW ht one_ne_zero hf hg (by simpa only [one_mul] using hae)

/-- If continuous functions `f, g : ℝ → ℝ` satisfy `f (σ * W t ·) =ᵐ[P] g (σ * W t ·)` for a
pre-Brownian motion `W`, `0 < t`, and `σ ≠ 0`, then `f x = g x` for every `x : ℝ`. -/
theorem eq_of_ae_eq_comp_mul_eval_of_continuous (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : 0 < t) {σ : ℝ} (hσ : σ ≠ 0) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hae : (fun ω ↦ f (σ * W t ω)) =ᵐ[P] (fun ω ↦ g (σ * W t ω))) (x : ℝ) :
    f x = g x :=
  congrFun (Measure.eq_of_ae_eq
    (ae_eq_volume_of_ae_eq_comp_mul_eval hW ht hσ hf.measurable hg.measurable hae) hf hg) x

/-- If continuous functions `f, g : ℝ → ℝ` satisfy `f (W t ·) =ᵐ[P] g (W t ·)` for a pre-Brownian
motion `W` and `0 < t`, then `f x = g x` for every `x : ℝ`. -/
theorem eq_of_ae_eq_comp_eval_of_continuous (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : 0 < t) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : (fun ω ↦ f (W t ω)) =ᵐ[P] (fun ω ↦ g (W t ω))) (x : ℝ) : f x = g x :=
  eq_of_ae_eq_comp_mul_eval_of_continuous hW ht one_ne_zero hf hg
    (by simpa only [one_mul] using hae) x

/-- Conversely, if `f =ᵐ[volume] g` on `ℝ`, then for every positive time `0 < t`,
`f (W t ·) =ᵐ[P] g (W t ·)` under any pre-Brownian motion `W`. -/
theorem ae_eq_comp_eval_of_ae_eq_volume (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : 0 < t) {f g : ℝ → ℝ} (hae : f =ᵐ[volume] g) :
    (fun ω ↦ f (W t ω)) =ᵐ[P] (fun ω ↦ g (W t ω)) := by
  obtain ⟨N, hsub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  have hP_pre : P (W t ⁻¹' N) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable (hW.aemeasurable t) hN_meas, (hW.hasLaw_eval t).map_eq]
    exact gaussianReal_absolutelyContinuous 0 ht.ne' hN_vol
  rw [Filter.EventuallyEq, ae_iff]; exact measure_mono_null (fun ω hω ↦ hsub hω) hP_pre

end PreBrownianBridges

section FilteredBackwardHeat
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Markov conditional expectation formula for a filtered pre-Brownian motion: for `s < T`, Borel
measurable `f : ℝ → ℝ`, and `P`-integrable `f (W T ·)`,
`P[f (W T ·) | ℱ s] =ᵐ[P] backwardHeatConv f (T - s) (W s ·)`. -/
theorem condExp_comp_eval_ae_eq_backwardHeatConv (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s T : ℝ≥0} (hsT : s < T)
    (hInt : Integrable (fun ω ↦ f (W T ω)) P) :
    P[fun ω ↦ f (W T ω) | ℱ s] =ᵐ[P] fun ω ↦ backwardHeatConv f ((T : ℝ) - s) (W s ω) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let D : Ω → ℝ := W T - W s
  have hD_meas : Measurable D :=
    ((hW.adapted T).mono (ℱ.le T) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)
  have hsplit : (fun ω ↦ f (W T ω)) = fun ω ↦ f (W s ω + D ω) := by ext ω; dsimp [D]; ring_nf
  let g : ℝ × ℝ → ℝ := fun p ↦ f (p.1 + p.2)
  have hg_meas : StronglyMeasurable g := (hf.comp measurable_add).stronglyMeasurable
  have hce := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) (hW.adapted s) hD_meas
    (hW.indep_sub hsT.le) hg_meas (by simpa only [g, ← hsplit] using hInt)
  rw [hsplit]; filter_upwards [hce] with ω hω
  change P[fun ω' ↦ g (W s ω', D ω') | ℱ s] ω = ∫ y : ℝ, g (W s ω, y) ∂(P.map D) at hω
  change P[fun ω' ↦ g (W s ω', D ω') | ℱ s] ω = _
  rw [hω, (hW.hasLaw_sub_of_le hsT.le).map_eq]
  have hTs_ne : T - s ≠ 0 := (tsub_pos_of_lt hsT).ne'
  have hnn : Real.toNNReal ((T : ℝ) - s) = T - s := by
    ext; rw [Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT.le)),
      NNReal.coe_sub hsT.le]
  calc ∫ z : ℝ, f (W s ω + z) ∂(gaussianReal 0 (T - s))
      = ∫ y : ℝ, f y ∂((gaussianReal 0 (T - s)).map (W s ω + ·)) :=
        (integral_map (measurable_const_add (W s ω)).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y : ℝ, f y ∂(gaussianReal (W s ω) (T - s)) := by rw [gaussianReal_map_const_add, zero_add]
    _ = backwardHeatConv f ((T : ℝ) - s) (W s ω) := by
        rw [backwardHeatConv_apply, hnn, integral_gaussianReal_eq_integral_smul hTs_ne]; rfl

/-- Volatility-scaled Markov conditional expectation formula: for `σ ≠ 0`, `s < T`, Borel
measurable `f : ℝ → ℝ`, and `P`-integrable `f (σ * W T ·)`,
`P[f (σ * W T ·) | ℱ s] =ᵐ[P] backwardHeatConv f (σ ^ 2 * (T - s)) (σ * W s ·)`. -/
theorem condExp_comp_mul_eval_ae_eq_backwardHeatConv (hW : IsFilteredPreBrownianReal ℱ W P)
    {σ : ℝ} (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {s T : ℝ≥0} (hsT : s < T)
    (hInt : Integrable (fun ω ↦ f (σ * W T ω)) P) :
    P[fun ω ↦ f (σ * W T ω) | ℱ s] =ᵐ[P]
      fun ω ↦ backwardHeatConv f (σ ^ 2 * ((T : ℝ) - s)) (σ * W s ω) := by
  have hce := condExp_comp_eval_ae_eq_backwardHeatConv hW (f := fun z ↦ f (σ * z))
    (hf.comp (measurable_const_mul σ)) hsT hInt
  filter_upwards [hce] with ω hω; rw [hω, backwardHeatConv_comp_mul_left hf hσ]

end FilteredBackwardHeat

/-! ### 3. Reflected Brownian Bridge Symmetry -/

section ReflectedLaw
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- For `s ≤ t`, the reflected random variable `2 * W s - W t` has the same marginal Gaussian law
`gaussianReal 0 t` as `W t`. -/
theorem hasLaw_two_mul_sub_of_le (hW : IsPreBrownianReal W P) {s t : ℝ≥0}
    (hst : s ≤ t) : HasLaw (fun ω ↦ 2 * W s ω - W t ω) (gaussianReal 0 t) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hind : IndepFun (W s) (-(W t - W s)) P :=
    (hW.hasIndepIncrements.indepFun_eval_sub (zero_le : 0 ≤ s) hst hW.eval_zero_ae_eq_zero).comp
      measurable_id measurable_neg
  have hY : HasLaw (-(W t - W s)) (gaussianReal 0 (t - s)) P := by
    simpa only [neg_zero] using gaussianReal_neg (hW.hasLaw_sub_of_le hst)
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind (hW.hasLaw_eval s) hY
  rw [add_zero, add_tsub_cancel_of_le hst] at hmap
  rw [show (fun ω ↦ 2 * W s ω - W t ω) = W s + -(W t - W s) by
    ext ω; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring]
  exact ⟨(hW.aemeasurable s).add hY.aemeasurable, hmap⟩

/-- For `s ≤ t`, the negated reflected combination `W t - 2 * W s` also has marginal Gaussian law
`gaussianReal 0 t`. -/
theorem hasLaw_sub_two_mul_of_le (hW : IsPreBrownianReal W P) {s t : ℝ≥0}
    (hst : s ≤ t) : HasLaw (fun ω ↦ W t ω - 2 * W s ω) (gaussianReal 0 t) P := by
  have hneg := gaussianReal_neg (hasLaw_two_mul_sub_of_le hW hst); rw [neg_zero] at hneg
  exact hneg.congr (Eventually.of_forall fun ω ↦ by simp only [Pi.neg_apply]; ring)

private lemma integrable_comp_iff_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ} {ν : Measure ℝ} (hX : HasLaw X ν P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun ω ↦ f (X ω)) P ↔ Integrable (fun ω ↦ f (Y ω)) P := by
  have hx : Integrable (fun ω ↦ f (X ω)) P ↔ Integrable f ν := by
    rw [← hX.map_eq]; exact (integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable).symm
  have hy : Integrable (fun ω ↦ f (Y ω)) P ↔ Integrable f ν := by
    rw [← hY.map_eq]; exact (integrable_map_measure hf.aestronglyMeasurable hY.aemeasurable).symm
  exact hx.trans hy.symm

/-- For `s ≤ t` and Borel measurable `f`, `f (2 * W s - W t)` is `P`-integrable if and only if
`f (W t)` is `P`-integrable. -/
theorem integrable_comp_two_mul_sub_iff (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ f (2 * W s ω - W t ω)) P ↔ Integrable (fun ω ↦ f (W t ω)) P :=
  integrable_comp_iff_gaussianReal (hasLaw_two_mul_sub_of_le hW hst) (hW.hasLaw_eval t) hf

/-- For `s ≤ t` and Borel measurable `f`, `f (W t - 2 * W s)` is `P`-integrable if and only if
`f (W t)` is `P`-integrable. -/
theorem integrable_comp_sub_two_mul_iff (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ f (W t ω - 2 * W s ω)) P ↔ Integrable (fun ω ↦ f (W t ω)) P :=
  integrable_comp_iff_gaussianReal (hasLaw_sub_two_mul_of_le hW hst) (hW.hasLaw_eval t) hf

/-- For `s ≤ t` and Borel measurable `f : ℝ → ℝ`, `∫ ω, f (W t ω - 2 * W s ω) ∂P` equals
`∫ ω, f (2 * W s ω - W t ω) ∂P`. -/
theorem integral_comp_sub_two_mul_eq (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, f (W t ω - 2 * W s ω) ∂P = ∫ ω, f (2 * W s ω - W t ω) ∂P := by
  have h1 := hasLaw_sub_two_mul_of_le hW hst; have h2 := hasLaw_two_mul_sub_of_le hW hst
  rw [← integral_map h1.aemeasurable hf.aestronglyMeasurable, h1.map_eq,
    ← h2.map_eq, integral_map h2.aemeasurable hf.aestronglyMeasurable]

/-- For `s ≤ t` and Borel measurable `f : ℝ → ℝ`, `∫ ω, f (2 * W s ω - W t ω) ∂P` equals
`∫ ω, f (W t ω) ∂P`. -/
theorem integral_comp_two_mul_sub_eq (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, f (2 * W s ω - W t ω) ∂P = ∫ ω, f (W t ω) ∂P := by
  have h1 := hasLaw_two_mul_sub_of_le hW hst; have h2 := hW.hasLaw_eval t
  rw [← integral_map h1.aemeasurable hf.aestronglyMeasurable, h1.map_eq,
    ← h2.map_eq, integral_map h2.aemeasurable hf.aestronglyMeasurable]

/-- For `s ≤ t` and Borel measurable `f : ℝ → ℝ`, `∫ ω, f (W t ω - 2 * W s ω) ∂P` equals
`∫ ω, f (W t ω) ∂P`. -/
theorem integral_comp_sub_two_mul_eq_eval (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, f (W t ω - 2 * W s ω) ∂P = ∫ ω, f (W t ω) ∂P :=
  (integral_comp_sub_two_mul_eq hW hf hst).trans (integral_comp_two_mul_sub_eq hW hf hst)

end ReflectedLaw

section ReflectedCondExp
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Conditional symmetry of reflected Brownian increments: if `W` is a pre-Brownian motion relative
to `ℱ`, `f : ℝ → ℝ` is Borel measurable, `s ≤ t`, and both `f (W t ·)` and `f (2 * W s · - W t ·)`
are `P`-integrable, then `P[f (2 * W s - W t) | ℱ s] =ᵐ[P] P[f (W t) | ℱ s]`. -/
theorem condExp_comp_two_mul_sub_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s t : ℝ≥0} (hst : s ≤ t)
    (hInt₁ : Integrable (fun ω ↦ f (W t ω)) P)
    (hInt₂ : Integrable (fun ω ↦ f (2 * W s ω - W t ω)) P) :
    P[fun ω ↦ f (2 * W s ω - W t ω) | ℱ s] =ᵐ[P] P[fun ω ↦ f (W t ω) | ℱ s] := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let D : Ω → ℝ := W t - W s
  have hD_meas : Measurable D :=
    ((hW.adapted t).mono (ℱ.le t) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)
  have hnegD_indep : Indep (MeasurableSpace.comap (-D) inferInstance) (ℱ s) P := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    change MeasurableSpace.comap (Neg.neg ∘ D) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_neg.comap_le
  have hsplit₁ : (fun ω ↦ f (W t ω)) = fun ω ↦ f (W s ω + D ω) := by ext ω; dsimp [D]; ring_nf
  have hsplit₂ : (fun ω ↦ f (2 * W s ω - W t ω)) = fun ω ↦ f (W s ω + (-D) ω) := by
    ext ω; dsimp [D]; ring_nf
  let g : ℝ × ℝ → ℝ := fun p ↦ f (p.1 + p.2)
  have hg_meas : StronglyMeasurable g := (hf.comp measurable_add).stronglyMeasurable
  have hce₁ := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) (hW.adapted s) hD_meas
    (hW.indep_sub hst) hg_meas (by simpa only [g, ← hsplit₁] using hInt₁)
  have hce₂ := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) (hW.adapted s) hD_meas.neg
    hnegD_indep hg_meas (by simpa only [g, ← hsplit₂] using hInt₂)
  have hmap_eq : P.map (-D) = P.map D := by
    have hlawD := hW.hasLaw_sub_of_le hst
    have hlawNegD : HasLaw (-D) (gaussianReal 0 (t - s)) P := by
      simpa only [neg_zero] using gaussianReal_neg hlawD
    rw [hlawNegD.map_eq, hlawD.map_eq]
  rw [hsplit₁, hsplit₂]
  filter_upwards [hce₁, hce₂] with ω h₁ h₂
  change P[fun ω' ↦ g (W s ω', D ω') | ℱ s] ω = ∫ y : ℝ, g (W s ω, y) ∂(P.map D) at h₁
  change P[fun ω' ↦ g (W s ω', (-D) ω') | ℱ s] ω = ∫ y : ℝ, g (W s ω, y) ∂(P.map (-D)) at h₂
  change P[fun ω' ↦ g (W s ω', (-D) ω') | ℱ s] ω = P[fun ω' ↦ g (W s ω', D ω') | ℱ s] ω
  rw [h₁, h₂, hmap_eq]

/-- Expectation corollary of `condExp_comp_two_mul_sub_ae_eq`: for `s ≤ t`, Borel measurable `f`,
and `P`-integrable `f (W t ·)` and `f (2 * W s · - W t ·)`, both
`∫ ω, f (W t ω - 2 * W s ω) ∂P = ∫ ω, f (2 * W s ω - W t ω) ∂P` and
`∫ ω, f (2 * W s ω - W t ω) ∂P = ∫ ω, f (W t ω) ∂P` hold. -/
theorem integral_comp_sub_two_mul_and_two_mul_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : Measurable f) {s t : ℝ≥0} (hst : s ≤ t)
    (hInt₁ : Integrable (fun ω ↦ f (W t ω)) P)
    (hInt₂ : Integrable (fun ω ↦ f (2 * W s ω - W t ω)) P) :
    (∫ ω, f (W t ω - 2 * W s ω) ∂P = ∫ ω, f (2 * W s ω - W t ω) ∂P) ∧
      (∫ ω, f (2 * W s ω - W t ω) ∂P = ∫ ω, f (W t ω) ∂P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  refine ⟨integral_comp_sub_two_mul_eq hW.toIsPreBrownianReal hf hst, ?_⟩
  have hce := integral_congr_ae (condExp_comp_two_mul_sub_ae_eq hW hf hst hInt₁ hInt₂)
  rwa [integral_condExp (ℱ.le s), integral_condExp (ℱ.le s)] at hce

end ReflectedCondExp


/-! ### 4. Right-Continuous Brownian Sample-Path Rigidity -/

section PathRigidity
private lemma gaussianReal_map_inv_sqrt_mul {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).map (fun x : ℝ ↦ (√(v : ℝ))⁻¹ * x) = gaussianReal 0 1 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  rw [gaussianReal_map_const_mul]; congr 1; · ring
  apply Subtype.ext; change ((√(v : ℝ))⁻¹) ^ 2 * (v : ℝ) = 1
  rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']

private lemma gaussianReal_std_Iic_two_lt_one : gaussianReal 0 1 (Iic (2 : ℝ)) < 1 := by
  have h_add : gaussianReal 0 1 (Iic (2 : ℝ)) + gaussianReal 0 1 (Ioi (2 : ℝ)) = 1 := by
    rw [← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi, measure_univ]
  have h_pos : gaussianReal 0 1 (Ioi (2 : ℝ)) ≠ 0 := by
    have hp := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
      (l := (2 : ℝ)) (r := ⊤) (EReal.coe_lt_top 2)
    simpa [EReal.coe_lt_coe_iff] using hp.ne'
  by_contra hge
  have heq : gaussianReal 0 1 (Iic (2 : ℝ)) = 1 :=
    le_antisymm (measure_univ (μ := gaussianReal 0 1) ▸ measure_mono (subset_univ _))
      (not_lt.mp hge)
  rw [heq] at h_add
  exact h_pos ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (h_add.trans (add_zero 1).symm))

private lemma tendsto_gaussianReal_std_Iio_neg_nat :
    Tendsto (fun N : ℕ ↦ gaussianReal 0 1 (Iio (-(N : ℝ)))) atTop (𝓝 0) := by
  have hanti : Antitone (fun N : ℕ ↦ Iio (-(N : ℝ))) := fun a b hab x hx ↦
    lt_of_lt_of_le hx (neg_le_neg (Nat.cast_le.mpr hab))
  have hinter : (⋂ N : ℕ, Iio (-(N : ℝ))) = ∅ := by
    ext x; simp only [mem_iInter, mem_Iio, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨N, hN⟩ := exists_nat_gt (-x); exact ⟨N, by linarith⟩
  have ht := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun _ ↦ measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at ht

private lemma measure_forall_le_nat_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (M m N : ℕ) (hN : max M 1 ≤ N) :
    P {ω | ∀ t : ℝ≥0, W t ω ≤ (M : ℝ)} ≤ (gaussianReal 0 1 (Iic 2)) ^ m +
      (m : ℝ≥0∞) * gaussianReal 0 1 (Iio (-(N : ℝ))) := by
  have hN1 : 1 ≤ N := (le_max_right M 1).trans hN
  let q : ℝ≥0 := (N : ℝ≥0) ^ 2 + 1
  have hq_gt_one : (1 : ℝ≥0) < q := by
    change (1 : ℝ) < (N : ℝ) ^ 2 + 1
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; nlinarith
  let s : Fin (m + 1) → ℝ≥0 := fun k ↦ q ^ (k : ℕ)
  have hs_strict : StrictMono s := fun i j hij ↦ pow_lt_pow_right₀ hq_gt_one hij
  have hs_mono : Monotone s := hs_strict.monotone
  have hs_one_le (k : Fin (m + 1)) : (1 : ℝ) ≤ (s k : ℝ) :=
    NNReal.coe_le_coe.mpr (one_le_pow₀ hq_gt_one.le)
  let v : Fin m → ℝ≥0 := fun k ↦ s k.succ - s k.castSucc
  have hv_pos (k : Fin m) : 0 < v k := tsub_pos_of_lt (hs_strict k.castSucc_lt_succ)
  have hv_eq (k : Fin m) : (v k : ℝ) = (N : ℝ) ^ 2 * (s k.castSucc : ℝ) := by
    rw [NNReal.coe_sub (hs_mono k.castSucc_le_succ)]
    simp only [s, q, Fin.val_succ, Fin.val_castSucc]; push_cast; rw [pow_succ]; ring
  let c : Fin m → ℝ := fun k ↦ √(v k : ℝ)
  have hc_eq (k : Fin m) : c k = (N : ℝ) * √(s k.castSucc : ℝ) := by
    dsimp [c]; rw [hv_eq k, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg N)]
  have hc_ge_M (k : Fin m) : (M : ℝ) ≤ c k := by
    rw [hc_eq k]
    have h1 : (1 : ℝ) ≤ √(s k.castSucc : ℝ) := Real.one_le_sqrt.mpr (hs_one_le k.castSucc)
    have hMN : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_left M 1).trans hN)
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  let Y : Fin m → Ω → ℝ := fun k ω ↦ W (s k.succ) ω - W (s k.castSucc) ω
  let A : Fin m → Set Ω := fun k ↦ Y k ⁻¹' Iic (2 * c k)
  let E : Fin m → Set Ω := fun k ↦ W (s k.castSucc) ⁻¹' Iio (-c k)
  have hS_sub : {ω | ∀ t : ℝ≥0, W t ω ≤ (M : ℝ)} ⊆ (⋂ k : Fin m, A k) ∪ (⋃ k : Fin m, E k) := by
    intro ω hω
    by_cases hE : ∃ k : Fin m, ω ∈ E k
    · exact mem_union_right _ (mem_iUnion.mpr hE)
    · push Not at hE; refine mem_union_left _ (mem_iInter.mpr fun k ↦ ?_)
      have h_le : W (s k.succ) ω ≤ (M : ℝ) := hω (s k.succ)
      have h_ge : -c k ≤ W (s k.castSucc) ω := not_lt.mp (hE k)
      change W (s k.succ) ω - W (s k.castSucc) ω ≤ 2 * c k; linarith [hc_ge_M k]
  have hA_meas (k : Fin m) : P (A k) = gaussianReal 0 1 (Iic 2) := by
    have hlaw : HasLaw (Y k) (gaussianReal 0 (v k)) P :=
      hW.hasLaw_sub_of_le (hs_mono k.castSucc_le_succ)
    have hsqrt : 0 < √(v k : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hv_pos k))
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hlaw.map_eq,
      ← gaussianReal_map_inv_sqrt_mul (hv_pos k),
      Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
    congr 2; ext x; simp only [mem_preimage, mem_Iic]; exact ⟨fun hx ↦ by
      simpa only [show (√(v k : ℝ))⁻¹ * (2 * c k) = 2 by dsimp [c]; field_simp [hsqrt.ne']]
        using mul_le_mul_of_nonneg_left hx (inv_pos.mpr hsqrt).le,
      fun hx ↦ by
      simpa only [show √(v k : ℝ) * ((√(v k : ℝ))⁻¹ * x) = x by field_simp [hsqrt.ne'],
        show √(v k : ℝ) * 2 = 2 * c k by dsimp [c]; ring] using
        mul_le_mul_of_nonneg_left hx hsqrt.le⟩
  have hinter_eq : P (⋂ k : Fin m, A k) = (gaussianReal 0 1 (Iic 2)) ^ m := by
    have hind := hW.hasIndepIncrements m s hs_mono
    change P (⋂ k : Fin m, (fun ω ↦ W (s k.succ) ω - W (s k.castSucc) ω) ⁻¹' Iic (2 * c k)) = _
    rw [hind.meas_iInter (fun k ↦ ⟨Iic (2 * c k), measurableSet_Iic, rfl⟩)]
    calc ∏ k : Fin m, P (A k) = ∏ _k : Fin m, gaussianReal 0 1 (Iic 2) :=
          Finset.prod_congr rfl fun k _ ↦ hA_meas k
      _ = (gaussianReal 0 1 (Iic 2)) ^ m := by simp
  have hE_bound (k : Fin m) : P (E k) = gaussianReal 0 1 (Iio (-(N : ℝ))) := by
    have hs_pos : 0 < s k.castSucc :=
      NNReal.coe_pos.mp (zero_lt_one.trans_le (hs_one_le k.castSucc))
    have hsqrt : 0 < √(s k.castSucc : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hs_pos)
    have hlaw := hW.hasLaw_eval (s k.castSucc); dsimp [E]
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
      hlaw.map_eq, ← gaussianReal_map_inv_sqrt_mul hs_pos,
      Measure.map_apply (measurable_const_mul _) measurableSet_Iio]
    congr 2; ext x; simp only [mem_preimage, mem_Iio]; exact ⟨fun hx ↦ by
      simpa only [hc_eq k, show (√(s k.castSucc : ℝ))⁻¹ * -((N : ℝ) * √(s k.castSucc : ℝ)) =
        -(N : ℝ) by field_simp [hsqrt.ne']] using mul_lt_mul_of_pos_left hx (inv_pos.mpr hsqrt),
      fun hx ↦ by
      simpa only [hc_eq k, show √(s k.castSucc : ℝ) * ((√(s k.castSucc : ℝ))⁻¹ * x) = x by
        field_simp [hsqrt.ne'], show √(s k.castSucc : ℝ) * -(N : ℝ) = -((N : ℝ) *
        √(s k.castSucc : ℝ)) by ring] using mul_lt_mul_of_pos_left hx hsqrt⟩
  calc P {ω | ∀ t : ℝ≥0, W t ω ≤ (M : ℝ)}
      ≤ P ((⋂ k : Fin m, A k) ∪ (⋃ k : Fin m, E k)) := measure_mono hS_sub
    _ ≤ P (⋂ k : Fin m, A k) + P (⋃ k : Fin m, E k) := measure_union_le _ _
    _ ≤ P (⋂ k : Fin m, A k) + ∑ k : Fin m, P (E k) :=
        add_le_add le_rfl (measure_iUnion_fintype_le P E)
    _ = (gaussianReal 0 1 (Iic 2)) ^ m +
          (m : ℝ≥0∞) * gaussianReal 0 1 (Iio (-(N : ℝ))) := by rw [hinter_eq]; simp [hE_bound]

private lemma ae_forall_nat_exists_gt_and_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ M : ℕ, (∃ t : ℝ≥0, (M : ℝ) < W t ω) ∧ (∃ s : ℝ≥0, W s ω < -(M : ℝ)) := by
  have hgt : ∀ {W' : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal W' P →
      ∀ M : ℕ, ∀ᵐ ω ∂P, ∃ t : ℝ≥0, (M : ℝ) < W' t ω := fun {W'} hW' M ↦ by
    rw [ae_iff]; push Not
    let p : ℝ≥0∞ := gaussianReal 0 1 (Iic 2)
    have hbound_m (m : ℕ) : P {ω | ∀ t : ℝ≥0, W' t ω ≤ (M : ℝ)} ≤ p ^ m := by
      have hlim : Tendsto (fun N : ℕ ↦ p ^ m + (m : ℝ≥0∞) * gaussianReal 0 1 (Iio (-(N : ℝ))))
          atTop (𝓝 (p ^ m)) := by
        simpa [mul_zero, add_zero] using tendsto_const_nhds.add
          (ENNReal.Tendsto.const_mul tendsto_gaussianReal_std_Iio_neg_nat
            (Or.inr (ENNReal.natCast_ne_top m)))
      exact ge_of_tendsto hlim
        (eventually_atTop.mpr ⟨max M 1, fun N hN ↦ measure_forall_le_nat_le hW' M m N hN⟩)
    exact le_antisymm (ge_of_tendsto
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one gaussianReal_std_Iic_two_lt_one)
      (Eventually.of_forall hbound_m)) zero_le
  have hpos_all : ∀ᵐ ω ∂P, ∀ M : ℕ, ∃ t : ℝ≥0, (M : ℝ) < W t ω := ae_all_iff.mpr (hgt hW)
  have hneg_all : ∀ᵐ ω ∂P, ∀ M : ℕ, ∃ s : ℝ≥0, W s ω < -(M : ℝ) :=
    ae_all_iff.mpr fun M ↦ (hgt hW.neg M).mono fun _ ⟨s, hs⟩ ↦
      ⟨s, by simp only [Pi.neg_apply] at hs; linarith⟩
  filter_upwards [hpos_all, hneg_all] with ω h1 h2 M using ⟨h1 M, h2 M⟩

private lemma exists_gt_time_eq_of_unbounded {γ : ℝ≥0 → ℝ} (hγ : Continuous γ)
    (hunb : ∀ M : ℕ, (∃ t : ℝ≥0, (M : ℝ) < γ t) ∧ (∃ s : ℝ≥0, γ s < -(M : ℝ)))
    (T : ℝ≥0) (y : ℝ) :
    ∃ t : ℝ≥0, T < t ∧ γ t = y := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.image (continuous_abs.comp hγ) :
    IsCompact ((fun t ↦ |γ t|) '' Icc 0 T)).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt (max B |y|)
  have hMB : B < (M : ℝ) := (le_max_left B |y|).trans_lt hM
  obtain ⟨hl, hu⟩ := abs_lt.mp ((le_max_right B |y|).trans_lt hM)
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hunb M
  have ht₁_gt : T < t₁ := by
    by_contra hle
    linarith [hB ⟨t₁, ⟨bot_le, not_lt.mp hle⟩, rfl⟩, le_abs_self (γ t₁)]
  have ht₂_gt : T < t₂ := by
    by_contra hle
    linarith [hB ⟨t₂, ⟨bot_le, not_lt.mp hle⟩, rfl⟩, neg_le_abs (γ t₂)]
  have hy_mem : y ∈ Icc (γ t₂) (γ t₁) := ⟨by linarith, by linarith⟩
  rcases le_total t₂ t₁ with hle | hle
  · obtain ⟨t, ht_Icc, hγt⟩ := intermediate_value_Icc hle hγ.continuousOn hy_mem
    exact ⟨t, ht₂_gt.trans_le ht_Icc.1, hγt⟩
  · obtain ⟨t, ht_Icc, hγt⟩ := intermediate_value_Icc' hle hγ.continuousOn hy_mem
    exact ⟨t, ht₁_gt.trans_le ht_Icc.1, hγt⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Almost every sample path of a one-dimensional Brownian motion `W` has range `Set.univ : Set ℝ`.
-/
theorem ae_range_eq_univ (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Set.range (fun t : ℝ≥0 ↦ W t ω) = Set.univ := by
  filter_upwards [hW.cont, ae_forall_nat_exists_gt_and_lt hW.toIsPreBrownianReal] with ω hcont hunb
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  obtain ⟨t, _, ht⟩ := exists_gt_time_eq_of_unbounded hcont hunb 0 y
  exact ⟨t, ht⟩

private lemma measurable_of_isRightContinuous_nnreal {h : ℝ≥0 → ℝ} (hrc : IsRightContinuous h) :
    Measurable h := by
  let k : ℕ → ℝ≥0 → ℕ := fun n t ↦ ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊
  let ψ : ℕ → ℕ → ℝ := fun n m ↦ h (((m : ℝ≥0) + 1) / ((n : ℝ≥0) + 1))
  have hfn_meas : ∀ n : ℕ, Measurable (fun t : ℝ≥0 ↦ ψ n (k n t)) := fun n ↦
    (measurable_of_countable (ψ n)).comp
      (NNReal.continuous_coe.measurable.mul_const ((n : ℝ) + 1)).nat_floor
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun t ↦ ?_)
  let u : ℕ → ℝ≥0 := fun n ↦ ((k n t : ℝ≥0) + 1) / ((n : ℝ≥0) + 1)
  have hu_gt : ∀ n : ℕ, t < u n := fun n ↦ by
    rw [← NNReal.coe_lt_coe]; dsimp [u, k]; push_cast
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; exact Nat.lt_floor_add_one _
  have hu_up : Tendsto (fun n : ℕ ↦ (t : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := (t : ℝ))).add hinv
  have hu_tendsto : Tendsto u atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_up
      (fun n ↦ (NNReal.coe_lt_coe.mpr (hu_gt n)).le) fun n ↦ ?_
    dsimp [u, k]; push_cast
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn_pos]
    calc (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) + 1 ≤ (t : ℝ) * ((n : ℝ) + 1) + 1 := by
          linarith [Nat.floor_le (by positivity : 0 ≤ (t : ℝ) * ((n : ℝ) + 1))]
      _ = ((t : ℝ) + ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1) := by field_simp [hn_pos.ne']
  exact (hrc t).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Eventually.of_forall hu_gt))

/-- If `W` is a Brownian motion and `t ↦ f (W t ω)` is right-continuous on `[0, ∞)` for `P`-almost
every `ω`, then `f : ℝ → ℝ` is Borel measurable. -/
theorem measurable_of_ae_isRightContinuous_comp (hW : IsBrownianReal W P)
    {f : ℝ → ℝ} (hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω))) :
    Measurable f := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ W t ω) ∧
      Set.range (fun t : ℝ≥0 ↦ W t ω) = Set.univ ∧
      IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω)) := by
    filter_upwards [hW.cont, ae_range_eq_univ hW, hrc] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨ω, hcont, hsurj, hrc_ω⟩ := hae.exists
  let γ : ℝ≥0 → ℝ := fun t ↦ W t ω
  let τ : ℝ → ℝ≥0 := fun x ↦ sInf {t : ℝ≥0 | γ t = x}
  have hτ_mem : ∀ x : ℝ, γ (τ x) = x := fun x ↦ by
    have hclosed : IsClosed {t : ℝ≥0 | γ t = x} := isClosed_singleton.preimage hcont
    have hne : {t : ℝ≥0 | γ t = x}.Nonempty := eq_univ_iff_forall.mp hsurj x
    have hmem : τ x ∈ closure {t : ℝ≥0 | γ t = x} := csInf_mem_closure hne ⟨0, fun _ _ ↦ bot_le⟩
    rwa [hclosed.closure_eq] at hmem
  have hτ_meas : Measurable τ := by
    refine measurable_of_Iic fun T ↦ ?_
    have hset : τ ⁻¹' Iic T = γ '' Icc 0 T := by
      ext x; simp only [mem_preimage, mem_Iic, mem_image, mem_Icc, zero_le, true_and]
      exact ⟨fun hle ↦ ⟨τ x, hle, hτ_mem x⟩, fun ⟨t, htT, htx⟩ ↦
        htx ▸ (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ rfl).trans htT⟩
    rw [hset]; exact (isCompact_Icc.image hcont).isClosed.measurableSet
  rw [show f = (fun t : ℝ≥0 ↦ f (γ t)) ∘ τ from funext fun x ↦ (congrArg f (hτ_mem x)).symm]
  exact (measurable_of_isRightContinuous_nnreal hrc_ω).comp hτ_meas

/-- If `W` is a Brownian motion, `g : ℝ → ℝ` is continuous, `f =ᵐ[volume] g`, and for `P`-almost
every `ω` the path `s ↦ f (W s ω)` is right-continuous at every strictly positive time `t > 0`,
then `f x₀ = g x₀` for every `x₀ : ℝ`. -/
theorem eq_of_ae_eq_of_ae_rightContinuous_comp_pos (hW : IsBrownianReal W P)
    {f g : ℝ → ℝ} (hg : Continuous g) (hae : f =ᵐ[volume] g)
    (hrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ContinuousWithinAt (fun s : ℝ≥0 ↦ f (W s ω)) (Set.Ioi t) t)
    (x₀ : ℝ) :
    f x₀ = g x₀ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hex : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ W t ω) ∧
      (∀ M : ℕ, (∃ t : ℝ≥0, (M : ℝ) < W t ω) ∧ (∃ s : ℝ≥0, W s ω < -(M : ℝ))) ∧
      (∀ t : ℝ≥0, 0 < t → ContinuousWithinAt (fun s : ℝ≥0 ↦ f (W s ω)) (Set.Ioi t) t) := by
    filter_upwards [hW.cont, ae_forall_nat_exists_gt_and_lt hW.toIsPreBrownianReal, hrc]
      with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨ω, hcont, hunb, hrc_ω⟩ := hex.exists
  let γ : ℝ≥0 → ℝ := fun t ↦ W t ω
  obtain ⟨a, ha_gt, hγa⟩ := exists_gt_time_eq_of_unbounded hcont hunb 1 x₀
  obtain ⟨b, hb_gt, hγb⟩ := exists_gt_time_eq_of_unbounded hcont hunb a (x₀ + 1)
  let K : Set ℝ≥0 := Icc a b ∩ {t : ℝ≥0 | γ t = x₀}
  have hK_comp : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  let t₀ : ℝ≥0 := sSup K
  have ht₀_mem : t₀ ∈ K := hK_comp.sSup_mem ⟨a, ⟨le_rfl, hb_gt.le⟩, hγa⟩
  have ht₀_pos : 0 < t₀ := (zero_lt_one.trans ha_gt).trans_le ht₀_mem.1.1
  have hγt₀ : γ t₀ = x₀ := ht₀_mem.2
  have ht₀_lt_b : t₀ < b := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    have : γ b = x₀ := heq ▸ hγt₀; linarith [hγb]
  have hne_on_Ioo : ∀ s ∈ Ioo t₀ b, γ s ≠ x₀ := fun s hs heq ↦
    hs.1.not_ge (le_csSup hK_comp.bddAbove ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, heq⟩)
  have hvol_null : volume {y : ℝ | f y ≠ g y} = 0 := ae_iff.mp hae
  have hex_seq : ∀ n : ℕ, ∃ r ∈ Ioc t₀ (t₀ + ((n : ℝ≥0) + 1)⁻¹), f (γ r) = g (γ r) := fun n ↦ by
    let δ : ℝ≥0 := min (b - t₀) (((n : ℝ≥0) + 1)⁻¹)
    have hδ_pos : 0 < δ := lt_min (tsub_pos_of_lt ht₀_lt_b) (by positivity)
    let u : ℝ≥0 := t₀ + δ / 2
    have hu_gt : t₀ < u := lt_add_of_pos_right t₀ (half_pos hδ_pos)
    have hu_lt_b : u < b := by
      rw [← NNReal.coe_lt_coe]
      have h1 : ((δ / 2 : ℝ≥0) : ℝ) < ((b - t₀ : ℝ≥0) : ℝ) :=
        NNReal.coe_lt_coe.mpr ((NNReal.half_lt_self hδ_pos.ne').trans_le (min_le_left _ _))
      rw [NNReal.coe_sub ht₀_lt_b.le] at h1
      change (t₀ : ℝ) + (δ / 2 : ℝ≥0) < (b : ℝ); linarith
    have hu_le_inv : u ≤ t₀ + ((n : ℝ≥0) + 1)⁻¹ :=
      add_le_add_right ((NNReal.half_lt_self hδ_pos.ne').le.trans (min_le_right _ _)) t₀
    have hne_u : γ u ≠ x₀ := hne_on_Ioo u ⟨hu_gt, hu_lt_b⟩
    have hJ_pos : volume (uIoo x₀ (γ u)) ≠ 0 := by
      rw [uIoo, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (min_lt_max.mpr hne_u.symm))).ne'
    have hnot_sub : ¬ uIoo x₀ (γ u) ⊆ {y : ℝ | f y ≠ g y} := fun hsub ↦
      hJ_pos (measure_mono_null hsub hvol_null)
    obtain ⟨y, hyJ, hy_eq⟩ := not_subset.mp hnot_sub
    rw [mem_ofPred_eq, not_ne_iff] at hy_eq
    obtain ⟨r, hr_Icc, hγr⟩ :=
      intermediate_value_uIcc hcont.continuousOn (hγt₀ ▸ uIoo_subset_uIcc_self hyJ)
    rw [uIcc_of_le hu_gt.le] at hr_Icc
    have hr_ne_t₀ : r ≠ t₀ := fun hr0 ↦ by
      have hy_eq_x₀ : y = x₀ := by rw [← hγr, hr0]; exact hγt₀
      rw [hy_eq_x₀] at hyJ
      rcases lt_or_gt_of_ne hne_u with hlt | hgt
      · rw [uIoo_of_ge hlt.le] at hyJ; exact absurd hyJ.2 (lt_irrefl x₀)
      · rw [uIoo_of_le hgt.le] at hyJ; exact absurd hyJ.1 (lt_irrefl x₀)
    refine ⟨r, ⟨lt_of_le_of_ne hr_Icc.1 hr_ne_t₀.symm, hr_Icc.2.trans hu_le_inv⟩, ?_⟩
    change f ((fun t ↦ W t ω) r) = g ((fun t ↦ W t ω) r); rw [hγr, hy_eq]
  choose r hr_mem hr_eq using hex_seq
  have hr_up : Tendsto (fun n : ℕ ↦ (t₀ : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t₀ : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := (t₀ : ℝ))).add hinv
  have hr_tendsto : Tendsto r atTop (𝓝 t₀) := by
    rw [← NNReal.tendsto_coe]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_up
      (fun n ↦ (NNReal.coe_lt_coe.mpr (hr_mem n).1).le) fun n ↦ mod_cast (hr_mem n).2
  have hlim_f : Tendsto (fun n ↦ f (γ (r n))) atTop (𝓝 (f x₀)) :=
    hγt₀ ▸ (hrc_ω t₀ ht₀_pos).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_tendsto
        (Eventually.of_forall fun n ↦ (hr_mem n).1))
  have hlim_g : Tendsto (fun n ↦ g (γ (r n))) atTop (𝓝 (g x₀)) :=
    hγt₀ ▸ ((hg.comp hcont).tendsto t₀).comp hr_tendsto
  exact tendsto_nhds_unique hlim_f (hlim_g.congr fun n ↦ (hr_eq n).symm)

end PathRigidity

/-! ### 5. Second-Order Ordinary Differential Equation Classification Helpers -/

/-- Every twice-differentiable function `f : ℝ → ℝ` satisfying `deriv (deriv f) x = 2 * a` for all
`x : ℝ` is a quadratic polynomial `a * x ^ 2 + b * x + c`. -/
theorem exists_quadratic_of_deriv_deriv_eq_const {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {a : ℝ} (h'' : ∀ x : ℝ, deriv (deriv f) x = 2 * a) :
    ∃ b c : ℝ, ∀ x : ℝ, f x = a * x ^ 2 + b * x + c := by
  let b : ℝ := deriv f 0; let c : ℝ := f 0
  let g₁ : ℝ → ℝ := fun x ↦ deriv f x - (2 * a * x + b)
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ 0 x := fun x ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ 2 * a * z + b) (2 * a) x :=
      (((hasDerivAt_id x).const_mul (2 * a)).add_const b).congr_deriv (by ring)
    exact ((hf' x).hasDerivAt.sub hlin).congr_deriv (by rw [h'' x, sub_self])
  have hf'_eq : ∀ x : ℝ, deriv f x = 2 * a * x + b := fun x ↦ by
    have hx := is_const_of_deriv_eq_zero (fun z ↦ (hg₁_deriv z).differentiableAt)
      (fun z ↦ (hg₁_deriv z).deriv) x 0
    dsimp [g₁, b] at hx; linarith
  let g₀ : ℝ → ℝ := fun x ↦ f x - (a * x ^ 2 + b * x + c)
  have hg₀_deriv : ∀ x : ℝ, HasDerivAt g₀ 0 x := fun x ↦ by
    have hq : HasDerivAt (fun z : ℝ ↦ a * z ^ 2 + b * z + c) (2 * a * x + b) x :=
      (((((hasDerivAt_id' x).pow 2).const_mul a).add
        ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv (by ring)
    exact ((hf x).hasDerivAt.sub hq).congr_deriv (by rw [hf'_eq x, sub_self])
  refine ⟨b, c, fun x ↦ ?_⟩
  have hx := is_const_of_deriv_eq_zero (fun z ↦ (hg₀_deriv z).differentiableAt)
    (fun z ↦ (hg₀_deriv z).deriv) x 0
  dsimp [g₀, c] at hx; linarith

private lemma nonneg_of_forall_exp_comb_pos {a b lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x : ℝ, 0 < a * Real.exp (lam * x) + b * Real.exp (-lam * x)) : 0 ≤ a := by
  by_contra ha_lt; rw [not_le] at ha_lt
  rcases le_or_gt b 0 with hb_le | hb_gt
  · have h0 := hpos 0; simp only [mul_zero, Real.exp_zero, mul_one] at h0; linarith
  · let x₁ : ℝ := (b / (-a) + 1) / (2 * lam)
    have h2lam : 2 * lam * x₁ = b / (-a) + 1 := by dsimp [x₁]; field_simp [hlam.ne']
    have hexp_gt : b / (-a) < Real.exp (2 * lam * x₁) := by
      linarith [Real.add_one_le_exp (2 * lam * x₁), h2lam]
    have hneg_val : a * Real.exp (2 * lam * x₁) + b < 0 := by
      have hmul := mul_lt_mul_of_pos_left hexp_gt (neg_pos.mpr ha_lt)
      rw [mul_div_cancel₀ b (neg_pos.mpr ha_lt).ne'] at hmul; linarith
    have hfx₁ : a * Real.exp (lam * x₁) + b * Real.exp (-lam * x₁) =
        Real.exp (-lam * x₁) * (a * Real.exp (2 * lam * x₁) + b) := by
      rw [mul_add, mul_comm (Real.exp (-lam * x₁)), mul_assoc, ← Real.exp_add]; ring_nf
    linarith [hpos x₁, show a * Real.exp (lam * x₁) + b * Real.exp (-lam * x₁) < 0 from
      hfx₁ ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) hneg_val]

/-- Every twice-differentiable strictly positive function `f : ℝ → ℝ` satisfying
`deriv (deriv f) x = c * f x` for all `x : ℝ` has `0 ≤ c` and admits a nonnegative exponential
decomposition `f x = a * exp (√c * x) + b * exp (-√c * x)` with `a + b = f 0`. -/
theorem exists_exp_comb_of_deriv_deriv_eq_mul_of_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hf_pos : ∀ x : ℝ, 0 < f x) {c : ℝ}
    (h'' : ∀ x : ℝ, deriv (deriv f) x = c * f x) :
    0 ≤ c ∧ ∃ a ≥ 0, ∃ b ≥ 0, a + b = f 0 ∧
      ∀ x : ℝ, f x = a * Real.exp (√c * x) + b * Real.exp (-√c * x) := by
  have hc_nonneg : 0 ≤ c := by
    by_contra hc_lt; rw [not_le] at hc_lt
    let ω : ℝ := √(-c)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hc_lt)
    let A : ℝ → ℝ := fun x ↦ f x * Real.cos (ω * x) - (deriv f x / ω) * Real.sin (ω * x)
    have hA_deriv : ∀ x : ℝ, HasDerivAt A 0 x := fun x ↦ by
      have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (ω * z)) (-Real.sin (ω * x) * ω) x :=
        (Real.hasDerivAt_cos (ω * x)).comp x
          (((hasDerivAt_id' x).const_mul ω).congr_deriv (by ring))
      have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (ω * z)) (Real.cos (ω * x) * ω) x :=
        (Real.hasDerivAt_sin (ω * x)).comp x
          (((hasDerivAt_id' x).const_mul ω).congr_deriv (by ring))
      refine (((hf x).hasDerivAt.mul hcos).sub
        (((hf' x).hasDerivAt.div_const ω).mul hsin)).congr_deriv ?_
      rw [h'' x, show c = -ω ^ 2 by linarith [Real.sq_sqrt (neg_pos.mpr hc_lt).le]]
      field_simp [hω_pos.ne']; ring
    have hA_eq : A (π / ω) = A 0 :=
      is_const_of_deriv_eq_zero (fun z ↦ (hA_deriv z).differentiableAt)
        (fun z ↦ (hA_deriv z).deriv) (π / ω) 0
    dsimp [A] at hA_eq
    simp only [mul_div_cancel₀ π hω_pos.ne', Real.cos_pi, Real.sin_pi, mul_zero, mul_neg, mul_one,
      sub_zero, Real.cos_zero, Real.sin_zero] at hA_eq
    linarith [hf_pos 0, hf_pos (π / ω)]
  refine ⟨hc_nonneg, ?_⟩
  rcases hc_nonneg.eq_or_lt with rfl | hc_pos
  · obtain ⟨m, d, hmd⟩ := exists_quadratic_of_deriv_deriv_eq_const hf hf' (a := 0) fun x ↦ by
      simpa using h'' x
    have hd : d = f 0 := by simpa using (hmd 0).symm
    have hm_zero : m = 0 := by
      by_contra hm_ne
      have hx₁ : f (-(f 0 + 1) / m) = -1 := by rw [hmd, hd]; field_simp [hm_ne]; ring
      linarith [hf_pos (-(f 0 + 1) / m)]
    refine ⟨f 0 / 2, by linarith [hf_pos 0], f 0 / 2, by linarith [hf_pos 0], by ring, fun x ↦ ?_⟩
    rw [hmd x, hm_zero, hd]; simp only [Real.sqrt_zero, zero_mul, neg_zero, Real.exp_zero]; ring
  · let lam : ℝ := √c
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hc_pos
    have hlam_sq : lam ^ 2 = c := Real.sq_sqrt hc_pos.le
    let P₁ : ℝ → ℝ := fun x ↦ (lam * f x + deriv f x) * Real.exp (-lam * x)
    let Q₁ : ℝ → ℝ := fun x ↦ (lam * f x - deriv f x) * Real.exp (lam * x)
    have hP₁_deriv : ∀ x : ℝ, HasDerivAt P₁ 0 x := fun x ↦ by
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-lam * z)) (-lam * Real.exp (-lam * x)) x :=
        ((hasDerivAt_id' x).const_mul (-lam)).exp.congr_deriv (by ring)
      have hlin : HasDerivAt (fun z : ℝ ↦ lam * f z + deriv f z)
          (lam * deriv f x + deriv (deriv f) x) x :=
        ((hf x).hasDerivAt.const_mul lam).add (hf' x).hasDerivAt
      exact (hlin.mul hexp).congr_deriv (by rw [h'' x, ← hlam_sq]; ring)
    have hQ₁_deriv : ∀ x : ℝ, HasDerivAt Q₁ 0 x := fun x ↦ by
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (lam * z)) (lam * Real.exp (lam * x)) x :=
        ((hasDerivAt_id' x).const_mul lam).exp.congr_deriv (by ring)
      have hlin : HasDerivAt (fun z : ℝ ↦ lam * f z - deriv f z)
          (lam * deriv f x - deriv (deriv f) x) x :=
        ((hf x).hasDerivAt.const_mul lam).sub (hf' x).hasDerivAt
      exact (hlin.mul hexp).congr_deriv (by rw [h'' x, ← hlam_sq]; ring)
    have hP₁_const : ∀ x : ℝ, P₁ x = P₁ 0 := fun x ↦ is_const_of_deriv_eq_zero
      (fun z ↦ (hP₁_deriv z).differentiableAt) (fun z ↦ (hP₁_deriv z).deriv) x 0
    have hQ₁_const : ∀ x : ℝ, Q₁ x = Q₁ 0 := fun x ↦ is_const_of_deriv_eq_zero
      (fun z ↦ (hQ₁_deriv z).differentiableAt) (fun z ↦ (hQ₁_deriv z).deriv) x 0
    let a : ℝ := P₁ 0 / (2 * lam); let b : ℝ := Q₁ 0 / (2 * lam)
    have hab_sum : a + b = f 0 := by
      dsimp [a, b, P₁, Q₁]; simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hlam_pos.ne']; ring
    have hfeq : ∀ x : ℝ, f x = a * Real.exp (lam * x) + b * Real.exp (-lam * x) := fun x ↦ by
      have hp' : P₁ 0 * Real.exp (lam * x) = lam * f x + deriv f x := by
        rw [← hP₁_const x]; dsimp [P₁]; rw [mul_assoc, ← Real.exp_add]; simp
      have hq' : Q₁ 0 * Real.exp (-lam * x) = lam * f x - deriv f x := by
        rw [← hQ₁_const x]; dsimp [Q₁]; rw [mul_assoc, ← Real.exp_add]; simp
      dsimp [a, b]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show P₁ 0 * Real.exp (lam * x) + Q₁ 0 * Real.exp (-lam * x) = 2 * lam * f x by linarith,
        mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hlam_pos.ne')]
    have ha_nn : 0 ≤ a := nonneg_of_forall_exp_comb_pos hlam_pos fun x ↦ hfeq x ▸ hf_pos x
    have hb_nn : 0 ≤ b := nonneg_of_forall_exp_comb_pos hlam_pos fun x ↦ by
      have hx := hfeq (-x) ▸ hf_pos (-x)
      calc (0 : ℝ) < a * Real.exp (lam * (-x)) + b * Real.exp (-lam * (-x)) := hx
        _ = b * Real.exp (lam * x) + a * Real.exp (-lam * x) := by
          rw [show lam * (-x) = -lam * x by ring, show -lam * (-x) = lam * x by ring, add_comm]
    exact ⟨a, ha_nn, b, hb_nn, hab_sum, hfeq⟩


end Papers.arxiv_2108_06694
