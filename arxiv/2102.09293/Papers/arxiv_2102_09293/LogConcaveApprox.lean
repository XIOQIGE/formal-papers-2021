module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal, "Convolution of a symmetric
   log-concave distribution and a symmetric bimodal distribution can have any number of modes",
   arXiv:2102.09293, https://arxiv.org/abs/2102.09293, DOI:
   https://doi.org/10.1016/j.spl.2021.109082. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2102_09293.DiscreteCase
public import Papers.arxiv_2102_09293.StepConv

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Super-Gaussian Log-Concave Approximations and Convolution Mode Lifting

This module formalizes the smooth symmetric log-concave super-Gaussian probability densities
`f_n^N`, their `L¹` convergence to the step extension `\Phi(p_n)`, the `L¹`-to-`L^∞` convolution
approximation estimate, and the `n`-interval continuous mode-lifting argument from Section 4
(`ContinuousCase.tex`) of Charles Arnal's paper *Convolution of a symmetric log-concave
distribution and a symmetric bimodal distribution can have any number of modes*
(`arXiv:2102.09293`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2102_09293`:

- **Scale `logConcaveScale` and step extension `\Phi(p_n)`**: `logConcaveScale`,
  `logConcaveScale_def`, `logConcaveScale_zero`, `logConcaveScale_one`,
  `logConcaveScale_of_two_le`, `logConcaveScale_pos`, `stepExtend_discreteLogConcavePMF`,
  `abs_stepExtend_discreteLogConcavePMF_le`.
- **Smooth super-Gaussian log-concave densities `f_n^N`**: `smoothLogConcaveDensity`,
  `smoothLogConcaveDensity_def`, `smoothLogConcaveDensity_one`,
  `smoothLogConcaveDensity_of_two_le`, `contDiff_smoothLogConcaveDensity`,
  `even_smoothLogConcaveDensity`, `smoothLogConcaveDensity_neg`, `smoothLogConcaveDensity_pos`,
  `smoothLogConcaveDensity_nonneg`, `integrable_smoothLogConcaveDensity`,
  `integral_smoothLogConcaveDensity`, `isProbabilityDensity_smoothLogConcaveDensity`,
  `isLogConcaveDensity_smoothLogConcaveDensity`, `strictMonoOn_smoothLogConcaveDensity_Iic`,
  `strictAntiOn_smoothLogConcaveDensity_Ici`, `isStrictlyNModal_smoothLogConcaveDensity`,
  `isContinuousNModal_smoothLogConcaveDensity`, `tendsto_l1_smoothLogConcaveDensity`.
- **`L¹`-to-`L^∞` convolution estimate and `n`-interval mode lifting**:
  `abs_convolution_sub_convolution_le`, `bddAbove_range_abs_convolution_sub_convolution`,
  `sSup_abs_convolution_sub_convolution_le`, `continuous_convolution_of_integrable_of_bdd`,
  `le_encard_continuousModes_of_strict_peaks`.

## Source correspondence

- `ContinuousCase.tex` (``,
  `arXiv:2102.09293`): super-Gaussian densities `f_n^N` and `L¹` convergence to `\Phi(p_n)`
  (`logConcaveScale`, `stepExtend_discreteLogConcavePMF`, `smoothLogConcaveDensity`,
  `contDiff_smoothLogConcaveDensity`, `even_smoothLogConcaveDensity`,
  `isLogConcaveDensity_smoothLogConcaveDensity`, `isStrictlyNModal_smoothLogConcaveDensity`,
  `tendsto_l1_smoothLogConcaveDensity`); `L¹`-to-`L^∞` convolution estimate
  (`abs_convolution_sub_convolution_le`, `sSup_abs_convolution_sub_convolution_le`,
  `continuous_convolution_of_integrable_of_bdd`); lifting `n` strict integer peaks to `≥ n` modes
  (`le_encard_continuousModes_of_strict_peaks`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2102_09293

/-! ### 1. Half-Width Scale `logConcaveScale` and Step Extension `\Phi(p_n)` -/

section LogConcaveScale

/-- Half-width scale of the step-function extension `\Phi(p_n)`: `3 / 2` for `n ≤ 1`, and
`n - 2 + 1 / 2` for `n ≥ 2`. -/
noncomputable def logConcaveScale (n : ℕ) : ℝ :=
  if n ≤ 1 then 3 / 2 else (n : ℝ) - 2 + 1 / 2

theorem logConcaveScale_def (n : ℕ) :
    logConcaveScale n = if n ≤ 1 then 3 / 2 else (n : ℝ) - 2 + 1 / 2 := (rfl)

@[simp, grind =] theorem logConcaveScale_zero : logConcaveScale 0 = 3 / 2 := by
  simp [logConcaveScale_def]

@[simp, grind =] theorem logConcaveScale_one : logConcaveScale 1 = 3 / 2 := by
  simp [logConcaveScale_def]

/-- Evaluation of `logConcaveScale n` for `2 ≤ n`. -/
theorem logConcaveScale_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    logConcaveScale n = (n : ℝ) - 2 + 1 / 2 := by
  rw [logConcaveScale_def, ite_eq_right (by omega)]

/-- For `1 ≤ n`, the scale `logConcaveScale n` is strictly positive. -/
theorem logConcaveScale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < logConcaveScale n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [logConcaveScale_one]; norm_num
  · rw [logConcaveScale_of_two_le hn2]
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith

/-- For `1 ≤ n`, the step-function extension `\Phi(p_n)` is the normalized indicator of
`(-logConcaveScale n, logConcaveScale n]`. -/
theorem stepExtend_discreteLogConcavePMF {n : ℕ} (hn : 1 ≤ n) :
    stepExtend (discreteLogConcavePMF n) =
      (Set.Ioc (-logConcaveScale n) (logConcaveScale n)).indicator
        (fun _ ↦ (2 * logConcaveScale n)⁻¹) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpmf : discreteLogConcavePMF 1 =
        fun m : ℤ ↦ if -((1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((1 : ℕ) : ℤ) then (3 : ℝ)⁻¹ else 0 := by
      ext m; simp
    rw [hpmf, stepExtend_uniform_symm, logConcaveScale_one]
    norm_num
  · let k : ℕ := n - 2
    have hpmf : discreteLogConcavePMF n =
        fun m : ℤ ↦ if -(k : ℤ) ≤ m ∧ m ≤ (k : ℤ) then (2 * (n : ℝ) - 3)⁻¹ else 0 := by
      ext m
      rw [discreteLogConcavePMF_of_two_le hn2]
      have hk : (k : ℤ) = (n : ℤ) - 2 := by omega
      rw [hk]
    rw [hpmf, stepExtend_uniform_symm, logConcaveScale_of_two_le hn2]
    have hkr : (k : ℝ) = (n : ℝ) - 2 := by
      dsimp only [k]; rw [Nat.cast_sub hn2]; norm_num
    rw [hkr, show -((n : ℝ) - 2) - 1 / 2 = -((n : ℝ) - 2 + 1 / 2) by ring,
      show 2 * ((n : ℝ) - 2 + 1 / 2) = 2 * (n : ℝ) - 3 by ring]

/-- Pointwise uniform bound `|\Phi(p_n)(x)| ≤ (2 * logConcaveScale n)⁻¹` for `1 ≤ n`. -/
theorem abs_stepExtend_discreteLogConcavePMF_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |stepExtend (discreteLogConcavePMF n) x| ≤ (2 * logConcaveScale n)⁻¹ := by
  have hc : 0 < 2 * logConcaveScale n := mul_pos two_pos (logConcaveScale_pos hn)
  rw [stepExtend_discreteLogConcavePMF hn]
  by_cases hx : x ∈ Set.Ioc (-logConcaveScale n) (logConcaveScale n)
  · rw [Set.indicator_of_mem hx, abs_of_pos (inv_pos.mpr hc)]
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact (inv_pos.mpr hc).le

end LogConcaveScale

/-! ### 2. Smooth Super-Gaussian Log-Concave Densities `f_n^N` -/

section SmoothLogConcaveDensity

private noncomputable def superGaussianKernel (c : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((x / c) ^ (2 * N)))

private noncomputable def superGaussianEnvelope (c : ℝ) (x : ℝ) : ℝ :=
  Real.exp 1 * Real.exp (-(c⁻¹ ^ 2) * x ^ 2)

private lemma contDiff_superGaussianKernel (c : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (superGaussianKernel c N) :=
  Real.contDiff_exp.comp (((contDiff_id.div_const c).pow (2 * N)).neg)

private lemma superGaussianKernel_pos (c : ℝ) (N : ℕ) (x : ℝ) :
    0 < superGaussianKernel c N x :=
  Real.exp_pos _

private lemma superGaussianKernel_le_envelope (c : ℝ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    superGaussianKernel c N x ≤ superGaussianEnvelope c x := by
  let t : ℝ := (x / c) ^ 2
  have ht_nn : 0 ≤ t := sq_nonneg _
  have hpow : (x / c) ^ (2 * N) = t ^ N := pow_mul (x / c) 2 N
  have ht_le : t - 1 ≤ t ^ N := by
    rcases le_or_gt t 1 with hle | hgt
    · linarith [pow_nonneg ht_nn N]
    · have h1 : t ≤ t ^ N := by simpa using pow_le_pow_right₀ hgt.le hN
      linarith
  have hexp : Real.exp (-(t ^ N)) ≤ Real.exp (1 - t) :=
    Real.exp_le_exp.mpr (by linarith)
  calc superGaussianKernel c N x
      = Real.exp (-(t ^ N)) := by rw [superGaussianKernel, hpow]
    _ ≤ Real.exp (1 - t) := hexp
    _ = superGaussianEnvelope c x := by
        rw [superGaussianEnvelope, sub_eq_add_neg, Real.exp_add]; congr 2; dsimp only [t]; ring

private lemma integrable_superGaussianEnvelope {c : ℝ} (hc : 0 < c) :
    Integrable (superGaussianEnvelope c) volume :=
  (integrable_exp_neg_mul_sq (sq_pos_of_pos (inv_pos.mpr hc))).const_mul (Real.exp 1)

private lemma integrable_superGaussianKernel {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (superGaussianKernel c N) volume := by
  refine (integrable_superGaussianEnvelope hc).mono'
    (contDiff_superGaussianKernel c N).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (superGaussianKernel_pos c N x).le]
  exact superGaussianKernel_le_envelope c hN x

private lemma integral_superGaussianKernel_pos {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    0 < ∫ y : ℝ, superGaussianKernel c N y :=
  MeasureTheory.integral_exp_pos (integrable_superGaussianKernel hc hN)

/-- Super-Gaussian smooth symmetric log-concave probability density `f_n^N` on `ℝ`. -/
noncomputable def smoothLogConcaveDensity (n N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((x / logConcaveScale n) ^ (2 * N))) /
    ∫ y : ℝ, Real.exp (-((y / logConcaveScale n) ^ (2 * N)))

theorem smoothLogConcaveDensity_def (n N : ℕ) (x : ℝ) :
    smoothLogConcaveDensity n N x =
      Real.exp (-((x / logConcaveScale n) ^ (2 * N))) /
        ∫ y : ℝ, Real.exp (-((y / logConcaveScale n) ^ (2 * N))) := (rfl)

/-- Explicit formula for `f_1^N`: `exp(-(2x / 3)^(2N)) / ∫ exp(-(2y / 3)^(2N)) dy`. -/
theorem smoothLogConcaveDensity_one (N : ℕ) (x : ℝ) :
    smoothLogConcaveDensity 1 N x =
      Real.exp (-((2 * x / 3) ^ (2 * N))) /
        ∫ y : ℝ, Real.exp (-((2 * y / 3) ^ (2 * N))) := by
  rw [smoothLogConcaveDensity_def, logConcaveScale_one, show x / (3 / 2 : ℝ) = 2 * x / 3 by ring]
  congr 2; ext y; rw [show y / (3 / 2 : ℝ) = 2 * y / 3 by ring]

/-- Explicit formula for `f_n^N` when `2 ≤ n`: scale `n - 2 + 1 / 2`. -/
theorem smoothLogConcaveDensity_of_two_le {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (x : ℝ) :
    smoothLogConcaveDensity n N x =
      Real.exp (-((x / ((n : ℝ) - 2 + 1 / 2)) ^ (2 * N))) /
        ∫ y : ℝ, Real.exp (-((y / ((n : ℝ) - 2 + 1 / 2)) ^ (2 * N))) := by
  rw [smoothLogConcaveDensity_def, logConcaveScale_of_two_le hn]

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_smoothLogConcaveDensity {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ContDiff ℝ ∞ (smoothLogConcaveDensity n N) :=
  (contDiff_superGaussianKernel (logConcaveScale n) N).div contDiff_const fun _ ↦
    (integral_superGaussianKernel_pos (logConcaveScale_pos hn) hN).ne'

/-- Every `smoothLogConcaveDensity n N` is symmetric about `0` (`Function.Even`). -/
theorem even_smoothLogConcaveDensity (n N : ℕ) : (smoothLogConcaveDensity n N).Even := fun x ↦ by
  rw [smoothLogConcaveDensity_def, smoothLogConcaveDensity_def, neg_div,
    Even.neg_pow ⟨N, two_mul N⟩]

@[simp, grind =]
theorem smoothLogConcaveDensity_neg (n N : ℕ) (x : ℝ) :
    smoothLogConcaveDensity n N (-x) = smoothLogConcaveDensity n N x :=
  even_smoothLogConcaveDensity n N x

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is strictly positive on `ℝ`. -/
theorem smoothLogConcaveDensity_pos {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (x : ℝ) :
    0 < smoothLogConcaveDensity n N x :=
  div_pos (Real.exp_pos _) (integral_superGaussianKernel_pos (logConcaveScale_pos hn) hN)

/-- Nonnegativity of `smoothLogConcaveDensity n N` for `1 ≤ n` and `1 ≤ N`. -/
theorem smoothLogConcaveDensity_nonneg {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (x : ℝ) :
    0 ≤ smoothLogConcaveDensity n N x :=
  (smoothLogConcaveDensity_pos hn hN x).le

/-- Lebesgue integrability of `smoothLogConcaveDensity n N` for `1 ≤ n` and `1 ≤ N`. -/
theorem integrable_smoothLogConcaveDensity {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    Integrable (smoothLogConcaveDensity n N) volume :=
  (integrable_superGaussianKernel (logConcaveScale_pos hn) hN).div_const _

@[simp, grind =]
theorem integral_smoothLogConcaveDensity {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∫ x : ℝ, smoothLogConcaveDensity n N x = 1 := by
  change ∫ x : ℝ, superGaussianKernel (logConcaveScale n) N x /
      (∫ y : ℝ, superGaussianKernel (logConcaveScale n) N y) = 1
  rw [integral_div,
    div_self (integral_superGaussianKernel_pos (logConcaveScale_pos hn) hN).ne']

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is a Lebesgue probability density. -/
theorem isProbabilityDensity_smoothLogConcaveDensity {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    InformationTheory.IsProbabilityDensity (smoothLogConcaveDensity n N) :=
  InformationTheory.isProbabilityDensity_iff.mpr
    ⟨smoothLogConcaveDensity_nonneg hn hN, integrable_smoothLogConcaveDensity hn hN,
      integral_smoothLogConcaveDensity hn hN⟩

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is a log-concave probability density on
`ℝ`. -/
theorem isLogConcaveDensity_smoothLogConcaveDensity {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    MeasureTheory.IsLogConcaveDensity (smoothLogConcaveDensity n N) := by
  rw [isLogConcaveDensity_real_iff_concaveOn_log (smoothLogConcaveDensity_pos hn hN)]
  refine ⟨isProbabilityDensity_smoothLogConcaveDensity hn hN, ?_⟩
  set c : ℝ := logConcaveScale n
  set Z : ℝ := ∫ y : ℝ, superGaussianKernel c N y
  have hZ : 0 < Z := integral_superGaussianKernel_pos (logConcaveScale_pos hn) hN
  have hlog : Real.log ∘ smoothLogConcaveDensity n N =
      fun x : ℝ ↦ -((c⁻¹ * x) ^ (2 * N)) + (-Real.log Z) := by
    ext x
    change Real.log (Real.exp (-((x / c) ^ (2 * N))) / Z) = _
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, div_eq_mul_inv, mul_comm]
    ring
  rw [hlog]
  have hconv_pow : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ (2 * N)) :=
    Even.convexOn_pow ⟨N, two_mul N⟩
  have hconv_scaled : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (c⁻¹ * x) ^ (2 * N)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hineq := hconv_pow.2 (Set.mem_univ (c⁻¹ * x)) (Set.mem_univ (c⁻¹ * y)) ha hb hab
      rwa [show a • (c⁻¹ * x) + b • (c⁻¹ * y) = c⁻¹ * (a • x + b • y) by
        simp only [smul_eq_mul]; ring] at hineq⟩
  exact hconv_scaled.neg.add_const (-Real.log Z)

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_smoothLogConcaveDensity_Ici {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    StrictAntiOn (smoothLogConcaveDensity n N) (Set.Ici 0) := by
  have hc : 0 < logConcaveScale n := logConcaveScale_pos hn
  have hZ : 0 < ∫ y : ℝ, superGaussianKernel (logConcaveScale n) N y :=
    integral_superGaussianKernel_pos hc hN
  intro x hx y hy hxy
  have hdiv : x / logConcaveScale n < y / logConcaveScale n := div_lt_div_of_pos_right hxy hc
  have hpow : (x / logConcaveScale n) ^ (2 * N) < (y / logConcaveScale n) ^ (2 * N) :=
    pow_lt_pow_left₀ hdiv (div_nonneg hx hc.le) (by omega)
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg hpow)) hZ

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_smoothLogConcaveDensity_Iic {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    StrictMonoOn (smoothLogConcaveDensity n N) (Set.Iic 0) := fun x hx y hy hxy ↦ by
  rw [← smoothLogConcaveDensity_neg n N x, ← smoothLogConcaveDensity_neg n N y]
  exact strictAntiOn_smoothLogConcaveDensity_Ici hn hN
    (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_lt_neg hxy)

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is strictly `1`-modal at `0`. -/
theorem isStrictlyNModal_smoothLogConcaveDensity {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    IsStrictlyNModal 1 (smoothLogConcaveDensity n N) :=
  isStrictlyNModal_one_of_strictMonoOn_strictAntiOn
    (strictMonoOn_smoothLogConcaveDensity_Iic hn hN)
    (strictAntiOn_smoothLogConcaveDensity_Ici hn hN)

/-- For `1 ≤ n` and `1 ≤ N`, `smoothLogConcaveDensity n N` is continuously `1`-modal. -/
theorem isContinuousNModal_smoothLogConcaveDensity {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    IsContinuousNModal 1 (smoothLogConcaveDensity n N) :=
  (isStrictlyNModal_smoothLogConcaveDensity hn hN).isContinuousNModal

private lemma tendsto_superGaussianKernel_ae {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun N : ℕ ↦ superGaussianKernel c N x) atTop
        (𝓝 ((Set.Ioc (-c) c).indicator (1 : ℝ → ℝ) x)) := by
  have hfin : ({-c, c} : Set ℝ).Finite := by simp
  have hae : ∀ᵐ x : ℝ ∂volume, x ∉ ({-c, c} : Set ℝ) :=
    compl_mem_ae_iff.mpr (by simpa using hfin.measure_zero volume)
  filter_upwards [hae] with x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  obtain ⟨hx_neg, hx_pos⟩ := hx
  have hker_eq : (fun N : ℕ ↦ superGaussianKernel c N x) =
      fun N : ℕ ↦ Real.exp (-(((x / c) ^ 2) ^ N)) := funext fun N ↦ by
    rw [superGaussianKernel, pow_mul]
  rw [hker_eq]
  rcases lt_or_ge |x| c with hlt | hge
  · obtain ⟨h1, h2⟩ := abs_lt.mp hlt
    rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2.le⟩), Pi.one_apply]
    have hdiv_lt : |x / c| < 1 := by rw [abs_div, abs_of_pos hc, div_lt_one hc]; exact hlt
    have hsq_lt : (x / c) ^ 2 < 1 := by
      rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hdiv_lt (by omega)
    have hpow0 : Tendsto (fun N : ℕ ↦ ((x / c) ^ 2) ^ N) atTop (𝓝 0) :=
      _root_.tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq_lt
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hpow0.neg
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using hexp
  · have habs_ne : |x| ≠ c := fun heq ↦ by
      rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩
      · exact hx_pos (by linarith)
      · exact hx_neg (by linarith)
    have hgt : c < |x| := lt_of_le_of_ne hge habs_ne.symm
    have hnot_mem : x ∉ Set.Ioc (-c) c := fun ⟨h1, h2⟩ ↦ by
      linarith [abs_lt.mpr ⟨h1, lt_of_le_of_ne h2 hx_pos⟩]
    rw [Set.indicator_of_notMem hnot_mem]
    have hdiv_gt : 1 < |x / c| := by rw [abs_div, abs_of_pos hc, one_lt_div hc]; exact hgt
    have hsq_gt : 1 < (x / c) ^ 2 := by rw [← sq_abs]; exact one_lt_pow₀ hdiv_gt (by omega)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hsq_gt)

private lemma tendsto_l1_superGaussianKernel_indicator {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ ∫ x : ℝ,
        |superGaussianKernel c N x - (Set.Ioc (-c) c).indicator (1 : ℝ → ℝ) x|)
      atTop (𝓝 0) := by
  let I : ℝ → ℝ := (Set.Ioc (-c) c).indicator 1
  have hI_int : Integrable I volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
  have hI_meas : Measurable I := measurable_const.indicator measurableSet_Ioc
  have hbound_int : Integrable (fun x : ℝ ↦ superGaussianEnvelope c x + I x) volume :=
    (integrable_superGaussianEnvelope hc).add hI_int
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [h0]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ superGaussianEnvelope c x + I x) ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun N ↦
      (continuous_abs.measurable.comp
        ((contDiff_superGaussianKernel c N).continuous.measurable.sub hI_meas)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with N hN
    refine ae_of_all _ fun x ↦ ?_
    have hI_nn : 0 ≤ I x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hker_nn : 0 ≤ superGaussianKernel c N x := (superGaussianKernel_pos c N x).le
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |superGaussianKernel c N x - I x|
        ≤ |superGaussianKernel c N x| + |I x| := abs_sub _ _
      _ = superGaussianKernel c N x + I x := by rw [abs_of_nonneg hker_nn, abs_of_nonneg hI_nn]
      _ ≤ superGaussianEnvelope c x + I x :=
          add_le_add_left (superGaussianKernel_le_envelope c hN x) _
  · filter_upwards [tendsto_superGaussianKernel_ae hc] with x hx
    have hlim := (hx.sub_const ((Set.Ioc (-c) c).indicator (1 : ℝ → ℝ) x)).abs
    rwa [sub_self, abs_zero] at hlim

/-- As `N → ∞`, the smooth log-concave densities `smoothLogConcaveDensity n N` (`f_n^N`) converge
in `L¹(ℝ)` to `\Phi(p_n)` (`stepExtend (discreteLogConcavePMF n)`). -/
theorem tendsto_l1_smoothLogConcaveDensity {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ ↦
        ∫ x : ℝ, |smoothLogConcaveDensity n N x - stepExtend (discreteLogConcavePMF n) x|)
      atTop (𝓝 0) := by
  have hstep_init := stepExtend_discreteLogConcavePMF hn
  set c : ℝ := logConcaveScale n
  have hc : 0 < c := logConcaveScale_pos hn
  have h2c : (2 * c) ≠ 0 := (mul_pos two_pos hc).ne'
  let I : ℝ → ℝ := (Set.Ioc (-c) c).indicator 1
  have hI_int : Integrable I volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
  have hI_eval : ∫ x : ℝ, I x = 2 * c := by
    rw [integral_indicator_one measurableSet_Ioc, Measure.real_def, Real.volume_Ioc,
      show c - -c = 2 * c by ring, ENNReal.toReal_ofReal (mul_pos two_pos hc).le]
  have hstep_eq : ∀ x : ℝ, stepExtend (discreteLogConcavePMF n) x = (2 * c)⁻¹ * I x := fun x ↦ by
    rw [hstep_init]; by_cases hx : x ∈ Set.Ioc (-c) c <;> simp [I, hx]
  have hl1_ker : Tendsto (fun N : ℕ ↦ ∫ x : ℝ, |superGaussianKernel c N x - I x|) atTop (𝓝 0) :=
    tendsto_l1_superGaussianKernel_indicator hc
  let Z : ℕ → ℝ := fun N ↦ ∫ y : ℝ, superGaussianKernel c N y
  have hZ_tendsto : Tendsto Z atTop (𝓝 (2 * c)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.mp hl1_ker) ε hε] with N hN hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
    rw [Real.dist_eq, ← hI_eval, ← integral_sub (integrable_superGaussianKernel hc hN) hI_int]
    exact abs_integral_le_integral_abs.trans_lt hdist
  have hZ_inv : Tendsto (fun N : ℕ ↦ (Z N)⁻¹) atTop (𝓝 (2 * c)⁻¹) := hZ_tendsto.inv₀ h2c
  let U : ℕ → ℝ := fun N ↦
    |(Z N)⁻¹| * (∫ x : ℝ, |superGaussianKernel c N x - I x|) + |(Z N)⁻¹ - (2 * c)⁻¹| * (2 * c)
  have hU_tendsto : Tendsto U atTop (𝓝 0) := by
    have h1 := hZ_inv.abs.mul hl1_ker
    have h2 := (hZ_inv.sub_const (2 * c)⁻¹).abs.mul_const (2 * c)
    simpa [U] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tendsto
    (Eventually.of_forall fun N ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hker_int := integrable_superGaussianKernel hc hN
  have hdiff_int : Integrable (fun x : ℝ ↦ |superGaussianKernel c N x - I x|) volume :=
    (hker_int.sub hI_int).abs
  have hpt : ∀ x : ℝ, |smoothLogConcaveDensity n N x - stepExtend (discreteLogConcavePMF n) x| ≤
      |(Z N)⁻¹| * |superGaussianKernel c N x - I x| + |(Z N)⁻¹ - (2 * c)⁻¹| * I x := fun x ↦ by
    have heq : smoothLogConcaveDensity n N x - stepExtend (discreteLogConcavePMF n) x =
        (Z N)⁻¹ * (superGaussianKernel c N x - I x) + ((Z N)⁻¹ - (2 * c)⁻¹) * I x := by
      rw [hstep_eq x]; change superGaussianKernel c N x / Z N - (2 * c)⁻¹ * I x = _; ring
    have hI_nn : 0 ≤ I x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    rw [heq]
    calc |(Z N)⁻¹ * (superGaussianKernel c N x - I x) + ((Z N)⁻¹ - (2 * c)⁻¹) * I x|
        ≤ |(Z N)⁻¹ * (superGaussianKernel c N x - I x)| +
            |((Z N)⁻¹ - (2 * c)⁻¹) * I x| := abs_add_le _ _
      _ = |(Z N)⁻¹| * |superGaussianKernel c N x - I x| + |(Z N)⁻¹ - (2 * c)⁻¹| * I x := by
          rw [abs_mul, abs_mul, abs_of_nonneg hI_nn]
  calc ∫ x : ℝ, |smoothLogConcaveDensity n N x - stepExtend (discreteLogConcavePMF n) x|
      ≤ ∫ x : ℝ, (|(Z N)⁻¹| * |superGaussianKernel c N x - I x| +
          |(Z N)⁻¹ - (2 * c)⁻¹| * I x) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((hdiff_int.const_mul _).add (hI_int.const_mul _)) (ae_of_all _ hpt)
    _ = U N := by
        rw [integral_add (hdiff_int.const_mul _) (hI_int.const_mul _),
          integral_const_mul, integral_const_mul, hI_eval]

end SmoothLogConcaveDensity

/-! ### 3. `L¹`-to-`L^∞` Convolution Estimate and `n`-Interval Mode Lifting -/

section ConvolutionAndModeLifting

private lemma abs_convolution_sub_left_le {f₁ f₂ g : ℝ → ℝ} {M : ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hg : Integrable g volume) (hM : ∀ y : ℝ, |g y| ≤ M) (x : ℝ) :
    |(f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x -
        (f₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x| ≤
      M * ∫ t : ℝ, |f₁ t - f₂ t| := by
  have hg_ae : ∀ᵐ y : ℝ ∂volume, ‖g y‖ ≤ M :=
    ae_of_all _ fun y ↦ (Real.norm_eq_abs (g y)).trans_le (hM y)
  have hconv₁ := (MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.mul ℝ ℝ) hf₁ hg.aestronglyMeasurable hg_ae x).integrable
  have hconv₂ := (MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.mul ℝ ℝ) hf₂ hg.aestronglyMeasurable hg_ae x).integrable
  rw [convolution_def, convolution_def, ← integral_sub hconv₁ hconv₂]
  have hsub : (fun t : ℝ ↦ (ContinuousLinearMap.mul ℝ ℝ) (f₁ t) (g (x - t)) -
        (ContinuousLinearMap.mul ℝ ℝ) (f₂ t) (g (x - t))) =
      fun t : ℝ ↦ (f₁ t - f₂ t) * g (x - t) :=
    funext fun _ ↦ by simp only [ContinuousLinearMap.mul_apply', sub_mul]
  rw [hsub]
  calc |∫ t : ℝ, (f₁ t - f₂ t) * g (x - t)|
      ≤ ∫ t : ℝ, |(f₁ t - f₂ t) * g (x - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, M * |f₁ t - f₂ t| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (((hf₁.sub hf₂).abs).const_mul M) (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM (x - t)) (abs_nonneg _)
    _ = M * ∫ t : ℝ, |f₁ t - f₂ t| := integral_const_mul M _

private lemma abs_convolution_sub_right_le {f g₁ g₂ : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f volume) (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hM : ∀ y : ℝ, |f y| ≤ M) (x : ℝ) :
    |(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₁) x -
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₂) x| ≤
      M * ∫ t : ℝ, |g₁ t - g₂ t| := by
  have hf_ae : ∀ᵐ y : ℝ ∂volume, ‖f y‖ ≤ M :=
    ae_of_all _ fun y ↦ (Real.norm_eq_abs (f y)).trans_le (hM y)
  have hconv₁ := (MeasureTheory.convolutionExists_of_ae_norm_le_of_integrable
    (ContinuousLinearMap.mul ℝ ℝ) hf.aestronglyMeasurable hf_ae hg₁ x).integrable
  have hconv₂ := (MeasureTheory.convolutionExists_of_ae_norm_le_of_integrable
    (ContinuousLinearMap.mul ℝ ℝ) hf.aestronglyMeasurable hf_ae hg₂ x).integrable
  rw [convolution_def, convolution_def, ← integral_sub hconv₁ hconv₂]
  have hsub : (fun t : ℝ ↦ (ContinuousLinearMap.mul ℝ ℝ) (f t) (g₁ (x - t)) -
        (ContinuousLinearMap.mul ℝ ℝ) (f t) (g₂ (x - t))) =
      fun t : ℝ ↦ f t * (g₁ (x - t) - g₂ (x - t)) :=
    funext fun _ ↦ by simp only [ContinuousLinearMap.mul_apply', mul_sub]
  rw [hsub]
  have hdiff_sub : Integrable (fun t : ℝ ↦ |g₁ (x - t) - g₂ (x - t)|) volume :=
    ((hg₁.sub hg₂).abs).comp_sub_left x
  calc |∫ t : ℝ, f t * (g₁ (x - t) - g₂ (x - t))|
      ≤ ∫ t : ℝ, |f t * (g₁ (x - t) - g₂ (x - t))| := abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, M * |g₁ (x - t) - g₂ (x - t)| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hdiff_sub.const_mul M) (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)
    _ = M * ∫ t : ℝ, |g₁ (x - t) - g₂ (x - t)| := integral_const_mul M _
    _ = M * ∫ t : ℝ, |g₁ t - g₂ t| :=
        congrArg (M * ·) (MeasureTheory.integral_sub_left_eq_self (fun u : ℝ ↦ |g₁ u - g₂ u|) _ x)

/-- Pointwise `L¹`-to-`L^∞` convolution difference estimate:
`|(f₁ ⋆ g₁)(x) - (f₂ ⋆ g₂)(x)| ≤ M₁ * ∫ |f₁ - f₂| + M₂ * ∫ |g₁ - g₂|` whenever `|g₁| ≤ M₁` and
`|f₂| ≤ M₂`. -/
theorem abs_convolution_sub_convolution_le {f₁ f₂ g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hM₁ : ∀ y : ℝ, |g₁ y| ≤ M₁) (hM₂ : ∀ y : ℝ, |f₂ y| ≤ M₂) (x : ℝ) :
    |(f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₁) x -
        (f₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₂) x| ≤
      M₁ * (∫ t : ℝ, |f₁ t - f₂ t|) + M₂ * (∫ t : ℝ, |g₁ t - g₂ t|) :=
  (abs_sub_le _ ((f₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₁) x) _).trans
    (add_le_add (abs_convolution_sub_left_le hf₁ hf₂ hg₁ hM₁ x)
      (abs_convolution_sub_right_le hf₂ hg₁ hg₂ hM₂ x))

/-- Under the hypotheses of `abs_convolution_sub_convolution_le`, the range of pointwise
differences `|(f₁ ⋆ g₁)(x) - (f₂ ⋆ g₂)(x)|` is bounded above. -/
theorem bddAbove_range_abs_convolution_sub_convolution {f₁ f₂ g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hM₁ : ∀ y : ℝ, |g₁ y| ≤ M₁) (hM₂ : ∀ y : ℝ, |f₂ y| ≤ M₂) :
    BddAbove (Set.range fun x : ℝ ↦
      |(f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₁) x -
        (f₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₂) x|) :=
  ⟨M₁ * (∫ t : ℝ, |f₁ t - f₂ t|) + M₂ * (∫ t : ℝ, |g₁ t - g₂ t|), by
    rintro _ ⟨x, rfl⟩; exact abs_convolution_sub_convolution_le hf₁ hf₂ hg₁ hg₂ hM₁ hM₂ x⟩

/-- Uniform-norm (`sSup`) `L¹`-to-`L^∞` convolution difference estimate:
`sup_x |(f₁ ⋆ g₁)(x) - (f₂ ⋆ g₂)(x)| ≤ M₁ * ∫ |f₁ - f₂| + M₂ * ∫ |g₁ - g₂|`. -/
theorem sSup_abs_convolution_sub_convolution_le {f₁ f₂ g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hM₁ : ∀ y : ℝ, |g₁ y| ≤ M₁) (hM₂ : ∀ y : ℝ, |f₂ y| ≤ M₂) :
    sSup (Set.range fun x : ℝ ↦
        |(f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₁) x -
          (f₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g₂) x|) ≤
      M₁ * (∫ t : ℝ, |f₁ t - f₂ t|) + M₂ * (∫ t : ℝ, |g₁ t - g₂ t|) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; exact abs_convolution_sub_convolution_le hf₁ hf₂ hg₁ hg₂ hM₁ hM₂ x

/-- The continuous convolution of a Lebesgue-integrable function `f` with a bounded continuous
function `g` on `ℝ` is continuous. -/
theorem continuous_convolution_of_integrable_of_bdd {f g : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f volume) (hg : Continuous g) (hM : ∀ x : ℝ, |g x| ≤ M) :
    Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) := by
  have hbg : BddAbove (Set.range fun x : ℝ ↦ ‖g x‖) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact (Real.norm_eq_abs (g x)).trans_le (hM x)⟩
  exact hbg.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- If a continuous function `h : ℝ → ℝ` strictly exceeds its endpoint values at each odd-offset
midpoint `-n + 2i + 1` of `[-n + 2i, -n + 2i + 2]` for `0 ≤ i < n`, then `h` has at least `n`
continuous modes. -/
theorem le_encard_continuousModes_of_strict_peaks {n : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (hpeaks : ∀ i : ℕ, i < n →
      h (-(n : ℝ) + 2 * (i : ℝ)) < h (-(n : ℝ) + 2 * (i : ℝ) + 1) ∧
        h (-(n : ℝ) + 2 * (i : ℝ) + 2) < h (-(n : ℝ) + 2 * (i : ℝ) + 1)) :
    (n : ℕ∞) ≤ (continuousModes h).encard := by
  classical
  have hex : ∀ i : Fin n,
      ∃ x ∈ Set.Ioo (-(n : ℝ) + 2 * (i.1 : ℝ)) (-(n : ℝ) + 2 * (i.1 : ℝ) + 2),
        x ∈ continuousModes h := fun i ↦
    exists_mem_continuousModes_Ioo_of_lt (by linarith) (by linarith) hh.continuousOn
      (hpeaks i.1 i.2).1 (hpeaks i.1 i.2).2
  let modeOf : Fin n → ℝ := fun i ↦ (hex i).choose
  have hmem : ∀ i : Fin n,
      modeOf i ∈ Set.Ioo (-(n : ℝ) + 2 * (i.1 : ℝ)) (-(n : ℝ) + 2 * (i.1 : ℝ) + 2) :=
    fun i ↦ (hex i).choose_spec.1
  have hmono : StrictMono modeOf := fun i j hij ↦ by
    have hij_real : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (hij : i.1 + 1 ≤ j.1)
    linarith [(hmem i).2, (hmem j).1]
  let S : Finset ℝ := Finset.univ.image modeOf
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective Finset.univ hmono.injective, Finset.card_fin]
  rw [← hcard]
  refine le_encard_continuousModes_of_finset fun x hx ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (hex i).choose_spec.2

end ConvolutionAndModeLifting

end Papers.arxiv_2102_09293
