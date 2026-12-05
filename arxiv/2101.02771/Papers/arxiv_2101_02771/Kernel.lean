/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02771.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Analytic Properties of the Bessel-Type Test Kernel

Analytic, Fourier, and Stirling properties of the compactly supported kernel $g_\mu$
(`farmerKernel`) and its Fourier transform $h_\mu$ (`farmerFourier`) for $\mu \ge 3$ in
Michael Farmer, *"Strong multiplicity one for the Selberg class"* (`arXiv:2101.02771`,
Sections 2 and 4):

1. **Support, nonnegativity, parity, and $C^2$ regularity** (`farmerKernel_nonneg`,
   `farmerKernel_neg`, `farmerFourier_neg`, `hasCompactSupport_farmerKernel`,
   `contDiff_farmerKernel`): $g_\mu$ is even, nonnegative, supported in $[-1, 1]$, and of
   class $C^2(\mathbb{R})$ for $\mu \ge 3$.
2. **Fourier transform, uniform bound, and tail decay** (`fourierIntegral_farmerKernel`,
   `abs_farmerFourier_le`, `abs_farmerFourier_le_const_mul_rpow`):
   $h_\mu(t) = \int_{-\infty}^\infty g_\mu(x) e^{ixt}\,dx$, $|h_\mu(t)| \le \mu^{-1/2}$, and
   $|h_\mu(t)| \le C_\mu |t|^{-\mu}$ for $\mu \in \mathbb{N}_{\ge 3}$ and $t \ne 0$.
3. **Fourier inversion and shifted mass** (`fourierInv_farmerFourier`,
   `integral_farmerFourier_comp_mul_sub`): recovery of $g_\mu$ from $h_\mu$ and evaluation of
   $\int_{-\infty}^\infty h_\mu(L(r - t))\,dr = (2\pi / L) g_\mu(0)$ (Section 2, eq. (18)).
4. **Stirling bounds, central lower bound, and tail integrals**
   (`exists_bounds_farmerKernelNorm`, `exists_bound_farmerConstC`,
   `farmerKernelNorm_mul_exp_le_farmerKernel`, `setIntegral_abs_farmerFourier_le`):
   $g_\mu(0) \asymp 1$ (eq. (6)), $C_\mu \ll (2/e)^\mu \mu^\mu$ (Section 3),
   $g_\mu(x) \ge g_\mu(0) e^{-2(\mu - 1/2)x^2}$ for $|x| < 1/2$ (Section 3), and
   $\int_{|y| \ge A} |h_\mu(y)|\,dy \le \frac{2 C_\mu}{(\mu - 1) A^{\mu - 1}}$.

## Main declarations

- `Papers.«arxiv-2101.02771».farmerKernel_nonneg`, `farmerKernel_neg`, `farmerFourier_neg`
- `Papers.«arxiv-2101.02771».hasCompactSupport_farmerKernel`, `contDiff_farmerKernel`
- `Papers.«arxiv-2101.02771».fourierIntegral_farmerKernel`, `abs_farmerFourier_le`,
  `abs_farmerFourier_le_const_mul_rpow`
- `Papers.«arxiv-2101.02771».fourierInv_farmerFourier`, `integral_farmerFourier_comp_mul_sub`
- `Papers.«arxiv-2101.02771».exists_bounds_farmerKernelNorm`, `exists_bound_farmerConstC`,
  `farmerKernelNorm_mul_exp_le_farmerKernel`, `setIntegral_abs_farmerFourier_le`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 2 (eq. (5)–(6)): `abs_farmerFourier_le_const_mul_rpow`,
    `exists_bounds_farmerKernelNorm`, `fourierInv_farmerFourier`.
  - Section 3: `farmerKernelNorm_mul_exp_le_farmerKernel`,
    `setIntegral_abs_farmerFourier_le`, `exists_bound_farmerConstC`.
  - Section 4 (eq. (18)): `integral_farmerFourier_comp_mul_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform

noncomputable section

/-! ### 1. Basic Positivity, Support, and Parity Properties -/

/-- Positivity of the normalization constant `farmerKernelNorm μ` for `0 < μ`. -/
theorem farmerKernelNorm_pos {μ : ℝ} (hμ : 0 < μ) : 0 < farmerKernelNorm μ := by
  rw [farmerKernelNorm_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hμ))
      (Real.Gamma_pos_of_pos (by linarith)))

/-- Nonnegativity of `farmerKernelNorm μ` for `0 ≤ μ`. -/
theorem farmerKernelNorm_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ farmerKernelNorm μ := by
  rcases eq_or_lt_of_le hμ with rfl | hpos
  · simp [farmerKernelNorm_def]
  · exact (farmerKernelNorm_pos hpos).le

/-- Positivity of `farmerConstC μ` for `0 < μ`. -/
theorem farmerConstC_pos {μ : ℝ} (hμ : 0 < μ) : 0 < farmerConstC μ := by
  rw [farmerConstC_def]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos two_pos μ))
    (Real.sqrt_pos.mpr hμ)

/-- Positivity of `farmerErrorE μ T` for `0 < μ` and `0 < T`. -/
theorem farmerErrorE_pos {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T) : 0 < farmerErrorE μ T := by
  rw [farmerErrorE_def]
  linarith [div_pos (farmerConstC_pos hμ) hT]

/-- Lower bound `1 ≤ farmerErrorE μ T` for `0 < μ` and `0 < T`. -/
theorem one_le_farmerErrorE {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T) : 1 ≤ farmerErrorE μ T := by
  rw [farmerErrorE_def]
  linarith [div_nonneg (farmerConstC_pos hμ).le hT.le]

/-- Nonnegativity of `farmerKernel μ x` for `3 ≤ μ`. -/
theorem farmerKernel_nonneg {μ : ℝ} (hμ : 3 ≤ μ) (x : ℝ) : 0 ≤ farmerKernel μ x := by
  rw [farmerKernel_def]
  split_ifs with hx
  · have hx' := abs_le.mp hx
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    exact mul_nonneg (farmerKernelNorm_nonneg (by linarith)) (Real.rpow_nonneg h1x _)
  · exact le_rfl

/-- Pointwise bound `farmerKernel μ x ≤ farmerKernel μ 0` for `3 ≤ μ`. -/
theorem farmerKernel_le_zero {μ : ℝ} (hμ : 3 ≤ μ) (x : ℝ) :
    farmerKernel μ x ≤ farmerKernel μ 0 := by
  rw [farmerKernel_zero, farmerKernel_def]
  split_ifs with hx
  · have hx' := abs_le.mp hx
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    have hpow : (1 - x ^ 2) ^ (μ - 1 / 2) ≤ 1 :=
      Real.rpow_le_one h1x (by nlinarith [sq_nonneg x]) (by linarith)
    exact mul_le_of_le_one_right (farmerKernelNorm_nonneg (by linarith)) hpow
  · exact farmerKernelNorm_nonneg (by linarith)

/-- Evenness of `farmerKernel μ`. -/
@[simp]
theorem farmerKernel_neg (μ x : ℝ) : farmerKernel μ (-x) = farmerKernel μ x := by
  simp [farmerKernel_def, abs_neg]

/-- Evenness of `farmerFourier μ`. -/
@[simp]
theorem farmerFourier_neg (μ t : ℝ) : farmerFourier μ (-t) = farmerFourier μ t := by
  simp [farmerFourier_def, neg_eq_zero, abs_neg]

/-- Support containment `Function.support (farmerKernel μ) ⊆ Set.Icc (-1) 1`. -/
theorem support_farmerKernel_subset (μ : ℝ) :
    Function.support (farmerKernel μ) ⊆ Set.Icc (-1) 1 := by
  intro x hx
  rw [Function.mem_support, farmerKernel_def] at hx
  by_cases h : |x| ≤ 1
  · exact abs_le.mp h
  · exact absurd (ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h) hx

/-- Compact support of `farmerKernel μ`. -/
theorem hasCompactSupport_farmerKernel (μ : ℝ) : HasCompactSupport (farmerKernel μ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_farmerKernel_subset μ)

/-! ### 2. Twice Continuous Differentiability of `farmerKernel` -/

private def bumpBase (p x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 - x ^ 2) ^ p else 0

private def bumpDeriv1 (p x : ℝ) : ℝ :=
  if |x| ≤ 1 then -2 * p * x * (1 - x ^ 2) ^ (p - 1) else 0

private def bumpDeriv2 (p x : ℝ) : ℝ :=
  if |x| ≤ 1 then
    -2 * p * (1 - x ^ 2) ^ (p - 1) + 4 * p * (p - 1) * x ^ 2 * (1 - x ^ 2) ^ (p - 2)
  else 0

private lemma one_sub_sq_le_two_mul_abs_sub_one {y : ℝ} (hy : |y| ≤ 1) :
    1 - y ^ 2 ≤ 2 * |y - 1| := by
  have hy1 : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy
  rw [abs_of_nonpos (sub_nonpos.mpr hy1.2)]
  nlinarith

private lemma one_sub_sq_le_two_mul_abs_add_one {y : ℝ} (hy : |y| ≤ 1) :
    1 - y ^ 2 ≤ 2 * |y + 1| := by
  have hy1 : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy
  rw [abs_of_nonneg (by linarith)]
  nlinarith

private lemma hasDerivAt_bumpBase {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (bumpBase p) (bumpDeriv1 p x) x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have hlt' := abs_lt.mp hlt
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hlt'.1, hlt'.2]
    have hd : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ p) (bumpDeriv1 p x) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_sub 1
      have houter := (Real.hasDerivAt_rpow_const (p := p) (Or.inl h1x.ne')).comp x hinner
      refine houter.congr_deriv ?_
      simp only [bumpDeriv1, hlt.le, ↓reduceIte]
      ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    simp [bumpBase, (abs_lt.mpr hy).le]
  · have hcases : x = 1 ∨ x = -1 := abs_eq zero_le_one |>.mp heq
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hval : bumpBase p x = 0 ∧ bumpDeriv1 p x = 0 := by
      rcases hcases with rfl | rfl <;>
        simp [bumpBase, bumpDeriv1, Real.zero_rpow (by linarith : p ≠ 0),
          Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    rw [hval.1, hval.2]
    simp only [sub_zero, smul_eq_mul]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 ^ p * |t| ^ (p - 1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hy : |x + t| ≤ 1
      · have hy' := abs_le.mp hy
        have h1y : 0 ≤ 1 - (x + t) ^ 2 := by nlinarith [hy'.1, hy'.2]
        have h1y_le : 1 - (x + t) ^ 2 ≤ 2 * |t| := by
          rcases hcases with rfl | rfl
          · simpa [add_sub_cancel_left] using one_sub_sq_le_two_mul_abs_sub_one hy
          · simpa [neg_add_cancel_left] using one_sub_sq_le_two_mul_abs_add_one hy
        simp only [bumpBase, hy, ↓reduceIte, abs_of_nonneg (Real.rpow_nonneg h1y p)]
        calc
          |t|⁻¹ * (1 - (x + t) ^ 2) ^ p ≤ |t|⁻¹ * (2 * |t|) ^ p := by gcongr
          _ = 2 ^ p * (|t| ^ (-1 : ℝ) * |t| ^ p) := by
            rw [Real.mul_rpow zero_le_two (abs_nonneg t), Real.rpow_neg_one]; ring
          _ = 2 ^ p * |t| ^ (p - 1) := by
            rw [← Real.rpow_add (abs_pos.mpr ht)]; ring_nf
      · simp only [bumpBase, hy, ↓reduceIte, abs_zero, mul_zero]
        positivity
    · have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
        have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (p - 1))) :=
          hcont.continuousAt.tendsto
        simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using h0.mono_left nhdsWithin_le_nhds
      simpa using ht0.const_mul (2 ^ p)
  · have hmem : {y : ℝ | 1 < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (bumpDeriv1 p x) x := by
      simpa [bumpDeriv1, not_le.mpr hgt] using hasDerivAt_const x (0 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    simp [bumpBase, not_le.mpr hy]

private lemma hasDerivAt_bumpDeriv1 {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (bumpDeriv1 p) (bumpDeriv2 p x) x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have hlt' := abs_lt.mp hlt
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hlt'.1, hlt'.2]
    have hd : HasDerivAt (fun y : ℝ ↦ -2 * p * y * (1 - y ^ 2) ^ (p - 1)) (bumpDeriv2 p x) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -2 * p * y) (-2 * p) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 * p)
      have hinner : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_sub 1
      have houter : HasDerivAt (fun z : ℝ ↦ z ^ (p - 1))
          ((p - 1) * (1 - x ^ 2) ^ (p - 1 - 1)) (1 - x ^ 2) :=
        Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl h1x.ne')
      have h2 : HasDerivAt ((fun z : ℝ ↦ z ^ (p - 1)) ∘ fun y : ℝ ↦ 1 - y ^ 2)
          ((p - 1) * (1 - x ^ 2) ^ (p - 1 - 1) * (-2 * x)) x :=
        houter.comp x hinner
      refine (h1.mul h2).congr_deriv ?_
      simp only [bumpDeriv2, hlt.le, ↓reduceIte]
      have hsub : p - 1 - 1 = p - 2 := by ring
      dsimp only [Function.comp_apply]
      rw [hsub]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    simp [bumpDeriv1, (abs_lt.mpr hy).le]
  · have hcases : x = 1 ∨ x = -1 := abs_eq zero_le_one |>.mp heq
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hval : bumpDeriv1 p x = 0 ∧ bumpDeriv2 p x = 0 := by
      rcases hcases with rfl | rfl <;> simp [bumpDeriv1, bumpDeriv2,
        Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    rw [hval.1, hval.2]
    simp only [sub_zero, smul_eq_mul]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * p * 2 ^ (p - 1) * |t| ^ (p - 2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hy : |x + t| ≤ 1
      · have hy' := abs_le.mp hy
        have h1y : 0 ≤ 1 - (x + t) ^ 2 := by nlinarith [hy'.1, hy'.2]
        have h1y_le : 1 - (x + t) ^ 2 ≤ 2 * |t| := by
          rcases hcases with rfl | rfl
          · simpa [add_sub_cancel_left] using one_sub_sq_le_two_mul_abs_sub_one hy
          · simpa [neg_add_cancel_left] using one_sub_sq_le_two_mul_abs_add_one hy
        simp only [bumpDeriv1, hy, ↓reduceIte, abs_mul, abs_neg,
          abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < p),
          abs_of_nonneg (Real.rpow_nonneg h1y (p - 1))]
        calc
          |t|⁻¹ * (2 * p * |x + t| * (1 - (x + t) ^ 2) ^ (p - 1))
              ≤ |t|⁻¹ * (2 * p * 1 * (2 * |t|) ^ (p - 1)) := by gcongr; linarith
          _ = 2 * p * 2 ^ (p - 1) * (|t| ^ (-1 : ℝ) * |t| ^ (p - 1)) := by
            rw [Real.mul_rpow zero_le_two (abs_nonneg t), Real.rpow_neg_one]; ring
          _ = 2 * p * 2 ^ (p - 1) * |t| ^ (p - 2) := by
            rw [← Real.rpow_add (abs_pos.mpr ht)]; ring_nf
      · simp only [bumpDeriv1, hy, ↓reduceIte, abs_zero, mul_zero]
        positivity
    · have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
        have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (p - 2))) :=
          hcont.continuousAt.tendsto
        simpa [Real.zero_rpow (by linarith : p - 2 ≠ 0)] using h0.mono_left nhdsWithin_le_nhds
      simpa using ht0.const_mul (2 * p * 2 ^ (p - 1))
  · have hmem : {y : ℝ | 1 < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (bumpDeriv2 p x) x := by
      simpa [bumpDeriv2, not_le.mpr hgt] using hasDerivAt_const x (0 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    simp [bumpDeriv1, not_le.mpr hy]

private lemma continuous_bumpDeriv2 {p : ℝ} (hp : 2 < p) : Continuous (bumpDeriv2 p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have hcont : Continuous
        (fun y : ℝ ↦ -2 * p * (1 - y ^ 2) ^ (p - 1) +
          4 * p * (p - 1) * y ^ 2 * (1 - y ^ 2) ^ (p - 2)) := by
      have hc1 : Continuous (fun y : ℝ ↦ (1 - y ^ 2) ^ (p - 1)) :=
        (by fun_prop : Continuous fun y : ℝ ↦ 1 - y ^ 2).rpow_const fun _ ↦ Or.inr (by linarith)
      have hc2 : Continuous (fun y : ℝ ↦ (1 - y ^ 2) ^ (p - 2)) :=
        (by fun_prop : Continuous fun y : ℝ ↦ 1 - y ^ 2).rpow_const fun _ ↦ Or.inr (by linarith)
      exact ((continuous_const.mul hc1).add ((continuous_const.mul (by fun_prop)).mul hc2))
    refine hcont.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    simp [bumpDeriv2, (abs_lt.mpr hy).le]
  · have hcases : x = 1 ∨ x = -1 := abs_eq zero_le_one |>.mp heq
    have hval : bumpDeriv2 p x = 0 := by
      rcases hcases with rfl | rfl <;> simp [bumpDeriv2,
        Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    rw [ContinuousAt, hval]
    refine squeeze_zero_norm'
      (a := fun y : ℝ ↦ 2 * p * (2 * |y - x|) ^ (p - 1) +
        4 * p * (p - 1) * (2 * |y - x|) ^ (p - 2)) ?_ ?_
    · filter_upwards with y
      have h2yx : 0 ≤ 2 * |y - x| := by positivity
      rw [Real.norm_eq_abs]
      by_cases hy : |y| ≤ 1
      · have hy1 := abs_le.mp hy
        have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [hy1.1, hy1.2]
        have h1y_le : 1 - y ^ 2 ≤ 2 * |y - x| := by
          rcases hcases with rfl | rfl
          · exact one_sub_sq_le_two_mul_abs_sub_one hy
          · simpa [sub_neg_eq_add] using one_sub_sq_le_two_mul_abs_add_one hy
        have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy1.1, hy1.2]
        have h4p : 0 < 4 * p * (p - 1) := by positivity
        simp only [bumpDeriv2, hy, ↓reduceIte]
        calc
          |-2 * p * (1 - y ^ 2) ^ (p - 1) + 4 * p * (p - 1) * y ^ 2 * (1 - y ^ 2) ^ (p - 2)|
              ≤ |-2 * p * (1 - y ^ 2) ^ (p - 1)| +
                  |4 * p * (p - 1) * y ^ 2 * (1 - y ^ 2) ^ (p - 2)| := abs_add_le _ _
          _ = 2 * p * (1 - y ^ 2) ^ (p - 1) +
                4 * p * (p - 1) * y ^ 2 * (1 - y ^ 2) ^ (p - 2) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hp0,
              abs_of_nonneg (Real.rpow_nonneg h1y (p - 1)), abs_mul, abs_mul,
              abs_of_pos h4p, abs_of_nonneg (sq_nonneg y),
              abs_of_nonneg (Real.rpow_nonneg h1y (p - 2))]
          _ ≤ 2 * p * (2 * |y - x|) ^ (p - 1) +
                4 * p * (p - 1) * 1 * (2 * |y - x|) ^ (p - 2) := by
            have h1 : 2 * p * (1 - y ^ 2) ^ (p - 1) ≤ 2 * p * (2 * |y - x|) ^ (p - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow h1y h1y_le (by linarith)) (by linarith)
            have h2 : 4 * p * (p - 1) * y ^ 2 * (1 - y ^ 2) ^ (p - 2) ≤
                4 * p * (p - 1) * 1 * (2 * |y - x|) ^ (p - 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hy2 h4p.le)
                (Real.rpow_le_rpow h1y h1y_le (by linarith))
                (Real.rpow_nonneg h1y _) (by positivity)
            linarith
          _ = 2 * p * (2 * |y - x|) ^ (p - 1) +
                4 * p * (p - 1) * (2 * |y - x|) ^ (p - 2) := by ring
      · simp only [bumpDeriv2, hy, ↓reduceIte, abs_zero]
        positivity
    · have hc1 : Continuous (fun y : ℝ ↦ (2 * |y - x|) ^ (p - 1)) :=
        (by fun_prop : Continuous fun y : ℝ ↦ 2 * |y - x|).rpow_const fun _ ↦ Or.inr (by linarith)
      have hc2 : Continuous (fun y : ℝ ↦ (2 * |y - x|) ^ (p - 2)) :=
        (by fun_prop : Continuous fun y : ℝ ↦ 2 * |y - x|).rpow_const fun _ ↦ Or.inr (by linarith)
      have hcont : Continuous (fun y : ℝ ↦ 2 * p * (2 * |y - x|) ^ (p - 1) +
          4 * p * (p - 1) * (2 * |y - x|) ^ (p - 2)) :=
        (continuous_const.mul hc1).add (continuous_const.mul hc2)
      have htend := hcont.continuousAt (x := x).tendsto
      simp only [sub_self, abs_zero, mul_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0),
        Real.zero_rpow (by linarith : p - 2 ≠ 0), add_zero] at htend
      exact htend
  · have hmem : {y : ℝ | 1 < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq (by
      filter_upwards [hmem] with y hy
      simp [bumpDeriv2, not_le.mpr hy])

/-- For `3 ≤ μ`, `farmerKernel μ` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_farmerKernel {μ : ℝ} (hμ : 3 ≤ μ) : ContDiff ℝ 2 (farmerKernel μ) := by
  have hp : 2 < μ - 1 / 2 := by linarith
  have hker : farmerKernel μ = fun x ↦ farmerKernelNorm μ * bumpBase (μ - 1 / 2) x := by
    ext x; simp [farmerKernel_def, bumpBase]
  rw [hker]
  refine ContDiff.const_smul (farmerKernelNorm μ) ?_
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, contDiff_one_iff_deriv]
  have hd1 : deriv (bumpBase (μ - 1 / 2)) = bumpDeriv1 (μ - 1 / 2) :=
    funext fun x ↦ (hasDerivAt_bumpBase (by linarith) x).deriv
  have hd2 : deriv (bumpDeriv1 (μ - 1 / 2)) = bumpDeriv2 (μ - 1 / 2) :=
    funext fun x ↦ (hasDerivAt_bumpDeriv1 hp x).deriv
  refine ⟨fun x ↦ (hasDerivAt_bumpBase (by linarith) x).differentiableAt,
    fun h ↦ absurd h (by decide), ?_, ?_⟩
  · rw [hd1]
    exact fun x ↦ (hasDerivAt_bumpDeriv1 hp x).differentiableAt
  · rw [hd1, hd2]
    exact continuous_bumpDeriv2 hp

/-- Continuity of `farmerKernel μ` for `3 ≤ μ`. -/
theorem continuous_farmerKernel {μ : ℝ} (hμ : 3 ≤ μ) : Continuous (farmerKernel μ) :=
  (contDiff_farmerKernel hμ).continuous

/-- Bochner integrability of `farmerKernel μ` on `ℝ` for `3 ≤ μ`. -/
theorem integrable_farmerKernel {μ : ℝ} (hμ : 3 ≤ μ) : Integrable (farmerKernel μ) :=
  (continuous_farmerKernel hμ).integrable_of_hasCompactSupport (hasCompactSupport_farmerKernel μ)

/-! ### 3. Fourier Transform, Uniform Bound, and Tail Decay -/

/-- Total integral $\int_{-\infty}^\infty g_\mu(x)\,dx = \mu^{-1/2}$ for $\mu \ge 3$. -/
theorem integral_farmerKernel {μ : ℝ} (hμ : 3 ≤ μ) :
    ∫ x : ℝ, farmerKernel μ x = 1 / Real.sqrt μ := by
  have hsupp : ∫ x : ℝ, farmerKernel μ x = ∫ x in Set.Ioo (-1 : ℝ) 1, farmerKernel μ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)]
    · exact setIntegral_congr_set Ioo_ae_eq_Icc.symm
    · intro x hx
      exact farmerKernel_eq_zero_of_one_lt_abs (not_le.mp fun h ↦ hx (abs_le.mp h))
  have hcongr :
      ∫ x in Set.Ioo (-1 : ℝ) 1, farmerKernel μ x =
        ∫ x in Set.Ioo (-1 : ℝ) 1, farmerKernelNorm μ * (1 - x ^ 2) ^ (μ - 1 / 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      simp [farmerKernel_def, (abs_lt.mpr hx).le]
  rw [hsupp, hcongr, integral_const_mul]
  have hbeta := TauCeti.integral_Ioo_one_sub_sq_rpow (by linarith : 0 < μ + 1 / 2)
  rw [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring, ProbabilityTheory.beta,
    Real.Gamma_one_half_eq, show 1 / 2 + (μ + 1 / 2) = μ + 1 by ring] at hbeta
  rw [hbeta, farmerKernelNorm_def]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmu_sq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hG1 : Real.Gamma (μ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [Real.sqrt_mul Real.pi_nonneg]
  field_simp [hpi, hmu_sq, hG1, hG2]

/-- Fourier transform representation
$h_\mu(t) = \int_{-\infty}^\infty g_\mu(x) e^{ixt}\,dx$ for $\mu \ge 3$ and $t \in \mathbb{R}$. -/
theorem fourierIntegral_farmerKernel {μ : ℝ} (hμ : 3 ≤ μ) (t : ℝ) :
    (farmerFourier μ t : ℂ) =
      ∫ x : ℝ, (farmerKernel μ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  have hsupp :
      (∫ x : ℝ, (farmerKernel μ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
        ∫ x in (-1 : ℝ)..1,
          (farmerKernel μ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_congr_set Ioc_ae_eq_Icc,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)]
    intro x hx
    have h0 : farmerKernel μ x = 0 :=
      farmerKernel_eq_zero_of_one_lt_abs (not_le.mp fun h ↦ hx (abs_le.mp h))
    simp [h0]
  rw [hsupp]
  have hexp :
      (∫ x in (-1 : ℝ)..1,
          (farmerKernel μ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
        ((∫ x in (-1 : ℝ)..1, farmerKernel μ x * Real.cos (t * x) : ℝ) : ℂ) +
          ((∫ x in (-1 : ℝ)..1, farmerKernel μ x * Real.sin (t * x) : ℝ) : ℂ) * Complex.I := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ farmerKernel μ x * Real.cos (t * x)) volume (-1) 1 :=
      ((continuous_farmerKernel hμ).mul (by fun_prop)).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable (fun x : ℝ ↦ farmerKernel μ x * Real.sin (t * x)) volume (-1) 1 :=
      ((continuous_farmerKernel hμ).mul (by fun_prop)).intervalIntegrable (-1) 1
    have h1c : IntervalIntegrable (fun x : ℝ ↦ ((farmerKernel μ x * Real.cos (t * x) : ℝ) : ℂ))
        volume (-1) 1 := ⟨h1.1.ofReal, h1.2.ofReal⟩
    have h2c : IntervalIntegrable (fun x : ℝ ↦ ((farmerKernel μ x * Real.sin (t * x) : ℝ) : ℂ))
        volume (-1) 1 := ⟨h2.1.ofReal, h2.2.ofReal⟩
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add h1c (h2c.mul_const Complex.I)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hcexp : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) =
        (Real.cos (t * x) : ℂ) + (Real.sin (t * x) : ℂ) * Complex.I := by
      rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hcexp]; push_cast; ring
  have hodd : ∫ x in (-1 : ℝ)..1, farmerKernel μ x * Real.sin (t * x) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ farmerKernel μ x * Real.sin (t * x)) (a := (-1 : ℝ)) (b := 1)
    simp only [neg_neg, farmerKernel_neg, mul_neg, Real.sin_neg] at hcomp
    rw [intervalIntegral.integral_neg] at hcomp
    linarith
  rw [hexp, hodd, Complex.ofReal_zero, zero_mul, add_zero]
  congr 1
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [farmerFourier_zero, zero_mul, Real.cos_zero, mul_one]
    rw [← integral_farmerKernel hμ, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_congr_set Ioc_ae_eq_Icc,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)]
    intro x hx
    exact farmerKernel_eq_zero_of_one_lt_abs (not_le.mp fun h ↦ hx (abs_le.mp h))
  · have hcongr :
        ∫ x in (-1 : ℝ)..1, farmerKernel μ x * Real.cos (t * x) =
          farmerKernelNorm μ *
            ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (μ - 1 / 2) * Real.cos (|t| * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hcos : Real.cos (t * x) = Real.cos (|t| * x) := by
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
        · rw [abs_of_neg ht0, neg_mul, Real.cos_neg]
      simp [farmerKernel_def, abs_le.mpr hx, hcos, mul_assoc]
    rw [hcongr, farmerFourier_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      Real.besselJ_eq_poisson_integral (by linarith) (abs_pos.mpr ht), farmerKernelNorm_def]
    set G1 := Real.Gamma (μ + 1)
    set G2 := Real.Gamma (μ + 1 / 2)
    have hG1 : G1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : G2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hmu_sq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hpow : (|t| / 2) ^ μ * (2 / |t|) ^ μ = 1 := by
      rw [← Real.mul_rpow (half_pos ht_pos).le (div_nonneg zero_le_two ht_pos.le)]
      have h1 : (|t| / 2) * (2 / |t|) = 1 := by field_simp [ht_pos.ne']
      rw [h1, Real.one_rpow]
    rw [Real.sqrt_mul Real.pi_nonneg]
    calc
      (G1 / Real.sqrt μ) *
          ((|t| / 2) ^ μ / (Real.sqrt Real.pi * G2) *
            ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (μ - 1 / 2) * Real.cos (|t| * x)) *
          (2 / |t|) ^ μ
        = (G1 / (Real.sqrt Real.pi * Real.sqrt μ * G2)) *
            ((|t| / 2) ^ μ * (2 / |t|) ^ μ) *
            ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (μ - 1 / 2) * Real.cos (|t| * x) := by ring
      _ = G1 / (Real.sqrt Real.pi * Real.sqrt μ * G2) *
            ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (μ - 1 / 2) * Real.cos (|t| * x) := by
          rw [hpow, mul_one]

/-- Continuity of `farmerFourier μ` for `3 ≤ μ`. -/
theorem continuous_farmerFourier {μ : ℝ} (hμ : 3 ≤ μ) : Continuous (farmerFourier μ) := by
  have hc : Continuous (fun t : ℝ ↦ (farmerFourier μ t : ℂ)) := by
    simp_rw [fourierIntegral_farmerKernel hμ]
    refine continuous_of_dominated
      (bound := fun x : ℝ ↦ ‖(farmerKernel μ x : ℂ)‖) ?_ ?_ ?_ ?_
    · intro t
      exact ((Complex.continuous_ofReal.comp (continuous_farmerKernel hμ)).mul
        (by fun_prop)).aestronglyMeasurable
    · intro t
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_mul,
        show Complex.I * (t : ℂ) * (x : ℂ) = Complex.I * ((t * x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    · exact (integrable_farmerKernel hμ).ofReal.norm
    · exact Filter.Eventually.of_forall fun x ↦ by fun_prop
  exact Complex.continuous_re.comp hc

/-- Uniform supremum bound $|h_\mu(t)| \le \mu^{-1/2}$ for $\mu \ge 3$ and $t \in \mathbb{R}$. -/
theorem abs_farmerFourier_le {μ : ℝ} (hμ : 3 ≤ μ) (t : ℝ) :
    |farmerFourier μ t| ≤ 1 / Real.sqrt μ := by
  rw [farmerFourier_def]
  split_ifs with ht
  · exact (abs_of_nonneg (by positivity)).le
  · have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hG1_pos : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hmu_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
    have hb := Real.abs_besselJ_le_div_Gamma (by linarith : -1 / 2 < μ) ht_pos
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hG1_pos hmu_pos),
      abs_of_pos (Real.rpow_pos_of_pos (div_pos zero_lt_two ht_pos) μ)]
    calc
      Real.Gamma (μ + 1) / Real.sqrt μ * |Real.besselJ μ (|t|)| * (2 / |t|) ^ μ
        ≤ Real.Gamma (μ + 1) / Real.sqrt μ *
            ((|t| / 2) ^ μ / Real.Gamma (μ + 1)) * (2 / |t|) ^ μ := by gcongr
      _ = (1 / Real.sqrt μ) * ((|t| / 2) ^ μ * (2 / |t|) ^ μ) := by
          field_simp [hG1_pos.ne', hmu_pos.ne']
      _ = 1 / Real.sqrt μ := by
          rw [← Real.mul_rpow (half_pos ht_pos).le (div_nonneg zero_le_two ht_pos.le)]
          have h1 : (|t| / 2) * (2 / |t|) = 1 := by field_simp [ht_pos.ne']
          rw [h1, Real.one_rpow, mul_one]

/-- Tail decay bound $|h_\mu(t)| \le C_\mu |t|^{-\mu}$ (`eq. (189)`) for integer order
$\mu \ge 3$ and $t \ne 0$. -/
theorem abs_farmerFourier_le_const_mul_rpow {μ : ℕ} (hμ : 3 ≤ μ) {t : ℝ} (ht : t ≠ 0) :
    |farmerFourier (μ : ℝ) t| ≤ farmerConstC (μ : ℝ) * |t| ^ (-(μ : ℝ)) := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hG1_pos : 0 < Real.Gamma ((μ : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hmu_pos : 0 < Real.sqrt (μ : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hb : |Real.besselJ (μ : ℝ) (|t|)| ≤ 1 := by
    simpa using Real.abs_besselJ_int_le_one (μ : ℤ) (|t|)
  rw [farmerFourier_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht, farmerConstC_def,
    abs_mul, abs_mul, abs_of_pos (div_pos hG1_pos hmu_pos),
    abs_of_pos (Real.rpow_pos_of_pos (div_pos zero_lt_two ht_pos) (μ : ℝ))]
  calc
    Real.Gamma ((μ : ℝ) + 1) / Real.sqrt (μ : ℝ) * |Real.besselJ (μ : ℝ) (|t|)| *
        (2 / |t|) ^ (μ : ℝ)
      ≤ Real.Gamma ((μ : ℝ) + 1) / Real.sqrt (μ : ℝ) * 1 * (2 / |t|) ^ (μ : ℝ) := by gcongr
    _ = Real.Gamma ((μ : ℝ) + 1) * (2 : ℝ) ^ (μ : ℝ) / Real.sqrt (μ : ℝ) *
          |t| ^ (-(μ : ℝ)) := by
        rw [mul_one, Real.div_rpow zero_le_two ht_pos.le, Real.rpow_neg ht_pos.le]; ring

/-! ### 4. Integrability of `farmerFourier` and Fourier Inversion -/

private lemma farmerFourier_eq_integral_cos {μ : ℝ} (hμ : 3 ≤ μ) (t : ℝ) :
    farmerFourier μ t = ∫ x in (-1 : ℝ)..1, farmerKernel μ x * Real.cos (t * x) := by
  have h := congrArg Complex.re (fourierIntegral_farmerKernel hμ t)
  simp only [Complex.ofReal_re] at h
  rw [h, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    setIntegral_congr_set Ioc_ae_eq_Icc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)]
  · have hint_c :
        Integrable
          (fun x : ℝ ↦ (farmerKernel μ x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) :=
      ((Complex.continuous_ofReal.comp (continuous_farmerKernel hμ)).mul
        (by fun_prop)).integrable_of_hasCompactSupport
          (((hasCompactSupport_farmerKernel μ).comp_left Complex.ofReal_zero).mul_right)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hcexp : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) =
        (Real.cos (t * x) : ℂ) + (Real.sin (t * x) : ℂ) * Complex.I := by
      rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    dsimp only
    rw [hcexp]
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
    ring
  · intro x hx
    have h0 : farmerKernel μ x = 0 :=
      farmerKernel_eq_zero_of_one_lt_abs (not_le.mp fun h ↦ hx (abs_le.mp h))
    simp [h0]

/-- Second-order decay $|h_\mu(t)| \le M |t|^{-2}$ for all real $\mu \ge 3$ and $t \ne 0$,
obtained by integrating $\int_{-1}^1 g_\mu(x) \cos(tx)\,dx$ by parts twice. -/
theorem exists_abs_farmerFourier_le_sq_inv {μ : ℝ} (hμ : 3 ≤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, t ≠ 0 → |farmerFourier μ t| ≤ M * |t| ^ (-2 : ℝ) := by
  have hp : 2 < μ - 1 / 2 := by linarith
  set p := μ - 1 / 2
  set c := farmerKernelNorm μ
  have hc : 0 ≤ c := farmerKernelNorm_nonneg (by linarith)
  set g1 : ℝ → ℝ := fun x ↦ c * bumpDeriv1 p x
  set g2 : ℝ → ℝ := fun x ↦ c * bumpDeriv2 p x
  have hg_deriv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (farmerKernel μ) (g1 x) x := by
    intro x _
    have hker : farmerKernel μ = fun y ↦ c * bumpBase p y := by
      ext y; simp [farmerKernel_def, bumpBase, c, p]
    rw [hker]
    exact (hasDerivAt_bumpBase (by linarith) x).const_mul c
  have hg1_deriv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt g1 (g2 x) x := fun x _ ↦
    (hasDerivAt_bumpDeriv1 hp x).const_mul c
  have hg1_cont : Continuous g1 :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_bumpDeriv1 hp x).differentiableAt.continuousAt).const_mul c
  have hg2_cont : Continuous g2 := (continuous_bumpDeriv2 hp).const_mul c
  refine ⟨∫ x in (-1 : ℝ)..1, |g2 x|,
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ abs_nonneg _, fun {t} ht ↦ ?_⟩
  have h1_ibp :
      ∫ x in (-1 : ℝ)..1, farmerKernel μ x * Real.cos (t * x) =
        -(1 / t) * ∫ x in (-1 : ℝ)..1, g1 x * Real.sin (t * x) := by
    have hv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Real.sin (t * x) / t) (Real.cos (t * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ t * x) t x := by
        simpa using (hasDerivAt_id x).const_mul t
      refine ((Real.hasDerivAt_sin (t * x)).comp x h1 |>.div_const t).congr_deriv ?_
      field_simp [ht]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hv
      (hg1_cont.intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (t * x)).intervalIntegrable (-1) 1)
    have h0_1 : farmerKernel μ 1 = 0 := by
      simp only [farmerKernel_def, abs_one, le_refl, ↓reduceIte, one_pow, sub_self, mul_eq_zero]
      exact Or.inr (Real.zero_rpow (by linarith))
    have h0_m1 : farmerKernel μ (-1) = 0 := by
      simp only [farmerKernel_def, abs_neg, abs_one, le_refl, ↓reduceIte, even_two.neg_pow, one_pow,
        sub_self, mul_eq_zero]
      exact Or.inr (Real.zero_rpow (by linarith))
    rw [h0_1, h0_m1] at hibp
    simp only [zero_mul, sub_zero, zero_sub] at hibp
    rw [hibp, show (fun x : ℝ ↦ g1 x * (Real.sin (t * x) / t)) =
      fun x : ℝ ↦ (1 / t) * (g1 x * Real.sin (t * x)) by ext x; ring,
      intervalIntegral.integral_const_mul]
    ring
  have h2_ibp :
      ∫ x in (-1 : ℝ)..1, g1 x * Real.sin (t * x) =
        (1 / t) * ∫ x in (-1 : ℝ)..1, g2 x * Real.cos (t * x) := by
    have hv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -Real.cos (t * x) / t) (Real.sin (t * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ t * x) t x := by
        simpa using (hasDerivAt_id x).const_mul t
      refine (((Real.hasDerivAt_cos (t * x)).comp x h1).neg.div_const t).congr_deriv ?_
      field_simp [ht]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg1_deriv hv
      (hg2_cont.intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (t * x)).intervalIntegrable (-1) 1)
    have h1_1 : g1 1 = 0 := by
      simp only [g1, bumpDeriv1, abs_one, le_refl, ↓reduceIte, mul_one, one_pow, sub_self,
        mul_eq_zero]
      exact Or.inr (Or.inr (Real.zero_rpow (by linarith : p - 1 ≠ 0)))
    have h1_m1 : g1 (-1) = 0 := by
      simp only [g1, bumpDeriv1, abs_neg, abs_one, le_refl, ↓reduceIte, even_two.neg_pow, one_pow,
        sub_self, mul_eq_zero]
      exact Or.inr (Or.inr (Real.zero_rpow (by linarith : p - 1 ≠ 0)))
    rw [h1_1, h1_m1] at hibp
    simp only [zero_mul, sub_zero, zero_sub] at hibp
    rw [hibp, show (fun x : ℝ ↦ g2 x * (-Real.cos (t * x) / t)) =
      fun x : ℝ ↦ -(1 / t) * (g2 x * Real.cos (t * x)) by ext x; ring,
      intervalIntegral.integral_const_mul]
    ring
  rw [farmerFourier_eq_integral_cos hμ, h1_ibp, h2_ibp, abs_mul, abs_neg, abs_mul, abs_div,
    abs_one]
  have hint_le : |∫ x in (-1 : ℝ)..1, g2 x * Real.cos (t * x)| ≤ ∫ x in (-1 : ℝ)..1, |g2 x| :=
    (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        ((hg2_cont.mul (by fun_prop)).intervalIntegrable (-1) 1).abs
        (hg2_cont.abs.intervalIntegrable (-1) 1) fun x _ ↦ by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  calc
    1 / |t| * (1 / |t| * |∫ x in (-1 : ℝ)..1, g2 x * Real.cos (t * x)|)
      ≤ 1 / |t| * (1 / |t| * ∫ x in (-1 : ℝ)..1, |g2 x|) := by gcongr
    _ = (∫ x in (-1 : ℝ)..1, |g2 x|) * |t| ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg t),
          Real.rpow_natCast, sq]
        ring

/-- Bochner integrability of `farmerFourier μ` on `ℝ` for every real `3 ≤ μ`. -/
theorem integrable_farmerFourier {μ : ℝ} (hμ : 3 ≤ μ) : Integrable (farmerFourier μ) := by
  obtain ⟨M, _, hM⟩ := exists_abs_farmerFourier_le_sq_inv hμ
  have h1 : IntegrableOn (farmerFourier μ) (Set.Icc (-1) 1) :=
    (continuous_farmerFourier hμ).continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (farmerFourier μ) (Set.Icc (-1 : ℝ) 1)ᶜ := by
    have hcomp : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1) ∪ Set.Ioi 1 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro hx
        by_cases h : x < -1
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge fun h1 ↦ hx ⟨not_lt.mp h, h1⟩)
      · rintro (h | h) ⟨h1, h2⟩ <;> linarith
    rw [hcomp]
    have hioi : IntegrableOn (fun y : ℝ ↦ M * y ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul M
    refine IntegrableOn.union ?_ ?_
    · have hrefl : IntegrableOn (fun y : ℝ ↦ M * (-y) ^ (-2 : ℝ)) (Set.Iio (-1)) := by
        have hpre : Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 := by ext y; simp
        have hcomp2 : IntegrableOn ((fun y : ℝ ↦ M * (-y) ^ (-2 : ℝ)) ∘ Neg.neg)
            (Neg.neg ⁻¹' Set.Iio (-1 : ℝ)) := by
          rw [hpre]
          exact hioi.congr_fun (fun y _ ↦ by simp) measurableSet_Ioi
        exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp2
      refine hrefl.mono' (continuous_farmerFourier hμ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x (hx : x < -1)
      have hx0 : x ≠ 0 := by linarith
      have hx_neg : x < 0 := by linarith
      rw [Real.norm_eq_abs]
      calc
        |farmerFourier μ x| ≤ M * |x| ^ (-2 : ℝ) := hM hx0
        _ = M * (-x) ^ (-2 : ℝ) := by rw [abs_of_neg hx_neg]
    · refine hioi.mono' (continuous_farmerFourier hμ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_eq_abs]
      calc
        |farmerFourier μ x| ≤ M * |x| ^ (-2 : ℝ) := hM hx_pos.ne'
        _ = M * x ^ (-2 : ℝ) := by rw [abs_of_pos hx_pos]
  refine integrableOn_univ.mp ?_
  rw [← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  exact h1.union h2

/-- Fourier inversion formula (`eq. (198)`): for $\mu \ge 3$ and $x \in \mathbb{R}$,
$g_\mu(x) = \frac{1}{2\pi} \int_{-\infty}^\infty h_\mu(t) e^{-ixt}\,dt$. -/
theorem fourierInv_farmerFourier {μ : ℝ} (hμ : 3 ≤ μ) (x : ℝ) :
    (farmerKernel μ x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, (farmerFourier μ t : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) := by
  let f : ℝ → ℂ := fun y ↦ (farmerKernel μ y : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_farmerKernel hμ)
  have hf_int : Integrable f := (integrable_farmerKernel hμ).ofReal
  have hF_eq : 𝓕 f = fun y : ℝ ↦ (farmerFourier μ (2 * Real.pi * y) : ℂ) := by
    ext y
    rw [Real.fourier_eq, ← farmerFourier_neg, fourierIntegral_farmerKernel hμ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [f]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm (Complex.exp _) _]
    congr 1
    congr 1
    simp only [conj_trivial]
    push_cast
    ring
  have hF_int : Integrable (𝓕 f) := by
    rw [hF_eq]
    exact ((integrable_farmerFourier hμ).comp_mul_left'
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)).ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) x
  rw [Real.fourierInv_eq, hF_eq] at hinv
  have hsub :
      (∫ t : ℝ, (farmerFourier μ t : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ))) =
        (2 * (Real.pi : ℂ)) *
          ∫ y : ℝ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ)) *
            (farmerFourier μ (2 * Real.pi * y) : ℂ) := by
    have hneg :
        (∫ t : ℝ, (farmerFourier μ t : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ))) =
          ∫ t : ℝ, (farmerFourier μ (-t) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) := by
      have heq := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t : ℝ ↦ (farmerFourier μ t : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)))).symm
      rw [heq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [neg_mul, mul_neg]
    rw [hneg]
    have hcomp := Measure.integral_comp_mul_left
      (g := fun t : ℝ ↦ (farmerFourier μ t : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))
      (2 * Real.pi)
    rw [abs_inv, abs_of_pos (mul_pos two_pos Real.pi_pos), Complex.real_smul] at hcomp
    have hcongr :
        (∫ y : ℝ, (farmerFourier μ (2 * Real.pi * y) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * y : ℝ) : ℂ))) =
          ∫ y : ℝ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ)) *
            (farmerFourier μ (2 * Real.pi * y) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_comm (farmerFourier μ (2 * Real.pi * y) : ℂ) _]
      congr 1
      congr 1
      push_cast
      ring
    rw [← hcongr, hcomp]
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, farmerFourier_neg]
    rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
  rw [hsub, ← mul_assoc]
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [one_div_mul_cancel hpi_ne, one_mul]
  have heq :
      (fun y : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ)) *
          (farmerFourier μ (2 * Real.pi * y) : ℂ)) =
        fun v : ℝ ↦ 𝐞 (inner ℝ v x) • (fun y : ℝ ↦ (farmerFourier μ (2 * Real.pi * y) : ℂ)) v := by
    ext y
    rw [Circle.smul_def, Real.fourierChar_apply]
    congr 1
    congr 1
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [heq]
  exact hinv.symm

/-- Total real integral $\int_{-\infty}^\infty h_\mu(t)\,dt = 2\pi g_\mu(0)$ for $\mu \ge 3$. -/
theorem integral_farmerFourier {μ : ℝ} (hμ : 3 ≤ μ) :
    ∫ t : ℝ, farmerFourier μ t = 2 * Real.pi * farmerKernel μ 0 := by
  have h := fourierInv_farmerFourier hμ 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hmul : (2 * (Real.pi : ℂ)) * (farmerKernel μ 0 : ℂ) = ∫ t : ℝ, (farmerFourier μ t : ℂ) := by
    rw [h, ← mul_assoc, mul_one_div_cancel hpi_ne, one_mul]
  have hint_c : Integrable (fun t : ℝ ↦ (farmerFourier μ t : ℂ)) :=
    (integrable_farmerFourier hμ).ofReal
  have hre := congrArg Complex.re hmul
  rw [← Complex.reCLM_apply (∫ t : ℝ, (farmerFourier μ t : ℂ)),
    ← Complex.reCLM.integral_comp_comm hint_c] at hre
  simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
    add_zero] at hre
  exact hre.symm

/-- Shifted integral identity (`eq. (384)`): for $\mu \ge 3$, $L > 0$, and $t \in \mathbb{R}$,
$\int_{-\infty}^\infty h_\mu(L(r - t))\,dr = \frac{2\pi}{L} g_\mu(0)$. -/
theorem integral_farmerFourier_comp_mul_sub {μ L : ℝ} (hμ : 3 ≤ μ) (hL : 0 < L) (t : ℝ) :
    ∫ r : ℝ, farmerFourier μ (L * (r - t)) = (2 * Real.pi / L) * farmerKernel μ 0 := by
  have hshift :
      ∫ r : ℝ, farmerFourier μ (L * (r - t)) = ∫ u : ℝ, farmerFourier μ (L * u) :=
    integral_sub_right_eq_self (fun u : ℝ ↦ farmerFourier μ (L * u)) t
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left (g := farmerFourier μ) L
  rw [abs_inv, abs_of_pos hL, smul_eq_mul, integral_farmerFourier hμ] at hscale
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hL_ne] at hscale ⊢
  linarith

/-! ### 5. Stirling Bounds, Central Lower Bound, and Tail Integrals -/

/-- Uniform two-sided Stirling bound $g_\mu(0) \asymp 1$ (`eq. (195)`) for $\mu \ge 3$. -/
theorem exists_bounds_farmerKernelNorm :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ μ : ℝ, 3 ≤ μ → c₁ ≤ farmerKernelNorm μ ∧ farmerKernelNorm μ ≤ c₂ := by
  refine ⟨Real.exp (-3), Real.exp 1, Real.exp_pos _, Real.exp_pos _, fun μ hμ ↦ ?_⟩
  have hnorm_pos : 0 < farmerKernelNorm μ := farmerKernelNorm_pos (by linarith)
  have hlog :
      Real.log (farmerKernelNorm μ) =
        μ * Real.log ((μ + 1) / (μ + 1 / 2)) + (1 / 2) * Real.log ((μ + 1) / μ) -
          (1 / 2) * Real.log Real.pi - 1 / 2 +
          (Real.binetMu (μ + 1) - Real.binetMu (μ + 1 / 2)) := by
    rw [farmerKernelNorm_def,
      Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne'
        (mul_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith)))
          (Real.Gamma_pos_of_pos (by linarith))).ne',
      Real.log_mul (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith))).ne'
        (Real.Gamma_pos_of_pos (by linarith)).ne',
      Real.log_sqrt (mul_pos Real.pi_pos (by linarith)).le,
      Real.log_mul Real.pi_pos.ne' (by linarith : μ ≠ 0),
      Real.log_Gamma_eq_binetMu (by linarith : 0 < μ + 1),
      Real.log_Gamma_eq_binetMu (by linarith : 0 < μ + 1 / 2),
      Real.log_div (by linarith : μ + 1 ≠ 0) (by linarith : μ + 1 / 2 ≠ 0),
      Real.log_div (by linarith : μ + 1 ≠ 0) (by linarith : μ ≠ 0)]
    ring
  have hlog1_nonneg : 0 ≤ Real.log ((μ + 1) / (μ + 1 / 2)) :=
    Real.log_nonneg ((one_le_div (by linarith : 0 < μ + 1 / 2)).mpr (by linarith))
  have hlog1_le : Real.log ((μ + 1) / (μ + 1 / 2)) ≤ 1 / (2 * μ + 1) := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < μ + 1) (by linarith : 0 < μ + 1 / 2))
    have heq : (μ + 1) / (μ + 1 / 2) - 1 = 1 / (2 * μ + 1) := by
      field_simp [show μ + 1 / 2 ≠ 0 by linarith, show 2 * μ + 1 ≠ 0 by linarith]
      ring
    linarith
  have hlog2_nonneg : 0 ≤ Real.log ((μ + 1) / μ) :=
    Real.log_nonneg ((one_le_div (by linarith : 0 < μ)).mpr (by linarith))
  have hlog2_le : Real.log ((μ + 1) / μ) ≤ 1 / μ := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < μ + 1) (by linarith : 0 < μ))
    have heq : (μ + 1) / μ - 1 = 1 / μ := by
      field_simp [show μ ≠ 0 by linarith]
      ring
    linarith
  have hm1 : μ * Real.log ((μ + 1) / (μ + 1 / 2)) ≤ 1 / 2 := by
    calc
      μ * Real.log ((μ + 1) / (μ + 1 / 2)) ≤ μ * (1 / (2 * μ + 1)) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hm2 : (1 / 2) * Real.log ((μ + 1) / μ) ≤ 1 / 6 := by
    calc
      (1 / 2) * Real.log ((μ + 1) / μ) ≤ (1 / 2) * (1 / μ) := by gcongr
      _ ≤ 1 / 6 := by
        rw [one_div_mul_one_div, one_div_le_one_div (by linarith) (by norm_num)]
        linarith
  have hb1_pos := Real.binetMu_pos (by linarith : 0 < μ + 1)
  have hb1_lt := Real.binetMu_lt_inv_twelve_mul (by linarith : 0 < μ + 1)
  have hb2_pos := Real.binetMu_pos (by linarith : 0 < μ + 1 / 2)
  have hb2_lt := Real.binetMu_lt_inv_twelve_mul (by linarith : 0 < μ + 1 / 2)
  have hpi_lo : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hpi_hi : Real.log Real.pi ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos Real.pi_pos
    linarith [Real.pi_le_four]
  have hlower : -3 ≤ Real.log (farmerKernelNorm μ) := by
    rw [hlog]
    have h1 : 0 ≤ μ * Real.log ((μ + 1) / (μ + 1 / 2)) := mul_nonneg (by linarith) hlog1_nonneg
    have h2 : 0 ≤ (1 / 2) * Real.log ((μ + 1) / μ) := mul_nonneg (by norm_num) hlog2_nonneg
    have h3 : Real.binetMu (μ + 1 / 2) ≤ 1 / 12 := by
      have : 1 / (12 * (μ + 1 / 2)) ≤ 1 / 12 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    linarith
  have hupper : Real.log (farmerKernelNorm μ) ≤ 1 := by
    rw [hlog]
    have h3 : Real.binetMu (μ + 1) ≤ 1 / 12 := by
      have : 1 / (12 * (μ + 1)) ≤ 1 / 12 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    linarith
  exact ⟨by simpa [Real.exp_log hnorm_pos] using Real.exp_le_exp.mpr hlower,
    by simpa [Real.exp_log hnorm_pos] using Real.exp_le_exp.mpr hupper⟩

/-- Stirling upper bound $C_\mu \le C_0 (2/e)^\mu \mu^\mu$ (`eq. (374)`) for $\mu \ge 3$. -/
theorem exists_bound_farmerConstC :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ μ : ℝ, 3 ≤ μ → farmerConstC μ ≤ C₀ * (2 / Real.exp 1) ^ μ * μ ^ μ := by
  refine ⟨Real.sqrt (2 * Real.pi) * Real.exp 1,
    mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) (Real.exp_pos 1), fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := by linarith
  have hG_pos : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ_pos
  have hb_lt : Real.binetMu μ ≤ 1 := by
    have h := Real.binetMu_lt_inv_twelve_mul hμ_pos
    have h12 : 1 / (12 * μ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hGamma_le : Real.Gamma μ ≤ Real.sqrt (2 * Real.pi) * Real.exp 1 * μ ^ (μ - 1 / 2) *
      Real.exp (-μ) := by
    have hrhs_pos :
        0 < Real.sqrt (2 * Real.pi) * Real.exp 1 * μ ^ (μ - 1 / 2) * Real.exp (-μ) := by
      positivity
    rw [← Real.exp_log hG_pos, ← Real.exp_log hrhs_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_Gamma_eq_binetMu hμ_pos,
      Real.log_mul (mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
        (Real.exp_pos 1)) (Real.rpow_pos_of_pos hμ_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
        (Real.exp_pos 1)).ne' (Real.rpow_pos_of_pos hμ_pos _).ne',
      Real.log_mul (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne' (Real.exp_pos 1).ne',
      Real.log_sqrt (mul_pos two_pos Real.pi_pos).le, Real.log_exp,
      Real.log_rpow hμ_pos, Real.log_exp]
    linarith
  rw [farmerConstC_def, Real.Gamma_add_one hμ_pos.ne']
  have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  have hsq_eq : μ * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ =
      Real.sqrt μ * (2 : ℝ) ^ μ * Real.Gamma μ := by
    have hmul : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ_pos.le
    calc
      μ * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ
        = (Real.sqrt μ * Real.sqrt μ) * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ := by rw [hmul]
      _ = Real.sqrt μ * (2 : ℝ) ^ μ * Real.Gamma μ := by field_simp [hsq]
  calc
    μ * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ
      = Real.sqrt μ * (2 : ℝ) ^ μ * Real.Gamma μ := hsq_eq
    _ ≤ Real.sqrt μ * (2 : ℝ) ^ μ *
          (Real.sqrt (2 * Real.pi) * Real.exp 1 * μ ^ (μ - 1 / 2) * Real.exp (-μ)) := by gcongr
    _ = (Real.sqrt (2 * Real.pi) * Real.exp 1) * ((2 : ℝ) ^ μ * Real.exp (-μ)) *
          (Real.sqrt μ * μ ^ (μ - 1 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi) * Real.exp 1) * (2 / Real.exp 1) ^ μ * μ ^ μ := by
        have hexp : (2 : ℝ) ^ μ * Real.exp (-μ) = (2 / Real.exp 1) ^ μ := by
          rw [Real.div_rpow zero_le_two (Real.exp_pos 1).le, ← Real.exp_mul 1 μ, one_mul,
            div_eq_mul_inv, ← Real.exp_neg]
        have hpow : Real.sqrt μ * μ ^ (μ - 1 / 2) = μ ^ μ := by
          rw [Real.sqrt_eq_rpow μ, ← Real.rpow_add hμ_pos, show 1 / 2 + (μ - 1 / 2) = μ by ring]
        rw [hexp, hpow]

/-- Stirling lower bound $C_\mu \ge c_0 (2/e)^\mu \mu^\mu$ for $\mu \ge 3$. -/
theorem exists_lower_bound_farmerConstC :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ μ : ℝ, 3 ≤ μ → c₀ * (2 / Real.exp 1) ^ μ * μ ^ μ ≤ farmerConstC μ := by
  refine ⟨Real.sqrt (2 * Real.pi), Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos), fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := by linarith
  have hG_pos : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ_pos
  have hb_pos : 0 < Real.binetMu μ := Real.binetMu_pos hμ_pos
  have hGamma_ge : Real.sqrt (2 * Real.pi) * μ ^ (μ - 1 / 2) * Real.exp (-μ) ≤ Real.Gamma μ := by
    have hlhs_pos : 0 < Real.sqrt (2 * Real.pi) * μ ^ (μ - 1 / 2) * Real.exp (-μ) := by
      positivity
    rw [← Real.exp_log hlhs_pos, ← Real.exp_log hG_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_Gamma_eq_binetMu hμ_pos,
      Real.log_mul (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
        (Real.rpow_pos_of_pos hμ_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
        (Real.rpow_pos_of_pos hμ_pos _).ne',
      Real.log_sqrt (mul_pos two_pos Real.pi_pos).le, Real.log_rpow hμ_pos, Real.log_exp]
    linarith
  rw [farmerConstC_def, Real.Gamma_add_one hμ_pos.ne']
  have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  have hsq_eq : μ * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ =
      Real.sqrt μ * (2 : ℝ) ^ μ * Real.Gamma μ := by
    have hmul : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ_pos.le
    calc
      μ * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ
        = (Real.sqrt μ * Real.sqrt μ) * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ := by rw [hmul]
      _ = Real.sqrt μ * (2 : ℝ) ^ μ * Real.Gamma μ := by field_simp [hsq]
  have hexp : (2 : ℝ) ^ μ * Real.exp (-μ) = (2 / Real.exp 1) ^ μ := by
    rw [Real.div_rpow zero_le_two (Real.exp_pos 1).le, ← Real.exp_mul 1 μ, one_mul,
      div_eq_mul_inv, ← Real.exp_neg]
  have hpow : Real.sqrt μ * μ ^ (μ - 1 / 2) = μ ^ μ := by
    rw [Real.sqrt_eq_rpow μ, ← Real.rpow_add hμ_pos, show 1 / 2 + (μ - 1 / 2) = μ by ring]
  calc
    Real.sqrt (2 * Real.pi) * (2 / Real.exp 1) ^ μ * μ ^ μ
      = Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ μ * Real.exp (-μ)) *
          (Real.sqrt μ * μ ^ (μ - 1 / 2)) := by rw [hexp, hpow]
    _ = Real.sqrt μ * (2 : ℝ) ^ μ *
          (Real.sqrt (2 * Real.pi) * μ ^ (μ - 1 / 2) * Real.exp (-μ)) := by ring
    _ ≤ Real.sqrt μ * (2 : ℝ) ^ μ * Real.Gamma μ := by gcongr
    _ = μ * Real.Gamma μ * (2 : ℝ) ^ μ / Real.sqrt μ := hsq_eq.symm

/-- Central Gaussian lower bound (`eq. (342)`): for $\mu \ge 3$ and $|x| < 1/2$,
$g_\mu(0) e^{-2(\mu - 1/2)x^2} \le g_\mu(x)$. -/
theorem farmerKernelNorm_mul_exp_le_farmerKernel {μ x : ℝ} (hμ : 3 ≤ μ) (hx : |x| < 1 / 2) :
    farmerKernelNorm μ * Real.exp (-2 * (μ - 1 / 2) * x ^ 2) ≤ farmerKernel μ x := by
  have hx1 : |x| ≤ 1 := by linarith
  have hx_abs := abs_lt.mp hx
  have hx_sq : x ^ 2 < 1 / 4 := by nlinarith [hx_abs.1, hx_abs.2]
  have h1x : 0 < 1 - x ^ 2 := by linarith
  have hexp_le : Real.exp (-2 * x ^ 2) ≤ 1 - x ^ 2 := by
    have hmul : 1 ≤ Real.exp (2 * x ^ 2) * (1 - x ^ 2) := by
      calc
        1 ≤ (1 + 2 * x ^ 2) * (1 - x ^ 2) := by nlinarith [sq_nonneg x]
        _ ≤ Real.exp (2 * x ^ 2) * (1 - x ^ 2) := by
          gcongr; linarith [Real.add_one_le_exp (2 * x ^ 2)]
    rw [show -2 * x ^ 2 = -(2 * x ^ 2) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr hmul
  rw [farmerKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
  refine mul_le_mul_of_nonneg_left ?_ (farmerKernelNorm_nonneg (by linarith))
  calc
    Real.exp (-2 * (μ - 1 / 2) * x ^ 2)
      = Real.exp ((-2 * x ^ 2) * (μ - 1 / 2)) := by ring_nf
    _ = (Real.exp (-2 * x ^ 2)) ^ (μ - 1 / 2) := Real.exp_mul _ _
    _ ≤ (1 - x ^ 2) ^ (μ - 1 / 2) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hexp_le (by linarith)

/-! ### 6. Tail Integral Estimates for `farmerFourier` -/

private lemma setOf_le_abs_eq (A : ℝ) : {y : ℝ | A ≤ |y|} = Set.Iic (-A) ∪ Set.Ici A := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs, le_neg]
  tauto

private lemma setIntegral_abs_farmerFourier_mul_pow_le {μ k : ℕ} (hμ : 3 ≤ μ) (hk : k ≤ 1)
    {A : ℝ} (hA : 0 < A) :
    ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| * |y| ^ k ≤
      2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - ((k : ℝ) + 1)) * A ^ ((μ : ℝ) - ((k : ℝ) + 1))) := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hk_real : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have hdisj : Disjoint (Set.Iic (-A)) (Set.Ici A) :=
    Set.Iic_disjoint_Ici.mpr (by linarith)
  have hioi_bound :
      IntegrableOn (fun y : ℝ ↦ farmerConstC (μ : ℝ) * y ^ (-((μ : ℝ) - (k : ℝ)))) (Set.Ioi A) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hA).const_mul _
  have hint_ioi :
      IntegrableOn (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y| ^ k) (Set.Ioi A) := by
    refine hioi_bound.mono'
      (((continuous_farmerFourier hμ_real).abs.mul (continuous_abs.pow k)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : A < y)
    have hy_pos : 0 < y := hA.trans hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hy_pos]
    calc
      |farmerFourier (μ : ℝ) y| * y ^ k
        ≤ (farmerConstC (μ : ℝ) * y ^ (-(μ : ℝ))) * y ^ k := by
          gcongr
          simpa [abs_of_pos hy_pos] using abs_farmerFourier_le_const_mul_rpow hμ hy_pos.ne'
      _ = farmerConstC (μ : ℝ) * (y ^ (-(μ : ℝ)) * y ^ (k : ℝ)) := by
          rw [Real.rpow_natCast]; ring
      _ = farmerConstC (μ : ℝ) * y ^ (-((μ : ℝ) - (k : ℝ))) := by
          rw [← Real.rpow_add hy_pos]; ring_nf
  have hint_ici :
      IntegrableOn (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y| ^ k) (Set.Ici A) :=
    hint_ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hint_iic :
      IntegrableOn (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y| ^ k) (Set.Iic (-A)) := by
    have hpre : Neg.neg ⁻¹' Set.Iic (-A) = Set.Ici A := by ext y; simp
    have hcomp : IntegrableOn ((fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y| ^ k) ∘ Neg.neg)
        (Neg.neg ⁻¹' Set.Iic (-A)) := by
      rw [hpre]
      exact hint_ici.congr_fun (fun y _ ↦ by simp) measurableSet_Ici
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp
  rw [setOf_le_abs_eq, setIntegral_union hdisj measurableSet_Ici hint_iic hint_ici]
  have hleft :
      ∫ y in Set.Iic (-A), |farmerFourier (μ : ℝ) y| * |y| ^ k =
        ∫ y in Set.Ici A, |farmerFourier (μ : ℝ) y| * |y| ^ k := by
    have hpre : Neg.neg ⁻¹' Set.Iic (-A) = Set.Ici A := by ext y; simp
    have heq :
        ∫ y in Set.Iic (-A), |farmerFourier (μ : ℝ) y| * |y| ^ k =
          ∫ y in Neg.neg ⁻¹' Set.Iic (-A), |farmerFourier (μ : ℝ) (-y)| * |-y| ^ k :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y| ^ k) (Set.Iic (-A))).symm
    rw [heq, hpre]
    exact setIntegral_congr_fun measurableSet_Ici fun y _ ↦ by simp
  rw [hleft, ← two_mul, MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hbound :
      ∫ y in Set.Ioi A, |farmerFourier (μ : ℝ) y| * |y| ^ k ≤
        ∫ y in Set.Ioi A, farmerConstC (μ : ℝ) * y ^ (-((μ : ℝ) - (k : ℝ))) := by
    refine setIntegral_mono_on hint_ioi hioi_bound measurableSet_Ioi fun y (hy : A < y) ↦ ?_
    have hy_pos : 0 < y := hA.trans hy
    rw [abs_of_pos hy_pos]
    calc
      |farmerFourier (μ : ℝ) y| * y ^ k
        ≤ (farmerConstC (μ : ℝ) * y ^ (-(μ : ℝ))) * y ^ k := by
          gcongr
          simpa [abs_of_pos hy_pos] using abs_farmerFourier_le_const_mul_rpow hμ hy_pos.ne'
      _ = farmerConstC (μ : ℝ) * (y ^ (-(μ : ℝ)) * y ^ (k : ℝ)) := by
          rw [Real.rpow_natCast]; ring
      _ = farmerConstC (μ : ℝ) * y ^ (-((μ : ℝ) - (k : ℝ))) := by
          rw [← Real.rpow_add hy_pos]; ring_nf
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hA] at hbound
  have hval :
      farmerConstC (μ : ℝ) * (-A ^ (-((μ : ℝ) - (k : ℝ)) + 1) / (-((μ : ℝ) - (k : ℝ)) + 1)) =
        farmerConstC (μ : ℝ) / (((μ : ℝ) - ((k : ℝ) + 1)) * A ^ ((μ : ℝ) - ((k : ℝ) + 1))) := by
    have h1 : -((μ : ℝ) - (k : ℝ)) + 1 = -((μ : ℝ) - ((k : ℝ) + 1)) := by ring
    rw [h1, Real.rpow_neg hA.le]
    have hden : (μ : ℝ) - ((k : ℝ) + 1) ≠ 0 := by linarith
    have hpow : A ^ ((μ : ℝ) - ((k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    field_simp [hden, hpow]
  rw [hval] at hbound
  calc
    2 * ∫ y in Set.Ioi A, |farmerFourier (μ : ℝ) y| * |y| ^ k
      ≤ 2 * (farmerConstC (μ : ℝ) /
          (((μ : ℝ) - ((k : ℝ) + 1)) * A ^ ((μ : ℝ) - ((k : ℝ) + 1)))) := by gcongr
    _ = 2 * farmerConstC (μ : ℝ) /
          (((μ : ℝ) - ((k : ℝ) + 1)) * A ^ ((μ : ℝ) - ((k : ℝ) + 1))) := by ring

/-- Tail $L^1$ bound (`eq. (351)`): for integer order $\mu \ge 3$ and $A > 0$,
$\int_{|y| \ge A} |h_\mu(y)|\,dy \le \frac{2 C_\mu}{(\mu - 1) A^{\mu - 1}}$. -/
theorem setIntegral_abs_farmerFourier_le {μ : ℕ} (hμ : 3 ≤ μ) {A : ℝ} (hA : 0 < A) :
    ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| ≤
      2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * A ^ ((μ : ℝ) - 1)) := by
  have h := setIntegral_abs_farmerFourier_mul_pow_le (k := 0) hμ (by norm_num) hA
  simpa using h

/-- First-moment tail $L^1$ bound: for integer order $\mu \ge 3$ and $A > 0$,
$\int_{|y| \ge A} |h_\mu(y)| |y|\,dy \le \frac{2 C_\mu}{(\mu - 2) A^{\mu - 2}}$. -/
theorem setIntegral_abs_farmerFourier_mul_abs_le {μ : ℕ} (hμ : 3 ≤ μ) {A : ℝ} (hA : 0 < A) :
    ∫ y in {y : ℝ | A ≤ |y|}, |farmerFourier (μ : ℝ) y| * |y| ≤
      2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 2) * A ^ ((μ : ℝ) - 2)) := by
  have h := setIntegral_abs_farmerFourier_mul_pow_le (k := 1) hμ (by norm_num) hA
  norm_num at h
  exact h

end

end Papers.arxiv_2101_02771
