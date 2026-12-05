module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05227.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import all Papers.arxiv_2101_05227.Defs

/-!
# Boundary Fourier Coefficients and Corollary 1 for Disc Hausdorff Operators

This module formalizes the $n$-th boundary Fourier coefficient `diskFourierCoeff`, the explicit
Cauchy-derivative witness function `corollary1WitnessFun`, and Corollary 1 from Section 2.3 of
A. R. Mirotin, *Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc*
(`arXiv:2101.05227`), proved unconditionally under standard Lean axioms without assuming boundedness
of $\mathcal{H}_{K,\mu}$ on $H^p(\mathbb{D})$ ($0 < p < 1$).

## Main declarations

* `Papers.«arxiv-2101.05227».diskFourierCoeff`: the $n$-th boundary Fourier coefficient
  $\widehat{h}(n) = \frac{1}{2\pi} \int_0^{2\pi} e^{-i n \theta} h(e^{i\theta})\, d\theta$, with
  `diskFourierCoeff_zero`, `diskFourierCoeff_add`, `diskFourierCoeff_smul`, `diskFourierCoeff_pow`,
  and `diskFourierCoeff_const_mul_pow`.
* `Papers.«arxiv-2101.05227».corollary1WitnessFun`: the integral kernel witness
  $h(z) = \int_{\mathbb{D}} K(w) \frac{(|w|^2 - 1) z}{(1 - w z)^2}\, d\mu(w)$.
* `Papers.«arxiv-2101.05227».corollary1`: unconditional proof of Corollary 1 showing that for
  $0 < p < 1$ and $K(w) / (1 - |w|)^{1/p} \in L^1(\mu)$, the sequence
  $c_n = n \int_{\mathbb{D}} K(w) w^{n-1} (|w|^2 - 1)\, d\mu(w)$ consists of the Fourier
  coefficients of $h \in \widetilde{\Lambda}_p$.

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Corollary 1 (`main.tex:474-479`, eq. (4) specialized at $g(z) = z$): `diskFourierCoeff`,
    `corollary1WitnessFun`, `corollary1`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Interval Topology

/-! ### Disc boundary Fourier coefficients -/

/-- The $n$-th boundary Fourier coefficient
$\frac{1}{2\pi} \int_0^{2\pi} e^{-i n \theta} h(e^{i\theta})\, d\theta$ of a function
$h : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def diskFourierCoeff (h : ℂ → ℂ) (n : ℕ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * h (Complex.exp (Complex.I * (θ : ℂ)))

/-- Definitional unfolding of `diskFourierCoeff`. -/
theorem diskFourierCoeff_def (h : ℂ → ℂ) :
    diskFourierCoeff h = fun n : ℕ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            h (Complex.exp (Complex.I * (θ : ℂ))) := by
  rfl

/-- Pointwise evaluation formula for `diskFourierCoeff`. -/
@[simp]
theorem diskFourierCoeff_apply (h : ℂ → ℂ) (n : ℕ) :
    diskFourierCoeff h n =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            h (Complex.exp (Complex.I * (θ : ℂ))) := by
  rfl

/-- The Fourier coefficients of the zero function vanish. -/
theorem diskFourierCoeff_zero (n : ℕ) : diskFourierCoeff 0 n = 0 := by
  simp [diskFourierCoeff_apply]

/-- Additivity of `diskFourierCoeff` on boundary-integrable functions. -/
theorem diskFourierCoeff_add {f g : ℂ → ℂ} (n : ℕ)
    (hf : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        f (Complex.exp (Complex.I * (θ : ℂ))))
      volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        g (Complex.exp (Complex.I * (θ : ℂ))))
      volume 0 (2 * Real.pi)) :
    diskFourierCoeff (f + g) n = diskFourierCoeff f n + diskFourierCoeff g n := by
  simp only [diskFourierCoeff_apply, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add hf hg, mul_add]

/-- Scalar homogeneity of `diskFourierCoeff`. -/
theorem diskFourierCoeff_smul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    diskFourierCoeff (c • f) n = c * diskFourierCoeff f n := by
  simp only [diskFourierCoeff_apply, Pi.smul_apply, smul_eq_mul]
  have hrew : (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
      (c * f (Complex.exp (Complex.I * (θ : ℂ))))) =
      fun θ : ℝ ↦ c * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        f (Complex.exp (Complex.I * (θ : ℂ)))) := by
    ext θ; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  ring

/-- Orthogonality of monomials on the unit circle: $\widehat{z^k}(n) = \delta_{n,k}$. -/
theorem diskFourierCoeff_pow (k n : ℕ) :
    diskFourierCoeff (fun z ↦ z ^ k) n = if n = k then 1 else 0 := by
  rw [diskFourierCoeff_apply]
  have hint_eq : (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ))) ^ k) =
      fun θ : ℝ ↦ Complex.exp ((((k : ℂ) - (n : ℂ)) * Complex.I) * (θ : ℂ)) := by
    ext θ
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  rw [hint_eq]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hnk : n = k
  · subst hnk
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_one, ↓reduceIte]
    exact inv_mul_cancel₀ h2pi_ne
  · simp only [hnk, ↓reduceIte]
    have hc : ((k : ℂ) - (n : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hnk))) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hexp0 : Complex.exp ((((k : ℂ) - (n : ℂ)) * Complex.I) * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hexp2pi :
        Complex.exp ((((k : ℂ) - (n : ℂ)) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : (((k : ℂ) - (n : ℂ)) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) - (n : ℤ))
    rw [hexp2pi, hexp0, sub_self, zero_div, mul_zero]

/-- Fourier coefficients of scalar multiples of monomials. -/
theorem diskFourierCoeff_const_mul_pow (c : ℂ) (k n : ℕ) :
    diskFourierCoeff (fun z ↦ c * z ^ k) n = if n = k then c else 0 := by
  change diskFourierCoeff (c • (fun z : ℂ ↦ z ^ k)) n = if n = k then c else 0
  rw [diskFourierCoeff_smul, diskFourierCoeff_pow]
  split_ifs <;> simp

/-! ### Corollary 1 witness function and kernel bounds -/

private noncomputable def corollary1Kernel (w z : ℂ) : ℂ :=
  (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z) / (1 - w * z) ^ 2

/-- The analytic witness function
$h(z) = \int_{\mathbb{D}} K(w) \frac{(|w|^2 - 1) z}{(1 - w z)^2}\, d\mu(w)$ realizing the
Fourier coefficient sequence in Corollary 1. -/
noncomputable def corollary1WitnessFun (K : ℂ → ℂ) (μ : Measure ℂ) (z : ℂ) : ℂ :=
  ∫ w in ball (0 : ℂ) 1, K w * ((((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z) / (1 - w * z) ^ 2) ∂μ

/-- Definitional unfolding of `corollary1WitnessFun`. -/
theorem corollary1WitnessFun_def (K : ℂ → ℂ) (μ : Measure ℂ) :
    corollary1WitnessFun K μ =
      fun z ↦ ∫ w in ball (0 : ℂ) 1,
        K w * ((((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z) / (1 - w * z) ^ 2) ∂μ := by
  rfl

/-- Pointwise evaluation formula for `corollary1WitnessFun`. -/
@[simp]
theorem corollary1WitnessFun_apply (K : ℂ → ℂ) (μ : Measure ℂ) (z : ℂ) :
    corollary1WitnessFun K μ z =
      ∫ w in ball (0 : ℂ) 1,
        K w * ((((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z) / (1 - w * z) ^ 2) ∂μ := by
  rfl

private lemma norm_exp_neg_I_mul_nat (n : ℕ) (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
  have harg : -Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * (((-(n : ℝ) * θ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_I_mul_ofReal]

private lemma norm_ofReal_norm_sq_sub_one_le {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ ≤ 2 * (1 - ‖w‖) := by
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw0 : 0 ≤ 1 - ‖w‖ := sub_nonneg.mpr hwn.le
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [norm_nonneg w]),
    show -(‖w‖ ^ 2 - 1) = (1 - ‖w‖) * (1 + ‖w‖) by ring]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + ‖w‖ ≤ 2) hw0]

private lemma one_sub_norm_le_norm_one_sub_mul {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - ‖w‖ ≤ ‖1 - w * z‖ ∧ 1 - w * z ≠ 0 := by
  rw [mem_ball_zero_iff] at hw
  rw [mem_closedBall_zero_iff] at hz
  have h1 : 1 - ‖w‖ ≤ ‖1 - w * z‖ := by
    have hsub : ‖(1 : ℂ)‖ - ‖w * z‖ ≤ ‖(1 : ℂ) - w * z‖ := norm_sub_norm_le 1 (w * z)
    have hmul : ‖w * z‖ ≤ ‖w‖ := by
      simpa [norm_mul] using mul_le_mul_of_nonneg_left hz (norm_nonneg w)
    calc
      1 - ‖w‖ = ‖(1 : ℂ)‖ - ‖w‖ := by simp
      _ ≤ ‖(1 : ℂ)‖ - ‖w * z‖ := sub_le_sub_left hmul _
      _ ≤ ‖1 - w * z‖ := hsub
  refine ⟨h1, fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at h1
  linarith

private lemma norm_corollary1Kernel_le {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖corollary1Kernel w z‖ ≤ 2 / (1 - ‖w‖) := by
  have hden_ge := (one_sub_norm_le_norm_one_sub_mul hw hz).1
  have hw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  have hnum_le : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z‖ ≤ 2 * (1 - ‖w‖) := by
    rw [norm_mul]
    calc
      ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ * ‖z‖ ≤ (2 * (1 - ‖w‖)) * 1 :=
        mul_le_mul (norm_ofReal_norm_sq_sub_one_le hw) (mem_closedBall_zero_iff.mp hz)
          (norm_nonneg _) (by positivity)
      _ = 2 * (1 - ‖w‖) := mul_one _
  rw [corollary1Kernel, norm_div, norm_pow]
  calc
    ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z‖ / ‖1 - w * z‖ ^ 2
      ≤ (2 * (1 - ‖w‖)) / (1 - ‖w‖) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hw_pos)
            (pow_le_pow_left₀ hw_pos.le hden_ge 2)
    _ = 2 / (1 - ‖w‖) := by field_simp [hw_pos.ne']

private lemma aestronglyMeasurable_kernel_of_integrable {p : ℝ} (hp0 : 0 < p)
    {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    AEStronglyMeasurable K (μ.restrict (ball (0 : ℂ) 1)) ∧
      IntegrableOn (fun w ↦ ‖K w‖ / (1 - ‖w‖) ^ (1 / p)) (ball (0 : ℂ) 1) μ := by
  have hm_rpow : Continuous (fun w : ℂ ↦ (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_norm).rpow_const fun _ ↦ Or.inr (by positivity))
  have hK_meas : AEStronglyMeasurable K (μ.restrict (ball (0 : ℂ) 1)) := by
    refine (hK_int.aestronglyMeasurable.mul hm_rpow.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hw_pos : 0 < (1 - ‖w‖) ^ (1 / p) :=
      Real.rpow_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hw)) _
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')
  have hnorm_int :
      IntegrableOn (fun w ↦ ‖K w‖ / (1 - ‖w‖) ^ (1 / p)) (ball (0 : ℂ) 1) μ := by
    refine hK_int.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hw_pos : 0 ≤ (1 - ‖w‖) ^ (1 / p) :=
      (Real.rpow_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hw)) _).le
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos]
  exact ⟨hK_meas, hnorm_int⟩

private lemma norm_mul_le_rpow_of_le_pow {p C : ℝ} {K : ℂ → ℂ} {w v : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hC : 0 ≤ C) {j : ℕ} (hj : (j : ℝ) ≤ 1 / p)
    (hv : ‖v‖ ≤ C / (1 - ‖w‖) ^ j) :
    ‖K w * v‖ ≤ C * (‖K w‖ / (1 - ‖w‖) ^ (1 / p)) := by
  have hw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  have hw1 : 1 - ‖w‖ ≤ 1 := sub_le_self 1 (norm_nonneg w)
  have hrpow : (1 - ‖w‖) ^ (1 / p) ≤ (1 - ‖w‖) ^ j := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge hw_pos hw1 hj
  rw [norm_mul]
  calc
    ‖K w‖ * ‖v‖ ≤ ‖K w‖ * (C / (1 - ‖w‖) ^ j) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = C * (‖K w‖ / (1 - ‖w‖) ^ j) := by ring
    _ ≤ C * (‖K w‖ / (1 - ‖w‖) ^ (1 / p)) := by gcongr

private lemma integrableOn_norm_kernel_le {p : ℝ} (hp0 : 0 < p) {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    {C : ℝ} (hC : 0 ≤ C) {f : ℂ → ℂ} {j : ℕ} (hj : (j : ℝ) ≤ 1 / p)
    (hf_meas : AEStronglyMeasurable f (μ.restrict (ball (0 : ℂ) 1)))
    (hf_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ C / (1 - ‖w‖) ^ j) :
    IntegrableOn (fun w ↦ K w * f w) (ball (0 : ℂ) 1) μ := by
  obtain ⟨hK_meas, hnorm_int⟩ := aestronglyMeasurable_kernel_of_integrable hp0 hK_int
  refine (hnorm_int.const_mul C).mono' (hK_meas.mul hf_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  exact norm_mul_le_rpow_of_le_pow hw hC hj (hf_bd w hw)

private lemma differentiableOn_corollary1WitnessFun {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    DifferentiableOn ℂ (corollary1WitnessFun K μ) (ball (0 : ℂ) 1) := by
  obtain ⟨hK_meas, hnorm_int⟩ := aestronglyMeasurable_kernel_of_integrable hp0 hK_int
  have hK_norm_int : IntegrableOn (fun w ↦ ‖K w‖) (ball (0 : ℂ) 1) μ := by
    refine hnorm_int.mono' hK_meas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using
      norm_mul_le_rpow_of_le_pow (K := K) (v := (1 : ℂ)) hw zero_le_one (j := 0)
        (by simp only [Nat.cast_zero, one_div, inv_nonneg]; exact hp0.le) (by simp)
  intro z₀ hz₀
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2 with hr_def
  have hz₀r : z₀ ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hr_pos : 0 < 1 - r := sub_pos.mpr hr1
  let F : ℂ → ℂ → ℂ := fun z w ↦ K w * corollary1Kernel w z
  let F' : ℂ → ℂ → ℂ :=
    fun z w ↦ K w * ((((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * (1 + w * z)) / (1 - w * z) ^ 3)
  let bound : ℂ → ℝ := fun w ↦ (4 / (1 - r) ^ 3) * ‖K w‖
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (μ.restrict (ball (0 : ℂ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz₀r] with z hz
    have hcont : ContinuousOn (fun w ↦ corollary1Kernel w z) (ball (0 : ℂ) 1) := by
      intro w hw
      refine ContinuousAt.continuousWithinAt ?_
      have hden := (one_sub_norm_le_norm_one_sub_mul hw
        (ball_subset_closedBall (ball_subset_ball hr1.le hz))).2
      dsimp only [corollary1Kernel]
      fun_prop (disch := simp [hden])
    exact hK_meas.mul (hcont.aestronglyMeasurable measurableSet_ball)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (μ.restrict (ball (0 : ℂ) 1)) := by
    have hcont : ContinuousOn
        (fun w ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * (1 + w * z₀)) / (1 - w * z₀) ^ 3)
        (ball (0 : ℂ) 1) := by
      intro w hw
      refine ContinuousAt.continuousWithinAt ?_
      have hden := (one_sub_norm_le_norm_one_sub_mul hw (ball_subset_closedBall hz₀)).2
      fun_prop (disch := simp [hden])
    exact hK_meas.mul (hcont.aestronglyMeasurable measurableSet_ball)
  have hF_int : Integrable (F z₀) (μ.restrict (ball (0 : ℂ) 1)) := by
    have hcont : ContinuousOn (fun w ↦ corollary1Kernel w z₀) (ball (0 : ℂ) 1) := by
      intro w hw
      refine ContinuousAt.continuousWithinAt ?_
      have hden := (one_sub_norm_le_norm_one_sub_mul hw (ball_subset_closedBall hz₀)).2
      dsimp only [corollary1Kernel]
      fun_prop (disch := simp [hden])
    exact integrableOn_norm_kernel_le hp0 hK_int (C := 2) (by norm_num) (j := 1)
      (by simpa using (one_le_div hp0).mpr hp1.le) (hcont.aestronglyMeasurable measurableSet_ball)
      fun w hw ↦ by simpa using norm_corollary1Kernel_le hw (ball_subset_closedBall hz₀)
  have h_bound : ∀ᵐ w ∂(μ.restrict (ball (0 : ℂ) 1)), ∀ z ∈ ball (0 : ℂ) r,
      ‖F' z w‖ ≤ bound w := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw z hz
    have hwn := mem_ball_zero_iff.mp hw
    have hzn := mem_ball_zero_iff.mp hz
    have hden_ge : 1 - r ≤ ‖1 - w * z‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖w * z‖ ≤ ‖(1 : ℂ) - w * z‖ := norm_sub_norm_le 1 (w * z)
      have hmul : ‖w * z‖ ≤ r := by
        simpa [norm_mul] using mul_le_mul hwn.le hzn.le (norm_nonneg z) zero_le_one
      calc
        1 - r = ‖(1 : ℂ)‖ - r := by simp
        _ ≤ ‖(1 : ℂ)‖ - ‖w * z‖ := sub_le_sub_left hmul _
        _ ≤ ‖1 - w * z‖ := h1
    have hnum_le : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * (1 + w * z)‖ ≤ 4 := by
      have h1 : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ ≤ 2 :=
        (norm_ofReal_norm_sq_sub_one_le hw).trans (by linarith [norm_nonneg w])
      have h2 : ‖1 + w * z‖ ≤ 2 := by
        calc
          ‖(1 : ℂ) + w * z‖ ≤ ‖(1 : ℂ)‖ + ‖w * z‖ := norm_add_le _ _
          _ ≤ 1 + ‖w‖ * ‖z‖ := by simp
          _ ≤ 1 + 1 * 1 := by gcongr; linarith
          _ = 2 := by ring
      rw [norm_mul]
      linarith [mul_le_mul h1 h2 (norm_nonneg _) (by positivity)]
    dsimp [F', bound]
    rw [norm_mul, norm_div, norm_pow]
    calc
      ‖K w‖ * (‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * (1 + w * z)‖ / ‖1 - w * z‖ ^ 3)
        ≤ ‖K w‖ * (4 / (1 - r) ^ 3) := by gcongr
      _ = 4 / (1 - r) ^ 3 * ‖K w‖ := by ring
  have h_diff : ∀ᵐ w ∂(μ.restrict (ball (0 : ℂ) 1)), ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt (F · w) (F' z w) z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw z hz
    have hden := (one_sub_norm_le_norm_one_sub_mul hw
      (ball_subset_closedBall (ball_subset_ball hr1.le hz))).2
    have hnum : HasDerivAt (fun u : ℂ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * u)
        (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * 1) z :=
      (hasDerivAt_id z).const_mul ((‖w‖ ^ 2 - 1 : ℝ) : ℂ)
    have hbase : HasDerivAt (fun u : ℂ ↦ 1 - w * u) (-(w * 1)) z :=
      ((hasDerivAt_id z).const_mul w).const_sub (1 : ℂ)
    have hden_d := hbase.fun_pow 2
    have hq := hnum.fun_div hden_d (pow_ne_zero 2 hden)
    have hq' : HasDerivAt (fun u : ℂ ↦ corollary1Kernel w u)
        ((((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * (1 + w * z)) / (1 - w * z) ^ 3) z := by
      refine hq.congr_deriv ?_
      field_simp [hden]
      ring
    exact hq'.const_mul (K w)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds hz₀r)
    hF_meas hF_int hF'_meas h_bound (hK_norm_int.const_mul _) h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma continuousOn_corollary1WitnessFun {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    ContinuousOn (corollary1WitnessFun K μ) (closedBall (0 : ℂ) 1) := by
  obtain ⟨hK_meas, hnorm_int⟩ := aestronglyMeasurable_kernel_of_integrable hp0 hK_int
  refine continuousOn_of_dominated (bound := fun w ↦ 2 * (‖K w‖ / (1 - ‖w‖) ^ (1 / p)))
    ?_ ?_ (hnorm_int.const_mul 2) ?_
  · intro z hz
    have hcont : ContinuousOn (fun w ↦ corollary1Kernel w z) (ball (0 : ℂ) 1) := by
      intro w hw
      refine ContinuousAt.continuousWithinAt ?_
      have hden := (one_sub_norm_le_norm_one_sub_mul hw hz).2
      dsimp only [corollary1Kernel]
      fun_prop (disch := simp [hden])
    exact hK_meas.mul (hcont.aestronglyMeasurable measurableSet_ball)
  · intro z hz
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact norm_mul_le_rpow_of_le_pow hw (by norm_num) (j := 1)
      (by simpa using (one_le_div hp0).mpr hp1.le)
      (by rw [pow_one]; exact norm_corollary1Kernel_le hw hz)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hcont : ContinuousOn (fun z ↦ corollary1Kernel w z) (closedBall (0 : ℂ) 1) := by
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      have hden := (one_sub_norm_le_norm_one_sub_mul hw hz).2
      dsimp only [corollary1Kernel]
      fun_prop (disch := simp [hden])
    exact continuousOn_const.mul hcont

/-! ### Boundary smoothness: `ContDiff`, Zygmund, and Hölder regularity -/

private noncomputable def bdryAtom (a b : ℕ) (w : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) /
    (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ b

private lemma one_sub_mul_exp_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    1 - w * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  (one_sub_norm_le_norm_one_sub_mul hw
    (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])).2

private lemma contDiff_bdryAtom (a b : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContDiff ℝ ⊤ (bdryAtom a b w) := by
  have hnum : ContDiff ℝ ⊤ (fun θ : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (𝕜 := ℝ)).mul Complex.ofRealCLM.contDiff)
  have hexp : ContDiff ℝ ⊤ (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (𝕜 := ℝ)).mul Complex.ofRealCLM.contDiff)
  have hden : ContDiff ℝ ⊤
      (fun θ : ℝ ↦ (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ b) :=
    ((contDiff_const (𝕜 := ℝ)).sub ((contDiff_const (𝕜 := ℝ)).mul hexp)).pow b
  have hinv := hden.inv fun θ ↦ pow_ne_zero b (one_sub_mul_exp_ne_zero hw θ)
  exact contDiff_iff_contDiffAt.mpr fun θ ↦
    (hnum.mul hinv).contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      div_eq_mul_inv _ _)

private lemma hasDerivAt_bdryAtom (a b : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    HasDerivAt (bdryAtom a b w)
      ((Complex.I * (a : ℂ)) * bdryAtom a b w θ +
        (Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w θ) θ := by
  have hθ : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
  have hu : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * (Complex.I * (a : ℂ) * 1)) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (a : ℂ) * (t : ℂ))
        (Complex.I * (a : ℂ) * 1) θ := hθ.const_mul (Complex.I * (a : ℂ))
    simpa [mul_assoc] using hlin.cexp
  have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)) θ :=
    (hθ.const_mul Complex.I).cexp
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - w * Complex.exp (Complex.I * (t : ℂ)))
      (-(w * (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)))) θ :=
    (he.const_mul w).const_sub (1 : ℂ)
  have hgb := hg.fun_pow b
  have hden_ne := one_sub_mul_exp_ne_zero hw θ
  have hdiv := hu.fun_div hgb (pow_ne_zero b hden_ne)
  refine hdiv.congr_deriv ?_
  simp only [bdryAtom, Nat.cast_add, Nat.cast_one]
  have hexp_succ : Complex.exp (Complex.I * ((a : ℂ) + 1) * (θ : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rcases b with _ | b
  · simp [pow_zero]; ring
  · rw [Nat.succ_sub_one, hexp_succ]
    have hp1 : (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ (b + 1) ≠ 0 := pow_ne_zero _ hden_ne
    have hp2 : (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ (b + 2) ≠ 0 := pow_ne_zero _ hden_ne
    field_simp [hp1, hp2]; ring

private lemma iteratedDeriv_bdryAtom_succ (k a b : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (θ : ℝ) :
    iteratedDeriv (k + 1) (bdryAtom a b w) θ =
      (Complex.I * (a : ℂ)) * iteratedDeriv k (bdryAtom a b w) θ +
        (Complex.I * (b : ℂ) * w) * iteratedDeriv k (bdryAtom (a + 1) (b + 1) w) θ := by
  rw [iteratedDeriv_succ']
  have hderiv : deriv (bdryAtom a b w) =
      fun t : ℝ ↦ (Complex.I * (a : ℂ)) * bdryAtom a b w t +
        (Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w t :=
    funext fun t ↦ (hasDerivAt_bdryAtom a b hw t).deriv
  rw [hderiv]
  have h1 : ContDiffAt ℝ k (fun t ↦ (Complex.I * (a : ℂ)) * bdryAtom a b w t) θ :=
    ((contDiff_const (𝕜 := ℝ)).mul ((contDiff_bdryAtom a b hw).of_le le_top)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun t ↦ (Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w t) θ :=
    ((contDiff_const (𝕜 := ℝ)).mul ((contDiff_bdryAtom (a + 1) (b + 1) hw).of_le le_top)).contDiffAt
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private lemma exists_bound_iteratedDeriv_bdryAtom (k a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ θ : ℝ,
      ‖iteratedDeriv k (bdryAtom a b w) θ‖ ≤ C / (1 - ‖w‖) ^ (b + k) := by
  induction k generalizing a b with
  | zero =>
    refine ⟨1, zero_le_one, fun w hw θ ↦ ?_⟩
    rw [iteratedDeriv_zero, bdryAtom, norm_div, norm_pow, add_zero]
    have hnum : ‖Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))‖ = 1 := by
      have harg : Complex.I * (a : ℂ) * (θ : ℂ) = Complex.I * (((a : ℝ) * θ : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    have hden_ge := (one_sub_norm_le_norm_one_sub_mul hw
      (z := Complex.exp (Complex.I * (θ : ℂ)))
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])).1
    have hw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    rw [hnum]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hw_pos b)
      (pow_le_pow_left₀ hw_pos.le hden_ge b)
  | succ k ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih a b
    obtain ⟨C₂, hC₂0, hC₂⟩ := ih (a + 1) (b + 1)
    refine ⟨(a : ℝ) * C₁ + (b : ℝ) * C₂, by positivity, fun w hw θ ↦ ?_⟩
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_norm
    have hw_le1 : 1 - ‖w‖ ≤ 1 := sub_le_self 1 (norm_nonneg w)
    rw [iteratedDeriv_bdryAtom_succ k a b hw θ]
    have hpow : (1 - ‖w‖) ^ (b + (k + 1)) ≤ (1 - ‖w‖) ^ (b + k) := by
      rw [show b + (k + 1) = (b + k) + 1 by ring, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hw_pos.le _) hw_le1
    have hstep1 : ‖(Complex.I * (a : ℂ)) * iteratedDeriv k (bdryAtom a b w) θ‖ ≤
        ((a : ℝ) * C₁) / (1 - ‖w‖) ^ (b + (k + 1)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
      calc
        (a : ℝ) * ‖iteratedDeriv k (bdryAtom a b w) θ‖
          ≤ (a : ℝ) * (C₁ / (1 - ‖w‖) ^ (b + k)) :=
              mul_le_mul_of_nonneg_left (hC₁ w hw θ) (Nat.cast_nonneg a)
        _ ≤ (a : ℝ) * (C₁ / (1 - ‖w‖) ^ (b + (k + 1))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC₁0 (pow_pos hw_pos _) hpow)
                (Nat.cast_nonneg a)
        _ = ((a : ℝ) * C₁) / (1 - ‖w‖) ^ (b + (k + 1)) := by ring
    have hstep2 : ‖(Complex.I * (b : ℂ) * w) * iteratedDeriv k (bdryAtom (a + 1) (b + 1) w) θ‖ ≤
        ((b : ℝ) * C₂) / (1 - ‖w‖) ^ (b + (k + 1)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
      have hbd : ‖iteratedDeriv k (bdryAtom (a + 1) (b + 1) w) θ‖ ≤
          C₂ / (1 - ‖w‖) ^ (b + (k + 1)) := by
        simpa [add_assoc, add_left_comm, add_comm] using hC₂ w hw θ
      calc
        (b : ℝ) * ‖w‖ * ‖iteratedDeriv k (bdryAtom (a + 1) (b + 1) w) θ‖
          ≤ (b : ℝ) * (C₂ / (1 - ‖w‖) ^ (b + (k + 1))) :=
              mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg b) hw_norm.le) hbd
                (norm_nonneg _) (Nat.cast_nonneg b)
        _ = ((b : ℝ) * C₂) / (1 - ‖w‖) ^ (b + (k + 1)) := by ring
    calc
      ‖(Complex.I * (a : ℂ)) * iteratedDeriv k (bdryAtom a b w) θ +
          (Complex.I * (b : ℂ) * w) * iteratedDeriv k (bdryAtom (a + 1) (b + 1) w) θ‖
        ≤ ‖(Complex.I * (a : ℂ)) * iteratedDeriv k (bdryAtom a b w) θ‖ +
            ‖(Complex.I * (b : ℂ) * w) * iteratedDeriv k (bdryAtom (a + 1) (b + 1) w) θ‖ :=
              norm_add_le _ _
      _ ≤ ((a : ℝ) * C₁) / (1 - ‖w‖) ^ (b + (k + 1)) +
            ((b : ℝ) * C₂) / (1 - ‖w‖) ^ (b + (k + 1)) := add_le_add hstep1 hstep2
      _ = ((a : ℝ) * C₁ + (b : ℝ) * C₂) / (1 - ‖w‖) ^ (b + (k + 1)) := by ring

private lemma continuousOn_iteratedDeriv_bdryAtom (k a b : ℕ) (θ : ℝ) :
    ContinuousOn (fun w ↦ iteratedDeriv k (bdryAtom a b w) θ) (ball (0 : ℂ) 1) := by
  induction k generalizing a b with
  | zero =>
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    simp only [iteratedDeriv_zero]
    have hden : (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ b ≠ 0 :=
      pow_ne_zero b (one_sub_mul_exp_ne_zero hw θ)
    dsimp only [bdryAtom]
    fun_prop (disch := exact hden)
  | succ k ih =>
    refine ContinuousOn.congr ?_ fun w hw ↦ iteratedDeriv_bdryAtom_succ k a b hw θ
    exact (continuousOn_const.mul (ih a b)).add
      ((continuousOn_const.mul continuousOn_id).mul (ih (a + 1) (b + 1)))

private noncomputable def kernelBdry (w : ℂ) (θ : ℝ) : ℂ :=
  corollary1Kernel w (Complex.exp (Complex.I * (θ : ℂ)))

private lemma kernelBdry_eq_mul_bdryAtom (w : ℂ) (θ : ℝ) :
    kernelBdry w θ = ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ := by
  simp [kernelBdry, corollary1Kernel, bdryAtom, mul_div_assoc]

private lemma iteratedDeriv_kernelBdry_eq (k : ℕ) (w : ℂ) (θ : ℝ) :
    iteratedDeriv k (kernelBdry w) θ =
      ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * iteratedDeriv k (bdryAtom 1 2 w) θ := by
  have hfun : kernelBdry w = fun t : ℝ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w t :=
    funext (kernelBdry_eq_mul_bdryAtom w)
  rw [hfun, iteratedDeriv_const_mul_field]

private lemma contDiff_kernelBdry {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContDiff ℝ ⊤ (kernelBdry w) := by
  have hfun : kernelBdry w = fun t : ℝ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w t :=
    funext (kernelBdry_eq_mul_bdryAtom w)
  rw [hfun]
  exact (contDiff_const (𝕜 := ℝ)).mul (contDiff_bdryAtom 1 2 hw)

private lemma exists_bound_iteratedDeriv_kernelBdry (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ θ : ℝ,
      ‖iteratedDeriv k (kernelBdry w) θ‖ ≤ C / (1 - ‖w‖) ^ (k + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_bdryAtom k 1 2
  refine ⟨2 * C, by positivity, fun w hw θ ↦ ?_⟩
  have hw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  rw [iteratedDeriv_kernelBdry_eq, norm_mul]
  calc
    ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ * ‖iteratedDeriv k (bdryAtom 1 2 w) θ‖
      ≤ (2 * (1 - ‖w‖)) * (C / (1 - ‖w‖) ^ (2 + k)) :=
          mul_le_mul (norm_ofReal_norm_sq_sub_one_le hw) (hC w hw θ) (norm_nonneg _)
            (by positivity)
    _ = (2 * C) / (1 - ‖w‖) ^ (k + 1) := by
          rw [show 2 + k = (k + 1) + 1 by ring, pow_succ]
          field_simp [hw_pos.ne']

private lemma continuousOn_iteratedDeriv_kernelBdry (k : ℕ) (θ : ℝ) :
    ContinuousOn (fun w ↦ iteratedDeriv k (kernelBdry w) θ) (ball (0 : ℂ) 1) := by
  have hfun : (fun w ↦ iteratedDeriv k (kernelBdry w) θ) =
      fun w ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * iteratedDeriv k (bdryAtom 1 2 w) θ :=
    funext fun w ↦ iteratedDeriv_kernelBdry_eq k w θ
  rw [hfun]
  have hcoef : Continuous (fun w : ℂ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_norm.pow 2).sub continuous_const)
  exact hcoef.continuousOn.mul (continuousOn_iteratedDeriv_bdryAtom k 1 2 θ)

private lemma contDiff_and_iteratedDeriv_bdry {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (k : ℕ) (hk : (k : ℝ) + 1 ≤ 1 / p) :
    ContDiff ℝ k (fun θ : ℝ ↦ corollary1WitnessFun K μ (Complex.exp (Complex.I * (θ : ℂ)))) ∧
      ∀ θ : ℝ,
        iteratedDeriv k (fun t : ℝ ↦ corollary1WitnessFun K μ (Complex.exp (Complex.I * (t : ℂ))))
          θ = ∫ w in ball (0 : ℂ) 1, K w * iteratedDeriv k (kernelBdry w) θ ∂μ := by
  let bdry : ℝ → ℂ := fun θ : ℝ ↦ corollary1WitnessFun K μ (Complex.exp (Complex.I * (θ : ℂ)))
  obtain ⟨hK_meas, hnorm_int⟩ := aestronglyMeasurable_kernel_of_integrable hp0 hK_int
  induction k with
  | zero =>
    have hcont_bdry : Continuous bdry :=
      (continuousOn_corollary1WitnessFun hp0 hp1 hK_int).comp_continuous
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        fun θ ↦ by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
    refine ⟨contDiff_zero.mpr hcont_bdry, fun θ ↦ ?_⟩
    simp only [iteratedDeriv_zero, kernelBdry, corollary1WitnessFun_apply, corollary1Kernel]
  | succ k ih =>
    push_cast at hk
    obtain ⟨hCk, hIDk⟩ := ih (by linarith)
    obtain ⟨Ck, hCk0, hCk_bd⟩ := exists_bound_iteratedDeriv_kernelBdry k
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_kernelBdry (k + 1)
    let F : ℝ → ℂ → ℂ := fun t w ↦ K w * iteratedDeriv k (kernelBdry w) t
    let F' : ℝ → ℂ → ℂ := fun t w ↦ K w * iteratedDeriv (k + 1) (kernelBdry w) t
    let bound : ℂ → ℝ := fun w ↦ C * (‖K w‖ / (1 - ‖w‖) ^ (1 / p))
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (μ.restrict (ball (0 : ℂ) 1)) :=
      fun t ↦ hK_meas.mul
        ((continuousOn_iteratedDeriv_kernelBdry k t).aestronglyMeasurable measurableSet_ball)
    have hF'_meas : ∀ t : ℝ, AEStronglyMeasurable (F' t) (μ.restrict (ball (0 : ℂ) 1)) :=
      fun t ↦ hK_meas.mul
        ((continuousOn_iteratedDeriv_kernelBdry (k + 1) t).aestronglyMeasurable measurableSet_ball)
    have hF'_bound : ∀ᵐ w ∂(μ.restrict (ball (0 : ℂ) 1)), ∀ t : ℝ, ‖F' t w‖ ≤ bound w := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw t
      exact norm_mul_le_rpow_of_le_pow hw hC0 (j := k + 2) (by push_cast; linarith) (hC w hw t)
    have hbound_int : Integrable bound (μ.restrict (ball (0 : ℂ) 1)) := hnorm_int.const_mul C
    have hderiv_all : ∀ θ : ℝ,
        HasDerivAt (iteratedDeriv k bdry) (∫ w in ball (0 : ℂ) 1, F' θ w ∂μ) θ := by
      intro θ
      have hF_int : Integrable (F θ) (μ.restrict (ball (0 : ℂ) 1)) :=
        integrableOn_norm_kernel_le hp0 hK_int (C := Ck) hCk0 (j := k + 1) (by push_cast; linarith)
          ((continuousOn_iteratedDeriv_kernelBdry k θ).aestronglyMeasurable measurableSet_ball)
          fun w hw ↦ hCk_bd w hw θ
      have h_diff : ∀ᵐ w ∂(μ.restrict (ball (0 : ℂ) 1)), ∀ t ∈ univ,
          HasDerivAt (F · w) (F' t w) t := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw t _
        have hcd : ContDiff ℝ (k + 1 : ℕ) (kernelBdry w) :=
          (contDiff_kernelBdry hw).of_le le_top
        have hd : HasDerivAt (iteratedDeriv k (kernelBdry w))
            (iteratedDeriv (k + 1) (kernelBdry w) t) t := by
          rw [iteratedDeriv_succ]
          exact (hcd.differentiable_iteratedDeriv k
            (by exact_mod_cast Nat.lt_succ_self k) t).hasDerivAt
        exact hd.const_mul (K w)
      have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) Filter.univ_mem
        (Filter.Eventually.of_forall hF_meas) hF_int (hF'_meas θ)
        (hF'_bound.mono fun w hw t _ ↦ hw t) hbound_int h_diff).2
      have hIDk_fun : iteratedDeriv k bdry = fun t ↦ ∫ w in ball (0 : ℂ) 1, F t w ∂μ :=
        funext hIDk
      rwa [hIDk_fun]
    have hIDk1 : ∀ θ : ℝ,
        iteratedDeriv (k + 1) bdry θ = ∫ w in ball (0 : ℂ) 1, F' θ w ∂μ := fun θ ↦ by
      rw [iteratedDeriv_succ]
      exact (hderiv_all θ).deriv
    have hcont_deriv : Continuous (deriv (iteratedDeriv k bdry)) := by
      rw [show deriv (iteratedDeriv k bdry) = fun θ : ℝ ↦ ∫ w in ball (0 : ℂ) 1, F' θ w ∂μ from
        funext fun θ ↦ (hderiv_all θ).deriv]
      refine continuous_of_dominated hF'_meas (fun θ ↦ hF'_bound.mono fun w hw ↦ hw θ)
        hbound_int ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      exact continuous_const.mul (((contDiff_kernelBdry hw).of_le le_top).continuous_iteratedDeriv
        (k + 1) le_rfl)
    exact ⟨contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mpr
      ⟨hCk, contDiff_one_iff_deriv.mpr ⟨fun θ ↦ (hderiv_all θ).differentiableAt, hcont_deriv⟩⟩,
      hIDk1⟩

private lemma witnessFun_mem_diskDualLipschitzClass {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    corollary1WitnessFun K μ ∈ diskDualLipschitzClass p := by
  refine ⟨differentiableOn_corollary1WitnessFun hp0 hp1 hK_int,
    continuousOn_corollary1WitnessFun hp0 hp1 hK_int, ?_⟩
  dsimp only
  let m : ℕ := Int.toNat ⌊1 / p⌋
  let bdry : ℝ → ℂ :=
    fun θ : ℝ ↦ corollary1WitnessFun K μ (Complex.exp (Complex.I * (θ : ℂ)))
  have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hm_coe : (m : ℤ) = ⌊1 / p⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  have hm_le : (m : ℝ) ≤ 1 / p := by exact_mod_cast (hm_coe ▸ Int.floor_le (1 / p))
  have hm_lt : 1 / p < (m : ℝ) + 1 := by exact_mod_cast (hm_coe ▸ Int.lt_floor_add_one (1 / p))
  have hm_ge_one : 1 ≤ m := by
    have h1z : (1 : ℤ) ≤ ⌊1 / p⌋ := Int.le_floor.mpr (by exact_mod_cast h1p.le)
    omega
  have hm1_le : ((m - 1 : ℕ) : ℝ) + 1 ≤ 1 / p := by
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm_ge_one
    linarith
  obtain ⟨hCm1, hIDm1⟩ := contDiff_and_iteratedDeriv_bdry hp0 hp1 hK_int (m - 1) hm1_le
  obtain ⟨hK_meas, hnorm_int⟩ := aestronglyMeasurable_kernel_of_integrable hp0 hK_int
  obtain ⟨Cm1, hCm1_0, hCm1_bd⟩ := exists_bound_iteratedDeriv_kernelBdry (m - 1)
  split_ifs with hcase
  · have hm2 : 2 ≤ m := hcase.2
    have hm2_wt : ((m - 2 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) - 2 := by
      change (((m - 2 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) - ((2 : ℕ∞) : WithTop ℕ∞)
      rw [ENat.natCast_sub, WithTop.coe_sub]
      rfl
    have hC_m2_nat : ContDiff ℝ (m - 2 : ℕ) bdry :=
      hCm1.of_le (by exact_mod_cast (by omega : m - 2 ≤ m - 1))
    have hC_m2 : ContDiff ℝ ((m : WithTop ℕ∞) - 2) bdry := hm2_wt ▸ hC_m2_nat
    have hdiff_m2 : Differentiable ℝ (iteratedDeriv (m - 2) bdry) := by
      have hsucc : m - 2 + 1 = m - 1 := by omega
      have hC1 : ContDiff ℝ ((m - 2 + 1 : ℕ) : WithTop ℕ∞) bdry := by rwa [hsucc]
      exact hC1.differentiable_iteratedDeriv (m - 2) (by exact_mod_cast Nat.lt_succ_self (m - 2))
    let M : ℝ := Cm1 * ∫ w in ball (0 : ℂ) 1, ‖K w‖ / (1 - ‖w‖) ^ (1 / p) ∂μ
    have hM0 : 0 ≤ M :=
      mul_nonneg hCm1_0 (setIntegral_nonneg measurableSet_ball fun w hw ↦
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_pos.mpr (mem_ball_zero_iff.mp hw)).le _))
    have hderiv_bd : ∀ θ : ℝ, ‖deriv (iteratedDeriv (m - 2) bdry) θ‖ ≤ M := by
      intro θ
      have hsucc : m - 2 + 1 = m - 1 := by omega
      rw [← iteratedDeriv_succ, hsucc, hIDm1 θ]
      have hint_bd : IntegrableOn (fun w ↦ K w * iteratedDeriv (m - 1) (kernelBdry w) θ)
          (ball (0 : ℂ) 1) μ :=
        integrableOn_norm_kernel_le hp0 hK_int (C := Cm1) hCm1_0 (j := m) hm_le
          ((continuousOn_iteratedDeriv_kernelBdry (m - 1) θ).aestronglyMeasurable
            measurableSet_ball)
          fun w hw ↦ by simpa [Nat.sub_add_cancel hm_ge_one] using hCm1_bd w hw θ
      calc
        ‖∫ w in ball (0 : ℂ) 1, K w * iteratedDeriv (m - 1) (kernelBdry w) θ ∂μ‖
          ≤ ∫ w in ball (0 : ℂ) 1, ‖K w * iteratedDeriv (m - 1) (kernelBdry w) θ‖ ∂μ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ w in ball (0 : ℂ) 1, Cm1 * (‖K w‖ / (1 - ‖w‖) ^ (1 / p)) ∂μ := by
              refine setIntegral_mono_on hint_bd.norm (hnorm_int.const_mul Cm1)
                measurableSet_ball fun w hw ↦ ?_
              exact norm_mul_le_rpow_of_le_pow hw hCm1_0 (j := m) hm_le
                (by simpa [Nat.sub_add_cancel hm_ge_one] using hCm1_bd w hw θ)
        _ = M := integral_const_mul Cm1 _
    refine ⟨hC_m2, hC_m2_nat.continuous_iteratedDeriv (m - 2) le_rfl, 2 * M + 1, ?_⟩
    intro x h hh
    have hlip : ∀ y z : ℝ, ‖iteratedDeriv (m - 2) bdry y - iteratedDeriv (m - 2) bdry z‖ ≤
        M * |y - z| := fun y z ↦ by
      simpa [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff_m2 t)
          (fun t _ ↦ hderiv_bd t) (mem_univ z) (mem_univ y)
    have h1 := hlip (x + h) x
    have h2 := hlip (x - h) x
    rw [show x + h - x = h by ring, abs_of_pos hh] at h1
    rw [show x - h - x = -h by ring, abs_neg, abs_of_pos hh] at h2
    rw [show iteratedDeriv (m - 2) bdry (x + h) - 2 * iteratedDeriv (m - 2) bdry x +
        iteratedDeriv (m - 2) bdry (x - h) =
        (iteratedDeriv (m - 2) bdry (x + h) - iteratedDeriv (m - 2) bdry x) +
          (iteratedDeriv (m - 2) bdry (x - h) - iteratedDeriv (m - 2) bdry x) by ring]
    calc
      ‖(iteratedDeriv (m - 2) bdry (x + h) - iteratedDeriv (m - 2) bdry x) +
          (iteratedDeriv (m - 2) bdry (x - h) - iteratedDeriv (m - 2) bdry x)‖
        ≤ ‖iteratedDeriv (m - 2) bdry (x + h) - iteratedDeriv (m - 2) bdry x‖ +
            ‖iteratedDeriv (m - 2) bdry (x - h) - iteratedDeriv (m - 2) bdry x‖ :=
          norm_add_le _ _
      _ ≤ 2 * M * h := by linarith
      _ < (2 * M + 1) * h := by linarith
  · have hneq : 1 / p ≠ (m : ℝ) := by
      intro heq
      have hlt2 : m < 2 := by
        by_contra hge
        exact hcase ⟨heq, le_of_not_gt hge⟩
      have hm1 : m = 1 := by omega
      rw [hm1, Nat.cast_one] at heq
      linarith
    set α : ℝ := 1 / p - (m : ℝ)
    have hα0 : 0 < α := sub_pos.mpr (lt_of_le_of_ne hm_le hneq.symm)
    have hα1 : α < 1 := by linarith
    obtain ⟨Cm, hCm_0, hCm_bd⟩ := exists_bound_iteratedDeriv_kernelBdry m
    let M₀ : ℝ := max (2 * Cm1) Cm
    let M : ℝ := M₀ * ∫ w in ball (0 : ℂ) 1, ‖K w‖ / (1 - ‖w‖) ^ (1 / p) ∂μ
    have hm1_wt : ((m - 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) - 1 := by
      change (((m - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞)
      rw [ENat.natCast_sub, WithTop.coe_sub]
      rfl
    refine ⟨hm1_wt ▸ hCm1, M,
      mul_nonneg (le_max_of_le_right hCm_0)
        (setIntegral_nonneg measurableSet_ball fun w hw ↦
          div_nonneg (norm_nonneg _)
            (Real.rpow_nonneg (sub_pos.mpr (mem_ball_zero_iff.mp hw)).le _)), fun x y ↦ ?_⟩
    have hint_xy : ∀ t : ℝ, IntegrableOn (fun w ↦ K w * iteratedDeriv (m - 1) (kernelBdry w) t)
        (ball (0 : ℂ) 1) μ := fun t ↦
      integrableOn_norm_kernel_le hp0 hK_int (C := Cm1) hCm1_0 (j := m) hm_le
        ((continuousOn_iteratedDeriv_kernelBdry (m - 1) t).aestronglyMeasurable
          measurableSet_ball)
        fun w hw ↦ by simpa [Nat.sub_add_cancel hm_ge_one] using hCm1_bd w hw t
    have hsub_eq : iteratedDeriv (m - 1) bdry x - iteratedDeriv (m - 1) bdry y =
        ∫ w in ball (0 : ℂ) 1, K w * (iteratedDeriv (m - 1) (kernelBdry w) x -
          iteratedDeriv (m - 1) (kernelBdry w) y) ∂μ := by
      rw [hIDm1 x, hIDm1 y, ← integral_sub (hint_xy x) (hint_xy y)]
      refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ by ring
    have hpt_bd : ∀ w ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv (m - 1) (kernelBdry w) x - iteratedDeriv (m - 1) (kernelBdry w) y‖ ≤
          M₀ * |x - y| ^ α / (1 - ‖w‖) ^ (1 / p) := by
      intro w hw
      set δ : ℝ := 1 - ‖w‖
      have hδ : 0 < δ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
      have h1p_split : δ ^ (1 / p) = δ ^ m * δ ^ α := by
        rw [← Real.rpow_natCast δ m, ← Real.rpow_add hδ]; congr 1; ring
      by_cases hle : |x - y| ≤ δ
      · have hdiff_w : ∀ t : ℝ, DifferentiableAt ℝ (iteratedDeriv (m - 1) (kernelBdry w)) t :=
          fun t ↦ (contDiff_kernelBdry hw).differentiable_iteratedDeriv (m - 1)
            (WithTop.coe_lt_top _) t
        have hmvt :
            ‖iteratedDeriv (m - 1) (kernelBdry w) x - iteratedDeriv (m - 1) (kernelBdry w) y‖ ≤
              (Cm / δ ^ (m + 1)) * |x - y| := by
          simpa [Real.norm_eq_abs] using
            convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff_w t)
              (fun t _ ↦ by
                rw [← iteratedDeriv_succ, Nat.sub_add_cancel hm_ge_one]
                exact hCm_bd w hw t)
              (mem_univ y) (mem_univ x)
        have hratio : |x - y| / δ ≤ |x - y| ^ α / δ ^ α := by
          by_cases hxy0 : |x - y| = 0
          · simp only [hxy0, zero_div, Real.zero_rpow hα0.ne', le_refl]
          · have hxy_pos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hxy0)
            simpa [Real.rpow_one, Real.div_rpow hxy_pos.le hδ.le] using
              Real.rpow_le_rpow_of_exponent_ge (div_pos hxy_pos hδ) ((div_le_one hδ).mpr hle) hα1.le
        calc
          ‖iteratedDeriv (m - 1) (kernelBdry w) x - iteratedDeriv (m - 1) (kernelBdry w) y‖
            ≤ (Cm / δ ^ (m + 1)) * |x - y| := hmvt
          _ = (Cm / δ ^ m) * (|x - y| / δ) := by rw [pow_succ]; ring
          _ ≤ (Cm / δ ^ m) * (|x - y| ^ α / δ ^ α) :=
                mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = Cm * |x - y| ^ α / δ ^ (1 / p) := by rw [h1p_split]; ring
          _ ≤ M₀ * |x - y| ^ α / δ ^ (1 / p) := by gcongr; exact le_max_right _ _
      · have hx_bd := hCm1_bd w hw x
        have hy_bd := hCm1_bd w hw y
        rw [Nat.sub_add_cancel hm_ge_one] at hx_bd hy_bd
        change ‖iteratedDeriv (m - 1) (kernelBdry w) x‖ ≤ Cm1 / δ ^ m at hx_bd
        change ‖iteratedDeriv (m - 1) (kernelBdry w) y‖ ≤ Cm1 / δ ^ m at hy_bd
        have htri :
            ‖iteratedDeriv (m - 1) (kernelBdry w) x - iteratedDeriv (m - 1) (kernelBdry w) y‖ ≤
              (2 * Cm1) / δ ^ m :=
          calc
            ‖iteratedDeriv (m - 1) (kernelBdry w) x - iteratedDeriv (m - 1) (kernelBdry w) y‖
              ≤ ‖iteratedDeriv (m - 1) (kernelBdry w) x‖ +
                  ‖iteratedDeriv (m - 1) (kernelBdry w) y‖ := norm_sub_le _ _
            _ ≤ Cm1 / δ ^ m + Cm1 / δ ^ m := add_le_add hx_bd hy_bd
            _ = (2 * Cm1) / δ ^ m := by ring
        have hδ_le : δ ^ α ≤ |x - y| ^ α :=
          Real.rpow_le_rpow hδ.le (lt_of_not_ge hle).le hα0.le
        calc
          ‖iteratedDeriv (m - 1) (kernelBdry w) x - iteratedDeriv (m - 1) (kernelBdry w) y‖
            ≤ (2 * Cm1) / δ ^ m := htri
          _ = (2 * Cm1) * δ ^ α / δ ^ (1 / p) := by
                rw [h1p_split]
                have hδα : δ ^ α ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
                field_simp [hδα]
          _ ≤ M₀ * |x - y| ^ α / δ ^ (1 / p) := by gcongr; exact le_max_left _ _
    rw [hsub_eq]
    have hdiff_int : IntegrableOn (fun w ↦ K w * (iteratedDeriv (m - 1) (kernelBdry w) x -
        iteratedDeriv (m - 1) (kernelBdry w) y)) (ball (0 : ℂ) 1) μ :=
      ((hint_xy x).sub (hint_xy y)).congr_fun (fun w _ ↦ by dsimp; ring) measurableSet_ball
    calc
      ‖∫ w in ball (0 : ℂ) 1, K w * (iteratedDeriv (m - 1) (kernelBdry w) x -
          iteratedDeriv (m - 1) (kernelBdry w) y) ∂μ‖
        ≤ ∫ w in ball (0 : ℂ) 1, ‖K w * (iteratedDeriv (m - 1) (kernelBdry w) x -
            iteratedDeriv (m - 1) (kernelBdry w) y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ w in ball (0 : ℂ) 1, (M₀ * |x - y| ^ α) * (‖K w‖ / (1 - ‖w‖) ^ (1 / p)) ∂μ := by
            refine setIntegral_mono_on hdiff_int.norm (hnorm_int.const_mul (M₀ * |x - y| ^ α))
              measurableSet_ball fun w hw ↦ ?_
            rw [norm_mul]
            calc
              ‖K w‖ * ‖iteratedDeriv (m - 1) (kernelBdry w) x -
                  iteratedDeriv (m - 1) (kernelBdry w) y‖
                ≤ ‖K w‖ * (M₀ * |x - y| ^ α / (1 - ‖w‖) ^ (1 / p)) :=
                    mul_le_mul_of_nonneg_left (hpt_bd w hw) (norm_nonneg _)
              _ = (M₀ * |x - y| ^ α) * (‖K w‖ / (1 - ‖w‖) ^ (1 / p)) := by ring
      _ = M * |x - y| ^ α := by rw [integral_const_mul]; dsimp [M]; ring

/-! ### Fourier coefficients of the kernel and proof of Corollary 1 -/

private lemma hasSum_corollary1Kernel {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasSum
      (fun k : ℕ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) * w ^ k) * z ^ (k + 1))
      (corollary1Kernel w z) := by
  have hu_norm : ‖w * z‖ < 1 := by
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul]
    calc
      ‖w‖ * ‖z‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg w)
      _ < 1 := by linarith
  have hgeom_norm : Summable (fun k : ℕ ↦ ‖(w * z) ^ k‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hu_norm
  have hprod : ((1 - w * z) ^ 2)⁻¹ = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (w * z) ^ k := by
    rw [sq, mul_inv, ← tsum_geometric_of_norm_lt_one hu_norm,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgeom_norm hgeom_norm]
    refine tsum_congr fun k ↦ ?_
    have hanti : ∑ kl ∈ Finset.antidiagonal k, (w * z) ^ kl.1 * (w * z) ^ kl.2 =
        ∑ _kl ∈ Finset.antidiagonal k, (w * z) ^ k :=
      Finset.sum_congr rfl fun kl hkl ↦ by rw [← pow_add, Finset.mem_antidiagonal.mp hkl]
    rw [hanti, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  have hs_summable : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * (w * z) ^ k) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℂ) * (w * z) ^ k) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 hu_norm).congr fun k ↦ by simp
    simpa [Nat.cast_add, Nat.cast_one, add_mul] using
      h1.add (summable_geometric_of_norm_lt_one hu_norm)
  have hbase : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * (w * z) ^ k) (((1 - w * z) ^ 2)⁻¹) := by
    rw [hprod]; exact hs_summable.hasSum
  convert hbase.mul_left (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z) using 1
  · ext k; rw [mul_pow]; ring
  · rw [corollary1Kernel, div_eq_mul_inv]

private lemma diskFourierCoeff_corollary1Kernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (n : ℕ) :
    diskFourierCoeff (corollary1Kernel w) n =
      (n : ℂ) * w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) := by
  let a : ℕ → ℂ := fun k ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) * w ^ k
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
      (a k * (Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1))
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ 2 * (((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k)
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hbound_sum : Summable (fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k)) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * ‖w‖ ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by simpa [Real.norm_of_nonneg (norm_nonneg w)] using hw_norm)
    have h2 : Summable (fun k : ℕ ↦ ‖w‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg _) hw_norm
    simpa [Nat.cast_add, Nat.cast_one, add_mul] using (h1.add h2).mul_left 2
  have hF_meas : ∀ k : ℕ,
      AEStronglyMeasurable (F k) (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) :=
    fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ‖F k θ‖ ≤ bound k θ := by
    intro k
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have hpre : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ ≤ 2 :=
      (norm_ofReal_norm_sq_sub_one_le hw).trans (by linarith [norm_nonneg w])
    dsimp [F, a, bound]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, norm_exp_neg_I_mul_nat, one_mul,
      Complex.norm_natCast]
    calc
      ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ * ((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k
        ≤ 2 * ((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k := by gcongr
      _ = 2 * (((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k) := by ring
  have hF_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) →
      HasSum (fun k ↦ F k θ)
        (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          corollary1Kernel w (Complex.exp (Complex.I * (θ : ℂ)))) :=
    Filter.Eventually.of_forall fun θ _ ↦ (hasSum_corollary1Kernel hw
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])).mul_left _
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas
    hF_bound (Filter.Eventually.of_forall fun _ _ ↦ hbound_sum)
    (by dsimp [bound]; exact intervalIntegrable_const) hF_lim
  have hsum_coeff :
      HasSum (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ)
        (diskFourierCoeff (corollary1Kernel w) n) := by
    simpa [diskFourierCoeff_apply] using hsum_int.mul_left ((2 * Real.pi : ℂ)⁻¹)
  have hcoeff_eq : diskFourierCoeff (corollary1Kernel w) n =
      ∑' k : ℕ, if n = k + 1 then a k else 0 := by
    rw [← hsum_coeff.tsum_eq]
    exact tsum_congr fun k ↦ by
      simpa [F, diskFourierCoeff_apply] using diskFourierCoeff_const_mul_pow (a k) (k + 1) n
  rw [hcoeff_eq]
  rcases n with _ | n
  · have hzero : (fun k : ℕ ↦ if 0 = k + 1 then a k else 0) = fun _ ↦ 0 :=
      funext fun k ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k).symm
    rw [hzero, tsum_zero]
    simp only [Nat.cast_zero, zero_mul]
  · have hite : (fun k : ℕ ↦ if n + 1 = k + 1 then a k else 0) =
        fun k : ℕ ↦ if k = n then a k else 0 := by ext k; simp [eq_comm]
    rw [hite, tsum_ite_eq]
    dsimp [a]
    ring

private lemma diskFourierCoeff_corollary1WitnessFun {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (n : ℕ) :
    diskFourierCoeff (corollary1WitnessFun K μ) n =
      (n : ℂ) * ∫ w in ball (0 : ℂ) 1, K w * w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ∂μ := by
  let ν : Measure ℂ := μ.restrict (ball (0 : ℂ) 1)
  obtain ⟨t, ht_meas, ht_zero, ht_sf⟩ := hK_int.aefinStronglyMeasurable.exists_set_sigmaFinite
  have hK_zero_compl : K =ᵐ[ν.restrict tᶜ] 0 := by
    have hball : ∀ᵐ w ∂(ν.restrict tᶜ), w ∈ ball (0 : ℂ) 1 :=
      ae_restrict_of_ae (ae_restrict_mem measurableSet_ball)
    filter_upwards [ht_zero, hball] with w hw0 hwb
    have hne : (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hwb)) _).ne'
    simp only [Pi.zero_apply, div_eq_zero_iff, hne, or_false] at hw0
    exact hw0
  let m₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let m₂ : Measure ℂ := ν.restrict t
  have : SigmaFinite m₂ := ht_sf
  have : IsFiniteMeasure m₁ := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hK_meas, hnorm_int⟩ := aestronglyMeasurable_kernel_of_integrable hp0 hK_int
  let G : ℝ → ℂ → ℂ := fun θ w ↦
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * (K w * kernelBdry w θ)
  have hG_prod_int : Integrable (Function.uncurry G) (m₁.prod m₂) := by
    have hG_meas : AEStronglyMeasurable (Function.uncurry G) (m₁.prod m₂) := by
      have hK_snd : AEStronglyMeasurable (fun q : ℝ × ℂ ↦ K q.2) (m₁.prod m₂) :=
        (hK_meas.mono_measure Measure.restrict_le_self).comp_snd
      have hker_m : Measurable (fun q : ℝ × ℂ ↦
          Complex.exp (-Complex.I * (n : ℂ) * (q.1 : ℂ)) * kernelBdry q.2 q.1) := by
        dsimp [kernelBdry, corollary1Kernel]; fun_prop
      rw [show Function.uncurry G = fun q : ℝ × ℂ ↦ K q.2 *
          (Complex.exp (-Complex.I * (n : ℂ) * (q.1 : ℂ)) * kernelBdry q.2 q.1) from
        funext fun ⟨θ, w⟩ ↦ by dsimp [Function.uncurry, G]; ring]
      exact hK_snd.mul hker_m.aestronglyMeasurable
    have hbound_int : Integrable (fun q : ℝ × ℂ ↦ 2 * (‖K q.2‖ / (1 - ‖q.2‖) ^ (1 / p)))
        (m₁.prod m₂) :=
      ((Integrable.mono_measure hnorm_int Measure.restrict_le_self :
        Integrable (fun w ↦ ‖K w‖ / (1 - ‖w‖) ^ (1 / p)) m₂).const_mul 2).comp_snd m₁
    refine hbound_int.mono' hG_meas ?_
    have hball_prod : ∀ᵐ q : ℝ × ℂ ∂(m₁.prod m₂), q.2 ∈ ball (0 : ℂ) 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_ball.preimage measurable_snd)]
      exact Filter.Eventually.of_forall fun _ ↦
        ae_restrict_of_ae (ae_restrict_mem measurableSet_ball)
    filter_upwards [hball_prod] with ⟨θ, w⟩ hw
    have hz : Complex.exp (Complex.I * (θ : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
    have hbd : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * kernelBdry w θ‖ ≤
        2 / (1 - ‖w‖) ^ 1 := by
      rw [norm_mul, norm_exp_neg_I_mul_nat, one_mul, pow_one]
      exact norm_corollary1Kernel_le hw hz
    have hle := norm_mul_le_rpow_of_le_pow (K := K) hw (by norm_num) (j := 1)
      (by simpa using (one_le_div hp0).mpr hp1.le) hbd
    simpa [Function.uncurry, G, norm_mul, mul_left_comm, mul_assoc] using hle
  have hinner_int : ∀ θ : ℝ, Integrable (G θ) ν := fun θ ↦ by
    have hm : AEStronglyMeasurable (fun w ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        kernelBdry w θ) ν :=
      ((continuousOn_iteratedDeriv_kernelBdry 0 θ).const_mul _).aestronglyMeasurable
        measurableSet_ball
    refine (integrableOn_norm_kernel_le hp0 hK_int (C := 2) (by norm_num) (j := 1)
      (by simpa using (one_le_div hp0).mpr hp1.le) hm fun w hw ↦ ?_).congr_fun
        (fun w _ ↦ by dsimp [G]; ring) measurableSet_ball
    rw [norm_mul, norm_exp_neg_I_mul_nat, one_mul, pow_one]
    exact norm_corollary1Kernel_le hw
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])
  have hswap_t : ∀ θ : ℝ, ∫ w, G θ w ∂ν = ∫ w, G θ w ∂m₂ := fun θ ↦ by
    rw [← integral_add_compl ht_meas (hinner_int θ),
      integral_eq_zero_of_ae (hK_zero_compl.mono fun w hw ↦ by simp [G, hw]), add_zero]
  have hrhs_int : Integrable (fun w ↦ K w * w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ)) ν := by
    have hcont : Continuous (fun w : ℂ ↦ w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ)) :=
      (continuous_id.pow (n - 1)).mul
        (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).sub continuous_const))
    refine (integrableOn_norm_kernel_le hp0 hK_int (C := 2) (by norm_num) (j := 0)
      (by simp only [Nat.cast_zero, one_div, inv_nonneg]; exact hp0.le)
      hcont.aestronglyMeasurable fun w hw ↦ ?_).congr_fun
        (fun w _ ↦ by ring) measurableSet_ball
    rw [pow_zero, div_one, norm_mul, norm_pow]
    have hpow_le : ‖w‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
    have hpre : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ ≤ 2 :=
      (norm_ofReal_norm_sq_sub_one_le hw).trans (by linarith [norm_nonneg w])
    linarith [mul_le_mul hpow_le hpre (norm_nonneg _) zero_le_one]
  have hrhs_swap_t :
      ∫ w, K w * w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ∂m₂ =
        ∫ w, K w * w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ∂ν := by
    rw [← integral_add_compl ht_meas hrhs_int,
      integral_eq_zero_of_ae (hK_zero_compl.mono fun w hw ↦ by simp [hw]), add_zero]
  rw [diskFourierCoeff_apply]
  have hint_pull :
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        corollary1WitnessFun K μ (Complex.exp (Complex.I * (θ : ℂ)))) =
        fun θ : ℝ ↦ ∫ w, G θ w ∂m₂ := by
    ext θ; rw [corollary1WitnessFun_apply, ← integral_const_mul, ← hswap_t θ]; rfl
  rw [hint_pull, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (2 * Real.pi : ℂ)⁻¹ * ∫ θ, ∫ w, G θ w ∂m₂ ∂m₁ = _
  rw [integral_integral_swap hG_prod_int]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hinner_eval : ∀ᵐ w ∂m₂,
      ∫ θ, G θ w ∂m₁ =
        (2 * Real.pi : ℂ) * (n : ℂ) * (K w * w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ)) := by
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_ball)] with w hw
    rw [show (fun θ : ℝ ↦ G θ w) = fun θ : ℝ ↦ K w * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        corollary1Kernel w (Complex.exp (Complex.I * (θ : ℂ)))) from
      funext fun θ ↦ by dsimp [G, kernelBdry]; ring, integral_const_mul]
    change K w * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          corollary1Kernel w (Complex.exp (Complex.I * (θ : ℂ))) = _
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hfc := diskFourierCoeff_corollary1Kernel hw n
    rw [diskFourierCoeff_apply] at hfc
    have hmul := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ) * z) hfc
    simp only [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at hmul
    rw [hmul]; ring
  rw [integral_congr_ae hinner_eval, integral_const_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ h2pi_ne, one_mul, hrhs_swap_t]

/-- Unconditional version of Corollary 1: for every $0 < p < 1$ and every $K$ with
$K(w) / (1 - |w|)^{1/p} \in L^1(\mu)$, the sequence
$c_n = n \int_{\mathbb{D}} K(w) w^{n-1} (|w|^2 - 1)\, d\mu(w)$ consists of the boundary Fourier
coefficients of `corollary1WitnessFun K μ` $\in \widetilde{\Lambda}_p$. -/
theorem corollary1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int :
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    ∃ h ∈ diskDualLipschitzClass p,
      ∀ n : ℕ,
        diskFourierCoeff h n =
          (n : ℂ) * ∫ w in ball (0 : ℂ) 1, K w * w ^ (n - 1) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ∂μ :=
  ⟨corollary1WitnessFun K μ, witnessFun_mem_diskDualLipschitzClass hp0 hp1 hK_int,
    diskFourierCoeff_corollary1WitnessFun hp0 hp1 hK_int⟩

end Papers.arxiv_2101_05227
