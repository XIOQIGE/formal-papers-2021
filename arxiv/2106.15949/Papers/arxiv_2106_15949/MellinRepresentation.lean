module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15949.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Mellin Representation in the Right Half-Plane

This module proves that any analytic function $g$ on the half-plane $\Re z > 1$ satisfying
$\sup_{\Re z > 1} |z|^2 |g(z)| < \infty$ admits a Mellin integral representation
$$g(s) = \int_1^\infty q(x)\, x^{-s}\, dx \qquad (\Re s > 1)$$
with a continuous function $q : \mathbb{R} \to \mathbb{C}$ vanishing at $+\infty$.

The proof uses only standard Lean axioms: vertical inverse Fourier integrals are shown to be
independent of $\Re s = \sigma > 1$ via Cauchy's theorem on rectangles, yielding a continuous
bounded kernel $p$ supported on $[0, \infty)$ whose damped translates invert the vertical
slices; passing to the $L^2$ boundary limit as $\sigma \downarrow 1$ via Plancherel's theorem,
Fatou's lemma, and the Riemann--Lebesgue lemma yields $p(y) \to 0$ as $y \to +\infty$.

## Main declarations

- `Papers.arxiv_2106_15949.exists_mellin_representation`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`):
  - Lines 133--142 (Lemma 2): `exists_mellin_representation`.

## Formalization notes

None.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real

namespace Papers.arxiv_2106_15949

section VerticalSlices

/-- Frequency-rescaled restriction of `g` to the vertical line `Re z = σ`. -/
private noncomputable def sliceG (g : ℂ → ℂ) (σ ω : ℝ) : ℂ :=
  g ((σ : ℂ) + ((2 * Real.pi * ω : ℝ) : ℂ) * I)

/-- Uniform `L¹ ∩ L²` dominator for vertical slices `sliceG g σ` with `σ > 1`. -/
private noncomputable def sliceDom (M ω : ℝ) : ℝ :=
  M * (1 + (2 * Real.pi * ω) ^ 2)⁻¹

/-- Inverse Fourier slice along `Re z = σ` shifted by `exp ((σ - 1) * y)`. -/
private noncomputable def pSlice (g : ℂ → ℂ) (σ y : ℝ) : ℂ :=
  Complex.exp (((σ - 1 : ℝ) : ℂ) * (y : ℂ)) * 𝓕⁻ (sliceG g σ) y

/-- Integrand `z ↦ g z * exp ((z - 1) * y)` used in vertical contour shifting. -/
private noncomputable def shiftIntegrand (g : ℂ → ℂ) (y : ℝ) (z : ℂ) : ℂ :=
  g z * Complex.exp ((z - 1) * (y : ℂ))

/-- Exponentially damped kernel `y ↦ exp (-(σ - 1) * y) • p y`. -/
private noncomputable def dampedP (p : ℝ → ℂ) (σ y : ℝ) : ℂ :=
  Real.exp (-(σ - 1) * y) • p y

/-- Boundary-approaching sequence `σn n = 1 + 1 / (n + 1)`. -/
private noncomputable def sigmaSeq (n : ℕ) : ℝ :=
  1 + 1 / ((n : ℝ) + 1)

private lemma nonneg_of_sq_norm_mul_le {g : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M) : 0 ≤ M :=
  le_trans (by positivity) (hM 2 (by rw [mem_rightHalfPlane_iff]; norm_num))

private lemma add_mul_I_mem_rightHalfPlane {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    (σ : ℂ) + (t : ℂ) * I ∈ rightHalfPlane 1 := by
  rw [mem_rightHalfPlane_iff]; simpa using hσ

private lemma norm_g_add_mul_I_le {g : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M / (σ ^ 2 + t ^ 2) := by
  have hz := hM ((σ : ℂ) + (t : ℂ) * I) (add_mul_I_mem_rightHalfPlane hσ t)
  have hsq : ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [le_div_iff₀' (by nlinarith : 0 < σ ^ 2 + t ^ 2)]
  rwa [hsq] at hz

private lemma norm_g_add_mul_I_le_inv_one_add_sq {g : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖g ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * (1 + t ^ 2)⁻¹ := by
  calc ‖g ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ M / (σ ^ 2 + t ^ 2) := norm_g_add_mul_I_le hM hσ t
    _ ≤ M / (1 + t ^ 2) :=
      div_le_div_of_nonneg_left (nonneg_of_sq_norm_mul_le hM) (by positivity) (by nlinarith)
    _ = M * (1 + t ^ 2)⁻¹ := div_eq_mul_inv M (1 + t ^ 2)

private lemma norm_sliceG_le_sliceDom {g : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (ω : ℝ) :
    ‖sliceG g σ ω‖ ≤ sliceDom M ω :=
  norm_g_add_mul_I_le_inv_one_add_sq hM hσ (2 * Real.pi * ω)

private lemma continuous_sliceG {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    {σ : ℝ} (hσ : 1 < σ) : Continuous (sliceG g σ) :=
  hg_an.continuousOn.comp_continuous (by fun_prop) (fun _ ↦ add_mul_I_mem_rightHalfPlane hσ _)

private lemma integrable_sliceDom (M : ℝ) : Integrable (sliceDom M) volume :=
  (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul M

private lemma memLp_two_sliceDom {M : ℝ} (hM0 : 0 ≤ M) : MemLp (sliceDom M) 2 volume := by
  have hcont : Continuous (sliceDom M) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ((integrable_sliceDom M).const_mul M).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnonneg : 0 ≤ sliceDom M ω := by unfold sliceDom; positivity
  have hle : sliceDom M ω ≤ M := by
    unfold sliceDom
    have hinv : (1 + (2 * Real.pi * ω) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnonneg, sq]
  exact mul_le_mul_of_nonneg_right hle hnonneg

private lemma integrable_sliceG {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) : Integrable (sliceG g σ) volume :=
  (integrable_sliceDom M).mono' (continuous_sliceG hg_an hσ).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_sliceG_le_sliceDom hM hσ))

private lemma eLpNorm_sliceG_le {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) :
    eLpNorm (sliceG g σ) 2 volume ≤ eLpNorm (sliceDom M) 2 volume :=
  eLpNorm_mono_real (continuous_sliceG hg_an hσ).aestronglyMeasurable
    (norm_sliceG_le_sliceDom hM hσ)

private lemma two_pi_mul_pSlice_eq_integral {g : ℂ → ℂ} (σ y : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ) * pSlice g σ y =
      ∫ t : ℝ, shiftIntegrand g y ((σ : ℂ) + (t : ℂ) * I) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  have hcov :
      𝓕⁻ (sliceG g σ) y =
        ((2 * Real.pi : ℝ)⁻¹ : ℝ) •
          ∫ t : ℝ, Complex.exp (((t * y : ℝ) : ℂ) * I) * g ((σ : ℂ) + (t : ℂ) * I) := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    have hfun :
        (fun ω : ℝ ↦ Complex.exp (((-2 * Real.pi * ω * -y : ℝ) : ℂ) * I) • sliceG g σ ω) =
          fun ω : ℝ ↦
            Complex.exp ((((2 * Real.pi * ω) * y : ℝ) : ℂ) * I) *
              g ((σ : ℂ) + ((2 * Real.pi * ω : ℝ) : ℂ) * I) := by
      ext ω
      simp only [sliceG, smul_eq_mul]
      ring_nf
    rw [hfun]
    simpa [abs_of_pos (inv_pos.mpr h2pi_pos)] using Measure.integral_comp_mul_left
      (fun t : ℝ ↦ Complex.exp (((t * y : ℝ) : ℂ) * I) * g ((σ : ℂ) + (t : ℂ) * I))
      (2 * Real.pi)
  have hshift :
      (fun t : ℝ ↦ shiftIntegrand g y ((σ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦
          Complex.exp (((σ - 1 : ℝ) : ℂ) * (y : ℂ)) *
            (Complex.exp (((t * y : ℝ) : ℂ) * I) * g ((σ : ℂ) + (t : ℂ) * I)) := by
    ext t
    simp only [shiftIntegrand]
    have hexp :
        (((σ : ℂ) + (t : ℂ) * I) - 1) * (y : ℂ) =
          ((σ - 1 : ℝ) : ℂ) * (y : ℂ) + ((t * y : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  rw [hshift, integral_const_mul, pSlice, hcov, Complex.real_smul, Complex.ofReal_inv,
    mul_left_comm, mul_inv_cancel_left₀ h2pi_ne]

end VerticalSlices

section ContourShift

private lemma integrable_shiftIntegrand_vertical {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    Integrable (fun t : ℝ ↦ shiftIntegrand g y ((σ : ℂ) + (t : ℂ) * I)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ shiftIntegrand g y ((σ : ℂ) + (t : ℂ) * I)) :=
    (hg_an.continuousOn.comp_continuous (by fun_prop)
      (add_mul_I_mem_rightHalfPlane hσ)).mul (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul (Real.exp ((σ - 1) * y) * M)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have hre : ((((σ : ℂ) + (t : ℂ) * I) - 1) * (y : ℂ)).re = (σ - 1) * y := by
    simp [Complex.mul_re]
  rw [shiftIntegrand, norm_mul, Complex.norm_exp, hre]
  calc ‖g ((σ : ℂ) + (t : ℂ) * I)‖ * Real.exp ((σ - 1) * y)
      ≤ (M * (1 + t ^ 2)⁻¹) * Real.exp ((σ - 1) * y) :=
        mul_le_mul_of_nonneg_right (norm_g_add_mul_I_le_inv_one_add_sq hM hσ t)
          (Real.exp_pos _).le
    _ = Real.exp ((σ - 1) * y) * M * (1 + t ^ 2)⁻¹ := by ring

private lemma tendsto_horizontal_shiftIntegrand {g : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ₁ σ₂ : ℝ} (hσ₁ : 1 < σ₁) (hσ₂ : 1 < σ₂) (y : ℝ) (c : ℝ) (hc : |c| = 1) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + ((c * R : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := nonneg_of_sq_norm_mul_le hM
  set K : ℝ := Real.exp (max (|σ₁ - 1|) (|σ₂ - 1|) * |y|)
  have hbd : ∀ᶠ R : ℝ in atTop,
      ‖∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + ((c * R : ℝ) : ℂ) * I)‖ ≤
        (M * K * |σ₂ - σ₁|) / R ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hpoint : ∀ x ∈ Set.uIoc σ₁ σ₂,
        ‖shiftIntegrand g y ((x : ℂ) + ((c * R : ℝ) : ℂ) * I)‖ ≤ (M * K) / R ^ 2 := by
      intro x hx
      have hxIcc : x ∈ Set.uIcc σ₁ σ₂ := Set.uIoc_subset_uIcc hx
      have hx_gt : 1 < x := lt_of_lt_of_le (lt_min hσ₁ hσ₂) hxIcc.1
      have hre : ((((x : ℂ) + ((c * R : ℝ) : ℂ) * I) - 1) * (y : ℂ)).re = (x - 1) * y := by
        simp [Complex.mul_re]
      have hxabs : |x - 1| ≤ max (|σ₁ - 1|) (|σ₂ - 1|) := by
        rw [abs_le]
        constructor
        · rcases min_cases σ₁ σ₂ with ⟨h1, _⟩ | ⟨h2, _⟩
          · linarith [hxIcc.1, neg_abs_le (σ₁ - 1), le_max_left (|σ₁ - 1|) (|σ₂ - 1|)]
          · linarith [hxIcc.1, neg_abs_le (σ₂ - 1), le_max_right (|σ₁ - 1|) (|σ₂ - 1|)]
        · rcases max_cases σ₁ σ₂ with ⟨h1, _⟩ | ⟨h2, _⟩
          · linarith [hxIcc.2, le_abs_self (σ₁ - 1), le_max_left (|σ₁ - 1|) (|σ₂ - 1|)]
          · linarith [hxIcc.2, le_abs_self (σ₂ - 1), le_max_right (|σ₁ - 1|) (|σ₂ - 1|)]
      have hexp_le : Real.exp ((x - 1) * y) ≤ K := Real.exp_le_exp.mpr <|
        calc (x - 1) * y ≤ |(x - 1) * y| := le_abs_self _
          _ = |x - 1| * |y| := abs_mul _ _
          _ ≤ max (|σ₁ - 1|) (|σ₂ - 1|) * |y| :=
            mul_le_mul_of_nonneg_right hxabs (abs_nonneg y)
      have hcR_sq : (c * R) ^ 2 = R ^ 2 := by
        have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
        rw [mul_pow, hc2, one_mul]
      have hg_le : ‖g ((x : ℂ) + ((c * R : ℝ) : ℂ) * I)‖ ≤ M / R ^ 2 := by
        calc ‖g ((x : ℂ) + ((c * R : ℝ) : ℂ) * I)‖
            ≤ M / (x ^ 2 + (c * R) ^ 2) := norm_g_add_mul_I_le hM hx_gt (c * R)
          _ ≤ M / R ^ 2 := by
            rw [hcR_sq]; exact div_le_div_of_nonneg_left hM0 (sq_pos_of_pos hR) (by nlinarith)
      rw [shiftIntegrand, norm_mul, Complex.norm_exp, hre]
      calc ‖g ((x : ℂ) + ((c * R : ℝ) : ℂ) * I)‖ * Real.exp ((x - 1) * y)
          ≤ (M / R ^ 2) * K := mul_le_mul hg_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = (M * K) / R ^ 2 := by ring
    calc ‖∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + ((c * R : ℝ) : ℂ) * I)‖
        ≤ ((M * K) / R ^ 2) * |σ₂ - σ₁| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      _ = (M * K * |σ₂ - σ₁|) / R ^ 2 := by ring
  exact squeeze_zero_norm' hbd (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))

private lemma pSlice_eq_of_gt_one {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ₁ σ₂ : ℝ} (hσ₁ : 1 < σ₁) (hσ₂ : 1 < σ₂) (y : ℝ) :
    pSlice g σ₁ y = pSlice g σ₂ y := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : (2 * Real.pi : ℝ) ≠ 0))
  rw [two_pi_mul_pSlice_eq_integral, two_pi_mul_pSlice_eq_integral]
  have hrect : ∀ R : ℝ,
      (∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + (R : ℂ) * I)) +
        I • (∫ t in (-R)..R, shiftIntegrand g y ((σ₂ : ℂ) + (t : ℂ) * I)) -
        I • (∫ t in (-R)..R, shiftIntegrand g y ((σ₁ : ℂ) + (t : ℂ) * I)) = 0 := by
    intro R
    set z : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * I
    set w : ℂ := (σ₂ : ℂ) + (R : ℂ) * I
    have hzre : z.re = σ₁ := by simp [z]
    have hzim : z.im = -R := by simp [z]
    have hwre : w.re = σ₂ := by simp [w]
    have hwim : w.im = R := by simp [w]
    have hsub : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ rightHalfPlane 1 := by
      intro u hu
      rw [mem_rightHalfPlane_iff]
      have hu_re : u.re ∈ Set.uIcc σ₁ σ₂ := by simpa [hzre, hwre] using hu.1
      exact lt_of_lt_of_le (lt_min hσ₁ hσ₂) hu_re.1
    have hdiff : DifferentiableOn ℂ (shiftIntegrand g y)
        (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
      (hg_an.differentiableOn.mono hsub).mul
        (((differentiable_id.sub (differentiable_const 1)).mul
          (differentiable_const (y : ℂ))).cexp.differentiableOn)
    simpa [hzre, hzim, hwre, hwim] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (shiftIntegrand g y) z w hdiff
  have hbot :
      Tendsto (fun R : ℝ ↦ ∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    simpa using tendsto_horizontal_shiftIntegrand hM hσ₁ hσ₂ y (-1) (by norm_num)
  have htop :
      Tendsto (fun R : ℝ ↦ ∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + (R : ℂ) * I))
        atTop (𝓝 0) := by
    simpa using tendsto_horizontal_shiftIntegrand hM hσ₁ hσ₂ y 1 (by norm_num)
  have hv₁ := intervalIntegral_tendsto_integral
    (integrable_shiftIntegrand_vertical hg_an hM hσ₁ y) tendsto_neg_atTop_atBot tendsto_id
  have hv₂ := intervalIntegral_tendsto_integral
    (integrable_shiftIntegrand_vertical hg_an hM hσ₂ y) tendsto_neg_atTop_atBot tendsto_id
  have hcomb := ((hbot.sub htop).add (hv₂.const_smul I)).sub (hv₁.const_smul I)
  have hzero :
      Tendsto (fun R : ℝ ↦
        (∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x in σ₁..σ₂, shiftIntegrand g y ((x : ℂ) + (R : ℂ) * I)) +
          I • (∫ t in (-R)..R, shiftIntegrand g y ((σ₂ : ℂ) + (t : ℂ) * I)) -
          I • (∫ t in (-R)..R, shiftIntegrand g y ((σ₁ : ℂ) + (t : ℂ) * I)))
        atTop (𝓝 (0 : ℂ)) := by
    simp only [hrect]; exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hcomb hzero
  simp only [sub_zero, zero_add, smul_eq_mul, sub_eq_zero] at heq
  exact (mul_left_cancel₀ Complex.I_ne_zero heq).symm

end ContourShift

section KernelProperties

private lemma continuous_pSlice_two {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M) :
    Continuous (pSlice g 2) := by
  have hinv := (integrable_sliceG hg_an hM (by norm_num : (1 : ℝ) < 2)).continuous_fourierInv
  unfold pSlice
  exact (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (((2 - 1 : ℝ) : ℂ) * (y : ℂ))).mul hinv

private lemma norm_fourierInv_sliceG_le {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    ‖𝓕⁻ (sliceG g σ) y‖ ≤ ∫ ω : ℝ, sliceDom M ω := by
  rw [Real.fourierInv_eq_fourier_neg]
  calc ‖𝓕 (sliceG g σ) (-y)‖
      ≤ ∫ ω : ℝ, ‖sliceG g σ ω‖ := Real.norm_fourier_le_integral_norm _ _
    _ ≤ ∫ ω : ℝ, sliceDom M ω :=
      integral_mono (integrable_sliceG hg_an hM hσ).norm (integrable_sliceDom M)
        (norm_sliceG_le_sliceDom hM hσ)

private lemma norm_pSlice_two_le_exp_mul {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    ‖pSlice g 2 y‖ ≤ Real.exp ((σ - 1) * y) * ∫ ω : ℝ, sliceDom M ω := by
  rw [pSlice_eq_of_gt_one hg_an hM (by norm_num : (1 : ℝ) < 2) hσ y, pSlice, norm_mul]
  have hre : (((σ - 1 : ℝ) : ℂ) * (y : ℂ)).re = (σ - 1) * y := by simp
  rw [Complex.norm_exp, hre]
  exact mul_le_mul_of_nonneg_left (norm_fourierInv_sliceG_le hg_an hM hσ y) (Real.exp_pos _).le

private lemma pSlice_two_eq_zero_of_nonpos {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {y : ℝ} (hy : y ≤ 0) :
    pSlice g 2 y = 0 := by
  have hneg : ∀ u : ℝ, u < 0 → pSlice g 2 u = 0 := by
    intro u hu
    set C₀ : ℝ := ∫ ω : ℝ, sliceDom M ω
    have hlim : Tendsto (fun σ : ℝ ↦ Real.exp ((σ - 1) * u) * C₀) atTop (𝓝 0) := by
      have hlin : Tendsto (fun σ : ℝ ↦ (σ - 1) * u) atTop atBot :=
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const_of_neg hu
      simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const C₀
    have hle : ‖pSlice g 2 u‖ ≤ 0 :=
      ge_of_tendsto hlim (by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
        exact norm_pSlice_two_le_exp_mul hg_an hM hσ u)
    exact norm_le_zero_iff.mp hle
  rcases lt_or_eq_of_le hy with hlt | rfl
  · exact hneg y hlt
  · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa using h0.neg
    have hlim :
        Tendsto (fun n : ℕ ↦ pSlice g 2 (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (pSlice g 2 0)) :=
      (continuous_pSlice_two hg_an hM).continuousAt.tendsto.comp hseq
    have hconst : (fun n : ℕ ↦ pSlice g 2 (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ (0 : ℂ) := by
      ext n
      exact hneg _ (neg_lt_zero.mpr (by positivity))
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma norm_pSlice_two_le_const {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M) (y : ℝ) :
    ‖pSlice g 2 y‖ ≤ Real.exp 1 * ∫ ω : ℝ, sliceDom M ω := by
  have hM0 : 0 ≤ M := nonneg_of_sq_norm_mul_le hM
  have hC0 : 0 ≤ ∫ ω : ℝ, sliceDom M ω :=
    integral_nonneg fun ω ↦ by unfold sliceDom; positivity
  by_cases hy : y ≤ 0
  · rw [pSlice_two_eq_zero_of_nonpos hg_an hM hy, norm_zero]
    exact mul_nonneg (Real.exp_pos 1).le hC0
  · push Not at hy
    have hσ : 1 < 1 + y⁻¹ := by linarith [inv_pos.mpr hy]
    have hbd := norm_pSlice_two_le_exp_mul hg_an hM hσ y
    have hmul : (1 + y⁻¹ - 1) * y = 1 := by field_simp [hy.ne']; ring
    rwa [hmul] at hbd

private lemma norm_dampedP_le_norm_pSlice_two {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    ‖dampedP (pSlice g 2) σ y‖ ≤ ‖pSlice g 2 y‖ := by
  by_cases hy : y ≤ 0
  · simp [dampedP, pSlice_two_eq_zero_of_nonpos hg_an hM hy]
  · push Not at hy
    rw [dampedP, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp1 : Real.exp (-(σ - 1) * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-(σ - 1) * y) * ‖pSlice g 2 y‖
        ≤ 1 * ‖pSlice g 2 y‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
      _ = ‖pSlice g 2 y‖ := one_mul _

private lemma dampedP_eq_fourierInv_sliceG {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) :
    dampedP (pSlice g 2) σ = 𝓕⁻ (sliceG g σ) := by
  ext y
  rw [dampedP, pSlice_eq_of_gt_one hg_an hM (by norm_num : (1 : ℝ) < 2) hσ y, pSlice,
    Complex.real_smul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  have hexp : (((-(σ - 1) * y : ℝ) : ℂ) + ((σ - 1 : ℝ) : ℂ) * (y : ℂ)) = 0 := by
    push_cast; ring
  rw [hexp, Complex.exp_zero, one_mul]

private lemma integrable_dampedP {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) :
    Integrable (dampedP (pSlice g 2) σ) volume := by
  set B : ℝ := Real.exp 1 * ∫ ω : ℝ, sliceDom M ω
  have hcont : Continuous (dampedP (pSlice g 2) σ) :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(σ - 1) * y)).smul
      (continuous_pSlice_two hg_an hM)
  have hIic : IntegrableOn (dampedP (pSlice g 2) σ) (Iic (0 : ℝ)) volume :=
    (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
      (fun y hy ↦ by simp [dampedP, pSlice_two_eq_zero_of_nonpos hg_an hM hy]) measurableSet_Iic
  have hIoi : IntegrableOn (dampedP (pSlice g 2) σ) (Ioi (0 : ℝ)) volume := by
    have hexp : IntegrableOn (fun y : ℝ ↦ B * Real.exp (-(σ - 1) * y)) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(σ - 1) < 0) 0).const_mul B
    refine hexp.mono' hcont.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [dampedP, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm B]
    exact mul_le_mul_of_nonneg_left (norm_pSlice_two_le_const hg_an hM y) (Real.exp_pos _).le
  have hunion := hIic.union hIoi
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

private lemma memLp_two_dampedP {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) :
    MemLp (dampedP (pSlice g 2) σ) 2 volume := by
  set B : ℝ := Real.exp 1 * ∫ ω : ℝ, sliceDom M ω
  have hint := integrable_dampedP hg_an hM hσ
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  refine (hint.norm.const_mul B).mono' (hint.norm.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hle : ‖dampedP (pSlice g 2) σ y‖ ≤ B :=
    (norm_dampedP_le_norm_pSlice_two hg_an hM hσ y).trans (norm_pSlice_two_le_const hg_an hM y)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma fourier_dampedP_eq_sliceG {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M)
    {σ : ℝ} (hσ : 1 < σ) :
    𝓕 (dampedP (pSlice g 2) σ) = sliceG g σ := by
  have hinv := dampedP_eq_fourierInv_sliceG hg_an hM hσ
  have hF_int : Integrable (𝓕 (sliceG g σ)) volume := by
    have hneg : 𝓕 (sliceG g σ) = fun y : ℝ ↦ dampedP (pSlice g 2) σ (-y) := by
      ext y; rw [hinv, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hneg]
    exact (integrable_dampedP hg_an hM hσ).comp_neg
  rw [hinv]
  exact (continuous_sliceG hg_an hσ).fourier_fourierInv_eq
    (integrable_sliceG hg_an hM hσ) hF_int

end KernelProperties

section BoundaryLimit

private lemma sigmaSeq_gt_one (n : ℕ) : 1 < sigmaSeq n := by
  unfold sigmaSeq
  linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]

private lemma tendsto_sigmaSeq : Tendsto sigmaSeq atTop (𝓝 (1 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold sigmaSeq
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0

private lemma tendsto_dampedP_sigmaSeq (p : ℝ → ℂ) (y : ℝ) :
    Tendsto (fun n ↦ dampedP p (sigmaSeq n) y) atTop (𝓝 (p y)) := by
  have hlin : Tendsto (fun n ↦ -(sigmaSeq n - 1) * y) atTop (𝓝 (0 : ℝ)) := by
    simpa using ((tendsto_sigmaSeq.sub_const 1).neg).mul_const y
  have hexp : Tendsto (fun n ↦ Real.exp (-(sigmaSeq n - 1) * y)) atTop (𝓝 (1 : ℝ)) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlin
  simpa [dampedP] using hexp.smul_const (p y)

private lemma eLpNorm_two_rpow_two {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    (eLpNorm f 2 volume) ^ (2 : ℝ) = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num

private lemma memLp_two_pSlice_two {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M) :
    MemLp (pSlice g 2) 2 volume := by
  have hdom2 : MemLp (sliceDom M) 2 volume := memLp_two_sliceDom (nonneg_of_sq_norm_mul_le hM)
  have heLp_dom : (eLpNorm (sliceDom M) 2 volume) ^ (2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hdom2.eLpNorm_ne_top
  have hstep : ∀ n, ∫⁻ y, ‖dampedP (pSlice g 2) (sigmaSeq n) y‖ₑ ^ (2 : ℝ) ≤
      (eLpNorm (sliceDom M) 2 volume) ^ (2 : ℝ) := by
    intro n
    have hσ := sigmaSeq_gt_one n
    rw [← eLpNorm_two_rpow_two (integrable_dampedP hg_an hM hσ).aestronglyMeasurable]
    have hplanch : eLpNorm (dampedP (pSlice g 2) (sigmaSeq n)) 2 volume =
        eLpNorm (sliceG g (sigmaSeq n)) 2 volume := by
      rw [← fourier_dampedP_eq_sliceG hg_an hM hσ]
      exact ((integrable_dampedP hg_an hM hσ).eLpNorm_fourier_two_eq
        (memLp_two_dampedP hg_an hM hσ)).symm
    rw [hplanch]
    exact ENNReal.rpow_le_rpow (eLpNorm_sliceG_le hg_an hM hσ) (by norm_num)
  have hmeas : ∀ n,
      AEMeasurable (fun y : ℝ ↦ ‖dampedP (pSlice g 2) (sigmaSeq n) y‖ₑ ^ (2 : ℝ)) volume :=
    fun n ↦
      (integrable_dampedP hg_an hM (sigmaSeq_gt_one n)).aestronglyMeasurable.eNorm.pow_const 2
  have hfatou : ∫⁻ y, ‖pSlice g 2 y‖ₑ ^ (2 : ℝ) ≤ (eLpNorm (sliceDom M) 2 volume) ^ (2 : ℝ) := by
    have hliminf_eq :
        (fun y : ℝ ↦ ‖pSlice g 2 y‖ₑ ^ (2 : ℝ)) =
          fun y : ℝ ↦
            liminf (fun n ↦ ‖dampedP (pSlice g 2) (sigmaSeq n) y‖ₑ ^ (2 : ℝ)) atTop := by
      ext y
      exact (((ENNReal.continuous_rpow_const.tendsto _).comp
        (tendsto_dampedP_sigmaSeq (pSlice g 2) y).eNorm)).liminf_eq.symm
    rw [hliminf_eq]
    calc ∫⁻ y, liminf (fun n ↦ ‖dampedP (pSlice g 2) (sigmaSeq n) y‖ₑ ^ (2 : ℝ)) atTop
        ≤ liminf (fun n ↦ ∫⁻ y, ‖dampedP (pSlice g 2) (sigmaSeq n) y‖ₑ ^ (2 : ℝ)) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ (eLpNorm (sliceDom M) 2 volume) ^ (2 : ℝ) :=
        liminf_le_of_frequently_le' (Filter.Frequently.of_forall hstep)
  refine memLp_iff.2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (continuous_pSlice_two hg_an hM).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt hfatou heLp_dom).ne

private lemma tendsto_pSlice_two_atTop {g : ℂ → ℂ} {M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hM : ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M) :
    Tendsto (pSlice g 2) atTop (𝓝 0) := by
  have hp_cont : Continuous (pSlice g 2) := continuous_pSlice_two hg_an hM
  have hp2 : MemLp (pSlice g 2) 2 volume := memLp_two_pSlice_two hg_an hM
  have hd_int : ∀ n, Integrable (dampedP (pSlice g 2) (sigmaSeq n)) volume :=
    fun n ↦ integrable_dampedP hg_an hM (sigmaSeq_gt_one n)
  have hd2 : ∀ n, MemLp (dampedP (pSlice g 2) (sigmaSeq n)) 2 volume :=
    fun n ↦ memLp_two_dampedP hg_an hM (sigmaSeq_gt_one n)
  have hdiff_tendsto :
      Tendsto (fun n ↦ eLpNorm (dampedP (pSlice g 2) (sigmaSeq n) - pSlice g 2) 2 volume)
        atTop (𝓝 0) := by
    have hlint :
        Tendsto (fun n ↦ ∫⁻ y, ‖dampedP (pSlice g 2) (sigmaSeq n) y - pSlice g 2 y‖ₑ ^ (2 : ℝ))
          atTop (𝓝 0) := by
      have hfin : ∫⁻ y, (2 * ‖pSlice g 2 y‖ₑ) ^ (2 : ℝ) ≠ ∞ := by
        have hp_fin : ∫⁻ y, ‖pSlice g 2 y‖ₑ ^ (2 : ℝ) ≠ ∞ := by
          rw [← eLpNorm_two_rpow_two hp_cont.aestronglyMeasurable]
          exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hp2.eLpNorm_ne_top).ne
        have hmul :
            (fun y : ℝ ↦ (2 * ‖pSlice g 2 y‖ₑ) ^ (2 : ℝ)) =
              fun y : ℝ ↦ (2 : ℝ≥0∞) ^ (2 : ℝ) * ‖pSlice g 2 y‖ₑ ^ (2 : ℝ) := by
          ext y; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        have h2fin : (2 : ℝ≥0∞) ^ (2 : ℝ) ≠ ∞ :=
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)).ne
        rw [hmul, lintegral_const_mul' _ _ h2fin]
        exact ENNReal.mul_ne_top h2fin hp_fin
      have hdom_bd : ∀ n,
          (fun y : ℝ ↦ ‖dampedP (pSlice g 2) (sigmaSeq n) y - pSlice g 2 y‖ₑ ^ (2 : ℝ)) ≤ᵐ[volume]
            fun y : ℝ ↦ (2 * ‖pSlice g 2 y‖ₑ) ^ (2 : ℝ) := by
        intro n
        filter_upwards with y
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        have hle : ‖dampedP (pSlice g 2) (sigmaSeq n) y‖ₑ ≤ ‖pSlice g 2 y‖ₑ :=
          ENNReal.coe_le_coe.mpr <| NNReal.coe_le_coe.mp <|
            norm_dampedP_le_norm_pSlice_two hg_an hM (sigmaSeq_gt_one n) y
        calc ‖dampedP (pSlice g 2) (sigmaSeq n) y - pSlice g 2 y‖ₑ
            ≤ ‖dampedP (pSlice g 2) (sigmaSeq n) y‖ₑ + ‖pSlice g 2 y‖ₑ := eNorm_sub_le
          _ ≤ ‖pSlice g 2 y‖ₑ + ‖pSlice g 2 y‖ₑ := add_le_add hle le_rfl
          _ = 2 * ‖pSlice g 2 y‖ₑ := (two_mul _).symm
      have hpt_zero : ∀ᵐ y ∂volume,
          Tendsto (fun n ↦ ‖dampedP (pSlice g 2) (sigmaSeq n) y - pSlice g 2 y‖ₑ ^ (2 : ℝ))
            atTop (𝓝 (0 : ℝ≥0∞)) := by
        filter_upwards with y
        have hsub : Tendsto (fun n ↦ dampedP (pSlice g 2) (sigmaSeq n) y - pSlice g 2 y)
            atTop (𝓝 0) := by
          simpa using (tendsto_dampedP_sigmaSeq (pSlice g 2) y).sub_const (pSlice g 2 y)
        rw [← ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (ENNReal.continuous_rpow_const.tendsto _).comp (by simpa using hsub.eNorm)
      have hmeas : ∀ n,
          AEMeasurable
            (fun y : ℝ ↦ ‖dampedP (pSlice g 2) (sigmaSeq n) y - pSlice g 2 y‖ₑ ^ (2 : ℝ))
            volume :=
        fun n ↦
          ((hd_int n).aestronglyMeasurable.sub hp_cont.aestronglyMeasurable).eNorm.pow_const 2
      simpa using tendsto_lintegral_of_dominated_convergence'
        (fun y : ℝ ↦ (2 * ‖pSlice g 2 y‖ₑ) ^ (2 : ℝ)) hmeas hdom_bd hfin hpt_zero
    have h := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto (0 : ℝ≥0∞)).comp hlint
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    refine h.congr fun n ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      ((hd_int n).aestronglyMeasurable.sub hp_cont.aestronglyMeasurable)]
    simp [Pi.sub_apply]
  have hLp_lim :
      Tendsto (fun n ↦ (hd2 n).toLp (dampedP (pSlice g 2) (sigmaSeq n))) atTop
        (𝓝 (hp2.toLp (pSlice g 2))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hd2 (pSlice g 2) hp2).mpr hdiff_tendsto
  set u : Lp ℂ 2 (volume : Measure ℝ) := hp2.toLp (pSlice g 2)
  set v : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 u
  have hv_lim :
      Tendsto (fun n ↦ 𝓕 ((hd2 n).toLp (dampedP (pSlice g 2) (sigmaSeq n)))) atTop (𝓝 v) :=
    ((ContinuousFourier.continuous_fourier
      (E := Lp ℂ 2 (volume : Measure ℝ))).continuousAt.tendsto).comp hLp_lim
  have heLp_slice :
      Tendsto (fun n ↦ eLpNorm (sliceG g (sigmaSeq n) - (v : ℝ → ℂ)) 2 volume) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ v).mp hv_lim).congr fun n ↦ eLpNorm_congr_ae ?_
    have hae := (hd_int n).coeFn_fourier_toLp (hd2 n)
    rw [fourier_dampedP_eq_sliceG hg_an hM (sigmaSeq_gt_one n)] at hae
    exact hae.sub EventuallyEq.rfl
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      heLp_slice).exists_seq_tendsto_ae
  have hv_int : Integrable (v : ℝ → ℂ) volume := by
    refine (integrable_sliceDom M).mono' (Lp.aestronglyMeasurable v) ?_
    filter_upwards [hns_ae] with ω hω
    exact le_of_tendsto hω.norm
      (Filter.Eventually.of_forall fun k ↦ norm_sliceG_le_sliceDom hM (sigmaSeq_gt_one (ns k)) ω)
  have hu_ae : (u : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (v : ℝ → ℂ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq u
      hv_int.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
    have huv : u = 𝓕⁻ v := (FourierPair.fourierInv_fourier_eq u).symm
    conv_lhs => rw [huv]
    rw [← Lp.fourierInv_toTemperedDistribution_eq v]
    exact Lp.fourierInv_toTemperedDistribution_apply v hv_int EventuallyEq.rfl φ
  have hp_eq : pSlice g 2 = 𝓕⁻ (v : ℝ → ℂ) :=
    (hp_cont.ae_eq_iff_eq volume hv_int.continuous_fourierInv).mp
      (hp2.coeFn_toLp.symm.trans hu_ae)
  rw [hp_eq]
  have hrl := Real.tendsto_integral_exp_smul_cocompact (fun ω : ℝ ↦ (v : ℝ → ℂ) (-ω))
  have hfun :
      (fun y : ℝ ↦ ∫ ω : ℝ, 𝐞 (-(ω * y)) • (v : ℝ → ℂ) (-ω)) = 𝓕⁻ (v : ℝ → ℂ) := by
    ext y
    rw [← Real.fourier_real_eq, ← Real.fourierInv_eq_fourier_comp_neg]
  rw [hfun] at hrl
  exact hrl.mono_left atTop_le_cocompact

end BoundaryLimit

section MainTheorem

/-- Any analytic function `g` on the half-plane `Re z > 1` with `sup |z|² |g(z)| < ∞` can be
represented as a Mellin integral `g(s) = ∫_1^∞ q(x) x^{-s} dx` for `Re s > 1`, with `q : ℝ → ℂ`
continuous and vanishing as `x → +∞`. -/
theorem exists_mellin_representation
    {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (rightHalfPlane 1))
    (hg_bd : ∃ M : ℝ, ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M) :
    ∃ q : ℝ → ℂ, Continuous q ∧ Tendsto q atTop (𝓝 0) ∧
      (∀ s ∈ rightHalfPlane 1,
        IntegrableOn (fun x : ℝ ↦ q x * (x : ℂ) ^ (-s)) (Set.Ioi 1) volume) ∧
      (∀ s ∈ rightHalfPlane 1,
        g s = ∫ x in Set.Ioi (1 : ℝ), q x * (x : ℂ) ^ (-s)) := by
  obtain ⟨M, hM⟩ := hg_bd
  set p : ℝ → ℂ := pSlice g 2
  set q : ℝ → ℂ := fun x ↦ p (Real.log (max x 1))
  have hp_cont : Continuous p := continuous_pSlice_two hg_an hM
  have hp_lim : Tendsto p atTop (𝓝 0) := tendsto_pSlice_two_atTop hg_an hM
  have hq_cont : Continuous q :=
    hp_cont.comp (Continuous.log (continuous_id.max continuous_const) fun x ↦
      (lt_of_lt_of_le zero_lt_one (le_max_right x 1)).ne')
  have hq_lim : Tendsto q atTop (𝓝 0) := by
    have hmax : Tendsto (fun x : ℝ ↦ max x 1) atTop atTop :=
      tendsto_id.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact (max_eq_left hx).symm)
    exact hp_lim.comp (Real.tendsto_log_atTop.comp hmax)
  refine ⟨q, hq_cont, hq_lim, ?_, ?_⟩
  · intro s hs
    rw [mem_rightHalfPlane_iff] at hs
    set B : ℝ := Real.exp 1 * ∫ ω : ℝ, sliceDom M ω
    have hcont_on : ContinuousOn (fun x : ℝ ↦ q x * (x : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) :=
      hq_cont.continuousOn.mul
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx ↦
          Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx))
    have hdom : IntegrableOn (fun x : ℝ ↦ B * x ^ (-s.re)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
    refine hdom.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_pSlice_two_le_const hg_an hM _)
      (Real.rpow_nonneg hx_pos.le _)
  · intro s hs
    rw [mem_rightHalfPlane_iff] at hs
    set σ : ℝ := s.re
    set ω : ℝ := s.im / (2 * Real.pi)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmul_ω : 2 * Real.pi * ω = s.im := mul_div_cancel₀ s.im h2pi
    have hre_im : (σ : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
    have hgs : g s = 𝓕 (dampedP p σ) ω := by
      rw [fourier_dampedP_eq_sliceG hg_an hM hs, sliceG, hmul_ω, hre_im]
    rw [hgs, Real.fourier_real_eq_integral_exp_smul]
    have hcompl : ∀ y : ℝ, y ∉ Set.Ioi (0 : ℝ) →
        Complex.exp (((-2 * Real.pi * y * ω : ℝ) : ℂ) * I) • dampedP p σ y = 0 := by
      intro y hy
      rw [Set.mem_Ioi, not_lt] at hy
      simp [dampedP, p, pSlice_two_eq_zero_of_nonpos hg_an hM hy]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hcomp :=
      MeasureTheory.integral_comp_exp_Ioi (fun x : ℝ ↦ q x * (x : ℂ) ^ (-s)) (0 : ℝ)
    rw [Real.exp_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hexp_gt : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
    have hq_exp : q (Real.exp y) = p y := by simp [q, max_eq_left hexp_gt.le, Real.log_exp]
    have hcpow : ((Real.exp y : ℝ) : ℂ) ^ (-s) = Complex.exp ((y : ℂ) * (-s)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
        ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
    rw [hq_exp, hcpow, dampedP, smul_eq_mul, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_exp, Complex.ofReal_exp]
    have hmul_lhs :
        Complex.exp (((-2 * Real.pi * y * ω : ℝ) : ℂ) * I) *
          (Complex.exp ((-(σ - 1) * y : ℝ) : ℂ) * p y) =
          Complex.exp
            ((((-2 * Real.pi * y * ω : ℝ) : ℂ) * I) + ((-(σ - 1) * y : ℝ) : ℂ)) * p y := by
      rw [← mul_assoc, ← Complex.exp_add]
    have hmul_rhs :
        Complex.exp (y : ℂ) * (p y * Complex.exp ((y : ℂ) * (-s))) =
          Complex.exp ((y : ℂ) + (y : ℂ) * (-s)) * p y := by
      rw [Complex.exp_add]; ring
    rw [hmul_lhs, hmul_rhs]
    congr 2
    have hstep : -2 * Real.pi * y * ω = -(y * s.im) := by
      calc -2 * Real.pi * y * ω = -(y * (2 * Real.pi * ω)) := by ring
        _ = -(y * s.im) := by rw [hmul_ω]
    rw [hstep]
    conv_rhs => rw [← hre_im]
    push_cast
    ring

end MainTheorem

end Papers.arxiv_2106_15949
