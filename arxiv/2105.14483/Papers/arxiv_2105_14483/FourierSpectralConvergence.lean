module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez, Sabrina Francesca
   Pellegrino, "Computation of Eigenvalues for Nonlocal Models by Spectral Methods",
   arXiv:2105.14483v2, https://arxiv.org/abs/2105.14483. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.ToIntervalMod
public import Papers.arxiv_2105_14483.FourierSpectral

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Discrete Fourier Quadrature and Theorem 5 Convergence Analysis

Formalization of Subsection 3.2 (discrete Fourier trapezoidal quadrature, Poisson aliasing formula,
Theorem 5 spectral eigenvalue convergence, and the smoothness erratum) of Lopez and Pellegrino
(arXiv:2105.14483v2) under standard Lean axioms.

## Main declarations

- `discreteFourierCosineMoment`, `discreteHorizonMass`, `discreteFourierEigenvalue`: discrete
  trapezoidal quadrature approximations to the periodic Fourier multipliers.
- `hasSum_discreteFourierCosineMoment`: exact Poisson aliasing representation of the discrete
  cosine moment.
- `abs_peridynamicFourierMultiplier_sub_discrete_le`: Theorem 5 spectral convergence bound
  $O(N^{-2})$ for `2π`-periodic `C²` kernels supported in `[-δ, δ] ⊆ [-π, π]`.
- `smoothSexticKernel`, `contDiff_two_smoothSexticKernel`,
  `smoothSexticKernel_periodic_spectral_convergence`: nontrivial periodic `C²` witness for
  Theorem 5.
- `constant_kernel_discrete_error_ne_zero`: counterexample demonstrating that Theorem 5
  requires `C''` regularity of the periodic extension rather than `‖C'‖_{L^2([0, 2π])}` alone.

## Source correspondence

From `Computation_of_eigenvalues_Lopez-Pellegrino_V2.tex`
(`arXiv:2105.14483v2`, Subsection 3.2 `\label{sec:Fourier}`, lines 865–880 and Theorem 5):
- Trapezoidal/FFT moments and eigenvalues: `discreteFourierCosineMoment`, `discreteHorizonMass`,
  `discreteFourierEigenvalue`, `hasSum_discreteFourierCosineMoment`.
- Theorem 5 (spectral approximation error): `abs_peridynamicFourierMultiplier_sub_discrete_le`,
  `smoothSexticKernel_periodic_spectral_convergence`.

## Formalization notes

- **Regularity and derivative order in Theorem 5 (lines 874–878)**: the source states
  $|\lambda(h) - \lambda_h^N| \le \frac{M}{N^2} \|C'\|_{L^2(0, 2\pi)}$ assuming only
  $C \in C^1([0, 2\pi])$. In fact, $O(N^{-2})$ convergence requires $C$ to be `2π`-periodic and
  `C²` (or $H^2(\mathbb{R}/2\pi\mathbb{Z})$) and the bound depends on $\|C''\|_{L^2(0, 2\pi)}$, not
  $\|C'\|_{L^2(0, 2\pi)}$: for $C \equiv 1$ with $\delta = \pi/2$ and $N = 2$,
  $\|C'\|_{L^2} = 0$ while $|\lambda(1) - \lambda_1^2| = \pi + 2 > 0$
  (`constant_kernel_discrete_error_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2105_14483

open Complex Filter MeasureTheory Set intervalIntegral
open scoped BigOperators Real Topology

section ConvergenceAnalysis

/-- Uniform trapezoidal quadrature approximation to the cosine moment on `[0, 2π]` with `N`
mesh points $x_j = 2\pi j / N$:
$\gamma_h^N = \frac{2\pi}{N} \sum_{j=0}^{N-1} C(x_j) \cos(h x_j)$. -/
def discreteFourierCosineMoment (N : ℕ) (C : ℝ → ℝ) (h : ℤ) : ℝ :=
  (2 * Real.pi / N) *
    ∑ j : Fin N, C (2 * Real.pi * (j : ℝ) / N) * Real.cos ((h : ℝ) * (2 * Real.pi * (j : ℝ) / N))

/-- Definitional unfolding of `discreteFourierCosineMoment`. -/
theorem discreteFourierCosineMoment_def (N : ℕ) (C : ℝ → ℝ) (h : ℤ) :
    discreteFourierCosineMoment N C h =
      (2 * Real.pi / N) *
        ∑ j : Fin N,
          C (2 * Real.pi * (j : ℝ) / N) * Real.cos ((h : ℝ) * (2 * Real.pi * (j : ℝ) / N)) :=
  rfl

/-- Discrete horizon mass $\beta^N = \frac{2\pi}{N} \sum_{j=0}^{N-1} C(x_j)$ (the `h = 0` mode of
`discreteFourierCosineMoment`). -/
def discreteHorizonMass (N : ℕ) (C : ℝ → ℝ) : ℝ :=
  discreteFourierCosineMoment N C 0

/-- Definitional unfolding of `discreteHorizonMass`. -/
theorem discreteHorizonMass_def (N : ℕ) (C : ℝ → ℝ) :
    discreteHorizonMass N C = (2 * Real.pi / N) * ∑ j : Fin N, C (2 * Real.pi * (j : ℝ) / N) := by
  simp [discreteHorizonMass, discreteFourierCosineMoment_def]

/-- Discrete Fourier eigenvalue $\lambda_h^N = \beta^N - \gamma_h^N$ from the trapezoidal/FFT
quadrature of the periodic convolution symbol. -/
def discreteFourierEigenvalue (N : ℕ) (C : ℝ → ℝ) (h : ℤ) : ℝ :=
  discreteHorizonMass N C - discreteFourierCosineMoment N C h

/-- Definitional unfolding of `discreteFourierEigenvalue`. -/
theorem discreteFourierEigenvalue_def (N : ℕ) (C : ℝ → ℝ) (h : ℤ) :
    discreteFourierEigenvalue N C h =
      discreteHorizonMass N C - discreteFourierCosineMoment N C h := rfl

@[simp]
theorem discreteFourierEigenvalue_zero (N : ℕ) (C : ℝ → ℝ) :
    discreteFourierEigenvalue N C 0 = 0 := by
  simp [discreteFourierEigenvalue_def, discreteHorizonMass]

@[simp]
theorem discreteFourierCosineMoment_neg (N : ℕ) (C : ℝ → ℝ) (h : ℤ) :
    discreteFourierCosineMoment N C (-h) = discreteFourierCosineMoment N C h := by
  simp [discreteFourierCosineMoment_def]

@[simp]
theorem discreteFourierEigenvalue_neg (N : ℕ) (C : ℝ → ℝ) (h : ℤ) :
    discreteFourierEigenvalue N C (-h) = discreteFourierEigenvalue N C h := by
  simp [discreteFourierEigenvalue_def]

private lemma sum_fourierMode_grid_mul (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ j : Fin N, fourierMode m (2 * Real.pi * (j : ℝ) / N) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hsum : ∑ j : Fin N, fourierMode m (2 * Real.pi * (j : ℝ) / N) =
      ∑ j ∈ Finset.range N, z ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourierMode_def, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum]
  by_cases hdiv : (N : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdiv
    have hz1 : z = 1 := by
      dsimp [z]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [show 2 * Real.pi * Complex.I * ((N * q : ℤ) : ℂ) / (N : ℂ) =
        (q : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hz1, show (N : ℤ) ∣ (N : ℤ) * q from dvd_mul_right _ _]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨k, hk⟩ := hz1
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (m : ℂ) = (k : ℂ) * (N : ℂ) := by
        have h1 : 2 * Real.pi * Complex.I * (m : ℂ) =
            2 * Real.pi * Complex.I * ((k : ℂ) * (N : ℂ)) := by
          have := congrArg (· * (N : ℂ)) hk
          rw [div_mul_cancel₀ _ hN0] at this
          exact this.trans (by ring)
        exact mul_left_cancel₀ h2piI h1
      have hmz : m = k * (N : ℤ) := by exact_mod_cast hmul
      exact hdiv ⟨k, by rw [hmz, mul_comm]⟩
    have hzN : z ^ N = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [show (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
        (m : ℤ) * (2 * Real.pi * Complex.I) by field_simp [hN0]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hz_ne, hzN, sub_self, zero_div]
    symm
    exact ite_eq_right_iff.mpr fun h ↦ (hdiv h).elim

private lemma discreteFourierCosineMoment_eq_re_quad (N : ℕ) (C : ℝ → ℝ) (h : ℤ) :
    (discreteFourierCosineMoment N C h : ℂ) =
      ((N : ℂ)⁻¹ * ∑ j : Fin N,
        (2 * Real.pi * C (2 * Real.pi * (j : ℝ) / N) : ℂ) *
          fourierMode (-h) (2 * Real.pi * (j : ℝ) / N)).re := by
  have hre : (∑ j : Fin N, (C (2 * Real.pi * (j : ℝ) / N) : ℂ) *
      fourierMode (-h) (2 * Real.pi * (j : ℝ) / N)).re =
      ∑ j : Fin N, C (2 * Real.pi * (j : ℝ) / N) *
        Real.cos ((h : ℝ) * (2 * Real.pi * (j : ℝ) / N)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourierMode_def]
    have harg : Complex.I * ((-h : ℤ) : ℂ) * ((2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ) =
        ((-( (h : ℝ) * (2 * Real.pi * (j : ℝ) / N) ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, sub_zero, add_zero, mul_zero]
    rw [Real.cos_neg]
  have h1 : (((N : ℂ)⁻¹ * ∑ j : Fin N,
      (2 * Real.pi * C (2 * Real.pi * (j : ℝ) / N) : ℂ) *
        fourierMode (-h) (2 * Real.pi * (j : ℝ) / N)).re : ℂ) =
      (((N : ℝ)⁻¹ * (2 * Real.pi) * ∑ j : Fin N, C (2 * Real.pi * (j : ℝ) / N) *
        Real.cos ((h : ℝ) * (2 * Real.pi * (j : ℝ) / N)) : ℝ) : ℂ) := by
    congr 1
    have hpull : ∑ j : Fin N, (2 * Real.pi * C (2 * Real.pi * (j : ℝ) / N) : ℂ) *
        fourierMode (-h) (2 * Real.pi * (j : ℝ) / N) =
        (2 * Real.pi : ℂ) * ∑ j : Fin N, (C (2 * Real.pi * (j : ℝ) / N) : ℂ) *
          fourierMode (-h) (2 * Real.pi * (j : ℝ) / N) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hpull, ← mul_assoc, show (N : ℂ)⁻¹ * (2 * Real.pi : ℂ) =
      (((N : ℝ)⁻¹ * (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, hre]
  rw [h1, discreteFourierCosineMoment_def]
  congr 1; ring

private lemma iteratedDeriv_ofReal_eq (C : ℝ → ℝ) (hC : ContDiff ℝ 2 C) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ (C t : ℂ)) x = ((iteratedDeriv 2 C x : ℝ) : ℂ) := by
  have hd1 : deriv (fun t : ℝ ↦ (C t : ℂ)) = fun t ↦ ((deriv C t : ℝ) : ℂ) := by
    ext t
    have hcd : DifferentiableAt ℝ C t := (hC.differentiable (by norm_num)).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt).deriv
  have hC1 : ContDiff ℝ 1 (deriv C) := by
    have hC_succ : ContDiff ℝ (((1 : ℕ) + 1 : ℕ) : WithTop ℕ∞) C := hC
    rw [Nat.cast_add, Nat.cast_one] at hC_succ
    exact (contDiff_succ_iff_deriv.mp hC_succ).2.2
  have hd2 : DifferentiableAt ℝ (deriv C) x := (hC1.differentiable one_ne_zero).differentiableAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hd_eq : deriv (fun t : ℝ ↦ ((deriv C t : ℝ) : ℂ)) x = ((deriv (deriv C) x : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2.hasDerivAt).deriv
  rw [hd_eq, iteratedDeriv_succ, iteratedDeriv_one]

private lemma fourierCoeffOn_periodic_le_of_contDiff_two {C : ℝ → ℝ}
    (hper : Function.Periodic C (2 * Real.pi)) (hC : ContDiff ℝ 2 C) (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ (C x : ℂ)) n‖ ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2)) / (n : ℝ) ^ 2 := by
  let f : ℝ → ℂ := fun x ↦ (C x : ℂ)
  have hf : ContDiff ℝ 2 f := Complex.ofRealCLM.contDiff.comp hC
  have hf_per : Function.Periodic f (2 * Real.pi) := fun x ↦ by simp [f, hper x]
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hid := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) hf hf_per 0 n (j := 2) le_rfl
  have h0_eq : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  have hid' : fourierCoeffOn Real.two_pi_pos (iteratedDeriv 2 f) n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi)) ^ (2 : ℕ) *
        fourierCoeffOn Real.two_pi_pos f n := by
    have hsub1 : fourierCoeffOn (lt_add_of_pos_right 0 hT.out) (iteratedDeriv 2 f) n =
        fourierCoeffOn Real.two_pi_pos (iteratedDeriv 2 f) n := by
      simp only [fourierCoeffOn_eq_integral, sub_zero, h0_eq]
    have hsub2 : fourierCoeffOn (lt_add_of_pos_right 0 hT.out) f n =
        fourierCoeffOn Real.two_pi_pos f n := by
      simp only [fourierCoeffOn_eq_integral, sub_zero, h0_eq]
    rw [hsub1, hsub2] at hid
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hid
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcoeff_eq : (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi)) = Complex.I * (n : ℂ) := by
    field_simp [h2pi]
  rw [hcoeff_eq] at hid'
  have hint_g : IntervalIntegrable (iteratedDeriv 2 f) volume 0 (2 * Real.pi) :=
    (hf.continuous_iteratedDeriv 2 (by norm_num)).intervalIntegrable _ _
  have hcoef_bd : ‖fourierCoeffOn Real.two_pi_pos (iteratedDeriv 2 f) n‖ ≤
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 f x‖ := by
    rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, norm_mul, Complex.norm_real,
      one_div, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
    calc ‖∫ x in (0 : ℝ)..(2 * Real.pi),
            _root_.fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
              iteratedDeriv 2 f x‖
        ≤ ∫ x in (0 : ℝ)..(2 * Real.pi),
            ‖_root_.fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
              iteratedDeriv 2 f x‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 f x‖ := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [norm_smul, _root_.fourier_apply, Circle.norm_coe, one_mul]
  have hid2 : ∀ x : ℝ, ‖iteratedDeriv 2 f x‖ = ‖iteratedDeriv 2 C x‖ := fun x ↦ by
    dsimp [f]
    rw [iteratedDeriv_ofReal_eq C hC x, Complex.norm_real, Real.norm_eq_abs]
  have hcs_int : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 f x‖) ≤
      Real.sqrt (2 * Real.pi) *
        Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
    let g : ℝ → ℝ := fun x ↦ ‖iteratedDeriv 2 f x‖
    have hg_cont : Continuous g := (hf.continuous_iteratedDeriv 2 (by norm_num)).norm
    have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) := hg_cont.intervalIntegrable _ _
    have hg2_int : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 (2 * Real.pi) :=
      (hg_cont.pow 2).intervalIntegrable _ _
    let I : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), g x
    let a : ℝ := I / (2 * Real.pi)
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), (g x - a) ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    have hexp : ∫ x in (0 : ℝ)..(2 * Real.pi), (g x - a) ^ 2 =
        (∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2) - 2 * a * I + (2 * Real.pi) * a ^ 2 := by
      have hsub : (fun x ↦ (g x - a) ^ 2) = fun x ↦ g x ^ 2 - 2 * a * g x + a ^ 2 := by
        ext x; ring
      rw [hsub, intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul (2 * a)))
        intervalIntegrable_const, intervalIntegral.integral_sub hg2_int (hg_int.const_mul (2 * a)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hquad : (∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2) - 2 * a * I + (2 * Real.pi) * a ^ 2 =
        (∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2) - I ^ 2 / (2 * Real.pi) := by
      dsimp [a]; field_simp [h2pi_ne]; ring
    rw [hexp, hquad] at hnn
    have hI2 : I ^ 2 ≤ (2 * Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2 := by
      have hdiv : I ^ 2 / (2 * Real.pi) ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2 := by linarith
      rw [mul_comm]; exact (div_le_iff₀ Real.two_pi_pos).mp hdiv
    have hg2_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2 =
        ∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [g]; rw [hid2 x, Real.norm_eq_abs]
    rw [hg2_eq] at hI2
    calc I ≤ Real.sqrt ((2 * Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) :=
            Real.le_sqrt_of_sq_le hI2
      _ = Real.sqrt (2 * Real.pi) *
            Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) :=
            Real.sqrt_mul Real.two_pi_pos.le _
  have hcs : ‖fourierCoeffOn Real.two_pi_pos (iteratedDeriv 2 f) n‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
    calc ‖fourierCoeffOn Real.two_pi_pos (iteratedDeriv 2 f) n‖
        ≤ (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 f x‖ := hcoef_bd
      _ ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) *
            Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_int (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
          have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
            Real.mul_self_sqrt Real.two_pi_pos.le
          have hinv : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi) =
              (Real.sqrt (2 * Real.pi))⁻¹ := by
            nth_rw 1 [← hsq]
            rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne',
              mul_one]
          rw [← mul_assoc, hinv]
  have hsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
  have hnorm_id := congrArg norm hid'
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, sq_abs]
    at hnorm_id
  rw [le_div_iff₀ hsq_pos, mul_comm, ← hnorm_id]
  exact hcs

private lemma summable_inv_sq_int :
    Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) := by
  have hs : Summable (fun n : ℤ ↦ 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two
  refine hs.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, one_div]

private lemma tsum_inv_sq_int_pos_eq :
    ∑' n : ℤ, (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) = Real.pi ^ 2 / 3 := by
  have h1 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (Int.cast (n : ℤ)) ^ 2) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two.congr_fun fun n ↦ by rw [Int.cast_natCast]
  have h2 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (Int.cast (-(n : ℤ))) ^ 2) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two.congr_fun fun n ↦ by rw [Int.cast_neg, Int.cast_natCast, neg_sq]
  have hsum : HasSum (fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 - (1 : ℝ) / ((0 : ℤ) : ℝ) ^ 2) :=
    HasSum.of_nat_of_neg (f := fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ 2) h1 h2
  have hcongr : (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) =
      fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
    ext n; by_cases hn : n = 0 <;> simp [hn, one_div]
  rw [hcongr, hsum.tsum_eq]
  norm_num
  ring

private lemma summable_fourierCoeffOn_of_contDiff_one {C : ℝ → ℝ}
    (hper : Function.Periodic C (2 * Real.pi)) (hC : ContDiff ℝ 1 C) :
    Summable (fun n : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ (C x : ℂ)) n‖) := by
  let f : ℝ → ℂ := fun x ↦ (C x : ℂ)
  have hf : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp hC
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hL2 : Summable (fun n : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ ^ 2) := by
    have hmem : MemLp (deriv f) ⊤ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hf.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 (2 * Real.pi)))
      exact MeasureTheory.memLp_top_of_bound (hf.continuous_deriv le_rfl).aestronglyMeasurable M
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hM x (Set.Ioc_subset_Icc_self hx))
    exact (hasSum_sq_fourierCoeffOn Real.two_pi_pos (hmem.mono_exponent le_top)).summable
  have h_inv_sq : Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) :=
    summable_inv_sq_int
  have hmajor : Summable (fun n : ℤ ↦
      if n = 0 then ‖fourierCoeffOn Real.two_pi_pos f 0‖
      else ‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ ^ 2 + ((n : ℝ) ^ 2)⁻¹) := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℤ ↦
        ‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ ^ 2 +
          if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹) (hL2.add h_inv_sq) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    simp only [hn, ite_false, Real.norm_of_nonneg (by positivity :
      0 ≤ ‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ ^ 2 + ((n : ℝ) ^ 2)⁻¹)]
    exact le_rfl
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmajor
  by_cases hn : n = 0
  · subst hn; simp [f]
  · simp only [hn, ite_false]
    have hid := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) hf
      (fun x ↦ by simp [f, hper x]) 0 n (j := 1) le_rfl
    have h0_eq : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    have hid' : fourierCoeffOn Real.two_pi_pos (deriv f) n =
        (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi)) *
          fourierCoeffOn Real.two_pi_pos f n := by
      have h1 : (iteratedDeriv 1 f) = deriv f := by ext x; rw [iteratedDeriv_one]
      have h3 : fourierCoeffOn (lt_add_of_pos_right 0 hT.out) (iteratedDeriv 1 f) n =
          fourierCoeffOn Real.two_pi_pos (deriv f) n := by
        rw [h1]
        simp only [fourierCoeffOn_eq_integral, sub_zero, h0_eq]
      have h4 : fourierCoeffOn (lt_add_of_pos_right 0 hT.out) f n =
          fourierCoeffOn Real.two_pi_pos f n := by
        simp only [fourierCoeffOn_eq_integral, sub_zero, h0_eq]
      rw [h3, h4, pow_one] at hid
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hid
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [show (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi)) = Complex.I * (n : ℂ) by
      field_simp [h2pi]] at hid'
    have hnorm := congrArg norm hid'
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hnorm
    have h1 : ‖fourierCoeffOn Real.two_pi_pos f n‖ =
        ‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ * |(n : ℝ)|⁻¹ := by
      have hn0 : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
      calc ‖fourierCoeffOn Real.two_pi_pos f n‖
          = (|(n : ℝ)| * ‖fourierCoeffOn Real.two_pi_pos f n‖) * |(n : ℝ)|⁻¹ := by
              field_simp [hn0]
        _ = ‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ * |(n : ℝ)|⁻¹ := by rw [← hnorm]
    change ‖fourierCoeffOn Real.two_pi_pos f n‖ ≤ _
    rw [h1]
    have hsq := sq_nonneg (‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ - |(n : ℝ)|⁻¹)
    rw [sub_sq, show (|(n : ℝ)|⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ by rw [inv_pow, sq_abs]] at hsq
    have hnn1 : 0 ≤ ‖fourierCoeffOn Real.two_pi_pos (deriv f) n‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
    linarith

private noncomputable def periodicRealToCircleMap {C : ℝ → ℝ}
    (hper : Function.Periodic C (2 * Real.pi)) (hC : Continuous C) :
    C(AddCircle (2 * Real.pi), ℂ) where
  toFun z := (hper.lift z : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (continuous_quot_lift _ (by simpa [Function.comp_def] using hC))

/-- **Spectral Poisson aliasing identity**: for a `2π`-periodic function `C` with summable
Fourier coefficients on `[0, 2π]`, the `N`-point trapezoidal moment $\gamma_h^N$ equals
$2\pi \sum_{m \equiv h \pmod N} \hat{C}(m)$. -/
theorem hasSum_discreteFourierCosineMoment {N : ℕ} (hN : 0 < N) {C : ℝ → ℝ}
    (hper : Function.Periodic C (2 * Real.pi)) (hC_cont : Continuous C)
    (hsumm : Summable (fun m : ℤ ↦ fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ (C x : ℂ)) m))
    (h : ℤ) :
    (discreteFourierCosineMoment N C h : ℂ) =
      (2 * Real.pi : ℂ) *
        ((∑' m : ℤ,
          if (N : ℤ) ∣ m - h then
            fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ (C x : ℂ)) m
          else 0).re : ℂ) := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f : ℝ → ℂ := fun x ↦ (C x : ℂ)
  let F : C(AddCircle (2 * Real.pi), ℂ) := periodicRealToCircleMap hper hC_cont
  have hF_coe : ∀ x : ℝ, F (x : AddCircle (2 * Real.pi)) = f x := fun _ ↦ rfl
  have hcoeff_eq : ∀ m : ℤ, fourierCoeff F m = fourierCoeffOn Real.two_pi_pos f m := fun m ↦ by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := 2 * Real.pi) 0 F m]
    have h0_eq : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    simp only [fourierCoeffOn_eq_integral, sub_zero, h0_eq, hF_coe]
  have hF_summ : Summable (fourierCoeff F) := by
    convert hsumm using 1; ext m; exact hcoeff_eq m
  have hpt : ∀ x : ℝ,
      HasSum (fun m : ℤ ↦ fourierCoeffOn Real.two_pi_pos f m * fourierMode m x) (f x) := by
    intro x
    have hs := has_pointwise_sum_fourier_series_of_summable hF_summ (x : AddCircle (2 * Real.pi))
    rw [hF_coe] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [hcoeff_eq, smul_eq_mul, fourierMode_eq_fourier_coe]
  have hgrid : ∀ j : Fin N,
      HasSum (fun m : ℤ ↦
        (2 * Real.pi : ℂ) * fourierCoeffOn Real.two_pi_pos f m *
          fourierMode (m - h) (2 * Real.pi * (j : ℝ) / N))
        ((2 * Real.pi * C (2 * Real.pi * (j : ℝ) / N) : ℂ) *
          fourierMode (-h) (2 * Real.pi * (j : ℝ) / N)) := fun j ↦ by
    have hm := ((hpt (2 * Real.pi * (j : ℝ) / N)).mul_left (2 * Real.pi : ℂ)).mul_right
      (fourierMode (-h) (2 * Real.pi * (j : ℝ) / N))
    refine hm.congr_fun fun m ↦ ?_
    have hexp : fourierMode m (2 * Real.pi * (j : ℝ) / N) *
        fourierMode (-h) (2 * Real.pi * (j : ℝ) / N) =
        fourierMode (m - h) (2 * Real.pi * (j : ℝ) / N) := by
      rw [← fourierMode_add, show m + -h = m - h by ring]
    calc (2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos f m *
            fourierMode (m - h) (2 * Real.pi * (j : ℝ) / N)
        = (2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos f m *
            (fourierMode m (2 * Real.pi * (j : ℝ) / N) *
              fourierMode (-h) (2 * Real.pi * (j : ℝ) / N)) := by rw [hexp]
      _ = (2 * (Real.pi : ℂ)) * (fourierCoeffOn Real.two_pi_pos f m *
            fourierMode m (2 * Real.pi * (j : ℝ) / N)) *
            fourierMode (-h) (2 * Real.pi * (j : ℝ) / N) := by ring
  have hsum_fin := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hgrid j
  have hquad_sum : HasSum (fun m : ℤ ↦
      (2 * Real.pi : ℂ) * fourierCoeffOn Real.two_pi_pos f m *
        ∑ j : Fin N, fourierMode (m - h) (2 * Real.pi * (j : ℝ) / N))
      (∑ j : Fin N, (2 * Real.pi * C (2 * Real.pi * (j : ℝ) / N) : ℂ) *
        fourierMode (-h) (2 * Real.pi * (j : ℝ) / N)) := by
    refine hsum_fin.congr_fun fun m ↦ ?_
    rw [Finset.mul_sum]
  have hswap := (hquad_sum.mul_left (N : ℂ)⁻¹).tsum_eq
  have hterm : (fun m : ℤ ↦
      (N : ℂ)⁻¹ * ((2 * Real.pi : ℂ) * fourierCoeffOn Real.two_pi_pos f m *
        ∑ j : Fin N, fourierMode (m - h) (2 * Real.pi * (j : ℝ) / N))) =
      fun m : ℤ ↦ (2 * Real.pi : ℂ) *
        if (N : ℤ) ∣ m - h then fourierCoeffOn Real.two_pi_pos f m else 0 := by
    ext m
    rw [sum_fourierMode_grid_mul N hN (m - h)]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    split_ifs
    · field_simp [hN0]
    · simp
  rw [hterm, tsum_mul_left] at hswap
  rw [discreteFourierCosineMoment_eq_re_quad N C h, ← hswap, Complex.mul_re]
  norm_num [Complex.ofReal_re, Complex.ofReal_im]
  rfl

private lemma re_fourierCoeffOn_eq_fourierCosineMoment_of_even_periodic {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ Real.pi) {C : ℝ → ℝ} (hper : Function.Periodic C (2 * Real.pi))
    (hC_cont : Continuous C)
    (hsupp : ∀ y ∈ Set.Icc (-Real.pi) Real.pi, δ < |y| → C y = 0) (h : ℤ) :
    (2 * Real.pi : ℝ) *
        (fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ (C x : ℂ)) h).re =
      fourierCosineMoment δ C (h : ℝ) := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, Complex.re_ofReal_mul]
  have hid_eq : (2 * Real.pi : ℝ) * ((1 / (2 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        _root_.fourier (T := 2 * Real.pi) (-h) (x : AddCircle (2 * Real.pi)) • (C x : ℂ)).re) =
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        _root_.fourier (T := 2 * Real.pi) (-h) (x : AddCircle (2 * Real.pi)) • (C x : ℂ)).re := by
    field_simp [h2pi_ne]
  rw [hid_eq]
  have hint_c : IntervalIntegrable (fun x : ℝ ↦
      _root_.fourier (T := 2 * Real.pi) (-h) (x : AddCircle (2 * Real.pi)) • (C x : ℂ))
      volume 0 (2 * Real.pi) :=
    (((_root_.fourier (-h)).continuous.comp (AddCircle.continuous_mk' _)).smul
      (Complex.continuous_ofReal.comp hC_cont)).intervalIntegrable _ _
  change Complex.reCLM (∫ x in (0 : ℝ)..(2 * Real.pi),
    _root_.fourier (T := 2 * Real.pi) (-h) (x : AddCircle (2 * Real.pi)) • (C x : ℂ)) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hint_c]
  have hreal : (fun x : ℝ ↦ Complex.reCLM
      (_root_.fourier (T := 2 * Real.pi) (-h) (x : AddCircle (2 * Real.pi)) • (C x : ℂ))) =
      fun x : ℝ ↦ C x * Real.cos ((h : ℝ) * x) := by
    ext x
    rw [← fourierMode_eq_fourier_coe, smul_eq_mul, fourierMode_def]
    have harg : Complex.I * ((-h : ℤ) : ℂ) * (x : ℂ) =
        ((-( (h : ℝ) * x ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_zero]
    rw [Real.cos_neg]; ring
  rw [hreal]
  let g : ℝ → ℝ := fun x ↦ C x * Real.cos ((h : ℝ) * x)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun x ↦ by
    dsimp [g]
    rw [hper x, mul_add]
    have h2 : (h : ℝ) * x + (h : ℝ) * (2 * Real.pi) = (h : ℝ) * x + (h : ℤ) * (2 * Real.pi) := rfl
    rw [h2, Real.cos_add_int_mul_two_pi]
  have hg_cont : Continuous g :=
    hC_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hshift := hg_per.intervalIntegral_add_eq (-Real.pi) 0
  have hper_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), g x = ∫ x in (-Real.pi)..Real.pi, g x := by
    rw [show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring,
      show (0 + 2 * Real.pi : ℝ) = 2 * Real.pi by ring] at hshift
    exact hshift.symm
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), C x * Real.cos ((h : ℝ) * x)) =
      ∫ x in (-Real.pi)..Real.pi, g x from hper_eq]
  have h1 : ∫ x in (-Real.pi)..Real.pi, g x =
      (∫ x in (-Real.pi)..(-δ), g x) + (∫ x in (-δ)..δ, g x) + ∫ x in δ..Real.pi, g x := by
    have ha : ∫ x in (-Real.pi)..δ, g x =
        (∫ x in (-Real.pi)..(-δ), g x) + ∫ x in (-δ)..δ, g x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) (-δ)) (hg_cont.intervalIntegrable (-δ) δ)).symm
    have hb : ∫ x in (-Real.pi)..Real.pi, g x =
        (∫ x in (-Real.pi)..δ, g x) + ∫ x in δ..Real.pi, g x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) δ) (hg_cont.intervalIntegrable δ Real.pi)).symm
    linarith
  have hzL : ∫ x in (-Real.pi)..(-δ), g x = 0 := by
    by_cases hpi : δ < Real.pi
    · have hCx_end : C (-δ) = 0 := by
        have ht : Tendsto (fun n : ℕ ↦ -δ - (Real.pi - δ) / ((n : ℝ) + 2)) atTop (𝓝 (-δ)) := by
          have ht0 : Tendsto (fun n : ℕ ↦ (Real.pi - δ) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
            have hnt : Tendsto (fun n : ℕ ↦ (n : ℝ) + (2 : ℝ)) atTop atTop :=
              tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
            simpa using (tendsto_const_nhds (x := Real.pi - δ)).mul
              (tendsto_inv_atTop_zero.comp hnt)
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := -δ)).sub ht0
        have hval : ∀ n : ℕ, C (-δ - (Real.pi - δ) / ((n : ℝ) + 2)) = 0 := fun n ↦ by
          have hpos_div : 0 < (Real.pi - δ) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.mpr hpi) (by positivity)
          have hle_div : (Real.pi - δ) / ((n : ℝ) + 2) < Real.pi - δ :=
            div_lt_self (sub_pos.mpr hpi) (by linarith)
          refine hsupp _ ⟨by linarith, by linarith⟩ ?_
          rw [abs_of_neg (by linarith)]; linarith
        exact tendsto_nhds_unique (hC_cont.continuousAt.tendsto.comp ht)
          ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hval n).symm)
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc
        fun x hx ↦ ?_)
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · simp [g, hCx_end]
      · have hCx : C x = 0 :=
          hsupp x ⟨by linarith [hx.1], by linarith [hx.2, hδ]⟩
            (by rw [abs_of_neg (by linarith [hx.2, hδ])]; linarith)
        simp [g, hCx]
    · have hdeq : δ = Real.pi := le_antisymm hδ_le (not_lt.mp hpi)
      rw [hdeq, intervalIntegral.integral_same]
  have hzR : ∫ x in δ..Real.pi, g x = 0 := by
    by_cases hpi : δ < Real.pi
    · have hCx_end : C δ = 0 := by
        have ht : Tendsto (fun n : ℕ ↦ δ + (Real.pi - δ) / ((n : ℝ) + 2)) atTop (𝓝 δ) := by
          have ht0 : Tendsto (fun n : ℕ ↦ (Real.pi - δ) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
            have hnt : Tendsto (fun n : ℕ ↦ (n : ℝ) + (2 : ℝ)) atTop atTop :=
              tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
            simpa using (tendsto_const_nhds (x := Real.pi - δ)).mul
              (tendsto_inv_atTop_zero.comp hnt)
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := δ)).add ht0
        have hval : ∀ n : ℕ, C (δ + (Real.pi - δ) / ((n : ℝ) + 2)) = 0 := fun n ↦ by
          have hpos_div : 0 < (Real.pi - δ) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.mpr hpi) (by positivity)
          have hle_div : (Real.pi - δ) / ((n : ℝ) + 2) < Real.pi - δ :=
            div_lt_self (sub_pos.mpr hpi) (by linarith)
          refine hsupp _ ⟨by linarith, by linarith⟩ ?_
          rw [abs_of_pos (by linarith)]; linarith
        exact tendsto_nhds_unique (hC_cont.continuousAt.tendsto.comp ht)
          ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hval n).symm)
      rw [intervalIntegral.integral_of_le hδ_le]
      refine MeasureTheory.integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc
        fun x hx ↦ ?_)
      have hCx : C x = 0 :=
        hsupp x ⟨by linarith [hx.1, hδ], hx.2⟩ (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1)
      simp [g, hCx]
    · have hdeq : δ = Real.pi := le_antisymm hδ_le (not_lt.mp hpi)
      rw [hdeq, intervalIntegral.integral_same]
  rw [h1, hzL, hzR, zero_add, add_zero, fourierCosineMoment_def]

/-- **Spectral approximation error for Fourier trigonometric polynomials**:
Let `N > 0` and `-N/2 ≤ h ≤ N/2` (`2 * |h| ≤ N`). Assume `C : ℝ → ℝ` is `2π`-periodic,
`ContDiff ℝ 2 C` (so `C'` is `C^1`, matching the `O(N⁻²)` decay), and vanishes outside
`[-δ, δ]` inside `[-π, π]`. Then
$$|\lambda(h) - \lambda_h^N| \le \frac{M}{N^2} \|C''\|_{L^2([0, 2\pi])}$$
with universal constant $M = \frac{8 \sqrt{2\pi} \pi^2}{3}$ independent of `N`, `h`, and `C`. -/
theorem abs_peridynamicFourierMultiplier_sub_discrete_le {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ Real.pi) {C : ℝ → ℝ}
    (hper : Function.Periodic C (2 * Real.pi)) (hC : ContDiff ℝ 2 C)
    (hsupp : ∀ y ∈ Set.Icc (-Real.pi) Real.pi, δ < |y| → C y = 0)
    {h : ℤ} (hh : 2 * |h| ≤ (N : ℤ)) :
    |peridynamicFourierMultiplier δ C (h : ℝ) - discreteFourierEigenvalue N C h| ≤
      (8 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
  have hC1 : ContDiff ℝ 1 C := hC.of_le (by norm_num)
  have hsumm_norm := summable_fourierCoeffOn_of_contDiff_one hper hC1
  have hsumm := hsumm_norm.of_norm
  have hC_int : IntervalIntegrable C volume (-δ) δ := hC.continuous.intervalIntegrable _ _
  rw [peridynamicFourierMultiplier_eq_sub hC_int, discreteFourierEigenvalue_def]
  have hmom_h := re_fourierCoeffOn_eq_fourierCosineMoment_of_even_periodic hδ hδ_le hper
    hC.continuous hsupp h
  have hmom_0 := re_fourierCoeffOn_eq_fourierCosineMoment_of_even_periodic hδ hδ_le hper
    hC.continuous hsupp 0
  have hmom_0' : horizonMass δ C =
      2 * Real.pi * (fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ (C x : ℂ)) 0).re := by
    simpa [fourierCosineMoment_zero] using hmom_0.symm
  let f : ℝ → ℂ := fun x ↦ (C x : ℂ)
  let c : ℤ → ℂ := fun m ↦ fourierCoeffOn Real.two_pi_pos f m
  have hsumm_c : Summable (fun m : ℤ ↦ ‖c m‖) := hsumm_norm
  have hbound_tail : ∀ k : ℤ, 2 * |k| ≤ (N : ℤ) →
      |2 * Real.pi * (c k).re - discreteFourierCosineMoment N C k| ≤
        (4 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
    intro k hk
    have hdk := hasSum_discreteFourierCosineMoment hN hper hC.continuous hsumm k
    have hdk_re : discreteFourierCosineMoment N C k =
        2 * Real.pi * (∑' m : ℤ, if (N : ℤ) ∣ m - k then c m else 0).re := by
      simpa using congrArg Complex.re hdk
    rw [hdk_re]
    let g : ℤ → ℂ := fun m ↦ if m = k then 0 else if (N : ℤ) ∣ m - k then c m else 0
    have hgsumm : Summable g :=
      Summable.of_norm_bounded_eventually (g := fun m ↦ ‖c m‖) hsumm_c
        (Filter.Eventually.of_forall fun m ↦ by dsimp [g]; split_ifs <;> simp)
    have hsplit_sum : (∑' m : ℤ, if (N : ℤ) ∣ m - k then c m else 0) = c k + ∑' m : ℤ, g m := by
      have hfun : (fun m : ℤ ↦ if (N : ℤ) ∣ m - k then c m else 0) =
          fun m : ℤ ↦ (if m = k then c k else 0) + g m := by
        ext m
        by_cases hmk : m = k
        · subst hmk; simp [g]
        · simp [g, hmk]
      have h1summ : Summable (fun m : ℤ ↦ if m = k then c k else 0) :=
        summable_of_ne_finset_zero (s := {k}) fun m hm ↦
          ite_eq_right_iff.mpr fun hmk ↦ (hm (by simpa using hmk)).elim
      rw [hfun, Summable.tsum_add h1summ hgsumm, tsum_ite_eq]
    have hre_split : (c k + ∑' m : ℤ, g m).re = (c k).re + (∑' m : ℤ, g m).re := by simp
    rw [hsplit_sum, hre_split]
    have hdiff_eq : 2 * Real.pi * (c k).re - 2 * Real.pi * ((c k).re + (∑' m : ℤ, g m).re) =
        -(2 * Real.pi * (∑' m : ℤ, g m).re) := by ring
    rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    have hre_norm : |(∑' m : ℤ, g m).re| ≤ ‖∑' m : ℤ, g m‖ := Complex.abs_re_le_norm _
    have htsum_norm : ‖∑' m : ℤ, g m‖ ≤ ∑' m : ℤ, ‖g m‖ := norm_tsum_le_tsum_norm hgsumm.norm
    let B : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2)
    let maj : ℤ → ℝ := fun q ↦
      if q = 0 then 0 else B * (4 / (N : ℝ) ^ 2) * ((q : ℝ) ^ 2)⁻¹
    have hmaj_summ : Summable maj :=
      (summable_inv_sq_int.mul_left (B * (4 / (N : ℝ) ^ 2))).congr fun q ↦ by
        dsimp [maj]; split_ifs <;> simp
    have hshift_eq : ∑' m : ℤ, ‖g m‖ = ∑' q : ℤ, ‖g (k + q * (N : ℤ))‖ := by
      have hsupp_sub : ∀ m : ℤ, g m ≠ 0 → ∃ q : ℤ, m = k + q * (N : ℤ) := by
        intro m hm
        have hdvd : (N : ℤ) ∣ m - k := by
          dsimp [g] at hm; by_contra hno; exact hm (by split_ifs <;> simp)
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨q, by linarith [mul_comm (N : ℤ) q]⟩
      let e : ℤ ≃ ℤ := Equiv.addLeft k
      have hts : ∑' m : ℤ, ‖g m‖ = ∑' m : ℤ, ‖g (k + m)‖ := (e.tsum_eq fun m ↦ ‖g m‖).symm
      rw [hts]
      have hsub_inj : Function.Injective (fun q : ℤ ↦ q * (N : ℤ)) :=
        fun q₁ q₂ hq ↦ mul_right_cancel₀ (by exact_mod_cast hN.ne') hq
      refine (Function.Injective.tsum_eq hsub_inj (fun m hm ↦ ?_)).symm
      have hgm : g (k + m) ≠ 0 := by simpa [norm_ne_zero_iff] using hm
      obtain ⟨q, hq⟩ := hsupp_sub (k + m) hgm
      exact ⟨q, by linarith⟩
    have hterm_le : ∀ q : ℤ, ‖g (k + q * (N : ℤ))‖ ≤ maj q := fun q ↦ by
      by_cases hq : q = 0
      · subst hq; simp [g, maj]
      · simp only [maj, hq, ite_false]
        have hmk_ne : k + q * (N : ℤ) ≠ k := fun heq ↦
          hq ((mul_eq_zero.mp (by omega : q * (N : ℤ) = 0)).resolve_right (by omega))
        have hdvd : (N : ℤ) ∣ (k + q * (N : ℤ)) - k := ⟨q, by ring⟩
        simp only [g, hmk_ne, ite_false, hdvd, ite_true]
        have hlow_real : |(q : ℝ)| * (N : ℝ) / 2 ≤ |((k + q * (N : ℤ) : ℤ) : ℝ)| := by
          have habs_q : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
          have hhk : |(k : ℝ)| ≤ (N : ℝ) / 2 := by
            have : (2 * |(k : ℝ)|) ≤ (N : ℝ) := by exact_mod_cast hk
            linarith
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have h1 : |(q : ℝ)| * (N : ℝ) - |(k : ℝ)| ≤ |((k + q * (N : ℤ) : ℤ) : ℝ)| := by
            have htri := abs_sub_abs_le_abs_sub ((q : ℝ) * (N : ℝ)) (-(k : ℝ))
            rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos hN_pos] at htri
            simpa [add_comm] using htri
          have h2 : |(q : ℝ)| * (N : ℝ) / 2 ≤ |(q : ℝ)| * (N : ℝ) - |(k : ℝ)| := by
            have hqN : (N : ℝ) ≤ |(q : ℝ)| * (N : ℝ) := by nlinarith
            linarith
          exact h2.trans h1
        have hq_pos : (0 : ℝ) < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hbd := fourierCoeffOn_periodic_le_of_contDiff_two hper hC (k + q * (N : ℤ)) (by
          intro h0
          rw [h0, Int.cast_zero, abs_zero] at hlow_real
          linarith [mul_pos hq_pos hN_pos])
        have hden : ((q : ℝ) ^ 2 * (N : ℝ) ^ 2 / 4) ≤ ((k + q * (N : ℤ) : ℤ) : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hlow_real 2
          rw [div_pow, mul_pow, sq_abs, sq_abs] at hsq
          linarith
        have hpos_den : 0 < (q : ℝ) ^ 2 * (N : ℝ) ^ 2 / 4 := by
          have hq0 : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          positivity
        calc ‖c (k + q * (N : ℤ))‖
            ≤ B / ((k + q * (N : ℤ) : ℤ) : ℝ) ^ 2 := hbd
          _ ≤ B / ((q : ℝ) ^ 2 * (N : ℝ) ^ 2 / 4) :=
              div_le_div_of_nonneg_left (by positivity) hpos_den hden
          _ = B * (4 / (N : ℝ) ^ 2) * ((q : ℝ) ^ 2)⁻¹ := by ring
    have hsum_le : ∑' q : ℤ, ‖g (k + q * (N : ℤ))‖ ≤ ∑' q : ℤ, maj q :=
      (hmaj_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum hterm_le
        hmaj_summ
    have hmaj_val : ∑' q : ℤ, maj q = B * (4 / (N : ℝ) ^ 2) * (Real.pi ^ 2 / 3) := by
      have heq : (fun q : ℤ ↦ maj q) = fun q : ℤ ↦
          (B * (4 / (N : ℝ) ^ 2)) * (if q = 0 then (0 : ℝ) else ((q : ℝ) ^ 2)⁻¹) := by
        ext q; dsimp [maj]; split_ifs <;> simp
      rw [heq, tsum_mul_left, tsum_inv_sq_int_pos_eq]
    calc 2 * Real.pi * |(∑' m : ℤ, g m).re|
        ≤ 2 * Real.pi * (∑' m : ℤ, ‖g m‖) := by gcongr; exact hre_norm.trans htsum_norm
      _ = 2 * Real.pi * (∑' q : ℤ, ‖g (k + q * (N : ℤ))‖) := by rw [hshift_eq]
      _ ≤ 2 * Real.pi * (B * (4 / (N : ℝ) ^ 2) * (Real.pi ^ 2 / 3)) := by
            gcongr; exact hsum_le.trans_eq hmaj_val
      _ = (4 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
            dsimp [B]
            have h2pi_sqrt : 2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹ =
                Real.sqrt (2 * Real.pi) := by
              have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
                Real.mul_self_sqrt Real.two_pi_pos.le
              calc 2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹
                  = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                      (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hsq]
                _ = Real.sqrt (2 * Real.pi) *
                      (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) := by ring
                _ = Real.sqrt (2 * Real.pi) := by
                      rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne', mul_one]
            calc 2 * Real.pi * (((Real.sqrt (2 * Real.pi))⁻¹ *
                    Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2)) *
                    (4 / (N : ℝ) ^ 2) * (Real.pi ^ 2 / 3))
                = (2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹) * (4 / (N : ℝ) ^ 2) *
                    (Real.pi ^ 2 / 3) *
                    Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by ring
              _ = Real.sqrt (2 * Real.pi) * (4 / (N : ℝ) ^ 2) * (Real.pi ^ 2 / 3) *
                    Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
                    rw [h2pi_sqrt]
              _ = (4 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
                    Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
                    ring
  have h0_bound := hbound_tail 0 (by simp)
  have hh_bound := hbound_tail h hh
  have htri : |horizonMass δ C - fourierCosineMoment δ C (h : ℝ) -
      (discreteHorizonMass N C - discreteFourierCosineMoment N C h)| ≤
      |horizonMass δ C - discreteHorizonMass N C| +
        |fourierCosineMoment δ C (h : ℝ) - discreteFourierCosineMoment N C h| := by
    rw [show horizonMass δ C - fourierCosineMoment δ C (h : ℝ) -
        (discreteHorizonMass N C - discreteFourierCosineMoment N C h) =
        (horizonMass δ C - discreteHorizonMass N C) -
        (fourierCosineMoment δ C (h : ℝ) - discreteFourierCosineMoment N C h) by ring]
    exact abs_sub _ _
  have hsum_bd : |2 * Real.pi * (c 0).re - discreteFourierCosineMoment N C 0| +
      |2 * Real.pi * (c h).re - discreteFourierCosineMoment N C h| ≤
      (8 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
    calc |2 * Real.pi * (c 0).re - discreteFourierCosineMoment N C 0| +
          |2 * Real.pi * (c h).re - discreteFourierCosineMoment N C h|
        ≤ (4 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) +
          (4 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) :=
          add_le_add h0_bound hh_bound
      _ = (8 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by ring
  rw [← hmom_0', hmom_h] at hsum_bd
  simpa only [discreteHorizonMass] using htri.trans hsum_bd

/-- Smooth `C²` compactly supported even nonnegative sextic micromodulus with horizon `δ = 1`. -/
def smoothSexticKernel (y : ℝ) : ℝ :=
  if |y| ≤ 1 then (1 - y ^ 2) ^ 3 else 0

theorem smoothSexticKernel_even : Function.Even smoothSexticKernel := fun y ↦ by
  simp [smoothSexticKernel, abs_neg]

theorem smoothSexticKernel_nonneg (y : ℝ) : 0 ≤ smoothSexticKernel y := by
  unfold smoothSexticKernel; split_ifs with h
  · have : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    exact pow_nonneg (by linarith) 3
  · exact le_rfl

theorem smoothSexticKernel_support {y : ℝ} (hy : 1 < |y|) : smoothSexticKernel y = 0 := by
  simp [smoothSexticKernel, not_le.mpr hy]

private lemma continuous_cutoff_unit_sextic {g : ℝ → ℝ} (hg : Continuous g) (hg1 : g 1 = 0)
    (hgm1 : g (-1) = 0) : Continuous (fun y : ℝ ↦ if |y| ≤ 1 then g y else 0) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  rcases lt_trichotomy |y| 1 with hy | hy | hy
  · have hev : (fun t : ℝ ↦ if |t| ≤ 1 then g t else 0) =ᶠ[𝓝 y] g := by
      filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with t ht
      simp [ht.le]
    exact hg.continuousAt.congr hev.symm
  · have hgy0 : g y = 0 := by rcases abs_eq (zero_le_one' ℝ) |>.mp hy with rfl | rfl <;> assumption
    have hval : (if |y| ≤ 1 then g y else 0) = 0 := by simp [hy.le, hgy0]
    rw [ContinuousAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ ‖g t - 0‖) (𝓝 y) (𝓝 0) := by
      simpa [hgy0] using ((hg.continuousAt (x := y)).tendsto.sub_const 0).norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hnorm
    split_ifs
    · exact le_rfl
    · simp
  · have hev : (fun t : ℝ ↦ if |t| ≤ 1 then g t else 0) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(continuous_abs.tendsto y).eventually (lt_mem_nhds hy)] with t ht
      simp [not_le.mpr ht]
    exact continuousAt_const.congr hev.symm

private lemma hasDerivAt_cutoff_unit_zero {f g g' : ℝ → ℝ}
    (hf_eq : ∀ y : ℝ, f y = if |y| ≤ 1 then g y else 0)
    (hg : ∀ y : ℝ, HasDerivAt g (g' y) y) (hg1 : g 1 = 0) (hgm1 : g (-1) = 0)
    (hg'1 : g' 1 = 0) (hg'm1 : g' (-1) = 0) :
    ∀ y : ℝ, HasDerivAt f (if |y| ≤ 1 then g' y else 0) y := by
  intro y
  rcases lt_trichotomy |y| 1 with hy | hy | hy
  · have hev : f =ᶠ[𝓝 y] g := by
      filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with t ht
      rw [hf_eq, ite_eq_left_iff.mpr fun hno ↦ (hno ht.le).elim]
    simpa [hy.le] using (hg y).congr_of_eventuallyEq hev
  · have hy_cases : y = 1 ∨ y = -1 := abs_eq (zero_le_one' ℝ) |>.mp hy
    have hgy0 : g y = 0 := by rcases hy_cases with rfl | rfl <;> assumption
    have hg'y0 : g' y = 0 := by rcases hy_cases with rfl | rfl <;> assumption
    have hf0 : f y = 0 := by
      rw [hf_eq, ite_eq_left_iff.mpr fun hno ↦ (hno hy.le).elim, hgy0]
    rw [ite_eq_left_iff.mpr fun hno ↦ (hno hy.le).elim, hg'y0, hasDerivAt_iff_isLittleO_nhds_zero]
    have hpo := hasDerivAt_iff_isLittleO_nhds_zero.mp (by simpa [hg'y0] using hg y)
    rw [Asymptotics.isLittleO_iff] at hpo ⊢
    intro c hc
    filter_upwards [hpo hc] with h hh
    refine le_trans ?_ hh
    rw [hf0, hgy0, sub_zero, sub_zero, smul_zero, hf_eq, Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs
    · exact le_rfl
    · rw [sub_self, abs_zero]; exact abs_nonneg _
  · have hev : f =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(continuous_abs.tendsto y).eventually (lt_mem_nhds hy)] with t ht
      rw [hf_eq, ite_eq_right_iff.mpr fun hle ↦ (lt_irrefl 1 (lt_of_lt_of_le ht hle)).elim]
    simpa [not_le.mpr hy] using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev

theorem contDiff_two_smoothSexticKernel : ContDiff ℝ 2 smoothSexticKernel := by
  let p : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ 3
  let p1 : ℝ → ℝ := fun t ↦ -6 * t * (1 - t ^ 2) ^ 2
  let p2 : ℝ → ℝ := fun t ↦ (30 * t ^ 2 - 6) * (1 - t ^ 2)
  have hp1 : ∀ y : ℝ, HasDerivAt p (p1 y) y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1; ring
    convert h1.pow 3 using 1; dsimp [p1]; ring
  have hp2 : ∀ y : ℝ, HasDerivAt p1 (p2 y) y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -6 * t) (-6) y := by
      simpa using (hasDerivAt_id y).const_mul (-6 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) (-4 * y * (1 - y ^ 2)) y := by
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y := by
        convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1; ring
      convert hsq.pow 2 using 1; ring
    convert h1.mul h2 using 1; dsimp [p2]; ring
  let d1 : ℝ → ℝ := fun y ↦ if |y| ≤ 1 then p1 y else 0
  let d2 : ℝ → ℝ := fun y ↦ if |y| ≤ 1 then p2 y else 0
  have hd1 : ∀ y : ℝ, HasDerivAt smoothSexticKernel (d1 y) y :=
    hasDerivAt_cutoff_unit_zero (fun _ ↦ rfl) hp1 (by norm_num [p]) (by norm_num [p])
      (by norm_num [p1]) (by norm_num [p1])
  have hd2 : ∀ y : ℝ, HasDerivAt d1 (d2 y) y :=
    hasDerivAt_cutoff_unit_zero (fun _ ↦ rfl) hp2 (by norm_num [p1]) (by norm_num [p1])
      (by norm_num [p2]) (by norm_num [p2])
  have hd2_cont : Continuous d2 :=
    continuous_cutoff_unit_sextic (by fun_prop) (by norm_num [p2]) (by norm_num [p2])
  have hd1_cd : ContDiff ℝ 1 d1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hd2 y).differentiableAt, ?_⟩
    rw [show deriv d1 = d2 from funext fun y ↦ (hd2 y).deriv]
    exact hd2_cont
  have hsuc : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) smoothSexticKernel := by
    change ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) smoothSexticKernel
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hd1 y).differentiableAt, by simp, ?_⟩
    rw [show deriv smoothSexticKernel = d1 from funext fun y ↦ (hd1 y).deriv]
    exact hd1_cd
  simpa using hsuc

/-- **Exact spectral convergence for the periodic extension of `smoothSexticKernel`**:
for `δ = 1`, any `N > 0`, and mode `2 * |h| ≤ N`, the `2π`-periodic `C²` extension of
`smoothSexticKernel` from `[-π, π)` to `ℝ` satisfies the explicit `O(N⁻²)` spectral convergence
bound. -/
theorem smoothSexticKernel_periodic_spectral_convergence {N : ℕ} (hN : 0 < N)
    {h : ℤ} (hh : 2 * |h| ≤ (N : ℤ)) :
    let C := fun x : ℝ ↦ smoothSexticKernel (toIcoMod Real.two_pi_pos (-Real.pi) x)
    |peridynamicFourierMultiplier 1 C (h : ℝ) - discreteFourierEigenvalue N C h| ≤
      (8 * Real.sqrt (2 * Real.pi) * (Real.pi ^ 2 / 3) / (N : ℝ) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), ‖iteratedDeriv 2 C x‖ ^ 2) := by
  intro C
  have hP : 0 < 2 * Real.pi := Real.two_pi_pos
  have hpi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hper : Function.Periodic C (2 * Real.pi) := fun x ↦ by
    dsimp [C]
    rw [show x + 2 * Real.pi = x + (1 : ℤ) • (2 * Real.pi) by simp, toIcoMod_add_zsmul]
  have hC_cd : ContDiff ℝ 2 C := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let k : ℤ := ⌊(x₀ + Real.pi) / (2 * Real.pi)⌋
    let z₀ : ℝ := x₀ - (k : ℝ) * (2 * Real.pi)
    have hlo : -Real.pi ≤ z₀ := by
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ x₀ + Real.pi :=
        (le_div_iff₀ hP).mp (Int.floor_le ((x₀ + Real.pi) / (2 * Real.pi)))
      dsimp [z₀]; linarith
    have hhi : z₀ < Real.pi := by
      have h2 : x₀ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((x₀ + Real.pi) / (2 * Real.pi)))
      dsimp [z₀]; linarith
    have hC_shift : ∀ x : ℝ, C x = C (x - (k : ℝ) * (2 * Real.pi)) := fun x ↦ by
      dsimp [C]
      have hmod := toIcoMod_add_zsmul hP (-Real.pi) (x - (k : ℝ) * (2 * Real.pi)) k
      rw [zsmul_eq_mul, sub_add_cancel] at hmod
      rw [hmod]
    rcases lt_or_eq_of_le hlo with hz_gt | hz_eq
    · have hev : C =ᶠ[𝓝 x₀] fun x ↦ smoothSexticKernel (x - (k : ℝ) * (2 * Real.pi)) := by
        have hnhds : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (x₀ - (k : ℝ) * (2 * Real.pi)) :=
          isOpen_Ioo.mem_nhds ⟨hz_gt, hhi⟩
        have hpre : (fun x : ℝ ↦ x - (k : ℝ) * (2 * Real.pi)) ⁻¹' Set.Ioo (-Real.pi) Real.pi ∈
            𝓝 x₀ :=
          (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds hnhds
        filter_upwards [hpre] with x hx
        rw [hC_shift x]
        dsimp [C]
        rw [(toIcoMod_eq_self hP).mpr ⟨hx.1.le, by linarith [hx.2]⟩]
      exact ((contDiff_two_smoothSexticKernel.comp
        (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
    · have hev : C =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
        rw [Metric.mem_ball, Real.dist_eq] at hx
        rw [hC_shift x]
        let u : ℝ := x - (k : ℝ) * (2 * Real.pi)
        have hu_dist : |u - (-Real.pi)| < 1 := by
          have hsub : u - (-Real.pi) = x - x₀ := by
            dsimp [u]; linarith [show x₀ - (k : ℝ) * (2 * Real.pi) = -Real.pi from hz_eq.symm]
          rwa [hsub]
        rcases le_or_gt (-Real.pi) u with hu_ge | hu_lt
        · have hu_lt_pi : u < Real.pi := by
            linarith [(abs_lt.mp hu_dist).2, Real.pi_gt_three]
          have hu_lt_neg1 : u < -1 := by
            linarith [(abs_lt.mp hu_dist).2, Real.pi_gt_three]
          dsimp [C]
          rw [(toIcoMod_eq_self hP).mpr ⟨hu_ge, by linarith⟩]
          exact smoothSexticKernel_support (by rw [abs_of_neg (by linarith)]; linarith)
        · have hu_mod : toIcoMod hP (-Real.pi) u = u + 2 * Real.pi := by
            have h1 := toIcoMod_add_zsmul hP (-Real.pi) u 1
            simp only [one_zsmul] at h1
            rw [← h1, (toIcoMod_eq_self hP).mpr]
            exact ⟨by linarith [(abs_lt.mp hu_dist).1, Real.pi_gt_three], by linarith⟩
          dsimp [C]
          rw [hu_mod]
          exact smoothSexticKernel_support (by
            rw [abs_of_pos (by linarith [(abs_lt.mp hu_dist).1, Real.pi_gt_three])]
            linarith [(abs_lt.mp hu_dist).1, Real.pi_gt_three])
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hsupp : ∀ y ∈ Set.Icc (-Real.pi) Real.pi, 1 < |y| → C y = 0 := fun y hy hy1 ↦ by
    rcases lt_or_eq_of_le hy.2 with hy_lt | rfl
    · have heq : C y = smoothSexticKernel y := by
        dsimp [C]
        rw [(toIcoMod_eq_self hP).mpr ⟨hy.1, by linarith⟩]
      rw [heq, smoothSexticKernel_support hy1]
    · have heq : C Real.pi = C (-Real.pi) := by
        simpa [hpi_eq] using hper (-Real.pi)
      rw [heq]
      dsimp [C]
      rw [(toIcoMod_eq_self hP).mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩]
      exact smoothSexticKernel_support
        (by rw [abs_of_neg (neg_lt_zero.mpr Real.pi_pos)]; linarith [Real.pi_gt_three])
  exact abs_peridynamicFourierMultiplier_sub_discrete_le hN zero_lt_one
    (by linarith [Real.pi_gt_three]) hper hC_cd hsupp hh

/-- **Counterexample to `O(N⁻²)` convergence under `C^1([0, 2π])` regularity alone**:
the constant micromodulus $C \equiv 1$ on $\mathbb{R}$ belongs to $C^\infty([0, 2\pi])$ and
is periodic with $\|C'\|_{L^2([0,2\pi])} = 0$, so any bound proportional to $\|C'\|_{L^2}$
vanishes for every `N`. Yet for horizon $\delta = \pi / 2$ (truncated to $[-\pi/2, \pi/2]$) and
$N = 2$, the continuous eigenvalue $\lambda(1) = \pi - 2 \approx 1.1416$ differs strictly from the
discrete eigenvalue $\lambda_1^2 = 2\pi \approx 6.2832$, showing that `O(N⁻²)` quadrature
convergence requires periodic `C²` regularity and depends on $\|C''\|_{L^2([0, 2\pi])}$ of the
periodic extension rather than $\|C'\|_{L^2([0, 2\pi])}$ alone. -/
theorem constant_kernel_discrete_error_ne_zero :
    let C : ℝ → ℝ := fun _ ↦ 1
    (∀ x : ℝ, deriv C x = 0) ∧
      peridynamicFourierMultiplier (Real.pi / 2) C 1 ≠ discreteFourierEigenvalue 2 C 1 := by
  intro C
  refine ⟨fun x ↦ by simp [C], ?_⟩
  have hper : peridynamicFourierMultiplier (Real.pi / 2) C 1 = Real.pi - 2 := by
    rw [peridynamicFourierMultiplier_eq_sub intervalIntegrable_const, horizonMass_def,
      fourierCosineMoment_def]
    simp only [one_mul, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one,
      integral_cos]
    rw [Real.sin_neg]
    have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    linarith
  have hdisc : discreteFourierEigenvalue 2 C 1 = 2 * Real.pi := by
    simp only [discreteFourierEigenvalue_def, discreteHorizonMass, discreteFourierCosineMoment_def,
      C, one_mul, Int.cast_zero, zero_mul, Real.cos_zero, mul_one, Int.cast_one,
      Fin.sum_univ_two, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Fin.val_one,
      Nat.cast_ofNat]
    have harg : (2 * Real.pi * ((1 : ℕ) : ℝ) / 2 : ℝ) = Real.pi := by norm_num
    rw [harg, Real.cos_pi]
    ring
  rw [hper, hdisc]
  linarith [Real.pi_pos]

end ConvergenceAnalysis

end Papers.arxiv_2105_14483
