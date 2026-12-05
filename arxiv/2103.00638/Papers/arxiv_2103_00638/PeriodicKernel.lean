module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, "Khavinson conjecture for hyperbolic harmonic
functions on the unit ball", arXiv:2103.00638 (v1), https://arxiv.org/abs/2103.00638. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Kernel Integral and Khavinson Angular Kernel

This module formalizes the general periodic kernel integral
$$\mathcal{I}_{a,b}(\gamma) =
  \int_{-\pi}^{\pi} (A - B \cos \theta)^a |\cos(\theta - \gamma)|^b \, d\theta$$
and its specialization to the Khavinson angular kernel
$$\mathcal{J}_q(r, \rho; \gamma) =
  \int_{-\pi}^{\pi} (1 + \rho^2 - 2 \rho r \cos \theta)^{(n-1)(q-1)}
    |\cos(\theta - \gamma)|^q \, d\theta$$
from Adel Khalfallah, Fathi Haggui, and Miodrag Mateljević, *Khavinson conjecture for hyperbolic
harmonic functions on the unit ball*, `arXiv:2103.00638v1`.

## Main declarations

- `Papers.arxiv_2103_00638.periodicKernelIntegral`: the periodic kernel integral
  $\mathcal{I}_{a,b}(\gamma)$, with `periodicKernelIntegral_def`.
- `Papers.arxiv_2103_00638.khavinsonAngularKernel`: the angular kernel
  $\mathcal{J}_q(r, \rho; \gamma)$, with `khavinsonAngularKernel_def` and
  `khavinsonAngularKernel_eq_integral`.
- Symmetry, special-exponent, positivity, bound, and continuity properties of
  `periodicKernelIntegral`:
  - `periodicKernelIntegral_eq_shift`,
  - `periodicKernelIntegral_add_pi`,
  - `periodic_periodicKernelIntegral`,
  - `periodicKernelIntegral_neg`,
  - `exists_mem_Icc_zero_pi_div_two_periodicKernelIntegral_eq`,
  - `periodicKernelIntegral_zero_left`,
  - `periodicKernelIntegral_one_left`,
  - `periodicKernelIntegral_nonneg`,
  - `abs_periodicKernelIntegral_le`,
  - `continuous_periodicKernelIntegral`.
- Parametric differentiation, folded derivative formula, sign lemmas, and monotonicity of
  `periodicKernelIntegral`:
  - `hasDerivAt_periodicKernelIntegral`,
  - `deriv_periodicKernelIntegral_eq`,
  - `deriv_periodicKernelIntegral_zero`,
  - `deriv_periodicKernelIntegral_pi_div_two`,
  - `abs_sin_sub_rpow_sub_abs_sin_add_rpow_neg`,
  - `add_mul_sin_rpow_sub_sub_mul_sin_rpow_neg`,
  - `add_mul_sin_rpow_sub_sub_mul_sin_rpow_pos`,
  - `periodicKernelIntegral_const_of_eq_zero_or_one`,
  - `strictMonoOn_periodicKernelIntegral_Icc`,
  - `periodicKernelIntegral_le_pi_div_two`,
  - `periodicKernelIntegral_zero_le`,
  - `strictAntiOn_periodicKernelIntegral_Icc`,
  - `periodicKernelIntegral_le_zero`,
  - `periodicKernelIntegral_pi_div_two_le`.
- Specialization to `khavinsonAngularKernel`:
  - `khavinsonAngularKernel_add_pi`,
  - `khavinsonAngularKernel_neg`,
  - `khavinsonAngularKernel_nonneg`,
  - `abs_khavinsonAngularKernel_le`,
  - `continuous_khavinsonAngularKernel`,
  - `continuous_khavinsonAngularKernel_fst`,
  - `continuousOn_khavinsonAngularKernel_Icc`,
  - `khavinsonAngularKernel_div_pred_eq`,
  - `khavinsonAngularKernel_const_of_eq`,
  - `strictMonoOn_khavinsonAngularKernel_Icc`,
  - `strictAntiOn_khavinsonAngularKernel_Icc`,
  - `khavinsonAngularKernel_le_pi_div_two`,
  - `khavinsonAngularKernel_zero_le`,
  - `khavinsonAngularKernel_le_zero`,
  - `khavinsonAngularKernel_pi_div_two_le`.

## Source correspondence

- Equation `(2.8)` (`main.tex`, lines 446–450):
  `Papers.arxiv_2103_00638.khavinsonAngularKernel`.
- Equation `(2.10)` and basic properties (`main.tex`, lines 468–479):
  `periodicKernelIntegral`, `periodicKernelIntegral_add_pi`, `periodicKernelIntegral_neg`.
- Monotonicity lemma for $\mathcal{I}_{a,b}$ and its proof (`main.tex`, lines 480–520):
  `periodicKernelIntegral_eq_shift`, `hasDerivAt_periodicKernelIntegral`,
  `deriv_periodicKernelIntegral_eq`, `periodicKernelIntegral_const_of_eq_zero_or_one`,
  `strictMonoOn_periodicKernelIntegral_Icc`, `periodicKernelIntegral_le_pi_div_two`,
  `strictAntiOn_periodicKernelIntegral_Icc`, `periodicKernelIntegral_le_zero`.
- Angular kernel corollary for $\mathcal{J}_q$ (`main.tex`, lines 522–530, 586):
  `khavinsonAngularKernel_div_pred_eq`, `khavinsonAngularKernel_const_of_eq`,
  `strictMonoOn_khavinsonAngularKernel_Icc`, `strictAntiOn_khavinsonAngularKernel_Icc`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2103_00638

/-! ### Definitions -/

/-- The periodic kernel integral
$\mathcal{I}_{a,b}(\gamma) =
  \int_{-\pi}^{\pi} (A - B \cos \theta)^a |\cos(\theta - \gamma)|^b \, d\theta$. -/
noncomputable def periodicKernelIntegral (A B a b γ : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, (A - B * Real.cos θ) ^ a * |Real.cos (θ - γ)| ^ b

/-- Explicit integral formula for `periodicKernelIntegral`. -/
theorem periodicKernelIntegral_def (A B a b γ : ℝ) :
    periodicKernelIntegral A B a b γ =
      ∫ θ in (-Real.pi)..Real.pi, (A - B * Real.cos θ) ^ a * |Real.cos (θ - γ)| ^ b := by
  rfl

/-- The Khavinson angular kernel
$\mathcal{J}_q(r, \rho; \gamma) =
  \int_{-\pi}^{\pi} (1 + \rho^2 - 2 \rho r \cos \theta)^{(n-1)(q-1)}
    |\cos(\theta - \gamma)|^q \, d\theta$. -/
noncomputable def khavinsonAngularKernel (n : ℕ) (q r ρ γ : ℝ) : ℝ :=
  periodicKernelIntegral (1 + ρ ^ 2) (2 * ρ * r) ((n - 1 : ℝ) * (q - 1)) q γ

/-- Definition of `khavinsonAngularKernel` in terms of `periodicKernelIntegral`. -/
theorem khavinsonAngularKernel_def (n : ℕ) (q r ρ γ : ℝ) :
    khavinsonAngularKernel n q r ρ γ =
      periodicKernelIntegral (1 + ρ ^ 2) (2 * ρ * r) ((n - 1 : ℝ) * (q - 1)) q γ := by
  rfl

/-- Explicit integral representation of `khavinsonAngularKernel` over $[-\pi, \pi]$. -/
theorem khavinsonAngularKernel_eq_integral (n : ℕ) (q r ρ γ : ℝ) :
    khavinsonAngularKernel n q r ρ γ =
      ∫ θ in (-Real.pi)..Real.pi,
        (1 + ρ ^ 2 - 2 * ρ * r * Real.cos θ) ^ ((n - 1 : ℝ) * (q - 1)) *
          |Real.cos (θ - γ)| ^ q := by
  rfl

/-! ### Private periodicity and positivity helpers -/

private lemma intervalIntegral_neg_pi_pi_shift {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (γ : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, f (θ + γ)) = ∫ θ in (-Real.pi)..Real.pi, f θ := by
  calc
    (∫ θ in (-Real.pi)..Real.pi, f (θ + γ))
      = ∫ θ in (-Real.pi + γ)..(Real.pi + γ), f θ :=
        intervalIntegral.integral_comp_add_right f γ
    _ = ∫ θ in (-Real.pi + γ)..(-Real.pi + γ + 2 * Real.pi), f θ := by
        congr 1; ring
    _ = ∫ θ in (-Real.pi)..(-Real.pi + 2 * Real.pi), f θ :=
        hf.intervalIntegral_add_eq (-Real.pi + γ) (-Real.pi)
    _ = ∫ θ in (-Real.pi)..Real.pi, f θ := by
        congr 1; ring

private lemma exists_mem_Icc_zero_pi_div_two_of_periodic_even {f : ℝ → ℝ}
    (hper : Function.Periodic f Real.pi) (heven : ∀ x, f (-x) = f x) (γ : ℝ) :
    ∃ γ₀ ∈ Icc 0 (Real.pi / 2), f γ = f γ₀ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let k : ℤ := ⌊γ / Real.pi⌋
  let u : ℝ := γ - k * Real.pi
  have hfu : f γ = f u := by
    have hshift : u + k • Real.pi = γ := by
      simp [u, zsmul_eq_mul]
    rw [← hshift]
    exact (hper.zsmul k) u
  have hu0 : 0 ≤ u := by
    have hk : (k : ℝ) ≤ γ / Real.pi := Int.floor_le (γ / Real.pi)
    have hmul : (k : ℝ) * Real.pi ≤ γ := (le_div_iff₀ hpi).mp hk
    linarith
  have hupi : u ≤ Real.pi := by
    have hk : γ / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one (γ / Real.pi)
    have hmul : γ < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp hk
    linarith
  rcases le_or_gt u (Real.pi / 2) with hle | hgt
  · exact ⟨u, ⟨hu0, hle⟩, hfu⟩
  · refine ⟨Real.pi - u, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hfu]
    have hrefl : f (Real.pi - u) = f u := by
      calc
        f (Real.pi - u) = f (-(Real.pi - u)) := (heven (Real.pi - u)).symm
        _ = f (u - Real.pi) := by ring_nf
        _ = f (u - Real.pi + Real.pi) := (hper (u - Real.pi)).symm
        _ = f u := by ring_nf
    exact hrefl.symm

private lemma sub_mul_cos_pos {A B : ℝ} (hBA : |B| < A) (θ : ℝ) :
    0 < A - B * Real.cos θ := by
  have h1 : B * Real.cos θ ≤ |B * Real.cos θ| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |B| * |Real.cos θ| ≤ |B| * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg B)
  linarith

private lemma add_mul_sin_pos {A B : ℝ} (hBA : |B| < A) (θ : ℝ) :
    0 < A + B * Real.sin θ := by
  have h1 : -|B * Real.sin θ| ≤ B * Real.sin θ := neg_abs_le _
  rw [abs_mul] at h1
  have h2 : |B| * |Real.sin θ| ≤ |B| * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg B)
  linarith

private lemma sub_mul_sin_pos {A B : ℝ} (hBA : |B| < A) (θ : ℝ) :
    0 < A - B * Real.sin θ := by
  have h1 : B * Real.sin θ ≤ |B * Real.sin θ| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |B| * |Real.sin θ| ≤ |B| * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg B)
  linarith

private lemma sub_le_sub_mul_cos {A B : ℝ} (θ : ℝ) :
    A - |B| ≤ A - B * Real.cos θ := by
  have h1 : B * Real.cos θ ≤ |B * Real.cos θ| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |B| * |Real.cos θ| ≤ |B| * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg B)
  linarith

private lemma sub_mul_cos_le_add {A B : ℝ} (θ : ℝ) :
    A - B * Real.cos θ ≤ A + |B| := by
  have h1 : -|B * Real.cos θ| ≤ B * Real.cos θ := neg_abs_le _
  rw [abs_mul] at h1
  have h2 : |B| * |Real.cos θ| ≤ |B| * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg B)
  linarith

private lemma rpow_le_max_of_mem_Icc {u x v : ℝ} (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v)
    (p : ℝ) : x ^ p ≤ max (u ^ p) (v ^ p) := by
  rcases le_or_gt 0 p with hp | hp
  · exact le_max_of_le_right (Real.rpow_le_rpow (hu.le.trans hux) hxv hp)
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos hu hux hp.le)

private lemma abs_cos_rpow_le_one {b : ℝ} (hb : 0 ≤ b) (θ : ℝ) :
    |Real.cos θ| ^ b ≤ 1 := by
  calc
    |Real.cos θ| ^ b ≤ (1 : ℝ) ^ b :=
      Real.rpow_le_rpow (abs_nonneg _) (Real.abs_cos_le_one θ) hb
    _ = 1 := Real.one_rpow b

private lemma continuous_shiftedIntegrand {A B : ℝ} (hBA : |B| < A) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) (γ : ℝ) :
    Continuous (fun θ : ℝ ↦ (A - B * Real.cos (θ + γ)) ^ a * |Real.cos θ| ^ b) := by
  have hbase : Continuous (fun θ : ℝ ↦ A - B * Real.cos (θ + γ)) := by fun_prop
  have hpow1 : Continuous (fun θ : ℝ ↦ (A - B * Real.cos (θ + γ)) ^ a) :=
    hbase.rpow_const fun θ ↦ Or.inl (sub_mul_cos_pos hBA (θ + γ)).ne'
  have hpow2 : Continuous (fun θ : ℝ ↦ |Real.cos θ| ^ b) :=
    (Real.continuous_cos.abs).rpow_const fun _ ↦ Or.inr hb
  exact hpow1.mul hpow2

/-! ### Basic properties of `periodicKernelIntegral` -/

/-- Translation of the integration variable by $\gamma$ using $2\pi$-periodicity of the
integrand. -/
theorem periodicKernelIntegral_eq_shift (A B a b γ : ℝ) :
    periodicKernelIntegral A B a b γ =
      ∫ θ in (-Real.pi)..Real.pi, (A - B * Real.cos (θ + γ)) ^ a * |Real.cos θ| ^ b := by
  let f : ℝ → ℝ := fun θ ↦ (A - B * Real.cos θ) ^ a * |Real.cos (θ - γ)| ^ b
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro θ
    dsimp [f]
    have h1 : Real.cos (θ + 2 * Real.pi) = Real.cos θ := Real.cos_add_two_pi θ
    have h2 : Real.cos (θ + 2 * Real.pi - γ) = Real.cos (θ - γ) := by
      rw [show θ + 2 * Real.pi - γ = (θ - γ) + 2 * Real.pi by ring]
      exact Real.cos_add_two_pi (θ - γ)
    rw [h1, h2]
  have hshift := intervalIntegral_neg_pi_pi_shift hf γ
  rw [periodicKernelIntegral_def, ← hshift]
  congr 1
  ext θ
  dsimp [f]
  rw [add_sub_cancel_right]

/-- The periodic kernel integral $\mathcal{I}_{a,b}(\gamma)$ is $\pi$-periodic in $\gamma$. -/
theorem periodicKernelIntegral_add_pi (A B a b γ : ℝ) :
    periodicKernelIntegral A B a b (γ + Real.pi) = periodicKernelIntegral A B a b γ := by
  rw [periodicKernelIntegral_def, periodicKernelIntegral_def]
  congr 1
  ext θ
  have hcos : |Real.cos (θ - (γ + Real.pi))| = |Real.cos (θ - γ)| := by
    rw [show θ - (γ + Real.pi) = (θ - γ) - Real.pi by ring, Real.cos_sub_pi, abs_neg]
  rw [hcos]

/-- `Function.Periodic` formulation of the $\pi$-periodicity of `periodicKernelIntegral`. -/
theorem periodic_periodicKernelIntegral (A B a b : ℝ) :
    Function.Periodic (periodicKernelIntegral A B a b) Real.pi :=
  periodicKernelIntegral_add_pi A B a b

/-- Shifting $\gamma$ by $-\pi$ leaves `periodicKernelIntegral` invariant. -/
theorem periodicKernelIntegral_sub_pi (A B a b γ : ℝ) :
    periodicKernelIntegral A B a b (γ - Real.pi) = periodicKernelIntegral A B a b γ :=
  (periodic_periodicKernelIntegral A B a b).sub_eq γ

/-- The periodic kernel integral $\mathcal{I}_{a,b}(\gamma)$ is an even function of $\gamma$. -/
theorem periodicKernelIntegral_neg (A B a b γ : ℝ) :
    periodicKernelIntegral A B a b (-γ) = periodicKernelIntegral A B a b γ := by
  have hcomp :
      (∫ θ in (-Real.pi)..Real.pi,
        (A - B * Real.cos (-θ)) ^ a * |Real.cos (-θ - γ)| ^ b) =
      ∫ θ in (-Real.pi)..Real.pi,
        (A - B * Real.cos θ) ^ a * |Real.cos (θ - γ)| ^ b := by
    simpa only [neg_neg] using
      intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun θ ↦ (A - B * Real.cos θ) ^ a * |Real.cos (θ - γ)| ^ b)
  rw [periodicKernelIntegral_def, periodicKernelIntegral_def, ← hcomp]
  congr 1
  ext θ
  have h1 : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ
  have h2 : Real.cos (-θ - γ) = Real.cos (θ - -γ) := by
    rw [show -θ - γ = -(θ - -γ) by ring, Real.cos_neg]
  rw [h1, h2]

/-- By $\pi$-periodicity and evenness, for every $\gamma \in \mathbb{R}$ there exists
$\gamma_0 \in [0, \pi / 2]$ at which `periodicKernelIntegral` takes the same value. -/
theorem exists_mem_Icc_zero_pi_div_two_periodicKernelIntegral_eq (A B a b γ : ℝ) :
    ∃ γ₀ ∈ Icc 0 (Real.pi / 2),
      periodicKernelIntegral A B a b γ = periodicKernelIntegral A B a b γ₀ :=
  exists_mem_Icc_zero_pi_div_two_of_periodic_even
    (periodic_periodicKernelIntegral A B a b) (periodicKernelIntegral_neg A B a b) γ

/-- When $a = 0$, $\mathcal{I}_{0,b}(\gamma)$ equals $\int_{-\pi}^{\pi} |\cos \theta|^b \, d\theta$,
independent of $A$, $B$, and $\gamma$. -/
theorem periodicKernelIntegral_zero_left (A B b γ : ℝ) :
    periodicKernelIntegral A B 0 b γ = ∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| ^ b := by
  rw [periodicKernelIntegral_eq_shift]
  simp [Real.rpow_zero]

/-- When $B = 0$, $\mathcal{I}_{a,b}(\gamma)$ factors as
$A^a \int_{-\pi}^{\pi} |\cos \theta|^b \, d\theta$, independent of $\gamma$. -/
theorem periodicKernelIntegral_zero_second (A a b γ : ℝ) :
    periodicKernelIntegral A 0 a b γ = A ^ a * ∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| ^ b := by
  rw [periodicKernelIntegral_eq_shift]
  simp [intervalIntegral.integral_const_mul]

/-- When $a = 1$ and $b \ge 0$, $\mathcal{I}_{1,b}(\gamma) =
A \int_{-\pi}^{\pi} |\cos \theta|^b \, d\theta$, independent of $B$ and $\gamma$. -/
theorem periodicKernelIntegral_one_left {b : ℝ} (hb : 0 ≤ b) (A B γ : ℝ) :
    periodicKernelIntegral A B 1 b γ = A * ∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| ^ b := by
  rw [periodicKernelIntegral_eq_shift]
  have hcos_int : IntervalIntegrable (fun θ : ℝ ↦ |Real.cos θ| ^ b) volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.abs).rpow_const fun _ ↦ Or.inr hb).intervalIntegrable _ _
  let h : ℝ → ℝ := fun θ ↦ Real.cos (θ + γ) * |Real.cos θ| ^ b
  have hh_cont : Continuous h := by
    refine Continuous.mul (by fun_prop) ?_
    exact (Real.continuous_cos.abs).rpow_const fun _ ↦ Or.inr hb
  have hh_anti : ∀ θ, h (θ + Real.pi) = -h θ := by
    intro θ
    dsimp [h]
    have hc1 : Real.cos (θ + Real.pi + γ) = -Real.cos (θ + γ) := by
      rw [show θ + Real.pi + γ = (θ + γ) + Real.pi by ring, Real.cos_add_pi]
    have hc2 : |Real.cos (θ + Real.pi)| = |Real.cos θ| := by
      rw [Real.cos_add_pi, abs_neg]
    rw [hc1, hc2, neg_mul]
  have hh_per : Function.Periodic h (2 * Real.pi) := by
    intro θ
    calc
      h (θ + 2 * Real.pi) = h (θ + Real.pi + Real.pi) := by ring_nf
      _ = -h (θ + Real.pi) := hh_anti (θ + Real.pi)
      _ = -(-h θ) := by rw [hh_anti θ]
      _ = h θ := neg_neg (h θ)
  have hh_zero : (∫ θ in (-Real.pi)..Real.pi, h θ) = 0 := by
    have hshift := intervalIntegral_neg_pi_pi_shift hh_per Real.pi
    have hneg : (∫ θ in (-Real.pi)..Real.pi, h (θ + Real.pi)) =
        -(∫ θ in (-Real.pi)..Real.pi, h θ) := by
      simp_rw [hh_anti, intervalIntegral.integral_neg]
    linarith
  have hrew : (fun θ : ℝ ↦ (A - B * Real.cos (θ + γ)) ^ (1 : ℝ) * |Real.cos θ| ^ b) =
      fun θ : ℝ ↦ A * |Real.cos θ| ^ b - B * h θ := by
    ext θ
    dsimp [h]
    rw [Real.rpow_one]
    ring
  rw [hrew, intervalIntegral.integral_sub (hcos_int.const_mul A)
    ((hh_cont.intervalIntegrable _ _).const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hh_zero]
  ring

/-- If $a = 0$ or $a = 1$ and $b \ge 0$, then $\gamma \mapsto \mathcal{I}_{a,b}(\gamma)$ is
constant on $\mathbb{R}$. -/
theorem periodicKernelIntegral_const_of_eq_zero_or_one {a b : ℝ} (ha : a = 0 ∨ a = 1)
    (hb : 0 ≤ b) (A B γ₁ γ₂ : ℝ) :
    periodicKernelIntegral A B a b γ₁ = periodicKernelIntegral A B a b γ₂ := by
  rcases ha with rfl | rfl
  · rw [periodicKernelIntegral_zero_left, periodicKernelIntegral_zero_left]
  · rw [periodicKernelIntegral_one_left hb, periodicKernelIntegral_one_left hb]

/-- For $0 \le B \le A$, the periodic kernel integral $\mathcal{I}_{a,b}(\gamma)$ is
nonnegative. -/
theorem periodicKernelIntegral_nonneg {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (a b γ : ℝ) :
    0 ≤ periodicKernelIntegral A B a b γ := by
  rw [periodicKernelIntegral_def]
  refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ ?_
  have hbase : 0 ≤ A - B * Real.cos θ := by
    have hcos : B * Real.cos θ ≤ B * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hB
    linarith
  exact mul_nonneg (Real.rpow_nonneg hbase a) (Real.rpow_nonneg (abs_nonneg _) b)

/-- Uniform upper bound on $|\mathcal{I}_{a,b}(\gamma)|$ when $|B| < A$ and $b \ge 0$. -/
theorem abs_periodicKernelIntegral_le {A B : ℝ} (hBA : |B| < A) (a : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (γ : ℝ) :
    |periodicKernelIntegral A B a b γ| ≤
      2 * Real.pi * max ((A - |B|) ^ a) ((A + |B|) ^ a) := by
  rw [periodicKernelIntegral_eq_shift]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let M : ℝ := max ((A - |B|) ^ a) ((A + |B|) ^ a)
  have hcont := continuous_shiftedIntegrand hBA a hb γ
  calc
    |∫ θ in (-Real.pi)..Real.pi, (A - B * Real.cos (θ + γ)) ^ a * |Real.cos θ| ^ b|
      ≤ ∫ θ in (-Real.pi)..Real.pi,
          |(A - B * Real.cos (θ + γ)) ^ a * |Real.cos θ| ^ b| :=
      intervalIntegral.abs_integral_le_integral_abs hpi
    _ ≤ ∫ _ in (-Real.pi)..Real.pi, M := by
      refine intervalIntegral.integral_mono_on hpi (hcont.abs.intervalIntegrable _ _)
        intervalIntegrable_const fun θ _ ↦ ?_
      have hpos : 0 < A - B * Real.cos (θ + γ) := sub_mul_cos_pos hBA (θ + γ)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos a),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) b)]
      have h1 : (A - B * Real.cos (θ + γ)) ^ a ≤ M :=
        rpow_le_max_of_mem_Icc (by linarith) (sub_le_sub_mul_cos (θ + γ))
          (sub_mul_cos_le_add (θ + γ)) a
      have h2 : |Real.cos θ| ^ b ≤ 1 := abs_cos_rpow_le_one hb θ
      have hM : 0 ≤ M :=
        (Real.rpow_nonneg (sub_pos.mpr hBA).le a).trans (le_max_left _ _)
      calc
        (A - B * Real.cos (θ + γ)) ^ a * |Real.cos θ| ^ b ≤ M * 1 :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (abs_nonneg _) b) hM
        _ = M := mul_one M
    _ = 2 * Real.pi * M := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- Continuity of $\gamma \mapsto \mathcal{I}_{a,b}(\gamma)$ when $|B| < A$ and $b \ge 0$. -/
theorem continuous_periodicKernelIntegral_of_abs_lt {A B : ℝ} (hBA : |B| < A) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : Continuous (periodicKernelIntegral A B a b) := by
  let f : ℝ → ℝ → ℝ := fun γ θ ↦ (A - B * Real.cos θ) ^ a * |Real.cos (θ - γ)| ^ b
  have hf : Continuous f.uncurry := by
    have hpow1 : Continuous (fun p : ℝ × ℝ ↦ (A - B * Real.cos p.2) ^ a) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ A - B * Real.cos p.2).rpow_const
        fun p ↦ Or.inl (sub_mul_cos_pos hBA p.2).ne'
    have hpow2 : Continuous (fun p : ℝ × ℝ ↦ |Real.cos (p.2 - p.1)| ^ b) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |Real.cos (p.2 - p.1)|).rpow_const
        fun _ ↦ Or.inr hb
    exact hpow1.mul hpow2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf (-Real.pi) Real.pi

/-- Continuity of $\gamma \mapsto \mathcal{I}_{a,b}(\gamma)$ when $0 \le B < A$ and $b \ge 0$. -/
theorem continuous_periodicKernelIntegral {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : Continuous (periodicKernelIntegral A B a b) :=
  continuous_periodicKernelIntegral_of_abs_lt (by rwa [abs_of_nonneg hB]) a hb

/-! ### Parametric derivative and folded integral formula -/

private lemma hasDerivAt_periodicKernelIntegral_of_abs_lt {A B : ℝ} (hBA : |B| < A) (a : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (γ₀ : ℝ) :
    HasDerivAt (periodicKernelIntegral A B a b)
      (a * B * ∫ θ in (-Real.pi)..Real.pi,
        Real.sin θ * (A - B * Real.cos θ) ^ (a - 1) * |Real.cos (θ - γ₀)| ^ b) γ₀ := by
  let F : ℝ → ℝ → ℝ := fun γ θ ↦ (A - B * Real.cos (θ + γ)) ^ a * |Real.cos θ| ^ b
  let F' : ℝ → ℝ → ℝ := fun γ θ ↦
    a * B * Real.sin (θ + γ) * (A - B * Real.cos (θ + γ)) ^ (a - 1) * |Real.cos θ| ^ b
  let M : ℝ := max ((A - |B|) ^ (a - 1)) ((A + |B|) ^ (a - 1))
  let bound : ℝ → ℝ := fun _ ↦ |a| * |B| * M
  have hF_cont : ∀ γ, Continuous (F γ) := fun γ ↦ continuous_shiftedIntegrand hBA a hb γ
  have hF'_cont : ∀ γ, Continuous (F' γ) := by
    intro γ
    have hpow1 : Continuous (fun θ : ℝ ↦ (A - B * Real.cos (θ + γ)) ^ (a - 1)) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ A - B * Real.cos (θ + γ)).rpow_const
        fun θ ↦ Or.inl (sub_mul_cos_pos hBA (θ + γ)).ne'
    have hpow2 : Continuous (fun θ : ℝ ↦ |Real.cos θ| ^ b) :=
      (Real.continuous_cos.abs).rpow_const fun _ ↦ Or.inr hb
    have hsin : Continuous (fun θ : ℝ ↦ a * B * Real.sin (θ + γ)) := by fun_prop
    exact (hsin.mul hpow1).mul hpow2
  have hdiff : ∀ θ γ, HasDerivAt (fun x ↦ F x θ) (F' γ θ) γ := by
    intro θ γ
    have hcos : HasDerivAt (fun x ↦ Real.cos (θ + x)) (-Real.sin (θ + γ) * 1) γ :=
      ((hasDerivAt_id γ).const_add θ).cos
    have hbase : HasDerivAt (fun x ↦ A - B * Real.cos (θ + x))
        (-(B * (-Real.sin (θ + γ) * 1))) γ :=
      (hcos.const_mul B).const_sub A
    have hrpow : HasDerivAt (fun x ↦ (A - B * Real.cos (θ + x)) ^ a)
        (-(B * (-Real.sin (θ + γ) * 1)) * a * (A - B * Real.cos (θ + γ)) ^ (a - 1)) γ :=
      hbase.rpow_const (Or.inl (sub_mul_cos_pos hBA (θ + γ)).ne')
    convert hrpow.mul_const (|Real.cos θ| ^ b) using 1
    dsimp [F']
    ring
  have hbound : ∀ θ γ, ‖F' γ θ‖ ≤ bound θ := by
    intro θ γ
    rw [Real.norm_eq_abs]
    dsimp [F', bound]
    have hpos : 0 < A - B * Real.cos (θ + γ) := sub_mul_cos_pos hBA (θ + γ)
    have hrpow_le : |(A - B * Real.cos (θ + γ)) ^ (a - 1)| ≤ M := by
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos (a - 1))]
      exact rpow_le_max_of_mem_Icc (by linarith) (sub_le_sub_mul_cos (θ + γ))
        (sub_mul_cos_le_add (θ + γ)) (a - 1)
    have hcos_le : |(|Real.cos θ| ^ b)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) b)]
      exact abs_cos_rpow_le_one hb θ
    have hM_nonneg : 0 ≤ M :=
      (Real.rpow_nonneg (sub_pos.mpr hBA).le (a - 1)).trans (le_max_left _ _)
    calc
      |a * B * Real.sin (θ + γ) * (A - B * Real.cos (θ + γ)) ^ (a - 1) * |Real.cos θ| ^ b|
        = (|a| * |B|) * |Real.sin (θ + γ)| *
            |(A - B * Real.cos (θ + γ)) ^ (a - 1)| * |(|Real.cos θ| ^ b)| := by
        simp only [abs_mul]
      _ ≤ (|a| * |B|) * 1 * M * 1 := by
        gcongr
        exact Real.abs_sin_le_one (θ + γ)
      _ = |a| * |B| * M := by ring
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (μ := volume) (a := -Real.pi) (b := Real.pi) (bound := bound)
    univ_mem
    (Eventually.of_forall fun γ ↦ (hF_cont γ).aestronglyMeasurable)
    ((hF_cont γ₀).intervalIntegrable _ _)
    (hF'_cont γ₀).aestronglyMeasurable
    (ae_of_all _ fun θ _ γ _ ↦ hbound θ γ)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ γ _ ↦ hdiff θ γ)).2
  have hfun_eq : (fun γ ↦ ∫ θ in (-Real.pi)..Real.pi, F γ θ) = periodicKernelIntegral A B a b := by
    ext γ
    exact (periodicKernelIntegral_eq_shift A B a b γ).symm
  rw [hfun_eq] at hdom
  let g : ℝ → ℝ := fun θ ↦
    Real.sin θ * (A - B * Real.cos θ) ^ (a - 1) * |Real.cos (θ - γ₀)| ^ b
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp [g]
    have h1 : Real.sin (θ + 2 * Real.pi) = Real.sin θ := Real.sin_add_two_pi θ
    have h2 : Real.cos (θ + 2 * Real.pi) = Real.cos θ := Real.cos_add_two_pi θ
    have h3 : Real.cos (θ + 2 * Real.pi - γ₀) = Real.cos (θ - γ₀) := by
      rw [show θ + 2 * Real.pi - γ₀ = (θ - γ₀) + 2 * Real.pi by ring]
      exact Real.cos_add_two_pi (θ - γ₀)
    rw [h1, h2, h3]
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi, F' γ₀ θ) =
      a * B * ∫ θ in (-Real.pi)..Real.pi, g θ := by
    have hF'_eq : F' γ₀ = fun θ ↦ (a * B) * g (θ + γ₀) := by
      ext θ
      dsimp [F', g]
      rw [add_sub_cancel_right]
      ring
    rw [hF'_eq, intervalIntegral.integral_const_mul, intervalIntegral_neg_pi_pi_shift hg_per γ₀]
  rwa [hint_eq] at hdom

/-- Differentiation under the integral sign for `periodicKernelIntegral` when $0 < B < A$ and
$b > 0$. -/
theorem hasDerivAt_periodicKernelIntegral {A B : ℝ} (hB : 0 < B) (hBA : B < A) (a : ℝ) {b : ℝ}
    (hb : 0 < b) (γ : ℝ) :
    HasDerivAt (periodicKernelIntegral A B a b)
      (a * B * ∫ θ in (-Real.pi)..Real.pi,
        Real.sin θ * (A - B * Real.cos θ) ^ (a - 1) * |Real.cos (θ - γ)| ^ b) γ :=
  hasDerivAt_periodicKernelIntegral_of_abs_lt (by rwa [abs_of_pos hB]) a hb.le γ

private lemma fold_deriv_integral {A B : ℝ} (hBA : |B| < A) (a : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (γ : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi,
        Real.sin θ * (A - B * Real.cos θ) ^ (a - 1) * |Real.cos (θ - γ)| ^ b) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ * ((A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1)) *
          (|Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b) := by
  let g : ℝ → ℝ := fun θ ↦
    Real.sin θ * (A - B * Real.cos θ) ^ (a - 1) * |Real.cos (θ - γ)| ^ b
  have hg_cont : Continuous g := by
    have hpow1 : Continuous (fun θ : ℝ ↦ (A - B * Real.cos θ) ^ (a - 1)) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ A - B * Real.cos θ).rpow_const
        fun θ ↦ Or.inl (sub_mul_cos_pos hBA θ).ne'
    have hpow2 : Continuous (fun θ : ℝ ↦ |Real.cos (θ - γ)| ^ b) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ |Real.cos (θ - γ)|).rpow_const fun _ ↦ Or.inr hb
    exact (Real.continuous_sin.mul hpow1).mul hpow2
  -- Step 1: fold `(-π)..π` onto `0..π`.
  have hstep1 : (∫ θ in (-Real.pi)..Real.pi, g θ) =
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ * ((A - B * Real.cos θ) ^ (a - 1) - (A + B * Real.cos θ) ^ (a - 1)) *
          |Real.cos (θ - γ)| ^ b := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
    have hsub : (∫ θ in (-Real.pi)..0, g θ) = ∫ θ in (0 : ℝ)..Real.pi, g (θ - Real.pi) := by
      calc
        (∫ θ in (-Real.pi)..0, g θ) = ∫ θ in ((0 : ℝ) - Real.pi)..(Real.pi - Real.pi), g θ := by
          congr 1 <;> ring
        _ = ∫ θ in (0 : ℝ)..Real.pi, g (θ - Real.pi) :=
          (intervalIntegral.integral_comp_sub_right g Real.pi).symm
    have hg_shift_cont : Continuous (fun θ : ℝ ↦ g (θ - Real.pi)) :=
      hg_cont.comp (continuous_id.sub continuous_const)
    rw [hsub, ← intervalIntegral.integral_add
      (hg_shift_cont.intervalIntegrable 0 Real.pi)
      (hg_cont.intervalIntegrable 0 Real.pi)]
    congr 1
    ext θ
    dsimp [g]
    have hc1 : Real.sin (θ - Real.pi) = -Real.sin θ := Real.sin_sub_pi θ
    have hc2 : A - B * Real.cos (θ - Real.pi) = A + B * Real.cos θ := by
      rw [Real.cos_sub_pi]; ring
    have hc3 : |Real.cos (θ - Real.pi - γ)| = |Real.cos (θ - γ)| := by
      rw [show θ - Real.pi - γ = (θ - γ) - Real.pi by ring, Real.cos_sub_pi, abs_neg]
    rw [hc1, hc2, hc3]
    ring
  -- Step 2: shift `0..π` to `(-π/2)..(π/2)` via `θ = u + π/2`.
  let K : ℝ → ℝ := fun θ ↦
    Real.sin θ * ((A - B * Real.cos θ) ^ (a - 1) - (A + B * Real.cos θ) ^ (a - 1)) *
      |Real.cos (θ - γ)| ^ b
  let H : ℝ → ℝ := fun u ↦
    Real.cos u * ((A + B * Real.sin u) ^ (a - 1) - (A - B * Real.sin u) ^ (a - 1)) *
      |Real.sin (u - γ)| ^ b
  have hstep2 : (∫ θ in (0 : ℝ)..Real.pi, K θ) =
      ∫ u in (-Real.pi / 2)..(Real.pi / 2), H u := by
    calc
      (∫ θ in (0 : ℝ)..Real.pi, K θ)
        = ∫ θ in (-Real.pi / 2 + Real.pi / 2)..(Real.pi / 2 + Real.pi / 2), K θ := by
          congr 1 <;> ring
      _ = ∫ u in (-Real.pi / 2)..(Real.pi / 2), K (u + Real.pi / 2) :=
          (intervalIntegral.integral_comp_add_right K (Real.pi / 2)).symm
      _ = ∫ u in (-Real.pi / 2)..(Real.pi / 2), H u := by
          congr 1
          ext u
          dsimp [K, H]
          have hs1 : Real.sin (u + Real.pi / 2) = Real.cos u := Real.sin_add_pi_div_two u
          have hs2 : A - B * Real.cos (u + Real.pi / 2) = A + B * Real.sin u := by
            rw [Real.cos_add_pi_div_two]; ring
          have hs3 : A + B * Real.cos (u + Real.pi / 2) = A - B * Real.sin u := by
            rw [Real.cos_add_pi_div_two]; ring
          have hs4 : |Real.cos (u + Real.pi / 2 - γ)| = |Real.sin (u - γ)| := by
            rw [show u + Real.pi / 2 - γ = (u - γ) + Real.pi / 2 by ring,
              Real.cos_add_pi_div_two, abs_neg]
          rw [hs1, hs2, hs3, hs4]
  -- Step 3: fold `(-π/2)..(π/2)` onto `0..(π/2)`.
  have hH_cont : Continuous H := by
    have hp1 : Continuous (fun u : ℝ ↦ (A + B * Real.sin u) ^ (a - 1)) :=
      (by fun_prop : Continuous fun u : ℝ ↦ A + B * Real.sin u).rpow_const
        fun u ↦ Or.inl (add_mul_sin_pos hBA u).ne'
    have hp2 : Continuous (fun u : ℝ ↦ (A - B * Real.sin u) ^ (a - 1)) :=
      (by fun_prop : Continuous fun u : ℝ ↦ A - B * Real.sin u).rpow_const
        fun u ↦ Or.inl (sub_mul_sin_pos hBA u).ne'
    have hp3 : Continuous (fun u : ℝ ↦ |Real.sin (u - γ)| ^ b) :=
      (by fun_prop : Continuous fun u : ℝ ↦ |Real.sin (u - γ)|).rpow_const fun _ ↦ Or.inr hb
    exact (Real.continuous_cos.mul (hp1.sub hp2)).mul hp3
  have hstep3 : (∫ u in (-Real.pi / 2)..(Real.pi / 2), H u) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ * ((A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1)) *
          (|Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (-Real.pi / 2) 0)
      (hH_cont.intervalIntegrable 0 (Real.pi / 2))]
    have hneg : (∫ u in (-Real.pi / 2)..0, H u) = ∫ θ in (0 : ℝ)..(Real.pi / 2), H (-θ) := by
      calc
        (∫ u in (-Real.pi / 2)..0, H u) = ∫ u in (-(Real.pi / 2))..(-(0 : ℝ)), H u := by
          congr 1 <;> ring
        _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), H (-θ) :=
          (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2) H).symm
    have hH_neg_cont : Continuous (fun θ : ℝ ↦ H (-θ)) := hH_cont.comp continuous_neg
    rw [hneg, ← intervalIntegral.integral_add
      (hH_neg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hH_cont.intervalIntegrable 0 (Real.pi / 2))]
    congr 1
    ext θ
    dsimp [H]
    have hn1 : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ
    have hn2 : A + B * Real.sin (-θ) = A - B * Real.sin θ := by rw [Real.sin_neg]; ring
    have hn3 : A - B * Real.sin (-θ) = A + B * Real.sin θ := by rw [Real.sin_neg]; ring
    have hn4 : |Real.sin (-θ - γ)| = |Real.sin (θ + γ)| := by
      rw [show -θ - γ = -(θ + γ) by ring, Real.sin_neg, abs_neg]
    rw [hn1, hn2, hn3, hn4]
    ring
  rw [hstep1, hstep2, hstep3]

/-- Folded integral formula for the derivative of `periodicKernelIntegral` on $[0, \pi / 2]$. -/
theorem deriv_periodicKernelIntegral_eq {A B : ℝ} (hB : 0 < B) (hBA : B < A) (a : ℝ) {b : ℝ}
    (hb : 0 < b) (γ : ℝ) :
    deriv (periodicKernelIntegral A B a b) γ =
      a * B * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ * ((A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1)) *
          (|Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b) := by
  rw [(hasDerivAt_periodicKernelIntegral hB hBA a hb γ).deriv,
    fold_deriv_integral (by rwa [abs_of_pos hB]) a hb.le γ]

/-- At $\gamma = 0$, the derivative of `periodicKernelIntegral` vanishes. -/
theorem deriv_periodicKernelIntegral_zero {A B : ℝ} (hB : 0 < B) (hBA : B < A) (a : ℝ) {b : ℝ}
    (hb : 0 < b) :
    deriv (periodicKernelIntegral A B a b) 0 = 0 := by
  rw [deriv_periodicKernelIntegral_eq hB hBA a hb 0]
  simp

/-- At $\gamma = \pi / 2$, the derivative of `periodicKernelIntegral` vanishes. -/
theorem deriv_periodicKernelIntegral_pi_div_two {A B : ℝ} (hB : 0 < B) (hBA : B < A) (a : ℝ)
    {b : ℝ} (hb : 0 < b) :
    deriv (periodicKernelIntegral A B a b) (Real.pi / 2) = 0 := by
  rw [deriv_periodicKernelIntegral_eq hB hBA a hb (Real.pi / 2)]
  have hzero : ∀ θ : ℝ,
      |Real.sin (θ - Real.pi / 2)| ^ b - |Real.sin (θ + Real.pi / 2)| ^ b = 0 := by
    intro θ
    rw [Real.sin_sub_pi_div_two, Real.sin_add_pi_div_two, abs_neg, sub_self]
  simp [hzero]

/-! ### Sign of the folded integrand factors and monotonicity of `periodicKernelIntegral` -/

/-- For $\theta, \gamma \in (0, \pi / 2)$ and $b > 0$, we have
$|\sin(\theta - \gamma)|^b - |\sin(\theta + \gamma)|^b < 0$. -/
theorem abs_sin_sub_rpow_sub_abs_sin_add_rpow_neg {θ γ b : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hγ : γ ∈ Ioo 0 (Real.pi / 2)) (hb : 0 < b) :
    |Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b < 0 := by
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hsin_γ : 0 < Real.sin γ :=
    Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2, Real.pi_pos])
  have hcos_γ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ.1, hγ.2], hγ.2⟩
  have hadd_pos : 0 < Real.sin (θ + γ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hγ.1]) (by linarith [hθ.2, hγ.2])
  have habs_lt : |Real.sin (θ - γ)| < |Real.sin (θ + γ)| := by
    rw [abs_of_pos hadd_pos, abs_lt]
    have hdiff : Real.sin (θ + γ) - Real.sin (θ - γ) = 2 * (Real.cos θ * Real.sin γ) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have hsum : Real.sin (θ + γ) + Real.sin (θ - γ) = 2 * (Real.sin θ * Real.cos γ) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have hp1 : 0 < Real.cos θ * Real.sin γ := mul_pos hcos_θ hsin_γ
    have hp2 : 0 < Real.sin θ * Real.cos γ := mul_pos hsin_θ hcos_γ
    constructor <;> linarith
  exact sub_neg.mpr (Real.rpow_lt_rpow (abs_nonneg _) habs_lt hb)

private lemma abs_sin_sub_rpow_sub_abs_sin_add_rpow_nonpos {θ γ b : ℝ}
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (hγ : γ ∈ Icc 0 (Real.pi / 2)) (hb : 0 ≤ b) :
    |Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b ≤ 0 := by
  have hsin_θ : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_θ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hsin_γ : 0 ≤ Real.sin γ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hγ.1 (by linarith [hγ.2, Real.pi_pos])
  have hcos_γ : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hγ.1, hγ.2], hγ.2⟩
  have hadd_nonneg : 0 ≤ Real.sin (θ + γ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, hγ.1]) (by linarith [hθ.2, hγ.2])
  have habs_le : |Real.sin (θ - γ)| ≤ |Real.sin (θ + γ)| := by
    rw [abs_of_nonneg hadd_nonneg, abs_le]
    have hdiff : Real.sin (θ + γ) - Real.sin (θ - γ) = 2 * (Real.cos θ * Real.sin γ) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have hsum : Real.sin (θ + γ) + Real.sin (θ - γ) = 2 * (Real.sin θ * Real.cos γ) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have hp1 : 0 ≤ Real.cos θ * Real.sin γ := mul_nonneg hcos_θ hsin_γ
    have hp2 : 0 ≤ Real.sin θ * Real.cos γ := mul_nonneg hsin_θ hcos_γ
    constructor <;> linarith
  exact sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg _) habs_le hb)

/-- For $0 < B < A$, $\theta \in (0, \pi / 2)$, and $a < 1$, we have
$(A + B \sin \theta)^{a - 1} - (A - B \sin \theta)^{a - 1} < 0$. -/
theorem add_mul_sin_rpow_sub_sub_mul_sin_rpow_neg {A B a θ : ℝ} (hB : 0 < B) (hBA : B < A)
    (ha : a < 1) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    (A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1) < 0 := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hsub_pos : 0 < A - B * Real.sin θ := by nlinarith
  have hlt : A - B * Real.sin θ < A + B * Real.sin θ := by nlinarith
  exact sub_neg.mpr (Real.rpow_lt_rpow_of_neg hsub_pos hlt (by linarith))

/-- For $0 < B < A$, $\theta \in (0, \pi / 2)$, and $1 < a$, we have
$0 < (A + B \sin \theta)^{a - 1} - (A - B \sin \theta)^{a - 1}$. -/
theorem add_mul_sin_rpow_sub_sub_mul_sin_rpow_pos {A B a θ : ℝ} (hB : 0 < B) (hBA : B < A)
    (ha : 1 < a) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < (A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1) := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hsub_pos : 0 ≤ A - B * Real.sin θ := by nlinarith
  have hlt : A - B * Real.sin θ < A + B * Real.sin θ := by nlinarith
  exact sub_pos.mpr (Real.rpow_lt_rpow hsub_pos hlt (by linarith))

private lemma continuous_foldedIntegrand {A B : ℝ} (hB : 0 < B) (hBA : B < A) (a : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (γ : ℝ) :
    Continuous (fun θ : ℝ ↦
      Real.cos θ * ((A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1)) *
        (|Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b)) := by
  have hAB : |B| < A := by rwa [abs_of_pos hB]
  have hp1 : Continuous (fun θ : ℝ ↦ (A + B * Real.sin θ) ^ (a - 1)) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ A + B * Real.sin θ).rpow_const
      fun θ ↦ Or.inl (add_mul_sin_pos hAB θ).ne'
  have hp2 : Continuous (fun θ : ℝ ↦ (A - B * Real.sin θ) ^ (a - 1)) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ A - B * Real.sin θ).rpow_const
      fun θ ↦ Or.inl (sub_mul_sin_pos hAB θ).ne'
  have hp3 : Continuous (fun θ : ℝ ↦ |Real.sin (θ - γ)| ^ b) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ |Real.sin (θ - γ)|).rpow_const fun _ ↦ Or.inr hb
  have hp4 : Continuous (fun θ : ℝ ↦ |Real.sin (θ + γ)| ^ b) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ |Real.sin (θ + γ)|).rpow_const fun _ ↦ Or.inr hb
  exact (Real.continuous_cos.mul (hp1.sub hp2)).mul (hp3.sub hp4)

private lemma deriv_periodicKernelIntegral_pos_of_mem_Ioo {A B a b γ : ℝ} (hB : 0 < B)
    (hBA : B < A) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hγ : γ ∈ Ioo 0 (Real.pi / 2)) :
    0 < deriv (periodicKernelIntegral A B a b) γ := by
  rw [deriv_periodicKernelIntegral_eq hB hBA a hb γ]
  refine mul_pos (mul_pos ha0 hB) ?_
  refine intervalIntegral.integral_pos (by positivity)
    (continuous_foldedIntegrand hB hBA a hb.le γ).continuousOn ?_ ?_
  · intro θ hθ
    have hθ_Icc : θ ∈ Icc 0 (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_Icc.1, hθ_Icc.2], hθ_Icc.2⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_Icc.1 (by linarith [hθ_Icc.2, Real.pi_pos])
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hrpow : (A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1) ≤ 0 := by
      refine sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith))
      · nlinarith
      · nlinarith
    have hsin_diff : |Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b ≤ 0 :=
      abs_sin_sub_rpow_sub_abs_sin_add_rpow_nonpos hθ_Icc ⟨hγ.1.le, hγ.2.le⟩ hb.le
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hcos hrpow) hsin_diff
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hpi4 : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi4.2⟩
    have hrpow := add_mul_sin_rpow_sub_sub_mul_sin_rpow_neg hB hBA ha1 hpi4
    have hsin_diff := abs_sin_sub_rpow_sub_abs_sin_add_rpow_neg hpi4 hγ hb
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcos hrpow) hsin_diff

private lemma deriv_periodicKernelIntegral_neg_of_mem_Ioo {A B a b γ : ℝ} (hB : 0 < B)
    (hBA : B < A) (ha1 : 1 < a) (hb : 0 < b) (hγ : γ ∈ Ioo 0 (Real.pi / 2)) :
    deriv (periodicKernelIntegral A B a b) γ < 0 := by
  rw [deriv_periodicKernelIntegral_eq hB hBA a hb γ]
  refine mul_neg_of_pos_of_neg (mul_pos (by linarith) hB) ?_
  rw [← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by positivity)
    (continuous_foldedIntegrand hB hBA a hb.le γ).neg.continuousOn ?_ ?_
  · intro θ hθ
    have hθ_Icc : θ ∈ Icc 0 (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_Icc.1, hθ_Icc.2], hθ_Icc.2⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_Icc.1 (by linarith [hθ_Icc.2, Real.pi_pos])
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hrpow : 0 ≤ (A + B * Real.sin θ) ^ (a - 1) - (A - B * Real.sin θ) ^ (a - 1) := by
      refine sub_nonneg.mpr (Real.rpow_le_rpow ?_ ?_ (by linarith))
      · nlinarith
      · nlinarith
    have hsin_diff : |Real.sin (θ - γ)| ^ b - |Real.sin (θ + γ)| ^ b ≤ 0 :=
      abs_sin_sub_rpow_sub_abs_sin_add_rpow_nonpos hθ_Icc ⟨hγ.1.le, hγ.2.le⟩ hb.le
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hcos hrpow) hsin_diff)
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hpi4 : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi4.2⟩
    have hrpow := add_mul_sin_rpow_sub_sub_mul_sin_rpow_pos hB hBA ha1 hpi4
    have hsin_diff := abs_sin_sub_rpow_sub_abs_sin_add_rpow_neg hpi4 hγ hb
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hcos hrpow) hsin_diff)

/-- If $0 < B < A$, $0 < a < 1$, and $b > 0$, then $\gamma \mapsto \mathcal{I}_{a,b}(\gamma)$ is
strictly increasing on $[0, \pi / 2]$. -/
theorem strictMonoOn_periodicKernelIntegral_Icc {A B a b : ℝ} (hB : 0 < B) (hBA : B < A)
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    StrictMonoOn (periodicKernelIntegral A B a b) (Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuous_periodicKernelIntegral hB.le hBA a hb.le).continuousOn ?_
  rw [interior_Icc]
  intro γ hγ
  exact deriv_periodicKernelIntegral_pos_of_mem_Ioo hB hBA ha0 ha1 hb hγ

/-- If $0 < B < A$, $1 < a$, and $b > 0$, then $\gamma \mapsto \mathcal{I}_{a,b}(\gamma)$ is
strictly decreasing on $[0, \pi / 2]$. -/
theorem strictAntiOn_periodicKernelIntegral_Icc {A B a b : ℝ} (hB : 0 < B) (hBA : B < A)
    (ha1 : 1 < a) (hb : 0 < b) :
    StrictAntiOn (periodicKernelIntegral A B a b) (Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    (continuous_periodicKernelIntegral hB.le hBA a hb.le).continuousOn ?_
  rw [interior_Icc]
  intro γ hγ
  exact deriv_periodicKernelIntegral_neg_of_mem_Ioo hB hBA ha1 hb hγ

/-- Global upper bound $\mathcal{I}_{a,b}(\gamma) \le \mathcal{I}_{a,b}(\pi / 2)$ for all
$\gamma \in \mathbb{R}$ when $0 \le B < A$, $0 \le a \le 1$, and $b > 0$. -/
theorem periodicKernelIntegral_le_pi_div_two {A B a b : ℝ} (hB : 0 ≤ B) (hBA : B < A)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 < b) (γ : ℝ) :
    periodicKernelIntegral A B a b γ ≤ periodicKernelIntegral A B a b (Real.pi / 2) := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [periodicKernelIntegral_zero_second, periodicKernelIntegral_zero_second]
  rcases ha0.eq_or_lt with rfl | ha0_pos
  · rw [periodicKernelIntegral_zero_left, periodicKernelIntegral_zero_left]
  rcases ha1.eq_or_lt with rfl | ha1_lt
  · rw [periodicKernelIntegral_one_left hb.le, periodicKernelIntegral_one_left hb.le]
  obtain ⟨γ₀, hγ₀, hγ_eq⟩ := exists_mem_Icc_zero_pi_div_two_periodicKernelIntegral_eq A B a b γ
  rw [hγ_eq]
  exact (strictMonoOn_periodicKernelIntegral_Icc hB_pos hBA ha0_pos ha1_lt hb).monotoneOn
    hγ₀ ⟨by positivity, le_rfl⟩ hγ₀.2

/-- Global lower bound $\mathcal{I}_{a,b}(0) \le \mathcal{I}_{a,b}(\gamma)$ for all
$\gamma \in \mathbb{R}$ when $0 \le B < A$, $0 \le a \le 1$, and $b > 0$. -/
theorem periodicKernelIntegral_zero_le {A B a b : ℝ} (hB : 0 ≤ B) (hBA : B < A)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 < b) (γ : ℝ) :
    periodicKernelIntegral A B a b 0 ≤ periodicKernelIntegral A B a b γ := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [periodicKernelIntegral_zero_second, periodicKernelIntegral_zero_second]
  rcases ha0.eq_or_lt with rfl | ha0_pos
  · rw [periodicKernelIntegral_zero_left, periodicKernelIntegral_zero_left]
  rcases ha1.eq_or_lt with rfl | ha1_lt
  · rw [periodicKernelIntegral_one_left hb.le, periodicKernelIntegral_one_left hb.le]
  obtain ⟨γ₀, hγ₀, hγ_eq⟩ := exists_mem_Icc_zero_pi_div_two_periodicKernelIntegral_eq A B a b γ
  rw [hγ_eq]
  exact (strictMonoOn_periodicKernelIntegral_Icc hB_pos hBA ha0_pos ha1_lt hb).monotoneOn
    ⟨le_rfl, by positivity⟩ hγ₀ hγ₀.1

/-- Global upper bound $\mathcal{I}_{a,b}(\gamma) \le \mathcal{I}_{a,b}(0)$ for all
$\gamma \in \mathbb{R}$ when $0 \le B < A$, $1 \le a$, and $b > 0$. -/
theorem periodicKernelIntegral_le_zero {A B a b : ℝ} (hB : 0 ≤ B) (hBA : B < A)
    (ha1 : 1 ≤ a) (hb : 0 < b) (γ : ℝ) :
    periodicKernelIntegral A B a b γ ≤ periodicKernelIntegral A B a b 0 := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [periodicKernelIntegral_zero_second, periodicKernelIntegral_zero_second]
  rcases ha1.eq_or_lt with rfl | ha1_gt
  · rw [periodicKernelIntegral_one_left hb.le, periodicKernelIntegral_one_left hb.le]
  obtain ⟨γ₀, hγ₀, hγ_eq⟩ := exists_mem_Icc_zero_pi_div_two_periodicKernelIntegral_eq A B a b γ
  rw [hγ_eq]
  exact (strictAntiOn_periodicKernelIntegral_Icc hB_pos hBA ha1_gt hb).antitoneOn
    ⟨le_rfl, by positivity⟩ hγ₀ hγ₀.1

/-- Global lower bound $\mathcal{I}_{a,b}(\pi / 2) \le \mathcal{I}_{a,b}(\gamma)$ for all
$\gamma \in \mathbb{R}$ when $0 \le B < A$, $1 \le a$, and $b > 0$. -/
theorem periodicKernelIntegral_pi_div_two_le {A B a b : ℝ} (hB : 0 ≤ B) (hBA : B < A)
    (ha1 : 1 ≤ a) (hb : 0 < b) (γ : ℝ) :
    periodicKernelIntegral A B a b (Real.pi / 2) ≤ periodicKernelIntegral A B a b γ := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [periodicKernelIntegral_zero_second, periodicKernelIntegral_zero_second]
  rcases ha1.eq_or_lt with rfl | ha1_gt
  · rw [periodicKernelIntegral_one_left hb.le, periodicKernelIntegral_one_left hb.le]
  obtain ⟨γ₀, hγ₀, hγ_eq⟩ := exists_mem_Icc_zero_pi_div_two_periodicKernelIntegral_eq A B a b γ
  rw [hγ_eq]
  exact (strictAntiOn_periodicKernelIntegral_Icc hB_pos hBA ha1_gt hb).antitoneOn
    hγ₀ ⟨by positivity, le_rfl⟩ hγ₀.2

/-! ### Specialization to `khavinsonAngularKernel` -/

private lemma two_mul_lt_one_add_sq {r ρ : ℝ} (hr : r ∈ Icc 0 1) (hρ : ρ ∈ Ico 0 1) :
    2 * ρ * r < 1 + ρ ^ 2 := by
  have h1 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith [hρ.2])
  have h2 : 0 ≤ 2 * ρ * (1 - r) := mul_nonneg (mul_nonneg zero_le_two hρ.1) (by linarith [hr.2])
  nlinarith

private lemma abs_two_mul_lt_one_add_sq {r ρ : ℝ} (hr : r ∈ Icc 0 1) (hρ : |ρ| < 1) :
    |2 * ρ * r| < 1 + ρ ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hr.1]
  have h1 : 0 < (1 - |ρ|) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 ≤ 2 * |ρ| * (1 - r) :=
    mul_nonneg (mul_nonneg zero_le_two (abs_nonneg ρ)) (by linarith [hr.2])
  have hsq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
  nlinarith

/-- The Khavinson angular kernel $\mathcal{J}_q(r, \rho; \gamma)$ is $\pi$-periodic in $\gamma$. -/
theorem khavinsonAngularKernel_add_pi (n : ℕ) (q r ρ γ : ℝ) :
    khavinsonAngularKernel n q r ρ (γ + Real.pi) = khavinsonAngularKernel n q r ρ γ :=
  periodicKernelIntegral_add_pi _ _ _ _ γ

/-- The Khavinson angular kernel $\mathcal{J}_q(r, \rho; \gamma)$ is an even function of
$\gamma$. -/
theorem khavinsonAngularKernel_neg (n : ℕ) (q r ρ γ : ℝ) :
    khavinsonAngularKernel n q r ρ (-γ) = khavinsonAngularKernel n q r ρ γ :=
  periodicKernelIntegral_neg _ _ _ _ γ

/-- Nonnegativity of `khavinsonAngularKernel` for $r \in [0, 1]$ and $\rho \ge 0$. -/
theorem khavinsonAngularKernel_nonneg (n : ℕ) (q : ℝ) {r ρ : ℝ} (hr : r ∈ Icc 0 1)
    (hρ : 0 ≤ ρ) (γ : ℝ) :
    0 ≤ khavinsonAngularKernel n q r ρ γ := by
  rw [khavinsonAngularKernel_def]
  refine periodicKernelIntegral_nonneg (mul_nonneg (mul_nonneg zero_le_two hρ) hr.1) ?_ _ _ γ
  have h1 : 0 ≤ (1 - ρ) ^ 2 := sq_nonneg (1 - ρ)
  have h2 : 0 ≤ 2 * ρ * (1 - r) :=
    mul_nonneg (mul_nonneg zero_le_two hρ) (by linarith [hr.2])
  nlinarith

/-- Uniform $r$-independent and $\gamma$-independent upper bound on
$|\mathcal{J}_q(r, \rho; \gamma)|$ for $r \in [0, 1]$, $|\rho| < 1$, and $q \ge 0$. -/
theorem abs_khavinsonAngularKernel_le (n : ℕ) {q r ρ : ℝ} (hq : 0 ≤ q) (hr : r ∈ Icc 0 1)
    (hρ : |ρ| < 1) (γ : ℝ) :
    |khavinsonAngularKernel n q r ρ γ| ≤
      2 * Real.pi *
        max (((1 - |ρ|) ^ 2) ^ ((n - 1 : ℝ) * (q - 1)))
          (((1 + |ρ|) ^ 2) ^ ((n - 1 : ℝ) * (q - 1))) := by
  rw [khavinsonAngularKernel_def]
  have hBA : |2 * ρ * r| < 1 + ρ ^ 2 := abs_two_mul_lt_one_add_sq hr hρ
  refine (abs_periodicKernelIntegral_le hBA ((n - 1 : ℝ) * (q - 1)) hq γ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlow_pos : 0 < (1 - |ρ|) ^ 2 := sq_pos_of_pos (by linarith)
  have hsq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
  have habs : |2 * ρ * r| ≤ 2 * |ρ| := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hr.1]
    nlinarith [hr.2, abs_nonneg ρ]
  have hlow : (1 - |ρ|) ^ 2 ≤ 1 + ρ ^ 2 - |2 * ρ * r| := by nlinarith
  have hhigh : 1 + ρ ^ 2 + |2 * ρ * r| ≤ (1 + |ρ|) ^ 2 := by nlinarith
  exact max_le
    (rpow_le_max_of_mem_Icc hlow_pos hlow (by linarith [abs_nonneg (2 * ρ * r)]) _)
    (rpow_le_max_of_mem_Icc hlow_pos (by linarith [abs_nonneg (2 * ρ * r)]) hhigh _)

/-- Joint continuity of `(r, ρ, γ) ↦ khavinsonAngularKernel n q r ρ γ` when $n \ge 1$ and
$q \ge 1$. -/
theorem continuous_khavinsonAngularKernel {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 ≤ q) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ khavinsonAngularKernel n q p.1 p.2.1 p.2.2) := by
  simp_rw [khavinsonAngularKernel_eq_integral]
  have ha : 0 ≤ (n - 1 : ℝ) * (q - 1) := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact mul_nonneg (by linarith) (by linarith)
  have hq0 : 0 ≤ q := by linarith
  let f : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p θ ↦
    (1 + p.2.1 ^ 2 - 2 * p.2.1 * p.1 * Real.cos θ) ^ ((n - 1 : ℝ) * (q - 1)) *
      |Real.cos (θ - p.2.2)| ^ q
  have h_r : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ x.1.1) := continuous_fst.comp continuous_fst
  have h_ρ : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ x.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have h_γ : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ x.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have h_θ : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ x.2) := continuous_snd
  have hc1 : Continuous (fun _ : (ℝ × ℝ × ℝ) × ℝ ↦ (1 : ℝ)) := continuous_const
  have hc2 : Continuous (fun _ : (ℝ × ℝ × ℝ) × ℝ ↦ (2 : ℝ)) := continuous_const
  have hbase : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ ↦
      1 + x.1.2.1 ^ 2 - 2 * x.1.2.1 * x.1.1 * Real.cos x.2) :=
    (hc1.add (h_ρ.pow 2)).sub (((hc2.mul h_ρ).mul h_r).mul (Real.continuous_cos.comp h_θ))
  have hf : Continuous f.uncurry :=
    (hbase.rpow_const fun _ ↦ Or.inr ha).mul
      ((Real.continuous_cos.comp (h_θ.sub h_γ)).abs.rpow_const fun _ ↦ Or.inr hq0)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf (-Real.pi) Real.pi

/-- Continuity of `r ↦ khavinsonAngularKernel n q r ρ γ` on $\mathbb{R}$ when $n \ge 1$ and
$q \ge 1$. -/
theorem continuous_khavinsonAngularKernel_fst {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 ≤ q)
    (ρ γ : ℝ) : Continuous (fun r ↦ khavinsonAngularKernel n q r ρ γ) := by
  have hmap : Continuous (fun r : ℝ ↦ (r, (ρ, γ))) :=
    continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have hcomp : Continuous
      ((fun p : ℝ × ℝ × ℝ ↦ khavinsonAngularKernel n q p.1 p.2.1 p.2.2) ∘
        fun r : ℝ ↦ (r, (ρ, γ))) :=
    Continuous.comp (continuous_khavinsonAngularKernel hn hq) hmap
  simpa only [Function.comp_def] using hcomp

/-- Continuity of `r ↦ khavinsonAngularKernel n q r ρ γ` on $[0, 1]$ for all $n \in \mathbb{N}$,
$q \ge 0$, and $|\rho| < 1$. -/
theorem continuousOn_khavinsonAngularKernel_Icc (n : ℕ) {q ρ : ℝ} (hq : 0 ≤ q) (hρ : |ρ| < 1)
    (γ : ℝ) : ContinuousOn (fun r ↦ khavinsonAngularKernel n q r ρ γ) (Icc 0 1) := by
  simp_rw [khavinsonAngularKernel_eq_integral]
  let g : Icc (0 : ℝ) 1 → ℝ → ℝ := fun r θ ↦
    (1 + ρ ^ 2 - 2 * ρ * (r : ℝ) * Real.cos θ) ^ ((n - 1 : ℝ) * (q - 1)) *
      |Real.cos (θ - γ)| ^ q
  have h_r : Continuous (fun x : Icc (0 : ℝ) 1 × ℝ ↦ (x.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h_θ : Continuous (fun x : Icc (0 : ℝ) 1 × ℝ ↦ x.2) := continuous_snd
  have hcA : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ ↦ 1 + ρ ^ 2) := continuous_const
  have hcB : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ ↦ 2 * ρ) := continuous_const
  have hcγ : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ ↦ γ) := continuous_const
  have hbase : Continuous (fun x : Icc (0 : ℝ) 1 × ℝ ↦
      1 + ρ ^ 2 - 2 * ρ * (x.1 : ℝ) * Real.cos x.2) :=
    hcA.sub ((hcB.mul h_r).mul (Real.continuous_cos.comp h_θ))
  have hg : Continuous g.uncurry := by
    have hp1 : Continuous (fun x : Icc (0 : ℝ) 1 × ℝ ↦
        (1 + ρ ^ 2 - 2 * ρ * (x.1 : ℝ) * Real.cos x.2) ^ ((n - 1 : ℝ) * (q - 1))) :=
      hbase.rpow_const fun x ↦
        Or.inl (sub_mul_cos_pos (abs_two_mul_lt_one_add_sq x.1.2 hρ) x.2).ne'
    have hp2 : Continuous (fun x : Icc (0 : ℝ) 1 × ℝ ↦ |Real.cos (x.2 - γ)| ^ q) :=
      (Real.continuous_cos.comp (h_θ.sub hcγ)).abs.rpow_const fun _ ↦ Or.inr hq
    exact hp1.mul hp2
  rw [continuousOn_iff_continuous_domRestrict]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg (-Real.pi) Real.pi

private lemma integral_abs_cos_rpow_neg_pi_pi {b : ℝ} (hb : 0 ≤ b) :
    (∫ θ in (-Real.pi)..Real.pi, |Real.cos θ| ^ b) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ b := by
  let c : ℝ → ℝ := fun θ ↦ |Real.cos θ| ^ b
  have hc : Continuous c := (Real.continuous_cos.abs).rpow_const fun _ ↦ Or.inr hb
  have h1 : (∫ θ in (-Real.pi)..Real.pi, c θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, c θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
    have hneg : (∫ θ in (-Real.pi)..0, c θ) = ∫ θ in (0 : ℝ)..Real.pi, c θ := by
      calc
        (∫ θ in (-Real.pi)..0, c θ) = ∫ θ in (-Real.pi)..(-(0 : ℝ)), c θ := by
          congr 1; ring
        _ = ∫ θ in (0 : ℝ)..Real.pi, c (-θ) :=
          (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) c).symm
        _ = ∫ θ in (0 : ℝ)..Real.pi, c θ := by
          congr 1; ext θ; simp [c, Real.cos_neg]
    rw [hneg]
    ring
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, c θ) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hsub : (∫ θ in (Real.pi / 2)..Real.pi, c θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ := by
      calc
        (∫ θ in (Real.pi / 2)..Real.pi, c θ)
          = ∫ θ in (Real.pi - Real.pi / 2)..(Real.pi - 0), c θ := by
            congr 1 <;> ring
        _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), c (Real.pi - θ) :=
            (intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) c Real.pi).symm
        _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ := by
            congr 1; ext θ; simp [c, Real.cos_pi_sub]
    rw [hsub]
    ring
  have h3 : (∫ θ in (0 : ℝ)..(Real.pi / 2), c θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ b := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    dsimp [c]
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hθ.2], hθ.2⟩)]
  calc
    (∫ θ in (-Real.pi)..Real.pi, c θ) = 2 * (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), c θ) := by
      rw [h1, h2]
    _ = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ b := by
      rw [h3]; ring

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) - 1 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

/-- At the critical exponent $q = \frac{n}{n - 1}$ ($n \ge 2$), the Khavinson angular kernel
evaluates to $4 (1 + \rho^2) \int_0^{\pi / 2} (\cos \theta)^q \, d\theta$. -/
theorem khavinsonAngularKernel_div_pred_eq {n : ℕ} (hn : 2 ≤ n) (r ρ γ : ℝ) :
    khavinsonAngularKernel n ((n : ℝ) / ((n : ℝ) - 1)) r ρ γ =
      4 * (1 + ρ ^ 2) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  rw [khavinsonAngularKernel_def]
  have hn1 := sub_one_pos_of_two_le hn
  have hexp : ((n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - 1) - 1) = 1 := by field_simp [hn1.ne']; ring
  have hq0 : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by positivity
  rw [hexp, periodicKernelIntegral_one_left hq0, integral_abs_cos_rpow_neg_pi_pi hq0]
  ring

/-- If $n \ge 2$ and $q = 1$ or $q = \frac{n}{n - 1}$, then
$\gamma \mapsto \mathcal{J}_q(r, \rho; \gamma)$ is constant on $\mathbb{R}$. -/
theorem khavinsonAngularKernel_const_of_eq {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : q = 1 ∨ q = (n : ℝ) / ((n : ℝ) - 1)) (r ρ γ₁ γ₂ : ℝ) :
    khavinsonAngularKernel n q r ρ γ₁ = khavinsonAngularKernel n q r ρ γ₂ := by
  rw [khavinsonAngularKernel_def, khavinsonAngularKernel_def]
  have hn1 := sub_one_pos_of_two_le hn
  rcases hq with rfl | rfl
  · refine periodicKernelIntegral_const_of_eq_zero_or_one (Or.inl ?_) zero_le_one _ _ γ₁ γ₂
    ring
  · refine periodicKernelIntegral_const_of_eq_zero_or_one (Or.inr ?_) (by positivity) _ _ γ₁ γ₂
    field_simp [hn1.ne']; ring

/-- If $n \ge 2$, $r, \rho \in (0, 1)$, and $1 < q < \frac{n}{n - 1}$, then
$\gamma \mapsto \mathcal{J}_q(r, \rho; \gamma)$ is strictly increasing on $[0, \pi / 2]$. -/
theorem strictMonoOn_khavinsonAngularKernel_Icc {n : ℕ} (hn : 2 ≤ n) {q r ρ : ℝ}
    (hr : r ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) (hq1 : 1 < q) (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) :
    StrictMonoOn (khavinsonAngularKernel n q r ρ) (Icc 0 (Real.pi / 2)) := by
  have hn1 := sub_one_pos_of_two_le hn
  have hmul : q * ((n : ℝ) - 1) < (n : ℝ) := (lt_div_iff₀ hn1).mp hqn
  exact strictMonoOn_periodicKernelIntegral_Icc
    (mul_pos (mul_pos zero_lt_two hρ.1) hr.1)
    (two_mul_lt_one_add_sq ⟨hr.1.le, hr.2.le⟩ ⟨hρ.1.le, hρ.2⟩)
    (mul_pos hn1 (by linarith)) (by linarith) (by linarith)

/-- If $n \ge 2$, $r, \rho \in (0, 1)$, and $\frac{n}{n - 1} < q$, then
$\gamma \mapsto \mathcal{J}_q(r, \rho; \gamma)$ is strictly decreasing on $[0, \pi / 2]$. -/
theorem strictAntiOn_khavinsonAngularKernel_Icc {n : ℕ} (hn : 2 ≤ n) {q r ρ : ℝ}
    (hr : r ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) (hqn : (n : ℝ) / ((n : ℝ) - 1) < q) :
    StrictAntiOn (khavinsonAngularKernel n q r ρ) (Icc 0 (Real.pi / 2)) := by
  have hn1 := sub_one_pos_of_two_le hn
  have hmul : (n : ℝ) < q * ((n : ℝ) - 1) := (div_lt_iff₀ hn1).mp hqn
  have hdiv : 1 < (n : ℝ) / ((n : ℝ) - 1) := (one_lt_div hn1).mpr (by linarith)
  exact strictAntiOn_periodicKernelIntegral_Icc
    (mul_pos (mul_pos zero_lt_two hρ.1) hr.1)
    (two_mul_lt_one_add_sq ⟨hr.1.le, hr.2.le⟩ ⟨hρ.1.le, hρ.2⟩)
    (by linarith) (by linarith)

/-- Global upper bound $\mathcal{J}_q(r, \rho; \gamma) \le \mathcal{J}_q(r, \rho; \pi / 2)$ for all
$\gamma \in \mathbb{R}$ when $n \ge 2$, $r \in [0, 1]$, $\rho \in [0, 1)$, and
$1 \le q \le \frac{n}{n - 1}$. -/
theorem khavinsonAngularKernel_le_pi_div_two {n : ℕ} (hn : 2 ≤ n) {q r ρ : ℝ}
    (hr : r ∈ Icc 0 1) (hρ : ρ ∈ Ico 0 1) (hq1 : 1 ≤ q) (hqn : q ≤ (n : ℝ) / ((n : ℝ) - 1))
    (γ : ℝ) :
    khavinsonAngularKernel n q r ρ γ ≤ khavinsonAngularKernel n q r ρ (Real.pi / 2) := by
  have hn1 := sub_one_pos_of_two_le hn
  have hmul : q * ((n : ℝ) - 1) ≤ (n : ℝ) := (le_div_iff₀ hn1).mp hqn
  exact periodicKernelIntegral_le_pi_div_two
    (mul_nonneg (mul_nonneg zero_le_two hρ.1) hr.1)
    (two_mul_lt_one_add_sq hr hρ) (mul_nonneg hn1.le (by linarith)) (by linarith) (by linarith) γ

/-- Global lower bound $\mathcal{J}_q(r, \rho; 0) \le \mathcal{J}_q(r, \rho; \gamma)$ for all
$\gamma \in \mathbb{R}$ when $n \ge 2$, $r \in [0, 1]$, $\rho \in [0, 1)$, and
$1 \le q \le \frac{n}{n - 1}$. -/
theorem khavinsonAngularKernel_zero_le {n : ℕ} (hn : 2 ≤ n) {q r ρ : ℝ}
    (hr : r ∈ Icc 0 1) (hρ : ρ ∈ Ico 0 1) (hq1 : 1 ≤ q) (hqn : q ≤ (n : ℝ) / ((n : ℝ) - 1))
    (γ : ℝ) :
    khavinsonAngularKernel n q r ρ 0 ≤ khavinsonAngularKernel n q r ρ γ := by
  have hn1 := sub_one_pos_of_two_le hn
  have hmul : q * ((n : ℝ) - 1) ≤ (n : ℝ) := (le_div_iff₀ hn1).mp hqn
  exact periodicKernelIntegral_zero_le
    (mul_nonneg (mul_nonneg zero_le_two hρ.1) hr.1)
    (two_mul_lt_one_add_sq hr hρ) (mul_nonneg hn1.le (by linarith)) (by linarith) (by linarith) γ

/-- Global upper bound $\mathcal{J}_q(r, \rho; \gamma) \le \mathcal{J}_q(r, \rho; 0)$ for all
$\gamma \in \mathbb{R}$ when $n \ge 2$, $r \in [0, 1]$, $\rho \in [0, 1)$, and
$\frac{n}{n - 1} \le q$. -/
theorem khavinsonAngularKernel_le_zero {n : ℕ} (hn : 2 ≤ n) {q r ρ : ℝ}
    (hr : r ∈ Icc 0 1) (hρ : ρ ∈ Ico 0 1) (hqn : (n : ℝ) / ((n : ℝ) - 1) ≤ q) (γ : ℝ) :
    khavinsonAngularKernel n q r ρ γ ≤ khavinsonAngularKernel n q r ρ 0 := by
  have hn1 := sub_one_pos_of_two_le hn
  have hmul : (n : ℝ) ≤ q * ((n : ℝ) - 1) := (div_le_iff₀ hn1).mp hqn
  have hdiv : 1 < (n : ℝ) / ((n : ℝ) - 1) := (one_lt_div hn1).mpr (by linarith)
  exact periodicKernelIntegral_le_zero
    (mul_nonneg (mul_nonneg zero_le_two hρ.1) hr.1)
    (two_mul_lt_one_add_sq hr hρ) (by linarith) (by linarith) γ

/-- Global lower bound $\mathcal{J}_q(r, \rho; \pi / 2) \le \mathcal{J}_q(r, \rho; \gamma)$ for all
$\gamma \in \mathbb{R}$ when $n \ge 2$, $r \in [0, 1]$, $\rho \in [0, 1)$, and
$\frac{n}{n - 1} \le q$. -/
theorem khavinsonAngularKernel_pi_div_two_le {n : ℕ} (hn : 2 ≤ n) {q r ρ : ℝ}
    (hr : r ∈ Icc 0 1) (hρ : ρ ∈ Ico 0 1) (hqn : (n : ℝ) / ((n : ℝ) - 1) ≤ q) (γ : ℝ) :
    khavinsonAngularKernel n q r ρ (Real.pi / 2) ≤ khavinsonAngularKernel n q r ρ γ := by
  have hn1 := sub_one_pos_of_two_le hn
  have hmul : (n : ℝ) ≤ q * ((n : ℝ) - 1) := (div_le_iff₀ hn1).mp hqn
  have hdiv : 1 < (n : ℝ) / ((n : ℝ) - 1) := (one_lt_div hn1).mpr (by linarith)
  exact periodicKernelIntegral_pi_div_two_le
    (mul_nonneg (mul_nonneg zero_le_two hρ.1) hr.1)
    (two_mul_lt_one_add_sq hr hρ) (by linarith) (by linarith) γ

end Papers.arxiv_2103_00638
