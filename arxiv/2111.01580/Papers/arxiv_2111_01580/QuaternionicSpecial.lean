module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Potential Vector Fields in R^4 and New Generalizations of the Cauchy-Riemann
System", arXiv:2111.01580 (v2), https://arxiv.org/abs/2111.01580. Original paper copyright (c)
2021 Dmitry Bryukhov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Quaternion.AxialSphere
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Quaternionic Elementary Functions, Fueter Integral Transforms, and Bessel Functions

This module formalizes the quaternionic polar/cylindrical decomposition, elementary radially
holomorphic functions, one-sided Laplace-Fueter and Fourier-Fueter cosine/sine integral
transforms, and integer-order quaternionic Bessel functions of the first kind (power series,
Neumann power expansion, and Chebyshev-weighted Fourier-Fueter integral representations) for
`arXiv:2111.01580v2`.

## Main declarations

* `quatRho`, `quatUnitIm`, `quatAngle`, `quatRho_add_real`, `quatUnitIm_add_real`,
  `quatUnitIm_mul_self_eq`: cylindrical/polar invariants
  $\rho = \|\mathrm{Im}(x)\|$, $I = \mathrm{Im}(x) / \rho$, and $\varphi = \arccos(x_0 / \|x\|)$.
* `quatExp_eq`, `quatExp_sliceEmbed`, `star_quatExp_neg_smul`, `quatCos`, `quatSin`,
  `quatLog`, `quatLog_sliceEmbed`, `quatExp_quatLog`, `pow_eq_polar`: elementary quaternionic
  functions and their slice-embedding, exponential, and power-series identities.
* `IsHolderAt`, `HasFirstKindDiscontinuityAt`, `IsOriginalFunction`: real-valued original
  functions for one-sided transforms.
* `laplaceFueter`, `star_laplaceFueter`, `fourierFueterCos`, `fourierFueterCos_eq_laplaceFueter`,
  `fourierFueterCos_decomp`, `fourierFueterSin`, `fourierFueterSin_eq_laplaceFueter`,
  `fourierFueterSin_decomp`: Laplace-Fueter and Fourier-Fueter cosine/sine
  transforms and their component decompositions.
* `quatBesselJ`, `quatBesselJ_sliceEmbed`, `hasSum_half_pow_eq_quatBesselJ`, `chebyshevWeight`,
  `integrableOn_inv_sqrt_one_sub_sq_Ioo`, `fourierFueterCos_chebyshevWeight_eq_quatBesselJ`,
  `fourierFueterSin_chebyshevWeight_eq_quatBesselJ`, `quatBesselJ_zero_eq_integral`,
  `fourierFueterCos_chebyshevWeight_zero_decomp`: quaternionic Bessel functions
  $J_n(x)$, Neumann power expansion of $(x / 2)^m$, Chebyshev-weighted Fourier-Fueter integral
  representations of $J_{2n}(x)$ and $J_{2n+1}(x)$, and the $n = 0$ meridional decomposition.

## Source correspondence

Corresponds to `Bryukhov_arXiv_10_Dec_2021.tex` (`arXiv:2111.01580v2`):
* `\label{Fueter-4}` and Section 1.2: `quatRho`, `quatUnitIm`, `quatAngle`,
  `eq_sliceEmbed_quatUnitIm`.
* Section 4 elementary radially holomorphic functions: `pow_eq_polar`, `quatExp_eq`,
  `quatExp_sliceEmbed`, `quatCos`, `quatSin`, `quatCos_eq_exp`, `quatSin_eq_exp`, `quatLog`,
  `quatExp_quatLog`.
* Section 5 original functions and integral transforms: `IsHolderAt`,
  `HasFirstKindDiscontinuityAt`, `IsOriginalFunction`, `laplaceFueter`, `star_laplaceFueter`,
  `fourierFueterCos`, `fourierFueterCos_eq_laplaceFueter`, `fourierFueterCos_decomp`,
  `fourierFueterSin`, `fourierFueterSin_eq_laplaceFueter`, `fourierFueterSin_decomp`.
* Section 5 quaternionic Bessel functions, Neumann expansion, and Chebyshev-weighted integral
  representations: `quatBesselJ`, `quatBesselJ_sliceEmbed`, `hasSum_half_pow_eq_quatBesselJ`,
  `chebyshevWeight`, `fourierFueterCos_chebyshevWeight_eq_quatBesselJ`,
  `fourierFueterSin_chebyshevWeight_eq_quatBesselJ`, `quatBesselJ_zero_eq_integral`,
  `fourierFueterCos_chebyshevWeight_zero_decomp`.
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open scoped Quaternion Nat Real Topology RealInnerProductSpace
open MeasureTheory Filter Set

/-! ### 1. Quaternionic Polar/Cylindrical Decomposition and Elementary Functions -/

section PolarAndElementary

/-- The radial imaginary coordinate $\rho(x) = \|\mathrm{Im}(x)\|$ of a quaternion $x$. -/
noncomputable def quatRho (x : ℍ) : ℝ :=
  ‖x.im‖

/-- Definitional unfolding of `quatRho`. -/
theorem quatRho_def (x : ℍ) : quatRho x = ‖x.im‖ :=
  rfl

/-- The radial imaginary coordinate $\rho(x) = \|\mathrm{Im}(x)\|$ is nonnegative. -/
theorem quatRho_nonneg (x : ℍ) : 0 ≤ quatRho x :=
  norm_nonneg x.im

/-- Explicit coordinate formula $\rho(x) = \sqrt{x_1^2 + x_2^2 + x_3^2}$. -/
theorem quatRho_eq_sqrt (x : ℍ) :
    quatRho x = Real.sqrt (x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) := by
  rw [quatRho_def, norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  congr 1
  simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
  ring

/-- The unit imaginary direction $I(x) = \rho(x)^{-1} \mathrm{Im}(x)$ of a quaternion $x$. -/
noncomputable def quatUnitIm (x : ℍ) : ℍ :=
  (quatRho x)⁻¹ • x.im

/-- Definitional unfolding of `quatUnitIm`. -/
theorem quatUnitIm_def (x : ℍ) : quatUnitIm x = (quatRho x)⁻¹ • x.im :=
  rfl

/-- When $\rho(x) > 0$, the unit imaginary direction $I(x)$ lies in the imaginary unit sphere
$\mathbb{S} \subset \mathbb{H}$. -/
theorem quatUnitIm_mem_imaginaryUnitSphere {x : ℍ} (hx : 0 < quatRho x) :
    quatUnitIm x ∈ Quaternion.imaginaryUnitSphere := by
  refine ⟨by simp [quatUnitIm_def], ?_⟩
  rw [quatUnitIm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), ← quatRho_def,
    inv_mul_cancel₀ hx.ne']

/-- When $\rho(x) > 0$, the unit imaginary direction satisfies $I(x)^2 = -1$. -/
theorem quatUnitIm_sq {x : ℍ} (hx : 0 < quatRho x) : (quatUnitIm x) ^ 2 = -1 :=
  Quaternion.sq_eq_neg_one_of_mem_imaginaryUnitSphere (quatUnitIm_mem_imaginaryUnitSphere hx)

/-- Quaternionic conjugation negates `quatUnitIm x`: $\overline{I(x)} = -I(x)$. -/
theorem star_quatUnitIm (x : ℍ) : star (quatUnitIm x) = -quatUnitIm x := by
  rw [quatUnitIm_def, Quaternion.star_smul, Quaternion.star_eq_neg.mpr x.re_im, smul_neg]

/-- Slice-embedding decomposition $x = \iota_{I(x)}(x_0 + i \rho(x))$ for $\rho(x) > 0$. -/
theorem eq_sliceEmbed_quatUnitIm {x : ℍ} (hx : 0 < quatRho x) :
    x = Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, quatRho x⟩ := by
  rw [Quaternion.sliceEmbed_def, quatUnitIm_def, smul_smul, mul_inv_cancel₀ hx.ne', one_smul,
    Quaternion.re_add_im]

/-- Cylindrical decomposition $x = x_0 + \rho(x) I(x)$ for $\rho(x) > 0$. -/
theorem eq_re_add_quatRho_mul_quatUnitIm {x : ℍ} (hx : 0 < quatRho x) :
    x = (x.re : ℍ) + (quatRho x : ℍ) * quatUnitIm x := by
  rw [Quaternion.coe_mul_eq_smul]
  simpa [Quaternion.sliceEmbed_def] using eq_sliceEmbed_quatUnitIm hx

/-- Shifting a quaternion by a real scalar leaves its radial imaginary coordinate $\rho$
invariant: $\rho(x + d) = \rho(x)$. -/
theorem quatRho_add_real (x : ℍ) (d : ℝ) : quatRho (x + (d : ℍ)) = quatRho x := by
  simp [quatRho_def]

/-- Shifting a quaternion by a real scalar leaves its unit imaginary direction $I(x)$
invariant: $I(x + d) = I(x)$. -/
theorem quatUnitIm_add_real (x : ℍ) (d : ℝ) : quatUnitIm (x + (d : ℍ)) = quatUnitIm x := by
  simp [quatUnitIm_def, quatRho_add_real]

/-- Left multiplication by the unit imaginary direction $I(x)$ for $\rho(x) > 0$:
$I(x) x = -\rho(x) + x_0 I(x)$. -/
theorem quatUnitIm_mul_self_eq {x : ℍ} (hx : 0 < quatRho x) :
    quatUnitIm x * x = (-(quatRho x) : ℍ) + x.re • quatUnitIm x := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  have hx_eq : x = (x.re : ℍ) + (quatRho x) • I := eq_sliceEmbed_quatUnitIm hx
  change I * x = (-(quatRho x) : ℍ) + x.re • I
  conv_lhs => rw [hx_eq]
  rw [mul_add, Quaternion.mul_coe_eq_smul, mul_smul_comm,
    Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI, smul_neg]
  simp [← Algebra.algebraMap_eq_smul_one, add_comm]

/-- The polar angle $\varphi(x) = \arccos(x_0 / \|x\|)$ of a quaternion $x \in \mathbb{H}$. -/
noncomputable def quatAngle (x : ℍ) : ℝ :=
  Real.arccos (x.re / ‖x‖)

/-- Definitional unfolding of `quatAngle`. -/
theorem quatAngle_def (x : ℍ) : quatAngle x = Real.arccos (x.re / ‖x‖) :=
  rfl

private lemma norm_sq_eq_re_sq_add_quatRho_sq (x : ℍ) :
    ‖x‖ ^ 2 = x.re ^ 2 + quatRho x ^ 2 := by
  have h1 : ‖x‖ ^ 2 = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 : quatRho x ^ 2 = x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
    rw [quatRho_eq_sqrt, Real.sq_sqrt (by positivity)]
  linarith

private lemma norm_pos_of_quatRho_pos {x : ℍ} (hx : 0 < quatRho x) : 0 < ‖x‖ := by
  have hsq : 0 < ‖x‖ ^ 2 := by rw [norm_sq_eq_re_sq_add_quatRho_sq]; nlinarith
  exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq

private lemma re_div_norm_mem_Icc {x : ℍ} (hx : 0 < quatRho x) :
    x.re / ‖x‖ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_of_quatRho_pos hx
  have hsq : x.re ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_sq_add_quatRho_sq]; nlinarith [sq_nonneg (quatRho x)]
  have habs : |x.re| ≤ ‖x‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hpos.le]; exact Real.sqrt_le_sqrt hsq
  rw [abs_le] at habs
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

private lemma cos_quatAngle {x : ℍ} (hx : 0 < quatRho x) :
    Real.cos (quatAngle x) = x.re / ‖x‖ :=
  Real.cos_arccos (re_div_norm_mem_Icc hx).1 (re_div_norm_mem_Icc hx).2

private lemma sin_quatAngle {x : ℍ} (hx : 0 < quatRho x) :
    Real.sin (quatAngle x) = quatRho x / ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_of_quatRho_pos hx
  rw [quatAngle_def, Real.sin_arccos]
  have hsub : 1 - (x.re / ‖x‖) ^ 2 = (quatRho x / ‖x‖) ^ 2 := by
    have hsq := norm_sq_eq_re_sq_add_quatRho_sq x
    field_simp [hpos.ne']
    linarith [hsq]
  rw [hsub, Real.sqrt_sq (div_nonneg hx.le hpos.le)]

private lemma sliceEmbed_polar_complex {x : ℍ} (hx : 0 < quatRho x) :
    (⟨x.re, quatRho x⟩ : ℂ) =
      (‖x‖ : ℂ) * (Complex.cos (quatAngle x) + Complex.sin (quatAngle x) * Complex.I) := by
  have hpos : 0 < ‖x‖ := norm_pos_of_quatRho_pos hx
  apply Complex.ext
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_quatAngle hx, mul_div_cancel₀ _ hpos.ne']
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, sin_quatAngle hx, mul_div_cancel₀ _ hpos.ne']

/-- For every $I \in \mathbb{S}$ and $z \in \mathbb{C}$, the quaternionic exponential intertwines
the complex slice embedding: $\exp(\iota_I(z)) = \iota_I(\exp(z))$. -/
theorem quatExp_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    NormedSpace.exp (Quaternion.sliceEmbed I z) = Quaternion.sliceEmbed I (Complex.exp z) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  let f : ℂ →+* ℍ := (Quaternion.sliceStarAlgHom hI).toAlgHom.toRingHom
  simpa [f, Complex.exp_eq_exp_ℂ] using
    (NormedSpace.map_exp f (Quaternion.continuous_sliceEmbed I) z).symm

/-- Euler formula for the quaternionic exponential: for $\rho(x) > 0$,
$\exp(x) = e^{x_0}(\cos\rho + I \sin\rho)$. -/
theorem quatExp_eq {x : ℍ} (hx : 0 < quatRho x) :
    NormedSpace.exp x =
      Real.exp x.re • ((Real.cos (quatRho x) : ℍ) + (Real.sin (quatRho x)) • quatUnitIm x) := by
  have hI : quatUnitIm x ∈ Quaternion.imaginaryUnitSphere :=
    quatUnitIm_mem_imaginaryUnitSphere hx
  conv_lhs => rw [eq_sliceEmbed_quatUnitIm hx]
  rw [quatExp_sliceEmbed hI]
  have hcexp : Complex.exp (⟨x.re, quatRho x⟩ : ℂ) =
      (Real.exp x.re : ℝ) • (⟨Real.cos (quatRho x), Real.sin (quatRho x)⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, Complex.real_smul]
  rw [hcexp, Quaternion.sliceEmbed_smul, Quaternion.sliceEmbed_def]

/-- Conjugated decaying exponential kernel: for $\rho(x) > 0$ and $\tau \in \mathbb{R}$,
$\overline{e^{-x\tau}} = e^{-x_0 \tau}(\cos(\rho\tau) + I \sin(\rho\tau))$. -/
theorem star_quatExp_neg_smul {x : ℍ} (hx : 0 < quatRho x) (τ : ℝ) :
    star (NormedSpace.exp (-(τ : ℝ) • x)) =
      Real.exp (-x.re * τ) •
        ((Real.cos (quatRho x * τ) : ℍ) + (Real.sin (quatRho x * τ)) • quatUnitIm x) := by
  have hI : quatUnitIm x ∈ Quaternion.imaginaryUnitSphere :=
    quatUnitIm_mem_imaginaryUnitSphere hx
  have harg : -(τ : ℝ) • x =
      Quaternion.sliceEmbed (quatUnitIm x) (⟨-x.re * τ, -(quatRho x * τ)⟩ : ℂ) := by
    conv_lhs => rw [eq_sliceEmbed_quatUnitIm hx]
    rw [← Quaternion.sliceEmbed_smul]
    congr 1
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  rw [harg, quatExp_sliceEmbed hI, Quaternion.star_sliceEmbed hI]
  have hcexp : star (Complex.exp (⟨-x.re * τ, -(quatRho x * τ)⟩ : ℂ)) =
      (Real.exp (-x.re * τ) : ℝ) •
        (⟨Real.cos (quatRho x * τ), Real.sin (quatRho x * τ)⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, Complex.real_smul]
  rw [hcexp, Quaternion.sliceEmbed_smul, Quaternion.sliceEmbed_def]

/-- Quaternionic cosine defined by
$\cos(x) = \cos x_0 \cosh \rho - (\sin x_0 \sinh \rho) I(x)$. -/
noncomputable def quatCos (x : ℍ) : ℍ :=
  ((Real.cos x.re * Real.cosh (quatRho x) : ℝ) : ℍ) -
    (Real.sin x.re * Real.sinh (quatRho x)) • quatUnitIm x

/-- Quaternionic sine defined by
$\sin(x) = \sin x_0 \cosh \rho + (\cos x_0 \sinh \rho) I(x)$. -/
noncomputable def quatSin (x : ℍ) : ℍ :=
  ((Real.sin x.re * Real.cosh (quatRho x) : ℝ) : ℍ) +
    (Real.cos x.re * Real.sinh (quatRho x)) • quatUnitIm x

/-- Definitional unfolding of `quatCos`. -/
theorem quatCos_def (x : ℍ) :
    quatCos x = ((Real.cos x.re * Real.cosh (quatRho x) : ℝ) : ℍ) -
      (Real.sin x.re * Real.sinh (quatRho x)) • quatUnitIm x :=
  rfl

/-- Definitional unfolding of `quatSin`. -/
theorem quatSin_def (x : ℍ) :
    quatSin x = ((Real.sin x.re * Real.cosh (quatRho x) : ℝ) : ℍ) +
      (Real.cos x.re * Real.sinh (quatRho x)) • quatUnitIm x :=
  rfl

private lemma quatRho_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    quatRho (Quaternion.sliceEmbed I z) = |z.im| := by
  rw [quatRho_def, Quaternion.im_sliceEmbed hI, norm_smul, Real.norm_eq_abs, hI.2, mul_one]

private lemma sinh_quatRho_smul_quatUnitIm_sliceEmbed {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    Real.sinh (quatRho (Quaternion.sliceEmbed I z)) •
        quatUnitIm (Quaternion.sliceEmbed I z) =
      Real.sinh z.im • I := by
  rw [quatRho_sliceEmbed hI, quatUnitIm_def, quatRho_sliceEmbed hI,
    Quaternion.im_sliceEmbed hI, smul_smul, smul_smul]
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · rw [abs_of_neg hlt, Real.sinh_neg]; congr 1; field_simp [hlt.ne]
  · simp [heq]
  · rw [abs_of_pos hgt]; congr 1; rw [mul_assoc, inv_mul_cancel₀ hgt.ne', mul_one]

/-- For every $I \in \mathbb{S}$ and $z \in \mathbb{C}$,
`quatCos (sliceEmbed I z) = sliceEmbed I (Complex.cos z)`. -/
theorem quatCos_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    quatCos (Quaternion.sliceEmbed I z) = Quaternion.sliceEmbed I (Complex.cos z) := by
  rw [quatCos_def, Quaternion.re_sliceEmbed hI, quatRho_sliceEmbed hI, Real.cosh_abs]
  have hterm : (Real.sin z.re * Real.sinh |z.im|) • quatUnitIm (Quaternion.sliceEmbed I z) =
      (Real.sin z.re * Real.sinh z.im) • I := by
    rw [mul_smul, ← quatRho_sliceEmbed hI z, sinh_quatRho_smul_quatUnitIm_sliceEmbed hI z,
      smul_smul]
  have hccos : Complex.cos z =
      ⟨Real.cos z.re * Real.cosh z.im, -(Real.sin z.re * Real.sinh z.im)⟩ := by
    have h := Complex.cos_add_mul_I (z.re : ℂ) (z.im : ℂ)
    rw [Complex.re_add_im] at h
    rw [h]
    apply Complex.ext <;>
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh]
  rw [hterm, hccos, Quaternion.sliceEmbed_def, neg_smul, sub_eq_add_neg]

/-- For every $I \in \mathbb{S}$ and $z \in \mathbb{C}$,
`quatSin (sliceEmbed I z) = sliceEmbed I (Complex.sin z)`. -/
theorem quatSin_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    quatSin (Quaternion.sliceEmbed I z) = Quaternion.sliceEmbed I (Complex.sin z) := by
  rw [quatSin_def, Quaternion.re_sliceEmbed hI, quatRho_sliceEmbed hI, Real.cosh_abs]
  have hterm : (Real.cos z.re * Real.sinh |z.im|) • quatUnitIm (Quaternion.sliceEmbed I z) =
      (Real.cos z.re * Real.sinh z.im) • I := by
    rw [mul_smul, ← quatRho_sliceEmbed hI z, sinh_quatRho_smul_quatUnitIm_sliceEmbed hI z,
      smul_smul]
  have hcsin : Complex.sin z =
      ⟨Real.sin z.re * Real.cosh z.im, Real.cos z.re * Real.sinh z.im⟩ := by
    have h := Complex.sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
    rw [Complex.re_add_im] at h
    rw [h]
    apply Complex.ext <;>
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh]
  rw [hterm, hcsin, Quaternion.sliceEmbed_def]

/-- Exponential representation of the quaternionic cosine for $\rho(x) > 0$:
$\cos(x) = \frac{1}{2}(e^{-I(x) x} + e^{I(x) x})$. -/
theorem quatCos_eq_exp {x : ℍ} (hx : 0 < quatRho x) :
    quatCos x =
      (2⁻¹ : ℝ) • (NormedSpace.exp (-(quatUnitIm x * x)) + NormedSpace.exp (quatUnitIm x * x)) := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  set z : ℂ := ⟨x.re, quatRho x⟩
  have hx_eq : x = Quaternion.sliceEmbed I z := eq_sliceEmbed_quatUnitIm hx
  have hIx : I * x = Quaternion.sliceEmbed I (Complex.I * z) := by
    conv_lhs => rw [hx_eq]
    rw [Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I]
  have hnegIx : -(I * x) = Quaternion.sliceEmbed I (-(Complex.I * z)) := by
    rw [hIx, Quaternion.sliceEmbed_neg]
  change quatCos x = (2⁻¹ : ℝ) • (NormedSpace.exp (-(I * x)) + NormedSpace.exp (I * x))
  rw [hnegIx, hIx, quatExp_sliceEmbed hI, quatExp_sliceEmbed hI, ← Quaternion.sliceEmbed_add,
    ← Quaternion.sliceEmbed_smul, hx_eq, quatCos_sliceEmbed hI]
  congr 1
  rw [Complex.cos, Complex.real_smul]
  push_cast
  rw [show Complex.I * z = z * Complex.I by ring, show -(z * Complex.I) = -z * Complex.I by ring]
  ring

/-- Exponential representation of the quaternionic sine for $\rho(x) > 0$:
$\sin(x) = \frac{I(x)}{2}(e^{-I(x) x} - e^{I(x) x})$. -/
theorem quatSin_eq_exp {x : ℍ} (hx : 0 < quatRho x) :
    quatSin x =
      (2⁻¹ : ℝ) • (quatUnitIm x *
        (NormedSpace.exp (-(quatUnitIm x * x)) - NormedSpace.exp (quatUnitIm x * x))) := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  set z : ℂ := ⟨x.re, quatRho x⟩
  have hx_eq : x = Quaternion.sliceEmbed I z := eq_sliceEmbed_quatUnitIm hx
  have hIx : I * x = Quaternion.sliceEmbed I (Complex.I * z) := by
    conv_lhs => rw [hx_eq]
    rw [Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I]
  have hnegIx : -(I * x) = Quaternion.sliceEmbed I (-(Complex.I * z)) := by
    rw [hIx, Quaternion.sliceEmbed_neg]
  change quatSin x = (2⁻¹ : ℝ) • (I * (NormedSpace.exp (-(I * x)) - NormedSpace.exp (I * x)))
  rw [hnegIx, hIx, quatExp_sliceEmbed hI, quatExp_sliceEmbed hI, ← Quaternion.sliceEmbed_sub]
  have hmul : I * Quaternion.sliceEmbed I (Complex.exp (-(Complex.I * z)) -
      Complex.exp (Complex.I * z)) =
      Quaternion.sliceEmbed I (Complex.I * (Complex.exp (-(Complex.I * z)) -
        Complex.exp (Complex.I * z))) := by
    rw [Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I]
  rw [hmul, ← Quaternion.sliceEmbed_smul, hx_eq, quatSin_sliceEmbed hI]
  congr 1
  rw [Complex.sin, Complex.real_smul]
  push_cast
  rw [show Complex.I * z = z * Complex.I by ring, show -(z * Complex.I) = -z * Complex.I by ring]
  ring

/-- Power series expansion of the quaternionic cosine:
$\cos(x) = \sum_{n=0}^\infty \frac{(-1)^n}{(2n)!} x^{2n}$. -/
theorem hasSum_quatCos (x : ℍ) :
    HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • x ^ (2 * n)) (quatCos x) := by
  obtain ⟨I, hI, hx⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed x
  set z : ℂ := ⟨x.re, ‖x.im‖⟩
  have hcs := (Complex.hasSum_cos z).map (Quaternion.sliceEmbedCLM I)
    (Quaternion.sliceEmbedCLM I).continuous
  rw [Quaternion.sliceEmbedCLM_apply, ← quatCos_sliceEmbed hI, hx] at hcs
  refine hcs.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Quaternion.sliceEmbedCLM_apply]
  have hterm : (-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n).factorial : ℂ) =
      (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) : ℝ) • z ^ (2 * n) := by
    rw [Complex.real_smul]; push_cast; ring
  rw [hterm, Quaternion.sliceEmbed_smul, Quaternion.sliceEmbed_pow hI, hx]

/-- Power series expansion of the quaternionic sine:
$\sin(x) = \sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)!} x^{2n+1}$. -/
theorem hasSum_quatSin (x : ℍ) :
    HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • x ^ (2 * n + 1))
      (quatSin x) := by
  obtain ⟨I, hI, hx⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed x
  set z : ℂ := ⟨x.re, ‖x.im‖⟩
  have hss := (Complex.hasSum_sin z).map (Quaternion.sliceEmbedCLM I)
    (Quaternion.sliceEmbedCLM I).continuous
  rw [Quaternion.sliceEmbedCLM_apply, ← quatSin_sliceEmbed hI, hx] at hss
  refine hss.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Quaternion.sliceEmbedCLM_apply]
  have hterm : (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) =
      (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) : ℝ) • z ^ (2 * n + 1) := by
    rw [Complex.real_smul]; push_cast; ring
  rw [hterm, Quaternion.sliceEmbed_smul, Quaternion.sliceEmbed_pow hI, hx]

/-- Principal quaternionic logarithm $\ln(x) = \ln\|x\| + \varphi(x) I(x)$. -/
noncomputable def quatLog (x : ℍ) : ℍ :=
  (Real.log ‖x‖ : ℍ) + (quatAngle x) • quatUnitIm x

/-- Definitional unfolding of `quatLog`. -/
theorem quatLog_def (x : ℍ) :
    quatLog x = (Real.log ‖x‖ : ℍ) + (quatAngle x) • quatUnitIm x :=
  rfl

/-- For $I \in \mathbb{S}$ and $z \in \mathbb{C}$ in the upper half-plane ($\mathrm{Im}(z) > 0$),
the principal quaternionic logarithm intertwines the slice embedding:
`quatLog (sliceEmbed I z) = sliceEmbed I (Complex.log z)`. -/
theorem quatLog_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) {z : ℂ}
    (hz : 0 < z.im) :
    quatLog (Quaternion.sliceEmbed I z) = Quaternion.sliceEmbed I (Complex.log z) := by
  have hρ : quatRho (Quaternion.sliceEmbed I z) = z.im := by
    rw [quatRho_sliceEmbed hI, abs_of_pos hz]
  have hunit : quatUnitIm (Quaternion.sliceEmbed I z) = I := by
    rw [quatUnitIm_def, hρ, Quaternion.im_sliceEmbed hI, smul_smul, inv_mul_cancel₀ hz.ne',
      one_smul]
  have harg : quatAngle (Quaternion.sliceEmbed I z) = Complex.arg z := by
    rw [quatAngle_def, Quaternion.re_sliceEmbed hI, Quaternion.norm_sliceEmbed hI]
    have hcos : Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg (by
      intro h0; simp [h0] at hz)
    have hpos_arg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hz.le
    rw [← hcos, Real.arccos_cos hpos_arg (Complex.arg_le_pi z)]
  rw [quatLog_def, Quaternion.norm_sliceEmbed hI, hunit, harg, Quaternion.sliceEmbed_def,
    Complex.log_re, Complex.log_im]

/-- Inverse identity $\exp(\ln x) = x$ for every quaternion $x \in \mathbb{H}$ with
$\rho(x) > 0$. -/
theorem quatExp_quatLog {x : ℍ} (hx : 0 < quatRho x) :
    NormedSpace.exp (quatLog x) = x := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  have hpos : 0 < ‖x‖ := norm_pos_of_quatRho_pos hx
  have hlog : quatLog x = Quaternion.sliceEmbed I (⟨Real.log ‖x‖, quatAngle x⟩ : ℂ) := by
    rw [quatLog_def, Quaternion.sliceEmbed_def]
  have hx_eq : x = Quaternion.sliceEmbed I ⟨x.re, quatRho x⟩ := eq_sliceEmbed_quatUnitIm hx
  rw [hlog, quatExp_sliceEmbed hI]
  conv_rhs => rw [hx_eq]
  congr 1
  apply Complex.ext
  · simp [Complex.exp_re, Real.exp_log hpos, cos_quatAngle hx, mul_div_cancel₀ _ hpos.ne']
  · simp [Complex.exp_im, Real.exp_log hpos, sin_quatAngle hx, mul_div_cancel₀ _ hpos.ne']

/-- De Moivre polar formula for quaternionic powers: for $\rho(x) > 0$ and $n \in \mathbb{N}$,
$x^n = \|x\|^n (\cos(n\varphi) + I(x) \sin(n\varphi))$. -/
theorem pow_eq_polar {x : ℍ} (hx : 0 < quatRho x) (n : ℕ) :
    x ^ n =
      (‖x‖ ^ n) • ((Real.cos (n * quatAngle x) : ℍ) +
        (Real.sin (n * quatAngle x)) • quatUnitIm x) := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  have hx_eq : x = Quaternion.sliceEmbed I ⟨x.re, quatRho x⟩ := eq_sliceEmbed_quatUnitIm hx
  conv_lhs => rw [hx_eq]
  rw [← Quaternion.sliceEmbed_pow hI, sliceEmbed_polar_complex hx, mul_pow,
    Complex.cos_add_sin_mul_I_pow]
  have hrhs : (‖x‖ ^ n) •
      ((Real.cos (n * quatAngle x) : ℍ) + (Real.sin (n * quatAngle x)) • I) =
      Quaternion.sliceEmbed I
        ((‖x‖ : ℂ) ^ n * (Complex.cos (↑n * ↑(quatAngle x)) +
          Complex.sin (↑n * ↑(quatAngle x)) * Complex.I)) := by
    have hinner : ((Real.cos (n * quatAngle x) : ℍ) + (Real.sin (n * quatAngle x)) • I) =
        Quaternion.sliceEmbed I ⟨Real.cos (n * quatAngle x), Real.sin (n * quatAngle x)⟩ := by
      rw [Quaternion.sliceEmbed_def]
    rw [hinner, ← Quaternion.sliceEmbed_smul]
    congr 1
    apply Complex.ext <;>
      simp [Complex.real_smul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact hrhs.symm

end PolarAndElementary

/-! ### 2. Real-Valued Original Functions and Laplace/Fourier-Fueter Integral Transforms -/

section IntegralTransforms

/-- Local Hölder continuity of a real-valued function $\eta : \mathbb{R} \to \mathbb{R}$ at $\tau$:
there exist $A > 0$, $\gamma \in (0, 1]$, and $\delta_0 > 0$ such that
$|\eta(\tau + \delta) - \eta(\tau)| \le A |\delta|^\gamma$ for $|\delta| \le \delta_0$. -/
def IsHolderAt (η : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∃ A > 0, ∃ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ δ₀ > 0,
    ∀ δ : ℝ, |δ| ≤ δ₀ → |η (τ + δ) - η τ| ≤ A * |δ| ^ γ

/-- Discontinuity of the first kind (existence of finite left- and right-hand limits) of
$\eta : \mathbb{R} \to \mathbb{R}$ at $\tau$. -/
def HasFirstKindDiscontinuityAt (η : ℝ → ℝ) (τ : ℝ) : Prop :=
  (∃ L₁ : ℝ, Filter.Tendsto η (nhdsWithin τ (Set.Iio τ)) (nhds L₁)) ∧
    (∃ L₂ : ℝ, Filter.Tendsto η (nhdsWithin τ (Set.Ioi τ)) (nhds L₂))

/-- Real-valued original function for one-sided Laplace and Fourier-Fueter transforms: piecewise
locally Hölder with at most finitely many first-kind discontinuities on every compact interval,
vanishing on $(-\infty, 0)$, and of strict exponential type on $[0, \infty)$. -/
def IsOriginalFunction (η : ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, ∃ S : Finset ℝ,
    (∀ τ ∈ Set.Icc a b, τ ∉ (S : Set ℝ) → IsHolderAt η τ) ∧
    (∀ τ ∈ S, HasFirstKindDiscontinuityAt η τ)) ∧
  (∀ τ < 0, η τ = 0) ∧
  (∃ M > 0, ∃ s₀ ≥ 0, ∀ τ ≥ 0, |η τ| < M * Real.exp (s₀ * τ))

/-- One-sided Laplace-Fueter transform
$\mathfrak{LF}\{\eta(\tau); x\} = \int_0^\infty \eta(\tau) e^{-x \tau} \, d\tau$. -/
noncomputable def laplaceFueter (η : ℝ → ℝ) (x : ℍ) : ℍ :=
  ∫ τ in Set.Ioi (0 : ℝ), η τ • NormedSpace.exp (-(τ : ℝ) • x)

/-- Definitional unfolding of `laplaceFueter`. -/
theorem laplaceFueter_def (η : ℝ → ℝ) (x : ℍ) :
    laplaceFueter η x = ∫ τ in Set.Ioi (0 : ℝ), η τ • NormedSpace.exp (-(τ : ℝ) • x) :=
  rfl

private noncomputable def quatStarCLM : ℍ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q ↦ Quaternion.star_smul r q }
    1 (fun q ↦ by simp)

/-- Conjugated one-sided Laplace-Fueter transform: for $\rho(x) > 0$ and integrable kernel,
$\overline{\mathfrak{LF}\{\eta; x\}} =
\int_0^\infty \eta(\tau) e^{-x_0 \tau}(\cos(\rho\tau) + I \sin(\rho\tau)) \, d\tau$. -/
theorem star_laplaceFueter {η : ℝ → ℝ} {x : ℍ} (hx : 0 < quatRho x)
    (hint : IntegrableOn (fun τ ↦ η τ • NormedSpace.exp (-(τ : ℝ) • x)) (Set.Ioi 0)) :
    star (laplaceFueter η x) =
      ∫ τ in Set.Ioi (0 : ℝ),
        (η τ * Real.exp (-x.re * τ)) •
          ((Real.cos (quatRho x * τ) : ℍ) + (Real.sin (quatRho x * τ)) • quatUnitIm x) := by
  have hcomm := quatStarCLM.integral_comp_comm hint
  rw [laplaceFueter_def, show star (∫ τ in Set.Ioi (0 : ℝ), η τ • NormedSpace.exp (-(τ : ℝ) • x)) =
      quatStarCLM (∫ τ in Set.Ioi (0 : ℝ), η τ • NormedSpace.exp (-(τ : ℝ) • x)) from rfl,
    ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  change star (η τ • NormedSpace.exp (-(τ : ℝ) • x)) = _
  rw [Quaternion.star_smul, star_quatExp_neg_smul hx τ, smul_smul]

/-- Fourier-Fueter cosine transform
$\mathfrak{FF}c\{\eta(\tau); x\} = \int_0^\infty \eta(\tau) \cos(x\tau) \, d\tau$. -/
noncomputable def fourierFueterCos (η : ℝ → ℝ) (x : ℍ) : ℍ :=
  ∫ τ in Set.Ioi (0 : ℝ), η τ • quatCos (τ • x)

/-- Definitional unfolding of `fourierFueterCos`. -/
theorem fourierFueterCos_def (η : ℝ → ℝ) (x : ℍ) :
    fourierFueterCos η x = ∫ τ in Set.Ioi (0 : ℝ), η τ • quatCos (τ • x) :=
  rfl

private lemma quatRho_smul_of_pos {x : ℍ} {τ : ℝ} (hτ : 0 < τ) :
    quatRho (τ • x) = τ * quatRho x := by
  rw [quatRho_def, Quaternion.im_smul, norm_smul, Real.norm_of_nonneg hτ.le, quatRho_def]

private lemma quatUnitIm_smul_of_pos {x : ℍ} (hx : 0 < quatRho x) {τ : ℝ} (hτ : 0 < τ) :
    quatUnitIm (τ • x) = quatUnitIm x := by
  rw [quatUnitIm_def, quatRho_smul_of_pos hτ, Quaternion.im_smul, smul_smul, quatUnitIm_def]
  congr 1; field_simp [hτ.ne', hx.ne']

private lemma quatCos_smul_eq_exp {x : ℍ} (hx : 0 < quatRho x) {τ : ℝ} (hτ : 0 < τ) :
    quatCos (τ • x) =
      (2⁻¹ : ℝ) • (NormedSpace.exp (-(τ : ℝ) • (quatUnitIm x * x)) +
        NormedSpace.exp (-(τ : ℝ) • (-(quatUnitIm x * x)))) := by
  have hρ : 0 < quatRho (τ • x) := by rw [quatRho_smul_of_pos hτ]; exact mul_pos hτ hx
  rw [quatCos_eq_exp hρ, quatUnitIm_smul_of_pos hx hτ, mul_smul_comm]
  simp only [neg_smul, smul_neg, neg_neg]

private lemma quatSin_smul_eq_exp {x : ℍ} (hx : 0 < quatRho x) {τ : ℝ} (hτ : 0 < τ) :
    quatSin (τ • x) =
      (2⁻¹ : ℝ) • (quatUnitIm x * (NormedSpace.exp (-(τ : ℝ) • (quatUnitIm x * x)) -
        NormedSpace.exp (-(τ : ℝ) • (-(quatUnitIm x * x))))) := by
  have hρ : 0 < quatRho (τ • x) := by rw [quatRho_smul_of_pos hτ]; exact mul_pos hτ hx
  rw [quatSin_eq_exp hρ, quatUnitIm_smul_of_pos hx hτ, mul_smul_comm]
  simp only [neg_smul, smul_neg, neg_neg]

/-- Equivalence between the Fourier-Fueter cosine transform and the one-sided Laplace-Fueter
transform at $y = I(x) x$ and $-y$:
$\mathfrak{FF}c\{\eta; x\} = \frac{1}{2}(\mathfrak{LF}\{\eta; y\} + \mathfrak{LF}\{\eta; -y\})$. -/
theorem fourierFueterCos_eq_laplaceFueter {η : ℝ → ℝ} {x : ℍ} (hx : 0 < quatRho x)
    (hint₁ : IntegrableOn (fun τ ↦ η τ • NormedSpace.exp (-(τ : ℝ) • (quatUnitIm x * x)))
      (Set.Ioi 0))
    (hint₂ : IntegrableOn (fun τ ↦ η τ • NormedSpace.exp (-(τ : ℝ) • (-(quatUnitIm x * x))))
      (Set.Ioi 0)) :
    fourierFueterCos η x =
      (2⁻¹ : ℝ) • (laplaceFueter η (quatUnitIm x * x) +
        laplaceFueter η (-(quatUnitIm x * x))) := by
  rw [fourierFueterCos_def, laplaceFueter_def, laplaceFueter_def, ← integral_add hint₁ hint₂,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  rw [quatCos_smul_eq_exp hx hτ, smul_comm, smul_add]

private lemma integrableOn_of_sliceEmbed_integrableOn {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) {f : ℝ → ℂ} {s : Set ℝ}
    (hint : IntegrableOn (fun τ ↦ Quaternion.sliceEmbed I (f τ)) s) :
    IntegrableOn f s := by
  obtain ⟨J, hJ, horth⟩ := Quaternion.exists_mem_imaginaryUnitSphere_orthogonal I
  let proj : ℍ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (Quaternion.sliceSplitCLE hI hJ horth).symm.toContinuousLinearMap
  have hcomp : proj ∘ (fun τ ↦ Quaternion.sliceEmbed I (f τ)) = f := by
    funext τ
    have hz : Quaternion.sliceEmbed I (f τ) = Quaternion.sliceSplitCLE hI hJ horth (f τ, 0) := by
      simp [Quaternion.sliceSplitCLE_apply]
    change ((Quaternion.sliceSplitCLE hI hJ horth).symm (Quaternion.sliceEmbed I (f τ))).1 = f τ
    rw [hz, ContinuousLinearEquiv.symm_apply_apply]
  have hint' : Integrable f (volume.restrict s) := hcomp ▸ proj.integrable_comp hint
  exact hint'

/-- Component decomposition of the Fourier-Fueter cosine transform for $\rho(x) > 0$:
$\mathfrak{FF}c\{\eta; x\} = V_0 - V_\rho I(x)$ with
$V_0 = \int_0^\infty \eta(\tau) \cosh(\rho\tau)\cos(x_0\tau) \, d\tau$ and
$V_\rho = \int_0^\infty \eta(\tau) \sinh(\rho\tau)\sin(x_0\tau) \, d\tau$. -/
theorem fourierFueterCos_decomp {η : ℝ → ℝ} {x : ℍ} (hx : 0 < quatRho x)
    (hint : IntegrableOn (fun τ ↦ η τ • quatCos (τ • x)) (Set.Ioi 0)) :
    fourierFueterCos η x =
      (((∫ τ in Set.Ioi (0 : ℝ),
          η τ * Real.cosh (quatRho x * τ) * Real.cos (x.re * τ)) : ℝ) : ℍ) -
        (∫ τ in Set.Ioi (0 : ℝ), η τ * Real.sinh (quatRho x * τ) * Real.sin (x.re * τ)) •
          quatUnitIm x := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  let fc : ℝ → ℂ := fun τ ↦
    ⟨η τ * Real.cosh (quatRho x * τ) * Real.cos (x.re * τ),
      -(η τ * Real.sinh (quatRho x * τ) * Real.sin (x.re * τ))⟩
  have hfc_eq : ∀ τ ∈ Set.Ioi (0 : ℝ),
      Quaternion.sliceEmbed I (fc τ) = η τ • quatCos (τ • x) := by
    intro τ hτ
    rw [Quaternion.sliceEmbed_def, quatCos_def, quatUnitIm_smul_of_pos hx hτ,
      quatRho_smul_of_pos hτ, Quaternion.re_smul, smul_sub, ← Quaternion.coe_smul, smul_smul]
    dsimp only [fc]
    rw [neg_smul, ← sub_eq_add_neg]
    congr 1
    · congr 1; simp only [smul_eq_mul, mul_comm τ (quatRho x), mul_comm τ x.re]; ring
    · congr 1; simp only [smul_eq_mul, mul_comm τ (quatRho x), mul_comm τ x.re]; ring
  have hint_fc : IntegrableOn fc (Set.Ioi (0 : ℝ)) :=
    integrableOn_of_sliceEmbed_integrableOn hI
      (hint.congr_fun (fun τ hτ ↦ (hfc_eq τ hτ).symm) measurableSet_Ioi)
  rw [fourierFueterCos_def, setIntegral_congr_fun measurableSet_Ioi
    (fun τ hτ ↦ (hfc_eq τ hτ).symm)]
  have hcomm' : ∫ τ in Set.Ioi (0 : ℝ), Quaternion.sliceEmbed I (fc τ) =
      Quaternion.sliceEmbed I (∫ τ in Set.Ioi (0 : ℝ), fc τ) := by
    simpa [Quaternion.sliceEmbedCLM_apply] using
      (Quaternion.sliceEmbedCLM I).integral_comp_comm hint_fc
  rw [hcomm', Quaternion.sliceEmbed_def]
  have hre_int : (∫ τ in Set.Ioi (0 : ℝ), fc τ).re =
      ∫ τ in Set.Ioi (0 : ℝ), η τ * Real.cosh (quatRho x * τ) * Real.cos (x.re * τ) :=
    (Complex.reCLM.integral_comp_comm hint_fc).symm
  have him_int : (∫ τ in Set.Ioi (0 : ℝ), fc τ).im =
      -(∫ τ in Set.Ioi (0 : ℝ), η τ * Real.sinh (quatRho x * τ) * Real.sin (x.re * τ)) := by
    have h := (Complex.imCLM.integral_comp_comm hint_fc).symm
    change (∫ τ in Set.Ioi (0 : ℝ), fc τ).im =
      ∫ τ in Set.Ioi (0 : ℝ), -(η τ * Real.sinh (quatRho x * τ) * Real.sin (x.re * τ)) at h
    rw [h, integral_neg]
  rw [hre_int, him_int, neg_smul, sub_eq_add_neg]

/-- Fourier-Fueter sine transform
$\mathfrak{FF}s\{\eta(\tau); x\} = \int_0^\infty \eta(\tau) \sin(x\tau) \, d\tau$. -/
noncomputable def fourierFueterSin (η : ℝ → ℝ) (x : ℍ) : ℍ :=
  ∫ τ in Set.Ioi (0 : ℝ), η τ • quatSin (τ • x)

/-- Definitional unfolding of `fourierFueterSin`. -/
theorem fourierFueterSin_def (η : ℝ → ℝ) (x : ℍ) :
    fourierFueterSin η x = ∫ τ in Set.Ioi (0 : ℝ), η τ • quatSin (τ • x) :=
  rfl

/-- Equivalence between the Fourier-Fueter sine transform and the one-sided Laplace-Fueter
transform at $y = I(x) x$ and $-y$:
$\mathfrak{FF}s\{\eta; x\} =
\frac{I(x)}{2}(\mathfrak{LF}\{\eta; y\} - \mathfrak{LF}\{\eta; -y\})$. -/
theorem fourierFueterSin_eq_laplaceFueter {η : ℝ → ℝ} {x : ℍ} (hx : 0 < quatRho x)
    (hint₁ : IntegrableOn (fun τ ↦ η τ • NormedSpace.exp (-(τ : ℝ) • (quatUnitIm x * x)))
      (Set.Ioi 0))
    (hint₂ : IntegrableOn (fun τ ↦ η τ • NormedSpace.exp (-(τ : ℝ) • (-(quatUnitIm x * x))))
      (Set.Ioi 0)) :
    fourierFueterSin η x =
      (2⁻¹ : ℝ) • (quatUnitIm x * (laplaceFueter η (quatUnitIm x * x) -
        laplaceFueter η (-(quatUnitIm x * x)))) := by
  have hsub : IntegrableOn
      (fun τ ↦ η τ • NormedSpace.exp (-(τ : ℝ) • (quatUnitIm x * x)) -
        η τ • NormedSpace.exp (-(τ : ℝ) • (-(quatUnitIm x * x)))) (Set.Ioi 0) :=
    hint₁.sub hint₂
  rw [fourierFueterSin_def, laplaceFueter_def, laplaceFueter_def, ← integral_sub hint₁ hint₂,
    ← integral_const_mul_of_integrable hsub, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  rw [quatSin_smul_eq_exp hx hτ, smul_comm, ← mul_smul_comm, smul_sub]

/-- Component decomposition of the Fourier-Fueter sine transform for $\rho(x) > 0$:
$\mathfrak{FF}s\{\eta; x\} = V_0 + (-V_\rho) I(x)$ with
$V_0 = \int_0^\infty \eta(\tau) \cosh(\rho\tau)\sin(x_0\tau) \, d\tau$ and
$-V_\rho = \int_0^\infty \eta(\tau) \sinh(\rho\tau)\cos(x_0\tau) \, d\tau$. -/
theorem fourierFueterSin_decomp {η : ℝ → ℝ} {x : ℍ} (hx : 0 < quatRho x)
    (hint : IntegrableOn (fun τ ↦ η τ • quatSin (τ • x)) (Set.Ioi 0)) :
    fourierFueterSin η x =
      (((∫ τ in Set.Ioi (0 : ℝ),
          η τ * Real.cosh (quatRho x * τ) * Real.sin (x.re * τ)) : ℝ) : ℍ) +
        (∫ τ in Set.Ioi (0 : ℝ), η τ * Real.sinh (quatRho x * τ) * Real.cos (x.re * τ)) •
          quatUnitIm x := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  let fs : ℝ → ℂ := fun τ ↦
    ⟨η τ * Real.cosh (quatRho x * τ) * Real.sin (x.re * τ),
      η τ * Real.sinh (quatRho x * τ) * Real.cos (x.re * τ)⟩
  have hfs_eq : ∀ τ ∈ Set.Ioi (0 : ℝ),
      Quaternion.sliceEmbed I (fs τ) = η τ • quatSin (τ • x) := by
    intro τ hτ
    rw [Quaternion.sliceEmbed_def, quatSin_def, quatUnitIm_smul_of_pos hx hτ,
      quatRho_smul_of_pos hτ, Quaternion.re_smul, smul_add, ← Quaternion.coe_smul, smul_smul]
    dsimp only [fs]
    congr 1
    · congr 1; simp only [smul_eq_mul, mul_comm τ (quatRho x), mul_comm τ x.re]; ring
    · congr 1; simp only [smul_eq_mul, mul_comm τ (quatRho x), mul_comm τ x.re]; ring
  have hint_fs : IntegrableOn fs (Set.Ioi (0 : ℝ)) :=
    integrableOn_of_sliceEmbed_integrableOn hI
      (hint.congr_fun (fun τ hτ ↦ (hfs_eq τ hτ).symm) measurableSet_Ioi)
  rw [fourierFueterSin_def, setIntegral_congr_fun measurableSet_Ioi
    (fun τ hτ ↦ (hfs_eq τ hτ).symm)]
  have hcomm' : ∫ τ in Set.Ioi (0 : ℝ), Quaternion.sliceEmbed I (fs τ) =
      Quaternion.sliceEmbed I (∫ τ in Set.Ioi (0 : ℝ), fs τ) := by
    simpa [Quaternion.sliceEmbedCLM_apply] using
      (Quaternion.sliceEmbedCLM I).integral_comp_comm hint_fs
  rw [hcomm', Quaternion.sliceEmbed_def]
  have hre_int : (∫ τ in Set.Ioi (0 : ℝ), fs τ).re =
      ∫ τ in Set.Ioi (0 : ℝ), η τ * Real.cosh (quatRho x * τ) * Real.sin (x.re * τ) :=
    (Complex.reCLM.integral_comp_comm hint_fs).symm
  have him_int : (∫ τ in Set.Ioi (0 : ℝ), fs τ).im =
      ∫ τ in Set.Ioi (0 : ℝ), η τ * Real.sinh (quatRho x * τ) * Real.cos (x.re * τ) :=
    (Complex.imCLM.integral_comp_comm hint_fs).symm
  rw [hre_int, him_int]

end IntegralTransforms

/-! ### 3. Quaternionic Bessel Functions, Neumann Expansion, and Chebyshev Representations -/

section QuaternionicBessel

/-- Quaternionic Bessel function of the first kind of integer order $n \in \mathbb{N}$:
$J_n(x) = \sum_{m=0}^\infty \frac{(-1)^m}{m!(n+m)!} \left(\frac{x}{2}\right)^{n+2m}$. -/
noncomputable def quatBesselJ (n : ℕ) (x : ℍ) : ℍ :=
  ∑' m : ℕ, ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) •
    ((2⁻¹ : ℝ) • x) ^ (n + 2 * m)

/-- Definitional unfolding of `quatBesselJ`. -/
theorem quatBesselJ_def (n : ℕ) (x : ℍ) :
    quatBesselJ n x =
      ∑' m : ℕ, ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) •
        ((2⁻¹ : ℝ) • x) ^ (n + 2 * m) :=
  rfl

/-- Absolute summability of the power series defining `quatBesselJ n x`. -/
theorem summable_norm_quatBesselJ (n : ℕ) (x : ℍ) :
    Summable fun m : ℕ ↦
      ‖((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) •
        ((2⁻¹ : ℝ) • x) ^ (n + 2 * m)‖ := by
  set r : ℝ := ‖(2⁻¹ : ℝ) • x‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial (r ^ 2)).mul_left (r ^ n))
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ) * ((n + m).factorial : ℝ)),
    norm_pow, pow_add, pow_mul]
  have hfac : (1 : ℝ) ≤ ((n + m).factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos (n + m))
  calc 1 / ((m.factorial : ℝ) * ((n + m).factorial : ℝ)) * (r ^ n * (r ^ 2) ^ m)
      ≤ 1 / ((m.factorial : ℝ) * 1) * (r ^ n * (r ^ 2) ^ m) := by gcongr
    _ = r ^ n * ((r ^ 2) ^ m / (m.factorial : ℝ)) := by ring

/-- `HasSum` power-series characterization of `quatBesselJ n x`. -/
theorem hasSum_quatBesselJ (n : ℕ) (x : ℍ) :
    HasSum
      (fun m : ℕ ↦ ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) •
        ((2⁻¹ : ℝ) • x) ^ (n + 2 * m))
      (quatBesselJ n x) :=
  (summable_norm_quatBesselJ n x).of_norm.hasSum

/-- Slice-embedding compatibility: for every $I \in \mathbb{S}$, $z \in \mathbb{C}$, and
$n \in \mathbb{N}$, `quatBesselJ n (sliceEmbed I z) = sliceEmbed I (Complex.besselJ n z)`. -/
theorem quatBesselJ_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (n : ℕ) (z : ℂ) :
    quatBesselJ n (Quaternion.sliceEmbed I z) = Quaternion.sliceEmbed I (Complex.besselJ n z) := by
  have hcs := (Complex.hasSum_besselJ_natCast n z).map (Quaternion.sliceEmbedCLM I)
    (Quaternion.sliceEmbedCLM I).continuous
  rw [Quaternion.sliceEmbedCLM_apply] at hcs
  refine (hasSum_quatBesselJ n (Quaternion.sliceEmbed I z)).unique ?_
  refine hcs.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Quaternion.sliceEmbedCLM_apply]
  have hterm : (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + n) /
        ((m.factorial : ℂ) * ((m + n).factorial : ℂ)) =
      ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) •
        ((2⁻¹ : ℝ) • z) ^ (n + 2 * m) := by
    rw [Complex.real_smul, Complex.real_smul]; push_cast
    rw [show n + 2 * m = 2 * m + n by omega, show n + m = m + n by omega,
      show (2⁻¹ : ℂ) * z = z / 2 by ring]
    ring
  rw [hterm, Quaternion.sliceEmbed_smul, Quaternion.sliceEmbed_pow hI, Quaternion.sliceEmbed_smul]

private lemma neumann_coeff_telescoping (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ (N - n) * ((m + 2 * n : ℕ) * (m + n - 1).factorial : ℝ)) /
        ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ)) = 0 := by
  have hterm (n : ℕ) (hn : n ≤ N) :
      (N : ℝ) * (((-1 : ℝ) ^ (N - n) * ((m + 2 * n : ℕ) * (m + n - 1).factorial : ℝ)) /
        ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ))) =
      (if n = 0 then 0 else
        (-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ) /
          (((n - 1).factorial : ℝ) * ((N - n).factorial : ℝ) *
            ((m + n + N - 1).factorial : ℝ))) -
      (if n = N then 0 else
        (-1 : ℝ) ^ (N - (n + 1)) * ((m + (n + 1) - 1).factorial : ℝ) /
          ((n.factorial : ℝ) * ((N - (n + 1)).factorial : ℝ) *
            ((m + (n + 1) + N - 1).factorial : ℝ))) := by
    have hn_fac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hNn_fac : ((N - n).factorial : ℝ) ≠ 0 := by positivity
    have hmnN_fac : ((m + n + N).factorial : ℝ) ≠ 0 := by positivity
    have hsplit : (N : ℝ) * (m + 2 * n : ℕ) =
        (n : ℝ) * (m + n + N : ℕ) + ((N - n : ℕ) : ℝ) * (m + n : ℕ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    have h1 : (n : ℝ) * (m + n + N : ℕ) * ((-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ)) /
          ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ)) =
        if n = 0 then 0 else
          (-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ) /
            (((n - 1).factorial : ℝ) * ((N - n).factorial : ℝ) *
              ((m + n + N - 1).factorial : ℝ)) := by
      split_ifs with h0
      · subst h0; simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h0
        have hnf : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, Nat.factorial_succ]
          push_cast [hn1]; ring
        have hmnNf : ((m + n + N).factorial : ℝ) =
            (m + n + N : ℕ) * ((m + n + N - 1).factorial : ℝ) := by
          have hpos : 1 ≤ m + n + N := by omega
          conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ]
          push_cast [hpos]; ring
        rw [hnf, hmnNf]
        have hnz1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hnz2 : ((m + n + N : ℕ) : ℝ) ≠ 0 := by positivity
        have hnz3 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
        have hnz4 : ((m + n + N - 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hnz1, hnz2, hnz3, hnz4, hNn_fac]
    have h2 : ((N - n : ℕ) : ℝ) * (m + n : ℕ) *
          ((-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ)) /
          ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ)) =
        -(if n = N then 0 else
          (-1 : ℝ) ^ (N - (n + 1)) * ((m + (n + 1) - 1).factorial : ℝ) /
            ((n.factorial : ℝ) * ((N - (n + 1)).factorial : ℝ) *
              ((m + (n + 1) + N - 1).factorial : ℝ))) := by
      split_ifs with hEq
      · subst hEq; simp
      · have hlt : n < N := lt_of_le_of_ne hn hEq
        have hNnf : ((N - n).factorial : ℝ) =
            ((N - n : ℕ) : ℝ) * ((N - (n + 1)).factorial : ℝ) := by
          have hstep : N - n = (N - (n + 1)) + 1 := by omega
          conv_lhs => rw [hstep, Nat.factorial_succ]
          rw [← hstep]; push_cast; ring
        have hmnf : ((m + (n + 1) - 1).factorial : ℝ) =
            (m + n : ℕ) * ((m + n - 1).factorial : ℝ) := by
          have heq : m + (n + 1) - 1 = (m + n - 1) + 1 := by omega
          rw [heq, Nat.factorial_succ, show m + n - 1 + 1 = m + n by omega]
          push_cast; ring
        have hpow : (-1 : ℝ) ^ (N - n) = -((-1 : ℝ) ^ (N - (n + 1))) := by
          rw [show N - n = (N - (n + 1)) + 1 by omega, pow_succ]; ring
        have hidx : m + (n + 1) + N - 1 = m + n + N := by omega
        rw [hNnf, hmnf, hpow, hidx]
        have hnz1 : ((N - n : ℕ) : ℝ) ≠ 0 := by
          have : 0 < N - n := by omega
          exact_mod_cast this.ne'
        have hnz2 : ((N - (n + 1)).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hn_fac, hmnN_fac, hnz1, hnz2]
    calc (N : ℝ) * (((-1 : ℝ) ^ (N - n) * ((m + 2 * n : ℕ) * (m + n - 1).factorial : ℝ)) /
            ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ)))
        = (((N : ℝ) * (m + 2 * n : ℕ)) *
            ((-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ))) /
            ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ)) := by
          ring
      _ = ((n : ℝ) * (m + n + N : ℕ) * ((-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ)) /
            ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ))) +
          (((N - n : ℕ) : ℝ) * (m + n : ℕ) * ((-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ)) /
            ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ))) := by
          rw [hsplit, add_mul, add_div]
      _ = _ := by rw [h1, h2, sub_eq_add_neg]
  refine mul_left_cancel₀ (by positivity : (N : ℝ) ≠ 0) ?_
  rw [mul_zero, Finset.mul_sum]
  let b : ℕ → ℝ := fun n ↦
    if n = 0 ∨ N < n then 0 else
      (-1 : ℝ) ^ (N - n) * ((m + n - 1).factorial : ℝ) /
        (((n - 1).factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N - 1).factorial : ℝ))
  have htele : ∑ n ∈ Finset.range (N + 1),
      (N : ℝ) * (((-1 : ℝ) ^ (N - n) * ((m + 2 * n : ℕ) * (m + n - 1).factorial : ℝ)) /
        ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ))) =
      ∑ n ∈ Finset.range (N + 1), (b n - b (n + 1)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [hterm n hn_le]
    congr 1
    · dsimp only [b]; by_cases h0 : n = 0 <;> simp [h0, not_lt.mpr hn_le]
    · dsimp only [b]
      by_cases hEq : n = N
      · simp [hEq]
      · simp [not_lt.mpr (by omega : n + 1 ≤ N), hEq]
  rw [htele, Finset.sum_range_sub']; simp [b]

/-- **Neumann power expansion** of $(x / 2)^m$ in quaternionic Bessel functions: for every
$m \ge 1$ and $x \in \mathbb{H}$,
$\left(\frac{x}{2}\right)^m = \sum_{n=0}^\infty \frac{(m + 2n)(m + n - 1)!}{n!} J_{m + 2n}(x)$. -/
theorem hasSum_half_pow_eq_quatBesselJ {m : ℕ} (hm : 1 ≤ m) (x : ℍ) :
    HasSum
      (fun n : ℕ ↦
        ((((m + 2 * n : ℕ) * (m + n - 1).factorial : ℝ) / (n.factorial : ℝ))) •
          quatBesselJ (m + 2 * n) x)
      (((2⁻¹ : ℝ) • x) ^ m) := by
  set y : ℍ := (2⁻¹ : ℝ) • x
  set r : ℝ := ‖y‖
  let term : ℕ × ℕ → ℍ := fun p ↦
    (((-1 : ℝ) ^ p.2 * ((m + 2 * p.1 : ℕ) * (m + p.1 - 1).factorial : ℝ)) /
      ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) * ((m + 2 * p.1 + p.2).factorial : ℝ))) •
      y ^ (m + 2 * (p.1 + p.2))
  have hterm_norm (p : ℕ × ℕ) :
      ‖term p‖ ≤ (r ^ m * (r ^ 2) ^ p.1 / (p.1.factorial : ℝ)) *
        ((r ^ 2) ^ p.2 / (p.2.factorial : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m + 2 * p.1 : ℕ) * (m + p.1 - 1).factorial),
      abs_of_pos (by positivity :
        (0 : ℝ) < (p.1.factorial : ℝ) * (p.2.factorial : ℝ) * ((m + 2 * p.1 + p.2).factorial : ℝ)),
      norm_pow, pow_add, pow_mul, pow_add]
    have hfac_ineq : ((m + 2 * p.1 : ℕ) * (m + p.1 - 1).factorial : ℝ) ≤
        ((m + 2 * p.1 + p.2).factorial : ℝ) := by
      have hnat : (m + 2 * p.1) * (m + p.1 - 1).factorial ≤ (m + 2 * p.1 + p.2).factorial := by
        have hle1 : (m + p.1 - 1).factorial ≤ (m + 2 * p.1 - 1).factorial :=
          Nat.factorial_le (by omega)
        have hpos : 1 ≤ m + 2 * p.1 := by omega
        have hstep : (m + 2 * p.1) * (m + 2 * p.1 - 1).factorial = (m + 2 * p.1).factorial := by
          conv_rhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hpos]
        exact (Nat.mul_le_mul_left _ hle1).trans (hstep.le.trans (Nat.factorial_le (by omega)))
      exact_mod_cast hnat
    have h1 : ((m + 2 * p.1 : ℕ) * (m + p.1 - 1).factorial : ℝ) /
          ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) * ((m + 2 * p.1 + p.2).factorial : ℝ)) ≤
        1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith [show (0 : ℝ) ≤ (p.1.factorial : ℝ) * (p.2.factorial : ℝ) by positivity]
    calc ((m + 2 * p.1 : ℕ) * (m + p.1 - 1).factorial : ℝ) /
            ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) * ((m + 2 * p.1 + p.2).factorial : ℝ)) *
          (r ^ m * ((r ^ 2) ^ p.1 * (r ^ 2) ^ p.2))
        ≤ 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
            (r ^ m * ((r ^ 2) ^ p.1 * (r ^ 2) ^ p.2)) := by gcongr
      _ = (r ^ m * (r ^ 2) ^ p.1 / (p.1.factorial : ℝ)) *
            ((r ^ 2) ^ p.2 / (p.2.factorial : ℝ)) := by ring
  have hsum_dom : Summable fun p : ℕ × ℕ ↦
      (r ^ m * (r ^ 2) ^ p.1 / (p.1.factorial : ℝ)) * ((r ^ 2) ^ p.2 / (p.2.factorial : ℝ)) := by
    have hleft : Summable fun k : ℕ ↦ r ^ m * (r ^ 2) ^ k / (k.factorial : ℝ) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (r ^ 2)).mul_left (r ^ m)
    have hr0 : 0 ≤ r := norm_nonneg y
    exact Summable.mul_of_nonneg hleft (Real.summable_pow_div_factorial (r ^ 2))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hterm_summable : Summable term :=
    (hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm).of_norm
  have hfiber : ∀ N : ℕ,
      HasSum (fun p : {p : ℕ × ℕ // p.1 + p.2 = N} ↦ term p.1)
        (if N = 0 then y ^ m else 0) := by
    intro N
    let e : Fin (N + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = N} :=
      { toFun := fun i ↦ ⟨(i.1, N - i.1), by omega⟩
        invFun := fun p ↦ ⟨p.1.1, by omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun ⟨⟨n, k⟩, hnk⟩ ↦ Subtype.ext <| Prod.ext rfl (by dsimp; omega) }
    rw [← e.hasSum_iff]
    have hsum_val : ∑ i : Fin (N + 1), term (e i).1 = if N = 0 then y ^ m else 0 := by
      have hcongr : ∑ i : Fin (N + 1), term (e i).1 =
          ∑ n ∈ Finset.range (N + 1),
            (((-1 : ℝ) ^ (N - n) * ((m + 2 * n : ℕ) * (m + n - 1).factorial : ℝ)) /
              ((n.factorial : ℝ) * ((N - n).factorial : ℝ) * ((m + n + N).factorial : ℝ))) •
              y ^ (m + 2 * N) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he1 : (e i).1.1 = i.1 := rfl
        have he2 : (e i).1.2 = N - i.1 := rfl
        dsimp only [term]
        rw [he1, he2, show i.1 + (N - i.1) = N by omega,
          show m + 2 * i.1 + (N - i.1) = m + i.1 + N by omega]
      rw [hcongr, ← Finset.sum_smul]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Nat.reduceAdd, Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul,
          mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, ↓reduceIte]
        have hfac : ((m : ℝ) * ((m - 1).factorial : ℝ)) / (m.factorial : ℝ) = 1 := by
          have hmfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ]
            push_cast [hm]; ring
          rw [hmfac, div_self (by positivity)]
        rw [hfac, one_smul]
      · rw [neumann_coeff_telescoping m N hm hN, zero_smul, ite_eq_right hN.ne']
    rw [← hsum_val]
    exact hasSum_fintype (fun i : Fin (N + 1) ↦ term (e i).1)
  have hprod : HasSum term (y ^ m) := by
    have hsigma : HasSum (fun p : (N : ℕ) × {q : ℕ × ℕ // q.1 + q.2 = N} ↦ term p.2.1)
        (y ^ m) :=
      (hasSum_ite_eq 0 (y ^ m)).sigma_of_hasSum hfiber
        ((Equiv.sigmaFiberEquiv (fun q : ℕ × ℕ ↦ q.1 + q.2)).summable_iff.mpr hterm_summable)
    exact (Equiv.sigmaFiberEquiv (fun q : ℕ × ℕ ↦ q.1 + q.2)).hasSum_iff.mp hsigma
  refine hprod.prod_fiberwise fun n ↦ ?_
  refine ((hasSum_quatBesselJ (m + 2 * n) x).const_smul
    (((m + 2 * n : ℕ) * (m + n - 1).factorial : ℝ) / (n.factorial : ℝ))).congr_fun fun k ↦ ?_
  dsimp only [term]
  rw [smul_smul, show m + 2 * (n + k) = m + 2 * n + 2 * k by omega]
  congr 1; ring

/-- Chebyshev weight $\tilde{\eta}_k(\tau) = \frac{\cos(k \arccos \tau)}{\sqrt{1 - \tau^2}}$ on
$[0, 1)$, extended by $0$ outside $[0, 1)$. -/
noncomputable def chebyshevWeight (k : ℕ) (τ : ℝ) : ℝ :=
  if 0 ≤ τ ∧ τ < 1 then Real.cos (k * Real.arccos τ) / Real.sqrt (1 - τ ^ 2) else 0

/-- Definitional unfolding of `chebyshevWeight`. -/
theorem chebyshevWeight_def (k : ℕ) (τ : ℝ) :
    chebyshevWeight k τ =
      if 0 ≤ τ ∧ τ < 1 then Real.cos (k * Real.arccos τ) / Real.sqrt (1 - τ ^ 2) else 0 :=
  rfl

private lemma complex_besselJ_cos_integral_shift (k : ℕ) (z : ℂ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (z * Real.sin θ - ((k : ℤ) : ℂ) * θ)) =
      Complex.exp (-(Complex.I * ((k : ℤ) : ℂ) * (Real.pi / 2))) *
        (2 * ∫ t in (0 : ℝ)..Real.pi,
          (Real.cos ((k : ℕ) * t) : ℂ) * Complex.exp (Complex.I * z * Real.cos t)) := by
  have hper : Function.Periodic
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (z * Real.sin θ - ((k : ℤ) : ℂ) * θ)))
      (2 * Real.pi) := by
    intro θ
    dsimp only
    have harg : Complex.I * (z * Real.sin (θ + 2 * Real.pi) -
          ((k : ℤ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (z * Real.sin θ - ((k : ℤ) : ℂ) * θ) +
          ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Real.sin_add_two_pi]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hpi : ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (z * Real.sin θ - ((k : ℤ) : ℂ) * θ)) =
      ∫ θ in (-Real.pi + Real.pi / 2)..(Real.pi + Real.pi / 2),
        Complex.exp (Complex.I * (z * Real.sin θ - ((k : ℤ) : ℂ) * θ)) := by
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi + Real.pi / 2)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show -Real.pi + Real.pi / 2 + 2 * Real.pi = Real.pi + Real.pi / 2 by ring] at h1
    exact h1
  have hshift : ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (z * Real.sin θ - ((k : ℤ) : ℂ) * θ)) =
      Complex.exp (-(Complex.I * ((k : ℤ) : ℂ) * (Real.pi / 2))) *
        ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (z * Real.cos t - ((k : ℤ) : ℂ) * t)) := by
    rw [hpi, ← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.sin_add_pi_div_two, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hshift]; congr 1
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (z * Real.cos t - ((k : ℤ) : ℂ) * t))
  have hg_cont : Continuous g := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
  have hneg : ∫ t in (-Real.pi)..0, g t = ∫ t in (0 : ℝ)..Real.pi, g (-t) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g).symm
    rwa [neg_zero] at h
  have hcont_neg : Continuous fun t : ℝ ↦ g (-t) := hg_cont.comp continuous_neg
  rw [hneg, ← intervalIntegral.integral_add (hcont_neg.intervalIntegrable 0 Real.pi)
    (hg_cont.intervalIntegrable 0 Real.pi), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [g]
  rw [Real.cos_neg]
  have h1 : Complex.I * (z * Real.cos t - ((k : ℤ) : ℂ) * (-t : ℝ)) =
      Complex.I * z * Real.cos t + (((k : ℕ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * (z * Real.cos t - ((k : ℤ) : ℂ) * t) =
      Complex.I * z * Real.cos t + -(((k : ℕ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  conv_rhs => rw [Complex.ofReal_cos, Complex.cos]
  ring

private lemma complex_cos_besselJ_even (n : ℕ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos ((2 * n : ℕ) * θ) : ℂ) * Complex.cos (z * Real.cos θ) =
      ((Real.pi / 2) * (-1 : ℝ) ^ n : ℂ) * Complex.besselJ (2 * n : ℕ) z := by
  have hJ := Complex.besselJ_int_eq_integral (2 * n : ℤ) z
  have hcast_z : ((2 * n : ℤ) : ℂ) = ((2 * n : ℕ) : ℂ) := by push_cast; rfl
  have hshift := complex_besselJ_cos_integral_shift (2 * n) z
  have hfac : Complex.exp (-(Complex.I * (((2 * n : ℕ) : ℤ) : ℂ) * (Real.pi / 2))) =
      (-1 : ℂ) ^ n := by
    have h1 : -(Complex.I * (((2 * n : ℕ) : ℤ) : ℂ) * (Real.pi / 2)) =
        (n : ℂ) * (-(Real.pi * Complex.I)) := by push_cast; ring
    rw [h1, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hhalf : ∫ t in (0 : ℝ)..Real.pi,
        (Real.cos ((2 * n : ℕ) * t) : ℂ) * Complex.exp (Complex.I * z * Real.cos t) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos ((2 * n : ℕ) * θ) : ℂ) * Complex.cos (z * Real.cos θ) := by
    let h : ℝ → ℂ := fun t ↦
      (Real.cos ((2 * n : ℕ) * t) : ℂ) * Complex.exp (Complex.I * z * Real.cos t)
    have hh_cont : Continuous h := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hh_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hflip : ∫ t in (Real.pi / 2)..Real.pi, h t =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), h (Real.pi - θ) := by
      have := intervalIntegral.integral_comp_sub_left h Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
      exact this.symm
    have hh_sub : Continuous fun θ : ℝ ↦ h (Real.pi - θ) :=
      hh_cont.comp (continuous_const.sub continuous_id)
    rw [hflip, ← intervalIntegral.integral_add (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hh_sub.intervalIntegrable 0 (Real.pi / 2)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [h]
    have hcos_even : Real.cos ((2 * n : ℕ) * (Real.pi - θ)) = Real.cos ((2 * n : ℕ) * θ) := by
      have hsub : ((2 * n : ℕ) : ℝ) * (Real.pi - θ) =
          -(↑(2 * n) * θ) + (n : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hsub, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [hcos_even, Real.cos_pi_sub, Complex.ofReal_neg, Complex.cos,
      show Complex.I * z * (Real.cos θ : ℂ) = z * Real.cos θ * Complex.I by ring,
      show Complex.I * z * -(Real.cos θ : ℂ) = -(z * Real.cos θ) * Complex.I by ring]
    ring
  rw [hfac, hhalf, show (((2 * n : ℕ) : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) by push_cast; rfl] at hshift
  rw [hshift, hcast_z] at hJ
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  set I0 := ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.cos ((2 * n : ℕ) * θ) : ℂ) * Complex.cos (z * Real.cos θ)
  rw [hJ]
  have hstep : ((Real.pi / 2 : ℂ) * (-1 : ℂ) ^ n) *
      ((2 * (Real.pi : ℂ))⁻¹ * ((-1 : ℂ) ^ n * (2 * (2 * I0)))) = I0 := by
    calc ((Real.pi / 2 : ℂ) * (-1 : ℂ) ^ n) *
          ((2 * (Real.pi : ℂ))⁻¹ * ((-1 : ℂ) ^ n * (2 * (2 * I0))))
        = ((Real.pi : ℂ) / 2 * (2 * (Real.pi : ℂ))⁻¹ * 4) *
            (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * I0) := by ring
      _ = 1 * (1 * I0) := by rw [hsign, show (Real.pi : ℂ) / 2 * (2 * (Real.pi : ℂ))⁻¹ * 4 = 1 by
          field_simp [hpi_ne]; ring]
      _ = I0 := by ring
  push_cast; exact hstep.symm

private lemma complex_sin_besselJ_odd (n : ℕ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) * Complex.sin (z * Real.cos θ) =
      ((Real.pi / 2) * (-1 : ℝ) ^ n : ℂ) * Complex.besselJ (2 * n + 1 : ℕ) z := by
  have hJ := Complex.besselJ_int_eq_integral (2 * n + 1 : ℤ) z
  have hcast_z : ((2 * n + 1 : ℤ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hshift := complex_besselJ_cos_integral_shift (2 * n + 1) z
  have hfac : Complex.exp (-(Complex.I * (((2 * n + 1 : ℕ) : ℤ) : ℂ) * (Real.pi / 2))) =
      (-Complex.I) * (-1 : ℂ) ^ n := by
    have h1 : -(Complex.I * (((2 * n + 1 : ℕ) : ℤ) : ℂ) * (Real.pi / 2)) =
        (-(Real.pi / 2 * Complex.I)) + (n : ℂ) * (-(Real.pi * Complex.I)) := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      Complex.inv_I]
  have hhalf : ∫ t in (0 : ℝ)..Real.pi,
        (Real.cos ((2 * n + 1 : ℕ) * t) : ℂ) * Complex.exp (Complex.I * z * Real.cos t) =
      (2 * Complex.I) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) * Complex.sin (z * Real.cos θ) := by
    let h : ℝ → ℂ := fun t ↦
      (Real.cos ((2 * n + 1 : ℕ) * t) : ℂ) * Complex.exp (Complex.I * z * Real.cos t)
    have hh_cont : Continuous h := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hh_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hflip : ∫ t in (Real.pi / 2)..Real.pi, h t =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), h (Real.pi - θ) := by
      have := intervalIntegral.integral_comp_sub_left h Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
      exact this.symm
    have hh_sub : Continuous fun θ : ℝ ↦ h (Real.pi - θ) :=
      hh_cont.comp (continuous_const.sub continuous_id)
    rw [hflip, ← intervalIntegral.integral_add (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hh_sub.intervalIntegrable 0 (Real.pi / 2)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [h]
    have hcos_odd : Real.cos ((2 * n + 1 : ℕ) * (Real.pi - θ)) =
        -Real.cos ((2 * n + 1 : ℕ) * θ) := by
      have hsub : ((2 * n + 1 : ℕ) : ℝ) * (Real.pi - θ) =
          (-(↑(2 * n + 1) * θ) + Real.pi) + (n : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hsub, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_neg]
    rw [hcos_odd, Complex.ofReal_neg, Real.cos_pi_sub, Complex.ofReal_neg, Complex.sin,
      show Complex.I * z * (Real.cos θ : ℂ) = z * Real.cos θ * Complex.I by ring,
      show Complex.I * z * -(Real.cos θ : ℂ) = -(z * Real.cos θ * Complex.I) by ring]
    field_simp [Complex.I_ne_zero]
    linear_combination
      -(Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) *
        (Complex.exp (-(z * Real.cos θ * Complex.I)) -
          Complex.exp (z * Real.cos θ * Complex.I)) * Complex.I_sq
  rw [hfac, hhalf, show (((2 * n + 1 : ℕ) : ℤ) : ℂ) = ((2 * n + 1 : ℤ) : ℂ) by push_cast; rfl]
    at hshift
  rw [hshift, hcast_z] at hJ
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  set I0 := ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) * Complex.sin (z * Real.cos θ)
  rw [hJ]
  have hstep : ((Real.pi / 2 : ℂ) * (-1 : ℂ) ^ n) *
      ((2 * (Real.pi : ℂ))⁻¹ * ((-Complex.I) * (-1 : ℂ) ^ n * (2 * (2 * Complex.I * I0)))) =
      I0 := by
    calc ((Real.pi / 2 : ℂ) * (-1 : ℂ) ^ n) *
          ((2 * (Real.pi : ℂ))⁻¹ * ((-Complex.I) * (-1 : ℂ) ^ n * (2 * (2 * Complex.I * I0))))
        = ((Real.pi : ℂ) / 2 * (2 * (Real.pi : ℂ))⁻¹ * 4) *
            (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (((-Complex.I) * Complex.I) * I0)) := by ring
      _ = 1 * (1 * (1 * I0)) := by
          rw [hsign, hI2, show (Real.pi : ℂ) / 2 * (2 * (Real.pi : ℂ))⁻¹ * 4 = 1 by
            field_simp [hpi_ne]; ring]
      _ = I0 := by ring
  push_cast; exact hstep.symm

private lemma integral_cos_subst_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (k : ℕ) :
    ∫ τ in Set.Ioo (0 : ℝ) 1,
        (Real.cos ((k : ℕ) * Real.arccos τ) / Real.sqrt (1 - τ ^ 2)) • g τ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos ((k : ℕ) * θ) • g (Real.cos θ) := by
  have himg : Real.cos '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) 1 := by
    ext τ
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩,
        (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, by linarith [Real.pi_pos]⟩
          h0).trans_eq Real.cos_zero⟩
    · rintro ⟨h0, h1⟩
      exact ⟨Real.arccos τ, ⟨Real.arccos_pos.mpr h1, Real.arccos_lt_pi_div_two.mpr h0⟩,
        Real.cos_arccos (by linarith) h1.le⟩
  have hinj : Set.InjOn Real.cos (Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
    (Real.strictAntiOn_cos.mono fun θ (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ↦
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩).injOn
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) hinj
    (fun τ : ℝ ↦ (Real.cos ((k : ℕ) * Real.arccos τ) / Real.sqrt (1 - τ ^ 2)) • g τ)
  rw [himg] at hsub
  rw [hsub, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hθpi : θ < Real.pi := by linarith [hθ.2, Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθpi
  have harccos : Real.arccos (Real.cos θ) = θ := Real.arccos_cos hθ.1.le hθpi.le
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq hsin_pos.le]
  rw [abs_neg, abs_of_pos hsin_pos, harccos, hsqrt, smul_smul, mul_div_cancel₀ _ hsin_pos.ne']

private lemma fourierFueter_chebyshevWeight_eq_intervalIntegral (k : ℕ) (g : ℝ → ℍ) :
    ∫ τ in Set.Ioi (0 : ℝ), chebyshevWeight k τ • g τ =
      ∫ τ in (0 : ℝ)..1,
        (Real.cos ((k : ℕ) * Real.arccos τ) / Real.sqrt (1 - τ ^ 2)) • g τ := by
  have hsupp : Set.EqOn (fun τ ↦ chebyshevWeight k τ • g τ)
      (Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun τ ↦ (Real.cos ((k : ℕ) * Real.arccos τ) / Real.sqrt (1 - τ ^ 2)) • g τ))
      (Set.Ioi (0 : ℝ)) := by
    intro τ hτ
    by_cases h1 : τ < 1
    · have hmem : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ, h1⟩
      simp [Set.indicator_of_mem hmem, chebyshevWeight_def, hτ.le, h1]
    · simp [chebyshevWeight_def, h1]
  rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- Chebyshev-weighted Fourier-Fueter cosine integral representation of $J_{2n}(x)$:
for all $n \in \mathbb{N}$ and $x \in \mathbb{H}$,
$\frac{\pi}{2}(-1)^n J_{2n}(x) = \mathfrak{FF}c\{\tilde{\eta}_{2n}; x\}$. -/
theorem fourierFueterCos_chebyshevWeight_eq_quatBesselJ (n : ℕ) (x : ℍ) :
    ((Real.pi / 2) * (-1 : ℝ) ^ n) • quatBesselJ (2 * n) x =
      fourierFueterCos (chebyshevWeight (2 * n)) x := by
  obtain ⟨I, hI, hx⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed x
  set z : ℂ := ⟨x.re, ‖x.im‖⟩
  rw [fourierFueterCos_def, fourierFueter_chebyshevWeight_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_cos_subst_Ioo]
  have hcomp : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos ((2 * n : ℕ) * θ) • quatCos (Real.cos θ • x) =
      Quaternion.sliceEmbed I
        (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos ((2 * n : ℕ) * θ) : ℂ) * Complex.cos (z * Real.cos θ)) := by
    have hcont : Continuous fun θ : ℝ ↦
        (Real.cos ((2 * n : ℕ) * θ) : ℂ) * Complex.cos (z * Real.cos θ) := by fun_prop
    have hcomm := (Quaternion.sliceEmbedCLM I).intervalIntegral_comp_comm
      (μ := volume) (hcont.intervalIntegrable 0 (Real.pi / 2))
    rw [Quaternion.sliceEmbedCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Quaternion.sliceEmbedCLM_apply, ← hx, ← Quaternion.sliceEmbed_smul,
      quatCos_sliceEmbed hI, ← Quaternion.sliceEmbed_smul]
    congr 1; rw [Complex.real_smul, Complex.real_smul, mul_comm (Real.cos θ : ℂ) z]
  rw [hcomp, complex_cos_besselJ_even n z, ← hx, quatBesselJ_sliceEmbed hI,
    ← Quaternion.sliceEmbed_smul]
  congr 1; rw [Complex.real_smul]; push_cast; rfl

/-- Interval-integral form of the Fourier-Fueter cosine transform of `chebyshevWeight (2 * n)`. -/
theorem fourierFueterCos_chebyshevWeight_eq_intervalIntegral (n : ℕ) (x : ℍ) :
    fourierFueterCos (chebyshevWeight (2 * n)) x =
      ∫ τ in (0 : ℝ)..1,
        (Real.cos ((2 * n : ℕ) * Real.arccos τ) / Real.sqrt (1 - τ ^ 2)) • quatCos (τ • x) :=
  fourierFueter_chebyshevWeight_eq_intervalIntegral (2 * n) (fun τ ↦ quatCos (τ • x))

/-- Chebyshev-weighted Fourier-Fueter sine integral representation of $J_{2n+1}(x)$:
for all $n \in \mathbb{N}$ and $x \in \mathbb{H}$,
$\frac{\pi}{2}(-1)^n J_{2n+1}(x) = \mathfrak{FF}s\{\tilde{\eta}_{2n+1}; x\}$. -/
theorem fourierFueterSin_chebyshevWeight_eq_quatBesselJ (n : ℕ) (x : ℍ) :
    ((Real.pi / 2) * (-1 : ℝ) ^ n) • quatBesselJ (2 * n + 1) x =
      fourierFueterSin (chebyshevWeight (2 * n + 1)) x := by
  obtain ⟨I, hI, hx⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed x
  set z : ℂ := ⟨x.re, ‖x.im‖⟩
  rw [fourierFueterSin_def, fourierFueter_chebyshevWeight_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_cos_subst_Ioo]
  have hcomp : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos ((2 * n + 1 : ℕ) * θ) • quatSin (Real.cos θ • x) =
      Quaternion.sliceEmbed I
        (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) * Complex.sin (z * Real.cos θ)) := by
    have hcont : Continuous fun θ : ℝ ↦
        (Real.cos ((2 * n + 1 : ℕ) * θ) : ℂ) * Complex.sin (z * Real.cos θ) := by fun_prop
    have hcomm := (Quaternion.sliceEmbedCLM I).intervalIntegral_comp_comm
      (μ := volume) (hcont.intervalIntegrable 0 (Real.pi / 2))
    rw [Quaternion.sliceEmbedCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Quaternion.sliceEmbedCLM_apply, ← hx, ← Quaternion.sliceEmbed_smul,
      quatSin_sliceEmbed hI, ← Quaternion.sliceEmbed_smul]
    congr 1; rw [Complex.real_smul, Complex.real_smul, mul_comm (Real.cos θ : ℂ) z]
  rw [hcomp, complex_sin_besselJ_odd n z, ← hx, quatBesselJ_sliceEmbed hI,
    ← Quaternion.sliceEmbed_smul]
  congr 1; rw [Complex.real_smul]; push_cast; rfl

/-- Interval-integral form of the Fourier-Fueter sine transform of `chebyshevWeight (2 * n + 1)`. -/
theorem fourierFueterSin_chebyshevWeight_eq_intervalIntegral (n : ℕ) (x : ℍ) :
    fourierFueterSin (chebyshevWeight (2 * n + 1)) x =
      ∫ τ in (0 : ℝ)..1,
        (Real.cos ((2 * n + 1 : ℕ) * Real.arccos τ) / Real.sqrt (1 - τ ^ 2)) •
          quatSin (τ • x) :=
  fourierFueter_chebyshevWeight_eq_intervalIntegral (2 * n + 1) (fun τ ↦ quatSin (τ • x))

/-- Integral representation of the order-zero quaternionic Bessel function:
$J_0(x) = \frac{2}{\pi} \int_0^1 \frac{1}{\sqrt{1 - \tau^2}} \cos(x\tau) \, d\tau$. -/
theorem quatBesselJ_zero_eq_integral (x : ℍ) :
    quatBesselJ 0 x =
      (2 / Real.pi) • ∫ τ in (0 : ℝ)..1, (1 / Real.sqrt (1 - τ ^ 2)) • quatCos (τ • x) := by
  have h0 := fourierFueterCos_chebyshevWeight_eq_quatBesselJ 0 x
  rw [fourierFueterCos_chebyshevWeight_eq_intervalIntegral 0 x, mul_zero, pow_zero, mul_one] at h0
  calc quatBesselJ 0 x
      = (2 / Real.pi) • ((Real.pi / 2) • quatBesselJ 0 x) := by
        rw [smul_smul, show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero],
          one_smul]
    _ = (2 / Real.pi) • ∫ τ in (0 : ℝ)..1,
          (Real.cos ((0 : ℕ) * Real.arccos τ) / Real.sqrt (1 - τ ^ 2)) • quatCos (τ • x) := by
        rw [h0]
    _ = (2 / Real.pi) • ∫ τ in (0 : ℝ)..1, (1 / Real.sqrt (1 - τ ^ 2)) • quatCos (τ • x) := by
        simp

/-- Integrability of the Chebyshev weight envelope $(1 - \tau^2)^{-1/2}$ on $(0, 1)$. -/
theorem integrableOn_inv_sqrt_one_sub_sq_Ioo :
    IntegrableOn (fun τ : ℝ ↦ 1 / Real.sqrt (1 - τ ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
  have h : IntegrableOn (fun τ : ℝ ↦ (1 - τ ^ 2) ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1 : ℝ) 1) := by
    have h0 := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := (1 / 2 : ℝ)) (by norm_num)
    refine h0.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
  refine (h.mono_set (Set.Ioo_subset_Ioo (by norm_num) le_rfl)).congr_fun ?_ measurableSet_Ioo
  intro τ hτ
  dsimp only
  have hpos : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]

/-- Meridional component decomposition of the order-zero Chebyshev Fourier-Fueter cosine
transform for $\rho(x) > 0$:
$\mathfrak{FF}c\{\tilde{\eta}_0; x\} =
\int_0^1 \frac{\cosh(\rho\tau)}{\sqrt{1 - \tau^2}} \cos(x_0\tau) \, d\tau -
\left(\int_0^1 \frac{\sinh(\rho\tau)}{\sqrt{1 - \tau^2}} \sin(x_0\tau) \, d\tau\right) I(x)$. -/
theorem fourierFueterCos_chebyshevWeight_zero_decomp {x : ℍ} (hx : 0 < quatRho x) :
    fourierFueterCos (chebyshevWeight 0) x =
      (((∫ τ in (0 : ℝ)..1,
          Real.cosh (quatRho x * τ) / Real.sqrt (1 - τ ^ 2) * Real.cos (x.re * τ)) : ℝ) : ℍ) -
        (∫ τ in (0 : ℝ)..1,
          Real.sinh (quatRho x * τ) / Real.sqrt (1 - τ ^ 2) * Real.sin (x.re * τ)) •
          quatUnitIm x := by
  have hI : quatUnitIm x ∈ Quaternion.imaginaryUnitSphere :=
    quatUnitIm_mem_imaginaryUnitSphere hx
  have hcont_cos : ContinuousOn (fun τ : ℝ ↦ quatCos (τ • x)) (Set.Icc (0 : ℝ) 1) := by
    have hfun : (fun τ : ℝ ↦ quatCos (τ • x)) =
        fun τ : ℝ ↦ Quaternion.sliceEmbed (quatUnitIm x)
          (Complex.cos ((τ : ℂ) * ⟨x.re, quatRho x⟩)) := by
      funext τ
      conv_lhs => rw [eq_sliceEmbed_quatUnitIm hx, ← Quaternion.sliceEmbed_smul,
        quatCos_sliceEmbed hI]
      congr 2
    rw [hfun]
    exact ((Quaternion.continuous_sliceEmbed _).comp
      (Complex.continuous_cos.comp
        (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_cos
  have hint_Ioo : IntegrableOn (fun τ : ℝ ↦ chebyshevWeight 0 τ • quatCos (τ • x))
      (Set.Ioo (0 : ℝ) 1) := by
    have hdom := integrableOn_inv_sqrt_one_sub_sq_Ioo.mul_const (max M 0)
    have hcont_w : ContinuousOn (fun τ : ℝ ↦ 1 / Real.sqrt (1 - τ ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_const.div
        ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)
        (fun τ hτ ↦ (Real.sqrt_pos.mpr (by nlinarith [hτ.1, hτ.2])).ne')
    refine hdom.mono' ?_ ?_
    · refine ((hcont_w.aestronglyMeasurable measurableSet_Ioo).smul
          ((hcont_cos.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      simp [chebyshevWeight_def, hτ.1.le, hτ.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hsq : 0 ≤ 1 / Real.sqrt (1 - τ ^ 2) := by positivity
      simp only [chebyshevWeight_def, hτ.1.le, hτ.2, and_self, ↓reduceIte, Nat.cast_zero,
        zero_mul, Real.cos_zero, norm_smul, Real.norm_of_nonneg hsq]
      exact mul_le_mul_of_nonneg_left ((hM τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left M 0)) hsq
  have hint_Ioi : IntegrableOn (fun τ : ℝ ↦ chebyshevWeight 0 τ • quatCos (τ • x))
      (Set.Ioi (0 : ℝ)) := by
    have hzero : IntegrableOn (fun τ : ℝ ↦ chebyshevWeight 0 τ • quatCos (τ • x))
        (Set.Ici (1 : ℝ)) := by
      refine (integrableOn_zero (s := Set.Ici (1 : ℝ))).congr_fun (fun τ hτ ↦ ?_)
        measurableSet_Ici
      have hnot : ¬ (0 ≤ τ ∧ τ < 1) := fun h ↦ not_lt_of_ge hτ h.2
      simp [chebyshevWeight_def, hnot]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
      ext τ
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h
        by_cases h1 : τ < 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr (not_lt.mp h1)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    rw [hunion]; exact hint_Ioo.union hzero
  rw [fourierFueterCos_decomp hx hint_Ioi]
  have hconv (f : ℝ → ℝ) :
      ∫ τ in Set.Ioi (0 : ℝ), chebyshevWeight 0 τ * f τ =
        ∫ τ in (0 : ℝ)..1, (1 / Real.sqrt (1 - τ ^ 2)) * f τ := by
    have hsupp : Set.EqOn (fun τ ↦ chebyshevWeight 0 τ * f τ)
        (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun τ ↦ (1 / Real.sqrt (1 - τ ^ 2)) * f τ))
        (Set.Ioi (0 : ℝ)) := by
      intro τ hτ
      by_cases h1 : τ < 1
      · have hmem : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ, h1⟩
        simp [Set.indicator_of_mem hmem, chebyshevWeight_def, hτ.le, h1]
      · simp [chebyshevWeight_def, h1]
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have h1 : ∫ τ in Set.Ioi (0 : ℝ),
        chebyshevWeight 0 τ * Real.cosh (quatRho x * τ) * Real.cos (x.re * τ) =
      ∫ τ in (0 : ℝ)..1,
        Real.cosh (quatRho x * τ) / Real.sqrt (1 - τ ^ 2) * Real.cos (x.re * τ) := by
    simpa [mul_assoc, one_div, div_eq_mul_inv, mul_left_comm, mul_comm] using
      hconv (fun τ ↦ Real.cosh (quatRho x * τ) * Real.cos (x.re * τ))
  have h2 : ∫ τ in Set.Ioi (0 : ℝ),
        chebyshevWeight 0 τ * Real.sinh (quatRho x * τ) * Real.sin (x.re * τ) =
      ∫ τ in (0 : ℝ)..1,
        Real.sinh (quatRho x * τ) / Real.sqrt (1 - τ ^ 2) * Real.sin (x.re * τ) := by
    simpa [mul_assoc, one_div, div_eq_mul_inv, mul_left_comm, mul_comm] using
      hconv (fun τ ↦ Real.sinh (quatRho x * τ) * Real.sin (x.re * τ))
  rw [h1, h2]

end QuaternionicBessel

end Papers.arxiv_2111_01580
