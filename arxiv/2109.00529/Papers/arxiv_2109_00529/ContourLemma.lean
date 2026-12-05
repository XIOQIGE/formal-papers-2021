module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of the
   Bateman and Havelock functions of large order and argument", arXiv:2109.00529,
   https://arxiv.org/abs/2109.00529. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HolomorphicProjection
public import Papers.arxiv_2109_00529.Coefficients

/-!
# Complex Strip Contour Calculus and Right-Endpoint Valley Bounds

This module provides the complex-analytic contour infrastructure on the vertical strip
$S = \{u \in \mathbb{C} : -\pi/2 < \Re(u) < \pi/2\}$ used across Sections 2, 3, and 4 of
R. B. Paris, *The asymptotic expansion of the Bateman and Havelock functions of large order and
argument* (`arXiv:2109.00529v1`):

1. **Holomorphic Strip Geometry (`stripS`)**:
   - The vertical open convex strip $S = \{u \in \mathbb{C} : -\pi/2 < \Re(u) < \pi/2\}$ on which
     $\cos u$ is zero-free ($\Re(\cos u) = \cos\xi \cosh\eta > 0$) and $\tan u$, $\psi(a, u)$, and
     $\psi_-(a, u)$ are holomorphic.
   - Exact real and imaginary part decompositions of $\tan(\xi + i\eta)$, $\psi(a, \xi + i\eta)$,
     and $\psi_-(a, \xi + i\eta)$ in terms of $\cos^2\xi + \sinh^2\eta$.
2. **Radial-Primitive Contour Calculus**:
   - Complex exponential representations of $k_\nu(\pm x)$ and $h_\nu(\pm x)$ on $[0, \pi/2]$.
   - Path-integral telescoping via `Complex.radialPrimitive` on `stripS` and segment norm bounds.
   - Universal right-endpoint valley bound (`norm_integral_Icc_sub_radialPrimitive_isBigO`)
     connecting $\int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u$ to the radial primitive at
     any valley point $z_1 = \xi_0 + i y_1 \in S$ with exponential remainder $O(\mathrm{e}^{-B x})$.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set
open scoped Topology Real BigOperators Interval

namespace Papers.arxiv_2109_00529

/-! ### 1. Complex Strip `stripS` and Phase Decompositions -/

/-- The open vertical strip $S = \{u \in \mathbb{C} : -\pi/2 < \Re(u) < \pi/2\}$ on which
$\cos u \ne 0$ and $\tan u$ is holomorphic. -/
def stripS : Set ℂ :=
  {u : ℂ | u.re ∈ Ioo (-Real.pi / 2) (Real.pi / 2)}

theorem mem_stripS_iff {u : ℂ} :
    u ∈ stripS ↔ -Real.pi / 2 < u.re ∧ u.re < Real.pi / 2 := Iff.rfl

theorem isOpen_stripS : IsOpen stripS :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem convex_stripS : Convex ℝ stripS :=
  (convex_Ioo (-Real.pi / 2) (Real.pi / 2)).linear_preimage Complex.reLm

theorem zero_mem_stripS : (0 : ℂ) ∈ stripS := by
  rw [mem_stripS_iff, Complex.zero_re]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem ofReal_mem_stripS {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (ξ : ℂ) ∈ stripS := by
  simpa [mem_stripS_iff] using hξ

theorem mul_I_mem_stripS (η : ℝ) : (η : ℂ) * Complex.I ∈ stripS := by
  simpa [mem_stripS_iff] using zero_mem_stripS

theorem add_mul_I_mem_stripS {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (η : ℝ) :
    (ξ : ℂ) + (η : ℂ) * Complex.I ∈ stripS := by
  simpa [mem_stripS_iff] using hξ

/-- Expansion of $\cos(\xi + i\eta) = \cos\xi\cosh\eta - i\sin\xi\sinh\eta$
for $\xi, \eta \in \mathbb{R}$. -/
theorem cos_add_mul_I (ξ η : ℝ) :
    Complex.cos ((ξ : ℂ) + (η : ℂ) * Complex.I) =
      ((Real.cos ξ * Real.cosh η : ℝ) : ℂ) -
        ((Real.sin ξ * Real.sinh η : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.ofReal_mul]
  ring

/-- Expansion of $\sin(\xi + i\eta) = \sin\xi\cosh\eta + i\cos\xi\sinh\eta$
for $\xi, \eta \in \mathbb{R}$. -/
theorem sin_add_mul_I (ξ η : ℝ) :
    Complex.sin ((ξ : ℂ) + (η : ℂ) * Complex.I) =
      ((Real.sin ξ * Real.cosh η : ℝ) : ℂ) +
        ((Real.cos ξ * Real.sinh η : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.ofReal_mul]
  ring

/-- Exact modulus-squared identity
$\cos(\xi + i\eta)\cos(\xi - i\eta) = \cos^2\xi + \sinh^2\eta$. -/
theorem cos_add_mul_I_mul_conj (ξ η : ℝ) :
    ((Real.cos ξ * Real.cosh η : ℝ) ^ 2 + (Real.sin ξ * Real.sinh η : ℝ) ^ 2) =
      Real.cos ξ ^ 2 + Real.sinh η ^ 2 := by
  have h1 : Real.cosh η ^ 2 = 1 + Real.sinh η ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq η]
  have h2 : Real.sin ξ ^ 2 = 1 - Real.cos ξ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ξ]
  calc (Real.cos ξ * Real.cosh η) ^ 2 + (Real.sin ξ * Real.sinh η) ^ 2
      = Real.cos ξ ^ 2 * Real.cosh η ^ 2 + Real.sin ξ ^ 2 * Real.sinh η ^ 2 := by ring
    _ = Real.cos ξ ^ 2 + Real.sinh η ^ 2 := by rw [h1, h2]; ring

/-- On the open strip `stripS`, $\Re(\cos u) > 0$. -/
theorem cos_re_pos_of_mem_stripS {u : ℂ} (hu : u ∈ stripS) : 0 < (Complex.cos u).re := by
  have hdecomp : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := (Complex.re_add_im u).symm
  rw [hdecomp, cos_add_mul_I]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, sub_zero]
  have hu' : u.re ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hu.1], hu.2⟩
  exact mul_pos (Real.cos_pos_of_mem_Ioo hu') (Real.cosh_pos u.im)

/-- On the open strip `stripS`, $\cos u \ne 0$. -/
theorem cos_ne_zero_of_mem_stripS {u : ℂ} (hu : u ∈ stripS) : Complex.cos u ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.zero_re] at hre
  linarith [cos_re_pos_of_mem_stripS hu, hre]

/-- For $\xi \in (-\pi/2, \pi/2)$ and $\eta \in \mathbb{R}$, $\cos^2\xi + \sinh^2\eta > 0$. -/
theorem cos_sq_add_sinh_sq_pos {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (η : ℝ) :
    0 < Real.cos ξ ^ 2 + Real.sinh η ^ 2 := by
  have hξ' : ξ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hξ.1], hξ.2⟩
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hξ')) (sq_nonneg _)

/-- Explicit real and imaginary part decomposition of $\tan(\xi + i\eta)$ whenever
$\cos^2\xi + \sinh^2\eta \ne 0$:
$\tan(\xi + i\eta) = \frac{\sin\xi\cos\xi + i\sinh\eta\cosh\eta}{\cos^2\xi + \sinh^2\eta}$. -/
theorem tan_add_mul_I {ξ η : ℝ} (h : Real.cos ξ ^ 2 + Real.sinh η ^ 2 ≠ 0) :
    Complex.tan ((ξ : ℂ) + (η : ℂ) * Complex.I) =
      ((Real.sin ξ * Real.cos ξ / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) : ℝ) : ℂ) +
        ((Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) : ℝ) : ℂ) *
          Complex.I := by
  rw [Complex.tan_eq_sin_div_cos, sin_add_mul_I, cos_add_mul_I]
  have hden_c : (((Real.cos ξ ^ 2 + Real.sinh η ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast h
  have hmul :
      (((Real.cos ξ * Real.cosh η : ℝ) : ℂ) -
          ((Real.sin ξ * Real.sinh η : ℝ) : ℂ) * Complex.I) *
        (((Real.cos ξ * Real.cosh η : ℝ) : ℂ) +
          ((Real.sin ξ * Real.sinh η : ℝ) : ℂ) * Complex.I) =
        ((Real.cos ξ ^ 2 + Real.sinh η ^ 2 : ℝ) : ℂ) := by
    rw [← cos_add_mul_I_mul_conj ξ η]
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul]
    calc ((Real.cos ξ : ℂ) * (Real.cosh η : ℂ) -
            (Real.sin ξ : ℂ) * (Real.sinh η : ℂ) * Complex.I) *
          ((Real.cos ξ : ℂ) * (Real.cosh η : ℂ) +
            (Real.sin ξ : ℂ) * (Real.sinh η : ℂ) * Complex.I)
        = ((Real.cos ξ : ℂ) * (Real.cosh η : ℂ)) ^ 2 -
            ((Real.sin ξ : ℂ) * (Real.sinh η : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((Real.cos ξ : ℂ) * (Real.cosh η : ℂ)) ^ 2 +
            ((Real.sin ξ : ℂ) * (Real.sinh η : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
  have hcos_ne :
      (((Real.cos ξ * Real.cosh η : ℝ) : ℂ) -
        ((Real.sin ξ * Real.sinh η : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    left_ne_zero_of_mul (hmul.symm ▸ hden_c)
  rw [div_eq_iff hcos_ne]
  have hnum :
      (((Real.sin ξ * Real.cosh η : ℝ) : ℂ) +
          ((Real.cos ξ * Real.sinh η : ℝ) : ℂ) * Complex.I) *
        (((Real.cos ξ * Real.cosh η : ℝ) : ℂ) +
          ((Real.sin ξ * Real.sinh η : ℝ) : ℂ) * Complex.I) =
        ((Real.sin ξ * Real.cos ξ : ℝ) : ℂ) +
          ((Real.sinh η * Real.cosh η : ℝ) : ℂ) * Complex.I := by
    have h1 : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
    have h2 : Real.cos ξ ^ 2 + Real.sin ξ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ξ]
    simp only [Complex.ofReal_mul]
    calc ((Real.sin ξ : ℂ) * (Real.cosh η : ℂ) +
            (Real.cos ξ : ℂ) * (Real.sinh η : ℂ) * Complex.I) *
          ((Real.cos ξ : ℂ) * (Real.cosh η : ℂ) +
            (Real.sin ξ : ℂ) * (Real.sinh η : ℂ) * Complex.I)
        = (Real.sin ξ : ℂ) * (Real.cos ξ : ℂ) *
            ((Real.cosh η : ℂ) ^ 2 + (Real.sinh η : ℂ) ^ 2 * Complex.I ^ 2) +
          (Real.sinh η : ℂ) * (Real.cosh η : ℂ) *
            ((Real.cos ξ : ℂ) ^ 2 + (Real.sin ξ : ℂ) ^ 2) * Complex.I := by ring
      _ = (Real.sin ξ : ℂ) * (Real.cos ξ : ℂ) +
            (Real.sinh η : ℂ) * (Real.cosh η : ℂ) * Complex.I := by
          rw [Complex.I_sq]
          have hc1 : (Real.cosh η : ℂ) ^ 2 - (Real.sinh η : ℂ) ^ 2 = 1 := by exact_mod_cast h1
          have hc2 : (Real.cos ξ : ℂ) ^ 2 + (Real.sin ξ : ℂ) ^ 2 = 1 := by exact_mod_cast h2
          linear_combination (Real.sin ξ : ℂ) * (Real.cos ξ : ℂ) * hc1 +
            (Real.sinh η : ℂ) * (Real.cosh η : ℂ) * Complex.I * hc2
  apply mul_right_cancel₀ (right_ne_zero_of_mul (hmul.symm ▸ hden_c))
  rw [hnum, mul_assoc, hmul]
  simp only [Complex.ofReal_div]
  field_simp [hden_c]

/-- Real part of $\psi(a, \xi + i\eta) = i(\tan(\xi + i\eta) - a(\xi + i\eta))$:
$\Re\psi(a, \xi + i\eta) = a\eta - \frac{\sinh\eta\cosh\eta}{\cos^2\xi + \sinh^2\eta}$. -/
theorem batemanPsi_re {a ξ η : ℝ} (h : Real.cos ξ ^ 2 + Real.sinh η ^ 2 ≠ 0) :
    (batemanPsi a ((ξ : ℂ) + (η : ℂ) * Complex.I)).re =
      a * η - Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) := by
  rw [batemanPsi_def, tan_add_mul_I h]
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    add_zero, zero_add]
  ring

/-- Imaginary part of $\psi(a, \xi + i\eta) = i(\tan(\xi + i\eta) - a(\xi + i\eta))$:
$\Im\psi(a, \xi + i\eta) = \frac{\sin\xi\cos\xi}{\cos^2\xi + \sinh^2\eta} - a\xi$. -/
theorem batemanPsi_im {a ξ η : ℝ} (h : Real.cos ξ ^ 2 + Real.sinh η ^ 2 ≠ 0) :
    (batemanPsi a ((ξ : ℂ) + (η : ℂ) * Complex.I)).im =
      Real.sin ξ * Real.cos ξ / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) - a * ξ := by
  rw [batemanPsi_def, tan_add_mul_I h]
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
    Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
  ring

/-- Relation $\psi_-(a, u) = \psi(-a, u)$ between the negative-argument and positive-argument
complex phases. -/
theorem batemanPsiNeg_eq_batemanPsi_neg (a : ℝ) (u : ℂ) :
    batemanPsiNeg a u = batemanPsi (-a) u := by
  rw [batemanPsiNeg_def, batemanPsi_def, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]

/-- Real part of $\psi_-(a, \xi + i\eta) = i(\tan(\xi + i\eta) + a(\xi + i\eta))$:
$\Re\psi_-(a, \xi + i\eta) = -a\eta - \frac{\sinh\eta\cosh\eta}{\cos^2\xi + \sinh^2\eta}$. -/
theorem batemanPsiNeg_re {a ξ η : ℝ} (h : Real.cos ξ ^ 2 + Real.sinh η ^ 2 ≠ 0) :
    (batemanPsiNeg a ((ξ : ℂ) + (η : ℂ) * Complex.I)).re =
      -a * η - Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) := by
  rw [batemanPsiNeg_eq_batemanPsi_neg, batemanPsi_re h]

/-- Imaginary part of $\psi_-(a, \xi + i\eta) = i(\tan(\xi + i\eta) + a(\xi + i\eta))$:
$\Im\psi_-(a, \xi + i\eta) = \frac{\sin\xi\cos\xi}{\cos^2\xi + \sinh^2\eta} + a\xi$. -/
theorem batemanPsiNeg_im {a ξ η : ℝ} (h : Real.cos ξ ^ 2 + Real.sinh η ^ 2 ≠ 0) :
    (batemanPsiNeg a ((ξ : ℂ) + (η : ℂ) * Complex.I)).im =
      Real.sin ξ * Real.cos ξ / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) + a * ξ := by
  rw [batemanPsiNeg_eq_batemanPsi_neg, batemanPsi_im h, neg_mul, sub_neg_eq_add]

/-- On the vertical line $u = \pi/2 + i y$ ($y \ne 0$),
$\tan(\pi/2 + i y) = i \coth y = i (\tanh y)^{-1}$. -/
theorem tan_pi_div_two_add_mul_I {y : ℝ} (hy : y ≠ 0) :
    Complex.tan (((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      (((Real.tanh y)⁻¹ : ℝ) : ℂ) * Complex.I := by
  have hsinh : Real.sinh y ≠ 0 := Real.sinh_ne_zero.mpr hy
  have hden : Real.cos (Real.pi / 2) ^ 2 + Real.sinh y ^ 2 ≠ 0 := by
    rw [Real.cos_pi_div_two, zero_pow two_ne_zero, zero_add]
    exact pow_ne_zero 2 hsinh
  rw [tan_add_mul_I hden, Real.cos_pi_div_two, mul_zero, zero_div, Complex.ofReal_zero,
    zero_add, zero_pow two_ne_zero, zero_add, Real.tanh_eq_sinh_div_cosh, inv_div]
  congr 2
  field_simp [hsinh]

/-- On the vertical line $u = \pi/2 + i y$ ($y \ne 0$),
$\psi_-(a, \pi/2 + i y) = i \frac{\pi a}{2} - (a y + \coth y)$ (Section 4, line 432). -/
theorem batemanPsiNeg_pi_div_two_add_mul_I (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    batemanPsiNeg a (((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      ((-(a * y + (Real.tanh y)⁻¹) : ℝ) : ℂ) +
        ((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I := by
  rw [batemanPsiNeg_def, tan_pi_div_two_add_mul_I hy]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  linear_combination ((Real.tanh y : ℂ)⁻¹ + (a : ℂ) * (y : ℂ)) * Complex.I_sq

/-- At the upper negative-argument saddle $u_0^+ = \pi/2 + i\beta(a)$ ($a > 0$),
$\psi_-(a, u_0^+) = i \frac{\pi a}{2} - \Omega(a)$ (Eq. 4.2, ``). -/
theorem batemanPsiNeg_saddleBeta {a : ℝ} (ha : 0 < a) :
    batemanPsiNeg a (((Real.pi / 2 : ℝ) : ℂ) + (saddleBeta a : ℂ) * Complex.I) =
      ((-saddleOmega a : ℝ) : ℂ) + ((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I := by
  rw [batemanPsiNeg_pi_div_two_add_mul_I a (saddleBeta_pos ha).ne',
    tanh_saddleBeta ha, inv_inv, saddleOmega_def, saddleBeta_def]
  congr 2
  ring

/-- `Complex.tan` is holomorphic on `stripS` with derivative $(\cos u)^{-2}$. -/
theorem hasDerivAt_tan_of_mem_stripS {u : ℂ} (hu : u ∈ stripS) :
    HasDerivAt Complex.tan ((Complex.cos u ^ 2)⁻¹) u := by
  simpa only [one_div] using Complex.hasDerivAt_tan (cos_ne_zero_of_mem_stripS hu)

theorem differentiableOn_tan_stripS : DifferentiableOn ℂ Complex.tan stripS :=
  fun _ hu ↦ (hasDerivAt_tan_of_mem_stripS hu).differentiableAt.differentiableWithinAt

theorem hasDerivAt_batemanPsi_of_mem_stripS (a : ℝ) {u : ℂ} (hu : u ∈ stripS) :
    HasDerivAt (batemanPsi a) (Complex.I * ((Complex.cos u ^ 2)⁻¹ - (a : ℂ))) u := by
  change HasDerivAt (fun y ↦ batemanPsi a y) _ u
  simp_rw [batemanPsi_def]
  have h1 := ((hasDerivAt_tan_of_mem_stripS hu).sub
    ((hasDerivAt_id u).const_mul (a : ℂ))).const_mul Complex.I
  simpa only [Pi.sub_apply, id_eq, mul_one] using h1

theorem differentiableOn_batemanPsi_stripS (a : ℝ) :
    DifferentiableOn ℂ (batemanPsi a) stripS :=
  fun _ hu ↦ (hasDerivAt_batemanPsi_of_mem_stripS a hu).differentiableAt.differentiableWithinAt

theorem hasDerivAt_batemanPsiNeg_of_mem_stripS (a : ℝ) {u : ℂ} (hu : u ∈ stripS) :
    HasDerivAt (batemanPsiNeg a) (Complex.I * ((Complex.cos u ^ 2)⁻¹ + (a : ℂ))) u := by
  change HasDerivAt (fun y ↦ batemanPsiNeg a y) _ u
  simp_rw [batemanPsiNeg_def]
  have h1 := ((hasDerivAt_tan_of_mem_stripS hu).add
    ((hasDerivAt_id u).const_mul (a : ℂ))).const_mul Complex.I
  simpa only [Pi.add_apply, id_eq, mul_one] using h1

theorem differentiableOn_batemanPsiNeg_stripS (a : ℝ) :
    DifferentiableOn ℂ (batemanPsiNeg a) stripS :=
  fun _ hu ↦ (hasDerivAt_batemanPsiNeg_of_mem_stripS a hu).differentiableAt.differentiableWithinAt

theorem differentiableOn_exp_mul_batemanPsi (a x : ℝ) :
    DifferentiableOn ℂ (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) stripS :=
  ((differentiableOn_batemanPsi_stripS a).const_mul (x : ℂ)).cexp

theorem differentiableOn_exp_mul_batemanPsiNeg (a x : ℝ) :
    DifferentiableOn ℂ (fun u ↦ Complex.exp ((x : ℂ) * batemanPsiNeg a u)) stripS :=
  ((differentiableOn_batemanPsiNeg_stripS a).const_mul (x : ℂ)).cexp

/-! ### 2. Radial-Primitive Path Integrals and Segment Bounds on `stripS` -/

/-- Along any $C^1$ curve $\gamma : [\alpha, \beta] \to \text{stripS}$, the contour integral of a
holomorphic function $F$ on `stripS` equals the difference of `Complex.radialPrimitive F 0` at the
endpoints. -/
theorem integral_curve_eq_radialPrimitive_sub {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F stripS)
    {γ γ' : ℝ → ℂ} {α β : ℝ} (hγ_mem : ∀ t ∈ Set.uIcc α β, γ t ∈ stripS)
    (hγ_deriv : ∀ t ∈ Set.uIcc α β, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Set.uIcc α β)) :
    (∫ t in α..β, γ' t * F (γ t)) =
      Complex.radialPrimitive F 0 (γ β) - Complex.radialPrimitive F 0 (γ α) := by
  let G : ℂ → ℂ := Complex.radialPrimitive F 0
  have hG_deriv : ∀ t ∈ Set.uIcc α β, HasDerivAt (fun s : ℝ ↦ G (γ s)) (γ' t * F (γ t)) t := by
    intro t ht
    have hGt : HasDerivAt G (F (γ t)) (γ t) :=
      Complex.hasDerivAt_radialPrimitive isOpen_stripS convex_stripS zero_mem_stripS hF
        (hγ_mem t ht)
    simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul] using
      (hGt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t ht)
  have hγ_cont : ContinuousOn γ (Set.uIcc α β) :=
    fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t ↦ γ' t * F (γ t)) volume α β :=
    (hγ'_cont.mul (hF.continuousOn.comp hγ_cont hγ_mem)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint

/-- Real-axis specialization of `integral_curve_eq_radialPrimitive_sub` on
$[\alpha, \beta] \subset (-\pi/2, \pi/2)$. -/
theorem integral_ofReal_eq_radialPrimitive_sub {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F stripS)
    {α β : ℝ} (hα : α ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hβ : β ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (∫ t in α..β, F (t : ℂ)) =
      Complex.radialPrimitive F 0 (β : ℂ) - Complex.radialPrimitive F 0 (α : ℂ) := by
  have hmem : ∀ t ∈ Set.uIcc α β, (t : ℂ) ∈ stripS := fun t ht ↦
    ofReal_mem_stripS ((convex_Ioo (-Real.pi / 2) (Real.pi / 2)).ordConnected.uIcc_subset hα hβ ht)
  have h := integral_curve_eq_radialPrimitive_sub hF hmem
    (fun t _ ↦ Complex.ofRealCLM.hasDerivAt) continuousOn_const
  simpa using h

/-- Imaginary-axis specialization of `integral_curve_eq_radialPrimitive_sub`. -/
theorem integral_mul_I_eq_radialPrimitive_sub {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F stripS)
    (α β : ℝ) :
    Complex.I * (∫ y in α..β, F ((y : ℂ) * Complex.I)) =
      Complex.radialPrimitive F 0 ((β : ℂ) * Complex.I) -
        Complex.radialPrimitive F 0 ((α : ℂ) * Complex.I) := by
  have h := integral_curve_eq_radialPrimitive_sub (α := α) (β := β) hF
    (fun y _ ↦ mul_I_mem_stripS y)
    (fun y _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
    continuousOn_const
  rwa [intervalIntegral.integral_const_mul] at h

/-- Straight-segment bound on `Complex.radialPrimitive F 0 z₂ - Complex.radialPrimitive F 0 z₁`
for any $z_1, z_2 \in \text{stripS}$. -/
theorem norm_radialPrimitive_sub_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F stripS)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ stripS) (hz₂ : z₂ ∈ stripS) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (z₁ + (t : ℂ) * (z₂ - z₁))‖ ≤ M) :
    ‖Complex.radialPrimitive F 0 z₂ - Complex.radialPrimitive F 0 z₁‖ ≤ M * ‖z₂ - z₁‖ := by
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * (z₂ - z₁)
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ stripS := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have heq : z₁ + (t : ℂ) * (z₂ - z₁) = (1 - t) • z₁ + t • z₂ := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    dsimp only [γ]
    rw [heq]
    exact convex_stripS hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (z₂ - z₁) t := fun t _ ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₂ - z₁)).const_add z₁
  have hEq := (integral_curve_eq_radialPrimitive_sub hF hγ_mem hγ_deriv continuousOn_const).symm
  have hγ0 : γ 0 = z₁ := by simp [γ]
  have hγ1 : γ 1 = z₂ := by simp [γ]
  rw [hγ0, hγ1] at hEq
  rw [hEq]
  have hbnd : ‖∫ t in (0 : ℝ)..1, (z₂ - z₁) * F (γ t)‖ ≤ (‖z₂ - z₁‖ * M) * |1 - (0 : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  simpa [mul_comm] using hbnd

/-- Interval integrability of $u \mapsto \mathrm{e}^{x\psi(a, u)}$ on $[0, \pi/2]$ for all
$a, x \in \mathbb{R}$. -/
theorem intervalIntegrable_exp_mul_batemanPsi (a x : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ)))
      volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos Real.pi_pos).le]
  have hcont : ContinuousOn (fun u : ℝ ↦ Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ)))
      (Ioo 0 (Real.pi / 2)) := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ)) u := Complex.continuous_ofReal.continuousAt
    have h2 : ContinuousAt (fun z : ℂ ↦ Complex.exp ((x : ℂ) * batemanPsi a z)) (u : ℂ) :=
      ((differentiableOn_exp_mul_batemanPsi a x).differentiableAt
        (isOpen_stripS.mem_nhds
          (ofReal_mem_stripS ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩))).continuousAt
    exact h2.comp h1
  have hae : AEStronglyMeasurable (fun u : ℝ ↦ Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ)))
      (volume.restrict (Ioc 0 (Real.pi / 2))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
  have hexp : (x : ℂ) * batemanPsi a (u : ℂ) =
      ((x * Real.tan u - a * x * u : ℝ) : ℂ) * Complex.I := by
    rw [batemanPsi_def, ← Complex.ofReal_tan]; push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Complex exponential representation of $k_{ax}(x)$ on $[0, \pi/2]$:
$k_{ax}(x) = \frac{2}{\pi} \Re \int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u$. -/
theorem batemanK_mul_eq_re_integral_exp_batemanPsi (a x : ℝ) :
    batemanK (a * x) x =
      (2 / Real.pi) *
        (∫ u in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))).re := by
  rw [batemanK_def]
  congr 1
  have hre : (∫ u in (0 : ℝ)..(Real.pi / 2),
        Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))).re =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))).re :=
    (ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
      (intervalIntegrable_exp_mul_batemanPsi a x)).symm
  rw [hre]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hexp : (x : ℂ) * batemanPsi a (u : ℂ) =
      ((x * Real.tan u - a * x * u : ℝ) : ℂ) * Complex.I := by
    rw [batemanPsi_def, ← Complex.ofReal_tan]
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

/-- Complex exponential representation of $h_{ax}(x)$ on $[0, \pi/2]$:
$h_{ax}(x) = \frac{2}{\pi} \Im \int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u$. -/
theorem havelockH_mul_eq_im_integral_exp_batemanPsi (a x : ℝ) :
    havelockH (a * x) x =
      (2 / Real.pi) *
        (∫ u in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))).im := by
  rw [havelockH_def]
  congr 1
  have him : (∫ u in (0 : ℝ)..(Real.pi / 2),
        Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))).im =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))).im :=
    (ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
      (intervalIntegrable_exp_mul_batemanPsi a x)).symm
  rw [him]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hexp : (x : ℂ) * batemanPsi a (u : ℂ) =
      ((x * Real.tan u - a * x * u : ℝ) : ℂ) * Complex.I := by
    rw [batemanPsi_def, ← Complex.ofReal_tan]; push_cast; ring
  rw [hexp, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
    Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]

/-- Monotonicity of $\Re\psi(a, \xi + i\eta)$ along horizontal segments in the first quadrant
$\xi \in [0, \pi/2]$: for $a \in \mathbb{R}$, $0 \le \xi_0 \le \xi \le \pi/2$, and $\eta > 0$,
$\Re\psi(a, \xi + i\eta) \le \Re\psi(a, \xi_0 + i\eta)$. -/
theorem batemanPsi_re_le_of_le_of_pos (a : ℝ) {ξ₀ ξ η : ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) (hξ_top : ξ ≤ Real.pi / 2) (hη : 0 < η) :
    (batemanPsi a ((ξ : ℂ) + (η : ℂ) * Complex.I)).re ≤
      (batemanPsi a ((ξ₀ : ℂ) + (η : ℂ) * Complex.I)).re := by
  have hsinh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hcosh : 0 < Real.cosh η := Real.cosh_pos η
  have hden1 : 0 < Real.cos ξ ^ 2 + Real.sinh η ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinh)
  have hden0 : 0 < Real.cos ξ₀ ^ 2 + Real.sinh η ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinh)
  rw [batemanPsi_re hden1.ne', batemanPsi_re hden0.ne']
  have hcos_le : Real.cos ξ ≤ Real.cos ξ₀ :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hξ₀, by linarith [hξ, hξ_top, Real.pi_pos]⟩
      ⟨by linarith [hξ₀, hξ], by linarith [hξ_top, Real.pi_pos]⟩ hξ
  have hcos_nn : 0 ≤ Real.cos ξ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hξ_top⟩
  have hsq_le : Real.cos ξ ^ 2 ≤ Real.cos ξ₀ ^ 2 :=
    pow_le_pow_left₀ hcos_nn hcos_le 2
  have hdiv_le :
      Real.sinh η * Real.cosh η / (Real.cos ξ₀ ^ 2 + Real.sinh η ^ 2) ≤
        Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) :=
    div_le_div_of_nonneg_left (mul_pos hsinh hcosh).le hden1 (by linarith only [hsq_le])
  linarith only [hdiv_le]

/-- Universal right-endpoint valley bound on $[0, \pi/2]$: for any $a \in \mathbb{R}$, any point
$z_1 = \xi_0 + i y_1 \in \text{stripS}$ with $\xi_0 \in [0, \pi/2)$ and $y_1 > 0$, any
$\theta \in (0, 1)$, and any decay rate $B \in \mathbb{R}$ such that
$\Re\psi(a, z_1) \le -B$ and $\max(a, 0) y_1 - \theta\coth y_1 \le -B$, the difference between
the real integral $\int_0^{\pi/2} \mathrm{e}^{x\psi(a, u)}\,\mathrm{d}u$ and
`Complex.radialPrimitive (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0 z₁` is
$O(\mathrm{e}^{-B x})$ as $x \to +\infty$. -/
theorem norm_integral_Icc_sub_radialPrimitive_isBigO {a ξ₀ y₁ θ B : ℝ}
    (hξ₀_nn : 0 ≤ ξ₀) (hξ₀_lt : ξ₀ < Real.pi / 2) (hy₁ : 0 < y₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hz₁_re : (batemanPsi a ((ξ₀ : ℂ) + (y₁ : ℂ) * Complex.I)).re ≤ -B)
    (hy₁_coth : max a 0 * y₁ - θ * (Real.tanh y₁)⁻¹ ≤ -B) :
    (fun x : ℝ ↦
      (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
        Complex.radialPrimitive
          (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
          ((ξ₀ : ℂ) + (y₁ : ℂ) * Complex.I)) =O[atTop]
      (fun x : ℝ ↦ Real.exp (-B * x)) := by
  rw [Asymptotics.isBigO_iff]
  let ε₀ : ℝ := min (min ((Real.pi / 2 - ξ₀) / 2) (y₁ ^ 3 / 2)) ((1 - θ) / (4 * θ))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (half_pos (sub_pos.mpr hξ₀_lt)) (half_pos (pow_pos hy₁ 3)))
      (div_pos (sub_pos.mpr hθ1) (by positivity))
  let K : ℝ := 3 * (|B| + max a 0 * y₁ + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.pi / 2 + y₁ + 2, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  let ε : ℝ := min ε₀ (Real.exp (-K * x))
  have hε_pos : 0 < ε := lt_min hε₀_pos (Real.exp_pos _)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_exp : ε ≤ Real.exp (-K * x) := min_le_right _ _
  have hε_lt_gap : ε < Real.pi / 2 - ξ₀ :=
    hε_le_ε₀.trans_lt (((min_le_left _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self (sub_pos.mpr hξ₀_lt)))
  let b : ℝ := Real.pi / 2 - ε
  have hb_gt_ξ₀ : ξ₀ < b := by dsimp [b]; linarith only [hε_lt_gap]
  have hb_lt_pi : b < Real.pi / 2 := by dsimp [b]; linarith only [hε_pos]
  have hb_mem : b ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith only [Real.pi_pos, hξ₀_nn, hb_gt_ξ₀], hb_lt_pi⟩
  let η₁ : ℝ := ε ^ (1 / 3 : ℝ)
  have hη₁_pos : 0 < η₁ := Real.rpow_pos_of_pos hε_pos _
  have hη₁_cubed : η₁ ^ 3 = ε := by
    dsimp [η₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hη₁_le_y₁ : η₁ ≤ y₁ := by
    have h1 : η₁ ^ 3 ≤ y₁ ^ 3 := by
      rw [hη₁_cubed]
      have h2 : ε₀ ≤ y₁ ^ 3 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith only [hε_le_ε₀, h2, pow_pos hy₁ 3]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hy₁.le h1
  have hKx_neg : -K * x ≤ 0 := by
    have : 0 ≤ K * x := mul_nonneg hK_pos.le hx_pos.le
    linarith only [this]
  have hε1 : ε ≤ 1 := hε_le_exp.trans (Real.exp_le_one_iff.mpr hKx_neg)
  have hη₁_le_one : η₁ ≤ 1 := Real.rpow_le_one hε_pos.le hε1 (by positivity)
  have hη₁_exp : η₁ * Real.exp (max a 0 * y₁ * x) ≤ Real.exp (-B * x) := by
    have h1 : η₁ ≤ Real.exp (-(K / 3) * x) := by
      dsimp [η₁]
      calc ε ^ (1 / 3 : ℝ) ≤ (Real.exp (-K * x)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hε_pos.le hε_le_exp (by positivity)
        _ = Real.exp (-(K / 3) * x) := by
            rw [← Real.exp_mul]
            congr 1; ring
    calc η₁ * Real.exp (max a 0 * y₁ * x)
        ≤ Real.exp (-(K / 3) * x) * Real.exp (max a 0 * y₁ * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((-(K / 3) + max a 0 * y₁) * x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-B * x) := by
          rw [Real.exp_le_exp]
          have hB : B ≤ |B| := le_abs_self B
          have hK_eq : -(K / 3) + max a 0 * y₁ = -|B| - 1 := by dsimp [K]; ring
          have hle : -(K / 3) + max a 0 * y₁ ≤ -B := by
            rw [hK_eq]
            linarith only [hB]
          exact mul_le_mul_of_nonneg_right hle hx_pos.le
  have hε_le_η₁ : ε ≤ Real.exp (-B * x) := by
    have hε_le : ε ≤ η₁ := by
      dsimp [η₁]
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
    calc ε ≤ η₁ := hε_le
      _ ≤ η₁ * Real.exp (max a 0 * y₁ * x) :=
          le_mul_of_one_le_right hη₁_pos.le (Real.one_le_exp (by positivity))
      _ ≤ Real.exp (-B * x) := hη₁_exp
  let F : ℂ → ℂ := fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)
  have hF_diff : DifferentiableOn ℂ F stripS := differentiableOn_exp_mul_batemanPsi a x
  let G : ℂ → ℂ := Complex.radialPrimitive F 0
  have hint_0_pi : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_exp_mul_batemanPsi a x
  have hint_0_b : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume 0 b :=
    hint_0_pi.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (half_pos Real.pi_pos).le]
      exact ⟨by linarith only [hξ₀_nn, hb_gt_ξ₀], hb_lt_pi.le⟩))
  have hint_b_pi : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume b (Real.pi / 2) :=
    hint_0_pi.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le (half_pos Real.pi_pos).le]
      exact ⟨by linarith only [hξ₀_nn, hb_gt_ξ₀], hb_lt_pi.le⟩))
  have hsplit_int :
      (∫ u in (0 : ℝ)..(Real.pi / 2), F (u : ℂ)) =
        G (b : ℂ) + ∫ u in b..(Real.pi / 2), F (u : ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_b hint_b_pi,
      integral_ofReal_eq_radialPrimitive_sub hF_diff
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hb_mem,
      Complex.ofReal_zero, Complex.radialPrimitive_self, sub_zero]
  let z₁ : ℂ := (ξ₀ : ℂ) + (y₁ : ℂ) * Complex.I
  let z₂ : ℂ := (b : ℂ) + (y₁ : ℂ) * Complex.I
  let z₃ : ℂ := (b : ℂ) + (η₁ : ℂ) * Complex.I
  have hz₁_mem : z₁ ∈ stripS :=
    add_mul_I_mem_stripS ⟨by linarith only [Real.pi_pos, hξ₀_nn], hξ₀_lt⟩ y₁
  have hz₂_mem : z₂ ∈ stripS := add_mul_I_mem_stripS hb_mem y₁
  have hz₃_mem : z₃ ∈ stripS := add_mul_I_mem_stripS hb_mem η₁
  have hb_strip : (b : ℂ) ∈ stripS := ofReal_mem_stripS hb_mem
  have htail_real : ‖∫ u in b..(Real.pi / 2), F (u : ℂ)‖ ≤ Real.exp (-B * x) := by
    have hle : ‖∫ u in b..(Real.pi / 2), F (u : ℂ)‖ ≤ (1 : ℝ) * |Real.pi / 2 - b| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
        have hexp : (x : ℂ) * batemanPsi a (u : ℂ) =
            ((x * Real.tan u - a * x * u : ℝ) : ℂ) * Complex.I := by
          rw [batemanPsi_def, ← Complex.ofReal_tan]; push_cast; ring
        dsimp [F]; rw [hexp, Complex.norm_exp_ofReal_mul_I]
    have hdiff : Real.pi / 2 - b = ε := by dsimp [b]; ring
    rw [hdiff, one_mul, abs_of_pos hε_pos] at hle
    exact hle.trans hε_le_η₁
  have hhop1 : ‖G z₂ - G z₁‖ ≤ Real.exp (-B * x) * (Real.pi / 2) := by
    have hseg : ‖G z₂ - G z₁‖ ≤ Real.exp (-B * x) * ‖z₂ - z₁‖ := by
      refine norm_radialPrimitive_sub_le hF_diff hz₁_mem hz₂_mem fun t ht ↦ ?_
      have hpt : z₁ + (t : ℂ) * (z₂ - z₁) =
          (((1 - t) * ξ₀ + t * b : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I := by
        dsimp [z₁, z₂]; push_cast; ring
      rw [hpt]
      dsimp [F]
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Real.exp_le_exp]
      have hξ_ge : ξ₀ ≤ (1 - t) * ξ₀ + t * b := by
        have : 0 ≤ t * (b - ξ₀) := mul_nonneg ht.1 (sub_nonneg.mpr hb_gt_ξ₀.le)
        linarith only [this]
      have hξ_le : (1 - t) * ξ₀ + t * b ≤ Real.pi / 2 := by
        have h1 : (1 - t) * ξ₀ ≤ (1 - t) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hξ₀_lt.le (sub_nonneg.mpr ht.2)
        have h2 : t * b ≤ t * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hb_lt_pi.le ht.1
        linarith only [h1, h2]
      have hre_le := batemanPsi_re_le_of_le_of_pos a hξ₀_nn hξ_ge hξ_le hy₁
      simpa only [mul_comm x] using mul_le_mul_of_nonneg_left (hre_le.trans hz₁_re) hx_pos.le
    have hdist : ‖z₂ - z₁‖ ≤ Real.pi / 2 := by
      have hsub : z₂ - z₁ = ((b - ξ₀ : ℝ) : ℂ) := by dsimp [z₁, z₂]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hb_gt_ξ₀])]
      linarith only [hξ₀_nn, hb_lt_pi]
    exact hseg.trans (mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le)
  have hhop2 : ‖G z₃ - G z₂‖ ≤ Real.exp (-B * x) * y₁ := by
    have hseg : ‖G z₃ - G z₂‖ ≤ Real.exp (-B * x) * ‖z₃ - z₂‖ := by
      refine norm_radialPrimitive_sub_le hF_diff hz₂_mem hz₃_mem fun t ht ↦ ?_
      let η : ℝ := (1 - t) * y₁ + t * η₁
      have hη_ge : η₁ ≤ η := by
        have : 0 ≤ (1 - t) * (y₁ - η₁) :=
          mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hη₁_le_y₁)
        dsimp [η]; linarith only [this]
      have hη_le : η ≤ y₁ := by
        have : 0 ≤ t * (y₁ - η₁) := mul_nonneg ht.1 (sub_nonneg.mpr hη₁_le_y₁)
        dsimp [η]; linarith only [this]
      have hη_pos : 0 < η := hη₁_pos.trans_le hη_ge
      have hpt : z₂ + (t : ℂ) * (z₃ - z₂) = (b : ℂ) + (η : ℂ) * Complex.I := by
        dsimp [z₂, z₃, η]; push_cast; ring
      rw [hpt]
      dsimp [F]
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Real.exp_le_exp]
      have hsinh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη_pos
      have hcosh_pos : 0 < Real.cosh η := Real.cosh_pos η
      have hden_pos : 0 < Real.cos b ^ 2 + Real.sinh η ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinh_pos)
      rw [batemanPsi_re hden_pos.ne']
      have hcos_b : Real.cos b = Real.sin ε := by
        dsimp [b]; exact Real.cos_pi_div_two_sub ε
      have hsin_le : Real.sin ε ^ 2 ≤ 4 * ε * Real.sinh η ^ 2 := by
        have hsin_ε : Real.sin ε ≤ ε := Real.sin_le hε_pos.le
        have hsin_nn : 0 ≤ Real.sin ε :=
          Real.sin_nonneg_of_nonneg_of_le_pi hε_pos.le
            (by linarith only [hε_lt_gap, hξ₀_nn, Real.pi_pos])
        have hsinh_ge : η / 2 ≤ Real.sinh η := by
          have h1 := Real.add_one_le_exp η
          have h2 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hη_pos])
          have h3 := Real.sinh_eq η
          linarith only [h1, h2, h3]
        have hη_ge' : η₁ ≤ 2 * Real.sinh η := by linarith only [hη_ge, hsinh_ge]
        have hsq : η₁ ^ 2 ≤ 4 * Real.sinh η ^ 2 := by
          calc η₁ ^ 2 ≤ (2 * Real.sinh η) ^ 2 := pow_le_pow_left₀ hη₁_pos.le hη_ge' 2
            _ = 4 * Real.sinh η ^ 2 := by ring
        calc Real.sin ε ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hsin_nn hsin_ε 2
          _ = ε * (η₁ * η₁ ^ 2) := by rw [← hη₁_cubed]; ring
          _ ≤ ε * (1 * (4 * Real.sinh η ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
              exact mul_le_mul hη₁_le_one hsq (sq_nonneg _) zero_le_one
          _ = 4 * ε * Real.sinh η ^ 2 := by ring
      have hden_le : Real.cos b ^ 2 + Real.sinh η ^ 2 ≤ (1 / θ) * Real.sinh η ^ 2 := by
        rw [hcos_b]
        have hε_θ : ε ≤ (1 - θ) / (4 * θ) := hε_le_ε₀.trans (min_le_right _ _)
        have h1 : 1 + 4 * ε ≤ 1 / θ := by
          rw [le_div_iff₀ hθ0]
          have h4θ : 0 < 4 * θ := by positivity
          have h2 : ε * (4 * θ) ≤ 1 - θ := (le_div_iff₀ h4θ).mp hε_θ
          linarith only [h2]
        calc Real.sin ε ^ 2 + Real.sinh η ^ 2
            ≤ (1 + 4 * ε) * Real.sinh η ^ 2 := by linarith only [hsin_le]
          _ ≤ (1 / θ) * Real.sinh η ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hcoth_ge : (Real.tanh y₁)⁻¹ ≤ (Real.tanh η)⁻¹ := by
        have hsinh_y₁ : 0 < Real.sinh y₁ := Real.sinh_pos_iff.mpr hy₁
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, inv_div, inv_div,
          div_le_div_iff₀ hsinh_y₁ hsinh_pos]
        have hsub_id : ∀ u v : ℝ,
            Real.sinh u * Real.cosh v - Real.cosh u * Real.sinh v = Real.sinh (u - v) :=
          fun u v ↦ by
            rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq,
              sub_eq_add_neg u v, Real.exp_add, neg_add, neg_neg, Real.exp_add]
            ring
        have hsub_sinh := hsub_id y₁ η
        have hnn : 0 ≤ Real.sinh (y₁ - η) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hη_le)
        linarith only [hsub_sinh, hnn]
      have hquo_ge : θ * (Real.tanh y₁)⁻¹ ≤
          Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) := by
        calc θ * (Real.tanh y₁)⁻¹
            ≤ θ * (Real.tanh η)⁻¹ := mul_le_mul_of_nonneg_left hcoth_ge hθ0.le
          _ = Real.sinh η * Real.cosh η / ((1 / θ) * Real.sinh η ^ 2) := by
              rw [Real.tanh_eq_sinh_div_cosh, inv_div]
              field_simp [hsinh_pos.ne', hθ0.ne']
          _ ≤ Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) :=
              div_le_div_of_nonneg_left (mul_pos hsinh_pos hcosh_pos).le hden_pos hden_le
      have haη : a * η ≤ max a 0 * y₁ := by
        calc a * η ≤ max a 0 * η := mul_le_mul_of_nonneg_right (le_max_left a 0) hη_pos.le
          _ ≤ max a 0 * y₁ := mul_le_mul_of_nonneg_left hη_le (le_max_right a 0)
      have hre_le :
          a * η - Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) ≤ -B := by
        linarith only [haη, hquo_ge, hy₁_coth]
      simpa only [mul_comm x] using mul_le_mul_of_nonneg_left hre_le hx_pos.le
    have hdist : ‖z₃ - z₂‖ ≤ y₁ := by
      have hsub : z₃ - z₂ = ((η₁ - y₁ : ℝ) : ℂ) * Complex.I := by
        dsimp [z₂, z₃]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hη₁_le_y₁)]
      linarith only [hη₁_pos]
    exact hseg.trans (mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le)
  have hhop3 : ‖G (b : ℂ) - G z₃‖ ≤ Real.exp (-B * x) := by
    have hseg : ‖G (b : ℂ) - G z₃‖ ≤ Real.exp (max a 0 * y₁ * x) * ‖(b : ℂ) - z₃‖ := by
      refine norm_radialPrimitive_sub_le hF_diff hz₃_mem hb_strip fun t ht ↦ ?_
      let η : ℝ := (1 - t) * η₁
      have hη_nn : 0 ≤ η := mul_nonneg (sub_nonneg.mpr ht.2) hη₁_pos.le
      have hη_le : η ≤ y₁ := by
        calc η ≤ 1 * η₁ := mul_le_mul_of_nonneg_right (by linarith only [ht.1]) hη₁_pos.le
          _ = η₁ := one_mul _
          _ ≤ y₁ := hη₁_le_y₁
      have hpt : z₃ + (t : ℂ) * ((b : ℂ) - z₃) = (b : ℂ) + (η : ℂ) * Complex.I := by
        dsimp [z₃, η]; push_cast; ring
      rw [hpt]
      dsimp [F]
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Real.exp_le_exp]
      have hb_mem' : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith only [hb_mem.1], hb_mem.2⟩
      have hcos_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo hb_mem'
      have hden_pos : 0 < Real.cos b ^ 2 + Real.sinh η ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hcos_pos) (sq_nonneg _)
      rw [batemanPsi_re hden_pos.ne']
      have hsinh_nn : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.mpr hη_nn
      have hquo_nn : 0 ≤ Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) :=
        div_nonneg (mul_nonneg hsinh_nn (Real.cosh_pos η).le) hden_pos.le
      have haη : a * η ≤ max a 0 * y₁ := by
        calc a * η ≤ max a 0 * η := mul_le_mul_of_nonneg_right (le_max_left a 0) hη_nn
          _ ≤ max a 0 * y₁ := mul_le_mul_of_nonneg_left hη_le (le_max_right a 0)
      have hre_le :
          a * η - Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) ≤
            max a 0 * y₁ := by
        linarith only [haη, hquo_nn]
      simpa only [mul_comm x] using mul_le_mul_of_nonneg_left hre_le hx_pos.le
    have hdist : ‖(b : ℂ) - z₃‖ = η₁ := by
      have hsub : (b : ℂ) - z₃ = -((η₁ : ℂ) * Complex.I) := by dsimp [z₃]; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hη₁_pos.le]
    rw [hdist, mul_comm] at hseg
    exact hseg.trans hη₁_exp
  rw [hsplit_int, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hdecomp :
      G (b : ℂ) + (∫ u in b..(Real.pi / 2), F (u : ℂ)) - G z₁ =
        (G z₂ - G z₁) + (G z₃ - G z₂) + (G (b : ℂ) - G z₃) +
          ∫ u in b..(Real.pi / 2), F (u : ℂ) := by ring
  rw [hdecomp]
  have hnorm1 := norm_add_le ((G z₂ - G z₁) + (G z₃ - G z₂) + (G (b : ℂ) - G z₃))
    (∫ u in b..(Real.pi / 2), F (u : ℂ))
  have hnorm2 := norm_add_le ((G z₂ - G z₁) + (G z₃ - G z₂)) (G (b : ℂ) - G z₃)
  have hnorm3 := norm_add_le (G z₂ - G z₁) (G z₃ - G z₂)
  linarith only [hnorm1, hnorm2, hnorm3, hhop1, hhop2, hhop3, htail_real]

end Papers.arxiv_2109_00529

end
