module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Guha, Sudip Garai, "Integrable
   modulation, curl forces and parametric Kapitza equation with trapping and escaping",
   arXiv:2104.06319 (v1), https://arxiv.org/abs/2104.06319. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Mathieu Equation and Integrable Modulated Nonlinear Mathieu Systems (Sections 4–4.1)

This module formalizes Section 4 and Section 4.1 (`parametric_curl_force_v9.tex:543-670`) of
Partha Guha and Sudip Garai, *Integrable modulation, curl forces and parametric Kapitza equation
with trapping and escaping* (`arXiv:2104.06319v1`), under standard Lean axioms.

## Main definitions and results

1. **Standard Mathieu equation and Floquet solutions (Section 4 intro, eqs. 4.1–4.2)**:
   `standardMathieuResidual`, `standardMathieuRealResidual`, `floquetMode1`, `floquetMode2`,
   `floquetGeneralSolution`, Floquet quasi-periodicity shift identities for $\pi$-periodic $p$,
   linear dependence for even $p$, linear superposition, exponential growth/boundedness modulus
   dichotomy for $\mu = k + i l$, and an unboundedness witness for purely imaginary $\mu = i l$.
2. **Integrable modulated linear Mathieu equation (Section 4, eqs. 4.3–4.7)**:
   `mathieuOmegaSq`, `mathieuOmega`, `modulatedMathieuResidual`, equivalence with
   $\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)x = 0$, conservation of
   `modulatedMathieuFirstIntegral`, and verification that `modulatedMathieuExplicitSolution` lies
   on the level surface $I = C_1$ and satisfies the modulated Mathieu ODE.
3. **Damped extension of the nonlinear Mathieu equation (Section 4.1, eqs. 4.8–4.11)**:
   `undampedNonlinearMathieuResidual`, `nonlinearMathieuForce`, `nonlinearMathieuPotential`,
   `nonlinearMathieuFirstIntegral`, `modulatedNonlinearMathieuResidual`, instantiated residuals and
   quartic first-integral conservation theorems for both `mathieuModulation1` and
   `mathieuModulation2`, and a counterexample showing that the literal mixed Eq. (4.9) fails to
   conserve Eq. (4.11) for both modulations when $q \neq 0$.
-/

@[expose] public section

namespace Papers.arxiv_2104_06319

open Real

private theorem hasDerivAt_sq_fn {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * f') t :=
  ((hasDerivAt_pow 2 (f t)).comp t hf).congr_deriv (by push_cast; ring)

private theorem hasDerivAt_cube_fn {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s) ^ 3) (3 * (f t) ^ 2 * f') t :=
  ((hasDerivAt_pow 3 (f t)).comp t hf).congr_deriv (by push_cast; ring)

/-!
## 1. Standard Mathieu Equation and Floquet Solutions (Section 4 Intro, Eqs. 4.1–4.2)
-/

/-- Complex residual $\ddot{x}(t) + (a + b\cos(\Omega t))x(t)$ of the standard Mathieu equation. -/
noncomputable def standardMathieuResidual (a b Ω : ℝ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv x) t + ((a + b * Real.cos (Ω * t) : ℝ) : ℂ) * x t

theorem standardMathieuResidual_def (a b Ω : ℝ) (x : ℝ → ℂ) (t : ℝ) :
    standardMathieuResidual a b Ω x t =
      deriv (deriv x) t + ((a + b * Real.cos (Ω * t) : ℝ) : ℂ) * x t := rfl

@[simp] theorem standardMathieuResidual_apply (a b Ω : ℝ) (x : ℝ → ℂ) (t : ℝ) :
    standardMathieuResidual a b Ω x t =
      deriv (deriv x) t + ((a + b * Real.cos (Ω * t) : ℝ) : ℂ) * x t := rfl

/-- Real residual $\ddot{x}(t) + (a + b\cos(\Omega t))x(t)$ of the standard Mathieu equation. -/
noncomputable def standardMathieuRealResidual (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (a + b * Real.cos (Ω * t)) * x t

theorem standardMathieuRealResidual_def (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    standardMathieuRealResidual a b Ω x t =
      deriv (deriv x) t + (a + b * Real.cos (Ω * t)) * x t := rfl

@[simp] theorem standardMathieuRealResidual_apply (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    standardMathieuRealResidual a b Ω x t =
      deriv (deriv x) t + (a + b * Real.cos (Ω * t)) * x t := rfl

/-- First Floquet mode $X_1(t) = e^{i\mu t} p(t)$ of the Mathieu equation. -/
noncomputable def floquetMode1 (μ : ℂ) (p : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * μ * (t : ℂ)) * p t

theorem floquetMode1_def (μ : ℂ) (p : ℝ → ℂ) (t : ℝ) :
    floquetMode1 μ p t = Complex.exp (Complex.I * μ * (t : ℂ)) * p t := rfl

@[simp] theorem floquetMode1_apply (μ : ℂ) (p : ℝ → ℂ) (t : ℝ) :
    floquetMode1 μ p t = Complex.exp (Complex.I * μ * (t : ℂ)) * p t := rfl

/-- Second Floquet mode $X_2(t) = e^{-i\mu t} p(-t)$ of the Mathieu equation. -/
noncomputable def floquetMode2 (μ : ℂ) (p : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * μ * (t : ℂ)) * p (-t)

theorem floquetMode2_def (μ : ℂ) (p : ℝ → ℂ) (t : ℝ) :
    floquetMode2 μ p t = Complex.exp (-Complex.I * μ * (t : ℂ)) * p (-t) := rfl

@[simp] theorem floquetMode2_apply (μ : ℂ) (p : ℝ → ℂ) (t : ℝ) :
    floquetMode2 μ p t = Complex.exp (-Complex.I * μ * (t : ℂ)) * p (-t) := rfl

/-- General Floquet solution $x(t) = C_1 e^{i\mu t} p(t) + C_2 e^{-i\mu t} p(-t)$. -/
noncomputable def floquetGeneralSolution (C₁ C₂ μ : ℂ) (p : ℝ → ℂ) (t : ℝ) : ℂ :=
  C₁ * floquetMode1 μ p t + C₂ * floquetMode2 μ p t

theorem floquetGeneralSolution_def (C₁ C₂ μ : ℂ) (p : ℝ → ℂ) (t : ℝ) :
    floquetGeneralSolution C₁ C₂ μ p t = C₁ * floquetMode1 μ p t + C₂ * floquetMode2 μ p t := rfl

@[simp] theorem floquetGeneralSolution_apply (C₁ C₂ μ : ℂ) (p : ℝ → ℂ) (t : ℝ) :
    floquetGeneralSolution C₁ C₂ μ p t = C₁ * floquetMode1 μ p t + C₂ * floquetMode2 μ p t := rfl

/-- Quasi-periodicity shift identity $X_1(t + k\pi) = e^{i\mu k\pi} X_1(t)$ for $\pi$-periodic
$p$. -/
theorem floquetMode1_add_int_mul_pi (μ : ℂ) {p : ℝ → ℂ} (hp : Function.Periodic p Real.pi)
    (k : ℤ) (t : ℝ) :
    floquetMode1 μ p (t + (k : ℤ) * Real.pi) =
      Complex.exp (Complex.I * μ * (k : ℤ) * (Real.pi : ℂ)) * floquetMode1 μ p t := by
  simp only [floquetMode1_apply, hp.int_mul k t]
  have hexp : Complex.I * μ * ((t + (k : ℤ) * Real.pi : ℝ) : ℂ) =
      Complex.I * μ * (k : ℤ) * (Real.pi : ℂ) + Complex.I * μ * (t : ℂ) := by push_cast; ring
  rw [hexp, Complex.exp_add, mul_assoc]

/-- Quasi-periodicity shift identity $X_2(t + k\pi) = e^{-i\mu k\pi} X_2(t)$ for $\pi$-periodic
$p$. -/
theorem floquetMode2_add_int_mul_pi (μ : ℂ) {p : ℝ → ℂ} (hp : Function.Periodic p Real.pi)
    (k : ℤ) (t : ℝ) :
    floquetMode2 μ p (t + (k : ℤ) * Real.pi) =
      Complex.exp (-Complex.I * μ * (k : ℤ) * (Real.pi : ℂ)) * floquetMode2 μ p t := by
  simp only [floquetMode2_apply]
  have hp_neg : p (-(t + (k : ℤ) * Real.pi)) = p (-t) := by
    have h1 : -(t + (k : ℤ) * Real.pi) = -t + ((-k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [h1, hp.int_mul (-k) (-t)]
  have hexp : -Complex.I * μ * ((t + (k : ℤ) * Real.pi : ℝ) : ℂ) =
      -Complex.I * μ * (k : ℤ) * (Real.pi : ℂ) + (-Complex.I * μ * (t : ℂ)) := by push_cast; ring
  rw [hp_neg, hexp, Complex.exp_add, mul_assoc]

/-- Single-period shift $X_1(t + \pi) = e^{i\mu\pi} X_1(t)$ for $\pi$-periodic $p$. -/
theorem floquetMode1_add_pi (μ : ℂ) {p : ℝ → ℂ} (hp : Function.Periodic p Real.pi) (t : ℝ) :
    floquetMode1 μ p (t + Real.pi) =
      Complex.exp (Complex.I * μ * (Real.pi : ℂ)) * floquetMode1 μ p t := by
  simpa using floquetMode1_add_int_mul_pi μ hp 1 t

/-- Single-period shift $X_2(t + \pi) = e^{-i\mu\pi} X_2(t)$ for $\pi$-periodic $p$. -/
theorem floquetMode2_add_pi (μ : ℂ) {p : ℝ → ℂ} (hp : Function.Periodic p Real.pi) (t : ℝ) :
    floquetMode2 μ p (t + Real.pi) =
      Complex.exp (-Complex.I * μ * (Real.pi : ℂ)) * floquetMode2 μ p t := by
  simpa using floquetMode2_add_int_mul_pi μ hp 1 t

/-- When $p$ is even ($p(-t) = p(t)$), $X_1(t) = e^{2i\mu t} X_2(t)$. -/
theorem floquetMode1_eq_exp_mul_floquetMode2_of_even (μ : ℂ) {p : ℝ → ℂ}
    (heven : ∀ s, p (-s) = p s) (t : ℝ) :
    floquetMode1 μ p t = Complex.exp (2 * Complex.I * μ * (t : ℂ)) * floquetMode2 μ p t := by
  simp only [floquetMode1_apply, floquetMode2_apply, heven t, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Linear dependence $X_2(t) = X_1(t)$ at characteristic exponent $\mu = 0$ for even $p$. -/
theorem floquetMode2_zero_of_even {p : ℝ → ℂ} (heven : ∀ s, p (-s) = p s) (t : ℝ) :
    floquetMode2 0 p t = floquetMode1 0 p t := by
  simp [floquetMode1_apply, floquetMode2_apply, heven t]

/-- Linearity of `standardMathieuResidual` under linear combinations. -/
theorem standardMathieuResidual_linear_comb (a b Ω : ℝ) (C₁ C₂ : ℂ) {X₁ X₂ : ℝ → ℂ} {t : ℝ}
    (hX₁ : Differentiable ℝ X₁) (hX₂ : Differentiable ℝ X₂)
    (hdX₁ : DifferentiableAt ℝ (deriv X₁) t) (hdX₂ : DifferentiableAt ℝ (deriv X₂) t) :
    standardMathieuResidual a b Ω (fun s ↦ C₁ * X₁ s + C₂ * X₂ s) t =
      C₁ * standardMathieuResidual a b Ω X₁ t + C₂ * standardMathieuResidual a b Ω X₂ t := by
  have hd1 : deriv (fun s ↦ C₁ * X₁ s + C₂ * X₂ s) =
      fun s ↦ C₁ * deriv X₁ s + C₂ * deriv X₂ s := by
    ext s
    exact (((hX₁ s).hasDerivAt.const_mul C₁).add ((hX₂ s).hasDerivAt.const_mul C₂)).deriv
  have hd2 : deriv (deriv (fun s ↦ C₁ * X₁ s + C₂ * X₂ s)) t =
      C₁ * deriv (deriv X₁) t + C₂ * deriv (deriv X₂) t := by
    rw [hd1]
    exact ((hdX₁.hasDerivAt.const_mul C₁).add (hdX₂.hasDerivAt.const_mul C₂)).deriv
  simp only [standardMathieuResidual_apply, hd2]; ring

/-- Superposition principle for the general Floquet solution. -/
theorem standardMathieuResidual_floquetGeneralSolution (a b Ω : ℝ) (C₁ C₂ μ : ℂ) {p : ℝ → ℂ}
    {t : ℝ}
    (hX₁ : Differentiable ℝ (floquetMode1 μ p)) (hX₂ : Differentiable ℝ (floquetMode2 μ p))
    (hdX₁ : DifferentiableAt ℝ (deriv (floquetMode1 μ p)) t)
    (hdX₂ : DifferentiableAt ℝ (deriv (floquetMode2 μ p)) t)
    (hsol1 : standardMathieuResidual a b Ω (floquetMode1 μ p) t = 0)
    (hsol2 : standardMathieuResidual a b Ω (floquetMode2 μ p) t = 0) :
    standardMathieuResidual a b Ω (floquetGeneralSolution C₁ C₂ μ p) t = 0 := by
  have hlin := standardMathieuResidual_linear_comb a b Ω C₁ C₂ hX₁ hX₂ hdX₁ hdX₂
  change standardMathieuResidual a b Ω
    (fun s ↦ C₁ * floquetMode1 μ p s + C₂ * floquetMode2 μ p s) t = 0
  rw [hlin, hsol1, hsol2, mul_zero, mul_zero, add_zero]

/-- Modulus of the Floquet exponential factor for $\mu = k + i l$:
$\|e^{i(k + il)t}\| = e^{-lt}$. -/
theorem norm_exp_I_mul_complex_char (k l t : ℝ) :
    ‖Complex.exp (Complex.I * ((k : ℂ) + Complex.I * (l : ℂ)) * (t : ℂ))‖ =
      Real.exp (-l * t) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]

/-- Modulus of the conjugate Floquet exponential factor for $\mu = k + i l$:
$\|e^{-i(k + il)t}\| = e^{lt}$. -/
theorem norm_exp_neg_I_mul_complex_char (k l t : ℝ) :
    ‖Complex.exp (-Complex.I * ((k : ℂ) + Complex.I * (l : ℂ)) * (t : ℂ))‖ =
      Real.exp (l * t) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]

/-- Norm of the first Floquet mode for $\mu = k + i l$: $\|X_1(t)\| = e^{-lt}\|p(t)\|$. -/
theorem norm_floquetMode1_complex_char (k l : ℝ) (p : ℝ → ℂ) (t : ℝ) :
    ‖floquetMode1 ((k : ℂ) + Complex.I * (l : ℂ)) p t‖ = Real.exp (-l * t) * ‖p t‖ := by
  rw [floquetMode1_apply, norm_mul, norm_exp_I_mul_complex_char]

/-- Norm of the second Floquet mode for $\mu = k + i l$: $\|X_2(t)\| = e^{lt}\|p(-t)\|$. -/
theorem norm_floquetMode2_complex_char (k l : ℝ) (p : ℝ → ℂ) (t : ℝ) :
    ‖floquetMode2 ((k : ℂ) + Complex.I * (l : ℂ)) p t‖ = Real.exp (l * t) * ‖p (-t)‖ := by
  rw [floquetMode2_apply, norm_mul, norm_exp_neg_I_mul_complex_char]

private theorem norm_exp_I_mul_real_char (k t : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  simpa using norm_exp_I_mul_complex_char k 0 t

/-- For real characteristic exponent $\mu = k$, $\|X_1(t)\| = \|p(t)\|$. -/
theorem norm_floquetMode1_real_char (k : ℝ) (p : ℝ → ℂ) (t : ℝ) :
    ‖floquetMode1 (k : ℂ) p t‖ = ‖p t‖ := by
  rw [floquetMode1_apply, norm_mul, norm_exp_I_mul_real_char, one_mul]

/-- For real characteristic exponent $\mu = k$, $\|X_2(t)\| = \|p(-t)\|$. -/
theorem norm_floquetMode2_real_char (k : ℝ) (p : ℝ → ℂ) (t : ℝ) :
    ‖floquetMode2 (k : ℂ) p t‖ = ‖p (-t)‖ := by
  simpa using norm_floquetMode2_complex_char k 0 p t

/-- Counterexample to the remark on `parametric_curl_force_v9.tex:561` claiming that purely
imaginary $\mu$ produces bounded oscillatory solutions: for $\mu = i l$ with $l \neq 0$ and the
$\pi$-periodic constant $p(t) = 1$, $\|X_1(t)\| = e^{-lt}$ is unbounded on $\mathbb{R}$. -/
theorem floquetMode1_purely_imaginary_unbounded {l : ℝ} (hl : l ≠ 0) :
    ∀ M : ℝ, ∃ t : ℝ, M < ‖floquetMode1 (Complex.I * (l : ℂ)) (fun _ ↦ 1) t‖ := by
  intro M
  refine ⟨-(max M 0 + 1) / l, ?_⟩
  have hnorm : ‖floquetMode1 (Complex.I * (l : ℂ)) (fun _ ↦ 1) (-(max M 0 + 1) / l)‖ =
      Real.exp (-l * (-(max M 0 + 1) / l)) := by
    have h := norm_floquetMode1_complex_char 0 l (fun _ ↦ 1) (-(max M 0 + 1) / l)
    simpa using h
  rw [hnorm]
  have harg : -l * (-(max M 0 + 1) / l) = max M 0 + 1 := by
    field_simp [hl]
  rw [harg]
  have hexp : max M 0 + 1 + 1 ≤ Real.exp (max M 0 + 1) := Real.add_one_le_exp (max M 0 + 1)
  linarith [le_max_left M 0]

/-!
## 2. Integrable Modulated Linear Mathieu Equation (Section 4, Eqs. 4.3–4.7)
-/

/-- Squared modulation frequency $\omega^2(t) = a + b\cos(\Omega t)$. -/
noncomputable def mathieuOmegaSq (a b Ω t : ℝ) : ℝ :=
  a + b * Real.cos (Ω * t)

theorem mathieuOmegaSq_def (a b Ω t : ℝ) :
    mathieuOmegaSq a b Ω t = a + b * Real.cos (Ω * t) := rfl

@[simp] theorem mathieuOmegaSq_apply (a b Ω t : ℝ) :
    mathieuOmegaSq a b Ω t = a + b * Real.cos (Ω * t) := rfl

/-- Modulation frequency $\omega(t) = \sqrt{a + b\cos(\Omega t)}$. -/
noncomputable def mathieuOmega (a b Ω t : ℝ) : ℝ :=
  Real.sqrt (mathieuOmegaSq a b Ω t)

theorem mathieuOmega_def (a b Ω t : ℝ) :
    mathieuOmega a b Ω t = Real.sqrt (mathieuOmegaSq a b Ω t) := rfl

@[simp] theorem mathieuOmega_apply (a b Ω t : ℝ) :
    mathieuOmega a b Ω t = Real.sqrt (mathieuOmegaSq a b Ω t) := rfl

private theorem sub_abs_pos_of_abs_lt {a b : ℝ} (hab : |b| < a) : 0 < a - |b| := sub_pos.mpr hab

/-- Uniform lower bound $a - |b| \le a + b\cos(\Omega t)$ for all $t \in \mathbb{R}$. -/
theorem sub_abs_le_mathieuOmegaSq (a b Ω t : ℝ) :
    a - |b| ≤ mathieuOmegaSq a b Ω t := by
  rw [mathieuOmegaSq_apply]
  have h1 : -(b * Real.cos (Ω * t)) ≤ |b * Real.cos (Ω * t)| := neg_le_abs _
  have h2 : |b * Real.cos (Ω * t)| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one (Ω * t))
  linarith

/-- Strict positivity $0 < a + b\cos(\Omega t)$ when $|b| < a$. -/
theorem mathieuOmegaSq_pos {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    0 < mathieuOmegaSq a b Ω t :=
  lt_of_lt_of_le (sub_abs_pos_of_abs_lt hab) (sub_abs_le_mathieuOmegaSq a b Ω t)

/-- Nonvanishing $a + b\cos(\Omega t) \neq 0$ when $|b| < a$. -/
theorem mathieuOmegaSq_ne_zero {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    mathieuOmegaSq a b Ω t ≠ 0 := ne_of_gt (mathieuOmegaSq_pos hab Ω t)

/-- Strict positivity $0 < \omega(t)$ when $|b| < a$. -/
theorem mathieuOmega_pos {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    0 < mathieuOmega a b Ω t := Real.sqrt_pos.mpr (mathieuOmegaSq_pos hab Ω t)

/-- Nonvanishing $\omega(t) \neq 0$ when $|b| < a$. -/
theorem mathieuOmega_ne_zero {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    mathieuOmega a b Ω t ≠ 0 := ne_of_gt (mathieuOmega_pos hab Ω t)

/-- Square identity $\omega(t)^2 = a + b\cos(\Omega t)$ when $|b| < a$. -/
theorem mathieuOmega_sq {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    (mathieuOmega a b Ω t) ^ 2 = mathieuOmegaSq a b Ω t :=
  Real.sq_sqrt (le_of_lt (mathieuOmegaSq_pos hab Ω t))

/-- Time derivative of $\omega^2(t) = a + b\cos(\Omega t)$. -/
theorem hasDerivAt_mathieuOmegaSq (a b Ω t : ℝ) :
    HasDerivAt (mathieuOmegaSq a b Ω) (-Ω * b * Real.sin (Ω * t)) t := by
  have hadd : HasDerivAt (fun s : ℝ ↦ a + b * Real.cos (Ω * s))
      (0 + b * (-Real.sin (Ω * t) * (Ω * 1))) t :=
    (hasDerivAt_const t a).add (((hasDerivAt_id t).const_mul Ω).cos.const_mul b)
  exact hadd.congr_deriv (by ring)

theorem deriv_mathieuOmegaSq (a b Ω t : ℝ) :
    deriv (mathieuOmegaSq a b Ω) t = -Ω * b * Real.sin (Ω * t) :=
  (hasDerivAt_mathieuOmegaSq a b Ω t).deriv

/-- Time derivative of $\omega(t) = \sqrt{a + b\cos(\Omega t)}$ when $|b| < a$. -/
theorem hasDerivAt_mathieuOmega {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    HasDerivAt (mathieuOmega a b Ω)
      (-Ω * b * Real.sin (Ω * t) / (2 * mathieuOmega a b Ω t)) t :=
  (hasDerivAt_mathieuOmegaSq a b Ω t).sqrt (mathieuOmegaSq_ne_zero hab Ω t)

theorem deriv_mathieuOmega {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    deriv (mathieuOmega a b Ω) t =
      -Ω * b * Real.sin (Ω * t) / (2 * mathieuOmega a b Ω t) :=
  (hasDerivAt_mathieuOmega hab Ω t).deriv

/-- Logarithmic derivative $-\dot{\omega}(t)/\omega(t) =
\frac{\Omega b\sin(\Omega t)}{2(a + b\cos(\Omega t))}$. -/
theorem neg_deriv_mathieuOmega_div {a b : ℝ} (hab : |b| < a) (Ω t : ℝ) :
    -deriv (mathieuOmega a b Ω) t / mathieuOmega a b Ω t =
      (Ω * b * Real.sin (Ω * t)) / (2 * (a + b * Real.cos (Ω * t))) := by
  rw [deriv_mathieuOmega hab Ω t]
  have hsq : mathieuOmega a b Ω t * mathieuOmega a b Ω t = a + b * Real.cos (Ω * t) := by
    have h := mathieuOmega_sq hab Ω t
    rw [mathieuOmegaSq_apply] at h; linarith [sq (mathieuOmega a b Ω t)]
  have h1 : -(-Ω * b * Real.sin (Ω * t) / (2 * mathieuOmega a b Ω t)) / mathieuOmega a b Ω t =
      (Ω * b * Real.sin (Ω * t)) / (2 * (mathieuOmega a b Ω t * mathieuOmega a b Ω t)) := by ring
  rw [h1, hsq]

/-- Residual of the expanded integrable modulated Mathieu equation (eq. 4.4 / `\label{a3}`). -/
noncomputable def modulatedMathieuResidual (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t +
    (Ω * b * Real.sin (Ω * t)) / (2 * (a + b * Real.cos (Ω * t))) * deriv x t +
    (a + b * Real.cos (Ω * t)) * x t

theorem modulatedMathieuResidual_def (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    modulatedMathieuResidual a b Ω x t =
      deriv (deriv x) t +
        (Ω * b * Real.sin (Ω * t)) / (2 * (a + b * Real.cos (Ω * t))) * deriv x t +
        (a + b * Real.cos (Ω * t)) * x t := rfl

@[simp] theorem modulatedMathieuResidual_apply (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    modulatedMathieuResidual a b Ω x t =
      deriv (deriv x) t +
        (Ω * b * Real.sin (Ω * t)) / (2 * (a + b * Real.cos (Ω * t))) * deriv x t +
        (a + b * Real.cos (Ω * t)) * x t := rfl

/-- Derivative of the modulated velocity $\dot{x}(t)/\omega(t)$ when $|b| < a$. -/
theorem hasDerivAt_deriv_div_mathieuOmega {a b : ℝ} (hab : |b| < a) (Ω : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    HasDerivAt (fun s ↦ deriv x s / mathieuOmega a b Ω s)
      ((deriv (deriv x) t +
        (Ω * b * Real.sin (Ω * t)) / (2 * (a + b * Real.cos (Ω * t))) * deriv x t) /
        mathieuOmega a b Ω t) t := by
  have hω := hasDerivAt_mathieuOmega hab Ω t
  have hω_ne := mathieuOmega_ne_zero hab Ω t
  have hsq := mathieuOmega_sq hab Ω t
  rw [mathieuOmegaSq_apply] at hsq
  refine (hx2.div hω hω_ne).congr_deriv ?_
  rw [← hsq]; field_simp [hω_ne]; ring

/-- Exact quotient-rule identity relating $\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)x$ to
`modulatedMathieuResidual`. -/
theorem deriv_div_mathieuOmega_add_mul {a b : ℝ} (hab : |b| < a) (Ω : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    deriv (fun s ↦ deriv x s / mathieuOmega a b Ω s) t + mathieuOmega a b Ω t * x t =
      modulatedMathieuResidual a b Ω x t / mathieuOmega a b Ω t := by
  rw [(hasDerivAt_deriv_div_mathieuOmega hab Ω hx2).deriv, modulatedMathieuResidual_apply]
  have hω_ne := mathieuOmega_ne_zero hab Ω t
  have hsq := mathieuOmega_sq hab Ω t
  rw [mathieuOmegaSq_apply] at hsq
  rw [← hsq]; field_simp [hω_ne]

/-- Equivalence between $\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)x = 0$ and
`modulatedMathieuResidual a b Ω x t = 0`. -/
theorem deriv_div_mathieuOmega_add_mul_eq_zero_iff {a b : ℝ} (hab : |b| < a) (Ω : ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    deriv (fun s ↦ deriv x s / mathieuOmega a b Ω s) t + mathieuOmega a b Ω t * x t = 0 ↔
      modulatedMathieuResidual a b Ω x t = 0 := by
  rw [deriv_div_mathieuOmega_add_mul hab Ω hx2, div_eq_zero_iff]
  exact or_iff_left (mathieuOmega_ne_zero hab Ω t)

/-- First integral $I(x, \dot{x}, t) = \frac{1}{2}\left(\frac{\dot{x}^2}{a + b\cos(\Omega t)} +
x^2\right)$ of the integrable modulated Mathieu equation (eq. 4.5 / `\label{a5}`). -/
noncomputable def modulatedMathieuFirstIntegral (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t) ^ 2 / (a + b * Real.cos (Ω * t)) + (x t) ^ 2)

theorem modulatedMathieuFirstIntegral_def (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    modulatedMathieuFirstIntegral a b Ω x t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + b * Real.cos (Ω * t)) + (x t) ^ 2) := rfl

@[simp] theorem modulatedMathieuFirstIntegral_apply (a b Ω : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    modulatedMathieuFirstIntegral a b Ω x t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + b * Real.cos (Ω * t)) + (x t) ^ 2) := rfl

/-- Equivalence of `modulatedMathieuFirstIntegral` with
$\frac{1}{2}\left((\dot{x}/\omega(t))^2 + x^2\right)$ when $|b| < a$. -/
theorem modulatedMathieuFirstIntegral_eq_div_mathieuOmega_sq {a b : ℝ} (hab : |b| < a) (Ω : ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    modulatedMathieuFirstIntegral a b Ω x t =
      (1 / 2) * ((deriv x t / mathieuOmega a b Ω t) ^ 2 + (x t) ^ 2) := by
  rw [modulatedMathieuFirstIntegral_apply, div_pow, mathieuOmega_sq hab Ω t, mathieuOmegaSq_apply]

/-- Time derivative of `modulatedMathieuFirstIntegral` when $|b| < a$. -/
theorem hasDerivAt_modulatedMathieuFirstIntegral {a b : ℝ} (hab : |b| < a) (Ω : ℝ)
    {x : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    HasDerivAt (modulatedMathieuFirstIntegral a b Ω x)
      ((deriv x t / (a + b * Real.cos (Ω * t))) * modulatedMathieuResidual a b Ω x t) t := by
  have hW : HasDerivAt (fun s ↦ a + b * Real.cos (Ω * s)) (-Ω * b * Real.sin (Ω * t)) t :=
    hasDerivAt_mathieuOmegaSq a b Ω t
  have hW_ne : a + b * Real.cos (Ω * t) ≠ 0 := mathieuOmegaSq_ne_zero hab Ω t
  have htot : HasDerivAt (modulatedMathieuFirstIntegral a b Ω x) _ t :=
    (((hasDerivAt_sq_fn hx2).div hW hW_ne).add (hasDerivAt_sq_fn hx1)).const_mul (1 / 2 : ℝ)
  refine htot.congr_deriv ?_
  rw [modulatedMathieuResidual_apply]; field_simp [hW_ne]; ring

/-- Conservation of `modulatedMathieuFirstIntegral` along solutions of the modulated Mathieu
equation. -/
theorem hasDerivAt_modulatedMathieuFirstIntegral_of_solution {a b : ℝ} (hab : |b| < a) (Ω : ℝ)
    {x : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : modulatedMathieuResidual a b Ω x t = 0) :
    HasDerivAt (modulatedMathieuFirstIntegral a b Ω x) 0 t := by
  have h := hasDerivAt_modulatedMathieuFirstIntegral hab Ω hx1 hx2
  rw [hsol, mul_zero] at h; exact h

theorem deriv_modulatedMathieuFirstIntegral_of_solution {a b : ℝ} (hab : |b| < a) (Ω : ℝ)
    {x : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : modulatedMathieuResidual a b Ω x t = 0) :
    deriv (modulatedMathieuFirstIntegral a b Ω x) t = 0 :=
  (hasDerivAt_modulatedMathieuFirstIntegral_of_solution hab Ω hx1 hx2 hsol).deriv

/-- Closed-form level-surface solution $x(t) = \sqrt{2C_1}\sin(\Phi(t) + C_2)$ (eq. 4.7). -/
noncomputable def modulatedMathieuExplicitSolution (C₁ C₂ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (2 * C₁) * Real.sin (Φ t + C₂)

theorem modulatedMathieuExplicitSolution_def (C₁ C₂ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    modulatedMathieuExplicitSolution C₁ C₂ Φ t =
      Real.sqrt (2 * C₁) * Real.sin (Φ t + C₂) := rfl

@[simp] theorem modulatedMathieuExplicitSolution_apply (C₁ C₂ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    modulatedMathieuExplicitSolution C₁ C₂ Φ t =
      Real.sqrt (2 * C₁) * Real.sin (Φ t + C₂) := rfl

/-- First derivative of `modulatedMathieuExplicitSolution` when $\Phi'(s) = \sigma\,\omega(s)$. -/
theorem hasDerivAt_modulatedMathieuExplicitSolution (C₁ C₂ σ a b Ω : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (σ * mathieuOmega a b Ω s) s) (t : ℝ) :
    HasDerivAt (modulatedMathieuExplicitSolution C₁ C₂ Φ)
      (Real.sqrt (2 * C₁) * σ * mathieuOmega a b Ω t * Real.cos (Φ t + C₂)) t := by
  have htot : HasDerivAt (modulatedMathieuExplicitSolution C₁ C₂ Φ) _ t :=
    (((hΦ t).add_const C₂).sin).const_mul (Real.sqrt (2 * C₁))
  exact htot.congr_deriv (by ring)

theorem deriv_modulatedMathieuExplicitSolution (C₁ C₂ σ a b Ω : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (σ * mathieuOmega a b Ω s) s) (t : ℝ) :
    deriv (modulatedMathieuExplicitSolution C₁ C₂ Φ) t =
      Real.sqrt (2 * C₁) * σ * mathieuOmega a b Ω t * Real.cos (Φ t + C₂) :=
  (hasDerivAt_modulatedMathieuExplicitSolution C₁ C₂ σ a b Ω hΦ t).deriv

/-- `modulatedMathieuExplicitSolution` lies on the level surface $I = C_1$ when $0 \le C_1$,
$\sigma^2 = 1$, and $|b| < a$ (eqs. 4.6–4.7). -/
theorem modulatedMathieuFirstIntegral_explicitSolution {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (C₂ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {a b : ℝ} (hab : |b| < a) (Ω : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (σ * mathieuOmega a b Ω s) s) (t : ℝ) :
    modulatedMathieuFirstIntegral a b Ω (modulatedMathieuExplicitSolution C₁ C₂ Φ) t = C₁ := by
  rw [modulatedMathieuFirstIntegral_eq_div_mathieuOmega_sq hab Ω,
    deriv_modulatedMathieuExplicitSolution C₁ C₂ σ a b Ω hΦ t,
    modulatedMathieuExplicitSolution_apply]
  have hω_ne := mathieuOmega_ne_zero hab Ω t
  have hdiv : Real.sqrt (2 * C₁) * σ * mathieuOmega a b Ω t * Real.cos (Φ t + C₂) /
      mathieuOmega a b Ω t = Real.sqrt (2 * C₁) * σ * Real.cos (Φ t + C₂) := by
    field_simp [hω_ne]
  rw [hdiv]
  have hsqrt : (Real.sqrt (2 * C₁)) ^ 2 = 2 * C₁ := Real.sq_sqrt (by linarith)
  have htrig : (Real.cos (Φ t + C₂)) ^ 2 + (Real.sin (Φ t + C₂)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Φ t + C₂)
  calc
    (1 / 2) * ((Real.sqrt (2 * C₁) * σ * Real.cos (Φ t + C₂)) ^ 2 +
        (Real.sqrt (2 * C₁) * Real.sin (Φ t + C₂)) ^ 2)
      = (1 / 2) * ((Real.sqrt (2 * C₁)) ^ 2 *
          (σ ^ 2 * (Real.cos (Φ t + C₂)) ^ 2 + (Real.sin (Φ t + C₂)) ^ 2)) := by ring
    _ = (1 / 2) * ((2 * C₁) * (1 * (Real.cos (Φ t + C₂)) ^ 2 + (Real.sin (Φ t + C₂)) ^ 2)) := by
      rw [hsqrt, hσ]
    _ = (1 / 2) * ((2 * C₁) * ((Real.cos (Φ t + C₂)) ^ 2 + (Real.sin (Φ t + C₂)) ^ 2)) := by ring
    _ = (1 / 2) * ((2 * C₁) * 1) := by rw [htrig]
    _ = C₁ := by ring

/-- `modulatedMathieuExplicitSolution` satisfies the integrable modulated Mathieu equation
(eq. 4.4 / `\label{a3}`) when $\sigma^2 = 1$ and $|b| < a$. -/
theorem modulatedMathieuResidual_explicitSolution (C₁ C₂ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {a b : ℝ} (hab : |b| < a) (Ω : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (σ * mathieuOmega a b Ω s) s) (t : ℝ) :
    modulatedMathieuResidual a b Ω (modulatedMathieuExplicitSolution C₁ C₂ Φ) t = 0 := by
  have hd1 : deriv (modulatedMathieuExplicitSolution C₁ C₂ Φ) =
      fun s ↦ Real.sqrt (2 * C₁) * σ * (mathieuOmega a b Ω s * Real.cos (Φ s + C₂)) := by
    ext s; rw [deriv_modulatedMathieuExplicitSolution C₁ C₂ σ a b Ω hΦ s]; ring
  have hcos : HasDerivAt (fun s ↦ Real.cos (Φ s + C₂))
      (-Real.sin (Φ t + C₂) * (σ * mathieuOmega a b Ω t)) t := ((hΦ t).add_const C₂).cos
  have hω := hasDerivAt_mathieuOmega hab Ω t
  have hx2 : HasDerivAt (deriv (modulatedMathieuExplicitSolution C₁ C₂ Φ))
      (deriv (deriv (modulatedMathieuExplicitSolution C₁ C₂ Φ)) t) t := by
    have h2 : HasDerivAt (deriv (modulatedMathieuExplicitSolution C₁ C₂ Φ))
        (Real.sqrt (2 * C₁) * σ *
          ((-Ω * b * Real.sin (Ω * t) / (2 * mathieuOmega a b Ω t)) * Real.cos (Φ t + C₂) +
            mathieuOmega a b Ω t * (-Real.sin (Φ t + C₂) * (σ * mathieuOmega a b Ω t)))) t := by
      rw [hd1]; exact (hω.mul hcos).const_mul (Real.sqrt (2 * C₁) * σ)
    rwa [h2.deriv]
  refine (deriv_div_mathieuOmega_add_mul_eq_zero_iff hab Ω hx2).mp ?_
  have hquot : (fun s ↦ deriv (modulatedMathieuExplicitSolution C₁ C₂ Φ) s / mathieuOmega a b Ω s) =
      fun s ↦ Real.sqrt (2 * C₁) * σ * Real.cos (Φ s + C₂) := by
    ext s; rw [deriv_modulatedMathieuExplicitSolution C₁ C₂ σ a b Ω hΦ s]
    have hne := mathieuOmega_ne_zero hab Ω s; field_simp [hne]
  rw [hquot, (hcos.const_mul (Real.sqrt (2 * C₁) * σ)).deriv,
    modulatedMathieuExplicitSolution_apply]
  calc
    Real.sqrt (2 * C₁) * σ * (-Real.sin (Φ t + C₂) * (σ * mathieuOmega a b Ω t)) +
        mathieuOmega a b Ω t * (Real.sqrt (2 * C₁) * Real.sin (Φ t + C₂))
      = (1 - σ ^ 2) * mathieuOmega a b Ω t * Real.sqrt (2 * C₁) * Real.sin (Φ t + C₂) := by ring
    _ = 0 := by rw [hσ]; ring

/-!
## 3. Damped Extension of the Nonlinear Mathieu Equation (Section 4.1, Eqs. 4.8–4.11)
-/

/-- Residual of the undamped weakly nonlinear Mathieu equation (eq. 4.8 / `\label{nm1}`). -/
noncomputable def undampedNonlinearMathieuResidual (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (a + 2 * q * Real.cos (2 * t)) * (x t + α₁ * (x t) ^ 2 + α₂ * (x t) ^ 3)

theorem undampedNonlinearMathieuResidual_def (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    undampedNonlinearMathieuResidual a q α₁ α₂ x t =
      deriv (deriv x) t +
        (a + 2 * q * Real.cos (2 * t)) * (x t + α₁ * (x t) ^ 2 + α₂ * (x t) ^ 3) := rfl

@[simp] theorem undampedNonlinearMathieuResidual_apply (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    undampedNonlinearMathieuResidual a q α₁ α₂ x t =
      deriv (deriv x) t +
        (a + 2 * q * Real.cos (2 * t)) * (x t + α₁ * (x t) ^ 2 + α₂ * (x t) ^ 3) := rfl

/-- Cubic restoring force $F(x) = x + \alpha_1 x^2 + \alpha_2 x^3$. -/
noncomputable def nonlinearMathieuForce (α₁ α₂ x : ℝ) : ℝ :=
  x + α₁ * x ^ 2 + α₂ * x ^ 3

theorem nonlinearMathieuForce_def (α₁ α₂ x : ℝ) :
    nonlinearMathieuForce α₁ α₂ x = x + α₁ * x ^ 2 + α₂ * x ^ 3 := rfl

@[simp] theorem nonlinearMathieuForce_apply (α₁ α₂ x : ℝ) :
    nonlinearMathieuForce α₁ α₂ x = x + α₁ * x ^ 2 + α₂ * x ^ 3 := rfl

/-- Quartic potential $U(x) = \frac{1}{2}x^2 + \frac{\alpha_1}{3}x^3 + \frac{\alpha_2}{4}x^4$
(eq. 4.10). -/
noncomputable def nonlinearMathieuPotential (α₁ α₂ x : ℝ) : ℝ :=
  (1 / 2) * x ^ 2 + (α₁ / 3) * x ^ 3 + (α₂ / 4) * x ^ 4

theorem nonlinearMathieuPotential_def (α₁ α₂ x : ℝ) :
    nonlinearMathieuPotential α₁ α₂ x =
      (1 / 2) * x ^ 2 + (α₁ / 3) * x ^ 3 + (α₂ / 4) * x ^ 4 := rfl

@[simp] theorem nonlinearMathieuPotential_apply (α₁ α₂ x : ℝ) :
    nonlinearMathieuPotential α₁ α₂ x =
      (1 / 2) * x ^ 2 + (α₁ / 3) * x ^ 3 + (α₂ / 4) * x ^ 4 := rfl

/-- The derivative of `nonlinearMathieuPotential` is `nonlinearMathieuForce`. -/
theorem hasDerivAt_nonlinearMathieuPotential (α₁ α₂ x : ℝ) :
    HasDerivAt (nonlinearMathieuPotential α₁ α₂) (nonlinearMathieuForce α₁ α₂ x) x := by
  have h2 := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
  have h3 := (hasDerivAt_pow 3 x).const_mul (α₁ / 3)
  have h4 := (hasDerivAt_pow 4 x).const_mul (α₂ / 4)
  have htot : HasDerivAt (nonlinearMathieuPotential α₁ α₂) _ x := (h2.add h3).add h4
  refine htot.congr_deriv ?_
  simp only [nonlinearMathieuForce_apply]; push_cast; ring

theorem deriv_nonlinearMathieuPotential (α₁ α₂ x : ℝ) :
    deriv (nonlinearMathieuPotential α₁ α₂) x = nonlinearMathieuForce α₁ α₂ x :=
  (hasDerivAt_nonlinearMathieuPotential α₁ α₂ x).deriv

/-- First integral $I = \frac{1}{2}\left[(\dot{x}/\omega(t))^2 + x^2 + \frac{2\alpha_1}{3}x^3 +
\frac{\alpha_2}{2}x^4\right]$ (eq. 4.11 / `\label{x}`). -/
noncomputable def nonlinearMathieuFirstIntegral (ω : ℝ → ℝ) (α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t / ω t) ^ 2 + (x t) ^ 2 + (2 * α₁ / 3) * (x t) ^ 3 +
    (α₂ / 2) * (x t) ^ 4)

theorem nonlinearMathieuFirstIntegral_def (ω : ℝ → ℝ) (α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    nonlinearMathieuFirstIntegral ω α₁ α₂ x t =
      (1 / 2) * ((deriv x t / ω t) ^ 2 + (x t) ^ 2 + (2 * α₁ / 3) * (x t) ^ 3 +
        (α₂ / 2) * (x t) ^ 4) := rfl

@[simp] theorem nonlinearMathieuFirstIntegral_apply (ω : ℝ → ℝ) (α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    nonlinearMathieuFirstIntegral ω α₁ α₂ x t =
      (1 / 2) * ((deriv x t / ω t) ^ 2 + (x t) ^ 2 + (2 * α₁ / 3) * (x t) ^ 3 +
        (α₂ / 2) * (x t) ^ 4) := rfl

/-- Decomposition of `nonlinearMathieuFirstIntegral` into modulated kinetic energy plus
`nonlinearMathieuPotential`. -/
theorem nonlinearMathieuFirstIntegral_eq_kinetic_add_potential (ω : ℝ → ℝ) (α₁ α₂ : ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    nonlinearMathieuFirstIntegral ω α₁ α₂ x t =
      (1 / 2) * (deriv x t / ω t) ^ 2 + nonlinearMathieuPotential α₁ α₂ (x t) := by
  simp only [nonlinearMathieuFirstIntegral_apply, nonlinearMathieuPotential_apply]; ring

/-- General Bartuccelli–Gentile modulated nonlinear Mathieu residual
$\ddot{x} - \frac{\dot{\omega}(t)}{\omega(t)}\dot{x} + \omega(t)^2(x + \alpha_1 x^2 +
\alpha_2 x^3)$. -/
noncomputable def modulatedNonlinearMathieuResidual (ω : ℝ → ℝ) (α₁ α₂ : ℝ) (x : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  deriv (deriv x) t - (deriv ω t / ω t) * deriv x t +
    (ω t) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t)

theorem modulatedNonlinearMathieuResidual_def (ω : ℝ → ℝ) (α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    modulatedNonlinearMathieuResidual ω α₁ α₂ x t =
      deriv (deriv x) t - (deriv ω t / ω t) * deriv x t +
        (ω t) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t) := rfl

@[simp] theorem modulatedNonlinearMathieuResidual_apply (ω : ℝ → ℝ) (α₁ α₂ : ℝ) (x : ℝ → ℝ)
    (t : ℝ) :
    modulatedNonlinearMathieuResidual ω α₁ α₂ x t =
      deriv (deriv x) t - (deriv ω t / ω t) * deriv x t +
        (ω t) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t) := rfl

/-- Time derivative of `nonlinearMathieuFirstIntegral` for any differentiable $\omega(t) \neq 0$. -/
theorem hasDerivAt_nonlinearMathieuFirstIntegral {ω : ℝ → ℝ} (α₁ α₂ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hω_ne : ω t ≠ 0) (hω : HasDerivAt ω (deriv ω t) t)
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    HasDerivAt (nonlinearMathieuFirstIntegral ω α₁ α₂ x)
      ((deriv x t / (ω t) ^ 2) * modulatedNonlinearMathieuResidual ω α₁ α₂ x t) t := by
  have hkin := (hasDerivAt_sq_fn (hx2.div hω hω_ne)).const_mul (1 / 2 : ℝ)
  have hpot : HasDerivAt (fun s ↦ nonlinearMathieuPotential α₁ α₂ (x s))
      (nonlinearMathieuForce α₁ α₂ (x t) * deriv x t) t :=
    (hasDerivAt_nonlinearMathieuPotential α₁ α₂ (x t)).comp t hx1
  have hfun : nonlinearMathieuFirstIntegral ω α₁ α₂ x =
      fun s ↦ (1 / 2) * (deriv x s / ω s) ^ 2 + nonlinearMathieuPotential α₁ α₂ (x s) := by
    ext s; exact nonlinearMathieuFirstIntegral_eq_kinetic_add_potential ω α₁ α₂ x s
  rw [hfun]
  refine (hkin.add hpot).congr_deriv ?_
  rw [modulatedNonlinearMathieuResidual_apply, Pi.div_apply]; field_simp [hω_ne]

/-- Conservation of `nonlinearMathieuFirstIntegral` along solutions of
`modulatedNonlinearMathieuResidual ω α₁ α₂ x t = 0`. -/
theorem hasDerivAt_nonlinearMathieuFirstIntegral_of_solution {ω : ℝ → ℝ} (α₁ α₂ : ℝ)
    {x : ℝ → ℝ} {t : ℝ}
    (hω_ne : ω t ≠ 0) (hω : HasDerivAt ω (deriv ω t) t)
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : modulatedNonlinearMathieuResidual ω α₁ α₂ x t = 0) :
    HasDerivAt (nonlinearMathieuFirstIntegral ω α₁ α₂ x) 0 t := by
  have h := hasDerivAt_nonlinearMathieuFirstIntegral α₁ α₂ hω_ne hω hx1 hx2
  rw [hsol, mul_zero] at h; exact h

theorem deriv_nonlinearMathieuFirstIntegral_of_solution {ω : ℝ → ℝ} (α₁ α₂ : ℝ)
    {x : ℝ → ℝ} {t : ℝ}
    (hω_ne : ω t ≠ 0) (hω : HasDerivAt ω (deriv ω t) t)
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : modulatedNonlinearMathieuResidual ω α₁ α₂ x t = 0) :
    deriv (nonlinearMathieuFirstIntegral ω α₁ α₂ x) t = 0 :=
  (hasDerivAt_nonlinearMathieuFirstIntegral_of_solution α₁ α₂ hω_ne hω hx1 hx2 hsol).deriv

/-- First Mathieu modulation convention $\omega_1(t) = a + 2q\cos(2t)$ (Section 4.1, line 657). -/
noncomputable def mathieuModulation1 (a q t : ℝ) : ℝ :=
  a + 2 * q * Real.cos (2 * t)

theorem mathieuModulation1_def (a q t : ℝ) :
    mathieuModulation1 a q t = a + 2 * q * Real.cos (2 * t) := rfl

@[simp] theorem mathieuModulation1_apply (a q t : ℝ) :
    mathieuModulation1 a q t = a + 2 * q * Real.cos (2 * t) := rfl

/-- Second Mathieu modulation convention $\omega_2(t) = \sqrt{a + 2q\cos(2t)}$ (Section 4.1,
line 669). -/
noncomputable def mathieuModulation2 (a q t : ℝ) : ℝ :=
  Real.sqrt (a + 2 * q * Real.cos (2 * t))

theorem mathieuModulation2_def (a q t : ℝ) :
    mathieuModulation2 a q t = Real.sqrt (a + 2 * q * Real.cos (2 * t)) := rfl

@[simp] theorem mathieuModulation2_apply (a q t : ℝ) :
    mathieuModulation2 a q t = Real.sqrt (a + 2 * q * Real.cos (2 * t)) := rfl

private theorem abs_two_mul_lt {a q : ℝ} (hq : 2 * |q| < a) : |2 * q| < a := by
  rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Strict positivity $0 < a + 2q\cos(2t)$ when $2|q| < a$. -/
theorem mathieuModulation1_pos {a q : ℝ} (hq : 2 * |q| < a) (t : ℝ) :
    0 < mathieuModulation1 a q t := mathieuOmegaSq_pos (abs_two_mul_lt hq) 2 t

/-- Strict positivity $0 < \sqrt{a + 2q\cos(2t)}$ when $2|q| < a$. -/
theorem mathieuModulation2_pos {a q : ℝ} (hq : 2 * |q| < a) (t : ℝ) :
    0 < mathieuModulation2 a q t := mathieuOmega_pos (abs_two_mul_lt hq) 2 t

/-- Time derivative of $\omega_1(t) = a + 2q\cos(2t)$: $\dot{\omega}_1(t) = -4q\sin(2t)$. -/
theorem hasDerivAt_mathieuModulation1 (a q t : ℝ) :
    HasDerivAt (mathieuModulation1 a q) (-4 * q * Real.sin (2 * t)) t := by
  have h : HasDerivAt (mathieuModulation1 a q) (-2 * (2 * q) * Real.sin (2 * t)) t :=
    hasDerivAt_mathieuOmegaSq a (2 * q) 2 t
  exact h.congr_deriv (by ring)

/-- Logarithmic derivative $-\dot{\omega}_1(t)/\omega_1(t) =
\frac{4q\sin(2t)}{a + 2q\cos(2t)}$. -/
theorem neg_deriv_mathieuModulation1_div (a q t : ℝ) :
    -deriv (mathieuModulation1 a q) t / mathieuModulation1 a q t =
      (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) := by
  rw [(hasDerivAt_mathieuModulation1 a q t).deriv, mathieuModulation1_apply]; ring

theorem mathieuModulation1_sq (a q t : ℝ) :
    (mathieuModulation1 a q t) ^ 2 = (a + 2 * q * Real.cos (2 * t)) ^ 2 := rfl

/-- Logarithmic derivative $-\dot{\omega}_2(t)/\omega_2(t) =
\frac{2q\sin(2t)}{a + 2q\cos(2t)}$ when $2|q| < a$ (eq. 4.9 / `\label{nm2}`). -/
theorem neg_deriv_mathieuModulation2_div {a q : ℝ} (hq : 2 * |q| < a) (t : ℝ) :
    -deriv (mathieuModulation2 a q) t / mathieuModulation2 a q t =
      (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) := by
  have h := neg_deriv_mathieuOmega_div (abs_two_mul_lt hq) 2 t
  have hW_ne : a + 2 * q * Real.cos (2 * t) ≠ 0 := ne_of_gt (mathieuModulation1_pos hq t)
  change -deriv (mathieuOmega a (2 * q) 2) t / mathieuOmega a (2 * q) 2 t =
    (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t))
  rw [h]; field_simp [hW_ne]

/-- Square identity $\omega_2(t)^2 = a + 2q\cos(2t)$ when $2|q| < a$. -/
theorem mathieuModulation2_sq {a q : ℝ} (hq : 2 * |q| < a) (t : ℝ) :
    (mathieuModulation2 a q t) ^ 2 = a + 2 * q * Real.cos (2 * t) :=
  mathieuOmega_sq (abs_two_mul_lt hq) 2 t

/-- Time derivative of $\omega_2(t) = \sqrt{a + 2q\cos(2t)}$ when $2|q| < a$. -/
theorem hasDerivAt_mathieuModulation2 {a q : ℝ} (hq : 2 * |q| < a) (t : ℝ) :
    HasDerivAt (mathieuModulation2 a q)
      (-2 * (2 * q) * Real.sin (2 * t) / (2 * mathieuModulation2 a q t)) t :=
  hasDerivAt_mathieuOmega (abs_two_mul_lt hq) 2 t

/-- Consistent damped nonlinear Mathieu residual for the first modulation convention
$\omega_1(t) = a + 2q\cos(2t)$ (Section 4.1, line 657):
$\ddot{x} + \frac{4q\sin 2t}{a + 2q\cos 2t}\dot{x} + (a + 2q\cos 2t)^2 F(x)$. -/
noncomputable def dampedNonlinearMathieuResidual1 (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t)

theorem dampedNonlinearMathieuResidual1_def (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    dampedNonlinearMathieuResidual1 a q α₁ α₂ x t =
      deriv (deriv x) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t) := rfl

@[simp] theorem dampedNonlinearMathieuResidual1_apply (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    dampedNonlinearMathieuResidual1 a q α₁ α₂ x t =
      deriv (deriv x) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t) := rfl

/-- Consistent damped nonlinear Mathieu residual for the second modulation convention
$\omega_2(t) = \sqrt{a + 2q\cos(2t)}$ (Section 4.1, line 669):
$\ddot{x} + \frac{2q\sin 2t}{a + 2q\cos 2t}\dot{x} + (a + 2q\cos 2t) F(x)$. -/
noncomputable def dampedNonlinearMathieuResidual2 (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) * nonlinearMathieuForce α₁ α₂ (x t)

theorem dampedNonlinearMathieuResidual2_def (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    dampedNonlinearMathieuResidual2 a q α₁ α₂ x t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) * nonlinearMathieuForce α₁ α₂ (x t) := rfl

@[simp] theorem dampedNonlinearMathieuResidual2_apply (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    dampedNonlinearMathieuResidual2 a q α₁ α₂ x t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) * nonlinearMathieuForce α₁ α₂ (x t) := rfl

/-- Identification of `modulatedNonlinearMathieuResidual (mathieuModulation1 a q)` with
`dampedNonlinearMathieuResidual1 a q`. -/
theorem modulatedNonlinearMathieuResidual_modulation1 (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    modulatedNonlinearMathieuResidual (mathieuModulation1 a q) α₁ α₂ x t =
      dampedNonlinearMathieuResidual1 a q α₁ α₂ x t := by
  rw [modulatedNonlinearMathieuResidual_apply, dampedNonlinearMathieuResidual1_apply,
    mathieuModulation1_sq]
  have hlog := neg_deriv_mathieuModulation1_div a q t
  have hneg : -(deriv (mathieuModulation1 a q) t / mathieuModulation1 a q t) =
      (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) := by
    rw [← neg_div]; exact hlog
  rw [sub_eq_add_neg, ← neg_mul, hneg]

/-- Identification of `modulatedNonlinearMathieuResidual (mathieuModulation2 a q)` with
`dampedNonlinearMathieuResidual2 a q` when $2|q| < a$. -/
theorem modulatedNonlinearMathieuResidual_modulation2 {a q : ℝ} (hq : 2 * |q| < a)
    (α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    modulatedNonlinearMathieuResidual (mathieuModulation2 a q) α₁ α₂ x t =
      dampedNonlinearMathieuResidual2 a q α₁ α₂ x t := by
  rw [modulatedNonlinearMathieuResidual_apply, dampedNonlinearMathieuResidual2_apply,
    mathieuModulation2_sq hq t]
  have hlog := neg_deriv_mathieuModulation2_div hq t
  have hneg : -(deriv (mathieuModulation2 a q) t / mathieuModulation2 a q t) =
      (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) := by
    rw [← neg_div]; exact hlog
  rw [sub_eq_add_neg, ← neg_mul, hneg]

/-- Conservation of the quartic first integral Eq. (4.11) for the first modulation convention
$\omega_1(t) = a + 2q\cos(2t)$ along solutions of `dampedNonlinearMathieuResidual1`. -/
theorem hasDerivAt_nonlinearMathieuFirstIntegral_modulation1_of_solution {a q : ℝ}
    (hq : 2 * |q| < a) (α₁ α₂ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : dampedNonlinearMathieuResidual1 a q α₁ α₂ x t = 0) :
    HasDerivAt (nonlinearMathieuFirstIntegral (mathieuModulation1 a q) α₁ α₂ x) 0 t := by
  have hω_ne : mathieuModulation1 a q t ≠ 0 := ne_of_gt (mathieuModulation1_pos hq t)
  have hω : HasDerivAt (mathieuModulation1 a q) (deriv (mathieuModulation1 a q) t) t := by
    have hd := hasDerivAt_mathieuModulation1 a q t
    rwa [hd.deriv]
  have hsol' : modulatedNonlinearMathieuResidual (mathieuModulation1 a q) α₁ α₂ x t = 0 := by
    rwa [modulatedNonlinearMathieuResidual_modulation1]
  exact hasDerivAt_nonlinearMathieuFirstIntegral_of_solution α₁ α₂ hω_ne hω hx1 hx2 hsol'

theorem deriv_nonlinearMathieuFirstIntegral_modulation1_of_solution {a q : ℝ}
    (hq : 2 * |q| < a) (α₁ α₂ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : dampedNonlinearMathieuResidual1 a q α₁ α₂ x t = 0) :
    deriv (nonlinearMathieuFirstIntegral (mathieuModulation1 a q) α₁ α₂ x) t = 0 :=
  (hasDerivAt_nonlinearMathieuFirstIntegral_modulation1_of_solution
    hq α₁ α₂ hx1 hx2 hsol).deriv

/-- Conservation of the quartic first integral Eq. (4.11) for the second modulation convention
$\omega_2(t) = \sqrt{a + 2q\cos(2t)}$ along solutions of `dampedNonlinearMathieuResidual2`. -/
theorem hasDerivAt_nonlinearMathieuFirstIntegral_modulation2_of_solution {a q : ℝ}
    (hq : 2 * |q| < a) (α₁ α₂ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : dampedNonlinearMathieuResidual2 a q α₁ α₂ x t = 0) :
    HasDerivAt (nonlinearMathieuFirstIntegral (mathieuModulation2 a q) α₁ α₂ x) 0 t := by
  have hω_ne : mathieuModulation2 a q t ≠ 0 := ne_of_gt (mathieuModulation2_pos hq t)
  have hω : HasDerivAt (mathieuModulation2 a q) (deriv (mathieuModulation2 a q) t) t := by
    have hd := hasDerivAt_mathieuModulation2 hq t
    rwa [hd.deriv]
  have hsol' : modulatedNonlinearMathieuResidual (mathieuModulation2 a q) α₁ α₂ x t = 0 := by
    rwa [modulatedNonlinearMathieuResidual_modulation2 hq]
  exact hasDerivAt_nonlinearMathieuFirstIntegral_of_solution α₁ α₂ hω_ne hω hx1 hx2 hsol'

theorem deriv_nonlinearMathieuFirstIntegral_modulation2_of_solution {a q : ℝ}
    (hq : 2 * |q| < a) (α₁ α₂ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hsol : dampedNonlinearMathieuResidual2 a q α₁ α₂ x t = 0) :
    deriv (nonlinearMathieuFirstIntegral (mathieuModulation2 a q) α₁ α₂ x) t = 0 :=
  (hasDerivAt_nonlinearMathieuFirstIntegral_modulation2_of_solution
    hq α₁ α₂ hx1 hx2 hsol).deriv

/-- Paper's literal mixed damped nonlinear Mathieu residual in Eq. (4.9) (`\label{nm2}`,
`parametric_curl_force_v9.tex:650-652`), combining the $\frac{2q\sin 2t}{a + 2q\cos 2t}$ damping
with the $(a + 2q\cos 2t)^2$ restoring prefactor. -/
noncomputable def paperDampedNonlinearMathieuResidual (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t)

theorem paperDampedNonlinearMathieuResidual_def (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    paperDampedNonlinearMathieuResidual a q α₁ α₂ x t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t) := rfl

@[simp] theorem paperDampedNonlinearMathieuResidual_apply (a q α₁ α₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    paperDampedNonlinearMathieuResidual a q α₁ α₂ x t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * nonlinearMathieuForce α₁ α₂ (x t) := rfl

private noncomputable def quadTaylorMM (t₀ c₀ c₁ c₂ s : ℝ) : ℝ :=
  c₀ + c₁ * (s - t₀) + (c₂ / 2) * (s - t₀) ^ 2

private theorem quadTaylorMM_self (t₀ c₀ c₁ c₂ : ℝ) :
    quadTaylorMM t₀ c₀ c₁ c₂ t₀ = c₀ := by
  simp [quadTaylorMM]

private theorem hasDerivAt_quadTaylorMM (t₀ c₀ c₁ c₂ s : ℝ) :
    HasDerivAt (quadTaylorMM t₀ c₀ c₁ c₂) (c₁ + c₂ * (s - t₀)) s := by
  have hs : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
  have hlin : HasDerivAt (fun u : ℝ ↦ c₀ + c₁ * (u - t₀)) c₁ s :=
    ((hs.const_mul c₁).const_add c₀).congr_deriv (by ring)
  have hsq : HasDerivAt (fun u : ℝ ↦ (c₂ / 2) * (u - t₀) ^ 2) (c₂ * (s - t₀)) s :=
    ((hasDerivAt_sq_fn hs).const_mul (c₂ / 2)).congr_deriv (by ring)
  exact hlin.add hsq

private theorem deriv_quadTaylorMM_self (t₀ c₀ c₁ c₂ : ℝ) :
    deriv (quadTaylorMM t₀ c₀ c₁ c₂) t₀ = c₁ := by
  simpa using (hasDerivAt_quadTaylorMM t₀ c₀ c₁ c₂ t₀).deriv

private theorem hasDerivAt_deriv_quadTaylorMM (t₀ c₀ c₁ c₂ : ℝ) :
    HasDerivAt (deriv (quadTaylorMM t₀ c₀ c₁ c₂)) c₂ t₀ := by
  have heq : deriv (quadTaylorMM t₀ c₀ c₁ c₂) = fun s ↦ c₁ + c₂ * (s - t₀) := by
    ext s; exact (hasDerivAt_quadTaylorMM t₀ c₀ c₁ c₂ s).deriv
  rw [heq]
  have hs : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  exact ((hs.const_mul c₂).const_add c₁).congr_deriv (by ring)

private theorem deriv_deriv_quadTaylorMM_self (t₀ c₀ c₁ c₂ : ℝ) :
    deriv (deriv (quadTaylorMM t₀ c₀ c₁ c₂)) t₀ = c₂ :=
  (hasDerivAt_deriv_quadTaylorMM t₀ c₀ c₁ c₂).deriv

/-- Counterexample to pairing literal Eq. (4.9) (`paperDampedNonlinearMathieuResidual`) with
Eq. (4.11) (`nonlinearMathieuFirstIntegral`) in `parametric_curl_force_v9.tex:650-670`: for
$a = 2$, $q = 1/2$ ($2|q| < a$), $\alpha_1 = \alpha_2 = 0$, and $t = \pi/4$, there exists a
smooth trajectory solving literal Eq. (4.9) at $t$ for which the quartic first integral Eq. (4.11)
has nonzero time derivative at $t$ under **both** $\omega_1(t) = a + 2q\cos(2t)$ and
$\omega_2(t) = \sqrt{a + 2q\cos(2t)}$. -/
theorem paperDampedNonlinearMathieu_eq_4_9_counterexample :
    ∃ (a q α₁ α₂ t : ℝ) (x : ℝ → ℝ),
      2 * |q| < a ∧
      HasDerivAt x (deriv x t) t ∧ HasDerivAt (deriv x) (deriv (deriv x) t) t ∧
      paperDampedNonlinearMathieuResidual a q α₁ α₂ x t = 0 ∧
      deriv (nonlinearMathieuFirstIntegral (mathieuModulation1 a q) α₁ α₂ x) t ≠ 0 ∧
      deriv (nonlinearMathieuFirstIntegral (mathieuModulation2 a q) α₁ α₂ x) t ≠ 0 := by
  set t₀ : ℝ := Real.pi / 4
  set x : ℝ → ℝ := quadTaylorMM t₀ 1 1 (-(9 / 2))
  have hq : 2 * |(1 / 2 : ℝ)| < 2 := by norm_num
  have h2t : 2 * t₀ = Real.pi / 2 := by dsimp [t₀]; ring
  have hsin : Real.sin (2 * t₀) = 1 := by rw [h2t, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * t₀) = 0 := by rw [h2t, Real.cos_pi_div_two]
  have hx0 : x t₀ = 1 := quadTaylorMM_self t₀ 1 1 (-(9 / 2))
  have hdx0 : deriv x t₀ = 1 := deriv_quadTaylorMM_self t₀ 1 1 (-(9 / 2))
  have hddx0 : deriv (deriv x) t₀ = -(9 / 2) := deriv_deriv_quadTaylorMM_self t₀ 1 1 (-(9 / 2))
  have hx1 : HasDerivAt x (deriv x t₀) t₀ := by
    rw [hdx0]; simpa using hasDerivAt_quadTaylorMM t₀ 1 1 (-(9 / 2)) t₀
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t₀) t₀ := by
    rw [hddx0]; exact hasDerivAt_deriv_quadTaylorMM t₀ 1 1 (-(9 / 2))
  refine ⟨2, 1 / 2, 0, 0, t₀, x, hq, hx1, hx2, ?_, ?_, ?_⟩
  · rw [paperDampedNonlinearMathieuResidual_apply, nonlinearMathieuForce_apply,
      hddx0, hdx0, hx0, hsin, hcos]
    norm_num
  · have hω1_ne : mathieuModulation1 2 (1 / 2) t₀ ≠ 0 := ne_of_gt (mathieuModulation1_pos hq t₀)
    have hω1 : HasDerivAt (mathieuModulation1 2 (1 / 2))
        (deriv (mathieuModulation1 2 (1 / 2)) t₀) t₀ := by
      have hd := hasDerivAt_mathieuModulation1 2 (1 / 2) t₀
      rwa [hd.deriv]
    rw [(hasDerivAt_nonlinearMathieuFirstIntegral 0 0 hω1_ne hω1 hx1 hx2).deriv]
    rw [modulatedNonlinearMathieuResidual_modulation1, dampedNonlinearMathieuResidual1_apply,
      nonlinearMathieuForce_apply, mathieuModulation1_apply,
      hddx0, hdx0, hx0, hsin, hcos]
    norm_num
  · have hω2_ne : mathieuModulation2 2 (1 / 2) t₀ ≠ 0 := ne_of_gt (mathieuModulation2_pos hq t₀)
    have hω2 : HasDerivAt (mathieuModulation2 2 (1 / 2))
        (deriv (mathieuModulation2 2 (1 / 2)) t₀) t₀ := by
      have hd := hasDerivAt_mathieuModulation2 hq t₀
      rwa [hd.deriv]
    rw [(hasDerivAt_nonlinearMathieuFirstIntegral 0 0 hω2_ne hω2 hx1 hx2).deriv]
    rw [modulatedNonlinearMathieuResidual_modulation2 hq, dampedNonlinearMathieuResidual2_apply,
      nonlinearMathieuForce_apply, mathieuModulation2_sq hq t₀,
      hddx0, hdx0, hx0, hsin, hcos]
    norm_num

end Papers.arxiv_2104_06319
