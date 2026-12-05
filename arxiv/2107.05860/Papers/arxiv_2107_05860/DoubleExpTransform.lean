module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2107_05860.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Double-Exponential Transformation, Strip Envelopes, and Shared Parameters

This module formalizes the double-exponential (DE) substitution, transformed scalar resolvent
integrand, horizontal-strip modulus identities, auxiliary envelope bounds, and shared quadrature
parameters from Sections 4.0–4.3 of Lidia Aceto and Paolo Novati, *"Exponentially convergent
trapezoidal rules to approximate fractional powers of operators"* (`arXiv:2107.05860v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_05860.deTransform`, `Papers.arxiv_2107_05860.deScaledTransform`,
  `Papers.arxiv_2107_05860.deIntegrand`, `Papers.arxiv_2107_05860.deIntegrandComplex`:
  DE map $\psi_{DE}$, scaled substitution, real/complex integrands, and integral formula.
* `Papers.arxiv_2107_05860.norm_cosh_add_mul_I`, `norm_cosh_add_mul_I_le`,
  `norm_exp_alpha_pi_sinh_add_mul_I`, `deEnvelopeG`, `deSplitPoint`, `deEnvelopeG_le_piecewise`:
  strip modulus identities and piecewise exponential envelope bounds.
* `Papers.arxiv_2107_05860.deXi`, `deMu`, `deStepSize`, `deConstK`, `complexArsinh`,
  `dePrincipalPole`, `deStripWidth`, `deErrorFactor`: shared DE quadrature parameters and pole.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_05860

open MeasureTheory Filter Set Quadrature
open scoped Topology

/-! ### Double-exponential transformation and transformed integrand -/

/-- Double-exponential coordinate map $\psi_{DE}(x) = \exp\!\left(\frac{\pi}{2}\sinh x\right)$. -/
noncomputable def deTransform (x : ℝ) : ℝ := Real.exp (Real.pi / 2 * Real.sinh x)
theorem deTransform_def : deTransform = fun x ↦ Real.exp (Real.pi / 2 * Real.sinh x) := by rfl
@[simp, grind =] theorem deTransform_apply (x : ℝ) :
    deTransform x = Real.exp (Real.pi / 2 * Real.sinh x) := by rfl

/-- Scaled double-exponential substitution $t = \tau^{-1/2}\psi_{DE}(x)$. -/
noncomputable def deScaledTransform (τ x : ℝ) : ℝ := τ ^ (-(1 / 2 : ℝ)) * deTransform x
theorem deScaledTransform_def (τ : ℝ) :
    deScaledTransform τ = fun x ↦ τ ^ (-(1 / 2 : ℝ)) * deTransform x := by rfl
@[simp, grind =] theorem deScaledTransform_apply (τ x : ℝ) :
    deScaledTransform τ x = τ ^ (-(1 / 2 : ℝ)) * deTransform x := by rfl

/-- `deTransform x` is strictly positive for every $x \in \mathbb{R}$. -/
theorem deTransform_pos (x : ℝ) : 0 < deTransform x := Real.exp_pos _

/-- Exact derivative of `deTransform` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_deTransform (x : ℝ) :
    HasDerivAt deTransform (Real.pi / 2 * Real.cosh x * deTransform x) x := by
  rw [deTransform_def]
  convert ((Real.hasDerivAt_sinh x).const_mul (Real.pi / 2)).exp using 1; dsimp only; ring

/-- `deTransform` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_deTransform : Differentiable ℝ deTransform :=
  fun x ↦ (hasDerivAt_deTransform x).differentiableAt

/-- Explicit derivative formula $\psi_{DE}'(x) = \frac{\pi}{2}\cosh x\,\psi_{DE}(x)$. -/
theorem deriv_deTransform (x : ℝ) :
    deriv deTransform x = Real.pi / 2 * Real.cosh x * deTransform x :=
  (hasDerivAt_deTransform x).deriv

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  rw [funext Real.sinh_eq]
  exact (Filter.Tendsto.atTop_add Real.tendsto_exp_atTop
    Real.tendsto_exp_neg_atTop_nhds_zero.neg).atTop_div_const (by norm_num : (0 : ℝ) < 2)

private lemma tendsto_sinh_atBot : Tendsto Real.sinh atBot atBot := by
  have h : Real.sinh = fun x ↦ -Real.sinh (-x) := funext fun x ↦ by simp [Real.sinh_neg]
  exact h ▸ Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_sinh_atTop.comp Filter.tendsto_neg_atBot_atTop)

/-- `deScaledTransform τ x` is strictly positive for $\tau > 0$ and $x \in \mathbb{R}$. -/
theorem deScaledTransform_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : 0 < deScaledTransform τ x :=
  mul_pos (Real.rpow_pos_of_pos hτ _) (deTransform_pos x)

/-- Substitution square identity $\tau (\tau^{-1/2}\psi_{DE}(x))^2 = \exp(\pi\sinh x)$. -/
theorem mul_sq_deScaledTransform {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    τ * deScaledTransform τ x ^ 2 = Real.exp (Real.pi * Real.sinh x) := by
  rw [deScaledTransform_apply, deTransform_apply, mul_pow, ← Real.rpow_natCast (τ ^ _),
    ← Real.rpow_mul hτ.le, ← Real.exp_nat_mul, ← mul_assoc,
    show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    mul_inv_cancel₀ hτ.ne', one_mul]
  congr 1; push_cast; ring

/-- Exact derivative of `deScaledTransform τ` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_deScaledTransform (τ x : ℝ) :
    HasDerivAt (deScaledTransform τ)
      (τ ^ (-(1 / 2 : ℝ)) * (Real.pi / 2 * Real.cosh x * deTransform x)) x :=
  (hasDerivAt_deTransform x).const_mul (τ ^ (-(1 / 2 : ℝ)))

/-- `deScaledTransform τ` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_deScaledTransform (τ : ℝ) : Differentiable ℝ (deScaledTransform τ) :=
  fun x ↦ (hasDerivAt_deScaledTransform τ x).differentiableAt

/-- Explicit derivative formula for `deScaledTransform τ`. -/
theorem deriv_deScaledTransform (τ x : ℝ) :
    deriv (deScaledTransform τ) x =
      τ ^ (-(1 / 2 : ℝ)) * (Real.pi / 2 * Real.cosh x * deTransform x) :=
  (hasDerivAt_deScaledTransform τ x).deriv

/-- For $\tau > 0$, `deScaledTransform τ` has strictly positive derivative on $\mathbb{R}$. -/
theorem deriv_deScaledTransform_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    0 < deriv (deScaledTransform τ) x := by
  rw [deriv_deScaledTransform]
  exact mul_pos (Real.rpow_pos_of_pos hτ _)
    (mul_pos (mul_pos (by positivity) (Real.cosh_pos x)) (deTransform_pos x))

/-- As $x \to -\infty$, `deScaledTransform τ x` tends to $0$. -/
theorem tendsto_deScaledTransform_atBot (τ : ℝ) :
    Tendsto (deScaledTransform τ) atBot (𝓝 0) := by
  rw [deScaledTransform_def, deTransform_def]
  simpa using (Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atBot (by positivity) tendsto_sinh_atBot)).const_mul
    (τ ^ (-(1 / 2 : ℝ)))

/-- For $\tau > 0$, `deScaledTransform τ x` tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_deScaledTransform_atTop {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (deScaledTransform τ) atTop atTop := by
  rw [deScaledTransform_def, deTransform_def]
  exact Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hτ _)
    (Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_sinh_atTop))

/-- Double-exponential transformed scalar resolvent integrand $g_{\lambda,\psi_{DE}}(x)$. -/
noncomputable def deIntegrand (α lam τ x : ℝ) : ℝ :=
  Real.pi / 2 * τ ^ (1 - α) *
    (Real.exp (α * Real.pi * Real.sinh x) / (τ + lam * Real.exp (Real.pi * Real.sinh x))) *
    Real.cosh x
theorem deIntegrand_def (α lam τ : ℝ) :
    deIntegrand α lam τ = fun x ↦ Real.pi / 2 * τ ^ (1 - α) *
      (Real.exp (α * Real.pi * Real.sinh x) / (τ + lam * Real.exp (Real.pi * Real.sinh x))) *
      Real.cosh x := by rfl
@[simp, grind =] theorem deIntegrand_apply (α lam τ x : ℝ) :
    deIntegrand α lam τ x = Real.pi / 2 * τ ^ (1 - α) *
      (Real.exp (α * Real.pi * Real.sinh x) / (τ + lam * Real.exp (Real.pi * Real.sinh x))) *
      Real.cosh x := by rfl

/-- `deIntegrand α lam τ x` is strictly positive for $\lambda, \tau > 0$. -/
theorem deIntegrand_pos {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    0 < deIntegrand α lam τ x := by
  rw [deIntegrand_apply]
  have := Real.rpow_pos_of_pos hτ (1 - α); have := Real.cosh_pos x; positivity

/-- Reflection symmetry of `deIntegrand` under $x \mapsto -x$. -/
theorem deIntegrand_neg {α lam τ : ℝ} (hlam : 0 < lam) (x : ℝ) :
    deIntegrand α lam τ (-x) =
      τ ^ (1 - α) * lam ^ (-α) * deIntegrand (1 - α) τ lam x := by
  rw [deIntegrand_apply, deIntegrand_apply, Real.sinh_neg, Real.cosh_neg]
  have hlam_pow : lam ^ (-α) * lam ^ (1 - (1 - α)) = 1 := by rw [← Real.rpow_add hlam]; simp
  have hexp_ne : Real.exp (Real.pi * Real.sinh x) ≠ 0 := (Real.exp_pos _).ne'
  have hnum : Real.exp (α * Real.pi * -Real.sinh x) * Real.exp (Real.pi * Real.sinh x) =
      Real.exp ((1 - α) * Real.pi * Real.sinh x) := by rw [← Real.exp_add]; congr 1; ring
  have hden : (τ + lam * Real.exp (Real.pi * -Real.sinh x)) * Real.exp (Real.pi * Real.sinh x) =
      lam + τ * Real.exp (Real.pi * Real.sinh x) := by
    rw [add_mul, mul_assoc, ← Real.exp_add,
      show Real.pi * -Real.sinh x + Real.pi * Real.sinh x = 0 by ring, Real.exp_zero]; ring
  rw [← mul_div_mul_right (Real.exp (α * Real.pi * -Real.sinh x)) _ hexp_ne, hnum, hden]
  linear_combination
    -(Real.pi / 2 * τ ^ (1 - α) *
      (Real.exp ((1 - α) * Real.pi * Real.sinh x) /
        (lam + τ * Real.exp (Real.pi * Real.sinh x))) * Real.cosh x) * hlam_pow

/-- Exact change-of-variable identity pulling back `scalarResolventIntegrand` along
`deScaledTransform τ`. -/
theorem transformedIntegrand_deScaledTransform {α lam τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    transformedIntegrand (scalarResolventIntegrand α lam) (deScaledTransform τ) x =
      deIntegrand α lam τ x := by
  rw [transformedIntegrand_apply, scalarResolventIntegrand_apply, deriv_deScaledTransform,
    deIntegrand_apply]
  have hψ_pos : 0 < deScaledTransform τ x := deScaledTransform_pos hτ x
  have h1 : deScaledTransform τ x ^ (2 * α - 1) * (τ ^ (-(1 / 2 : ℝ)) * deTransform x) =
      τ ^ (-α) * Real.exp (α * Real.pi * Real.sinh x) := by
    rw [← deScaledTransform_apply, ← Real.rpow_add_one hψ_pos.ne',
      show 2 * α - 1 + 1 = 2 * α by ring, deScaledTransform_apply, deTransform_apply,
      Real.mul_rpow (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul hτ.le, ← Real.exp_mul]
    congr 1 <;> (congr 1; ring)
  have h3 : 1 + deScaledTransform τ x ^ 2 * lam =
      τ⁻¹ * (τ + lam * Real.exp (Real.pi * Real.sinh x)) := by
    rw [show deScaledTransform τ x ^ 2 = τ⁻¹ * Real.exp (Real.pi * Real.sinh x) by
      rw [← mul_sq_deScaledTransform hτ x, inv_mul_cancel_left₀ hτ.ne'],
      mul_add, inv_mul_cancel₀ hτ.ne']; ring
  have h4 : τ ^ (-α) * τ = τ ^ (1 - α) := by rw [← Real.rpow_add_one hτ.ne']; congr 1; ring
  calc deScaledTransform τ x ^ (2 * α - 1) * (1 + deScaledTransform τ x ^ 2 * lam)⁻¹ *
        (τ ^ (-(1 / 2 : ℝ)) * (Real.pi / 2 * Real.cosh x * deTransform x))
      = Real.pi / 2 * (deScaledTransform τ x ^ (2 * α - 1) *
          (τ ^ (-(1 / 2 : ℝ)) * deTransform x)) *
          (1 + deScaledTransform τ x ^ 2 * lam)⁻¹ * Real.cosh x := by ring
    _ = Real.pi / 2 * τ ^ (1 - α) *
          (Real.exp (α * Real.pi * Real.sinh x) /
            (τ + lam * Real.exp (Real.pi * Real.sinh x))) * Real.cosh x := by
          rw [h1, h3, mul_inv, inv_inv, div_eq_mul_inv, ← h4]; ring

/-- Second algebraic form of `deIntegrand` factoring out $\lambda^{-\alpha}$. -/
theorem deIntegrand_eq_lam_rpow {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    deIntegrand α lam τ x =
      Real.pi / 2 * lam ^ (-α) *
        ((lam / τ * Real.exp (Real.pi * Real.sinh x)) ^ α /
          (1 + lam / τ * Real.exp (Real.pi * Real.sinh x))) *
        Real.cosh x := by
  rw [deIntegrand_apply]
  have hdiv_pos : 0 < lam / τ := div_pos hlam hτ
  have hnum : lam ^ (-α) * (lam / τ * Real.exp (Real.pi * Real.sinh x)) ^ α =
      τ ^ (-α) * Real.exp (α * Real.pi * Real.sinh x) := by
    rw [Real.mul_rpow hdiv_pos.le (Real.exp_pos _).le, Real.div_rpow hlam.le hτ.le,
      ← Real.exp_mul, div_eq_mul_inv (lam ^ α) (τ ^ α), ← Real.rpow_neg hτ.le,
      show Real.pi * Real.sinh x * α = α * Real.pi * Real.sinh x by ring]
    have hlam_cancel : lam ^ (-α) * lam ^ α = 1 := by rw [← Real.rpow_add hlam]; simp
    linear_combination τ ^ (-α) * Real.exp (α * Real.pi * Real.sinh x) * hlam_cancel
  have hden : 1 + lam / τ * Real.exp (Real.pi * Real.sinh x) =
      (τ + lam * Real.exp (Real.pi * Real.sinh x)) / τ := by field_simp [hτ.ne']
  have hτ_pow : τ ^ (-α) * τ = τ ^ (1 - α) := by rw [← Real.rpow_add_one hτ.ne']; congr 1; ring
  rw [hden, ← hτ_pow]
  calc Real.pi / 2 * (τ ^ (-α) * τ) *
        (Real.exp (α * Real.pi * Real.sinh x) /
          (τ + lam * Real.exp (Real.pi * Real.sinh x))) * Real.cosh x
      = Real.pi / 2 * ((τ ^ (-α) * Real.exp (α * Real.pi * Real.sinh x)) /
          ((τ + lam * Real.exp (Real.pi * Real.sinh x)) / τ)) * Real.cosh x := by
          field_simp [hτ.ne']
    _ = _ := by rw [← hnum]; ring

/-- Exact integral representation $\frac{2\sin(\alpha\pi)}{\pi}
\int_{\mathbb{R}} g_{\lambda,\psi_{DE}}(x)\,\mathrm{d}x = \lambda^{-\alpha}$. -/
theorem integral_deIntegrand {α lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hτ : 0 < τ) :
    (2 * Real.sin (α * Real.pi) / Real.pi) * (∫ x : ℝ, deIntegrand α lam τ x) = lam ^ (-α) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall
      fun x ↦ (transformedIntegrand_deScaledTransform hτ x).symm),
    integral_transformedIntegrand_Ioi (differentiable_deScaledTransform τ)
      (deriv_deScaledTransform_pos hτ) (tendsto_deScaledTransform_atBot τ)
      (tendsto_deScaledTransform_atTop hτ)]
  exact integral_scalarResolventIntegrand hα0 hα1 hlam

/-- Scalar fractional-power error identity for `deIntegrand`. -/
theorem scalarFracError_deIntegrand {α lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hτ : 0 < τ) (M N : ℕ) (h : ℝ) :
    scalarFracError α M N h (deIntegrand α lam τ) lam =
      (2 * Real.sin (α * Real.pi) / Real.pi) * quadError M N h (deIntegrand α lam τ) :=
  scalarFracError_eq_mul_quadError hα0 hα1 M N h (integral_deIntegrand hα0 hα1 hlam hτ)

/-- Complex meromorphic extension of the DE-transformed integrand $g_{\lambda,\psi_{DE}}(z)$. -/
noncomputable def deIntegrandComplex (α lam τ : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi / 2 * τ ^ (1 - α) : ℝ) : ℂ) *
    Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.sinh z) *
    ((τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z))⁻¹ * Complex.cosh z
theorem deIntegrandComplex_def (α lam τ : ℝ) :
    deIntegrandComplex α lam τ = fun z ↦ ((Real.pi / 2 * τ ^ (1 - α) : ℝ) : ℂ) *
      Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.sinh z) *
      ((τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z))⁻¹ *
      Complex.cosh z := by rfl
@[simp, grind =] theorem deIntegrandComplex_apply (α lam τ : ℝ) (z : ℂ) :
    deIntegrandComplex α lam τ z = ((Real.pi / 2 * τ ^ (1 - α) : ℝ) : ℂ) *
      Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.sinh z) *
      ((τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z))⁻¹ *
      Complex.cosh z := by rfl

/-- On the real axis, `deIntegrandComplex` agrees with `deIntegrand` coerced to $\mathbb{C}$. -/
theorem deIntegrandComplex_ofReal (α lam τ x : ℝ) :
    deIntegrandComplex α lam τ (x : ℂ) = (deIntegrand α lam τ x : ℂ) := by
  rw [deIntegrandComplex_apply, deIntegrand_apply, div_eq_mul_inv]
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_add, ← Complex.ofReal_inv]
  ring

/-- On the real axis, the real part of `deIntegrandComplex` equals `deIntegrand`. -/
theorem deIntegrandComplex_ofReal_re (α lam τ x : ℝ) :
    (deIntegrandComplex α lam τ (x : ℂ)).re = deIntegrand α lam τ x := by
  rw [deIntegrandComplex_ofReal, Complex.ofReal_re]

/-! ### Strip modulus identities and auxiliary envelope -/

/-- Real part of `Complex.sinh z`. -/
theorem complex_sinh_re (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

/-- Imaginary part of `Complex.sinh z`. -/
theorem complex_sinh_im (z : ℂ) :
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

/-- Exact modulus identity $|\cosh(x + i\eta)| = \sqrt{\cosh^2 x - \sin^2 \eta}$. -/
theorem norm_cosh_add_mul_I (x η : ℝ) :
    ‖Complex.cosh ((x : ℂ) + (η : ℂ) * Complex.I)‖ =
      Real.sqrt (Real.cosh x ^ 2 - Real.sin η ^ 2) := by
  have hcosh : Complex.cosh ((x : ℂ) + (η : ℂ) * Complex.I) =
      ((Real.cosh x * Real.cos η : ℝ) : ℂ) +
        ((Real.sinh x * Real.sin η : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]; push_cast; ring
  rw [hcosh, Complex.norm_def, Complex.normSq_add_mul_I]
  congr 1; nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.sin_sq_add_cos_sq η]

/-- Pointwise strip bound $|\cosh(x + i\eta)| \le \cosh x$. -/
theorem norm_cosh_add_mul_I_le (x η : ℝ) :
    ‖Complex.cosh ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ Real.cosh x :=
  (norm_cosh_add_mul_I x η).trans_le <|
    (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq (Real.cosh_pos x).le)

/-- Modulus identity $|\exp(\alpha\pi\sinh(x + i\eta))| = \exp(\alpha\pi\sinh x\cos\eta)$. -/
theorem norm_exp_alpha_pi_sinh_add_mul_I (α x η : ℝ) :
    ‖Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖ =
      Real.exp (α * Real.pi * Real.sinh x * Real.cos η) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul, complex_sinh_re]; simp [mul_assoc]

/-- Auxiliary strip envelope $G_\alpha(x, \eta)$. -/
noncomputable def deEnvelopeG (α lam τ x η : ℝ) : ℝ :=
  (lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η)) ^ α /
    (1 + lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η))
theorem deEnvelopeG_def (α lam τ : ℝ) :
    deEnvelopeG α lam τ = fun x η ↦
      (lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η)) ^ α /
        (1 + lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η)) := by rfl
@[simp, grind =] theorem deEnvelopeG_apply (α lam τ x η : ℝ) :
    deEnvelopeG α lam τ x η =
      (lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η)) ^ α /
        (1 + lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η)) := by rfl

/-- Envelope transition point $x^* = \mathrm{arsinh}(\ln(\tau/\lambda) / (\pi\cos\eta))$. -/
noncomputable def deSplitPoint (lam τ η : ℝ) : ℝ :=
  Real.arsinh (Real.log (τ / lam) / (Real.pi * Real.cos η))
theorem deSplitPoint_def (lam τ : ℝ) :
    deSplitPoint lam τ = fun η ↦ Real.arsinh (Real.log (τ / lam) / (Real.pi * Real.cos η)) := by
  rfl
@[simp, grind =] theorem deSplitPoint_apply (lam τ η : ℝ) :
    deSplitPoint lam τ η = Real.arsinh (Real.log (τ / lam) / (Real.pi * Real.cos η)) := by rfl

/-- Defining equation $\pi\sinh(x^*)\cos\eta = \ln(\tau/\lambda)$ when $|\eta| < \pi/2$. -/
theorem sinh_deSplitPoint_mul_cos {lam τ η : ℝ} (hη : |η| < Real.pi / 2) :
    Real.pi * Real.sinh (deSplitPoint lam τ η) * Real.cos η = Real.log (τ / lam) := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo (abs_lt.mp hη)
  rw [deSplitPoint_apply, Real.sinh_arsinh]; field_simp [Real.pi_ne_zero, hcos.ne']

/-- `deEnvelopeG α lam τ x η` is strictly positive for $\lambda, \tau > 0$. -/
theorem deEnvelopeG_pos {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (x η : ℝ) :
    0 < deEnvelopeG α lam τ x η := by
  rw [deEnvelopeG_apply]
  have hu : 0 < lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η) :=
    mul_pos (div_pos hlam hτ) (Real.exp_pos _)
  exact div_pos (Real.rpow_pos_of_pos hu α) (by linarith)

/-- Global left-tail upper bound on `deEnvelopeG`. -/
theorem deEnvelopeG_le_left {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (x η : ℝ) :
    deEnvelopeG α lam τ x η ≤
      (lam / τ) ^ α * Real.exp (α * Real.pi * Real.cos η * Real.sinh x) := by
  rw [deEnvelopeG_apply]
  have hdiv : 0 < lam / τ := div_pos hlam hτ
  have hu : 0 < lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η) :=
    mul_pos hdiv (Real.exp_pos _)
  rw [show (lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η)) ^ α =
      (lam / τ) ^ α * Real.exp (α * Real.pi * Real.cos η * Real.sinh x) by
    rw [Real.mul_rpow hdiv.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring]
  exact div_le_self (mul_nonneg (Real.rpow_nonneg hdiv.le _) (Real.exp_pos _).le) (by linarith)

/-- Global right-tail upper bound on `deEnvelopeG`. -/
theorem deEnvelopeG_le_right {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (x η : ℝ) :
    deEnvelopeG α lam τ x η ≤
      (lam / τ) ^ (α - 1) * Real.exp (-(1 - α) * Real.pi * Real.cos η * Real.sinh x) := by
  rw [deEnvelopeG_apply]
  set u := lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η)
  have hdiv : 0 < lam / τ := div_pos hlam hτ
  have hu : 0 < u := mul_pos hdiv (Real.exp_pos _)
  have hsplit : u ^ α = u ^ (α - 1) * u := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
  have hrhs : u ^ (α - 1) =
      (lam / τ) ^ (α - 1) * Real.exp (-(1 - α) * Real.pi * Real.cos η * Real.sinh x) := by
    dsimp [u]; rw [Real.mul_rpow hdiv.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  rw [hsplit, mul_div_assoc, hrhs]
  exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hdiv.le _) (Real.exp_pos _).le)
    ((div_le_one (by linarith)).mpr (by linarith))

/-- Piecewise envelope bound across $x^* = \mathrm{deSplitPoint}\,\lambda\,\tau\,\eta$. -/
theorem deEnvelopeG_le_piecewise {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (x η : ℝ) :
    deEnvelopeG α lam τ x η ≤
      if x ≤ deSplitPoint lam τ η then
        (lam / τ) ^ α * Real.exp (α * Real.pi * Real.cos η * Real.sinh x)
      else
        (lam / τ) ^ (α - 1) * Real.exp (-(1 - α) * Real.pi * Real.cos η * Real.sinh x) := by
  split_ifs
  · exact deEnvelopeG_le_left hlam hτ x η
  · exact deEnvelopeG_le_right hlam hτ x η

/-! ### Shared quadrature parameters and principal pole -/

/-- Strip prefactor $\xi(d) = \frac{2}{\cos d \cos\!\left(\frac{\pi}{2}\sin d\right)}$. -/
noncomputable def deXi (d : ℝ) : ℝ := 2 / (Real.cos d * Real.cos (Real.pi / 2 * Real.sin d))
theorem deXi_def : deXi = fun d ↦ 2 / (Real.cos d * Real.cos (Real.pi / 2 * Real.sin d)) := by rfl
@[simp, grind =] theorem deXi_apply (d : ℝ) :
    deXi d = 2 / (Real.cos d * Real.cos (Real.pi / 2 * Real.sin d)) := by rfl

/-- `deXi d` is strictly positive for $|d| < \pi / 2$. -/
theorem deXi_pos {d : ℝ} (hd : |d| < Real.pi / 2) : 0 < deXi d := by
  rw [deXi_apply]
  have hcos1 : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo (abs_lt.mp hd)
  have hsin_abs : |Real.sin d| = Real.sin |d| := by
    rcases le_total 0 d with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_lt.mp hd, Real.pi_pos]))]
    · rw [abs_of_nonpos h0, ← abs_neg (Real.sin d), ← Real.sin_neg]
      exact abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_lt.mp hd, Real.pi_pos]))
  have hsin_lt : |Real.sin d| < 1 := by
    rw [hsin_abs, ← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [abs_nonneg d, Real.pi_pos], hd.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hd
  have harg : |Real.pi / 2 * Real.sin d| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    exact mul_lt_of_lt_one_right (half_pos Real.pi_pos) hsin_lt
  exact div_pos two_pos (mul_pos hcos1 (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)))

/-- Exponent minimum parameter $\mu = \min(\alpha, 1 - \alpha)$. -/
noncomputable def deMu (α : ℝ) : ℝ := min α (1 - α)
theorem deMu_def : deMu = fun α ↦ min α (1 - α) := by rfl
@[simp, grind =] theorem deMu_apply (α : ℝ) : deMu α = min α (1 - α) := by rfl

/-- `deMu α` is strictly positive for $\alpha \in (0, 1)$. -/
theorem deMu_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < deMu α := lt_min hα0 (by linarith)

/-- Double-exponential trapezoidal step size $h = \frac{1}{n}\ln(4 d n / \mu)$. -/
noncomputable def deStepSize (d μ : ℝ) (n : ℕ) : ℝ := Real.log (4 * d * (n : ℝ) / μ) / (n : ℝ)
theorem deStepSize_def (d μ : ℝ) :
    deStepSize d μ = fun n : ℕ ↦ Real.log (4 * d * (n : ℝ) / μ) / (n : ℝ) := by rfl
@[simp, grind =] theorem deStepSize_apply (d μ : ℝ) (n : ℕ) :
    deStepSize d μ n = Real.log (4 * d * (n : ℝ) / μ) / (n : ℝ) := by rfl

/-- Scalar prefactor $K_\alpha$. -/
noncomputable def deConstK (α : ℝ) : ℝ :=
  1 / (α * (1 - α)) * (1 / (1 - Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1)))
theorem deConstK_def :
    deConstK = fun α ↦
      1 / (α * (1 - α)) * (1 / (1 - Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1))) := by rfl
@[simp, grind =] theorem deConstK_apply (α : ℝ) :
    deConstK α =
      1 / (α * (1 - α)) * (1 / (1 - Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1))) := by rfl

/-- `deConstK α` is strictly positive for $\alpha \in (0, 1)$. -/
theorem deConstK_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < deConstK α := by
  rw [deConstK_apply]
  have hμ : 0 < deMu α := deMu_pos hα0 hα1
  have hpos : 0 < Real.pi / 2 * deMu α * Real.exp 1 := by positivity
  have hexp : Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (div_pos one_pos (mul_pos hα0 (by linarith))) (div_pos one_pos (by linarith))

/-- Principal-branch complex inverse hyperbolic sine $\log(w + (w^2 + 1)^{1/2})$. -/
noncomputable def complexArsinh (w : ℂ) : ℂ := Complex.log (w + (w ^ 2 + 1) ^ (1 / 2 : ℂ))
theorem complexArsinh_def :
    complexArsinh = fun w ↦ Complex.log (w + (w ^ 2 + 1) ^ (1 / 2 : ℂ)) := by rfl
theorem complexArsinh_apply (w : ℂ) :
    complexArsinh w = Complex.log (w + (w ^ 2 + 1) ^ (1 / 2 : ℂ)) := by rfl

/-- Squaring the principal complex square root recovers `a`. -/
theorem cpow_half_sq (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · norm_num
  · rw [Complex.cpow_def_of_ne_zero ha, sq, ← Complex.exp_add,
      show Complex.log a * (1 / 2 : ℂ) + Complex.log a * (1 / 2 : ℂ) = Complex.log a by ring,
      Complex.exp_log ha]

/-- `complexArsinh` is a global right inverse to `Complex.sinh` on all of $\mathbb{C}$. -/
@[simp, grind =] theorem sinh_complexArsinh (w : ℂ) : Complex.sinh (complexArsinh w) = w := by
  rw [complexArsinh_apply]
  set r : ℂ := (w ^ 2 + 1) ^ (1 / 2 : ℂ)
  have hmul : (w + r) * (r - w) = 1 := by linear_combination cpow_half_sq (w ^ 2 + 1)
  rw [Complex.sinh, Complex.exp_neg, Complex.exp_log (left_ne_zero_of_mul_eq_one hmul),
    inv_eq_of_mul_eq_one_right hmul]; ring

/-- Principal upper-half-plane pole $x_0 = \mathrm{arsinh}(\ln(\tau/\lambda)/\pi + i)$. -/
noncomputable def dePrincipalPole (lam τ : ℝ) : ℂ :=
  complexArsinh (((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + Complex.I)
theorem dePrincipalPole_def :
    dePrincipalPole =
      fun lam τ ↦ complexArsinh (((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + Complex.I) := by rfl
@[simp, grind =] theorem dePrincipalPole_apply (lam τ : ℝ) :
    dePrincipalPole lam τ =
      complexArsinh (((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + Complex.I) := by rfl

/-- Logarithmic formula for `dePrincipalPole`. -/
theorem dePrincipalPole_eq_log (lam τ : ℝ) :
    dePrincipalPole lam τ =
      Complex.log ((((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + Complex.I) +
        ((((Real.log (τ / lam) / Real.pi) ^ 2 : ℝ) : ℂ) +
          2 * Complex.I * ((Real.log (τ / lam) / Real.pi : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) := by
  rw [dePrincipalPole_apply, complexArsinh_apply]; congr 2; congr 1; push_cast
  linear_combination Complex.I_sq

/-- Exact hyperbolic sine $\sinh(x_0) = \frac{1}{\pi}\ln\frac{\tau}{\lambda} + i$. -/
theorem sinh_dePrincipalPole (lam τ : ℝ) :
    Complex.sinh (dePrincipalPole lam τ) =
      ((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + Complex.I := by simp

/-- Shrunk strip half-width $d(\lambda, \tau) = r\,\mathrm{Im}\,x_0$. -/
noncomputable def deStripWidth (r lam τ : ℝ) : ℝ := r * (dePrincipalPole lam τ).im
theorem deStripWidth_def (r : ℝ) :
    deStripWidth r = fun lam τ ↦ r * (dePrincipalPole lam τ).im := by rfl
@[simp, grind =] theorem deStripWidth_apply (r lam τ : ℝ) :
    deStripWidth r lam τ = r * (dePrincipalPole lam τ).im := by rfl

/-- $(\lambda, \tau)$-dependent error factor $\varphi(\lambda, \tau)$. -/
noncomputable def deErrorFactor (α r : ℝ) (n : ℕ) (lam τ : ℝ) : ℝ :=
  deXi (deStripWidth r lam τ) * lam ^ (-α) *
    Real.exp (-2 * Real.pi * deStripWidth r lam τ * (n : ℝ) /
      Real.log (4 * deStripWidth r lam τ * (n : ℝ) / deMu α))
theorem deErrorFactor_def (α r : ℝ) (n : ℕ) :
    deErrorFactor α r n = fun lam τ ↦ deXi (deStripWidth r lam τ) * lam ^ (-α) *
      Real.exp (-2 * Real.pi * deStripWidth r lam τ * (n : ℝ) /
        Real.log (4 * deStripWidth r lam τ * (n : ℝ) / deMu α)) := by rfl
@[simp, grind =] theorem deErrorFactor_apply (α r : ℝ) (n : ℕ) (lam τ : ℝ) :
    deErrorFactor α r n lam τ = deXi (deStripWidth r lam τ) * lam ^ (-α) *
      Real.exp (-2 * Real.pi * deStripWidth r lam τ * (n : ℝ) /
        Real.log (4 * deStripWidth r lam τ * (n : ℝ) / deMu α)) := by rfl

end Papers.arxiv_2107_05860
