/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín A. Itzá-Ortiz, Raúl
   Villafuerte-Segura, Eduardo Alvarado-Santos, "Delay-dependent and delay-independent stability
   of Cournot duopoly model with tax evasion and time-delay", arXiv:2103.02719 (v1),
   https://arxiv.org/abs/2103.02719, DOI: https://doi.org/10.1016/j.cnsns.2020.105274. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import Papers.arxiv_2103_02719.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# General $D$-Partition Stability Analysis of the Delayed Cournot Quasi-Polynomial

This module formalizes Section 3 (pre-Section 3.1) of Itzá-Ortiz, Villafuerte-Segura, and
Alvarado-Santos (`arXiv:2103.02719v1`), analyzing the characteristic quasi-polynomial
$q(\lambda, \tau) = (\lambda^2 - \alpha_1\lambda + \alpha_0)(\lambda^2 - \beta_1\lambda +
\beta_0) - e^{-\lambda\tau}(a\lambda - b)(c\lambda - d)$:

1. **Imaginary-axis decomposition and frequency polynomial**:
   `Papers.«arxiv-2103.02719».cournotQuasipoly`, `Papers.«arxiv-2103.02719».cournotPhi`,
   `Papers.«arxiv-2103.02719».cournotTheta`, `Papers.«arxiv-2103.02719».cournotQ`,
   `Papers.«arxiv-2103.02719».cournotN₁`, `Papers.«arxiv-2103.02719».cournotN₂`,
   `Papers.«arxiv-2103.02719».cournotPoly`, `Papers.«arxiv-2103.02719».cournotReducedPoly`, the
   factorization $P(\omega) = Q(\omega)\bigl(\Phi(\omega)^2 + \Theta(\omega)^2 - Q(\omega)\bigr)$
   (`Papers.«arxiv-2103.02719».cournotPoly_eq_Q_mul_reduced`), and the 12th-degree even-power
   expansion $P(\omega) = \sum_{j=0}^6 a_{2j}\omega^{2j}$
   (`Papers.«arxiv-2103.02719».cournotPoly_eq_even_coeffs`).
2. **Imaginary root characterization and critical delay**: unconditional necessity
   `Papers.«arxiv-2103.02719».cournotPoly_eq_zero_of_quasipoly_mul_I_eq_zero`, trigonometric
   equivalence when $Q(\omega) \ne 0$
   (`Papers.«arxiv-2103.02719».cournotQuasipoly_mul_I_eq_zero_iff`), and existence of the first
   positive critical delay $\tau_0 \in (0, 2\pi/\omega_0)$
   (`Papers.«arxiv-2103.02719».exists_delay_of_cournotPoly_eq_zero`).
3. **Transversality and $D$-partition stability criteria (Proposition `theorem_gral`)**:
   explicit $\lambda$- and $\tau$-derivatives
   (`Papers.«arxiv-2103.02719».hasDerivAt_cournotQuasipoly_z`,
   `Papers.«arxiv-2103.02719».hasDerivAt_cournotQuasipoly_tau`), Cooke–van den Driessche crossing
   identity linking $\mathrm{Re}(-(\partial_\tau q / \partial_\lambda q))$ to the sign of
   $\frac{d}{du}\bigl(\Phi(\sqrt{u})^2 + \Theta(\sqrt{u})^2 - Q(\sqrt{u})\bigr)$
   (`Papers.«arxiv-2103.02719».re_neg_div_cournotQuasipoly_pos_of_deriv_reducedPoly_pos`),
   unconditional delay-independent stability when $P(\omega)$ has no nonzero real roots
   (`Papers.«arxiv-2103.02719».isDelayIndepStable_of_forall_cournotPoly_ne_zero`), delay-dependent
   instability when $P(\omega_0) = 0$ and $Q(\omega_0) \ne 0$
   (`Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_eq_zero`), strict
   open-right-half-plane root crossing under positive reduced-polynomial derivative
   (`Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_crossing`), and direct
   `Papers.«arxiv-2103.02719».Duopoly` specializations proving $Q(\omega) > 0$ automatically from
   equilibrium regularity (`Papers.«arxiv-2103.02719».cournotQ_duopoly_pos`,
   `Papers.«arxiv-2103.02719».isDelayDepStable_duopoly_of_cournotPoly_eq_zero`).

## Main declarations

* `Papers.«arxiv-2103.02719».cournotQuasipoly`, `Papers.«arxiv-2103.02719».cournotPhi`,
  `Papers.«arxiv-2103.02719».cournotTheta`, `Papers.«arxiv-2103.02719».cournotQ`,
  `Papers.«arxiv-2103.02719».cournotN₁`, `Papers.«arxiv-2103.02719».cournotN₂`,
  `Papers.«arxiv-2103.02719».cournotPoly`, `Papers.«arxiv-2103.02719».cournotReducedPoly`.
* `Papers.«arxiv-2103.02719».cournotQuasipoly_zero`,
  `Papers.«arxiv-2103.02719».cournotQuasipoly_mul_I_re`,
  `Papers.«arxiv-2103.02719».cournotQuasipoly_mul_I_im`,
  `Papers.«arxiv-2103.02719».cournotPoly_eq_Q_mul_reduced`,
  `Papers.«arxiv-2103.02719».cournotPoly_eq_even_coeffs`.
* `Papers.«arxiv-2103.02719».cournotPoly_eq_zero_of_quasipoly_mul_I_eq_zero`,
  `Papers.«arxiv-2103.02719».cournotQuasipoly_mul_I_eq_zero_iff`,
  `Papers.«arxiv-2103.02719».exists_delay_of_cournotPoly_eq_zero`,
  `Papers.«arxiv-2103.02719».cournotQ_duopoly_pos`.
* `Papers.«arxiv-2103.02719».hasDerivAt_cournotQuasipoly_z`,
  `Papers.«arxiv-2103.02719».hasDerivAt_cournotQuasipoly_tau`,
  `Papers.«arxiv-2103.02719».hasDerivAt_cournotReducedPoly`,
  `Papers.«arxiv-2103.02719».re_neg_div_cournotQuasipoly_pos_of_deriv_reducedPoly_pos`.
* `Papers.«arxiv-2103.02719».isDelayIndepStable_of_forall_cournotPoly_ne_zero`,
  `Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_eq_zero`,
  `Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_crossing`,
  `Papers.«arxiv-2103.02719».isDelayIndepStable_duopoly_of_forall_cournotPoly_ne_zero`,
  `Papers.«arxiv-2103.02719».isDelayDepStable_duopoly_of_cournotPoly_eq_zero`,
  `Papers.«arxiv-2103.02719».isDelayDepStable_duopoly_of_cournotPoly_crossing`.

## Source correspondence

- Source file: `arXivCNSNS.tex`, Section 3 (lines 440–578):
  - Eq. `\eqref{quasi}`, `\eqref{quasi_iw}`: `Papers.«arxiv-2103.02719».cournotQuasipoly`,
    `Papers.«arxiv-2103.02719».cournotPhi`, `Papers.«arxiv-2103.02719».cournotTheta`,
    `Papers.«arxiv-2103.02719».cournotQuasipoly_mul_I_re`,
    `Papers.«arxiv-2103.02719».cournotQuasipoly_mul_I_im`.
  - Eq. `\eqref{Polynomial_omega}` and $a_{12}, \dots, a_0$:
    `Papers.«arxiv-2103.02719».cournotN₁`, `Papers.«arxiv-2103.02719».cournotN₂`,
    `Papers.«arxiv-2103.02719».cournotQ`, `Papers.«arxiv-2103.02719».cournotPoly`,
    `Papers.«arxiv-2103.02719».cournotPoly_eq_Q_mul_reduced`,
    `Papers.«arxiv-2103.02719».cournotPoly_eq_even_coeffs`.
  - Eq. `\eqref{tau0}` and Proposition `\ref{theorem_gral}`, eq. `\eqref{sign}`:
    `Papers.«arxiv-2103.02719».exists_delay_of_cournotPoly_eq_zero`,
    `Papers.«arxiv-2103.02719».cournotQ_duopoly_pos`,
    `Papers.«arxiv-2103.02719».re_neg_div_cournotQuasipoly_pos_of_deriv_reducedPoly_pos`,
    `Papers.«arxiv-2103.02719».isDelayIndepStable_of_forall_cournotPoly_ne_zero`,
    `Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_eq_zero`,
    `Papers.«arxiv-2103.02719».isDelayDepStable_duopoly_of_cournotPoly_eq_zero`,
    `Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_crossing`.

## Formalization notes

In eq. `\eqref{tau0}` (`arXivCNSNS.tex` line 545, `arXiv:2103.02719v1`),
$\omega_0^{-1} \tan^{-1}(N_2/N_1) + n\pi/\omega_0$ omits quadrant adjustment when
$N_1(\omega_0) \le 0$ and flips sign for odd $n$; here
`Papers.«arxiv-2103.02719».exists_delay_of_cournotPoly_eq_zero` determines
$\tau_0 \in (0, 2\pi/\omega_0)$ directly from $\cos(\omega_0\tau_0) = N_1/Q$ and
$\sin(\omega_0\tau_0) = N_2/Q$. For general matrices whose quasi-polynomial matches
`cournotQuasipoly`, `Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_eq_zero` requires
$Q(\omega_0) \ne 0$, which holds automatically for any regular `Papers.«arxiv-2103.02719».Duopoly`
equilibrium (`Papers.«arxiv-2103.02719».cournotQ_duopoly_pos`); transverse crossing into
$\mathrm{Re}(\lambda) > 0$ (`Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_crossing`)
additionally uses `\eqref{sign}`. See `Papers/arxiv-2103.02719/README.md` for full formalization
notes.
-/

@[expose] public section

namespace Papers.arxiv_2103_02719

open Complex Matrix ODE Real

/-! ### 1. Quasi-Polynomial and Auxiliary Frequency Functions -/

/-- Characteristic quasi-polynomial
$q(\lambda, \tau) = (\lambda^2 - \alpha_1\lambda + \alpha_0)(\lambda^2 - \beta_1\lambda + \beta_0)
- e^{-\lambda\tau}(a\lambda - b)(c\lambda - d)$ of the linearized 4D Cournot model. -/
noncomputable def cournotQuasipoly (α₀ α₁ β₀ β₁ a b c d τ : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 - (α₁ : ℂ) * z + (α₀ : ℂ)) * (z ^ 2 - (β₁ : ℂ) * z + (β₀ : ℂ)) -
    Complex.exp (-z * (τ : ℂ)) * ((a : ℂ) * z - (b : ℂ)) * ((c : ℂ) * z - (d : ℂ))

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotQuasipoly`. -/
lemma cournotQuasipoly_def (α₀ α₁ β₀ β₁ a b c d τ : ℝ) (z : ℂ) :
    cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z =
      (z ^ 2 - (α₁ : ℂ) * z + (α₀ : ℂ)) * (z ^ 2 - (β₁ : ℂ) * z + (β₀ : ℂ)) -
        Complex.exp (-z * (τ : ℂ)) * ((a : ℂ) * z - (b : ℂ)) * ((c : ℂ) * z - (d : ℂ)) := rfl

/-- Real part $\Phi(\omega) = \mathrm{Re}\{p_1(i\omega)p_2(i\omega)\}$ of the non-delayed factor. -/
def cournotPhi (α₀ α₁ β₀ β₁ ω : ℝ) : ℝ :=
  ω ^ 4 - (α₁ * β₁ + α₀ + β₀) * ω ^ 2 + α₀ * β₀

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotPhi`. -/
lemma cournotPhi_def (α₀ α₁ β₀ β₁ ω : ℝ) :
    cournotPhi α₀ α₁ β₀ β₁ ω = ω ^ 4 - (α₁ * β₁ + α₀ + β₀) * ω ^ 2 + α₀ * β₀ := rfl

/-- Imaginary part $\Theta(\omega) = \mathrm{Im}\{p_1(i\omega)p_2(i\omega)\}$ of the non-delayed
factor. -/
def cournotTheta (α₀ α₁ β₀ β₁ ω : ℝ) : ℝ :=
  (α₁ + β₁) * ω ^ 3 - (α₀ * β₁ + α₁ * β₀) * ω

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotTheta`. -/
lemma cournotTheta_def (α₀ α₁ β₀ β₁ ω : ℝ) :
    cournotTheta α₀ α₁ β₀ β₁ ω = (α₁ + β₁) * ω ^ 3 - (α₀ * β₁ + α₁ * β₀) * ω := rfl

/-- Squared modulus $Q(\omega) = (c^2\omega^2 + d^2)(a^2\omega^2 + b^2)$ of the delayed factor
$(a i\omega - b)(c i\omega - d)$. -/
def cournotQ (a b c d ω : ℝ) : ℝ :=
  (c ^ 2 * ω ^ 2 + d ^ 2) * (a ^ 2 * ω ^ 2 + b ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotQ`. -/
lemma cournotQ_def (a b c d ω : ℝ) :
    cournotQ a b c d ω = (c ^ 2 * ω ^ 2 + d ^ 2) * (a ^ 2 * ω ^ 2 + b ^ 2) := rfl

lemma cournotQ_nonneg (a b c d ω : ℝ) : 0 ≤ cournotQ a b c d ω := by
  rw [cournotQ_def]; positivity

/-- First numerator $N_1(\omega)$ in $\cos(\omega\tau) = N_1(\omega)/Q(\omega)$. -/
def cournotN₁ (α₀ α₁ β₀ β₁ a b c d ω : ℝ) : ℝ :=
  -cournotPhi α₀ α₁ β₀ β₁ ω * (a * c * ω ^ 2 - b * d) -
    cournotTheta α₀ α₁ β₀ β₁ ω * (a * d + b * c) * ω

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotN₁`. -/
lemma cournotN₁_def (α₀ α₁ β₀ β₁ a b c d ω : ℝ) :
    cournotN₁ α₀ α₁ β₀ β₁ a b c d ω =
      -cournotPhi α₀ α₁ β₀ β₁ ω * (a * c * ω ^ 2 - b * d) -
        cournotTheta α₀ α₁ β₀ β₁ ω * (a * d + b * c) * ω := rfl

/-- Second numerator $N_2(\omega)$ in $\sin(\omega\tau) = N_2(\omega)/Q(\omega)$. -/
def cournotN₂ (α₀ α₁ β₀ β₁ a b c d ω : ℝ) : ℝ :=
  -cournotPhi α₀ α₁ β₀ β₁ ω * (a * d + b * c) * ω +
    cournotTheta α₀ α₁ β₀ β₁ ω * (a * c * ω ^ 2 - b * d)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotN₂`. -/
lemma cournotN₂_def (α₀ α₁ β₀ β₁ a b c d ω : ℝ) :
    cournotN₂ α₀ α₁ β₀ β₁ a b c d ω =
      -cournotPhi α₀ α₁ β₀ β₁ ω * (a * d + b * c) * ω +
        cournotTheta α₀ α₁ β₀ β₁ ω * (a * c * ω ^ 2 - b * d) := rfl

/-- Twelfth-degree frequency polynomial $P(\omega) = N_1(\omega)^2 + N_2(\omega)^2 - Q(\omega)^2$.
-/
def cournotPoly (α₀ α₁ β₀ β₁ a b c d ω : ℝ) : ℝ :=
  cournotN₁ α₀ α₁ β₀ β₁ a b c d ω ^ 2 + cournotN₂ α₀ α₁ β₀ β₁ a b c d ω ^ 2 -
    cournotQ a b c d ω ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotPoly`. -/
lemma cournotPoly_def (α₀ α₁ β₀ β₁ a b c d ω : ℝ) :
    cournotPoly α₀ α₁ β₀ β₁ a b c d ω =
      cournotN₁ α₀ α₁ β₀ β₁ a b c d ω ^ 2 + cournotN₂ α₀ α₁ β₀ β₁ a b c d ω ^ 2 -
        cournotQ a b c d ω ^ 2 := rfl

/-- Reduced degree-4 polynomial in $u = \omega^2$, equal to
$|p_1(i\sqrt{u})p_2(i\sqrt{u})|^2 - |(a i\sqrt{u} - b)(c i\sqrt{u} - d)|^2$. -/
def cournotReducedPoly (α₀ α₁ β₀ β₁ a b c d u : ℝ) : ℝ :=
  ((u - α₀) ^ 2 + α₁ ^ 2 * u) * ((u - β₀) ^ 2 + β₁ ^ 2 * u) -
    (c ^ 2 * u + d ^ 2) * (a ^ 2 * u + b ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».cournotReducedPoly`. -/
lemma cournotReducedPoly_def (α₀ α₁ β₀ β₁ a b c d u : ℝ) :
    cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u =
      ((u - α₀) ^ 2 + α₁ ^ 2 * u) * ((u - β₀) ^ 2 + β₁ ^ 2 * u) -
        (c ^ 2 * u + d ^ 2) * (a ^ 2 * u + b ^ 2) := rfl

/-- Evaluation of `cournotQuasipoly` at $\lambda = 0$. -/
@[simp, grind =]
theorem cournotQuasipoly_zero (α₀ α₁ β₀ β₁ a b c d τ : ℝ) :
    cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ 0 = ((α₀ * β₀ - b * d : ℝ) : ℂ) := by
  rw [cournotQuasipoly_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    zero_add, neg_zero, zero_mul]
  rw [Complex.exp_zero, one_mul]
  push_cast
  ring

private lemma cexp_neg_mul_I_mul_real (ω τ : ℝ) :
    Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
  have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

/-- Real part of $q(i\omega, \tau)$ in trigonometric form. -/
theorem cournotQuasipoly_mul_I_re (α₀ α₁ β₀ β₁ a b c d τ ω : ℝ) :
    (cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω : ℂ))).re =
      cournotPhi α₀ α₁ β₀ β₁ ω + (a * c * ω ^ 2 - d * b) * Real.cos (ω * τ) +
        ω * (a * d + b * c) * Real.sin (ω * τ) := by
  rw [cournotQuasipoly_def, cexp_neg_mul_I_mul_real, cournotPhi_def]
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
  ring

/-- Imaginary part of $q(i\omega, \tau)$ in trigonometric form. -/
theorem cournotQuasipoly_mul_I_im (α₀ α₁ β₀ β₁ a b c d τ ω : ℝ) :
    (cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω : ℂ))).im =
      cournotTheta α₀ α₁ β₀ β₁ ω + ω * (a * d + b * c) * Real.cos (ω * τ) +
        (d * b - a * c * ω ^ 2) * Real.sin (ω * τ) := by
  rw [cournotQuasipoly_def, cexp_neg_mul_I_mul_real, cournotTheta_def]
  simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
  ring

/-- Algebraic norm identity $N_1(\omega)^2 + N_2(\omega)^2 = (\Phi(\omega)^2 + \Theta(\omega)^2)
Q(\omega)$. -/
theorem cournotN₁_sq_add_cournotN₂_sq (α₀ α₁ β₀ β₁ a b c d ω : ℝ) :
    cournotN₁ α₀ α₁ β₀ β₁ a b c d ω ^ 2 + cournotN₂ α₀ α₁ β₀ β₁ a b c d ω ^ 2 =
      (cournotPhi α₀ α₁ β₀ β₁ ω ^ 2 + cournotTheta α₀ α₁ β₀ β₁ ω ^ 2) * cournotQ a b c d ω := by
  rw [cournotN₁_def, cournotN₂_def, cournotQ_def]
  ring

/-- Sum-of-squares factorization $\Phi(\omega)^2 + \Theta(\omega)^2 =
\bigl((\omega^2 - \alpha_0)^2 + \alpha_1^2 \omega^2\bigr)
\bigl((\omega^2 - \beta_0)^2 + \beta_1^2 \omega^2\bigr)$. -/
theorem cournotPhi_sq_add_cournotTheta_sq (α₀ α₁ β₀ β₁ ω : ℝ) :
    cournotPhi α₀ α₁ β₀ β₁ ω ^ 2 + cournotTheta α₀ α₁ β₀ β₁ ω ^ 2 =
      ((ω ^ 2 - α₀) ^ 2 + α₁ ^ 2 * ω ^ 2) * ((ω ^ 2 - β₀) ^ 2 + β₁ ^ 2 * ω ^ 2) := by
  rw [cournotPhi_def, cournotTheta_def]
  ring

/-- Factorization $P(\omega) = Q(\omega) \cdot \bigl(\Phi(\omega)^2 + \Theta(\omega)^2 -
Q(\omega)\bigr)$ in terms of $u = \omega^2$. -/
theorem cournotPoly_eq_Q_mul_reduced (α₀ α₁ β₀ β₁ a b c d ω : ℝ) :
    cournotPoly α₀ α₁ β₀ β₁ a b c d ω =
      cournotQ a b c d ω * cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (ω ^ 2) := by
  rw [cournotPoly_def, cournotN₁_sq_add_cournotN₂_sq, cournotPhi_sq_add_cournotTheta_sq,
    cournotReducedPoly_def, cournotQ_def]
  ring

/-- Explicit 12th-degree even-power expansion $P(\omega) = \sum_{j=0}^6 a_{2j}\omega^{2j}$ matching
the paper's coefficient formulas. -/
theorem cournotPoly_eq_even_coeffs (α₀ α₁ β₀ β₁ a b c d ω : ℝ) :
    let a₁₂ := a ^ 2 * c ^ 2
    let a₁₀ := ((α₁ ^ 2 + β₁ ^ 2 - 2 * (α₀ + β₀)) * c ^ 2 + d ^ 2) * a ^ 2 + b ^ 2 * c ^ 2
    let a₈ := (α₁ ^ 2 + β₁ ^ 2 - 2 * (α₀ + β₀)) * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) +
      (α₀ ^ 2 + β₀ ^ 2 + (2 * α₀ - α₁ ^ 2) * (2 * β₀ - β₁ ^ 2)) * a ^ 2 * c ^ 2 +
      b ^ 2 * d ^ 2 - a ^ 4 * c ^ 4
    let a₆ := (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) *
        (α₀ ^ 2 + β₀ ^ 2 + (2 * α₀ - α₁ ^ 2) * (2 * β₀ - β₁ ^ 2)) +
      (α₁ ^ 2 + β₁ ^ 2 - 2 * (α₀ + β₀)) * b ^ 2 * d ^ 2 -
      2 * a ^ 4 * c ^ 2 * d ^ 2 - 2 * b ^ 2 * c ^ 4 * a ^ 2 +
      (α₀ ^ 2 * β₁ ^ 2 + α₁ ^ 2 * β₀ ^ 2 - 2 * (α₀ ^ 2 * β₀ + α₀ * β₀ ^ 2)) * c ^ 2 * a ^ 2
    let a₄ := (α₀ ^ 2 * β₀ ^ 2 - 4 * b ^ 2 * d ^ 2) * c ^ 2 * a ^ 2 +
      (α₀ ^ 2 + β₀ ^ 2 + (α₁ ^ 2 - 2 * α₀) * (β₁ ^ 2 - 2 * β₀)) * d ^ 2 * b ^ 2 +
      (α₀ ^ 2 * (β₁ ^ 2 - 2 * β₀) + (α₁ ^ 2 - 2 * α₀) * β₀ ^ 2) *
        (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) - a ^ 4 * d ^ 4 - b ^ 4 * c ^ 4
    let a₂ := (α₀ ^ 2 * (β₁ ^ 2 - 2 * β₀) + (α₁ ^ 2 - 2 * α₀) * β₀ ^ 2) * b ^ 2 * d ^ 2 -
      (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) * (2 * b ^ 2 * d ^ 2 - α₀ ^ 2 * β₀ ^ 2)
    let a₀ := α₀ ^ 2 * β₀ ^ 2 * b ^ 2 * d ^ 2 - b ^ 4 * d ^ 4
    cournotPoly α₀ α₁ β₀ β₁ a b c d ω =
      a₁₂ * ω ^ 12 + a₁₀ * ω ^ 10 + a₈ * ω ^ 8 + a₆ * ω ^ 6 + a₄ * ω ^ 4 + a₂ * ω ^ 2 + a₀ := by
  rw [cournotPoly_eq_Q_mul_reduced, cournotReducedPoly_def, cournotQ_def]
  ring

/-! ### 2. Imaginary Roots, Critical Delays, and Transversality -/

/-- Unconditional necessity: if $q(i\omega, \tau) = 0$ for any $\omega, \tau \in \mathbb{R}$,
then $P(\omega) = 0$ (even if $Q(\omega) = 0$). -/
theorem cournotPoly_eq_zero_of_quasipoly_mul_I_eq_zero {α₀ α₁ β₀ β₁ a b c d τ ω : ℝ}
    (hq : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω : ℂ)) = 0) :
    cournotPoly α₀ α₁ β₀ β₁ a b c d ω = 0 := by
  have hre : (cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω : ℂ))).re = 0 := by
    rw [hq, Complex.zero_re]
  have him : (cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω : ℂ))).im = 0 := by
    rw [hq, Complex.zero_im]
  rw [cournotQuasipoly_mul_I_re] at hre
  rw [cournotQuasipoly_mul_I_im] at him
  have hphi : cournotPhi α₀ α₁ β₀ β₁ ω =
      -(a * c * ω ^ 2 - d * b) * Real.cos (ω * τ) - ω * (a * d + b * c) * Real.sin (ω * τ) := by
    linarith
  have htheta : cournotTheta α₀ α₁ β₀ β₁ ω =
      -ω * (a * d + b * c) * Real.cos (ω * τ) - (d * b - a * c * ω ^ 2) * Real.sin (ω * τ) := by
    linarith
  have hsq : cournotPhi α₀ α₁ β₀ β₁ ω ^ 2 + cournotTheta α₀ α₁ β₀ β₁ ω ^ 2 =
      cournotQ a b c d ω := by
    rw [hphi, htheta, cournotQ_def]
    have hcs : Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * τ)
    calc (-(a * c * ω ^ 2 - d * b) * Real.cos (ω * τ) -
            ω * (a * d + b * c) * Real.sin (ω * τ)) ^ 2 +
          (-ω * (a * d + b * c) * Real.cos (ω * τ) -
            (d * b - a * c * ω ^ 2) * Real.sin (ω * τ)) ^ 2
        = ((a * c * ω ^ 2 - d * b) ^ 2 + (ω * (a * d + b * c)) ^ 2) *
            (Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2) := by ring
      _ = ((a * c * ω ^ 2 - d * b) ^ 2 + (ω * (a * d + b * c)) ^ 2) * 1 := by rw [hcs]
      _ = (c ^ 2 * ω ^ 2 + d ^ 2) * (a ^ 2 * ω ^ 2 + b ^ 2) := by ring
  rw [cournotPoly_eq_Q_mul_reduced, cournotReducedPoly_def, ← cournotPhi_sq_add_cournotTheta_sq,
    hsq, cournotQ_def]
  ring

/-- When $Q(\omega) \ne 0$, vanishing of $q(i\omega, \tau)$ is equivalent to the trigonometric
system $\cos(\omega\tau) = N_1(\omega)/Q(\omega)$ and $\sin(\omega\tau) = N_2(\omega)/Q(\omega)$.
-/
theorem cournotQuasipoly_mul_I_eq_zero_iff {α₀ α₁ β₀ β₁ a b c d τ ω : ℝ}
    (hQ : cournotQ a b c d ω ≠ 0) :
    cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω : ℂ)) = 0 ↔
      Real.cos (ω * τ) = cournotN₁ α₀ α₁ β₀ β₁ a b c d ω / cournotQ a b c d ω ∧
      Real.sin (ω * τ) = cournotN₂ α₀ α₁ β₀ β₁ a b c d ω / cournotQ a b c d ω := by
  have hQ_pos : (c ^ 2 * ω ^ 2 + d ^ 2) * (a ^ 2 * ω ^ 2 + b ^ 2) ≠ 0 := by
    simpa only [cournotQ_def] using hQ
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im,
    cournotQuasipoly_mul_I_re, cournotQuasipoly_mul_I_im]
  constructor
  · rintro ⟨hre, him⟩
    rw [cournotN₁_def, cournotN₂_def, cournotQ_def]
    constructor
    · have hcalc : Real.cos (ω * τ) * ((c ^ 2 * ω ^ 2 + d ^ 2) * (a ^ 2 * ω ^ 2 + b ^ 2)) =
          -cournotPhi α₀ α₁ β₀ β₁ ω * (a * c * ω ^ 2 - b * d) -
            cournotTheta α₀ α₁ β₀ β₁ ω * (a * d + b * c) * ω := by
        linear_combination (a * c * ω ^ 2 - d * b) * hre + (ω * (a * d + b * c)) * him
      exact eq_div_of_mul_eq hQ_pos hcalc
    · have hcalc : Real.sin (ω * τ) * ((c ^ 2 * ω ^ 2 + d ^ 2) * (a ^ 2 * ω ^ 2 + b ^ 2)) =
          -cournotPhi α₀ α₁ β₀ β₁ ω * (a * d + b * c) * ω +
            cournotTheta α₀ α₁ β₀ β₁ ω * (a * c * ω ^ 2 - b * d) := by
        linear_combination (ω * (a * d + b * c)) * hre - (a * c * ω ^ 2 - d * b) * him
      exact eq_div_of_mul_eq hQ_pos hcalc
  · rintro ⟨hcos, hsin⟩
    rw [cournotN₁_def, cournotQ_def] at hcos
    rw [cournotN₂_def, cournotQ_def] at hsin
    rw [hcos, hsin]
    constructor <;>
    · refine (mul_left_inj' hQ_pos).mp ?_
      rw [zero_mul, add_mul, add_mul, mul_assoc _ (_ / _) _, div_mul_cancel₀ _ hQ_pos,
        mul_assoc _ (_ / _) _, div_mul_cancel₀ _ hQ_pos]
      ring

/-- Existence of a positive critical delay $\tau_0 \in (0, 2\pi/\omega_0)$ solving
$q(i\omega_0, \tau_0) = 0$ from any positive root $\omega_0 > 0$ of $P(\omega_0) = 0$ with
$Q(\omega_0) \ne 0$ and $q(i\omega_0, 0) \ne 0$. -/
theorem exists_delay_of_cournotPoly_eq_zero {α₀ α₁ β₀ β₁ a b c d ω₀ : ℝ}
    (hω : 0 < ω₀) (hP : cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0)
    (hQ : cournotQ a b c d ω₀ ≠ 0)
    (hq0 : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d 0 (Complex.I * (ω₀ : ℂ)) ≠ 0) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 2 * Real.pi / ω₀ ∧
      Real.cos (ω₀ * τ₀) = cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotQ a b c d ω₀ ∧
      Real.sin (ω₀ * τ₀) = cournotN₂ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotQ a b c d ω₀ ∧
      cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
  let Q := cournotQ a b c d ω₀
  let N₁ := cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀
  let N₂ := cournotN₂ α₀ α₁ β₀ β₁ a b c d ω₀
  have hNsq : N₁ ^ 2 + N₂ ^ 2 = Q ^ 2 := by
    dsimp [N₁, N₂, Q]
    rw [cournotPoly_def] at hP
    linarith
  have hunit : (N₁ / Q) ^ 2 + (N₂ / Q) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hNsq, div_self (pow_ne_zero 2 hQ)]
  let w : ℂ := ((N₁ / Q : ℝ) : ℂ) + ((N₂ / Q : ℝ) : ℂ) * Complex.I
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : w.re = N₁ / Q := by simp [w]
    have him : w.im = N₂ / Q := by simp [w]
    rw [hre, him, hunit, Real.sqrt_one]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  have hcos_arg : Real.cos w.arg = N₁ / Q := by
    rw [Complex.cos_arg hw_ne, hnorm, div_one]
    simp [w]
  have hsin_arg : Real.sin w.arg = N₂ / Q := by
    rw [Complex.sin_arg, hnorm, div_one]
    simp [w]
  let θ : ℝ := if 0 ≤ w.im then w.arg else w.arg + 2 * Real.pi
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    split_ifs with him
    · exact Complex.arg_nonneg_iff.mpr him
    · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]
    split_ifs with him
    · linarith [Complex.arg_le_pi w, Real.pi_pos]
    · have hw_im_neg : w.im < 0 := not_le.mp him
      have harg_neg : w.arg < 0 := by
        by_contra hge
        push Not at hge
        exact hw_im_neg.not_ge (Complex.arg_nonneg_iff.mp hge)
      linarith
  have hθ_cos : Real.cos θ = N₁ / Q := by
    dsimp [θ]
    split_ifs
    · exact hcos_arg
    · rw [Real.cos_add_two_pi]; exact hcos_arg
  have hθ_sin : Real.sin θ = N₂ / Q := by
    dsimp [θ]
    split_ifs
    · exact hsin_arg
    · rw [Real.sin_add_two_pi]; exact hsin_arg
  let τ₀ : ℝ := θ / ω₀
  have hmul : ω₀ * τ₀ = θ := mul_div_cancel₀ θ hω.ne'
  have hcos_τ : Real.cos (ω₀ * τ₀) = N₁ / Q := hmul ▸ hθ_cos
  have hsin_τ : Real.sin (ω₀ * τ₀) = N₂ / Q := hmul ▸ hθ_sin
  have hq_τ : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ)) = 0 :=
    (cournotQuasipoly_mul_I_eq_zero_iff hQ).mpr ⟨hcos_τ, hsin_τ⟩
  have hτ_nonneg : 0 ≤ τ₀ := div_nonneg hθ_nonneg hω.le
  have hτ_ne : τ₀ ≠ 0 := by
    intro h0
    rw [h0] at hq_τ
    exact hq0 hq_τ
  refine ⟨τ₀, lt_of_le_of_ne hτ_nonneg hτ_ne.symm, (div_lt_div_iff_of_pos_right hω).mpr hθ_lt,
    hcos_τ, hsin_τ, hq_τ⟩

/-- Exact complex $\lambda$-derivative of `cournotQuasipoly`. -/
theorem hasDerivAt_cournotQuasipoly_z (α₀ α₁ β₀ β₁ a b c d τ : ℝ) (z : ℂ) :
    HasDerivAt (cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ)
      ((2 * z - (α₁ : ℂ)) * (z ^ 2 - (β₁ : ℂ) * z + (β₀ : ℂ)) +
        (z ^ 2 - (α₁ : ℂ) * z + (α₀ : ℂ)) * (2 * z - (β₁ : ℂ)) -
        (Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ)) * ((a : ℂ) * z - (b : ℂ)) *
            ((c : ℂ) * z - (d : ℂ)) +
          Complex.exp (-z * (τ : ℂ)) * (a : ℂ) * ((c : ℂ) * z - (d : ℂ)) +
          Complex.exp (-z * (τ : ℂ)) * ((a : ℂ) * z - (b : ℂ)) * (c : ℂ))) z := by
  have hz2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 z
  have hp₁ : HasDerivAt (fun w : ℂ ↦ w ^ 2 - (α₁ : ℂ) * w + (α₀ : ℂ)) (2 * z - (α₁ : ℂ)) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (α₁ : ℂ) * w) (α₁ : ℂ) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (α₁ : ℂ)
    simpa only [add_zero] using (hz2.fun_sub hlin).add_const (α₀ : ℂ)
  have hp₂ : HasDerivAt (fun w : ℂ ↦ w ^ 2 - (β₁ : ℂ) * w + (β₀ : ℂ)) (2 * z - (β₁ : ℂ)) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (β₁ : ℂ) * w) (β₁ : ℂ) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (β₁ : ℂ)
    simpa only [add_zero] using (hz2.fun_sub hlin).add_const (β₀ : ℂ)
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (τ : ℂ)))
      (Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ))) z := by
    have hinner : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
      simpa only [id_eq, neg_one_mul] using (hasDerivAt_id z).fun_neg.mul_const (τ : ℂ)
    simpa only [Function.comp_def] using (Complex.hasDerivAt_exp (-z * (τ : ℂ))).comp z hinner
  have hS₁ : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w - (b : ℂ)) (a : ℂ) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (a : ℂ) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (a : ℂ)
    simpa only [sub_zero] using hlin.sub_const (b : ℂ)
  have hS₂ : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w - (d : ℂ)) (c : ℂ) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w) (c : ℂ) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (c : ℂ)
    simpa only [sub_zero] using hlin.sub_const (d : ℂ)
  have hfull := (hp₁.fun_mul hp₂).fun_sub ((hexp.fun_mul hS₁).fun_mul hS₂)
  convert hfull using 1
  · ext w; simp only [cournotQuasipoly_def]
  · ring

/-- Exact real $\tau$-derivative of `cournotQuasipoly`. -/
theorem hasDerivAt_cournotQuasipoly_tau (α₀ α₁ β₀ β₁ a b c d τ : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ cournotQuasipoly α₀ α₁ β₀ β₁ a b c d s z)
      (z * Complex.exp (-z * (τ : ℂ)) * ((a : ℂ) * z - (b : ℂ)) * ((c : ℂ) * z - (d : ℂ))) τ := by
  have hinner : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) τ := by
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
    simpa only [mul_one] using hof.const_mul (-z)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)))
      (Complex.exp (-z * (τ : ℂ)) * (-z)) τ :=
    (Complex.hasDerivAt_exp (-z * (τ : ℂ))).comp τ hinner
  have hfull := (hasDerivAt_const τ
    ((z ^ 2 - (α₁ : ℂ) * z + (α₀ : ℂ)) * (z ^ 2 - (β₁ : ℂ) * z + (β₀ : ℂ)))).fun_sub
    ((hexp.mul_const ((a : ℂ) * z - (b : ℂ))).mul_const ((c : ℂ) * z - (d : ℂ)))
  convert hfull using 1
  · ext s; simp only [cournotQuasipoly_def]
  · ring

/-- Exact derivative of the reduced frequency polynomial `cournotReducedPoly`. -/
theorem hasDerivAt_cournotReducedPoly (α₀ α₁ β₀ β₁ a b c d u : ℝ) :
    HasDerivAt (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d)
      ((2 * (u - α₀) + α₁ ^ 2) * ((u - β₀) ^ 2 + β₁ ^ 2 * u) +
        ((u - α₀) ^ 2 + α₁ ^ 2 * u) * (2 * (u - β₀) + β₁ ^ 2) -
        (c ^ 2 * (a ^ 2 * u + b ^ 2) + (c ^ 2 * u + d ^ 2) * a ^ 2)) u := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ (t - α₀) ^ 2 + α₁ ^ 2 * t) (2 * (u - α₀) + α₁ ^ 2) u := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - α₀) 1 u := (hasDerivAt_id u).sub_const α₀
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - α₀) ^ 2) (2 * (u - α₀)) u := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using hsub.fun_pow 2
    have hlin : HasDerivAt (fun t : ℝ ↦ α₁ ^ 2 * t) (α₁ ^ 2) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (α₁ ^ 2)
    exact hsq.fun_add hlin
  have h₂ : HasDerivAt (fun t : ℝ ↦ (t - β₀) ^ 2 + β₁ ^ 2 * t) (2 * (u - β₀) + β₁ ^ 2) u := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - β₀) 1 u := (hasDerivAt_id u).sub_const β₀
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - β₀) ^ 2) (2 * (u - β₀)) u := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using hsub.fun_pow 2
    have hlin : HasDerivAt (fun t : ℝ ↦ β₁ ^ 2 * t) (β₁ ^ 2) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (β₁ ^ 2)
    exact hsq.fun_add hlin
  have h₃ : HasDerivAt (fun t : ℝ ↦ c ^ 2 * t + d ^ 2) (c ^ 2) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ c ^ 2 * t) (c ^ 2) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (c ^ 2)
    simpa only [add_zero] using hlin.add_const (d ^ 2)
  have h₄ : HasDerivAt (fun t : ℝ ↦ a ^ 2 * t + b ^ 2) (a ^ 2) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a ^ 2 * t) (a ^ 2) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (a ^ 2)
    simpa only [add_zero] using hlin.add_const (b ^ 2)
  have hfull := (h₁.fun_mul h₂).fun_sub (h₃.fun_mul h₄)
  convert hfull using 1
  ext t; simp only [cournotReducedPoly_def]

/-- **Cooke–van den Driessche transversality identity**: at any imaginary root
$q(i\omega_0, \tau_0) = 0$ with $\omega_0 > 0$ and $Q(\omega_0) \ne 0$, if
$\frac{d}{du}\bigl(\Phi(\sqrt{u})^2 + \Theta(\sqrt{u})^2 - Q(\sqrt{u})\bigr)\big|_{u = \omega_0^2}
> 0$, then $d_z = \partial_\lambda q(\tau_0, i\omega_0) \ne 0$ and
$\mathrm{Re}(-(d_\tau / d_z)) > 0$. -/
theorem re_neg_div_cournotQuasipoly_pos_of_deriv_reducedPoly_pos
    {α₀ α₁ β₀ β₁ a b c d τ₀ ω₀ : ℝ} (hω : 0 < ω₀) (hQ : cournotQ a b c d ω₀ ≠ 0)
    (hq : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ)) = 0)
    (hderiv : 0 < deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (ω₀ ^ 2)) :
    let z₀ := Complex.I * (ω₀ : ℂ)
    let dz := (2 * z₀ - (α₁ : ℂ)) * (z₀ ^ 2 - (β₁ : ℂ) * z₀ + (β₀ : ℂ)) +
      (z₀ ^ 2 - (α₁ : ℂ) * z₀ + (α₀ : ℂ)) * (2 * z₀ - (β₁ : ℂ)) -
      (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-(τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) *
          ((c : ℂ) * z₀ - (d : ℂ)) +
        Complex.exp (-z₀ * (τ₀ : ℂ)) * (a : ℂ) * ((c : ℂ) * z₀ - (d : ℂ)) +
        Complex.exp (-z₀ * (τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) * (c : ℂ))
    let dτ := z₀ * Complex.exp (-z₀ * (τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) *
      ((c : ℂ) * z₀ - (d : ℂ))
    dz ≠ 0 ∧ 0 < (-(dτ / dz)).re := by
  dsimp only
  set z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  set E : ℂ := Complex.exp (-z₀ * (τ₀ : ℂ))
  set S₁ : ℂ := (a : ℂ) * z₀ - (b : ℂ)
  set S₂ : ℂ := (c : ℂ) * z₀ - (d : ℂ)
  set S₀ : ℂ := S₁ * S₂
  set P₁ : ℂ := z₀ ^ 2 - (α₁ : ℂ) * z₀ + (α₀ : ℂ)
  set P₂ : ℂ := z₀ ^ 2 - (β₁ : ℂ) * z₀ + (β₀ : ℂ)
  set R₀ : ℂ := P₁ * P₂
  set dR₀ : ℂ := (2 * z₀ - (α₁ : ℂ)) * P₂ + P₁ * (2 * z₀ - (β₁ : ℂ))
  set dS₀ : ℂ := (a : ℂ) * S₂ + S₁ * (c : ℂ)
  set dz : ℂ := dR₀ - (E * (-(τ₀ : ℂ)) * S₁ * S₂ + E * (a : ℂ) * S₂ + E * S₁ * (c : ℂ))
  set dτ : ℂ := z₀ * E * S₁ * S₂
  have hS_conj : S₀ * starRingEnd ℂ S₀ = (cournotQ a b c d ω₀ : ℂ) := by
    rw [cournotQ_def]
    simp only [S₀, S₁, S₂, z₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    calc ((a : ℂ) * (Complex.I * (ω₀ : ℂ)) - (b : ℂ)) *
          ((c : ℂ) * (Complex.I * (ω₀ : ℂ)) - (d : ℂ)) *
          (((a : ℂ) * (-Complex.I * (ω₀ : ℂ)) - (b : ℂ)) *
            ((c : ℂ) * (-Complex.I * (ω₀ : ℂ)) - (d : ℂ)))
        = ((c : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 * (-Complex.I ^ 2) + (d : ℂ) ^ 2) *
            ((a : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 * (-Complex.I ^ 2) + (b : ℂ) ^ 2) := by ring
      _ = ((c : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 + (d : ℂ) ^ 2) *
            ((a : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
          rw [Complex.I_sq]; ring
  have hS₀_ne : S₀ ≠ 0 := by
    intro h0
    have hq0 : (cournotQ a b c d ω₀ : ℂ) = 0 := by
      rw [← hS_conj, h0, zero_mul]
    exact hQ (Complex.ofReal_eq_zero.mp hq0)
  have hES_eq : E * S₀ = R₀ := by
    have hq' : R₀ - E * S₀ = 0 := by
      simpa only [cournotQuasipoly_def, R₀, P₁, P₂, E, S₀, S₁, S₂, z₀, mul_assoc] using hq
    exact (sub_eq_zero.mp hq').symm
  have hE_eq : E = R₀ / S₀ := eq_div_of_mul_eq hS₀_ne hES_eq
  have hE_conj : E * starRingEnd ℂ E = 1 := by
    have hconj : starRingEnd ℂ E = Complex.exp (z₀ * (τ₀ : ℂ)) := by
      dsimp [E, z₀]
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    rw [hconj, ← Complex.exp_add]
    simp only [neg_mul, neg_add_cancel, Complex.exp_zero]
  have hR_conj : R₀ * starRingEnd ℂ R₀ = (cournotQ a b c d ω₀ : ℂ) := by
    calc R₀ * starRingEnd ℂ R₀
        = (E * S₀) * starRingEnd ℂ (E * S₀) := by rw [hES_eq]
      _ = (E * starRingEnd ℂ E) * (S₀ * starRingEnd ℂ S₀) := by rw [map_mul]; ring
      _ = (cournotQ a b c d ω₀ : ℂ) := by rw [hE_conj, hS_conj, one_mul]
  have hdz_id : dz = dR₀ + (τ₀ : ℂ) * R₀ - R₀ * (dS₀ / S₀) := by
    have he1 : E * S₁ * S₂ = R₀ := by simpa only [S₀, mul_assoc] using hES_eq
    have he2 : E * (a : ℂ) * S₂ + E * S₁ * (c : ℂ) = E * dS₀ := by dsimp [dS₀]; ring
    calc dz
        = dR₀ + (τ₀ : ℂ) * (E * S₁ * S₂) - (E * (a : ℂ) * S₂ + E * S₁ * (c : ℂ)) := by
          dsimp [dz]; ring
      _ = dR₀ + (τ₀ : ℂ) * R₀ - E * dS₀ := by rw [he1, he2]
      _ = dR₀ + (τ₀ : ℂ) * R₀ - R₀ * (dS₀ / S₀) := by rw [hE_eq]; ring
  have hdτ_id : dτ = z₀ * R₀ := by
    calc dτ = z₀ * (E * S₀) := by dsimp [dτ, S₀]; ring
      _ = z₀ * R₀ := by rw [hES_eq]
  have hprod : -(dτ * starRingEnd ℂ dz) =
      -z₀ * R₀ * starRingEnd ℂ dR₀ - (τ₀ : ℂ) * (cournotQ a b c d ω₀ : ℂ) * z₀ +
        z₀ * S₀ * starRingEnd ℂ dS₀ := by
    have hconjS : (cournotQ a b c d ω₀ : ℂ) * (starRingEnd ℂ dS₀ / starRingEnd ℂ S₀) =
        S₀ * starRingEnd ℂ dS₀ := by
      rw [← hS_conj]
      have hconj_ne : starRingEnd ℂ S₀ ≠ 0 := (map_ne_zero _).mpr hS₀_ne
      field_simp [hconj_ne]
    calc -(dτ * starRingEnd ℂ dz)
        = -(z₀ * R₀ * starRingEnd ℂ (dR₀ + (τ₀ : ℂ) * R₀ - R₀ * (dS₀ / S₀))) := by
          rw [hdτ_id, hdz_id]
      _ = -z₀ * R₀ * starRingEnd ℂ dR₀ - (τ₀ : ℂ) * (R₀ * starRingEnd ℂ R₀) * z₀ +
            z₀ * (R₀ * starRingEnd ℂ R₀) * (starRingEnd ℂ dS₀ / starRingEnd ℂ S₀) := by
          simp only [map_sub, map_add, map_mul, map_div₀, Complex.conj_ofReal]
          ring
      _ = -z₀ * R₀ * starRingEnd ℂ dR₀ - (τ₀ : ℂ) * (cournotQ a b c d ω₀ : ℂ) * z₀ +
            z₀ * (cournotQ a b c d ω₀ : ℂ) * (starRingEnd ℂ dS₀ / starRingEnd ℂ S₀) := by
          rw [hR_conj]
      _ = -z₀ * R₀ * starRingEnd ℂ dR₀ - (τ₀ : ℂ) * (cournotQ a b c d ω₀ : ℂ) * z₀ +
            z₀ * S₀ * starRingEnd ℂ dS₀ := by
          rw [mul_assoc z₀ (cournotQ a b c d ω₀ : ℂ), hconjS]; ring
  have hd_val : deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (ω₀ ^ 2) =
      (2 * (ω₀ ^ 2 - α₀) + α₁ ^ 2) * ((ω₀ ^ 2 - β₀) ^ 2 + β₁ ^ 2 * ω₀ ^ 2) +
        ((ω₀ ^ 2 - α₀) ^ 2 + α₁ ^ 2 * ω₀ ^ 2) * (2 * (ω₀ ^ 2 - β₀) + β₁ ^ 2) -
        (c ^ 2 * (a ^ 2 * ω₀ ^ 2 + b ^ 2) + (c ^ 2 * ω₀ ^ 2 + d ^ 2) * a ^ 2) :=
    (hasDerivAt_cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (ω₀ ^ 2)).deriv
  have hz₀_sq : z₀ ^ 2 = -((ω₀ ^ 2 : ℝ) : ℂ) := by
    dsimp [z₀]; rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hzc : starRingEnd ℂ z₀ = -z₀ := by
    dsimp [z₀]; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hP_norm : ∀ x₀ x₁ : ℝ,
      let P : ℂ := z₀ ^ 2 - (x₁ : ℂ) * z₀ + (x₀ : ℂ)
      P * starRingEnd ℂ P = (((ω₀ ^ 2 - x₀) ^ 2 + x₁ ^ 2 * ω₀ ^ 2 : ℝ) : ℂ) := fun x₀ x₁ ↦ by
    dsimp only
    rw [map_add, map_sub, map_pow, hzc, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hzc]
    calc (z₀ ^ 2 - (x₁ : ℂ) * z₀ + (x₀ : ℂ)) * ((-z₀) ^ 2 - (x₁ : ℂ) * (-z₀) + (x₀ : ℂ))
        = (z₀ ^ 2 + (x₀ : ℂ)) ^ 2 - (x₁ : ℂ) ^ 2 * z₀ ^ 2 := by ring
      _ = (((ω₀ ^ 2 - x₀) ^ 2 + x₁ ^ 2 * ω₀ ^ 2 : ℝ) : ℂ) := by
          rw [hz₀_sq]; push_cast; ring
  have hP_re : ∀ x₀ x₁ : ℝ,
      let P : ℂ := z₀ ^ 2 - (x₁ : ℂ) * z₀ + (x₀ : ℂ)
      let dP : ℂ := 2 * z₀ - (x₁ : ℂ)
      (-z₀ * P * starRingEnd ℂ dP).re = ω₀ ^ 2 * (2 * (ω₀ ^ 2 - x₀) + x₁ ^ 2) := fun x₀ x₁ ↦ by
    dsimp only
    have heq : -z₀ * (z₀ ^ 2 - (x₁ : ℂ) * z₀ + (x₀ : ℂ)) *
        starRingEnd ℂ (2 * z₀ - (x₁ : ℂ)) =
        ((ω₀ ^ 2 * (2 * (ω₀ ^ 2 - x₀) + x₁ ^ 2) : ℝ) : ℂ) +
        Complex.I * ((ω₀ * x₁ * (ω₀ ^ 2 + x₀) : ℝ) : ℂ) := by
      rw [map_sub, map_mul, map_ofNat, Complex.conj_ofReal, hzc]
      calc -z₀ * (z₀ ^ 2 - (x₁ : ℂ) * z₀ + (x₀ : ℂ)) * (2 * (-z₀) - (x₁ : ℂ))
          = 2 * (z₀ ^ 2) ^ 2 - ((x₁ : ℂ) ^ 2 - 2 * (x₀ : ℂ)) * z₀ ^ 2 +
              (x₁ : ℂ) * (-z₀ ^ 2 + (x₀ : ℂ)) * z₀ := by ring
        _ = ((ω₀ ^ 2 * (2 * (ω₀ ^ 2 - x₀) + x₁ ^ 2) : ℝ) : ℂ) +
              Complex.I * ((ω₀ * x₁ * (ω₀ ^ 2 + x₀) : ℝ) : ℂ) := by
            rw [hz₀_sq]; dsimp [z₀]; push_cast; ring
    rw [heq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hS_norm : ∀ p q : ℝ,
      let S : ℂ := (p : ℂ) * z₀ - (q : ℂ)
      S * starRingEnd ℂ S = ((p ^ 2 * ω₀ ^ 2 + q ^ 2 : ℝ) : ℂ) := fun p q ↦ by
    dsimp only
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hzc]
    calc ((p : ℂ) * z₀ - (q : ℂ)) * ((p : ℂ) * (-z₀) - (q : ℂ))
        = -(p : ℂ) ^ 2 * z₀ ^ 2 + (q : ℂ) ^ 2 := by ring
      _ = ((p ^ 2 * ω₀ ^ 2 + q ^ 2 : ℝ) : ℂ) := by rw [hz₀_sq]; push_cast; ring
  have hS_re : ∀ p q : ℝ,
      (z₀ * ((p : ℂ) * z₀ - (q : ℂ)) * (p : ℂ)).re = -(ω₀ ^ 2 * p ^ 2) := fun p q ↦ by
    have heq : z₀ * ((p : ℂ) * z₀ - (q : ℂ)) * (p : ℂ) =
        ((-(ω₀ ^ 2 * p ^ 2) : ℝ) : ℂ) - Complex.I * ((p * q * ω₀ : ℝ) : ℂ) := by
      calc z₀ * ((p : ℂ) * z₀ - (q : ℂ)) * (p : ℂ)
          = (p : ℂ) ^ 2 * z₀ ^ 2 - (p : ℂ) * (q : ℂ) * z₀ := by ring
        _ = ((-(ω₀ ^ 2 * p ^ 2) : ℝ) : ℂ) - Complex.I * ((p * q * ω₀ : ℝ) : ℂ) := by
            rw [hz₀_sq]; dsimp [z₀]; push_cast; ring
    rw [heq]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hR_split : (-z₀ * R₀ * starRingEnd ℂ dR₀).re =
      ((ω₀ ^ 2 - β₀) ^ 2 + β₁ ^ 2 * ω₀ ^ 2) *
        (-z₀ * P₁ * starRingEnd ℂ (2 * z₀ - (α₁ : ℂ))).re +
      ((ω₀ ^ 2 - α₀) ^ 2 + α₁ ^ 2 * ω₀ ^ 2) *
        (-z₀ * P₂ * starRingEnd ℂ (2 * z₀ - (β₁ : ℂ))).re := by
    have hfac : -z₀ * R₀ * starRingEnd ℂ dR₀ =
        (((ω₀ ^ 2 - β₀) ^ 2 + β₁ ^ 2 * ω₀ ^ 2 : ℝ) : ℂ) *
          (-z₀ * P₁ * starRingEnd ℂ (2 * z₀ - (α₁ : ℂ))) +
        (((ω₀ ^ 2 - α₀) ^ 2 + α₁ ^ 2 * ω₀ ^ 2 : ℝ) : ℂ) *
          (-z₀ * P₂ * starRingEnd ℂ (2 * z₀ - (β₁ : ℂ))) := by
      have hn1 := hP_norm α₀ α₁
      have hn2 := hP_norm β₀ β₁
      dsimp only at hn1 hn2
      calc -z₀ * (P₁ * P₂) * starRingEnd ℂ ((2 * z₀ - (α₁ : ℂ)) * P₂ + P₁ * (2 * z₀ - (β₁ : ℂ)))
          = (P₂ * starRingEnd ℂ P₂) * (-z₀ * P₁ * starRingEnd ℂ (2 * z₀ - (α₁ : ℂ))) +
            (P₁ * starRingEnd ℂ P₁) * (-z₀ * P₂ * starRingEnd ℂ (2 * z₀ - (β₁ : ℂ))) := by
              simp only [map_add, map_mul]; ring
        _ = _ := by rw [hn1, hn2]
    rw [hfac, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hS_split : (z₀ * S₀ * starRingEnd ℂ dS₀).re =
      (c ^ 2 * ω₀ ^ 2 + d ^ 2) * (z₀ * S₁ * (a : ℂ)).re +
      (a ^ 2 * ω₀ ^ 2 + b ^ 2) * (z₀ * S₂ * (c : ℂ)).re := by
    have hfac : z₀ * S₀ * starRingEnd ℂ dS₀ =
        ((c ^ 2 * ω₀ ^ 2 + d ^ 2 : ℝ) : ℂ) * (z₀ * S₁ * (a : ℂ)) +
        ((a ^ 2 * ω₀ ^ 2 + b ^ 2 : ℝ) : ℂ) * (z₀ * S₂ * (c : ℂ)) := by
      have hn1 := hS_norm a b
      have hn2 := hS_norm c d
      dsimp only at hn1 hn2
      calc z₀ * (S₁ * S₂) * starRingEnd ℂ ((a : ℂ) * S₂ + S₁ * (c : ℂ))
          = (S₂ * starRingEnd ℂ S₂) * (z₀ * S₁ * (a : ℂ)) +
            (S₁ * starRingEnd ℂ S₁) * (z₀ * S₂ * (c : ℂ)) := by
              simp only [map_add, map_mul, Complex.conj_ofReal]; ring
        _ = _ := by rw [hn1, hn2]
    rw [hfac, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hτ_zero : ((τ₀ : ℂ) * (cournotQ a b c d ω₀ : ℂ) * z₀).re = 0 := by
    have heq : (τ₀ : ℂ) * (cournotQ a b c d ω₀ : ℂ) * z₀ =
        Complex.I * ((τ₀ * cournotQ a b c d ω₀ * ω₀ : ℝ) : ℂ) := by
      dsimp [z₀]; push_cast; ring
    rw [heq]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self]
  have hre_total : (-(dτ * starRingEnd ℂ dz)).re =
      ω₀ ^ 2 * deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (ω₀ ^ 2) := by
    rw [hprod, Complex.add_re, Complex.sub_re, hτ_zero, sub_zero, hR_split, hS_split,
      hP_re α₀ α₁, hP_re β₀ β₁, hS_re a b, hS_re c d, hd_val]
    ring
  have hre_pos : 0 < (-(dτ * starRingEnd ℂ dz)).re := by
    rw [hre_total]
    exact mul_pos (sq_pos_of_pos hω) hderiv
  have hdz_ne : dz ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero, neg_zero, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hmul : dz * starRingEnd ℂ dz = (Complex.normSq dz : ℂ) := Complex.mul_conj dz
  have hnz : (Complex.normSq dz : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hdz_ne).ne'
  have hdiv : -(dτ / dz) = (-(dτ * starRingEnd ℂ dz)) * ((Complex.normSq dz)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv]
    apply (mul_left_inj' hdz_ne).mp
    calc -(dτ / dz) * dz = -dτ := by rw [neg_mul, div_mul_cancel₀ _ hdz_ne]
      _ = -((dτ * (dz * starRingEnd ℂ dz)) * (Complex.normSq dz : ℂ)⁻¹) := by
          rw [hmul, mul_assoc, mul_inv_cancel₀ hnz, mul_one]
      _ = (-(dτ * starRingEnd ℂ dz)) * (Complex.normSq dz : ℂ)⁻¹ * dz := by ring
  refine ⟨hdz_ne, ?_⟩
  rw [hdiv, Complex.re_mul_ofReal]
  exact mul_pos hre_pos (inv_pos.mpr (Complex.normSq_pos.mpr hdz_ne))

/-! ### 3. General $D$-Partition Stability Criteria (Proposition `theorem_gral`) -/

/-- Delay-independent stability criterion: if $(A, B)$ is Hurwitz stable at $\tau = 0$, has
characteristic quasi-polynomial equal to `cournotQuasipoly`, and the frequency polynomial
$P(\omega)$ has no nonzero real roots, then $(A, B)$ is delay-independent stable. -/
theorem isDelayIndepStable_of_forall_cournotPoly_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {α₀ α₁ β₀ β₁ a b c d : ℝ}
    (h0 : (A + B).IsHurwitzStable)
    (hq : ∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z)
    (hno : ∀ ω : ℝ, ω ≠ 0 → cournotPoly α₀ α₁ β₀ β₁ a b c d ω ≠ 0) :
    IsDelayIndepStable A B := by
  refine isDelayIndepStable_of_forall_imag_ne_zero h0 fun ω τ hτ hzero ↦ ?_
  rcases eq_or_ne ω 0 with rfl | hω
  · simp only [Complex.ofReal_zero, mul_zero] at hzero
    exact isDelayAsympStable_zero_eval_zero_ne_zero ((isDelayAsympStable_zero_iff A B).mpr h0) τ
      hzero
  · rw [hq] at hzero
    exact hno ω hω (cournotPoly_eq_zero_of_quasipoly_mul_I_eq_zero hzero)

/-- Delay-dependent stability from a nondegenerate positive frequency root: if $(A, B)$ is Hurwitz
stable at $\tau = 0$, has characteristic quasi-polynomial equal to `cournotQuasipoly`, and
there exists $\omega_0 > 0$ with $P(\omega_0) = 0$ and $Q(\omega_0) \ne 0$, then $(A, B)$ has a
critical imaginary-axis crossing delay $\tau_0 \in (0, 2\pi/\omega_0)$ and is delay-dependent
stable. -/
theorem isDelayDepStable_of_cournotPoly_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {α₀ α₁ β₀ β₁ a b c d ω₀ : ℝ}
    (h0 : (A + B).IsHurwitzStable)
    (hq : ∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z)
    (hω : 0 < ω₀) (hP : cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0)
    (hQ : cournotQ a b c d ω₀ ≠ 0) :
    IsDelayDepStable A B ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 2 * Real.pi / ω₀ ∧
        delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
  have h0_st : IsDelayAsympStable A B 0 := (isDelayAsympStable_zero_iff A B).mpr h0
  have hq0_ne : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d 0 (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    rw [← hq 0 (Complex.I * (ω₀ : ℂ))]
    intro hz
    have hre := h0_st (Complex.I * (ω₀ : ℂ)) hz
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, lt_self_iff_false] at hre
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, _, _, hq_zero⟩ :=
    exists_delay_of_cournotPoly_eq_zero hω hP hQ hq0_ne
  have hq_zero' : delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by rwa [hq]
  have hnot : ¬ IsDelayAsympStable A B τ₀ := fun hst ↦ by
    have hre := hst _ hq_zero'
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, lt_self_iff_false] at hre
  exact ⟨⟨h0_st, τ₀, hτ₀_pos, hnot⟩, τ₀, hτ₀_pos, hτ₀_lt, hq_zero'⟩

/-- Transverse delay-dependent stability criterion: if $(A, B)$ is Hurwitz stable at $\tau = 0$,
has characteristic quasi-polynomial equal to `cournotQuasipoly`, and there exists $\omega_0 > 0$
with $P(\omega_0) = 0$, $Q(\omega_0) \ne 0$, and positive crossing derivative
$\frac{d}{du}\bigl(\Phi(\sqrt{u})^2 + \Theta(\sqrt{u})^2 - Q(\sqrt{u})\bigr)
\big|_{u = \omega_0^2} > 0$, then $(A, B)$ has a critical crossing delay $\tau_0 \in (0, 2\pi/
\omega_0)$ with $\mathrm{Re}(-(\partial_\tau q / \partial_\lambda q)) > 0$ and is delay-dependent
stable. -/
theorem isDelayDepStable_of_cournotPoly_crossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {α₀ α₁ β₀ β₁ a b c d ω₀ : ℝ}
    (h0 : (A + B).IsHurwitzStable)
    (hq : ∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z)
    (hω : 0 < ω₀) (hP : cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0)
    (hQ : cournotQ a b c d ω₀ ≠ 0)
    (hderiv : 0 < deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (ω₀ ^ 2)) :
    IsDelayDepStable A B ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 2 * Real.pi / ω₀ ∧
        delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
  have h0_st : IsDelayAsympStable A B 0 := (isDelayAsympStable_zero_iff A B).mpr h0
  have hq0_ne : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d 0 (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    rw [← hq 0 (Complex.I * (ω₀ : ℂ))]
    intro hz
    have hre := h0_st (Complex.I * (ω₀ : ℂ)) hz
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, lt_self_iff_false] at hre
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, _, _, hq_zero⟩ :=
    exists_delay_of_cournotPoly_eq_zero hω hP hQ hq0_ne
  obtain ⟨hdz_ne, hcross⟩ :=
    re_neg_div_cournotQuasipoly_pos_of_deriv_reducedPoly_pos hω hQ hq_zero hderiv
  let z₀ := Complex.I * (ω₀ : ℂ)
  let dz := (2 * z₀ - (α₁ : ℂ)) * (z₀ ^ 2 - (β₁ : ℂ) * z₀ + (β₀ : ℂ)) +
    (z₀ ^ 2 - (α₁ : ℂ) * z₀ + (α₀ : ℂ)) * (2 * z₀ - (β₁ : ℂ)) -
    (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-(τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) *
        ((c : ℂ) * z₀ - (d : ℂ)) +
      Complex.exp (-z₀ * (τ₀ : ℂ)) * (a : ℂ) * ((c : ℂ) * z₀ - (d : ℂ)) +
      Complex.exp (-z₀ * (τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) * (c : ℂ))
  let dτ := z₀ * Complex.exp (-z₀ * (τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) *
    ((c : ℂ) * z₀ - (d : ℂ))
  have hq_z : HasDerivAt (delayCharQuasipoly A B τ₀) dz z₀ := by
    have hfn : delayCharQuasipoly A B τ₀ = cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ :=
      funext (hq τ₀)
    rw [hfn]
    exact hasDerivAt_cournotQuasipoly_z α₀ α₁ β₀ β₁ a b c d τ₀ z₀
  have hq_τ : HasDerivAt (fun τ ↦ delayCharQuasipoly A B τ z₀) dτ τ₀ := by
    have hfn : (fun τ ↦ delayCharQuasipoly A B τ z₀) =
        fun τ ↦ cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z₀ :=
      funext fun τ ↦ hq τ z₀
    rw [hfn]
    exact hasDerivAt_cournotQuasipoly_tau α₀ α₁ β₀ β₁ a b c d τ₀ z₀
  have hq_zero' : delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
    rwa [hq]
  exact ⟨isDelayDepStable_of_transverse_crossing h0 hτ₀_pos.le hq_z hq_τ hq_zero' hdz_ne hcross,
    τ₀, hτ₀_pos, hτ₀_lt, hq_zero'⟩

private lemma sum_sq_pos_of_duopoly_block {k₁ k₃ q F'' x p₀ p₁ p₂ m ω : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₃ : k₃ ≠ 0) (hq : q ≠ 0) (hF : F'' ≠ 0)
    (hx : x ≠ 0) (hp₁ : p₁ ≠ 0) (hm : m * (p₀ + x * p₁) ≠ 0) (hω : ω ≠ 0) :
    0 < (k₁ * (-q * F'' * (x * p₁) * (p₀ + x * p₁) + m * (p₁ + x * p₂))) ^ 2 * ω ^ 2 +
      (-k₁ * k₃ * q * F'' * m * (p₁ + x * p₂)) ^ 2 := by
  set a : ℝ := k₁ * (-q * F'' * (x * p₁) * (p₀ + x * p₁) + m * (p₁ + x * p₂))
  set b : ℝ := -k₁ * k₃ * q * F'' * m * (p₁ + x * p₂)
  have hm' : m ≠ 0 := (mul_ne_zero_iff.mp hm).1
  have hg' : p₀ + x * p₁ ≠ 0 := (mul_ne_zero_iff.mp hm).2
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ ?_
  have ha_sq_nn : 0 ≤ a ^ 2 * ω ^ 2 := by positivity
  have hb_sq_nn : 0 ≤ b ^ 2 := sq_nonneg b
  have ha_zero : a = 0 := by
    have h1 : a ^ 2 * ω ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact sq_eq_zero_iff.mp h
    · exact absurd (sq_eq_zero_iff.mp h) hω
  have hb_zero : b = 0 := sq_eq_zero_iff.mp (by linarith : b ^ 2 = 0)
  have hcoef_b : -k₁ * k₃ * q * F'' * m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk₁) hk₃) hq) hF) hm'
  have hp12 : p₁ + x * p₂ = 0 := (mul_eq_zero.mp hb_zero).resolve_left hcoef_b
  have ha_prod : k₁ * (-q * F'' * (x * p₁) * (p₀ + x * p₁)) = 0 := by
    simpa only [a, hp12, mul_zero, add_zero] using ha_zero
  have hcoef_a : k₁ * (-q * F'' * (x * p₁) * (p₀ + x * p₁)) ≠ 0 :=
    mul_ne_zero hk₁ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) hF)
      (mul_ne_zero hx hp₁)) hg')
  exact hcoef_a ha_prod

/-- Automatic positivity of `cournotQ` at nonzero frequencies $\omega \ne 0$ for any regular
`Papers.«arxiv-2103.02719».Duopoly` equilibrium point (`x₁, x₂, p₁, F₁'', F₂'', q₁, q₂, k_j,
m₁ g₁, m₂ g₂ ≠ 0`). -/
theorem cournotQ_duopoly_pos (D : Duopoly) (x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' ω : ℝ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hF₁ : F₁'' ≠ 0) (hF₂ : F₂'' ≠ 0)
    (hq₁ : D.auditProb₁ ≠ 0) (hq₂ : D.auditProb₂ ≠ 0)
    (hk₁ : D.speed₁ ≠ 0) (hk₂ : D.speed₂ ≠ 0) (hk₃ : D.speed₃ ≠ 0) (hk₄ : D.speed₄ ≠ 0)
    (hm₁ : (1 - D.auditProb₁ * D.taxRate - D.auditProb₁ * F₁') * (p₀ + x₁ * p₁) ≠ 0)
    (hm₂ : (1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂') * (p₀ + x₂ * p₁) ≠ 0)
    (hω : ω ≠ 0) :
    let A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
    let B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
    0 < cournotQ (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
      (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω := by
  dsimp only
  set A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
  set B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
  have ha_eq : A 0 1 = D.speed₁ * (-D.auditProb₁ * F₁'' * (x₁ * p₁) * (p₀ + x₁ * p₁) +
      (1 - D.auditProb₁ * D.taxRate - D.auditProb₁ * F₁') * (p₁ + x₁ * p₂)) := by
    simp only [A, Duopoly.linMatA_def, Matrix.of_apply]
  have hb_eq : A 0 1 * A 2 2 - A 2 1 * A 0 2 = -D.speed₁ * D.speed₃ * D.auditProb₁ * F₁'' *
      (1 - D.auditProb₁ * D.taxRate - D.auditProb₁ * F₁') * (p₁ + x₁ * p₂) := by
    simp only [A, Duopoly.linMatA_def, Matrix.of_apply]; ring
  have hc_eq : B 1 0 = D.speed₂ * (-D.auditProb₂ * F₂'' * (x₂ * p₁) * (p₀ + x₂ * p₁) +
      (1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂') * (p₁ + x₂ * p₂)) := by
    simp only [B, Duopoly.linMatB_def, Matrix.of_apply]
  have hd_eq : B 1 0 * A 3 3 - B 3 0 * A 1 3 = -D.speed₂ * D.speed₄ * D.auditProb₂ * F₂'' *
      (1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂') * (p₁ + x₂ * p₂) := by
    simp only [B, A, Duopoly.linMatB_def, Duopoly.linMatA_def, Matrix.of_apply]; ring
  rw [cournotQ_def, hb_eq, ha_eq, hd_eq, hc_eq]
  exact mul_pos
    (sum_sq_pos_of_duopoly_block hk₂ hk₄ hq₂ hF₂ hx₂ hp₁ hm₂ hω)
    (sum_sq_pos_of_duopoly_block hk₁ hk₃ hq₁ hF₁ hx₁ hp₁ hm₁ hω)

/-- `Papers.«arxiv-2103.02719».Duopoly` specialization of
`Papers.«arxiv-2103.02719».isDelayIndepStable_of_forall_cournotPoly_ne_zero`. -/
theorem isDelayIndepStable_duopoly_of_forall_cournotPoly_ne_zero (D : Duopoly)
    (x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' : ℝ)
    (h0 : (D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' +
      D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'').IsHurwitzStable)
    (hno : ∀ ω : ℝ, ω ≠ 0 →
      let A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
      let B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
      cournotPoly (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
        (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
        (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω ≠ 0) :
    IsDelayIndepStable (D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'')
      (D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'') :=
  isDelayIndepStable_of_forall_cournotPoly_ne_zero h0
    (D.delayCharQuasipoly_duopoly_eq x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'') hno

/-- `Papers.«arxiv-2103.02719».Duopoly` delay-dependent stability from a positive root
$\omega_0 > 0$ of $P(\omega_0) = 0$ at any regular equilibrium (`x₁, x₂, p₁, F₁'', F₂'', q₁, q₂,
k_j, m₁ g₁, m₂ g₂ ≠ 0`), deriving $Q(\omega_0) > 0$ automatically. -/
theorem isDelayDepStable_duopoly_of_cournotPoly_eq_zero (D : Duopoly)
    (x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' ω₀ : ℝ)
    (h0 : (D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' +
      D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'').IsHurwitzStable)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hF₁ : F₁'' ≠ 0) (hF₂ : F₂'' ≠ 0)
    (hq₁ : D.auditProb₁ ≠ 0) (hq₂ : D.auditProb₂ ≠ 0)
    (hk₁ : D.speed₁ ≠ 0) (hk₂ : D.speed₂ ≠ 0) (hk₃ : D.speed₃ ≠ 0) (hk₄ : D.speed₄ ≠ 0)
    (hm₁ : (1 - D.auditProb₁ * D.taxRate - D.auditProb₁ * F₁') * (p₀ + x₁ * p₁) ≠ 0)
    (hm₂ : (1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂') * (p₀ + x₂ * p₁) ≠ 0)
    (hω : 0 < ω₀)
    (hP : let A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
      let B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
      cournotPoly (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
        (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
        (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω₀ = 0) :
    IsDelayDepStable (D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'')
      (D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'') ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 2 * Real.pi / ω₀ ∧
        delayCharQuasipoly (D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'')
          (D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'') τ₀ (Complex.I * (ω₀ : ℂ)) = 0 :=
  isDelayDepStable_of_cournotPoly_eq_zero h0
    (D.delayCharQuasipoly_duopoly_eq x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'') hω hP
    (cournotQ_duopoly_pos D x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' ω₀
      hx₁ hx₂ hp₁ hF₁ hF₂ hq₁ hq₂ hk₁ hk₂ hk₃ hk₄ hm₁ hm₂ hω.ne').ne'

/-- `Papers.«arxiv-2103.02719».Duopoly` specialization of
`Papers.«arxiv-2103.02719».isDelayDepStable_of_cournotPoly_crossing`. -/
theorem isDelayDepStable_duopoly_of_cournotPoly_crossing (D : Duopoly)
    (x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' ω₀ : ℝ)
    (h0 : (D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' +
      D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'').IsHurwitzStable)
    (hω : 0 < ω₀)
    (hP : let A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
      let B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
      cournotPoly (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
        (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
        (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω₀ = 0)
    (hQ : let A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
      let B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
      cournotQ (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3) ω₀ ≠ 0)
    (hderiv : let A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
      let B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
      0 < deriv (cournotReducedPoly (A 0 0 * A 2 2 - A 0 2 * A 2 0) (A 0 0 + A 2 2)
        (A 1 1 * A 3 3 - A 1 3 * A 3 1) (A 1 1 + A 3 3)
        (A 0 1) (A 0 1 * A 2 2 - A 2 1 * A 0 2)
        (B 1 0) (B 1 0 * A 3 3 - B 3 0 * A 1 3)) (ω₀ ^ 2)) :
    IsDelayDepStable (D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'')
      (D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'') :=
  (isDelayDepStable_of_cournotPoly_crossing h0
    (D.delayCharQuasipoly_duopoly_eq x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'')
    hω hP hQ hderiv).1

end Papers.arxiv_2103_02719

end
