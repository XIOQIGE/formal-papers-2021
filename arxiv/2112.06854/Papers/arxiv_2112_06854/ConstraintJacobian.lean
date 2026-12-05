module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Shafaet Islam, Qiqi Wang,
   "Scheduled Relaxation Jacobi schemes for non-elliptic partial differential equations",
   arXiv:2112.06854v1, https://arxiv.org/abs/2112.06854. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2112_06854.EllipseOptimization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Derivation of Constraint Jacobian for Optimization Routine (`appendix1-jacobian.tex`)

Formalization of Appendix A (*Derivation of Constraint Jacobian for Optimization Routine*) of
Mohammad Shafaet Islam and Qiqi Wang, *"Scheduled Relaxation Jacobi schemes for non-elliptic
partial differential equations"* (`arXiv:2112.06854v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2112.06854».srjFactorRe`, `Papers.«arxiv-2112.06854».srjFactorIm`,
  `Papers.«arxiv-2112.06854».srjFactor_eq_re_add_im_mul_I`,
  `Papers.«arxiv-2112.06854».srjAmplificationPoly_ofFn_eval`,
  `Papers.«arxiv-2112.06854».srjAmplificationPoly_ofFn_eval_eq_prod_re_im`,
  `Papers.«arxiv-2112.06854».norm_sq_srjAmplificationPoly_ofFn_eval`,
  `Papers.«arxiv-2112.06854».srjSmoothConstraint_eq_re_im_sq`:
  Cartesian factor decomposition $A_i + i B_i$ and real/imaginary constraint expansion
  (`eqn:amplification-complex`, `eqn:constraint-2`).
- `Papers.«arxiv-2112.06854».srjFactorMag`, `Papers.«arxiv-2112.06854».srjCumMag`,
  `Papers.«arxiv-2112.06854».srjCumMag_eq_norm`, `Papers.«arxiv-2112.06854».srjFactorAtanPhase`,
  `Papers.«arxiv-2112.06854».srjCumAtanPhase`, `Papers.«arxiv-2112.06854».srjFactorArgPhase`,
  `Papers.«arxiv-2112.06854».srjCumArgPhase`,
  `Papers.«arxiv-2112.06854».re_srjAmplificationPoly_eq_cumMag_mul_cos_argPhase`,
  `Papers.«arxiv-2112.06854».im_srjAmplificationPoly_eq_cumMag_mul_sin_argPhase`,
  `Papers.«arxiv-2112.06854».srjCumAtanPhase_eq_cumArgPhase_of_pos`,
  `Papers.«arxiv-2112.06854».srjAtanPhase_quadrant_counterexample`:
  Polar magnitude/phase decomposition (`eqn:ci`–`eqn:im_g`), four-quadrant Euler decomposition,
  right half-plane agreement with $\arctan(B_i/A_i)$, and quadrant counterexample when $A_i < 0$.
- `Papers.«arxiv-2112.06854».hasDerivAt_srjFactorMag`,
  `Papers.«arxiv-2112.06854».hasDerivAt_srjCumMag_coord`,
  `Papers.«arxiv-2112.06854».hasDerivAt_srjCumAtanPhase_coord`,
  `Papers.«arxiv-2112.06854».srjLiteralAtanDeriv`,
  `Papers.«arxiv-2112.06854».srjAtanPhase_deriv_sign_counterexample`:
  Exact polar derivatives (`eqn:dDstar_dwj`, repaired `eqn:dthetastar_dwj`) and counterexample to
  the `+` sign in `eqn:dthetastar_dwj`.
- `Papers.«arxiv-2112.06854».srjPolarAlgorithm`,
  `Papers.«arxiv-2112.06854».srjPolarAlgorithm_eq_exact_partial`,
  `Papers.«arxiv-2112.06854».hasDerivAt_srjSmoothConstraint_weight`,
  `Papers.«arxiv-2112.06854».hasDerivAt_srjSmoothConstraint_bound`,
  `Papers.«arxiv-2112.06854».hasFDerivAt_srjSmoothConstraint`,
  `Papers.«arxiv-2112.06854».fderiv_srjSmoothConstraint_apply`:
  5-step polar Jacobian assembly (`eqn:re_g_deriv`, `eqn:im_g_deriv`, `eqn:jacobian-terms`),
  cancellation of $\theta^*$ and $\partial \theta^*/\partial \omega_j$ whenever $C_j \ne 0$, and
  unconditional Fréchet derivative of $c_z(\omega, \bar{g})$ (`eqn:jacobian-vector`).

## Source correspondence

- `appendix1-jacobian.tex`
  (`\label{sec:appendix1-jacobian-derivation}`):
  - `\label{eqn:amplification-complex}`, `\label{eqn:constraint-2}`: `srjFactorRe`, `srjFactorIm`,
    `srjFactor_eq_re_add_im_mul_I`, `srjAmplificationPoly_ofFn_eval_eq_prod_re_im`,
    `norm_sq_srjAmplificationPoly_ofFn_eval`, `srjSmoothConstraint_eq_re_im_sq`.
  - `\label{eqn:ci}`, `\label{eqn:thetai}`, `\label{eqn:dstar}`, `\label{eqn:thetastar}`,
    `\label{eqn:re_g}`, `\label{eqn:im_g}`: `srjFactorMag`, `srjCumMag`, `srjCumMag_eq_norm`,
    `srjFactorAtanPhase`, `srjCumAtanPhase`, `srjFactorArgPhase`, `srjCumArgPhase`,
    `re_srjAmplificationPoly_eq_cumMag_mul_cos_argPhase`,
    `im_srjAmplificationPoly_eq_cumMag_mul_sin_argPhase`,
    `srjCumAtanPhase_eq_cumArgPhase_of_pos`, `re_im_srjAmplificationPoly_eq_atanPhase_of_pos`,
    `srjAtanPhase_quadrant_counterexample`.
  - `\label{eqn:dDstar_dwj}`, `\label{eqn:dthetastar_dwj}`: `hasDerivAt_srjFactorMag`,
    `srjCumMagDeriv`, `hasDerivAt_srjCumMag_coord`, `hasDerivAt_srjFactorAtanPhase`,
    `hasDerivAt_srjCumAtanPhase_coord`, `srjLiteralAtanDeriv`,
    `srjAtanPhase_deriv_sign_counterexample`.
  - `\label{eqn:jacobian-vector}`, `\label{eqn:jacobian-terms}`, `\label{eqn:re_g_deriv}`,
    `\label{eqn:im_g_deriv}`: `hasDerivAt_re_im_srjAmplificationPoly_of_pos`, `srjPolarReDeriv`,
    `srjPolarImDeriv`, `srjPolarAlgorithm`, `srjPolarAlgorithm_eq_neg_two_mul`,
    `srjPolarAlgorithm_eq_exact_partial`, `hasDerivAt_srjSmoothConstraint_weight`,
    `hasDerivAt_srjSmoothConstraint_bound`, `hasFDerivAt_srjSmoothConstraint`,
    `fderiv_srjSmoothConstraint_apply`.

-/

public section

open Polynomial
open scoped Topology

namespace Papers.arxiv_2112_06854

/-! ### 1. Factor Cartesian Components & Constraint Decomposition (Eqs. 33–36) -/

section CartesianDecomposition

/-- Real part $A_i = (1 - \omega_i) + \omega_i \mathrm{Re}(\lambda)$ (`eqn:amplification-complex`).
-/
def srjFactorRe (z : ℂ) (w : ℝ) : ℝ := (1 - w) + w * z.re

theorem srjFactorRe_def (z : ℂ) (w : ℝ) : srjFactorRe z w = (1 - w) + w * z.re := by rfl

/-- Imaginary part $B_i = \omega_i \mathrm{Im}(\lambda)$ (`eqn:amplification-complex`). -/
def srjFactorIm (z : ℂ) (w : ℝ) : ℝ := w * z.im

theorem srjFactorIm_def (z : ℂ) (w : ℝ) : srjFactorIm z w = w * z.im := by rfl

/-- Single complex SRJ factor $(1 - \omega) + \omega z = A + i B$ (`eqn:amplification-complex`). -/
theorem srjFactor_eq_re_add_im_mul_I (z : ℂ) (w : ℝ) :
    (1 - (w : ℂ)) + (w : ℂ) * z = (srjFactorRe z w : ℂ) + (srjFactorIm z w : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [srjFactorRe_def, srjFactorIm_def]

theorem srjFactor_re (z : ℂ) (w : ℝ) : ((1 - (w : ℂ)) + (w : ℂ) * z).re = srjFactorRe z w := by
  simp [srjFactorRe_def]

theorem srjFactor_im (z : ℂ) (w : ℝ) : ((1 - (w : ℂ)) + (w : ℂ) * z).im = srjFactorIm z w := by
  simp [srjFactorIm_def]

/-- Evaluation of `srjAmplificationPoly` on a schedule `ω : Fin M → ℝ` as a `Fin M` product. -/
theorem srjAmplificationPoly_ofFn_eval (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    (srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z =
      ∏ i : Fin M, ((1 - (ω i : ℂ)) + (ω i : ℂ) * z) := by
  rw [srjAmplificationPoly_eval, List.map_map, List.map_ofFn, List.prod_ofFn]; rfl

/-- Equation `(34)` (`eqn:amplification-complex`): $G_M(\lambda) = \prod_{i=1}^M (A_i + i B_i)$. -/
theorem srjAmplificationPoly_ofFn_eval_eq_prod_re_im (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    (srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z =
      ∏ i : Fin M, ((srjFactorRe z (ω i) : ℂ) + (srjFactorIm z (ω i) : ℂ) * Complex.I) := by
  rw [srjAmplificationPoly_ofFn_eval]
  exact Finset.prod_congr rfl fun i _ ↦ srjFactor_eq_re_add_im_mul_I z (ω i)

/-- Squared modulus factorization $\|G_M(z; \omega)\|^2 = \prod_{i=1}^M (A_i^2 + B_i^2)$. -/
theorem norm_sq_srjAmplificationPoly_ofFn_eval (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    ‖(srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z‖ ^ 2 =
      ∏ i : Fin M, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2) := by
  rw [srjAmplificationPoly_ofFn_eval_eq_prod_re_im, ← Complex.normSq_eq_norm_sq, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ Complex.normSq_add_mul_I _ _

/-- Equation `(36)` (`eqn:constraint-2`): $c(\omega, \bar{g}) = \bar{g}^2 - \mathrm{Re}(G_M)^2 -
\mathrm{Im}(G_M)^2$, together with $\|G_M\|^2 = \prod_{i=1}^M (A_i^2 + B_i^2)$. -/
theorem srjSmoothConstraint_eq_re_im_sq (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (g : ℝ) :
    let G := (srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z
    srjSmoothConstraint M z (ω, g) = g ^ 2 - G.re ^ 2 - G.im ^ 2 ∧
      ‖G‖ ^ 2 = ∏ i : Fin M, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2) := by
  refine ⟨?_, norm_sq_srjAmplificationPoly_ofFn_eval M z ω⟩
  rw [srjSmoothConstraint_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Polynomial expansion of `srjSmoothConstraint` in the real coordinates $(\omega, \bar{g})$. -/
theorem srjSmoothConstraint_eq_prod_re_im_sq (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (g : ℝ) :
    srjSmoothConstraint M z (ω, g) =
      g ^ 2 - ∏ i : Fin M, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2) := by
  rw [srjSmoothConstraint_def, norm_sq_srjAmplificationPoly_ofFn_eval]

end CartesianDecomposition

/-! ### 2. Polar Magnitude & Phase Decomposition + Errata #3a (Eqs. 38–44) -/

section PolarDecompositionAndQuadrantErrata

/-- Equation `(39)` (`eqn:ci`): single-factor polar magnitude $C_i = \sqrt{A_i^2 + B_i^2}$. -/
noncomputable def srjFactorMag (z : ℂ) (w : ℝ) : ℝ :=
  Real.sqrt (srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2)

theorem srjFactorMag_def (z : ℂ) (w : ℝ) :
    srjFactorMag z w = Real.sqrt (srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2) := by rfl

theorem srjFactorMag_nonneg (z : ℂ) (w : ℝ) : 0 ≤ srjFactorMag z w := Real.sqrt_nonneg _

theorem srjFactorMag_sq (z : ℂ) (w : ℝ) :
    srjFactorMag z w ^ 2 = srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `srjFactorMag z w` equals the complex modulus $\|(1 - \omega) + \omega z\|$. -/
theorem srjFactorMag_eq_norm (z : ℂ) (w : ℝ) :
    srjFactorMag z w = ‖(1 - (w : ℂ)) + (w : ℂ) * z‖ := by
  rw [srjFactor_eq_re_add_im_mul_I, Complex.norm_def, Complex.normSq_add_mul_I, srjFactorMag_def]

/-- Equation `(41)` (`eqn:dstar`): cumulative polar magnitude $D^* = \prod_{i=1}^M C_i$. -/
noncomputable def srjCumMag (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) : ℝ :=
  ∏ i : Fin M, srjFactorMag z (ω i)

theorem srjCumMag_def (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    srjCumMag M z ω = ∏ i : Fin M, srjFactorMag z (ω i) := by rfl

/-- Cumulative magnitude $D^*$ equals the modulus $\|G_M(z; \omega)\|$ (`eqn:dstar`). -/
theorem srjCumMag_eq_norm (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    srjCumMag M z ω = ‖(srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z‖ := by
  rw [srjCumMag_def, srjAmplificationPoly_ofFn_eval, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ srjFactorMag_eq_norm z (ω i)

/-- Equation `(40)` (`eqn:thetai`): literal inverse-tangent phase
$\theta_i = \arctan(B_i / A_i)$. -/
noncomputable def srjFactorAtanPhase (z : ℂ) (w : ℝ) : ℝ :=
  Real.arctan (srjFactorIm z w / srjFactorRe z w)

theorem srjFactorAtanPhase_def (z : ℂ) (w : ℝ) :
    srjFactorAtanPhase z w = Real.arctan (srjFactorIm z w / srjFactorRe z w) := by rfl

/-- Equation `(42)` (`eqn:thetastar`) with literal `arctan` phases:
$\theta_{\mathrm{atan}}^* = \sum_{i=1}^M \arctan(B_i / A_i)$. -/
noncomputable def srjCumAtanPhase (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, srjFactorAtanPhase z (ω i)

theorem srjCumAtanPhase_def (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    srjCumAtanPhase M z ω = ∑ i : Fin M, srjFactorAtanPhase z (ω i) := by rfl

/-- Repaired four-quadrant factor phase
$\theta_i^{\mathrm{arg}} = \arg((1 - \omega_i) + \omega_i z)$ for Equation `(40)` (`eqn:thetai`). -/
noncomputable def srjFactorArgPhase (z : ℂ) (w : ℝ) : ℝ :=
  Complex.arg ((1 - (w : ℂ)) + (w : ℂ) * z)

theorem srjFactorArgPhase_def (z : ℂ) (w : ℝ) :
    srjFactorArgPhase z w = Complex.arg ((1 - (w : ℂ)) + (w : ℂ) * z) := by rfl

/-- Cumulative four-quadrant phase $\theta_{\mathrm{arg}}^* = \sum_{i=1}^M \arg((1 - \omega_i) +
\omega_i z)$ (`eqn:thetastar`). -/
noncomputable def srjCumArgPhase (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, srjFactorArgPhase z (ω i)

theorem srjCumArgPhase_def (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    srjCumArgPhase M z ω = ∑ i : Fin M, srjFactorArgPhase z (ω i) := by rfl

/-- Unconditional polar factorization $G_M(z; \omega) = D^* e^{i \theta_{\mathrm{arg}}^*}$ (Appendix
A, line 49). -/
theorem srjAmplificationPoly_ofFn_eval_eq_polar (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    (srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z =
      (srjCumMag M z ω : ℂ) * Complex.exp ((srjCumArgPhase M z ω : ℂ) * Complex.I) := by
  rw [srjAmplificationPoly_ofFn_eval, srjCumMag_def, srjCumArgPhase_def]
  have hfac (i : Fin M) : (1 - (ω i : ℂ)) + (ω i : ℂ) * z =
      (srjFactorMag z (ω i) : ℂ) * Complex.exp ((srjFactorArgPhase z (ω i) : ℂ) * Complex.I) := by
    rw [srjFactorMag_eq_norm, srjFactorArgPhase_def, Complex.norm_mul_exp_arg_mul_I]
  simp_rw [hfac, Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1; rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]

private lemma srjPolar_eq_add_mul_I (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    (srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z =
      ((srjCumMag M z ω * Real.cos (srjCumArgPhase M z ω) : ℝ) : ℂ) +
        ((srjCumMag M z ω * Real.sin (srjCumArgPhase M z ω) : ℝ) : ℂ) * Complex.I := by
  rw [srjAmplificationPoly_ofFn_eval_eq_polar, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.ofReal_mul]; ring

/-- Equation `(43)` (`eqn:re_g`): $\mathrm{Re}[G_M] = D^* \cos(\theta_{\mathrm{arg}}^*)$ holds
unconditionally for all schedules $\omega$ and complex points $z$. -/
theorem re_srjAmplificationPoly_eq_cumMag_mul_cos_argPhase (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    ((srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z).re =
      srjCumMag M z ω * Real.cos (srjCumArgPhase M z ω) := by
  rw [srjPolar_eq_add_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]; ring

/-- Equation `(44)` (`eqn:im_g`): $\mathrm{Im}[G_M] = D^* \sin(\theta_{\mathrm{arg}}^*)$ holds
unconditionally for all schedules $\omega$ and complex points $z$. -/
theorem im_srjAmplificationPoly_eq_cumMag_mul_sin_argPhase (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) :
    ((srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z).im =
      srjCumMag M z ω * Real.sin (srjCumArgPhase M z ω) := by
  rw [srjPolar_eq_add_mul_I]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

/-- On the right half-plane $A_i > 0$, $\arctan(B_i / A_i)$ agrees with `srjFactorArgPhase`. -/
theorem srjFactorAtanPhase_eq_argPhase_of_pos {z : ℂ} {w : ℝ} (hA : 0 < srjFactorRe z w) :
    srjFactorAtanPhase z w = srjFactorArgPhase z w := by
  rw [srjFactorAtanPhase_def, srjFactorArgPhase_def]
  let ζ : ℂ := (1 - (w : ℂ)) + (w : ℂ) * z
  have hre : 0 < ζ.re := by rwa [srjFactor_re]
  have habs : |Complex.arg ζ| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan (Complex.arg ζ) = srjFactorIm z w / srjFactorRe z w := by
    rw [Complex.tan_arg, srjFactor_im, srjFactor_re]
  exact Real.arctan_eq_of_tan_eq htan (abs_lt.mp habs)

/-- When $A_i > 0$ for every factor $i$, `srjCumAtanPhase` agrees with `srjCumArgPhase`. -/
theorem srjCumAtanPhase_eq_cumArgPhase_of_pos {M : ℕ} {z : ℂ} {ω : Fin M → ℝ}
    (hA : ∀ i : Fin M, 0 < srjFactorRe z (ω i)) :
    srjCumAtanPhase M z ω = srjCumArgPhase M z ω := by
  rw [srjCumAtanPhase_def, srjCumArgPhase_def]
  exact Finset.sum_congr rfl fun i _ ↦ srjFactorAtanPhase_eq_argPhase_of_pos (hA i)

/-- Equations `(43)`–`(44)` (`eqn:re_g`, `eqn:im_g`) hold with `srjCumAtanPhase` when $A_i > 0$. -/
theorem re_im_srjAmplificationPoly_eq_atanPhase_of_pos {M : ℕ} {z : ℂ} {ω : Fin M → ℝ}
    (hA : ∀ i : Fin M, 0 < srjFactorRe z (ω i)) :
    ((srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z).re =
        srjCumMag M z ω * Real.cos (srjCumAtanPhase M z ω) ∧
      ((srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z).im =
        srjCumMag M z ω * Real.sin (srjCumAtanPhase M z ω) := by
  rw [srjCumAtanPhase_eq_cumArgPhase_of_pos hA]
  exact ⟨re_srjAmplificationPoly_eq_cumMag_mul_cos_argPhase M z ω,
    im_srjAmplificationPoly_eq_cumMag_mul_sin_argPhase M z ω⟩

/-- **Errata #3a counterexample (`appendix1-jacobian.tex`, Equations `(40)`, `(43)`
`eqn:thetai`, `eqn:re_g`)**: at $M = 1$, $\omega_0 = 2 > 0$, and $z = 0$ ($A_0 = -1 < 0, B_0 = 0$),
$\mathrm{Re}[G_1(0; (2))] = -1$, whereas $D^* \cos(\theta_{\mathrm{atan}}^*) = 1 \ne
\mathrm{Re}[G_1(0; (2))]$. -/
theorem srjAtanPhase_quadrant_counterexample :
    let ω : Fin 1 → ℝ := fun _ ↦ 2
    srjFactorRe 0 (ω 0) = -1 ∧
      srjFactorIm 0 (ω 0) = 0 ∧
      ((srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval 0).re = -1 ∧
      srjCumMag 1 0 ω * Real.cos (srjCumAtanPhase 1 0 ω) = 1 ∧
      srjCumMag 1 0 ω * Real.cos (srjCumAtanPhase 1 0 ω) ≠
        ((srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval 0).re := by
  dsimp only
  have hre : ((srjAmplificationPoly ((List.ofFn (fun _ : Fin 1 ↦ (2 : ℝ))).map
      Complex.ofReal)).eval 0).re = -1 := by
    rw [srjAmplificationPoly_ofFn_eval, Fin.prod_univ_one]; norm_num
  have hpolar : srjCumMag 1 0 (fun _ : Fin 1 ↦ (2 : ℝ)) *
      Real.cos (srjCumAtanPhase 1 0 (fun _ : Fin 1 ↦ (2 : ℝ))) = 1 := by
    rw [srjCumMag_def, srjCumAtanPhase_def, Fin.prod_univ_one, Fin.sum_univ_one,
      srjFactorMag_def, srjFactorAtanPhase_def, srjFactorRe_def, srjFactorIm_def]; norm_num
  refine ⟨by norm_num [srjFactorRe_def], by norm_num [srjFactorIm_def], hre, hpolar, ?_⟩
  rw [hpolar, hre]; norm_num

end PolarDecompositionAndQuadrantErrata

/-! ### 3. Exact Polar Derivatives + Errata #3b (Eqs. 47–50) -/

section PolarDerivativesAndQuotientErrata

/-- Derivative $\frac{dA_j}{d\omega_j} = \mathrm{Re}(\lambda) - 1$ (Appendix A, line 82). -/
theorem hasDerivAt_srjFactorRe (z : ℂ) (w : ℝ) : HasDerivAt (srjFactorRe z) (z.re - 1) w := by
  have h := (hasDerivAt_const w (1 : ℝ)).add (hasDerivAt_mul_const (x := w) (z.re - 1))
  have heq : srjFactorRe z = ((fun _ : ℝ ↦ (1 : ℝ)) + fun t : ℝ ↦ t * (z.re - 1)) := by
    funext t; simp only [Pi.add_apply, srjFactorRe_def]; ring
  rw [heq]; exact h.congr_deriv (by ring)

/-- Derivative $\frac{dB_j}{d\omega_j} = \mathrm{Im}(\lambda)$ (Appendix A, line 82). -/
theorem hasDerivAt_srjFactorIm (z : ℂ) (w : ℝ) : HasDerivAt (srjFactorIm z) z.im w := by
  have heq : srjFactorIm z = fun t : ℝ ↦ t * z.im := by funext t; rw [srjFactorIm_def]
  rw [heq]; exact hasDerivAt_mul_const z.im

private lemma hasDerivAt_srjFactorMagSq (z : ℂ) (w : ℝ) :
    HasDerivAt (fun t ↦ srjFactorRe z t ^ 2 + srjFactorIm z t ^ 2)
      (2 * (srjFactorRe z w * (z.re - 1) + srjFactorIm z w * z.im)) w :=
  (((hasDerivAt_srjFactorRe z w).pow 2).add ((hasDerivAt_srjFactorIm z w).pow 2)).congr_deriv
    (by ring)

/-- Single-factor magnitude derivative $\frac{\partial C_j}{\partial \omega_j} =
\frac{A_j (x - 1) + B_j y}{C_j}$ whenever $C_j \ne 0$ (Appendix A, lines 78–80). -/
theorem hasDerivAt_srjFactorMag {z : ℂ} {w : ℝ} (hC : srjFactorMag z w ≠ 0) :
    HasDerivAt (srjFactorMag z)
      ((srjFactorRe z w * (z.re - 1) + srjFactorIm z w * z.im) / srjFactorMag z w) w := by
  have hsq_ne : srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2 ≠ 0 := fun h0 ↦
    hC (by rw [srjFactorMag_def, h0, Real.sqrt_zero])
  have h := (hasDerivAt_srjFactorMagSq z w).sqrt hsq_ne
  have heq : (fun t ↦ Real.sqrt (srjFactorRe z t ^ 2 + srjFactorIm z t ^ 2)) = srjFactorMag z := by
    funext t; rw [srjFactorMag_def]
  rw [heq, ← srjFactorMag_def] at h
  exact h.congr_deriv (mul_div_mul_left _ (srjFactorMag z w) two_ne_zero)

/-- Equation `(48)` (`eqn:dDstar_dwj`) expression for $\frac{\partial D^*}{\partial \omega_j}$. -/
noncomputable def srjCumMagDeriv (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (j : Fin M) : ℝ :=
  ((srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) / srjFactorMag z (ω j)) *
    ∏ i ∈ Finset.univ.erase j, srjFactorMag z (ω i)

theorem srjCumMagDeriv_def (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (j : Fin M) :
    srjCumMagDeriv M z ω j =
      ((srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) / srjFactorMag z (ω j)) *
        ∏ i ∈ Finset.univ.erase j, srjFactorMag z (ω i) := by rfl

/-- Equation `(48)` (`eqn:dDstar_dwj`): exact coordinate derivative of $D^*$ with respect to
$\omega_j$ when $C_j \ne 0$. -/
theorem hasDerivAt_srjCumMag_coord {M : ℕ} {z : ℂ} {ω : Fin M → ℝ} {j : Fin M}
    (hC : srjFactorMag z (ω j) ≠ 0) :
    HasDerivAt (fun t ↦ srjCumMag M z (Function.update ω j t))
      (((srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) / srjFactorMag z (ω j)) *
        ∏ i ∈ Finset.univ.erase j, srjFactorMag z (ω i)) (ω j) := by
  have hfun : (fun t ↦ srjCumMag M z (Function.update ω j t)) =
      fun t ↦ srjFactorMag z t * ∏ i ∈ Finset.univ.erase j, srjFactorMag z (ω i) := by
    funext t
    rw [srjCumMag_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]; exact (hasDerivAt_srjFactorMag hC).mul_const _

/-- Repaired quotient-rule derivative of a single `arctan` phase factor when $A_j \ne 0$. -/
theorem hasDerivAt_srjFactorAtanPhase {z : ℂ} {w : ℝ} (hA : srjFactorRe z w ≠ 0) :
    HasDerivAt (srjFactorAtanPhase z)
      ((srjFactorRe z w * z.im - srjFactorIm z w * (z.re - 1)) /
        (srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2)) w := by
  have hatan := ((hasDerivAt_srjFactorIm z w).div (hasDerivAt_srjFactorRe z w) hA).arctan
  have heq : (fun t ↦ Real.arctan ((srjFactorIm z / srjFactorRe z) t)) = srjFactorAtanPhase z := by
    funext t; rw [Pi.div_apply, srjFactorAtanPhase_def]
  rw [heq] at hatan
  have hdenom : srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2 ≠ 0 := by
    linarith [sq_pos_of_ne_zero hA, sq_nonneg (srjFactorIm z w)]
  refine hatan.congr_deriv ?_
  simp only [Pi.div_apply]; field_simp [hA, hdenom]

/-- Repaired Equation `(49)` (`eqn:dthetastar_dwj`): exact coordinate derivative of
`srjCumAtanPhase` with respect to $\omega_j$ when $A_j \ne 0$. -/
theorem hasDerivAt_srjCumAtanPhase_coord {M : ℕ} {z : ℂ} {ω : Fin M → ℝ} {j : Fin M}
    (hA : srjFactorRe z (ω j) ≠ 0) :
    HasDerivAt (fun t ↦ srjCumAtanPhase M z (Function.update ω j t))
      ((srjFactorRe z (ω j) * z.im - srjFactorIm z (ω j) * (z.re - 1)) /
        (srjFactorRe z (ω j) ^ 2 + srjFactorIm z (ω j) ^ 2)) (ω j) := by
  have hfun : (fun t ↦ srjCumAtanPhase M z (Function.update ω j t)) =
      fun t ↦ srjFactorAtanPhase z t + ∑ i ∈ Finset.univ.erase j, srjFactorAtanPhase z (ω i) := by
    funext t
    rw [srjCumAtanPhase_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]; exact (hasDerivAt_srjFactorAtanPhase hA).add_const _

/-- Algebraic simplification $A_j y - B_j (x - 1) = y$ in the repaired phase derivative. -/
theorem srjAtanPhase_deriv_eq_im_div_sq_sum (z : ℂ) (w : ℝ) :
    (srjFactorRe z w * z.im - srjFactorIm z w * (z.re - 1)) /
        (srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2) =
      z.im / (srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2) := by
  congr 1; rw [srjFactorRe_def, srjFactorIm_def]; ring

/-- Literal `+`-sign expression $\frac{A_j y + B_j (x - 1)}{A_j^2 + B_j^2}$ printed in Equation
`(49)` (`eqn:dthetastar_dwj`). -/
noncomputable def srjLiteralAtanDeriv (z : ℂ) (w : ℝ) : ℝ :=
  (srjFactorRe z w * z.im + srjFactorIm z w * (z.re - 1)) /
    (srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2)

theorem srjLiteralAtanDeriv_def (z : ℂ) (w : ℝ) :
    srjLiteralAtanDeriv z w =
      (srjFactorRe z w * z.im + srjFactorIm z w * (z.re - 1)) /
        (srjFactorRe z w ^ 2 + srjFactorIm z w ^ 2) := by rfl

/-- **Errata #3b counterexample (`appendix1-jacobian.tex`, Equation `(49)`
`eqn:dthetastar_dwj`)**: at $z = 2 + i$ and $w = 1/2$ ($A_0 = 3/2 > 0, B_0 = 1/2$),
`srjFactorAtanPhase z` has exact derivative $2/5$ at $w = 1/2$, whereas the literal `+`-sign
formula `srjLiteralAtanDeriv z (1 / 2)` equals $4/5 \ne 2/5$. -/
theorem srjAtanPhase_deriv_sign_counterexample :
    let z : ℂ := (2 : ℂ) + Complex.I
    0 < srjFactorRe z (1 / 2) ∧
      HasDerivAt (srjFactorAtanPhase z) (2 / 5) (1 / 2) ∧
      srjLiteralAtanDeriv z (1 / 2) = 4 / 5 ∧
      srjLiteralAtanDeriv z (1 / 2) ≠ 2 / 5 ∧
      ¬ HasDerivAt (srjFactorAtanPhase z) (srjLiteralAtanDeriv z (1 / 2)) (1 / 2) := by
  dsimp only
  set z : ℂ := (2 : ℂ) + Complex.I
  have hz_re : z.re = 2 := by simp [z]
  have hz_im : z.im = 1 := by simp [z]
  have hA_val : srjFactorRe z (1 / 2) = 3 / 2 := by rw [srjFactorRe_def, hz_re]; norm_num
  have hB_val : srjFactorIm z (1 / 2) = 1 / 2 := by rw [srjFactorIm_def, hz_im]; norm_num
  have hA_pos : 0 < srjFactorRe z (1 / 2) := by linarith
  have htrue : HasDerivAt (srjFactorAtanPhase z) (2 / 5) (1 / 2) := by
    refine (hasDerivAt_srjFactorAtanPhase hA_pos.ne').congr_deriv ?_
    rw [hA_val, hB_val, hz_re, hz_im]; norm_num
  have hlit : srjLiteralAtanDeriv z (1 / 2) = 4 / 5 := by
    rw [srjLiteralAtanDeriv_def, hA_val, hB_val, hz_re, hz_im]; norm_num
  refine ⟨hA_pos, htrue, hlit, by rw [hlit]; norm_num, fun hbad ↦ ?_⟩
  have heq := htrue.unique hbad; rw [hlit] at heq; norm_num at heq

end PolarDerivativesAndQuotientErrata

/-! ### 4. 5-Step Polar Jacobian Algorithm, Phase Cancellation & Full `HasFDerivAt` -/

section PolarAlgorithmAndFullJacobian

/-- Step 4 real-part derivative formula (`eqn:re_g_deriv`). -/
noncomputable def srjPolarReDeriv (dStar dDStar θStar dθStar : ℝ) : ℝ :=
  dDStar * Real.cos θStar - dStar * Real.sin θStar * dθStar

theorem srjPolarReDeriv_def (dStar dDStar θStar dθStar : ℝ) :
    srjPolarReDeriv dStar dDStar θStar dθStar =
      dDStar * Real.cos θStar - dStar * Real.sin θStar * dθStar := by rfl

/-- Step 4 imaginary-part derivative formula (`eqn:im_g_deriv`). -/
noncomputable def srjPolarImDeriv (dStar dDStar θStar dθStar : ℝ) : ℝ :=
  dDStar * Real.sin θStar + dStar * Real.cos θStar * dθStar

theorem srjPolarImDeriv_def (dStar dDStar θStar dθStar : ℝ) :
    srjPolarImDeriv dStar dDStar θStar dθStar =
      dDStar * Real.sin θStar + dStar * Real.cos θStar * dθStar := by rfl

/-- Equations `(45)`–`(46)` (`eqn:re_g_deriv`, `eqn:im_g_deriv`): when $A_i > 0$ for all $i$,
differentiating $\mathrm{Re}[G_M]$ and $\mathrm{Im}[G_M]$ with respect to $\omega_j$ yields
`srjPolarReDeriv` and `srjPolarImDeriv` at the repaired quotient-rule phase derivative. -/
theorem hasDerivAt_re_im_srjAmplificationPoly_of_pos {M : ℕ} {z : ℂ} {ω : Fin M → ℝ}
    (hA : ∀ i : Fin M, 0 < srjFactorRe z (ω i)) (j : Fin M) :
    let dStar := srjCumMag M z ω
    let dDStar := srjCumMagDeriv M z ω j
    let θStar := srjCumAtanPhase M z ω
    let dθStar := (srjFactorRe z (ω j) * z.im - srjFactorIm z (ω j) * (z.re - 1)) /
      (srjFactorRe z (ω j) ^ 2 + srjFactorIm z (ω j) ^ 2)
    HasDerivAt
        (fun t ↦ ((srjAmplificationPoly
          ((List.ofFn (Function.update ω j t)).map Complex.ofReal)).eval z).re)
        (srjPolarReDeriv dStar dDStar θStar dθStar) (ω j) ∧
      HasDerivAt
        (fun t ↦ ((srjAmplificationPoly
          ((List.ofFn (Function.update ω j t)).map Complex.ofReal)).eval z).im)
        (srjPolarImDeriv dStar dDStar θStar dθStar) (ω j) := by
  dsimp only
  have hC : srjFactorMag z (ω j) ≠ 0 := (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hA j)) (sq_nonneg _))).ne'
  have hD := hasDerivAt_srjCumMag_coord (ω := ω) (j := j) hC
  rw [← srjCumMagDeriv_def] at hD
  have hθ := hasDerivAt_srjCumAtanPhase_coord (ω := ω) (j := j) (hA j).ne'
  have hcos : HasDerivAt (fun t ↦ Real.cos (srjCumAtanPhase M z (Function.update ω j t)))
      (-Real.sin (srjCumAtanPhase M z ω) *
        ((srjFactorRe z (ω j) * z.im - srjFactorIm z (ω j) * (z.re - 1)) /
          (srjFactorRe z (ω j) ^ 2 + srjFactorIm z (ω j) ^ 2))) (ω j) := by
    simpa [Function.update_idem, Function.update_eq_self] using hθ.cos
  have hsin : HasDerivAt (fun t ↦ Real.sin (srjCumAtanPhase M z (Function.update ω j t)))
      (Real.cos (srjCumAtanPhase M z ω) *
        ((srjFactorRe z (ω j) * z.im - srjFactorIm z (ω j) * (z.re - 1)) /
          (srjFactorRe z (ω j) ^ 2 + srjFactorIm z (ω j) ^ 2))) (ω j) := by
    simpa [Function.update_idem, Function.update_eq_self] using hθ.sin
  have hev_pos : ∀ᶠ t in 𝓝 (ω j), ∀ i : Fin M, 0 < srjFactorRe z (Function.update ω j t i) := by
    filter_upwards [((hasDerivAt_srjFactorRe z (ω j)).continuousAt).eventually
      (lt_mem_nhds (hA j))] with t ht i
    by_cases hij : i = j
    · subst hij; simpa using ht
    · simpa [Function.update_of_ne hij] using hA i
  have hre_ev := hev_pos.mono fun t ht ↦ (re_im_srjAmplificationPoly_eq_atanPhase_of_pos ht).1
  have him_ev := hev_pos.mono fun t ht ↦ (re_im_srjAmplificationPoly_eq_atanPhase_of_pos ht).2
  refine ⟨((hD.mul hcos).congr_of_eventuallyEq hre_ev).congr_deriv ?_,
    ((hD.mul hsin).congr_of_eventuallyEq him_ev).congr_deriv ?_⟩ <;>
    simp only [Function.update_eq_self, srjPolarReDeriv_def, srjPolarImDeriv_def] <;> ring

/-- 5-step polar Jacobian assembly (Appendix A, lines 101–107; `eqn:re_g_deriv`, `eqn:im_g_deriv`,
`eqn:jacobian-terms`) for any phase $\theta^*$ and phase-derivative input $d\theta^*$. -/
noncomputable def srjPolarAlgorithm (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (j : Fin M)
    (θStar dθStar : ℝ) : ℝ :=
  let dStar := srjCumMag M z ω
  let dDStar := srjCumMagDeriv M z ω j
  let reG := dStar * Real.cos θStar
  let imG := dStar * Real.sin θStar
  let dreG := srjPolarReDeriv dStar dDStar θStar dθStar
  let dimG := srjPolarImDeriv dStar dDStar θStar dθStar
  (-2) * reG * dreG - 2 * imG * dimG

theorem srjPolarAlgorithm_def (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (j : Fin M) (θStar dθStar : ℝ) :
    srjPolarAlgorithm M z ω j θStar dθStar =
      (-2) * (srjCumMag M z ω * Real.cos θStar) *
          srjPolarReDeriv (srjCumMag M z ω) (srjCumMagDeriv M z ω j) θStar dθStar -
        2 * (srjCumMag M z ω * Real.sin θStar) *
          srjPolarImDeriv (srjCumMag M z ω) (srjCumMagDeriv M z ω j) θStar dθStar := by rfl

/-- Unconditional algebraic phase cancellation: for **every** choice of $\theta^*$ and $d\theta^*$,
`srjPolarAlgorithm M z ω j θStar dθStar = -2 * D^* * (∂D^*/∂ω_j)` via
$\cos^2 \theta^* + \sin^2 \theta^* = 1$. -/
theorem srjPolarAlgorithm_eq_neg_two_mul (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (j : Fin M)
    (θStar dθStar : ℝ) :
    srjPolarAlgorithm M z ω j θStar dθStar =
      -2 * srjCumMag M z ω * srjCumMagDeriv M z ω j := by
  rw [srjPolarAlgorithm_def, srjPolarReDeriv_def, srjPolarImDeriv_def]
  linear_combination -2 * srjCumMag M z ω * srjCumMagDeriv M z ω j * Real.cos_sq_add_sin_sq θStar

/-- **Phase-Cancellation Theorem (`srjPolarAlgorithm_eq_exact_partial`)**: for **any** `θStar` and
`dθStar : ℝ` (including the literal `srjCumAtanPhase` and `+`-sign `srjLiteralAtanDeriv`), whenever
`srjFactorMag z (ω j) ≠ 0`, the 5-step polar expression simplifies identically to
$-2 D^* \frac{\partial D^*}{\partial \omega_j} = -2 (A_j (x - 1) + B_j y) \prod_{i \ne j} (A_i^2 +
B_i^2)$. -/
theorem srjPolarAlgorithm_eq_exact_partial {M : ℕ} {z : ℂ} {ω : Fin M → ℝ} {j : Fin M}
    (hC : srjFactorMag z (ω j) ≠ 0) (θStar dθStar : ℝ) :
    srjPolarAlgorithm M z ω j θStar dθStar =
      -2 * (srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) *
        ∏ i ∈ Finset.univ.erase j, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2) := by
  rw [srjPolarAlgorithm_eq_neg_two_mul, srjCumMag_def, srjCumMagDeriv_def,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ srjFactorMag z (ω i)) (Finset.mem_univ j)]
  set P : ℝ := ∏ i ∈ Finset.univ.erase j, srjFactorMag z (ω i)
  have hmul : -2 * (srjFactorMag z (ω j) * P) *
      (((srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) /
        srjFactorMag z (ω j)) * P) =
      -2 * (srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) * P ^ 2 := by
    field_simp [hC]
  rw [hmul, ← Finset.prod_pow]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ srjFactorMag_sq z (ω i)

/-- Unconditional coordinate partial derivative $\frac{\partial c}{\partial \omega_j}$
(`eqn:jacobian-terms`), valid at all $(\omega, \bar{g})$ including when $C_j = 0$. -/
theorem hasDerivAt_srjSmoothConstraint_weight (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (g : ℝ)
    (j : Fin M) :
    HasDerivAt (fun t ↦ srjSmoothConstraint M z (Function.update ω j t, g))
      (-2 * (srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) *
        ∏ i ∈ Finset.univ.erase j, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2))
      (ω j) := by
  have hfun : (fun t ↦ srjSmoothConstraint M z (Function.update ω j t, g)) =
      fun t ↦ g ^ 2 - (srjFactorRe z t ^ 2 + srjFactorIm z t ^ 2) *
        ∏ i ∈ Finset.univ.erase j, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2) := by
    funext t
    rw [srjSmoothConstraint_eq_prod_re_im_sq,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 2; exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]
  have hprod := (hasDerivAt_srjFactorMagSq z (ω j)).mul_const
    (∏ i ∈ Finset.univ.erase j, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2))
  exact ((hasDerivAt_const (ω j) (g ^ 2)).sub hprod).congr_deriv (by ring)

/-- Equation `(52)` (Appendix A, line 110): exact partial derivative
$\frac{\partial c}{\partial \bar{g}} = 2 \bar{g}$. -/
theorem hasDerivAt_srjSmoothConstraint_bound (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (g : ℝ) :
    HasDerivAt (fun t ↦ srjSmoothConstraint M z (ω, t)) (2 * g) g := by
  have hfun : (fun t ↦ srjSmoothConstraint M z (ω, t)) =
      fun t ↦ t ^ 2 - ‖(srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z‖ ^ 2 := by
    funext t; rw [srjSmoothConstraint_def]
  rw [hfun]; exact ((hasDerivAt_pow 2 g).sub_const _).congr_deriv (by ring)

/-- Equation `(37)` / `(52)` / `eqn:jacobian-vector`: full Fréchet derivative of
`srjSmoothConstraint M z` on `(Fin M → ℝ) × ℝ`, valid unconditionally (including at $C_j = 0$). -/
theorem hasFDerivAt_srjSmoothConstraint (M : ℕ) (z : ℂ) (ω : Fin M → ℝ) (g : ℝ) :
    HasFDerivAt (srjSmoothConstraint M z)
      ((∑ j : Fin M,
          (-2 * (srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) *
            ∏ i ∈ Finset.univ.erase j, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2)) •
            ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ))) +
        (2 * g) • ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ)
      (ω, g) := by
  have hfun : srjSmoothConstraint M z = fun x : (Fin M → ℝ) × ℝ ↦
      srjSmoothObjective M x -
        ∏ i ∈ Finset.univ, (srjFactorRe z (x.1 i) ^ 2 + srjFactorIm z (x.1 i) ^ 2) := by
    funext ⟨u, v⟩; rw [srjSmoothConstraint_eq_prod_re_im_sq, srjSmoothObjective_def]
  rw [hfun]
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun x : (Fin M → ℝ) × ℝ ↦ srjFactorRe z (x.1 i) ^ 2 + srjFactorIm z (x.1 i) ^ 2)
        ((2 * (srjFactorRe z (ω i) * (z.re - 1) + srjFactorIm z (ω i) * z.im)) •
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ)))
        (ω, g) := by
    intro i _
    have hL : HasFDerivAt (fun x : (Fin M → ℝ) × ℝ ↦ x.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ)) (ω, g) :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ)).hasFDerivAt
    exact (hasDerivAt_srjFactorMagSq z (ω i)).comp_hasFDerivAt (ω, g) hL
  refine ((hasFDerivAt_srjSmoothObjective M (ω, g)).sub
    (HasFDerivAt.finsetProd hfac)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dω, dg⟩
  simp only [sub_apply, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluation of the Fréchet derivative `fderiv ℝ (srjSmoothConstraint M z) (ω, g)` on a tangent
vector `(dω, dg) : (Fin M → ℝ) × ℝ` (`eqn:jacobian-vector`, `eqn:jacobian-terms`, Eq. `(52)`). -/
theorem fderiv_srjSmoothConstraint_apply (M : ℕ) (z : ℂ) (ω dω : Fin M → ℝ) (g dg : ℝ) :
    fderiv ℝ (srjSmoothConstraint M z) (ω, g) (dω, dg) =
      (∑ j : Fin M,
        (-2 * (srjFactorRe z (ω j) * (z.re - 1) + srjFactorIm z (ω j) * z.im) *
          ∏ i ∈ Finset.univ.erase j, (srjFactorRe z (ω i) ^ 2 + srjFactorIm z (ω i) ^ 2)) *
          dω j) +
        (2 * g) * dg := by
  rw [(hasFDerivAt_srjSmoothConstraint M z ω g).fderiv]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]

end PolarAlgorithmAndFullJacobian

end Papers.arxiv_2112_06854

end
