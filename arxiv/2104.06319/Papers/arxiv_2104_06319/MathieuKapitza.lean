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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2104_06319.MathieuModulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear and Nonlinear Mathieu-Kapitza Systems (Section 4.2)

This module formalizes Section 4.2 (`parametric_curl_force_v9.tex:671-752`) of Partha Guha and
Sudip Garai, *Integrable modulation, curl forces and parametric Kapitza equation with trapping and
escaping* (`arXiv:2104.06319v1`), under standard Lean axioms.

## Main definitions and results

1. **Linear Mathieu-Kapitza system (Section 4.2, eqs. 4.12–4.15)**: coupled linear Mathieu-Kapitza
   residuals and conservation of first integrals $\mathcal{I}_1, \mathcal{I}_2$ for both
   modulation conventions, plus a counterexample showing that Eqs. (4.12)–(4.13) do not conserve
   Eqs. (4.14)–(4.15) when $q \neq 0$.
2. **Nonlinear (monkey-saddle) Mathieu-Kapitza system (Section 4.2, eqs. 4.16–4.17)**: coupled
   monkey-saddle Mathieu-Kapitza residuals and conservation of both pairs of first integrals, plus
   a counterexample showing that the literal mixed Eqs. (4.16)–(4.17) conserve neither pair when
   $q \neq 0$.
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
## 4. Linear and Nonlinear Mathieu-Kapitza Equations (Section 4.2, Eqs. 4.12–4.17)
-/

/-- First component residual of the linear Mathieu-Kapitza system for
$\omega(t) = a + 2q\cos(2t)$ (eq. 4.12 / `\label{mk1}`). -/
noncomputable def mathieuKapitzaLinearXResidual1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * (x t + y t)

theorem mathieuKapitzaLinearXResidual1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearXResidual1 a q x y t =
      deriv (deriv x) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * (x t + y t) := rfl

@[simp] theorem mathieuKapitzaLinearXResidual1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearXResidual1 a q x y t =
      deriv (deriv x) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * (x t + y t) := rfl

/-- Second component residual of the linear Mathieu-Kapitza system for
$\omega(t) = a + 2q\cos(2t)$ (eq. 4.13 / `\label{mk2}`, with $\dot{y}$ damping). -/
noncomputable def mathieuKapitzaLinearYResidual1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t + (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * (x t - y t)

theorem mathieuKapitzaLinearYResidual1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearYResidual1 a q x y t =
      deriv (deriv y) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * (x t - y t) := rfl

@[simp] theorem mathieuKapitzaLinearYResidual1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearYResidual1 a q x y t =
      deriv (deriv y) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * (x t - y t) := rfl

/-- First component residual of the linear Mathieu-Kapitza system for
$\omega^2(t) = a + 2q\cos(2t)$ (Section 4.2, line 713). -/
noncomputable def mathieuKapitzaLinearXResidual2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) * (x t + y t)

theorem mathieuKapitzaLinearXResidual2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearXResidual2 a q x y t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) * (x t + y t) := rfl

@[simp] theorem mathieuKapitzaLinearXResidual2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearXResidual2 a q x y t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) * (x t + y t) := rfl

/-- Second component residual of the linear Mathieu-Kapitza system for
$\omega^2(t) = a + 2q\cos(2t)$ (Section 4.2, line 713). -/
noncomputable def mathieuKapitzaLinearYResidual2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
    (a + 2 * q * Real.cos (2 * t)) * (x t - y t)

theorem mathieuKapitzaLinearYResidual2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearYResidual2 a q x y t =
      deriv (deriv y) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) * (x t - y t) := rfl

@[simp] theorem mathieuKapitzaLinearYResidual2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaLinearYResidual2 a q x y t =
      deriv (deriv y) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) * (x t - y t) := rfl

/-- First integral $\mathcal{I}_1$ of the linear Mathieu-Kapitza system (eq. 4.14). -/
noncomputable def mathieuKapitzaIntegral1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) -
    (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) + ((x t) ^ 2 - (y t) ^ 2) + 2 * x t * y t)

theorem mathieuKapitzaIntegral1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) +
        ((x t) ^ 2 - (y t) ^ 2) + 2 * x t * y t) := rfl

@[simp] theorem mathieuKapitzaIntegral1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) +
        ((x t) ^ 2 - (y t) ^ 2) + 2 * x t * y t) := rfl

/-- Second first integral $\mathcal{I}_2$ of the linear Mathieu-Kapitza system (eq. 4.15). -/
noncomputable def mathieuKapitzaIntegral2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) -
    (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t

theorem mathieuKapitzaIntegral2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) -
        (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t := rfl

@[simp] theorem mathieuKapitzaIntegral2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) -
        (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t := rfl

/-- First integral $\mathcal{I}_1$ of the linear Mathieu-Kapitza system with squared denominator
$(a + 2q\cos(2t))^2$. -/
noncomputable def mathieuKapitzaSqIntegral1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
    (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 +
    ((x t) ^ 2 - (y t) ^ 2) + 2 * x t * y t)

theorem mathieuKapitzaSqIntegral1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaSqIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 +
        ((x t) ^ 2 - (y t) ^ 2) + 2 * x t * y t) := rfl

@[simp] theorem mathieuKapitzaSqIntegral1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaSqIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 +
        ((x t) ^ 2 - (y t) ^ 2) + 2 * x t * y t) := rfl

/-- Second first integral $\mathcal{I}_2$ of the linear Mathieu-Kapitza system with squared
denominator $(a + 2q\cos(2t))^2$. -/
noncomputable def mathieuKapitzaSqIntegral2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
    (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t

theorem mathieuKapitzaSqIntegral2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaSqIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
        (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t := rfl

@[simp] theorem mathieuKapitzaSqIntegral2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaSqIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
        (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t := rfl

private theorem hasDerivAt_mathieuModulation1_sq (a q t : ℝ) :
    HasDerivAt (fun s ↦ (a + 2 * q * Real.cos (2 * s)) ^ 2)
      (2 * (a + 2 * q * Real.cos (2 * t)) * (-4 * q * Real.sin (2 * t))) t :=
  hasDerivAt_sq_fn (hasDerivAt_mathieuModulation1 a q t)

private theorem mathieuModulation1_sq_ne_zero {a q : ℝ} (hq : 2 * |q| < a) (t : ℝ) :
    (a + 2 * q * Real.cos (2 * t)) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt (mathieuModulation1_pos hq t))

private theorem hasDerivAt_linearKapitzaMaster1 {W : ℝ → ℝ} {W' : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) (hW_ne : W t ≠ 0)
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt
      (fun s ↦ (1 / 2) * ((deriv x s) ^ 2 / W s - (deriv y s) ^ 2 / W s +
        ((x s) ^ 2 - (y s) ^ 2) + 2 * x s * y s))
      ((deriv x t * (deriv (deriv x) t - (W' / (2 * W t)) * deriv x t + W t * (x t + y t)) -
        deriv y t * (deriv (deriv y) t - (W' / (2 * W t)) * deriv y t - W t * (x t - y t))) /
        W t) t := by
  have hqx := (hasDerivAt_sq_fn hx2).div hW hW_ne
  have hqy := (hasDerivAt_sq_fn hy2).div hW hW_ne
  have htot := (((hqx.sub hqy).add ((hasDerivAt_sq_fn hx1).sub (hasDerivAt_sq_fn hy1))).add
    ((hx1.const_mul 2).mul hy1)).const_mul (1 / 2 : ℝ)
  refine htot.congr_deriv ?_; field_simp [hW_ne]; ring

private theorem hasDerivAt_linearKapitzaMaster2 {W : ℝ → ℝ} {W' : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) (hW_ne : W t ≠ 0)
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt
      (fun s ↦ (deriv x s * deriv y s) / W s - (1 / 2) * ((x s) ^ 2 - (y s) ^ 2) + x s * y s)
      ((deriv y t * (deriv (deriv x) t - (W' / (2 * W t)) * deriv x t + W t * (x t + y t)) +
        deriv x t * (deriv (deriv y) t - (W' / (2 * W t)) * deriv y t - W t * (x t - y t))) /
        W t) t := by
  have hqxy := (hx2.mul hy2).div hW hW_ne
  have htot := (hqxy.sub (((hasDerivAt_sq_fn hx1).sub (hasDerivAt_sq_fn hy1)).const_mul
    (1 / 2 : ℝ))).add (hx1.mul hy1)
  refine htot.congr_deriv ?_; rw [Pi.mul_apply]; field_simp [hW_ne]; ring

/-- Time derivative of `mathieuKapitzaIntegral1` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaIntegral1 {a q : ℝ} (hq : 2 * |q| < a) {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaIntegral1 a q x y)
      ((deriv x t * mathieuKapitzaLinearXResidual2 a q x y t -
        deriv y t * mathieuKapitzaLinearYResidual2 a q x y t) /
        (a + 2 * q * Real.cos (2 * t))) t := by
  have hW : HasDerivAt (fun s ↦ a + 2 * q * Real.cos (2 * s)) (-4 * q * Real.sin (2 * t)) t :=
    hasDerivAt_mathieuModulation1 a q t
  have hW_ne : a + 2 * q * Real.cos (2 * t) ≠ 0 := ne_of_gt (mathieuModulation1_pos hq t)
  refine (hasDerivAt_linearKapitzaMaster1 hW hW_ne hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaLinearXResidual2_apply, mathieuKapitzaLinearYResidual2_apply]
  field_simp [hW_ne]; ring

/-- Conservation of `mathieuKapitzaIntegral1` along solutions of `mathieuKapitzaLinearXResidual2`
and `mathieuKapitzaLinearYResidual2`. -/
theorem hasDerivAt_mathieuKapitzaIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual2 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaIntegral1 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaIntegral1 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, sub_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual2 a q x y t = 0) :
    deriv (mathieuKapitzaIntegral1 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaIntegral1_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-- Time derivative of `mathieuKapitzaIntegral2` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaIntegral2 {a q : ℝ} (hq : 2 * |q| < a) {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaIntegral2 a q x y)
      ((deriv y t * mathieuKapitzaLinearXResidual2 a q x y t +
        deriv x t * mathieuKapitzaLinearYResidual2 a q x y t) /
        (a + 2 * q * Real.cos (2 * t))) t := by
  have hW : HasDerivAt (fun s ↦ a + 2 * q * Real.cos (2 * s)) (-4 * q * Real.sin (2 * t)) t :=
    hasDerivAt_mathieuModulation1 a q t
  have hW_ne : a + 2 * q * Real.cos (2 * t) ≠ 0 := ne_of_gt (mathieuModulation1_pos hq t)
  refine (hasDerivAt_linearKapitzaMaster2 hW hW_ne hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaLinearXResidual2_apply, mathieuKapitzaLinearYResidual2_apply]
  field_simp [hW_ne]; ring

/-- Conservation of `mathieuKapitzaIntegral2` along solutions of `mathieuKapitzaLinearXResidual2`
and `mathieuKapitzaLinearYResidual2`. -/
theorem hasDerivAt_mathieuKapitzaIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual2 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaIntegral2 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaIntegral2 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, add_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual2 a q x y t = 0) :
    deriv (mathieuKapitzaIntegral2 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaIntegral2_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-- Time derivative of `mathieuKapitzaSqIntegral1` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaSqIntegral1 {a q : ℝ} (hq : 2 * |q| < a) {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaSqIntegral1 a q x y)
      ((deriv x t * mathieuKapitzaLinearXResidual1 a q x y t -
        deriv y t * mathieuKapitzaLinearYResidual1 a q x y t) /
        (a + 2 * q * Real.cos (2 * t)) ^ 2) t := by
  refine (hasDerivAt_linearKapitzaMaster1 (hasDerivAt_mathieuModulation1_sq a q t)
    (mathieuModulation1_sq_ne_zero hq t) hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaLinearXResidual1_apply, mathieuKapitzaLinearYResidual1_apply]
  field_simp [ne_of_gt (mathieuModulation1_pos hq t)]; ring

/-- Conservation of `mathieuKapitzaSqIntegral1` along solutions of `mathieuKapitzaLinearXResidual1`
and `mathieuKapitzaLinearYResidual1` (eqs. 4.12–4.13). -/
theorem hasDerivAt_mathieuKapitzaSqIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual1 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaSqIntegral1 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaSqIntegral1 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, sub_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaSqIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual1 a q x y t = 0) :
    deriv (mathieuKapitzaSqIntegral1 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaSqIntegral1_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-- Time derivative of `mathieuKapitzaSqIntegral2` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaSqIntegral2 {a q : ℝ} (hq : 2 * |q| < a) {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaSqIntegral2 a q x y)
      ((deriv y t * mathieuKapitzaLinearXResidual1 a q x y t +
        deriv x t * mathieuKapitzaLinearYResidual1 a q x y t) /
        (a + 2 * q * Real.cos (2 * t)) ^ 2) t := by
  refine (hasDerivAt_linearKapitzaMaster2 (hasDerivAt_mathieuModulation1_sq a q t)
    (mathieuModulation1_sq_ne_zero hq t) hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaLinearXResidual1_apply, mathieuKapitzaLinearYResidual1_apply]
  field_simp [ne_of_gt (mathieuModulation1_pos hq t)]; ring

/-- Conservation of `mathieuKapitzaSqIntegral2` along solutions of `mathieuKapitzaLinearXResidual1`
and `mathieuKapitzaLinearYResidual1` (eqs. 4.12–4.13). -/
theorem hasDerivAt_mathieuKapitzaSqIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual1 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaSqIntegral2 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaSqIntegral2 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, add_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaSqIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaLinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual1 a q x y t = 0) :
    deriv (mathieuKapitzaSqIntegral2 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaSqIntegral2_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-- First component residual of the nonlinear (monkey-saddle) Mathieu-Kapitza system for
$\omega(t) = a + 2q\cos(2t)$ (eq. 4.16). -/
noncomputable def mathieuKapitzaNonlinearXResidual1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t)

theorem mathieuKapitzaNonlinearXResidual1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearXResidual1 a q x y t =
      deriv (deriv x) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t) := rfl

@[simp] theorem mathieuKapitzaNonlinearXResidual1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearXResidual1 a q x y t =
      deriv (deriv x) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t) := rfl

/-- Second component residual of the nonlinear (monkey-saddle) Mathieu-Kapitza system for
$\omega(t) = a + 2q\cos(2t)$ (eq. 4.17). -/
noncomputable def mathieuKapitzaNonlinearYResidual1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t + (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t)

theorem mathieuKapitzaNonlinearYResidual1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearYResidual1 a q x y t =
      deriv (deriv y) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t) := rfl

@[simp] theorem mathieuKapitzaNonlinearYResidual1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearYResidual1 a q x y t =
      deriv (deriv y) t +
        (4 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t) := rfl

/-- First component residual of the nonlinear (monkey-saddle) Mathieu-Kapitza system for
$\omega^2(t) = a + 2q\cos(2t)$ (eq. 4.16). -/
noncomputable def mathieuKapitzaNonlinearXResidual2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t)

theorem mathieuKapitzaNonlinearXResidual2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearXResidual2 a q x y t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t) := rfl

@[simp] theorem mathieuKapitzaNonlinearXResidual2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearXResidual2 a q x y t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t) := rfl

/-- Second component residual of the nonlinear (monkey-saddle) Mathieu-Kapitza system for
$\omega^2(t) = a + 2q\cos(2t)$ (eq. 4.17). -/
noncomputable def mathieuKapitzaNonlinearYResidual2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
    (a + 2 * q * Real.cos (2 * t)) * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t)

theorem mathieuKapitzaNonlinearYResidual2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearYResidual2 a q x y t =
      deriv (deriv y) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t) := rfl

@[simp] theorem mathieuKapitzaNonlinearYResidual2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearYResidual2 a q x y t =
      deriv (deriv y) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t) := rfl

/-- First monkey-saddle integral of motion for the nonlinear Mathieu-Kapitza system with
denominator $a + 2q\cos(2t)$. -/
noncomputable def mathieuKapitzaNonlinearIntegral1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) -
    (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t))) +
    ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) + ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3)

theorem mathieuKapitzaNonlinearIntegral1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t))) +
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) := rfl

@[simp] theorem mathieuKapitzaNonlinearIntegral1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t))) +
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) := rfl

/-- Second monkey-saddle integral of motion for the nonlinear Mathieu-Kapitza system with
denominator $a + 2q\cos(2t)$. -/
noncomputable def mathieuKapitzaNonlinearIntegral2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) +
    ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) - ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2)

theorem mathieuKapitzaNonlinearIntegral2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) -
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) := rfl

@[simp] theorem mathieuKapitzaNonlinearIntegral2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) -
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) := rfl

/-- First monkey-saddle integral of motion for the nonlinear Mathieu-Kapitza system with squared
denominator $(a + 2q\cos(2t))^2$. -/
noncomputable def mathieuKapitzaNonlinearSqIntegral1 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
    (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2) +
    ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) + ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3)

theorem mathieuKapitzaNonlinearSqIntegral1_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearSqIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2) +
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) := rfl

@[simp] theorem mathieuKapitzaNonlinearSqIntegral1_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearSqIntegral1 a q x y t =
      (1 / 2) * ((deriv x t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2 -
        (deriv y t) ^ 2 / (a + 2 * q * Real.cos (2 * t)) ^ 2) +
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) := rfl

/-- Second monkey-saddle integral of motion for the nonlinear Mathieu-Kapitza system with squared
denominator $(a + 2q\cos(2t))^2$. -/
noncomputable def mathieuKapitzaNonlinearSqIntegral2 (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) ^ 2 +
    ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) - ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2)

theorem mathieuKapitzaNonlinearSqIntegral2_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearSqIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) ^ 2 +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) -
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) := rfl

@[simp] theorem mathieuKapitzaNonlinearSqIntegral2_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    mathieuKapitzaNonlinearSqIntegral2 a q x y t =
      (deriv x t * deriv y t) / (a + 2 * q * Real.cos (2 * t)) ^ 2 +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) -
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) := rfl

private theorem hasDerivAt_nonlinearKapitzaMaster1 {W : ℝ → ℝ} {W' : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) (hW_ne : W t ≠ 0)
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt
      (fun s ↦ (1 / 2) * ((deriv x s) ^ 2 / W s - (deriv y s) ^ 2 / W s) +
        ((1 / 3) * (x s) ^ 3 - x s * (y s) ^ 2) + ((x s) ^ 2 * y s - (1 / 3) * (y s) ^ 3))
      ((deriv x t * (deriv (deriv x) t - (W' / (2 * W t)) * deriv x t +
          W t * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t)) -
        deriv y t * (deriv (deriv y) t - (W' / (2 * W t)) * deriv y t -
          W t * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t))) /
        W t) t := by
  have hkin := (((hasDerivAt_sq_fn hx2).div hW hW_ne).sub
    ((hasDerivAt_sq_fn hy2).div hW hW_ne)).const_mul (1 / 2 : ℝ)
  have hg1 := ((hasDerivAt_cube_fn hx1).const_mul (1 / 3 : ℝ)).sub (hx1.mul (hasDerivAt_sq_fn hy1))
  have hg2 := ((hasDerivAt_sq_fn hx1).mul hy1).sub ((hasDerivAt_cube_fn hy1).const_mul (1 / 3 : ℝ))
  refine ((hkin.add hg1).add hg2).congr_deriv ?_; field_simp [hW_ne]; ring

private theorem hasDerivAt_nonlinearKapitzaMaster2 {W : ℝ → ℝ} {W' : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) (hW_ne : W t ≠ 0)
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt
      (fun s ↦ (deriv x s * deriv y s) / W s +
        ((x s) ^ 2 * y s - (1 / 3) * (y s) ^ 3) - ((1 / 3) * (x s) ^ 3 - x s * (y s) ^ 2))
      ((deriv y t * (deriv (deriv x) t - (W' / (2 * W t)) * deriv x t +
          W t * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t)) +
        deriv x t * (deriv (deriv y) t - (W' / (2 * W t)) * deriv y t -
          W t * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t))) /
        W t) t := by
  have hqxy := (hx2.mul hy2).div hW hW_ne
  have hg1 := ((hasDerivAt_cube_fn hx1).const_mul (1 / 3 : ℝ)).sub (hx1.mul (hasDerivAt_sq_fn hy1))
  have hg2 := ((hasDerivAt_sq_fn hx1).mul hy1).sub ((hasDerivAt_cube_fn hy1).const_mul (1 / 3 : ℝ))
  refine ((hqxy.add hg2).sub hg1).congr_deriv ?_; rw [Pi.mul_apply]; field_simp [hW_ne]; ring

/-- Time derivative of `mathieuKapitzaNonlinearIntegral1` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaNonlinearIntegral1 {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaNonlinearIntegral1 a q x y)
      ((deriv x t * mathieuKapitzaNonlinearXResidual2 a q x y t -
        deriv y t * mathieuKapitzaNonlinearYResidual2 a q x y t) /
        (a + 2 * q * Real.cos (2 * t))) t := by
  have hW : HasDerivAt (fun s ↦ a + 2 * q * Real.cos (2 * s)) (-4 * q * Real.sin (2 * t)) t :=
    hasDerivAt_mathieuModulation1 a q t
  have hW_ne : a + 2 * q * Real.cos (2 * t) ≠ 0 := ne_of_gt (mathieuModulation1_pos hq t)
  refine (hasDerivAt_nonlinearKapitzaMaster1 hW hW_ne hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaNonlinearXResidual2_apply, mathieuKapitzaNonlinearYResidual2_apply]
  field_simp [hW_ne]; ring

/-- Conservation of `mathieuKapitzaNonlinearIntegral1` along solutions of
`mathieuKapitzaNonlinearXResidual2` and `mathieuKapitzaNonlinearYResidual2`. -/
theorem hasDerivAt_mathieuKapitzaNonlinearIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual2 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaNonlinearIntegral1 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaNonlinearIntegral1 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, sub_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaNonlinearIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual2 a q x y t = 0) :
    deriv (mathieuKapitzaNonlinearIntegral1 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaNonlinearIntegral1_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-- Time derivative of `mathieuKapitzaNonlinearIntegral2` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaNonlinearIntegral2 {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaNonlinearIntegral2 a q x y)
      ((deriv y t * mathieuKapitzaNonlinearXResidual2 a q x y t +
        deriv x t * mathieuKapitzaNonlinearYResidual2 a q x y t) /
        (a + 2 * q * Real.cos (2 * t))) t := by
  have hW : HasDerivAt (fun s ↦ a + 2 * q * Real.cos (2 * s)) (-4 * q * Real.sin (2 * t)) t :=
    hasDerivAt_mathieuModulation1 a q t
  have hW_ne : a + 2 * q * Real.cos (2 * t) ≠ 0 := ne_of_gt (mathieuModulation1_pos hq t)
  refine (hasDerivAt_nonlinearKapitzaMaster2 hW hW_ne hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaNonlinearXResidual2_apply, mathieuKapitzaNonlinearYResidual2_apply]
  field_simp [hW_ne]; ring

/-- Conservation of `mathieuKapitzaNonlinearIntegral2` along solutions of
`mathieuKapitzaNonlinearXResidual2` and `mathieuKapitzaNonlinearYResidual2`. -/
theorem hasDerivAt_mathieuKapitzaNonlinearIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual2 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaNonlinearIntegral2 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaNonlinearIntegral2 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, add_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaNonlinearIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual2 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual2 a q x y t = 0) :
    deriv (mathieuKapitzaNonlinearIntegral2 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaNonlinearIntegral2_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-- Time derivative of `mathieuKapitzaNonlinearSqIntegral1` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaNonlinearSqIntegral1 {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaNonlinearSqIntegral1 a q x y)
      ((deriv x t * mathieuKapitzaNonlinearXResidual1 a q x y t -
        deriv y t * mathieuKapitzaNonlinearYResidual1 a q x y t) /
        (a + 2 * q * Real.cos (2 * t)) ^ 2) t := by
  refine (hasDerivAt_nonlinearKapitzaMaster1 (hasDerivAt_mathieuModulation1_sq a q t)
    (mathieuModulation1_sq_ne_zero hq t) hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaNonlinearXResidual1_apply, mathieuKapitzaNonlinearYResidual1_apply]
  field_simp [ne_of_gt (mathieuModulation1_pos hq t)]; ring

/-- Conservation of `mathieuKapitzaNonlinearSqIntegral1` along solutions of
`mathieuKapitzaNonlinearXResidual1` and `mathieuKapitzaNonlinearYResidual1`. -/
theorem hasDerivAt_mathieuKapitzaNonlinearSqIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual1 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaNonlinearSqIntegral1 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaNonlinearSqIntegral1 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, sub_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaNonlinearSqIntegral1_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual1 a q x y t = 0) :
    deriv (mathieuKapitzaNonlinearSqIntegral1 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaNonlinearSqIntegral1_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-- Time derivative of `mathieuKapitzaNonlinearSqIntegral2` when $2|q| < a$. -/
theorem hasDerivAt_mathieuKapitzaNonlinearSqIntegral2 {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t) :
    HasDerivAt (mathieuKapitzaNonlinearSqIntegral2 a q x y)
      ((deriv y t * mathieuKapitzaNonlinearXResidual1 a q x y t +
        deriv x t * mathieuKapitzaNonlinearYResidual1 a q x y t) /
        (a + 2 * q * Real.cos (2 * t)) ^ 2) t := by
  refine (hasDerivAt_nonlinearKapitzaMaster2 (hasDerivAt_mathieuModulation1_sq a q t)
    (mathieuModulation1_sq_ne_zero hq t) hx1 hy1 hx2 hy2).congr_deriv ?_
  rw [mathieuKapitzaNonlinearXResidual1_apply, mathieuKapitzaNonlinearYResidual1_apply]
  field_simp [ne_of_gt (mathieuModulation1_pos hq t)]; ring

/-- Conservation of `mathieuKapitzaNonlinearSqIntegral2` along solutions of
`mathieuKapitzaNonlinearXResidual1` and `mathieuKapitzaNonlinearYResidual1`. -/
theorem hasDerivAt_mathieuKapitzaNonlinearSqIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual1 a q x y t = 0) :
    HasDerivAt (mathieuKapitzaNonlinearSqIntegral2 a q x y) 0 t := by
  have h := hasDerivAt_mathieuKapitzaNonlinearSqIntegral2 hq hx1 hy1 hx2 hy2
  rw [hsol.1, hsol.2, mul_zero, mul_zero, add_zero, zero_div] at h; exact h

theorem deriv_mathieuKapitzaNonlinearSqIntegral2_of_solution {a q : ℝ} (hq : 2 * |q| < a)
    {x y : ℝ → ℝ} {t : ℝ}
    (hx1 : HasDerivAt x (deriv x t) t) (hy1 : HasDerivAt y (deriv y t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) t) t)
    (hsol : mathieuKapitzaNonlinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaNonlinearYResidual1 a q x y t = 0) :
    deriv (mathieuKapitzaNonlinearSqIntegral2 a q x y) t = 0 :=
  (hasDerivAt_mathieuKapitzaNonlinearSqIntegral2_of_solution hq hx1 hy1 hx2 hy2 hsol).deriv

/-!
## 5. Section 4.2 Source Discrepancy Counterexamples (Eqs. 4.12–4.17)
-/

private noncomputable def quadTaylorMK (t₀ c₀ c₁ c₂ s : ℝ) : ℝ :=
  c₀ + c₁ * (s - t₀) + (c₂ / 2) * (s - t₀) ^ 2

private theorem quadTaylorMK_self (t₀ c₀ c₁ c₂ : ℝ) :
    quadTaylorMK t₀ c₀ c₁ c₂ t₀ = c₀ := by
  simp [quadTaylorMK]

private theorem hasDerivAt_quadTaylorMK (t₀ c₀ c₁ c₂ s : ℝ) :
    HasDerivAt (quadTaylorMK t₀ c₀ c₁ c₂) (c₁ + c₂ * (s - t₀)) s := by
  have hs : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
  have hlin : HasDerivAt (fun u : ℝ ↦ c₀ + c₁ * (u - t₀)) c₁ s := by
    have h1 := (hs.const_mul c₁).const_add c₀
    exact h1.congr_deriv (by ring)
  have hsq : HasDerivAt (fun u : ℝ ↦ (c₂ / 2) * (u - t₀) ^ 2) (c₂ * (s - t₀)) s := by
    have h1 := (hasDerivAt_sq_fn hs).const_mul (c₂ / 2)
    exact h1.congr_deriv (by ring)
  exact hlin.add hsq

private theorem deriv_quadTaylorMK_self (t₀ c₀ c₁ c₂ : ℝ) :
    deriv (quadTaylorMK t₀ c₀ c₁ c₂) t₀ = c₁ := by
  simpa using (hasDerivAt_quadTaylorMK t₀ c₀ c₁ c₂ t₀).deriv

private theorem hasDerivAt_deriv_quadTaylorMK (t₀ c₀ c₁ c₂ : ℝ) :
    HasDerivAt (deriv (quadTaylorMK t₀ c₀ c₁ c₂)) c₂ t₀ := by
  have heq : deriv (quadTaylorMK t₀ c₀ c₁ c₂) = fun s ↦ c₁ + c₂ * (s - t₀) := by
    ext s; exact (hasDerivAt_quadTaylorMK t₀ c₀ c₁ c₂ s).deriv
  rw [heq]
  have hs : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  exact ((hs.const_mul c₂).const_add c₁).congr_deriv (by ring)

private theorem deriv_deriv_quadTaylorMK_self (t₀ c₀ c₁ c₂ : ℝ) :
    deriv (deriv (quadTaylorMK t₀ c₀ c₁ c₂)) t₀ = c₂ :=
  (hasDerivAt_deriv_quadTaylorMK t₀ c₀ c₁ c₂).deriv

/-- Counterexample to pairing Eqs. (4.12)–(4.13) (`mathieuKapitzaLinearXResidual1`,
`mathieuKapitzaLinearYResidual1`) with Eqs. (4.14)–(4.15) (`mathieuKapitzaIntegral1`,
`mathieuKapitzaIntegral2`) in `parametric_curl_force_v9.tex:715-735`: for $a = 2$, $q = 1/2$
($2|q| < a$) and $t = \pi/4$, there exist smooth trajectories solving Eqs. (4.12)–(4.13) at $t$
for which both `mathieuKapitzaIntegral1` and `mathieuKapitzaIntegral2` have nonzero time
derivatives at $t$. -/
theorem paperLinearMathieuKapitza_eq_4_12_4_15_counterexample :
    ∃ (a q t : ℝ) (x y : ℝ → ℝ),
      2 * |q| < a ∧
      HasDerivAt x (deriv x t) t ∧ HasDerivAt y (deriv y t) t ∧
      HasDerivAt (deriv x) (deriv (deriv x) t) t ∧
      HasDerivAt (deriv y) (deriv (deriv y) t) t ∧
      mathieuKapitzaLinearXResidual1 a q x y t = 0 ∧
      mathieuKapitzaLinearYResidual1 a q x y t = 0 ∧
      deriv (mathieuKapitzaIntegral1 a q x y) t ≠ 0 ∧
      deriv (mathieuKapitzaIntegral2 a q x y) t ≠ 0 := by
  set t₀ : ℝ := Real.pi / 4
  set x : ℝ → ℝ := quadTaylorMK t₀ 1 1 (-5)
  set y : ℝ → ℝ := quadTaylorMK t₀ 0 1 3
  have hq : 2 * |(1 / 2 : ℝ)| < 2 := by norm_num
  have h2t : 2 * t₀ = Real.pi / 2 := by dsimp [t₀]; ring
  have hsin : Real.sin (2 * t₀) = 1 := by rw [h2t, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * t₀) = 0 := by rw [h2t, Real.cos_pi_div_two]
  have hx0 : x t₀ = 1 := quadTaylorMK_self t₀ 1 1 (-5)
  have hy0 : y t₀ = 0 := quadTaylorMK_self t₀ 0 1 3
  have hdx0 : deriv x t₀ = 1 := deriv_quadTaylorMK_self t₀ 1 1 (-5)
  have hdy0 : deriv y t₀ = 1 := deriv_quadTaylorMK_self t₀ 0 1 3
  have hddx0 : deriv (deriv x) t₀ = -5 := deriv_deriv_quadTaylorMK_self t₀ 1 1 (-5)
  have hddy0 : deriv (deriv y) t₀ = 3 := deriv_deriv_quadTaylorMK_self t₀ 0 1 3
  have hx1 : HasDerivAt x (deriv x t₀) t₀ := by
    rw [hdx0]; simpa using hasDerivAt_quadTaylorMK t₀ 1 1 (-5) t₀
  have hy1 : HasDerivAt y (deriv y t₀) t₀ := by
    rw [hdy0]; simpa using hasDerivAt_quadTaylorMK t₀ 0 1 3 t₀
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t₀) t₀ := by
    rw [hddx0]; exact hasDerivAt_deriv_quadTaylorMK t₀ 1 1 (-5)
  have hy2 : HasDerivAt (deriv y) (deriv (deriv y) t₀) t₀ := by
    rw [hddy0]; exact hasDerivAt_deriv_quadTaylorMK t₀ 0 1 3
  refine ⟨2, 1 / 2, t₀, x, y, hq, hx1, hy1, hx2, hy2, ?_, ?_, ?_, ?_⟩
  · rw [mathieuKapitzaLinearXResidual1_apply, hddx0, hdx0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [mathieuKapitzaLinearYResidual1_apply, hddy0, hdy0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [(hasDerivAt_mathieuKapitzaIntegral1 hq hx1 hy1 hx2 hy2).deriv]
    rw [mathieuKapitzaLinearXResidual2_apply, mathieuKapitzaLinearYResidual2_apply,
      hddx0, hddy0, hdx0, hdy0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [(hasDerivAt_mathieuKapitzaIntegral2 hq hx1 hy1 hx2 hy2).deriv]
    rw [mathieuKapitzaLinearXResidual2_apply, mathieuKapitzaLinearYResidual2_apply,
      hddx0, hddy0, hdx0, hdy0, hx0, hy0, hsin, hcos]
    norm_num

/-- Paper's literal mixed first residual in Eq. (4.16) (`parametric_curl_force_v9.tex:740-742`),
combining the $\frac{2q\sin 2t}{a + 2q\cos 2t}$ damping with the $(a + 2q\cos 2t)^2$ restoring
prefactor. -/
noncomputable def paperMathieuKapitzaNonlinearXResidual (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t)

theorem paperMathieuKapitzaNonlinearXResidual_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    paperMathieuKapitzaNonlinearXResidual a q x y t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t) := rfl

@[simp] theorem paperMathieuKapitzaNonlinearXResidual_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    paperMathieuKapitzaNonlinearXResidual a q x y t =
      deriv (deriv x) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv x t +
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 + 2 * x t * y t) := rfl

/-- Paper's literal mixed second residual in Eq. (4.17) (`parametric_curl_force_v9.tex:743-746`,
with $\ddot{y}, \dot{y}$ in the $y$-component), combining the $\frac{2q\sin 2t}{a + 2q\cos 2t}$
damping with the $(a + 2q\cos 2t)^2$ restoring prefactor. -/
noncomputable def paperMathieuKapitzaNonlinearYResidual (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t + (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
    (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t)

theorem paperMathieuKapitzaNonlinearYResidual_def (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    paperMathieuKapitzaNonlinearYResidual a q x y t =
      deriv (deriv y) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t) := rfl

@[simp] theorem paperMathieuKapitzaNonlinearYResidual_apply (a q : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    paperMathieuKapitzaNonlinearYResidual a q x y t =
      deriv (deriv y) t +
        (2 * q * Real.sin (2 * t)) / (a + 2 * q * Real.cos (2 * t)) * deriv y t -
        (a + 2 * q * Real.cos (2 * t)) ^ 2 * ((x t) ^ 2 - (y t) ^ 2 - 2 * x t * y t) := rfl

/-- Counterexample to the mixed-exponent monkey-saddle Mathieu-Kapitza Eqs. (4.16)–(4.17) in
`parametric_curl_force_v9.tex:738-746`: for $a = 2$, $q = 1/2$ ($2|q| < a$) and $t = \pi/4$,
there exist smooth trajectories satisfying both literal mixed residuals at $t$ for which none of
the four monkey-saddle first integrals (`mathieuKapitzaNonlinearIntegral1/2` and
`mathieuKapitzaNonlinearSqIntegral1/2`) has vanishing derivative at $t$. -/
theorem paperNonlinearMathieuKapitza_eq_4_16_4_17_counterexample :
    ∃ (a q t : ℝ) (x y : ℝ → ℝ),
      2 * |q| < a ∧
      HasDerivAt x (deriv x t) t ∧ HasDerivAt y (deriv y t) t ∧
      HasDerivAt (deriv x) (deriv (deriv x) t) t ∧
      HasDerivAt (deriv y) (deriv (deriv y) t) t ∧
      paperMathieuKapitzaNonlinearXResidual a q x y t = 0 ∧
      paperMathieuKapitzaNonlinearYResidual a q x y t = 0 ∧
      deriv (mathieuKapitzaNonlinearIntegral1 a q x y) t ≠ 0 ∧
      deriv (mathieuKapitzaNonlinearIntegral2 a q x y) t ≠ 0 ∧
      deriv (mathieuKapitzaNonlinearSqIntegral1 a q x y) t ≠ 0 ∧
      deriv (mathieuKapitzaNonlinearSqIntegral2 a q x y) t ≠ 0 := by
  set t₀ : ℝ := Real.pi / 4
  set x : ℝ → ℝ := quadTaylorMK t₀ 1 2 (-5)
  set y : ℝ → ℝ := quadTaylorMK t₀ 0 1 (7 / 2)
  have hq : 2 * |(1 / 2 : ℝ)| < 2 := by norm_num
  have h2t : 2 * t₀ = Real.pi / 2 := by dsimp [t₀]; ring
  have hsin : Real.sin (2 * t₀) = 1 := by rw [h2t, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * t₀) = 0 := by rw [h2t, Real.cos_pi_div_two]
  have hx0 : x t₀ = 1 := quadTaylorMK_self t₀ 1 2 (-5)
  have hy0 : y t₀ = 0 := quadTaylorMK_self t₀ 0 1 (7 / 2)
  have hdx0 : deriv x t₀ = 2 := deriv_quadTaylorMK_self t₀ 1 2 (-5)
  have hdy0 : deriv y t₀ = 1 := deriv_quadTaylorMK_self t₀ 0 1 (7 / 2)
  have hddx0 : deriv (deriv x) t₀ = -5 := deriv_deriv_quadTaylorMK_self t₀ 1 2 (-5)
  have hddy0 : deriv (deriv y) t₀ = 7 / 2 := deriv_deriv_quadTaylorMK_self t₀ 0 1 (7 / 2)
  have hx1 : HasDerivAt x (deriv x t₀) t₀ := by
    rw [hdx0]; simpa using hasDerivAt_quadTaylorMK t₀ 1 2 (-5) t₀
  have hy1 : HasDerivAt y (deriv y t₀) t₀ := by
    rw [hdy0]; simpa using hasDerivAt_quadTaylorMK t₀ 0 1 (7 / 2) t₀
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t₀) t₀ := by
    rw [hddx0]; exact hasDerivAt_deriv_quadTaylorMK t₀ 1 2 (-5)
  have hy2 : HasDerivAt (deriv y) (deriv (deriv y) t₀) t₀ := by
    rw [hddy0]; exact hasDerivAt_deriv_quadTaylorMK t₀ 0 1 (7 / 2)
  refine ⟨2, 1 / 2, t₀, x, y, hq, hx1, hy1, hx2, hy2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [paperMathieuKapitzaNonlinearXResidual_apply, hddx0, hdx0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [paperMathieuKapitzaNonlinearYResidual_apply, hddy0, hdy0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [(hasDerivAt_mathieuKapitzaNonlinearIntegral1 hq hx1 hy1 hx2 hy2).deriv]
    rw [mathieuKapitzaNonlinearXResidual2_apply, mathieuKapitzaNonlinearYResidual2_apply,
      hddx0, hddy0, hdx0, hdy0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [(hasDerivAt_mathieuKapitzaNonlinearIntegral2 hq hx1 hy1 hx2 hy2).deriv]
    rw [mathieuKapitzaNonlinearXResidual2_apply, mathieuKapitzaNonlinearYResidual2_apply,
      hddx0, hddy0, hdx0, hdy0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [(hasDerivAt_mathieuKapitzaNonlinearSqIntegral1 hq hx1 hy1 hx2 hy2).deriv]
    rw [mathieuKapitzaNonlinearXResidual1_apply, mathieuKapitzaNonlinearYResidual1_apply,
      hddx0, hddy0, hdx0, hdy0, hx0, hy0, hsin, hcos]
    norm_num
  · rw [(hasDerivAt_mathieuKapitzaNonlinearSqIntegral2 hq hx1 hy1 hx2 hy2).deriv]
    rw [mathieuKapitzaNonlinearXResidual1_apply, mathieuKapitzaNonlinearYResidual1_apply,
      hddx0, hddy0, hdx0, hdy0, hx0, hy0, hsin, hcos]
    norm_num

end Papers.arxiv_2104_06319
