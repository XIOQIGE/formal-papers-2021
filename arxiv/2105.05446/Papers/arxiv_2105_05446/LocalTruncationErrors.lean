module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.AdaptiveEulerSchemes

/-!
# Local Truncation Errors and Defect Bridges (`arXiv:2105.05446`)

This module formalizes the local truncation error definitions for classical Euler, adaptive
IMQ-RBF Euler, modified IMQ-RBF Euler, adaptive IQ-RBF Euler, modified IQ-RBF Euler, MQ-RBF Euler,
and Gaussian-RBF Euler from Section 3 (``, ``) and Table 1
(``) of Samala Rathan and Deepit Shah, *Construction and comparative study of Euler
method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`), together with the exact
bridges to `localTruncationDefect` and exact-step reconstruction lemmas.

## Main declarations

* `Papers.arxiv_2105_05446.eulerLocalTruncError`,
  `Papers.arxiv_2105_05446.imqLocalTruncError`,
  `Papers.arxiv_2105_05446.modImqLocalTruncError`,
  `Papers.arxiv_2105_05446.iqLocalTruncError`,
  `Papers.arxiv_2105_05446.modIqLocalTruncError`,
  `Papers.arxiv_2105_05446.mqLocalTruncError`,
  `Papers.arxiv_2105_05446.gaussianLocalTruncError`.
* `Papers.arxiv_2105_05446.eq_add_mul_imqLocalTruncError`,
  `Papers.arxiv_2105_05446.eq_add_mul_iqLocalTruncError`,
  `Papers.arxiv_2105_05446.abs_localTruncationDefect_euler_eq`,
  `Papers.arxiv_2105_05446.abs_localTruncationDefect_imq_eq`,
  `Papers.arxiv_2105_05446.abs_localTruncationDefect_iq_eq`, and the autonomous
  `localTruncationDefect` bridges `*_eq_h_inv_mul_localTruncationDefect` /
  `*_eq_neg_h_inv_mul_localTruncationDefect`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 3.1 (``): `imqLocalTruncError`, `eq_add_mul_imqLocalTruncError`,
  `modImqLocalTruncError`.
* Section 3.2 (``): `iqLocalTruncError`, `eq_add_mul_iqLocalTruncError`,
  `modIqLocalTruncError`.
* Table 1 (``): `eulerLocalTruncError`, `mqLocalTruncError`,
  `gaussianLocalTruncError`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05446

private lemma sub_div_eq_h_inv_mul_localTruncationDefect
    (step : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h t : ℝ)
    (hφ : φ h (u t) = u (t + h)) :
    (u (t + h) - step h (u t)) / h = h⁻¹ * localTruncationDefect φ step h (u t) := by
  rw [localTruncationDefect_apply, hφ, div_eq_inv_mul]

private lemma sub_div_eq_neg_h_inv_mul_localTruncationDefect
    (step : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h t : ℝ)
    (hφ : φ h (u t) = u (t + h)) :
    (u (t + h) - step h (u t)) / h = -(h⁻¹ * localTruncationDefect step φ h (u t)) := by
  rw [localTruncationDefect_apply, hφ, div_eq_inv_mul]
  ring

private lemma abs_localTruncationDefect_of_sub_div
    (step : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h t : ℝ)
    (h0 : step 0 (u t) = u t) (hφ : φ h (u t) = u (t + h)) :
    |localTruncationDefect step φ h (u t)| = |h| * |(u (t + h) - step h (u t)) / h| := by
  rw [localTruncationDefect_apply, hφ]
  rcases eq_or_ne h 0 with rfl | hh
  · simp [h0]
  · rw [abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hh), abs_sub_comm]

private lemma eq_add_mul_sub_div (s e h : ℝ) (hh : h ≠ 0) :
    e = s + h * ((e - s) / h) := by
  rw [mul_div_cancel₀ _ hh]
  ring

/-- Local truncation error of `eulerNonautoStep` at $t$ over step $h$:
$(u(t + h) - \mathrm{eulerNonautoStep}\ f\ h\ t\ (u(t))) / h$. -/
noncomputable def eulerLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (h t : ℝ) : ℝ :=
  (u (t + h) - eulerNonautoStep f h t (u t)) / h

/-- Definitional unfolding of `eulerLocalTruncError`. -/
theorem eulerLocalTruncError_def (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    eulerLocalTruncError u f = fun h t ↦ (u (t + h) - eulerNonautoStep f h t (u t)) / h := by rfl

/-- Evaluation formula for `eulerLocalTruncError`. -/
@[simp, grind =]
theorem eulerLocalTruncError_apply (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (h t : ℝ) :
    eulerLocalTruncError u f h t = (u (t + h) - eulerNonautoStep f h t (u t)) / h := by rfl

/-- Autonomous bridge relating `eulerLocalTruncError` to `localTruncationDefect` with
`forwardEulerStep`. -/
theorem eulerLocalTruncError_eq_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    eulerLocalTruncError u (fun _ z ↦ v z) h t =
      h⁻¹ * localTruncationDefect φ (forwardEulerStep v) h (u t) := by
  rw [eulerLocalTruncError_apply, eulerNonautoStep_autonomous_eq_forwardEulerStep]
  exact sub_div_eq_h_inv_mul_localTruncationDefect (forwardEulerStep v) u φ h t hφ

/-- Autonomous bridge relating `eulerLocalTruncError` to `-h⁻¹ * localTruncationDefect` in the
`(numerical, exact)` argument order of `RungeKutta`. -/
theorem eulerLocalTruncError_eq_neg_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    eulerLocalTruncError u (fun _ z ↦ v z) h t =
      -(h⁻¹ * localTruncationDefect (forwardEulerStep v) φ h (u t)) := by
  rw [eulerLocalTruncError_apply, eulerNonautoStep_autonomous_eq_forwardEulerStep]
  exact sub_div_eq_neg_h_inv_mul_localTruncationDefect (forwardEulerStep v) u φ h t hφ

/-- Autonomous absolute-defect bridge between `localTruncationDefect` and
`eulerLocalTruncError`. -/
theorem abs_localTruncationDefect_euler_eq (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (h t : ℝ)
    (hφ : φ h (u t) = u (t + h)) :
    |localTruncationDefect (forwardEulerStep v) φ h (u t)| =
      |h| * |eulerLocalTruncError u (fun _ z ↦ v z) h t| := by
  rw [eulerLocalTruncError_apply, eulerNonautoStep_autonomous_eq_forwardEulerStep]
  exact abs_localTruncationDefect_of_sub_div (forwardEulerStep v) u φ h t (by simp) hφ

/-- Local truncation error of `imqEulerStep` at $t$ over step $h$ (Section 3.1). -/
noncomputable def imqLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) : ℝ :=
  (u (t + h) - imqEulerStep f epsSq h t (u t)) / h

/-- Definitional unfolding of `imqLocalTruncError`. -/
theorem imqLocalTruncError_def (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    imqLocalTruncError u f = fun epsSq h t ↦
      (u (t + h) - imqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Evaluation formula for `imqLocalTruncError`. -/
@[simp, grind =]
theorem imqLocalTruncError_apply (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) :
    imqLocalTruncError u f epsSq h t =
      (u (t + h) - imqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Exact-step reconstruction $u(t + h) = \mathrm{imqEulerStep}\ f\ \varepsilon^2\ h\ t\ (u(t)) +
h\,\tau_{\mathrm{IMQ}}$ for $h \ne 0$ (Section 4.1). -/
theorem eq_add_mul_imqLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq : ℝ) {h : ℝ}
    (hh : h ≠ 0) (t : ℝ) :
    u (t + h) = imqEulerStep f epsSq h t (u t) + h * imqLocalTruncError u f epsSq h t :=
  eq_add_mul_sub_div _ _ _ hh

/-- Autonomous bridge relating `imqLocalTruncError` to `localTruncationDefect`. -/
theorem imqLocalTruncError_eq_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    imqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      h⁻¹ * localTruncationDefect φ
        (fun τ y ↦ imqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) h (u t) := by
  rw [imqLocalTruncError_apply, show imqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    imqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_h_inv_mul_localTruncationDefect
    (fun τ y ↦ imqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous bridge relating `imqLocalTruncError` to `-h⁻¹ * localTruncationDefect` in the
`(numerical, exact)` argument order of `RungeKutta`. -/
theorem imqLocalTruncError_eq_neg_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    imqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      -(h⁻¹ * localTruncationDefect
        (fun τ y ↦ imqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)) := by
  rw [imqLocalTruncError_apply, show imqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    imqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_neg_h_inv_mul_localTruncationDefect
    (fun τ y ↦ imqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous absolute-defect bridge between `localTruncationDefect` and `imqLocalTruncError`. -/
theorem abs_localTruncationDefect_imq_eq (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ)
    (hφ : φ h (u t) = u (t + h)) :
    |localTruncationDefect (fun τ y ↦ imqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)| =
      |h| * |imqLocalTruncError u (fun _ z ↦ v z) epsSq h t| := by
  rw [imqLocalTruncError_apply, show imqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    imqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact abs_localTruncationDefect_of_sub_div
    (fun τ y ↦ imqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t (by simp) hφ

/-- Local truncation error of `modImqEulerStep` at $t$ over step $h$ (Section 3.1). -/
noncomputable def modImqLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) : ℝ :=
  (u (t + h) - modImqEulerStep f epsSq h t (u t)) / h

/-- Definitional unfolding of `modImqLocalTruncError`. -/
theorem modImqLocalTruncError_def (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    modImqLocalTruncError u f = fun epsSq h t ↦
      (u (t + h) - modImqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Evaluation formula for `modImqLocalTruncError`. -/
@[simp, grind =]
theorem modImqLocalTruncError_apply (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) :
    modImqLocalTruncError u f epsSq h t =
      (u (t + h) - modImqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Autonomous bridge relating `modImqLocalTruncError` to `localTruncationDefect`. -/
theorem modImqLocalTruncError_eq_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    modImqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      h⁻¹ * localTruncationDefect φ
        (fun τ y ↦ modImqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) h (u t) := by
  rw [modImqLocalTruncError_apply, show modImqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    modImqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_h_inv_mul_localTruncationDefect
    (fun τ y ↦ modImqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous bridge relating `modImqLocalTruncError` to `-h⁻¹ * localTruncationDefect` in the
`(numerical, exact)` argument order of `RungeKutta`. -/
theorem modImqLocalTruncError_eq_neg_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    modImqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      -(h⁻¹ * localTruncationDefect
        (fun τ y ↦ modImqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)) := by
  rw [modImqLocalTruncError_apply, show modImqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    modImqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_neg_h_inv_mul_localTruncationDefect
    (fun τ y ↦ modImqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Local truncation error of `iqEulerStep` at $t$ over step $h$ (Section 3.2). -/
noncomputable def iqLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) : ℝ :=
  (u (t + h) - iqEulerStep f epsSq h t (u t)) / h

/-- Definitional unfolding of `iqLocalTruncError`. -/
theorem iqLocalTruncError_def (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    iqLocalTruncError u f = fun epsSq h t ↦
      (u (t + h) - iqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Evaluation formula for `iqLocalTruncError`. -/
@[simp, grind =]
theorem iqLocalTruncError_apply (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) :
    iqLocalTruncError u f epsSq h t =
      (u (t + h) - iqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Exact-step reconstruction $u(t + h) = \mathrm{iqEulerStep}\ f\ \varepsilon^2\ h\ t\ (u(t)) +
h\,\tau_{\mathrm{IQ}}$ for $h \ne 0$ (Section 4.2). -/
theorem eq_add_mul_iqLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq : ℝ) {h : ℝ}
    (hh : h ≠ 0) (t : ℝ) :
    u (t + h) = iqEulerStep f epsSq h t (u t) + h * iqLocalTruncError u f epsSq h t :=
  eq_add_mul_sub_div _ _ _ hh

/-- Autonomous bridge relating `iqLocalTruncError` to `localTruncationDefect`. -/
theorem iqLocalTruncError_eq_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    iqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      h⁻¹ * localTruncationDefect φ
        (fun τ y ↦ iqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) h (u t) := by
  rw [iqLocalTruncError_apply, show iqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    iqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_h_inv_mul_localTruncationDefect
    (fun τ y ↦ iqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous bridge relating `iqLocalTruncError` to `-h⁻¹ * localTruncationDefect` in the
`(numerical, exact)` argument order of `RungeKutta`. -/
theorem iqLocalTruncError_eq_neg_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    iqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      -(h⁻¹ * localTruncationDefect
        (fun τ y ↦ iqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)) := by
  rw [iqLocalTruncError_apply, show iqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    iqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_neg_h_inv_mul_localTruncationDefect
    (fun τ y ↦ iqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous absolute-defect bridge between `localTruncationDefect` and `iqLocalTruncError`. -/
theorem abs_localTruncationDefect_iq_eq (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ)
    (hφ : φ h (u t) = u (t + h)) :
    |localTruncationDefect (fun τ y ↦ iqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)| =
      |h| * |iqLocalTruncError u (fun _ z ↦ v z) epsSq h t| := by
  rw [iqLocalTruncError_apply, show iqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    iqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact abs_localTruncationDefect_of_sub_div
    (fun τ y ↦ iqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t (by simp) hφ

/-- Local truncation error of `modIqEulerStep` at $t$ over step $h$ (Section 3.2). -/
noncomputable def modIqLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) : ℝ :=
  (u (t + h) - modIqEulerStep f epsSq h t (u t)) / h

/-- Definitional unfolding of `modIqLocalTruncError`. -/
theorem modIqLocalTruncError_def (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    modIqLocalTruncError u f = fun epsSq h t ↦
      (u (t + h) - modIqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Evaluation formula for `modIqLocalTruncError`. -/
@[simp, grind =]
theorem modIqLocalTruncError_apply (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) :
    modIqLocalTruncError u f epsSq h t =
      (u (t + h) - modIqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Autonomous bridge relating `modIqLocalTruncError` to `localTruncationDefect`. -/
theorem modIqLocalTruncError_eq_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    modIqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      h⁻¹ * localTruncationDefect φ
        (fun τ y ↦ modIqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) h (u t) := by
  rw [modIqLocalTruncError_apply, show modIqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    modIqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_h_inv_mul_localTruncationDefect
    (fun τ y ↦ modIqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous bridge relating `modIqLocalTruncError` to `-h⁻¹ * localTruncationDefect` in the
`(numerical, exact)` argument order of `RungeKutta`. -/
theorem modIqLocalTruncError_eq_neg_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    modIqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      -(h⁻¹ * localTruncationDefect
        (fun τ y ↦ modIqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)) := by
  rw [modIqLocalTruncError_apply, show modIqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    modIqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_neg_h_inv_mul_localTruncationDefect
    (fun τ y ↦ modIqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Local truncation error of `mqEulerStep` at $t$ over step $h$ (``). -/
noncomputable def mqLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) : ℝ :=
  (u (t + h) - mqEulerStep f epsSq h t (u t)) / h

/-- Definitional unfolding of `mqLocalTruncError`. -/
theorem mqLocalTruncError_def (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    mqLocalTruncError u f = fun epsSq h t ↦
      (u (t + h) - mqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Evaluation formula for `mqLocalTruncError`. -/
@[simp, grind =]
theorem mqLocalTruncError_apply (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) :
    mqLocalTruncError u f epsSq h t =
      (u (t + h) - mqEulerStep f epsSq h t (u t)) / h := by rfl

/-- Autonomous bridge relating `mqLocalTruncError` to `localTruncationDefect`. -/
theorem mqLocalTruncError_eq_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    mqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      h⁻¹ * localTruncationDefect φ
        (fun τ y ↦ mqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) h (u t) := by
  rw [mqLocalTruncError_apply, show mqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    mqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_h_inv_mul_localTruncationDefect
    (fun τ y ↦ mqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous bridge relating `mqLocalTruncError` to `-h⁻¹ * localTruncationDefect` in the
`(numerical, exact)` argument order of `RungeKutta`. -/
theorem mqLocalTruncError_eq_neg_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    mqLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      -(h⁻¹ * localTruncationDefect
        (fun τ y ↦ mqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)) := by
  rw [mqLocalTruncError_apply, show mqEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    mqEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_neg_h_inv_mul_localTruncationDefect
    (fun τ y ↦ mqEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Local truncation error of `gaussianEulerStep` at $t$ over step $h$ (``). -/
noncomputable def gaussianLocalTruncError (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) : ℝ :=
  (u (t + h) - gaussianEulerStep f epsSq h t (u t)) / h

/-- Definitional unfolding of `gaussianLocalTruncError`. -/
theorem gaussianLocalTruncError_def (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    gaussianLocalTruncError u f = fun epsSq h t ↦
      (u (t + h) - gaussianEulerStep f epsSq h t (u t)) / h := by rfl

/-- Evaluation formula for `gaussianLocalTruncError`. -/
@[simp, grind =]
theorem gaussianLocalTruncError_apply (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (epsSq h t : ℝ) :
    gaussianLocalTruncError u f epsSq h t =
      (u (t + h) - gaussianEulerStep f epsSq h t (u t)) / h := by rfl

/-- Autonomous bridge relating `gaussianLocalTruncError` to `localTruncationDefect`. -/
theorem gaussianLocalTruncError_eq_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    gaussianLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      h⁻¹ * localTruncationDefect φ
        (fun τ y ↦ gaussianEulerStep (fun _ z ↦ v z) epsSq τ 0 y) h (u t) := by
  rw [gaussianLocalTruncError_apply, show gaussianEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    gaussianEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_h_inv_mul_localTruncationDefect
    (fun τ y ↦ gaussianEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Autonomous bridge relating `gaussianLocalTruncError` to `-h⁻¹ * localTruncationDefect` in
the `(numerical, exact)` argument order of `RungeKutta`. -/
theorem gaussianLocalTruncError_eq_neg_h_inv_mul_localTruncationDefect
    (u v : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (epsSq h t : ℝ) (hφ : φ h (u t) = u (t + h)) :
    gaussianLocalTruncError u (fun _ z ↦ v z) epsSq h t =
      -(h⁻¹ * localTruncationDefect
        (fun τ y ↦ gaussianEulerStep (fun _ z ↦ v z) epsSq τ 0 y) φ h (u t)) := by
  rw [gaussianLocalTruncError_apply, show gaussianEulerStep (fun _ z ↦ v z) epsSq h t (u t) =
    gaussianEulerStep (fun _ z ↦ v z) epsSq h 0 (u t) by simp]
  exact sub_div_eq_neg_h_inv_mul_localTruncationDefect
    (fun τ y ↦ gaussianEulerStep (fun _ z ↦ v z) epsSq τ 0 y) u φ h t hφ

/-- Concrete sanity check: at constant equilibrium $u \equiv 1$, $f \equiv 0$, and
$\varepsilon^2 = 0$, `imqEulerStep` fixes $1$ and `imqLocalTruncError` vanishes. -/
theorem imq_const_sanity (h t : ℝ) :
    imqEulerStep (fun _ _ ↦ 0) 0 h t 1 = 1 ∧
      imqLocalTruncError (fun _ ↦ 1) (fun _ _ ↦ 0) 0 h t = 0 := by
  simp [imqEulerStep_apply, imqLocalTruncError_apply]

/-- Concrete sanity check: all Table 1 and modified local truncation errors vanish on the constant
equilibrium $u \equiv 1$, $f \equiv 0$, $\varepsilon^2 = 0$. -/
theorem all_schemes_const_sanity (h t : ℝ) :
    eulerLocalTruncError (fun _ ↦ 1) (fun _ _ ↦ 0) h t = 0 ∧
      modImqLocalTruncError (fun _ ↦ 1) (fun _ _ ↦ 0) 0 h t = 0 ∧
      iqLocalTruncError (fun _ ↦ 1) (fun _ _ ↦ 0) 0 h t = 0 ∧
      modIqLocalTruncError (fun _ ↦ 1) (fun _ _ ↦ 0) 0 h t = 0 ∧
      mqLocalTruncError (fun _ ↦ 1) (fun _ _ ↦ 0) 0 h t = 0 ∧
      gaussianLocalTruncError (fun _ ↦ 1) (fun _ _ ↦ 0) 0 h t = 0 := by
  simp

end Papers.arxiv_2105_05446
