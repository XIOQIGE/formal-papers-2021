module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.Darboux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Bispectral Theta Functions, Rational Potentials, Recursion, and Zero-Modes

Formalization of Section 3 (`\theta_0`–`\theta_6`, `\eqref{potentials}`, the recursion of
`main.tex` line 607 with its Case-1 printed discrepancy at `k = 1`), the explicit rational
potentials `V₀`–`V₆`, parameter limits `t₁, t₂ → 0, ∞`, and Darboux zero-mode steps `k = 0..5` for
`arXiv:2107.00688`.

## Main declarations

* `Papers.arxiv_2107_00688.theta₀`–`theta₆`, `redTheta₃`, `redTheta₅`,
  `theta₀_def`–`theta₆_def`, `redTheta₃_def`, `redTheta₅_def`, `theta₃_eq_redTheta₃`,
  `theta₅_eq_redTheta₅`, `theta₁_eq_rpow`, `theta₃_eq_rpow`, `theta₅_eq_rpow`,
  `theta₃_ne_zero_iff`, `theta₅_ne_zero_iff`, `hasDerivAt_theta₀`, `hasDerivAt_theta₁`,
  `hasDerivAt_theta₂`–`hasDerivAt_theta₆`.
* `V₀`–`V₆`, `V₂Rat`–`V₆Rat`, `V₆Num`, `V₂Rat_def`–`V₆Rat_def`, `V₆Num_def`,
  `V₀_eq`–`V₆_eq`, `V₃_monic_eq`, `V₂_limit_zero`, `V₂_limit_inf`, `V₃_limit_zero`,
  `V₃_limit_inf`.
* `theta_recursion_one_literal_false`, `theta_recursion_one`–`theta_recursion_five`.
* `schrodingerOp_V₀_zeroMode`–`schrodingerOp_V₅_zeroMode`, `darbouxPotential_V₀`–`V₅`.

## Source correspondence

* Section 3 (`main.tex` lines 560–672) and rational potential displays in Section 5 (`main.tex`
  lines 858–875, 1092–1096, 1129, 1237–1241, 1265, 1409) of
  `main.tex` (`arXiv:2107.00688`).

## Formalization notes

* `main.tex` line 607: the recursion `\theta'_{k+1}\theta_{k-1} - \theta_{k+1}\theta'_{k-1} =
  (2k - 1)\theta_k^2` fails at `k = 1`, where the right-hand side is `2 \theta_1^2` rather than
  `(2 \cdot 1 - 1)\theta_1^2` (`theta_recursion_one_literal_false`, `theta_recursion_one`).
-/

public section

namespace Papers.arxiv_2107_00688

open Set Filter
open scoped Topology ContDiff

/-! ### 1. Bispectral Theta Functions (`main.tex` L571–578) -/

/-- `θ₀(x) = 1` (`main.tex` L571). -/
noncomputable def theta₀ (_x : ℝ) : ℝ := 1

theorem theta₀_def : theta₀ = fun _ ↦ (1 : ℝ) := by
  ext x; simp [theta₀]

@[simp] theorem theta₀_apply (x : ℝ) : theta₀ x = 1 := by simp [theta₀]

/-- `θ₁(x) = √x` (`main.tex` L572). -/
noncomputable def theta₁ (x : ℝ) : ℝ := Real.sqrt x

theorem theta₁_def : theta₁ = Real.sqrt := by
  ext x; simp [theta₁]

@[simp] theorem theta₁_apply (x : ℝ) : theta₁ x = Real.sqrt x := by simp [theta₁]

/-- `θ₂(t₁, x) = x² + t₁` (`main.tex` L573). -/
noncomputable def theta₂ (t₁ x : ℝ) : ℝ := x ^ 2 + t₁

theorem theta₂_def (t₁ : ℝ) : theta₂ t₁ = fun x ↦ x ^ 2 + t₁ := by
  ext x; simp [theta₂]

@[simp] theorem theta₂_apply (t₁ x : ℝ) : theta₂ t₁ x = x ^ 2 + t₁ := by simp [theta₂]

/-- Reduced polynomial factor `(3 / 4) x⁴ + t₂` of `θ₃`. -/
noncomputable def redTheta₃ (t₂ x : ℝ) : ℝ := (3 / 4 : ℝ) * x ^ 4 + t₂

theorem redTheta₃_def (t₂ : ℝ) : redTheta₃ t₂ = fun x ↦ (3 / 4 : ℝ) * x ^ 4 + t₂ := by
  ext x; simp [redTheta₃]

@[simp] theorem redTheta₃_apply (t₂ x : ℝ) : redTheta₃ t₂ x = (3 / 4 : ℝ) * x ^ 4 + t₂ := by
  simp [redTheta₃]

/-- `θ₃(t₂, x) = ((3 / 4) x⁴ + t₂) √x` (`main.tex` L574). -/
noncomputable def theta₃ (t₂ x : ℝ) : ℝ := ((3 / 4 : ℝ) * x ^ 4 + t₂) * Real.sqrt x

theorem theta₃_def (t₂ : ℝ) :
    theta₃ t₂ = fun x ↦ ((3 / 4 : ℝ) * x ^ 4 + t₂) * Real.sqrt x := by
  ext x; simp [theta₃]

@[simp] theorem theta₃_apply (t₂ x : ℝ) :
    theta₃ t₂ x = ((3 / 4 : ℝ) * x ^ 4 + t₂) * Real.sqrt x := by
  simp [theta₃]

theorem theta₃_eq_redTheta₃ (t₂ x : ℝ) : theta₃ t₂ x = redTheta₃ t₂ x * Real.sqrt x := by
  simp

/-- `θ₄(t₂, t₃, x)` (`main.tex` L575). -/
noncomputable def theta₄ (t₂ t₃ x : ℝ) : ℝ :=
  (15 / 32 : ℝ) * x ^ 8 + (15 / 4 : ℝ) * t₂ * x ^ 4 + t₃ * x ^ 2 - (5 / 2 : ℝ) * t₂ ^ 2

theorem theta₄_def (t₂ t₃ : ℝ) :
    theta₄ t₂ t₃ = fun x ↦ (15 / 32 : ℝ) * x ^ 8 + (15 / 4 : ℝ) * t₂ * x ^ 4 +
      t₃ * x ^ 2 - (5 / 2 : ℝ) * t₂ ^ 2 := by
  ext x; simp [theta₄]

@[simp] theorem theta₄_apply (t₂ t₃ x : ℝ) :
    theta₄ t₂ t₃ x = (15 / 32 : ℝ) * x ^ 8 + (15 / 4 : ℝ) * t₂ * x ^ 4 +
      t₃ * x ^ 2 - (5 / 2 : ℝ) * t₂ ^ 2 := by
  simp [theta₄]

/-- Reduced polynomial factor of `θ₅`. -/
noncomputable def redTheta₅ (t₃ t₄ x : ℝ) : ℝ :=
  (525 / 2048 : ℝ) * x ^ 12 + (35 / 8 : ℝ) * t₃ * x ^ 6 +
    (3 / 4 : ℝ) * t₄ * x ^ 4 - (7 / 3 : ℝ) * t₃ ^ 2

theorem redTheta₅_def (t₃ t₄ : ℝ) :
    redTheta₅ t₃ t₄ = fun x ↦ (525 / 2048 : ℝ) * x ^ 12 + (35 / 8 : ℝ) * t₃ * x ^ 6 +
      (3 / 4 : ℝ) * t₄ * x ^ 4 - (7 / 3 : ℝ) * t₃ ^ 2 := by
  ext x; simp [redTheta₅]

@[simp] theorem redTheta₅_apply (t₃ t₄ x : ℝ) :
    redTheta₅ t₃ t₄ x = (525 / 2048 : ℝ) * x ^ 12 + (35 / 8 : ℝ) * t₃ * x ^ 6 +
      (3 / 4 : ℝ) * t₄ * x ^ 4 - (7 / 3 : ℝ) * t₃ ^ 2 := by
  simp [redTheta₅]

/-- `θ₅(t₃, t₄, x)` (`main.tex` L576). -/
noncomputable def theta₅ (t₃ t₄ x : ℝ) : ℝ :=
  ((525 / 2048 : ℝ) * x ^ 12 + (35 / 8 : ℝ) * t₃ * x ^ 6 +
    (3 / 4 : ℝ) * t₄ * x ^ 4 - (7 / 3 : ℝ) * t₃ ^ 2) * Real.sqrt x

theorem theta₅_def (t₃ t₄ : ℝ) :
    theta₅ t₃ t₄ = fun x ↦ ((525 / 2048 : ℝ) * x ^ 12 + (35 / 8 : ℝ) * t₃ * x ^ 6 +
      (3 / 4 : ℝ) * t₄ * x ^ 4 - (7 / 3 : ℝ) * t₃ ^ 2) * Real.sqrt x := by
  ext x; simp [theta₅]

@[simp] theorem theta₅_apply (t₃ t₄ x : ℝ) :
    theta₅ t₃ t₄ x = ((525 / 2048 : ℝ) * x ^ 12 + (35 / 8 : ℝ) * t₃ * x ^ 6 +
      (3 / 4 : ℝ) * t₄ * x ^ 4 - (7 / 3 : ℝ) * t₃ ^ 2) * Real.sqrt x := by
  simp [theta₅]

theorem theta₅_eq_redTheta₅ (t₃ t₄ x : ℝ) :
    theta₅ t₃ t₄ x = redTheta₅ t₃ t₄ x * Real.sqrt x := by
  simp

/-- `θ₆(t₃, t₄, t₅, x)` (`main.tex` L577–578). -/
noncomputable def theta₆ (t₃ t₄ t₅ x : ℝ) : ℝ :=
  (33075 / 262144 : ℝ) * x ^ 18 + (19845 / 2048 : ℝ) * t₃ * x ^ 12 +
    (945 / 256 : ℝ) * t₄ * x ^ 10 + (15 / 32 : ℝ) * t₅ * x ^ 8 -
    (2205 / 32 : ℝ) * t₃ ^ 2 * x ^ 6 - (63 / 4 : ℝ) * t₃ * t₄ * x ^ 4 +
    (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2) * x ^ 2 - (49 / 2 : ℝ) * t₃ ^ 3

theorem theta₆_def (t₃ t₄ t₅ : ℝ) :
    theta₆ t₃ t₄ t₅ = fun x ↦ (33075 / 262144 : ℝ) * x ^ 18 +
      (19845 / 2048 : ℝ) * t₃ * x ^ 12 + (945 / 256 : ℝ) * t₄ * x ^ 10 +
      (15 / 32 : ℝ) * t₅ * x ^ 8 - (2205 / 32 : ℝ) * t₃ ^ 2 * x ^ 6 -
      (63 / 4 : ℝ) * t₃ * t₄ * x ^ 4 + (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2) * x ^ 2 -
      (49 / 2 : ℝ) * t₃ ^ 3 := by
  ext x; simp [theta₆]

@[simp] theorem theta₆_apply (t₃ t₄ t₅ x : ℝ) :
    theta₆ t₃ t₄ t₅ x = (33075 / 262144 : ℝ) * x ^ 18 + (19845 / 2048 : ℝ) * t₃ * x ^ 12 +
      (945 / 256 : ℝ) * t₄ * x ^ 10 + (15 / 32 : ℝ) * t₅ * x ^ 8 -
      (2205 / 32 : ℝ) * t₃ ^ 2 * x ^ 6 - (63 / 4 : ℝ) * t₃ * t₄ * x ^ 4 +
      (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2) * x ^ 2 - (49 / 2 : ℝ) * t₃ ^ 3 := by
  simp [theta₆]

private theorem pow_mul_sqrt_eq_rpow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n * Real.sqrt x = x ^ ((n : ℝ) + 1 / 2) := by
  rw [Real.sqrt_eq_rpow]
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hnz : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [Real.zero_rpow hnz, Real.zero_rpow (by norm_num), mul_zero]
  · rw [← Real.rpow_natCast x n, ← Real.rpow_add hx_pos]

theorem theta₁_eq_rpow (x : ℝ) : theta₁ x = x ^ (1 / 2 : ℝ) := by
  rw [theta₁_apply, Real.sqrt_eq_rpow]

theorem theta₃_eq_rpow (t₂ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    theta₃ t₂ x = (3 / 4 : ℝ) * x ^ (9 / 2 : ℝ) + t₂ * x ^ (1 / 2 : ℝ) := by
  rw [theta₃_apply, add_mul, mul_assoc, pow_mul_sqrt_eq_rpow 4 hx, Real.sqrt_eq_rpow]
  norm_num

theorem theta₅_eq_rpow (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    theta₅ t₃ t₄ x =
      (525 / 2048 : ℝ) * x ^ (25 / 2 : ℝ) + (35 / 8 : ℝ) * t₃ * x ^ (13 / 2 : ℝ) +
        (3 / 4 : ℝ) * t₄ * x ^ (9 / 2 : ℝ) - (7 / 3 : ℝ) * t₃ ^ 2 * x ^ (1 / 2 : ℝ) := by
  rw [theta₅_apply, sub_mul, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    pow_mul_sqrt_eq_rpow 12 hx, pow_mul_sqrt_eq_rpow 6 hx, pow_mul_sqrt_eq_rpow 4 hx,
    Real.sqrt_eq_rpow]
  norm_num; ring

theorem theta₃_ne_zero_iff (t₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    theta₃ t₂ x ≠ 0 ↔ redTheta₃ t₂ x ≠ 0 := by
  simp [(Real.sqrt_pos.mpr hx).ne']

theorem theta₅_ne_zero_iff (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) :
    theta₅ t₃ t₄ x ≠ 0 ↔ redTheta₅ t₃ t₄ x ≠ 0 := by
  simp [(Real.sqrt_pos.mpr hx).ne']

@[fun_prop]
theorem contDiff_theta₀ : ContDiff ℝ ∞ theta₀ := by
  rw [theta₀_def]; exact contDiff_const

@[fun_prop]
theorem contDiff_theta₂ (t₁ : ℝ) : ContDiff ℝ ∞ (theta₂ t₁) := by
  rw [theta₂_def]; fun_prop

@[fun_prop]
theorem contDiff_redTheta₃ (t₂ : ℝ) : ContDiff ℝ ∞ (redTheta₃ t₂) := by
  rw [redTheta₃_def]; fun_prop

@[fun_prop]
theorem contDiff_theta₄ (t₂ t₃ : ℝ) : ContDiff ℝ ∞ (theta₄ t₂ t₃) := by
  rw [theta₄_def]; fun_prop

@[fun_prop]
theorem contDiff_redTheta₅ (t₃ t₄ : ℝ) : ContDiff ℝ ∞ (redTheta₅ t₃ t₄) := by
  rw [redTheta₅_def]; fun_prop

@[fun_prop]
theorem contDiff_theta₆ (t₃ t₄ t₅ : ℝ) : ContDiff ℝ ∞ (theta₆ t₃ t₄ t₅) := by
  rw [theta₆_def]; fun_prop

private theorem contDiffOn_sqrt_Ioi : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) := fun _x hx ↦
  (contDiffAt_id.sqrt (ne_of_gt hx)).contDiffWithinAt

theorem contDiffOn_theta₁ : ContDiffOn ℝ ∞ theta₁ (Ioi 0) :=
  contDiffOn_sqrt_Ioi.congr fun x _ ↦ theta₁_apply x

theorem contDiffOn_theta₃ (t₂ : ℝ) : ContDiffOn ℝ ∞ (theta₃ t₂) (Ioi 0) :=
  ((contDiff_redTheta₃ t₂).contDiffOn.mul contDiffOn_sqrt_Ioi).congr fun x _ ↦
    theta₃_eq_redTheta₃ t₂ x

theorem contDiffOn_theta₅ (t₃ t₄ : ℝ) : ContDiffOn ℝ ∞ (theta₅ t₃ t₄) (Ioi 0) :=
  ((contDiff_redTheta₅ t₃ t₄).contDiffOn.mul contDiffOn_sqrt_Ioi).congr fun x _ ↦
    theta₅_eq_redTheta₅ t₃ t₄ x

theorem contDiffAt_theta₁ {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ theta₁ x :=
  contDiffOn_theta₁.contDiffAt (isOpen_Ioi.mem_nhds hx)

theorem contDiffAt_theta₃ (t₂ : ℝ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ (theta₃ t₂) x :=
  (contDiffOn_theta₃ t₂).contDiffAt (isOpen_Ioi.mem_nhds hx)

theorem contDiffAt_theta₅ (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (theta₅ t₃ t₄) x :=
  (contDiffOn_theta₅ t₃ t₄).contDiffAt (isOpen_Ioi.mem_nhds hx)

private theorem hasDerivAt_mul_sqrt {P : ℝ → ℝ} {P' x : ℝ}
    (hP : HasDerivAt P P' x) (hx : 0 < x) :
    HasDerivAt (fun t ↦ P t * Real.sqrt t)
      (P' * Real.sqrt x + P x / (2 * Real.sqrt x)) x := by
  refine (hP.mul (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_mul_sqrt {P P₁ : ℝ → ℝ} {P'' x : ℝ}
    (hP : ∀ t, HasDerivAt P (P₁ t) t) (hP₁ : HasDerivAt P₁ P'' x) (hx : 0 < x) :
    HasDerivAt (deriv (fun t ↦ P t * Real.sqrt t))
      (P'' * Real.sqrt x + P₁ x / Real.sqrt x - P x / (4 * x * Real.sqrt x)) x := by
  have hev : deriv (fun t ↦ P t * Real.sqrt t) =ᶠ[𝓝 x]
      fun t ↦ P₁ t * Real.sqrt t + P t / (2 * Real.sqrt t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (hasDerivAt_mul_sqrt (hP t) ht).deriv
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h1 : HasDerivAt (fun t ↦ P₁ t * Real.sqrt t)
      (P'' * Real.sqrt x + P₁ x / (2 * Real.sqrt x)) x :=
    hasDerivAt_mul_sqrt hP₁ hx
  have h2 : HasDerivAt (fun t ↦ P t / (2 * Real.sqrt t))
      ((P₁ x * (2 * Real.sqrt x) - P x * (2 * (1 / (2 * Real.sqrt x)))) /
        (2 * Real.sqrt x) ^ 2) x :=
    (hP x).div ((Real.hasDerivAt_sqrt hx.ne').const_mul 2) (mul_ne_zero two_ne_zero hs0)
  refine ((h1.add h2).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  field_simp [hx.ne', hs0]
  rw [hsq]
  ring

theorem hasDerivAt_theta₀ (x : ℝ) : HasDerivAt theta₀ 0 x := by
  rw [theta₀_def]; exact hasDerivAt_const x 1

theorem hasDerivAt_theta₁ {x : ℝ} (hx : 0 < x) :
    HasDerivAt theta₁ (1 / (2 * Real.sqrt x)) x := by
  rw [theta₁_def]; exact Real.hasDerivAt_sqrt hx.ne'

private theorem hasDerivAt_deriv_theta₁ {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv theta₁) (-1 / (4 * x * Real.sqrt x)) x := by
  have h := hasDerivAt_deriv_mul_sqrt (P := fun _ ↦ (1 : ℝ)) (P₁ := fun _ ↦ 0) (P'' := 0)
    (fun t ↦ hasDerivAt_const t 1) (hasDerivAt_const x 0) hx
  have heq : (fun t ↦ (1 : ℝ) * Real.sqrt t) = theta₁ := by rw [theta₁_def]; ext; simp
  rw [heq] at h
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_theta₂ (t₁ x : ℝ) : HasDerivAt (theta₂ t₁) (2 * x) x := by
  rw [theta₂_def]
  simpa using ((hasDerivAt_pow 2 x).add_const t₁)

private theorem hasDerivAt_deriv_theta₂ (t₁ x : ℝ) :
    HasDerivAt (deriv (theta₂ t₁)) 2 x := by
  have heq : deriv (theta₂ t₁) = fun s ↦ 2 * s := funext fun s ↦ (hasDerivAt_theta₂ t₁ s).deriv
  rw [heq]
  simpa using (hasDerivAt_id' x).const_mul 2

theorem hasDerivAt_redTheta₃ (t₂ x : ℝ) :
    HasDerivAt (redTheta₃ t₂) (3 * x ^ 3) x := by
  rw [redTheta₃_def]
  refine (((hasDerivAt_pow 4 x).const_mul (3 / 4 : ℝ)).add_const t₂).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_redTheta₃ (t₂ x : ℝ) :
    HasDerivAt (deriv (redTheta₃ t₂)) (9 * x ^ 2) x := by
  have heq : deriv (redTheta₃ t₂) = fun s ↦ 3 * s ^ 3 :=
    funext fun s ↦ (hasDerivAt_redTheta₃ t₂ s).deriv
  rw [heq]
  refine ((hasDerivAt_pow 3 x).const_mul 3).congr_deriv ?_
  ring

theorem hasDerivAt_theta₃ (t₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (theta₃ t₂)
      (3 * x ^ 3 * Real.sqrt x + redTheta₃ t₂ x / (2 * Real.sqrt x)) x := by
  have heq : theta₃ t₂ = fun t ↦ redTheta₃ t₂ t * Real.sqrt t := funext (theta₃_eq_redTheta₃ t₂)
  rw [heq]
  exact hasDerivAt_mul_sqrt (hasDerivAt_redTheta₃ t₂ x) hx

private theorem hasDerivAt_deriv_theta₃ (t₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (theta₃ t₂))
      (9 * x ^ 2 * Real.sqrt x + 3 * x ^ 3 / Real.sqrt x -
        redTheta₃ t₂ x / (4 * x * Real.sqrt x)) x := by
  have heq : theta₃ t₂ = fun t ↦ redTheta₃ t₂ t * Real.sqrt t := funext (theta₃_eq_redTheta₃ t₂)
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 3) (9 * x ^ 2) x :=
    ((hasDerivAt_pow 3 x).const_mul 3).congr_deriv (by ring)
  exact hasDerivAt_deriv_mul_sqrt (hasDerivAt_redTheta₃ t₂) hd hx

theorem hasDerivAt_theta₄ (t₂ t₃ x : ℝ) :
    HasDerivAt (theta₄ t₂ t₃) ((15 / 4 : ℝ) * x ^ 7 + 15 * t₂ * x ^ 3 + 2 * t₃ * x) x := by
  rw [theta₄_def]
  refine (((((hasDerivAt_pow 8 x).const_mul (15 / 32 : ℝ)).fun_add
    ((hasDerivAt_pow 4 x).const_mul ((15 / 4 : ℝ) * t₂))).fun_add
    ((hasDerivAt_pow 2 x).const_mul t₃)).sub_const ((5 / 2 : ℝ) * t₂ ^ 2)).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_theta₄ (t₂ t₃ x : ℝ) :
    HasDerivAt (deriv (theta₄ t₂ t₃)) ((105 / 4 : ℝ) * x ^ 6 + 45 * t₂ * x ^ 2 + 2 * t₃) x := by
  have heq : deriv (theta₄ t₂ t₃) = fun s ↦ (15 / 4 : ℝ) * s ^ 7 + 15 * t₂ * s ^ 3 + 2 * t₃ * s :=
    funext fun s ↦ (hasDerivAt_theta₄ t₂ t₃ s).deriv
  rw [heq]
  refine ((((hasDerivAt_pow 7 x).const_mul (15 / 4 : ℝ)).fun_add
    ((hasDerivAt_pow 3 x).const_mul (15 * t₂))).fun_add
    ((hasDerivAt_id' x).const_mul (2 * t₃))).congr_deriv ?_
  ring

theorem hasDerivAt_redTheta₅ (t₃ t₄ x : ℝ) :
    HasDerivAt (redTheta₅ t₃ t₄)
      ((1575 / 512 : ℝ) * x ^ 11 + (105 / 4 : ℝ) * t₃ * x ^ 5 + 3 * t₄ * x ^ 3) x := by
  rw [redTheta₅_def]
  refine (((((hasDerivAt_pow 12 x).const_mul (525 / 2048 : ℝ)).fun_add
    ((hasDerivAt_pow 6 x).const_mul ((35 / 8 : ℝ) * t₃))).fun_add
    ((hasDerivAt_pow 4 x).const_mul ((3 / 4 : ℝ) * t₄))).sub_const
      ((7 / 3 : ℝ) * t₃ ^ 2)).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_redTheta₅ (t₃ t₄ x : ℝ) :
    HasDerivAt (deriv (redTheta₅ t₃ t₄))
      ((17325 / 512 : ℝ) * x ^ 10 + (525 / 4 : ℝ) * t₃ * x ^ 4 + 9 * t₄ * x ^ 2) x := by
  have heq : deriv (redTheta₅ t₃ t₄) = fun s ↦
      (1575 / 512 : ℝ) * s ^ 11 + (105 / 4 : ℝ) * t₃ * s ^ 5 + 3 * t₄ * s ^ 3 :=
    funext fun s ↦ (hasDerivAt_redTheta₅ t₃ t₄ s).deriv
  rw [heq]
  refine ((((hasDerivAt_pow 11 x).const_mul (1575 / 512 : ℝ)).fun_add
    ((hasDerivAt_pow 5 x).const_mul ((105 / 4 : ℝ) * t₃))).fun_add
    ((hasDerivAt_pow 3 x).const_mul (3 * t₄))).congr_deriv ?_
  ring

theorem hasDerivAt_theta₅ (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (theta₅ t₃ t₄)
      (((1575 / 512 : ℝ) * x ^ 11 + (105 / 4 : ℝ) * t₃ * x ^ 5 + 3 * t₄ * x ^ 3) * Real.sqrt x +
        redTheta₅ t₃ t₄ x / (2 * Real.sqrt x)) x := by
  have heq : theta₅ t₃ t₄ = fun t ↦ redTheta₅ t₃ t₄ t * Real.sqrt t :=
    funext (theta₅_eq_redTheta₅ t₃ t₄)
  rw [heq]
  exact hasDerivAt_mul_sqrt (hasDerivAt_redTheta₅ t₃ t₄ x) hx

private theorem hasDerivAt_deriv_theta₅ (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (theta₅ t₃ t₄))
      (((17325 / 512 : ℝ) * x ^ 10 + (525 / 4 : ℝ) * t₃ * x ^ 4 + 9 * t₄ * x ^ 2) * Real.sqrt x +
        ((1575 / 512 : ℝ) * x ^ 11 + (105 / 4 : ℝ) * t₃ * x ^ 5 + 3 * t₄ * x ^ 3) / Real.sqrt x -
        redTheta₅ t₃ t₄ x / (4 * x * Real.sqrt x)) x := by
  have heq : theta₅ t₃ t₄ = fun t ↦ redTheta₅ t₃ t₄ t * Real.sqrt t :=
    funext (theta₅_eq_redTheta₅ t₃ t₄)
  rw [heq]
  have hd : HasDerivAt
      (fun s : ℝ ↦ (1575 / 512 : ℝ) * s ^ 11 + (105 / 4 : ℝ) * t₃ * s ^ 5 + 3 * t₄ * s ^ 3)
      ((17325 / 512 : ℝ) * x ^ 10 + (525 / 4 : ℝ) * t₃ * x ^ 4 + 9 * t₄ * x ^ 2) x :=
    ((((hasDerivAt_pow 11 x).const_mul (1575 / 512 : ℝ)).fun_add
      ((hasDerivAt_pow 5 x).const_mul ((105 / 4 : ℝ) * t₃))).fun_add
      ((hasDerivAt_pow 3 x).const_mul (3 * t₄))).congr_deriv (by ring)
  exact hasDerivAt_deriv_mul_sqrt (hasDerivAt_redTheta₅ t₃ t₄) hd hx

theorem hasDerivAt_theta₆ (t₃ t₄ t₅ x : ℝ) :
    HasDerivAt (theta₆ t₃ t₄ t₅)
      ((297675 / 131072 : ℝ) * x ^ 17 + (59535 / 512 : ℝ) * t₃ * x ^ 11 +
        (4725 / 128 : ℝ) * t₄ * x ^ 9 + (15 / 4 : ℝ) * t₅ * x ^ 7 -
        (6615 / 16 : ℝ) * t₃ ^ 2 * x ^ 5 - 63 * t₃ * t₄ * x ^ 3 +
        2 * (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2) * x) x := by
  rw [theta₆_def]
  refine (((((((((hasDerivAt_pow 18 x).const_mul (33075 / 262144 : ℝ)).fun_add
    ((hasDerivAt_pow 12 x).const_mul ((19845 / 2048 : ℝ) * t₃))).fun_add
    ((hasDerivAt_pow 10 x).const_mul ((945 / 256 : ℝ) * t₄))).fun_add
    ((hasDerivAt_pow 8 x).const_mul ((15 / 32 : ℝ) * t₅))).fun_sub
    ((hasDerivAt_pow 6 x).const_mul ((2205 / 32 : ℝ) * t₃ ^ 2))).fun_sub
    ((hasDerivAt_pow 4 x).const_mul ((63 / 4 : ℝ) * t₃ * t₄))).fun_add
    ((hasDerivAt_pow 2 x).const_mul (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2))).sub_const
      ((49 / 2 : ℝ) * t₃ ^ 3)).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_theta₆ (t₃ t₄ t₅ x : ℝ) :
    HasDerivAt (deriv (theta₆ t₃ t₄ t₅))
      ((5060475 / 131072 : ℝ) * x ^ 16 + (654885 / 512 : ℝ) * t₃ * x ^ 10 +
        (42525 / 128 : ℝ) * t₄ * x ^ 8 + (105 / 4 : ℝ) * t₅ * x ^ 6 -
        (33075 / 16 : ℝ) * t₃ ^ 2 * x ^ 4 - 189 * t₃ * t₄ * x ^ 2 +
        2 * (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2)) x := by
  have heq : deriv (theta₆ t₃ t₄ t₅) = fun s ↦ (297675 / 131072 : ℝ) * s ^ 17 +
      (59535 / 512 : ℝ) * t₃ * s ^ 11 + (4725 / 128 : ℝ) * t₄ * s ^ 9 +
      (15 / 4 : ℝ) * t₅ * s ^ 7 - (6615 / 16 : ℝ) * t₃ ^ 2 * s ^ 5 -
      63 * t₃ * t₄ * s ^ 3 + 2 * (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2) * s := by
    ext s; rw [(hasDerivAt_theta₆ t₃ t₄ t₅ s).deriv]
  rw [heq]
  have h1 := (hasDerivAt_pow 17 x).const_mul (297675 / 131072 : ℝ)
  have h2 := (hasDerivAt_pow 11 x).const_mul ((59535 / 512 : ℝ) * t₃)
  have h3 := (hasDerivAt_pow 9 x).const_mul ((4725 / 128 : ℝ) * t₄)
  have h4 := (hasDerivAt_pow 7 x).const_mul ((15 / 4 : ℝ) * t₅)
  have h5 := (hasDerivAt_pow 5 x).const_mul ((6615 / 16 : ℝ) * t₃ ^ 2)
  have h6 := (hasDerivAt_pow 3 x).const_mul (63 * t₃ * t₄)
  have h7 := (hasDerivAt_id' x).const_mul (2 * (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2))
  refine ((((((h1.fun_add h2).fun_add h3).fun_add h4).fun_sub h5).fun_sub
    h6).fun_add h7).congr_deriv ?_
  ring

/-! ### 2. Theta Potentials `V₀`–`V₆`, Rational Closed Forms, and Limits -/

/-- `V₀(x) = -1/(4x²) - 2 ∂_x² log |θ₀(x)|`. -/
noncomputable def V₀ (x : ℝ) : ℝ := thetaPotential theta₀ x
theorem V₀_def : V₀ = thetaPotential theta₀ := by ext x; simp [V₀]
@[simp] theorem V₀_apply (x : ℝ) : V₀ x = thetaPotential theta₀ x := by simp [V₀]

/-- `V₁(x) = -1/(4x²) - 2 ∂_x² log |θ₁(x)|` (`\eqref{startnu=1)}`, L858). -/
noncomputable def V₁ (x : ℝ) : ℝ := thetaPotential theta₁ x
theorem V₁_def : V₁ = thetaPotential theta₁ := by ext x; simp [V₁]
@[simp] theorem V₁_apply (x : ℝ) : V₁ x = thetaPotential theta₁ x := by simp [V₁]

/-- `V₂(t₁, x) = -1/(4x²) - 2 ∂_x² log |θ₂(t₁, x)|` (`\eqref{firstDarboux}`, L875). -/
noncomputable def V₂ (t₁ x : ℝ) : ℝ := thetaPotential (theta₂ t₁) x
theorem V₂_def (t₁ : ℝ) : V₂ t₁ = thetaPotential (theta₂ t₁) := by ext x; simp [V₂]
@[simp] theorem V₂_apply (t₁ x : ℝ) : V₂ t₁ x = thetaPotential (theta₂ t₁) x := by simp [V₂]

/-- `V₃(t₂, x) = -1/(4x²) - 2 ∂_x² log |θ₃(t₂, x)|` (`\eqref{secondDarboux}`, L1129). -/
noncomputable def V₃ (t₂ x : ℝ) : ℝ := thetaPotential (theta₃ t₂) x
theorem V₃_def (t₂ : ℝ) : V₃ t₂ = thetaPotential (theta₃ t₂) := by ext x; simp [V₃]
@[simp] theorem V₃_apply (t₂ x : ℝ) : V₃ t₂ x = thetaPotential (theta₃ t₂) x := by simp [V₃]

/-- `V₄(t₂, t₃, x) = -1/(4x²) - 2 ∂_x² log |θ₄(t₂, t₃, x)|` (`\eqref{thirdDarboux}`, L1265). -/
noncomputable def V₄ (t₂ t₃ x : ℝ) : ℝ := thetaPotential (theta₄ t₂ t₃) x
theorem V₄_def (t₂ t₃ : ℝ) : V₄ t₂ t₃ = thetaPotential (theta₄ t₂ t₃) := by ext x; simp [V₄]
@[simp] theorem V₄_apply (t₂ t₃ x : ℝ) :
    V₄ t₂ t₃ x = thetaPotential (theta₄ t₂ t₃) x := by simp [V₄]

/-- `V₅(t₃, t₄, x) = -1/(4x²) - 2 ∂_x² log |θ₅(t₃, t₄, x)|` (`\eqref{fourthDarboux}`, L1409). -/
noncomputable def V₅ (t₃ t₄ x : ℝ) : ℝ := thetaPotential (theta₅ t₃ t₄) x
theorem V₅_def (t₃ t₄ : ℝ) : V₅ t₃ t₄ = thetaPotential (theta₅ t₃ t₄) := by ext x; simp [V₅]
@[simp] theorem V₅_apply (t₃ t₄ x : ℝ) :
    V₅ t₃ t₄ x = thetaPotential (theta₅ t₃ t₄) x := by simp [V₅]

/-- `V₆(t₃, t₄, t₅, x) = -1/(4x²) - 2 ∂_x² log |θ₆(t₃, t₄, t₅, x)|`. -/
noncomputable def V₆ (t₃ t₄ t₅ x : ℝ) : ℝ := thetaPotential (theta₆ t₃ t₄ t₅) x
theorem V₆_def (t₃ t₄ t₅ : ℝ) : V₆ t₃ t₄ t₅ = thetaPotential (theta₆ t₃ t₄ t₅) := by
  ext x; simp [V₆]
@[simp] theorem V₆_apply (t₃ t₄ t₅ x : ℝ) :
    V₆ t₃ t₄ t₅ x = thetaPotential (theta₆ t₃ t₄ t₅) x := by simp [V₆]

/-- Explicit rational closed form for `V₂(t₁, x)` (`main.tex` L1092). -/
noncomputable def V₂Rat (t₁ x : ℝ) : ℝ :=
  (15 * x ^ 4 - 18 * t₁ * x ^ 2 - t₁ ^ 2) /
    (4 * x ^ 6 + 8 * t₁ * x ^ 4 + 4 * t₁ ^ 2 * x ^ 2)

theorem V₂Rat_def (t₁ : ℝ) :
    V₂Rat t₁ = fun x ↦ (15 * x ^ 4 - 18 * t₁ * x ^ 2 - t₁ ^ 2) /
      (4 * x ^ 6 + 8 * t₁ * x ^ 4 + 4 * t₁ ^ 2 * x ^ 2) := by
  ext x; simp [V₂Rat]

@[simp] theorem V₂Rat_apply (t₁ x : ℝ) :
    V₂Rat t₁ x = (15 * x ^ 4 - 18 * t₁ * x ^ 2 - t₁ ^ 2) /
      (4 * x ^ 6 + 8 * t₁ * x ^ 4 + 4 * t₁ ^ 2 * x ^ 2) := by
  simp [V₂Rat]

/-- Explicit rational closed form for `V₃(t₂, x)` in the `§3` parameter `t₂`. -/
noncomputable def V₃Rat (t₂ x : ℝ) : ℝ :=
  ((315 / 16 : ℝ) * x ^ 8 - (135 / 2 : ℝ) * t₂ * x ^ 4 + 3 * t₂ ^ 2) /
    (4 * x ^ 2 * redTheta₃ t₂ x ^ 2)

theorem V₃Rat_def (t₂ : ℝ) :
    V₃Rat t₂ = fun x ↦ ((315 / 16 : ℝ) * x ^ 8 - (135 / 2 : ℝ) * t₂ * x ^ 4 + 3 * t₂ ^ 2) /
      (4 * x ^ 2 * redTheta₃ t₂ x ^ 2) := by
  ext x; simp [V₃Rat]

@[simp] theorem V₃Rat_apply (t₂ x : ℝ) :
    V₃Rat t₂ x = ((315 / 16 : ℝ) * x ^ 8 - (135 / 2 : ℝ) * t₂ * x ^ 4 + 3 * t₂ ^ 2) /
      (4 * x ^ 2 * redTheta₃ t₂ x ^ 2) := by
  simp [V₃Rat]

/-- Explicit rational closed form for `V₄(t₂, t₃, x)`. -/
noncomputable def V₄Rat (t₂ t₃ x : ℝ) : ℝ :=
  ((14175 / 1024 : ℝ) * x ^ 16 - (3825 / 64 : ℝ) * t₂ * x ^ 12 -
    (1575 / 16 : ℝ) * t₃ * x ^ 10 + (30825 / 32 : ℝ) * t₂ ^ 2 * x ^ 8 +
    (105 / 2 : ℝ) * t₂ * t₃ * x ^ 6 + 15 * t₃ ^ 2 * x ^ 4 +
    (3675 / 4 : ℝ) * t₂ ^ 3 * x ^ 4 + 45 * t₂ ^ 2 * t₃ * x ^ 2 - (25 / 4 : ℝ) * t₂ ^ 4) /
    (4 * x ^ 2 * theta₄ t₂ t₃ x ^ 2)

theorem V₄Rat_def (t₂ t₃ : ℝ) :
    V₄Rat t₂ t₃ = fun x ↦ ((14175 / 1024 : ℝ) * x ^ 16 - (3825 / 64 : ℝ) * t₂ * x ^ 12 -
      (1575 / 16 : ℝ) * t₃ * x ^ 10 + (30825 / 32 : ℝ) * t₂ ^ 2 * x ^ 8 +
      (105 / 2 : ℝ) * t₂ * t₃ * x ^ 6 + 15 * t₃ ^ 2 * x ^ 4 +
      (3675 / 4 : ℝ) * t₂ ^ 3 * x ^ 4 + 45 * t₂ ^ 2 * t₃ * x ^ 2 - (25 / 4 : ℝ) * t₂ ^ 4) /
      (4 * x ^ 2 * theta₄ t₂ t₃ x ^ 2) := by
  ext x; simp [V₄Rat]

@[simp] theorem V₄Rat_apply (t₂ t₃ x : ℝ) :
    V₄Rat t₂ t₃ x = ((14175 / 1024 : ℝ) * x ^ 16 - (3825 / 64 : ℝ) * t₂ * x ^ 12 -
      (1575 / 16 : ℝ) * t₃ * x ^ 10 + (30825 / 32 : ℝ) * t₂ ^ 2 * x ^ 8 +
      (105 / 2 : ℝ) * t₂ * t₃ * x ^ 6 + 15 * t₃ ^ 2 * x ^ 4 +
      (3675 / 4 : ℝ) * t₂ ^ 3 * x ^ 4 + 45 * t₂ ^ 2 * t₃ * x ^ 2 - (25 / 4 : ℝ) * t₂ ^ 4) /
      (4 * x ^ 2 * theta₄ t₂ t₃ x ^ 2) := by
  simp [V₄Rat]

/-- Explicit rational closed form for `V₅(t₃, t₄, x)`. -/
noncomputable def V₅Rat (t₃ t₄ x : ℝ) : ℝ :=
  ((27286875 / 4194304 : ℝ) * x ^ 24 - (1267875 / 8192 : ℝ) * t₃ * x ^ 18 -
    (297675 / 4096 : ℝ) * t₄ * x ^ 16 + (1642725 / 1024 : ℝ) * t₃ ^ 2 * x ^ 12 +
    (2835 / 16 : ℝ) * t₃ * t₄ * x ^ 10 + (315 / 16 : ℝ) * t₄ ^ 2 * x ^ 8 +
    (9555 / 4 : ℝ) * t₃ ^ 3 * x ^ 6 + (315 / 2 : ℝ) * t₃ ^ 2 * t₄ * x ^ 4 +
    (49 / 3 : ℝ) * t₃ ^ 4) / (4 * x ^ 2 * redTheta₅ t₃ t₄ x ^ 2)

theorem V₅Rat_def (t₃ t₄ : ℝ) :
    V₅Rat t₃ t₄ = fun x ↦ ((27286875 / 4194304 : ℝ) * x ^ 24 -
      (1267875 / 8192 : ℝ) * t₃ * x ^ 18 - (297675 / 4096 : ℝ) * t₄ * x ^ 16 +
      (1642725 / 1024 : ℝ) * t₃ ^ 2 * x ^ 12 + (2835 / 16 : ℝ) * t₃ * t₄ * x ^ 10 +
      (315 / 16 : ℝ) * t₄ ^ 2 * x ^ 8 + (9555 / 4 : ℝ) * t₃ ^ 3 * x ^ 6 +
      (315 / 2 : ℝ) * t₃ ^ 2 * t₄ * x ^ 4 + (49 / 3 : ℝ) * t₃ ^ 4) /
      (4 * x ^ 2 * redTheta₅ t₃ t₄ x ^ 2) := by
  ext x; simp [V₅Rat]

@[simp] theorem V₅Rat_apply (t₃ t₄ x : ℝ) :
    V₅Rat t₃ t₄ x = ((27286875 / 4194304 : ℝ) * x ^ 24 - (1267875 / 8192 : ℝ) * t₃ * x ^ 18 -
      (297675 / 4096 : ℝ) * t₄ * x ^ 16 + (1642725 / 1024 : ℝ) * t₃ ^ 2 * x ^ 12 +
      (2835 / 16 : ℝ) * t₃ * t₄ * x ^ 10 + (315 / 16 : ℝ) * t₄ ^ 2 * x ^ 8 +
      (9555 / 4 : ℝ) * t₃ ^ 3 * x ^ 6 + (315 / 2 : ℝ) * t₃ ^ 2 * t₄ * x ^ 4 +
      (49 / 3 : ℝ) * t₃ ^ 4) / (4 * x ^ 2 * redTheta₅ t₃ t₄ x ^ 2) := by
  simp [V₅Rat]

/-- Numerator polynomial of `V₆(t₃, t₄, t₅, x)` over `4 x² θ₆(t₃, t₄, t₅, x)²`. -/
noncomputable def V₆Num (t₃ t₄ t₅ x : ℝ) : ℝ :=
  (156435654375 / 68719476736 : ℝ) * x ^ 36 - (16409334375 / 268435456 : ℝ) * t₃ * x ^ 30 -
    (4532101875 / 33554432 : ℝ) * t₄ * x ^ 28 - (147349125 / 4194304 : ℝ) * t₅ * x ^ 26 +
    (36246396375 / 2097152 : ℝ) * t₃ ^ 2 * x ^ 24 + (4115356875 / 524288 : ℝ) * t₃ * t₄ * x ^ 22 +
    (197358525 / 131072 : ℝ) * t₄ ^ 2 * x ^ 20 - (13395375 / 131072 : ℝ) * t₃ * t₅ * x ^ 20 +
    (779625 / 4096 : ℝ) * t₄ * t₅ * x ^ 18 + (27540130275 / 262144 : ℝ) * t₃ ^ 3 * x ^ 18 +
    (14175 / 1024 : ℝ) * t₅ ^ 2 * x ^ 16 + (30422385 / 512 : ℝ) * t₃ ^ 2 * t₄ * x ^ 16 +
    (22920975 / 1024 : ℝ) * t₃ * t₄ ^ 2 * x ^ 14 - (9426375 / 1024 : ℝ) * t₃ ^ 2 * t₅ * x ^ 14 +
    (355509 / 128 : ℝ) * t₄ ^ 3 * x ^ 12 - (165375 / 128 : ℝ) * t₃ * t₄ * t₅ * x ^ 12 +
    (971432595 / 2048 : ℝ) * t₃ ^ 4 * x ^ 12 + (2835 / 16 : ℝ) * t₄ ^ 2 * t₅ * x ^ 10 -
    (1575 / 16 : ℝ) * t₃ * t₅ ^ 2 * x ^ 10 + (29496285 / 256 : ℝ) * t₃ ^ 3 * t₄ * x ^ 10 -
    (3969 / 8 : ℝ) * t₃ ^ 2 * t₄ ^ 2 * x ^ 8 + (310905 / 32 : ℝ) * t₃ ^ 3 * t₅ * x ^ 8 +
    (3969 / 10 : ℝ) * t₃ * t₄ ^ 3 * x ^ 6 - (441 / 2 : ℝ) * t₃ ^ 2 * t₄ * t₅ * x ^ 6 -
    (13073445 / 32 : ℝ) * t₃ ^ 5 * x ^ 6 + (243 / 5 : ℝ) * t₄ ^ 4 * x ^ 4 -
    54 * t₃ * t₄ ^ 2 * t₅ * x ^ 4 + 15 * t₃ ^ 2 * t₅ ^ 2 * x ^ 4 -
    (151263 / 4 : ℝ) * t₃ ^ 4 * t₄ * x ^ 4 - (3969 / 5 : ℝ) * t₃ ^ 3 * t₄ ^ 2 * x ^ 2 +
    441 * t₃ ^ 4 * t₅ * x ^ 2 - (2401 / 4 : ℝ) * t₃ ^ 6

theorem V₆Num_def (t₃ t₄ t₅ : ℝ) :
    V₆Num t₃ t₄ t₅ = fun x ↦
      (156435654375 / 68719476736 : ℝ) * x ^ 36 - (16409334375 / 268435456 : ℝ) * t₃ * x ^ 30 -
        (4532101875 / 33554432 : ℝ) * t₄ * x ^ 28 - (147349125 / 4194304 : ℝ) * t₅ * x ^ 26 +
        (36246396375 / 2097152 : ℝ) * t₃ ^ 2 * x ^ 24 +
        (4115356875 / 524288 : ℝ) * t₃ * t₄ * x ^ 22 +
        (197358525 / 131072 : ℝ) * t₄ ^ 2 * x ^ 20 - (13395375 / 131072 : ℝ) * t₃ * t₅ * x ^ 20 +
        (779625 / 4096 : ℝ) * t₄ * t₅ * x ^ 18 + (27540130275 / 262144 : ℝ) * t₃ ^ 3 * x ^ 18 +
        (14175 / 1024 : ℝ) * t₅ ^ 2 * x ^ 16 + (30422385 / 512 : ℝ) * t₃ ^ 2 * t₄ * x ^ 16 +
        (22920975 / 1024 : ℝ) * t₃ * t₄ ^ 2 * x ^ 14 - (9426375 / 1024 : ℝ) * t₃ ^ 2 * t₅ * x ^ 14 +
        (355509 / 128 : ℝ) * t₄ ^ 3 * x ^ 12 - (165375 / 128 : ℝ) * t₃ * t₄ * t₅ * x ^ 12 +
        (971432595 / 2048 : ℝ) * t₃ ^ 4 * x ^ 12 + (2835 / 16 : ℝ) * t₄ ^ 2 * t₅ * x ^ 10 -
        (1575 / 16 : ℝ) * t₃ * t₅ ^ 2 * x ^ 10 + (29496285 / 256 : ℝ) * t₃ ^ 3 * t₄ * x ^ 10 -
        (3969 / 8 : ℝ) * t₃ ^ 2 * t₄ ^ 2 * x ^ 8 + (310905 / 32 : ℝ) * t₃ ^ 3 * t₅ * x ^ 8 +
        (3969 / 10 : ℝ) * t₃ * t₄ ^ 3 * x ^ 6 - (441 / 2 : ℝ) * t₃ ^ 2 * t₄ * t₅ * x ^ 6 -
        (13073445 / 32 : ℝ) * t₃ ^ 5 * x ^ 6 + (243 / 5 : ℝ) * t₄ ^ 4 * x ^ 4 -
        54 * t₃ * t₄ ^ 2 * t₅ * x ^ 4 + 15 * t₃ ^ 2 * t₅ ^ 2 * x ^ 4 -
        (151263 / 4 : ℝ) * t₃ ^ 4 * t₄ * x ^ 4 - (3969 / 5 : ℝ) * t₃ ^ 3 * t₄ ^ 2 * x ^ 2 +
        441 * t₃ ^ 4 * t₅ * x ^ 2 - (2401 / 4 : ℝ) * t₃ ^ 6 := by
  ext x; simp [V₆Num]

@[simp] theorem V₆Num_apply (t₃ t₄ t₅ x : ℝ) :
    V₆Num t₃ t₄ t₅ x =
      (156435654375 / 68719476736 : ℝ) * x ^ 36 - (16409334375 / 268435456 : ℝ) * t₃ * x ^ 30 -
        (4532101875 / 33554432 : ℝ) * t₄ * x ^ 28 - (147349125 / 4194304 : ℝ) * t₅ * x ^ 26 +
        (36246396375 / 2097152 : ℝ) * t₃ ^ 2 * x ^ 24 +
        (4115356875 / 524288 : ℝ) * t₃ * t₄ * x ^ 22 +
        (197358525 / 131072 : ℝ) * t₄ ^ 2 * x ^ 20 - (13395375 / 131072 : ℝ) * t₃ * t₅ * x ^ 20 +
        (779625 / 4096 : ℝ) * t₄ * t₅ * x ^ 18 + (27540130275 / 262144 : ℝ) * t₃ ^ 3 * x ^ 18 +
        (14175 / 1024 : ℝ) * t₅ ^ 2 * x ^ 16 + (30422385 / 512 : ℝ) * t₃ ^ 2 * t₄ * x ^ 16 +
        (22920975 / 1024 : ℝ) * t₃ * t₄ ^ 2 * x ^ 14 - (9426375 / 1024 : ℝ) * t₃ ^ 2 * t₅ * x ^ 14 +
        (355509 / 128 : ℝ) * t₄ ^ 3 * x ^ 12 - (165375 / 128 : ℝ) * t₃ * t₄ * t₅ * x ^ 12 +
        (971432595 / 2048 : ℝ) * t₃ ^ 4 * x ^ 12 + (2835 / 16 : ℝ) * t₄ ^ 2 * t₅ * x ^ 10 -
        (1575 / 16 : ℝ) * t₃ * t₅ ^ 2 * x ^ 10 + (29496285 / 256 : ℝ) * t₃ ^ 3 * t₄ * x ^ 10 -
        (3969 / 8 : ℝ) * t₃ ^ 2 * t₄ ^ 2 * x ^ 8 + (310905 / 32 : ℝ) * t₃ ^ 3 * t₅ * x ^ 8 +
        (3969 / 10 : ℝ) * t₃ * t₄ ^ 3 * x ^ 6 - (441 / 2 : ℝ) * t₃ ^ 2 * t₄ * t₅ * x ^ 6 -
        (13073445 / 32 : ℝ) * t₃ ^ 5 * x ^ 6 + (243 / 5 : ℝ) * t₄ ^ 4 * x ^ 4 -
        54 * t₃ * t₄ ^ 2 * t₅ * x ^ 4 + 15 * t₃ ^ 2 * t₅ ^ 2 * x ^ 4 -
        (151263 / 4 : ℝ) * t₃ ^ 4 * t₄ * x ^ 4 - (3969 / 5 : ℝ) * t₃ ^ 3 * t₄ ^ 2 * x ^ 2 +
        441 * t₃ ^ 4 * t₅ * x ^ 2 - (2401 / 4 : ℝ) * t₃ ^ 6 := by
  simp [V₆Num]

/-- Explicit rational closed form for `V₆(t₃, t₄, t₅, x)`. -/
noncomputable def V₆Rat (t₃ t₄ t₅ x : ℝ) : ℝ :=
  V₆Num t₃ t₄ t₅ x / (4 * x ^ 2 * theta₆ t₃ t₄ t₅ x ^ 2)

theorem V₆Rat_def (t₃ t₄ t₅ : ℝ) :
    V₆Rat t₃ t₄ t₅ = fun x ↦ V₆Num t₃ t₄ t₅ x / (4 * x ^ 2 * theta₆ t₃ t₄ t₅ x ^ 2) := by
  ext x; simp [V₆Rat]

@[simp] theorem V₆Rat_apply (t₃ t₄ t₅ x : ℝ) :
    V₆Rat t₃ t₄ t₅ x = V₆Num t₃ t₄ t₅ x / (4 * x ^ 2 * theta₆ t₃ t₄ t₅ x ^ 2) := by
  simp [V₆Rat]

private theorem thetaPotential_poly {P : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (hx : x ≠ 0) (hPx : P x ≠ 0) :
    thetaPotential P x =
      (-(P x) ^ 2 - 8 * x ^ 2 * (deriv (deriv P) x * P x - (deriv P x) ^ 2)) /
        (4 * x ^ 2 * (P x) ^ 2) := by
  rw [thetaPotential_apply, ODE.deriv_deriv_log_abs hP hPx]
  field_simp [hx, hPx]; ring

private theorem thetaPotential_mul_sqrt {P : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (hx : 0 < x) (hPx : P x ≠ 0) :
    thetaPotential (fun t ↦ P t * Real.sqrt t) x =
      (3 * (P x) ^ 2 - 8 * x ^ 2 * (deriv (deriv P) x * P x - (deriv P x) ^ 2)) /
        (4 * x ^ 2 * (P x) ^ 2) := by
  have hs : ContDiffAt ℝ 2 Real.sqrt x :=
    (contDiffAt_id.sqrt hx.ne').of_le (WithTop.coe_le_coe.mpr le_top)
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hlog : deriv (deriv (fun t ↦ Real.log |Real.sqrt t|)) x = -1 / (2 * x ^ 2) := by
    have h1 : deriv Real.sqrt x = 1 / (2 * Real.sqrt x) := (Real.hasDerivAt_sqrt hx.ne').deriv
    have h2 : deriv (deriv Real.sqrt) x = -1 / (4 * x * Real.sqrt x) := by
      have heq : Real.sqrt = theta₁ := (funext theta₁_apply).symm
      rw [heq]; exact (hasDerivAt_deriv_theta₁ hx).deriv
    rw [ODE.deriv_deriv_log_abs hs hsx, h1, h2]
    have h2sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have h4sq : Real.sqrt x ^ 4 = x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2sq]
    field_simp [hx.ne', hsx]
    simp only [h2sq, h4sq]
    ring
  rw [thetaPotential_apply, ODE.deriv_deriv_log_abs_mul hP hs hPx hsx, hlog,
    ODE.deriv_deriv_log_abs hP hPx]
  field_simp [hx.ne', hPx]; ring

theorem V₀_eq (x : ℝ) : V₀ x = -1 / (4 * x ^ 2) := by
  have hlog : (fun t : ℝ ↦ Real.log |theta₀ t|) = 0 := by ext t; simp
  rw [V₀_apply, thetaPotential_apply, hlog]
  simp

theorem V₀_eq_besselPotential (x : ℝ) : V₀ x = besselPotential 0 x := by
  rw [V₀_eq, besselPotential_apply]; ring

theorem V₁_eq {x : ℝ} (hx : 0 < x) : V₁ x = 3 / (4 * x ^ 2) := by
  have heq : theta₁ = fun t ↦ (1 : ℝ) * Real.sqrt t := funext fun t ↦ by simp
  rw [V₁_apply, heq, thetaPotential_mul_sqrt contDiffAt_const hx one_ne_zero]
  have hd0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := deriv_const x 1
  have hdd0 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) x = 0 := by
    have : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun s ↦ deriv_const s 1
    rw [this, deriv_const]
  rw [hd0, hdd0]; field_simp [hx.ne']; ring

theorem V₁_eq_besselPotential {x : ℝ} (hx : 0 < x) : V₁ x = besselPotential 1 x := by
  rw [V₁_eq hx, besselPotential_apply]; ring

theorem V₂_eq (t₁ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₂ t₁ x ≠ 0) :
    V₂ t₁ x = (15 * x ^ 4 - 18 * t₁ * x ^ 2 - t₁ ^ 2) /
      (4 * x ^ 6 + 8 * t₁ * x ^ 4 + 4 * t₁ ^ 2 * x ^ 2) := by
  have hcd : ContDiffAt ℝ 2 (theta₂ t₁) x :=
    ((contDiff_theta₂ t₁).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [V₂_apply, thetaPotential_poly hcd hx.ne' hθ, (hasDerivAt_theta₂ t₁ x).deriv,
    (hasDerivAt_deriv_theta₂ t₁ x).deriv, theta₂_apply]
  have hden : 4 * x ^ 6 + 8 * t₁ * x ^ 4 + 4 * t₁ ^ 2 * x ^ 2 = 4 * x ^ 2 * (x ^ 2 + t₁) ^ 2 := by
    ring
  have hxt : x ^ 2 + t₁ ≠ 0 := by simpa only [theta₂_apply] using hθ
  rw [hden]
  field_simp [hx.ne', hxt]; ring

theorem V₂_eq_V₂Rat (t₁ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₂ t₁ x ≠ 0) :
    V₂ t₁ x = V₂Rat t₁ x :=
  V₂_eq t₁ hx hθ

theorem V₃_eq (t₂ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₃ t₂ x ≠ 0) :
    V₃ t₂ x = V₃Rat t₂ x := by
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  have hcd : ContDiffAt ℝ 2 (redTheta₃ t₂) x :=
    ((contDiff_redTheta₃ t₂).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : theta₃ t₂ = fun t ↦ redTheta₃ t₂ t * Real.sqrt t := funext (theta₃_eq_redTheta₃ t₂)
  rw [V₃_apply, heq, thetaPotential_mul_sqrt hcd hx hP, (hasDerivAt_redTheta₃ t₂ x).deriv,
    (hasDerivAt_deriv_redTheta₃ t₂ x).deriv, V₃Rat_apply, redTheta₃_apply]
  field_simp [hx.ne', hP]; ring

theorem V₃_monic_eq (t₂ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₃ t₂ x ≠ 0) :
    V₃ t₂ x =
      let ttilde₂ := (4 / 3 : ℝ) * t₂
      (35 * x ^ 8 - 90 * ttilde₂ * x ^ 4 + 3 * ttilde₂ ^ 2) /
        (4 * x ^ 10 + 8 * ttilde₂ * x ^ 6 + 4 * ttilde₂ ^ 2 * x ^ 2) := by
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  rw [V₃_eq t₂ hx hθ, V₃Rat_apply, redTheta₃_apply]
  dsimp only
  have hden : 4 * x ^ 10 + 8 * ((4 / 3 : ℝ) * t₂) * x ^ 6 +
      4 * ((4 / 3 : ℝ) * t₂) ^ 2 * x ^ 2 =
      (64 / 9 : ℝ) * x ^ 2 * ((3 / 4 : ℝ) * x ^ 4 + t₂) ^ 2 := by ring
  have hp' : (3 / 4 : ℝ) * x ^ 4 + t₂ ≠ 0 := by simpa only [redTheta₃_apply] using hP
  rw [hden]
  field_simp [hx.ne', hp']; ring

theorem V₄_eq (t₂ t₃ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₄ t₂ t₃ x ≠ 0) :
    V₄ t₂ t₃ x = V₄Rat t₂ t₃ x := by
  have hcd : ContDiffAt ℝ 2 (theta₄ t₂ t₃) x :=
    ((contDiff_theta₄ t₂ t₃).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [V₄_apply, thetaPotential_poly hcd hx.ne' hθ, (hasDerivAt_theta₄ t₂ t₃ x).deriv,
    (hasDerivAt_deriv_theta₄ t₂ t₃ x).deriv, V₄Rat_apply, theta₄_apply]
  field_simp [hx.ne', hθ]; ring

theorem V₅_eq (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₅ t₃ t₄ x ≠ 0) :
    V₅ t₃ t₄ x = V₅Rat t₃ t₄ x := by
  have hP : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ
  have hcd : ContDiffAt ℝ 2 (redTheta₅ t₃ t₄) x :=
    ((contDiff_redTheta₅ t₃ t₄).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : theta₅ t₃ t₄ = fun t ↦ redTheta₅ t₃ t₄ t * Real.sqrt t :=
    funext (theta₅_eq_redTheta₅ t₃ t₄)
  rw [V₅_apply, heq, thetaPotential_mul_sqrt hcd hx hP, (hasDerivAt_redTheta₅ t₃ t₄ x).deriv,
    (hasDerivAt_deriv_redTheta₅ t₃ t₄ x).deriv, V₅Rat_apply, redTheta₅_apply]
  field_simp [hx.ne', hP]; ring

theorem V₆_eq (t₃ t₄ t₅ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₆ t₃ t₄ t₅ x ≠ 0) :
    V₆ t₃ t₄ t₅ x = V₆Rat t₃ t₄ t₅ x := by
  have hcd : ContDiffAt ℝ 2 (theta₆ t₃ t₄ t₅) x :=
    ((contDiff_theta₆ t₃ t₄ t₅).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [V₆_apply, thetaPotential_poly hcd hx.ne' hθ, (hasDerivAt_theta₆ t₃ t₄ t₅ x).deriv,
    (hasDerivAt_deriv_theta₆ t₃ t₄ t₅ x).deriv, V₆Rat_apply, V₆Num_apply, theta₆_apply]
  field_simp [hx.ne', hθ]; ring

theorem V₂_zero {x : ℝ} (hx : 0 < x) : V₂ 0 x = besselPotential 2 x := by
  have hθ : theta₂ 0 x ≠ 0 := by simp only [theta₂_apply]; positivity [hx.ne']
  rw [V₂_eq 0 hx hθ, besselPotential_apply]
  field_simp [hx.ne']; ring

theorem V₃_zero {x : ℝ} (hx : 0 < x) : V₃ 0 x = besselPotential 3 x := by
  have hθ : theta₃ 0 x ≠ 0 := by
    rw [theta₃_ne_zero_iff 0 hx, redTheta₃_apply]; positivity [hx.ne']
  rw [V₃_eq 0 hx hθ, V₃Rat_apply, redTheta₃_apply, besselPotential_apply]
  field_simp [hx.ne']; ring

theorem V₂_limit_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t₁ ↦ V₂ t₁ x) (𝓝 0) (𝓝 (besselPotential 2 x)) := by
  have hev : (fun t₁ ↦ V₂ t₁ x) =ᶠ[𝓝 0] fun t₁ ↦ V₂Rat t₁ x := by
    have hcont : Continuous fun t₁ ↦ theta₂ t₁ x := by
      simp only [show (fun t₁ ↦ theta₂ t₁ x) = fun t₁ ↦ x ^ 2 + t₁ from funext fun t₁ ↦
        theta₂_apply t₁ x]
      fun_prop
    have hne : theta₂ 0 x ≠ 0 := by simp only [theta₂_apply]; positivity [hx.ne']
    filter_upwards [hcont.continuousAt.eventually_ne hne] with t₁ ht₁
    exact V₂_eq_V₂Rat t₁ hx ht₁
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun t₁ ↦ V₂Rat t₁ x) (𝓝 0) (𝓝 (V₂Rat 0 x)) := by
    have hden0 : 4 * x ^ 6 + 8 * 0 * x ^ 4 + 4 * 0 ^ 2 * x ^ 2 ≠ 0 := by positivity [hx.ne']
    have hrat : ContinuousAt (fun t₁ ↦ V₂Rat t₁ x) 0 := by
      simp only [show (fun t₁ ↦ V₂Rat t₁ x) = fun t₁ ↦
          (15 * x ^ 4 - 18 * t₁ * x ^ 2 - t₁ ^ 2) /
            (4 * x ^ 6 + 8 * t₁ * x ^ 4 + 4 * t₁ ^ 2 * x ^ 2) from
          funext fun t₁ ↦ V₂Rat_apply t₁ x]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hden0
    exact hrat.tendsto
  have hval : V₂Rat 0 x = besselPotential 2 x := by
    rw [V₂Rat_apply, besselPotential_apply]; field_simp [hx.ne']; ring
  rwa [hval] at hlim

theorem V₂_limit_inf {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t₁ ↦ V₂ t₁ x) atTop (𝓝 (besselPotential 0 x)) := by
  have hev : (fun t₁ ↦ V₂ t₁ x) =ᶠ[atTop] fun t₁ ↦
      (15 * x ^ 4 * t₁⁻¹ ^ 2 - 18 * x ^ 2 * t₁⁻¹ - 1) /
        (4 * x ^ 6 * t₁⁻¹ ^ 2 + 8 * x ^ 4 * t₁⁻¹ + 4 * x ^ 2) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t₁ ht₁ ↦ ?_⟩
    dsimp only
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one ht₁
    have hθ : theta₂ t₁ x ≠ 0 := by simp only [theta₂_apply]; positivity
    rw [V₂_eq t₁ hx hθ]
    field_simp [ht₁_pos.ne']
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun t₁ : ℝ ↦ 15 * x ^ 4 * t₁⁻¹ ^ 2 - 18 * x ^ 2 * t₁⁻¹ - 1)
      atTop (𝓝 (-1)) := by
    simpa using (((tendsto_const_nhds.mul (hinv.pow 2)).sub
      (tendsto_const_nhds.mul hinv)).sub tendsto_const_nhds)
  have hden : Tendsto (fun t₁ : ℝ ↦ 4 * x ^ 6 * t₁⁻¹ ^ 2 + 8 * x ^ 4 * t₁⁻¹ + 4 * x ^ 2)
      atTop (𝓝 (4 * x ^ 2)) := by
    simpa using (((tendsto_const_nhds.mul (hinv.pow 2)).add
      (tendsto_const_nhds.mul hinv)).add tendsto_const_nhds)
  have hdiv := hnum.div hden (by positivity [hx.ne'])
  rw [show (-1 / (4 * x ^ 2) : ℝ) = besselPotential 0 x by rw [besselPotential_apply]; ring] at hdiv
  exact hdiv

theorem V₃_limit_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t₂ ↦ V₃ t₂ x) (𝓝 0) (𝓝 (besselPotential 3 x)) := by
  have hev : (fun t₂ ↦ V₃ t₂ x) =ᶠ[𝓝 0] fun t₂ ↦ V₃Rat t₂ x := by
    have hcont : Continuous fun t₂ ↦ theta₃ t₂ x := by
      simp only [show (fun t₂ ↦ theta₃ t₂ x) = fun t₂ ↦ ((3 / 4 : ℝ) * x ^ 4 + t₂) * Real.sqrt x
          from funext fun t₂ ↦ theta₃_apply t₂ x]
      fun_prop
    have hne : theta₃ 0 x ≠ 0 := by
      rw [theta₃_ne_zero_iff 0 hx, redTheta₃_apply]; positivity [hx.ne']
    filter_upwards [hcont.continuousAt.eventually_ne hne] with t₂ ht₂
    exact V₃_eq t₂ hx ht₂
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun t₂ ↦ V₃Rat t₂ x) (𝓝 0) (𝓝 (V₃Rat 0 x)) := by
    have hden0 : 4 * x ^ 2 * redTheta₃ 0 x ^ 2 ≠ 0 := by
      simp only [redTheta₃_apply]; positivity [hx.ne']
    have hrat : ContinuousAt (fun t₂ ↦ V₃Rat t₂ x) 0 := by
      simp only [show (fun t₂ ↦ V₃Rat t₂ x) = fun t₂ ↦
          ((315 / 16 : ℝ) * x ^ 8 - (135 / 2 : ℝ) * t₂ * x ^ 4 + 3 * t₂ ^ 2) /
            (4 * x ^ 2 * ((3 / 4 : ℝ) * x ^ 4 + t₂) ^ 2) from funext fun t₂ ↦ by
          simp only [V₃Rat_apply, redTheta₃_apply]]
      exact ContinuousAt.div (by fun_prop) (by fun_prop)
        (by simpa only [redTheta₃_apply] using hden0)
    exact hrat.tendsto
  have hval : V₃Rat 0 x = besselPotential 3 x := by
    rw [V₃Rat_apply, redTheta₃_apply, besselPotential_apply]; field_simp [hx.ne']; ring
  rwa [hval] at hlim

theorem V₃_limit_inf {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t₂ ↦ V₃ t₂ x) atTop (𝓝 (besselPotential 1 x)) := by
  have hev : (fun t₂ ↦ V₃ t₂ x) =ᶠ[atTop] fun t₂ ↦
      ((315 / 16 : ℝ) * x ^ 8 * t₂⁻¹ ^ 2 - (135 / 2 : ℝ) * x ^ 4 * t₂⁻¹ + 3) /
        (4 * x ^ 2 * ((3 / 4 : ℝ) * x ^ 4 * t₂⁻¹ + 1) ^ 2) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t₂ ht₂ ↦ ?_⟩
    dsimp only
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le zero_lt_one ht₂
    have hθ : theta₃ t₂ x ≠ 0 := by
      rw [theta₃_ne_zero_iff t₂ hx, redTheta₃_apply]; positivity
    rw [V₃_eq t₂ hx hθ, V₃Rat_apply, redTheta₃_apply]
    field_simp [ht₂_pos.ne']
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto
      (fun t₂ : ℝ ↦ (315 / 16 : ℝ) * x ^ 8 * t₂⁻¹ ^ 2 - (135 / 2 : ℝ) * x ^ 4 * t₂⁻¹ + 3)
      atTop (𝓝 3) := by
    simpa using (((tendsto_const_nhds.mul (hinv.pow 2)).sub
      (tendsto_const_nhds.mul hinv)).add tendsto_const_nhds)
  have hden : Tendsto
      (fun t₂ : ℝ ↦ 4 * x ^ 2 * ((3 / 4 : ℝ) * x ^ 4 * t₂⁻¹ + 1) ^ 2)
      atTop (𝓝 (4 * x ^ 2)) := by
    simpa using (tendsto_const_nhds (x := 4 * x ^ 2)).mul
      ((((tendsto_const_nhds (x := (3 / 4 : ℝ) * x ^ 4)).mul hinv).add
        (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
  have hdiv := hnum.div hden (by positivity [hx.ne'])
  rw [show (3 / (4 * x ^ 2) : ℝ) = besselPotential 1 x by rw [besselPotential_apply]; ring] at hdiv
  exact hdiv

/-! ### 3. Theta-Function Recursion (`main.tex` L607) and Case-1 Discrepancy at `k = 1` -/

/-- **Case-1 printed-formula discrepancy for `main.tex` L607**: at `k = 1`, the printed formula
`θ'₂ θ₀ - θ₂ θ'₀ = (2·1 - 1) θ₁²` is false (`t₁ = 0, x = 1` gives `2 ≠ 1`). -/
theorem theta_recursion_one_literal_false :
    ¬ (∀ (t₁ x : ℝ), 0 < x →
      deriv (theta₂ t₁) x * theta₀ x - theta₂ t₁ x * deriv theta₀ x =
        ((2 * (1 : ℕ) - 1 : ℕ) : ℝ) * (theta₁ x) ^ 2) := by
  intro h
  have h1 := h 0 1 zero_lt_one
  rw [(hasDerivAt_theta₂ 0 1).deriv, (hasDerivAt_theta₀ 1).deriv] at h1
  simp only [theta₀_apply, theta₁_apply, Real.sqrt_one] at h1
  norm_num at h1

/-- Sharp repair of `main.tex` L607 at `k = 1`: `θ'₂ θ₀ - θ₂ θ'₀ = 2 θ₁²`. -/
theorem theta_recursion_one (t₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (theta₂ t₁) x * theta₀ x - theta₂ t₁ x * deriv theta₀ x = 2 * (theta₁ x) ^ 2 := by
  rw [(hasDerivAt_theta₂ t₁ x).deriv, (hasDerivAt_theta₀ x).deriv, theta₀_apply, theta₁_apply,
    Real.sq_sqrt hx.le]
  ring

/-- `main.tex` L607 at `k = 2` (`t₁ = 0`): `θ'₃ θ₁ - θ₃ θ'₁ = 3 θ₂(0)²`. -/
theorem theta_recursion_two (t₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (theta₃ t₂) x * theta₁ x - theta₃ t₂ x * deriv theta₁ x = 3 * (theta₂ 0 x) ^ 2 := by
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [(hasDerivAt_theta₃ t₂ hx).deriv, (hasDerivAt_theta₁ hx).deriv, theta₁_apply,
    theta₃_eq_redTheta₃, redTheta₃_apply, theta₂_apply]
  field_simp [hs0]
  rw [Real.sq_sqrt hx.le]
  ring

/-- `main.tex` L607 at `k = 3` (`t₁ = 0`): `θ'₄ θ₂(0) - θ₄ θ'₂(0) = 5 θ₃²`. -/
theorem theta_recursion_three (t₂ t₃ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (theta₄ t₂ t₃) x * theta₂ 0 x - theta₄ t₂ t₃ x * deriv (theta₂ 0) x =
      5 * (theta₃ t₂ x) ^ 2 := by
  rw [(hasDerivAt_theta₄ t₂ t₃ x).deriv, (hasDerivAt_theta₂ 0 x).deriv, theta₂_apply,
    theta₄_apply, theta₃_apply, mul_pow, Real.sq_sqrt hx.le]
  ring

/-- `main.tex` L607 at `k = 4` (`t₂ = 0`): `θ'₅ θ₃(0) - θ₅ θ'₃(0) = 7 θ₄(0)²`. -/
theorem theta_recursion_four (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (theta₅ t₃ t₄) x * theta₃ 0 x - theta₅ t₃ t₄ x * deriv (theta₃ 0) x =
      7 * (theta₄ 0 t₃ x) ^ 2 := by
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [(hasDerivAt_theta₅ t₃ t₄ hx).deriv, (hasDerivAt_theta₃ 0 hx).deriv, theta₃_eq_redTheta₃,
    theta₅_eq_redTheta₅, redTheta₃_apply, redTheta₅_apply, theta₄_apply]
  field_simp [hs0]
  rw [Real.sq_sqrt hx.le]
  ring

/-- `main.tex` L607 at `k = 5`: `θ'₆ θ₄(0) - θ₆ θ'₄(0) = 9 θ₅²`. -/
theorem theta_recursion_five (t₃ t₄ t₅ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (theta₆ t₃ t₄ t₅) x * theta₄ 0 t₃ x - theta₆ t₃ t₄ t₅ x * deriv (theta₄ 0 t₃) x =
      9 * (theta₅ t₃ t₄ x) ^ 2 := by
  rw [(hasDerivAt_theta₆ t₃ t₄ t₅ x).deriv, (hasDerivAt_theta₄ 0 t₃ x).deriv, theta₄_apply,
    theta₆_apply, theta₅_apply, mul_pow, Real.sq_sqrt hx.le]
  ring

/-! ### 4. Zero-Modes and Darboux Potential Steps `k = 0..5` -/

private theorem schrodingerOp_thetaPotential_div {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hgx : g x ≠ 0) (hx : x ≠ 0) :
    ODE.schrodingerOp (thetaPotential g) (fun t ↦ f t / g t) x =
      (-deriv (deriv f) x * g x + 2 * deriv f x * deriv g x -
        f x * deriv (deriv g) x - f x * g x / (4 * x ^ 2)) / g x ^ 2 := by
  have hd_f : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by simp)).hasDerivAt
  have hd_g : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by simp)).hasDerivAt
  have hdd_f : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hdd_g : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hev : deriv (fun t ↦ f t / g t) =ᶠ[𝓝 x]
      fun t ↦ (deriv f t * g t - f t * deriv g t) / g t ^ 2 := by
    have hf_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
      (hf.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
    have hg_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t :=
      (hg.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
    filter_upwards [hf_ev, hg_ev, hg.continuousAt.eventually_ne hgx] with t hft hgt hnt
    exact (hft.hasDerivAt.div hgt.hasDerivAt hnt).deriv
  have hnum : HasDerivAt (fun t ↦ deriv f t * g t - f t * deriv g t)
      ((deriv (deriv f) x * g x + deriv f x * deriv g x) -
        (deriv f x * deriv g x + f x * deriv (deriv g) x)) x :=
    (hdd_f.mul hd_g).sub (hd_f.mul hdd_g)
  have hden : HasDerivAt (fun t ↦ g t ^ 2) (2 * g x * deriv g x) x := by
    simpa [mul_assoc] using (hd_g.fun_pow 2).congr_deriv (by ring)
  have hdd : deriv (deriv (fun t ↦ f t / g t)) x =
      (((deriv (deriv f) x * g x - f x * deriv (deriv g) x) * g x ^ 2) -
        (deriv f x * g x - f x * deriv g x) * (2 * g x * deriv g x)) / (g x ^ 2) ^ 2 := by
    rw [hev.deriv_eq, (hnum.fun_div hden (pow_ne_zero 2 hgx)).deriv]
    ring
  rw [ODE.schrodingerOp_apply, thetaPotential_apply, ODE.deriv_deriv_log_abs hg hgx, hdd]
  field_simp [hx, hgx]; ring

/-- Zero-mode equation for `V₀` via `θ₁ / θ₀` (`k = 0`). -/
theorem schrodingerOp_V₀_zeroMode {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp V₀ (fun t ↦ theta₁ t / theta₀ t) x = 0 := by
  have hf : ContDiffAt ℝ 2 theta₁ x := (contDiffAt_theta₁ hx).of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 theta₀ x := contDiff_theta₀.contDiffAt.of_le (by norm_num)
  rw [V₀_def, schrodingerOp_thetaPotential_div hf hg (by simp) hx.ne',
    (hasDerivAt_theta₁ hx).deriv, (hasDerivAt_deriv_theta₁ hx).deriv,
    (hasDerivAt_theta₀ x).deriv, show deriv (deriv theta₀) x = 0 from by
      have : deriv theta₀ = fun _ ↦ 0 := funext fun s ↦ (hasDerivAt_theta₀ s).deriv
      rw [this, deriv_const]]
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  simp only [theta₀_apply, theta₁_apply]
  field_simp [hx.ne', hs0]
  rw [Real.sq_sqrt hx.le]; ring

/-- Zero-mode equation for `V₁` via `θ₂(t₁) / θ₁` (`k = 1`). -/
theorem schrodingerOp_V₁_zeroMode (t₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp V₁ (fun t ↦ theta₂ t₁ t / theta₁ t) x = 0 := by
  have hf : ContDiffAt ℝ 2 (theta₂ t₁) x := (contDiff_theta₂ t₁).contDiffAt.of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 theta₁ x := (contDiffAt_theta₁ hx).of_le (by norm_num)
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [V₁_def, schrodingerOp_thetaPotential_div hf hg (by simp [hs0]) hx.ne',
    (hasDerivAt_theta₂ t₁ x).deriv, (hasDerivAt_deriv_theta₂ t₁ x).deriv,
    (hasDerivAt_theta₁ hx).deriv, (hasDerivAt_deriv_theta₁ hx).deriv]
  simp only [theta₁_apply, theta₂_apply]
  field_simp [hx.ne', hs0]
  rw [Real.sq_sqrt hx.le]; ring

/-- Zero-mode equation for `V₂(0)` via `θ₃(t₂) / θ₂(0)` (`k = 2`). -/
theorem schrodingerOp_V₂_zeroMode (t₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp (V₂ 0) (fun t ↦ theta₃ t₂ t / theta₂ 0 t) x = 0 := by
  have hf : ContDiffAt ℝ 2 (theta₃ t₂) x := (contDiffAt_theta₃ t₂ hx).of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 (theta₂ 0) x := (contDiff_theta₂ 0).contDiffAt.of_le (by norm_num)
  have hθ₂ : theta₂ 0 x ≠ 0 := by simp only [theta₂_apply]; positivity [hx.ne']
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [V₂_def, schrodingerOp_thetaPotential_div hf hg hθ₂ hx.ne',
    (hasDerivAt_theta₃ t₂ hx).deriv, (hasDerivAt_deriv_theta₃ t₂ hx).deriv,
    (hasDerivAt_theta₂ 0 x).deriv, (hasDerivAt_deriv_theta₂ 0 x).deriv]
  simp only [theta₂_apply, theta₃_apply, redTheta₃_apply]
  field_simp [hx.ne', hs0]
  rw [Real.sq_sqrt hx.le]; ring

/-- Zero-mode equation for `V₃(t₂)` via `θ₄(t₂, t₃) / θ₃(t₂)` (`k = 3`). -/
theorem schrodingerOp_V₃_zeroMode (t₂ t₃ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₃ t₂ x ≠ 0) :
    ODE.schrodingerOp (V₃ t₂) (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) x = 0 := by
  have hf : ContDiffAt ℝ 2 (theta₄ t₂ t₃) x :=
    (contDiff_theta₄ t₂ t₃).contDiffAt.of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 (theta₃ t₂) x := (contDiffAt_theta₃ t₂ hx).of_le (by norm_num)
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  rw [V₃_def, schrodingerOp_thetaPotential_div hf hg hθ hx.ne',
    (hasDerivAt_theta₄ t₂ t₃ x).deriv, (hasDerivAt_deriv_theta₄ t₂ t₃ x).deriv,
    (hasDerivAt_theta₃ t₂ hx).deriv, (hasDerivAt_deriv_theta₃ t₂ hx).deriv]
  simp only [theta₃_apply, theta₄_apply, redTheta₃_apply]
  field_simp [hx.ne', hs0, hP]
  rw [Real.sq_sqrt hx.le]; ring

/-- Zero-mode equation for `V₄(0, t₃)` via `θ₅(t₃, t₄) / θ₄(0, t₃)` (`k = 4`). -/
theorem schrodingerOp_V₄_zeroMode (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x)
    (hθ : theta₄ 0 t₃ x ≠ 0) :
    ODE.schrodingerOp (V₄ 0 t₃) (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) x = 0 := by
  have hf : ContDiffAt ℝ 2 (theta₅ t₃ t₄) x := (contDiffAt_theta₅ t₃ t₄ hx).of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 (theta₄ 0 t₃) x :=
    (contDiff_theta₄ 0 t₃).contDiffAt.of_le (by norm_num)
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [V₄_def, schrodingerOp_thetaPotential_div hf hg hθ hx.ne',
    (hasDerivAt_theta₅ t₃ t₄ hx).deriv, (hasDerivAt_deriv_theta₅ t₃ t₄ hx).deriv,
    (hasDerivAt_theta₄ 0 t₃ x).deriv, (hasDerivAt_deriv_theta₄ 0 t₃ x).deriv]
  simp only [theta₄_apply, theta₅_apply, redTheta₅_apply]
  field_simp [hx.ne', hs0]
  rw [Real.sq_sqrt hx.le]; ring

/-- Zero-mode equation for `V₅(t₃, t₄)` via `θ₆(t₃, t₄, t₅) / θ₅(t₃, t₄)` (`k = 5`). -/
theorem schrodingerOp_V₅_zeroMode (t₃ t₄ t₅ : ℝ) {x : ℝ} (hx : 0 < x)
    (hθ : theta₅ t₃ t₄ x ≠ 0) :
    ODE.schrodingerOp (V₅ t₃ t₄) (fun t ↦ theta₆ t₃ t₄ t₅ t / theta₅ t₃ t₄ t) x = 0 := by
  have hf : ContDiffAt ℝ 2 (theta₆ t₃ t₄ t₅) x :=
    (contDiff_theta₆ t₃ t₄ t₅).contDiffAt.of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 (theta₅ t₃ t₄) x := (contDiffAt_theta₅ t₃ t₄ hx).of_le (by norm_num)
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hP : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ
  rw [V₅_def, schrodingerOp_thetaPotential_div hf hg hθ hx.ne',
    (hasDerivAt_theta₆ t₃ t₄ t₅ x).deriv, (hasDerivAt_deriv_theta₆ t₃ t₄ t₅ x).deriv,
    (hasDerivAt_theta₅ t₃ t₄ hx).deriv, (hasDerivAt_deriv_theta₅ t₃ t₄ hx).deriv]
  simp only [theta₅_apply, theta₆_apply, redTheta₅_apply]
  field_simp [hx.ne', hs0, hP]
  rw [Real.sq_sqrt hx.le]; ring

theorem darbouxPotential_V₀ {x : ℝ} (hx : 0 < x) :
    ODE.darbouxPotential V₀ (fun t ↦ theta₁ t / theta₀ t) x = V₁ x := by
  rw [V₀_def, V₁_apply]
  exact darbouxPotential_thetaPotential (contDiff_theta₀.contDiffAt.of_le (by norm_num))
    ((contDiffAt_theta₁ hx).of_le (by norm_num)) (by simp)
    (by simp [(Real.sqrt_pos.mpr hx).ne'])

theorem darbouxPotential_V₁ (t₁ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₂ t₁ x ≠ 0) :
    ODE.darbouxPotential V₁ (fun t ↦ theta₂ t₁ t / theta₁ t) x = V₂ t₁ x := by
  rw [V₁_def, V₂_apply]
  exact darbouxPotential_thetaPotential ((contDiffAt_theta₁ hx).of_le (by norm_num))
    ((contDiff_theta₂ t₁).contDiffAt.of_le (by norm_num))
    (by simp [(Real.sqrt_pos.mpr hx).ne']) hθ

theorem darbouxPotential_V₂ (t₂ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₃ t₂ x ≠ 0) :
    ODE.darbouxPotential (V₂ 0) (fun t ↦ theta₃ t₂ t / theta₂ 0 t) x = V₃ t₂ x := by
  rw [V₂_def, V₃_apply]
  exact darbouxPotential_thetaPotential ((contDiff_theta₂ 0).contDiffAt.of_le (by norm_num))
    ((contDiffAt_theta₃ t₂ hx).of_le (by norm_num))
    (by simp only [theta₂_apply]; positivity [hx.ne']) hθ

theorem darbouxPotential_V₃ (t₂ t₃ : ℝ) {x : ℝ} (hx : 0 < x)
    (hθ₃ : theta₃ t₂ x ≠ 0) (hθ₄ : theta₄ t₂ t₃ x ≠ 0) :
    ODE.darbouxPotential (V₃ t₂) (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) x = V₄ t₂ t₃ x := by
  rw [V₃_def, V₄_apply]
  exact darbouxPotential_thetaPotential ((contDiffAt_theta₃ t₂ hx).of_le (by norm_num))
    ((contDiff_theta₄ t₂ t₃).contDiffAt.of_le (by norm_num)) hθ₃ hθ₄

theorem darbouxPotential_V₄ (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x)
    (hθ₄ : theta₄ 0 t₃ x ≠ 0) (hθ₅ : theta₅ t₃ t₄ x ≠ 0) :
    ODE.darbouxPotential (V₄ 0 t₃) (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) x =
      V₅ t₃ t₄ x := by
  rw [V₄_def, V₅_apply]
  exact darbouxPotential_thetaPotential ((contDiff_theta₄ 0 t₃).contDiffAt.of_le (by norm_num))
    ((contDiffAt_theta₅ t₃ t₄ hx).of_le (by norm_num)) hθ₄ hθ₅

theorem darbouxPotential_V₅ (t₃ t₄ t₅ : ℝ) {x : ℝ} (hx : 0 < x)
    (hθ₅ : theta₅ t₃ t₄ x ≠ 0) (hθ₆ : theta₆ t₃ t₄ t₅ x ≠ 0) :
    ODE.darbouxPotential (V₅ t₃ t₄) (fun t ↦ theta₆ t₃ t₄ t₅ t / theta₅ t₃ t₄ t) x =
      V₆ t₃ t₄ t₅ x := by
  rw [V₅_def, V₆_apply]
  exact darbouxPotential_thetaPotential ((contDiffAt_theta₅ t₃ t₄ hx).of_le (by norm_num))
    ((contDiff_theta₆ t₃ t₄ t₅).contDiffAt.of_le (by norm_num)) hθ₅ hθ₆

end Papers.arxiv_2107_00688
