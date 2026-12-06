module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman A. Gillani, Rehana Rahim, Khalid
   Saifullah, "The non-Kerr black hole with acceleration", arXiv:2106.02095 (v1),
   https://arxiv.org/abs/2106.02095, DOI: https://doi.org/10.1140/epjc/s10052-021-09641-4.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Accelerating Non-Kerr Black Hole Spacetime Definitions

Core metric functions, coordinate matrix representations, limiting reductions, smooth
Lorentzian metric realization on the regular exterior Boyer--Lindquist domain, and
intended-domain non-vacuity for the charged and uncharged accelerating non-Kerr black hole
spacetimes.

## Main declarations

* `Papers.arxiv_2106_02095.conformalFactor`, `Papers.arxiv_2106_02095.rhoSq`,
  `Papers.arxiv_2106_02095.polarMetricPoly`, `Papers.arxiv_2106_02095.radialMetricPoly`,
  `Papers.arxiv_2106_02095.deformFn`: auxiliary spacetime functions ($\Omega$, $\rho^2$,
  $P$, $Q$, $h$).
* `Papers.arxiv_2106_02095.metricMatrix`, `Papers.arxiv_2106_02095.unchargedMetricMatrix`:
  coordinate metric tensors for the charged and uncharged accelerating non-Kerr black holes.
* `Papers.arxiv_2106_02095.chargedNonKerr23aMatrix`,
  `Papers.arxiv_2106_02095.accChargedMatrix`, `Papers.arxiv_2106_02095.kerrNewmanMatrix`,
  `Papers.arxiv_2106_02095.kerrMatrix`: reference spacetimes and specialization theorems.
* `Papers.arxiv_2106_02095.exteriorDomain`,
  `Papers.arxiv_2106_02095.chargedAccNonKerrMetric`,
  `Papers.arxiv_2106_02095.isLorentzianMetric_chargedAccNonKerr`,
  `Papers.arxiv_2106_02095.exteriorDomain_nonempty_standard`: smooth Lorentzian
  `(3, 1)` metric realization and non-vacuity on standard black-hole parameters.

## Source correspondence

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Eqs. (`2.3a`), (`h`), (`2.1a`), (`ab`)--(`2.2a`): reference non-Kerr, accelerating, and
    Kerr--Newman metrics (`chargedNonKerr23aMatrix`, `accChargedMatrix`, `kerrNewmanMatrix`,
    `kerrMatrix`).
  - Sec. 2.1, Eq. (`2.1`): charged accelerating non-Kerr metric (`metricMatrix`,
    `chargedAccNonKerrMetric`, `isLorentzianMetric_chargedAccNonKerr`).
  - Sec. 2.2, Eqs. (`2.5`)--(`2.7`): uncharged specialization `q = 0` (`unchargedMetricMatrix`,
    `metricMatrix_charge_zero`).

## Formalization Notes

* Setting $\alpha = 0$ in Eq. (`2.1`) recovers the $g_{tt}$, $g_{rr}$, $g_{\theta\theta}$, and
  $g_{t\phi}$ components of Eq. (`2.3a`) (`metricMatrix_accel_zero_eq_23a_off_phi_phi`), but
  disagrees on $g_{\phi\phi}$ whenever $a, \varepsilon, M, r, \sin\theta$ are nonzero
  (`metricMatrix_accel_zero_ne_23a_phi_phi`).
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace Papers.arxiv_2106_02095

/-! ### 1. Auxiliary Metric Functions -/

/-- The conformal acceleration factor $\Omega(r,\theta) = 1 - \alpha r \cos\theta$. -/
def conformalFactor (α r θ : ℝ) : ℝ :=
  1 - α * r * Real.cos θ

theorem conformalFactor_def (α r θ : ℝ) :
    conformalFactor α r θ = 1 - α * r * Real.cos θ := by rfl

@[simp]
theorem conformalFactor_zero (r θ : ℝ) : conformalFactor 0 r θ = 1 := by
  simp [conformalFactor]

/-- The Boyer--Lindquist radial-angular factor $\rho^2(r,\theta) = r^2 + a^2 \cos^2\theta$. -/
def rhoSq (a r θ : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * Real.cos θ ^ 2

theorem rhoSq_def (a r θ : ℝ) : rhoSq a r θ = r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by rfl

theorem rhoSq_nonneg (a r θ : ℝ) : 0 ≤ rhoSq a r θ := by
  rw [rhoSq_def]
  positivity

theorem rhoSq_pos_of_ne_zero {a r θ : ℝ} (hr : r ≠ 0) : 0 < rhoSq a r θ := by
  rw [rhoSq_def]
  have h1 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have h2 : 0 ≤ a ^ 2 * Real.cos θ ^ 2 := by positivity
  linarith

/-- The polar polynomial $P(\theta) = 1 - 2\alpha M\cos\theta + \alpha^2(a^2+q^2)\cos^2\theta$. -/
def polarMetricPoly (M a q α θ : ℝ) : ℝ :=
  1 - 2 * α * M * Real.cos θ + α ^ 2 * (a ^ 2 + q ^ 2) * Real.cos θ ^ 2

theorem polarMetricPoly_def (M a q α θ : ℝ) :
    polarMetricPoly M a q α θ =
      1 - 2 * α * M * Real.cos θ + α ^ 2 * (a ^ 2 + q ^ 2) * Real.cos θ ^ 2 := by rfl

@[simp]
theorem polarMetricPoly_accel_zero (M a q θ : ℝ) : polarMetricPoly M a q 0 θ = 1 := by
  simp [polarMetricPoly]

/-- The radial polynomial $Q(r) = (a^2 + q^2 - 2Mr + r^2)(1 - \alpha^2 r^2)$. -/
def radialMetricPoly (M a q α r : ℝ) : ℝ :=
  (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2)

theorem radialMetricPoly_def (M a q α r : ℝ) :
    radialMetricPoly M a q α r =
      (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) := by rfl

@[simp]
theorem radialMetricPoly_accel_zero (M a q r : ℝ) :
    radialMetricPoly M a q 0 r = a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2 := by
  simp [radialMetricPoly]

/-- The Johannsen--Psaltis deformation function $h(r,\theta) = \varepsilon M^3 r / \rho^4$. -/
def deformFn (M a ε r θ : ℝ) : ℝ :=
  ε * M ^ 3 * r / (rhoSq a r θ) ^ 2

theorem deformFn_def (M a ε r θ : ℝ) :
    deformFn M a ε r θ = ε * M ^ 3 * r / (rhoSq a r θ) ^ 2 := by rfl

@[simp]
theorem deformFn_zero (M a r θ : ℝ) : deformFn M a 0 r θ = 0 := by
  simp [deformFn]

/-- The event horizon numerator $Q(r) + a^2 h(r,\theta) \sin^2\theta$. -/
def horizonFn (M a q α ε r θ : ℝ) : ℝ :=
  radialMetricPoly M a q α r + a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2

theorem horizonFn_def (M a q α ε r θ : ℝ) :
    horizonFn M a q α ε r θ =
      radialMetricPoly M a q α r + a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 := by rfl

@[simp]
theorem horizonFn_deform_zero (M a q α r θ : ℝ) :
    horizonFn M a q α 0 r θ = radialMetricPoly M a q α r := by
  simp [horizonFn]

/-- The infinite redshift numerator $Q(r) - a^2 P(\theta) \sin^2\theta$. -/
def redshiftFn (M a q α r θ : ℝ) : ℝ :=
  radialMetricPoly M a q α r - a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2

theorem redshiftFn_def (M a q α r θ : ℝ) :
    redshiftFn M a q α r θ =
      radialMetricPoly M a q α r - a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 := by rfl

/-! ### 2. Coordinate Metric Tensors and Limiting Cases -/

/-- Coordinate metric tensor $g_{\mu\nu}$ for the charged accelerating non-Kerr spacetime of
Eq. (`2.1`) in Boyer--Lindquist coordinates `(0 ↦ t, 1 ↦ r, 2 ↦ θ, 3 ↦ φ)`. -/
def metricMatrix (M a q α ε r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Ω := conformalFactor α r θ
  let ρ2 := rhoSq a r θ
  let P := polarMetricPoly M a q α θ
  let Q := radialMetricPoly M a q α r
  let h := deformFn M a ε r θ
  let s2 := Real.sin θ ^ 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(Q / ρ2 - a ^ 2 * P * s2 / ρ2) * (1 + h) / Ω ^ 2
    | 0, 3 => -a * s2 * (P * (r ^ 2 + a ^ 2) - Q) * (1 + h) / (ρ2 * Ω ^ 2)
    | 3, 0 => -a * s2 * (P * (r ^ 2 + a ^ 2) - Q) * (1 + h) / (ρ2 * Ω ^ 2)
    | 1, 1 => ρ2 * (1 + h) / (Ω ^ 2 * (Q + a ^ 2 * h * s2))
    | 2, 2 => ρ2 / (Ω ^ 2 * P)
    | 3, 3 => s2 * (P * (r ^ 2 + a ^ 2) ^ 2 / ρ2 - Q * a ^ 2 * s2 * (1 + h) / ρ2) / Ω ^ 2
    | _, _ => 0

theorem metricMatrix_symm (M a q α ε r θ : ℝ) :
    (metricMatrix M a q α ε r θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem metricMatrix_tt (M a q α ε r θ : ℝ) :
    metricMatrix M a q α ε r θ 0 0 =
      -(radialMetricPoly M a q α r / rhoSq a r θ -
        a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 / rhoSq a r θ) *
        (1 + deformFn M a ε r θ) / conformalFactor α r θ ^ 2 := by rfl

@[simp]
theorem metricMatrix_tphi (M a q α ε r θ : ℝ) :
    metricMatrix M a q α ε r θ 0 3 =
      -a * Real.sin θ ^ 2 *
        (polarMetricPoly M a q α θ * (r ^ 2 + a ^ 2) - radialMetricPoly M a q α r) *
        (1 + deformFn M a ε r θ) / (rhoSq a r θ * conformalFactor α r θ ^ 2) := by rfl

@[simp]
theorem metricMatrix_phit (M a q α ε r θ : ℝ) :
    metricMatrix M a q α ε r θ 3 0 =
      -a * Real.sin θ ^ 2 *
        (polarMetricPoly M a q α θ * (r ^ 2 + a ^ 2) - radialMetricPoly M a q α r) *
        (1 + deformFn M a ε r θ) / (rhoSq a r θ * conformalFactor α r θ ^ 2) := by rfl

@[simp]
theorem metricMatrix_rr (M a q α ε r θ : ℝ) :
    metricMatrix M a q α ε r θ 1 1 =
      rhoSq a r θ * (1 + deformFn M a ε r θ) /
        (conformalFactor α r θ ^ 2 *
          (radialMetricPoly M a q α r +
            a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2)) := by rfl

@[simp]
theorem metricMatrix_thetatheta (M a q α ε r θ : ℝ) :
    metricMatrix M a q α ε r θ 2 2 =
      rhoSq a r θ / (conformalFactor α r θ ^ 2 * polarMetricPoly M a q α θ) := by rfl

@[simp]
theorem metricMatrix_phiphi (M a q α ε r θ : ℝ) :
    metricMatrix M a q α ε r θ 3 3 =
      Real.sin θ ^ 2 *
        (polarMetricPoly M a q α θ * (r ^ 2 + a ^ 2) ^ 2 / rhoSq a r θ -
          radialMetricPoly M a q α r * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε r θ) /
            rhoSq a r θ) /
        conformalFactor α r θ ^ 2 := by rfl

@[simp] theorem metricMatrix_01 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 0 1 = 0 := by rfl
@[simp] theorem metricMatrix_02 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 0 2 = 0 := by rfl
@[simp] theorem metricMatrix_10 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 1 0 = 0 := by rfl
@[simp] theorem metricMatrix_12 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 1 2 = 0 := by rfl
@[simp] theorem metricMatrix_13 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 1 3 = 0 := by rfl
@[simp] theorem metricMatrix_20 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 2 0 = 0 := by rfl
@[simp] theorem metricMatrix_21 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 2 1 = 0 := by rfl
@[simp] theorem metricMatrix_23 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 2 3 = 0 := by rfl
@[simp] theorem metricMatrix_31 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 3 1 = 0 := by rfl
@[simp] theorem metricMatrix_32 (M a q α ε r θ : ℝ) : metricMatrix M a q α ε r θ 3 2 = 0 := by rfl

/-- Coordinate metric tensor for the uncharged accelerating non-Kerr spacetime of Eq. (`2.5`),
using the uncharged polynomials `P` and `Q` of Eqs. (`2.5a`)--(`2.7`). -/
def unchargedMetricMatrix (M a α ε r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Ω := conformalFactor α r θ
  let ρ2 := rhoSq a r θ
  let P := 1 - 2 * α * M * Real.cos θ + α ^ 2 * a ^ 2 * Real.cos θ ^ 2
  let Q := (a ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2)
  let h := deformFn M a ε r θ
  let s2 := Real.sin θ ^ 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(Q / ρ2 - a ^ 2 * P * s2 / ρ2) * (1 + h) / Ω ^ 2
    | 0, 3 => -a * s2 * (P * (r ^ 2 + a ^ 2) - Q) * (1 + h) / (ρ2 * Ω ^ 2)
    | 3, 0 => -a * s2 * (P * (r ^ 2 + a ^ 2) - Q) * (1 + h) / (ρ2 * Ω ^ 2)
    | 1, 1 => ρ2 * (1 + h) / (Ω ^ 2 * (Q + a ^ 2 * h * s2))
    | 2, 2 => ρ2 / (Ω ^ 2 * P)
    | 3, 3 => s2 * (P * (r ^ 2 + a ^ 2) ^ 2 / ρ2 - Q * a ^ 2 * s2 * (1 + h) / ρ2) / Ω ^ 2
    | _, _ => 0

/-- Putting `q = 0` in the charged metric (`2.1`) yields the uncharged metric (`2.5`). -/
theorem metricMatrix_charge_zero (M a α ε r θ : ℝ) :
    metricMatrix M a 0 α ε r θ = unchargedMetricMatrix M a α ε r θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metricMatrix, unchargedMetricMatrix, polarMetricPoly, radialMetricPoly]

/-- The charged accelerating black hole metric of Eq. (`2.1a`) ($\varepsilon = 0$). -/
def accChargedMatrix (M a q α r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Ω := conformalFactor α r θ
  let ρ2 := rhoSq a r θ
  let P := polarMetricPoly M a q α θ
  let Q := radialMetricPoly M a q α r
  let s2 := Real.sin θ ^ 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(Q / ρ2 - a ^ 2 * P * s2 / ρ2) / Ω ^ 2
    | 0, 3 => -a * s2 * (P * (r ^ 2 + a ^ 2) - Q) / (ρ2 * Ω ^ 2)
    | 3, 0 => -a * s2 * (P * (r ^ 2 + a ^ 2) - Q) / (ρ2 * Ω ^ 2)
    | 1, 1 => ρ2 / (Ω ^ 2 * Q)
    | 2, 2 => ρ2 / (Ω ^ 2 * P)
    | 3, 3 => s2 * (P * (r ^ 2 + a ^ 2) ^ 2 / ρ2 - Q * a ^ 2 * s2 / ρ2) / Ω ^ 2
    | _, _ => 0

/-- Setting the deformation parameter $\varepsilon = 0$ in Eq. (`2.1`) recovers the charged
accelerating black hole metric of Eq. (`2.1a`). -/
theorem metricMatrix_deform_zero (M a q α r θ : ℝ) :
    metricMatrix M a q α 0 r θ = accChargedMatrix M a q α r θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricMatrix, accChargedMatrix]

/-- The charged non-Kerr black hole metric of Eq. (`2.3a`) with $\Delta = r^2 - 2Mr + a^2 + q^2$. -/
def chargedNonKerr23aMatrix (M a q ε r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ2 := rhoSq a r θ
  let Δ := r ^ 2 - 2 * M * r + a ^ 2 + q ^ 2
  let h := deformFn M a ε r θ
  let s2 := Real.sin θ ^ 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(1 + h) * (1 - (2 * M * r - q ^ 2) / ρ2)
    | 0, 3 => -a * (2 * M * r - q ^ 2) * s2 * (1 + h) / ρ2
    | 3, 0 => -a * (2 * M * r - q ^ 2) * s2 * (1 + h) / ρ2
    | 1, 1 => ρ2 * (1 + h) / (Δ + a ^ 2 * s2 * h)
    | 2, 2 => ρ2
    | 3, 3 =>
        s2 * (r ^ 2 + a ^ 2 + a ^ 2 * (2 * M * r - q ^ 2) * s2 / ρ2) +
          h * (a ^ 2 * s2 ^ 2 * (ρ2 + 2 * M * r - q ^ 2) / ρ2)
    | _, _ => 0

/-- Setting $\alpha = 0$ in Eq. (`2.1`) agrees with Eq. (`2.3a`) on all components except
$g_{\phi\phi}$ whenever $\rho^2 \ne 0$. -/
theorem metricMatrix_accel_zero_eq_23a_off_phi_phi (M a q ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) {i j : Fin 4} (hij : ¬(i = 3 ∧ j = 3)) :
    metricMatrix M a q 0 ε r θ i j = chargedNonKerr23aMatrix M a q ε r θ i j := by
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
  have h00 : metricMatrix M a q 0 ε r θ 0 0 = chargedNonKerr23aMatrix M a q ε r θ 0 0 := by
    simp only [metricMatrix_tt, conformalFactor_zero, radialMetricPoly_accel_zero,
      polarMetricPoly_accel_zero, one_pow, div_one, chargedNonKerr23aMatrix, Matrix.of_apply]
    rw [rhoSq_def] at hρ ⊢; rw [hcos] at hρ ⊢; field_simp [hρ]; ring
  have h03 : metricMatrix M a q 0 ε r θ 0 3 = chargedNonKerr23aMatrix M a q ε r θ 0 3 := by
    simp only [metricMatrix_tphi, conformalFactor_zero, radialMetricPoly_accel_zero,
      polarMetricPoly_accel_zero, one_pow, one_mul, chargedNonKerr23aMatrix,
      Matrix.of_apply]
    ring
  have h11 : metricMatrix M a q 0 ε r θ 1 1 = chargedNonKerr23aMatrix M a q ε r θ 1 1 := by
    simp only [metricMatrix_rr, conformalFactor_zero, radialMetricPoly_accel_zero,
      one_pow, one_mul, chargedNonKerr23aMatrix, Matrix.of_apply]
    congr 1; ring
  have h22 : metricMatrix M a q 0 ε r θ 2 2 = chargedNonKerr23aMatrix M a q ε r θ 2 2 := by
    simp only [metricMatrix_thetatheta, conformalFactor_zero, polarMetricPoly_accel_zero,
      one_pow, mul_one, div_one, chargedNonKerr23aMatrix, Matrix.of_apply]
  have h30 : metricMatrix M a q 0 ε r θ 3 0 = chargedNonKerr23aMatrix M a q ε r θ 3 0 := by
    simp only [metricMatrix_phit, conformalFactor_zero, radialMetricPoly_accel_zero,
      polarMetricPoly_accel_zero, one_pow, one_mul, chargedNonKerr23aMatrix,
      Matrix.of_apply]
    ring
  fin_cases i <;> fin_cases j
  · exact h00
  · rfl
  · rfl
  · exact h03
  · rfl
  · exact h11
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h22
  · rfl
  · exact h30
  · rfl
  · rfl
  · exfalso; exact hij ⟨rfl, rfl⟩

/-- Exact discrepancy in $g_{\phi\phi}$ between Eq. (`2.1`) at $\alpha = 0$ and Eq. (`2.3a`). -/
theorem metricMatrix_accel_zero_phi_phi_sub_23a (M a q ε r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    metricMatrix M a q 0 ε r θ 3 3 - chargedNonKerr23aMatrix M a q ε r θ 3 3 =
      -(deformFn M a ε r θ * a ^ 2 * Real.sin θ ^ 4 *
        (2 * r ^ 2 + a ^ 2 * (1 + Real.cos θ ^ 2)) / rhoSq a r θ) := by
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
  simp only [metricMatrix_phiphi, conformalFactor_zero, radialMetricPoly_accel_zero,
    polarMetricPoly_accel_zero, one_mul, one_pow, div_one]
  simp only [chargedNonKerr23aMatrix, Matrix.of_apply]
  rw [rhoSq_def] at hρ ⊢
  rw [hcos] at hρ ⊢
  field_simp [hρ]
  ring

/-- For nonzero $a, \varepsilon, M, r, \sin\theta$, putting $\alpha = 0$ in Eq. (`2.1`) does NOT
equal Eq. (`2.3a`) at the $(3,3)$ component. -/
theorem metricMatrix_accel_zero_ne_23a_phi_phi {M a q ε r θ : ℝ}
    (hM : M ≠ 0) (ha : a ≠ 0) (hε : ε ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    metricMatrix M a q 0 ε r θ 3 3 ≠ chargedNonKerr23aMatrix M a q ε r θ 3 3 := by
  have hρ : rhoSq a r θ ≠ 0 := (rhoSq_pos_of_ne_zero hr).ne'
  rw [← sub_ne_zero, metricMatrix_accel_zero_phi_phi_sub_23a M a q ε r θ hρ]
  have hh : deformFn M a ε r θ ≠ 0 := by
    rw [deformFn_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hε (pow_ne_zero 3 hM)) hr) (pow_ne_zero 2 hρ)
  have hsum : 2 * r ^ 2 + a ^ 2 * (1 + Real.cos θ ^ 2) ≠ 0 := by
    have hr2 : 0 < 2 * r ^ 2 := by positivity
    have ha2 : 0 ≤ a ^ 2 * (1 + Real.cos θ ^ 2) := by positivity
    linarith
  exact neg_ne_zero.mpr <| div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hh (pow_ne_zero 2 ha)) (pow_ne_zero 4 hs)) hsum)
    hρ

/-- The standard Kerr--Newman metric in Boyer--Lindquist coordinates. -/
def kerrNewmanMatrix (M a q r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  chargedNonKerr23aMatrix M a q 0 r θ

/-- The standard Kerr metric in Boyer--Lindquist coordinates. -/
def kerrMatrix (M a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  kerrNewmanMatrix M a 0 r θ

/-- Setting $\alpha = 0$ and $\varepsilon = 0$ in Eq. (`2.1`) recovers the Kerr--Newman metric
whenever $\rho^2 \ne 0$. -/
theorem metricMatrix_accel_zero_deform_zero (M a q r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    metricMatrix M a q 0 0 r θ = kerrNewmanMatrix M a q r θ := by
  ext i j
  by_cases hij : i = 3 ∧ j = 3
  · rcases hij with ⟨rfl, rfl⟩
    have hsub := metricMatrix_accel_zero_phi_phi_sub_23a M a q 0 r θ hρ
    simp only [deformFn_zero, zero_mul, zero_div, neg_zero] at hsub
    exact sub_eq_zero.mp hsub
  · exact metricMatrix_accel_zero_eq_23a_off_phi_phi M a q 0 r θ hρ hij

/-- Setting $\alpha = 0$, $q = 0$, and $\varepsilon = 0$ in Eq. (`2.1`) recovers the Kerr metric
whenever $\rho^2 \ne 0$. -/
theorem metricMatrix_accel_zero_charge_zero_deform_zero (M a r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    metricMatrix M a 0 0 0 r θ = kerrMatrix M a r θ :=
  metricMatrix_accel_zero_deform_zero M a 0 r θ hρ

/-! ### 3. Smooth Exterior Domain and Lorentzian Metric Realization -/

/-- The regular exterior Boyer--Lindquist open domain `U ⊆ Fin 4 → ℝ` where coordinates
`(t, r, θ, φ)` avoid the axis, conformal infinity, curvature singularity `1 + h = 0`, horizon
`Q + a² h sin² θ = 0`, and preserve Lorentzian `(3, 1)` signature. -/
def exteriorDomain (M a q α ε : ℝ) : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ |
    conformalFactor α (x 1) (x 2) ≠ 0 ∧
    0 < rhoSq a (x 1) (x 2) ∧
    Real.sin (x 2) ≠ 0 ∧
    0 < polarMetricPoly M a q α (x 2) ∧
    0 < 1 + deformFn M a ε (x 1) (x 2) ∧
    0 < radialMetricPoly M a q α (x 1) +
      a ^ 2 * deformFn M a ε (x 1) (x 2) * Real.sin (x 2) ^ 2 ∧
    0 < metricMatrix M a q α ε (x 1) (x 2) 3 3 ∧
    metricMatrix M a q α ε (x 1) (x 2) 0 0 * metricMatrix M a q α ε (x 1) (x 2) 3 3 -
      metricMatrix M a q α ε (x 1) (x 2) 0 3 ^ 2 < 0}
  is_open' := by
    have hc_r : Continuous (fun x : Fin 4 → ℝ ↦ x 1) := continuous_apply 1
    have hc_th : Continuous (fun x : Fin 4 → ℝ ↦ x 2) := continuous_apply 2
    have hc_Om : Continuous (fun x : Fin 4 → ℝ ↦ conformalFactor α (x 1) (x 2)) := by
      simp only [conformalFactor_def]; fun_prop
    have hc_rho : Continuous (fun x : Fin 4 → ℝ ↦ rhoSq a (x 1) (x 2)) := by
      simp only [rhoSq_def]; fun_prop
    have hc_sin : Continuous (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) :=
      Real.continuous_sin.comp hc_th
    have hc_P : Continuous (fun x : Fin 4 → ℝ ↦ polarMetricPoly M a q α (x 2)) := by
      simp only [polarMetricPoly_def]; fun_prop
    have hc_Q : Continuous (fun x : Fin 4 → ℝ ↦ radialMetricPoly M a q α (x 1)) := by
      simp only [radialMetricPoly_def]; fun_prop
    have hc_h : ContinuousOn (fun x : Fin 4 → ℝ ↦ deformFn M a ε (x 1) (x 2))
        {x | 0 < rhoSq a (x 1) (x 2)} := by
      intro x hx
      simp only [deformFn_def]
      exact ((continuous_const.mul hc_r).continuousAt.div
        (hc_rho.continuousAt.pow 2) (pow_ne_zero 2 hx.ne')).continuousWithinAt
    have ho1 : IsOpen {x : Fin 4 → ℝ | conformalFactor α (x 1) (x 2) ≠ 0} :=
      isOpen_ne.preimage hc_Om
    have ho2 : IsOpen {x : Fin 4 → ℝ | 0 < rhoSq a (x 1) (x 2)} :=
      isOpen_lt continuous_const hc_rho
    have ho3 : IsOpen {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0} :=
      isOpen_ne.preimage hc_sin
    have ho4 : IsOpen {x : Fin 4 → ℝ | 0 < polarMetricPoly M a q α (x 2)} :=
      isOpen_lt continuous_const hc_P
    have ho12 : IsOpen {x : Fin 4 → ℝ |
        conformalFactor α (x 1) (x 2) ≠ 0 ∧ 0 < rhoSq a (x 1) (x 2)} := ho1.inter ho2
    have ho_base : IsOpen {x : Fin 4 → ℝ |
        conformalFactor α (x 1) (x 2) ≠ 0 ∧ 0 < rhoSq a (x 1) (x 2) ∧
        Real.sin (x 2) ≠ 0 ∧ 0 < polarMetricPoly M a q α (x 2)} := by
      convert ho12.inter (ho3.inter ho4) using 1
      ext x
      simp [and_assoc]
    have hcont_1ph : ContinuousOn (fun x : Fin 4 → ℝ ↦ 1 + deformFn M a ε (x 1) (x 2))
        {x | 0 < rhoSq a (x 1) (x 2)} :=
      continuousOn_const.add hc_h
    have hcont_Qah : ContinuousOn (fun x : Fin 4 → ℝ ↦
        radialMetricPoly M a q α (x 1) +
          a ^ 2 * deformFn M a ε (x 1) (x 2) * Real.sin (x 2) ^ 2)
        {x | 0 < rhoSq a (x 1) (x 2)} :=
      hc_Q.continuousOn.add ((continuousOn_const.mul hc_h).mul (hc_sin.pow 2).continuousOn)
    have hcont_g00 : ContinuousOn (fun x : Fin 4 → ℝ ↦ metricMatrix M a q α ε (x 1) (x 2) 0 0)
        {x : Fin 4 → ℝ |
          conformalFactor α (x 1) (x 2) ≠ 0 ∧ 0 < rhoSq a (x 1) (x 2)} := by
      intro x hx
      simp only [metricMatrix_tt]
      have hOm2 : conformalFactor α (x 1) (x 2) ^ 2 ≠ 0 := pow_ne_zero 2 hx.1
      have hρ0 : rhoSq a (x 1) (x 2) ≠ 0 := hx.2.ne'
      have hh' : ContinuousWithinAt (fun y : Fin 4 → ℝ ↦ deformFn M a ε (y 1) (y 2))
          {y | conformalFactor α (y 1) (y 2) ≠ 0 ∧ 0 < rhoSq a (y 1) (y 2)} x :=
        (hc_h x hx.2).mono fun _ hy ↦ hy.2
      exact (((((hc_Q.continuousWithinAt.div hc_rho.continuousWithinAt hρ0).sub
        (((continuousWithinAt_const.mul hc_P.continuousWithinAt).mul
          (hc_sin.pow 2).continuousWithinAt).div hc_rho.continuousWithinAt hρ0)).neg).mul
        (continuousWithinAt_const.add hh')).div (hc_Om.continuousWithinAt.pow 2) hOm2)
    have hcont_g03 : ContinuousOn (fun x : Fin 4 → ℝ ↦ metricMatrix M a q α ε (x 1) (x 2) 0 3)
        {x : Fin 4 → ℝ |
          conformalFactor α (x 1) (x 2) ≠ 0 ∧ 0 < rhoSq a (x 1) (x 2)} := by
      intro x hx
      simp only [metricMatrix_tphi]
      have hden : rhoSq a (x 1) (x 2) * conformalFactor α (x 1) (x 2) ^ 2 ≠ 0 :=
        mul_ne_zero hx.2.ne' (pow_ne_zero 2 hx.1)
      have hh' : ContinuousWithinAt (fun y : Fin 4 → ℝ ↦ deformFn M a ε (y 1) (y 2))
          {y | conformalFactor α (y 1) (y 2) ≠ 0 ∧ 0 < rhoSq a (y 1) (y 2)} x :=
        (hc_h x hx.2).mono fun _ hy ↦ hy.2
      exact ((((continuousWithinAt_const.mul (hc_sin.pow 2).continuousWithinAt).mul
        ((hc_P.continuousWithinAt.mul ((hc_r.pow 2).continuousWithinAt.add
          continuousWithinAt_const)).sub hc_Q.continuousWithinAt)).mul
        (continuousWithinAt_const.add hh')).div
        (hc_rho.continuousWithinAt.mul (hc_Om.continuousWithinAt.pow 2)) hden)
    have hcont_g33 : ContinuousOn (fun x : Fin 4 → ℝ ↦ metricMatrix M a q α ε (x 1) (x 2) 3 3)
        {x : Fin 4 → ℝ |
          conformalFactor α (x 1) (x 2) ≠ 0 ∧ 0 < rhoSq a (x 1) (x 2)} := by
      intro x hx
      simp only [metricMatrix_phiphi]
      have hOm2 : conformalFactor α (x 1) (x 2) ^ 2 ≠ 0 := pow_ne_zero 2 hx.1
      have hρ0 : rhoSq a (x 1) (x 2) ≠ 0 := hx.2.ne'
      have hh' : ContinuousWithinAt (fun y : Fin 4 → ℝ ↦ deformFn M a ε (y 1) (y 2))
          {y | conformalFactor α (y 1) (y 2) ≠ 0 ∧ 0 < rhoSq a (y 1) (y 2)} x :=
        (hc_h x hx.2).mono fun _ hy ↦ hy.2
      exact ((((hc_sin.pow 2).continuousWithinAt).mul
        (((hc_P.continuousWithinAt.mul (((hc_r.pow 2).continuousWithinAt.add
          continuousWithinAt_const).pow 2)).div hc_rho.continuousWithinAt hρ0).sub
          ((((hc_Q.continuousWithinAt.mul continuousWithinAt_const).mul
            (hc_sin.pow 2).continuousWithinAt).mul
            (continuousWithinAt_const.add hh')).div hc_rho.continuousWithinAt hρ0))).div
        (hc_Om.continuousWithinAt.pow 2) hOm2)
    have ho_s5 : IsOpen ({x : Fin 4 → ℝ | 0 < rhoSq a (x 1) (x 2)} ∩
        (fun x ↦ 1 + deformFn M a ε (x 1) (x 2)) ⁻¹' Set.Ioi 0) :=
      hcont_1ph.isOpen_inter_preimage ho2 isOpen_Ioi
    have ho_s6 : IsOpen ({x : Fin 4 → ℝ | 0 < rhoSq a (x 1) (x 2)} ∩
        (fun x ↦ radialMetricPoly M a q α (x 1) +
          a ^ 2 * deformFn M a ε (x 1) (x 2) * Real.sin (x 2) ^ 2) ⁻¹' Set.Ioi 0) :=
      hcont_Qah.isOpen_inter_preimage ho2 isOpen_Ioi
    have ho_s7 : IsOpen ({x : Fin 4 → ℝ | conformalFactor α (x 1) (x 2) ≠ 0 ∧
        0 < rhoSq a (x 1) (x 2)} ∩
        (fun x ↦ metricMatrix M a q α ε (x 1) (x 2) 3 3) ⁻¹' Set.Ioi 0) :=
      hcont_g33.isOpen_inter_preimage ho12 isOpen_Ioi
    have hcont_det2 : ContinuousOn (fun x : Fin 4 → ℝ ↦
        metricMatrix M a q α ε (x 1) (x 2) 0 0 * metricMatrix M a q α ε (x 1) (x 2) 3 3 -
          metricMatrix M a q α ε (x 1) (x 2) 0 3 ^ 2)
        {x : Fin 4 → ℝ |
          conformalFactor α (x 1) (x 2) ≠ 0 ∧ 0 < rhoSq a (x 1) (x 2)} :=
      (hcont_g00.mul hcont_g33).sub (hcont_g03.pow 2)
    have ho_s8 : IsOpen ({x : Fin 4 → ℝ | conformalFactor α (x 1) (x 2) ≠ 0 ∧
        0 < rhoSq a (x 1) (x 2)} ∩
        (fun x ↦ metricMatrix M a q α ε (x 1) (x 2) 0 0 *
          metricMatrix M a q α ε (x 1) (x 2) 3 3 -
          metricMatrix M a q α ε (x 1) (x 2) 0 3 ^ 2) ⁻¹' Set.Iio 0) :=
      hcont_det2.isOpen_inter_preimage ho12 isOpen_Iio
    have heq : {x : Fin 4 → ℝ |
        conformalFactor α (x 1) (x 2) ≠ 0 ∧
        0 < rhoSq a (x 1) (x 2) ∧
        Real.sin (x 2) ≠ 0 ∧
        0 < polarMetricPoly M a q α (x 2) ∧
        0 < 1 + deformFn M a ε (x 1) (x 2) ∧
        0 < radialMetricPoly M a q α (x 1) +
          a ^ 2 * deformFn M a ε (x 1) (x 2) * Real.sin (x 2) ^ 2 ∧
        0 < metricMatrix M a q α ε (x 1) (x 2) 3 3 ∧
        metricMatrix M a q α ε (x 1) (x 2) 0 0 * metricMatrix M a q α ε (x 1) (x 2) 3 3 -
          metricMatrix M a q α ε (x 1) (x 2) 0 3 ^ 2 < 0} =
        ({x : Fin 4 → ℝ |
          conformalFactor α (x 1) (x 2) ≠ 0 ∧ 0 < rhoSq a (x 1) (x 2) ∧
          Real.sin (x 2) ≠ 0 ∧ 0 < polarMetricPoly M a q α (x 2)} ∩
        ({x : Fin 4 → ℝ | 0 < rhoSq a (x 1) (x 2)} ∩
          (fun x ↦ 1 + deformFn M a ε (x 1) (x 2)) ⁻¹' Set.Ioi 0) ∩
        ({x : Fin 4 → ℝ | 0 < rhoSq a (x 1) (x 2)} ∩
          (fun x ↦ radialMetricPoly M a q α (x 1) +
            a ^ 2 * deformFn M a ε (x 1) (x 2) * Real.sin (x 2) ^ 2) ⁻¹' Set.Ioi 0) ∩
        ({x : Fin 4 → ℝ | conformalFactor α (x 1) (x 2) ≠ 0 ∧
          0 < rhoSq a (x 1) (x 2)} ∩
          (fun x ↦ metricMatrix M a q α ε (x 1) (x 2) 3 3) ⁻¹' Set.Ioi 0) ∩
        ({x : Fin 4 → ℝ | conformalFactor α (x 1) (x 2) ≠ 0 ∧
          0 < rhoSq a (x 1) (x 2)} ∩
          (fun x ↦ metricMatrix M a q α ε (x 1) (x 2) 0 0 *
            metricMatrix M a q α ε (x 1) (x 2) 3 3 -
            metricMatrix M a q α ε (x 1) (x 2) 0 3 ^ 2) ⁻¹' Set.Iio 0)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio,
        Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact (((ho_base.inter ho_s5).inter ho_s6).inter ho_s7).inter ho_s8

@[simp]
theorem mem_exteriorDomain_iff {M a q α ε : ℝ} {x : Fin 4 → ℝ} :
    x ∈ exteriorDomain M a q α ε ↔
      conformalFactor α (x 1) (x 2) ≠ 0 ∧
      0 < rhoSq a (x 1) (x 2) ∧
      Real.sin (x 2) ≠ 0 ∧
      0 < polarMetricPoly M a q α (x 2) ∧
      0 < 1 + deformFn M a ε (x 1) (x 2) ∧
      0 < radialMetricPoly M a q α (x 1) +
        a ^ 2 * deformFn M a ε (x 1) (x 2) * Real.sin (x 2) ^ 2 ∧
      0 < metricMatrix M a q α ε (x 1) (x 2) 3 3 ∧
      metricMatrix M a q α ε (x 1) (x 2) 0 0 * metricMatrix M a q α ε (x 1) (x 2) 3 3 -
        metricMatrix M a q α ε (x 1) (x 2) 0 3 ^ 2 < 0 := Iff.rfl

private def matrixBilinCLM (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (A i j) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j))

@[simp]
private theorem matrixBilinCLM_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    matrixBilinCLM A u v = ∑ i : Fin 4, ∑ j : Fin 4, A i j * u i * v j := by
  simp [matrixBilinCLM, mul_assoc]

private theorem isSymm_matrixBilinCLM {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm) :
    (matrixBilinCLM A).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, matrixBilinCLM_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  rw [hij]
  ring

private def coordTangentEquiv {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x : U) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
    (NormedSpace.fromTangentSpace (x : Fin 4 → ℝ))

private lemma coordTangentEquiv_apply {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    coordTangentEquiv x v =
      NormedSpace.fromTangentSpace (x : Fin 4 → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) := rfl

private def chargedMetricBilinAt (M a q α ε : ℝ) (x : exteriorDomain M a q α ε) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ :=
  (coordTangentEquiv x).symm.arrowCongr
    ((coordTangentEquiv x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2)))

private lemma chargedMetricBilinAt_apply (M a q α ε : ℝ) (x : exteriorDomain M a q α ε)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    chargedMetricBilinAt M a q α ε x u v =
      matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2))
        (coordTangentEquiv x u) (coordTangentEquiv x v) := rfl

private lemma extChartAt_opens_eq_coe (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x y : U) :
    extChartAt 𝓘(ℝ, Fin 4 → ℝ) x y = (y : Fin 4 → ℝ) := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_def]

private lemma mem_baseSet_trivializationAt_opens (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x₀ y : U) :
    y ∈ (trivializationAt (Fin 4 → ℝ)
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : U → Type _) x₀).baseSet := by
  simp [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

private lemma trivializationAt_symm_opens_eq (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x₀ y : U) (u : Fin 4 → ℝ) :
    NormedSpace.fromTangentSpace (y : Fin 4 → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) y
        ((trivializationAt (Fin 4 → ℝ)
          (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : U → Type _) x₀).symm y u)) = u := by
  have hy₀ : y ∈ (chartAt (Fin 4 → ℝ) x₀).source := by
    simp [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  have hsymm : (trivializationAt (Fin 4 → ℝ)
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : U → Type _) x₀).symm y u =
      (trivializationAt (Fin 4 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : U → Type _) x₀).symmL ℝ y u :=
    (Trivialization.symmL_apply _ (mem_baseSet_trivializationAt_opens U x₀ y) u).symm
  rw [hsymm, TangentBundle.symmL_trivializationAt_eq_core hy₀,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  change ((tangentBundleCore 𝓘(ℝ, Fin 4 → ℝ) U).coordChange (achart (Fin 4 → ℝ) x₀)
    (achart (Fin 4 → ℝ) y) y) u = u
  have htc : tangentCoordChange 𝓘(ℝ, Fin 4 → ℝ) x₀ y y =
      ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
    rw [tangentCoordChange_def]
    have heq : (extChartAt 𝓘(ℝ, Fin 4 → ℝ) y ∘ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm) =ᶠ[
        nhds (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ y)] id := by
      have hU : (U : Set (Fin 4 → ℝ)) ∈ nhds (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ y) := by
        rw [extChartAt_opens_eq_coe]; exact U.isOpen.mem_nhds y.2
      filter_upwards [hU] with z _
      have hzt : z ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).target := by
        rwa [TopologicalSpace.Opens.extChartAt_opens_target]
      have hcoe : ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).symm z : Fin 4 → ℝ) = z := by
        rw [TopologicalSpace.Opens.coe_extChartAt_symm_apply U x₀ hzt]; simp
      rw [Function.comp_apply, extChartAt_opens_eq_coe, hcoe, id_eq]
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, heq.fderiv_eq, fderiv_id]
  rw [tangentBundleCore_coordChange_achart, ← tangentCoordChange_def, htc,
    ContinuousLinearMap.id_apply]

private lemma contDiffOn_metricMatrix_entry (M a q α ε : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ metricMatrix M a q α ε (x 1) (x 2) i j)
      (exteriorDomain M a q α ε : Set (Fin 4 → ℝ)) := by
  have hc_r : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
  have hc_th : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff
  have hc_sin : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) :=
    Real.contDiff_sin.comp hc_th
  have hc_cos : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.cos (x 2)) :=
    Real.contDiff_cos.comp hc_th
  have hc_Om : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ conformalFactor α (x 1) (x 2)) := by
    simp only [conformalFactor_def]
    exact contDiff_const.sub ((contDiff_const.mul hc_r).mul hc_cos)
  have hc_rho : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ rhoSq a (x 1) (x 2)) := by
    simp only [rhoSq_def]
    exact (hc_r.pow 2).add (contDiff_const.mul (hc_cos.pow 2))
  have hc_P : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ polarMetricPoly M a q α (x 2)) := by
    simp only [polarMetricPoly_def]
    exact (contDiff_const.sub (contDiff_const.mul hc_cos)).add (contDiff_const.mul (hc_cos.pow 2))
  have hc_Q : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ radialMetricPoly M a q α (x 1)) := by
    simp only [radialMetricPoly_def]
    exact ((contDiff_const.sub (contDiff_const.mul hc_r)).add (hc_r.pow 2)).mul
      (contDiff_const.sub (contDiff_const.mul (hc_r.pow 2)))
  have hc_h : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ deformFn M a ε (x 1) (x 2))
      (exteriorDomain M a q α ε : Set (Fin 4 → ℝ)) := by
    simp only [deformFn_def]
    exact (contDiff_const.mul hc_r).contDiffOn.div (hc_rho.pow 2).contDiffOn
      fun x hx ↦ pow_ne_zero 2 ((mem_exteriorDomain_iff.mp hx).2.1).ne'
  have hOm2 : ∀ x ∈ (exteriorDomain M a q α ε : Set (Fin 4 → ℝ)),
      conformalFactor α (x 1) (x 2) ^ 2 ≠ 0 := fun x hx ↦
    pow_ne_zero 2 (mem_exteriorDomain_iff.mp hx).1
  have hρ0 : ∀ x ∈ (exteriorDomain M a q α ε : Set (Fin 4 → ℝ)),
      rhoSq a (x 1) (x 2) ≠ 0 := fun x hx ↦
    (mem_exteriorDomain_iff.mp hx).2.1.ne'
  have hc_r2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1 ^ 2 + a ^ 2) :=
    (hc_r.pow 2).add contDiff_const
  have hc_s2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2) ^ 2) :=
    hc_sin.pow 2
  have hc_tphi : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦
      -a * Real.sin (x 2) ^ 2 * (polarMetricPoly M a q α (x 2) * (x 1 ^ 2 + a ^ 2) -
        radialMetricPoly M a q α (x 1)) * (1 + deformFn M a ε (x 1) (x 2)) /
        (rhoSq a (x 1) (x 2) * conformalFactor α (x 1) (x 2) ^ 2))
      (exteriorDomain M a q α ε : Set (Fin 4 → ℝ)) :=
    ((((contDiff_const.mul hc_s2).contDiffOn.mul
      ((hc_P.mul hc_r2).sub hc_Q).contDiffOn).mul (contDiffOn_const.add hc_h)).div
      (hc_rho.mul (hc_Om.pow 2)).contDiffOn
      (fun x hx ↦ mul_ne_zero (hρ0 x hx) (hOm2 x hx)))
  fin_cases i <;> fin_cases j <;> simp only [metricMatrix, Matrix.of_apply]
  · exact ((((hc_Q.contDiffOn.div hc_rho.contDiffOn hρ0).sub
      (((contDiff_const.mul hc_P).mul hc_s2).contDiffOn.div
        hc_rho.contDiffOn hρ0)).neg).mul (contDiffOn_const.add hc_h)).div
      (hc_Om.pow 2).contDiffOn hOm2
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hc_tphi
  · exact contDiffOn_const
  · exact (hc_rho.contDiffOn.mul (contDiffOn_const.add hc_h)).div
      ((hc_Om.pow 2).contDiffOn.mul (hc_Q.contDiffOn.add
        ((contDiffOn_const.mul hc_h).mul hc_s2.contDiffOn)))
      fun x hx ↦ mul_ne_zero (hOm2 x hx) (mem_exteriorDomain_iff.mp hx).2.2.2.2.2.1.ne'
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hc_rho.contDiffOn.div ((hc_Om.pow 2).contDiffOn.mul hc_P.contDiffOn)
      fun x hx ↦ mul_ne_zero (hOm2 x hx) (mem_exteriorDomain_iff.mp hx).2.2.2.1.ne'
  · exact contDiffOn_const
  · exact hc_tphi
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (hc_s2.contDiffOn.mul
      (((hc_P.mul (hc_r2.pow 2)).contDiffOn.div hc_rho.contDiffOn hρ0).sub
        ((((hc_Q.mul contDiff_const).mul hc_s2).contDiffOn.mul
          (contDiffOn_const.add hc_h)).div hc_rho.contDiffOn hρ0))).div
      (hc_Om.pow 2).contDiffOn hOm2

private lemma contDiffOn_matrixBilinCLM (M a q α ε : ℝ) :
    ContDiffOn ℝ ∞
      (fun x : Fin 4 → ℝ ↦ matrixBilinCLM (metricMatrix M a q α ε (x 1) (x 2)))
      (exteriorDomain M a q α ε : Set (Fin 4 → ℝ)) := by
  change ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ ∑ i : Fin 4, ∑ j : Fin 4,
    (metricMatrix M a q α ε (x 1) (x 2) i j) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)))
    (exteriorDomain M a q α ε : Set (Fin 4 → ℝ))
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_metricMatrix_entry M a q α ε i j).smul contDiffOn_const

private lemma contMDiff_chargedMetricBilinAt (M a q α ε : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
      (fun x : exteriorDomain M a q α ε ↦
        TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) x
          (chargedMetricBilinAt M a q α ε x)) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  simp only [hom_trivializationAt_apply]
  have heq : (fun y : exteriorDomain M a q α ε ↦
      ContinuousLinearMap.inCoordinates (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
        ((Fin 4 → ℝ) →L[ℝ] ℝ) (fun z : exteriorDomain M a q α ε ↦
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ)
        x₀ y x₀ y (chargedMetricBilinAt M a q α ε y)) =
      fun y : exteriorDomain M a q α ε ↦
        matrixBilinCLM (metricMatrix M a q α ε (y.1 1) (y.1 2)) := by
    funext y; ext u v
    have hy₀ := mem_baseSet_trivializationAt_opens (exteriorDomain M a q α ε) x₀ y
    rw [inCoordinates_apply_eq₂ hy₀ hy₀ (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rw [chargedMetricBilinAt_apply, coordTangentEquiv_apply, coordTangentEquiv_apply,
      trivializationAt_symm_opens_eq, trivializationAt_symm_opens_eq]
  rw [heq]
  have hcomp : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ)
      𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) ∞
      (fun p : Fin 4 → ℝ ↦ matrixBilinCLM (metricMatrix M a q α ε (p 1) (p 2)))
      (x₀ : Fin 4 → ℝ) :=
    ((contDiffOn_matrixBilinCLM M a q α ε).contDiffAt
      ((exteriorDomain M a q α ε).isOpen.mem_nhds x₀.2)).contMDiffAt
  exact hcomp.comp x₀ (contMDiff_subtype_val x₀)

private lemma matrixBilin_quadForm_eq (M a q α ε : ℝ) (x : exteriorDomain M a q α ε)
    (v : Fin 4 → ℝ) :
    (matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2))).toBilinForm.toQuadraticMap v =
      let g := metricMatrix M a q α ε (x.1 1) (x.1 2)
      g 0 0 * v 0 ^ 2 + 2 * g 0 3 * v 0 * v 3 + g 3 3 * v 3 ^ 2 +
        g 1 1 * v 1 ^ 2 + g 2 2 * v 2 ^ 2 := by
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    matrixBilinCLM_apply, Fin.sum_univ_four]
  have h03 : metricMatrix M a q α ε (x.1 1) (x.1 2) 3 0 =
      metricMatrix M a q α ε (x.1 1) (x.1 2) 0 3 := rfl
  simp only [metricMatrix_01, metricMatrix_02, metricMatrix_10, metricMatrix_12,
    metricMatrix_13, metricMatrix_20, metricMatrix_21, metricMatrix_23,
    metricMatrix_31, metricMatrix_32, zero_mul, add_zero, zero_add, h03]
  ring

private def quad31 : QuadraticForm ℝ (((ℝ × ℝ) × ℝ) × ℝ) :=
  (((QuadraticMap.sq (R := ℝ)).prod (QuadraticMap.sq (R := ℝ))).prod
    (QuadraticMap.sq (R := ℝ))).prod (-(QuadraticMap.sq (R := ℝ)))

private lemma quad31_apply (p : ((ℝ × ℝ) × ℝ) × ℝ) :
    quad31 p = p.1.1.1 ^ 2 + p.1.1.2 ^ 2 + p.1.2 ^ 2 - p.2 ^ 2 := by
  simp only [quad31, QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply]
  ring

private lemma exterior_g11_pos {M a q α ε : ℝ} {x : exteriorDomain M a q α ε} :
    0 < metricMatrix M a q α ε (x.1 1) (x.1 2) 1 1 := by
  have hx := mem_exteriorDomain_iff.mp x.2
  simp only [metricMatrix_rr]
  exact div_pos (mul_pos hx.2.1 hx.2.2.2.2.1)
    (mul_pos (sq_pos_of_ne_zero hx.1) hx.2.2.2.2.2.1)

private lemma exterior_g22_pos {M a q α ε : ℝ} {x : exteriorDomain M a q α ε} :
    0 < metricMatrix M a q α ε (x.1 1) (x.1 2) 2 2 := by
  have hx := mem_exteriorDomain_iff.mp x.2
  simp only [metricMatrix_thetatheta]
  exact div_pos hx.2.1 (mul_pos (sq_pos_of_ne_zero hx.1) hx.2.2.2.1)

private def diagLorentzIsometry (M a q α ε : ℝ) (x : exteriorDomain M a q α ε) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
  let g := metricMatrix M a q α ε (x.1 1) (x.1 2)
  let c0 := Real.sqrt ((g 0 3 ^ 2 - g 0 0 * g 3 3) / g 3 3)
  let c1 := Real.sqrt (g 1 1)
  let c2 := Real.sqrt (g 2 2)
  let c3 := Real.sqrt (g 3 3)
  let b := g 0 3 / g 3 3
  { toFun := fun v ↦ (((c1 * v 1, c2 * v 2), c3 * (v 3 + b * v 0)), c0 * v 0)
    invFun := fun p ↦ ![p.2 / c0, p.1.1.1 / c1, p.1.1.2 / c2, p.1.2 / c3 - b * (p.2 / c0)]
    map_add' := fun u v ↦ by
      ext <;> simp [mul_add]
      ring
    map_smul' := fun r v ↦ by
      ext <;> simp <;> ring
    left_inv := fun v ↦ by
      have hx := mem_exteriorDomain_iff.mp x.2
      have hg33 : 0 < g 3 3 := hx.2.2.2.2.2.2.1
      have hdet : 0 < (g 0 3 ^ 2 - g 0 0 * g 3 3) / g 3 3 :=
        div_pos (by linarith [hx.2.2.2.2.2.2.2]) hg33
      have hc0 : c0 ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
      have hc1 : c1 ≠ 0 := (Real.sqrt_pos.mpr exterior_g11_pos).ne'
      have hc2 : c2 ≠ 0 := (Real.sqrt_pos.mpr exterior_g22_pos).ne'
      have hc3 : c3 ≠ 0 := (Real.sqrt_pos.mpr hg33).ne'
      ext i
      fin_cases i
      · change c0 * v 0 / c0 = v 0; field_simp [hc0]
      · change c1 * v 1 / c1 = v 1; field_simp [hc1]
      · change c2 * v 2 / c2 = v 2; field_simp [hc2]
      · change c3 * (v 3 + b * v 0) / c3 - b * (c0 * v 0 / c0) = v 3
        field_simp [hc0, hc3]; ring
    right_inv := fun p ↦ by
      have hx := mem_exteriorDomain_iff.mp x.2
      have hg33 : 0 < g 3 3 := hx.2.2.2.2.2.2.1
      have hdet : 0 < (g 0 3 ^ 2 - g 0 0 * g 3 3) / g 3 3 :=
        div_pos (by linarith [hx.2.2.2.2.2.2.2]) hg33
      have hc0 : c0 ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
      have hc1 : c1 ≠ 0 := (Real.sqrt_pos.mpr exterior_g11_pos).ne'
      have hc2 : c2 ≠ 0 := (Real.sqrt_pos.mpr exterior_g22_pos).ne'
      have hc3 : c3 ≠ 0 := (Real.sqrt_pos.mpr hg33).ne'
      rcases p with ⟨⟨⟨p1, p2⟩, p3⟩, p0⟩
      ext <;> dsimp
      · field_simp [hc1]
      · field_simp [hc2]
      · field_simp [hc0, hc3]; ring
      · field_simp [hc0] }

private lemma diagLorentzIsometry_map (M a q α ε : ℝ) (x : exteriorDomain M a q α ε)
    (v : Fin 4 → ℝ) :
    quad31 (diagLorentzIsometry M a q α ε x v) =
      (matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2))).toBilinForm.toQuadraticMap v := by
  have hx := mem_exteriorDomain_iff.mp x.2
  set g := metricMatrix M a q α ε (x.1 1) (x.1 2)
  have hg33 : 0 < g 3 3 := hx.2.2.2.2.2.2.1
  have hdet : 0 ≤ (g 0 3 ^ 2 - g 0 0 * g 3 3) / g 3 3 :=
    (div_pos (by linarith [hx.2.2.2.2.2.2.2]) hg33).le
  have hg11 : 0 ≤ g 1 1 := (exterior_g11_pos).le
  have hg22 : 0 ≤ g 2 2 := (exterior_g22_pos).le
  have hg33' : metricMatrix M a q α ε (x.1 1) (x.1 2) 3 3 ≠ 0 := hg33.ne'
  rw [quad31_apply, matrixBilin_quadForm_eq]
  dsimp [diagLorentzIsometry, g]
  rw [mul_pow, Real.sq_sqrt hg11, mul_pow, Real.sq_sqrt hg22, mul_pow, Real.sq_sqrt hg33.le,
    mul_pow, Real.sq_sqrt hdet]
  field_simp [hg33']
  ring

private lemma quad31_sig : sigPos quad31 = 3 ∧ sigNeg quad31 = 1 := by
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd_sq : Qsq.PosDef := fun r hr ↦ by
    change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg_sq : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd_sq).1
  have hrad_sq : Qsq.radical = ⊥ :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd_sq).2
  have hpos_sq : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad_sq)
    rw [hneg_sq, Module.finrank_self] at hsum
    omega
  simp only [quad31, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod,
    sigPos_neg, sigNeg_neg]
  change (sigPos Qsq + sigPos Qsq + sigPos Qsq + sigNeg Qsq = 3) ∧
    (sigNeg Qsq + sigNeg Qsq + sigNeg Qsq + sigPos Qsq = 1)
  rw [hpos_sq, hneg_sq]
  exact ⟨rfl, rfl⟩

/-- The smooth nondegenerate Lorentzian metric of Eq. (`2.1`) on `exteriorDomain M a q α ε`. -/
def chargedAccNonKerrMetric (M a q α ε : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := exteriorDomain M a q α ε) where
  toContMDiffSection := ⟨chargedMetricBilinAt M a q α ε, contMDiff_chargedMetricBilinAt M a q α ε⟩
  symm x := ⟨fun u v ↦
    (isSymm_matrixBilinCLM (metricMatrix_symm M a q α ε (x.1 1) (x.1 2))).eq _ _⟩
  nondegenerate x := by
    have hx := mem_exteriorDomain_iff.mp x.2
    have hsymm := isSymm_matrixBilinCLM (metricMatrix_symm M a q α ε (x.1 1) (x.1 2))
    have hleft : ∀ u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
        (∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x, chargedMetricBilinAt M a q α ε x u v = 0) →
          u = 0 := by
      intro u hu
      apply (coordTangentEquiv x).injective
      rw [map_zero]
      set u' : Fin 4 → ℝ := coordTangentEquiv x u
      have h0 : matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2)) u' ![1, 0, 0, 0] = 0 := by
        simpa [chargedMetricBilinAt_apply] using hu ((coordTangentEquiv x).symm ![1, 0, 0, 0])
      have h1 : matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2)) u' ![0, 1, 0, 0] = 0 := by
        simpa [chargedMetricBilinAt_apply] using hu ((coordTangentEquiv x).symm ![0, 1, 0, 0])
      have h2 : matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2)) u' ![0, 0, 1, 0] = 0 := by
        simpa [chargedMetricBilinAt_apply] using hu ((coordTangentEquiv x).symm ![0, 0, 1, 0])
      have h3 : matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2)) u' ![0, 0, 0, 1] = 0 := by
        simpa [chargedMetricBilinAt_apply] using hu ((coordTangentEquiv x).symm ![0, 0, 0, 1])
      have h03 : metricMatrix M a q α ε (x.1 1) (x.1 2) 3 0 =
          metricMatrix M a q α ε (x.1 1) (x.1 2) 0 3 := rfl
      simp only [matrixBilinCLM_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, zero_mul, add_zero, zero_add,
        metricMatrix_01, metricMatrix_02, metricMatrix_10, metricMatrix_12,
        metricMatrix_13, metricMatrix_20, metricMatrix_21, metricMatrix_23,
        metricMatrix_31, metricMatrix_32, h03] at h0 h1 h2 h3
      have hu1 : u' 1 = 0 := (mul_eq_zero.mp h1).resolve_left exterior_g11_pos.ne'
      have hu2 : u' 2 = 0 := (mul_eq_zero.mp h2).resolve_left exterior_g22_pos.ne'
      have hdet : metricMatrix M a q α ε (x.1 1) (x.1 2) 0 0 *
          metricMatrix M a q α ε (x.1 1) (x.1 2) 3 3 -
          metricMatrix M a q α ε (x.1 1) (x.1 2) 0 3 ^ 2 ≠ 0 := hx.2.2.2.2.2.2.2.ne
      have hu0 : u' 0 = 0 := by
        have hmul : (metricMatrix M a q α ε (x.1 1) (x.1 2) 0 0 *
            metricMatrix M a q α ε (x.1 1) (x.1 2) 3 3 -
            metricMatrix M a q α ε (x.1 1) (x.1 2) 0 3 ^ 2) * u' 0 = 0 := by
          linear_combination metricMatrix M a q α ε (x.1 1) (x.1 2) 3 3 * h0 -
            metricMatrix M a q α ε (x.1 1) (x.1 2) 0 3 * h3
        exact (mul_eq_zero.mp hmul).resolve_left hdet
      have hu3 : u' 3 = 0 := by
        have hmul : (metricMatrix M a q α ε (x.1 1) (x.1 2) 0 0 *
            metricMatrix M a q α ε (x.1 1) (x.1 2) 3 3 -
            metricMatrix M a q α ε (x.1 1) (x.1 2) 0 3 ^ 2) * u' 3 = 0 := by
          linear_combination metricMatrix M a q α ε (x.1 1) (x.1 2) 0 0 * h3 -
            metricMatrix M a q α ε (x.1 1) (x.1 2) 0 3 * h0
        exact (mul_eq_zero.mp hmul).resolve_left hdet
      ext i; fin_cases i <;> assumption
    exact ⟨fun u hu ↦ hleft u hu, fun v hv ↦ hleft v fun u ↦
      hsymm.eq (coordTangentEquiv x u) (coordTangentEquiv x v) ▸ hv u⟩

/-- Evaluation of `chargedAccNonKerrMetric` in the canonical coordinate tangent trivialization. -/
@[simp]
theorem chargedAccNonKerrMetric_apply (M a q α ε : ℝ) (x : exteriorDomain M a q α ε)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    chargedAccNonKerrMetric M a q α ε x u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        metricMatrix M a q α ε (x.1 1) (x.1 2) i j *
          (NormedSpace.fromTangentSpace (x : Fin 4 → ℝ)
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u) i) *
          (NormedSpace.fromTangentSpace (x : Fin 4 → ℝ)
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) j) :=
  matrixBilinCLM_apply _ _ _

/-- The smooth nondegenerate Lorentzian metric of Eq. (`2.5`) on the uncharged exterior domain
`exteriorDomain M a 0 α ε`. -/
def unchargedAccNonKerrMetric (M a α ε : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := exteriorDomain M a 0 α ε) :=
  chargedAccNonKerrMetric M a 0 α ε

/-- `chargedAccNonKerrMetric` has Lorentzian signature `(3, 1)` everywhere on `exteriorDomain`. -/
theorem isLorentzianMetric_chargedAccNonKerr (M a q α ε : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (chargedAccNonKerrMetric M a q α ε) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  let Q := (chargedAccNonKerrMetric M a q α ε x).toBilinForm.toQuadraticMap
  let Q0 := (matrixBilinCLM (metricMatrix M a q α ε (x.1 1) (x.1 2))).toBilinForm.toQuadraticMap
  have he1 : Q.IsometryEquiv Q0 :=
    { toLinearEquiv := (coordTangentEquiv x).toLinearEquiv
      map_app' := fun u ↦ by
        simp only [Q, Q0, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply]
        rfl }
  have he2 : Q0.IsometryEquiv quad31 :=
    { toLinearEquiv := diagLorentzIsometry M a q α ε x
      map_app' := fun v ↦ diagLorentzIsometry_map M a q α ε x v }
  have heq : Q.Equivalent quad31 := ⟨he1.trans he2⟩
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      heq.sigPos_eq, quad31_sig.1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      heq.sigNeg_eq, quad31_sig.2]

/-- `unchargedAccNonKerrMetric` has Lorentzian signature `(3, 1)` everywhere on its exterior
domain. -/
theorem isLorentzianMetric_unchargedAccNonKerr (M a α ε : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (unchargedAccNonKerrMetric M a α ε) :=
  isLorentzianMetric_chargedAccNonKerr M a 0 α ε

/-- Non-vacuity witness: standard charged accelerating non-Kerr parameters `(M = 1, a = 1/2,
q = 1/2, α = 1/100, ε = 1/2)` at equatorial exterior point `(0, 3, π/2, 0)` belong to
`exteriorDomain`. -/
theorem exteriorDomain_nonempty_standard :
    (exteriorDomain 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) : Set (Fin 4 → ℝ)).Nonempty := by
  refine ⟨![0, 3, Real.pi / 2, 0], ?_⟩
  change ![0, 3, Real.pi / 2, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2)
  rw [mem_exteriorDomain_iff]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    conformalFactor, rhoSq, polarMetricPoly, radialMetricPoly, deformFn,
    metricMatrix, Matrix.of_apply]
  norm_num

/-- Non-vacuity witness for the uncharged specialization `q = 0`. -/
theorem exteriorDomain_nonempty_uncharged :
    (exteriorDomain 1 (1 / 2) 0 (1 / 100) (1 / 2) : Set (Fin 4 → ℝ)).Nonempty := by
  refine ⟨![0, 3, Real.pi / 2, 0], ?_⟩
  change ![0, 3, Real.pi / 2, 0] ∈ exteriorDomain 1 (1 / 2) 0 (1 / 100) (1 / 2)
  rw [mem_exteriorDomain_iff]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    conformalFactor, rhoSq, polarMetricPoly, radialMetricPoly, deformFn,
    metricMatrix, Matrix.of_apply]
  norm_num

end Papers.arxiv_2106_02095
