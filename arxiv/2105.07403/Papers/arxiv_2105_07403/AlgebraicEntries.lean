module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Hadjimichael, David I. Ketcheson,
   Lajos Lóczi, "Positivity preservation of implicit discretizations of the advection equation",
   arXiv:2105.07403 (v1), https://arxiv.org/abs/2105.07403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2105_07403.Defs

import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Algebraic Characterization of Matrix Entries for Odd Spatial Grid Sizes

This module formalizes the algebraic rational-function, sparse-polynomial, and linear-recurrence
characterizations of the determinant and first-row entries of the full `θ`-method discretization
matrix `M(2k + 1, θ, ν)` coupled with the second-order periodic centered-difference spatial
discretization for odd spatial grid sizes `m = 2k + 1`, from Yiannis Hadjimichael, David I.
Ketcheson, and Lajos Lóczi, *Positivity preservation of implicit discretizations of the advection
equation* (`arXiv:2105.07403v1`), under standard Lean axioms.

## Main declarations

- **Auxiliary variables and `(0, ∞) ↔ (0, 1)` bijection**: `muParam`, `sqrt_muParam`, `kappaPlus`,
  `kappaMinus`, `kappaPlus_eq_div_four`, `kappaMinus_eq_div_four`, `charPoly_kappa_factor`,
  `kappaPlus_root`, `kappaMinus_root`, `charPoly_kappa_eq_zero_iff`, `yOfMu`, `yParam`,
  `yParam_eq_yOfMu`, `yToCflScale`, `yToCflScale_yOfMu`, `yOfMu_mem_Ioo`, `yParam_mem_Ioo`,
  `strictMonoOn_yToCflScale`, `bijOn_yOfMu`, `bijOn_yToCflScale`, `mu_eq_sq_yToCflScale`,
  `yOfMu_sq_yToCflScale`, `yToCflScale_yParam`, `nu_eq_yToCflScale_mul_inv_theta`,
  `yParam_eq_of_nu_eq`, `mu_mul_yOfMu_sq`, `mu_div_yOfMu_sq`.
- **Determinant and sparse/numerator polynomials**: `detPolyD`, `polyPL`, `polyPjk`, `polyPR`,
  `polyPjk_two_mul_add_one`, `numPolyP`, `numPolyP_eq_of_mem`.
- **Closed-form determinant, matrix entries, and trigonometric-sparse identities**:
  `detPolyD_ofReal_eq_prod_trig`, `detPolyD_eq_yParam`, `detPolyD_eq_mu_radical`, `detPolyD_pos`,
  `detPolyD_ne_zero`, `centeredThetaMatrix_odd_zero_zero_eq`,
  `centeredThetaMatrix_odd_firstRow_eq`, `centeredThetaMatrix_odd_eq_numPolyP_div_detPolyD`,
  `numPolyP_one_eq`, `numPolyP_two_eq`, `numPolyP_three_eq`, `numPolyP_eq`,
  `corollary1_top_left_identity`, `corollary1_other_entries_identity`,
  `corollary1_det_prod_identity`.
- **Small-grid explicit first rows, initial conditions, and parametric linear recursions**:
  `centeredThetaMatrix_three_firstRow`, `centeredThetaMatrix_five_firstRow`, `detPolyD_one`,
  `detPolyD_two`, `numPolyP_one_one`, `numPolyP_one_two`, `numPolyP_two_one`, `numPolyP_two_two`,
  `numPolyP_two_three`, `numPolyP_three_one`, `numPolyP_three_two`, `numPolyP_three_three`,
  `detPolyD_rec`, `numPolyP_one_rec`, `charPoly_numPolyP_factor`, `numPolyP_two_rec`,
  `numPolyP_three_rec`, `numPolyP_general_k_rec`, `numPolyP_index_rec`.

## Source correspondence

- Section 3 (``, `positivity.tex`, lines 779–793): ``,
  `` (`centeredThetaMatrix` on `m = 2 * k + 1` with `1 ≤ k`, `0 < θ`, `0 < ν`).
- Section 3.1 (``, `positivity.tex`, lines 794–1015):
  - ``: `centeredThetaMatrix_three_firstRow`, `centeredThetaMatrix_five_firstRow`.
  - ``, ``: `detPolyD`, `numPolyP`,
    `centeredThetaMatrix_odd_eq_numPolyP_div_detPolyD`.
  - ``, ``, ``: `muParam`, `kappaPlus`, `kappaMinus`,
    `yOfMu`, `yParam`, `yToCflScale`, `bijOn_yOfMu`, `bijOn_yToCflScale`, `mu_eq_sq_yToCflScale`,
    `yOfMu_sq_yToCflScale`, `nu_eq_yToCflScale_mul_inv_theta`, `mu_mul_yOfMu_sq`, `mu_div_yOfMu_sq`.
  - ``, ``: `detPolyD_one`, `detPolyD_two`, `detPolyD_rec`,
    `detPolyD_eq_mu_radical`, `detPolyD_eq_yParam`.
  - ``, ``: `polyPL`, `numPolyP_one_one`, `numPolyP_one_two`,
    `numPolyP_one_rec`, `numPolyP_one_eq`, `centeredThetaMatrix_odd_zero_zero_eq`.
  - ``, ``: `numPolyP_two_one`, `numPolyP_two_two`,
    `numPolyP_two_three`, `charPoly_numPolyP_factor`, `numPolyP_two_rec`, `numPolyP_two_eq`.
  - ``: `numPolyP_three_one`, `numPolyP_three_two`, `numPolyP_three_three`,
    `numPolyP_three_rec`, `numPolyP_three_eq`, `numPolyP_general_k_rec`.
  - ``, ``, ``: `polyPjk`, `polyPR`,
    `polyPjk_two_mul_add_one`, `numPolyP_index_rec`, `numPolyP_eq`,
    `centeredThetaMatrix_odd_firstRow_eq`.
  - ``: `corollary1_top_left_identity`, `corollary1_other_entries_identity`,
    `corollary1_det_prod_identity`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2105_07403

/-! ### 1. Auxiliary variables `μ`, `κ_{1,2}`, and the `(0, ∞) ↔ (0, 1)` bijection -/

/-- Squared product parameter `μ = θ² ν²` governing the characteristic polynomials of the odd-grid
entries. -/
noncomputable def muParam (θ ν : ℝ) : ℝ := θ ^ 2 * ν ^ 2
/-- Definitional expansion of `muParam`. -/
theorem muParam_def (θ ν : ℝ) : muParam θ ν = θ ^ 2 * ν ^ 2 := by rfl
/-- Evaluation of `muParam`. -/
@[simp, grind =] theorem muParam_apply (θ ν : ℝ) : muParam θ ν = θ ^ 2 * ν ^ 2 := by rfl

/-- Non-negativity `0 ≤ muParam θ ν` for all real `θ` and `ν`. -/
theorem muParam_nonneg (θ ν : ℝ) : 0 ≤ muParam θ ν := by rw [muParam_apply]; positivity

/-- Strict positivity `0 < muParam θ ν` when `0 < θ` and `0 < ν`. -/
theorem muParam_pos {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) : 0 < muParam θ ν := by
  rw [muParam_apply]; positivity

/-- For non-negative `θ` and `ν`, `√(muParam θ ν) = θ ν`. -/
theorem sqrt_muParam {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) :
    Real.sqrt (muParam θ ν) = θ * ν := by
  rw [muParam_apply, show θ ^ 2 * ν ^ 2 = (θ * ν) ^ 2 by ring]
  exact Real.sqrt_sq (mul_nonneg hθ hν)

/-- Larger root `κ₁ = ((√(1 + μ) + 1) / 2)²` of `κ² - κ (1 + μ / 2) + μ² / 16`. -/
noncomputable def kappaPlus (μ : ℝ) : ℝ := ((Real.sqrt (1 + μ) + 1) / 2) ^ 2
/-- Definitional expansion of `kappaPlus`. -/
theorem kappaPlus_def (μ : ℝ) : kappaPlus μ = ((Real.sqrt (1 + μ) + 1) / 2) ^ 2 := by rfl
/-- Evaluation of `kappaPlus`. -/
@[simp, grind =] theorem kappaPlus_apply (μ : ℝ) :
    kappaPlus μ = ((Real.sqrt (1 + μ) + 1) / 2) ^ 2 := by rfl

/-- Smaller root `κ₂ = ((√(1 + μ) - 1) / 2)²` of `κ² - κ (1 + μ / 2) + μ² / 16`. -/
noncomputable def kappaMinus (μ : ℝ) : ℝ := ((Real.sqrt (1 + μ) - 1) / 2) ^ 2
/-- Definitional expansion of `kappaMinus`. -/
theorem kappaMinus_def (μ : ℝ) : kappaMinus μ = ((Real.sqrt (1 + μ) - 1) / 2) ^ 2 := by rfl
/-- Evaluation of `kappaMinus`. -/
@[simp, grind =] theorem kappaMinus_apply (μ : ℝ) :
    kappaMinus μ = ((Real.sqrt (1 + μ) - 1) / 2) ^ 2 := by rfl

/-- Expanded radical form `kappaPlus μ = (2 + μ + 2 √(μ + 1)) / 4` for `-1 ≤ μ`. -/
theorem kappaPlus_eq_div_four {μ : ℝ} (hμ : -1 ≤ μ) :
    kappaPlus μ = (2 + μ + 2 * Real.sqrt (μ + 1)) / 4 := by
  have hsq : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  rw [kappaPlus_apply, show μ + 1 = 1 + μ by ring]; linear_combination hsq / 4

/-- Expanded radical form `kappaMinus μ = (2 + μ - 2 √(μ + 1)) / 4` for `-1 ≤ μ`. -/
theorem kappaMinus_eq_div_four {μ : ℝ} (hμ : -1 ≤ μ) :
    kappaMinus μ = (2 + μ - 2 * Real.sqrt (μ + 1)) / 4 := by
  have hsq : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  rw [kappaMinus_apply, show μ + 1 = 1 + μ by ring]; linear_combination hsq / 4

/-- Quadratic factorization `κ² - κ (1 + μ / 2) + μ² / 16 = (κ - kappaPlus μ) (κ - kappaMinus μ)`
for `-1 ≤ μ`. -/
theorem charPoly_kappa_factor {μ : ℝ} (hμ : -1 ≤ μ) (κ : ℝ) :
    κ ^ 2 - κ * (1 + μ / 2) + μ ^ 2 / 16 = (κ - kappaPlus μ) * (κ - kappaMinus μ) := by
  have hsq : Real.sqrt (μ + 1) ^ 2 = μ + 1 := Real.sq_sqrt (by linarith)
  rw [kappaPlus_eq_div_four hμ, kappaMinus_eq_div_four hμ]; linear_combination hsq / 4

/-- `kappaPlus μ` is a root of `κ² - κ (1 + μ / 2) + μ² / 16 = 0` for `0 ≤ μ`. -/
theorem kappaPlus_root {μ : ℝ} (hμ : 0 ≤ μ) :
    (kappaPlus μ) ^ 2 - kappaPlus μ * (1 + μ / 2) + μ ^ 2 / 16 = 0 := by
  rw [charPoly_kappa_factor (by linarith), sub_self, zero_mul]

/-- `kappaMinus μ` is a root of `κ² - κ (1 + μ / 2) + μ² / 16 = 0` for `0 ≤ μ`. -/
theorem kappaMinus_root {μ : ℝ} (hμ : 0 ≤ μ) :
    (kappaMinus μ) ^ 2 - kappaMinus μ * (1 + μ / 2) + μ ^ 2 / 16 = 0 := by
  rw [charPoly_kappa_factor (by linarith), sub_self, mul_zero]

/-- Complete root characterization of `κ² - κ (1 + μ / 2) + μ² / 16 = 0` for `0 ≤ μ`. -/
theorem charPoly_kappa_eq_zero_iff {μ κ : ℝ} (hμ : 0 ≤ μ) :
    κ ^ 2 - κ * (1 + μ / 2) + μ ^ 2 / 16 = 0 ↔ κ = kappaPlus μ ∨ κ = kappaMinus μ := by
  rw [charPoly_kappa_factor (by linarith), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Transformed variable `y(μ) = (√(1 + μ) - 1) / √μ` mapping `(0, ∞)` bijectively onto `(0, 1)`. -/
noncomputable def yOfMu (μ : ℝ) : ℝ := (Real.sqrt (1 + μ) - 1) / Real.sqrt μ
/-- Definitional expansion of `yOfMu`. -/
theorem yOfMu_def (μ : ℝ) : yOfMu μ = (Real.sqrt (1 + μ) - 1) / Real.sqrt μ := by rfl
/-- Evaluation of `yOfMu`. -/
@[simp, grind =] theorem yOfMu_apply (μ : ℝ) :
    yOfMu μ = (Real.sqrt (1 + μ) - 1) / Real.sqrt μ := by rfl

/-- Transformed parameter `y(θ, ν) = (√(1 + θ² ν²) - 1) / (θ ν)`. -/
noncomputable def yParam (θ ν : ℝ) : ℝ := (Real.sqrt (1 + θ ^ 2 * ν ^ 2) - 1) / (θ * ν)
/-- Definitional expansion of `yParam`. -/
theorem yParam_def (θ ν : ℝ) : yParam θ ν = (Real.sqrt (1 + θ ^ 2 * ν ^ 2) - 1) / (θ * ν) := by rfl
/-- Evaluation of `yParam`. -/
@[simp, grind =] theorem yParam_apply (θ ν : ℝ) :
    yParam θ ν = (Real.sqrt (1 + θ ^ 2 * ν ^ 2) - 1) / (θ * ν) := by rfl

/-- Agreement `yParam θ ν = yOfMu (muParam θ ν)` for `0 < θ` and `0 < ν`. -/
theorem yParam_eq_yOfMu {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    yParam θ ν = yOfMu (muParam θ ν) := by
  rw [yOfMu_apply, sqrt_muParam hθ.le hν.le, muParam_apply, yParam_apply]

/-- Inverse rational scale `y ↦ 2 y / (1 - y²)` mapping `(0, 1)` bijectively onto `(0, ∞)`. -/
noncomputable def yToCflScale (y : ℝ) : ℝ := 2 * y / (1 - y ^ 2)
/-- Definitional expansion of `yToCflScale`. -/
theorem yToCflScale_def (y : ℝ) : yToCflScale y = 2 * y / (1 - y ^ 2) := by rfl
/-- Evaluation of `yToCflScale`. -/
@[simp, grind =] theorem yToCflScale_apply (y : ℝ) : yToCflScale y = 2 * y / (1 - y ^ 2) := by rfl

/-- For `0 < μ`, `yOfMu μ` lies strictly in `(0, 1)`. -/
theorem yOfMu_mem_Ioo {μ : ℝ} (hμ : 0 < μ) : yOfMu μ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have h1s2 : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  have h1s_nn : 0 ≤ Real.sqrt (1 + μ) := Real.sqrt_nonneg _
  rw [Set.mem_Ioo, yOfMu_apply]
  exact ⟨div_pos (by nlinarith) hs_pos, (div_lt_one hs_pos).mpr (by nlinarith)⟩

/-- For `0 < θ` and `0 < ν`, `yParam θ ν` lies strictly in `(0, 1)`. -/
theorem yParam_mem_Ioo {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    yParam θ ν ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [yParam_eq_yOfMu hθ hν]; exact yOfMu_mem_Ioo (muParam_pos hθ hν)

/-- Quadratic relation `μ · (yOfMu μ)² = 2 + μ - 2 √(1 + μ)` for `0 < μ`. -/
theorem mu_mul_yOfMu_sq {μ : ℝ} (hμ : 0 < μ) :
    μ * (yOfMu μ) ^ 2 = 2 + μ - 2 * Real.sqrt (1 + μ) := by
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have h1s2 : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  rw [yOfMu_apply, div_pow, hs2, mul_div_cancel₀ _ hμ.ne']; linear_combination h1s2

/-- Reciprocal quadratic relation `μ / (yOfMu μ)² = 2 + μ + 2 √(1 + μ)` for `0 < μ`. -/
theorem mu_div_yOfMu_sq {μ : ℝ} (hμ : 0 < μ) :
    μ / (yOfMu μ) ^ 2 = 2 + μ + 2 * Real.sqrt (1 + μ) := by
  have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have h1s2 : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  have hadd_ne : Real.sqrt (1 + μ) + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 + μ)]
  have hy_inv : yOfMu μ = Real.sqrt μ / (Real.sqrt (1 + μ) + 1) := by
    rw [yOfMu_apply, div_eq_div_iff hs_ne hadd_ne]; linear_combination h1s2 - hs2
  rw [hy_inv, div_pow, hs2, div_div_eq_mul_div, mul_div_cancel_left₀ _ hμ.ne']
  linear_combination h1s2

/-- Exact evaluation `yToCflScale (yOfMu μ) = √μ` for `0 < μ`. -/
theorem yToCflScale_yOfMu {μ : ℝ} (hμ : 0 < μ) : yToCflScale (yOfMu μ) = Real.sqrt μ := by
  have hy := yOfMu_mem_Ioo hμ
  have h1y2 : 1 - (yOfMu μ) ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hsub : μ * (1 - (yOfMu μ) ^ 2) = 2 * (Real.sqrt (1 + μ) - 1) := by
    linarith [mu_mul_yOfMu_sq hμ]
  have hnum : Real.sqrt μ * yOfMu μ = Real.sqrt (1 + μ) - 1 := by
    rw [yOfMu_apply, mul_div_cancel₀ _ hs_ne]
  rw [yToCflScale_apply, div_eq_iff h1y2]
  apply mul_left_cancel₀ hμ.ne'
  linear_combination -2 * yOfMu μ * hs2 + 2 * Real.sqrt μ * hnum - Real.sqrt μ * hsub

/-- Inverse relation `μ = (yToCflScale (yOfMu μ))²` for `0 < μ`. -/
theorem mu_eq_sq_yToCflScale {μ : ℝ} (hμ : 0 < μ) : μ = (yToCflScale (yOfMu μ)) ^ 2 := by
  rw [yToCflScale_yOfMu hμ, Real.sq_sqrt hμ.le]

/-- Left-inverse identity `yOfMu ((yToCflScale y)²) = y` for `y ∈ (0, 1)`. -/
theorem yOfMu_sq_yToCflScale {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    yOfMu ((yToCflScale y) ^ 2) = y := by
  rcases hy with ⟨hy0, hy1⟩
  have h1y2_pos : 0 < 1 - y ^ 2 := by nlinarith
  have hscale_pos : 0 < yToCflScale y := by rw [yToCflScale_apply]; positivity
  have hrad_sq : 1 + (yToCflScale y) ^ 2 = ((1 + y ^ 2) / (1 - y ^ 2)) ^ 2 := by
    rw [yToCflScale_apply]; field_simp [h1y2_pos.ne']; ring
  have hrad : Real.sqrt (1 + (yToCflScale y) ^ 2) = (1 + y ^ 2) / (1 - y ^ 2) := by
    rw [hrad_sq]; exact Real.sqrt_sq (by positivity)
  rw [yOfMu_apply, Real.sqrt_sq hscale_pos.le, hrad, yToCflScale_apply]
  field_simp [h1y2_pos.ne', hy0.ne']; ring

/-- Strict monotonicity of `yToCflScale` on `(0, 1)`. -/
theorem strictMonoOn_yToCflScale : StrictMonoOn yToCflScale (Set.Ioo (0 : ℝ) 1) := by
  intro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith
  have hdiff : yToCflScale y - yToCflScale x =
      2 * (y - x) * (1 + x * y) / ((1 - y ^ 2) * (1 - x ^ 2)) := by
    rw [yToCflScale_apply, yToCflScale_apply]; field_simp [hx2.ne', hy2.ne']; ring
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hpos : 0 < yToCflScale y - yToCflScale x := by rw [hdiff]; positivity
  linarith

/-- `yOfMu` is a bijection from `(0, ∞)` onto `(0, 1)`. -/
theorem bijOn_yOfMu : Set.BijOn yOfMu (Set.Ioi (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨fun μ hμ ↦ yOfMu_mem_Ioo hμ, ?_, ?_⟩
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    rw [mu_eq_sq_yToCflScale hμ₁, mu_eq_sq_yToCflScale hμ₂, heq]
  · intro y hy
    have hscale_pos : 0 < yToCflScale y := by
      rcases hy with ⟨hy0, hy1⟩
      have : 0 < 1 - y ^ 2 := by nlinarith
      rw [yToCflScale_apply]; positivity
    exact ⟨(yToCflScale y) ^ 2, sq_pos_of_pos hscale_pos, yOfMu_sq_yToCflScale hy⟩

/-- `yToCflScale` is a bijection from `(0, 1)` onto `(0, ∞)`. -/
theorem bijOn_yToCflScale : Set.BijOn yToCflScale (Set.Ioo (0 : ℝ) 1) (Set.Ioi (0 : ℝ)) := by
  refine ⟨?_, strictMonoOn_yToCflScale.injOn, ?_⟩
  · intro y ⟨hy0, hy1⟩
    have : 0 < 1 - y ^ 2 := by nlinarith
    rw [Set.mem_Ioi, yToCflScale_apply]; positivity
  · intro z hz
    rw [Set.mem_Ioi] at hz
    exact ⟨yOfMu (z ^ 2), yOfMu_mem_Ioo (sq_pos_of_pos hz),
      by rw [yToCflScale_yOfMu (sq_pos_of_pos hz), Real.sqrt_sq hz.le]⟩

/-- Product recovery `yToCflScale (yParam θ ν) = θ * ν` for `0 < θ` and `0 < ν`. -/
theorem yToCflScale_yParam {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    yToCflScale (yParam θ ν) = θ * ν := by
  rw [yParam_eq_yOfMu hθ hν, yToCflScale_yOfMu (muParam_pos hθ hν), sqrt_muParam hθ.le hν.le]

/-- Explicit CFL-number recovery `ν = yToCflScale (yParam θ ν) * (1 / θ)` for `0 < θ`, `0 < ν`. -/
theorem nu_eq_yToCflScale_mul_inv_theta {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    ν = yToCflScale (yParam θ ν) * (1 / θ) := by
  rw [yToCflScale_yParam hθ hν]; field_simp [hθ.ne']

/-- Right-inverse parameterization `yParam θ (yToCflScale y * (1 / θ)) = y` for `0 < θ` and
`y ∈ (0, 1)`. -/
theorem yParam_eq_of_nu_eq {θ y : ℝ} (hθ : 0 < θ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    yParam θ (yToCflScale y * (1 / θ)) = y := by
  have hscale_pos : 0 < yToCflScale y := bijOn_yToCflScale.mapsTo hy
  have hν_pos : 0 < yToCflScale y * (1 / θ) := by positivity
  rw [yParam_eq_yOfMu hθ hν_pos, muParam_apply,
    show θ ^ 2 * (yToCflScale y * (1 / θ)) ^ 2 = (yToCflScale y) ^ 2 by field_simp [hθ.ne']]
  exact yOfMu_sq_yToCflScale hy

private lemma sqrt_one_add_muParam_eq_yParam {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    Real.sqrt (1 + θ ^ 2 * ν ^ 2) =
      (1 + (yParam θ ν) ^ 2) / (1 - (yParam θ ν) ^ 2) := by
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hprod : θ * ν = 2 * y / (1 - y ^ 2) := by
    have h := yToCflScale_yParam hθ hν; rw [← hy_def, yToCflScale_apply] at h; exact h.symm
  have hsq : 1 + θ ^ 2 * ν ^ 2 = ((1 + y ^ 2) / (1 - y ^ 2)) ^ 2 := by
    rw [show θ ^ 2 * ν ^ 2 = (θ * ν) ^ 2 by ring, hprod]; field_simp [h1y2.ne']; ring
  rw [hsq]; exact Real.sqrt_sq (by positivity)

/-! ### 2. Determinant `𝓓_k`, sparse polynomials, and numerator polynomials `𝓟_{j,k}` -/

/-- Shifted centered-difference determinant `𝓓_k(θ, ν) = det(I - θ ν L_{(2k+1)×(2k+1)})`. -/
noncomputable def detPolyD (k : ℕ) (θ ν : ℝ) : ℝ :=
  (1 - (θ * ν) • centeredDiff2Matrix (2 * k + 1)).det
/-- Definitional expansion of `detPolyD`. -/
theorem detPolyD_def (k : ℕ) (θ ν : ℝ) :
    detPolyD k θ ν = (1 - (θ * ν) • centeredDiff2Matrix (2 * k + 1)).det := by rfl
/-- Evaluation of `detPolyD`. -/
@[simp, grind =] theorem detPolyD_apply (k : ℕ) (θ ν : ℝ) :
    detPolyD k θ ν = (1 - (θ * ν) • centeredDiff2Matrix (2 * k + 1)).det := by rfl

/-- Non-vanishing `detPolyD k θ ν ≠ 0` for all `k : ℕ` and `θ, ν : ℝ`. -/
theorem detPolyD_ne_zero (k : ℕ) (θ ν : ℝ) : detPolyD k θ ν ≠ 0 := by
  rw [detPolyD_apply]
  exact isUnit_iff_ne_zero.mp <| (Matrix.isUnit_iff_isUnit_det _).mp <|
    isUnit_one_sub_smul_of_transpose_eq_neg (transpose_centeredDiff2Matrix (2 * k + 1)) (θ * ν)

/-- Sparse numerator polynomial `P_{L, k, θ}(y) = -θ y^{4k+4} - (θ - 2) y^{4k+2} + (θ - 2) y² + θ`
governing the top-left entry `M_{1, 1}`. -/
noncomputable def polyPL (k : ℕ) (θ y : ℝ) : ℝ :=
  -θ * y ^ (4 * k + 4) - (θ - 2) * y ^ (4 * k + 2) + (θ - 2) * y ^ 2 + θ
/-- Definitional expansion of `polyPL`. -/
theorem polyPL_def (k : ℕ) (θ y : ℝ) :
    polyPL k θ y = -θ * y ^ (4 * k + 4) - (θ - 2) * y ^ (4 * k + 2) + (θ - 2) * y ^ 2 + θ := by
  rfl
/-- Evaluation of `polyPL`. -/
@[simp, grind =] theorem polyPL_apply (k : ℕ) (θ y : ℝ) :
    polyPL k θ y = -θ * y ^ (4 * k + 4) - (θ - 2) * y ^ (4 * k + 2) + (θ - 2) * y ^ 2 + θ := by
  rfl

/-- Sparse four-term polynomial
`P_{j, k}(y) = (-1)^{j-1} y^{4k+2-j} + y^{2k-1+j} + (-1)^j y^{2k+1-j} + y^{j-2}` governing the
off-diagonal first-row entries `M_{1, j}` (`2 ≤ j ≤ 2k + 1`). -/
noncomputable def polyPjk (j k : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (j - 1) * y ^ (4 * k + 2 - j) + y ^ (2 * k - 1 + j) +
    (-1 : ℝ) ^ j * y ^ (2 * k + 1 - j) + y ^ (j - 2)
/-- Definitional expansion of `polyPjk`. -/
theorem polyPjk_def (j k : ℕ) (y : ℝ) :
    polyPjk j k y =
      (-1 : ℝ) ^ (j - 1) * y ^ (4 * k + 2 - j) + y ^ (2 * k - 1 + j) +
        (-1 : ℝ) ^ j * y ^ (2 * k + 1 - j) + y ^ (j - 2) := by rfl
/-- Evaluation of `polyPjk`. -/
@[simp, grind =] theorem polyPjk_apply (j k : ℕ) (y : ℝ) :
    polyPjk j k y =
      (-1 : ℝ) ^ (j - 1) * y ^ (4 * k + 2 - j) + y ^ (2 * k - 1 + j) +
        (-1 : ℝ) ^ j * y ^ (2 * k + 1 - j) + y ^ (j - 2) := by rfl

/-- Rightmost sparse polynomial `P_{R, k}(y) = y^{4k} + y^{2k+1} + y^{2k-1} - 1` governing
`M_{1, 2k+1}`. -/
noncomputable def polyPR (k : ℕ) (y : ℝ) : ℝ :=
  y ^ (4 * k) + y ^ (2 * k + 1) + y ^ (2 * k - 1) - 1
/-- Definitional expansion of `polyPR`. -/
theorem polyPR_def (k : ℕ) (y : ℝ) :
    polyPR k y = y ^ (4 * k) + y ^ (2 * k + 1) + y ^ (2 * k - 1) - 1 := by rfl
/-- Evaluation of `polyPR`. -/
@[simp, grind =] theorem polyPR_apply (k : ℕ) (y : ℝ) :
    polyPR k y = y ^ (4 * k) + y ^ (2 * k + 1) + y ^ (2 * k - 1) - 1 := by rfl

/-- Specialization `polyPjk (2 * k + 1) k y = polyPR k y` at `j = 2k + 1` for `1 ≤ k`. -/
theorem polyPjk_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    polyPjk (2 * k + 1) k y = polyPR k y := by
  rw [polyPjk_apply, polyPR_apply, show 2 * k + 1 - 1 = 2 * k by omega,
    show 4 * k + 2 - (2 * k + 1) = 2 * k + 1 by omega,
    show 2 * k - 1 + (2 * k + 1) = 4 * k by omega, show 2 * k + 1 - (2 * k + 1) = 0 by omega,
    show 2 * k + 1 - 2 = 2 * k - 1 by omega, Even.neg_one_pow ⟨k, by omega⟩,
    Odd.neg_one_pow ⟨k, rfl⟩, pow_zero]
  ring

/-- Numerator bivariate polynomial `𝓟_{j, k}(θ, ν) = 𝓓_k(θ, ν) M_{1, j}(2k + 1, θ, ν)` for
`1 ≤ j ≤ 2k + 1` (and `0` outside that index range). -/
noncomputable def numPolyP (j k : ℕ) (θ ν : ℝ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ 2 * k + 1 then
    detPolyD k θ ν * centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩
  else 0
/-- Definitional expansion of `numPolyP`. -/
theorem numPolyP_def (j k : ℕ) (θ ν : ℝ) :
    numPolyP j k θ ν =
      if h : 1 ≤ j ∧ j ≤ 2 * k + 1 then
        detPolyD k θ ν * centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩
      else 0 := by rfl

/-- Evaluation of `numPolyP j k θ ν` for valid column indices `1 ≤ j ≤ 2k + 1`. -/
theorem numPolyP_eq_of_mem {j k : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * k + 1) (θ ν : ℝ) :
    numPolyP j k θ ν =
      detPolyD k θ ν * centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩ := by
  rw [numPolyP_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hj1, hj2⟩ h

/-- Rational decomposition `M_{1, j} = 𝓟_{j, k}(θ, ν) / 𝓓_k(θ, ν)` for `1 ≤ j ≤ 2k + 1`. -/
theorem centeredThetaMatrix_odd_eq_numPolyP_div_detPolyD {j k : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ 2 * k + 1) (θ ν : ℝ) :
    centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩ =
      numPolyP j k θ ν / detPolyD k θ ν := by
  rw [numPolyP_eq_of_mem hj1 hj2, mul_div_cancel_left₀ _ (detPolyD_ne_zero k θ ν)]

/-! ### 3. Closed-form determinant `𝓓_k` via discrete Fourier eigenvalues and roots of unity -/

private lemma prod_one_sub_mul_exp_fourierAngle {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    (∏ ℓ : Fin m, (1 - z * Complex.exp (Complex.I * fourierAngle m ℓ))) = 1 - z ^ m := by
  classical
  have hm0 : 0 < m := hm
  have hm_ne : m ≠ 0 := by omega
  have : NeZero m := ⟨hm_ne⟩
  set ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hε : IsPrimitiveRoot ε m := Complex.isPrimitiveRoot_exp m hm_ne
  have hpow : ∀ ℓ : Fin m, Complex.exp (Complex.I * fourierAngle m ℓ) = ε ^ (ℓ : ℕ) := fun ℓ ↦ by
    dsimp only [ε]; rw [← Complex.exp_nat_mul, fourierAngle_apply]; congr 1; push_cast; ring
  simp_rw [hpow]
  have himg : (Finset.univ.image fun ℓ : Fin m ↦ ε ^ (ℓ : ℕ)) =
      Polynomial.nthRootsFinset m (1 : ℂ) := by
    ext η
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Polynomial.mem_nthRootsFinset hm0]
    exact ⟨fun ⟨ℓ, hℓ⟩ ↦ by rw [← hℓ, ← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow],
      fun hη ↦ let ⟨i, hi, heq⟩ := hε.eq_pow_of_pow_eq_one hη; ⟨⟨i, hi⟩, heq⟩⟩
  have hinj : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ε ^ (i : ℕ) = ε ^ (j : ℕ) → i = j :=
    fun i _ j _ hij ↦ Fin.ext (hε.pow_inj i.isLt j.isLt hij)
  have hpoly : (Polynomial.X ^ m - 1 : Polynomial ℂ) =
      ∏ ℓ : Fin m, (Polynomial.X - Polynomial.C (ε ^ (ℓ : ℕ))) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hm0 hε, ← himg, Finset.prod_image hinj]
  have heval : ∀ w : ℂ, (∏ ℓ : Fin m, (w - ε ^ (ℓ : ℕ))) = w ^ m - 1 := fun w ↦ by
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] using (congrArg (Polynomial.eval w) hpoly).symm
  by_cases hz : z = 0
  · subst hz; simp [zero_pow hm_ne]
  · simp_rw [show ∀ ℓ : Fin m, 1 - z * ε ^ (ℓ : ℕ) = z * (z⁻¹ - ε ^ (ℓ : ℕ)) from
      fun _ ↦ by field_simp [hz]]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, heval z⁻¹, mul_sub, mul_one,
      ← mul_pow, mul_inv_cancel₀ hz, one_pow]

private lemma exp_neg_I_mul_fourierAngle {m : ℕ} [NeZero m] (ℓ : Fin m) :
    Complex.exp (-Complex.I * fourierAngle m ℓ) =
      Complex.exp (Complex.I * fourierAngle m (-ℓ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  by_cases h0 : (ℓ : ℕ) = 0
  · have hℓ : ℓ = 0 := Fin.ext h0
    subst hℓ; simp [fourierAngle_apply]
  · have hneg : ((-ℓ : Fin m) : ℕ) = m - (ℓ : ℕ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := ℓ.isLt; omega)]
    rw [fourierAngle_apply, fourierAngle_apply, hneg, Nat.cast_sub (by have := ℓ.isLt; omega)]
    push_cast
    have harg : Complex.I * (2 * (Real.pi : ℂ) * ((m : ℂ) - (ℓ : ℂ)) / (m : ℂ)) =
        -Complex.I * (2 * (Real.pi : ℂ) * (ℓ : ℂ) / (m : ℂ)) + 2 * Real.pi * Complex.I := by
      field_simp [hm_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Trigonometric product representation of `(detPolyD k θ ν : ℂ)` for `1 ≤ k`. -/
theorem detPolyD_ofReal_eq_prod_trig {k : ℕ} (hk : 1 ≤ k) (θ ν : ℝ) :
    (detPolyD k θ ν : ℂ) =
      ∏ ℓ : Fin (2 * k + 1),
        (1 - Complex.I * (θ : ℂ) * (ν : ℂ) * (Real.sin (fourierAngle (2 * k + 1) ℓ) : ℂ)) := by
  set m : ℕ := 2 * k + 1
  have hm : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  set e0 : Fin m → ℝ := Pi.single 0 1
  set a : Fin m → ℝ := e0 - (θ * ν) • centeredDiff2FirstRow m
  have hrc : 1 - (θ * ν) • centeredDiff2Matrix m = Matrix.rowCirculant a := by
    rw [centeredDiff2Matrix_def, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_single_one,
      ← Matrix.rowCirculant_sub]
  have heig : ∀ ℓ : Fin m, rowCirculantEigenvalues a ℓ =
      1 - Complex.I * (θ : ℂ) * (ν : ℂ) * (Real.sin (fourierAngle m ℓ) : ℂ) := fun ℓ ↦ by
    have h1 : (∑ r : Fin m, (e0 r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)) =
        1 := by
      rw [Finset.sum_eq_single 0]
      · simp [e0]
      · intro r _ hr; simp [e0, Pi.single_eq_of_ne hr]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have h2 : (∑ r : Fin m, (((θ * ν) * centeredDiff2FirstRow m r : ℝ) : ℂ) *
        Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)) =
        ((θ : ℂ) * (ν : ℂ)) * rowCirculantEigenvalues (centeredDiff2FirstRow m) ℓ := by
      rw [rowCirculantEigenvalues_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
    rw [rowCirculantEigenvalues_apply]
    simp only [a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, sub_mul,
      Finset.sum_sub_distrib, h1, h2, rowCirculantEigenvalues_centeredDiff2FirstRow hm]
    ring
  have hcast : (detPolyD k θ ν : ℂ) = ((Matrix.rowCirculant a).map Complex.ofReal).det := by
    rw [detPolyD_apply, hrc]
    simpa only [Complex.coe_algebraMap, RingHom.mapMatrix_apply] using
      RingHom.map_det (algebraMap ℝ ℂ) (Matrix.rowCirculant a)
  rw [hcast, rowCirculant_map_ofReal_eq_dftUnitary_conj, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, dftUnitary_mul_conjTranspose_self, Matrix.det_one, one_mul,
    Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun ℓ _ ↦ heig ℓ

/-- Explicit closed form `detPolyD k θ ν = (1 - y^{4k+2}) / (1 - y²)^{2k+1}` in terms of
`y = yParam θ ν` for `1 ≤ k`, `0 < θ`, and `0 < ν`. -/
theorem detPolyD_eq_yParam {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    detPolyD k θ ν =
      (1 - (yParam θ ν) ^ (4 * k + 2)) / ((1 - (yParam θ ν) ^ 2) ^ (2 * k + 1)) := by
  set m : ℕ := 2 * k + 1
  have hm1 : 1 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1y2_cplx_ne : ((1 : ℂ) - (y : ℂ) ^ 2) ^ m ≠ 0 :=
    pow_ne_zero m (by exact_mod_cast h1y2_pos.ne')
  have hprod_tn : (1 - (y : ℂ) ^ 2) * ((θ : ℂ) * (ν : ℂ)) = 2 * (y : ℂ) := by
    have h := yToCflScale_yParam hθ hν
    rw [← hy_def, yToCflScale_apply, div_eq_iff h1y2_pos.ne'] at h
    have hreal : (1 - y ^ 2) * (θ * ν) = 2 * y := by linarith
    exact_mod_cast hreal
  set ω : Fin m → ℂ := fun ℓ ↦ Complex.exp (Complex.I * fourierAngle m ℓ)
  set ω' : Fin m → ℂ := fun ℓ ↦ Complex.exp (-Complex.I * fourierAngle m ℓ)
  have hfactor : ∀ ℓ : Fin m,
      (1 - (y : ℂ) ^ 2) *
          (1 - Complex.I * (θ : ℂ) * (ν : ℂ) * (Real.sin (fourierAngle m ℓ) : ℂ)) =
        (1 - (y : ℂ) * ω ℓ) * (1 + (y : ℂ) * ω' ℓ) := fun ℓ ↦ by
    set α : ℝ := fourierAngle m ℓ
    have hmul_one : ω ℓ * ω' ℓ = 1 := by
      dsimp only [ω, ω']
      rw [← Complex.exp_add, show Complex.I * (α : ℂ) + -Complex.I * (α : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hdiff_sin : ω ℓ - ω' ℓ = 2 * Complex.I * (Real.sin α : ℂ) := by
      dsimp only [ω, ω']
      rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
        show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsin : Complex.I * (Real.sin α : ℂ) = (ω ℓ - ω' ℓ) / 2 := by
      linear_combination -hdiff_sin / 2
    calc (1 - (y : ℂ) ^ 2) * (1 - Complex.I * (θ : ℂ) * (ν : ℂ) * (Real.sin α : ℂ))
        = (1 - (y : ℂ) ^ 2) -
            ((1 - (y : ℂ) ^ 2) * ((θ : ℂ) * (ν : ℂ))) * (Complex.I * (Real.sin α : ℂ)) := by ring
      _ = (1 - (y : ℂ) ^ 2) - (2 * (y : ℂ)) * ((ω ℓ - ω' ℓ) / 2) := by rw [hprod_tn, hsin]
      _ = (1 - (y : ℂ) * ω ℓ) * (1 + (y : ℂ) * ω' ℓ) := by
          linear_combination ((y : ℂ) ^ 2) * hmul_one
  have hprod1 : (∏ ℓ : Fin m, (1 - (y : ℂ) * ω ℓ)) = 1 - (y : ℂ) ^ m :=
    prod_one_sub_mul_exp_fourierAngle hm1 (y : ℂ)
  have hprod2 : (∏ ℓ : Fin m, (1 + (y : ℂ) * ω' ℓ)) = 1 + (y : ℂ) ^ m := by
    have hreindex : (∏ ℓ : Fin m, (1 + (y : ℂ) * ω' ℓ)) =
        ∏ ℓ : Fin m, (1 - (-(y : ℂ)) * ω ℓ) :=
      Fintype.prod_equiv (Equiv.neg (Fin m)) _ _ fun ℓ ↦ by
        simp only [Equiv.neg_apply, ω, ω']; rw [exp_neg_I_mul_fourierAngle ℓ]; ring
    rw [hreindex, prod_one_sub_mul_exp_fourierAngle hm1 (-(y : ℂ)),
      Odd.neg_pow ⟨k, rfl⟩, sub_neg_eq_add]
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ h1y2_cplx_ne
  calc ((1 : ℂ) - (y : ℂ) ^ 2) ^ m * (detPolyD k θ ν : ℂ)
      = ∏ ℓ : Fin m, ((1 - (y : ℂ) ^ 2) *
          (1 - Complex.I * (θ : ℂ) * (ν : ℂ) * (Real.sin (fourierAngle m ℓ) : ℂ))) := by
        rw [detPolyD_ofReal_eq_prod_trig hk θ ν, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_fin]
    _ = (1 - (y : ℂ) ^ m) * (1 + (y : ℂ) ^ m) := by
        simp_rw [hfactor, Finset.prod_mul_distrib, hprod1, hprod2]
    _ = 1 - (y : ℂ) ^ (4 * k + 2) := by
        have h2m : (y : ℂ) ^ m * (y : ℂ) ^ m = (y : ℂ) ^ (4 * k + 2) := by
          rw [← pow_add, show m + m = 4 * k + 2 by omega]
        linear_combination -h2m
    _ = ((1 : ℂ) - (y : ℂ) ^ 2) ^ m * (((1 - y ^ (4 * k + 2)) / ((1 - y ^ 2) ^ m) : ℝ) : ℂ) := by
        push_cast; rw [mul_div_cancel₀ _ h1y2_cplx_ne]

/-- Radical closed form
`detPolyD k θ ν = ((√(1 + θ² ν²) + 1) / 2)^{2k+1} - ((√(1 + θ² ν²) - 1) / 2)^{2k+1}`, valid for
all `k : ℕ` and `θ, ν : ℝ`. -/
theorem detPolyD_eq_mu_radical (k : ℕ) (θ ν : ℝ) :
    detPolyD k θ ν =
      ((Real.sqrt (1 + θ ^ 2 * ν ^ 2) + 1) / 2) ^ (2 * k + 1) -
        ((Real.sqrt (1 + θ ^ 2 * ν ^ 2) - 1) / 2) ^ (2 * k + 1) := by
  have hpos_case : ∀ {k' : ℕ}, 1 ≤ k' → ∀ {θ' ν' : ℝ}, 0 < θ' → 0 < ν' →
      detPolyD k' θ' ν' =
        ((Real.sqrt (1 + θ' ^ 2 * ν' ^ 2) + 1) / 2) ^ (2 * k' + 1) -
          ((Real.sqrt (1 + θ' ^ 2 * ν' ^ 2) - 1) / 2) ^ (2 * k' + 1) := by
    intro k' hk' θ' ν' hθ' hν'
    set y : ℝ := yParam θ' ν' with hy_def
    have hy := yParam_mem_Ioo hθ' hν'; simp only [← hy_def] at hy
    have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hs := sqrt_one_add_muParam_eq_yParam hθ' hν'; simp only [← hy_def] at hs
    have ha : (Real.sqrt (1 + θ' ^ 2 * ν' ^ 2) + 1) / 2 = 1 / (1 - y ^ 2) := by
      rw [hs]; field_simp [h1y2]; ring
    have hb : (Real.sqrt (1 + θ' ^ 2 * ν' ^ 2) - 1) / 2 = y ^ 2 / (1 - y ^ 2) := by
      rw [hs]; field_simp [h1y2]; ring
    rw [detPolyD_eq_yParam hk' hθ' hν', ← hy_def, ha, hb, div_pow, div_pow, one_pow, ← pow_mul,
      show 2 * (2 * k' + 1) = 4 * k' + 2 by omega, sub_div]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hmat : (1 - (θ * ν) • centeredDiff2Matrix 1) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [centeredDiff2Matrix_apply, centeredDiff2FirstRow_apply]
    rw [detPolyD_apply, hmat, Matrix.det_one]; ring
  · set c : ℝ := θ * ν
    rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
    · have htr : (1 - c • centeredDiff2Matrix (2 * k + 1))ᵀ =
          1 - (-c) • centeredDiff2Matrix (2 * k + 1) := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
          transpose_centeredDiff2Matrix, smul_neg, neg_smul]
      have hdet : detPolyD k θ ν = detPolyD k 1 (-c) := by
        rw [detPolyD_apply, ← Matrix.det_transpose, htr, detPolyD_apply, one_mul]
      rw [hdet, hpos_case hk zero_lt_one (neg_pos.mpr hc_neg),
        show 1 ^ 2 * (-c) ^ 2 = θ ^ 2 * ν ^ 2 by dsimp [c]; ring]
    · have hc0 : θ * ν = 0 := hc_zero
      have hsq0 : θ ^ 2 * ν ^ 2 = 0 := by linear_combination (θ * ν) * hc0
      rw [detPolyD_apply, hc0, zero_smul, sub_zero, Matrix.det_one, hsq0, add_zero, Real.sqrt_one]
      norm_num [zero_pow (by omega : 2 * k + 1 ≠ 0)]
    · have hdet : detPolyD k θ ν = detPolyD k 1 c := by
        rw [detPolyD_apply, detPolyD_apply, one_mul]
      rw [hdet, hpos_case hk zero_lt_one hc_pos,
        show 1 ^ 2 * c ^ 2 = θ ^ 2 * ν ^ 2 by dsimp [c]; ring]

/-- Strict positivity `0 < detPolyD k θ ν` for all `k : ℕ` and `θ, ν : ℝ`. -/
theorem detPolyD_pos (k : ℕ) (θ ν : ℝ) : 0 < detPolyD k θ ν := by
  rw [detPolyD_eq_mu_radical]
  have hnn : 0 ≤ θ ^ 2 * ν ^ 2 := by positivity
  have hs_sq : Real.sqrt (1 + θ ^ 2 * ν ^ 2) ^ 2 = 1 + θ ^ 2 * ν ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hs_nn : 0 ≤ Real.sqrt (1 + θ ^ 2 * ν ^ 2) := Real.sqrt_nonneg _
  have hs_ge : 1 ≤ Real.sqrt (1 + θ ^ 2 * ν ^ 2) := by nlinarith
  exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega))

/-! ### 4. Closed-form first-row entries `M_{1, j}`, `𝓟_{j, k}`, and Corollary 1 -/

private lemma rowCirculant_mul_eq_rowCirculant {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
    (a b : Fin m → R) :
    Matrix.rowCirculant a * Matrix.rowCirculant b =
      Matrix.rowCirculant (fun r ↦ (Matrix.rowCirculant a * Matrix.rowCirculant b) 0 r) := by
  ext i j; simp only [Matrix.rowCirculant_apply, Matrix.mul_apply, sub_zero]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun s ↦ ?_
  simp only [Equiv.subRight_apply]; congr 2; abel

private lemma one_sub_smul_centeredDiff2Matrix_mul_rowCirculant_zero {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (α : ℝ) (c : Fin m → ℝ) (r : Fin m) :
    ((1 - α • centeredDiff2Matrix m) * Matrix.rowCirculant c) 0 r =
      c r - (α / 2) * c (r - ⟨1, by omega⟩) + (α / 2) * c (r + ⟨1, by omega⟩) := by
  set i0 : Fin m := 0
  set i1 : Fin m := ⟨1, by omega⟩
  set im1 : Fin m := ⟨m - 1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h0m1 : i0 ≠ im1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, im1] at hv; omega
  have h1m1 : i1 ≠ im1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i1, im1] at hv; omega
  have him1_eq_neg : im1 = -i1 := by
    apply Fin.ext
    rw [Fin.val_neg', show m - (i1 : ℕ) = m - 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [Matrix.mul_apply]
  set term : Fin m → ℝ := fun s ↦
    (1 - α • centeredDiff2Matrix m) 0 s * Matrix.rowCirculant c s r
  have hsum : (∑ s : Fin m, term s) = term i0 + (term i1 + term im1) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, im1} : Finset (Fin m)))]
    · rw [Finset.sum_insert (by simp [h01, h0m1]), Finset.sum_pair h1m1]
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have hs0 : (0 : Fin m) ≠ s := fun h ↦ hs.1 h.symm
      have hs1 : (s : ℕ) ≠ 1 := fun h ↦ hs.2.1 (Fin.ext h)
      have hsm1 : (s : ℕ) + 1 ≠ m := fun h ↦ hs.2.2 (Fin.ext (by dsimp [im1]; omega))
      dsimp only [term]
      rw [Matrix.sub_apply, Matrix.one_apply_ne hs0, Matrix.smul_apply, smul_eq_mul,
        centeredDiff2Matrix_apply, sub_zero, centeredDiff2FirstRow_eq_of_three_le hm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hs1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hsm1]; ring
  change ∑ s : Fin m, term s = _; rw [hsum]
  have ht0 : term i0 = c r := by
    dsimp only [term, i0]
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      centeredDiff2Matrix_apply, sub_zero, centeredDiff2FirstRow_apply,
      Matrix.rowCirculant_apply, sub_zero]; simp
  have ht1 : term i1 = -(α / 2) * c (r - i1) := by
    dsimp only [term]
    rw [Matrix.sub_apply, Matrix.one_apply_ne h01, Matrix.smul_apply, smul_eq_mul,
      centeredDiff2Matrix_zero_one hm, Matrix.rowCirculant_apply]; ring
  have htm1 : term im1 = (α / 2) * c (r + i1) := by
    dsimp only [term]
    rw [Matrix.sub_apply, Matrix.one_apply_ne h0m1, Matrix.smul_apply, smul_eq_mul,
      centeredDiff2Matrix_zero_last hm, Matrix.rowCirculant_apply, him1_eq_neg, sub_neg_eq_add]
    ring
  rw [ht0, ht1, htm1]; ring

private lemma centeredThetaMatrix_eq_rowCirculant_of_row_eq {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (θ ν : ℝ) (c : Fin m → ℝ)
    (hrow : ∀ r : Fin m,
      c r - (θ * ν / 2) * c (r - ⟨1, by omega⟩) + (θ * ν / 2) * c (r + ⟨1, by omega⟩) =
        (if r = 0 then (1 : ℝ) else 0) + ((1 - θ) * ν) * centeredDiff2FirstRow m r) :
    centeredThetaMatrix m θ ν = Matrix.rowCirculant c := by
  have hL : 1 - (θ * ν) • centeredDiff2Matrix m =
      Matrix.rowCirculant (Pi.single 0 1 - (θ * ν) • centeredDiff2FirstRow m) := by
    rw [centeredDiff2Matrix_def, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_single_one,
      ← Matrix.rowCirculant_sub]
  have hR : 1 + ((1 - θ) * ν) • centeredDiff2Matrix m =
      Matrix.rowCirculant (Pi.single 0 1 + ((1 - θ) * ν) • centeredDiff2FirstRow m) := by
    rw [centeredDiff2Matrix_def, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_single_one,
      ← Matrix.rowCirculant_add]
  have hprod : (1 - (θ * ν) • centeredDiff2Matrix m) * Matrix.rowCirculant c =
      1 + ((1 - θ) * ν) • centeredDiff2Matrix m := by
    rw [hL, hR, rowCirculant_mul_eq_rowCirculant]; congr 1; funext r
    rw [← hL, one_sub_smul_centeredDiff2Matrix_mul_rowCirculant_zero hm, hrow r]
    simp [Pi.single_apply, smul_eq_mul]
  have hunit : IsUnit (1 - (θ * ν) • centeredDiff2Matrix m).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_transpose_eq_neg (transpose_centeredDiff2Matrix m) (θ * ν))
  have hM_prod : (1 - (θ * ν) • centeredDiff2Matrix m) * centeredThetaMatrix m θ ν =
      1 + ((1 - θ) * ν) • centeredDiff2Matrix m := by
    rw [centeredThetaMatrix_def]
    exact one_sub_smul_mul_thetaStepMatrix (transpose_centeredDiff2Matrix m) θ ν
  have hcancel := congrArg ((1 - (θ * ν) • centeredDiff2Matrix m)⁻¹ * ·) (hM_prod.trans hprod.symm)
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul] using hcancel

private lemma polyPjk_three_term_identity {j k : ℕ} (hj1 : 2 ≤ j) (hj2 : j + 2 ≤ 2 * k + 1)
    (y : ℝ) :
    y * (1 - y ^ 2) * polyPjk (j + 1) k y - y ^ 2 * polyPjk j k y +
        y ^ 2 * polyPjk (j + 2) k y = 0 := by
  set a : ℕ := 4 * k - j; set b : ℕ := 2 * k - 1 + j
  set c : ℕ := 2 * k - 1 - j; set e : ℕ := j - 2
  have hp1 : polyPjk j k y =
      (-1 : ℝ) ^ (j - 1) * (y ^ 2 * y ^ a) + y ^ b + (-1 : ℝ) ^ j * (y ^ 2 * y ^ c) + y ^ e := by
    rw [polyPjk_apply, ← pow_add, ← pow_add, show 2 + a = 4 * k + 2 - j by omega,
      show 2 + c = 2 * k + 1 - j by omega]
  have hp2 : polyPjk (j + 1) k y =
      -((-1 : ℝ) ^ (j - 1)) * (y * y ^ a) + y * y ^ b +
        -((-1 : ℝ) ^ j) * (y * y ^ c) + y * y ^ e := by
    have h4 : y ^ (4 * k + 2 - (j + 1)) = y * y ^ a := by
      rw [show 4 * k + 2 - (j + 1) = 1 + a by omega, pow_add, pow_one]
    have h2b : y ^ (2 * k - 1 + (j + 1)) = y * y ^ b := by
      rw [show 2 * k - 1 + (j + 1) = 1 + b by omega, pow_add, pow_one]
    have h2c : y ^ (2 * k + 1 - (j + 1)) = y * y ^ c := by
      rw [show 2 * k + 1 - (j + 1) = 1 + c by omega, pow_add, pow_one]
    have he1 : y ^ (j + 1 - 2) = y * y ^ e := by
      rw [show j + 1 - 2 = 1 + e by omega, pow_add, pow_one]
    rw [polyPjk_apply, show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ (-1 : ℝ) (j - 1),
      pow_succ (-1 : ℝ) j, h4, h2b, h2c, he1]; ring
  have hp3 : polyPjk (j + 2) k y =
      (-1 : ℝ) ^ (j - 1) * y ^ a + y ^ 2 * y ^ b + (-1 : ℝ) ^ j * y ^ c + y ^ 2 * y ^ e := by
    have h2b : y ^ (2 * k - 1 + (j + 2)) = y ^ 2 * y ^ b := by
      rw [show 2 * k - 1 + (j + 2) = 2 + b by omega, pow_add]
    have he2 : y ^ (j + 2 - 2) = y ^ 2 * y ^ e := by
      rw [show j + 2 - 2 = 2 + e by omega, pow_add]
    rw [polyPjk_apply, show j + 2 - 1 = (j - 1) + 2 by omega, pow_add (-1 : ℝ) (j - 1) 2,
      pow_add (-1 : ℝ) j 2, neg_one_sq, show 4 * k + 2 - (j + 2) = a by omega,
      show 2 * k + 1 - (j + 2) = c by omega, h2b, he2]; ring
  rw [hp1, hp2, hp3]; ring

private noncomputable def oddCandFirstRow (k : ℕ) (θ ν : ℝ) : Fin (2 * k + 1) → ℝ :=
  let y := yParam θ ν
  fun r ↦
    if (r : ℕ) = 0 then polyPL k θ y / ((1 + y ^ 2) * (1 - y ^ (4 * k + 2)) * θ)
    else (ν * (1 - y ^ 2) ^ 2 / (2 * (1 + y ^ 2) * (1 - y ^ (4 * k + 2)))) *
      polyPjk ((r : ℕ) + 1) k y

private lemma centeredThetaMatrix_odd_eq_rowCirculant_cand {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : 0 < θ) (hν : 0 < ν) :
    centeredThetaMatrix (2 * k + 1) θ ν = Matrix.rowCirculant (oddCandFirstRow k θ ν) := by
  set m : ℕ := 2 * k + 1
  have hm : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1y4_pos : 0 < 1 - y ^ (4 * k + 2) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  set D : ℝ := (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) * θ
  have hD_ne : D ≠ 0 := (by dsimp [D]; positivity : 0 < D).ne'
  have htn_eq : θ * ν = 2 * y / (1 - y ^ 2) := by
    have h := yToCflScale_yParam hθ hν; rw [← hy_def, yToCflScale_apply] at h; exact h.symm
  have hmid_tn : (1 - y ^ 2) * (θ * ν / 2) = y := by rw [htn_eq]; field_simp [h1y2_pos.ne']
  have hnu_coeff : ν * (1 - y ^ 2) ^ 2 / (2 * (1 + y ^ 2) * (1 - y ^ (4 * k + 2))) =
      y * (1 - y ^ 2) / D := by
    dsimp only [D]; apply mul_left_cancel₀ hθ.ne'
    have h1 : θ * (ν * (1 - y ^ 2) ^ 2 / (2 * (1 + y ^ 2) * (1 - y ^ (4 * k + 2)))) =
        ((θ * ν) * (1 - y ^ 2) ^ 2) / (2 * (1 + y ^ 2) * (1 - y ^ (4 * k + 2))) := by ring
    rw [h1, htn_eq]; field_simp [h1y2_pos.ne', h1y4_pos.ne', hθ.ne']
  set c : Fin m → ℝ := oddCandFirstRow k θ ν
  have hc0 : D * c 0 = polyPL k θ y := by
    dsimp only [c, oddCandFirstRow]; simp only [← hy_def, Fin.val_zero, ↓reduceIte]
    exact mul_div_cancel₀ _ hD_ne
  have hc_ne : ∀ u : Fin m, (u : ℕ) ≠ 0 →
      D * c u = y * (1 - y ^ 2) * polyPjk ((u : ℕ) + 1) k y := by
    intro u hu; dsimp only [c, oddCandFirstRow]; simp only [← hy_def]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, hnu_coeff]; field_simp [hD_ne]
  have hc_scaled : ∀ u : Fin m, (u : ℕ) ≠ 0 →
      (θ * ν / 2) * (D * c u) = y ^ 2 * polyPjk ((u : ℕ) + 1) k y := by
    intro u hu; rw [hc_ne u hu, htn_eq]; field_simp [h1y2_pos.ne']
  refine centeredThetaMatrix_eq_rowCirculant_of_row_eq hm θ ν c fun r ↦ ?_
  set i1 : Fin m := ⟨1, by omega⟩
  set p : ℕ := 2 * k - 2
  set q : ℕ := 4 * k - 1
  have hy4k2 : y ^ (4 * k + 2) = y ^ 3 * y ^ q := by
    rw [← pow_add, show 3 + q = 4 * k + 2 by omega]
  have hy4k4 : y ^ (4 * k + 4) = y ^ 5 * y ^ q := by
    rw [← pow_add, show 5 + q = 4 * k + 4 by omega]
  by_cases hr0 : (r : ℕ) = 0
  · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq
    have hrm1 : ((0 - i1 : Fin m) : ℕ) = 2 * k := by
      rw [zero_sub, Fin.val_neg', show m - (i1 : ℕ) = 2 * k from rfl, Nat.mod_eq_of_lt (by omega)]
    have hrp1 : ((0 + i1 : Fin m) : ℕ) = 1 := by simp [i1]
    have hRHS0 : (if (0 : Fin m) = 0 then (1 : ℝ) else 0) +
        ((1 - θ) * ν) * centeredDiff2FirstRow m 0 = 1 := by simp [centeredDiff2FirstRow_apply]
    rw [hRHS0]; apply mul_left_cancel₀ hD_ne
    rw [show D * (c 0 - θ * ν / 2 * c (0 - i1) + θ * ν / 2 * c (0 + i1)) =
        D * c 0 - (θ * ν / 2 * (D * c (0 - i1))) + (θ * ν / 2 * (D * c (0 + i1))) by ring,
      hc0, hc_scaled (0 - i1) (by omega), hc_scaled (0 + i1) (by omega), hrm1, hrp1,
      polyPjk_two_mul_add_one hk y, polyPR_apply, polyPjk_apply, polyPL_apply]
    simp only [show 2 - 1 = 1 by rfl, show 4 * k + 2 - 2 = 4 * k by omega,
      show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k + 1 - 2 = 2 * k - 1 by omega,
      show 2 - 2 = 0 by rfl, pow_one, pow_zero]
    norm_num; dsimp only [D]; ring
  · have hr_ne0 : r ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
    by_cases hr1 : (r : ℕ) = 1
    · have hr_eq : r = i1 := Fin.ext hr1; subst hr_eq
      have hrp1 : ((i1 + i1 : Fin m) : ℕ) = 2 := by
        rw [Fin.val_add, show (i1 : ℕ) + (i1 : ℕ) = 2 by rfl, Nat.mod_eq_of_lt (by omega)]
      have hRHS1 : (if i1 = 0 then (1 : ℝ) else 0) + ((1 - θ) * ν) * centeredDiff2FirstRow m i1 =
          (1 - θ) * ν / 2 := by
        simp only [hr_ne0, ↓reduceIte, centeredDiff2FirstRow_eq_of_three_le hm,
          show (i1 : ℕ) = 1 from rfl]; ring
      rw [hRHS1, sub_self i1]
      apply mul_left_cancel₀ (mul_ne_zero hD_ne h1y2_pos.ne')
      have hLHS : (D * (1 - y ^ 2)) * (c i1 - θ * ν / 2 * c 0 + θ * ν / 2 * c (i1 + i1)) =
          (1 - y ^ 2) * (D * c i1) - ((1 - y ^ 2) * (θ * ν / 2)) * (D * c 0) +
            (1 - y ^ 2) * (θ * ν / 2 * (D * c (i1 + i1))) := by ring
      have hRHS : (D * (1 - y ^ 2)) * ((1 - θ) * ν / 2) =
          (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) * (1 - θ) * y := by
        dsimp only [D]; linear_combination (1 + y ^ 2) * (1 - y ^ (4 * k + 2)) * (1 - θ) * hmid_tn
      have hp2 : polyPjk 2 k y = -(y * y ^ q) + y ^ 3 * y ^ p + y * y ^ p + 1 := by
        rw [polyPjk_apply, show 2 - 1 = 1 by rfl, show 4 * k + 2 - 2 = 1 + q by omega,
          show 2 * k - 1 + 2 = 3 + p by omega, show 2 * k + 1 - 2 = 1 + p by omega,
          show 2 - 2 = 0 by rfl, pow_add, pow_add, pow_add, pow_one, pow_zero]; ring
      have hp3 : polyPjk 3 k y = y ^ q + y ^ 4 * y ^ p - y ^ p + y := by
        rw [polyPjk_apply, show 3 - 1 = 2 by rfl, show 4 * k + 2 - 3 = q by omega,
          show 2 * k - 1 + 3 = 4 + p by omega, show 2 * k + 1 - 3 = p by omega,
          show 3 - 2 = 1 by rfl, pow_add, pow_one]; ring
      rw [hLHS, hc_ne i1 (by simp [i1]), hmid_tn, hc0, hc_scaled (i1 + i1) (by omega), hrp1,
        show (i1 : ℕ) + 1 = 2 by rfl, hRHS, polyPL_apply, hp2, hp3, hy4k2, hy4k4]; ring
    · by_cases hr2k : (r : ℕ) = 2 * k
      · have hrm1 : ((r - i1 : Fin m) : ℕ) = 2 * k - 1 := by
          rw [Fin.val_sub, show m - (i1 : ℕ) + (r : ℕ) = (2 * k - 1) + m by dsimp [m, i1]; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hrp1 : r + i1 = 0 := Fin.ext (by
          rw [Fin.val_add, show (r : ℕ) + (i1 : ℕ) = m by dsimp [m, i1]; omega, Nat.mod_self,
            Fin.val_zero])
        have hRHS2k : (if r = 0 then (1 : ℝ) else 0) + ((1 - θ) * ν) * centeredDiff2FirstRow m r =
            -((1 - θ) * ν / 2) := by
          simp only [hr_ne0, ↓reduceIte, centeredDiff2FirstRow_eq_of_three_le hm, hr1,
            show (r : ℕ) + 1 = m by omega]; ring
        rw [hRHS2k, hrp1]
        apply mul_left_cancel₀ (mul_ne_zero hD_ne h1y2_pos.ne')
        have hLHS : (D * (1 - y ^ 2)) * (c r - θ * ν / 2 * c (r - i1) + θ * ν / 2 * c 0) =
            (1 - y ^ 2) * (D * c r) - (1 - y ^ 2) * (θ * ν / 2 * (D * c (r - i1))) +
              ((1 - y ^ 2) * (θ * ν / 2)) * (D * c 0) := by ring
        have hRHS : (D * (1 - y ^ 2)) * (-((1 - θ) * ν / 2)) =
            -((1 + y ^ 2) * (1 - y ^ (4 * k + 2)) * (1 - θ) * y) := by
          dsimp only [D]
          linear_combination -((1 + y ^ 2) * (1 - y ^ (4 * k + 2)) * (1 - θ)) * hmid_tn
        have hpR : polyPR k y = y * y ^ q + y ^ 3 * y ^ p + y * y ^ p - 1 := by
          rw [polyPR_apply, show 4 * k = 1 + q by omega, show 2 * k + 1 = 3 + p by omega,
            show 2 * k - 1 = 1 + p by omega, pow_add, pow_add, pow_add, pow_one]
        have hp2k : polyPjk (2 * k) k y = -(y ^ 4 * y ^ p) + y ^ q + y + y ^ p := by
          rw [polyPjk_apply, Odd.neg_one_pow ⟨k - 1, by omega⟩,
            show 4 * k + 2 - 2 * k = 4 + p by omega, show 2 * k - 1 + 2 * k = q by omega,
            Even.neg_one_pow ⟨k, by omega⟩, show 2 * k + 1 - 2 * k = 1 by omega, pow_one,
            show 2 * k - 2 = p by rfl, pow_add]; ring
        rw [hLHS, hc_ne r hr0, hc_scaled (r - i1) (by omega), hmid_tn, hc0, hr2k, hrm1,
          show 2 * k - 1 + 1 = 2 * k by omega, polyPjk_two_mul_add_one hk y, hRHS, polyPL_apply,
          hpR, hp2k, hy4k2, hy4k4]; ring
      · have hr_lt : (r : ℕ) < 2 * k + 1 := r.isLt
        have hrm1 : ((r - i1 : Fin m) : ℕ) = (r : ℕ) - 1 := by
          rw [Fin.val_sub, show m - (i1 : ℕ) + (r : ℕ) = ((r : ℕ) - 1) + m by dsimp [m, i1]; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hrp1 : ((r + i1 : Fin m) : ℕ) = (r : ℕ) + 1 := by
          rw [Fin.val_add, show (r : ℕ) + (i1 : ℕ) = (r : ℕ) + 1 by rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hRHSr : (if r = 0 then (1 : ℝ) else 0) + ((1 - θ) * ν) * centeredDiff2FirstRow m r =
            0 := by
          simp only [hr_ne0, ↓reduceIte, centeredDiff2FirstRow_eq_of_three_le hm, hr1,
            show (r : ℕ) + 1 ≠ m by omega]; ring
        rw [hRHSr]; apply mul_left_cancel₀ hD_ne
        rw [mul_zero, show D * (c r - θ * ν / 2 * c (r - i1) + θ * ν / 2 * c (r + i1)) =
            D * c r - θ * ν / 2 * (D * c (r - i1)) + θ * ν / 2 * (D * c (r + i1)) by ring,
          hc_ne r hr0, hc_scaled (r - i1) (by omega), hc_scaled (r + i1) (by omega), hrm1, hrp1,
          show (r : ℕ) - 1 + 1 = (r : ℕ) by omega]
        exact polyPjk_three_term_identity (by omega) (by omega) y

/-- Explicit rational formula in `y = yParam θ ν` for the top-left entry `M_{1, 1}` when
`m = 2k + 1` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem centeredThetaMatrix_odd_zero_zero_eq {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ)
    (hν : 0 < ν) :
    centeredThetaMatrix (2 * k + 1) θ ν 0 0 =
      polyPL k θ (yParam θ ν) /
        ((1 + (yParam θ ν) ^ 2) * (1 - (yParam θ ν) ^ (4 * k + 2)) * θ) := by
  rw [centeredThetaMatrix_odd_eq_rowCirculant_cand hk hθ hν, Matrix.rowCirculant_apply, sub_zero]
  simp [oddCandFirstRow]

/-- Explicit sparse-polynomial formula in `y = yParam θ ν` for the off-diagonal first-row entries
`M_{1, j}` (`2 ≤ j ≤ 2k + 1`) when `m = 2k + 1` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem centeredThetaMatrix_odd_firstRow_eq {k j : ℕ} (hk : 1 ≤ k) (hj1 : 2 ≤ j)
    (hj2 : j ≤ 2 * k + 1) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩ =
      (ν * (1 - (yParam θ ν) ^ 2) ^ 2 /
          (2 * (1 + (yParam θ ν) ^ 2) * (1 - (yParam θ ν) ^ (4 * k + 2)))) *
        polyPjk j k (yParam θ ν) := by
  rw [centeredThetaMatrix_odd_eq_rowCirculant_cand hk hθ hν, Matrix.rowCirculant_apply, sub_zero]
  dsimp only [oddCandFirstRow]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : j - 1 ≠ 0), show j - 1 + 1 = j by omega]

/-- Explicit closed form of `numPolyP 1 k θ ν` in terms of `polyPL` and `yParam θ ν` (`1 ≤ k`,
`0 < θ`, `0 < ν`). -/
theorem numPolyP_one_eq {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 1 k θ ν =
      polyPL k θ (yParam θ ν) /
        ((1 + (yParam θ ν) ^ 2) * (1 - (yParam θ ν) ^ 2) ^ (2 * k + 1) * θ) := by
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1y4 : 0 < 1 - y ^ (4 * k + 2) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  rw [numPolyP_eq_of_mem le_rfl (by omega), show (⟨1 - 1, _⟩ : Fin (2 * k + 1)) = 0 from rfl,
    detPolyD_eq_yParam hk hθ hν, centeredThetaMatrix_odd_zero_zero_eq hk hθ hν]
  simp only [← hy_def]; field_simp [h1y2.ne', h1y4.ne', hθ.ne']

/-- Explicit closed form of `numPolyP j k θ ν` for `2 ≤ j ≤ 2k + 1` in terms of `polyPjk` and
`yParam θ ν` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem numPolyP_eq {k j : ℕ} (hk : 1 ≤ k) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 * k + 1) {θ ν : ℝ}
    (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP j k θ ν =
      (ν * (1 - (yParam θ ν) ^ 2) ^ (1 - 2 * (k : ℤ)) / (2 * (1 + (yParam θ ν) ^ 2))) *
        polyPjk j k (yParam θ ν) := by
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2 : (1 - y ^ 2) ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1y4 : (1 - y ^ (4 * k + 2)) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))).ne'
  have hzpow : (1 - y ^ 2) ^ (1 - 2 * (k : ℤ)) = (1 - y ^ 2) ^ 2 / (1 - y ^ 2) ^ (2 * k + 1) := by
    rw [← zpow_natCast (1 - y ^ 2) 2, ← zpow_natCast (1 - y ^ 2) (2 * k + 1), ← zpow_sub₀ h1y2]
    congr 1; omega
  rw [numPolyP_eq_of_mem (by omega) hj2, detPolyD_eq_yParam hk hθ hν,
    centeredThetaMatrix_odd_firstRow_eq hk hj1 hj2 hθ hν]
  simp only [← hy_def]; rw [hzpow]; field_simp [h1y2, h1y4]

/-- Explicit closed form of `numPolyP 2 k θ ν` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem numPolyP_two_eq {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 2 k θ ν =
      ν * (1 - (yParam θ ν) ^ 2) ^ (1 - 2 * (k : ℤ)) *
        (1 + (yParam θ ν) ^ (2 * k - 1) + (yParam θ ν) ^ (2 * k + 1) - (yParam θ ν) ^ (4 * k)) /
        (2 * (1 + (yParam θ ν) ^ 2)) := by
  rw [numPolyP_eq hk le_rfl (by omega) hθ hν, polyPjk_apply]
  simp only [show 2 - 1 = 1 by rfl, show 4 * k + 2 - 2 = 4 * k by omega,
    show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k + 1 - 2 = 2 * k - 1 by omega,
    show 2 - 2 = 0 by rfl, pow_one, pow_zero]
  norm_num; ring

/-- Explicit closed form of `numPolyP 3 k θ ν` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem numPolyP_three_eq {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 3 k θ ν =
      ν * (1 - (yParam θ ν) ^ 2) ^ (1 - 2 * (k : ℤ)) *
        (yParam θ ν - (yParam θ ν) ^ (2 * k - 2) + (yParam θ ν) ^ (2 * k + 2) +
          (yParam θ ν) ^ (4 * k - 1)) /
        (2 * (1 + (yParam θ ν) ^ 2)) := by
  rw [numPolyP_eq hk (by omega) (by omega) hθ hν, polyPjk_apply]
  simp only [show 3 - 1 = 2 by rfl, show 4 * k + 2 - 3 = 4 * k - 1 by omega,
    show 2 * k - 1 + 3 = 2 * k + 2 by omega, show 2 * k + 1 - 3 = 2 * k - 2 by omega,
    show 3 - 2 = 1 by rfl, pow_one]
  norm_num; ring

/-- **Trigonometric-sparse identity for the top-left entry**: equates the complex discrete Fourier
average, `M_{1, 1}`, `𝓟_{1, k} / 𝓓_k`, and the sparse rational function in `y = yParam θ ν` for
`1 ≤ k`, `0 < θ`, and `0 < ν`. -/
theorem corollary1_top_left_identity {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    (1 / ((2 * k + 1 : ℕ) : ℂ)) *
        (∑ ℓ : Fin (2 * k + 1),
          (1 + Complex.I * (1 - (θ : ℂ)) * (ν : ℂ) *
              (Real.sin (fourierAngle (2 * k + 1) ℓ) : ℂ)) /
            (1 - Complex.I * (θ : ℂ) * (ν : ℂ) *
              (Real.sin (fourierAngle (2 * k + 1) ℓ) : ℂ))) =
        (centeredThetaMatrix (2 * k + 1) θ ν 0 0 : ℂ) ∧
      centeredThetaMatrix (2 * k + 1) θ ν 0 0 = numPolyP 1 k θ ν / detPolyD k θ ν ∧
      numPolyP 1 k θ ν / detPolyD k θ ν =
        (-θ * (yParam θ ν) ^ (4 * k + 4) - (θ - 2) * (yParam θ ν) ^ (4 * k + 2) +
            (θ - 2) * (yParam θ ν) ^ 2 + θ) /
          ((1 + (yParam θ ν) ^ 2) * (1 - (yParam θ ν) ^ (4 * k + 2)) * θ) := by
  have hm : 3 ≤ 2 * k + 1 := by omega
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have h2 := centeredThetaMatrix_odd_eq_numPolyP_div_detPolyD (j := 1) (k := k) le_rfl (by omega)
    θ ν
  refine ⟨?_, h2, ?_⟩
  · rw [centeredThetaMatrix_firstRow_ofReal hm θ ν 0]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [thetaStabilityFun_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one]
    congr 1 <;> ring
  · rw [← h2, show (⟨1 - 1, _⟩ : Fin (2 * k + 1)) = 0 from rfl,
      centeredThetaMatrix_odd_zero_zero_eq hk hθ hν, polyPL_apply]

/-- **Trigonometric-sparse identity for the off-diagonal first-row entries**: equates the complex
discrete Fourier sum, `M_{1, j}`, `𝓟_{j, k} / 𝓓_k`, and the sparse fewnomial expression in
`y = yParam θ ν` for `1 ≤ k`, `2 ≤ j ≤ 2k + 1`, `0 < θ`, and `0 < ν`. -/
theorem corollary1_other_entries_identity {k j : ℕ} (hk : 1 ≤ k) (hj1 : 2 ≤ j)
    (hj2 : j ≤ 2 * k + 1) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    (1 / ((2 * k + 1 : ℕ) : ℂ)) *
        (∑ ℓ : Fin (2 * k + 1),
          ((1 + Complex.I * (1 - (θ : ℂ)) * (ν : ℂ) *
              (Real.sin (fourierAngle (2 * k + 1) ℓ) : ℂ)) /
            (1 - Complex.I * (θ : ℂ) * (ν : ℂ) *
              (Real.sin (fourierAngle (2 * k + 1) ℓ) : ℂ))) *
            Complex.exp (-Complex.I * ((j - 1 : ℕ) : ℂ) *
              (fourierAngle (2 * k + 1) ℓ : ℂ))) =
        (centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩ : ℂ) ∧
      centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩ =
        numPolyP j k θ ν / detPolyD k θ ν ∧
      numPolyP j k θ ν / detPolyD k θ ν =
        (ν * (1 - (yParam θ ν) ^ 2) ^ 2 /
            (2 * (1 + (yParam θ ν) ^ 2) * (1 - (yParam θ ν) ^ (4 * k + 2)))) *
          ((-1 : ℝ) ^ (j - 1) * (yParam θ ν) ^ (4 * k + 2 - j) +
            (yParam θ ν) ^ (2 * k - 1 + j) +
            (-1 : ℝ) ^ j * (yParam θ ν) ^ (2 * k + 1 - j) +
            (yParam θ ν) ^ (j - 2)) := by
  have hm : 3 ≤ 2 * k + 1 := by omega
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have h2 := centeredThetaMatrix_odd_eq_numPolyP_div_detPolyD (by omega : 1 ≤ j) hj2 θ ν
  refine ⟨?_, h2, ?_⟩
  · rw [centeredThetaMatrix_firstRow_ofReal hm θ ν ⟨j - 1, by omega⟩]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [thetaStabilityFun_apply]; congr 1; congr 1 <;> ring
  · rw [← h2, centeredThetaMatrix_odd_firstRow_eq hk hj1 hj2 hθ hν, polyPjk_apply]

/-- **Trigonometric product and radical/rational determinant identity**: equates the discrete
Fourier eigenvalue product, `𝓓_k`, the radical expression in `θ ν`, and the rational expression in
`y = yParam θ ν` for `1 ≤ k`, `0 < θ`, and `0 < ν`. -/
theorem corollary1_det_prod_identity {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    (∏ ℓ : Fin (2 * k + 1),
        (1 - Complex.I * (θ : ℂ) * (ν : ℂ) *
          (Real.sin (fourierAngle (2 * k + 1) ℓ) : ℂ))) =
        (detPolyD k θ ν : ℂ) ∧
      detPolyD k θ ν =
        ((Real.sqrt (1 + θ ^ 2 * ν ^ 2) + 1) / 2) ^ (2 * k + 1) -
          ((Real.sqrt (1 + θ ^ 2 * ν ^ 2) - 1) / 2) ^ (2 * k + 1) ∧
      ((Real.sqrt (1 + θ ^ 2 * ν ^ 2) + 1) / 2) ^ (2 * k + 1) -
          ((Real.sqrt (1 + θ ^ 2 * ν ^ 2) - 1) / 2) ^ (2 * k + 1) =
        (1 - (yParam θ ν) ^ (4 * k + 2)) / ((1 - (yParam θ ν) ^ 2) ^ (2 * k + 1)) :=
  ⟨(detPolyD_ofReal_eq_prod_trig hk θ ν).symm, detPolyD_eq_mu_radical k θ ν,
    (detPolyD_eq_mu_radical k θ ν).symm.trans (detPolyD_eq_yParam hk hθ hν)⟩

/-! ### 5. Explicit small-grid first rows, initial conditions, and linear recursions -/

private lemma centeredThetaMatrix_firstRow_eq_of_row_eq {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (θ ν : ℝ) (c : Fin m → ℝ)
    (hrow : ∀ r : Fin m,
      c r - (θ * ν / 2) * c (r - ⟨1, by omega⟩) + (θ * ν / 2) * c (r + ⟨1, by omega⟩) =
        (if r = 0 then (1 : ℝ) else 0) + ((1 - θ) * ν) * centeredDiff2FirstRow m r) :
    (fun j : Fin m ↦ centeredThetaMatrix m θ ν 0 j) = c := by
  have hM := centeredThetaMatrix_eq_rowCirculant_of_row_eq hm θ ν c hrow
  funext j; rw [hM, Matrix.rowCirculant_apply, sub_zero]

/-- Explicit rational first row of `centeredThetaMatrix 3 θ ν` for all `θ, ν : ℝ`. -/
theorem centeredThetaMatrix_three_firstRow (θ ν : ℝ) :
    (fun j : Fin 3 ↦ centeredThetaMatrix 3 θ ν 0 j) =
      (1 / (3 * θ ^ 2 * ν ^ 2 / 4 + 1)) •
        ![3 * θ ^ 2 * ν ^ 2 / 4 - θ * ν ^ 2 / 2 + 1,
          θ * ν ^ 2 / 4 + ν / 2,
          θ * ν ^ 2 / 4 - ν / 2] := by
  have hd_ne : 3 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  refine centeredThetaMatrix_firstRow_eq_of_row_eq (by omega) θ ν _ fun r ↦ ?_
  fin_cases r <;>
    · simp only [centeredDiff2FirstRow_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num; field_simp [hd_ne]; ring

/-- Explicit rational first row of `centeredThetaMatrix 5 θ ν` for all `θ, ν : ℝ`. -/
theorem centeredThetaMatrix_five_firstRow (θ ν : ℝ) :
    (fun j : Fin 5 ↦ centeredThetaMatrix 5 θ ν 0 j) =
      (1 / (5 * θ ^ 4 * ν ^ 4 / 16 + 5 * θ ^ 2 * ν ^ 2 / 4 + 1)) •
        ![5 * θ ^ 4 * ν ^ 4 / 16 - θ ^ 3 * ν ^ 4 / 4 + 5 * θ ^ 2 * ν ^ 2 / 4 - θ * ν ^ 2 / 2 + 1,
          θ ^ 3 * ν ^ 4 / 16 + θ ^ 2 * ν ^ 3 / 4 + ν / 2,
          θ ^ 3 * ν ^ 4 / 16 - θ ^ 2 * ν ^ 3 / 8 + θ * ν ^ 2 / 4,
          θ ^ 3 * ν ^ 4 / 16 + θ ^ 2 * ν ^ 3 / 8 + θ * ν ^ 2 / 4,
          θ ^ 3 * ν ^ 4 / 16 - θ ^ 2 * ν ^ 3 / 4 - ν / 2] := by
  have hd_ne : 5 * θ ^ 4 * ν ^ 4 / 16 + 5 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  refine centeredThetaMatrix_firstRow_eq_of_row_eq (by omega) θ ν _ fun r ↦ ?_
  fin_cases r <;>
    · simp only [centeredDiff2FirstRow_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num; field_simp [hd_ne]; ring

/-- Initial condition `𝓓_1 = 1 + 3 μ / 4` for all `θ, ν : ℝ`. -/
theorem detPolyD_one (θ ν : ℝ) : detPolyD 1 θ ν = 1 + 3 * muParam θ ν / 4 := by
  have hsq : Real.sqrt (1 + θ ^ 2 * ν ^ 2) ^ 2 = 1 + θ ^ 2 * ν ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [detPolyD_eq_mu_radical, muParam_apply]; linear_combination (3 / 4 : ℝ) * hsq

/-- Initial condition `𝓓_2 = 1 + 5 μ / 4 + 5 μ² / 16` for all `θ, ν : ℝ`. -/
theorem detPolyD_two (θ ν : ℝ) :
    detPolyD 2 θ ν = 1 + 5 * muParam θ ν / 4 + 5 * (muParam θ ν) ^ 2 / 16 := by
  set s : ℝ := Real.sqrt (1 + θ ^ 2 * ν ^ 2)
  have hsq : s ^ 2 = 1 + θ ^ 2 * ν ^ 2 := Real.sq_sqrt (by positivity)
  rw [detPolyD_eq_mu_radical, muParam_apply]
  linear_combination ((5 * s ^ 2 + 5 * (1 + θ ^ 2 * ν ^ 2) + 10) / 16) * hsq

/-- Initial condition `𝓟_{1, 1} = 1 + 3 μ / 4 - (μ / θ) / 2` for `θ ≠ 0`. -/
theorem numPolyP_one_one {θ : ℝ} (hθ : θ ≠ 0) (ν : ℝ) :
    numPolyP 1 1 θ ν = 1 + 3 * muParam θ ν / 4 - (muParam θ ν / θ) / 2 := by
  have hd_ne : 3 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  rw [numPolyP_eq_of_mem le_rfl (by omega), show (⟨1 - 1, _⟩ : Fin 3) = 0 from rfl,
    detPolyD_one, congrFun (centeredThetaMatrix_three_firstRow θ ν) 0, muParam_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; field_simp [hd_ne, hθ]; ring

/-- Initial condition `𝓟_{1, 2} = 1 + 5 μ / 4 + 5 μ² / 16 - (μ / θ) / 2 - (μ² / θ) / 4` for
`θ ≠ 0`. -/
theorem numPolyP_one_two {θ : ℝ} (hθ : θ ≠ 0) (ν : ℝ) :
    numPolyP 1 2 θ ν =
      1 + 5 * muParam θ ν / 4 + 5 * (muParam θ ν) ^ 2 / 16 -
        (muParam θ ν / θ) / 2 - ((muParam θ ν) ^ 2 / θ) / 4 := by
  have hd_ne : 5 * θ ^ 4 * ν ^ 4 / 16 + 5 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  rw [numPolyP_eq_of_mem le_rfl (by omega), show (⟨1 - 1, _⟩ : Fin 5) = 0 from rfl,
    detPolyD_two, congrFun (centeredThetaMatrix_five_firstRow θ ν) 0, muParam_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; field_simp [hd_ne, hθ]; ring

private lemma rpow_three_halves_muParam {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) :
    (muParam θ ν) ^ ((3 : ℝ) / 2) = (θ * ν) ^ 3 := by
  rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul (muParam_nonneg θ ν),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, sqrt_muParam hθ hν]

private lemma rpow_five_halves_muParam {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) :
    (muParam θ ν) ^ ((5 : ℝ) / 2) = (θ * ν) ^ 5 := by
  rw [show ((5 : ℝ) / 2) = (1 / 2 : ℝ) * (5 : ℕ) by norm_num, Real.rpow_mul (muParam_nonneg θ ν),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, sqrt_muParam hθ hν]

/-- Initial condition `𝓟_{2, 1} = (1 / 2 + √μ / 4) ν` for `0 ≤ θ` and `0 ≤ ν`. -/
theorem numPolyP_two_one {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) :
    numPolyP 2 1 θ ν = (1 / 2 + Real.sqrt (muParam θ ν) / 4) * ν := by
  have hd_ne : 3 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  rw [numPolyP_eq_of_mem (by omega) (by omega), show (⟨2 - 1, _⟩ : Fin 3) = 1 from rfl,
    detPolyD_one, congrFun (centeredThetaMatrix_three_firstRow θ ν) 1, sqrt_muParam hθ hν,
    muParam_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [hd_ne]; ring

/-- Initial condition `𝓟_{2, 2} = (1 / 2 + μ / 4 + μ^{3/2} / 16) ν` for `0 ≤ θ` and `0 ≤ ν`. -/
theorem numPolyP_two_two {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) :
    numPolyP 2 2 θ ν =
      (1 / 2 + muParam θ ν / 4 + (muParam θ ν) ^ ((3 : ℝ) / 2) / 16) * ν := by
  have hd_ne : 5 * θ ^ 4 * ν ^ 4 / 16 + 5 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  rw [numPolyP_eq_of_mem (by omega) (by omega), show (⟨2 - 1, _⟩ : Fin 5) = 1 from rfl,
    detPolyD_two, congrFun (centeredThetaMatrix_five_firstRow θ ν) 1,
    rpow_three_halves_muParam hθ hν, muParam_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [hd_ne]; ring

/-- Initial condition `𝓟_{2, 3} = (1 / 2 + μ / 2 + 3 μ² / 32 + μ^{5/2} / 64) ν` for `0 < θ` and
`0 < ν`. -/
theorem numPolyP_two_three {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 2 3 θ ν =
      (1 / 2 + muParam θ ν / 2 + 3 * (muParam θ ν) ^ 2 / 32 +
        (muParam θ ν) ^ ((5 : ℝ) / 2) / 64) * ν := by
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have htn : θ * ν = 2 * y / (1 - y ^ 2) := by
    have h := yToCflScale_yParam hθ hν; rw [← hy_def, yToCflScale_apply] at h; exact h.symm
  have hmu : muParam θ ν = (2 * y / (1 - y ^ 2)) ^ 2 := by
    rw [muParam_apply, show θ ^ 2 * ν ^ 2 = (θ * ν) ^ 2 by ring, htn]
  have hzpow : (1 - y ^ 2) ^ (1 - 2 * ((3 : ℕ) : ℤ)) = 1 / (1 - y ^ 2) ^ 5 := by
    rw [show (1 - 2 * ((3 : ℕ) : ℤ)) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [numPolyP_two_eq (by omega) hθ hν, rpow_five_halves_muParam hθ.le hν.le, hmu, htn]
  simp only [← hy_def]; rw [hzpow]; field_simp [h1y2]; ring

/-- Initial condition `𝓟_{3, 1} = (-1 / 2 + √μ / 4) ν` for `0 ≤ θ` and `0 ≤ ν`. -/
theorem numPolyP_three_one {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) :
    numPolyP 3 1 θ ν = (-1 / 2 + Real.sqrt (muParam θ ν) / 4) * ν := by
  have hd_ne : 3 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  rw [numPolyP_eq_of_mem (by omega) (by omega), show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl,
    detPolyD_one, congrFun (centeredThetaMatrix_three_firstRow θ ν) 2, sqrt_muParam hθ hν,
    muParam_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val]; field_simp [hd_ne]; ring

/-- Initial condition `𝓟_{3, 2} = (√μ / 4 - μ / 8 + μ^{3/2} / 16) ν` for `0 ≤ θ` and `0 ≤ ν`. -/
theorem numPolyP_three_two {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) :
    numPolyP 3 2 θ ν =
      (Real.sqrt (muParam θ ν) / 4 - muParam θ ν / 8 +
        (muParam θ ν) ^ ((3 : ℝ) / 2) / 16) * ν := by
  have hd_ne : 5 * θ ^ 4 * ν ^ 4 / 16 + 5 * θ ^ 2 * ν ^ 2 / 4 + 1 ≠ 0 := by positivity
  rw [numPolyP_eq_of_mem (by omega) (by omega), show (⟨3 - 1, _⟩ : Fin 5) = 2 from rfl,
    detPolyD_two, congrFun (centeredThetaMatrix_five_firstRow θ ν) 2, sqrt_muParam hθ hν,
    rpow_three_halves_muParam hθ hν, muParam_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val]; field_simp [hd_ne]; ring

/-- Initial condition `𝓟_{3, 3} = (√μ / 4 - μ² / 32 + 3 μ^{3/2} / 16 + μ^{5/2} / 64) ν` for
`0 < θ` and `0 < ν`. -/
theorem numPolyP_three_three {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 3 3 θ ν =
      (Real.sqrt (muParam θ ν) / 4 - (muParam θ ν) ^ 2 / 32 +
        3 * (muParam θ ν) ^ ((3 : ℝ) / 2) / 16 +
        (muParam θ ν) ^ ((5 : ℝ) / 2) / 64) * ν := by
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have htn : θ * ν = 2 * y / (1 - y ^ 2) := by
    have h := yToCflScale_yParam hθ hν; rw [← hy_def, yToCflScale_apply] at h; exact h.symm
  have hmu : muParam θ ν = (2 * y / (1 - y ^ 2)) ^ 2 := by
    rw [muParam_apply, show θ ^ 2 * ν ^ 2 = (θ * ν) ^ 2 by ring, htn]
  have hzpow : (1 - y ^ 2) ^ (1 - 2 * ((3 : ℕ) : ℤ)) = 1 / (1 - y ^ 2) ^ 5 := by
    rw [show (1 - 2 * ((3 : ℕ) : ℤ)) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [numPolyP_three_eq (by omega) hθ hν, sqrt_muParam hθ.le hν.le,
    rpow_three_halves_muParam hθ.le hν.le, rpow_five_halves_muParam hθ.le hν.le, hmu, htn]
  simp only [← hy_def]; rw [hzpow]; field_simp [h1y2]; ring

private lemma second_order_kappa_rec {μ : ℝ} (hμ : 0 ≤ μ) (A B : ℝ) (k : ℕ) :
    (A * (kappaPlus μ) ^ (k + 2) + B * (kappaMinus μ) ^ (k + 2)) =
      (1 + μ / 2) * (A * (kappaPlus μ) ^ (k + 1) + B * (kappaMinus μ) ^ (k + 1)) -
        μ ^ 2 / 16 * (A * (kappaPlus μ) ^ k + B * (kappaMinus μ) ^ k) := by
  rw [pow_add (kappaPlus μ) k 2, pow_add (kappaPlus μ) k 1, pow_one,
    pow_add (kappaMinus μ) k 2, pow_add (kappaMinus μ) k 1, pow_one]
  linear_combination (A * (kappaPlus μ) ^ k) * kappaPlus_root hμ +
    (B * (kappaMinus μ) ^ k) * kappaMinus_root hμ

/-- Second-order linear recursion `𝓓_{k+2} = (1 + μ / 2) 𝓓_{k+1} - (μ² / 16) 𝓓_k` for the
determinants `detPolyD`, valid for all `k : ℕ` and `θ, ν : ℝ`. -/
theorem detPolyD_rec (k : ℕ) (θ ν : ℝ) :
    detPolyD (k + 2) θ ν =
      (1 + muParam θ ν / 2) * detPolyD (k + 1) θ ν -
        (muParam θ ν) ^ 2 / 16 * detPolyD k θ ν := by
  set μ : ℝ := muParam θ ν
  set a : ℝ := (Real.sqrt (1 + μ) + 1) / 2
  set b : ℝ := (Real.sqrt (1 + μ) - 1) / 2
  have ha2 : a ^ 2 = kappaPlus μ := by rw [kappaPlus_apply]
  have hb2 : b ^ 2 = kappaMinus μ := by rw [kappaMinus_apply]
  have hform : ∀ m : ℕ, detPolyD m θ ν = a * (kappaPlus μ) ^ m - b * (kappaMinus μ) ^ m :=
    fun m ↦ by
      rw [detPolyD_eq_mu_radical, ← muParam_apply, pow_add a (2 * m) 1, pow_one, mul_comm (a ^ _),
        pow_mul, ha2, pow_add b (2 * m) 1, pow_one, mul_comm (b ^ _), pow_mul, hb2]
  rw [hform (k + 2), hform (k + 1), hform k]
  simpa only [neg_mul, ← sub_eq_add_neg] using
    second_order_kappa_rec (muParam_nonneg θ ν) a (-b) k

private lemma kappaPlus_eq_yParam {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    kappaPlus (muParam θ ν) = 1 / (1 - (yParam θ ν) ^ 2) ^ 2 := by
  have hy := yParam_mem_Ioo hθ hν
  have h1y2 : 1 - (yParam θ ν) ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  rw [kappaPlus_apply, muParam_apply, sqrt_one_add_muParam_eq_yParam hθ hν]
  field_simp [h1y2]; ring

private lemma kappaMinus_eq_yParam {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    kappaMinus (muParam θ ν) = (yParam θ ν) ^ 4 / (1 - (yParam θ ν) ^ 2) ^ 2 := by
  have hy := yParam_mem_Ioo hθ hν
  have h1y2 : 1 - (yParam θ ν) ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  rw [kappaMinus_apply, muParam_apply, sqrt_one_add_muParam_eq_yParam hθ hν]
  field_simp [h1y2]; ring

/-- Second-order linear recursion
`𝓟_{1, k+2} = (1 + μ / 2) 𝓟_{1, k+1} - (μ² / 16) 𝓟_{1, k}` for `1 ≤ k`, `0 < θ`, and `0 < ν`. -/
theorem numPolyP_one_rec {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 1 (k + 2) θ ν =
      (1 + muParam θ ν / 2) * numPolyP 1 (k + 1) θ ν -
        (muParam θ ν) ^ 2 / 16 * numPolyP 1 k θ ν := by
  set y : ℝ := yParam θ ν with hy_def
  set μ : ℝ := muParam θ ν
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  set C : ℝ := 1 / ((1 + y ^ 2) * (1 - y ^ 2) * θ)
  set A : ℝ := C * ((θ - 2) * y ^ 2 + θ)
  set B : ℝ := C * (-θ * y ^ 4 - (θ - 2) * y ^ 2)
  have hform : ∀ m : ℕ, 1 ≤ m → numPolyP 1 m θ ν =
      A * (kappaPlus μ) ^ m + B * (kappaMinus μ) ^ m := fun m hm ↦ by
    rw [numPolyP_one_eq hm hθ hν, polyPL_apply, kappaPlus_eq_yParam hθ hν,
      kappaMinus_eq_yParam hθ hν]
    simp only [← hy_def]
    rw [div_pow, div_pow, one_pow, ← pow_mul (y : ℝ) 4 m, ← pow_mul (1 - y ^ 2) 2 m]
    dsimp only [A, B, C]
    have h4m4 : y ^ (4 * m + 4) = y ^ 4 * y ^ (4 * m) := by rw [← pow_add]; congr 1; omega
    have h4m2 : y ^ (4 * m + 2) = y ^ 2 * y ^ (4 * m) := by rw [← pow_add]; congr 1; omega
    rw [h4m4, h4m2, pow_succ' (1 - y ^ 2) (2 * m)]; field_simp [h1y2, hθ.ne']; ring
  rw [hform (k + 2) (by omega), hform (k + 1) (by omega), hform k hk]
  exact second_order_kappa_rec (muParam_nonneg θ ν) A B k

/-- Characteristic polynomial factorization
`κ³ - κ² (1 + 3 μ / 4) + κ (μ / 4 + 3 μ² / 16) - μ³ / 64`
`= (κ - μ / 4) (κ² - κ (1 + μ / 2) + μ² / 16)` for the third-order `k`-recursion of `𝓟_{j, k}`. -/
theorem charPoly_numPolyP_factor (μ κ : ℝ) :
    κ ^ 3 - κ ^ 2 * (1 + 3 * μ / 4) + κ * (μ / 4 + 3 * μ ^ 2 / 16) - μ ^ 3 / 64 =
      (κ - μ / 4) * (κ ^ 2 - κ * (1 + μ / 2) + μ ^ 2 / 16) := by ring

private lemma third_order_kappa_rec {μ : ℝ} (hμ : 0 ≤ μ) (A B E : ℝ) (k : ℕ) :
    (A * (kappaPlus μ) ^ (k + 3) + B * (kappaMinus μ) ^ (k + 3) + E * (μ / 4) ^ (k + 3)) =
      (1 + 3 * μ / 4) *
          (A * (kappaPlus μ) ^ (k + 2) + B * (kappaMinus μ) ^ (k + 2) + E * (μ / 4) ^ (k + 2)) -
        (μ / 4 + 3 * μ ^ 2 / 16) *
          (A * (kappaPlus μ) ^ (k + 1) + B * (kappaMinus μ) ^ (k + 1) + E * (μ / 4) ^ (k + 1)) +
        μ ^ 3 / 64 *
          (A * (kappaPlus μ) ^ k + B * (kappaMinus μ) ^ k + E * (μ / 4) ^ k) := by
  have hr1 : (kappaPlus μ) ^ 3 - (kappaPlus μ) ^ 2 * (1 + 3 * μ / 4) +
      kappaPlus μ * (μ / 4 + 3 * μ ^ 2 / 16) - μ ^ 3 / 64 = 0 := by
    rw [charPoly_numPolyP_factor, kappaPlus_root hμ, mul_zero]
  have hr2 : (kappaMinus μ) ^ 3 - (kappaMinus μ) ^ 2 * (1 + 3 * μ / 4) +
      kappaMinus μ * (μ / 4 + 3 * μ ^ 2 / 16) - μ ^ 3 / 64 = 0 := by
    rw [charPoly_numPolyP_factor, kappaMinus_root hμ, mul_zero]
  have hr3 : (μ / 4) ^ 3 - (μ / 4) ^ 2 * (1 + 3 * μ / 4) +
      (μ / 4) * (μ / 4 + 3 * μ ^ 2 / 16) - μ ^ 3 / 64 = 0 := by ring
  simp only [pow_add, pow_one]
  linear_combination (A * (kappaPlus μ) ^ k) * hr1 +
    (B * (kappaMinus μ) ^ k) * hr2 + (E * (μ / 4) ^ k) * hr3

/-- General third-order linear recursion in `k` for `numPolyP j k θ ν` at any fixed `j ≥ 2`
(`1 ≤ k`, `j ≤ 2k + 1`, `0 < θ`, `0 < ν`). -/
theorem numPolyP_general_k_rec {j k : ℕ} (hk : 1 ≤ k) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 * k + 1)
    {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP j (k + 3) θ ν =
      (1 + 3 * muParam θ ν / 4) * numPolyP j (k + 2) θ ν -
        (muParam θ ν / 4 + 3 * (muParam θ ν) ^ 2 / 16) * numPolyP j (k + 1) θ ν +
        (muParam θ ν) ^ 3 / 64 * numPolyP j k θ ν := by
  set y : ℝ := yParam θ ν with hy_def
  set μ : ℝ := muParam θ ν
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have hy_ne : y ^ j ≠ 0 := pow_ne_zero j hy.1.ne'
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hmu4 : μ / 4 = y ^ 2 / (1 - y ^ 2) ^ 2 := by
    have htn : θ * ν = 2 * y / (1 - y ^ 2) := by
      have h := yToCflScale_yParam hθ hν; rw [← hy_def, yToCflScale_apply] at h; exact h.symm
    dsimp only [μ]
    rw [muParam_apply, show θ ^ 2 * ν ^ 2 = (θ * ν) ^ 2 by ring, htn]; field_simp [h1y2]; ring
  set C : ℝ := ν * (1 - y ^ 2) / (2 * (1 + y ^ 2))
  set A : ℝ := C * y ^ (2 * j - 2)
  set B : ℝ := C * ((-1 : ℝ) ^ (j - 1) * y ^ 2)
  set E : ℝ := C * (y ^ (2 * j - 1) + (-1 : ℝ) ^ j * y)
  have hform : ∀ m : ℕ, 1 ≤ m → j ≤ 2 * m + 1 →
      y ^ j * numPolyP j m θ ν =
        A * (kappaPlus μ) ^ m + B * (kappaMinus μ) ^ m + E * (μ / 4) ^ m := fun m hm hjm ↦ by
    have hzpow : (1 - y ^ 2) ^ (1 - 2 * (m : ℤ)) = (1 - y ^ 2) / ((1 - y ^ 2) ^ 2) ^ m := by
      have hz1 : (1 - y ^ 2) ^ (1 - 2 * (m : ℤ)) =
          (1 - y ^ 2) ^ (1 : ℤ) / (1 - y ^ 2) ^ ((2 * m : ℕ) : ℤ) := by
        rw [← zpow_sub₀ h1y2, Nat.cast_mul, Nat.cast_ofNat]
      rw [hz1, zpow_one, zpow_natCast, pow_mul]
    have hpoly : y ^ j * polyPjk j m y =
        (-1 : ℝ) ^ (j - 1) * y ^ 2 * (y ^ 4) ^ m +
          (y ^ (2 * j - 1) + (-1 : ℝ) ^ j * y) * (y ^ 2) ^ m + y ^ (2 * j - 2) := by
      rw [polyPjk_apply]
      have h1 : y ^ j * y ^ (4 * m + 2 - j) = y ^ 2 * (y ^ 4) ^ m := by
        rw [← pow_add, show j + (4 * m + 2 - j) = 2 + 4 * m by omega, pow_add, pow_mul]
      have h2 : y ^ j * y ^ (2 * m - 1 + j) = y ^ (2 * j - 1) * (y ^ 2) ^ m := by
        rw [← pow_add, show j + (2 * m - 1 + j) = (2 * j - 1) + 2 * m by omega, pow_add, pow_mul]
      have h3 : y ^ j * y ^ (2 * m + 1 - j) = y * (y ^ 2) ^ m := by
        rw [← pow_add, show j + (2 * m + 1 - j) = 1 + 2 * m by omega, pow_add, pow_one, pow_mul]
      have h4 : y ^ j * y ^ (j - 2) = y ^ (2 * j - 2) := by
        rw [← pow_add, show j + (j - 2) = 2 * j - 2 by omega]
      linear_combination (-1 : ℝ) ^ (j - 1) * h1 + h2 + (-1 : ℝ) ^ j * h3 + h4
    rw [numPolyP_eq hm hj1 hjm hθ hν, kappaPlus_eq_yParam hθ hν, kappaMinus_eq_yParam hθ hν, hmu4]
    simp only [← hy_def]
    rw [hzpow, div_pow, div_pow, div_pow, one_pow]; dsimp only [A, B, E, C]
    calc y ^ j * (ν * ((1 - y ^ 2) / ((1 - y ^ 2) ^ 2) ^ m) / (2 * (1 + y ^ 2)) * polyPjk j m y)
        = (ν * (1 - y ^ 2) / (2 * (1 + y ^ 2))) * (y ^ j * polyPjk j m y) /
            ((1 - y ^ 2) ^ 2) ^ m := by ring
      _ = _ := by rw [hpoly]; field_simp [h1y2]; ring
  apply mul_left_cancel₀ hy_ne
  have hRHS : y ^ j * ((1 + 3 * μ / 4) * numPolyP j (k + 2) θ ν -
      (μ / 4 + 3 * μ ^ 2 / 16) * numPolyP j (k + 1) θ ν + μ ^ 3 / 64 * numPolyP j k θ ν) =
      (1 + 3 * μ / 4) * (y ^ j * numPolyP j (k + 2) θ ν) -
        (μ / 4 + 3 * μ ^ 2 / 16) * (y ^ j * numPolyP j (k + 1) θ ν) +
        μ ^ 3 / 64 * (y ^ j * numPolyP j k θ ν) := by ring
  rw [hRHS, hform (k + 3) (by omega) (by omega), hform (k + 2) (by omega) (by omega),
    hform (k + 1) (by omega) (by omega), hform k hk hj2]
  exact third_order_kappa_rec (muParam_nonneg θ ν) A B E k

/-- Third-order linear recursion in `k` for `numPolyP 2 k θ ν` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem numPolyP_two_rec {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 2 (k + 3) θ ν =
      (1 + 3 * muParam θ ν / 4) * numPolyP 2 (k + 2) θ ν -
        (muParam θ ν / 4 + 3 * (muParam θ ν) ^ 2 / 16) * numPolyP 2 (k + 1) θ ν +
        (muParam θ ν) ^ 3 / 64 * numPolyP 2 k θ ν :=
  numPolyP_general_k_rec hk le_rfl (by omega) hθ hν

/-- Third-order linear recursion in `k` for `numPolyP 3 k θ ν` (`1 ≤ k`, `0 < θ`, `0 < ν`). -/
theorem numPolyP_three_rec {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP 3 (k + 3) θ ν =
      (1 + 3 * muParam θ ν / 4) * numPolyP 3 (k + 2) θ ν -
        (muParam θ ν / 4 + 3 * (muParam θ ν) ^ 2 / 16) * numPolyP 3 (k + 1) θ ν +
        (muParam θ ν) ^ 3 / 64 * numPolyP 3 k θ ν :=
  numPolyP_general_k_rec hk (by omega) (by omega) hθ hν

/-- Second-order linear recursion in the column index `j` (`2 ≤ k`, `2 ≤ j`, `j + 2 ≤ 2k + 1`,
`0 < θ`, `0 < ν`): `𝓟_{j+2, k} = -(2 / √μ) 𝓟_{j+1, k} + 𝓟_{j, k}`. -/
theorem numPolyP_index_rec {k j : ℕ} (hk : 2 ≤ k) (hj1 : 2 ≤ j) (hj2 : j + 2 ≤ 2 * k + 1)
    {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    numPolyP (j + 2) k θ ν =
      -(2 / Real.sqrt (muParam θ ν)) * numPolyP (j + 1) k θ ν + numPolyP j k θ ν := by
  set y : ℝ := yParam θ ν with hy_def
  have hy := yParam_mem_Ioo hθ hν; simp only [← hy_def] at hy
  have hy_ne : y ≠ 0 := hy.1.ne'
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hcoeff : 2 / Real.sqrt (muParam θ ν) = (1 - y ^ 2) / y := by
    rw [sqrt_muParam hθ.le hν.le, ← yToCflScale_yParam hθ hν, ← hy_def, yToCflScale_apply]
    field_simp [hy_ne, h1y2]
  have hthree := polyPjk_three_term_identity hj1 hj2 y
  have hp_rec : polyPjk (j + 2) k y = -((1 - y ^ 2) / y) * polyPjk (j + 1) k y + polyPjk j k y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hy_ne)
    have hmul : y ^ 2 * (-((1 - y ^ 2) / y) * polyPjk (j + 1) k y + polyPjk j k y) =
        -(y * (1 - y ^ 2) * polyPjk (j + 1) k y) + y ^ 2 * polyPjk j k y := by field_simp [hy_ne]
    rw [hmul]; linarith
  rw [numPolyP_eq (by omega) (by omega) hj2 hθ hν,
    numPolyP_eq (by omega) (by omega) (by omega) hθ hν,
    numPolyP_eq (by omega) hj1 (by omega) hθ hν, hcoeff]
  simp only [← hy_def]; rw [hp_rec]; ring

end Papers.arxiv_2105_07403
