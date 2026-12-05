module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Gute, Xingjie Helen Li, "Maximum
   Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems",
   arXiv:2105.00601, https://arxiv.org/abs/2105.00601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2105_00601.KernelAndOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann Stability Analysis and CFL Conditions

Formalization of Section 6 (``) of Amanda Gute and Xingjie Helen Li,
*Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems*
(`arXiv:2105.00601`, 2021-05-02 snapshot):

- **CFL Ratios and Fourier Modes**: `lambda1 = Δt / Δx`, `lambda2 = Δt / Δx^2`, the algebraic
  relation `lambda1 = Δx * lambda2`, the complex Fourier plane-wave ansatz
  `fourierMode N θ g k n = g^n exp(i θ x_k)`, and the complexified discrete QNL operator
  `discreteQNLOpC`.
- **Amplification Factors (`\eqref{growth_nonlocal}`, `\eqref{growth_transition}`,
  `\eqref{growth_local}`)**: exact formulas `growthNonlocal`, `growthTransitional`, and
  `growthLocal`, together with exact equivalence proofs showing that substituting `fourierMode` into
  the explicit Euler scheme yields each amplification factor in its respective spatial region.
- **Von Neumann Stability Bounds**:
  - `norm_growthLocal_le_one_iff`: `‖growthLocal‖ ≤ 1` for all `θ` iff `lambda2 ≤ 1 / 2`.
  - `norm_growthNonlocal_le_one`: `‖growthNonlocal‖ ≤ 1` for all `θ` whenever `lambda2 ≤ 1 / 2`.
  - `norm_growthTransitional_le_one`: `‖growthTransitional‖ ≤ 1` for all `θ` whenever
    `lambda2 ≤ 1 / 4`.
  - `exists_norm_growthTransitional_gt_one_of_lt_half`: concrete witness with `lambda2 = 9 / 20 <
    1 / 2` where `‖growthTransitional‖ > 1`, illustrating that the transitional CFL threshold can
    be strictly smaller than `0.5`.

## Main declarations

- `Papers.arxiv_2105_00601.lambda1`, `Papers.arxiv_2105_00601.lambda2`,
  `Papers.arxiv_2105_00601.lambda1_eq_dx_mul_lambda2`.
- `Papers.arxiv_2105_00601.fourierMode`, `Papers.arxiv_2105_00601.discreteQNLOpC`,
  `Papers.arxiv_2105_00601.discreteQNLOpC_ofReal`.
- `Papers.arxiv_2105_00601.growthNonlocal`, `Papers.arxiv_2105_00601.growthTransitional`,
  `Papers.arxiv_2105_00601.growthLocal`.
- `Papers.arxiv_2105_00601.fourierMode_nonlocal_step_iff`,
  `Papers.arxiv_2105_00601.fourierMode_transitional_step_iff`,
  `Papers.arxiv_2105_00601.fourierMode_local_step_iff`.
- `Papers.arxiv_2105_00601.norm_growthLocal_le_one_iff`,
  `Papers.arxiv_2105_00601.norm_growthNonlocal_le_one`,
  `Papers.arxiv_2105_00601.norm_growthTransitional_le_one`,
  `Papers.arxiv_2105_00601.exists_norm_growthTransitional_gt_one_of_lt_half`.

## Source correspondence

- Section 6 (`\eqref{growth_nonlocal}`–`\eqref{CFL_9}`, lines 770–884): `lambda1`, `lambda2`,
  `fourierMode`, `growthNonlocal`, `growthTransitional`, `growthLocal`,
  `fourierMode_nonlocal_step_iff`, `fourierMode_transitional_step_iff`,
  `fourierMode_local_step_iff`, `norm_growthLocal_le_one_iff`, `norm_growthNonlocal_le_one`,
  `norm_growthTransitional_le_one`, `exists_norm_growthTransitional_gt_one_of_lt_half`.

## Formalization Notes

- None in the final growth-factor formulas (`\eqref{growth_nonlocal}`, `\eqref{growth_transition}`,
  `\eqref{growth_local}`); note that the intermediate line `871` prints
  `\lambda_2 = \Delta x \lambda_1` where `\lambda_1 = \Delta x \lambda_2` holds
  (`lambda1_eq_dx_mul_lambda2`).
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. CFL Parameters, Fourier Modes, and Complexified Discrete Operator -/

section Definitions

/-- Advective/transitional CFL ratio `λ₁ = Δt / Δx`. -/
noncomputable def lambda1 (N N_T : ℕ) (T : ℝ) : ℝ := Δt T N_T / Δx N

/-- Definitional characterization of `lambda1`. -/
theorem lambda1_def (N N_T : ℕ) (T : ℝ) : lambda1 N N_T T = Δt T N_T / Δx N := rfl

/-- Diffusive CFL ratio `λ₂ = Δt / (Δx)^2`. -/
noncomputable def lambda2 (N N_T : ℕ) (T : ℝ) : ℝ := Δt T N_T / (Δx N) ^ 2

/-- Definitional characterization of `lambda2`. -/
theorem lambda2_def (N N_T : ℕ) (T : ℝ) : lambda2 N N_T T = Δt T N_T / (Δx N) ^ 2 := rfl

/-- Nonnegativity of the hyperbolic CFL ratio `λ₁` for `0 ≤ T`. -/
theorem lambda1_nonneg {T : ℝ} (hT : 0 ≤ T) (N N_T : ℕ) : 0 ≤ lambda1 N N_T T :=
  div_nonneg (Δt_nonneg hT N_T) (Δx_nonneg N)

/-- Nonnegativity of the diffusive CFL ratio `λ₂` for `0 ≤ T`. -/
theorem lambda2_nonneg {T : ℝ} (hT : 0 ≤ T) (N N_T : ℕ) : 0 ≤ lambda2 N N_T T :=
  div_nonneg (Δt_nonneg hT N_T) (sq_nonneg (Δx N))

/-- Relation `λ₁ = Δx · λ₂` between the two CFL ratios. -/
theorem lambda1_eq_dx_mul_lambda2 (N N_T : ℕ) (T : ℝ) :
    lambda1 N N_T T = Δx N * lambda2 N N_T T := by
  by_cases hdx : Δx N = 0
  · simp [lambda1_def, lambda2_def, hdx]
  · simp only [lambda1_def, lambda2_def]
    field_simp [hdx]

/-- Complex Fourier plane-wave ansatz `u_k^n = g^n exp(i θ x_k)`. -/
noncomputable def fourierMode (N : ℕ) (θ : ℝ) (g : ℂ) (k : ℤ) (n : ℕ) : ℂ :=
  g ^ n * Complex.exp (((θ * gridPt N k : ℝ) : ℂ) * Complex.I)

/-- Definitional characterization of `fourierMode`. -/
theorem fourierMode_def (N : ℕ) (θ : ℝ) (g : ℂ) (k : ℤ) (n : ℕ) :
    fourierMode N θ g k n = g ^ n * Complex.exp (((θ * gridPt N k : ℝ) : ℂ) * Complex.I) := rfl

/-- Complex-valued discrete QNL finite-difference operator extending `discreteQNLOp`. -/
noncomputable def discreteQNLOpC (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℂ) (i : ℤ) : ℂ :=
  if i ≤ N then
    ∑ j ∈ Finset.Icc 1 r,
      (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) /
          ((((j : ℝ) * Δx N) ^ 2 : ℝ) : ℂ) * (weight2 N γ_δ j : ℂ)
  else if i ≤ N + r then
    ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
          ((2 * ((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ)
    - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
          ((2 * ((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ)
    + ((∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
        ((v (i + 1) - v i) / (Δx N : ℂ))
    + (((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
          gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
        ((v (i + 1) - 2 * v i + v (i - 1)) / ((Δx N ^ 2 : ℝ) : ℂ))
  else
    (v (i + 1) - 2 * v i + v (i - 1)) / ((Δx N ^ 2 : ℝ) : ℂ)

/-- Definitional characterization of `discreteQNLOpC`. -/
theorem discreteQNLOpC_def (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℂ) (i : ℤ) :
    discreteQNLOpC N r γ_δ v i =
      if i ≤ N then
        ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) /
              ((((j : ℝ) * Δx N) ^ 2 : ℝ) : ℂ) * (weight2 N γ_δ j : ℂ)
      else if i ≤ N + r then
        ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
              ((2 * ((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ)
        - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
              ((2 * ((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ)
        + ((∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
            ((v (i + 1) - v i) / (Δx N : ℂ))
        + (((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
              gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
            ((v (i + 1) - 2 * v i + v (i - 1)) / ((Δx N ^ 2 : ℝ) : ℂ))
      else
        (v (i + 1) - 2 * v i + v (i - 1)) / ((Δx N ^ 2 : ℝ) : ℂ) := rfl

/-- On real-valued grid functions, `discreteQNLOpC` coincides with the coercion of
`discreteQNLOp`. -/
theorem discreteQNLOpC_ofReal (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) :
    discreteQNLOpC N r γ_δ (fun k ↦ (v k : ℂ)) i = (discreteQNLOp N r γ_δ v i : ℂ) := by
  simp only [discreteQNLOpC_def, discreteQNLOp_def]
  split_ifs <;> push_cast <;> rfl

/-- Simplified transitional form of `discreteQNLOpC` matching
`discreteQNLOp_transitional_eq_simplified`. -/
theorem discreteQNLOpC_transitional_eq_simplified (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℂ) {i : ℤ}
    (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    discreteQNLOpC N r γ_δ v i =
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i - (j : ℤ) + 1) - v i) / ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ)
      + ((∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
          ((v (i + 1) - v i) / (Δx N : ℂ))
      + (((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
            gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
          ((v (i + 1) - 2 * v i + v (i - 1)) / ((Δx N ^ 2 : ℝ) : ℂ)) := by
  rw [discreteQNLOpC_def]
  simp only [not_le.mpr hi1, hi2, ↓reduceIte]
  have hsum :
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
              ((2 * ((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ) -
        ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
              ((2 * ((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ) =
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i - (j : ℤ) + 1) - v i) / ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) *
          (weight1 N γ_δ j : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : ((2 * ((j : ℝ) - 1) * Δx N : ℝ) : ℂ) =
        2 * ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) := by push_cast; ring
    have hnum :
        (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) -
          (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) =
        2 * (v (i - (j : ℤ) + 1) - v i) := by ring
    rw [← sub_mul, ← sub_div, hnum, hden, mul_div_mul_left _ _ two_ne_zero]
  rw [hsum]

/-- Real-valued nonlocal Von Neumann growth factor. -/
noncomputable def growthNonlocalReal (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  1 + lambda2 N N_T T * ∑ j ∈ Finset.Icc 1 r,
    2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j

/-- Nonlocal Von Neumann growth factor. -/
noncomputable def growthNonlocal (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ) (θ : ℝ) : ℂ :=
  (growthNonlocalReal N r N_T T γ_δ θ : ℂ)

/-- Definitional characterization of `growthNonlocal`. -/
theorem growthNonlocal_def (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ) (θ : ℝ) :
    growthNonlocal N r N_T T γ_δ θ =
      (1 + lambda2 N N_T T * ∑ j ∈ Finset.Icc 1 r,
        2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j : ℝ) := rfl

/-- Transitional Von Neumann growth factor. -/
noncomputable def growthTransitional (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ) (i : ℤ) (θ : ℝ) : ℂ :=
  1 + (lambda1 N N_T T : ℂ) * ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      ((Real.cos (θ * ((j : ℝ) - 1) * Δx N) - 1 : ℝ) : ℂ) / (((j : ℝ) - 1 : ℝ) : ℂ) *
        (weight1 N γ_δ j : ℂ)
    - (lambda1 N N_T T : ℂ) * ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      (Complex.I * (Real.sin (θ * ((j : ℝ) - 1) * Δx N) : ℂ)) / (((j : ℝ) - 1 : ℝ) : ℂ) *
        (weight1 N γ_δ j : ℂ)
    + (lambda1 N N_T T : ℂ) * ((∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
        ((Real.cos (θ * Δx N) : ℂ) + Complex.I * (Real.sin (θ * Δx N) : ℂ) - 1)
    + (lambda2 N N_T T : ℂ) * (((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
          gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
        ((2 * Real.cos (θ * Δx N) - 2 : ℝ) : ℂ)

/-- Definitional characterization of `growthTransitional`. -/
theorem growthTransitional_def (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ) (i : ℤ) (θ : ℝ) :
    growthTransitional N r N_T T γ_δ i θ =
      1 + (lambda1 N N_T T : ℂ) * ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          ((Real.cos (θ * ((j : ℝ) - 1) * Δx N) - 1 : ℝ) : ℂ) / (((j : ℝ) - 1 : ℝ) : ℂ) *
            (weight1 N γ_δ j : ℂ)
        - (lambda1 N N_T T : ℂ) * ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (Complex.I * (Real.sin (θ * ((j : ℝ) - 1) * Δx N) : ℂ)) / (((j : ℝ) - 1 : ℝ) : ℂ) *
            (weight1 N γ_δ j : ℂ)
        + (lambda1 N N_T T : ℂ) * ((∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
            ((Real.cos (θ * Δx N) : ℂ) + Complex.I * (Real.sin (θ * Δx N) : ℂ) - 1)
        + (lambda2 N N_T T : ℂ) * (((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
              gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s : ℝ) : ℂ) *
            ((2 * Real.cos (θ * Δx N) - 2 : ℝ) : ℂ) := rfl

/-- Real-valued local Von Neumann growth factor. -/
noncomputable def growthLocalReal (N N_T : ℕ) (T θ : ℝ) : ℝ :=
  1 + lambda2 N N_T T * (2 * Real.cos (θ * Δx N) - 2)

/-- Local Von Neumann growth factor. -/
noncomputable def growthLocal (N N_T : ℕ) (T θ : ℝ) : ℂ :=
  (growthLocalReal N N_T T θ : ℂ)

/-- Definitional characterization of `growthLocal`. -/
theorem growthLocal_def (N N_T : ℕ) (T θ : ℝ) :
    growthLocal N N_T T θ =
      (1 + lambda2 N N_T T * (2 * Real.cos (θ * Δx N) - 2) : ℝ) := rfl

end Definitions

/-! ### 2. Fourier Mode Substitution Identities -/

section FourierSubstitution

private lemma gridPt_add_int (N : ℕ) (i d : ℤ) :
    gridPt N (i + d) = gridPt N i + (d : ℝ) * Δx N := by
  simp only [gridPt_apply]; push_cast; ring

private lemma gridPt_sub_int (N : ℕ) (i d : ℤ) :
    gridPt N (i - d) = gridPt N i - (d : ℝ) * Δx N := by
  simp only [gridPt_apply]; push_cast; ring

private lemma fourierMode_shift (N : ℕ) (θ : ℝ) (g : ℂ) (i d : ℤ) (n : ℕ) :
    fourierMode N θ g (i + d) n =
      fourierMode N θ g i n * Complex.exp (((θ * ((d : ℝ) * Δx N) : ℝ) : ℂ) * Complex.I) := by
  simp only [fourierMode_def, gridPt_add_int]
  have harg : (((θ * (gridPt N i + (d : ℝ) * Δx N) : ℝ) : ℂ) * Complex.I) =
      (((θ * gridPt N i : ℝ) : ℂ) * Complex.I) +
        (((θ * ((d : ℝ) * Δx N) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add]
  ring

private lemma exp_add_exp_neg_sub_two (a : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (((-a : ℝ) : ℂ) * Complex.I) - 2 =
      ((2 * Real.cos a - 2 : ℝ) : ℂ) := by
  have hp : Complex.exp ((a : ℂ) * Complex.I) =
      (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      (Real.cos a : ℂ) - (Real.sin a : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hp, hm]; push_cast; ring

private lemma exp_neg_sub_one (a : ℝ) :
    Complex.exp (((-a : ℝ) : ℂ) * Complex.I) - 1 =
      ((Real.cos a - 1 : ℝ) : ℂ) - Complex.I * (Real.sin a : ℂ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_pos_sub_one (a : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) - 1 =
      (Real.cos a : ℂ) + Complex.I * (Real.sin a : ℂ) - 1 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma fourierMode_step_lhs (N N_T : ℕ) (T θ : ℝ) (g : ℂ) (i : ℤ) (n : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) :
    (fourierMode N θ g i (n + 1) - fourierMode N θ g i n) / (Δt T N_T : ℂ) =
      fourierMode N θ g i n * ((g - 1) / (Δt T N_T : ℂ)) := by
  have hdt0 : (Δt T N_T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Δt_ne_zero hT hNT)
  simp only [fourierMode_def, pow_succ]
  field_simp [hdt0]

private lemma fourierMode_nonzero_factor {a b : ℂ} (ha : a ≠ 0) :
    a * b = 0 ↔ b = 0 :=
  ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left ha, fun h ↦ by simp [h]⟩

/-- Nonlocal Fourier mode substitution identity:
for `i ≤ N`, `fourierMode` solves the homogeneous explicit Euler step iff
`g ^ n * (g - growthNonlocal N r N_T T γ_δ θ) = 0`. -/
theorem fourierMode_nonlocal_step_iff {N r N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T)
    (hNT : 1 ≤ N_T) (γ_δ : ℝ → ℝ) (θ : ℝ) (g : ℂ) {i : ℤ} (hiN : i ≤ N) (n : ℕ) :
    (fourierMode N θ g i (n + 1) - fourierMode N θ g i n) / (Δt T N_T : ℂ) =
        discreteQNLOpC N r γ_δ (fun m ↦ fourierMode N θ g m n) i ↔
      g ^ n * (g - growthNonlocal N r N_T T γ_δ θ) = 0 := by
  have hdt0 : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
  have hdx0 : Δx N ≠ 0 := Δx_ne_zero hN
  have hdtC : (Δt T N_T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt0
  have hexp0 : Complex.exp (((θ * gridPt N i : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hrhs :
      discreteQNLOpC N r γ_δ (fun m ↦ fourierMode N θ g m n) i =
        fourierMode N θ g i n * ((growthNonlocal N r N_T T γ_δ θ - 1) / (Δt T N_T : ℂ)) := by
    rw [discreteQNLOpC_def]
    simp only [hiN, ↓reduceIte]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        (fourierMode N θ g (i + (j : ℤ)) n - 2 * fourierMode N θ g i n +
            fourierMode N θ g (i - (j : ℤ)) n) / ((((j : ℝ) * Δx N) ^ 2 : ℝ) : ℂ) *
            (weight2 N γ_δ j : ℂ) =
          fourierMode N θ g i n *
            (((2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j /
                (Δx N) ^ 2 : ℝ) : ℂ)) := by
      intro j hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      have hp : fourierMode N θ g (i + (j : ℤ)) n =
          fourierMode N θ g i n *
            Complex.exp (((θ * ((j : ℝ) * Δx N) : ℝ) : ℂ) * Complex.I) := by
        simpa using fourierMode_shift N θ g i (j : ℤ) n
      have hm : fourierMode N θ g (i - (j : ℤ)) n =
          fourierMode N θ g i n *
            Complex.exp (((-(θ * ((j : ℝ) * Δx N)) : ℝ) : ℂ) * Complex.I) := by
        simpa [sub_eq_add_neg, neg_mul] using fourierMode_shift N θ g i (-(j : ℤ)) n
      rw [hp, hm]
      have harg : θ * ((j : ℝ) * Δx N) = θ * (j : ℝ) * Δx N := by ring
      have hdiff : fourierMode N θ g i n *
            Complex.exp (((θ * ((j : ℝ) * Δx N) : ℝ) : ℂ) * Complex.I) -
            2 * fourierMode N θ g i n +
            fourierMode N θ g i n *
              Complex.exp (((-(θ * ((j : ℝ) * Δx N)) : ℝ) : ℂ) * Complex.I) =
          fourierMode N θ g i n *
            (Complex.exp (((θ * (j : ℝ) * Δx N : ℝ) : ℂ) * Complex.I) +
              Complex.exp (((-(θ * (j : ℝ) * Δx N) : ℝ) : ℂ) * Complex.I) - 2) := by
        rw [harg]; ring
      rw [hdiff, exp_add_exp_neg_sub_two, mul_div_assoc, mul_assoc]
      congr 1
      rw [← Complex.ofReal_div, ← Complex.ofReal_mul]
      congr 1
      field_simp [hj0, hdx0]
    have hreal : ∑ j ∈ Finset.Icc 1 r,
          2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j /
            (Δx N) ^ 2 =
        (growthNonlocalReal N r N_T T γ_δ θ - 1) / Δt T N_T := by
      rw [growthNonlocalReal, lambda2_def, add_sub_cancel_left, ← Finset.sum_div]
      set Ssum := ∑ j ∈ Finset.Icc 1 r,
        2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j
      field_simp [hdt0, hdx0]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, hreal]
    congr 1
    rw [growthNonlocal, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  rw [fourierMode_step_lhs N N_T T θ g i n hT hNT, hrhs, ← sub_eq_zero]
  have hfac :
      fourierMode N θ g i n * ((g - 1) / (Δt T N_T : ℂ)) -
          fourierMode N θ g i n * ((growthNonlocal N r N_T T γ_δ θ - 1) / (Δt T N_T : ℂ)) =
        (Complex.exp (((θ * gridPt N i : ℝ) : ℂ) * Complex.I) / (Δt T N_T : ℂ)) *
          (g ^ n * (g - growthNonlocal N r N_T T γ_δ θ)) := by
    simp only [fourierMode_def]; field_simp [hdtC]; ring
  rw [hfac, fourierMode_nonzero_factor (div_ne_zero hexp0 hdtC)]

/-- Local Fourier mode substitution identity:
for `N + r < i`, `fourierMode` solves the homogeneous explicit Euler step iff
`g ^ n * (g - growthLocal N N_T T θ) = 0`. -/
theorem fourierMode_local_step_iff {N r N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T)
    (hNT : 1 ≤ N_T) (γ_δ : ℝ → ℝ) (θ : ℝ) (g : ℂ) {i : ℤ} (hi : (N : ℤ) + r < i) (n : ℕ) :
    (fourierMode N θ g i (n + 1) - fourierMode N θ g i n) / (Δt T N_T : ℂ) =
        discreteQNLOpC N r γ_δ (fun m ↦ fourierMode N θ g m n) i ↔
      g ^ n * (g - growthLocal N N_T T θ) = 0 := by
  have hdt0 : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
  have hdx0 : Δx N ≠ 0 := Δx_ne_zero hN
  have hdtC : (Δt T N_T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt0
  have hdxC : (Δx N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx0
  have hexp0 : Complex.exp (((θ * gridPt N i : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hrhs :
      discreteQNLOpC N r γ_δ (fun m ↦ fourierMode N θ g m n) i =
        fourierMode N θ g i n * ((growthLocal N N_T T θ - 1) / (Δt T N_T : ℂ)) := by
    have hiN : ¬ i ≤ N := by omega
    have hir : ¬ i ≤ (N : ℤ) + r := not_le.mpr hi
    rw [discreteQNLOpC_def]
    simp only [hiN, hir, ↓reduceIte]
    have hp := fourierMode_shift N θ g i 1 n
    have hm : fourierMode N θ g (i - 1) n =
        fourierMode N θ g i n * Complex.exp (((-(θ * Δx N) : ℝ) : ℂ) * Complex.I) := by
      simpa [sub_eq_add_neg, neg_mul] using fourierMode_shift N θ g i (-1) n
    have hp' : fourierMode N θ g (i + 1) n =
        fourierMode N θ g i n * Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) := by
      simpa using hp
    rw [hp', hm]
    have hdiff : fourierMode N θ g i n * Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) -
          2 * fourierMode N θ g i n +
          fourierMode N θ g i n * Complex.exp (((-(θ * Δx N) : ℝ) : ℂ) * Complex.I) =
        fourierMode N θ g i n *
          (Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-(θ * Δx N) : ℝ) : ℂ) * Complex.I) - 2) := by ring
    rw [hdiff, mul_div_assoc', exp_add_exp_neg_sub_two, growthLocal_def, lambda2_def]
    push_cast
    field_simp [hdtC, hdxC]; ring
  rw [fourierMode_step_lhs N N_T T θ g i n hT hNT, hrhs, ← sub_eq_zero]
  have hfac :
      fourierMode N θ g i n * ((g - 1) / (Δt T N_T : ℂ)) -
          fourierMode N θ g i n * ((growthLocal N N_T T θ - 1) / (Δt T N_T : ℂ)) =
        (Complex.exp (((θ * gridPt N i : ℝ) : ℂ) * Complex.I) / (Δt T N_T : ℂ)) *
          (g ^ n * (g - growthLocal N N_T T θ)) := by
    simp only [fourierMode_def]; field_simp [hdtC]; ring
  rw [hfac, fourierMode_nonzero_factor (div_ne_zero hexp0 hdtC)]

/-- Transitional Fourier mode substitution identity:
for `N < i ≤ N + r`, `fourierMode` solves the homogeneous explicit Euler step iff
`g ^ n * (g - growthTransitional N r N_T T γ_δ i θ) = 0`. -/
theorem fourierMode_transitional_step_iff {N r N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T)
    (hNT : 1 ≤ N_T) (γ_δ : ℝ → ℝ) (θ : ℝ) (g : ℂ) {i : ℤ}
    (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) (n : ℕ) :
    (fourierMode N θ g i (n + 1) - fourierMode N θ g i n) / (Δt T N_T : ℂ) =
        discreteQNLOpC N r γ_δ (fun m ↦ fourierMode N θ g m n) i ↔
      g ^ n * (g - growthTransitional N r N_T T γ_δ i θ) = 0 := by
  have hdt0 : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
  have hdx0 : Δx N ≠ 0 := Δx_ne_zero hN
  have hdtC : (Δt T N_T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt0
  have hdxC : (Δx N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx0
  have hexp0 : Complex.exp (((θ * gridPt N i : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hrhs :
      discreteQNLOpC N r γ_δ (fun m ↦ fourierMode N θ g m n) i =
        fourierMode N θ g i n *
          ((growthTransitional N r N_T T γ_δ i θ - 1) / (Δt T N_T : ℂ)) := by
    rw [discreteQNLOpC_transitional_eq_simplified N r γ_δ _ hi1 hi2]
    let S := Finset.Icc ((i - N).toNat + 1) r
    have hterm : ∀ j ∈ S,
        (fourierMode N θ g (i - (j : ℤ) + 1) n - fourierMode N θ g i n) /
            ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ) =
          fourierMode N θ g i n *
            (((Real.cos (θ * ((j : ℝ) - 1) * Δx N) - 1 : ℝ) : ℂ) /
                ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ)) -
          fourierMode N θ g i n *
            ((Complex.I * (Real.sin (θ * ((j : ℝ) - 1) * Δx N) : ℂ)) /
                ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ)) := by
      intro j hj
      have hj2 : 2 ≤ j := by simp only [S, Finset.mem_Icc] at hj; omega
      have hj10 : (j : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        linarith
      have hshift : i - (j : ℤ) + 1 = i + (-((j : ℤ) - 1)) := by ring
      have hm := fourierMode_shift N θ g i (-((j : ℤ) - 1)) n
      rw [hshift, hm]
      have harg : θ * ((-((j : ℤ) - 1) : ℤ) * Δx N) = -(θ * ((j : ℝ) - 1) * Δx N) := by
        push_cast; ring
      have hsub : fourierMode N θ g i n *
            Complex.exp (((θ * ((-((j : ℤ) - 1) : ℤ) * Δx N) : ℝ) : ℂ) * Complex.I) -
            fourierMode N θ g i n =
          fourierMode N θ g i n *
            (Complex.exp (((-(θ * ((j : ℝ) - 1) * Δx N) : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [harg]; ring
      rw [hsub, exp_neg_sub_one]
      have hj1C : (j : ℂ) - 1 ≠ 0 := by exact_mod_cast hj10
      push_cast
      field_simp [hj1C, hdxC]
    have hp1 : fourierMode N θ g (i + 1) n =
        fourierMode N θ g i n * Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) := by
      simpa using fourierMode_shift N θ g i 1 n
    have hm1 : fourierMode N θ g (i - 1) n =
        fourierMode N θ g i n * Complex.exp (((-(θ * Δx N) : ℝ) : ℂ) * Complex.I) := by
      simpa [sub_eq_add_neg, neg_mul] using fourierMode_shift N θ g i (-1) n
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hp1, hm1]
    have hdiff1 : fourierMode N θ g i n * Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) -
          fourierMode N θ g i n =
        fourierMode N θ g i n * (Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) - 1) := by ring
    have hdiff2 : fourierMode N θ g i n * Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) -
          2 * fourierMode N θ g i n +
          fourierMode N θ g i n * Complex.exp (((-(θ * Δx N) : ℝ) : ℂ) * Complex.I) =
        fourierMode N θ g i n *
          (Complex.exp (((θ * Δx N : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-(θ * Δx N) : ℝ) : ℂ) * Complex.I) - 2) := by ring
    rw [hdiff1, hdiff2, exp_pos_sub_one, exp_add_exp_neg_sub_two]
    rw [growthTransitional_def, lambda1_def, lambda2_def]
    have hsum1_scale :
        ∑ j ∈ S, ((Real.cos (θ * ((j : ℝ) - 1) * Δx N) - 1 : ℝ) : ℂ) /
            ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ) =
          (Δx N : ℂ)⁻¹ * ∑ j ∈ S, ((Real.cos (θ * ((j : ℝ) - 1) * Δx N) - 1 : ℝ) : ℂ) /
            (((j : ℝ) - 1 : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hsum2_scale :
        ∑ j ∈ S, (Complex.I * (Real.sin (θ * ((j : ℝ) - 1) * Δx N) : ℂ)) /
            ((((j : ℝ) - 1) * Δx N : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ) =
          (Δx N : ℂ)⁻¹ * ∑ j ∈ S, (Complex.I * (Real.sin (θ * ((j : ℝ) - 1) * Δx N) : ℂ)) /
            (((j : ℝ) - 1 : ℝ) : ℂ) * (weight1 N γ_δ j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hsum1_scale, hsum2_scale]
    push_cast
    field_simp [hdtC, hdxC]; ring
  rw [fourierMode_step_lhs N N_T T θ g i n hT hNT, hrhs, ← sub_eq_zero]
  have hfac :
      fourierMode N θ g i n * ((g - 1) / (Δt T N_T : ℂ)) -
          fourierMode N θ g i n *
            ((growthTransitional N r N_T T γ_δ i θ - 1) / (Δt T N_T : ℂ)) =
        (Complex.exp (((θ * gridPt N i : ℝ) : ℂ) * Complex.I) / (Δt T N_T : ℂ)) *
          (g ^ n * (g - growthTransitional N r N_T T γ_δ i θ)) := by
    simp only [fourierMode_def]; field_simp [hdtC]; ring
  rw [hfac, fourierMode_nonzero_factor (div_ne_zero hexp0 hdtC)]

end FourierSubstitution

/-! ### 3. Von Neumann Stability Bounds and Sharpness Witness -/

section StabilityBounds

/-- **Local Von Neumann CFL Condition**:
`‖growthLocal N N_T T θ‖ ≤ 1` for all wave numbers `θ : ℝ` if and only if `λ₂ ≤ 1 / 2`
(for `1 ≤ N`, `0 ≤ T`). -/
theorem norm_growthLocal_le_one_iff {N N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) :
    (∀ θ : ℝ, ‖growthLocal N N_T T θ‖ ≤ 1) ↔ lambda2 N N_T T ≤ 1 / 2 := by
  have hlam_nn : 0 ≤ lambda2 N N_T T := lambda2_nonneg hT N N_T
  have hdx0 : Δx N ≠ 0 := Δx_ne_zero hN
  constructor
  · intro hbd
    have hpi := hbd (Real.pi / Δx N)
    rw [growthLocal_def, Complex.norm_real, Real.norm_eq_abs] at hpi
    have harg : Real.pi / Δx N * Δx N = Real.pi := div_mul_cancel₀ Real.pi hdx0
    rw [harg, Real.cos_pi] at hpi
    linarith [(abs_le.mp hpi).1]
  · intro hlam θ
    rw [growthLocal_def, Complex.norm_real, Real.norm_eq_abs]
    have hcos_ge : -1 ≤ Real.cos (θ * Δx N) := Real.neg_one_le_cos _
    have hcos_le : Real.cos (θ * Δx N) ≤ 1 := Real.cos_le_one _
    have hlo : -1 ≤ 1 + lambda2 N N_T T * (2 * Real.cos (θ * Δx N) - 2) := by
      have hmul : lambda2 N N_T T * (-4) ≤ lambda2 N N_T T * (2 * Real.cos (θ * Δx N) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam_nn
      linarith
    have hhi : 1 + lambda2 N N_T T * (2 * Real.cos (θ * Δx N) - 2) ≤ 1 := by
      have hmul : lambda2 N N_T T * (2 * Real.cos (θ * Δx N) - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam_nn (by linarith)
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩

/-- **Nonlocal Von Neumann Stability**:
under `λ₂ ≤ 1 / 2`, the nonlocal amplification factor satisfies `‖growthNonlocal ... θ‖ ≤ 1`
for every wave number `θ : ℝ`. -/
theorem norm_growthNonlocal_le_one {N r N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hT : 0 ≤ T) (hcfl : lambda2 N N_T T ≤ 1 / 2)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) (θ : ℝ) :
    ‖growthNonlocal N r N_T T (rescaledKernel (horizon N r) γ) θ‖ ≤ 1 := by
  let γ_δ := rescaledKernel (horizon N r) γ
  have hlam_nn : 0 ≤ lambda2 N N_T T := lambda2_nonneg hT N N_T
  rw [growthNonlocal_def, Complex.norm_real, Real.norm_eq_abs]
  have hw_nn : ∀ j, 0 ≤ weight2 N γ_δ j :=
    weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N
  have hsum_le0 : ∑ j ∈ Finset.Icc 1 r,
      2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hcos : Real.cos (θ * (j : ℝ) * Δx N) ≤ 1 := Real.cos_le_one _
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (hw_nn j)
  have hsum_ge : -4 ≤ ∑ j ∈ Finset.Icc 1 r,
      2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j := by
    have hterm_ge : ∀ j ∈ Finset.Icc 1 r,
        -4 * weight2 N γ_δ j ≤
          2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
      have hcos : -1 ≤ Real.cos (θ * (j : ℝ) * Δx N) := Real.neg_one_le_cos _
      have hdiv : -4 ≤ 2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 := by
        have hnum : -4 ≤ 2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) := by linarith
        have hpos_j2 : 0 < (j : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hpos_j2]
        nlinarith
      exact mul_le_mul_of_nonneg_right hdiv (hw_nn j)
    have hsum_wt : ∑ j ∈ Finset.Icc 1 r, weight2 N γ_δ j = 1 := sum_weight2_eq_one hγ hN hr
    have h1 := Finset.sum_le_sum hterm_ge
    rw [← Finset.mul_sum, hsum_wt] at h1
    linarith
  have hlo : -1 ≤ 1 + lambda2 N N_T T * ∑ j ∈ Finset.Icc 1 r,
      2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hlam_nn
    linarith
  have hhi : 1 + lambda2 N N_T T * ∑ j ∈ Finset.Icc 1 r,
      2 * (Real.cos (θ * (j : ℝ) * Δx N) - 1) / (j : ℝ) ^ 2 * weight2 N γ_δ j ≤ 1 := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos hlam_nn hsum_le0
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma transitional_cfl_sum_le_one {N r N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hT : 0 ≤ T) (hcfl : lambda2 N N_T T ≤ 1 / 4) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {i : ℤ} (hiN : (N : ℤ) < i) (hir : i ≤ (N : ℤ) + r) :
    let γ_δ := rescaledKernel (horizon N r) γ
    let lam1 := lambda1 N N_T T
    let lam2 := lambda2 N N_T T
    let S := Finset.Icc ((i - N).toNat + 1) r
    let I1 := ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s
    let I2 := (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) + gridPt N i * I1
    let sumC := ∑ k ∈ S, lam1 / ((k : ℝ) - 1) * weight1 N γ_δ k
    sumC + (lam1 * I1 + lam2 * I2) + lam2 * I2 ≤ 1 := by
  let γ_δ := rescaledKernel (horizon N r) γ
  let dx := Δx N
  let lam1 := lambda1 N N_T T
  let lam2 := lambda2 N N_T T
  have hdx_pos : 0 < dx := Δx_pos hN
  have hδ : 0 < horizon N r := horizon_pos hN hr
  have hlam2_nn : 0 ≤ lam2 := lambda2_nonneg hT N N_T
  let S := Finset.Icc ((i - N).toNat + 1) r
  let I1 := ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s
  let I2 := (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) + gridPt N i * I1
  have hsum1 : I1 = ∑ k ∈ S, weight1 N γ_δ k :=
    (sum_weight1_eq_integral_gridPt_horizon hγ hN hr hiN.le hir).symm
  have hsum2 : ∫ s in (gridPt N i)..(horizon N r), s ^ 2 * γ_δ s = ∑ k ∈ S, weight2 N γ_δ k :=
    (sum_weight2_eq_integral_gridPt_horizon_of_integrable hiN.le hir
      (intervalIntegrable_sq_mul_rescaledKernel hγ hδ (gridPt_nonneg_of_le hiN.le)
        (gridPt_le_horizon_of_le hir) le_rfl)).symm
  have hsum0 : (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
      ∫ s in (gridPt N i)..(horizon N r), s ^ 2 * γ_δ s = 1 := by
    dsimp only [γ_δ]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sq_mul_rescaledKernel hγ hδ le_rfl (gridPt_nonneg_of_le hiN.le)
        (gridPt_le_horizon_of_le hir))
      (intervalIntegrable_sq_mul_rescaledKernel hγ hδ (gridPt_nonneg_of_le hiN.le)
        (gridPt_le_horizon_of_le hir) le_rfl),
      integral_zero_horizon_sq_mul_rescaledKernel hγ hδ]
  have hterm_le : ∀ k ∈ S,
      dx / ((k : ℝ) - 1) * weight1 N γ_δ k + (2 * gridPt N i + dx) * weight1 N γ_δ k ≤
        4 * weight2 N γ_δ k := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk2 : 2 ≤ k := by omega
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hwt := weight2_ge_mul_weight1 hγ hN hr hk_mem.2
    have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub_cast] at hwt
    have hw1_nn : 0 ≤ weight1 N γ_δ k :=
      weight1_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k
    have hfirst : dx / ((k : ℝ) - 1) * weight1 N γ_δ k ≤ weight2 N γ_δ k := by
      have hle_dx : dx / ((k : ℝ) - 1) ≤ ((k : ℝ) - 1) * dx :=
        (div_le_self hdx_pos.le hk1_ge1).trans (le_mul_of_one_le_left hdx_pos.le hk1_ge1)
      exact (mul_le_mul_of_nonneg_right hle_dx hw1_nn).trans hwt
    have hgrid_eq : gridPt N i = ((i - N).toNat : ℝ) * dx := by
      rw [gridPt_apply]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    have hcoeff : 2 * gridPt N i + dx ≤ 3 * (((k : ℝ) - 1) * dx) := by
      rw [hgrid_eq]
      have hk0_le : ((i - N).toNat : ℝ) ≤ (k : ℝ) - 1 := by
        have hnat : ((i - N).toNat : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
        linarith
      have h1dx : dx ≤ ((k : ℝ) - 1) * dx := le_mul_of_one_le_left hdx_pos.le hk1_ge1
      have h2dx : 2 * (((i - N).toNat : ℝ) * dx) ≤ 2 * (((k : ℝ) - 1) * dx) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk0_le hdx_pos.le) (by norm_num)
      linarith
    have hsecond : (2 * gridPt N i + dx) * weight1 N γ_δ k ≤ 3 * weight2 N γ_δ k :=
      (mul_le_mul_of_nonneg_right hcoeff hw1_nn).trans <|
        by rw [show 3 * (((k : ℝ) - 1) * dx) * weight1 N γ_δ k =
            3 * ((((k : ℝ) - 1) * dx) * weight1 N γ_δ k) by ring]
           exact mul_le_mul_of_nonneg_left hwt (by norm_num)
    linarith
  have hlam1_eq : lam1 = dx * lam2 := lambda1_eq_dx_mul_lambda2 N N_T T
  have hsumC_eq : (∑ k ∈ S, lam1 / ((k : ℝ) - 1) * weight1 N γ_δ k) =
      lam2 * ∑ k ∈ S, dx / ((k : ℝ) - 1) * weight1 N γ_δ k := by
    rw [hlam1_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hDE_eq : (lam1 * I1 + lam2 * I2) + lam2 * I2 = lam2 * (2 * I2 + dx * I1) := by
    rw [hlam1_eq]; ring
  dsimp only
  rw [hsumC_eq, add_assoc _ _ (lam2 * I2), hDE_eq, ← mul_add]
  have hcomb :
      ∑ k ∈ S, (dx / ((k : ℝ) - 1) * weight1 N γ_δ k + (2 * gridPt N i + dx) * weight1 N γ_δ k) =
        ∑ k ∈ S, dx / ((k : ℝ) - 1) * weight1 N γ_δ k +
          2 * (gridPt N i * ∑ k ∈ S, weight1 N γ_δ k) + dx * ∑ k ∈ S, weight1 N γ_δ k := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hinner : ∑ k ∈ S, dx / ((k : ℝ) - 1) * weight1 N γ_δ k + (2 * I2 + dx * I1) ≤ 4 := by
    dsimp only [I2]; rw [hsum1] at *
    have heq :
        ∑ k ∈ S, dx / ((k : ℝ) - 1) * weight1 N γ_δ k +
            (2 * ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
              gridPt N i * ∑ k ∈ S, weight1 N γ_δ k) + dx * ∑ k ∈ S, weight1 N γ_δ k) =
          ∑ k ∈ S, (dx / ((k : ℝ) - 1) * weight1 N γ_δ k +
              (2 * gridPt N i + dx) * weight1 N γ_δ k) +
            2 * ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s := by
      rw [hcomb]; ring
    rw [heq]
    have hle_sum :
        ∑ k ∈ S, (dx / ((k : ℝ) - 1) * weight1 N γ_δ k +
            (2 * gridPt N i + dx) * weight1 N γ_δ k) ≤
          4 * ∫ s in (gridPt N i)..(horizon N r), s ^ 2 * γ_δ s := by
      rw [hsum2, Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    have hI0_nn : 0 ≤ ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s :=
      intervalIntegral.integral_nonneg (gridPt_nonneg_of_le hiN.le) fun s _ ↦
        mul_nonneg (sq_nonneg s) (rescaledKernel_nonneg hγ (horizon_nonneg N r) s)
    linarith
  calc
    lam2 * (∑ k ∈ S, dx / ((k : ℝ) - 1) * weight1 N γ_δ k + (2 * I2 + dx * I1))
      ≤ lam2 * 4 := mul_le_mul_of_nonneg_left hinner hlam2_nn
    _ ≤ (1 / 4) * 4 := mul_le_mul_of_nonneg_right hcfl (by norm_num)
    _ = 1 := by norm_num

private lemma growthTransitional_eq_convex_sum {N r N_T : ℕ} {T : ℝ} {γ_δ : ℝ → ℝ}
    {i : ℤ} (hiN : (N : ℤ) < i) (θ : ℝ) :
    let dx := Δx N
    let lam1 := lambda1 N N_T T
    let lam2 := lambda2 N N_T T
    let S := Finset.Icc ((i - N).toNat + 1) r
    let I1 := ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s
    let I2 := (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) + gridPt N i * I1
    let C : ℕ → ℝ := fun k ↦ lam1 / ((k : ℝ) - 1) * weight1 N γ_δ k
    let D : ℝ := lam1 * I1 + lam2 * I2
    let E : ℝ := lam2 * I2
    let sumC : ℝ := ∑ k ∈ S, C k
    let A : ℝ := 1 - (sumC + D + E)
    growthTransitional N r N_T T γ_δ i θ =
      (A : ℂ) + ∑ k ∈ S, (C k : ℂ) *
          Complex.exp (((-(θ * ((k : ℝ) - 1) * dx) : ℝ) : ℂ) * Complex.I)
        + (D : ℂ) * Complex.exp (((θ * dx : ℝ) : ℂ) * Complex.I)
        + (E : ℂ) * Complex.exp (((-(θ * dx) : ℝ) : ℂ) * Complex.I) := by
  dsimp only
  let dx := Δx N
  let lam1 := lambda1 N N_T T
  let lam2 := lambda2 N N_T T
  let S := Finset.Icc ((i - N).toNat + 1) r
  let I1 := ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s
  let I2 := (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) + gridPt N i * I1
  let C : ℕ → ℝ := fun k ↦ lam1 / ((k : ℝ) - 1) * weight1 N γ_δ k
  let D : ℝ := lam1 * I1 + lam2 * I2
  let E : ℝ := lam2 * I2
  let sumC : ℝ := ∑ k ∈ S, C k
  let A : ℝ := 1 - (sumC + D + E)
  rw [growthTransitional_def]
  have hsum_exp :
      ∑ k ∈ S, (C k : ℂ) * Complex.exp (((-(θ * ((k : ℝ) - 1) * dx) : ℝ) : ℂ) * Complex.I) =
        (lam1 : ℂ) * ∑ k ∈ S, ((Real.cos (θ * ((k : ℝ) - 1) * dx) - 1 : ℝ) : ℂ) /
            (((k : ℝ) - 1 : ℝ) : ℂ) * (weight1 N γ_δ k : ℂ)
          - (lam1 : ℂ) * ∑ k ∈ S, (Complex.I * (Real.sin (θ * ((k : ℝ) - 1) * dx) : ℂ)) /
            (((k : ℝ) - 1 : ℝ) : ℂ) * (weight1 N γ_δ k : ℂ)
          + (sumC : ℂ) := by
    dsimp only [sumC, C]
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
    have hk10 : (k : ℂ) - 1 ≠ 0 := by
      have h2k : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk1R : (k : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
      exact_mod_cast hk1R
    have h2 : Complex.exp (((-(θ * ((k : ℝ) - 1) * dx) : ℝ) : ℂ) * Complex.I) =
        1 + ((Real.cos (θ * ((k : ℝ) - 1) * dx) - 1 : ℝ) : ℂ) -
          Complex.I * (Real.sin (θ * ((k : ℝ) - 1) * dx) : ℂ) :=
      (eq_add_of_sub_eq' (exp_neg_sub_one (θ * ((k : ℝ) - 1) * dx))).trans (by ring)
    rw [h2]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one]
    field_simp [hk10]; ring
  have hDp : (D : ℂ) * Complex.exp (((θ * dx : ℝ) : ℂ) * Complex.I) =
      (D : ℂ) + (lam1 : ℂ) * (I1 : ℂ) *
        ((Real.cos (θ * dx) : ℂ) + Complex.I * (Real.sin (θ * dx) : ℂ) - 1) +
      (lam2 : ℂ) * (I2 : ℂ) *
        ((Real.cos (θ * dx) : ℂ) + Complex.I * (Real.sin (θ * dx) : ℂ) - 1) := by
    have h2 : Complex.exp (((θ * dx : ℝ) : ℂ) * Complex.I) =
        1 + ((Real.cos (θ * dx) : ℂ) + Complex.I * (Real.sin (θ * dx) : ℂ) - 1) := by
      rw [← exp_pos_sub_one]; ring
    dsimp only [D]; rw [h2]; simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hEm : (E : ℂ) * Complex.exp (((-(θ * dx) : ℝ) : ℂ) * Complex.I) =
      (E : ℂ) + (lam2 : ℂ) * (I2 : ℂ) *
        ((Real.cos (θ * dx) : ℂ) - Complex.I * (Real.sin (θ * dx) : ℂ) - 1) := by
    have h1 := exp_neg_sub_one (θ * dx)
    rw [Complex.ofReal_sub, Complex.ofReal_one] at h1
    have h2 : Complex.exp (((-(θ * dx) : ℝ) : ℂ) * Complex.I) =
        1 + ((Real.cos (θ * dx) : ℂ) - Complex.I * (Real.sin (θ * dx) : ℂ) - 1) :=
      (eq_add_of_sub_eq' h1).trans (by ring)
    dsimp only [E]; rw [h2]; simp only [Complex.ofReal_mul]; ring
  have hADE : (A : ℂ) + (sumC : ℂ) + (D : ℂ) + (E : ℂ) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
    dsimp only [A]; norm_cast; ring
  have hcos2 : (lam2 : ℂ) * (I2 : ℂ) *
        ((Real.cos (θ * dx) : ℂ) + Complex.I * (Real.sin (θ * dx) : ℂ) - 1) +
      (lam2 : ℂ) * (I2 : ℂ) *
        ((Real.cos (θ * dx) : ℂ) - Complex.I * (Real.sin (θ * dx) : ℂ) - 1) =
      (lam2 : ℂ) * (I2 : ℂ) * ((2 * Real.cos (θ * dx) - 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [hsum_exp, hDp, hEm]
  change _ = (A : ℂ) + _ + _ + _
  linear_combination -hADE - hcos2

/-- **Transitional Von Neumann Stability**:
under the DMP/CFL bound `λ₂ ≤ 1 / 4`, the transitional amplification factor satisfies
`‖growthTransitional ... θ‖ ≤ 1` for every `N < i ≤ N + r` and `θ : ℝ`. -/
theorem norm_growthTransitional_le_one {N r N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hT : 0 ≤ T) (hcfl : lambda2 N N_T T ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {i : ℤ} (hiN : (N : ℤ) < i)
    (hir : i ≤ (N : ℤ) + r) (θ : ℝ) :
    ‖growthTransitional N r N_T T (rescaledKernel (horizon N r) γ) i θ‖ ≤ 1 := by
  let γ_δ := rescaledKernel (horizon N r) γ
  let dx := Δx N
  let lam1 := lambda1 N N_T T
  let lam2 := lambda2 N N_T T
  have hlam1_nn : 0 ≤ lam1 := lambda1_nonneg hT N N_T
  have hlam2_nn : 0 ≤ lam2 := lambda2_nonneg hT N N_T
  let S := Finset.Icc ((i - N).toNat + 1) r
  let I1 := ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s
  let I2 := (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) + gridPt N i * I1
  let C : ℕ → ℝ := fun k ↦ lam1 / ((k : ℝ) - 1) * weight1 N γ_δ k
  let D : ℝ := lam1 * I1 + lam2 * I2
  let E : ℝ := lam2 * I2
  let sumC : ℝ := ∑ k ∈ S, C k
  let A : ℝ := 1 - (sumC + D + E)
  have hI1_nn : 0 ≤ I1 :=
    intervalIntegral.integral_nonneg (gridPt_le_horizon_of_le hir) fun s hs ↦
      mul_nonneg ((gridPt_nonneg_of_le hiN.le).trans hs.1)
        (rescaledKernel_nonneg hγ (horizon_nonneg N r) s)
  have hI0_nn : 0 ≤ ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s :=
    intervalIntegral.integral_nonneg (gridPt_nonneg_of_le hiN.le) fun s _ ↦
      mul_nonneg (sq_nonneg s) (rescaledKernel_nonneg hγ (horizon_nonneg N r) s)
  have hI2_nn : 0 ≤ I2 := add_nonneg hI0_nn (mul_nonneg (gridPt_nonneg_of_le hiN.le) hI1_nn)
  have hC_nn : ∀ k ∈ S, 0 ≤ C k := fun k hk ↦ by
    have hk2 : 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    exact mul_nonneg (div_nonneg hlam1_nn hk1)
      (weight1_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k)
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hlam1_nn hI1_nn) (mul_nonneg hlam2_nn hI2_nn)
  have hE_nn : 0 ≤ E := mul_nonneg hlam2_nn hI2_nn
  have hAA_le : sumC + D + E ≤ 1 := transitional_cfl_sum_le_one hN hr hT hcfl hγ hiN hir
  have hA_nn : 0 ≤ A := by dsimp only [A]; linarith
  rw [growthTransitional_eq_convex_sum hiN θ]
  have hn1 : ‖(A : ℂ) + ∑ k ∈ S, (C k : ℂ) *
      Complex.exp (((-(θ * ((k : ℝ) - 1) * dx) : ℝ) : ℂ) * Complex.I)‖ ≤ A + sumC := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg hA_nn]
    · refine (norm_sum_le S _).trans_eq ?_
      dsimp only [sumC]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hC_nn k hk),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hn2 : ‖(D : ℂ) * Complex.exp (((θ * dx : ℝ) : ℂ) * Complex.I)‖ = D := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD_nn,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hn3 : ‖(E : ℂ) * Complex.exp (((-(θ * dx) : ℝ) : ℂ) * Complex.I)‖ = E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE_nn,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc
    ‖(A : ℂ) + ∑ k ∈ S, (C k : ℂ) *
          Complex.exp (((-(θ * ((k : ℝ) - 1) * dx) : ℝ) : ℂ) * Complex.I) +
        (D : ℂ) * Complex.exp (((θ * dx : ℝ) : ℂ) * Complex.I) +
        (E : ℂ) * Complex.exp (((-(θ * dx) : ℝ) : ℂ) * Complex.I)‖
      ≤ ‖(A : ℂ) + ∑ k ∈ S, (C k : ℂ) *
            Complex.exp (((-(θ * ((k : ℝ) - 1) * dx) : ℝ) : ℂ) * Complex.I) +
          (D : ℂ) * Complex.exp (((θ * dx : ℝ) : ℂ) * Complex.I)‖ +
        ‖(E : ℂ) * Complex.exp (((-(θ * dx) : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ ≤ (‖(A : ℂ) + ∑ k ∈ S, (C k : ℂ) *
            Complex.exp (((-(θ * ((k : ℝ) - 1) * dx) : ℝ) : ℂ) * Complex.I)‖ +
          ‖(D : ℂ) * Complex.exp (((θ * dx : ℝ) : ℂ) * Complex.I)‖) +
        ‖(E : ℂ) * Complex.exp (((-(θ * dx) : ℝ) : ℂ) * Complex.I)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (A + sumC + D) + E := by linarith
    _ = 1 := by dsimp only [A]; ring

/-- **Sharpness Witness for the Transitional CFL Threshold**:
for `N = 4`, `r = 2`, `i = 5`, `T = 9 / 320`, `N_T = 1` (`λ₂ = 9 / 20 < 1 / 2`) with the constant
kernel profile, the transitional amplification factor at `θ = 4π` has modulus `5 / 4 > 1`,
confirming that the transitional CFL stability threshold is strictly less than `1 / 2`. -/
theorem exists_norm_growthTransitional_gt_one_of_lt_half :
    lambda2 4 1 (9 / 320) < 1 / 2 ∧
      1 < ‖growthTransitional 4 2 1 (9 / 320)
        (rescaledKernel (horizon 4 2) constKernelProfile) 5 (4 * Real.pi)‖ := by
  have hlam2 : lambda2 4 1 (9 / 320) = 9 / 20 := by
    simp only [lambda2_def, Δt_def, Δx_def]; norm_num
  have hlam1 : lambda1 4 1 (9 / 320) = 9 / 80 := by
    simp only [lambda1_def, Δt_def, Δx_def]; norm_num
  have hhor : horizon 4 2 = 1 / 2 := by
    simp only [horizon_def, Δx_def]; norm_num
  have hgrid : gridPt 4 5 = 1 / 4 := by
    simp only [gridPt_apply, Δx_def]; norm_num
  let γ_δ := rescaledKernel (horizon 4 2) constKernelProfile
  have hker_eq : ∀ s ∈ Icc (0 : ℝ) (1 / 2), γ_δ s = 24 := by
    intro s hs
    dsimp only [γ_δ]
    rw [rescaledKernel_constKernelProfile_eq (by rw [hhor]; norm_num)]
    have hmem : s ∈ Icc (-(horizon 4 2)) (horizon 4 2) := by
      rw [hhor]; exact ⟨by linarith [hs.1], hs.2⟩
    simp only [hmem, ↓reduceIte]
    rw [hhor]; norm_num
  have hI1 : ∫ s in (gridPt 4 5)..(horizon 4 2), s * γ_δ s = 9 / 4 := by
    rw [hgrid, hhor]
    have hcongr : ∫ s in (1 / 4 : ℝ)..(1 / 2), s * γ_δ s =
        ∫ s in (1 / 4 : ℝ)..(1 / 2), 24 * s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hs
      rw [hker_eq s ⟨by linarith [hs.1], hs.2⟩]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hw1_2 : weight1 4 γ_δ 2 = 9 / 4 := by
    rw [weight1_def]
    have hdx : (((2 - 1 : ℕ) : ℝ) * Δx 4) = 1 / 4 := by simp only [Δx_def]; norm_num
    have hdx2 : ((2 : ℕ) : ℝ) * Δx 4 = 1 / 2 := by simp only [Δx_def]; norm_num
    rw [hdx, hdx2, ← hgrid, ← hhor]
    exact hI1
  have hI0 : ∫ s in (0 : ℝ)..(gridPt 4 5), s ^ 2 * γ_δ s = 1 / 8 := by
    rw [hgrid]
    have hcongr : ∫ s in (0 : ℝ)..(1 / 4), s ^ 2 * γ_δ s =
        ∫ s in (0 : ℝ)..(1 / 4), 24 * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hs
      rw [hker_eq s ⟨hs.1, by linarith [hs.2]⟩]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hS : Finset.Icc ((5 - ((4 : ℕ) : ℤ)).toNat + 1) 2 = {2} := by decide
  have hdx4 : Δx 4 = 1 / 4 := by simp [Δx_def]
  have hgt : growthTransitional 4 2 1 (9 / 320) γ_δ 5 (4 * Real.pi) = ((-5 / 4 : ℝ) : ℂ) := by
    rw [growthTransitional_def, hS, Finset.sum_singleton, Finset.sum_singleton]
    rw [hlam1, hlam2, hI1, hI0, hgrid, hw1_2, hdx4]
    have harg : 4 * Real.pi * (((2 : ℕ) : ℝ) - 1) * (1 / 4) = Real.pi := by push_cast; ring
    have harg1 : 4 * Real.pi * (1 / 4) = Real.pi := by ring
    rw [harg, harg1, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  refine ⟨by rw [hlam2]; norm_num, ?_⟩
  rw [hgt, Complex.norm_real, Real.norm_eq_abs]
  norm_num

end StabilityBounds

end Papers.arxiv_2105_00601
