module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_04059.ExceptionalGegenbauer

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Confluent Darboux Recursion, Weight Positivity, and Norm Transformation

Formalizes the analytic and norm-transformation results of Section 4.3 (`\label{subsec:CDTGeg}`,
lines 1708–1836) of `arxiv-xgegen.tex` (`arXiv:2110.04059v1`) under
standard Lean axioms:

* The cumulative weighted inner product integral
  `ρ_{i j}(z) = ∫_{-1}^z π_i(u) π_j(u) W_τ^{(α)}(u) du`, its continuity, differentiability on
  `(-1, 1)`, monotonicity for `i = j`, and endpoint evaluations.
* The one-step confluent Darboux recursion for `ρ_{m; i j}` both algebraically in `RatFunc ℝ` and
  analytically on `[-1, 1]`.
* The exact positivity criterion for `τ_m` on `[-1, 1]` in terms of `1 + t ν_m > 0`.
* The transformed `L²`-norm formulas, orthogonality, nonvanishing of `π_{m; i}`, and recovery of
  the deformation parameter `t = ν_{m; m}⁻¹ - ν_m⁻¹`.
* A concrete counterexample on the classical Legendre family (`α = 1/2`, `τ = 1`) showing that the
  printed formula `\label{eq:numi2}` (`ν_{m; i}⁻¹ = ν_m⁻¹ + δ_{i m} t`) requires `ν_i⁻¹` in place
  of `ν_m⁻¹`.

## Main declarations

* `gegenbauerCDTRho`, `gegenbauerCDTRho_def`, `gegenbauerCDTRho_comm`, `gegenbauerCDTRho_neg_one`,
  `gegenbauerCDTRho_one_self`, `gegenbauerCDTRho_one_eq_zero_of_ne`,
  `continuousOn_gegenbauerCDTRho`, `hasDerivAt_gegenbauerCDTRho`,
  `monotoneOn_gegenbauerCDTRho_self`, `gegenbauerCDTRho_self_nonneg_and_le_norm`.
* `gegenbauerCDTRhoStep`, `gegenbauerCDTRhoStep_def`, `gegenbauerCDTRhoStep_zero`,
  `deriv_gegenbauerCDTRhoStep`, `gegenbauerCDTRho_step_eq`.
* `one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff`, `gegenbauerCDTTau_pos_on_Icc_iff`,
  `gegenbauerCDTTau_ne_zero_on_Icc_of_pos`.
* `gegenbauerNorm_cdtPi_eq`, `inv_gegenbauerNorm_cdtPi_eq`, `gegenbauerNorm_cdtPi_pos`,
  `cdtPi_ne_zero_of_norm_pos`, `gegenbauerCDTRho_cdtPi_one_eq_zero_of_ne`,
  `deformationParam_eq_inv_norm_sub`, `inv_gegenbauerNorm_cdtPi_self_eq_mul`.
* `not_printed_prop_norms_eq_numi2`.

## Source correspondence

* `arxiv-xgegen.tex` (`arXiv:2110.04059v1`, lines 1708–1836):
  - `\label{eq:rhoij}`, `\label{eq:rhomij}`:
    `gegenbauerCDTRho`, `gegenbauerCDTRho_one_self`.
  - `\label{prop:rho2step}`, `\label{eq:rho2step}`:
    `gegenbauerCDTRhoStep`, `deriv_gegenbauerCDTRhoStep`, `gegenbauerCDTRho_step_eq`.
  - `\label{prop:taumpos}`:
    `one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff`, `gegenbauerCDTTau_pos_on_Icc_iff`,
    `gegenbauerCDTTau_ne_zero_on_Icc_of_pos`.
  - `\label{prop:norms}`, `\label{eq:numi2}`:
    `gegenbauerNorm_cdtPi_eq`, `inv_gegenbauerNorm_cdtPi_eq`, `gegenbauerNorm_cdtPi_pos`,
    `cdtPi_ne_zero_of_norm_pos`, `not_printed_prop_norms_eq_numi2`.
  - Remark 4.14 (lines 1824–1836):
    `deformationParam_eq_inv_norm_sub`, `inv_gegenbauerNorm_cdtPi_self_eq_mul`.

## Formalization Notes

* In `arXiv:2110.04059v1`, `\label{eq:numi2}` (line 1801) prints `ν_{m; i}⁻¹ = ν_m⁻¹ + δ_{i m} t`
  instead of `ν_{m; i}⁻¹ = ν_i⁻¹ + δ_{i m} t` (and line 1813 prints `ν_{m; m} = ν_m` instead of
  `ν_{m; i} = ν_i` for `i ≠ m`). The corrected statement is proved in
  `inv_gegenbauerNorm_cdtPi_eq`, and `not_printed_prop_norms_eq_numi2` refutes the printed
  equation at `α = 1/2`, `τ = 1`, `m = 0`, `i = 1`, `t = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_04059

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### Private Helpers -/

private lemma intervalIntegrable_poly_mul_gegenbauerWeight {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π₁ π₂ : ℝ[X]) :
    IntervalIntegrable (fun u ↦ π₁.eval u * π₂.eval u * gegenbauerWeight α τ u)
      volume (-1) 1 := by
  have h := intervalIntegrable_gegenbauerWeight_mul hα hτ
    (g := fun u ↦ π₁.eval u * π₂.eval u) (π₁.continuous.mul π₂.continuous).continuousOn
  exact h.congr fun u _ ↦ mul_comm _ _

private lemma intervalIntegrable_poly_mul_gegenbauerWeight_sub {α : ℝ} (hα : -1 / 2 < α)
    {τ : ℝ[X]} (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π₁ π₂ : ℝ[X])
    {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ π₁.eval u * π₂.eval u * gegenbauerWeight α τ u) volume a b := by
  refine (intervalIntegrable_poly_mul_gegenbauerWeight hα hτ π₁ π₂).mono_set ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact Set.uIcc_subset_Icc ha hb

private lemma continuousAt_gegenbauerWeight {α : ℝ} {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    ContinuousAt (gegenbauerWeight α τ) z := by
  have hfun : gegenbauerWeight α τ = fun u : ℝ ↦ (1 - u ^ 2) ^ (α - 1 / 2) / (τ.eval u) ^ 2 :=
    funext fun u ↦ gegenbauerWeight_def α τ u
  rw [hfun]
  have h1z : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have hnum : ContinuousAt (fun u : ℝ ↦ (1 - u ^ 2) ^ (α - 1 / 2)) z :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl h1z))
  have hden : ContinuousAt (fun u : ℝ ↦ (τ.eval u) ^ 2) z := (τ.continuous.pow 2).continuousAt
  exact hnum.div hden (pow_ne_zero 2 (hτ z (Set.Ioo_subset_Icc_self hz)))

private lemma continuousOn_poly_mul_gegenbauerWeight_Ioo {α : ℝ} {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π₁ π₂ : ℝ[X]) :
    ContinuousOn (fun u ↦ π₁.eval u * π₂.eval u * gegenbauerWeight α τ u) (Set.Ioo (-1 : ℝ) 1) :=
  fun _ hz ↦
    (((π₁.continuous.mul π₂.continuous).continuousAt).mul
      (continuousAt_gegenbauerWeight hτ hz)).continuousWithinAt

/-! ### Cumulative Weighted Inner Product Integral -/

/-- The cumulative weighted inner product integral
`ρ_{i j}(z) = ∫_{-1}^z π₁(u) π₂(u) W_τ^{(α)}(u) du`. -/
def gegenbauerCDTRho (α : ℝ) (τ π₁ π₂ : ℝ[X]) (z : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..z, π₁.eval u * π₂.eval u * gegenbauerWeight α τ u

/-- Definitional expansion of `gegenbauerCDTRho`. -/
theorem gegenbauerCDTRho_def (α : ℝ) (τ π₁ π₂ : ℝ[X]) (z : ℝ) :
    gegenbauerCDTRho α τ π₁ π₂ z =
      ∫ u in (-1 : ℝ)..z, π₁.eval u * π₂.eval u * gegenbauerWeight α τ u := by
  rfl

/-- Symmetry of `gegenbauerCDTRho` in its two polynomial arguments. -/
theorem gegenbauerCDTRho_comm (α : ℝ) (τ π₁ π₂ : ℝ[X]) (z : ℝ) :
    gegenbauerCDTRho α τ π₁ π₂ z = gegenbauerCDTRho α τ π₂ π₁ z := by
  rw [gegenbauerCDTRho_def, gegenbauerCDTRho_def]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- At the left endpoint `z = -1`, `gegenbauerCDTRho` vanishes identically. -/
@[simp, grind =]
theorem gegenbauerCDTRho_neg_one (α : ℝ) (τ π₁ π₂ : ℝ[X]) :
    gegenbauerCDTRho α τ π₁ π₂ (-1) = 0 := by
  rw [gegenbauerCDTRho_def, intervalIntegral.integral_same]

/-- At the right endpoint `z = 1`, the diagonal integral `ρ_{i i}(1)` equals the squared norm
`gegenbauerNorm α τ π`. -/
theorem gegenbauerCDTRho_one_self (α : ℝ) (τ π : ℝ[X]) :
    gegenbauerCDTRho α τ π π 1 = gegenbauerNorm α τ π := by
  rw [gegenbauerCDTRho_def, gegenbauerNorm_def]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- For distinct eigenpolynomials of an exceptional Gegenbauer eigenfamily, the right-endpoint
integral `ρ_{i j}(1)` vanishes. -/
theorem gegenbauerCDTRho_one_eq_zero_of_ne {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]} {π : ℕ → ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π) {i j : ℕ} (hij : i ≠ j) :
    gegenbauerCDTRho α τ (π i) (π j) 1 = 0 := by
  rw [gegenbauerCDTRho_def]
  exact integral_mul_gegenbauerWeight_eq_zero hα hτ hfam hij

/-- Continuity of `gegenbauerCDTRho α τ π₁ π₂` on `[-1, 1]` for `-1 / 2 < α` and `τ` nonvanishing
on `[-1, 1]`. -/
theorem continuousOn_gegenbauerCDTRho {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π₁ π₂ : ℝ[X]) :
    ContinuousOn (gegenbauerCDTRho α τ π₁ π₂) (Set.Icc (-1 : ℝ) 1) := by
  have hfun : gegenbauerCDTRho α τ π₁ π₂ =
      fun z ↦ ∫ u in (-1 : ℝ)..z, π₁.eval u * π₂.eval u * gegenbauerWeight α τ u :=
    funext fun z ↦ gegenbauerCDTRho_def α τ π₁ π₂ z
  rw [hfun]
  have hint := intervalIntegrable_poly_mul_gegenbauerWeight hα hτ π₁ π₂
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint
    (by simp : (-1 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1)
  rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hcont

/-- Differentiability of `gegenbauerCDTRho α τ π₁ π₂` on the open interval `(-1, 1)` with
derivative `π₁(z) π₂(z) W_τ^{(α)}(z)`. -/
theorem hasDerivAt_gegenbauerCDTRho {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π₁ π₂ : ℝ[X]) {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (gegenbauerCDTRho α τ π₁ π₂)
      (π₁.eval z * π₂.eval z * gegenbauerWeight α τ z) z := by
  have hfun : gegenbauerCDTRho α τ π₁ π₂ =
      fun x ↦ ∫ u in (-1 : ℝ)..x, π₁.eval u * π₂.eval u * gegenbauerWeight α τ u :=
    funext fun x ↦ gegenbauerCDTRho_def α τ π₁ π₂ x
  rw [hfun]
  have hint := intervalIntegrable_poly_mul_gegenbauerWeight_sub hα hτ π₁ π₂
    ⟨le_rfl, by norm_num⟩ (Set.Ioo_subset_Icc_self hz)
  have hcont_at : ContinuousAt (fun u ↦ π₁.eval u * π₂.eval u * gegenbauerWeight α τ u) z :=
    ((π₁.continuous.mul π₂.continuous).continuousAt).mul (continuousAt_gegenbauerWeight hτ hz)
  have hmeas : StronglyMeasurableAtFilter
      (fun u ↦ π₁.eval u * π₂.eval u * gegenbauerWeight α τ u) (𝓝 z) volume :=
    (continuousOn_poly_mul_gegenbauerWeight_Ioo hτ π₁ π₂).stronglyMeasurableAtFilter
      isOpen_Ioo z hz
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

/-- Monotonicity of the diagonal cumulative integral `z ↦ ρ_{i i}(z)` on `[-1, 1]`. -/
theorem monotoneOn_gegenbauerCDTRho_self {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π : ℝ[X]) :
    MonotoneOn (gegenbauerCDTRho α τ π π) (Set.Icc (-1 : ℝ) 1) := by
  intro a ha b hb hab
  rw [gegenbauerCDTRho_def, gegenbauerCDTRho_def]
  have h1 := intervalIntegrable_poly_mul_gegenbauerWeight_sub hα hτ π π ⟨le_rfl, by norm_num⟩ ha
  have h2 := intervalIntegrable_poly_mul_gegenbauerWeight_sub hα hτ π π ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnonneg : 0 ≤ ∫ u in a..b, π.eval u * π.eval u * gegenbauerWeight α τ u := by
    refine intervalIntegral.integral_nonneg hab fun u hu ↦ ?_
    have hu_icc : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans ha.1 hu.1, le_trans hu.2 hb.2⟩
    exact mul_nonneg (mul_self_nonneg _) (gegenbauerWeight_nonneg α τ hu_icc)
  linarith

/-- On `[-1, 1]`, the diagonal cumulative integral `ρ_{i i}(z)` satisfies
`0 ≤ ρ_{i i}(z) ≤ gegenbauerNorm α τ π`. -/
theorem gegenbauerCDTRho_self_nonneg_and_le_norm {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π : ℝ[X]) {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ gegenbauerCDTRho α τ π π z ∧ gegenbauerCDTRho α τ π π z ≤ gegenbauerNorm α τ π := by
  have hmono := monotoneOn_gegenbauerCDTRho_self hα hτ π
  refine ⟨?_, ?_⟩
  · have h := hmono ⟨le_rfl, by norm_num⟩ hz hz.1
    rwa [gegenbauerCDTRho_neg_one] at h
  · have h := hmono hz ⟨by norm_num, le_rfl⟩ hz.2
    rwa [gegenbauerCDTRho_one_self] at h

/-! ### Part 1: One-Step Confluent Darboux Recursion for `ρ_{m; i j}` -/

/-- The one-step confluent Darboux recursion formula for rational antiderivatives:
`ρ_{m; i j} = ρ_{i j} - t ρ_{m i} ρ_{m j} / (1 + t ρ_{m m})`. -/
def gegenbauerCDTRhoStep (ρ_ij ρ_mi ρ_mj ρ_mm : RatFunc ℝ) (t : ℝ) : RatFunc ℝ :=
  ρ_ij - RatFunc.C t * ρ_mi * ρ_mj / (1 + RatFunc.C t * ρ_mm)

/-- Definitional expansion of `gegenbauerCDTRhoStep`. -/
theorem gegenbauerCDTRhoStep_def (ρ_ij ρ_mi ρ_mj ρ_mm : RatFunc ℝ) (t : ℝ) :
    gegenbauerCDTRhoStep ρ_ij ρ_mi ρ_mj ρ_mm t =
      ρ_ij - RatFunc.C t * ρ_mi * ρ_mj / (1 + RatFunc.C t * ρ_mm) := by
  rfl

/-- At `t = 0`, the one-step recursion reduces to `ρ_ij`. -/
@[simp, grind =]
theorem gegenbauerCDTRhoStep_zero (ρ_ij ρ_mi ρ_mj ρ_mm : RatFunc ℝ) :
    gegenbauerCDTRhoStep ρ_ij ρ_mi ρ_mj ρ_mm 0 = ρ_ij := by
  simp [gegenbauerCDTRhoStep_def]

/-- Algebraic derivative identity in `RatFunc ℝ` for the one-step confluent Darboux recursion
`gegenbauerCDTRhoStep`. -/
theorem deriv_gegenbauerCDTRhoStep {ρ_ij ρ_mi ρ_mj ρ_mm : RatFunc ℝ} {τ π_i π_j π_m : ℝ[X]}
    {α t : ℝ} (hden : 1 + RatFunc.C t * ρ_mm ≠ 0)
    (hd_ij : RatFunc.deriv ρ_ij =
      algebraMap ℝ[X] (RatFunc ℝ) (π_i * π_j * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hd_mi : RatFunc.deriv ρ_mi =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_i * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hd_mj : RatFunc.deriv ρ_mj =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_j * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hd_mm : RatFunc.deriv ρ_mm =
      algebraMap ℝ[X] (RatFunc ℝ) (π_m * π_m * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2))
    (hτ : τ ≠ 0) :
    RatFunc.deriv (gegenbauerCDTRhoStep ρ_ij ρ_mi ρ_mj ρ_mm t) =
      ((1 + RatFunc.C t * ρ_mm) * algebraMap ℝ[X] (RatFunc ℝ) π_i -
          RatFunc.C t * ρ_mi * algebraMap ℝ[X] (RatFunc ℝ) π_m) *
        ((1 + RatFunc.C t * ρ_mm) * algebraMap ℝ[X] (RatFunc ℝ) π_j -
          RatFunc.C t * ρ_mj * algebraMap ℝ[X] (RatFunc ℝ) π_m) *
        algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerWeightPoly α) /
          (algebraMap ℝ[X] (RatFunc ℝ) τ * (1 + RatFunc.C t * ρ_mm)) ^ 2 := by
  have hT : algebraMap ℝ[X] (RatFunc ℝ) τ ≠ 0 := RatFunc.algebraMap_ne_zero hτ
  rw [gegenbauerCDTRhoStep_def, RatFunc.deriv_sub, RatFunc.deriv_div', RatFunc.deriv_mul,
    RatFunc.deriv_mul, RatFunc.deriv_add, RatFunc.deriv_one, RatFunc.deriv_mul, RatFunc.deriv_C]
  simp only [zero_mul, zero_add]
  rw [hd_ij, hd_mi, hd_mj, hd_mm]
  simp only [map_mul, map_pow]
  field_simp [hden, hT]
  ring

/-- Analytic one-step confluent Darboux integral identity on `[-1, 1]`:
`ρ_{m; i j}(z) = ρ_{i j}(z) - t ρ_{m i}(z) ρ_{m j}(z) / (1 + t ρ_{m m}(z))`. -/
theorem gegenbauerCDTRho_step_eq {α : ℝ} (hα : -1 / 2 < α)
    {τ τ_m π_i π_j π_m π_mi π_mj : ℝ[X]} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (h1t : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 1 + t * gegenbauerCDTRho α τ π_m π_m z ≠ 0)
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ π_m π_m z))
    (hπmi : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mi.eval z = (1 + t * gegenbauerCDTRho α τ π_m π_m z) * π_i.eval z -
        t * gegenbauerCDTRho α τ π_m π_i z * π_m.eval z)
    (hπmj : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mj.eval z = (1 + t * gegenbauerCDTRho α τ π_m π_m z) * π_j.eval z -
        t * gegenbauerCDTRho α τ π_m π_j z * π_m.eval z)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    gegenbauerCDTRho α τ_m π_mi π_mj z =
      gegenbauerCDTRho α τ π_i π_j z -
        t * gegenbauerCDTRho α τ π_m π_i z * gegenbauerCDTRho α τ π_m π_j z /
          (1 + t * gegenbauerCDTRho α τ π_m π_m z) := by
  let F : ℝ → ℝ := fun u ↦
    gegenbauerCDTRho α τ π_i π_j u -
      t * gegenbauerCDTRho α τ π_m π_i u * gegenbauerCDTRho α τ π_m π_j u /
        (1 + t * gegenbauerCDTRho α τ π_m π_m u)
  have hτm_ne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, τ_m.eval u ≠ 0 := fun u hu ↦ by
    rw [hτm u hu]; exact mul_ne_zero (hτ u hu) (h1t u hu)
  have hF_cont : ContinuousOn F (Set.Icc (-1 : ℝ) z) := by
    have hcont1 : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
      refine (continuousOn_gegenbauerCDTRho hα hτ π_i π_j).sub ?_
      refine ((continuousOn_const.mul (continuousOn_gegenbauerCDTRho hα hτ π_m π_i)).mul
        (continuousOn_gegenbauerCDTRho hα hτ π_m π_j)).div
        (continuousOn_const.add (continuousOn_const.mul
          (continuousOn_gegenbauerCDTRho hα hτ π_m π_m))) h1t
    exact hcont1.mono (Set.Icc_subset_Icc_right hz.2)
  have hF_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) z,
      HasDerivAt F (π_mi.eval u * π_mj.eval u * gegenbauerWeight α τ_m u) u := by
    intro u hu
    have hu_ioo : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hu.1, lt_of_lt_of_le hu.2 hz.2⟩
    have hu_icc : u ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hu_ioo
    have hd_ij := hasDerivAt_gegenbauerCDTRho hα hτ π_i π_j hu_ioo
    have hd_mi := hasDerivAt_gegenbauerCDTRho hα hτ π_m π_i hu_ioo
    have hd_mj := hasDerivAt_gegenbauerCDTRho hα hτ π_m π_j hu_ioo
    have hd_mm := hasDerivAt_gegenbauerCDTRho hα hτ π_m π_m hu_ioo
    have hnum_d := ((hd_mi.const_mul t).mul hd_mj)
    have hden_d := (hd_mm.const_mul t).const_add (1 : ℝ)
    have hD : 1 + t * gegenbauerCDTRho α τ π_m π_m u ≠ 0 := h1t u hu_icc
    have hF_d : HasDerivAt F _ u := hd_ij.sub (hnum_d.div hden_d hD)
    refine hF_d.congr_deriv ?_
    have hW : gegenbauerWeight α τ_m u =
        gegenbauerWeight α τ u / (1 + t * gegenbauerCDTRho α τ π_m π_m u) ^ 2 := by
      rw [gegenbauerWeight_def, gegenbauerWeight_def, hτm u hu_icc, mul_pow, div_div]
    rw [hπmi u hu_icc, hπmj u hu_icc, hW]
    dsimp only [Pi.mul_apply]
    field_simp [hD]
    ring
  have hf_int := intervalIntegrable_poly_mul_gegenbauerWeight_sub hα hτm_ne π_mi π_mj
    ⟨le_rfl, by norm_num⟩ hz
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hF_cont hF_deriv hf_int
  have hF_neg1 : F (-1) = 0 := by simp [F]
  rw [gegenbauerCDTRho_def, hftc, hF_neg1, sub_zero]

/-! ### Part 2: Positivity of `τ_m` on `[-1, 1]` -/

/-- The confluent Darboux factor `1 + t ρ_{m m}(z)` is strictly positive on `[-1, 1]` if and only
if its right-endpoint value `1 + t ν_m` is strictly positive. -/
theorem one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π_m : ℝ[X]) (t : ℝ) :
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + t * gegenbauerCDTRho α τ π_m π_m z) ↔
      0 < 1 + t * gegenbauerNorm α τ π_m := by
  constructor
  · intro h
    have h1 := h 1 ⟨by norm_num, le_rfl⟩
    rwa [gegenbauerCDTRho_one_self] at h1
  · intro h1 z hz
    obtain ⟨hnonneg, hle⟩ := gegenbauerCDTRho_self_nonneg_and_le_norm hα hτ π_m hz
    rcases le_or_gt 0 t with ht | ht
    · have : 0 ≤ t * gegenbauerCDTRho α τ π_m π_m z := mul_nonneg ht hnonneg
      linarith
    · have : t * gegenbauerNorm α τ π_m ≤ t * gegenbauerCDTRho α τ π_m π_m z :=
        mul_le_mul_of_nonpos_left hle ht.le
      linarith

/-- Assuming `τ(z) > 0` for all `z ∈ [-1, 1]`, the transformed denominator polynomial
`τ_m(z) = τ(z) (1 + t ρ_{m m}(z))` is strictly positive on `[-1, 1]` if and only if
`1 + t ν_m > 0`. -/
theorem gegenbauerCDTTau_pos_on_Icc_iff {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_m : ℝ[X]} {t : ℝ}
    (hτ_pos : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 < τ.eval z)
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ π_m π_m z)) :
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 < τ_m.eval z) ↔ 0 < 1 + t * gegenbauerNorm α τ π_m := by
  have hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0 := fun z hz ↦ (hτ_pos z hz).ne'
  rw [← one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff hα hτ π_m t]
  refine forall₂_congr fun z hz ↦ ?_
  rw [hτm z hz, mul_pos_iff_of_pos_left (hτ_pos z hz)]

/-- If `τ` does not vanish on `[-1, 1]` and `1 + t ν_m > 0`, then `τ_m` does not vanish on
`[-1, 1]`. -/
theorem gegenbauerCDTTau_ne_zero_on_Icc_of_pos {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_m : ℝ[X]}
    {t : ℝ} (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ π_m)
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ π_m π_m z)) :
    ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ_m.eval z ≠ 0 := by
  have hpos := (one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff hα hτ π_m t).mpr h1t
  intro z hz
  rw [hτm z hz]
  exact mul_ne_zero (hτ z hz) (hpos z hz).ne'

/-! ### Part 3: Transformed Norms, Orthogonality, and Parameter Recovery -/

/-- Exact norm formula for the transformed eigenpolynomials `π_{m; i}` under a one-step confluent
Darboux transformation with `1 + t ν_m > 0`:
`ν_{m; i} = ν_m / (1 + t ν_m)` for `i = m`, and `ν_{m; i} = ν_i` for `i ≠ m`. -/
theorem gegenbauerNorm_cdtPi_eq {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_mi : ℝ[X]} {π : ℕ → ℝ[X]}
    {m i : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ (π m))
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ (π m) (π m) z))
    (hπmi : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mi.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π i).eval z -
        t * gegenbauerCDTRho α τ (π m) (π i) z * (π m).eval z) :
    gegenbauerNorm α τ_m π_mi =
      if i = m then
        gegenbauerNorm α τ (π m) / (1 + t * gegenbauerNorm α τ (π m))
      else
        gegenbauerNorm α τ (π i) := by
  have h1t_ne : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      1 + t * gegenbauerCDTRho α τ (π m) (π m) z ≠ 0 := fun z hz ↦
    ((one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff hα hτ (π m) t).mpr h1t z hz).ne'
  have hstep := gegenbauerCDTRho_step_eq hα hτ h1t_ne hτm hπmi hπmi ⟨by norm_num, le_rfl⟩
  rw [gegenbauerCDTRho_one_self, gegenbauerCDTRho_one_self, gegenbauerCDTRho_one_self] at hstep
  rw [hstep]
  split_ifs with him
  · subst him
    rw [gegenbauerCDTRho_one_self, eq_div_iff h1t.ne', sub_mul, div_mul_cancel₀ _ h1t.ne']
    ring
  · rw [gegenbauerCDTRho_one_eq_zero_of_ne hα hτ hfam (Ne.symm him)]
    simp

/-- Corrected reciprocal norm transformation formula for a one-step confluent Darboux
transformation with `1 + t ν_m > 0`: `ν_{m; i}⁻¹ = ν_i⁻¹ + δ_{i m} t`. -/
theorem inv_gegenbauerNorm_cdtPi_eq {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_mi : ℝ[X]}
    {π : ℕ → ℝ[X]} {m i : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ (π m))
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ (π m) (π m) z))
    (hπmi : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mi.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π i).eval z -
        t * gegenbauerCDTRho α τ (π m) (π i) z * (π m).eval z) :
    (gegenbauerNorm α τ_m π_mi)⁻¹ =
      (gegenbauerNorm α τ (π i))⁻¹ + if i = m then t else 0 := by
  rw [gegenbauerNorm_cdtPi_eq hα hτ hfam h1t hτm hπmi]
  split_ifs with him
  · subst him
    have hν_ne : gegenbauerNorm α τ (π i) ≠ 0 :=
      (gegenbauerNorm_pos hα hτ ((isExceptionalGegenbauerEigenFamily_iff.mp hfam).2.1 i)).ne'
    have h1t_ne' : 1 + t * gegenbauerNorm α τ (π i) ≠ 0 := h1t.ne'
    field_simp
  · simp

/-- Strict positivity of the transformed norm `gegenbauerNorm α τ_m π_mi` when `1 + t ν_m > 0`. -/
theorem gegenbauerNorm_cdtPi_pos {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_mi : ℝ[X]} {π : ℕ → ℝ[X]}
    {m i : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ (π m))
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ (π m) (π m) z))
    (hπmi : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mi.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π i).eval z -
        t * gegenbauerCDTRho α τ (π m) (π i) z * (π m).eval z) :
    0 < gegenbauerNorm α τ_m π_mi := by
  rw [gegenbauerNorm_cdtPi_eq hα hτ hfam h1t hτm hπmi]
  have hne := (isExceptionalGegenbauerEigenFamily_iff.mp hfam).2.1
  split_ifs
  · exact div_pos (gegenbauerNorm_pos hα hτ (hne m)) h1t
  · exact gegenbauerNorm_pos hα hτ (hne i)

/-- Every transformed polynomial `π_{m; i}` is nonzero whenever `1 + t ν_m > 0`. -/
theorem cdtPi_ne_zero_of_norm_pos {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_mi : ℝ[X]} {π : ℕ → ℝ[X]}
    {m i : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ (π m))
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ (π m) (π m) z))
    (hπmi : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mi.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π i).eval z -
        t * gegenbauerCDTRho α τ (π m) (π i) z * (π m).eval z) :
    π_mi ≠ 0 := by
  have hpos := gegenbauerNorm_cdtPi_pos hα hτ hfam h1t hτm hπmi
  intro h0
  rw [h0, gegenbauerNorm_def] at hpos
  simp at hpos

/-- Preservation of orthogonality: distinct transformed polynomials `π_{m; i}` and `π_{m; j}`
(`i ≠ j`) are orthogonal with respect to `gegenbauerWeight α τ_m` on `[-1, 1]`. -/
theorem gegenbauerCDTRho_cdtPi_one_eq_zero_of_ne {α : ℝ} (hα : -1 / 2 < α)
    {τ τ_m π_mi π_mj : ℝ[X]} {π : ℕ → ℝ[X]} {m i j : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ (π m))
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ (π m) (π m) z))
    (hπmi : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mi.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π i).eval z -
        t * gegenbauerCDTRho α τ (π m) (π i) z * (π m).eval z)
    (hπmj : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mj.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π j).eval z -
        t * gegenbauerCDTRho α τ (π m) (π j) z * (π m).eval z)
    (hij : i ≠ j) :
    gegenbauerCDTRho α τ_m π_mi π_mj 1 = 0 := by
  have h1t_ne : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      1 + t * gegenbauerCDTRho α τ (π m) (π m) z ≠ 0 := fun z hz ↦
    ((one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff hα hτ (π m) t).mpr h1t z hz).ne'
  rw [gegenbauerCDTRho_step_eq hα hτ h1t_ne hτm hπmi hπmj ⟨by norm_num, le_rfl⟩,
    gegenbauerCDTRho_one_eq_zero_of_ne hα hτ hfam hij]
  by_cases hmi : m = i
  · have hmj : m ≠ j := by omega
    rw [gegenbauerCDTRho_one_eq_zero_of_ne hα hτ hfam hmj]
    simp
  · rw [gegenbauerCDTRho_one_eq_zero_of_ne hα hτ hfam hmi]
    simp

/-- Recovery of the deformation parameter `t` as the difference of reciprocal `m`-th norms:
`t = ν_{m; m}⁻¹ - ν_m⁻¹`. -/
theorem deformationParam_eq_inv_norm_sub {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_mm : ℝ[X]}
    {π : ℕ → ℝ[X]} {m : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ (π m))
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ (π m) (π m) z))
    (hπmm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mm.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π m).eval z -
        t * gegenbauerCDTRho α τ (π m) (π m) z * (π m).eval z) :
    t = (gegenbauerNorm α τ_m π_mm)⁻¹ - (gegenbauerNorm α τ (π m))⁻¹ := by
  have hinv := inv_gegenbauerNorm_cdtPi_eq hα hτ hfam h1t hτm hπmm
  simp only [↓reduceIte] at hinv
  linarith

/-- Multiplicative reciprocal norm identity for the seed index `m`:
`ν_{m; m}⁻¹ = ν_m⁻¹ * (1 + t ν_m)`. -/
theorem inv_gegenbauerNorm_cdtPi_self_eq_mul {α : ℝ} (hα : -1 / 2 < α) {τ τ_m π_mm : ℝ[X]}
    {π : ℕ → ℝ[X]} {m : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (h1t : 0 < 1 + t * gegenbauerNorm α τ (π m))
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z * (1 + t * gegenbauerCDTRho α τ (π m) (π m) z))
    (hπmm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      π_mm.eval z = (1 + t * gegenbauerCDTRho α τ (π m) (π m) z) * (π m).eval z -
        t * gegenbauerCDTRho α τ (π m) (π m) z * (π m).eval z) :
    (gegenbauerNorm α τ_m π_mm)⁻¹ =
      (gegenbauerNorm α τ (π m))⁻¹ * (1 + t * gegenbauerNorm α τ (π m)) := by
  have hinv := inv_gegenbauerNorm_cdtPi_eq hα hτ hfam h1t hτm hπmm
  simp only [↓reduceIte] at hinv
  have hν_ne : gegenbauerNorm α τ (π m) ≠ 0 :=
    (gegenbauerNorm_pos hα hτ ((isExceptionalGegenbauerEigenFamily_iff.mp hfam).2.1 m)).ne'
  rw [hinv]
  field_simp

/-! ### Counterexample to the Printed Reciprocal Norm Formula -/

/-- Counterexample on the classical Legendre family (`α = 1/2`, `τ = 1`, `m = 0`, `i = 1`,
`t = 0`) showing that `ν_{0; 1}⁻¹ = 3/2 ≠ 1/2 = ν_0⁻¹ + δ_{1 0} · 0`, refuting the printed index
`ν_m⁻¹` in place of `ν_i⁻¹`. -/
theorem not_printed_prop_norms_eq_numi2 :
    IsPosHalfInt (1 / 2) ∧
      IsExceptionalGegenbauerPolys (1 / 2) 1 (Polynomial.gegenbauerPoly ℝ (1 / 2)) ∧
      0 < 1 + (0 : ℝ) * gegenbauerNorm (1 / 2) 1 (Polynomial.gegenbauerPoly ℝ (1 / 2) 0) ∧
      (gegenbauerNorm (1 / 2) 1 (Polynomial.gegenbauerPoly ℝ (1 / 2) 1))⁻¹ ≠
        (gegenbauerNorm (1 / 2) 1 (Polynomial.gegenbauerPoly ℝ (1 / 2) 0))⁻¹ +
          (if (1 : ℕ) = 0 then (0 : ℝ) else 0) := by
  refine ⟨isPosHalfInt_half, isExceptionalGegenbauerPolys_classical (by norm_num),
    by norm_num, ?_⟩
  have hν0 : gegenbauerNorm (1 / 2) 1 (Polynomial.gegenbauerPoly ℝ (1 / 2) 0) = 2 := by
    rw [gegenbauerNorm_def]
    have hcongr :
        (∫ z in (-1 : ℝ)..1,
            ((Polynomial.gegenbauerPoly ℝ (1 / 2) 0).eval z) ^ 2 *
              gegenbauerWeight (1 / 2) 1 z) =
          ∫ _z in (-1 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun z _ ↦ by
        rw [Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, gegenbauerWeight_one, sub_self,
          Real.rpow_zero]
        norm_num
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hν1 : gegenbauerNorm (1 / 2) 1 (Polynomial.gegenbauerPoly ℝ (1 / 2) 1) = 2 / 3 := by
    rw [gegenbauerNorm_def]
    have hcongr :
        (∫ z in (-1 : ℝ)..1,
            ((Polynomial.gegenbauerPoly ℝ (1 / 2) 1).eval z) ^ 2 *
              gegenbauerWeight (1 / 2) 1 z) =
          ∫ z in (-1 : ℝ)..1, z ^ 2 :=
      intervalIntegral.integral_congr fun z _ ↦ by
        rw [Polynomial.gegenbauerPoly_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, gegenbauerWeight_one, sub_self, Real.rpow_zero]
        ring
    rw [hcongr, integral_pow]
    norm_num
  rw [hν0, hν1]
  norm_num

end Papers.arxiv_2110_04059
