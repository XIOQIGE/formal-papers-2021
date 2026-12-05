module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao, "Distributional barycenter problem through
data-driven flows", arXiv:2104.14329 (v1), https://arxiv.org/abs/2104.14329. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous Distributional Barycenter Formulations and Test Functionals

This module formalizes the continuous variational formulations, pushforward change-of-variables
bridge, independence characterization, first-order optimality condition for quadratic transport
costs, linear-feature rigid translation corollary, and test-function variance identities
(Propositions 1–2 and Problems 1–2) of Sections 2–3 of Esteban G. Tabak, Giulio Trigila, and
Wenjun Zhao, *Distributional barycenter problem through data-driven flows* (`arXiv:2104.14329v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2104_14329`.

- **Minimax and empirical Lagrangians (Section 2)**:
  - `testFunctional`, `testFunctional_def`, `testFunctional_eq_marginal_form`,
    `testFunctional_eq_zero_of_ae_const`, `testFunctional_eq_integral_mul_of_ae_mean_zero`,
    `testFunctional_smul_left`, `ae_eq_integral_iff_exists_ae_const`.
  - `integral_pushforward_eq_integral_mul`, `integral_pushforward_centered_eq_testFunctional`.
  - `empiricalLagrangian`, `empiricalLagrangian_def`.
- **First-order optimality for quadratic cost & linear features (Section 3)**:
  - `quadraticCost_firstOrder_iff`, `hasGradientAt_half_norm_sub_sq_add`,
    `isLocalMin_half_norm_sub_sq_add_eq`, `quadraticCost_firstOrder_sign_counterexample`.
  - `hasGradientAt_half_norm_sub_sq_add_linearFeature`,
    `isLocalMin_half_norm_sub_sq_add_linearFeature_eq`.
- **Self-density test functional & converse characterization (Sections 2–3, Proposition 1)**:
  - `testFunctional_self_eq_variance`, `testFunctional_self_eq_integral_sub_sq`,
    `testFunctional_self_nonneg`, `testFunctional_self_eq_zero_iff`,
    `testFunctional_self_pos_iff`.
  - `forall_testFunctional_eq_zero_iff`, `forall_meanZero_integral_mul_eq_zero_iff`.
- **Factorized test functional (Section 3, Proposition 2 & Problem 2)**:
  - `testFunctional_factorized_eq_variance`, `testFunctional_factorized_eq_integral_sub_sq`,
    `testFunctional_factorized_nonneg`, `testFunctional_factorized_eq_zero_iff`,
    `testFunctional_factorized_pos_iff`.
- **Non-vacuity witnesses**:
  - `testFunctional_self_pos_witness`, `testFunctional_factorized_pos_witness`.

## Source correspondence

Compiled source: `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`).

- Section 2 (Equations (1)–(5) and lines 140–172): `testFunctional`,
  `testFunctional_eq_marginal_form`, `testFunctional_eq_zero_of_ae_const`,
  `testFunctional_eq_integral_mul_of_ae_mean_zero`, `ae_eq_integral_iff_exists_ae_const`,
  `integral_pushforward_eq_integral_mul`, `integral_pushforward_centered_eq_testFunctional`,
  `forall_testFunctional_eq_zero_iff`, `forall_meanZero_integral_mul_eq_zero_iff`,
  `empiricalLagrangian`.
- Section 3 (Equation (6), line 182, and line 248):
  `hasGradientAt_half_norm_sub_sq_add`, `quadraticCost_firstOrder_iff`,
  `isLocalMin_half_norm_sub_sq_add_eq`, `quadraticCost_firstOrder_sign_counterexample`,
  `hasGradientAt_half_norm_sub_sq_add_linearFeature`,
  `isLocalMin_half_norm_sub_sq_add_linearFeature_eq`.
- Section 3, Proposition 1 & Problem 1:
  `testFunctional_self_eq_variance`, `testFunctional_self_eq_integral_sub_sq`,
  `testFunctional_self_nonneg`, `testFunctional_self_eq_zero_iff`,
  `testFunctional_self_pos_iff`, `testFunctional_smul_left`.
- Section 3, Proposition 2 (Equation (9)) & Problem 2: `testFunctional_factorized_eq_variance`,
  `testFunctional_factorized_eq_integral_sub_sq`, `testFunctional_factorized_nonneg`,
  `testFunctional_factorized_eq_zero_iff`, `testFunctional_factorized_pos_iff`.

## Formalization notes

- Section 3, line 182 (`arXiv:2104.14329v1`): for the quadratic cost `c(x, y) = (1/2) ‖x - y‖²`,
  the gradient of `y ↦ c(x, y) + F(y, z)` is `(y - x) + ∇_y F(y, z)`, so the first-order
  optimality condition `∇_y c(x, y) + ∇_y F(y, z) = 0` gives `x = y + ∇_y F(y, z)` rather than
  `x = y - ∇_y F(y, z)`. Witnessed by `quadraticCost_firstOrder_sign_counterexample` and repaired
  in `quadraticCost_firstOrder_iff` and `isLocalMin_half_norm_sub_sq_add_eq`.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14329

open MeasureTheory Filter Set Topology ProbabilityTheory Function
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Minimax and empirical Lagrangians -/

section TestFunctional

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The pushforward test functional
`L_F = ∫_Y ∫_Z (F(y, z) - ∫_Z F(y, w) dν(w)) * ρ(y, z) dν(z) dμ_Y(y)`
penalizing dependence of the conditional density `ρ(y, z)` on `z`. -/
def testFunctional (F ρ : Y → Z → ℝ) (μY : Measure Y) (ν : Measure Z) : ℝ :=
  ∫ y, ∫ z, (F y z - ∫ w, F y w ∂ν) * ρ y z ∂ν ∂μY

/-- Definitional equality for `testFunctional`. -/
theorem testFunctional_def (F ρ : Y → Z → ℝ) (μY : Measure Y) (ν : Measure Z) :
    testFunctional F ρ μY ν =
      ∫ y, ∫ z, (F y z - ∫ w, F y w ∂ν) * ρ y z ∂ν ∂μY :=
  (rfl)

/-- Marginal form of `testFunctional`: integrating `F(y, z) - E_z[F(y, ·)]` against `ρ(y, z)`
equals the integrated covariance `∫_Y (∫_Z F(y, z) ρ(y, z) dν - (∫_Z F dν)(∫_Z ρ dν)) dμ_Y`. -/
theorem testFunctional_eq_marginal_form {F ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    (hFρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ F y z * ρ y z) ν)
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν) :
    testFunctional F ρ μY ν =
      ∫ y, (∫ z, F y z * ρ y z ∂ν - (∫ z, F y z ∂ν) * (∫ w, ρ y w ∂ν)) ∂μY := by
  rw [testFunctional_def]
  refine integral_congr_ae ?_
  filter_upwards [hFρ, hρ] with y hFρy hρy
  have hsub : (fun z ↦ (F y z - ∫ w, F y w ∂ν) * ρ y z) =
      fun z ↦ F y z * ρ y z - (∫ w, F y w ∂ν) * ρ y z := by
    funext z
    ring
  rw [hsub, integral_sub hFρy (hρy.const_mul _), integral_const_mul]

/-- If `ρ(y, ·)` is `ν`-a.e. constant in `z` for `μY`-a.e. `y`, then `testFunctional F ρ μY ν = 0`
for every test function `F` that is `ν`-integrable in `z` for `μY`-a.e. `y`. -/
theorem testFunctional_eq_zero_of_ae_const {F ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure ν]
    (hF : ∀ᵐ y ∂μY, Integrable (fun z ↦ F y z) ν)
    (hconst : ∀ᵐ y ∂μY, ∃ c : ℝ, ∀ᵐ z ∂ν, ρ y z = c) :
    testFunctional F ρ μY ν = 0 := by
  rw [testFunctional_def]
  have hzero : ∀ᵐ y ∂μY, ∫ z, (F y z - ∫ w, F y w ∂ν) * ρ y z ∂ν = 0 := by
    filter_upwards [hF, hconst] with y hFy ⟨c, hc⟩
    have hcongr : (fun z ↦ (F y z - ∫ w, F y w ∂ν) * ρ y z) =ᵐ[ν]
        fun z ↦ (F y z - ∫ w, F y w ∂ν) * c := by
      filter_upwards [hc] with z hz
      rw [hz]
    rw [integral_congr_ae hcongr, integral_mul_const,
      integral_sub hFy (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self, zero_mul]
  rw [integral_congr_ae hzero, integral_zero]

/-- If `F(y, ·)` has zero `ν`-expectation for `μY`-a.e. `y`, then `testFunctional` simplifies to
the double integral `∫_Y ∫_Z F(y, z) ρ(y, z) dν dμ_Y`. -/
theorem testFunctional_eq_integral_mul_of_ae_mean_zero {F ρ : Y → Z → ℝ} {μY : Measure Y}
    {ν : Measure Z} (hmean : ∀ᵐ y ∂μY, ∫ w, F y w ∂ν = 0) :
    testFunctional F ρ μY ν = ∫ y, ∫ z, F y z * ρ y z ∂ν ∂μY := by
  rw [testFunctional_def]
  refine integral_congr_ae ?_
  filter_upwards [hmean] with y hy
  simp only [hy, sub_zero]

/-- Scaling the test function `F` by a constant `lam` scales `testFunctional` by `lam`. -/
@[simp]
theorem testFunctional_smul_left (lam : ℝ) (F ρ : Y → Z → ℝ) (μY : Measure Y) (ν : Measure Z) :
    testFunctional (fun y z ↦ lam * F y z) ρ μY ν = lam * testFunctional F ρ μY ν := by
  rw [testFunctional_def, testFunctional_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [integral_const_mul]
  ring

/-- For a probability measure `ν`, the conditional density `ρ(y, z)` agrees `ν`-a.e. with its
`ν`-mean for `μY`-a.e. `y` if and only if `ρ(y, ·)` is `ν`-a.e. constant in `z` for `μY`-a.e. `y`.
-/
theorem ae_eq_integral_iff_exists_ae_const {ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure ν] :
    (∀ᵐ y ∂μY, ∀ᵐ z ∂ν, ρ y z = ∫ w, ρ y w ∂ν) ↔
      (∀ᵐ y ∂μY, ∃ c : ℝ, ∀ᵐ z ∂ν, ρ y z = c) := by
  constructor
  · intro h
    filter_upwards [h] with y hy
    exact ⟨∫ w, ρ y w ∂ν, hy⟩
  · intro h
    filter_upwards [h] with y ⟨c, hc⟩
    have hmean : ∫ w, ρ y w ∂ν = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    simpa only [hmean] using hc

/-- Pushforward change-of-variables bridge: if `T(·, z)` pushes each conditional distribution `ρx z`
forward to the density `ρT(·, z)` with respect to `μY`, then integrating `F(T(x, z), z)` against
`ρx z` and `ν` equals integrating `F(y, z) * ρT(y, z)` against `μY` and `ν`. -/
theorem integral_pushforward_eq_integral_mul {X : Type*} [MeasurableSpace X]
    {F : Y → Z → ℝ} {T : X → Z → Y} {ρx : Z → Measure X} {ρT : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z}
    (hT : ∀ z, AEMeasurable (fun x ↦ T x z) (ρx z))
    (hpush : ∀ z, (ρx z).map (fun x ↦ T x z) =
      μY.withDensity (fun y ↦ ENNReal.ofReal (ρT y z)))
    (hρT_meas : ∀ z, AEMeasurable (fun y ↦ ρT y z) μY)
    (hρT_nonneg : ∀ z, ∀ᵐ y ∂μY, 0 ≤ ρT y z)
    (hF_meas : ∀ z, AEStronglyMeasurable (fun y ↦ F y z) μY) :
    ∫ z, ∫ x, F (T x z) z ∂(ρx z) ∂ν = ∫ z, ∫ y, F y z * ρT y z ∂μY ∂ν := by
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hF_ac : AEStronglyMeasurable (fun y ↦ F y z) ((ρx z).map (fun x ↦ T x z)) := by
    rw [hpush z]
    exact (hF_meas z).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmeas : AEMeasurable (fun y ↦ ENNReal.ofReal (ρT y z)) μY :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hρT_meas z)
  rw [← integral_map (hT z) hF_ac, hpush z,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas (.of_forall fun y ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hρT_nonneg z] with y hy
  rw [ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]

/-- Centered pushforward change-of-variables bridge: under the density pushforward condition and
joint integrability, the centered pushforward integral
`∫_Z ∫_X (F(T(x, z), z) - E_ν[F(T(x, z), ·)]) d(ρx z) dν` equals `testFunctional F ρT μY ν`. -/
theorem integral_pushforward_centered_eq_testFunctional {X : Type*} [MeasurableSpace X]
    {F : Y → Z → ℝ} {T : X → Z → Y} {ρx : Z → Measure X} {ρT : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z} [SFinite μY] [SFinite ν]
    (hT : ∀ z, AEMeasurable (fun x ↦ T x z) (ρx z))
    (hpush : ∀ z, (ρx z).map (fun x ↦ T x z) =
      μY.withDensity (fun y ↦ ENNReal.ofReal (ρT y z)))
    (hρT_meas : ∀ z, AEMeasurable (fun y ↦ ρT y z) μY)
    (hρT_nonneg : ∀ z, ∀ᵐ y ∂μY, 0 ≤ ρT y z)
    (hF_meas : ∀ z, AEStronglyMeasurable (fun y ↦ F y z) μY)
    (hF_mean_meas : AEStronglyMeasurable (fun y ↦ ∫ w, F y w ∂ν) μY)
    (hint : Integrable (fun p : Y × Z ↦ (F p.1 p.2 - ∫ w, F p.1 w ∂ν) * ρT p.1 p.2)
      (μY.prod ν)) :
    ∫ z, ∫ x, (F (T x z) z - ∫ w, F (T x z) w ∂ν) ∂(ρx z) ∂ν =
      testFunctional F ρT μY ν := by
  have hbridge := integral_pushforward_eq_integral_mul
    (F := fun y z ↦ F y z - ∫ w, F y w ∂ν) (T := T) (ρx := ρx) (ρT := ρT)
    (μY := μY) (ν := ν) hT hpush hρT_meas hρT_nonneg (fun z ↦ (hF_meas z).sub hF_mean_meas)
  rw [hbridge, ← integral_integral_swap hint, testFunctional_def]

end TestFunctional

section EmpiricalLagrangian

/-- The empirical Lagrangian on finite samples `(x_i, z_i)` and transported points `y_i` for
cost `c` and test function `F`:
`(1 / N) ∑_i [c(x_i, y_i) + F(y_i, z_i) - (1 / N) ∑_j F(y_i, z_j)]`. -/
def empiricalLagrangian {X Y Z : Type*} {N : ℕ} (c : X → Y → ℝ) (F : Y → Z → ℝ)
    (x : Fin N → X) (y : Fin N → Y) (z : Fin N → Z) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    (c (x i) (y i) + F (y i) (z i) - (1 / (N : ℝ)) * ∑ j : Fin N, F (y i) (z j))

/-- Definitional equality for `empiricalLagrangian`. -/
theorem empiricalLagrangian_def {X Y Z : Type*} {N : ℕ} (c : X → Y → ℝ) (F : Y → Z → ℝ)
    (x : Fin N → X) (y : Fin N → Y) (z : Fin N → Z) :
    empiricalLagrangian c F x y z =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (c (x i) (y i) + F (y i) (z i) - (1 / (N : ℝ)) * ∑ j : Fin N, F (y i) (z j)) :=
  (rfl)

end EmpiricalLagrangian

/-! ### 2. First-order optimality condition for the quadratic cost -/

section QuadraticFirstOrder

/-- First-order stationarity equivalence for the quadratic transport objective:
`(y - x) + gF = 0 ↔ x = y + gF`. -/
theorem quadraticCost_firstOrder_iff {E : Type*} [AddCommGroup E] {x y gF : E} :
    (y - x) + gF = 0 ↔ x = y + gF := by
  constructor <;> intro h
  · rw [← sub_eq_zero]
    have h1 : x - (y + gF) = -((y - x) + gF) := by abel
    rw [h1, h, neg_zero]
  · rw [h]
    abel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For the canonical quadratic cost `c(x, y) = (1/2) ‖x - y‖²` and a test function `F : E → ℝ`
having gradient `gF` at `y`, the objective `y ↦ (1/2) ‖x - y‖² + F(y)` has gradient
`(y - x) + gF` at `y`. -/
theorem hasGradientAt_half_norm_sub_sq_add {F : E → ℝ} {x y gF : E}
    (hF : HasGradientAt F gF y) :
    HasGradientAt (fun u ↦ (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + F u) ((y - x) + gF) y := by
  rw [hasGradientAt_iff_hasFDerivAt] at hF ⊢
  have hsub : HasFDerivAt (fun u : E ↦ x - u) (-ContinuousLinearMap.id ℝ E) y := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have hrew : ((fun _ : E ↦ x) - id) = fun u : E ↦ x - u := by
      funext u
      rfl
    rw [hrew, zero_sub] at h1
    exact h1
  have hsq : HasFDerivAt (fun u : E ↦ ‖x - u‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
    hsub.norm_sq
  have hhalf : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖x - u‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (x - y)).comp (-ContinuousLinearMap.id ℝ E))) y :=
    hsq.const_mul (1 / 2 : ℝ)
  have hdual : (1 / 2 : ℝ) • (2 • (innerSL ℝ (x - y)).comp (-ContinuousLinearMap.id ℝ E)) =
      InnerProductSpace.toDual ℝ E (y - x) := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_neg_right,
      inner_sub_left]
    ring
  rw [hdual] at hhalf
  have hadd := hhalf.add hF
  rwa [← map_add (InnerProductSpace.toDual ℝ E)] at hadd

/-- If `y` is a local minimizer of `u ↦ (1/2) ‖x - u‖² + F(u)` and `F` has gradient `gF` at `y`,
then `x = y + gF`. -/
theorem isLocalMin_half_norm_sub_sq_add_eq {F : E → ℝ} {x y gF : E}
    (hmin : IsLocalMin (fun u ↦ (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + F u) y)
    (hF : HasGradientAt F gF y) :
    x = y + gF := by
  have hgrad := hasGradientAt_half_norm_sub_sq_add (x := x) hF
  have hzero : InnerProductSpace.toDual ℝ E ((y - x) + gF) = 0 :=
    hmin.hasFDerivAt_eq_zero hgrad.hasFDerivAt
  have hvec : (y - x) + gF = 0 := (InnerProductSpace.toDual ℝ E).injective (by simpa using hzero)
  exact quadraticCost_firstOrder_iff.1 hvec

/-- Concrete counterexample on `ℝ` (`F(y) = y`, `x = 1`, `y = 0`) to the reversed-sign relation
`x = y - ∇F(y)`: `y = 0` is the unique global minimizer of `u ↦ (1/2)(1 - u)² + u`, satisfies
`x = y + ∇F(y)`, and violates `x = y - ∇F(y)`. -/
theorem quadraticCost_firstOrder_sign_counterexample :
    ∃ (F : ℝ → ℝ) (x y gF : ℝ),
      HasGradientAt F gF y ∧
      (∀ u : ℝ, (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + F y ≤ (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + F u) ∧
      x = y + gF ∧ x ≠ y - gF := by
  refine ⟨id, 1, 0, 1, ?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_id (0 : ℝ)).hasGradientAt'
  · intro u
    simp only [id_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg u]
  · norm_num
  · norm_num

/-- Linear-feature gradient identity: for a linear feature `f(y) = ⟪v, y⟫` and factorized test
function `F(y, z) = ⟪v, y⟫ * g(z)`, the quadratic-cost objective
`u ↦ (1/2) ‖x - u‖² + ⟪v, u⟫ * g(z)` has gradient `(y - x) + g(z) • v` at `y`. -/
theorem hasGradientAt_half_norm_sub_sq_add_linearFeature {Z : Type*} {g : Z → ℝ}
    (v x y : E) (z : Z) :
    HasGradientAt (fun u ↦ (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + ⟪v, u⟫ * g z)
      ((y - x) + g z • v) y := by
  have hlin : HasGradientAt (fun u : E ↦ ⟪v, u⟫ * g z) (g z • v) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun u : E ↦ (InnerProductSpace.toDual ℝ E v) u * g z)
        (g z • InnerProductSpace.toDual ℝ E v) y :=
      (InnerProductSpace.toDual ℝ E v).hasFDerivAt.mul_const (g z)
    simpa only [InnerProductSpace.toDual_apply_apply, map_smul] using h1
  exact hasGradientAt_half_norm_sub_sq_add (x := x) hlin

/-- Linear-feature rigid translation corollary: for a linear feature `f(y) = ⟪v, y⟫` and factorized
test function `F(y, z) = ⟪v, y⟫ * g(z)`, any local minimizer `y` of the canonical quadratic-cost
objective `u ↦ (1/2) ‖x - u‖² + ⟪v, u⟫ * g(z)` is the `z`-dependent rigid translation
`y = x - g(z) • v`. -/
theorem isLocalMin_half_norm_sub_sq_add_linearFeature_eq {Z : Type*} {g : Z → ℝ}
    {v x y : E} {z : Z}
    (hmin : IsLocalMin (fun u ↦ (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + ⟪v, u⟫ * g z) y) :
    y = x - g z • v := by
  have hlin : HasGradientAt (fun u : E ↦ ⟪v, u⟫ * g z) (g z • v) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun u : E ↦ (InnerProductSpace.toDual ℝ E v) u * g z)
        (g z • InnerProductSpace.toDual ℝ E v) y :=
      (InnerProductSpace.toDual ℝ E v).hasFDerivAt.mul_const (g z)
    simpa only [InnerProductSpace.toDual_apply_apply, map_smul] using h1
  have hx := isLocalMin_half_norm_sub_sq_add_eq hmin hlin
  rw [hx]
  abel

end QuadraticFirstOrder

/-! ### 3. Self-density test function (`F = ρ`, Proposition 1 & Problem 1) -/

section SelfDensityTest

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private lemma variance_eq_integral_sub_sq {f : Z → ℝ} {ν : Measure Z} [IsProbabilityMeasure ν]
    (hf : Integrable f ν) (hf2 : Integrable (fun z ↦ (f z) ^ 2) ν) :
    ∫ z, (f z) ^ 2 ∂ν - (∫ z, f z ∂ν) ^ 2 = ∫ z, (f z - ∫ w, f w ∂ν) ^ 2 ∂ν := by
  set m : ℝ := ∫ w, f w ∂ν
  have hexp : (fun z ↦ (f z - m) ^ 2) = fun z ↦ (f z) ^ 2 - 2 * m * f z + m ^ 2 := by
    funext z
    ring
  have h1 : Integrable (fun z ↦ 2 * m * f z) ν := hf.const_mul (2 * m)
  have hsub : Integrable (fun z ↦ (f z) ^ 2 - 2 * m * f z) ν := hf2.sub h1
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hf2 h1,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  change ∫ z, (f z) ^ 2 ∂ν - m ^ 2 = ∫ z, (f z) ^ 2 ∂ν - 2 * m * m + m ^ 2
  ring

/-- When `F = ρ`, `testFunctional ρ ρ μY ν` equals the integrated conditional variance
`∫_Y (E_ν[ρ(y, ·)²] - E_ν[ρ(y, ·)]²) dμ_Y`. -/
theorem testFunctional_self_eq_variance {ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν)
    (hρ2 : ∀ᵐ y ∂μY, Integrable (fun z ↦ (ρ y z) ^ 2) ν) :
    testFunctional ρ ρ μY ν =
      ∫ y, (∫ z, (ρ y z) ^ 2 ∂ν - (∫ z, ρ y z ∂ν) ^ 2) ∂μY := by
  have hmul : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z * ρ y z) ν := by
    filter_upwards [hρ2] with y hy
    simpa only [sq] using hy
  rw [testFunctional_eq_marginal_form hmul hρ]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [sq]

/-- When `F = ρ` and `ν` is a probability measure, `testFunctional ρ ρ μY ν` equals the integrated
squared deviation `∫_Y ∫_Z (ρ(y, z) - E_ν[ρ(y, ·)])² dν(z) dμ_Y(y)`. -/
theorem testFunctional_self_eq_integral_sub_sq {ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure ν]
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν)
    (hρ2 : ∀ᵐ y ∂μY, Integrable (fun z ↦ (ρ y z) ^ 2) ν) :
    testFunctional ρ ρ μY ν =
      ∫ y, ∫ z, (ρ y z - ∫ w, ρ y w ∂ν) ^ 2 ∂ν ∂μY := by
  rw [testFunctional_self_eq_variance hρ hρ2]
  refine integral_congr_ae ?_
  filter_upwards [hρ, hρ2] with y hρy hρ2y
  exact variance_eq_integral_sub_sq hρy hρ2y

/-- Nonnegativity of `testFunctional ρ ρ μY ν` for a probability measure `ν`. -/
theorem testFunctional_self_nonneg {ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure ν]
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν)
    (hρ2 : ∀ᵐ y ∂μY, Integrable (fun z ↦ (ρ y z) ^ 2) ν) :
    0 ≤ testFunctional ρ ρ μY ν := by
  rw [testFunctional_self_eq_integral_sub_sq hρ hρ2]
  exact integral_nonneg fun y ↦ integral_nonneg fun z ↦ sq_nonneg _

/-- Exact vanishing characterization (Proposition 1): under integrability, `testFunctional ρ ρ μY ν`
vanishes if and only if `ρ(y, z)` equals its `ν`-mean for `μY`-a.e. `y` and `ν`-a.e. `z`. -/
theorem testFunctional_self_eq_zero_iff {ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure ν]
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν)
    (hρ2 : ∀ᵐ y ∂μY, Integrable (fun z ↦ (ρ y z) ^ 2) ν)
    (hvar : Integrable (fun y ↦ ∫ z, (ρ y z - ∫ w, ρ y w ∂ν) ^ 2 ∂ν) μY) :
    testFunctional ρ ρ μY ν = 0 ↔
      ∀ᵐ y ∂μY, ∀ᵐ z ∂ν, ρ y z = ∫ w, ρ y w ∂ν := by
  rw [testFunctional_self_eq_integral_sub_sq hρ hρ2,
    integral_eq_zero_iff_of_nonneg (fun y ↦ integral_nonneg fun z ↦ sq_nonneg _) hvar]
  constructor
  · intro h0
    filter_upwards [h0, hρ, hρ2] with y hy hρy hρ2y
    have hsqInt : Integrable (fun z ↦ (ρ y z - ∫ w, ρ y w ∂ν) ^ 2) ν := by
      have hexp : (fun z ↦ (ρ y z - ∫ w, ρ y w ∂ν) ^ 2) =
          fun z ↦ (ρ y z) ^ 2 - 2 * (∫ w, ρ y w ∂ν) * ρ y z + (∫ w, ρ y w ∂ν) ^ 2 := by
        funext z
        ring
      rw [hexp]
      exact (hρ2y.sub (hρy.const_mul _)).add (integrable_const _)
    have hinner := (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hsqInt).1 hy
    filter_upwards [hinner] with z hz
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hz)
  · intro hae
    filter_upwards [hae] with y hy
    have hzero : (fun z ↦ (ρ y z - ∫ w, ρ y w ∂ν) ^ 2) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hy] with z hz
      simp [hz]
    change ∫ z, (ρ y z - ∫ w, ρ y w ∂ν) ^ 2 ∂ν = 0
    rw [integral_congr_ae hzero, integral_zero]

/-- Strict positivity characterization (Proposition 1): `testFunctional ρ ρ μY ν > 0` if and only
if `ρ(y, z)` is not `ν`-a.e. independent of `z` for `μY`-a.e. `y`. -/
theorem testFunctional_self_pos_iff {ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure ν]
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν)
    (hρ2 : ∀ᵐ y ∂μY, Integrable (fun z ↦ (ρ y z) ^ 2) ν)
    (hvar : Integrable (fun y ↦ ∫ z, (ρ y z - ∫ w, ρ y w ∂ν) ^ 2 ∂ν) μY) :
    0 < testFunctional ρ ρ μY ν ↔
      ¬(∀ᵐ y ∂μY, ∀ᵐ z ∂ν, ρ y z = ∫ w, ρ y w ∂ν) := by
  rw [← testFunctional_self_eq_zero_iff hρ hρ2 hvar]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (testFunctional_self_nonneg hρ hρ2) (Ne.symm h)⟩

/-- Converse independence characterization (unconstrained test functional):
`testFunctional F ρ μY ν` vanishes for every `ν`-integrable test function `F` if and only if
`ρ(y, z)` equals its `ν`-mean for `μY`-a.e. `y` and `ν`-a.e. `z`. -/
theorem forall_testFunctional_eq_zero_iff {ρ : Y → Z → ℝ} {μY : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure ν]
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν)
    (hρ2 : ∀ᵐ y ∂μY, Integrable (fun z ↦ (ρ y z) ^ 2) ν)
    (hvar : Integrable (fun y ↦ ∫ z, (ρ y z - ∫ w, ρ y w ∂ν) ^ 2 ∂ν) μY) :
    (∀ F : Y → Z → ℝ, (∀ᵐ y ∂μY, Integrable (fun z ↦ F y z) ν) →
      testFunctional F ρ μY ν = 0) ↔
      ∀ᵐ y ∂μY, ∀ᵐ z ∂ν, ρ y z = ∫ w, ρ y w ∂ν := by
  constructor
  · intro hall
    exact (testFunctional_self_eq_zero_iff hρ hρ2 hvar).1 (hall ρ hρ)
  · intro hind F hF
    exact testFunctional_eq_zero_of_ae_const hF (ae_eq_integral_iff_exists_ae_const.1 hind)

/-- Converse independence characterization (mean-zero test functions): the integral
`∫_Y ∫_Z F(y, z) ρ(y, z) dν dμ_Y` vanishes for every `ν`-integrable test function `F` satisfying
`∫_Z F(y, w) dν(w) = 0` for `μY`-a.e. `y` if and only if `ρ(y, z)` equals its `ν`-mean for
`μY`-a.e. `y` and `ν`-a.e. `z`. -/
theorem forall_meanZero_integral_mul_eq_zero_iff {ρ : Y → Z → ℝ} {μY : Measure Y}
    {ν : Measure Z} [IsProbabilityMeasure ν]
    (hρ : ∀ᵐ y ∂μY, Integrable (fun z ↦ ρ y z) ν)
    (hρ2 : ∀ᵐ y ∂μY, Integrable (fun z ↦ (ρ y z) ^ 2) ν)
    (hvar : Integrable (fun y ↦ ∫ z, (ρ y z - ∫ w, ρ y w ∂ν) ^ 2 ∂ν) μY) :
    (∀ F : Y → Z → ℝ, (∀ᵐ y ∂μY, Integrable (fun z ↦ F y z) ν) →
      (∀ᵐ y ∂μY, ∫ w, F y w ∂ν = 0) →
      ∫ y, ∫ z, F y z * ρ y z ∂ν ∂μY = 0) ↔
      ∀ᵐ y ∂μY, ∀ᵐ z ∂ν, ρ y z = ∫ w, ρ y w ∂ν := by
  constructor
  · intro hall
    let F₀ : Y → Z → ℝ := fun y z ↦ ρ y z - ∫ w, ρ y w ∂ν
    have hF₀ : ∀ᵐ y ∂μY, Integrable (fun z ↦ F₀ y z) ν := by
      filter_upwards [hρ] with y hρy
      exact hρy.sub (integrable_const _)
    have hmean₀ : ∀ᵐ y ∂μY, ∫ w, F₀ y w ∂ν = 0 := by
      filter_upwards [hρ] with y hρy
      simp only [F₀]
      rw [integral_sub hρy (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    have hzero : testFunctional ρ ρ μY ν = 0 := by
      rw [testFunctional_def]
      exact hall F₀ hF₀ hmean₀
    exact (testFunctional_self_eq_zero_iff hρ hρ2 hvar).1 hzero
  · intro hind F hF hmean
    rw [← testFunctional_eq_integral_mul_of_ae_mean_zero hmean]
    exact testFunctional_eq_zero_of_ae_const hF (ae_eq_integral_iff_exists_ae_const.1 hind)

end SelfDensityTest

/-! ### 4. Factorized test function (`F(y, z) = f(y) g(z)`, Proposition 2 & Problem 2) -/

section FactorizedTest

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private lemma integrable_sq_conditional_expectation {f : Y → ℝ} {ρ : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z} [SFinite μY] [SFinite ν]
    (hprod₁ : Integrable (fun p : Y × Z ↦ f p.1 * (∫ y, f y * ρ y p.2 ∂μY) * ρ p.1 p.2)
      (μY.prod ν)) :
    Integrable (fun z ↦ (∫ y, f y * ρ y z ∂μY) ^ 2) ν := by
  have hright := hprod₁.integral_prod_right
  have heq : (fun z ↦ ∫ y, f y * (∫ y', f y' * ρ y' z ∂μY) * ρ y z ∂μY) =
      fun z ↦ (∫ y, f y * ρ y z ∂μY) ^ 2 := by
    funext z
    have hre : (fun y ↦ f y * (∫ y', f y' * ρ y' z ∂μY) * ρ y z) =
        fun y ↦ (∫ y', f y' * ρ y' z ∂μY) * (f y * ρ y z) := by
      funext y
      ring
    rw [hre, integral_const_mul, sq]
  rwa [heq] at hright

/-- For a factorized test function `F(y, z) = f(y) g(z)` with `g(z) = ∫_Y f(y) ρ(y, z) dμ_Y(y)`,
`testFunctional F ρ μY ν` equals the variance `∫_Z g(z)² dν - (∫_Z g(z) dν)²`. -/
theorem testFunctional_factorized_eq_variance {f : Y → ℝ} {ρ : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z} [SFinite μY] [IsProbabilityMeasure ν]
    (hprod₁ : Integrable (fun p : Y × Z ↦ f p.1 * (∫ y, f y * ρ y p.2 ∂μY) * ρ p.1 p.2)
      (μY.prod ν))
    (hprod₂ : Integrable (fun p : Y × Z ↦ f p.1 * ρ p.1 p.2) (μY.prod ν)) :
    testFunctional (fun y z ↦ f y * (∫ y', f y' * ρ y' z ∂μY)) ρ μY ν =
      ∫ z, (∫ y, f y * ρ y z ∂μY) ^ 2 ∂ν - (∫ z, ∫ y, f y * ρ y z ∂μY ∂ν) ^ 2 := by
  set g : Z → ℝ := fun z ↦ ∫ y, f y * ρ y z ∂μY
  have hprod₃ : Integrable (fun p : Y × Z ↦ f p.1 * (∫ w, g w ∂ν) * ρ p.1 p.2) (μY.prod ν) := by
    have heq : (fun p : Y × Z ↦ f p.1 * (∫ w, g w ∂ν) * ρ p.1 p.2) =
        fun p : Y × Z ↦ (∫ w, g w ∂ν) * (f p.1 * ρ p.1 p.2) := by
      funext p
      ring
    rw [heq]
    exact hprod₂.const_mul _
  have hFρ_ae : ∀ᵐ y ∂μY, Integrable (fun z ↦ f y * g z * ρ y z) ν :=
    hprod₁.prod_right_ae
  have hconst_ae : ∀ᵐ y ∂μY, Integrable (fun z ↦ f y * (∫ w, g w ∂ν) * ρ y z) ν :=
    hprod₃.prod_right_ae
  have h1_int : Integrable (fun y ↦ ∫ z, f y * g z * ρ y z ∂ν) μY :=
    hprod₁.integral_prod_left
  have h2_int : Integrable (fun y ↦ ∫ z, f y * (∫ w, g w ∂ν) * ρ y z ∂ν) μY :=
    hprod₃.integral_prod_left
  have hstep1 : testFunctional (fun y z ↦ f y * g z) ρ μY ν =
      (∫ y, ∫ z, f y * g z * ρ y z ∂ν ∂μY) -
        (∫ y, ∫ z, f y * (∫ w, g w ∂ν) * ρ y z ∂ν ∂μY) := by
    rw [testFunctional_def, ← integral_sub h1_int h2_int]
    refine integral_congr_ae ?_
    filter_upwards [hFρ_ae, hconst_ae] with y h1y h2y
    have hmean : ∫ w, f y * g w ∂ν = f y * ∫ w, g w ∂ν := integral_const_mul (f y) g
    have hpoint : (fun z ↦ (f y * g z - ∫ w, f y * g w ∂ν) * ρ y z) =
        fun z ↦ f y * g z * ρ y z - f y * (∫ w, g w ∂ν) * ρ y z := by
      funext z
      rw [hmean]
      ring
    rw [hpoint, integral_sub h1y h2y]
  have hterm1 : ∫ y, ∫ z, f y * g z * ρ y z ∂ν ∂μY = ∫ z, (g z) ^ 2 ∂ν := by
    rw [integral_integral_swap hprod₁]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    have hre : (fun y ↦ f y * g z * ρ y z) = fun y ↦ g z * (f y * ρ y z) := by
      funext y
      ring
    rw [hre, integral_const_mul, sq]
  have hterm2 : ∫ y, ∫ z, f y * (∫ w, g w ∂ν) * ρ y z ∂ν ∂μY = (∫ z, g z ∂ν) ^ 2 := by
    rw [integral_integral_swap hprod₃]
    have hre : (fun z ↦ ∫ y, f y * (∫ w, g w ∂ν) * ρ y z ∂μY) =
        fun z ↦ (∫ w, g w ∂ν) * g z := by
      funext z
      have hre' : (fun y ↦ f y * (∫ w, g w ∂ν) * ρ y z) =
          fun y ↦ (∫ w, g w ∂ν) * (f y * ρ y z) := by
        funext y
        ring
      rw [hre', integral_const_mul]
    rw [hre, integral_const_mul, sq]
  rw [hstep1, hterm1, hterm2]

/-- Squared-deviation form of Proposition 2:
`testFunctional (fun y z ↦ f y * g z) ρ μY ν = ∫_Z (g(z) - E_ν[g])² dν`. -/
theorem testFunctional_factorized_eq_integral_sub_sq {f : Y → ℝ} {ρ : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z} [SFinite μY] [IsProbabilityMeasure ν]
    (hprod₁ : Integrable (fun p : Y × Z ↦ f p.1 * (∫ y, f y * ρ y p.2 ∂μY) * ρ p.1 p.2)
      (μY.prod ν))
    (hprod₂ : Integrable (fun p : Y × Z ↦ f p.1 * ρ p.1 p.2) (μY.prod ν)) :
    testFunctional (fun y z ↦ f y * (∫ y', f y' * ρ y' z ∂μY)) ρ μY ν =
      ∫ z, ((∫ y, f y * ρ y z ∂μY) - ∫ w, ∫ y, f y * ρ y w ∂μY ∂ν) ^ 2 ∂ν := by
  have hg : Integrable (fun z ↦ ∫ y, f y * ρ y z ∂μY) ν := hprod₂.integral_prod_right
  have hg2 : Integrable (fun z ↦ (∫ y, f y * ρ y z ∂μY) ^ 2) ν :=
    integrable_sq_conditional_expectation hprod₁
  rw [testFunctional_factorized_eq_variance hprod₁ hprod₂,
    variance_eq_integral_sub_sq hg hg2]

/-- Nonnegativity of the factorized test functional (Proposition 2). -/
theorem testFunctional_factorized_nonneg {f : Y → ℝ} {ρ : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z} [SFinite μY] [IsProbabilityMeasure ν]
    (hprod₁ : Integrable (fun p : Y × Z ↦ f p.1 * (∫ y, f y * ρ y p.2 ∂μY) * ρ p.1 p.2)
      (μY.prod ν))
    (hprod₂ : Integrable (fun p : Y × Z ↦ f p.1 * ρ p.1 p.2) (μY.prod ν)) :
    0 ≤ testFunctional (fun y z ↦ f y * (∫ y', f y' * ρ y' z ∂μY)) ρ μY ν := by
  rw [testFunctional_factorized_eq_integral_sub_sq hprod₁ hprod₂]
  exact integral_nonneg fun z ↦ sq_nonneg _

/-- Exact vanishing characterization for the factorized test functional (Proposition 2):
it vanishes if and only if `g(z) = ∫_Y f(y) ρ(y, z) dμ_Y(y)` is `ν`-a.e. constant. -/
theorem testFunctional_factorized_eq_zero_iff {f : Y → ℝ} {ρ : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z} [SFinite μY] [IsProbabilityMeasure ν]
    (hprod₁ : Integrable (fun p : Y × Z ↦ f p.1 * (∫ y, f y * ρ y p.2 ∂μY) * ρ p.1 p.2)
      (μY.prod ν))
    (hprod₂ : Integrable (fun p : Y × Z ↦ f p.1 * ρ p.1 p.2) (μY.prod ν)) :
    testFunctional (fun y z ↦ f y * (∫ y', f y' * ρ y' z ∂μY)) ρ μY ν = 0 ↔
      ∀ᵐ z ∂ν, (∫ y, f y * ρ y z ∂μY) = ∫ w, ∫ y, f y * ρ y w ∂μY ∂ν := by
  set g : Z → ℝ := fun z ↦ ∫ y, f y * ρ y z ∂μY
  have hg : Integrable g ν := hprod₂.integral_prod_right
  have hg2 : Integrable (fun z ↦ (g z) ^ 2) ν := integrable_sq_conditional_expectation hprod₁
  rw [testFunctional_factorized_eq_integral_sub_sq hprod₁ hprod₂]
  have hsqInt : Integrable (fun z ↦ (g z - ∫ w, g w ∂ν) ^ 2) ν := by
    have hexp : (fun z ↦ (g z - ∫ w, g w ∂ν) ^ 2) =
        fun z ↦ (g z) ^ 2 - 2 * (∫ w, g w ∂ν) * g z + (∫ w, g w ∂ν) ^ 2 := by
      funext z
      ring
    rw [hexp]
    exact (hg2.sub (hg.const_mul _)).add (integrable_const _)
  rw [integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hsqInt]
  constructor
  · intro h0
    filter_upwards [h0] with z hz
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hz)
  · intro hae
    filter_upwards [hae] with z hz
    change (g z - ∫ w, g w ∂ν) ^ 2 = 0
    have hz' : g z = ∫ w, g w ∂ν := hz
    rw [hz', sub_self, zero_pow two_ne_zero]

/-- Strict positivity characterization for the factorized test functional (Proposition 2). -/
theorem testFunctional_factorized_pos_iff {f : Y → ℝ} {ρ : Y → Z → ℝ}
    {μY : Measure Y} {ν : Measure Z} [SFinite μY] [IsProbabilityMeasure ν]
    (hprod₁ : Integrable (fun p : Y × Z ↦ f p.1 * (∫ y, f y * ρ y p.2 ∂μY) * ρ p.1 p.2)
      (μY.prod ν))
    (hprod₂ : Integrable (fun p : Y × Z ↦ f p.1 * ρ p.1 p.2) (μY.prod ν)) :
    0 < testFunctional (fun y z ↦ f y * (∫ y', f y' * ρ y' z ∂μY)) ρ μY ν ↔
      ¬(∀ᵐ z ∂ν, (∫ y, f y * ρ y z ∂μY) = ∫ w, ∫ y, f y * ρ y w ∂μY ∂ν) := by
  rw [← testFunctional_factorized_eq_zero_iff hprod₁ hprod₂]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne
    (testFunctional_factorized_nonneg hprod₁ hprod₂) (Ne.symm h)⟩

end FactorizedTest

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

private lemma bool_uniform_isProb :
    IsProbabilityMeasure
      (((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true :
        Measure Bool)) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma integral_bool_uniform (h : Bool → ℝ) :
    ∫ z, h z ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) =
      (1 / 2 : ℝ) * h false + (1 / 2 : ℝ) * h true := by
  have h1 : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [hhalf]

/-- Concrete witness for Proposition 1: for `Z = Bool` with uniform probability measure and
`ρ(y, false) = 1_{[0,1]}(y)`, `ρ(y, true) = 1_{[1,2]}(y)` on `ℝ` with Lebesgue measure,
`testFunctional ρ ρ volume ν > 0`. -/
theorem testFunctional_self_pos_witness :
    let ν : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let ρ : ℝ → Bool → ℝ := fun y z ↦
      if z then (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y
      else (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y
    0 < testFunctional ρ ρ volume ν := by
  intro ν ρ
  have : IsProbabilityMeasure ν := bool_uniform_isProb
  have hρ_int : ∀ y, Integrable (fun z ↦ ρ y z) ν := fun _ ↦ Integrable.of_finite
  have hρ2_int : ∀ y, Integrable (fun z ↦ (ρ y z) ^ 2) ν := fun _ ↦ Integrable.of_finite
  rw [testFunctional_self_eq_integral_sub_sq (.of_forall hρ_int) (.of_forall hρ2_int)]
  have hinner : ∀ y : ℝ,
      ∫ z, (ρ y z - ∫ w, ρ y w ∂ν) ^ 2 ∂ν = (1 / 4 : ℝ) * (ρ y false - ρ y true) ^ 2 := by
    intro y
    rw [integral_bool_uniform, integral_bool_uniform]
    ring
  simp_rw [hinner]
  have hIoo_sub : ∀ y ∈ Ioo (0 : ℝ) 1,
      (1 / 4 : ℝ) * (ρ y false - ρ y true) ^ 2 = (1 / 4 : ℝ) := by
    intro y hy
    have h01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have h12 : y ∉ Icc (1 : ℝ) 2 := fun h ↦ not_le.2 hy.2 h.1
    simp [ρ, indicator_of_mem h01, indicator_of_notMem h12]
  have hdom_int : Integrable (fun y : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) y)
      volume :=
    (integrableOn_const
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo
  have hrhs_int : Integrable (fun y : ℝ ↦ (1 / 4 : ℝ) * (ρ y false - ρ y true) ^ 2) volume := by
    have h01_int : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Icc
    have h12_int : Integrable ((Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Icc
    have hsq : ∀ y, (ρ y false - ρ y true) ^ 2 ≤
        2 * ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y +
          (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y) := by
      intro y
      have h0 : (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y = 0 ∨
          (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y = 1 := by
        by_cases h : y ∈ Icc (0 : ℝ) 1 <;> simp [h]
      have h1 : (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y = 0 ∨
          (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y = 1 := by
        by_cases h : y ∈ Icc (1 : ℝ) 2 <;> simp [h]
      simp only [ρ, Bool.false_eq_true, ↓reduceIte]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    refine Integrable.mono' ((h01_int.add h12_int).const_mul (1 / 2 : ℝ)) ?_
      (.of_forall fun y ↦ ?_)
    · have h1m : Measurable (fun y : ℝ ↦ ρ y false) :=
        measurable_const.indicator measurableSet_Icc
      have h2m : Measurable (fun y : ℝ ↦ ρ y true) :=
        measurable_const.indicator measurableSet_Icc
      exact (measurable_const.mul ((h1m.sub h2m).pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hadd_apply :
          (((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) +
            (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))) y) =
            (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y +
              (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y := rfl
      rw [hadd_apply]
      linarith [hsq y]
  have hle : ∫ y, (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) y ∂volume ≤
      ∫ y, (1 / 4 : ℝ) * (ρ y false - ρ y true) ^ 2 ∂volume := by
    refine integral_mono hdom_int hrhs_int fun y ↦ ?_
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy, hIoo_sub y hy]
    · rw [indicator_of_notMem hy]
      positivity
  have hpos : 0 < ∫ y, (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) y ∂volume := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
    norm_num
  exact lt_of_lt_of_le hpos hle

/-- Concrete witness for Proposition 2: for `Z = Bool` with uniform probability measure,
`ρ(y, false) = 1_{[0,1]}(y)`, `ρ(y, true) = 1_{[1,2]}(y)`, and `f(y) = y`, the conditional means
are `1/2` and `3/2`, giving a strictly positive factorized test functional. -/
theorem testFunctional_factorized_pos_witness :
    let ν : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let ρ : ℝ → Bool → ℝ := fun y z ↦
      if z then (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y
      else (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y
    let f : ℝ → ℝ := id
    0 < testFunctional (fun y z ↦ f y * (∫ y', f y' * ρ y' z ∂volume)) ρ volume ν := by
  intro ν ρ f
  have : IsProbabilityMeasure ν := bool_uniform_isProb
  let g : Bool → ℝ := fun z ↦ ∫ y, f y * ρ y z ∂volume
  have hg_false : g false = 1 / 2 := by
    simp only [g, f, ρ, id_eq, Bool.false_eq_true, ↓reduceIte]
    have hrew : (fun y : ℝ ↦ y * (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y) =
        (Icc (0 : ℝ) 1).indicator id := by
      funext y
      by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [hy]
    rw [hrew, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hg_true : g true = 3 / 2 := by
    simp only [g, f, ρ, id_eq, ↓reduceIte]
    have hrew : (fun y : ℝ ↦ y * (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y) =
        (Icc (1 : ℝ) 2).indicator id := by
      funext y
      by_cases hy : y ∈ Icc (1 : ℝ) 2 <;> simp [hy]
    rw [hrew, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num
  have hInt_slice : ∀ z : Bool, Integrable (fun y : ℝ ↦ f y * ρ y z) volume := by
    intro z
    cases z
    · have hrew : (fun y : ℝ ↦ f y * ρ y false) = (Icc (0 : ℝ) 1).indicator id := by
        funext y
        by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [f, ρ, hy]
      rw [hrew]
      exact (continuousOn_id.integrableOn_compact isCompact_Icc).integrable_indicator
        measurableSet_Icc
    · have hrew : (fun y : ℝ ↦ f y * ρ y true) = (Icc (1 : ℝ) 2).indicator id := by
        funext y
        by_cases hy : y ∈ Icc (1 : ℝ) 2 <;> simp [f, ρ, hy]
      rw [hrew]
      exact (continuousOn_id.integrableOn_compact isCompact_Icc).integrable_indicator
        measurableSet_Icc
  have hmeas_ρ : Measurable (fun p : ℝ × Bool ↦ ρ p.1 p.2) := by
    have hset : MeasurableSet {p : ℝ × Bool | p.2 = true} :=
      measurable_snd (measurableSet_singleton true)
    have h1 : Measurable (fun p : ℝ × Bool ↦ (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) p.1) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_fst
    have h0 : Measurable (fun p : ℝ × Bool ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.1) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_fst
    exact Measurable.ite hset h1 h0
  have hprod₂ : Integrable (fun p : ℝ × Bool ↦ f p.1 * ρ p.1 p.2) (volume.prod ν) := by
    rw [integrable_prod_iff']
    · refine ⟨.of_forall hInt_slice, Integrable.of_finite⟩
    · exact (measurable_fst.mul hmeas_ρ).aestronglyMeasurable
  have hprod₁ : Integrable (fun p : ℝ × Bool ↦ f p.1 * g p.2 * ρ p.1 p.2) (volume.prod ν) := by
    rw [integrable_prod_iff']
    · refine ⟨.of_forall fun z ↦ ?_, Integrable.of_finite⟩
      have hrew : (fun y : ℝ ↦ f y * g z * ρ y z) = fun y ↦ g z * (f y * ρ y z) := by
        funext y
        ring
      rw [hrew]
      exact (hInt_slice z).const_mul (g z)
    · have hmeas_g : Measurable (fun p : ℝ × Bool ↦ g p.2) :=
        (measurable_of_countable g).comp measurable_snd
      exact ((measurable_fst.mul hmeas_g).mul hmeas_ρ).aestronglyMeasurable
  rw [testFunctional_factorized_eq_variance hprod₁ hprod₂]
  change 0 < ∫ z, (g z) ^ 2 ∂ν - (∫ z, g z ∂ν) ^ 2
  rw [integral_bool_uniform, integral_bool_uniform, hg_false, hg_true]
  norm_num

end Witnesses

end Papers.arxiv_2104_14329
