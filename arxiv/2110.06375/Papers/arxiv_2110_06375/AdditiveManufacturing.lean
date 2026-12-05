module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie, Gabriel F. Barros, Malú
   Grave, Alessandro Reali, Alvaro L. G. A. Coutinho, "Coupled and Uncoupled Dynamic Mode
   Decomposition in Multi-Compartmental Systems with Applications to Epidemiological and
   Additive Manufacturing Problems", arXiv:2110.06375 (v1), https://arxiv.org/abs/2110.06375,
   DOI: https://doi.org/10.1016/j.cma.2022.114600. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Additive Manufacturing Nonlinear Thermal and Phase-Change Model

This module formalizes Section 6 of Viguerie, Barros, Grave, Reali, and Coutinho
(`arXiv:2110.06375v1`), covering the two-dimensional laser powder-bed additive manufacturing
thermal-phase system, its modified matrix-vector formulation, pointwise and spatial
phase-fraction conservation, and the quartic-exponential laser heat source.

All declarations live strictly inside `namespace Papers.arxiv_2110_06375` under standard Lean
axioms.

## Main declarations

- `powderMeltSelector`, `liquidSolidifySelector`, `solidMeltSelector`, `IsSigmoidSelector`,
  `IsAMPhaseSelectors`, `logisticStep`, `logisticMeltSelector`, `logisticSolidifySelector`:
  the threshold phase-transition switching functions (`sections/6_AM.tex:18-22`) together with a
  smooth logistic approximation family satisfying the selector axioms.
- `amStateVec`, `amMatrixA`, `amMatrixB`, `amMatrixBRaw`, `amKappaBlock`, `amKappaMatrix`,
  `amFlux`, `amKappaGradDiv`, `amNonlinearOp`, `amForcing`,
  `isAMMatrixSystemAt_iff_isAMScalarSystemAt`:
  exact equivalence between the scalar PDE/ODE system `(temperature)-(solid)` and
  the modified matrix-vector system `\mathbf{A} \partial_t \mathbf{u} + \mathcal{N}(\mathbf{u};
  \boldsymbol{\zeta}) = \mathbf{f}` (`sections/6_AM.tex:7-15, 25-74`).
- `IsAMPhaseODEAt`, `hasDerivAt_phaseSum_zero`, `phaseSum_eq_init`, `phaseSum_eq_one_of_init`,
  `spatial_phaseSum_integral_eq_volume`, `spatial_phaseSum_integral_amDomain`,
  `dynamic_am_witness`: pointwise and spatial phase-fraction conservation (`φ_p + φ_l + φ_s = 1`,
  `sections/6_AM.tex:76-80`) and an explicit time-varying dynamic heating/melting witness.
- `laserHeatSource`, `amLaserSource`, `amTimeLaser`: the quartic-exponential laser heat source
  (`sections/6_AM.tex:84-87`) with positivity, sharp global maximum at `(x_c, y_c)`,
  smoothness (`ContDiff ℝ ⊤`), axial reflection symmetry, and radial decay.

## Formalization Notes

- `sections/6_AM.tex:39-40`: in the fourth column (corresponding to `φ_s`) of `\mathbf{B}`, rows
  3 and 4 write `-\frac{S_s}{T_s - T_f} \partial_t T` and `+\frac{S_s}{T_s - T_f} \partial_t T`
  with denominator `T_s - T_f` instead of `T_f - T_s`, reversing the sign relative to Eqs.
  `(\ref{liquid})` and `(\ref{solid})` (`sections/6_AM.tex:12,14`). We define both the corrected
  matrix `amMatrixB` (for which exact equivalence holds) and the verbatim matrix `amMatrixBRaw`,
  proving the discrepancy in `amMatrixBRaw_ne_amMatrixB_of_remelt` and
  `amMatrixBRaw_contradicts_remelting_eq`.
-/

namespace Papers.arxiv_2110_06375

open Matrix MeasureTheory

public section

/-! ### 1. Phase-Change Sigmoid Selectors (`sections/6_AM.tex:17-22`) -/

section PhaseSelectors

/-- Threshold powder-to-liquid melting selector `S_p` (`sections/6_AM.tex:19`): active (`1`)
when `∂_t T > 0` and `T > T_s`, and `0` otherwise. -/
@[expose] noncomputable def powderMeltSelector (T dTdt T_s : ℝ) : ℝ :=
  if 0 < dTdt ∧ T_s < T then 1 else 0

theorem powderMeltSelector_def :
    powderMeltSelector = fun T dTdt T_s ↦ if 0 < dTdt ∧ T_s < T then 1 else 0 := rfl

@[simp]
theorem powderMeltSelector_apply (T dTdt T_s : ℝ) :
    powderMeltSelector T dTdt T_s = if 0 < dTdt ∧ T_s < T then 1 else 0 := rfl

/-- Threshold liquid-to-solid solidification selector `S_l` (`sections/6_AM.tex:20`): active (`1`)
when `∂_t T < 0` and `T < T_f`, and `0` otherwise. -/
@[expose] noncomputable def liquidSolidifySelector (T dTdt T_f : ℝ) : ℝ :=
  if dTdt < 0 ∧ T < T_f then 1 else 0

theorem liquidSolidifySelector_def :
    liquidSolidifySelector = fun T dTdt T_f ↦ if dTdt < 0 ∧ T < T_f then 1 else 0 := rfl

@[simp]
theorem liquidSolidifySelector_apply (T dTdt T_f : ℝ) :
    liquidSolidifySelector T dTdt T_f = if dTdt < 0 ∧ T < T_f then 1 else 0 := rfl

/-- Threshold solid-to-liquid remelting selector `S_s` (`sections/6_AM.tex:21`): active (`1`)
when `∂_t T > 0` and `T > T_s`, and `0` otherwise. -/
@[expose] noncomputable def solidMeltSelector (T dTdt T_s : ℝ) : ℝ :=
  if 0 < dTdt ∧ T_s < T then 1 else 0

theorem solidMeltSelector_def :
    solidMeltSelector = fun T dTdt T_s ↦ if 0 < dTdt ∧ T_s < T then 1 else 0 := rfl

@[simp]
theorem solidMeltSelector_apply (T dTdt T_s : ℝ) :
    solidMeltSelector T dTdt T_s = if 0 < dTdt ∧ T_s < T then 1 else 0 := rfl

theorem solidMeltSelector_eq_powderMeltSelector (T dTdt T_s : ℝ) :
    solidMeltSelector T dTdt T_s = powderMeltSelector T dTdt T_s := rfl

theorem powderMeltSelector_nonneg (T dTdt T_s : ℝ) :
    0 ≤ powderMeltSelector T dTdt T_s := by
  simp only [powderMeltSelector_apply]
  split_ifs <;> norm_num

theorem powderMeltSelector_le_one (T dTdt T_s : ℝ) :
    powderMeltSelector T dTdt T_s ≤ 1 := by
  simp only [powderMeltSelector_apply]
  split_ifs <;> norm_num

theorem liquidSolidifySelector_nonneg (T dTdt T_f : ℝ) :
    0 ≤ liquidSolidifySelector T dTdt T_f := by
  simp only [liquidSolidifySelector_apply]
  split_ifs <;> norm_num

theorem liquidSolidifySelector_le_one (T dTdt T_f : ℝ) :
    liquidSolidifySelector T dTdt T_f ≤ 1 := by
  simp only [liquidSolidifySelector_apply]
  split_ifs <;> norm_num

theorem powderMeltSelector_mul_liquidSolidifySelector_eq_zero (T dTdt T_s T_f : ℝ) :
    powderMeltSelector T dTdt T_s * liquidSolidifySelector T dTdt T_f = 0 := by
  simp only [powderMeltSelector_apply, liquidSolidifySelector_apply]
  split_ifs with h1 h2
  · exact absurd h2.1 (not_lt.mpr (le_of_lt h1.1))
  · ring
  · ring
  · ring

/-- General `[0, 1]`-bounded switching predicate satisfied by both sharp threshold indicators
and smooth sigmoid transition functions. -/
@[expose] def IsSigmoidSelector (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ T dTdt, 0 ≤ S T dTdt ∧ S T dTdt ≤ 1

theorem isSigmoidSelector_def :
    IsSigmoidSelector = fun S ↦ ∀ T dTdt, 0 ≤ S T dTdt ∧ S T dTdt ≤ 1 := rfl

@[simp]
theorem isSigmoidSelector_iff (S : ℝ → ℝ → ℝ) :
    IsSigmoidSelector S ↔ ∀ T dTdt, 0 ≤ S T dTdt ∧ S T dTdt ≤ 1 := Iff.rfl

/-- General specification for a triple `(S_p, S_l, S_s)` of additive-manufacturing phase
transition selectors around melting onset `T_s` and liquidus `T_f`: each selector lies in `[0, 1]`,
melting selectors `S_p, S_s` are nondecreasing in `(T, ∂_t T)` and bounded by `1 / 2` in the
inactive region `T ≤ T_s ∨ ∂_t T ≤ 0`, while the solidification selector `S_l` is antitone in
`(T, ∂_t T)` and bounded by `1 / 2` in the inactive region `T_f ≤ T ∨ 0 ≤ ∂_t T`. -/
@[expose] def IsAMPhaseSelectors (S_p S_l S_s : ℝ → ℝ → ℝ) (T_s T_f : ℝ) : Prop :=
  IsSigmoidSelector S_p ∧ IsSigmoidSelector S_l ∧ IsSigmoidSelector S_s ∧
    (∀ dTdt, Monotone fun T ↦ S_p T dTdt) ∧ (∀ T, Monotone (S_p T)) ∧
    (∀ dTdt, Monotone fun T ↦ S_s T dTdt) ∧ (∀ T, Monotone (S_s T)) ∧
    (∀ dTdt, Antitone fun T ↦ S_l T dTdt) ∧ (∀ T, Antitone (S_l T)) ∧
    (∀ T dTdt, T ≤ T_s ∨ dTdt ≤ 0 → S_p T dTdt ≤ 1 / 2 ∧ S_s T dTdt ≤ 1 / 2) ∧
    (∀ T dTdt, T_f ≤ T ∨ 0 ≤ dTdt → S_l T dTdt ≤ 1 / 2)

theorem isAMPhaseSelectors_def :
    IsAMPhaseSelectors = fun S_p S_l S_s T_s T_f ↦
      IsSigmoidSelector S_p ∧ IsSigmoidSelector S_l ∧ IsSigmoidSelector S_s ∧
        (∀ dTdt, Monotone fun T ↦ S_p T dTdt) ∧ (∀ T, Monotone (S_p T)) ∧
        (∀ dTdt, Monotone fun T ↦ S_s T dTdt) ∧ (∀ T, Monotone (S_s T)) ∧
        (∀ dTdt, Antitone fun T ↦ S_l T dTdt) ∧ (∀ T, Antitone (S_l T)) ∧
        (∀ T dTdt, T ≤ T_s ∨ dTdt ≤ 0 → S_p T dTdt ≤ 1 / 2 ∧ S_s T dTdt ≤ 1 / 2) ∧
        (∀ T dTdt, T_f ≤ T ∨ 0 ≤ dTdt → S_l T dTdt ≤ 1 / 2) := rfl

@[simp]
theorem isAMPhaseSelectors_iff (S_p S_l S_s : ℝ → ℝ → ℝ) (T_s T_f : ℝ) :
    IsAMPhaseSelectors S_p S_l S_s T_s T_f ↔
      IsSigmoidSelector S_p ∧ IsSigmoidSelector S_l ∧ IsSigmoidSelector S_s ∧
        (∀ dTdt, Monotone fun T ↦ S_p T dTdt) ∧ (∀ T, Monotone (S_p T)) ∧
        (∀ dTdt, Monotone fun T ↦ S_s T dTdt) ∧ (∀ T, Monotone (S_s T)) ∧
        (∀ dTdt, Antitone fun T ↦ S_l T dTdt) ∧ (∀ T, Antitone (S_l T)) ∧
        (∀ T dTdt, T ≤ T_s ∨ dTdt ≤ 0 → S_p T dTdt ≤ 1 / 2 ∧ S_s T dTdt ≤ 1 / 2) ∧
        (∀ T dTdt, T_f ≤ T ∨ 0 ≤ dTdt → S_l T dTdt ≤ 1 / 2) := Iff.rfl

/-- The exact threshold selectors `(powderMeltSelector, liquidSolidifySelector, solidMeltSelector)`
from `sections/6_AM.tex:19-21` satisfy `IsAMPhaseSelectors`. -/
theorem isAMPhaseSelectors_threshold (T_s T_f : ℝ) :
    IsAMPhaseSelectors (fun T dTdt ↦ powderMeltSelector T dTdt T_s)
      (fun T dTdt ↦ liquidSolidifySelector T dTdt T_f)
      (fun T dTdt ↦ solidMeltSelector T dTdt T_s) T_s T_f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T dTdt
    exact ⟨powderMeltSelector_nonneg T dTdt T_s, powderMeltSelector_le_one T dTdt T_s⟩
  · intro T dTdt
    exact ⟨liquidSolidifySelector_nonneg T dTdt T_f, liquidSolidifySelector_le_one T dTdt T_f⟩
  · intro T dTdt
    exact ⟨powderMeltSelector_nonneg T dTdt T_s, powderMeltSelector_le_one T dTdt T_s⟩
  · intro dTdt T₁ T₂ hT
    simp only [powderMeltSelector_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd ⟨h₁.1, lt_of_lt_of_le h₁.2 hT⟩ h₂
    · norm_num
    · exact le_rfl
  · intro T d₁ d₂ hd
    simp only [powderMeltSelector_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd ⟨lt_of_lt_of_le h₁.1 hd, h₁.2⟩ h₂
    · norm_num
    · exact le_rfl
  · intro dTdt T₁ T₂ hT
    simp only [solidMeltSelector_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd ⟨h₁.1, lt_of_lt_of_le h₁.2 hT⟩ h₂
    · norm_num
    · exact le_rfl
  · intro T d₁ d₂ hd
    simp only [solidMeltSelector_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd ⟨lt_of_lt_of_le h₁.1 hd, h₁.2⟩ h₂
    · norm_num
    · exact le_rfl
  · intro dTdt T₁ T₂ hT
    simp only [liquidSolidifySelector_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd ⟨h₁.1, lt_of_le_of_lt hT h₁.2⟩ h₂
    · norm_num
    · exact le_rfl
  · intro T d₁ d₂ hd
    simp only [liquidSolidifySelector_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd ⟨lt_of_le_of_lt hd h₁.1, h₁.2⟩ h₂
    · norm_num
    · exact le_rfl
  · intro T dTdt h
    simp only [powderMeltSelector_apply, solidMeltSelector_apply]
    rcases h with hT | hd
    · split_ifs with h1
      · exact absurd h1.2 (not_lt.mpr hT)
      · norm_num
    · split_ifs with h1
      · exact absurd h1.1 (not_lt.mpr hd)
      · norm_num
  · intro T dTdt h
    simp only [liquidSolidifySelector_apply]
    rcases h with hT | hd
    · split_ifs with h1
      · exact absurd h1.2 (not_lt.mpr hT)
      · norm_num
    · split_ifs with h1
      · exact absurd h1.1 (not_lt.mpr hd)
      · norm_num

/-- Standard smooth logistic sigmoid `σ_k(x) = (1 + exp (-k * x))⁻¹`. -/
@[expose] noncomputable def logisticStep (k x : ℝ) : ℝ :=
  (1 + Real.exp (-k * x))⁻¹

theorem logisticStep_def :
    logisticStep = fun k x ↦ (1 + Real.exp (-k * x))⁻¹ := rfl

@[simp]
theorem logisticStep_apply (k x : ℝ) :
    logisticStep k x = (1 + Real.exp (-k * x))⁻¹ := rfl

/-- Smooth sigmoid approximation to `powderMeltSelector` and `solidMeltSelector` with
steepness parameter `k`. -/
@[expose] noncomputable def logisticMeltSelector (k T_s T dTdt : ℝ) : ℝ :=
  logisticStep k (T - T_s) * logisticStep k dTdt

theorem logisticMeltSelector_def :
    logisticMeltSelector = fun k T_s T dTdt ↦ logisticStep k (T - T_s) * logisticStep k dTdt :=
  rfl

@[simp]
theorem logisticMeltSelector_apply (k T_s T dTdt : ℝ) :
    logisticMeltSelector k T_s T dTdt = logisticStep k (T - T_s) * logisticStep k dTdt := rfl

/-- Smooth sigmoid approximation to `liquidSolidifySelector` with steepness parameter `k`. -/
@[expose] noncomputable def logisticSolidifySelector (k T_f T dTdt : ℝ) : ℝ :=
  logisticStep k (T_f - T) * logisticStep k (-dTdt)

theorem logisticSolidifySelector_def :
    logisticSolidifySelector =
      fun k T_f T dTdt ↦ logisticStep k (T_f - T) * logisticStep k (-dTdt) := rfl

@[simp]
theorem logisticSolidifySelector_apply (k T_f T dTdt : ℝ) :
    logisticSolidifySelector k T_f T dTdt =
      logisticStep k (T_f - T) * logisticStep k (-dTdt) := rfl

private theorem logisticStep_pos (k x : ℝ) : 0 < logisticStep k x := by
  rw [logisticStep_apply]
  positivity

private theorem logisticStep_lt_one (k x : ℝ) : logisticStep k x < 1 := by
  rw [logisticStep_apply, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-k * x)]

private theorem logisticStep_le_half_of_nonpos {k x : ℝ} (hk : 0 ≤ k) (hx : x ≤ 0) :
    logisticStep k x ≤ 1 / 2 := by
  rw [logisticStep_apply, inv_le_comm₀ (by positivity) (by norm_num)]
  have hexp : 1 ≤ Real.exp (-k * x) := Real.one_le_exp (by nlinarith)
  linarith

private theorem logisticStep_monotone {k : ℝ} (hk : 0 ≤ k) : Monotone (logisticStep k) := by
  intro x y hxy
  rw [logisticStep_apply, logisticStep_apply]
  refine inv_anti₀ (by positivity) ?_
  have : -k * y ≤ -k * x := by nlinarith
  linarith [Real.exp_le_exp.mpr this]

theorem logisticStep_contDiff (k : ℝ) : ContDiff ℝ ⊤ (logisticStep k) := by
  simp only [logisticStep_def]
  refine ContDiff.inv ?_ (fun x ↦ by positivity)
  exact contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem logisticMeltSelector_contDiff (k T_s : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ logisticMeltSelector k T_s p.1 p.2) := by
  simp only [logisticMeltSelector_def]
  exact ((logisticStep_contDiff k).comp (contDiff_fst.sub contDiff_const)).mul
    ((logisticStep_contDiff k).comp contDiff_snd)

theorem logisticSolidifySelector_contDiff (k T_f : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ logisticSolidifySelector k T_f p.1 p.2) := by
  simp only [logisticSolidifySelector_def]
  exact ((logisticStep_contDiff k).comp (contDiff_const.sub contDiff_fst)).mul
    ((logisticStep_contDiff k).comp contDiff_snd.neg)

/-- Smooth logistic sigmoid approximations (`0 ≤ k`) satisfy `IsAMPhaseSelectors`. -/
theorem isAMPhaseSelectors_logistic {k : ℝ} (hk : 0 ≤ k) (T_s T_f : ℝ) :
    IsAMPhaseSelectors (logisticMeltSelector k T_s) (logisticSolidifySelector k T_f)
      (logisticMeltSelector k T_s) T_s T_f := by
  have hm := logisticStep_monotone hk
  have hbound : ∀ a b, 0 ≤ logisticStep k a * logisticStep k b ∧
      logisticStep k a * logisticStep k b ≤ 1 := by
    intro a b
    refine ⟨mul_nonneg (logisticStep_pos k a).le (logisticStep_pos k b).le, ?_⟩
    calc logisticStep k a * logisticStep k b
        ≤ 1 * 1 := mul_le_mul (logisticStep_lt_one k a).le (logisticStep_lt_one k b).le
          (logisticStep_pos k b).le zero_le_one
      _ = 1 := mul_one 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T dTdt; exact hbound (T - T_s) dTdt
  · intro T dTdt; exact hbound (T_f - T) (-dTdt)
  · intro T dTdt; exact hbound (T - T_s) dTdt
  · intro dTdt T₁ T₂ hT
    exact mul_le_mul_of_nonneg_right (hm (by linarith)) (logisticStep_pos k dTdt).le
  · intro T d₁ d₂ hd
    exact mul_le_mul_of_nonneg_left (hm hd) (logisticStep_pos k (T - T_s)).le
  · intro dTdt T₁ T₂ hT
    exact mul_le_mul_of_nonneg_right (hm (by linarith)) (logisticStep_pos k dTdt).le
  · intro T d₁ d₂ hd
    exact mul_le_mul_of_nonneg_left (hm hd) (logisticStep_pos k (T - T_s)).le
  · intro dTdt T₁ T₂ hT
    exact mul_le_mul_of_nonneg_right (hm (by linarith)) (logisticStep_pos k (-dTdt)).le
  · intro T d₁ d₂ hd
    exact mul_le_mul_of_nonneg_left (hm (by linarith)) (logisticStep_pos k (T_f - T)).le
  · intro T dTdt h
    have hself : logisticMeltSelector k T_s T dTdt ≤ 1 / 2 := by
      rcases h with hT | hd
      · calc logisticMeltSelector k T_s T dTdt
            = logisticStep k (T - T_s) * logisticStep k dTdt := rfl
          _ ≤ (1 / 2) * 1 := mul_le_mul (logisticStep_le_half_of_nonpos hk (by linarith))
              (logisticStep_lt_one k dTdt).le (logisticStep_pos k dTdt).le (by norm_num)
          _ = 1 / 2 := by ring
      · calc logisticMeltSelector k T_s T dTdt
            = logisticStep k (T - T_s) * logisticStep k dTdt := rfl
          _ ≤ 1 * (1 / 2) := mul_le_mul (logisticStep_lt_one k (T - T_s)).le
              (logisticStep_le_half_of_nonpos hk hd) (logisticStep_pos k dTdt).le (by norm_num)
          _ = 1 / 2 := by ring
    exact ⟨hself, hself⟩
  · intro T dTdt h
    rcases h with hT | hd
    · calc logisticSolidifySelector k T_f T dTdt
          = logisticStep k (T_f - T) * logisticStep k (-dTdt) := rfl
        _ ≤ (1 / 2) * 1 := mul_le_mul (logisticStep_le_half_of_nonpos hk (by linarith))
            (logisticStep_lt_one k (-dTdt)).le (logisticStep_pos k (-dTdt)).le (by norm_num)
        _ = 1 / 2 := by ring
    · calc logisticSolidifySelector k T_f T dTdt
          = logisticStep k (T_f - T) * logisticStep k (-dTdt) := rfl
        _ ≤ 1 * (1 / 2) := mul_le_mul (logisticStep_lt_one k (T_f - T)).le
            (logisticStep_le_half_of_nonpos hk (by linarith))
            (logisticStep_pos k (-dTdt)).le (by norm_num)
        _ = 1 / 2 := by ring

end PhaseSelectors

/-! ### 2. Modified Matrix-Vector System (`sections/6_AM.tex:7-15, 25-74`) -/

section MatrixSystem

/-- Spatial gradient `∇ f(x)` on `ℝ²` (`Fin 2 → ℝ`). -/
@[expose] noncomputable def amSpatialGrad (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ fderiv ℝ f x (Pi.single j 1)

theorem amSpatialGrad_def :
    amSpatialGrad = fun f x j ↦ fderiv ℝ f x (Pi.single j 1) := rfl

@[simp]
theorem amSpatialGrad_apply (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    amSpatialGrad f x j = fderiv ℝ f x (Pi.single j 1) := rfl

/-- Spatial divergence `∇ · v(x)` on `ℝ²` (`Fin 2 → ℝ`). -/
@[expose] noncomputable def amSpatialDiv (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  ∑ j : Fin 2, fderiv ℝ (fun y ↦ v y j) x (Pi.single j 1)

theorem amSpatialDiv_def :
    amSpatialDiv = fun v x ↦ ∑ j : Fin 2, fderiv ℝ (fun y ↦ v y j) x (Pi.single j 1) := rfl

@[simp]
theorem amSpatialDiv_apply (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    amSpatialDiv v x = ∑ j : Fin 2, fderiv ℝ (fun y ↦ v y j) x (Pi.single j 1) := rfl

theorem amSpatialDiv_zero (x : Fin 2 → ℝ) :
    amSpatialDiv (fun _ ↦ (0 : Fin 2 → ℝ)) x = 0 := by
  simp [amSpatialDiv_apply]

/-- Coupled state vector `u = [T, φ_p, φ_l, φ_s]ᵀ` (`sections/6_AM.tex:25`). -/
@[expose] def amStateVec (T φ_p φ_l φ_s : ℝ) : Fin 4 → ℝ :=
  ![T, φ_p, φ_l, φ_s]

theorem amStateVec_def :
    amStateVec = fun T φ_p φ_l φ_s ↦ ![T, φ_p, φ_l, φ_s] := rfl

@[simp]
theorem amStateVec_zero (T φ_p φ_l φ_s : ℝ) : amStateVec T φ_p φ_l φ_s 0 = T := rfl

@[simp]
theorem amStateVec_one (T φ_p φ_l φ_s : ℝ) : amStateVec T φ_p φ_l φ_s 1 = φ_p := rfl

@[simp]
theorem amStateVec_two (T φ_p φ_l φ_s : ℝ) : amStateVec T φ_p φ_l φ_s 2 = φ_l := rfl

@[simp]
theorem amStateVec_three (T φ_p φ_l φ_s : ℝ) : amStateVec T φ_p φ_l φ_s 3 = φ_s := rfl

/-- Mass-capacity diagonal matrix `A = diag(ρ * c_p, 1, 1, 1)` (`sections/6_AM.tex:28-34`). -/
@[expose] def amMatrixA (ρ c_p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![ρ * c_p, 1, 1, 1]

theorem amMatrixA_def :
    amMatrixA = fun ρ c_p ↦ Matrix.diagonal ![ρ * c_p, 1, 1, 1] := rfl

@[simp]
theorem amMatrixA_apply (ρ c_p : ℝ) :
    amMatrixA ρ c_p = Matrix.diagonal ![ρ * c_p, 1, 1, 1] := rfl

/-- Phase-transition coupling matrix `B` consistent with scalar equations
`(\ref{powder})-(\ref{solid})` (`sections/6_AM.tex:9-14`). Note that column 4 (`φ_s`) uses
denominator `T_f - T_s` in rows 3 and 4 (`-S_s / (T_f - T_s) * ∂_t T` and
`S_s / (T_f - T_s) * ∂_t T`), repairing the `T_s - T_f` denominator slip in
`sections/6_AM.tex:39-40`. -/
@[expose] noncomputable def amMatrixB (T_s T_f S_p S_l S_s dTdt : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![ ![0, 0, 0, 0],
       ![0, (S_p / (T_f - T_s)) * dTdt, 0, 0],
       ![0, -((S_p / (T_f - T_s)) * dTdt), (S_l / (T_s - T_f)) * dTdt,
         -((S_s / (T_f - T_s)) * dTdt)],
       ![0, 0, -((S_l / (T_s - T_f)) * dTdt), (S_s / (T_f - T_s)) * dTdt] ]

theorem amMatrixB_def :
    amMatrixB = fun T_s T_f S_p S_l S_s dTdt ↦ Matrix.of
      ![ ![0, 0, 0, 0],
         ![0, (S_p / (T_f - T_s)) * dTdt, 0, 0],
         ![0, -((S_p / (T_f - T_s)) * dTdt), (S_l / (T_s - T_f)) * dTdt,
           -((S_s / (T_f - T_s)) * dTdt)],
         ![0, 0, -((S_l / (T_s - T_f)) * dTdt), (S_s / (T_f - T_s)) * dTdt] ] := rfl

/-- Verbatim matrix `B` printed in `sections/6_AM.tex:36-41`, recorded for the source-erratum
comparison on column 4 (`φ_s`). -/
@[expose] noncomputable def amMatrixBRaw (T_s T_f S_p S_l S_s dTdt : ℝ) : Matrix (Fin 4)
  (Fin 4) ℝ :=
  Matrix.of
    ![ ![0, 0, 0, 0],
       ![0, (S_p / (T_f - T_s)) * dTdt, 0, 0],
       ![0, -((S_p / (T_f - T_s)) * dTdt), (S_l / (T_s - T_f)) * dTdt,
         -((S_s / (T_s - T_f)) * dTdt)],
       ![0, 0, -((S_l / (T_s - T_f)) * dTdt), (S_s / (T_s - T_f)) * dTdt] ]

theorem amMatrixBRaw_def :
    amMatrixBRaw = fun T_s T_f S_p S_l S_s dTdt ↦ Matrix.of
      ![ ![0, 0, 0, 0],
         ![0, (S_p / (T_f - T_s)) * dTdt, 0, 0],
         ![0, -((S_p / (T_f - T_s)) * dTdt), (S_l / (T_s - T_f)) * dTdt,
           -((S_s / (T_s - T_f)) * dTdt)],
         ![0, 0, -((S_l / (T_s - T_f)) * dTdt), (S_s / (T_s - T_f)) * dTdt] ] := rfl

/-- Every column of `amMatrixB` sums to `0` over the three phase rows `{1, 2, 3}`, reflecting
mass exchange conservation among `(φ_p, φ_l, φ_s)`. -/
theorem amMatrixB_phase_colSum (T_s T_f S_p S_l S_s dTdt : ℝ) (j : Fin 4) :
    amMatrixB T_s T_f S_p S_l S_s dTdt 1 j + amMatrixB T_s T_f S_p S_l S_s dTdt 2 j +
      amMatrixB T_s T_f S_p S_l S_s dTdt 3 j = 0 := by
  fin_cases j <;> simp [amMatrixB_def]

theorem amMatrixB_vecMul_phaseOnes (T_s T_f S_p S_l S_s dTdt : ℝ) :
    ![0, 1, 1, 1] ᵥ* amMatrixB T_s T_f S_p S_l S_s dTdt = 0 := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, amMatrixB_def]

/-- `4 × 4` block tensor of `2 × 2` thermal conductivity matrices (`sections/6_AM.tex:45-57`),
with `κ` in the `(0, 0)` temperature block and zero in all other blocks. -/
@[expose] def amKappaBlock (κ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℝ) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then κ else 0

theorem amKappaBlock_def :
    amKappaBlock = fun κ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then κ else 0 := rfl

@[simp]
theorem amKappaBlock_apply (κ : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 4) :
    amKappaBlock κ i j = if i = 0 ∧ j = 0 then κ else 0 := rfl

/-- Flattened `8 × 8` (`(Fin 4 × Fin 2) × (Fin 4 × Fin 2)`) matrix representation of `κ_blk`
(`sections/6_AM.tex:45-57`). -/
@[expose] def amKappaMatrix (κ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ amKappaBlock κ p.1 q.1 p.2 q.2

theorem amKappaMatrix_def :
    amKappaMatrix = fun κ ↦ Matrix.of fun p q ↦ amKappaBlock κ p.1 q.1 p.2 q.2 := rfl

@[simp]
theorem amKappaMatrix_apply (κ : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 4 × Fin 2) :
    amKappaMatrix κ p q = amKappaBlock κ p.1 q.1 p.2 q.2 := rfl

/-- Component-wise diffusive flux `(κ_blk ∇ u)_i` (`sections/6_AM.tex:59`). -/
@[expose] noncomputable def amFlux (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (x : Fin 2 → ℝ) (i : Fin 4) : Fin 2 → ℝ :=
  ∑ j : Fin 4, amKappaBlock (κ x) i j *ᵥ amSpatialGrad (fun y ↦ u y j) x

theorem amFlux_def :
    amFlux = fun κ u x i ↦
      ∑ j : Fin 4, amKappaBlock (κ x) i j *ᵥ amSpatialGrad (fun y ↦ u y j) x := rfl

@[simp]
theorem amFlux_zero (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (x : Fin 2 → ℝ) :
    amFlux κ u x 0 = κ x *ᵥ amSpatialGrad (fun y ↦ u y 0) x := by
  simp [amFlux_def, Fin.sum_univ_four]

@[simp]
theorem amFlux_of_ne_zero (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (x : Fin 2 → ℝ) {i : Fin 4} (hi : i ≠ 0) :
    amFlux κ u x i = 0 := by
  simp [amFlux_def, Fin.sum_univ_four, hi]

/-- Vector divergence `∇ · (κ_blk ∇ u)` (`sections/6_AM.tex:59`). -/
@[expose] noncomputable def amKappaGradDiv (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ amSpatialDiv (fun y ↦ amFlux κ u y i) x

theorem amKappaGradDiv_def :
    amKappaGradDiv = fun κ u x i ↦ amSpatialDiv (fun y ↦ amFlux κ u y i) x := rfl

@[simp]
theorem amKappaGradDiv_zero (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (x : Fin 2 → ℝ) :
    amKappaGradDiv κ u x 0 =
      amSpatialDiv (fun y ↦ κ y *ᵥ amSpatialGrad (fun z ↦ u z 0) y) x := by
  simp [amKappaGradDiv_def]

@[simp]
theorem amKappaGradDiv_of_ne_zero (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (x : Fin 2 → ℝ) {i : Fin 4} (hi : i ≠ 0) :
    amKappaGradDiv κ u x i = 0 := by
  simp [amKappaGradDiv_def, hi]

/-- Nonlinear spatial-phase operator `N(u; ζ) = B u - ∇ · (κ_blk ∇ u)` (`sections/6_AM.tex:59`). -/
@[expose] noncomputable def amNonlinearOp (T_s T_f S_p S_l S_s : ℝ)
    (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (dTdt : ℝ) (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  amMatrixB T_s T_f S_p S_l S_s dTdt *ᵥ u x - amKappaGradDiv κ u x

theorem amNonlinearOp_def :
    amNonlinearOp = fun T_s T_f S_p S_l S_s κ u dTdt x ↦
      amMatrixB T_s T_f S_p S_l S_s dTdt *ᵥ u x - amKappaGradDiv κ u x := rfl

@[simp]
theorem amNonlinearOp_apply (T_s T_f S_p S_l S_s : ℝ)
    (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (dTdt : ℝ) (x : Fin 2 → ℝ) :
    amNonlinearOp T_s T_f S_p S_l S_s κ u dTdt x =
      amMatrixB T_s T_f S_p S_l S_s dTdt *ᵥ u x - amKappaGradDiv κ u x := rfl

/-- Vector forcing `f = [L, 0, 0, 0]ᵀ` (`sections/6_AM.tex:63-68`). -/
@[expose] def amForcing (L : ℝ) : Fin 4 → ℝ :=
  ![L, 0, 0, 0]

theorem amForcing_def : amForcing = fun L ↦ ![L, 0, 0, 0] := rfl

@[simp]
theorem amForcing_apply (L : ℝ) : amForcing L = ![L, 0, 0, 0] := rfl

/-- Scalar PDE/ODE system `(\ref{temperature})-(\ref{solid})` at a spatial point `x`
(`sections/6_AM.tex:7-15`). -/
@[expose] def IsAMScalarSystemAt (ρ c_p T_s T_f S_p S_l S_s L : ℝ)
    (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (T φ_p φ_l φ_s : (Fin 2 → ℝ) → ℝ) (dTdt dφpdt dφldt dφsdt : ℝ) (x : Fin 2 → ℝ) : Prop :=
  (ρ * c_p * dTdt - amSpatialDiv (fun y ↦ κ y *ᵥ amSpatialGrad T y) x = L) ∧
  (dφpdt = -(S_p / (T_f - T_s)) * dTdt * φ_p x) ∧
  (dφldt = (S_p / (T_f - T_s)) * dTdt * φ_p x +
    (S_s / (T_f - T_s)) * dTdt * φ_s x - (S_l / (T_s - T_f)) * dTdt * φ_l x) ∧
  (dφsdt = -(S_s / (T_f - T_s)) * dTdt * φ_s x + (S_l / (T_s - T_f)) * dTdt * φ_l x)

theorem isAMScalarSystemAt_def :
    IsAMScalarSystemAt = fun ρ c_p T_s T_f S_p S_l S_s L κ T φ_p φ_l φ_s
        dTdt dφpdt dφldt dφsdt x ↦
      (ρ * c_p * dTdt - amSpatialDiv (fun y ↦ κ y *ᵥ amSpatialGrad T y) x = L) ∧
      (dφpdt = -(S_p / (T_f - T_s)) * dTdt * φ_p x) ∧
      (dφldt = (S_p / (T_f - T_s)) * dTdt * φ_p x +
        (S_s / (T_f - T_s)) * dTdt * φ_s x - (S_l / (T_s - T_f)) * dTdt * φ_l x) ∧
      (dφsdt = -(S_s / (T_f - T_s)) * dTdt * φ_s x + (S_l / (T_s - T_f)) * dTdt * φ_l x) :=
  rfl

/-- Modified matrix-vector equation `A ∂_t u + N(u; ζ) = f` (`sections/6_AM.tex:71-74`) at `x`. -/
@[expose] def IsAMMatrixSystemAt (ρ c_p T_s T_f S_p S_l S_s L : ℝ)
    (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (T φ_p φ_l φ_s : (Fin 2 → ℝ) → ℝ) (dTdt dφpdt dφldt dφsdt : ℝ) (x : Fin 2 → ℝ) : Prop :=
  let u := fun y ↦ amStateVec (T y) (φ_p y) (φ_l y) (φ_s y)
  amMatrixA ρ c_p *ᵥ amStateVec dTdt dφpdt dφldt dφsdt +
    amNonlinearOp T_s T_f S_p S_l S_s κ u dTdt x = amForcing L

theorem isAMMatrixSystemAt_def :
    IsAMMatrixSystemAt = fun ρ c_p T_s T_f S_p S_l S_s L κ T φ_p φ_l φ_s
        dTdt dφpdt dφldt dφsdt x ↦
      let u := fun y ↦ amStateVec (T y) (φ_p y) (φ_l y) (φ_s y)
      amMatrixA ρ c_p *ᵥ amStateVec dTdt dφpdt dφldt dφsdt +
        amNonlinearOp T_s T_f S_p S_l S_s κ u dTdt x = amForcing L := rfl

private theorem amMatrixA_mulVec (ρ c_p a b c d : ℝ) :
    amMatrixA ρ c_p *ᵥ ![a, b, c, d] = ![ρ * c_p * a, b, c, d] := by
  ext i
  fin_cases i <;> simp [amMatrixA_def, Matrix.mulVec_diagonal]

private theorem amMatrixB_mulVec (T_s T_f S_p S_l S_s dTdt a b c d : ℝ) :
    amMatrixB T_s T_f S_p S_l S_s dTdt *ᵥ ![a, b, c, d] =
      ![0,
        (S_p / (T_f - T_s)) * dTdt * b,
        -((S_p / (T_f - T_s)) * dTdt) * b + (S_l / (T_s - T_f)) * dTdt * c -
          (S_s / (T_f - T_s)) * dTdt * d,
        -((S_l / (T_s - T_f)) * dTdt) * c + (S_s / (T_f - T_s)) * dTdt * d] := by
  ext i
  fin_cases i <;>
    simp [amMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Exact equivalence between the modified matrix-vector PDE/ODE equation
`\mathbf{A} \partial_t \mathbf{u} + \mathcal{N}(\mathbf{u}; \boldsymbol{\zeta}) = \mathbf{f}`
(`sections/6_AM.tex:72`) and the four scalar equations `(\ref{temperature})-(\ref{solid})`
(`sections/6_AM.tex:8-14`). -/
theorem isAMMatrixSystemAt_iff_isAMScalarSystemAt {ρ c_p T_s T_f S_p S_l S_s L : ℝ}
    (κ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (T φ_p φ_l φ_s : (Fin 2 → ℝ) → ℝ) (dTdt dφpdt dφldt dφsdt : ℝ) (x : Fin 2 → ℝ) :
    IsAMMatrixSystemAt ρ c_p T_s T_f S_p S_l S_s L κ T φ_p φ_l φ_s dTdt dφpdt dφldt dφsdt x ↔
      IsAMScalarSystemAt ρ c_p T_s T_f S_p S_l S_s L κ T φ_p φ_l φ_s dTdt dφpdt dφldt dφsdt x := by
  rw [isAMMatrixSystemAt_def, isAMScalarSystemAt_def]
  dsimp only
  rw [amNonlinearOp_apply, amStateVec_def, amMatrixA_mulVec, amMatrixB_mulVec, amForcing_apply]
  have hdiv0 : amKappaGradDiv κ (fun y ↦ ![T y, φ_p y, φ_l y, φ_s y]) x 0 =
      amSpatialDiv (fun y ↦ κ y *ᵥ amSpatialGrad T y) x := by
    simp
  have hdiv1 : amKappaGradDiv κ (fun y ↦ ![T y, φ_p y, φ_l y, φ_s y]) x 1 = 0 :=
    amKappaGradDiv_of_ne_zero _ _ _ (by decide)
  have hdiv2 : amKappaGradDiv κ (fun y ↦ ![T y, φ_p y, φ_l y, φ_s y]) x 2 = 0 :=
    amKappaGradDiv_of_ne_zero _ _ _ (by decide)
  have hdiv3 : amKappaGradDiv κ (fun y ↦ ![T y, φ_p y, φ_l y, φ_s y]) x 3 = 0 :=
    amKappaGradDiv_of_ne_zero _ _ _ (by decide)
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    rw [Pi.add_apply, Pi.sub_apply, hdiv0] at h0
    rw [Pi.add_apply, Pi.sub_apply, hdiv1] at h1
    rw [Pi.add_apply, Pi.sub_apply, hdiv2] at h2
    rw [Pi.add_apply, Pi.sub_apply, hdiv3] at h3
    simp only [Matrix.cons_val_zero] at h0
    simp at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [Pi.add_apply, Pi.sub_apply, hdiv0]
      simp only [Matrix.cons_val_zero]; linarith
    · simp only [Fin.mk_one]; rw [Pi.add_apply, Pi.sub_apply, hdiv1]; simp; linarith
    · simp only [Fin.reduceFinMk]; rw [Pi.add_apply, Pi.sub_apply, hdiv2]; simp; linarith
    · simp only [Fin.reduceFinMk]; rw [Pi.add_apply, Pi.sub_apply, hdiv3]; simp; linarith

/-- Time-dependent `HasDerivAt` formulation of the equivalence between Eqs.
`(\ref{temperature})-(\ref{solid})` and Eq. `(\ref{eq:modifiedStrongVector})`: if each field is
differentiable in time at `(t, x)`, then the coupled vector `u(s) = [T, φ_p, φ_l, φ_s](s, x)`
has `HasDerivAt` `[∂_t T, ∂_t φ_p, ∂_t φ_l, ∂_t φ_s]` and the matrix PDE holds iff the four
scalar equations hold. -/
theorem hasDerivAt_amStateVec {T φ_p φ_l φ_s : ℝ → ℝ} {dTdt dφpdt dφldt dφsdt t : ℝ}
    (hT : HasDerivAt T dTdt t) (hP : HasDerivAt φ_p dφpdt t)
    (hL : HasDerivAt φ_l dφldt t) (hS : HasDerivAt φ_s dφsdt t) :
    HasDerivAt (fun s ↦ amStateVec (T s) (φ_p s) (φ_l s) (φ_s s))
      (amStateVec dTdt dφpdt dφldt dφsdt) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hT
  · exact hP
  · exact hL
  · exact hS

/-- Source erratum witness (`sections/6_AM.tex:39-40`): the verbatim matrix `amMatrixBRaw`
disagrees with `amMatrixB` in column 4 (`φ_s`) whenever `T_f ≠ T_s`, `S_s ≠ 0`, and `dTdt ≠ 0`,
and fails the remelting system `(\ref{liquid})-(\ref{solid})` on stainless-steel parameters
(`T_s = 1648, T_f = 1673, S_s = 1, dTdt = 1, φ_s = 1`). -/
theorem amMatrixBRaw_ne_amMatrixB_of_remelt {T_s T_f S_p S_l S_s dTdt : ℝ}
    (hT : T_f ≠ T_s) (hS : S_s ≠ 0) (hd : dTdt ≠ 0) :
    amMatrixBRaw T_s T_f S_p S_l S_s dTdt ≠ amMatrixB T_s T_f S_p S_l S_s dTdt := by
  intro heq
  have h23 : -((S_s / (T_s - T_f)) * dTdt) = -((S_s / (T_f - T_s)) * dTdt) := by
    simpa [amMatrixBRaw_def, amMatrixB_def] using congrFun (congrFun heq 2) 3
  have hdiff : T_f - T_s ≠ 0 := sub_ne_zero.mpr hT
  have hTs : T_s - T_f = -(T_f - T_s) := by ring
  rw [hTs, div_neg, neg_mul, neg_neg] at h23
  have hprod : (S_s / (T_f - T_s)) * dTdt = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hdiv | hd0
  · exact hS ((div_eq_zero_iff.mp hdiv).resolve_right hdiff)
  · exact hd hd0

theorem amMatrixBRaw_contradicts_remelting_eq :
    let B_raw := amMatrixBRaw 1648 1673 0 0 1 1
    let u := amStateVec 1650 0 0 1
    let dudt := amStateVec 1 0 (1 / 25) (-(1 / 25))
    IsAMScalarSystemAt 1 1 1648 1673 0 0 1 1 (fun _ ↦ 0)
      (fun _ ↦ 1650) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) 1 0 (1 / 25) (-(1 / 25)) 0 ∧
      amMatrixA 1 1 *ᵥ dudt + B_raw *ᵥ u ≠ amForcing 1 := by
  refine ⟨?_, ?_⟩
  · simp [isAMScalarSystemAt_def, amSpatialDiv_apply]
    norm_num
  · intro heq
    have hrow2 := congrFun heq 2
    simp [amMatrixA_def, amMatrixBRaw_def, amStateVec_def, amForcing_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hrow2
    norm_num at hrow2

end MatrixSystem

/-! ### 3. Pointwise and Spatial Phase-Fraction Conservation (`sections/6_AM.tex:76-80`) -/

section PhaseConservation

/-- Pointwise differential system `(\ref{powder})-(\ref{solid})` at time `t` for differentiable
temperature and phase fraction trajectories `(T, φ_p, φ_l, φ_s)` with temperature derivative
`dTdt` and selector functions `(S_p, S_l, S_s)`. -/
@[expose] def IsAMPhaseODEAt (T dTdt φ_p φ_l φ_s : ℝ → ℝ) (S_p S_l S_s : ℝ → ℝ → ℝ)
    (T_s T_f t : ℝ) : Prop :=
  HasDerivAt T (dTdt t) t ∧
  HasDerivAt φ_p (-(S_p (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_p t) t ∧
  HasDerivAt φ_l ((S_p (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_p t +
    (S_s (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_s t -
    (S_l (T t) (dTdt t) / (T_s - T_f)) * dTdt t * φ_l t) t ∧
  HasDerivAt φ_s (-(S_s (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_s t +
    (S_l (T t) (dTdt t) / (T_s - T_f)) * dTdt t * φ_l t) t

theorem isAMPhaseODEAt_def :
    IsAMPhaseODEAt = fun T dTdt φ_p φ_l φ_s S_p S_l S_s T_s T_f t ↦
      HasDerivAt T (dTdt t) t ∧
      HasDerivAt φ_p (-(S_p (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_p t) t ∧
      HasDerivAt φ_l ((S_p (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_p t +
        (S_s (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_s t -
        (S_l (T t) (dTdt t) / (T_s - T_f)) * dTdt t * φ_l t) t ∧
      HasDerivAt φ_s (-(S_s (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_s t +
        (S_l (T t) (dTdt t) / (T_s - T_f)) * dTdt t * φ_l t) t := rfl

/-- Summing Eqs. `(\ref{powder})-(\ref{solid})` yields `d/dt (φ_p + φ_l + φ_s) = 0`
(`sections/6_AM.tex:77`) unconditionally for arbitrary smooth trajectories and selectors. -/
theorem hasDerivAt_phaseSum_zero {T dTdt φ_p φ_l φ_s : ℝ → ℝ} {S_p S_l S_s : ℝ → ℝ → ℝ}
    {T_s T_f t : ℝ} (h : IsAMPhaseODEAt T dTdt φ_p φ_l φ_s S_p S_l S_s T_s T_f t) :
    HasDerivAt (fun s ↦ φ_p s + φ_l s + φ_s s) 0 t := by
  rcases h with ⟨_, hp, hl, hs⟩
  have hsum := (hp.add hl).add hs
  have hzero :
      (-(S_p (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_p t +
        ((S_p (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_p t +
          (S_s (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_s t -
          (S_l (T t) (dTdt t) / (T_s - T_f)) * dTdt t * φ_l t)) +
        (-(S_s (T t) (dTdt t) / (T_f - T_s)) * dTdt t * φ_s t +
          (S_l (T t) (dTdt t) / (T_s - T_f)) * dTdt t * φ_l t) = 0 := by ring
  convert hsum using 1
  exact hzero.symm

/-- Global-in-time conservation of the total phase fraction:
`φ_p t + φ_l t + φ_s t = φ_p 0 + φ_l 0 + φ_s 0` for all `t : ℝ`. -/
theorem phaseSum_eq_init {T dTdt φ_p φ_l φ_s : ℝ → ℝ} {S_p S_l S_s : ℝ → ℝ → ℝ}
    {T_s T_f : ℝ} (h : ∀ t, IsAMPhaseODEAt T dTdt φ_p φ_l φ_s S_p S_l S_s T_s T_f t)
    (t : ℝ) :
    φ_p t + φ_l t + φ_s t = φ_p 0 + φ_l 0 + φ_s 0 := by
  have hdiff : Differentiable ℝ (fun s ↦ φ_p s + φ_l s + φ_s s) :=
    fun s ↦ (hasDerivAt_phaseSum_zero (h s)).differentiableAt
  have hderiv : ∀ s, deriv (fun u ↦ φ_p u + φ_l u + φ_s u) s = 0 :=
    fun s ↦ (hasDerivAt_phaseSum_zero (h s)).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Interval conservation of the total phase fraction on `[0, T_end]`
(`sections/6_AM.tex:78-79`). -/
theorem phaseSum_eq_init_on_Icc {T dTdt φ_p φ_l φ_s : ℝ → ℝ} {S_p S_l S_s : ℝ → ℝ → ℝ}
    {T_s T_f T_end : ℝ} (hTend : 0 ≤ T_end)
    (h : ∀ t ∈ Set.Icc 0 T_end, IsAMPhaseODEAt T dTdt φ_p φ_l φ_s S_p S_l S_s T_s T_f t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    φ_p t + φ_l t + φ_s t = φ_p 0 + φ_l 0 + φ_s 0 := by
  rcases eq_or_lt_of_le hTend with rfl | hpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
  · have hconv : Convex ℝ (Set.Icc (0 : ℝ) T_end) := convex_Icc 0 T_end
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T_end) := uniqueDiffOn_Icc hpos
    have hdiffOn : DifferentiableOn ℝ (fun s ↦ φ_p s + φ_l s + φ_s s) (Set.Icc 0 T_end) :=
      fun s hs ↦ (hasDerivAt_phaseSum_zero (h s hs)).differentiableAt.differentiableWithinAt
    have hfderiv : ∀ s ∈ Set.Icc (0 : ℝ) T_end,
        fderivWithin ℝ (fun u ↦ φ_p u + φ_l u + φ_s u) (Set.Icc 0 T_end) s = 0 := by
      intro s hs
      have hds :=
        ((hasDerivAt_phaseSum_zero (h s hs)).hasDerivWithinAt
          (s := Set.Icc 0 T_end)).hasFDerivWithinAt
      rw [hds.fderivWithin (hud s hs)]
      simp
    exact hconv.is_const_of_fderivWithin_eq_zero hdiffOn hfderiv ht ⟨le_rfl, hpos.le⟩

/-- Phase-fraction unity `φ_p t + φ_l t + φ_s t = 1` from initial conditions
`(φ_p 0, φ_l 0, φ_s 0) = (1, 0, 0)` (`sections/6_AM.tex:78-79`). -/
theorem phaseSum_eq_one_of_init {T dTdt φ_p φ_l φ_s : ℝ → ℝ} {S_p S_l S_s : ℝ → ℝ → ℝ}
    {T_s T_f : ℝ} (h : ∀ t, IsAMPhaseODEAt T dTdt φ_p φ_l φ_s S_p S_l S_s T_s T_f t)
    (hp0 : φ_p 0 = 1) (hl0 : φ_l 0 = 0) (hs0 : φ_s 0 = 0) (t : ℝ) :
    φ_p t + φ_l t + φ_s t = 1 := by
  rw [phaseSum_eq_init h t, hp0, hl0, hs0]
  ring

theorem phaseSum_eq_one_on_Icc_of_init {T dTdt φ_p φ_l φ_s : ℝ → ℝ} {S_p S_l S_s : ℝ → ℝ → ℝ}
    {T_s T_f T_end : ℝ} (hTend : 0 ≤ T_end)
    (h : ∀ t ∈ Set.Icc 0 T_end, IsAMPhaseODEAt T dTdt φ_p φ_l φ_s S_p S_l S_s T_s T_f t)
    (hp0 : φ_p 0 = 1) (hl0 : φ_l 0 = 0) (hs0 : φ_s 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    φ_p t + φ_l t + φ_s t = 1 := by
  rw [phaseSum_eq_init_on_Icc hTend h ht, hp0, hl0, hs0]
  ring

/-- The `400 μm × 400 μm` square domain `[0, 400e-6] × [0, 400e-6]` (`sections/6_AM.tex:83`). -/
@[expose] def amDomain : Set (Fin 2 → ℝ) :=
  Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 400e-6)

theorem amDomain_def : amDomain = Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 400e-6) := rfl

theorem amDomain_volume_real :
    (volume : Measure (Fin 2 → ℝ)).real amDomain = (400e-6 : ℝ) ^ 2 := by
  rw [amDomain_def, Measure.real_def, Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num)]
  simp

/-- Spatial integral conservation of total phase fraction over any measurable domain `Ω ⊂ ℝ²`:
`∫ x in Ω, (φ_p t x + φ_l t x + φ_s t x) = volume.real Ω`. -/
theorem spatial_phaseSum_integral_eq_volume (Ω : Set (Fin 2 → ℝ)) (hΩ : MeasurableSet Ω)
    {T dTdt φ_p φ_l φ_s : ℝ → (Fin 2 → ℝ) → ℝ} {S_p S_l S_s : ℝ → ℝ → ℝ} {T_s T_f : ℝ}
    (h : ∀ x ∈ Ω, ∀ t, IsAMPhaseODEAt (fun s ↦ T s x) (fun s ↦ dTdt s x)
      (fun s ↦ φ_p s x) (fun s ↦ φ_l s x) (fun s ↦ φ_s s x) S_p S_l S_s T_s T_f t)
    (hinit : ∀ x ∈ Ω, φ_p 0 x = 1 ∧ φ_l 0 x = 0 ∧ φ_s 0 x = 0) (t : ℝ) :
    (∫ x in Ω, (φ_p t x + φ_l t x + φ_s t x)) =
      (volume : Measure (Fin 2 → ℝ)).real Ω := by
  have hcongr : Set.EqOn (fun x ↦ φ_p t x + φ_l t x + φ_s t x) (fun _ ↦ (1 : ℝ)) Ω := by
    intro x hx
    rcases hinit x hx with ⟨hp0, hl0, hs0⟩
    exact phaseSum_eq_one_of_init (h x hx) hp0 hl0 hs0 t
  rw [setIntegral_congr_fun hΩ hcongr]
  simp

/-- Spatial integral conservation over the additive-manufacturing `400 μm × 400 μm` square
`amDomain`: `∫ x in amDomain, (φ_p t x + φ_l t x + φ_s t x) = (400e-6)^2`. -/
theorem spatial_phaseSum_integral_amDomain
    {T dTdt φ_p φ_l φ_s : ℝ → (Fin 2 → ℝ) → ℝ} {S_p S_l S_s : ℝ → ℝ → ℝ} {T_s T_f : ℝ}
    (h : ∀ x ∈ amDomain, ∀ t, IsAMPhaseODEAt (fun s ↦ T s x) (fun s ↦ dTdt s x)
      (fun s ↦ φ_p s x) (fun s ↦ φ_l s x) (fun s ↦ φ_s s x) S_p S_l S_s T_s T_f t)
    (hinit : ∀ x ∈ amDomain, φ_p 0 x = 1 ∧ φ_l 0 x = 0 ∧ φ_s 0 x = 0) (t : ℝ) :
    (∫ x in amDomain, (φ_p t x + φ_l t x + φ_s t x)) = (400e-6 : ℝ) ^ 2 := by
  have hmeas : MeasurableSet amDomain := measurableSet_Icc
  have hcongr : Set.EqOn (fun x ↦ φ_p t x + φ_l t x + φ_s t x) (fun _ ↦ (1 : ℝ)) amDomain := by
    intro x hx
    rcases hinit x hx with ⟨hp0, hl0, hs0⟩
    exact phaseSum_eq_one_of_init (h x hx) hp0 hl0 hs0 t
  rw [setIntegral_congr_fun hmeas hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    amDomain_volume_real]

/-- Explicit time-varying dynamic heating and exponential powder-to-liquid melting witness
for the full coupled matrix PDE-ODE system with `T(t, x) = 1650 + x₀² + 2t`,
`φ_p(t, x) = exp(-(2/25) t)`, `φ_l(t, x) = 1 - exp(-(2/25) t)`, `φ_s(t, x) = 0`, `T_s = 1648`,
`T_f = 1673`, `ρ = 1, c_p = 1, κ = I`, and zero forcing `L = 0`. -/
@[expose] noncomputable def witnessT (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  1650 + (x 0) ^ 2 + 2 * t

@[simp]
theorem witnessT_apply (t : ℝ) (x : Fin 2 → ℝ) :
    witnessT t x = 1650 + (x 0) ^ 2 + 2 * t := rfl

/-- Exponentially decaying powder phase fraction `φ_p(t, x) = exp(-(2/25) t)` for the dynamic
heating/melting witness. -/
@[expose] noncomputable def witnessPhiP (t : ℝ) (_x : Fin 2 → ℝ) : ℝ :=
  Real.exp (-(2 / 25 : ℝ) * t)

@[simp]
theorem witnessPhiP_apply (t : ℝ) (x : Fin 2 → ℝ) :
    witnessPhiP t x = Real.exp (-(2 / 25 : ℝ) * t) := rfl

/-- Complementary liquid phase fraction `φ_l(t, x) = 1 - exp(-(2/25) t)` for the dynamic
heating/melting witness. -/
@[expose] noncomputable def witnessPhiL (t : ℝ) (_x : Fin 2 → ℝ) : ℝ :=
  1 - Real.exp (-(2 / 25 : ℝ) * t)

@[simp]
theorem witnessPhiL_apply (t : ℝ) (x : Fin 2 → ℝ) :
    witnessPhiL t x = 1 - Real.exp (-(2 / 25 : ℝ) * t) := rfl

/-- Zero solid phase fraction `φ_s(t, x) = 0` for the dynamic heating/melting witness. -/
@[expose] def witnessPhiS (_t : ℝ) (_x : Fin 2 → ℝ) : ℝ := 0

@[simp]
theorem witnessPhiS_apply (t : ℝ) (x : Fin 2 → ℝ) :
    witnessPhiS t x = 0 := rfl

theorem dynamic_am_witness (t : ℝ) (ht : 0 ≤ t) (x : Fin 2 → ℝ) :
    HasDerivAt (fun s ↦ witnessT s x) 2 t ∧
    IsAMPhaseODEAt (fun s ↦ witnessT s x) (fun _ ↦ 2)
      (fun s ↦ witnessPhiP s x) (fun s ↦ witnessPhiL s x) (fun s ↦ witnessPhiS s x)
      (fun T dTdt ↦ powderMeltSelector T dTdt 1648)
      (fun T dTdt ↦ liquidSolidifySelector T dTdt 1673)
      (fun T dTdt ↦ solidMeltSelector T dTdt 1648) 1648 1673 t ∧
    IsAMMatrixSystemAt 1 1 1648 1673
      (powderMeltSelector (witnessT t x) 2 1648)
      (liquidSolidifySelector (witnessT t x) 2 1673)
      (solidMeltSelector (witnessT t x) 2 1648) 0 (fun _ ↦ 1)
      (witnessT t) (witnessPhiP t) (witnessPhiL t) (witnessPhiS t)
      2 (-(2 / 25 : ℝ) * witnessPhiP t x) ((2 / 25 : ℝ) * witnessPhiP t x) 0 x ∧
    witnessPhiP 0 x = 1 ∧ witnessPhiL 0 x = 0 ∧ witnessPhiS 0 x = 0 ∧
    witnessPhiP t x + witnessPhiL t x + witnessPhiS t x = 1 ∧
    (0 < witnessPhiP t x ∧ witnessPhiP t x ≤ 1 ∧ 0 ≤ witnessPhiL t x) := by
  have hTgt : 1648 < witnessT t x := by
    rw [witnessT_apply]
    nlinarith [sq_nonneg (x 0)]
  have hSp : powderMeltSelector (witnessT t x) 2 1648 = 1 := by
    simp only [powderMeltSelector_apply]
    split_ifs with h1
    · rfl
    · exact absurd ⟨by norm_num, hTgt⟩ h1
  have hSs : solidMeltSelector (witnessT t x) 2 1648 = 1 := by
    simp only [solidMeltSelector_apply]
    split_ifs with h1
    · rfl
    · exact absurd ⟨by norm_num, hTgt⟩ h1
  have hSl : liquidSolidifySelector (witnessT t x) 2 1673 = 0 := by
    simp [liquidSolidifySelector_apply]
  have hTd : HasDerivAt (fun s ↦ witnessT s x) 2 t := by
    simpa [witnessT_apply] using
      ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1650 + (x 0) ^ 2)
  have hPd : HasDerivAt (fun s ↦ witnessPhiP s x) (-(2 / 25 : ℝ) * witnessPhiP t x) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(2 / 25 : ℝ) * s) (-(2 / 25 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 / 25 : ℝ))
    have hcomp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 / 25 : ℝ) * s))
        (Real.exp (-(2 / 25 : ℝ) * t) * -(2 / 25 : ℝ)) t :=
      (Real.hasDerivAt_exp (-(2 / 25 : ℝ) * t)).comp t hlin
    simpa [witnessPhiP_apply, mul_comm] using hcomp
  have hLd : HasDerivAt (fun s ↦ witnessPhiL s x) ((2 / 25 : ℝ) * witnessPhiP t x) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - witnessPhiP s x)
        (0 - -(2 / 25 : ℝ) * witnessPhiP t x) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hPd
    simpa [witnessPhiL_apply, witnessPhiP_apply] using hsub
  have hSd : HasDerivAt (fun s ↦ witnessPhiS s x) 0 t :=
    hasDerivAt_const t (0 : ℝ)
  have hODE : IsAMPhaseODEAt (fun s ↦ witnessT s x) (fun _ ↦ 2)
      (fun s ↦ witnessPhiP s x) (fun s ↦ witnessPhiL s x) (fun s ↦ witnessPhiS s x)
      (fun T dTdt ↦ powderMeltSelector T dTdt 1648)
      (fun T dTdt ↦ liquidSolidifySelector T dTdt 1673)
      (fun T dTdt ↦ solidMeltSelector T dTdt 1648) 1648 1673 t := by
    rw [isAMPhaseODEAt_def]
    dsimp only
    refine ⟨hTd, ?_, ?_, ?_⟩
    · convert hPd using 2
      rw [hSp]
      ring
    · convert hLd using 2
      rw [hSp, hSs, hSl, witnessPhiS_apply]
      ring
    · convert hSd using 2
      rw [hSs, hSl, witnessPhiS_apply]
      ring
  have hfderivT : ∀ y : Fin 2 → ℝ,
      fderiv ℝ (witnessT t) y = (2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) := by
    intro y
    have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) y :=
      hasFDerivAt_apply (0 : Fin 2) y
    have hsq : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1650 + (z 0) ^ 2 + 2 * t)
        ((2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) y := by
      have hmul : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1650 + z 0 * z 0 + 2 * t)
          ((y 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
            (y 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) y :=
        ((h0.mul h0).const_add (1650 : ℝ)).add_const (2 * t)
      have hfun : (fun z : Fin 2 → ℝ ↦ 1650 + (z 0) ^ 2 + 2 * t) =
          fun z ↦ 1650 + z 0 * z 0 + 2 * t := by
        ext z; ring
      let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
      have hder : ((2 * y 0) • p0) = (y 0) • p0 + (y 0) • p0 := by
        rw [← two_smul ℝ ((y 0) • p0), smul_smul]
      rw [hfun, hder]
      exact hmul
    exact hsq.fderiv
  have hGrad0 : ∀ y : Fin 2 → ℝ, amSpatialGrad (witnessT t) y 0 = 2 * y 0 := by
    intro y
    simp [amSpatialGrad_apply, hfderivT y]
  have hGrad1 : ∀ y : Fin 2 → ℝ, amSpatialGrad (witnessT t) y 1 = 0 := by
    intro y
    simp [amSpatialGrad_apply, hfderivT y]
  have hfderivGrad0 : fderiv ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 0) x =
      (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) := by
    have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
      hasFDerivAt_apply (0 : Fin 2) x
    have hmul : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * z 0)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := by
      simpa using h0.const_mul (2 : ℝ)
    exact hmul.fderiv
  have hLap :
      amSpatialDiv (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ amSpatialGrad (witnessT t) y) x =
        2 := by
    simp only [amSpatialDiv_apply, Matrix.one_mulVec, Fin.sum_univ_two]
    have hf0 : (fun y : Fin 2 → ℝ ↦ amSpatialGrad (witnessT t) y 0) = fun y ↦ 2 * y 0 :=
      funext hGrad0
    have hf1 : (fun y : Fin 2 → ℝ ↦ amSpatialGrad (witnessT t) y 1) = fun _ ↦ (0 : ℝ) :=
      funext hGrad1
    rw [hf0, hf1, hfderivGrad0]
    simp
  have hMat : IsAMMatrixSystemAt 1 1 1648 1673
      (powderMeltSelector (witnessT t x) 2 1648)
      (liquidSolidifySelector (witnessT t x) 2 1673)
      (solidMeltSelector (witnessT t x) 2 1648) 0 (fun _ ↦ 1)
      (witnessT t) (witnessPhiP t) (witnessPhiL t) (witnessPhiS t)
      2 (-(2 / 25 : ℝ) * witnessPhiP t x) ((2 / 25 : ℝ) * witnessPhiP t x) 0 x := by
    rw [isAMMatrixSystemAt_iff_isAMScalarSystemAt, isAMScalarSystemAt_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [hLap]
    · rw [hSp]
      ring
    · rw [hSp, hSs, hSl, witnessPhiS_apply]
      ring
    · rw [hSs, hSl, witnessPhiS_apply]
      ring
  have hexp_le : Real.exp (-(2 / 25 : ℝ) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  refine ⟨hTd, hODE, hMat, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [witnessPhiP_apply]
  · simp [witnessPhiL_apply]
  · simp [witnessPhiP_apply, witnessPhiL_apply, witnessPhiS_apply]
  · rw [witnessPhiP_apply]
    positivity
  · rw [witnessPhiP_apply]
    exact hexp_le
  · rw [witnessPhiL_apply]
    linarith

end PhaseConservation

/-! ### 4. Laser Heat Source (`sections/6_AM.tex:83-87`) -/

section LaserSource

/-- Parametric quartic-exponential laser heat source
`L(x, y) = A * exp ((-(x - x_c)^4 - (y - y_c)^4) / w)` (`sections/6_AM.tex:85`). -/
@[expose] noncomputable def laserHeatSource (A w x_c y_c x y : ℝ) : ℝ :=
  A * Real.exp (-((x - x_c) ^ 4 + (y - y_c) ^ 4) / w)

theorem laserHeatSource_def :
    laserHeatSource =
      fun A w x_c y_c x y ↦ A * Real.exp (-((x - x_c) ^ 4 + (y - y_c) ^ 4) / w) := rfl

@[simp]
theorem laserHeatSource_apply (A w x_c y_c x y : ℝ) :
    laserHeatSource A w x_c y_c x y =
      A * Real.exp (-((x - x_c) ^ 4 + (y - y_c) ^ 4) / w) := rfl

theorem laserHeatSource_eq_sub_sub (A w x_c y_c x y : ℝ) :
    laserHeatSource A w x_c y_c x y =
      A * Real.exp ((-(x - x_c) ^ 4 - (y - y_c) ^ 4) / w) := by
  simp only [laserHeatSource_apply]
  congr 2
  ring

theorem laserHeatSource_pos {A : ℝ} (hA : 0 < A) (w x_c y_c x y : ℝ) :
    0 < laserHeatSource A w x_c y_c x y :=
  mul_pos hA (Real.exp_pos _)

theorem laserHeatSource_nonneg {A : ℝ} (hA : 0 ≤ A) (w x_c y_c x y : ℝ) :
    0 ≤ laserHeatSource A w x_c y_c x y :=
  mul_nonneg hA (Real.exp_pos _).le

theorem laserHeatSource_center (A w x_c y_c : ℝ) :
    laserHeatSource A w x_c y_c x_c y_c = A := by
  simp [laserHeatSource_apply]

theorem laserHeatSource_le {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (x_c y_c x y : ℝ) :
    laserHeatSource A w x_c y_c x y ≤ A := by
  rw [laserHeatSource_apply]
  have hpow : 0 ≤ (x - x_c) ^ 4 + (y - y_c) ^ 4 := by positivity
  have harg : -((x - x_c) ^ 4 + (y - y_c) ^ 4) / w ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpow) hw.le
  calc A * Real.exp (-((x - x_c) ^ 4 + (y - y_c) ^ 4) / w)
      ≤ A * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr harg) hA
    _ = A := mul_one A

theorem laserHeatSource_eq_max_iff {A w : ℝ} (hA : 0 < A) (hw : 0 < w) (x_c y_c x y : ℝ) :
    laserHeatSource A w x_c y_c x y = A ↔ x = x_c ∧ y = y_c := by
  constructor
  · intro heq
    rw [laserHeatSource_apply] at heq
    have hexp : Real.exp (-((x - x_c) ^ 4 + (y - y_c) ^ 4) / w) = 1 := by
      have : A * Real.exp (-((x - x_c) ^ 4 + (y - y_c) ^ 4) / w) = A * 1 := by simpa using heq
      exact mul_left_cancel₀ hA.ne' this
    rw [Real.exp_eq_one_iff, div_eq_zero_iff] at hexp
    rcases hexp with hnum | hw0
    · have hsum : (x - x_c) ^ 4 + (y - y_c) ^ 4 = 0 := by linarith
      have hx4 : (x - x_c) ^ 4 = 0 := by
        have hx0 : 0 ≤ (x - x_c) ^ 4 := by positivity
        have hy0 : 0 ≤ (y - y_c) ^ 4 := by positivity
        linarith
      have hy4 : (y - y_c) ^ 4 = 0 := by linarith
      exact ⟨sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hx4),
        sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hy4)⟩
    · exact absurd hw0 hw.ne'
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    exact laserHeatSource_center A w x_c y_c

theorem laserHeatSource_lt_max {A w : ℝ} (hA : 0 < A) (hw : 0 < w) {x_c y_c x y : ℝ}
    (hne : x ≠ x_c ∨ y ≠ y_c) :
    laserHeatSource A w x_c y_c x y < A := by
  refine lt_of_le_of_ne (laserHeatSource_le hA.le hw x_c y_c x y) ?_
  intro heq
  have hxy := (laserHeatSource_eq_max_iff hA hw x_c y_c x y).mp heq
  rcases hne with hx | hy
  · exact hx hxy.1
  · exact hy hxy.2

theorem laserHeatSource_contDiff (A w x_c y_c : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ laserHeatSource A w x_c y_c p.1 p.2) := by
  simp only [laserHeatSource_def]
  refine contDiff_const.mul (Real.contDiff_exp.comp ?_)
  refine (((((contDiff_fst.sub contDiff_const).pow 4).add
    ((contDiff_snd.sub contDiff_const).pow 4)).neg).div_const w)

theorem laserHeatSource_continuous (A w x_c y_c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ laserHeatSource A w x_c y_c p.1 p.2) :=
  (laserHeatSource_contDiff A w x_c y_c).continuous

theorem laserHeatSource_symm_x (A w x_c y_c dx y : ℝ) :
    laserHeatSource A w x_c y_c (x_c - dx) y = laserHeatSource A w x_c y_c (x_c + dx) y := by
  simp only [laserHeatSource_apply]
  congr 2
  ring

theorem laserHeatSource_symm_y (A w x_c y_c x dy : ℝ) :
    laserHeatSource A w x_c y_c x (y_c - dy) = laserHeatSource A w x_c y_c x (y_c + dy) := by
  simp only [laserHeatSource_apply]
  congr 2
  ring

theorem laserHeatSource_symm_center (A w x_c y_c x y : ℝ) :
    laserHeatSource A w x_c y_c (2 * x_c - x) (2 * y_c - y) =
      laserHeatSource A w x_c y_c x y := by
  simp only [laserHeatSource_apply]
  congr 2
  ring

theorem laserHeatSource_antitone_radial {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w)
    {x_c y_c x₁ y₁ x₂ y₂ : ℝ} (hx : |x₁ - x_c| ≤ |x₂ - x_c|) (hy : |y₁ - y_c| ≤ |y₂ - y_c|) :
    laserHeatSource A w x_c y_c x₂ y₂ ≤ laserHeatSource A w x_c y_c x₁ y₁ := by
  simp only [laserHeatSource_apply]
  have hx4 : (x₁ - x_c) ^ 4 ≤ (x₂ - x_c) ^ 4 := by
    rw [← (by decide : Even 4).pow_abs (x₁ - x_c), ← (by decide : Even 4).pow_abs (x₂ - x_c)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 4
  have hy4 : (y₁ - y_c) ^ 4 ≤ (y₂ - y_c) ^ 4 := by
    rw [← (by decide : Even 4).pow_abs (y₁ - y_c), ← (by decide : Even 4).pow_abs (y₂ - y_c)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 4
  have harg : -((x₂ - x_c) ^ 4 + (y₂ - y_c) ^ 4) / w ≤
      -((x₁ - x_c) ^ 4 + (y₁ - y_c) ^ 4) / w :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hA

/-- Specialized laser heat source `L(x, y)` from `sections/6_AM.tex:85` with `A = 9e6`,
`w = 1e-8`, and `(x_c, y_c) = (200e-6, 400e-6)` (200 and 400 microns in meters). -/
@[expose] noncomputable def amLaserSource (x y : ℝ) : ℝ :=
  laserHeatSource (9e6 : ℝ) (1e-8 : ℝ) (200e-6 : ℝ) (400e-6 : ℝ) x y

theorem amLaserSource_def :
    amLaserSource = fun x y ↦ laserHeatSource (9e6 : ℝ) (1e-8 : ℝ) (200e-6 : ℝ) (400e-6 : ℝ) x y :=
  rfl

@[simp]
theorem amLaserSource_apply (x y : ℝ) :
    amLaserSource x y = laserHeatSource (9e6 : ℝ) (1e-8 : ℝ) (200e-6 : ℝ) (400e-6 : ℝ) x y :=
  rfl

/-- Time-switched additive-manufacturing laser profile active during `[0, 1.5e-3]` (the first
`1.5` milliseconds) and switched off thereafter (`sections/6_AM.tex:87`). -/
@[expose] noncomputable def amTimeLaser (t x y : ℝ) : ℝ :=
  if t ≤ 1.5e-3 then amLaserSource x y else 0

theorem amTimeLaser_def :
    amTimeLaser = fun t x y ↦ if t ≤ 1.5e-3 then amLaserSource x y else 0 := rfl

@[simp]
theorem amTimeLaser_apply (t x y : ℝ) :
    amTimeLaser t x y = if t ≤ 1.5e-3 then amLaserSource x y else 0 := rfl

theorem amLaserSource_pos (x y : ℝ) : 0 < amLaserSource x y :=
  laserHeatSource_pos (by norm_num) _ _ _ _ _

theorem amLaserSource_le (x y : ℝ) : amLaserSource x y ≤ 9e6 :=
  laserHeatSource_le (by norm_num) (by norm_num) _ _ _ _

theorem amLaserSource_center : amLaserSource 200e-6 400e-6 = 9e6 :=
  laserHeatSource_center _ _ _ _

theorem amLaserSource_eq_max_iff (x y : ℝ) :
    amLaserSource x y = 9e6 ↔ x = 200e-6 ∧ y = 400e-6 :=
  laserHeatSource_eq_max_iff (by norm_num) (by norm_num) _ _ _ _

theorem amLaserSource_continuous :
    Continuous (fun p : ℝ × ℝ ↦ amLaserSource p.1 p.2) :=
  laserHeatSource_continuous _ _ _ _

theorem amLaserSource_contDiff :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ amLaserSource p.1 p.2) :=
  laserHeatSource_contDiff _ _ _ _

theorem amLaserSource_symm_x (dx y : ℝ) :
    amLaserSource (200e-6 - dx) y = amLaserSource (200e-6 + dx) y :=
  laserHeatSource_symm_x _ _ _ _ dx y

theorem amLaserSource_symm_y (x dy : ℝ) :
    amLaserSource x (400e-6 - dy) = amLaserSource x (400e-6 + dy) :=
  laserHeatSource_symm_y _ _ _ _ x dy

theorem amLaserSource_antitone_radial {x₁ y₁ x₂ y₂ : ℝ}
    (hx : |x₁ - 200e-6| ≤ |x₂ - 200e-6|) (hy : |y₁ - 400e-6| ≤ |y₂ - 400e-6|) :
    amLaserSource x₂ y₂ ≤ amLaserSource x₁ y₁ :=
  laserHeatSource_antitone_radial (by norm_num) (by norm_num) hx hy

theorem amTimeLaser_nonneg (t x y : ℝ) : 0 ≤ amTimeLaser t x y := by
  simp only [amTimeLaser_apply]
  split_ifs
  · exact (amLaserSource_pos x y).le
  · exact le_rfl

theorem amTimeLaser_le (t x y : ℝ) : amTimeLaser t x y ≤ 9e6 := by
  simp only [amTimeLaser_apply]
  split_ifs
  · exact amLaserSource_le x y
  · norm_num

theorem amTimeLaser_eq_zero_of_gt {t : ℝ} (ht : 1.5e-3 < t) (x y : ℝ) :
    amTimeLaser t x y = 0 := by
  simp [amTimeLaser_apply, not_le.mpr ht]

end LaserSource

end

end Papers.arxiv_2110_06375
