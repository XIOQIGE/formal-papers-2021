module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Breda, Simone De Reggi, Francesca
   Scarabel, Rossana Vermiglio, and Jianhong Wu, "Bivariate collocation for computing R_0 in
   epidemic models with two structures", arXiv:2109.03206v1 (2021-09-07),
   https://arxiv.org/abs/2109.03206. Original paper copyright (c) 2021 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Age-Immunity Structured Epidemic Model and Disease-Free Equilibria

This module formalizes the nonlinear age-immunity structured epidemic PDE system, the disease-free
equilibrium boundary-value problem solved via the method of characteristics, the two explicit
disease-free equilibrium families (together with the second-derivative jump across the
characteristic separatrix), and the first-order variational linearization around a disease-free
equilibrium from Dimitri Breda, Simone De Reggi, Francesca Scarabel, Rossana Vermiglio, and
Jianhong Wu, *Bivariate collocation for computing $R_0$ in epidemic models with two structures*
(`arXiv:2109.03206v1`).

## Main declarations

- **Nonlinear age-immunity PDE system**: `IsImmunityWaningCurve`,
  `forceOfInfection`, `forceOfBoosting`,
  `forceOfInfection_add_forceOfBoosting`, `IsSusceptiblePDESolution`,
  `IsInfectedPDESolution`, `IsAgeImmunitySolution`.
- **Disease-free equilibrium and method of characteristics**:
  `IsDiseaseFreeEquilibrium`,
  `stationary_isAgeImmunitySolution_iff_isDiseaseFreeEquilibrium`,
  `hasDerivAt_along_characteristic`, `characteristic_sigma_eq_mul_exp`,
  `characteristic_eq_zero_of_immunity_one`, `sBar_along_characteristic_eq_zero`.
- **First explicit DFE family (`example4DFE`)**: `example4Waning`,
  `example4Birth`, `example4CharAgeZero`, `example4CharImmunityOne`,
  `example4Separatrix`, `example4DFE`, `example4DFE_nonneg`,
  `continuous_uncurry_example4DFE`, `integrableOn_example4DFE`,
  `example4DFE_c_eq_one`, `isDiseaseFreeEquilibrium_example4DFE`.
- **Second explicit DFE family (`example5DFE`) and regularity**: `example5Mortality`,
  `example5CharAgeZero`, `example5CharImmunityOne`,
  `example5Separatrix`, `example5DFE`, `example5DFE_nonneg`,
  `example5DFE_le_bound`, `continuousOn_uncurry_example5DFE`,
  `integrableOn_example5DFE`, `isDiseaseFreeEquilibrium_example5DFE_of_lt`,
  `deriv_deriv_example5DFE_of_lt`, `deriv_deriv_example5DFE_of_gt`,
  `not_contDiffOn_two_example5DFE`,
  `erratum_example7_second_deriv_above_vs_below`.
- **Linearization around the disease-free equilibrium**:
  `IsLinearizedSusceptibleSolution`, `IsLinearizedInfectiveSolution`,
  `hasDerivAt_susceptible_reaction_zero`,
  `hasDerivAt_susceptible_boundary_zero`,
  `hasDerivAt_infective_reaction_zero`,
  `hasDerivAt_ageImmunity_residual_zero`.

## Source correspondence

- `R02_CAMWA.tex` (`arXiv:2109.03206v1`):
  - `\label{s_ageimmunity}`, `\label{s_ai_model}`: `IsImmunityWaningCurve`,
    `forceOfInfection`, `forceOfBoosting`, `IsSusceptiblePDESolution`,
    `IsInfectedPDESolution`, `IsAgeImmunitySolution`.
  - `\label{s_ai_dfe}`, `\label{PDEsbar}`, `\label{IVPw}`, `\label{IVPsigma}`:
    `IsDiseaseFreeEquilibrium`,
    `stationary_isAgeImmunitySolution_iff_isDiseaseFreeEquilibrium`,
    `hasDerivAt_along_characteristic`, `characteristic_sigma_eq_mul_exp`,
    `characteristic_eq_zero_of_immunity_one`,
    `sBar_along_characteristic_eq_zero`, `example4DFE`,
    `isDiseaseFreeEquilibrium_example4DFE`.
  - `\label{sbar2}`, `\label{s_ai_tests}`: `example5DFE`,
    `continuousOn_uncurry_example5DFE`, `integrableOn_example5DFE`,
    `isDiseaseFreeEquilibrium_example5DFE_of_lt`,
    `not_contDiffOn_two_example5DFE`,
    `erratum_example7_second_deriv_above_vs_below`.
  - `\label{PDEy}`: `IsLinearizedSusceptibleSolution`,
    `IsLinearizedInfectiveSolution`, `hasDerivAt_ageImmunity_residual_zero`.

## Formalization notes

- In `arXiv:2109.03206v1` (Section 5.4, Example 7), the prose discussing the lack of $C^2$
  smoothness of the equilibrium $\bar s(a, w)$ from `\eqref{sbar2}` across $w = e^{-a}$ states that
  approaching $w = e^{-a}$ at fixed $a$ from above yields
  $\partial_{ww}\bar s(a, w) = 2 e^{3a} e^{1/\bar a} e^{-1/(\bar a - a)} \neq 0$ while approaching
  from below yields $0$. Because $\bar s(a, w)$ is supported on $w \leq e^{-a}$ and vanishes for
  $w \geq e^{-a}$, the two one-sided limits are interchanged: $\partial_{ww}\bar s(a, w)$ vanishes
  for $w > e^{-a}$ (approaching $w = e^{-a}$ from above) and equals
  $2 e^{3a} e^{1/\bar a} e^{-1/(\bar a - a)} > 0$ for $w < e^{-a}$ (approaching from below); see
  `erratum_example7_second_deriv_above_vs_below`. The jump discontinuity across
  $w = e^{-a}$ and failure of $C^2$ regularity (`not_contDiffOn_two_example5DFE`) hold as
  stated.
- Two minor variable-order slips in displayed equations of `arXiv:2109.03206v1` — writing
  $-\mu(a) i(t, w, a)$ for $-\mu(a) i(t, a, w)$ in Section 5.1 (written $-\mu(a) v(t, a, w)$ in
  `\eqref{PDEy}`) and $-\mu(a)\bar s(t, a, w)$ for $-\mu(a)\bar s(a, w)$ in `\eqref{PDEsbar}` — are
  formalized in their intended argument forms.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2109_03206

/-! ### 1. Nonlinear Age-Immunity Epidemic PDE System -/

section NonlinearModel

/-- Predicate stating that `w : ℝ → ℝ` solves the immunity waning ODE `w'(t) = -g(w(t))`. -/
def IsImmunityWaningCurve (g w : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt w (-g (w t)) t

/-- Definitional expansion of `IsImmunityWaningCurve`. -/
theorem isImmunityWaningCurve_def (g w : ℝ → ℝ) :
    IsImmunityWaningCurve g w = ∀ t, HasDerivAt w (-g (w t)) t := by rfl

@[simp, grind =]
theorem isImmunityWaningCurve_iff {g w : ℝ → ℝ} :
    IsImmunityWaningCurve g w ↔ ∀ t, HasDerivAt w (-g (w t)) t := by rfl

/-- Force of infection $\lambda(t, w) = \beta(w) \int_0^1 \nu(\omega)
\int_0^{\bar a} i(t, a, \omega)\,\mathrm{d}a\,\mathrm{d}\omega$ acting at time `t` on susceptibles
with immunity level `w`. -/
noncomputable def forceOfInfection (aBar : ℝ) (β ν : ℝ → ℝ) (i : ℝ → ℝ → ℝ → ℝ)
    (t w : ℝ) : ℝ :=
  β w * ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω

/-- Definitional expansion of `forceOfInfection`. -/
theorem forceOfInfection_def (aBar : ℝ) (β ν : ℝ → ℝ) (i : ℝ → ℝ → ℝ → ℝ) :
    forceOfInfection aBar β ν i =
      fun t w ↦ β w * ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω := by rfl

@[simp, grind =]
theorem forceOfInfection_apply (aBar : ℝ) (β ν : ℝ → ℝ) (i : ℝ → ℝ → ℝ → ℝ) (t w : ℝ) :
    forceOfInfection aBar β ν i t w =
      β w * ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω := by rfl

@[simp, grind =]
theorem forceOfInfection_zero (aBar : ℝ) (β ν : ℝ → ℝ) :
    forceOfInfection aBar β ν 0 = 0 := by ext t w; simp

/-- Homogeneity of `forceOfInfection` under scalar multiplication of `i`. -/
theorem forceOfInfection_const_mul (aBar : ℝ) (β ν : ℝ → ℝ) (c : ℝ)
    (i : ℝ → ℝ → ℝ → ℝ) (t w : ℝ) :
    forceOfInfection aBar β ν (fun t' a ω ↦ c * i t' a ω) t w =
      c * forceOfInfection aBar β ν i t w := by
  simp only [forceOfInfection_apply, intervalIntegral.integral_const_mul]
  have h : (fun ω ↦ ν ω * (c * ∫ a in (0 : ℝ)..aBar, i t a ω)) =
      fun ω ↦ c * (ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω) := by ext ω; ring
  rw [h, intervalIntegral.integral_const_mul]; ring

/-- Force of immunity boosting $\eta(t, w) = \alpha(w) \int_0^1 \nu(\omega)
\int_0^{\bar a} i(t, a, \omega)\,\mathrm{d}a\,\mathrm{d}\omega$ acting at time `t` on susceptibles
with immunity level `w`. -/
noncomputable def forceOfBoosting (aBar : ℝ) (α ν : ℝ → ℝ) (i : ℝ → ℝ → ℝ → ℝ)
    (t w : ℝ) : ℝ :=
  α w * ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω

/-- Definitional expansion of `forceOfBoosting`. -/
theorem forceOfBoosting_def (aBar : ℝ) (α ν : ℝ → ℝ) (i : ℝ → ℝ → ℝ → ℝ) :
    forceOfBoosting aBar α ν i =
      fun t w ↦ α w * ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω := by rfl

@[simp, grind =]
theorem forceOfBoosting_apply (aBar : ℝ) (α ν : ℝ → ℝ) (i : ℝ → ℝ → ℝ → ℝ) (t w : ℝ) :
    forceOfBoosting aBar α ν i t w =
      α w * ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω := by rfl

@[simp, grind =]
theorem forceOfBoosting_zero (aBar : ℝ) (α ν : ℝ → ℝ) :
    forceOfBoosting aBar α ν 0 = 0 := by ext t w; simp

/-- Homogeneity of `forceOfBoosting` under scalar multiplication of `i`. -/
theorem forceOfBoosting_const_mul (aBar : ℝ) (α ν : ℝ → ℝ) (c : ℝ)
    (i : ℝ → ℝ → ℝ → ℝ) (t w : ℝ) :
    forceOfBoosting aBar α ν (fun t' a ω ↦ c * i t' a ω) t w =
      c * forceOfBoosting aBar α ν i t w := by
  simp only [forceOfBoosting_apply, intervalIntegral.integral_const_mul]
  have h : (fun ω ↦ ν ω * (c * ∫ a in (0 : ℝ)..aBar, i t a ω)) =
      fun ω ↦ c * (ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω) := by ext ω; ring
  rw [h, intervalIntegral.integral_const_mul]; ring

/-- When `α w + β w = 1`, the sum of the force of infection and the force of boosting equals the
total infectivity integral. -/
theorem forceOfInfection_add_forceOfBoosting (aBar : ℝ) {α β : ℝ → ℝ} (ν : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ → ℝ) (t : ℝ) {w : ℝ} (hαβ : α w + β w = 1) :
    forceOfInfection aBar β ν i t w + forceOfBoosting aBar α ν i t w =
      ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω := by
  simp only [forceOfInfection_apply, forceOfBoosting_apply]
  calc
    β w * (∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω) +
        α w * (∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω) =
      (α w + β w) * ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω := by ring
    _ = ∫ ω in (0 : ℝ)..1, ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω := by rw [hαβ, one_mul]

/-- Nonlinear transport-reaction boundary-value problem governing the susceptible density
`s(t, a, w)` on `ℝ × [0, aBar] × [0, 1]` coupled to an infective density `i(t, a, w)`. -/
def IsSusceptiblePDESolution (aBar γ : ℝ) (g μ α β ν birthRate : ℝ → ℝ)
    (s i : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
    DifferentiableAt ℝ (fun t' ↦ s t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ s t a' w) a ∧
      DifferentiableAt ℝ (fun w' ↦ g w' * s t a w') w ∧
      deriv (fun t' ↦ s t' a w) t + deriv (fun a' ↦ s t a' w) a -
          deriv (fun w' ↦ g w' * s t a w') w =
        -(μ a + forceOfInfection aBar β ν i t w + forceOfBoosting aBar α ν i t w) * s t a w) ∧
    (∀ t, ∀ a ∈ Icc 0 aBar,
      IntervalIntegrable (fun w ↦ i t a w) volume 0 1 ∧
        IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν i t w * s t a w) volume 0 1 ∧
        g 1 * s t a 1 = γ * (∫ w in (0 : ℝ)..1, i t a w) +
          ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν i t w * s t a w) ∧
    (∀ t, ∀ w ∈ Icc 0 1, s t 0 w = birthRate w)

/-- Definitional expansion of `IsSusceptiblePDESolution`. -/
theorem isSusceptiblePDESolution_def (aBar γ : ℝ) (g μ α β ν birthRate : ℝ → ℝ)
    (s i : ℝ → ℝ → ℝ → ℝ) :
    IsSusceptiblePDESolution aBar γ g μ α β ν birthRate s i =
      ((∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
        DifferentiableAt ℝ (fun t' ↦ s t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ s t a' w) a ∧
          DifferentiableAt ℝ (fun w' ↦ g w' * s t a w') w ∧
          deriv (fun t' ↦ s t' a w) t + deriv (fun a' ↦ s t a' w) a -
              deriv (fun w' ↦ g w' * s t a w') w =
            -(μ a + forceOfInfection aBar β ν i t w + forceOfBoosting aBar α ν i t w) * s t a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar,
          IntervalIntegrable (fun w ↦ i t a w) volume 0 1 ∧
            IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν i t w * s t a w) volume 0 1 ∧
            g 1 * s t a 1 = γ * (∫ w in (0 : ℝ)..1, i t a w) +
              ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν i t w * s t a w) ∧
        (∀ t, ∀ w ∈ Icc 0 1, s t 0 w = birthRate w)) := by rfl

@[simp, grind =]
theorem isSusceptiblePDESolution_iff {aBar γ : ℝ} {g μ α β ν birthRate : ℝ → ℝ}
    {s i : ℝ → ℝ → ℝ → ℝ} :
    IsSusceptiblePDESolution aBar γ g μ α β ν birthRate s i ↔
      (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
        DifferentiableAt ℝ (fun t' ↦ s t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ s t a' w) a ∧
          DifferentiableAt ℝ (fun w' ↦ g w' * s t a w') w ∧
          deriv (fun t' ↦ s t' a w) t + deriv (fun a' ↦ s t a' w) a -
              deriv (fun w' ↦ g w' * s t a w') w =
            -(μ a + forceOfInfection aBar β ν i t w + forceOfBoosting aBar α ν i t w) * s t a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar,
          IntervalIntegrable (fun w ↦ i t a w) volume 0 1 ∧
            IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν i t w * s t a w) volume 0 1 ∧
            g 1 * s t a 1 = γ * (∫ w in (0 : ℝ)..1, i t a w) +
              ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν i t w * s t a w) ∧
        (∀ t, ∀ w ∈ Icc 0 1, s t 0 w = birthRate w) := by rfl

/-- Nonlinear transport-reaction boundary-value problem governing the infected density `i(t, a, w)`
on `ℝ × [0, aBar] × [0, 1]` coupled to `s(t, a, w)` without vertical transmission or immunity
change during infection. -/
def IsInfectedPDESolution (aBar γ : ℝ) (μ β ν : ℝ → ℝ) (s i : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t, ∀ ω ∈ Icc 0 1, IntervalIntegrable (fun a ↦ i t a ω) volume 0 aBar) ∧
    (∀ t, IntervalIntegrable (fun ω ↦ ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω) volume 0 1) ∧
    (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
      DifferentiableAt ℝ (fun t' ↦ i t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ i t a' w) a ∧
        deriv (fun t' ↦ i t' a w) t + deriv (fun a' ↦ i t a' w) a =
          forceOfInfection aBar β ν i t w * s t a w - μ a * i t a w - γ * i t a w) ∧
    (∀ t, ∀ a ∈ Icc 0 aBar, i t a 1 = 0) ∧ (∀ t, ∀ w ∈ Icc 0 1, i t 0 w = 0)

/-- Definitional expansion of `IsInfectedPDESolution`. -/
theorem isInfectedPDESolution_def (aBar γ : ℝ) (μ β ν : ℝ → ℝ) (s i : ℝ → ℝ → ℝ → ℝ) :
    IsInfectedPDESolution aBar γ μ β ν s i =
      ((∀ t, ∀ ω ∈ Icc 0 1, IntervalIntegrable (fun a ↦ i t a ω) volume 0 aBar) ∧
        (∀ t, IntervalIntegrable (fun ω ↦ ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω) volume 0 1) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
          DifferentiableAt ℝ (fun t' ↦ i t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ i t a' w) a ∧
            deriv (fun t' ↦ i t' a w) t + deriv (fun a' ↦ i t a' w) a =
              forceOfInfection aBar β ν i t w * s t a w - μ a * i t a w - γ * i t a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, i t a 1 = 0) ∧ (∀ t, ∀ w ∈ Icc 0 1, i t 0 w = 0)) := by rfl

@[simp, grind =]
theorem isInfectedPDESolution_iff {aBar γ : ℝ} {μ β ν : ℝ → ℝ} {s i : ℝ → ℝ → ℝ → ℝ} :
    IsInfectedPDESolution aBar γ μ β ν s i ↔
      (∀ t, ∀ ω ∈ Icc 0 1, IntervalIntegrable (fun a ↦ i t a ω) volume 0 aBar) ∧
        (∀ t, IntervalIntegrable (fun ω ↦ ν ω * ∫ a in (0 : ℝ)..aBar, i t a ω) volume 0 1) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
          DifferentiableAt ℝ (fun t' ↦ i t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ i t a' w) a ∧
            deriv (fun t' ↦ i t' a w) t + deriv (fun a' ↦ i t a' w) a =
              forceOfInfection aBar β ν i t w * s t a w - μ a * i t a w - γ * i t a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, i t a 1 = 0) ∧ (∀ t, ∀ w ∈ Icc 0 1, i t 0 w = 0) := by rfl

/-- Coupled nonlinear age-immunity epidemic PDE system for susceptible and infected densities
`(s, i)` on `ℝ × [0, aBar] × [0, 1]`. -/
def IsAgeImmunitySolution (aBar γ : ℝ) (g μ α β ν birthRate : ℝ → ℝ)
    (s i : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsSusceptiblePDESolution aBar γ g μ α β ν birthRate s i ∧
    IsInfectedPDESolution aBar γ μ β ν s i

/-- Definitional expansion of `IsAgeImmunitySolution`. -/
theorem isAgeImmunitySolution_def (aBar γ : ℝ) (g μ α β ν birthRate : ℝ → ℝ)
    (s i : ℝ → ℝ → ℝ → ℝ) :
    IsAgeImmunitySolution aBar γ g μ α β ν birthRate s i =
      (IsSusceptiblePDESolution aBar γ g μ α β ν birthRate s i ∧
        IsInfectedPDESolution aBar γ μ β ν s i) := by rfl

@[simp, grind =]
theorem isAgeImmunitySolution_iff {aBar γ : ℝ} {g μ α β ν birthRate : ℝ → ℝ}
    {s i : ℝ → ℝ → ℝ → ℝ} :
    IsAgeImmunitySolution aBar γ g μ α β ν birthRate s i ↔
      IsSusceptiblePDESolution aBar γ g μ α β ν birthRate s i ∧
        IsInfectedPDESolution aBar γ μ β ν s i := by rfl

end NonlinearModel

/-! ### 2. Disease-Free Equilibrium and Method of Characteristics -/

section DiseaseFreeEquilibrium

/-- Stationary disease-free equilibrium boundary-value problem for the susceptible density
`sBar(a, w)` on `[0, aBar] × [0, 1]` in the absence of infection. -/
def IsDiseaseFreeEquilibrium (aBar : ℝ) (g μ birthRate : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) : Prop :=
  (∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
    DifferentiableAt ℝ (fun a' ↦ sBar a' w) a ∧
      DifferentiableAt ℝ (fun w' ↦ g w' * sBar a w') w ∧
      deriv (fun a' ↦ sBar a' w) a - deriv (fun w' ↦ g w' * sBar a w') w = -μ a * sBar a w) ∧
    (∀ a ∈ Icc 0 aBar, g 1 * sBar a 1 = 0) ∧ (∀ w ∈ Icc 0 1, sBar 0 w = birthRate w)

/-- Definitional expansion of `IsDiseaseFreeEquilibrium`. -/
theorem isDiseaseFreeEquilibrium_def (aBar : ℝ) (g μ birthRate : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) :
    IsDiseaseFreeEquilibrium aBar g μ birthRate sBar =
      ((∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
        DifferentiableAt ℝ (fun a' ↦ sBar a' w) a ∧
          DifferentiableAt ℝ (fun w' ↦ g w' * sBar a w') w ∧
          deriv (fun a' ↦ sBar a' w) a - deriv (fun w' ↦ g w' * sBar a w') w = -μ a * sBar a w) ∧
        (∀ a ∈ Icc 0 aBar, g 1 * sBar a 1 = 0) ∧ (∀ w ∈ Icc 0 1, sBar 0 w = birthRate w)) := by
  rfl

@[simp, grind =]
theorem isDiseaseFreeEquilibrium_iff {aBar : ℝ} {g μ birthRate : ℝ → ℝ}
    {sBar : ℝ → ℝ → ℝ} :
    IsDiseaseFreeEquilibrium aBar g μ birthRate sBar ↔
      (∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
        DifferentiableAt ℝ (fun a' ↦ sBar a' w) a ∧
          DifferentiableAt ℝ (fun w' ↦ g w' * sBar a w') w ∧
          deriv (fun a' ↦ sBar a' w) a - deriv (fun w' ↦ g w' * sBar a w') w = -μ a * sBar a w) ∧
        (∀ a ∈ Icc 0 aBar, g 1 * sBar a 1 = 0) ∧ (∀ w ∈ Icc 0 1, sBar 0 w = birthRate w) := by
  rfl

/-- A time-independent infection-free density pair `(fun _ a w ↦ sBar a w, fun _ _ _ ↦ 0)` solves
the coupled nonlinear age-immunity PDE system if and only if `sBar` is a disease-free
equilibrium. -/
theorem stationary_isAgeImmunitySolution_iff_isDiseaseFreeEquilibrium
    (aBar γ : ℝ) (g μ α β ν birthRate : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ) :
    IsAgeImmunitySolution aBar γ g μ α β ν birthRate
      (fun _ a w ↦ sBar a w) (fun _ _ _ ↦ 0) ↔
      IsDiseaseFreeEquilibrium aBar g μ birthRate sBar := by
  have hzero : (fun (_ : ℝ) (_ : ℝ) (_ : ℝ) ↦ (0 : ℝ)) = 0 := rfl
  simp [IsAgeImmunitySolution, IsSusceptiblePDESolution, IsInfectedPDESolution,
    IsDiseaseFreeEquilibrium, hzero, intervalIntegrable_const]

/-- Method of characteristics for the disease-free equilibrium PDE: if `sBar : ℝ × ℝ → ℝ` is
Fréchet-differentiable at `(a, wCurve a)`, `g` has derivative `dg` at `wCurve a`, `wCurve` satisfies
`w'(a) = -g(w(a))` at `a`, and `sBar` satisfies the equilibrium PDE at `(a, wCurve a)`, then
`σ(a') := sBar(a', wCurve a')` satisfies `σ'(a) = (dg - μ a) * σ(a)`. -/
theorem hasDerivAt_along_characteristic {sBar : ℝ × ℝ → ℝ} {g μ wCurve : ℝ → ℝ}
    {a dg : ℝ} (hs : DifferentiableAt ℝ sBar (a, wCurve a))
    (hg : HasDerivAt g dg (wCurve a))
    (hw : HasDerivAt wCurve (-g (wCurve a)) a)
    (hpde : deriv (fun a' ↦ sBar (a', wCurve a)) a -
        deriv (fun w' ↦ g w' * sBar (a, w')) (wCurve a) = -μ a * sBar (a, wCurve a)) :
    HasDerivAt (fun a' ↦ sBar (a', wCurve a')) ((dg - μ a) * sBar (a, wCurve a)) a := by
  let L := fderiv ℝ sBar (a, wCurve a)
  have hF : HasFDerivAt sBar L (a, wCurve a) := hs.hasFDerivAt
  have ha_part : HasDerivAt (fun a' ↦ sBar (a', wCurve a)) (L (1, 0)) a :=
    hF.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (wCurve a)))
  have hw_part : HasDerivAt (fun w' ↦ sBar (a, w')) (L (0, 1)) (wCurve a) :=
    hF.comp_hasDerivAt (wCurve a)
      ((hasDerivAt_const (wCurve a) a).prodMk (hasDerivAt_id (wCurve a)))
  have hgw : HasDerivAt (fun w' ↦ g w' * sBar (a, w'))
      (dg * sBar (a, wCurve a) + g (wCurve a) * L (0, 1)) (wCurve a) := hg.mul hw_part
  have hsigma : HasDerivAt (fun a' ↦ sBar (a', wCurve a')) (L (1, -g (wCurve a))) a :=
    hF.comp_hasDerivAt a ((hasDerivAt_id a).prodMk hw)
  have hL_decomp : L (1, -g (wCurve a)) = L (1, 0) - g (wCurve a) * L (0, 1) := by
    have hpair : ((1 : ℝ), -g (wCurve a)) = (1, 0) - g (wCurve a) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_sub, map_smul, smul_eq_mul]
  rw [ha_part.deriv, hgw.deriv] at hpde
  have hval : L (1, -g (wCurve a)) = (dg - μ a) * sBar (a, wCurve a) := by
    rw [hL_decomp]; linarith
  exact hval ▸ hsigma

/-- Exponential integration formula along characteristics: if `a₀ ≤ a₁`, `r` is continuous on
`[a₀, a₁]`, and `σ` satisfies `σ'(a) = r(a) * σ(a)` within `[a₀, a₁]` at every `a ∈ [a₀, a₁]`,
then `σ(a₁) = σ(a₀) * exp(∫ τ in a₀..a₁, r τ)`. -/
theorem characteristic_sigma_eq_mul_exp {r σ : ℝ → ℝ} {a₀ a₁ : ℝ}
    (ha : a₀ ≤ a₁) (hr : ContinuousOn r (Icc a₀ a₁))
    (hσ : ∀ a ∈ Icc a₀ a₁, HasDerivWithinAt σ (r a * σ a) (Icc a₀ a₁) a) :
    σ a₁ = σ a₀ * Real.exp (∫ τ in a₀..a₁, r τ) := by
  let F : ℝ → ℝ := fun a ↦ σ a * Real.exp (-∫ τ in a₀..a, r τ)
  have hF_deriv : ∀ a ∈ Icc a₀ a₁, HasDerivWithinAt F 0 (Icc a₀ a₁) a := by
    intro a ha_mem
    have hsub : uIcc a₀ a ⊆ Icc a₀ a₁ := by
      rw [uIcc_of_le ha_mem.1]; exact Icc_subset_Icc_right ha_mem.2
    have hint : IntervalIntegrable r volume a₀ a := (hr.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter r (𝓝[Icc a₀ a₁] a) :=
      hr.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a
    have : Fact (a ∈ Icc a₀ a₁) := ⟨ha_mem⟩
    have h_int_deriv : HasDerivWithinAt (fun u ↦ ∫ τ in a₀..u, r τ) (r a) (Icc a₀ a₁) a :=
      intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hr a ha_mem)
    have h_prod := (hσ a ha_mem).mul h_int_deriv.neg.exp
    convert h_prod using 1
    ring
  have hdiff : ‖F a₁ - F a₀‖ ≤ 0 * ‖a₁ - a₀‖ :=
    (convex_Icc a₀ a₁).norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv
      (fun _ _ ↦ by simp) ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩
  have hFeq : F a₁ = F a₀ := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hdiff))
  have hF0 : F a₀ = σ a₀ := by simp [F]
  rw [hF0] at hFeq
  calc
    σ a₁ = F a₁ * Real.exp (∫ τ in a₀..a₁, r τ) := by
      simp only [F, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = σ a₀ * Real.exp (∫ τ in a₀..a₁, r τ) := by rw [hFeq]

/-- If `g 1 ≠ 0` and `g 1 * sBar a₀ 1 = 0`, any solution `σ` of the characteristic ODE along a
curve starting at `wCurve a₀ = 1` vanishes identically on `[a₀, a₁]`. -/
theorem characteristic_eq_zero_of_immunity_one {g wCurve r : ℝ → ℝ} {sBar : ℝ → ℝ → ℝ}
    {a₀ a₁ : ℝ} (ha : a₀ ≤ a₁) (hr : ContinuousOn r (Icc a₀ a₁))
    (hσ : ∀ a ∈ Icc a₀ a₁, HasDerivWithinAt (fun a' ↦ sBar a' (wCurve a'))
      (r a * sBar a (wCurve a)) (Icc a₀ a₁) a)
    (hw₀ : wCurve a₀ = 1) (hg1 : g 1 ≠ 0) (hbc : g 1 * sBar a₀ 1 = 0) :
    sBar a₁ (wCurve a₁) = 0 := by
  have hs0 : sBar a₀ 1 = 0 := (mul_eq_zero.mp hbc).resolve_left hg1
  rw [characteristic_sigma_eq_mul_exp ha hr hσ, hw₀, hs0, zero_mul]

/-- A Fréchet-differentiable disease-free equilibrium vanishes along every characteristic curve in
`[0, aBar] × [0, 1]` starting on the full-immunity boundary `wCurve a₀ = 1` whenever `g 1 ≠ 0`. -/
theorem sBar_along_characteristic_eq_zero {aBar a₀ a₁ : ℝ} {g dg μ birthRate wCurve : ℝ → ℝ}
    {sBar : ℝ → ℝ → ℝ} (hDFE : IsDiseaseFreeEquilibrium aBar g μ birthRate sBar)
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a₁) (ha₁ : a₁ ≤ aBar)
    (hw_mem : ∀ a ∈ Icc a₀ a₁, wCurve a ∈ Icc 0 1)
    (hs_diff : ∀ a ∈ Icc a₀ a₁, DifferentiableAt ℝ (Function.uncurry sBar) (a, wCurve a))
    (hg_deriv : ∀ a ∈ Icc a₀ a₁, HasDerivAt g (dg (wCurve a)) (wCurve a))
    (hr_cont : ContinuousOn (fun a ↦ dg (wCurve a) - μ a) (Icc a₀ a₁))
    (hw_ode : ∀ a ∈ Icc a₀ a₁, HasDerivAt wCurve (-g (wCurve a)) a)
    (hw₀ : wCurve a₀ = 1) (hg1 : g 1 ≠ 0) :
    sBar a₁ (wCurve a₁) = 0 := by
  refine characteristic_eq_zero_of_immunity_one ha hr_cont (fun a ha_mem ↦ ?_) hw₀ hg1
    (hDFE.2.1 a₀ ⟨ha₀, ha.trans ha₁⟩)
  have ha_dom : a ∈ Icc 0 aBar := ⟨ha₀.trans ha_mem.1, ha_mem.2.trans ha₁⟩
  exact (hasDerivAt_along_characteristic (hs_diff a ha_mem) (hg_deriv a ha_mem)
    (hw_ode a ha_mem) (hDFE.1 a ha_dom (wCurve a) (hw_mem a ha_mem)).2.2).hasDerivWithinAt

end DiseaseFreeEquilibrium

/-! ### 3. Calculus Helpers and First Explicit DFE Family (`example4DFE`) -/

section Helpers

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {df dg x : ℝ} (hf : HasDerivAt f df x)
    (hfg : ∀ y, g y = f y) (hd : dg = df) : HasDerivAt g dg x := by
  have heq : g = f := funext hfg
  rwa [heq, hd]

private lemma hasDerivAt_quad_zero (A B : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ε * A + ε ^ 2 * B) A 0 := by
  exact hasDerivAt_congr
    (((hasDerivAt_id 0).const_mul A).add (((hasDerivAt_id 0).pow 2).const_mul B))
    (fun ε ↦ by dsimp; ring) (by dsimp; ring)

private lemma hasDerivAt_ite_of_eq_deriv (P : ℝ → Prop) [DecidablePred P]
    {φ ψ : ℝ → ℝ} {x₀ d : ℝ} (hval : φ x₀ = ψ x₀)
    (hφ : HasDerivAt φ d x₀) (hψ : HasDerivAt ψ d x₀) :
    HasDerivAt (fun x ↦ if P x then φ x else ψ x) d x₀ := by
  rw [hasDerivAt_iff_tendsto] at hφ hψ ⊢
  have hx₀ : (if P x₀ then φ x₀ else ψ x₀) = φ x₀ := by split_ifs <;> [rfl; exact hval.symm]
  rw [hx₀]
  have hsum : Tendsto (fun x ↦ ‖x - x₀‖⁻¹ * ‖φ x - φ x₀ - (x - x₀) • d‖ +
      ‖x - x₀‖⁻¹ * ‖ψ x - ψ x₀ - (x - x₀) • d‖) (𝓝 x₀) (𝓝 0) := by
    simpa using hφ.add hψ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ by positivity) fun x ↦ ?_
  split_ifs
  · exact le_add_of_nonneg_right (by positivity)
  · rw [← hval]; exact le_add_of_nonneg_left (by positivity)

private lemma hasDerivAt_if_le_zero {f g φ : ℝ → ℝ} {x₀ d : ℝ}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hφ : HasDerivAt φ d x₀)
    (hseam_val : f x₀ = g x₀ → φ x₀ = 0) (hseam_deriv : f x₀ = g x₀ → d = 0) :
    HasDerivAt (fun x ↦ if f x ≤ g x then φ x else 0) (if f x₀ < g x₀ then d else 0) x₀ := by
  rcases lt_trichotomy (f x₀) (g x₀) with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    refine hφ.congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually_lt hg hlt] with x hx using ite_eq_left hx.le
  · rw [heq, ite_eq_right (lt_irrefl _)]
    have hd : d = 0 := hseam_deriv heq
    rw [hd] at hφ
    exact hasDerivAt_ite_of_eq_deriv (fun x ↦ f x ≤ g x) (hseam_val heq) hφ (hasDerivAt_const x₀ 0)
  · rw [ite_eq_right (not_lt_of_gt hgt)]
    refine (hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hg.eventually_lt hf hgt] with x hx using ite_eq_right (not_le_of_gt hx)

end Helpers

section Example4

/-- Immunity waning rate $g(w) = \gamma (c - w)$ of Example 4. -/
def example4Waning (γ c w : ℝ) : ℝ := γ * (c - w)

/-- Definitional expansion of `example4Waning`. -/
theorem example4Waning_def (γ c : ℝ) : example4Waning γ c = fun w ↦ γ * (c - w) := by rfl

@[simp, grind =]
theorem example4Waning_apply (γ c w : ℝ) : example4Waning γ c w = γ * (c - w) := by rfl

/-- Birth immunity distribution $\mathcal{B}(w) = (1 - w)^2$ used in Examples 4 and 5. -/
def example4Birth (w : ℝ) : ℝ := (1 - w) ^ 2

/-- Definitional expansion of `example4Birth`. -/
theorem example4Birth_def : example4Birth = fun w ↦ (1 - w) ^ 2 := by rfl

@[simp, grind =]
theorem example4Birth_apply (w : ℝ) : example4Birth w = (1 - w) ^ 2 := by rfl

/-- Characteristic curve $w(a) = c + e^{\gamma a}(w_0 - c)$ of Example 4 starting at `(0, w₀)`. -/
noncomputable def example4CharAgeZero (γ c w₀ a : ℝ) : ℝ := c + Real.exp (γ * a) * (w₀ - c)

/-- Definitional expansion of `example4CharAgeZero`. -/
theorem example4CharAgeZero_def (γ c w₀ a : ℝ) :
    example4CharAgeZero γ c w₀ a = c + Real.exp (γ * a) * (w₀ - c) := by rfl

@[simp, grind =]
theorem example4CharAgeZero_zero (γ c w₀ : ℝ) : example4CharAgeZero γ c w₀ 0 = w₀ := by
  simp [example4CharAgeZero_def]

/-- Characteristic curve $w(a) = c + e^{\gamma (a - a_0)}(1 - c)$ of Example 4 starting at
`(a₀, 1)`. -/
noncomputable def example4CharImmunityOne (γ c a₀ a : ℝ) : ℝ :=
  c + Real.exp (γ * (a - a₀)) * (1 - c)

/-- Definitional expansion of `example4CharImmunityOne`. -/
theorem example4CharImmunityOne_def (γ c a₀ a : ℝ) :
    example4CharImmunityOne γ c a₀ a = c + Real.exp (γ * (a - a₀)) * (1 - c) := by rfl

@[simp, grind =]
theorem example4CharImmunityOne_self (γ c a₀ : ℝ) :
    example4CharImmunityOne γ c a₀ a₀ = 1 := by simp [example4CharImmunityOne_def]

/-- Characteristic separatrix $w^*(a) = c + e^{\gamma a}(1 - c)$ of Example 4 through `(0, 1)`. -/
noncomputable def example4Separatrix (γ c a : ℝ) : ℝ := c + Real.exp (γ * a) * (1 - c)

/-- Definitional expansion of `example4Separatrix`. -/
theorem example4Separatrix_def (γ c a : ℝ) :
    example4Separatrix γ c a = c + Real.exp (γ * a) * (1 - c) := by rfl

@[simp, grind =]
theorem example4Separatrix_zero (γ c : ℝ) : example4Separatrix γ c 0 = 1 := by
  simp [example4Separatrix_def]

@[simp, grind =]
theorem example4Separatrix_one (γ a : ℝ) : example4Separatrix γ 1 a = 1 := by
  simp [example4Separatrix_def]

@[simp, grind =]
theorem example4CharAgeZero_one (γ c a : ℝ) :
    example4CharAgeZero γ c 1 a = example4Separatrix γ c a := by rfl

@[simp, grind =]
theorem example4CharImmunityOne_zero (γ c a : ℝ) :
    example4CharImmunityOne γ c 0 a = example4Separatrix γ c a := by
  simp [example4CharImmunityOne_def, example4Separatrix_def]

/-- Every age-zero characteristic curve of Example 4 solves $w'(a) = -g(w(a))$. -/
theorem hasDerivAt_example4CharAgeZero (γ c w₀ a : ℝ) :
    HasDerivAt (example4CharAgeZero γ c w₀)
      (-example4Waning γ c (example4CharAgeZero γ c w₀ a)) a := by
  exact hasDerivAt_congr
    ((hasDerivAt_const a c).add ((((hasDerivAt_id a).const_mul γ).exp).const_mul (w₀ - c)))
    (fun a' ↦ by simp [example4CharAgeZero_def, id_eq]; ring)
    (by simp [example4Waning_apply, example4CharAgeZero_def]; ring)

/-- `example4CharAgeZero` is an immunity waning curve for `example4Waning`. -/
theorem isImmunityWaningCurve_example4CharAgeZero (γ c w₀ : ℝ) :
    IsImmunityWaningCurve (example4Waning γ c) (example4CharAgeZero γ c w₀) := by
  exact hasDerivAt_example4CharAgeZero γ c w₀

/-- Every immunity-one characteristic curve of Example 4 solves $w'(a) = -g(w(a))$. -/
theorem hasDerivAt_example4CharImmunityOne (γ c a₀ a : ℝ) :
    HasDerivAt (example4CharImmunityOne γ c a₀)
      (-example4Waning γ c (example4CharImmunityOne γ c a₀ a)) a := by
  exact hasDerivAt_congr
    ((hasDerivAt_const a c).add
      ((((((hasDerivAt_id a).sub_const a₀).const_mul γ)).exp).const_mul (1 - c)))
    (fun a' ↦ by simp [example4CharImmunityOne_def, id_eq]; ring)
    (by simp [example4Waning_apply, example4CharImmunityOne_def]; ring)

/-- `example4CharImmunityOne` is an immunity waning curve for
`example4Waning`. -/
theorem isImmunityWaningCurve_example4CharImmunityOne (γ c a₀ : ℝ) :
    IsImmunityWaningCurve (example4Waning γ c) (example4CharImmunityOne γ c a₀) := by
  exact hasDerivAt_example4CharImmunityOne γ c a₀

/-- Piecewise closed-form disease-free equilibrium $\bar s(a, w)$ of Example 4. -/
noncomputable def example4DFE (γ c μBar a w : ℝ) : ℝ :=
  if w ≤ example4Separatrix γ c a then
    example4Birth (c + Real.exp (-γ * a) * (w - c)) * Real.exp (-(γ + μBar) * a)
  else 0

/-- Definitional expansion of `example4DFE`. -/
theorem example4DFE_def (γ c μBar a w : ℝ) :
    example4DFE γ c μBar a w =
      if w ≤ example4Separatrix γ c a then
        example4Birth (c + Real.exp (-γ * a) * (w - c)) * Real.exp (-(γ + μBar) * a)
      else 0 := by rfl

/-- Evaluation of `example4DFE` below or on the characteristic separatrix. -/
theorem example4DFE_of_le {γ c μBar a w : ℝ} (hw : w ≤ example4Separatrix γ c a) :
    example4DFE γ c μBar a w =
      example4Birth (c + Real.exp (-γ * a) * (w - c)) * Real.exp (-(γ + μBar) * a) := by
  exact ite_eq_left hw

/-- Evaluation of `example4DFE` strictly above the characteristic separatrix. -/
theorem example4DFE_of_gt {γ c μBar a w : ℝ} (hw : example4Separatrix γ c a < w) :
    example4DFE γ c μBar a w = 0 := by exact ite_eq_right (not_le_of_gt hw)

private lemma example4_inner_zero {γ c a w : ℝ} (heq : w = example4Separatrix γ c a) :
    1 - (c + Real.exp (-γ * a) * (w - c)) = 0 := by
  subst heq; rw [example4Separatrix_def]
  have hexp : Real.exp (-γ * a) * (c + Real.exp (γ * a) * (1 - c) - c) = 1 - c := by
    calc
      Real.exp (-γ * a) * (c + Real.exp (γ * a) * (1 - c) - c) =
          (Real.exp (-γ * a) * Real.exp (γ * a)) * (1 - c) := by ring
      _ = 1 - c := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp]; ring

@[simp, grind =]
theorem example4DFE_separatrix (γ c μBar a : ℝ) :
    example4DFE γ c μBar a (example4Separatrix γ c a) = 0 := by
  rw [example4DFE_of_le le_rfl, example4Birth_apply, example4_inner_zero rfl]; ring

/-- Nonnegativity of the Example 4 disease-free equilibrium density. -/
theorem example4DFE_nonneg (γ c μBar a w : ℝ) : 0 ≤ example4DFE γ c μBar a w := by
  rw [example4DFE_def]; split_ifs
  · exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  · exact le_rfl

/-- Joint continuity of `example4DFE` on `ℝ × ℝ`. -/
theorem continuous_uncurry_example4DFE (γ c μBar : ℝ) :
    Continuous (Function.uncurry (example4DFE γ c μBar)) := by
  have hfn : Function.uncurry (example4DFE γ c μBar) =
      fun p : ℝ × ℝ ↦ if p.2 ≤ example4Separatrix γ c p.1 then
        example4Birth (c + Real.exp (-γ * p.1) * (p.2 - c)) * Real.exp (-(γ + μBar) * p.1)
      else 0 := by ext ⟨a, w⟩; rfl
  rw [hfn]
  have hsep : Continuous (fun p : ℝ × ℝ ↦ example4Separatrix γ c p.1) := by
    simp only [example4Separatrix_def]; fun_prop
  have hleft : Continuous (fun p : ℝ × ℝ ↦
      example4Birth (c + Real.exp (-γ * p.1) * (p.2 - c)) * Real.exp (-(γ + μBar) * p.1)) := by
    simp only [example4Birth_apply]; fun_prop
  refine Continuous.if_le hleft continuous_const continuous_snd hsep fun ⟨a, w⟩ hw ↦ ?_
  rw [example4Birth_apply, example4_inner_zero hw]; ring

/-- Integrability of `example4DFE` on every rectangle `[0, aBar] × [0, 1]`. -/
theorem integrableOn_example4DFE (γ c μBar aBar : ℝ) :
    IntegrableOn (Function.uncurry (example4DFE γ c μBar)) (Icc 0 aBar ×ˢ Icc 0 1) volume := by
  exact (continuous_uncurry_example4DFE γ c μBar).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- Closed-form reduction of `example4DFE` when `c = 1` and `w ≤ 1`:
$\bar s(a, w) = (1 - w)^2 e^{-(3\gamma + \bar\mu)a}$. -/
theorem example4DFE_c_eq_one (γ μBar a : ℝ) {w : ℝ} (hw : w ≤ 1) :
    example4DFE γ 1 μBar a w = (1 - w) ^ 2 * Real.exp (-(3 * γ + μBar) * a) := by
  have hw' : w ≤ example4Separatrix γ 1 a := by simpa using hw
  rw [example4DFE_of_le hw', example4Birth_apply]
  have h1 : (1 - (1 + Real.exp (-γ * a) * (w - 1))) ^ 2 =
      (1 - w) ^ 2 * (Real.exp (-γ * a) * Real.exp (-γ * a)) := by ring
  rw [h1, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

private lemma hasDerivAt_example4DFE_age (γ c μBar a w : ℝ) :
    HasDerivAt (fun a' ↦ example4DFE γ c μBar a' w)
      (if w < example4Separatrix γ c a then
        (2 * (1 - (c + Real.exp (-γ * a) * (w - c))) * (γ * Real.exp (-γ * a) * (w - c)) -
          (γ + μBar) * (1 - (c + Real.exp (-γ * a) * (w - c))) ^ 2) * Real.exp (-(γ + μBar) * a)
      else 0) a := by
  have hsep : ContinuousAt (fun a' ↦ example4Separatrix γ c a') a := by
    simp only [example4Separatrix_def]; fun_prop
  have hu : HasDerivAt (fun a' ↦ 1 - (c + Real.exp (-γ * a') * (w - c)))
      (γ * Real.exp (-γ * a) * (w - c)) a :=
    hasDerivAt_congr ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_const a c).add
      ((((hasDerivAt_id a).const_mul (-γ)).exp).const_mul (w - c))))
      (fun a' ↦ by simp [id_eq]; ring) (by simp [id_eq]; ring)
  have hexp : HasDerivAt (fun a' ↦ Real.exp (-(γ + μBar) * a'))
      (Real.exp (-(γ + μBar) * a) * (-(γ + μBar))) a :=
    hasDerivAt_congr (((hasDerivAt_id a).const_mul (-(γ + μBar))).exp)
      (fun a' ↦ by dsimp) (by dsimp; ring)
  have hφ : HasDerivAt
      (fun a' ↦ example4Birth (c + Real.exp (-γ * a') * (w - c)) * Real.exp (-(γ + μBar) * a'))
      ((2 * (1 - (c + Real.exp (-γ * a) * (w - c))) * (γ * Real.exp (-γ * a) * (w - c)) -
        (γ + μBar) * (1 - (c + Real.exp (-γ * a) * (w - c))) ^ 2) * Real.exp (-(γ + μBar) * a))
      a :=
    hasDerivAt_congr ((hu.pow 2).mul hexp)
      (fun a' ↦ by dsimp [example4Birth]) (by dsimp [example4Birth]; ring)
  refine hasDerivAt_if_le_zero continuousAt_const hsep hφ (fun heq ↦ ?_) (fun heq ↦ ?_)
  · rw [example4Birth_apply, example4_inner_zero heq]; ring
  · rw [example4_inner_zero heq]; ring

private lemma hasDerivAt_example4_flux_immunity (γ c μBar a w : ℝ) :
    HasDerivAt (fun w' ↦ example4Waning γ c w' * example4DFE γ c μBar a w')
      (if w < example4Separatrix γ c a then
        (-γ * (1 - (c + Real.exp (-γ * a) * (w - c))) ^ 2 -
          2 * γ * (c - w) * (1 - (c + Real.exp (-γ * a) * (w - c))) * Real.exp (-γ * a)) *
          Real.exp (-(γ + μBar) * a)
      else 0) w := by
  have hfn : (fun w' ↦ example4Waning γ c w' * example4DFE γ c μBar a w') =
      fun w' ↦ if w' ≤ example4Separatrix γ c a then
        γ * (c - w') * example4Birth (c + Real.exp (-γ * a) * (w' - c)) *
          Real.exp (-(γ + μBar) * a)
      else 0 := by ext w'; simp only [example4Waning_apply, example4DFE_def]; split_ifs <;> ring
  rw [hfn]
  have hg : HasDerivAt (fun w' ↦ γ * (c - w')) (-γ) w :=
    hasDerivAt_congr (((hasDerivAt_const w c).sub (hasDerivAt_id w)).const_mul γ)
      (fun w' ↦ by dsimp) (by ring)
  have hu : HasDerivAt (fun w' ↦ 1 - (c + Real.exp (-γ * a) * (w' - c)))
      (-Real.exp (-γ * a)) w :=
    hasDerivAt_congr ((hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_const w c).add
      (((hasDerivAt_id w).sub_const c).const_mul (Real.exp (-γ * a)))))
      (fun w' ↦ by dsimp) (by ring)
  have hφ : HasDerivAt
      (fun w' ↦ γ * (c - w') * example4Birth (c + Real.exp (-γ * a) * (w' - c)) *
        Real.exp (-(γ + μBar) * a))
      ((-γ * (1 - (c + Real.exp (-γ * a) * (w - c))) ^ 2 -
        2 * γ * (c - w) * (1 - (c + Real.exp (-γ * a) * (w - c))) * Real.exp (-γ * a)) *
        Real.exp (-(γ + μBar) * a)) w :=
    hasDerivAt_congr ((hg.mul (hu.pow 2)).const_mul (Real.exp (-(γ + μBar) * a)))
      (fun w' ↦ by dsimp [example4Birth]; ring) (by dsimp [example4Birth]; ring)
  refine hasDerivAt_if_le_zero continuousAt_id continuousAt_const hφ (fun heq ↦ ?_) (fun heq ↦ ?_)
  · rw [example4Birth_apply, example4_inner_zero heq]; ring
  · rw [example4_inner_zero heq]; ring

/-- Full verification that `example4DFE` solves `IsDiseaseFreeEquilibrium` for
every `0 ≤ γ`, `1 ≤ c`, `μBar`, and `aBar`, including differentiability across the characteristic
separatrix $w = w^*(a)$. -/
theorem isDiseaseFreeEquilibrium_example4DFE (aBar : ℝ) {γ c : ℝ} (μBar : ℝ)
    (hγ : 0 ≤ γ) (hc : 1 ≤ c) :
    IsDiseaseFreeEquilibrium aBar (example4Waning γ c) (fun _ ↦ μBar)
      example4Birth (example4DFE γ c μBar) := by
  refine ⟨fun a _ w _ ↦ ?_, fun a ha ↦ ?_, fun w hw ↦ ?_⟩
  · have hda := hasDerivAt_example4DFE_age γ c μBar a w
    have hdw := hasDerivAt_example4_flux_immunity γ c μBar a w
    refine ⟨hda.differentiableAt, hdw.differentiableAt, ?_⟩
    rw [hda.deriv, hdw.deriv]
    by_cases hlt : w < example4Separatrix γ c a
    · rw [ite_eq_left hlt, ite_eq_left hlt, example4DFE_of_le hlt.le, example4Birth_apply]; ring
    · rw [ite_eq_right hlt, ite_eq_right hlt, sub_zero]
      rcases (not_lt.mp hlt).eq_or_lt with heq | hgt
      · rw [← heq, example4DFE_separatrix, mul_zero]
      · rw [example4DFE_of_gt hgt, mul_zero]
  · have hsep_le : example4Separatrix γ c a ≤ 1 := by
      rw [example4Separatrix_def]
      have hexp : 1 ≤ Real.exp (γ * a) := Real.one_le_exp (mul_nonneg hγ ha.1)
      have hmul : Real.exp (γ * a) * (1 - c) ≤ 1 * (1 - c) :=
        mul_le_mul_of_nonpos_right hexp (sub_nonpos.mpr hc)
      linarith
    rcases eq_or_lt_of_le hsep_le with heq | hlt
    · rw [← heq, example4DFE_separatrix, mul_zero]
    · rw [example4DFE_of_gt hlt, mul_zero]
  · have hw' : w ≤ example4Separatrix γ c 0 := by simpa using hw.2
    rw [example4DFE_of_le hw']; simp

end Example4

/-! ### 4. Second Explicit DFE Family (`example5DFE`) and Regularity Analysis -/

section Example5

/-- Singular age-dependent mortality rate $\mu(a) = 1 / (\bar a - a)^2$ of Example 5. -/
noncomputable def example5Mortality (aBar a : ℝ) : ℝ := 1 / (aBar - a) ^ 2

/-- Definitional expansion of `example5Mortality`. -/
theorem example5Mortality_def (aBar : ℝ) :
    example5Mortality aBar = fun a ↦ 1 / (aBar - a) ^ 2 := by rfl

@[simp, grind =]
theorem example5Mortality_apply (aBar a : ℝ) :
    example5Mortality aBar a = 1 / (aBar - a) ^ 2 := by rfl

/-- Characteristic curve $w(a) = e^{-a} w_0$ of Example 5 starting at `(0, w₀)`. -/
noncomputable def example5CharAgeZero (w₀ a : ℝ) : ℝ := Real.exp (-a) * w₀

/-- Definitional expansion of `example5CharAgeZero`. -/
theorem example5CharAgeZero_def (w₀ a : ℝ) :
    example5CharAgeZero w₀ a = Real.exp (-a) * w₀ := by rfl

@[simp, grind =]
theorem example5CharAgeZero_zero (w₀ : ℝ) : example5CharAgeZero w₀ 0 = w₀ := by
  simp [example5CharAgeZero_def]

/-- Characteristic curve $w(a) = e^{-(a - a_0)}$ of Example 5 starting at `(a₀, 1)`. -/
noncomputable def example5CharImmunityOne (a₀ a : ℝ) : ℝ := Real.exp (-(a - a₀))

/-- Definitional expansion of `example5CharImmunityOne`. -/
theorem example5CharImmunityOne_def (a₀ a : ℝ) :
    example5CharImmunityOne a₀ a = Real.exp (-(a - a₀)) := by rfl

@[simp, grind =]
theorem example5CharImmunityOne_self (a₀ : ℝ) : example5CharImmunityOne a₀ a₀ = 1 := by
  simp [example5CharImmunityOne_def]

/-- Characteristic separatrix $w^*(a) = e^{-a}$ of Example 5 through `(0, 1)`. -/
noncomputable def example5Separatrix (a : ℝ) : ℝ := Real.exp (-a)

/-- Definitional expansion of `example5Separatrix`. -/
theorem example5Separatrix_def (a : ℝ) : example5Separatrix a = Real.exp (-a) := by rfl

@[simp, grind =]
theorem example5Separatrix_zero : example5Separatrix 0 = 1 := by simp [example5Separatrix_def]

@[simp, grind =]
theorem example5CharAgeZero_one (a : ℝ) : example5CharAgeZero 1 a = example5Separatrix a := by
  simp [example5CharAgeZero_def, example5Separatrix_def]

@[simp, grind =]
theorem example5CharImmunityOne_zero (a : ℝ) :
    example5CharImmunityOne 0 a = example5Separatrix a := by
  simp [example5CharImmunityOne_def, example5Separatrix_def]

/-- Every age-zero characteristic curve of Example 5 solves $w'(a) = -w(a)$. -/
theorem hasDerivAt_example5CharAgeZero (w₀ a : ℝ) :
    HasDerivAt (example5CharAgeZero w₀) (-example5CharAgeZero w₀ a) a := by
  exact hasDerivAt_congr ((((hasDerivAt_id a).neg).exp).const_mul w₀)
    (fun a' ↦ by simp [example5CharAgeZero_def, id_eq]; ring)
    (by simp [example5CharAgeZero_def]; ring)

/-- `example5CharAgeZero` is an immunity waning curve for `id`. -/
theorem isImmunityWaningCurve_example5CharAgeZero (w₀ : ℝ) :
    IsImmunityWaningCurve id (example5CharAgeZero w₀) := by
  exact hasDerivAt_example5CharAgeZero w₀

/-- Every immunity-one characteristic curve of Example 5 solves $w'(a) = -w(a)$. -/
theorem hasDerivAt_example5CharImmunityOne (a₀ a : ℝ) :
    HasDerivAt (example5CharImmunityOne a₀) (-example5CharImmunityOne a₀ a) a := by
  exact hasDerivAt_congr ((((hasDerivAt_id a).sub_const a₀).neg).exp)
    (fun a' ↦ by simp [example5CharImmunityOne_def, id_eq])
    (by simp [example5CharImmunityOne_def])

/-- `example5CharImmunityOne` is an immunity waning curve for `id`. -/
theorem isImmunityWaningCurve_example5CharImmunityOne (a₀ : ℝ) :
    IsImmunityWaningCurve id (example5CharImmunityOne a₀) := by
  exact hasDerivAt_example5CharImmunityOne a₀

/-- Piecewise closed-form disease-free equilibrium $\bar s(a, w)$ of Example 5, extended by `0` at
and beyond the terminal age `aBar` where $e^{-1/(\bar a - a)} \to 0$. -/
noncomputable def example5DFE (aBar a w : ℝ) : ℝ :=
  if a < aBar ∧ w ≤ Real.exp (-a) then
    (1 - w * Real.exp a) ^ 2 * Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))
  else 0

/-- Definitional expansion of `example5DFE`. -/
theorem example5DFE_def (aBar a w : ℝ) :
    example5DFE aBar a w =
      if a < aBar ∧ w ≤ Real.exp (-a) then
        (1 - w * Real.exp a) ^ 2 * Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))
      else 0 := by rfl

/-- Evaluation of `example5DFE` in its active region `a < aBar` and `w ≤ exp(-a)`. -/
theorem example5DFE_of_lt_of_le {aBar a w : ℝ} (ha : a < aBar) (hw : w ≤ Real.exp (-a)) :
    example5DFE aBar a w =
      (1 - w * Real.exp a) ^ 2 * Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a)) := by
  exact ite_eq_left ⟨ha, hw⟩

/-- Evaluation of `example5DFE` for `aBar ≤ a`. -/
theorem example5DFE_of_le_aBar {aBar a w : ℝ} (ha : aBar ≤ a) : example5DFE aBar a w = 0 := by
  exact ite_eq_right fun h ↦ not_lt_of_ge ha h.1

/-- Evaluation of `example5DFE` strictly above `exp(-a)`. -/
theorem example5DFE_of_gt_separatrix {aBar a w : ℝ} (hw : Real.exp (-a) < w) :
    example5DFE aBar a w = 0 := by exact ite_eq_right fun h ↦ not_le_of_gt hw h.2

@[simp, grind =]
theorem example5DFE_aBar (aBar w : ℝ) : example5DFE aBar aBar w = 0 := by
  exact example5DFE_of_le_aBar le_rfl

private lemma example5_inner_zero {a w : ℝ} (heq : w = Real.exp (-a)) :
    1 - w * Real.exp a = 0 := by
  subst heq; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self]

@[simp, grind =]
theorem example5DFE_separatrix (aBar a : ℝ) : example5DFE aBar a (Real.exp (-a)) = 0 := by
  rw [example5DFE_def]; split_ifs
  · rw [example5_inner_zero rfl]; ring
  · rfl

/-- Nonnegativity of `example5DFE` everywhere. -/
theorem example5DFE_nonneg (aBar a w : ℝ) : 0 ≤ example5DFE aBar a w := by
  rw [example5DFE_def]; split_ifs <;> [positivity; exact le_rfl]

private lemma sq_one_sub_mul_exp_le_one {a w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ Real.exp (-a)) :
    (1 - w * Real.exp a) ^ 2 ≤ 1 := by
  have h1 : 0 ≤ w * Real.exp a := mul_nonneg hw0 (Real.exp_nonneg a)
  have h2 : w * Real.exp a ≤ 1 := by
    calc
      w * Real.exp a ≤ Real.exp (-a) * Real.exp a :=
        mul_le_mul_of_nonneg_right hw (Real.exp_nonneg a)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- Uniform upper bound $\bar s(a, w) \le e^{\bar a} e^{1/\bar a}$ on `[0, aBar] × [0, 1]` for
`0 < aBar`. -/
theorem example5DFE_le_bound {aBar a w : ℝ} (haBar : 0 < aBar)
    (hp : (a, w) ∈ Icc 0 aBar ×ˢ Icc 0 1) :
    example5DFE aBar a w ≤ Real.exp aBar * Real.exp (1 / aBar) := by
  rw [example5DFE_def]
  split_ifs with h
  · have hsq : (1 - w * Real.exp a) ^ 2 ≤ 1 := sq_one_sub_mul_exp_le_one hp.2.1 h.2
    have hexp_a : Real.exp a ≤ Real.exp aBar := Real.exp_le_exp.mpr hp.1.2
    have hexp_neg : Real.exp (-1 / (aBar - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr h.1).le)
    have hprod1 : (1 - w * Real.exp a) ^ 2 * Real.exp a ≤ Real.exp aBar :=
      (mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg a)).trans (by simpa using hexp_a)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hprod1 (Real.exp_nonneg _)) hexp_neg
      (Real.exp_nonneg _) (by positivity)).trans_eq (mul_one _)
  · exact mul_nonneg (zero_le_one.trans (Real.one_lt_exp_iff.mpr haBar).le)
      (zero_le_one.trans (Real.one_lt_exp_iff.mpr (one_div_pos.mpr haBar)).le)

private lemma tendsto_exp_neg_inv_sub_left (aBar : ℝ) :
    Tendsto (fun a ↦ Real.exp (-1 / (aBar - a))) (𝓝[<] aBar) (𝓝 0) := by
  have hsub : Tendsto (fun a ↦ aBar - a) (𝓝[<] aBar) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h0 : Tendsto (fun a ↦ aBar - a) (𝓝 aBar) (𝓝 (aBar - aBar)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using h0.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with a (ha : a < aBar) using sub_pos.mpr ha⟩
  have heq : (fun a ↦ Real.exp (-1 / (aBar - a))) = fun a ↦ Real.exp (-(aBar - a)⁻¹) := by
    ext a; congr 1; ring
  rw [heq]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_inv_nhdsGT_zero.comp hsub))

/-- Continuity of `example5DFE` on `[0, aBar] × [0, 1]`, using $\exp(-1/(\bar a - a))
\to 0$ as $a \to \bar a^-$. -/
theorem continuousOn_uncurry_example5DFE (aBar : ℝ) :
    ContinuousOn (Function.uncurry (example5DFE aBar)) (Icc 0 aBar ×ˢ Icc 0 1) := by
  intro ⟨a₀, w₀⟩ hp₀
  rcases lt_or_eq_of_le hp₀.1.2 with ha_lt | rfl
  · refine ContinuousAt.continuousWithinAt ?_
    let g : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ Real.exp (-p.1) then
      (1 - p.2 * Real.exp p.1) ^ 2 * Real.exp p.1 * Real.exp (1 / aBar) *
        Real.exp (-1 / (aBar - p.1)) else 0
    have hopen : IsOpen {p : ℝ × ℝ | p.1 < aBar} := isOpen_lt continuous_fst continuous_const
    have heq_nhds : Function.uncurry (example5DFE aBar) =ᶠ[𝓝 (a₀, w₀)] g := by
      filter_upwards [hopen.mem_nhds ha_lt] with ⟨a, w⟩ (ha : a < aBar)
      simp [Function.uncurry, example5DFE_def, g, ha]
    have hg_cont : ContinuousOn g {p : ℝ × ℝ | p.1 < aBar} := by
      refine ContinuousOn.if ?_ ?_ continuousOn_const
      · rintro ⟨a, w⟩ ⟨_, hfr⟩
        have hw_eq : w = Real.exp (-a) :=
          frontier_le_subset_eq continuous_snd (Real.continuous_exp.comp continuous_fst.neg) hfr
        rw [example5_inner_zero hw_eq]; ring
      · have hcl : IsClosed {p : ℝ × ℝ | p.2 ≤ Real.exp (-p.1)} :=
          isClosed_le continuous_snd (Real.continuous_exp.comp continuous_fst.neg)
        rw [hcl.closure_eq]
        refine (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const)
          ?_).mono inter_subset_left
        · fun_prop
        · fun_prop
        · have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ -1 / (aBar - p.1)) {p | p.1 < aBar} :=
            continuousOn_const.div (continuousOn_const.sub continuous_fst.continuousOn)
              fun p (hp : p.1 < aBar) ↦ sub_ne_zero.mpr hp.ne'
          exact Real.continuous_exp.comp_continuousOn' hdiv
    exact (hg_cont.continuousAt (hopen.mem_nhds ha_lt)).congr heq_nhds.symm
  · rw [ContinuousWithinAt, Function.uncurry, example5DFE_aBar]
    let k : ℝ → ℝ := fun a ↦
      if a < a₀ then Real.exp a₀ * Real.exp (1 / a₀) * Real.exp (-1 / (a₀ - a)) else 0
    have hk0 : k a₀ = 0 := by simp [k]
    have hk_cont : ContinuousAt k a₀ := by
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, hk0]
        have hlim : Tendsto (fun a ↦ Real.exp a₀ * Real.exp (1 / a₀) * Real.exp (-1 / (a₀ - a)))
            (𝓝[<] a₀) (𝓝 0) := by
          simpa using (tendsto_exp_neg_inv_sub_left a₀).const_mul
            (Real.exp a₀ * Real.exp (1 / a₀))
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a (ha : a < a₀) using (ite_eq_left ha).symm
      · rw [ContinuousWithinAt, hk0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a (ha : a₀ ≤ a)
        simp [k, not_lt_of_ge ha]
    have hk_prod : Tendsto (fun p : ℝ × ℝ ↦ k p.1)
        (𝓝[Icc 0 a₀ ×ˢ Icc 0 1] (a₀, w₀)) (𝓝 0) := by
      have h1 : Tendsto (fun p : ℝ × ℝ ↦ k p.1) (𝓝 (a₀, w₀)) (𝓝 (k a₀)) :=
        hk_cont.tendsto.comp continuous_fst.continuousAt.tendsto
      rw [hk0] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk_prod ?_ ?_
    · filter_upwards with ⟨a, w⟩ using example5DFE_nonneg a₀ a w
    · filter_upwards [self_mem_nhdsWithin] with ⟨a, w⟩ hp
      dsimp only [Function.uncurry, k]
      rw [example5DFE_def]
      split_ifs with h1 h2
      · have hsq : (1 - w * Real.exp a) ^ 2 ≤ 1 := sq_one_sub_mul_exp_le_one hp.2.1 h1.2
        have hprod1 : (1 - w * Real.exp a) ^ 2 * Real.exp a ≤ Real.exp a₀ :=
          (mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg a)).trans
            (by simpa using Real.exp_le_exp.mpr hp.1.2)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hprod1 (Real.exp_nonneg _)) (Real.exp_nonneg _)
      · exact absurd h1.1 h2
      · positivity
      · exact le_rfl

/-- Integrability of `example5DFE` in $L^1([0, \bar a] \times [0, 1])$. -/
theorem integrableOn_example5DFE (aBar : ℝ) :
    IntegrableOn (Function.uncurry (example5DFE aBar)) (Icc 0 aBar ×ˢ Icc 0 1) volume := by
  exact (continuousOn_uncurry_example5DFE aBar).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

private lemma hasDerivAt_example5DFE_age {aBar a : ℝ} (w : ℝ) (ha : a < aBar) :
    HasDerivAt (fun a' ↦ example5DFE aBar a' w)
      (if w < Real.exp (-a) then
        (-2 * (1 - w * Real.exp a) * w * Real.exp a +
          (1 - w * Real.exp a) ^ 2 * (1 - example5Mortality aBar a)) *
          Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))
      else 0) a := by
  have hne : aBar - a ≠ 0 := sub_ne_zero.mpr ha.ne'
  let φ : ℝ → ℝ := fun a' ↦
    (1 - w * Real.exp a') ^ 2 * Real.exp a' * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a'))
  have heq_nhds : (fun a' ↦ example5DFE aBar a' w) =ᶠ[𝓝 a]
      fun a' ↦ if w ≤ Real.exp (-a') then φ a' else 0 := by
    filter_upwards [Iio_mem_nhds ha] with a' (ha' : a' < aBar)
    simp [example5DFE_def, φ, ha']
  have hsep : ContinuousAt (fun a' ↦ Real.exp (-a')) a := by fun_prop
  have hu : HasDerivAt (fun a' ↦ 1 - w * Real.exp a') (-w * Real.exp a) a :=
    hasDerivAt_congr ((hasDerivAt_const a (1 : ℝ)).sub ((Real.hasDerivAt_exp a).const_mul w))
      (fun _ ↦ rfl) (by ring)
  have hsub : HasDerivAt (fun a' ↦ aBar - a') (-1) a :=
    hasDerivAt_congr ((hasDerivAt_const a aBar).sub (hasDerivAt_id a))
      (fun a' ↦ by simp [id_eq]) (by ring)
  have hinv : HasDerivAt (fun a' ↦ -1 / (aBar - a')) (-example5Mortality aBar a) a :=
    hasDerivAt_congr (hsub.inv hne).neg (fun a' ↦ by simp; ring)
      (by simp [example5Mortality_apply])
  have hφ : HasDerivAt φ
      ((-2 * (1 - w * Real.exp a) * w * Real.exp a +
        (1 - w * Real.exp a) ^ 2 * (1 - example5Mortality aBar a)) *
        Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))) a :=
    hasDerivAt_congr ((((hu.pow 2).mul (Real.hasDerivAt_exp a)).const_mul
      (Real.exp (1 / aBar))).mul hinv.exp)
      (fun a' ↦ by simp [φ]; ring) (by simp; ring)
  refine (hasDerivAt_if_le_zero continuousAt_const hsep hφ
    (fun heq ↦ ?_) (fun heq ↦ ?_)).congr_of_eventuallyEq heq_nhds
  · dsimp only [φ]; rw [example5_inner_zero heq]; ring
  · rw [example5_inner_zero heq]; ring

private lemma hasDerivAt_example5_flux_immunity {aBar a : ℝ} (w : ℝ) (ha : a < aBar) :
    HasDerivAt (fun w' ↦ id w' * example5DFE aBar a w')
      (if w < Real.exp (-a) then
        ((1 - w * Real.exp a) ^ 2 - 2 * w * Real.exp a * (1 - w * Real.exp a)) *
          Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))
      else 0) w := by
  let C : ℝ := Real.exp a * (Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a)))
  have hfn : (fun w' ↦ id w' * example5DFE aBar a w') =
      fun w' ↦ if w' ≤ Real.exp (-a) then w' * (1 - w' * Real.exp a) ^ 2 * C else 0 := by
    ext w'; simp only [id_eq, example5DFE_def, ha, true_and, C]; split_ifs <;> ring
  rw [hfn]
  have hu : HasDerivAt (fun w' ↦ 1 - w' * Real.exp a) (-Real.exp a) w :=
    hasDerivAt_congr ((hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_id w).const_mul (Real.exp a)))
      (fun w' ↦ by dsimp; ring) (by ring)
  have hφ : HasDerivAt (fun w' ↦ w' * (1 - w' * Real.exp a) ^ 2 * C)
      (((1 - w * Real.exp a) ^ 2 - 2 * w * Real.exp a * (1 - w * Real.exp a)) *
        Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))) w :=
    hasDerivAt_congr (((hasDerivAt_id w).mul (hu.pow 2)).const_mul C)
      (fun w' ↦ by simp [id_eq]; ring) (by simp [id_eq, C]; ring)
  refine hasDerivAt_if_le_zero continuousAt_id continuousAt_const hφ
    (fun heq ↦ ?_) (fun heq ↦ ?_)
  · rw [example5_inner_zero heq]; ring
  · rw [example5_inner_zero heq]; ring

/-- On every compact sub-horizon `[0, a₁]` with `0 < aBar` and `a₁ < aBar`, `example5DFE`
solves `IsDiseaseFreeEquilibrium` for `g = id`, `μ = example5Mortality aBar`, and
`birthRate = example4Birth`. -/
theorem isDiseaseFreeEquilibrium_example5DFE_of_lt {aBar a₁ : ℝ}
    (haBar : 0 < aBar) (ha₁ : a₁ < aBar) :
    IsDiseaseFreeEquilibrium a₁ id (example5Mortality aBar)
      example4Birth (example5DFE aBar) := by
  refine ⟨fun a ha w _ ↦ ?_, fun a ha ↦ ?_, fun w hw ↦ ?_⟩
  · have ha_lt : a < aBar := lt_of_le_of_lt ha.2 ha₁
    have hda := hasDerivAt_example5DFE_age w ha_lt
    have hdw := hasDerivAt_example5_flux_immunity w ha_lt
    refine ⟨hda.differentiableAt, hdw.differentiableAt, ?_⟩
    rw [hda.deriv, hdw.deriv]
    by_cases hlt : w < Real.exp (-a)
    · rw [ite_eq_left hlt, ite_eq_left hlt, example5DFE_of_lt_of_le ha_lt hlt.le]; ring
    · rw [ite_eq_right hlt, ite_eq_right hlt, sub_zero]
      rcases (not_lt.mp hlt).eq_or_lt with heq | hgt
      · rw [← heq, example5DFE_separatrix, mul_zero]
      · rw [example5DFE_of_gt_separatrix hgt, mul_zero]
  · rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · have h0 := example5DFE_separatrix aBar 0
      simp only [neg_zero, Real.exp_zero] at h0
      simp [h0]
    · rw [example5DFE_of_gt_separatrix (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)),
        mul_zero]
  · have hw_le : w ≤ Real.exp (-0) := by simpa using hw.2
    rw [example5DFE_of_lt_of_le haBar hw_le]
    have hexp_cancel : Real.exp (1 / aBar) * Real.exp (-1 / (aBar - 0)) = 1 := by
      rw [sub_zero, ← Real.exp_add]
      have hsum : 1 / aBar + -1 / aBar = 0 := by ring
      rw [hsum, Real.exp_zero]
    rw [Real.exp_zero, mul_one, mul_one, mul_assoc, hexp_cancel, mul_one, example4Birth_apply]

/-- Strictly below `w = exp(-a)` for `a < aBar`, the second partial derivative of
`example5DFE` with respect to `w` equals $2 e^{3a} e^{1/\bar a} e^{-1/(\bar a - a)}$. -/
theorem deriv_deriv_example5DFE_of_lt {aBar a w : ℝ} (ha : a < aBar)
    (hw : w < Real.exp (-a)) :
    deriv (deriv (example5DFE aBar a)) w =
      2 * Real.exp (3 * a) * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a)) := by
  let K : ℝ := Real.exp a * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))
  have h1_ev : deriv (example5DFE aBar a) =ᶠ[𝓝 w]
      fun z ↦ -2 * Real.exp a * (1 - z * Real.exp a) * K := by
    filter_upwards [Iio_mem_nhds hw] with z (hz : z < Real.exp (-a))
    have h0_ev : example5DFE aBar a =ᶠ[𝓝 z] fun u ↦ (1 - u * Real.exp a) ^ 2 * K := by
      filter_upwards [Iio_mem_nhds hz] with u (hu : u < Real.exp (-a))
      simp [example5DFE_of_lt_of_le ha hu.le, K, mul_assoc]
    have hu : HasDerivAt (fun u ↦ 1 - u * Real.exp a) (-Real.exp a) z :=
      hasDerivAt_congr ((hasDerivAt_const z (1 : ℝ)).sub
        ((hasDerivAt_id z).const_mul (Real.exp a)))
        (fun u ↦ by dsimp; ring) (by ring)
    have hderiv_z : HasDerivAt (fun u ↦ (1 - u * Real.exp a) ^ 2 * K)
        (-2 * Real.exp a * (1 - z * Real.exp a) * K) z :=
      hasDerivAt_congr ((hu.pow 2).const_mul K) (fun u ↦ by dsimp; ring) (by dsimp; ring)
    exact (hderiv_z.congr_of_eventuallyEq h0_ev).deriv
  have hu_w : HasDerivAt (fun z ↦ 1 - z * Real.exp a) (-Real.exp a) w :=
    hasDerivAt_congr ((hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_id w).const_mul (Real.exp a)))
      (fun z ↦ by dsimp; ring) (by ring)
  have h2 : HasDerivAt (fun z ↦ -2 * Real.exp a * (1 - z * Real.exp a) * K)
      (2 * Real.exp a * Real.exp a * K) w :=
    hasDerivAt_congr ((hu_w.const_mul (-2 * Real.exp a)).const_mul K)
      (fun z ↦ by simp; ring) (by simp; ring)
  rw [(h2.congr_of_eventuallyEq h1_ev).deriv]
  have hexp3 : Real.exp a * Real.exp a * Real.exp a = Real.exp (3 * a) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    2 * Real.exp a * Real.exp a * K =
        2 * (Real.exp a * Real.exp a * Real.exp a) * Real.exp (1 / aBar) *
          Real.exp (-1 / (aBar - a)) := by simp only [K]; ring
    _ = 2 * Real.exp (3 * a) * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a)) := by rw [hexp3]

/-- Strictly above `w = exp(-a)`, the second partial derivative of `example5DFE` with
respect to `w` vanishes. -/
theorem deriv_deriv_example5DFE_of_gt (aBar : ℝ) {a w : ℝ} (hw : Real.exp (-a) < w) :
    deriv (deriv (example5DFE aBar a)) w = 0 := by
  have h1_ev : deriv (example5DFE aBar a) =ᶠ[𝓝 w] 0 := by
    filter_upwards [Ioi_mem_nhds hw] with z (hz : Real.exp (-a) < z)
    have h0_ev : example5DFE aBar a =ᶠ[𝓝 z] 0 := by
      filter_upwards [Ioi_mem_nhds hz] with u (hu : Real.exp (-a) < u)
      exact example5DFE_of_gt_separatrix hu
    exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h0_ev).deriv
  exact ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq h1_ev).deriv

/-- For every interior age `0 < a < aBar`, the slice `w ↦ example5DFE aBar a w` fails to be `C²` on
`[0, 1]` because its second derivative jumps across `w = exp(-a) ∈ (0, 1)`. -/
theorem not_contDiffOn_two_example5DFE {aBar a : ℝ} (ha0 : 0 < a) (ha : a < aBar) :
    ¬ ContDiffOn ℝ 2 (example5DFE aBar a) (Icc 0 1) := by
  intro hC2
  let wStar : ℝ := Real.exp (-a)
  have hC2_at : ContDiffAt ℝ 2 (example5DFE aBar a) wStar :=
    hC2.contDiffAt (Icc_mem_nhds (Real.exp_pos (-a))
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0)))
  have hcont_d2 : ContinuousAt (deriv (deriv (example5DFE aBar a))) wStar :=
    ((hC2_at.derivWithin (m := (1 : ℕ)) (by norm_num)).derivWithin
      (m := (0 : ℕ)) (by norm_num)).continuousAt
  let L : ℝ := 2 * Real.exp (3 * a) * Real.exp (1 / aBar) * Real.exp (-1 / (aBar - a))
  have hlim_below : Tendsto (deriv (deriv (example5DFE aBar a))) (𝓝[<] wStar) (𝓝 L) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w < wStar)
    exact (deriv_deriv_example5DFE_of_lt ha hw).symm
  have hlim_above : Tendsto (deriv (deriv (example5DFE aBar a))) (𝓝[>] wStar) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : wStar < w)
    exact (deriv_deriv_example5DFE_of_gt aBar hw).symm
  have hL_eq : deriv (deriv (example5DFE aBar a)) wStar = L :=
    tendsto_nhds_unique (hcont_d2.tendsto.mono_left nhdsWithin_le_nhds) hlim_below
  have h0_eq : deriv (deriv (example5DFE aBar a)) wStar = 0 :=
    tendsto_nhds_unique (hcont_d2.tendsto.mono_left nhdsWithin_le_nhds) hlim_above
  have hL_pos : 0 < L := by positivity
  linarith

/-- Concrete verification at Example 7's parameter `aBar = 2` and interior age `a = 1` that
`w = exp(-1) ∈ (0, 1)` and that approaching `w = exp(-1)` **from above** yields second derivative
limit `0` (not `2 * exp 3 * exp (1 / 2) * exp (-1)`), whereas approaching **from below** yields the
strictly positive limit `2 * exp 3 * exp (1 / 2) * exp (-1)`, precluding `C²` smoothness on
`[0, 1]`. -/
theorem erratum_example7_second_deriv_above_vs_below :
    Real.exp (-1) ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (deriv (deriv (example5DFE 2 1))) (𝓝[>] (Real.exp (-1))) (𝓝 0) ∧
      ¬ Tendsto (deriv (deriv (example5DFE 2 1))) (𝓝[>] (Real.exp (-1)))
        (𝓝 (2 * Real.exp (3 * 1) * Real.exp (1 / 2) * Real.exp (-1 / (2 - 1)))) ∧
      Tendsto (deriv (deriv (example5DFE 2 1))) (𝓝[<] (Real.exp (-1)))
        (𝓝 (2 * Real.exp 3 * Real.exp (1 / 2) * Real.exp (-1))) ∧
      0 < 2 * Real.exp 3 * Real.exp (1 / 2) * Real.exp (-1) ∧
      ¬ ContDiffOn ℝ 2 (example5DFE 2 1) (Icc 0 1) := by
  have hw_mem : Real.exp (-1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have habove : Tendsto (deriv (deriv (example5DFE 2 1))) (𝓝[>] (Real.exp (-1))) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : Real.exp (-1) < w)
    exact (deriv_deriv_example5DFE_of_gt 2 hw).symm
  have hbelow : Tendsto (deriv (deriv (example5DFE 2 1))) (𝓝[<] (Real.exp (-1)))
      (𝓝 (2 * Real.exp 3 * Real.exp (1 / 2) * Real.exp (-1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w < Real.exp (-1))
    have h := deriv_deriv_example5DFE_of_lt (aBar := 2) (a := 1) (by norm_num) hw
    norm_num at h ⊢; exact h.symm
  have hpos : 0 < 2 * Real.exp 3 * Real.exp (1 / 2) * Real.exp (-1) := by positivity
  have hnot_above : ¬ Tendsto (deriv (deriv (example5DFE 2 1))) (𝓝[>] (Real.exp (-1)))
      (𝓝 (2 * Real.exp (3 * 1) * Real.exp (1 / 2) * Real.exp (-1 / (2 - 1)))) := by
    intro hbad
    have heq := tendsto_nhds_unique habove hbad
    norm_num at heq
  exact ⟨hw_mem, habove, hnot_above, hbelow, hpos,
    not_contDiffOn_two_example5DFE (by norm_num) (by norm_num)⟩

end Example5

/-! ### 5. Linearization Around the Disease-Free Equilibrium -/

section Linearization

/-- Linearized boundary-value problem governing the susceptible perturbation
`u(t, a, w) = s(t, a, w) - sBar(a, w)` around `sBar` given infective perturbation `v(t, a, w)`. -/
def IsLinearizedSusceptibleSolution (aBar γ : ℝ) (g μ α β ν : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
    DifferentiableAt ℝ (fun t' ↦ u t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ u t a' w) a ∧
      DifferentiableAt ℝ (fun w' ↦ g w' * u t a w') w ∧
      deriv (fun t' ↦ u t' a w) t + deriv (fun a' ↦ u t a' w) a -
          deriv (fun w' ↦ g w' * u t a w') w =
        -μ a * u t a w -
          (forceOfInfection aBar β ν v t w + forceOfBoosting aBar α ν v t w) * sBar a w) ∧
    (∀ t, ∀ a ∈ Icc 0 aBar,
      IntervalIntegrable (fun w ↦ v t a w) volume 0 1 ∧
        IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν v t w * sBar a w) volume 0 1 ∧
        g 1 * u t a 1 = γ * (∫ w in (0 : ℝ)..1, v t a w) +
          ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν v t w * sBar a w) ∧
    (∀ t, ∀ w ∈ Icc 0 1, u t 0 w = 0)

/-- Definitional expansion of `IsLinearizedSusceptibleSolution`. -/
theorem isLinearizedSusceptibleSolution_def (aBar γ : ℝ) (g μ α β ν : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    IsLinearizedSusceptibleSolution aBar γ g μ α β ν sBar u v =
      ((∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
        DifferentiableAt ℝ (fun t' ↦ u t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ u t a' w) a ∧
          DifferentiableAt ℝ (fun w' ↦ g w' * u t a w') w ∧
          deriv (fun t' ↦ u t' a w) t + deriv (fun a' ↦ u t a' w) a -
              deriv (fun w' ↦ g w' * u t a w') w =
            -μ a * u t a w -
              (forceOfInfection aBar β ν v t w + forceOfBoosting aBar α ν v t w) * sBar a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar,
          IntervalIntegrable (fun w ↦ v t a w) volume 0 1 ∧
            IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν v t w * sBar a w) volume 0 1 ∧
            g 1 * u t a 1 = γ * (∫ w in (0 : ℝ)..1, v t a w) +
              ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν v t w * sBar a w) ∧
        (∀ t, ∀ w ∈ Icc 0 1, u t 0 w = 0)) := by rfl

@[simp, grind =]
theorem isLinearizedSusceptibleSolution_iff {aBar γ : ℝ} {g μ α β ν : ℝ → ℝ}
    {sBar : ℝ → ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ} :
    IsLinearizedSusceptibleSolution aBar γ g μ α β ν sBar u v ↔
      (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
        DifferentiableAt ℝ (fun t' ↦ u t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ u t a' w) a ∧
          DifferentiableAt ℝ (fun w' ↦ g w' * u t a w') w ∧
          deriv (fun t' ↦ u t' a w) t + deriv (fun a' ↦ u t a' w) a -
              deriv (fun w' ↦ g w' * u t a w') w =
            -μ a * u t a w -
              (forceOfInfection aBar β ν v t w + forceOfBoosting aBar α ν v t w) * sBar a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar,
          IntervalIntegrable (fun w ↦ v t a w) volume 0 1 ∧
            IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν v t w * sBar a w) volume 0 1 ∧
            g 1 * u t a 1 = γ * (∫ w in (0 : ℝ)..1, v t a w) +
              ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν v t w * sBar a w) ∧
        (∀ t, ∀ w ∈ Icc 0 1, u t 0 w = 0) := by rfl

/-- Decoupled linearized boundary-value problem governing the infective perturbation `v(t, a, w)`
around a disease-free equilibrium `sBar` (`\eqref{PDEy}`, independent of `u`). -/
def IsLinearizedInfectiveSolution (aBar γ : ℝ) (μ β ν : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t, ∀ ω ∈ Icc 0 1, IntervalIntegrable (fun a ↦ v t a ω) volume 0 aBar) ∧
    (∀ t, IntervalIntegrable (fun ω ↦ ν ω * ∫ a in (0 : ℝ)..aBar, v t a ω) volume 0 1) ∧
    (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
      DifferentiableAt ℝ (fun t' ↦ v t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ v t a' w) a ∧
        deriv (fun t' ↦ v t' a w) t + deriv (fun a' ↦ v t a' w) a =
          forceOfInfection aBar β ν v t w * sBar a w - (μ a + γ) * v t a w) ∧
    (∀ t, ∀ a ∈ Icc 0 aBar, v t a 1 = 0) ∧ (∀ t, ∀ w ∈ Icc 0 1, v t 0 w = 0)

/-- Definitional expansion of `IsLinearizedInfectiveSolution`. -/
theorem isLinearizedInfectiveSolution_def (aBar γ : ℝ) (μ β ν : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ) :
    IsLinearizedInfectiveSolution aBar γ μ β ν sBar v =
      ((∀ t, ∀ ω ∈ Icc 0 1, IntervalIntegrable (fun a ↦ v t a ω) volume 0 aBar) ∧
        (∀ t, IntervalIntegrable (fun ω ↦ ν ω * ∫ a in (0 : ℝ)..aBar, v t a ω) volume 0 1) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
          DifferentiableAt ℝ (fun t' ↦ v t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ v t a' w) a ∧
            deriv (fun t' ↦ v t' a w) t + deriv (fun a' ↦ v t a' w) a =
              forceOfInfection aBar β ν v t w * sBar a w - (μ a + γ) * v t a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, v t a 1 = 0) ∧ (∀ t, ∀ w ∈ Icc 0 1, v t 0 w = 0)) := by rfl

@[simp, grind =]
theorem isLinearizedInfectiveSolution_iff {aBar γ : ℝ} {μ β ν : ℝ → ℝ}
    {sBar : ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ → ℝ} :
    IsLinearizedInfectiveSolution aBar γ μ β ν sBar v ↔
      (∀ t, ∀ ω ∈ Icc 0 1, IntervalIntegrable (fun a ↦ v t a ω) volume 0 aBar) ∧
        (∀ t, IntervalIntegrable (fun ω ↦ ν ω * ∫ a in (0 : ℝ)..aBar, v t a ω) volume 0 1) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1,
          DifferentiableAt ℝ (fun t' ↦ v t' a w) t ∧ DifferentiableAt ℝ (fun a' ↦ v t a' w) a ∧
            deriv (fun t' ↦ v t' a w) t + deriv (fun a' ↦ v t a' w) a =
              forceOfInfection aBar β ν v t w * sBar a w - (μ a + γ) * v t a w) ∧
        (∀ t, ∀ a ∈ Icc 0 aBar, v t a 1 = 0) ∧ (∀ t, ∀ w ∈ Icc 0 1, v t 0 w = 0) := by rfl

/-- First variation at `ε = 0` of the nonlinear susceptible reaction term along
`(sBar + ε * u, ε * v)`. -/
theorem hasDerivAt_susceptible_reaction_zero (aBar : ℝ) (μ α β ν : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (t a w : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ -(μ a + forceOfInfection aBar β ν (fun t' a' ω ↦ ε * v t' a' ω) t w +
          forceOfBoosting aBar α ν (fun t' a' ω ↦ ε * v t' a' ω) t w) *
        (sBar a w + ε * u t a w))
      (-μ a * u t a w -
        (forceOfInfection aBar β ν v t w + forceOfBoosting aBar α ν v t w) * sBar a w) 0 := by
  let F := forceOfInfection aBar β ν v t w + forceOfBoosting aBar α ν v t w
  exact hasDerivAt_congr
    ((hasDerivAt_const (0 : ℝ) (-μ a * sBar a w)).add
      (hasDerivAt_quad_zero (-μ a * u t a w - F * sBar a w) (-F * u t a w)))
    (fun ε ↦ by dsimp [F]; rw [forceOfInfection_const_mul, forceOfBoosting_const_mul]; ring)
    (by dsimp [F]; ring)

/-- First variation at `ε = 0` of the nonlinear susceptible immunity-one boundary inflow along
`(sBar + ε * u, ε * v)`. -/
theorem hasDerivAt_susceptible_boundary_zero (aBar γ : ℝ) (α ν : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (t a : ℝ)
    (hInt_sBar : IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν v t w * sBar a w)
      volume 0 1)
    (hInt_u : IntervalIntegrable (fun w ↦ forceOfBoosting aBar α ν v t w * u t a w)
      volume 0 1) :
    HasDerivAt
      (fun ε : ℝ ↦ γ * (∫ w in (0 : ℝ)..1, ε * v t a w) +
        ∫ w in (0 : ℝ)..1,
          forceOfBoosting aBar α ν (fun t' a' ω ↦ ε * v t' a' ω) t w *
            (sBar a w + ε * u t a w))
      (γ * (∫ w in (0 : ℝ)..1, v t a w) +
        ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν v t w * sBar a w) 0 := by
  refine hasDerivAt_congr (hasDerivAt_quad_zero
      (γ * (∫ w in (0 : ℝ)..1, v t a w) +
        ∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν v t w * sBar a w)
      (∫ w in (0 : ℝ)..1, forceOfBoosting aBar α ν v t w * u t a w)) (fun ε ↦ ?_) rfl
  have hsplit : (fun w ↦ forceOfBoosting aBar α ν (fun t' a' ω ↦ ε * v t' a' ω) t w *
        (sBar a w + ε * u t a w)) =
      fun w ↦ ε * (forceOfBoosting aBar α ν v t w * sBar a w) +
        ε ^ 2 * (forceOfBoosting aBar α ν v t w * u t a w) := by
    ext w; rw [forceOfBoosting_const_mul]; ring
  rw [intervalIntegral.integral_const_mul, hsplit,
    intervalIntegral.integral_add (hInt_sBar.const_mul ε) (hInt_u.const_mul (ε ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- First variation at `ε = 0` of the nonlinear infective reaction term along
`(sBar + ε * u, ε * v)`, showing explicitly that `u` drops out at first order. -/
theorem hasDerivAt_infective_reaction_zero (aBar γ : ℝ) (μ β ν : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (t a w : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ forceOfInfection aBar β ν (fun t' a' ω ↦ ε * v t' a' ω) t w *
          (sBar a w + ε * u t a w) - μ a * (ε * v t a w) - γ * (ε * v t a w))
      (forceOfInfection aBar β ν v t w * sBar a w - (μ a + γ) * v t a w) 0 := by
  exact hasDerivAt_congr
    (hasDerivAt_quad_zero (forceOfInfection aBar β ν v t w * sBar a w - (μ a + γ) * v t a w)
      (forceOfInfection aBar β ν v t w * u t a w))
    (fun ε ↦ by rw [forceOfInfection_const_mul]; ring) rfl

/-- First-order variational linearization of all nonlinear reaction and boundary expressions of the
age-immunity PDE system along `(fun t a w ↦ sBar a w + ε * u t a w, fun t a w ↦ ε * v t a w)` at
`ε = 0`, recovering the exact susceptible and infective linearized reaction and boundary terms. -/
theorem hasDerivAt_ageImmunity_residual_zero (aBar γ : ℝ) (μ α β ν birthRate : ℝ → ℝ)
    (sBar : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (t a w : ℝ)
    (hInt_sBar : IntervalIntegrable (fun w' ↦ forceOfBoosting aBar α ν v t w' * sBar a w')
      volume 0 1)
    (hInt_u : IntervalIntegrable (fun w' ↦ forceOfBoosting aBar α ν v t w' * u t a w')
      volume 0 1) :
    HasDerivAt
        (fun ε : ℝ ↦ -(μ a + forceOfInfection aBar β ν (fun t' a' ω ↦ ε * v t' a' ω) t w +
            forceOfBoosting aBar α ν (fun t' a' ω ↦ ε * v t' a' ω) t w) *
          (sBar a w + ε * u t a w))
        (-μ a * u t a w -
          (forceOfInfection aBar β ν v t w + forceOfBoosting aBar α ν v t w) * sBar a w) 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦ γ * (∫ w' in (0 : ℝ)..1, ε * v t a w') +
          ∫ w' in (0 : ℝ)..1,
            forceOfBoosting aBar α ν (fun t' a' ω ↦ ε * v t' a' ω) t w' *
              (sBar a w' + ε * u t a w'))
        (γ * (∫ w' in (0 : ℝ)..1, v t a w') +
          ∫ w' in (0 : ℝ)..1, forceOfBoosting aBar α ν v t w' * sBar a w') 0 ∧
      HasDerivAt (fun ε : ℝ ↦ (sBar 0 w + ε * u t 0 w) - birthRate w) (u t 0 w) 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦ forceOfInfection aBar β ν (fun t' a' ω ↦ ε * v t' a' ω) t w *
            (sBar a w + ε * u t a w) - μ a * (ε * v t a w) - γ * (ε * v t a w))
        (forceOfInfection aBar β ν v t w * sBar a w - (μ a + γ) * v t a w) 0 ∧
      HasDerivAt (fun ε : ℝ ↦ ε * v t a 1) (v t a 1) 0 ∧
      HasDerivAt (fun ε : ℝ ↦ ε * v t 0 w) (v t 0 w) 0 := by
  exact ⟨hasDerivAt_susceptible_reaction_zero aBar μ α β ν sBar u v t a w,
    hasDerivAt_susceptible_boundary_zero aBar γ α ν sBar u v t a hInt_sBar hInt_u,
    hasDerivAt_congr
      ((hasDerivAt_const (0 : ℝ) (sBar 0 w - birthRate w)).add (hasDerivAt_quad_zero (u t 0 w) 0))
      (fun ε ↦ by simp; ring) (by ring),
    hasDerivAt_infective_reaction_zero aBar γ μ β ν sBar u v t a w,
    hasDerivAt_congr (hasDerivAt_quad_zero (v t a 1) 0) (fun ε ↦ by ring) rfl,
    hasDerivAt_congr (hasDerivAt_quad_zero (v t 0 w) 0) (fun ε ↦ by ring) rfl⟩

end Linearization

end Papers.arxiv_2109_03206
