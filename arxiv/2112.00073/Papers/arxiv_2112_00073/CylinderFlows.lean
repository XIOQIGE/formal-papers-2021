module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Dynamical Systems on Finite Cylinders: Equilibria, Uniqueness, and Saddle Manifolds

This module formalizes Section 3.1 of Kiessling, Ling, and Tahvildar-Zadeh (2022),
`arXiv:2112.00073` (together with `CylinderWinding.lean` for Section 3.2):

1. **Finite cylinder vector fields and assumptions `(a)`–`(e)`**: `CylinderVectorField` on
   `[x_-, x_+] × S¹` (`Real.Angle`) and its universal cover `[x_-, x_+] × ℝ`, with regularity
   `IsCylinderReg`, horizontal flow assumption `(a)` (`HasRightwardFlow`), boundary equilibria
   `(b)`–`(c)` (`HasCylinderEquilibria`), parameter monotonicity `(d)` (`IsMonotoneInParam`), and
   heteroclinic property `(e)` (`IsHeteroclinicCylinderFlow`).
2. **Equilibrium continuity, monotonicity, and saddle orbits**: continuity and monotonicity of
   `nMinus`, `sMinus`, `sPlus`, `nPlus`, construction and uniqueness of `unstableSaddleOrbit` and
   `stableSaddleOrbit` from `AsymptoticManifolds`, and the DCT ODE-limit lemma
   `orbit_of_tendsto_ode`.

## Main declarations

* `CylinderVectorField`, `IsCylinderReg`, `HasRightwardFlow`, `HasCylinderEquilibria`,
  `IsMonotoneInParam`, `IsHeteroclinicCylinderFlow`.
* `IsBaseFlow`, `IsUnstableSaddleOrbit`, `IsStableSaddleOrbit`, `IsUniqueUnstableSaddle`,
  `IsUniqueStableSaddle`.
* `continuousOn_sMinus`, `continuousOn_sPlus`, `continuousOn_nMinus`, `continuousOn_nPlus`.
* `antitoneOn_sMinus`, `monotoneOn_sPlus`, `monotoneOn_nMinus`, `antitoneOn_nPlus`.
* `unstableSaddleOrbit`, `stableSaddleOrbit`, `orbit_of_tendsto_ode`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.1.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Cylinder Vector Fields and Assumptions `(a)`–`(e)` -/

/-- A parameter-dependent autonomous vector field `x' = f(x)`, `y' = g(μ, x, y)` on the finite
cylinder `[xMinus, xPlus] × S¹` (`Real.Angle`), lifted to `[xMinus, xPlus] × ℝ` for `μ ∈ I`. -/
@[ext]
structure CylinderVectorField where
  /-- Left boundary coordinate `x_-`. -/
  xMinus : ℝ
  /-- Right boundary coordinate `x_+`. -/
  xPlus : ℝ
  /-- Horizontal component `f(x)` of the vector field. -/
  f : ℝ → ℝ
  /-- Parameter-dependent vertical component `g_μ(x, y)`. -/
  g : ℝ → ℝ → ℝ → ℝ
  /-- Connected parameter interval `I ⊆ ℝ`. -/
  I : Set ℝ

/-- Standing regularity of a `CylinderVectorField`: `x_- < x_+`, `I` is a convex interval with
nonempty interior, `f` and `g_μ` are `C²`, `g_μ(x, ·)` is `2π`-periodic, and `(μ, x, y) ↦ g` and
`∂_y g` are jointly continuous on `I × ℝ × ℝ`. -/
structure IsCylinderReg (V : CylinderVectorField) : Prop where
  /-- Strictly ordered cylinder endpoints `x_- < x_+`. -/
  x_lt : V.xMinus < V.xPlus
  /-- Nonempty parameter interval `I`. -/
  I_nonempty : V.I.Nonempty
  /-- Convexity (connectedness) of `I`. -/
  I_convex : Convex ℝ V.I
  /-- Nonempty interior of `I`. -/
  I_int_nonempty : (interior V.I).Nonempty
  /-- Smoothness (`C²`) of `f`. -/
  f_smooth : ContDiff ℝ 2 V.f
  /-- Smoothness (`C²`) of `(x, y) ↦ g_μ(x, y)` for each `μ ∈ I`. -/
  g_smooth : ∀ μ ∈ V.I, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V.g μ p.1 p.2)
  /-- `2π`-periodicity of `g_μ(x, ·)` in `y`. -/
  g_periodic : ∀ μ ∈ V.I, ∀ x : ℝ, Function.Periodic (V.g μ x) (2 * Real.pi)
  /-- Joint continuity of `(μ, x, y) ↦ g_μ(x, y)` on `I × ℝ × ℝ`. -/
  g_contOn : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V.g p.1 p.2.1 p.2.2) (V.I ×ˢ Set.univ)
  /-- Joint continuity of `(μ, x, y) ↦ ∂_y g_μ(x, y)` on `I × ℝ × ℝ`. -/
  g_deriv_y_contOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ deriv (V.g p.1 p.2.1) p.2.2) (V.I ×ˢ Set.univ)

/-- Assumption `(a)`: `f(x_±) = 0`, `f(x) > 0` on `(x_-, x_+)`, and `f'(x_-) ≥ 0 ≥ f'(x_+)`. -/
structure HasRightwardFlow (V : CylinderVectorField) : Prop where
  /-- Vanishing of `f` at the left boundary `x_-`. -/
  f_xMinus : V.f V.xMinus = 0
  /-- Vanishing of `f` at the right boundary `x_+`. -/
  f_xPlus : V.f V.xPlus = 0
  /-- Positivity of `f` in the interior `(x_-, x_+)`. -/
  f_pos : ∀ x ∈ Set.Ioo V.xMinus V.xPlus, 0 < V.f x
  /-- Nonnegative derivative at `x_-`. -/
  deriv_xMinus_nonneg : 0 ≤ deriv V.f V.xMinus
  /-- Nonpositive derivative at `x_+`. -/
  deriv_xPlus_nonpos : deriv V.f V.xPlus ≤ 0

/-- Assumptions `(b)` and `(c)`: fundamental domain `[x_-, x_+] × [y₀, y₀ + 2π)`, exact boundary
equilibria `N^±_μ, S^±_μ` with nonvanishing `∂_y g` of the prescribed signs and ordering
`y₀ ≤ n^- < s^- < y₀ + 2π` and `y₀ ≤ s^+ < n^+ < y₀ + 2π`. -/
structure HasCylinderEquilibria (V : CylinderVectorField) (y₀ : ℝ)
    (nMinus sMinus sPlus nPlus : ℝ → ℝ) : Prop where
  /-- Fundamental domain ordering on `x = x_-`. -/
  fund_left : ∀ μ ∈ V.I, y₀ ≤ nMinus μ ∧ nMinus μ < sMinus μ ∧ sMinus μ < y₀ + 2 * Real.pi
  /-- Fundamental domain ordering on `x = x_+`. -/
  fund_right : ∀ μ ∈ V.I, y₀ ≤ sPlus μ ∧ sPlus μ < nPlus μ ∧ nPlus μ < y₀ + 2 * Real.pi
  /-- Exact characterization of boundary equilibria on `x = x_-`. -/
  eq_left_iff : ∀ μ ∈ V.I, ∀ y : ℝ,
    V.g μ V.xMinus y = 0 ↔
      (y : Real.Angle) = (nMinus μ : Real.Angle) ∨ (y : Real.Angle) = (sMinus μ : Real.Angle)
  /-- Exact characterization of boundary equilibria on `x = x_+`. -/
  eq_right_iff : ∀ μ ∈ V.I, ∀ y : ℝ,
    V.g μ V.xPlus y = 0 ↔
      (y : Real.Angle) = (sPlus μ : Real.Angle) ∨ (y : Real.Angle) = (nPlus μ : Real.Angle)
  /-- Source sign `∂_y g_μ(N^-_μ) > 0`. -/
  deriv_nMinus_pos : ∀ μ ∈ V.I, 0 < deriv (V.g μ V.xMinus) (nMinus μ)
  /-- Saddle sign `∂_y g_μ(S^-_μ) < 0`. -/
  deriv_sMinus_neg : ∀ μ ∈ V.I, deriv (V.g μ V.xMinus) (sMinus μ) < 0
  /-- Sink sign `∂_y g_μ(N^+_μ) < 0`. -/
  deriv_nPlus_neg : ∀ μ ∈ V.I, deriv (V.g μ V.xPlus) (nPlus μ) < 0
  /-- Saddle sign `∂_y g_μ(S^+_μ) > 0`. -/
  deriv_sPlus_pos : ∀ μ ∈ V.I, 0 < deriv (V.g μ V.xPlus) (sPlus μ)

/-- Assumption `(d)`: `g_μ(x, y)` is nonincreasing in the parameter `μ ∈ I` everywhere on the
cylinder `[x_-, x_+] × ℝ`. -/
def IsMonotoneInParam (V : CylinderVectorField) : Prop :=
  ∀ x ∈ Set.Icc V.xMinus V.xPlus, ∀ y : ℝ, AntitoneOn (fun μ ↦ V.g μ x y) V.I

lemma isMonotoneInParam_def (V : CylinderVectorField) :
    IsMonotoneInParam V ↔
      ∀ x ∈ Set.Icc V.xMinus V.xPlus, ∀ y : ℝ, AntitoneOn (fun μ ↦ V.g μ x y) V.I :=
  Iff.rfl

/-- Verifies `IsMonotoneInParam` from nonpositivity of `∂_μ g_μ(x, y)` on a convex interval. -/
theorem isMonotoneInParam_of_deriv_nonpos (V : CylinderVectorField) (hI : Convex ℝ V.I)
    (hdiff : ∀ x ∈ Set.Icc V.xMinus V.xPlus, ∀ y : ℝ,
      ∀ μ ∈ V.I, HasDerivWithinAt (fun m ↦ V.g m x y) (deriv (fun m ↦ V.g m x y) μ) V.I μ)
    (hnonpos : ∀ x ∈ Set.Icc V.xMinus V.xPlus, ∀ y : ℝ, ∀ μ ∈ V.I,
      deriv (fun m ↦ V.g m x y) μ ≤ 0) :
    IsMonotoneInParam V := by
  intro x hx y
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI
    (fun μ hμ ↦ (hdiff x hx y μ hμ).continuousWithinAt)
    (fun μ hμ ↦ ((hdiff x hx y μ (interior_subset hμ)).mono interior_subset))
    (fun μ hμ ↦ hnonpos x hx y μ (interior_subset hμ))

/-- A horizontal base trajectory `xFlow : ℝ → ℝ` solving `x'(τ) = V.f (x(τ))` in `(x_-, x_+)`
with limits `x_-` at `-∞` and `x_+` at `+∞`. -/
structure IsBaseFlow (V : CylinderVectorField) (xFlow : ℝ → ℝ) : Prop where
  /-- ODE `x'(τ) = f(x(τ))`. -/
  hasDeriv : ∀ τ : ℝ, HasDerivAt xFlow (V.f (xFlow τ)) τ
  /-- Strict confinement in the open cylinder interior `(x_-, x_+)`. -/
  mem_Ioo : ∀ τ : ℝ, xFlow τ ∈ Set.Ioo V.xMinus V.xPlus
  /-- Left limit `x(τ) → x_-` as `τ → -∞`. -/
  tendsto_bot : Tendsto xFlow atBot (𝓝 V.xMinus)
  /-- Right limit `x(τ) → x_+` as `τ → +∞`. -/
  tendsto_top : Tendsto xFlow atTop (𝓝 V.xPlus)

/-- Assumption `(e)`: every non-boundary orbit along `xFlow` has single equilibrium `α`- and
`ω`-limit points on the boundaries `x = x_-` and `x = x_+`. -/
def IsHeteroclinicCylinderFlow (V : CylinderVectorField) (xFlow : ℝ → ℝ) : Prop :=
  ∀ μ ∈ V.I, ∀ y : ℝ → ℝ, (∀ τ : ℝ, HasDerivAt y (V.g μ (xFlow τ) (y τ)) τ) →
    (∃ Lm : ℝ, V.g μ V.xMinus Lm = 0 ∧ Tendsto y atBot (𝓝 Lm)) ∧
    (∃ Lp : ℝ, V.g μ V.xPlus Lp = 0 ∧ Tendsto y atTop (𝓝 Lp))

lemma isHeteroclinicCylinderFlow_def (V : CylinderVectorField) (xFlow : ℝ → ℝ) :
    IsHeteroclinicCylinderFlow V xFlow ↔
      ∀ μ ∈ V.I, ∀ y : ℝ → ℝ, (∀ τ : ℝ, HasDerivAt y (V.g μ (xFlow τ) (y τ)) τ) →
        (∃ Lm : ℝ, V.g μ V.xMinus Lm = 0 ∧ Tendsto y atBot (𝓝 Lm)) ∧
        (∃ Lp : ℝ, V.g μ V.xPlus Lp = 0 ∧ Tendsto y atTop (𝓝 Lp)) :=
  Iff.rfl

/-- Unstable manifold orbit `y^-_μ` solving `y' = g_μ(x(τ), y)` with `y(-∞) = s^-_μ`. -/
def IsUnstableSaddleOrbit (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ)
    (μ : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ τ : ℝ, HasDerivAt y (V.g μ (xFlow τ) (y τ)) τ) ∧ Tendsto y atBot (𝓝 (sMinus μ))

/-- Stable manifold orbit `y^+_μ` solving `y' = g_μ(x(τ), y)` with `y(+∞) = s^+_μ`. -/
def IsStableSaddleOrbit (V : CylinderVectorField) (xFlow sPlus : ℝ → ℝ)
    (μ : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ τ : ℝ, HasDerivAt y (V.g μ (xFlow τ) (y τ)) τ) ∧ Tendsto y atTop (𝓝 (sPlus μ))

/-- `IsUnstableSaddleOrbit` shifted to `s^-_μ + 2πk` uniquely characterizes `y^-_μ + 2πk`. -/
def IsUniqueUnstableSaddle (V : CylinderVectorField) (xFlow sMinus : ℝ → ℝ)
    (μ : ℝ) (yMinus : ℝ → ℝ) : Prop :=
  ∀ (k : ℤ) (y : ℝ → ℝ), (∀ τ : ℝ, HasDerivAt y (V.g μ (xFlow τ) (y τ)) τ) →
    Tendsto y atBot (𝓝 (sMinus μ + 2 * Real.pi * k)) →
      ∀ τ : ℝ, y τ = yMinus τ + 2 * Real.pi * k

/-- `IsStableSaddleOrbit` shifted to `s^+_μ + 2πk` uniquely characterizes `y^+_μ + 2πk`. -/
def IsUniqueStableSaddle (V : CylinderVectorField) (xFlow sPlus : ℝ → ℝ)
    (μ : ℝ) (yPlus : ℝ → ℝ) : Prop :=
  ∀ (k : ℤ) (y : ℝ → ℝ), (∀ τ : ℝ, HasDerivAt y (V.g μ (xFlow τ) (y τ)) τ) →
    Tendsto y atTop (𝓝 (sPlus μ + 2 * Real.pi * k)) →
      ∀ τ : ℝ, y τ = yPlus τ + 2 * Real.pi * k

/-! ### 2. Lipschitz Estimates, Non-Crossing, and Boundary Monotonicity -/

lemma hasDerivAt_shift_two_pi {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} {μ : ℝ} (hμ : μ ∈ V.I) (k : ℤ) {y : ℝ → ℝ}
    (hy : ∀ τ : ℝ, HasDerivAt y (V.g μ (xFlow τ) (y τ)) τ) (τ : ℝ) :
    HasDerivAt (fun t ↦ y t + 2 * Real.pi * k) (V.g μ (xFlow τ) (y τ + 2 * Real.pi * k)) τ := by
  have hp : V.g μ (xFlow τ) (y τ + 2 * Real.pi * k) = V.g μ (xFlow τ) (y τ) := by
    simpa [mul_comm (2 * Real.pi) (k : ℝ)] using
      (hreg.g_periodic μ hμ (xFlow τ)).int_mul k (y τ)
  rw [hp]
  exact (hy τ).add_const (2 * Real.pi * k)

lemma exists_lipschitz_in_y {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {μ : ℝ} (hμ : μ ∈ V.I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc V.xMinus V.xPlus, ∀ y₁ y₂ : ℝ,
      |V.g μ x y₁ - V.g μ x y₂| ≤ K * |y₁ - y₂| := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ deriv (V.g μ p.1) p.2) := by
    have hcomp := hreg.g_deriv_y_contOn.comp_continuous
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      (fun (_ : ℝ × ℝ) ↦ ⟨hμ, mem_univ _⟩)
    simpa only [Function.comp_def] using hcomp
  have hcompK : IsCompact (Set.Icc V.xMinus V.xPlus ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc V.xMinus V.xPlus ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨(V.xMinus, 0), ⟨le_rfl, hreg.x_lt.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  obtain ⟨⟨xm, ym⟩, _, hmax⟩ := hcompK.exists_isMaxOn hne hcont.abs.continuousOn
  set K : ℝ := |deriv (V.g μ xm) ym|
  refine ⟨K, abs_nonneg _, fun x hx y₁ y₂ ↦ ?_⟩
  have hdiff_y : ∀ y : ℝ, DifferentiableAt ℝ (V.g μ x) y := fun y ↦
    ((hreg.g_smooth μ hμ).differentiable (by decide) (x, y)).comp y
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hderiv_bd : ∀ y : ℝ, |deriv (V.g μ x) y| ≤ K := by
    intro y
    let y0 := toIcoMod Real.two_pi_pos 0 y
    have hy0_mem : y0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 y
      rw [zero_add] at hmem
      exact ⟨hmem.1, hmem.2.le⟩
    have heq_per : V.g μ x = fun t ↦ V.g μ x (t + (y0 - y)) := by
      ext t
      have hper := (hreg.g_periodic μ hμ x).int_mul (-toIcoDiv Real.two_pi_pos 0 y) t
      have hdiff : y0 - y = ((-toIcoDiv Real.two_pi_pos 0 y : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [y0]
        rw [toIcoMod_sub_self, neg_smul, zsmul_eq_mul]
        push_cast
        ring
      rw [← hdiff] at hper
      exact hper.symm
    have hderiv_eq : deriv (V.g μ x) y = deriv (V.g μ x) y0 := by
      have hd0 : HasDerivAt (V.g μ x) (deriv (V.g μ x) y0) (id y + (y0 - y)) := by
        change HasDerivAt (V.g μ x) (deriv (V.g μ x) y0) (y + (y0 - y))
        rw [add_sub_cancel]
        exact (hdiff_y y0).hasDerivAt
      have hc := hd0.comp y ((hasDerivAt_id y).add_const (y0 - y))
      have h1 : HasDerivAt (V.g μ x) (deriv (V.g μ x) y0) y := by
        simpa using hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ congrFun heq_per t)
      exact (hdiff_y y).hasDerivAt.unique h1
    rw [hderiv_eq]
    exact hmax (Set.mk_mem_prod hx hy0_mem)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hdiff_y y)
      (fun y _ ↦ hderiv_bd y) (mem_univ y₂) (mem_univ y₁)

/-- Forward and backward ODE uniqueness along any trajectory confined to `[x_-, x_+]`. -/
theorem eqOn_of_eq_at_Icc {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hx_mem : ∀ τ : ℝ, xFlow τ ∈ Set.Icc V.xMinus V.xPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ∀ τ : ℝ, HasDerivAt y₁ (V.g μ (xFlow τ) (y₁ τ)) τ)
    (hy₂ : ∀ τ : ℝ, HasDerivAt y₂ (V.g μ (xFlow τ) (y₂ τ)) τ)
    {τ₀ : ℝ} (heq : y₁ τ₀ = y₂ τ₀) :
    ∀ τ : ℝ, y₁ τ = y₂ τ := by
  obtain ⟨K, _, hLip⟩ := exists_lipschitz_in_y hreg hμ
  have hsq : ∀ (a b : ℝ) (f f' : ℝ → ℝ), a ≤ b →
      (∀ s, HasDerivAt f (f' s) s) → f a = 0 → (∀ s, |f' s| ≤ K * |f s|) → f b = 0 := by
    intro a b f f' hab hf hfa hbd
    have hE_diff : ∀ s, HasDerivAt (fun t ↦ f t * f t) (2 * f s * f' s) s := fun s ↦ by
      convert (hf s).mul (hf s) using 1
      ring
    have hE_cont : ContinuousOn (fun t ↦ f t * f t) (Set.Icc a b) :=
      (continuous_iff_continuousAt.mpr fun s ↦ (hE_diff s).continuousAt).continuousOn
    have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := 2 * K)
      hE_cont (fun s _ ↦ (hE_diff s).differentiableAt)
      (by simp [hfa]) (fun s _ ↦ mul_self_nonneg _)
      (fun s _ ↦ by
        rw [(hE_diff s).deriv]
        calc
          2 * f s * f' s ≤ |2 * f s * f' s| := le_abs_self _
          _ = 2 * |f s| * |f' s| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * |f s| * (K * |f s|) := mul_le_mul_of_nonneg_left (hbd s) (by positivity)
          _ = (2 * K) * (|f s| * |f s|) := by ring
          _ = (2 * K) * (f s * f s) := by rw [← abs_mul, abs_mul_self])
    exact mul_self_eq_zero.mp (hzero ⟨hab, le_rfl⟩)
  intro τ
  rcases le_total τ₀ τ with hle | hle
  · refine sub_eq_zero.mp (hsq τ₀ τ (fun s ↦ y₁ s - y₂ s)
      (fun s ↦ V.g μ (xFlow s) (y₁ s) - V.g μ (xFlow s) (y₂ s)) hle
      (fun s ↦ (hy₁ s).sub (hy₂ s)) (sub_eq_zero.mpr heq)
      (fun s ↦ hLip (xFlow s) (hx_mem s) (y₁ s) (y₂ s)))
  · have hsub := hsq (-τ₀) (-τ) (fun s ↦ y₁ (-s) - y₂ (-s))
      (fun s ↦ -(V.g μ (xFlow (-s)) (y₁ (-s)) - V.g μ (xFlow (-s)) (y₂ (-s))))
      (neg_le_neg hle)
      (fun s ↦ by
        convert ((hy₁ (-s)).comp s (hasDerivAt_neg s)).sub
          ((hy₂ (-s)).comp s (hasDerivAt_neg s)) using 1
        · ext t; rfl
        · ring)
      (by simpa only [neg_neg, sub_eq_zero] using heq)
      (fun s ↦ by
        rw [abs_neg]
        exact hLip (xFlow (-s)) (hx_mem (-s)) (y₁ (-s)) (y₂ (-s)))
    simpa only [neg_neg, sub_eq_zero] using hsub

/-- Forward and backward ODE uniqueness: distinct orbits along `xFlow` cannot intersect. -/
theorem eqOn_of_eq_at {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I)
    {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ∀ τ : ℝ, HasDerivAt y₁ (V.g μ (xFlow τ) (y₁ τ)) τ)
    (hy₂ : ∀ τ : ℝ, HasDerivAt y₂ (V.g μ (xFlow τ) (y₂ τ)) τ)
    {τ₀ : ℝ} (heq : y₁ τ₀ = y₂ τ₀) :
    ∀ τ : ℝ, y₁ τ = y₂ τ :=
  eqOn_of_eq_at_Icc hreg (fun τ ↦ Ioo_subset_Icc_self (hxFlow.mem_Ioo τ)) hμ hy₁ hy₂ heq

/-- Strict order preservation between two distinct orbits along a curve in `[x_-, x_+]`. -/
theorem lt_of_lt_at_Icc {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hx_mem : ∀ τ : ℝ, xFlow τ ∈ Set.Icc V.xMinus V.xPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ∀ τ : ℝ, HasDerivAt y₁ (V.g μ (xFlow τ) (y₁ τ)) τ)
    (hy₂ : ∀ τ : ℝ, HasDerivAt y₂ (V.g μ (xFlow τ) (y₂ τ)) τ)
    {τ₀ : ℝ} (hlt : y₁ τ₀ < y₂ τ₀) :
    ∀ τ : ℝ, y₁ τ < y₂ τ := by
  intro τ
  by_contra hnot
  have hge : y₂ τ ≤ y₁ τ := not_lt.mp hnot
  let φ : ℝ → ℝ := fun s ↦ y₂ s - y₁ s
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hy₂ s).continuousAt.sub (hy₁ s).continuousAt
  rcases le_total τ τ₀ with hle | hle
  · have hmem : (0 : ℝ) ∈ Set.Icc (φ τ) (φ τ₀) := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hle hφ_cont.continuousOn hmem
    have heq := eqOn_of_eq_at_Icc hreg hx_mem hμ hy₁ hy₂ (sub_eq_zero.mp hs).symm τ₀
    linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (φ τ) (φ τ₀) := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hle hφ_cont.continuousOn hmem
    have heq := eqOn_of_eq_at_Icc hreg hx_mem hμ hy₁ hy₂ (sub_eq_zero.mp hs).symm τ₀
    linarith

/-- Strict order preservation between two distinct orbits along `xFlow`. -/
theorem lt_of_lt_at {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {μ : ℝ} (hμ : μ ∈ V.I)
    {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ∀ τ : ℝ, HasDerivAt y₁ (V.g μ (xFlow τ) (y₁ τ)) τ)
    (hy₂ : ∀ τ : ℝ, HasDerivAt y₂ (V.g μ (xFlow τ) (y₂ τ)) τ)
    {τ₀ : ℝ} (hlt : y₁ τ₀ < y₂ τ₀) :
    ∀ τ : ℝ, y₁ τ < y₂ τ :=
  lt_of_lt_at_Icc hreg (fun τ ↦ Ioo_subset_Icc_self (hxFlow.mem_Ioo τ)) hμ hy₁ hy₂ hlt

private lemma eq_of_angle_eq_of_abs_sub_lt {y c : ℝ}
    (hang : (y : Real.Angle) = (c : Real.Angle)) (hlt : |y - c| < 2 * Real.pi) :
    y = c := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hk_abs : 2 * Real.pi * |(k : ℝ)| < 2 * Real.pi := by
    have h1 : |y - c| = 2 * Real.pi * |(k : ℝ)| := by
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
    linarith
  have hk_lt_one : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have h2 := abs_lt.mp hk_lt_one
  have hk_int : k = 0 := by
    have h3 : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    omega
  simp only [hk_int, Int.cast_zero, mul_zero] at hk
  linarith

private lemma not_angle_eq_on_Ioo {a b y : ℝ}
    (hgap : b < a + 2 * Real.pi) (hy : y ∈ Set.Ioo a b) :
    (y : Real.Angle) ≠ (a : Real.Angle) ∧ (y : Real.Angle) ≠ (b : Real.Angle) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : |y - a| < 2 * Real.pi :=
      abs_lt.mpr ⟨by linarith [hy.1, Real.two_pi_pos], by linarith [hy.2, hgap]⟩
    linarith [hy.1, eq_of_angle_eq_of_abs_sub_lt h hlt]
  · have hlt : |y - b| < 2 * Real.pi :=
      abs_lt.mpr ⟨by linarith [hy.1, hgap], by linarith [hy.2, Real.two_pi_pos]⟩
    linarith [hy.2, eq_of_angle_eq_of_abs_sub_lt h hlt]

private lemma pos_on_Ioo_of_roots {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hdiff : ∀ y : ℝ, DifferentiableAt ℝ φ y)
    {a b : ℝ} (hab : a < b)
    (hfa : φ a = 0) (hd : 0 < deriv φ a)
    (hroots : ∀ y ∈ Set.Ioo a b, φ y ≠ 0) :
    ∀ y ∈ Set.Ioo a b, 0 < φ y := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hdiff a).hasDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (deriv φ a / 2) (half_pos hd)
  let c : ℝ := a + min (δ / 2) ((b - a) / 2)
  have hca : a < c := by dsimp [c]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]
  have hcb : c < b := by dsimp [c]; linarith [min_le_right (δ / 2) ((b - a) / 2)]
  have hc_dist : dist c a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hca)]
    dsimp [c]
    linarith [min_le_left (δ / 2) ((b - a) / 2)]
  have hslope_c := hball hca.ne' hc_dist
  rw [Real.dist_eq, abs_lt] at hslope_c
  have hslope_pos : 0 < slope φ a c := by linarith
  have hfc_pos : 0 < φ c := by
    rw [slope_def_field, hfa, sub_zero] at hslope_pos
    have := mul_pos hslope_pos (sub_pos.mpr hca)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hca.ne')] at this
  intro y hy
  by_contra hle
  have hfy_le : φ y ≤ 0 := not_lt.mp hle
  rcases le_total c y with hcy | hyc
  · obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Icc' hcy hcont.continuousOn ⟨hfy_le, hfc_pos.le⟩
    exact hroots z ⟨hca.trans_le hz_mem.1, hz_mem.2.trans_lt hy.2⟩ hz
  · obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Icc hyc hcont.continuousOn ⟨hfy_le, hfc_pos.le⟩
    exact hroots z ⟨hy.1.trans_le hz_mem.1, hz_mem.2.trans_lt hcb⟩ hz

private lemma neg_on_Ioo_of_roots {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hdiff : ∀ y : ℝ, DifferentiableAt ℝ φ y)
    {a b : ℝ} (hab : a < b)
    (hfa : φ a = 0) (hd : deriv φ a < 0)
    (hroots : ∀ y ∈ Set.Ioo a b, φ y ≠ 0) :
    ∀ y ∈ Set.Ioo a b, φ y < 0 := by
  have hderiv_neg : deriv (fun y ↦ -φ y) a = -deriv φ a :=
    (hdiff a).hasDerivAt.neg.deriv
  have hpos := pos_on_Ioo_of_roots (φ := fun y ↦ -φ y) hcont.neg (fun y ↦ (hdiff y).neg) hab
    (by simp [hfa]) (by rw [hderiv_neg]; linarith) (fun y hy ↦ by simp [hroots y hy])
  intro y hy
  linarith [hpos y hy]

private lemma g_x_diff {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ} (hμ : μ ∈ V.I)
    (x y : ℝ) : DifferentiableAt ℝ (V.g μ x) y :=
  ((hreg.g_smooth μ hμ).differentiable (by decide) (x, y)).comp y
    ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma g_x_cont {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ} (hμ : μ ∈ V.I)
    (x : ℝ) : Continuous (V.g μ x) :=
  continuous_iff_continuousAt.mpr fun y ↦ (g_x_diff hreg hμ x y).continuousAt

lemma g_xMinus_pos_between {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y : ℝ} (hy : y ∈ Set.Ioo (nMinus μ) (sMinus μ)) :
    0 < V.g μ V.xMinus y := by
  obtain ⟨h1, h2, h3⟩ := heq.fund_left μ hμ
  refine pos_on_Ioo_of_roots (g_x_cont hreg hμ _) (g_x_diff hreg hμ _) h2
    ((heq.eq_left_iff μ hμ _).mpr (Or.inl rfl)) (heq.deriv_nMinus_pos μ hμ) (fun z hz h0 ↦ ?_) y hy
  have hne := not_angle_eq_on_Ioo (by linarith : sMinus μ < nMinus μ + 2 * Real.pi) hz
  rcases (heq.eq_left_iff μ hμ z).mp h0 with h | h
  · exact hne.1 h
  · exact hne.2 h

lemma g_xMinus_neg_above {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y : ℝ} (hy : y ∈ Set.Ioo (sMinus μ) (nMinus μ + 2 * Real.pi)) :
    V.g μ V.xMinus y < 0 := by
  obtain ⟨h1, h2, h3⟩ := heq.fund_left μ hμ
  refine neg_on_Ioo_of_roots (g_x_cont hreg hμ _) (g_x_diff hreg hμ _) (by linarith)
    ((heq.eq_left_iff μ hμ _).mpr (Or.inr rfl)) (heq.deriv_sMinus_neg μ hμ) (fun z hz h0 ↦ ?_) y hy
  have hne := not_angle_eq_on_Ioo (by linarith) hz
  rcases (heq.eq_left_iff μ hμ z).mp h0 with h | h
  · have hper : ((nMinus μ + 2 * Real.pi : ℝ) : Real.Angle) = (nMinus μ : Real.Angle) := by
      simp
    exact hne.2 (h.trans hper.symm)
  · exact hne.1 h

lemma g_xMinus_neg_below {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y : ℝ} (hy : y ∈ Set.Ioo (sMinus μ - 2 * Real.pi) (nMinus μ)) :
    V.g μ V.xMinus y < 0 := by
  have hper := (hreg.g_periodic μ hμ V.xMinus y).symm
  rw [hper]
  exact g_xMinus_neg_above hreg heq hμ ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma g_xPlus_pos_between {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y : ℝ} (hy : y ∈ Set.Ioo (sPlus μ) (nPlus μ)) :
    0 < V.g μ V.xPlus y := by
  obtain ⟨h1, h2, h3⟩ := heq.fund_right μ hμ
  refine pos_on_Ioo_of_roots (g_x_cont hreg hμ _) (g_x_diff hreg hμ _) h2
    ((heq.eq_right_iff μ hμ _).mpr (Or.inl rfl)) (heq.deriv_sPlus_pos μ hμ) (fun z hz h0 ↦ ?_) y hy
  have hne := not_angle_eq_on_Ioo (by linarith : nPlus μ < sPlus μ + 2 * Real.pi) hz
  rcases (heq.eq_right_iff μ hμ z).mp h0 with h | h
  · exact hne.1 h
  · exact hne.2 h

lemma g_xPlus_neg_above {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y : ℝ} (hy : y ∈ Set.Ioo (nPlus μ) (sPlus μ + 2 * Real.pi)) :
    V.g μ V.xPlus y < 0 := by
  obtain ⟨h1, h2, h3⟩ := heq.fund_right μ hμ
  refine neg_on_Ioo_of_roots (g_x_cont hreg hμ _) (g_x_diff hreg hμ _) (by linarith)
    ((heq.eq_right_iff μ hμ _).mpr (Or.inr rfl)) (heq.deriv_nPlus_neg μ hμ) (fun z hz h0 ↦ ?_) y hy
  have hne := not_angle_eq_on_Ioo (by linarith) hz
  rcases (heq.eq_right_iff μ hμ z).mp h0 with h | h
  · have hper : ((sPlus μ + 2 * Real.pi : ℝ) : Real.Angle) = (sPlus μ : Real.Angle) := by simp
    exact hne.2 (h.trans hper.symm)
  · exact hne.1 h

lemma g_xPlus_neg_below {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    {μ : ℝ} (hμ : μ ∈ V.I) {y : ℝ} (hy : y ∈ Set.Ioo (nPlus μ - 2 * Real.pi) (sPlus μ)) :
    V.g μ V.xPlus y < 0 := by
  have hper := (hreg.g_periodic μ hμ V.xPlus y).symm
  rw [hper]
  exact g_xPlus_neg_above hreg heq hμ ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma deriv_eq_of_periodic {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi))
    (hdiff : ∀ y : ℝ, DifferentiableAt ℝ φ y) {y₁ y₂ : ℝ}
    (hang : (y₁ : Real.Angle) = (y₂ : Real.Angle)) :
    deriv φ y₁ = deriv φ y₂ := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hshift : y₁ = y₂ + 2 * Real.pi * (k : ℝ) := by linarith
  have heq : φ = fun t ↦ φ (t + 2 * Real.pi * (k : ℝ)) := by
    ext t
    simpa [mul_comm (2 * Real.pi) (k : ℝ)] using (hper.int_mul k t).symm
  have hd2 : HasDerivAt φ (deriv φ y₁) y₂ := by
    have hd0 : HasDerivAt φ (deriv φ y₁) (id y₂ + 2 * Real.pi * (k : ℝ)) := by
      change HasDerivAt φ (deriv φ y₁) (y₂ + 2 * Real.pi * (k : ℝ))
      rw [← hshift]
      exact (hdiff y₁).hasDerivAt
    have hc := hd0.comp y₂ ((hasDerivAt_id y₂).add_const (2 * Real.pi * (k : ℝ)))
    simpa using hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ congrFun heq t)
  exact ((hdiff y₂).hasDerivAt.unique hd2).symm

lemma deriv_shift_periodic {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {μ : ℝ} (hμ : μ ∈ V.I) (x y : ℝ) (k : ℤ) :
    deriv (V.g μ x) (y + 2 * Real.pi * k) = deriv (V.g μ x) y :=
  deriv_eq_of_periodic (hreg.g_periodic μ hμ x) (g_x_diff hreg hμ x) (by
    rw [show y + 2 * Real.pi * k = y + k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring]
    simp)

private lemma exists_angle_root_near_of_deriv_neg {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {x : ℝ} {r₁ r₂ : ℝ → ℝ} {μ₀ : ℝ} (hμ₀ : μ₀ ∈ V.I)
    (heq : ∀ μ ∈ V.I, ∀ y : ℝ, V.g μ x y = 0 ↔
      (y : Real.Angle) = (r₁ μ : Real.Angle) ∨ (y : Real.Angle) = (r₂ μ : Real.Angle))
    (hderiv₁ : deriv (V.g μ₀ x) (r₁ μ₀) < 0)
    (hderiv₂ : ∀ μ ∈ V.I, 0 < deriv (V.g μ x) (r₂ μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ ∈ V.I, |μ - μ₀| < δ →
      ∃ y ∈ Set.Ioo (r₁ μ₀ - ε) (r₁ μ₀ + ε), (y : Real.Angle) = (r₁ μ : Real.Angle) := by
  set d₀ : ℝ := deriv (V.g μ₀ x) (r₁ μ₀)
  obtain ⟨ρ, hρ, hdy⟩ := Metric.continuousOn_iff.mp hreg.g_deriv_y_contOn (μ₀, x, r₁ μ₀)
    ⟨hμ₀, mem_univ _⟩ (-d₀ / 2) (by linarith)
  let r : ℝ := min (ε / 2) (ρ / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hρ)
  have hanti₀ : StrictAntiOn (V.g μ₀ x) (Set.Icc (r₁ μ₀ - r) (r₁ μ₀ + r)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (g_x_cont hreg hμ₀ x).continuousOn ?_
    intro y hy
    have hmem : y ∈ Set.Icc (r₁ μ₀ - r) (r₁ μ₀ + r) := interior_subset hy
    have hdist : dist (μ₀, x, y) (μ₀, x, r₁ μ₀) < ρ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
      have habs : |y - r₁ μ₀| ≤ r :=
        abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hlt_rho : |y - r₁ μ₀| < ρ :=
        habs.trans_lt ((min_le_right (ε / 2) (ρ / 2)).trans_lt (by linarith))
      exact max_lt hρ (max_lt hρ hlt_rho)
    have hlt := hdy (μ₀, x, y) ⟨hμ₀, mem_univ _⟩ hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hval₀ : V.g μ₀ x (r₁ μ₀) = 0 := (heq μ₀ hμ₀ _).mpr (Or.inl rfl)
  have hgt₀ : 0 < V.g μ₀ x (r₁ μ₀ - r) := by
    rw [← hval₀]
    exact hanti₀ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hlt₀ : V.g μ₀ x (r₁ μ₀ + r) < 0 := by
    rw [← hval₀]
    exact hanti₀ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨δ₁, hδ₁, hgc₁⟩ := Metric.continuousOn_iff.mp hreg.g_contOn (μ₀, x, r₁ μ₀ - r)
    ⟨hμ₀, mem_univ _⟩ (V.g μ₀ x (r₁ μ₀ - r) / 2) (half_pos hgt₀)
  obtain ⟨δ₂, hδ₂, hgc₂⟩ := Metric.continuousOn_iff.mp hreg.g_contOn (μ₀, x, r₁ μ₀ + r)
    ⟨hμ₀, mem_univ _⟩ (-V.g μ₀ x (r₁ μ₀ + r) / 2) (by linarith)
  refine ⟨min (ρ / 2) (min δ₁ δ₂), lt_min (half_pos hρ) (lt_min hδ₁ hδ₂), fun μ hμ hμ_dist ↦ ?_⟩
  have hμ₁ : dist (μ, x, r₁ μ₀ - r) (μ₀, x, r₁ μ₀ - r) < δ₁ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
    exact max_lt (hμ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (max_lt hδ₁ hδ₁)
  have hμ₂ : dist (μ, x, r₁ μ₀ + r) (μ₀, x, r₁ μ₀ + r) < δ₂ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
    exact max_lt (hμ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (max_lt hδ₂ hδ₂)
  have hg_pos : 0 < V.g μ x (r₁ μ₀ - r) := by
    have h1 := hgc₁ (μ, x, r₁ μ₀ - r) ⟨hμ, mem_univ _⟩ hμ₁
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hg_neg : V.g μ x (r₁ μ₀ + r) < 0 := by
    have h2 := hgc₂ (μ, x, r₁ μ₀ + r) ⟨hμ, mem_univ _⟩ hμ₂
    rw [Real.dist_eq, abs_lt] at h2
    linarith
  obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc' (by linarith : r₁ μ₀ - r ≤ r₁ μ₀ + r)
    (g_x_cont hreg hμ x).continuousOn ⟨hg_neg.le, hg_pos.le⟩
  have hy_lt : y ∈ Set.Ioo (r₁ μ₀ - ε) (r₁ μ₀ + ε) := by
    have hr_le : r ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
  have hdist_y : dist (μ, x, y) (μ₀, x, r₁ μ₀) < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq]
    have habs : |y - r₁ μ₀| ≤ r :=
      abs_sub_le_iff.mpr ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
    have h1 : |μ - μ₀| < ρ := hμ_dist.trans_le ((min_le_left _ _).trans (by linarith))
    have h2 : |y - r₁ μ₀| < ρ :=
      habs.trans_lt ((min_le_right (ε / 2) (ρ / 2)).trans_lt (by linarith))
    exact max_lt h1 (max_lt hρ h2)
  have hdy_neg : deriv (V.g μ x) y < 0 := by
    have hlt := hdy (μ, x, y) ⟨hμ, mem_univ _⟩ hdist_y
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  refine ⟨y, hy_lt, ?_⟩
  rcases (heq μ hμ y).mp hy_zero with h1 | h2
  · exact h1
  · exfalso
    have hdeq := deriv_eq_of_periodic (hreg.g_periodic μ hμ x) (g_x_diff hreg hμ x) h2
    linarith [hderiv₂ μ hμ]

private lemma exists_angle_root_near_of_deriv_pos {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {x : ℝ} {r₁ r₂ : ℝ → ℝ} {μ₀ : ℝ} (hμ₀ : μ₀ ∈ V.I)
    (heq : ∀ μ ∈ V.I, ∀ y : ℝ, V.g μ x y = 0 ↔
      (y : Real.Angle) = (r₁ μ : Real.Angle) ∨ (y : Real.Angle) = (r₂ μ : Real.Angle))
    (hderiv₁ : 0 < deriv (V.g μ₀ x) (r₁ μ₀))
    (hderiv₂ : ∀ μ ∈ V.I, deriv (V.g μ x) (r₂ μ) < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ ∈ V.I, |μ - μ₀| < δ →
      ∃ y ∈ Set.Ioo (r₁ μ₀ - ε) (r₁ μ₀ + ε), (y : Real.Angle) = (r₁ μ : Real.Angle) := by
  let V' : CylinderVectorField := { V with g := fun μ x' y ↦ -V.g μ x' y }
  have hreg' : IsCylinderReg V' := by
    refine ⟨hreg.x_lt, hreg.I_nonempty, hreg.I_convex, hreg.I_int_nonempty, hreg.f_smooth,
      fun μ hμ ↦ (hreg.g_smooth μ hμ).neg, fun μ hμ x' y ↦ ?_, hreg.g_contOn.neg, ?_⟩
    · dsimp [V']; rw [hreg.g_periodic μ hμ x' y]
    · have h_eq : (fun p : ℝ × ℝ × ℝ ↦ deriv (V'.g p.1 p.2.1) p.2.2) =
          fun p : ℝ × ℝ × ℝ ↦ -deriv (V.g p.1 p.2.1) p.2.2 := by
        ext p; dsimp [V']; exact deriv.fun_neg
      rw [h_eq]; exact hreg.g_deriv_y_contOn.neg
  have hd1' : deriv (V'.g μ₀ x) (r₁ μ₀) < 0 := by
    dsimp [V']; rw [deriv.fun_neg]; linarith
  have hd2' : ∀ μ ∈ V'.I, 0 < deriv (V'.g μ x) (r₂ μ) := fun μ hμ ↦ by
    dsimp [V']; rw [deriv.fun_neg]; linarith [hderiv₂ μ hμ]
  exact exists_angle_root_near_of_deriv_neg hreg' hμ₀
    (fun μ hμ y ↦ by simpa [V'] using heq μ hμ y) hd1' hd2' hε

private lemma continuousOn_interior_root_of_deriv_neg {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {x y₀ : ℝ} {r₁ r₂ : ℝ → ℝ}
    (hmem₁ : ∀ μ ∈ V.I, y₀ < r₁ μ ∧ r₁ μ < y₀ + 2 * Real.pi)
    (heq : ∀ μ ∈ V.I, ∀ y : ℝ, V.g μ x y = 0 ↔
      (y : Real.Angle) = (r₁ μ : Real.Angle) ∨ (y : Real.Angle) = (r₂ μ : Real.Angle))
    (hd₁ : ∀ μ ∈ V.I, deriv (V.g μ x) (r₁ μ) < 0)
    (hd₂ : ∀ μ ∈ V.I, 0 < deriv (V.g μ x) (r₂ μ)) :
    ContinuousOn r₁ V.I := by
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  obtain ⟨hlo, hhi⟩ := hmem₁ μ₀ hμ₀
  let r : ℝ := min (ε / 2) (min ((r₁ μ₀ - y₀) / 2) ((y₀ + 2 * Real.pi - r₁ μ₀) / 2))
  have hr : 0 < r := lt_min (half_pos hε) (lt_min (half_pos (by linarith)) (half_pos (by linarith)))
  obtain ⟨δ, hδ, hnear⟩ :=
    exists_angle_root_near_of_deriv_neg hreg hμ₀ heq (hd₁ μ₀ hμ₀) hd₂ hr
  refine ⟨δ, hδ, fun μ hμ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  obtain ⟨y, hy_mem, hy_ang⟩ := hnear μ hμ hdist
  obtain ⟨hmlo, hmhi⟩ := hmem₁ μ hμ
  have hy_lo : y₀ < y := by
    have : r ≤ (r₁ μ₀ - y₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hy_mem.1]
  have hy_hi : y < y₀ + 2 * Real.pi := by
    have : r ≤ (y₀ + 2 * Real.pi - r₁ μ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hy_mem.2]
  have heq_y : y = r₁ μ :=
    eq_of_angle_eq_of_abs_sub_lt hy_ang (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hr_eps : r ≤ ε / 2 := min_le_left _ _
  rw [← heq_y]
  exact abs_lt.mpr ⟨by linarith [hy_mem.1, hr_eps], by linarith [hy_mem.2, hr_eps]⟩

private lemma continuousOn_lower_root_of_deriv_pos {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {x y₀ : ℝ} {r₁ r₂ : ℝ → ℝ}
    (hord : ∀ μ ∈ V.I, y₀ ≤ r₁ μ ∧ r₁ μ < r₂ μ ∧ r₂ μ < y₀ + 2 * Real.pi)
    (hr₂_cont : ContinuousOn r₂ V.I)
    (heq : ∀ μ ∈ V.I, ∀ y : ℝ, V.g μ x y = 0 ↔
      (y : Real.Angle) = (r₁ μ : Real.Angle) ∨ (y : Real.Angle) = (r₂ μ : Real.Angle))
    (hd₁ : ∀ μ ∈ V.I, 0 < deriv (V.g μ x) (r₁ μ))
    (hd₂ : ∀ μ ∈ V.I, deriv (V.g μ x) (r₂ μ) < 0) :
    ContinuousOn r₁ V.I := by
  rw [Metric.continuousOn_iff] at hr₂_cont ⊢
  intro μ₀ hμ₀ ε hε
  obtain ⟨h1, h2, h3⟩ := hord μ₀ hμ₀
  set gap : ℝ := y₀ + 2 * Real.pi - r₂ μ₀
  have hgap : 0 < gap := sub_pos.mpr h3
  let r : ℝ := min (ε / 2) (gap / 4)
  have hr : 0 < r := lt_min (half_pos hε) (by linarith)
  obtain ⟨δ₂, hδ₂, hr₂_close⟩ := hr₂_cont μ₀ hμ₀ (gap / 2) (half_pos hgap)
  obtain ⟨δ₁, hδ₁, hnear⟩ :=
    exists_angle_root_near_of_deriv_pos hreg hμ₀ heq (hd₁ μ₀ hμ₀) hd₂ hr
  refine ⟨min δ₂ δ₁, lt_min hδ₂ hδ₁, fun μ hμ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hr₂_dist := hr₂_close μ hμ (hdist.trans_le (min_le_left _ _))
  rw [Real.dist_eq, abs_lt] at hr₂_dist
  obtain ⟨y, hy_mem, hy_ang⟩ := hnear μ hμ (hdist.trans_le (min_le_right _ _))
  obtain ⟨hm1, hm2, hm3⟩ := hord μ hμ
  have hs_hi : r₁ μ < y₀ + 2 * Real.pi - gap / 2 := by linarith [hr₂_dist.2]
  have hy_lo : y₀ - r < y := by linarith [hy_mem.1]
  have hy_hi : y < r₂ μ₀ + r := by linarith [hy_mem.2]
  have hr_le : r ≤ gap / 4 := min_le_right _ _
  have heq_y : y = r₁ μ :=
    eq_of_angle_eq_of_abs_sub_lt hy_ang (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hr_eps : r ≤ ε / 2 := min_le_left _ _
  rw [← heq_y]
  exact abs_lt.mpr ⟨by linarith [hy_mem.1, hr_eps], by linarith [hy_mem.2, hr_eps]⟩

lemma continuousOn_sMinus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) :
    ContinuousOn sMinus V.I :=
  continuousOn_interior_root_of_deriv_neg hreg
    (fun μ hμ ↦ ⟨(heq.fund_left μ hμ).1.trans_lt (heq.fund_left μ hμ).2.1,
      (heq.fund_left μ hμ).2.2⟩)
    (fun μ hμ y ↦ by simpa [or_comm] using heq.eq_left_iff μ hμ y)
    heq.deriv_sMinus_neg heq.deriv_nMinus_pos

lemma continuousOn_nPlus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) :
    ContinuousOn nPlus V.I :=
  continuousOn_interior_root_of_deriv_neg hreg
    (fun μ hμ ↦ ⟨(heq.fund_right μ hμ).1.trans_lt (heq.fund_right μ hμ).2.1,
      (heq.fund_right μ hμ).2.2⟩)
    (fun μ hμ y ↦ by simpa [or_comm] using heq.eq_right_iff μ hμ y)
    heq.deriv_nPlus_neg heq.deriv_sPlus_pos

lemma continuousOn_sPlus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) :
    ContinuousOn sPlus V.I :=
  continuousOn_lower_root_of_deriv_pos hreg heq.fund_right (continuousOn_nPlus hreg heq)
    heq.eq_right_iff heq.deriv_sPlus_pos heq.deriv_nPlus_neg

lemma continuousOn_nMinus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) :
    ContinuousOn nMinus V.I :=
  continuousOn_lower_root_of_deriv_pos hreg heq.fund_left (continuousOn_sMinus hreg heq)
    heq.eq_left_iff heq.deriv_nMinus_pos heq.deriv_sMinus_neg

lemma antitoneOn_sMinus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) :
    AntitoneOn sMinus V.I := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  by_contra hnot
  have hlt : sMinus μ₁ < sMinus μ₂ := not_le.mp hnot
  obtain ⟨hm1, _, _⟩ := heq.fund_left μ₁ hμ₁
  obtain ⟨_, _, hm3'⟩ := heq.fund_left μ₂ hμ₂
  have hg_neg : V.g μ₁ V.xMinus (sMinus μ₂) < 0 :=
    g_xMinus_neg_above hreg heq hμ₁ ⟨hlt, by linarith⟩
  have hg_zero : V.g μ₂ V.xMinus (sMinus μ₂) = 0 :=
    (heq.eq_left_iff μ₂ hμ₂ _).mpr (Or.inr rfl)
  have hanti := hmono V.xMinus ⟨le_rfl, hreg.x_lt.le⟩ (sMinus μ₂) hμ₁ hμ₂ hle
  linarith

lemma monotoneOn_sPlus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) :
    MonotoneOn sPlus V.I := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  by_contra hnot
  have hlt : sPlus μ₂ < sPlus μ₁ := not_le.mp hnot
  obtain ⟨_, _, hm3⟩ := heq.fund_right μ₁ hμ₁
  obtain ⟨hm1', _, _⟩ := heq.fund_right μ₂ hμ₂
  have hg_neg : V.g μ₁ V.xPlus (sPlus μ₂) < 0 :=
    g_xPlus_neg_below hreg heq hμ₁ ⟨by linarith, hlt⟩
  have hg_zero : V.g μ₂ V.xPlus (sPlus μ₂) = 0 :=
    (heq.eq_right_iff μ₂ hμ₂ _).mpr (Or.inl rfl)
  have hanti := hmono V.xPlus ⟨hreg.x_lt.le, le_rfl⟩ (sPlus μ₂) hμ₁ hμ₂ hle
  linarith

lemma monotoneOn_nMinus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) :
    MonotoneOn nMinus V.I := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  by_contra hnot
  have hlt : nMinus μ₂ < nMinus μ₁ := not_le.mp hnot
  obtain ⟨_, _, hm3⟩ := heq.fund_left μ₁ hμ₁
  obtain ⟨hm1', _, _⟩ := heq.fund_left μ₂ hμ₂
  have hg_neg : V.g μ₁ V.xMinus (nMinus μ₂) < 0 :=
    g_xMinus_neg_below hreg heq hμ₁ ⟨by linarith, hlt⟩
  have hg_zero : V.g μ₂ V.xMinus (nMinus μ₂) = 0 :=
    (heq.eq_left_iff μ₂ hμ₂ _).mpr (Or.inl rfl)
  have hanti := hmono V.xMinus ⟨le_rfl, hreg.x_lt.le⟩ (nMinus μ₂) hμ₁ hμ₂ hle
  linarith

lemma antitoneOn_nPlus {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) :
    AntitoneOn nPlus V.I := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  by_contra hnot
  have hlt : nPlus μ₁ < nPlus μ₂ := not_le.mp hnot
  obtain ⟨hm1, _, _⟩ := heq.fund_right μ₁ hμ₁
  obtain ⟨_, _, hm3'⟩ := heq.fund_right μ₂ hμ₂
  have hg_neg : V.g μ₁ V.xPlus (nPlus μ₂) < 0 :=
    g_xPlus_neg_above hreg heq hμ₁ ⟨hlt, by linarith⟩
  have hg_zero : V.g μ₂ V.xPlus (nPlus μ₂) = 0 :=
    (heq.eq_right_iff μ₂ hμ₂ _).mpr (Or.inr rfl)
  have hanti := hmono V.xPlus ⟨hreg.x_lt.le, le_rfl⟩ (nPlus μ₂) hμ₁ hμ₂ hle
  linarith

/-- Pointwise limit of uniformly locally bounded ODE solutions solves the limiting ODE. -/
theorem orbit_of_tendsto_ode {g : ℝ → ℝ → ℝ → ℝ} {S : Set ℝ} {xFlow : ℝ → ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) (S ×ˢ Set.univ))
    (hx_cont : Continuous xFlow) {μ : ℕ → ℝ} {μ₀ : ℝ}
    (hμ_mem : ∀ n : ℕ, μ n ∈ S) (hμ₀_mem : μ₀ ∈ S)
    (hμ_lim : Tendsto μ atTop (𝓝 μ₀))
    {y : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
    (hy_deriv : ∀ n : ℕ, ∀ τ : ℝ, HasDerivAt (y n) (g (μ n) (xFlow τ) (y n τ)) τ)
    (hy_lim : ∀ τ : ℝ, Tendsto (fun n ↦ y n τ) atTop (𝓝 (L τ)))
    (hy_bdd : ∀ a b : ℝ, a ≤ b → ∃ B : ℝ, ∀ n : ℕ, ∀ τ ∈ Set.Icc a b, |y n τ| ≤ B) :
    ∀ τ : ℝ, HasDerivAt L (g μ₀ (xFlow τ) (L τ)) τ := by
  have hcompact_Icc : ∀ a b : ℝ, a ≤ b → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n : ℕ, ∀ t ∈ Set.Icc a b, |g (μ n) (xFlow t) (y n t)| ≤ M := by
    intro a b hab
    obtain ⟨B, hB⟩ := hy_bdd a b hab
    let Kμ : Set ℝ := insert μ₀ (Set.range μ)
    have hKμ : IsCompact Kμ := hμ_lim.isCompact_insert_range
    have hKx : IsCompact (xFlow '' Set.Icc a b) := isCompact_Icc.image hx_cont
    have hKy : IsCompact (Set.Icc (-B) B) := isCompact_Icc
    have hK : IsCompact (Kμ ×ˢ ((xFlow '' Set.Icc a b) ×ˢ Set.Icc (-B) B)) :=
      hKμ.prod (hKx.prod hKy)
    have hK_sub : Kμ ×ˢ ((xFlow '' Set.Icc a b) ×ˢ Set.Icc (-B) B) ⊆ S ×ˢ Set.univ := by
      rintro ⟨m, x, z⟩ ⟨hm, _⟩
      refine ⟨?_, mem_univ _⟩
      rcases hm with rfl | ⟨n, rfl⟩
      · exact hμ₀_mem
      · exact hμ_mem n
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg_cont.mono hK_sub)
    refine ⟨max M 0, le_max_right M 0, fun n t ht ↦ ?_⟩
    have hpt : (μ n, xFlow t, y n t) ∈ Kμ ×ˢ ((xFlow '' Set.Icc a b) ×ˢ Set.Icc (-B) B) := by
      refine ⟨Or.inr ⟨n, rfl⟩, ⟨t, ht, rfl⟩, ?_⟩
      exact abs_le.mp (hB n t ht)
    simpa only [Real.norm_eq_abs] using (hM (μ n, xFlow t, y n t) hpt).trans (le_max_left M 0)
  have hL_cont : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro τ₀
    obtain ⟨M, hM0, hM⟩ := hcompact_Icc (τ₀ - 1) (τ₀ + 1) (by linarith)
    have hlip : ∀ t₁ ∈ Set.Icc (τ₀ - 1) (τ₀ + 1), ∀ t₂ ∈ Set.Icc (τ₀ - 1) (τ₀ + 1),
        |L t₂ - L t₁| ≤ M * |t₂ - t₁| := by
      intro t₁ ht₁ t₂ ht₂
      have h_yn : ∀ n : ℕ, |y n t₂ - y n t₁| ≤ M * |t₂ - t₁| := fun n ↦ by
        have hcont_g : Continuous (fun t ↦ g (μ n) (xFlow t) (y n t)) := by
          have hyn_cont : Continuous (y n) :=
            continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv n t).continuousAt
          exact hg_cont.comp_continuous (continuous_const.prodMk (hx_cont.prodMk hyn_cont))
            (fun t ↦ ⟨hμ_mem n, mem_univ _⟩)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := t₁) (b := t₂) (f := y n) (f' := fun t ↦ g (μ n) (xFlow t) (y n t))
          (fun t _ ↦ hy_deriv n t) (hcont_g.intervalIntegrable t₁ t₂)
        rw [← hftc, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have ht_mem : t ∈ Set.Icc (τ₀ - 1) (τ₀ + 1) :=
          Set.uIcc_subset_Icc ht₁ ht₂ (Set.uIoc_subset_uIcc ht)
        simpa only [Real.norm_eq_abs] using hM n t ht_mem
      have htend : Tendsto (fun n ↦ |y n t₂ - y n t₁|) atTop (𝓝 |L t₂ - L t₁|) :=
        ((hy_lim t₂).sub (hy_lim t₁)).abs
      exact le_of_tendsto htend (Eventually.of_forall h_yn)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / (M + 1)), lt_min (by norm_num) (div_pos hε (by linarith)),
      fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have ht_mem : t ∈ Set.Icc (τ₀ - 1) (τ₀ + 1) := by
      have h1 : |t - τ₀| < 1 / 2 := ht.trans_le (min_le_left _ _)
      rw [abs_lt] at h1
      exact ⟨by linarith, by linarith⟩
    have hlt_eps : |t - τ₀| < ε / (M + 1) := ht.trans_le (min_le_right _ _)
    have hbd := hlip τ₀ ⟨by linarith, by linarith⟩ t ht_mem
    have hmul : M * |t - τ₀| < ε := by
      calc
        M * |t - τ₀| ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hlt_eps.le hM0
        _ < (M + 1) * (ε / (M + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
        _ = ε := mul_div_cancel₀ ε (by linarith)
    exact hbd.trans_lt hmul
  have hgL_cont : Continuous (fun s ↦ g μ₀ (xFlow s) (L s)) :=
    hg_cont.comp_continuous (continuous_const.prodMk (hx_cont.prodMk hL_cont))
      (fun s ↦ ⟨hμ₀_mem, mem_univ _⟩)
  have hL_int_le : ∀ a b : ℝ, a ≤ b →
      L b - L a = ∫ s in a..b, g μ₀ (xFlow s) (L s) := by
    intro a b hab
    obtain ⟨M, _, hM⟩ := hcompact_Icc a b hab
    have hcont_g : ∀ n : ℕ, Continuous (fun s ↦ g (μ n) (xFlow s) (y n s)) := fun n ↦ by
      have hyn_cont : Continuous (y n) :=
        continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv n t).continuousAt
      exact hg_cont.comp_continuous (continuous_const.prodMk (hx_cont.prodMk hyn_cont))
        (fun t ↦ ⟨hμ_mem n, mem_univ _⟩)
    have h_eq : ∀ n : ℕ, y n b - y n a = ∫ s in Set.Ioc a b, g (μ n) (xFlow s) (y n s) := by
      intro n
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := a) (b := b) (f := y n) (f' := fun t ↦ g (μ n) (xFlow t) (y n t))
        (fun t _ ↦ hy_deriv n t) ((hcont_g n).intervalIntegrable a b)
      rw [intervalIntegral.integral_of_le hab] at hftc
      exact hftc.symm
    have htend_int : Tendsto (fun n ↦ ∫ s in Set.Ioc a b, g (μ n) (xFlow s) (y n s)) atTop
        (𝓝 (∫ s in Set.Ioc a b, g μ₀ (xFlow s) (L s))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_ ?_ ?_ ?_
      · exact fun n ↦ (hcont_g n).aestronglyMeasurable.restrict
      · exact (integrableOn_const (hs := by simp)).integrable
      · refine fun n ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simpa only [Real.norm_eq_abs] using hM n s (Ioc_subset_Icc_self hs)
      · refine Eventually.of_forall fun s ↦ ?_
        have hpt : Tendsto (fun n ↦ (μ n, xFlow s, y n s)) atTop
            (𝓝[S ×ˢ Set.univ] (μ₀, xFlow s, L s)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              simpa only [← nhds_prod_eq] using
                hμ_lim.prodMk ((tendsto_const_nhds (x := xFlow s)).prodMk (hy_lim s)))
            (Eventually.of_forall fun n ↦ ⟨hμ_mem n, mem_univ _⟩)
        exact (hg_cont (μ₀, xFlow s, L s) ⟨hμ₀_mem, mem_univ _⟩).tendsto.comp hpt
    have htend_lhs : Tendsto (fun n ↦ y n b - y n a) atTop (𝓝 (L b - L a)) :=
      (hy_lim b).sub (hy_lim a)
    have htend_rhs : Tendsto (fun n ↦ y n b - y n a) atTop
        (𝓝 (∫ s in Set.Ioc a b, g μ₀ (xFlow s) (L s))) := by
      simpa only [h_eq] using htend_int
    rw [intervalIntegral.integral_of_le hab]
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have hL_eq : ∀ τ : ℝ, L τ = L 0 + ∫ s in (0 : ℝ)..τ, g μ₀ (xFlow s) (L s) := by
    intro τ
    rcases le_total 0 τ with hle | hle
    · linarith [hL_int_le 0 τ hle]
    · have h0 := hL_int_le τ 0 hle
      rw [intervalIntegral.integral_symm (μ := volume) 0 τ] at h0
      linarith
  intro τ
  have hd := ((hgL_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt).const_add (L 0)
  have heq : (fun t ↦ L 0 + ∫ s in (0 : ℝ)..t, g μ₀ (xFlow s) (L s)) = L := by
    ext t; exact (hL_eq t).symm
  rwa [heq] at hd

end

end Papers.arxiv_2112_00073
