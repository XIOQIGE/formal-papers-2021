module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A Generalized
   Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems", arXiv:2102.11383,
   https://arxiv.org/abs/2102.11383, DOI: https://doi.org/10.1016/j.jcp.2022.111160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical PDE Benchmarks for Generalized Eulerian–Lagrangian Discontinuous Galerkin

This module formalizes under standard Lean axioms the exact partial differential equation
solutions, mesh and adjoint velocity perturbations, inflow boundary traces, divergence-free flow
symmetries, and initial profiles for the generalized Eulerian–Lagrangian discontinuous Galerkin
(GEL DG) benchmark suite:

1. **Constant-coefficient 1D transport**: sinusoidal wave `constCoeffSinSol` solving `u_t + u_x = 0`
   on `ℝ × ℝ`, mesh and adjoint velocity profiles (`perturbedMeshVel`, `exactUnitMeshVel`,
   `frozenUnitAdjointVel`, `perturbedAdjointVel`) with upstream cell-width positivity for
   `dt < 1 / 2` (sharp at `dt = 1 / 2`), and step initial datum `stepInitialSol` on `[0, 90]`.
2. **Variable-coefficient 1D conservative transport**: smooth positive solution `varCoeffSinSol` to
   `u_t + (sin(x) u)_x = 0` with `u(x, 0) = 1`, strict bounds `exp(-|t|) ≤ cosh t + sinh t cos x ≤
   exp |t|`, sharp range `[exp(-|t|), exp |t|]` attained at `x = 0, π` (violating `u ≤ 1` for
   `t ≠ 0` while preserving `u > 0`), trigonometric characteristic formula, and inflow trace at
   `x = π / 2`.
3. **Swirling 2D deformation flow and cosine bell**: planar velocity (`swirlingTimeFactor`,
   `swirlingVelX`, `swirlingVelY`) on `[-π, π]²`, exact incompressibility `∂_x v_x + ∂_y v_y = 0`,
   boundary no-flow, time-reversal `g(T - t) = -g(t)`, zero net phase over `[0, T]`, full-period
   return `u(x, y, T) = u(x, y, 0)`, and continuous cosine bell (`cosineBellRadius`,
   `cosineBellInit`).

## Main declarations

* **Constant-coefficient transport and parameter families**: `constCoeffSinSol`,
  `constCoeffSinSol_zero`, `constCoeffSinSol_periodic`, `constCoeffSinSol_mem_Icc`,
  `hasDerivAt_constCoeffSinSol_time`, `hasDerivAt_constCoeffSinSol_space`,
  `constCoeffSinSol_transport_pde`, `perturbedMeshVel`, `exactUnitMeshVel`, `frozenUnitAdjointVel`,
  `perturbedAdjointVel`, `perturbedMeshVel_periodic`, `abs_one_sub_perturbedMeshVel_le`,
  `perturbedMeshVel_upstreamWidth_pos`, `perturbedMeshVel_upstreamWidth_half_eq_zero`,
  `stepInitialSol`, `stepInitialSol_mem_Icc`, `integral_stepInitialSol_zero_ninety`.
* **Variable-coefficient conservative transport**: `varCoeffSinSol`,
  `exp_neg_abs_le_cosh_add_sinh_mul_cos`, `cosh_add_sinh_mul_cos_le_exp_abs`,
  `cosh_add_sinh_mul_cos_pos`, `varCoeffSinSol_zero`, `varCoeffSinSol_pos`,
  `varCoeffSinSol_periodic`, `exp_neg_abs_le_varCoeffSinSol`, `varCoeffSinSol_le_exp_abs`,
  `exists_varCoeffSinSol_gt_one_of_ne_zero`, `hasDerivAt_varCoeffSinSol_time`,
  `hasDerivAt_sin_mul_varCoeffSinSol_space`, `varCoeffSinSol_transport_pde`,
  `sin_two_mul_arctan_div_sin_eq_varCoeffSinSol`, `varCoeffSinSol_pi_div_two_eq_inv_cosh`,
  `varCoeffSinSol_pi_div_two_eq_sin_two_arctan`.
* **Swirling deformation flow and cosine bell**: `swirlingTimeFactor`, `swirlingCumPhase`,
  `swirlingVelX`, `swirlingVelY`, `swirlingVel_divergence_free`, `swirlingVelX_neg_pi`,
  `swirlingVelX_pi`, `swirlingVelY_neg_pi`, `swirlingVelY_pi`, `swirlingTimeFactor_sub_self`,
  `integral_swirlingTimeFactor_zero_self`, `swirling_phase_transport_return`,
  `swirlingCumPhase_transport_return`, `cosineBellRadius`, `cosineBellInit`,
  `cosineBellInit_nonneg`, `cosineBellInit_le`, `cosineBellInit_center`,
  `cosineBellInit_of_le_radius`, `continuous_cosineBellInit`.

## Source correspondence

* `numerical_1.tex` (`arXiv:2102.11383v1`), Section 5
  (`\label{section:numerical}`):
  - Example 5.1 (`numerical_1.tex:10–34, 120–128`,
    `\label{eqn:transport with constant coefficient}`, `\label{The related parameters settings}`,
    `\label{eqn: initail step function}`): `constCoeffSinSol`, `constCoeffSinSol_transport_pde`,
    `perturbedMeshVel`, `exactUnitMeshVel`, `frozenUnitAdjointVel`, `perturbedAdjointVel`,
    `perturbedMeshVel_upstreamWidth_pos`, `stepInitialSol`, `integral_stepInitialSol_zero_ninety`.
  - Example 5.2 (`numerical_1.tex:304–348`,
    `\label{eqn: 1D transport equation with variable coefficients}`, `\label{eqn:1d}`,
    `\label{The related parameters settings for example2}`, and Remark 4.3 in
    `algorithm_Q1.tex:1393–1396`): `varCoeffSinSol`, `exp_neg_abs_le_cosh_add_sinh_mul_cos`,
    `cosh_add_sinh_mul_cos_pos`, `exp_neg_abs_le_varCoeffSinSol`, `varCoeffSinSol_le_exp_abs`,
    `exists_varCoeffSinSol_gt_one_of_ne_zero`, `varCoeffSinSol_transport_pde`,
    `sin_two_mul_arctan_div_sin_eq_varCoeffSinSol`, `varCoeffSinSol_pi_div_two_eq_sin_two_arctan`.
  - Example 5.3 (`numerical_1.tex:728–745`, `\label{swirling deformation}`, `\label{cosine bell}`):
    `swirlingTimeFactor`, `swirlingVelX`, `swirlingVelY`, `swirlingVel_divergence_free`,
    `swirlingVelX_neg_pi`, `swirlingVelX_pi`, `swirlingVelY_neg_pi`, `swirlingVelY_pi`,
    `swirlingTimeFactor_sub_self`, `integral_swirlingTimeFactor_zero_self`,
    `swirling_phase_transport_return`, `cosineBellRadius`, `cosineBellInit`,
    `cosineBellInit_nonneg`, `cosineBellInit_le`, `cosineBellInit_center`,
    `cosineBellInit_of_le_radius`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_11383

/-! ### One-dimensional constant-coefficient transport and perturbed velocity families -/

section ConstCoeffTransport

/-- Exact sinusoidal travelling-wave solution `u(x, t) = sin(x - t)` of `u_t + u_x = 0`. -/
noncomputable def constCoeffSinSol (x t : ℝ) : ℝ := Real.sin (x - t)
theorem constCoeffSinSol_def : constCoeffSinSol = fun x t ↦ Real.sin (x - t) := rfl
@[grind =] theorem constCoeffSinSol_apply (x t : ℝ) : constCoeffSinSol x t = Real.sin (x - t) := rfl

/-- At `t = 0`, `constCoeffSinSol` reduces to `sin x`. -/
@[simp, grind =] theorem constCoeffSinSol_zero (x : ℝ) : constCoeffSinSol x 0 = Real.sin x := by
  simp [constCoeffSinSol_apply]

/-- For every fixed time `t`, `x ↦ constCoeffSinSol x t` is `2π`-periodic. -/
theorem constCoeffSinSol_periodic (t : ℝ) :
    Function.Periodic (fun x ↦ constCoeffSinSol x t) (2 * Real.pi) := fun x ↦ by
  dsimp only
  rw [constCoeffSinSol_apply, constCoeffSinSol_apply,
    show x + 2 * Real.pi - t = x - t + 2 * Real.pi by ring]
  exact Real.sin_periodic (x - t)

/-- `constCoeffSinSol x t` takes values in `[-1, 1]` for all `(x, t) ∈ ℝ × ℝ`. -/
theorem constCoeffSinSol_mem_Icc (x t : ℝ) : constCoeffSinSol x t ∈ Set.Icc (-1) 1 :=
  ⟨Real.neg_one_le_sin (x - t), Real.sin_le_one (x - t)⟩

/-- Time derivative of `constCoeffSinSol` at `(x, t)`. -/
theorem hasDerivAt_constCoeffSinSol_time (x t : ℝ) :
    HasDerivAt (fun τ ↦ constCoeffSinSol x τ) (-Real.cos (x - t)) t := by
  convert ((hasDerivAt_id t).const_sub x).sin using 1
  · rfl
  · simp only [id_eq]; ring

/-- Spatial derivative of `constCoeffSinSol` at `(x, t)`. -/
theorem hasDerivAt_constCoeffSinSol_space (x t : ℝ) :
    HasDerivAt (fun y ↦ constCoeffSinSol y t) (Real.cos (x - t)) x := by
  convert ((hasDerivAt_id x).sub_const t).sin using 1
  · rfl
  · simp only [id_eq]; ring

/-- Explicit `deriv` formula in time for `constCoeffSinSol`. -/
theorem deriv_constCoeffSinSol_time (x t : ℝ) :
    deriv (fun τ ↦ constCoeffSinSol x τ) t = -Real.cos (x - t) :=
  (hasDerivAt_constCoeffSinSol_time x t).deriv
/-- Explicit `deriv` formula in space for `constCoeffSinSol`. -/
theorem deriv_constCoeffSinSol_space (x t : ℝ) :
    deriv (fun y ↦ constCoeffSinSol y t) x = Real.cos (x - t) :=
  (hasDerivAt_constCoeffSinSol_space x t).deriv

/-- `constCoeffSinSol` satisfies `∂_t u(x, t) + ∂_x u(x, t) = 0` everywhere on `ℝ × ℝ`. -/
theorem constCoeffSinSol_transport_pde (x t : ℝ) :
    deriv (fun τ ↦ constCoeffSinSol x τ) t + deriv (fun y ↦ constCoeffSinSol y t) x = 0 := by
  rw [deriv_constCoeffSinSol_time, deriv_constCoeffSinSol_space]; ring

/-- Spatially perturbed cell-interface mesh velocity `ν(x) = 1 + sin(x) Δx`. -/
noncomputable def perturbedMeshVel (dx x : ℝ) : ℝ := 1 + Real.sin x * dx
theorem perturbedMeshVel_def (dx : ℝ) : perturbedMeshVel dx = fun x ↦ 1 + Real.sin x * dx := rfl
@[grind =]
theorem perturbedMeshVel_apply (dx x : ℝ) : perturbedMeshVel dx x = 1 + Real.sin x * dx := rfl
/-- Exact unit cell-interface mesh velocity `ν(x) = 1`. -/
def exactUnitMeshVel : ℝ → ℝ := fun _ ↦ 1
theorem exactUnitMeshVel_def : exactUnitMeshVel = fun _ ↦ 1 := rfl
@[simp, grind =] theorem exactUnitMeshVel_apply (x : ℝ) : exactUnitMeshVel x = 1 := rfl
/-- Frozen unit cell-centered adjoint velocity `α(x_j) = 1`. -/
def frozenUnitAdjointVel : ℝ → ℝ := fun _ ↦ 1
theorem frozenUnitAdjointVel_def : frozenUnitAdjointVel = fun _ ↦ 1 := rfl
@[simp, grind =] theorem frozenUnitAdjointVel_apply (xj : ℝ) : frozenUnitAdjointVel xj = 1 := rfl
/-- Perturbed cell-centered adjoint velocity `α(x_j) = 1 + sin(x_j) Δx`. -/
noncomputable def perturbedAdjointVel (dx xj : ℝ) : ℝ := 1 + Real.sin xj * dx
theorem perturbedAdjointVel_def (dx : ℝ) :
    perturbedAdjointVel dx = fun xj ↦ 1 + Real.sin xj * dx := rfl
@[grind =] theorem perturbedAdjointVel_apply (dx xj : ℝ) :
    perturbedAdjointVel dx xj = 1 + Real.sin xj * dx := rfl
/-- `perturbedAdjointVel` shares the same profile formula as `perturbedMeshVel`. -/
theorem perturbedAdjointVel_eq_perturbedMeshVel (dx xj : ℝ) :
    perturbedAdjointVel dx xj = perturbedMeshVel dx xj := rfl

/-- `perturbedMeshVel dx` is `2π`-periodic in space for every mesh spacing `dx`. -/
theorem perturbedMeshVel_periodic (dx : ℝ) :
    Function.Periodic (perturbedMeshVel dx) (2 * Real.pi) := fun x ↦ by
  rw [perturbedMeshVel_apply, perturbedMeshVel_apply, Real.sin_periodic x]
/-- Pointwise perturbation bound `|1 - perturbedMeshVel dx x| ≤ |dx|`. -/
theorem abs_one_sub_perturbedMeshVel_le (dx x : ℝ) : |1 - perturbedMeshVel dx x| ≤ |dx| := by
  rw [perturbedMeshVel_apply, show 1 - (1 + Real.sin x * dx) = -(Real.sin x * dx) by ring,
    abs_neg, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg dx) (Real.abs_sin_le_one x)
/-- Symmetric perturbation bound `|perturbedMeshVel dx x - 1| ≤ |dx|`. -/
theorem abs_perturbedMeshVel_sub_one_le (dx x : ℝ) : |perturbedMeshVel dx x - 1| ≤ |dx| := by
  rw [abs_sub_comm]; exact abs_one_sub_perturbedMeshVel_le dx x

/-- Strict positivity of the dynamic upstream cell width
`dx + (perturbedMeshVel dx xL - perturbedMeshVel dx xR) * dt` for `0 < dx` and `0 ≤ dt < 1 / 2`. -/
theorem perturbedMeshVel_upstreamWidth_pos {dx dt : ℝ} (xL xR : ℝ)
    (hdx : 0 < dx) (hdt₀ : 0 ≤ dt) (hdt : dt < 1 / 2) :
    0 < dx + (perturbedMeshVel dx xL - perturbedMeshVel dx xR) * dt := by
  simp only [perturbedMeshVel_apply]
  have hdiff : -2 ≤ Real.sin xL - Real.sin xR := by
    linarith [Real.neg_one_le_sin xL, Real.sin_le_one xR]
  have hmul : -2 * (dx * dt) ≤ (Real.sin xL - Real.sin xR) * (dx * dt) :=
    mul_le_mul_of_nonneg_right hdiff (mul_nonneg hdx.le hdt₀)
  have hrem : 0 < dx * (1 - 2 * dt) := mul_pos hdx (by linarith)
  linarith

/-- Sharpness of `dt < 1 / 2`: at `dt = 1 / 2`, `xL = -π / 2`, and `xR = π / 2`, the upstream
cell width vanishes. -/
theorem perturbedMeshVel_upstreamWidth_half_eq_zero (dx : ℝ) :
    dx + (perturbedMeshVel dx (-Real.pi / 2) - perturbedMeshVel dx (Real.pi / 2)) * (1 / 2) =
      0 := by
  simp only [perturbedMeshVel_apply, neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring

/-- Discontinuous step-function initial profile equal to `1` on `(2, 7)` and `0` elsewhere. -/
noncomputable def stepInitialSol (x : ℝ) : ℝ := if 2 < x ∧ x < 7 then 1 else 0
theorem stepInitialSol_def : stepInitialSol = fun x ↦ if 2 < x ∧ x < 7 then 1 else 0 := rfl
@[grind =]
theorem stepInitialSol_apply (x : ℝ) : stepInitialSol x = if 2 < x ∧ x < 7 then 1 else 0 := rfl

/-- Indicator-function representation of `stepInitialSol` on `(2, 7)`. -/
theorem stepInitialSol_eq_indicator :
    stepInitialSol = Set.indicator (Set.Ioo 2 7) (fun _ ↦ (1 : ℝ)) := by
  ext x; simp [stepInitialSol_apply, Set.indicator, Set.mem_Ioo]

/-- `stepInitialSol` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem stepInitialSol_mem_Icc (x : ℝ) : stepInitialSol x ∈ Set.Icc 0 1 := by
  rw [stepInitialSol_apply]; split_ifs <;> constructor <;> norm_num

/-- `stepInitialSol` attains `0` at `x = 0`. -/
@[simp, grind =]
theorem stepInitialSol_zero : stepInitialSol 0 = 0 := by simp [stepInitialSol_apply]
/-- `stepInitialSol` attains `1` at `x = 4 ∈ (2, 7)`. -/
@[simp, grind =] theorem stepInitialSol_four : stepInitialSol 4 = 1 := by
  rw [stepInitialSol_apply]; norm_num

/-- `stepInitialSol` is interval-integrable on `[a, b]` for all `a, b : ℝ`. -/
theorem intervalIntegrable_stepInitialSol (a b : ℝ) :
    IntervalIntegrable stepInitialSol MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun _ ↦ (1 : ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  rw [stepInitialSol_eq_indicator, IntervalIntegrable]
  exact ⟨hc.1.indicator measurableSet_Ioo, hc.2.indicator measurableSet_Ioo⟩

/-- Exact total mass of `stepInitialSol` over `[0, 90]`. -/
theorem integral_stepInitialSol_zero_ninety : ∫ x in (0 : ℝ)..90, stepInitialSol x = 5 := by
  rw [stepInitialSol_eq_indicator, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.setIntegral_indicator measurableSet_Ioo]
  have hinter : Set.Ioc (0 : ℝ) 90 ∩ Set.Ioo 2 7 = Set.Ioo 2 7 :=
    Set.inter_eq_right.mpr fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hinter]; simp; norm_num

end ConstCoeffTransport

/-! ### One-dimensional variable-coefficient conservative transport `u_t + (sin(x) u)_x = 0` -/

section VarCoeffTransport

/-- Global smooth exact solution `u(x, t) = (cosh t + sinh t cos x)⁻¹` of
`u_t + (sin(x) u)_x = 0` with `u(x, 0) = 1`. -/
noncomputable def varCoeffSinSol (x t : ℝ) : ℝ := (Real.cosh t + Real.sinh t * Real.cos x)⁻¹
theorem varCoeffSinSol_def :
    varCoeffSinSol = fun x t ↦ (Real.cosh t + Real.sinh t * Real.cos x)⁻¹ := rfl
@[grind =] theorem varCoeffSinSol_apply (x t : ℝ) :
    varCoeffSinSol x t = (Real.cosh t + Real.sinh t * Real.cos x)⁻¹ := rfl

private lemma cosh_add_sinh_mul_cos_eq_convex (x t : ℝ) :
    Real.cosh t + Real.sinh t * Real.cos x =
      (1 + Real.cos x) / 2 * Real.exp t + (1 - Real.cos x) / 2 * Real.exp (-t) := by
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- Uniform positive lower bound `exp(-|t|) ≤ cosh t + sinh t cos x` for all `(x, t) ∈ ℝ × ℝ`. -/
theorem exp_neg_abs_le_cosh_add_sinh_mul_cos (x t : ℝ) :
    Real.exp (-|t|) ≤ Real.cosh t + Real.sinh t * Real.cos x := by
  rw [cosh_add_sinh_mul_cos_eq_convex]
  have h1 : 0 ≤ (1 + Real.cos x) / 2 := by linarith [Real.neg_one_le_cos x]
  have h2 : 0 ≤ (1 - Real.cos x) / 2 := by linarith [Real.cos_le_one x]
  have hexp1 : Real.exp (-|t|) ≤ Real.exp t := Real.exp_le_exp.mpr (neg_abs_le t)
  have hexp2 : Real.exp (-|t|) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [le_abs_self t])
  nlinarith

/-- Uniform upper bound `cosh t + sinh t cos x ≤ exp |t|` for all `(x, t) ∈ ℝ × ℝ`. -/
theorem cosh_add_sinh_mul_cos_le_exp_abs (x t : ℝ) :
    Real.cosh t + Real.sinh t * Real.cos x ≤ Real.exp |t| := by
  rw [cosh_add_sinh_mul_cos_eq_convex]
  have h1 : 0 ≤ (1 + Real.cos x) / 2 := by linarith [Real.neg_one_le_cos x]
  have h2 : 0 ≤ (1 - Real.cos x) / 2 := by linarith [Real.cos_le_one x]
  have hexp1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have hexp2 : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
  nlinarith

/-- Strict positivity `0 < cosh t + sinh t cos x` for all `(x, t) ∈ ℝ × ℝ`. -/
theorem cosh_add_sinh_mul_cos_pos (x t : ℝ) : 0 < Real.cosh t + Real.sinh t * Real.cos x :=
  (Real.exp_pos (-|t|)).trans_le (exp_neg_abs_le_cosh_add_sinh_mul_cos x t)

/-- At `t = 0`, `varCoeffSinSol x 0 = 1` for every `x : ℝ`. -/
@[simp, grind =] theorem varCoeffSinSol_zero (x : ℝ) : varCoeffSinSol x 0 = 1 := by
  simp [varCoeffSinSol_apply]
/-- Strict positivity `0 < varCoeffSinSol x t` everywhere on `ℝ × ℝ`. -/
theorem varCoeffSinSol_pos (x t : ℝ) : 0 < varCoeffSinSol x t :=
  inv_pos.mpr (cosh_add_sinh_mul_cos_pos x t)
/-- Spatial `2π`-periodicity of `varCoeffSinSol` at every time `t : ℝ`. -/
theorem varCoeffSinSol_periodic (t : ℝ) :
    Function.Periodic (fun x ↦ varCoeffSinSol x t) (2 * Real.pi) := fun x ↦ by
  dsimp only; rw [varCoeffSinSol_apply, varCoeffSinSol_apply, Real.cos_periodic x]

/-- Sharp global lower bound `exp(-|t|) ≤ varCoeffSinSol x t`. -/
theorem exp_neg_abs_le_varCoeffSinSol (x t : ℝ) : Real.exp (-|t|) ≤ varCoeffSinSol x t := by
  rw [varCoeffSinSol_apply, Real.exp_neg]
  exact inv_anti₀ (cosh_add_sinh_mul_cos_pos x t) (cosh_add_sinh_mul_cos_le_exp_abs x t)
/-- Sharp global upper bound `varCoeffSinSol x t ≤ exp |t|`. -/
theorem varCoeffSinSol_le_exp_abs (x t : ℝ) : varCoeffSinSol x t ≤ Real.exp |t| := by
  have h := inv_anti₀ (Real.exp_pos (-|t|)) (exp_neg_abs_le_cosh_add_sinh_mul_cos x t)
  rwa [Real.exp_neg, inv_inv, ← varCoeffSinSol_apply] at h

/-- Evaluation of `varCoeffSinSol` at `x = 0`: `u(0, t) = exp(-t)`. -/
@[simp, grind =]
theorem varCoeffSinSol_zero_space (t : ℝ) : varCoeffSinSol 0 t = Real.exp (-t) := by
  rw [varCoeffSinSol_apply, Real.cos_zero, mul_one, Real.cosh_add_sinh, ← Real.exp_neg]
/-- Evaluation of `varCoeffSinSol` at `x = π`: `u(π, t) = exp t`. -/
@[simp, grind =]
theorem varCoeffSinSol_pi_space (t : ℝ) : varCoeffSinSol Real.pi t = Real.exp t := by
  rw [varCoeffSinSol_apply, Real.cos_pi, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh,
    Real.exp_neg, inv_inv]

/-- Attainment of the upper bound `exp |t|` across `x = 0` and `x = π`. -/
theorem max_varCoeffSinSol_zero_pi (t : ℝ) :
    max (varCoeffSinSol 0 t) (varCoeffSinSol Real.pi t) = Real.exp |t| := by
  rw [varCoeffSinSol_zero_space, varCoeffSinSol_pi_space]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos ht, max_eq_left (Real.exp_le_exp.mpr (by linarith))]

/-- For every `t ≠ 0`, `varCoeffSinSol` strictly exceeds its initial maximum `1` on `[0, 2π]`,
showing that conservative variable-coefficient transport violates `u(x, t) ≤ 1` while preserving
strict positivity `0 < u(x, t)`. -/
theorem exists_varCoeffSinSol_gt_one_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ∃ x ∈ Set.Icc 0 (2 * Real.pi), 1 < varCoeffSinSol x t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · exact ⟨0, ⟨le_rfl, by positivity⟩,
      varCoeffSinSol_zero_space t ▸ Real.one_lt_exp_iff.mpr (neg_pos.mpr hneg)⟩
  · exact ⟨Real.pi, ⟨Real.pi_nonneg, by linarith [Real.pi_pos]⟩,
      varCoeffSinSol_pi_space t ▸ Real.one_lt_exp_iff.mpr hpos⟩

/-- Time derivative of `varCoeffSinSol` at `(x, t)`. -/
theorem hasDerivAt_varCoeffSinSol_time (x t : ℝ) :
    HasDerivAt (fun τ ↦ varCoeffSinSol x τ)
      (-(Real.sinh t + Real.cosh t * Real.cos x) /
        (Real.cosh t + Real.sinh t * Real.cos x) ^ 2) t :=
  ((Real.hasDerivAt_cosh t).fun_add ((Real.hasDerivAt_sinh t).mul_const (Real.cos x))).fun_inv
    (cosh_add_sinh_mul_cos_pos x t).ne'

/-- Spatial derivative of the conservative flux `y ↦ sin y * varCoeffSinSol y t` at `(x, t)`. -/
theorem hasDerivAt_sin_mul_varCoeffSinSol_space (x t : ℝ) :
    HasDerivAt (fun y ↦ Real.sin y * varCoeffSinSol y t)
      ((Real.sinh t + Real.cosh t * Real.cos x) /
        (Real.cosh t + Real.sinh t * Real.cos x) ^ 2) x := by
  have hden : HasDerivAt (fun y ↦ Real.cosh t + Real.sinh t * Real.cos y)
      (-(Real.sinh t * Real.sin x)) x := by
    convert (hasDerivAt_const x (Real.cosh t)).fun_add
      ((Real.hasDerivAt_cos x).const_mul (Real.sinh t)) using 1; ring
  convert (Real.hasDerivAt_sin x).fun_div hden (cosh_add_sinh_mul_cos_pos x t).ne' using 1
  · ext y; rw [varCoeffSinSol_apply, div_eq_mul_inv]
  · congr 1; linear_combination -Real.sinh t * Real.sin_sq_add_cos_sq x

/-- Explicit `deriv` formula in time for `varCoeffSinSol`. -/
theorem deriv_varCoeffSinSol_time (x t : ℝ) :
    deriv (fun τ ↦ varCoeffSinSol x τ) t =
      -(Real.sinh t + Real.cosh t * Real.cos x) / (Real.cosh t + Real.sinh t * Real.cos x) ^ 2 :=
  (hasDerivAt_varCoeffSinSol_time x t).deriv
/-- Explicit `deriv` formula in space for `y ↦ sin y * varCoeffSinSol y t`. -/
theorem deriv_sin_mul_varCoeffSinSol_space (x t : ℝ) :
    deriv (fun y ↦ Real.sin y * varCoeffSinSol y t) x =
      (Real.sinh t + Real.cosh t * Real.cos x) / (Real.cosh t + Real.sinh t * Real.cos x) ^ 2 :=
  (hasDerivAt_sin_mul_varCoeffSinSol_space x t).deriv

/-- `varCoeffSinSol` satisfies `∂_t u(x, t) + ∂_x (sin x * u(x, t)) = 0` everywhere on `ℝ × ℝ`. -/
theorem varCoeffSinSol_transport_pde (x t : ℝ) :
    deriv (fun τ ↦ varCoeffSinSol x τ) t +
      deriv (fun y ↦ Real.sin y * varCoeffSinSol y t) x = 0 := by
  rw [deriv_varCoeffSinSol_time, deriv_sin_mul_varCoeffSinSol_space]; ring

private lemma sin_two_mul_arctan (w : ℝ) :
    Real.sin (2 * Real.arctan w) = 2 * w / (1 + w ^ 2) := by
  have hpos : 0 < 1 + w ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc
    2 * (w / √(1 + w ^ 2)) * (1 / √(1 + w ^ 2)) =
        2 * w / (√(1 + w ^ 2) * √(1 + w ^ 2)) := by ring
    _ = 2 * w / (1 + w ^ 2) := by rw [Real.mul_self_sqrt hpos.le]

/-- Product form `sin (2 arctan (exp (-t) tan (x / 2))) = sin x * varCoeffSinSol x t` when
`cos (x / 2) ≠ 0`. -/
theorem sin_two_mul_arctan_exp_neg_mul_tan_half_of_cos_ne_zero {x : ℝ} (t : ℝ)
    (hcos : Real.cos (x / 2) ≠ 0) :
    Real.sin (2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2))) =
      Real.sin x * varCoeffSinSol x t := by
  rw [sin_two_mul_arctan, Real.tan_eq_sin_div_cos, varCoeffSinSol_apply]
  have hx : x = 2 * (x / 2) := by ring
  have hsinx : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    conv_lhs => rw [hx, Real.sin_two_mul]
  have hcosx : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [hx, Real.cos_two_mul']
  have hpyth : Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x / 2)
  have hden_eq : Real.exp t * Real.cos (x / 2) ^ 2 + Real.exp (-t) * Real.sin (x / 2) ^ 2 =
      Real.cosh t + Real.sinh t * Real.cos x := by
    rw [Real.cosh_eq, Real.sinh_eq, hcosx]
    linear_combination (Real.exp t + Real.exp (-t)) / 2 * hpyth
  have hexp : Real.exp t * Real.exp (-t) = 1 := by simp [← Real.exp_add]
  have hden_ne : (Real.cosh t + Real.sinh t * Real.cos x) ≠ 0 :=
    (cosh_add_sinh_mul_cos_pos x t).ne'
  have hraw_ne : 1 + (Real.exp (-t) * (Real.sin (x / 2) / Real.cos (x / 2))) ^ 2 ≠ 0 := by
    positivity
  rw [hsinx, ← hden_eq]; field_simp [hcos, hden_ne, hraw_ne]
  linear_combination Real.sin (x / 2) * Real.cos (x / 2) ^ 2 * hexp

/-- Exact agreement between `varCoeffSinSol` and `sin (2 arctan (exp (-t) tan (x / 2))) / sin x`
whenever `sin x ≠ 0`. -/
theorem sin_two_mul_arctan_div_sin_eq_varCoeffSinSol {x : ℝ} (t : ℝ) (hsin : Real.sin x ≠ 0) :
    Real.sin (2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2))) / Real.sin x =
      varCoeffSinSol x t := by
  have hcos : Real.cos (x / 2) ≠ 0 := fun hc ↦ hsin <| by
    rw [show x = 2 * (x / 2) by ring, Real.sin_two_mul, hc, mul_zero]
  rw [sin_two_mul_arctan_exp_neg_mul_tan_half_of_cos_ne_zero t hcos, mul_div_cancel_left₀ _ hsin]

/-- At the inflow boundary `x_b = π / 2`, `varCoeffSinSol (π / 2) t = (cosh t)⁻¹`. -/
@[simp, grind =] theorem varCoeffSinSol_pi_div_two_eq_inv_cosh (t : ℝ) :
    varCoeffSinSol (Real.pi / 2) t = (Real.cosh t)⁻¹ := by simp [varCoeffSinSol_apply]

/-- Exact inflow boundary trace `varCoeffSinSol (π / 2) t = sin (2 arctan (exp (-t) tan (π / 4)))`
at `x_b = π / 2`. -/
theorem varCoeffSinSol_pi_div_two_eq_sin_two_arctan (t : ℝ) :
    varCoeffSinSol (Real.pi / 2) t =
      Real.sin (2 * Real.arctan (Real.exp (-t) * Real.tan (Real.pi / 4))) := by
  have h := sin_two_mul_arctan_div_sin_eq_varCoeffSinSol t (by simp : Real.sin (Real.pi / 2) ≠ 0)
  rw [Real.sin_pi_div_two, div_one, show (Real.pi / 2) / 2 = Real.pi / 4 by ring] at h
  exact h.symm

end VarCoeffTransport

/-! ### Two-dimensional swirling deformation flow and smooth cosine bell -/

section SwirlingDeformation

/-- Temporal modulation factor `g(t) = cos(π t / T) π` of the swirling deformation velocity. -/
noncomputable def swirlingTimeFactor (T t : ℝ) : ℝ := Real.cos (Real.pi * t / T) * Real.pi
theorem swirlingTimeFactor_def (T : ℝ) :
    swirlingTimeFactor T = fun t ↦ Real.cos (Real.pi * t / T) * Real.pi := rfl
@[grind =] theorem swirlingTimeFactor_apply (T t : ℝ) :
    swirlingTimeFactor T t = Real.cos (Real.pi * t / T) * Real.pi := rfl

/-- Cumulative temporal phase `Θ(t) = ∫ τ in 0..t, swirlingTimeFactor T τ` of the swirling flow. -/
noncomputable def swirlingCumPhase (T t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, swirlingTimeFactor T τ
theorem swirlingCumPhase_def (T : ℝ) :
    swirlingCumPhase T = fun t ↦ ∫ τ in (0 : ℝ)..t, swirlingTimeFactor T τ := rfl
@[grind =] theorem swirlingCumPhase_apply (T t : ℝ) :
    swirlingCumPhase T t = ∫ τ in (0 : ℝ)..t, swirlingTimeFactor T τ := rfl

/-- At `t = 0`, the cumulative temporal phase vanishes. -/
@[simp, grind =] theorem swirlingCumPhase_zero (T : ℝ) : swirlingCumPhase T 0 = 0 := by
  simp [swirlingCumPhase_apply]

/-- Horizontal velocity component `v_x(x, y, t) = -cos²(x / 2) sin(y) g(t)`. -/
noncomputable def swirlingVelX (T x y t : ℝ) : ℝ :=
  -(Real.cos (x / 2)) ^ 2 * Real.sin y * swirlingTimeFactor T t
theorem swirlingVelX_def (T : ℝ) : swirlingVelX T =
    fun x y t ↦ -(Real.cos (x / 2)) ^ 2 * Real.sin y * swirlingTimeFactor T t := rfl
@[grind =] theorem swirlingVelX_apply (T x y t : ℝ) :
    swirlingVelX T x y t = -(Real.cos (x / 2)) ^ 2 * Real.sin y * swirlingTimeFactor T t := rfl

/-- Vertical velocity component `v_y(x, y, t) = sin(x) cos²(y / 2) g(t)`. -/
noncomputable def swirlingVelY (T x y t : ℝ) : ℝ :=
  Real.sin x * (Real.cos (y / 2)) ^ 2 * swirlingTimeFactor T t
theorem swirlingVelY_def (T : ℝ) : swirlingVelY T =
    fun x y t ↦ Real.sin x * (Real.cos (y / 2)) ^ 2 * swirlingTimeFactor T t := rfl
@[grind =] theorem swirlingVelY_apply (T x y t : ℝ) :
    swirlingVelY T x y t = Real.sin x * (Real.cos (y / 2)) ^ 2 * swirlingTimeFactor T t := rfl

private lemma hasDerivAt_cos_half_sq (z : ℝ) :
    HasDerivAt (fun ξ ↦ (Real.cos (ξ / 2)) ^ 2) (-(1 / 2) * Real.sin z) z := by
  convert (((hasDerivAt_id z).div_const (2 : ℝ)).cos).fun_pow 2 using 1
  · rfl
  · simp only [id_eq]
    have hz : Real.sin z = 2 * Real.sin (z / 2) * Real.cos (z / 2) := by
      conv_lhs => rw [show z = 2 * (z / 2) by ring, Real.sin_two_mul]
    rw [hz]; norm_num; ring

/-- Spatial `x`-derivative of `swirlingVelX` at `(x, y, t)`. -/
theorem hasDerivAt_swirlingVelX_space (T x y t : ℝ) :
    HasDerivAt (fun ξ ↦ swirlingVelX T ξ y t)
      (1 / 2 * Real.sin x * Real.sin y * swirlingTimeFactor T t) x := by
  convert (((hasDerivAt_cos_half_sq x).neg.mul_const (Real.sin y)).mul_const
    (swirlingTimeFactor T t)) using 1
  · ext ξ; simp [swirlingVelX_apply]
  · ring

/-- Spatial `y`-derivative of `swirlingVelY` at `(x, y, t)`. -/
theorem hasDerivAt_swirlingVelY_space (T x y t : ℝ) :
    HasDerivAt (fun η ↦ swirlingVelY T x η t)
      (-(1 / 2 * Real.sin x * Real.sin y * swirlingTimeFactor T t)) y := by
  convert (((hasDerivAt_cos_half_sq y).const_mul (Real.sin x)).mul_const
    (swirlingTimeFactor T t)) using 1
  · ext η; simp [swirlingVelY_apply]
  · ring

/-- Explicit `deriv` formula for `ξ ↦ swirlingVelX T ξ y t`. -/
theorem deriv_swirlingVelX_space (T x y t : ℝ) :
    deriv (fun ξ ↦ swirlingVelX T ξ y t) x =
      1 / 2 * Real.sin x * Real.sin y * swirlingTimeFactor T t :=
  (hasDerivAt_swirlingVelX_space T x y t).deriv
/-- Explicit `deriv` formula for `η ↦ swirlingVelY T x η t`. -/
theorem deriv_swirlingVelY_space (T x y t : ℝ) :
    deriv (fun η ↦ swirlingVelY T x η t) y =
      -(1 / 2 * Real.sin x * Real.sin y * swirlingTimeFactor T t) :=
  (hasDerivAt_swirlingVelY_space T x y t).deriv

/-- Exact pointwise divergence-free identity `∂_x v_x(x, y, t) + ∂_y v_y(x, y, t) = 0`. -/
theorem swirlingVel_divergence_free (T x y t : ℝ) :
    deriv (fun ξ ↦ swirlingVelX T ξ y t) x + deriv (fun η ↦ swirlingVelY T x η t) y = 0 := by
  rw [deriv_swirlingVelX_space, deriv_swirlingVelY_space]; ring

/-- Normal no-flow boundary condition on the left wall `x = -π`. -/
@[simp, grind =] theorem swirlingVelX_neg_pi (T y t : ℝ) : swirlingVelX T (-Real.pi) y t = 0 := by
  simp [swirlingVelX_apply, neg_div]
/-- Normal no-flow boundary condition on the right wall `x = π`. -/
@[simp, grind =] theorem swirlingVelX_pi (T y t : ℝ) : swirlingVelX T Real.pi y t = 0 := by
  simp [swirlingVelX_apply]
/-- Normal no-flow boundary condition on the bottom wall `y = -π`. -/
@[simp, grind =] theorem swirlingVelY_neg_pi (T x t : ℝ) : swirlingVelY T x (-Real.pi) t = 0 := by
  simp [swirlingVelY_apply, neg_div]
/-- Normal no-flow boundary condition on the top wall `y = π`. -/
@[simp, grind =] theorem swirlingVelY_pi (T x t : ℝ) : swirlingVelY T x Real.pi t = 0 := by
  simp [swirlingVelY_apply]

/-- At the half-period `t = T / 2` (`T ≠ 0`), the swirling time factor vanishes. -/
theorem swirlingTimeFactor_half {T : ℝ} (hT : T ≠ 0) : swirlingTimeFactor T (T / 2) = 0 := by
  rw [swirlingTimeFactor_apply, show Real.pi * (T / 2) / T = Real.pi / 2 by field_simp]; simp

/-- Time-reversal antisymmetry `g(T - t) = -g(t)` of `swirlingTimeFactor` around `t = T / 2`. -/
theorem swirlingTimeFactor_sub_self {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    swirlingTimeFactor T (T - t) = -swirlingTimeFactor T t := by
  rw [swirlingTimeFactor_apply, swirlingTimeFactor_apply,
    show Real.pi * (T - t) / T = Real.pi - Real.pi * t / T by field_simp, Real.cos_pi_sub]; ring

/-- `swirlingTimeFactor T` is interval-integrable on `[a, b]` for all `T, a, b : ℝ`. -/
theorem intervalIntegrable_swirlingTimeFactor (T a b : ℝ) :
    IntervalIntegrable (swirlingTimeFactor T) MeasureTheory.volume a b := by
  have hcont : Continuous (swirlingTimeFactor T) := by unfold swirlingTimeFactor; fun_prop
  exact hcont.intervalIntegrable a b

private lemma hasDerivAt_mul_sin_pi_div {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ T * Real.sin (Real.pi * τ / T)) (swirlingTimeFactor T t) t := by
  have hlin : HasDerivAt (fun τ ↦ Real.pi * τ / T) (Real.pi / T) t := by
    convert ((hasDerivAt_id t).const_mul Real.pi).div_const T using 1
    · ext τ; simp only [id_eq]
    · ring
  convert hlin.sin.const_mul T using 1
  rw [swirlingTimeFactor_apply]; field_simp

/-- Closed-form cumulative phase `Θ(t) = T sin(π t / T)` for `T ≠ 0`. -/
theorem swirlingCumPhase_eq_mul_sin {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    swirlingCumPhase T t = T * Real.sin (Real.pi * t / T) := by
  rw [swirlingCumPhase_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_mul_sin_pi_div hT τ) (intervalIntegrable_swirlingTimeFactor T 0 t)]
  simp

/-- Zero net temporal displacement `∫ t in 0..T, swirlingTimeFactor T t = 0` for `T ≠ 0`. -/
theorem integral_swirlingTimeFactor_zero_self {T : ℝ} (hT : T ≠ 0) :
    ∫ t in (0 : ℝ)..T, swirlingTimeFactor T t = 0 := by
  rw [← swirlingCumPhase_apply, swirlingCumPhase_eq_mul_sin hT,
    show Real.pi * T / T = Real.pi by field_simp, Real.sin_pi, mul_zero]

/-- At `t = T` (`T ≠ 0`), the cumulative swirling phase returns to `0`. -/
theorem swirlingCumPhase_self {T : ℝ} (hT : T ≠ 0) : swirlingCumPhase T T = 0 :=
  integral_swirlingTimeFactor_zero_self hT

/-- Any scalar field `u(x, y, t) = U(x, y, Θ(t))` transported by the cumulative phase
`Θ(t) = ∫ τ in 0..t, swirlingTimeFactor T τ` returns to its initial profile at `t = T` (`T ≠ 0`). -/
theorem swirling_phase_transport_return {T : ℝ} (hT : T ≠ 0) (U : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    U x y (∫ τ in (0 : ℝ)..T, swirlingTimeFactor T τ) =
      U x y (∫ τ in (0 : ℝ)..0, swirlingTimeFactor T τ) := by
  rw [integral_swirlingTimeFactor_zero_self hT, intervalIntegral.integral_same]
/-- Equivalent full-evolution return identity expressed via `swirlingCumPhase`. -/
theorem swirlingCumPhase_transport_return {T : ℝ} (hT : T ≠ 0) (U : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    U x y (swirlingCumPhase T T) = U x y (swirlingCumPhase T 0) :=
  swirling_phase_transport_return hT U x y

/-- Euclidean distance `r^b(x, y) = √((x - (3 / 10) π)² + y²)` from `(x, y)` to `((3 / 10) π, 0)`.
-/
noncomputable def cosineBellRadius (x y : ℝ) : ℝ :=
  Real.sqrt ((x - (3 / 10) * Real.pi) ^ 2 + y ^ 2)
theorem cosineBellRadius_def :
    cosineBellRadius = fun x y ↦ Real.sqrt ((x - (3 / 10) * Real.pi) ^ 2 + y ^ 2) := rfl
@[grind =] theorem cosineBellRadius_apply (x y : ℝ) :
    cosineBellRadius x y = Real.sqrt ((x - (3 / 10) * Real.pi) ^ 2 + y ^ 2) := rfl

/-- `cosineBellRadius` is nonnegative everywhere on `ℝ²`. -/
theorem cosineBellRadius_nonneg (x y : ℝ) : 0 ≤ cosineBellRadius x y := Real.sqrt_nonneg _

/-- `cosineBellRadius` vanishes at the bell center `((3 / 10) π, 0)`. -/
@[simp, grind =] theorem cosineBellRadius_center :
    cosineBellRadius ((3 / 10) * Real.pi) 0 = 0 := by simp [cosineBellRadius_apply]

/-- Smooth compactly supported cosine-bell initial condition supported on
`cosineBellRadius x y < r0`. -/
noncomputable def cosineBellInit (r0 x y : ℝ) : ℝ :=
  if cosineBellRadius x y < r0 then
    r0 * (Real.cos (cosineBellRadius x y / (2 * r0) * Real.pi)) ^ 6
  else 0
theorem cosineBellInit_def (r0 : ℝ) : cosineBellInit r0 = fun x y ↦
    if cosineBellRadius x y < r0 then
      r0 * (Real.cos (cosineBellRadius x y / (2 * r0) * Real.pi)) ^ 6
    else 0 := rfl
@[grind =] theorem cosineBellInit_apply (r0 x y : ℝ) : cosineBellInit r0 x y =
    if cosineBellRadius x y < r0 then
      r0 * (Real.cos (cosineBellRadius x y / (2 * r0) * Real.pi)) ^ 6
    else 0 := rfl

/-- For `0 < r0`, `cosineBellInit r0` is nonnegative everywhere on `ℝ²`. -/
theorem cosineBellInit_nonneg {r0 : ℝ} (hr0 : 0 < r0) (x y : ℝ) :
    0 ≤ cosineBellInit r0 x y := by
  rw [cosineBellInit_apply]; split_ifs
  · exact mul_nonneg hr0.le (by positivity)
  · exact le_rfl

/-- For `0 < r0`, `cosineBellInit r0` is bounded above by `r0` everywhere on `ℝ²`. -/
theorem cosineBellInit_le {r0 : ℝ} (hr0 : 0 < r0) (x y : ℝ) :
    cosineBellInit r0 x y ≤ r0 := by
  rw [cosineBellInit_apply]; split_ifs
  · have hpow : (Real.cos (cosineBellRadius x y / (2 * r0) * Real.pi)) ^ 6 ≤ 1 := by
      rw [← Even.pow_abs (by decide : Even 6)]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    exact mul_le_of_le_one_right hr0.le hpow
  · exact hr0.le

/-- For `0 < r0`, `cosineBellInit r0` attains its peak value `r0` at `((3 / 10) π, 0)`. -/
theorem cosineBellInit_center {r0 : ℝ} (hr0 : 0 < r0) :
    cosineBellInit r0 ((3 / 10) * Real.pi) 0 = r0 := by simp [cosineBellInit_apply, hr0]
/-- `cosineBellInit r0 x y` vanishes outside the open disk `cosineBellRadius x y < r0`. -/
theorem cosineBellInit_of_le_radius {r0 x y : ℝ} (h : r0 ≤ cosineBellRadius x y) :
    cosineBellInit r0 x y = 0 := by simp [cosineBellInit_apply, not_lt.mpr h]

/-- For `0 < r0`, `cosineBellInit r0` is globally continuous across `cosineBellRadius x y = r0`. -/
theorem continuous_cosineBellInit {r0 : ℝ} (hr0 : 0 < r0) :
    Continuous (fun p : ℝ × ℝ ↦ cosineBellInit r0 p.1 p.2) := by
  have hrad : Continuous (fun p : ℝ × ℝ ↦ cosineBellRadius p.1 p.2) := by
    unfold cosineBellRadius; fun_prop
  have hbell : Continuous (fun p : ℝ × ℝ ↦
      r0 * (Real.cos (cosineBellRadius p.1 p.2 / (2 * r0) * Real.pi)) ^ 6) := by fun_prop
  have hrewrite : (fun p : ℝ × ℝ ↦ cosineBellInit r0 p.1 p.2) =
      fun p : ℝ × ℝ ↦ if r0 ≤ cosineBellRadius p.1 p.2 then 0 else
        r0 * (Real.cos (cosineBellRadius p.1 p.2 / (2 * r0) * Real.pi)) ^ 6 := by
    ext p; rw [cosineBellInit_apply]; split_ifs with h1 h2 <;> first | rfl | linarith
  rw [hrewrite]
  refine continuous_if_le continuous_const hrad continuousOn_const hbell.continuousOn fun p hp ↦ ?_
  rw [← hp, show r0 / (2 * r0) * Real.pi = Real.pi / 2 by field_simp [hr0.ne'],
    Real.cos_pi_div_two]
  norm_num

end SwirlingDeformation

end Papers.arxiv_2102_11383
