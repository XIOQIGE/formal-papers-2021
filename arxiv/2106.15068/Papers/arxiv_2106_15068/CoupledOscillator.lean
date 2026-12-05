module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, "What is the resonant
   state in open quantum systems?", arXiv:2106.15068 (v1), https://arxiv.org/abs/2106.15068,
   DOI: https://doi.org/10.1088/1742-6596/2038/1/012013. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Coupled Pendulums: Dynamical and Static Pictures of Resonance

Formalization of the classical coupled-pendulum example from Hatano's review of open quantum
systems:
- the coupled second-order equations of motion and their symmetric `2 × 2` matrix formulation;
- the static in-phase and out-of-phase normal modes, orthogonality, and characteristic polynomial;
- normal-mode decoupling and energy-based uniqueness of the initial-value problem;
- dynamical superposition and the beat-phenomenon energy transfer between the two pendulums.

## Source correspondence

Formalizes Section 2.1, Eqs. `(2)`–`(6)` (``, ``, ``), of
Naomichi Hatano, *"What is the resonant state in open quantum systems?"*, `arXiv:2106.15068v1`
(`hatano_updated.tex`).

## Formalization Notes

None.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_15068

open Matrix Polynomial

/-! ## Dynamical Matrix and Normal Modes -/

/-- The symmetric `2 × 2` dynamical matrix governing two identical coupled pendulums with common
eigenfrequency `ω` and coupling parameter `α`. -/
def coupledPendulumMatrix (ω α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then ω ^ 2 + α else -α

/-- Definitional equation for `coupledPendulumMatrix`. -/
theorem coupledPendulumMatrix_def (ω α : ℝ) :
    coupledPendulumMatrix ω α = Matrix.of fun i j ↦ if i = j then ω ^ 2 + α else -α := by
  rfl

/-- Entry evaluation of `coupledPendulumMatrix`. -/
@[simp]
theorem coupledPendulumMatrix_apply (ω α : ℝ) (i j : Fin 2) :
    coupledPendulumMatrix ω α i j = if i = j then ω ^ 2 + α else -α := by
  rfl

/-- The coupled-pendulum dynamical matrix is symmetric. -/
@[simp]
theorem coupledPendulumMatrix_isSymm (ω α : ℝ) : (coupledPendulumMatrix ω α).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- The trace of `coupledPendulumMatrix ω α` equals `2 * (ω ^ 2 + α)`. -/
theorem coupledPendulumMatrix_trace (ω α : ℝ) :
    (coupledPendulumMatrix ω α).trace = 2 * (ω ^ 2 + α) := by
  rw [Matrix.trace_fin_two]
  simp
  ring

/-- The determinant of `coupledPendulumMatrix ω α` equals `ω ^ 2 * (ω ^ 2 + 2 * α)`. -/
theorem coupledPendulumMatrix_det (ω α : ℝ) :
    (coupledPendulumMatrix ω α).det = ω ^ 2 * (ω ^ 2 + 2 * α) := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- The in-phase normal mode `(1, 1)ᵀ`, where both pendulums oscillate in phase (`x₁ = x₂`). -/
def inPhaseMode : Fin 2 → ℝ :=
  fun _ ↦ 1

/-- Definitional equation for `inPhaseMode`. -/
theorem inPhaseMode_def : inPhaseMode = fun _ ↦ 1 := by
  rfl

/-- Coordinate evaluation of `inPhaseMode`. -/
@[simp]
theorem inPhaseMode_apply (i : Fin 2) : inPhaseMode i = 1 := by
  rfl

/-- The in-phase normal mode is nonzero. -/
theorem inPhaseMode_ne_zero : inPhaseMode ≠ 0 := by
  intro h
  have h0 : inPhaseMode 0 = 0 := congrFun h 0
  simp at h0

/-- The out-of-phase normal mode `(1, -1)ᵀ`, where the two pendulums oscillate with phase
difference `π` (`x₁ = -x₂`). -/
def outOfPhaseMode : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else -1

/-- Definitional equation for `outOfPhaseMode`. -/
theorem outOfPhaseMode_def : outOfPhaseMode = fun i ↦ if i = 0 then 1 else -1 := by
  rfl

/-- Coordinate evaluation of `outOfPhaseMode`. -/
@[simp]
theorem outOfPhaseMode_apply (i : Fin 2) : outOfPhaseMode i = if i = 0 then 1 else -1 := by
  rfl

/-- First coordinate of `outOfPhaseMode`. -/
theorem outOfPhaseMode_zero : outOfPhaseMode 0 = 1 := by
  simp

/-- Second coordinate of `outOfPhaseMode`. -/
theorem outOfPhaseMode_one : outOfPhaseMode 1 = -1 := by
  simp

/-- The out-of-phase normal mode is nonzero. -/
theorem outOfPhaseMode_ne_zero : outOfPhaseMode ≠ 0 := by
  intro h
  have h0 : outOfPhaseMode 0 = 0 := congrFun h 0
  simp at h0

/-! ## Coupled Scalar ODEs vs. Matrix Formulation -/

/-- Pointwise algebraic equivalence between the coupled scalar second-order equations and the
matrix-vector form. -/
theorem coupledPendulum_algebraic_system_iff (ω α u₁ u₂ a₁ a₂ : ℝ) :
    (a₁ = -(ω ^ 2) * u₁ - α * (u₁ - u₂) ∧ a₂ = -(ω ^ 2) * u₂ - α * (u₂ - u₁)) ↔
      (fun i : Fin 2 ↦ if i = 0 then a₁ else a₂) =
        -(coupledPendulumMatrix ω α *ᵥ fun i : Fin 2 ↦ if i = 0 then u₁ else u₂) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₁]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₂]
      ring
  · intro h
    have h0 : a₁ = -((ω ^ 2 + α) * u₁ + (-α) * u₂) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    have h1 : a₂ = -((-α) * u₁ + (ω ^ 2 + α) * u₂) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    constructor <;> linarith

/-- Differentiability of the two-component pendulum state vector `t ↦ (x₁ t, x₂ t)` from
componentwise derivatives. -/
theorem hasDerivAt_coupledPendulumState {x₁ x₁' x₂ x₂' : ℝ → ℝ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (x₁' t) t) (hx₂ : HasDerivAt x₂ (x₂' t) t) :
    HasDerivAt (fun s (i : Fin 2) ↦ if i = 0 then x₁ s else x₂ s)
      (fun i : Fin 2 ↦ if i = 0 then x₁' t else x₂' t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hx₁
  · simpa using hx₂

/-- Equivalence between the coupled scalar second-order equations of motion and the vector-valued
matrix differential formulation at `t`. -/
theorem coupledPendulum_system_iff_matrix_ode
    {x₁ x₁' x₁'' x₂ x₂' x₂'' : ℝ → ℝ} (ω α t : ℝ)
    (hx₁' : HasDerivAt x₁ (x₁' t) t) (hx₁'' : HasDerivAt x₁' (x₁'' t) t)
    (hx₂' : HasDerivAt x₂ (x₂' t) t) (hx₂'' : HasDerivAt x₂' (x₂'' t) t) :
    (x₁'' t = -(ω ^ 2) * x₁ t - α * (x₁ t - x₂ t) ∧
      x₂'' t = -(ω ^ 2) * x₂ t - α * (x₂ t - x₁ t)) ↔
      (HasDerivAt (fun s (i : Fin 2) ↦ if i = 0 then x₁ s else x₂ s)
        (fun i : Fin 2 ↦ if i = 0 then x₁' t else x₂' t) t ∧
       HasDerivAt (fun s (i : Fin 2) ↦ if i = 0 then x₁' s else x₂' s)
        (-(coupledPendulumMatrix ω α *ᵥ
          fun i : Fin 2 ↦ if i = 0 then x₁ t else x₂ t)) t) := by
  have hx : HasDerivAt (fun s (i : Fin 2) ↦ if i = 0 then x₁ s else x₂ s)
      (fun i : Fin 2 ↦ if i = 0 then x₁' t else x₂' t) t :=
    hasDerivAt_coupledPendulumState hx₁' hx₂'
  have hx' : HasDerivAt (fun s (i : Fin 2) ↦ if i = 0 then x₁' s else x₂' s)
      (fun i : Fin 2 ↦ if i = 0 then x₁'' t else x₂'' t) t :=
    hasDerivAt_coupledPendulumState hx₁'' hx₂''
  rw [coupledPendulum_algebraic_system_iff]
  constructor
  · intro heq
    refine ⟨hx, ?_⟩
    rwa [← heq]
  · rintro ⟨_, hvec⟩
    exact hx'.unique hvec

/-- Equivalence between the coupled scalar equations of motion and the iterated second-derivative
matrix equation `d²/dt² (x₁, x₂) = -M (x₁, x₂)` when `(x₁, x₂)` is differentiable everywhere. -/
theorem coupledPendulum_system_iff_secondDeriv_matrix_ode
    {x₁ x₁' x₁'' x₂ x₂' x₂'' : ℝ → ℝ} (ω α t : ℝ)
    (hx₁' : ∀ s, HasDerivAt x₁ (x₁' s) s) (hx₁'' : HasDerivAt x₁' (x₁'' t) t)
    (hx₂' : ∀ s, HasDerivAt x₂ (x₂' s) s) (hx₂'' : HasDerivAt x₂' (x₂'' t) t) :
    (x₁'' t = -(ω ^ 2) * x₁ t - α * (x₁ t - x₂ t) ∧
      x₂'' t = -(ω ^ 2) * x₂ t - α * (x₂ t - x₁ t)) ↔
      deriv (deriv (fun s (i : Fin 2) ↦ if i = 0 then x₁ s else x₂ s)) t =
        -(coupledPendulumMatrix ω α *ᵥ
          fun i : Fin 2 ↦ if i = 0 then x₁ t else x₂ t) := by
  have hfst : deriv (fun s (i : Fin 2) ↦ if i = 0 then x₁ s else x₂ s) =
      fun s (i : Fin 2) ↦ if i = 0 then x₁' s else x₂' s := by
    ext s : 1
    exact (hasDerivAt_coupledPendulumState (hx₁' s) (hx₂' s)).deriv
  have hsnd : deriv (fun s (i : Fin 2) ↦ if i = 0 then x₁' s else x₂' s) t =
      fun i : Fin 2 ↦ if i = 0 then x₁'' t else x₂'' t :=
    (hasDerivAt_coupledPendulumState hx₁'' hx₂'').deriv
  rw [hfst, hsnd]
  exact coupledPendulum_algebraic_system_iff ω α (x₁ t) (x₂ t) (x₁'' t) (x₂'' t)

/-! ## Static Eigenpairs and Characteristic Polynomial -/

/-- The in-phase mode `(1, 1)ᵀ` is an eigenvector of `coupledPendulumMatrix ω α` with
eigenvalue `ω ^ 2`. -/
theorem coupledPendulumMatrix_mulVec_inPhase (ω α : ℝ) :
    coupledPendulumMatrix ω α *ᵥ inPhaseMode = (ω ^ 2) • inPhaseMode := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The out-of-phase mode `(1, -1)ᵀ` is an eigenvector of `coupledPendulumMatrix ω α` with
eigenvalue `ω ^ 2 + 2 * α`. -/
theorem coupledPendulumMatrix_mulVec_outOfPhase (ω α : ℝ) :
    coupledPendulumMatrix ω α *ᵥ outOfPhaseMode = (ω ^ 2 + 2 * α) • outOfPhaseMode := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- The in-phase and out-of-phase normal modes are orthogonal. -/
theorem dotProduct_inPhase_outOfPhase : dotProduct inPhaseMode outOfPhaseMode = 0 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- The characteristic polynomial of `coupledPendulumMatrix ω α` factors over the eigenvalues
`ω ^ 2` and `ω ^ 2 + 2 * α`. -/
theorem coupledPendulumMatrix_charpoly (ω α : ℝ) :
    (coupledPendulumMatrix ω α).charpoly =
      (X - C (ω ^ 2)) * (X - C (ω ^ 2 + 2 * α)) := by
  rw [Matrix.charpoly_fin_two, coupledPendulumMatrix_trace, coupledPendulumMatrix_det]
  simp only [map_add, map_mul, map_ofNat, map_pow]
  ring

/-! ## Normal-Mode Decoupling and Uniqueness -/

/-- Any twice-differentiable solution `x` to `x'' = -M x` decouples into independent harmonic
oscillator equations for the sum mode `x₀ + x₁` (frequency squared `ω ^ 2`) and the difference
mode `x₀ - x₁` (frequency squared `ω ^ 2 + 2 * α`). -/
theorem coupledPendulum_normal_mode_decouple
    {x x' x'' : ℝ → Fin 2 → ℝ} {ω α t : ℝ}
    (hx' : HasDerivAt x (x' t) t) (hx'' : HasDerivAt x' (x'' t) t)
    (hode : x'' t = -(coupledPendulumMatrix ω α *ᵥ x t)) :
    HasDerivAt (fun s ↦ x s 0 + x s 1) (x' t 0 + x' t 1) t ∧
      HasDerivAt (fun s ↦ x' s 0 + x' s 1) (-(ω ^ 2) * (x t 0 + x t 1)) t ∧
      HasDerivAt (fun s ↦ x s 0 - x s 1) (x' t 0 - x' t 1) t ∧
      HasDerivAt (fun s ↦ x' s 0 - x' s 1) (-(ω ^ 2 + 2 * α) * (x t 0 - x t 1)) t := by
  rw [hasDerivAt_pi] at hx' hx''
  have h0 : x'' t 0 = -((ω ^ 2 + α) * x t 0 + (-α) * x t 1) := by
    have hc := congrFun hode 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc
  have h1 : x'' t 1 = -((-α) * x t 0 + (ω ^ 2 + α) * x t 1) := by
    have hc := congrFun hode 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc
  have hsum_acc : x'' t 0 + x'' t 1 = -(ω ^ 2) * (x t 0 + x t 1) := by linarith
  have hdiff_acc : x'' t 0 - x'' t 1 = -(ω ^ 2 + 2 * α) * (x t 0 - x t 1) := by linarith
  refine ⟨(hx' 0).fun_add (hx' 1), ?_, (hx' 0).fun_sub (hx' 1), ?_⟩
  · rw [← hsum_acc]
    exact (hx'' 0).fun_add (hx'' 1)
  · rw [← hdiff_acc]
    exact (hx'' 0).fun_sub (hx'' 1)

/-- Energy-conservation uniqueness for the 1D harmonic oscillator: a solution to
`u'' = -(κ ^ 2) * u` with `κ ≠ 0` and `u(0) = u'(0) = 0` vanishes identically. -/
private theorem harmonicOscillator_eq_zero {κ : ℝ} (hκ : κ ≠ 0) {u u' : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (-(κ ^ 2) * u t) t)
    (hu0 : u 0 = 0) (hu'0 : u' 0 = 0) :
    ∀ t : ℝ, u t = 0 ∧ u' t = 0 := by
  let E : ℝ → ℝ := fun t ↦ κ ^ 2 * (u t * u t) + u' t * u' t
  have hEderiv : ∀ t : ℝ, HasDerivAt E 0 t := by
    intro t
    have hsq1 : HasDerivAt (fun s ↦ u s * u s) (u' t * u t + u t * u' t) t :=
      (hu t).mul (hu t)
    have hsq2 : HasDerivAt (fun s ↦ u' s * u' s)
        ((-(κ ^ 2) * u t) * u' t + u' t * (-(κ ^ 2) * u t)) t :=
      (hu' t).mul (hu' t)
    have hsum := (hsq1.const_mul (κ ^ 2)).fun_add hsq2
    convert hsum using 1
    ring
  have hEconst : ∀ t : ℝ, E t = E 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s ↦ (hEderiv s).differentiableAt)
      (fun s ↦ (hEderiv s).deriv) t 0
  have hE0 : E 0 = 0 := by simp [E, hu0, hu'0]
  intro t
  have hEt : κ ^ 2 * (u t * u t) + u' t * u' t = 0 := by
    simpa [E, hE0] using hEconst t
  have hκsq : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  have hterm1 : 0 ≤ κ ^ 2 * (u t * u t) := mul_nonneg hκsq.le (mul_self_nonneg _)
  have hterm2 : 0 ≤ u' t * u' t := mul_self_nonneg _
  have hu'sq : u' t * u' t = 0 := by linarith
  have husq : κ ^ 2 * (u t * u t) = 0 := by linarith
  have husq0 : u t * u t = 0 := (mul_eq_zero.mp husq).resolve_left hκsq.ne'
  exact ⟨mul_self_eq_zero.mp husq0, mul_self_eq_zero.mp hu'sq⟩

private theorem hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
  have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  convert hlin.cos using 1
  ring

private theorem hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  convert hlin.sin using 1
  ring

/-! ## Dynamical Superposition and Beat Phenomenon -/

/-- General normal-mode superposition `x(t)` with in-phase frequency `ω` and out-of-phase
frequency `Ω`. -/
noncomputable def coupledPendulumSuperposition (ω Ω c₁ d₁ c₂ d₂ t : ℝ) : Fin 2 → ℝ :=
  (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t)) • inPhaseMode +
    (c₂ * Real.cos (Ω * t) + d₂ * Real.sin (Ω * t)) • outOfPhaseMode

/-- Definitional equation for `coupledPendulumSuperposition`. -/
theorem coupledPendulumSuperposition_def (ω Ω c₁ d₁ c₂ d₂ t : ℝ) :
    coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t =
      (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t)) • inPhaseMode +
        (c₂ * Real.cos (Ω * t) + d₂ * Real.sin (Ω * t)) • outOfPhaseMode := by
  rfl

/-- Coordinate evaluation of `coupledPendulumSuperposition`. -/
@[simp]
theorem coupledPendulumSuperposition_apply (ω Ω c₁ d₁ c₂ d₂ t : ℝ) (i : Fin 2) :
    coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t i =
      (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t)) +
        (c₂ * Real.cos (Ω * t) + d₂ * Real.sin (Ω * t)) * (if i = 0 then 1 else -1) := by
  rw [coupledPendulumSuperposition_def]
  simp

/-- Initial value of `coupledPendulumSuperposition` at `t = 0`. -/
theorem coupledPendulumSuperposition_zero (ω Ω c₁ d₁ c₂ d₂ : ℝ) :
    coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ 0 =
      c₁ • inPhaseMode + c₂ • outOfPhaseMode := by
  ext i
  simp

/-- First time derivative of `coupledPendulumSuperposition`. -/
theorem hasDerivAt_coupledPendulumSuperposition (ω Ω c₁ d₁ c₂ d₂ t : ℝ) :
    HasDerivAt (coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂)
      (coupledPendulumSuperposition ω Ω (ω * d₁) (-(ω * c₁)) (Ω * d₂) (-(Ω * c₂)) t) t := by
  have h1 : HasDerivAt (fun s ↦ c₁ * Real.cos (ω * s) + d₁ * Real.sin (ω * s))
      ((ω * d₁) * Real.cos (ω * t) + (-(ω * c₁)) * Real.sin (ω * t)) t := by
    have ha := (hasDerivAt_cos_mul ω t).const_mul c₁
    have hb := (hasDerivAt_sin_mul ω t).const_mul d₁
    convert ha.fun_add hb using 1
    ring
  have h2 : HasDerivAt (fun s ↦ c₂ * Real.cos (Ω * s) + d₂ * Real.sin (Ω * s))
      ((Ω * d₂) * Real.cos (Ω * t) + (-(Ω * c₂)) * Real.sin (Ω * t)) t := by
    have ha := (hasDerivAt_cos_mul Ω t).const_mul c₂
    have hb := (hasDerivAt_sin_mul Ω t).const_mul d₂
    convert ha.fun_add hb using 1
    ring
  rw [show coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ = fun s ↦
      (c₁ * Real.cos (ω * s) + d₁ * Real.sin (ω * s)) • inPhaseMode +
        (c₂ * Real.cos (Ω * s) + d₂ * Real.sin (Ω * s)) • outOfPhaseMode from
    funext fun s ↦ coupledPendulumSuperposition_def ω Ω c₁ d₁ c₂ d₂ s]
  rw [coupledPendulumSuperposition_def]
  exact (h1.smul_const inPhaseMode).fun_add (h2.smul_const outOfPhaseMode)

/-- When `Ω ^ 2 = ω ^ 2 + 2 * α`, the velocity of `coupledPendulumSuperposition` has derivative
equal to `-(coupledPendulumMatrix ω α *ᵥ x t)` at every time `t`. -/
theorem hasSecondDerivAt_coupledPendulumSuperposition {ω Ω α : ℝ}
    (hΩ : Ω ^ 2 = ω ^ 2 + 2 * α) (c₁ d₁ c₂ d₂ t : ℝ) :
    HasDerivAt
      (fun s ↦ coupledPendulumSuperposition ω Ω (ω * d₁) (-(ω * c₁)) (Ω * d₂) (-(Ω * c₂)) s)
      (-(coupledPendulumMatrix ω α *ᵥ coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t)) t := by
  have hd := hasDerivAt_coupledPendulumSuperposition ω Ω (ω * d₁) (-(ω * c₁)) (Ω * d₂) (-(Ω * c₂)) t
  have hmul : -(coupledPendulumMatrix ω α *ᵥ coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t) =
      coupledPendulumSuperposition ω Ω
        (ω * (-(ω * c₁))) (-(ω * (ω * d₁))) (Ω * (-(Ω * c₂))) (-(Ω * (Ω * d₂))) t := by
    have h0 : -(coupledPendulumMatrix ω α *ᵥ coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t) 0 =
        coupledPendulumSuperposition ω Ω
          (ω * (-(ω * c₁))) (-(ω * (ω * d₁))) (Ω * (-(Ω * c₂))) (-(Ω * (Ω * d₂))) t 0 := by
      have hsq : Ω * (Ω * c₂) = (ω ^ 2 + 2 * α) * c₂ := by rw [← mul_assoc, ← sq, hΩ]
      have hsq' : Ω * (Ω * d₂) = (ω ^ 2 + 2 * α) * d₂ := by rw [← mul_assoc, ← sq, hΩ]
      have hlhs : -(coupledPendulumMatrix ω α *ᵥ coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t) 0 =
          -(ω ^ 2 * (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t))) -
            (ω ^ 2 + 2 * α) * (c₂ * Real.cos (Ω * t) + d₂ * Real.sin (Ω * t)) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hrhs : coupledPendulumSuperposition ω Ω
          (ω * (-(ω * c₁))) (-(ω * (ω * d₁))) (Ω * (-(Ω * c₂))) (-(Ω * (Ω * d₂))) t 0 =
          -(ω ^ 2 * (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t))) -
            (ω ^ 2 + 2 * α) * (c₂ * Real.cos (Ω * t) + d₂ * Real.sin (Ω * t)) := by
        simp
        linear_combination -Real.cos (Ω * t) * hsq - Real.sin (Ω * t) * hsq'
      exact hlhs.trans hrhs.symm
    have h1 : -(coupledPendulumMatrix ω α *ᵥ coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t) 1 =
        coupledPendulumSuperposition ω Ω
          (ω * (-(ω * c₁))) (-(ω * (ω * d₁))) (Ω * (-(Ω * c₂))) (-(Ω * (Ω * d₂))) t 1 := by
      have hsq : Ω * (Ω * c₂) = (ω ^ 2 + 2 * α) * c₂ := by rw [← mul_assoc, ← sq, hΩ]
      have hsq' : Ω * (Ω * d₂) = (ω ^ 2 + 2 * α) * d₂ := by rw [← mul_assoc, ← sq, hΩ]
      have hlhs : -(coupledPendulumMatrix ω α *ᵥ coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t) 1 =
          -(ω ^ 2 * (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t))) +
            (ω ^ 2 + 2 * α) * (c₂ * Real.cos (Ω * t) + d₂ * Real.sin (Ω * t)) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hrhs : coupledPendulumSuperposition ω Ω
          (ω * (-(ω * c₁))) (-(ω * (ω * d₁))) (Ω * (-(Ω * c₂))) (-(Ω * (Ω * d₂))) t 1 =
          -(ω ^ 2 * (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t))) +
            (ω ^ 2 + 2 * α) * (c₂ * Real.cos (Ω * t) + d₂ * Real.sin (Ω * t)) := by
        simp
        linear_combination Real.cos (Ω * t) * hsq + Real.sin (Ω * t) * hsq'
      exact hlhs.trans hrhs.symm
    ext i
    fin_cases i
    · exact h0
    · exact h1
  rwa [hmul]

/-- When `Ω ^ 2 = ω ^ 2 + 2 * α`, `coupledPendulumSuperposition` solves the matrix second-order
differential equation for all `t : ℝ`. -/
theorem coupledPendulumSuperposition_solves_ode {ω Ω α : ℝ}
    (hΩ : Ω ^ 2 = ω ^ 2 + 2 * α) (c₁ d₁ c₂ d₂ t : ℝ) :
    deriv (deriv (coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂)) t =
      -(coupledPendulumMatrix ω α *ᵥ coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t) := by
  have hfst : deriv (coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂) =
      fun s ↦ coupledPendulumSuperposition ω Ω (ω * d₁) (-(ω * c₁)) (Ω * d₂) (-(Ω * c₂)) s := by
    ext s : 1
    exact (hasDerivAt_coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ s).deriv
  rw [hfst]
  exact (hasSecondDerivAt_coupledPendulumSuperposition hΩ c₁ d₁ c₂ d₂ t).deriv

/-- Uniqueness of solutions to the coupled-pendulum system: when `ω ≠ 0`, `Ω ≠ 0`, and
`Ω ^ 2 = ω ^ 2 + 2 * α`, every twice-differentiable solution agrees everywhere with the normal-mode
superposition determined by its initial position and velocity. -/
theorem coupledPendulum_eq_superposition
    {x x' x'' : ℝ → Fin 2 → ℝ} {ω Ω α : ℝ}
    (hΩ : Ω ^ 2 = ω ^ 2 + 2 * α) (hω : ω ≠ 0) (hΩne : Ω ≠ 0)
    (hx' : ∀ t, HasDerivAt x (x' t) t) (hx'' : ∀ t, HasDerivAt x' (x'' t) t)
    (hode : ∀ t, x'' t = -(coupledPendulumMatrix ω α *ᵥ x t)) :
    ∀ t : ℝ, x t = coupledPendulumSuperposition ω Ω
      ((x 0 0 + x 0 1) / 2) ((x' 0 0 + x' 0 1) / (2 * ω))
      ((x 0 0 - x 0 1) / 2) ((x' 0 0 - x' 0 1) / (2 * Ω)) t := by
  let c₁ := (x 0 0 + x 0 1) / 2
  let d₁ := (x' 0 0 + x' 0 1) / (2 * ω)
  let c₂ := (x 0 0 - x 0 1) / 2
  let d₂ := (x' 0 0 - x' 0 1) / (2 * Ω)
  let y := coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂
  let y' := coupledPendulumSuperposition ω Ω (ω * d₁) (-(ω * c₁)) (Ω * d₂) (-(Ω * c₂))
  have hy' : ∀ t, HasDerivAt y (y' t) t :=
    fun t ↦ hasDerivAt_coupledPendulumSuperposition ω Ω c₁ d₁ c₂ d₂ t
  have hy'' : ∀ t, HasDerivAt y' (-(coupledPendulumMatrix ω α *ᵥ y t)) t :=
    fun t ↦ hasSecondDerivAt_coupledPendulumSuperposition hΩ c₁ d₁ c₂ d₂ t
  let u₁ : ℝ → ℝ := fun t ↦ (x t 0 + x t 1) - (y t 0 + y t 1)
  let u₁' : ℝ → ℝ := fun t ↦ (x' t 0 + x' t 1) - (y' t 0 + y' t 1)
  let u₂ : ℝ → ℝ := fun t ↦ (x t 0 - x t 1) - (y t 0 - y t 1)
  let u₂' : ℝ → ℝ := fun t ↦ (x' t 0 - x' t 1) - (y' t 0 - y' t 1)
  have hxdec : ∀ t,
      HasDerivAt (fun s ↦ x s 0 + x s 1) (x' t 0 + x' t 1) t ∧
      HasDerivAt (fun s ↦ x' s 0 + x' s 1) (-(ω ^ 2) * (x t 0 + x t 1)) t ∧
      HasDerivAt (fun s ↦ x s 0 - x s 1) (x' t 0 - x' t 1) t ∧
      HasDerivAt (fun s ↦ x' s 0 - x' s 1) (-(ω ^ 2 + 2 * α) * (x t 0 - x t 1)) t :=
    fun t ↦ coupledPendulum_normal_mode_decouple (hx' t) (hx'' t) (hode t)
  have hydec : ∀ t,
      HasDerivAt (fun s ↦ y s 0 + y s 1) (y' t 0 + y' t 1) t ∧
      HasDerivAt (fun s ↦ y' s 0 + y' s 1) (-(ω ^ 2) * (y t 0 + y t 1)) t ∧
      HasDerivAt (fun s ↦ y s 0 - y s 1) (y' t 0 - y' t 1) t ∧
      HasDerivAt (fun s ↦ y' s 0 - y' s 1) (-(ω ^ 2 + 2 * α) * (y t 0 - y t 1)) t :=
    fun t ↦ coupledPendulum_normal_mode_decouple
      (x'' := fun s ↦ -(coupledPendulumMatrix ω α *ᵥ y s)) (hy' t) (hy'' t) rfl
  have hu₁ : ∀ t, HasDerivAt u₁ (u₁' t) t :=
    fun t ↦ (hxdec t).1.fun_sub (hydec t).1
  have hu₁' : ∀ t, HasDerivAt u₁' (-(ω ^ 2) * u₁ t) t := by
    intro t
    convert (hxdec t).2.1.fun_sub (hydec t).2.1 using 1
    simp [u₁]
    ring
  have hu₂ : ∀ t, HasDerivAt u₂ (u₂' t) t :=
    fun t ↦ (hxdec t).2.2.1.fun_sub (hydec t).2.2.1
  have hu₂' : ∀ t, HasDerivAt u₂' (-(Ω ^ 2) * u₂ t) t := by
    intro t
    convert (hxdec t).2.2.2.fun_sub (hydec t).2.2.2 using 1
    simp [u₂, hΩ]
    ring
  have hu₁0 : u₁ 0 = 0 := by
    simp [u₁, y, c₁, c₂]
    ring
  have hu₁'0 : u₁' 0 = 0 := by
    simp [u₁', y', d₁, d₂]
    field_simp [hω]
    ring
  have hu₂0 : u₂ 0 = 0 := by simp [u₂, y, c₁, c₂]
  have hu₂'0 : u₂' 0 = 0 := by
    simp [u₂', y', d₁, d₂]
    field_simp [hΩne]
    ring
  have hz₁ := harmonicOscillator_eq_zero hω hu₁ hu₁' hu₁0 hu₁'0
  have hz₂ := harmonicOscillator_eq_zero hΩne hu₂ hu₂' hu₂0 hu₂'0
  intro t
  have hsum : x t 0 + x t 1 = y t 0 + y t 1 := sub_eq_zero.mp (hz₁ t).1
  have hdiff : x t 0 - x t 1 = y t 0 - y t 1 := sub_eq_zero.mp (hz₂ t).1
  ext i
  fin_cases i
  · change x t 0 = y t 0
    linarith
  · change x t 1 = y t 1
    linarith

/-- The beat initial-condition solution starting at `(1, 0)ᵀ` with zero initial velocity,
obtained by superimposing the two normal modes with equal weights `1 / 2`. -/
noncomputable def coupledPendulumBeatSolution (ω Ω t : ℝ) : Fin 2 → ℝ :=
  coupledPendulumSuperposition ω Ω (1 / 2) 0 (1 / 2) 0 t

/-- Definitional equation for `coupledPendulumBeatSolution`. -/
theorem coupledPendulumBeatSolution_def (ω Ω t : ℝ) :
    coupledPendulumBeatSolution ω Ω t =
      coupledPendulumSuperposition ω Ω (1 / 2) 0 (1 / 2) 0 t := by
  rfl

/-- Coordinate evaluation of `coupledPendulumBeatSolution`. -/
@[simp]
theorem coupledPendulumBeatSolution_apply (ω Ω t : ℝ) (i : Fin 2) :
    coupledPendulumBeatSolution ω Ω t i =
      1 / 2 * Real.cos (ω * t) +
        1 / 2 * Real.cos (Ω * t) * (if i = 0 then 1 else -1) := by
  rw [coupledPendulumBeatSolution_def]
  simp

/-- At `t = 0`, the first pendulum has unit displacement in `coupledPendulumBeatSolution`. -/
theorem coupledPendulumBeatSolution_zero_zero (ω Ω : ℝ) :
    coupledPendulumBeatSolution ω Ω 0 0 = 1 := by
  simp
  ring

/-- At `t = 0`, the second pendulum is at rest in equilibrium in
`coupledPendulumBeatSolution`. -/
theorem coupledPendulumBeatSolution_zero_one (ω Ω : ℝ) :
    coupledPendulumBeatSolution ω Ω 0 1 = 0 := by
  simp

/-- At `t = 0`, the velocity of `coupledPendulumBeatSolution` is zero. -/
theorem hasDerivAt_coupledPendulumBeatSolution_zero (ω Ω : ℝ) :
    HasDerivAt (coupledPendulumBeatSolution ω Ω) 0 0 := by
  have hd := hasDerivAt_coupledPendulumSuperposition ω Ω (1 / 2) 0 (1 / 2) 0 0
  have hzero : coupledPendulumSuperposition ω Ω (ω * 0) (-(ω * (1 / 2))) (Ω * 0)
      (-(Ω * (1 / 2))) 0 = 0 := by
    ext i
    simp
  rw [show coupledPendulumBeatSolution ω Ω =
      coupledPendulumSuperposition ω Ω (1 / 2) 0 (1 / 2) 0 from
    funext fun s ↦ coupledPendulumBeatSolution_def ω Ω s]
  rwa [hzero] at hd

/-- When `Ω ^ 2 = ω ^ 2 + 2 * α`, `coupledPendulumBeatSolution` solves the matrix ODE for all
`t : ℝ`. -/
theorem coupledPendulumBeatSolution_solves_ode {ω Ω α : ℝ}
    (hΩ : Ω ^ 2 = ω ^ 2 + 2 * α) (t : ℝ) :
    deriv (deriv (coupledPendulumBeatSolution ω Ω)) t =
      -(coupledPendulumMatrix ω α *ᵥ coupledPendulumBeatSolution ω Ω t) := by
  rw [show coupledPendulumBeatSolution ω Ω =
      coupledPendulumSuperposition ω Ω (1 / 2) 0 (1 / 2) 0 from
    funext fun s ↦ coupledPendulumBeatSolution_def ω Ω s]
  exact coupledPendulumSuperposition_solves_ode hΩ (1 / 2) 0 (1 / 2) 0 t

/-- Uniqueness of the beat solution: when `ω ≠ 0`, `Ω ≠ 0`, and `Ω ^ 2 = ω ^ 2 + 2 * α`, any
twice-differentiable solution `x` to `x'' = -M x` with initial position `x(0) = (1, 0)ᵀ` and
initial velocity `x'(0) = 0` coincides everywhere with `coupledPendulumBeatSolution ω Ω`. -/
theorem coupledPendulumBeatSolution_unique
    {x x' x'' : ℝ → Fin 2 → ℝ} {ω Ω α : ℝ}
    (hΩ : Ω ^ 2 = ω ^ 2 + 2 * α) (hω : ω ≠ 0) (hΩne : Ω ≠ 0)
    (hx' : ∀ t, HasDerivAt x (x' t) t) (hx'' : ∀ t, HasDerivAt x' (x'' t) t)
    (hode : ∀ t, x'' t = -(coupledPendulumMatrix ω α *ᵥ x t))
    (hx00 : x 0 0 = 1) (hx01 : x 0 1 = 0) (hx'0 : x' 0 = 0) :
    ∀ t : ℝ, x t = coupledPendulumBeatSolution ω Ω t := by
  intro t
  have heq := coupledPendulum_eq_superposition hΩ hω hΩne hx' hx'' hode t
  have hx'00 : x' 0 0 = 0 := congrFun hx'0 0
  have hx'01 : x' 0 1 = 0 := congrFun hx'0 1
  rw [heq, hx00, hx01, hx'00, hx'01]
  simp [coupledPendulumBeatSolution_def]

/-- When `α ≠ 0`, the initial beat state `(1, 0)ᵀ` is not an eigenvector of
`coupledPendulumMatrix ω α`. -/
theorem coupledPendulumBeatSolution_initial_not_eigenvector (ω Ω α μ : ℝ) (hα : α ≠ 0) :
    coupledPendulumMatrix ω α *ᵥ coupledPendulumBeatSolution ω Ω 0 ≠
      μ • coupledPendulumBeatSolution ω Ω 0 := by
  intro heq
  have h1 : (coupledPendulumMatrix ω α *ᵥ coupledPendulumBeatSolution ω Ω 0) 1 =
      (μ • coupledPendulumBeatSolution ω Ω 0) 1 := congrFun heq 1
  have h1' : -α = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  exact hα (neg_eq_zero.mp h1')

/-- Beat product identity for the first pendulum:
`x₁(t) = cos(((Ω + ω) / 2) * t) * cos(((Ω - ω) / 2) * t)`. -/
theorem coupledPendulumBeatSolution_apply_zero (ω Ω t : ℝ) :
    coupledPendulumBeatSolution ω Ω t 0 =
      Real.cos (((Ω + ω) / 2) * t) * Real.cos (((Ω - ω) / 2) * t) := by
  have h0 : coupledPendulumBeatSolution ω Ω t 0 =
      1 / 2 * Real.cos (ω * t) + 1 / 2 * Real.cos (Ω * t) := by
    simp
  have hsum : (ω * t + Ω * t) / 2 = ((Ω + ω) / 2) * t := by ring
  have hdiff : (ω * t - Ω * t) / 2 = -(((Ω - ω) / 2) * t) := by ring
  calc
    coupledPendulumBeatSolution ω Ω t 0
        = 1 / 2 * Real.cos (ω * t) + 1 / 2 * Real.cos (Ω * t) := h0
    _ = 1 / 2 * (Real.cos (ω * t) + Real.cos (Ω * t)) := by ring
    _ = 1 / 2 * (2 * Real.cos ((ω * t + Ω * t) / 2) * Real.cos ((ω * t - Ω * t) / 2)) := by
        rw [Real.cos_add_cos]
    _ = Real.cos (((Ω + ω) / 2) * t) * Real.cos (((Ω - ω) / 2) * t) := by
        rw [hsum, hdiff, Real.cos_neg]
        ring

/-- Beat product identity for the second pendulum:
`x₂(t) = sin(((Ω + ω) / 2) * t) * sin(((Ω - ω) / 2) * t)`. -/
theorem coupledPendulumBeatSolution_apply_one (ω Ω t : ℝ) :
    coupledPendulumBeatSolution ω Ω t 1 =
      Real.sin (((Ω + ω) / 2) * t) * Real.sin (((Ω - ω) / 2) * t) := by
  have h1 : coupledPendulumBeatSolution ω Ω t 1 =
      1 / 2 * Real.cos (ω * t) - 1 / 2 * Real.cos (Ω * t) := by
    simp
    ring
  have hsum : (ω * t + Ω * t) / 2 = ((Ω + ω) / 2) * t := by ring
  have hdiff : (ω * t - Ω * t) / 2 = -(((Ω - ω) / 2) * t) := by ring
  calc
    coupledPendulumBeatSolution ω Ω t 1
        = 1 / 2 * Real.cos (ω * t) - 1 / 2 * Real.cos (Ω * t) := h1
    _ = 1 / 2 * (Real.cos (ω * t) - Real.cos (Ω * t)) := by ring
    _ = 1 / 2 * (-2 * Real.sin ((ω * t + Ω * t) / 2) * Real.sin ((ω * t - Ω * t) / 2)) := by
        rw [Real.cos_sub_cos]
    _ = Real.sin (((Ω + ω) / 2) * t) * Real.sin (((Ω - ω) / 2) * t) := by
        rw [hsum, hdiff, Real.sin_neg]
        ring

/-- Complete energy transfer in the beat solution when `ω < Ω`: at the positive transfer time
`t = π / (Ω - ω)`, the first pendulum momentarily stops (`x₁(t) = 0`) while the second reaches
the full beat-envelope factor `sin(((Ω - ω) / 2) * t) = 1`. -/
theorem coupledPendulumBeatSolution_transfer {ω Ω : ℝ} (hωΩ : ω < Ω) :
    0 < Real.pi / (Ω - ω) ∧
      coupledPendulumBeatSolution ω Ω (Real.pi / (Ω - ω)) 0 = 0 ∧
      coupledPendulumBeatSolution ω Ω (Real.pi / (Ω - ω)) 1 =
        Real.sin (((Ω + ω) / 2) * (Real.pi / (Ω - ω))) := by
  have hpos : 0 < Ω - ω := sub_pos.mpr hωΩ
  have harg : ((Ω - ω) / 2) * (Real.pi / (Ω - ω)) = Real.pi / 2 := by
    field_simp [hpos.ne']
  refine ⟨div_pos Real.pi_pos hpos, ?_, ?_⟩
  · rw [coupledPendulumBeatSolution_apply_zero, harg, Real.cos_pi_div_two, mul_zero]
  · rw [coupledPendulumBeatSolution_apply_one, harg, Real.sin_pi_div_two, mul_one]

/-- Return to the first pendulum after one beat half-period: at `t = 2 * π / (Ω - ω)`, the
second pendulum returns to zero displacement while the first regains full beat-envelope
amplitude. -/
theorem coupledPendulumBeatSolution_return {ω Ω : ℝ} (hωΩ : ω < Ω) :
    0 < 2 * Real.pi / (Ω - ω) ∧
      coupledPendulumBeatSolution ω Ω (2 * Real.pi / (Ω - ω)) 0 =
        -Real.cos (((Ω + ω) / 2) * (2 * Real.pi / (Ω - ω))) ∧
      coupledPendulumBeatSolution ω Ω (2 * Real.pi / (Ω - ω)) 1 = 0 := by
  have hpos : 0 < Ω - ω := sub_pos.mpr hωΩ
  have harg : ((Ω - ω) / 2) * (2 * Real.pi / (Ω - ω)) = Real.pi := by
    field_simp [hpos.ne']
  refine ⟨div_pos (mul_pos zero_lt_two Real.pi_pos) hpos, ?_, ?_⟩
  · rw [coupledPendulumBeatSolution_apply_zero, harg, Real.cos_pi, mul_neg_one]
  · rw [coupledPendulumBeatSolution_apply_one, harg, Real.sin_pi, mul_zero]

/-- Concrete positive-parameter witness (`ω = 1`, `α = 3 / 2`, `Ω = 2`) showing joint
realizability of the coupled-pendulum ODE, distinct eigenfrequencies, non-eigenstate initial beat
condition, and complete energy transfer. -/
theorem coupledPendulum_witness :
    let ω : ℝ := 1
    let α : ℝ := 3 / 2
    let Ω : ℝ := 2
    Ω ^ 2 = ω ^ 2 + 2 * α ∧
      ω < Ω ∧
      (∀ t : ℝ, deriv (deriv (coupledPendulumBeatSolution ω Ω)) t =
        -(coupledPendulumMatrix ω α *ᵥ coupledPendulumBeatSolution ω Ω t)) ∧
      (∀ μ : ℝ, coupledPendulumMatrix ω α *ᵥ coupledPendulumBeatSolution ω Ω 0 ≠
        μ • coupledPendulumBeatSolution ω Ω 0) ∧
      coupledPendulumBeatSolution ω Ω Real.pi 0 = 0 ∧
      coupledPendulumBeatSolution ω Ω Real.pi 1 = Real.sin (3 * Real.pi / 2) := by
  intro ω α Ω
  have hΩ : Ω ^ 2 = ω ^ 2 + 2 * α := by norm_num [ω, α, Ω]
  have hωΩ : ω < Ω := by norm_num [ω, Ω]
  have ht : Real.pi / (Ω - ω) = Real.pi := by norm_num [ω, Ω]
  have harg : ((Ω + ω) / 2) * Real.pi = 3 * Real.pi / 2 := by
    norm_num [ω, Ω]
    ring
  have htr := coupledPendulumBeatSolution_transfer hωΩ
  rw [ht, harg] at htr
  refine ⟨hΩ, hωΩ, fun t ↦ coupledPendulumBeatSolution_solves_ode hΩ t, ?_, htr.2.1, htr.2.2⟩
  intro μ
  exact coupledPendulumBeatSolution_initial_not_eigenvector ω Ω α μ (by norm_num [α])

end Papers.arxiv_2106_15068
