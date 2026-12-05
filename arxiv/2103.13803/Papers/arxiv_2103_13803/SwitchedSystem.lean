module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Derevianko, Petr Vašík, "Solver-free
   optimal control for Linear Dynamical Switched System by means of Geometric Algebra",
   arXiv:2103.13803, https://arxiv.org/abs/2103.13803. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2103_13803.ContactPoints
public import Papers.arxiv_2103_13803.Defs
public import Papers.arxiv_2103_13803.Scalor
public import Papers.arxiv_2103_13803.SwitchedSystemDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sections 4 & 5: Harmonic Oscillators, Controllability, GAC Algorithm, and Optimality

This module formalizes the core mathematical results of Sections 4 (``, lines
813–894) and 5 (``, lines 895–930) of Anna Derevianko and Petr Vašík, *"Solver-free
optimal control for Linear Dynamical Switched System by means of Geometric Algebra"*
(`arXiv:2103.13803v1`), building on `Defs`, `Scalor`, `ContactPoints`, and `SwitchedSystemDefs`,
verified under standard Lean axioms:

* **Section 4 (``)**:
  - `oscillatorMatrix`, its elliptic/spectral invariants, explicit ODE trajectory
    `(oscillatorSolX, oscillatorSolY)` (plus line 867 formula discrepancy), and conservation along
    arbitrary `IsSwitchedTrajectory` curves (`oscillator_quad_const_of_isSwitchedTrajectory`).
  - Full conic rotation angle diagonalization (`conicRotationAngle_diagonalizes`), line 876
    formula discrepancy (`errata_conicRotationAngle_formula_counterexample`), and line 874
    nonzero-trace discrepancy (`errata_nonzero_trace_no_pure_imaginary_eigenvalues`).
  - General controllability on $\mathbb{R}^2 \setminus \{0\}$
    (`exists_ellipticQuad_ratio_min_max`, `pureImaginary_switched_isControllableOn`,
    `springPendulum_isControllableOn`).
* **Section 5 (``)**:
  - Step 3 GAC ray scaling (`repairedStep3ScaleFactor`, `step3_final_ellipse_gac`, line 905
    discrepancy) and Step 4 CRA midline selector (`step4_midline_inner_selector`, line 911).
  - Step 5 circumscribed scale progression (`circumscribedScaleSeq`,
    `exists_circumscribedScaleSeq_ge`), `modeOneRunCount`, trajectory-level energy bounds
    (`isSwitchedTrajectory_ellipticQuad_bound`), and switching-count optimality on
    `IsSwitchedTrajectory` (`circumscribed_minimizes_switch_count_trajectory`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

open Matrix

/-! ## Section 4: Harmonic Oscillator Matrix, Explicit Solution, and Trajectory Conservation -/

/-- The $2 \times 2$ undamped harmonic oscillator matrix
$A_i = \begin{pmatrix} 0 & 1 \\ -\alpha & 0 \end{pmatrix}$ (`sws_plain.tex`, lines 840–873). -/
def oscillatorMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -α, 0]

theorem oscillatorMatrix_def (α : ℝ) :
    oscillatorMatrix α = !![0, 1; -α, 0] := by rfl

@[simp] theorem oscillatorMatrix_zero_zero (α : ℝ) : oscillatorMatrix α 0 0 = 0 := by rfl
@[simp] theorem oscillatorMatrix_zero_one (α : ℝ) : oscillatorMatrix α 0 1 = 1 := by rfl
@[simp] theorem oscillatorMatrix_one_zero (α : ℝ) : oscillatorMatrix α 1 0 = -α := by rfl
@[simp] theorem oscillatorMatrix_one_one (α : ℝ) : oscillatorMatrix α 1 1 = 0 := by rfl

@[simp]
theorem trace_oscillatorMatrix (α : ℝ) : Matrix.trace (oscillatorMatrix α) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem det_oscillatorMatrix (α : ℝ) : Matrix.det (oscillatorMatrix α) = α := by
  simp [Matrix.det_fin_two]

/-- Action of `oscillatorMatrix α` on $(x, y)^T$: $(y, -\alpha x)^T$. -/
theorem oscillatorMatrix_mulVec (α : ℝ) (v : Fin 2 → ℝ) :
    (oscillatorMatrix α).mulVec v = ![v 1, -α * v 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For $\alpha > 0$, `oscillatorMatrix α` is pure-imaginary elliptic. -/
theorem isPureImaginaryElliptic_oscillatorMatrix {α : ℝ} (hα : 0 < α) :
    IsPureImaginaryElliptic (oscillatorMatrix α) :=
  (isPureImaginaryElliptic_iff _).mpr ⟨trace_oscillatorMatrix α, by simpa using hα⟩

/-- On `oscillatorMatrix α`, `ellipticQuad` simplifies to $\alpha x^2 + y^2$. -/
theorem oscillatorQuad_eq_ellipticQuad (α : ℝ) (p : Fin 2 → ℝ) :
    ellipticQuad (oscillatorMatrix α) p = α * p 0 ^ 2 + p 1 ^ 2 := by
  rw [ellipticQuad_apply]; simp

/-- Position $x(t) = \gamma_1 \sin(\sqrt{\alpha_1} t) + \gamma_2 \cos(\sqrt{\alpha_1} t)$
(`sws_plain.tex`, line 866). -/
def oscillatorSolX (α₁ γ₁ γ₂ t : ℝ) : ℝ :=
  γ₁ * Real.sin (Real.sqrt α₁ * t) + γ₂ * Real.cos (Real.sqrt α₁ * t)

theorem oscillatorSolX_def (α₁ γ₁ γ₂ t : ℝ) :
    oscillatorSolX α₁ γ₁ γ₂ t =
      γ₁ * Real.sin (Real.sqrt α₁ * t) + γ₂ * Real.cos (Real.sqrt α₁ * t) := by rfl

/-- Velocity $y(t) = \dot{x}(t) = \sqrt{\alpha_1}\gamma_1 \cos(\sqrt{\alpha_1} t) -
\sqrt{\alpha_1}\gamma_2 \sin(\sqrt{\alpha_1} t)$ (repaired from line 867 of `sws_plain.tex`). -/
def oscillatorSolY (α₁ γ₁ γ₂ t : ℝ) : ℝ :=
  Real.sqrt α₁ * γ₁ * Real.cos (Real.sqrt α₁ * t) -
    Real.sqrt α₁ * γ₂ * Real.sin (Real.sqrt α₁ * t)

theorem oscillatorSolY_def (α₁ γ₁ γ₂ t : ℝ) :
    oscillatorSolY α₁ γ₁ γ₂ t =
      Real.sqrt α₁ * γ₁ * Real.cos (Real.sqrt α₁ * t) -
        Real.sqrt α₁ * γ₂ * Real.sin (Real.sqrt α₁ * t) := by rfl

/-- State vector $\mathbf{x}(t) = (x(t), y(t))^T$ of the undamped oscillator solution. -/
def oscillatorSolVec (α₁ γ₁ γ₂ t : ℝ) : Fin 2 → ℝ :=
  ![oscillatorSolX α₁ γ₁ γ₂ t, oscillatorSolY α₁ γ₁ γ₂ t]

theorem oscillatorSolVec_def (α₁ γ₁ γ₂ t : ℝ) :
    oscillatorSolVec α₁ γ₁ γ₂ t =
      ![oscillatorSolX α₁ γ₁ γ₂ t, oscillatorSolY α₁ γ₁ γ₂ t] := by rfl

@[simp] theorem oscillatorSolVec_zero (α₁ γ₁ γ₂ t : ℝ) :
    oscillatorSolVec α₁ γ₁ γ₂ t 0 = oscillatorSolX α₁ γ₁ γ₂ t := by rfl
@[simp] theorem oscillatorSolVec_one (α₁ γ₁ γ₂ t : ℝ) :
    oscillatorSolVec α₁ γ₁ γ₂ t 1 = oscillatorSolY α₁ γ₁ γ₂ t := by rfl

/-- Printed display formula for $y(t)$ on line 867 of `sws_plain.tex`. -/
def printedOscillatorSolY (α₁ γ₁ γ₂ t : ℝ) : ℝ :=
  Real.sqrt α₁ * γ₁ * Real.sin (Real.sqrt α₁ * t) -
    Real.sqrt α₁ * γ₂ * Real.cos (Real.sqrt α₁ * t)

theorem printedOscillatorSolY_def (α₁ γ₁ γ₂ t : ℝ) :
    printedOscillatorSolY α₁ γ₁ γ₂ t =
      Real.sqrt α₁ * γ₁ * Real.sin (Real.sqrt α₁ * t) -
        Real.sqrt α₁ * γ₂ * Real.cos (Real.sqrt α₁ * t) := by rfl

/-- Time derivative of `oscillatorSolX`: $\dot{x}(t) = y(t)$. -/
theorem hasDerivAt_oscillatorSolX (α₁ γ₁ γ₂ t : ℝ) :
    HasDerivAt (oscillatorSolX α₁ γ₁ γ₂) (oscillatorSolY α₁ γ₁ γ₂ t) t := by
  have hinner : HasDerivAt (fun s => Real.sqrt α₁ * s) (Real.sqrt α₁) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt α₁)
  have hd := (((Real.hasDerivAt_sin (Real.sqrt α₁ * t)).comp t hinner).const_mul γ₁).add
    (((Real.hasDerivAt_cos (Real.sqrt α₁ * t)).comp t hinner).const_mul γ₂)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  rw [oscillatorSolY_def]; ring

/-- Time derivative of `oscillatorSolY` for $\alpha_1 \ge 0$: $\dot{y}(t) = -\alpha_1 x(t)$. -/
theorem hasDerivAt_oscillatorSolY {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (γ₁ γ₂ t : ℝ) :
    HasDerivAt (oscillatorSolY α₁ γ₁ γ₂) (-α₁ * oscillatorSolX α₁ γ₁ γ₂ t) t := by
  have hinner : HasDerivAt (fun s => Real.sqrt α₁ * s) (Real.sqrt α₁) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt α₁)
  have hd := (((Real.hasDerivAt_cos (Real.sqrt α₁ * t)).comp t hinner).const_mul
    (Real.sqrt α₁ * γ₁)).sub
    (((Real.hasDerivAt_sin (Real.sqrt α₁ * t)).comp t hinner).const_mul (Real.sqrt α₁ * γ₂))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  rw [oscillatorSolX_def]
  have hsq : Real.sqrt α₁ * Real.sqrt α₁ = α₁ := Real.mul_self_sqrt hα₁
  calc Real.sqrt α₁ * γ₁ * (-Real.sin (Real.sqrt α₁ * t) * Real.sqrt α₁) -
        Real.sqrt α₁ * γ₂ * (Real.cos (Real.sqrt α₁ * t) * Real.sqrt α₁)
      = -(Real.sqrt α₁ * Real.sqrt α₁) *
          (γ₁ * Real.sin (Real.sqrt α₁ * t) + γ₂ * Real.cos (Real.sqrt α₁ * t)) := by ring
    _ = -α₁ * (γ₁ * Real.sin (Real.sqrt α₁ * t) + γ₂ * Real.cos (Real.sqrt α₁ * t)) := by
        rw [hsq]

/-- `(oscillatorSolX, oscillatorSolY)` satisfies
$\dot{\mathbf{x}}(t) = (\mathrm{oscillatorMatrix}\,\alpha_1)\mathbf{x}(t)$. -/
theorem oscillatorSolVec_ode_eq (α₁ γ₁ γ₂ t : ℝ) :
    ![oscillatorSolY α₁ γ₁ γ₂ t, -α₁ * oscillatorSolX α₁ γ₁ γ₂ t] =
      (oscillatorMatrix α₁).mulVec (oscillatorSolVec α₁ γ₁ γ₂ t) := by
  rw [oscillatorMatrix_mulVec]; rfl

/-- Counterexample showing `printedOscillatorSolY` (line 867) fails $\dot{x}(t) = y(t)$ for
$\alpha_1 = 1, \gamma_1 = 1, \gamma_2 = 0$ at $t = 0$. See `README.md`
(`## Formalization Notes`). -/
theorem errata_oscillatorSolY_not_derivative_counterexample :
    HasDerivAt (oscillatorSolX 1 1 0) 1 0 ∧
    printedOscillatorSolY 1 1 0 0 = 0 ∧
    (1 : ℝ) ≠ printedOscillatorSolY 1 1 0 0 := by
  have hderiv := hasDerivAt_oscillatorSolX 1 1 0 0
  have hy0 : oscillatorSolY 1 1 0 0 = 1 := by simp [oscillatorSolY]
  have hprinted : printedOscillatorSolY 1 1 0 0 = 0 := by simp [printedOscillatorSolY]
  rw [hy0] at hderiv
  exact ⟨hderiv, hprinted, by rw [hprinted]; norm_num⟩

/-- Energy conservation along the explicit oscillator trajectory
(`sws_plain.tex`, lines 866–874). -/
theorem oscillatorSol_on_ellipse {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (γ₁ γ₂ t : ℝ) :
    α₁ * (oscillatorSolX α₁ γ₁ γ₂ t) ^ 2 + (oscillatorSolY α₁ γ₁ γ₂ t) ^ 2 =
      α₁ * (γ₁ ^ 2 + γ₂ ^ 2) := by
  unfold oscillatorSolX oscillatorSolY
  have hsq : Real.sqrt α₁ ^ 2 = α₁ := Real.sq_sqrt hα₁
  have htrig := Real.sin_sq_add_cos_sq (Real.sqrt α₁ * t)
  calc α₁ * (γ₁ * Real.sin (Real.sqrt α₁ * t) + γ₂ * Real.cos (Real.sqrt α₁ * t)) ^ 2 +
        (Real.sqrt α₁ * γ₁ * Real.cos (Real.sqrt α₁ * t) -
          Real.sqrt α₁ * γ₂ * Real.sin (Real.sqrt α₁ * t)) ^ 2
      = α₁ * (γ₁ * Real.sin (Real.sqrt α₁ * t) + γ₂ * Real.cos (Real.sqrt α₁ * t)) ^ 2 +
        Real.sqrt α₁ ^ 2 *
          (γ₁ * Real.cos (Real.sqrt α₁ * t) - γ₂ * Real.sin (Real.sqrt α₁ * t)) ^ 2 := by ring
    _ = α₁ * (γ₁ ^ 2 + γ₂ ^ 2) *
          (Real.sin (Real.sqrt α₁ * t) ^ 2 + Real.cos (Real.sqrt α₁ * t) ^ 2) := by
        rw [hsq]; ring
    _ = α₁ * (γ₁ ^ 2 + γ₂ ^ 2) := by rw [htrig, mul_one]

/-- Every non-trivial oscillator trajectory lies on `ipnsSet (axisAlignedEllipseIPNS a b)`. -/
theorem oscillatorSol_mem_ipnsSet_axisAlignedEllipseIPNS {α₁ γ₁ γ₂ : ℝ}
    (hα₁ : 0 < α₁) (hγ : 0 < γ₁ ^ 2 + γ₂ ^ 2) (t : ℝ) :
    (oscillatorSolX α₁ γ₁ γ₂ t, oscillatorSolY α₁ γ₁ γ₂ t) ∈
      ipnsSet (axisAlignedEllipseIPNS
        (Real.sqrt (γ₁ ^ 2 + γ₂ ^ 2)) (Real.sqrt (α₁ * (γ₁ ^ 2 + γ₂ ^ 2)))) := by
  have ha : Real.sqrt (γ₁ ^ 2 + γ₂ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hγ
  have hb : Real.sqrt (α₁ * (γ₁ ^ 2 + γ₂ ^ 2)) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hα₁ hγ)
  rw [mem_ipnsSet_axisAlignedEllipseIPNS_iff ha hb, Real.sq_sqrt hγ.le,
    Real.sq_sqrt (mul_pos hα₁ hγ).le]
  have hcons := oscillatorSol_on_ellipse hα₁.le γ₁ γ₂ t
  have hne : α₁ * (γ₁ ^ 2 + γ₂ ^ 2) ≠ 0 := (mul_pos hα₁ hγ).ne'
  calc oscillatorSolX α₁ γ₁ γ₂ t ^ 2 / (γ₁ ^ 2 + γ₂ ^ 2) +
        oscillatorSolY α₁ γ₁ γ₂ t ^ 2 / (α₁ * (γ₁ ^ 2 + γ₂ ^ 2))
      = (α₁ * oscillatorSolX α₁ γ₁ γ₂ t ^ 2 + oscillatorSolY α₁ γ₁ γ₂ t ^ 2) /
          (α₁ * (γ₁ ^ 2 + γ₂ ^ 2)) := by field_simp [hne, hγ.ne']
    _ = 1 := by rw [hcons, div_self hne]

private theorem ellipticQuad_interval_const_of_isSwitchedTrajectory {n k : ℕ}
    {A : Fin n → Matrix (Fin 2) (Fin 2) ℝ}
    {sched : SwitchingSchedule n k} {x : ℝ → (Fin 2 → ℝ)} {A₀ B₀ : Fin 2 → ℝ}
    (hx : IsSwitchedTrajectory (linearSwitchedSystem A) sched x A₀ B₀)
    (i : Fin k) (hAi : IsPureImaginaryElliptic (A (sched.σ i)))
    {t : ℝ} (ht : t ∈ Set.Icc (sched.τ i.castSucc) (sched.τ i.succ)) :
    ellipticQuad (A (sched.σ i)) (x t) =
      ellipticQuad (A (sched.σ i)) (x (sched.τ i.castSucc)) := by
  have hd := ((isSwitchedTrajectory_iff _ _ _ _ _).mp hx).2.2.2 i
  refine ellipticQuad_const_of_hasDerivWithinAt hAi (fun s hs j => ?_) t ht
  simpa only [linearSwitchedSystem_f] using hd s hs j

/-- **Arbitrary switched-trajectory conservation for harmonic oscillators**: along any
`IsSwitchedTrajectory` of `oscillatorMatrix (α m)` ($\alpha_m > 0$), $\alpha_{\sigma_i} x_0(t)^2
+ x_1(t)^2$ is constant on every switching interval $[\tau_i, \tau_{i+1}]$ (`sws_plain.tex`,
lines 860–873). -/
theorem oscillator_quad_const_of_isSwitchedTrajectory {n k : ℕ}
    (α : Fin n → ℝ) (hα : ∀ m, 0 < α m)
    {sched : SwitchingSchedule n k} {x : ℝ → (Fin 2 → ℝ)} {A B : Fin 2 → ℝ}
    (hx : IsSwitchedTrajectory
      (linearSwitchedSystem fun m => oscillatorMatrix (α m)) sched x A B)
    (i : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (sched.τ i.castSucc) (sched.τ i.succ)) :
    α (sched.σ i) * x t 0 ^ 2 + x t 1 ^ 2 =
      α (sched.σ i) * x (sched.τ i.castSucc) 0 ^ 2 + x (sched.τ i.castSucc) 1 ^ 2 := by
  have hcons := ellipticQuad_interval_const_of_isSwitchedTrajectory hx i
    (isPureImaginaryElliptic_oscillatorMatrix (hα (sched.σ i))) ht
  simpa only [oscillatorQuad_eq_ellipticQuad] using hcons

/-- Global energy conservation $\alpha B_0^2 + B_1^2 = \alpha A_0^2 + A_1^2$ for any
single-oscillator trajectory of `oscillatorMatrix α` ($\alpha > 0$). -/
theorem oscillator_quad_const_of_single_mode {α : ℝ} (hα : 0 < α) {k : ℕ}
    {sched : SwitchingSchedule 1 k} {x : ℝ → (Fin 2 → ℝ)} {A B : Fin 2 → ℝ}
    (hx : IsSwitchedTrajectory (linearSwitchedSystem ![oscillatorMatrix α]) sched x A B) :
    α * B 0 ^ 2 + B 1 ^ 2 = α * A 0 ^ 2 + A 1 ^ 2 := by
  have hinv : ∀ r : ℕ, (hr : r ≤ k) →
      α * x (sched.τ ⟨r, Nat.lt_succ_of_le hr⟩) 0 ^ 2 +
        x (sched.τ ⟨r, Nat.lt_succ_of_le hr⟩) 1 ^ 2 = α * A 0 ^ 2 + A 1 ^ 2 := by
    intro r
    induction r with
    | zero =>
      intro _
      have hx0 : x (sched.τ ⟨0, Nat.succ_pos k⟩) = A :=
        ((isSwitchedTrajectory_iff _ _ _ _ _).mp hx).2.1
      rw [hx0]
    | succ r ih =>
      intro hr; let idx : Fin k := ⟨r, hr⟩
      have hab := sched.monotone_τ (show idx.castSucc ≤ idx.succ by simp [Fin.le_def])
      have hAi : IsPureImaginaryElliptic (![oscillatorMatrix α] (sched.σ idx)) := by
        rw [Fin.eq_zero (sched.σ idx)]; exact isPureImaginaryElliptic_oscillatorMatrix hα
      have hcons := ellipticQuad_interval_const_of_isSwitchedTrajectory hx idx hAi ⟨hab, le_rfl⟩
      rw [Fin.eq_zero (sched.σ idx)] at hcons
      simp only [Matrix.cons_val_zero, oscillatorQuad_eq_ellipticQuad] at hcons
      exact hcons.trans (ih (Nat.le_of_lt hr))
  have hxlast : x (sched.τ ⟨k, Nat.lt_succ_self k⟩) = B :=
    ((isSwitchedTrajectory_iff _ _ _ _ _).mp hx).2.2.1
  rw [← hxlast]; exact hinv k le_rfl

/-! ## Section 4: Conic Rotation Angle Formula and Trace Discrepancies -/

/-- Repaired conic rotation angle extraction from `conicMatrix v` (`sws_plain.tex`, lines
875–879, repairing the missing factor `2` in `2 * q₁₂` and `4 * q₁₂^2` in the discriminant). -/
def conicRotationAngle (v : ConicSpace) : ℝ :=
  let q11 := conicMatrix v 0 0
  let q12 := conicMatrix v 0 1
  let q22 := conicMatrix v 1 1
  if q12 ≠ 0 then
    Real.arctan ((1 / (2 * q12)) * (q22 - q11 - Real.sqrt ((q11 - q22) ^ 2 + 4 * q12 ^ 2)))
  else if q11 < q22 then 0
  else if q22 < q11 then Real.pi / 2
  else 0

theorem conicRotationAngle_def (v : ConicSpace) :
    conicRotationAngle v =
      let q11 := conicMatrix v 0 0
      let q12 := conicMatrix v 0 1
      let q22 := conicMatrix v 1 1
      if q12 ≠ 0 then
        Real.arctan ((1 / (2 * q12)) *
          (q22 - q11 - Real.sqrt ((q11 - q22) ^ 2 + 4 * q12 ^ 2)))
      else if q11 < q22 then 0
      else if q22 < q11 then Real.pi / 2
      else 0 := by rfl

/-- Literally printed rotation angle formula on line 876 of `sws_plain.tex`. -/
def printedConicRotationAngle (v : ConicSpace) : ℝ :=
  let q11 := conicMatrix v 0 0
  let q12 := conicMatrix v 0 1
  let q22 := conicMatrix v 1 1
  if q12 ≠ 0 then
    Real.arctan ((1 / q12) * (q22 - q11 - Real.sqrt ((q11 - q22) ^ 2 + q12)))
  else if q11 < q22 then 0
  else if q22 < q11 then Real.pi / 2
  else 0

theorem printedConicRotationAngle_def (v : ConicSpace) :
    printedConicRotationAngle v =
      let q11 := conicMatrix v 0 0
      let q12 := conicMatrix v 0 1
      let q22 := conicMatrix v 1 1
      if q12 ≠ 0 then
        Real.arctan ((1 / q12) * (q22 - q11 - Real.sqrt ((q11 - q22) ^ 2 + q12)))
      else if q11 < q22 then 0
      else if q22 < q11 then Real.pi / 2
      else 0 := by rfl

/-- For an axis-aligned conic ($q_{12} = 0$), `conicRotationAngle v` equals $0$ when
$q_{11} < q_{22}$ and $\frac{\pi}{2}$ when $q_{11} > q_{22}$ (`sws_plain.tex`, lines 877–878). -/
theorem conicRotationAngle_of_axisAligned {v : ConicSpace} (hq12 : conicMatrix v 0 1 = 0) :
    (conicMatrix v 0 0 < conicMatrix v 1 1 → conicRotationAngle v = 0) ∧
    (conicMatrix v 1 1 < conicMatrix v 0 0 → conicRotationAngle v = Real.pi / 2) := by
  constructor
  · intro hlt; simp [conicRotationAngle_def, hq12, hlt]
  · intro hgt
    have hnotlt : ¬ conicMatrix v 0 0 < conicMatrix v 1 1 := not_lt_of_ge hgt.le
    simp [conicRotationAngle_def, hq12, hnotlt, hgt]

/-- **Full Conic Rotation Diagonalization** (`sws_plain.tex`, lines 875–879): for EVERY
$v \in \mathbb{R}^{5,3}$ (both $q_{12} = 0$ and $q_{12} \neq 0$), `θ := conicRotationAngle v`
eliminates the mixed cross-coefficient in rotated coordinates. -/
theorem conicRotationAngle_diagonalizes (v : ConicSpace) :
    let θ := conicRotationAngle v
    let q₁₁ := conicMatrix v 0 0
    let q₁₂ := conicMatrix v 0 1
    let q₂₂ := conicMatrix v 1 1
    (q₂₂ - q₁₁) * Real.sin θ * Real.cos θ +
      q₁₂ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0 := by
  rw [conicRotationAngle_def]
  dsimp only
  set q₁₁ := conicMatrix v 0 0
  set q₁₂ := conicMatrix v 0 1
  set q₂₂ := conicMatrix v 1 1
  by_cases hq : q₁₂ ≠ 0
  · rw [ite_eq_left_iff.mpr fun h => absurd hq h]
    set R := Real.sqrt ((q₁₁ - q₂₂) ^ 2 + 4 * q₁₂ ^ 2)
    set t := (1 / (2 * q₁₂)) * (q₂₂ - q₁₁ - R)
    have hR2 : R ^ 2 = (q₁₁ - q₂₂) ^ 2 + 4 * q₁₂ ^ 2 := Real.sq_sqrt (by positivity)
    have ht_lin : 2 * q₁₂ * t - (q₂₂ - q₁₁) = -R := by dsimp [t]; field_simp [hq]; ring
    have ht_quad : 4 * q₁₂ * ((q₂₂ - q₁₁) * t + q₁₂ * (1 - t ^ 2)) = 0 := by
      have hsq : (2 * q₁₂ * t - (q₂₂ - q₁₁)) ^ 2 = (-R) ^ 2 := congrArg (· ^ 2) ht_lin
      rw [neg_sq, hR2] at hsq; linear_combination -hsq
    have hpoly : (q₂₂ - q₁₁) * t + q₁₂ * (1 - t ^ 2) = 0 :=
      (mul_eq_zero.mp ht_quad).resolve_left (mul_ne_zero (by norm_num) hq)
    have hsin : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
      have htan : Real.sin (Real.arctan t) / Real.cos (Real.arctan t) = t := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hcos_pos : 0 < Real.cos (Real.arctan t) := by
        rw [Real.cos_arctan]; exact div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
      exact (div_eq_iff hcos_pos.ne').mp htan
    have h_id : (q₂₂ - q₁₁) * Real.sin (Real.arctan t) * Real.cos (Real.arctan t) +
        q₁₂ * (Real.cos (Real.arctan t) ^ 2 - Real.sin (Real.arctan t) ^ 2) =
        Real.cos (Real.arctan t) ^ 2 * ((q₂₂ - q₁₁) * t + q₁₂ * (1 - t ^ 2)) := by
      rw [hsin]; ring
    rw [h_id, hpoly, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hq, not_not.mp hq, zero_mul, add_zero]
    split_ifs <;> simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- In rotated coordinates `(x', y') = (x cos θ + y sin θ, -x sin θ + y cos θ)` for
`θ := conicRotationAngle v`, the quadratic part of `conicMatrix v` is purely diagonal. -/
theorem conicRotationAngle_quad_diagonal (v : ConicSpace) (x y : ℝ) :
    let θ := conicRotationAngle v
    let q₁₁ := conicMatrix v 0 0
    let q₁₂ := conicMatrix v 0 1
    let q₂₂ := conicMatrix v 1 1
    let x' := x * Real.cos θ + y * Real.sin θ
    let y' := -x * Real.sin θ + y * Real.cos θ
    let l₁ := q₁₁ * Real.cos θ ^ 2 + 2 * q₁₂ * Real.sin θ * Real.cos θ + q₂₂ * Real.sin θ ^ 2
    let l₂ := q₁₁ * Real.sin θ ^ 2 - 2 * q₁₂ * Real.sin θ * Real.cos θ + q₂₂ * Real.cos θ ^ 2
    q₁₁ * x ^ 2 + 2 * q₁₂ * x * y + q₂₂ * y ^ 2 = l₁ * x' ^ 2 + l₂ * y' ^ 2 := by
  dsimp only
  set θ := conicRotationAngle v
  set q₁₁ := conicMatrix v 0 0; set q₁₂ := conicMatrix v 0 1; set q₂₂ := conicMatrix v 1 1
  have hdiag := conicRotationAngle_diagonalizes v
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hxy : 2 * (q₁₁ - q₂₂) * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
      8 * q₁₂ * Real.sin θ ^ 2 * Real.cos θ ^ 2 =
      2 * q₁₂ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 := by
    linear_combination -2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * hdiag
  calc q₁₁ * x ^ 2 + 2 * q₁₂ * x * y + q₂₂ * y ^ 2
      = q₁₁ * x ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 +
          x * y * (2 * q₁₂ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2) +
          q₂₂ * y ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 := by rw [htrig]; ring
    _ = _ := by
        rw [← hxy]
        linear_combination (-2 * x ^ 2 * Real.sin θ * Real.cos θ +
          2 * y ^ 2 * Real.sin θ * Real.cos θ) * hdiag

private theorem conicMatrix_quadEllipseIPNS_entries (a b c r : ℝ) :
    conicMatrix (quadEllipseIPNS (0, 0) a b c r) 0 0 = a ∧
    conicMatrix (quadEllipseIPNS (0, 0) a b c r) 0 1 = b ∧
    conicMatrix (quadEllipseIPNS (0, 0) a b c r) 1 1 = c := by
  rw [quadEllipseIPNS_def, conicMatrix_def]
  simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
    conicIPNS_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by ring, by ring, by ring⟩

/-- Counterexample showing `printedConicRotationAngle` (line 876) omits `2` in `2 q₁₂` and
`4 q₁₂^2` under the radical: `(1, -2, 2)` yields negative radicand `-1 < 0`, and the ellipse
`(4, 3, 5)` yields positive radicand `4 > 0` yet nonzero cross-coefficient `21 / 10`.
See `README.md` (`## Formalization Notes`). -/
theorem errata_conicRotationAngle_formula_counterexample :
    let v₁ := quadEllipseIPNS (0, 0) 1 (-2) 2 1
    let v₂ := quadEllipseIPNS (0, 0) 4 3 5 1
    let θ₂ := printedConicRotationAngle v₂
    (conicMatrix v₁ 0 0 - conicMatrix v₁ 1 1) ^ 2 + conicMatrix v₁ 0 1 = -1 ∧
    (-1 : ℝ) < 0 ∧
    0 < conicMatrix v₂ 0 0 ∧
    0 < conicMatrix v₂ 0 0 * conicMatrix v₂ 1 1 - conicMatrix v₂ 0 1 ^ 2 ∧
    0 < (conicMatrix v₂ 0 0 - conicMatrix v₂ 1 1) ^ 2 + conicMatrix v₂ 0 1 ∧
    (conicMatrix v₂ 1 1 - conicMatrix v₂ 0 0) * Real.sin θ₂ * Real.cos θ₂ +
      conicMatrix v₂ 0 1 * (Real.cos θ₂ ^ 2 - Real.sin θ₂ ^ 2) = 21 / 10 ∧
    (21 / 10 : ℝ) ≠ 0 := by
  dsimp only
  obtain ⟨h1_00, h1_01, h1_11⟩ := conicMatrix_quadEllipseIPNS_entries 1 (-2) 2 1
  obtain ⟨h2_00, h2_01, h2_11⟩ := conicMatrix_quadEllipseIPNS_entries 4 3 5 1
  have hθ2 : printedConicRotationAngle (quadEllipseIPNS (0, 0) 4 3 5 1) =
      Real.arctan (-1 / 3) := by
    rw [printedConicRotationAngle_def]; dsimp only; rw [h2_00, h2_01, h2_11]
    rw [ite_eq_left_iff.mpr fun h => absurd (by norm_num : (3 : ℝ) ≠ 0) h]
    congr 1
    rw [show (4 - 5 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hcos : Real.cos (Real.arctan (-1 / 3)) ^ 2 = 9 / 10 := by
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hsin : Real.sin (Real.arctan (-1 / 3)) = (-1 / 3) * Real.cos (Real.arctan (-1 / 3)) := by
    have htan : Real.sin (Real.arctan (-1 / 3)) / Real.cos (Real.arctan (-1 / 3)) = -1 / 3 := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hcos_pos : 0 < Real.cos (Real.arctan (-1 / 3)) := by
      rw [Real.cos_arctan]; exact div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
    exact (div_eq_iff hcos_pos.ne').mp htan
  refine ⟨by rw [h1_00, h1_01, h1_11]; norm_num, by norm_num,
    by rw [h2_00]; norm_num, by rw [h2_00, h2_01, h2_11]; norm_num,
    by rw [h2_00, h2_01, h2_11]; norm_num, ?_, by norm_num⟩
  rw [h2_00, h2_01, h2_11, hθ2, hsin]
  calc (5 - 4) * (-1 / 3 * Real.cos (Real.arctan (-1 / 3))) * Real.cos (Real.arctan (-1 / 3)) +
        3 * (Real.cos (Real.arctan (-1 / 3)) ^ 2 -
          (-1 / 3 * Real.cos (Real.arctan (-1 / 3))) ^ 2)
      = (7 / 3) * Real.cos (Real.arctan (-1 / 3)) ^ 2 := by ring
    _ = 21 / 10 := by rw [hcos]; norm_num

/-- **Line 874 Trace Statement Discrepancy**: Any $2 \times 2$ real matrix `A` with
`Matrix.trace A ≠ 0` is not pure-imaginary elliptic, has no nonzero pure imaginary eigenvalue
$i\omega$, gives any nonreal root $\mu$ real part $\frac{1}{2}\mathrm{Tr}(A) \neq 0$, and has at
least one eigenvalue with nonzero real part. -/
theorem errata_nonzero_trace_no_pure_imaginary_eigenvalues {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hTr : Matrix.trace A ≠ 0) :
    ¬ IsPureImaginaryElliptic A ∧
    (∀ ω : ℝ, ω ≠ 0 →
      ¬ (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot (Complex.I * ω)) ∧
    (∀ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ →
      μ.im ≠ 0 → 2 * μ.re = Matrix.trace A) ∧
    (∃ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ μ.re ≠ 0) := by
  have hchar : A.charpoly.map (algebraMap ℝ ℂ) = Polynomial.X ^ 2 -
      Polynomial.C (A.trace : ℂ) * Polynomial.X + Polynomial.C (A.det : ℂ) := by
    rw [Matrix.charpoly_fin_two]
    simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  have hroot_iff : ∀ μ : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := fun μ => by
    simp [Polynomial.IsRoot, hchar]
  refine ⟨fun hA => hTr hA.trace_eq_zero, ?_, ?_, ?_⟩
  · intro ω hω hrt
    rw [hroot_iff, mul_pow, Complex.I_sq] at hrt
    have him := congrArg Complex.im hrt
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, mul_zero, one_mul, add_zero, zero_add, neg_zero] at him
    exact (mul_eq_zero.mp (by linarith : A.trace * ω = 0)).elim hTr hω
  · intro μ hrt him_ne
    rw [hroot_iff] at hrt
    have him := congrArg Complex.im hrt
    simp only [sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.zero_im] at him
    linarith [(mul_eq_zero.mp (by linarith : (2 * μ.re - A.trace) * μ.im = 0)).resolve_right
      him_ne]
  · set δ : ℝ := A.trace ^ 2 - 4 * A.det
    by_cases hδ : 0 ≤ δ
    · have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
      have hquad : ∀ s : ℝ, s ^ 2 = δ →
          (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot (((A.trace + s) / 2 : ℝ) : ℂ) := fun s hs => by
        rw [hroot_iff]
        exact_mod_cast (show ((A.trace + s) / 2) ^ 2 - A.trace * ((A.trace + s) / 2) + A.det = 0
          by dsimp [δ] at hs; linear_combination hs / 4)
      by_cases h1 : (A.trace + Real.sqrt δ) / 2 = 0
      · refine ⟨(((A.trace - Real.sqrt δ) / 2 : ℝ) : ℂ), ?_, ?_⟩
        · simpa [sub_eq_add_neg] using hquad (-Real.sqrt δ) (by rw [neg_sq, hsq])
        · simp only [Complex.ofReal_re]; intro h2; apply hTr; linarith
      · exact ⟨(((A.trace + Real.sqrt δ) / 2 : ℝ) : ℂ), hquad (Real.sqrt δ) hsq,
          by simpa only [Complex.ofReal_re] using h1⟩
    · have hsq : Real.sqrt (-δ) ^ 2 = -δ := Real.sq_sqrt (by linarith)
      let μ : ℂ := ((A.trace / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt (-δ) / 2 : ℝ)
      have hμ_re : μ.re = A.trace / 2 := by simp [μ]
      have hμ_im : μ.im = Real.sqrt (-δ) / 2 := by simp [μ]
      refine ⟨μ, ?_, ?_⟩
      · rw [hroot_iff]
        apply Complex.ext
        · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re, hμ_re, hμ_im]
          dsimp [δ] at hsq; linear_combination -hsq / 4
        · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im, hμ_re, hμ_im]
          ring
      · rw [hμ_re]; exact div_ne_zero hTr two_ne_zero

/-! ## Section 5: Algorithm Steps 3 & 4 (Scale Factor and CRA Midline Selector) -/

/-- Printed Step 3 ratio $\frac{|\bar{n}_+ \cdot \mathcal{C}(B)|}{|\bar{n}_+ \cdot
\mathcal{C}(C)|}$ on line 905 of `sws_plain.tex`. -/
def printedStep3ScaleFactor (B C : ℝ × ℝ) : ℝ :=
  |gacInner nBarPlus (conicEmbed B)| / |gacInner nBarPlus (conicEmbed C)|

theorem printedStep3ScaleFactor_def (B C : ℝ × ℝ) :
    printedStep3ScaleFactor B C =
      |gacInner nBarPlus (conicEmbed B)| / |gacInner nBarPlus (conicEmbed C)| := by rfl

/-- True linear scale parameter $SP_1 = \sqrt{\frac{|\bar{n}_+ \cdot
\mathcal{C}(B)|}{|\bar{n}_+ \cdot \mathcal{C}(C)|}}$ (`sws_plain.tex`, lines 902–906, Prop. 3). -/
def repairedStep3ScaleFactor (B C : ℝ × ℝ) : ℝ :=
  Real.sqrt (|gacInner nBarPlus (conicEmbed B)| / |gacInner nBarPlus (conicEmbed C)|)

theorem repairedStep3ScaleFactor_def (B C : ℝ × ℝ) :
    repairedStep3ScaleFactor B C =
      Real.sqrt (|gacInner nBarPlus (conicEmbed B)| / |gacInner nBarPlus (conicEmbed C)|) := by
  rfl

/-- For $C \neq (0, 0)$ and $B = s \cdot C$, `printedStep3ScaleFactor (s • C) C = s ^ 2`. -/
theorem gacInner_nBarPlus_ratio_eq_sq_scale {C : ℝ × ℝ} (hC : C ≠ (0, 0)) (s : ℝ) :
    printedStep3ScaleFactor (s • C) C = s ^ 2 := by
  rw [printedStep3ScaleFactor_def, gacInner_nBarPlus_conicEmbed, gacInner_nBarPlus_conicEmbed]
  have hCpos : 0 < C.1 ^ 2 + C.2 ^ 2 := by
    by_contra hle; push Not at hle
    exact hC (Prod.ext (by nlinarith [sq_nonneg C.1, sq_nonneg C.2])
      (by nlinarith [sq_nonneg C.1, sq_nonneg C.2]))
  have hnum : (s • C).1 ^ 2 + (s • C).2 ^ 2 = s ^ 2 * (C.1 ^ 2 + C.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hnum, abs_of_nonpos (by nlinarith [sq_nonneg s]), abs_of_neg (by linarith)]
  have hden_ne : (1 / 2 : ℝ) * (C.1 ^ 2 + C.2 ^ 2) ≠ 0 := by linarith
  field_simp [hden_ne]

/-- Taking the square root in `repairedStep3ScaleFactor` recovers $SP_1 = s \ge 0$. -/
theorem repaired_step3_scaleFactor_eq {C : ℝ × ℝ} (hC : C ≠ (0, 0)) {s : ℝ} (hs : 0 ≤ s) :
    repairedStep3ScaleFactor (s • C) C = s := by
  rw [repairedStep3ScaleFactor_def, ← printedStep3ScaleFactor_def,
    gacInner_nBarPlus_ratio_eq_sq_scale hC s, Real.sqrt_sq hs]

/-- Counterexample showing `printedStep3ScaleFactor` (line 905) gives $4 \neq 2$ at $C = (1, 0)$,
$B = 2C$. See `README.md` (`## Formalization Notes`). -/
theorem errata_step3_scaleFactor_without_sqrt_counterexample :
    printedStep3ScaleFactor ((2 : ℝ) • ((1 : ℝ), (0 : ℝ))) (1, 0) = 4 ∧
    repairedStep3ScaleFactor ((2 : ℝ) • ((1 : ℝ), (0 : ℝ))) (1, 0) = 2 ∧
    printedStep3ScaleFactor ((2 : ℝ) • ((1 : ℝ), (0 : ℝ))) (1, 0) ≠ 2 := by
  have hC : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by simp
  have hp : printedStep3ScaleFactor ((2 : ℝ) • ((1 : ℝ), (0 : ℝ))) (1, 0) = 4 := by
    rw [gacInner_nBarPlus_ratio_eq_sq_scale hC 2]; norm_num
  exact ⟨hp, repaired_step3_scaleFactor_eq hC (by norm_num), by rw [hp]; norm_num⟩

/-- **Step 3 Final Ellipse GAC Construction** (`sws_plain.tex`, lines 902–906): scaling an
origin-centered ellipse $E_1$ containing $C$ by `scalor (repairedStep3ScaleFactor B C)`
(`scaleConicVec`) yields $E_f$ containing $B = s \cdot C$ ($s > 0$). -/
theorem step3_final_ellipse_gac {a b θ s : ℝ} {B C : ℝ × ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : 0 < s) (hB : B = s • C)
    (hC : C ∈ ipnsSet (ellipseIPNS a b 0 0 θ)) :
    let sp := repairedStep3ScaleFactor B C
    sp = s ∧
    versorConj (scalor sp) (ιGAC (ellipseIPNS a b 0 0 θ)) =
      ιGAC (scaleConicVec sp (ellipseIPNS a b 0 0 θ)) ∧
    ipnsSet (scaleConicVec sp (ellipseIPNS a b 0 0 θ)) =
      ipnsSet (ellipseIPNS (sp * a) (sp * b) 0 0 θ) ∧
    B ∈ ipnsSet (scaleConicVec sp (ellipseIPNS a b 0 0 θ)) := by
  have hC_ne : C ≠ (0, 0) := fun h0 => by
    rw [h0, mem_ipnsSet_ellipseIPNS_iff ha hb] at hC; simp at hC
  have hsp : repairedStep3ScaleFactor B C = s := by
    rw [hB]; exact repaired_step3_scaleFactor_eq hC_ne hs.le
  have hsp_pos : 0 < repairedStep3ScaleFactor B C := hsp ▸ hs
  have hB_eq : B = (s * C.1, s * C.2) := by rw [hB]; rfl
  refine ⟨hsp, versorConj_scalor_ιGAC hsp_pos _,
    ipnsSet_scaleConicVec_ellipseIPNS_origin hsp_pos ha hb θ, ?_⟩
  rw [hsp, hB_eq]
  exact (mem_ipnsSet_scaleConicVec_iff hs _ C).mpr hC

/-- **Step 4 Midline Inner-Product Selector** (`sws_plain.tex`, line 911): for a unit-normal
CRA midline `p := craToConicSpace ![0, n₁, n₂, d]` ($n_1^2 + n_2^2 = 1$) and orthogonal partner
`pOrth := craToConicSpace ![0, -n₂, n₁, d']`, GAC inner products with `e1, e2` extract `(n₁, n₂)`
and select the midline satisfying `|gacInner e1 p| ≤ |gacInner e2 p|`. -/
theorem step4_midline_inner_selector {n₁ n₂ : ℝ} (hn : n₁ ^ 2 + n₂ ^ 2 = 1) (d d' : ℝ) :
    let p := craToConicSpace ![0, n₁, n₂, d]
    let pOrth := craToConicSpace ![0, -n₂, n₁, d']
    gacInner e1 p = n₁ ∧ gacInner e2 p = n₂ ∧
    gacInner e1 p ^ 2 + gacInner e2 p ^ 2 = 1 ∧
    (|gacInner e1 p| ≤ |gacInner e2 p| ↔ |n₁| ≤ |n₂|) ∧
    (|gacInner e1 p| ≤ |gacInner e2 p| ↔ |gacInner e2 pOrth| ≤ |gacInner e1 pOrth|) ∧
    (|gacInner e1 p| ≤ |gacInner e2 p| ∨ |gacInner e1 pOrth| ≤ |gacInner e2 pOrth|) ∧
    (|gacInner e1 p| ≤ |gacInner e2 p| →
      ∀ q ∈ ipnsSet (craToConicSpace ![0, n₁, n₂, 0]), |q.2| ≤ |q.1|) := by
  dsimp only
  have he1p : gacInner e1 (craToConicSpace ![0, n₁, n₂, d]) = n₁ := by
    rw [gacInner_def, craToConicSpace_apply]; simp
  have he2p : gacInner e2 (craToConicSpace ![0, n₁, n₂, d]) = n₂ := by
    rw [gacInner_def, craToConicSpace_apply]; simp
  have he1o : gacInner e1 (craToConicSpace ![0, -n₂, n₁, d']) = -n₂ := by
    rw [gacInner_def, craToConicSpace_apply]; simp
  have he2o : gacInner e2 (craToConicSpace ![0, -n₂, n₁, d']) = n₁ := by
    rw [gacInner_def, craToConicSpace_apply]; simp
  refine ⟨he1p, he2p, by rw [he1p, he2p, hn], by rw [he1p, he2p], ?_, ?_, ?_⟩
  · rw [he1p, he2p, he1o, he2o, abs_neg]
  · rw [he1p, he2p, he1o, he2o, abs_neg]; exact le_total |n₁| |n₂|
  · rw [he1p, he2p, ipnsSet_craToConicSpace_line]
    intro hle q hq; rw [mem_ipnsSet_craLineIPNS_iff] at hq
    have habs : |n₂| * |q.2| = |n₁| * |q.1| := by
      rw [← abs_mul, show n₂ * q.2 = -(n₁ * q.1) by linarith, abs_neg, abs_mul]
    have hn2_pos : 0 < |n₂| := abs_pos.mpr fun hn2 => by
      have hn1 : n₁ = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hn2] using hle) (abs_nonneg n₁))
      rw [hn1, hn2] at hn; norm_num at hn
    exact le_of_mul_le_mul_left (habs ▸ mul_le_mul_of_nonneg_right hle (abs_nonneg q.1)) hn2_pos

/-! ## Sections 4 & 5: General Controllability on $\mathbb{R}^2 \setminus \{0\}$ -/

private noncomputable def unitCircleVec (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos θ, Real.sin θ]

private theorem unitCircleVec_ne_zero (θ : ℝ) : unitCircleVec θ ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0; have h2 := congrFun h0 1
  simp only [unitCircleVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1 h2
  linarith [Real.sin_sq_add_cos_sq θ, sq_eq_zero_iff.mpr h1, sq_eq_zero_iff.mpr h2]

private theorem continuous_ellipticQuad_unitCircle {A : Matrix (Fin 2) (Fin 2) ℝ} :
    Continuous (fun θ => ellipticQuad A (unitCircleVec θ)) := by
  by_cases h01 : 0 < A 0 1
  · rw [show (fun θ => ellipticQuad A (unitCircleVec θ)) = fun θ =>
        -(A 1 0) * Real.cos θ ^ 2 + 2 * A 0 0 * Real.cos θ * Real.sin θ +
          A 0 1 * Real.sin θ ^ 2 by ext θ; simp [ellipticQuad_apply, unitCircleVec, h01]]
    fun_prop
  · rw [show (fun θ => ellipticQuad A (unitCircleVec θ)) = fun θ =>
        A 1 0 * Real.cos θ ^ 2 - 2 * A 0 0 * Real.cos θ * Real.sin θ -
          A 0 1 * Real.sin θ ^ 2 by ext θ; simp [ellipticQuad_apply, unitCircleVec, h01]]
    fun_prop

private theorem exists_polar_unitCircle {p : Fin 2 → ℝ} (hp : p ≠ 0) :
    ∃ (r : ℝ) (θ : ℝ), 0 < r ∧ θ ∈ Set.Icc 0 (2 * Real.pi) ∧ p = r • unitCircleVec θ := by
  have hp2 : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    by_contra hle; push Not at hle
    exact hp (by ext i; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])
  let r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp2
  have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hp2.le
  let c := p 0 / r; let d := p 1 / r
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    dsimp [c, d]; rw [div_pow, div_pow, ← add_div, hr2, div_self hp2.ne']
  have hc_le : |c| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg d, sq_nonneg (c + 1)], by nlinarith [sq_nonneg d, sq_nonneg (c - 1)]⟩
  have hcos := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
  have hsin : Real.sin (Real.arccos c) = |d| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = d ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hd : 0 ≤ d
  · refine ⟨r, Real.arccos c, hr, ⟨Real.arccos_nonneg c, by linarith [Real.arccos_le_pi c,
      Real.pi_pos]⟩, ?_⟩
    ext i; fin_cases i
    · simp [unitCircleVec, hcos, c, mul_div_cancel₀ _ hr.ne']
    · simp [unitCircleVec, hsin, abs_of_nonneg hd, d, mul_div_cancel₀ _ hr.ne']
  · refine ⟨r, 2 * Real.pi - Real.arccos c, hr, ⟨by linarith [Real.arccos_le_pi c, Real.pi_pos],
      by linarith [Real.arccos_nonneg c]⟩, ?_⟩
    ext i; fin_cases i
    · simp [unitCircleVec, Real.cos_two_pi_sub, hcos, c, mul_div_cancel₀ _ hr.ne']
    · simp [unitCircleVec, Real.sin_two_pi_sub, hsin, abs_of_neg (not_le.mp hd), d,
        mul_div_cancel₀ _ hr.ne']

/-- **Extremal Quadratic-Form Ratio Theorem** (`sws_plain.tex`, lines 836, 856–873): for pure-
imaginary $2 \times 2$ matrices $A_1, A_2$ with non-proportional invariants, there exist
$\theta_{\min}, \theta_{\max} \in [0, 2\pi]$ and $0 < m_{\min} < m_{\max}$ achieved on the unit
circle such that $m_{\min} Q_1(p) \le Q_2(p) \le m_{\max} Q_1(p)$ for all $p \in \mathbb{R}^2$. -/
theorem exists_ellipticQuad_ratio_min_max {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : IsPureImaginaryElliptic A₁) (hA₂ : IsPureImaginaryElliptic A₂)
    (hnonprop : ¬ ∃ c : ℝ, ∀ p : Fin 2 → ℝ, ellipticQuad A₂ p = c * ellipticQuad A₁ p) :
    ∃ θ_min θ_max m_min m_max : ℝ, ∃ u_min u_max : Fin 2 → ℝ,
      θ_min ∈ Set.Icc 0 (2 * Real.pi) ∧
      θ_max ∈ Set.Icc 0 (2 * Real.pi) ∧
      0 < m_min ∧ m_min < m_max ∧
      u_min = ![Real.cos θ_min, Real.sin θ_min] ∧
      u_max = ![Real.cos θ_max, Real.sin θ_max] ∧
      u_min ≠ 0 ∧ u_max ≠ 0 ∧
      ellipticQuad A₂ u_min = m_min * ellipticQuad A₁ u_min ∧
      ellipticQuad A₂ u_max = m_max * ellipticQuad A₁ u_max ∧
      ∀ p : Fin 2 → ℝ,
        m_min * ellipticQuad A₁ p ≤ ellipticQuad A₂ p ∧
        ellipticQuad A₂ p ≤ m_max * ellipticQuad A₁ p := by
  let R : ℝ → ℝ := fun θ => ellipticQuad A₂ (unitCircleVec θ) / ellipticQuad A₁ (unitCircleVec θ)
  have hQ₁_pos : ∀ θ, 0 < ellipticQuad A₁ (unitCircleVec θ) := fun θ =>
    (ellipticQuad_pos_iff hA₁ _).mpr (unitCircleVec_ne_zero θ)
  have hR_cont : Continuous R :=
    continuous_ellipticQuad_unitCircle.div continuous_ellipticQuad_unitCircle
      (fun θ => (hQ₁_pos θ).ne')
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith [Real.pi_pos])
  obtain ⟨θ_min, hθ_min_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hR_cont.continuousOn
  obtain ⟨θ_max, hθ_max_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hR_cont.continuousOn
  let m_min := R θ_min; let m_max := R θ_max
  have hm_min_pos : 0 < m_min := div_pos
    ((ellipticQuad_pos_iff hA₂ _).mpr (unitCircleVec_ne_zero θ_min)) (hQ₁_pos θ_min)
  have hbounds : ∀ p : Fin 2 → ℝ,
      m_min * ellipticQuad A₁ p ≤ ellipticQuad A₂ p ∧
      ellipticQuad A₂ p ≤ m_max * ellipticQuad A₁ p := by
    intro p
    by_cases hp : p = 0
    · simp [hp, ellipticQuad_apply]
    · obtain ⟨r, θ, hr, hθ, hp_eq⟩ := exists_polar_unitCircle hp
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      rw [hp_eq, ellipticQuad_smul, ellipticQuad_smul]
      have hmin_mul := mul_le_mul_of_nonneg_right (hmin hθ) (hQ₁_pos θ).le
      have hmax_mul := mul_le_mul_of_nonneg_right (hmax hθ) (hQ₁_pos θ).le
      rw [div_mul_cancel₀ _ (hQ₁_pos θ).ne'] at hmin_mul hmax_mul
      exact ⟨by nlinarith [hr2], by nlinarith [hr2]⟩
  have hm_lt : m_min < m_max := lt_of_le_of_ne (hmin hθ_max_mem) fun heq =>
    hnonprop ⟨m_min, fun p => by linarith [(hbounds p).1, heq ▸ (hbounds p).2]⟩
  exact ⟨θ_min, θ_max, m_min, m_max, unitCircleVec θ_min, unitCircleVec θ_max,
    hθ_min_mem, hθ_max_mem, hm_min_pos, hm_lt, rfl, rfl,
    unitCircleVec_ne_zero θ_min, unitCircleVec_ne_zero θ_max,
    (div_mul_cancel₀ _ (hQ₁_pos θ_min).ne').symm,
    (div_mul_cancel₀ _ (hQ₁_pos θ_max).ne').symm, hbounds⟩

private theorem reach_ellipticQuad_via_unit {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : IsPureImaginaryElliptic A₁) (hA₂ : IsPureImaginaryElliptic A₂)
    {p u₀ : Fin 2 → ℝ} (hp : p ≠ 0) (hu₀ : u₀ ≠ 0) {m₀ θ₁ c_target : ℝ} (hm₀ : 0 < m₀)
    (hm_eq : ellipticQuad A₂ u₀ = m₀ * ellipticQuad A₁ u₀)
    (hθ₁ : ellipticQuad A₁ p * (ellipticQuad A₂ (unitCircleVec θ₁) /
      ellipticQuad A₁ (unitCircleVec θ₁)) / m₀ = c_target) :
    ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ ellipticQuad A₁ z = c_target ∧
      IsSwitchedPathFromTo (linearSwitchedSystem ![A₁, A₂]) p z := by
  have hc₀ : 0 < ellipticQuad A₁ p := (ellipticQuad_pos_iff hA₁ p).mpr hp
  have hQ₁_θ : 0 < ellipticQuad A₁ (unitCircleVec θ₁) :=
    (ellipticQuad_pos_iff hA₁ _).mpr (unitCircleVec_ne_zero θ₁)
  have hu₀_Q₁ : 0 < ellipticQuad A₁ u₀ := (ellipticQuad_pos_iff hA₁ _).mpr hu₀
  have hu₀_Q₂ : 0 < ellipticQuad A₂ u₀ := (ellipticQuad_pos_iff hA₂ _).mpr hu₀
  let s₁ := Real.sqrt (ellipticQuad A₁ p / ellipticQuad A₁ (unitCircleVec θ₁))
  let w := s₁ • unitCircleVec θ₁
  have hw_ne : w ≠ 0 :=
    smul_ne_zero (Real.sqrt_pos.mpr (div_pos hc₀ hQ₁_θ)).ne' (unitCircleVec_ne_zero θ₁)
  have hw_Q₁ : ellipticQuad A₁ w = ellipticQuad A₁ p := by
    rw [ellipticQuad_smul, Real.sq_sqrt (div_pos hc₀ hQ₁_θ).le, div_mul_cancel₀ _ hQ₁_θ.ne']
  have hw_Q₂ : ellipticQuad A₂ w = ellipticQuad A₁ p *
      (ellipticQuad A₂ (unitCircleVec θ₁) / ellipticQuad A₁ (unitCircleVec θ₁)) := by
    rw [ellipticQuad_smul, Real.sq_sqrt (div_pos hc₀ hQ₁_θ).le]; ring
  have hw_Q₂_pos : 0 < ellipticQuad A₂ w := (ellipticQuad_pos_iff hA₂ _).mpr hw_ne
  let s₂ := Real.sqrt (ellipticQuad A₂ w / ellipticQuad A₂ u₀)
  let z := s₂ • u₀
  have hz_ne : z ≠ 0 := smul_ne_zero (Real.sqrt_pos.mpr (div_pos hw_Q₂_pos hu₀_Q₂)).ne' hu₀
  have hz_Q₂ : ellipticQuad A₂ z = ellipticQuad A₂ w := by
    rw [ellipticQuad_smul, Real.sq_sqrt (div_pos hw_Q₂_pos hu₀_Q₂).le,
      div_mul_cancel₀ _ hu₀_Q₂.ne']
  have hz_Q₁ : ellipticQuad A₁ z = c_target := by
    rw [ellipticQuad_smul, Real.sq_sqrt (div_pos hw_Q₂_pos hu₀_Q₂).le, hm_eq, hw_Q₂]
    calc _ = ellipticQuad A₁ p * (ellipticQuad A₂ (unitCircleVec θ₁) /
              ellipticQuad A₁ (unitCircleVec θ₁)) / m₀ := by
            field_simp [hm₀.ne', hu₀_Q₁.ne']
      _ = c_target := hθ₁
  exact ⟨z, hz_ne, hz_Q₁, (isSwitchedPathFromTo_of_ellipticQuad_eq ![A₁, A₂] 0 hA₁ hp
    hw_Q₁.symm).trans (isSwitchedPathFromTo_of_ellipticQuad_eq ![A₁, A₂] 1 hA₂ hw_ne hz_Q₂.symm)⟩

private theorem reach_ellipticQuad_within_one_cycle {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : IsPureImaginaryElliptic A₁) (hA₂ : IsPureImaginaryElliptic A₂)
    {θ_min θ_max m_min m_max : ℝ} {u_min u_max : Fin 2 → ℝ}
    (hm_min : 0 < m_min) (hm_lt : m_min < m_max)
    (hu_min : u_min = unitCircleVec θ_min) (hu_max : u_max = unitCircleVec θ_max)
    (hmin_eq : ellipticQuad A₂ u_min = m_min * ellipticQuad A₁ u_min)
    (hmax_eq : ellipticQuad A₂ u_max = m_max * ellipticQuad A₁ u_max)
    (p : Fin 2 → ℝ) (hp : p ≠ 0) {c_target : ℝ}
    (hlo : (m_max / m_min)⁻¹ * ellipticQuad A₁ p ≤ c_target)
    (hhi : c_target ≤ (m_max / m_min) * ellipticQuad A₁ p) :
    ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ ellipticQuad A₁ z = c_target ∧
      IsSwitchedPathFromTo (linearSwitchedSystem ![A₁, A₂]) p z := by
  let c₀ := ellipticQuad A₁ p
  have hm_max : 0 < m_max := lt_trans hm_min hm_lt
  have hQ₁_pos : ∀ θ, 0 < ellipticQuad A₁ (unitCircleVec θ) := fun θ =>
    (ellipticQuad_pos_iff hA₁ _).mpr (unitCircleVec_ne_zero θ)
  let R : ℝ → ℝ := fun θ => ellipticQuad A₂ (unitCircleVec θ) / ellipticQuad A₁ (unitCircleVec θ)
  have hR_cont : Continuous R :=
    continuous_ellipticQuad_unitCircle.div continuous_ellipticQuad_unitCircle
      (fun θ => (hQ₁_pos θ).ne')
  have hR_min : R θ_min = m_min := by
    dsimp [R]
    rw [← hu_min, hmin_eq, mul_div_cancel_right₀ _ (by rw [hu_min]; exact (hQ₁_pos _).ne')]
  have hR_max : R θ_max = m_max := by
    dsimp [R]
    rw [← hu_max, hmax_eq, mul_div_cancel_right₀ _ (by rw [hu_max]; exact (hQ₁_pos _).ne')]
  by_cases hc : c₀ ≤ c_target
  · let g : ℝ → ℝ := fun θ => c₀ * R θ / m_min
    have hmem : c_target ∈ Set.uIcc (g θ_min) (g θ_max) := Set.Icc_subset_uIcc
      ⟨by dsimp [g]; rw [hR_min, mul_div_cancel_right₀ _ hm_min.ne']; exact hc,
       by dsimp [g]; rw [hR_max, show c₀ * m_max / m_min = m_max / m_min * c₀ by ring]; exact hhi⟩
    obtain ⟨θ₁, _, hθ₁⟩ := intermediate_value_uIcc
      ((continuous_const.mul hR_cont).div_const m_min).continuousOn hmem
    exact reach_ellipticQuad_via_unit hA₁ hA₂ hp (hu_min ▸ unitCircleVec_ne_zero θ_min)
      hm_min hmin_eq hθ₁
  · let g : ℝ → ℝ := fun θ => c₀ * R θ / m_max
    have hmem : c_target ∈ Set.uIcc (g θ_min) (g θ_max) := Set.Icc_subset_uIcc
      ⟨by
          dsimp [g]; rw [hR_min]
          rw [show c₀ * m_min / m_max = (m_max / m_min)⁻¹ * c₀ by rw [inv_div]; ring]
          exact hlo,
       by dsimp [g]; rw [hR_max, mul_div_cancel_right₀ _ hm_max.ne']; exact (not_le.mp hc).le⟩
    obtain ⟨θ₁, _, hθ₁⟩ := intermediate_value_uIcc
      ((continuous_const.mul hR_cont).div_const m_max).continuousOn hmem
    exact reach_ellipticQuad_via_unit hA₁ hA₂ hp (hu_max ▸ unitCircleVec_ne_zero θ_max)
      hm_max hmax_eq hθ₁

/-- **General Controllability Theorem on $\mathbb{R}^2 \setminus \{0\}$** (`sws_plain.tex`, lines
836, 856–873, 1084): any linear switched system of two pure-imaginary $2 \times 2$ matrices
`A₁, A₂` with non-proportional quadratic invariants is controllable on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem pureImaginary_switched_isControllableOn {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : IsPureImaginaryElliptic A₁) (hA₂ : IsPureImaginaryElliptic A₂)
    (hnonprop : ¬ ∃ c : ℝ, ∀ p : Fin 2 → ℝ, ellipticQuad A₂ p = c * ellipticQuad A₁ p) :
    IsControllableOn (linearSwitchedSystem ![A₁, A₂]) {p : Fin 2 → ℝ | p ≠ 0} := by
  obtain ⟨θ_min, θ_max, m_min, m_max, u_min, u_max, _, _, hm_min, hm_lt, hu_min, hu_max,
    _, _, hmin_eq, hmax_eq, _⟩ := exists_ellipticQuad_ratio_min_max hA₁ hA₂ hnonprop
  let ρ := m_max / m_min
  have hρ_gt : 1 < ρ := (one_lt_div hm_min).mpr hm_lt
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ_gt
  have hstep : ∀ p : Fin 2 → ℝ, p ≠ 0 → ∀ {c : ℝ},
      ρ⁻¹ * ellipticQuad A₁ p ≤ c → c ≤ ρ * ellipticQuad A₁ p →
      ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ ellipticQuad A₁ z = c ∧
        IsSwitchedPathFromTo (linearSwitchedSystem ![A₁, A₂]) p z :=
    fun p hp _ hlo hhi => reach_ellipticQuad_within_one_cycle hA₁ hA₂ hm_min hm_lt
      hu_min hu_max hmin_eq hmax_eq p hp hlo hhi
  have hup : ∀ (k : ℕ) (p : Fin 2 → ℝ), p ≠ 0 → ∀ {c : ℝ},
      ellipticQuad A₁ p ≤ c → c ≤ ρ ^ k * ellipticQuad A₁ p →
      ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ ellipticQuad A₁ z = c ∧
        IsSwitchedPathFromTo (linearSwitchedSystem ![A₁, A₂]) p z := by
    intro k; induction k with
    | zero =>
      intro p hp c hc1 hc2; simp only [pow_zero, one_mul] at hc2
      exact ⟨p, hp, le_antisymm hc1 hc2, IsSwitchedPathFromTo.refl _ p⟩
    | succ k ih =>
      intro p hp c hc1 hc2
      by_cases hle : c ≤ ρ * ellipticQuad A₁ p
      · exact hstep p hp (le_trans (mul_le_of_le_one_left
          ((ellipticQuad_pos_iff hA₁ p).mpr hp).le (inv_le_one_of_one_le₀ hρ_gt.le)) hc1) hle
      · obtain ⟨z, hz_ne, hz_eq, hpz⟩ := hstep p hp
          (mul_le_mul_of_nonneg_right (le_trans (inv_le_one_of_one_le₀ hρ_gt.le) hρ_gt.le)
            ((ellipticQuad_pos_iff hA₁ p).mpr hp).le) le_rfl
        have hc2' : c ≤ ρ ^ k * ellipticQuad A₁ z := by
          rw [hz_eq]; rw [pow_succ, mul_assoc] at hc2; exact hc2
        obtain ⟨w, hw_ne, hw_eq, hzw⟩ := ih z hz_ne (hz_eq.symm ▸ (not_le.mp hle).le) hc2'
        exact ⟨w, hw_ne, hw_eq, hpz.trans hzw⟩
  have hdown : ∀ (k : ℕ) (p : Fin 2 → ℝ), p ≠ 0 → ∀ {c : ℝ}, 0 < c →
      c ≤ ellipticQuad A₁ p → ellipticQuad A₁ p ≤ ρ ^ k * c →
      ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ ellipticQuad A₁ z = c ∧
        IsSwitchedPathFromTo (linearSwitchedSystem ![A₁, A₂]) p z := by
    intro k; induction k with
    | zero =>
      intro p hp c _ hc1 hc2; simp only [pow_zero, one_mul] at hc2
      exact ⟨p, hp, le_antisymm hc2 hc1, IsSwitchedPathFromTo.refl _ p⟩
    | succ k ih =>
      intro p hp c hc_pos hc1 hc2
      by_cases hle : ρ⁻¹ * ellipticQuad A₁ p ≤ c
      · exact hstep p hp hle (le_trans hc1 (le_mul_of_one_le_left
          ((ellipticQuad_pos_iff hA₁ p).mpr hp).le hρ_gt.le))
      · obtain ⟨z, hz_ne, hz_eq, hpz⟩ := hstep p hp le_rfl
          (mul_le_mul_of_nonneg_right (le_trans (inv_le_one_of_one_le₀ hρ_gt.le) hρ_gt.le)
            ((ellipticQuad_pos_iff hA₁ p).mpr hp).le)
        have hc2' : ellipticQuad A₁ z ≤ ρ ^ k * c := by
          rw [hz_eq, inv_mul_le_iff₀ hρ_pos]; rw [pow_succ', mul_assoc] at hc2; exact hc2
        obtain ⟨w, hw_ne, hw_eq, hzw⟩ := ih z hz_ne hc_pos (hz_eq.symm ▸ (not_le.mp hle).le) hc2'
        exact ⟨w, hw_ne, hw_eq, hpz.trans hzw⟩
  rw [isControllableOn_iff]; intro A hA B hB; change A ≠ 0 at hA; change B ≠ 0 at hB
  have hQA_pos := (ellipticQuad_pos_iff hA₁ A).mpr hA
  have hQB_pos := (ellipticQuad_pos_iff hA₁ B).mpr hB
  by_cases hAB : ellipticQuad A₁ A ≤ ellipticQuad A₁ B
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ellipticQuad A₁ B / ellipticQuad A₁ A) hρ_gt
    obtain ⟨z, hz_ne, hz_eq, hAz⟩ := hup k A hA hAB ((div_lt_iff₀ hQA_pos).mp hk).le
    exact hAz.trans (isSwitchedPathFromTo_of_ellipticQuad_eq ![A₁, A₂] 0 hA₁ hz_ne hz_eq)
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ellipticQuad A₁ A / ellipticQuad A₁ B) hρ_gt
    obtain ⟨z, hz_ne, hz_eq, hAz⟩ :=
      hdown k A hA hQB_pos (not_le.mp hAB).le ((div_lt_iff₀ hQB_pos).mp hk).le
    exact hAz.trans (isSwitchedPathFromTo_of_ellipticQuad_eq ![A₁, A₂] 0 hA₁ hz_ne hz_eq)

private theorem not_prop_oscillatorMatrix_of_ne {α₁ α₂ : ℝ} (hne : α₁ ≠ α₂) :
    ¬ ∃ c : ℝ, ∀ p : Fin 2 → ℝ,
      ellipticQuad (oscillatorMatrix α₂) p = c * ellipticQuad (oscillatorMatrix α₁) p := by
  rintro ⟨c, hc⟩
  have h01 := hc ![0, 1]; have h10 := hc ![1, 0]
  simp only [oscillatorQuad_eq_ellipticQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, one_pow,
    add_zero, mul_one] at h01 h10
  rw [← h01, one_mul] at h10
  exact hne h10.symm

/-- **Spring Pendulum Controllability Corollary** (`sws_plain.tex`, lines 839–845): parallel and
series spring pendulum switched systems ($k_1, k_2 > 0$) are controllable on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem springPendulum_isControllableOn {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IsControllableOn
      (linearSwitchedSystem ![oscillatorMatrix k₁, oscillatorMatrix (parallelStiffness k₁ k₂)])
      {p : Fin 2 → ℝ | p ≠ 0} ∧
    IsControllableOn
      (linearSwitchedSystem ![oscillatorMatrix k₁, oscillatorMatrix (seriesStiffness k₁ k₂)])
      {p : Fin 2 → ℝ | p ≠ 0} := by
  obtain ⟨hser_pos, hser_lt, hpar_gt, hpar_pos⟩ := series_and_parallel_stiffness_bounds hk₁ hk₂
  exact ⟨pureImaginary_switched_isControllableOn (isPureImaginaryElliptic_oscillatorMatrix hk₁)
      (isPureImaginaryElliptic_oscillatorMatrix hpar_pos)
      (not_prop_oscillatorMatrix_of_ne hpar_gt.ne),
    pureImaginary_switched_isControllableOn (isPureImaginaryElliptic_oscillatorMatrix hk₁)
      (isPureImaginaryElliptic_oscillatorMatrix hser_pos)
      (not_prop_oscillatorMatrix_of_ne hser_lt.ne')⟩

/-! ## Section 5, Step 5: Termination, Mode-1 Run Count & Switching-Count Optimality -/

/-- Circumscribed ellipse scale progression $r_k^* = SP^k \cdot r_0$ (`sws_plain.tex`,
lines 921–925). -/
def circumscribedScaleSeq (r₀ sp : ℝ) (k : ℕ) : ℝ :=
  sp ^ k * r₀

theorem circumscribedScaleSeq_def (r₀ sp : ℝ) (k : ℕ) :
    circumscribedScaleSeq r₀ sp k = sp ^ k * r₀ := by rfl

@[simp] theorem circumscribedScaleSeq_zero (r₀ sp : ℝ) :
    circumscribedScaleSeq r₀ sp 0 = r₀ := by simp [circumscribedScaleSeq]

@[simp] theorem circumscribedScaleSeq_succ (r₀ sp : ℝ) (k : ℕ) :
    circumscribedScaleSeq r₀ sp (k + 1) = sp * circumscribedScaleSeq r₀ sp k := by
  simp [circumscribedScaleSeq, pow_succ', mul_assoc]

/-- When $r_0 > 0$ and $SP > 1$, `circumscribedScaleSeq r₀ sp` is strictly increasing. -/
theorem circumscribedScaleSeq_strictMono {r₀ sp : ℝ} (hr₀ : 0 < r₀) (hsp : 1 < sp) :
    StrictMono (circumscribedScaleSeq r₀ sp) := fun _ _ hij =>
  mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hsp hij) hr₀

private theorem one_add_mul_sub_le_pow {sp : ℝ} (hsp : 1 ≤ sp) (j : ℕ) :
    1 + (j : ℝ) * (sp - 1) ≤ sp ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast; rw [pow_succ']
    have h1 : 0 ≤ sp - 1 := sub_nonneg.mpr hsp
    have h2 : 0 ≤ (j : ℝ) * (sp - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg j) (sq_nonneg (sp - 1))
    have h3 : sp * (1 + (j : ℝ) * (sp - 1)) ≤ sp * sp ^ j :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    nlinarith

/-- **Step 5 Algorithm Termination** (`sws_plain.tex`, lines 916–925): for $r_0 > 0$ and
$SP > 1$, there exists $j \in \mathbb{N}$ such that $R \le SP^j \cdot r_0$. -/
theorem exists_circumscribedScaleSeq_ge {r₀ sp : ℝ} (hr₀ : 0 < r₀) (hsp : 1 < sp) (R : ℝ) :
    ∃ j : ℕ, R ≤ circumscribedScaleSeq r₀ sp j := by
  obtain ⟨j, hj⟩ := exists_nat_ge ((R / r₀ - 1) / (sp - 1))
  refine ⟨j, ?_⟩; rw [circumscribedScaleSeq_def]
  have hj' : R / r₀ - 1 ≤ (j : ℝ) * (sp - 1) := (div_le_iff₀ (sub_pos.mpr hsp)).mp hj
  exact (div_le_iff₀ hr₀).mp (by linarith [one_add_mul_sub_le_pow hsp.le j])

/-- Pointwise quadratic-form comparison between axis-aligned oscillator ellipses ($0 < \alpha_2 <
\alpha_1$). -/
theorem axisAligned_ellipse_quad_bounds {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (p : ℝ × ℝ) :
    α₂ * p.1 ^ 2 + p.2 ^ 2 ≤ α₁ * p.1 ^ 2 + p.2 ^ 2 ∧
    α₁ * p.1 ^ 2 + p.2 ^ 2 ≤ (α₁ / α₂) * (α₂ * p.1 ^ 2 + p.2 ^ 2) ∧
    (α₂ * p.1 ^ 2 + p.2 ^ 2 = α₁ * p.1 ^ 2 + p.2 ^ 2 ↔ p.1 = 0) ∧
    (α₁ * p.1 ^ 2 + p.2 ^ 2 = (α₁ / α₂) * (α₂ * p.1 ^ 2 + p.2 ^ 2) ↔ p.2 = 0) := by
  have hmul : (α₁ / α₂) * (α₂ * p.1 ^ 2 + p.2 ^ 2) =
      α₁ * p.1 ^ 2 + (α₁ / α₂) * p.2 ^ 2 := by field_simp [hα₂.ne']
  have hratio : 1 < α₁ / α₂ := (one_lt_div hα₂).mpr hα
  refine ⟨by nlinarith [sq_nonneg p.1], by rw [hmul]; nlinarith [sq_nonneg p.2],
    ⟨fun heq => (mul_eq_zero.mp (by linarith : (α₁ - α₂) * p.1 ^ 2 = 0)).elim
      (fun h => by linarith) sq_eq_zero_iff.mp, fun hx => by simp [hx]⟩,
    by rw [hmul]; exact ⟨fun heq => (mul_eq_zero.mp (by linarith :
      (α₁ / α₂ - 1) * p.2 ^ 2 = 0)).elim (fun h => by linarith) sq_eq_zero_iff.mp,
      fun hy => by simp [hy]⟩⟩

/-- **Two-Switch Cycle Contact-Point Expansion Theorem** (`sws_plain.tex`, lines 897, 908–925). -/
theorem ellipse_cycle_level_le_and_eq_iff {α₁ α₂ c₀ c₁ c₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    {p₁ p₂ : ℝ × ℝ}
    (hp₁_on_1 : α₁ * p₁.1 ^ 2 + p₁.2 ^ 2 = c₀) (hp₁_on_2 : α₂ * p₁.1 ^ 2 + p₁.2 ^ 2 = c₁)
    (hp₂_on_2 : α₂ * p₂.1 ^ 2 + p₂.2 ^ 2 = c₁) (hp₂_on_1 : α₁ * p₂.1 ^ 2 + p₂.2 ^ 2 = c₂) :
    c₂ ≤ (α₁ / α₂) * c₀ ∧
    (c₂ = (α₁ / α₂) * c₀ ↔ p₁.1 = 0 ∧ p₂.2 = 0) := by
  obtain ⟨hb1, _, heq1, _⟩ := axisAligned_ellipse_quad_bounds hα₂ hα p₁
  obtain ⟨_, hb2, _, heq2⟩ := axisAligned_ellipse_quad_bounds hα₂ hα p₂
  rw [hp₁_on_1, hp₁_on_2] at hb1 heq1; rw [hp₂_on_2, hp₂_on_1] at hb2 heq2
  have hpos_ratio : 0 < α₁ / α₂ := div_pos (lt_trans hα₂ hα) hα₂
  refine ⟨le_trans hb2 (mul_le_mul_of_nonneg_left hb1 hpos_ratio.le), ?_⟩
  rw [← heq1, ← heq2]
  refine ⟨fun h => ?_, fun ⟨hc1, hc2⟩ => by rw [hc2, hc1]⟩
  have hc1 : c₁ = c₀ := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hb1 hne) hpos_ratio]
  exact ⟨hc1, by rw [hc1, h]⟩

/-- Any sequence with $r(0) \le r_0$ and $r(i+1) \le SP \cdot r(i)$ ($SP \ge 0$) is bounded by
`circumscribedScaleSeq r₀ sp k`. -/
theorem validSwitchSeq_le_circumscribedScaleSeq {r₀ sp : ℝ} (hsp : 0 ≤ sp)
    (r : ℕ → ℝ) (hr₀ : r 0 ≤ r₀) (hstep : ∀ i : ℕ, r (i + 1) ≤ sp * r i) (k : ℕ) :
    r k ≤ circumscribedScaleSeq r₀ sp k := by
  induction k with
  | zero => simpa [circumscribedScaleSeq] using hr₀
  | succ k ih =>
    rw [circumscribedScaleSeq_succ]
    exact le_trans (hstep k) (mul_le_mul_of_nonneg_left ih hsp)

/-- Abstract switching-count optimality for level sequences (`sws_plain.tex`, lines 51, 214, 228,
897, 1084). -/
theorem circumscribed_minimizes_switch_count {r₀ sp R : ℝ} (hsp : 0 ≤ sp)
    (r : ℕ → ℝ) (hr₀ : r 0 ≤ r₀) (hstep : ∀ i : ℕ, r (i + 1) ≤ sp * r i)
    {k : ℕ} (hreach : R ≤ r k) :
    R ≤ circumscribedScaleSeq r₀ sp k :=
  le_trans hreach (validSwitchSeq_le_circumscribedScaleSeq hsp r hr₀ hstep k)

/-- Exact count of maximal contiguous mode-1 runs in a 2-mode switching schedule `sched`. -/
def modeOneRunCount {k : ℕ} (sched : SwitchingSchedule 2 k) : ℕ :=
  Finset.card (Finset.univ.filter fun i : Fin k =>
    sched.σ i = 1 ∧ ∀ h : 0 < i.1, sched.σ ⟨i.1 - 1, by omega⟩ = 0)

theorem modeOneRunCount_def {k : ℕ} (sched : SwitchingSchedule 2 k) :
    modeOneRunCount sched = Finset.card (Finset.univ.filter fun i : Fin k =>
      sched.σ i = 1 ∧ ∀ h : 0 < i.1, sched.σ ⟨i.1 - 1, by omega⟩ = 0) := by rfl

private theorem modeOneRunCount_eq_sum {k : ℕ} (sched : SwitchingSchedule 2 k) :
    modeOneRunCount sched = ∑ i : Fin k,
      if sched.σ i = 1 ∧ ∀ h : 0 < i.1, sched.σ ⟨i.1 - 1, by omega⟩ = 0 then 1 else 0 := by
  rw [modeOneRunCount_def, Finset.card_filter]

@[simp] theorem modeOneRunCount_zero (sched : SwitchingSchedule 2 0) :
    modeOneRunCount sched = 0 := by simp [modeOneRunCount_def]

@[simp] theorem modeOneRunCount_one (sched : SwitchingSchedule 2 1) :
    modeOneRunCount sched = if sched.σ 0 = 1 then 1 else 0 := by
  rw [modeOneRunCount_eq_sum, Fin.sum_univ_one]; split_ifs <;> simp_all

/-- Exact identity `2 * modeOneRunCount sched = switchCount sched + [σ₀ = 1] + [σ_{k-1} = 1]`
for nonempty 2-mode schedules ($k > 0$). -/
theorem two_mul_modeOneRunCount_eq {k : ℕ} (hk : 0 < k) (sched : SwitchingSchedule 2 k) :
    2 * modeOneRunCount sched = switchCount sched +
      (if sched.σ ⟨0, hk⟩ = 1 then 1 else 0) +
      (if sched.σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 1 then 1 else 0) := by
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m =>
    have hiff : ∀ j : Fin m, (sched.σ j.succ = 1 ∧
        ∀ h : 0 < j.succ.1, sched.σ ⟨j.succ.1 - 1, by omega⟩ = 0) ↔
        (sched.σ j.succ = 1 ∧ sched.σ j.castSucc = 0) := fun j => by
      have hj_eq : (⟨j.succ.1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext (by simp)
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hj_eq ▸ h2 (Nat.succ_pos j.1)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun _ => hj_eq.symm ▸ h2⟩⟩
    have hrun : (modeOneRunCount sched : ℤ) = (if sched.σ 0 = 1 then (1 : ℤ) else 0) +
        ∑ j : Fin m, if sched.σ j.succ = 1 ∧ sched.σ j.castSucc = 0 then (1 : ℤ) else 0 := by
      rw [modeOneRunCount_eq_sum, Nat.cast_sum, Fin.sum_univ_succ]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact if_congr (hiff j) rfl rfl
    have hsw : (switchCount sched : ℤ) =
        ∑ j : Fin m, if sched.σ j.castSucc ≠ sched.σ j.succ then (1 : ℤ) else 0 := by
      rw [switchCount_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have ha : sched.σ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ = sched.σ j.castSucc :=
        congrArg sched.σ (Fin.ext rfl)
      have hb : sched.σ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ = sched.σ j.succ :=
        congrArg sched.σ (Fin.ext rfl)
      rw [ha, hb]
    have hterm : ∀ j : Fin m,
        2 * (if sched.σ j.succ = 1 ∧ sched.σ j.castSucc = 0 then (1 : ℤ) else 0) -
          (if sched.σ j.castSucc ≠ sched.σ j.succ then (1 : ℤ) else 0) =
        (if sched.σ j.succ = 1 then (1 : ℤ) else 0) -
          (if sched.σ j.castSucc = 1 then (1 : ℤ) else 0) := fun j => by
      generalize sched.σ j.castSucc = a; generalize sched.σ j.succ = b
      fin_cases a <;> fin_cases b <;> decide
    let g : Fin (m + 1) → ℤ := fun i => if sched.σ i = 1 then 1 else 0
    have htele : ∑ j : Fin m, (g j.succ - g j.castSucc) = g (Fin.last m) - g 0 := by
      rw [Finset.sum_sub_distrib]
      linarith [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]
    have hdiff : 2 * (modeOneRunCount sched : ℤ) - (switchCount sched : ℤ) =
        (if sched.σ 0 = 1 then (1 : ℤ) else 0) +
        (if sched.σ (Fin.last m) = 1 then (1 : ℤ) else 0) := by
      rw [hrun, hsw, mul_add, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [show (∑ j : Fin m, _) = g (Fin.last m) - g 0 from
        (Finset.sum_congr rfl fun j _ => hterm j).trans htele]
      dsimp [g]; ring
    rw [show (⟨0, hk⟩ : Fin (m + 1)) = 0 from rfl,
      show (⟨(m + 1) - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin (m + 1)) = Fin.last m from
        Fin.ext (by simp)]
    zify; linarith

/-- For any nonempty schedule starting in mode `0`,
`2 * modeOneRunCount sched ≤ switchCount sched + 1`. -/
theorem two_mul_modeOneRunCount_le_switchCount_add_one {k : ℕ} (hk : 0 < k)
    (sched : SwitchingSchedule 2 k) (h0 : sched.σ ⟨0, hk⟩ = 0) :
    2 * modeOneRunCount sched ≤ switchCount sched + 1 := by
  have heq := two_mul_modeOneRunCount_eq hk sched
  rw [h0] at heq; simp only [Fin.zero_ne_one, ↓reduceIte, add_zero] at heq
  split_ifs at heq <;> omega

/-- For any nonempty schedule starting and ending in mode `0`,
`2 * modeOneRunCount sched ≤ switchCount sched`. -/
theorem two_mul_modeOneRunCount_le_switchCount_of_start_end_zero {k : ℕ} (hk : 0 < k)
    (sched : SwitchingSchedule 2 k) (h0 : sched.σ ⟨0, hk⟩ = 0)
    (hlast : sched.σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0) :
    2 * modeOneRunCount sched ≤ switchCount sched := by
  have heq := two_mul_modeOneRunCount_eq hk sched
  rw [h0, hlast] at heq; simp only [Fin.zero_ne_one, ↓reduceIte, add_zero] at heq
  omega

/-- Two nonempty 2-mode schedules with identical switch count and endpoint modes have identical
`modeOneRunCount`. -/
theorem modeOneRunCount_eq_of_switchCount_eq {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {s₁ : SwitchingSchedule 2 k₁} {s₂ : SwitchingSchedule 2 k₂}
    (hsw : switchCount s₁ = switchCount s₂)
    (h0 : s₁.σ ⟨0, hk₁⟩ = s₂.σ ⟨0, hk₂⟩)
    (hlast : s₁.σ ⟨k₁ - 1, Nat.sub_lt hk₁ Nat.one_pos⟩ =
      s₂.σ ⟨k₂ - 1, Nat.sub_lt hk₂ Nat.one_pos⟩) :
    modeOneRunCount s₁ = modeOneRunCount s₂ := by
  have h1 := two_mul_modeOneRunCount_eq hk₁ s₁
  have h2 := two_mul_modeOneRunCount_eq hk₂ s₂
  rw [h0, hlast, hsw] at h1
  omega

/-- Stuttering an interval preserves `modeOneRunCount`. -/
@[simp] theorem modeOneRunCount_stutter {k : ℕ} (sched : SwitchingSchedule 2 k) (i₀ : Fin k)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (sched.τ i₀.castSucc) (sched.τ i₀.succ)) :
    modeOneRunCount (sched.stutter i₀ t₀ ht₀) = modeOneRunCount sched :=
  modeOneRunCount_eq_of_switchCount_eq (Nat.succ_pos k) (Nat.zero_lt_of_lt i₀.2)
    (switchCount_stutter sched i₀ t₀ ht₀)
    (sched.stutter_σ_zero i₀ t₀ ht₀) (sched.stutter_σ_last i₀ t₀ ht₀)

private def takeSchedule {n k : ℕ} (sched : SwitchingSchedule n k) (r : ℕ) (hr : r ≤ k) :
    SwitchingSchedule n r where
  τ i := sched.τ ⟨i.1, by omega⟩
  σ i := sched.σ ⟨i.1, by omega⟩
  τ_zero := sched.τ_zero
  monotone_τ := fun a b hab => sched.monotone_τ (Fin.le_def.mpr hab)

private theorem modeOneRunCount_take_full {k : ℕ} (sched : SwitchingSchedule 2 k) :
    modeOneRunCount (takeSchedule sched k le_rfl) = modeOneRunCount sched := by
  rw [modeOneRunCount_eq_sum, modeOneRunCount_eq_sum]; exact Finset.sum_congr rfl fun _ _ => rfl

private theorem modeOneRunCount_take_succ {k : ℕ} (sched : SwitchingSchedule 2 k)
    (r : ℕ) (hr : r + 1 ≤ k) :
    modeOneRunCount (takeSchedule sched (r + 1) hr) =
      modeOneRunCount (takeSchedule sched r (Nat.le_of_lt hr)) +
        if sched.σ ⟨r, hr⟩ = 1 ∧ ∀ h : 0 < r, sched.σ ⟨r - 1, by omega⟩ = 0 then 1 else 0 := by
  rw [modeOneRunCount_eq_sum, Fin.sum_univ_castSucc, modeOneRunCount_eq_sum]
  congr 1

/-- **Trajectory-Level Elliptic Energy Bound** (`sws_plain.tex`, lines 51, 214, 228, 897,
916–925, 1084): along ANY `IsSwitchedTrajectory (linearSwitchedSystem ![A₁, A₂]) sched x A B`
where $m_{\min} Q_1 \le Q_2 \le m_{\max} Q_1$ ($0 < m_{\min} \le m_{\max}$),
$Q_1(B) \le (m_{\max}/m_{\min})^{\mathrm{modeOneRunCount}(\mathrm{sched})} Q_1(A)$, and when
$k > 0$ and the final mode is `1`, $Q_2(B) \le m_{\max}
(m_{\max}/m_{\min})^{\mathrm{modeOneRunCount}(\mathrm{sched}) - 1} Q_1(A)$. -/
theorem isSwitchedTrajectory_ellipticQuad_bound
    {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : IsPureImaginaryElliptic A₁) (hA₂ : IsPureImaginaryElliptic A₂)
    {m_min m_max : ℝ} (hm_min : 0 < m_min) (hm_le : m_min ≤ m_max)
    (hbounds : ∀ p : Fin 2 → ℝ,
      m_min * ellipticQuad A₁ p ≤ ellipticQuad A₂ p ∧
      ellipticQuad A₂ p ≤ m_max * ellipticQuad A₁ p)
    {k : ℕ} (sched : SwitchingSchedule 2 k) (x : ℝ → (Fin 2 → ℝ)) (A B : Fin 2 → ℝ)
    (hx : IsSwitchedTrajectory (linearSwitchedSystem ![A₁, A₂]) sched x A B) :
    ellipticQuad A₁ B ≤ (m_max / m_min) ^ modeOneRunCount sched * ellipticQuad A₁ A ∧
    (∀ hk : 0 < k, sched.σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 1 →
      1 ≤ modeOneRunCount sched ∧
      ellipticQuad A₂ B ≤
        m_max * (m_max / m_min) ^ (modeOneRunCount sched - 1) * ellipticQuad A₁ A) := by
  let ρ := m_max / m_min
  have hinv : ∀ r : ℕ, (hr : r ≤ k) →
      let pr := x (sched.τ ⟨r, Nat.lt_succ_of_le hr⟩)
      let cr := modeOneRunCount (takeSchedule sched r hr)
      ellipticQuad A₁ pr ≤ ρ ^ cr * ellipticQuad A₁ A ∧
      (∀ hr_pos : 0 < r, sched.σ ⟨r - 1, by omega⟩ = 1 →
        1 ≤ cr ∧ ellipticQuad A₂ pr ≤ m_max * ρ ^ (cr - 1) * ellipticQuad A₁ A) := by
    intro r; induction r with
    | zero =>
      intro hr
      have hx0 : x (sched.τ ⟨0, Nat.succ_pos k⟩) = A :=
        ((isSwitchedTrajectory_iff _ _ _ _ _).mp hx).2.1
      refine ⟨?_, fun h0 => absurd h0 (lt_irrefl 0)⟩
      rw [hx0, modeOneRunCount_zero, pow_zero, one_mul]
    | succ r ih =>
      intro hr; obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hr); dsimp only at ih1 ih2 ⊢
      let idx : Fin k := ⟨r, hr⟩
      have hab := sched.monotone_τ (show idx.castSucc ≤ idx.succ by simp [Fin.le_def])
      have htake := modeOneRunCount_take_succ sched r hr
      set p_prev := x (sched.τ ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩)
      set p_next := x (sched.τ ⟨r + 1, Nat.lt_succ_of_le hr⟩)
      have hσ_cases : sched.σ idx = 0 ∨ sched.σ idx = 1 := by
        generalize sched.σ idx = m; fin_cases m <;> simp
      have hAi : IsPureImaginaryElliptic (![A₁, A₂] (sched.σ idx)) := by
        rcases hσ_cases with h0 | h1
        · simpa [h0] using hA₁
        · simpa [h1] using hA₂
      have hcons := ellipticQuad_interval_const_of_isSwitchedTrajectory hx idx hAi ⟨hab, le_rfl⟩
      change ellipticQuad (![A₁, A₂] (sched.σ idx)) p_next =
        ellipticQuad (![A₁, A₂] (sched.σ idx)) p_prev at hcons
      rcases hσ_cases with h0 | h1
      · have hrun_eq : modeOneRunCount (takeSchedule sched (r + 1) hr) =
            modeOneRunCount (takeSchedule sched r (Nat.le_of_lt hr)) := by
          rw [htake]; change _ + (if sched.σ idx = 1 ∧ _ then 1 else 0) = _; simp [h0]
        rw [h0] at hcons; simp only [Matrix.cons_val_zero] at hcons
        refine ⟨by rw [hrun_eq, hcons]; exact ih1, fun _ hbad => by
          change sched.σ idx = 1 at hbad; rw [h0] at hbad; exact absurd hbad (by decide)⟩
      · have hcons2 : ellipticQuad A₂ p_next = ellipticQuad A₂ p_prev := by simpa [h1] using hcons
        have hQ2_bound : 1 ≤ modeOneRunCount (takeSchedule sched (r + 1) hr) ∧
            ellipticQuad A₂ p_next ≤
              m_max * ρ ^ (modeOneRunCount (takeSchedule sched (r + 1) hr) - 1) *
                ellipticQuad A₁ A := by
          by_cases hprev1 : ∃ hr_pos : 0 < r, sched.σ ⟨r - 1, by omega⟩ = 1
          · obtain ⟨hr_pos, hσ_prev⟩ := hprev1; obtain ⟨hc_pos, hQ2_ih⟩ := ih2 hr_pos hσ_prev
            have hrun_eq : modeOneRunCount (takeSchedule sched (r + 1) hr) =
                modeOneRunCount (takeSchedule sched r (Nat.le_of_lt hr)) := by
              rw [htake]
              have hnot0 : sched.σ ⟨r - 1, by omega⟩ ≠ 0 := by rw [hσ_prev]; decide
              change _ + (if sched.σ idx = 1 ∧ ∀ h : 0 < r, sched.σ ⟨r - 1, by omega⟩ = 0
                then 1 else 0) = _
              simp [h1, hr_pos, hnot0]
            rw [hrun_eq]; exact ⟨hc_pos, hcons2 ▸ hQ2_ih⟩
          · have hprev0 : ∀ hr_pos : 0 < r, sched.σ ⟨r - 1, by omega⟩ = 0 := fun hr_pos => by
              have hne1 : sched.σ ⟨r - 1, by omega⟩ ≠ 1 := fun h => hprev1 ⟨hr_pos, h⟩
              generalize hm : sched.σ ⟨r - 1, by omega⟩ = m
              fin_cases m
              · rfl
              · exact absurd hm hne1
            have hrun_eq : modeOneRunCount (takeSchedule sched (r + 1) hr) =
                modeOneRunCount (takeSchedule sched r (Nat.le_of_lt hr)) + 1 := by
              rw [htake]
              exact congrArg (_ + ·)
                (ite_eq_left_iff.mpr fun hnot => False.elim (hnot ⟨h1, hprev0⟩))
            rw [hrun_eq, Nat.add_sub_cancel]
            refine ⟨Nat.le_add_left 1 _, ?_⟩
            calc ellipticQuad A₂ p_next = ellipticQuad A₂ p_prev := hcons2
              _ ≤ m_max * ellipticQuad A₁ p_prev := (hbounds p_prev).2
              _ ≤ m_max * (ρ ^ modeOneRunCount (takeSchedule sched r (Nat.le_of_lt hr)) *
                    ellipticQuad A₁ A) :=
                  mul_le_mul_of_nonneg_left ih1 (lt_of_lt_of_le hm_min hm_le).le
              _ = _ := by ring
        refine ⟨?_, fun _ _ => hQ2_bound⟩
        obtain ⟨hc_pos, hQ2_le⟩ := hQ2_bound
        have hpow_succ : ρ ^ modeOneRunCount (takeSchedule sched (r + 1) hr) =
            ρ * ρ ^ (modeOneRunCount (takeSchedule sched (r + 1) hr) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hc_pos]; rw [pow_succ']
        calc ellipticQuad A₁ p_next ≤ ellipticQuad A₂ p_next / m_min :=
              (le_div_iff₀' hm_min).mpr (hbounds p_next).1
          _ ≤ (m_max * ρ ^ (modeOneRunCount (takeSchedule sched (r + 1) hr) - 1) *
                ellipticQuad A₁ A) / m_min := div_le_div_of_nonneg_right hQ2_le hm_min.le
          _ = ρ ^ modeOneRunCount (takeSchedule sched (r + 1) hr) * ellipticQuad A₁ A := by
              rw [hpow_succ]; dsimp [ρ]; ring
  obtain ⟨h1, h2⟩ := hinv k le_rfl
  have hxlast : x (sched.τ ⟨k, Nat.lt_succ_self k⟩) = B :=
    ((isSwitchedTrajectory_iff _ _ _ _ _).mp hx).2.2.1
  rw [hxlast, modeOneRunCount_take_full] at h1 h2
  exact ⟨h1, h2⟩

/-- **Switching-Count Optimality Directly on `IsSwitchedTrajectory`** (`sws_plain.tex`, lines 51,
214, 228, 897, 916–925, 1084): any continuous switched trajectory from $A$ to $B$ starting and
ending in mode `0` with $s = \mathrm{switchCount}(\mathrm{sched})$ satisfies $Q_1(B) \le
\mathrm{circumscribedScaleSeq}(Q_1(A), m_{\max}/m_{\min}, s/2)$, so
`circumscribedScaleSeq (ellipticQuad A₁ A) (m_max / m_min) m < ellipticQuad A₁ B` implies
`2 * (m + 1) ≤ switchCount sched`. -/
theorem circumscribed_minimizes_switch_count_trajectory
    {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : IsPureImaginaryElliptic A₁) (hA₂ : IsPureImaginaryElliptic A₂)
    {m_min m_max : ℝ} (hm_min : 0 < m_min) (hm_le : m_min ≤ m_max)
    (hbounds : ∀ p : Fin 2 → ℝ,
      m_min * ellipticQuad A₁ p ≤ ellipticQuad A₂ p ∧
      ellipticQuad A₂ p ≤ m_max * ellipticQuad A₁ p)
    {k : ℕ} (hk : 0 < k) (sched : SwitchingSchedule 2 k)
    (hstart : sched.σ ⟨0, hk⟩ = 0)
    (hend : sched.σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0)
    (x : ℝ → (Fin 2 → ℝ)) (A B : Fin 2 → ℝ)
    (hx : IsSwitchedTrajectory (linearSwitchedSystem ![A₁, A₂]) sched x A B) :
    ellipticQuad A₁ B ≤
      circumscribedScaleSeq (ellipticQuad A₁ A) (m_max / m_min) (switchCount sched / 2) ∧
    ∀ m : ℕ,
      circumscribedScaleSeq (ellipticQuad A₁ A) (m_max / m_min) m < ellipticQuad A₁ B →
      2 * (m + 1) ≤ switchCount sched := by
  have hρ_ge : 1 ≤ m_max / m_min := (one_le_div hm_min).mpr hm_le
  have hQ1_le := (isSwitchedTrajectory_ellipticQuad_bound hA₁ hA₂ hm_min hm_le hbounds sched x
    A B hx).1
  have hrun_le : modeOneRunCount sched ≤ switchCount sched / 2 := by
    have h2 := two_mul_modeOneRunCount_le_switchCount_of_start_end_zero hk sched hstart hend
    omega
  have hreach : ellipticQuad A₁ B ≤
      circumscribedScaleSeq (ellipticQuad A₁ A) (m_max / m_min) (switchCount sched / 2) := by
    rw [circumscribedScaleSeq_def]
    exact le_trans hQ1_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ_ge hrun_le)
      (ellipticQuad_nonneg hA₁ A))
  refine ⟨hreach, fun m hm_lt => ?_⟩
  by_contra hlt
  have hmono : circumscribedScaleSeq (ellipticQuad A₁ A) (m_max / m_min)
      (switchCount sched / 2) ≤ circumscribedScaleSeq (ellipticQuad A₁ A) (m_max / m_min) m := by
    rw [circumscribedScaleSeq_def, circumscribedScaleSeq_def]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ_ge (by omega))
      (ellipticQuad_nonneg hA₁ A)
  linarith

end Papers.arxiv_2103_13803

end
