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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2103_13803.ContactPoints
public import Papers.arxiv_2103_13803.Defs
public import Papers.arxiv_2103_13803.SwitchedSystem
public import Papers.arxiv_2103_13803.SwitchedSystemDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: Worked Examples 4 and 5 (``, ``)

This module formalizes the two switching-control examples from Section 5 (`sws_plain.tex`, lines
972–1046) of Anna Derevianko and Petr Vašík, *"Solver-free optimal control for Linear Dynamical
Switched System by means of Geometric Algebra"* (`arXiv:2103.13803v1`), building on `Defs`,
`ContactPoints`, `SwitchedSystemDefs`, and `SwitchedSystem`, verified under standard Lean axioms:

* **Example 4** (``, lines 972–1017):
  - Undamped axis-aligned switched oscillator matrices `example4Matrix1`, `example4Matrix2`,
    invariants `example4Quad1`, `example4Quad2`, switching points `example4SwitchPt1..6`, and the
    exact ellipse/contact-point chain `example4_switching_chain_on_ellipses`.
  - Explicit 7-interval, 6-switch continuous `IsSwitchedTrajectory` witness
    `example4_exists_six_switch_trajectory` via `IsSwitchedTrajectory.append` and
    `exists_ellipticFlow_eq`.
  - Exact trajectory-level lower bound `example4_no_fewer_than_six_switches` proving
    `6 ≤ switchCount sched` for every continuous switched trajectory starting in mode `0`
    (allowing arbitrary stuttering and either terminal mode), plus
    `example4_six_switches_minimal`.
  - Line 983 statement-discrepancy counterexample `errata_example4_sixth_point_counterexample` for
    the printed 6th switching point `(23.2054167141, 12.86501593890354)`.
* **Example 5** (``, lines 1018–1046):
  - Spectral invariants `example5_spectral_invariants` for `example5Matrix1` and
    `example5Matrix2`.
  - Lines 1026–1028 statement-discrepancy counterexamples
    `errata_example5_A2_no_pure_imaginary_eigenvalues` and `errata_example5_A2_spiral_growth`
    showing `example5Matrix2` has eigenvalues $1 \pm i\sqrt{2}$ and exponential spiral growth
    $2x(t)^2 + y(t)^2 = e^{2t}(2x(0)^2 + y(0)^2)$.
  - Repaired trace-zero rotated elliptic subsystem `example5RepairedMatrix2` (`!![1, 1; -3, -1]`)
    and controllability `example5_repaired_rotated_system_controllable` on
    $\mathbb{R}^2 \setminus \{0\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

open Matrix

/-! ## 1. Example 4 (``): Axis-Aligned Oscillators & Minimal 6-Switch -/

/-- First subsystem matrix $A_1 = \begin{pmatrix} 0 & 1 \\ -2 & 0 \end{pmatrix}$ of Example 4
(``, `sws_plain.tex`, lines 974–977). -/
def example4Matrix1 : Matrix (Fin 2) (Fin 2) ℝ := oscillatorMatrix 2

theorem example4Matrix1_def : example4Matrix1 = oscillatorMatrix 2 := by rfl

/-- Second subsystem matrix $A_2 = \begin{pmatrix} 0 & 1 \\ -1/2 & 0 \end{pmatrix}$ of Example 4
(``, `sws_plain.tex`, lines 978–981). -/
def example4Matrix2 : Matrix (Fin 2) (Fin 2) ℝ := oscillatorMatrix (1 / 2)

theorem example4Matrix2_def : example4Matrix2 = oscillatorMatrix (1 / 2) := by rfl

/-- Switched linear system $\dot{\mathbf{x}} = A_{\sigma(t)} \mathbf{x}$ of Example 4
(`sws_plain.tex`, lines 974–981). -/
def example4Sys : SwitchedSystem 2 2 :=
  linearSwitchedSystem ![example4Matrix1, example4Matrix2]

theorem example4Sys_def :
    example4Sys = linearSwitchedSystem ![example4Matrix1, example4Matrix2] := by rfl

/-- Initial planar state $(2, 5)$ of Example 4 (`sws_plain.tex`, line 981). -/
def example4InitPt : ℝ × ℝ := (2, 5)

theorem example4InitPt_def : example4InitPt = (2, 5) := by rfl

/-- Target planar state $(12, 22)$ of Example 4 (`sws_plain.tex`, line 981). -/
def example4TargetPt : ℝ × ℝ := (12, 22)

theorem example4TargetPt_def : example4TargetPt = (12, 22) := by rfl

/-- Initial state vector `![2, 5]` in `Fin 2 → ℝ` for Example 4 (`sws_plain.tex`, line 981). -/
def example4InitVec : Fin 2 → ℝ := ![2, 5]

theorem example4InitVec_def : example4InitVec = ![2, 5] := by rfl

/-- Target state vector `![12, 22]` in `Fin 2 → ℝ` for Example 4 (`sws_plain.tex`, line 981). -/
def example4TargetVec : Fin 2 → ℝ := ![12, 22]

theorem example4TargetVec_def : example4TargetVec = ![12, 22] := by rfl

/-- Invariant quadratic form $Q_1(x, y) = 2x^2 + y^2$ of subsystem $A_1$ in Example 4. -/
def example4Quad1 (p : ℝ × ℝ) : ℝ := 2 * p.1 ^ 2 + p.2 ^ 2

theorem example4Quad1_def : example4Quad1 = fun p => 2 * p.1 ^ 2 + p.2 ^ 2 := by rfl

theorem example4Quad1_apply (p : ℝ × ℝ) :
    example4Quad1 p = 2 * p.1 ^ 2 + p.2 ^ 2 := by rfl

/-- Invariant quadratic form $Q_2(x, y) = \frac{1}{2}x^2 + y^2$ of subsystem $A_2$ in
Example 4. -/
def example4Quad2 (p : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * p.1 ^ 2 + p.2 ^ 2

theorem example4Quad2_def : example4Quad2 = fun p => (1 / 2 : ℝ) * p.1 ^ 2 + p.2 ^ 2 := by rfl

theorem example4Quad2_apply (p : ℝ × ℝ) :
    example4Quad2 p = (1 / 2 : ℝ) * p.1 ^ 2 + p.2 ^ 2 := by rfl

/-- Identification of `ellipticQuad example4Matrix1` with `example4Quad1`. -/
theorem ellipticQuad_example4Matrix1 (p : Fin 2 → ℝ) :
    ellipticQuad example4Matrix1 p = example4Quad1 (p 0, p 1) := by
  rw [example4Matrix1_def, oscillatorQuad_eq_ellipticQuad, example4Quad1_apply]

/-- Identification of `ellipticQuad example4Matrix2` with `example4Quad2`. -/
theorem ellipticQuad_example4Matrix2 (p : Fin 2 → ℝ) :
    ellipticQuad example4Matrix2 p = example4Quad2 (p 0, p 1) := by
  rw [example4Matrix2_def, oscillatorQuad_eq_ellipticQuad, example4Quad2_apply]

/-- First switching point $P_1 = (0, -\sqrt{33}) \approx (0, -5.74456)$ of Example 4
(`sws_plain.tex`, line 983). -/
def example4SwitchPt1 : ℝ × ℝ := (0, -Real.sqrt 33)

theorem example4SwitchPt1_def : example4SwitchPt1 = (0, -Real.sqrt 33) := by rfl

/-- Second switching point $P_2 = (\sqrt{66}, 0) \approx (8.12404, 0)$ of Example 4
(`sws_plain.tex`, line 983). -/
def example4SwitchPt2 : ℝ × ℝ := (Real.sqrt 66, 0)

theorem example4SwitchPt2_def : example4SwitchPt2 = (Real.sqrt 66, 0) := by rfl

/-- Third switching point $P_3 = (0, \sqrt{132}) \approx (0, 11.48913)$ of Example 4
(`sws_plain.tex`, line 983). -/
def example4SwitchPt3 : ℝ × ℝ := (0, Real.sqrt 132)

theorem example4SwitchPt3_def : example4SwitchPt3 = (0, Real.sqrt 132) := by rfl

/-- Fourth switching point $P_4 = (-\sqrt{264}, 0) \approx (-16.24808, 0)$ of Example 4
(`sws_plain.tex`, line 983). -/
def example4SwitchPt4 : ℝ × ℝ := (-Real.sqrt 264, 0)

theorem example4SwitchPt4_def : example4SwitchPt4 = (-Real.sqrt 264, 0) := by rfl

/-- Fifth switching point $P_5 = (0, -\sqrt{528}) \approx (0, -22.97825)$ of Example 4
(`sws_plain.tex`, line 983). -/
def example4SwitchPt5 : ℝ × ℝ := (0, -Real.sqrt 528)

theorem example4SwitchPt5_def : example4SwitchPt5 = (0, -Real.sqrt 528) := by rfl

/-- Exact sixth switching point $P_6 = (\sqrt{488/3}, \sqrt{1340/3})$ on $E_2^3 \cap E_f$
for Example 4 (replacing the numerical discrepancy on line 983 of `sws_plain.tex`). -/
def example4SwitchPt6 : ℝ × ℝ := (Real.sqrt (488 / 3), Real.sqrt (1340 / 3))

theorem example4SwitchPt6_def :
    example4SwitchPt6 = (Real.sqrt (488 / 3), Real.sqrt (1340 / 3)) := by rfl

/-- **Example 4 Switching Chain on Ellipses** (``, `sws_plain.tex`,
lines 972–983): exact level-set equalities along the chain $A \to P_1 \to P_2 \to P_3 \to P_4 \to
P_5 \to P_6 \to B$, first-order contact at $P_1, \dots, P_5$, IPNS ellipse memberships at $P_6$,
and uniqueness of $P_6$ in the first quadrant of $E_2^3 \cap E_f$. -/
theorem example4_switching_chain_on_ellipses :
    example4Quad1 example4InitPt = 33 ∧
    example4Quad1 example4SwitchPt1 = 33 ∧ example4Quad2 example4SwitchPt1 = 33 ∧
    example4Quad2 example4SwitchPt2 = 33 ∧ example4Quad1 example4SwitchPt2 = 132 ∧
    example4Quad1 example4SwitchPt3 = 132 ∧ example4Quad2 example4SwitchPt3 = 132 ∧
    example4Quad2 example4SwitchPt4 = 132 ∧ example4Quad1 example4SwitchPt4 = 528 ∧
    example4Quad1 example4SwitchPt5 = 528 ∧ example4Quad2 example4SwitchPt5 = 528 ∧
    example4Quad2 example4SwitchPt6 = 528 ∧ example4Quad1 example4SwitchPt6 = 772 ∧
    example4Quad1 example4TargetPt = 772 ∧ example4Quad2 example4TargetPt = 556 ∧
    IsFirstOrderContactPoint (0, 0) 2 0 1 (1 / 2) 0 1 example4SwitchPt1 ∧
    IsFirstOrderContactPoint (0, 0) 2 0 1 (1 / 2) 0 1 example4SwitchPt2 ∧
    IsFirstOrderContactPoint (0, 0) 2 0 1 (1 / 2) 0 1 example4SwitchPt3 ∧
    IsFirstOrderContactPoint (0, 0) 2 0 1 (1 / 2) 0 1 example4SwitchPt4 ∧
    IsFirstOrderContactPoint (0, 0) 2 0 1 (1 / 2) 0 1 example4SwitchPt5 ∧
    example4SwitchPt6 ∈
      ipnsSet (axisAlignedEllipseIPNS (Real.sqrt 1056) (Real.sqrt 528)) ∩
        ipnsSet (axisAlignedEllipseIPNS (Real.sqrt 386) (Real.sqrt 772)) ∧
    ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 →
      example4Quad2 q = 528 → example4Quad1 q = 772 → q = example4SwitchPt6 := by
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h66 : Real.sqrt 66 ^ 2 = 66 := Real.sq_sqrt (by norm_num)
  have h132 : Real.sqrt 132 ^ 2 = 132 := Real.sq_sqrt (by norm_num)
  have h264 : Real.sqrt 264 ^ 2 = 264 := Real.sq_sqrt (by norm_num)
  have h528 : Real.sqrt 528 ^ 2 = 528 := Real.sq_sqrt (by norm_num)
  have h488 : Real.sqrt (488 / 3) ^ 2 = 488 / 3 := Real.sq_sqrt (by norm_num)
  have h1340 : Real.sqrt (1340 / 3) ^ 2 = 1340 / 3 := Real.sq_sqrt (by norm_num)
  have ha1 : Real.sqrt 1056 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hb1 : Real.sqrt 528 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have ha2 : Real.sqrt 386 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hb2 : Real.sqrt 772 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨by norm_num [example4Quad1_apply, example4InitPt],
    by simp [example4Quad1_apply, example4SwitchPt1, h33],
    by simp [example4Quad2_apply, example4SwitchPt1, h33],
    by simp [example4Quad2_apply, example4SwitchPt2, h66]; norm_num,
    by simp [example4Quad1_apply, example4SwitchPt2, h66]; norm_num,
    by simp [example4Quad1_apply, example4SwitchPt3, h132],
    by simp [example4Quad2_apply, example4SwitchPt3, h132],
    by simp [example4Quad2_apply, example4SwitchPt4, h264]; norm_num,
    by simp [example4Quad1_apply, example4SwitchPt4, h264]; norm_num,
    by simp [example4Quad1_apply, example4SwitchPt5, h528],
    by simp [example4Quad2_apply, example4SwitchPt5, h528],
    by rw [example4SwitchPt6_def, example4Quad2_apply]; dsimp; rw [h488, h1340]; norm_num,
    by rw [example4SwitchPt6_def, example4Quad1_apply]; dsimp; rw [h488, h1340]; norm_num,
    by norm_num [example4Quad1_apply, example4TargetPt],
    by norm_num [example4Quad2_apply, example4TargetPt],
    by simp [example4SwitchPt1], by simp [example4SwitchPt2], by simp [example4SwitchPt3],
    by simp [example4SwitchPt4], by simp [example4SwitchPt5], ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ipnsSet_axisAlignedEllipseIPNS_iff ha1 hb1, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), example4SwitchPt6_def]
    dsimp; rw [h488, h1340]; norm_num
  · rw [mem_ipnsSet_axisAlignedEllipseIPNS_iff ha2 hb2, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), example4SwitchPt6_def]
    dsimp; rw [h488, h1340]; norm_num
  · intro q hq1 hq2 hQ2 hQ1
    simp only [example4Quad2_apply, example4Quad1_apply] at hQ2 hQ1
    have hx2 : q.1 ^ 2 = 488 / 3 := by linarith
    have hy2 : q.2 ^ 2 = 1340 / 3 := by linarith
    ext <;> dsimp [example4SwitchPt6]
    · rw [← Real.sqrt_sq hq1, hx2]
    · rw [← Real.sqrt_sq hq2, hy2]

private def ptVec (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]

private theorem ptVec_ne_zero_of_quad1_pos {p : ℝ × ℝ} (hp : 0 < example4Quad1 p) :
    ptVec p ≠ 0 := by
  intro h0
  have h1 : p.1 = 0 := congrFun h0 0
  have h2 : p.2 = 0 := congrFun h0 1
  simp [example4Quad1_apply, h1, h2] at hp

private theorem single_interval_example4 (i : Fin 2)
    (hAi : IsPureImaginaryElliptic (![example4Matrix1, example4Matrix2] i))
    (p q : Fin 2 → ℝ) (hp : p ≠ 0)
    (hq : ellipticQuad (![example4Matrix1, example4Matrix2] i) p =
      ellipticQuad (![example4Matrix1, example4Matrix2] i) q) :
    ∃ (s : SwitchingSchedule 2 1) (x : ℝ → (Fin 2 → ℝ)),
      s.σ 0 = i ∧ IsSwitchedTrajectory example4Sys s x p q := by
  obtain ⟨T, hT_pos, hflow⟩ := exists_ellipticFlow_eq hAi hp hq
  let s : SwitchingSchedule 2 1 :=
    { τ := fun j => if j = 0 then 0 else T
      σ := fun _ => i
      τ_zero := by simp
      monotone_τ := fun a b hab => by
        fin_cases a <;> fin_cases b <;>
          first | exact le_rfl | exact hT_pos.le | exact absurd hab (by decide) }
  have hc : Continuous (fun t => ellipticFlow (![example4Matrix1, example4Matrix2] i) t p) := by
    simp only [ellipticFlow_def]
    exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
      continuous_const).add
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _).smul
        continuous_const)
  refine ⟨s, fun t => ellipticFlow (![example4Matrix1, example4Matrix2] i) t p, rfl,
    (isSwitchedTrajectory_iff _ _ _ _ _).mpr ⟨hc, by simp [s], by simp [s, hflow], fun _ t _ j =>
      by simpa [example4Sys_def, s] using
        (hasDerivAt_pi.mp (ellipticFlow_hasDerivAt hAi p t) j).hasDerivWithinAt⟩⟩

private theorem append_step_example4 {m : ℕ}
    {sched : SwitchingSchedule 2 (m + 1)} {x : ℝ → (Fin 2 → ℝ)}
    {A B : Fin 2 → ℝ} (C : Fin 2 → ℝ)
    (hx : IsSwitchedTrajectory example4Sys sched x A B)
    (i₂ : Fin 2) (hAi₂ : IsPureImaginaryElliptic (![example4Matrix1, example4Matrix2] i₂))
    (hB : B ≠ 0)
    (hQ : ellipticQuad (![example4Matrix1, example4Matrix2] i₂) B =
      ellipticQuad (![example4Matrix1, example4Matrix2] i₂) C)
    (hne : sched.σ ⟨m, Nat.lt_succ_self m⟩ ≠ i₂) :
    ∃ (sched' : SwitchingSchedule 2 (m + 1 + 1)) (x' : ℝ → (Fin 2 → ℝ)),
      sched'.σ ⟨0, Nat.succ_pos (m + 1)⟩ = sched.σ ⟨0, Nat.succ_pos m⟩ ∧
      sched'.σ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = i₂ ∧
      switchCount sched' = switchCount sched + 1 ∧
      IsSwitchedTrajectory example4Sys sched' x' A C := by
  obtain ⟨s₂, x₂, hσ₂, hx₂⟩ := single_interval_example4 i₂ hAi₂ B C hB hQ
  refine ⟨sched.append s₂,
    Set.piecewise (Set.Iic (sched.τ (Fin.last (m + 1)))) x
      (fun t => x₂ (t - sched.τ (Fin.last (m + 1)))),
    ?_, ?_, ?_, hx.append hx₂⟩
  · exact sched.append_σ_left s₂ (Nat.succ_pos m)
  · simpa [hσ₂] using
      sched.append_σ_right s₂ (i := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) le_rfl
  · rw [switchCount_append_eq sched s₂ (Nat.succ_pos m) Nat.one_pos, switchCount_one, add_zero]
    have hσ' : s₂.σ ⟨0, Nat.one_pos⟩ = i₂ := hσ₂
    have hlast_eq : sched.σ ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ =
        sched.σ ⟨m, Nat.lt_succ_self m⟩ := rfl
    rw [hσ', hlast_eq, ite_eq_left_iff.mpr (fun h => False.elim (h hne))]

/-- **Explicit 6-Switch Trajectory Witness for Example 4** (``,
`sws_plain.tex`, lines 972–983): constructs an explicit alternating 7-interval switching schedule
`sched : SwitchingSchedule 2 7` (`sched.σ 0 = 0`, `switchCount sched = 6`) and continuous
trajectory `x : ℝ → Fin 2 → ℝ` of `example4Sys` steering `example4InitVec` (`![2, 5]`) to
`example4TargetVec` (`![12, 22]`) through `example4SwitchPt1..6`. -/
theorem example4_exists_six_switch_trajectory :
    ∃ (sched : SwitchingSchedule 2 7) (x : ℝ → (Fin 2 → ℝ)),
      sched.σ 0 = 0 ∧ switchCount sched = 6 ∧
      IsSwitchedTrajectory example4Sys sched x example4InitVec example4TargetVec := by
  have hA₁ : IsPureImaginaryElliptic (![example4Matrix1, example4Matrix2] 0) := by
    simpa [example4Matrix1_def] using isPureImaginaryElliptic_oscillatorMatrix (by norm_num)
  have hA₂ : IsPureImaginaryElliptic (![example4Matrix1, example4Matrix2] 1) := by
    simpa [example4Matrix2_def] using isPureImaginaryElliptic_oscillatorMatrix (by norm_num)
  have hchain := example4_switching_chain_on_ellipses
  have hq1 : ∀ p : ℝ × ℝ,
      ellipticQuad (![example4Matrix1, example4Matrix2] 0) (ptVec p) = example4Quad1 p := fun p =>
    by simpa [ptVec] using ellipticQuad_example4Matrix1 (ptVec p)
  have hq2 : ∀ p : ℝ × ℝ,
      ellipticQuad (![example4Matrix1, example4Matrix2] 1) (ptVec p) = example4Quad2 p := fun p =>
    by simpa [ptVec] using ellipticQuad_example4Matrix2 (ptVec p)
  have hInit : example4InitVec = ptVec example4InitPt := by
    ext i; fin_cases i <;> simp [example4InitVec, example4InitPt, ptVec]
  have hTarget : example4TargetVec = ptVec example4TargetPt := by
    ext i; fin_cases i <;> simp [example4TargetVec, example4TargetPt, ptVec]
  obtain ⟨s0, x0, h0_0, hx0⟩ := single_interval_example4 0 hA₁
    (ptVec example4InitPt) (ptVec example4SwitchPt1)
    (ptVec_ne_zero_of_quad1_pos (by linarith [hchain.1]))
    (by rw [hq1, hq1, hchain.1, hchain.2.1])
  obtain ⟨s1, x1, h1_0, h1_l, hc1, hx1⟩ := append_step_example4 (ptVec example4SwitchPt2) hx0
    1 hA₂ (ptVec_ne_zero_of_quad1_pos (by linarith [hchain.2.1]))
    (by rw [hq2, hq2, hchain.2.2.1, hchain.2.2.2.1])
    (by change s0.σ 0 ≠ 1; rw [h0_0]; decide)
  obtain ⟨s2, x2, h2_0, h2_l, hc2, hx2⟩ := append_step_example4 (ptVec example4SwitchPt3) hx1
    0 hA₁ (ptVec_ne_zero_of_quad1_pos (by linarith [hchain.2.2.2.2.1]))
    (by rw [hq1, hq1, hchain.2.2.2.2.1, hchain.2.2.2.2.2.1])
    (by rw [h1_l]; decide)
  obtain ⟨s3, x3, h3_0, h3_l, hc3, hx3⟩ := append_step_example4 (ptVec example4SwitchPt4) hx2
    1 hA₂ (ptVec_ne_zero_of_quad1_pos (by linarith [hchain.2.2.2.2.2.1]))
    (by rw [hq2, hq2, hchain.2.2.2.2.2.2.1, hchain.2.2.2.2.2.2.2.1])
    (by rw [h2_l]; decide)
  obtain ⟨s4, x4, h4_0, h4_l, hc4, hx4⟩ := append_step_example4 (ptVec example4SwitchPt5) hx3
    0 hA₁ (ptVec_ne_zero_of_quad1_pos (by linarith [hchain.2.2.2.2.2.2.2.2.1]))
    (by rw [hq1, hq1, hchain.2.2.2.2.2.2.2.2.1, hchain.2.2.2.2.2.2.2.2.2.1])
    (by rw [h3_l]; decide)
  obtain ⟨s5, x5, h5_0, h5_l, hc5, hx5⟩ := append_step_example4 (ptVec example4SwitchPt6) hx4
    1 hA₂ (ptVec_ne_zero_of_quad1_pos (by linarith [hchain.2.2.2.2.2.2.2.2.2.1]))
    (by rw [hq2, hq2, hchain.2.2.2.2.2.2.2.2.2.2.1, hchain.2.2.2.2.2.2.2.2.2.2.2.1])
    (by rw [h4_l]; decide)
  obtain ⟨s6, x6, h6_0, _, hc6, hx6⟩ := append_step_example4 (ptVec example4TargetPt) hx5
    0 hA₁ (ptVec_ne_zero_of_quad1_pos (by linarith [hchain.2.2.2.2.2.2.2.2.2.2.2.2.1]))
    (by rw [hq1, hq1, hchain.2.2.2.2.2.2.2.2.2.2.2.2.1, hchain.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (by rw [h5_l]; decide)
  refine ⟨s6, x6, ?_, ?_, hInit ▸ hTarget ▸ hx6⟩
  · change s6.σ ⟨0, Nat.succ_pos 6⟩ = 0
    rw [h6_0, h5_0, h4_0, h3_0, h2_0, h1_0]; exact h0_0
  · rw [hc6, hc5, hc4, hc3, hc2, hc1, switchCount_one]

/-- **Impossibility of Fewer Than 6 Switches in Example 4** (``,
`sws_plain.tex`, lines 972–983): ANY continuous switched trajectory of `example4Sys` from
`example4InitVec` to `example4TargetVec` starting in mode `0` (with arbitrary schedule length `k`,
stuttering, and either final mode) requires `6 ≤ switchCount sched`. -/
theorem example4_no_fewer_than_six_switches {k : ℕ} (hk : 0 < k)
    (sched : SwitchingSchedule 2 k) (x : ℝ → (Fin 2 → ℝ))
    (h0 : sched.σ ⟨0, hk⟩ = 0)
    (hx : IsSwitchedTrajectory example4Sys sched x example4InitVec example4TargetVec) :
    6 ≤ switchCount sched := by
  have hA₁ : IsPureImaginaryElliptic example4Matrix1 := by
    simpa [example4Matrix1_def] using isPureImaginaryElliptic_oscillatorMatrix (by norm_num)
  have hA₂ : IsPureImaginaryElliptic example4Matrix2 := by
    simpa [example4Matrix2_def] using isPureImaginaryElliptic_oscillatorMatrix (by norm_num)
  have hbounds : ∀ p : Fin 2 → ℝ,
      (1 / 4 : ℝ) * ellipticQuad example4Matrix1 p ≤ ellipticQuad example4Matrix2 p ∧
      ellipticQuad example4Matrix2 p ≤ 1 * ellipticQuad example4Matrix1 p := fun p => by
    rw [ellipticQuad_example4Matrix1, ellipticQuad_example4Matrix2, example4Quad1_apply,
      example4Quad2_apply]
    exact ⟨by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)],
      by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]⟩
  have hx' : IsSwitchedTrajectory (linearSwitchedSystem ![example4Matrix1, example4Matrix2])
      sched x example4InitVec example4TargetVec := by
    simpa [example4Sys_def] using hx
  obtain ⟨hbd1, hbd2⟩ := isSwitchedTrajectory_ellipticQuad_bound hA₁ hA₂ (m_min := 1 / 4)
    (m_max := 1) (by norm_num) (by norm_num) hbounds sched x example4InitVec example4TargetVec hx'
  have hQ1A : ellipticQuad example4Matrix1 example4InitVec = 33 := by
    rw [ellipticQuad_example4Matrix1, example4InitVec_def, example4Quad1_apply]; norm_num
  have hQ1B : ellipticQuad example4Matrix1 example4TargetVec = 772 := by
    rw [ellipticQuad_example4Matrix1, example4TargetVec_def, example4Quad1_apply]; norm_num
  have hQ2B : ellipticQuad example4Matrix2 example4TargetVec = 556 := by
    rw [ellipticQuad_example4Matrix2, example4TargetVec_def, example4Quad2_apply]; norm_num
  have hratio : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
  simp only [hQ1A, hQ1B, hQ2B, hratio] at hbd1 hbd2
  have htwo := two_mul_modeOneRunCount_eq hk sched
  rw [h0] at htwo; simp only [Fin.zero_ne_one, ↓reduceIte, add_zero] at htwo
  by_cases hlast : sched.σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0
  · have hrun : 3 ≤ modeOneRunCount sched := by
      by_contra hlt
      have hpow : (4 : ℝ) ^ modeOneRunCount sched ≤ 4 ^ 2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [hlast] at htwo; simp only [Fin.zero_ne_one, ↓reduceIte, add_zero] at htwo
    omega
  · have hlast1 : sched.σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 1 := by
      generalize hm : sched.σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = m
      fin_cases m
      · exact absurd hm hlast
      · rfl
    obtain ⟨_, hQ2_le⟩ := hbd2 hk hlast1
    have hrun : 4 ≤ modeOneRunCount sched := by
      by_contra hlt
      have hpow : (4 : ℝ) ^ (modeOneRunCount sched - 1) ≤ 4 ^ 2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [hlast1] at htwo; simp only [↓reduceIte] at htwo
    omega

/-- **Example 4 Six-Switch Minimality Summary** (``, `sws_plain.tex`,
lines 972–983): the circumscribed scale sequence `circumscribedScaleSeq 33 4` shows 2 mode-2
cycles fall short (`528 < 772`) while 3 mode-2 cycles suffice (`772 ≤ 2112`), and 6 switches is
both achievable (`example4_exists_six_switch_trajectory`) and optimal across all trajectories
starting in mode `0` (`example4_no_fewer_than_six_switches`). -/
theorem example4_six_switches_minimal :
    circumscribedScaleSeq 33 4 2 = 528 ∧
    circumscribedScaleSeq 33 4 2 < example4Quad1 example4TargetPt ∧
    circumscribedScaleSeq 33 4 3 = 2112 ∧
    example4Quad1 example4TargetPt ≤ circumscribedScaleSeq 33 4 3 ∧
    (∃ (sched : SwitchingSchedule 2 7) (x : ℝ → (Fin 2 → ℝ)),
      sched.σ 0 = 0 ∧ switchCount sched = 6 ∧
      IsSwitchedTrajectory example4Sys sched x example4InitVec example4TargetVec) ∧
    (∀ {k : ℕ} (hk : 0 < k) (sched : SwitchingSchedule 2 k) (x : ℝ → (Fin 2 → ℝ)),
      sched.σ ⟨0, hk⟩ = 0 →
      IsSwitchedTrajectory example4Sys sched x example4InitVec example4TargetVec →
      6 ≤ switchCount sched) :=
  ⟨by rw [circumscribedScaleSeq_def]; norm_num,
   by rw [circumscribedScaleSeq_def, example4Quad1_apply, example4TargetPt_def]; norm_num,
   by rw [circumscribedScaleSeq_def]; norm_num,
   by rw [circumscribedScaleSeq_def, example4Quad1_apply, example4TargetPt_def]; norm_num,
   example4_exists_six_switch_trajectory,
   fun hk sched x h0 hx => example4_no_fewer_than_six_switches hk sched x h0 hx⟩

/-- **Line 983 Statement-Discrepancy Counterexample** (``,
`sws_plain.tex`, line 983): the printed 6th switching point
`(23.2054167141, 12.86501593890354)` does not lie on either the third mode-2 ellipse $E_2^3$
($Q_2 = 528$) or the target ellipse $E_f$ ($Q_1 = 772$), whereas the exact intersection point
`example4SwitchPt6` lies on both. See `README.md` (`## Formalization Notes`). -/
theorem errata_example4_sixth_point_counterexample :
    let p : ℝ × ℝ := (23.2054167141, 12.86501593890354)
    example4Quad2 p ≠ 528 ∧ example4Quad1 p ≠ 772 ∧
    example4Quad2 example4SwitchPt6 = 528 ∧ example4Quad1 example4SwitchPt6 = 772 := by
  have hchain := example4_switching_chain_on_ellipses
  refine ⟨?_, ?_, hchain.2.2.2.2.2.2.2.2.2.2.2.1, hchain.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · simp only [example4Quad2_apply]; norm_num
  · simp only [example4Quad1_apply]; norm_num

/-! ## 2. Example 5 (``): Nonzero-Trace Spiral Discrepancy & Repaired System -/

/-- First subsystem matrix $A_1 = \begin{pmatrix} 0 & 1 \\ -2 & 0 \end{pmatrix}$ of Example 5
(``, `sws_plain.tex`, lines 1019–1022). -/
def example5Matrix1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, 0]

theorem example5Matrix1_def : example5Matrix1 = !![0, 1; -2, 0] := by rfl

theorem example5Matrix1_eq_oscillatorMatrix : example5Matrix1 = oscillatorMatrix 2 := by
  rw [example5Matrix1_def, oscillatorMatrix_def]

/-- Literally printed second subsystem matrix
$A_2 = \begin{pmatrix} 1 & 1 \\ -2 & 1 \end{pmatrix}$ of Example 5
(``, `sws_plain.tex`, lines 1023–1026). -/
def example5Matrix2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -2, 1]

theorem example5Matrix2_def : example5Matrix2 = !![1, 1; -2, 1] := by rfl

/-- Initial planar state $(2, 5)$ of Example 5 (`sws_plain.tex`, line 1026). -/
def example5InitPt : ℝ × ℝ := (2, 5)

theorem example5InitPt_def : example5InitPt = (2, 5) := by rfl

/-- Target planar state $(30, 22)$ of Example 5 (`sws_plain.tex`, line 1026). -/
def example5TargetPt : ℝ × ℝ := (30, 22)

theorem example5TargetPt_def : example5TargetPt = (30, 22) := by rfl

/-- Initial state vector `![2, 5]` in `Fin 2 → ℝ` for Example 5 (`sws_plain.tex`, line 1026). -/
def example5InitVec : Fin 2 → ℝ := ![2, 5]

theorem example5InitVec_def : example5InitVec = ![2, 5] := by rfl

/-- Target state vector `![30, 22]` in `Fin 2 → ℝ` for Example 5 (`sws_plain.tex`, line 1026). -/
def example5TargetVec : Fin 2 → ℝ := ![30, 22]

theorem example5TargetVec_def : example5TargetVec = ![30, 22] := by rfl

private theorem charpoly_map_fin_two_root_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := by
  have hchar : A.charpoly.map (algebraMap ℝ ℂ) = Polynomial.X ^ 2 -
      Polynomial.C (A.trace : ℂ) * Polynomial.X + Polynomial.C (A.det : ℂ) := by
    rw [Matrix.charpoly_fin_two]
    simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  simp [Polynomial.IsRoot, hchar]

/-- **Spectral Invariants of Example 5** (``, `sws_plain.tex`, lines 1018–1028):
`example5Matrix1` has trace $0$, determinant $2$, and pure imaginary eigenvalues $\pm i\sqrt{2}$,
whereas `example5Matrix2` has trace $2$, determinant $3$, and complex eigenvalues
$1 \pm i\sqrt{2}$. -/
theorem example5_spectral_invariants :
    Matrix.trace example5Matrix1 = 0 ∧
    Matrix.det example5Matrix1 = 2 ∧
    IsPureImaginaryElliptic example5Matrix1 ∧
    Matrix.trace example5Matrix2 = 2 ∧
    Matrix.det example5Matrix2 = 3 ∧
    (∀ μ : ℂ, (example5Matrix1.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      μ = Complex.I * Real.sqrt 2 ∨ μ = -(Complex.I * Real.sqrt 2)) ∧
    (∀ μ : ℂ, (example5Matrix2.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      μ = 1 + Complex.I * Real.sqrt 2 ∨ μ = 1 - Complex.I * Real.sqrt 2) := by
  have htr1 : Matrix.trace example5Matrix1 = 0 := by
    simp [example5Matrix1, Matrix.trace, Fin.sum_univ_two]
  have hdet1 : Matrix.det example5Matrix1 = 2 := by
    simp [example5Matrix1, Matrix.det_fin_two]
  have hell1 : IsPureImaginaryElliptic example5Matrix1 :=
    (isPureImaginaryElliptic_iff _).mpr ⟨htr1, by rw [hdet1]; norm_num⟩
  have htr2 : Matrix.trace example5Matrix2 = 2 := by
    simp [example5Matrix2, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdet2 : Matrix.det example5Matrix2 = 3 := by
    simp [example5Matrix2, Matrix.det_fin_two]; norm_num
  have h2C : (Complex.I * Real.sqrt 2) ^ 2 = (-2 : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rw [hsq]; ring
  refine ⟨htr1, hdet1, hell1, htr2, hdet2, ?_, ?_⟩
  · intro μ
    rw [charpoly_map_fin_two_root_iff, htr1, hdet1]
    push_cast
    have hfac : μ ^ 2 - (0 : ℂ) * μ + (2 : ℂ) =
        (μ - Complex.I * Real.sqrt 2) * (μ + Complex.I * Real.sqrt 2) := by
      linear_combination h2C
    rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · intro μ
    rw [charpoly_map_fin_two_root_iff, htr2, hdet2]
    push_cast
    have hfac : μ ^ 2 - (2 : ℂ) * μ + (3 : ℂ) =
        (μ - (1 + Complex.I * Real.sqrt 2)) * (μ - (1 - Complex.I * Real.sqrt 2)) := by
      linear_combination h2C
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Lines 1026–1028 Statement Discrepancy (No Pure Imaginary Eigenvalues)**:
the printed matrix `example5Matrix2 := !![1, 1; -2, 1]` is NOT `IsPureImaginaryElliptic` and
every complex root $\mu$ of its characteristic polynomial has real part
$\mathrm{Re}(\mu) = 1 \neq 0$. See `README.md` (`## Formalization Notes`). -/
theorem errata_example5_A2_no_pure_imaginary_eigenvalues :
    ¬ IsPureImaginaryElliptic example5Matrix2 ∧
    ∀ μ : ℂ, (example5Matrix2.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ →
      μ.re = 1 ∧ μ.re ≠ 0 := by
  have hspec := example5_spectral_invariants
  refine ⟨fun h => by linarith [h.trace_eq_zero, hspec.2.2.2.1], fun μ hμ => ?_⟩
  rcases (hspec.2.2.2.2.2.2 μ).mp hμ with rfl | rfl <;>
    simp [Complex.add_re, Complex.sub_re]

/-- **Lines 1026–1028 Statement Discrepancy (Exponential Spiral Growth)**:
along ANY differentiable trajectory $x$ of $\dot{\mathbf{x}} = A_2 \mathbf{x}$
(`example5Matrix2`) on $[0, T]$, the quadratic form $2x_0(t)^2 + x_1(t)^2$ satisfies
$2x_0(t)^2 + x_1(t)^2 = e^{2t}(2x_0(0)^2 + x_1(0)^2)$, so every nonzero solution spirals
exponentially outward rather than tracing a closed ellipse. See `README.md`
(`## Formalization Notes`). -/
theorem errata_example5_A2_spiral_growth {T : ℝ} {x : ℝ → (Fin 2 → ℝ)}
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin 2,
      HasDerivWithinAt (fun s => x s j) ((example5Matrix2.mulVec (x t)) j) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T,
      2 * x t 0 ^ 2 + x t 1 ^ 2 = Real.exp (2 * t) * (2 * x 0 0 ^ 2 + x 0 1 ^ 2) := by
  let S := Set.Icc 0 T
  let Q : ℝ → ℝ := fun s => 2 * x s 0 ^ 2 + x s 1 ^ 2
  let g : ℝ → ℝ := fun s => Real.exp (-2 * s) * Q s
  have hx0 : ContinuousOn (fun s => x s 0) S := fun t ht => (hx t ht 0).continuousWithinAt
  have hx1 : ContinuousOn (fun s => x s 1) S := fun t ht => (hx t ht 1).continuousWithinAt
  have hQ_cont : ContinuousOn Q S :=
    (continuousOn_const.mul (hx0.pow 2)).add (hx1.pow 2)
  have hg_cont : ContinuousOn g S :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hQ_cont
  have hg_deriv : ∀ t ∈ interior S, HasDerivWithinAt g 0 (interior S) t := fun t ht => by
    have hm0 : (example5Matrix2.mulVec (x t)) 0 = x t 0 + x t 1 := by
      simp [example5Matrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : (example5Matrix2.mulVec (x t)) 1 = -2 * x t 0 + x t 1 := by
      simp [example5Matrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hd0 := hm0 ▸ (hx t (interior_subset ht) 0).mono interior_subset
    have hd1 := hm1 ▸ (hx t (interior_subset ht) 1).mono interior_subset
    have hdQ : HasDerivWithinAt Q (2 * Q t) (interior S) t := by
      convert ((hd0.fun_pow 2).const_mul 2).fun_add (hd1.fun_pow 2) using 1
      dsimp [Q]; ring
    have hexp : HasDerivWithinAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t))
        (interior S) t := by
      have hlin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp.hasDerivWithinAt
    convert hexp.mul hdQ using 1
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hg_cont hg_deriv
    fun _ _ => le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv
    fun _ _ => le_rfl
  intro t ht
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hgt_eq : g t = g 0 := le_antisymm (hanti h0 ht ht.1) (hmono h0 ht ht.1)
  have h0_eq : g 0 = Q 0 := by simp [g]
  have hexp_inv : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
  calc Q t = Real.exp (2 * t) * g t := by dsimp [g]; rw [← mul_assoc, hexp_inv, one_mul]
    _ = Real.exp (2 * t) * Q 0 := by rw [hgt_eq, h0_eq]

/-- **Explicit Non-Elliptic Spiral Trajectory Witness at Example 5's Initial Point**:
$x(t) = e^t \exp(t A_1) (2, 5)^T$ solves $\dot{x} = A_2 x$ with $x(0) = (2, 5)^T$ and strictly
increasing energy $2 x_0(t)^2 + x_1(t)^2 = 33 e^{2t}$ for all $t > 0$. See `README.md`
(`## Formalization Notes`). -/
theorem errata_example5_A2_explicit_init_spiral :
    let x : ℝ → (Fin 2 → ℝ) :=
      fun t => Real.exp t • ellipticFlow example5Matrix1 t example5InitVec
    x 0 = example5InitVec ∧
    (∀ t : ℝ, HasDerivAt x (example5Matrix2.mulVec (x t)) t) ∧
    ∀ t : ℝ, 0 < t → 2 * x 0 0 ^ 2 + x 0 1 ^ 2 < 2 * x t 0 ^ 2 + x t 1 ^ 2 := by
  let x : ℝ → (Fin 2 → ℝ) := fun t => Real.exp t • ellipticFlow example5Matrix1 t example5InitVec
  have hA₁ := example5_spectral_invariants.2.2.1
  have h0 : x 0 = example5InitVec := by simp [x]
  have hd : ∀ t : ℝ, HasDerivAt x (example5Matrix2.mulVec (x t)) t := fun t => by
    have hsmul := (Real.hasDerivAt_exp t).smul (ellipticFlow_hasDerivAt hA₁ example5InitVec t)
    refine hsmul.congr_deriv ?_
    ext j; fin_cases j <;>
      simp [x, example5Matrix1, example5Matrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  refine ⟨h0, hd, fun t ht => ?_⟩
  change 2 * x 0 0 ^ 2 + x 0 1 ^ 2 < 2 * x t 0 ^ 2 + x t 1 ^ 2
  have hgrowth := errata_example5_A2_spiral_growth (T := t)
    (fun s _ j => (hasDerivAt_pi.mp (hd s) j).hasDerivWithinAt) t ⟨ht.le, le_rfl⟩
  rw [hgrowth, h0, example5InitVec_def]
  have hinit : (2 : ℝ) * (![2, 5] : Fin 2 → ℝ) 0 ^ 2 + (![2, 5] : Fin 2 → ℝ) 1 ^ 2 = 33 := by
    norm_num
  have hexp : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  rw [hinit]; nlinarith

/-- Repaired trace-zero second subsystem matrix
$A_2^{\mathrm{rep}} = \begin{pmatrix} 1 & 1 \\ -3 & -1 \end{pmatrix}$ for Example 5, having
$\mathrm{Tr}(A_2^{\mathrm{rep}}) = 0$, $\det(A_2^{\mathrm{rep}}) = 2 > 0$, pure imaginary
eigenvalues $\pm i\sqrt{2}$, and rotated elliptical invariant $3x^2 + 2xy + y^2$. -/
def example5RepairedMatrix2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -3, -1]

theorem example5RepairedMatrix2_def : example5RepairedMatrix2 = !![1, 1; -3, -1] := by rfl

/-- `example5RepairedMatrix2` satisfies `IsPureImaginaryElliptic`. -/
theorem isPureImaginaryElliptic_example5RepairedMatrix2 :
    IsPureImaginaryElliptic example5RepairedMatrix2 := by
  refine (isPureImaginaryElliptic_iff _).mpr ⟨?_, ?_⟩
  · simp [example5RepairedMatrix2, Matrix.trace, Fin.sum_univ_two]
  · simp [example5RepairedMatrix2, Matrix.det_fin_two]

/-- **Repaired Example 5 Rotated Ellipse Invariants**: `example5RepairedMatrix2` has trace $0$,
determinant $2 > 0$, pure imaginary eigenvalues $\pm i\sqrt{2}$, and rotated quadratic invariant
`ellipticQuad example5RepairedMatrix2 p = 3 * p 0 ^ 2 + 2 * p 0 * p 1 + p 1 ^ 2` with nonzero
mixed cross-term coefficient `2 ≠ 0`. -/
theorem example5RepairedMatrix2_invariants :
    Matrix.trace example5RepairedMatrix2 = 0 ∧
    Matrix.det example5RepairedMatrix2 = 2 ∧
    IsPureImaginaryElliptic example5RepairedMatrix2 ∧
    (∀ p : Fin 2 → ℝ,
      ellipticQuad example5RepairedMatrix2 p = 3 * p 0 ^ 2 + 2 * p 0 * p 1 + p 1 ^ 2) ∧
    (∀ p : Fin 2 → ℝ,
      ellipticQuad example5RepairedMatrix2 p = ellipseQuadForm 3 1 1 (p 0, p 1)) ∧
    (2 : ℝ) ≠ 0 ∧
    (∀ μ : ℂ, (example5RepairedMatrix2.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔
      μ = Complex.I * Real.sqrt 2 ∨ μ = -(Complex.I * Real.sqrt 2)) := by
  have htr : Matrix.trace example5RepairedMatrix2 = 0 := by
    simp [example5RepairedMatrix2, Matrix.trace, Fin.sum_univ_two]
  have hdet : Matrix.det example5RepairedMatrix2 = 2 := by
    simp [example5RepairedMatrix2, Matrix.det_fin_two]; norm_num
  have hquad : ∀ p : Fin 2 → ℝ,
      ellipticQuad example5RepairedMatrix2 p =
        3 * p 0 ^ 2 + 2 * p 0 * p 1 + p 1 ^ 2 := fun p => by
    rw [ellipticQuad_apply]
    have h01 : (0 : ℝ) < example5RepairedMatrix2 0 1 := by simp [example5RepairedMatrix2]
    rw [ite_eq_left_iff.mpr (fun h => absurd h01 h)]
    simp [example5RepairedMatrix2]
  have h2C : (Complex.I * Real.sqrt 2) ^ 2 = (-2 : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rw [hsq]; ring
  refine ⟨htr, hdet, isPureImaginaryElliptic_example5RepairedMatrix2, hquad, fun p => ?_,
    by norm_num, fun μ => ?_⟩
  · rw [hquad, ellipseQuadForm_apply]; ring
  · rw [charpoly_map_fin_two_root_iff, htr, hdet]
    push_cast
    have hfac : μ ^ 2 - (0 : ℂ) * μ + (2 : ℂ) =
        (μ - Complex.I * Real.sqrt 2) * (μ + Complex.I * Real.sqrt 2) := by
      linear_combination h2C
    rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Repaired Example 5 Rotated System Controllability**: the switched system combining
`example5Matrix1` and `example5RepairedMatrix2` is controllable on $\mathbb{R}^2 \setminus \{0\}$
via `pureImaginary_switched_isControllableOn`. -/
theorem example5_repaired_rotated_system_controllable :
    IsControllableOn (linearSwitchedSystem ![example5Matrix1, example5RepairedMatrix2])
      {p : Fin 2 → ℝ | p ≠ 0} := by
  refine pureImaginary_switched_isControllableOn example5_spectral_invariants.2.2.1
    isPureImaginaryElliptic_example5RepairedMatrix2 ?_
  rintro ⟨c, hc⟩
  have h01 := hc ![0, 1]
  have h10 := hc ![1, 0]
  have hq1 : ∀ p : Fin 2 → ℝ,
      ellipticQuad example5Matrix1 p = 2 * p 0 ^ 2 + p 1 ^ 2 := fun p => by
    rw [example5Matrix1_eq_oscillatorMatrix, oscillatorQuad_eq_ellipticQuad]
  have hq2 := example5RepairedMatrix2_invariants.2.2.2.1
  rw [hq2, hq1] at h01 h10
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
  norm_num at h01 h10
  linarith

/-- **Repaired Example 5 Complete Summary**: bundles the rotated-ellipse invariants of
`example5RepairedMatrix2`, controllability on $\mathbb{R}^2 \setminus \{0\}$, and explicit
reachability from `example5InitVec` (`![2, 5]`) to `example5TargetVec` (`![30, 22]`). -/
theorem example5_repaired_rotated_system :
    IsPureImaginaryElliptic example5RepairedMatrix2 ∧
    Matrix.trace example5RepairedMatrix2 = 0 ∧
    Matrix.det example5RepairedMatrix2 = 2 ∧
    (∀ p : Fin 2 → ℝ,
      ellipticQuad example5RepairedMatrix2 p = 3 * p 0 ^ 2 + 2 * p 0 * p 1 + p 1 ^ 2) ∧
    (2 : ℝ) ≠ 0 ∧
    IsControllableOn (linearSwitchedSystem ![example5Matrix1, example5RepairedMatrix2])
      {p : Fin 2 → ℝ | p ≠ 0} ∧
    IsSwitchedPathFromTo (linearSwitchedSystem ![example5Matrix1, example5RepairedMatrix2])
      example5InitVec example5TargetVec := by
  have hinv := example5RepairedMatrix2_invariants
  have hctrl := example5_repaired_rotated_system_controllable
  refine ⟨hinv.2.2.1, hinv.1, hinv.2.1, hinv.2.2.2.1, hinv.2.2.2.2.2.1, hctrl, ?_⟩
  refine (isControllableOn_iff _ _).mp hctrl example5InitVec ?_ example5TargetVec ?_
  · intro h; have := congrFun h 0; norm_num [example5InitVec] at this
  · intro h; have := congrFun h 0; norm_num [example5TargetVec] at this

end Papers.arxiv_2103_13803

end
