module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.MinimumIUT
public import Papers.arxiv_2105_13799.ConstraintTightening

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section VI: Linear Autonomous System Example and Box-Localized Tightening

This module formalizes the 2-state linear time-invariant (LTI) case study from Section VI
(`sec:LinearExample`, `eq:LinSys`, `eq:LinSysPar`) of Omar J. Faqir and Eric C. Kerrigan,
*"Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
predictive control"* (`arXiv:2105.13799v1`), together with a box-localized version of
`meshNodes_tightened_implies_actualState` and joint non-vacuity witnesses for Problems 1–2
(`ProblemETC`, `ProblemSTC`):

1. **System matrices, dynamics, and uniform mesh**: `linSysA`, `linSysE`, `linSysW`, `linSysX0`,
   `linSysDynamics`, `linSysDisturbance`, and the 4-segment uniform mesh `linSysMesh` on `[0, 6]`
   (`h = 3 / 2`, `σ = 1`).
2. **Exact analytical trajectory and global Lipschitz/signal bounds**: `linSysExactSol`,
   `linSysExactSol_zero`, `linSysExactSol_isPlantTrajectory`, `linSysDynamics_isStateLipschitz`
   ($\ell^1$ constant `1`), `linSysDynamics_isStateLipschitz_two` ($\ell^2$ constant `3 / 4`),
   `linSysDynamics_linfty_bound` ($\ell^\infty$ row-sum bound `11 / 20`), and
   `linSysDisturbance_isBoundedSignal`.
3. **Piecewise-linear Forward Euler collocation trajectory**: `linSysFENode`, `linSysFETraj`,
   `linSysFETraj_isPiecewisePoly`, `linSysFETraj_isCollocated`, `linSysFETraj_rightCollocated`,
   `linSysFETraj_not_differentiableAt_interior`, and `linSysFETraj_absErrorBounded`.
4. **Box-localized constraint tightening and joint witnesses**:
   `meshNodes_tightened_implies_actualState_box`, `witness_section6_linearExample`, and
   `witness_problemETC_problemSTC`.

## Source correspondence

Read against `main.tex` (`arXiv:2105.13799v1`, Section II
`\label{prob:ETC}`/`\label{prob:STC}` and Section VI `\label{sec:LinearExample}`,
`\label{eq:LinSys}`, `\label{eq:LinSysPar}`, lines 883–957):
- `\label{eq:LinSys}`, `\label{eq:LinSysPar}`: `linSysA`, `linSysE`, `linSysW`, `linSysX0`,
  `linSysDynamics`, `linSysDisturbance`, `linSysMesh`, `linSysExactSol`, `linSysExactSol_zero`,
  `linSysExactSol_isPlantTrajectory`, `linSysDynamics_isStateLipschitz`,
  `linSysDynamics_isStateLipschitz_two`, `linSysDisturbance_isBoundedSignal`.
- Forward Euler discretization and quadrature error bounds (lines 900–936): `linSysFENode`,
  `linSysFETraj`, `linSysFETraj_isPiecewisePoly`, `linSysFETraj_isCollocated`,
  `linSysFETraj_rightCollocated`, `linSysFETraj_not_differentiableAt_interior`,
  `linSysFETraj_absErrorBounded`, `witness_section6_linearExample`.
- Problems 1–2 (`\label{prob:ETC}`, `\label{prob:STC}`): `witness_problemETC_problemSTC`.

## Source discrepancies

None for Section VI.
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set

/-! ### 1. Section VI: 2-state linear autonomous system -/

section LinearAutonomousExample

/-- State matrix `A = ![![1 / 20, 1 / 2], ![0, -(1 / 2)]]` of the 2-state linear system. -/
noncomputable def linSysA : Fin 2 → Fin 2 → ℝ := ![![1 / 20, 1 / 2], ![0, -(1 / 2)]]

/-- Definitional unfolding of `linSysA`. -/
lemma linSysA_def : linSysA = ![![1 / 20, 1 / 2], ![0, -(1 / 2)]] := rfl

/-- Pointwise evaluation of `linSysA`. -/
@[simp, grind =] lemma linSysA_apply (i j : Fin 2) :
    linSysA i j = (![![1 / 20, 1 / 2], ![0, -(1 / 2)]] : Fin 2 → Fin 2 → ℝ) i j := rfl

/-- Disturbance input vector `E = ![1, 1]` of the 2-state linear system. -/
noncomputable def linSysE : Fin 2 → ℝ := ![1, 1]

/-- Definitional unfolding of `linSysE`. -/
lemma linSysE_def : linSysE = ![1, 1] := rfl

/-- Pointwise evaluation of `linSysE`. -/
@[simp, grind =] lemma linSysE_apply (i : Fin 2) : linSysE i = (![1, 1] : Fin 2 → ℝ) i := rfl

/-- Constant scalar disturbance amplitude `wHat = 1 / 100` of the 2-state linear system. -/
noncomputable def linSysW : ℝ := 1 / 100

/-- Definitional unfolding of `linSysW`. -/
lemma linSysW_def : linSysW = 1 / 100 := rfl

/-- Simplification of `linSysW` to `1 / 100`. -/
@[simp, grind =] lemma linSysW_eq : linSysW = 1 / 100 := rfl

/-- Initial state `x₀ = ![10, 10]` of the 2-state linear system. -/
noncomputable def linSysX0 : Fin 2 → ℝ := ![10, 10]

/-- Definitional unfolding of `linSysX0`. -/
lemma linSysX0_def : linSysX0 = ![10, 10] := rfl

/-- Pointwise evaluation of `linSysX0`. -/
@[simp, grind =] lemma linSysX0_apply (i : Fin 2) : linSysX0 i = (![10, 10] : Fin 2 → ℝ) i := rfl

/-- Nominal autonomous linear dynamics `f(t, x, u) = A x` of the 2-state LTI system. -/
noncomputable def linSysDynamics (_ : ℝ) (x : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![1 / 20 * x 0 + 1 / 2 * x 1, -(1 / 2) * x 1]

/-- Definitional unfolding of `linSysDynamics`. -/
lemma linSysDynamics_def (t : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    linSysDynamics t x u = ![1 / 20 * x 0 + 1 / 2 * x 1, -(1 / 2) * x 1] := rfl

/-- Pointwise evaluation of `linSysDynamics`. -/
@[simp, grind =] lemma linSysDynamics_apply (t : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (i : Fin 2) :
    linSysDynamics t x u i =
      (![1 / 20 * x 0 + 1 / 2 * x 1, -(1 / 2) * x 1] : Fin 2 → ℝ) i := rfl

/-- Matrix-vector form `linSysDynamics t x u i = ∑ j : Fin 2, linSysA i j * x j`. -/
lemma linSysDynamics_eq_mulVec (t : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) (i : Fin 2) :
    linSysDynamics t x u i = ∑ j : Fin 2, linSysA i j * x j := by
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Additive disturbance signal `v(t) = E wHat = ![1 / 100, 1 / 100]` of the 2-state system. -/
noncomputable def linSysDisturbance (_ : ℝ) : Fin 2 → ℝ := ![1 / 100, 1 / 100]

/-- Definitional unfolding of `linSysDisturbance`. -/
lemma linSysDisturbance_def (t : ℝ) : linSysDisturbance t = ![1 / 100, 1 / 100] := rfl

/-- Pointwise evaluation of `linSysDisturbance`. -/
@[simp, grind =] lemma linSysDisturbance_apply (t : ℝ) (i : Fin 2) :
    linSysDisturbance t i = (![1 / 100, 1 / 100] : Fin 2 → ℝ) i := rfl

/-- Relation `linSysDisturbance t i = linSysE i * linSysW`. -/
lemma linSysDisturbance_eq_smul (t : ℝ) (i : Fin 2) :
    linSysDisturbance t i = linSysE i * linSysW := by fin_cases i <;> simp

/-- Coarse 4-segment uniform partition mesh on `[0, 6]` (`h = 3 / 2`, `σ = 1`). -/
noncomputable def linSysMesh : Mesh 4 0 6 :=
  Mesh.uniform 4 (by omega) 0 6 (by norm_num)

/-- Definitional unfolding of `linSysMesh`. -/
lemma linSysMesh_def :
    linSysMesh = Mesh.uniform 4 (by omega) 0 6 (by norm_num) := rfl

/-- Nodal timestamps `linSysMesh.nodes j = (j : ℝ) * (3 / 2)` of `linSysMesh`. -/
@[simp, grind =] lemma linSysMesh_nodes (j : Fin 5) : linSysMesh.nodes j = (j : ℝ) * (3 / 2) := by
  rw [linSysMesh_def, Mesh.uniform_nodes]; ring

/-- Left endpoint `linSysMesh.leftNode k = (k : ℝ) * (3 / 2)` of segment `k`. -/
lemma linSysMesh_leftNode (k : Fin 4) : linSysMesh.leftNode k = (k : ℝ) * (3 / 2) := by
  rw [Mesh.leftNode_apply, linSysMesh_nodes]; rfl

/-- Right endpoint `linSysMesh.rightNode k = ((k : ℝ) + 1) * (3 / 2)` of segment `k`. -/
lemma linSysMesh_rightNode (k : Fin 4) : linSysMesh.rightNode k = ((k : ℝ) + 1) * (3 / 2) := by
  rw [Mesh.rightNode_apply, linSysMesh_nodes, Fin.val_succ, Nat.cast_add, Nat.cast_one]

/-- Segment length `linSysMesh.segLen k = 3 / 2` of segment `k`. -/
lemma linSysMesh_segLen (k : Fin 4) : linSysMesh.segLen k = 3 / 2 := by
  rw [Mesh.segLen_apply, linSysMesh_rightNode, linSysMesh_leftNode]; ring

/-- Quasi-uniformity of `linSysMesh` with aspect ratio `σ = 1` and step `h = 3 / 2`. -/
theorem linSysMesh_isQuasiUniform : IsMeshQuasiUniform linSysMesh 1 (3 / 2) := by
  rw [isMeshQuasiUniform_def]
  have h0 := Mesh.isQuasiUniform_uniform 4 (by omega) 0 6 (by norm_num)
  have hstep : ((6 : ℝ) - 0) / ((4 : ℕ) : ℝ) = 3 / 2 := by norm_num
  rwa [hstep, ← linSysMesh_def] at h0

/-- Exact analytical closed-form trajectory `x(t)` of the perturbed 2-state LTI system on `[0, 6]`
solving `ẋ(t) = A x(t) + E wHat` from `x(0) = ![10, 10]`. -/
noncomputable def linSysExactSol (t : ℝ) : Fin 2 → ℝ :=
  ![1071 / 55 * Real.exp (t / 20) - 499 / 55 * Real.exp (-t / 2) - 2 / 5,
    1 / 50 + 499 / 50 * Real.exp (-t / 2)]

/-- Definitional unfolding of `linSysExactSol`. -/
lemma linSysExactSol_def (t : ℝ) :
    linSysExactSol t =
      ![1071 / 55 * Real.exp (t / 20) - 499 / 55 * Real.exp (-t / 2) - 2 / 5,
        1 / 50 + 499 / 50 * Real.exp (-t / 2)] := rfl

/-- Pointwise evaluation of `linSysExactSol`. -/
@[simp, grind =] lemma linSysExactSol_apply (t : ℝ) (i : Fin 2) :
    linSysExactSol t i =
      (![1071 / 55 * Real.exp (t / 20) - 499 / 55 * Real.exp (-t / 2) - 2 / 5,
        1 / 50 + 499 / 50 * Real.exp (-t / 2)] : Fin 2 → ℝ) i := rfl

/-- Initial condition `linSysExactSol 0 = linSysX0`. -/
theorem linSysExactSol_zero : linSysExactSol 0 = linSysX0 := by
  ext i; fin_cases i <;> simp <;> norm_num

private lemma linSysExactSol_hasDerivAt (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ linSysExactSol s i)
      (linSysDynamics t (linSysExactSol t) (fun _ ↦ 0) i + linSysDisturbance t i) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 20)) (Real.exp (t / 20) * (1 / 20)) t :=
    ((hasDerivAt_id t).div_const (20 : ℝ)).exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (Real.exp (-t / 2) * (-(1 / 2))) t := by
    simpa [neg_div] using ((hasDerivAt_id t).neg.div_const (2 : ℝ)).exp
  fin_cases i
  · refine (((hd1.const_mul (1071 / 55 : ℝ)).sub (hd2.const_mul (499 / 55 : ℝ))).sub_const
      (2 / 5 : ℝ)).congr_deriv (by simp; ring)
  · refine ((hd2.const_mul (499 / 50 : ℝ)).const_add (1 / 50 : ℝ)).congr_deriv (by simp; ring)

/-- Verification that `linSysExactSol` is a smooth plant trajectory of `linSysDynamics` under
`u = 0` and `linSysDisturbance` on `[0, 6]`. -/
theorem linSysExactSol_isPlantTrajectory :
    IsPlantTrajectory linSysDynamics linSysExactSol (fun _ ↦ 0) linSysDisturbance 0 6 ∅ := by
  have hc1 : Continuous (fun t : ℝ ↦ Real.exp (t / 20)) :=
    Real.continuous_exp.comp (continuous_id.div_const 20)
  have hc2 : Continuous (fun t : ℝ ↦ Real.exp (-t / 2)) :=
    Real.continuous_exp.comp (continuous_neg.div_const 2)
  refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t _ ↦ linSysExactSol_hasDerivAt t, fun i ↦ ?_⟩
  · fin_cases i
    · exact (((continuous_const.mul hc1).sub (continuous_const.mul hc2)).sub
        continuous_const).continuousOn
    · exact (continuous_const.add (continuous_const.mul hc2)).continuousOn
  · have hfn : (fun t ↦ deriv (fun s ↦ linSysExactSol s i) t) =
        fun t ↦ linSysDynamics t (linSysExactSol t) (fun _ ↦ 0) i + linSysDisturbance t i :=
      funext fun t ↦ (linSysExactSol_hasDerivAt t i).deriv
    rw [hfn]; fin_cases i
    · have hcont : Continuous fun t : ℝ ↦
          linSysDynamics t (linSysExactSol t) (fun _ ↦ 0) 0 + linSysDisturbance t 0 := by
        simp only [linSysDynamics_apply, linSysExactSol_apply, linSysDisturbance_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (((continuous_const.mul ((continuous_const.mul hc1).sub
          (continuous_const.mul hc2) |>.sub continuous_const)).add
          (continuous_const.mul (continuous_const.add (continuous_const.mul hc2)))).add
          continuous_const)
      exact hcont.intervalIntegrable 0 6
    · have hcont : Continuous fun t : ℝ ↦
          linSysDynamics t (linSysExactSol t) (fun _ ↦ 0) 1 + linSysDisturbance t 1 := by
        simp only [linSysDynamics_apply, linSysExactSol_apply, linSysDisturbance_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (continuous_const.mul (continuous_const.add (continuous_const.mul hc2))).add
          continuous_const
      exact hcont.intervalIntegrable 0 6

private lemma lpVecNorm_one_fin2 (z : Fin 2 → ℝ) : lpVecNorm 1 z = |z 0| + |z 1| := by
  rw [lpVecNorm_def, weightedLpNorm_def, Fin.sum_univ_two]; simp

private lemma lpVecNorm_two_fin2 (z : Fin 2 → ℝ) :
    lpVecNorm 2 z = (z 0 ^ 2 + z 1 ^ 2) ^ (1 / 2 : ℝ) := by
  rw [lpVecNorm_def, weightedLpNorm_def, Fin.sum_univ_two]; simp [sq_abs]

/-- Global $\ell^1$ state Lipschitz bound `IsStateLipschitz 1 1 linSysDynamics 0 6`
(sharp column-sum induced $\ell^1$ norm of `linSysA`). -/
theorem linSysDynamics_isStateLipschitz : IsStateLipschitz 1 1 linSysDynamics 0 6 := by
  intro _ _ x₁ x₂ _; rw [lpVecNorm_one_fin2, lpVecNorm_one_fin2, one_mul]
  simp only [Pi.sub_apply, linSysDynamics_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : |1 / 20 * x₁ 0 + 1 / 2 * x₁ 1 - (1 / 20 * x₂ 0 + 1 / 2 * x₂ 1)| ≤
      1 / 20 * |x₁ 0 - x₂ 0| + 1 / 2 * |x₁ 1 - x₂ 1| := by
    rw [show 1 / 20 * x₁ 0 + 1 / 2 * x₁ 1 - (1 / 20 * x₂ 0 + 1 / 2 * x₂ 1) =
        1 / 20 * (x₁ 0 - x₂ 0) + 1 / 2 * (x₁ 1 - x₂ 1) from by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos (by norm_num)])
      (by rw [abs_mul, abs_of_pos (by norm_num)]))
  have h1 : |-(1 / 2) * x₁ 1 - -(1 / 2) * x₂ 1| = 1 / 2 * |x₁ 1 - x₂ 1| := by
    rw [show -(1 / 2) * x₁ 1 - -(1 / 2) * x₂ 1 = -(1 / 2) * (x₁ 1 - x₂ 1) from by ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num)]
  linarith [abs_nonneg (x₁ 0 - x₂ 0)]

/-- Global $\ell^2$ state Lipschitz bound `IsStateLipschitz 2 (3 / 4) linSysDynamics 0 6`. -/
theorem linSysDynamics_isStateLipschitz_two : IsStateLipschitz 2 (3 / 4) linSysDynamics 0 6 := by
  intro _ _ x₁ x₂ _; rw [lpVecNorm_two_fin2, lpVecNorm_two_fin2]
  simp only [Pi.sub_apply, linSysDynamics_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set d₀ : ℝ := x₁ 0 - x₂ 0; set d₁ : ℝ := x₁ 1 - x₂ 1
  have hsq : (1 / 20 * d₀ + 1 / 2 * d₁) ^ 2 + (-(1 / 2) * d₁) ^ 2 ≤
      (3 / 4) ^ 2 * (d₀ ^ 2 + d₁ ^ 2) := by
    nlinarith [sq_nonneg (1 / 4 * d₁ - 1 / 10 * d₀), sq_nonneg d₀]
  have hrew : (1 / 20 * x₁ 0 + 1 / 2 * x₁ 1 - (1 / 20 * x₂ 0 + 1 / 2 * x₂ 1)) ^ 2 +
      (-(1 / 2) * x₁ 1 - -(1 / 2) * x₂ 1) ^ 2 =
      (1 / 20 * d₀ + 1 / 2 * d₁) ^ 2 + (-(1 / 2) * d₁) ^ 2 := by dsimp only [d₀, d₁]; ring
  rw [hrew]
  have hrpow := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (3 / 4 : ℝ) 2, ← Real.rpow_mul (by positivity)] at hrpow
  simpa using hrpow

/-- Coordinatewise $\ell^\infty$ row-sum Lipschitz bound `11 / 20` of `linSysDynamics`. -/
theorem linSysDynamics_linfty_bound (t : ℝ) (x₁ x₂ : Fin 2 → ℝ) (u : Fin 1 → ℝ) (i : Fin 2) :
    |(linSysDynamics t x₁ u - linSysDynamics t x₂ u) i| ≤
      (11 / 20) * max |(x₁ - x₂) 0| |(x₁ - x₂) 1| := by
  have h0 : |(x₁ - x₂) 0| ≤ max |(x₁ - x₂) 0| |(x₁ - x₂) 1| := le_max_left _ _
  have h1 : |(x₁ - x₂) 1| ≤ max |(x₁ - x₂) 0| |(x₁ - x₂) 1| := le_max_right _ _
  fin_cases i
  · change |1 / 20 * x₁ 0 + 1 / 2 * x₁ 1 - (1 / 20 * x₂ 0 + 1 / 2 * x₂ 1)| ≤ _
    rw [show 1 / 20 * x₁ 0 + 1 / 2 * x₁ 1 - (1 / 20 * x₂ 0 + 1 / 2 * x₂ 1) =
        1 / 20 * (x₁ - x₂) 0 + 1 / 2 * (x₁ - x₂) 1 from by simp; ring]
    have ha : |1 / 20 * (x₁ - x₂) 0| = 1 / 20 * |(x₁ - x₂) 0| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    have hb : |1 / 2 * (x₁ - x₂) 1| = 1 / 2 * |(x₁ - x₂) 1| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [(abs_add_le _ _).trans (add_le_add ha.le hb.le)]
  · change |-(1 / 2) * x₁ 1 - -(1 / 2) * x₂ 1| ≤ _
    rw [show -(1 / 2) * x₁ 1 - -(1 / 2) * x₂ 1 = -(1 / 2) * (x₁ - x₂) 1 from by simp; ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num)]
    linarith [abs_nonneg ((x₁ - x₂) 1)]

/-- Uniform $\ell^1$ signal bound `IsBoundedSignal 1 (1 / 50) linSysDisturbance 0 6`. -/
theorem linSysDisturbance_isBoundedSignal :
    IsBoundedSignal 1 (1 / 50) linSysDisturbance 0 6 := fun _ _ ↦ by
  rw [lpVecNorm_one_fin2]; simp; norm_num

/-- Forward Euler nodal recurrence `x_{k+1} = x_k + (3 / 2) • linSysDynamics 0 x_k 0` starting
from `linSysX0`. -/
noncomputable def linSysFENode : ℕ → Fin 2 → ℝ
  | 0 => linSysX0
  | k + 1 => linSysFENode k + (3 / 2 : ℝ) • linSysDynamics 0 (linSysFENode k) 0

/-- Definitional unfolding of `linSysFENode` at `0`. -/
lemma linSysFENode_def_zero : linSysFENode 0 = linSysX0 := rfl

/-- Definitional unfolding of `linSysFENode` at `k + 1`. -/
lemma linSysFENode_def_succ (k : ℕ) :
    linSysFENode (k + 1) = linSysFENode k + (3 / 2 : ℝ) • linSysDynamics 0 (linSysFENode k) 0 := rfl

/-- Evaluation of `linSysFENode` at `0`. -/
@[simp, grind =] lemma linSysFENode_zero : linSysFENode 0 = linSysX0 := rfl

/-- Evaluation of `linSysFENode` at `k + 1`. -/
@[simp, grind =] lemma linSysFENode_succ (k : ℕ) :
    linSysFENode (k + 1) = linSysFENode k + (3 / 2 : ℝ) • linSysDynamics 0 (linSysFENode k) 0 := rfl

private lemma linSysFENode_one : linSysFENode 1 = ![73 / 4, 5 / 2] := by
  ext i; fin_cases i <;> simp [linSysFENode_succ] <;> norm_num

private lemma linSysFENode_two : linSysFENode 2 = ![3439 / 160, 5 / 8] := by
  ext i; fin_cases i <;> simp [linSysFENode_succ] <;> norm_num

private lemma linSysFENode_three : linSysFENode 3 = ![150877 / 6400, 5 / 32] := by
  ext i; fin_cases i <;> simp [linSysFENode_succ] <;> norm_num

/-- Piecewise-linear Forward Euler state trajectory on `linSysMesh` interpolating `linSysFENode`
linearly on each `[linSysMesh.leftNode k, linSysMesh.rightNode k]`. -/
noncomputable def linSysFETraj (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 3 / 2 then linSysFENode 0 + (t - 0) • linSysDynamics 0 (linSysFENode 0) 0
  else if t ≤ 3 then linSysFENode 1 + (t - 3 / 2) • linSysDynamics 0 (linSysFENode 1) 0
  else if t ≤ 9 / 2 then linSysFENode 2 + (t - 3) • linSysDynamics 0 (linSysFENode 2) 0
  else linSysFENode 3 + (t - 9 / 2) • linSysDynamics 0 (linSysFENode 3) 0

/-- Definitional unfolding of `linSysFETraj`. -/
lemma linSysFETraj_def (t : ℝ) :
    linSysFETraj t =
      if t ≤ 3 / 2 then linSysFENode 0 + (t - 0) • linSysDynamics 0 (linSysFENode 0) 0
      else if t ≤ 3 then linSysFENode 1 + (t - 3 / 2) • linSysDynamics 0 (linSysFENode 1) 0
      else if t ≤ 9 / 2 then linSysFENode 2 + (t - 3) • linSysDynamics 0 (linSysFENode 2) 0
      else linSysFENode 3 + (t - 9 / 2) • linSysDynamics 0 (linSysFENode 3) 0 := rfl

/-- Pointwise coordinate evaluation of `linSysFETraj`. -/
@[simp, grind =] lemma linSysFETraj_apply (t : ℝ) (i : Fin 2) :
    linSysFETraj t i =
      (if t ≤ 3 / 2 then linSysFENode 0 + (t - 0) • linSysDynamics 0 (linSysFENode 0) 0
      else if t ≤ 3 then linSysFENode 1 + (t - 3 / 2) • linSysDynamics 0 (linSysFENode 1) 0
      else if t ≤ 9 / 2 then linSysFENode 2 + (t - 3) • linSysDynamics 0 (linSysFENode 2) 0
      else linSysFENode 3 + (t - 9 / 2) • linSysDynamics 0 (linSysFENode 3) 0) i := rfl

private lemma linSysFETraj_eq_on_seg (k : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (linSysMesh.leftNode k) (linSysMesh.rightNode k)) :
    linSysFETraj t =
      linSysFENode k + (t - linSysMesh.leftNode k) • linSysDynamics 0 (linSysFENode k) 0 := by
  rw [linSysMesh_leftNode, linSysMesh_rightNode] at ht
  rw [linSysMesh_leftNode, linSysFETraj_def]
  fin_cases k
  · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, mem_Icc] at ht ⊢
    simp [ht.2]
  · simp only [Nat.cast_one, one_mul, mem_Icc] at ht ⊢
    split_ifs with h1 h2 h3
    · have hteq : t = 3 / 2 := by linarith [ht.1]
      rw [hteq]; simp [linSysFENode_succ]
    · rfl
    · exfalso; linarith [ht.2]
    · exfalso; linarith [ht.2]
  · simp only [Nat.cast_ofNat, mem_Icc] at ht ⊢
    have hmul : (2 : ℝ) * (3 / 2) = 3 := by norm_num
    rw [hmul] at ht ⊢
    split_ifs with h1 h2 h3
    · exfalso; linarith [ht.1]
    · have hteq : t = 3 := by linarith [ht.1]
      rw [hteq, show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num]; simp [linSysFENode_succ]
    · rfl
    · exfalso; linarith [ht.2]
  · simp only [Nat.cast_ofNat, mem_Icc] at ht ⊢
    have hmul : (3 : ℝ) * (3 / 2) = 9 / 2 := by norm_num
    rw [hmul] at ht ⊢
    split_ifs with h1 h2 h3
    · exfalso; linarith [ht.1]
    · exfalso; linarith [ht.1]
    · have hteq : t = 9 / 2 := by linarith [ht.1]
      rw [hteq, show (9 / 2 : ℝ) - 3 = 3 / 2 by norm_num]; simp [linSysFENode_succ]
    · rfl

/-- `linSysFETraj` is a degree-1 piecewise polynomial trajectory on `linSysMesh`. -/
theorem linSysFETraj_isPiecewisePoly : IsPiecewisePolyOnMesh linSysMesh 1 linSysFETraj := by
  intro k i
  refine ⟨Polynomial.C (linSysDynamics 0 (linSysFENode k) 0 i) * Polynomial.X +
      Polynomial.C (linSysFENode k i -
        linSysMesh.leftNode k * linSysDynamics 0 (linSysFENode k) 0 i),
    Polynomial.natDegree_linear_le, fun t ht ↦ ?_⟩
  rw [linSysFETraj_eq_on_seg k ht]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma linSysFETraj_hasDerivAt_open (k : Fin 4) {t : ℝ}
    (ht : t ∈ Ioo (linSysMesh.leftNode k) (linSysMesh.rightNode k)) (i : Fin 2) :
    HasDerivAt (fun s ↦ linSysFETraj s i) (linSysDynamics 0 (linSysFENode k) 0 i) t := by
  have hev : (fun s ↦ linSysFETraj s i) =ᶠ[nhds t]
      fun s ↦ linSysFENode k i + (s - linSysMesh.leftNode k) *
        linSysDynamics 0 (linSysFENode k) 0 i := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [linSysFETraj_eq_on_seg k (Ioo_subset_Icc_self hs)]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd : HasDerivAt (fun s ↦ linSysFENode k i + (s - linSysMesh.leftNode k) *
      linSysDynamics 0 (linSysFENode k) 0 i) (linSysDynamics 0 (linSysFENode k) 0 i) t := by
    simpa using ((hasDerivAt_id t).sub_const (linSysMesh.leftNode k)).mul_const
      (linSysDynamics 0 (linSysFENode k) 0 i) |>.const_add (linSysFENode k i)
  exact hd.congr_of_eventuallyEq hev

/-- `linSysFETraj` satisfies two-sided collocation `IsCollocatedOn` at the initial node `0`
(at interior knots `3 / 2`, `3`, `9 / 2`, the piecewise-linear slope jumps so two-sided `deriv`
vanishes while right-hand collocation holds on every segment; see
`linSysFETraj_rightCollocated`). -/
theorem linSysFETraj_isCollocated :
    IsCollocatedOn linSysMesh (fun k ↦ if k = 0 then {linSysMesh.leftNode 0} else ∅)
      linSysDynamics linSysFETraj (fun _ ↦ 0) := by
  refine ⟨fun k t ht ↦ ?_, fun k t ht i ↦ ?_⟩
  · fin_cases k
    · change t ∈ ({linSysMesh.leftNode 0} : Finset ℝ) at ht
      rw [Finset.mem_singleton] at ht; subst ht; exact ⟨le_rfl, linSysMesh.leftNode_le_rightNode 0⟩
    all_goals simp at ht
  · fin_cases k
    · change t ∈ ({linSysMesh.leftNode 0} : Finset ℝ) at ht
      rw [Finset.mem_singleton] at ht; subst ht
      have h0 : linSysMesh.leftNode (0 : Fin 4) = 0 := linSysMesh.left_eq
      have hev : (fun s ↦ linSysFETraj s i) =ᶠ[nhds (0 : ℝ)]
          fun s ↦ linSysFENode 0 i + (s - 0) * linSysDynamics 0 (linSysFENode 0) 0 i := by
        filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)] with s hs
        simp [hs.le]
      have hd : HasDerivAt (fun s ↦ linSysFENode 0 i + (s - 0) *
          linSysDynamics 0 (linSysFENode 0) 0 i) (linSysDynamics 0 (linSysFENode 0) 0 i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).sub_const (0 : ℝ)).mul_const
          (linSysDynamics 0 (linSysFENode 0) 0 i) |>.const_add (linSysFENode 0 i)
      have hseg0 :=
        linSysFETraj_eq_on_seg (0 : Fin 4) ⟨le_rfl, linSysMesh.leftNode_le_rightNode 0⟩
      rw [h0] at hseg0
      rw [h0, (hd.congr_of_eventuallyEq hev).deriv, hseg0]; simp
    all_goals simp at ht

/-- Right-hand derivative collocation of `linSysFETraj` at the left endpoint `linSysMesh.leftNode k`
of every mesh segment `k : Fin 4`. -/
theorem linSysFETraj_rightCollocated (k : Fin 4) (i : Fin 2) :
    HasDerivWithinAt (fun s ↦ linSysFETraj s i)
      (linSysDynamics (linSysMesh.leftNode k) (linSysFETraj (linSysMesh.leftNode k))
        (fun _ ↦ 0) i)
      (Ici (linSysMesh.leftNode k)) (linSysMesh.leftNode k) := by
  have hlt : linSysMesh.leftNode k < linSysMesh.rightNode k := linSysMesh.leftNode_lt_rightNode k
  have hev : (fun s ↦ linSysFETraj s i) =ᶠ[nhdsWithin (linSysMesh.leftNode k)
      (Ici (linSysMesh.leftNode k))]
      fun s ↦ linSysFENode k i + (s - linSysMesh.leftNode k) *
        linSysDynamics 0 (linSysFENode k) 0 i := by
    filter_upwards [Ico_mem_nhdsGE hlt] with s hs
    rw [linSysFETraj_eq_on_seg k (Ico_subset_Icc_self hs)]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd : HasDerivWithinAt (fun s ↦ linSysFENode k i + (s - linSysMesh.leftNode k) *
      linSysDynamics 0 (linSysFENode k) 0 i) (linSysDynamics 0 (linSysFENode k) 0 i)
      (Ici (linSysMesh.leftNode k)) (linSysMesh.leftNode k) := by
    simpa using (((hasDerivAt_id (linSysMesh.leftNode k)).sub_const
      (linSysMesh.leftNode k)).mul_const (linSysDynamics 0 (linSysFENode k) 0 i) |>.const_add
      (linSysFENode k i)).hasDerivWithinAt
  have heq_pt : linSysFETraj (linSysMesh.leftNode k) i =
      linSysFENode k i + (linSysMesh.leftNode k - linSysMesh.leftNode k) *
        linSysDynamics 0 (linSysFENode k) 0 i := by
    rw [linSysFETraj_eq_on_seg k ⟨le_rfl, hlt.le⟩]; simp [Pi.add_apply]
  rw [linSysFETraj_eq_on_seg k ⟨le_rfl, hlt.le⟩]; simpa using hd.congr_of_eventuallyEq hev heq_pt

/-- At interior mesh knots `k = 1, 2, 3`, `linSysFETraj · 1` has distinct left and right slopes,
so it is not two-sided differentiable there. -/
theorem linSysFETraj_not_differentiableAt_interior (k : Fin 4) (hk : k ≠ 0) :
    ¬ DifferentiableAt ℝ (fun s ↦ linSysFETraj s 1) (linSysMesh.leftNode k) := by
  intro hdiff
  obtain ⟨kprev, hkprev⟩ : ∃ kprev : Fin 4, linSysMesh.rightNode kprev = linSysMesh.leftNode k := by
    fin_cases k
    · exact False.elim (hk rfl)
    · exact ⟨0, by rw [linSysMesh_rightNode, linSysMesh_leftNode]; norm_num⟩
    · exact ⟨1, by rw [linSysMesh_rightNode, linSysMesh_leftNode]; norm_num⟩
    · exact ⟨2, by rw [linSysMesh_rightNode, linSysMesh_leftNode]; norm_num⟩
  have hlt_prev := linSysMesh.leftNode_lt_rightNode kprev
  have hlt_curr := linSysMesh.leftNode_lt_rightNode k
  have hev_left : (fun s ↦ linSysFETraj s 1) =ᶠ[nhdsWithin (linSysMesh.leftNode k)
      (Iic (linSysMesh.leftNode k))]
      fun s ↦ linSysFENode kprev 1 + (s - linSysMesh.leftNode kprev) *
        linSysDynamics 0 (linSysFENode kprev) 0 1 := by
    filter_upwards [Ioc_mem_nhdsLE (hkprev ▸ hlt_prev)] with s hs
    rw [linSysFETraj_eq_on_seg kprev ⟨hs.1.le, hkprev ▸ hs.2⟩]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd_left0 : HasDerivWithinAt (fun s ↦ linSysFENode kprev 1 +
      (s - linSysMesh.leftNode kprev) * linSysDynamics 0 (linSysFENode kprev) 0 1)
      (linSysDynamics 0 (linSysFENode kprev) 0 1)
      (Iic (linSysMesh.leftNode k)) (linSysMesh.leftNode k) := by
    simpa using (((hasDerivAt_id (linSysMesh.leftNode k)).sub_const
      (linSysMesh.leftNode kprev)).mul_const (linSysDynamics 0 (linSysFENode kprev) 0 1)
      |>.const_add (linSysFENode kprev 1)).hasDerivWithinAt
  have heq_left : linSysFETraj (linSysMesh.leftNode k) 1 =
      linSysFENode kprev 1 + (linSysMesh.leftNode k - linSysMesh.leftNode kprev) *
        linSysDynamics 0 (linSysFENode kprev) 0 1 := by
    rw [← hkprev, linSysFETraj_eq_on_seg kprev ⟨hlt_prev.le, le_rfl⟩]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd_left := hd_left0.congr_of_eventuallyEq hev_left heq_left
  have hd_right0 := linSysFETraj_rightCollocated k 1
  rw [linSysFETraj_eq_on_seg k ⟨le_rfl, hlt_curr.le⟩] at hd_right0
  have hd_right : HasDerivWithinAt (fun s ↦ linSysFETraj s 1)
      (linSysDynamics 0 (linSysFENode k) 0 1)
      (Ici (linSysMesh.leftNode k)) (linSysMesh.leftNode k) := by simpa using hd_right0
  have hslope_eq : linSysDynamics 0 (linSysFENode kprev) 0 1 =
      linSysDynamics 0 (linSysFENode k) 0 1 :=
    (hd_left.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)) |>.trans
      ((hd_right.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
        (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))).symm
  fin_cases k <;> fin_cases kprev <;> simp at hkprev hslope_eq <;>
    norm_num [linSysFENode_one, linSysFENode_two, linSysFENode_three] at hslope_eq

/-- Componentwise absolute quadrature error bound
`AbsErrorBounded linSysMesh linSysDynamics linSysFETraj (fun _ ↦ 0) ![801 / 320, 45 / 16]`
for the Forward Euler discretization on `linSysMesh`. -/
theorem linSysFETraj_absErrorBounded :
    AbsErrorBounded linSysMesh linSysDynamics linSysFETraj (fun _ ↦ 0) ![801 / 320, 45 / 16] := by
  intro k i; rw [quadratureError_apply]
  have hle : linSysMesh.leftNode k ≤ linSysMesh.rightNode k := linSysMesh.leftNode_le_rightNode k
  have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc (linSysMesh.leftNode k) (linSysMesh.rightNode k) →
      |absLocalError linSysDynamics linSysFETraj (fun _ ↦ 0) τ i| =
        |linSysDynamics 0 (linSysDynamics 0 (linSysFENode k) 0) 0 i| *
          (τ - linSysMesh.leftNode k) := by
    rw [uIoc_of_le hle]
    have hae_eq : (Ioo (linSysMesh.leftNode k) (linSysMesh.rightNode k) : Set ℝ) =ᵐ[volume]
        Ioc (linSysMesh.leftNode k) (linSysMesh.rightNode k) := Ioo_ae_eq_Ioc
    filter_upwards [hae_eq] with τ hτ_eq hτ_ioc
    have hτ : τ ∈ Ioo (linSysMesh.leftNode k) (linSysMesh.rightNode k) := by
      rwa [show (τ ∈ Ioo (linSysMesh.leftNode k) (linSysMesh.rightNode k)) =
        (τ ∈ Ioc (linSysMesh.leftNode k) (linSysMesh.rightNode k)) from propext hτ_eq]
    rw [absLocalError_apply, (linSysFETraj_hasDerivAt_open k hτ i).deriv,
      linSysFETraj_eq_on_seg k (Ioo_subset_Icc_self hτ)]
    have hdiff : linSysDynamics 0 (linSysFENode k) 0 i -
        linSysDynamics τ (linSysFENode k + (τ - linSysMesh.leftNode k) •
          linSysDynamics 0 (linSysFENode k) 0) 0 i =
        -linSysDynamics 0 (linSysDynamics 0 (linSysFENode k) 0) 0 i *
          (τ - linSysMesh.leftNode k) := by
      fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hτ.1)]
  rw [intervalIntegral.integral_congr_ae hae]
  set C : ℝ := |linSysDynamics 0 (linSysDynamics 0 (linSysFENode k) 0) 0 i|
  have hint : ∫ τ in linSysMesh.leftNode k..linSysMesh.rightNode k,
      C * (τ - linSysMesh.leftNode k) =
      C * (linSysMesh.rightNode k - linSysMesh.leftNode k) ^ 2 / 2 := by
    have hd : ∀ τ ∈ uIcc (linSysMesh.leftNode k) (linSysMesh.rightNode k),
        HasDerivAt (fun s : ℝ ↦ C * (s - linSysMesh.leftNode k) ^ 2 / 2)
          (C * (τ - linSysMesh.leftNode k)) τ := fun τ _ ↦
      (((((hasDerivAt_id τ).sub_const (linSysMesh.leftNode k)).pow 2).const_mul C).div_const
        2).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]; ring
  rw [hint, ← Mesh.segLen_apply, linSysMesh_segLen]
  fin_cases k <;> fin_cases i <;> dsimp only [C] <;>
    norm_num [linSysFENode_one, linSysFENode_two, linSysFENode_three]

end LinearAutonomousExample

/-! ### 2. Box-clamped nodal constraint tightening helper -/

section BoxTighteningHelper

private def clampCoord (R x : ℝ) : ℝ := max (-R) (min R x)

private def projBox {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ clampCoord R (x i)

private lemma abs_clampCoord_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampCoord R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampCoord_eq_self (R : ℝ) {x : ℝ} (hx : |x| ≤ R) : clampCoord R x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx; rw [clampCoord, min_eq_right h2, max_eq_right h1]

private lemma abs_clampCoord_sub_le (R x y : ℝ) : |clampCoord R x - clampCoord R y| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, |min R a - min R b| ≤ |a - b| := fun a b ↦ by
    rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self _)
    · rw [min_eq_right ha, min_eq_left hb]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
    · simp [min_eq_right ha, min_eq_right hb]
  have hmax : ∀ a b : ℝ, |max (-R) a - max (-R) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total (-R) a with ha | ha <;> rcases le_total (-R) b with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self _)
    · rw [max_eq_left ha, max_eq_right hb]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
    · simp [max_eq_left ha, max_eq_left hb]
  exact (hmax (min R x) (min R y)).trans (hmin x y)

/-- Box-localized version of `meshNodes_tightened_implies_actualState`, applying
`meshNodes_tightened_implies_actualState` via coordinatewise box projection when `f` is locally
Lipschitz and bounded on `[-Rx, Rx]^n × [-Ru, Ru]^m`. -/
theorem meshNodes_tightened_implies_actualState_box {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (hK : 0 < K) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)} {xiHat : Fin n → ℝ}
    {Rx Ru Lx Lf thetaHat vHat Δ : ℝ} (hRx : 0 ≤ Rx) (hRu : 0 ≤ Ru)
    (hLx : 0 ≤ Lx) (hv : 0 ≤ vHat)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv_sig : IsBoundedSignal p vHat v t₀ t_f) (habs : AbsErrorBounded mesh f xTilde u xiHat)
    (hx_box : ∀ t ∈ Icc t₀ t_f, ∀ i, |x t i| ≤ Rx)
    (hxT_box : ∀ t ∈ Icc t₀ t_f, ∀ i, |xTilde t i| ≤ Rx)
    (hu_box : ∀ t ∈ Icc t₀ t_f, ∀ j, |u t j| ≤ Ru)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂ u_val,
      (∀ i, |x₁ i| ≤ Rx) → (∀ i, |x₂ i| ≤ Rx) → (∀ j, |u_val j| ≤ Ru) →
      weightedNorm p M (f τ x₁ u_val - f τ x₂ u_val) ≤ Lx * weightedNorm p M (x₁ - x₂))
    (hf_bound : ∀ τ ∈ Icc t₀ t_f, ∀ x_val u_val,
      (∀ i, |x_val i| ≤ Rx) → (∀ j, |u_val j| ≤ Ru) →
      lpVecNorm p (f τ x_val u_val) ≤ Lf)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    {X : Set (Fin n → ℝ)} (hX : ConstraintAssumption X p M thetaHat Δ) {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, weightedNorm p M xiHat + diagRootInducedNorm p M * Lf * mesh.segLen k +
      exactTighteningIncrement mesh p M xiHat Lx thetaHat vHat Δ k ≤ α k)
    (hsd : ∀ k : Fin K, weightedSignedDist p M (tightenedConstraintSet X p M
      (tighteningRadius mesh p M xiHat Lx thetaHat vHat Δ (mesh.leftNode k - t₀)))
      (xTilde (mesh.leftNode k)) ≤ -α k)
    (hΔ : ∀ t ∈ Icc t₀ t_f, weightedNorm p M (measuredPredictionError xTilde x θ t) ≤ Δ) :
    ∀ t ∈ Icc t₀ t_f, x t ∈ X := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  let fBox : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) :=
    fun τ x_val u_val ↦ f τ (projBox Rx x_val) (projBox Ru u_val)
  have hx_eq : ∀ t ∈ Icc t₀ t_f, fBox t (x t) (u t) = f t (x t) (u t) := fun t ht ↦ by
    dsimp only [fBox]
    rw [show projBox Rx (x t) = x t from funext fun i ↦ clampCoord_eq_self Rx (hx_box t ht i),
      show projBox Ru (u t) = u t from funext fun j ↦ clampCoord_eq_self Ru (hu_box t ht j)]
  have hxT_eq : ∀ t ∈ Icc t₀ t_f, fBox t (xTilde t) (u t) = f t (xTilde t) (u t) := fun t ht ↦ by
    dsimp only [fBox]
    rw [show projBox Rx (xTilde t) = xTilde t from
        funext fun i ↦ clampCoord_eq_self Rx (hxT_box t ht i),
      show projBox Ru (u t) = u t from funext fun j ↦ clampCoord_eq_self Ru (hu_box t ht j)]
  refine meshNodes_tightened_implies_actualState (f := fBox) (u := u) (nodes := nodes)
    mesh hK hp hM hLx hv ⟨hx.1, fun t ht i ↦ ?_, hx.2.2⟩ hxT hx₀ hθ hv_sig (fun k i ↦ ?_)
    (fun τ hτ x₁ x₂ ↦ ?_) (fun τ hτ x_val u_val ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) hX hα hsd hΔ
  · rw [hx_eq t (Ioo_subset_Icc_self ht.1)]; exact hx.2.1 t ht i
  · rw [quadratureError_apply]
    have hcongr : EqOn (fun τ ↦ |absLocalError fBox xTilde u τ i|)
        (fun τ ↦ |absLocalError f xTilde u τ i|) (uIcc (mesh.leftNode k) (mesh.rightNode k)) := by
      intro τ hτ; rw [uIcc_of_le (mesh.leftNode_le_rightNode k)] at hτ; dsimp only
      rw [absLocalError_apply, absLocalError_apply, hxT_eq τ (mesh.Icc_seg_subset_Icc k hτ)]
    rw [intervalIntegral.integral_congr hcongr, ← quadratureError_apply]; exact habs k i
  · refine (hf_lip τ hτ (projBox Rx x₁) (projBox Rx x₂) (projBox Ru (u τ))
      (fun i ↦ abs_clampCoord_le hRx (x₁ i)) (fun i ↦ abs_clampCoord_le hRx (x₂ i))
      (fun j ↦ abs_clampCoord_le hRu (u τ j))).trans
      (mul_le_mul_of_nonneg_left (weightedNorm_mono_abs hp_pos.le hM_nonneg fun i ↦
        abs_clampCoord_sub_le Rx (x₁ i) (x₂ i)) hLx)
  · exact hf_bound τ hτ (projBox Rx x_val) (projBox Ru u_val)
      (fun i ↦ abs_clampCoord_le hRx (x_val i)) (fun j ↦ abs_clampCoord_le hRu (u_val j))
  · exact (hfxT_int i).congr fun τ hτ ↦ by
      rw [uIoc_of_le mesh.left_le_right] at hτ; rw [hxT_eq τ (Ioc_subset_Icc_self hτ)]
  · exact (hfx_int i).congr fun τ hτ ↦ by
      rw [uIoc_of_le mesh.left_le_right] at hτ; rw [hx_eq τ (Ioc_subset_Icc_self hτ)]

end BoxTighteningHelper

/-! ### 3. Joint Section VI linear autonomous example and ETC/STC witnesses -/

section LinearExampleWitness

private lemma weightedInfDist_nonneg_local {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · refine le_csInf (hS.image _) ?_; rintro r ⟨y, _, rfl⟩; exact weightedNorm_nonneg p hM _

private lemma weightedInfDist_le_of_mem_local {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {S : Set (Fin n → ℝ)} {x y : Fin n → ℝ} (hy : y ∈ S) :
    sInf ((fun z ↦ weightedNorm p M (x - z)) '' S) ≤ weightedNorm p M (x - y) :=
  csInf_le ⟨0, by rintro r ⟨z, _, rfl⟩; exact weightedNorm_nonneg p hM _⟩ ⟨y, hy, rfl⟩

private lemma weightedInfDist_zero_of_mem_local {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ S) :
    sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) = 0 :=
  le_antisymm ((weightedInfDist_le_of_mem_local p hM hx).trans_eq (by simp [hp]))
    (weightedInfDist_nonneg_local p hM S x)

private lemma weightedNorm_one_fin2_ones (x : Fin 2 → ℝ) :
    weightedNorm 1 (![1, 1] : Fin 2 → ℝ) x = |x 0| + |x 1| := by
  rw [weightedNorm_def, weightedLpNorm_def, Fin.sum_univ_two]; simp

private lemma diagRootInducedNorm_one_fin2_ones :
    diagRootInducedNorm 1 (![1, 1] : Fin 2 → ℝ) = 1 := by
  rw [diagRootInducedNorm_def]; let w : Fin 2 → ℝ := ![1, 1]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp) ?_
  have hle := Finset.le_sup' (fun i : Fin 2 ↦ (w i) ^ (1 / (1 : ℝ))) (Finset.mem_univ (0 : Fin 2))
  simp [w] at hle ⊢

private lemma tightenedConstraintSet_slab2_coord0 (a b r : ℝ) (hr : 0 ≤ r) :
    tightenedConstraintSet {z : Fin 2 → ℝ | z 0 ∈ Icc a b} 1 ![1, 1] r =
      {z : Fin 2 → ℝ | z 0 ∈ Icc (a + r) (b - r)} := by
  ext z; simp only [mem_tightenedConstraintSet, mem_weightedZeroBall, weightedNorm_one_fin2_ones,
    mem_ofPred_eq, mem_Icc, Pi.add_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ q hq ↦ ⟨?_, ?_⟩⟩
  · have hneg := h ![-r, 0] (by simp [abs_of_nonneg hr])
    simp only [Matrix.cons_val_zero] at hneg; linarith
  · have hpos := h ![r, 0] (by simp [abs_of_nonneg hr])
    simp only [Matrix.cons_val_zero] at hpos; linarith
  · linarith [(abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg (q 1))) hq)).1]
  · linarith [(abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg (q 1))) hq)).2]

private lemma weightedSignedDist_slab2_coord0_le (a b x₀ x₁ m : ℝ) (hm : 0 ≤ m)
    (h1 : a + m ≤ x₀) (h2 : x₀ ≤ b - m) :
    weightedSignedDist 1 ![1, 1] {z : Fin 2 → ℝ | z 0 ∈ Icc a b} ![x₀, x₁] ≤ -m := by
  have hmem : (![x₀, x₁] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | z 0 ∈ Icc a b} := by
    simp only [mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩
  have hinf1 : sInf ((fun y ↦ weightedNorm 1 (![1, 1] : Fin 2 → ℝ) (![x₀, x₁] - y)) ''
      {z : Fin 2 → ℝ | z 0 ∈ Icc a b}) = 0 :=
    weightedInfDist_zero_of_mem_local zero_lt_one (fun _ ↦ zero_le_one) hmem
  have hcompl : ({z : Fin 2 → ℝ | z 0 ∈ Icc a b} : Set (Fin 2 → ℝ))ᶜ.Nonempty :=
    ⟨![b + 1, 0], by simp⟩
  have hinf2 : m ≤ sInf ((fun y ↦ weightedNorm 1 (![1, 1] : Fin 2 → ℝ) (![x₀, x₁] - y)) ''
      ({z : Fin 2 → ℝ | z 0 ∈ Icc a b} : Set (Fin 2 → ℝ))ᶜ) := by
    refine le_csInf (hcompl.image _) ?_; rintro _ ⟨y, hy, rfl⟩
    dsimp only; rw [weightedNorm_one_fin2_ones]; dsimp
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and, not_le] at hy
    rcases lt_or_ge (y 0) a with hlt | hge
    · have habs : |x₀ - y 0| = x₀ - y 0 := abs_of_pos (by linarith)
      linarith [abs_nonneg (x₁ - y 1)]
    · have hgt := hy hge
      have habs : |x₀ - y 0| = -(x₀ - y 0) := abs_of_neg (by linarith)
      linarith [abs_nonneg (x₁ - y 1)]
  rw [weightedSignedDist_def, hinf1, zero_sub]; linarith

private lemma linSys_exactSol_range {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 6) :
    linSysExactSol t 0 ∈ Icc (10 : ℝ) 58 ∧ linSysExactSol t 1 ∈ Icc (0 : ℝ) 10 := by
  have hexp1_lo : 1 ≤ Real.exp (t / 20) := Real.one_le_exp (by linarith [ht.1])
  have hexp1_hi : Real.exp (t / 20) ≤ 2 := by
    have hneg : 7 / 10 ≤ Real.exp (-(t / 20)) := by
      linarith [Real.add_one_le_exp (-(t / 20)), ht.2]
    have hprod : Real.exp (t / 20) * Real.exp (-(t / 20)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (t / 20)]
  have hexp2_lo : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hexp2_hi : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  simp only [linSysExactSol_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma linSys_FETraj_range {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 6) :
    linSysFETraj t 0 ∈ Icc (10 : ℝ) 26 ∧ linSysFETraj t 1 ∈ Icc (0 : ℝ) 10 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, t ∈ Icc (linSysMesh.leftNode k) (linSysMesh.rightNode k) := by
    rcases le_or_gt t (3 / 2) with h0 | h0
    · refine ⟨0, ?_⟩
      rw [linSysMesh_leftNode, linSysMesh_rightNode, mem_Icc]
      exact ⟨by norm_num; linarith [ht.1], by norm_num; linarith⟩
    · rcases le_or_gt t 3 with h1 | h1
      · refine ⟨1, ?_⟩
        rw [linSysMesh_leftNode, linSysMesh_rightNode, mem_Icc]
        exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      · rcases le_or_gt t (9 / 2) with h2 | h2
        · refine ⟨2, ?_⟩
          rw [linSysMesh_leftNode, linSysMesh_rightNode, mem_Icc]
          exact ⟨by norm_num; linarith, by norm_num; linarith⟩
        · refine ⟨3, ?_⟩
          rw [linSysMesh_leftNode, linSysMesh_rightNode, mem_Icc]
          exact ⟨by norm_num; linarith, by norm_num; linarith [ht.2]⟩
  rw [linSysFETraj_eq_on_seg k hk]
  fin_cases k <;>
    simp only [linSysMesh_leftNode, linSysMesh_rightNode, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, linSysFENode_zero, linSysFENode_one, linSysFENode_two, linSysFENode_three,
      linSysX0, linSysDynamics_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mem_Icc] at hk ⊢ <;>
    exact ⟨⟨by linarith [hk.1, hk.2], by linarith [hk.1, hk.2]⟩,
      ⟨by linarith [hk.1, hk.2], by linarith [hk.1, hk.2]⟩⟩

private lemma linSys_f_integrable (x : ℝ → Fin 2 → ℝ) (hx : ContinuousOn x (Icc 0 6)) (i : Fin 2) :
    IntervalIntegrable (fun τ ↦ linSysDynamics τ (x τ) (fun _ ↦ 0) i) volume 0 6 := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_; fin_cases i
  · simp only [linSysDynamics_apply]
    exact (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hx)).add
      (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hx))
  · simp only [linSysDynamics_apply]
    exact continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hx)

private lemma linSys_exactSol_mem_slab :
    ConstraintAssumption {x : Fin 2 → ℝ | x 0 ∈ Icc (-300 : ℝ) 300} 1 ![1, 1] 0 64 ∧
    (∀ t ∈ Icc (0 : ℝ) 6, linSysExactSol t ∈ {x : Fin 2 → ℝ | x 0 ∈ Icc (-300 : ℝ) 300}) := by
  have hM_pos : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hM_nonneg : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i := fun i ↦ (hM_pos i).le
  have hX_conv : Convex ℝ {x : Fin 2 → ℝ | x 0 ∈ Icc (-300 : ℝ) 300} := by
    rw [convex_iff_add_mem]; intro x hx y hy u v hu hv huv
    simp only [mem_ofPred_eq, mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have ha : u * (-300 : ℝ) + v * (-300 : ℝ) = -300 := by linear_combination (-300 : ℝ) * huv
    have hb : u * (300 : ℝ) + v * (300 : ℝ) = 300 := by linear_combination (300 : ℝ) * huv
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 hu, mul_le_mul_of_nonneg_left hy.1 hv],
      by linarith [mul_le_mul_of_nonneg_left hx.2 hu, mul_le_mul_of_nonneg_left hy.2 hv]⟩
  have hX_ass : ConstraintAssumption {x : Fin 2 → ℝ | x 0 ∈ Icc (-300 : ℝ) 300} 1 ![1, 1] 0 64 := by
    refine ⟨isClosed_Icc.preimage (continuous_apply 0), hX_conv, ![0, 0], ?_⟩
    rw [diagRootInducedNorm_one_fin2_ones, mul_zero, add_zero,
      tightenedConstraintSet_slab2_coord0 (-300) 300 64 (by norm_num)]; simp; norm_num
  refine ⟨hX_ass, meshNodes_tightened_implies_actualState_box linSysMesh (by omega) le_rfl hM_pos
    (deg := 1) (nodes := ∅) (f := linSysDynamics) (x := linSysExactSol) (xTilde := linSysFETraj)
    (θ := fun _ ↦ 0) (u := fun _ ↦ 0) (v := linSysDisturbance) (xiHat := ![801 / 320, 45 / 16])
    (Rx := 60) (Ru := 0) (Lx := 1) (Lf := 63) (thetaHat := 0) (vHat := 1 / 50) (Δ := 64)
    (α := fun _ ↦ 165) (by norm_num) le_rfl zero_le_one (by norm_num)
    linSysExactSol_isPlantTrajectory linSysFETraj_isPiecewisePoly
    (by ext i; fin_cases i <;> norm_num [measuredState_apply, linSysFENode])
    (fun _ _ ↦ by rw [lpVecNorm_zero zero_lt_one]) linSysDisturbance_isBoundedSignal
    linSysFETraj_absErrorBounded
    (fun t ht i ↦ by
      obtain ⟨h0, h1⟩ := linSys_exactSol_range ht
      fin_cases i
      · change |linSysExactSol t 0| ≤ 60; exact abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · change |linSysExactSol t 1| ≤ 60; exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    (fun t ht i ↦ by
      obtain ⟨h0, h1⟩ := linSys_FETraj_range ht
      fin_cases i
      · change |linSysFETraj t 0| ≤ 60; exact abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · change |linSysFETraj t 1| ≤ 60; exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    (fun _ _ j ↦ by fin_cases j; simp)
    (fun τ hτ x₁ x₂ _ _ _ _ ↦ by
      rw [weightedNorm_one_fin2_ones, weightedNorm_one_fin2_ones]
      simpa [lpVecNorm_one_fin2] using linSysDynamics_isStateLipschitz τ hτ x₁ x₂ 0)
    (fun τ _ x_val u_val hx_val _ ↦ by
      rw [lpVecNorm_one_fin2]
      simp only [linSysDynamics_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : |1 / 20 * x_val 0 + 1 / 2 * x_val 1| ≤
          1 / 20 * |x_val 0| + 1 / 2 * |x_val 1| :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos (by norm_num)])
          (by rw [abs_mul, abs_of_pos (by norm_num)]))
      have h1 : |-(1 / 2) * x_val 1| = 1 / 2 * |x_val 1| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
      linarith [hx_val 0, hx_val 1])
    (linSys_f_integrable linSysFETraj linSysFETraj_isPiecewisePoly.continuousOn)
    (linSys_f_integrable linSysExactSol linSysExactSol_isPlantTrajectory.1) hX_ass
    (fun k ↦ by
      rw [exactTighteningIncrement_apply]
      have h1 := tighteningRadius_le_cap linSysMesh 1 ![1, 1] ![801 / 320, 45 / 16]
        1 0 (1 / 50) 64 (linSysMesh.rightNode k - 0)
      have h2 := tighteningRadius_nonneg linSysMesh 1 hM_nonneg ![801 / 320, 45 / 16]
        (Lx := 1) (thetaHat := 0) (vHat := 1 / 50) (Δ := 64)
        le_rfl (by norm_num) (by norm_num) (sub_nonneg.mpr (linSysMesh.left_le_leftNode k))
      rw [diagRootInducedNorm_one_fin2_ones, mul_zero, add_zero] at h1
      have hW_eq : weightedNorm 1 (![1, 1] : Fin 2 → ℝ) ![801 / 320, 45 / 16] = 1701 / 320 := by
        rw [weightedNorm_one_fin2_ones]; norm_num
      rw [hW_eq, diagRootInducedNorm_one_fin2_ones, linSysMesh_segLen]
      generalize tighteningRadius linSysMesh 1 ![1, 1] ![801 / 320, 45 / 16]
        1 0 (1 / 50) 64 (linSysMesh.rightNode k - 0) = rR at h1 ⊢
      generalize tighteningRadius linSysMesh 1 ![1, 1] ![801 / 320, 45 / 16]
        1 0 (1 / 50) 64 (linSysMesh.leftNode k - 0) = rL at h2 ⊢
      linarith)
    (fun k ↦ by
      have hr_nonneg : 0 ≤ tighteningRadius linSysMesh 1 ![1, 1] ![801 / 320, 45 / 16]
          1 0 (1 / 50) 64 (linSysMesh.leftNode k - 0) :=
        tighteningRadius_nonneg linSysMesh 1 hM_nonneg ![801 / 320, 45 / 16]
          (Lx := 1) (thetaHat := 0) (vHat := 1 / 50) (Δ := 64)
          le_rfl (by norm_num) (by norm_num) (sub_nonneg.mpr (linSysMesh.left_le_leftNode k))
      have hr_le : tighteningRadius linSysMesh 1 ![1, 1] ![801 / 320, 45 / 16] 1 0 (1 / 50) 64
          (linSysMesh.leftNode k - 0) ≤ 64 := by
        have hcap := tighteningRadius_le_cap linSysMesh 1 ![1, 1] ![801 / 320, 45 / 16] 1 0 (1 / 50)
          64 (linSysMesh.leftNode k - 0)
        rwa [diagRootInducedNorm_one_fin2_ones, mul_zero, add_zero] at hcap
      generalize tighteningRadius linSysMesh 1 ![1, 1] ![801 / 320, 45 / 16] 1 0 (1 / 50) 64
        (linSysMesh.leftNode k - 0) = r_k at hr_nonneg hr_le ⊢
      rw [tightenedConstraintSet_slab2_coord0 (-300) 300 r_k hr_nonneg]
      have hk_mem := linSysMesh.nodes_mem_Icc k.castSucc
      rw [← Mesh.leftNode_apply] at hk_mem
      obtain ⟨⟨hlo, hhi⟩, _⟩ := linSys_FETraj_range hk_mem
      have heq_vec : linSysFETraj (linSysMesh.leftNode k) =
          ![linSysFETraj (linSysMesh.leftNode k) 0, linSysFETraj (linSysMesh.leftNode k) 1] := by
        ext i; fin_cases i <;> rfl
      rw [heq_vec]
      exact weightedSignedDist_slab2_coord0_le (-300 + r_k) (300 - r_k)
        (linSysFETraj (linSysMesh.leftNode k) 0) (linSysFETraj (linSysMesh.leftNode k) 1) 165
        (by norm_num) (by linarith) (by linarith))
    (fun t ht ↦ by
      rw [weightedNorm_one_fin2_ones]
      simp only [measuredPredictionError_apply, measuredState_apply, add_zero, Pi.sub_apply]
      obtain ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩⟩ := linSys_exactSol_range ht
      obtain ⟨⟨ht0_lo, ht0_hi⟩, ⟨ht1_lo, ht1_hi⟩⟩ := linSys_FETraj_range ht
      have ha0 : |linSysFETraj t 0 - linSysExactSol t 0| ≤ 48 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have ha1 : |linSysFETraj t 1 - linSysExactSol t 1| ≤ 10 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith)⟩

/-- Joint non-vacuity witness for Section VI (`sec:LinearExample`, `eq:LinSys`, `eq:LinSysPar`),
tying `linSysExactSol`, `linSysFETraj`, `linSysMesh`, `IsMeshQuasiUniform linSysMesh 1 (3 / 2)`,
`minIUTAbs_pos`, and `meshNodes_tightened_implies_actualState` on the 2-state LTI system. -/
theorem witness_section6_linearExample :
    let M : Fin 2 → ℝ := ![1, 1]
    let etaHat : Fin 2 → ℝ := ![801 / 320, 45 / 16]
    let Δ : ℝ := 64
    let X : Set (Fin 2 → ℝ) := {x | x 0 ∈ Icc (-300 : ℝ) 300}
    IsMeshQuasiUniform linSysMesh 1 (3 / 2) ∧
    linSysExactSol 0 = linSysX0 ∧
    IsPlantTrajectory linSysDynamics linSysExactSol (fun _ ↦ 0) linSysDisturbance 0 6 ∅ ∧
    IsPiecewisePolyOnMesh linSysMesh 1 linSysFETraj ∧
    IsCollocatedOn linSysMesh (fun k ↦ if k = 0 then {linSysMesh.leftNode 0} else ∅)
      linSysDynamics linSysFETraj (fun _ ↦ 0) ∧
    AbsErrorBounded linSysMesh linSysDynamics linSysFETraj (fun _ ↦ 0) etaHat ∧
    IsStateLipschitz 1 1 linSysDynamics 0 6 ∧
    IsBoundedSignal 1 (1 / 50) linSysDisturbance 0 6 ∧
    0 < minIUTAbs 1 M etaHat 1 (3 / 2) 1 0 (1 / 50) Δ ∧
    ConstraintAssumption X 1 M 0 Δ ∧
    (∀ t ∈ Icc (0 : ℝ) 6, linSysExactSol t ∈ X) := by
  intro M etaHat Δ X
  have hM_pos : ∀ i : Fin 2, 0 < M i := fun i ↦ by fin_cases i <;> norm_num [M]
  have hW_lt : weightedNorm 1 M etaHat + 2 * diagRootInducedNorm 1 M * 0 < Δ := by
    rw [weightedNorm_one_fin2_ones, diagRootInducedNorm_one_fin2_ones]; norm_num [etaHat, Δ]
  have hminIUT : 0 < minIUTAbs 1 M etaHat 1 (3 / 2) 1 0 (1 / 50) Δ :=
    minIUTAbs_pos hM_pos etaHat zero_lt_one (by norm_num) zero_le_one le_rfl (by norm_num) hW_lt
      (Or.inr (by norm_num [Δ]))
  exact ⟨linSysMesh_isQuasiUniform, linSysExactSol_zero, linSysExactSol_isPlantTrajectory,
    linSysFETraj_isPiecewisePoly, linSysFETraj_isCollocated, linSysFETraj_absErrorBounded,
    linSysDynamics_isStateLipschitz, linSysDisturbance_isBoundedSignal, hminIUT,
    linSys_exactSol_mem_slab.1, linSys_exactSol_mem_slab.2⟩

private lemma lpVecNorm_one_fin1 (z : Fin 1 → ℝ) : lpVecNorm 1 z = |z 0| := by
  rw [lpVecNorm_def, weightedLpNorm_def]; simp

private lemma decay_ode_unique {a b : ℝ} {x : ℝ → Fin 1 → ℝ}
    (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt (fun τ ↦ x τ 0) (-x s 0) s) :
    ∀ t ∈ Icc a b, x t 0 = x a 0 * Real.exp (-(t - a)) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ x s 0 * Real.exp (s - a)
  have hg_cont : ContinuousOn g (uIcc a t) := by
    rw [uIcc_of_le ht.1]
    exact ((continuous_apply 0).comp_continuousOn (hcont.mono (Icc_subset_Icc_right ht.2))).mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
  have hg_deriv : ∀ s ∈ Ioo a t, HasDerivAt g 0 s := fun s hs ↦ by
    have hd1 := hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - a)) (Real.exp (s - a)) s := by
      simpa using ((hasDerivAt_id s).sub_const a).exp
    exact (by ring : -x s 0 * Real.exp (s - a) + x s 0 * Real.exp (s - a) = 0) ▸ hd1.mul hd2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅) hg_cont
    (fun s hs ↦ by
      rw [Finset.coe_empty, sdiff_empty, min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hg_deriv s hs) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have heq : g t = g a := by linarith
  dsimp only [g] at heq
  rw [sub_self, Real.exp_zero, mul_one] at heq
  calc x t 0 = (x t 0 * Real.exp (t - a)) * Real.exp (-(t - a)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = x a 0 * Real.exp (-(t - a)) := by rw [heq]

private lemma gas_of_exp_decay {Traj : ℝ → (Fin 1 → ℝ) → (ℝ → Fin 1 → ℝ) → Prop}
    (hsol : ∀ t₀ ≥ 0, ∀ x₀ x, Traj t₀ x₀ x → ∀ t ≥ t₀, x t 0 = x₀ 0 * Real.exp (-(t - t₀))) :
    IsGloballyAsymptoticallyStable 1 Traj := by
  refine ⟨fun t₀ ht₀ ε hε ↦ ⟨ε, hε, fun x₀ hx₀ x hx t ht ↦ ?_⟩, fun t₀ ht₀ x₀ x hx ↦ ?_⟩
  · rw [lpVecNorm_one_fin1, hsol t₀ ht₀ x₀ x hx t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [lpVecNorm_one_fin1] at hx₀
    calc |x₀ 0| * Real.exp (-(t - t₀)) ≤ |x₀ 0| * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      _ < ε := by linarith
  · have hev : (fun t ↦ lpVecNorm 1 (x t)) =ᶠ[Filter.atTop]
        fun t ↦ |x₀ 0| * Real.exp (-(t - t₀)) := by
      filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
      rw [lpVecNorm_one_fin1, hsol t₀ ht₀ x₀ x hx t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [Filter.tendsto_congr' hev]
    have htend : Filter.Tendsto (fun t : ℝ ↦ -(t - t₀)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ t + -t₀) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-t₀) Filter.tendsto_id
      have h2 : (fun t : ℝ ↦ -(t - t₀)) = (fun x : ℝ ↦ -x) ∘ fun t ↦ t + -t₀ := by
        ext t; simp [sub_eq_add_neg]
      rw [h2]; exact Filter.tendsto_neg_atTop_atBot.comp h1
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp htend)

/-- Joint non-vacuity witness for Problems 1 and 2 (`ProblemETC`, `ProblemSTC`) on the 1-state
linear system `ẋ = -x + u` with open-loop stabilization `μ(x, t) = 0`. -/
theorem witness_problemETC_problemSTC :
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x u ↦ ![-x 0 + u 0]
    let μ : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ ![0]
    let F_event : (Fin 1 → ℝ) → ℝ := fun _ ↦ -1
    let F_self : (Fin 1 → ℝ) → ℝ → ℝ := fun _ τ ↦ τ - 1
    ProblemETC 1 f μ F_event ∧ ProblemSTC 1 f μ F_self := by
  intro f μ F_event F_self
  have hcont_gas : IsGloballyAsymptoticallyStable 1 (IsContinuousClosedLoopTraj f μ) := by
    refine gas_of_exp_decay fun t₀ _ x₀ x ⟨hx0, hcont, hderiv⟩ t ht ↦ ?_
    rw [← hx0]
    exact decay_ode_unique (hcont.mono Icc_subset_Ici_self)
      (fun s hs ↦ by simpa [f, μ] using hderiv s hs.1 0) t ⟨ht, le_rfl⟩
  have hetc_gas : IsGloballyAsymptoticallyStable 1 (IsSampledEtcTraj f μ F_event) := by
    refine gas_of_exp_decay fun t₀ _ x₀ x ⟨hx0, hcont, hbr⟩ t ht ↦ ?_
    rcases hbr with ⟨N, hlt, _, _, htail⟩ | ⟨hne, _⟩
    · rcases N with _ | N
      · have ht0 : etcUpdateSequence F_event x t₀ 0 = t₀ := rfl
        rw [ht0] at htail; rw [← hx0]
        exact decay_ode_unique (hcont.mono Icc_subset_Ici_self)
          (fun s hs ↦ by simpa [f, μ] using htail s hs.1 0) t ⟨ht, le_rfl⟩
      · obtain ⟨⟨t', _, _, hge⟩, _⟩ := hlt 0 (Nat.zero_lt_succ N)
        exact False.elim (by dsimp [F_event] at hge; linarith)
    · obtain ⟨⟨t', _, _, hge⟩, _⟩ := hne 0
      exact False.elim (by dsimp [F_event] at hge; linarith)
  have hstc_samp : IsGloballyAsymptoticallyStable 1 (IsSampledStcTraj f μ F_self) := by
    have hper : ∀ x_k : Fin 1 → ℝ, stcNextPeriod F_self x_k = 1 := fun x_k ↦ by
      rw [stcNextPeriod_def]
      refine le_antisymm
        (csInf_le ⟨0, fun τ hτ ↦ hτ.1⟩ ⟨zero_le_one, by simp [F_self]⟩)
        (le_csInf ⟨(1 : ℝ), zero_le_one, by simp [F_self]⟩ fun τ hτ ↦ by
          dsimp [F_self] at hτ; linarith)
    have hseq : ∀ x t₀ (k : ℕ), stcUpdateSequence F_self x t₀ k = t₀ + (k : ℝ) := by
      intro x t₀ k; induction k with
      | zero => simp
      | succ k ih =>
        simp only [stcUpdateSequence_succ, ih, hper, Nat.cast_add, Nat.cast_one]; ring
    refine gas_of_exp_decay fun t₀ _ x₀ x ⟨hx0, hcont, _, _, hseg⟩ t ht ↦ ?_
    have hind : ∀ k : ℕ, ∀ s ∈ Icc t₀ (t₀ + (k : ℝ)), x s 0 = x₀ 0 * Real.exp (-(s - t₀)) := by
      intro k; induction k with
      | zero =>
        intro s hs; rw [Nat.cast_zero, add_zero] at hs
        have heq : s = t₀ := le_antisymm hs.2 hs.1
        subst heq; simp [hx0]
      | succ k ih =>
        intro s hs
        rcases le_total s (t₀ + (k : ℝ)) with hle | hge
        · exact ih s ⟨hs.1, hle⟩
        · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hseg_sub : Icc (t₀ + (k : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ)) ⊆ Ici t₀ :=
            fun τ hτ ↦ show t₀ ≤ τ by linarith [hτ.1, hk0]
          have hdecay := decay_ode_unique
            (hcont.mono hseg_sub)
            (fun τ hτ ↦ by
              have hτ' : τ ∈ Ioo (stcUpdateSequence F_self x t₀ k)
                  (stcUpdateSequence F_self x t₀ (k + 1)) := by
                rw [hseq, hseq]; exact hτ
              simpa [f, μ] using hseg k τ hτ' 0)
            s ⟨hge, hs.2⟩
          have ihk := ih (t₀ + (k : ℝ)) ⟨by linarith, le_rfl⟩
          rw [hdecay, ihk, mul_assoc, ← Real.exp_add,
            (by ring : -(t₀ + (k : ℝ) - t₀) + -(s - (t₀ + (k : ℝ))) = -(s - t₀))]
    obtain ⟨k, hk⟩ := exists_nat_ge (t - t₀)
    exact hind k t ⟨ht, by linarith⟩
  exact ⟨⟨hcont_gas, hetc_gas⟩, ⟨hcont_gas, hstc_samp⟩⟩

end LinearExampleWitness

end Papers.arxiv_2105_13799
