module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import Papers.arxiv_2112_00413.Defs
public import PaperLib.Analysis.SpecialFunctions.SmoothFloor
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour

/-!
# Uncontrolled Trajectory, Reduced DFBBO Formulation, Smooth Floor, and RK4 Discretization

Formalization of Section 3.2 (uncontrolled trajectory initialization, control-only reduced DFBBO
formulation, and the $C^\infty$ truncated floor smoothing) and the Section 4 continuous-to-discrete
RK4 and left-rectangle discretization preamble.

## Main declarations

- **Uncontrolled trajectory and reduced DFBBO formulation**:
  `DiscreteControlProblem.reducedTraj`,
  `DiscreteControlProblem.reducedTraj_zero_eq_uncontrolledTraj`,
  `DiscreteControlProblem.reducedXVec`, `DiscreteControlProblem.stateAt_reducedXVec`,
  `DiscreteControlProblem.state_recurrence_iff_eq_reducedXVec`,
  `DiscreteControlProblem.reducedObj`, `DiscreteControlProblem.IsReducedFeasible`,
  `DiscreteControlProblem.IsReducedOptimal`, `DiscreteControlProblem.toReducedNLP`,
  `DiscreteControlProblem.isFeasible_iff_eq_reducedXVec_and_isReducedFeasible`,
  `DiscreteControlProblem.isOptimal_iff_eq_reducedXVec_and_isReducedOptimal`,
  `DiscreteControlProblem.toReducedNLP_isF_iff_exists_isFeasible`,
  `DiscreteControlProblem.toReducedNLP_isOpt_iff_isOptimal`,
  `DiscreteControlProblem.toReducedNLP_isFD_iff_isFD`,
  `DiscreteControlProblem.toReducedNLP_isFWD_iff_isFWD`,
  `DiscreteControlProblem.reduced_dfbbo_nonvacuous_witness`.
- **Smooth floor approximation and smoothed discrete control**:
  `smoothFloorTau`, `smoothFloor_contDiff`, `smoothFloor_mem_range_Icc`,
  `smoothFloor_deriv_exponential_decay`, `smoothFloor_not_constOn_unit_interval`,
  `smoothFloor_not_int_at_integers`, `smoothFloor_tau75_not_int`,
  `smoothFloor_limit_off_int`, `smoothFloor_limit_at_int`,
  `remark3_1_succ_const_and_int_counterexample`, `remark3_1_small_tau_int_counterexample`,
  `smoothedDiscreteControl`, `smoothedDiscreteControl_isFeasible_iff`,
  `abs_smoothedDiscreteControl_obj_sub_le`.
- **RK4 and left-rectangle discretization**:
  `rk4GridIndex`, `rk4MayerFromCont`, `rk4Discretize`, `rk4Discretize_obj`,
  `rk4Discretize_uncontrolledTraj_eq`, `rk4Discretize_equilibrium_invariant`,
  `rk4Discretize_step_simpson`, `rk4Discretize_step_lipschitz`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 3.2 (lines 867–894):
  uncontrolled initialization `reducedTraj_zero_eq_uncontrolledTraj` and control-only reduced
  DFBBO equivalence `toReducedNLP`, `isFeasible_iff_eq_reducedXVec_and_isReducedFeasible`,
  `isOptimal_iff_eq_reducedXVec_and_isReducedOptimal`, `toReducedNLP_isFD_iff_isFD`,
  `toReducedNLP_isFWD_iff_isFWD`.
- Remark 3.1 (lines 909–935):
  `smoothFloorTau`, `smoothFloor_contDiff`, `smoothFloor_mem_range_Icc`,
  `smoothFloor_deriv_exponential_decay`, `smoothFloor_not_constOn_unit_interval`,
  `smoothFloor_not_int_at_integers`, `smoothFloor_tau75_not_int`,
  `smoothFloor_limit_off_int`, `smoothFloor_limit_at_int`,
  `remark3_1_succ_const_and_int_counterexample`, `remark3_1_small_tau_int_counterexample`,
  and `smoothedDiscreteControl`.
- Section 4 preamble (lines 949–951):
  RK4 dynamics and left-rectangle Lagrange discretization `rk4Discretize`, `rk4MayerFromCont`,
  `rk4Discretize_obj`, `rk4Discretize_uncontrolledTraj_eq`,
  `rk4Discretize_equilibrium_invariant`, `rk4Discretize_step_simpson`,
  `rk4Discretize_step_lipschitz`.

## Formalization Notes

Statement note in `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 3.2 (lines 918–926) states that `\floor{\cdot}_{\tau;a,b}`
  is non-constant on every `[q, q+1)` (`q ∈ ℤ`) and attains no integer values on `ℤ` for any
  `a < b` in `ℤ` and `τ > 0`. When `b = a + 1`, the sum is empty and constant equal to `a`
  (`remark3_1_succ_const_and_int_counterexample`); even when `a + 2 ≤ b` (e.g. `a = 0, b = 3`),
  at `x = 2 ∈ ℤ` a small `τ > 0` makes `\floor{2}_{\tau;0,3} = 1 ∈ ℤ`
  (`remark3_1_small_tau_int_counterexample`). The properties hold under `a + 2 ≤ b` and the
  exponential threshold `(b - a - 1) * exp (-τ) ≤ exp (-1)` (`smoothFloor_tau75_not_int`).
-/

public section

namespace Papers.arxiv_2112_00413

open Filter Set PaperLib
open scoped BigOperators ENNReal Topology

/-! ### 1. Uncontrolled Trajectory and Reduced DFBBO Formulation -/

namespace DiscreteControlProblem

section ReducedFormulation

variable {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
  (P : DiscreteControlProblem n m N Ω d dN)

/-- Discrete state trajectory rolled out from `P.x₀` under a finite-horizon control sequence
`uVec : Fin N → ℝᵐ` (padded by `0` for `k ≥ N`). -/
@[expose] def reducedTraj (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout P.dynamics P.x₀ (fun k ↦ if h : k < N then uVec ⟨k, h⟩ else 0)

theorem reducedTraj_def (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.reducedTraj uVec =
      Dynamics.stateRollout P.dynamics P.x₀ (fun k ↦ if h : k < N then uVec ⟨k, h⟩ else 0) :=
  rfl

@[simp, grind =] theorem reducedTraj_zero (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.reducedTraj uVec 0 = P.x₀ := Dynamics.stateRollout_zero P.dynamics P.x₀ _

theorem reducedTraj_succ (uVec : Fin N → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    P.reducedTraj uVec (k + 1) =
      P.dynamics k (P.reducedTraj uVec k) (if h : k < N then uVec ⟨k, h⟩ else 0) :=
  Dynamics.stateRollout_succ P.dynamics P.x₀ _ k

@[simp, grind =] theorem reducedTraj_succ_of_lt (uVec : Fin N → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : k < N) :
    P.reducedTraj uVec (k + 1) = P.dynamics k (P.reducedTraj uVec k) (uVec ⟨k, hk⟩) := by
  rw [P.reducedTraj_succ, dite_eq_left hk]

/-- Zero controls in `reducedTraj` reproduce the uncontrolled initialization trajectory
`P.uncontrolledTraj`. -/
theorem reducedTraj_zero_eq_uncontrolledTraj (k : ℕ) :
    P.reducedTraj 0 k = P.uncontrolledTraj k := by
  rw [P.reducedTraj_def, P.uncontrolledTraj_def]
  refine Dynamics.stateRollout_congr_control fun t _ ↦ ?_
  split_ifs <;> rfl

/-- Finite state vector `xVec : Fin N → ℝⁿ` extracted from `P.reducedTraj uVec` at steps
`1, ..., N`. -/
@[expose] def reducedXVec (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    Fin N → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ P.reducedTraj uVec (k.1 + 1)

theorem reducedXVec_def (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.reducedXVec uVec = fun k ↦ P.reducedTraj uVec (k.1 + 1) := rfl

@[simp, grind =] theorem reducedXVec_apply (uVec : Fin N → EuclideanSpace ℝ (Fin m))
    (k : Fin N) : P.reducedXVec uVec k = P.reducedTraj uVec (k.1 + 1) := rfl

/-- Evaluating `P.stateAt` on `P.reducedXVec uVec` agrees with `P.reducedTraj uVec` for all
`k ≤ N`. -/
theorem stateAt_reducedXVec (uVec : Fin N → EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k ≤ N) :
    P.stateAt (P.reducedXVec uVec) k = P.reducedTraj uVec k := by
  cases k with
  | zero => rw [P.stateAt_zero, P.reducedTraj_zero]
  | succ j =>
    have hj : j < N := Nat.lt_of_succ_le hk
    rw [P.stateAt_succ_of_lt _ hj, P.reducedXVec_apply]

/-- Finite-horizon state recurrence characterization via `Dynamics.stateRollout`: `xVec` satisfies
`x_{k+1} = f_k(x_k, u_k)` for all `k : Fin N` iff `xVec = P.reducedXVec uVec`. -/
theorem state_recurrence_iff_eq_reducedXVec (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    (∀ k : Fin N, P.stateAt xVec (k.1 + 1) = P.dynamics k.1 (P.stateAt xVec k.1) (uVec k)) ↔
      xVec = P.reducedXVec uVec := by
  let uExt : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ if h : k < N then uVec ⟨k, h⟩ else 0
  have hroll : ∀ k, Dynamics.stateRollout P.dynamics P.x₀ uExt k = P.reducedTraj uVec k :=
    fun k ↦ congrFun (P.reducedTraj_def uVec).symm k
  have huniq := Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout
    P.dynamics P.x₀ uExt (P.stateAt xVec) N
  constructor
  · intro hrec
    have hstep : ∀ k < N,
        P.stateAt xVec (k + 1) = P.dynamics k (P.stateAt xVec k) (uExt k) := by
      intro k hk
      dsimp only [uExt]
      rw [dite_eq_left hk]
      exact hrec ⟨k, hk⟩
    have hall := huniq.mp ⟨P.stateAt_zero xVec, hstep⟩
    funext k
    have hk : k.1 + 1 ≤ N := k.isLt
    have hst := (hall (k.1 + 1) hk).trans (hroll (k.1 + 1))
    rw [P.stateAt_succ_of_lt xVec k.isLt] at hst
    exact hst.trans (P.reducedXVec_apply uVec k).symm
  · rintro rfl k
    have hk1 : k.1 + 1 ≤ N := k.isLt
    have hk0 : k.1 ≤ N := Nat.le_of_lt k.isLt
    rw [P.stateAt_reducedXVec uVec hk1, P.stateAt_reducedXVec uVec hk0,
      P.reducedTraj_succ_of_lt uVec k.isLt]

/-- Control-only reduced objective `uVec ↦ P.obj (P.reducedXVec uVec) uVec`. -/
@[expose] def reducedObj (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.obj (P.reducedXVec uVec) uVec

theorem reducedObj_def : P.reducedObj = fun uVec ↦ P.obj (P.reducedXVec uVec) uVec := rfl

@[simp, grind =] theorem reducedObj_apply (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.reducedObj uVec = P.obj (P.reducedXVec uVec) uVec := rfl

/-- Reduced objective expanded directly in terms of `P.reducedTraj` when `Ω ⊆ {0, ..., N}`. -/
theorem reducedObj_eq_of_subset (hΩ : ∀ k ∈ Ω, k ≤ N)
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.reducedObj uVec =
      P.mayer (fun k ↦ P.reducedTraj uVec k.1) +
        ∑ k : Fin N, P.lagrange k.1 (P.reducedTraj uVec k.1) (uVec k) := by
  rw [P.reducedObj_apply, P.obj_apply]
  have hmayer : (fun k : ↥(Ω : Set ℕ) ↦ P.stateAt (P.reducedXVec uVec) k.1) =
      fun k : ↥(Ω : Set ℕ) ↦ P.reducedTraj uVec k.1 := by
    funext k; exact P.stateAt_reducedXVec uVec (hΩ k.1 k.2)
  rw [hmayer]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [P.stateAt_reducedXVec uVec (Nat.le_of_lt k.isLt)])

/-- Feasibility predicate for the control-only reduced problem: path constraints along
`P.reducedTraj uVec` and terminal constraints at `P.reducedTraj uVec N`. -/
@[expose] def IsReducedFeasible (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin N, ∀ q : Fin (d k.1),
    P.pathCon k.1 (P.reducedTraj uVec k.1) (uVec k) q ≤ 0) ∧
  (∀ q : Fin dN, P.termCon (P.reducedTraj uVec N) q ≤ 0)

theorem isReducedFeasible_def (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsReducedFeasible uVec =
      ((∀ k : Fin N, ∀ q : Fin (d k.1),
        P.pathCon k.1 (P.reducedTraj uVec k.1) (uVec k) q ≤ 0) ∧
      (∀ q : Fin dN, P.termCon (P.reducedTraj uVec N) q ≤ 0)) := rfl

@[grind =] theorem isReducedFeasible_iff (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsReducedFeasible uVec ↔
      (∀ k : Fin N, ∀ q : Fin (d k.1),
        P.pathCon k.1 (P.reducedTraj uVec k.1) (uVec k) q ≤ 0) ∧
      (∀ q : Fin dN, P.termCon (P.reducedTraj uVec N) q ≤ 0) := Iff.rfl

/-- Global optimality predicate for the control-only reduced problem. -/
@[expose] def IsReducedOptimal (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsReducedFeasible uVec ∧
    ∀ uVec' : Fin N → EuclideanSpace ℝ (Fin m),
      P.IsReducedFeasible uVec' → P.reducedObj uVec ≤ P.reducedObj uVec'

theorem isReducedOptimal_def (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsReducedOptimal uVec = (P.IsReducedFeasible uVec ∧
      ∀ uVec' : Fin N → EuclideanSpace ℝ (Fin m),
        P.IsReducedFeasible uVec' → P.reducedObj uVec ≤ P.reducedObj uVec') := rfl

@[grind =] theorem isReducedOptimal_iff (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsReducedOptimal uVec ↔ P.IsReducedFeasible uVec ∧
      ∀ uVec' : Fin N → EuclideanSpace ℝ (Fin m),
        P.IsReducedFeasible uVec' → P.reducedObj uVec ≤ P.reducedObj uVec' := Iff.rfl

/-- Reduced finite-dimensional nonlinear program `SingularNLP (N * m) ((∑ k : Fin N, d k.1) + dN)`
representing the DFBBO control-only reformulation of `P`. -/
@[expose] noncomputable def toReducedNLP : SingularNLP (N * m) ((∑ k : Fin N, d k.1) + dN) where
  obj u := P.reducedObj ((finFunEuclideanCLE N m).symm u)
  con u :=
    let uVec := (finFunEuclideanCLE N m).symm u
    WithLp.toLp 2 (fun idx : Fin ((∑ k : Fin N, d k.1) + dN) ↦
      match finSumFinEquiv.symm idx with
      | .inl i =>
        let kq := (finSigmaFinEquiv (n := fun k : Fin N ↦ d k.1)).symm i
        P.pathCon kq.1.1 (P.reducedTraj uVec kq.1.1) (uVec kq.1) kq.2
      | .inr q => P.termCon (P.reducedTraj uVec N) q)

@[simp, grind =]
theorem toReducedNLP_obj (u : EuclideanSpace ℝ (Fin (N * m))) :
    P.toReducedNLP.obj u = P.reducedObj ((finFunEuclideanCLE N m).symm u) :=
  rfl

private lemma toReducedNLP_con_match (u : EuclideanSpace ℝ (Fin (N * m)))
    (idx : Fin ((∑ k : Fin N, d k.1) + dN)) :
    P.toReducedNLP.con u idx =
      let uVec := (finFunEuclideanCLE N m).symm u
      match finSumFinEquiv.symm idx with
      | .inl i =>
        let kq := (finSigmaFinEquiv (n := fun k : Fin N ↦ d k.1)).symm i
        P.pathCon kq.1.1 (P.reducedTraj uVec kq.1.1) (uVec kq.1) kq.2
      | .inr q => P.termCon (P.reducedTraj uVec N) q :=
  rfl

@[simp, grind =]
theorem toReducedNLP_con_path (u : EuclideanSpace ℝ (Fin (N * m))) (k : Fin N)
    (q : Fin (d k.1)) :
    P.toReducedNLP.con u
        (Fin.castAdd dN (finSigmaFinEquiv (n := fun k : Fin N ↦ d k.1) ⟨k, q⟩)) =
      P.pathCon k.1 (P.reducedTraj ((finFunEuclideanCLE N m).symm u) k.1)
        ((finFunEuclideanCLE N m).symm u k) q := by
  rw [P.toReducedNLP_con_match, finSumFinEquiv_symm_apply_castAdd]
  dsimp only
  rw [(finSigmaFinEquiv (n := fun k : Fin N ↦ d k.1)).symm_apply_apply]

@[simp, grind =]
theorem toReducedNLP_con_term (u : EuclideanSpace ℝ (Fin (N * m))) (q : Fin dN) :
    P.toReducedNLP.con u (Fin.natAdd (∑ k : Fin N, d k.1) q) =
      P.termCon (P.reducedTraj ((finFunEuclideanCLE N m).symm u) N) q := by
  rw [P.toReducedNLP_con_match, finSumFinEquiv_symm_apply_natAdd]

/-- Constraint satisfaction in `P.toReducedNLP` is equivalent to `P.IsReducedFeasible` of the
unpacked control sequence. -/
theorem toReducedNLP_con_le_zero_iff (u : EuclideanSpace ℝ (Fin (N * m))) :
    (∀ idx : Fin ((∑ k : Fin N, d k.1) + dN), P.toReducedNLP.con u idx ≤ 0) ↔
      P.IsReducedFeasible ((finFunEuclideanCLE N m).symm u) := by
  rw [P.isReducedFeasible_iff]
  constructor
  · intro h
    refine ⟨fun k q ↦ ?_, fun q ↦ ?_⟩
    · simpa only [P.toReducedNLP_con_path] using
        h (Fin.castAdd dN (finSigmaFinEquiv (n := fun k : Fin N ↦ d k.1) ⟨k, q⟩))
    · simpa only [P.toReducedNLP_con_term] using h (Fin.natAdd (∑ k : Fin N, d k.1) q)
  · rintro ⟨hpath, hterm⟩ idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i =>
      obtain ⟨⟨k, q⟩, rfl⟩ := (finSigmaFinEquiv (n := fun k : Fin N ↦ d k.1)).surjective i
      rw [finSumFinEquiv_apply_left, P.toReducedNLP_con_path]
      exact hpath k q
    | inr q =>
      rw [finSumFinEquiv_apply_right, P.toReducedNLP_con_term]
      exact hterm q

/-- Constraint satisfaction in `P.toReducedNLP` at packed control `finFunEuclideanCLE N m uVec`
is equivalent to `P.IsReducedFeasible uVec`. -/
theorem toReducedNLP_con_finFunEuclideanCLE_le_zero_iff
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    (∀ idx : Fin ((∑ k : Fin N, d k.1) + dN),
      P.toReducedNLP.con (finFunEuclideanCLE N m uVec) idx ≤ 0) ↔ P.IsReducedFeasible uVec := by
  rw [P.toReducedNLP_con_le_zero_iff, (finFunEuclideanCLE N m).symm_apply_apply]

/-- Full-problem feasibility at `(P.reducedXVec uVec, uVec)` is equivalent to reduced
feasibility `P.IsReducedFeasible uVec`. -/
theorem isFeasible_reducedXVec_iff (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsFeasible (P.reducedXVec uVec) uVec ↔ P.IsReducedFeasible uVec := by
  rw [P.isFeasible_iff, P.isReducedFeasible_iff]
  have hrec : ∀ k : Fin N,
      P.stateAt (P.reducedXVec uVec) (k.1 + 1) =
        P.dynamics k.1 (P.stateAt (P.reducedXVec uVec) k.1) (uVec k) :=
    (P.state_recurrence_iff_eq_reducedXVec (P.reducedXVec uVec) uVec).mpr rfl
  refine ⟨fun ⟨_, hpath, hterm⟩ ↦ ⟨fun k q ↦ ?_, fun q ↦ ?_⟩,
      fun ⟨hpath, hterm⟩ ↦ ⟨hrec, fun k q ↦ ?_, fun q ↦ ?_⟩⟩
  · simpa only [P.stateAt_reducedXVec uVec (Nat.le_of_lt k.isLt)] using hpath k q
  · simpa only [P.stateAt_reducedXVec uVec le_rfl] using hterm q
  · simpa only [P.stateAt_reducedXVec uVec (Nat.le_of_lt k.isLt)] using hpath k q
  · simpa only [P.stateAt_reducedXVec uVec le_rfl] using hterm q

/-- Equivalence between full-problem feasibility `P.IsFeasible xVec uVec` and
`xVec = P.reducedXVec uVec ∧ P.IsReducedFeasible uVec`. -/
theorem isFeasible_iff_eq_reducedXVec_and_isReducedFeasible
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsFeasible xVec uVec ↔ xVec = P.reducedXVec uVec ∧ P.IsReducedFeasible uVec := by
  constructor
  · intro h
    have hrec : ∀ k : Fin N,
        P.stateAt xVec (k.1 + 1) = P.dynamics k.1 (P.stateAt xVec k.1) (uVec k) :=
      ((P.isFeasible_iff xVec uVec).mp h).1
    have hx : xVec = P.reducedXVec uVec :=
      (P.state_recurrence_iff_eq_reducedXVec xVec uVec).mp hrec
    refine ⟨hx, ?_⟩
    rw [hx] at h
    exact (P.isFeasible_reducedXVec_iff uVec).mp h
  · rintro ⟨rfl, hred⟩
    exact (P.isFeasible_reducedXVec_iff uVec).mpr hred

/-- `P.toReducedNLP` is feasible (`IsF`) iff `P` admits a feasible `(xVec, uVec)` pair. -/
theorem toReducedNLP_isF_iff_exists_isFeasible :
    P.toReducedNLP.IsF ↔ ∃ xVec uVec, P.IsFeasible xVec uVec := by
  rw [P.toReducedNLP.isF_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    have hred : P.IsReducedFeasible ((finFunEuclideanCLE N m).symm u) :=
      (P.toReducedNLP_con_le_zero_iff u).mp hu
    exact ⟨P.reducedXVec ((finFunEuclideanCLE N m).symm u), (finFunEuclideanCLE N m).symm u,
      (P.isFeasible_reducedXVec_iff _).mpr hred⟩
  · rintro ⟨xVec, uVec, hfeas⟩
    obtain ⟨_, hred⟩ := (P.isFeasible_iff_eq_reducedXVec_and_isReducedFeasible xVec uVec).mp hfeas
    exact ⟨finFunEuclideanCLE N m uVec,
      (P.toReducedNLP_con_finFunEuclideanCLE_le_zero_iff uVec).mpr hred⟩

/-- Optimality of `(P.reducedXVec uVec, uVec)` for `P` is equivalent to `P.IsReducedOptimal uVec`.
-/
theorem isOptimal_reducedXVec_iff (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsOptimal (P.reducedXVec uVec) uVec ↔ P.IsReducedOptimal uVec := by
  rw [P.isOptimal_iff, P.isReducedOptimal_iff, P.isFeasible_reducedXVec_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hopt uVec' hfeas'
    exact hopt (P.reducedXVec uVec') uVec' ((P.isFeasible_reducedXVec_iff uVec').mpr hfeas')
  · intro hopt xVec' uVec' hfeas'
    obtain ⟨rfl, hred'⟩ :=
      (P.isFeasible_iff_eq_reducedXVec_and_isReducedFeasible xVec' uVec').mp hfeas'
    exact hopt uVec' hred'

/-- Equivalence between full-problem optimality `P.IsOptimal xVec uVec` and
`xVec = P.reducedXVec uVec ∧ P.IsReducedOptimal uVec`. -/
theorem isOptimal_iff_eq_reducedXVec_and_isReducedOptimal
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsOptimal xVec uVec ↔ xVec = P.reducedXVec uVec ∧ P.IsReducedOptimal uVec := by
  constructor
  · intro h
    obtain ⟨hx, _⟩ :=
      (P.isFeasible_iff_eq_reducedXVec_and_isReducedFeasible xVec uVec).mp
        ((P.isOptimal_iff xVec uVec).mp h).1
    refine ⟨hx, ?_⟩
    rw [hx] at h
    exact (P.isOptimal_reducedXVec_iff uVec).mp h
  · rintro ⟨rfl, hred⟩
    exact (P.isOptimal_reducedXVec_iff uVec).mpr hred

/-- Optimality of `u` for `P.toReducedNLP` is equivalent to `P.IsReducedOptimal` of the unpacked
control vector. -/
theorem toReducedNLP_isOpt_iff (u : EuclideanSpace ℝ (Fin (N * m))) :
    P.toReducedNLP.IsOpt u ↔ P.IsReducedOptimal ((finFunEuclideanCLE N m).symm u) := by
  rw [P.toReducedNLP.isOpt_iff_forall, P.isReducedOptimal_iff, P.toReducedNLP_con_le_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hopt uVec' hfeas'
    have hcon := (P.toReducedNLP_con_finFunEuclideanCLE_le_zero_iff uVec').mpr hfeas'
    have hle := hopt (finFunEuclideanCLE N m uVec') hcon
    simpa only [P.toReducedNLP_obj, (finFunEuclideanCLE N m).symm_apply_apply] using hle
  · intro hopt u' hu'
    exact hopt ((finFunEuclideanCLE N m).symm u') ((P.toReducedNLP_con_le_zero_iff u').mp hu')

/-- Optimality of `u` for `P.toReducedNLP` is equivalent to full-problem optimality of the
rolled-out pair `(P.reducedXVec uVec, uVec)`. -/
theorem toReducedNLP_isOpt_iff_isOptimal (u : EuclideanSpace ℝ (Fin (N * m))) :
    P.toReducedNLP.IsOpt u ↔
      P.IsOptimal (P.reducedXVec ((finFunEuclideanCLE N m).symm u))
        ((finFunEuclideanCLE N m).symm u) :=
  (P.toReducedNLP_isOpt_iff u).trans (P.isOptimal_reducedXVec_iff _).symm

/-- Full-problem optimality of `(xVec, uVec)` is equivalent to `xVec = P.reducedXVec uVec` and
optimality of `finFunEuclideanCLE N m uVec` for `P.toReducedNLP`. -/
theorem isOptimal_iff_toReducedNLP_isOpt (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.IsOptimal xVec uVec ↔
      xVec = P.reducedXVec uVec ∧ P.toReducedNLP.IsOpt (finFunEuclideanCLE N m uVec) := by
  rw [P.isOptimal_iff_eq_reducedXVec_and_isReducedOptimal, P.toReducedNLP_isOpt_iff,
    (finFunEuclideanCLE N m).symm_apply_apply]

/-- Feasible objective image equality between `P` and `P.toReducedNLP`. -/
theorem image_obj_eq_image_toReducedNLP_obj :
    ((fun p : (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin m)) ↦
        P.obj p.1 p.2) '' {p | P.IsFeasible p.1 p.2}) =
      P.toReducedNLP.obj '' P.toReducedNLP.feasibleSetEps 0 := by
  ext y
  constructor
  · rintro ⟨⟨xVec, uVec⟩, hfeas, rfl⟩
    obtain ⟨rfl, hred⟩ :=
      (P.isFeasible_iff_eq_reducedXVec_and_isReducedFeasible xVec uVec).mp hfeas
    refine ⟨finFunEuclideanCLE N m uVec, ?_, ?_⟩
    · rw [P.toReducedNLP.mem_feasibleSetEps_zero_iff]
      exact (P.toReducedNLP_con_finFunEuclideanCLE_le_zero_iff uVec).mpr hred
    · rw [P.toReducedNLP_obj, (finFunEuclideanCLE N m).symm_apply_apply, P.reducedObj_apply]
  · rintro ⟨u, hu, rfl⟩
    rw [P.toReducedNLP.mem_feasibleSetEps_zero_iff, P.toReducedNLP_con_le_zero_iff] at hu
    refine ⟨(P.reducedXVec ((finFunEuclideanCLE N m).symm u), (finFunEuclideanCLE N m).symm u),
      (P.isFeasible_reducedXVec_iff _).mpr hu, rfl⟩

/-- `P.toReducedNLP` is feasible-defined (`FD`) iff `P` is `FD`. -/
theorem toReducedNLP_isFD_iff_isFD : P.toReducedNLP.IsFD ↔ P.IsFD := by
  rw [P.toReducedNLP.isFD_iff_bddBelow, P.isFD_iff, P.toReducedNLP_isF_iff_exists_isFeasible,
    P.image_obj_eq_image_toReducedNLP_obj]

/-- `P.toReducedNLP` is feasible-well-defined (`FWD`) iff `P` is `FWD`. -/
theorem toReducedNLP_isFWD_iff_isFWD : P.toReducedNLP.IsFWD ↔ P.IsFWD := by
  rw [P.toReducedNLP.isFWD_iff_exists_isOpt, P.isFWD_iff_exists_isOptimal]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨P.reducedXVec ((finFunEuclideanCLE N m).symm u), (finFunEuclideanCLE N m).symm u,
      (P.toReducedNLP_isOpt_iff_isOptimal u).mp hu⟩
  · rintro ⟨xVec, uVec, hopt⟩
    exact ⟨finFunEuclideanCLE N m uVec,
      ((P.isOptimal_iff_toReducedNLP_isOpt xVec uVec).mp hopt).2⟩

/-- `P` is `FWD` iff the control-only reduced problem admits a global minimizer. -/
theorem isFWD_iff_exists_isReducedOptimal : P.IsFWD ↔ ∃ uVec, P.IsReducedOptimal uVec := by
  rw [P.isFWD_iff_exists_isOptimal]
  constructor
  · rintro ⟨xVec, uVec, hopt⟩
    exact ⟨uVec, ((P.isOptimal_iff_eq_reducedXVec_and_isReducedOptimal xVec uVec).mp hopt).2⟩
  · rintro ⟨uVec, hopt⟩
    exact ⟨P.reducedXVec uVec, uVec, (P.isOptimal_reducedXVec_iff uVec).mpr hopt⟩

/-- Concrete non-vacuous witness (`N = 2`, `m = 1`, `n = 1`) with piecewise-constant floor Mayer
cost, quadratic control Lagrange cost, linear dynamics `x_{k+1} = (1/2) x_k + u_k`, path
constraint `u_k^2 ≤ 1`, and terminal constraint `x_2 ≥ 1`: the uncontrolled trajectory ends
infeasible at `1/2`, while `(1/5, 2/5)` is jointly optimal across `P`, the reduced problem, and
`P.toReducedNLP`. -/
theorem reduced_dfbbo_nonvacuous_witness :
    let P : DiscreteControlProblem 1 1 2 ({2} : Finset ℕ) (fun _ ↦ 1) 1 :=
      { x₀ := WithLp.toLp 2 ![2]
        mayer := fun x ↦ (Int.floor (x ⟨2, by simp⟩ 0) : ℝ)
        lagrange := fun _ _ u ↦ (u 0) ^ 2
        dynamics := fun _ x u ↦ (1 / 2 : ℝ) • x + u
        pathCon := fun _ _ u ↦ WithLp.toLp 2 ![u 0 ^ 2 - 1]
        termCon := fun x ↦ WithLp.toLp 2 ![1 - x 0] }
    let uStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ if k = 0 then WithLp.toLp 2 ![1 / 5] else WithLp.toLp 2 ![2 / 5]
    P.uncontrolledTraj 2 = WithLp.toLp 2 ![1 / 2] ∧
      ¬ P.IsReducedFeasible 0 ∧
      P.IsFWD ∧ P.IsOptimal (P.reducedXVec uStar) uStar ∧
      P.IsReducedOptimal uStar ∧
      P.toReducedNLP.IsFWD ∧ P.toReducedNLP.IsOpt (finFunEuclideanCLE 2 1 uStar) := by
  dsimp only
  let P : DiscreteControlProblem 1 1 2 ({2} : Finset ℕ) (fun _ ↦ 1) 1 :=
    { x₀ := WithLp.toLp 2 ![2]
      mayer := fun x ↦ (Int.floor (x ⟨2, by simp⟩ 0) : ℝ)
      lagrange := fun _ _ u ↦ (u 0) ^ 2
      dynamics := fun _ x u ↦ (1 / 2 : ℝ) • x + u
      pathCon := fun _ _ u ↦ WithLp.toLp 2 ![u 0 ^ 2 - 1]
      termCon := fun x ↦ WithLp.toLp 2 ![1 - x 0] }
  let uStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ if k = 0 then WithLp.toLp 2 ![1 / 5] else WithLp.toLp 2 ![2 / 5]
  have htraj1 (uVec : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
      P.reducedTraj uVec 1 0 = 1 + uVec 0 0 := by
    rw [P.reducedTraj_succ_of_lt uVec (by decide), P.reducedTraj_zero]
    simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one]
    norm_num
  have htraj2 (uVec : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
      P.reducedTraj uVec 2 0 = 1 / 2 + (1 / 2) * uVec 0 0 + uVec 1 0 := by
    rw [P.reducedTraj_succ_of_lt uVec (by decide)]
    have h1 := htraj1 uVec
    change (1 / 2 : ℝ) * P.reducedTraj uVec 1 0 + uVec 1 0 = _
    rw [h1]
    ring
  have hunc2 : P.uncontrolledTraj 2 = WithLp.toLp 2 ![1 / 2] := by
    rw [← P.reducedTraj_zero_eq_uncontrolledTraj 2]
    have h2 := htraj2 0
    ext i
    rw [Fin.eq_zero i, h2]
    simp
  have hzero_infeas : ¬ P.IsReducedFeasible 0 := by
    intro hfeas
    have hterm := ((P.isReducedFeasible_iff 0).mp hfeas).2 0
    rw [P.reducedTraj_zero_eq_uncontrolledTraj 2, hunc2] at hterm
    dsimp only [P] at hterm; norm_num at hterm
  have hu0 : uStar 0 0 = 1 / 5 := by simp [uStar]
  have hu1 : uStar 1 0 = 2 / 5 := by simp [uStar]
  have hstar_traj2 : P.reducedTraj uStar 2 0 = 1 := by
    rw [htraj2 uStar, hu0, hu1]; norm_num
  have hstar_feas : P.IsReducedFeasible uStar := by
    rw [P.isReducedFeasible_iff]
    refine ⟨fun k q ↦ ?_, fun q ↦ ?_⟩
    · dsimp only [P]
      fin_cases k <;> fin_cases q <;> simp only [Matrix.cons_val_fin_one]
      · change (uStar 0 0) ^ 2 - 1 ≤ 0; rw [hu0]; norm_num
      · change (uStar 1 0) ^ 2 - 1 ≤ 0; rw [hu1]; norm_num
    · fin_cases q; dsimp only [P]; rw [hstar_traj2]; norm_num
  have hobj_eq (uVec : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
      P.reducedObj uVec =
        (Int.floor (P.reducedTraj uVec 2 0) : ℝ) + (uVec 0 0) ^ 2 + (uVec 1 0) ^ 2 := by
    rw [P.reducedObj_eq_of_subset (fun k hk ↦ by simp at hk; omega), Fin.sum_univ_two]
    dsimp only [P]; ring
  have hstar_obj : P.reducedObj uStar = 6 / 5 := by
    rw [hobj_eq uStar, hstar_traj2, hu0, hu1, Int.floor_one]; norm_num
  have hstar_opt : P.IsReducedOptimal uStar := by
    refine (P.isReducedOptimal_iff uStar).mpr ⟨hstar_feas, fun uVec' hfeas' ↦ ?_⟩
    have hterm' := ((P.isReducedFeasible_iff uVec').mp hfeas').2 0
    dsimp only [P] at hterm'
    simp only [Matrix.cons_val_fin_one, sub_nonpos] at hterm'
    have hfl' : (1 : ℝ) ≤ (Int.floor (P.reducedTraj uVec' 2 0) : ℝ) := by
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hterm')
    have hlin : 1 / 2 ≤ (1 / 2) * uVec' 0 0 + uVec' 1 0 := by
      rw [htraj2 uVec'] at hterm'; linarith
    have hid : (uVec' 0 0) ^ 2 + (uVec' 1 0) ^ 2 =
        (uVec' 0 0 - 1 / 5) ^ 2 + (uVec' 1 0 - 2 / 5) ^ 2 +
          (4 / 5) * ((1 / 2) * uVec' 0 0 + uVec' 1 0) - 1 / 5 := by ring
    rw [hstar_obj, hobj_eq uVec']
    nlinarith [sq_nonneg (uVec' 0 0 - 1 / 5), sq_nonneg (uVec' 1 0 - 2 / 5)]
  have hFWD : P.IsFWD := P.isFWD_iff_exists_isReducedOptimal.mpr ⟨uStar, hstar_opt⟩
  have hPopt : P.IsOptimal (P.reducedXVec uStar) uStar :=
    (P.isOptimal_reducedXVec_iff uStar).mpr hstar_opt
  have hNLP_FWD : P.toReducedNLP.IsFWD := P.toReducedNLP_isFWD_iff_isFWD.mpr hFWD
  have hNLP_opt : P.toReducedNLP.IsOpt (finFunEuclideanCLE 2 1 uStar) :=
    ((P.isOptimal_iff_toReducedNLP_isOpt (P.reducedXVec uStar) uStar).mp hPopt).2
  exact ⟨hunc2, hzero_infeas, hFWD, hPopt, hstar_opt, hNLP_FWD, hNLP_opt⟩

end ReducedFormulation

end DiscreteControlProblem

/-! ### 2. Smooth Floor Approximation and Smoothed Control Problem -/

section SmoothFloorApprox

/-- Default strengthening parameter `τ = 75` used for the smooth floor approximation in the
numerical experiments. -/
@[expose] def smoothFloorTau : ℝ := 75

theorem smoothFloorTau_def : smoothFloorTau = 75 := rfl

/-- `Real.smoothFloor τ a b` is globally `C^∞` on `ℝ`. -/
theorem smoothFloor_contDiff (τ : ℝ) (a b : ℤ) : ContDiff ℝ ⊤ (Real.smoothFloor τ a b) :=
  Real.contDiff_smoothFloor τ a b

/-- Whenever `a < b`, `Real.smoothFloor τ a b x` lies in `[a, b]` for all `x : ℝ`. -/
theorem smoothFloor_mem_range_Icc (τ : ℝ) {a b : ℤ} (hab : a < b) (x : ℝ) :
    Real.smoothFloor τ a b x ∈ Set.Icc (a : ℝ) (b : ℝ) :=
  Real.smoothFloor_mem_Icc τ hab x

private lemma card_Ico_int_cast_real {a b : ℤ} (hab : a ≤ b) :
    ((Finset.Ico a b).card : ℝ) = ((b - a : ℤ) : ℝ) := by
  rw [Int.card_Ico]
  have hcast : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  exact_mod_cast hcast

/-- Exponential derivative decay away from integer thresholds: if `0 ≤ τ`, `a < b`, and
`δ ≤ |x - q|` for all `q ∈ Finset.Ico (a + 1) b`, then
`|deriv (Real.smoothFloor τ a b) x| ≤ ((b - a - 1 : ℤ) : ℝ) * (τ * Real.exp (-τ * δ))`. -/
theorem smoothFloor_deriv_exponential_decay {τ : ℝ} (hτ : 0 ≤ τ) {a b : ℤ} (hab : a < b)
    {x δ : ℝ} (hdist : ∀ q ∈ Finset.Ico (a + 1) b, δ ≤ |x - (q : ℝ)|) :
    |deriv (Real.smoothFloor τ a b) x| ≤
      ((b - a - 1 : ℤ) : ℝ) * (τ * Real.exp (-τ * δ)) := by
  have hcard : ((Finset.Ico (a + 1) b).card : ℝ) = ((b - a - 1 : ℤ) : ℝ) := by
    rw [card_Ico_int_cast_real (by omega)]
    exact congrArg (Int.cast : ℤ → ℝ) (by omega)
  rw [← hcard]
  exact Real.abs_deriv_smoothFloor_le hτ hdist

/-- For `0 < τ` and `a + 2 ≤ b`, `Real.smoothFloor τ a b` is not constant on any half-open unit
interval `[q, q + 1)` (`q : ℤ`). -/
theorem smoothFloor_not_constOn_unit_interval {τ : ℝ} (hτ : 0 < τ) {a b : ℤ} (hab : a + 2 ≤ b)
    (q : ℤ) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Ico (q : ℝ) ((q : ℝ) + 1), Real.smoothFloor τ a b x = c :=
  Real.not_constOn_Ico_smoothFloor hτ hab q

/-- Whenever `0 < τ`, `a + 2 ≤ b`, and `((Finset.Ico (a + 1) b).card : ℝ) * Real.exp (-τ) ≤
Real.exp (-1)`, `Real.smoothFloor τ a b` never takes an integer value at any integer `k : ℤ`. -/
theorem smoothFloor_not_int_at_integers {τ : ℝ} (hτ : 0 < τ) {a b : ℤ} (hab : a + 2 ≤ b)
    (hexp : ((Finset.Ico (a + 1) b).card : ℝ) * Real.exp (-τ) ≤ Real.exp (-1)) (k : ℤ) :
    Real.smoothFloor τ a b (k : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) :=
  Real.smoothFloor_int_not_mem_range_int_of_exp_le hτ hab hexp k

/-- Concrete specialization at `τ = smoothFloorTau` (`75`): whenever `a + 2 ≤ b` and
`b - a - 1 ≤ (2 : ℤ) ^ 74`, `Real.smoothFloor smoothFloorTau a b` avoids integer values at every
integer `k : ℤ`. -/
theorem smoothFloor_tau75_not_int {a b : ℤ} (hab : a + 2 ≤ b)
    (hbound : b - a - 1 ≤ (2 : ℤ) ^ 74) (k : ℤ) :
    Real.smoothFloor smoothFloorTau a b (k : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have hτ : 0 < smoothFloorTau := by norm_num [smoothFloorTau_def]
  have h2e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow : (2 : ℝ) ^ 74 < Real.exp (74 : ℝ) := by
    have hlt : (2 : ℝ) ^ 74 < (Real.exp 1) ^ 74 :=
      pow_lt_pow_left₀ h2e (by positivity) (by decide)
    have hexp74 : (Real.exp 1) ^ (74 : ℕ) = Real.exp (74 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rwa [hexp74] at hlt
  have hmul : (2 : ℝ) ^ 74 * Real.exp (-74 : ℝ) ≤ 1 := by
    have hlt : (2 : ℝ) ^ 74 * Real.exp (-74 : ℝ) < Real.exp (74 : ℝ) * Real.exp (-74 : ℝ) :=
      mul_lt_mul_of_pos_right hpow (Real.exp_pos _)
    have hone : Real.exp (74 : ℝ) * Real.exp (-74 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    linarith
  have hcard_le : ((Finset.Ico (a + 1) b).card : ℝ) ≤ (2 : ℝ) ^ 74 := by
    rw [card_Ico_int_cast_real (by omega)]
    exact_mod_cast (by omega : b - (a + 1) ≤ (2 : ℤ) ^ 74)
  have hexp_le :
      ((Finset.Ico (a + 1) b).card : ℝ) * Real.exp (-smoothFloorTau) ≤ Real.exp (-1) := by
    rw [smoothFloorTau_def]
    have h75 : Real.exp (-75 : ℝ) = Real.exp (-74 : ℝ) * Real.exp (-1 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [h75, ← mul_assoc]
    have hle1 : ((Finset.Ico (a + 1) b).card : ℝ) * Real.exp (-74 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le).trans hmul
    nlinarith [Real.exp_pos (-1 : ℝ)]
  exact smoothFloor_not_int_at_integers hτ hab hexp_le k

/-- Pointwise convergence of `Real.smoothFloor τ a b x` to `⌊x⌋` as `τ → ∞` at any non-integer
`x ∈ [a, b)`. -/
theorem smoothFloor_limit_off_int {a b : ℤ} {x : ℝ} (hx : x ∈ Set.Ico (a : ℝ) (b : ℝ))
    (hx_int : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Tendsto (fun τ ↦ Real.smoothFloor τ a b x) atTop (𝓝 (⌊x⌋ : ℝ)) :=
  Real.tendsto_smoothFloor_atTop_of_not_int hx hx_int

/-- Pointwise convergence of `Real.smoothFloor τ a b q` to `q - 1 + exp (-1)` as `τ → ∞` at
every interior integer `q ∈ Finset.Ico (a + 1) b`. -/
theorem smoothFloor_limit_at_int {a b q : ℤ} (hq : q ∈ Finset.Ico (a + 1) b) :
    Tendsto (fun τ ↦ Real.smoothFloor τ a b (q : ℝ)) atTop (𝓝 ((q : ℝ) - 1 + Real.exp (-1))) :=
  Real.tendsto_smoothFloor_atTop_int hq

/-- Sharpness counterexample: `b = a + 1` yields constant integer-valued
`Real.smoothFloor τ a (a + 1) ≡ a`. -/
theorem remark3_1_succ_const_and_int_counterexample (τ : ℝ) (a : ℤ) :
    Real.smoothFloor τ a (a + 1) = (fun _ ↦ (a : ℝ)) ∧
      (∀ q : ℤ, ∃ c : ℝ, ∀ x ∈ Set.Ico (q : ℝ) ((q : ℝ) + 1),
        Real.smoothFloor τ a (a + 1) x = c) ∧
      ∀ x : ℝ, Real.smoothFloor τ a (a + 1) x ∈ Set.range (Int.cast : ℤ → ℝ) :=
  Real.smoothFloor_succ_const_and_int τ a

/-- Sharpness counterexample: a small strengthening parameter `τ > 0` can make
`Real.smoothFloor τ 0 3` reach an integer value at the interior integer `x = 2`. -/
theorem remark3_1_small_tau_int_counterexample :
    ∃ τ : ℝ, 0 < τ ∧ Real.smoothFloor τ 0 3 ((2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) :=
  Real.exists_tau_smoothFloor_zero_three_eq_one

/-- Smoothed discrete optimal control problem obtained from `P` by replacing `P.mayer` with
`mayerSmooth` while preserving `x₀`, `lagrange`, `dynamics`, `pathCon`, and `termCon`. -/
@[expose] def smoothedDiscreteControl {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    DiscreteControlProblem n m N Ω d dN where
  x₀ := P.x₀
  mayer := mayerSmooth
  lagrange := P.lagrange
  dynamics := P.dynamics
  pathCon := P.pathCon
  termCon := P.termCon

@[simp, grind =] theorem smoothedDiscreteControl_x₀ {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ}
    {dN : ℕ} (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (smoothedDiscreteControl P mayerSmooth).x₀ = P.x₀ := rfl

@[simp, grind =] theorem smoothedDiscreteControl_mayer {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ}
    {dN : ℕ} (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (smoothedDiscreteControl P mayerSmooth).mayer = mayerSmooth := rfl

@[simp, grind =] theorem smoothedDiscreteControl_lagrange {n m N : ℕ} {Ω : Finset ℕ}
    {d : ℕ → ℕ} {dN : ℕ} (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (smoothedDiscreteControl P mayerSmooth).lagrange = P.lagrange := rfl

@[simp, grind =] theorem smoothedDiscreteControl_dynamics {n m N : ℕ} {Ω : Finset ℕ}
    {d : ℕ → ℕ} {dN : ℕ} (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (smoothedDiscreteControl P mayerSmooth).dynamics = P.dynamics := rfl

@[simp, grind =] theorem smoothedDiscreteControl_pathCon {n m N : ℕ} {Ω : Finset ℕ}
    {d : ℕ → ℕ} {dN : ℕ} (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (smoothedDiscreteControl P mayerSmooth).pathCon = P.pathCon := rfl

@[simp, grind =] theorem smoothedDiscreteControl_termCon {n m N : ℕ} {Ω : Finset ℕ}
    {d : ℕ → ℕ} {dN : ℕ} (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (smoothedDiscreteControl P mayerSmooth).termCon = P.termCon := rfl

/-- `stateAt` is unchanged when replacing the Mayer cost in `smoothedDiscreteControl`. -/
theorem smoothedDiscreteControl_stateAt {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) :
    (smoothedDiscreteControl P mayerSmooth).stateAt xVec = P.stateAt xVec := by
  funext k
  cases k with
  | zero => rw [DiscreteControlProblem.stateAt_zero, DiscreteControlProblem.stateAt_zero P,
      smoothedDiscreteControl_x₀]
  | succ j =>
    by_cases hj : j < N
    · rw [DiscreteControlProblem.stateAt_succ_of_lt _ _ hj,
        DiscreteControlProblem.stateAt_succ_of_lt P xVec hj]
    · have hle : N ≤ j := Nat.le_of_not_lt hj
      rw [DiscreteControlProblem.stateAt_succ_of_ge _ _ hle,
        DiscreteControlProblem.stateAt_succ_of_ge P xVec hle]

/-- `uncontrolledTraj` is unchanged by `smoothedDiscreteControl`. -/
theorem smoothedDiscreteControl_uncontrolledTraj {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (smoothedDiscreteControl P mayerSmooth).uncontrolledTraj = P.uncontrolledTraj := by
  rw [DiscreteControlProblem.uncontrolledTraj_def, DiscreteControlProblem.uncontrolledTraj_def,
    smoothedDiscreteControl_dynamics, smoothedDiscreteControl_x₀]

/-- Smoothing the Mayer cost preserves the feasible set identically. -/
theorem smoothedDiscreteControl_isFeasible_iff {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    (smoothedDiscreteControl P mayerSmooth).IsFeasible xVec uVec ↔ P.IsFeasible xVec uVec := by
  rw [DiscreteControlProblem.isFeasible_iff, DiscreteControlProblem.isFeasible_iff,
    smoothedDiscreteControl_stateAt, smoothedDiscreteControl_dynamics,
    smoothedDiscreteControl_pathCon, smoothedDiscreteControl_termCon]

/-- Any uniform error bound between `mayerSmooth` and `P.mayer` transfers directly to the total
discrete objective of `smoothedDiscreteControl`. -/
theorem abs_smoothedDiscreteControl_obj_sub_le {n m N : ℕ} {Ω : Finset ℕ}
    {d : ℕ → ℕ} {dN : ℕ} (P : DiscreteControlProblem n m N Ω d dN)
    (mayerSmooth : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) {ε : ℝ}
    (hε : ∀ y, |mayerSmooth y - P.mayer y| ≤ ε)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    |(smoothedDiscreteControl P mayerSmooth).obj xVec uVec - P.obj xVec uVec| ≤ ε := by
  rw [DiscreteControlProblem.obj_apply, DiscreteControlProblem.obj_apply,
    smoothedDiscreteControl_mayer, smoothedDiscreteControl_lagrange,
    smoothedDiscreteControl_stateAt]
  have hsub : (mayerSmooth (fun k ↦ P.stateAt xVec k.1) +
        ∑ k : Fin N, P.lagrange k.1 (P.stateAt xVec k.1) (uVec k)) -
      (P.mayer (fun k ↦ P.stateAt xVec k.1) +
        ∑ k : Fin N, P.lagrange k.1 (P.stateAt xVec k.1) (uVec k)) =
      mayerSmooth (fun k ↦ P.stateAt xVec k.1) - P.mayer (fun k ↦ P.stateAt xVec k.1) := by
    ring
  rw [hsub]
  exact hε _

end SmoothFloorApprox

/-! ### 3. RK4 and Left-Rectangle Discretization -/

section RK4Discretization

/-- Grid index `⌊t / (P.horizon / N)⌋₊` associated to evaluation time `t`. -/
@[expose] noncomputable def rk4GridIndex {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (t : ℝ) : ℕ :=
  Nat.floor (t / (P.horizon / (N : ℝ)))

theorem rk4GridIndex_def {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) :
    rk4GridIndex P N = fun t ↦ Nat.floor (t / (P.horizon / (N : ℝ))) := rfl

@[simp, grind =] theorem rk4GridIndex_apply {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (t : ℝ) :
    rk4GridIndex P N t = Nat.floor (t / (P.horizon / (N : ℝ))) := rfl

/-- When `0 < P.horizon` and `0 < N`, any time `t = k * (P.horizon / N)` has grid index `k`. -/
theorem rk4GridIndex_eq_of_eq {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) {N : ℕ} (hT : 0 < P.horizon) (hN : 0 < N)
    {k : ℕ} {t : ℝ} (hkt : (k : ℝ) * (P.horizon / (N : ℝ)) = t) :
    rk4GridIndex P N t = k := by
  have hstep : 0 < P.horizon / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  rw [rk4GridIndex_apply, ← hkt, mul_div_cancel_right₀ _ hstep.ne', Nat.floor_natCast]

/-- Discrete Mayer cost induced from `P.mayer` when `0 < P.horizon`, `0 < N`, and every
continuous Mayer node `t ∈ ΩCont` lies on the uniform grid `k * (P.horizon / N)` for some
`k ∈ ΩDisc`. -/
@[expose] noncomputable def rk4MayerFromCont {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (hT : 0 < P.horizon) (hN : 0 < N)
    (hΩ : ∀ t ∈ ΩCont, ∃ k ∈ ΩDisc, (k : ℝ) * (P.horizon / (N : ℝ)) = t)
    (xVals : ↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.mayer (fun t ↦ xVals ⟨rk4GridIndex P N t.1, by
    obtain ⟨k, hkΩ, hkt⟩ := hΩ t.1 t.2
    rwa [rk4GridIndex_eq_of_eq P hT hN hkt]⟩)

theorem rk4MayerFromCont_def {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (hT : 0 < P.horizon) (hN : 0 < N)
    (hΩ : ∀ t ∈ ΩCont, ∃ k ∈ ΩDisc, (k : ℝ) * (P.horizon / (N : ℝ)) = t) :
    rk4MayerFromCont P N ΩDisc hT hN hΩ = fun xVals ↦
      P.mayer (fun t ↦ xVals ⟨rk4GridIndex P N t.1, by
        obtain ⟨k, hkΩ, hkt⟩ := hΩ t.1 t.2
        rwa [rk4GridIndex_eq_of_eq P hT hN hkt]⟩) := rfl

@[simp, grind =] theorem rk4MayerFromCont_apply {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (hT : 0 < P.horizon) (hN : 0 < N)
    (hΩ : ∀ t ∈ ΩCont, ∃ k ∈ ΩDisc, (k : ℝ) * (P.horizon / (N : ℝ)) = t)
    (xVals : ↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) :
    rk4MayerFromCont P N ΩDisc hT hN hΩ xVals =
      P.mayer (fun t ↦ xVals ⟨rk4GridIndex P N t.1, by
        obtain ⟨k, hkΩ, hkt⟩ := hΩ t.1 t.2
        rwa [rk4GridIndex_eq_of_eq P hT hN hkt]⟩) := rfl

/-- Agreement of `rk4MayerFromCont` with `P.mayer` whenever discrete states match continuous
states at grid times `k * (P.horizon / N)`. -/
theorem rk4MayerFromCont_eq_of_grid {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (hT : 0 < P.horizon) (hN : 0 < N)
    (hΩ : ∀ t ∈ ΩCont, ∃ k ∈ ΩDisc, (k : ℝ) * (P.horizon / (N : ℝ)) = t)
    (xDisc : ℕ → EuclideanSpace ℝ (Fin n)) (xCont : ℝ → EuclideanSpace ℝ (Fin n))
    (hagr : ∀ k ∈ ΩDisc, xDisc k = xCont ((k : ℝ) * (P.horizon / (N : ℝ)))) :
    rk4MayerFromCont P N ΩDisc hT hN hΩ (fun k ↦ xDisc k.1) = P.mayer (fun t ↦ xCont t.1) := by
  rw [rk4MayerFromCont_apply]
  refine congrArg P.mayer (funext fun t ↦ ?_)
  obtain ⟨k, hkΩ, hkt⟩ := hΩ t.1 t.2
  have hidx : rk4GridIndex P N t.1 = k := rk4GridIndex_eq_of_eq P hT hN hkt
  change xDisc (rk4GridIndex P N t.1) = xCont t.1
  rw [hidx, hagr k hkΩ, hkt]

/-- Full RK4 + left-rectangle discretization of a continuous `BolzaControlProblem` onto `N`
uniform steps of size `P.horizon / N`. -/
@[expose] noncomputable def rk4Discretize {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    DiscreteControlProblem n m N ΩDisc (fun _ ↦ dc) dT where
  x₀ := P.x₀
  mayer := mayerDisc
  lagrange k x u :=
    (P.horizon / (N : ℝ)) * P.lagrange ((k : ℝ) * (P.horizon / (N : ℝ))) x u
  dynamics k x u :=
    rk4Step (fun t z ↦ P.dynamics t z u) (P.horizon / (N : ℝ))
      ((k : ℝ) * (P.horizon / (N : ℝ))) x
  pathCon k x u := P.pathCon ((k : ℝ) * (P.horizon / (N : ℝ))) x u
  termCon := P.termCon

theorem rk4Discretize_def {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    rk4Discretize P N ΩDisc mayerDisc =
      { x₀ := P.x₀
        mayer := mayerDisc
        lagrange := fun k x u ↦
          (P.horizon / (N : ℝ)) * P.lagrange ((k : ℝ) * (P.horizon / (N : ℝ))) x u
        dynamics := fun k x u ↦
          rk4Step (fun t z ↦ P.dynamics t z u) (P.horizon / (N : ℝ))
            ((k : ℝ) * (P.horizon / (N : ℝ))) x
        pathCon := fun k x u ↦ P.pathCon ((k : ℝ) * (P.horizon / (N : ℝ))) x u
        termCon := P.termCon } := rfl

@[simp, grind =] theorem rk4Discretize_x₀ {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (rk4Discretize P N ΩDisc mayerDisc).x₀ = P.x₀ := rfl

@[simp, grind =] theorem rk4Discretize_mayer {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (rk4Discretize P N ΩDisc mayerDisc).mayer = mayerDisc := rfl

@[simp, grind =] theorem rk4Discretize_lagrange {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (rk4Discretize P N ΩDisc mayerDisc).lagrange k x u =
      (P.horizon / (N : ℝ)) * P.lagrange ((k : ℝ) * (P.horizon / (N : ℝ))) x u := rfl

@[simp, grind =] theorem rk4Discretize_dynamics {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (rk4Discretize P N ΩDisc mayerDisc).dynamics k x u =
      rk4Step (fun t z ↦ P.dynamics t z u) (P.horizon / (N : ℝ))
        ((k : ℝ) * (P.horizon / (N : ℝ))) x := rfl

@[simp, grind =] theorem rk4Discretize_pathCon {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (rk4Discretize P N ΩDisc mayerDisc).pathCon k x u =
      P.pathCon ((k : ℝ) * (P.horizon / (N : ℝ))) x u := rfl

@[simp, grind =] theorem rk4Discretize_termCon {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) :
    (rk4Discretize P N ΩDisc mayerDisc).termCon = P.termCon := rfl

/-- Objective of `rk4Discretize` expressed with the factored left-rectangle quadrature rule. -/
theorem rk4Discretize_obj {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    (rk4Discretize P N ΩDisc mayerDisc).obj xVec uVec =
      mayerDisc (fun k ↦ (rk4Discretize P N ΩDisc mayerDisc).stateAt xVec k.1) +
        (P.horizon / (N : ℝ)) *
          ∑ k : Fin N,
            P.lagrange ((k.1 : ℝ) * (P.horizon / (N : ℝ)))
              ((rk4Discretize P N ΩDisc mayerDisc).stateAt xVec k.1) (uVec k) := by
  rw [DiscreteControlProblem.obj_apply, rk4Discretize_mayer]
  simp only [rk4Discretize_lagrange, ← Finset.mul_sum]

/-- The uncontrolled initialization trajectory of `rk4Discretize` coincides with `rk4Trajectory`
of the zero-control vector field `(t, z) ↦ P.dynamics t z 0`. -/
theorem rk4Discretize_uncontrolledTraj_eq {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ) (k : ℕ) :
    (rk4Discretize P N ΩDisc mayerDisc).uncontrolledTraj k =
      rk4Trajectory (fun t z ↦ P.dynamics t z 0) (P.horizon / (N : ℝ)) 0 P.x₀ k := by
  induction k with
  | zero =>
    rw [DiscreteControlProblem.uncontrolledTraj_zero, rk4Discretize_x₀, rk4Trajectory_zero]
  | succ k ih =>
    rw [DiscreteControlProblem.uncontrolledTraj_succ, rk4Discretize_dynamics, ih,
      rk4Trajectory_succ, zero_add]

/-- Equilibrium invariance of the uncontrolled RK4 trajectory: if `P.dynamics t P.x₀ 0 = 0` for
all `t`, then `(rk4Discretize P N ΩDisc mayerDisc).uncontrolledTraj k = P.x₀` for all `k`. -/
theorem rk4Discretize_equilibrium_invariant {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (hEq : ∀ t, P.dynamics t P.x₀ 0 = 0) (k : ℕ) :
    (rk4Discretize P N ΩDisc mayerDisc).uncontrolledTraj k = P.x₀ := by
  rw [rk4Discretize_uncontrolledTraj_eq P N ΩDisc mayerDisc k,
    rk4Trajectory_eq_self_of_equilibrium hEq]

/-- Simpson's `1/3` quadrature reduction: when `P.dynamics · · u` is state-independent
(`P.dynamics t z u = g t`), one step of `(rk4Discretize ...).dynamics k x u` reduces to Simpson's
rule. -/
theorem rk4Discretize_step_simpson {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : ∀ t z, P.dynamics t z u = g t) :
    (rk4Discretize P N ΩDisc mayerDisc).dynamics k x u =
      let h := P.horizon / (N : ℝ)
      let t := (k : ℝ) * h
      x + (h / 6 : ℝ) • (g t + (4 : ℝ) • g (t + h / 2) + g (t + h)) := by
  have hfun : (fun t z ↦ P.dynamics t z u) = fun t _ ↦ g t := funext fun t ↦ funext (hg t)
  rw [rk4Discretize_dynamics, hfun, rk4Step_stateIndependent]

/-- Lipschitz stability of one discretized RK4 step: if `P.dynamics t · u` is uniformly
`L`-Lipschitz in the state variable, then `(rk4Discretize ...).dynamics k · u` is
`rk4StabilityPoly (|P.horizon / N| * L)`-Lipschitz. -/
theorem rk4Discretize_step_lipschitz {n m dc dT : ℕ} {ΩCont : Finset ℝ}
    (P : BolzaControlProblem n m ΩCont dc dT) (N : ℕ) (ΩDisc : Finset ℕ)
    (mayerDisc : (↥(ΩDisc : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) {L : ℝ}
    (hLip : ∀ t z₁ z₂, ‖P.dynamics t z₁ u - P.dynamics t z₂ u‖ ≤ L * ‖z₁ - z₂‖)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖(rk4Discretize P N ΩDisc mayerDisc).dynamics k x₁ u -
        (rk4Discretize P N ΩDisc mayerDisc).dynamics k x₂ u‖ ≤
      rk4StabilityPoly (|P.horizon / (N : ℝ)| * L) * ‖x₁ - x₂‖ := by
  rw [rk4Discretize_dynamics, rk4Discretize_dynamics]
  exact norm_rk4Step_sub_le hLip (P.horizon / (N : ℝ)) ((k : ℝ) * (P.horizon / (N : ℝ))) x₁ x₂

end RK4Discretization

end Papers.arxiv_2112_00413

end
