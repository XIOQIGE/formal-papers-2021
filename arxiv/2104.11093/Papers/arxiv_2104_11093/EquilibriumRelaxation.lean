module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lock and Tomas McKelvey,
   "Undiscounted Control Policy Generation for Continuous-Valued Optimal Control by Approximate
   Dynamic Programming", arXiv:2104.11093 (v1), https://arxiv.org/abs/2104.11093. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2104_11093.Defs

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Equilibrium Convergence and Average-Constraint Relaxation

This module formalizes Section III.A (solution convergence and optimal reachable equilibria) and
Section III.B (average-constraint relaxation, Lagrangian weak duality, exactness on the average
constraint set, and parametric setpoint realization) of Lock and McKelvey (`arXiv:2104.11093v1`).

## Main declarations

- **Section III.A — Reachable equilibria and solution convergence**:
  `IsReachableEquilibrium`, `hasLongRunAvg_const_traj`,
  `isFeasibleTrajFrom_of_tendsto`,
  `isFeasibleTrajFrom_and_hasLongRunAvg_of_tendsto`,
  `isFeasibleTrajFrom_const_of_stationary`,
  `mem_feasibleInitSet_of_stationary`,
  `IsOptimalReachableEquilibrium`,
  `IsOptimalReachableEquilibrium.cost_eq`,
  `isReachableEquilibrium_of_equilibriumConvergence`,
  `optimalCost_eq_stageCost_equilibrium`,
  `isOptimalReachableEquilibrium_of_equilibriumConvergence`,
  `optimalCost_eq_optimalReachableEquilibriumCost`,
  `equilibrium_eq_of_isOptimalReachableEquilibrium`,
  `unique_feasible_step_of_uniqueOptimalTraj`,
  `unique_feasible_step_of_stationaryOptimalPolicy`.
- **Section III.B — Average-constraint relaxation**:
  `IsRelaxedFeasibleTrajFrom`,
  `IsFeasibleTrajFrom.isRelaxedFeasibleTrajFrom`,
  `relaxedFeasibleInitSet`, `IsRelaxedOptimalTrajFrom`,
  `IsRelaxedOptimalTrajFrom.cost_eq`, `HasUniqueRelaxedOptimalTraj`,
  `relaxed_weak_duality`, `relaxed_weak_duality_of_optimal`,
  `relaxed_weak_duality_decomp`,
  `isOptimalTrajFrom_of_relaxedOptimal_mem_avgConstraintSet`,
  `optimalCost_eq_of_relaxedOptimal_mem_avgConstraintSet`,
  `isRelaxedOptimalTrajFrom_of_optimal_of_relaxedOptimal_mem_avgConstraintSet`,
  `relaxedOptimal_eq_optimal_of_mem_avgConstraintSet`,
  `feasibleInitSet_subset_relaxedFeasibleInitSet`,
  `not_mem_feasibleInitSet_of_not_mem_relaxed`,
  `not_exists_optimalTrajFrom_of_not_mem_relaxed`,
  `not_hasEquilibriumConvergence_of_relaxed_infeasible`,
  `exists_alpha_optimal_of_relaxedOptimal`,
  `exists_alpha_optimal_of_relaxedOptimal_tendsto`.
- **Intended-domain non-vacuity and sharpness witnesses**:
  `exists_freeControl_setpoint_relaxation_problem`,
  `exists_unique_setpoint_relaxation_problem`.

## Source correspondence

In `paper_rev_arxiv.tex` (`arXiv:2104.11093v1`, lines 304–424):
- `\label{sec:prob-properties}`, `\label{eq:eq_min_reachability}`:
  `IsReachableEquilibrium`, `IsOptimalReachableEquilibrium`,
  `IsOptimalReachableEquilibrium.cost_eq`.
- `\label{thm:eq_conv}`, `\label{eq:eq_conv_contradiction}`:
  `isReachableEquilibrium_of_equilibriumConvergence`,
  `optimalCost_eq_stageCost_equilibrium`,
  `isOptimalReachableEquilibrium_of_equilibriumConvergence`,
  `optimalCost_eq_optimalReachableEquilibriumCost`,
  `equilibrium_eq_of_isOptimalReachableEquilibrium`.
- `\label{subsec:Average-constraint-relaxation}`, `\label{eq:relaxed_prob_constraint}`:
  `IsRelaxedFeasibleTrajFrom`, `relaxedFeasibleInitSet`,
  `IsRelaxedOptimalTrajFrom`, `HasUniqueRelaxedOptimalTraj`.
- `\label{lem:relaxation}`,
  `\label{eq:relaxed-weak-duality-relaxed-2}`: `relaxed_weak_duality`,
  `relaxed_weak_duality_decomp`,
  `isOptimalTrajFrom_of_relaxedOptimal_mem_avgConstraintSet`,
  `isRelaxedOptimalTrajFrom_of_optimal_of_relaxedOptimal_mem_avgConstraintSet`,
  `relaxedOptimal_eq_optimal_of_mem_avgConstraintSet`.
- `\label{thm:relaxed}`, `\label{eq:relaxed_alpha_def}`:
  `feasibleInitSet_subset_relaxedFeasibleInitSet`,
  `not_mem_feasibleInitSet_of_not_mem_relaxed`,
  `not_hasEquilibriumConvergence_of_relaxed_infeasible`,
  `exists_alpha_optimal_of_relaxedOptimal`,
  `exists_alpha_optimal_of_relaxedOptimal_tendsto`.

## Formalization Notes

- **Reachability trajectories in `\label{eq:eq_min_reachability}`**: The shorthand
  `∀ x₀ ∈ F, ∃ (x̄, ū) s.t. lim_{k→∞} (x_k, u_k) = (x, u)` refers to trajectories `(x̄, ū) ∈ S`
  starting from `x₀`; under joint continuity of `f_a` and `f_a(x, u) = α`, convergence to `(x, u)`
  automatically implies `(x̄, ū) ∈ V_α` (`isFeasibleTrajFrom_of_tendsto`).
- **Role of standing uniqueness in `\label{thm:eq_conv}` and
  `\label{lem:relaxation}`**: Cost equality `J^* = J_eq^* = f_c(x_eq, u_eq)` and optimality of
  `(x_eq, u_eq)` hold from `\label{enu:base-assumptions_bounded}` and
  `\label{enu:base-assumptions_feas_unique_eq}` alone, whereas pointwise equality
  `(x_eq, u_eq) = (x_eq^*, u_eq^*)` and trajectory equality `(x̄_R^*, ū_R^*) = (x̄^*, ū^*)` also
  use standing assumption `\label{enu:unique_sol}` (`HasUniqueOptimalTraj`).
- **Cesàro limit `\label{eq:relaxed_alpha_def}` in `\label{enu:relaxed-optimal}`**: Boundedness of
  `f_a` alone does not guarantee existence of the Cesàro limit `α'` along oscillatory sequences in
  `S`; `exists_alpha_optimal_of_relaxedOptimal` takes `HasLongRunAvg` explicitly and
  `exists_alpha_optimal_of_relaxedOptimal_tendsto` discharges it under convergence.
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

/-! ### Section III.A: Reachable equilibria and solution convergence -/

section SolutionConvergence
variable {n m l : ℕ}

/-- Reachable stationary operating point `(x, u)` satisfying fixed-point dynamics `fd x u = x`,
pointwise inequality constraints `g x u ≤ 0`, stage average target `fa x u = α`, and asymptotic
reachability in `trajSetS fd g` from every `x₀ ∈ feasibleInitSet fd g fa α`. -/
def IsReachableEquilibrium (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : Prop :=
  fd x u = x ∧ g x u ≤ 0 ∧ fa x u = α ∧
    ∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ xTraj uTraj,
      xTraj 0 = x₀ ∧ (xTraj, uTraj) ∈ trajSetS fd g ∧
      Filter.Tendsto xTraj Filter.atTop (nhds x) ∧ Filter.Tendsto uTraj Filter.atTop (nhds u)

lemma isReachableEquilibrium_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    IsReachableEquilibrium fd g fa α x u =
      (fd x u = x ∧ g x u ≤ 0 ∧ fa x u = α ∧
        ∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ xTraj uTraj,
          xTraj 0 = x₀ ∧ (xTraj, uTraj) ∈ trajSetS fd g ∧
          Filter.Tendsto xTraj Filter.atTop (nhds x) ∧
          Filter.Tendsto uTraj Filter.atTop (nhds u)) := rfl

@[simp, grind =] lemma isReachableEquilibrium_iff {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ} :
    IsReachableEquilibrium fd g fa α x u ↔
      fd x u = x ∧ g x u ≤ 0 ∧ fa x u = α ∧
        ∀ x₀ ∈ feasibleInitSet fd g fa α, ∃ xTraj uTraj,
          xTraj 0 = x₀ ∧ (xTraj, uTraj) ∈ trajSetS fd g ∧
          Filter.Tendsto xTraj Filter.atTop (nhds x) ∧
          Filter.Tendsto uTraj Filter.atTop (nhds u) := Iff.rfl

/-- Any stage function `f` evaluated along a constant trajectory `(fun _ ↦ x, fun _ ↦ u)` has
long-run Cesàro average `f x u`. -/
theorem hasLongRunAvg_const_traj (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : HasLongRunAvg f (fun _ ↦ x) (fun _ ↦ u) (f x u) :=
  hasLongRunAvg_of_tendsto_stage tendsto_const_nhds

/-- Under joint continuity of `fa`, any trajectory `(xTraj, uTraj) ∈ trajSetS fd g` starting at
`x₀` and converging to `(x, u)` with `fa x u = α` satisfies
`IsFeasibleTrajFrom fd g fa α x₀ xTraj uTraj`. -/
theorem isFeasibleTrajFrom_of_tendsto {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x₀ x : Fin n → ℝ} {u : Fin m → ℝ} {xTraj : ℕ → Fin n → ℝ} {uTraj : ℕ → Fin m → ℝ}
    (hfa : Continuous (Function.uncurry fa)) (hx₀ : xTraj 0 = x₀)
    (hS : (xTraj, uTraj) ∈ trajSetS fd g) (hx : Filter.Tendsto xTraj Filter.atTop (nhds x))
    (hu : Filter.Tendsto uTraj Filter.atTop (nhds u)) (hα : fa x u = α) :
    IsFeasibleTrajFrom fd g fa α x₀ xTraj uTraj := by
  rw [isFeasibleTrajFrom_iff, mem_avgConstraintSet_iff, ← hα]
  exact ⟨hx₀, hS, hasLongRunAvg_of_tendsto hfa hx hu⟩

/-- Under joint continuity of `fc` and `fa`, any trajectory `(xTraj, uTraj) ∈ trajSetS fd g`
starting at `x₀` and converging to `(x, u)` with `fa x u = α` is base-feasible from `x₀` and
achieves long-run Cesàro cost `fc x u`. -/
theorem isFeasibleTrajFrom_and_hasLongRunAvg_of_tendsto
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ} {x₀ x : Fin n → ℝ} {u : Fin m → ℝ}
    {xTraj : ℕ → Fin n → ℝ} {uTraj : ℕ → Fin m → ℝ}
    (hfc : Continuous (Function.uncurry fc)) (hfa : Continuous (Function.uncurry fa))
    (hx₀ : xTraj 0 = x₀) (hS : (xTraj, uTraj) ∈ trajSetS fd g)
    (hx : Filter.Tendsto xTraj Filter.atTop (nhds x))
    (hu : Filter.Tendsto uTraj Filter.atTop (nhds u)) (hα : fa x u = α) :
    IsFeasibleTrajFrom fd g fa α x₀ xTraj uTraj ∧ HasLongRunAvg fc xTraj uTraj (fc x u) :=
  ⟨isFeasibleTrajFrom_of_tendsto hfa hx₀ hS hx hu hα, hasLongRunAvg_of_tendsto hfc hx hu⟩

/-- At any stationary pair `(x, u)` satisfying `fd x u = x`, `g x u ≤ 0`, and `fa x u = α`, the
constant trajectory `(fun _ ↦ x, fun _ ↦ u)` is base-feasible from `x` and has long-run cost
`fc x u`. -/
theorem isFeasibleTrajFrom_const_of_stationary (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hfd : fd x u = x) (hg : g x u ≤ 0) (hfa : fa x u = α) :
    IsFeasibleTrajFrom fd g fa α x (fun _ ↦ x) (fun _ ↦ u) ∧
      HasLongRunAvg fc (fun _ ↦ x) (fun _ ↦ u) (fc x u) := by
  refine ⟨?_, hasLongRunAvg_const_traj fc x u⟩
  rw [isFeasibleTrajFrom_iff, mem_trajSetS_iff, isDynamicsTrajectory_iff, mem_avgConstraintSet_iff,
    ← hfa]
  exact ⟨rfl, ⟨fun _ ↦ hg, fun _ ↦ hfd.symm⟩, hasLongRunAvg_const_traj fa x u⟩

/-- Any stationary state `x` admitting a control `u` with `fd x u = x`, `g x u ≤ 0`, and
`fa x u = α` belongs to `feasibleInitSet fd g fa α`. -/
theorem mem_feasibleInitSet_of_stationary {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ} (hfd : fd x u = x) (hg : g x u ≤ 0) (hfa : fa x u = α) :
    x ∈ feasibleInitSet fd g fa α :=
  mem_feasibleInitSet_iff.mpr
    ⟨fun _ ↦ x, fun _ ↦ u, (isFeasibleTrajFrom_const_of_stationary (fun _ _ ↦ 0) hfd hg hfa).1⟩

/-- The state component of any reachable equilibrium belongs to `feasibleInitSet fd g fa α`. -/
theorem IsReachableEquilibrium.mem_feasibleInitSet {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {α : ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ} (h : IsReachableEquilibrium fd g fa α x u) :
    x ∈ feasibleInitSet fd g fa α := by
  rw [isReachableEquilibrium_iff] at h; exact mem_feasibleInitSet_of_stationary h.1 h.2.1 h.2.2.1

/-- Optimal reachable equilibrium operating point `(xEqStar, uEqStar)` with optimal equilibrium
stage cost `JEqStar`, minimizing `fc x u` over all reachable equilibria `(x, u)`. -/
def IsOptimalReachableEquilibrium (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (xEqStar : Fin n → ℝ) (uEqStar : Fin m → ℝ) (JEqStar : ℝ) : Prop :=
  IsReachableEquilibrium fd g fa α xEqStar uEqStar ∧ fc xEqStar uEqStar = JEqStar ∧
    ∀ x u, IsReachableEquilibrium fd g fa α x u → JEqStar ≤ fc x u

lemma isOptimalReachableEquilibrium_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (xEqStar : Fin n → ℝ) (uEqStar : Fin m → ℝ) (JEqStar : ℝ) :
    IsOptimalReachableEquilibrium fc fd g fa α xEqStar uEqStar JEqStar =
      (IsReachableEquilibrium fd g fa α xEqStar uEqStar ∧ fc xEqStar uEqStar = JEqStar ∧
        ∀ x u, IsReachableEquilibrium fd g fa α x u → JEqStar ≤ fc x u) := rfl

@[simp, grind =] lemma isOptimalReachableEquilibrium_iff
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α : ℝ} {xEqStar : Fin n → ℝ} {uEqStar : Fin m → ℝ} {JEqStar : ℝ} :
    IsOptimalReachableEquilibrium fc fd g fa α xEqStar uEqStar JEqStar ↔
      IsReachableEquilibrium fd g fa α xEqStar uEqStar ∧ fc xEqStar uEqStar = JEqStar ∧
        ∀ x u, IsReachableEquilibrium fd g fa α x u → JEqStar ≤ fc x u := Iff.rfl

/-- Any two optimal reachable equilibria achieve identical optimal equilibrium cost. -/
theorem IsOptimalReachableEquilibrium.cost_eq {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α : ℝ} {x₁ x₂ : Fin n → ℝ} {u₁ u₂ : Fin m → ℝ} {J₁ J₂ : ℝ}
    (h₁ : IsOptimalReachableEquilibrium fc fd g fa α x₁ u₁ J₁)
    (h₂ : IsOptimalReachableEquilibrium fc fd g fa α x₂ u₂ J₂) : J₁ = J₂ :=
  le_antisymm (h₂.2.1 ▸ h₁.2.2 x₂ u₂ h₂.1) (h₁.2.1 ▸ h₂.2.2 x₁ u₁ h₁.1)

/-- Under continuity and boundedness of `(fc, fd, g, fa)` and equilibrium convergence to
`(xEq, uEq)`, the limit pair `(xEq, uEq)` is a reachable stationary equilibrium satisfying
`fd xEq uEq = xEq`, `g xEq uEq ≤ 0`, and `fa xEq uEq = α`. -/
theorem isReachableEquilibrium_of_equilibriumConvergence
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ}
    (hcb : IsContBoundedProblem fc fd g fa)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq) :
    IsReachableEquilibrium fd g fa α xEq uEq := by
  obtain ⟨_, hfd_cb, hg_cb, hfa_cb⟩ := isContBoundedProblem_iff.mp hcb
  rw [isContBoundedFun2_iff] at hfd_cb hg_cb hfa_cb
  obtain ⟨xOpt, uOpt, _, ⟨x₀, hx₀⟩, hOpt, _⟩ := hasEquilibriumConvergence_iff.mp heq
  obtain ⟨hopt₀, hx_lim, hu_lim⟩ := hOpt x₀ hx₀
  obtain ⟨_, hS₀, hV₀⟩ := isFeasibleTrajFrom_iff.mp (isOptimalTrajFrom_iff.mp hopt₀).1
  rw [mem_trajSetS_iff, isDynamicsTrajectory_iff] at hS₀; obtain ⟨hg₀, hdyn₀⟩ := hS₀
  rw [mem_avgConstraintSet_iff] at hV₀
  refine ⟨?_, ?_, (hasLongRunAvg_of_tendsto hfa_cb.1 hx_lim hu_lim).unique hV₀, fun y₀ hy₀ ↦ ?_⟩
  · have hshift := hx_lim.comp (Filter.tendsto_add_atTop_nat 1)
    have hmap : Filter.Tendsto (fun k ↦ fd (xOpt x₀ k) (uOpt x₀ k))
        Filter.atTop (nhds (fd xEq uEq)) :=
      (hfd_cb.1.tendsto (xEq, uEq)).comp (hx_lim.prodMk_nhds hu_lim)
    rw [← funext hdyn₀] at hmap; exact tendsto_nhds_unique hmap hshift
  · intro i
    have hgi :=
      (((continuous_apply i).comp hg_cb.1).tendsto (xEq, uEq)).comp (hx_lim.prodMk_nhds hu_lim)
    exact le_of_tendsto' hgi fun k ↦ hg₀ k i
  · obtain ⟨hopt_y, hy_x, hy_u⟩ := hOpt y₀ hy₀
    have hfeas_y := isFeasibleTrajFrom_iff.mp (isOptimalTrajFrom_iff.mp hopt_y).1
    exact ⟨xOpt y₀, uOpt y₀, hfeas_y.1, hfeas_y.2.1, hy_x, hy_u⟩

/-- Under continuity and boundedness of `(fc, fd, g, fa)` and equilibrium convergence to
`(xEq, uEq)`, every optimal trajectory from any initial state `x₀` has optimal long-run average
cost equal to `fc xEq uEq`, independent of `x₀`. -/
theorem optimalCost_eq_stageCost_equilibrium {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α : ℝ} {xEq x₀ : Fin n → ℝ} {uEq : Fin m → ℝ}
    {xStar : ℕ → Fin n → ℝ} {uStar : ℕ → Fin m → ℝ} {JStar : ℝ}
    (hcb : IsContBoundedProblem fc fd g fa)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq)
    (hopt : IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar) : JStar = fc xEq uEq := by
  have hfc_cont := (isContBoundedFun2_iff.mp (isContBoundedProblem_iff.mp hcb).1).1
  obtain ⟨xOpt, uOpt, _, _, hOpt, _⟩ := hasEquilibriumConvergence_iff.mp heq
  have hx₀ := mem_feasibleInitSet_iff.mpr ⟨xStar, uStar, (isOptimalTrajFrom_iff.mp hopt).1⟩
  obtain ⟨hopt₀, hx_lim, hu_lim⟩ := hOpt x₀ hx₀
  have havg_eq := hasLongRunAvg_of_tendsto hfc_cont hx_lim hu_lim
  exact (hopt.cost_eq hopt₀).trans (((isOptimalTrajFrom_iff.mp hopt₀).2.1).unique havg_eq)

/-- Under continuity and boundedness of `(fc, fd, g, fa)` and equilibrium convergence to
`(xEq, uEq)`, the equilibrium `(xEq, uEq)` is an optimal reachable equilibrium with optimal stage
cost `fc xEq uEq`. -/
theorem isOptimalReachableEquilibrium_of_equilibriumConvergence
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ}
    (hcb : IsContBoundedProblem fc fd g fa)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq) :
    IsOptimalReachableEquilibrium fc fd g fa α xEq uEq (fc xEq uEq) := by
  refine ⟨isReachableEquilibrium_of_equilibriumConvergence hcb heq, rfl, fun x u hreach ↦ ?_⟩
  have hfc_cont := (isContBoundedFun2_iff.mp (isContBoundedProblem_iff.mp hcb).1).1
  have hfa_cont := (isContBoundedFun2_iff.mp (isContBoundedProblem_iff.mp hcb).2.2.2).1
  obtain ⟨xOpt, uOpt, JOpt, ⟨x₀, hx₀⟩, hOpt, _⟩ := hasEquilibriumConvergence_iff.mp heq
  obtain ⟨hopt₀, _, _⟩ := hOpt x₀ hx₀
  have hJ₀ := optimalCost_eq_stageCost_equilibrium hcb heq hopt₀
  obtain ⟨_, _, hα, hreach_all⟩ := isReachableEquilibrium_iff.mp hreach
  obtain ⟨xTraj, uTraj, hxTraj0, hSTraj, hx_lim, hu_lim⟩ := hreach_all x₀ hx₀
  obtain ⟨hfeas, havg⟩ := isFeasibleTrajFrom_and_hasLongRunAvg_of_tendsto hfc_cont hfa_cont
    hxTraj0 hSTraj hx_lim hu_lim hα
  exact hJ₀ ▸ (isOptimalTrajFrom_iff.mp hopt₀).2.2 xTraj uTraj (fc x u) hfeas havg

/-- Under continuity and boundedness of `(fc, fd, g, fa)` and equilibrium convergence, the optimal
infinite-horizon trajectory cost `JStar` from any feasible initial condition coincides with the
optimal reachable equilibrium cost `JEqStar`. -/
theorem optimalCost_eq_optimalReachableEquilibriumCost
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α JStar JEqStar : ℝ} {xEq xEqStar x₀ : Fin n → ℝ} {uEq uEqStar : Fin m → ℝ}
    {xStar : ℕ → Fin n → ℝ} {uStar : ℕ → Fin m → ℝ}
    (hcb : IsContBoundedProblem fc fd g fa)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq)
    (hopt : IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar)
    (heqStar : IsOptimalReachableEquilibrium fc fd g fa α xEqStar uEqStar JEqStar) :
    JStar = JEqStar :=
  (optimalCost_eq_stageCost_equilibrium hcb heq hopt).trans
    ((isOptimalReachableEquilibrium_of_equilibriumConvergence hcb heq).cost_eq heqStar)

/-- Full solution-convergence theorem: under continuity and boundedness of `(fc, fd, g, fa)`,
uniqueness of optimal trajectories, and equilibrium convergence to `(xEq, uEq)`, any optimal
reachable equilibrium `(xEqStar, uEqStar)` with optimal equilibrium cost `JEqStar` satisfies
`JEqStar = fc xEq uEq`, `xEq = xEqStar`, and `uEq = uEqStar`. -/
theorem equilibrium_eq_of_isOptimalReachableEquilibrium
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α JEqStar : ℝ} {xEq xEqStar : Fin n → ℝ} {uEq uEqStar : Fin m → ℝ}
    (hcb : IsContBoundedProblem fc fd g fa) (huniq : HasUniqueOptimalTraj fc fd g fa α)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq)
    (heqStar : IsOptimalReachableEquilibrium fc fd g fa α xEqStar uEqStar JEqStar) :
    JEqStar = fc xEq uEq ∧ xEq = xEqStar ∧ uEq = uEqStar := by
  have hJ := heqStar.cost_eq (isOptimalReachableEquilibrium_of_equilibriumConvergence hcb heq)
  have hfc_cont := (isContBoundedFun2_iff.mp (isContBoundedProblem_iff.mp hcb).1).1
  have hfa_cont := (isContBoundedFun2_iff.mp (isContBoundedProblem_iff.mp hcb).2.2.2).1
  obtain ⟨xOpt, uOpt, JOpt, ⟨x₀, hx₀⟩, hOpt, _⟩ := hasEquilibriumConvergence_iff.mp heq
  obtain ⟨hopt₀, hx₀_lim, hu₀_lim⟩ := hOpt x₀ hx₀
  have hJ₀ := optimalCost_eq_stageCost_equilibrium hcb heq hopt₀
  obtain ⟨hreach, hfc_star, _⟩ := isOptimalReachableEquilibrium_iff.mp heqStar
  obtain ⟨_, _, hα_star, hreach_all⟩ := isReachableEquilibrium_iff.mp hreach
  obtain ⟨x', u', hx'0, hS', hx'_lim, hu'_lim⟩ := hreach_all x₀ hx₀
  obtain ⟨hfeas', havg'⟩ := isFeasibleTrajFrom_and_hasLongRunAvg_of_tendsto hfc_cont hfa_cont
    hx'0 hS' hx'_lim hu'_lim hα_star
  have hcost' : fc xEqStar uEqStar = JOpt x₀ := (hfc_star.trans hJ).trans hJ₀.symm
  have hopt' := isOptimalTrajFrom_iff.mpr
    ⟨hfeas', hcost' ▸ havg', (isOptimalTrajFrom_iff.mp hopt₀).2.2⟩
  obtain ⟨_, _, _, _, huniq₀⟩ := (hasUniqueOptimalTraj_iff.mp huniq) x₀ hx₀
  obtain ⟨hxOpt_eq, huOpt_eq⟩ := huniq₀ (xOpt x₀) (uOpt x₀) (JOpt x₀) hopt₀
  obtain ⟨hx'_eq, hu'_eq⟩ := huniq₀ x' u' (JOpt x₀) hopt'
  rw [hx'_eq.trans hxOpt_eq.symm] at hx'_lim; rw [hu'_eq.trans huOpt_eq.symm] at hu'_lim
  exact ⟨hJ, tendsto_nhds_unique hx₀_lim hx'_lim, tendsto_nhds_unique hu₀_lim hu'_lim⟩

/-- One-step uniqueness consequence of undiscounted Cesàro optimality: under continuity and
boundedness of `(fc, fd, g, fa)`, trajectory uniqueness, and equilibrium convergence, every
one-step admissible control `u₀` at `x₀` satisfying `g x₀ u₀ ≤ 0` and
`fd x₀ u₀ ∈ feasibleInitSet fd g fa α` coincides with the initial optimal control `uStar 0`. -/
theorem unique_feasible_step_of_uniqueOptimalTraj
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α JStar : ℝ} {xEq x₀ : Fin n → ℝ} {uEq u₀ : Fin m → ℝ}
    {xStar : ℕ → Fin n → ℝ} {uStar : ℕ → Fin m → ℝ}
    (hcb : IsContBoundedProblem fc fd g fa) (huniq : HasUniqueOptimalTraj fc fd g fa α)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq)
    (hopt : IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar)
    (hg₀ : g x₀ u₀ ≤ 0) (hfd₀ : fd x₀ u₀ ∈ feasibleInitSet fd g fa α) :
    u₀ = uStar 0 := by
  obtain ⟨xOpt, uOpt, JOpt, _, hOpt, _⟩ := hasEquilibriumConvergence_iff.mp heq
  obtain ⟨hopt₁, _, _⟩ := hOpt (fd x₀ u₀) hfd₀
  have hJ₁ : JOpt (fd x₀ u₀) = JStar :=
    (optimalCost_eq_stageCost_equilibrium hcb heq hopt₁).trans
      (optimalCost_eq_stageCost_equilibrium hcb heq hopt).symm
  obtain ⟨hfeas₁, havg₁, _⟩ := isOptimalTrajFrom_iff.mp hopt₁
  have hopt_cons : IsOptimalTrajFrom fc fd g fa α x₀
      (fun k ↦ Nat.casesOn k x₀ (xOpt (fd x₀ u₀)))
      (fun k ↦ Nat.casesOn k u₀ (uOpt (fd x₀ u₀))) JStar :=
    isOptimalTrajFrom_iff.mpr ⟨isFeasibleTrajFrom_cons hg₀ rfl hfeas₁,
      (hasLongRunAvg_cons_iff x₀ u₀).mpr (hJ₁ ▸ havg₁), (isOptimalTrajFrom_iff.mp hopt).2.2⟩
  have hx₀ := mem_feasibleInitSet_iff.mpr ⟨xStar, uStar, (isOptimalTrajFrom_iff.mp hopt).1⟩
  obtain ⟨_, _, _, _, huniq₀⟩ := (hasUniqueOptimalTraj_iff.mp huniq) x₀ hx₀
  exact congr_fun (((huniq₀ _ _ JStar hopt_cons).2).trans (huniq₀ xStar uStar JStar hopt).2.symm) 0

/-- Stationary-policy specialization of `unique_feasible_step_of_uniqueOptimalTraj`:
for every `x₀ ∈ feasibleInitSet fd g fa α`, any control `u₀` with `g x₀ u₀ ≤ 0` and
`fd x₀ u₀ ∈ feasibleInitSet fd g fa α` equals `μStar x₀`. -/
theorem unique_feasible_step_of_stationaryOptimalPolicy
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α : ℝ} {xEq x₀ : Fin n → ℝ} {uEq u₀ : Fin m → ℝ} {μStar : (Fin n → ℝ) → (Fin m → ℝ)}
    (hcb : IsContBoundedProblem fc fd g fa) (huniq : HasUniqueOptimalTraj fc fd g fa α)
    (hstat : IsStationaryOptimalPolicy fc fd g fa α μStar)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq) (hx₀ : x₀ ∈ feasibleInitSet fd g fa α)
    (hg₀ : g x₀ u₀ ≤ 0) (hfd₀ : fd x₀ u₀ ∈ feasibleInitSet fd g fa α) : u₀ = μStar x₀ := by
  obtain ⟨_, hopt⟩ := (isStationaryOptimalPolicy_iff.mp hstat) x₀ hx₀
  simpa [closedLoopState_zero] using
    unique_feasible_step_of_uniqueOptimalTraj hcb huniq heq hopt hg₀ hfd₀

end SolutionConvergence

/-! ### Section III.B: Average-constraint relaxation -/

section AverageConstraintRelaxation
variable {n m l : ℕ}

/-- Predicate asserting that `(xR, uR)` is a feasible trajectory from `x₀` for the average-relaxed
problem, satisfying `xR 0 = x₀` and `(xR, uR) ∈ trajSetS fd g`. -/
def IsRelaxedFeasibleTrajFrom (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (x₀ : Fin n → ℝ) (xR : ℕ → Fin n → ℝ) (uR : ℕ → Fin m → ℝ) : Prop :=
  xR 0 = x₀ ∧ (xR, uR) ∈ trajSetS fd g

lemma isRelaxedFeasibleTrajFrom_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (x₀ : Fin n → ℝ) (xR : ℕ → Fin n → ℝ) (uR : ℕ → Fin m → ℝ) :
    IsRelaxedFeasibleTrajFrom fd g x₀ xR uR = (xR 0 = x₀ ∧ (xR, uR) ∈ trajSetS fd g) := rfl

@[simp, grind =] lemma isRelaxedFeasibleTrajFrom_iff
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {x₀ : Fin n → ℝ} {xR : ℕ → Fin n → ℝ} {uR : ℕ → Fin m → ℝ} :
    IsRelaxedFeasibleTrajFrom fd g x₀ xR uR ↔ xR 0 = x₀ ∧ (xR, uR) ∈ trajSetS fd g := Iff.rfl

/-- Shifting a relaxed-feasible trajectory forward by `d` samples yields a trajectory
relaxed-feasible from `xR d`. -/
theorem isRelaxedFeasibleTrajFrom_shift {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {x₀ : Fin n → ℝ} {xR : ℕ → Fin n → ℝ} {uR : ℕ → Fin m → ℝ}
    (h : IsRelaxedFeasibleTrajFrom fd g x₀ xR uR) (d : ℕ) :
    IsRelaxedFeasibleTrajFrom fd g (xR d) (fun k ↦ xR (k + d)) (fun k ↦ uR (k + d)) :=
  ⟨by simp, shift_mem_trajSetS h.2 d⟩

/-- Prepending a feasible one-step transition `(x₀, u₀)` to a trajectory relaxed-feasible from
`fd x₀ u₀` yields a trajectory relaxed-feasible from `x₀`. -/
theorem isRelaxedFeasibleTrajFrom_cons {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {x₀ x₁ : Fin n → ℝ} {u₀ : Fin m → ℝ} {xR : ℕ → Fin n → ℝ} {uR : ℕ → Fin m → ℝ}
    (hg₀ : g x₀ u₀ ≤ 0) (hfd₀ : fd x₀ u₀ = x₁) (h : IsRelaxedFeasibleTrajFrom fd g x₁ xR uR) :
    IsRelaxedFeasibleTrajFrom fd g x₀
      (fun k ↦ Nat.casesOn k x₀ xR) (fun k ↦ Nat.casesOn k u₀ uR) :=
  ⟨rfl, cons_mem_trajSetS hg₀ (hfd₀.trans h.1.symm) h.2⟩

/-- Every trajectory feasible for the average-constrained base problem from `x₀` is feasible for
the relaxed problem from `x₀`. -/
theorem IsFeasibleTrajFrom.isRelaxedFeasibleTrajFrom
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ}
    {x₀ : Fin n → ℝ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (h : IsFeasibleTrajFrom fd g fa α x₀ x u) : IsRelaxedFeasibleTrajFrom fd g x₀ x u := by
  rw [isFeasibleTrajFrom_iff] at h; exact ⟨h.1, h.2.1⟩

/-- Base feasibility decomposes into relaxed feasibility together with membership in
`avgConstraintSet fa α`. -/
theorem isFeasibleTrajFrom_iff_isRelaxedFeasibleTrajFrom_and_mem_avgConstraintSet
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ}
    {x₀ : Fin n → ℝ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} :
    IsFeasibleTrajFrom fd g fa α x₀ x u ↔
      IsRelaxedFeasibleTrajFrom fd g x₀ x u ∧ (x, u) ∈ avgConstraintSet fa α := by
  rw [isFeasibleTrajFrom_iff, isRelaxedFeasibleTrajFrom_iff, and_assoc]

/-- Set of initial states `x₀ ∈ ℝⁿ` admitting at least one relaxed-feasible trajectory. -/
def relaxedFeasibleInitSet (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) : Set (Fin n → ℝ) :=
  { x₀ | ∃ xR uR, IsRelaxedFeasibleTrajFrom fd g x₀ xR uR }

lemma relaxedFeasibleInitSet_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) :
    relaxedFeasibleInitSet fd g = { x₀ | ∃ xR uR, IsRelaxedFeasibleTrajFrom fd g x₀ xR uR } := rfl

@[simp, grind =] lemma mem_relaxedFeasibleInitSet_iff
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {x₀ : Fin n → ℝ} :
    x₀ ∈ relaxedFeasibleInitSet fd g ↔ ∃ xR uR, IsRelaxedFeasibleTrajFrom fd g x₀ xR uR := Iff.rfl

/-- Every state `xR k` visited along a relaxed-feasible trajectory belongs to
`relaxedFeasibleInitSet fd g`. -/
theorem mem_relaxedFeasibleInitSet_of_isRelaxedFeasibleTrajFrom
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {x₀ : Fin n → ℝ} {xR : ℕ → Fin n → ℝ} {uR : ℕ → Fin m → ℝ}
    (h : IsRelaxedFeasibleTrajFrom fd g x₀ xR uR) (k : ℕ) : xR k ∈ relaxedFeasibleInitSet fd g :=
  ⟨_, _, isRelaxedFeasibleTrajFrom_shift h k⟩

/-- Predicate asserting that `(xRStar, uRStar)` is an optimal infinite-horizon trajectory from
`x₀` for the average-relaxed problem at parameter `lam`, with optimal relaxed long-run cost
`JRStar`. -/
def IsRelaxedOptimalTrajFrom (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (lam : ℝ) (x₀ : Fin n → ℝ) (xRStar : ℕ → Fin n → ℝ) (uRStar : ℕ → Fin m → ℝ)
    (JRStar : ℝ) : Prop :=
  IsRelaxedFeasibleTrajFrom fd g x₀ xRStar uRStar ∧
    HasLongRunAvg (relaxedStageCost fc fa lam) xRStar uRStar JRStar ∧
    ∀ xR uR cR, IsRelaxedFeasibleTrajFrom fd g x₀ xR uR →
      HasLongRunAvg (relaxedStageCost fc fa lam) xR uR cR → JRStar ≤ cR

lemma isRelaxedOptimalTrajFrom_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (lam : ℝ) (x₀ : Fin n → ℝ) (xRStar : ℕ → Fin n → ℝ) (uRStar : ℕ → Fin m → ℝ) (JRStar : ℝ) :
    IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar =
      (IsRelaxedFeasibleTrajFrom fd g x₀ xRStar uRStar ∧
        HasLongRunAvg (relaxedStageCost fc fa lam) xRStar uRStar JRStar ∧
        ∀ xR uR cR, IsRelaxedFeasibleTrajFrom fd g x₀ xR uR →
          HasLongRunAvg (relaxedStageCost fc fa lam) xR uR cR → JRStar ≤ cR) := rfl

lemma isRelaxedOptimalTrajFrom_iff {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {lam : ℝ} {x₀ : Fin n → ℝ} {xRStar : ℕ → Fin n → ℝ} {uRStar : ℕ → Fin m → ℝ} {JRStar : ℝ} :
    IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar ↔
      IsRelaxedFeasibleTrajFrom fd g x₀ xRStar uRStar ∧
        HasLongRunAvg (relaxedStageCost fc fa lam) xRStar uRStar JRStar ∧
        ∀ xR uR cR, IsRelaxedFeasibleTrajFrom fd g x₀ xR uR →
          HasLongRunAvg (relaxedStageCost fc fa lam) xR uR cR → JRStar ≤ cR := Iff.rfl

/-- Any two optimal trajectories of the relaxed problem from the same initial state `x₀` at
parameter `lam` achieve equal optimal relaxed long-run average cost. -/
theorem IsRelaxedOptimalTrajFrom.cost_eq {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {lam : ℝ} {x₀ : Fin n → ℝ} {x₁ x₂ : ℕ → Fin n → ℝ} {u₁ u₂ : ℕ → Fin m → ℝ} {J₁ J₂ : ℝ}
    (h₁ : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ x₁ u₁ J₁)
    (h₂ : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ x₂ u₂ J₂) : J₁ = J₂ :=
  le_antisymm (h₁.2.2 x₂ u₂ J₂ h₂.1 h₂.2.1) (h₂.2.2 x₁ u₁ J₁ h₁.1 h₁.2.1)

/-- Existence and uniqueness of the optimal trajectory `(xRStar, uRStar)` for the relaxed problem
from initial condition `x₀` at parameter `lam`. -/
def HasUniqueRelaxedOptimalTraj (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ) (x₀ : Fin n → ℝ) : Prop :=
  ∃ xRStar uRStar JRStar, IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar ∧
    ∀ xR' uR' JR', IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xR' uR' JR' →
      xR' = xRStar ∧ uR' = uRStar

lemma hasUniqueRelaxedOptimalTraj_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ) (x₀ : Fin n → ℝ) :
    HasUniqueRelaxedOptimalTraj fc fd g fa lam x₀ =
      (∃ xRStar uRStar JRStar, IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar ∧
        ∀ xR' uR' JR', IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xR' uR' JR' →
          xR' = xRStar ∧ uR' = uRStar) := rfl

lemma hasUniqueRelaxedOptimalTraj_iff {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {lam : ℝ} {x₀ : Fin n → ℝ} :
    HasUniqueRelaxedOptimalTraj fc fd g fa lam x₀ ↔
      ∃ xRStar uRStar JRStar, IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar ∧
        ∀ xR' uR' JR', IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xR' uR' JR' →
          xR' = xRStar ∧ uR' = uRStar := Iff.rfl

/-- Lagrangian weak duality for the average-relaxed infinite-horizon problem: for any base-feasible
trajectory `(x, u)` from `x₀` with long-run base cost `J` and any optimal relaxed trajectory
`(xRStar, uRStar)` from `x₀` with relaxed cost `JRStar`, `JRStar - lam * α ≤ J`. -/
theorem relaxed_weak_duality {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α lam J JRStar : ℝ} {x₀ : Fin n → ℝ} {x xRStar : ℕ → Fin n → ℝ} {u uRStar : ℕ → Fin m → ℝ}
    (hfeas : IsFeasibleTrajFrom fd g fa α x₀ x u) (hJ : HasLongRunAvg fc x u J)
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar) :
    JRStar - lam * α ≤ J := by
  have hfa := mem_avgConstraintSet_iff.mp (isFeasibleTrajFrom_iff.mp hfeas).2.2
  have hJR := (hasLongRunAvg_relaxedStageCost_iff (lam := lam) hfa).mpr hJ
  have hle := hRopt.2.2 x u (J + lam * α) hfeas.isRelaxedFeasibleTrajFrom hJR
  linarith

/-- Specialization of `relaxed_weak_duality` comparing the optimal relaxed cost
`JRStar` directly against an optimal base trajectory cost `JStar`. -/
theorem relaxed_weak_duality_of_optimal {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α lam JStar JRStar : ℝ} {x₀ : Fin n → ℝ}
    {xStar xRStar : ℕ → Fin n → ℝ} {uStar uRStar : ℕ → Fin m → ℝ}
    (hopt : IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar)
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar) :
    JRStar - lam * α ≤ JStar := by
  rw [isOptimalTrajFrom_iff] at hopt; exact relaxed_weak_duality hopt.1 hopt.2.1 hRopt

/-- Decomposed Lagrangian weak duality: when `(xRStar, uRStar)` has separate long-run base cost
`JRBase` and stage-constraint average `αR`, `JRBase + lam * (αR - α) = JRStar - lam * α ≤ J`. -/
theorem relaxed_weak_duality_decomp {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {α lam J JRStar JRBase αR : ℝ} {x₀ : Fin n → ℝ}
    {x xRStar : ℕ → Fin n → ℝ} {u uRStar : ℕ → Fin m → ℝ}
    (hfeas : IsFeasibleTrajFrom fd g fa α x₀ x u) (hJ : HasLongRunAvg fc x u J)
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar)
    (hJRBase : HasLongRunAvg fc xRStar uRStar JRBase)
    (hαR : HasLongRunAvg fa xRStar uRStar αR) :
    JRBase + lam * (αR - α) = JRStar - lam * α ∧ JRStar - lam * α ≤ J := by
  have heq := ((hasLongRunAvg_relaxedStageCost_iff (lam := lam) hαR).mpr hJRBase).unique hRopt.2.1
  exact ⟨by linarith, relaxed_weak_duality hfeas hJ hRopt⟩

/-- Exactness of average-constraint relaxation: if an optimal relaxed trajectory `(xRStar, uRStar)`
for parameter `lam` belongs to `avgConstraintSet fa α`, then it is optimal for the
average-constrained base problem from `x₀` with optimal base cost `JRStar - lam * α`. -/
theorem isOptimalTrajFrom_of_relaxedOptimal_mem_avgConstraintSet
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α lam JRStar : ℝ} {x₀ : Fin n → ℝ}
    {xRStar : ℕ → Fin n → ℝ} {uRStar : ℕ → Fin m → ℝ}
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar)
    (havg : (xRStar, uRStar) ∈ avgConstraintSet fa α) :
    IsOptimalTrajFrom fc fd g fa α x₀ xRStar uRStar (JRStar - lam * α) := by
  have hfeas :=
    isFeasibleTrajFrom_iff_isRelaxedFeasibleTrajFrom_and_mem_avgConstraintSet.mpr ⟨hRopt.1, havg⟩
  have hfa := mem_avgConstraintSet_iff.mp havg
  have hfc := (hasLongRunAvg_relaxedStageCost_iff (lam := lam) hfa).mp
    ((sub_add_cancel JRStar (lam * α)).symm ▸ hRopt.2.1)
  exact isOptimalTrajFrom_iff.mpr ⟨hfeas, hfc, fun _ _ _ hx hc ↦ relaxed_weak_duality hx hc hRopt⟩

/-- Zero duality gap on `avgConstraintSet fa α`: whenever an optimal relaxed trajectory
`(xRStar, uRStar)` lies in `avgConstraintSet fa α`, every optimal base trajectory from `x₀` has
cost `JStar = JRStar - lam * α`. -/
theorem optimalCost_eq_of_relaxedOptimal_mem_avgConstraintSet
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α lam JStar JRStar : ℝ} {x₀ : Fin n → ℝ}
    {xStar xRStar : ℕ → Fin n → ℝ} {uStar uRStar : ℕ → Fin m → ℝ}
    (hopt : IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar)
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar)
    (havg : (xRStar, uRStar) ∈ avgConstraintSet fa α) : JStar = JRStar - lam * α :=
  hopt.cost_eq (isOptimalTrajFrom_of_relaxedOptimal_mem_avgConstraintSet hRopt havg)

/-- Converse argmin inclusion under zero duality gap: if some optimal relaxed trajectory from `x₀`
lies in `avgConstraintSet fa α`, then every optimal base trajectory `(xStar, uStar)` from `x₀` also
minimizes the relaxed problem from `x₀` with relaxed cost `JRStar`. -/
theorem isRelaxedOptimalTrajFrom_of_optimal_of_relaxedOptimal_mem_avgConstraintSet
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α lam JStar JRStar : ℝ} {x₀ : Fin n → ℝ}
    {xStar xRStar : ℕ → Fin n → ℝ} {uStar uRStar : ℕ → Fin m → ℝ}
    (hopt : IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar)
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar)
    (havg : (xRStar, uRStar) ∈ avgConstraintSet fa α) :
    IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xStar uStar JRStar := by
  have hJ := optimalCost_eq_of_relaxedOptimal_mem_avgConstraintSet hopt hRopt havg
  obtain ⟨hfeas, hfc, _⟩ := isOptimalTrajFrom_iff.mp hopt
  have hfa := mem_avgConstraintSet_iff.mp (isFeasibleTrajFrom_iff.mp hfeas).2.2
  have hring : JStar + lam * α = JRStar := by linarith
  exact ⟨hfeas.isRelaxedFeasibleTrajFrom,
    hring ▸ (hasLongRunAvg_relaxedStageCost_iff (lam := lam) hfa).mpr hfc, hRopt.2.2⟩

/-- Trajectory equality under base solution uniqueness: if `(xRStar, uRStar)` is optimal for the
relaxed problem at `lam` and belongs to `avgConstraintSet fa α`, then under
`HasUniqueOptimalTraj fc fd g fa α` it coincides with any optimal trajectory `(xStar, uStar)` of
the base problem from `x₀`, with `JStar = JRStar - lam * α`. -/
theorem relaxedOptimal_eq_optimal_of_mem_avgConstraintSet
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α lam JStar JRStar : ℝ} {x₀ : Fin n → ℝ}
    {xStar xRStar : ℕ → Fin n → ℝ} {uStar uRStar : ℕ → Fin m → ℝ}
    (huniq : HasUniqueOptimalTraj fc fd g fa α)
    (hopt : IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar)
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar)
    (havg : (xRStar, uRStar) ∈ avgConstraintSet fa α) :
    xRStar = xStar ∧ uRStar = uStar ∧ JStar = JRStar - lam * α := by
  have hoptR := isOptimalTrajFrom_of_relaxedOptimal_mem_avgConstraintSet hRopt havg
  have hx₀ := mem_feasibleInitSet_iff.mpr ⟨xStar, uStar, (isOptimalTrajFrom_iff.mp hopt).1⟩
  obtain ⟨_, _, _, _, huniq₀⟩ := (hasUniqueOptimalTraj_iff.mp huniq) x₀ hx₀
  obtain ⟨hxR, huR⟩ := huniq₀ xRStar uRStar (JRStar - lam * α) hoptR
  obtain ⟨hxS, huS⟩ := huniq₀ xStar uStar JStar hopt
  exact ⟨hxR.trans hxS.symm, huR.trans huS.symm, hopt.cost_eq hoptR⟩

/-- Inclusion of feasible initial condition sets: every base-feasible initial state is feasible
for the average-relaxed problem. -/
theorem feasibleInitSet_subset_relaxedFeasibleInitSet
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} :
    feasibleInitSet fd g fa α ⊆ relaxedFeasibleInitSet fd g := fun _ hx₀ ↦
  let ⟨x, u, h⟩ := mem_feasibleInitSet_iff.mp hx₀
  mem_relaxedFeasibleInitSet_iff.mpr ⟨x, u, h.isRelaxedFeasibleTrajFrom⟩

/-- Infeasibility transfer at `x₀`: if the relaxed problem is infeasible from `x₀`, then the
average-constrained base problem is also infeasible from `x₀`. -/
theorem not_mem_feasibleInitSet_of_not_mem_relaxed
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {α : ℝ} {x₀ : Fin n → ℝ}
    (h : x₀ ∉ relaxedFeasibleInitSet fd g) : x₀ ∉ feasibleInitSet fd g fa α :=
  fun hx₀ ↦ h (feasibleInitSet_subset_relaxedFeasibleInitSet hx₀)

/-- If `x₀` is infeasible for the relaxed problem, no optimal trajectory exists for the base
problem from `x₀`. -/
theorem not_exists_optimalTrajFrom_of_not_mem_relaxed
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ} {x₀ : Fin n → ℝ}
    (h : x₀ ∉ relaxedFeasibleInitSet fd g) :
    ¬ ∃ xStar uStar JStar, IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar := by
  rintro ⟨xStar, uStar, _, hopt⟩
  exact not_mem_feasibleInitSet_of_not_mem_relaxed h
    (mem_feasibleInitSet_iff.mpr ⟨xStar, uStar, (isOptimalTrajFrom_iff.mp hopt).1⟩)

/-- Global infeasibility transfer: if the relaxed feasible initial set is empty, then standing
equilibrium convergence cannot hold for any target `α` and equilibrium `(xEq, uEq)`. -/
theorem not_hasEquilibriumConvergence_of_relaxed_infeasible
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ}
    (hempty : relaxedFeasibleInitSet fd g = ∅) : ¬ HasEquilibriumConvergence fc fd g fa α xEq uEq :=
  fun heq ↦
    let ⟨_, _, _, ⟨x₀, hx₀⟩, _⟩ := hasEquilibriumConvergence_iff.mp heq
    Set.notMem_empty x₀ (hempty ▸ feasibleInitSet_subset_relaxedFeasibleInitSet hx₀)

/-- Parametric setpoint realization of an optimal relaxed trajectory: given an optimal relaxed
trajectory `(xRStar, uRStar)` at parameter `lam` whose stage-constraint sequence has long-run
Cesàro average `α'`, setting `α = α'` makes `(xRStar, uRStar)` optimal for the average-constrained
base problem with cost `JRStar - lam * α`, and equal to every base optimal trajectory from `x₀`
whenever `HasUniqueOptimalTraj fc fd g fa α` holds. -/
theorem exists_alpha_optimal_of_relaxedOptimal
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {lam JRStar α' : ℝ} {x₀ : Fin n → ℝ}
    {xRStar : ℕ → Fin n → ℝ} {uRStar : ℕ → Fin m → ℝ}
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar)
    (hα' : HasLongRunAvg fa xRStar uRStar α') :
    ∃ α, α = α' ∧ IsOptimalTrajFrom fc fd g fa α x₀ xRStar uRStar (JRStar - lam * α) ∧
      (HasUniqueOptimalTraj fc fd g fa α →
        ∀ xStar uStar JStar, IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar →
          xRStar = xStar ∧ uRStar = uStar ∧ JStar = JRStar - lam * α) :=
  have hmem := mem_avgConstraintSet_iff.mpr hα'
  ⟨α', rfl, isOptimalTrajFrom_of_relaxedOptimal_mem_avgConstraintSet hRopt hmem,
    fun huniq _ _ _ hopt ↦ relaxedOptimal_eq_optimal_of_mem_avgConstraintSet huniq hopt hRopt hmem⟩

/-- Equilibrium-convergent parametric setpoint realization: if `fa` is jointly continuous and an
optimal relaxed trajectory `(xRStar, uRStar)` at parameter `lam` converges to `(xEqR, uEqR)`, then
`α = fa xEqR uEqR` automatically satisfies `HasLongRunAvg fa xRStar uRStar α` and realizes
`(xRStar, uRStar)` as an optimal trajectory of the average-constrained base problem. -/
theorem exists_alpha_optimal_of_relaxedOptimal_tendsto
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {lam JRStar : ℝ}
    {x₀ xEqR : Fin n → ℝ} {uEqR : Fin m → ℝ} {xRStar : ℕ → Fin n → ℝ} {uRStar : ℕ → Fin m → ℝ}
    (hfa : Continuous (Function.uncurry fa))
    (hRopt : IsRelaxedOptimalTrajFrom fc fd g fa lam x₀ xRStar uRStar JRStar)
    (hx : Filter.Tendsto xRStar Filter.atTop (nhds xEqR))
    (hu : Filter.Tendsto uRStar Filter.atTop (nhds uEqR)) :
    ∃ α, α = fa xEqR uEqR ∧
      IsOptimalTrajFrom fc fd g fa α x₀ xRStar uRStar (JRStar - lam * α) ∧
      (HasUniqueOptimalTraj fc fd g fa α →
        ∀ xStar uStar JStar, IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar →
          xRStar = xStar ∧ uRStar = uStar ∧ JStar = JRStar - lam * α) :=
  exists_alpha_optimal_of_relaxedOptimal hRopt (hasLongRunAvg_of_tendsto hfa hx hu)

end AverageConstraintRelaxation

/-! ### Non-vacuity and sharpness witnesses on constrained continuous-state systems -/

section EquilibriumRelaxationWitness

private def unitClamp (t : ℝ) : ℝ := max (-1) (min 1 t)
private lemma continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma abs_unitClamp_le_one (t : ℝ) : |unitClamp t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 t)⟩
private lemma unitClamp_eq_self {t : ℝ} (ht : |t| ≤ 1) : unitClamp t = t := by
  rw [abs_le] at ht; rw [unitClamp, min_eq_right ht.2]; exact max_eq_right ht.1
private lemma unitClamp_nonpos_iff {t : ℝ} : unitClamp t ≤ 0 ↔ t ≤ 0 := by
  rw [unitClamp, max_le_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ht ↦ ⟨by norm_num, (min_le_right 1 t).trans ht⟩⟩
  rcases le_total 1 t with h1 | h1
  · rw [min_eq_left h1] at h; linarith
  · rwa [min_eq_right h1] at h

private lemma convex_half_pow_le_one {a : ℝ} (ha : |a| ≤ 1) (k : ℕ) :
    |(1 / 2 : ℝ) ^ k * (a - 1 / 2) + 1 / 2| ≤ 1 := by
  have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_le] at ha ⊢; constructor <;> nlinarith

private def spCost : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ u ↦ (unitClamp (u 0)) ^ 2
private noncomputable def spDyn : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun x u _ ↦ (1 / 2 : ℝ) * unitClamp (x 0) + (1 / 2 : ℝ) * unitClamp (u 0)
private def spAvg : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ unitClamp (x 0)
private noncomputable def spEq : Fin 1 → ℝ := fun _ ↦ 1 / 2
private noncomputable def spPol : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ spEq
private def spG (ψ : ℝ → ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun x u _ ↦ unitClamp (max (|x 0| - 1) (ψ (u 0)))

private lemma isContBounded_sp (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    IsContBoundedProblem spCost spDyn (spG ψ) spAvg := by
  refine isContBoundedProblem_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · refine isContBoundedFun2_iff.mpr
      ⟨(continuous_unitClamp.comp ((continuous_apply 0).comp continuous_snd)).pow 2,
        ⟨1, fun _ u ↦ ?_⟩⟩
    change |unitClamp (u 0) ^ 2| ≤ 1
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_unitClamp_le_one (u 0))
  · refine isContBoundedFun2_iff.mpr ⟨continuous_pi fun _ ↦
      (continuous_const.mul
        (continuous_unitClamp.comp ((continuous_apply 0).comp continuous_fst))).add
      (continuous_const.mul
        (continuous_unitClamp.comp ((continuous_apply 0).comp continuous_snd))),
      ⟨1, fun x u ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_⟩⟩
    rw [Real.norm_eq_abs]
    have hx := abs_unitClamp_le_one (x 0); have hu := abs_unitClamp_le_one (u 0)
    calc |(1 / 2 : ℝ) * unitClamp (x 0) + (1 / 2 : ℝ) * unitClamp (u 0)|
        ≤ |(1 / 2 : ℝ) * unitClamp (x 0)| + |(1 / 2 : ℝ) * unitClamp (u 0)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |unitClamp (x 0)| + (1 / 2 : ℝ) * |unitClamp (u 0)| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 1 := by linarith
  · exact isContBoundedFun2_iff.mpr ⟨continuous_pi fun _ ↦ continuous_unitClamp.comp
      ((((continuous_apply 0).comp continuous_fst).abs.sub continuous_const).max
        (hψ.comp ((continuous_apply 0).comp continuous_snd))),
      ⟨1, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
        simpa [Real.norm_eq_abs, spG] using abs_unitClamp_le_one _⟩⟩
  · exact isContBoundedFun2_iff.mpr
      ⟨continuous_unitClamp.comp ((continuous_apply 0).comp continuous_fst),
        ⟨1, fun _ _ ↦ by simpa [Real.norm_eq_abs, spAvg] using abs_unitClamp_le_one _⟩⟩

private lemma spG_nonpos_iff {ψ : ℝ → ℝ} {x u : Fin 1 → ℝ} :
    spG ψ x u ≤ 0 ↔ |x 0| ≤ 1 ∧ ψ (u 0) ≤ 0 :=
  ⟨fun hle ↦ let ⟨h0, h1⟩ := max_le_iff.mp (unitClamp_nonpos_iff.mp (hle 0)); ⟨by linarith, h1⟩,
   fun ⟨hx, hu⟩ _ ↦ unitClamp_nonpos_iff.mpr (max_le (by linarith) hu)⟩

private lemma sp_closedLoop_form {x₀ : Fin 1 → ℝ} (hx₀ : |x₀ 0| ≤ 1) (k : ℕ) :
    closedLoopState spDyn spPol x₀ k = fun _ ↦ (1 / 2 : ℝ) ^ k * (x₀ 0 - 1 / 2) + 1 / 2 := by
  induction k with
  | zero => ext j; fin_cases j; simp
  | succ k ih =>
    rw [closedLoopState_succ, ih]; ext j; fin_cases j
    simp only [spDyn, spPol, spEq, unitClamp_eq_self (convex_half_pow_le_one hx₀ k),
      unitClamp_eq_self (by norm_num : |(1 / 2 : ℝ)| ≤ 1)]; ring

private lemma sp_closedLoop_tendsto {x₀ : Fin 1 → ℝ} (hx₀ : |x₀ 0| ≤ 1) :
    Filter.Tendsto (closedLoopState spDyn spPol x₀) Filter.atTop (nhds spEq) := by
  rw [tendsto_pi_nhds]; intro j; fin_cases j
  have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (x₀ 0 - 1 / 2))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (x₀ 0 - 1 / 2)
  exact (by simpa [spEq] using h0.add (tendsto_const_nhds (x := (1 / 2 : ℝ))) :
    Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (x₀ 0 - 1 / 2) + 1 / 2)
      Filter.atTop (nhds (spEq 0))).congr fun k ↦ (congr_fun (sp_closedLoop_form hx₀ k) 0).symm

private lemma sp_lyapunovStable :
    IsLyapunovStableOn { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } (closedLoopState spDyn spPol) spEq := by
  rw [isLyapunovStableOn_iff_supNorm]; refine fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ hxδ k ↦ ?_⟩
  refine ((pi_norm_le_iff_of_nonneg (norm_nonneg (x₀ - spEq))).mpr fun j ↦ ?_).trans_lt hxδ
  fin_cases j; rw [Pi.sub_apply, sp_closedLoop_form hx₀ k]; simp only [spEq]
  have hsub : (1 / 2 : ℝ) ^ k * (x₀ 0 - 1 / 2) + 1 / 2 - 1 / 2 =
      (1 / 2 : ℝ) ^ k * (x₀ 0 - 1 / 2) := by ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  calc (1 / 2 : ℝ) ^ k * |x₀ 0 - 1 / 2|
      ≤ 1 * |x₀ 0 - 1 / 2| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (abs_nonneg _)
    _ = ‖(x₀ - spEq) 0‖ := by rw [one_mul, Real.norm_eq_abs]; rfl
    _ ≤ ‖x₀ - spEq‖ := norm_le_pi_norm (x₀ - spEq) 0

private lemma spCost_eq : spCost spEq spEq = 1 / 4 := by
  change unitClamp (1 / 2) ^ 2 = 1 / 4; rw [unitClamp_eq_self (by norm_num)]; norm_num
private lemma spAvg_eq : spAvg spEq spEq = 1 / 2 := by
  change unitClamp (1 / 2) = 1 / 2; exact unitClamp_eq_self (by norm_num)

private lemma sp_free_relaxed_lower {x₀ : Fin 1 → ℝ} {xR uR : ℕ → Fin 1 → ℝ} {cR : ℝ}
    (hRfeas : IsRelaxedFeasibleTrajFrom spDyn (spG fun t ↦ |t| - 1) x₀ xR uR)
    (hcR : HasLongRunAvg (relaxedStageCost spCost spAvg (-1)) xR uR cR) : (-1 / 4 : ℝ) ≤ cR := by
  obtain ⟨hgR, hdynR⟩ := mem_trajSetS_iff.mp (isRelaxedFeasibleTrajFrom_iff.mp hRfeas).2
  rw [isDynamicsTrajectory_iff] at hdynR
  have hbox : ∀ k, |xR k 0| ≤ 1 ∧ |uR k 0| ≤ 1 := fun k ↦
    let ⟨hx, hu⟩ := spG_nonpos_iff.mp (hgR k); ⟨hx, by linarith⟩
  have hstage : ∀ k, (-1 / 4 : ℝ) - 2 * (xR k 0 - xR (k + 1) 0) ≤
      relaxedStageCost spCost spAvg (-1) (xR k) (uR k) := fun k ↦ by
    obtain ⟨hxk, huk⟩ := hbox k
    have hstep : xR (k + 1) 0 = (spDyn (xR k) (uR k)) 0 := congr_fun (hdynR k) 0
    simp only [spDyn, unitClamp_eq_self hxk, unitClamp_eq_self huk] at hstep
    rw [relaxedStageCost_apply]
    simp only [spCost, spAvg, unitClamp_eq_self hxk, unitClamp_eq_self huk, hstep]
    have : 0 ≤ (uR k 0 - 1 / 2) ^ 2 := sq_nonneg _; linarith
  have hlow_tendsto : Filter.Tendsto (fun N : ℕ ↦ (-1 / 4 : ℝ) - (N : ℝ)⁻¹ * 4)
      Filter.atTop (nhds (-1 / 4)) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (4 : ℝ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (4 : ℝ)
    simpa using (tendsto_const_nhds (x := (-1 / 4 : ℝ))).sub h0
  refine tendsto_le_of_eventuallyLE hlow_tendsto (hasLongRunAvg_iff.mp hcR) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have htele : ∑ k ∈ Finset.range N, ((-1 / 4 : ℝ) - 2 * (xR k 0 - xR (k + 1) 0)) =
      (N : ℝ) * (-1 / 4) - 2 * (xR 0 0 - xR N 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_range_sub']
  have hx0_abs := (hbox 0).1; have hxN_abs := (hbox N).1
  have hdiff : xR 0 0 - xR N 0 ≤ 2 := by rw [abs_le] at hx0_abs hxN_abs; linarith
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstage k
  rw [finiteAvg_def]
  calc (-1 / 4 : ℝ) - (N : ℝ)⁻¹ * 4
      = (N : ℝ)⁻¹ * ((N : ℝ) * (-1 / 4) - 4) := by field_simp [hN_pos.ne']
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (-1 / 4) - 2 * (xR 0 0 - xR N 0)) := by gcongr; linarith
    _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, relaxedStageCost spCost spAvg (-1) (xR k) (uR k) :=
        mul_le_mul_of_nonneg_left (htele ▸ hsum_le) (inv_nonneg.mpr hN_pos.le)

private lemma sp_package {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ_eq : ψ (1 / 2) ≤ 0)
    (hψ_sub : ∀ t, ψ t ≤ 0 → |t| - 1 ≤ 0) :
    IsContBoundedProblem spCost spDyn (spG ψ) spAvg ∧
      feasibleInitSet spDyn (spG ψ) spAvg (1 / 2) = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } ∧
      relaxedFeasibleInitSet spDyn (spG ψ) = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } ∧
      IsStationaryOptimalPolicy spCost spDyn (spG ψ) spAvg (1 / 2) spPol ∧
      HasEquilibriumConvergence spCost spDyn (spG ψ) spAvg (1 / 2) spEq spEq ∧
      IsOptimalReachableEquilibrium spCost spDyn (spG ψ) spAvg (1 / 2) spEq spEq (1 / 4) ∧
      (∀ x₀ ∈ feasibleInitSet spDyn (spG ψ) spAvg (1 / 2),
        IsRelaxedOptimalTrajFrom spCost spDyn (spG ψ) spAvg (-1) x₀
          (closedLoopState spDyn spPol x₀) (fun _ ↦ spEq) (-1 / 4)) := by
  have hcb := isContBounded_sp ψ hψ
  have hcl_S : ∀ {x₀ : Fin 1 → ℝ}, |x₀ 0| ≤ 1 →
      (closedLoopState spDyn spPol x₀, fun _ ↦ spEq) ∈ trajSetS spDyn (spG ψ) := fun {x₀} hx₀ ↦ by
    rw [mem_trajSetS_iff]; refine ⟨fun k ↦ ?_, isDynamicsTrajectory_closedLoopState spDyn spPol x₀⟩
    dsimp only; refine spG_nonpos_iff.mpr ⟨?_, hψ_eq⟩
    rw [sp_closedLoop_form hx₀ k]; exact convex_half_pow_le_one hx₀ k
  have hRopt_of : ∀ {x₀ : Fin 1 → ℝ}, |x₀ 0| ≤ 1 →
      IsRelaxedOptimalTrajFrom spCost spDyn (spG ψ) spAvg (-1) x₀
        (closedLoopState spDyn spPol x₀) (fun _ ↦ spEq) (-1 / 4) ∧
      IsOptimalTrajFrom spCost spDyn (spG ψ) spAvg (1 / 2) x₀
        (closedLoopState spDyn spPol x₀) (fun _ ↦ spEq) (1 / 4) := fun {x₀} hx₀ ↦ by
    have hcont := (isContBoundedFun2_iff.mp (hcb.relaxedStageCost_isContBoundedFun2 (-1))).1
    have hval : relaxedStageCost spCost spAvg (-1) spEq spEq = -1 / 4 := by
      rw [relaxedStageCost_apply, spCost_eq, spAvg_eq]; norm_num
    have hRavg : HasLongRunAvg (relaxedStageCost spCost spAvg (-1))
        (closedLoopState spDyn spPol x₀) (fun _ ↦ spEq) (-1 / 4) := by
      rw [← hval]
      exact hasLongRunAvg_of_tendsto hcont (sp_closedLoop_tendsto hx₀) tendsto_const_nhds
    have hRopt : IsRelaxedOptimalTrajFrom spCost spDyn (spG ψ) spAvg (-1) x₀
        (closedLoopState spDyn spPol x₀) (fun _ ↦ spEq) (-1 / 4) :=
      ⟨⟨rfl, hcl_S hx₀⟩, hRavg, fun xR uR cR hRf hcR ↦ sp_free_relaxed_lower
        ⟨hRf.1, ⟨fun k ↦ let ⟨hx, hu⟩ := spG_nonpos_iff.mp (hRf.2.1 k)
          spG_nonpos_iff.mpr ⟨hx, hψ_sub _ hu⟩, hRf.2.2⟩⟩ hcR⟩
    have hfa_cont := (isContBoundedFun2_iff.mp (isContBoundedProblem_iff.mp hcb).2.2.2).1
    have hfa_avg : HasLongRunAvg spAvg (closedLoopState spDyn spPol x₀) (fun _ ↦ spEq) (1 / 2) := by
      rw [← spAvg_eq]
      exact hasLongRunAvg_of_tendsto hfa_cont (sp_closedLoop_tendsto hx₀) tendsto_const_nhds
    have hopt : IsOptimalTrajFrom spCost spDyn (spG ψ) spAvg (1 / 2) x₀
        (closedLoopState spDyn spPol x₀) (fun _ ↦ spEq) (1 / 4) := by
      have hc : (1 / 4 : ℝ) = (-1 / 4 : ℝ) - (-1) * (1 / 2) := by norm_num
      rw [hc]; exact isOptimalTrajFrom_of_relaxedOptimal_mem_avgConstraintSet hRopt
        (mem_avgConstraintSet_iff.mpr hfa_avg)
    exact ⟨hRopt, hopt⟩
  have hR_set : relaxedFeasibleInitSet spDyn (spG ψ) = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } := by
    ext x₀; change x₀ ∈ relaxedFeasibleInitSet spDyn (spG ψ) ↔ |x₀ 0| ≤ 1
    rw [mem_relaxedFeasibleInitSet_iff]
    exact ⟨fun ⟨xR, uR, hR⟩ ↦
      let ⟨hx0, hS⟩ := isRelaxedFeasibleTrajFrom_iff.mp hR
      hx0 ▸ (spG_nonpos_iff.mp ((mem_trajSetS_iff.mp hS).1 0)).1,
      fun hx₀ ↦ ⟨_, _, ⟨rfl, hcl_S hx₀⟩⟩⟩
  have hF_set : feasibleInitSet spDyn (spG ψ) spAvg (1 / 2) = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } :=
    Set.Subset.antisymm (hR_set ▸ feasibleInitSet_subset_relaxedFeasibleInitSet) fun _ hx₀ ↦
      mem_feasibleInitSet_iff.mpr ⟨_, _, (isOptimalTrajFrom_iff.mp (hRopt_of hx₀).2).1⟩
  have hmem : ∀ {x₀}, x₀ ∈ feasibleInitSet spDyn (spG ψ) spAvg (1 / 2) → |x₀ 0| ≤ 1 := by
    intro x₀ hx₀; rwa [hF_set] at hx₀
  have hstat : IsStationaryOptimalPolicy spCost spDyn (spG ψ) spAvg (1 / 2) spPol :=
    isStationaryOptimalPolicy_iff.mpr fun _ hx₀ ↦ ⟨1 / 4, (hRopt_of (hmem hx₀)).2⟩
  have hlyap : IsLyapunovStableOn (feasibleInitSet spDyn (spG ψ) spAvg (1 / 2))
      (closedLoopState spDyn spPol) spEq := by rw [hF_set]; exact sp_lyapunovStable
  have heq : HasEquilibriumConvergence spCost spDyn (spG ψ) spAvg (1 / 2) spEq spEq :=
    hasEquilibriumConvergence_iff.mpr ⟨closedLoopState spDyn spPol, fun _ _ ↦ spEq, fun _ ↦ 1 / 4,
      ⟨spEq, by rw [hF_set]; norm_num [spEq]⟩,
      fun _ hx₀ ↦ ⟨(hRopt_of (hmem hx₀)).2, sp_closedLoop_tendsto (hmem hx₀), tendsto_const_nhds⟩,
      hlyap⟩
  have heq_opt :
      IsOptimalReachableEquilibrium spCost spDyn (spG ψ) spAvg (1 / 2) spEq spEq (1 / 4) := by
    rw [← spCost_eq]; exact isOptimalReachableEquilibrium_of_equilibriumConvergence hcb heq
  exact ⟨hcb, hF_set, hR_set, hstat, heq, heq_opt, fun _ hx₀ ↦ (hRopt_of (hmem hx₀)).1⟩

/-- Intended-domain witness with genuine continuous control freedom on `[-1, 1]`, nonzero average
setpoint `α = 1 / 2`, and nonzero relaxation parameter `lam = -1`: under box constraints
`|x 0| ≤ 1` and `|u 0| ≤ 1`, quadratic control cost `(u 0)^2`, and linear dynamics
`x_{k+1} = (x_k + u_k) / 2`, the stationary policy `μStar _ = fun _ ↦ 1 / 2` simultaneously
satisfies `IsContBoundedProblem`, `IsStationaryOptimalPolicy`, `HasEquilibriumConvergence`,
`IsOptimalReachableEquilibrium` with `JEqStar = 1 / 4`, and `IsRelaxedOptimalTrajFrom` at
`lam = -1` with `JRStar = -1 / 4`, while `¬ HasUniqueOptimalTraj fc fd g fa (1 / 2)` holds. -/
theorem exists_freeControl_setpoint_relaxation_problem :
    ∃ (fc fa : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      let xEq : Fin 1 → ℝ := fun _ ↦ 1 / 2
      let μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ xEq
      feasibleInitSet fd g fa (1 / 2) = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } ∧
      relaxedFeasibleInitSet fd g = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } ∧
      IsContBoundedProblem fc fd g fa ∧ IsStationaryOptimalPolicy fc fd g fa (1 / 2) μStar ∧
      HasEquilibriumConvergence fc fd g fa (1 / 2) xEq xEq ∧
      IsOptimalReachableEquilibrium fc fd g fa (1 / 2) xEq xEq (1 / 4) ∧
      (∀ x₀ ∈ feasibleInitSet fd g fa (1 / 2),
        IsRelaxedOptimalTrajFrom fc fd g fa (-1) x₀
          (closedLoopState fd μStar x₀) (fun _ ↦ xEq) (-1 / 4)) ∧
      ¬ HasUniqueOptimalTraj fc fd g fa (1 / 2) := by
  obtain ⟨hcb, hF_set, hR_set, hstat, heq, heq_opt, hRopt_all⟩ :=
    sp_package (ψ := fun t ↦ |t| - 1) (continuous_abs.sub continuous_const) (by norm_num)
      (fun _ h ↦ h)
  have hnot_uniq : ¬ HasUniqueOptimalTraj spCost spDyn (spG fun t ↦ |t| - 1) spAvg (1 / 2) :=
    fun huniq ↦ by
      have hxEq_mem : spEq ∈ feasibleInitSet spDyn (spG fun t ↦ |t| - 1) spAvg (1 / 2) := by
        rw [hF_set]; norm_num [spEq]
      have hg0 : spG (fun t ↦ |t| - 1) spEq 0 ≤ 0 :=
        spG_nonpos_iff.mpr ⟨by norm_num [spEq], by norm_num⟩
      have hfd0 : spDyn spEq 0 ∈ feasibleInitSet spDyn (spG fun t ↦ |t| - 1) spAvg (1 / 2) := by
        rw [hF_set]; change |(1 / 2 : ℝ) * unitClamp (1 / 2) + (1 / 2 : ℝ) * unitClamp 0| ≤ 1
        rw [unitClamp_eq_self (by norm_num), unitClamp_eq_self (by norm_num)]; norm_num
      have h0 := congr_fun (unique_feasible_step_of_stationaryOptimalPolicy hcb huniq hstat heq
        hxEq_mem hg0 hfd0) 0
      norm_num [spPol, spEq] at h0
  exact ⟨spCost, spAvg, spDyn, spG fun t ↦ |t| - 1,
    hF_set, hR_set, hcb, hstat, heq, heq_opt, hRopt_all, hnot_uniq⟩

/-- Joint consistency witness for all standing assumptions together with reachable equilibrium
optimality and relaxation exactness at nontrivial target `α = 1 / 2` and relaxation parameter
`lam = -1`: there exists a constrained continuous-state contracting system on `Fin 1 → ℝ`
simultaneously satisfying `IsContBoundedProblem`, `HasUniqueOptimalTraj`,
`IsStationaryOptimalPolicy`, `HasEquilibriumConvergence`, `IsOptimalReachableEquilibrium`, and
`HasUniqueRelaxedOptimalTraj` across all `x₀ ∈ feasibleInitSet fd g fa (1 / 2)`. -/
theorem exists_unique_setpoint_relaxation_problem :
    ∃ (fc fa : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      let xEq : Fin 1 → ℝ := fun _ ↦ 1 / 2
      let μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ xEq
      feasibleInitSet fd g fa (1 / 2) = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } ∧
      relaxedFeasibleInitSet fd g = { x₀ : Fin 1 → ℝ | |x₀ 0| ≤ 1 } ∧
      IsContBoundedProblem fc fd g fa ∧ HasUniqueOptimalTraj fc fd g fa (1 / 2) ∧
      IsStationaryOptimalPolicy fc fd g fa (1 / 2) μStar ∧
      HasEquilibriumConvergence fc fd g fa (1 / 2) xEq xEq ∧
      IsOptimalReachableEquilibrium fc fd g fa (1 / 2) xEq xEq (1 / 4) ∧
      (∀ x₀ ∈ feasibleInitSet fd g fa (1 / 2),
        HasUniqueRelaxedOptimalTraj fc fd g fa (-1) x₀ ∧
        IsRelaxedOptimalTrajFrom fc fd g fa (-1) x₀
          (closedLoopState fd μStar x₀) (fun _ ↦ xEq) (-1 / 4)) := by
  let g := spG fun t ↦ |t - 1 / 2|
  obtain ⟨hcb, hF_set, hR_set, hstat, heq, heq_opt, hRopt_all⟩ :=
    sp_package (ψ := fun t ↦ |t - 1 / 2|) ((continuous_id.sub continuous_const).abs) (by norm_num)
      (fun t ht ↦ by have := abs_nonpos_iff.mp ht; rw [show t = 1 / 2 by linarith]; norm_num)
  have hR_unique_traj : ∀ x₀ xR uR, IsRelaxedFeasibleTrajFrom spDyn g x₀ xR uR →
      xR = closedLoopState spDyn spPol x₀ ∧ uR = fun _ ↦ spEq := by
    intro x₀ xR uR hR
    obtain ⟨hx0, hS⟩ := isRelaxedFeasibleTrajFrom_iff.mp hR
    obtain ⟨hgR, hdynR⟩ := mem_trajSetS_iff.mp hS; rw [isDynamicsTrajectory_iff] at hdynR
    have hu_eq : uR = fun _ ↦ spEq := funext fun k ↦ funext fun j ↦ by
      fin_cases j; have := abs_nonpos_iff.mp (spG_nonpos_iff.mp (hgR k)).2
      change uR k 0 = 1 / 2; linarith
    refine ⟨funext fun k ↦ ?_, hu_eq⟩
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have hstep : xR (k + 1) = spDyn (xR k) (uR k) := hdynR k
      rw [hstep, closedLoopState_succ, ih, hu_eq]; rfl
  have huniq : HasUniqueOptimalTraj spCost spDyn g spAvg (1 / 2) :=
    hasUniqueOptimalTraj_iff.mpr fun x₀ hx₀ ↦
      let ⟨_, hopt₀⟩ := (isStationaryOptimalPolicy_iff.mp hstat) x₀ hx₀
      ⟨closedLoopState spDyn spPol x₀, fun _ ↦ spEq, _, hopt₀, fun x' u' _ h' ↦
        hR_unique_traj x₀ x' u' ((isOptimalTrajFrom_iff.mp h').1.isRelaxedFeasibleTrajFrom)⟩
  exact ⟨spCost, spAvg, spDyn, g, hF_set, hR_set, hcb, huniq, hstat, heq, heq_opt,
    fun x₀ hx₀ ↦ ⟨hasUniqueRelaxedOptimalTraj_iff.mpr ⟨closedLoopState spDyn spPol x₀,
      fun _ ↦ spEq, -1 / 4, hRopt_all x₀ hx₀, fun xR' uR' _ hR' ↦ hR_unique_traj x₀ xR' uR' hR'.1⟩,
      hRopt_all x₀ hx₀⟩⟩

end EquilibriumRelaxationWitness

end Papers.arxiv_2104_11093
