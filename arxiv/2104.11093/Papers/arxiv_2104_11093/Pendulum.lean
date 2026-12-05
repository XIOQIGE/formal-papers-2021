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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_11093.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Representative Pendulum Examples and Equilibrium Multiplier Analysis

This module formalizes Section V of Lock and McKelvey (`arXiv:2104.11093v1`):
1. The continuous-time nonlinear simple pendulum ordinary differential equation, global Lipschitz
   regularity, global Picard–Lindelöf existence and Gronwall uniqueness on `[0, t_s]`, the genuine
   sampled-data transition map `pendulumStep`, its flow semigroup law, joint Lipschitz continuity
   in `(x₀, u)`, and stationary / damped single-sample equilibrium characterizations.
2. The minimum-time inverted pendulum benchmark (Section V.A): indicator stage cost, box constraint
   map, discretized Cartesian grids (`7881` state nodes and `201` control nodes), and discrete
   control-variation threshold characterization.
3. The constant-angle pendulum benchmark (Section V.B): quadratic stage cost, angle average map,
   relaxed stage cost, equilibrium torque and equilibrium cost `angledPendulumEqCost`, stationary
   multiplier `angledPendulumLambda0`, sharp stationary-point uniqueness and strict global
   optimality on `[-π / 4, π / 4]` and `[-1, 1]` (under `|θRef| ≤ π / 2 - 1`, instantiated at
   `θRef = 1 / 2`), and formalized witnesses for the two Section V.B statement discrepancies.

## Main declarations

- **Simple pendulum ODE & sampled-data flow**: `pendulumVectorField`,
  `IsPendulumODESolutionOn`,
  `isPendulumODESolutionOn_iff_secondOrder`,
  `isPendulumODESolutionOn_pair_iff_secondOrder`,
  `pendulumLipschitzConst`, `lipschitzWith_pendulumVectorField`,
  `dist_pendulumVectorField_control_le`, `exists_pendulumODE_on_Icc`,
  `pendulumODE_unique_on_Icc`, `existsUnique_pendulumODE_on_Icc`,
  `pendulumStep`, `pendulumStep_spec`,
  `pendulumStep_eq_of_isPendulumODESolutionOn`, `pendulumStep_zero`,
  `isPendulumODESolutionOn_pendulumStep`, `pendulumStep_add`,
  `dist_pendulumStep_le`, `pendulumStepLipschitzConst`,
  `lipschitzWith_uncurry_pendulumStep`,
  `continuous_uncurry_pendulumStep`,
  `pendulumStep_equilibrium_of_torque`,
  `pendulumStep_stationary_equilibrium_iff`,
  `pendulumStep_damped_equilibrium_iff`.
- **Minimum-time inverted pendulum (Section V.A)**: `invertedPendulumCost`,
  `invertedPendulumCost_nonneg`, `invertedPendulumCost_le_one`,
  `invertedPendulumCost_upright`, `invertedPendulumCost_downward`,
  `invertedPendulumConstraint`,
  `invertedPendulumConstraint_nonpos_iff`,
  `invertedStateGrid`, `card_invertedStateGrid`,
  `mem_invertedStateGrid_bounds`, `zero_mem_invertedStateGrid`,
  `invertedCtrlGrid`, `card_invertedCtrlGrid`,
  `mem_invertedCtrlGrid_bounds`, `zero_mem_invertedCtrlGrid`,
  `invertedPendulumConstraint_nonpos_of_mem_grids`,
  `invertedCtrlGrid_sub_lt_iff`.
- **Constant-angle pendulum & `λ₀` analysis (Section V.B)**:
  `angledPendulumStageCost`, `angledPendulumAvgFun`,
  `angledPendulumConstraint`, `angledPendulumConstraint_nonpos_iff`,
  `angledStateGrid`, `card_angledStateGrid`,
  `mem_angledStateGrid_bounds`, `zero_mem_angledStateGrid`,
  `angledPendulumConstraint_nonpos_of_mem_grids`,
  `relaxedStageCost_angledPendulum`, `angledPendulumEqTorque`,
  `pendulumStep_angledPendulumEqTorque`, `angledPendulumEqCost`,
  `relaxedStageCost_angledPendulum_at_equilibrium`,
  `angledPendulumLambda0`, `hasDerivAt_angledPendulumEqCost`,
  `deriv_angledPendulumEqCost`,
  `deriv_angledPendulumEqCost_eq_zero_iff`,
  `deriv_angledPendulumEqCost_lambda0`,
  `deriv_angledPendulumEqCost_lambda0_factored`,
  `angledPendulumEqCost_unique_stationary_on_pi_div_four`,
  `angledPendulumEqCost_strict_min_on_pi_div_four`,
  `angledPendulumEqCost_unique_stationary_on_unit_interval`,
  `angledPendulumEqCost_strict_min_on_unit_interval`,
  `angledPendulumEqCost_benchmark_half`,
  `angledPendulumEqCost_nonunique_stationary_on_unit_interval`,
  `angledPendulumEqCost_sign_flip_discrepancy`.

## Source correspondence

In `paper_rev_arxiv.tex` (`arXiv:2104.11093v1`):
- `\label{sec:Representative-examples}`, `\label{eq:pendulum-dyn}` (lines 581–597):
  `pendulumVectorField`, `IsPendulumODESolutionOn`,
  `isPendulumODESolutionOn_iff_secondOrder`,
  `existsUnique_pendulumODE_on_Icc`, `pendulumStep`,
  `pendulumStep_add`, `lipschitzWith_uncurry_pendulumStep`,
  `pendulumStep_stationary_equilibrium_iff`,
  `pendulumStep_damped_equilibrium_iff`.
- `\label{subsec:The-inverted-pendulum}`, `\label{eq:min-time-inverted-thetadot}` (lines 598–654):
  `invertedPendulumCost`, `invertedPendulumConstraint`,
  `invertedStateGrid`, `invertedCtrlGrid`,
  `invertedCtrlGrid_sub_lt_iff`.
- Section V.B,
  `\label{eq:angled-aug-cost}` (lines 655–712):
  `angledPendulumStageCost`, `angledPendulumAvgFun`,
  `angledPendulumConstraint`, `angledStateGrid`,
  `relaxedStageCost_angledPendulum`, `angledPendulumEqTorque`,
  `angledPendulumEqCost`, `angledPendulumLambda0`,
  `angledPendulumEqCost_strict_min_on_pi_div_four`,
  `angledPendulumEqCost_strict_min_on_unit_interval`,
  `angledPendulumEqCost_benchmark_half`.

## Formalization Notes

In `paper_rev_arxiv.tex` (`arXiv:2104.11093v1`), Section V.B
contains two minor statement discrepancies:
1. Line 678 states that for `c_eq(θ) = (m g l sin θ)² + λ θ`, setting
   `λ = λ₀ = -2 m² g² l² sin θ_ref cos θ_ref` yields a unique stationary point (a minimum) in
   `|θ| < 1`. Since `c'_eq(θ) = (m g l)² (sin(2θ) - sin(2θ_ref))`, when `|θ_ref| > π / 2 - 1` (e.g.
   `m = g = l = 1`, `θ_ref = 9 / 10`), `θ₂ = π / 2 - θ_ref ∈ (-1, 1)` is a second stationary point
   with strictly lower cost
   (`angledPendulumEqCost_nonunique_stationary_on_unit_interval`).
   Uniqueness in `(-1, 1)` and strict global optimality on `[-1, 1]` hold when `|θ_ref| ≤ π / 2 - 1`
   (`angledPendulumEqCost_strict_min_on_unit_interval`, instantiated at `θ_ref = 1/2`
   in `angledPendulumEqCost_benchmark_half`) and unconditionally on `[-π / 4, π / 4]`
   (`angledPendulumEqCost_strict_min_on_pi_div_four`).
2. Line 687 writes `u_k² - θ_k λ₀` rather than `u_k² + θ_k λ₀`
   (compare `\label{eq:angled_pendulum_aug_cost}` and `\label{eq:eq_cost_reform}`). Under
   `(sin θ)² - θ λ₀` at `m = g = l = 1` and `θ_ref = 1 / 2`, the derivative at `1 / 2` is
   `2 sin 1 > 0` and the unique global minimizer on `[-1, 1]` shifts to `-1 / 2`
   (`angledPendulumEqCost_sign_flip_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

/-! ### Continuous-time simple pendulum ODE and sampled-data transition map -/

section PendulumODE

/-- First-order phase-space vector field on `Fin 2 → ℝ` for the simple pendulum with point mass
`mass`, rod length `len`, gravitational acceleration `grav`, viscous damping `damp`, and constant
scalar torque `u : Fin 1 → ℝ`. -/
noncomputable def pendulumVectorField (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -(damp / mass) * x 1 - (grav / len) * Real.sin (x 0) + (1 / (mass * len ^ 2)) * u 0]

lemma pendulumVectorField_def (mass len grav damp : ℝ) (u : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    pendulumVectorField mass len grav damp u x =
      ![x 1,
        -(damp / mass) * x 1 - (grav / len) * Real.sin (x 0) + (1 / (mass * len ^ 2)) * u 0] := rfl

@[simp, grind =] lemma pendulumVectorField_apply_zero (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    (x : Fin 2 → ℝ) : pendulumVectorField mass len grav damp u x 0 = x 1 := rfl

@[simp, grind =] lemma pendulumVectorField_apply_one (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    (x : Fin 2 → ℝ) : pendulumVectorField mass len grav damp u x 1 =
      -(damp / mass) * x 1 - (grav / len) * Real.sin (x 0) + (1 / (mass * len ^ 2)) * u 0 := rfl

/-- Predicate asserting that `α : ℝ → Fin 2 → ℝ` solves the first-order simple pendulum ODE on
`Set.Icc 0 ts` from initial state `x₀` under constant torque `u`. -/
def IsPendulumODESolutionOn (mass len grav damp : ℝ) (u : Fin 1 → ℝ) (ts : ℝ)
    (x₀ : Fin 2 → ℝ) (α : ℝ → Fin 2 → ℝ) : Prop :=
  α 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 ts,
    HasDerivWithinAt α (pendulumVectorField mass len grav damp u (α t)) (Set.Icc 0 ts) t

lemma isPendulumODESolutionOn_def (mass len grav damp : ℝ) (u : Fin 1 → ℝ) (ts : ℝ)
    (x₀ : Fin 2 → ℝ) (α : ℝ → Fin 2 → ℝ) :
    IsPendulumODESolutionOn mass len grav damp u ts x₀ α =
      (α 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 ts,
        HasDerivWithinAt α (pendulumVectorField mass len grav damp u (α t)) (Set.Icc 0 ts) t) := rfl

@[simp, grind =] lemma isPendulumODESolutionOn_iff {mass len grav damp : ℝ} {u : Fin 1 → ℝ}
    {ts : ℝ} {x₀ : Fin 2 → ℝ} {α : ℝ → Fin 2 → ℝ} :
    IsPendulumODESolutionOn mass len grav damp u ts x₀ α ↔
      α 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 ts,
        HasDerivWithinAt α (pendulumVectorField mass len grav damp u (α t)) (Set.Icc 0 ts) t :=
  Iff.rfl

/-- Every solution of the pendulum ODE on `Set.Icc 0 ts` is continuous on `Set.Icc 0 ts`. -/
theorem IsPendulumODESolutionOn.continuousOn {mass len grav damp : ℝ} {u : Fin 1 → ℝ}
    {ts : ℝ} {x₀ : Fin 2 → ℝ} {α : ℝ → Fin 2 → ℝ}
    (h : IsPendulumODESolutionOn mass len grav damp u ts x₀ α) :
    ContinuousOn α (Set.Icc 0 ts) := HasDerivWithinAt.continuousOn h.2

/-- Equivalence between `IsPendulumODESolutionOn` for `α : ℝ → Fin 2 → ℝ` and the coupled
second-order pendulum equation `θ' = ω`, `θ'' + (damp / mass) * ω + (grav / len) * sin θ =
(1 / (mass * len ^ 2)) * u 0` on `[0, ts]`. -/
theorem isPendulumODESolutionOn_iff_secondOrder (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    (ts : ℝ) (x₀ : Fin 2 → ℝ) (α : ℝ → Fin 2 → ℝ) :
    IsPendulumODESolutionOn mass len grav damp u ts x₀ α ↔
      α 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 ts,
        HasDerivWithinAt (fun τ ↦ α τ 0) (α t 1) (Set.Icc 0 ts) t ∧
        ∃ θdd : ℝ, HasDerivWithinAt (fun τ ↦ α τ 1) θdd (Set.Icc 0 ts) t ∧
          θdd + (damp / mass) * α t 1 + (grav / len) * Real.sin (α t 0) =
            (1 / (mass * len ^ 2)) * u 0 := by
  rw [isPendulumODESolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
  simp only [pendulumVectorField_apply_zero, pendulumVectorField_apply_one]
  refine and_congr_right fun _ ↦ ⟨fun h1 ↦ ⟨_, h1, by ring⟩, fun ⟨θdd, h1, heq⟩ ↦ ?_⟩
  rwa [← (by linarith : θdd =
    -(damp / mass) * α t 1 - (grav / len) * Real.sin (α t 0) + (1 / (mass * len ^ 2)) * u 0)]

/-- Second-order ODE equivalence on `Set.Icc 0 ts` (`0 < ts`) for `τ ↦ ![θ τ, ω τ]` when `ω` has
derivative `θdd` within `Set.Icc 0 ts`. -/
theorem isPendulumODESolutionOn_pair_iff_secondOrder (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    {ts : ℝ} (hts : 0 < ts) (x₀ : Fin 2 → ℝ) (θ ω θdd : ℝ → ℝ)
    (hω : ∀ t ∈ Set.Icc 0 ts, HasDerivWithinAt ω (θdd t) (Set.Icc 0 ts) t) :
    IsPendulumODESolutionOn mass len grav damp u ts x₀ (fun τ ↦ ![θ τ, ω τ]) ↔
      (θ 0 = x₀ 0 ∧ ω 0 = x₀ 1) ∧ ∀ t ∈ Set.Icc 0 ts,
        HasDerivWithinAt θ (ω t) (Set.Icc 0 ts) t ∧
        θdd t + (damp / mass) * ω t + (grav / len) * Real.sin (θ t) =
          (1 / (mass * len ^ 2)) * u 0 := by
  rw [isPendulumODESolutionOn_iff, show (fun τ ↦ ![θ τ, ω τ]) 0 = x₀ ↔ θ 0 = x₀ 0 ∧ ω 0 = x₀ 1 by
    simp [funext_iff, Fin.forall_fin_two]]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    pendulumVectorField_apply_zero, pendulumVectorField_apply_one]
  refine and_congr_right fun _ ↦ ⟨fun h1 ↦ ?_, fun heq ↦ ?_⟩
  · have hud := uniqueDiffOn_Icc hts t ht
    have hθdd := ((hω t ht).derivWithin hud).symm.trans (h1.derivWithin hud)
    linarith
  · rw [← (by linarith : θdd t =
      -(damp / mass) * ω t - (grav / len) * Real.sin (θ t) + (1 / (mass * len ^ 2)) * u 0)]
    exact hω t ht

/-- Explicit `ℝ≥0` Lipschitz constant `1 + |damp / mass| + |grav / len|` for
`pendulumVectorField` in the `ℓ^∞` metric on `Fin 2 → ℝ`. -/
noncomputable def pendulumLipschitzConst (mass len grav damp : ℝ) : NNReal :=
  ⟨1 + |damp / mass| + |grav / len|, by positivity⟩

lemma pendulumLipschitzConst_def (mass len grav damp : ℝ) :
    pendulumLipschitzConst mass len grav damp =
      ⟨1 + |damp / mass| + |grav / len|, by positivity⟩ := rfl

@[simp, grind =] lemma coe_pendulumLipschitzConst (mass len grav damp : ℝ) :
    ((pendulumLipschitzConst mass len grav damp : NNReal) : ℝ) =
      1 + |damp / mass| + |grav / len| := rfl

/-- `pendulumLipschitzConst` is bounded below by `1`. -/
theorem one_le_pendulumLipschitzConst (mass len grav damp : ℝ) :
    (1 : ℝ) ≤ pendulumLipschitzConst mass len grav damp := by
  rw [coe_pendulumLipschitzConst]; linarith [abs_nonneg (damp / mass), abs_nonneg (grav / len)]

/-- `pendulumLipschitzConst` is strictly positive for all real parameters. -/
theorem pendulumLipschitzConst_pos (mass len grav damp : ℝ) :
    (0 : ℝ) < pendulumLipschitzConst mass len grav damp :=
  lt_of_lt_of_le zero_lt_one (one_le_pendulumLipschitzConst mass len grav damp)

/-- Global Lipschitz continuity of `pendulumVectorField mass len grav damp u` on `Fin 2 → ℝ`. -/
theorem lipschitzWith_pendulumVectorField (mass len grav damp : ℝ) (u : Fin 1 → ℝ) :
    LipschitzWith (pendulumLipschitzConst mass len grav damp)
      (pendulumVectorField mass len grav damp u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [coe_pendulumLipschitzConst]
  have hr : 0 ≤ (1 + |damp / mass| + |grav / len|) * dist x y := by positivity
  rw [dist_pi_le_iff hr, Fin.forall_fin_two]
  refine ⟨(dist_le_pi_dist x y 1).trans (by
      nlinarith [dist_nonneg (x := x) (y := y), abs_nonneg (damp / mass), abs_nonneg (grav / len)]),
    ?_⟩
  simp only [pendulumVectorField_apply_one, Real.dist_eq]
  have hsub :
      (-(damp / mass) * x 1 - (grav / len) * Real.sin (x 0) + (1 / (mass * len ^ 2)) * u 0) -
      (-(damp / mass) * y 1 - (grav / len) * Real.sin (y 0) + (1 / (mass * len ^ 2)) * u 0) =
      -(damp / mass) * (x 1 - y 1) - (grav / len) * (Real.sin (x 0) - Real.sin (y 0)) := by ring
  have hdx0 : |x 0 - y 0| ≤ dist x y := by simpa [Real.dist_eq] using dist_le_pi_dist x y 0
  have hdx1 : |x 1 - y 1| ≤ dist x y := by simpa [Real.dist_eq] using dist_le_pi_dist x y 1
  have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ dist x y :=
    (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans hdx0
  rw [hsub]
  calc |-(damp / mass) * (x 1 - y 1) - (grav / len) * (Real.sin (x 0) - Real.sin (y 0))|
      ≤ |-(damp / mass) * (x 1 - y 1)| + |(grav / len) * (Real.sin (x 0) - Real.sin (y 0))| :=
        abs_sub _ _
    _ = |damp / mass| * |x 1 - y 1| + |grav / len| * |Real.sin (x 0) - Real.sin (y 0)| := by
        rw [abs_mul, abs_neg, abs_mul]
    _ ≤ |damp / mass| * dist x y + |grav / len| * dist x y := by gcongr
    _ ≤ (1 + |damp / mass| + |grav / len|) * dist x y := by
        nlinarith [dist_nonneg (x := x) (y := y)]

/-- Uniform Lipschitz bound on `pendulumVectorField` in the torque input `u` at fixed `x`. -/
theorem dist_pendulumVectorField_control_le (mass len grav damp : ℝ)
    (u₁ u₂ : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    dist (pendulumVectorField mass len grav damp u₁ x)
      (pendulumVectorField mass len grav damp u₂ x) ≤
      |1 / (mass * len ^ 2)| * dist u₁ u₂ := by
  have hr : 0 ≤ |1 / (mass * len ^ 2)| * dist u₁ u₂ := by positivity
  rw [dist_pi_le_iff hr, Fin.forall_fin_two]
  refine ⟨by simp only [pendulumVectorField_apply_zero, dist_self]; exact hr, ?_⟩
  simp only [pendulumVectorField_apply_one, Real.dist_eq]
  rw [show (-(damp / mass) * x 1 - (grav / len) * Real.sin (x 0) + (1 / (mass * len ^ 2)) * u₁ 0) -
      (-(damp / mass) * x 1 - (grav / len) * Real.sin (x 0) + (1 / (mass * len ^ 2)) * u₂ 0) =
      (1 / (mass * len ^ 2)) * (u₁ 0 - u₂ 0) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using dist_le_pi_dist u₁ u₂ 0) (abs_nonneg _)

private lemma glue_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {t₀ t₁ t₂ : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {α₁ α₂ : ℝ → E} (hjoin : α₂ t₁ = α₁ t₁)
    (hd₁ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt α₁ (v (α₁ t)) (Set.Icc t₀ t₁) t)
    (hd₂ : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt α₂ (v (α₂ t)) (Set.Icc t₁ t₂) t) :
    let α : ℝ → E := fun t ↦ if t ≤ t₁ then α₁ t else α₂ t
    α t₀ = α₁ t₀ ∧ (∀ t ∈ Set.Icc t₁ t₂, α t = α₂ t) ∧
      ∀ t ∈ Set.Icc t₀ t₂, HasDerivWithinAt α (v (α t)) (Set.Icc t₀ t₂) t := by
  intro α
  have heq₁ : Set.EqOn α α₁ (Set.Icc t₀ t₁) := fun _ hs ↦ ite_eq_left hs.2
  have heq₂ : Set.EqOn α α₂ (Set.Icc t₁ t₂) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt <;> [simp [α, hjoin]; exact ite_eq_right hlt.not_ge]
  refine ⟨ite_eq_left ht₀₁, heq₂, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · exact ((heq₁ ⟨ht.1, hlt.le⟩).symm ▸ (hd₁ t ⟨ht.1, hlt.le⟩).congr_of_mem heq₁
      ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio t₁, Iio_mem_nhds hlt, fun _ hs ↦ ⟨hs.2.1, hs.1.le⟩⟩)
  · have hdl := (heq₁ ⟨ht₀₁, le_rfl⟩).symm ▸ (hd₁ t ⟨ht₀₁, le_rfl⟩).congr_of_mem heq₁ ⟨ht₀₁, le_rfl⟩
    have hdr := (heq₂ ⟨le_rfl, ht₁₂⟩).symm ▸ (hd₂ t ⟨le_rfl, ht₁₂⟩).congr_of_mem heq₂ ⟨le_rfl, ht₁₂⟩
    simpa only [Set.Icc_union_Icc_eq_Icc ht₀₁ ht₁₂] using hdl.union hdr
  · exact ((heq₂ ⟨hgt.le, ht.2⟩).symm ▸ (hd₂ t ⟨hgt.le, ht.2⟩).congr_of_mem heq₂
      ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi t₁, Ioi_mem_nhds hgt, fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩⟩)

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α α' : ℝ → E} {ts : ℝ}
    (hd : ∀ t ∈ Set.Icc 0 ts, HasDerivWithinAt α (α' t) (Set.Icc 0 ts) t) :
    ∀ t ∈ Set.Ico 0 ts, HasDerivWithinAt α (α' t) (Set.Ici t) t := fun t ht ↦
  (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Set.Iio ts, Iio_mem_nhds ht.2, fun _ hs ↦ ⟨ht.1.trans hs.2, hs.1.le⟩⟩)

/-- Global existence of a solution to the simple pendulum ODE on `Set.Icc 0 ts` (`0 ≤ ts`). -/
theorem exists_pendulumODE_on_Icc (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    {ts : ℝ} (hts : 0 ≤ ts) (x₀ : Fin 2 → ℝ) :
    ∃ α : ℝ → Fin 2 → ℝ, IsPendulumODESolutionOn mass len grav damp u ts x₀ α := by
  set vf : (Fin 2 → ℝ) → (Fin 2 → ℝ) := pendulumVectorField mass len grav damp u
  set K : NNReal := pendulumLipschitzConst mass len grav damp
  have hlip : LipschitzWith K vf := lipschitzWith_pendulumVectorField mass len grav damp u
  set N : ℕ := Nat.ceil (2 * (K : ℝ) * ts) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  set δ : ℝ := ts / N
  have hδ_nn : 0 ≤ δ := div_nonneg hts hN_pos.le
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
    have hceil : 2 * (K : ℝ) * ts ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [show (K : ℝ) * δ = ((K : ℝ) * ts) / N by dsimp [δ]; ring, div_le_iff₀ hN_pos]; linarith
  have hind : ∀ k : ℕ, k ≤ N → ∃ α : ℝ → Fin 2 → ℝ, α 0 = x₀ ∧
      ∀ t ∈ Set.Icc 0 ((k : ℝ) * δ),
        HasDerivWithinAt α (vf (α t)) (Set.Icc 0 ((k : ℝ) * δ)) t := by
    intro k hk; induction k with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul] at ht ⊢
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto_slope]; simp
    | succ m ih =>
      obtain ⟨α₁, hα₁_0, hd₁⟩ := ih (Nat.le_of_succ_le hk)
      set t₁ : ℝ := (m : ℝ) * δ
      set t₂ : ℝ := ((m + 1 : ℕ) : ℝ) * δ
      have ht₀₁ : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg m) hδ_nn
      have ht₂_eq : t₂ = t₁ + δ := by dsimp [t₁, t₂]; push_cast; ring
      have ht₁₂ : t₁ ≤ t₂ := by linarith
      set M₀ : NNReal := ⟨‖vf (α₁ t₁)‖, norm_nonneg _⟩
      set a : NNReal := 2 * M₀ * Real.toNNReal (t₂ - t₁)
      set L : NNReal := M₀ + K * a
      have hpl : IsPicardLindelof (fun _ : ℝ ↦ vf) ⟨t₁, ⟨le_rfl, ht₁₂⟩⟩ (α₁ t₁) a 0 L K := by
        refine ⟨fun _ _ ↦ hlip.lipschitzOnWith, fun _ _ ↦ continuousOn_const,
          fun _ _ x hx ↦ ?_, ?_⟩
        · exact ((norm_le_insert' (vf x) (vf (α₁ t₁))).trans_eq (by rw [dist_eq_norm])).trans
            ((add_le_add le_rfl ((hlip.dist_le_mul x (α₁ t₁)).trans
              (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) K.coe_nonneg))).trans_eq
              (by push_cast [L, M₀]; rfl))
        · simp only [sub_self, NNReal.coe_zero, sub_zero, max_eq_left (sub_nonneg.mpr ht₁₂)]
          have ha_eq : (a : ℝ) = 2 * (M₀ : ℝ) * δ := by
            push_cast [a]
            rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht₁₂), ht₂_eq, add_sub_cancel_left]
          have hL_eq : (L : ℝ) = (M₀ : ℝ) + (K : ℝ) * (a : ℝ) := by push_cast [L]; rfl
          rw [hL_eq, ht₂_eq, add_sub_cancel_left]; nlinarith [a.coe_nonneg, ha_eq]
      obtain ⟨α₂, hα₂_t₁, hd₂⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      obtain ⟨h0, -, hd⟩ := glue_hasDerivWithinAt_Icc ht₀₁ ht₁₂ hα₂_t₁ hd₁ hd₂
      exact ⟨fun t ↦ if t ≤ t₁ then α₁ t else α₂ t, h0.trans hα₁_0, hd⟩
  obtain ⟨α, hα0, hd⟩ := hind N le_rfl
  rw [show (N : ℝ) * δ = ts from mul_div_cancel₀ ts hN_pos.ne'] at hd
  exact ⟨α, hα0, hd⟩

/-- Uniqueness on `Set.Icc 0 ts` (`0 ≤ ts`) for solutions of the simple pendulum ODE. -/
theorem pendulumODE_unique_on_Icc {mass len grav damp : ℝ} {u : Fin 1 → ℝ}
    {ts : ℝ} {x₀ : Fin 2 → ℝ} {α₁ α₂ : ℝ → Fin 2 → ℝ}
    (h₁ : IsPendulumODESolutionOn mass len grav damp u ts x₀ α₁)
    (h₂ : IsPendulumODESolutionOn mass len grav damp u ts x₀ α₂) :
    Set.EqOn α₁ α₂ (Set.Icc 0 ts) :=
  ODE_solution_unique (fun _ ↦ lipschitzWith_pendulumVectorField mass len grav damp u)
    h₁.continuousOn (hasDerivWithinAt_Ici_of_Icc h₁.2)
    h₂.continuousOn (hasDerivWithinAt_Ici_of_Icc h₂.2) (h₁.1.trans h₂.1.symm)

/-- Global existence and uniqueness on `Set.Icc 0 ts` (`0 ≤ ts`) for the simple pendulum ODE. -/
theorem existsUnique_pendulumODE_on_Icc (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    {ts : ℝ} (hts : 0 ≤ ts) (x₀ : Fin 2 → ℝ) :
    (∃ α, IsPendulumODESolutionOn mass len grav damp u ts x₀ α) ∧
      ∀ α₁ α₂, IsPendulumODESolutionOn mass len grav damp u ts x₀ α₁ →
        IsPendulumODESolutionOn mass len grav damp u ts x₀ α₂ →
          Set.EqOn α₁ α₂ (Set.Icc 0 ts) :=
  ⟨exists_pendulumODE_on_Icc mass len grav damp u hts x₀,
    fun _ _ h₁ h₂ ↦ pendulumODE_unique_on_Icc h₁ h₂⟩

/-- Sampled-data state transition map for the simple pendulum over sample period `ts`: for `0 ≤ ts`,
evaluates the unique ODE solution on `Set.Icc 0 ts` from `x₀` under `u` at time `ts` (and returns
`x₀` if `ts < 0`). -/
noncomputable def pendulumStep (mass len grav damp ts : ℝ)
    (x₀ : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  if hts : 0 ≤ ts then (exists_pendulumODE_on_Icc mass len grav damp u hts x₀).choose ts else x₀

lemma pendulumStep_def (mass len grav damp ts : ℝ) (x₀ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    pendulumStep mass len grav damp ts x₀ u =
      if hts : 0 ≤ ts then
        (exists_pendulumODE_on_Icc mass len grav damp u hts x₀).choose ts
      else x₀ := rfl

/-- When `ts < 0`, `pendulumStep` returns `x₀`. -/
theorem pendulumStep_of_neg (mass len grav damp : ℝ) {ts : ℝ} (hts : ts < 0)
    (x₀ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    pendulumStep mass len grav damp ts x₀ u = x₀ := dite_eq_right hts.not_ge

/-- Specification of `pendulumStep` for `0 ≤ ts`: there exists a solution `α` on `Set.Icc 0 ts`
with `pendulumStep mass len grav damp ts x₀ u = α ts`. -/
theorem pendulumStep_spec (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    {ts : ℝ} (hts : 0 ≤ ts) (x₀ : Fin 2 → ℝ) :
    ∃ α, IsPendulumODESolutionOn mass len grav damp u ts x₀ α ∧
      pendulumStep mass len grav damp ts x₀ u = α ts :=
  ⟨(exists_pendulumODE_on_Icc mass len grav damp u hts x₀).choose,
    (exists_pendulumODE_on_Icc mass len grav damp u hts x₀).choose_spec, dite_eq_left hts⟩

/-- Any ODE solution `α` on `Set.Icc 0 ts` (`0 ≤ ts`) from `x₀` under `u` evaluates at `ts` to
`pendulumStep mass len grav damp ts x₀ u`. -/
theorem pendulumStep_eq_of_isPendulumODESolutionOn {mass len grav damp : ℝ} {u : Fin 1 → ℝ}
    {ts : ℝ} (hts : 0 ≤ ts) {x₀ : Fin 2 → ℝ} {α : ℝ → Fin 2 → ℝ}
    (hα : IsPendulumODESolutionOn mass len grav damp u ts x₀ α) :
    pendulumStep mass len grav damp ts x₀ u = α ts := by
  obtain ⟨β, hβ, hstep⟩ := pendulumStep_spec mass len grav damp u hts x₀
  exact hstep.trans (pendulumODE_unique_on_Icc hβ hα ⟨hts, le_rfl⟩)

@[simp, grind =] theorem pendulumStep_zero (mass len grav damp : ℝ)
    (x₀ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    pendulumStep mass len grav damp 0 x₀ u = x₀ := by
  obtain ⟨α, hα, hstep⟩ := pendulumStep_spec mass len grav damp u le_rfl x₀
  exact hstep.trans hα.1

/-- For `0 ≤ ts`, `t ↦ pendulumStep mass len grav damp t x₀ u` solves the pendulum ODE on
`Set.Icc 0 ts`. -/
theorem isPendulumODESolutionOn_pendulumStep (mass len grav damp : ℝ) (u : Fin 1 → ℝ)
    {ts : ℝ} (hts : 0 ≤ ts) (x₀ : Fin 2 → ℝ) :
    IsPendulumODESolutionOn mass len grav damp u ts x₀
      (fun t ↦ pendulumStep mass len grav damp t x₀ u) := by
  obtain ⟨α, hα, -⟩ := pendulumStep_spec mass len grav damp u hts x₀
  have heq : Set.EqOn (fun t ↦ pendulumStep mass len grav damp t x₀ u) α (Set.Icc 0 ts) :=
    fun t ht ↦ pendulumStep_eq_of_isPendulumODESolutionOn ht.1 ⟨hα.1, fun s hs ↦
      (hα.2 s ⟨hs.1, hs.2.trans ht.2⟩).mono fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩⟩
  refine ⟨pendulumStep_zero mass len grav damp x₀ u, fun t ht ↦ ?_⟩
  rw [heq ht]; exact (hα.2 t ht).congr_of_mem heq ht

/-- Flow semigroup law for `pendulumStep` over nonnegative intervals `0 ≤ t₁` and `0 ≤ t₂`. -/
theorem pendulumStep_add (mass len grav damp : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (x₀ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    pendulumStep mass len grav damp (t₁ + t₂) x₀ u =
      pendulumStep mass len grav damp t₂ (pendulumStep mass len grav damp t₁ x₀ u) u := by
  set α₁ : ℝ → Fin 2 → ℝ := fun t ↦ pendulumStep mass len grav damp t x₀ u
  set α₂ : ℝ → Fin 2 → ℝ := fun t ↦ pendulumStep mass len grav damp t (α₁ t₁) u
  have hα₁ : IsPendulumODESolutionOn mass len grav damp u t₁ x₀ α₁ :=
    isPendulumODESolutionOn_pendulumStep mass len grav damp u ht₁ x₀
  have hα₂ : IsPendulumODESolutionOn mass len grav damp u t₂ (α₁ t₁) α₂ :=
    isPendulumODESolutionOn_pendulumStep mass len grav damp u ht₂ (α₁ t₁)
  set β₂ : ℝ → Fin 2 → ℝ := fun t ↦ α₂ (t - t₁)
  have hjoin : β₂ t₁ = α₁ t₁ := by simp [β₂, α₂]
  have hd₂ : ∀ t ∈ Set.Icc t₁ (t₁ + t₂),
      HasDerivWithinAt β₂ (pendulumVectorField mass len grav damp u (β₂ t))
        (Set.Icc t₁ (t₁ + t₂)) t := by
    intro t ht
    have hsub : Set.MapsTo (fun τ ↦ τ - t₁) (Set.Icc t₁ (t₁ + t₂)) (Set.Icc 0 t₂) :=
      fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.1, sub_le_iff_le_add'.mpr hτ.2⟩
    have hshift : HasDerivWithinAt (fun τ ↦ τ - t₁) 1 (Set.Icc t₁ (t₁ + t₂)) t := by
      simpa using ((hasDerivAt_id' t).sub_const t₁).hasDerivWithinAt
    have hcomp := HasDerivWithinAt.scomp t
      (hα₂.2 (t - t₁) (hsub ht)) hshift hsub
    simpa only [Function.comp_def, one_smul] using hcomp
  obtain ⟨h0, heq₂, hd⟩ :=
    glue_hasDerivWithinAt_Icc ht₁ (le_add_of_nonneg_right ht₂) hjoin hα₁.2 hd₂
  have hsol : IsPendulumODESolutionOn mass len grav damp u (t₁ + t₂) x₀
      (fun t ↦ if t ≤ t₁ then α₁ t else β₂ t) :=
    isPendulumODESolutionOn_iff.mpr ⟨h0.trans hα₁.1, hd⟩
  exact (pendulumStep_eq_of_isPendulumODESolutionOn (add_nonneg ht₁ ht₂) hsol).trans
    ((heq₂ (t₁ + t₂) ⟨le_add_of_nonneg_right ht₂, le_rfl⟩).trans (by simp [β₂, α₂, α₁]))

/-- Gronwall perturbation bound on `pendulumStep` over `[0, ts]` (`0 ≤ ts`). -/
theorem dist_pendulumStep_le (mass len grav damp : ℝ) {ts : ℝ} (hts : 0 ≤ ts)
    (x₁ x₂ : Fin 2 → ℝ) (u₁ u₂ : Fin 1 → ℝ) :
    dist (pendulumStep mass len grav damp ts x₁ u₁)
      (pendulumStep mass len grav damp ts x₂ u₂) ≤
      dist x₁ x₂ * Real.exp (pendulumLipschitzConst mass len grav damp * ts) +
        (|1 / (mass * len ^ 2)| * dist u₁ u₂) / pendulumLipschitzConst mass len grav damp *
          (Real.exp (pendulumLipschitzConst mass len grav damp * ts) - 1) := by
  set K : NNReal := pendulumLipschitzConst mass len grav damp
  have hK_ne : (K : ℝ) ≠ 0 := (pendulumLipschitzConst_pos mass len grav damp).ne'
  obtain ⟨α₁, hα₁, hstep₁⟩ := pendulumStep_spec mass len grav damp u₁ hts x₁
  obtain ⟨α₂, hα₂, hstep₂⟩ := pendulumStep_spec mass len grav damp u₂ hts x₂
  have hgron := dist_le_of_approx_trajectories_ODE
    (v := fun _ ↦ pendulumVectorField mass len grav damp u₁)
    (K := K) (f := α₁) (f' := fun t ↦ pendulumVectorField mass len grav damp u₁ (α₁ t))
    (g := α₂) (g' := fun t ↦ pendulumVectorField mass len grav damp u₂ (α₂ t))
    (εf := 0) (εg := |1 / (mass * len ^ 2)| * dist u₁ u₂) (δ := dist x₁ x₂) (a := 0) (b := ts)
    (fun _ ↦ lipschitzWith_pendulumVectorField mass len grav damp u₁)
    hα₁.continuousOn (hasDerivWithinAt_Ici_of_Icc hα₁.2) (fun _ _ ↦ by simp)
    hα₂.continuousOn (hasDerivWithinAt_Ici_of_Icc hα₂.2)
    (fun t _ ↦ by rw [dist_comm]; exact dist_pendulumVectorField_control_le _ _ _ _ u₁ u₂ (α₂ t))
    (by rw [hα₁.1, hα₂.1]) ts ⟨hts, le_rfl⟩
  rw [hstep₁, hstep₂]
  simpa [gronwallBound_of_K_ne_0 hK_ne, zero_add, sub_zero] using hgron

/-- Explicit `ℝ≥0` joint Lipschitz constant for `Function.uncurry (pendulumStep ... ts)`. -/
noncomputable def pendulumStepLipschitzConst (mass len grav damp ts : ℝ) : NNReal :=
  if 0 ≤ ts then
    let K : ℝ := pendulumLipschitzConst mass len grav damp
    Real.toNNReal (Real.exp (K * ts) + |1 / (mass * len ^ 2)| / K * (Real.exp (K * ts) - 1))
  else 1

lemma pendulumStepLipschitzConst_def (mass len grav damp ts : ℝ) :
    pendulumStepLipschitzConst mass len grav damp ts =
      if 0 ≤ ts then
        let K : ℝ := pendulumLipschitzConst mass len grav damp
        Real.toNNReal (Real.exp (K * ts) + |1 / (mass * len ^ 2)| / K * (Real.exp (K * ts) - 1))
      else 1 := rfl

/-- Value of `pendulumStepLipschitzConst` for `0 ≤ ts`. -/
theorem coe_pendulumStepLipschitzConst_of_nonneg (mass len grav damp : ℝ)
    {ts : ℝ} (hts : 0 ≤ ts) :
    ((pendulumStepLipschitzConst mass len grav damp ts : NNReal) : ℝ) =
      Real.exp (pendulumLipschitzConst mass len grav damp * ts) +
        |1 / (mass * len ^ 2)| / pendulumLipschitzConst mass len grav damp *
          (Real.exp (pendulumLipschitzConst mass len grav damp * ts) - 1) := by
  rw [pendulumStepLipschitzConst_def, ite_eq_left hts]
  set K : NNReal := pendulumLipschitzConst mass len grav damp
  have hexp : 0 ≤ Real.exp ((K : ℝ) * ts) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg hts))
  exact Real.coe_toNNReal _ (by positivity)

/-- Global joint Lipschitz continuity of `(x₀, u) ↦ pendulumStep mass len grav damp ts x₀ u`. -/
theorem lipschitzWith_uncurry_pendulumStep (mass len grav damp ts : ℝ) :
    LipschitzWith (pendulumStepLipschitzConst mass len grav damp ts)
      (Function.uncurry (pendulumStep mass len grav damp ts)) := by
  refine LipschitzWith.of_dist_le_mul fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ ↦ ?_
  have h1 : dist x₁ x₂ ≤ dist (x₁, u₁) (x₂, u₂) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist u₁ u₂ ≤ dist (x₁, u₁) (x₂, u₂) := by rw [Prod.dist_eq]; exact le_max_right _ _
  rcases le_or_gt 0 ts with hts | hts
  · rw [coe_pendulumStepLipschitzConst_of_nonneg mass len grav damp hts]
    set K : NNReal := pendulumLipschitzConst mass len grav damp
    have hexp : 0 ≤ Real.exp ((K : ℝ) * ts) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg hts))
    calc dist (pendulumStep mass len grav damp ts x₁ u₁)
          (pendulumStep mass len grav damp ts x₂ u₂)
        ≤ dist x₁ x₂ * Real.exp ((K : ℝ) * ts) +
            (|1 / (mass * len ^ 2)| * dist u₁ u₂) / (K : ℝ) *
              (Real.exp ((K : ℝ) * ts) - 1) :=
          dist_pendulumStep_le mass len grav damp hts x₁ x₂ u₁ u₂
      _ ≤ dist (x₁, u₁) (x₂, u₂) * Real.exp ((K : ℝ) * ts) +
            (|1 / (mass * len ^ 2)| * dist (x₁, u₁) (x₂, u₂)) / (K : ℝ) *
              (Real.exp ((K : ℝ) * ts) - 1) := by gcongr
      _ = (Real.exp ((K : ℝ) * ts) +
            |1 / (mass * len ^ 2)| / (K : ℝ) * (Real.exp ((K : ℝ) * ts) - 1)) *
            dist (x₁, u₁) (x₂, u₂) := by ring
  · rw [pendulumStepLipschitzConst_def, ite_eq_right hts.not_ge]
    simpa [pendulumStep_of_neg mass len grav damp hts] using h1

/-- Joint continuity of `(x₀, u) ↦ pendulumStep mass len grav damp ts x₀ u`. -/
theorem continuous_uncurry_pendulumStep (mass len grav damp ts : ℝ) :
    Continuous (Function.uncurry (pendulumStep mass len grav damp ts)) :=
  (lipschitzWith_uncurry_pendulumStep mass len grav damp ts).continuous

private lemma pendulumVectorField_equilibrium_eq_zero_iff {mass len grav damp θRef uEq : ℝ}
    (hmass : 0 < mass) (hlen : 0 < len) :
    pendulumVectorField mass len grav damp ![uEq] ![θRef, 0] = 0 ↔
      uEq = mass * grav * len * Real.sin θRef := by
  have hm_ne : mass ≠ 0 := hmass.ne'
  have hl_ne : len ≠ 0 := hlen.ne'
  rw [funext_iff, Fin.forall_fin_two]
  simp only [pendulumVectorField_apply_zero, pendulumVectorField_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, mul_zero, zero_sub, true_and]
  constructor <;> intro h
  · have h' : (1 / (mass * len ^ 2)) * uEq = (grav / len) * Real.sin θRef := by linarith
    calc uEq = (mass * len ^ 2) * ((1 / (mass * len ^ 2)) * uEq) := by field_simp
      _ = (mass * len ^ 2) * ((grav / len) * Real.sin θRef) := by rw [h']
      _ = mass * grav * len * Real.sin θRef := by field_simp
  · subst h; field_simp; ring

/-- When `0 < mass`, `0 < len`, `0 ≤ ts`, and `uEq = mass * grav * len * Real.sin θRef`,
`![θRef, 0]` is a fixed point of `pendulumStep mass len grav damp ts · ![uEq]`. -/
theorem pendulumStep_equilibrium_of_torque {mass len grav damp ts θRef uEq : ℝ}
    (hmass : 0 < mass) (hlen : 0 < len) (hts : 0 ≤ ts)
    (hu : uEq = mass * grav * len * Real.sin θRef) :
    pendulumStep mass len grav damp ts ![θRef, 0] ![uEq] = ![θRef, 0] := by
  have hv0 := (pendulumVectorField_equilibrium_eq_zero_iff (damp := damp) hmass hlen).mpr hu
  refine pendulumStep_eq_of_isPendulumODESolutionOn (α := fun _ ↦ ![θRef, 0]) hts
    ⟨rfl, fun t _ ↦ ?_⟩
  rw [hv0]; exact hasDerivWithinAt_const t (Set.Icc 0 ts) ![θRef, 0]

/-- Stationary continuous-time equilibrium characterization (`0 < mass`, `0 < len`, `0 < ts`):
`pendulumStep mass len grav damp t ![θRef, 0] ![uEq] = ![θRef, 0]` holds for all
`t ∈ Set.Icc 0 ts` if and only if `uEq = mass * grav * len * Real.sin θRef`. -/
theorem pendulumStep_stationary_equilibrium_iff {mass len grav damp ts θRef uEq : ℝ}
    (hmass : 0 < mass) (hlen : 0 < len) (hts : 0 < ts) :
    (∀ t ∈ Set.Icc 0 ts, pendulumStep mass len grav damp t ![θRef, 0] ![uEq] = ![θRef, 0]) ↔
      uEq = mass * grav * len * Real.sin θRef := by
  refine ⟨fun hconst ↦ ?_, fun hu t ht ↦ pendulumStep_equilibrium_of_torque hmass hlen ht.1 hu⟩
  have hsol := isPendulumODESolutionOn_pendulumStep mass len grav damp ![uEq] hts.le ![θRef, 0]
  have hd0 := hsol.2 0 ⟨le_rfl, hts.le⟩
  dsimp only at hd0; rw [pendulumStep_zero] at hd0
  have hdc : HasDerivWithinAt (fun t ↦ pendulumStep mass len grav damp t ![θRef, 0] ![uEq])
      0 (Set.Icc 0 ts) 0 :=
    (hasDerivWithinAt_const 0 (Set.Icc 0 ts) ![θRef, 0]).congr_of_mem hconst ⟨le_rfl, hts.le⟩
  have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 ts) 0 := uniqueDiffOn_Icc hts 0 ⟨le_rfl, hts.le⟩
  exact (pendulumVectorField_equilibrium_eq_zero_iff hmass hlen).mp
    ((hd0.derivWithin hud).symm.trans (hdc.derivWithin hud))

/-- Single-sample equilibrium characterization for strictly damped pendulums (`0 < damp`,
`0 < mass`, `0 < len`, `0 < ts`): mechanical energy dissipation forces any trajectory returning to
`![θRef, 0]` at time `ts` to stay constant, so `pendulumStep ... ts ![θRef, 0] ![uEq] = ![θRef, 0]`
holds if and only if `uEq = mass * grav * len * Real.sin θRef`. -/
theorem pendulumStep_damped_equilibrium_iff {mass len grav damp ts θRef uEq : ℝ}
    (hmass : 0 < mass) (hlen : 0 < len) (hdamp : 0 < damp) (hts : 0 < ts) :
    pendulumStep mass len grav damp ts ![θRef, 0] ![uEq] = ![θRef, 0] ↔
      uEq = mass * grav * len * Real.sin θRef := by
  refine ⟨fun hstep ↦ ?_, fun hu ↦ pendulumStep_equilibrium_of_torque hmass hlen hts.le hu⟩
  set α : ℝ → Fin 2 → ℝ := fun t ↦ pendulumStep mass len grav damp t ![θRef, 0] ![uEq]
  have hsol : IsPendulumODESolutionOn mass len grav damp ![uEq] ts ![θRef, 0] α :=
    isPendulumODESolutionOn_pendulumStep mass len grav damp ![uEq] hts.le ![θRef, 0]
  have hα0 : α 0 = ![θRef, 0] := hsol.1
  have hαts : α ts = ![θRef, 0] := hstep
  have h0_cont : ContinuousOn (fun t ↦ α t 0) (Set.Icc 0 ts) :=
    (continuous_apply 0).comp_continuousOn hsol.continuousOn
  have h1_cont : ContinuousOn (fun t ↦ α t 1) (Set.Icc 0 ts) :=
    (continuous_apply 1).comp_continuousOn hsol.continuousOn
  let E : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (α t 1) ^ 2 - (grav / len) * Real.cos (α t 0) -
      (1 / (mass * len ^ 2)) * uEq * α t 0
  have hE_cont : ContinuousOn E (Set.Icc 0 ts) :=
    ((continuousOn_const.mul (h1_cont.pow 2)).sub
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn h0_cont))).sub
      (continuousOn_const.mul h0_cont)
  have hE_deriv : ∀ t ∈ Set.Ioo 0 ts, HasDerivAt E (-(damp / mass) * (α t 1) ^ 2) t := by
    intro t ht
    have hd := (hsol.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hd0 : HasDerivAt (fun τ ↦ α τ 0) (α t 1) t := by simpa using (hasDerivAt_pi.mp hd) 0
    have hd1 : HasDerivAt (fun τ ↦ α τ 1)
        (-(damp / mass) * α t 1 - (grav / len) * Real.sin (α t 0) +
          (1 / (mass * len ^ 2)) * uEq) t := by simpa using (hasDerivAt_pi.mp hd) 1
    convert (((hd1.pow 2).const_mul (1 / 2 : ℝ)).sub ((hd0.cos).const_mul (grav / len))).sub
      (hd0.const_mul ((1 / (mass * len ^ 2)) * uEq)) using 1
    ring
  have hE_anti : AntitoneOn E (Set.Icc 0 ts) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ts) hE_cont ?_ ?_
    · rw [interior_Icc]; exact fun t ht ↦ (hE_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hE_deriv t ht).deriv]
      have hdm : 0 ≤ damp / mass := div_nonneg hdamp.le hmass.le
      nlinarith [sq_nonneg (α t 1)]
  have hE_ends : E 0 = E ts := by simp [E, hα0, hαts]
  have hE_const : ∀ t ∈ Set.Icc 0 ts, E t = E 0 := fun t ht ↦
    le_antisymm (hE_anti ⟨le_rfl, hts.le⟩ ht ht.1)
      (hE_ends.symm ▸ hE_anti ht ⟨hts.le, le_rfl⟩ ht.2)
  have hω_zero : ∀ t ∈ Set.Ioo 0 ts, α t 1 = 0 := by
    intro t ht
    have hE0 : HasDerivAt E 0 t :=
      (hasDerivAt_const t (E 0)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun τ hτ ↦ hE_const τ hτ)
    have hdm_ne : -(damp / mass) ≠ 0 := neg_ne_zero.mpr (div_pos hdamp hmass).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ((hE_deriv t ht).unique hE0)).resolve_left hdm_ne)
  have hθ_deriv : ∀ t ∈ Set.Ioo 0 ts, HasDerivAt (fun τ ↦ α τ 0) 0 t := fun t ht ↦ by
    have hd := (hsol.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa [hω_zero t ht] using (hasDerivAt_pi.mp hd) 0
  have hθ_anti : AntitoneOn (fun τ ↦ α τ 0) (Set.Icc 0 ts) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ts) h0_cont ?_ ?_
    · rw [interior_Icc]; exact fun t ht ↦ (hθ_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hθ_deriv t ht).deriv]
  have hθ_const : ∀ t ∈ Set.Icc 0 ts, α t 0 = θRef := fun t ht ↦
    le_antisymm ((hθ_anti ⟨le_rfl, hts.le⟩ ht ht.1).trans_eq (by simp [hα0]))
      ((by simp [hαts] : α ts 0 = θRef) ▸ hθ_anti ht ⟨hts.le, le_rfl⟩ ht.2)
  refine (pendulumStep_stationary_equilibrium_iff (damp := damp) hmass hlen hts).mp fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hα0
  · rcases eq_or_lt_of_le ht.2 with rfl | htts
    · exact hαts
    · exact funext <| Fin.forall_fin_two.mpr ⟨hθ_const t ht, hω_zero t ⟨ht0, htts⟩⟩

end PendulumODE

/-! ### Minimum-time inverted pendulum (Section V.A) -/

section InvertedPendulum

/-- Indicator stage cost for the minimum-time inverted pendulum: `0` inside the open target box
`|x 0 - π| < 2 * dx 0 ∧ |x 1| < 2 * dx 1` around `(π, 0)`, and `1` elsewhere. -/
noncomputable def invertedPendulumCost (dx : Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  if |x 0 - Real.pi| < 2 * dx 0 ∧ |x 1| < 2 * dx 1 then 0 else 1

lemma invertedPendulumCost_def (dx : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    invertedPendulumCost dx x =
      if |x 0 - Real.pi| < 2 * dx 0 ∧ |x 1| < 2 * dx 1 then 0 else 1 := rfl

/-- `invertedPendulumCost dx x` vanishes iff `x` lies in the open `2 * dx` box around `(π, 0)`. -/
theorem invertedPendulumCost_eq_zero_iff (dx : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    invertedPendulumCost dx x = 0 ↔ |x 0 - Real.pi| < 2 * dx 0 ∧ |x 1| < 2 * dx 1 := by
  rw [invertedPendulumCost_def]; split_ifs with h <;> simp [h]

/-- `invertedPendulumCost dx x` equals `1` iff `x` lies outside the open `2 * dx` box. -/
theorem invertedPendulumCost_eq_one_iff (dx : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    invertedPendulumCost dx x = 1 ↔ ¬ (|x 0 - Real.pi| < 2 * dx 0 ∧ |x 1| < 2 * dx 1) := by
  rw [invertedPendulumCost_def]; split_ifs with h <;> simp [h]

/-- Nonnegativity `0 ≤ invertedPendulumCost dx x`. -/
theorem invertedPendulumCost_nonneg (dx : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    0 ≤ invertedPendulumCost dx x := by rw [invertedPendulumCost_def]; split_ifs <;> norm_num

/-- Upper bound `invertedPendulumCost dx x ≤ 1`. -/
theorem invertedPendulumCost_le_one (dx : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    invertedPendulumCost dx x ≤ 1 := by rw [invertedPendulumCost_def]; split_ifs <;> norm_num

/-- When both grid spacings are positive, `invertedPendulumCost` vanishes at `![Real.pi, 0]`. -/
theorem invertedPendulumCost_upright {dx : Fin 2 → ℝ} (h0 : 0 < dx 0) (h1 : 0 < dx 1) :
    invertedPendulumCost dx ![Real.pi, 0] = 0 := by
  rw [invertedPendulumCost_eq_zero_iff]; simp [h0, h1]

/-- When `2 * dx 0 ≤ π`, `invertedPendulumCost` evaluates to `1` at `![0, 0]`. -/
theorem invertedPendulumCost_downward {dx : Fin 2 → ℝ} (hdx : 2 * dx 0 ≤ Real.pi) :
    invertedPendulumCost dx ![0, 0] = 1 := by
  rw [invertedPendulumCost_eq_one_iff]; rintro ⟨h0, -⟩
  simp only [Matrix.cons_val_zero, zero_sub, abs_neg, abs_of_pos Real.pi_pos] at h0; linarith

/-- Inequality constraint map `g(x, u) ≤ 0` for the minimum-time inverted pendulum encoding
`|u 0| ≤ 1`, `-2 ≤ x 0 ≤ 7 / 2`, and `-3 / 2 ≤ x 1 ≤ 2`. -/
noncomputable def invertedPendulumConstraint (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 3 → ℝ :=
  ![|u 0| - 1, max (-2 - x 0) (x 0 - 7 / 2), max (-3 / 2 - x 1) (x 1 - 2)]

lemma invertedPendulumConstraint_def (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    invertedPendulumConstraint x u =
      ![|u 0| - 1, max (-2 - x 0) (x 0 - 7 / 2), max (-3 / 2 - x 1) (x 1 - 2)] := rfl

@[simp, grind =] lemma invertedPendulumConstraint_apply_zero (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    invertedPendulumConstraint x u 0 = |u 0| - 1 := rfl

@[simp, grind =] lemma invertedPendulumConstraint_apply_one (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    invertedPendulumConstraint x u 1 = max (-2 - x 0) (x 0 - 7 / 2) := rfl

@[simp, grind =] lemma invertedPendulumConstraint_apply_two (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    invertedPendulumConstraint x u 2 = max (-3 / 2 - x 1) (x 1 - 2) := rfl

/-- Characterization of `invertedPendulumConstraint x u ≤ 0` as the state-control box
`|u 0| ≤ 1 ∧ x 0 ∈ [-2, 7 / 2] ∧ x 1 ∈ [-3 / 2, 2]`. -/
@[simp, grind =] theorem invertedPendulumConstraint_nonpos_iff
    {x : Fin 2 → ℝ} {u : Fin 1 → ℝ} :
    invertedPendulumConstraint x u ≤ 0 ↔
      |u 0| ≤ 1 ∧ x 0 ∈ Set.Icc (-2) (7 / 2) ∧ x 1 ∈ Set.Icc (-3 / 2) 2 := by
  rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.zero_apply,
    invertedPendulumConstraint_apply_zero, invertedPendulumConstraint_apply_one,
    invertedPendulumConstraint_apply_two, max_le_iff, Set.mem_Icc]
  exact ⟨fun ⟨hu, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ ↦ ⟨by linarith, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩,
    fun ⟨hu, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ ↦ ⟨by linarith, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩⟩

/-- Joint continuity of `Function.uncurry invertedPendulumConstraint`. -/
theorem continuous_uncurry_invertedPendulumConstraint :
    Continuous (Function.uncurry invertedPendulumConstraint) :=
  continuous_pi <| Fin.forall_fin_succ.mpr
    ⟨(((continuous_apply 0).comp continuous_snd).abs).sub continuous_const,
      Fin.forall_fin_two.mpr
        ⟨(continuous_const.sub ((continuous_apply 0).comp continuous_fst)).max
            (((continuous_apply 0).comp continuous_fst).sub continuous_const),
         (continuous_const.sub ((continuous_apply 1).comp continuous_fst)).max
            (((continuous_apply 1).comp continuous_fst).sub continuous_const)⟩⟩

private lemma grid_coord_mem_Icc {lo hi step : ℝ} {cnt idx : ℕ} (hidx : idx < cnt)
    (hstep : 0 ≤ step) (hhi : lo + ((cnt - 1 : ℕ) : ℝ) * step = hi) :
    lo + (idx : ℝ) * step ∈ Set.Icc lo hi := by
  have hle : (idx : ℝ) ≤ ((cnt - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hidx
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg idx) hstep), by nlinarith⟩

/-- Discretized Cartesian state grid on `[-2, 7 / 2] × [-3 / 2, 2]` with spacing `[1 / 20, 1 / 20]`
and `[111, 71]` nodes for the inverted pendulum benchmark. -/
@[irreducible] noncomputable def invertedStateGrid : Finset (Fin 2 → ℝ) :=
  cartesianGrid ![-2, -3 / 2] ![1 / 20, 1 / 20] ![111, 71]

lemma invertedStateGrid_def :
    invertedStateGrid = cartesianGrid ![-2, -3 / 2] ![1 / 20, 1 / 20] ![111, 71] := by
  unfold invertedStateGrid; rfl

/-- `invertedStateGrid` contains `111 * 71 = 7881` state nodes. -/
theorem card_invertedStateGrid : invertedStateGrid.card = 7881 := by
  rw [invertedStateGrid_def,
    card_cartesianGrid ![-2, -3 / 2] ![111, 71] (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)]
  norm_num [Fin.prod_univ_two]

/-- Every state node `x ∈ invertedStateGrid` satisfies `x 0 ∈ [-2, 7 / 2]` and
`x 1 ∈ [-3 / 2, 2]`. -/
theorem mem_invertedStateGrid_bounds {x : Fin 2 → ℝ} (hx : x ∈ invertedStateGrid) :
    x 0 ∈ Set.Icc (-2) (7 / 2) ∧ x 1 ∈ Set.Icc (-3 / 2) 2 := by
  rw [invertedStateGrid_def, mem_cartesianGrid_iff] at hx
  obtain ⟨idx, hidx, rfl⟩ := hx
  exact ⟨grid_coord_mem_Icc (cnt := 111) (by simpa using hidx 0) (by norm_num) (by norm_num),
    grid_coord_mem_Icc (cnt := 71) (by simpa using hidx 1) (by norm_num) (by norm_num)⟩

/-- The downward zero-velocity initial condition `![0, 0]` belongs to `invertedStateGrid`. -/
theorem zero_mem_invertedStateGrid : ![0, 0] ∈ invertedStateGrid := by
  rw [invertedStateGrid_def, mem_cartesianGrid_iff]
  exact ⟨![40, 30], Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    funext <| Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Discretized 1D control grid on `[-1, 1]` with spacing `1 / 100` and `201` torque values. -/
@[irreducible] noncomputable def invertedCtrlGrid : Finset (Fin 1 → ℝ) :=
  cartesianGrid ![-1] ![1 / 100] ![201]

lemma invertedCtrlGrid_def : invertedCtrlGrid = cartesianGrid ![-1] ![1 / 100] ![201] := by
  unfold invertedCtrlGrid; rfl

/-- `invertedCtrlGrid` contains `201` discrete torque levels. -/
theorem card_invertedCtrlGrid : invertedCtrlGrid.card = 201 := by
  rw [invertedCtrlGrid_def,
    card_cartesianGrid ![-1] ![201] (Fin.forall_fin_one.mpr (by norm_num))]
  norm_num

/-- Every discrete torque `u ∈ invertedCtrlGrid` satisfies `|u 0| ≤ 1`. -/
theorem mem_invertedCtrlGrid_bounds {u : Fin 1 → ℝ} (hu : u ∈ invertedCtrlGrid) :
    |u 0| ≤ 1 := by
  rw [invertedCtrlGrid_def, mem_cartesianGrid_iff] at hu
  obtain ⟨idx, hidx, rfl⟩ := hu
  exact abs_le.mpr
    (grid_coord_mem_Icc (cnt := 201) (by simpa using hidx 0) (by norm_num) (by norm_num))

/-- Zero torque `![0]` belongs to `invertedCtrlGrid`. -/
theorem zero_mem_invertedCtrlGrid : ![0] ∈ invertedCtrlGrid := by
  rw [invertedCtrlGrid_def, mem_cartesianGrid_iff]
  exact ⟨![100], Fin.forall_fin_one.mpr (by norm_num),
    funext <| Fin.forall_fin_one.mpr (by norm_num)⟩

/-- Every grid pair `(x, u) ∈ invertedStateGrid × invertedCtrlGrid` satisfies
`invertedPendulumConstraint x u ≤ 0`. -/
theorem invertedPendulumConstraint_nonpos_of_mem_grids {x : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hx : x ∈ invertedStateGrid) (hu : u ∈ invertedCtrlGrid) :
    invertedPendulumConstraint x u ≤ 0 :=
  invertedPendulumConstraint_nonpos_iff.mpr
    ⟨mem_invertedCtrlGrid_bounds hu, (mem_invertedStateGrid_bounds hx).1,
      (mem_invertedStateGrid_bounds hx).2⟩

/-- For any `u₁, u₂ ∈ invertedCtrlGrid` (spacing `d_u = 1 / 100`), `|u₁ 0 - u₂ 0| < 1 / 50` holds
if and only if `u₁ 0 - u₂ 0 ∈ {-1 / 100, 0, 1 / 100}`. -/
theorem invertedCtrlGrid_sub_lt_iff {u₁ u₂ : Fin 1 → ℝ}
    (hu₁ : u₁ ∈ invertedCtrlGrid) (hu₂ : u₂ ∈ invertedCtrlGrid) :
    |u₁ 0 - u₂ 0| < 1 / 50 ↔ u₁ 0 - u₂ 0 ∈ ({-1 / 100, 0, 1 / 100} : Set ℝ) := by
  rw [invertedCtrlGrid_def, mem_cartesianGrid_iff] at hu₁ hu₂
  obtain ⟨idx₁, -, rfl⟩ := hu₁
  obtain ⟨idx₂, -, rfl⟩ := hu₂
  simp only [Matrix.cons_val_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  set k : ℤ := (idx₁ 0 : ℤ) - (idx₂ 0 : ℤ)
  rw [show (-1 + (idx₁ 0 : ℝ) * (1 / 100)) - (-1 + (idx₂ 0 : ℝ) * (1 / 100)) = (k : ℝ) / 100 by
    push_cast [k]; ring]
  refine ⟨fun hlt ↦ ?_, fun h ↦ ?_⟩
  · rw [abs_lt] at hlt
    have hk_lo : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℝ) < k)
    have hk_hi : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with h | h | h
    · left; rw [h]; norm_num
    · right; left; rw [h]; norm_num
    · right; right; rw [h]; norm_num
  · rcases h with h | h | h <;> rw [h] <;> norm_num

end InvertedPendulum

/-! ### Constant-angle pendulum and equilibrium multiplier analysis (Section V.B) -/

section AngledPendulum

/-- Quadratic control-effort stage cost `f_c(x, u) = (u 0) ^ 2` for the constant-angle pendulum. -/
def angledPendulumStageCost : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ u ↦ (u 0) ^ 2

lemma angledPendulumStageCost_def :
    angledPendulumStageCost = fun (_ : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ (u 0) ^ 2 := rfl

@[simp, grind =] lemma angledPendulumStageCost_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    angledPendulumStageCost x u = (u 0) ^ 2 := rfl

/-- Nonnegativity of `angledPendulumStageCost`. -/
theorem angledPendulumStageCost_nonneg (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    0 ≤ angledPendulumStageCost x u := sq_nonneg (u 0)

/-- Joint continuity of `Function.uncurry angledPendulumStageCost`. -/
theorem continuous_uncurry_angledPendulumStageCost :
    Continuous (Function.uncurry angledPendulumStageCost) :=
  ((continuous_apply 0).comp continuous_snd).pow 2

/-- Angle observation stage function `f_a(x, u) = x 0` (`θ_k`) for the average-angle constraint. -/
def angledPendulumAvgFun : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ x 0

lemma angledPendulumAvgFun_def :
    angledPendulumAvgFun = fun (x : Fin 2 → ℝ) (_ : Fin 1 → ℝ) ↦ x 0 := rfl

@[simp, grind =] lemma angledPendulumAvgFun_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    angledPendulumAvgFun x u = x 0 := rfl

/-- Joint continuity of `Function.uncurry angledPendulumAvgFun`. -/
theorem continuous_uncurry_angledPendulumAvgFun :
    Continuous (Function.uncurry angledPendulumAvgFun) :=
  (continuous_apply 0).comp continuous_fst

/-- Unit-box inequality constraint map `g(x, u) ≤ 0` encoding `|u 0| ≤ 1`, `|x 0| ≤ 1`,
`|x 1| ≤ 1`. -/
def angledPendulumConstraint (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 3 → ℝ :=
  ![|u 0| - 1, |x 0| - 1, |x 1| - 1]

lemma angledPendulumConstraint_def (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    angledPendulumConstraint x u = ![|u 0| - 1, |x 0| - 1, |x 1| - 1] := rfl

@[simp, grind =] lemma angledPendulumConstraint_apply_zero (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    angledPendulumConstraint x u 0 = |u 0| - 1 := rfl

@[simp, grind =] lemma angledPendulumConstraint_apply_one (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    angledPendulumConstraint x u 1 = |x 0| - 1 := rfl

@[simp, grind =] lemma angledPendulumConstraint_apply_two (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    angledPendulumConstraint x u 2 = |x 1| - 1 := rfl

/-- Characterization of `angledPendulumConstraint x u ≤ 0` as the unit box
`|u 0| ≤ 1 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1`. -/
@[simp, grind =] theorem angledPendulumConstraint_nonpos_iff
    {x : Fin 2 → ℝ} {u : Fin 1 → ℝ} :
    angledPendulumConstraint x u ≤ 0 ↔ |u 0| ≤ 1 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.zero_apply,
    angledPendulumConstraint_apply_zero, angledPendulumConstraint_apply_one,
    angledPendulumConstraint_apply_two]
  exact ⟨fun ⟨hu, hx0, hx1⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨hu, hx0, hx1⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Joint continuity of `Function.uncurry angledPendulumConstraint`. -/
theorem continuous_uncurry_angledPendulumConstraint :
    Continuous (Function.uncurry angledPendulumConstraint) :=
  continuous_pi <| Fin.forall_fin_succ.mpr
    ⟨(((continuous_apply 0).comp continuous_snd).abs).sub continuous_const,
      Fin.forall_fin_two.mpr
        ⟨(((continuous_apply 0).comp continuous_fst).abs).sub continuous_const,
         (((continuous_apply 1).comp continuous_fst).abs).sub continuous_const⟩⟩

/-- Discretized Cartesian state grid on `[-1, 1]²` with spacing `[1 / 50, 1 / 50]` (`[101, 101]`
nodes) for the constant-angle pendulum benchmark. -/
@[irreducible] noncomputable def angledStateGrid : Finset (Fin 2 → ℝ) :=
  cartesianGrid ![-1, -1] ![1 / 50, 1 / 50] ![101, 101]

lemma angledStateGrid_def :
    angledStateGrid = cartesianGrid ![-1, -1] ![1 / 50, 1 / 50] ![101, 101] := by
  unfold angledStateGrid; rfl

/-- `angledStateGrid` contains `101 * 101 = 10201` state nodes. -/
theorem card_angledStateGrid : angledStateGrid.card = 10201 := by
  rw [angledStateGrid_def,
    card_cartesianGrid ![-1, -1] ![101, 101] (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)]
  norm_num [Fin.prod_univ_two]

/-- Every state node `x ∈ angledStateGrid` satisfies `|x 0| ≤ 1` and `|x 1| ≤ 1`. -/
theorem mem_angledStateGrid_bounds {x : Fin 2 → ℝ} (hx : x ∈ angledStateGrid) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [angledStateGrid_def, mem_cartesianGrid_iff] at hx
  obtain ⟨idx, hidx, rfl⟩ := hx
  exact ⟨abs_le.mpr (grid_coord_mem_Icc (cnt := 101) (by simpa using hidx 0) (by norm_num)
      (by norm_num)),
    abs_le.mpr (grid_coord_mem_Icc (cnt := 101) (by simpa using hidx 1) (by norm_num)
      (by norm_num))⟩

/-- The origin `![0, 0]` belongs to `angledStateGrid`. -/
theorem zero_mem_angledStateGrid : ![0, 0] ∈ angledStateGrid := by
  rw [angledStateGrid_def, mem_cartesianGrid_iff]
  exact ⟨![50, 50], Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    funext <| Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Every grid pair `(x, u) ∈ angledStateGrid × invertedCtrlGrid` satisfies
`angledPendulumConstraint x u ≤ 0`. -/
theorem angledPendulumConstraint_nonpos_of_mem_grids {x : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hx : x ∈ angledStateGrid) (hu : u ∈ invertedCtrlGrid) :
    angledPendulumConstraint x u ≤ 0 :=
  angledPendulumConstraint_nonpos_iff.mpr
    ⟨mem_invertedCtrlGrid_bounds hu, (mem_angledStateGrid_bounds hx).1,
      (mem_angledStateGrid_bounds hx).2⟩

/-- Explicit evaluation `(u 0) ^ 2 + lam * x 0` of `relaxedStageCost` for the constant-angle
pendulum. -/
theorem relaxedStageCost_angledPendulum (lam : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    relaxedStageCost angledPendulumStageCost angledPendulumAvgFun lam x u =
      (u 0) ^ 2 + lam * x 0 := by simp

/-- Equilibrium torque `mass * grav * len * Real.sin θRef` holding the simple pendulum at constant
angle `θRef` with zero angular velocity. -/
noncomputable def angledPendulumEqTorque (mass grav len θRef : ℝ) : ℝ :=
  mass * grav * len * Real.sin θRef

lemma angledPendulumEqTorque_def (mass grav len θRef : ℝ) :
    angledPendulumEqTorque mass grav len θRef = mass * grav * len * Real.sin θRef := rfl

@[simp, grind =] lemma angledPendulumEqTorque_zero (mass grav len : ℝ) :
    angledPendulumEqTorque mass grav len 0 = 0 := by simp [angledPendulumEqTorque_def]

/-- Applying `![angledPendulumEqTorque mass grav len θRef]` holds `![θRef, 0]` invariant under
`pendulumStep` when `0 < mass`, `0 < len`, and `0 ≤ ts`. -/
theorem pendulumStep_angledPendulumEqTorque {mass len grav damp ts θRef : ℝ}
    (hmass : 0 < mass) (hlen : 0 < len) (hts : 0 ≤ ts) :
    pendulumStep mass len grav damp ts ![θRef, 0]
      ![angledPendulumEqTorque mass grav len θRef] = ![θRef, 0] :=
  pendulumStep_equilibrium_of_torque hmass hlen hts (angledPendulumEqTorque_def mass grav len θRef)

/-- Equilibrium augmented stage cost `(mass * grav * len * Real.sin θ) ^ 2 + lam * θ`. -/
noncomputable def angledPendulumEqCost (mass grav len lam θ : ℝ) : ℝ :=
  (mass * grav * len * Real.sin θ) ^ 2 + lam * θ

lemma angledPendulumEqCost_def (mass grav len lam θ : ℝ) :
    angledPendulumEqCost mass grav len lam θ =
      (mass * grav * len * Real.sin θ) ^ 2 + lam * θ := rfl

/-- Evaluating `relaxedStageCost` at equilibrium `(![θ, 0], ![angledPendulumEqTorque ... θ])`
recovers `angledPendulumEqCost mass grav len lam θ`. -/
theorem relaxedStageCost_angledPendulum_at_equilibrium (mass grav len lam θ : ℝ) :
    relaxedStageCost angledPendulumStageCost angledPendulumAvgFun lam ![θ, 0]
      ![angledPendulumEqTorque mass grav len θ] =
      angledPendulumEqCost mass grav len lam θ := by
  rw [relaxedStageCost_angledPendulum, angledPendulumEqTorque_def, angledPendulumEqCost_def]; simp

/-- Stationary relaxation multiplier
`λ₀ = -2 * mass ^ 2 * grav ^ 2 * len ^ 2 * Real.sin θRef * Real.cos θRef`. -/
noncomputable def angledPendulumLambda0 (mass grav len θRef : ℝ) : ℝ :=
  -2 * mass ^ 2 * grav ^ 2 * len ^ 2 * Real.sin θRef * Real.cos θRef

lemma angledPendulumLambda0_def (mass grav len θRef : ℝ) :
    angledPendulumLambda0 mass grav len θRef =
      -2 * mass ^ 2 * grav ^ 2 * len ^ 2 * Real.sin θRef * Real.cos θRef := rfl

/-- Double-angle identity `-(mass * grav * len) ^ 2 * Real.sin (2 * θRef)` for `λ₀`. -/
theorem angledPendulumLambda0_eq_neg_sq_sin_two_mul (mass grav len θRef : ℝ) :
    angledPendulumLambda0 mass grav len θRef =
      -(mass * grav * len) ^ 2 * Real.sin (2 * θRef) := by
  rw [angledPendulumLambda0_def, Real.sin_two_mul]; ring

/-- Oddness of `angledPendulumLambda0 mass grav len` in `θRef`. -/
theorem angledPendulumLambda0_neg (mass grav len θRef : ℝ) :
    angledPendulumLambda0 mass grav len (-θRef) =
      -angledPendulumLambda0 mass grav len θRef := by
  rw [angledPendulumLambda0_def, angledPendulumLambda0_def, Real.sin_neg, Real.cos_neg]; ring

/-- Exact `HasDerivAt` formula for `θ ↦ angledPendulumEqCost mass grav len lam θ`. -/
theorem hasDerivAt_angledPendulumEqCost (mass grav len lam θ : ℝ) :
    HasDerivAt (angledPendulumEqCost mass grav len lam)
      (2 * mass ^ 2 * grav ^ 2 * len ^ 2 * Real.sin θ * Real.cos θ + lam) θ := by
  have hd : HasDerivAt (fun x ↦ (mass * grav * len * Real.sin x) ^ 2 + lam * x)
      ((2 : ℕ) * (mass * grav * len * Real.sin θ) ^ (2 - 1) *
          (mass * grav * len * Real.cos θ) + lam * 1) θ :=
    (((Real.hasDerivAt_sin θ).const_mul (mass * grav * len)).pow 2).add
      ((hasDerivAt_id θ).const_mul lam)
  convert hd using 1
  · ext x; exact angledPendulumEqCost_def mass grav len lam x
  · push_cast; ring

/-- Exact `deriv` formula for `angledPendulumEqCost mass grav len lam` at `θ`. -/
theorem deriv_angledPendulumEqCost (mass grav len lam θ : ℝ) :
    deriv (angledPendulumEqCost mass grav len lam) θ =
      2 * mass ^ 2 * grav ^ 2 * len ^ 2 * Real.sin θ * Real.cos θ + lam :=
  (hasDerivAt_angledPendulumEqCost mass grav len lam θ).deriv

/-- `θRef` is a stationary point of `angledPendulumEqCost mass grav len lam` iff
`lam = angledPendulumLambda0 mass grav len θRef`. -/
theorem deriv_angledPendulumEqCost_eq_zero_iff (mass grav len lam θRef : ℝ) :
    deriv (angledPendulumEqCost mass grav len lam) θRef = 0 ↔
      lam = angledPendulumLambda0 mass grav len θRef := by
  rw [deriv_angledPendulumEqCost, angledPendulumLambda0_def]; constructor <;> intro h <;> linarith

/-- At `lam = angledPendulumLambda0 mass grav len θRef`, `deriv` equals
`(mass * grav * len) ^ 2 * (Real.sin (2 * θ) - Real.sin (2 * θRef))`. -/
theorem deriv_angledPendulumEqCost_lambda0 (mass grav len θRef θ : ℝ) :
    deriv (angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef)) θ =
      (mass * grav * len) ^ 2 * (Real.sin (2 * θ) - Real.sin (2 * θRef)) := by
  rw [deriv_angledPendulumEqCost, angledPendulumLambda0_def, Real.sin_two_mul, Real.sin_two_mul]
  ring

/-- Factored derivative `2 * (mass * grav * len) ^ 2 * Real.sin (θ - θRef) * Real.cos (θ + θRef)`
at `λ₀`. -/
theorem deriv_angledPendulumEqCost_lambda0_factored (mass grav len θRef θ : ℝ) :
    deriv (angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef)) θ =
      2 * (mass * grav * len) ^ 2 * Real.sin (θ - θRef) * Real.cos (θ + θRef) := by
  rw [deriv_angledPendulumEqCost_lambda0, Real.sin_sub_sin]
  rw [show (2 * θ - 2 * θRef) / 2 = θ - θRef by ring,
    show (2 * θ + 2 * θRef) / 2 = θ + θRef by ring]
  ring

private lemma continuous_angledPendulumEqCost (mass grav len lam : ℝ) :
    Continuous (angledPendulumEqCost mass grav len lam) := by
  rw [show angledPendulumEqCost mass grav len lam =
      fun θ ↦ (mass * grav * len * Real.sin θ) ^ 2 + lam * θ from
    funext (angledPendulumEqCost_def mass grav len lam)]
  fun_prop

private lemma strict_min_of_deriv_sign {mass grav len θRef a b : ℝ}
    (hmgl : mass * grav * len ≠ 0) (hθRef : θRef ∈ Set.Icc a b) (hdiff : b - a < Real.pi)
    (hsum : ∀ θ ∈ Set.Ioo a b, θ + θRef ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ θ ∈ Set.Icc a b, θ ≠ θRef →
      angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef) θRef <
        angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef) θ := by
  set cEq := angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef)
  have hpos_mgl : 0 < 2 * (mass * grav * len) ^ 2 := by positivity
  have hcont : Continuous cEq := continuous_angledPendulumEqCost _ _ _ _
  have hanti : StrictAntiOn cEq (Set.Icc a θRef) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a θRef) hcont.continuousOn ?_
    rw [interior_Icc]; intro θ hθ
    have hsin := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hθ.2) (by linarith [hθ.1, hθRef.2])
    have hcos := Real.cos_pos_of_mem_Ioo (hsum θ ⟨hθ.1, lt_of_lt_of_le hθ.2 hθRef.2⟩)
    rw [deriv_angledPendulumEqCost_lambda0_factored]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos_mgl hsin) hcos
  have hmono : StrictMonoOn cEq (Set.Icc θRef b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc θRef b) hcont.continuousOn ?_
    rw [interior_Icc]; intro θ hθ
    have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2, hθRef.1])
    have hcos := Real.cos_pos_of_mem_Ioo (hsum θ ⟨lt_of_le_of_lt hθRef.1 hθ.1, hθ.2⟩)
    rw [deriv_angledPendulumEqCost_lambda0_factored]
    exact mul_pos (mul_pos hpos_mgl hsin) hcos
  intro θ hθ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hθ.1, hlt.le⟩ ⟨hθRef.1, le_rfl⟩ hlt
  · exact hmono ⟨le_rfl, hθRef.2⟩ ⟨hgt.le, hθ.2⟩ hgt

/-- When `mass * grav * len ≠ 0` and `θRef ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4)`, `θRef` is the
unique stationary point on `Set.Icc (-Real.pi / 4) (Real.pi / 4)`. -/
theorem angledPendulumEqCost_unique_stationary_on_pi_div_four {mass grav len θRef : ℝ}
    (hmgl : mass * grav * len ≠ 0) (hθRef : θRef ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4)) :
    deriv (angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef)) θ = 0 ↔
      θ = θRef := by
  rw [deriv_angledPendulumEqCost_lambda0, mul_eq_zero, or_iff_right (pow_ne_zero 2 hmgl),
    sub_eq_zero]
  refine ⟨fun hsin ↦ ?_, fun h ↦ by rw [h]⟩
  have hinj := Real.strictMonoOn_sin.injOn ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    ⟨by linarith [hθRef.1], by linarith [hθRef.2]⟩ hsin
  linarith

/-- When `mass * grav * len ≠ 0` and `θRef ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4)`, `θRef` is the
strict unique global minimizer on `Set.Icc (-Real.pi / 4) (Real.pi / 4)`. -/
theorem angledPendulumEqCost_strict_min_on_pi_div_four {mass grav len θRef : ℝ}
    (hmgl : mass * grav * len ≠ 0) (hθRef : θRef ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4)) (hne : θ ≠ θRef) :
    angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef) θRef <
      angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef) θ :=
  strict_min_of_deriv_sign hmgl hθRef (by linarith [Real.pi_pos])
    (fun _ hx ↦ ⟨by linarith [hx.1, hθRef.1], by linarith [hx.2, hθRef.2]⟩) θ hθ hne

/-- Sharp repaired stationary-point uniqueness on `Set.Ioo (-1) 1`: when `mass * grav * len ≠ 0`
and `|θRef| ≤ Real.pi / 2 - 1`, `θRef` is the unique stationary point in `Set.Ioo (-1) 1`. -/
theorem angledPendulumEqCost_unique_stationary_on_unit_interval {mass grav len θRef : ℝ}
    (hmgl : mass * grav * len ≠ 0) (hθRef : |θRef| ≤ Real.pi / 2 - 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-1) 1) :
    deriv (angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef)) θ = 0 ↔
      θ = θRef := by
  rw [deriv_angledPendulumEqCost_lambda0_factored]
  have hb := abs_le.mp hθRef
  have hcos_pos : 0 < Real.cos (θ + θRef) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hb.1], by linarith [hθ.2, hb.2]⟩
  have hpos_mgl : 2 * (mass * grav * len) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hmgl)
  rw [mul_eq_zero, or_iff_left hcos_pos.ne', mul_eq_zero, or_iff_right hpos_mgl]
  refine ⟨fun hsin ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hlt)
      (by linarith [hθ.1, hb.2, Real.pi_gt_three, Real.pi_lt_four])).ne hsin
  · exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt)
      (by linarith [hθ.2, hb.1, Real.pi_gt_three, Real.pi_lt_four])).ne' hsin

/-- Sharp repaired global optimality on `Set.Icc (-1) 1`: when `mass * grav * len ≠ 0` and
`|θRef| ≤ Real.pi / 2 - 1`, `θRef` is the strict unique global minimizer on `Set.Icc (-1) 1`. -/
theorem angledPendulumEqCost_strict_min_on_unit_interval {mass grav len θRef : ℝ}
    (hmgl : mass * grav * len ≠ 0) (hθRef : |θRef| ≤ Real.pi / 2 - 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1) 1) (hne : θ ≠ θRef) :
    angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef) θRef <
      angledPendulumEqCost mass grav len (angledPendulumLambda0 mass grav len θRef) θ := by
  have hb := abs_le.mp hθRef
  exact strict_min_of_deriv_sign hmgl
    ⟨by linarith [hb.1, Real.pi_lt_four], by linarith [hb.2, Real.pi_lt_four]⟩
    (by linarith [Real.pi_gt_three])
    (fun _ hx ↦ ⟨by linarith [hx.1, hb.1], by linarith [hx.2, hb.2]⟩) θ hθ hne

/-- Benchmark instantiation (`mass = grav = len = 1`, `θRef = 1 / 2`): `1 / 2` is the unique
stationary point in `Set.Ioo (-1) 1` and strict unique global minimizer on `Set.Icc (-1) 1`. -/
theorem angledPendulumEqCost_benchmark_half :
    (∀ θ ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (angledPendulumEqCost 1 1 1 (angledPendulumLambda0 1 1 1 (1 / 2))) θ = 0 ↔
        θ = 1 / 2) ∧
    (∀ θ ∈ Set.Icc (-1 : ℝ) 1, θ ≠ 1 / 2 →
      angledPendulumEqCost 1 1 1 (angledPendulumLambda0 1 1 1 (1 / 2)) (1 / 2) <
        angledPendulumEqCost 1 1 1 (angledPendulumLambda0 1 1 1 (1 / 2)) θ) := by
  have hmgl : (1 : ℝ) * 1 * 1 ≠ 0 := by norm_num
  have hbound : |(1 / 2 : ℝ)| ≤ Real.pi / 2 - 1 := by
    rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three]
  exact ⟨fun _ hθ ↦ angledPendulumEqCost_unique_stationary_on_unit_interval hmgl hbound hθ,
    fun _ hθ hne ↦ angledPendulumEqCost_strict_min_on_unit_interval hmgl hbound hθ hne⟩

/-- Counterexample witness on `Set.Ioo (-1) 1` when `|θRef| > Real.pi / 2 - 1`: at
`mass = grav = len = 1` and `θRef = 9 / 10 ∈ Set.Ioo (-1) 1`, the distinct angle
`θ₂ = Real.pi / 2 - 9 / 10 ∈ Set.Ioo (-1) 1` is also stationary and has strictly lower cost. -/
theorem angledPendulumEqCost_nonunique_stationary_on_unit_interval :
    let θRef : ℝ := 9 / 10
    let θ₂ : ℝ := Real.pi / 2 - 9 / 10
    let lam0 : ℝ := angledPendulumLambda0 1 1 1 θRef
    θRef ∈ Set.Ioo (-1 : ℝ) 1 ∧ θ₂ ∈ Set.Ioo (-1 : ℝ) 1 ∧ θ₂ ≠ θRef ∧
      deriv (angledPendulumEqCost 1 1 1 lam0) θRef = 0 ∧
      deriv (angledPendulumEqCost 1 1 1 lam0) θ₂ = 0 ∧
      angledPendulumEqCost 1 1 1 lam0 θ₂ < angledPendulumEqCost 1 1 1 lam0 θRef := by
  intro θRef θ₂ lam0
  have hπ_lo : 3 < Real.pi := Real.pi_gt_three
  have hπ_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hθRef_mem : θRef ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num [θRef], by norm_num [θRef]⟩
  have hθ₂_lt : θ₂ < θRef := by dsimp [θ₂, θRef]; linarith
  have hθ₂_mem : θ₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by dsimp [θ₂]; linarith, by dsimp [θ₂]; linarith⟩
  have hd_ref : deriv (angledPendulumEqCost 1 1 1 lam0) θRef = 0 :=
    (deriv_angledPendulumEqCost_eq_zero_iff 1 1 1 lam0 θRef).mpr rfl
  have hd_θ₂ : deriv (angledPendulumEqCost 1 1 1 lam0) θ₂ = 0 := by
    dsimp [lam0]; rw [deriv_angledPendulumEqCost_lambda0]
    rw [show 2 * θ₂ = Real.pi - 2 * θRef by dsimp [θ₂, θRef]; ring, Real.sin_pi_sub, sub_self,
      mul_zero]
  have hmono : StrictMonoOn (angledPendulumEqCost 1 1 1 lam0) (Set.Icc θ₂ θRef) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc θ₂ θRef)
      (continuous_angledPendulumEqCost 1 1 1 lam0).continuousOn ?_
    rw [interior_Icc]; intro θ hθ
    dsimp [lam0]; rw [deriv_angledPendulumEqCost_lambda0_factored]
    have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hθ.2)
      (by dsimp [θ₂, θRef] at hθ ⊢; linarith [hθ.1])
    have hcos_neg : Real.cos (θ + θRef) < 0 := by
      have hcos_pos : 0 < Real.cos (Real.pi - (θ + θRef)) :=
        Real.cos_pos_of_mem_Ioo
          ⟨by dsimp [θ₂, θRef] at hθ ⊢; linarith [hθ.1, hθ.2],
           by dsimp [θ₂, θRef] at hθ ⊢; linarith [hθ.1, hθ.2]⟩
      linarith [Real.cos_pi_sub (θ + θRef)]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hsin_neg) hcos_neg
  exact ⟨hθRef_mem, hθ₂_mem, hθ₂_lt.ne, hd_ref, hd_θ₂,
    hmono ⟨le_rfl, hθ₂_lt.le⟩ ⟨hθ₂_lt.le, le_rfl⟩ hθ₂_lt⟩

/-- Discrepancy witness for the sign-flipped equilibrium cost `θ ↦ (Real.sin θ) ^ 2 - θ * lam0`
at `mass = grav = len = 1` and `θRef = 1 / 2`: its derivative at `1 / 2` is `2 * Real.sin 1 > 0`
and its strict unique global minimizer on `Set.Icc (-1) 1` is `-1 / 2 ≠ 1 / 2`. -/
theorem angledPendulumEqCost_sign_flip_discrepancy :
    let lam0 : ℝ := angledPendulumLambda0 1 1 1 (1 / 2)
    let cFlip : ℝ → ℝ := fun θ ↦ (Real.sin θ) ^ 2 - θ * lam0
    deriv cFlip (1 / 2) = 2 * Real.sin 1 ∧ 0 < deriv cFlip (1 / 2) ∧
      ∀ θ ∈ Set.Icc (-1 : ℝ) 1, θ ≠ -1 / 2 → cFlip (-1 / 2) < cFlip θ := by
  intro lam0 cFlip
  have hcFlip_eq : cFlip = angledPendulumEqCost 1 1 1 (angledPendulumLambda0 1 1 1 (-1 / 2)) := by
    ext θ; dsimp [cFlip, lam0]
    rw [angledPendulumEqCost_def, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      angledPendulumLambda0_neg]
    ring
  have hd_val : deriv cFlip (1 / 2) = 2 * Real.sin 1 := by
    rw [hcFlip_eq, deriv_angledPendulumEqCost_lambda0,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (2 : ℝ) * (-1 / 2) = -1 by norm_num,
      Real.sin_neg]
    ring
  have hd_pos : 0 < deriv cFlip (1 / 2) := by
    rw [hd_val]
    linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])]
  refine ⟨hd_val, hd_pos, fun θ hθ hne ↦ ?_⟩
  rw [hcFlip_eq]
  have hmgl : (1 : ℝ) * 1 * 1 ≠ 0 := by norm_num
  have hbound : |(-1 / 2 : ℝ)| ≤ Real.pi / 2 - 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, abs_neg, abs_of_pos (by norm_num)]
    linarith [Real.pi_gt_three]
  exact angledPendulumEqCost_strict_min_on_unit_interval hmgl hbound hθ hne

end AngledPendulum

end Papers.arxiv_2104_11093
