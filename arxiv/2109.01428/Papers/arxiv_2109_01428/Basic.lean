module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sana Ben Abdallah, Dhafer Saidane, Mihaly
   Petreczky, "Application of robust control for CSR formalization and stakeholders interest",
   arXiv:2109.01428 (arXiv:2109.01428v1), https://arxiv.org/abs/2109.01428. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2109_01428.Defs

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# General Approach, Equilibrium Persistence, Safety Ellipsoid, and Robust Sustainability

Formalization of Section 3.1 (`\label{gen:approach}`) and Remark 1 of
`ManuscriptArxiv.tex` (`arXiv:2109.01428`, `arXiv:2109.01428v1`):

1. **Equilibrium points and trajectory persistence**: `IsEquilibriumPoint` and
   `IsTargetEquilibrium` (`\eqref{non_lin:prog:eq}`), equilibrium construction via
   $h = x_0 - A x_0 - B u_0$, fixed-point identities for `affineSatStep` and `closedLoopStep`,
   and constant-trajectory persistence along `Dynamics.stateRollout` for general state-transition
   maps and for the saturated closed-loop system.
2. **Safety ellipsoid conditions (`\eqref{safety_region}`)**:
   - *Stability*: continuity-based convergence of `satFeedback Bu K x₀ u₀ (X t)` to `u₀` whenever
     `X t → x₀` and `u₀ ∈ boxDomain Bu`.
   - *Invariance, unsaturation, constraint satisfaction, safety, and exponential convergence*:
     when `(x₀, u₀)` is an equilibrium, `Q.PosDef`, `(A - B * K).IsSchurStable`,
     `openEllipsoid x₀ Q ⊆ boxDomain Bx`, the linear feedback `-K(x - x₀) + u₀` stays in
     `boxDomain Bu` on `openEllipsoid x₀ Q`, the linear closed-loop map preserves
     `openEllipsoid x₀ Q`, and every state-feedback pair in `openEllipsoid x₀ Q` is sustainable,
     every closed-loop trajectory starting in `openEllipsoid x₀ Q` remains unsaturated, stays in
     `openEllipsoid x₀ Q ∩ boxDomain Bx` with controls in `boxDomain Bu`, remains sustainable, and
     converges exponentially to `(x₀, u₀)`. A Stein/Loewner contraction criterion is also proved.
3. **Robust sustainability (Remark 1) and sharpness witness**: under strict quadratic contraction
   in the `Q⁻¹`-ellipsoid norm (including via Loewner or Stein contraction), there exists `δ > 0`
   such that `openEllipsoid x₀ Q` is a `Dynamics.IsRobustPositiveInvariantSet` for
   `perturbedClosedLoopStep` under disturbances in `Metric.ball 0 δ`, keeping all perturbed
   trajectories in `openEllipsoid x₀ Q`, `boxDomain Bx ×ˢ boxDomain Bu`, and the sustainable
   region; accompanied by the 1D witness `remark1_perturbed_nonconvergence_witness` showing that
   a small nonzero constant disturbance maintains sustainability without convergence to `x₀`.

## Main declarations

- `Papers.arxiv_2109_01428.IsEquilibriumPoint`,
  `Papers.arxiv_2109_01428.IsTargetEquilibrium`,
  `Papers.arxiv_2109_01428.stateRollout_eq_of_fixed`,
  `Papers.arxiv_2109_01428.IsEquilibriumPoint.stateRollout_affineSatStep_eq`,
  `Papers.arxiv_2109_01428.IsEquilibriumPoint.stateRollout_closedLoopStep_eq`.
- `Papers.arxiv_2109_01428.tendsto_satFeedback_of_tendsto`,
  `Papers.arxiv_2109_01428.isPositiveInvariantSet_closedLoopStep`,
  `Papers.arxiv_2109_01428.safetyRegion_closedLoop_guarantees`,
  `Papers.arxiv_2109_01428.safetyRegion_closedLoop_of_stein`.
- `Papers.arxiv_2109_01428.remark1_robust_sustainability`,
  `Papers.arxiv_2109_01428.remark1_robust_sustainability_of_loewner`,
  `Papers.arxiv_2109_01428.remark1_robust_sustainability_of_stein`,
  `Papers.arxiv_2109_01428.remark1_perturbed_nonconvergence_witness`.

## Source correspondence

- `ManuscriptArxiv.tex` (`arXiv:2109.01428v1`):
  - `\eqref{eq1}`, `\eqref{non_lin:prog:eq}`: `IsEquilibriumPoint`, `IsTargetEquilibrium`,
    `stateRollout_eq_of_fixed`, `IsEquilibriumPoint.stateRollout_affineSatStep_eq`,
    `IsEquilibriumPoint.stateRollout_closedLoopStep_eq`.
  - `\eqref{control_law}`, `\eqref{safety_region}` (Stability, Invariance, Safety, Constraint
    satisfaction): `tendsto_satFeedback_of_tendsto`, `closedLoopStep_eq_linear_of_mem`,
    `isPositiveInvariantSet_closedLoopStep`, `safetyRegion_closedLoop_guarantees`,
    `safetyRegion_closedLoop_of_stein`.
  - Remark 1 (Robust sustainability): `exists_pointwise_ball_perturbedClosedLoopStep_mem`,
    `remark1_robust_sustainability`, `remark1_robust_sustainability_of_loewner`,
    `remark1_robust_sustainability_of_stein`, `remark1_perturbed_nonconvergence_witness`.

## Formalization notes

None (minor typographical slips in the source notation—writing `P` for `Q` after
`\eqref{safety_region}`, `u(0) = u_0` for constant `u(t) = u_0`, and `-K((t) - x_0) + U_0` in
Remark 1—are disambiguated directly by context).
-/

@[expose] public section

namespace Papers.arxiv_2109_01428

open Filter Set
open scoped Matrix MatrixOrder InnerProductSpace Topology

/-! ### Equilibrium points and rollout persistence -/

section Equilibrium

/-- Equilibrium condition for the affine saturated state-space model at `(x₀, u₀)`:
`x₀ ∈ boxDomain Bx`, `u₀ ∈ boxDomain Bu`, and `x₀ = A x₀ + B u₀ + h`. -/
def IsEquilibriumPoint {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  x₀ ∈ boxDomain Bx ∧ u₀ ∈ boxDomain Bu ∧
    x₀ = WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) + h

/-- Definitional expansion of `IsEquilibriumPoint`. -/
theorem isEquilibriumPoint_def {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    IsEquilibriumPoint Bx Bu A B h x₀ u₀ =
      (x₀ ∈ boxDomain Bx ∧ u₀ ∈ boxDomain Bu ∧
        x₀ = WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) + h) := rfl

/-- Characterization of `IsEquilibriumPoint`. -/
@[simp, grind =]
theorem isEquilibriumPoint_iff {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)} :
    IsEquilibriumPoint Bx Bu A B h x₀ u₀ ↔
      x₀ ∈ boxDomain Bx ∧ u₀ ∈ boxDomain Bu ∧
        x₀ = WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) + h := Iff.rfl

/-- Target equilibrium program combining `IsEquilibriumPoint` with stakeholder utility target
equations `f i x₀ u₀ = fTarget i`. -/
def IsTargetEquilibrium {n m N : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fTarget : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsEquilibriumPoint Bx Bu A B h x₀ u₀ ∧ ∀ i, f i x₀ u₀ = fTarget i

/-- Definitional expansion of `IsTargetEquilibrium`. -/
theorem isTargetEquilibrium_def {n m N : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (fTarget : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin m)) :
    IsTargetEquilibrium Bx Bu A B h f fTarget x₀ u₀ =
      (IsEquilibriumPoint Bx Bu A B h x₀ u₀ ∧ ∀ i, f i x₀ u₀ = fTarget i) := rfl

/-- Characterization of `IsTargetEquilibrium`. -/
@[simp, grind =]
theorem isTargetEquilibrium_iff {n m N : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n)}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fTarget : Fin N → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin m)} :
    IsTargetEquilibrium Bx Bu A B h f fTarget x₀ u₀ ↔
      IsEquilibriumPoint Bx Bu A B h x₀ u₀ ∧ ∀ i, f i x₀ u₀ = fTarget i := Iff.rfl

/-- Choosing `h = x₀ - (A x₀ + B u₀)` makes any box-admissible pair `(x₀, u₀)` an equilibrium
point. -/
theorem isEquilibriumPoint_of_h_eq_sub {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ boxDomain Bx) (hu₀ : u₀ ∈ boxDomain Bu) :
    IsEquilibriumPoint Bx Bu A B
      (x₀ - WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp)) x₀ u₀ :=
  ⟨hx₀, hu₀, (add_sub_cancel _ x₀).symm⟩

/-- A target equilibrium with target utilities above `fMin` is sustainable. -/
theorem IsTargetEquilibrium.isSustainable {n m N : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n)}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fTarget fMin : Fin N → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin m)}
    (htarg : IsTargetEquilibrium Bx Bu A B h f fTarget x₀ u₀)
    (hmin : ∀ i, fMin i ≤ fTarget i) :
    IsSustainable f fMin x₀ u₀ :=
  fun i ↦ (htarg.2 i).symm ▸ hmin i

/-- An equilibrium point `(x₀, u₀)` is a fixed point of `affineSatStep Bx A B h`. -/
theorem IsEquilibriumPoint.affineSatStep_eq {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀) :
    affineSatStep Bx A B h x₀ u₀ = x₀ := by
  have hmem : WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) + h ∈ boxDomain Bx := by
    rw [← heq.2.2]; exact heq.1
  rw [affineSatStep_eq_of_mem hmem, ← heq.2.2]

/-- At an equilibrium point `(x₀, u₀)`, `x₀` is a fixed point of `closedLoopStep`. -/
theorem IsEquilibriumPoint.closedLoopStep_eq {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀) :
    closedLoopStep Bx Bu A B h K x₀ u₀ x₀ = x₀ := by
  rw [closedLoopStep_apply, satFeedback_eq_self_at_eq K heq.2.1, heq.affineSatStep_eq]

/-- General equilibrium persistence along `Dynamics.stateRollout`: if `F x₀ u₀ = x₀`, then
starting at `x₀` with constant input `u₀` keeps `Dynamics.stateRollout` at `x₀` for all `t`. -/
theorem stateRollout_eq_of_fixed {X U : Type*} (F : X → U → X) {x₀ : X} {u₀ : U}
    (hfix : F x₀ u₀ = x₀) (t : ℕ) :
    Dynamics.stateRollout (fun _ ↦ F) x₀ (fun _ ↦ u₀) t = x₀ := by
  induction t with
  | zero => exact Dynamics.stateRollout_zero _ _ _
  | succ k ih => rw [Dynamics.stateRollout_succ, ih, hfix]

/-- General trajectory persistence: any solution `X` of `X (t + 1) = F (X t) u₀` starting at
`x₀` with `F x₀ u₀ = x₀` remains constant at `x₀`. -/
theorem isStateTrajectory_const_of_fixed {X U : Type*} (F : X → U → X) {x₀ : X} {u₀ : U}
    (hfix : F x₀ u₀ = x₀) {traj : ℕ → X} (htraj0 : traj 0 = x₀)
    (htrajStep : ∀ t, traj (t + 1) = F (traj t) u₀) (t : ℕ) :
    traj t = x₀ := by
  have huniq : traj = Dynamics.stateRollout (fun _ ↦ F) x₀ (fun _ ↦ u₀) :=
    (Dynamics.isStateTrajectory_iff_eq_stateRollout (fun _ ↦ F) x₀ (fun _ ↦ u₀) traj).mp
      ⟨htraj0, htrajStep⟩
  rw [huniq]
  exact stateRollout_eq_of_fixed F hfix t

/-- Equilibrium persistence along `Dynamics.stateRollout` for `affineSatStep` under constant
input `u₀`. -/
theorem IsEquilibriumPoint.stateRollout_affineSatStep_eq {n m : ℕ} {Bx : BoxBounds n}
    {Bu : BoxBounds m} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀) (t : ℕ) :
    Dynamics.stateRollout (fun _ ↦ affineSatStep Bx A B h) x₀ (fun _ ↦ u₀) t = x₀ :=
  stateRollout_eq_of_fixed (affineSatStep Bx A B h) heq.affineSatStep_eq t

/-- Equilibrium persistence along `Dynamics.stateRollout` for the autonomous `closedLoopStep`. -/
theorem IsEquilibriumPoint.stateRollout_closedLoopStep_eq {n m : ℕ} {Bx : BoxBounds n}
    {Bu : BoxBounds m} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀) (t : ℕ) :
    Dynamics.stateRollout
        (fun _ x (_ : Unit) ↦ closedLoopStep Bx Bu A B h K x₀ u₀ x)
        x₀ (fun _ ↦ ()) t = x₀ :=
  stateRollout_eq_of_fixed
    (fun x (_ : Unit) ↦ closedLoopStep Bx Bu A B h K x₀ u₀ x)
    (heq.closedLoopStep_eq K) t

/-- Trajectory persistence for any closed-loop sequence `X` starting at an equilibrium `x₀`. -/
theorem IsEquilibriumPoint.closedLoop_const_of_eq {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    {X : ℕ → EuclideanSpace ℝ (Fin n)} (hX0 : X 0 = x₀)
    (hXstep : ∀ t, X (t + 1) = closedLoopStep Bx Bu A B h K x₀ u₀ (X t)) (t : ℕ) :
    X t = x₀ :=
  isStateTrajectory_const_of_fixed
    (fun x (_ : Unit) ↦ closedLoopStep Bx Bu A B h K x₀ u₀ x)
    (u₀ := ()) (heq.closedLoopStep_eq K) hX0 hXstep t

/-- Every autonomous closed-loop rollout using `closedLoopStep` coincides with the rollout of
`affineSatStep` driven by the feedback sequence `satFeedback Bu K x₀ u₀ (X t)`. -/
theorem stateRollout_closedLoopStep_eq_affineSatStep {n m : ℕ} (Bx : BoxBounds n) (Bu : BoxBounds m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ x_init : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    let X := Dynamics.stateRollout
      (fun _ x (_ : Unit) ↦ closedLoopStep Bx Bu A B h K x₀ u₀ x) x_init (fun _ ↦ ())
    X = Dynamics.stateRollout (fun _ ↦ affineSatStep Bx A B h) x_init
      (fun t ↦ satFeedback Bu K x₀ u₀ (X t)) := by
  intro X
  exact (Dynamics.isStateTrajectory_iff_eq_stateRollout
    (fun _ ↦ affineSatStep Bx A B h) x_init (fun t ↦ satFeedback Bu K x₀ u₀ (X t)) X).mp
    ⟨Dynamics.stateRollout_zero _ _ _, fun k ↦ by
      rw [← closedLoopStep_apply]
      exact Dynamics.stateRollout_succ _ _ _ k⟩

end Equilibrium

/-! ### Safety ellipsoid conditions: stability, invariance, safety, and constraint satisfaction -/

section SafetyRegion

/-- Control convergence from state convergence: whenever `u₀ ∈ boxDomain Bu` and `X t → x₀`,
the saturated feedback `satFeedback Bu K x₀ u₀ (X t)` converges to `u₀`. -/
theorem tendsto_satFeedback_of_tendsto {n m : ℕ} {Bu : BoxBounds m}
    (K : Matrix (Fin m) (Fin n) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ boxDomain Bu)
    {X : ℕ → EuclideanSpace ℝ (Fin n)} (hX : Tendsto X atTop (𝓝 x₀)) :
    Tendsto (fun t ↦ satFeedback Bu K x₀ u₀ (X t)) atTop (𝓝 u₀) := by
  have hcont := (continuous_satFeedback Bu K x₀ u₀).tendsto x₀
  rw [satFeedback_eq_self_at_eq K hu₀] at hcont
  exact hcont.comp hX

/-- Stakeholder utility convergence along converging state trajectories: whenever
`x₀ ∈ boxDomain Bx`, `u₀ ∈ boxDomain Bu`, `X t ∈ boxDomain Bx` for all `t`, `X t → x₀`, and `f`
is continuous on `boxDomain Bx ×ˢ boxDomain Bu`, the evaluated utility
`f (X t) (satFeedback Bu K x₀ u₀ (X t))` converges to `f x₀ u₀`. -/
theorem tendsto_utility_of_tendsto {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    (K : Matrix (Fin m) (Fin n) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ boxDomain Bx) (hu₀ : u₀ ∈ boxDomain Bu)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ f p.1 p.2)
      (boxDomain Bx ×ˢ boxDomain Bu))
    {X : ℕ → EuclideanSpace ℝ (Fin n)} (hX_mem : ∀ t, X t ∈ boxDomain Bx)
    (hX : Tendsto X atTop (𝓝 x₀)) :
    Tendsto (fun t ↦ f (X t) (satFeedback Bu K x₀ u₀ (X t))) atTop (𝓝 (f x₀ u₀)) := by
  have hU := tendsto_satFeedback_of_tendsto K hu₀ hX
  have hpair : Tendsto (fun t ↦ (X t, satFeedback Bu K x₀ u₀ (X t)))
      atTop (nhdsWithin (x₀, u₀) (boxDomain Bx ×ˢ boxDomain Bu)) :=
    tendsto_inf.mpr ⟨hX.prodMk_nhds hU, tendsto_principal.mpr
      (Eventually.of_forall fun t ↦ ⟨hX_mem t, satFeedback_mem_boxDomain Bu K x₀ u₀ (X t)⟩)⟩
  exact (hf.continuousWithinAt ⟨hx₀, hu₀⟩).tendsto.comp hpair

/-- Distance bound on saturated feedback around an admissible equilibrium control `u₀`:
`‖satFeedback Bu K x₀ u₀ x - u₀‖ ≤ ‖WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp))‖`. -/
theorem norm_satFeedback_sub_le {n m : ℕ} {Bu : BoxBounds m}
    (K : Matrix (Fin m) (Fin n) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ boxDomain Bu)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖satFeedback Bu K x₀ u₀ x - u₀‖ ≤ ‖WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp))‖ := by
  rw [← dist_eq_norm, satFeedback_apply]
  have hsat : satVec Bu u₀ = u₀ := satVec_eq_self_of_mem Bu hu₀
  calc dist (satVec Bu (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)) u₀
      = dist (satVec Bu (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)) (satVec Bu u₀) := by
          rw [hsat]
    _ ≤ dist (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) u₀ := dist_satVec_le Bu _ _
    _ = ‖WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp))‖ := by
        rw [dist_eq_norm, add_sub_cancel_right]

private lemma affine_step_eq_linear_sub {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (heq : x₀ = WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) + h)
    (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (A *ᵥ x.ofLp +
        B *ᵥ (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀).ofLp) + h =
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ := by
  ext i
  have heq_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
  simp only [PiLp.add_apply] at heq_i ⊢
  change (A *ᵥ x.ofLp + B *ᵥ (-(K *ᵥ (x - x₀).ofLp) + u₀.ofLp)) i + h i =
    ((A - B * K) *ᵥ (x - x₀).ofLp) i + x₀ i
  have hx : x.ofLp = (x - x₀).ofLp + x₀.ofLp := by
    ext j; simp
  rw [hx, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_neg,
    Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  rw [heq_i]
  change ((A *ᵥ (x - x₀).ofLp) i + (A *ᵥ x₀.ofLp) i +
      (-((B * K) *ᵥ (x - x₀).ofLp) i + (B *ᵥ u₀.ofLp) i)) + h i =
    ((A *ᵥ (x - x₀).ofLp) i - ((B * K) *ᵥ (x - x₀).ofLp) i) +
      ((A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) i + h i)
  simp only [Pi.add_apply]
  ring

/-- Inside the ellipsoid `openEllipsoid x₀ Q`, under input and state constraint satisfaction and
linear closed-loop invariance, both saturations drop and `closedLoopStep` agrees with the linear
step `x ↦ (A - B * K)(x - x₀) + x₀`, mapping `openEllipsoid x₀ Q` into itself. -/
theorem closedLoopStep_eq_linear_of_mem {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hLinInv : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openEllipsoid x₀ Q) :
    satFeedback Bu K x₀ u₀ x = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∧
      closedLoopStep Bx Bu A B h K x₀ u₀ x =
        WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∧
      closedLoopStep Bx Bu A B h K x₀ u₀ x ∈ openEllipsoid x₀ Q := by
  have hfb : satFeedback Bu K x₀ u₀ x = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ :=
    satFeedback_eq_of_mem (hBu x hx)
  have hlin_mem : WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q :=
    hLinInv x hx
  have hstep_eq : WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (satFeedback Bu K x₀ u₀ x).ofLp) + h =
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ := by
    rw [hfb]
    exact affine_step_eq_linear_sub K heq.2.2 x
  have hstep_box :
      WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (satFeedback Bu K x₀ u₀ x).ofLp) + h ∈ boxDomain Bx := by
    rw [hstep_eq]
    exact hBx hlin_mem
  have hcl : closedLoopStep Bx Bu A B h K x₀ u₀ x =
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ := by
    rw [closedLoopStep_apply, affineSatStep_eq_of_mem hstep_box, hstep_eq]
  exact ⟨hfb, hcl, hcl ▸ hlin_mem⟩

/-- Positive invariance of `openEllipsoid x₀ Q` inside `boxDomain Bx` for `closedLoopStep`
under constraint satisfaction and linear closed-loop invariance. -/
theorem isPositiveInvariantSet_closedLoopStep {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hLinInv : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q) :
    Dynamics.IsPositiveInvariantSet (closedLoopStep Bx Bu A B h K x₀ u₀)
      (boxDomain Bx) (openEllipsoid x₀ Q) :=
  ⟨hBx, fun _ hx ↦ (closedLoopStep_eq_linear_of_mem heq hBx hBu hLinInv hx).2.2⟩

/-- Explicit power formula and invariance along any closed-loop trajectory starting in
`openEllipsoid x₀ Q`. -/
theorem closedLoop_trajectory_eq_pow_of_mem {n m : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hLinInv : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q)
    {X : ℕ → EuclideanSpace ℝ (Fin n)} (hX0 : X 0 ∈ openEllipsoid x₀ Q)
    (hXstep : ∀ t, X (t + 1) = closedLoopStep Bx Bu A B h K x₀ u₀ (X t)) (t : ℕ) :
    X t ∈ openEllipsoid x₀ Q ∧
      X t ∈ boxDomain Bx ∧
      satFeedback Bu K x₀ u₀ (X t) = WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) + u₀ ∧
      satFeedback Bu K x₀ u₀ (X t) ∈ boxDomain Bu ∧
      X t = WithLp.toLp 2 (((A - B * K) ^ t) *ᵥ (X 0 - x₀).ofLp) + x₀ := by
  have hmem : ∀ s, X s ∈ openEllipsoid x₀ Q := by
    intro s
    induction s with
    | zero => exact hX0
    | succ s ih =>
      rw [hXstep s]
      exact (closedLoopStep_eq_linear_of_mem heq hBx hBu hLinInv ih).2.2
  have hpow : ∀ s, X s = WithLp.toLp 2 (((A - B * K) ^ s) *ᵥ (X 0 - x₀).ofLp) + x₀ := by
    intro s
    induction s with
    | zero =>
      ext i
      simp
    | succ s ih =>
      have hlin := (closedLoopStep_eq_linear_of_mem heq hBx hBu hLinInv (hmem s)).2.1
      rw [hXstep s, hlin, ih]
      ext i
      have hsub : (WithLp.toLp 2 (((A - B * K) ^ s) *ᵥ (X 0 - x₀).ofLp) + x₀ - x₀).ofLp =
          ((A - B * K) ^ s) *ᵥ (X 0 - x₀).ofLp := by
        ext j; simp
      rw [hsub, Matrix.mulVec_mulVec, ← pow_succ']
  have hXt := hmem t
  have hfb := (closedLoopStep_eq_linear_of_mem heq hBx hBu hLinInv hXt).1
  exact ⟨hXt, hBx hXt, hfb, hfb ▸ hBu (X t) hXt, hpow t⟩

/-- Whenever `Q.PosDef`, `openEllipsoid x₀ Q` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_openEllipsoid {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Bornology.IsBounded (openEllipsoid x₀ Q) :=
  (Matrix.isCompact_quadraticEllipsoid x₀ hQ).isBounded.subset
    (openEllipsoid_subset_quadraticEllipsoid x₀ Q)

/-- Whenever `Q.PosDef`, `openEllipsoid x₀ Q` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_openEllipsoid {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Convex ℝ (openEllipsoid x₀ Q) := by
  have hQinv_sym : Q⁻¹.IsHermitian := hQ.inv.isHermitian
  have hQinv_psd : Q⁻¹.PosSemidef := hQ.inv.posSemidef
  have hq_nonneg : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by
    intro v
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hQinv_psd.dotProduct_mulVec_nonneg v.ofLp
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ = ⟪v, Q⁻¹.toEuclideanLin u⟫_ℝ := by
    intro u v
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q⁻¹
    calc ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ
        = ⟪(Q⁻¹ᴴ).toEuclideanLin u, v⟫_ℝ := by
          rw [hadj, LinearMap.adjoint_inner_left]
      _ = ⟪Q⁻¹.toEuclideanLin u, v⟫_ℝ := by rw [hQinv_sym.eq]
      _ = ⟪v, Q⁻¹.toEuclideanLin u⟫_ℝ := real_inner_comm _ _
  intro x hx y hy a b ha hb hab
  rw [mem_openEllipsoid_iff] at hx hy ⊢
  let u : EuclideanSpace ℝ (Fin n) := x - x₀
  let v : EuclideanSpace ℝ (Fin n) := y - x₀
  have hcomb : a • x + b • y - x₀ = a • u + b • v := by
    ext i
    simp only [u, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : x₀ i = (a + b) * x₀ i := by rw [hab, one_mul]
    linarith
  have hdiff : 0 ≤ ⟪u - v, Q⁻¹.toEuclideanLin (u - v)⟫_ℝ := hq_nonneg (u - v)
  have hexp_diff : ⟪u - v, Q⁻¹.toEuclideanLin (u - v)⟫_ℝ =
      ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ - 2 * ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ +
        ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by
    simp only [inner_sub_left, map_sub, inner_sub_right, hsymm v u]
    ring
  have hcross : 2 * ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ ≤
      ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ + ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by linarith
  have hexp_comb : ⟪a • u + b • v, Q⁻¹.toEuclideanLin (a • u + b • v)⟫_ℝ =
      a ^ 2 * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ +
        a * b * (2 * ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ) +
        b ^ 2 * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, map_add, map_smul, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hsymm v u]
    ring
  have hle : ⟪a • u + b • v, Q⁻¹.toEuclideanLin (a • u + b • v)⟫_ℝ ≤
      a * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ + b * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)
    have hid : a ^ 2 * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ +
        a * b * (⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ + ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ) +
        b ^ 2 * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ =
        a * (a + b) * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ +
          b * (a + b) * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by ring
    rw [hexp_comb]
    calc a ^ 2 * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ + a * b * (2 * ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ) +
          b ^ 2 * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ
        ≤ a ^ 2 * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ +
            a * b * (⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ + ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ) +
            b ^ 2 * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by linarith
      _ = a * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ + b * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by
          rw [hid, hab, mul_one, mul_one]
  rw [hcomb]
  refine hle.trans_lt ?_
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa [u, v] using hy
  · have ha_lt : a * ⟪u, Q⁻¹.toEuclideanLin u⟫_ℝ < a * 1 :=
      mul_lt_mul_of_pos_left (by simpa [u] using hx) ha_pos
    have hy' : ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ < 1 := by simpa [v] using hy
    have hb_le : b * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ ≤ b * 1 :=
      mul_le_mul_of_nonneg_left hy'.le hb
    linarith

/-- Full closed-loop guarantees on the safety ellipsoid `openEllipsoid x₀ Q`: convexity,
boundedness, LMI membership, positive invariance, unsaturation, state/input constraint
satisfaction, sustainability, and exponential convergence of both state and control to
`(x₀, u₀)`. -/
theorem safetyRegion_closedLoop_guarantees {n m N : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    (hQ : Q.PosDef)
    (hSchur : (A - B * K).IsSchurStable)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hLinInv : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q)
    (hSafe : ∀ x ∈ openEllipsoid x₀ Q,
      IsSustainable f fMin x (satFeedback Bu K x₀ u₀ x)) :
    Dynamics.IsPositiveInvariantSet (closedLoopStep Bx Bu A B h K x₀ u₀)
        (boxDomain Bx) (openEllipsoid x₀ Q) ∧
      Convex ℝ (openEllipsoid x₀ Q) ∧
      Bornology.IsBounded (openEllipsoid x₀ Q) ∧
      ∃ M_x > 0, ∃ M_u > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ (x_init : EuclideanSpace ℝ (Fin n)) (X : ℕ → EuclideanSpace ℝ (Fin n)),
          X 0 = x_init →
          (∀ t, X (t + 1) = closedLoopStep Bx Bu A B h K x₀ u₀ (X t)) →
          x_init ∈ openEllipsoid x₀ Q →
          (∀ t, X t ∈ openEllipsoid x₀ Q ∧
            (-Matrix.ellipsoidLMI Q (X t - x₀)).PosDef ∧
            (X t, satFeedback Bu K x₀ u₀ (X t)) ∈ boxDomain Bx ×ˢ boxDomain Bu ∧
            satFeedback Bu K x₀ u₀ (X t) =
              WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) + u₀ ∧
            IsSustainable f fMin (X t) (satFeedback Bu K x₀ u₀ (X t)) ∧
            ‖X t - x₀‖ ≤ M_x * γ ^ t * ‖x_init - x₀‖ ∧
            ‖satFeedback Bu K x₀ u₀ (X t) - u₀‖ ≤ M_u * γ ^ t * ‖x_init - x₀‖) ∧
          Tendsto X atTop (𝓝 x₀) ∧
          Tendsto (fun t ↦ satFeedback Bu K x₀ u₀ (X t)) atTop (𝓝 u₀) := by
  refine ⟨isPositiveInvariantSet_closedLoopStep heq hBx hBu hLinInv,
    convex_openEllipsoid x₀ hQ, isBounded_openEllipsoid x₀ hQ, ?_⟩
  obtain ⟨M_x, hMx_pos, γ, hγ, hbound⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hSchur
  let KL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨K.toEuclideanLin, LinearMap.continuous_of_finiteDimensional K.toEuclideanLin⟩
  let M_u : ℝ := (‖KL‖ + 1) * M_x
  have hMu_pos : 0 < M_u := mul_pos (by linarith [norm_nonneg KL]) hMx_pos
  refine ⟨M_x, hMx_pos, M_u, hMu_pos, γ, hγ, fun x_init X hX0 hXstep hx_init ↦ ?_⟩
  have hX0' : X 0 ∈ openEllipsoid x₀ Q := hX0 ▸ hx_init
  have hx_bound : ∀ t, ‖X t - x₀‖ ≤ M_x * γ ^ t * ‖x_init - x₀‖ := by
    intro t
    obtain ⟨-, -, -, -, hpow⟩ :=
      closedLoop_trajectory_eq_pow_of_mem heq hBx hBu hLinInv hX0' hXstep t
    have hsub : X t - x₀ = WithLp.toLp 2 (((A - B * K) ^ t) *ᵥ (x_init - x₀).ofLp) := by
      rw [hpow, add_sub_cancel_right, hX0]
    have hnorm0 : ‖WithLp.toLp 2 (x_init - x₀).ofLp‖ = ‖x_init - x₀‖ := rfl
    rw [hsub]
    simpa only [hnorm0] using hbound t (x_init - x₀).ofLp
  have hu_bound : ∀ t, ‖satFeedback Bu K x₀ u₀ (X t) - u₀‖ ≤
      M_u * γ ^ t * ‖x_init - x₀‖ := by
    intro t
    have h1 := norm_satFeedback_sub_le K (x₀ := x₀) heq.2.1 (X t)
    have hneg : WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) = -(KL (X t - x₀)) := by
      ext i; simp [KL, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have h2 : ‖-(KL (X t - x₀))‖ ≤ (‖KL‖ + 1) * ‖X t - x₀‖ := by
      rw [norm_neg]
      exact (KL.le_opNorm (X t - x₀)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    calc ‖satFeedback Bu K x₀ u₀ (X t) - u₀‖
        ≤ (‖KL‖ + 1) * ‖X t - x₀‖ := h1.trans (hneg ▸ h2)
      _ ≤ (‖KL‖ + 1) * (M_x * γ ^ t * ‖x_init - x₀‖) :=
          mul_le_mul_of_nonneg_left (hx_bound t) (by linarith [norm_nonneg KL])
      _ = M_u * γ ^ t * ‖x_init - x₀‖ := by dsimp [M_u]; ring
  have hX_tend : Tendsto X atTop (𝓝 x₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t : ℕ ↦ M_x * γ ^ t * ‖x_init - x₀‖) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul M_x
      simpa only [mul_zero, zero_mul] using hp.mul_const ‖x_init - x₀‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hx_bound hlim
  have hU_tend : Tendsto (fun t ↦ satFeedback Bu K x₀ u₀ (X t)) atTop (𝓝 u₀) :=
    tendsto_satFeedback_of_tendsto K heq.2.1 hX_tend
  refine ⟨fun t ↦ ?_, hX_tend, hU_tend⟩
  obtain ⟨ht_ell, ht_bx, ht_fb, ht_bu, -⟩ :=
    closedLoop_trajectory_eq_pow_of_mem heq hBx hBu hLinInv hX0' hXstep t
  exact ⟨ht_ell, (mem_openEllipsoid_iff_neg_ellipsoidLMI_posDef hQ).mp ht_ell,
    ⟨ht_bx, ht_bu⟩, ht_fb, hSafe (X t) ht_ell, hx_bound t, hu_bound t⟩

/-- Loewner contraction `(A - B * K)ᵀ * Q⁻¹ * (A - B * K) ≤ ρ • Q⁻¹` with `ρ < 1` and `Q.PosDef`
implies Schur stability of `A - B * K` and positive invariance of `openEllipsoid x₀ Q` under the
linear closed-loop map. -/
theorem isSchurStable_and_mapsTo_openEllipsoid_of_loewner {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hQ : Q.PosDef) {ρ : ℝ} (hρ : ρ < 1)
    (hLoewner : (A - B * K)ᵀ * Q⁻¹ * (A - B * K) ≤ ρ • Q⁻¹) :
    (A - B * K).IsSchurStable ∧
      ∀ x ∈ openEllipsoid x₀ Q,
        WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q := by
  let A_cl : Matrix (Fin n) (Fin n) ℝ := A - B * K
  have hQinv : Q⁻¹.PosDef := hQ.inv
  have hStein_pos : (Matrix.steinLinearMap A_cl Q⁻¹).PosDef := by
    have hdiff_psd : (ρ • Q⁻¹ - A_clᵀ * Q⁻¹ * A_cl).PosSemidef := Matrix.le_iff.mp hLoewner
    have hsplit : Matrix.steinLinearMap A_cl Q⁻¹ =
        (1 - ρ) • Q⁻¹ + (ρ • Q⁻¹ - A_clᵀ * Q⁻¹ * A_cl) := by
      rw [Matrix.steinLinearMap_apply]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    exact (hQinv.smul (sub_pos.mpr hρ)).add_posSemidef hdiff_psd
  have hSchur : A_cl.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨Q⁻¹, Matrix.steinLinearMap A_cl Q⁻¹, hQinv, hStein_pos, rfl⟩
  refine ⟨hSchur, fun x hx ↦ ?_⟩
  rw [mem_openEllipsoid_iff_dotProduct] at hx ⊢
  have hsub : (WithLp.toLp 2 (A_cl *ᵥ (x - x₀).ofLp) + x₀ - x₀).ofLp =
      A_cl *ᵥ (x - x₀).ofLp := by
    ext i; simp
  rw [hsub]
  have hquad : (A_cl *ᵥ (x - x₀).ofLp) ⬝ᵥ Q⁻¹ *ᵥ (A_cl *ᵥ (x - x₀).ofLp) =
      (x - x₀).ofLp ⬝ᵥ (A_clᵀ * Q⁻¹ * A_cl) *ᵥ (x - x₀).ofLp := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (x - x₀).ofLp A_clᵀ, Matrix.vecMul_transpose]
  have hnonneg : 0 ≤ (x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp := by
    simpa only [star_trivial] using hQinv.posSemidef.dotProduct_mulVec_nonneg (x - x₀).ofLp
  have hle : (x - x₀).ofLp ⬝ᵥ (A_clᵀ * Q⁻¹ * A_cl) *ᵥ (x - x₀).ofLp ≤
      ρ * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp) := by
    have hpsd := Matrix.dotProduct_mulVec_nonpos_of_le_zero (sub_nonpos.mpr hLoewner)
      (x - x₀).ofLp
    simpa only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonpos] using hpsd
  have hρ' : ρ * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp) ≤
      max ρ 0 * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp) :=
    mul_le_mul_of_nonneg_right (le_max_left ρ 0) hnonneg
  have hlt : max ρ 0 * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp) < 1 := by
    have hm_lt : max ρ 0 < 1 := max_lt hρ zero_lt_one
    have hm_nn : 0 ≤ max ρ 0 := le_max_right ρ 0
    calc max ρ 0 * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp)
        ≤ max ρ 0 * 1 := mul_le_mul_of_nonneg_left hx.le hm_nn
      _ < 1 := by linarith
  exact (hquad ▸ hle).trans_lt (hρ'.trans_lt hlt)

/-- Strict Stein Lyapunov positivity `(Matrix.steinLinearMap (A - B * K) Q⁻¹).PosDef` with
`Q.PosDef` yields an explicit Loewner contraction factor `ρ ∈ [0, 1)` with
`(A - B * K)ᵀ * Q⁻¹ * (A - B * K) ≤ ρ • Q⁻¹`. -/
theorem exists_loewner_contraction_of_posDef_steinLinearMap {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hStein : (Matrix.steinLinearMap (A - B * K) Q⁻¹).PosDef) :
    ∃ ρ ∈ Ico (0 : ℝ) 1, (A - B * K)ᵀ * Q⁻¹ * (A - B * K) ≤ ρ • Q⁻¹ := by
  let A_cl : Matrix (Fin n) (Fin n) ℝ := A - B * K
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.steinLinearMap A_cl Q⁻¹
  obtain ⟨μ, _, hμ_pos, _, hR_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hStein
  obtain ⟨_, β, _, hβ_pos, hQ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ Q⁻¹) continuous_const fun _ ↦ hQ.inv
  let ε : ℝ := min (1 / 2) (μ / β)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hμ_pos hβ_pos)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_ratio : ε ≤ μ / β := min_le_right _ _
  let ρ : ℝ := 1 - ε
  have hρ_mem : ρ ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  refine ⟨ρ, hρ_mem, ?_⟩
  rw [Matrix.le_iff]
  have hsym : (ρ • Q⁻¹ - A_clᵀ * Q⁻¹ * A_cl).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    have hQsym : Q⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.inv.isHermitian
    have hAsym : (A_clᵀ * Q⁻¹ * A_cl).IsSymm := by
      change (A_clᵀ * Q⁻¹ * A_cl)ᵀ = A_clᵀ * Q⁻¹ * A_cl
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQsym.eq,
        Matrix.mul_assoc]
    exact (hQsym.smul ρ).sub hAsym
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun v ↦ ?_⟩
  have hR_lo : μ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ v ⬝ᵥ R *ᵥ v := by
    simpa [Matrix.toQuadraticForm'_apply] using (hR_bds () (WithLp.toLp 2 v)).1
  have hQ_hi : v ⬝ᵥ Q⁻¹ *ᵥ v ≤ β * ‖WithLp.toLp 2 v‖ ^ 2 := by
    simpa [Matrix.toQuadraticForm'_apply] using (hQ_bds () (WithLp.toLp 2 v)).2
  have hεQ_le_R : ε * (v ⬝ᵥ Q⁻¹ *ᵥ v) ≤ v ⬝ᵥ R *ᵥ v := by
    calc ε * (v ⬝ᵥ Q⁻¹ *ᵥ v)
        ≤ (μ / β) * (β * ‖WithLp.toLp 2 v‖ ^ 2) :=
          mul_le_mul hε_ratio hQ_hi (by
            simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg v)
            (div_nonneg hμ_pos.le hβ_pos.le)
      _ = μ * ‖WithLp.toLp 2 v‖ ^ 2 := by field_simp [hβ_pos.ne']
      _ ≤ v ⬝ᵥ R *ᵥ v := hR_lo
  have hrew : ρ • Q⁻¹ - A_clᵀ * Q⁻¹ * A_cl = R - ε • Q⁻¹ := by
    dsimp [R, ρ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change 0 ≤ star v ⬝ᵥ (ρ • Q⁻¹ - A_clᵀ * Q⁻¹ * A_cl) *ᵥ v
  rw [hrew]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  linarith

/-- Closed-loop safety-ellipsoid guarantees derived directly from the strict Stein condition
`(Matrix.steinLinearMap (A - B * K) Q⁻¹).PosDef`. -/
theorem safetyRegion_closedLoop_of_stein {n m N : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    (hQ : Q.PosDef)
    (hStein : (Matrix.steinLinearMap (A - B * K) Q⁻¹).PosDef)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hSafe : ∀ x ∈ openEllipsoid x₀ Q,
      IsSustainable f fMin x (satFeedback Bu K x₀ u₀ x)) :
    Dynamics.IsPositiveInvariantSet (closedLoopStep Bx Bu A B h K x₀ u₀)
        (boxDomain Bx) (openEllipsoid x₀ Q) ∧
      Convex ℝ (openEllipsoid x₀ Q) ∧
      Bornology.IsBounded (openEllipsoid x₀ Q) ∧
      ∃ M_x > 0, ∃ M_u > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ (x_init : EuclideanSpace ℝ (Fin n)) (X : ℕ → EuclideanSpace ℝ (Fin n)),
          X 0 = x_init →
          (∀ t, X (t + 1) = closedLoopStep Bx Bu A B h K x₀ u₀ (X t)) →
          x_init ∈ openEllipsoid x₀ Q →
          (∀ t, X t ∈ openEllipsoid x₀ Q ∧
            (-Matrix.ellipsoidLMI Q (X t - x₀)).PosDef ∧
            (X t, satFeedback Bu K x₀ u₀ (X t)) ∈ boxDomain Bx ×ˢ boxDomain Bu ∧
            satFeedback Bu K x₀ u₀ (X t) =
              WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) + u₀ ∧
            IsSustainable f fMin (X t) (satFeedback Bu K x₀ u₀ (X t)) ∧
            ‖X t - x₀‖ ≤ M_x * γ ^ t * ‖x_init - x₀‖ ∧
            ‖satFeedback Bu K x₀ u₀ (X t) - u₀‖ ≤ M_u * γ ^ t * ‖x_init - x₀‖) ∧
          Tendsto X atTop (𝓝 x₀) ∧
          Tendsto (fun t ↦ satFeedback Bu K x₀ u₀ (X t)) atTop (𝓝 u₀) := by
  obtain ⟨ρ, hρ, hLoewner⟩ := exists_loewner_contraction_of_posDef_steinLinearMap hQ hStein
  obtain ⟨hSchur, hLinInv⟩ :=
    isSchurStable_and_mapsTo_openEllipsoid_of_loewner x₀ hQ hρ.2 hLoewner
  exact safetyRegion_closedLoop_guarantees heq hQ hSchur hBx hBu hLinInv hSafe

end SafetyRegion

/-! ### Robust sustainability under bounded disturbances and sharpness witness -/

section RobustSustainability

private lemma inner_inv_add_le_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ C > 0, ∀ t > 0, ∀ y d : EuclideanSpace ℝ (Fin n),
      ⟪y + d, Q⁻¹.toEuclideanLin (y + d)⟫_ℝ ≤
        (1 + t ^ 2) * ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ + (1 + t⁻¹ ^ 2) * C * ‖d‖ ^ 2 := by
  have hQinv : Q⁻¹.PosDef := hQ.inv
  obtain ⟨_, b, _, hb_pos, hQ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ Q⁻¹) continuous_const fun _ ↦ hQinv
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ = ⟪v, Q⁻¹.toEuclideanLin u⟫_ℝ := by
    intro u v
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q⁻¹
    calc ⟪u, Q⁻¹.toEuclideanLin v⟫_ℝ
        = ⟪(Q⁻¹ᴴ).toEuclideanLin u, v⟫_ℝ := by
          rw [hadj, LinearMap.adjoint_inner_left]
      _ = ⟪Q⁻¹.toEuclideanLin u, v⟫_ℝ := by rw [hQinv.isHermitian.eq]
      _ = ⟪v, Q⁻¹.toEuclideanLin u⟫_ℝ := real_inner_comm _ _
  have hq_nonneg : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by
    intro v
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hQinv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have hq_upper : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ ≤ b * ‖v‖ ^ 2 := by
    intro v
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa [Matrix.toQuadraticForm'_apply] using (hQ_bds () v).2
  refine ⟨b, hb_pos, fun t ht y d ↦ ?_⟩
  have hdiff : 0 ≤ ⟪t • y - t⁻¹ • d, Q⁻¹.toEuclideanLin (t • y - t⁻¹ • d)⟫_ℝ :=
    hq_nonneg _
  have hexp_diff : ⟪t • y - t⁻¹ • d, Q⁻¹.toEuclideanLin (t • y - t⁻¹ • d)⟫_ℝ =
      t ^ 2 * ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ -
        2 * ⟪y, Q⁻¹.toEuclideanLin d⟫_ℝ +
        t⁻¹ ^ 2 * ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, map_sub, map_smul, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hsymm d y]
    have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have hid :
        t * (t * ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ - t⁻¹ * ⟪y, Q⁻¹.toEuclideanLin d⟫_ℝ) -
            t⁻¹ * (t * ⟪y, Q⁻¹.toEuclideanLin d⟫_ℝ - t⁻¹ * ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ) =
          t ^ 2 * ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ -
            2 * (t * t⁻¹) * ⟪y, Q⁻¹.toEuclideanLin d⟫_ℝ +
            t⁻¹ ^ 2 * ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ := by ring
    rw [hid, hmul, mul_one]
  have hexp_sum : ⟪y + d, Q⁻¹.toEuclideanLin (y + d)⟫_ℝ =
      ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ + 2 * ⟪y, Q⁻¹.toEuclideanLin d⟫_ℝ +
        ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, map_add, hsymm d y]
    ring
  have hcomb : ⟪y + d, Q⁻¹.toEuclideanLin (y + d)⟫_ℝ ≤
      (1 + t ^ 2) * ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ +
        (1 + t⁻¹ ^ 2) * ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ := by linarith
  have hd_bnd : (1 + t⁻¹ ^ 2) * ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ ≤
      (1 + t⁻¹ ^ 2) * b * ‖d‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq_upper d) (by positivity)
  linarith

/-- If `Q.PosDef`, `openEllipsoid x₀ Q ⊆ boxDomain Bx`, and the nominal closed-loop step maps
`openEllipsoid x₀ Q` strictly inside `{x | ⟪x - x₀, Q⁻¹ (x - x₀)⟫ ≤ ρ}` for some `ρ < 1`, then
there exists `δ > 0` such that `openEllipsoid x₀ Q` is robust positive invariant for
`perturbedClosedLoopStep` under disturbances in `Metric.ball 0 δ`. -/
theorem exists_ball_robustPositiveInvariant_of_contraction {n m : ℕ}
    {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hContr : ∃ ρ < 1, ∀ x ∈ openEllipsoid x₀ Q,
      ⟪closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀,
        Q⁻¹.toEuclideanLin (closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀)⟫_ℝ ≤ ρ) :
    ∃ δ > 0, Dynamics.IsRobustPositiveInvariantSet
      (perturbedClosedLoopStep Bx Bu A B h K x₀ u₀)
      (boxDomain Bx) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) (openEllipsoid x₀ Q) := by
  obtain ⟨ρ, hρ_lt, hρ⟩ := hContr
  have hQinv_psd : Q⁻¹.PosSemidef := hQ.inv.posSemidef
  have hρ_nn : 0 ≤ ρ := by
    have h0 := hρ x₀ (center_mem_openEllipsoid x₀ Q)
    have hq0 : 0 ≤ ⟪closedLoopStep Bx Bu A B h K x₀ u₀ x₀ - x₀,
        Q⁻¹.toEuclideanLin (closedLoopStep Bx Bu A B h K x₀ u₀ x₀ - x₀)⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      simpa only [star_trivial] using hQinv_psd.dotProduct_mulVec_nonneg _
    exact hq0.trans h0
  obtain ⟨C, hC_pos, hquad⟩ := inner_inv_add_le_of_posDef hQ
  let t : ℝ := min 1 ((1 - ρ) / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (by linarith)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_half : t ≤ (1 - ρ) / 2 := min_le_right _ _
  have ht_sq : t ^ 2 ≤ (1 - ρ) / 2 := by
    calc t ^ 2 = t * t := sq t
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right ht_le_one ht_pos.le
      _ = t := one_mul t
      _ ≤ (1 - ρ) / 2 := ht_le_half
  let Kconst : ℝ := (1 + t⁻¹ ^ 2) * C
  have hK_pos : 0 < Kconst := mul_pos (by positivity) hC_pos
  let δ : ℝ := min 1 ((1 - ρ) / (4 * Kconst))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  refine ⟨δ, hδ_pos, hBx, fun x hx d hd ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hd
  have hd_lt_one : ‖d‖ < 1 := hd.trans_le (min_le_left _ _)
  have hd_lt_bnd : ‖d‖ < (1 - ρ) / (4 * Kconst) := hd.trans_le (min_le_right _ _)
  have hd_sq : ‖d‖ ^ 2 < (1 - ρ) / (4 * Kconst) := by
    calc ‖d‖ ^ 2 = ‖d‖ * ‖d‖ := sq ‖d‖
      _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hd_lt_one.le (norm_nonneg d)
      _ = ‖d‖ := one_mul ‖d‖
      _ < (1 - ρ) / (4 * Kconst) := hd_lt_bnd
  rw [mem_openEllipsoid_iff, perturbedClosedLoopStep_apply]
  have hrew : closedLoopStep Bx Bu A B h K x₀ u₀ x + d - x₀ =
      (closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀) + d := by abel
  rw [hrew]
  let y : EuclideanSpace ℝ (Fin n) := closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀
  have hq_y : 0 ≤ ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hQinv_psd.dotProduct_mulVec_nonneg y.ofLp
  have hterm1 : (1 + t ^ 2) * ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ ≤ (1 + ρ) / 2 := by
    have h1 : (1 + t ^ 2) * ⟪y, Q⁻¹.toEuclideanLin y⟫_ℝ ≤ (1 + (1 - ρ) / 2) * ρ :=
      mul_le_mul (by linarith) (hρ x hx) hq_y (by linarith)
    have h2 : (1 + (1 - ρ) / 2) * ρ ≤ (1 + (1 - ρ) / 2) * 1 := by
      nlinarith
    have h3 : (1 - ρ) / 2 * ρ ≤ (1 - ρ) / 2 := by nlinarith
    linarith
  have hterm2 : (1 + t⁻¹ ^ 2) * C * ‖d‖ ^ 2 < (1 - ρ) / 4 := by
    have hmul : Kconst * ‖d‖ ^ 2 < Kconst * ((1 - ρ) / (4 * Kconst)) :=
      mul_lt_mul_of_pos_left hd_sq hK_pos
    have hcancel : Kconst * ((1 - ρ) / (4 * Kconst)) = (1 - ρ) / 4 := by
      field_simp [hK_pos.ne']
    simpa only [Kconst] using hmul.trans_eq hcancel
  have hstep := hquad t ht_pos y d
  linarith

/-- Pointwise openness form of robust one-step invariance: under nominal positive invariance of
`openEllipsoid x₀ Q`, state/input box constraint satisfaction, and sustainability on
`openEllipsoid x₀ Q`, every state `x ∈ openEllipsoid x₀ Q` admits a disturbance radius `δ > 0`
keeping `perturbedClosedLoopStep` inside `openEllipsoid x₀ Q`, unsaturated, and sustainable. -/
theorem exists_pointwise_ball_perturbedClosedLoopStep_mem {n m N : ℕ}
    {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ}
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hInv : ∀ x ∈ openEllipsoid x₀ Q,
      closedLoopStep Bx Bu A B h K x₀ u₀ x ∈ openEllipsoid x₀ Q)
    (hSafe : ∀ x ∈ openEllipsoid x₀ Q,
      IsSustainable f fMin x (satFeedback Bu K x₀ u₀ x))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openEllipsoid x₀ Q) :
    ∃ δ > 0, ∀ d ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ,
      let x' := perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ x d
      x' ∈ openEllipsoid x₀ Q ∧
      satFeedback Bu K x₀ u₀ x' = WithLp.toLp 2 (-(K *ᵥ (x' - x₀).ofLp)) + u₀ ∧
      (x', satFeedback Bu K x₀ u₀ x') ∈ boxDomain Bx ×ˢ boxDomain Bu ∧
      IsSustainable f fMin x' (satFeedback Bu K x₀ u₀ x') := by
  let y := closedLoopStep Bx Bu A B h K x₀ u₀ x
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_openEllipsoid x₀ Q) y (hInv x hx)
  refine ⟨δ, hδ_pos, fun d hd ↦ ?_⟩
  have hy_d : y + d ∈ openEllipsoid x₀ Q := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_zero_right] using hd
  have hx'_mem : perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ x d ∈ openEllipsoid x₀ Q := by
    simpa only [perturbedClosedLoopStep_apply] using hy_d
  have hfb := satFeedback_eq_of_mem (hBu _ hx'_mem)
  exact ⟨hx'_mem, hfb, ⟨hBx hx'_mem, hfb ▸ hBu _ hx'_mem⟩, hSafe _ hx'_mem⟩

/-- **Robust sustainability under bounded disturbances**: if `Q.PosDef`,
`openEllipsoid x₀ Q ⊆ boxDomain Bx`, the linear feedback is unsaturated on `openEllipsoid x₀ Q`,
all feedback pairs on `openEllipsoid x₀ Q` are sustainable, and the nominal closed-loop map
contracts strictly inside the `Q⁻¹`-ellipsoid, then there exists `δ > 0` such that
`openEllipsoid x₀ Q` is robust positive invariant under `Metric.ball 0 δ` and every perturbed
trajectory starting in `openEllipsoid x₀ Q` remains in `openEllipsoid x₀ Q`, satisfies state/input
box constraints without control saturation, and remains sustainable at all times. -/
theorem remark1_robust_sustainability {n m N : ℕ} {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ}
    (hQ : Q.PosDef)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hContr : ∃ ρ < 1, ∀ x ∈ openEllipsoid x₀ Q,
      ⟪closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀,
        Q⁻¹.toEuclideanLin (closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀)⟫_ℝ ≤ ρ)
    (hSafe : ∀ x ∈ openEllipsoid x₀ Q,
      IsSustainable f fMin x (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)) :
    ∃ δ > 0,
      Dynamics.IsRobustPositiveInvariantSet
        (perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) (boxDomain Bx)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) (openEllipsoid x₀ Q) ∧
      ∀ (x_init : EuclideanSpace ℝ (Fin n)) (d X : ℕ → EuclideanSpace ℝ (Fin n)),
        x_init ∈ openEllipsoid x₀ Q →
        (∀ t, d t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) →
        X = Dynamics.stateRollout
          (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x_init d →
        ∀ t, X t ∈ openEllipsoid x₀ Q ∧
          satFeedback Bu K x₀ u₀ (X t) =
            WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) + u₀ ∧
          (X t, satFeedback Bu K x₀ u₀ (X t)) ∈ boxDomain Bx ×ˢ boxDomain Bu ∧
          IsSustainable f fMin (X t) (satFeedback Bu K x₀ u₀ (X t)) := by
  obtain ⟨δ, hδ_pos, hRPI⟩ :=
    exists_ball_robustPositiveInvariant_of_contraction hQ hBx hContr
  refine ⟨δ, hδ_pos, hRPI, fun x_init d X hx_init hd hX t ↦ ?_⟩
  subst hX
  have hmem : ∀ s, Dynamics.stateRollout
      (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x_init d s ∈
      openEllipsoid x₀ Q := by
    intro s
    induction s with
    | zero => exact hx_init
    | succ s ih => exact hRPI.step_mem ih (hd s)
  have ht_ell := hmem t
  have ht_fb :
      satFeedback Bu K x₀ u₀
          (Dynamics.stateRollout
            (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x_init d t) =
        WithLp.toLp 2
          (-(K *ᵥ (Dynamics.stateRollout
            (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x_init d t - x₀).ofLp)) +
          u₀ :=
    satFeedback_eq_of_mem (hBu _ ht_ell)
  exact ⟨ht_ell, ht_fb, ⟨hBx ht_ell, ht_fb ▸ hBu _ ht_ell⟩, ht_fb ▸ hSafe _ ht_ell⟩

/-- Robust sustainability from the Loewner contraction
`(A - B * K)ᵀ * Q⁻¹ * (A - B * K) ≤ ρ • Q⁻¹` with `ρ < 1` at an equilibrium `(x₀, u₀)`. -/
theorem remark1_robust_sustainability_of_loewner {n m N : ℕ}
    {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    (hQ : Q.PosDef)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    {ρ : ℝ} (hρ : ρ < 1)
    (hLoewner : (A - B * K)ᵀ * Q⁻¹ * (A - B * K) ≤ ρ • Q⁻¹)
    (hSafe : ∀ x ∈ openEllipsoid x₀ Q,
      IsSustainable f fMin x (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)) :
    (A - B * K).IsSchurStable ∧
      ∃ δ > 0,
        Dynamics.IsRobustPositiveInvariantSet
          (perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) (boxDomain Bx)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) (openEllipsoid x₀ Q) ∧
        ∀ (x_init : EuclideanSpace ℝ (Fin n)) (d X : ℕ → EuclideanSpace ℝ (Fin n)),
          x_init ∈ openEllipsoid x₀ Q →
          (∀ t, d t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) →
          X = Dynamics.stateRollout
            (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x_init d →
          ∀ t, X t ∈ openEllipsoid x₀ Q ∧
            satFeedback Bu K x₀ u₀ (X t) =
              WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) + u₀ ∧
            (X t, satFeedback Bu K x₀ u₀ (X t)) ∈ boxDomain Bx ×ˢ boxDomain Bu ∧
            IsSustainable f fMin (X t) (satFeedback Bu K x₀ u₀ (X t)) := by
  obtain ⟨hSchur, hLinInv⟩ :=
    isSchurStable_and_mapsTo_openEllipsoid_of_loewner x₀ hQ hρ hLoewner
  have hContr : ∃ ρ' < 1, ∀ x ∈ openEllipsoid x₀ Q,
      ⟪closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀,
        Q⁻¹.toEuclideanLin (closedLoopStep Bx Bu A B h K x₀ u₀ x - x₀)⟫_ℝ ≤ ρ' := by
    refine ⟨max ρ 0, max_lt hρ zero_lt_one, fun x hx ↦ ?_⟩
    have hcl := (closedLoopStep_eq_linear_of_mem heq hBx hBu hLinInv hx).2.1
    rw [hcl, add_sub_cancel_right, Matrix.inner_toEuclideanLin_eq_dotProduct]
    have hquad : ((A - B * K) *ᵥ (x - x₀).ofLp) ⬝ᵥ
          Q⁻¹ *ᵥ ((A - B * K) *ᵥ (x - x₀).ofLp) =
        (x - x₀).ofLp ⬝ᵥ ((A - B * K)ᵀ * Q⁻¹ * (A - B * K)) *ᵥ (x - x₀).ofLp := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (x - x₀).ofLp (A - B * K)ᵀ, Matrix.vecMul_transpose]
    have hle : (x - x₀).ofLp ⬝ᵥ ((A - B * K)ᵀ * Q⁻¹ * (A - B * K)) *ᵥ (x - x₀).ofLp ≤
        ρ * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp) := by
      have hpsd := Matrix.dotProduct_mulVec_nonpos_of_le_zero (sub_nonpos.mpr hLoewner)
        (x - x₀).ofLp
      simpa only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, sub_nonpos] using hpsd
    have hnonneg : 0 ≤ (x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp := by
      simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg (x - x₀).ofLp
    have hx_lt := (mem_openEllipsoid_iff_dotProduct).mp hx
    calc ((A - B * K) *ᵥ (x - x₀).ofLp) ⬝ᵥ Q⁻¹ *ᵥ ((A - B * K) *ᵥ (x - x₀).ofLp)
        ≤ ρ * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp) := hquad ▸ hle
      _ ≤ max ρ 0 * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp) :=
          mul_le_mul_of_nonneg_right (le_max_left ρ 0) hnonneg
      _ ≤ max ρ 0 * 1 := mul_le_mul_of_nonneg_left hx_lt.le (le_max_right ρ 0)
      _ = max ρ 0 := mul_one _
  exact ⟨hSchur, remark1_robust_sustainability hQ hBx hBu hContr hSafe⟩

/-- Robust sustainability from the strict Stein Lyapunov positivity
`(Matrix.steinLinearMap (A - B * K) Q⁻¹).PosDef` at an equilibrium `(x₀, u₀)`. -/
theorem remark1_robust_sustainability_of_stein {n m N : ℕ}
    {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ}
    (heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀)
    (hQ : Q.PosDef)
    (hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx)
    (hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu)
    (hStein : (Matrix.steinLinearMap (A - B * K) Q⁻¹).PosDef)
    (hSafe : ∀ x ∈ openEllipsoid x₀ Q,
      IsSustainable f fMin x (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)) :
    (A - B * K).IsSchurStable ∧
      ∃ δ > 0,
        Dynamics.IsRobustPositiveInvariantSet
          (perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) (boxDomain Bx)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) (openEllipsoid x₀ Q) ∧
        ∀ (x_init : EuclideanSpace ℝ (Fin n)) (d X : ℕ → EuclideanSpace ℝ (Fin n)),
          x_init ∈ openEllipsoid x₀ Q →
          (∀ t, d t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) →
          X = Dynamics.stateRollout
            (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x_init d →
          ∀ t, X t ∈ openEllipsoid x₀ Q ∧
            satFeedback Bu K x₀ u₀ (X t) =
              WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) + u₀ ∧
            (X t, satFeedback Bu K x₀ u₀ (X t)) ∈ boxDomain Bx ×ˢ boxDomain Bu ∧
            IsSustainable f fMin (X t) (satFeedback Bu K x₀ u₀ (X t)) := by
  obtain ⟨ρ, hρ, hLoewner⟩ := exists_loewner_contraction_of_posDef_steinLinearMap hQ hStein
  exact remark1_robust_sustainability_of_loewner heq hQ hBx hBu hρ.2 hLoewner hSafe

/-- **Perturbed non-convergence sharpness witness**: in 1D with `Bx = [-1, 1]`, `Bu = [-1, 1]`,
`A = 1`, `B = 1`, `K = 1 / 2`, `Q = 1`, `x₀ = 0`, `u₀ = 0`, and `f(x, u) = 1 - (x² + u²) / 2`
with threshold `1 / 4`, the open ellipsoid `(-1, 1)` is robustly positive invariant for
disturbances in `Metric.ball 0 (1 / 2)`, yet the constant nonzero disturbance `d(t) = 1 / 4` keeps
the trajectory sustainable inside `(-1, 1)` while converging to `1 / 2 ≠ 0`. -/
theorem remark1_perturbed_nonconvergence_witness :
    ∃ (Bx : BoxBounds 1) (Bu : BoxBounds 1)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (h x₀ : EuclideanSpace ℝ (Fin 1)) (u₀ : EuclideanSpace ℝ (Fin 1))
      (K : Matrix (Fin 1) (Fin 1) ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (fMin : Fin 1 → ℝ) (δ : ℝ) (d : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsEquilibriumPoint Bx Bu A B h x₀ u₀ ∧
      Q.PosDef ∧
      (A - B * K).IsSchurStable ∧
      0 < δ ∧
      (∀ t, d t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ ∧ d t ≠ 0) ∧
      Dynamics.IsRobustPositiveInvariantSet
        (perturbedClosedLoopStep Bx Bu A B h K x₀ u₀)
        (boxDomain Bx) (Metric.ball 0 δ) (openEllipsoid x₀ Q) ∧
      let X := Dynamics.stateRollout
        (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x₀ d
      let U := fun t ↦ satFeedback Bu K x₀ u₀ (X t)
      (∀ t, X t ∈ openEllipsoid x₀ Q ∧
        (X t, U t) ∈ boxDomain Bx ×ˢ boxDomain Bu ∧
        IsSustainable f fMin (X t) (U t)) ∧
      ¬ Tendsto X atTop (𝓝 x₀) := by
  let Bx : BoxBounds 1 := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let Bu : BoxBounds 1 := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let h : EuclideanSpace ℝ (Fin 1) := 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ x u ↦ 1 - ((x 0) ^ 2 + (u 0) ^ 2) / 2
  let fMin : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let δ : ℝ := 1 / 2
  let d₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
  let d : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ d₀
  have heq : IsEquilibriumPoint Bx Bu A B h x₀ u₀ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · simp [Bx, x₀]
    · simp [Bu, u₀]
    · ext i; simp [x₀, u₀, h]
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hAcl : A - B * K = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [A, B, K, Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul]
    norm_num
  have hSchur : (A - B * K).IsSchurStable := by
    rw [hAcl]
    exact Matrix.isSchurStable_smul_one (by norm_num)
  have hEll_iff : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ openEllipsoid x₀ Q ↔ (x 0) ^ 2 < 1 := by
    intro x
    rw [mem_openEllipsoid_iff_dotProduct]
    simp [x₀, Q, dotProduct, sq]
  have hAbs_of_ell : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ openEllipsoid x₀ Q → |x 0| < 1 := by
    intro x hx
    rw [hEll_iff] at hx
    have : (x 0) ^ 2 < (1 : ℝ) ^ 2 := by simpa using hx
    simpa [abs_one] using sq_lt_sq.mp this
  have hBx : openEllipsoid x₀ Q ⊆ boxDomain Bx := by
    intro x hx i
    fin_cases i
    have habs := abs_lt.mp (hAbs_of_ell x hx)
    exact ⟨habs.1.le, habs.2.le⟩
  have hBu : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∈ boxDomain Bu := by
    intro x hx i
    fin_cases i
    have habs := abs_lt.mp (hAbs_of_ell x hx)
    have hcoord : (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) 0 =
        -(1 / 2 : ℝ) * x 0 := by
      simp only [u₀, x₀, sub_zero, K, Matrix.smul_mulVec, Matrix.one_mulVec, add_zero]
      change -(1 / 2 * x 0) = -(1 / 2) * x 0
      ring
    change Bu.lower 0 ≤ (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) 0 ∧
      (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀) 0 ≤ Bu.upper 0
    rw [hcoord]
    dsimp [Bu]
    constructor <;> linarith
  have hLinInv : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q := by
    intro x hx
    rw [hEll_iff] at hx ⊢
    have hcoord : (WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀) 0 =
        (1 / 2 : ℝ) * x 0 := by
      simp only [hAcl, x₀, sub_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hcoord]
    nlinarith
  have hd_norm : ‖d₀‖ = 1 / 4 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [d₀, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq (by norm_num)]
  have hd_mem : ∀ t, d t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ ∧ d t ≠ 0 := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      dsimp only [d, δ]
      linarith [hd_norm]
    · intro hzero
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
      simp only [d, d₀, PiLp.zero_apply] at h0
      norm_num at h0
  have hRPI : Dynamics.IsRobustPositiveInvariantSet
      (perturbedClosedLoopStep Bx Bu A B h K x₀ u₀)
      (boxDomain Bx) (Metric.ball 0 δ) (openEllipsoid x₀ Q) := by
    refine ⟨hBx, fun x hx w hw ↦ ?_⟩
    have hcl := (closedLoopStep_eq_linear_of_mem heq hBx hBu hLinInv hx).2.1
    rw [perturbedClosedLoopStep_apply, hcl, hEll_iff]
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_abs : |w 0| < 1 / 2 := by
      have hle : |w 0| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
      exact hle.trans_lt (hw.trans_le (by norm_num [δ]))
    have hx_abs : |x 0| < 1 := hAbs_of_ell x hx
    have hcoord : (WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ + w) 0 =
        (1 / 2 : ℝ) * x 0 + w 0 := by
      simp only [hAcl, x₀, sub_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
        PiLp.add_apply]
      rfl
    rw [hcoord]
    have habs_lt : |(1 / 2 : ℝ) * x 0 + w 0| < 1 := by
      rw [abs_lt] at hx_abs hw_abs ⊢
      constructor <;> linarith
    have hsq : ((1 / 2 : ℝ) * x 0 + w 0) ^ 2 < 1 ^ 2 :=
      sq_lt_sq.mpr (by simpa [abs_one] using habs_lt)
    linarith
  refine ⟨Bx, Bu, A, B, h, x₀, u₀, K, Q, f, fMin, δ, d, heq, hQ, hSchur, by norm_num [δ],
    hd_mem, hRPI, ?_⟩
  intro X U
  have hX_mem : ∀ t, X t ∈ openEllipsoid x₀ Q := by
    intro t
    induction t with
    | zero => exact center_mem_openEllipsoid x₀ Q
    | succ t ih =>
      change Dynamics.stateRollout
        (fun _ ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀) x₀ d (t + 1) ∈ _
      rw [Dynamics.stateRollout_succ]
      exact hRPI.step_mem ih (hd_mem t).1
  have hX_formula : ∀ t : ℕ, X t 0 = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ t) := by
    intro t
    induction t with
    | zero =>
      change x₀ 0 = _
      simp [x₀]
    | succ t ih =>
      have hstep : X (t + 1) =
          perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ (X t) (d t) :=
        Dynamics.stateRollout_succ _ _ _ t
      have hcl := (closedLoopStep_eq_linear_of_mem heq hBx hBu hLinInv (hX_mem t)).2.1
      rw [hstep, perturbedClosedLoopStep_apply, hcl]
      simp only [hAcl, x₀, sub_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
        PiLp.add_apply, d, d₀]
      have hmul_val : ((1 / 2 : ℝ) • (X t).ofLp) 0 = (1 / 2 : ℝ) * X t 0 := rfl
      rw [hmul_val, ih, pow_succ]
      ring
  refine ⟨fun t ↦ ?_, ?_⟩
  · have ht_ell := hX_mem t
    have ht_fb : U t = WithLp.toLp 2 (-(K *ᵥ (X t - x₀).ofLp)) + u₀ :=
      satFeedback_eq_of_mem (hBu (X t) ht_ell)
    have ht_bu : U t ∈ boxDomain Bu := ht_fb ▸ hBu (X t) ht_ell
    have hx_sq : (X t 0) ^ 2 < 1 := (hEll_iff (X t)).mp ht_ell
    have hu_val : U t 0 = -(1 / 2 : ℝ) * X t 0 := by
      rw [ht_fb]
      simp only [u₀, x₀, sub_zero, K, Matrix.smul_mulVec, Matrix.one_mulVec, add_zero]
      change -(1 / 2 * X t 0) = -(1 / 2) * X t 0
      ring
    have hsus : IsSustainable f fMin (X t) (U t) := by
      intro i
      fin_cases i
      dsimp only [f, fMin]
      rw [hu_val]
      nlinarith
    exact ⟨ht_ell, ⟨hBx ht_ell, ht_bu⟩, hsus⟩
  · intro htend
    have hcoord := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto x₀ |>.comp htend
    have hlim_half : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ t)) atTop
        (𝓝 ((1 / 2 : ℝ) * (1 - 0))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    have hcoord' : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ t)) atTop (𝓝 (x₀ 0)) :=
      hcoord.congr fun t ↦ hX_formula t
    have heq_lim := tendsto_nhds_unique hcoord' hlim_half
    simp only [x₀, PiLp.zero_apply] at heq_lim
    norm_num at heq_lim

end RobustSustainability

end Papers.arxiv_2109_01428
