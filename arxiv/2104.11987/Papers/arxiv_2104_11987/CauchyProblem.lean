module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Global Well-Posedness for the (TRIGS) Cauchy Problem

This module establishes global existence and uniqueness of classical solutions on `[t₀, +∞)` for
the Tikhonov-regularized inertial gradient system (TRIGS) in a complete real Hilbert space `H`:
$$\ddot{x}(t) + \delta \sqrt{\varepsilon(t)} \dot{x}(t) + \nabla f(x(t)) + \varepsilon(t) x(t) = 0,
\qquad x(t_0) = x_0, \quad \dot{x}(t_0) = v_0.$$

We formulate the second-order Cauchy problem as the equivalent first-order Hamiltonian system
`(x, v)` via `Papers.«arxiv-2104.11987».IsTrigsCauchySol` and prove global well-posedness without
any finite-dimensionality restriction on `H`:

1. **Energy dissipation and uniform speed bound**: differentiating the mechanical energy
   `W(t) = (1 / 2) * ‖v t‖ ^ 2 + f (x t) + (1 / 2) * ε t * ‖x t‖ ^ 2` along any trajectory gives
   `W'(t) = -(δ * Real.sqrt (ε t)) * ‖v t‖ ^ 2 + (1 / 2) * ε'(t) * ‖x t‖ ^ 2 ≤ 0`, so `W` is
   antitone and `‖v t‖` is uniformly bounded by `Real.sqrt (2 * (W t₀ - f xStar))`.
2. **Local and global uniqueness**: on any compact interval `[t₀, T]`, trajectories stay in a
   bounded set where `g` is Lipschitz, so Grönwall's inequality on `H × H` yields uniqueness.
3. **Global existence via radial truncation and bootstrap trapping**: on each horizon
   `[t₀, t₀ + N]`, radially retracting position onto the closed ball of radius
   `R_N = ‖x₀‖ + M_v * N + 1` and velocity onto the closed ball of radius `R_v = M_v + 1` via
   `TauCeti.radialRetraction` produces a globally bounded, globally Lipschitz vector field on
   `H × H`. The Picard–Lindelöf theorem (`IsPicardLindelof`) yields a solution `(x_N, v_N)` on
   `[t₀, t₀ + N]`. A first-exit contradiction using energy monotonicity and the mean value theorem
   traps `(x_N, v_N)` strictly inside both balls on `[t₀, t₀ + N]`, so `(x_N, v_N)` solves the
   untruncated system on `[t₀, t₀ + N]`. Gluing via uniqueness yields a global solution.

## Main declarations

- `Papers.«arxiv-2104.11987».IsTrigsCauchySol`, `Papers.«arxiv-2104.11987».isTrigsCauchySol_def`,
  `Papers.«arxiv-2104.11987».isTrigsCauchySol_iff`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.continuousOn_vel`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.continuousOn_pos`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.apply_initial_pos`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.apply_initial_vel`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.hasDerivWithinAt_pos`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.hasDerivWithinAt_vel`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.hasDerivAt_pos`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.hasDerivAt_vel`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.derivWithin_eq`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.deriv_eq`,
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.continuousOn_accel`: first-order classical solution
  predicate and API.
- `Papers.«arxiv-2104.11987».trigsEnergy`, `Papers.«arxiv-2104.11987».trigsEnergy_def`,
  `Papers.«arxiv-2104.11987».trigsEnergy_apply`,
  `Papers.«arxiv-2104.11987».hasDerivWithinAt_trigsEnergy`,
  `Papers.«arxiv-2104.11987».trigs_energy_antitoneOn_Icc`,
  `Papers.«arxiv-2104.11987».trigs_energy_antitoneOn_Ici`,
  `Papers.«arxiv-2104.11987».trigs_velocity_norm_le_Icc`,
  `Papers.«arxiv-2104.11987».trigs_velocity_norm_le_Ici`: mechanical energy functional, dissipation
  identity, monotonicity, and uniform velocity bounds.
- `Papers.«arxiv-2104.11987».trigs_cauchy_uniqueOn_Icc`,
  `Papers.«arxiv-2104.11987».trigs_cauchy_uniqueOn`: local and global uniqueness for the (TRIGS)
  Cauchy problem.
- `Papers.«arxiv-2104.11987».trigs_cauchy_exists`,
  `Papers.«arxiv-2104.11987».trigs_cauchy_well_posed`: global existence and well-posedness of the
  (TRIGS) Cauchy problem on any complete real Hilbert space.
- `Papers.«arxiv-2104.11987».isTrigsCauchySol_exp_neg_quadratic`: explicit nontrivial global
  solution witness on any real Hilbert space for a quadratic objective.

## Source correspondence

- Source preprint: H. Attouch and S. C. László, *Convex optimization via inertial algorithms with
  vanishing Tikhonov regularization: fast convergence to the minimum norm solution*,
  `arXiv:2104.11987v1` (Section 2.1).
- `\label{Cauchy-weel-posed}`, `\label{DynSys-1}`, `\label{DynSys-2}`:
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol`, `Papers.«arxiv-2104.11987».trigsEnergy`,
  `Papers.«arxiv-2104.11987».hasDerivWithinAt_trigsEnergy`,
  `Papers.«arxiv-2104.11987».trigs_energy_antitoneOn_Icc`,
  `Papers.«arxiv-2104.11987».trigs_energy_antitoneOn_Ici`,
  `Papers.«arxiv-2104.11987».trigs_cauchy_uniqueOn`,
  `Papers.«arxiv-2104.11987».trigs_cauchy_exists`,
  `Papers.«arxiv-2104.11987».trigs_cauchy_well_posed`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11987

open Metric Set
open scoped NNReal Topology RealInnerProductSpace

private lemma Icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma continuous_of_lipschitzOnWith_bounded {H : Type*} [NormedAddCommGroup H]
    {g : H → H} (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s) :
    Continuous g := by
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  obtain ⟨L, hL⟩ := hg_lip (ball u 1) isBounded_ball
  exact (hL.continuousOn u (mem_ball_self zero_lt_one)).continuousAt (ball_mem_nhds u zero_lt_one)

/-! ## Classical Global Solutions of the (TRIGS) Cauchy Problem -/

section TrigsCauchySolDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A classical global solution `(x, v)` on `[t₀, +∞)` of the first-order Hamiltonian formulation
of the (TRIGS) Cauchy problem with initial data `(x₀, v₀)`. -/
def IsTrigsCauchySol (g : H → H) (δ : ℝ) (ε : ℝ → ℝ) (t₀ : ℝ) (x₀ v₀ : H)
    (x v : ℝ → H) : Prop :=
  ContinuousOn v (Set.Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
    ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt x (v t) (Set.Ici t₀) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Set.Ici t₀) t

/-- Defining equality for `Papers.«arxiv-2104.11987».IsTrigsCauchySol`. -/
theorem isTrigsCauchySol_def (g : H → H) (δ : ℝ) (ε : ℝ → ℝ) (t₀ : ℝ) (x₀ v₀ : H)
    (x v : ℝ → H) :
    IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v =
      (ContinuousOn v (Set.Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
        ∀ t ∈ Set.Ici t₀,
          HasDerivWithinAt x (v t) (Set.Ici t₀) t ∧
          HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t)
            (Set.Ici t₀) t) :=
  (rfl)

/-- Characterization of `Papers.«arxiv-2104.11987».IsTrigsCauchySol` by continuity of velocity,
initial conditions, and the first-order (TRIGS) differential equations on `Set.Ici t₀`. -/
@[simp, grind =]
theorem isTrigsCauchySol_iff {g : H → H} {δ : ℝ} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ v₀ : H}
    {x v : ℝ → H} :
    IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v ↔
      ContinuousOn v (Set.Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
        ∀ t ∈ Set.Ici t₀,
          HasDerivWithinAt x (v t) (Set.Ici t₀) t ∧
          HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t)
            (Set.Ici t₀) t :=
  Iff.rfl

variable {g : H → H} {δ : ℝ} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x v : ℝ → H}

/-- The velocity trajectory of a global (TRIGS) solution is continuous on `Set.Ici t₀`. -/
theorem IsTrigsCauchySol.continuousOn_vel (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v) :
    ContinuousOn v (Set.Ici t₀) :=
  (isTrigsCauchySol_iff.mp h).1

/-- The position trajectory of a global (TRIGS) solution is continuous on `Set.Ici t₀`. -/
theorem IsTrigsCauchySol.continuousOn_pos (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v) :
    ContinuousOn x (Set.Ici t₀) :=
  fun t ht ↦ ((isTrigsCauchySol_iff.mp h).2.2.2 t ht).1.continuousWithinAt

/-- A global (TRIGS) solution satisfies the initial position condition `x t₀ = x₀`. -/
theorem IsTrigsCauchySol.apply_initial_pos (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v) :
    x t₀ = x₀ :=
  (isTrigsCauchySol_iff.mp h).2.1

/-- A global (TRIGS) solution satisfies the initial velocity condition `v t₀ = v₀`. -/
theorem IsTrigsCauchySol.apply_initial_vel (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v) :
    v t₀ = v₀ :=
  (isTrigsCauchySol_iff.mp h).2.2.1

/-- At every `t ∈ Set.Ici t₀`, the position trajectory has derivative `v t` within `Set.Ici t₀`. -/
theorem IsTrigsCauchySol.hasDerivWithinAt_pos (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt x (v t) (Set.Ici t₀) t :=
  ((isTrigsCauchySol_iff.mp h).2.2.2 t ht).1

/-- At every `t ∈ Set.Ici t₀`, the velocity trajectory has the (TRIGS) acceleration as its
derivative within `Set.Ici t₀`. -/
theorem IsTrigsCauchySol.hasDerivWithinAt_vel (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Set.Ici t₀) t :=
  ((isTrigsCauchySol_iff.mp h).2.2.2 t ht).2

/-- At every strictly later time `t₀ < t`, the position trajectory has two-sided derivative
`v t`. -/
theorem IsTrigsCauchySol.hasDerivAt_pos (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (v t) t :=
  (h.hasDerivWithinAt_pos ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At every strictly later time `t₀ < t`, the velocity trajectory has the two-sided (TRIGS)
acceleration derivative. -/
theorem IsTrigsCauchySol.hasDerivAt_vel (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) t :=
  (h.hasDerivWithinAt_vel ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- The velocity trajectory equals `derivWithin x (Set.Ici t₀)` at every `t ∈ Set.Ici t₀`. -/
theorem IsTrigsCauchySol.derivWithin_eq (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    derivWithin x (Set.Ici t₀) t = v t :=
  (h.hasDerivWithinAt_pos ht).derivWithin ((uniqueDiffOn_Ici t₀) t ht)

/-- At every strictly later time `t₀ < t`, the velocity trajectory equals `deriv x t`. -/
theorem IsTrigsCauchySol.deriv_eq (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    {t : ℝ} (ht : t₀ < t) :
    deriv x t = v t :=
  (h.hasDerivAt_pos ht).deriv

/-- When `g` is Lipschitz on bounded sets and `ε` is continuous on `Set.Ici t₀`, the acceleration
along a global (TRIGS) solution is continuous on `Set.Ici t₀`, certifying classical `C²`
regularity. -/
theorem IsTrigsCauchySol.continuousOn_accel (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (hε_cont : ContinuousOn ε (Set.Ici t₀)) :
    ContinuousOn (fun t ↦ -(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Set.Ici t₀) := by
  have hg_cont : Continuous g := continuous_of_lipschitzOnWith_bounded hg_lip
  have h1 : ContinuousOn (fun t ↦ -(δ * Real.sqrt (ε t)) • v t) (Set.Ici t₀) :=
    ((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hε_cont)).neg).smul
      h.continuousOn_vel
  have h2 : ContinuousOn (fun t ↦ g (x t)) (Set.Ici t₀) :=
    hg_cont.comp_continuousOn h.continuousOn_pos
  have h3 : ContinuousOn (fun t ↦ ε t • x t) (Set.Ici t₀) :=
    hε_cont.smul h.continuousOn_pos
  exact (h1.sub h2).sub h3

end TrigsCauchySolDefs

/-! ## Mechanical Energy, Dissipation Identity, and Uniform Speed Bound -/

section TrigsEnergyDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The mechanical energy functional
`W(t) = (1 / 2) * ‖v t‖ ^ 2 + f (x t) + (1 / 2) * ε t * ‖x t‖ ^ 2`
associated with a trajectory `(x, v)` of the (TRIGS) dynamical system. -/
noncomputable def trigsEnergy (f : H → ℝ) (ε : ℝ → ℝ) (x v : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖v t‖ ^ 2 + f (x t) + (1 / 2 : ℝ) * ε t * ‖x t‖ ^ 2

/-- Defining equality for `Papers.«arxiv-2104.11987».trigsEnergy`. -/
theorem trigsEnergy_def (f : H → ℝ) (ε : ℝ → ℝ) (x v : ℝ → H) :
    trigsEnergy f ε x v =
      fun t ↦ (1 / 2 : ℝ) * ‖v t‖ ^ 2 + f (x t) + (1 / 2 : ℝ) * ε t * ‖x t‖ ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2104.11987».trigsEnergy`. -/
@[simp, grind =]
theorem trigsEnergy_apply (f : H → ℝ) (ε : ℝ → ℝ) (x v : ℝ → H) (t : ℝ) :
    trigsEnergy f ε x v t =
      (1 / 2 : ℝ) * ‖v t‖ ^ 2 + f (x t) + (1 / 2 : ℝ) * ε t * ‖x t‖ ^ 2 :=
  (rfl)

end TrigsEnergyDef

section TrigsEnergyMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Energy dissipation identity for (TRIGS)**: along a curve `(x, v)` satisfying the first-order
(TRIGS) differential equations within `s` at `t`, the mechanical energy `trigsEnergy f ε x v` has
derivative `-(δ * Real.sqrt (ε t)) * ‖v t‖ ^ 2 + (1 / 2) * ε' * ‖x t‖ ^ 2` within `s` at `t`. -/
theorem hasDerivWithinAt_trigsEnergy {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {x v : ℝ → H} {s : Set ℝ} {t ε' : ℝ}
    (hf : HasGradientAt f (g (x t)) (x t))
    (hx : HasDerivWithinAt x (v t) s t)
    (hv : HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) s t)
    (hε : HasDerivWithinAt ε ε' s t) :
    HasDerivWithinAt (trigsEnergy f ε x v)
      (-(δ * Real.sqrt (ε t)) * ‖v t‖ ^ 2 + (1 / 2 : ℝ) * ε' * ‖x t‖ ^ 2) s t := by
  have h1 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖v τ‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪v t, -(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t⟫)) s t :=
    hv.norm_sq.const_mul (1 / 2 : ℝ)
  have h2 : HasDerivWithinAt (fun τ ↦ f (x τ)) ⟪g (x t), v t⟫ s t := by
    have hc := hf.hasFDerivAt.comp_hasDerivWithinAt t hx
    rw [InnerProductSpace.toDual_apply_apply] at hc
    exact hc
  have h3 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ε τ * ‖x τ‖ ^ 2)
      ((1 / 2 : ℝ) * ε' * ‖x t‖ ^ 2 + (1 / 2 : ℝ) * ε t * (2 * ⟪x t, v t⟫)) s t :=
    (hε.const_mul (1 / 2 : ℝ)).mul hx.norm_sq
  have hsum : HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * ‖v τ‖ ^ 2 + f (x τ) + (1 / 2 : ℝ) * ε τ * ‖x τ‖ ^ 2)
      (((1 / 2 : ℝ) * (2 * ⟪v t, -(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t⟫) +
        ⟪g (x t), v t⟫) +
        ((1 / 2 : ℝ) * ε' * ‖x t‖ ^ 2 + (1 / 2 : ℝ) * ε t * (2 * ⟪x t, v t⟫))) s t :=
    (h1.add h2).add h3
  rw [trigsEnergy_def]
  refine hsum.congr_deriv ?_
  have hexp :
      ⟪v t, -(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t⟫ =
        -(δ * Real.sqrt (ε t)) * ‖v t‖ ^ 2 - ⟪v t, g (x t)⟫ - ε t * ⟪v t, x t⟫ := by
    simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hexp, real_inner_comm (g (x t)) (v t), real_inner_comm (x t) (v t)]
  ring

/-- **Energy monotonicity on `[t₀, T]`**: if `0 ≤ δ`, `g` is the gradient of `f`, and `ε` is
nonincreasing and differentiable on `[t₀, T]`, then `trigsEnergy f ε x v` is antitone on
`[t₀, T]` along any classical (TRIGS) solution `(x, v)` on `[t₀, T]`. -/
theorem trigs_energy_antitoneOn_Icc {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ T : ℝ} {x v : ℝ → H}
    (hδ : 0 ≤ δ) (hf : ∀ u, HasGradientAt f (g u) u)
    (hε_anti : AntitoneOn ε (Set.Icc t₀ T))
    (hε_diff : DifferentiableOn ℝ ε (Set.Icc t₀ T))
    (hv_cont : ContinuousOn v (Set.Icc t₀ T))
    (hderiv : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt x (v t) (Set.Icc t₀ T) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Set.Icc t₀ T) t) :
    AntitoneOn (trigsEnergy f ε x v) (Set.Icc t₀ T) := by
  have hx_cont : ContinuousOn x (Set.Icc t₀ T) := fun t ht ↦ (hderiv t ht).1.continuousWithinAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun u ↦ (hf u).continuousAt
  have hW_cont : ContinuousOn (trigsEnergy f ε x v) (Set.Icc t₀ T) := by
    rw [trigsEnergy_def]
    exact ((continuousOn_const.mul (hv_cont.norm.pow 2)).add
      (hf_cont.comp_continuousOn hx_cont)).add
      ((continuousOn_const.mul hε_diff.continuousOn).mul (hx_cont.norm.pow 2))
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ T) hW_cont
    (f' := fun t ↦ -(δ * Real.sqrt (ε t)) * ‖v t‖ ^ 2 +
      (1 / 2 : ℝ) * derivWithin ε (Set.Icc t₀ T) t * ‖x t‖ ^ 2) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have ht_Icc : t ∈ Set.Icc t₀ T := Ioo_subset_Icc_self ht
    rw [interior_Icc]
    exact hasDerivWithinAt_trigsEnergy (hf (x t))
      ((hderiv t ht_Icc).1.mono Ioo_subset_Icc_self)
      ((hderiv t ht_Icc).2.mono Ioo_subset_Icc_self)
      ((hε_diff t ht_Icc).hasDerivWithinAt.mono Ioo_subset_Icc_self)
  · intro t _
    have h1 : 0 ≤ δ * Real.sqrt (ε t) * ‖v t‖ ^ 2 :=
      mul_nonneg (mul_nonneg hδ (Real.sqrt_nonneg _)) (sq_nonneg _)
    have h2 : (1 / 2 : ℝ) * derivWithin ε (Set.Icc t₀ T) t * ‖x t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hε_anti.derivWithin_nonpos) (sq_nonneg _)
    linarith

/-- **Global energy monotonicity on `[t₀, +∞)`**: if `0 ≤ δ`, `g` is the gradient of `f`, and `ε`
is nonincreasing and differentiable on `[t₀, +∞)`, then `trigsEnergy f ε x v` is antitone on
`[t₀, +∞)` along any global (TRIGS) solution `(x, v)`. -/
theorem trigs_energy_antitoneOn_Ici {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ : ℝ} {x₀ v₀ : H} {x v : ℝ → H}
    (hδ : 0 ≤ δ) (hf : ∀ u, HasGradientAt f (g u) u)
    (hε_anti : AntitoneOn ε (Set.Ici t₀))
    (hε_diff : DifferentiableOn ℝ ε (Set.Ici t₀))
    (hsol : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v) :
    AntitoneOn (trigsEnergy f ε x v) (Set.Ici t₀) := by
  intro s hs t ht hst
  have hIcc := trigs_energy_antitoneOn_Icc (T := t) hδ hf
    (hε_anti.mono Icc_subset_Ici_self) (hε_diff.mono Icc_subset_Ici_self)
    (hsol.continuousOn_vel.mono Icc_subset_Ici_self)
    (fun τ hτ ↦ ⟨(hsol.hasDerivWithinAt_pos hτ.1).mono Icc_subset_Ici_self,
      (hsol.hasDerivWithinAt_vel hτ.1).mono Icc_subset_Ici_self⟩)
  exact hIcc ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst

/-- **Uniform speed bound on `[t₀, T]`**: if `f` attains a global minimum at `xStar` and `ε ≥ 0` on
`[t₀, T]`, then along any classical (TRIGS) solution `(x, v)` on `[t₀, T]` the velocity norm
satisfies `‖v t‖ ≤ Real.sqrt (2 * (trigsEnergy f ε x v t₀ - f xStar))`. -/
theorem trigs_velocity_norm_le_Icc {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ T : ℝ} {x v : ℝ → H} {xStar : H}
    (hδ : 0 ≤ δ) (hf : ∀ u, HasGradientAt f (g u) u)
    (hmin : IsMinOn f Set.univ xStar)
    (hε_anti : AntitoneOn ε (Set.Icc t₀ T))
    (hε_nonneg : ∀ t ∈ Set.Icc t₀ T, 0 ≤ ε t)
    (hε_diff : DifferentiableOn ℝ ε (Set.Icc t₀ T))
    (hv_cont : ContinuousOn v (Set.Icc t₀ T))
    (hderiv : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt x (v t) (Set.Icc t₀ T) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Set.Icc t₀ T) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ‖v t‖ ≤ Real.sqrt (2 * (trigsEnergy f ε x v t₀ - f xStar)) := by
  have hanti := trigs_energy_antitoneOn_Icc hδ hf hε_anti hε_diff hv_cont hderiv
  have ht₀_mem : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hW_le : trigsEnergy f ε x v t ≤ trigsEnergy f ε x v t₀ := hanti ht₀_mem ht ht.1
  have hf_le : f xStar ≤ f (x t) := hmin (mem_univ (x t))
  have htikh_nn : 0 ≤ (1 / 2 : ℝ) * ε t * ‖x t‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (hε_nonneg t ht)) (sq_nonneg _)
  have hsq : ‖v t‖ ^ 2 ≤ 2 * (trigsEnergy f ε x v t₀ - f xStar) := by
    rw [trigsEnergy_apply] at hW_le
    linarith
  exact (Real.sqrt_sq (norm_nonneg (v t))).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- **Uniform global speed bound on `[t₀, +∞)`**: if `f` attains a global minimum at `xStar` and
`ε ≥ 0` on `[t₀, +∞)`, then along any global (TRIGS) solution `(x, v)` the velocity norm satisfies
`‖v t‖ ≤ Real.sqrt (2 * (trigsEnergy f ε x v t₀ - f xStar))` for every `t ∈ Set.Ici t₀`. -/
theorem trigs_velocity_norm_le_Ici {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ : ℝ} {x₀ v₀ : H} {x v : ℝ → H} {xStar : H}
    (hδ : 0 ≤ δ) (hf : ∀ u, HasGradientAt f (g u) u)
    (hmin : IsMinOn f Set.univ xStar)
    (hε_anti : AntitoneOn ε (Set.Ici t₀))
    (hε_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ ε t)
    (hε_diff : DifferentiableOn ℝ ε (Set.Ici t₀))
    (hsol : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖v t‖ ≤ Real.sqrt (2 * (trigsEnergy f ε x v t₀ - f xStar)) :=
  trigs_velocity_norm_le_Icc (T := t) hδ hf hmin
    (hε_anti.mono Icc_subset_Ici_self) (fun s hs ↦ hε_nonneg s hs.1)
    (hε_diff.mono Icc_subset_Ici_self) (hsol.continuousOn_vel.mono Icc_subset_Ici_self)
    (fun _ hs ↦ ⟨(hsol.hasDerivWithinAt_pos hs.1).mono Icc_subset_Ici_self,
      (hsol.hasDerivWithinAt_vel hs.1).mono Icc_subset_Ici_self⟩)
    ⟨ht, le_rfl⟩

end TrigsEnergyMonotonicity

/-! ## Local and Global Uniqueness for the (TRIGS) Cauchy Problem -/

section TrigsUniqueness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma trigs_vf_dist_le {g : H → H} {a b L : ℝ} {S : Set H}
    (hL_nn : 0 ≤ L) (hL : ∀ u ∈ S, ∀ w ∈ S, ‖g u - g w‖ ≤ L * ‖u - w‖)
    {p q : H × H} (hp : p.1 ∈ S) (hq : q.1 ∈ S) :
    dist (p.2, -a • p.2 - g p.1 - b • p.1) (q.2, -a • q.2 - g q.1 - b • q.1) ≤
      max 1 (|a| + L + |b|) * dist p q := by
  have h1 : dist p.2 q.2 ≤ max 1 (|a| + L + |b|) * dist p q := by
    have hle : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    exact hle.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
  have h2 : dist (-a • p.2 - g p.1 - b • p.1) (-a • q.2 - g q.1 - b • q.1) ≤
      max 1 (|a| + L + |b|) * dist p q := by
    rw [dist_eq_norm]
    have hrew : (-a • p.2 - g p.1 - b • p.1) - (-a • q.2 - g q.1 - b • q.1) =
        (-a • (p.2 - q.2)) - (g p.1 - g q.1) - b • (p.1 - q.1) := by
      simp only [smul_sub]; abel
    rw [hrew]
    have hp1 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
    have hp2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
    have htri : ‖(-a • (p.2 - q.2)) - (g p.1 - g q.1) - b • (p.1 - q.1)‖ ≤
        |a| * ‖p.2 - q.2‖ + ‖g p.1 - g q.1‖ + |b| * ‖p.1 - q.1‖ := by
      calc ‖(-a • (p.2 - q.2)) - (g p.1 - g q.1) - b • (p.1 - q.1)‖
        _ ≤ ‖(-a • (p.2 - q.2)) - (g p.1 - g q.1)‖ + ‖b • (p.1 - q.1)‖ := norm_sub_le _ _
        _ ≤ ‖-a • (p.2 - q.2)‖ + ‖g p.1 - g q.1‖ + ‖b • (p.1 - q.1)‖ := by
            linarith [norm_sub_le (-a • (p.2 - q.2)) (g p.1 - g q.1)]
        _ = |a| * ‖p.2 - q.2‖ + ‖g p.1 - g q.1‖ + |b| * ‖p.1 - q.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    have hterm1 : |a| * ‖p.2 - q.2‖ ≤ |a| * dist p q :=
      mul_le_mul_of_nonneg_left hp2 (abs_nonneg a)
    have hterm2 : ‖g p.1 - g q.1‖ ≤ L * dist p q :=
      (hL p.1 hp q.1 hq).trans (mul_le_mul_of_nonneg_left hp1 hL_nn)
    have hterm3 : |b| * ‖p.1 - q.1‖ ≤ |b| * dist p q :=
      mul_le_mul_of_nonneg_left hp1 (abs_nonneg b)
    have hsum : |a| * ‖p.2 - q.2‖ + ‖g p.1 - g q.1‖ + |b| * ‖p.1 - q.1‖ ≤
        (|a| + L + |b|) * dist p q := by
      linarith
    exact (htri.trans hsum).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  rw [Prod.dist_eq]
  exact max_le h1 h2

/-- **Local uniqueness on `[t₀, T]` for the (TRIGS) Cauchy problem**: if `g` is Lipschitz on
bounded sets and `ε` is continuous on `[t₀, T]`, then any two classical solutions on `[t₀, T]`
sharing the same initial data `(x₀, v₀)` coincide on `[t₀, T]`. -/
theorem trigs_cauchy_uniqueOn_Icc {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ T : ℝ} {x₀ v₀ : H} {x₁ v₁ x₂ v₂ : ℝ → H}
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (hε_cont : ContinuousOn ε (Set.Icc t₀ T))
    (hv₁_cont : ContinuousOn v₁ (Set.Icc t₀ T))
    (hx₁_init : x₁ t₀ = x₀) (hv₁_init : v₁ t₀ = v₀)
    (hderiv₁ : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt x₁ (v₁ t) (Set.Icc t₀ T) t ∧
      HasDerivWithinAt v₁ (-(δ * Real.sqrt (ε t)) • v₁ t - g (x₁ t) - ε t • x₁ t)
        (Set.Icc t₀ T) t)
    (hv₂_cont : ContinuousOn v₂ (Set.Icc t₀ T))
    (hx₂_init : x₂ t₀ = x₀) (hv₂_init : v₂ t₀ = v₀)
    (hderiv₂ : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt x₂ (v₂ t) (Set.Icc t₀ T) t ∧
      HasDerivWithinAt v₂ (-(δ * Real.sqrt (ε t)) • v₂ t - g (x₂ t) - ε t • x₂ t)
        (Set.Icc t₀ T) t) :
    Set.EqOn x₁ x₂ (Set.Icc t₀ T) ∧ Set.EqOn v₁ v₂ (Set.Icc t₀ T) := by
  have hx₁_cont : ContinuousOn x₁ (Set.Icc t₀ T) := fun t ht ↦ (hderiv₁ t ht).1.continuousWithinAt
  have hx₂_cont : ContinuousOn x₂ (Set.Icc t₀ T) := fun t ht ↦ (hderiv₂ t ht).1.continuousWithinAt
  let Sx : Set H := x₁ '' Set.Icc t₀ T ∪ x₂ '' Set.Icc t₀ T
  have hSx_bdd : Bornology.IsBounded Sx :=
    (isCompact_Icc.image_of_continuousOn hx₁_cont).isBounded.union
      (isCompact_Icc.image_of_continuousOn hx₂_cont).isBounded
  obtain ⟨Lg, hLg⟩ := hg_lip Sx hSx_bdd
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hε_cont) :
      ContinuousOn (fun t ↦ δ * Real.sqrt (ε t)) (Set.Icc t₀ T))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hε_cont
  let M₁ : ℝ := max C₁ 0
  let M₂ : ℝ := max C₂ 0
  let K : ℝ≥0 := (max 1 (M₁ + (Lg : ℝ) + M₂)).toNNReal
  let V : ℝ → H × H → H × H :=
    fun t p ↦ (p.2, -(δ * Real.sqrt (ε t)) • p.2 - g p.1 - ε t • p.1)
  have hV_lip : ∀ t ∈ Set.Ico t₀ T, LipschitzOnWith K (V t) (Sx ×ˢ (univ : Set H)) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    have hL_pt : ∀ u ∈ Sx, ∀ w ∈ Sx, ‖g u - g w‖ ≤ (Lg : ℝ) * ‖u - w‖ := fun u hu w hw ↦ by
      simpa only [dist_eq_norm] using hLg.dist_le_mul u hu w hw
    have hstep := trigs_vf_dist_le Lg.coe_nonneg hL_pt hp.1 hq.1
      (a := δ * Real.sqrt (ε t)) (b := ε t)
    have ht_Icc : t ∈ Set.Icc t₀ T := Ico_subset_Icc_self ht
    have ha_abs : |δ * Real.sqrt (ε t)| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ t ht_Icc
    have hb_abs : |ε t| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ t ht_Icc
    have ha_le : |δ * Real.sqrt (ε t)| ≤ M₁ := ha_abs.trans (le_max_left _ _)
    have hb_le : |ε t| ≤ M₂ := hb_abs.trans (le_max_left _ _)
    have hK_ge : max 1 (|δ * Real.sqrt (ε t)| + (Lg : ℝ) + |ε t|) ≤ (K : ℝ) := by
      rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))]
      exact max_le_max_left 1 (by linarith)
    exact hstep.trans (mul_le_mul_of_nonneg_right hK_ge dist_nonneg)
  have hderiv_right : ∀ {x v : ℝ → H},
      (∀ t ∈ Set.Icc t₀ T,
        HasDerivWithinAt x (v t) (Set.Icc t₀ T) t ∧
        HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t)
          (Set.Icc t₀ T) t) →
      ∀ t ∈ Set.Ico t₀ T,
        HasDerivWithinAt (fun τ ↦ (x τ, v τ)) (V t (x t, v t)) (Set.Ici t) t := by
    intro x v hd t ht
    have hmem : Set.Icc t T ∈ 𝓝[Set.Ici t] t := Icc_mem_nhdsWithin_Ici ht.2
    have hsub : Set.Icc t T ⊆ Set.Icc t₀ T := Icc_subset_Icc_left ht.1
    have hx' : HasDerivWithinAt x (v t) (Set.Ici t) t :=
      ((hd t (Ico_subset_Icc_self ht)).1.mono hsub).mono_of_mem_nhdsWithin hmem
    have hv' : HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t)
        (Set.Ici t) t :=
      ((hd t (Ico_subset_Icc_self ht)).2.mono hsub).mono_of_mem_nhdsWithin hmem
    exact hx'.prodMk hv'
  have hdist : ∀ t ∈ Set.Icc t₀ T, dist (x₁ t, v₁ t) (x₂ t, v₂ t) ≤ 0 * Real.exp (K * (t - t₀)) :=
    dist_le_of_trajectories_ODE_of_mem hV_lip (hx₁_cont.prodMk hv₁_cont)
      (hderiv_right hderiv₁) (fun t ht ↦ ⟨Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩, trivial⟩)
      (hx₂_cont.prodMk hv₂_cont) (hderiv_right hderiv₂)
      (fun t ht ↦ ⟨Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩, trivial⟩)
      (by rw [hx₁_init, hv₁_init, hx₂_init, hv₂_init, dist_self])
  have heq : ∀ t ∈ Set.Icc t₀ T, (x₁ t, v₁ t) = (x₂ t, v₂ t) := fun t ht ↦ by
    have h := hdist t ht
    rw [zero_mul] at h
    exact dist_le_zero.mp h
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq t ht), fun t ht ↦ congrArg Prod.snd (heq t ht)⟩

/-- **Global uniqueness on `[t₀, +∞)` for the (TRIGS) Cauchy problem**: if `g` is Lipschitz on
bounded sets and `ε` is continuous on `[t₀, +∞)`, then any two global (TRIGS) solutions sharing
the same initial data `(x₀, v₀)` coincide on `[t₀, +∞)`. -/
theorem trigs_cauchy_uniqueOn {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ : ℝ} {x₀ v₀ : H} {x₁ v₁ x₂ v₂ : ℝ → H}
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (hε_cont : ContinuousOn ε (Set.Ici t₀))
    (hsol₁ : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x₁ v₁)
    (hsol₂ : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x₂ v₂) :
    Set.EqOn x₁ x₂ (Set.Ici t₀) ∧ Set.EqOn v₁ v₂ (Set.Ici t₀) := by
  have hIcc : ∀ T : ℝ, Set.EqOn x₁ x₂ (Set.Icc t₀ T) ∧ Set.EqOn v₁ v₂ (Set.Icc t₀ T) := fun T ↦
    trigs_cauchy_uniqueOn_Icc hg_lip (hε_cont.mono Icc_subset_Ici_self)
      (hsol₁.continuousOn_vel.mono Icc_subset_Ici_self)
      hsol₁.apply_initial_pos hsol₁.apply_initial_vel
      (fun t ht ↦ ⟨(hsol₁.hasDerivWithinAt_pos ht.1).mono Icc_subset_Ici_self,
        (hsol₁.hasDerivWithinAt_vel ht.1).mono Icc_subset_Ici_self⟩)
      (hsol₂.continuousOn_vel.mono Icc_subset_Ici_self)
      hsol₂.apply_initial_pos hsol₂.apply_initial_vel
      (fun t ht ↦ ⟨(hsol₂.hasDerivWithinAt_pos ht.1).mono Icc_subset_Ici_self,
        (hsol₂.hasDerivWithinAt_vel ht.1).mono Icc_subset_Ici_self⟩)
  exact ⟨fun t ht ↦ (hIcc t).1 ⟨ht, le_rfl⟩, fun t ht ↦ (hIcc t).2 ⟨ht, le_rfl⟩⟩

end TrigsUniqueness

/-! ## Global Existence and Well-Posedness for the (TRIGS) Cauchy Problem -/

section TrigsExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem trigs_truncated_sol_on_Icc {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ Rx Rv : ℝ} (N : ℕ) (hRx : 0 ≤ Rx) (hRv : 0 ≤ Rv) {L : ℝ≥0}
    (hLg : LipschitzOnWith L g (Metric.closedBall (0 : H) Rx))
    (hε_cont : ContinuousOn ε (Set.Icc t₀ (t₀ + (N : ℝ)))) (x₀ v₀ : H) :
    ∃ x v : ℝ → H,
      ContinuousOn v (Set.Icc t₀ (t₀ + (N : ℝ))) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ)),
        HasDerivWithinAt x (TauCeti.radialRetraction Rv (v t))
          (Set.Icc t₀ (t₀ + (N : ℝ))) t ∧
        HasDerivWithinAt v
          (-(δ * Real.sqrt (ε t)) • TauCeti.radialRetraction Rv (v t) -
            g (TauCeti.radialRetraction Rx (x t)) -
            ε t • TauCeti.radialRetraction Rx (x t))
          (Set.Icc t₀ (t₀ + (N : ℝ))) t := by
  let πx : H → H := TauCeti.radialRetraction Rx
  let πv : H → H := TauCeti.radialRetraction Rv
  have hπx_lip : LipschitzWith 2 πx := TauCeti.lipschitzWith_radialRetraction hRx
  have hπv_lip : LipschitzWith 2 πv := TauCeti.lipschitzWith_radialRetraction hRv
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hε_cont) :
      ContinuousOn (fun t ↦ δ * Real.sqrt (ε t)) (Set.Icc t₀ (t₀ + (N : ℝ))))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hε_cont
  let M₁ : ℝ := max C₁ 0
  let M₂ : ℝ := max C₂ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  let K : ℝ≥0 := (2 * max 1 (M₁ + (L : ℝ) + M₂)).toNNReal
  let B : ℝ := max Rv (M₁ * Rv + ((L : ℝ) * Rx + ‖g 0‖) + M₂ * Rx)
  have hB_nn : 0 ≤ B := le_trans hRv (le_max_left _ _)
  let Lb : ℝ≥0 := B.toNNReal
  let a : ℝ≥0 := Lb * (N : ℝ≥0)
  let F : ℝ → H × H → H × H := fun t p ↦
    (πv p.2, -(δ * Real.sqrt (ε t)) • πv p.2 - g (πx p.1) - ε t • πx p.1)
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + (N : ℝ)) :=
    ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg N)⟩
  have hPL : IsPicardLindelof F ⟨t₀, ht₀_mem⟩ (x₀, v₀) a 0 Lb K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun p _ q _ ↦ ?_
      have ha_abs : |δ * Real.sqrt (ε t)| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ t ht
      have hb_abs : |ε t| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ t ht
      have ha_le : |δ * Real.sqrt (ε t)| ≤ M₁ := ha_abs.trans (le_max_left _ _)
      have hb_le : |ε t| ≤ M₂ := hb_abs.trans (le_max_left _ _)
      have hL_pt : ∀ u ∈ closedBall (0 : H) Rx, ∀ w ∈ closedBall (0 : H) Rx,
          ‖g u - g w‖ ≤ (L : ℝ) * ‖u - w‖ := fun u hu w hw ↦ by
        simpa only [dist_eq_norm] using hLg.dist_le_mul u hu w hw
      have hstep := trigs_vf_dist_le L.coe_nonneg hL_pt
        (TauCeti.radialRetraction_mem_closedBall hRx p.1)
        (TauCeti.radialRetraction_mem_closedBall hRx q.1)
        (a := δ * Real.sqrt (ε t)) (b := ε t) (p := (πx p.1, πv p.2)) (q := (πx q.1, πv q.2))
      have hret_dist : dist (πx p.1, πv p.2) (πx q.1, πv q.2) ≤ 2 * dist p q := by
        rw [Prod.dist_eq, Prod.dist_eq, mul_max_of_nonneg _ _ (by norm_num)]
        exact max_le_max
          (by simpa only [NNReal.coe_ofNat] using hπx_lip.dist_le_mul p.1 q.1)
          (by simpa only [NNReal.coe_ofNat] using hπv_lip.dist_le_mul p.2 q.2)
      have hmax_le : max 1 (|δ * Real.sqrt (ε t)| + (L : ℝ) + |ε t|) ≤
          max 1 (M₁ + (L : ℝ) + M₂) := max_le_max_left 1 (by linarith)
      have hK_eq : (K : ℝ) = 2 * max 1 (M₁ + (L : ℝ) + M₂) :=
        Real.coe_toNNReal _ (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _)))
      have hmax_nn : 0 ≤ max 1 (|δ * Real.sqrt (ε t)| + (L : ℝ) + |ε t|) :=
        le_trans zero_le_one (le_max_left _ _)
      calc dist (F t p) (F t q)
        _ ≤ max 1 (|δ * Real.sqrt (ε t)| + (L : ℝ) + |ε t|) *
              dist (πx p.1, πv p.2) (πx q.1, πv q.2) := hstep
        _ ≤ max 1 (M₁ + (L : ℝ) + M₂) * (2 * dist p q) :=
            mul_le_mul hmax_le hret_dist dist_nonneg (hmax_nn.trans hmax_le)
        _ = (K : ℝ) * dist p q := by rw [hK_eq]; ring
    · intro p _
      have hsqrt : ContinuousOn (fun t ↦ δ * Real.sqrt (ε t)) (Set.Icc t₀ (t₀ + (N : ℝ))) :=
        continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hε_cont)
      exact continuousOn_const.prodMk
        (((hsqrt.neg.smul continuousOn_const).sub continuousOn_const).sub
          (hε_cont.smul continuousOn_const))
    · intro t ht p _
      have ha_abs : |δ * Real.sqrt (ε t)| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ t ht
      have hb_abs : |ε t| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ t ht
      have ha_le : |δ * Real.sqrt (ε t)| ≤ M₁ := ha_abs.trans (le_max_left _ _)
      have hb_le : |ε t| ≤ M₂ := hb_abs.trans (le_max_left _ _)
      have hπv_norm : ‖πv p.2‖ ≤ Rv := by
        rw [TauCeti.norm_radialRetraction hRv]; exact min_le_right _ _
      have hπx_norm : ‖πx p.1‖ ≤ Rx := by
        rw [TauCeti.norm_radialRetraction hRx]; exact min_le_right _ _
      have hgπ_norm : ‖g (πx p.1)‖ ≤ (L : ℝ) * Rx + ‖g 0‖ := by
        have hdist := hLg.dist_le_mul (πx p.1) (TauCeti.radialRetraction_mem_closedBall hRx p.1)
          0 (mem_closedBall_self hRx)
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at hdist
        have htri : ‖g (πx p.1)‖ ≤ ‖g (πx p.1) - g 0‖ + ‖g 0‖ := by
          have := norm_add_le (g (πx p.1) - g 0) (g 0)
          rwa [sub_add_cancel] at this
        have hmul : (L : ℝ) * ‖πx p.1‖ ≤ (L : ℝ) * Rx :=
          mul_le_mul_of_nonneg_left hπx_norm L.coe_nonneg
        linarith
      have hB_eq : (Lb : ℝ) = B := Real.coe_toNNReal B hB_nn
      rw [Prod.norm_def, hB_eq]
      refine max_le (hπv_norm.trans (le_max_left _ _)) ?_
      have htri2 : ‖-(δ * Real.sqrt (ε t)) • πv p.2 - g (πx p.1) - ε t • πx p.1‖ ≤
          |δ * Real.sqrt (ε t)| * ‖πv p.2‖ + ‖g (πx p.1)‖ + |ε t| * ‖πx p.1‖ := by
        calc ‖-(δ * Real.sqrt (ε t)) • πv p.2 - g (πx p.1) - ε t • πx p.1‖
          _ ≤ ‖-(δ * Real.sqrt (ε t)) • πv p.2 - g (πx p.1)‖ + ‖ε t • πx p.1‖ := norm_sub_le _ _
          _ ≤ ‖-(δ * Real.sqrt (ε t)) • πv p.2‖ + ‖g (πx p.1)‖ + ‖ε t • πx p.1‖ := by
              linarith [norm_sub_le (-(δ * Real.sqrt (ε t)) • πv p.2) (g (πx p.1))]
          _ = |δ * Real.sqrt (ε t)| * ‖πv p.2‖ + ‖g (πx p.1)‖ + |ε t| * ‖πx p.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      have h1 : |δ * Real.sqrt (ε t)| * ‖πv p.2‖ ≤ M₁ * Rv :=
        mul_le_mul ha_le hπv_norm (norm_nonneg _) hM₁_nn
      have h3 : |ε t| * ‖πx p.1‖ ≤ M₂ * Rx :=
        mul_le_mul hb_le hπx_norm (norm_nonneg _) hM₂_nn
      exact (htri2.trans (by linarith)).trans (le_max_right _ _)
    · change (Lb : ℝ) * max (t₀ + (N : ℝ) - t₀) (t₀ - t₀) ≤ (a : ℝ) - (0 : ℝ≥0)
      rw [add_sub_cancel_left, sub_self, max_eq_left (Nat.cast_nonneg N), NNReal.coe_zero, sub_zero]
      simp [a]
  obtain ⟨z, hz₀, hzd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let x : ℝ → H := fun t ↦ (z t).1
  let v : ℝ → H := fun t ↦ (z t).2
  have hderiv : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ)),
      HasDerivWithinAt x (πv (v t)) (Set.Icc t₀ (t₀ + (N : ℝ))) t ∧
      HasDerivWithinAt v
        (-(δ * Real.sqrt (ε t)) • πv (v t) - g (πx (x t)) - ε t • πx (x t))
        (Set.Icc t₀ (t₀ + (N : ℝ))) t := fun t ht ↦
    ⟨(ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hzd t ht),
      (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hzd t ht)⟩
  exact ⟨x, v, fun t ht ↦ (hderiv t ht).2.continuousWithinAt,
    congrArg Prod.fst hz₀, congrArg Prod.snd hz₀, hderiv⟩

private theorem trigs_truncated_stays_in_balls {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ : ℝ} {x₀ v₀ xStar : H} {x v : ℝ → H} (N : ℕ)
    (hδ : 0 ≤ δ) (hf : ∀ u, HasGradientAt f (g u) u)
    (hmin : IsMinOn f Set.univ xStar)
    (hε_anti : AntitoneOn ε (Set.Ici t₀))
    (hε_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ ε t)
    (hε_diff : DifferentiableOn ℝ ε (Set.Ici t₀))
    (hv_cont : ContinuousOn v (Set.Icc t₀ (t₀ + (N : ℝ))))
    (hx_init : x t₀ = x₀) (hv_init : v t₀ = v₀)
    (hderiv : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ)),
      HasDerivWithinAt x
        (TauCeti.radialRetraction
          (Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
            (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar)) + 1) (v t))
        (Set.Icc t₀ (t₀ + (N : ℝ))) t ∧
      HasDerivWithinAt v
        (-(δ * Real.sqrt (ε t)) •
          TauCeti.radialRetraction
            (Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
              (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar)) + 1) (v t) -
          g (TauCeti.radialRetraction
            (‖x₀‖ + Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
              (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar)) * (N : ℝ) + 1) (x t)) -
          ε t • TauCeti.radialRetraction
            (‖x₀‖ + Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
              (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar)) * (N : ℝ) + 1) (x t))
        (Set.Icc t₀ (t₀ + (N : ℝ))) t) :
    ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ)),
      ‖x t‖ ≤ ‖x₀‖ + Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
        (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar)) * (N : ℝ) + 1 ∧
      ‖v t‖ ≤ Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
        (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar)) + 1 := by
  set Mv : ℝ := Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
    (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar))
  set Rx : ℝ := ‖x₀‖ + Mv * (N : ℝ) + 1
  set Rv : ℝ := Mv + 1
  have hMv_nn : 0 ≤ Mv := Real.sqrt_nonneg _
  have hv₀_le_Mv : ‖v₀‖ ≤ Mv := by
    have hf_le : f xStar ≤ f x₀ := hmin (mem_univ x₀)
    have htikh_nn : 0 ≤ (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hε_nonneg t₀ self_mem_Ici)) (sq_nonneg _)
    have hsq : ‖v₀‖ ^ 2 ≤ 2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
        (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar) := by linarith
    exact (Real.sqrt_sq (norm_nonneg v₀)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hx₀_lt : ‖x₀‖ < Rx := by
    have hmul : 0 ≤ Mv * (N : ℝ) := mul_nonneg hMv_nn (Nat.cast_nonneg N)
    linarith
  have hv₀_lt : ‖v₀‖ < Rv := by linarith
  let φ : ℝ → ℝ := fun t ↦ max (‖x t‖ - Rx) (‖v t‖ - Rv)
  have hφ_neg : φ t₀ < 0 := by
    change max (‖x t₀‖ - Rx) (‖v t₀‖ - Rv) < 0
    rw [hx_init, hv_init]
    exact max_lt (by linarith) (by linarith)
  have hφ_le_iff : ∀ t : ℝ, φ t ≤ 0 ↔ ‖x t‖ ≤ Rx ∧ ‖v t‖ ≤ Rv := fun t ↦ by
    simp only [φ, max_le_iff, sub_nonpos]
  have hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + (N : ℝ))) :=
    fun t ht ↦ (hderiv t ht).1.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc t₀ (t₀ + (N : ℝ))) :=
    (hx_cont.norm.sub continuousOn_const).sup (hv_cont.norm.sub continuousOn_const)
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + (N : ℝ)) | 0 < φ t}
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht, hgt⟩ := hnot
    refine ⟨t, ht, ?_⟩
    by_contra hle
    push Not at hle
    have hpair := (hφ_le_iff t).mp hle
    exact (not_lt_of_ge hpair.2) (hgt hpair.1)
  have hS_bdd : BddBelow S := ⟨t₀, fun t ht ↦ ht.1.1⟩
  let tStar : ℝ := sInf S
  have ht₀_le : t₀ ≤ tStar := le_csInf hS_ne fun t ht ↦ ht.1.1
  have htStar_le : tStar ≤ t₀ + (N : ℝ) := by
    obtain ⟨t₁, ht₁⟩ := hS_ne
    exact (csInf_le hS_bdd ht₁).trans ht₁.1.2
  have htStar_mem : tStar ∈ Set.Icc t₀ (t₀ + (N : ℝ)) := ⟨ht₀_le, htStar_le⟩
  have hφ_nonneg : 0 ≤ φ tStar := by
    by_contra hlt
    push Not at hlt
    obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.mp (hφ_cont tStar htStar_mem)
      (-φ tStar) (neg_pos.mpr hlt)
    obtain ⟨t₁, ht₁S, ht₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (show tStar < tStar + η by linarith)
    have htStar_le_t₁ : tStar ≤ t₁ := csInf_le hS_bdd ht₁S
    have hdist_t : dist t₁ tStar < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htStar_le_t₁)]
      linarith
    have hdist_φ := hball ht₁S.1 hdist_t
    rw [Real.dist_eq] at hdist_φ
    have hle_abs : φ t₁ - φ tStar ≤ |φ t₁ - φ tStar| := le_abs_self _
    linarith [ht₁S.2]
  have ht₀_lt : t₀ < tStar := by
    rcases ht₀_le.eq_or_lt with heq | hlt
    · exfalso
      rw [← heq] at hφ_nonneg
      linarith
    · exact hlt
  have hφ_nonpos : φ tStar ≤ 0 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.mp (hφ_cont tStar htStar_mem)
      (φ tStar) hgt
    let s : ℝ := max t₀ (tStar - η / 2)
    have hs_ge : t₀ ≤ s := le_max_left _ _
    have hs_lt : s < tStar := max_lt ht₀_lt (by linarith)
    have hs_mem : s ∈ Set.Icc t₀ (t₀ + (N : ℝ)) := ⟨hs_ge, hs_lt.le.trans htStar_le⟩
    have hdist_s : dist s tStar < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_lt.le), neg_sub]
      have : tStar - η / 2 ≤ s := le_max_right _ _
      linarith
    have hdist_φ := hball hs_mem hdist_s
    rw [Real.dist_eq] at hdist_φ
    have hle_abs : φ tStar - φ s ≤ |φ s - φ tStar| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hsS : s ∈ S := ⟨hs_mem, by linarith⟩
    exact (not_le_of_gt hs_lt) (csInf_le hS_bdd hsS)
  have hle_on_Icc : ∀ t ∈ Set.Icc t₀ tStar, ‖x t‖ ≤ Rx ∧ ‖v t‖ ≤ Rv := by
    intro t ht
    rw [← hφ_le_iff]
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact hφ_nonpos
    · by_contra hgt
      push Not at hgt
      have htS : t ∈ S := ⟨⟨ht.1, hlt.le.trans htStar_le⟩, hgt⟩
      exact (not_le_of_gt hlt) (csInf_le hS_bdd htS)
  have hsub : Set.Icc t₀ tStar ⊆ Set.Icc t₀ (t₀ + (N : ℝ)) := Icc_subset_Icc_right htStar_le
  have htrue_deriv : ∀ t ∈ Set.Icc t₀ tStar,
      HasDerivWithinAt x (v t) (Set.Icc t₀ tStar) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t)
        (Set.Icc t₀ tStar) t := by
    intro t ht
    have hbx := TauCeti.radialRetraction_of_norm_le (hle_on_Icc t ht).1
    have hbv := TauCeti.radialRetraction_of_norm_le (hle_on_Icc t ht).2
    refine ⟨?_, ?_⟩
    · simpa only [hbv] using (hderiv t (hsub ht)).1.mono hsub
    · simpa only [hbx, hbv] using (hderiv t (hsub ht)).2.mono hsub
  have hvel_bound : ∀ t ∈ Set.Icc t₀ tStar, ‖v t‖ ≤ Mv := fun t ht ↦ by
    have hbound := trigs_velocity_norm_le_Icc hδ hf hmin
      (hε_anti.mono Icc_subset_Ici_self) (fun s hs ↦ hε_nonneg s hs.1)
      (hε_diff.mono Icc_subset_Ici_self) (hv_cont.mono hsub)
      htrue_deriv ht
    simpa only [trigsEnergy_apply, hx_init, hv_init, Mv] using hbound
  have hmvt : ‖x tStar - x t₀‖ ≤ Mv * ‖tStar - t₀‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (htrue_deriv t ht).1) hvel_bound (convex_Icc t₀ tStar)
      ⟨le_rfl, ht₀_le⟩ ⟨ht₀_le, le_rfl⟩
  have hnorm_sub : ‖tStar - t₀‖ = tStar - t₀ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀_le)]
  rw [hnorm_sub, hx_init] at hmvt
  have htri : ‖x tStar‖ ≤ ‖x tStar - x₀‖ + ‖x₀‖ := by
    have h := norm_add_le (x tStar - x₀) x₀
    rwa [sub_add_cancel] at h
  have hmul_le : Mv * (tStar - t₀) ≤ Mv * (N : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hMv_nn
  have hxStar_lt : ‖x tStar‖ < Rx := by linarith
  have hvStar_lt : ‖v tStar‖ < Rv :=
    (hvel_bound tStar ⟨ht₀_le, le_rfl⟩).trans_lt (by linarith)
  have hφStar_neg : φ tStar < 0 := max_lt (by linarith) (by linarith)
  linarith

/-- **Global existence for the (TRIGS) Cauchy problem** on a complete real Hilbert space `H`:
assuming `0 ≤ δ`, `g` is the gradient of `f` and Lipschitz on bounded sets, `f` attains a global
minimum, and `ε` is nonnegative, nonincreasing, and differentiable on `[t₀, +∞)`, there exists a
classical global solution `(x, v)` on `[t₀, +∞)` for any initial data `(x₀, v₀)`. -/
theorem trigs_cauchy_exists {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ u, HasGradientAt f (g u) u)
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (hmin : ∃ xStar : H, IsMinOn f Set.univ xStar)
    (hε_anti : AntitoneOn ε (Set.Ici t₀))
    (hε_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ ε t)
    (hε_diff : DifferentiableOn ℝ ε (Set.Ici t₀)) (x₀ v₀ : H) :
    ∃ x v : ℝ → H, IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v := by
  classical
  obtain ⟨xStar, hxStar⟩ := hmin
  let Mv : ℝ := Real.sqrt (2 * ((1 / 2 : ℝ) * ‖v₀‖ ^ 2 + f x₀ +
    (1 / 2 : ℝ) * ε t₀ * ‖x₀‖ ^ 2 - f xStar))
  let Rx : ℕ → ℝ := fun N ↦ ‖x₀‖ + Mv * (N : ℝ) + 1
  let Rv : ℝ := Mv + 1
  have hRx_nn : ∀ N : ℕ, 0 ≤ Rx N := fun N ↦ by
    have : 0 ≤ Mv * (N : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg N)
    linarith [norm_nonneg x₀]
  have hRv_nn : 0 ≤ Rv := by
    have : 0 ≤ Mv := Real.sqrt_nonneg _
    linarith
  have hex_nat : ∀ N : ℕ, ∃ x v : ℝ → H,
      ContinuousOn v (Set.Icc t₀ (t₀ + (N : ℝ))) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ)),
        HasDerivWithinAt x (v t) (Set.Icc t₀ (t₀ + (N : ℝ))) t ∧
        HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t)
          (Set.Icc t₀ (t₀ + (N : ℝ))) t := by
    intro N
    obtain ⟨LN, hLN⟩ := hg_lip (Metric.closedBall (0 : H) (Rx N)) Metric.isBounded_closedBall
    obtain ⟨xN, vN, hvN_cont, hxN_init, hvN_init, hN_trunc⟩ :=
      trigs_truncated_sol_on_Icc (δ := δ) (ε := ε) N (hRx_nn N) hRv_nn hLN
        (hε_diff.continuousOn.mono Icc_subset_Ici_self) x₀ v₀
    have htrap := trigs_truncated_stays_in_balls N hδ hf hxStar hε_anti hε_nonneg hε_diff
      hvN_cont hxN_init hvN_init hN_trunc
    refine ⟨xN, vN, hvN_cont, hxN_init, hvN_init, fun t ht ↦ ?_⟩
    have hbx : TauCeti.radialRetraction (Rx N) (xN t) = xN t :=
      TauCeti.radialRetraction_of_norm_le (htrap t ht).1
    have hbv : TauCeti.radialRetraction Rv (vN t) = vN t :=
      TauCeti.radialRetraction_of_norm_le (htrap t ht).2
    refine ⟨?_, ?_⟩
    · simpa only [hbv] using (hN_trunc t ht).1
    · simpa only [hbx, hbv] using (hN_trunc t ht).2
  choose xN vN hvN_cont hxN_init hvN_init hN_deriv using hex_nat
  have hagree : ∀ {M N : ℕ}, M ≤ N →
      Set.EqOn (xN M) (xN N) (Set.Icc t₀ (t₀ + (M : ℝ))) ∧
      Set.EqOn (vN M) (vN N) (Set.Icc t₀ (t₀ + (M : ℝ))) := by
    intro M N hMN
    have hsub : Set.Icc t₀ (t₀ + (M : ℝ)) ⊆ Set.Icc t₀ (t₀ + (N : ℝ)) :=
      Icc_subset_Icc_right (by linarith [Nat.cast_le (α := ℝ).mpr hMN])
    exact trigs_cauchy_uniqueOn_Icc hg_lip (hε_diff.continuousOn.mono Icc_subset_Ici_self)
      (hvN_cont M) (hxN_init M) (hvN_init M) (hN_deriv M)
      ((hvN_cont N).mono hsub) (hxN_init N) (hvN_init N)
      (fun t ht ↦ ⟨(hN_deriv N t (hsub ht)).1.mono hsub, (hN_deriv N t (hsub ht)).2.mono hsub⟩)
  let x : ℝ → H := fun t ↦ xN (⌈max (t - t₀) 0⌉₊ + 1) t
  let v : ℝ → H := fun t ↦ vN (⌈max (t - t₀) 0⌉₊ + 1) t
  have hglued_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc t₀ (t₀ + (N : ℝ)) →
      x t = xN N t ∧ v t = vN N t := fun N t ht ↦ by
    let M : ℕ := ⌈max (t - t₀) 0⌉₊ + 1
    have htM : t ∈ Set.Icc t₀ (t₀ + (M : ℝ)) := by
      refine ⟨ht.1, ?_⟩
      have h1 : t - t₀ ≤ (M : ℝ) :=
        (le_max_left (t - t₀) 0).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
      linarith
    rcases le_total M N with hMN | hNM
    · exact ⟨(hagree hMN).1 htM, (hagree hMN).2 htM⟩
    · exact ⟨((hagree hNM).1 ht).symm, ((hagree hNM).2 ht).symm⟩
  have hlt_ceil : ∀ t : ℝ, t < t₀ + ((⌈t - t₀⌉₊ + 1 : ℕ) : ℝ) := fun t ↦ by
    have h1 : t - t₀ < ((⌈t - t₀⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil (t - t₀)).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t - t₀⌉₊)
    linarith
  refine ⟨x, v, isTrigsCauchySol_iff.mpr ⟨fun t ht ↦ ?_, ?_, ?_, fun t ht ↦ ?_⟩⟩
  · let N : ℕ := ⌈t - t₀⌉₊ + 1
    have htlt : t < t₀ + (N : ℝ) := hlt_ceil t
    exact ((hvN_cont N t ⟨ht, htlt.le⟩).congr (fun s hs ↦ (hglued_eq N hs).2)
      (hglued_eq N ⟨ht, htlt.le⟩).2).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici htlt)
  · have h0 : t₀ ∈ Set.Icc t₀ (t₀ + ((0 : ℕ) : ℝ)) := by simp
    rw [(hglued_eq 0 h0).1, hxN_init 0]
  · have h0 : t₀ ∈ Set.Icc t₀ (t₀ + ((0 : ℕ) : ℝ)) := by simp
    rw [(hglued_eq 0 h0).2, hvN_init 0]
  · let N : ℕ := ⌈t - t₀⌉₊ + 1
    have htlt : t < t₀ + (N : ℝ) := hlt_ceil t
    have htIcc : t ∈ Set.Icc t₀ (t₀ + (N : ℝ)) := ⟨ht, htlt.le⟩
    have hxt : x t = xN N t := (hglued_eq N htIcc).1
    have hvt : v t = vN N t := (hglued_eq N htIcc).2
    rw [hxt, hvt]
    refine ⟨?_, ?_⟩
    · exact ((hN_deriv N t htIcc).1.congr (fun s hs ↦ (hglued_eq N hs).1)
        hxt).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici htlt)
    · exact ((hN_deriv N t htIcc).2.congr (fun s hs ↦ (hglued_eq N hs).2)
        hvt).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici htlt)

/-- **Global well-posedness (existence and uniqueness) for the (TRIGS) Cauchy problem** on a
complete real Hilbert space `H`: assuming `0 ≤ δ`, `g` is the gradient of `f` and Lipschitz on
bounded sets, `f` attains a global minimum, and `ε` is nonnegative, nonincreasing, and
differentiable on `[t₀, +∞)`, for every initial pair `(x₀, v₀)` there exists a global classical
solution `(x, v)` on `[t₀, +∞)`, and any other global solution with the same initial data coincides
with `(x, v)` on `[t₀, +∞)`. -/
theorem trigs_cauchy_well_posed {f : H → ℝ} {g : H → H} {δ : ℝ} {ε : ℝ → ℝ}
    {t₀ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ u, HasGradientAt f (g u) u)
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (hmin : ∃ xStar : H, IsMinOn f Set.univ xStar)
    (hε_anti : AntitoneOn ε (Set.Ici t₀))
    (hε_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ ε t)
    (hε_diff : DifferentiableOn ℝ ε (Set.Ici t₀)) (x₀ v₀ : H) :
    ∃ x v : ℝ → H, IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v ∧
      ∀ x' v', IsTrigsCauchySol g δ ε t₀ x₀ v₀ x' v' →
        Set.EqOn x' x (Set.Ici t₀) ∧ Set.EqOn v' v (Set.Ici t₀) := by
  obtain ⟨x, v, hsol⟩ := trigs_cauchy_exists hδ hf hg_lip hmin hε_anti hε_nonneg hε_diff x₀ v₀
  exact ⟨x, v, hsol, fun x' v' hsol' ↦
    trigs_cauchy_uniqueOn hg_lip hε_diff.continuousOn hsol' hsol⟩

end TrigsExistence

/-! ## Concrete Nontrivial Witness -/

section Witness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Explicit nontrivial global (TRIGS) solution on any real normed space `H` for the quadratic
gradient `g = id`, damping `δ = 3`, constant regularization `ε ≡ 1`, and initial data
`(u₀, -u₀)`: `x(t) = exp (-t) • u₀`, `v(t) = -exp (-t) • u₀`. -/
theorem isTrigsCauchySol_exp_neg_quadratic (u₀ : H) :
    IsTrigsCauchySol id 3 (fun _ ↦ (1 : ℝ)) 0 u₀ (-u₀)
      (fun t ↦ Real.exp (-t) • u₀) (fun t ↦ (-Real.exp (-t)) • u₀) := by
  rw [isTrigsCauchySol_iff]
  refine ⟨((Real.continuous_exp.comp continuous_neg).neg.smul continuous_const).continuousOn,
    by simp, by simp, fun t _ ↦ ⟨?_, ?_⟩⟩
  · have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact (h1.smul_const u₀).hasDerivWithinAt
  · have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun τ : ℝ ↦ -Real.exp (-τ)) (Real.exp (-t)) t := by
      simpa only [neg_neg] using h1.fun_neg
    have hsmul : HasDerivWithinAt (fun τ : ℝ ↦ (-Real.exp (-τ)) • u₀)
        (Real.exp (-t) • u₀) (Set.Ici 0) t := (h2.smul_const u₀).hasDerivWithinAt
    refine hsmul.congr_deriv ?_
    simp only [Real.sqrt_one, mul_one, id_eq, one_smul, neg_smul, smul_neg, neg_neg]
    rw [smul_smul, ← sub_smul, ← sub_smul]
    congr 1
    ring

end Witness

end Papers.arxiv_2104_11987
