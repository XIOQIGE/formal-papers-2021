module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Pytlak, Damian Suski, "Numerical
   procedure for optimal control of hybrid systems with sliding modes, Part I",
   arXiv:2101.05829, https://arxiv.org/abs/2101.05829. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05829.SlidingMode
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Hybrid Adjoint DAE, Terminal Consistency, Jump Conditions, and Reduced Gradients

Formalization of the continuous-time hybrid ODE-to-sliding-DAE adjoint system, consistent terminal
conditions, switching-time jump equations, pre-switching adjoint ODE, directional derivative
formula, and concrete two-dimensional witness from Section 4 of Pytlak and Suski
(`arXiv:2101.05829`), grounded in standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Hybrid ODE-to-sliding-DAE trajectories**: `IsHybridODEToSlidingTrajectory`, combining the
   pre-switching ODE, continuity across the switching instant, switching-surface incidence, and
   the post-switching index-2 sliding DAE, together with vanishing of the algebraic multiplier `z`
   on `(t_t, t_f)`.
2. **Adjoint sliding DAE**: `IsAdjointSlidingDAE`, equivalence with the inner-product row-vector
   form, simplification under `dGxz = 0`, and hidden algebraic differentiation consistency.
3. **Terminal consistency equations**: `IsTerminalAdjointConsistency` and explicit closed-form
   constructors `terminalNu1`, `terminalLamF`, and `terminalLamG`, with necessary-and-sufficient
   characterization and unique existence under nondegenerate `g_x(x(t_f)) ≠ 0`.
4. **Transition jump equations**: `IsTransitionAdjointJump` and closed-form constructors
   `transitionPi` and `transitionLamFMinus`, with unique existence under `g_x(x(t_t)) f¹ ≠ 0`
   and surface-orthogonality simplification.
5. **Pre-switching adjoint ODE & directional derivative**: `IsPreSwitchingAdjointODE` and
   `hybridDirectionalDeriv`, proving linearity, adjoint-operator equivalence, and piecewise
   integral reduction.
6. **Concrete two-dimensional witness**: explicit non-degenerate hybrid sliding-mode
   optimal control adjoint trajectory on `EuclideanSpace ℝ (Fin 2)` with nonzero `ν₁`, `λ_g`,
   `π`, piecewise adjoint dynamics, and closed-form `hybridDirectionalDeriv`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace intervalIntegral

namespace Papers.arxiv_2101_05829

/-! ### 1. Continuous ODE-to-Sliding-DAE Hybrid Trajectory -/

section HybridTrajectory

/-- A hybrid trajectory `(x, z)` evolving on `[t₀, t_f]` that is continuous across the switching
time `t_t`, solves `x' = f¹(x, u)` on `[t₀, t_t)`, hits the switching surface `g(x(t_t)) = 0`,
and solves the index-2 sliding DAE on `(t_t, t_f]`. -/
def IsHybridODEToSlidingTrajectory {n : ℕ} {U_space : Type*}
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U_space) (t₀ tt tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → ℝ) : Prop :=
  t₀ ≤ tt ∧ tt ≤ tf ∧ ContinuousOn x (Set.Icc t₀ tf) ∧
    (∀ t ∈ Set.Ico t₀ tt, HasDerivAt x (f₁ (x t) (u t)) t) ∧
    g (x tt) = 0 ∧
    IsSlidingDAESolution g gx f₁ f₂ u (Set.Ioc tt tf) x z

theorem isHybridODEToSlidingTrajectory_def {n : ℕ} {U_space : Type*}
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U_space) (t₀ tt tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → ℝ) :
    IsHybridODEToSlidingTrajectory g gx f₁ f₂ u t₀ tt tf x z =
      (t₀ ≤ tt ∧ tt ≤ tf ∧ ContinuousOn x (Set.Icc t₀ tf) ∧
        (∀ t ∈ Set.Ico t₀ tt, HasDerivAt x (f₁ (x t) (u t)) t) ∧
        g (x tt) = 0 ∧
        IsSlidingDAESolution g gx f₁ f₂ u (Set.Ioc tt tf) x z) := by
  rfl

@[simp, grind =]
theorem isHybridODEToSlidingTrajectory_iff {n : ℕ} {U_space : Type*}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {t₀ tt tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ} :
    IsHybridODEToSlidingTrajectory g gx f₁ f₂ u t₀ tt tf x z ↔
      t₀ ≤ tt ∧ tt ≤ tf ∧ ContinuousOn x (Set.Icc t₀ tf) ∧
        (∀ t ∈ Set.Ico t₀ tt, HasDerivAt x (f₁ (x t) (u t)) t) ∧
        g (x tt) = 0 ∧
        IsSlidingDAESolution g gx f₁ f₂ u (Set.Ioc tt tf) x z := by
  rfl

/-- A hybrid ODE-to-sliding trajectory stays on the switching surface `g(x(t)) = 0` throughout the
closed post-switching interval `[t_t, t_f]`. -/
theorem IsHybridODEToSlidingTrajectory.switchingSurface_on_Icc {n : ℕ} {U_space : Type*}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {t₀ tt tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hsol : IsHybridODEToSlidingTrajectory g gx f₁ f₂ u t₀ tt tf x z)
    {t : ℝ} (ht : t ∈ Set.Icc tt tf) : g (x t) = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · exact (isHybridODEToSlidingTrajectory_iff.mp hsol).2.2.2.2.1
  · exact ((isHybridODEToSlidingTrajectory_iff.mp hsol).2.2.2.2.2 t ⟨hlt, ht.2⟩).1

/-- If `t₀ < t_t < t_f`, a hybrid ODE-to-sliding trajectory is continuous at the switching time
`t_t`. -/
theorem IsHybridODEToSlidingTrajectory.continuousAt_transition {n : ℕ} {U_space : Type*}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {t₀ tt tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hsol : IsHybridODEToSlidingTrajectory g gx f₁ f₂ u t₀ tt tf x z)
    (ht0 : t₀ < tt) (htf : tt < tf) : ContinuousAt x tt :=
  (isHybridODEToSlidingTrajectory_iff.mp hsol).2.2.1.continuousAt (Icc_mem_nhds ht0 htf)

/-- Restricting the post-switching sliding DAE to the open interval `(t_t, t_f)`. -/
theorem IsHybridODEToSlidingTrajectory.slidingDAE_on_Ioo {n : ℕ} {U_space : Type*}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {t₀ tt tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hsol : IsHybridODEToSlidingTrajectory g gx f₁ f₂ u t₀ tt tf x z) :
    IsSlidingDAESolution g gx f₁ f₂ u (Set.Ioo tt tf) x z :=
  fun t ht ↦ (isHybridODEToSlidingTrajectory_iff.mp hsol).2.2.2.2.2 t (Set.Ioo_subset_Ioc_self ht)

/-- On the open post-switching interval `(t_t, t_f)`, differentiating `g(x(t)) = 0` forces the
index-2 algebraic multiplier `z(t) = 0` and reduces the DAE to `x'(t) = f_F(x(t), u(t))`. -/
theorem IsHybridODEToSlidingTrajectory.sliding_multiplier_eq_zero_on_Ioo {n : ℕ} {U_space : Type*}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {t₀ tt tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hsol : IsHybridODEToSlidingTrajectory g gx f₁ f₂ u t₀ tt tf x z)
    {t : ℝ} (ht : t ∈ Set.Ioo tt tf)
    (hg : HasFDerivAt g (gx (x t)) (x t)) (hgx : gx (x t) ≠ 0)
    (hne : gx (x t) (f₁ (x t) (u t)) ≠ gx (x t) (f₂ (x t) (u t))) :
    z t = 0 ∧
      HasDerivAt x
        (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t))) t :=
  ⟨slidingDAE_multiplier_eq_zero isOpen_Ioo hsol.slidingDAE_on_Ioo ht hg hgx hne,
    slidingDAE_hasDerivAt_filippovVectorField isOpen_Ioo hsol.slidingDAE_on_Ioo ht hg hgx hne⟩

/-- Under attracting sliding at `t ∈ (t_t, t_f)`, the algebraic DAE multiplier vanishes and
`x'(t) = f_F(x(t), u(t))`. -/
theorem IsHybridODEToSlidingTrajectory.sliding_multiplier_eq_zero_of_attracting {n : ℕ}
    {U_space : Type*} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {t₀ tt tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hsol : IsHybridODEToSlidingTrajectory g gx f₁ f₂ u t₀ tt tf x z)
    {t : ℝ} (ht : t ∈ Set.Ioo tt tf)
    (hg : HasFDerivAt g (gx (x t)) (x t)) (hgx : gx (x t) ≠ 0)
    (hatt : IsAttractingSliding (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t))) :
    z t = 0 ∧
      HasDerivAt x
        (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t))) t :=
  hsol.sliding_multiplier_eq_zero_on_Ioo ht hg hgx hatt.map_ne

end HybridTrajectory

/-! ### 2. Adjoint Sliding DAE -/

section AdjointSlidingDAE

/-- The continuous-time adjoint sliding DAE on `(t_t, t_f]`:
`λ_f'(t) = -(f_F)_x^T λ_f(t) - (g_x^T z)_x^T λ_f(t) + g_x^T(x(t)) λ_g(t)` and
`0 = g_x(x(t)) λ_f(t)`. -/
def IsAdjointSlidingDAE {n : ℕ}
    (gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (tt tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lamF : ℝ → EuclideanSpace ℝ (Fin n)) (lamG : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioc tt tf,
    HasDerivAt lamF
      (-(dfF t).adjoint (lamF t) - (dGxz t).adjoint (lamF t) +
        lamG t • gradVec (gx (x t))) t ∧
      gx (x t) (lamF t) = 0

theorem isAdjointSlidingDAE_def {n : ℕ}
    (gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (tt tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lamF : ℝ → EuclideanSpace ℝ (Fin n)) (lamG : ℝ → ℝ) :
    IsAdjointSlidingDAE gx dfF dGxz tt tf x lamF lamG =
      (∀ t ∈ Set.Ioc tt tf,
        HasDerivAt lamF
          (-(dfF t).adjoint (lamF t) - (dGxz t).adjoint (lamF t) +
            lamG t • gradVec (gx (x t))) t ∧
          gx (x t) (lamF t) = 0) := by
  rfl

@[simp, grind =]
theorem isAdjointSlidingDAE_iff {n : ℕ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {tt tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)} {lamG : ℝ → ℝ} :
    IsAdjointSlidingDAE gx dfF dGxz tt tf x lamF lamG ↔
      ∀ t ∈ Set.Ioc tt tf,
        HasDerivAt lamF
          (-(dfF t).adjoint (lamF t) - (dGxz t).adjoint (lamF t) +
            lamG t • gradVec (gx (x t))) t ∧
          gx (x t) (lamF t) = 0 := by
  rfl

private theorem hasDerivAt_iff_forall_inner {n : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt lamF w t ↔
      ∀ v : EuclideanSpace ℝ (Fin n),
        HasDerivAt (fun s ↦ ⟪lamF s, v⟫_ℝ) ⟪w, v⟫_ℝ t := by
  constructor
  · intro h v
    simpa only [inner_zero_right, zero_add] using h.inner ℝ (hasDerivAt_const t v)
  · intro h
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have hpi : HasDerivAt (fun s i ↦ lamF s i) (fun i ↦ w i) t := by
      rw [hasDerivAt_pi]
      intro i
      have hi := h (EuclideanSpace.single i (1 : ℝ))
      have hfun : (fun s ↦ ⟪lamF s, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) = fun s ↦ lamF s i := by
        ext s
        simp [EuclideanSpace.inner_single_right]
      have hval : ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = w i := by
        simp [EuclideanSpace.inner_single_right]
      rwa [hfun, hval] at hi
    exact e.symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Equivalence between `IsAdjointSlidingDAE` and the transposed row-vector inner-product form
`(λ_f^T)'(t) v = -λ_f^T(t) (f_F)_x v - λ_f^T(t) (g_x^T z)_x v + λ_g(t) g_x v` and
`⟪λ_f(t), g_x^T(x(t))⟫ = 0`. -/
theorem isAdjointSlidingDAE_iff_inner {n : ℕ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {tt tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)} {lamG : ℝ → ℝ} :
    IsAdjointSlidingDAE gx dfF dGxz tt tf x lamF lamG ↔
      ∀ t ∈ Set.Ioc tt tf,
        (∀ v : EuclideanSpace ℝ (Fin n),
          HasDerivAt (fun s ↦ ⟪lamF s, v⟫_ℝ)
            (-⟪lamF t, dfF t v⟫_ℝ - ⟪lamF t, dGxz t v⟫_ℝ + lamG t * gx (x t) v) t) ∧
          ⟪lamF t, gradVec (gx (x t))⟫_ℝ = 0 := by
  rw [isAdjointSlidingDAE_iff]
  refine forall₂_congr fun t _ ↦ and_congr ?_ ?_
  · rw [hasDerivAt_iff_forall_inner]
    refine forall_congr' fun v ↦ ?_
    have hval :
        ⟪-(dfF t).adjoint (lamF t) - (dGxz t).adjoint (lamF t) +
            lamG t • gradVec (gx (x t)), v⟫_ℝ =
          -⟪lamF t, dfF t v⟫_ℝ - ⟪lamF t, dGxz t v⟫_ℝ + lamG t * gx (x t) v := by
      simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, inner_gradVec_left]
    rw [hval]
  · rw [real_inner_comm, inner_gradVec_left]

/-- When `dGxz t = 0` on `(t_t, t_f]` (in particular when the DAE multiplier vanishes
identically), `IsAdjointSlidingDAE` simplifies to the system without `(g_x^T z)_x`. -/
theorem isAdjointSlidingDAE_iff_of_dGxz_eq_zero {n : ℕ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {tt tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)} {lamG : ℝ → ℝ}
    (hdG : ∀ t ∈ Set.Ioc tt tf, dGxz t = 0) :
    IsAdjointSlidingDAE gx dfF dGxz tt tf x lamF lamG ↔
      IsAdjointSlidingDAE gx dfF (fun _ ↦ 0) tt tf x lamF lamG := by
  rw [isAdjointSlidingDAE_iff, isAdjointSlidingDAE_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [hdG t ht]

/-- Differentiating the algebraic adjoint constraint `g_x(x(t)) λ_f(t) = 0` along
`IsAdjointSlidingDAE` at any interior point `t ∈ (t_t, t_f)` produces the hidden index-2
algebraic identity. -/
theorem IsAdjointSlidingDAE.hidden_consistency_on_Ioo {n : ℕ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {tt tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)} {lamG : ℝ → ℝ}
    (hdae : IsAdjointSlidingDAE gx dfF dGxz tt tf x lamF lamG)
    {t : ℝ} (ht : t ∈ Set.Ioo tt tf)
    {gx'_t : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hgx' : HasDerivAt (fun s ↦ gx (x s)) gx'_t t) :
    0 = gx'_t (lamF t) - gx (x t) ((dfF t).adjoint (lamF t)) -
        gx (x t) ((dGxz t).adjoint (lamF t)) + gx (x t) (gradVec (gx (x t))) * lamG t := by
  have hev : (fun s ↦ gx (x s) (lamF s)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (isAdjointSlidingDAE_iff.mp hdae s (Set.Ioo_subset_Ioc_self hs)).2
  have hd0 : HasDerivAt (fun s ↦ gx (x s) (lamF s)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hlam := (isAdjointSlidingDAE_iff.mp hdae t (Set.Ioo_subset_Ioc_self ht)).1
  have hd1 : HasDerivAt (fun s ↦ gx (x s) (lamF s))
      (gx'_t (lamF t) +
        gx (x t) (-(dfF t).adjoint (lamF t) - (dGxz t).adjoint (lamF t) +
          lamG t • gradVec (gx (x t)))) t :=
    hgx'.clm_apply hlam
  have heq := hd0.unique hd1
  simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul] at heq
  linarith

/-- Differentiating `g_x(x(t)) λ_f(t) = 0` from the left at `t_f` when `t_t < t_f` yields
the hidden terminal algebraic identity `(141)`–`(144)`. -/
theorem IsAdjointSlidingDAE.hidden_consistency_at_right {n : ℕ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {tt tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)} {lamG : ℝ → ℝ}
    (hdae : IsAdjointSlidingDAE gx dfF dGxz tt tf x lamF lamG)
    (htt : tt < tf)
    {gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hgx' : HasDerivWithinAt (fun s ↦ gx (x s)) gx'_tf (Set.Iic tf) tf) :
    0 = gx'_tf (lamF tf) - gx (x tf) ((dfF tf).adjoint (lamF tf)) -
        gx (x tf) ((dGxz tf).adjoint (lamF tf)) + gx (x tf) (gradVec (gx (x tf))) * lamG tf := by
  have htf_mem : tf ∈ Set.Ioc tt tf := ⟨htt, le_rfl⟩
  have hev : (fun s ↦ gx (x s) (lamF s)) =ᶠ[𝓝[≤] tf] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioc_mem_nhdsLE htt] with s hs
    exact (isAdjointSlidingDAE_iff.mp hdae s hs).2
  have hd0 : HasDerivWithinAt (fun s ↦ gx (x s) (lamF s)) 0 (Set.Iic tf) tf :=
    (hasDerivWithinAt_const tf (Set.Iic tf) (0 : ℝ)).congr_of_eventuallyEq hev
      (isAdjointSlidingDAE_iff.mp hdae tf htf_mem).2
  have hlam :=
    (isAdjointSlidingDAE_iff.mp hdae tf htf_mem).1.hasDerivWithinAt (s := Set.Iic tf)
  have hd1 : HasDerivWithinAt (fun s ↦ gx (x s) (lamF s))
      (gx'_tf (lamF tf) +
        gx (x tf) (-(dfF tf).adjoint (lamF tf) - (dGxz tf).adjoint (lamF tf) +
          lamG tf • gradVec (gx (x tf)))) (Set.Iic tf) tf :=
    hgx'.clm_apply hlam
  have heq := (uniqueDiffWithinAt_Iic tf).eq_deriv (Set.Iic tf) hd0 hd1
  simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul] at heq
  linarith

end AdjointSlidingDAE

/-! ### 3. Terminal Consistency Equations -/

section TerminalConsistency

/-- Consistent terminal condition equations `(139)`–`(144)` for `(λ_f(t_f), λ_g(t_f), ν₁)`. -/
def IsTerminalAdjointConsistency {n : ℕ}
    (gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n))
    (dfF_tf dGxz_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lamF_tf : EuclideanSpace ℝ (Fin n)) (lamG_tf nu1 : ℝ) : Prop :=
  phiGrad + lamF_tf = nu1 • gradVec gx_tf ∧
    gx_tf lamF_tf = 0 ∧
    0 = gx'_tf lamF_tf - gx_tf (dfF_tf.adjoint lamF_tf) -
      gx_tf (dGxz_tf.adjoint lamF_tf) + gx_tf (gradVec gx_tf) * lamG_tf

theorem isTerminalAdjointConsistency_def {n : ℕ}
    (gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n))
    (dfF_tf dGxz_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lamF_tf : EuclideanSpace ℝ (Fin n)) (lamG_tf nu1 : ℝ) :
    IsTerminalAdjointConsistency gx_tf gx'_tf phiGrad dfF_tf dGxz_tf lamF_tf lamG_tf nu1 =
      (phiGrad + lamF_tf = nu1 • gradVec gx_tf ∧
        gx_tf lamF_tf = 0 ∧
        0 = gx'_tf lamF_tf - gx_tf (dfF_tf.adjoint lamF_tf) -
          gx_tf (dGxz_tf.adjoint lamF_tf) + gx_tf (gradVec gx_tf) * lamG_tf) := by
  rfl

@[simp, grind =]
theorem isTerminalAdjointConsistency_iff {n : ℕ}
    {gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {phiGrad : EuclideanSpace ℝ (Fin n)}
    {dfF_tf dGxz_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lamF_tf : EuclideanSpace ℝ (Fin n)} {lamG_tf nu1 : ℝ} :
    IsTerminalAdjointConsistency gx_tf gx'_tf phiGrad dfF_tf dGxz_tf lamF_tf lamG_tf nu1 ↔
      phiGrad + lamF_tf = nu1 • gradVec gx_tf ∧
        gx_tf lamF_tf = 0 ∧
        0 = gx'_tf lamF_tf - gx_tf (dfF_tf.adjoint lamF_tf) -
          gx_tf (dGxz_tf.adjoint lamF_tf) + gx_tf (gradVec gx_tf) * lamG_tf := by
  rfl

/-- Closed-form terminal Lagrange multiplier `ν₁ = (g_x(x(t_f)) φ_x^T) / ‖g_x(x(t_f))^T‖²`. -/
noncomputable def terminalNu1 {n : ℕ}
    (gx_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gx_tf phiGrad / ‖gradVec gx_tf‖ ^ 2

theorem terminalNu1_def {n : ℕ} :
    (terminalNu1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ) =
      fun gx_tf phiGrad ↦ gx_tf phiGrad / ‖gradVec gx_tf‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem terminalNu1_apply {n : ℕ}
    (gx_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n)) :
    terminalNu1 gx_tf phiGrad = gx_tf phiGrad / ‖gradVec gx_tf‖ ^ 2 := by
  rfl

/-- Closed-form consistent terminal adjoint state `λ_f(t_f) = ν₁ g_x(x(t_f))^T - φ_x^T`. -/
noncomputable def terminalLamF {n : ℕ}
    (gx_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  terminalNu1 gx_tf phiGrad • gradVec gx_tf - phiGrad

theorem terminalLamF_def {n : ℕ} :
    (terminalLamF : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun gx_tf phiGrad ↦ terminalNu1 gx_tf phiGrad • gradVec gx_tf - phiGrad := by
  rfl

@[simp, grind =]
theorem terminalLamF_apply {n : ℕ}
    (gx_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n)) :
    terminalLamF gx_tf phiGrad =
      terminalNu1 gx_tf phiGrad • gradVec gx_tf - phiGrad := by
  rfl

/-- Closed-form consistent terminal algebraic adjoint `λ_g(t_f)`. -/
noncomputable def terminalLamG {n : ℕ}
    (gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n))
    (dfF_tf dGxz_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  (gx_tf (dfF_tf.adjoint (terminalLamF gx_tf phiGrad)) +
    gx_tf (dGxz_tf.adjoint (terminalLamF gx_tf phiGrad)) -
    gx'_tf (terminalLamF gx_tf phiGrad)) / ‖gradVec gx_tf‖ ^ 2

theorem terminalLamG_def {n : ℕ} :
    (terminalLamG : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ) =
      fun gx_tf gx'_tf phiGrad dfF_tf dGxz_tf ↦
        (gx_tf (dfF_tf.adjoint (terminalLamF gx_tf phiGrad)) +
          gx_tf (dGxz_tf.adjoint (terminalLamF gx_tf phiGrad)) -
          gx'_tf (terminalLamF gx_tf phiGrad)) / ‖gradVec gx_tf‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem terminalLamG_apply {n : ℕ}
    (gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n))
    (dfF_tf dGxz_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    terminalLamG gx_tf gx'_tf phiGrad dfF_tf dGxz_tf =
      (gx_tf (dfF_tf.adjoint (terminalLamF gx_tf phiGrad)) +
        gx_tf (dGxz_tf.adjoint (terminalLamF gx_tf phiGrad)) -
        gx'_tf (terminalLamF gx_tf phiGrad)) / ‖gradVec gx_tf‖ ^ 2 := by
  rfl

/-- When `g_x(x(t_f)) ≠ 0`, `(λ_f(t_f), λ_g(t_f), ν₁)` solves the terminal consistency equations
if and only if it equals `(terminalLamF, terminalLamG, terminalNu1)`. -/
theorem isTerminalAdjointConsistency_iff_eq {n : ℕ}
    {gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {phiGrad : EuclideanSpace ℝ (Fin n)}
    {dfF_tf dGxz_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lamF_tf : EuclideanSpace ℝ (Fin n)} {lamG_tf nu1 : ℝ}
    (hgx : gx_tf ≠ 0) :
    IsTerminalAdjointConsistency gx_tf gx'_tf phiGrad dfF_tf dGxz_tf lamF_tf lamG_tf nu1 ↔
      nu1 = terminalNu1 gx_tf phiGrad ∧
        lamF_tf = terminalLamF gx_tf phiGrad ∧
        lamG_tf = terminalLamG gx_tf gx'_tf phiGrad dfF_tf dGxz_tf := by
  have hgrad : gradVec gx_tf ≠ 0 := (gradVec_ne_zero_iff gx_tf).mpr hgx
  have hnorm : ‖gradVec gx_tf‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  rw [isTerminalAdjointConsistency_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hlam_eq : lamF_tf = nu1 • gradVec gx_tf - phiGrad := eq_sub_of_add_eq' h1
    have hnu : nu1 = terminalNu1 gx_tf phiGrad := by
      have hmap := congrArg gx_tf hlam_eq
      rw [h2, map_sub, map_smul, smul_eq_mul, apply_gradVec] at hmap
      rw [terminalNu1_apply, eq_div_iff hnorm]
      linarith
    have hlam : lamF_tf = terminalLamF gx_tf phiGrad := by
      rw [terminalLamF_apply, ← hnu, hlam_eq]
    have hlg : lamG_tf = terminalLamG gx_tf gx'_tf phiGrad dfF_tf dGxz_tf := by
      rw [apply_gradVec] at h3
      rw [terminalLamG_apply, ← hlam, eq_div_iff hnorm]
      linarith
    exact ⟨hnu, hlam, hlg⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [terminalLamF_apply]
      abel
    · rw [terminalLamF_apply, map_sub, map_smul, smul_eq_mul, apply_gradVec,
        terminalNu1_apply, div_mul_cancel₀ _ hnorm, sub_self]
    · rw [apply_gradVec, terminalLamG_apply, mul_div_cancel₀ _ hnorm]
      ring

/-- Unique existence of the consistent terminal adjoint triple `(λ_f(t_f), λ_g(t_f), ν₁)` when
`g_x(x(t_f)) ≠ 0`. -/
theorem existsUnique_terminalAdjointConsistency {n : ℕ}
    {gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {phiGrad : EuclideanSpace ℝ (Fin n)}
    {dfF_tf dGxz_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hgx : gx_tf ≠ 0) :
    ∃! p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ,
      IsTerminalAdjointConsistency gx_tf gx'_tf phiGrad dfF_tf dGxz_tf p.1 p.2.1 p.2.2 := by
  refine ⟨⟨terminalLamF gx_tf phiGrad, terminalLamG gx_tf gx'_tf phiGrad dfF_tf dGxz_tf,
    terminalNu1 gx_tf phiGrad⟩, ?_, ?_⟩
  · exact (isTerminalAdjointConsistency_iff_eq hgx).mpr ⟨rfl, rfl, rfl⟩
  · rintro ⟨lf, lg, nu⟩ h
    obtain ⟨hnu, hlf, hlg⟩ := (isTerminalAdjointConsistency_iff_eq hgx).mp h
    exact Prod.ext hlf (Prod.ext hlg hnu)

/-- When `φ_x^T` is tangent to the switching surface (`g_x(x(t_f)) φ_x^T = 0`), `ν₁ = 0` and
`λ_f(t_f) = -φ_x^T`. -/
theorem terminalNu1_eq_zero_of_ortho {n : ℕ}
    {gx_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {phiGrad : EuclideanSpace ℝ (Fin n)}
    (hortho : gx_tf phiGrad = 0) :
    terminalNu1 gx_tf phiGrad = 0 := by
  rw [terminalNu1_apply, hortho, zero_div]

theorem terminalLamF_eq_neg_of_ortho {n : ℕ}
    {gx_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {phiGrad : EuclideanSpace ℝ (Fin n)}
    (hortho : gx_tf phiGrad = 0) :
    terminalLamF gx_tf phiGrad = -phiGrad := by
  rw [terminalLamF_apply, terminalNu1_eq_zero_of_ortho hortho, zero_smul, zero_sub]

/-- When `(g_x^T z)_x = 0` at `t_f`, `terminalLamG` drops the `dGxz_tf` term. -/
theorem terminalLamG_dGxz_zero {n : ℕ}
    (gx_tf gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (phiGrad : EuclideanSpace ℝ (Fin n))
    (dfF_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    terminalLamG gx_tf gx'_tf phiGrad dfF_tf 0 =
      (gx_tf (dfF_tf.adjoint (terminalLamF gx_tf phiGrad)) -
        gx'_tf (terminalLamF gx_tf phiGrad)) / ‖gradVec gx_tf‖ ^ 2 := by
  simp [terminalLamG_apply]

/-- Combining `IsAdjointSlidingDAE` on `(t_t, t_f]` (`t_t < t_f`) with the terminal
transversality condition `φ_x^T(x(t_f)) + λ_f(t_f) = ν₁ g_x^T(x(t_f))` establishes
`IsTerminalAdjointConsistency` at `t_f`. -/
theorem IsAdjointSlidingDAE.terminalConsistency_of_transversality {n : ℕ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {dfF dGxz : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {tt tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)} {lamG : ℝ → ℝ}
    (hdae : IsAdjointSlidingDAE gx dfF dGxz tt tf x lamF lamG)
    (htt : tt < tf)
    {gx'_tf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hgx' : HasDerivWithinAt (fun s ↦ gx (x s)) gx'_tf (Set.Iic tf) tf)
    {phiGrad : EuclideanSpace ℝ (Fin n)} {nu1 : ℝ}
    (htrans : phiGrad + lamF tf = nu1 • gradVec (gx (x tf))) :
    IsTerminalAdjointConsistency (gx (x tf)) gx'_tf phiGrad (dfF tf) (dGxz tf)
      (lamF tf) (lamG tf) nu1 :=
  ⟨htrans, (isAdjointSlidingDAE_iff.mp hdae tf ⟨htt, le_rfl⟩).2,
    hdae.hidden_consistency_at_right htt hgx'⟩

end TerminalConsistency

/-! ### 4. Transition Jump Equations at `t_t` -/

section TransitionJump

/-- Switching-time jump equations `(150)`–`(152)` for `(λ_f(t_t^-), π)`. -/
def IsTransitionAdjointJump {n : ℕ}
    (gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v1_minus vF_plus : EuclideanSpace ℝ (Fin n))
    (z_plus g_plus : ℝ)
    (gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (lamF_plus : EuclideanSpace ℝ (Fin n)) (lamG_plus : ℝ)
    (lamF_minus : EuclideanSpace ℝ (Fin n)) (piVal : ℝ) : Prop :=
  lamF_minus = lamF_plus - piVal • gradVec gx_tt ∧
    ⟪lamF_minus, v1_minus⟫_ℝ =
      ⟪lamF_plus, vF_plus⟫_ℝ + ⟪lamF_plus, gradVec gx_plus⟫_ℝ * z_plus - lamG_plus * g_plus

theorem isTransitionAdjointJump_def {n : ℕ}
    (gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v1_minus vF_plus : EuclideanSpace ℝ (Fin n))
    (z_plus g_plus : ℝ)
    (gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (lamF_plus : EuclideanSpace ℝ (Fin n)) (lamG_plus : ℝ)
    (lamF_minus : EuclideanSpace ℝ (Fin n)) (piVal : ℝ) :
    IsTransitionAdjointJump gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus
        lamF_minus piVal =
      (lamF_minus = lamF_plus - piVal • gradVec gx_tt ∧
        ⟪lamF_minus, v1_minus⟫_ℝ =
          ⟪lamF_plus, vF_plus⟫_ℝ + ⟪lamF_plus, gradVec gx_plus⟫_ℝ * z_plus -
            lamG_plus * g_plus) := by
  rfl

@[simp, grind =]
theorem isTransitionAdjointJump_iff {n : ℕ}
    {gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v1_minus vF_plus : EuclideanSpace ℝ (Fin n)}
    {z_plus g_plus : ℝ}
    {gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {lamF_plus : EuclideanSpace ℝ (Fin n)} {lamG_plus : ℝ}
    {lamF_minus : EuclideanSpace ℝ (Fin n)} {piVal : ℝ} :
    IsTransitionAdjointJump gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus
        lamF_minus piVal ↔
      lamF_minus = lamF_plus - piVal • gradVec gx_tt ∧
        ⟪lamF_minus, v1_minus⟫_ℝ =
          ⟪lamF_plus, vF_plus⟫_ℝ + ⟪lamF_plus, gradVec gx_plus⟫_ℝ * z_plus -
            lamG_plus * g_plus := by
  rfl

/-- Closed-form jump scalar `π` determined by Hamiltonian continuity across the switching time. -/
noncomputable def transitionPi {n : ℕ}
    (gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v1_minus vF_plus : EuclideanSpace ℝ (Fin n))
    (z_plus g_plus : ℝ)
    (gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (lamF_plus : EuclideanSpace ℝ (Fin n)) (lamG_plus : ℝ) : ℝ :=
  (⟪lamF_plus, v1_minus⟫_ℝ -
    (⟪lamF_plus, vF_plus⟫_ℝ + ⟪lamF_plus, gradVec gx_plus⟫_ℝ * z_plus - lamG_plus * g_plus)) /
    gx_tt v1_minus

theorem transitionPi_def {n : ℕ} :
    (transitionPi : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) =
      fun gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus ↦
        (⟪lamF_plus, v1_minus⟫_ℝ -
          (⟪lamF_plus, vF_plus⟫_ℝ + ⟪lamF_plus, gradVec gx_plus⟫_ℝ * z_plus -
            lamG_plus * g_plus)) / gx_tt v1_minus := by
  rfl

@[simp, grind =]
theorem transitionPi_apply {n : ℕ}
    (gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v1_minus vF_plus : EuclideanSpace ℝ (Fin n))
    (z_plus g_plus : ℝ)
    (gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (lamF_plus : EuclideanSpace ℝ (Fin n)) (lamG_plus : ℝ) :
    transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus =
      (⟪lamF_plus, v1_minus⟫_ℝ -
        (⟪lamF_plus, vF_plus⟫_ℝ + ⟪lamF_plus, gradVec gx_plus⟫_ℝ * z_plus -
          lamG_plus * g_plus)) / gx_tt v1_minus := by
  rfl

/-- Closed-form pre-transition adjoint state `λ_f(t_t^-) = λ_f(t_t^+) - π g_x(x(t_t))^T`. -/
noncomputable def transitionLamFMinus {n : ℕ}
    (gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v1_minus vF_plus : EuclideanSpace ℝ (Fin n))
    (z_plus g_plus : ℝ)
    (gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (lamF_plus : EuclideanSpace ℝ (Fin n)) (lamG_plus : ℝ) : EuclideanSpace ℝ (Fin n) :=
  lamF_plus -
    transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus •
      gradVec gx_tt

theorem transitionLamFMinus_def {n : ℕ} :
    (transitionLamFMinus : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n)) =
      fun gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus ↦
        lamF_plus -
          transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus •
            gradVec gx_tt := by
  rfl

@[simp, grind =]
theorem transitionLamFMinus_apply {n : ℕ}
    (gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v1_minus vF_plus : EuclideanSpace ℝ (Fin n))
    (z_plus g_plus : ℝ)
    (gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (lamF_plus : EuclideanSpace ℝ (Fin n)) (lamG_plus : ℝ) :
    transitionLamFMinus gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus =
      lamF_plus -
        transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus •
          gradVec gx_tt := by
  rfl

/-- When `g_x(x(t_t)) f¹(x(t_t^-), u(t_t^-)) ≠ 0`, `(λ_f(t_t^-), π)` solves the transition jump
equations if and only if `π = transitionPi` and `λ_f(t_t^-) = transitionLamFMinus`. -/
theorem isTransitionAdjointJump_iff_eq {n : ℕ}
    {gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v1_minus vF_plus : EuclideanSpace ℝ (Fin n)}
    {z_plus g_plus : ℝ}
    {gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {lamF_plus : EuclideanSpace ℝ (Fin n)} {lamG_plus : ℝ}
    {lamF_minus : EuclideanSpace ℝ (Fin n)} {piVal : ℝ}
    (htrans : gx_tt v1_minus ≠ 0) :
    IsTransitionAdjointJump gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus
        lamF_minus piVal ↔
      piVal = transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus ∧
        lamF_minus = transitionLamFMinus gx_tt v1_minus vF_plus z_plus g_plus
          gx_plus lamF_plus lamG_plus := by
  rw [isTransitionAdjointJump_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hinner : ⟪lamF_plus, v1_minus⟫_ℝ - piVal * gx_tt v1_minus =
        ⟪lamF_plus, vF_plus⟫_ℝ + ⟪lamF_plus, gradVec gx_plus⟫_ℝ * z_plus -
          lamG_plus * g_plus := by
      have h := h2
      rw [h1, inner_sub_left, real_inner_smul_left, inner_gradVec_left] at h
      exact h
    have hpi : piVal =
        transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus := by
      rw [transitionPi_apply, eq_div_iff htrans]
      linarith
    refine ⟨hpi, ?_⟩
    rw [transitionLamFMinus_apply, ← hpi, h1]
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [transitionLamFMinus_apply, inner_sub_left, real_inner_smul_left,
      inner_gradVec_left, transitionPi_apply, div_mul_cancel₀ _ htrans]
    ring

/-- Unique existence of the transition jump pair `(λ_f(t_t^-), π)` under transversal entrance
`g_x(x(t_t)) f¹ ≠ 0`. -/
theorem existsUnique_transitionAdjointJump {n : ℕ}
    {gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v1_minus vF_plus : EuclideanSpace ℝ (Fin n)}
    {z_plus g_plus : ℝ}
    {gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {lamF_plus : EuclideanSpace ℝ (Fin n)} {lamG_plus : ℝ}
    (htrans : gx_tt v1_minus ≠ 0) :
    ∃! p : EuclideanSpace ℝ (Fin n) × ℝ,
      IsTransitionAdjointJump gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus
        p.1 p.2 := by
  refine ⟨⟨transitionLamFMinus gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus,
    transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus⟩, ?_, ?_⟩
  · exact (isTransitionAdjointJump_iff_eq htrans).mpr ⟨rfl, rfl⟩
  · rintro ⟨lm, pi⟩ h
    obtain ⟨hpi, hlm⟩ := (isTransitionAdjointJump_iff_eq htrans).mp h
    exact Prod.ext hlm hpi

/-- Along the switching surface `g(x(t_t^+)) = 0` and adjoint DAE constraint
`g_x(x(t_t^+)) λ_f(t_t^+) = 0`, the jump scalar simplifies to
`π = ⟪λ_f(t_t^+), f¹(x(t_t^-), u(t_t^-)) - f_F(x(t_t^+), u(t_t^+))⟫ / g_x(x(t_t)) f¹`. -/
theorem transitionPi_of_surface_and_ortho {n : ℕ}
    {gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v1_minus vF_plus : EuclideanSpace ℝ (Fin n)}
    {z_plus g_plus : ℝ}
    {gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {lamF_plus : EuclideanSpace ℝ (Fin n)} {lamG_plus : ℝ}
    (hg : g_plus = 0) (hortho : gx_plus lamF_plus = 0) :
    transitionPi gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus =
      ⟪lamF_plus, v1_minus - vF_plus⟫_ℝ / gx_tt v1_minus := by
  have hinner : ⟪lamF_plus, gradVec gx_plus⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_gradVec_left, hortho]
  rw [transitionPi_apply, hg, hinner, inner_sub_right]
  ring_nf

/-- Under `g(x(t_t^+)) = 0`, `g_x(x(t_t^+)) λ_f(t_t^+) = 0`, and transversal entrance
`g_x(x(t_t)) f¹ ≠ 0`, the jump equations hold if and only if
`π = ⟪λ_f(t_t^+), f¹ - f_F⟫ / g_x(x(t_t)) f¹` and `λ_f(t_t^-) = λ_f(t_t^+) - π g_x^T`. -/
theorem isTransitionAdjointJump_iff_of_surface_and_ortho {n : ℕ}
    {gx_tt : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v1_minus vF_plus : EuclideanSpace ℝ (Fin n)}
    {z_plus g_plus : ℝ}
    {gx_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {lamF_plus : EuclideanSpace ℝ (Fin n)} {lamG_plus : ℝ}
    {lamF_minus : EuclideanSpace ℝ (Fin n)} {piVal : ℝ}
    (htrans : gx_tt v1_minus ≠ 0) (hg : g_plus = 0) (hortho : gx_plus lamF_plus = 0) :
    IsTransitionAdjointJump gx_tt v1_minus vF_plus z_plus g_plus gx_plus lamF_plus lamG_plus
        lamF_minus piVal ↔
      piVal = ⟪lamF_plus, v1_minus - vF_plus⟫_ℝ / gx_tt v1_minus ∧
        lamF_minus = lamF_plus - piVal • gradVec gx_tt := by
  rw [isTransitionAdjointJump_iff_eq htrans, transitionLamFMinus_apply,
    transitionPi_of_surface_and_ortho hg hortho]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

end TransitionJump

/-! ### 5. Pre-Switching Adjoint ODE and Directional Derivative -/

section PreSwitchingAndGradient

/-- Pre-switching adjoint ODE `(157)` on `[t₀, t_t)`:
`λ_f'(t) = -(f¹)_x(x(t), u(t))^T λ_f(t)`. -/
def IsPreSwitchingAdjointODE {n : ℕ}
    (df₁ : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt : ℝ) (lamF : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ Set.Ico t₀ tt, HasDerivAt lamF (-((df₁ t).adjoint (lamF t))) t

theorem isPreSwitchingAdjointODE_def {n : ℕ}
    (df₁ : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt : ℝ) (lamF : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsPreSwitchingAdjointODE df₁ t₀ tt lamF =
      (∀ t ∈ Set.Ico t₀ tt, HasDerivAt lamF (-((df₁ t).adjoint (lamF t))) t) := by
  rfl

@[simp, grind =]
theorem isPreSwitchingAdjointODE_iff {n : ℕ}
    {df₁ : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {t₀ tt : ℝ} {lamF : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsPreSwitchingAdjointODE df₁ t₀ tt lamF ↔
      ∀ t ∈ Set.Ico t₀ tt, HasDerivAt lamF (-((df₁ t).adjoint (lamF t))) t := by
  rfl

/-- Equivalence between `IsPreSwitchingAdjointODE` and the transposed row-vector inner-product
form `(λ_f^T)'(t) v = -λ_f^T(t) (f¹)_x v`. -/
theorem isPreSwitchingAdjointODE_iff_inner {n : ℕ}
    {df₁ : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {t₀ tt : ℝ} {lamF : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsPreSwitchingAdjointODE df₁ t₀ tt lamF ↔
      ∀ t ∈ Set.Ico t₀ tt, ∀ v : EuclideanSpace ℝ (Fin n),
        HasDerivAt (fun s ↦ ⟪lamF s, v⟫_ℝ) (-⟪lamF t, df₁ t v⟫_ℝ) t := by
  rw [isPreSwitchingAdjointODE_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [hasDerivAt_iff_forall_inner]
  refine forall_congr' fun v ↦ ?_
  simp only [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- Directional derivative `(166)`–`(167)` of the reduced cost functional `F̄₀(u)` in control
direction `d`:
`⟨∇ F̄₀(u), d⟩ = -∫_{t₀}^{t_t} ⟨λ_f(t), (f¹)_u(t) d(t)⟩ dt`
`- ∫_{t_t}^{t_f} ⟨λ_f(t), (f_F)_u(t) d(t)⟩ dt`. -/
noncomputable def hybridDirectionalDeriv {n m : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n))
    (fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt tf : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(∫ t in t₀..tt, ⟪lamF t, fu₁ t (d t)⟫_ℝ) - (∫ t in tt..tf, ⟪lamF t, fuF t (d t)⟫_ℝ)

theorem hybridDirectionalDeriv_def {n m : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n))
    (fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt tf : ℝ) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf =
      fun d ↦ -(∫ t in t₀..tt, ⟪lamF t, fu₁ t (d t)⟫_ℝ) -
        (∫ t in tt..tf, ⟪lamF t, fuF t (d t)⟫_ℝ) := by
  rfl

@[simp, grind =]
theorem hybridDirectionalDeriv_apply {n m : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n))
    (fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt tf : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin m)) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d =
      -(∫ t in t₀..tt, ⟪lamF t, fu₁ t (d t)⟫_ℝ) -
        (∫ t in tt..tf, ⟪lamF t, fuF t (d t)⟫_ℝ) := by
  rfl

theorem hybridDirectionalDeriv_zero {n m : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n))
    (fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt tf : ℝ) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf 0 = 0 := by
  simp [hybridDirectionalDeriv_apply]

theorem hybridDirectionalDeriv_smul {n m : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n))
    (fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt tf c : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin m)) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf (c • d) =
      c * hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d := by
  simp only [hybridDirectionalDeriv_apply, Pi.smul_apply, map_smul, inner_smul_right,
    intervalIntegral.integral_const_mul]
  ring

theorem hybridDirectionalDeriv_neg {n m : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n))
    (fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt tf : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin m)) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf (-d) =
      -hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d := by
  simpa using hybridDirectionalDeriv_smul lamF fu₁ fuF t₀ tt tf (-1) d

theorem hybridDirectionalDeriv_add {n m : ℕ}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)}
    {fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {t₀ tt tf : ℝ} {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hi₁₁ : IntervalIntegrable (fun t ↦ ⟪lamF t, fu₁ t (d₁ t)⟫_ℝ) MeasureTheory.volume t₀ tt)
    (hi₁₂ : IntervalIntegrable (fun t ↦ ⟪lamF t, fu₁ t (d₂ t)⟫_ℝ) MeasureTheory.volume t₀ tt)
    (hiF₁ : IntervalIntegrable (fun t ↦ ⟪lamF t, fuF t (d₁ t)⟫_ℝ) MeasureTheory.volume tt tf)
    (hiF₂ : IntervalIntegrable (fun t ↦ ⟪lamF t, fuF t (d₂ t)⟫_ℝ) MeasureTheory.volume tt tf) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf (d₁ + d₂) =
      hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d₁ +
        hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d₂ := by
  simp only [hybridDirectionalDeriv_apply, Pi.add_apply, map_add, inner_add_right]
  rw [intervalIntegral.integral_add hi₁₁ hi₁₂, intervalIntegral.integral_add hiF₁ hiF₂]
  ring

/-- Additivity of `hybridDirectionalDeriv` from `ContinuousOn` hypotheses on `[t₀, t_t]` and
`[t_t, t_f]`. -/
theorem hybridDirectionalDeriv_add_of_continuousOn {n m : ℕ}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)}
    {fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {t₀ tt tf : ℝ} {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht0 : t₀ ≤ tt) (htf : tt ≤ tf)
    (hc₁₁ : ContinuousOn (fun t ↦ ⟪lamF t, fu₁ t (d₁ t)⟫_ℝ) (Set.Icc t₀ tt))
    (hc₁₂ : ContinuousOn (fun t ↦ ⟪lamF t, fu₁ t (d₂ t)⟫_ℝ) (Set.Icc t₀ tt))
    (hcF₁ : ContinuousOn (fun t ↦ ⟪lamF t, fuF t (d₁ t)⟫_ℝ) (Set.Icc tt tf))
    (hcF₂ : ContinuousOn (fun t ↦ ⟪lamF t, fuF t (d₂ t)⟫_ℝ) (Set.Icc tt tf)) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf (d₁ + d₂) =
      hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d₁ +
        hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d₂ :=
  hybridDirectionalDeriv_add
    (hc₁₁.intervalIntegrable_of_Icc ht0)
    (hc₁₂.intervalIntegrable_of_Icc ht0)
    (hcF₁.intervalIntegrable_of_Icc htf)
    (hcF₂.intervalIntegrable_of_Icc htf)

theorem hybridDirectionalDeriv_sub {n m : ℕ}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)}
    {fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {t₀ tt tf : ℝ} {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hi₁₁ : IntervalIntegrable (fun t ↦ ⟪lamF t, fu₁ t (d₁ t)⟫_ℝ) MeasureTheory.volume t₀ tt)
    (hi₁₂ : IntervalIntegrable (fun t ↦ ⟪lamF t, fu₁ t (d₂ t)⟫_ℝ) MeasureTheory.volume t₀ tt)
    (hiF₁ : IntervalIntegrable (fun t ↦ ⟪lamF t, fuF t (d₁ t)⟫_ℝ) MeasureTheory.volume tt tf)
    (hiF₂ : IntervalIntegrable (fun t ↦ ⟪lamF t, fuF t (d₂ t)⟫_ℝ) MeasureTheory.volume tt tf) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf (d₁ - d₂) =
      hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d₁ -
        hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d₂ := by
  have hneg₁ : IntervalIntegrable (fun t ↦ ⟪lamF t, fu₁ t ((-d₂) t)⟫_ℝ)
      MeasureTheory.volume t₀ tt := by
    simp only [Pi.neg_apply, map_neg, inner_neg_right]
    exact hi₁₂.neg
  have hnegF : IntervalIntegrable (fun t ↦ ⟪lamF t, fuF t ((-d₂) t)⟫_ℝ)
      MeasureTheory.volume tt tf := by
    simp only [Pi.neg_apply, map_neg, inner_neg_right]
    exact hiF₂.neg
  rw [sub_eq_add_neg, hybridDirectionalDeriv_add hi₁₁ hneg₁ hiF₁ hnegF,
    hybridDirectionalDeriv_neg, ← sub_eq_add_neg]

/-- Adjoint-operator representation of `hybridDirectionalDeriv`, displaying the `L²`-gradient
components `-(f¹)_u(t)^T λ_f(t)` and `-(f_F)_u(t)^T λ_f(t)`. -/
theorem hybridDirectionalDeriv_adjoint {n m : ℕ}
    (lamF : ℝ → EuclideanSpace ℝ (Fin n))
    (fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t₀ tt tf : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin m)) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d =
      -(∫ t in t₀..tt, ⟪(fu₁ t).adjoint (lamF t), d t⟫_ℝ) -
        (∫ t in tt..tf, ⟪(fuF t).adjoint (lamF t), d t⟫_ℝ) := by
  simp only [hybridDirectionalDeriv_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Piecewise integral representation of `hybridDirectionalDeriv` over `[t₀, t_f]` when
`t₀ ≤ t_t ≤ t_f`. -/
theorem hybridDirectionalDeriv_eq_neg_integral_piecewise {n m : ℕ}
    {lamF : ℝ → EuclideanSpace ℝ (Fin n)}
    {fu₁ fuF : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {t₀ tt tf : ℝ} {d : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht0 : t₀ ≤ tt) (htf : tt ≤ tf)
    (hi₁ : IntervalIntegrable (fun t ↦ ⟪lamF t, fu₁ t (d t)⟫_ℝ) MeasureTheory.volume t₀ tt)
    (hiF : IntervalIntegrable (fun t ↦ ⟪lamF t, fuF t (d t)⟫_ℝ) MeasureTheory.volume tt tf) :
    hybridDirectionalDeriv lamF fu₁ fuF t₀ tt tf d =
      -(∫ t in t₀..tf,
        if t < tt then ⟪lamF t, fu₁ t (d t)⟫_ℝ else ⟪lamF t, fuF t (d t)⟫_ℝ) := by
  let p : ℝ → ℝ := fun t ↦
    if t < tt then ⟪lamF t, fu₁ t (d t)⟫_ℝ else ⟪lamF t, fuF t (d t)⟫_ℝ
  have hEq₁ : Set.EqOn (fun t ↦ ⟪lamF t, fu₁ t (d t)⟫_ℝ) p (Set.Ioo t₀ tt) := by
    intro t ht
    exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.2).elim).symm
  have hEq₂ : Set.EqOn (fun t ↦ ⟪lamF t, fuF t (d t)⟫_ℝ) p (Set.Ioo tt tf) := by
    intro t ht
    exact (ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht.1.le hlt).elim).symm
  have hcongr₁ : (∫ t in t₀..tt, ⟪lamF t, fu₁ t (d t)⟫_ℝ) = ∫ t in t₀..tt, p t :=
    intervalIntegral.integral_congr_Ioo_of_le ht0 hEq₁
  have hcongr₂ : (∫ t in tt..tf, ⟪lamF t, fuF t (d t)⟫_ℝ) = ∫ t in tt..tf, p t :=
    intervalIntegral.integral_congr_Ioo_of_le htf hEq₂
  have hpi₁ : IntervalIntegrable p MeasureTheory.volume t₀ tt :=
    hi₁.congr_uIoo (Set.uIoo_of_le ht0 ▸ hEq₁)
  have hpi₂ : IntervalIntegrable p MeasureTheory.volume tt tf :=
    hiF.congr_uIoo (Set.uIoo_of_le htf ▸ hEq₂)
  rw [hybridDirectionalDeriv_apply, hcongr₁, hcongr₂, sub_eq_add_neg, ← neg_add,
    intervalIntegral.integral_add_adjacent_intervals hpi₁ hpi₂]

end PreSwitchingAndGradient

/-! ### 6. Concrete Two-Dimensional Hybrid Adjoint Witness -/

section ConcreteWitness

private theorem witnessDf1_adjoint_apply (w : EuclideanSpace ℝ (Fin 2)) :
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).adjoint w = !₂[w 1, 0] := by
  ext i
  have hi := EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).adjoint w)
  simp only [one_mul, RCLike.conj_to_real] at hi
  rw [← hi, ContinuousLinearMap.adjoint_inner_left]
  fin_cases i
  · simp [PiLp.inner_apply]
  · simp

private theorem witnessDfF_adjoint_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).adjoint w = !₂[w 1 / 2, 0] := by
  ext i
  have hi := EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1
    ((((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).adjoint w)
  simp only [one_mul, RCLike.conj_to_real] at hi
  rw [← hi, ContinuousLinearMap.adjoint_inner_left]
  fin_cases i
  · simp [PiLp.inner_apply, div_eq_inv_mul]
  · simp

private theorem gradVec_proj_zero :
    gradVec (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) = !₂[1, 0] := by
  ext i
  have hi := EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1
    (gradVec (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
  simp only [one_mul, RCLike.conj_to_real] at hi
  rw [← hi, inner_gradVec_left]
  fin_cases i <;> simp

/-- Non-degenerate two-dimensional hybrid optimal control adjoint witness on
`EuclideanSpace ℝ (Fin 2)` (`t₀ = 0, t_t = 1, t_f = 2`, `g(x) = x₀`, `f¹(x, u) = (1, u + x₀)`,
`f²(x, u) = (-1, 0)`, `φ(x) = x₀ + x₁`): verifies the hybrid ODE-to-sliding-DAE trajectory,
attracting sliding and `z ≡ 0` on `(1, 2)`, consistent terminal values
`(λ_f(2), λ_g(2), ν₁) = ((0, -1), -1/2, 1)`, adjoint sliding DAE on `(1, 2]`, transition jump
`(λ_f(1^-), π) = ((u₀/2, -1), -u₀/2)`, pre-switching adjoint ODE on `[0, 1)`, and exact
directional derivative `hybridDirectionalDeriv = (3 / 2) * d₀`. -/
theorem twoDim_hybridAdjoint_witness (u₀ d₀ : ℝ) :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let gx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun _ ↦ EuclideanSpace.proj (0 : Fin 2)
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x w ↦ !₂[1, w + x 0]
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[-1, 0]
    let u : ℝ → ℝ := fun _ ↦ u₀
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ 1 then !₂[t - 1, u₀ * t + (t - 1) ^ 2 / 2 - 1 / 2]
      else !₂[0, (u₀ - 1 / 2) + (u₀ / 2) * (t - 1)]
    let lamF : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t < 1 then !₂[u₀ / 2 + (t - 1), -1] else !₂[0, -1]
    let lamG : ℝ → ℝ := fun _ ↦ -1 / 2
    let phiGrad : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let df₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
    let dfF : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
    let fu₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
    let fuF : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
    IsHybridODEToSlidingTrajectory g gx f₁ f₂ u 0 1 2 x (fun _ ↦ 0) ∧
      (∀ t ∈ Set.Ioo (1 : ℝ) 2,
        IsAttractingSliding (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t)) ∧
        (0 : ℝ) = 0 ∧
        HasDerivAt x
          (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t))) t) ∧
      IsTerminalAdjointConsistency (gx (x 2)) 0 phiGrad dfF 0
        (!₂[0, -1]) (-1 / 2) 1 ∧
      IsAdjointSlidingDAE gx (fun _ ↦ dfF) (fun _ ↦ 0) 1 2 x lamF lamG ∧
      IsTransitionAdjointJump (gx (x 1)) (f₁ (x 1) (u 1))
        (filippovVectorField (gx (x 1)).toLinearMap (f₁ (x 1) (u 1)) (f₂ (x 1) (u 1)))
        0 (g (x 1)) (gx (x 1)) (!₂[0, -1]) (-1 / 2) (!₂[u₀ / 2, -1]) (-u₀ / 2) ∧
      IsPreSwitchingAdjointODE (fun _ ↦ df₁) 0 1 lamF ∧
      hybridDirectionalDeriv lamF (fun _ ↦ fu₁) (fun _ ↦ fuF)
        0 1 2 (fun _ ↦ !₂[d₀]) = (3 / 2 : ℝ) * d₀ := by
  dsimp only
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let gx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun _ ↦ EuclideanSpace.proj (0 : Fin 2)
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x w ↦ !₂[1, w + x 0]
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[-1, 0]
  let u : ℝ → ℝ := fun _ ↦ u₀
  let xL : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    !₂[t - 1, u₀ * t + (t - 1) ^ 2 / 2 - 1 / 2]
  let xR : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    !₂[0, (u₀ - 1 / 2) + (u₀ / 2) * (t - 1)]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t ≤ 1 then xL t else xR t
  let lamFL : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[u₀ / 2 + (t - 1), -1]
  let lamF : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t < 1 then lamFL t else !₂[0, -1]
  let lamG : ℝ → ℝ := fun _ ↦ -1 / 2
  let df₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  let dfF : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  let fu₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  let fuF : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have hxL_cont : Continuous xL := by
    refine e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous (fun t : ℝ ↦ t - 1)
      fun_prop
    · change Continuous (fun t : ℝ ↦ u₀ * t + (t - 1) ^ 2 / 2 - 1 / 2)
      fun_prop
  have hxR_cont : Continuous xR := by
    refine e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous (fun _ : ℝ ↦ (0 : ℝ))
      fun_prop
    · change Continuous (fun t : ℝ ↦ (u₀ - 1 / 2) + (u₀ / 2) * (t - 1))
      fun_prop
  have hx_cont : Continuous x := by
    refine Continuous.if_le hxL_cont hxR_cont continuous_id continuous_const fun t ht ↦ ?_
    have hte : t = 1 := ht
    subst hte
    ext i
    fin_cases i <;> simp [xL, xR]
  have hxL_deriv : ∀ t : ℝ, HasDerivAt xL (!₂[1, u₀ + (t - 1)]) t := by
    intro t
    have hpi : HasDerivAt (fun s i ↦ xL s i) (fun i ↦ (!₂[1, u₀ + (t - 1)] :
        EuclideanSpace ℝ (Fin 2)) i) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [xL] using (hasDerivAt_id t).sub_const (1 : ℝ)
      · have h1 : HasDerivAt (fun s : ℝ ↦ u₀ * s) u₀ t := by
          simpa using (hasDerivAt_id t).const_mul u₀
        have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (t - 1) t := by
          have hp := ((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2
          simpa using hp.div_const (2 : ℝ)
        simpa [xL] using (h1.add h2).sub_const (1 / 2 : ℝ)
    exact e.symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hxR_deriv : ∀ t : ℝ, HasDerivAt xR (!₂[0, u₀ / 2]) t := by
    intro t
    have hpi : HasDerivAt (fun s i ↦ xR s i) (fun i ↦ (!₂[0, u₀ / 2] :
        EuclideanSpace ℝ (Fin 2)) i) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [xR] using hasDerivAt_const t (0 : ℝ)
      · have h1 : HasDerivAt (fun s : ℝ ↦ (u₀ / 2) * (s - 1)) (u₀ / 2) t := by
          simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (u₀ / 2)
        simpa [xR] using h1.const_add (u₀ - 1 / 2)
    exact e.symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hg_fderiv : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt g (gx z) z := by
    intro z
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hgx_ne : ∀ z : EuclideanSpace ℝ (Fin 2), gx z ≠ 0 := by
    intro z h0
    have h := DFunLike.congr_fun h0 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    simp [gx] at h
  have hsliding_att : ∀ t ∈ Set.Ioi (1 : ℝ),
      IsAttractingSliding (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t)) := by
    intro t ht
    rw [isAttractingSliding_iff]
    simp only [ContinuousLinearMap.coe_coe, gx, EuclideanSpace.coe_proj, f₁, f₂]
    norm_num
  have hfil_val : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 = 0 →
      filippovVectorField (gx z).toLinearMap (f₁ z u₀) (f₂ z u₀) = !₂[0, u₀ / 2] := by
    intro z hz0
    have hg1 : (gx z).toLinearMap (f₁ z u₀) = 1 := by simp [gx, f₁]
    have hg2 : (gx z).toLinearMap (f₂ z u₀) = -1 := by simp [gx, f₂]
    have hsub : (gx z).toLinearMap (f₁ z u₀ - f₂ z u₀) = 2 := by
      rw [map_sub, hg1, hg2]
      norm_num
    have halpha : filippovAlpha (gx z).toLinearMap (f₁ z u₀) (f₂ z u₀) = 1 / 2 := by
      rw [filippovAlpha_def, hg1, hsub]
    rw [filippovVectorField_def, halpha]
    ext i
    fin_cases i
    · simp [f₁, f₂]; ring
    · simp [f₁, f₂, hz0]; ring
  have hx_pre : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt x (f₁ (x t) (u t)) t := by
    intro t ht
    have hev : x =ᶠ[nhds t] xL := by
      filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hs.le).elim
    have hxt0 : (x t) 0 = t - 1 := by
      have hle : t ≤ 1 := ht.2.le
      simp [x, xL, hle]
    have hf1 : f₁ (x t) (u t) = !₂[1, u₀ + (t - 1)] := by
      simp [f₁, u, hxt0]
    rw [hf1]
    exact (hxL_deriv t).congr_of_eventuallyEq hev
  have hdae_sol : IsSlidingDAESolution g gx f₁ f₂ u (Set.Ioc 1 2) x (fun _ ↦ 0) := by
    intro t ht
    have hgt : 1 < t := ht.1
    have hxt0 : (x t) 0 = 0 := by
      have hnot : ¬ t ≤ 1 := not_le.mpr hgt
      simp [x, xR, hnot]
    refine ⟨by simp [g, hxt0], ?_⟩
    have hev : x =ᶠ[nhds t] xR := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hs hle).elim
    rw [zero_smul, add_zero, hfil_val (x t) hxt0]
    exact (hxR_deriv t).congr_of_eventuallyEq hev
  have htraj : IsHybridODEToSlidingTrajectory g gx f₁ f₂ u 0 1 2 x (fun _ ↦ 0) := by
    refine ⟨by norm_num, by norm_num, hx_cont.continuousOn, hx_pre, ?_, hdae_sol⟩
    simp [g, x, xL]
  have hmult_Ioo : ∀ t ∈ Set.Ioo (1 : ℝ) 2,
      IsAttractingSliding (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t)) ∧
      (0 : ℝ) = 0 ∧
      HasDerivAt x
        (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t))) t := by
    intro t ht
    have hatt := hsliding_att t ht.1
    have hres := htraj.sliding_multiplier_eq_zero_on_Ioo ht (hg_fderiv (x t)) (hgx_ne (x t))
      hatt.map_ne
    exact ⟨hatt, rfl, hres.2⟩
  have hterm : IsTerminalAdjointConsistency (gx (x 2)) 0 (!₂[1, 1]) dfF 0
      (!₂[0, -1]) (-1 / 2) 1 := by
    rw [isTerminalAdjointConsistency_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [show gx (x 2) = EuclideanSpace.proj (0 : Fin 2) from rfl, gradVec_proj_zero]
      ext i
      fin_cases i <;> simp
    · simp [gx]
    · rw [show gx (x 2) = EuclideanSpace.proj (0 : Fin 2) from rfl, gradVec_proj_zero]
      dsimp only [dfF]
      rw [witnessDfF_adjoint_apply]
      simp
  have hadj_dae : IsAdjointSlidingDAE gx (fun _ ↦ dfF) (fun _ ↦ 0) 1 2 x lamF lamG := by
    intro t ht
    have hgt : 1 < t := ht.1
    have hnot : ¬ t < 1 := not_lt.mpr hgt.le
    have hlam_val : lamF t = !₂[0, -1] := ite_eq_right_iff.mpr fun hlt ↦ (hnot hlt).elim
    have hev : lamF =ᶠ[nhds t] fun _ ↦ !₂[0, -1] := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hs.le hlt).elim
    refine ⟨?_, ?_⟩
    · have hder : HasDerivAt lamF 0 t := (hasDerivAt_const t _).congr_of_eventuallyEq hev
      have hrhs : -(dfF.adjoint (lamF t)) -
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint (lamF t) +
          lamG t • gradVec (gx (x t)) = 0 := by
        rw [hlam_val, show gx (x t) = EuclideanSpace.proj (0 : Fin 2) from rfl, gradVec_proj_zero]
        dsimp only [dfF]
        rw [witnessDfF_adjoint_apply]
        ext i
        fin_cases i <;> simp [lamG]
      rwa [hrhs]
    · simp [gx, hlam_val]
  have hjump : IsTransitionAdjointJump (gx (x 1)) (f₁ (x 1) (u 1))
      (filippovVectorField (gx (x 1)).toLinearMap (f₁ (x 1) (u 1)) (f₂ (x 1) (u 1)))
      0 (g (x 1)) (gx (x 1)) (!₂[0, -1]) (-1 / 2) (!₂[u₀ / 2, -1]) (-u₀ / 2) := by
    have hx10 : (x 1) 0 = 0 := by simp [x, xL]
    have hg10 : g (x 1) = 0 := hx10
    rw [isTransitionAdjointJump_iff, hfil_val (x 1) hx10, hg10]
    refine ⟨?_, ?_⟩
    · rw [show gx (x 1) = EuclideanSpace.proj (0 : Fin 2) from rfl, gradVec_proj_zero]
      ext i
      fin_cases i <;> simp
      ring
    · simp [f₁, u, hx10, PiLp.inner_apply]
      ring
  have hpre_adj : IsPreSwitchingAdjointODE (fun _ ↦ df₁) 0 1 lamF := by
    intro t ht
    have hlt : t < 1 := ht.2
    have hev : lamF =ᶠ[nhds t] lamFL := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hs).elim
    have hlamL_der : HasDerivAt lamFL (!₂[1, 0]) t := by
      have hpi : HasDerivAt (fun s i ↦ lamFL s i) (fun i ↦ (!₂[1, 0] :
          EuclideanSpace ℝ (Fin 2)) i) t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · have h1 := ((hasDerivAt_id t).sub_const (1 : ℝ)).const_add (u₀ / 2)
          simpa [lamFL] using h1
        · simpa [lamFL] using hasDerivAt_const t (-1 : ℝ)
      exact e.symm.hasFDerivAt.comp_hasDerivAt t hpi
    have hlam_val : lamF t = !₂[u₀ / 2 + (t - 1), -1] :=
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt).elim
    have hrhs : -(df₁.adjoint (lamF t)) = !₂[1, 0] := by
      rw [hlam_val]
      dsimp only [df₁]
      rw [witnessDf1_adjoint_apply]
      ext i
      fin_cases i <;> simp
    rw [hrhs]
    exact hlamL_der.congr_of_eventuallyEq hev
  have hgrad : hybridDirectionalDeriv lamF (fun _ ↦ fu₁) (fun _ ↦ fuF)
      0 1 2 (fun _ ↦ !₂[d₀]) = (3 / 2 : ℝ) * d₀ := by
    have hEq₁ : Set.EqOn (fun t ↦ ⟪lamF t, fu₁ (!₂[d₀])⟫_ℝ) (fun _ ↦ -d₀)
        (Set.Ioo 0 1) := by
      intro t ht
      have hlam_val : lamF t = !₂[u₀ / 2 + (t - 1), -1] :=
        ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.2).elim
      dsimp only
      rw [hlam_val]
      simp [fu₁, PiLp.inner_apply]
    have hEq₂ : Set.EqOn (fun t ↦ ⟪lamF t, fuF (!₂[d₀])⟫_ℝ) (fun _ ↦ -d₀ / 2)
        (Set.Ioo 1 2) := by
      intro t ht
      have hlam_val : lamF t = !₂[0, -1] :=
        ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht.1.le hlt).elim
      dsimp only
      rw [hlam_val]
      simp [fuF, PiLp.inner_apply, div_eq_inv_mul]
    have hi₁ := intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume)
      (by norm_num : (0 : ℝ) ≤ 1) hEq₁
    have hi₂ := intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume)
      (by norm_num : (1 : ℝ) ≤ 2) hEq₂
    rw [hybridDirectionalDeriv_apply, hi₁, hi₂, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    norm_num
    ring
  exact ⟨htraj, hmult_Ioo, hterm, hadj_dae, hjump, hpre_adj, hgrad⟩

end ConcreteWitness

end Papers.arxiv_2101_05829
