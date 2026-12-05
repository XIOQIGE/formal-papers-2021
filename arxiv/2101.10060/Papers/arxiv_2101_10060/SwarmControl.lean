module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_10060.VectorCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum PDE Control and Damped-Wave Stability for Robotic Swarms

This module formalizes Section VI-A of Denis Nikitin, Carlos Canudas-de-Wit, and Paolo Frasca,
*"A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round Trip"*
(`arXiv:2101.10060v1`, `ODE_to_PDE_paper.tex`, lines 1183–1235),
under standard Lean axioms. Distributed stencil discretization, ghost-agent boundary conditions,
and the 3D window-maneuver witness follow in `SwarmDiscretization.lean`.

## Main Definitions and Results

* `IsSwarmOde`, `IsControlledSwarmPde`, `swarmPde_of_continuation`, `IsDesiredDensityPde`:
  double-integrator robotic swarm ODE dynamics, Eulerian controlled density-velocity PDE system,
  Lagrangian-to-Eulerian continuation via `lemma1_det_jacobian_transport`, and single-integrator
  desired reference transport PDE.
* `swarm_flow_timeDeriv`, `desired_flow_timeDeriv`, `densityDeviation`,
  `openLoop_densityDeviation_secondDeriv`: momentum-flux time derivatives and exact open-loop
  second-order PDE for the density deviation $\tilde\rho = \rho - \rho_d$.
* `continuousSwarmControl`, `continuousSwarmControl_eq_operatorForm`,
  `closedLoop_densityDeviation_dampedWave_nhds`, `closedLoop_densityDeviation_dampedWave`:
  nonlinear feedback cancelling convective terms and transforming the closed-loop density
  deviation into the multidimensional damped wave equation
  $\partial_t^2 \tilde\rho = -\alpha \partial_t \tilde\rho + \beta \Delta \tilde\rho$.
* `dampedWaveEnergy1D`, `deriv_dampedWaveEnergy1D`, `dampedWaveEnergy1D_dissipation`:
  energy functional and exact boundary-value dissipation law
  $\dot E(t) = -\alpha \int_a^b (\partial_t w)^2\,dx \le 0$ under homogeneous Dirichlet boundary
  conditions.

## Source Correspondence

* Section VI-A (`ODE_to_PDE_paper.tex`, lines 1191–1235): `\label{Drones_ODE}`,
  `\label{Drones_PDE}`, `\label{Drones_des}`, flow equations (lines 1214–1219), open-loop
  second-order deviation equation (lines 1220–1223), `\label{Drones_control_continuous}`,
  `\label{Drones_wave}`, and Dirichlet damped-wave stability (line 1234).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10060

open scoped Matrix Topology Interval

variable {n : ℕ}

/-! ### Section VI-A: Swarm Continuation, Flow Equations, and Closed-Loop Damped Wave -/

/-- Double-integrator multi-agent dynamics `ẋ_i = v_i`, `v̇_i = τ_i` indexed by `ℤ^n`. -/
structure IsSwarmOde (x v τ : (Fin n → ℤ) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop where
  pos_deriv : ∀ i t, deriv (x i) t = v i t
  vel_deriv : ∀ i t, deriv (v i) t = τ i t

theorem IsSwarmOde.pos_secondDeriv {x v τ : (Fin n → ℤ) → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsSwarmOde x v τ) (i : Fin n → ℤ) (t : ℝ) : iteratedDeriv 2 (x i) t = τ i t := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (x i) = v i from funext (h.pos_deriv i), h.vel_deriv i t]

/-- Controlled Eulerian swarm PDE system coupling mass conservation `∂_t ρ = -∇ · (ρ u)` and
convective momentum balance `∂_t u = -(∂_x u) u + τ`. -/
structure IsControlledSwarmPde (ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u τ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop where
  mass_eq : ∀ x t, deriv (fun s ↦ ρ x s) t = -divX (fun y ↦ ρ y t • u y t) x
  vel_eq : ∀ x t i, deriv (fun s ↦ (u x s).ofLp i) t =
    -(matVecApply (jacobianX (fun y ↦ u y t) x) (u x t)).ofLp i + (τ x t).ofLp i

theorem IsControlledSwarmPde.vel_eq_euclid {ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u τ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsControlledSwarmPde ρ u τ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t) :
    deriv (fun s ↦ u x s) t = -matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) + τ x t := by
  ext i
  have hproj : deriv (fun s ↦ (u x s).ofLp i) t = (deriv (fun s ↦ u x s) t).ofLp i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
  rw [← hproj, h.vel_eq x t i, PiLp.add_apply, PiLp.neg_apply]

private theorem matVecApply_sub_left (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matVecApply (A - B) v = matVecApply A v - matVecApply B v := by
  ext i; simp [Matrix.sub_apply, Finset.sum_sub_distrib, sub_mul]

private theorem fderiv_uncurry_split_swarm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → F} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (x, t)) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (Function.uncurry Φ) (x, t) (v, 1) =
      fderiv ℝ (fun y ↦ Φ y t) x v + deriv (fun s ↦ Φ x s) t := by
  have hx_emb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hx := hΦ.hasFDerivAt.comp x hx_emb
  change HasFDerivAt (fun y ↦ Φ y t) _ x at hx
  have ht := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) t hΦ.hasFDerivAt
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  change HasDerivAt (fun s ↦ Φ x s) (fderiv ℝ (Function.uncurry Φ) (x, t) (0, 1)) t at ht
  rw [congrArg (fun L ↦ L v) hx.fderiv, ht.deriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ← map_add]
  congr 1; ext <;> simp

private theorem mixed_space_time_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x v : E) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ g (y, s)) x v)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ g (y, s)) t) x v) t := by
  have hfg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  let ev : (E × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v, 0)
  let et : (E × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hgx : (fun s ↦ fderiv ℝ (fun y ↦ g (y, s)) x v) = fun s ↦ fderiv ℝ g (x, s) (v, 0) :=
    funext fun s ↦ by
      have hemb : HasFDerivAt (fun y : E ↦ (y, s)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
      have hc := (hg.differentiable (by norm_num) (x, s)).hasFDerivAt.comp x hemb
      change HasFDerivAt (fun y ↦ g (y, s)) _ x at hc
      exact congrArg (fun L ↦ L v) hc.fderiv
  have hgt : (fun y ↦ deriv (fun s ↦ g (y, s)) t) = fun y ↦ fderiv ℝ g (y, t) (0, 1) :=
    funext fun y ↦ by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (y, s)) t
        (hg.differentiable (by norm_num) (y, t)).hasFDerivAt
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))
      change HasDerivAt (fun s ↦ g (y, s)) (fderiv ℝ g (y, t) (0, 1)) t at hc
      exact hc.deriv
  have hlhs := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) t
    (ev.hasFDerivAt.comp (x, t) (hfg (x, t)).hasFDerivAt)
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  change HasDerivAt (fun s ↦ fderiv ℝ g (x, s) (v, 0))
    ((fderiv ℝ (fderiv ℝ g) (x, t) (0, 1)) (v, 0)) t at hlhs
  have hx_emb : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hrhs_fd := (et.hasFDerivAt.comp (x, t) (hfg (x, t)).hasFDerivAt).comp x hx_emb
  change HasFDerivAt (fun y ↦ fderiv ℝ g (y, t) (0, 1)) _ x at hrhs_fd
  have hsymm : (fderiv ℝ (fderiv ℝ g) (x, t) (0, 1)) (v, 0) =
      fderiv ℝ (fun y ↦ fderiv ℝ g (y, t) (0, 1)) x v := by
    rw [congrArg (fun L ↦ L v) hrhs_fd.fderiv]
    exact (hg.contDiffAt.isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])).eq (0, 1) (v, 0)
  rw [hgx, hgt, ← hsymm]
  exact hlhs

private theorem deriv_time_partialDerivX_comm_swarm {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (k : Fin n) :
    HasDerivAt (fun s ↦ partialDerivX k (fun y ↦ g (y, s)) x)
      (partialDerivX k (fun y ↦ deriv (fun s ↦ g (y, s)) t) x) t := by
  simpa only [partialDerivX_def] using mixed_space_time_comm hg x (euclidBasis k) t

private theorem divX_congr_nhds {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) : divX u x = divX v x := by
  rw [divX_def, divX_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (fun y ↦ (u y).ofLp k) =ᶠ[𝓝 x] (fun y ↦ (v y).ofLp k) :=
    h.mono fun y hy ↦ congrArg (fun w ↦ w.ofLp k) hy
  rw [partialDerivX_def, partialDerivX_def, hk.fderiv_eq]

/-- Continuation theorem deriving `IsControlledSwarmPde` from Lagrangian double-integrator
continuum trajectories `∂_t x(m, t) = v(m, t)`, `∂_t v(m, t) = τ_lag(m, t)` and inverse index map
`M(x, t)` with `ρ = det(∂_x M)`, `u(x, t) = v(M(x, t), t)`, and `τ(x, t) = τ_lag(M(x, t), t)`. -/
theorem swarmPde_of_continuation
    {posMap indexMap velMap ctrlMap u τ :
      EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hM : ContDiff ℝ 2 (Function.uncurry indexMap))
    (hv : ContDiff ℝ 1 (Function.uncurry velMap))
    (hx_t : ∀ m t, DifferentiableAt ℝ (fun s ↦ posMap m s) t)
    (hinv_x : ∀ y t, posMap (indexMap y t) t = y)
    (hinv_m : ∀ m t, indexMap (posMap m t) t = m)
    (hpos_vel : ∀ m t, deriv (fun s ↦ posMap m s) t = velMap m t)
    (hvel_ctrl : ∀ m t, deriv (fun s ↦ velMap m s) t = ctrlMap m t)
    (hρ : ∀ x t, ρ x t = (jacobianX (fun y ↦ indexMap y t) x).det)
    (hu : ∀ x t, u x t = velMap (indexMap x t) t)
    (hτ : ∀ x t, τ x t = ctrlMap (indexMap x t) t) :
    IsControlledSwarmPde ρ u τ := by
  have hM_diff : Differentiable ℝ (Function.uncurry indexMap) := hM.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ (Function.uncurry velMap) := hv.differentiable one_ne_zero
  have hM_x : ∀ x t, DifferentiableAt ℝ (fun y ↦ indexMap y t) x := fun x t ↦
    (hM.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  have hM_pde : ∀ x t, deriv (fun s ↦ indexMap x s) t =
      -matVecApply (jacobianX (fun y ↦ indexMap y t) x) (u x t) := fun x t ↦ by
    let m := indexMap x t
    have hγ := (hx_t m t).hasDerivAt.prodMk (hasDerivAt_id' t)
    have hM_pt : DifferentiableAt ℝ (Function.uncurry indexMap) (posMap m t, t) := by
      simpa [m, hinv_x x t] using hM_diff (x, t)
    have hcomp := (HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (posMap m s, s)) t
      hM_pt.hasFDerivAt hγ).deriv
    have hconst : (Function.uncurry indexMap ∘ fun s : ℝ ↦ (posMap m s, s)) = fun _ ↦ m :=
      funext fun s ↦ hinv_m m s
    rw [hconst, deriv_const, hinv_x x t, fderiv_uncurry_split_swarm (hM_diff (x, t)),
      ← matVecApply_jacobianX (hM_x x t), hpos_vel m t, ← hu x t, add_comm] at hcomp
    exact eq_neg_of_add_eq_zero_left hcomp.symm
  refine ⟨fun x t ↦ ?_, fun x t i ↦ ?_⟩
  · have hM_x_c2 : ContDiff ℝ 2 (fun y ↦ indexMap y t) :=
      hM.comp (contDiff_id.prodMk contDiff_const)
    have hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x := by
      rw [show (fun y ↦ u y t) = fun y ↦ Function.uncurry velMap (indexMap y t, t) from
        funext fun y ↦ hu y t]
      have hc := (hv_diff (indexMap x t, t)).hasFDerivAt.comp x
        ((hM_x x t).hasFDerivAt.prodMk (hasFDerivAt_const t x))
      exact hc.differentiableAt
    have hJ_hd : ∀ r k, HasDerivAt (fun s ↦ jacobianX (fun z ↦ indexMap z s) x r k)
        (-partialDerivX k
          (fun y ↦ (matVecApply (jacobianX (fun z ↦ indexMap z t) y) (u y t)).ofLp r) x) t := by
      intro r k
      let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ (indexMap p.1 p.2).ofLp r
      have hg : ContDiff ℝ 2 g := (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp hM
      have hcomm := deriv_time_partialDerivX_comm_swarm hg x t k
      have hcoord : (fun y ↦ deriv (fun s ↦ g (y, s)) t) =
          fun y ↦ -(matVecApply (jacobianX (fun z ↦ indexMap z t) y) (u y t)).ofLp r :=
        funext fun y ↦ by
          have hM_t_y : DifferentiableAt ℝ (fun s ↦ indexMap y s) t :=
            (hM.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
          have hproj := (HasFDerivAt.comp_hasDerivAt (f := fun s ↦ indexMap y s) t
            (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt hM_t_y.hasDerivAt).deriv
          change deriv (fun s ↦ (indexMap y s).ofLp r) t =
            (deriv (fun s ↦ indexMap y s) t).ofLp r at hproj
          rw [hproj, hM_pde y t, PiLp.neg_apply]
      rw [hcoord, partialDerivX_neg] at hcomm
      simpa only [jacobianX_apply] using hcomm
    have htr := lemma1_det_jacobian_transport x t hM_x_c2 hu_x
      (fun r k ↦ (hJ_hd r k).differentiableAt) (fun r k ↦ (hJ_hd r k).deriv)
    simpa only [← hρ] using htr
  · have hM_t : DifferentiableAt ℝ (fun s ↦ indexMap x s) t :=
      (hM.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
    have hγ := hM_t.hasDerivAt.prodMk (hasDerivAt_id' t)
    have hu_hd : HasDerivAt (fun s ↦ u x s)
        (fderiv ℝ (Function.uncurry velMap) (indexMap x t, t)
          (deriv (fun s ↦ indexMap x s) t, 1)) t := by
      rw [show (fun s ↦ u x s) = Function.uncurry velMap ∘ fun s : ℝ ↦ (indexMap x s, s) from
        funext fun s ↦ hu x s]
      exact HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (indexMap x s, s)) t
        (hv_diff (indexMap x t, t)).hasFDerivAt hγ
    have hv_m : DifferentiableAt ℝ (fun m ↦ velMap m t) (indexMap x t) :=
      (hv.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero (indexMap x t)
    have hu_jac : jacobianX (fun y ↦ u y t) x =
        jacobianX (fun m ↦ velMap m t) (indexMap x t) * jacobianX (fun y ↦ indexMap y t) x := by
      rw [show (fun y ↦ u y t) = fun y ↦ velMap (indexMap y t) t from funext fun y ↦ hu y t]
      exact jacobianX_comp hv_m (hM_x x t)
    have hvec : deriv (fun s ↦ u x s) t =
        -matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) + τ x t := by
      rw [hu_hd.deriv, fderiv_uncurry_split_swarm (hv_diff (indexMap x t, t)),
        ← matVecApply_jacobianX hv_m, hM_pde x t, matVecApply_neg, ← matVecApply_mul, ← hu_jac,
        hvel_ctrl (indexMap x t) t, ← hτ x t]
    have hp := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ u x s) t
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt hu_hd.differentiableAt.hasDerivAt
    change HasDerivAt (fun s ↦ (u x s).ofLp i) ((deriv (fun s ↦ u x s) t).ofLp i) t at hp
    rw [hp.deriv, hvec, PiLp.add_apply, PiLp.neg_apply]

/-- Desired reference density PDE `∂_t ρ_d = -∇ · (ρ_d u_d)` driven by a stationary desired
velocity profile `u_d`. -/
def IsDesiredDensityPde (ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x t, deriv (fun s ↦ ρ_d x s) t = -divX (fun y ↦ ρ_d y t • u_d y) x

theorem isDesiredDensityPde_def (ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsDesiredDensityPde ρ_d u_d =
      (∀ x t, deriv (fun s ↦ ρ_d x s) t = -divX (fun y ↦ ρ_d y t • u_d y) x) := by rfl

@[simp] theorem isDesiredDensityPde_iff {ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsDesiredDensityPde ρ_d u_d ↔
      ∀ x t, deriv (fun s ↦ ρ_d x s) t = -divX (fun y ↦ ρ_d y t • u_d y) x := Iff.rfl

/-- Coordinatewise time derivative of the actual mass flux `ρ u`:
`∂_t (ρ u) = -(∇ · (ρ u)) u - ρ (∂_x u) u + ρ τ`. -/
theorem swarm_flow_timeDeriv {ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u τ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsControlledSwarmPde ρ u τ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hρ : DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t) (i : Fin n) :
    deriv (fun s ↦ (ρ x s • u x s).ofLp i) t =
      (-divX (fun y ↦ ρ y t • u y t) x • u x t -
        ρ x t • matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) +
        ρ x t • τ x t).ofLp i := by
  have hui : DifferentiableAt ℝ (fun s ↦ (u x s).ofLp i) t :=
    (differentiableAt_piLp 2).mp hu i
  change deriv (fun s ↦ ρ x s * (u x s).ofLp i) t = _
  rw [deriv_fun_mul hρ hui, h.mass_eq x t, h.vel_eq x t i]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Coordinatewise time derivative of the desired mass flux `ρ_d u_d`:
`∂_t (ρ_d u_d) = -(∇ · (ρ_d u_d)) u_d`. -/
theorem desired_flow_timeDeriv {ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hd : IsDesiredDensityPde ρ_d u_d) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hρd : DifferentiableAt ℝ (fun s ↦ ρ_d x s) t) (i : Fin n) :
    deriv (fun s ↦ (ρ_d x s • u_d x).ofLp i) t =
      (-divX (fun y ↦ ρ_d y t • u_d y) x • u_d x).ofLp i := by
  change deriv (fun s ↦ ρ_d x s * (u_d x).ofLp i) t = _
  rw [deriv_mul_const hρd, hd x t]
  simp only [PiLp.smul_apply, smul_eq_mul]

/-- Density tracking error `ρ̃(x, t) = ρ(x, t) - ρ_d(x, t)`. -/
def densityDeviation (ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ := ρ x t - ρ_d x t

theorem densityDeviation_def (ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    densityDeviation ρ ρ_d = fun x t ↦ ρ x t - ρ_d x t := by rfl

@[simp] theorem densityDeviation_apply (ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : densityDeviation ρ ρ_d x t = ρ x t - ρ_d x t := by rfl

/-- Vanishing of both `ρ` and `ρ_d` at a boundary point implies vanishing of `densityDeviation`. -/
theorem densityDeviation_zero_of_boundary_zero {ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hρ : ρ x t = 0) (hρd : ρ_d x t = 0) :
    densityDeviation ρ ρ_d x t = 0 := by simp [hρ, hρd]

/-- First time derivative of the density deviation `∂_t ρ̃ = -∇ · (ρ u) + ∇ · (ρ_d u_d)`. -/
theorem deriv_densityDeviation {ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u τ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsControlledSwarmPde ρ u τ) (hd : IsDesiredDensityPde ρ_d u_d)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hρ : DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hρd : DifferentiableAt ℝ (fun s ↦ ρ_d x s) t) :
    deriv (fun s ↦ densityDeviation ρ ρ_d x s) t =
      -divX (fun y ↦ ρ y t • u y t) x + divX (fun y ↦ ρ_d y t • u_d y) x := by
  have hsub : HasDerivAt (fun s ↦ densityDeviation ρ ρ_d x s)
      (deriv (fun s ↦ ρ x s) t - deriv (fun s ↦ ρ_d x s) t) t :=
    hρ.hasDerivAt.sub hρd.hasDerivAt
  rw [hsub.deriv, h.mass_eq x t, hd x t, sub_neg_eq_add]

/-- Open-loop second-order PDE for the density deviation `ρ̃ = ρ - ρ_d`:
`∂_t^2 ρ̃ = ∇ · [ (∇ · (ρ u)) u - (∇ · (ρ_d u_d)) u_d + ρ (∂_x u) u - ρ τ ]`. -/
theorem openLoop_densityDeviation_secondDeriv
    {ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u τ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsControlledSwarmPde ρ u τ) (hd : IsDesiredDensityPde ρ_d u_d)
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hρd : ContDiff ℝ 2 (Function.uncurry ρ_d)) (hud : ContDiff ℝ 2 u_d)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ densityDeviation ρ ρ_d x s) t =
      divX (fun y ↦
        divX (fun z ↦ ρ z t • u z t) y • u y t -
          divX (fun z ↦ ρ_d z t • u_d z) y • u_d y +
          ρ y t • matVecApply (jacobianX (fun z ↦ u z t) y) (u y t) -
          ρ y t • τ y t) x := by
  have hρ_t : ∀ y s, DifferentiableAt ℝ (fun r ↦ ρ y r) s := fun y s ↦
    ((hρ.differentiable (by norm_num) (y, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))).differentiableAt
  have hu_t : ∀ y s, DifferentiableAt ℝ (fun r ↦ u y r) s := fun y s ↦
    ((hu.differentiable (by norm_num) (y, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))).differentiableAt
  have hρd_t : ∀ y s, DifferentiableAt ℝ (fun r ↦ ρ_d y r) s := fun y s ↦
    ((hρd.differentiable (by norm_num) (y, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))).differentiableAt
  have hfirst : deriv (fun s ↦ densityDeviation ρ ρ_d x s) =
      fun s ↦ -divX (fun y ↦ ρ y s • u y s) x + divX (fun y ↦ ρ_d y s • u_d y) x :=
    funext fun s ↦ deriv_densityDeviation h hd x s (hρ_t x s) (hρd_t x s)
  let g : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun k p ↦ ρ p.1 p.2 * (u p.1 p.2).ofLp k
  let gd : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun k p ↦ ρ_d p.1 p.2 * (u_d p.1).ofLp k
  have hg_c2 : ∀ k, ContDiff ℝ 2 (g k) := fun k ↦
    hρ.mul (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).comp hu)
  have hgd_c2 : ∀ k, ContDiff ℝ 2 (gd k) := fun k ↦
    hρd.mul ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).comp hud).comp contDiff_fst)
  have hdiv_t : HasDerivAt (fun s ↦ divX (fun y ↦ ρ y s • u y s) x)
      (∑ k : Fin n, partialDerivX k (fun y ↦ deriv (fun s ↦ g k (y, s)) t) x) t := by
    simp only [divX_def]
    exact HasDerivAt.fun_sum fun k _ ↦ deriv_time_partialDerivX_comm_swarm (hg_c2 k) x t k
  have hdivd_t : HasDerivAt (fun s ↦ divX (fun y ↦ ρ_d y s • u_d y) x)
      (∑ k : Fin n, partialDerivX k (fun y ↦ deriv (fun s ↦ gd k (y, s)) t) x) t := by
    simp only [divX_def]
    exact HasDerivAt.fun_sum fun k _ ↦ deriv_time_partialDerivX_comm_swarm (hgd_c2 k) x t k
  have hcomb : HasDerivAt
      (fun s ↦ -divX (fun y ↦ ρ y s • u y s) x + divX (fun y ↦ ρ_d y s • u_d y) x)
      (-(∑ k : Fin n, partialDerivX k (fun y ↦ deriv (fun s ↦ g k (y, s)) t) x) +
        ∑ k : Fin n, partialDerivX k (fun y ↦ deriv (fun s ↦ gd k (y, s)) t) x) t :=
    hdiv_t.neg.add hdivd_t
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst, hcomb.deriv,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, divX_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have ht_diff : ∀ {h2 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}, ContDiff ℝ 2 h2 →
      DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ h2 (y, s)) t) x := fun {h2} hh2 ↦ by
    have heq : (fun y ↦ deriv (fun s ↦ h2 (y, s)) t) = fun y ↦ fderiv ℝ h2 (y, t) (0, 1) :=
      funext fun y ↦ by
        have hc : HasDerivAt (fun s ↦ h2 (y, s)) (fderiv ℝ h2 (y, t) (0, 1)) t :=
          (hh2.differentiable (by norm_num) (y, t)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
        exact hc.deriv
    rw [heq]
    exact ((hh2.contDiff_fderiv_apply (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable one_ne_zero x
  have hg_neg : DifferentiableAt ℝ (fun y ↦ -deriv (fun s ↦ g k (y, s)) t) x :=
    (ht_diff (hg_c2 k)).neg
  rw [← partialDerivX_neg k _ x, ← partialDerivX_add k hg_neg (ht_diff (hgd_c2 k))]
  congr 1; ext y
  have hflow_y := swarm_flow_timeDeriv h y t (hρ_t y t) (hu_t y t) k
  have hdflow_y := desired_flow_timeDeriv hd y t (hρd_t y t) k
  change -(deriv (fun s ↦ (ρ y s • u y s).ofLp k) t) +
    deriv (fun s ↦ (ρ_d y s • u_d y).ofLp k) t = _
  rw [hflow_y, hdflow_y]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Nonlinear continuous feedback control law cancelling convective nonlinearities and injecting
damping `α` and diffusion `β`:
`τ = (∂_x u) u + ρ⁻¹ [ (∇ · (ρ u)) u - (∇ · (ρ_d u_d)) u_d + α (ρ_d u_d - ρ u) + β ∇(ρ_d - ρ) ]`.
-/
noncomputable def continuousSwarmControl (α β : ℝ)
    (ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) +
    (ρ x t)⁻¹ • (divX (fun y ↦ ρ y t • u y t) x • u x t -
      divX (fun y ↦ ρ_d y t • u_d y) x • u_d x +
      α • (ρ_d x t • u_d x - ρ x t • u x t) +
      β • gradX (fun y ↦ ρ_d y t - ρ y t) x)

theorem continuousSwarmControl_def (α β : ℝ) (ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    continuousSwarmControl α β ρ ρ_d u u_d = fun x t ↦
      matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) +
        (ρ x t)⁻¹ • (divX (fun y ↦ ρ y t • u y t) x • u x t -
          divX (fun y ↦ ρ_d y t • u_d y) x • u_d x +
          α • (ρ_d x t • u_d x - ρ x t • u x t) +
          β • gradX (fun y ↦ ρ_d y t - ρ y t) x) := by rfl

@[simp] theorem continuousSwarmControl_apply (α β : ℝ)
    (ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    continuousSwarmControl α β ρ ρ_d u u_d x t =
      matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) +
        (ρ x t)⁻¹ • (divX (fun y ↦ ρ y t • u y t) x • u x t -
          divX (fun y ↦ ρ_d y t • u_d y) x • u_d x +
          α • (ρ_d x t • u_d x - ρ x t • u x t) +
          β • gradX (fun y ↦ ρ_d y t - ρ y t) x) := by rfl

/-- Continuum operator-matrix decomposition of `continuousSwarmControl` prior to discretization,
expanding `∇ · (ρ u)` and `∇ · (ρ_d u_d)` into rank-one outer products and velocity divergences. -/
theorem continuousSwarmControl_eq_operatorForm (α β : ℝ)
    {ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hρ_ne : ρ x t ≠ 0)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hρd_x : DifferentiableAt ℝ (fun y ↦ ρ_d y t) x) (hud_x : DifferentiableAt ℝ u_d x) :
    continuousSwarmControl α β ρ ρ_d u u_d x t =
      matVecApply (jacobianX (fun y ↦ u y t) x +
        (divX (fun y ↦ u y t) x - α) • (1 : Matrix (Fin n) (Fin n) ℝ)) (u x t) -
        (ρ x t)⁻¹ • matVecApply (β • (1 : Matrix (Fin n) (Fin n) ℝ) - outerProd (u x t) (u x t))
          (gradX (fun y ↦ ρ y t) x) +
        (ρ x t)⁻¹ • (α • (ρ_d x t • u_d x) +
          matVecApply (β • (1 : Matrix (Fin n) (Fin n) ℝ) - outerProd (u_d x) (u_d x))
            (gradX (fun y ↦ ρ_d y t) x) -
          (ρ_d x t * divX u_d x) • u_d x) := by
  have hgrad_sub : gradX (fun y ↦ ρ_d y t - ρ y t) x =
      gradX (fun y ↦ ρ_d y t) x - gradX (fun y ↦ ρ y t) x := by
    ext k; simp only [gradX_apply, PiLp.sub_apply]; exact partialDerivX_sub k hρd_x hρ_x
  rw [continuousSwarmControl_apply, divX_smul hρ_x hu_x, divX_smul hρd_x hud_x, hgrad_sub]
  ext i
  simp only [matVecApply_add_left, matVecApply_sub_left, matVecApply_smul_left, matVecApply_one,
    matVecApply_outerProd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    gradX_apply]
  have h1 : (∑ k : Fin n, partialDerivX k (fun y ↦ ρ y t) x * (u x t).ofLp k) =
      ∑ k : Fin n, (u x t).ofLp k * partialDerivX k (fun y ↦ ρ y t) x :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : (∑ k : Fin n, partialDerivX k (fun y ↦ ρ_d y t) x * (u_d x).ofLp k) =
      ∑ k : Fin n, (u_d x).ofLp k * partialDerivX k (fun y ↦ ρ_d y t) x :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [h1, h2]; field_simp [hρ_ne]; ring

/-- Local closed-loop damped wave equation at an interior point `x` where `ρ(·, t) ≠ 0` and
`τ(·, t) = continuousSwarmControl α β ρ ρ_d u u_d (·) t` hold on a neighborhood of `x`. -/
theorem closedLoop_densityDeviation_dampedWave_nhds (α β : ℝ)
    {ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u τ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsControlledSwarmPde ρ u τ) (hd : IsDesiredDensityPde ρ_d u_d)
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hρd : ContDiff ℝ 2 (Function.uncurry ρ_d)) (hud : ContDiff ℝ 2 u_d)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hτ : ∀ᶠ y in 𝓝 x, τ y t = continuousSwarmControl α β ρ ρ_d u u_d y t)
    (hρ_ne : ∀ᶠ y in 𝓝 x, ρ y t ≠ 0) :
    iteratedDeriv 2 (fun s ↦ densityDeviation ρ ρ_d x s) t =
      -α * deriv (fun s ↦ densityDeviation ρ ρ_d x s) t +
        β * laplacianX (fun y ↦ densityDeviation ρ ρ_d y t) x := by
  rw [openLoop_densityDeviation_secondDeriv h hd hρ hu hρd hud x t]
  have hρ_x : ContDiff ℝ 2 (fun y ↦ ρ y t) := hρ.comp (contDiff_id.prodMk contDiff_const)
  have hu_x : ContDiff ℝ 2 (fun y ↦ u y t) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hρd_x : ContDiff ℝ 2 (fun y ↦ ρ_d y t) := hρd.comp (contDiff_id.prodMk contDiff_const)
  have hdev_c2 : ContDiff ℝ 2 (fun y ↦ densityDeviation ρ ρ_d y t) := hρ_x.sub hρd_x
  have hgrad_neg : ∀ y, gradX (fun z ↦ ρ_d z t - ρ z t) y =
      -gradX (fun z ↦ densityDeviation ρ ρ_d z t) y := fun y ↦ by
    ext k
    have hneg_fn : (fun z ↦ ρ_d z t - ρ z t) = fun z ↦ -densityDeviation ρ ρ_d z t := by
      ext z; simp [densityDeviation_apply]
    rw [gradX_apply, hneg_fn, partialDerivX_neg, PiLp.neg_apply, gradX_apply]
  have heq_nhds : (fun y ↦
        divX (fun z ↦ ρ z t • u z t) y • u y t -
          divX (fun z ↦ ρ_d z t • u_d z) y • u_d y +
          ρ y t • matVecApply (jacobianX (fun z ↦ u z t) y) (u y t) -
          ρ y t • τ y t) =ᶠ[𝓝 x]
      (fun y ↦ α • (ρ y t • u y t - ρ_d y t • u_d y) +
        β • gradX (fun z ↦ densityDeviation ρ ρ_d z t) y) := by
    filter_upwards [hτ, hρ_ne] with y hyτ hyρ
    rw [hyτ, continuousSwarmControl_apply, smul_add, smul_smul, mul_inv_cancel₀ hyρ, one_smul,
      hgrad_neg y]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [divX_congr_nhds heq_nhds]
  have hflux : DifferentiableAt ℝ (fun y ↦ ρ y t • u y t) x :=
    (hρ_x.differentiable (by norm_num) x).smul (hu_x.differentiable (by norm_num) x)
  have hdflux : DifferentiableAt ℝ (fun y ↦ ρ_d y t • u_d y) x :=
    (hρd_x.differentiable (by norm_num) x).smul (hud.differentiable (by norm_num) x)
  have hsub_diff : DifferentiableAt ℝ (fun y ↦ ρ y t • u y t - ρ_d y t • u_d y) x :=
    hflux.sub hdflux
  have hgrad_diff : DifferentiableAt ℝ (gradX (fun z ↦ densityDeviation ρ ρ_d z t)) x :=
    (differentiableAt_piLp 2).mpr fun k ↦ by
      simp only [gradX_apply]; exact differentiable_partialDerivX k hdev_c2 x
  have hsmul1 : DifferentiableAt ℝ (fun y ↦ α • (ρ y t • u y t - ρ_d y t • u_d y)) x :=
    hsub_diff.const_smul α
  have hsmul2 : DifferentiableAt ℝ (fun y ↦ β • gradX (fun z ↦ densityDeviation ρ ρ_d z t) y) x :=
    hgrad_diff.const_smul β
  rw [divX_add hsmul1 hsmul2, divX_const_smul α hsub_diff, divX_const_smul β hgrad_diff,
    divX_sub hflux hdflux, ← laplacianX_def]
  have hρ_t : DifferentiableAt ℝ (fun s ↦ ρ x s) t :=
    ((hρ.differentiable (by norm_num) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).differentiableAt
  have hρd_t : DifferentiableAt ℝ (fun s ↦ ρ_d x s) t :=
    ((hρd.differentiable (by norm_num) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).differentiableAt
  rw [deriv_densityDeviation h hd x t hρ_t hρd_t]; ring

/-- Closed-loop damped wave theorem: under `continuousSwarmControl α β ρ ρ_d u u_d` with
non-vanishing density `ρ(·, t) ≠ 0`, the density deviation `ρ̃ = ρ - ρ_d` satisfies the linear
damped wave PDE `∂_t^2 ρ̃ = -α ∂_t ρ̃ + β Δ ρ̃`. -/
theorem closedLoop_densityDeviation_dampedWave (α β : ℝ)
    {ρ ρ_d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsControlledSwarmPde ρ u (continuousSwarmControl α β ρ ρ_d u u_d))
    (hd : IsDesiredDensityPde ρ_d u_d)
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hρd : ContDiff ℝ 2 (Function.uncurry ρ_d)) (hud : ContDiff ℝ 2 u_d)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (hρ_ne : ∀ y, ρ y t ≠ 0) :
    iteratedDeriv 2 (fun s ↦ densityDeviation ρ ρ_d x s) t =
      -α * deriv (fun s ↦ densityDeviation ρ ρ_d x s) t +
        β * laplacianX (fun y ↦ densityDeviation ρ ρ_d y t) x :=
  closedLoop_densityDeviation_dampedWave_nhds α β h hd hρ hu hρd hud x t
    (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall hρ_ne)

/-! ### 1D Damped Wave Boundary-Value Energy Dissipation -/

/-- Standard wave energy `E(t) = (1 / 2) ∫_a^b ( (∂_t w)^2 + β (∂_x w)^2 ) dx` on `[a, b]`. -/
noncomputable def dampedWaveEnergy1D (β a b : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in a..b, ((deriv (w x) t) ^ 2 + β * (deriv (fun y ↦ w y t) x) ^ 2)

theorem dampedWaveEnergy1D_def (β a b : ℝ) (w : ℝ → ℝ → ℝ) : dampedWaveEnergy1D β a b w =
    fun t ↦ (1 / 2) * ∫ x in a..b, ((deriv (w x) t) ^ 2 + β * (deriv (fun y ↦ w y t) x) ^ 2) := by
  rfl

@[simp] theorem dampedWaveEnergy1D_apply (β a b : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    dampedWaveEnergy1D β a b w t =
      (1 / 2) * ∫ x in a..b, ((deriv (w x) t) ^ 2 + β * (deriv (fun y ↦ w y t) x) ^ 2) := by rfl

theorem dampedWaveEnergy1D_nonneg {β a b : ℝ} (hab : a ≤ b) (hβ : 0 ≤ β)
    (w : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ dampedWaveEnergy1D β a b w t := by
  rw [dampedWaveEnergy1D_apply]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab fun _ _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hβ (sq_nonneg _)))

/-- Exact energy dissipation identity `dE/dt = -α ∫_a^b (∂_t w)^2 dx` for any $C^2$ solution `w` of
`∂_t^2 w = -α ∂_t w + β ∂_x^2 w` on `[a, b]` with homogeneous Dirichlet boundary conditions
`w(a, ·) = 0` and `w(b, ·) = 0`. -/
theorem deriv_dampedWaveEnergy1D {α β a b : ℝ} {w : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hw : ContDiff ℝ 2 (Function.uncurry w))
    (ha : ∀ s, w a s = 0) (hb : ∀ s, w b s = 0) (t : ℝ)
    (hpde : ∀ x ∈ Set.Icc a b,
      iteratedDeriv 2 (w x) t = -α * deriv (w x) t + β * iteratedDeriv 2 (fun y ↦ w y t) x) :
    deriv (dampedWaveEnergy1D β a b w) t = -α * ∫ x in a..b, (deriv (w x) t) ^ 2 := by
  let W : ℝ × ℝ → ℝ := Function.uncurry w
  have hwt_eq : (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) = fun p ↦ fderiv ℝ W p (0, 1) :=
    funext fun p ↦ by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (p.1, s)) p.2
        (hw.differentiable (by norm_num) p).hasFDerivAt
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
      change HasDerivAt (w p.1) (fderiv ℝ W p (0, 1)) p.2 at hc
      exact hc.deriv
  have hwx_eq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ w y p.2) p.1) = fun p ↦ fderiv ℝ W p (1, 0) :=
    funext fun p ↦ by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ ↦ (y, p.2)) p.1
        (hw.differentiable (by norm_num) p).hasFDerivAt
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
      change HasDerivAt (fun y ↦ w y p.2) (fderiv ℝ W p (1, 0)) p.1 at hc
      exact hc.deriv
  have hwt_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) := by
    rw [hwt_eq]
    exact (hw.contDiff_fderiv_apply (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
      (contDiff_id.prodMk contDiff_const)
  have hwx_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ w y p.2) p.1) := by
    rw [hwx_eq]
    exact (hw.contDiff_fderiv_apply (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
      (contDiff_id.prodMk contDiff_const)
  let F : ℝ → ℝ → ℝ := fun s x ↦ (deriv (w x) s) ^ 2 + β * (deriv (fun y ↦ w y s) x) ^ 2
  have hF_c1 : ContDiff ℝ 1 F.uncurry := by
    have hswap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
    exact ((hwt_c1.comp hswap).pow 2).add (contDiff_const.mul ((hwx_c1.comp hswap).pow 2))
  have hF_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    Filter.univ_mem (x₀ := t) (a := a) (b := b) hF_c1.contDiffOn
  have hF_x_cont : Continuous (fun x : ℝ ↦ fderiv ℝ (fun s ↦ F s x) t) := by
    have hfn : (fun x : ℝ ↦ fderiv ℝ (fun s ↦ F s x) t) =
        fun x ↦ (fderiv ℝ F.uncurry (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      funext fun x ↦ by
        have hemb : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
          (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
        have hc := (hF_c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t hemb
        change HasFDerivAt (fun s ↦ F s x) _ t at hc
        exact hc.fderiv
    rw [hfn]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hF_c1.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right t))
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hE_deriv : deriv (dampedWaveEnergy1D β a b w) t =
      (1 / 2) * ∫ x in a..b, deriv (fun s ↦ F s x) t := by
    rw [dampedWaveEnergy1D_def, (hF_fd.hasDerivAt.const_mul (1 / 2 : ℝ)).deriv]
    congr 1
    have hcomm := (ev1.intervalIntegral_comp_comm
      (hF_x_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)).symm
    simpa only [ev1, ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using hcomm
  rw [hE_deriv]
  let ux : ℝ → ℝ := fun x ↦ deriv (fun y ↦ w y t) x
  let vx : ℝ → ℝ := fun x ↦ deriv (w x) t
  have hux_c1 : ContDiff ℝ 1 ux := hwx_c1.comp (contDiff_id.prodMk contDiff_const)
  have hvx_c1 : ContDiff ℝ 1 vx := hwt_c1.comp (contDiff_id.prodMk contDiff_const)
  have hF_pt : ∀ x, deriv (fun s ↦ F s x) t =
      2 * vx x * iteratedDeriv 2 (w x) t + 2 * β * (ux x * deriv vx x) := fun x ↦ by
    have h1 : DifferentiableAt ℝ (fun s ↦ deriv (w x) s) t :=
      ((hwt_c1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).differentiableAt
    have h2 : HasDerivAt (fun s ↦ deriv (fun y ↦ w y s) x) (deriv vx x) t := by
      have hm := mixed_space_time_comm hw x (1 : ℝ) t
      simp only [fderiv_apply_one_eq_deriv] at hm
      exact hm
    have hdF : HasDerivAt (fun s ↦ F s x)
        ((2 : ℕ) * deriv (w x) t ^ (2 - 1) * deriv (deriv (w x)) t +
          β * ((2 : ℕ) * ux x ^ (2 - 1) * deriv vx x)) t :=
      (h1.hasDerivAt.pow 2).add ((h2.pow 2).const_mul β)
    rw [hdF.deriv, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [vx, Nat.add_sub_cancel, pow_one]; ring
  simp_rw [hF_pt]
  have hutt_cont : Continuous (fun x ↦ iteratedDeriv 2 (w x) t) := by
    have hfn : (fun x ↦ iteratedDeriv 2 (w x) t) =
        fun x ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (x, t) (0, 1) := funext fun x ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have hc : HasDerivAt (fun s ↦ deriv (w x) s)
          (fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (x, t) (0, 1)) t :=
        (hwt_c1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
      exact hc.deriv
    rw [hfn]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous).comp
      ((hwt_c1.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_left t))
  have hint1 : IntervalIntegrable (fun x ↦ 2 * vx x * iteratedDeriv 2 (w x) t)
      MeasureTheory.volume a b :=
    ((continuous_const.mul hvx_c1.continuous).mul hutt_cont).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ 2 * β * (ux x * deriv vx x))
      MeasureTheory.volume a b :=
    (continuous_const.mul
      (hux_c1.continuous.mul (hvx_c1.continuous_deriv le_rfl))).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := ux) (v := vx) (u' := deriv ux) (v' := deriv vx) (a := a) (b := b)
    (fun x _ ↦ (hux_c1.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hvx_c1.differentiable one_ne_zero x).hasDerivAt)
    ((hux_c1.continuous_deriv le_rfl).intervalIntegrable a b)
    ((hvx_c1.continuous_deriv le_rfl).intervalIntegrable a b)
  have hva : vx a = 0 := by simp [vx, show w a = fun _ ↦ 0 from funext ha]
  have hvb : vx b = 0 := by simp [vx, show w b = fun _ ↦ 0 from funext hb]
  rw [hva, hvb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hint_ibp : IntervalIntegrable (fun x ↦ deriv ux x * vx x) MeasureTheory.volume a b :=
    ((hux_c1.continuous_deriv le_rfl).mul hvx_c1.continuous).intervalIntegrable a b
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hibp,
    mul_neg, ← sub_eq_add_neg, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hint1 (hint_ibp.const_mul (2 * β))]
  have hcongr : ∫ x in a..b,
        (2 * vx x * iteratedDeriv 2 (w x) t - 2 * β * (deriv ux x * vx x)) =
      ∫ x in a..b, (-2 * α * (vx x) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hux_d : deriv ux x = iteratedDeriv 2 (fun y ↦ w y t) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hux_d, hpde x hx]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

/-- Boundary-value energy dissipation for the 1D damped wave equation (`0 ≤ α`, `a ≤ b`):
`dE/dt = -α ∫_a^b (∂_t w)^2 dx ≤ 0`. -/
theorem dampedWaveEnergy1D_dissipation {α β a b : ℝ} {w : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hα : 0 ≤ α) (hw : ContDiff ℝ 2 (Function.uncurry w))
    (ha : ∀ s, w a s = 0) (hb : ∀ s, w b s = 0) (t : ℝ)
    (hpde : ∀ x ∈ Set.Icc a b,
      iteratedDeriv 2 (w x) t = -α * deriv (w x) t + β * iteratedDeriv 2 (fun y ↦ w y t) x) :
    deriv (dampedWaveEnergy1D β a b w) t = -α * ∫ x in a..b, (deriv (w x) t) ^ 2 ∧
      deriv (dampedWaveEnergy1D β a b w) t ≤ 0 := by
  have hd := deriv_dampedWaveEnergy1D hab hw ha hb t hpde
  exact ⟨hd, hd ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)⟩

end Papers.arxiv_2101_10060
