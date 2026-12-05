module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Energy balance for
   nonholonomic nonlinear systems", arXiv:2107.04595 (v1), https://arxiv.org/abs/2107.04595.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_04595.EnergyBalance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2107_04595.ExamplesEnergy

/-!
# Worked Velocity-Norm Energy-Balance Examples for Nonlinear Nonholonomic Systems

Concrete spatial holonomic systems, explicit nonlinear velocity-norm constraints `α`, restricted
kinetic energies `T*`, Euler contractions `barAlpha` and `barB`, explicit mechanical energies
`systemEnergy`, non-conserved constant-speed energy balance, and equal-velocity-norm
first-integral conservation (`arXiv:2107.04595v1`, Section 3, Examples 6–7).

## Main declarations

* Constant-speed 3D particle: `metricG_singleParticle3DSystem`, `linearB_singleParticle3DSystem`,
  `scalarC_singleParticle3DSystem`, `ex6Alpha`, `ex6_restrictedKinetic`, `ex6_barAlpha`,
  `ex6_barB_at`, `ex6_barB`, `ex6_systemEnergy`, `ex6_energy_balance`.
* Two 3D particles with equal velocity norms: `ex7System`, `ex7Alpha`, `ex7Energy`,
  `contDiff_ex7System`, `isRegularAt_ex7System`, `metricG_ex7System`, `linearB_ex7System`,
  `scalarC_ex7System`, `ex7_restrictedKinetic`, `ex7_barAlpha`, `ex7_barB`, `ex7_systemEnergy`,
  `ex7_energy_conserved`.

## Source correspondence and errata

* Sec. 3 Example 6 (`main.tex:891-906`): single 3D particle with constant velocity norm.
  In `main.tex:904`, rearranging `-dU/dt - (ᾱ₁ - α₁) ∂U/∂q₃ - M α₁ B̄₁ = 0` (`main.tex:894-895`)
  omits the minus sign on the right-hand side
  `(M/2) (C^2 / (C^2 - q̇₁² - q̇₂²)) d/dt(q̇₁² + q̇₂²)`: since
  `-M α₁ B̄₁ = +(M/2) (C^2 / (C^2 - q̇₁² - q̇₂²)) d/dt(q̇₁² + q̇₂²)`, moving this term across `=`
  introduces a minus sign. `ex6_energy_balance` proves the repaired identity.
* Sec. 3 Example 7 (`main.tex:908-918`): two 3D particles with equal velocity norms.
-/

namespace Papers.arxiv_2107_04595

public section

open scoped Topology ContDiff RealInnerProductSpace

/-! ### Local partial-derivative helpers for velocity-norm constraints -/

private lemma depMomentum_of_diag {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (diag : Fin (m + k) → ℝ) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (hb : ∀ i pc, linearB sys i pc = 0) {p : PhaseTime (m + k) m}
    (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2)) (ν : Fin k) :
    depMomentum (kineticEnergy sys) α ν p = diag (Fin.natAdd m ν) * α ν p := by
  rw [depMomentum_def, phasePartialV_kineticEnergy sys hc (Fin.natAdd m ν), hb, add_zero]
  simp [hg, eq_comm]

private lemma phasePartialQ_indep_coord {n m : ℕ} (g : (Fin m → ℝ) → ℝ)
    (j : Fin n) (p : PhaseTime n m) :
    phasePartialQ (fun x : PhaseTime n m ↦ g x.1.2) j p = 0 := by
  by_cases h : DifferentiableAt ℝ (fun x : PhaseTime n m ↦ g x.1.2) p
  · rw [phasePartialQ_eq_deriv_update h j]; simp
  · rw [phasePartialQ_apply, fderiv_zero_of_not_differentiableAt h]; simp

private lemma phasePartialV_vel_sq {n m : ℕ} (s r : Fin m) (p : PhaseTime n m) :
    phasePartialV (fun x : PhaseTime n m ↦ (x.1.2 s) ^ 2) r p =
      if r = s then 2 * p.1.2 s else 0 := by
  rw [phasePartialV_sq r (by fun_prop : DifferentiableAt ℝ (fun x : PhaseTime n m ↦ x.1.2 s) p),
    phasePartialV_vel]
  split_ifs <;> ring

/-! ### Single 3D particle with constant speed -/

private noncomputable def singleParticleCLM' : ConfigTime 3 →L[ℝ] ParticleSpace 1 :=
  ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)

private lemma singleParticle3DSystem_config_eq_clm (M : ℝ) (hM : 0 < M) :
    (singleParticle3DSystem M hM).config = singleParticleCLM' := by
  ext p _ c; simp [singleParticle3DSystem_config, singleParticleCLM']

private def singleParticleSlot : Fin 3 → Fin 1 × Fin 3 := fun j ↦ (0, j)

private lemma singleParticleSlot_injective : Function.Injective singleParticleSlot := by
  intro i j h; simpa [singleParticleSlot] using h

private lemma singleParticleCLM'_basis (k : Fin 3) (a : Fin 1) (c : Fin 3) :
    (singleParticleCLM' (Pi.single k 1, 0) a).ofLp c =
      if (a, c) = singleParticleSlot k then 1 else 0 := by
  fin_cases a; simp [singleParticleCLM', singleParticleSlot, eq_comm]

/-- Mass-metric tensor entries of `singleParticle3DSystem`: `M δ_{i,j}`. -/
theorem metricG_singleParticle3DSystem (M : ℝ) (hM : 0 < M) (i j : Fin 3) (p : ConfigTime 3) :
    metricG (singleParticle3DSystem M hM) i j p = if i = j then M else 0 := by
  rw [metricG_of_slot _ singleParticleCLM' singleParticleSlot
    (singleParticle3DSystem_config_eq_clm M hM) singleParticleSlot_injective
    singleParticleCLM'_basis i j p]
  simp [singleParticleSlot]

/-- Linear velocity coefficients `b_i` of `singleParticle3DSystem` vanish identically. -/
theorem linearB_singleParticle3DSystem (M : ℝ) (hM : 0 < M) (i : Fin 3) (p : ConfigTime 3) :
    linearB (singleParticle3DSystem M hM) i p = 0 :=
  linearB_of_clm_zero _ singleParticleCLM' (singleParticle3DSystem_config_eq_clm M hM)
    (by ext _ c; simp [singleParticleCLM']) i p

/-- Zeroth-order kinetic term `c` of `singleParticle3DSystem` vanishes identically. -/
theorem scalarC_singleParticle3DSystem (M : ℝ) (hM : 0 < M) (p : ConfigTime 3) :
    scalarC (singleParticle3DSystem M hM) p = 0 :=
  scalarC_of_clm_zero _ singleParticleCLM' (singleParticle3DSystem_config_eq_clm M hM)
    (by ext _ c; simp [singleParticleCLM']) p

/-- Explicit constant-speed constraint `q̇₂ = sgn * √(C^2 - q̇₀^2 - q̇₁^2)` for a 3D particle. -/
noncomputable def ex6Alpha (sgn C : ℝ) : Fin 1 → PhaseTime (2 + 1) 2 → ℝ :=
  fun _ p ↦ sgn * Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)

/-- Definitional formula for `ex6Alpha`. -/
theorem ex6Alpha_def (sgn C : ℝ) :
    ex6Alpha sgn C = fun _ p ↦ sgn * Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by rfl

/-- Evaluation formula for `ex6Alpha`. -/
@[simp, grind =] theorem ex6Alpha_apply (sgn C : ℝ) (ν : Fin 1) (p : PhaseTime (2 + 1) 2) :
    ex6Alpha sgn C ν p = sgn * Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by rfl

private lemma contDiffAt_ex6Alpha (sgn C : ℝ) {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) : ContDiffAt ℝ ⊤ (ex6Alpha sgn C 0) p := by
  rw [show ex6Alpha sgn C 0 = fun x ↦ sgn * Real.sqrt (C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2)
    from funext (ex6Alpha_apply sgn C 0)]
  exact contDiffAt_const.mul ((ContDiffAt.sqrt (by fun_prop) hC.ne'))

/-- Explicit constant restricted kinetic energy `T* = (1 / 2) M C^2` under `ex6Alpha`. -/
theorem ex6_restrictedKinetic (M : ℝ) (hM : 0 < M) (sgn C : ℝ) (hsgn : sgn ^ 2 = 1)
    {p : PhaseTime (2 + 1) 2} (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) :
    restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) p =
      (1 / 2 : ℝ) * M * C ^ 2 := by
  rw [restrictedKinetic_of_diag _ (fun _ ↦ M) (ex6Alpha sgn C)
    (metricG_singleParticle3DSystem M hM) (linearB_singleParticle3DSystem M hM)
    (scalarC_singleParticle3DSystem M hM) p]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, ex6Alpha_apply, mul_pow,
    Real.sq_sqrt hC.le, hsgn, one_mul]
  ring

private lemma phasePartialV_ex6Rad (C : ℝ) (r : Fin 2) (p : PhaseTime (2 + 1) 2) :
    phasePartialV (fun x : PhaseTime (2 + 1) 2 ↦ C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) r p =
      -2 * p.1.2 r := by
  rw [phasePartialV_sub r
      (by fun_prop : DifferentiableAt ℝ (fun x : PhaseTime (2 + 1) 2 ↦ C ^ 2 - (x.1.2 0) ^ 2) p)
      (by fun_prop : DifferentiableAt ℝ (fun x : PhaseTime (2 + 1) 2 ↦ (x.1.2 1) ^ 2) p),
    phasePartialV_sub r
      (by fun_prop : DifferentiableAt ℝ (fun _ : PhaseTime (2 + 1) 2 ↦ C ^ 2) p)
      (by fun_prop : DifferentiableAt ℝ (fun x : PhaseTime (2 + 1) 2 ↦ (x.1.2 0) ^ 2) p),
    phasePartialV_const, phasePartialV_vel_sq, phasePartialV_vel_sq]
  fin_cases r <;> simp

/-- Euler contraction identity `ᾱ₀ = -sgn * (q̇₀^2 + q̇₁^2) / √(C^2 - q̇₀^2 - q̇₁^2)` for
`ex6Alpha`. -/
theorem ex6_barAlpha (sgn C : ℝ) {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) :
    barAlpha (ex6Alpha sgn C) 0 p =
      -sgn * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) /
        Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) := by
  rw [barAlpha_def, Fin.sum_univ_two]
  have hpart : ∀ r : Fin 2, phasePartialV (ex6Alpha sgn C 0) r p =
      sgn * (-2 * p.1.2 r / (2 * Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2))) := fun r ↦ by
    rw [show ex6Alpha sgn C 0 = fun x ↦ sgn * Real.sqrt (C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2)
      from funext (ex6Alpha_apply sgn C 0),
      phasePartialV_const_mul sgn r ((by fun_prop : DifferentiableAt ℝ
        (fun x : PhaseTime (2 + 1) 2 ↦ C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) p).sqrt hC.ne'),
      phasePartialV_sqrt r (by fun_prop : DifferentiableAt ℝ
        (fun x : PhaseTime (2 + 1) 2 ↦ C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) p) hC.ne',
      phasePartialV_ex6Rad C r p]
  simp only [hpart]; ring

/-- Pointwise kinematic coefficient `B̄₀` for `ex6Alpha` at any phase-time point with
`q̇₀^2 + q̇₁^2 < C^2`. -/
theorem ex6_barB_at (sgn C : ℝ) {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (accel : Fin 2 → ℝ) :
    barB (ex6Alpha sgn C) 0 p accel =
      -sgn * C ^ 2 / ((C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) *
          Real.sqrt (C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)) *
        (p.1.2 0 * accel 0 + p.1.2 1 * accel 1) := by
  let u : PhaseTime (2 + 1) 2 → ℝ := fun x ↦ C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2
  let g : PhaseTime (2 + 1) 2 → ℝ := fun x ↦ -sgn * C ^ 2 / Real.sqrt (u x)
  have hopen : IsOpen {x : PhaseTime (2 + 1) 2 | 0 < u x} :=
    isOpen_lt continuous_const (by fun_prop)
  have hdiff_nhds : (fun x ↦ barAlpha (ex6Alpha sgn C) 0 x - ex6Alpha sgn C 0 x) =ᶠ[𝓝 p] g := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hC) fun x hx ↦ ?_
    dsimp only; rw [ex6_barAlpha sgn C hx, ex6Alpha_apply]
    have hsq : Real.sqrt (u x) * Real.sqrt (u x) = u x := Real.mul_self_sqrt hx.le
    have hne : Real.sqrt (u x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    calc -sgn * ((x.1.2 0) ^ 2 + (x.1.2 1) ^ 2) / Real.sqrt (u x) - sgn * Real.sqrt (u x)
        = (-sgn * ((x.1.2 0) ^ 2 + (x.1.2 1) ^ 2) - sgn * (Real.sqrt (u x) * Real.sqrt (u x))) /
            Real.sqrt (u x) := by field_simp
      _ = g x := by simp only [g, hsq, u]; ring
  have hbar_nhds : barAlpha (ex6Alpha sgn C) 0 =ᶠ[𝓝 p]
      fun x ↦ -sgn * ((x.1.2 0) ^ 2 + (x.1.2 1) ^ 2) / Real.sqrt (u x) :=
    Filter.eventually_of_mem (hopen.mem_nhds hC) fun _ hx ↦ ex6_barAlpha sgn C hx
  have hα_diff : DifferentiableAt ℝ (ex6Alpha sgn C 0) p :=
    (contDiffAt_ex6Alpha sgn C hC).differentiableAt (by simp)
  have hbar_diff : DifferentiableAt ℝ (barAlpha (ex6Alpha sgn C) 0) p :=
    differentiableAt_barAlpha ((contDiffAt_ex6Alpha sgn C hC).of_le le_top)
  have hQ0 : ∀ j : Fin 3, phasePartialQ (ex6Alpha sgn C 0) j p = 0 := fun j ↦ by
    rw [show ex6Alpha sgn C 0 = fun x ↦ sgn * Real.sqrt (C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2)
      from funext (ex6Alpha_apply sgn C 0)]
    exact phasePartialQ_indep_coord (fun v ↦ sgn * Real.sqrt (C ^ 2 - (v 0) ^ 2 - (v 1) ^ 2)) j p
  have hbarQ0 : ∀ j : Fin 3, phasePartialQ (barAlpha (ex6Alpha sgn C) 0) j p = 0 := fun j ↦ by
    rw [phasePartialQ_apply, hbar_nhds.fderiv_eq, ← phasePartialQ_apply]
    exact phasePartialQ_indep_coord
      (fun v ↦ -sgn * ((v 0) ^ 2 + (v 1) ^ 2) / Real.sqrt (C ^ 2 - (v 0) ^ 2 - (v 1) ^ 2)) j p
  have hT0 : phasePartialT (barAlpha (ex6Alpha sgn C) 0) p = 0 := by
    rw [phasePartialT_apply, hbar_nhds.fderiv_eq, ← phasePartialT_apply]
    exact phasePartialT_indep_time (n := 2 + 1) (m := 2)
      (fun uv ↦ -sgn * ((uv.2 0) ^ 2 + (uv.2 1) ^ 2) /
        Real.sqrt (C ^ 2 - (uv.2 0) ^ 2 - (uv.2 1) ^ 2)) p
  have hVdiff : ∀ r : Fin 2,
      phasePartialV (barAlpha (ex6Alpha sgn C) 0) r p - phasePartialV (ex6Alpha sgn C 0) r p =
        -sgn * C ^ 2 * p.1.2 r / (u p * Real.sqrt (u p)) := fun r ↦ by
    have hu_r : phasePartialV u r p = -2 * p.1.2 r := phasePartialV_ex6Rad C r p
    rw [← phasePartialV_sub r hbar_diff hα_diff, phasePartialV_apply, hdiff_nhds.fderiv_eq,
      ← phasePartialV_apply, show g = fun x ↦ -sgn * C ^ 2 / Real.sqrt (u x) from rfl,
      phasePartialV_div r
        (by fun_prop : DifferentiableAt ℝ (fun _ : PhaseTime (2 + 1) 2 ↦ -sgn * C ^ 2) p)
        ((by fun_prop : DifferentiableAt ℝ u p).sqrt hC.ne') (Real.sqrt_pos.mpr hC).ne',
      phasePartialV_const, zero_mul, zero_sub,
      phasePartialV_sqrt r (by fun_prop : DifferentiableAt ℝ u p) hC.ne', hu_r]
    have hsq : Real.sqrt (u p) ^ 2 = u p := Real.sq_sqrt hC.le
    have hne1 : Real.sqrt (u p) ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hne2 : u p ≠ 0 := hC.ne'
    field_simp; rw [hsq]
  rw [barB_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, hbarQ0, hQ0, hT0, sub_zero, mul_zero, zero_add,
    add_zero, hVdiff, u]
  ring

/-- Trajectory kinematic coefficient `B̄₀` along a curve `q` for `ex6Alpha`. -/
theorem ex6_barB (sgn C : ℝ) {q : ℝ → Fin (2 + 1) → ℝ} {t : ℝ}
    (hC : 0 < C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) :
    barB (ex6Alpha sgn C) 0 (phasePoint q t) (indepAccel q t) =
      -sgn * C ^ 2 / ((C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) *
          Real.sqrt (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)) *
        (indepVel q t 0 * indepAccel q t 0 + indepVel q t 1 * indepAccel q t 1) := by
  have hC' : 0 < C ^ 2 - ((phasePoint q t).1.2 0) ^ 2 - ((phasePoint q t).1.2 1) ^ 2 := by
    simpa only [phasePoint_fst_snd] using hC
  simpa only [phasePoint_fst_snd] using ex6_barB_at sgn C hC' (indepAccel q t)

/-- Explicit `systemEnergy` evaluation for `singleParticle3DSystem` under `ex6Alpha` with
stationary potential `U(q, t) = U₀ q`. -/
theorem ex6_systemEnergy (M : ℝ) (hM : 0 < M) (sgn C : ℝ) (hsgn : sgn ^ 2 = 1)
    {U₀ : (Fin (2 + 1) → ℝ) → ℝ} {p : PhaseTime (2 + 1) 2}
    (hC : 0 < C ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (hU₀ : DifferentiableAt ℝ U₀ p.1.1) :
    systemEnergy (constrainedLagrangian (kineticEnergy (singleParticle3DSystem M hM))
        (ex6Alpha sgn C) (fun pc ↦ U₀ pc.1)) p = -((1 / 2 : ℝ) * M * C ^ 2) - U₀ p.1.1 := by
  have hT_diff : DifferentiableAt ℝ (kineticEnergy (singleParticle3DSystem M hM))
      ((p.1.1, liftVel p.1.2 (fun ν ↦ ex6Alpha sgn C ν p)), p.2) :=
    (contDiff_kineticEnergy_of_diag _ (fun _ ↦ M) (metricG_singleParticle3DSystem M hM)
      (linearB_singleParticle3DSystem M hM)
      (scalarC_singleParticle3DSystem M hM)).contDiffAt.differentiableAt (by simp)
  have hTstar_diff : DifferentiableAt ℝ
      (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C)) p := by
    rw [restrictedKinetic_def]
    exact differentiableAt_restrictToConstraints hT_diff
      (fun ν ↦ by fin_cases ν; exact (contDiffAt_ex6Alpha sgn C hC).differentiableAt (by simp))
  have hU : DifferentiableAt ℝ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (p.1.1, p.2) :=
    hU₀.comp (p.1.1, p.2) differentiableAt_fst
  have hopen : IsOpen {x : PhaseTime (2 + 1) 2 | 0 < C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hconst : restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
      (ex6Alpha sgn C) =ᶠ[𝓝 p] fun _ ↦ (1 / 2 : ℝ) * M * C ^ 2 :=
    Filter.eventually_of_mem (hopen.mem_nhds hC) fun _ hx ↦
      ex6_restrictedKinetic M hM sgn C hsgn hx
  have hV0 : ∀ i : Fin 2, phasePartialV (restrictedKinetic
      (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C)) i p = 0 :=
    fun i ↦ by rw [phasePartialV_apply, hconst.fderiv_eq]; simp
  rw [systemEnergy_constrainedLagrangian_eq hTstar_diff hU,
    ex6_restrictedKinetic M hM sgn C hsgn hC]; simp [hV0]

/-- Non-conserved energy balance for a constant-speed 3D particle under stationary potential `U₀`,
recording the minus sign arising when moving `-M α₀ B̄₀` across the equality. -/
theorem ex6_energy_balance (M : ℝ) (hM : 0 < M) (sgn C : ℝ) (hsgn : sgn ^ 2 = 1)
    {U₀ : (Fin (2 + 1) → ℝ) → ℝ} {q : ℝ → Fin (2 + 1) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints (ex6Alpha sgn C) q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hU₀ : ContDiffAt ℝ 1 U₀ (q t))
    (hC : 0 < C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)
    (hvor : ∀ i : Fin 2,
      deriv (fun s ↦ phasePartialV
          (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C))
          i (phasePoint q s)) t -
        phasePartialQ
          (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C))
          (Fin.castAdd 1 i) (phasePoint q t) -
        phasePartialQ
          (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C))
          (Fin.natAdd 2 0) (phasePoint q t) *
          phasePartialV (ex6Alpha sgn C 0) i (phasePoint q t) -
        coeffB (ex6Alpha sgn C) i 0 (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) 0
            (phasePoint q t) =
      partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (Fin.castAdd 1 i) (q t, t) +
        phasePartialV (ex6Alpha sgn C 0) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (Fin.natAdd 2 0) (q t, t)) :
    -(partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 0 (q t, t) * indepVel q t 0) -
        partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 1 (q t, t) * indepVel q t 1 +
        sgn * ((indepVel q t 0) ^ 2 + (indepVel q t 1) ^ 2) /
          Real.sqrt (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) *
          partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 2 (q t, t) =
      -((M / 2 : ℝ) * (C ^ 2 / (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)) *
        deriv (fun s ↦ (indepVel q s 0) ^ 2 + (indepVel q s 1) ^ 2) t) := by
  have hC' : 0 < C ^ 2 - ((phasePoint q t).1.2 0) ^ 2 - ((phasePoint q t).1.2 1) ^ 2 := by
    simpa only [phasePoint_fst_snd] using hC
  have hU₀' : DifferentiableAt ℝ U₀ (phasePoint q t).1.1 := by
    simpa only [phasePoint_fst_fst] using hU₀.differentiableAt one_ne_zero
  have hT : ContDiffAt ℝ 2 (kineticEnergy (singleParticle3DSystem M hM)) (fullPhasePoint q t) :=
    (contDiff_kineticEnergy_of_diag _ (fun _ ↦ M) (metricG_singleParticle3DSystem M hM)
      (linearB_singleParticle3DSystem M hM)
      (scalarC_singleParticle3DSystem M hM)).contDiffAt.of_le le_top
  have hα : ∀ ν : Fin 1, ContDiffAt ℝ 2 (ex6Alpha sgn C ν) (phasePoint q t) := fun ν ↦ by
    fin_cases ν; exact (contDiffAt_ex6Alpha sgn C hC').of_le le_top
  have hU : ContDiffAt ℝ 1 (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (q t, t) :=
    hU₀.comp (q t, t) contDiffAt_fst
  have hbal := energy_balance_voronec hcon ht hq hT hα hU
    (fun i ↦ by simpa only [Fin.sum_univ_one] using hvor i)
  have hU_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ U₀ (q s) :=
    (hq.differentiableAt (by simp)).continuousAt.eventually
      ((hU₀.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  have hC_ev : ∀ᶠ s in 𝓝 t, 0 < C ^ 2 - (indepVel q s 0) ^ 2 - (indepVel q s 1) ^ 2 := by
    have hv0 : ContinuousAt (fun s ↦ indepVel q s 0) t :=
      (differentiableAt_pi.mp (differentiableAt_indepVel hq) 0).continuousAt
    have hv1 : ContinuousAt (fun s ↦ indepVel q s 1) t :=
      (differentiableAt_pi.mp (differentiableAt_indepVel hq) 1).continuousAt
    exact ((continuousAt_const.sub (hv0.pow 2)).sub (hv1.pow 2)).eventually
      (isOpen_Ioi.mem_nhds hC)
  have hev_E : (fun s ↦ systemEnergy (constrainedLagrangian
      (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) (fun pc ↦ U₀ pc.1))
      (phasePoint q s)) =ᶠ[𝓝 t] fun s ↦ -((1 / 2 : ℝ) * M * C ^ 2) - U₀ (q s) := by
    filter_upwards [hU_ev, hC_ev] with s hsU hsC
    have hsC' : 0 < C ^ 2 - ((phasePoint q s).1.2 0) ^ 2 - ((phasePoint q s).1.2 1) ^ 2 := by
      simpa only [phasePoint_fst_snd] using hsC
    have hsU' : DifferentiableAt ℝ U₀ (phasePoint q s).1.1 := by
      simpa only [phasePoint_fst_fst] using hsU
    simpa only [phasePoint_fst_fst] using ex6_systemEnergy M hM sgn C hsgn hsC' hsU'
  have hU_deriv : HasDerivAt (fun s ↦ U₀ (q s))
      (indepVel q t 0 * partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 0 (q t, t) +
        indepVel q t 1 * partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 1 (q t, t) +
        ex6Alpha sgn C 0 (phasePoint q t) *
          partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 2 (q t, t)) t := by
    have hc := hasDerivAt_comp_configTime (hU.differentiableAt one_ne_zero)
      (hq.differentiableAt (by simp)) hcon ht
    have hpt : partialT (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (q t, t) = 0 := by
      rw [partialT_eq_deriv (hU.differentiableAt one_ne_zero)]; simp
    have h0 : (Fin.castAdd 1 (0 : Fin 2) : Fin (2 + 1)) = 0 := rfl
    have h1 : (Fin.castAdd 1 (1 : Fin 2) : Fin (2 + 1)) = 1 := rfl
    have h2 : (Fin.natAdd 2 (0 : Fin 1) : Fin (2 + 1)) = 2 := rfl
    simpa only [Fin.sum_univ_two, Fin.sum_univ_one, h0, h1, h2, hpt, smul_eq_mul, add_zero]
      using hc
  have hE_deriv : deriv (fun s ↦ systemEnergy (constrainedLagrangian
      (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) (fun pc ↦ U₀ pc.1))
      (phasePoint q s)) t =
      -(indepVel q t 0 * partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 0 (q t, t) +
        indepVel q t 1 * partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 1 (q t, t) +
        ex6Alpha sgn C 0 (phasePoint q t) *
          partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 2 (q t, t)) := by
    rw [hev_E.deriv_eq]
    exact ((hasDerivAt_const t (-((1 / 2 : ℝ) * M * C ^ 2))).sub hU_deriv).deriv.trans (by ring)
  have hopen : IsOpen {x : PhaseTime (2 + 1) 2 | 0 < C ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hTstar_const : restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
      (ex6Alpha sgn C) =ᶠ[𝓝 (phasePoint q t)] fun _ ↦ (1 / 2 : ℝ) * M * C ^ 2 :=
    Filter.eventually_of_mem (hopen.mem_nhds hC') fun _ hx ↦
      ex6_restrictedKinetic M hM sgn C hsgn hx
  have hT_diff : DifferentiableAt ℝ (kineticEnergy (singleParticle3DSystem M hM))
      (((phasePoint q t).1.1, liftVel (phasePoint q t).1.2 (fun ν ↦ ex6Alpha sgn C ν
        (phasePoint q t))), (phasePoint q t).2) :=
    (contDiff_kineticEnergy_of_diag _ (fun _ ↦ M) (metricG_singleParticle3DSystem M hM)
      (linearB_singleParticle3DSystem M hM)
      (scalarC_singleParticle3DSystem M hM)).contDiffAt.differentiableAt (by simp)
  have hTstar_diff : DifferentiableAt ℝ (restrictedKinetic
      (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C)) (phasePoint q t) := by
    rw [restrictedKinetic_def]
    exact differentiableAt_restrictToConstraints hT_diff
      (fun ν ↦ (hα ν).differentiableAt (by simp))
  have hUp : DifferentiableAt ℝ (fun x : PhaseTime (2 + 1) 2 ↦ U₀ x.1.1) (phasePoint q t) :=
    hU₀'.comp (phasePoint q t) differentiableAt_fst.fst
  have hLQ : phasePartialQ (constrainedLagrangian
      (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) (fun pc ↦ U₀ pc.1))
      (Fin.natAdd 2 0) (phasePoint q t) =
      partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 2 (q t, t) := by
    rw [constrainedLagrangian_def, phasePartialQ_add (Fin.natAdd 2 0) hTstar_diff hUp,
      phasePartialQ_apply (restrictedKinetic _ _), hTstar_const.fderiv_eq,
      fderiv_const_apply, zero_apply, zero_add,
      phasePartialQ_comp_configTime (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (Fin.natAdd 2 0),
      phasePoint_fst_fst, phasePoint_snd]
    rfl
  have hLT : phasePartialT (constrainedLagrangian
      (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) (fun pc ↦ U₀ pc.1))
      (phasePoint q t) = 0 :=
    phasePartialT_constrained_zero _ (fun _ ↦ M) (ex6Alpha sgn C) U₀ (phasePoint q t)
      (metricG_singleParticle3DSystem M hM) (linearB_singleParticle3DSystem M hM)
      (scalarC_singleParticle3DSystem M hM) (fun ν ↦ (hα ν).differentiableAt (by simp))
      (fun ν ↦ by
        fin_cases ν
        exact phasePartialT_indep_time (n := 2 + 1) (m := 2)
          (fun uv ↦ sgn * Real.sqrt (C ^ 2 - (uv.2 0) ^ 2 - (uv.2 1) ^ 2)) (phasePoint q t)) hU₀'
  have hdep : depMomentum (kineticEnergy (singleParticle3DSystem M hM)) (ex6Alpha sgn C) 0
      (phasePoint q t) = M * ex6Alpha sgn C 0 (phasePoint q t) :=
    depMomentum_of_diag _ (fun _ ↦ M) (ex6Alpha sgn C) (metricG_singleParticle3DSystem M hM)
      (linearB_singleParticle3DSystem M hM)
      ((contDiff_singleParticle3DSystem M hM).contDiffAt.of_le le_top) 0
  have hv_deriv : deriv (fun s ↦ (indepVel q s 0) ^ 2 + (indepVel q s 1) ^ 2) t =
      2 * (indepVel q t 0 * indepAccel q t 0 + indepVel q t 1 * indepAccel q t 1) := by
    have hv (r : Fin 2) : HasDerivAt (fun s ↦ indepVel q s r) (indepAccel q t r) t := by
      rw [indepAccel_apply]
      simpa only [indepVel_apply] using
        (differentiableAt_pi.mp (differentiableAt_indepVel hq) r).hasDerivAt
    exact (((hv 0).pow 2).add ((hv 1).pow 2)).deriv.trans (by ring)
  simp only [Fin.sum_univ_one, hE_deriv, hLQ, hLT, neg_zero, hdep,
    ex6_barB sgn C hC, ex6_barAlpha sgn C hC', ex6Alpha_apply, phasePoint_fst_snd] at hbal
  rw [hv_deriv]
  have hsqrt_ne : Real.sqrt (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hC).ne'
  have hu_ne : C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2 ≠ 0 := hC.ne'
  calc -(partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 0 (q t, t) * indepVel q t 0) -
          partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 1 (q t, t) * indepVel q t 1 +
          sgn * ((indepVel q t 0) ^ 2 + (indepVel q t 1) ^ 2) /
            Real.sqrt (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) *
            partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 2 (q t, t)
      = -sgn * C ^ 2 / ((C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) *
            Real.sqrt (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)) *
          (indepVel q t 0 * indepAccel q t 0 + indepVel q t 1 * indepAccel q t 1) *
          (M * (sgn * Real.sqrt (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2))) := by
        linear_combination hbal
    _ = -((M / 2 : ℝ) * (C ^ 2 / (C ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)) *
          (2 * (indepVel q t 0 * indepAccel q t 0 + indepVel q t 1 * indepAccel q t 1))) := by
        field_simp; rw [hsgn, one_mul]

/-! ### Two 3D particles with equal velocity norms -/

/-- Two-particle 3D system with coordinates `(q₀, q₁, q₂, q₃, q₄, q₅) = (x₁, y₁, z₁, x₂, y₂, z₂)`
(`m = 5` independent, `k = 1` dependent). -/
noncomputable def ex7System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    HolonomicSystem 2 (5 + 1) where
  mass := ![M₁, M₂]
  mass_pos := fun a ↦ by fin_cases a <;> simpa using ‹_›
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (Fin.cases ![p.1 0, p.1 1, p.1 2] (fun _ ↦ ![p.1 3, p.1 4, p.1 5]) a)

/-- Mass vector of `ex7System`. -/
@[simp] theorem ex7System_mass (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (ex7System M₁ M₂ hM₁ hM₂).mass = ![M₁, M₂] := by rfl

/-- Configuration map of `ex7System`. -/
@[simp] theorem ex7System_config (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p : ConfigTime (5 + 1)) (a : Fin 2) :
    (ex7System M₁ M₂ hM₁ hM₂).config p a = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (Fin.cases ![p.1 0, p.1 1, p.1 2] (fun _ ↦ ![p.1 3, p.1 4, p.1 5]) a) := by rfl

private noncomputable def ex7CLM : ConfigTime (5 + 1) →L[ℝ] ParticleSpace 2 :=
  ContinuousLinearMap.pi fun a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun c : Fin 3 ↦
        ((if a = 0 then
          ![ContinuousLinearMap.proj (0 : Fin 6), ContinuousLinearMap.proj 1,
            ContinuousLinearMap.proj 2] c
        else
          ![ContinuousLinearMap.proj (3 : Fin 6), ContinuousLinearMap.proj 4,
            ContinuousLinearMap.proj 5] c)).comp (ContinuousLinearMap.fst ℝ _ _))

private lemma ex7System_config_eq_clm (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (ex7System M₁ M₂ hM₁ hM₂).config = ex7CLM := by
  ext p a c; fin_cases a <;> fin_cases c <;> rfl

private def ex7Slot : Fin (5 + 1) → Fin 2 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

private lemma ex7Slot_injective : Function.Injective ex7Slot := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ex7Slot]

private lemma ex7CLM_basis (k : Fin (5 + 1)) (a : Fin 2) (c : Fin 3) :
    (ex7CLM (Pi.single k 1, 0) a).ofLp c = if (a, c) = ex7Slot k then 1 else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases c <;> simp [ex7CLM, ex7Slot]

/-- Smoothness of `ex7System`. -/
theorem contDiff_ex7System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ContDiff ℝ ⊤ (ex7System M₁ M₂ hM₁ hM₂).config := by
  rw [ex7System_config_eq_clm]; exact ex7CLM.contDiff

/-- Regularity of `ex7System` at every configuration-time point. -/
theorem isRegularAt_ex7System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p : ConfigTime (5 + 1)) : (ex7System M₁ M₂ hM₁ hM₂).IsRegularAt p :=
  isRegularAt_of_slot _ ex7CLM ex7Slot (ex7System_config_eq_clm M₁ M₂ hM₁ hM₂)
    ex7Slot_injective ex7CLM_basis p

/-- Mass-metric tensor entries of `ex7System`: diagonal with `(M₁, M₁, M₁, M₂, M₂, M₂)`. -/
theorem metricG_ex7System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (i j : Fin (5 + 1)) (p : ConfigTime (5 + 1)) :
    metricG (ex7System M₁ M₂ hM₁ hM₂) i j p =
      if i = j then ![M₁, M₁, M₁, M₂, M₂, M₂] i else 0 := by
  rw [metricG_of_slot _ ex7CLM ex7Slot (ex7System_config_eq_clm M₁ M₂ hM₁ hM₂)
    ex7Slot_injective ex7CLM_basis i j p]
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [ex7Slot]
  · simp [hij]

/-- Linear velocity coefficients `b_i` of `ex7System` vanish identically. -/
theorem linearB_ex7System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (i : Fin (5 + 1)) (p : ConfigTime (5 + 1)) :
    linearB (ex7System M₁ M₂ hM₁ hM₂) i p = 0 :=
  linearB_of_clm_zero _ ex7CLM (ex7System_config_eq_clm M₁ M₂ hM₁ hM₂)
    (by ext a c; fin_cases a <;> fin_cases c <;> simp [ex7CLM]) i p

/-- Zeroth-order kinetic term `c` of `ex7System` vanishes identically. -/
theorem scalarC_ex7System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p : ConfigTime (5 + 1)) : scalarC (ex7System M₁ M₂ hM₁ hM₂) p = 0 :=
  scalarC_of_clm_zero _ ex7CLM (ex7System_config_eq_clm M₁ M₂ hM₁ hM₂)
    (by ext a c; fin_cases a <;> fin_cases c <;> simp [ex7CLM]) p

/-- Explicit equal-velocity-norm constraint `q̇₅ = sgn * √(q̇₀² + q̇₁² + q̇₂² - q̇₃² - q̇₄²)` for
two 3D particles. -/
noncomputable def ex7Alpha (sgn : ℝ) : Fin 1 → PhaseTime (5 + 1) 5 → ℝ := fun _ p ↦
  sgn * Real.sqrt
    ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2)

/-- Definitional formula for `ex7Alpha`. -/
theorem ex7Alpha_def (sgn : ℝ) : ex7Alpha sgn = fun _ p ↦ sgn * Real.sqrt
    ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2) := by rfl

/-- Evaluation formula for `ex7Alpha`. -/
@[simp, grind =] theorem ex7Alpha_apply (sgn : ℝ) (ν : Fin 1) (p : PhaseTime (5 + 1) 5) :
    ex7Alpha sgn ν p = sgn * Real.sqrt
      ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2) := by rfl

private lemma contDiffAt_ex7Alpha (sgn : ℝ) {p : PhaseTime (5 + 1) 5}
    (hp : 0 < (p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2) :
    ContDiffAt ℝ ⊤ (ex7Alpha sgn 0) p := by
  rw [show ex7Alpha sgn 0 = fun x ↦ sgn * Real.sqrt
      ((x.1.2 0) ^ 2 + (x.1.2 1) ^ 2 + (x.1.2 2) ^ 2 - (x.1.2 3) ^ 2 - (x.1.2 4) ^ 2) from
    funext (ex7Alpha_apply sgn 0)]
  exact contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) hp.ne')

/-- Explicit restricted kinetic energy `T* = (1 / 2) (M₁ + M₂) (q̇₀² + q̇₁² + q̇₂²)` under
`ex7Alpha`. -/
theorem ex7_restrictedKinetic (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) {p : PhaseTime (5 + 1) 5}
    (hp : 0 < (p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2) :
    restrictedKinetic (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂)) (ex7Alpha sgn) p =
      (1 / 2 : ℝ) * (M₁ + M₂) * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2) := by
  rw [restrictedKinetic_of_diag _ ![M₁, M₁, M₁, M₂, M₂, M₂] (ex7Alpha sgn)
    (metricG_ex7System M₁ M₂ hM₁ hM₂) (linearB_ex7System M₁ M₂ hM₁ hM₂)
    (scalarC_ex7System M₁ M₂ hM₁ hM₂) p, Fin.sum_univ_five, Fin.sum_univ_one]
  change (1 / 2 : ℝ) * ((M₁ * (p.1.2 0) ^ 2 + M₁ * (p.1.2 1) ^ 2 + M₁ * (p.1.2 2) ^ 2 +
      M₂ * (p.1.2 3) ^ 2 + M₂ * (p.1.2 4) ^ 2) + M₂ * (ex7Alpha sgn 0 p) ^ 2) = _
  simp only [ex7Alpha_apply, mul_pow, Real.sq_sqrt hp.le, hsgn, one_mul]; ring

/-- Euler contraction identity `ᾱ₀ = α₀` for `ex7Alpha` on the positive radicand domain. -/
theorem ex7_barAlpha (sgn : ℝ) {p : PhaseTime (5 + 1) 5}
    (hp : 0 < (p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2) :
    barAlpha (ex7Alpha sgn) 0 p = ex7Alpha sgn 0 p := by
  rw [barAlpha_def, Fin.sum_univ_five]
  let u : PhaseTime (5 + 1) 5 → ℝ := fun x ↦
    (x.1.2 0) ^ 2 + (x.1.2 1) ^ 2 + (x.1.2 2) ^ 2 - (x.1.2 3) ^ 2 - (x.1.2 4) ^ 2
  have hu : u = fun x ↦ ∑ i : Fin 5, ![1, 1, 1, -1, -1] i * (x.1.2 i) ^ 2 := by
    ext x; simp [u, Fin.sum_univ_five]; ring
  have hu_part : ∀ r : Fin 5, phasePartialV u r p = 2 * ![1, 1, 1, -1, -1] r * p.1.2 r :=
      fun r ↦ by
    rw [hu, phasePartialV_sum r (fun i _ ↦ by fun_prop)]
    have hterm : ∀ i : Fin 5,
        phasePartialV (fun x : PhaseTime (5 + 1) 5 ↦ ![1, 1, 1, -1, -1] i * (x.1.2 i) ^ 2) r p =
          if r = i then 2 * ![1, 1, 1, -1, -1] i * p.1.2 i else 0 := fun i ↦ by
      rw [phasePartialV_const_mul _ r (by fun_prop), phasePartialV_vel_sq]; split_ifs <;> ring
    simp [hterm]
  have hpart : ∀ r : Fin 5, phasePartialV (ex7Alpha sgn 0) r p =
      sgn * (2 * ![1, 1, 1, -1, -1] r * p.1.2 r / (2 * Real.sqrt (u p))) := fun r ↦ by
    rw [show ex7Alpha sgn 0 = fun x ↦ sgn * Real.sqrt (u x) from funext (ex7Alpha_apply sgn 0),
      phasePartialV_const_mul sgn r ((by fun_prop : DifferentiableAt ℝ u p).sqrt hp.ne'),
      phasePartialV_sqrt r (by fun_prop : DifferentiableAt ℝ u p) hp.ne', hu_part r]
  simp only [hpart, ex7Alpha_apply]
  have hsq : Real.sqrt (u p) * Real.sqrt (u p) = u p := Real.mul_self_sqrt hp.le
  have hne : Real.sqrt (u p) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  change p.1.2 0 * (sgn * (2 * 1 * p.1.2 0 / (2 * Real.sqrt (u p)))) +
      p.1.2 1 * (sgn * (2 * 1 * p.1.2 1 / (2 * Real.sqrt (u p)))) +
      p.1.2 2 * (sgn * (2 * 1 * p.1.2 2 / (2 * Real.sqrt (u p)))) +
      p.1.2 3 * (sgn * (2 * -1 * p.1.2 3 / (2 * Real.sqrt (u p)))) +
      p.1.2 4 * (sgn * (2 * -1 * p.1.2 4 / (2 * Real.sqrt (u p)))) = sgn * Real.sqrt (u p)
  calc _ = sgn * u p / Real.sqrt (u p) := by simp only [u]; field_simp; ring
    _ = sgn * Real.sqrt (u p) := by rw [div_eq_iff hne, mul_assoc, hsq]

/-- Energy-balance kinematic coefficient `B̄₀` vanishes for `ex7Alpha` on the positive radicand
domain. -/
theorem ex7_barB (sgn : ℝ) {p : PhaseTime (5 + 1) 5}
    (hp : 0 < (p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2)
    (accel : Fin 5 → ℝ) : barB (ex7Alpha sgn) 0 p accel = 0 := by
  have hopen : IsOpen {x : PhaseTime (5 + 1) 5 |
      0 < (x.1.2 0) ^ 2 + (x.1.2 1) ^ 2 + (x.1.2 2) ^ 2 - (x.1.2 3) ^ 2 - (x.1.2 4) ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hnhds : barAlpha (ex7Alpha sgn) 0 =ᶠ[𝓝 p] ex7Alpha sgn 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) fun _ hx ↦ ex7_barAlpha sgn hx
  have ht0 : phasePartialT (ex7Alpha sgn 0) p = 0 :=
    phasePartialT_indep_time (fun uv ↦ sgn * Real.sqrt
      ((uv.2 0) ^ 2 + (uv.2 1) ^ 2 + (uv.2 2) ^ 2 - (uv.2 3) ^ 2 - (uv.2 4) ^ 2)) p
  exact barB_eq_zero_of_eventuallyEq 0 hnhds (fun μ ↦ by fin_cases μ; exact ex7_barAlpha sgn hp)
    ht0 accel

/-- Explicit mechanical energy `T* - U₀(q)` for two 3D particles with equal velocity norms. -/
noncomputable def ex7Energy (M₁ M₂ : ℝ) (U₀ : (Fin (5 + 1) → ℝ) → ℝ)
    (p : PhaseTime (5 + 1) 5) : ℝ :=
  (1 / 2 : ℝ) * (M₁ + M₂) * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2) - U₀ p.1.1

/-- Definitional formula for `ex7Energy`. -/
theorem ex7Energy_def (M₁ M₂ : ℝ) (U₀ : (Fin (5 + 1) → ℝ) → ℝ) (p : PhaseTime (5 + 1) 5) :
    ex7Energy M₁ M₂ U₀ p =
      (1 / 2 : ℝ) * (M₁ + M₂) * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2) - U₀ p.1.1 := by
  rfl

/-- Explicit `systemEnergy` formula for `ex7System` with stationary potential `U(q, t) = U₀ q`. -/
theorem ex7_systemEnergy (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) {U₀ : (Fin (5 + 1) → ℝ) → ℝ} {p : PhaseTime (5 + 1) 5}
    (hp : 0 < (p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2 - (p.1.2 3) ^ 2 - (p.1.2 4) ^ 2)
    (hU₀ : DifferentiableAt ℝ U₀ p.1.1) :
    systemEnergy (constrainedLagrangian (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂))
        (ex7Alpha sgn) (fun pc ↦ U₀ pc.1)) p = ex7Energy M₁ M₂ U₀ p := by
  rw [systemEnergy_eq_restrictedKinetic_sub _ (ex7Alpha sgn) U₀ p
      ((contDiff_ex7System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top)
      (linearB_ex7System M₁ M₂ hM₁ hM₂) (scalarC_ex7System M₁ M₂ hM₁ hM₂)
      (fun ν ↦ by fin_cases ν; exact (contDiffAt_ex7Alpha sgn hp).differentiableAt (by simp))
      (fun ν ↦ by fin_cases ν; exact ex7_barAlpha sgn hp) hU₀,
    ex7_restrictedKinetic M₁ M₂ hM₁ hM₂ sgn hsgn hp, ex7Energy_def]

/-- Conservation of `ex7Energy` along `C^2` trajectories of `ex7System` satisfying the Voronec
equations with stationary potential `U₀` and positive constraint radicand. -/
theorem ex7_energy_conserved (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) {U₀ : (Fin (5 + 1) → ℝ) → ℝ} {q : ℝ → Fin (5 + 1) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints (ex7Alpha sgn) q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hU₀ : ∀ t ∈ I, ContDiffAt ℝ 1 U₀ (q t))
    (hp : ∀ t ∈ I, 0 < (indepVel q t 0) ^ 2 + (indepVel q t 1) ^ 2 + (indepVel q t 2) ^ 2 -
      (indepVel q t 3) ^ 2 - (indepVel q t 4) ^ 2)
    (hvor : ∀ t ∈ I, ∀ i : Fin 5,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂))
          (ex7Alpha sgn)) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂)) (ex7Alpha sgn))
          (Fin.castAdd 1 i) (phasePoint q t) -
        phasePartialQ (restrictedKinetic (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂)) (ex7Alpha sgn))
          (Fin.natAdd 5 0) (phasePoint q t) * phasePartialV (ex7Alpha sgn 0) i (phasePoint q t) -
        coeffB (ex7Alpha sgn) i 0 (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂)) (ex7Alpha sgn) 0
            (phasePoint q t) =
      partialQ (fun pc : ConfigTime (5 + 1) ↦ U₀ pc.1) (Fin.castAdd 1 i) (q t, t) +
        phasePartialV (ex7Alpha sgn 0) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime (5 + 1) ↦ U₀ pc.1) (Fin.natAdd 5 0) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ex7Energy M₁ M₂ U₀ (phasePoint q t₁) = ex7Energy M₁ M₂ U₀ (phasePoint q t₂) := by
  have hp' : ∀ t ∈ I, 0 < ((phasePoint q t).1.2 0) ^ 2 + ((phasePoint q t).1.2 1) ^ 2 +
      ((phasePoint q t).1.2 2) ^ 2 - ((phasePoint q t).1.2 3) ^ 2 -
      ((phasePoint q t).1.2 4) ^ 2 := fun t ht ↦ by simpa only [phasePoint_fst_snd] using hp t ht
  have hU₀' : ∀ t ∈ I, DifferentiableAt ℝ U₀ (phasePoint q t).1.1 := fun t ht ↦ by
    simpa only [phasePoint_fst_fst] using (hU₀ t ht).differentiableAt one_ne_zero
  have hT : ∀ t ∈ I, ContDiffAt ℝ 2 (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂))
      (fullPhasePoint q t) := fun t _ ↦
    (contDiff_kineticEnergy_of_diag _ ![M₁, M₁, M₁, M₂, M₂, M₂] (metricG_ex7System M₁ M₂ hM₁ hM₂)
      (linearB_ex7System M₁ M₂ hM₁ hM₂) (scalarC_ex7System M₁ M₂ hM₁ hM₂)).contDiffAt.of_le le_top
  have hα : ∀ t ∈ I, ∀ ν : Fin 1, ContDiffAt ℝ 2 (ex7Alpha sgn ν) (phasePoint q t) :=
    fun t ht ν ↦ by fin_cases ν; exact (contDiffAt_ex7Alpha sgn (hp' t ht)).of_le le_top
  have hU : ∀ t ∈ I, ContDiffAt ℝ 1 (fun pc : ConfigTime (5 + 1) ↦ U₀ pc.1) (q t, t) :=
    fun t ht ↦ (hU₀ t ht).comp (q t, t) contDiffAt_fst
  have hbal : ∀ t ∈ I,
      (∑ ν : Fin 1,
          (barAlpha (ex7Alpha sgn) ν (phasePoint q t) - ex7Alpha sgn ν (phasePoint q t)) *
          phasePartialQ (constrainedLagrangian (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂))
            (ex7Alpha sgn) (fun pc ↦ U₀ pc.1)) (Fin.natAdd 5 ν) (phasePoint q t)) +
        (∑ ν : Fin 1, barB (ex7Alpha sgn) ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂)) (ex7Alpha sgn) ν
            (phasePoint q t)) -
        phasePartialT (constrainedLagrangian (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂))
          (ex7Alpha sgn) (fun pc ↦ U₀ pc.1)) (phasePoint q t) = 0 := fun t ht ↦ by
    have hLT : phasePartialT (constrainedLagrangian (kineticEnergy (ex7System M₁ M₂ hM₁ hM₂))
        (ex7Alpha sgn) (fun pc ↦ U₀ pc.1)) (phasePoint q t) = 0 :=
      phasePartialT_constrained_zero _ ![M₁, M₁, M₁, M₂, M₂, M₂] (ex7Alpha sgn) U₀
        (phasePoint q t) (metricG_ex7System M₁ M₂ hM₁ hM₂) (linearB_ex7System M₁ M₂ hM₁ hM₂)
        (scalarC_ex7System M₁ M₂ hM₁ hM₂) (fun ν ↦ (hα t ht ν).differentiableAt (by simp))
        (fun ν ↦ by
          fin_cases ν
          exact phasePartialT_indep_time (n := 5 + 1) (m := 5) (fun uv ↦ sgn * Real.sqrt
            ((uv.2 0) ^ 2 + (uv.2 1) ^ 2 + (uv.2 2) ^ 2 - (uv.2 3) ^ 2 - (uv.2 4) ^ 2))
            (phasePoint q t)) (hU₀' t ht)
    simp only [Fin.sum_univ_one, ex7_barAlpha sgn (hp' t ht), ex7_barB sgn (hp' t ht), hLT,
      sub_self, zero_mul, add_zero]
  have heq := energy_conserved_voronec hI hconn hcon hq hT hα hU
    (fun t ht i ↦ by simpa only [Fin.sum_univ_one] using hvor t ht i) hbal ht₁ ht₂
  rw [ex7_systemEnergy M₁ M₂ hM₁ hM₂ sgn hsgn (hp' t₁ ht₁) (hU₀' t₁ ht₁),
    ex7_systemEnergy M₁ M₂ hM₁ hM₂ sgn hsgn (hp' t₂ ht₂) (hU₀' t₂ ht₂)] at heq
  exact heq

end

end Papers.arxiv_2107_04595
