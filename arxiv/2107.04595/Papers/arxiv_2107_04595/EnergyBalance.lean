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

public import Papers.arxiv_2107_04595.EnergyIdentities

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Energy Balance for Nonlinear Nonholonomic Mechanical Systems

Mechanical energy balance for nonlinear nonholonomic systems in Voronec and Čaplygin form,
conservation on preconnected open time intervals, and the potential-driven `N`-particle
formulation (`arXiv:2107.04595v1`, Section 3).

## Main declarations

* Main Voronec energy balance: `hasDerivAt_systemEnergy_voronec`, `energy_balance_voronec`,
  `energy_balance_voronec_system`.
* Conservation & Čaplygin specialization: `energy_conserved_of_deriv_eq_zero`,
  `energy_conserved_voronec`, `energy_balance_chaplygin`.

## Source correspondence

* Sec. 3 Proposition 2, Eq. (29) (`\label{bilen}`, `main.tex:706-816`):
  `hasDerivAt_systemEnergy_voronec`, `energy_balance_voronec`, `energy_balance_voronec_system`,
  `energy_conserved_of_deriv_eq_zero`, `energy_conserved_voronec`.
* Sec. 3 Corollary 1, Eq. (36) (`\label{bilenchap}`, `main.tex:818-830`):
  `energy_balance_chaplygin` (with explicit $\partial U / \partial q_{m+\mu} = 0$ hypothesis;
  counterexample to the unamended form in `Errata.lean`).

## Formalization notes

* In Sec. 3 Corollary 1 (`\label{bilenchap}`, `main.tex:818-830`), assuming Eq. (17) and Eq.
  (27) does not force $\partial U/\partial q_{m+\mu}
  = 0$: a constant active force along a dependent coordinate gives a linear potential $U$
  with nonzero $\partial U/\partial q_{m+\mu}$. Adding `hUq : ∀ μ, partialQ U (Fin.natAdd m μ)
  (q t, t) = 0` yields the sharp theorem `energy_balance_chaplygin`.
-/

namespace Papers.arxiv_2107_04595

public section

open scoped Topology ContDiff

/-! ### Main Voronec energy balance theorem and conservation -/

/-- `HasDerivAt` form of the nonlinear nonholonomic energy balance along a `C^2` constrained
trajectory satisfying the Voronec equations with a `C^1` force potential `U`. -/
theorem hasDerivAt_systemEnergy_voronec {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ContDiffAt ℝ 1 U (q t, t))
    (hvor : ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T α) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T α) (Fin.castAdd k i) (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic T α) (Fin.natAdd m ν) (phasePoint q t) *
          phasePartialV (α ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T α ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t)) :
    HasDerivAt (fun s ↦ systemEnergy (constrainedLagrangian T α U) (phasePoint q s))
      ((∑ ν : Fin k, (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) *
          phasePartialQ (constrainedLagrangian T α U) (Fin.natAdd m ν) (phasePoint q t)) +
        (∑ ν : Fin k, barB α ν (phasePoint q t) (indepAccel q t) *
          depMomentum T α ν (phasePoint q t)) -
        phasePartialT (constrainedLagrangian T α U) (phasePoint q t)) t := by
  set Tstar := restrictedKinetic T α; set Lstar := constrainedLagrangian T α U
  set p := phasePoint q t
  have hfp := fullPhasePoint_eq_of_satisfiesConstraints hcon ht
  have hT_p : ContDiffAt ℝ 2 T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) := by
    simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp] using hT
  have hTstar : ContDiffAt ℝ 2 Tstar p := by
    rw [show Tstar = restrictToConstraints T α from restrictedKinetic_def T α]
    exact contDiffAt_restrictToConstraints hT_p hα
  have hqd : DifferentiableAt ℝ q t := hq.differentiableAt (by simp)
  have hUd : DifferentiableAt ℝ U (q t, t) := hU.differentiableAt one_ne_zero
  have hev_Tstar : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Tstar (phasePoint q s) :=
    (continuousAt_phasePoint hq).eventually
      ((hTstar.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
  have hev_U : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ U (q s, s) :=
    (hqd.continuousAt.prodMk continuousAt_id).eventually
      ((hU.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  have hev_eq : (fun s ↦ systemEnergy Lstar (phasePoint q s)) =ᶠ[𝓝 t]
      fun s ↦ ((∑ i : Fin m, indepVel q s i * phasePartialV Tstar i (phasePoint q s)) -
        Tstar (phasePoint q s)) - U (q s, s) := by
    filter_upwards [hev_Tstar, hev_U] with s hsT hsU
    have hsU' : DifferentiableAt ℝ U ((phasePoint q s).1.1, (phasePoint q s).2) := by
      simpa only [phasePoint_fst_fst, phasePoint_snd] using hsU
    simpa only [Lstar, Tstar, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using
      systemEnergy_constrainedLagrangian_eq hsT hsU'
  have hpot : HasDerivAt (fun s ↦ U (q s, s)) (deriv (fun s ↦ U (q s, s)) t) t :=
    (hasDerivAt_comp_configTime hUd hqd hcon ht).deriv ▸
      (hasDerivAt_comp_configTime hUd hqd hcon ht)
  refine (((hasDerivAt_kinetic_legendre hcon ht hq hTstar).sub hpot).congr_of_eventuallyEq
    hev_eq).congr_deriv ?_
  have hcont_vor : ∑ i : Fin m, indepVel q t i *
      (deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t -
        phasePartialQ Tstar (Fin.castAdd k i) p -
        ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) p * phasePartialV (α ν) i p) =
      (∑ ν : Fin k, barB α ν p (indepAccel q t) * depMomentum T α ν p) +
        (deriv (fun s ↦ U (q s, s)) t - partialT U (q t, t) +
          ∑ ν : Fin k, partialQ U (Fin.natAdd m ν) (q t, t) * (barAlpha α ν p - α ν p)) := by
    have hmul : ∀ i : Fin m, indepVel q t i *
        (deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t -
          phasePartialQ Tstar (Fin.castAdd k i) p -
          ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) p * phasePartialV (α ν) i p) =
        indepVel q t i * (∑ ν : Fin k, coeffB α i ν p (indepAccel q t) * depMomentum T α ν p) +
          indepVel q t i * (partialQ U (Fin.castAdd k i) (q t, t) +
            ∑ ν : Fin k, phasePartialV (α ν) i p * partialQ U (Fin.natAdd m ν) (q t, t)) := by
      intro i; have hi := hvor i
      linarith [mul_sub (indepVel q t i)
        (deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t -
          phasePartialQ Tstar (Fin.castAdd k i) p -
          ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) p * phasePartialV (α ν) i p)
        (∑ ν : Fin k, coeffB α i ν p (indepAccel q t) * depMomentum T α ν p),
        congr_arg (indepVel q t i * ·) hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hmul i, Finset.sum_add_distrib]; congr 1
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← sum_vel_coeffB_eq_barB (hα ν), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · exact sum_vel_potential_force_eq hcon ht hqd hUd
  have hUp : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ U (x.1.1, x.2)) p := by
    have hpU : DifferentiableAt ℝ U (p.1.1, p.2) := by
      simpa only [p, phasePoint_fst_fst, phasePoint_snd] using hUd
    exact hpU.comp p ((differentiableAt_fst.fst).prodMk differentiableAt_snd)
  have hTstar_d : DifferentiableAt ℝ Tstar p := hTstar.differentiableAt (by simp)
  have hLQ : ∀ ν : Fin k, phasePartialQ Lstar (Fin.natAdd m ν) p =
      phasePartialQ Tstar (Fin.natAdd m ν) p + partialQ U (Fin.natAdd m ν) (q t, t) := fun ν ↦ by
    rw [show Lstar = fun x ↦ Tstar x + U (x.1.1, x.2) from constrainedLagrangian_def T α U,
      phasePartialQ_add (Fin.natAdd m ν) hTstar_d hUp, phasePartialQ_comp_configTime]
    simp only [p, phasePoint_fst_fst, phasePoint_snd]
  have hLT : phasePartialT Lstar p = phasePartialT Tstar p + partialT U (q t, t) := by
    rw [show Lstar = fun x ↦ Tstar x + U (x.1.1, x.2) from constrainedLagrangian_def T α U,
      phasePartialT_add hTstar_d hUp, phasePartialT_comp_configTime]
    simp only [p, phasePoint_fst_fst, phasePoint_snd]
  simp only [hLQ, hLT]
  have hcomb : ∑ ν : Fin k, (barAlpha α ν p - α ν p) *
      (phasePartialQ Tstar (Fin.natAdd m ν) p + partialQ U (Fin.natAdd m ν) (q t, t)) =
      (∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) p * (barAlpha α ν p - α ν p)) +
        ∑ ν : Fin k, partialQ U (Fin.natAdd m ν) (q t, t) * (barAlpha α ν p - α ν p) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
  linarith

/-- Nonlinear nonholonomic energy balance: along any `C^2` trajectory `q` satisfying the explicit
kinematic constraints `α` and the Voronec equations of motion with a `C^1` force potential `U`,
`dE*/dt - ∑ ν, (ᾱ_ν - α_ν)(∂L*/∂q_{m+ν}) - ∑ ν, B̄_ν (∂T/∂q̇_{m+ν}) = -∂L*/∂t`. -/
theorem energy_balance_voronec {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ContDiffAt ℝ 1 U (q t, t))
    (hvor : ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T α) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T α) (Fin.castAdd k i) (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic T α) (Fin.natAdd m ν) (phasePoint q t) *
          phasePartialV (α ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T α ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t)) :
    deriv (fun s ↦ systemEnergy (constrainedLagrangian T α U) (phasePoint q s)) t -
        (∑ ν : Fin k, (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) *
          phasePartialQ (constrainedLagrangian T α U) (Fin.natAdd m ν) (phasePoint q t)) -
        (∑ ν : Fin k, barB α ν (phasePoint q t) (indepAccel q t) *
          depMomentum T α ν (phasePoint q t)) =
      -phasePartialT (constrainedLagrangian T α U) (phasePoint q t) := by
  linarith [(hasDerivAt_systemEnergy_voronec hcon ht hq hT hα hU hvor).deriv]

/-- Energy balance specialized to an `N`-particle holonomic system `sys` with kinetic energy
`kineticEnergy sys` and ambient force potential `U_amb`. -/
theorem energy_balance_voronec_system {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {U_amb : ParticleSpace N × ℝ → ℝ}
    {F_act : ℝ → ParticleSpace N} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hsys : ContDiffAt ℝ 3 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ContDiffAt ℝ 1 U_amb (sys.config (q t, t), t))
    (hgrad : ∀ W : ParticleSpace N,
      euclidDot (F_act t) W = fderiv ℝ U_amb (sys.config (q t, t), t) (W, 0))
    (hvor : ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd m ν)
          (phasePoint q t) * phasePartialV (α ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
      genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          genForce sys (F_act t) (Fin.natAdd m ν) (q t, t)) :
    deriv (fun s ↦ systemEnergy (constrainedLagrangian (kineticEnergy sys) α
        (restrictedPotential sys U_amb)) (phasePoint q s)) t -
        (∑ ν : Fin k, (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) *
          phasePartialQ (constrainedLagrangian (kineticEnergy sys) α
            (restrictedPotential sys U_amb)) (Fin.natAdd m ν) (phasePoint q t)) -
        (∑ ν : Fin k, barB α ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
      -phasePartialT (constrainedLagrangian (kineticEnergy sys) α
        (restrictedPotential sys U_amb)) (phasePoint q t) := by
  have hT2 : ContDiffAt ℝ 2 (kineticEnergy sys) (fullPhasePoint q t) :=
    contDiffAt_kineticEnergy (r := 2) sys (by
      simpa only [fullPhasePoint_fst_fst, fullPhasePoint_snd,
        show (2 + 1 : ℕ∞ω) = 3 by norm_num] using hsys)
  have hUc : ContDiffAt ℝ 1 (restrictedPotential sys U_amb) (q t, t) :=
    contDiffAt_restrictedPotential sys U_amb hU (hsys.of_le (by simp))
  have hgen : ∀ j, genForce sys (F_act t) j (q t, t) =
      partialQ (restrictedPotential sys U_amb) j (q t, t) :=
    genForce_eq_partialQ_restrictedPotential sys U_amb (hU.differentiableAt one_ne_zero)
      (hsys.differentiableAt (by simp)) hgrad
  refine energy_balance_voronec hcon ht hq hT2 hα hUc fun i ↦ ?_
  simpa only [hgen] using hvor i

/-- Constancy of the constrained mechanical energy `systemEnergy Lstar` along a trajectory on a
preconnected open time domain `I` when its time derivative vanishes throughout `I`. -/
theorem energy_conserved_of_deriv_eq_zero {m k : ℕ}
    {Lstar : PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hdiff : DifferentiableOn ℝ (fun s ↦ systemEnergy Lstar (phasePoint q s)) I)
    (hderiv : ∀ t ∈ I, deriv (fun s ↦ systemEnergy Lstar (phasePoint q s)) t = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    systemEnergy Lstar (phasePoint q t₁) = systemEnergy Lstar (phasePoint q t₂) :=
  hI.is_const_of_deriv_eq_zero hconn hdiff (fun t ht ↦ hderiv t ht) ht₁ ht₂

/-- Conservation of `systemEnergy (constrainedLagrangian T α U)` on a preconnected open interval
`I` when all remaining right-hand and constraint-balance terms vanish throughout `I`. -/
theorem energy_conserved_voronec {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hcon : SatisfiesConstraints α q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hT : ∀ t ∈ I, ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ t ∈ I, ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (q t, t))
    (hvor : ∀ t ∈ I, ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T α) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T α) (Fin.castAdd k i) (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic T α) (Fin.natAdd m ν) (phasePoint q t) *
          phasePartialV (α ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T α ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t))
    (hbal0 : ∀ t ∈ I,
      (∑ ν : Fin k, (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) *
          phasePartialQ (constrainedLagrangian T α U) (Fin.natAdd m ν) (phasePoint q t)) +
        (∑ ν : Fin k, barB α ν (phasePoint q t) (indepAccel q t) *
          depMomentum T α ν (phasePoint q t)) -
        phasePartialT (constrainedLagrangian T α U) (phasePoint q t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    systemEnergy (constrainedLagrangian T α U) (phasePoint q t₁) =
      systemEnergy (constrainedLagrangian T α U) (phasePoint q t₂) := by
  refine energy_conserved_of_deriv_eq_zero hI hconn (fun t ht ↦ ?_) (fun t ht ↦ ?_) ht₁ ht₂
  · exact (hasDerivAt_systemEnergy_voronec hcon ht (hq t ht) (hT t ht) (hα t ht) (hU t ht)
      (hvor t ht)).differentiableAt.differentiableWithinAt
  · exact ((hasDerivAt_systemEnergy_voronec hcon ht (hq t ht) (hT t ht) (hα t ht) (hU t ht)
      (hvor t ht)).deriv).trans (hbal0 t ht)

/-! ### Repaired Čaplygin energy balance specialization -/

/-- Repaired energy balance for nonlinear Čaplygin systems: when `T`, every constraint `α ν`,
and the force potential `U` have vanishing partial derivatives with respect to all dependent
coordinates `q_{m+μ}` at `t`, the Voronec energy balance reduces to
`dE*/dt - ∑ ν, (d/dt (ᾱ_ν - α_ν) + ∂α_ν/∂t)(∂T/∂q̇_{m+ν}) = -∂L*/∂t`. -/
theorem energy_balance_chaplygin {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ContDiffAt ℝ 1 U (q t, t))
    (hTq : ∀ μ : Fin k, phasePartialQ T (Fin.natAdd m μ) (fullPhasePoint q t) = 0)
    (hαq : ∀ ν μ : Fin k, phasePartialQ (α ν) (Fin.natAdd m μ) (phasePoint q t) = 0)
    (hUq : ∀ μ : Fin k, partialQ U (Fin.natAdd m μ) (q t, t) = 0)
    (hvor : ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T α) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T α) (Fin.castAdd k i) (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic T α) (Fin.natAdd m ν) (phasePoint q t) *
          phasePartialV (α ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T α ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t)) :
    deriv (fun s ↦ systemEnergy (constrainedLagrangian T α U) (phasePoint q s)) t -
        ∑ ν : Fin k,
          (deriv (fun s ↦ barAlpha α ν (phasePoint q s) - α ν (phasePoint q s)) t +
            phasePartialT (α ν) (phasePoint q t)) * depMomentum T α ν (phasePoint q t) =
      -phasePartialT (constrainedLagrangian T α U) (phasePoint q t) := by
  have hbal := energy_balance_voronec hcon ht hq hT hα hU hvor
  set p := phasePoint q t
  have hfp := fullPhasePoint_eq_of_satisfiesConstraints hcon ht
  have hT_p : ContDiffAt ℝ 2 T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) := by
    simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp] using hT
  have hTstar_d : DifferentiableAt ℝ (restrictedKinetic T α) p := by
    rw [restrictedKinetic_def]
    exact (contDiffAt_restrictToConstraints hT_p hα).differentiableAt (by simp)
  have hUp : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ U (x.1.1, x.2)) p := by
    have hpU : DifferentiableAt ℝ U (p.1.1, p.2) := by
      simpa only [p, phasePoint_fst_fst, phasePoint_snd] using hU.differentiableAt one_ne_zero
    exact hpU.comp p ((differentiableAt_fst.fst).prodMk differentiableAt_snd)
  have hLQ : ∀ ν : Fin k,
      phasePartialQ (constrainedLagrangian T α U) (Fin.natAdd m ν) p = 0 := fun ν ↦ by
    rw [constrainedLagrangian_def, phasePartialQ_add (Fin.natAdd m ν) hTstar_d hUp,
      phasePartialQ_comp_configTime, restrictedKinetic_def,
      phasePartialQ_restrictToConstraints (hT_p.differentiableAt (by simp))
        (fun μ ↦ (hα μ).differentiableAt (by simp))]
    have hTqν : phasePartialQ T (Fin.natAdd m ν)
        ((p.1.1, liftVel p.1.2 (fun μ ↦ α μ p)), p.2) = 0 := by
      simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp] using hTq ν
    have hUqν : partialQ U (Fin.natAdd m ν) (p.1.1, p.2) = 0 := by
      simpa only [p, phasePoint_fst_fst, phasePoint_snd] using hUq ν
    simp [hTqν, hαq, hUqν]
  have hbarB : ∀ ν : Fin k, barB α ν p (indepAccel q t) =
      deriv (fun s ↦ barAlpha α ν (phasePoint q s) - α ν (phasePoint q s)) t +
        phasePartialT (α ν) p := fun ν ↦ by
    rw [barB_eq_deriv_sub hcon ht hq (hα ν)]; simp [p, hαq ν]
  simp only [p, hLQ, mul_zero, Finset.sum_const_zero, sub_zero, hbarB] at hbal
  exact hbal

end

end Papers.arxiv_2107_04595
