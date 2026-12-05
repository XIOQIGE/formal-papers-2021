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

public import Papers.arxiv_2107_04595.HolonomicSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Potential Forces, Holonomic Energy Balance, and Kinematic Energy Identities

Restricted force potentials, unconstrained holonomic energy balance and conservation, Voronec
kinematic power contractions for `barAlpha` and `barB`, and explicit quadratic-affine mechanical
energy decomposition (`arXiv:2107.04595v1`, Section 3).

## Main declarations

* Potential forces & holonomic balance: `restrictedPotential`,
  `genForce_eq_partialQ_restrictedPotential`, `holonomic_energy_balance`,
  `holonomic_energy_conserved`.
* Trajectory differentiability & `barAlpha` calculus: `differentiableAt_indepVel`,
  `continuousAt_phasePoint`, `differentiableAt_phasePoint`, `differentiableAt_barAlpha`,
  `phasePartialQ_barAlpha`, `phasePartialV_barAlpha`, `phasePartialT_barAlpha`.
* Constrained kinematical identities: `hasDerivAt_kinetic_legendre`,
  `sum_vel_voronec_kinetic_eq`, `sum_coeffB_mul_vel_eq_barB`, `sum_vel_coeffB_eq_barB`,
  `barB_eq_deriv_sub`, `sum_vel_potential_force_eq`, `systemEnergy_constrainedLagrangian_eq`.
* Kinetic energy derivatives & explicit energy formula: `differentiableAt_metricG`,
  `differentiableAt_linearB`, `differentiableAt_scalarC`, `contDiffAt_kineticEnergy`,
  `differentiableAt_kineticEnergy`, `phasePartialV_kineticEnergy`,
  `systemEnergy_kineticEnergy_eq_explicit`.
-/

namespace Papers.arxiv_2107_04595

public section

open scoped Topology ContDiff RealInnerProductSpace

/-! ### Potential forces and holonomic energy balance -/

/-- Restriction `U(q, t) = U_amb(X(q, t), t)` of an ambient force potential
`U_amb : ParticleSpace N × ℝ → ℝ` to the configuration-time space of `sys`. -/
def restrictedPotential {N n : ℕ} (sys : HolonomicSystem N n)
    (U_amb : ParticleSpace N × ℝ → ℝ) (pc : ConfigTime n) : ℝ :=
  U_amb (sys.config pc, pc.2)

section RestrictedPotentialAPI
variable {N n : ℕ} (sys : HolonomicSystem N n) (U_amb : ParticleSpace N × ℝ → ℝ)

/-- Definitional formula for `restrictedPotential`. -/
theorem restrictedPotential_def :
    restrictedPotential sys U_amb = fun pc ↦ U_amb (sys.config pc, pc.2) := by rfl

@[simp, grind =] theorem restrictedPotential_apply (pc : ConfigTime n) :
    restrictedPotential sys U_amb pc = U_amb (sys.config pc, pc.2) := by rfl

/-- Differentiability of `restrictedPotential` from differentiability of the ambient potential
and the configuration map. -/
theorem differentiableAt_restrictedPotential {pc : ConfigTime n}
    (hU : DifferentiableAt ℝ U_amb (sys.config pc, pc.2)) (hc : DifferentiableAt ℝ sys.config pc) :
    DifferentiableAt ℝ (restrictedPotential sys U_amb) pc := by
  rw [restrictedPotential_def]
  exact hU.comp pc (hc.prodMk differentiableAt_snd)

/-- `C^r` smoothness of `restrictedPotential` from smoothness of the ambient potential and
the configuration map. -/
theorem contDiffAt_restrictedPotential {r : ℕ∞ω} {pc : ConfigTime n}
    (hU : ContDiffAt ℝ r U_amb (sys.config pc, pc.2)) (hc : ContDiffAt ℝ r sys.config pc) :
    ContDiffAt ℝ r (restrictedPotential sys U_amb) pc := by
  rw [restrictedPotential_def]
  exact hU.comp pc (hc.prodMk contDiffAt_snd)

/-- Generalized force identity `F^{(q_j)} = ∂U/∂q_j` when the active force `F_act` is the spatial
Euclidean gradient of an ambient potential `U_amb` restricted to `sys.config`. -/
theorem genForce_eq_partialQ_restrictedPotential {F_act : ParticleSpace N} {pc : ConfigTime n}
    (hU : DifferentiableAt ℝ U_amb (sys.config pc, pc.2)) (hc : DifferentiableAt ℝ sys.config pc)
    (hgrad : ∀ W : ParticleSpace N,
      euclidDot F_act W = fderiv ℝ U_amb (sys.config pc, pc.2) (W, 0)) (j : Fin n) :
    genForce sys F_act j pc = partialQ (restrictedPotential sys U_amb) j pc := by
  rw [genForce_def, hgrad (partialQ sys.config j pc),
    partialQ_apply (restrictedPotential sys U_amb)]
  have hemb : HasFDerivAt (fun x : ConfigTime n ↦ (sys.config x, x.2))
      ((fderiv ℝ sys.config pc).prod (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ)) pc :=
    hc.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (restrictedPotential sys U_amb)
      ((fderiv ℝ U_amb (sys.config pc, pc.2)).comp
        ((fderiv ℝ sys.config pc).prod (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ))) pc := by
    rw [restrictedPotential_def]; exact hU.hasFDerivAt.comp pc hemb
  rw [hcomp.fderiv]; simp [partialQ_apply]

end RestrictedPotentialAPI

/-- `C^1` smoothness of a coordinate velocity along a `C^2` trajectory. -/
theorem contDiffAt_coord_deriv {n : ℕ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (j : Fin n) :
    ContDiffAt ℝ 1 (fun s ↦ deriv (fun u ↦ q u j) s) t := by
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hqj : ContDiffAt ℝ (1 + 1) (π ∘ q) t := π.contDiff.contDiffAt.comp t hq
  have hf : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ (fun u ↦ q u j) s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t (hqj.fderiv_right le_rfl)
  simpa only [fderiv_apply_one_eq_deriv] using hf

/-- Differentiability of a coordinate velocity along a `C^2` trajectory. -/
theorem differentiableAt_coord_deriv {n : ℕ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (j : Fin n) :
    DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u j) s) t :=
  (contDiffAt_coord_deriv hq j).differentiableAt one_ne_zero

/-- Differentiability of `indepVel q` at `t` for a `C^2` trajectory `q`. -/
theorem differentiableAt_indepVel {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) : DifferentiableAt ℝ (indepVel q) t := by
  rw [show indepVel q = fun s r ↦ deriv (fun u ↦ q u (Fin.castAdd k r)) s from
    funext fun s ↦ indepVel_def q s]
  exact differentiableAt_pi.mpr fun r ↦ differentiableAt_coord_deriv hq (Fin.castAdd k r)

/-- Continuity of `phasePoint q` at `t` for a `C^2` trajectory `q`. -/
theorem continuousAt_phasePoint {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) : ContinuousAt (phasePoint q) t := by
  rw [show phasePoint q = fun s ↦ ((q s, indepVel q s), s) from funext (phasePoint_def q)]
  exact ((hq.differentiableAt (by simp)).continuousAt.prodMk
    (differentiableAt_indepVel hq).continuousAt).prodMk continuousAt_id

/-- Differentiability of `phasePoint q` at `t` for a `C^2` trajectory `q`. -/
theorem differentiableAt_phasePoint {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) : DifferentiableAt ℝ (phasePoint q) t := by
  rw [show phasePoint q = fun s ↦ ((q s, indepVel q s), s) from funext (phasePoint_def q)]
  exact ((hq.differentiableAt (by simp)).prodMk (differentiableAt_indepVel hq)).prodMk
    differentiableAt_id

private lemma hasDerivAt_fullPhasePoint_comp {n : ℕ} {F : PhaseTime n n → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (fullPhasePoint q t)) (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ F (fullPhasePoint q s))
      ((∑ i : Fin n, deriv (fun u ↦ q u i) t * phasePartialQ F i (fullPhasePoint q t)) +
        (∑ i : Fin n, deriv (fun s ↦ deriv (fun u ↦ q u i) s) t *
          phasePartialV F i (fullPhasePoint q t)) +
        phasePartialT F (fullPhasePoint q t)) t := by
  have hqd : DifferentiableAt ℝ q t := hq.differentiableAt (by simp)
  have hq' : HasDerivAt q (fun i ↦ deriv (fun u ↦ q u i) t) t :=
    hasDerivAt_pi.mpr fun i ↦ (differentiableAt_pi.mp hqd i).hasDerivAt
  have hv' : HasDerivAt (fun s i ↦ deriv (fun u ↦ q u i) s)
      (fun i ↦ deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) t :=
    hasDerivAt_pi.mpr fun i ↦ (differentiableAt_coord_deriv hq i).hasDerivAt
  have hfp : HasDerivAt (fullPhasePoint q)
      (((fun i ↦ deriv (fun u ↦ q u i) t),
        (fun i ↦ deriv (fun s ↦ deriv (fun u ↦ q u i) s) t)), 1) t := by
    have hfp' := (hq'.prodMk hv').prodMk (hasDerivAt_id' t)
    rw [show (fun s ↦ ((q s, fun i ↦ deriv (fun u ↦ q u i) s), s)) = fullPhasePoint q from
      (funext (fullPhasePoint_def q)).symm] at hfp'
    exact hfp'
  refine (hF.hasFDerivAt.comp_hasDerivAt t hfp).congr_deriv ?_
  let L := fderiv ℝ F (fullPhasePoint q t)
  have hexp : (((fun i ↦ deriv (fun u ↦ q u i) t),
        (fun i ↦ deriv (fun s ↦ deriv (fun u ↦ q u i) s) t)), (1 : ℝ)) =
      (∑ i : Fin n, deriv (fun u ↦ q u i) t • ((Pi.single i (1 : ℝ), (0 : Fin n → ℝ)), (0 : ℝ))) +
      (∑ i : Fin n, deriv (fun s ↦ deriv (fun u ↦ q u i) s) t •
        (((0 : Fin n → ℝ), Pi.single i (1 : ℝ)), (0 : ℝ))) + ((0, 0), (1 : ℝ)) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  change L _ = _
  rw [hexp, map_add, map_add, map_sum, map_sum]
  simp_rw [L.map_smul, smul_eq_mul]
  simp only [L, phasePartialQ_apply, phasePartialV_apply, phasePartialT_apply]

private lemma hasDerivAt_holonomic_energy {n : ℕ} {L : PhaseTime n n → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (fullPhasePoint q t))
    (hEL : ∀ i : Fin n, deriv (fun s ↦ phasePartialV L i (fullPhasePoint q s)) t -
      phasePartialQ L i (fullPhasePoint q t) = 0) :
    HasDerivAt
      (fun s ↦ (∑ i : Fin n, deriv (fun u ↦ q u i) s * phasePartialV L i (fullPhasePoint q s)) -
        L (fullPhasePoint q s)) (-phasePartialT L (fullPhasePoint q t)) t := by
  have hfp_diff : DifferentiableAt ℝ (fullPhasePoint q) t := by
    rw [show fullPhasePoint q = fun s ↦ ((q s, fun i ↦ deriv (fun u ↦ q u i) s), s) from
      funext (fullPhasePoint_def q)]
    exact ((hq.differentiableAt (by simp)).prodMk
      (differentiableAt_pi.mpr (differentiableAt_coord_deriv hq))).prodMk differentiableAt_id
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin n, deriv (fun u ↦ q u i) s * phasePartialV L i (fullPhasePoint q s))
      (∑ i : Fin n, (deriv (fun s ↦ deriv (fun u ↦ q u i) s) t *
          phasePartialV L i (fullPhasePoint q t) +
        deriv (fun u ↦ q u i) t * deriv (fun s ↦ phasePartialV L i (fullPhasePoint q s)) t)) t := by
    have hfn : (fun s ↦ ∑ i : Fin n, deriv (fun u ↦ q u i) s *
        phasePartialV L i (fullPhasePoint q s)) =
        ∑ i : Fin n, fun s ↦ deriv (fun u ↦ q u i) s *
          phasePartialV L i (fullPhasePoint q s) := by ext s; simp
    rw [hfn]
    exact HasDerivAt.sum fun i _ ↦ (differentiableAt_coord_deriv hq i).hasDerivAt.mul
      ((differentiableAt_phasePartialV i hL).comp t hfp_diff).hasDerivAt
  refine (hsum.sub
    (hasDerivAt_fullPhasePoint_comp (hL.differentiableAt (by simp)) hq)).congr_deriv ?_
  have hzero : ∑ i : Fin n, deriv (fun u ↦ q u i) t *
      (deriv (fun s ↦ phasePartialV L i (fullPhasePoint q s)) t -
        phasePartialQ L i (fullPhasePoint q t)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hEL i, mul_zero]
  have hsub : ∑ i : Fin n, deriv (fun u ↦ q u i) t *
      (deriv (fun s ↦ phasePartialV L i (fullPhasePoint q s)) t -
        phasePartialQ L i (fullPhasePoint q t)) =
      (∑ i : Fin n, deriv (fun u ↦ q u i) t *
        deriv (fun s ↦ phasePartialV L i (fullPhasePoint q s)) t) -
      ∑ i : Fin n, deriv (fun u ↦ q u i) t * phasePartialQ L i (fullPhasePoint q t) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Finset.sum_add_distrib]; linarith

/-- Energy balance for an unconstrained holonomic Lagrangian `L`: along any `C^2` trajectory `q`
satisfying the Euler–Lagrange equations at `t`, the time derivative of the Legendre energy
`∑ i, q̇_i (∂L/∂q̇_i) - L` equals `-∂L/∂t`. -/
theorem holonomic_energy_balance {n : ℕ} {L : PhaseTime n n → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (fullPhasePoint q t))
    (hEL : ∀ i : Fin n, deriv (fun s ↦ phasePartialV L i (fullPhasePoint q s)) t -
      phasePartialQ L i (fullPhasePoint q t) = 0) :
    deriv (fun s ↦
      (∑ i : Fin n, deriv (fun u ↦ q u i) s * phasePartialV L i (fullPhasePoint q s)) -
        L (fullPhasePoint q s)) t = -phasePartialT L (fullPhasePoint q t) :=
  (hasDerivAt_holonomic_energy hq hL hEL).deriv

/-- Conservation of the Legendre energy along an unconstrained Euler–Lagrange trajectory on a
preconnected open time domain `I` when `∂L/∂t = 0` along the trajectory. -/
theorem holonomic_energy_conserved {n : ℕ} {L : PhaseTime n n → ℝ} {q : ℝ → Fin n → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hL : ∀ t ∈ I, ContDiffAt ℝ 2 L (fullPhasePoint q t))
    (hEL : ∀ t ∈ I, ∀ i : Fin n, deriv (fun s ↦ phasePartialV L i (fullPhasePoint q s)) t -
      phasePartialQ L i (fullPhasePoint q t) = 0)
    (hstat : ∀ t ∈ I, phasePartialT L (fullPhasePoint q t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    (∑ i : Fin n, deriv (fun u ↦ q u i) t₁ * phasePartialV L i (fullPhasePoint q t₁)) -
        L (fullPhasePoint q t₁) =
      (∑ i : Fin n, deriv (fun u ↦ q u i) t₂ * phasePartialV L i (fullPhasePoint q t₂)) -
        L (fullPhasePoint q t₂) := by
  let E : ℝ → ℝ := fun s ↦
    (∑ i : Fin n, deriv (fun u ↦ q u i) s * phasePartialV L i (fullPhasePoint q s)) -
      L (fullPhasePoint q s)
  have hdiff : DifferentiableOn ℝ E I := fun t ht ↦
    (hasDerivAt_holonomic_energy (hq t ht) (hL t ht) (hEL t ht)).differentiableAt
      |>.differentiableWithinAt
  have h0 : I.EqOn (deriv E) 0 := fun t ht ↦ by
    simp [E, holonomic_energy_balance (hq t ht) (hL t ht) (hEL t ht), hstat t ht]
  exact hI.is_const_of_deriv_eq_zero hconn hdiff h0 ht₁ ht₂

/-! ### Constrained kinematical identities for `barAlpha` and `barB` -/

/-- `HasDerivAt` identity for the Legendre transform of `Tstar` along a `C^2` constrained
trajectory, isolating the Voronec kinetic operator and `(ᾱ_ν - α_ν)` terms. -/
theorem hasDerivAt_kinetic_legendre {m k : ℕ} {Tstar : PhaseTime (m + k) m → ℝ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hTstar : ContDiffAt ℝ 2 Tstar (phasePoint q t)) :
    HasDerivAt
      (fun s ↦ (∑ i : Fin m, indepVel q s i * phasePartialV Tstar i (phasePoint q s)) -
        Tstar (phasePoint q s))
      ((∑ i : Fin m, indepVel q t i *
          (deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t -
            phasePartialQ Tstar (Fin.castAdd k i) (phasePoint q t) -
            ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
              phasePartialV (α ν) i (phasePoint q t))) -
        phasePartialT Tstar (phasePoint q t) +
        ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
          (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t))) t := by
  have hqd : DifferentiableAt ℝ q t := hq.differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (indepVel q) t := differentiableAt_indepVel hq
  have hp_diff : DifferentiableAt ℝ (phasePoint q) t := differentiableAt_phasePoint hq
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin m, indepVel q s i * phasePartialV Tstar i (phasePoint q s))
      (∑ i : Fin m, (indepAccel q t i * phasePartialV Tstar i (phasePoint q t) +
        indepVel q t i * deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t)) t := by
    have hfn : (fun s ↦ ∑ i : Fin m, indepVel q s i * phasePartialV Tstar i (phasePoint q s)) =
        ∑ i : Fin m, fun s ↦ indepVel q s i * phasePartialV Tstar i (phasePoint q s) := by
      ext s; simp
    rw [hfn]; refine HasDerivAt.sum fun i _ ↦ ?_
    have h1 : HasDerivAt (fun s ↦ indepVel q s i) (indepAccel q t i) t := by
      rw [indepAccel_apply]
      simpa only [indepVel_apply] using (differentiableAt_pi.mp hvd i).hasDerivAt
    exact h1.mul ((differentiableAt_phasePartialV i hTstar).comp t hp_diff).hasDerivAt
  refine (hsum.sub (hasDerivAt_comp_phaseTime_real (hTstar.differentiableAt (by simp)) hqd hvd
    hcon ht)).congr_deriv ?_
  have hbar : ∀ ν : Fin k, barAlpha α ν (phasePoint q t) =
      ∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t) := fun ν ↦ by
    rw [barAlpha_def, phasePoint_fst_snd]
  simp only [hbar, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin m, indepVel q t i *
      (∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
        phasePartialV (α ν) i (phasePoint q t)) =
      ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
        (∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hlhs : ∑ i : Fin m, indepVel q t i *
      (deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t -
        phasePartialQ Tstar (Fin.castAdd k i) (phasePoint q t) -
        ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
          phasePartialV (α ν) i (phasePoint q t)) =
      (∑ i : Fin m, indepVel q t i * deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t) -
        (∑ i : Fin m, indepVel q t i * phasePartialQ Tstar (Fin.castAdd k i) (phasePoint q t)) -
        ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
          (∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t)) := by
    rw [← hswap, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs : ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
      ((∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t)) -
        α ν (phasePoint q t)) =
      (∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
        (∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t))) -
      ∑ ν : Fin k, α ν (phasePoint q t) *
        phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
  linarith

/-- Contraction of the independent velocities with the kinetic Voronec differential operator
along a `C^2` constrained trajectory, expressed via the Legendre transform of `Tstar` and
`barAlpha`. -/
theorem sum_vel_voronec_kinetic_eq {m k : ℕ} {Tstar : PhaseTime (m + k) m → ℝ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hTstar : ContDiffAt ℝ 2 Tstar (phasePoint q t)) :
    ∑ i : Fin m, indepVel q t i *
        (deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t -
          phasePartialQ Tstar (Fin.castAdd k i) (phasePoint q t) -
          ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
            phasePartialV (α ν) i (phasePoint q t)) =
      deriv (fun s ↦ (∑ i : Fin m, indepVel q s i * phasePartialV Tstar i (phasePoint q s)) -
          Tstar (phasePoint q s)) t +
        phasePartialT Tstar (phasePoint q t) -
        ∑ ν : Fin k, phasePartialQ Tstar (Fin.natAdd m ν) (phasePoint q t) *
          (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) := by
  linarith [(hasDerivAt_kinetic_legendre hcon ht hq hTstar).deriv]

/-- Differentiability of `barAlpha α ν` at `p` for a `C^2` constraint `α ν`. -/
theorem differentiableAt_barAlpha {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m} (hα : ContDiffAt ℝ 2 (α ν) p) :
    DifferentiableAt ℝ (barAlpha α ν) p := by
  rw [show barAlpha α ν = fun x ↦ ∑ i : Fin m, x.1.2 i * phasePartialV (α ν) i x from
    funext fun x ↦ barAlpha_def α x ν]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hv : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 i) p := by fun_prop
  exact hv.mul (differentiableAt_phasePartialV i hα)

/-- Configuration partial derivative of `barAlpha α ν`. -/
theorem phasePartialQ_barAlpha {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m} (hα : ContDiffAt ℝ 2 (α ν) p) (j : Fin (m + k)) :
    phasePartialQ (barAlpha α ν) j p =
      ∑ i : Fin m, p.1.2 i * phasePartialQ (phasePartialV (α ν) i) j p := by
  have hv : ∀ i : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 i) p :=
    fun _ ↦ by fun_prop
  rw [show barAlpha α ν = fun x ↦ ∑ i : Fin m, x.1.2 i * phasePartialV (α ν) i x from
    funext fun x ↦ barAlpha_def α x ν,
    phasePartialQ_sum (F := fun i x ↦ x.1.2 i * phasePartialV (α ν) i x) j
      (fun i _ ↦ (hv i).mul (differentiableAt_phasePartialV i hα))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phasePartialQ_mul j (hv i) (differentiableAt_phasePartialV i hα), phasePartialQ_vel,
    zero_mul, zero_add]

/-- Velocity partial derivative of `barAlpha α ν`. -/
theorem phasePartialV_barAlpha {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m} (hα : ContDiffAt ℝ 2 (α ν) p) (r : Fin m) :
    phasePartialV (barAlpha α ν) r p =
      phasePartialV (α ν) r p +
        ∑ i : Fin m, p.1.2 i * phasePartialV (phasePartialV (α ν) i) r p := by
  have hv : ∀ i : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 i) p :=
    fun _ ↦ by fun_prop
  rw [show barAlpha α ν = fun x ↦ ∑ i : Fin m, x.1.2 i * phasePartialV (α ν) i x from
    funext fun x ↦ barAlpha_def α x ν,
    phasePartialV_sum (F := fun i x ↦ x.1.2 i * phasePartialV (α ν) i x) r
      (fun i _ ↦ (hv i).mul (differentiableAt_phasePartialV i hα))]
  have hsplit : ∑ i : Fin m, phasePartialV (fun x ↦ x.1.2 i * phasePartialV (α ν) i x) r p =
      (∑ i : Fin m, (if r = i then 1 else 0) * phasePartialV (α ν) i p) +
        ∑ i : Fin m, p.1.2 i * phasePartialV (phasePartialV (α ν) i) r p := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phasePartialV_mul r (hv i) (differentiableAt_phasePartialV i hα), phasePartialV_vel]
  rw [hsplit]; simp

/-- Time partial derivative of `barAlpha α ν`. -/
theorem phasePartialT_barAlpha {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m} (hα : ContDiffAt ℝ 2 (α ν) p) :
    phasePartialT (barAlpha α ν) p =
      ∑ i : Fin m, p.1.2 i * phasePartialT (phasePartialV (α ν) i) p := by
  have hv : ∀ i : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 i) p :=
    fun _ ↦ by fun_prop
  rw [show barAlpha α ν = fun x ↦ ∑ i : Fin m, x.1.2 i * phasePartialV (α ν) i x from
    funext fun x ↦ barAlpha_def α x ν,
    phasePartialT_sum (F := fun i x ↦ x.1.2 i * phasePartialV (α ν) i x)
      (fun i _ ↦ (hv i).mul (differentiableAt_phasePartialV i hα))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phasePartialT_mul (hv i) (differentiableAt_phasePartialV i hα), phasePartialT_vel,
    zero_mul, zero_add]

/-- Pointwise phase-space contraction identity `∑ i, B_i^ν v_i = B̄_ν` for any `C^2` explicit
constraint function `α ν`. -/
theorem sum_coeffB_mul_vel_eq_barB {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m} (accel : Fin m → ℝ)
    (hα : ContDiffAt ℝ 2 (α ν) p) :
    ∑ i : Fin m, coeffB α i ν p accel * p.1.2 i = barB α ν p accel := by
  rw [barB_def, phasePartialT_barAlpha hα]
  have hq1 : ∑ r : Fin m, p.1.2 r *
      (phasePartialQ (barAlpha α ν) (Fin.castAdd k r) p -
        phasePartialQ (α ν) (Fin.castAdd k r) p) =
      (∑ i : Fin m, (∑ r : Fin m, p.1.2 r *
        phasePartialQ (phasePartialV (α ν) i) (Fin.castAdd k r) p) * p.1.2 i) -
      ∑ i : Fin m, phasePartialQ (α ν) (Fin.castAdd k i) p * p.1.2 i := by
    have hsub : ∑ r : Fin m, p.1.2 r *
        (phasePartialQ (barAlpha α ν) (Fin.castAdd k r) p -
          phasePartialQ (α ν) (Fin.castAdd k r) p) =
        (∑ r : Fin m, p.1.2 r * phasePartialQ (barAlpha α ν) (Fin.castAdd k r) p) -
          ∑ r : Fin m, p.1.2 r * phasePartialQ (α ν) (Fin.castAdd k r) p := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub]; congr 1
    · simp_rw [phasePartialQ_barAlpha hα, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hq2 : ∑ μ : Fin k, (α μ p * phasePartialQ (barAlpha α ν) (Fin.natAdd m μ) p -
      barAlpha α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p) =
      ∑ i : Fin m, (∑ μ : Fin k,
        (α μ p * phasePartialQ (phasePartialV (α ν) i) (Fin.natAdd m μ) p -
          phasePartialV (α μ) i p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) * p.1.2 i := by
    simp_rw [phasePartialQ_barAlpha hα, barAlpha_def, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  have hv1 : ∑ r : Fin m, accel r *
      (phasePartialV (barAlpha α ν) r p - phasePartialV (α ν) r p) =
      ∑ i : Fin m, (∑ r : Fin m, accel r *
        phasePartialV (phasePartialV (α ν) i) r p) * p.1.2 i := by
    simp_rw [phasePartialV_barAlpha hα, add_sub_cancel_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hlhs : ∑ i : Fin m, coeffB α i ν p accel * p.1.2 i =
      (∑ i : Fin m, (∑ r : Fin m, p.1.2 r *
          phasePartialQ (phasePartialV (α ν) i) (Fin.castAdd k r) p) * p.1.2 i) +
        (∑ i : Fin m, (∑ r : Fin m, accel r *
          phasePartialV (phasePartialV (α ν) i) r p) * p.1.2 i) -
        (∑ i : Fin m, phasePartialQ (α ν) (Fin.castAdd k i) p * p.1.2 i) +
        (∑ i : Fin m, (∑ μ : Fin k,
          (α μ p * phasePartialQ (phasePartialV (α ν) i) (Fin.natAdd m μ) p -
            phasePartialV (α μ) i p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) * p.1.2 i) +
        (∑ i : Fin m, p.1.2 i * phasePartialT (phasePartialV (α ν) i) p) := by
    simp_rw [coeffB_def, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Trajectory contraction identity `∑ i, B_i^ν q̇_i = B̄_ν` along `phasePoint q` for a `C^2`
explicit constraint function `α ν`. -/
theorem sum_vel_coeffB_eq_barB {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {t : ℝ} {ν : Fin k}
    (hα : ContDiffAt ℝ 2 (α ν) (phasePoint q t)) :
    ∑ i : Fin m, coeffB α i ν (phasePoint q t) (indepAccel q t) * indepVel q t i =
      barB α ν (phasePoint q t) (indepAccel q t) := by
  simpa only [phasePoint_fst_snd] using sum_coeffB_mul_vel_eq_barB (indepAccel q t) hα

/-- Total-derivative representation of `barB`: along a `C^2` constrained trajectory,
`B̄_ν = d/dt (ᾱ_ν - α_ν) - ∑ μ, (∂α_ν/∂q_{m+μ})(ᾱ_μ - α_μ) + ∂α_ν/∂t`. -/
theorem barB_eq_deriv_sub {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ} {ν : Fin k}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hα : ContDiffAt ℝ 2 (α ν) (phasePoint q t)) :
    barB α ν (phasePoint q t) (indepAccel q t) =
      deriv (fun s ↦ barAlpha α ν (phasePoint q s) - α ν (phasePoint q s)) t -
        (∑ μ : Fin k, phasePartialQ (α ν) (Fin.natAdd m μ) (phasePoint q t) *
          (barAlpha α μ (phasePoint q t) - α μ (phasePoint q t))) +
        phasePartialT (α ν) (phasePoint q t) := by
  have hbar_diff : DifferentiableAt ℝ (barAlpha α ν) (phasePoint q t) :=
    differentiableAt_barAlpha hα
  have hα_diff : DifferentiableAt ℝ (α ν) (phasePoint q t) := hα.differentiableAt (by simp)
  have hd := deriv_comp_phaseTime_real (F := fun x ↦ barAlpha α ν x - α ν x)
    (hbar_diff.sub hα_diff) (hq.differentiableAt (by simp)) (differentiableAt_indepVel hq) hcon ht
  rw [hd, barB_def]
  simp only [phasePartialQ_sub _ hbar_diff hα_diff, phasePartialV_sub _ hbar_diff hα_diff,
    phasePartialT_sub hbar_diff hα_diff, phasePoint_fst_snd]
  have hμ : (∑ μ : Fin k, α μ (phasePoint q t) *
        (phasePartialQ (barAlpha α ν) (Fin.natAdd m μ) (phasePoint q t) -
          phasePartialQ (α ν) (Fin.natAdd m μ) (phasePoint q t))) -
      (∑ μ : Fin k, phasePartialQ (α ν) (Fin.natAdd m μ) (phasePoint q t) *
        (barAlpha α μ (phasePoint q t) - α μ (phasePoint q t))) =
      ∑ μ : Fin k, (α μ (phasePoint q t) *
        phasePartialQ (barAlpha α ν) (Fin.natAdd m μ) (phasePoint q t) -
        barAlpha α μ (phasePoint q t) *
          phasePartialQ (α ν) (Fin.natAdd m μ) (phasePoint q t)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun μ _ ↦ by ring
  linarith

/-- Virtual power identity for potential forces along a constrained trajectory:
`∑ i, q̇_i (∂U/∂q_i + ∑ ν, (∂α_ν/∂q̇_i)(∂U/∂q_{m+ν})) = dU/dt - ∂U/∂t`
`+ ∑ ν, (∂U/∂q_{m+ν})(ᾱ_ν - α_ν)`. -/
theorem sum_vel_potential_force_eq {m k : ℕ} {U : ConfigTime (m + k) → ℝ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : DifferentiableAt ℝ q t) (hU : DifferentiableAt ℝ U (q t, t)) :
    ∑ i : Fin m, indepVel q t i *
        (partialQ U (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
            partialQ U (Fin.natAdd m ν) (q t, t)) =
      deriv (fun s ↦ U (q s, s)) t - partialT U (q t, t) +
        ∑ ν : Fin k, partialQ U (Fin.natAdd m ν) (q t, t) *
          (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) := by
  have hd : deriv (fun s ↦ U (q s, s)) t =
      (∑ i : Fin m, indepVel q t i * partialQ U (Fin.castAdd k i) (q t, t)) +
        (∑ ν : Fin k, α ν (phasePoint q t) * partialQ U (Fin.natAdd m ν) (q t, t)) +
        partialT U (q t, t) := by
    simpa only [smul_eq_mul] using (hasDerivAt_comp_configTime hU hq hcon ht).deriv
  rw [hd]
  have hbar : ∀ ν : Fin k, barAlpha α ν (phasePoint q t) =
      ∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t) := fun ν ↦ by
    rw [barAlpha_def, phasePoint_fst_snd]
  simp only [hbar]
  have hswap : ∑ i : Fin m, indepVel q t i *
      (∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
        partialQ U (Fin.natAdd m ν) (q t, t)) =
      ∑ ν : Fin k, partialQ U (Fin.natAdd m ν) (q t, t) *
        (∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hlhs : ∑ i : Fin m, indepVel q t i *
      (partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t)) =
      (∑ i : Fin m, indepVel q t i * partialQ U (Fin.castAdd k i) (q t, t)) +
        ∑ ν : Fin k, partialQ U (Fin.natAdd m ν) (q t, t) *
          (∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t)) := by
    rw [← hswap, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs : ∑ ν : Fin k, partialQ U (Fin.natAdd m ν) (q t, t) *
      ((∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t)) -
        α ν (phasePoint q t)) =
      (∑ ν : Fin k, partialQ U (Fin.natAdd m ν) (q t, t) *
        (∑ i : Fin m, indepVel q t i * phasePartialV (α ν) i (phasePoint q t))) -
      ∑ ν : Fin k, α ν (phasePoint q t) * partialQ U (Fin.natAdd m ν) (q t, t) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
  linarith

/-- Reduction of `systemEnergy (constrainedLagrangian T α U)` to the kinetic Legendre energy minus
the potential `U`. -/
theorem systemEnergy_constrainedLagrangian_eq {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {p : PhaseTime (m + k) m}
    (hTstar : DifferentiableAt ℝ (restrictedKinetic T α) p)
    (hU : DifferentiableAt ℝ U (p.1.1, p.2)) :
    systemEnergy (constrainedLagrangian T α U) p =
      ((∑ i : Fin m, p.1.2 i * phasePartialV (restrictedKinetic T α) i p) -
        restrictedKinetic T α p) - U (p.1.1, p.2) := by
  have hUp : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ U (x.1.1, x.2)) p :=
    hU.comp p ((differentiableAt_fst.fst).prodMk differentiableAt_snd)
  rw [systemEnergy_def, constrainedLagrangian_apply]
  have hv : ∀ i : Fin m, phasePartialV (constrainedLagrangian T α U) i p =
      phasePartialV (restrictedKinetic T α) i p := fun i ↦ by
    rw [constrainedLagrangian_def, phasePartialV_add i hTstar hUp, phasePartialV_comp_configTime,
      add_zero]
  simp only [hv]; ring

/-! ### Kinetic energy derivatives and explicit energy formula -/

/-- Differentiability of `metricG sys i j` at `pc` for a `C^2` system `sys`. -/
theorem differentiableAt_metricG {N n : ℕ} (sys : HolonomicSystem N n)
    {pc : ConfigTime n} (hc : ContDiffAt ℝ 2 sys.config pc) (i j : Fin n) :
    DifferentiableAt ℝ (metricG sys i j) pc := by
  have h1 := differentiableAt_partialQ i (contDiffAt_massWeight_config sys hc)
  have h2 := differentiableAt_partialQ j hc
  rw [show metricG sys i j = fun x ↦ ∑ a : Fin N, inner ℝ
      (partialQ (fun y ↦ massWeight sys.mass (sys.config y)) i x a) (partialQ sys.config j x a) from
    funext fun x ↦ (metricG_def sys x i j).trans (euclidDot_def _ _)]
  exact DifferentiableAt.fun_sum fun a _ ↦
    DifferentiableAt.inner ℝ (differentiableAt_pi.mp h1 a) (differentiableAt_pi.mp h2 a)

/-- Differentiability of `linearB sys i` at `pc` for a `C^2` system `sys`. -/
theorem differentiableAt_linearB {N n : ℕ} (sys : HolonomicSystem N n)
    {pc : ConfigTime n} (hc : ContDiffAt ℝ 2 sys.config pc) (i : Fin n) :
    DifferentiableAt ℝ (linearB sys i) pc := by
  have h1 := differentiableAt_partialQ i (contDiffAt_massWeight_config sys hc)
  have h2 := differentiableAt_partialT hc
  rw [show linearB sys i = fun x ↦ ∑ a : Fin N, inner ℝ
      (partialQ (fun y ↦ massWeight sys.mass (sys.config y)) i x a) (partialT sys.config x a) from
    funext fun x ↦ (linearB_def sys x i).trans (euclidDot_def _ _)]
  exact DifferentiableAt.fun_sum fun a _ ↦
    DifferentiableAt.inner ℝ (differentiableAt_pi.mp h1 a) (differentiableAt_pi.mp h2 a)

/-- Differentiability of `scalarC sys` at `pc` for a `C^2` system `sys`. -/
theorem differentiableAt_scalarC {N n : ℕ} (sys : HolonomicSystem N n)
    {pc : ConfigTime n} (hc : ContDiffAt ℝ 2 sys.config pc) :
    DifferentiableAt ℝ (scalarC sys) pc := by
  have h1 := differentiableAt_partialT (contDiffAt_massWeight_config sys hc)
  have h2 := differentiableAt_partialT hc
  rw [show scalarC sys = fun x ↦ (1 / 2 : ℝ) * ∑ a : Fin N, inner ℝ
      (partialT (fun y ↦ massWeight sys.mass (sys.config y)) x a) (partialT sys.config x a) from
    funext fun x ↦ (scalarC_def sys x).trans (congr_arg ((1 / 2 : ℝ) * ·) (euclidDot_def _ _))]
  exact (DifferentiableAt.fun_sum fun a _ ↦
    DifferentiableAt.inner ℝ (differentiableAt_pi.mp h1 a)
      (differentiableAt_pi.mp h2 a)).const_mul (1 / 2 : ℝ)

/-- Local `C^r` smoothness of `kineticEnergy sys` at `p` from `C^(r + 1)` smoothness of
`sys.config`. -/
theorem contDiffAt_kineticEnergy {N n : ℕ} (sys : HolonomicSystem N n) {r : ℕ∞ω}
    {p : PhaseTime n n} (hc : ContDiffAt ℝ (r + 1) sys.config (p.1.1, p.2)) :
    ContDiffAt ℝ r (kineticEnergy sys) p := by
  have hproj : ContDiffAt ℝ r (fun x : PhaseTime n n ↦ (x.1.1, x.2)) p :=
    (contDiffAt_fst.fst).prodMk contDiffAt_snd
  have hvel : ContDiffAt ℝ r (configVel sys) p := by
    rw [show configVel sys = fun x ↦ (∑ j : Fin n, x.1.2 j • partialQ sys.config j (x.1.1, x.2)) +
        partialT sys.config (x.1.1, x.2) from funext (configVel_def sys)]
    refine (ContDiffAt.sum fun j _ ↦ ?_).add ((contDiffAt_partialT hc).comp p hproj)
    exact (by fun_prop : ContDiffAt ℝ r (fun x : PhaseTime n n ↦ x.1.2 j) p).smul
      ((contDiffAt_partialQ j hc).comp p hproj)
  rw [show kineticEnergy sys = fun x ↦ (1 / 2 : ℝ) * ∑ a : Fin N,
      sys.mass a * inner ℝ (configVel sys x a) (configVel sys x a) from by
    ext x; simp [kineticEnergy_def, linearMomentum_def, euclidDot_def, massWeight_apply,
      inner_smul_left]]
  exact contDiffAt_const.mul (ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul
    ((contDiffAt_pi.mp hvel a).inner ℝ (contDiffAt_pi.mp hvel a)))

/-- Differentiability of `kineticEnergy sys` at `p` for a `C^2` system `sys`. -/
theorem differentiableAt_kineticEnergy {N n : ℕ} (sys : HolonomicSystem N n)
    {p : PhaseTime n n} (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2)) :
    DifferentiableAt ℝ (kineticEnergy sys) p :=
  (contDiffAt_kineticEnergy (r := 1) sys hc).differentiableAt one_ne_zero

/-- Velocity partial derivative `∂T/∂q̇_r = ∑ j, g_{r,j} q̇_j + b_r` of the `N`-particle kinetic
energy `kineticEnergy sys` for a `C^2` configuration map. -/
theorem phasePartialV_kineticEnergy {N n : ℕ} (sys : HolonomicSystem N n)
    {p : PhaseTime n n} (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2)) (r : Fin n) :
    phasePartialV (kineticEnergy sys) r p =
      (∑ j : Fin n, metricG sys r j (p.1.1, p.2) * p.1.2 j) + linearB sys r (p.1.1, p.2) := by
  rw [show kineticEnergy sys = fun x ↦
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, metricG sys i j (x.1.1, x.2) * x.1.2 i * x.1.2 j) +
        (∑ i : Fin n, linearB sys i (x.1.1, x.2) * x.1.2 i) + scalarC sys (x.1.1, x.2) from
    funext (kineticEnergy_eq_quad_affine sys)]
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime n n ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  have hg : ∀ i j : Fin n, DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      metricG sys i j (x.1.1, x.2)) p := fun i j ↦ by
    simpa only [Function.comp_def] using (differentiableAt_metricG sys hc i j).comp p hproj
  have hb : ∀ i : Fin n, DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      linearB sys i (x.1.1, x.2)) p := fun i ↦ by
    simpa only [Function.comp_def] using (differentiableAt_linearB sys hc i).comp p hproj
  have hsc : DifferentiableAt ℝ (fun x : PhaseTime n n ↦ scalarC sys (x.1.1, x.2)) p := by
    simpa only [Function.comp_def] using (differentiableAt_scalarC sys hc).comp p hproj
  have hv : ∀ i : Fin n, DifferentiableAt ℝ (fun x : PhaseTime n n ↦ x.1.2 i) p :=
    fun _ ↦ by fun_prop
  have hq : DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      ∑ i : Fin n, ∑ j : Fin n, metricG sys i j (x.1.1, x.2) * x.1.2 i * x.1.2 j) p :=
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      ((hg i j).mul (hv i)).mul (hv j)
  have hl : DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      ∑ i : Fin n, linearB sys i (x.1.1, x.2) * x.1.2 i) p :=
    DifferentiableAt.fun_sum fun i _ ↦ (hb i).mul (hv i)
  have hql : DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, metricG sys i j (x.1.1, x.2) * x.1.2 i * x.1.2 j) +
        ∑ i : Fin n, linearB sys i (x.1.1, x.2) * x.1.2 i) p :=
    (hq.const_mul (1 / 2 : ℝ)).add hl
  rw [phasePartialV_add r hql hsc, phasePartialV_comp_configTime, add_zero,
    phasePartialV_add r (hq.const_mul (1 / 2 : ℝ)) hl, phasePartialV_const_mul (1 / 2 : ℝ) r hq]
  have hlin : phasePartialV (fun x ↦ ∑ i : Fin n, linearB sys i (x.1.1, x.2) * x.1.2 i) r p =
      linearB sys r (p.1.1, p.2) := by
    rw [phasePartialV_sum (F := fun i x ↦ linearB sys i (x.1.1, x.2) * x.1.2 i) r
      (fun i _ ↦ (hb i).mul (hv i))]
    have hterm : ∀ i : Fin n, phasePartialV (fun x ↦ linearB sys i (x.1.1, x.2) * x.1.2 i) r p =
        linearB sys i (p.1.1, p.2) * (if r = i then 1 else 0) := fun i ↦ by
      rw [phasePartialV_mul r (hb i) (hv i), phasePartialV_comp_configTime, phasePartialV_vel,
        zero_mul, zero_add]
    simp [hterm]
  have hquad : phasePartialV (fun x ↦
      ∑ i : Fin n, ∑ j : Fin n, metricG sys i j (x.1.1, x.2) * x.1.2 i * x.1.2 j) r p =
      2 * ∑ j : Fin n, metricG sys r j (p.1.1, p.2) * p.1.2 j := by
    rw [phasePartialV_sum
      (F := fun i x ↦ ∑ j : Fin n, metricG sys i j (x.1.1, x.2) * x.1.2 i * x.1.2 j) r
      (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ((hg i j).mul (hv i)).mul (hv j))]
    have hinner : ∀ i : Fin n,
        phasePartialV (fun x ↦ ∑ j : Fin n, metricG sys i j (x.1.1, x.2) * x.1.2 i * x.1.2 j) r p =
          (∑ j : Fin n, metricG sys i j (p.1.1, p.2) * (if r = i then 1 else 0) * p.1.2 j) +
          ∑ j : Fin n, metricG sys i j (p.1.1, p.2) * p.1.2 i * (if r = j then 1 else 0) := by
      intro i
      have hgi : ∀ j : Fin n, DifferentiableAt ℝ
          (fun x : PhaseTime n n ↦ metricG sys i j (x.1.1, x.2) * x.1.2 i) p :=
        fun j ↦ (hg i j).mul (hv i)
      rw [phasePartialV_sum (F := fun j x ↦ metricG sys i j (x.1.1, x.2) * x.1.2 i * x.1.2 j) r
        (fun j _ ↦ (hgi j).mul (hv j)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [phasePartialV_mul r (hgi j) (hv j), phasePartialV_mul r (hg i j) (hv i),
        phasePartialV_comp_configTime, phasePartialV_vel, phasePartialV_vel, zero_mul, zero_add]
    simp_rw [hinner]; rw [Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n,
        metricG sys i j (p.1.1, p.2) * (if r = i then 1 else 0) * p.1.2 j) =
        ∑ j : Fin n, metricG sys r j (p.1.1, p.2) * p.1.2 j := by simp [mul_ite]
    have hs2 : (∑ i : Fin n, ∑ j : Fin n,
        metricG sys i j (p.1.1, p.2) * p.1.2 i * (if r = j then 1 else 0)) =
        ∑ j : Fin n, metricG sys r j (p.1.1, p.2) * p.1.2 j := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ ↦ metricG_symm sys (p.1.1, p.2) j r ▸ rfl
    rw [hs1, hs2]; ring
  rw [hquad, hlin]; ring

/-- Explicit decomposition of the constrained mechanical energy `∑ i, q̇_i (∂L*/∂q̇_i) - L*`
in terms of `metricG`, `linearB`, `scalarC`, `α`, `barAlpha`, and `U` for an `N`-particle
holonomic system with `C^2` configuration map, differentiable constraints `α`, and
differentiable potential `U`. -/
theorem systemEnergy_kineticEnergy_eq_explicit {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (U : ConfigTime (m + k) → ℝ) (p : PhaseTime (m + k) m)
    (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2))
    (hα : ∀ ν : Fin k, DifferentiableAt ℝ (α ν) p)
    (hU : DifferentiableAt ℝ U (p.1.1, p.2)) :
    systemEnergy (constrainedLagrangian (kineticEnergy sys) α U) p =
      (1 / 2 : ℝ) * (∑ r : Fin m, ∑ s : Fin m,
          metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) * p.1.2 r * p.1.2 s) +
        (∑ ν : Fin k, ∑ μ : Fin k,
          metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
            (barAlpha α ν p * α μ p - (1 / 2 : ℝ) * α ν p * α μ p)) +
        (∑ r : Fin m, ∑ ν : Fin k,
          metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * barAlpha α ν p * p.1.2 r) +
        (∑ ν : Fin k, linearB sys (Fin.natAdd m ν) (p.1.1, p.2) * (barAlpha α ν p - α ν p)) -
        scalarC sys (p.1.1, p.2) - U (p.1.1, p.2) := by
  let qf : PhaseTime (m + k) (m + k) := ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2)
  have hT_diff : DifferentiableAt ℝ (kineticEnergy sys) qf :=
    differentiableAt_kineticEnergy sys hc
  have hTstar_diff : DifferentiableAt ℝ (restrictedKinetic (kineticEnergy sys) α) p := by
    rw [restrictedKinetic_def]; exact differentiableAt_restrictToConstraints hT_diff hα
  rw [systemEnergy_constrainedLagrangian_eq hTstar_diff hU, restrictedKinetic_apply,
    restrictedKineticEnergy_eq_tmobile]
  have hv_sum : ∑ i : Fin m, p.1.2 i * phasePartialV (restrictedKinetic (kineticEnergy sys) α) i p =
      (∑ r : Fin m, p.1.2 r * phasePartialV (kineticEnergy sys) (Fin.castAdd k r) qf) +
        ∑ ν : Fin k, phasePartialV (kineticEnergy sys) (Fin.natAdd m ν) qf * barAlpha α ν p := by
    have hv_each : ∀ i : Fin m,
        phasePartialV (restrictedKinetic (kineticEnergy sys) α) i p =
          phasePartialV (kineticEnergy sys) (Fin.castAdd k i) qf +
            ∑ ν : Fin k, phasePartialV (kineticEnergy sys) (Fin.natAdd m ν) qf *
              phasePartialV (α ν) i p := fun i ↦ by
      rw [restrictedKinetic_def]; exact phasePartialV_restrictToConstraints hT_diff hα i
    simp_rw [hv_each, mul_add, Finset.sum_add_distrib]; congr 1
    simp_rw [barAlpha_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hv_sum]
  have hpart_r : ∀ r : Fin m,
      phasePartialV (kineticEnergy sys) (Fin.castAdd k r) qf =
        (∑ s : Fin m, metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) * p.1.2 s) +
          (∑ ν : Fin k, metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * α ν p) +
          linearB sys (Fin.castAdd k r) (p.1.1, p.2) := fun r ↦ by
    rw [phasePartialV_kineticEnergy sys hc (Fin.castAdd k r), Fin.sum_univ_add]
    simp [qf, add_assoc]
  have hpart_ν : ∀ ν : Fin k,
      phasePartialV (kineticEnergy sys) (Fin.natAdd m ν) qf =
        (∑ r : Fin m, metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * p.1.2 r) +
          (∑ μ : Fin k, metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * α μ p) +
          linearB sys (Fin.natAdd m ν) (p.1.1, p.2) := fun ν ↦ by
    rw [phasePartialV_kineticEnergy sys hc (Fin.natAdd m ν), Fin.sum_univ_add]
    simp only [qf, liftVel_castAdd, liftVel_natAdd, add_assoc]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ by rw [metricG_symm]
  simp_rw [hpart_r, hpart_ν]
  have hs1 : ∑ r : Fin m, p.1.2 r *
      ((∑ s : Fin m, metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) * p.1.2 s) +
        (∑ ν : Fin k, metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * α ν p) +
        linearB sys (Fin.castAdd k r) (p.1.1, p.2)) =
      (∑ r : Fin m, ∑ s : Fin m,
          metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) * p.1.2 r * p.1.2 s) +
        (∑ r : Fin m, ∑ ν : Fin k,
          metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * p.1.2 r * α ν p) +
        ∑ r : Fin m, linearB sys (Fin.castAdd k r) (p.1.1, p.2) * p.1.2 r := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hs2 : ∑ ν : Fin k,
      ((∑ r : Fin m, metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * p.1.2 r) +
        (∑ μ : Fin k, metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * α μ p) +
        linearB sys (Fin.natAdd m ν) (p.1.1, p.2)) * barAlpha α ν p =
      (∑ r : Fin m, ∑ ν : Fin k,
          metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * barAlpha α ν p * p.1.2 r) +
        (∑ ν : Fin k, ∑ μ : Fin k,
          metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * barAlpha α ν p * α μ p) +
        ∑ ν : Fin k, linearB sys (Fin.natAdd m ν) (p.1.1, p.2) * barAlpha α ν p := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1; congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    · refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hs1, hs2]
  have hνμ : (∑ ν : Fin k, ∑ μ : Fin k,
        metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * barAlpha α ν p * α μ p) -
      (1 / 2 : ℝ) * (∑ ν : Fin k, ∑ μ : Fin k,
        metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * α ν p * α μ p) =
      ∑ ν : Fin k, ∑ μ : Fin k,
        metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
          (barAlpha α ν p * α μ p - (1 / 2 : ℝ) * α ν p * α μ p) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  have hbν : (∑ ν : Fin k, linearB sys (Fin.natAdd m ν) (p.1.1, p.2) * barAlpha α ν p) -
      (∑ ν : Fin k, linearB sys (Fin.natAdd m ν) (p.1.1, p.2) * α ν p) =
      ∑ ν : Fin k, linearB sys (Fin.natAdd m ν) (p.1.1, p.2) * (barAlpha α ν p - α ν p) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
  linarith

end

end Papers.arxiv_2107_04595
