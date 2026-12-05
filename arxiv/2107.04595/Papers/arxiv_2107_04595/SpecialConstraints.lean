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

public import PaperLib.Geometry.Finsler.LorentzFinsler.EulerHomogeneity
public import Papers.arxiv_2107_04595.EnergyBalance

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Special Classes of Nonholonomic Constraints and Energy Balance

Euler homogeneity characterization of `barAlpha = α`, simplified energy balance for degree-`1`
homogeneous constraints, linear constraints and the Jacobi integral, homogeneous quadratic
constraints and 3D two-particle quadratic forms, and linear affine constraints
(`arXiv:2107.04595v1`, Section 4).

## Main declarations

* Euler homogeneity (Lemma 1): `fderiv_velSlice_apply_self_eq_barAlpha`,
  `barAlpha_eq_of_isPosHomogeneousOn`, `barAlpha_eq_iff_isPosHomogeneousOn`,
  `barAlpha_eq_iff_isPosHomogeneous`.
* Simplified energy balance (Prop. 3 `\label{bilenbar}` & Remark 2):
  `barB_eq_phasePartialT_of_eventuallyEq`, `barB_eq_phasePartialT_of_barAlpha_eq`,
  `energy_balance_of_barAlpha_eq_eventually`, `energy_balance_of_barAlpha_eq`,
  `energy_conserved_of_barAlpha_eq_eventually`, `energy_conserved_of_barAlpha_eq`,
  `phasePartialT_constrainedLagrangian`.
* Linear constraints (Sec. 4.1 `\label{bilenlin}` & Cor. 2 `\label{intjac}`):
  `barAlpha_linearConstraint`, `barB_linearConstraint`, `energy_balance_linear`,
  `energy_conserved_linear_stationary`, `systemEnergy_linear_stationary_eq`.
* Quadratic constraints (Sec. 4.2 `\label{homquadr}`):
  `quadRatioConstraint`, `quadRatioConstraint_def`, `homQuad_constraint_iff`,
  `isPosCone_quadRatioSet`, `isOpen_quadRatioSet`, `quadRatioConstraint_posHomogeneous`,
  `barAlpha_quadRatioConstraint`, `phasePartialT_quadRatioConstraint`, `energy_balance_quadRatio`,
  `energy_conserved_quadRatio`, `twoParticleParallelConstraint₁`,
  `twoParticleParallelConstraint₁_def`, `twoParticleParallelConstraint₂`,
  `twoParticleParallelConstraint₂_def`, `twoParticleOrthoConstraint`,
  `twoParticleOrthoConstraint_def`, `twoParticleEqualNormConstraint`,
  `twoParticleEqualNormConstraint_def`.
* Affine constraints (Sec. 4.3, repaired `\label{bilenaff}`): `barAlpha_affineConstraint`,
  `barB_affineConstraint`, `energy_balance_affine`, `energy_conserved_affine_stationary`.

## Formalization Notes

* In Sec. 4.3, Eq. (46) (`\label{bilenaff}`, `main.tex:1096-1102`) omits $\sum_\nu$ on
  $c_\nu\,\partial\mathcal{L}^*/\partial q_{m+\nu}$, includes a spurious $\dot{c}_\nu$ inside
  $\bar{B}_\nu$ even though $\bar{\alpha}_\nu = \alpha_\nu - c_\nu$ is independent of $c_\nu$,
  and drops $\sum_\mu c_\mu\,\partial\bar{\alpha}_\nu/\partial q_{m+\mu}$ arising from
  $\alpha_\mu\,\partial\bar{\alpha}_\nu/\partial q_{m+\mu} -
  \bar{\alpha}_\mu\,\partial\alpha_\nu/\partial q_{m+\mu}$. Theorems `barB_affineConstraint` and
  `energy_balance_affine` give the exact identities.
-/

namespace Papers.arxiv_2107_04595

public section

open PaperLib
open scoped Topology ContDiff

/-! ### Euler homogeneity characterization (Lemma 1) -/

private def velSliceCLM (m k : ℕ) : (Fin m → ℝ) →L[ℝ] PhaseTime (m + k) m :=
  (ContinuousLinearMap.inl ℝ ((Fin (m + k) → ℝ) × (Fin m → ℝ)) ℝ).comp
    (ContinuousLinearMap.inr ℝ (Fin (m + k) → ℝ) (Fin m → ℝ))

private lemma velSliceCLM_apply {m k : ℕ} (w : Fin m → ℝ) : velSliceCLM m k w = ((0, w), 0) :=
  rfl

private lemma hasFDerivAt_velSlice {m k : ℕ} (q : Fin (m + k) → ℝ) (v : Fin m → ℝ) (t : ℝ) :
    HasFDerivAt (fun v' : Fin m → ℝ ↦ (((q, v'), t) : PhaseTime (m + k) m))
      (velSliceCLM m k) v := by
  have h : (fun v' : Fin m → ℝ ↦ (((q, v'), t) : PhaseTime (m + k) m)) =
      fun v' ↦ ((q, 0), t) + velSliceCLM m k v' := by
    ext j <;> simp [velSliceCLM_apply]
  rw [h]
  exact ((hasFDerivAt_const ((q, 0), t) v).add (velSliceCLM m k).hasFDerivAt).congr_fderiv
    (by simp)

/-- Differentiability of the velocity slice `v' ↦ α ν ((q, v'), t)` from differentiability of
`α ν` at `((q, v), t)`. -/
theorem differentiableAt_velSlice {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {ν : Fin k} {q : Fin (m + k) → ℝ} {v : Fin m → ℝ} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (α ν) ((q, v), t)) :
    DifferentiableAt ℝ (fun v' : Fin m → ℝ ↦ α ν ((q, v'), t)) v :=
  (hdiff.hasFDerivAt.comp v (hasFDerivAt_velSlice q v t)).differentiableAt

/-- Radial directional derivative of the velocity slice equals `barAlpha α ν ((q, v), t)` at
any point where `α ν` is Fréchet differentiable. -/
theorem fderiv_velSlice_apply_self_eq_barAlpha {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {ν : Fin k}
    {q : Fin (m + k) → ℝ} {v : Fin m → ℝ} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (α ν) ((q, v), t)) :
    fderiv ℝ (fun v' : Fin m → ℝ ↦ α ν ((q, v'), t)) v v = barAlpha α ν ((q, v), t) := by
  have hcomp : fderiv ℝ (fun v' : Fin m → ℝ ↦ α ν ((q, v'), t)) v =
      (fderiv ℝ (α ν) ((q, v), t)).comp (velSliceCLM m k) :=
    (hdiff.hasFDerivAt.comp v (hasFDerivAt_velSlice q v t)).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, velSliceCLM_apply]
  have hexp : (((0 : Fin (m + k) → ℝ), v), (0 : ℝ)) =
      ∑ i : Fin m, v i • (((0 : Fin (m + k) → ℝ), Pi.single i (1 : ℝ)), (0 : ℝ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum, barAlpha_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, phasePartialV_apply]

/-- Forward Euler homogeneity implication at a differentiable point `v ∈ C`. -/
theorem barAlpha_eq_of_isPosHomogeneousOn {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {ν : Fin k} {C : Set (Fin m → ℝ)}
    {q : Fin (m + k) → ℝ} {v : Fin m → ℝ} {t : ℝ} (hv : v ∈ C)
    (hdiff : DifferentiableAt ℝ (α ν) ((q, v), t))
    (hhom : LorentzFinsler.IsPosHomogeneousOn 1 C (fun v' ↦ α ν ((q, v'), t))) :
    barAlpha α ν ((q, v), t) = α ν ((q, v), t) := by
  rw [← fderiv_velSlice_apply_self_eq_barAlpha hdiff]
  simpa only [one_mul] using
    hhom.fderiv_apply_self_real hv (differentiableAt_velSlice hdiff)

/-- **Lemma 1 (Euler Homogeneity Characterization).** On an open positive cone
`C : Set (Fin m → ℝ)`, `barAlpha α ν ((q, v), t) = α ν ((q, v), t)` for all `v ∈ C` if and
only if `v ↦ α ν ((q, v), t)` is positively homogeneous of degree `1` on `C`. -/
theorem barAlpha_eq_iff_isPosHomogeneousOn {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {ν : Fin k} {C : Set (Fin m → ℝ)}
    (hC_cone : LorentzFinsler.IsPosCone C) (hC_open : IsOpen C)
    {q : Fin (m + k) → ℝ} {t : ℝ}
    (hdiff : ∀ v ∈ C, DifferentiableAt ℝ (α ν) ((q, v), t)) :
    (∀ v ∈ C, barAlpha α ν ((q, v), t) = α ν ((q, v), t)) ↔
      LorentzFinsler.IsPosHomogeneousOn 1 C (fun v ↦ α ν ((q, v), t)) := by
  have hdon : DifferentiableOn ℝ (fun v : Fin m → ℝ ↦ α ν ((q, v), t)) C :=
    fun v hv ↦ (differentiableAt_velSlice (hdiff v hv)).differentiableWithinAt
  rw [hC_cone.isPosHomogeneousOn_iff_fderiv_apply_self_real hC_open hdon]
  refine forall₂_congr fun v hv ↦ ?_
  rw [fderiv_velSlice_apply_self_eq_barAlpha (hdiff v hv), one_mul]

/-- Global `Set.univ` specialization of Lemma 1 (`barAlpha_eq_iff_isPosHomogeneousOn`). -/
theorem barAlpha_eq_iff_isPosHomogeneous {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {ν : Fin k} {q : Fin (m + k) → ℝ} {t : ℝ}
    (hdiff : ∀ v : Fin m → ℝ, DifferentiableAt ℝ (α ν) ((q, v), t)) :
    (∀ v : Fin m → ℝ, barAlpha α ν ((q, v), t) = α ν ((q, v), t)) ↔
      LorentzFinsler.IsPosHomogeneousOn 1 Set.univ (fun v ↦ α ν ((q, v), t)) := by
  simpa only [Set.mem_univ, forall_const] using
    barAlpha_eq_iff_isPosHomogeneousOn LorentzFinsler.isPosCone_univ isOpen_univ
      (fun v _ ↦ hdiff v)

/-! ### Simplified energy balance for degree-`1` homogeneous constraints (Proposition 3) -/

/-- When `barAlpha α ν =ᶠ[𝓝 p] α ν` and `barAlpha α μ p = α μ p` for every constraint index
`μ`, `barB α ν p accel` reduces to `phasePartialT (α ν) p`. -/
theorem barB_eq_phasePartialT_of_eventuallyEq {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (accel : Fin m → ℝ) (hν : barAlpha α ν =ᶠ[𝓝 p] α ν)
    (hμ : ∀ μ : Fin k, barAlpha α μ p = α μ p) :
    barB α ν p accel = phasePartialT (α ν) p := by
  have hf : fderiv ℝ (barAlpha α ν) p = fderiv ℝ (α ν) p := hν.fderiv_eq
  have hQ : ∀ j, phasePartialQ (barAlpha α ν) j p = phasePartialQ (α ν) j p :=
    fun j ↦ by simp only [phasePartialQ_apply, hf]
  have hV : ∀ r, phasePartialV (barAlpha α ν) r p = phasePartialV (α ν) r p :=
    fun r ↦ by simp only [phasePartialV_apply, hf]
  have hT : phasePartialT (barAlpha α ν) p = phasePartialT (α ν) p := by
    simp only [phasePartialT_apply, hf]
  rw [barB_def]
  simp only [hQ, hV, hT, hμ, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- Global version of `barB_eq_phasePartialT_of_eventuallyEq` when `barAlpha α μ = α μ`
everywhere. -/
theorem barB_eq_phasePartialT_of_barAlpha_eq {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (accel : Fin m → ℝ) (h : ∀ μ : Fin k, ∀ x : PhaseTime (m + k) m, barAlpha α μ x = α μ x) :
    barB α ν p accel = phasePartialT (α ν) p :=
  barB_eq_phasePartialT_of_eventuallyEq accel (Filter.Eventually.of_forall (h ν)) (fun μ ↦ h μ p)

/-- Local-neighborhood version of Proposition 3: when
`barAlpha α ν =ᶠ[𝓝 (phasePoint q t)] α ν` for all `ν`,
`dE*/dt = -∂L*/∂t + ∑ ν, (∂T/∂q̇_{m+ν})(∂α_ν/∂t)`. -/
theorem energy_balance_of_barAlpha_eq_eventually {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) (hq : ContDiffAt ℝ 2 q t)
    (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t)) (hU : ContDiffAt ℝ 1 U (q t, t))
    (hbar : ∀ ν : Fin k, barAlpha α ν =ᶠ[𝓝 (phasePoint q t)] α ν)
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
    deriv (fun s ↦ systemEnergy (constrainedLagrangian T α U) (phasePoint q s)) t =
      -phasePartialT (constrainedLagrangian T α U) (phasePoint q t) +
        ∑ ν : Fin k, depMomentum T α ν (phasePoint q t) *
          phasePartialT (α ν) (phasePoint q t) := by
  have hbal := energy_balance_voronec hcon ht hq hT hα hU hvor
  have hpt : ∀ ν, barAlpha α ν (phasePoint q t) = α ν (phasePoint q t) :=
    fun ν ↦ (hbar ν).eq_of_nhds
  have hB : ∀ ν, barB α ν (phasePoint q t) (indepAccel q t) =
      phasePartialT (α ν) (phasePoint q t) :=
    fun ν ↦ barB_eq_phasePartialT_of_eventuallyEq (indepAccel q t) (hbar ν) hpt
  simp only [hpt, hB, sub_self, zero_mul, Finset.sum_const_zero, sub_zero] at hbal
  have hcomm : ∑ ν : Fin k, phasePartialT (α ν) (phasePoint q t) *
        depMomentum T α ν (phasePoint q t) =
      ∑ ν : Fin k, depMomentum T α ν (phasePoint q t) *
        phasePartialT (α ν) (phasePoint q t) := Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
  linarith

/-- **Proposition 3.** Under `∀ ν x, barAlpha α ν x = α ν x`,
`dE*/dt = -∂L*/∂t + ∑ ν, (∂T/∂q̇_{m+ν})(∂α_ν/∂t)`. -/
theorem energy_balance_of_barAlpha_eq {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) (hq : ContDiffAt ℝ 2 q t)
    (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t)) (hU : ContDiffAt ℝ 1 U (q t, t))
    (hbar : ∀ ν : Fin k, ∀ x : PhaseTime (m + k) m, barAlpha α ν x = α ν x)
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
    deriv (fun s ↦ systemEnergy (constrainedLagrangian T α U) (phasePoint q s)) t =
      -phasePartialT (constrainedLagrangian T α U) (phasePoint q t) +
        ∑ ν : Fin k, depMomentum T α ν (phasePoint q t) *
          phasePartialT (α ν) (phasePoint q t) :=
  energy_balance_of_barAlpha_eq_eventually hcon ht hq hT hα hU
    (fun ν ↦ Filter.Eventually.of_forall (hbar ν)) hvor

/-- Local-neighborhood energy conservation on a preconnected open interval `I` when
`barAlpha α ν =ᶠ[𝓝 (phasePoint q t)] α ν`, `∂L*/∂t = 0`, and `∂α_ν/∂t = 0`. -/
theorem energy_conserved_of_barAlpha_eq_eventually {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints α q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hT : ∀ t ∈ I, ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ t ∈ I, ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (q t, t))
    (hbar : ∀ t ∈ I, ∀ ν : Fin k, barAlpha α ν =ᶠ[𝓝 (phasePoint q t)] α ν)
    (hLstat : ∀ t ∈ I, phasePartialT (constrainedLagrangian T α U) (phasePoint q t) = 0)
    (hαstat : ∀ t ∈ I, ∀ ν : Fin k, phasePartialT (α ν) (phasePoint q t) = 0)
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
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    systemEnergy (constrainedLagrangian T α U) (phasePoint q t₁) =
      systemEnergy (constrainedLagrangian T α U) (phasePoint q t₂) := by
  refine energy_conserved_voronec hI hconn hcon hq hT hα hU hvor (fun t ht ↦ ?_) ht₁ ht₂
  have hpt : ∀ ν, barAlpha α ν (phasePoint q t) = α ν (phasePoint q t) :=
    fun ν ↦ (hbar t ht ν).eq_of_nhds
  have hB : ∀ ν, barB α ν (phasePoint q t) (indepAccel q t) = 0 := fun ν ↦ by
    rw [barB_eq_phasePartialT_of_eventuallyEq (indepAccel q t) (hbar t ht ν) hpt, hαstat t ht ν]
  simp [hpt, hB, hLstat t ht]

/-- Global energy conservation on a preconnected open interval `I` under `barAlpha α ν = α ν`,
`∂L*/∂t = 0`, and `∂α_ν/∂t = 0`. -/
theorem energy_conserved_of_barAlpha_eq {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints α q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hT : ∀ t ∈ I, ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hα : ∀ t ∈ I, ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (q t, t))
    (hbar : ∀ ν : Fin k, ∀ x : PhaseTime (m + k) m, barAlpha α ν x = α ν x)
    (hLstat : ∀ t ∈ I, phasePartialT (constrainedLagrangian T α U) (phasePoint q t) = 0)
    (hαstat : ∀ t ∈ I, ∀ ν : Fin k, phasePartialT (α ν) (phasePoint q t) = 0)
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
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    systemEnergy (constrainedLagrangian T α U) (phasePoint q t₁) =
      systemEnergy (constrainedLagrangian T α U) (phasePoint q t₂) :=
  energy_conserved_of_barAlpha_eq_eventually hI hconn hcon hq hT hα hU
    (fun _ _ ν ↦ Filter.Eventually.of_forall (hbar ν)) hLstat hαstat hvor ht₁ ht₂

/-- **Remark 2 helper.** Splitting `∂L*/∂t = ∂T*/∂t + ∂U/∂t`. -/
theorem phasePartialT_constrainedLagrangian {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {U : ConfigTime (m + k) → ℝ} {p : PhaseTime (m + k) m}
    (hTstar : DifferentiableAt ℝ (restrictedKinetic T α) p)
    (hU : DifferentiableAt ℝ U (p.1.1, p.2)) :
    phasePartialT (constrainedLagrangian T α U) p =
      phasePartialT (restrictedKinetic T α) p + partialT U (p.1.1, p.2) := by
  have hUp : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ U (x.1.1, x.2)) p :=
    hU.comp p ((differentiableAt_fst.fst).prodMk differentiableAt_snd)
  rw [constrainedLagrangian_def, phasePartialT_add hTstar hUp, phasePartialT_comp_configTime]

/-! ### Linear nonholonomic constraints (Section 4.1) -/

private lemma linearConstraint_eq_sum {m k : ℕ}
    (a : Fin k → Fin m → ConfigTime (m + k) → ℝ) (ν : Fin k) :
    linearConstraint a ν = fun x ↦ ∑ j : Fin m, a ν j (x.1.1, x.2) * x.1.2 j := by
  ext x; exact linearConstraint_apply x a ν

private lemma linearConstraint_terms_diff {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) :
    (∀ j : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ a ν j (x.1.1, x.2)) p) ∧
      (∀ j : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 j) p) := by
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  refine ⟨fun j ↦ ?_, fun _ ↦ by fun_prop⟩
  simpa only [Function.comp_def] using (ha j).comp p hproj

/-- Differentiability of `linearConstraint a ν` at `p`. -/
theorem differentiableAt_linearConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) :
    DifferentiableAt ℝ (linearConstraint a ν) p := by
  obtain ⟨ha', hv⟩ := linearConstraint_terms_diff ha
  rw [linearConstraint_eq_sum]
  exact DifferentiableAt.fun_sum fun j _ ↦ (ha' j).mul (hv j)

/-- Local `C^r` smoothness of `linearConstraint a ν` at `p`. -/
theorem contDiffAt_linearConstraint {m k : ℕ} {r : ℕ∞ω}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, ContDiffAt ℝ r (a ν j) (p.1.1, p.2)) :
    ContDiffAt ℝ r (linearConstraint a ν) p := by
  rw [linearConstraint_eq_sum]
  have hproj : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (contDiffAt_fst.fst).prodMk contDiffAt_snd
  refine ContDiffAt.sum fun j _ ↦ ?_
  have haj : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦ a ν j (x.1.1, x.2)) p := by
    simpa only [Function.comp_def] using (ha j).comp p hproj
  exact haj.mul (by fun_prop)

/-- Velocity partial derivative `∂(linearConstraint a ν)/∂q̇_i = a_{ν,i}`. -/
theorem phasePartialV_linearConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) (i : Fin m) :
    phasePartialV (linearConstraint a ν) i p = a ν i (p.1.1, p.2) := by
  obtain ⟨ha', hv⟩ := linearConstraint_terms_diff ha
  rw [linearConstraint_eq_sum,
    phasePartialV_sum (F := fun j x ↦ a ν j (x.1.1, x.2) * x.1.2 j) i
      (fun j _ ↦ (ha' j).mul (hv j))]
  have hterm : ∀ j, phasePartialV (fun x ↦ a ν j (x.1.1, x.2) * x.1.2 j) i p =
      a ν j (p.1.1, p.2) * (if i = j then 1 else 0) := fun j ↦ by
    rw [phasePartialV_mul i (ha' j) (hv j), phasePartialV_comp_configTime, phasePartialV_vel,
      zero_mul, zero_add]
  simp [hterm]

/-- Configuration partial derivative `∂(linearConstraint a ν)/∂q_r`. -/
theorem phasePartialQ_linearConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) (r : Fin (m + k)) :
    phasePartialQ (linearConstraint a ν) r p =
      ∑ j : Fin m, partialQ (a ν j) r (p.1.1, p.2) * p.1.2 j := by
  obtain ⟨ha', hv⟩ := linearConstraint_terms_diff ha
  rw [linearConstraint_eq_sum,
    phasePartialQ_sum (F := fun j x ↦ a ν j (x.1.1, x.2) * x.1.2 j) r
      (fun j _ ↦ (ha' j).mul (hv j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [phasePartialQ_mul r (ha' j) (hv j), phasePartialQ_comp_configTime, phasePartialQ_vel,
    mul_zero, add_zero]

/-- Time partial derivative `∂(linearConstraint a ν)/∂t = ∑ i, q̇_i (∂a_{ν,i}/∂t)`. -/
theorem phasePartialT_linearConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) :
    phasePartialT (linearConstraint a ν) p =
      ∑ i : Fin m, p.1.2 i * partialT (a ν i) (p.1.1, p.2) := by
  obtain ⟨ha', hv⟩ := linearConstraint_terms_diff ha
  rw [linearConstraint_eq_sum,
    phasePartialT_sum (F := fun j x ↦ a ν j (x.1.1, x.2) * x.1.2 j)
      (fun j _ ↦ (ha' j).mul (hv j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phasePartialT_mul (ha' i) (hv i), phasePartialT_comp_configTime, phasePartialT_vel,
    mul_zero, add_zero, mul_comm]

/-- Euler homogeneity identity `barAlpha (linearConstraint a) ν p = linearConstraint a ν p`. -/
theorem barAlpha_linearConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) :
    barAlpha (linearConstraint a) ν p = linearConstraint a ν p := by
  rw [barAlpha_def, linearConstraint_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phasePartialV_linearConstraint ha i, mul_comm]

private lemma barAlpha_linearConstraint_eventuallyEq {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, ContDiffAt ℝ 1 (a ν j) (p.1.1, p.2)) :
    barAlpha (linearConstraint a) ν =ᶠ[𝓝 p] linearConstraint a ν := by
  have hproj : ContinuousAt (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (continuousAt_fst.fst).prodMk continuousAt_snd
  have hev : ∀ j : Fin m, ∀ᶠ x : PhaseTime (m + k) m in 𝓝 p,
      DifferentiableAt ℝ (a ν j) (x.1.1, x.2) := fun j ↦
    hproj.eventually (((ha j).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  filter_upwards [Filter.eventually_all.mpr hev] with x hx
  exact barAlpha_linearConstraint hx

/-- Explicit formula `barB (linearConstraint a) ν p accel = ∑ i, q̇_i (∂a_{ν,i}/∂t)`. -/
theorem barB_linearConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k}
    {p : PhaseTime (m + k) m} (accel : Fin m → ℝ)
    (ha : ∀ μ : Fin k, ∀ j : Fin m, ContDiffAt ℝ 1 (a μ j) (p.1.1, p.2)) :
    barB (linearConstraint a) ν p accel =
      ∑ i : Fin m, p.1.2 i * partialT (a ν i) (p.1.1, p.2) := by
  have hν := barAlpha_linearConstraint_eventuallyEq (ha ν)
  have hμ : ∀ μ : Fin k, barAlpha (linearConstraint a) μ p = linearConstraint a μ p :=
    fun μ ↦ barAlpha_linearConstraint fun j ↦ (ha μ j).differentiableAt one_ne_zero
  rw [barB_eq_phasePartialT_of_eventuallyEq accel hν hμ]
  exact phasePartialT_linearConstraint fun j ↦ (ha ν j).differentiableAt one_ne_zero

/-- **Energy balance for linear nonholonomic constraints.** -/
theorem energy_balance_linear {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {a : Fin k → Fin m → ConfigTime (m + k) → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints (linearConstraint a) q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (ha : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 2 (a ν j) (q t, t))
    (hU : ContDiffAt ℝ 1 U (q t, t))
    (hvor : ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T (linearConstraint a)) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T (linearConstraint a)) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k,
          phasePartialQ (restrictedKinetic T (linearConstraint a)) (Fin.natAdd m ν)
            (phasePoint q t) * phasePartialV (linearConstraint a ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB (linearConstraint a) i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T (linearConstraint a) ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (linearConstraint a ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t)) :
    deriv (fun s ↦ systemEnergy (constrainedLagrangian T (linearConstraint a) U)
        (phasePoint q s)) t =
      -phasePartialT (constrainedLagrangian T (linearConstraint a) U) (phasePoint q t) +
        ∑ ν : Fin k, ∑ i : Fin m, indepVel q t i *
          depMomentum T (linearConstraint a) ν (phasePoint q t) *
          partialT (a ν i) (q t, t) := by
  have hα : ∀ ν, ContDiffAt ℝ 2 (linearConstraint a ν) (phasePoint q t) := fun ν ↦
    contDiffAt_linearConstraint fun j ↦ by
      simpa only [phasePoint_fst_fst, phasePoint_snd] using ha ν j
  have hbar : ∀ ν,
      barAlpha (linearConstraint a) ν =ᶠ[𝓝 (phasePoint q t)] linearConstraint a ν := fun ν ↦
    barAlpha_linearConstraint_eventuallyEq fun j ↦ by
      simpa only [phasePoint_fst_fst, phasePoint_snd] using (ha ν j).of_le one_le_two
  rw [energy_balance_of_barAlpha_eq_eventually hcon ht hq hT hα hU hbar hvor]
  congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hpt : phasePartialT (linearConstraint a ν) (phasePoint q t) =
      ∑ i : Fin m, indepVel q t i * partialT (a ν i) (q t, t) := by
    have hd : ∀ j, DifferentiableAt ℝ (a ν j) ((phasePoint q t).1.1, (phasePoint q t).2) :=
      fun j ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using (ha ν j).differentiableAt (by simp)
    simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using
      phasePartialT_linearConstraint (p := phasePoint q t) hd
  rw [hpt, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Corollary 2 (Stationary Linear Conservation).** When `∂L*/∂t = 0` and `∂a_{ν,i}/∂t = 0`
on a preconnected open interval `I`, the mechanical energy is conserved. -/
theorem energy_conserved_linear_stationary {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ} {a : Fin k → Fin m → ConfigTime (m + k) → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hcon : SatisfiesConstraints (linearConstraint a) q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hT : ∀ t ∈ I, ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (ha : ∀ t ∈ I, ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 2 (a ν j) (q t, t))
    (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (q t, t))
    (hLstat : ∀ t ∈ I,
      phasePartialT (constrainedLagrangian T (linearConstraint a) U) (phasePoint q t) = 0)
    (hastat : ∀ t ∈ I, ∀ ν : Fin k, ∀ i : Fin m, partialT (a ν i) (q t, t) = 0)
    (hvor : ∀ t ∈ I, ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T (linearConstraint a)) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T (linearConstraint a)) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k,
          phasePartialQ (restrictedKinetic T (linearConstraint a)) (Fin.natAdd m ν)
            (phasePoint q t) * phasePartialV (linearConstraint a ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB (linearConstraint a) i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T (linearConstraint a) ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (linearConstraint a ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    systemEnergy (constrainedLagrangian T (linearConstraint a) U) (phasePoint q t₁) =
      systemEnergy (constrainedLagrangian T (linearConstraint a) U) (phasePoint q t₂) := by
  have hα : ∀ t ∈ I, ∀ ν, ContDiffAt ℝ 2 (linearConstraint a ν) (phasePoint q t) :=
    fun t ht ν ↦ contDiffAt_linearConstraint fun j ↦ by
      simpa only [phasePoint_fst_fst, phasePoint_snd] using ha t ht ν j
  have hbar : ∀ t ∈ I, ∀ ν,
      barAlpha (linearConstraint a) ν =ᶠ[𝓝 (phasePoint q t)] linearConstraint a ν :=
    fun t ht ν ↦ barAlpha_linearConstraint_eventuallyEq fun j ↦ by
      simpa only [phasePoint_fst_fst, phasePoint_snd] using (ha t ht ν j).of_le one_le_two
  have hαstat : ∀ t ∈ I, ∀ ν, phasePartialT (linearConstraint a ν) (phasePoint q t) = 0 := by
    intro t ht ν
    have hd : ∀ j, DifferentiableAt ℝ (a ν j) ((phasePoint q t).1.1, (phasePoint q t).2) :=
      fun j ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using
          (ha t ht ν j).differentiableAt (by simp)
    have hpt : phasePartialT (linearConstraint a ν) (phasePoint q t) =
        ∑ i : Fin m, indepVel q t i * partialT (a ν i) (q t, t) := by
      simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using
        phasePartialT_linearConstraint (p := phasePoint q t) hd
    rw [hpt]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hastat t ht ν i, mul_zero]
  exact energy_conserved_of_barAlpha_eq_eventually hI hconn hcon hq hT hα hU hbar hLstat hαstat
    hvor ht₁ ht₂

/-- **Corollary 2, Eq. (41): Jacobi Energy Integral.** -/
theorem systemEnergy_linear_stationary_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (a : Fin k → Fin m → ConfigTime (m + k) → ℝ) (U : ConfigTime (m + k) → ℝ)
    (p : PhaseTime (m + k) m) (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2))
    (ha : ∀ ν : Fin k, ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2))
    (hU : DifferentiableAt ℝ U (p.1.1, p.2)) :
    systemEnergy (constrainedLagrangian (kineticEnergy sys) (linearConstraint a) U) p =
      (∑ r : Fin m, ∑ s : Fin m,
        ((1 / 2 : ℝ) * metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) +
          (1 / 2 : ℝ) * ∑ ν : Fin k, ∑ μ : Fin k,
            metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
              a ν r (p.1.1, p.2) * a μ s (p.1.1, p.2) +
          ∑ ν : Fin k, metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) *
            a ν s (p.1.1, p.2)) * p.1.2 r * p.1.2 s) -
        U (p.1.1, p.2) - scalarC sys (p.1.1, p.2) := by
  have hα : ∀ ν, DifferentiableAt ℝ (linearConstraint a ν) p :=
    fun ν ↦ differentiableAt_linearConstraint (ha ν)
  have hbar : ∀ ν, barAlpha (linearConstraint a) ν p = linearConstraint a ν p :=
    fun ν ↦ barAlpha_linearConstraint (ha ν)
  rw [systemEnergy_kineticEnergy_eq_explicit sys (linearConstraint a) U p hc hα hU]
  simp_rw [hbar, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  have h2 : ∑ ν : Fin k, ∑ μ : Fin k,
      metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
        (linearConstraint a ν p * linearConstraint a μ p -
          (1 / 2 : ℝ) * linearConstraint a ν p * linearConstraint a μ p) =
      ∑ r : Fin m, ∑ s : Fin m,
        ((1 / 2 : ℝ) * ∑ ν : Fin k, ∑ μ : Fin k,
          metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
            a ν r (p.1.1, p.2) * a μ s (p.1.1, p.2)) * p.1.2 r * p.1.2 s := by
    calc ∑ ν : Fin k, ∑ μ : Fin k,
          metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
            (linearConstraint a ν p * linearConstraint a μ p -
              (1 / 2 : ℝ) * linearConstraint a ν p * linearConstraint a μ p)
        = ∑ ν : Fin k, ∑ μ : Fin k, ∑ r : Fin m, ∑ s : Fin m,
            (1 / 2 : ℝ) * metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
              a ν r (p.1.1, p.2) * a μ s (p.1.1, p.2) * p.1.2 r * p.1.2 s := by
          refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
          have hsub : metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
              (linearConstraint a ν p * linearConstraint a μ p -
                (1 / 2 : ℝ) * linearConstraint a ν p * linearConstraint a μ p) =
              ((1 / 2 : ℝ) * metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2)) *
                (linearConstraint a ν p * linearConstraint a μ p) := by ring
          rw [hsub, linearConstraint_apply, linearConstraint_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ r : Fin m, ∑ s : Fin m,
            ((1 / 2 : ℝ) * ∑ ν : Fin k, ∑ μ : Fin k,
              metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
                a ν r (p.1.1, p.2) * a μ s (p.1.1, p.2)) * p.1.2 r * p.1.2 s := by
          simp_rw [Finset.sum_comm (f := fun μ r ↦ ∑ s : Fin m,
            (1 / 2 : ℝ) * metricG sys (Fin.natAdd m _) (Fin.natAdd m μ) (p.1.1, p.2) *
              a _ r (p.1.1, p.2) * a μ s (p.1.1, p.2) * p.1.2 r * p.1.2 s)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.sum_comm (f := fun μ s ↦
            (1 / 2 : ℝ) * metricG sys (Fin.natAdd m _) (Fin.natAdd m μ) (p.1.1, p.2) *
              a _ r (p.1.1, p.2) * a μ s (p.1.1, p.2) * p.1.2 r * p.1.2 s)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  have h3 : ∑ r : Fin m, ∑ ν : Fin k,
      metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) *
        linearConstraint a ν p * p.1.2 r =
      ∑ r : Fin m, ∑ s : Fin m,
        (∑ ν : Fin k, metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) *
          a ν s (p.1.1, p.2)) * p.1.2 r * p.1.2 s := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [linearConstraint_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
  have h13 : (1 / 2 : ℝ) * (∑ r : Fin m, ∑ s : Fin m,
      metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) * p.1.2 r * p.1.2 s) +
      (∑ ν : Fin k, ∑ μ : Fin k,
        metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
          (linearConstraint a ν p * linearConstraint a μ p -
            (1 / 2 : ℝ) * linearConstraint a ν p * linearConstraint a μ p)) +
      ∑ r : Fin m, ∑ ν : Fin k,
        metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) *
          linearConstraint a ν p * p.1.2 r =
      ∑ r : Fin m, ∑ s : Fin m,
        ((1 / 2 : ℝ) * metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) +
          (1 / 2 : ℝ) * ∑ ν : Fin k, ∑ μ : Fin k,
            metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
              a ν r (p.1.1, p.2) * a μ s (p.1.1, p.2) +
          ∑ ν : Fin k, metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) *
            a ν s (p.1.1, p.2)) * p.1.2 r * p.1.2 s := by
    rw [h2, h3, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  linarith

/-! ### Homogeneous quadratic constraints (Section 4.2) -/

/-- Explicit constraint of homogeneous quadratic-ratio form. -/
noncomputable def quadRatioConstraint {m k : ℕ}
    (γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ)
    (β : Fin k → Fin m → ConfigTime (m + k) → ℝ) :
    Fin k → PhaseTime (m + k) m → ℝ :=
  fun ν p ↦
    (∑ r : Fin m, ∑ s : Fin m, γ ν r s (p.1.1, p.2) * p.1.2 r * p.1.2 s) /
      (∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i)

/-- Definitional formula for `quadRatioConstraint`. -/
theorem quadRatioConstraint_def {m k : ℕ}
    (γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ)
    (β : Fin k → Fin m → ConfigTime (m + k) → ℝ) :
    quadRatioConstraint γ β = fun ν p ↦
      (∑ r : Fin m, ∑ s : Fin m, γ ν r s (p.1.1, p.2) * p.1.2 r * p.1.2 s) /
        (∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i) := by
  rfl

/-- Pointwise evaluation formula for `quadRatioConstraint`. -/
@[simp, grind =]
theorem quadRatioConstraint_apply {m k : ℕ}
    (γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ)
    (β : Fin k → Fin m → ConfigTime (m + k) → ℝ)
    (ν : Fin k) (p : PhaseTime (m + k) m) :
    quadRatioConstraint γ β ν p =
      (∑ r : Fin m, ∑ s : Fin m, γ ν r s (p.1.1, p.2) * p.1.2 r * p.1.2 s) /
        (∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i) := by
  rfl

/-- The nonvanishing denominator set `{v | ∑ i, β_{ν,i}(q, t) v_i ≠ 0}` is a positive cone. -/
theorem isPosCone_quadRatioSet {m k : ℕ}
    (β : Fin k → Fin m → ConfigTime (m + k) → ℝ) (ν : Fin k)
    (q : Fin (m + k) → ℝ) (t : ℝ) :
    LorentzFinsler.IsPosCone
      {v : Fin m → ℝ | ∑ i : Fin m, β ν i (q, t) * v i ≠ 0} := by
  rw [LorentzFinsler.isPosCone_iff]
  intro v hv s hs
  have hsum : ∑ i : Fin m, β ν i (q, t) * (s • v) i =
      s * ∑ i : Fin m, β ν i (q, t) * v i := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Set.mem_ofPred_eq, hsum]
  exact mul_ne_zero hs.ne' hv

/-- The nonvanishing denominator set `{v | ∑ i, β_{ν,i}(q, t) v_i ≠ 0}` is open. -/
theorem isOpen_quadRatioSet {m k : ℕ}
    (β : Fin k → Fin m → ConfigTime (m + k) → ℝ) (ν : Fin k)
    (q : Fin (m + k) → ℝ) (t : ℝ) :
    IsOpen {v : Fin m → ℝ | ∑ i : Fin m, β ν i (q, t) * v i ≠ 0} :=
  isOpen_compl_singleton.preimage (by fun_prop)

/-- On `{v | ∑ i, β_{ν,i}(q, t) v_i ≠ 0}`, `quadRatioConstraint` is positively
`1`-homogeneous in velocity. -/
theorem quadRatioConstraint_posHomogeneous {m k : ℕ}
    (γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ)
    (β : Fin k → Fin m → ConfigTime (m + k) → ℝ) (ν : Fin k)
    (q : Fin (m + k) → ℝ) (t : ℝ) :
    LorentzFinsler.IsPosHomogeneousOn 1
      {v : Fin m → ℝ | ∑ i : Fin m, β ν i (q, t) * v i ≠ 0}
      (fun v ↦ quadRatioConstraint γ β ν ((q, v), t)) := by
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro v hv s hs
  have hv' : ∑ i : Fin m, β ν i (q, t) * v i ≠ 0 := hv
  simp only [quadRatioConstraint_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_one]
  have hnum : ∑ r : Fin m, ∑ s' : Fin m, γ ν r s' (q, t) * (s * v r) * (s * v s') =
      s ^ 2 * ∑ r : Fin m, ∑ s' : Fin m, γ ν r s' (q, t) * v r * v s' := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
  have hden : ∑ i : Fin m, β ν i (q, t) * (s * v i) =
      s * ∑ i : Fin m, β ν i (q, t) * v i := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, hden]; field_simp [hs.ne', hv']

private lemma quadRatio_eq_div {m k : ℕ}
    (γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ)
    (β : Fin k → Fin m → ConfigTime (m + k) → ℝ) (ν : Fin k) :
    quadRatioConstraint γ β ν = fun x ↦
      (∑ r : Fin m, ∑ s : Fin m, γ ν r s (x.1.1, x.2) * x.1.2 r * x.1.2 s) /
        (∑ i : Fin m, β ν i (x.1.1, x.2) * x.1.2 i) := by
  ext x; exact quadRatioConstraint_apply γ β ν x

private lemma differentiableAt_quadRatioDen {m k : ℕ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (hβ : ∀ i : Fin m, DifferentiableAt ℝ (β ν i) (p.1.1, p.2)) :
    DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      ∑ i : Fin m, β ν i (x.1.1, x.2) * x.1.2 i) p := by
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hβi : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ β ν i (x.1.1, x.2)) p := by
    simpa only [Function.comp_def] using (hβ i).comp p hproj
  exact hβi.mul (by fun_prop)

/-- Differentiability of `quadRatioConstraint γ β ν` at `p` when the denominator is nonzero. -/
theorem differentiableAt_quadRatioConstraint {m k : ℕ}
    {γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (hγ : ∀ r s : Fin m, DifferentiableAt ℝ (γ ν r s) (p.1.1, p.2))
    (hβ : ∀ i : Fin m, DifferentiableAt ℝ (β ν i) (p.1.1, p.2))
    (hden : ∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i ≠ 0) :
    DifferentiableAt ℝ (quadRatioConstraint γ β ν) p := by
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  have hnum : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      ∑ r : Fin m, ∑ s : Fin m, γ ν r s (x.1.1, x.2) * x.1.2 r * x.1.2 s) p := by
    refine DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ ?_
    have hγrs : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ γ ν r s (x.1.1, x.2)) p := by
      simpa only [Function.comp_def] using (hγ r s).comp p hproj
    exact (hγrs.mul (by fun_prop)).mul (by fun_prop)
  rw [quadRatio_eq_div]
  simp only [div_eq_mul_inv]
  exact hnum.mul ((differentiableAt_quadRatioDen hβ).inv hden)

/-- Local `C^r` smoothness of `quadRatioConstraint γ β ν` at `p` when the denominator is
nonzero. -/
theorem contDiffAt_quadRatioConstraint {m k : ℕ} {r : ℕ∞ω}
    {γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (hγ : ∀ r' s : Fin m, ContDiffAt ℝ r (γ ν r' s) (p.1.1, p.2))
    (hβ : ∀ i : Fin m, ContDiffAt ℝ r (β ν i) (p.1.1, p.2))
    (hden : ∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i ≠ 0) :
    ContDiffAt ℝ r (quadRatioConstraint γ β ν) p := by
  have hproj : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (contDiffAt_fst.fst).prodMk contDiffAt_snd
  have hnum : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦
      ∑ r' : Fin m, ∑ s : Fin m, γ ν r' s (x.1.1, x.2) * x.1.2 r' * x.1.2 s) p := by
    refine ContDiffAt.sum fun r' _ ↦ ContDiffAt.sum fun s _ ↦ ?_
    have hγrs : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦ γ ν r' s (x.1.1, x.2)) p := by
      simpa only [Function.comp_def] using (hγ r' s).comp p hproj
    exact (hγrs.mul (by fun_prop)).mul (by fun_prop)
  have hden' : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦
      ∑ i : Fin m, β ν i (x.1.1, x.2) * x.1.2 i) p := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hβi : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦ β ν i (x.1.1, x.2)) p := by
      simpa only [Function.comp_def] using (hβ i).comp p hproj
    exact hβi.mul (by fun_prop)
  rw [quadRatio_eq_div]
  exact hnum.div hden' hden

/-- Euler homogeneity identity `barAlpha (quadRatioConstraint γ β) ν p =
quadRatioConstraint γ β ν p` at any point `p` with nonzero denominator. -/
theorem barAlpha_quadRatioConstraint {m k : ℕ}
    {γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (hγ : ∀ r s : Fin m, DifferentiableAt ℝ (γ ν r s) (p.1.1, p.2))
    (hβ : ∀ i : Fin m, DifferentiableAt ℝ (β ν i) (p.1.1, p.2))
    (hden : ∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i ≠ 0) :
    barAlpha (quadRatioConstraint γ β) ν p = quadRatioConstraint γ β ν p := by
  have hd := differentiableAt_quadRatioConstraint hγ hβ hden
  have hv : p.1.2 ∈ {v : Fin m → ℝ | ∑ i : Fin m, β ν i (p.1.1, p.2) * v i ≠ 0} := hden
  simpa only [Prod.mk.eta] using
    barAlpha_eq_of_isPosHomogeneousOn (q := p.1.1) (v := p.1.2) (t := p.2) hv
      (by simpa only [Prod.mk.eta] using hd) (quadRatioConstraint_posHomogeneous γ β ν p.1.1 p.2)

private lemma barAlpha_quadRatioConstraint_eventuallyEq {m k : ℕ}
    {γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (hγ : ∀ r s : Fin m, ContDiffAt ℝ 1 (γ ν r s) (p.1.1, p.2))
    (hβ : ∀ i : Fin m, ContDiffAt ℝ 1 (β ν i) (p.1.1, p.2))
    (hden : ∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i ≠ 0) :
    barAlpha (quadRatioConstraint γ β) ν =ᶠ[𝓝 p] quadRatioConstraint γ β ν := by
  have hproj : ContinuousAt (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (continuousAt_fst.fst).prodMk continuousAt_snd
  have hevγ : ∀ r s : Fin m, ∀ᶠ x : PhaseTime (m + k) m in 𝓝 p,
      DifferentiableAt ℝ (γ ν r s) (x.1.1, x.2) := fun r s ↦ hproj.eventually
    (((hγ r s).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  have hevβ : ∀ i : Fin m, ∀ᶠ x : PhaseTime (m + k) m in 𝓝 p,
      DifferentiableAt ℝ (β ν i) (x.1.1, x.2) := fun i ↦ hproj.eventually
    (((hβ i).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  have hden_cont : ContinuousAt (fun x : PhaseTime (m + k) m ↦
      ∑ i : Fin m, β ν i (x.1.1, x.2) * x.1.2 i) p :=
    (differentiableAt_quadRatioDen fun i ↦ (hβ i).differentiableAt one_ne_zero).continuousAt
  filter_upwards [Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr (hevγ r),
    Filter.eventually_all.mpr hevβ, hden_cont.eventually_ne hden] with x hxγ hxβ hxden
  exact barAlpha_quadRatioConstraint (fun r s ↦ hxγ r s) hxβ hxden

/-- **Energy balance for homogeneous quadratic constraints.** -/
theorem energy_balance_quadRatio {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ}
    {γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints (quadRatioConstraint γ β) q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hγ : ∀ ν : Fin k, ∀ r s : Fin m, ContDiffAt ℝ 2 (γ ν r s) (q t, t))
    (hβ : ∀ ν : Fin k, ∀ i : Fin m, ContDiffAt ℝ 2 (β ν i) (q t, t))
    (hden : ∀ ν : Fin k, ∑ i : Fin m, β ν i (q t, t) * indepVel q t i ≠ 0)
    (hU : ContDiffAt ℝ 1 U (q t, t))
    (hvor : ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T (quadRatioConstraint γ β)) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T (quadRatioConstraint γ β)) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k,
          phasePartialQ (restrictedKinetic T (quadRatioConstraint γ β)) (Fin.natAdd m ν)
            (phasePoint q t) * phasePartialV (quadRatioConstraint γ β ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB (quadRatioConstraint γ β) i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T (quadRatioConstraint γ β) ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (quadRatioConstraint γ β ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t)) :
    deriv (fun s ↦ systemEnergy (constrainedLagrangian T (quadRatioConstraint γ β) U)
        (phasePoint q s)) t =
      -phasePartialT (constrainedLagrangian T (quadRatioConstraint γ β) U) (phasePoint q t) +
        ∑ ν : Fin k, depMomentum T (quadRatioConstraint γ β) ν (phasePoint q t) *
          phasePartialT (quadRatioConstraint γ β ν) (phasePoint q t) := by
  have hα : ∀ ν, ContDiffAt ℝ 2 (quadRatioConstraint γ β ν) (phasePoint q t) := fun ν ↦
    contDiffAt_quadRatioConstraint
      (fun r s ↦ by simpa only [phasePoint_fst_fst, phasePoint_snd] using hγ ν r s)
      (fun i ↦ by simpa only [phasePoint_fst_fst, phasePoint_snd] using hβ ν i)
      (by simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using hden ν)
  have hbar : ∀ ν,
      barAlpha (quadRatioConstraint γ β) ν =ᶠ[𝓝 (phasePoint q t)] quadRatioConstraint γ β ν :=
    fun ν ↦ barAlpha_quadRatioConstraint_eventuallyEq
      (fun r s ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using (hγ ν r s).of_le one_le_two)
      (fun i ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using (hβ ν i).of_le one_le_two)
      (by simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using hden ν)
  exact energy_balance_of_barAlpha_eq_eventually hcon ht hq hT hα hU hbar hvor

/-- Algebraic reduction from an implicit homogeneous quadratic constraint to
`quadRatioConstraint` when dependent-dependent terms and cross-constraint
couplings vanish and the resulting linear denominator in `w_ν` is nonzero. -/
theorem homQuad_constraint_iff {m k : ℕ}
    (γFull : Fin k → Fin (m + k) → Fin (m + k) → ConfigTime (m + k) → ℝ)
    (ν : Fin k) (q : Fin (m + k) → ℝ) (v : Fin m → ℝ) (w : Fin k → ℝ) (t : ℝ)
    (hdep : ∀ μ ρ : Fin k, γFull ν (Fin.natAdd m μ) (Fin.natAdd m ρ) (q, t) = 0)
    (hcross : ∀ (i : Fin m) (μ : Fin k), μ ≠ ν →
      γFull ν (Fin.castAdd k i) (Fin.natAdd m μ) (q, t) = 0 ∧
        γFull ν (Fin.natAdd m μ) (Fin.castAdd k i) (q, t) = 0)
    (hden : ∑ i : Fin m, -(γFull ν (Fin.castAdd k i) (Fin.natAdd m ν) (q, t) +
      γFull ν (Fin.natAdd m ν) (Fin.castAdd k i) (q, t)) * v i ≠ 0) :
    (∑ i : Fin (m + k), ∑ j : Fin (m + k),
        γFull ν i j (q, t) * liftVel v w i * liftVel v w j = 0) ↔
      w ν = quadRatioConstraint
        (fun μ r s pc ↦ γFull μ (Fin.castAdd k r) (Fin.castAdd k s) pc)
        (fun μ i pc ↦ -(γFull μ (Fin.castAdd k i) (Fin.natAdd m μ) pc +
          γFull μ (Fin.natAdd m μ) (Fin.castAdd k i) pc)) ν ((q, v), t) := by
  have hsplit : (∑ i : Fin (m + k), ∑ j : Fin (m + k),
        γFull ν i j (q, t) * liftVel v w i * liftVel v w j) =
      (∑ r : Fin m, ∑ s : Fin m,
          γFull ν (Fin.castAdd k r) (Fin.castAdd k s) (q, t) * v r * v s) -
        w ν * ∑ i : Fin m, -(γFull ν (Fin.castAdd k i) (Fin.natAdd m ν) (q, t) +
          γFull ν (Fin.natAdd m ν) (Fin.castAdd k i) (q, t)) * v i := by
    rw [Fin.sum_univ_add]
    simp_rw [Fin.sum_univ_add, liftVel_castAdd, liftVel_natAdd, Finset.sum_add_distrib]
    have hc1 : (∑ x : Fin m, ∑ y : Fin k,
          γFull ν (Fin.castAdd k x) (Fin.natAdd m y) (q, t) * v x * w y) =
        ∑ x : Fin m, γFull ν (Fin.castAdd k x) (Fin.natAdd m ν) (q, t) * v x * w ν :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_eq_single ν
        (fun μ _ hne ↦ by rw [(hcross x μ hne).1, zero_mul, zero_mul]) (by simp)
    have hc2 : (∑ x : Fin k, ∑ y : Fin m,
          γFull ν (Fin.natAdd m x) (Fin.castAdd k y) (q, t) * w x * v y) =
        ∑ y : Fin m, γFull ν (Fin.natAdd m ν) (Fin.castAdd k y) (q, t) * w ν * v y :=
      Finset.sum_eq_single ν (fun μ _ hne ↦ Finset.sum_eq_zero fun y _ ↦ by
        rw [(hcross y μ hne).2, zero_mul, zero_mul]) (by simp)
    have hc3 : (∑ x : Fin k, ∑ y : Fin k,
          γFull ν (Fin.natAdd m x) (Fin.natAdd m y) (q, t) * w x * w y) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by rw [hdep x y, zero_mul, zero_mul]
    rw [hc1, hc2, hc3, add_zero, Finset.mul_sum, add_assoc]
    have hc12 : (∑ x : Fin m, γFull ν (Fin.castAdd k x) (Fin.natAdd m ν) (q, t) * v x * w ν) +
          ∑ y : Fin m, γFull ν (Fin.natAdd m ν) (Fin.castAdd k y) (q, t) * w ν * v y =
        -∑ i : Fin m, w ν * (-(γFull ν (Fin.castAdd k i) (Fin.natAdd m ν) (q, t) +
          γFull ν (Fin.natAdd m ν) (Fin.castAdd k i) (q, t)) * v i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hc12]
  rw [hsplit, quadRatioConstraint_apply, sub_eq_zero, eq_comm, eq_div_iff hden]

/-- Time partial derivative `∂(quadRatioConstraint γ β ν)/∂t` at a point `p` with nonzero
denominator. -/
theorem phasePartialT_quadRatioConstraint {m k : ℕ}
    {γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (hγ : ∀ r s : Fin m, DifferentiableAt ℝ (γ ν r s) (p.1.1, p.2))
    (hβ : ∀ i : Fin m, DifferentiableAt ℝ (β ν i) (p.1.1, p.2))
    (hden : ∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i ≠ 0) :
    phasePartialT (quadRatioConstraint γ β ν) p =
      ((∑ r : Fin m, ∑ s : Fin m, partialT (γ ν r s) (p.1.1, p.2) * p.1.2 r * p.1.2 s) *
          (∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i) -
        (∑ r : Fin m, ∑ s : Fin m, γ ν r s (p.1.1, p.2) * p.1.2 r * p.1.2 s) *
          (∑ i : Fin m, partialT (β ν i) (p.1.1, p.2) * p.1.2 i)) /
        (∑ i : Fin m, β ν i (p.1.1, p.2) * p.1.2 i) ^ 2 := by
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  have hγp : ∀ r s, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ γ ν r s (x.1.1, x.2)) p :=
    fun r s ↦ by simpa only [Function.comp_def] using (hγ r s).comp p hproj
  have hβp : ∀ i, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ β ν i (x.1.1, x.2)) p :=
    fun i ↦ by simpa only [Function.comp_def] using (hβ i).comp p hproj
  have hnum_row : ∀ r : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      ∑ s : Fin m, γ ν r s (x.1.1, x.2) * x.1.2 r * x.1.2 s) p := fun r ↦
    DifferentiableAt.fun_sum fun s _ ↦ ((hγp r s).mul (by fun_prop)).mul (by fun_prop)
  have hnum : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      ∑ r : Fin m, ∑ s : Fin m, γ ν r s (x.1.1, x.2) * x.1.2 r * x.1.2 s) p :=
    DifferentiableAt.fun_sum fun r _ ↦ hnum_row r
  have hden_term : ∀ i : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      β ν i (x.1.1, x.2) * x.1.2 i) p := fun i ↦ (hβp i).mul (by fun_prop)
  have hden' : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      ∑ i : Fin m, β ν i (x.1.1, x.2) * x.1.2 i) p := differentiableAt_quadRatioDen hβ
  rw [quadRatio_eq_div, phasePartialT_div hnum hden' hden,
    phasePartialT_sum (fun r _ ↦ hnum_row r), phasePartialT_sum (fun i _ ↦ hden_term i)]
  have hnumT : (∑ r : Fin m, phasePartialT (fun x : PhaseTime (m + k) m ↦
        ∑ s : Fin m, γ ν r s (x.1.1, x.2) * x.1.2 r * x.1.2 s) p) =
      ∑ r : Fin m, ∑ s : Fin m, partialT (γ ν r s) (p.1.1, p.2) * p.1.2 r * p.1.2 s := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnum_term : ∀ s : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
        γ ν r s (x.1.1, x.2) * x.1.2 r * x.1.2 s) p := fun s ↦
      ((hγp r s).mul (by fun_prop)).mul (by fun_prop)
    rw [phasePartialT_sum (fun s _ ↦ hnum_term s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hγr : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
        γ ν r s (x.1.1, x.2) * x.1.2 r) p := (hγp r s).mul (by fun_prop)
    have hxs : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 s) p := by fun_prop
    have hxr : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 r) p := by fun_prop
    rw [phasePartialT_mul hγr hxs, phasePartialT_mul (hγp r s) hxr,
      phasePartialT_comp_configTime, phasePartialT_vel, phasePartialT_vel]
    ring
  have hdenT : (∑ i : Fin m, phasePartialT (fun x : PhaseTime (m + k) m ↦
        β ν i (x.1.1, x.2) * x.1.2 i) p) =
      ∑ i : Fin m, partialT (β ν i) (p.1.1, p.2) * p.1.2 i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 i) p := by fun_prop
    rw [phasePartialT_mul (hβp i) hxi, phasePartialT_comp_configTime, phasePartialT_vel]
    ring
  rw [hnumT, hdenT]

/-- Energy conservation for stationary homogeneous quadratic-ratio constraints on a preconnected
open interval `I`. -/
theorem energy_conserved_quadRatio {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ}
    {γ : Fin k → Fin m → Fin m → ConfigTime (m + k) → ℝ}
    {β : Fin k → Fin m → ConfigTime (m + k) → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hcon : SatisfiesConstraints (quadRatioConstraint γ β) q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hT : ∀ t ∈ I, ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (hγ : ∀ t ∈ I, ∀ ν : Fin k, ∀ r s : Fin m, ContDiffAt ℝ 2 (γ ν r s) (q t, t))
    (hβ : ∀ t ∈ I, ∀ ν : Fin k, ∀ i : Fin m, ContDiffAt ℝ 2 (β ν i) (q t, t))
    (hden : ∀ t ∈ I, ∀ ν : Fin k, ∑ i : Fin m, β ν i (q t, t) * indepVel q t i ≠ 0)
    (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (q t, t))
    (hLstat : ∀ t ∈ I,
      phasePartialT (constrainedLagrangian T (quadRatioConstraint γ β) U) (phasePoint q t) = 0)
    (hγstat : ∀ t ∈ I, ∀ ν : Fin k, ∀ r s : Fin m, partialT (γ ν r s) (q t, t) = 0)
    (hβstat : ∀ t ∈ I, ∀ ν : Fin k, ∀ i : Fin m, partialT (β ν i) (q t, t) = 0)
    (hvor : ∀ t ∈ I, ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T (quadRatioConstraint γ β)) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T (quadRatioConstraint γ β)) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k,
          phasePartialQ (restrictedKinetic T (quadRatioConstraint γ β)) (Fin.natAdd m ν)
            (phasePoint q t) * phasePartialV (quadRatioConstraint γ β ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB (quadRatioConstraint γ β) i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T (quadRatioConstraint γ β) ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (quadRatioConstraint γ β ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    systemEnergy (constrainedLagrangian T (quadRatioConstraint γ β) U) (phasePoint q t₁) =
      systemEnergy (constrainedLagrangian T (quadRatioConstraint γ β) U) (phasePoint q t₂) := by
  have hα : ∀ t ∈ I, ∀ ν, ContDiffAt ℝ 2 (quadRatioConstraint γ β ν) (phasePoint q t) :=
    fun t ht ν ↦ contDiffAt_quadRatioConstraint
      (fun r s ↦ by simpa only [phasePoint_fst_fst, phasePoint_snd] using hγ t ht ν r s)
      (fun i ↦ by simpa only [phasePoint_fst_fst, phasePoint_snd] using hβ t ht ν i)
      (by simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using hden t ht ν)
  have hbar : ∀ t ∈ I, ∀ ν,
      barAlpha (quadRatioConstraint γ β) ν =ᶠ[𝓝 (phasePoint q t)] quadRatioConstraint γ β ν :=
    fun t ht ν ↦ barAlpha_quadRatioConstraint_eventuallyEq
      (fun r s ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using (hγ t ht ν r s).of_le one_le_two)
      (fun i ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using (hβ t ht ν i).of_le one_le_two)
      (by simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using hden t ht ν)
  have hαstat : ∀ t ∈ I, ∀ ν, phasePartialT (quadRatioConstraint γ β ν) (phasePoint q t) = 0 := by
    intro t ht ν
    have hγd : ∀ r s, DifferentiableAt ℝ (γ ν r s) ((phasePoint q t).1.1, (phasePoint q t).2) :=
      fun r s ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using
          (hγ t ht ν r s).differentiableAt (by simp)
    have hβd : ∀ i, DifferentiableAt ℝ (β ν i) ((phasePoint q t).1.1, (phasePoint q t).2) :=
      fun i ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using
          (hβ t ht ν i).differentiableAt (by simp)
    have hpt := phasePartialT_quadRatioConstraint (γ := γ) (β := β) (ν := ν) hγd hβd
      (by simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using hden t ht ν)
    simpa [phasePoint_fst_fst, phasePoint_snd, hγstat t ht ν, hβstat t ht ν] using hpt
  exact energy_conserved_of_barAlpha_eq_eventually hI hconn hcon hq hT hα hU hbar hLstat hαstat
    hvor ht₁ ht₂

/-- First parallelism quadratic form `ẋ₁ ẏ₂ - ẏ₁ ẋ₂` for two 3D points `P₁, P₂`. -/
def twoParticleParallelConstraint₁ (v : Fin 6 → ℝ) : ℝ :=
  v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
      v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) -
    v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) *
      v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2)))

/-- Second parallelism quadratic form `ẋ₁ ż₂ - ż₁ ẋ₂` for two 3D points `P₁, P₂`. -/
def twoParticleParallelConstraint₂ (v : Fin 6 → ℝ) : ℝ :=
  v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
      v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) -
    v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) *
      v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2)))

/-- Velocity orthogonality quadratic form `ẋ₁ ẋ₂ + ẏ₁ ẏ₂ + ż₁ ż₂` for two 3D points. -/
def twoParticleOrthoConstraint (v : Fin 6 → ℝ) : ℝ :=
  v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
      v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) +
    v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) *
      v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) +
    v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) *
      v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2)))

/-- Equal velocity norm quadratic form `ẋ₁² + ẏ₁² + ż₁² - ẋ₂² - ẏ₂² - ż₂²` for two 3D points. -/
def twoParticleEqualNormConstraint (v : Fin 6 → ℝ) : ℝ :=
  v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) ^ 2 +
      v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) ^ 2 +
      v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) ^ 2 -
    v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) ^ 2 -
    v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) ^ 2 -
    v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) ^ 2

/-- Definitional formula for `twoParticleParallelConstraint₁`. -/
theorem twoParticleParallelConstraint₁_def :
    twoParticleParallelConstraint₁ = fun v : Fin 6 → ℝ ↦
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) -
        v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) := by rfl

/-- Evaluation formula for `twoParticleParallelConstraint₁`. -/
@[simp, grind =] theorem twoParticleParallelConstraint₁_apply (v : Fin 6 → ℝ) :
    twoParticleParallelConstraint₁ v =
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) -
        v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) := by rfl

/-- Definitional formula for `twoParticleParallelConstraint₂`. -/
theorem twoParticleParallelConstraint₂_def :
    twoParticleParallelConstraint₂ = fun v : Fin 6 → ℝ ↦
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) -
        v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) := by rfl

/-- Evaluation formula for `twoParticleParallelConstraint₂`. -/
@[simp, grind =] theorem twoParticleParallelConstraint₂_apply (v : Fin 6 → ℝ) :
    twoParticleParallelConstraint₂ v =
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) -
        v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) := by rfl

/-- Definitional formula for `twoParticleOrthoConstraint`. -/
theorem twoParticleOrthoConstraint_def :
    twoParticleOrthoConstraint = fun v : Fin 6 → ℝ ↦
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) +
        v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) +
        v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) := by rfl

/-- Evaluation formula for `twoParticleOrthoConstraint`. -/
@[simp, grind =] theorem twoParticleOrthoConstraint_apply (v : Fin 6 → ℝ) :
    twoParticleOrthoConstraint v =
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) +
        v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) +
        v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) *
          v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) := by rfl

/-- Definitional formula for `twoParticleEqualNormConstraint`. -/
theorem twoParticleEqualNormConstraint_def :
    twoParticleEqualNormConstraint = fun v : Fin 6 → ℝ ↦
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) ^ 2 +
          v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) ^ 2 +
          v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) ^ 2 -
        v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) ^ 2 -
        v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) ^ 2 -
        v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) ^ 2 := by rfl

/-- Evaluation formula for `twoParticleEqualNormConstraint`. -/
@[simp, grind =] theorem twoParticleEqualNormConstraint_apply (v : Fin 6 → ℝ) :
    twoParticleEqualNormConstraint v =
      v (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) ^ 2 +
          v (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) ^ 2 +
          v (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) ^ 2 -
        v (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) ^ 2 -
        v (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) ^ 2 -
        v (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) ^ 2 := by rfl

/-- Positive `2`-homogeneity of `twoParticleParallelConstraint₁` on `Set.univ`. -/
theorem twoParticleParallelConstraint₁_posHomogeneous :
    LorentzFinsler.IsPosHomogeneousOn 2 Set.univ twoParticleParallelConstraint₁ := by
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro v _ s _
  simp only [twoParticleParallelConstraint₁_apply, smul_eq_mul, Real.rpow_two, Pi.smul_apply]
  ring

/-- Positive `2`-homogeneity of `twoParticleParallelConstraint₂` on `Set.univ`. -/
theorem twoParticleParallelConstraint₂_posHomogeneous :
    LorentzFinsler.IsPosHomogeneousOn 2 Set.univ twoParticleParallelConstraint₂ := by
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro v _ s _
  simp only [twoParticleParallelConstraint₂_apply, smul_eq_mul, Real.rpow_two, Pi.smul_apply]
  ring

/-- Positive `2`-homogeneity of `twoParticleOrthoConstraint` on `Set.univ`. -/
theorem twoParticleOrthoConstraint_posHomogeneous :
    LorentzFinsler.IsPosHomogeneousOn 2 Set.univ twoParticleOrthoConstraint := by
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro v _ s _
  simp only [twoParticleOrthoConstraint_apply, smul_eq_mul, Real.rpow_two, Pi.smul_apply]
  ring

/-- Positive `2`-homogeneity of `twoParticleEqualNormConstraint` on `Set.univ`. -/
theorem twoParticleEqualNormConstraint_posHomogeneous :
    LorentzFinsler.IsPosHomogeneousOn 2 Set.univ twoParticleEqualNormConstraint := by
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro v _ s _
  simp only [twoParticleEqualNormConstraint_apply, smul_eq_mul, Real.rpow_two, Pi.smul_apply]
  ring

/-! ### Linear affine constraints (Section 4.3, repaired) -/

private lemma affineConstraint_eq_add {m k : ℕ}
    (a : Fin k → Fin m → ConfigTime (m + k) → ℝ) (c : Fin k → ℝ → ℝ) (ν : Fin k) :
    affineConstraint a c ν = fun x ↦ linearConstraint a ν x + c ν x.2 := by
  ext x; simp only [affineConstraint_apply, linearConstraint_apply]

/-- Differentiability of `affineConstraint a c ν` at `p`. -/
theorem differentiableAt_affineConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2))
    (hc : DifferentiableAt ℝ (c ν) p.2) :
    DifferentiableAt ℝ (affineConstraint a c ν) p := by
  rw [affineConstraint_eq_add]
  exact (differentiableAt_linearConstraint ha).add (hc.comp p differentiableAt_snd)

/-- Local `C^r` smoothness of `affineConstraint a c ν` at `p`. -/
theorem contDiffAt_affineConstraint {m k : ℕ} {r : ℕ∞ω}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, ContDiffAt ℝ r (a ν j) (p.1.1, p.2))
    (hc : ContDiffAt ℝ r (c ν) p.2) :
    ContDiffAt ℝ r (affineConstraint a c ν) p := by
  rw [affineConstraint_eq_add]
  exact (contDiffAt_linearConstraint ha).add (hc.comp p contDiffAt_snd)

/-- Velocity partial derivative `∂(affineConstraint a c ν)/∂q̇_i = a_{ν,i}`. -/
theorem phasePartialV_affineConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2))
    (hc : DifferentiableAt ℝ (c ν) p.2) (i : Fin m) :
    phasePartialV (affineConstraint a c ν) i p = a ν i (p.1.1, p.2) := by
  have hc' : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ c ν x.2) p :=
    hc.comp p differentiableAt_snd
  rw [affineConstraint_eq_add, phasePartialV_add i (differentiableAt_linearConstraint ha) hc',
    phasePartialV_comp_time, add_zero]
  exact phasePartialV_linearConstraint ha i

/-- Configuration partial derivative `∂(affineConstraint a c ν)/∂q_r`. -/
theorem phasePartialQ_affineConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2))
    (hc : DifferentiableAt ℝ (c ν) p.2) (r : Fin (m + k)) :
    phasePartialQ (affineConstraint a c ν) r p =
      ∑ j : Fin m, partialQ (a ν j) r (p.1.1, p.2) * p.1.2 j := by
  have hc' : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ c ν x.2) p :=
    hc.comp p differentiableAt_snd
  rw [affineConstraint_eq_add, phasePartialQ_add r (differentiableAt_linearConstraint ha) hc',
    phasePartialQ_comp_time, add_zero]
  exact phasePartialQ_linearConstraint ha r

/-- Time partial derivative `∂(affineConstraint a c ν)/∂t`. -/
theorem phasePartialT_affineConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2))
    (hc : DifferentiableAt ℝ (c ν) p.2) :
    phasePartialT (affineConstraint a c ν) p =
      (∑ i : Fin m, p.1.2 i * partialT (a ν i) (p.1.1, p.2)) + deriv (c ν) p.2 := by
  have hc' : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ c ν x.2) p :=
    hc.comp p differentiableAt_snd
  rw [affineConstraint_eq_add, phasePartialT_add (differentiableAt_linearConstraint ha) hc',
    phasePartialT_comp_time, phasePartialT_linearConstraint ha]

/-- Euler homogeneity contraction `barAlpha (affineConstraint a c) ν p =
affineConstraint a c ν p - c ν p.2`. -/
theorem barAlpha_affineConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2))
    (hc : DifferentiableAt ℝ (c ν) p.2) :
    barAlpha (affineConstraint a c) ν p = affineConstraint a c ν p - c ν p.2 := by
  rw [barAlpha_def, affineConstraint_apply]
  have hsum : ∑ i : Fin m, p.1.2 i * phasePartialV (affineConstraint a c ν) i p =
      ∑ j : Fin m, a ν j (p.1.1, p.2) * p.1.2 j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [phasePartialV_affineConstraint ha hc i, mul_comm]
  linarith

private lemma barAlpha_affineConstraint_eventuallyEq {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, ContDiffAt ℝ 1 (a ν j) (p.1.1, p.2))
    (hc : ContDiffAt ℝ 1 (c ν) p.2) :
    barAlpha (affineConstraint a c) ν =ᶠ[𝓝 p] linearConstraint a ν := by
  have hproj : ContinuousAt (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (continuousAt_fst.fst).prodMk continuousAt_snd
  have heva : ∀ j : Fin m, ∀ᶠ x : PhaseTime (m + k) m in 𝓝 p,
      DifferentiableAt ℝ (a ν j) (x.1.1, x.2) := fun j ↦ hproj.eventually
    (((ha j).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  have hevc : ∀ᶠ x : PhaseTime (m + k) m in 𝓝 p, DifferentiableAt ℝ (c ν) x.2 :=
    continuousAt_snd.eventually
      ((hc.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  filter_upwards [Filter.eventually_all.mpr heva, hevc] with x hxa hxc
  rw [barAlpha_affineConstraint hxa hxc, affineConstraint_apply, linearConstraint_apply,
    add_sub_cancel_right]

/-- Exact formula for `barB (affineConstraint a c) ν p accel`. -/
theorem barB_affineConstraint {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {ν : Fin k} {p : PhaseTime (m + k) m} (accel : Fin m → ℝ)
    (ha : ∀ μ : Fin k, ∀ j : Fin m, ContDiffAt ℝ 1 (a μ j) (p.1.1, p.2))
    (hc : ∀ μ : Fin k, ContDiffAt ℝ 1 (c μ) p.2) :
    barB (affineConstraint a c) ν p accel =
      (∑ j : Fin m, partialT (a ν j) (p.1.1, p.2) * p.1.2 j) +
        ∑ μ : Fin k, c μ p.2 *
          ∑ j : Fin m, partialQ (a ν j) (Fin.natAdd m μ) (p.1.1, p.2) * p.1.2 j := by
  have hf : fderiv ℝ (barAlpha (affineConstraint a c) ν) p =
      fderiv ℝ (linearConstraint a ν) p :=
    (barAlpha_affineConstraint_eventuallyEq (ha ν) (hc ν)).fderiv_eq
  have had : ∀ μ j, DifferentiableAt ℝ (a μ j) (p.1.1, p.2) :=
    fun μ j ↦ (ha μ j).differentiableAt one_ne_zero
  have hcd : ∀ μ, DifferentiableAt ℝ (c μ) p.2 := fun μ ↦ (hc μ).differentiableAt one_ne_zero
  have hQbar : ∀ j, phasePartialQ (barAlpha (affineConstraint a c) ν) j p =
      phasePartialQ (linearConstraint a ν) j p := fun j ↦ by simp only [phasePartialQ_apply, hf]
  have hVbar : ∀ r, phasePartialV (barAlpha (affineConstraint a c) ν) r p =
      phasePartialV (linearConstraint a ν) r p := fun r ↦ by simp only [phasePartialV_apply, hf]
  have hTbar : phasePartialT (barAlpha (affineConstraint a c) ν) p =
      phasePartialT (linearConstraint a ν) p := by simp only [phasePartialT_apply, hf]
  have hQaff : ∀ j, phasePartialQ (affineConstraint a c ν) j p =
      phasePartialQ (linearConstraint a ν) j p := fun j ↦ by
    rw [phasePartialQ_affineConstraint (had ν) (hcd ν) j,
      phasePartialQ_linearConstraint (had ν) j]
  have hVaff : ∀ r, phasePartialV (affineConstraint a c ν) r p =
      phasePartialV (linearConstraint a ν) r p := fun r ↦ by
    rw [phasePartialV_affineConstraint (had ν) (hcd ν) r,
      phasePartialV_linearConstraint (had ν) r]
  have hμ : ∀ μ : Fin k,
      affineConstraint a c μ p *
          phasePartialQ (barAlpha (affineConstraint a c) ν) (Fin.natAdd m μ) p -
        barAlpha (affineConstraint a c) μ p *
          phasePartialQ (affineConstraint a c ν) (Fin.natAdd m μ) p =
      c μ p.2 * ∑ j : Fin m, partialQ (a ν j) (Fin.natAdd m μ) (p.1.1, p.2) * p.1.2 j :=
    fun μ ↦ by
    rw [hQbar, hQaff, barAlpha_affineConstraint (had μ) (hcd μ),
      phasePartialQ_linearConstraint (had ν) (Fin.natAdd m μ)]
    ring
  rw [barB_def, Finset.sum_congr rfl fun μ _ ↦ hμ μ]
  simp only [hQbar, hQaff, hVbar, hVaff, hTbar, sub_self, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero]
  rw [phasePartialT_linearConstraint (had ν), add_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Repaired Energy Balance for Linear Affine Constraints.** -/
theorem energy_balance_affine {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints (affineConstraint a c) q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hT : ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (ha : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 2 (a ν j) (q t, t))
    (hc : ∀ ν : Fin k, ContDiffAt ℝ 2 (c ν) t) (hU : ContDiffAt ℝ 1 U (q t, t))
    (hvor : ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T (affineConstraint a c)) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T (affineConstraint a c)) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k,
          phasePartialQ (restrictedKinetic T (affineConstraint a c)) (Fin.natAdd m ν)
            (phasePoint q t) * phasePartialV (affineConstraint a c ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB (affineConstraint a c) i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T (affineConstraint a c) ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (affineConstraint a c ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t)) :
    deriv (fun s ↦ systemEnergy (constrainedLagrangian T (affineConstraint a c) U)
        (phasePoint q s)) t +
      (∑ ν : Fin k, c ν t *
        phasePartialQ (constrainedLagrangian T (affineConstraint a c) U)
          (Fin.natAdd m ν) (phasePoint q t)) -
      (∑ ν : Fin k, ((∑ j : Fin m, partialT (a ν j) (q t, t) * indepVel q t j) +
          ∑ μ : Fin k, c μ t *
            ∑ j : Fin m, partialQ (a ν j) (Fin.natAdd m μ) (q t, t) * indepVel q t j) *
        depMomentum T (affineConstraint a c) ν (phasePoint q t)) =
      -phasePartialT (constrainedLagrangian T (affineConstraint a c) U) (phasePoint q t) := by
  have hα : ∀ ν, ContDiffAt ℝ 2 (affineConstraint a c ν) (phasePoint q t) := fun ν ↦
    contDiffAt_affineConstraint
      (fun j ↦ by simpa only [phasePoint_fst_fst, phasePoint_snd] using ha ν j)
      (by simpa only [phasePoint_snd] using hc ν)
  have hbal := energy_balance_voronec hcon ht hq hT hα hU hvor
  have hbar : ∀ ν,
      barAlpha (affineConstraint a c) ν (phasePoint q t) -
          affineConstraint a c ν (phasePoint q t) = -c ν t := fun ν ↦ by
    have had : ∀ j, DifferentiableAt ℝ (a ν j) ((phasePoint q t).1.1, (phasePoint q t).2) :=
      fun j ↦ by
        simpa only [phasePoint_fst_fst, phasePoint_snd] using
          (ha ν j).differentiableAt (by simp)
    have hcd : DifferentiableAt ℝ (c ν) (phasePoint q t).2 := by
      simpa only [phasePoint_snd] using (hc ν).differentiableAt (by simp)
    rw [barAlpha_affineConstraint had hcd]; simp [phasePoint_snd]
  have hB : ∀ ν,
      barB (affineConstraint a c) ν (phasePoint q t) (indepAccel q t) =
        (∑ j : Fin m, partialT (a ν j) (q t, t) * indepVel q t j) +
          ∑ μ : Fin k, c μ t *
            ∑ j : Fin m, partialQ (a ν j) (Fin.natAdd m μ) (q t, t) * indepVel q t j :=
    fun ν ↦ by
    simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using
      barB_affineConstraint (ν := ν) (p := phasePoint q t) (indepAccel q t)
        (fun μ j ↦ by
          simpa only [phasePoint_fst_fst, phasePoint_snd] using (ha μ j).of_le one_le_two)
        (fun μ ↦ by simpa only [phasePoint_snd] using (hc μ).of_le one_le_two)
  simp only [hbar, hB, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] at hbal
  exact hbal

/-- Conservation of mechanical energy for stationary affine constraints on a preconnected open
interval `I` when `∂a_{ν,j}/∂t = 0`, `∂L*/∂t = 0`, and the `c`-coupled terms cancel along `q`. -/
theorem energy_conserved_affine_stationary {m k : ℕ}
    {T : PhaseTime (m + k) (m + k) → ℝ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {c : Fin k → ℝ → ℝ}
    {U : ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hcon : SatisfiesConstraints (affineConstraint a c) q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hT : ∀ t ∈ I, ContDiffAt ℝ 2 T (fullPhasePoint q t))
    (ha : ∀ t ∈ I, ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 2 (a ν j) (q t, t))
    (hc : ∀ t ∈ I, ∀ ν : Fin k, ContDiffAt ℝ 2 (c ν) t)
    (hU : ∀ t ∈ I, ContDiffAt ℝ 1 U (q t, t))
    (hastat : ∀ t ∈ I, ∀ ν : Fin k, ∀ j : Fin m, partialT (a ν j) (q t, t) = 0)
    (hLstat : ∀ t ∈ I,
      phasePartialT (constrainedLagrangian T (affineConstraint a c) U) (phasePoint q t) = 0)
    (hccancel : ∀ t ∈ I,
      (∑ ν : Fin k, c ν t *
          phasePartialQ (constrainedLagrangian T (affineConstraint a c) U)
            (Fin.natAdd m ν) (phasePoint q t)) -
        (∑ ν : Fin k,
          (∑ μ : Fin k, c μ t *
            ∑ j : Fin m, partialQ (a ν j) (Fin.natAdd m μ) (q t, t) * indepVel q t j) *
          depMomentum T (affineConstraint a c) ν (phasePoint q t)) = 0)
    (hvor : ∀ t ∈ I, ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic T (affineConstraint a c)) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic T (affineConstraint a c)) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k,
          phasePartialQ (restrictedKinetic T (affineConstraint a c)) (Fin.natAdd m ν)
            (phasePoint q t) * phasePartialV (affineConstraint a c ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB (affineConstraint a c) i ν (phasePoint q t) (indepAccel q t) *
          depMomentum T (affineConstraint a c) ν (phasePoint q t)) =
      partialQ U (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (affineConstraint a c ν) i (phasePoint q t) *
          partialQ U (Fin.natAdd m ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    systemEnergy (constrainedLagrangian T (affineConstraint a c) U) (phasePoint q t₁) =
      systemEnergy (constrainedLagrangian T (affineConstraint a c) U) (phasePoint q t₂) := by
  refine energy_conserved_of_deriv_eq_zero hI hconn (fun t ht ↦ ?_) (fun t ht ↦ ?_) ht₁ ht₂
  · have hα : ∀ ν, ContDiffAt ℝ 2 (affineConstraint a c ν) (phasePoint q t) := fun ν ↦
      contDiffAt_affineConstraint
        (fun j ↦ by simpa only [phasePoint_fst_fst, phasePoint_snd] using ha t ht ν j)
        (by simpa only [phasePoint_snd] using hc t ht ν)
    exact (hasDerivAt_systemEnergy_voronec hcon ht (hq t ht) (hT t ht) hα (hU t ht)
      (hvor t ht)).differentiableAt.differentiableWithinAt
  · have hbal := energy_balance_affine hcon ht (hq t ht) (hT t ht) (ha t ht) (hc t ht)
      (hU t ht) (hvor t ht)
    simp only [hastat t ht, zero_mul, Finset.sum_const_zero, zero_add, hLstat t ht, neg_zero]
      at hbal
    linarith [hccancel t ht]

end

end Papers.arxiv_2107_04595
