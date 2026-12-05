module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2103_14166.BregmanDiscrete
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Bregman Dynamics and Variational Integrator on Euclidean Space

Formalization of Section IV.A of Taeyoung Lee, Molei Tao, and Melvin Leok, *Variational Symplectic
Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`,
`CDC21.1.tex`, Section IV.A) under standard Lean axioms.

## Main declarations & source correspondence

* Setup (L375–376): `eucI`, `eucAlgEquiv`, `eucDualEquiv`, `eucInertiaOp`,
  `isInertiaOperator_eucInertiaOp`, `dualInfAd_euc`, `dualAd_euc`,
  `eucDualEquiv_leftTrivializedGrad`.
* Continuous ODE (`\label{eqn:EL_Re}`, L378–382): `satisfiesBregmanEL_euclidean_iff`,
  `satisfiesContinuousEL_bregmanLagrangian_euclidean_iff`, `eucBregmanLyapunov`,
  `eucBregmanLyapunov_antitoneOn`, `euc_bregmanEL_pointwise_rate`, `euc_bregmanEL_convergence_rate`.
* Discrete integrator (`\label{eqn:Td_Re}` L384–389, Proposition 4 `\label{eqn:muk_Re}`–
  `\label{eqn:Ekp_Breg}` L392–396, 402–403, explicit step L406): `eucDiscreteKinEnergy`,
  `eucDiscreteKinEnergy_inv`, `isSelfAdjointDiscreteLagrangian_euc`,
  `eucDualEquiv_leftTrivializedDiff_kinEnergy`, `eucMomentumMinus_bregman`,
  `eucMomentumPlus_bregman`, `eucMomentumPlus_bregman_direct`, `eucDiscreteEnergyMinus_bregman`,
  `eucDiscreteEnergyPlus_bregman`, `satisfiesDiscreteEL_bregman_euclidean_iff`,
  `eucMomentumMinus_eq_iff_step`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Asymptotics Filter Function Manifold Set TauCeti TauCeti.Lie TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Lie Group Setup on `Multiplicative (EuclideanSpace ℝ (Fin n))` -/

section EuclideanLieSetup

/-- Model with corners for Euclidean space $\mathbb{R}^n$. -/
abbrev eucI (n : ℕ) := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Canonical equivalence between the Lie algebra of `Multiplicative (EuclideanSpace ℝ (Fin n))`
and `EuclideanSpace ℝ (Fin n)`. -/
def eucAlgEquiv (n : ℕ) :
    GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))

theorem eucAlgEquiv_def (n : ℕ) :
    eucAlgEquiv n = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by rfl

theorem eucAlgEquiv_apply (n : ℕ)
    (ξ : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    eucAlgEquiv n ξ = ξ := by rfl

/-- Canonical dual Lie-algebra identification with `EuclideanSpace ℝ (Fin n)` (`CDC21.1.tex`
line 375). -/
def eucDualEquiv {n : ℕ} :
    StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearEquiv.arrowCongr (eucAlgEquiv n) (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.symm

@[simp] theorem inner_eucDualEquiv {n : ℕ}
    (μ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))))
    (η : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    inner ℝ (eucDualEquiv μ) (eucAlgEquiv n η) = μ η := by
  let a := (eucAlgEquiv n).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  change inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (a μ))
      (eucAlgEquiv n η) = μ η
  rw [InnerProductSpace.toDual_symm_apply]
  exact (ContinuousLinearEquiv.arrowCongr_apply _ _ μ (eucAlgEquiv n η)).trans (by
    simp only [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply])

@[simp] theorem eucDualEquiv_symm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (η : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    (eucDualEquiv (n := n)).symm v η = inner ℝ v (eucAlgEquiv n η) := by
  have h := inner_eucDualEquiv ((eucDualEquiv (n := n)).symm v) η
  rwa [ContinuousLinearEquiv.apply_symm_apply, eq_comm] at h

/-- Identity inertia operator $\mathbf{J}(\xi) = I_{n \times n} \xi$ (`CDC21.1.tex` line 376). -/
def eucInertiaOp (n : ℕ) :
    GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :=
  (eucDualEquiv (n := n)).symm.toContinuousLinearMap.comp (eucAlgEquiv n).toContinuousLinearMap

theorem eucInertiaOp_def (n : ℕ) :
    eucInertiaOp n = (eucDualEquiv (n := n)).symm.toContinuousLinearMap.comp
      (eucAlgEquiv n).toContinuousLinearMap := by rfl

@[simp] theorem eucInertiaOp_apply (n : ℕ)
    (ξ η : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    eucInertiaOp n ξ η = inner ℝ (eucAlgEquiv n ξ) (eucAlgEquiv n η) := by
  simp only [eucInertiaOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    eucDualEquiv_symm_apply]

@[simp] theorem eucDualEquiv_eucInertiaOp (n : ℕ)
    (ξ : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    eucDualEquiv (eucInertiaOp n ξ) = eucAlgEquiv n ξ := by
  simp only [eucInertiaOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `eucInertiaOp n` is symmetric and strictly positive definite (`IsInertiaOperator`). -/
theorem isInertiaOperator_eucInertiaOp (n : ℕ) : IsInertiaOperator (eucInertiaOp n) := by
  rw [isInertiaOperator_iff]
  exact ⟨fun ξ ζ ↦ by simp only [eucInertiaOp_apply, real_inner_comm], fun ξ hξ ↦ by
    simpa only [eucInertiaOp_apply] using
      real_inner_self_pos.mpr ((map_ne_zero_iff _ (eucAlgEquiv n).injective).mpr hξ)⟩

/-- The Lie bracket vanishes identically on `Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
theorem lie_eq_zero_euc (n : ℕ)
    (ξ η : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) : ⁅ξ, η⁆ = 0 :=
  have : BoundarylessManifold (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))) :=
    ContMDiffMul.boundarylessManifold
  have : IsLieAbelian (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :=
    isLieAbelian_groupLieAlgebra_of_isMulCommutative
  trivial_lie_zero _ _ ξ η

/-- The infinitesimal coadjoint operator $\mathrm{ad}^*_\xi \mu$ vanishes identically. -/
@[simp] theorem dualInfAd_euc (n : ℕ)
    (ξ : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))
    (μ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    dualInfAd (eucI n) ξ μ = 0 := by
  ext η; simp only [dualInfAd_apply, lie_eq_zero_euc, map_zero, zero_apply]

/-- The group adjoint operator $\mathrm{Ad}_g$ is the identity on
`Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
@[simp] theorem adjointContinuousLinearMap_euc (n : ℕ)
    (g : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    adjointContinuousLinearMap (I := eucI n) g = ContinuousLinearMap.id ℝ
      (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) := by
  ext η
  have hconj : (conjDiffeomorph (I := eucI n) (n := 1) g :
      Multiplicative (EuclideanSpace ℝ (Fin n)) → Multiplicative (EuclideanSpace ℝ (Fin n))) =
      id := funext fun x ↦ by rw [conjDiffeomorph_apply, mul_inv_cancel_comm]; rfl
  rw [adjointContinuousLinearMap_apply, hconj, mfderiv_id]

/-- The coadjoint operator $\mathrm{Ad}_g^* \mu$ is the identity on
`Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
@[simp] theorem dualAd_euc (n : ℕ) (g : Multiplicative (EuclideanSpace ℝ (Fin n)))
    (μ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    dualAd (eucI n) g μ = μ := by
  ext η; simp only [dualAd_apply, adjointContinuousLinearMap_euc, ContinuousLinearMap.id_apply]

private theorem mdifferentiableAt_ofAdd {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    MDifferentiableAt (eucI n) (eucI n) (Multiplicative.ofAdd :
      EuclideanSpace ℝ (Fin n) → Multiplicative (EuclideanSpace ℝ (Fin n))) x := by
  rw [mdifferentiableAt_iff]
  exact ⟨continuous_ofAdd.continuousAt, (show writtenInExtChartAt (eucI n) (eucI n) x
      (Multiplicative.ofAdd : EuclideanSpace ℝ (Fin n) →
        Multiplicative (EuclideanSpace ℝ (Fin n))) = id from funext fun _ ↦ rfl) ▸
    differentiableWithinAt_id⟩

private theorem mdifferentiableAt_toAdd {n : ℕ} (g : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    MDifferentiableAt (eucI n) (eucI n) (Multiplicative.toAdd :
      Multiplicative (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)) g := by
  rw [mdifferentiableAt_iff]
  exact ⟨continuous_toAdd.continuousAt, (show writtenInExtChartAt (eucI n) (eucI n) g
      (Multiplicative.toAdd : Multiplicative (EuclideanSpace ℝ (Fin n)) →
        EuclideanSpace ℝ (Fin n)) = id from funext fun _ ↦ rfl) ▸
    differentiableWithinAt_id⟩

private theorem mfderiv_toAdd_apply {n : ℕ}
    (g : Multiplicative (EuclideanSpace ℝ (Fin n))) (v : TangentSpace (eucI n) g) :
    mfderiv (eucI n) (eucI n) (Multiplicative.toAdd :
      Multiplicative (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)) g v = v := by
  have h := (mdifferentiableAt_toAdd g).mfderiv_eq_fderiv_extChartAt_conj rfl
  rw [show extChartAt (eucI n) g.toAdd ∘ (Multiplicative.toAdd :
      Multiplicative (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)) ∘
      (extChartAt (eucI n) g).symm = id from funext fun _ ↦ rfl, fderiv_id] at h
  exact DFunLike.congr_fun h v

private theorem mdifferentiableAt_comp_toAdd_iff {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MDifferentiableAt (eucI n) 𝓘(ℝ, ℝ) (fun g ↦ φ g.toAdd) (Multiplicative.ofAdd x) ↔
      DifferentiableAt ℝ φ x :=
  ⟨fun h ↦ mdifferentiableAt_iff_differentiableAt.mp (h.comp x (mdifferentiableAt_ofAdd x)),
    fun h ↦ (mdifferentiableAt_iff_differentiableAt.mpr h).comp
      (Multiplicative.ofAdd x) (mdifferentiableAt_toAdd _)⟩

private theorem mulInvariantVectorField_euc {n : ℕ}
    (g : Multiplicative (EuclideanSpace ℝ (Fin n)))
    (η : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    (mulInvariantVectorField η g : EuclideanSpace ℝ (Fin n)) = eucAlgEquiv n η := by
  rw [GroupLieAlgebra.mulInvariantVectorField_apply]
  have hmul : MDifferentiableAt (eucI n) (eucI n) (g * ·) (1 : Multiplicative _) :=
    (contMDiffAt_mul_left (I := eucI n) (n := 1)).mdifferentiableAt one_ne_zero
  have h := hmul.mfderiv_eq_fderiv_extChartAt_conj rfl
  have hfd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ g.toAdd + v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (extChartAt (eucI n) (1 : Multiplicative (EuclideanSpace ℝ (Fin n))) 1) :=
    (hasFDerivAt_id _).const_add g.toAdd
  rw [show extChartAt (eucI n) ((g * ·) (1 : Multiplicative _)) ∘ (g * ·) ∘
      (extChartAt (eucI n) (1 : Multiplicative (EuclideanSpace ℝ (Fin n)))).symm =
      fun v : EuclideanSpace ℝ (Fin n) ↦ g.toAdd + v from funext fun _ ↦ rfl, hfd.fderiv] at h
  exact (DFunLike.congr_fun h η).trans (eucAlgEquiv_apply n η).symm

private theorem leftTrivializedDiff_toAdd_apply {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (η : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    leftTrivializedDiff (eucI n) (fun g ↦ φ g.toAdd) (Multiplicative.ofAdd x) η =
      fderiv ℝ φ x (eucAlgEquiv n η) := by
  rw [leftTrivializedDiff_apply]
  by_cases hφ : DifferentiableAt ℝ φ x
  · change mfderiv (eucI n) 𝓘(ℝ, ℝ) (φ ∘ Multiplicative.toAdd) (Multiplicative.ofAdd x)
        (mulInvariantVectorField η (Multiplicative.ofAdd x)) = _
    rw [mfderiv_comp_apply (Multiplicative.ofAdd x) (mdifferentiableAt_iff_differentiableAt.mpr hφ)
      (mdifferentiableAt_toAdd _) _, mfderiv_toAdd_apply]
    change mfderiv (eucI n) 𝓘(ℝ, ℝ) φ x _ = fderiv ℝ φ x (eucAlgEquiv n η)
    rw [mfderiv_eq_fderiv, mulInvariantVectorField_euc]; rfl
  · have hnot : ¬MDifferentiableAt (eucI n) 𝓘(ℝ, ℝ) (fun h ↦ φ h.toAdd)
        (Multiplicative.ofAdd x) := by rwa [mdifferentiableAt_comp_toAdd_iff φ x]
    rw [mfderiv_zero_of_not_mdifferentiableAt hnot, fderiv_zero_of_not_differentiableAt hφ,
      zero_apply, zero_apply]; rfl

/-- `eucDualEquiv` identifies the left-trivialized differential of `φ ∘ toAdd` with
`gradient φ x`. -/
theorem eucDualEquiv_leftTrivializedDiff {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    eucDualEquiv (leftTrivializedDiff (eucI n) (fun g ↦ φ g.toAdd) (Multiplicative.ofAdd x)) =
      gradient φ x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := ContinuousLinearEquiv.apply_symm_apply (eucAlgEquiv n) w
  rw [← hw, inner_eucDualEquiv, leftTrivializedDiff_toAdd_apply, hw,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-- `eucDualEquiv` identifies `leftTrivializedGrad` (`\label{eqn:grad}`) with `gradient f x`. -/
@[simp] theorem eucDualEquiv_leftTrivializedGrad {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    eucDualEquiv (leftTrivializedGrad (eucI n) (fun g ↦ f g.toAdd) (Multiplicative.ofAdd x)) =
      gradient f x := by rw [leftTrivializedGrad_def, eucDualEquiv_leftTrivializedDiff]

end EuclideanLieSetup

/-! ### 2. Continuous Bregman ODE (`eqn:EL_Re`) and $O(t^{-p})$ Convergence Rate -/

section EuclideanContinuousBregman

/-- `eucAlgEquiv n` identifies `leftTrivializedVelocity` of `t ↦ ofAdd (x t)` with `deriv x t`.
-/
@[simp] theorem eucAlgEquiv_leftTrivializedVelocity {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    eucAlgEquiv n (leftTrivializedVelocity (eucI n) (fun τ ↦ Multiplicative.ofAdd (x τ)) t) =
      deriv x t := by
  let g : ℝ → Multiplicative (EuclideanSpace ℝ (Fin n)) := fun τ ↦ Multiplicative.ofAdd (x τ)
  rw [← mulInvariantVectorField_euc (g t) (leftTrivializedVelocity (eucI n) g t),
    mulInvariantVectorField_leftTrivializedVelocity, curveVelocity_apply]
  have hfun : (Multiplicative.toAdd :
      Multiplicative (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)) ∘ g = x :=
    funext fun _ ↦ rfl
  by_cases hx : DifferentiableAt ℝ x t
  · have hg_diff := (mdifferentiableAt_ofAdd (x t)).comp t
      (mdifferentiableAt_iff_differentiableAt.mpr hx)
    have hcomp := mfderiv_comp_apply t (mdifferentiableAt_toAdd (g t)) hg_diff 1
    rw [hfun] at hcomp
    exact (mfderiv_toAdd_apply (g t) _).symm.trans (hcomp.symm.trans
      ((curveVelocity_apply (I := eucI n) (γ := x) (t := t)).symm.trans curveVelocity_eq_deriv))
  · have hg_not : ¬MDifferentiableAt 𝓘(ℝ, ℝ) (eucI n) g t := fun hg_diff ↦ by
      have hcomp := (mdifferentiableAt_toAdd (g t)).comp t hg_diff
      rw [hfun] at hcomp; exact hx (mdifferentiableAt_iff_differentiableAt.mp hcomp)
    have hv : (mfderiv 𝓘(ℝ, ℝ) (eucI n) g t (1 : TangentSpace 𝓘(ℝ, ℝ) t) :
        EuclideanSpace ℝ (Fin n)) = 0 := by
      rw [mfderiv_zero_of_not_mdifferentiableAt hg_not]; rfl
    exact hv.trans (deriv_zero_of_not_differentiableAt hx).symm

theorem leftTrivializedVelocity_ofAdd_eq {n : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    leftTrivializedVelocity (eucI n) (fun τ ↦ Multiplicative.ofAdd (x τ)) t =
      (eucAlgEquiv n).symm (deriv x t) :=
  (eucAlgEquiv n).injective (by
    rw [eucAlgEquiv_leftTrivializedVelocity, ContinuousLinearEquiv.apply_symm_apply])

private theorem eucAlgEquiv_lieAlgCurveDeriv {n : ℕ}
    (ξ : ℝ → GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    eucAlgEquiv n (lieAlgCurveDeriv (eucI n) ξ t) = deriv (fun τ ↦ eucAlgEquiv n (ξ τ)) t := by
  let ψ := (eucAlgEquiv n).symm.trans
    (lieAlgEquivModel (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ eucAlgEquiv n (ξ τ)
  rw [lieAlgCurveDeriv_def, show (fun τ ↦ lieAlgEquivModel (eucI n)
      (Multiplicative (EuclideanSpace ℝ (Fin n))) (ξ τ)) = fun τ ↦ ψ (u τ) from funext fun τ ↦ by
    simp only [ψ, u, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]]
  change ψ.symm (deriv (fun τ ↦ ψ (u τ)) t) = deriv u t
  by_cases hu : DifferentiableAt ℝ u t
  · have hc := (ψ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
    change deriv (fun τ ↦ ψ (u τ)) t = ψ (deriv u t) at hc; rw [hc, ψ.symm_apply_apply]
  · have hnot : ¬DifferentiableAt ℝ (fun τ ↦ ψ (u τ)) t := fun h ↦
      hu ((ψ.symm.toContinuousLinearMap.differentiableAt.comp t h).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (ψ.symm_apply_apply (u τ)).symm))
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hu, map_zero]

@[simp] theorem eucAlgEquiv_lieAlgCurveDeriv_leftTrivializedVelocity {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    eucAlgEquiv n (lieAlgCurveDeriv (eucI n)
        (leftTrivializedVelocity (eucI n) (fun τ ↦ Multiplicative.ofAdd (x τ))) t) =
      deriv (deriv x) t := by
  rw [eucAlgEquiv_lieAlgCurveDeriv]; simp_rw [eucAlgEquiv_leftTrivializedVelocity]

theorem eucDualEquiv_inertia_lieAlgCurveDeriv_leftTrivializedVelocity {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    eucDualEquiv (eucInertiaOp n (lieAlgCurveDeriv (eucI n)
        (leftTrivializedVelocity (eucI n) (fun τ ↦ Multiplicative.ofAdd (x τ))) t)) =
      deriv (deriv x) t := by
  rw [eucDualEquiv_eucInertiaOp, eucAlgEquiv_lieAlgCurveDeriv_leftTrivializedVelocity]

/-- **Continuous-time Bregman Euler–Lagrange equation on $\mathbb{R}^n$ (`\label{eqn:EL_Re}`,
`CDC21.1.tex` lines 378–382)**: $\ddot x + \frac{p+1}{t}\dot x + C p^2 t^{p-2}\nabla f(x) = 0$.
-/
theorem satisfiesBregmanEL_euclidean_iff
    {n : ℕ} (p C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (S : Set ℝ) :
    SatisfiesBregmanEL (eucI n) (eucInertiaOp n) p C 1 (fun g ↦ f g.toAdd)
        (fun t ↦ Multiplicative.ofAdd (x t))
        (leftTrivializedVelocity (eucI n) (fun t ↦ Multiplicative.ofAdd (x t))) S ↔
      ∀ t ∈ S, deriv (deriv x) t + ((p + 1) / t) • deriv x t +
        (C * p ^ 2 * t ^ (p - 2)) • gradient f (x t) = 0 := by
  rw [satisfiesBregmanEL_iff]
  refine ⟨fun ⟨_, h⟩ t ht ↦ ?_, fun h ↦ ⟨isKinematicsCurve_leftTrivializedVelocity _ S,
      fun t ht ↦ eucDualEquiv.injective ?_⟩⟩
  · simpa only [dualInfAd_euc, sub_zero, map_add, map_smul, map_zero, eucDualEquiv_eucInertiaOp,
      eucAlgEquiv_lieAlgCurveDeriv_leftTrivializedVelocity, eucAlgEquiv_leftTrivializedVelocity,
      eucDualEquiv_leftTrivializedGrad, one_mul] using congrArg eucDualEquiv (h t ht)
  · simpa only [dualInfAd_euc, sub_zero, map_add, map_smul, map_zero, eucDualEquiv_eucInertiaOp,
      eucAlgEquiv_lieAlgCurveDeriv_leftTrivializedVelocity, eucAlgEquiv_leftTrivializedVelocity,
      eucDualEquiv_leftTrivializedGrad, one_mul] using h t ht

/-- **Continuous Euler–Lagrange characterization on $\mathbb{R}^n$ (`\label{eqn:EL_Re}`)**:
equivalence between `SatisfiesContinuousEL` for `bregmanLagrangian` and `\label{eqn:EL_Re}`. -/
theorem satisfiesContinuousEL_bregmanLagrangian_euclidean_iff
    {n : ℕ} {p C : ℝ} (hp : p ≠ 0) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} (hS : IsOpen S) (hS_pos : S ⊆ Ioi 0)
    (hx : ContDiffOn ℝ 2 x S) (hf : ∀ t ∈ S, DifferentiableAt ℝ f (x t)) :
    SatisfiesContinuousEL (eucI n)
        (bregmanLagrangian (eucI n) (eucInertiaOp n) p C 1 (fun g ↦ f g.toAdd))
        (fun t ↦ Multiplicative.ofAdd (x t))
        (leftTrivializedVelocity (eucI n) (fun t ↦ Multiplicative.ofAdd (x t))) S ↔
      ∀ t ∈ S, deriv (deriv x) t + ((p + 1) / t) • deriv x t +
        (C * p ^ 2 * t ^ (p - 2)) • gradient f (x t) = 0 := by
  have hξ : ∀ t ∈ S, DifferentiableAt ℝ
      (fun τ ↦ lieAlgEquivModel (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))
        (leftTrivializedVelocity (eucI n) (fun s ↦ Multiplicative.ofAdd (x s)) τ)) t := by
    intro t ht
    let ψ := (lieAlgEquivModel (eucI n)
      (Multiplicative (EuclideanSpace ℝ (Fin n)))).toContinuousLinearMap.comp
      (eucAlgEquiv n).symm.toContinuousLinearMap
    rw [show (fun τ ↦ lieAlgEquivModel (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))
        (leftTrivializedVelocity (eucI n) (fun s ↦ Multiplicative.ofAdd (x s)) τ)) =
        fun τ ↦ ψ (deriv x τ) from funext fun τ ↦ by
      simp only [ψ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        leftTrivializedVelocity_ofAdd_eq]]
    exact ψ.differentiableAt.comp t
      (((hx.contDiffAt (hS.mem_nhds ht)).derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)
  rw [satisfiesContinuousEL_bregmanLagrangian_iff (isInertiaOperator_eucInertiaOp n).symm hp hS
    hS_pos hξ (fun t ht ↦ (mdifferentiableAt_comp_toAdd_iff f (x t)).mpr (hf t ht)),
    satisfiesBregmanEL_euclidean_iff]

/-- Euclidean Bregman Lyapunov energy $E_{\mathrm{Euc}}(t) = \frac{1}{2}\|p(x(t) - x^*) + t \dot
x(t)\|^2 + C p^2 t^p (f(x(t)) - f(x^*))$. -/
def eucBregmanLyapunov {n : ℕ} (p C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ‖p • (x t - xStar) + t • deriv x t‖ ^ 2 / 2 + C * p ^ 2 * t ^ p * (f (x t) - f xStar)

theorem eucBregmanLyapunov_def {n : ℕ} (p C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    eucBregmanLyapunov p C f xStar x = fun t ↦
      ‖p • (x t - xStar) + t • deriv x t‖ ^ 2 / 2 +
        C * p ^ 2 * t ^ p * (f (x t) - f xStar) := by rfl

@[simp] theorem eucBregmanLyapunov_apply {n : ℕ} (p C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    eucBregmanLyapunov p C f xStar x t =
      ‖p • (x t - xStar) + t • deriv x t‖ ^ 2 / 2 +
        C * p ^ 2 * t ^ p * (f (x t) - f xStar) := by rfl

private theorem convexOn_inner_gradient_sub_le {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ D f)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hy : y ∈ D) (hf : DifferentiableAt ℝ f x) :
    inner ℝ (gradient f x) (y - x) ≤ f y - f x := by
  let g : ℝ → ℝ := fun τ ↦ f (x + τ • (y - x))
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hf_grad := hf.hasFDerivAt
  rw [← toDual_gradient, show x = x + (0 : ℝ) • (y - x) by simp] at hf_grad
  have hg_deriv := hf_grad.comp_hasDerivAt 0 hline
  rw [InnerProductSpace.toDual_apply_apply] at hg_deriv
  have htend : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (g τ - g 0)) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient f x) (y - x))) := by
    simpa [g, Function.comp_apply, slope_def_field, div_eq_inv_mul] using
      hg_deriv.tendsto_slope_zero_right
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
  have hle := hconv.2 hx hy (sub_nonneg.mpr hτ.2.le) hτ.1.le (by ring)
  simp only [g, zero_smul, add_zero, smul_eq_mul] at hle ⊢
  rw [show x + τ • (y - x) = (1 - τ) • x + τ • y by module, ← div_eq_inv_mul, div_le_iff₀ hτ.1]
  linarith

private theorem hasDerivAt_eucBregmanLyapunov {n : ℕ} {p C t : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht : 0 < t) (hx_cd : ContDiffAt ℝ 2 x t) (hf : DifferentiableAt ℝ f (x t))
    (hode_t : deriv (deriv x) t + ((p + 1) / t) • deriv x t +
      (C * p ^ 2 * t ^ (p - 2)) • gradient f (x t) = 0) :
    HasDerivAt (eucBregmanLyapunov p C f xStar x) (C * p ^ 3 * t ^ (p - 1) *
      (f (x t) - f xStar - inner ℝ (gradient f (x t)) (x t - xStar))) t := by
  have hx_diff := hx_cd.differentiableAt two_ne_zero
  have hx'_diff := (hx_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ p • (x τ - xStar) + τ • deriv x τ
  have hu_deriv : HasDerivAt u ((p + 1) • deriv x t + t • deriv (deriv x) t) t :=
    (((hx_diff.hasDerivAt.sub_const xStar).const_smul p).add
      (((hasDerivAt_id' t).smul hx'_diff.hasDerivAt).congr_deriv (add_comm _ _))).congr_deriv
      (by module)
  have hu_eq : (p + 1) • deriv x t + t • deriv (deriv x) t =
      -(C * p ^ 2 * t ^ (p - 1)) • gradient f (x t) := by
    have hpow : t * t ^ (p - 2) = t ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one ht.ne' (p - 2), show p - 2 + 1 = p - 1 by ring]
    have hts := congrArg (t • ·) hode_t; rw [smul_zero] at hts
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne',
      show t * (C * p ^ 2 * t ^ (p - 2)) = C * p ^ 2 * (t * t ^ (p - 2)) from by ring, hpow]
      at hts
    rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, ← hts]; module
  have hnorm_deriv : HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2 / 2)
      (-C * p ^ 3 * t ^ (p - 1) * inner ℝ (gradient f (x t)) (x t - xStar) -
        C * p ^ 2 * t ^ p * inner ℝ (gradient f (x t)) (deriv x t)) t := by
    refine ((hu_deriv.norm_sq).div_const 2).congr_deriv ?_
    rw [hu_eq]; simp only [u, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (x t - xStar) (gradient f (x t)),
      real_inner_comm (deriv x t) (gradient f (x t)),
      show t ^ p = t ^ (p - 1) * t by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]]
    ring
  have hfx_deriv : HasDerivAt (fun τ ↦ f (x τ) - f xStar)
      (inner ℝ (gradient f (x t)) (deriv x t)) t := by
    have hfd := hf.hasFDerivAt; rw [← toDual_gradient] at hfd
    exact (hfd.comp_hasDerivAt t hx_diff.hasDerivAt).sub_const (f xStar)
  have hpot_deriv : HasDerivAt (fun τ ↦ C * p ^ 2 * τ ^ p * (f (x τ) - f xStar))
      (C * p ^ 3 * t ^ (p - 1) * (f (x t) - f xStar) +
        C * p ^ 2 * t ^ p * inner ℝ (gradient f (x t)) (deriv x t)) t :=
    (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (C * p ^ 2)).mul
      hfx_deriv).congr_deriv (by ring)
  rw [eucBregmanLyapunov_def, hasDerivAt_iff_hasFDerivAt]
  exact ((hnorm_deriv.add hpot_deriv).congr_deriv (by ring)).hasFDerivAt

/-- Monotonicity of `eucBregmanLyapunov` along any $C^2$ convex-objective Euclidean Bregman
Euler–Lagrange solution on `Ici t₀` (`t₀ > 0`, `p ≥ 0`, `C ≥ 0`). -/
theorem eucBregmanLyapunov_antitoneOn
    {n : ℕ} {p C t₀ : ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (hxStar : xStar ∈ D) (hx_mem : ∀ t ∈ Ici t₀, x t ∈ D)
    (hconv : ConvexOn ℝ D f) (hf : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (hx : ∀ t ∈ Ici t₀, ContDiffAt ℝ 2 x t)
    (hode : SatisfiesBregmanEL (eucI n) (eucInertiaOp n) p C 1 (fun g ↦ f g.toAdd)
      (fun t ↦ Multiplicative.ofAdd (x t))
      (leftTrivializedVelocity (eucI n) (fun t ↦ Multiplicative.ofAdd (x t))) (Ici t₀)) :
    AntitoneOn (eucBregmanLyapunov p C f xStar x) (Ici t₀) := by
  have hode_euc := (satisfiesBregmanEL_euclidean_iff p C f x (Ici t₀)).mp hode
  have hd : ∀ t ∈ Ici t₀, HasDerivAt (eucBregmanLyapunov p C f xStar x)
      (C * p ^ 3 * t ^ (p - 1) *
        (f (x t) - f xStar - inner ℝ (gradient f (x t)) (x t - xStar))) t := fun t ht ↦
    hasDerivAt_eucBregmanLyapunov (ht₀.trans_le ht) (hx t ht) (hf (x t) (hx_mem t ht))
      (hode_euc t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (fun t ht ↦ (hd t ht).differentiableAt.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
  have ht_pos : 0 < t := ht₀.trans_le (interior_subset ht)
  have h := convexOn_inner_gradient_sub_le hconv (hx_mem t (interior_subset ht)) hxStar
    (hf (x t) (hx_mem t (interior_subset ht)))
  rw [← neg_sub (x t) xStar, inner_neg_right] at h
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- **Pointwise $\mathcal{O}(t^{-p})$ convergence bound on $\mathbb{R}^n$** (Proposition 2,
`\label{prop:EL_Breg}`, `CDC21.1.tex` lines 303–308, 378–382). -/
theorem euc_bregmanEL_pointwise_rate
    {n : ℕ} {p C t₀ t : ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : 0 < p) (hC : 0 < C) (ht₀ : 0 < t₀)
    (hxStar : xStar ∈ D) (hx_mem : ∀ s ∈ Ici t₀, x s ∈ D)
    (hconv : ConvexOn ℝ D f) (hf : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (hx : ∀ s ∈ Ici t₀, ContDiffAt ℝ 2 x s)
    (hode : SatisfiesBregmanEL (eucI n) (eucInertiaOp n) p C 1 (fun g ↦ f g.toAdd)
      (fun s ↦ Multiplicative.ofAdd (x s))
      (leftTrivializedVelocity (eucI n) (fun s ↦ Multiplicative.ofAdd (x s))) (Ici t₀))
    (ht : t₀ ≤ t) :
    f (x t) - f xStar ≤ (eucBregmanLyapunov p C f xStar x t₀ / (C * p ^ 2)) * t ^ (-p) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hanti := eucBregmanLyapunov_antitoneOn hp.le hC.le ht₀ hxStar hx_mem hconv hf hx hode
  have hle : C * p ^ 2 * t ^ p * (f (x t) - f xStar) ≤ eucBregmanLyapunov p C f xStar x t := by
    rw [eucBregmanLyapunov_apply]; linarith [sq_nonneg ‖p • (x t - xStar) + t • deriv x t‖]
  have hdenom : 0 < C * p ^ 2 * t ^ p :=
    mul_pos (mul_pos hC (sq_pos_of_pos hp)) (Real.rpow_pos_of_pos ht_pos p)
  refine ((le_div_iff₀' hdenom).mpr (hle.trans (hanti le_rfl ht ht))).trans_eq ?_
  rw [Real.rpow_neg ht_pos.le, div_mul_eq_div_div, div_eq_mul_inv]

/-- **Asymptotic $\mathcal{O}(t^{-p})$ convergence rate on $\mathbb{R}^n$** (Proposition 2,
`\label{prop:EL_Breg}`, `CDC21.1.tex` lines 303–308, 378–382). -/
theorem euc_bregmanEL_convergence_rate
    {n : ℕ} {p C t₀ : ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : 0 < p) (hC : 0 < C) (ht₀ : 0 < t₀)
    (hxStar : xStar ∈ D) (hx_mem : ∀ s ∈ Ici t₀, x s ∈ D)
    (hconv : ConvexOn ℝ D f) (hf : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (hmin : ∀ y ∈ D, f xStar ≤ f y) (hx : ∀ s ∈ Ici t₀, ContDiffAt ℝ 2 x s)
    (hode : SatisfiesBregmanEL (eucI n) (eucInertiaOp n) p C 1 (fun g ↦ f g.toAdd)
      (fun s ↦ Multiplicative.ofAdd (x s))
      (leftTrivializedVelocity (eucI n) (fun s ↦ Multiplicative.ofAdd (x s))) (Ici t₀)) :
    (fun t : ℝ ↦ f (x t) - f xStar) =O[atTop] (fun t : ℝ ↦ t ^ (-p)) := by
  refine IsBigO.of_bound (eucBregmanLyapunov p C f xStar x t₀ / (C * p ^ 2)) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (x t) (hx_mem t ht))),
    Real.norm_of_nonneg (Real.rpow_nonneg (ht₀.trans_le ht).le (-p))]
  exact euc_bregmanEL_pointwise_rate hp hC ht₀ hxStar hx_mem hconv hf hx hode ht

end EuclideanContinuousBregman

/-! ### 3. Discrete Kinetic Energy, Proposition 4, and Explicit Step Update -/

section EuclideanDiscreteIntegrator

/-- Euclidean discrete kinetic energy $T_d(\Delta x) = \frac{1}{2}\|\Delta x\|^2$
(`\label{eqn:Td_Re}`, `CDC21.1.tex` line 388). -/
def eucDiscreteKinEnergy {n : ℕ} (Δx : Multiplicative (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (1 / 2 : ℝ) * ‖Δx.toAdd‖ ^ 2

theorem eucDiscreteKinEnergy_def {n : ℕ} :
    (eucDiscreteKinEnergy : Multiplicative (EuclideanSpace ℝ (Fin n)) → ℝ) =
      fun Δx ↦ (1 / 2 : ℝ) * ‖Δx.toAdd‖ ^ 2 := by rfl

@[simp] theorem eucDiscreteKinEnergy_apply {n : ℕ}
    (Δx : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    eucDiscreteKinEnergy Δx = (1 / 2 : ℝ) * ‖Δx.toAdd‖ ^ 2 := by rfl

/-- Time-reversal symmetry $T_d(\Delta x^{-1}) = T_d(\Delta x)$ (`CDC21.1.tex` line 367). -/
theorem eucDiscreteKinEnergy_inv {n : ℕ} (Δx : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    eucDiscreteKinEnergy Δx⁻¹ = eucDiscreteKinEnergy Δx := by
  simp only [eucDiscreteKinEnergy_apply, toAdd_inv, norm_neg]

/-- Self-adjointness of `bregmanDiscreteLagrangian` for `eucDiscreteKinEnergy`. -/
theorem isSelfAdjointDiscreteLagrangian_euc {n : ℕ} (p C lam : ℝ)
    (f : Multiplicative (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsSelfAdjointDiscreteLagrangian
      (bregmanDiscreteLagrangian (eucDiscreteKinEnergy (n := n)) p C lam f) :=
  isSelfAdjointDiscreteLagrangian_bregman eucDiscreteKinEnergy p C lam f eucDiscreteKinEnergy_inv

theorem mdifferentiableAt_eucDiscreteKinEnergy {n : ℕ}
    (Δx : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    MDifferentiableAt (eucI n) 𝓘(ℝ, ℝ) eucDiscreteKinEnergy Δx := by
  rw [eucDiscreteKinEnergy_def, ← ofAdd_toAdd Δx]
  exact (mdifferentiableAt_comp_toAdd_iff
    (fun v : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) Δx.toAdd).mpr
    ((hasStrictFDerivAt_norm_sq Δx.toAdd).differentiableAt.const_mul (1 / 2 : ℝ))

/-- Under `eucDualEquiv`, the left-trivialized differential of `eucDiscreteKinEnergy` at
`Multiplicative.ofAdd Δx` equals `Δx` (`CDC21.1.tex` line 395). -/
@[simp] theorem eucDualEquiv_leftTrivializedDiff_kinEnergy {n : ℕ}
    (Δx : EuclideanSpace ℝ (Fin n)) :
    eucDualEquiv (leftTrivializedDiff (eucI n) eucDiscreteKinEnergy
      (Multiplicative.ofAdd Δx)) = Δx := by
  rw [eucDiscreteKinEnergy_def]
  have hgrad : HasGradientAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) Δx Δx := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq Δx).hasFDerivAt.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]; ring
  exact (eucDualEquiv_leftTrivializedDiff _ Δx).trans hgrad.gradient

private theorem mdifferentiableAt_mul_toAdd {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ Δx : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f (x₀ + Δx)) :
    MDifferentiableAt (eucI n) 𝓘(ℝ, ℝ) (fun g ↦ f g.toAdd)
      (Multiplicative.ofAdd x₀ * Multiplicative.ofAdd Δx) := by
  rw [← ofAdd_add]; exact (mdifferentiableAt_comp_toAdd_iff f (x₀ + Δx)).mpr hf

/-- **Proposition 4 (`\label{eqn:muk_Re}`, `CDC21.1.tex` line 395)**: explicit minus discrete
momentum $v_k = \frac{\phi_{k,k+1}}{h_k}\Delta x_k + \frac{h_k\theta_k}{2}\nabla \mathsf{f}_k$.
-/
theorem eucMomentumMinus_bregman
    {n : ℕ} (p C t₀ t₁ : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ Δx : EuclideanSpace ℝ (Fin n)}
    (hf₀ : DifferentiableAt ℝ f x₀) (hf₁ : DifferentiableAt ℝ f (x₀ + Δx)) :
    eucDualEquiv (discreteMomentumMinus (eucI n)
      (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
      t₀ t₁ (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx)) =
      (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀)) • Δx +
        ((t₁ - t₀) * bregmanTheta p C 1 t₀ / 2) • gradient f x₀ := by
  rw [discreteMomentumMinus_bregmanDiscreteLagrangian p C 1 t₀ t₁
    (mdifferentiableAt_eucDiscreteKinEnergy _) ((mdifferentiableAt_comp_toAdd_iff f x₀).mpr hf₀)
    (mdifferentiableAt_mul_toAdd hf₁), dualAd_euc, bregmanTimeMidpoint_eq, map_add, map_smul,
    map_smul, eucDualEquiv_leftTrivializedDiff_kinEnergy, eucDualEquiv_leftTrivializedGrad]
  congr 2; ring

/-- **Proposition 4 (`\label{eqn:mukp_Re}`, `CDC21.1.tex` line 396)**: recursive momentum update
$v_{k+1} = v_k - \frac{h_k\theta_k}{2}\nabla \mathsf{f}_k -
\frac{h_k\theta_{k+1}}{2}\nabla \mathsf{f}_{k+1}$. -/
theorem eucMomentumPlus_bregman
    {n : ℕ} (p C t₀ t₁ : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ Δx : EuclideanSpace ℝ (Fin n)}
    (hf₀ : DifferentiableAt ℝ f x₀) (hf₁ : DifferentiableAt ℝ f (x₀ + Δx)) :
    eucDualEquiv (discreteMomentumPlus (eucI n)
      (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
      t₀ t₁ (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx)) =
      eucDualEquiv (discreteMomentumMinus (eucI n)
        (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
        t₀ t₁ (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx)) -
        ((t₁ - t₀) * bregmanTheta p C 1 t₀ / 2) • gradient f x₀ -
        ((t₁ - t₀) * bregmanTheta p C 1 t₁ / 2) • gradient f (x₀ + Δx) := by
  rw [discreteMomentumPlus_bregmanDiscreteLagrangian_eq_dualAd p C 1 t₀ t₁
    (mdifferentiableAt_eucDiscreteKinEnergy _) ((mdifferentiableAt_comp_toAdd_iff f x₀).mpr hf₀)
    (mdifferentiableAt_mul_toAdd hf₁), dualAd_euc, ← ofAdd_add, map_sub, map_sub, map_smul,
    map_smul, eucDualEquiv_leftTrivializedGrad, eucDualEquiv_leftTrivializedGrad,
    div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- Direct formula for Euclidean plus discrete momentum $v_{k+1}$. -/
theorem eucMomentumPlus_bregman_direct
    {n : ℕ} (p C t₀ t₁ : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ Δx : EuclideanSpace ℝ (Fin n)} (hf₁ : DifferentiableAt ℝ f (x₀ + Δx)) :
    eucDualEquiv (discreteMomentumPlus (eucI n)
      (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
      t₀ t₁ (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx)) =
      (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀)) • Δx -
        ((t₁ - t₀) * bregmanTheta p C 1 t₁ / 2) • gradient f (x₀ + Δx) := by
  rw [discreteMomentumPlus_bregmanDiscreteLagrangian p C 1 t₀ t₁
    (mdifferentiableAt_eucDiscreteKinEnergy _) (mdifferentiableAt_mul_toAdd hf₁),
    bregmanTimeMidpoint_eq, ← ofAdd_add, map_sub, map_smul, map_smul,
    eucDualEquiv_leftTrivializedDiff_kinEnergy, eucDualEquiv_leftTrivializedGrad]
  congr 2; ring

/-- **Proposition 4 (`\label{eqn:Ek_Breg}` with `\label{eqn:Td_Re}`, `CDC21.1.tex` line 402)**:
explicit minus discrete energy $E_k$. -/
theorem eucDiscreteEnergyMinus_bregman
    {n : ℕ} (p C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0)
    (x₀ Δx : EuclideanSpace ℝ (Fin n)) :
    discreteEnergyMinus
      (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
      t₀ t₁ (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx) =
      (bregmanPhiDeriv p 1 ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * ((1 / 2 : ℝ) * ‖Δx‖ ^ 2) -
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C 1 t₀ * f x₀ +
        (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * ((1 / 2 : ℝ) * ‖Δx‖ ^ 2) +
        (bregmanTheta p C 1 t₀ / 2) * f x₀ + (bregmanTheta p C 1 t₁ / 2) * f (x₀ + Δx) := by
  rw [discreteEnergyMinus_bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd)
    ht₀ ht₁ hh (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx)]
  simp only [eucDiscreteKinEnergy_apply, toAdd_ofAdd, ← ofAdd_add]

/-- **Proposition 4 (`\label{eqn:Ekp_Breg}` with `\label{eqn:Td_Re}`, `CDC21.1.tex` line 402)**:
explicit plus discrete energy $E_{k+1}$. -/
theorem eucDiscreteEnergyPlus_bregman
    {n : ℕ} (p C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0)
    (x₀ Δx : EuclideanSpace ℝ (Fin n)) :
    discreteEnergyPlus
      (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
      t₀ t₁ (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx) =
      -(bregmanPhiDeriv p 1 ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * ((1 / 2 : ℝ) * ‖Δx‖ ^ 2) +
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C 1 t₁ * f (x₀ + Δx) +
        (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * ((1 / 2 : ℝ) * ‖Δx‖ ^ 2) +
        (bregmanTheta p C 1 t₀ / 2) * f x₀ + (bregmanTheta p C 1 t₁ / 2) * f (x₀ + Δx) := by
  rw [discreteEnergyPlus_bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd)
    ht₀ ht₁ hh (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx)]
  simp only [eucDiscreteKinEnergy_apply, toAdd_ofAdd, ← ofAdd_add]

/-- **Proposition 4 (`CDC21.1.tex` lines 392–396, 402–403)**: characterization of
`SatisfiesDiscreteEL` for the Euclidean discrete Bregman Lagrangian along
$x_{k+1} = x_k + \Delta x_k$. -/
theorem satisfiesDiscreteEL_bregman_euclidean_iff
    {n : ℕ} (p C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (Δx : Fin N → EuclideanSpace ℝ (Fin n))
    (hkin : ∀ k : Fin N, x k.succ = x k.castSucc + Δx k)
    (ht_pos : ∀ i : Fin (N + 1), 0 < t i)
    (ht_ne : ∀ k : Fin N, t k.succ - t k.castSucc ≠ 0)
    (hf : ∀ i : Fin (N + 1), DifferentiableAt ℝ f (x i)) :
    SatisfiesDiscreteEL (eucI n)
        (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
        t (fun i ↦ Multiplicative.ofAdd (x i)) (fun k ↦ Multiplicative.ofAdd (Δx k)) ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        let h_k := t k.succ - t k.castSucc
        let h_k' := t k'.succ - t k'.castSucc
        let t_mid := (t k.castSucc + t k.succ) / 2
        let t_mid' := (t k'.castSucc + t k'.succ) / 2
        (bregmanPhi p 1 t_mid / h_k) • Δx k -
            (h_k * bregmanTheta p C 1 (t k.succ) / 2) • gradient f (x k.succ) =
          (bregmanPhi p 1 t_mid' / h_k') • Δx k' +
            (h_k' * bregmanTheta p C 1 (t k'.castSucc) / 2) • gradient f (x k'.castSucc) ∧
        -(bregmanPhiDeriv p 1 t_mid / (2 * h_k)) * ((1 / 2 : ℝ) * ‖Δx k‖ ^ 2) +
            (h_k / 2) * bregmanThetaDeriv p C 1 (t k.succ) * f (x k.succ) +
            (bregmanPhi p 1 t_mid / h_k ^ 2) * ((1 / 2 : ℝ) * ‖Δx k‖ ^ 2) +
            (bregmanTheta p C 1 (t k.castSucc) / 2) * f (x k.castSucc) +
            (bregmanTheta p C 1 (t k.succ) / 2) * f (x k.succ) =
          (bregmanPhiDeriv p 1 t_mid' / (2 * h_k')) * ((1 / 2 : ℝ) * ‖Δx k'‖ ^ 2) -
            (h_k' / 2) * bregmanThetaDeriv p C 1 (t k'.castSucc) * f (x k'.castSucc) +
            (bregmanPhi p 1 t_mid' / h_k' ^ 2) * ((1 / 2 : ℝ) * ‖Δx k'‖ ^ 2) +
            (bregmanTheta p C 1 (t k'.castSucc) / 2) * f (x k'.castSucc) +
            (bregmanTheta p C 1 (t k'.succ) / 2) * f (x k'.succ) := by
  have hkinG : IsDiscreteKinematics
      (fun i ↦ Multiplicative.ofAdd (x i)) (fun k ↦ Multiplicative.ofAdd (Δx k)) := by
    rw [isDiscreteKinematics_iff]; intro k; rw [← ofAdd_add, hkin k]
  rw [satisfiesDiscreteEL_bregmanDiscreteLagrangian_iff eucDiscreteKinEnergy p C 1
    (fun g ↦ f g.toAdd) t _ _ hkinG ht_pos ht_ne
    (fun k ↦ mdifferentiableAt_eucDiscreteKinEnergy _)
    (fun i ↦ (mdifferentiableAt_comp_toAdd_iff f (x i)).mpr (hf i))]
  refine forall₂_congr fun k hk ↦ ?_; dsimp only
  refine and_congr ?_ (by simp only [eucDiscreteKinEnergy_apply, toAdd_ofAdd])
  rw [← (eucDualEquiv (n := n)).injective.eq_iff]
  simp only [dualAd_euc, map_sub, map_add, map_smul, eucDualEquiv_leftTrivializedDiff_kinEnergy,
    eucDualEquiv_leftTrivializedGrad, div_mul_eq_mul_div]

/-- **Explicit step update (`CDC21.1.tex` line 406)**: for $h = t_1 - t_0 \ne 0$ and
$\phi(t_{0,1}) \ne 0$, solving `\label{eqn:muk_Re}` for $\Delta x$ yields
$\Delta x = \frac{h}{\phi}\left(v_0 - \frac{h\theta_0}{2}\nabla \mathsf{f}(x_0)\right)$. -/
theorem eucMomentumMinus_eq_iff_step
    {n : ℕ} {p C t₀ t₁ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ Δx v₀ : EuclideanSpace ℝ (Fin n)}
    (hf₀ : DifferentiableAt ℝ f x₀) (hf₁ : DifferentiableAt ℝ f (x₀ + Δx))
    (hphi : bregmanPhi p 1 ((t₀ + t₁) / 2) ≠ 0) (hh : t₁ - t₀ ≠ 0) :
    v₀ = eucDualEquiv (discreteMomentumMinus (eucI n)
      (bregmanDiscreteLagrangian eucDiscreteKinEnergy p C 1 (fun g ↦ f g.toAdd))
      t₀ t₁ (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd Δx)) ↔
      Δx = ((t₁ - t₀) / bregmanPhi p 1 ((t₀ + t₁) / 2)) •
        (v₀ - ((t₁ - t₀) * bregmanTheta p C 1 t₀ / 2) • gradient f x₀) := by
  rw [eucMomentumMinus_bregman p C t₀ t₁ hf₀ hf₁, eq_comm, ← eq_sub_iff_add_eq,
    ← eq_inv_smul_iff₀ (div_ne_zero hphi hh), inv_div, eq_comm]

end EuclideanDiscreteIntegrator

end Papers.arxiv_2103_14166
