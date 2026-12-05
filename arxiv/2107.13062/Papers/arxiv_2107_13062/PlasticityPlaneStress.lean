module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Three-Dimensional $J_2$ Plasticity and Plane-Stress Enforcement

Formalization of Sections 3.5 and 3.6 and the concrete hardening laws of Section 4.3 from
Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs, *A General-Purpose,
Inelastic, Rotation-Free Kirchhoff–Love Shell Formulation for Peridynamics* (`arXiv:2107.13062v1`).

Three-dimensional co-rotational isotropic $J_2$ radial-return plasticity, Voce–linear and linear
benchmark hardening laws, Simo–Taylor consistent tangent stiffness and directional linearization,
zero through-thickness plane-stress Newton enforcement (Algorithm 2), and implicit midpoint
Jacobian/thickness updates on `Matrix (Fin 3) (Fin 3) ℝ`.

## Main declarations

- `isotropicElasticTensor`, `isotropicElasticTensor_eq_isotropicElasticity`,
  `applyMatrix_isotropicElasticTensor_of_isSymm`, `trialCauchyStress`, `trialDevStress`,
  `vonMisesStress`, `vonMisesStress_eq_sqrt_three_halves_mul_norm`, `vonMisesStress_add_smul_one`,
  `vonMisesStress_smul`, `vonMisesStress_eq_zero_iff`, `yieldFunction`.
- `consistencyResidual`, `consistencyNewtonStep`, `hasDerivAt_consistencyResidual`,
  `consistencyNewtonStep_eq_sub_div_deriv`, `existsUnique_pos_consistencyResidual_eq_zero`,
  `linearHardening`, `consistencyNewtonStep_linearHardening`, `ductileFractureHardening`,
  `aluminum6061Hardening`, `voceLinearHardening`, `voceLinearHardeningModulus`,
  `hasDerivAt_voceLinearHardening`, `monotoneOn_voceLinearHardening`,
  `existsUnique_pos_consistencyResidual_voceLinearHardening`, `radialReturnStress`,
  `plasticStrainUpdate`, `j2StressUpdate`, `trace_radialReturnStress`,
  `vonMisesStress_radialReturnStress_eq`, `yieldFunction_radialReturnStress_eq_zero`.
- `deviatoricFlowDir`, `norm_deviatoricFlowDir`, `deviatoricFlowDir_two_two_sq_le`,
  `consistentTangentBeta`, `consistentTangentGammaBar`, `consistentTangent`,
  `hasMinorSymm_consistentTangent`, `hasMajorSymm_consistentTangent`,
  `le_consistentTangent_two_two`, `consistentTangent_two_two_pos`,
  `consistentTangent_two_two_le_elastic`, `hasDerivAt_radialReturnStress_linearHardening`,
  `planeStressNewtonStep`, `planeStress_denom_ne_zero`,
  `trialCauchyStress_planeStressNewtonStep_two_two_eq_zero`, `midpointFactor`,
  `jacobianMidpointUpdate`, `thicknessMidpointUpdate`, `midpoint_rate_eq_iff`,
  `jacobianMidpointUpdate_pos`, `thicknessMidpointUpdate_pos`, `abs_midpointFactor_one_sub_exp_le`.

## Source correspondence

- `main.tex`, Section 3.5:
  `\label{eq:trial_stress}`, `\label{eq:plastic_stress_update}`.
- `main.tex`, Section 3.6:
  `\label{alg:zero_thick_stress}`,
  `\label{eqn:h_update}`.
- `main.tex`, Section 4.3: `\label{sec:necking}` (line 1400),
  `\label{sec:plastic_fracture}` (line 1564), `\label{sec:tearing_fracture}` (line 1631).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13062

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma sum_sq_eq_frobenius_norm_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2) = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _

private lemma sqrt_sum_sq_eq_frobenius_norm (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2) = ‖A‖ := by
  rw [sum_sq_eq_frobenius_norm_sq, Real.sqrt_sq (norm_nonneg A)]

private lemma frobenius_inner_one_left_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]; simp [Fin.sum_univ_three]

/-! ### Section 3.5: Isotropic Elasticity Tensor and Elastic Predictor -/

/-- Three-dimensional Lamé isotropic elasticity tensor. -/
def isotropicElasticTensor (lam mu : ℝ) : Elasticity.FourthOrderTensor (Fin 3) := fun i j k l ↦
  lam * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
    mu * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k)
theorem isotropicElasticTensor_def (lam mu : ℝ) : isotropicElasticTensor lam mu = fun i j k l ↦
  lam * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
    mu * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) := by rfl
@[simp, grind =] theorem isotropicElasticTensor_apply (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicElasticTensor lam mu i j k l =
      lam * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
        mu * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) := by rfl

/-- Walpole form `isotropicElasticTensor lam mu = isotropicElasticity (lam + 2 * mu / 3) mu`. -/
theorem isotropicElasticTensor_eq_isotropicElasticity (lam mu : ℝ) :
    isotropicElasticTensor lam mu = Elasticity.isotropicElasticity (lam + 2 * mu / 3) mu := by
  funext i j k l; simp only [isotropicElasticTensor_apply, Elasticity.isotropicElasticity_def,
    Elasticity.isotropicTensor_apply, Elasticity.deviatoricProjector_apply,
    Elasticity.symmIdentity_apply, Elasticity.sphericalProjector_apply, Fintype.card_fin,
    Nat.cast_ofNat]; ring

/-- `isotropicElasticTensor` satisfies both minor index symmetries. -/
theorem hasMinorSymm_isotropicElasticTensor (lam mu : ℝ) :
    Elasticity.HasMinorSymm (isotropicElasticTensor lam mu) := by
  rw [isotropicElasticTensor_eq_isotropicElasticity, Elasticity.isotropicElasticity_def]
  exact Elasticity.hasMinorSymm_isotropicTensor _ _
/-- `isotropicElasticTensor` satisfies major index symmetry. -/
theorem hasMajorSymm_isotropicElasticTensor (lam mu : ℝ) :
    Elasticity.HasMajorSymm (isotropicElasticTensor lam mu) := by
  rw [isotropicElasticTensor_eq_isotropicElasticity, Elasticity.isotropicElasticity_def]
  exact Elasticity.hasMajorSymm_isotropicTensor _ _

/-- Hooke's law on symmetric `D`: `C_el : D = lam • D.trace • 1 + (2 * mu) • D`. -/
theorem applyMatrix_isotropicElasticTensor_of_isSymm (lam mu : ℝ)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) :
    Elasticity.applyMatrix (isotropicElasticTensor lam mu) D =
      lam • D.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * mu) • D := by
  rw [isotropicElasticTensor_eq_isotropicElasticity, Elasticity.isotropicElasticity_def,
    Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hD, Elasticity.deviatoric_def]
  ext i j; simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]; ring

/-- Through-thickness diagonal entry `C_el 2 2 2 2 = lam + 2 * mu`. -/
@[grind =] theorem isotropicElasticTensor_two_two (lam mu : ℝ) :
    isotropicElasticTensor lam mu 2 2 2 2 = lam + 2 * mu := by
  simp [isotropicElasticTensor_apply]; ring

/-- Elastic predictor trial Cauchy stress `sigmaOld + dt • (C_el : D)`. -/
def trialCauchyStress (lam mu dt : ℝ) (sigmaOld D : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  sigmaOld + dt • Elasticity.applyMatrix (isotropicElasticTensor lam mu) D
theorem trialCauchyStress_def (lam mu dt : ℝ) (sigmaOld D : Matrix (Fin 3) (Fin 3) ℝ) :
    trialCauchyStress lam mu dt sigmaOld D =
      sigmaOld + dt • Elasticity.applyMatrix (isotropicElasticTensor lam mu) D := by rfl
@[simp, grind =] theorem trialCauchyStress_apply (lam mu dt : ℝ)
    (sigmaOld D : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    trialCauchyStress lam mu dt sigmaOld D i j =
      sigmaOld i j + dt * Elasticity.applyMatrix (isotropicElasticTensor lam mu) D i j := by rfl

/-- The elastic predictor preserves stress symmetry when the prior Cauchy stress is symmetric. -/
theorem isSymm_trialCauchyStress (lam mu dt : ℝ) {sigmaOld : Matrix (Fin 3) (Fin 3) ℝ}
    (hSigma : sigmaOld.IsSymm) (D : Matrix (Fin 3) (Fin 3) ℝ) :
    (trialCauchyStress lam mu dt sigmaOld D).IsSymm :=
  hSigma.add ((Elasticity.isSymm_applyMatrix_of_hasMinorSymm
    (hasMinorSymm_isotropicElasticTensor lam mu) D).smul dt)

/-! ### Deviatoric Stress, Von Mises Equivalent Stress, and Yield Surface -/

/-- Deviatoric stress `S - (1 / 3) * tr S * 1`. -/
noncomputable def trialDevStress (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.deviatoric S
theorem trialDevStress_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trialDevStress S = Elasticity.deviatoric S := by rfl
@[simp, grind =] theorem trialDevStress_apply (S : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    trialDevStress S i j =
      S i j - (1 / 3 : ℝ) * S.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [trialDevStress_def, Elasticity.deviatoric_apply]; norm_num
@[simp, grind =] theorem trace_trialDevStress (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (trialDevStress S).trace = 0 := by rw [trialDevStress_def, Elasticity.trace_deviatoric]
/-- `trialDevStress` preserves matrix symmetry. -/
theorem isSymm_trialDevStress {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    (trialDevStress S).IsSymm := by rw [trialDevStress_def]; exact Elasticity.isSymm_deviatoric hS

/-- Three-dimensional von Mises equivalent stress. -/
noncomputable def vonMisesStress (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (Elasticity.deviatoric S i j) ^ 2)
theorem vonMisesStress_def (S : Matrix (Fin 3) (Fin 3) ℝ) : vonMisesStress S =
  Real.sqrt ((3 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (Elasticity.deviatoric S i j) ^ 2) := by rfl
/-- The von Mises stress is always nonnegative. -/
theorem vonMisesStress_nonneg (S : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ vonMisesStress S :=
  Real.sqrt_nonneg _
/-- Frobenius-norm formula `vonMisesStress S = Real.sqrt (3 / 2) * ‖deviatoric S‖`. -/
theorem vonMisesStress_eq_sqrt_three_halves_mul_norm (S : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress S = Real.sqrt (3 / 2 : ℝ) * ‖Elasticity.deviatoric S‖ := by
  rw [vonMisesStress_def, sum_sq_eq_frobenius_norm_sq,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_sq (norm_nonneg _)]
@[simp, grind =] theorem vonMisesStress_deviatoric (S : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress (Elasticity.deviatoric S) = vonMisesStress S := by
  rw [vonMisesStress_eq_sqrt_three_halves_mul_norm, Elasticity.deviatoric_deviatoric,
    ← vonMisesStress_eq_sqrt_three_halves_mul_norm]
/-- Hydrostatic pressure shifts leave the von Mises stress invariant. -/
theorem vonMisesStress_add_smul_one (S : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ) :
    vonMisesStress (S + p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = vonMisesStress S := by
  rw [vonMisesStress_eq_sqrt_three_halves_mul_norm, Elasticity.deviatoric_add,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero, add_zero,
    ← vonMisesStress_eq_sqrt_three_halves_mul_norm]
/-- Positive homogeneity of degree `1` of the von Mises stress. -/
theorem vonMisesStress_smul (c : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress (c • S) = |c| * vonMisesStress S := by
  rw [vonMisesStress_eq_sqrt_three_halves_mul_norm, Elasticity.deviatoric_smul, norm_smul,
    Real.norm_eq_abs, vonMisesStress_eq_sqrt_three_halves_mul_norm]; ring
/-- The von Mises stress vanishes if and only if the deviatoric stress vanishes. -/
@[simp, grind =] theorem vonMisesStress_eq_zero_iff {S : Matrix (Fin 3) (Fin 3) ℝ} :
    vonMisesStress S = 0 ↔ Elasticity.deviatoric S = 0 := by
  have hc : Real.sqrt (3 / 2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2))
  rw [vonMisesStress_eq_sqrt_three_halves_mul_norm, mul_eq_zero, or_iff_right hc, norm_eq_zero]
private lemma vonMisesStress_pos_iff {S : Matrix (Fin 3) (Fin 3) ℝ} :
    0 < vonMisesStress S ↔ Elasticity.deviatoric S ≠ 0 :=
  ⟨fun h h0 ↦ h.ne' (vonMisesStress_eq_zero_iff.mpr h0), fun h ↦
    lt_of_le_of_ne (vonMisesStress_nonneg S) (Ne.symm (vonMisesStress_eq_zero_iff.not.mpr h))⟩

/-- Isotropic $J_2$ yield function `sigmaVm - sigmaY epsP`. -/
def yieldFunction (sigmaY : ℝ → ℝ) (sigmaVm epsP : ℝ) : ℝ := sigmaVm - sigmaY epsP
theorem yieldFunction_def (sigmaY : ℝ → ℝ) :
    yieldFunction sigmaY = fun sigmaVm epsP ↦ sigmaVm - sigmaY epsP := by rfl
@[simp, grind =] theorem yieldFunction_apply (sigmaY : ℝ → ℝ) (sigmaVm epsP : ℝ) :
    yieldFunction sigmaY sigmaVm epsP = sigmaVm - sigmaY epsP := by rfl

/-! ### Consistency Residual, Newton Iteration, and Unique Plastic Multiplier -/

/-- Return-mapping scalar consistency residual. -/
def consistencyResidual (mu sigmaVm epsPOld : ℝ) (sigmaY : ℝ → ℝ) (dgamma : ℝ) : ℝ :=
  sigmaVm - 3 * mu * dgamma - sigmaY (epsPOld + dgamma)
theorem consistencyResidual_def (mu sigmaVm epsPOld : ℝ) (sigmaY : ℝ → ℝ) :
    consistencyResidual mu sigmaVm epsPOld sigmaY =
      fun dgamma ↦ sigmaVm - 3 * mu * dgamma - sigmaY (epsPOld + dgamma) := by rfl
@[simp, grind =] theorem consistencyResidual_apply (mu sigmaVm epsPOld : ℝ) (sigmaY : ℝ → ℝ)
    (dgamma : ℝ) : consistencyResidual mu sigmaVm epsPOld sigmaY dgamma =
      sigmaVm - 3 * mu * dgamma - sigmaY (epsPOld + dgamma) := by rfl
/-- At `dgamma = 0`, the consistency residual equals the trial yield function. -/
@[grind =] theorem consistencyResidual_zero (mu sigmaVm epsPOld : ℝ) (sigmaY : ℝ → ℝ) :
    consistencyResidual mu sigmaVm epsPOld sigmaY 0 = yieldFunction sigmaY sigmaVm epsPOld := by
  simp
/-- One Newton–Raphson step `dgamma + consistencyResidual ... / (3 * mu + H (epsPOld + dgamma))`. -/
noncomputable def consistencyNewtonStep (mu sigmaVm epsPOld : ℝ) (sigmaY H : ℝ → ℝ)
    (dgamma : ℝ) : ℝ :=
  dgamma + consistencyResidual mu sigmaVm epsPOld sigmaY dgamma / (3 * mu + H (epsPOld + dgamma))
theorem consistencyNewtonStep_def (mu sigmaVm epsPOld : ℝ) (sigmaY H : ℝ → ℝ) :
    consistencyNewtonStep mu sigmaVm epsPOld sigmaY H = fun dgamma ↦
      dgamma + consistencyResidual mu sigmaVm epsPOld sigmaY dgamma /
        (3 * mu + H (epsPOld + dgamma)) := by rfl
@[simp, grind =] theorem consistencyNewtonStep_apply (mu sigmaVm epsPOld : ℝ) (sigmaY H : ℝ → ℝ)
    (dgamma : ℝ) : consistencyNewtonStep mu sigmaVm epsPOld sigmaY H dgamma =
      dgamma + consistencyResidual mu sigmaVm epsPOld sigmaY dgamma /
        (3 * mu + H (epsPOld + dgamma)) := by rfl
/-- Exact derivative `-(3 * mu + H (epsPOld + dgamma))` of `consistencyResidual`. -/
theorem hasDerivAt_consistencyResidual (mu sigmaVm epsPOld : ℝ) {sigmaY H : ℝ → ℝ} {dgamma : ℝ}
    (hH : HasDerivAt sigmaY (H (epsPOld + dgamma)) (epsPOld + dgamma)) :
    HasDerivAt (consistencyResidual mu sigmaVm epsPOld sigmaY)
      (-(3 * mu + H (epsPOld + dgamma))) dgamma := by
  have hlin := (hasDerivAt_const dgamma sigmaVm).fun_sub
    ((hasDerivAt_id' dgamma).const_mul (3 * mu))
  convert hlin.fun_sub (hH.comp dgamma ((hasDerivAt_const dgamma epsPOld).fun_add
    (hasDerivAt_id' dgamma))) using 1
  · rfl
  · ring
/-- `consistencyNewtonStep` equals `dgamma - f(dgamma) / f'(dgamma)` and solves the tangent-line
linearization when `3 * mu + H (epsPOld + dgamma) ≠ 0`. -/
theorem consistencyNewtonStep_eq_sub_div_deriv (mu sigmaVm epsPOld : ℝ) {sigmaY H : ℝ → ℝ}
    {dgamma : ℝ} (hH : HasDerivAt sigmaY (H (epsPOld + dgamma)) (epsPOld + dgamma))
    (hDenom : 3 * mu + H (epsPOld + dgamma) ≠ 0) :
    consistencyNewtonStep mu sigmaVm epsPOld sigmaY H dgamma =
      dgamma - consistencyResidual mu sigmaVm epsPOld sigmaY dgamma /
        deriv (consistencyResidual mu sigmaVm epsPOld sigmaY) dgamma ∧
      consistencyResidual mu sigmaVm epsPOld sigmaY dgamma +
        deriv (consistencyResidual mu sigmaVm epsPOld sigmaY) dgamma *
          (consistencyNewtonStep mu sigmaVm epsPOld sigmaY H dgamma - dgamma) = 0 := by
  rw [(hasDerivAt_consistencyResidual mu sigmaVm epsPOld hH).deriv, consistencyNewtonStep_apply]
  exact ⟨by rw [div_neg, sub_neg_eq_add], by field_simp [hDenom]; ring⟩
private lemma strictAntiOn_consistencyResidual {mu : ℝ} (hmu : 0 < mu) (sigmaVm epsPOld : ℝ)
    {sigmaY : ℝ → ℝ} (hMono : MonotoneOn sigmaY (Set.Ici epsPOld)) :
    StrictAntiOn (consistencyResidual mu sigmaVm epsPOld sigmaY) (Set.Ici 0) :=
  fun x hx y hy hxy ↦ by
    have := hMono (le_add_of_nonneg_right hx) (le_add_of_nonneg_right hy)
      (add_le_add_right hxy.le epsPOld)
    simp only [consistencyResidual_apply]; nlinarith
/-- Existence and uniqueness of $\Delta\gamma > 0$ solving `consistencyResidual = 0` under plastic
yielding for continuous, nonnegative, monotone hardening on `[epsPOld, ∞)`. -/
theorem existsUnique_pos_consistencyResidual_eq_zero {mu sigmaVm epsPOld : ℝ} {sigmaY : ℝ → ℝ}
    (hmu : 0 < mu) (hCont : ContinuousOn sigmaY (Set.Ici epsPOld))
    (hMono : MonotoneOn sigmaY (Set.Ici epsPOld)) (hSY0 : 0 ≤ sigmaY epsPOld)
    (hyield : 0 < yieldFunction sigmaY sigmaVm epsPOld) :
    ∃! dgamma : ℝ, 0 < dgamma ∧ consistencyResidual mu sigmaVm epsPOld sigmaY dgamma = 0 := by
  rw [yieldFunction_apply] at hyield
  let b : ℝ := sigmaVm / (3 * mu)
  have hbPos : 0 < b := div_pos (by linarith) (by positivity)
  have hgCont : ContinuousOn (consistencyResidual mu sigmaVm epsPOld sigmaY) (Set.Icc 0 b) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn).sub
      (hCont.comp (continuous_const.add continuous_id).continuousOn fun _ hx ↦
        le_add_of_nonneg_right hx.1)
  have hgb : consistencyResidual mu sigmaVm epsPOld sigmaY b ≤ 0 := by
    have hmu3 : (3 : ℝ) * mu ≠ 0 := by positivity
    have hSYb := hMono le_rfl (le_add_of_nonneg_right hbPos.le) (le_add_of_nonneg_right hbPos.le)
    have hmul : 3 * mu * b = sigmaVm := by dsimp only [b]; field_simp [hmu3]
    simp only [consistencyResidual_apply, hmul, sub_self, zero_sub, Left.neg_nonpos_iff]; linarith
  obtain ⟨dg, hdgMem, hdgRoot⟩ :=
    intermediate_value_Icc' hbPos.le hgCont ⟨hgb, by simpa using hyield.le⟩
  have hdgPos : 0 < dg := lt_of_le_of_ne hdgMem.1 fun h0 ↦ by
    rw [← h0] at hdgRoot; simp at hdgRoot; linarith
  have hAnti := strictAntiOn_consistencyResidual hmu sigmaVm epsPOld hMono
  refine ⟨dg, ⟨hdgPos, hdgRoot⟩, fun y ⟨hyPos, hyRoot⟩ ↦ ?_⟩
  rcases lt_trichotomy y dg with hlt | rfl | hgt
  · have := hAnti hyPos.le hdgPos.le hlt; linarith
  · rfl
  · have := hAnti hdgPos.le hyPos.le hgt; linarith

/-! ### Linear Hardening and Section 4.3 Concrete Material Hardening Laws -/

/-- Affine isotropic hardening law `sigmaY0 + H0 * epsP`. -/
def linearHardening (sigmaY0 H0 epsP : ℝ) : ℝ := sigmaY0 + H0 * epsP
theorem linearHardening_def (sigmaY0 H0 : ℝ) :
    linearHardening sigmaY0 H0 = fun epsP ↦ sigmaY0 + H0 * epsP := by rfl
@[simp, grind =] theorem linearHardening_apply (sigmaY0 H0 epsP : ℝ) :
    linearHardening sigmaY0 H0 epsP = sigmaY0 + H0 * epsP := by rfl
/-- `linearHardening sigmaY0 H0` has constant derivative `H0` everywhere. -/
theorem hasDerivAt_linearHardening (sigmaY0 H0 epsP : ℝ) :
    HasDerivAt (linearHardening sigmaY0 H0) H0 epsP := by
  convert (hasDerivAt_const epsP sigmaY0).fun_add ((hasDerivAt_id' epsP).const_mul H0) using 1
  · rfl
  · ring

/-- One-step exactness of `consistencyNewtonStep` from `0` for `linearHardening`. -/
theorem consistencyNewtonStep_linearHardening {mu sigmaVm epsPOld sigmaY0 H0 : ℝ}
    (hMod : 0 < 3 * mu + H0) :
    consistencyNewtonStep mu sigmaVm epsPOld (linearHardening sigmaY0 H0) (fun _ ↦ H0) 0 =
      (sigmaVm - linearHardening sigmaY0 H0 epsPOld) / (3 * mu + H0) ∧
      consistencyResidual mu sigmaVm epsPOld (linearHardening sigmaY0 H0)
        (consistencyNewtonStep mu sigmaVm epsPOld
          (linearHardening sigmaY0 H0) (fun _ ↦ H0) 0) = 0 ∧
      (0 < yieldFunction (linearHardening sigmaY0 H0) sigmaVm epsPOld →
        0 < consistencyNewtonStep mu sigmaVm epsPOld
          (linearHardening sigmaY0 H0) (fun _ ↦ H0) 0) := by
  have hStep : consistencyNewtonStep mu sigmaVm epsPOld
      (linearHardening sigmaY0 H0) (fun _ ↦ H0) 0 =
        (sigmaVm - linearHardening sigmaY0 H0 epsPOld) / (3 * mu + H0) := by simp
  refine ⟨hStep, ?_, fun hyield ↦ by rw [hStep]; exact div_pos hyield hMod⟩
  rw [hStep, consistencyResidual_apply, linearHardening_apply, linearHardening_apply]
  field_simp [ne_of_gt hMod]; ring

/-- Notched-cylinder ductile fracture hardening law `345 + 250 * epsP` (MPa). -/
def ductileFractureHardening (epsP : ℝ) : ℝ := linearHardening 345 250 epsP
theorem ductileFractureHardening_def :
    ductileFractureHardening = linearHardening 345 250 := by rfl
@[simp, grind =] theorem ductileFractureHardening_apply (epsP : ℝ) :
    ductileFractureHardening epsP = 345 + 250 * epsP := by rfl
/-- 6061-T6 aluminum mode-III tearing hardening law `320 + 894 * epsP` (MPa). -/
def aluminum6061Hardening (epsP : ℝ) : ℝ := linearHardening 320 894 epsP
theorem aluminum6061Hardening_def : aluminum6061Hardening = linearHardening 320 894 := by rfl
@[simp, grind =] theorem aluminum6061Hardening_apply (epsP : ℝ) :
    aluminum6061Hardening epsP = 320 + 894 * epsP := by rfl
/-- Positivity and one-step consistency Newton exactness for both concrete linear laws. -/
theorem concrete_linear_hardening_properties {mu sigmaVm epsPOld : ℝ} (hmu : 0 < mu) :
    0 < ductileFractureHardening 0 ∧ 0 < aluminum6061Hardening 0 ∧
      consistencyResidual mu sigmaVm epsPOld ductileFractureHardening
        (consistencyNewtonStep mu sigmaVm epsPOld
          ductileFractureHardening (fun _ ↦ 250) 0) = 0 ∧
      consistencyResidual mu sigmaVm epsPOld aluminum6061Hardening
        (consistencyNewtonStep mu sigmaVm epsPOld
          aluminum6061Hardening (fun _ ↦ 894) 0) = 0 :=
  ⟨by norm_num [ductileFractureHardening_apply], by norm_num [aluminum6061Hardening_apply],
    (consistencyNewtonStep_linearHardening (sigmaY0 := 345) (H0 := 250) (by linarith)).2.1,
    (consistencyNewtonStep_linearHardening (sigmaY0 := 320) (H0 := 894) (by linarith)).2.1⟩

/-- Voce–linear saturation hardening law from the necking and cylinder-twist benchmarks. -/
noncomputable def voceLinearHardening (epsP : ℝ) : ℝ :=
  343 + (680 - 343) * (1 - Real.exp (-16.93 * epsP)) + 300 * epsP
theorem voceLinearHardening_def (epsP : ℝ) : voceLinearHardening epsP =
  343 + (680 - 343) * (1 - Real.exp (-16.93 * epsP)) + 300 * epsP := by rfl
/-- Tangent hardening modulus `(680 - 343) * 16.93 * Real.exp (-16.93 * epsP) + 300`. -/
noncomputable def voceLinearHardeningModulus (epsP : ℝ) : ℝ :=
  (680 - 343) * 16.93 * Real.exp (-16.93 * epsP) + 300
theorem voceLinearHardeningModulus_def (epsP : ℝ) : voceLinearHardeningModulus epsP =
  (680 - 343) * 16.93 * Real.exp (-16.93 * epsP) + 300 := by rfl
/-- Initial yield stress `voceLinearHardening 0 = 343` is strictly positive. -/
theorem voceLinearHardening_zero_pos :
    voceLinearHardening 0 = 343 ∧ 0 < voceLinearHardening 0 := by simp [voceLinearHardening_def]
/-- `voceLinearHardening` has strictly positive derivative `voceLinearHardeningModulus epsP`. -/
theorem hasDerivAt_voceLinearHardening (epsP : ℝ) :
    HasDerivAt voceLinearHardening (voceLinearHardeningModulus epsP) epsP ∧
      0 < voceLinearHardeningModulus epsP := by
  refine ⟨?_, by
    rw [voceLinearHardeningModulus_def]; have := Real.exp_pos (-16.93 * epsP); positivity⟩
  have hexp := (Real.hasDerivAt_exp (-16.93 * epsP)).comp epsP
    ((hasDerivAt_id' epsP).const_mul (-16.93))
  have hvoce := ((hasDerivAt_const epsP (1 : ℝ)).fun_sub hexp).const_mul (680 - 343)
  convert ((hasDerivAt_const epsP (343 : ℝ)).fun_add hvoce).fun_add
      ((hasDerivAt_id' epsP).const_mul (300 : ℝ)) using 1
  · rfl
  · rw [voceLinearHardeningModulus_def]; ring
private lemma strictMono_voceLinearHardening : StrictMono voceLinearHardening :=
  have _ : Differentiable ℝ voceLinearHardening :=
    fun x ↦ (hasDerivAt_voceLinearHardening x).1.differentiableAt
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_voceLinearHardening x).1.deriv]; exact (hasDerivAt_voceLinearHardening x).2
/-- `voceLinearHardening` is monotone on `[0, ∞)`. -/
theorem monotoneOn_voceLinearHardening : MonotoneOn voceLinearHardening (Set.Ici 0) :=
  strictMono_voceLinearHardening.monotone.monotoneOn _
/-- Unique positive consistency root $\Delta\gamma > 0$ under yielding for `voceLinearHardening`. -/
theorem existsUnique_pos_consistencyResidual_voceLinearHardening {mu sigmaVm epsPOld : ℝ}
    (hmu : 0 < mu) (heps : 0 ≤ epsPOld)
    (hyield : 0 < yieldFunction voceLinearHardening sigmaVm epsPOld) :
    ∃! dgamma : ℝ, 0 < dgamma ∧
      consistencyResidual mu sigmaVm epsPOld voceLinearHardening dgamma = 0 :=
  have hdiff : Differentiable ℝ voceLinearHardening :=
    fun x ↦ (hasDerivAt_voceLinearHardening x).1.differentiableAt
  existsUnique_pos_consistencyResidual_eq_zero hmu hdiff.continuous.continuousOn
    (strictMono_voceLinearHardening.monotone.monotoneOn _)
    (le_trans voceLinearHardening_zero_pos.2.le (strictMono_voceLinearHardening.monotone heps))
    hyield

/-! ### Radial-Return Stress Update and Exact Yield-Surface Return -/

/-- Radial-return stress update `((1 / 3) * tr sigmaTr) • 1 + (1 - 3 * mu * dgamma / vm) • dev`. -/
noncomputable def radialReturnStress (mu dgamma : ℝ) (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 / 3 : ℝ) * sigmaTr.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (1 - 3 * mu * dgamma / vonMisesStress sigmaTr) • Elasticity.deviatoric sigmaTr
theorem radialReturnStress_def (mu dgamma : ℝ) (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) :
    radialReturnStress mu dgamma sigmaTr =
      ((1 / 3 : ℝ) * sigmaTr.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (1 - 3 * mu * dgamma / vonMisesStress sigmaTr) • Elasticity.deviatoric sigmaTr := by rfl
@[simp, grind =] theorem radialReturnStress_apply (mu dgamma : ℝ)
    (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    radialReturnStress mu dgamma sigmaTr i j =
      (1 / 3 : ℝ) * sigmaTr.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (1 - 3 * mu * dgamma / vonMisesStress sigmaTr) * Elasticity.deviatoric sigmaTr i j := by
  simp [radialReturnStress_def, mul_assoc]
/-- Equivalent plastic strain update `epsPOld + dgamma`. -/
def plasticStrainUpdate (epsPOld dgamma : ℝ) : ℝ := epsPOld + dgamma
theorem plasticStrainUpdate_def :
    plasticStrainUpdate = fun epsPOld dgamma ↦ epsPOld + dgamma := by rfl
@[simp, grind =] theorem plasticStrainUpdate_apply (epsPOld dgamma : ℝ) :
    plasticStrainUpdate epsPOld dgamma = epsPOld + dgamma := by rfl
/-- Two-branch $J_2$ return-mapping update combining elastic predictor and plastic radial return. -/
noncomputable def j2StressUpdate (mu : ℝ) (sigmaY : ℝ → ℝ)
    (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) (epsPOld dgamma : ℝ) : Matrix (Fin 3) (Fin 3) ℝ × ℝ :=
  if yieldFunction sigmaY (vonMisesStress sigmaTr) epsPOld ≤ 0 then (sigmaTr, epsPOld)
  else (radialReturnStress mu dgamma sigmaTr, plasticStrainUpdate epsPOld dgamma)
theorem j2StressUpdate_def (mu : ℝ) (sigmaY : ℝ → ℝ) (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ)
    (epsPOld dgamma : ℝ) : j2StressUpdate mu sigmaY sigmaTr epsPOld dgamma =
      if yieldFunction sigmaY (vonMisesStress sigmaTr) epsPOld ≤ 0 then (sigmaTr, epsPOld)
      else (radialReturnStress mu dgamma sigmaTr, plasticStrainUpdate epsPOld dgamma) := by rfl
/-- Plastic incompressibility: `radialReturnStress` preserves the hydrostatic trace. -/
@[simp, grind =] theorem trace_radialReturnStress (mu dgamma : ℝ)
    (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) :
    (radialReturnStress mu dgamma sigmaTr).trace = sigmaTr.trace := by
  rw [radialReturnStress_def, trace_add, trace_smul, trace_smul, trace_one,
    Elasticity.trace_deviatoric]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero]; ring
/-- `radialReturnStress` preserves symmetry of the stress tensor. -/
theorem isSymm_radialReturnStress (mu dgamma : ℝ) {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : sigmaTr.IsSymm) : (radialReturnStress mu dgamma sigmaTr).IsSymm := by
  rw [radialReturnStress_def]
  exact (isSymm_one.smul _).add ((Elasticity.isSymm_deviatoric hSymm).smul _)

/-- Exact return to the yield surface under `0 < mu`, `0 < dgamma`, `0 ≤ sigmaY`, and
`consistencyResidual = 0`. -/
theorem vonMisesStress_radialReturnStress_eq {mu dgamma epsPOld : ℝ} {sigmaY : ℝ → ℝ}
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ} (hmu : 0 < mu) (hdg : 0 < dgamma)
    (hSY : 0 ≤ sigmaY (epsPOld + dgamma))
    (hCons : consistencyResidual mu (vonMisesStress sigmaTr) epsPOld sigmaY dgamma = 0) :
    0 < vonMisesStress sigmaTr ∧
      vonMisesStress (radialReturnStress mu dgamma sigmaTr) = sigmaY (epsPOld + dgamma) := by
  rw [consistencyResidual_apply] at hCons
  have hVmPos : 0 < vonMisesStress sigmaTr := by nlinarith
  have hVmNe : vonMisesStress sigmaTr ≠ 0 := ne_of_gt hVmPos
  have hScale : (1 - 3 * mu * dgamma / vonMisesStress sigmaTr) * vonMisesStress sigmaTr =
      sigmaY (epsPOld + dgamma) := by field_simp [hVmNe]; linarith
  have hCoeff : 0 ≤ 1 - 3 * mu * dgamma / vonMisesStress sigmaTr := by
    rw [show 1 - 3 * mu * dgamma / vonMisesStress sigmaTr =
      sigmaY (epsPOld + dgamma) / vonMisesStress sigmaTr by field_simp [hVmNe]; linarith]
    exact div_nonneg hSY hVmPos.le
  refine ⟨hVmPos, ?_⟩
  rw [radialReturnStress_def, add_comm, vonMisesStress_add_smul_one, vonMisesStress_smul,
    vonMisesStress_deviatoric, abs_of_nonneg hCoeff, hScale]
/-- Under exact consistency, the updated state satisfies `yieldFunction = 0`. -/
theorem yieldFunction_radialReturnStress_eq_zero {mu dgamma epsPOld : ℝ} {sigmaY : ℝ → ℝ}
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ} (hmu : 0 < mu) (hdg : 0 < dgamma)
    (hSY : 0 ≤ sigmaY (epsPOld + dgamma))
    (hCons : consistencyResidual mu (vonMisesStress sigmaTr) epsPOld sigmaY dgamma = 0) :
    yieldFunction sigmaY (vonMisesStress (radialReturnStress mu dgamma sigmaTr))
      (plasticStrainUpdate epsPOld dgamma) = 0 := by
  rw [yieldFunction_apply, plasticStrainUpdate_apply,
    (vonMisesStress_radialReturnStress_eq hmu hdg hSY hCons).2, sub_self]
/-- `j2StressUpdate` preserves trace, symmetry, and plastic admissibility (`yieldFunction ≤ 0`). -/
theorem j2StressUpdate_admissible {mu dgamma epsPOld : ℝ} {sigmaY : ℝ → ℝ}
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ}
    (hPlastic : 0 < yieldFunction sigmaY (vonMisesStress sigmaTr) epsPOld →
      0 < mu ∧ 0 < dgamma ∧ 0 ≤ sigmaY (epsPOld + dgamma) ∧
        consistencyResidual mu (vonMisesStress sigmaTr) epsPOld sigmaY dgamma = 0) :
    (j2StressUpdate mu sigmaY sigmaTr epsPOld dgamma).1.trace = sigmaTr.trace ∧
      (sigmaTr.IsSymm → (j2StressUpdate mu sigmaY sigmaTr epsPOld dgamma).1.IsSymm) ∧
      yieldFunction sigmaY
        (vonMisesStress (j2StressUpdate mu sigmaY sigmaTr epsPOld dgamma).1)
        (j2StressUpdate mu sigmaY sigmaTr epsPOld dgamma).2 ≤ 0 := by
  rw [j2StressUpdate_def]; split_ifs with hEl
  · exact ⟨rfl, id, hEl⟩
  · obtain ⟨hmu, hdg, hSY, hCons⟩ := hPlastic (lt_of_not_ge hEl)
    exact ⟨trace_radialReturnStress mu dgamma sigmaTr, isSymm_radialReturnStress mu dgamma,
      (yieldFunction_radialReturnStress_eq_zero hmu hdg hSY hCons).le⟩

/-! ### Section 3.6: Deviatoric Flow Direction and Simo–Taylor Consistent Tangent -/

/-- Normalized deviatoric flow direction tensor. -/
noncomputable def deviatoricFlowDir (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt (∑ k : Fin 3, ∑ l : Fin 3, (Elasticity.deviatoric S k l) ^ 2))⁻¹ •
    Elasticity.deviatoric S
theorem deviatoricFlowDir_def (S : Matrix (Fin 3) (Fin 3) ℝ) : deviatoricFlowDir S =
  (Real.sqrt (∑ k : Fin 3, ∑ l : Fin 3, (Elasticity.deviatoric S k l) ^ 2))⁻¹ •
    Elasticity.deviatoric S := by rfl
@[simp, grind =] theorem deviatoricFlowDir_apply (S : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    deviatoricFlowDir S i j =
      (Real.sqrt (∑ k : Fin 3, ∑ l : Fin 3, (Elasticity.deviatoric S k l) ^ 2))⁻¹ *
        Elasticity.deviatoric S i j := by rfl
private lemma deviatoricFlowDir_eq_inv_norm_smul (S : Matrix (Fin 3) (Fin 3) ℝ) :
    deviatoricFlowDir S = ‖Elasticity.deviatoric S‖⁻¹ • Elasticity.deviatoric S := by
  rw [deviatoricFlowDir_def, sqrt_sum_sq_eq_frobenius_norm]
@[simp, grind =] theorem trace_deviatoricFlowDir (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (deviatoricFlowDir S).trace = 0 := by
  rw [deviatoricFlowDir_def, trace_smul, Elasticity.trace_deviatoric, smul_zero]
@[simp, grind =] theorem deviatoric_deviatoricFlowDir (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.deviatoric (deviatoricFlowDir S) = deviatoricFlowDir S :=
  Elasticity.deviatoric_eq_self_iff.mpr (trace_deviatoricFlowDir S)
/-- `deviatoricFlowDir` preserves matrix symmetry. -/
theorem isSymm_deviatoricFlowDir {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    (deviatoricFlowDir S).IsSymm := by
  rw [deviatoricFlowDir_def]; exact (Elasticity.isSymm_deviatoric hS).smul _
/-- Whenever `0 < vonMisesStress S`, `deviatoricFlowDir S` has unit Frobenius norm. -/
theorem norm_deviatoricFlowDir {S : Matrix (Fin 3) (Fin 3) ℝ} (hVm : 0 < vonMisesStress S) :
    ‖deviatoricFlowDir S‖ = 1 := by
  have hPos : 0 < ‖Elasticity.deviatoric S‖ := norm_pos_iff.mpr (vonMisesStress_pos_iff.mp hVm)
  rw [deviatoricFlowDir_eq_inv_norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hPos), inv_mul_cancel₀ (ne_of_gt hPos)]
/-- Sharp Cauchy–Schwarz bound `(deviatoricFlowDir S 2 2) ^ 2 ≤ 2 / 3` on trace-free `Fin 3`. -/
theorem deviatoricFlowDir_two_two_sq_le (S : Matrix (Fin 3) (Fin 3) ℝ) :
    deviatoricFlowDir S 2 2 ^ 2 ≤ (2 / 3 : ℝ) := by
  by_cases hDev : Elasticity.deviatoric S = 0
  · rw [deviatoricFlowDir_eq_inv_norm_smul, hDev, smul_zero, Matrix.zero_apply]; norm_num
  · have hNormSq : ∑ i : Fin 3, ∑ j : Fin 3, (deviatoricFlowDir S i j) ^ 2 = 1 := by
      rw [sum_sq_eq_frobenius_norm_sq, norm_deviatoricFlowDir (vonMisesStress_pos_iff.mpr hDev),
        one_pow]
    have h00 : deviatoricFlowDir S 0 0 = -deviatoricFlowDir S 1 1 - deviatoricFlowDir S 2 2 := by
      have hTr : deviatoricFlowDir S 0 0 + deviatoricFlowDir S 1 1 +
          deviatoricFlowDir S 2 2 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using trace_deviatoricFlowDir S
      linarith
    simp only [Fin.sum_univ_three, h00] at hNormSq
    nlinarith [sq_nonneg (deviatoricFlowDir S 1 1 + (1 / 2 : ℝ) * deviatoricFlowDir S 2 2),
      sq_nonneg (deviatoricFlowDir S 0 1), sq_nonneg (deviatoricFlowDir S 0 2),
      sq_nonneg (deviatoricFlowDir S 1 0), sq_nonneg (deviatoricFlowDir S 1 2),
      sq_nonneg (deviatoricFlowDir S 2 0), sq_nonneg (deviatoricFlowDir S 2 1)]

/-- Consistent-tangent yield ratio `sigmaYVal / sigmaVm`. -/
noncomputable def consistentTangentBeta (sigmaYVal sigmaVm : ℝ) : ℝ := sigmaYVal / sigmaVm
theorem consistentTangentBeta_def :
    consistentTangentBeta = fun sigmaYVal sigmaVm ↦ sigmaYVal / sigmaVm := by rfl
@[simp, grind =] theorem consistentTangentBeta_apply (sigmaYVal sigmaVm : ℝ) :
    consistentTangentBeta sigmaYVal sigmaVm = sigmaYVal / sigmaVm := by rfl
/-- Consistent-tangent softening scalar `1 / (1 + H / (3 * mu)) - (1 - beta)`. -/
noncomputable def consistentTangentGammaBar (mu H beta : ℝ) : ℝ :=
  1 / (1 + H / (3 * mu)) - (1 - beta)
theorem consistentTangentGammaBar_def (mu H : ℝ) :
    consistentTangentGammaBar mu H = fun beta ↦ 1 / (1 + H / (3 * mu)) - (1 - beta) := by rfl
@[simp, grind =] theorem consistentTangentGammaBar_apply (mu H beta : ℝ) :
    consistentTangentGammaBar mu H beta = 1 / (1 + H / (3 * mu)) - (1 - beta) := by rfl
private lemma consistentTangentGammaBar_eq_div {mu H : ℝ} (hmu : mu ≠ 0) (beta : ℝ) :
    consistentTangentGammaBar mu H beta = 3 * mu / (3 * mu + H) - (1 - beta) := by
  rw [consistentTangentGammaBar_apply]
  have h3 : (3 : ℝ) * mu ≠ 0 := mul_ne_zero three_ne_zero hmu
  congr 1; by_cases hMod : 3 * mu + H = 0
  · rw [show H = -(3 * mu) by linarith, neg_div, div_self h3]; norm_num
  · field_simp [h3, hMod]

/-- Simo–Taylor consistent elastoplastic tangent modulus. -/
noncomputable def consistentTangent (lam mu H sigmaYVal : ℝ)
    (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  (lam + 2 * mu / 3) • Elasticity.outerProd (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 +
    (2 * mu * consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr)) •
      Elasticity.deviatoricProjector -
    (2 * mu * consistentTangentGammaBar mu H
        (consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr))) •
      Elasticity.outerProd (deviatoricFlowDir sigmaTr) (deviatoricFlowDir sigmaTr)
theorem consistentTangent_def (lam mu H sigmaYVal : ℝ) (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) :
    consistentTangent lam mu H sigmaYVal sigmaTr =
      (lam + 2 * mu / 3) • Elasticity.outerProd (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 +
        (2 * mu * consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr)) •
          Elasticity.deviatoricProjector -
        (2 * mu * consistentTangentGammaBar mu H
            (consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr))) •
          Elasticity.outerProd (deviatoricFlowDir sigmaTr) (deviatoricFlowDir sigmaTr) := by rfl
@[simp, grind =] theorem consistentTangent_apply (lam mu H sigmaYVal : ℝ)
    (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    consistentTangent lam mu H sigmaYVal sigmaTr i j k l =
      (lam + 2 * mu / 3) *
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
        (2 * mu * consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr)) *
          Elasticity.deviatoricProjector i j k l -
        (2 * mu * consistentTangentGammaBar mu H
            (consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr))) *
          (deviatoricFlowDir sigmaTr i j * deviatoricFlowDir sigmaTr k l) := by
  simp only [consistentTangent_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Elasticity.outerProd_apply, consistentTangentBeta_apply, consistentTangentGammaBar_apply]
/-- `consistentTangent` satisfies minor index symmetry whenever `sigmaTr` is symmetric. -/
theorem hasMinorSymm_consistentTangent (lam mu H sigmaYVal : ℝ)
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : sigmaTr.IsSymm) :
    Elasticity.HasMinorSymm (consistentTangent lam mu H sigmaYVal sigmaTr) := by
  rw [consistentTangent_def]; have hN := isSymm_deviatoricFlowDir hSymm
  exact Elasticity.hasMinorSymm_sub
    (Elasticity.hasMinorSymm_add
      (Elasticity.hasMinorSymm_smul _ (Elasticity.hasMinorSymm_outerProd isSymm_one isSymm_one))
      (Elasticity.hasMinorSymm_smul _ Elasticity.hasMinorSymm_deviatoricProjector))
    (Elasticity.hasMinorSymm_smul _ (Elasticity.hasMinorSymm_outerProd hN hN))
/-- `consistentTangent` satisfies major index symmetry unconditionally. -/
theorem hasMajorSymm_consistentTangent (lam mu H sigmaYVal : ℝ)
    (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.HasMajorSymm (consistentTangent lam mu H sigmaYVal sigmaTr) := by
  rw [consistentTangent_def]
  exact Elasticity.hasMajorSymm_sub
    (Elasticity.hasMajorSymm_add
      (Elasticity.hasMajorSymm_smul _ (Elasticity.hasMajorSymm_outerProd_self 1))
      (Elasticity.hasMajorSymm_smul _ Elasticity.hasMajorSymm_deviatoricProjector))
    (Elasticity.hasMajorSymm_smul _ (Elasticity.hasMajorSymm_outerProd_self _))

private lemma consistentTangent_two_two_eq (lam mu H sigmaYVal : ℝ)
    (sigmaTr : Matrix (Fin 3) (Fin 3) ℝ) :
    consistentTangent lam mu H sigmaYVal sigmaTr 2 2 2 2 =
      lam + 2 * mu / 3 +
        2 * mu * ((2 / 3 : ℝ) * consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr) -
          consistentTangentGammaBar mu H
            (consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr)) *
            deviatoricFlowDir sigmaTr 2 2 ^ 2) := by
  rw [consistentTangent_apply]
  simp [Elasticity.deviatoricProjector_apply, Elasticity.symmIdentity_apply,
    Elasticity.sphericalProjector_apply]; ring

/-- Bulk-modulus lower bound `lam + 2 * mu / 3 ≤ consistentTangent ... 2 2 2 2`. -/
theorem le_consistentTangent_two_two {lam mu H sigmaYVal : ℝ}
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ} (hmu : 0 < mu) (hH : 0 ≤ H) (hSY0 : 0 ≤ sigmaYVal)
    (hVm : 0 < vonMisesStress sigmaTr) :
    lam + 2 * mu / 3 ≤ consistentTangent lam mu H sigmaYVal sigmaTr 2 2 2 2 := by
  let b := consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr)
  have hb : 0 ≤ b := div_nonneg hSY0 hVm.le
  have hFrac : 1 / (1 + H / (3 * mu)) ≤ 1 :=
    div_le_one_of_le₀ (by have := div_nonneg hH (by positivity : (0 : ℝ) ≤ 3 * mu); linarith)
      (by positivity)
  have h1 := mul_le_mul_of_nonneg_right
    (show consistentTangentGammaBar mu H b ≤ b by rw [consistentTangentGammaBar_apply]; linarith)
    (sq_nonneg (deviatoricFlowDir sigmaTr 2 2))
  have h2 := mul_le_mul_of_nonneg_left (deviatoricFlowDir_two_two_sq_le sigmaTr) hb
  have hDiff : 0 ≤ (2 / 3 : ℝ) * b -
      consistentTangentGammaBar mu H b * deviatoricFlowDir sigmaTr 2 2 ^ 2 := by linarith
  rw [consistentTangent_two_two_eq]; dsimp only [b] at hDiff; nlinarith
/-- Strict positivity of `consistentTangent ... 2 2 2 2` under positive bulk/shear moduli. -/
theorem consistentTangent_two_two_pos {lam mu H sigmaYVal : ℝ}
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ} (hBulk : 0 < lam + 2 * mu / 3) (hmu : 0 < mu)
    (hH : 0 ≤ H) (hSY0 : 0 ≤ sigmaYVal) (hVm : 0 < vonMisesStress sigmaTr) :
    0 < consistentTangent lam mu H sigmaYVal sigmaTr 2 2 2 2 :=
  lt_of_lt_of_le hBulk (le_consistentTangent_two_two hmu hH hSY0 hVm)
/-- Two-sided bounds `lam + 2 * mu / 3 ≤ consistentTangent ... 2 2 2 2 ≤ lam + 2 * mu` when
`sigmaYVal ≤ vonMisesStress sigmaTr`. -/
theorem consistentTangent_two_two_le_elastic {lam mu H sigmaYVal : ℝ}
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ} (hBulk : 0 < lam + 2 * mu / 3) (hmu : 0 < mu)
    (hH : 0 ≤ H) (hSY0 : 0 ≤ sigmaYVal) (hSYle : sigmaYVal ≤ vonMisesStress sigmaTr)
    (hVm : 0 < vonMisesStress sigmaTr) :
    0 < consistentTangent lam mu H sigmaYVal sigmaTr 2 2 2 2 ∧
      lam + 2 * mu / 3 ≤ consistentTangent lam mu H sigmaYVal sigmaTr 2 2 2 2 ∧
      consistentTangent lam mu H sigmaYVal sigmaTr 2 2 2 2 ≤ lam + 2 * mu := by
  refine ⟨consistentTangent_two_two_pos hBulk hmu hH hSY0 hVm,
    le_consistentTangent_two_two hmu hH hSY0 hVm, ?_⟩
  let b := consistentTangentBeta sigmaYVal (vonMisesStress sigmaTr)
  have hb : b ≤ 1 := (div_le_one hVm).mpr hSYle
  have hFrac : 0 < 1 / (1 + H / (3 * mu)) :=
    div_pos one_pos (by have := div_nonneg hH (by positivity : (0 : ℝ) ≤ 3 * mu); linarith)
  have h1 := mul_le_mul_of_nonneg_right
    (show -consistentTangentGammaBar mu H b ≤ 1 - b by
      rw [consistentTangentGammaBar_apply]; linarith)
    (sq_nonneg (deviatoricFlowDir sigmaTr 2 2))
  have h2 := mul_le_mul_of_nonneg_left (deviatoricFlowDir_two_two_sq_le sigmaTr)
    (sub_nonneg.mpr hb)
  have hDiff : (2 / 3 : ℝ) * b -
      consistentTangentGammaBar mu H b * deviatoricFlowDir sigmaTr 2 2 ^ 2 ≤ 2 / 3 := by linarith
  rw [consistentTangent_two_two_eq]; dsimp only [b] at hDiff; nlinarith

/-! ### Exact Directional Linearization of the Radial-Return Stress Update -/

private lemma hasDerivAt_vonMisesStress_line (mu : ℝ) {sigmaTr E : Matrix (Fin 3) (Fin 3) ℝ}
    (hVm : 0 < vonMisesStress sigmaTr) :
    HasDerivAt (fun s : ℝ ↦ vonMisesStress (sigmaTr + s • ((2 * mu) • E)))
      (Real.sqrt (3 / 2 : ℝ) * (2 * mu * ⟪deviatoricFlowDir sigmaTr, E⟫_ℝ)) 0 := by
  let A0 := Elasticity.deviatoric sigmaTr; let B := Elasticity.deviatoric E
  have hrPos : 0 < ‖A0‖ := norm_pos_iff.mpr (vonMisesStress_pos_iff.mp hVm)
  have hrNe : ‖A0‖ ≠ 0 := ne_of_gt hrPos
  let q : ℝ → ℝ := fun s ↦ ∑ k : Fin 3, ∑ l : Fin 3, (A0 k l + s * (2 * mu * B k l)) ^ 2
  have hq0 : q 0 = ‖A0‖ ^ 2 := by simpa [q] using sum_sq_eq_frobenius_norm_sq A0
  have hqDeriv : HasDerivAt q (∑ k : Fin 3, ∑ l : Fin 3, 2 * A0 k l * (2 * mu * B k l)) 0 := by
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
    convert ((hasDerivAt_const (0 : ℝ) (A0 k l)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * mu * B k l))).fun_pow 2 using 1; ring
  have hSqrtQ : HasDerivAt (fun s : ℝ ↦ Real.sqrt (q s))
      (1 / (2 * Real.sqrt (q 0)) * ∑ k : Fin 3, ∑ l : Fin 3, 2 * A0 k l * (2 * mu * B k l)) 0 :=
    (Real.hasDerivAt_sqrt (hq0 ▸ pow_ne_zero 2 hrNe)).comp 0 hqDeriv
  have hVmEq : (fun s : ℝ ↦ vonMisesStress (sigmaTr + s • ((2 * mu) • E))) =
      fun s : ℝ ↦ Real.sqrt (3 / 2 : ℝ) * Real.sqrt (q s) := by
    ext s; rw [vonMisesStress_def, Elasticity.deviatoric_add, Elasticity.deviatoric_smul,
      Elasticity.deviatoric_smul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]; rfl
  rw [hVmEq]; convert hSqrtQ.const_mul (Real.sqrt (3 / 2 : ℝ)) using 1
  have hInnerEq : ⟪deviatoricFlowDir sigmaTr, E⟫_ℝ =
      ‖A0‖⁻¹ * ∑ k : Fin 3, ∑ l : Fin 3, A0 k l * B k l := by
    rw [← deviatoric_deviatoricFlowDir sigmaTr, Elasticity.frobenius_inner_deviatoric_left,
      deviatoric_deviatoricFlowDir, deviatoricFlowDir_eq_inv_norm_smul,
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      Matrix.frobenius_real_inner_eq_sum_mul]
  have hSum : (∑ k : Fin 3, ∑ l : Fin 3, 2 * A0 k l * (2 * mu * B k l)) =
      4 * mu * ∑ k : Fin 3, ∑ l : Fin 3, A0 k l * B k l := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hInnerEq, hq0, Real.sqrt_sq hrPos.le, hSum]; field_simp [hrNe]; ring

/-- Exact directional linearization of `radialReturnStress` for `linearHardening` at `s = 0`. -/
theorem hasDerivAt_radialReturnStress_linearHardening {lam mu sigmaY0 H epsPOld : ℝ}
    (sigmaOld D : Matrix (Fin 3) (Fin 3) ℝ) {E : Matrix (Fin 3) (Fin 3) ℝ} (i j : Fin 3)
    (hmu : 0 < mu) (hMod : 0 < 3 * mu + H)
    (hVm : 0 < vonMisesStress (trialCauchyStress lam mu 1 sigmaOld D)) (hE : E.IsSymm) :
    let sigmaTr := trialCauchyStress lam mu 1 sigmaOld D
    let dgamma : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
      fun S ↦ (vonMisesStress S - linearHardening sigmaY0 H epsPOld) / (3 * mu + H)
    HasDerivAt
      (fun s : ℝ ↦ radialReturnStress mu (dgamma (trialCauchyStress lam mu 1 sigmaOld (D + s • E)))
        (trialCauchyStress lam mu 1 sigmaOld (D + s • E)) i j)
      (Elasticity.applyMatrix (consistentTangent lam mu H
        (linearHardening sigmaY0 H (epsPOld + dgamma sigmaTr)) sigmaTr) E i j) 0 := by
  intro sigmaTr dgamma
  have hModNe : 3 * mu + H ≠ 0 := ne_of_gt hMod
  have hModNe' : mu * 3 + H ≠ 0 := by linarith
  have hTrialLine : ∀ s : ℝ, trialCauchyStress lam mu 1 sigmaOld (D + s • E) =
      sigmaTr + (s * lam * E.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • ((2 * mu) • E) := by
    intro s; rw [trialCauchyStress_def, Elasticity.applyMatrix_add_right,
      Elasticity.applyMatrix_smul_right, applyMatrix_isotropicElasticTensor_of_isSymm lam mu hE,
      one_smul]; ext a b; simp only [sigmaTr, trialCauchyStress_apply, one_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  let vm : ℝ → ℝ := fun s ↦ vonMisesStress (trialCauchyStress lam mu 1 sigmaOld (D + s • E))
  let vm' : ℝ := Real.sqrt (3 / 2 : ℝ) * (2 * mu * ⟪deviatoricFlowDir sigmaTr, E⟫_ℝ)
  have hVmDeriv : HasDerivAt vm vm' 0 := by
    rw [show vm = fun s ↦ vonMisesStress (sigmaTr + s • ((2 * mu) • E)) by
      ext s; dsimp only [vm]; rw [hTrialLine s, add_right_comm, vonMisesStress_add_smul_one]]
    exact hasDerivAt_vonMisesStress_line mu hVm
  have hVm0 : vm 0 = vonMisesStress sigmaTr := by simp [vm, sigmaTr, trialCauchyStress_def]
  let dg : ℝ → ℝ := fun s ↦ dgamma (trialCauchyStress lam mu 1 sigmaOld (D + s • E))
  have hDg0 : dg 0 = dgamma sigmaTr := by simp [dg, sigmaTr, trialCauchyStress_def]
  have hDgDeriv : HasDerivAt dg (vm' / (3 * mu + H)) 0 :=
    (hVmDeriv.sub_const (linearHardening sigmaY0 H epsPOld)).div_const (3 * mu + H)
  let c : ℝ → ℝ := fun s ↦ 1 - 3 * mu * dg s / vm s
  have hCDeriv : HasDerivAt c
      (0 - ((3 * mu * (vm' / (3 * mu + H))) * vm 0 - (3 * mu * dg 0) * vm') / vm 0 ^ 2) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      ((hDgDeriv.const_mul (3 * mu)).div hVmDeriv (hVm0 ▸ ne_of_gt hVm))
  have hSphDeriv : HasDerivAt
      (fun s : ℝ ↦ (1 / 3 : ℝ) * (trialCauchyStress lam mu 1 sigmaOld (D + s • E)).trace *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      ((lam + 2 * mu / 3) * E.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) 0 := by
    have hTrD : HasDerivAt (fun s : ℝ ↦ (trialCauchyStress lam mu 1 sigmaOld (D + s • E)).trace)
        (0 + 1 * ((3 * lam + 2 * mu) * E.trace)) 0 := by
      rw [show (fun s : ℝ ↦ (trialCauchyStress lam mu 1 sigmaOld (D + s • E)).trace) =
          fun s : ℝ ↦ sigmaTr.trace + s * ((3 * lam + 2 * mu) * E.trace) by
        ext s; rw [hTrialLine s, trace_add, trace_add, trace_smul, trace_one, trace_smul,
          trace_smul]; simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]; ring]
      exact (hasDerivAt_const (0 : ℝ) sigmaTr.trace).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const ((3 * lam + 2 * mu) * E.trace))
    convert (hTrD.const_mul (1 / 3 : ℝ)).mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) using 1
    ring
  have hDevEq : ∀ s : ℝ,
      Elasticity.deviatoric (trialCauchyStress lam mu 1 sigmaOld (D + s • E)) i j =
        Elasticity.deviatoric sigmaTr i j + s * (2 * mu * Elasticity.deviatoric E i j) := by
    intro s; rw [hTrialLine s, Elasticity.deviatoric_add, Elasticity.deviatoric_add,
      Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero, add_zero,
      Elasticity.deviatoric_smul, Elasticity.deviatoric_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hDevDeriv : HasDerivAt
      (fun s : ℝ ↦ Elasticity.deviatoric (trialCauchyStress lam mu 1 sigmaOld (D + s • E)) i j)
      (2 * mu * Elasticity.deviatoric E i j) 0 := by
    rw [funext hDevEq]
    convert (hasDerivAt_const (0 : ℝ) (Elasticity.deviatoric sigmaTr i j)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * mu * Elasticity.deviatoric E i j)) using 1; ring
  rw [show (fun s : ℝ ↦
      radialReturnStress mu (dgamma (trialCauchyStress lam mu 1 sigmaOld (D + s • E)))
        (trialCauchyStress lam mu 1 sigmaOld (D + s • E)) i j) =
      fun s : ℝ ↦ (1 / 3 : ℝ) * (trialCauchyStress lam mu 1 sigmaOld (D + s • E)).trace *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        c s * Elasticity.deviatoric (trialCauchyStress lam mu 1 sigmaOld (D + s • E)) i j from rfl]
  convert hSphDeriv.fun_add (hCDeriv.fun_mul hDevDeriv) using 1
  rw [consistentTangent_def, Elasticity.applyMatrix_sub_left, Elasticity.applyMatrix_add_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_smul_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_outerProd,
    frobenius_inner_one_left_fin3, Elasticity.applyMatrix_deviatoricProjector_of_isSymm hE,
    Elasticity.applyMatrix_outerProd, smul_smul, smul_smul,
    consistentTangentGammaBar_eq_div (ne_of_gt hmu)]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    consistentTangentBeta_apply, hVm0, hDg0, c]
  have hrNe : ‖Elasticity.deviatoric sigmaTr‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (vonMisesStress_pos_iff.mp hVm)
  have hA0Norm : Elasticity.deviatoric sigmaTr i j =
      ‖Elasticity.deviatoric sigmaTr‖ * deviatoricFlowDir sigmaTr i j := by
    rw [deviatoricFlowDir_eq_inv_norm_smul, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hrNe, one_mul]
  have hSqrtNe : Real.sqrt (3 / 2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2))
  dsimp only [dgamma, vm']
  rw [hDevEq 0, zero_mul, add_zero, vonMisesStress_eq_sqrt_three_halves_mul_norm sigmaTr, hA0Norm,
    linearHardening_apply, linearHardening_apply]
  field_simp [hModNe, hModNe', hSqrtNe, hrNe]; ring

/-! ### Algorithm 2: Enforcing Zero Through-Thickness Stress -/

/-- Single Newton update of `D` in Algorithm 2, adjusting only `(2, 2)`. -/
noncomputable def planeStressNewtonStep (dt : ℝ) (D sigma : Matrix (Fin 3) (Fin 3) ℝ)
    (CAlg : Elasticity.FourthOrderTensor (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then D 2 2 - sigma 2 2 / (dt * CAlg 2 2 2 2) else D i j
theorem planeStressNewtonStep_def (dt : ℝ) (D sigma : Matrix (Fin 3) (Fin 3) ℝ)
    (CAlg : Elasticity.FourthOrderTensor (Fin 3)) :
    planeStressNewtonStep dt D sigma CAlg = Matrix.of fun i j ↦
      if i = 2 ∧ j = 2 then D 2 2 - sigma 2 2 / (dt * CAlg 2 2 2 2) else D i j := by rfl
@[simp, grind =] theorem planeStressNewtonStep_two_two (dt : ℝ)
    (D sigma : Matrix (Fin 3) (Fin 3) ℝ) (CAlg : Elasticity.FourthOrderTensor (Fin 3)) :
    planeStressNewtonStep dt D sigma CAlg 2 2 = D 2 2 - sigma 2 2 / (dt * CAlg 2 2 2 2) := by
  simp [planeStressNewtonStep_def]
theorem planeStressNewtonStep_apply_of_ne (dt : ℝ) (D sigma : Matrix (Fin 3) (Fin 3) ℝ)
    (CAlg : Elasticity.FourthOrderTensor (Fin 3)) {i j : Fin 3} (h : ¬ (i = 2 ∧ j = 2)) :
    planeStressNewtonStep dt D sigma CAlg i j = D i j := by simp [planeStressNewtonStep_def, h]
/-- `planeStressNewtonStep` preserves symmetry of `D`. -/
theorem isSymm_planeStressNewtonStep (dt : ℝ) {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm)
    (sigma : Matrix (Fin 3) (Fin 3) ℝ) (CAlg : Elasticity.FourthOrderTensor (Fin 3)) :
    (planeStressNewtonStep dt D sigma CAlg).IsSymm := by
  ext i j; simp only [transpose_apply, planeStressNewtonStep_def, Matrix.of_apply]
  by_cases hij : j = 2 ∧ i = 2
  · rcases hij with ⟨rfl, rfl⟩; simp
  · simp [hij, show ¬ (i = 2 ∧ j = 2) from fun h ↦ hij ⟨h.2, h.1⟩, hD.apply i j]
/-- Nonvanishing of Algorithm 2's Newton denominator `dt * CAlg 2 2 2 2` for `dt ≠ 0`. -/
theorem planeStress_denom_ne_zero {dt lam mu H sigmaYVal : ℝ}
    {sigmaTr : Matrix (Fin 3) (Fin 3) ℝ} (hdt : dt ≠ 0) (hBulk : 0 < lam + 2 * mu / 3)
    (hmu : 0 < mu) (hH : 0 ≤ H) (hSY0 : 0 ≤ sigmaYVal) (hVm : 0 < vonMisesStress sigmaTr) :
    dt * consistentTangent lam mu H sigmaYVal sigmaTr 2 2 2 2 ≠ 0 :=
  mul_ne_zero hdt (ne_of_gt (consistentTangent_two_two_pos hBulk hmu hH hSY0 hVm))
/-- Exact one-step convergence of Algorithm 2 in linear elasticity. -/
theorem trialCauchyStress_planeStressNewtonStep_two_two_eq_zero {lam mu dt : ℝ}
    (sigmaOld D : Matrix (Fin 3) (Fin 3) ℝ) (hdt : dt ≠ 0) (hMod : lam + 2 * mu ≠ 0) :
    let sigma0 := trialCauchyStress lam mu dt sigmaOld D
    let D' := planeStressNewtonStep dt D sigma0 (isotropicElasticTensor lam mu)
    trialCauchyStress lam mu dt sigmaOld D' 2 2 = 0 := by
  intro sigma0 D'
  have hDiff : D' - D = (-sigma0 2 2 / (dt * (lam + 2 * mu))) •
      Matrix.of (fun i j : Fin 3 ↦ if i = 2 ∧ j = 2 then (1 : ℝ) else 0) := by
    ext i j; simp only [D', planeStressNewtonStep_def, isotropicElasticTensor_two_two,
      Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = 2 ∧ j = 2; · rcases h with ⟨rfl, rfl⟩; simp [sub_eq_add_neg, neg_div]
    · simp [h]
  have hApplyE22 : Elasticity.applyMatrix (isotropicElasticTensor lam mu)
      (Matrix.of fun i j : Fin 3 ↦ if i = 2 ∧ j = 2 then (1 : ℝ) else 0) 2 2 = lam + 2 * mu := by
    simp [Elasticity.applyMatrix_apply, isotropicElasticTensor_apply, Fin.sum_univ_three]; ring
  rw [(add_sub_cancel D D').symm, trialCauchyStress_def, Elasticity.applyMatrix_add_right, hDiff,
    Elasticity.applyMatrix_smul_right]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hApplyE22]
  rw [show sigma0 2 2 =
    sigmaOld 2 2 + dt * Elasticity.applyMatrix (isotropicElasticTensor lam mu) D 2 2 from rfl]
  field_simp [mul_ne_zero hdt hMod]; ring

/-! ### Jacobian and Shell Thickness Midpoint Time-Integration Updates -/

/-- Rational $(1, 1)$ Padé midpoint factor `(1 + dt / 2 * rate) / (1 - dt / 2 * rate)`. -/
noncomputable def midpointFactor (dt rate : ℝ) : ℝ := (1 + dt / 2 * rate) / (1 - dt / 2 * rate)
theorem midpointFactor_def :
    midpointFactor = fun dt rate ↦ (1 + dt / 2 * rate) / (1 - dt / 2 * rate) := by rfl
@[simp, grind =] theorem midpointFactor_apply (dt rate : ℝ) :
    midpointFactor dt rate = (1 + dt / 2 * rate) / (1 - dt / 2 * rate) := by rfl
/-- Vanishing rate preserves unity: `midpointFactor dt 0 = 1`. -/
@[grind =] theorem midpointFactor_zero_right (dt : ℝ) : midpointFactor dt 0 = 1 := by simp
/-- Bond-level Jacobian midpoint update `midpointFactor dt DHat.trace * JOld`. -/
noncomputable def jacobianMidpointUpdate (dt : ℝ) (DHat : Matrix (Fin 3) (Fin 3) ℝ)
    (JOld : ℝ) : ℝ := midpointFactor dt DHat.trace * JOld
theorem jacobianMidpointUpdate_def (dt : ℝ) (DHat : Matrix (Fin 3) (Fin 3) ℝ) :
    jacobianMidpointUpdate dt DHat = fun JOld ↦ midpointFactor dt DHat.trace * JOld := by rfl
@[simp, grind =] theorem jacobianMidpointUpdate_apply (dt : ℝ) (DHat : Matrix (Fin 3) (Fin 3) ℝ)
    (JOld : ℝ) :
    jacobianMidpointUpdate dt DHat JOld = midpointFactor dt DHat.trace * JOld := by rfl
/-- Node-level shell thickness midpoint update `midpointFactor dt (DHat 2 2) * hOld`. -/
noncomputable def thicknessMidpointUpdate (dt : ℝ) (DHat : Matrix (Fin 3) (Fin 3) ℝ)
    (hOld : ℝ) : ℝ := midpointFactor dt (DHat 2 2) * hOld
theorem thicknessMidpointUpdate_def (dt : ℝ) (DHat : Matrix (Fin 3) (Fin 3) ℝ) :
    thicknessMidpointUpdate dt DHat = fun hOld ↦ midpointFactor dt (DHat 2 2) * hOld := by rfl
@[simp, grind =] theorem thicknessMidpointUpdate_apply (dt : ℝ) (DHat : Matrix (Fin 3) (Fin 3) ℝ)
    (hOld : ℝ) :
    thicknessMidpointUpdate dt DHat hOld = midpointFactor dt (DHat 2 2) * hOld := by rfl

/-- Equivalence between `midpointFactor` and `(yNew - yOld) / dt = (yNew + yOld) / 2 * rate`. -/
theorem midpoint_rate_eq_iff {dt rate yOld yNew : ℝ} (hdt : dt ≠ 0)
    (hDen : 1 - dt / 2 * rate ≠ 0) :
    (yNew - yOld) / dt = (yNew + yOld) / 2 * rate ↔ yNew = midpointFactor dt rate * yOld := by
  rw [midpointFactor_apply, div_eq_iff hdt]
  refine ⟨fun h ↦ by rw [div_mul_eq_mul_div, eq_div_iff hDen]; linarith, fun h ↦ ?_⟩
  have hlin : yNew * (1 - dt / 2 * rate) = (1 + dt / 2 * rate) * yOld := by
    rw [h, div_mul_eq_mul_div, div_mul_cancel₀ _ hDen]
  linarith
/-- Strict positivity of `midpointFactor dt rate` under `|dt / 2 * rate| < 1`. -/
theorem midpointFactor_pos {dt rate : ℝ} (hCfl : |dt / 2 * rate| < 1) :
    0 < midpointFactor dt rate := by
  obtain ⟨hLow, hHigh⟩ := abs_lt.mp hCfl
  rw [midpointFactor_apply]; exact div_pos (by linarith) (by linarith)
/-- `jacobianMidpointUpdate` preserves `0 < J` under `|dt / 2 * DHat.trace| < 1`. -/
theorem jacobianMidpointUpdate_pos {dt : ℝ} {DHat : Matrix (Fin 3) (Fin 3) ℝ} {JOld : ℝ}
    (hCfl : |dt / 2 * DHat.trace| < 1) (hJ : 0 < JOld) :
    0 < jacobianMidpointUpdate dt DHat JOld := mul_pos (midpointFactor_pos hCfl) hJ
/-- `thicknessMidpointUpdate` preserves `0 < h` under `|dt / 2 * DHat 2 2| < 1`. -/
theorem thicknessMidpointUpdate_pos {dt : ℝ} {DHat : Matrix (Fin 3) (Fin 3) ℝ} {hOld : ℝ}
    (hCfl : |dt / 2 * DHat 2 2| < 1) (hh : 0 < hOld) :
    0 < thicknessMidpointUpdate dt DHat hOld := mul_pos (midpointFactor_pos hCfl) hh
/-- Conservation of `J` when `DHat.trace = 0` and of `h` when `DHat 2 2 = 0`. -/
theorem midpointUpdates_conserve_of_zero_rate (dt : ℝ) (DHat : Matrix (Fin 3) (Fin 3) ℝ)
    (JOld hOld : ℝ) :
    (DHat.trace = 0 → jacobianMidpointUpdate dt DHat JOld = JOld) ∧
      (DHat 2 2 = 0 → thicknessMidpointUpdate dt DHat hOld = hOld) :=
  ⟨fun hTr ↦ by simp [hTr], fun h33 ↦ by simp [h33]⟩

/-- Quantitative Padé $(1, 1)$ consistency: `|midpointFactor 1 x - Real.exp x| ≤ (7 / 6) * |x| ^ 3`
on `|x| ≤ 1`. -/
theorem abs_midpointFactor_one_sub_exp_le {x : ℝ} (hx : |x| ≤ 1) :
    |midpointFactor 1 x - Real.exp x| ≤ (7 / 6 : ℝ) * |x| ^ 3 := by
  obtain ⟨hxLow, hxHigh⟩ := abs_le.mp hx
  have hDenPos : 0 < 1 - 1 / 2 * x := by linarith
  have hExpBound := Real.exp_bound hx (n := 3) (by decide)
  rw [show (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hExpBound
  have hRemBound : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ (2 / 9 : ℝ) * |x| ^ 3 :=
    hExpBound.trans_eq (by norm_num [Nat.factorial]; ring)
  let R := Real.exp x - (1 + x + x ^ 2 / 2)
  have hNumBound : |(1 + 1 / 2 * x) - (1 - 1 / 2 * x) * Real.exp x| ≤ (7 / 12 : ℝ) * |x| ^ 3 := by
    rw [show (1 + 1 / 2 * x) - (1 - 1 / 2 * x) * Real.exp x = x ^ 3 / 4 - (1 - 1 / 2 * x) * R by
      dsimp only [R]; ring]
    have h1 := abs_sub (x ^ 3 / 4) ((1 - 1 / 2 * x) * R)
    have h2 : |x ^ 3 / 4| = |x| ^ 3 / 4 := by rw [abs_div, abs_pow x 3]; norm_num
    have h3 : |(1 - 1 / 2 * x) * R| ≤ (3 / 2 : ℝ) * ((2 / 9 : ℝ) * |x| ^ 3) := by
      rw [abs_mul, abs_of_pos hDenPos]
      exact mul_le_mul (by linarith) hRemBound (abs_nonneg R) (by norm_num)
    linarith
  rw [midpointFactor_apply, div_sub' (ne_of_gt hDenPos), abs_div, abs_of_pos hDenPos,
    div_le_iff₀ hDenPos]
  have hNonneg : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  nlinarith
/-- Existential third-order consistency form for `midpointFactor`. -/
theorem exists_pos_abs_midpointFactor_sub_exp_le :
    ∃ C > 0, ∀ x : ℝ, |x| ≤ 1 → |midpointFactor 1 x - Real.exp x| ≤ C * |x| ^ 3 :=
  ⟨7 / 6, by norm_num, fun _ hx ↦ abs_midpointFactor_one_sub_exp_le hx⟩

end Papers.arxiv_2107_13062
