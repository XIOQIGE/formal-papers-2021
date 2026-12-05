module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Menon, Xiaoyu Song, "A stabilized
   computational nonlocal poromechanics model for dynamic analysis of saturated porous media",
   arXiv:2103.12259v1, https://arxiv.org/abs/2103.12259. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Continuum Nonlocal Kinematics, Shape Tensor, and Correspondence Operators

Formalizes under standard Lean axioms Section 2.1 of Shashank Menon and Xiaoyu Song, *A
stabilized computational nonlocal poromechanics model for dynamic analysis of saturated porous
media* (`arXiv:2103.12259v1`): mixture density, peridynamic bond kinematics, general two-phase
momentum and mass balance laws, shape tensor $\boldsymbol{K}$ (symmetry, positive definiteness,
3D closed form), nonlocal deformation and pressure gradients, nonlocal Darcy flux, and multiphase
correspondence force and flow states (including exactness of correspondence velocity divergence).

## Main declarations

- **Mixture density & bond kinematics**: `mixtureDensity`, `mixtureDensity_pos`,
  `mixtureDensity_mem_Icc`, `hasDerivAt_mixtureDensity`, `bondVec`, `bondVec_swap`, `relDispl`,
  `deformedPos`, `deformationState`, `deformationState_eq_add_relDispl`,
  `deformationState_neg_bond`, `fluidPotentialState`, `fluidPotentialState_neg_bond`,
  `nonlocalInternalForceDensity`, `SatisfiesMomentumBalanceGeneral`, `SatisfiesMassBalanceGeneral`.
- **Shape tensor, nonlocal gradients & correspondence operators**: `outerVec`, `influenceMoment`,
  `influenceMoment_pos`, `influenceMoment_const_fin_three`, `shapeTensor`, `isSymm_shapeTensor`,
  `isSymm_inv_shapeTensor`, `quadraticForm_shapeTensor`, `posSemidef_shapeTensor`,
  `posDef_shapeTensor`, `isUnit_det_shapeTensor`, `shapeTensor_const_fin_three`,
  `nonlocalDefGrad`, `nonlocalDefGrad_linear`, `nonlocalPressGrad`, `nonlocalPressGrad_eq_vecMul`,
  `nonlocalPressGrad_linear`, `nonlocalDarcyFlux`, `nonlocalDarcyFlux_linear`,
  `totalCauchyStress`, `correspondenceEffectiveForceState`, `correspondenceTotalForceState`,
  `SatisfiesMomentumBalanceCorrespondence`, `correspondenceVolRateState`, `correspondenceVelDiv`,
  `correspondenceVelDiv_linear_eq_trace`, `correspondenceFluidFlowState`,
  `SatisfiesMassBalanceCorrespondence`.

## Source correspondence

- Section 2.1, `\label{mixture_density}`–`\label{mass_balance_general}` (lines 72–119):
  `mixtureDensity`, `bondVec`, `relDispl`, `deformedPos`, `deformationState`,
  `fluidPotentialState`, `nonlocalInternalForceDensity`, `SatisfiesMomentumBalanceGeneral`,
  `SatisfiesMassBalanceGeneral`.
- Section 2.1, `\label{momentum_balance_correspondence}`–`\label{nonlocal_pressure_gradient}`
  (lines 121–150): `shapeTensor`, `nonlocalDefGrad`, `nonlocalPressGrad`, `nonlocalDarcyFlux`,
  `SatisfiesMomentumBalanceCorrespondence`, `correspondenceVolRateState`, `correspondenceVelDiv`,
  `correspondenceFluidFlowState`, `SatisfiesMassBalanceCorrespondence`.

## Formalization Notes

None in Section 2.1 (see `Papers.arxiv-2103.12259.NonlocalKinematics` for Section 2.2 notes).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

/-- Scoped `ContinuousENorm` for finite real matrices under `Matrix.Norms.Elementwise`, aligned
with the product topology for Bochner integration. -/
@[instance_reducible]
def matrixContinuousENorm {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n ℝ)
    instTopologicalSpaceMatrix
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n ℝ)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

attribute [scoped instance] matrixContinuousENorm

/-! ### Section 2.1: Mixture Density and Bond Kinematics -/

/-- Effective mass density $\rho = \rho_s (1 - \phi) + \rho_w \phi$ of a saturated porous mixture.
-/
def mixtureDensity (ρs ρw φ : ℝ) : ℝ := ρs * (1 - φ) + ρw * φ

/-- Unfolding identity for `mixtureDensity`. -/
theorem mixtureDensity_def (ρs ρw φ : ℝ) : mixtureDensity ρs ρw φ = ρs * (1 - φ) + ρw * φ := rfl

/-- At zero porosity ($\phi = 0$), `mixtureDensity` equals the solid density $\rho_s$. -/
@[simp, grind =]
theorem mixtureDensity_zero (ρs ρw : ℝ) : mixtureDensity ρs ρw 0 = ρs := by simp [mixtureDensity]

/-- At unit porosity ($\phi = 1$), `mixtureDensity` equals the fluid density $\rho_w$. -/
@[simp, grind =]
theorem mixtureDensity_one (ρs ρw : ℝ) : mixtureDensity ρs ρw 1 = ρw := by simp [mixtureDensity]

/-- Equal phase densities give constant `mixtureDensity`. -/
@[simp, grind =]
theorem mixtureDensity_same (ρ φ : ℝ) : mixtureDensity ρ ρ φ = ρ := by unfold mixtureDensity; ring

/-- Strict positivity of `mixtureDensity` for $\rho_s, \rho_w > 0$ and $\phi \in [0, 1]$. -/
theorem mixtureDensity_pos {ρs ρw φ : ℝ} (hρs : 0 < ρs) (hρw : 0 < ρw) (hφ : φ ∈ Icc (0 : ℝ) 1) :
    0 < mixtureDensity ρs ρw φ := by
  unfold mixtureDensity
  by_cases h0 : φ = 0
  · subst h0; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hρs.le (sub_nonneg.mpr hφ.2))
      (mul_pos hρw (lt_of_le_of_ne hφ.1 (Ne.symm h0)))

/-- Convex-combination bounds $\min(\rho_s, \rho_w) \le \rho \le \max(\rho_s, \rho_w)$ for
$\phi \in [0, 1]$. -/
theorem mixtureDensity_mem_Icc {ρs ρw φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) :
    mixtureDensity ρs ρw φ ∈ Icc (min ρs ρw) (max ρs ρw) := by
  unfold mixtureDensity
  rcases le_total ρs ρw with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨by nlinarith [hφ.1, hφ.2], by nlinarith [hφ.1, hφ.2]⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨by nlinarith [hφ.1, hφ.2], by nlinarith [hφ.1, hφ.2]⟩

/-- Derivative $\mathrm{d}\rho / \mathrm{d}\phi = \rho_w - \rho_s$ of `mixtureDensity`. -/
theorem hasDerivAt_mixtureDensity (ρs ρw φ : ℝ) :
    HasDerivAt (mixtureDensity ρs ρw) (ρw - ρs) φ := by
  have h : mixtureDensity ρs ρw = fun t : ℝ ↦ ρs + (ρw - ρs) * t := by
    ext t; unfold mixtureDensity; ring
  rw [h]; simpa using ((hasDerivAt_id φ).const_mul (ρw - ρs)).const_add ρs

/-- Reference bond vector $\boldsymbol{\xi} = \boldsymbol{x}' - \boldsymbol{x}$ in $\mathbb{R}^d$.
-/
def bondVec {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x' - x

/-- Unfolding identity for `bondVec`. -/
theorem bondVec_def {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) : bondVec x x' = x' - x := rfl

/-- Zero self-bond at a material point. -/
@[simp, grind =]
theorem bondVec_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : bondVec x x = 0 := sub_self x

/-- Antisymmetry $\boldsymbol{\xi}' = -\boldsymbol{\xi}$ of `bondVec` under endpoint swap. -/
theorem bondVec_swap {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) : bondVec x' x = -bondVec x x' :=
  (neg_sub x' x).symm

/-- Adding `bondVec x x'` to $\boldsymbol{x}$ recovers $\boldsymbol{x}'$. -/
@[simp, grind =]
theorem add_bondVec {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) : x + bondVec x x' = x' :=
  add_sub_cancel x x'

/-- Bond from $\boldsymbol{x}$ to $\boldsymbol{x} + \boldsymbol{\xi}$ equals $\boldsymbol{\xi}$. -/
@[simp, grind =]
theorem bondVec_add_right {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) : bondVec x (x + ξ) = ξ :=
  add_sub_cancel_left x ξ

/-- Relative displacement vector $\boldsymbol{\eta} = \boldsymbol{u}(\boldsymbol{x}') -
\boldsymbol{u}(\boldsymbol{x})$. -/
def relDispl {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := u x' - u x

/-- Unfolding identity for `relDispl`. -/
theorem relDispl_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) : relDispl u x x' = u x' - u x := rfl

/-- Zero relative displacement at a single point. -/
@[simp, grind =]
theorem relDispl_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : relDispl u x x = 0 := sub_self (u x)

/-- Antisymmetry of `relDispl` under endpoint swap. -/
theorem relDispl_swap {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) : relDispl u x' x = -relDispl u x x' :=
  (neg_sub (u x') (u x)).symm

/-- Deformed position vector $\boldsymbol{y}(\boldsymbol{x}) = \boldsymbol{x} +
\boldsymbol{u}(\boldsymbol{x})$. -/
def deformedPos {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x + u x

/-- Unfolding identity for `deformedPos`. -/
theorem deformedPos_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : deformedPos u x = x + u x := rfl

/-- Zero displacement leaves `deformedPos` equal to $\boldsymbol{x}$. -/
@[simp, grind =]
theorem deformedPos_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    deformedPos (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) x = x := add_zero x

/-- Peridynamic deformation vector state $\underline{\boldsymbol{Y}}[\boldsymbol{x}]\langle
\boldsymbol{\xi}\rangle = \boldsymbol{y}(\boldsymbol{x} + \boldsymbol{\xi}) -
\boldsymbol{y}(\boldsymbol{x})$. -/
def deformationState {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  deformedPos u (x + ξ) - deformedPos u x

/-- Unfolding identity for `deformationState`. -/
theorem deformationState_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    deformationState u x ξ = deformedPos u (x + ξ) - deformedPos u x := rfl

/-- `deformationState` vanishes on the zero bond. -/
@[simp, grind =]
theorem deformationState_zero_bond {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    deformationState u x 0 = 0 := by simp [deformationState]

/-- Decomposition $\underline{\boldsymbol{Y}}[\boldsymbol{x}]\langle\boldsymbol{\xi}\rangle =
\boldsymbol{\xi} + \boldsymbol{\eta}$ into reference bond plus relative displacement. -/
theorem deformationState_eq_add_relDispl {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x ξ : EuclideanSpace ℝ (Fin d)) :
    deformationState u x ξ = ξ + relDispl u x (x + ξ) := by
  simp only [deformationState, deformedPos, relDispl]; abel

/-- Antisymmetry $\underline{\boldsymbol{Y}}[\boldsymbol{x} + \boldsymbol{\xi}]\langle
-\boldsymbol{\xi}\rangle = -\underline{\boldsymbol{Y}}[\boldsymbol{x}]\langle\boldsymbol{\xi}
\rangle$ across a bond. -/
theorem deformationState_neg_bond {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x ξ : EuclideanSpace ℝ (Fin d)) :
    deformationState u (x + ξ) (-ξ) = -deformationState u x ξ := by
  simp only [deformationState, add_neg_cancel_right, neg_sub]

/-- Peridynamic fluid potential scalar state $\underline{\Phi}[\boldsymbol{x}]\langle
\boldsymbol{\xi}\rangle = p_w(\boldsymbol{x} + \boldsymbol{\xi}) - p_w(\boldsymbol{x})$. -/
def fluidPotentialState {d : ℕ} (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℝ := pw (x + ξ) - pw x

/-- Unfolding identity for `fluidPotentialState`. -/
theorem fluidPotentialState_def {d : ℕ} (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : fluidPotentialState pw x ξ = pw (x + ξ) - pw x := rfl

/-- `fluidPotentialState` vanishes on the zero bond. -/
@[simp, grind =]
theorem fluidPotentialState_zero_bond {d : ℕ} (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : fluidPotentialState pw x 0 = 0 := by simp [fluidPotentialState]

/-- Antisymmetry $\underline{\Phi}[\boldsymbol{x} + \boldsymbol{\xi}]\langle-\boldsymbol{\xi}
\rangle = -\underline{\Phi}[\boldsymbol{x}]\langle\boldsymbol{\xi}\rangle$ across a bond. -/
theorem fluidPotentialState_neg_bond {d : ℕ} (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    fluidPotentialState pw (x + ξ) (-ξ) = -fluidPotentialState pw x ξ := by
  simp only [fluidPotentialState, add_neg_cancel_right, neg_sub]

/-- Translation invariance of spherical horizon integrals from $B(\boldsymbol{x}, \delta)$ to
$B(\boldsymbol{0}, \delta)$. -/
theorem setIntegral_ball_eq_setIntegral_ball_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x' in ball x δ, f x' = ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f (x + ξ) := by
  have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x
  have hpre : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ x + ξ) ⁻¹' ball x δ =
      ball (0 : EuclideanSpace ℝ (Fin d)) δ := by ext ξ; simp [mem_ball, dist_eq_norm]
  rw [← hmp.setIntegral_preimage_emb (Homeomorph.addLeft x).measurableEmbedding f (ball x δ), hpre]

/-- Nonlocal internal force density $\int_{B(\boldsymbol{0}, \delta)} \{(\overline{\underline{
\boldsymbol{T}}}[\boldsymbol{x}]\langle\boldsymbol{\xi}\rangle - \underline{\boldsymbol{T}}_w[
\boldsymbol{x}]\langle\boldsymbol{\xi}\rangle) - (\overline{\underline{\boldsymbol{T}}}[
\boldsymbol{x} + \boldsymbol{\xi}]\langle-\boldsymbol{\xi}\rangle - \underline{\boldsymbol{T}}_w[
\boldsymbol{x} + \boldsymbol{\xi}]\langle-\boldsymbol{\xi}\rangle)\} \, \mathrm{d}V_{\boldsymbol{
\xi}}$. -/
def nonlocalInternalForceDensity {d : ℕ} (δ : ℝ)
    (Tbar Tw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
    ((Tbar x ξ - Tw x ξ) - (Tbar (x + ξ) (-ξ) - Tw (x + ξ) (-ξ)))

/-- Unfolding identity for `nonlocalInternalForceDensity`. -/
theorem nonlocalInternalForceDensity_def {d : ℕ} (δ : ℝ)
    (Tbar Tw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalInternalForceDensity δ Tbar Tw x =
      ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ((Tbar x ξ - Tw x ξ) - (Tbar (x + ξ) (-ξ) - Tw (x + ξ) (-ξ))) := rfl

/-- Zero force states give zero `nonlocalInternalForceDensity`. -/
@[simp, grind =]
theorem nonlocalInternalForceDensity_zero {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalInternalForceDensity δ (fun _ _ ↦ 0) (fun _ _ ↦ 0) x = 0 := by
  simp [nonlocalInternalForceDensity]

/-- Neighbor-point integral form of `nonlocalInternalForceDensity` over $B(\boldsymbol{x}, \delta)$.
-/
theorem nonlocalInternalForceDensity_eq_ball_integral {d : ℕ} (δ : ℝ)
    (Tbar Tw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalInternalForceDensity δ Tbar Tw x =
      ∫ x' in ball x δ, ((Tbar x (bondVec x x') - Tw x (bondVec x x')) -
        (Tbar x' (bondVec x' x) - Tw x' (bondVec x' x))) := by
  rw [setIntegral_ball_eq_setIntegral_ball_zero, nonlocalInternalForceDensity]
  refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
  rw [bondVec_add_right, bondVec_swap, bondVec_add_right]

/-- General periporomechanics linear momentum balance at material point $\boldsymbol{x}$. -/
def SatisfiesMomentumBalanceGeneral {d : ℕ} (δ ρ : ℝ)
    (Tbar Tw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ((Tbar x ξ - Tw x ξ) - (Tbar (x + ξ) (-ξ) - Tw (x + ξ) (-ξ)))) + ρ • g = ρ • uddot x

/-- Unfolding identity for `SatisfiesMomentumBalanceGeneral`. -/
theorem satisfiesMomentumBalanceGeneral_def {d : ℕ} (δ ρ : ℝ)
    (Tbar Tw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMomentumBalanceGeneral δ ρ Tbar Tw g uddot x ↔
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ((Tbar x ξ - Tw x ξ) - (Tbar (x + ξ) (-ξ) - Tw (x + ξ) (-ξ)))) + ρ • g = ρ • uddot x :=
  Iff.rfl

/-- Characterization of `SatisfiesMomentumBalanceGeneral` via `nonlocalInternalForceDensity`. -/
@[simp, grind =]
theorem satisfiesMomentumBalanceGeneral_iff {d : ℕ} (δ ρ : ℝ)
    (Tbar Tw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMomentumBalanceGeneral δ ρ Tbar Tw g uddot x ↔
      nonlocalInternalForceDensity δ Tbar Tw x + ρ • g = ρ • uddot x := Iff.rfl

/-- General periporomechanics fluid mass balance at material point $\boldsymbol{x}$ for an
incompressible solid grain phase. -/
def SatisfiesMassBalanceGeneral {d : ℕ} (δ φ Kw ρw : ℝ) (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (Vdot Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (φ / Kw) * pdot x +
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (Vdot x ξ - Vdot (x + ξ) (-ξ))) +
    (1 / ρw) * (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (Q x ξ - Q (x + ξ) (-ξ))) = 0

/-- Unfolding identity for `SatisfiesMassBalanceGeneral`. -/
theorem satisfiesMassBalanceGeneral_def {d : ℕ} (δ φ Kw ρw : ℝ)
    (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (Vdot Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMassBalanceGeneral δ φ Kw ρw pdot Vdot Q x ↔
      (φ / Kw) * pdot x +
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (Vdot x ξ - Vdot (x + ξ) (-ξ))) +
        (1 / ρw) * (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (Q x ξ - Q (x + ξ) (-ξ))) = 0 :=
  Iff.rfl

/-- Simp characterization of `SatisfiesMassBalanceGeneral`. -/
@[simp, grind =]
theorem satisfiesMassBalanceGeneral_iff {d : ℕ} (δ φ Kw ρw : ℝ)
    (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (Vdot Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMassBalanceGeneral δ φ Kw ρw pdot Vdot Q x ↔
      (φ / Kw) * pdot x +
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (Vdot x ξ - Vdot (x + ξ) (-ξ))) +
        (1 / ρw) * (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (Q x ξ - Q (x + ξ) (-ξ))) = 0 :=
  Iff.rfl

/-! ### Measure-Theoretic and Matrix-Integral Helpers -/

private def matrixEntryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private theorem integral_matrix_apply {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Matrix (Fin d) (Fin d) ℝ} (hf : Integrable f μ) (i j : Fin d) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  ((matrixEntryCLM i j).integral_comp_comm hf).symm

/-- Strict positivity equivalence for set integrals of continuous nonnegative functions over an open
ball $B(\boldsymbol{0}, \delta)$. -/
theorem setIntegral_ball_pos_iff {d : ℕ} {δ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (ball (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hf_int : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hf_nonneg : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 ≤ f ξ) :
    (0 < ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f ξ) ↔
      ∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < f ξ := by
  have hae : 0 ≤ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) δ)] f :=
    (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hf_nonneg)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hf_int]
  constructor
  · intro hμ
    rcases nonempty_of_measure_ne_zero hμ.ne' with ⟨ξ, hξ_supp, hξ_ball⟩
    exact ⟨ξ, hξ_ball, lt_of_le_of_ne (hf_nonneg ξ hξ_ball) (Ne.symm hξ_supp)⟩
  · rintro ⟨ξ, hξ_ball, hξ_pos⟩
    have hopen : IsOpen (ball (0 : EuclideanSpace ℝ (Fin d)) δ ∩ f ⁻¹' ({0}ᶜ : Set ℝ)) :=
      hf_cont.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
    have heq : Function.support f ∩ ball (0 : EuclideanSpace ℝ (Fin d)) δ =
        ball (0 : EuclideanSpace ℝ (Fin d)) δ ∩ f ⁻¹' ({0}ᶜ : Set ℝ) := by
      ext y; simp [Function.mem_support, and_comm]
    rw [heq]; exact hopen.measure_pos volume ⟨ξ, hξ_ball, hξ_pos.ne'⟩

private theorem setIntegral_ball_zero_comp_lie {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f (e ξ) =
      ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f ξ := by
  have hpre : e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) δ =
      ball (0 : EuclideanSpace ℝ (Fin d)) δ := by ext ξ; simp [mem_ball, dist_eq_norm]
  have hmp := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding f
    (ball (0 : EuclideanSpace ℝ (Fin d)) δ)
  rw [hpre] at hmp
  exact hmp

/-- Parity-odd vector-valued functions integrate to zero over $B(\boldsymbol{0}, \delta)$. -/
theorem setIntegral_ball_zero_of_odd {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {δ : ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hodd : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, f (-ξ) = -f ξ) :
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f ξ = 0 := by
  have hneg := setIntegral_ball_zero_comp_lie
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) δ f
  change ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f (-ξ) =
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f ξ at hneg
  rw [setIntegral_congr_fun measurableSet_ball hodd, integral_neg] at hneg
  have h2 : (2 : ℝ) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, f ξ = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private def coordSignFlip {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.isometryOfInner
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if k = i then -x k else x k)
      map_add' := fun x y ↦ by ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r x ↦ by
        ext k; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring
      invFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if k = i then -x k else x k)
      left_inv := fun x ↦ by ext k; simp only; split_ifs <;> simp
      right_inv := fun x ↦ by ext k; simp only; split_ifs <;> simp }
    fun x y ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring

private def coordPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.isometryOfInner
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ x (σ k))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      invFun := fun x ↦ WithLp.toLp 2 (fun k ↦ x (σ.symm k))
      left_inv := fun x ↦ by ext k; simp
      right_inv := fun x ↦ by ext k; simp }
    fun x y ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Equiv.sum_comp σ fun k ↦ y k * x k

/-- Continuity of the bilinear outer product `(a, b) ↦ Matrix.vecMulVec a b`. -/
theorem continuous_vecMulVec {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Matrix.vecMulVec p.1 p.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    ((EuclideanSpace.proj i).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj j).continuous.comp continuous_snd)

/-- Continuity of matrix-vector multiplication `ξ ↦ WithLp.toLp 2 (A.mulVec ξ.ofLp)`. -/
theorem continuous_mulVec_toLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (A.mulVec ξ.ofLp)) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun ξ : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (A.mulVec ξ.ofLp)
       map_add' := fun a b ↦ by ext i; simp [Matrix.mulVec_add]
       map_smul' := fun r a ↦ by ext i; simp [Matrix.mulVec_smul] } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-! ### Section 2.1: Shape Tensor, Nonlocal Gradients, Darcy Flux & Correspondence Balance -/

/-- Rank-one Euclidean outer product $\boldsymbol{a} \otimes \boldsymbol{b} \in
\mathbb{R}^{d \times d}$. -/
def outerVec {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec a b

/-- Unfolding identity for `outerVec`. -/
theorem outerVec_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    outerVec a b = Matrix.vecMulVec a b := rfl

/-- Entrywise evaluation of `outerVec`. -/
@[simp, grind =]
theorem outerVec_apply {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerVec a b i j = a i * b j := rfl

/-- Transpose of `outerVec` swaps the two vectors. -/
@[simp, grind =]
theorem outerVec_transpose {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    (outerVec a b)ᵀ = outerVec b a := by ext i j; simp [outerVec, Matrix.vecMulVec_apply, mul_comm]

/-- Matrix-vector product of `outerVec a b` with $v \in \mathbb{R}^d$. -/
theorem outerVec_mulVec {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    (outerVec a b).mulVec v = (dotProduct b.ofLp v) • a.ofLp := by
  ext i; simp [outerVec, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum,
    mul_comm, mul_left_comm]

/-- Action of `(outerVec a b).toEuclideanLin` on $\boldsymbol{v} \in \mathbb{R}^d$. -/
@[simp, grind =]
theorem outerVec_toEuclideanLin_apply {d : ℕ} (a b v : EuclideanSpace ℝ (Fin d)) :
    (outerVec a b).toEuclideanLin v = ⟪b, v⟫ • a := by
  ext i; simp [Matrix.toLpLin_apply, outerVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-- Scalar horizon moment $\omega_0 = \int_{B(\boldsymbol{0}, \delta)} \underline{\omega}\langle
\boldsymbol{\xi}\rangle \, \mathrm{d}V_{\boldsymbol{\xi}}$ of the influence function. -/
def influenceMoment {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) : ℝ :=
  ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ

/-- Unfolding identity for `influenceMoment`. -/
theorem influenceMoment_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    influenceMoment ω δ = ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ := rfl

/-- Zero influence weight gives zero `influenceMoment`. -/
@[simp, grind =]
theorem influenceMoment_zero_weight {d : ℕ} (δ : ℝ) :
    influenceMoment (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) δ = 0 := by simp [influenceMoment]

/-- Strict positivity of `influenceMoment ω δ` for $\delta > 0$ and continuous positive $\omega$. -/
theorem influenceMoment_pos {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < ω ξ) :
    0 < influenceMoment ω δ := by
  have hint : IntegrableOn ω (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume :=
    (hω_cont.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  rw [influenceMoment_def, setIntegral_ball_pos_iff (hω_cont.mono ball_subset_closedBall) hint
    (fun ξ hξ ↦ (hω_pos ξ hξ).le)]
  exact ⟨0, mem_ball_self hδ, hω_pos 0 (mem_ball_self hδ)⟩

/-- Explicit three-dimensional moment $\omega_0 = \frac{4}{3} \pi \delta^3 \omega_c$ for constant
weight $\omega \equiv \omega_c$ and $\delta \ge 0$. -/
theorem influenceMoment_const_fin_three (ωc : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    influenceMoment (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ωc) δ =
      (4 / 3) * Real.pi * δ ^ 3 * ωc := by
  rw [influenceMoment_def, setIntegral_const, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- Peridynamic second-order shape tensor $\boldsymbol{K} = \int_{B(\boldsymbol{0}, \delta)}
\underline{\omega}\langle\boldsymbol{\xi}\rangle \, \boldsymbol{\xi} \otimes \boldsymbol{\xi} \,
\mathrm{d}V_{\boldsymbol{\xi}}$. -/
def shapeTensor {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec ξ ξ

/-- Unfolding identity for `shapeTensor`. -/
theorem shapeTensor_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    shapeTensor ω δ = ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec ξ ξ :=
  rfl

/-- Zero influence weight gives zero `shapeTensor`. -/
@[simp, grind =]
theorem shapeTensor_zero_weight {d : ℕ} (δ : ℝ) :
    shapeTensor (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) δ = 0 := by simp [shapeTensor]

/-- Entrywise integral representation of `shapeTensor`. -/
theorem shapeTensor_apply {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hint : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) (i j : Fin d) :
    shapeTensor ω δ i j = ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ * (ξ i * ξ j) :=
  integral_matrix_apply hint i j

/-- Invertibility of `shapeTensor ω δ` in positive dimension $d \ge 1$ guarantees integrability
of its integrand on $B(\boldsymbol{0}, \delta)$. -/
theorem integrableOn_shapeTensor_of_isUnit_det {d : ℕ} [NeZero d]
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (hK : IsUnit (shapeTensor ω δ).det) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume := by
  by_contra hnot
  have hzero : shapeTensor ω δ = 0 := integral_undef hnot
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  rw [hzero, Matrix.det_zero] at hK
  exact not_isUnit_zero hK

/-- Symmetry $\boldsymbol{K}^{\mathsf{T}} = \boldsymbol{K}$ of `shapeTensor ω δ`. -/
theorem isSymm_shapeTensor {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    (shapeTensor ω δ).IsSymm := by
  by_cases hint : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume
  · ext i j
    rw [Matrix.transpose_apply, shapeTensor_apply hint j i, shapeTensor_apply hint i j]
    refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
    ring
  · rw [shapeTensor_def, integral_undef hint]; exact Matrix.isSymm_zero

/-- Symmetry $(\boldsymbol{K}^{-1})^{\mathsf{T}} = \boldsymbol{K}^{-1}$ of the inverse shape tensor.
-/
theorem isSymm_inv_shapeTensor {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    (shapeTensor ω δ)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_shapeTensor ω δ).eq]

/-- Quadratic form identity $\boldsymbol{v}^{\mathsf{T}} \boldsymbol{K} \boldsymbol{v} =
\int_{B(\boldsymbol{0}, \delta)} \omega(\boldsymbol{\xi}) (\boldsymbol{\xi} \cdot
\boldsymbol{v})^2 \, \mathrm{d}V_{\boldsymbol{\xi}}$. -/
theorem quadraticForm_shapeTensor {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hint : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) (v : Fin d → ℝ) :
    dotProduct v ((shapeTensor ω δ).mulVec v) =
      ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ * (dotProduct ξ.ofLp v) ^ 2 := by
  let qCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ dotProduct v (M.mulVec v)
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hcomp : qCLM (shapeTensor ω δ) =
      ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, qCLM (ω ξ • Matrix.vecMulVec ξ ξ) :=
    (qCLM.integral_comp_comm hint).symm
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      qCLM (ω ξ • Matrix.vecMulVec ξ ξ) = ω ξ * (dotProduct ξ.ofLp v) ^ 2 := fun ξ ↦ by
    change dotProduct v ((ω ξ • outerVec ξ ξ).mulVec v) = ω ξ * (dotProduct ξ.ofLp v) ^ 2
    rw [Matrix.smul_mulVec, outerVec_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm v ξ.ofLp]; ring
  exact hcomp.trans (setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ hpt ξ)

/-- Positive semidefiniteness of `shapeTensor ω δ` for nonnegative $\omega$ on $B(0, \delta)$. -/
theorem posSemidef_shapeTensor {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hω : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 ≤ ω ξ) :
    (shapeTensor ω δ).PosSemidef := by
  by_cases hint : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_shapeTensor ω δ)) fun v ↦ ?_
    rw [star_trivial, quadraticForm_shapeTensor hint v]
    exact setIntegral_nonneg measurableSet_ball fun ξ hξ ↦ mul_nonneg (hω ξ hξ) (sq_nonneg _)
  · rw [shapeTensor_def, integral_undef hint]; exact Matrix.PosSemidef.zero

/-- Continuity of $\omega$ on $\overline{B}(\boldsymbol{0}, \delta)$ ensures integrability of the
shape-tensor integrand on $B(\boldsymbol{0}, \delta)$. -/
theorem integrableOn_shapeTensor_of_continuousOn {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume :=
  ((hω_cont.smul (continuous_vecMulVec.comp (continuous_id.prodMk continuous_id)).continuousOn)
    |>.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall

/-- Strict positive definiteness of `shapeTensor ω δ` for $\delta > 0$ and continuous positive
$\omega$. -/
theorem posDef_shapeTensor {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < ω ξ) :
    (shapeTensor ω δ).PosDef := by
  have hint := integrableOn_shapeTensor_of_continuousOn hω_cont
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_shapeTensor ω δ)) fun v hv ↦ ?_
  rw [star_trivial, quadraticForm_shapeTensor hint v]
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := by
    intro h0; apply hv; ext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h0
  have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hf_cont : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ * (dotProduct ξ.ofLp v) ^ 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ) := by
    have hdot : ∀ ξ : EuclideanSpace ℝ (Fin d), dotProduct ξ.ofLp v = ⟪w, ξ⟫ := fun ξ ↦ by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hf_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ * (dotProduct ξ.ofLp v) ^ 2) =
        fun ξ ↦ ω ξ * ⟪w, ξ⟫ ^ 2 := by ext ξ; rw [hdot ξ]
    rw [hf_eq]; exact hω_cont.mul ((continuous_const.inner continuous_id).pow 2).continuousOn
  have hf_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ * (dotProduct ξ.ofLp v) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume :=
    (hf_cont.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  rw [setIntegral_ball_pos_iff (hf_cont.mono ball_subset_closedBall) hf_int
    (fun ξ hξ ↦ mul_nonneg (hω_pos ξ hξ).le (sq_nonneg _))]
  let ξ₀ : EuclideanSpace ℝ (Fin d) := (δ / (2 * ‖w‖)) • w
  have hξ₀_ball : ξ₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖w‖ * (δ / (2 * ‖w‖)) = δ / 2 := by field_simp [hw_norm.ne']
    rw [mul_comm, this]; linarith
  have hdot : dotProduct ξ₀.ofLp v = δ * ‖w‖ / 2 := by
    have hinner : dotProduct ξ₀.ofLp v = ⟪w, ξ₀⟫ := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hw_norm.ne']
  refine ⟨ξ₀, hξ₀_ball, mul_pos (hω_pos ξ₀ hξ₀_ball) ?_⟩
  rw [hdot]; positivity

/-- Invertibility (`IsUnit (shapeTensor ω δ).det`) of `shapeTensor ω δ` for $\delta > 0$ and
continuous positive $\omega$. -/
theorem isUnit_det_shapeTensor {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < ω ξ) :
    IsUnit (shapeTensor ω δ).det :=
  isUnit_iff_ne_zero.mpr (posDef_shapeTensor hδ hω_cont hω_pos).det_pos.ne'

/-- Explicit three-dimensional shape tensor $\boldsymbol{K} = \frac{4 \pi \delta^5 \omega_c}{15}
\boldsymbol{1}$ for constant weight $\omega \equiv \omega_c$ and $\delta \ge 0$. -/
theorem shapeTensor_const_fin_three (ωc : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    shapeTensor (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ωc) δ =
      ((4 * Real.pi * δ ^ 5 * ωc) / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let B := ball (0 : EuclideanSpace ℝ (Fin 3)) δ
  have hint := integrableOn_shapeTensor_of_continuousOn
    (d := 3) (δ := δ) (continuousOn_const (c := ωc))
  have hcoord_int : ∀ i j : Fin 3,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ i * ξ j) B volume := fun i j ↦
    ((((EuclideanSpace.proj i).continuous).mul ((EuclideanSpace.proj j).continuous)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hoff : ∀ i j : Fin 3, i ≠ j → (∫ ξ in B, ξ i * ξ j) = 0 := fun i j hij ↦ by
    have hflip := setIntegral_ball_zero_comp_lie (coordSignFlip i) δ
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ i * ξ j)
    have hcongr : (∫ ξ in B, (coordSignFlip i ξ) i * (coordSignFlip i ξ) j) =
        ∫ ξ in B, -(ξ i * ξ j) := setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ by
      have hi : (coordSignFlip i ξ) i = -ξ i := by simp [coordSignFlip]
      have hj : (coordSignFlip i ξ) j = ξ j := by simp [coordSignFlip, hij.symm]
      rw [hi, hj, neg_mul]
    rw [hcongr, integral_neg] at hflip; linarith
  have hdiag_eq : ∀ i : Fin 3, (∫ ξ in B, ξ i * ξ i) = ∫ ξ in B, ξ 0 * ξ 0 := fun i ↦ by
    have hswap := setIntegral_ball_zero_comp_lie (coordPerm (Equiv.swap i 0)) δ
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ i * ξ i)
    have hcongr : (∫ ξ in B, (coordPerm (Equiv.swap i 0) ξ) i *
        (coordPerm (Equiv.swap i 0) ξ) i) = ∫ ξ in B, ξ 0 * ξ 0 :=
      setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ by simp [coordPerm]
    rw [hcongr] at hswap; exact hswap.symm
  have hrad_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ‖ξ‖ ^ 2) B volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hrad : (∫ ξ in B, ‖ξ‖ ^ 2) = 4 * Real.pi * δ ^ 5 / 5 := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hrad_int]
    have hcongr : EqOn
        (fun s : ℝ ↦ s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ∂(volume : Measure _).toSphere)
        (fun s : ℝ ↦ 4 * Real.pi * s ^ 4) (Ioo 0 δ) := fun s hs ↦ by
      have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = s ^ 2 := fun θ ↦ by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere θ, mul_one]
      simp_rw [hnorm]
      rw [integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ,
        finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow,
        one_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hδ, integral_pow]
    ring
  have hsum : 3 * (∫ ξ in B, ξ 0 * ξ 0) = ∫ ξ in B, ‖ξ‖ ^ 2 := by
    have hnorm_sq : ∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 = ∑ k : Fin 3, ξ k * ξ k := fun ξ ↦ by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hnorm_sq]; rw [integral_finsetSum _ (fun k _ ↦ hcoord_int k k)]
    simp_rw [hdiag_eq]; simp [Finset.sum_const]
  have hdiag0 : (∫ ξ in B, ξ 0 * ξ 0) = 4 * Real.pi * δ ^ 5 / 15 := by linarith
  ext i j; rw [shapeTensor_apply hint i j, integral_const_mul]
  by_cases hij : i = j
  · subst hij; rw [hdiag_eq i, hdiag0]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
  · rw [hoff i j hij]; simp [Matrix.one_apply_ne hij]

/-- Approximate nonlocal deformation gradient $\widetilde{\boldsymbol{F}} = \left(\int_{B(
\boldsymbol{0}, \delta)} \underline{\omega}\langle\boldsymbol{\xi}\rangle \,
\underline{\boldsymbol{Y}}\langle\boldsymbol{\xi}\rangle \otimes \boldsymbol{\xi} \,
\mathrm{d}V_{\boldsymbol{\xi}}\right) \boldsymbol{K}^{-1}$. -/
def nonlocalDefGrad {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec (Y ξ) ξ) *
    (shapeTensor ω δ)⁻¹

/-- Unfolding identity for `nonlocalDefGrad`. -/
theorem nonlocalDefGrad_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    nonlocalDefGrad ω δ Y =
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec (Y ξ) ξ) *
        (shapeTensor ω δ)⁻¹ := rfl

/-- Zero deformation state gives zero `nonlocalDefGrad`. -/
@[simp, grind =]
theorem nonlocalDefGrad_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    nonlocalDefGrad ω δ (fun _ ↦ 0) = 0 := by simp [nonlocalDefGrad]

/-- Scalar homogeneity of `nonlocalDefGrad`. -/
theorem nonlocalDefGrad_smul {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ c : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    nonlocalDefGrad ω δ (fun ξ ↦ c • Y ξ) = c • nonlocalDefGrad ω δ Y := by
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (c • Y ξ) ξ) =
      fun ξ ↦ c • (ω ξ • Matrix.vecMulVec (Y ξ) ξ) := by
    ext ξ i j; simp [Matrix.vecMulVec_apply]; ring
  rw [nonlocalDefGrad_def, nonlocalDefGrad_def, hpt, integral_smul, Matrix.smul_mul]

/-- Negation equivariance of `nonlocalDefGrad`. -/
theorem nonlocalDefGrad_neg {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    nonlocalDefGrad ω δ (fun ξ ↦ -Y ξ) = -nonlocalDefGrad ω δ Y := by
  simpa using nonlocalDefGrad_smul ω δ (-1) Y

/-- Additivity of `nonlocalDefGrad` for integrable deformation moments. -/
theorem nonlocalDefGrad_add {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Y₁ Y₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY₁ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y₁ ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hY₂ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y₂ ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    nonlocalDefGrad ω δ (fun ξ ↦ Y₁ ξ + Y₂ ξ) =
      nonlocalDefGrad ω δ Y₁ + nonlocalDefGrad ω δ Y₂ := by
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y₁ ξ + Y₂ ξ) ξ) =
      fun ξ ↦ ω ξ • Matrix.vecMulVec (Y₁ ξ) ξ + ω ξ • Matrix.vecMulVec (Y₂ ξ) ξ := by
    ext ξ i j; simp [Matrix.vecMulVec_apply]; ring
  rw [nonlocalDefGrad_def, nonlocalDefGrad_def, nonlocalDefGrad_def, hpt,
    integral_add hY₁ hY₂, Matrix.add_mul]

/-- Exactness of `nonlocalDefGrad` on linear deformation states $\underline{\boldsymbol{Y}}\langle
\boldsymbol{\xi}\rangle = \boldsymbol{F}_0 \boldsymbol{\xi}$ when `shapeTensor ω δ` is invertible.
-/
theorem nonlocalDefGrad_linear {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (F₀ : Matrix (Fin d) (Fin d) ℝ) :
    nonlocalDefGrad ω δ (fun ξ ↦ WithLp.toLp 2 (F₀.mulVec ξ.ofLp)) = F₀ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i; exact Fin.elim0 i
  · have : NeZero d := ⟨hd.ne'⟩
    have hint := integrableOn_shapeTensor_of_isUnit_det hK
    let mulLeftCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ F₀ * M, Matrix.mul_add F₀⟩, Matrix.mul_smul F₀⟩
    have hcomp : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ)) = F₀ * shapeTensor ω δ :=
      mulLeftCLM.integral_comp_comm hint
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ω ξ • Matrix.vecMulVec (WithLp.toLp 2 (F₀.mulVec ξ.ofLp)) ξ) =
        fun ξ ↦ mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
      ext ξ i j
      change ω ξ * ((F₀.mulVec ξ.ofLp) i * ξ j) = (F₀ * (ω ξ • Matrix.vecMulVec ξ ξ)) i j
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec_eq_sum]
      simp only [op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [nonlocalDefGrad_def, hpt, hcomp, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK,
      Matrix.mul_one]

/-- Approximate nonlocal fluid pressure gradient $\widetilde{\boldsymbol{\nabla}\Phi} =
\boldsymbol{K}^{-1} \int_{B(\boldsymbol{0}, \delta)} \underline{\omega}\langle\boldsymbol{\xi}
\rangle \underline{\Phi}\langle\boldsymbol{\xi}\rangle \boldsymbol{\xi} \,
\mathrm{d}V_{\boldsymbol{\xi}}$. -/
def nonlocalPressGrad {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((shapeTensor ω δ)⁻¹.mulVec
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (ω ξ * Φ ξ) • ξ).ofLp)

/-- Unfolding identity for `nonlocalPressGrad`. -/
theorem nonlocalPressGrad_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalPressGrad ω δ Φ = WithLp.toLp 2 ((shapeTensor ω δ)⁻¹.mulVec
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (ω ξ * Φ ξ) • ξ).ofLp) := rfl

/-- Right-multiplication formula $\widetilde{\boldsymbol{\nabla}\Phi} = \left(\int_{B(
\boldsymbol{0}, \delta)} \underline{\omega} \underline{\Phi} \boldsymbol{\xi} \,
\mathrm{d}V_{\boldsymbol{\xi}}\right) \boldsymbol{K}^{-1}$ via symmetry of $\boldsymbol{K}^{-1}$. -/
theorem nonlocalPressGrad_eq_vecMul {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (nonlocalPressGrad ω δ Φ).ofLp =
      Matrix.vecMul (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (ω ξ * Φ ξ) • ξ).ofLp
        (shapeTensor ω δ)⁻¹ := by
  rw [nonlocalPressGrad_def, WithLp.ofLp_toLp]
  conv_lhs => rw [← (isSymm_inv_shapeTensor ω δ).eq]
  rw [Matrix.mulVec_transpose]

/-- Zero potential state gives zero `nonlocalPressGrad`. -/
@[simp, grind =]
theorem nonlocalPressGrad_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    nonlocalPressGrad ω δ (fun _ ↦ 0) = 0 := by simp [nonlocalPressGrad]

/-- Scalar homogeneity of `nonlocalPressGrad`. -/
theorem nonlocalPressGrad_smul {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ c : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalPressGrad ω δ (fun ξ ↦ c * Φ ξ) = c • nonlocalPressGrad ω δ Φ := by
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * (c * Φ ξ)) • ξ) =
      fun ξ ↦ c • ((ω ξ * Φ ξ) • ξ) := by
    ext ξ i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [nonlocalPressGrad_def, nonlocalPressGrad_def, hpt, integral_smul]
  ext i; simp [Matrix.mulVec_smul]

/-- Negation equivariance of `nonlocalPressGrad`. -/
theorem nonlocalPressGrad_neg {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalPressGrad ω δ (fun ξ ↦ -Φ ξ) = -nonlocalPressGrad ω δ Φ := by
  simpa using nonlocalPressGrad_smul ω δ (-1) Φ

/-- Additivity of `nonlocalPressGrad` for integrable potential moments. -/
theorem nonlocalPressGrad_add {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ₁ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ₁ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hΦ₂ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ₂ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    nonlocalPressGrad ω δ (fun ξ ↦ Φ₁ ξ + Φ₂ ξ) =
      nonlocalPressGrad ω δ Φ₁ + nonlocalPressGrad ω δ Φ₂ := by
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * (Φ₁ ξ + Φ₂ ξ)) • ξ) =
      fun ξ ↦ (ω ξ * Φ₁ ξ) • ξ + (ω ξ * Φ₂ ξ) • ξ := by ext ξ i; simp [mul_add, add_mul]
  rw [nonlocalPressGrad_def, nonlocalPressGrad_def, nonlocalPressGrad_def, hpt,
    integral_add hΦ₁ hΦ₂]
  ext i; simp [Matrix.mulVec_add]

/-- Exactness of `nonlocalPressGrad` on linear pressure potentials $\underline{\Phi}\langle
\boldsymbol{\xi}\rangle = \langle \boldsymbol{g}_0, \boldsymbol{\xi}\rangle$ when
`shapeTensor ω δ` is invertible. -/
theorem nonlocalPressGrad_linear {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (g₀ : EuclideanSpace ℝ (Fin d)) :
    nonlocalPressGrad ω δ (fun ξ ↦ ⟪g₀, ξ⟫) = g₀ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i; exact Fin.elim0 i
  · have : NeZero d := ⟨hd.ne'⟩
    have hint := integrableOn_shapeTensor_of_isUnit_det hK
    let appCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ WithLp.toLp 2 (M.mulVec g₀.ofLp)
          map_add' := fun A B ↦ by ext i; simp [Matrix.add_mulVec]
          map_smul' := fun r A ↦ by ext i; simp [Matrix.smul_mulVec] }
    have hcomp : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        appCLM (ω ξ • Matrix.vecMulVec ξ ξ)) =
        WithLp.toLp 2 ((shapeTensor ω δ).mulVec g₀.ofLp) :=
      appCLM.integral_comp_comm hint
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * ⟪g₀, ξ⟫) • ξ) =
        fun ξ ↦ appCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
      ext ξ i
      change (ω ξ * ⟪g₀, ξ⟫) * ξ i = ((ω ξ • outerVec ξ ξ).mulVec g₀.ofLp) i
      rw [Matrix.smul_mulVec, outerVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
      simp [mul_assoc]
    rw [nonlocalPressGrad_def, hpt, hcomp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]

/-- Nonlocal Darcy fluid flux $\boldsymbol{q}_w = -k_w \widetilde{\boldsymbol{\nabla}\Phi}$. -/
def nonlocalDarcyFlux {d : ℕ} (kw : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  -kw • nonlocalPressGrad ω δ Φ

/-- Unfolding identity for `nonlocalDarcyFlux`. -/
theorem nonlocalDarcyFlux_def {d : ℕ} (kw : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalDarcyFlux kw ω δ Φ = -kw • nonlocalPressGrad ω δ Φ := rfl

/-- Zero hydraulic conductivity gives zero `nonlocalDarcyFlux`. -/
@[simp, grind =]
theorem nonlocalDarcyFlux_zero_cond {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) : nonlocalDarcyFlux 0 ω δ Φ = 0 := by
  simp [nonlocalDarcyFlux]

/-- Exactness of `nonlocalDarcyFlux` on linear pressure potentials. -/
theorem nonlocalDarcyFlux_linear {d : ℕ} (kw : ℝ) {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (g₀ : EuclideanSpace ℝ (Fin d)) :
    nonlocalDarcyFlux kw ω δ (fun ξ ↦ ⟪g₀, ξ⟫) = -kw • g₀ := by
  rw [nonlocalDarcyFlux_def, nonlocalPressGrad_linear hK]

/-- Effective-stress decomposition $\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} -
p_w \boldsymbol{1}$ of total Cauchy stress. -/
def totalCauchyStress {d : ℕ} (σBar : Matrix (Fin d) (Fin d) ℝ) (pw : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := σBar - pw • 1

/-- Unfolding identity for `totalCauchyStress`. -/
theorem totalCauchyStress_def {d : ℕ} (σBar : Matrix (Fin d) (Fin d) ℝ) (pw : ℝ) :
    totalCauchyStress σBar pw = σBar - pw • 1 := rfl

/-- At zero pore pressure, `totalCauchyStress` equals $\overline{\boldsymbol{\sigma}}$. -/
@[simp, grind =]
theorem totalCauchyStress_zero_pressure {d : ℕ} (σBar : Matrix (Fin d) (Fin d) ℝ) :
    totalCauchyStress σBar 0 = σBar := by simp [totalCauchyStress]

/-- Symmetry of `totalCauchyStress` when $\overline{\boldsymbol{\sigma}}$ is symmetric. -/
theorem isSymm_totalCauchyStress {d : ℕ} {σBar : Matrix (Fin d) (Fin d) ℝ} (hσ : σBar.IsSymm)
    (pw : ℝ) : (totalCauchyStress σBar pw).IsSymm := hσ.sub (Matrix.isSymm_one.smul pw)

/-- Multiphase correspondence effective force vector state $\overline{\underline{\boldsymbol{T}}}_c
\langle\boldsymbol{\xi}\rangle = \underline{\omega}\langle\boldsymbol{\xi}\rangle (\det
\widetilde{\boldsymbol{F}}) \overline{\boldsymbol{\sigma}} \widetilde{\boldsymbol{F}}^{-\mathsf{T}}
\boldsymbol{K}^{-1} \boldsymbol{\xi}$. -/
def correspondenceEffectiveForceState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (σBar Ftilde : Matrix (Fin d) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ω ξ • WithLp.toLp 2 ((Ftilde.det • (σBar * (Ftilde⁻¹)ᵀ * (shapeTensor ω δ)⁻¹)).mulVec ξ.ofLp)

/-- Unfolding identity for `correspondenceEffectiveForceState`. -/
theorem correspondenceEffectiveForceState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (σBar Ftilde : Matrix (Fin d) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    correspondenceEffectiveForceState ω δ σBar Ftilde ξ =
      ω ξ • WithLp.toLp 2
        ((Ftilde.det • (σBar * (Ftilde⁻¹)ᵀ * (shapeTensor ω δ)⁻¹)).mulVec ξ.ofLp) := rfl

/-- Zero effective stress gives zero `correspondenceEffectiveForceState`. -/
@[simp, grind =]
theorem correspondenceEffectiveForceState_zero_stress {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (Ftilde : Matrix (Fin d) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    correspondenceEffectiveForceState ω δ 0 Ftilde ξ = 0 := by
  simp [correspondenceEffectiveForceState]

/-- Multiphase correspondence total force vector state $\underline{\boldsymbol{T}}_c\langle
\boldsymbol{\xi}\rangle = \underline{\omega}\langle\boldsymbol{\xi}\rangle (\det
\widetilde{\boldsymbol{F}}) (\overline{\boldsymbol{\sigma}} - p_w \boldsymbol{1})
\widetilde{\boldsymbol{F}}^{-\mathsf{T}} \boldsymbol{K}^{-1} \boldsymbol{\xi}$. -/
def correspondenceTotalForceState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (σBar : Matrix (Fin d) (Fin d) ℝ) (pw : ℝ) (Ftilde : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  correspondenceEffectiveForceState ω δ (totalCauchyStress σBar pw) Ftilde ξ

/-- Unfolding identity for `correspondenceTotalForceState`. -/
theorem correspondenceTotalForceState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (σBar : Matrix (Fin d) (Fin d) ℝ) (pw : ℝ) (Ftilde : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    correspondenceTotalForceState ω δ σBar pw Ftilde ξ =
      correspondenceEffectiveForceState ω δ (totalCauchyStress σBar pw) Ftilde ξ := rfl

/-- Zero total stress gives zero `correspondenceTotalForceState`. -/
@[simp, grind =]
theorem correspondenceTotalForceState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Ftilde : Matrix (Fin d) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    correspondenceTotalForceState ω δ 0 0 Ftilde ξ = 0 := by
  simp [correspondenceTotalForceState]

/-- Unstabilized multiphase correspondence momentum balance at material point $\boldsymbol{x}$. -/
def SatisfiesMomentumBalanceCorrespondence {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ ρ : ℝ)
    (σBar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      (correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ -
        correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ))) +
    ρ • g = ρ • uddot x

/-- Unfolding identity for `SatisfiesMomentumBalanceCorrespondence`. -/
theorem satisfiesMomentumBalanceCorrespondence_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ ρ : ℝ) (σBar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMomentumBalanceCorrespondence ω δ ρ σBar pw Ftilde g uddot x ↔
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          (correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ -
            correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ))) +
        ρ • g = ρ • uddot x := Iff.rfl

/-- Simp characterization of `SatisfiesMomentumBalanceCorrespondence`. -/
@[simp, grind =]
theorem satisfiesMomentumBalanceCorrespondence_iff {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ ρ : ℝ) (σBar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMomentumBalanceCorrespondence ω δ ρ σBar pw Ftilde g uddot x ↔
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          (correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ -
            correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ))) +
        ρ • g = ρ • uddot x := Iff.rfl

/-- Correspondence solid volumetric-strain-rate scalar state $\dot{\underline{\mathcal{V}}}_c
\langle\boldsymbol{\xi}\rangle = \underline{\omega}\langle\boldsymbol{\xi}\rangle \dot{
\boldsymbol{u}} \cdot (\boldsymbol{K}^{-1} \boldsymbol{\xi})$. -/
def correspondenceVolRateState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (udot : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ω ξ * dotProduct udot.ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp)

/-- Unfolding identity for `correspondenceVolRateState`. -/
theorem correspondenceVolRateState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (udot : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    correspondenceVolRateState ω δ udot ξ =
      ω ξ * dotProduct udot.ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) := rfl

/-- Zero velocity gives zero `correspondenceVolRateState`. -/
@[simp, grind =]
theorem correspondenceVolRateState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : correspondenceVolRateState ω δ 0 ξ = 0 := by
  simp [correspondenceVolRateState]

/-- Correspondence nonlocal solid velocity-divergence integral over $B(\boldsymbol{0}, \delta)$. -/
def correspondenceVelDiv {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (udot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
    (ω ξ * dotProduct (udot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) -
      ω (-ξ) * dotProduct (udot (x + ξ)).ofLp ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp))

/-- Unfolding identity for `correspondenceVelDiv`. -/
theorem correspondenceVelDiv_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (udot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    correspondenceVelDiv ω δ udot x =
      ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        (ω ξ * dotProduct (udot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) -
          ω (-ξ) * dotProduct (udot (x + ξ)).ofLp ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp)) := rfl

/-- Zero velocity field gives zero `correspondenceVelDiv`. -/
@[simp, grind =]
theorem correspondenceVelDiv_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : correspondenceVelDiv ω δ (fun _ ↦ 0) x = 0 := by
  simp [correspondenceVelDiv]

/-- Exactness of the correspondence velocity-divergence integral on an affine velocity field
$\dot{\boldsymbol{u}}(\boldsymbol{x}') = \dot{\boldsymbol{u}}(\boldsymbol{x}) + \boldsymbol{L}
(\boldsymbol{x}' - \boldsymbol{x})$ for an even influence function $\omega$ with invertible shape
tensor: the nonlocal integral equals $\mathrm{tr}(\boldsymbol{L})$. -/
theorem correspondenceVelDiv_linear_eq_trace {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {udot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {L : Matrix (Fin d) (Fin d) ℝ}
    (hlin : ∀ x', udot x' = udot x + WithLp.toLp 2 (L.mulVec (x' - x).ofLp))
    (hω_even : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω (-ξ) = ω ξ)
    (hω_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK : IsUnit (shapeTensor ω δ).det) :
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      (ω ξ * dotProduct (udot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) -
        ω (-ξ) * dotProduct (udot (x + ξ)).ofLp ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp))) =
      L.trace := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : EqOn
        (fun ξ : EuclideanSpace ℝ (Fin 0) ↦
          ω ξ * dotProduct (udot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) -
            ω (-ξ) * dotProduct (udot (x + ξ)).ofLp ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp))
        (fun _ ↦ 0) (ball 0 δ) := fun ξ _ ↦ by simp [dotProduct]
    rw [setIntegral_congr_fun measurableSet_ball hzero, setIntegral_const, smul_zero]
    simp [Matrix.trace]
  · have : NeZero d := ⟨hd.ne'⟩
    let B := ball (0 : EuclideanSpace ℝ (Fin d)) δ
    let Kinv := (shapeTensor ω δ)⁻¹
    have hint := integrableOn_shapeTensor_of_isUnit_det hK
    let linCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ 2 * dotProduct (udot x).ofLp (Kinv.mulVec v.ofLp)
          map_add' := fun a b ↦ by simp [Matrix.mulVec_add, dotProduct_add]; ring
          map_smul' := fun r a ↦ by simp [Matrix.mulVec_smul, dotProduct_smul]; ring }
    have hf₁_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ linCLM (ω ξ • ξ)) B volume :=
      linCLM.integrable_comp hω_int
    let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, L i j * Kinv i l * M j l
          map_add' := fun M₁ M₂ ↦ by simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r M ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun l _ ↦ by ring }
    have hf₂_int : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ trCLM (ω ξ • Matrix.vecMulVec ξ ξ)) B volume :=
      trCLM.integrable_comp hint
    have hcongr : EqOn
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ω ξ * dotProduct (udot x).ofLp (Kinv.mulVec ξ.ofLp) -
            ω (-ξ) * dotProduct (udot (x + ξ)).ofLp (Kinv.mulVec (-ξ).ofLp))
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          linCLM (ω ξ • ξ) + trCLM (ω ξ • Matrix.vecMulVec ξ ξ)) B := fun ξ hξ ↦ by
      dsimp only
      have hux := hlin (x + ξ)
      rw [add_sub_cancel_left] at hux
      rw [hux, hω_even ξ hξ]
      simp only [WithLp.ofLp_add, WithLp.ofLp_neg, Matrix.mulVec_neg,
        dotProduct_neg, add_dotProduct]
      have h1 : linCLM (ω ξ • ξ) = 2 * ω ξ * dotProduct (udot x).ofLp (Kinv.mulVec ξ.ofLp) := by
        change 2 * dotProduct (udot x).ofLp (Kinv.mulVec (ω ξ • ξ).ofLp) = _
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
      have h2 : ω ξ * dotProduct (L.mulVec ξ.ofLp) (Kinv.mulVec ξ.ofLp) =
          trCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
        change ω ξ * ∑ i : Fin d, (∑ j : Fin d, L i j * ξ j) * (∑ l : Fin d, Kinv i l * ξ l) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, L i j * Kinv i l * (ω ξ * (ξ j * ξ l))
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      linarith
    rw [setIntegral_congr_fun measurableSet_ball hcongr, integral_add hf₁_int hf₂_int]
    have hodd : (∫ ξ in B, linCLM (ω ξ • ξ)) = 0 := setIntegral_ball_zero_of_odd fun ξ hξ ↦ by
      rw [hω_even ξ hξ, smul_neg, map_neg]
    have htr : (∫ ξ in B, trCLM (ω ξ • Matrix.vecMulVec ξ ξ)) =
        trCLM (shapeTensor ω δ) :=
      trCLM.integral_comp_comm hint
    rw [hodd, zero_add, htr]
    change (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, L i j * Kinv i l * shapeTensor ω δ j l) = L.trace
    have hsymm : ∀ i l : Fin d, Kinv i l = Kinv l i := fun i l ↦
      congrFun (congrFun (isSymm_inv_shapeTensor ω δ).eq l) i
    have hrow : ∀ i : Fin d,
        (∑ j : Fin d, ∑ l : Fin d, L i j * Kinv i l * shapeTensor ω δ j l) = L i i := fun i ↦ by
      have h1 : (∑ j : Fin d, ∑ l : Fin d, L i j * Kinv i l * shapeTensor ω δ j l) =
          ∑ j : Fin d, L i j * (shapeTensor ω δ * Kinv) j i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hsymm i l]; ring
      rw [h1, Matrix.mul_nonsing_inv _ hK]; simp [Matrix.one_apply]
    simp_rw [hrow, Matrix.trace, Matrix.diag_apply]

/-- Multiphase correspondence fluid flow scalar state $\underline{\mathcal{Q}}_c\langle
\boldsymbol{\xi}\rangle = \underline{\omega}\langle\boldsymbol{\xi}\rangle (\boldsymbol{q}_w -
k_w \ddot{\boldsymbol{u}}) \cdot (\boldsymbol{K}^{-1} \boldsymbol{\xi})$. -/
def correspondenceFluidFlowState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ kw : ℝ)
    (qw uddot : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ω ξ * dotProduct (qw - kw • uddot).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp)

/-- Unfolding identity for `correspondenceFluidFlowState`. -/
theorem correspondenceFluidFlowState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ kw : ℝ)
    (qw uddot : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    correspondenceFluidFlowState ω δ kw qw uddot ξ =
      ω ξ * dotProduct (qw - kw • uddot).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) := rfl

/-- Zero flux and acceleration give zero `correspondenceFluidFlowState`. -/
@[simp, grind =]
theorem correspondenceFluidFlowState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ kw : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : correspondenceFluidFlowState ω δ kw 0 0 ξ = 0 := by
  simp [correspondenceFluidFlowState]

/-- Unstabilized multiphase correspondence fluid mass balance at material point $\boldsymbol{x}$. -/
def SatisfiesMassBalanceCorrespondence {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ φ Kw kw : ℝ)
    (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (udot qw uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (φ / Kw) * pdot x + correspondenceVelDiv ω δ udot x +
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      (correspondenceFluidFlowState ω δ kw (qw x) (uddot x) ξ -
        correspondenceFluidFlowState ω δ kw (qw (x + ξ)) (uddot (x + ξ)) (-ξ))) = 0

/-- Unfolding identity for `SatisfiesMassBalanceCorrespondence`. -/
theorem satisfiesMassBalanceCorrespondence_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ φ Kw kw : ℝ) (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (udot qw uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMassBalanceCorrespondence ω δ φ Kw kw pdot udot qw uddot x ↔
      (φ / Kw) * pdot x + correspondenceVelDiv ω δ udot x +
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          (correspondenceFluidFlowState ω δ kw (qw x) (uddot x) ξ -
            correspondenceFluidFlowState ω δ kw (qw (x + ξ)) (uddot (x + ξ)) (-ξ))) = 0 := Iff.rfl

/-- Simp characterization of `SatisfiesMassBalanceCorrespondence`. -/
@[simp, grind =]
theorem satisfiesMassBalanceCorrespondence_iff {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ φ Kw kw : ℝ) (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (udot qw uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMassBalanceCorrespondence ω δ φ Kw kw pdot udot qw uddot x ↔
      (φ / Kw) * pdot x + correspondenceVelDiv ω δ udot x +
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          (correspondenceFluidFlowState ω δ kw (qw x) (uddot x) ξ -
            correspondenceFluidFlowState ω δ kw (qw (x + ξ)) (uddot (x + ξ)) (-ξ))) = 0 := Iff.rfl

end Papers.arxiv_2103_12259

end
