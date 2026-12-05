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

public import Papers.arxiv_2103_12259.StabilizationCore

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Continuum Nonlocal Kinematics and Two-Phase Stabilization

Formalizes under standard Lean axioms the continuum nonlocal periporomechanics kinematics,
multiphase correspondence operators, zero-energy mode analysis, proportional two-phase
stabilization, coupled stabilized balance equations, first-variation counterexamples, and sharp
quadratic positivity theorems from Sections 2.1 and 2.2 of Shashank Menon and Xiaoyu Song, *A
stabilized computational nonlocal poromechanics model for dynamic analysis of saturated porous
media* (`arXiv:2103.12259v1`).

This module imports and completes the Section 2.1–2.2 hierarchy (`KinematicsBase` and
`StabilizationCore`) with proportional stabilization weights (`proportionalBeta`,
`proportionalLambda`), simplified stabilized force/flow states and coupled balance laws,
first-variation counterexamples, and sharp zero-energy mode elimination theorems.

## Main declarations

- **Proportional stabilization weights & coupled balance equations**: `proportionalBeta`,
  `proportionalBeta_pos`, `proportionalLambda`, `proportionalLambda_pos`,
  `stabilizedEffectiveForceState`, `stabilizedFluidFlowState`,
  `solidStabForceState_proportionalBeta`, `stabilizedEffectiveForceState_proportionalBeta`,
  `fluidStabFlowState_proportionalLambda`, `stabilizedFluidFlowState_proportionalLambda`,
  `SatisfiesMomentumBalanceStabilized`, `satisfiesMomentumBalanceStabilized_iff_of_unit_weight`,
  `SatisfiesMassBalanceStabilized`, `satisfiesMassBalanceStabilized_iff_of_unit_weight`.
- **First-variation counterexamples & sharp quadratic positivity**:
  `exists_solidStabFirstVariation_nonpos_fin_three`,
  `exists_fluidStabFirstVariation_nonpos_fin_three`, `solidStabEnergy_nonneg`,
  `solidStabEnergy_eq_half_firstVariation`, `solidStabEnergy_add_linear_sub`,
  `solidStabEnergy_pos_iff`, `solidStabEnergy_pos_of_zeroEnergyMode`,
  `fluidStabDissipation_nonneg`, `fluidStabDissipation_eq_half_firstVariation`,
  `fluidStabDissipation_add_linear_sub`, `fluidStabDissipation_pos_iff`,
  `fluidStabDissipation_pos_of_zeroEnergyMode`.

## Source correspondence

- Section 2.1 (`\label{mixture_density}`–`\label{nonlocal_pressure_gradient}`): re-exported from
  `Papers.arxiv-2103.12259.KinematicsBase`.
- Section 2.2 (`\label{nonuniform_deformation_state}`–`\label{fluid_flow_state_stabilized_term}`):
  re-exported from `Papers.arxiv-2103.12259.StabilizationCore`.
- Section 2.2, `\label{effective_force_state_stabilization_simple_form}` and
  `\label{fluid_flow_state_stabilization_simple_form}` (lines 208–266): `proportionalBeta`,
  `proportionalLambda`, `stabilizedEffectiveForceState`, `stabilizedFluidFlowState`,
  `solidStabForceState_proportionalBeta`, `stabilizedEffectiveForceState_proportionalBeta`,
  `fluidStabFlowState_proportionalLambda`, `stabilizedFluidFlowState_proportionalLambda`,
  `SatisfiesMomentumBalanceStabilized`, `SatisfiesMassBalanceStabilized`.

## Formalization Notes

- Section 2.2, lines 203 and 242 (`arXiv:2103.12259v1`): the prose assertions that the linear first
  variations $\mathrm{d}\mathscr{W}_s = \int_{\mathcal{H}} \overline{\underline{T}}^s_i \,
  \mathrm{d}\underline{Y}_i \, \mathrm{d}V'$ and
  $\mathrm{d}\mathscr{V}_s = \int_{\mathcal{H}} \underline{\mathcal{Q}}^s \,
  \mathrm{d}\underline{\Phi} \, \mathrm{d}V'$ are always positive for positive
  $\underline{\beta}$ and $\underline{\lambda}$ do not hold literally: by linearity they vanish at
  every uniform state and become strictly negative upon negating the increment at any nonuniform
  state (`exists_solidStabFirstVariation_nonpos_fin_three`,
  `exists_fluidStabFirstVariation_nonpos_fin_three`), while even the quadratic functionals vanish on
  nonzero linear increments. The sharp positive-definite quantities are the quadratic stabilization
  energies $\mathscr{W}_s(\mathrm{d}\underline{\boldsymbol{Y}})$ and
  $\mathscr{V}_s(\mathrm{d}\underline{\Phi})$ on increments with nonzero nonuniform part (and in
  particular on all nonzero continuous zero-energy modes): see `solidStabEnergy_pos_iff`,
  `solidStabEnergy_pos_of_zeroEnergyMode`, `fluidStabDissipation_pos_iff`, and
  `fluidStabDissipation_pos_of_zeroEnergyMode`.
- Section 2.2, `\label{momentum_balance_correspondence_stabilized}` (line 260,
  `arXiv:2103.12259v1`): substituting `\label{effective_force_state_stabilization_simple_form}`
  into `\label{momentum_balance_total_force_state}` retains $\underline{\omega}$ on
  $\frac{GC}{\omega_0}\underline{\boldsymbol{\mathcal{R}}}^s$ and evaluates the neighbor force state
  at $\boldsymbol{x}'$ on $\boldsymbol{\xi}' = -\boldsymbol{\xi}$; the factor $\underline{\omega}$
  on the stabilization term simplifies to $1$ when $\underline{\omega} \equiv 1$ on $\mathcal{H}$
  (`satisfiesMomentumBalanceStabilized_iff_of_unit_weight`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

private local instance {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) := matrixContinuousENorm

/-! ### Section 2.2: Proportional Stabilization Weights & Coupled Balance Equations -/

/-- Proportional solid stabilization scalar state $\underline{\beta}\langle\boldsymbol{\xi}\rangle =
\frac{G C}{\omega_0} \underline{\omega}\langle\boldsymbol{\xi}\rangle$. -/
def proportionalBeta {d : ℕ} (G C : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (G * C / influenceMoment ω δ) * ω ξ

/-- Unfolding identity for `proportionalBeta`. -/
theorem proportionalBeta_def {d : ℕ} (G C : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    proportionalBeta G C ω δ ξ = (G * C / influenceMoment ω δ) * ω ξ := rfl

/-- Zero micromodulus $C = 0$ gives zero `proportionalBeta`. -/
@[simp, grind =]
theorem proportionalBeta_zero_modulus {d : ℕ} (G : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : proportionalBeta G 0 ω δ ξ = 0 := by simp [proportionalBeta]

/-- Strict positivity of `proportionalBeta` for $G, C, \omega_0, \omega(\boldsymbol{\xi}) > 0$. -/
theorem proportionalBeta_pos {d : ℕ} {G C : ℝ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} (hG : 0 < G) (hC : 0 < C) (hω₀ : 0 < influenceMoment ω δ)
    (hω : 0 < ω ξ) : 0 < proportionalBeta G C ω δ ξ := by
  unfold proportionalBeta; positivity

/-- Proportional fluid stabilization scalar state $\underline{\lambda}\langle\boldsymbol{\xi}\rangle
= \frac{G K_p}{\omega_0} \underline{\omega}\langle\boldsymbol{\xi}\rangle$. -/
def proportionalLambda {d : ℕ} (G Kp : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (G * Kp / influenceMoment ω δ) * ω ξ

/-- Unfolding identity for `proportionalLambda`. -/
theorem proportionalLambda_def {d : ℕ} (G Kp : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    proportionalLambda G Kp ω δ ξ = (G * Kp / influenceMoment ω δ) * ω ξ := rfl

/-- Zero micro-conductivity $K_p = 0$ gives zero `proportionalLambda`. -/
@[simp, grind =]
theorem proportionalLambda_zero_cond {d : ℕ} (G : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : proportionalLambda G 0 ω δ ξ = 0 := by
  simp [proportionalLambda]

/-- Strict positivity of `proportionalLambda` for $G, K_p, \omega_0, \omega(\boldsymbol{\xi}) > 0$.
-/
theorem proportionalLambda_pos {d : ℕ} {G Kp : ℝ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} (hG : 0 < G) (hKp : 0 < Kp) (hω₀ : 0 < influenceMoment ω δ)
    (hω : 0 < ω ξ) : 0 < proportionalLambda G Kp ω δ ξ := by
  unfold proportionalLambda; positivity

/-- Full-form stabilized effective force vector state $\overline{\underline{\boldsymbol{T}}} =
\overline{\underline{\boldsymbol{T}}}_c + \overline{\underline{\boldsymbol{T}}}^s$. -/
def stabilizedEffectiveForceState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (σBar Ftilde : Matrix (Fin d) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  correspondenceEffectiveForceState ω δ σBar Ftilde ξ + solidStabForceState ω δ β Y ξ

/-- Unfolding identity for `stabilizedEffectiveForceState`. -/
theorem stabilizedEffectiveForceState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (σBar Ftilde : Matrix (Fin d) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    stabilizedEffectiveForceState ω δ σBar Ftilde β Y ξ =
      correspondenceEffectiveForceState ω δ σBar Ftilde ξ + solidStabForceState ω δ β Y ξ := rfl

/-- Zero stress and zero deformation state give zero `stabilizedEffectiveForceState`. -/
@[simp, grind =]
theorem stabilizedEffectiveForceState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Ftilde : Matrix (Fin d) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    stabilizedEffectiveForceState ω δ 0 Ftilde β (fun _ ↦ 0) ξ = 0 := by
  simp [stabilizedEffectiveForceState]

/-- Full-form stabilized fluid flow scalar state $\underline{\mathcal{Q}} =
\underline{\mathcal{Q}}_c + \underline{\mathcal{Q}}^s$. -/
def stabilizedFluidFlowState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ kw : ℝ)
    (qw uddot : EuclideanSpace ℝ (Fin d)) (lam Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  correspondenceFluidFlowState ω δ kw qw uddot ξ + fluidStabFlowState ω δ lam Φ ξ

/-- Unfolding identity for `stabilizedFluidFlowState`. -/
theorem stabilizedFluidFlowState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ kw : ℝ)
    (qw uddot : EuclideanSpace ℝ (Fin d)) (lam Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    stabilizedFluidFlowState ω δ kw qw uddot lam Φ ξ =
      correspondenceFluidFlowState ω δ kw qw uddot ξ + fluidStabFlowState ω δ lam Φ ξ := rfl

/-- Zero flux, acceleration, and potential state give zero `stabilizedFluidFlowState`. -/
@[simp, grind =]
theorem stabilizedFluidFlowState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ kw : ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    stabilizedFluidFlowState ω δ kw 0 0 lam (fun _ ↦ 0) ξ = 0 := by simp [stabilizedFluidFlowState]

/-- Under `proportionalBeta`, the nonlocal moment term in `solidStabForceState` cancels identically
by `integral_vecMulVec_nonuniformDefState_eq_zero`. -/
theorem solidStabForceState_proportionalBeta {d : ℕ} (G C : ℝ)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hY : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    solidStabForceState ω δ (proportionalBeta G C ω δ) Y ξ =
      ((G * C / influenceMoment ω δ) * ω ξ) • nonuniformDefState ω δ Y ξ := by
  rw [solidStabForceState_def]
  have hpt : (fun ζ : EuclideanSpace ℝ (Fin d) ↦
      proportionalBeta G C ω δ ζ • Matrix.vecMulVec (nonuniformDefState ω δ Y ζ) ζ) =
      fun ζ ↦ (G * C / influenceMoment ω δ) •
        (ω ζ • Matrix.vecMulVec (nonuniformDefState ω δ Y ζ) ζ) := by
    ext ζ i j; simp [proportionalBeta, mul_assoc]
  rw [hpt, integral_smul, integral_vecMulVec_nonuniformDefState_eq_zero hK hY hK_int]
  simp [proportionalBeta]

/-- Simplified proportional form $\overline{\underline{\boldsymbol{T}}} = \underline{\omega}\left(
J \overline{\boldsymbol{\sigma}} \widetilde{\boldsymbol{F}}^{-\mathsf{T}} \boldsymbol{K}^{-1}
\boldsymbol{\xi} + \frac{G C}{\omega_0} \underline{\boldsymbol{\mathcal{R}}}^s\right)$ of the
stabilized effective force state. -/
theorem stabilizedEffectiveForceState_proportionalBeta {d : ℕ} (G C : ℝ)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (σBar Ftilde : Matrix (Fin d) (Fin d) ℝ)
    {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hY : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    stabilizedEffectiveForceState ω δ σBar Ftilde (proportionalBeta G C ω δ) Y ξ =
      ω ξ • (WithLp.toLp 2
        ((Ftilde.det • (σBar * (Ftilde⁻¹)ᵀ * (shapeTensor ω δ)⁻¹)).mulVec ξ.ofLp) +
        (G * C / influenceMoment ω δ) • nonuniformDefState ω δ Y ξ) := by
  rw [stabilizedEffectiveForceState_def, correspondenceEffectiveForceState_def,
    solidStabForceState_proportionalBeta G C hK hY hK_int, smul_add, smul_smul, mul_comm]

/-- Under `proportionalLambda`, the nonlocal moment term in `fluidStabFlowState` cancels
identically by `integral_nonuniformPotentialState_eq_zero`. -/
theorem fluidStabFlowState_proportionalLambda {d : ℕ} (G Kp : ℝ)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hΦ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fluidStabFlowState ω δ (proportionalLambda G Kp ω δ) Φ ξ =
      (G * Kp / influenceMoment ω δ) * ω ξ * nonuniformPotentialState ω δ Φ ξ := by
  rw [fluidStabFlowState_def]
  have hpt : (fun ζ : EuclideanSpace ℝ (Fin d) ↦
      (proportionalLambda G Kp ω δ ζ * nonuniformPotentialState ω δ Φ ζ) • ζ) =
      fun ζ ↦ (G * Kp / influenceMoment ω δ) •
        ((ω ζ * nonuniformPotentialState ω δ Φ ζ) • ζ) := by
    ext ζ i; simp only [proportionalLambda, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hpt, integral_smul, integral_nonuniformPotentialState_eq_zero hK hΦ hK_int]
  simp [proportionalLambda]

/-- Simplified proportional form $\underline{\mathcal{Q}} = \underline{\omega}\left[
(\boldsymbol{q}_w - k_w \ddot{\boldsymbol{u}}) \cdot \boldsymbol{K}^{-1} \boldsymbol{\xi} +
\frac{G K_p}{\omega_0} \underline{\mathcal{R}}^w\right]$ of the stabilized fluid flow state. -/
theorem stabilizedFluidFlowState_proportionalLambda {d : ℕ} (G Kp kw : ℝ)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (qw uddot : EuclideanSpace ℝ (Fin d))
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsUnit (shapeTensor ω δ).det)
    (hΦ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    stabilizedFluidFlowState ω δ kw qw uddot (proportionalLambda G Kp ω δ) Φ ξ =
      ω ξ * (dotProduct (qw - kw • uddot).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) +
        (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ Φ ξ) := by
  rw [stabilizedFluidFlowState_def, correspondenceFluidFlowState_def,
    fluidStabFlowState_proportionalLambda G Kp hK hΦ hK_int]
  ring

/-- Stabilized multiphase correspondence linear momentum balance at material point $\boldsymbol{x}$
under proportional solid stabilization weight $\underline{\beta} = \frac{G C}{\omega_0}
\underline{\omega}$. -/
def SatisfiesMomentumBalanceStabilized {d : ℕ} (G C : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ ρ : ℝ) (σBar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ((correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ +
          ((G * C / influenceMoment ω δ) * ω ξ) • nonuniformDefState ω δ (Y x) ξ) -
        (correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ) +
          ((G * C / influenceMoment ω δ) * ω (-ξ)) • nonuniformDefState ω δ (Y (x + ξ)) (-ξ)))) +
    ρ • g = ρ • uddot x

/-- Unfolding identity for `SatisfiesMomentumBalanceStabilized`. -/
theorem satisfiesMomentumBalanceStabilized_def {d : ℕ} (G C : ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ ρ : ℝ)
    (σBar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMomentumBalanceStabilized G C ω δ ρ σBar pw Ftilde Y g uddot x ↔
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ((correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ +
              ((G * C / influenceMoment ω δ) * ω ξ) • nonuniformDefState ω δ (Y x) ξ) -
            (correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ) +
              ((G * C / influenceMoment ω δ) * ω (-ξ)) •
                nonuniformDefState ω δ (Y (x + ξ)) (-ξ)))) +
        ρ • g = ρ • uddot x := Iff.rfl

/-- Simp characterization of `SatisfiesMomentumBalanceStabilized`. -/
@[simp, grind =]
theorem satisfiesMomentumBalanceStabilized_iff {d : ℕ} (G C : ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ ρ : ℝ)
    (σBar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMomentumBalanceStabilized G C ω δ ρ σBar pw Ftilde Y g uddot x ↔
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ((correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ +
              ((G * C / influenceMoment ω δ) * ω ξ) • nonuniformDefState ω δ (Y x) ξ) -
            (correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ) +
              ((G * C / influenceMoment ω δ) * ω (-ξ)) •
                nonuniformDefState ω δ (Y (x + ξ)) (-ξ)))) +
        ρ • g = ρ • uddot x := Iff.rfl

/-- When $\underline{\omega} \equiv 1$ on $B(\boldsymbol{0}, \delta)$, the scalar weight factor on
$\frac{G C}{\omega_0} \underline{\boldsymbol{\mathcal{R}}}^s$ in
`SatisfiesMomentumBalanceStabilized` simplifies to $1$. -/
theorem satisfiesMomentumBalanceStabilized_iff_of_unit_weight {d : ℕ} (G C : ℝ)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ ρ : ℝ}
    (hω : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ = 1)
    (σBar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (pw : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMomentumBalanceStabilized G C ω δ ρ σBar pw Ftilde Y g uddot x ↔
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ((correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ +
              (G * C / influenceMoment ω δ) • nonuniformDefState ω δ (Y x) ξ) -
            (correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ) +
              (G * C / influenceMoment ω δ) • nonuniformDefState ω δ (Y (x + ξ)) (-ξ)))) +
        ρ • g = ρ • uddot x := by
  have hcongr : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ((correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ +
          ((G * C / influenceMoment ω δ) * ω ξ) • nonuniformDefState ω δ (Y x) ξ) -
        (correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ) +
          ((G * C / influenceMoment ω δ) * ω (-ξ)) • nonuniformDefState ω δ (Y (x + ξ)) (-ξ)))) =
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ((correspondenceTotalForceState ω δ (σBar x) (pw x) (Ftilde x) ξ +
          (G * C / influenceMoment ω δ) • nonuniformDefState ω δ (Y x) ξ) -
        (correspondenceTotalForceState ω δ (σBar (x + ξ)) (pw (x + ξ)) (Ftilde (x + ξ)) (-ξ) +
          (G * C / influenceMoment ω δ) • nonuniformDefState ω δ (Y (x + ξ)) (-ξ))) :=
    setIntegral_congr_fun measurableSet_ball fun ξ hξ ↦ by
      have hneg : -ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
        simpa [mem_ball, dist_eq_norm] using hξ
      rw [hω ξ hξ, hω (-ξ) hneg, mul_one]
  rw [satisfiesMomentumBalanceStabilized_def, hcongr]

/-- Stabilized multiphase correspondence fluid mass balance at material point $\boldsymbol{x}$ under
proportional fluid stabilization weight $\underline{\lambda} = \frac{G K_p}{\omega_0}
\underline{\omega}$. -/
def SatisfiesMassBalanceStabilized {d : ℕ} (G Kp : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ φ Kw kw : ℝ) (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (udot qw uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (φ / Kw) * pdot x + correspondenceVelDiv ω δ udot x +
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      (ω ξ * (dotProduct (qw x - kw • uddot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) +
          (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ x) ξ) -
        ω (-ξ) * (dotProduct (qw (x + ξ) - kw • uddot (x + ξ)).ofLp
            ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp) +
          (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ (x + ξ)) (-ξ)))) = 0

/-- Unfolding identity for `SatisfiesMassBalanceStabilized`. -/
theorem satisfiesMassBalanceStabilized_def {d : ℕ} (G Kp : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ φ Kw kw : ℝ) (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (udot qw uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMassBalanceStabilized G Kp ω δ φ Kw kw pdot udot qw uddot Φ x ↔
      (φ / Kw) * pdot x + correspondenceVelDiv ω δ udot x +
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          (ω ξ * (dotProduct (qw x - kw • uddot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) +
              (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ x) ξ) -
            ω (-ξ) * (dotProduct (qw (x + ξ) - kw • uddot (x + ξ)).ofLp
                ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp) +
              (G * Kp / influenceMoment ω δ) *
                nonuniformPotentialState ω δ (Φ (x + ξ)) (-ξ)))) = 0 := Iff.rfl

/-- Simp characterization of `SatisfiesMassBalanceStabilized`. -/
@[simp, grind =]
theorem satisfiesMassBalanceStabilized_iff {d : ℕ} (G Kp : ℝ) (ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ φ Kw kw : ℝ) (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (udot qw uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMassBalanceStabilized G Kp ω δ φ Kw kw pdot udot qw uddot Φ x ↔
      (φ / Kw) * pdot x + correspondenceVelDiv ω δ udot x +
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          (ω ξ * (dotProduct (qw x - kw • uddot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) +
              (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ x) ξ) -
            ω (-ξ) * (dotProduct (qw (x + ξ) - kw • uddot (x + ξ)).ofLp
                ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp) +
              (G * Kp / influenceMoment ω δ) *
                nonuniformPotentialState ω δ (Φ (x + ξ)) (-ξ)))) = 0 := Iff.rfl

/-- Unit-weight ($\underline{\omega} \equiv 1$ on $B(\boldsymbol{0}, \delta)$) simplification of
`SatisfiesMassBalanceStabilized`. -/
theorem satisfiesMassBalanceStabilized_iff_of_unit_weight {d : ℕ} (G Kp : ℝ)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ φ Kw kw : ℝ}
    (hω : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ = 1)
    (pdot : EuclideanSpace ℝ (Fin d) → ℝ)
    (udot qw uddot : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesMassBalanceStabilized G Kp ω δ φ Kw kw pdot udot qw uddot Φ x ↔
      (φ / Kw) * pdot x + correspondenceVelDiv ω δ udot x +
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ((dotProduct (qw x - kw • uddot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) +
              (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ x) ξ) -
            (dotProduct (qw (x + ξ) - kw • uddot (x + ξ)).ofLp
                ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp) +
              (G * Kp / influenceMoment ω δ) *
                nonuniformPotentialState ω δ (Φ (x + ξ)) (-ξ)))) = 0 := by
  have hcongr : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      (ω ξ * (dotProduct (qw x - kw • uddot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) +
          (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ x) ξ) -
        ω (-ξ) * (dotProduct (qw (x + ξ) - kw • uddot (x + ξ)).ofLp
            ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp) +
          (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ (x + ξ)) (-ξ)))) =
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ((dotProduct (qw x - kw • uddot x).ofLp ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) +
          (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ x) ξ) -
        (dotProduct (qw (x + ξ) - kw • uddot (x + ξ)).ofLp
            ((shapeTensor ω δ)⁻¹.mulVec (-ξ).ofLp) +
          (G * Kp / influenceMoment ω δ) * nonuniformPotentialState ω δ (Φ (x + ξ)) (-ξ))) :=
    setIntegral_congr_fun measurableSet_ball fun ξ hξ ↦ by
      have hneg : -ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
        simpa [mem_ball, dist_eq_norm] using hξ
      rw [hω ξ hξ, hω (-ξ) hneg, one_mul, one_mul]
  rw [satisfiesMassBalanceStabilized_def, hcongr]

/-! ### Section 2.2: Sharp Quadratic Positivity & First-Variation Counterexamples -/

/-- Nonnegativity $\mathscr{W}_s(\mathrm{d}\underline{\boldsymbol{Y}}) \ge 0$ of `solidStabEnergy`
whenever $\underline{\beta} \ge 0$ on $B(\boldsymbol{0}, \delta)$. -/
theorem solidStabEnergy_nonneg {d : ℕ} {ω β : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hβ : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 ≤ β ξ)
    (dY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ solidStabEnergy ω δ β dY := by
  rw [solidStabEnergy_def]
  exact mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_ball fun ξ hξ ↦ mul_nonneg (hβ ξ hξ) (sq_nonneg _))

/-- Quadratic Euler identity $\mathscr{W}_s(\mathrm{d}\underline{\boldsymbol{Y}}) = \frac{1}{2}
\int_{B(\boldsymbol{0}, \delta)} \langle \overline{\underline{\boldsymbol{T}}}^s(\mathrm{d}
\underline{\boldsymbol{Y}})\langle\boldsymbol{\xi}\rangle, \mathrm{d}\underline{\boldsymbol{Y}}
\langle\boldsymbol{\xi}\rangle \rangle \, \mathrm{d}V_{\boldsymbol{\xi}}$. -/
theorem solidStabEnergy_eq_half_firstVariation {d : ℕ} {ω β : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {dY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hω : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hβ : ContinuousOn β (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hdY : ContinuousOn dY (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    solidStabEnergy ω δ β dY =
      (1 / 2) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ⟪solidStabForceState ω δ β dY ξ, dY ξ⟫ := by
  rw [solidStabEnergy_def, ← integral_inner_solidStabForceState hω hβ hdY hdY]
  congr 1; refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

/-- Finite energy increment from any uniform deformation state $\underline{\boldsymbol{Y}}_0\langle
\boldsymbol{\xi}\rangle = \boldsymbol{F}_0 \boldsymbol{\xi}$ equals the quadratic stabilization
energy $\mathscr{W}_s(\mathrm{d}\underline{\boldsymbol{Y}})$. -/
theorem solidStabEnergy_add_linear_sub {d : ℕ} {ω β : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {dY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hdY_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (dY ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (F₀ : Matrix (Fin d) (Fin d) ℝ) :
    solidStabEnergy ω δ β (fun ξ ↦ WithLp.toLp 2 (F₀.mulVec ξ.ofLp) + dY ξ) -
      solidStabEnergy ω δ β (fun ξ ↦ WithLp.toLp 2 (F₀.mulVec ξ.ofLp)) =
      solidStabEnergy ω δ β dY := by
  let mulLeftCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ F₀ * M, Matrix.mul_add F₀⟩, Matrix.mul_smul F₀⟩
  have hY₀_int : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ω ξ • Matrix.vecMulVec (WithLp.toLp 2 (F₀.mulVec ξ.ofLp)) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume := by
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ω ξ • Matrix.vecMulVec (WithLp.toLp 2 (F₀.mulVec ξ.ofLp)) ξ) =
        fun ξ ↦ mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
      ext ξ i j
      change ω ξ * ((F₀.mulVec ξ.ofLp) i * ξ j) = (F₀ * (ω ξ • Matrix.vecMulVec ξ ξ)) i j
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec_eq_sum]
      simp only [op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt]; exact mulLeftCLM.integrable_comp hK_int
  rw [solidStabEnergy_linear_eq_zero hK, sub_zero, solidStabEnergy_def, solidStabEnergy_def]
  congr 1; refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
  dsimp only
  rw [nonuniformDefState_add hY₀_int hdY_int, nonuniformDefState_linear_eq_zero hK, zero_add]

/-- Sharp strict-positivity characterization of `solidStabEnergy`: for continuous positive
$\underline{\beta}$ on the horizon ball and continuous $\mathrm{d}\underline{\boldsymbol{Y}}$,
$\mathscr{W}_s(\mathrm{d}\underline{\boldsymbol{Y}}) > 0$ if and only if
$\underline{\boldsymbol{\mathcal{R}}}^s(\mathrm{d}\underline{\boldsymbol{Y}})$ is nonzero somewhere
on $B(\boldsymbol{0}, \delta)$. -/
theorem solidStabEnergy_pos_iff {d : ℕ} {ω β : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {dY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ_cont : ContinuousOn β (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hβ_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < β ξ)
    (hdY_cont : ContinuousOn dY (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    0 < solidStabEnergy ω δ β dY ↔
      ∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, nonuniformDefState ω δ dY ξ ≠ 0 := by
  have hR_cont : ContinuousOn (nonuniformDefState ω δ dY)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ) :=
    hdY_cont.sub (continuous_mulVec_toLp _).continuousOn
  have hf_cont : ContinuousOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ β ξ * ‖nonuniformDefState ω δ dY ξ‖ ^ 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ) := hβ_cont.mul (hR_cont.norm.pow 2)
  have hf_int : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ β ξ * ‖nonuniformDefState ω δ dY ξ‖ ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume :=
    (hf_cont.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  rw [solidStabEnergy_def, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2),
    setIntegral_ball_pos_iff (hf_cont.mono ball_subset_closedBall) hf_int
      (fun ξ hξ ↦ mul_nonneg (hβ_pos ξ hξ).le (sq_nonneg _))]
  constructor
  · rintro ⟨ξ, hξ, hpos⟩
    refine ⟨ξ, hξ, fun hzero ↦ ?_⟩
    simp [hzero] at hpos
  · rintro ⟨ξ, hξ, hne⟩
    exact ⟨ξ, hξ, mul_pos (hβ_pos ξ hξ) (pow_pos (norm_pos_iff.mpr hne) 2)⟩

/-- Elimination of solid zero-energy modes: every continuous deformation state on
$\overline{B}(\boldsymbol{0}, \delta)$ with $\widetilde{\boldsymbol{F}}(\mathrm{d}
\underline{\boldsymbol{Y}}) = \boldsymbol{0}$ that is nonzero somewhere in $B(\boldsymbol{0},
\delta)$ has strictly positive stabilization energy $\mathscr{W}_s(\mathrm{d}
\underline{\boldsymbol{Y}}) > 0$. -/
theorem solidStabEnergy_pos_of_zeroEnergyMode {d : ℕ} {ω β : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {dY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ_cont : ContinuousOn β (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hβ_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < β ξ)
    (hdY_cont : ContinuousOn dY (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hzem : nonlocalDefGrad ω δ dY = 0)
    (hne : ∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, dY ξ ≠ 0) :
    0 < solidStabEnergy ω δ β dY := by
  rw [solidStabEnergy_pos_iff hβ_cont hβ_pos hdY_cont]
  rcases hne with ⟨ξ, hξ, hξ_ne⟩
  exact ⟨ξ, hξ, by simpa [nonuniformDefState_def, hzem] using hξ_ne⟩

/-- Nonnegativity $\mathscr{V}_s(\mathrm{d}\underline{\Phi}) \ge 0$ of `fluidStabDissipation`
whenever $\underline{\lambda} \ge 0$ on $B(\boldsymbol{0}, \delta)$. -/
theorem fluidStabDissipation_nonneg {d : ℕ} {ω lam : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hlam : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 ≤ lam ξ)
    (dΦ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ fluidStabDissipation ω δ lam dΦ := by
  rw [fluidStabDissipation_def]
  exact mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_ball fun ξ hξ ↦ mul_nonneg (hlam ξ hξ) (sq_nonneg _))

/-- Quadratic Euler identity $\mathscr{V}_s(\mathrm{d}\underline{\Phi}) = \frac{1}{2}
\int_{B(\boldsymbol{0}, \delta)} \underline{\mathcal{Q}}^s(\mathrm{d}\underline{\Phi})\langle
\boldsymbol{\xi}\rangle \, \mathrm{d}\underline{\Phi}\langle\boldsymbol{\xi}\rangle \,
\mathrm{d}V_{\boldsymbol{\xi}}$. -/
theorem fluidStabDissipation_eq_half_firstVariation {d : ℕ}
    {ω lam dΦ : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hω : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hlam : ContinuousOn lam (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hdΦ : ContinuousOn dΦ (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    fluidStabDissipation ω δ lam dΦ =
      (1 / 2) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        fluidStabFlowState ω δ lam dΦ ξ * dΦ ξ := by
  rw [fluidStabDissipation_def, ← integral_mul_fluidStabFlowState hω hlam hdΦ hdΦ]
  congr 1; refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_; ring

/-- Finite dissipation increment from any uniform fluid potential state $\underline{\Phi}_0\langle
\boldsymbol{\xi}\rangle = \langle \boldsymbol{g}_0, \boldsymbol{\xi}\rangle$ equals the quadratic
stabilization dissipation $\mathscr{V}_s(\mathrm{d}\underline{\Phi})$. -/
theorem fluidStabDissipation_add_linear_sub {d : ℕ} {ω lam dΦ : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (hK : IsUnit (shapeTensor ω δ).det)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hdΦ_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * dΦ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (g₀ : EuclideanSpace ℝ (Fin d)) :
    fluidStabDissipation ω δ lam (fun ξ ↦ ⟪g₀, ξ⟫ + dΦ ξ) -
      fluidStabDissipation ω δ lam (fun ξ ↦ ⟪g₀, ξ⟫) =
      fluidStabDissipation ω δ lam dΦ := by
  let appCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ WithLp.toLp 2 (M.mulVec g₀.ofLp)
        map_add' := fun A B ↦ by ext i; simp [Matrix.add_mulVec]
        map_smul' := fun r A ↦ by ext i; simp [Matrix.smul_mulVec] }
  have hΦ₀_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * ⟪g₀, ξ⟫) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume := by
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * ⟪g₀, ξ⟫) • ξ) =
        fun ξ ↦ appCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
      ext ξ i
      change (ω ξ * ⟪g₀, ξ⟫) * ξ i = ((ω ξ • outerVec ξ ξ).mulVec g₀.ofLp) i
      rw [Matrix.smul_mulVec, outerVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]; simp [mul_assoc]
    rw [hpt]; exact appCLM.integrable_comp hK_int
  rw [fluidStabDissipation_linear_eq_zero hK, sub_zero, fluidStabDissipation_def,
    fluidStabDissipation_def]
  congr 1; refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
  rw [nonuniformPotentialState_add hΦ₀_int hdΦ_int, nonuniformPotentialState_linear_eq_zero hK,
    zero_add]

/-- Sharp strict-positivity characterization of `fluidStabDissipation`: for continuous positive
$\underline{\lambda}$ on the horizon ball and continuous $\mathrm{d}\underline{\Phi}$,
$\mathscr{V}_s(\mathrm{d}\underline{\Phi}) > 0$ if and only if
$\underline{\mathcal{R}}^w(\mathrm{d}\underline{\Phi})$ is nonzero somewhere on
$B(\boldsymbol{0}, \delta)$. -/
theorem fluidStabDissipation_pos_iff {d : ℕ} {ω lam dΦ : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hlam_cont : ContinuousOn lam (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hlam_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < lam ξ)
    (hdΦ_cont : ContinuousOn dΦ (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    0 < fluidStabDissipation ω δ lam dΦ ↔
      ∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, nonuniformPotentialState ω δ dΦ ξ ≠ 0 := by
  have hR_cont : ContinuousOn (nonuniformPotentialState ω δ dΦ)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ) :=
    hdΦ_cont.sub (continuous_const.inner continuous_id).continuousOn
  have hf_cont : ContinuousOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ lam ξ * (nonuniformPotentialState ω δ dΦ ξ) ^ 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ) := hlam_cont.mul (hR_cont.pow 2)
  have hf_int : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ lam ξ * (nonuniformPotentialState ω δ dΦ ξ) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume :=
    (hf_cont.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  rw [fluidStabDissipation_def, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2),
    setIntegral_ball_pos_iff (hf_cont.mono ball_subset_closedBall) hf_int
      (fun ξ hξ ↦ mul_nonneg (hlam_pos ξ hξ).le (sq_nonneg _))]
  constructor
  · rintro ⟨ξ, hξ, hpos⟩
    refine ⟨ξ, hξ, fun hzero ↦ ?_⟩
    simp [hzero] at hpos
  · rintro ⟨ξ, hξ, hne⟩
    exact ⟨ξ, hξ, mul_pos (hlam_pos ξ hξ) (sq_pos_of_ne_zero hne)⟩

/-- Elimination of fluid zero-energy modes: every continuous potential state on
$\overline{B}(\boldsymbol{0}, \delta)$ with $\widetilde{\boldsymbol{\nabla}\Phi}(\mathrm{d}
\underline{\Phi}) = \boldsymbol{0}$ that is nonzero somewhere in $B(\boldsymbol{0}, \delta)$ has
strictly positive stabilization dissipation $\mathscr{V}_s(\mathrm{d}\underline{\Phi}) > 0$. -/
theorem fluidStabDissipation_pos_of_zeroEnergyMode {d : ℕ} {ω lam dΦ : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (hlam_cont : ContinuousOn lam (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hlam_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < lam ξ)
    (hdΦ_cont : ContinuousOn dΦ (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hzem : nonlocalPressGrad ω δ dΦ = 0)
    (hne : ∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, dΦ ξ ≠ 0) :
    0 < fluidStabDissipation ω δ lam dΦ := by
  rw [fluidStabDissipation_pos_iff hlam_cont hlam_pos hdΦ_cont]
  rcases hne with ⟨ξ, hξ, hξ_ne⟩
  exact ⟨ξ, hξ, by simpa [nonuniformPotentialState_def, hzem] using hξ_ne⟩

/-- Three-dimensional counterexample on $B(\boldsymbol{0}, 1) \subset \mathbb{R}^3$ with unit
influence weight $\omega \equiv 1$, $G = 1$, $C > 0$, and positive proportional weight
$\underline{\beta} = \frac{G C}{\omega_0} \underline{\omega} > 0$: (1) at the undeformed uniform
state $\underline{\boldsymbol{Y}}_0(\boldsymbol{\xi}) = \boldsymbol{\xi}$, the linear first
variation $\mathrm{d}\mathscr{W}_s$ vanishes identically for every increment; (2) at a smooth
nonuniform state $\underline{\boldsymbol{Y}}_1$ along increment $-\underline{\boldsymbol{Y}}_1$,
$\mathrm{d}\mathscr{W}_s < 0$; and (3) even the quadratic functional $\mathscr{W}_s$ vanishes on a
nonzero linear deformation increment. -/
theorem exists_solidStabFirstVariation_nonpos_fin_three {C : ℝ} (hC : 0 < C) :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let β : EuclideanSpace ℝ (Fin 3) → ℝ := proportionalBeta 1 C ω 1
    let Y₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
    (∀ ξ, 0 < β ξ) ∧ (shapeTensor ω 1).PosDef ∧
      (∃ dY : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Continuous dY ∧ (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, dY ξ ≠ 0) ∧
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪solidStabForceState ω 1 β Y₀ ξ, dY ξ⟫) = 0 ∧
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪solidStabForceState ω 1 β dY ξ, -dY ξ⟫) < 0) ∧
      (∃ dY_lin : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Continuous dY_lin ∧ (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, dY_lin ξ ≠ 0) ∧
        solidStabEnergy ω 1 β dY_lin = 0) := by
  intro ω β Y₀
  have hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := continuousOn_const
  have hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, 0 < ω ξ := fun _ _ ↦ zero_lt_one
  have hω₀ : 0 < influenceMoment ω 1 := influenceMoment_pos zero_lt_one hω_cont hω_pos
  have hβ_pos : ∀ ξ, 0 < β ξ := fun ξ ↦ proportionalBeta_pos zero_lt_one hC hω₀ zero_lt_one
  have hβ_cont : ContinuousOn β (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      (1 * C / influenceMoment ω 1) * 1) (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have hpd : (shapeTensor ω 1).PosDef := posDef_shapeTensor zero_lt_one hω_cont hω_pos
  have hK : IsUnit (shapeTensor ω 1).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  obtain ⟨dY, hdY_cont, _, hdY_ne, hdY_zem⟩ :=
    exists_solid_zeroEnergyMode_fin_three (ω := ω) zero_lt_one (fun _ _ ↦ rfl)
  refine ⟨hβ_pos, hpd, ⟨dY, hdY_cont, hdY_ne, ?_, ?_⟩, ⟨Y₀, continuous_id, ?_, ?_⟩⟩
  · have hY₀_eq : Y₀ = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec ξ.ofLp) := by
      ext ξ i; simp [Y₀]
    have hzero : ∀ ξ : EuclideanSpace ℝ (Fin 3), solidStabForceState ω 1 β Y₀ ξ = 0 := fun ξ ↦ by
      rw [hY₀_eq]; exact solidStabForceState_linear_eq_zero hK β 1 ξ
    simp [hzero]
  · have hpos := solidStabEnergy_pos_of_zeroEnergyMode hβ_cont (fun ξ _ ↦ hβ_pos ξ)
      hdY_cont.continuousOn hdY_zem hdY_ne
    rw [solidStabEnergy_eq_half_firstVariation hω_cont hβ_cont hdY_cont.continuousOn] at hpos
    have hneg_int : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪solidStabForceState ω 1 β dY ξ, -dY ξ⟫) =
      -(∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪solidStabForceState ω 1 β dY ξ, dY ξ⟫) := by
      simp_rw [inner_neg_right, integral_neg]
    rw [hneg_int]; linarith
  · let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    refine ⟨(1 / 2 : ℝ) • e₀, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one]; norm_num
    · intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp [Y₀, e₀] at h1
  · have hY₀_eq : Y₀ = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec ξ.ofLp) := by
      ext ξ i; simp [Y₀]
    rw [hY₀_eq]; exact solidStabEnergy_linear_eq_zero hK β 1

/-- Three-dimensional counterexample on $B(\boldsymbol{0}, 1) \subset \mathbb{R}^3$ with unit
influence weight $\omega \equiv 1$, $G = 1$, $K_p > 0$, and positive proportional weight
$\underline{\lambda} = \frac{G K_p}{\omega_0} \underline{\omega} > 0$: (1) at a uniform potential
state $\underline{\Phi}_0$, the linear first variation $\mathrm{d}\mathscr{V}_s$ vanishes
identically; (2) at a smooth nonuniform state $\underline{\Phi}_1$ along increment
$-\underline{\Phi}_1$, $\mathrm{d}\mathscr{V}_s < 0$; and (3) the quadratic dissipation
$\mathscr{V}_s$ vanishes on a nonzero linear potential increment. -/
theorem exists_fluidStabFirstVariation_nonpos_fin_three {Kp : ℝ} (hKp : 0 < Kp) :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let lam : EuclideanSpace ℝ (Fin 3) → ℝ := proportionalLambda 1 Kp ω 1
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let Φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦ ⟪e₀, ξ⟫
    (∀ ξ, 0 < lam ξ) ∧ (shapeTensor ω 1).PosDef ∧
      (∃ dΦ : EuclideanSpace ℝ (Fin 3) → ℝ,
        Continuous dΦ ∧ (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, dΦ ξ ≠ 0) ∧
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          fluidStabFlowState ω 1 lam Φ₀ ξ * dΦ ξ) = 0 ∧
        (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          fluidStabFlowState ω 1 lam dΦ ξ * (-dΦ ξ)) < 0) ∧
      (∃ dΦ_lin : EuclideanSpace ℝ (Fin 3) → ℝ,
        Continuous dΦ_lin ∧ (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, dΦ_lin ξ ≠ 0) ∧
        fluidStabDissipation ω 1 lam dΦ_lin = 0) := by
  intro ω lam e₀ Φ₀
  have hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := continuousOn_const
  have hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, 0 < ω ξ := fun _ _ ↦ zero_lt_one
  have hω₀ : 0 < influenceMoment ω 1 := influenceMoment_pos zero_lt_one hω_cont hω_pos
  have hlam_pos : ∀ ξ, 0 < lam ξ := fun ξ ↦ proportionalLambda_pos zero_lt_one hKp hω₀ zero_lt_one
  have hlam_cont : ContinuousOn lam (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      (1 * Kp / influenceMoment ω 1) * 1) (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have hpd : (shapeTensor ω 1).PosDef := posDef_shapeTensor zero_lt_one hω_cont hω_pos
  have hK : IsUnit (shapeTensor ω 1).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  obtain ⟨dΦ, hdΦ_cont, _, hdΦ_ne, hdΦ_zem⟩ :=
    exists_fluid_zeroEnergyMode_fin_three (ω := ω) zero_lt_one (fun _ _ ↦ rfl)
  refine ⟨hlam_pos, hpd, ⟨dΦ, hdΦ_cont, hdΦ_ne, ?_, ?_⟩,
    ⟨Φ₀, continuous_const.inner continuous_id, ?_, fluidStabDissipation_linear_eq_zero hK lam e₀⟩⟩
  · simp [Φ₀, fluidStabFlowState_linear_eq_zero hK]
  · have hpos := fluidStabDissipation_pos_of_zeroEnergyMode hlam_cont (fun ξ _ ↦ hlam_pos ξ)
      hdΦ_cont.continuousOn hdΦ_zem hdΦ_ne
    rw [fluidStabDissipation_eq_half_firstVariation hω_cont hlam_cont hdΦ_cont.continuousOn] at hpos
    have hneg_int : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        fluidStabFlowState ω 1 lam dΦ ξ * (-dΦ ξ)) =
      -(∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        fluidStabFlowState ω 1 lam dΦ ξ * dΦ ξ) := by
      simp_rw [mul_neg, integral_neg]
    rw [hneg_int]; linarith
  · refine ⟨(1 / 2 : ℝ) • e₀, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one]; norm_num
    · dsimp only [Φ₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖e₀‖ = 1 by simp [e₀]]; norm_num

end Papers.arxiv_2103_12259

end
