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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_12259.KinematicsBase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Nonuniform States, Two-Phase Stabilization, and Variations

Formalizes under standard Lean axioms the core nonuniform state decompositions, zero-energy
modes, stabilization strain/dissipation energies, and first-variation adjoint formulas from
Section 2.2 of Shashank Menon and Xiaoyu Song, *A stabilized computational nonlocal poromechanics
model for dynamic analysis of saturated porous media* (`arXiv:2103.12259v1`).

## Main declarations

- **Nonuniform states & zero-energy modes**: `nonuniformDefState`, `nonuniformPotentialState`,
  `integral_vecMulVec_nonuniformDefState_eq_zero`, `nonlocalDefGrad_nonuniformDefState_eq_zero`,
  `integral_nonuniformPotentialState_eq_zero`, `nonlocalPressGrad_nonuniformPotentialState_eq_zero`,
  `weightedInner_nonuniformDefState_linear_eq_zero`,
  `weightedInner_nonuniformPotentialState_linear_eq_zero`, `exists_solid_zeroEnergyMode_fin_three`,
  `exists_fluid_zeroEnergyMode_fin_three`.
- **Stabilization energies, variations & force/flow states**: `solidStoredEnergy`,
  `solidStabEnergy`, `solidStabForceState`, `integral_inner_solidStabForceState`,
  `hasDerivAt_solidStabEnergy`, `fluidTotalDissipation`, `fluidStabDissipation`,
  `fluidStabFlowState`, `integral_mul_fluidStabFlowState`, `hasDerivAt_fluidStabDissipation`.

## Source correspondence

- Section 2.2, `\label{nonuniform_deformation_state}`–`\label{non_uniform_fluid_potential_gradient}`
  (lines 153–178): `nonuniformDefState`, `nonuniformPotentialState`,
  `nonlocalDefGrad_nonuniformDefState_eq_zero`,
  `nonlocalPressGrad_nonuniformPotentialState_eq_zero`.
- Section 2.2, `\label{solid_stored_energy}`–`\label{fluid_flow_state_stabilized_term}`
  (lines 180–241): `solidStoredEnergy`, `solidStabEnergy`, `solidStabForceState`,
  `hasDerivAt_solidStabEnergy`, `fluidTotalDissipation`, `fluidStabDissipation`,
  `fluidStabFlowState`, `hasDerivAt_fluidStabDissipation`.

## Formalization Notes

See `Papers.arxiv-2103.12259.NonlocalKinematics` for the Section 2.2 first-variation sign notes
and unit-weight simplification remarks.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

private local instance {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) := matrixContinuousENorm

/-! ### Section 2.2: Nonuniform States & Zero-Energy Mode Annihilation -/

/-- Nonuniform part $\underline{\boldsymbol{\mathcal{R}}}^s\langle\boldsymbol{\xi}\rangle =
\underline{\boldsymbol{Y}}\langle\boldsymbol{\xi}\rangle - \widetilde{\boldsymbol{F}}
\boldsymbol{\xi}$ of a solid deformation state. -/
def nonuniformDefState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Y ξ - WithLp.toLp 2 ((nonlocalDefGrad ω δ Y).mulVec ξ.ofLp)

/-- Unfolding identity for `nonuniformDefState`. -/
theorem nonuniformDefState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformDefState ω δ Y ξ = Y ξ - WithLp.toLp 2 ((nonlocalDefGrad ω δ Y).mulVec ξ.ofLp) := rfl

/-- Zero deformation state gives zero `nonuniformDefState`. -/
@[simp, grind =]
theorem nonuniformDefState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : nonuniformDefState ω δ (fun _ ↦ 0) ξ = 0 := by
  simp [nonuniformDefState]

/-- Scalar homogeneity of `nonuniformDefState`. -/
theorem nonuniformDefState_smul {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ c : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformDefState ω δ (fun ζ ↦ c • Y ζ) ξ = c • nonuniformDefState ω δ Y ξ := by
  rw [nonuniformDefState_def, nonuniformDefState_def, nonlocalDefGrad_smul, Matrix.smul_mulVec]
  ext i; simp [mul_sub]

/-- Negation equivariance of `nonuniformDefState`. -/
theorem nonuniformDefState_neg {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformDefState ω δ (fun ζ ↦ -Y ζ) ξ = -nonuniformDefState ω δ Y ξ := by
  simpa using nonuniformDefState_smul ω δ (-1) Y ξ

/-- Additivity of `nonuniformDefState` for integrable deformation moments. -/
theorem nonuniformDefState_add {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Y₁ Y₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY₁ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y₁ ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hY₂ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y₂ ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformDefState ω δ (fun ζ ↦ Y₁ ζ + Y₂ ζ) ξ =
      nonuniformDefState ω δ Y₁ ξ + nonuniformDefState ω δ Y₂ ξ := by
  rw [nonuniformDefState_def, nonuniformDefState_def, nonuniformDefState_def,
    nonlocalDefGrad_add hY₁ hY₂, Matrix.add_mulVec]; ext i; simp; ring

/-- Uniform linear deformation states have zero `nonuniformDefState` when $\boldsymbol{K}$ is
invertible. -/
theorem nonuniformDefState_linear_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (F₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformDefState ω δ (fun ζ ↦ WithLp.toLp 2 (F₀.mulVec ζ.ofLp)) ξ = 0 := by
  rw [nonuniformDefState_def, nonlocalDefGrad_linear hK, sub_self]

/-- Nonuniform part $\underline{\mathcal{R}}^w\langle\boldsymbol{\xi}\rangle =
\underline{\Phi}\langle\boldsymbol{\xi}\rangle - \langle\widetilde{\boldsymbol{\nabla}\Phi},
\boldsymbol{\xi}\rangle$ of a fluid potential state. -/
def nonuniformPotentialState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ ξ - ⟪nonlocalPressGrad ω δ Φ, ξ⟫

/-- Unfolding identity for `nonuniformPotentialState`. -/
theorem nonuniformPotentialState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformPotentialState ω δ Φ ξ = Φ ξ - ⟪nonlocalPressGrad ω δ Φ, ξ⟫ := rfl

/-- Zero potential state gives zero `nonuniformPotentialState`. -/
@[simp, grind =]
theorem nonuniformPotentialState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : nonuniformPotentialState ω δ (fun _ ↦ 0) ξ = 0 := by
  simp [nonuniformPotentialState]

/-- Scalar homogeneity of `nonuniformPotentialState`. -/
theorem nonuniformPotentialState_smul {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ c : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformPotentialState ω δ (fun ζ ↦ c * Φ ζ) ξ = c * nonuniformPotentialState ω δ Φ ξ := by
  rw [nonuniformPotentialState_def, nonuniformPotentialState_def, nonlocalPressGrad_smul,
    inner_smul_left, RCLike.conj_to_real]; ring

/-- Negation equivariance of `nonuniformPotentialState`. -/
theorem nonuniformPotentialState_neg {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformPotentialState ω δ (fun ζ ↦ -Φ ζ) ξ = -nonuniformPotentialState ω δ Φ ξ := by
  simpa using nonuniformPotentialState_smul ω δ (-1) Φ ξ

/-- Additivity of `nonuniformPotentialState` for integrable potential moments. -/
theorem nonuniformPotentialState_add {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ₁ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ₁ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hΦ₂ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ₂ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformPotentialState ω δ (fun ζ ↦ Φ₁ ζ + Φ₂ ζ) ξ =
      nonuniformPotentialState ω δ Φ₁ ξ + nonuniformPotentialState ω δ Φ₂ ξ := by
  rw [nonuniformPotentialState_def, nonuniformPotentialState_def, nonuniformPotentialState_def,
    nonlocalPressGrad_add hΦ₁ hΦ₂, inner_add_left]; ring

/-- Uniform linear potential states have zero `nonuniformPotentialState` when $\boldsymbol{K}$ is
invertible. -/
theorem nonuniformPotentialState_linear_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (g₀ : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    nonuniformPotentialState ω δ (fun ζ ↦ ⟪g₀, ζ⟫) ξ = 0 := by
  rw [nonuniformPotentialState_def, nonlocalPressGrad_linear hK, sub_self]

/-- Integrability of the nonuniform solid deformation first moment on $B(\boldsymbol{0}, \delta)$.
-/
theorem integrableOn_vecMulVec_nonuniformDefState {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (nonuniformDefState ω δ Y ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume := by
  let F := nonlocalDefGrad ω δ Y
  let mulLeftCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ F * M, Matrix.mul_add F⟩, Matrix.mul_smul F⟩
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ω ξ • Matrix.vecMulVec (nonuniformDefState ω δ Y ξ) ξ) =
      fun ξ ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ - mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
    ext ξ i j
    change ω ξ * ((Y ξ i - (F.mulVec ξ.ofLp) i) * ξ j) =
      ω ξ * (Y ξ i * ξ j) - (F * (ω ξ • Matrix.vecMulVec ξ ξ)) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpt]; exact hY.sub (mulLeftCLM.integrable_comp hK_int)

/-- Vanishing first moment $\int_{B(\boldsymbol{0}, \delta)} \underline{\omega}
\underline{\boldsymbol{\mathcal{R}}}^s \otimes \boldsymbol{\xi} \, \mathrm{d}V_{\boldsymbol{\xi}} =
\boldsymbol{0}$ of the nonuniform solid deformation state. -/
theorem integral_vecMulVec_nonuniformDefState_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hY : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ω ξ • Matrix.vecMulVec (nonuniformDefState ω δ Y ξ) ξ) = 0 := by
  let F := nonlocalDefGrad ω δ Y
  let mulLeftCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ F * M, Matrix.mul_add F⟩, Matrix.mul_smul F⟩
  have hcomp : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ)) = F * shapeTensor ω δ :=
    mulLeftCLM.integral_comp_comm hK_int
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ω ξ • Matrix.vecMulVec (nonuniformDefState ω δ Y ξ) ξ) =
      fun ξ ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ - mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
    ext ξ i j
    change ω ξ * ((Y ξ i - (F.mulVec ξ.ofLp) i) * ξ j) =
      ω ξ * (Y ξ i * ξ j) - (F * (ω ξ • Matrix.vecMulVec ξ ξ)) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsub : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      (ω ξ • Matrix.vecMulVec (Y ξ) ξ - mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ))) =
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec (Y ξ) ξ) -
        ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, mulLeftCLM (ω ξ • Matrix.vecMulVec ξ ξ) :=
    integral_sub hY (mulLeftCLM.integrable_comp hK_int)
  rw [hpt, hsub, hcomp]
  change (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec (Y ξ) ξ) -
    ((∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec (Y ξ) ξ) *
      (shapeTensor ω δ)⁻¹) * shapeTensor ω δ = 0
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hK, Matrix.mul_one, sub_self]

/-- Zero nonlocal deformation gradient $\widetilde{\boldsymbol{F}}(\underline{\boldsymbol{
\mathcal{R}}}^s) = \boldsymbol{0}$ of the nonuniform solid deformation state. -/
theorem nonlocalDefGrad_nonuniformDefState_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hY : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    nonlocalDefGrad ω δ (nonuniformDefState ω δ Y) = 0 := by
  rw [nonlocalDefGrad_def, integral_vecMulVec_nonuniformDefState_eq_zero hK hY hK_int,
    Matrix.zero_mul]

/-- Integrability of the nonuniform fluid potential first moment on $B(\boldsymbol{0}, \delta)$. -/
theorem integrableOn_nonuniformPotentialState {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume := by
  let g := nonlocalPressGrad ω δ Φ
  let appCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ WithLp.toLp 2 (M.mulVec g.ofLp)
        map_add' := fun A B ↦ by ext i; simp [Matrix.add_mulVec]
        map_smul' := fun r A ↦ by ext i; simp [Matrix.smul_mulVec] }
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ) =
      fun ξ ↦ (ω ξ * Φ ξ) • ξ - appCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
    ext ξ i
    change (ω ξ * (Φ ξ - ⟪g, ξ⟫)) * ξ i =
      (ω ξ * Φ ξ) * ξ i - ((ω ξ • outerVec ξ ξ).mulVec g.ofLp) i
    rw [Matrix.smul_mulVec, outerVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt]; exact hΦ.sub (appCLM.integrable_comp hK_int)

/-- Vanishing first moment $\int_{B(\boldsymbol{0}, \delta)} \underline{\omega}
\underline{\mathcal{R}}^w \boldsymbol{\xi} \, \mathrm{d}V_{\boldsymbol{\xi}} = \boldsymbol{0}$ of
the nonuniform fluid potential state. -/
theorem integral_nonuniformPotentialState_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hΦ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      (ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ) = 0 := by
  let g := nonlocalPressGrad ω δ Φ
  let appCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ WithLp.toLp 2 (M.mulVec g.ofLp)
        map_add' := fun A B ↦ by ext i; simp [Matrix.add_mulVec]
        map_smul' := fun r A ↦ by ext i; simp [Matrix.smul_mulVec] }
  have hcomp : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      appCLM (ω ξ • Matrix.vecMulVec ξ ξ)) =
      WithLp.toLp 2 ((shapeTensor ω δ).mulVec g.ofLp) :=
    appCLM.integral_comp_comm hK_int
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ) =
      fun ξ ↦ (ω ξ * Φ ξ) • ξ - appCLM (ω ξ • Matrix.vecMulVec ξ ξ) := by
    ext ξ i
    change (ω ξ * (Φ ξ - ⟪g, ξ⟫)) * ξ i =
      (ω ξ * Φ ξ) * ξ i - ((ω ξ • outerVec ξ ξ).mulVec g.ofLp) i
    rw [Matrix.smul_mulVec, outerVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsub : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ((ω ξ * Φ ξ) • ξ - appCLM (ω ξ • Matrix.vecMulVec ξ ξ))) =
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (ω ξ * Φ ξ) • ξ) -
        ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, appCLM (ω ξ • Matrix.vecMulVec ξ ξ) :=
    integral_sub hΦ (appCLM.integrable_comp hK_int)
  rw [hpt, hsub, hcomp]
  change (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (ω ξ * Φ ξ) • ξ) -
    WithLp.toLp 2 ((shapeTensor ω δ).mulVec ((shapeTensor ω δ)⁻¹.mulVec
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (ω ξ * Φ ξ) • ξ).ofLp)) = 0
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec, WithLp.toLp_ofLp,
    sub_self]

/-- Zero nonlocal pressure gradient $\widetilde{\boldsymbol{\nabla}\mathcal{R}}^w = \boldsymbol{0}$
of the nonuniform fluid potential state. -/
theorem nonlocalPressGrad_nonuniformPotentialState_eq_zero {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hΦ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) :
    nonlocalPressGrad ω δ (nonuniformPotentialState ω δ Φ) = 0 := by
  rw [nonlocalPressGrad_def, integral_nonuniformPotentialState_eq_zero hK hΦ hK_int]; simp

/-- Weighted $L^2$ orthogonality between `nonuniformDefState ω δ Y` and every linear deformation
state $\boldsymbol{\xi} \mapsto \boldsymbol{F}_0 \boldsymbol{\xi}$ on $B(\boldsymbol{0}, \delta)$.
-/
theorem weightedInner_nonuniformDefState_linear_eq_zero {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hY : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) (F₀ : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ω ξ * ⟪nonuniformDefState ω δ Y ξ, WithLp.toLp 2 (F₀.mulVec ξ.ofLp)⟫) = 0 := by
  let pairCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ ∑ i : Fin d, ∑ j : Fin d, F₀ i j * M i j
        map_add' := fun M₁ M₂ ↦ by simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r M ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  have hcomp : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      pairCLM (ω ξ • Matrix.vecMulVec (nonuniformDefState ω δ Y ξ) ξ)) =
      pairCLM (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ω ξ • Matrix.vecMulVec (nonuniformDefState ω δ Y ξ) ξ) :=
    pairCLM.integral_comp_comm (integrableOn_vecMulVec_nonuniformDefState hY hK_int)
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ω ξ * ⟪nonuniformDefState ω δ Y ξ, WithLp.toLp 2 (F₀.mulVec ξ.ofLp)⟫) =
      fun ξ ↦ pairCLM (ω ξ • Matrix.vecMulVec (nonuniformDefState ω δ Y ξ) ξ) := by
    ext ξ
    change ω ξ * ∑ i : Fin d, (∑ j : Fin d, F₀ i j * ξ j) * nonuniformDefState ω δ Y ξ i =
      ∑ i : Fin d, ∑ j : Fin d, F₀ i j * (ω ξ * (nonuniformDefState ω δ Y ξ i * ξ j))
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, hcomp, integral_vecMulVec_nonuniformDefState_eq_zero hK hY hK_int, map_zero]

/-- Weighted $L^2$ orthogonality between `nonuniformPotentialState ω δ Φ` and every linear potential
state $\boldsymbol{\xi} \mapsto \langle \boldsymbol{g}_0, \boldsymbol{\xi}\rangle$ on
$B(\boldsymbol{0}, \delta)$. -/
theorem weightedInner_nonuniformPotentialState_linear_eq_zero {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsUnit (shapeTensor ω δ).det)
    (hΦ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ ξ) • ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume)
    (hK_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec ξ ξ)
      (ball (0 : EuclideanSpace ℝ (Fin d)) δ) volume) (g₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ω ξ * (nonuniformPotentialState ω δ Φ ξ * ⟪g₀, ξ⟫)) = 0 := by
  let innerCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ⟪g₀, v⟫
        map_add' := fun a b ↦ inner_add_right g₀ a b
        map_smul' := fun r a ↦ by simp [inner_smul_right] }
  have hcomp : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      innerCLM ((ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ)) =
      innerCLM (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        (ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ) :=
    innerCLM.integral_comp_comm (integrableOn_nonuniformPotentialState hΦ hK_int)
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ω ξ * (nonuniformPotentialState ω δ Φ ξ * ⟪g₀, ξ⟫)) =
      fun ξ ↦ innerCLM ((ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ) := by
    ext ξ; change ω ξ * (nonuniformPotentialState ω δ Φ ξ * ⟪g₀, ξ⟫) =
      ⟪g₀, (ω ξ * nonuniformPotentialState ω δ Φ ξ) • ξ⟫
    rw [inner_smul_right]; ring
  rw [hpt, hcomp, integral_nonuniformPotentialState_eq_zero hK hΦ hK_int, map_zero]

/-- Parity-even deformation states $\underline{\boldsymbol{Y}}(-\boldsymbol{\xi}) =
\underline{\boldsymbol{Y}}(\boldsymbol{\xi})$ under an even influence weight have zero
`nonlocalDefGrad` (they are correspondence zero-energy modes). -/
theorem nonlocalDefGrad_eq_zero_of_even {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hω_even : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω (-ξ) = ω ξ)
    (hY_even : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, Y (-ξ) = Y ξ) :
    nonlocalDefGrad ω δ Y = 0 := by
  rw [nonlocalDefGrad_def]
  have hodd : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω ξ • Matrix.vecMulVec (Y ξ) ξ) = 0 :=
    setIntegral_ball_zero_of_odd fun ξ hξ ↦ by
      rw [hω_even ξ hξ, hY_even ξ hξ]; ext i j; simp [Matrix.vecMulVec_apply]
  rw [hodd, Matrix.zero_mul]

/-- Parity-even potential states $\underline{\Phi}(-\boldsymbol{\xi}) = \underline{\Phi}(
\boldsymbol{\xi})$ under an even influence weight have zero `nonlocalPressGrad`. -/
theorem nonlocalPressGrad_eq_zero_of_even {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_even : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, ω (-ξ) = ω ξ)
    (hΦ_even : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ, Φ (-ξ) = Φ ξ) :
    nonlocalPressGrad ω δ Φ = 0 := by
  rw [nonlocalPressGrad_def]
  have hodd : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, (ω ξ * Φ ξ) • ξ) = 0 :=
    setIntegral_ball_zero_of_odd fun ξ hξ ↦ by rw [hω_even ξ hξ, hΦ_even ξ hξ, smul_neg]
  rw [hodd]; simp

/-- Existence of a smooth nonzero parity-even solid zero-energy mode
$\underline{\boldsymbol{Y}}(\boldsymbol{\xi}) = \|\boldsymbol{\xi}\|^2 \boldsymbol{e}_0$ on
$B(\boldsymbol{0}, \delta) \subset \mathbb{R}^3$ ($\delta > 0$, even $\omega$) whose nonlocal
deformation gradient vanishes identically. -/
theorem exists_solid_zeroEnergyMode_fin_three {ω : EuclideanSpace ℝ (Fin 3) → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hω_even : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, ω (-ξ) = ω ξ) :
    ∃ Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Continuous Y ∧ (∀ ξ, Y (-ξ) = Y ξ) ∧
      (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, Y ξ ≠ 0) ∧ nonlocalDefGrad ω δ Y = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  refine ⟨fun ξ ↦ ‖ξ‖ ^ 2 • e₀, (continuous_norm.pow 2).smul continuous_const,
    fun ξ ↦ by simp, ?_, nonlocalDefGrad_eq_zero_of_even hω_even fun ξ _ ↦ by simp⟩
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨(δ / 2) • e₀, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  · intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp only [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2),
      PiLp.smul_apply, e₀, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      PiLp.zero_apply] at h1
    nlinarith

/-- Existence of a smooth nonzero parity-even fluid zero-energy mode
$\underline{\Phi}(\boldsymbol{\xi}) = \|\boldsymbol{\xi}\|^2$ on $B(\boldsymbol{0}, \delta) \subset
\mathbb{R}^3$ ($\delta > 0$, even $\omega$) whose nonlocal pressure gradient vanishes identically.
-/
theorem exists_fluid_zeroEnergyMode_fin_three {ω : EuclideanSpace ℝ (Fin 3) → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hω_even : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, ω (-ξ) = ω ξ) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      Continuous Φ ∧ (∀ ξ, Φ (-ξ) = Φ ξ) ∧
      (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, Φ ξ ≠ 0) ∧ nonlocalPressGrad ω δ Φ = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨fun ξ ↦ ‖ξ‖ ^ 2, continuous_norm.pow 2, fun ξ ↦ by simp, ⟨(δ / 2) • e₀, ?_, ?_⟩,
    nonlocalPressGrad_eq_zero_of_even hω_even fun ξ _ ↦ by simp⟩
  · rw [mem_ball_zero_iff, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  · dsimp only; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]; positivity

/-! ### Section 2.2: Stabilization Energies, Variations & Force/Flow States -/

/-- Total solid skeleton stored strain energy density $\mathscr{W} = \mathscr{W}_c + \mathscr{W}_s$.
-/
def solidStoredEnergy (Wc Ws : ℝ) : ℝ := Wc + Ws

/-- Unfolding identity for `solidStoredEnergy`. -/
theorem solidStoredEnergy_def (Wc Ws : ℝ) : solidStoredEnergy Wc Ws = Wc + Ws := rfl

/-- Zero stabilization energy leaves `solidStoredEnergy` equal to $\mathscr{W}_c$. -/
@[simp, grind =]
theorem solidStoredEnergy_zero_right (Wc : ℝ) : solidStoredEnergy Wc 0 = Wc := add_zero Wc

/-- Nonuniform solid stabilization strain energy density $\mathscr{W}_s(\underline{\boldsymbol{Y}})
= \frac{1}{2} \int_{B(\boldsymbol{0}, \delta)} \underline{\beta}\langle\boldsymbol{\xi}\rangle
\|\underline{\boldsymbol{\mathcal{R}}}^s\langle\boldsymbol{\xi}\rangle\|^2 \,
\mathrm{d}V_{\boldsymbol{\xi}}$. -/
def solidStabEnergy {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
    β ξ * ‖nonuniformDefState ω δ Y ξ‖ ^ 2

/-- Unfolding identity for `solidStabEnergy`. -/
theorem solidStabEnergy_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    solidStabEnergy ω δ β Y = (1 / 2) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      β ξ * ‖nonuniformDefState ω δ Y ξ‖ ^ 2 := rfl

/-- `solidStabEnergy` vanishes at the zero deformation state. -/
@[simp, grind =]
theorem solidStabEnergy_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) : solidStabEnergy ω δ β (fun _ ↦ 0) = 0 := by
  simp [solidStabEnergy]

/-- `solidStabEnergy` vanishes on every linear deformation state when $\boldsymbol{K}$ is
invertible. -/
theorem solidStabEnergy_linear_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (F₀ : Matrix (Fin d) (Fin d) ℝ) :
    solidStabEnergy ω δ β (fun ξ ↦ WithLp.toLp 2 (F₀.mulVec ξ.ofLp)) = 0 := by
  simp [solidStabEnergy, nonuniformDefState_linear_eq_zero hK]

/-- Stabilized solid force vector state $\overline{\underline{\boldsymbol{T}}}^s\langle
\boldsymbol{\xi}\rangle = \underline{\beta}\langle\boldsymbol{\xi}\rangle
\underline{\boldsymbol{\mathcal{R}}}^s\langle\boldsymbol{\xi}\rangle - \underline{\omega}\langle
\boldsymbol{\xi}\rangle \left(\int_{B(\boldsymbol{0}, \delta)} \underline{\beta}\langle
\boldsymbol{\zeta}\rangle \underline{\boldsymbol{\mathcal{R}}}^s\langle\boldsymbol{\zeta}\rangle
\otimes \boldsymbol{\zeta} \, \mathrm{d}V_{\boldsymbol{\zeta}}\right) \boldsymbol{K}^{-1}
\boldsymbol{\xi}$. -/
def solidStabForceState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  β ξ • nonuniformDefState ω δ Y ξ -
    ω ξ • WithLp.toLp 2
      (((∫ ζ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          β ζ • Matrix.vecMulVec (nonuniformDefState ω δ Y ζ) ζ) *
        (shapeTensor ω δ)⁻¹).mulVec ξ.ofLp)

/-- Unfolding identity for `solidStabForceState`. -/
theorem solidStabForceState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    solidStabForceState ω δ β Y ξ =
      β ξ • nonuniformDefState ω δ Y ξ -
        ω ξ • WithLp.toLp 2
          (((∫ ζ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              β ζ • Matrix.vecMulVec (nonuniformDefState ω δ Y ζ) ζ) *
            (shapeTensor ω δ)⁻¹).mulVec ξ.ofLp) := rfl

/-- `solidStabForceState` vanishes at the zero deformation state. -/
@[simp, grind =]
theorem solidStabForceState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    solidStabForceState ω δ β (fun _ ↦ 0) ξ = 0 := by simp [solidStabForceState]

/-- `solidStabForceState` vanishes on every linear deformation state when $\boldsymbol{K}$ is
invertible. -/
theorem solidStabForceState_linear_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (F₀ : Matrix (Fin d) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    solidStabForceState ω δ β (fun ζ ↦ WithLp.toLp 2 (F₀.mulVec ζ.ofLp)) ξ = 0 := by
  simp [solidStabForceState, nonuniformDefState_linear_eq_zero hK]

/-- Adjoint identity equating the weighted inner product of `nonuniformDefState ω δ Y` and
`nonuniformDefState ω δ dY` to the pairing of `solidStabForceState ω δ β Y` with `dY`. -/
theorem integral_inner_solidStabForceState {d : ℕ} {ω β : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Y dY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hω : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hβ : ContinuousOn β (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hY : ContinuousOn Y (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hdY : ContinuousOn dY (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      β ξ * ⟪nonuniformDefState ω δ Y ξ, nonuniformDefState ω δ dY ξ⟫) =
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, ⟪solidStabForceState ω δ β Y ξ, dY ξ⟫ := by
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) δ
  let CB := closedBall (0 : EuclideanSpace ℝ (Fin d)) δ
  let R := nonuniformDefState ω δ Y
  let Kinv := (shapeTensor ω δ)⁻¹
  let M : Matrix (Fin d) (Fin d) ℝ := ∫ ζ in B, β ζ • Matrix.vecMulVec (R ζ) ζ
  let dF := nonlocalDefGrad ω δ dY
  have hR_cont : ContinuousOn R CB := hY.sub (continuous_mulVec_toLp _).continuousOn
  have hM_int : IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin d) ↦ β ζ • Matrix.vecMulVec (R ζ) ζ)
      B volume :=
    ((hβ.smul (continuous_vecMulVec.continuousOn.comp (hR_cont.prodMk continuousOn_id)
        fun _ _ ↦ mem_univ _))
      |>.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hdY_mom_int : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (dY ξ) ξ) B volume :=
    ((hω.smul (continuous_vecMulVec.continuousOn.comp (hdY.prodMk continuousOn_id)
        fun _ _ ↦ mem_univ _))
      |>.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hterm1_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ β ξ * ⟪R ξ, dY ξ⟫) B volume :=
    ((hβ.mul (hR_cont.inner hdY)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hterm2_ζ_int : IntegrableOn
      (fun ζ : EuclideanSpace ℝ (Fin d) ↦ β ζ * ⟪R ζ, WithLp.toLp 2 (dF.mulVec ζ.ofLp)⟫)
      B volume :=
    ((hβ.mul (hR_cont.inner (continuous_mulVec_toLp dF).continuousOn)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hterm2_ξ_int : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ⟪ω ξ • WithLp.toLp 2 (((M * Kinv)).mulVec ξ.ofLp), dY ξ⟫) B volume :=
    (((hω.smul (continuous_mulVec_toLp (M * Kinv)).continuousOn).inner hdY).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hlhs_split : (∫ ζ in B, β ζ * ⟪R ζ, nonuniformDefState ω δ dY ζ⟫) =
      (∫ ζ in B, β ζ * ⟪R ζ, dY ζ⟫) -
        ∫ ζ in B, β ζ * ⟪R ζ, WithLp.toLp 2 (dF.mulVec ζ.ofLp)⟫ := by
    rw [← integral_sub hterm1_int hterm2_ζ_int]
    refine setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ ?_
    change β ζ * ⟪R ζ, dY ζ - WithLp.toLp 2 (dF.mulVec ζ.ofLp)⟫ = _
    rw [inner_sub_right]; ring
  have hrhs_split : (∫ ξ in B, ⟪solidStabForceState ω δ β Y ξ, dY ξ⟫) =
      (∫ ξ in B, β ξ * ⟪R ξ, dY ξ⟫) -
        ∫ ξ in B, ⟪ω ξ • WithLp.toLp 2 (((M * Kinv)).mulVec ξ.ofLp), dY ξ⟫ := by
    rw [← integral_sub hterm1_int hterm2_ξ_int]
    refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
    change ⟪β ξ • R ξ - ω ξ • WithLp.toLp 2 (((M * Kinv)).mulVec ξ.ofLp), dY ξ⟫ = _
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [hlhs_split, hrhs_split]; congr 1
  let ζCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ ∑ i : Fin d, ∑ j : Fin d, dF i j * A i j
        map_add' := fun A₁ A₂ ↦ by simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r A ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  have hζ_comp : (∫ ζ in B, ζCLM (β ζ • Matrix.vecMulVec (R ζ) ζ)) = ζCLM M :=
    ζCLM.integral_comp_comm hM_int
  have hζ_eq : (∫ ζ in B, β ζ * ⟪R ζ, WithLp.toLp 2 (dF.mulVec ζ.ofLp)⟫) = ζCLM M := by
    have hpt : (fun ζ : EuclideanSpace ℝ (Fin d) ↦ β ζ * ⟪R ζ, WithLp.toLp 2 (dF.mulVec ζ.ofLp)⟫) =
        fun ζ ↦ ζCLM (β ζ • Matrix.vecMulVec (R ζ) ζ) := by
      ext ζ
      change β ζ * ∑ i : Fin d, (∑ j : Fin d, dF i j * ζ j) * R ζ i =
        ∑ i : Fin d, ∑ j : Fin d, dF i j * (β ζ * (R ζ i * ζ j))
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, hζ_comp]
  let ξCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N ↦ ∑ i : Fin d, ∑ l : Fin d, (M * Kinv) i l * N i l
        map_add' := fun N₁ N₂ ↦ by simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r N ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring }
  have hξ_comp : (∫ ξ in B, ξCLM (ω ξ • Matrix.vecMulVec (dY ξ) ξ)) =
      ξCLM (∫ ξ in B, ω ξ • Matrix.vecMulVec (dY ξ) ξ) :=
    ξCLM.integral_comp_comm hdY_mom_int
  have hξ_eq : (∫ ξ in B, ⟪ω ξ • WithLp.toLp 2 (((M * Kinv)).mulVec ξ.ofLp), dY ξ⟫) =
      ξCLM (∫ ξ in B, ω ξ • Matrix.vecMulVec (dY ξ) ξ) := by
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ⟪ω ξ • WithLp.toLp 2 (((M * Kinv)).mulVec ξ.ofLp), dY ξ⟫) =
        fun ξ ↦ ξCLM (ω ξ • Matrix.vecMulVec (dY ξ) ξ) := by
      ext ξ
      change ∑ i : Fin d, dY ξ i * (ω ξ * ∑ l : Fin d, (M * Kinv) i l * ξ l) =
        ∑ i : Fin d, ∑ l : Fin d, (M * Kinv) i l * (ω ξ * (dY ξ i * ξ l))
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpt, hξ_comp]
  rw [hζ_eq, hξ_eq]
  set D : Matrix (Fin d) (Fin d) ℝ := ∫ ξ in B, ω ξ • Matrix.vecMulVec (dY ξ) ξ
  have hsymm : ∀ l j : Fin d, Kinv l j = Kinv j l := fun l j ↦
    congrFun (congrFun (isSymm_inv_shapeTensor ω δ).eq j) l
  change (∑ i : Fin d, ∑ j : Fin d, (D * Kinv) i j * M i j) =
    ∑ i : Fin d, ∑ l : Fin d, (M * Kinv) i l * D i l
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsymm l j]; ring

/-- Directional derivative $\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0}
\mathscr{W}_s(\underline{\boldsymbol{Y}} + \varepsilon \, \mathrm{d}\underline{\boldsymbol{Y}}) =
\int_{B(\boldsymbol{0}, \delta)} \langle \overline{\underline{\boldsymbol{T}}}^s(\underline{
\boldsymbol{Y}})\langle\boldsymbol{\xi}\rangle, \mathrm{d}\underline{\boldsymbol{Y}}\langle
\boldsymbol{\xi}\rangle \rangle \, \mathrm{d}V_{\boldsymbol{\xi}}$ of the solid stabilization strain
energy. -/
theorem hasDerivAt_solidStabEnergy {d : ℕ} {ω β : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {Y dY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hω : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hβ : ContinuousOn β (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hY : ContinuousOn Y (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hdY : ContinuousOn dY (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    HasDerivAt (fun ε : ℝ ↦ solidStabEnergy ω δ β (fun ξ ↦ Y ξ + ε • dY ξ))
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ⟪solidStabForceState ω δ β Y ξ, dY ξ⟫) 0 := by
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) δ
  let CB := closedBall (0 : EuclideanSpace ℝ (Fin d)) δ
  let R₀ := nonuniformDefState ω δ Y
  let R₁ := nonuniformDefState ω δ dY
  have hY_mom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (Y ξ) ξ)
      B volume :=
    ((hω.smul (continuous_vecMulVec.continuousOn.comp (hY.prodMk continuousOn_id)
        fun _ _ ↦ mem_univ _))
      |>.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hdY_mom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (dY ξ) ξ)
      B volume :=
    ((hω.smul (continuous_vecMulVec.continuousOn.comp (hdY.prodMk continuousOn_id)
        fun _ _ ↦ mem_univ _))
      |>.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hR₀_cont : ContinuousOn R₀ CB := hY.sub (continuous_mulVec_toLp _).continuousOn
  have hR₁_cont : ContinuousOn R₁ CB := hdY.sub (continuous_mulVec_toLp _).continuousOn
  have hf₀ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ β ξ * ‖R₀ ξ‖ ^ 2) B volume :=
    ((hβ.mul (hR₀_cont.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hf₁ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ β ξ * ⟪R₀ ξ, R₁ ξ⟫) B volume :=
    ((hβ.mul (hR₀_cont.inner hR₁_cont)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hf₂ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ β ξ * ‖R₁ ξ‖ ^ 2) B volume :=
    ((hβ.mul (hR₁_cont.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  set A : ℝ := (1 / 2) * ∫ ξ in B, β ξ * ‖R₀ ξ‖ ^ 2
  set L : ℝ := ∫ ξ in B, β ξ * ⟪R₀ ξ, R₁ ξ⟫
  set C : ℝ := (1 / 2) * ∫ ξ in B, β ξ * ‖R₁ ξ‖ ^ 2
  have hpoly : (fun ε : ℝ ↦ solidStabEnergy ω δ β (fun ξ ↦ Y ξ + ε • dY ξ)) =
      fun ε : ℝ ↦ A + ε * L + ε ^ 2 * C := by
    ext ε
    have hε_mom : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (ε • dY ξ) ξ) B volume := by
      have hsmul : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ • Matrix.vecMulVec (ε • dY ξ) ξ) =
          fun ξ ↦ ε • (ω ξ • Matrix.vecMulVec (dY ξ) ξ) := by
        ext ξ i j; simp [Matrix.vecMulVec_apply]; ring
      rw [hsmul]; exact hdY_mom.smul ε
    have hcongr : EqOn
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          β ξ * ‖nonuniformDefState ω δ (fun ζ ↦ Y ζ + ε • dY ζ) ξ‖ ^ 2)
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          β ξ * ‖R₀ ξ‖ ^ 2 + (2 * ε) * (β ξ * ⟪R₀ ξ, R₁ ξ⟫) + ε ^ 2 * (β ξ * ‖R₁ ξ‖ ^ 2)) B :=
      fun ξ _ ↦ by
        dsimp only
        rw [nonuniformDefState_add hY_mom hε_mom, nonuniformDefState_smul, norm_add_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
    rw [solidStabEnergy_def, setIntegral_congr_fun measurableSet_ball hcongr]
    have hsum1 : (∫ ξ in B,
        ((β ξ * ‖R₀ ξ‖ ^ 2 + (2 * ε) * (β ξ * ⟪R₀ ξ, R₁ ξ⟫)) + ε ^ 2 * (β ξ * ‖R₁ ξ‖ ^ 2))) =
        (∫ ξ in B, (β ξ * ‖R₀ ξ‖ ^ 2 + (2 * ε) * (β ξ * ⟪R₀ ξ, R₁ ξ⟫))) +
          (∫ ξ in B, ε ^ 2 * (β ξ * ‖R₁ ξ‖ ^ 2)) :=
      integral_add (hf₀.add (hf₁.const_mul (2 * ε))) (hf₂.const_mul (ε ^ 2))
    have hsum2 : (∫ ξ in B, (β ξ * ‖R₀ ξ‖ ^ 2 + (2 * ε) * (β ξ * ⟪R₀ ξ, R₁ ξ⟫))) =
        (∫ ξ in B, β ξ * ‖R₀ ξ‖ ^ 2) + ∫ ξ in B, (2 * ε) * (β ξ * ⟪R₀ ξ, R₁ ξ⟫) :=
      integral_add hf₀ (hf₁.const_mul (2 * ε))
    change (1 / 2) * (∫ ξ in B,
      ((β ξ * ‖R₀ ξ‖ ^ 2 + (2 * ε) * (β ξ * ⟪R₀ ξ, R₁ ξ⟫)) + ε ^ 2 * (β ξ * ‖R₁ ξ‖ ^ 2))) = _
    rw [hsum1, hsum2, integral_const_mul, integral_const_mul]
    dsimp only [A, L, C]; ring
  rw [hpoly, ← integral_inner_solidStabForceState hω hβ hY hdY]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ A + ε * L) L 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const L).const_add A
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * C) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C)
  have hd : HasDerivAt (fun ε : ℝ ↦ (A + ε * L) + ε ^ 2 * C) (L + 0) 0 := hd1.add hd2
  simpa only [add_zero] using hd

/-- Total fluid-phase dissipation energy density $\mathscr{V} = \mathscr{V}_c + \mathscr{V}_s$. -/
def fluidTotalDissipation (Vc Vs : ℝ) : ℝ := Vc + Vs

/-- Unfolding identity for `fluidTotalDissipation`. -/
theorem fluidTotalDissipation_def (Vc Vs : ℝ) : fluidTotalDissipation Vc Vs = Vc + Vs := rfl

/-- Zero stabilization dissipation leaves `fluidTotalDissipation` equal to $\mathscr{V}_c$. -/
@[simp, grind =]
theorem fluidTotalDissipation_zero_right (Vc : ℝ) : fluidTotalDissipation Vc 0 = Vc := add_zero Vc

/-- Nonuniform fluid stabilization dissipation energy density $\mathscr{V}_s(\underline{\Phi}) =
\frac{1}{2} \int_{B(\boldsymbol{0}, \delta)} \underline{\lambda}\langle\boldsymbol{\xi}\rangle
(\underline{\mathcal{R}}^w\langle\boldsymbol{\xi}\rangle)^2 \, \mathrm{d}V_{\boldsymbol{\xi}}$. -/
def fluidStabDissipation {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (lam Φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
    lam ξ * (nonuniformPotentialState ω δ Φ ξ) ^ 2

/-- Unfolding identity for `fluidStabDissipation`. -/
theorem fluidStabDissipation_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (lam Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fluidStabDissipation ω δ lam Φ = (1 / 2) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      lam ξ * (nonuniformPotentialState ω δ Φ ξ) ^ 2 := rfl

/-- `fluidStabDissipation` vanishes at the zero potential state. -/
@[simp, grind =]
theorem fluidStabDissipation_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) : fluidStabDissipation ω δ lam (fun _ ↦ 0) = 0 := by
  simp [fluidStabDissipation]

/-- `fluidStabDissipation` vanishes on every linear potential state when $\boldsymbol{K}$ is
invertible. -/
theorem fluidStabDissipation_linear_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (g₀ : EuclideanSpace ℝ (Fin d)) :
    fluidStabDissipation ω δ lam (fun ξ ↦ ⟪g₀, ξ⟫) = 0 := by
  simp [fluidStabDissipation, nonuniformPotentialState_linear_eq_zero hK]

/-- Stabilized fluid flow scalar state $\underline{\mathcal{Q}}^s\langle\boldsymbol{\xi}\rangle =
\underline{\lambda}\langle\boldsymbol{\xi}\rangle \underline{\mathcal{R}}^w\langle
\boldsymbol{\xi}\rangle - \underline{\omega}\langle\boldsymbol{\xi}\rangle \left(\int_{B(
\boldsymbol{0}, \delta)} \underline{\lambda}\langle\boldsymbol{\zeta}\rangle
\underline{\mathcal{R}}^w\langle\boldsymbol{\zeta}\rangle \boldsymbol{\zeta} \,
\mathrm{d}V_{\boldsymbol{\zeta}}\right) \cdot (\boldsymbol{K}^{-1} \boldsymbol{\xi})$. -/
def fluidStabFlowState {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (lam Φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam ξ * nonuniformPotentialState ω δ Φ ξ -
    ω ξ * dotProduct
      (∫ ζ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        (lam ζ * nonuniformPotentialState ω δ Φ ζ) • ζ).ofLp
      ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp)

/-- Unfolding identity for `fluidStabFlowState`. -/
theorem fluidStabFlowState_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (lam Φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fluidStabFlowState ω δ lam Φ ξ =
      lam ξ * nonuniformPotentialState ω δ Φ ξ -
        ω ξ * dotProduct
          (∫ ζ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
            (lam ζ * nonuniformPotentialState ω δ Φ ζ) • ζ).ofLp
          ((shapeTensor ω δ)⁻¹.mulVec ξ.ofLp) := rfl

/-- `fluidStabFlowState` vanishes at the zero potential state. -/
@[simp, grind =]
theorem fluidStabFlowState_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fluidStabFlowState ω δ lam (fun _ ↦ 0) ξ = 0 := by simp [fluidStabFlowState]

/-- `fluidStabFlowState` vanishes on every linear potential state when $\boldsymbol{K}$ is
invertible. -/
theorem fluidStabFlowState_linear_eq_zero {d : ℕ} {ω : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hK : IsUnit (shapeTensor ω δ).det) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (g₀ : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    fluidStabFlowState ω δ lam (fun ζ ↦ ⟪g₀, ζ⟫) ξ = 0 := by
  simp [fluidStabFlowState, nonuniformPotentialState_linear_eq_zero hK]

/-- Adjoint identity equating the weighted product of `nonuniformPotentialState ω δ Φ` and
`nonuniformPotentialState ω δ dΦ` to the pairing of `fluidStabFlowState ω δ lam Φ` with `dΦ`. -/
theorem integral_mul_fluidStabFlowState {d : ℕ} {ω lam Φ dΦ : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (hω : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hlam : ContinuousOn lam (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hΦ : ContinuousOn Φ (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hdΦ : ContinuousOn dΦ (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      lam ξ * (nonuniformPotentialState ω δ Φ ξ * nonuniformPotentialState ω δ dΦ ξ)) =
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ, fluidStabFlowState ω δ lam Φ ξ * dΦ ξ := by
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) δ
  let CB := closedBall (0 : EuclideanSpace ℝ (Fin d)) δ
  let R := nonuniformPotentialState ω δ Φ
  let Kinv := (shapeTensor ω δ)⁻¹
  let q : EuclideanSpace ℝ (Fin d) := ∫ ζ in B, (lam ζ * R ζ) • ζ
  let dg := nonlocalPressGrad ω δ dΦ
  have hR_cont : ContinuousOn R CB := hΦ.sub (continuous_const.inner continuous_id).continuousOn
  have hq_int : IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin d) ↦ (lam ζ * R ζ) • ζ) B volume :=
    (((hlam.mul hR_cont).smul continuousOn_id).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hdΦ_mom_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * dΦ ξ) • ξ) B volume :=
    (((hω.mul hdΦ).smul continuousOn_id).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hterm1_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ lam ξ * R ξ * dΦ ξ) B volume :=
    (((hlam.mul hR_cont).mul hdΦ).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hterm2_ζ_int : IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin d) ↦ lam ζ * R ζ * ⟪dg, ζ⟫)
      B volume :=
    (((hlam.mul hR_cont).mul (continuous_const.inner continuous_id).continuousOn)
      |>.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hlin_Kinv : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      dotProduct q.ofLp (Kinv.mulVec ξ.ofLp)) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun ξ : EuclideanSpace ℝ (Fin d) ↦ dotProduct q.ofLp (Kinv.mulVec ξ.ofLp)
         map_add' := fun a b ↦ by simp [Matrix.mulVec_add, dotProduct_add]
         map_smul' := fun r a ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] } :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
  have hterm2_ξ_int : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ω ξ * dotProduct q.ofLp (Kinv.mulVec ξ.ofLp) * dΦ ξ)
      B volume :=
    (((hω.mul hlin_Kinv.continuousOn).mul hdΦ).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hlhs_split : (∫ ζ in B, lam ζ * (R ζ * nonuniformPotentialState ω δ dΦ ζ)) =
      (∫ ζ in B, lam ζ * R ζ * dΦ ζ) - ∫ ζ in B, lam ζ * R ζ * ⟪dg, ζ⟫ := by
    rw [← integral_sub hterm1_int hterm2_ζ_int]
    refine setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ ?_
    change lam ζ * (R ζ * (dΦ ζ - ⟪dg, ζ⟫)) = _; ring
  have hrhs_split : (∫ ξ in B, fluidStabFlowState ω δ lam Φ ξ * dΦ ξ) =
      (∫ ξ in B, lam ξ * R ξ * dΦ ξ) -
        ∫ ξ in B, ω ξ * dotProduct q.ofLp (Kinv.mulVec ξ.ofLp) * dΦ ξ := by
    rw [← integral_sub hterm1_int hterm2_ξ_int]
    refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
    change (lam ξ * R ξ - ω ξ * dotProduct q.ofLp (Kinv.mulVec ξ.ofLp)) * dΦ ξ = _; ring
  rw [hlhs_split, hrhs_split]; congr 1
  let ζCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ⟪dg, v⟫
        map_add' := fun a b ↦ inner_add_right dg a b
        map_smul' := fun r a ↦ by simp [inner_smul_right] }
  have hζ_comp : (∫ ζ in B, ζCLM ((lam ζ * R ζ) • ζ)) = ζCLM q :=
    ζCLM.integral_comp_comm hq_int
  have hζ_eq : (∫ ζ in B, lam ζ * R ζ * ⟪dg, ζ⟫) = ⟪dg, q⟫ := by
    have hpt : (fun ζ : EuclideanSpace ℝ (Fin d) ↦ lam ζ * R ζ * ⟪dg, ζ⟫) =
        fun ζ ↦ ζCLM ((lam ζ * R ζ) • ζ) := by
      ext ζ; change lam ζ * R ζ * ⟪dg, ζ⟫ = ⟪dg, (lam ζ * R ζ) • ζ⟫; rw [inner_smul_right]
    rw [hpt, hζ_comp]; rfl
  let ξCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ dotProduct q.ofLp (Kinv.mulVec v.ofLp)
        map_add' := fun a b ↦ by simp [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun r a ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
  have hξ_comp : (∫ ξ in B, ξCLM ((ω ξ * dΦ ξ) • ξ)) =
      ξCLM (∫ ξ in B, (ω ξ * dΦ ξ) • ξ) :=
    ξCLM.integral_comp_comm hdΦ_mom_int
  have hξ_eq : (∫ ξ in B, ω ξ * dotProduct q.ofLp (Kinv.mulVec ξ.ofLp) * dΦ ξ) =
      dotProduct q.ofLp (Kinv.mulVec (∫ ξ in B, (ω ξ * dΦ ξ) • ξ).ofLp) := by
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ω ξ * dotProduct q.ofLp (Kinv.mulVec ξ.ofLp) * dΦ ξ) =
        fun ξ ↦ ξCLM ((ω ξ * dΦ ξ) • ξ) := by
      ext ξ
      change ω ξ * dotProduct q.ofLp (Kinv.mulVec ξ.ofLp) * dΦ ξ =
        dotProduct q.ofLp (Kinv.mulVec ((ω ξ * dΦ ξ) • ξ).ofLp)
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hpt, hξ_comp]; rfl
  rw [hζ_eq, hξ_eq]
  simp only [dg, nonlocalPressGrad_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Kinv, B]

/-- Directional derivative $\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0}
\mathscr{V}_s(\underline{\Phi} + \varepsilon \, \mathrm{d}\underline{\Phi}) =
\int_{B(\boldsymbol{0}, \delta)} \underline{\mathcal{Q}}^s(\underline{\Phi})\langle
\boldsymbol{\xi}\rangle \, \mathrm{d}\underline{\Phi}\langle\boldsymbol{\xi}\rangle \,
\mathrm{d}V_{\boldsymbol{\xi}}$ of the fluid stabilization dissipation energy. -/
theorem hasDerivAt_fluidStabDissipation {d : ℕ} {ω lam Φ dΦ : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (hω : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hlam : ContinuousOn lam (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hΦ : ContinuousOn Φ (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ))
    (hdΦ : ContinuousOn dΦ (closedBall (0 : EuclideanSpace ℝ (Fin d)) δ)) :
    HasDerivAt (fun ε : ℝ ↦ fluidStabDissipation ω δ lam (fun ξ ↦ Φ ξ + ε * dΦ ξ))
      (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        fluidStabFlowState ω δ lam Φ ξ * dΦ ξ) 0 := by
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) δ
  let CB := closedBall (0 : EuclideanSpace ℝ (Fin d)) δ
  let R₀ := nonuniformPotentialState ω δ Φ
  let R₁ := nonuniformPotentialState ω δ dΦ
  have hΦ_mom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * Φ ξ) • ξ) B volume :=
    (((hω.mul hΦ).smul continuousOn_id).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hdΦ_mom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * dΦ ξ) • ξ) B volume :=
    (((hω.mul hdΦ).smul continuousOn_id).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hR₀_cont : ContinuousOn R₀ CB := hΦ.sub (continuous_const.inner continuous_id).continuousOn
  have hR₁_cont : ContinuousOn R₁ CB := hdΦ.sub (continuous_const.inner continuous_id).continuousOn
  have hf₀ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ lam ξ * R₀ ξ ^ 2) B volume :=
    ((hlam.mul (hR₀_cont.pow 2)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hf₁ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ lam ξ * (R₀ ξ * R₁ ξ)) B volume :=
    ((hlam.mul (hR₀_cont.mul hR₁_cont)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  have hf₂ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ lam ξ * R₁ ξ ^ 2) B volume :=
    ((hlam.mul (hR₁_cont.pow 2)).integrableOn_compact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall
  set A : ℝ := (1 / 2) * ∫ ξ in B, lam ξ * R₀ ξ ^ 2
  set L : ℝ := ∫ ξ in B, lam ξ * (R₀ ξ * R₁ ξ)
  set C : ℝ := (1 / 2) * ∫ ξ in B, lam ξ * R₁ ξ ^ 2
  have hpoly : (fun ε : ℝ ↦ fluidStabDissipation ω δ lam (fun ξ ↦ Φ ξ + ε * dΦ ξ)) =
      fun ε : ℝ ↦ A + ε * L + ε ^ 2 * C := by
    ext ε
    have hε_mom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * (ε * dΦ ξ)) • ξ)
        B volume := by
      have hsmul : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ω ξ * (ε * dΦ ξ)) • ξ) =
          fun ξ ↦ ε • ((ω ξ * dΦ ξ) • ξ) := by
        ext ξ i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsmul]; exact hdΦ_mom.smul ε
    have hcongr : EqOn
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          lam ξ * (nonuniformPotentialState ω δ (fun ζ ↦ Φ ζ + ε * dΦ ζ) ξ) ^ 2)
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          lam ξ * R₀ ξ ^ 2 + (2 * ε) * (lam ξ * (R₀ ξ * R₁ ξ)) + ε ^ 2 * (lam ξ * R₁ ξ ^ 2)) B :=
      fun ξ _ ↦ by
        dsimp only
        rw [nonuniformPotentialState_add hΦ_mom hε_mom, nonuniformPotentialState_smul]; ring
    rw [fluidStabDissipation_def, setIntegral_congr_fun measurableSet_ball hcongr]
    have hsum1 : (∫ ξ in B,
        ((lam ξ * R₀ ξ ^ 2 + (2 * ε) * (lam ξ * (R₀ ξ * R₁ ξ))) + ε ^ 2 * (lam ξ * R₁ ξ ^ 2))) =
        (∫ ξ in B, (lam ξ * R₀ ξ ^ 2 + (2 * ε) * (lam ξ * (R₀ ξ * R₁ ξ)))) +
          (∫ ξ in B, ε ^ 2 * (lam ξ * R₁ ξ ^ 2)) :=
      integral_add (hf₀.add (hf₁.const_mul (2 * ε))) (hf₂.const_mul (ε ^ 2))
    have hsum2 : (∫ ξ in B, (lam ξ * R₀ ξ ^ 2 + (2 * ε) * (lam ξ * (R₀ ξ * R₁ ξ)))) =
        (∫ ξ in B, lam ξ * R₀ ξ ^ 2) + ∫ ξ in B, (2 * ε) * (lam ξ * (R₀ ξ * R₁ ξ)) :=
      integral_add hf₀ (hf₁.const_mul (2 * ε))
    change (1 / 2) * (∫ ξ in B,
      ((lam ξ * R₀ ξ ^ 2 + (2 * ε) * (lam ξ * (R₀ ξ * R₁ ξ))) + ε ^ 2 * (lam ξ * R₁ ξ ^ 2))) = _
    rw [hsum1, hsum2, integral_const_mul, integral_const_mul]
    dsimp only [A, L, C]; ring
  rw [hpoly, ← integral_mul_fluidStabFlowState hω hlam hΦ hdΦ]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ A + ε * L) L 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const L).const_add A
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * C) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C)
  have hd : HasDerivAt (fun ε : ℝ ↦ (A + ε * L) + ε ^ 2 * C) (L + 0) 0 := hd1.add hd2
  simpa only [add_zero] using hd

end Papers.arxiv_2103_12259

end
