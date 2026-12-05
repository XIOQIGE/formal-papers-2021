module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dihan Dai, Yekaterina Epshteyn, Akil
   Narayan, "Hyperbolicity-Preserving and Well-Balanced Stochastic Galerkin Method for
   Two-Dimensional Shallow Water Equations", arXiv:2104.11268, https://arxiv.org/abs/2104.11268,
   DOI: https://doi.org/10.1016/j.jcp.2021.110901. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11268.BlockSpectral
public import Papers.arxiv_2104_11268.PolynomialChaos

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stochastic Galerkin 2D Shallow Water Fluxes, Jacobians, and Spectral Reduction

Formalizes the stochastic Galerkin (SG) 2D shallow water system (`Dai_Epshteyn_Narayan_2D.tex`,
Section 2.2): state blocks (`stateHeight`, `stateQx`, `stateQy`, `mkSgState`, CLMs,
`block3_mulVec`), velocity PCE and fluxes/source (`\eqref{eq:uPCE}`, `\eqref{eq:sgfluxes}`,
`\eqref{eq:sgsource}`), PDE formulation (`\eqref{eq:swesg4}`), flux Jacobians
(`\eqref{eq:x-jacobian}`, `\eqref{eq:y-jacobian}`) and Fréchet derivatives, the cross-flux
discrepancy (`\eqref{eq:sg-assump-2}` vs `\eqref{eq:sg-assump-3}`), and $2K \times 2K$ /
$K \times K$ block spectral decoupling.

## Main declarations

- `Papers.arxiv_2104_11268.stateHeight`, `stateQx`, `stateQy`, `mkSgState`, `stateHeightCLM`,
  `stateQxCLM`, `stateQyCLM`, `mkSgStateCLM`, `block3_mulVec`.
- `Papers.arxiv_2104_11268.sgVelX`, `sgVelY`, `sgFluxX`, `sgFluxY`, `sgSource`,
  `sgFluxX_finOne`, `sgFluxY_finOne`, `sgFluxX_lakeAtRest`, `sgFluxY_lakeAtRest`,
  `sgFlux_lakeAtRest`, `sgPdeResidual`, `IsSgShallowWaterSol`.
- `Papers.arxiv_2104_11268.sgFluxXJac`, `sgFluxYJac`, `hasFDerivAt_sgFluxX`, `fderiv_sgFluxX`,
  `hasFDerivAt_sgFluxY`, `fderiv_sgFluxY`.
- `Papers.arxiv_2104_11268.sgCrossFluxDiscrepancy`, `sgCrossFluxDiscrepancy_eq_commutator`,
  `sgCrossFluxDiscrepancy_eq_zero_of_commute`, `exists_sgCrossFluxDiscrepancy_ne_zero`.
- `Papers.arxiv_2104_11268.sgFluxXJacReduced`, `sgFluxYJacReduced`,
  `charpoly_sgFluxXJac_eq_reduced` through `maxRealEigenvalue_sgFluxYJac_eq_max`.

## Source correspondence

- `Dai_Epshteyn_Narayan_2D.tex` (Section 2.2): `\label{eq:swesg1}`, `\label{eq:uPCE}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2104_11268

noncomputable section StateVector

/-- Water height PCE block $\widehat{h} \in \mathbb{R}^K$ of `U`. -/
def stateHeight {K : ℕ} (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ := fun k ↦ U (0, k)
theorem stateHeight_def {K : ℕ} (U : Fin 3 × Fin K → ℝ) : stateHeight U = fun k ↦ U (0, k) := rfl

/-- $x$-discharge PCE block $\widehat{q^x} \in \mathbb{R}^K$ of `U`. -/
def stateQx {K : ℕ} (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ := fun k ↦ U (1, k)
theorem stateQx_def {K : ℕ} (U : Fin 3 × Fin K → ℝ) : stateQx U = fun k ↦ U (1, k) := rfl

/-- $y$-discharge PCE block $\widehat{q^y} \in \mathbb{R}^K$ of `U`. -/
def stateQy {K : ℕ} (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ := fun k ↦ U (2, k)
theorem stateQy_def {K : ℕ} (U : Fin 3 × Fin K → ℝ) : stateQy U = fun k ↦ U (2, k) := rfl

/-- Assemble $\widehat{U} = (\widehat{h}^\top, \widehat{q^x}^\top, \widehat{q^y}^\top)^\top$. -/
def mkSgState {K : ℕ} (h qx qy : Fin K → ℝ) : Fin 3 × Fin K → ℝ :=
  fun (a, k) ↦ match a with | 0 => h k | 1 => qx k | 2 => qy k
theorem mkSgState_def {K : ℕ} (h qx qy : Fin K → ℝ) :
    mkSgState h qx qy = fun (a, k) ↦ match a with | 0 => h k | 1 => qx k | 2 => qy k := rfl

@[simp, grind =] theorem mkSgState_apply_zero {K : ℕ} (h qx qy : Fin K → ℝ) (k : Fin K) :
    mkSgState h qx qy (0, k) = h k := rfl
@[simp, grind =] theorem mkSgState_apply_one {K : ℕ} (h qx qy : Fin K → ℝ) (k : Fin K) :
    mkSgState h qx qy (1, k) = qx k := rfl
@[simp, grind =] theorem mkSgState_apply_two {K : ℕ} (h qx qy : Fin K → ℝ) (k : Fin K) :
    mkSgState h qx qy (2, k) = qy k := rfl
@[simp, grind =] theorem stateHeight_mkSgState {K : ℕ} (h qx qy : Fin K → ℝ) :
    stateHeight (mkSgState h qx qy) = h := rfl
@[simp, grind =] theorem stateQx_mkSgState {K : ℕ} (h qx qy : Fin K → ℝ) :
    stateQx (mkSgState h qx qy) = qx := rfl
@[simp, grind =] theorem stateQy_mkSgState {K : ℕ} (h qx qy : Fin K → ℝ) :
    stateQy (mkSgState h qx qy) = qy := rfl
@[simp, grind =] theorem mkSgState_stateHeight_stateQx_stateQy {K : ℕ} (U : Fin 3 × Fin K → ℝ) :
    mkSgState (stateHeight U) (stateQx U) (stateQy U) = U := by ext ⟨a, k⟩; fin_cases a <;> rfl

/-- Extensionality for SG state vectors in terms of their three $K$-dimensional blocks. -/
theorem sgState_ext {K : ℕ} {U V : Fin 3 × Fin K → ℝ} (hh : stateHeight U = stateHeight V)
    (hqx : stateQx U = stateQx V) (hqy : stateQy U = stateQy V) : U = V := by
  rw [← mkSgState_stateHeight_stateQx_stateQy U, ← mkSgState_stateHeight_stateQx_stateQy V,
    hh, hqx, hqy]

theorem mkSgState_inj {K : ℕ} {h₁ qx₁ qy₁ h₂ qx₂ qy₂ : Fin K → ℝ} :
    mkSgState h₁ qx₁ qy₁ = mkSgState h₂ qx₂ qy₂ ↔ h₁ = h₂ ∧ qx₁ = qx₂ ∧ qy₁ = qy₂ :=
  ⟨fun h ↦ ⟨congrArg stateHeight h, congrArg stateQx h, congrArg stateQy h⟩,
   fun ⟨h, qx, qy⟩ ↦ by subst h qx qy; rfl⟩

@[simp, grind =] theorem mkSgState_zero (K : ℕ) : mkSgState (0 : Fin K → ℝ) 0 0 = 0 := by
  ext ⟨a, k⟩; fin_cases a <;> rfl
@[simp, grind =] theorem mkSgState_add {K : ℕ} (h₁ qx₁ qy₁ h₂ qx₂ qy₂ : Fin K → ℝ) :
    mkSgState h₁ qx₁ qy₁ + mkSgState h₂ qx₂ qy₂ = mkSgState (h₁ + h₂) (qx₁ + qx₂) (qy₁ + qy₂) := by
  ext ⟨a, k⟩; fin_cases a <;> rfl
@[simp, grind =] theorem mkSgState_sub {K : ℕ} (h₁ qx₁ qy₁ h₂ qx₂ qy₂ : Fin K → ℝ) :
    mkSgState h₁ qx₁ qy₁ - mkSgState h₂ qx₂ qy₂ = mkSgState (h₁ - h₂) (qx₁ - qx₂) (qy₁ - qy₂) := by
  ext ⟨a, k⟩; fin_cases a <;> rfl
@[simp, grind =] theorem mkSgState_neg {K : ℕ} (h qx qy : Fin K → ℝ) :
    -mkSgState h qx qy = mkSgState (-h) (-qx) (-qy) := by ext ⟨a, k⟩; fin_cases a <;> rfl
@[simp, grind =] theorem mkSgState_smul {K : ℕ} (c : ℝ) (h qx qy : Fin K → ℝ) :
    c • mkSgState h qx qy = mkSgState (c • h) (c • qx) (c • qy) := by
  ext ⟨a, k⟩; fin_cases a <;> rfl

@[simp, grind =] theorem stateHeight_zero (K : ℕ) : stateHeight (0 : Fin 3 × Fin K → ℝ) = 0 := rfl
@[simp, grind =] theorem stateHeight_add {K : ℕ} (U V : Fin 3 × Fin K → ℝ) :
    stateHeight (U + V) = stateHeight U + stateHeight V := rfl
@[simp, grind =] theorem stateHeight_sub {K : ℕ} (U V : Fin 3 × Fin K → ℝ) :
    stateHeight (U - V) = stateHeight U - stateHeight V := rfl
@[simp, grind =] theorem stateHeight_neg {K : ℕ} (U : Fin 3 × Fin K → ℝ) :
    stateHeight (-U) = -stateHeight U := rfl
@[simp, grind =] theorem stateHeight_smul {K : ℕ} (c : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateHeight (c • U) = c • stateHeight U := rfl
@[simp, grind =] theorem stateQx_zero (K : ℕ) : stateQx (0 : Fin 3 × Fin K → ℝ) = 0 := rfl
@[simp, grind =] theorem stateQx_add {K : ℕ} (U V : Fin 3 × Fin K → ℝ) :
    stateQx (U + V) = stateQx U + stateQx V := rfl
@[simp, grind =] theorem stateQx_sub {K : ℕ} (U V : Fin 3 × Fin K → ℝ) :
    stateQx (U - V) = stateQx U - stateQx V := rfl
@[simp, grind =] theorem stateQx_neg {K : ℕ} (U : Fin 3 × Fin K → ℝ) :
    stateQx (-U) = -stateQx U := rfl
@[simp, grind =] theorem stateQx_smul {K : ℕ} (c : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateQx (c • U) = c • stateQx U := rfl
@[simp, grind =] theorem stateQy_zero (K : ℕ) : stateQy (0 : Fin 3 × Fin K → ℝ) = 0 := rfl
@[simp, grind =] theorem stateQy_add {K : ℕ} (U V : Fin 3 × Fin K → ℝ) :
    stateQy (U + V) = stateQy U + stateQy V := rfl
@[simp, grind =] theorem stateQy_sub {K : ℕ} (U V : Fin 3 × Fin K → ℝ) :
    stateQy (U - V) = stateQy U - stateQy V := rfl
@[simp, grind =] theorem stateQy_neg {K : ℕ} (U : Fin 3 × Fin K → ℝ) :
    stateQy (-U) = -stateQy U := rfl
@[simp, grind =] theorem stateQy_smul {K : ℕ} (c : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateQy (c • U) = c • stateQy U := rfl

/-- Bundled continuous linear projection onto $\widehat{h}$. -/
def stateHeightCLM (K : ℕ) : (Fin 3 × Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateHeight, map_add' := stateHeight_add, map_smul' := stateHeight_smul }
@[simp, grind =] theorem stateHeightCLM_apply (K : ℕ) (U : Fin 3 × Fin K → ℝ) :
    stateHeightCLM K U = stateHeight U := rfl

/-- Bundled continuous linear projection onto $\widehat{q^x}$. -/
def stateQxCLM (K : ℕ) : (Fin 3 × Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateQx, map_add' := stateQx_add, map_smul' := stateQx_smul }
@[simp, grind =] theorem stateQxCLM_apply (K : ℕ) (U : Fin 3 × Fin K → ℝ) :
    stateQxCLM K U = stateQx U := rfl

/-- Bundled continuous linear projection onto $\widehat{q^y}$. -/
def stateQyCLM (K : ℕ) : (Fin 3 × Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateQy, map_add' := stateQy_add, map_smul' := stateQy_smul }
@[simp, grind =] theorem stateQyCLM_apply (K : ℕ) (U : Fin 3 × Fin K → ℝ) :
    stateQyCLM K U = stateQy U := rfl

/-- Bundled continuous linear constructor assembling an SG state vector from its three blocks. -/
def mkSgStateCLM (K : ℕ) :
    (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) →L[ℝ] (Fin 3 × Fin K → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ mkSgState p.1 p.2.1 p.2.2
      map_add' := fun p q ↦ (mkSgState_add p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2).symm
      map_smul' := fun c p ↦ (mkSgState_smul c p.1 p.2.1 p.2.2).symm }
@[simp, grind =] theorem mkSgStateCLM_apply (K : ℕ) (h qx qy : Fin K → ℝ) :
    mkSgStateCLM K (h, qx, qy) = mkSgState h qx qy := rfl

/-- Action of a $3 \times 3$ block matrix `block3 M` on an SG state vector `v`. -/
@[simp, grind =] theorem block3_mulVec {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ)
    (v : Fin 3 × Fin K → ℝ) :
    block3 M *ᵥ v = mkSgState (M 0 0 *ᵥ stateHeight v + M 0 1 *ᵥ stateQx v + M 0 2 *ᵥ stateQy v)
      (M 1 0 *ᵥ stateHeight v + M 1 1 *ᵥ stateQx v + M 1 2 *ᵥ stateQy v)
      (M 2 0 *ᵥ stateHeight v + M 2 1 *ᵥ stateQx v + M 2 2 *ᵥ stateQy v) := by
  ext ⟨a, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, block3_apply, Fin.sum_univ_three]
  fin_cases a <;>
    simp [stateHeight_def, stateQx_def, stateQy_def, Matrix.mulVec, dotProduct, add_assoc]

end StateVector

noncomputable section FluxAndSource

/-- $x$-velocity PCE `\eqref{eq:uPCE}`: $\mathcal{P}(\widehat{h})^{-1}\widehat{q^x}$. -/
def sgVelX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ := pceDivCoeff ρ φ (stateHeight U) (stateQx U)
theorem sgVelX_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : sgVelX ρ φ U = pceDivCoeff ρ φ (stateHeight U) (stateQx U) := rfl

/-- $y$-velocity PCE `\eqref{eq:uPCE}`: $\mathcal{P}(\widehat{h})^{-1}\widehat{q^y}$. -/
def sgVelY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ := pceDivCoeff ρ φ (stateHeight U) (stateQy U)
theorem sgVelY_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : sgVelY ρ φ U = pceDivCoeff ρ φ (stateHeight U) (stateQy U) := rfl

@[simp, grind =] theorem sgVelX_mkSgState {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (h qx qy : Fin K → ℝ) :
    sgVelX ρ φ (mkSgState h qx qy) = pceDivCoeff ρ φ h qx := rfl
@[simp, grind =] theorem sgVelY_mkSgState {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (h qx qy : Fin K → ℝ) :
    sgVelY ρ φ (mkSgState h qx qy) = pceDivCoeff ρ φ h qy := rfl

/-- Defining relation $\mathcal{P}(\widehat{h})\widehat{u} = \widehat{q^x}$. -/
theorem pceMulMatrix_mulVec_sgVelX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    {φ : Fin K → Ω → ℝ} {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    pceMulMatrix ρ φ (stateHeight U) *ᵥ sgVelX ρ φ U = stateQx U :=
  pceMulMatrix_mulVec_pceDivCoeff ρ hU (stateQx U)

/-- Defining relation $\mathcal{P}(\widehat{h})\widehat{v} = \widehat{q^y}$. -/
theorem pceMulMatrix_mulVec_sgVelY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    {φ : Fin K → Ω → ℝ} {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    pceMulMatrix ρ φ (stateHeight U) *ᵥ sgVelY ρ φ U = stateQy U :=
  pceMulMatrix_mulVec_pceDivCoeff ρ hU (stateQy U)

/-- Stochastic Galerkin $x$-flux `\eqref{eq:sgfluxes}`. -/
def sgFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Fin 3 × Fin K → ℝ :=
  mkSgState (stateQx U) (pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelX ρ φ U +
    ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U))
    (pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelY ρ φ U)
theorem sgFluxX_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : sgFluxX ρ φ g U = mkSgState (stateQx U)
      (pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelX ρ φ U +
        ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U))
      (pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelY ρ φ U) := rfl

/-- Stochastic Galerkin $y$-flux `\eqref{eq:sgfluxes}`. -/
def sgFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Fin 3 × Fin K → ℝ :=
  mkSgState (stateQy U) (pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelX ρ φ U)
    (pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelY ρ φ U +
      ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U))
theorem sgFluxY_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : sgFluxY ρ φ g U = mkSgState (stateQy U)
      (pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelX ρ φ U)
      (pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelY ρ φ U +
        ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U)) := rfl

/-- Stochastic Galerkin topography source `\eqref{eq:sgsource}`. -/
def sgSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) (Bx By : Fin K → ℝ) : Fin 3 × Fin K → ℝ :=
  mkSgState 0 ((-g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ Bx))
    ((-g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ By))
theorem sgSource_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) (Bx By : Fin K → ℝ) : sgSource ρ φ g U Bx By = mkSgState 0
      ((-g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ Bx))
      ((-g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ By)) := rfl

@[simp, grind =] theorem stateHeight_sgFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateHeight (sgFluxX ρ φ g U) = stateQx U := rfl
@[simp, grind =] theorem stateQx_sgFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateQx (sgFluxX ρ φ g U) = pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelX ρ φ U +
      ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U) := rfl
@[simp, grind =] theorem stateQy_sgFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateQy (sgFluxX ρ φ g U) = pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelY ρ φ U := rfl
@[simp, grind =] theorem stateHeight_sgFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateHeight (sgFluxY ρ φ g U) = stateQy U := rfl
@[simp, grind =] theorem stateQx_sgFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateQx (sgFluxY ρ φ g U) = pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelX ρ φ U := rfl
@[simp, grind =] theorem stateQy_sgFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    stateQy (sgFluxY ρ φ g U) = pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelY ρ φ U +
      ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U) := rfl
@[simp, grind =] theorem stateHeight_sgSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (Bx By : Fin K → ℝ) :
    stateHeight (sgSource ρ φ g U Bx By) = 0 := rfl
@[simp, grind =] theorem stateQx_sgSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (Bx By : Fin K → ℝ) :
    stateQx (sgSource ρ φ g U Bx By) = (-g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ Bx) := rfl
@[simp, grind =] theorem stateQy_sgSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (Bx By : Fin K → ℝ) :
    stateQy (sgSource ρ φ g U Bx By) = (-g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ By) := rfl

/-- At $K = 1$, $\mathcal{P}(a)$ reduces to scalar multiplication $a_0 I$. -/
theorem pceMulMatrix_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (a : Fin 1 → ℝ) :
    pceMulMatrix ρ φ a = a 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hz : zeroIdx hφ = 0 := Fin.ext (val_zeroIdx hφ)
  have ha : a = Pi.single (zeroIdx hφ) (a 0) := by ext k; fin_cases k; simp [hz]
  conv_lhs => rw [ha]; exact pceMulMatrix_single_zero hφ (a 0)

private lemma pceDivCoeff_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (h q : Fin 1 → ℝ) (hh : h 0 ≠ 0) :
    pceDivCoeff ρ φ h q = fun _ ↦ q 0 / h 0 := by
  have hinv : (h 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (h 0)⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      mul_inv_cancel₀ hh, one_smul])
  ext k; fin_cases k
  rw [pceDivCoeff_def, pceMulMatrix_finOne hφ, hinv, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]; simp

/-- Deterministic $K = 1$ specialization of `sgVelX`. -/
theorem sgVelX_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) (U : Fin 3 × Fin 1 → ℝ) (hh : stateHeight U 0 ≠ 0) :
    sgVelX ρ φ U = fun _ ↦ stateQx U 0 / stateHeight U 0 := pceDivCoeff_finOne hφ _ _ hh

/-- Deterministic $K = 1$ specialization of `sgVelY`. -/
theorem sgVelY_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) (U : Fin 3 × Fin 1 → ℝ) (hh : stateHeight U 0 ≠ 0) :
    sgVelY ρ φ U = fun _ ↦ stateQy U 0 / stateHeight U 0 := pceDivCoeff_finOne hφ _ _ hh

/-- Deterministic $K = 1$ specialization of `sgFluxX` `\eqref{eq:sgfluxes}`. -/
theorem sgFluxX_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) (g : ℝ) (U : Fin 3 × Fin 1 → ℝ) (hh : stateHeight U 0 ≠ 0) :
    sgFluxX ρ φ g U = mkSgState (stateQx U)
      (fun _ ↦ stateQx U 0 ^ 2 / stateHeight U 0 + 1 / 2 * g * stateHeight U 0 ^ 2)
      (fun _ ↦ stateQx U 0 * stateQy U 0 / stateHeight U 0) := by
  refine sgState_ext rfl ?_ ?_ <;> · ext k; fin_cases k; simp only [stateQx_sgFluxX,
    stateQy_sgFluxX, stateQx_mkSgState, stateQy_mkSgState, pceMulMatrix_finOne hφ,
    sgVelX_finOne hφ U hh, sgVelY_finOne hφ U hh, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta]; ring

/-- Deterministic $K = 1$ specialization of `sgFluxY` `\eqref{eq:sgfluxes}`. -/
theorem sgFluxY_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) (g : ℝ) (U : Fin 3 × Fin 1 → ℝ) (hh : stateHeight U 0 ≠ 0) :
    sgFluxY ρ φ g U = mkSgState (stateQy U) (fun _ ↦ stateQy U 0 * stateQx U 0 / stateHeight U 0)
      (fun _ ↦ stateQy U 0 ^ 2 / stateHeight U 0 + 1 / 2 * g * stateHeight U 0 ^ 2) := by
  refine sgState_ext rfl ?_ ?_ <;> · ext k; fin_cases k; simp only [stateQx_sgFluxY,
    stateQy_sgFluxY, stateQx_mkSgState, stateQy_mkSgState, pceMulMatrix_finOne hφ,
    sgVelX_finOne hφ U hh, sgVelY_finOne hφ U hh, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta]; ring

/-- Deterministic $K = 1$ specialization of `sgSource` `\eqref{eq:sgsource}`. -/
theorem sgSource_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) (g : ℝ) (U : Fin 3 × Fin 1 → ℝ) (Bx By : Fin 1 → ℝ) :
    sgSource ρ φ g U Bx By = mkSgState 0 (fun _ ↦ -g * stateHeight U 0 * Bx 0)
      (fun _ ↦ -g * stateHeight U 0 * By 0) := by
  refine sgState_ext rfl ?_ ?_ <;> · ext k; fin_cases k; simp only [stateQx_sgSource,
    stateQy_sgSource, stateQx_mkSgState, stateQy_mkSgState, pceMulMatrix_finOne hφ,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Fin.zero_eta]; ring

/-- Zero $x$-discharge yields zero $x$-velocity PCE. -/
theorem sgVelX_of_stateQx_eq_zero {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) {U : Fin 3 × Fin K → ℝ} (hqx : stateQx U = 0) : sgVelX ρ φ U = 0 := by
  rw [sgVelX_def, pceDivCoeff_def, hqx, Matrix.mulVec_zero]

/-- Zero $y$-discharge yields zero $y$-velocity PCE. -/
theorem sgVelY_of_stateQy_eq_zero {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) {U : Fin 3 × Fin K → ℝ} (hqy : stateQy U = 0) : sgVelY ρ φ U = 0 := by
  rw [sgVelY_def, pceDivCoeff_def, hqy, Matrix.mulVec_zero]

/-- Lake-at-rest $x$-flux when $\widehat{q^x} = 0$. -/
theorem sgFluxX_lakeAtRest {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ} (hqx : stateQx U = 0) :
    sgFluxX ρ φ g U =
      mkSgState 0 (((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U)) 0 := by
  simp [sgFluxX_def, hqx]

/-- Lake-at-rest $y$-flux when $\widehat{q^y} = 0$. -/
theorem sgFluxY_lakeAtRest {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ} (hqy : stateQy U = 0) :
    sgFluxY ρ φ g U =
      mkSgState 0 0 (((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U)) := by
  simp [sgFluxY_def, hqy]

/-- Lake-at-rest $x$- and $y$-fluxes when $\widehat{q^x} = \widehat{q^y} = 0$. -/
theorem sgFlux_lakeAtRest {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ} (hqx : stateQx U = 0)
    (hqy : stateQy U = 0) :
    sgFluxX ρ φ g U =
        mkSgState 0 (((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U)) 0 ∧
      sgFluxY ρ φ g U =
        mkSgState 0 0
          (((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight U) *ᵥ stateHeight U)) :=
  ⟨sgFluxX_lakeAtRest ρ φ g hqx, sgFluxY_lakeAtRest ρ φ g hqy⟩

end FluxAndSource

noncomputable section JacobiansAndDifferentiability

/-- Flux Jacobian $\frac{\partial \widehat{F}}{\partial \widehat{U}}$ `\eqref{eq:x-jacobian}`. -/
def sgFluxXJac {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqx := pceMulMatrix ρ φ (stateQx U)
  let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U); let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
  block3 fun a b ↦ match a, b with
    | 0, 1 => 1 | 1, 0 => g • Ph - Pqx * Ph⁻¹ * Pu | 1, 1 => Pqx * Ph⁻¹ + Pu
    | 2, 0 => -(Pqx * Ph⁻¹ * Pv) | 2, 1 => Pv | 2, 2 => Pqx * Ph⁻¹ | _, _ => 0
theorem sgFluxXJac_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : sgFluxXJac ρ φ g U =
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqx := pceMulMatrix ρ φ (stateQx U)
      let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U); let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
      block3 fun a b ↦ match a, b with
        | 0, 1 => 1 | 1, 0 => g • Ph - Pqx * Ph⁻¹ * Pu | 1, 1 => Pqx * Ph⁻¹ + Pu
        | 2, 0 => -(Pqx * Ph⁻¹ * Pv) | 2, 1 => Pv | 2, 2 => Pqx * Ph⁻¹ | _, _ => 0 := rfl

/-- Flux Jacobian $\frac{\partial \widehat{G}}{\partial \widehat{U}}$ `\eqref{eq:y-jacobian}`. -/
def sgFluxYJac {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqy := pceMulMatrix ρ φ (stateQy U)
  let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U); let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
  block3 fun a b ↦ match a, b with
    | 0, 2 => 1 | 1, 0 => -(Pqy * Ph⁻¹ * Pu) | 1, 1 => Pqy * Ph⁻¹ | 1, 2 => Pu
    | 2, 0 => g • Ph - Pqy * Ph⁻¹ * Pv | 2, 2 => Pqy * Ph⁻¹ + Pv | _, _ => 0
theorem sgFluxYJac_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : sgFluxYJac ρ φ g U =
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqy := pceMulMatrix ρ φ (stateQy U)
      let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U); let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
      block3 fun a b ↦ match a, b with
        | 0, 2 => 1 | 1, 0 => -(Pqy * Ph⁻¹ * Pu) | 1, 1 => Pqy * Ph⁻¹ | 1, 2 => Pu
        | 2, 0 => g • Ph - Pqy * Ph⁻¹ * Pv | 2, 2 => Pqy * Ph⁻¹ + Pv | _, _ => 0 := rfl

@[simp, grind =] theorem sgFluxXJac_mulVec {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U dU : Fin 3 × Fin K → ℝ) :
    sgFluxXJac ρ φ g U *ᵥ dU = mkSgState (stateQx dU)
      ((g • pceMulMatrix ρ φ (stateHeight U) - pceMulMatrix ρ φ (stateQx U) *
          (pceMulMatrix ρ φ (stateHeight U))⁻¹ * pceMulMatrix ρ φ (sgVelX ρ φ U)) *ᵥ
          stateHeight dU +
        (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ +
          pceMulMatrix ρ φ (sgVelX ρ φ U)) *ᵥ stateQx dU)
      (-(pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ *
          pceMulMatrix ρ φ (sgVelY ρ φ U)) *ᵥ stateHeight dU +
        pceMulMatrix ρ φ (sgVelY ρ φ U) *ᵥ stateQx dU +
        (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹) *ᵥ stateQy dU) := by
  rw [sgFluxXJac_def, block3_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, add_zero]

@[simp, grind =] theorem sgFluxYJac_mulVec {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U dU : Fin 3 × Fin K → ℝ) :
    sgFluxYJac ρ φ g U *ᵥ dU = mkSgState (stateQy dU)
      (-(pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ *
          pceMulMatrix ρ φ (sgVelX ρ φ U)) *ᵥ stateHeight dU +
        (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹) *ᵥ stateQx dU +
        pceMulMatrix ρ φ (sgVelX ρ φ U) *ᵥ stateQy dU)
      ((g • pceMulMatrix ρ φ (stateHeight U) - pceMulMatrix ρ φ (stateQy U) *
          (pceMulMatrix ρ φ (stateHeight U))⁻¹ * pceMulMatrix ρ φ (sgVelY ρ φ U)) *ᵥ
          stateHeight dU +
        (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ +
          pceMulMatrix ρ φ (sgVelY ρ φ U)) *ᵥ stateQy dU) := by
  rw [sgFluxYJac_def, block3_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, add_zero]

section FDerivProofs

open scoped Matrix.Norms.Operator

private def pceMulCLM {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) : (Fin K → ℝ) →L[ℝ] Matrix (Fin K) (Fin K) ℝ :=
  (pceMulLin ρ φ).toContinuousLinearMap

private def mulVecCLM (K : ℕ) :
    Matrix (Fin K) (Fin K) ℝ →L[ℝ] (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ((LinearMap.toContinuousLinearMap : ((Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ)) ≃ₗ[ℝ]
    ((Fin K → ℝ) →L[ℝ] (Fin K → ℝ))).toLinearMap.comp
      (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

private lemma mulVecCLM_apply {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    mulVecCLM K M v = M *ᵥ v := rfl

private lemma hasFDerivAt_pceMulMatrix_inv {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    HasFDerivAt (fun V ↦ (pceMulMatrix ρ φ (stateHeight V))⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin K) (Fin K) ℝ)
          (pceMulMatrix ρ φ (stateHeight U))⁻¹ (pceMulMatrix ρ φ (stateHeight U))⁻¹).comp
        ((pceMulCLM ρ φ).comp (stateHeightCLM K))) U := by
  let u₀ : (Matrix (Fin K) (Fin K) ℝ)ˣ := ((Matrix.isUnit_iff_isUnit_det _).mpr hU).unit
  have hu₀ : (u₀ : Matrix (Fin K) (Fin K) ℝ) = pceMulMatrix ρ φ (stateHeight U) := rfl
  have hu₀_inv : (↑u₀⁻¹ : Matrix (Fin K) (Fin K) ℝ) =
      (pceMulMatrix ρ φ (stateHeight U))⁻¹ := by rw [Matrix.coe_units_inv, hu₀]
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u₀
  rw [hu₀, hu₀_inv] at hinv
  have hPh : HasFDerivAt (fun V ↦ pceMulMatrix ρ φ (stateHeight V))
      ((pceMulCLM ρ φ).comp (stateHeightCLM K)) U :=
    (pceMulCLM ρ φ).hasFDerivAt.comp U (stateHeightCLM K).hasFDerivAt
  simpa only [Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse] using hinv.comp U hPh

private lemma hasFDerivAt_pceDivCoeff_state {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) {q : (Fin 3 × Fin K → ℝ) → (Fin K → ℝ)}
    {q' : (Fin 3 × Fin K → ℝ) →L[ℝ] (Fin K → ℝ)} {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) (hq : HasFDerivAt q q' U) :
    HasFDerivAt (fun V ↦ pceDivCoeff ρ φ (stateHeight V) (q V))
      (-((mulVecCLM K (pceMulMatrix ρ φ (stateHeight U))⁻¹).comp
          ((mulVecCLM K (pceMulMatrix ρ φ (pceDivCoeff ρ φ (stateHeight U) (q U)))).comp
            (stateHeightCLM K))) +
        (mulVecCLM K (pceMulMatrix ρ φ (stateHeight U))⁻¹).comp q') U := by
  refine ((mulVecCLM K).hasFDerivAt_of_bilinear
    (hasFDerivAt_pceMulMatrix_inv ρ φ hU) hq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dU ↦ ?_
  change (pceMulMatrix ρ φ (stateHeight U))⁻¹ *ᵥ q' dU +
      (-((pceMulMatrix ρ φ (stateHeight U))⁻¹ * pceMulMatrix ρ φ (stateHeight dU) *
        (pceMulMatrix ρ φ (stateHeight U))⁻¹)) *ᵥ q U =
    -((pceMulMatrix ρ φ (stateHeight U))⁻¹ *ᵥ
        (pceMulMatrix ρ φ (pceDivCoeff ρ φ (stateHeight U) (q U)) *ᵥ stateHeight dU)) +
      (pceMulMatrix ρ φ (stateHeight U))⁻¹ *ᵥ q' dU
  rw [Matrix.neg_mulVec]
  simp_rw [← Matrix.mulVec_mulVec, ← pceDivCoeff_def]
  rw [pceMulMatrix_mulVec_comm ρ φ (stateHeight dU), add_comm]

private lemma hasFDerivAt_sgProd {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) {q w : (Fin 3 × Fin K → ℝ) → (Fin K → ℝ)}
    {q' w' : (Fin 3 × Fin K → ℝ) →L[ℝ] (Fin K → ℝ)} {U : Fin 3 × Fin K → ℝ}
    (hq : HasFDerivAt q q' U) (hw : HasFDerivAt w w' U) :
    HasFDerivAt (fun V ↦ pceMulMatrix ρ φ (q V) *ᵥ w V)
      ((mulVecCLM K (pceMulMatrix ρ φ (q U))).comp w' +
        (mulVecCLM K (pceMulMatrix ρ φ (w U))).comp q') U := by
  have hPq : HasFDerivAt (fun V ↦ pceMulMatrix ρ φ (q V)) ((pceMulCLM ρ φ).comp q') U :=
    (pceMulCLM ρ φ).hasFDerivAt.comp U hq
  refine ((mulVecCLM K).hasFDerivAt_of_bilinear hPq hw).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dU ↦ ?_
  change pceMulMatrix ρ φ (q U) *ᵥ w' dU + pceMulMatrix ρ φ (q' dU) *ᵥ w U =
    pceMulMatrix ρ φ (q U) *ᵥ w' dU + pceMulMatrix ρ φ (w U) *ᵥ q' dU
  rw [pceMulMatrix_mulVec_comm ρ φ (q' dU) (w U)]

private lemma hasFDerivAt_sgDiagFlux {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {q : (Fin 3 × Fin K → ℝ) → (Fin K → ℝ)}
    {q' : (Fin 3 × Fin K → ℝ) →L[ℝ] (Fin K → ℝ)} {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) (hq : HasFDerivAt q q' U) :
    HasFDerivAt (fun V ↦ pceMulMatrix ρ φ (q V) *ᵥ pceDivCoeff ρ φ (stateHeight V) (q V) +
        ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (stateHeight V) *ᵥ stateHeight V))
      ((mulVecCLM K (g • pceMulMatrix ρ φ (stateHeight U) -
          pceMulMatrix ρ φ (q U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ *
            pceMulMatrix ρ φ (pceDivCoeff ρ φ (stateHeight U) (q U)))).comp (stateHeightCLM K) +
        (mulVecCLM K (pceMulMatrix ρ φ (q U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ +
          pceMulMatrix ρ φ (pceDivCoeff ρ φ (stateHeight U) (q U)))).comp q') U := by
  have hH : HasFDerivAt stateHeight (stateHeightCLM K) U := (stateHeightCLM K).hasFDerivAt
  refine ((hasFDerivAt_sgProd ρ φ hq (hasFDerivAt_pceDivCoeff_state ρ φ hU hq)).add
    ((hasFDerivAt_sgProd ρ φ hH hH).const_smul ((1 / 2 : ℝ) * g))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dU ↦ ?_; ext k
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    stateHeightCLM_apply, mulVecCLM_apply, Matrix.mul_assoc, Matrix.mulVec_add, Matrix.mulVec_neg,
    Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_sgCrossFlux {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) {q r : (Fin 3 × Fin K → ℝ) → (Fin K → ℝ)}
    {q' r' : (Fin 3 × Fin K → ℝ) →L[ℝ] (Fin K → ℝ)} {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det)
    (hq : HasFDerivAt q q' U) (hr : HasFDerivAt r r' U) :
    HasFDerivAt (fun V ↦ pceMulMatrix ρ φ (q V) *ᵥ pceDivCoeff ρ φ (stateHeight V) (r V))
      ((mulVecCLM K (-(pceMulMatrix ρ φ (q U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ *
          pceMulMatrix ρ φ (pceDivCoeff ρ φ (stateHeight U) (r U))))).comp (stateHeightCLM K) +
        (mulVecCLM K (pceMulMatrix ρ φ (pceDivCoeff ρ φ (stateHeight U) (r U)))).comp q' +
        (mulVecCLM K (pceMulMatrix ρ φ (q U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)).comp r')
      U := by
  refine (hasFDerivAt_sgProd ρ φ hq (hasFDerivAt_pceDivCoeff_state ρ φ hU hr)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dU ↦ ?_; ext k
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, stateHeightCLM_apply,
    mulVecCLM_apply, Matrix.mul_assoc, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec, Pi.add_apply, Pi.neg_apply]
  ring

end FDerivProofs

/-- True Fréchet differentiability of `sgFluxX ρ φ g` with Jacobian `sgFluxXJac ρ φ g U`. -/
theorem hasFDerivAt_sgFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    HasFDerivAt (sgFluxX ρ φ g)
      (Matrix.toLin' (sgFluxXJac ρ φ g U)).toContinuousLinearMap U := by
  have hQx : HasFDerivAt stateQx (stateQxCLM K) U := (stateQxCLM K).hasFDerivAt
  have hQy : HasFDerivAt stateQy (stateQyCLM K) U := (stateQyCLM K).hasFDerivAt
  refine ((mkSgStateCLM K).hasFDerivAt.comp U
    (hQx.prodMk ((hasFDerivAt_sgDiagFlux ρ φ g hU hQx).prodMk
      (hasFDerivAt_sgCrossFlux ρ φ hU hQx hQy)))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dU ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, sgFluxXJac_mulVec]; rfl

/-- Differentiability of `sgFluxX ρ φ g` at `U` with invertible $\mathcal{P}(\widehat{h})$. -/
theorem differentiableAt_sgFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    DifferentiableAt ℝ (sgFluxX ρ φ g) U := (hasFDerivAt_sgFluxX ρ φ g hU).differentiableAt

/-- Exact Fréchet derivative of `sgFluxX ρ φ g` at `U`. -/
theorem fderiv_sgFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    fderiv ℝ (sgFluxX ρ φ g) U = (Matrix.toLin' (sgFluxXJac ρ φ g U)).toContinuousLinearMap :=
  (hasFDerivAt_sgFluxX ρ φ g hU).fderiv

/-- True Fréchet differentiability of `sgFluxY ρ φ g` with Jacobian `sgFluxYJac ρ φ g U`. -/
theorem hasFDerivAt_sgFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    HasFDerivAt (sgFluxY ρ φ g)
      (Matrix.toLin' (sgFluxYJac ρ φ g U)).toContinuousLinearMap U := by
  have hQx : HasFDerivAt stateQx (stateQxCLM K) U := (stateQxCLM K).hasFDerivAt
  have hQy : HasFDerivAt stateQy (stateQyCLM K) U := (stateQyCLM K).hasFDerivAt
  refine ((mkSgStateCLM K).hasFDerivAt.comp U
    (hQy.prodMk ((hasFDerivAt_sgCrossFlux ρ φ hU hQy hQx).prodMk
      (hasFDerivAt_sgDiagFlux ρ φ g hU hQy)))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dU ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, sgFluxYJac_mulVec]
  refine sgState_ext rfl ?_ rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    mkSgStateCLM_apply, stateQxCLM_apply, stateQyCLM_apply, stateHeightCLM_apply, mulVecCLM_apply,
    stateQx_mkSgState, Matrix.neg_mulVec, sgVelX_def]
  abel

/-- Differentiability of `sgFluxY ρ φ g` at `U` with invertible $\mathcal{P}(\widehat{h})$. -/
theorem differentiableAt_sgFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    DifferentiableAt ℝ (sgFluxY ρ φ g) U := (hasFDerivAt_sgFluxY ρ φ g hU).differentiableAt

/-- Exact Fréchet derivative of `sgFluxY ρ φ g` at `U`. -/
theorem fderiv_sgFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) :
    fderiv ℝ (sgFluxY ρ φ g) U = (Matrix.toLin' (sgFluxYJac ρ φ g U)).toContinuousLinearMap :=
  (hasFDerivAt_sgFluxY ρ φ g hU).fderiv

end JacobiansAndDifferentiability

noncomputable section CrossFluxDiscrepancy

/-- Discrepancy between `\eqref{eq:sg-assump-2}` and `\eqref{eq:sg-assump-3}`:
$\mathcal{P}(\widehat{q^x}) \widehat{v} - \mathcal{P}(\widehat{q^y}) \widehat{u}$. -/
def sgCrossFluxDiscrepancy {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ :=
  pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelY ρ φ U - pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelX ρ φ U
theorem sgCrossFluxDiscrepancy_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (U : Fin 3 × Fin K → ℝ) : sgCrossFluxDiscrepancy ρ φ U =
      pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelY ρ φ U -
        pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelX ρ φ U := rfl

/-- Cross-flux discrepancy as the $y$-momentum of `sgFluxX` minus $x$-momentum of `sgFluxY`. -/
theorem sgCrossFluxDiscrepancy_eq_stateQy_sgFluxX_sub_stateQx_sgFluxY {Ω : Type*}
    [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ)
    (U : Fin 3 × Fin K → ℝ) :
    sgCrossFluxDiscrepancy ρ φ U = stateQy (sgFluxX ρ φ g U) - stateQx (sgFluxY ρ φ g U) := rfl

/-- Expanded matrix-inverse representation of `sgCrossFluxDiscrepancy`. -/
theorem sgCrossFluxDiscrepancy_eq_mul_inv {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (U : Fin 3 × Fin K → ℝ) : sgCrossFluxDiscrepancy ρ φ U =
      (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹) *ᵥ stateQy U -
        (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹) *ᵥ stateQx U := by
  simp only [sgCrossFluxDiscrepancy_def, sgVelX_def, sgVelY_def, pceDivCoeff_def,
    Matrix.mulVec_mulVec]

/-- Commutator form of `sgCrossFluxDiscrepancy`. -/
theorem sgCrossFluxDiscrepancy_eq_commutator {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (U : Fin 3 × Fin K → ℝ) :
    sgCrossFluxDiscrepancy ρ φ U =
      (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ -
          (pceMulMatrix ρ φ (stateHeight U))⁻¹ * pceMulMatrix ρ φ (stateQx U)) *ᵥ stateQy U -
        (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ -
            (pceMulMatrix ρ φ (stateHeight U))⁻¹ * pceMulMatrix ρ φ (stateQy U)) *ᵥ
          stateQx U := by
  rw [sgCrossFluxDiscrepancy_eq_mul_inv]
  simp only [Matrix.sub_mulVec]; simp_rw [← Matrix.mulVec_mulVec]
  rw [pceMulMatrix_mulVec_comm ρ φ (stateQx U) (stateQy U)]; abel

private lemma commute_nonsing_inv_left {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsUnit A.det) (hAB : Commute A B) : Commute A⁻¹ B := by
  change A⁻¹ * B = B * A⁻¹
  calc A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = B * A⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc A⁻¹ B A, hAB.symm.eq, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- `sgCrossFluxDiscrepancy` vanishes when $\mathcal{P}(\widehat{h})$ is invertible and commutes
with $\mathcal{P}(\widehat{q^x})$ and $\mathcal{P}(\widehat{q^y})$. -/
theorem sgCrossFluxDiscrepancy_eq_zero_of_commute {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det)
    (hx : Commute (pceMulMatrix ρ φ (stateHeight U)) (pceMulMatrix ρ φ (stateQx U)))
    (hy : Commute (pceMulMatrix ρ φ (stateHeight U)) (pceMulMatrix ρ φ (stateQy U))) :
    sgCrossFluxDiscrepancy ρ φ U = 0 := by
  rw [sgCrossFluxDiscrepancy_eq_commutator]
  simp [(commute_nonsing_inv_left hU hx).symm.eq, (commute_nonsing_inv_left hU hy).symm.eq]

/-- `sgCrossFluxDiscrepancy` vanishes when all multiplication matrices commute and
$\mathcal{P}(\widehat{h})$ is invertible. -/
theorem sgCrossFluxDiscrepancy_eq_zero_of_forall_commute {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ) {U : Fin 3 × Fin K → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det)
    (hcomm : ∀ a b : Fin K → ℝ, Commute (pceMulMatrix ρ φ a) (pceMulMatrix ρ φ b)) :
    sgCrossFluxDiscrepancy ρ φ U = 0 :=
  sgCrossFluxDiscrepancy_eq_zero_of_commute ρ φ hU
    (hcomm (stateHeight U) (stateQx U)) (hcomm (stateHeight U) (stateQy U))

/-- For $K = 1$, all pseudo-spectral multiplication matrices commute. -/
theorem pceMulMatrix_commute_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (a b : Fin 1 → ℝ) :
    Commute (pceMulMatrix ρ φ a) (pceMulMatrix ρ φ b) := by
  rw [pceMulMatrix_finOne hφ a, pceMulMatrix_finOne hφ b]
  exact (Commute.one_left _).smul_left _ |>.smul_right _

/-- For $K = 2$, all pseudo-spectral multiplication matrices commute since $\mathcal{M}_0 = I$. -/
theorem pceMulMatrix_commute_finTwo {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 2 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (a b : Fin 2 → ℝ) :
    Commute (pceMulMatrix ρ φ a) (pceMulMatrix ρ φ b) := by
  have hM0 : pceStructMatrix ρ φ 0 = 1 :=
    (Fin.ext (val_zeroIdx hφ) : zeroIdx hφ = 0) ▸ pceStructMatrix_zeroIdx hφ
  have ha : pceMulMatrix ρ φ a = a 0 • 1 + a 1 • pceStructMatrix ρ φ 1 := by
    rw [pceMulMatrix_def, Fin.sum_univ_two, hM0]
  have hb : pceMulMatrix ρ φ b = b 0 • 1 + b 1 • pceStructMatrix ρ φ 1 := by
    rw [pceMulMatrix_def, Fin.sum_univ_two, hM0]
  rw [ha, hb]
  change (a 0 • 1 + a 1 • pceStructMatrix ρ φ 1) * (b 0 • 1 + b 1 • pceStructMatrix ρ φ 1) =
    (b 0 • 1 + b 1 • pceStructMatrix ρ φ 1) * (a 0 • 1 + a 1 • pceStructMatrix ρ φ 1)
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, mul_comm (a 0), mul_comm (a 1)]
  abel

/-- For $K = 1$ with nonzero height, the cross-flux discrepancy vanishes identically. -/
theorem sgCrossFluxDiscrepancy_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) {U : Fin 3 × Fin 1 → ℝ}
    (hh : stateHeight U 0 ≠ 0) : sgCrossFluxDiscrepancy ρ φ U = 0 := by
  have hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det := by
    rw [pceMulMatrix_finOne hφ, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one,
      mul_one]
    exact isUnit_iff_ne_zero.mpr hh
  exact sgCrossFluxDiscrepancy_eq_zero_of_forall_commute ρ φ hU (pceMulMatrix_commute_finOne hφ)

/-- For $K = 2$ with invertible $\mathcal{P}(\widehat{h})$, the cross-flux discrepancy vanishes. -/
theorem sgCrossFluxDiscrepancy_finTwo {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 2 → Ω → ℝ} (hφ : IsPceBasis ρ φ) {U : Fin 3 × Fin 2 → ℝ}
    (hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det) : sgCrossFluxDiscrepancy ρ φ U = 0 :=
  sgCrossFluxDiscrepancy_eq_zero_of_forall_commute ρ φ hU (pceMulMatrix_commute_finTwo hφ)

/-- For deterministic nonzero water height $\widehat{h} = c\,e_0$, the cross-flux discrepancy
vanishes. -/
theorem sgCrossFluxDiscrepancy_of_deterministicHeight {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) {U : Fin 3 × Fin K → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hh : stateHeight U = Pi.single (zeroIdx hφ) c) :
    sgCrossFluxDiscrepancy ρ φ U = 0 := by
  have hPh : pceMulMatrix ρ φ (stateHeight U) = c • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    rw [hh, pceMulMatrix_single_zero hφ c]
  have hU : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det := by
    rw [hPh, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero K hc)
  exact sgCrossFluxDiscrepancy_eq_zero_of_commute ρ φ hU
    (by rw [hPh]; exact (Commute.one_left _).smul_left c)
    (by rw [hPh]; exact (Commute.one_left _).smul_left c)

/-- At $K = 3$, `\eqref{eq:sg-assump-2}` and `\eqref{eq:sg-assump-3}` differ in general. -/
theorem exists_sgCrossFluxDiscrepancy_ne_zero :
    ∃ (ρ : Measure (Fin 4)) (φ : Fin 3 → Fin 4 → ℝ) (U : Fin 3 × Fin 3 → ℝ),
      IsPceBasis ρ φ ∧ IsUnit (pceMulMatrix ρ φ (stateHeight U)).det ∧
        sgCrossFluxDiscrepancy ρ φ U ≠ 0 := by
  let ρ : Measure (Fin 4) := ((1 / 4 : ENNReal)) • Measure.count
  let φ : Fin 3 → Fin 4 → ℝ := fun k i ↦ match k, i with
    | 0, _ => 1 | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => -1
  have : IsFiniteMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hint_eq : ∀ f : Fin 4 → ℝ, ∫ ω, f ω ∂ρ = (1 / 4 : ℝ) * ∑ ω : Fin 4, f ω := fun f ↦ by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, smul_eq_mul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Fin.sum_univ_four]
  have hφ : IsPceBasis ρ φ :=
    { pos_dim := by norm_num, phi_zero := fun _ ↦ rfl, measurable := fun _ ↦ measurable_of_finite _
      integrable_mul := fun _ _ ↦ Integrable.of_finite
      integrable_triple := fun _ _ _ ↦ Integrable.of_finite
      integral_mul := fun k l ↦ by
        rw [hint_eq]; fin_cases k <;> fin_cases l <;> norm_num [φ, Fin.sum_univ_four] }
  let h : Fin 3 → ℝ := ![1, 1 / 2, 0]; let qx : Fin 3 → ℝ := ![0, 0, 1]
  let qy : Fin 3 → ℝ := ![0, 1, 0]; let U := mkSgState h qx qy
  have hM1 : pceStructMatrix ρ φ 1 = Matrix.of fun i j : Fin 3 ↦
      match i, j with | 0, 1 => (1 : ℝ) | 1, 0 => 1 | _, _ => 0 := by
    ext i j; rw [pceStructMatrix_apply, hint_eq]
    fin_cases i <;> fin_cases j <;> norm_num [φ, Fin.sum_univ_four]
  have hM2 : pceStructMatrix ρ φ 2 = Matrix.of fun i j : Fin 3 ↦
      match i, j with | 0, 2 => (1 : ℝ) | 2, 0 => 1 | _, _ => 0 := by
    ext i j; rw [pceStructMatrix_apply, hint_eq]
    fin_cases i <;> fin_cases j <;> norm_num [φ, Fin.sum_univ_four]
  have hM0 : pceStructMatrix ρ φ 0 = 1 :=
    (Fin.ext (val_zeroIdx hφ) : zeroIdx hφ = 0) ▸ pceStructMatrix_zeroIdx hφ
  have hPh : pceMulMatrix ρ φ h = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => (1 : ℝ) | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
    ext i j; rw [pceMulMatrix_def, Fin.sum_univ_three, hM0, hM1, hM2]
    fin_cases i <;> fin_cases j <;> norm_num [h]
  have hPh_inv : (pceMulMatrix ρ φ h)⁻¹ = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => (4 / 3 : ℝ) | 0, 1 => -2 / 3 | 1, 0 => -2 / 3 | 1, 1 => 4 / 3
      | 2, 2 => 1 | _, _ => 0 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [hPh, Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> norm_num
  have hU_det : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := (pceMulMatrix ρ φ h)⁻¹) ?_; ext i j
    change (pceMulMatrix ρ φ h * (pceMulMatrix ρ φ h)⁻¹) i j = (1 : Matrix _ _ ℝ) i j
    rw [hPh_inv, hPh, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num
  have hPqx : pceMulMatrix ρ φ qx = pceStructMatrix ρ φ 2 := by
    rw [pceMulMatrix_def, Fin.sum_univ_three]; simp [qx]
  have hPqy : pceMulMatrix ρ φ qy = pceStructMatrix ρ φ 1 := by
    rw [pceMulMatrix_def, Fin.sum_univ_three]; simp [qy]
  refine ⟨ρ, φ, U, hφ, hU_det, fun h0 ↦ ?_⟩
  have h2 := congrFun h0 2
  simp only [U, sgCrossFluxDiscrepancy_def, sgVelX_mkSgState, sgVelY_mkSgState, stateQx_mkSgState,
    stateQy_mkSgState, pceDivCoeff_def, hPqx, hPqy, hM1, hM2, hPh_inv, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Pi.sub_apply, Pi.zero_apply] at h2
  norm_num [qx, qy] at h2

end CrossFluxDiscrepancy

noncomputable section SpectralReduction

/-- Reduced $x$-flux Jacobian obtained by zeroing row-2 off-diagonal blocks. -/
def sgFluxXJacReduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqx := pceMulMatrix ρ φ (stateQx U)
  let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U)
  block3 fun a b ↦ match a, b with
    | 0, 1 => 1 | 1, 0 => g • Ph - Pqx * Ph⁻¹ * Pu | 1, 1 => Pqx * Ph⁻¹ + Pu
    | 2, 2 => Pqx * Ph⁻¹ | _, _ => 0
theorem sgFluxXJacReduced_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) : sgFluxXJacReduced ρ φ g U =
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqx := pceMulMatrix ρ φ (stateQx U)
      let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U)
      block3 fun a b ↦ match a, b with
        | 0, 1 => 1 | 1, 0 => g • Ph - Pqx * Ph⁻¹ * Pu | 1, 1 => Pqx * Ph⁻¹ + Pu
        | 2, 2 => Pqx * Ph⁻¹ | _, _ => 0 := rfl

/-- Reduced $y$-flux Jacobian obtained by zeroing row-1 off-diagonal blocks. -/
def sgFluxYJacReduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqy := pceMulMatrix ρ φ (stateQy U)
  let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
  block3 fun a b ↦ match a, b with
    | 0, 2 => 1 | 1, 1 => Pqy * Ph⁻¹ | 2, 0 => g • Ph - Pqy * Ph⁻¹ * Pv
    | 2, 2 => Pqy * Ph⁻¹ + Pv | _, _ => 0
theorem sgFluxYJacReduced_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) : sgFluxYJacReduced ρ φ g U =
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqy := pceMulMatrix ρ φ (stateQy U)
      let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
      block3 fun a b ↦ match a, b with
        | 0, 2 => 1 | 1, 1 => Pqy * Ph⁻¹ | 2, 0 => g • Ph - Pqy * Ph⁻¹ * Pv
        | 2, 2 => Pqy * Ph⁻¹ + Pv | _, _ => 0 := rfl

/-- Leading $2K \times 2K$ block of `sgFluxXJac`. -/
def sgFluxXJacTopLeft {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqx := pceMulMatrix ρ φ (stateQx U)
  let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U)
  Matrix.of fun (a, i) (b, j) ↦ match a, b with
    | 0, 0 => 0 | 0, 1 => (1 : Matrix (Fin K) (Fin K) ℝ) i j
    | 1, 0 => (g • Ph - Pqx * Ph⁻¹ * Pu) i j | 1, 1 => (Pqx * Ph⁻¹ + Pu) i j

/-- Unfolded definition of `sgFluxXJacTopLeft`. -/
theorem sgFluxXJacTopLeft_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    sgFluxXJacTopLeft ρ φ g U =
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqx := pceMulMatrix ρ φ (stateQx U)
      let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U)
      Matrix.of fun (a, i) (b, j) ↦ match a, b with
        | 0, 0 => 0 | 0, 1 => (1 : Matrix (Fin K) (Fin K) ℝ) i j
        | 1, 0 => (g • Ph - Pqx * Ph⁻¹ * Pu) i j | 1, 1 => (Pqx * Ph⁻¹ + Pu) i j := rfl

/-- Corner $2K \times 2K$ block (rows and columns $\{0, 2\}$) of `sgFluxYJac`. -/
def sgFluxYJacCorner {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqy := pceMulMatrix ρ φ (stateQy U)
  let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
  Matrix.of fun (a, i) (b, j) ↦ match a, b with
    | 0, 0 => 0 | 0, 1 => (1 : Matrix (Fin K) (Fin K) ℝ) i j
    | 1, 0 => (g • Ph - Pqy * Ph⁻¹ * Pv) i j | 1, 1 => (Pqy * Ph⁻¹ + Pv) i j

/-- Unfolded definition of `sgFluxYJacCorner`. -/
theorem sgFluxYJacCorner_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    sgFluxYJacCorner ρ φ g U =
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqy := pceMulMatrix ρ φ (stateQy U)
      let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
      Matrix.of fun (a, i) (b, j) ↦ match a, b with
        | 0, 0 => 0 | 0, 1 => (1 : Matrix (Fin K) (Fin K) ℝ) i j
        | 1, 0 => (g • Ph - Pqy * Ph⁻¹ * Pv) i j | 1, 1 => (Pqy * Ph⁻¹ + Pv) i j := rfl

private lemma block3_sgFluxXJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    (block3 fun a b ↦ if a = 2 ∧ b ≠ 2 then 0 else
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqx := pceMulMatrix ρ φ (stateQx U)
      let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U); let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
      match a, b with
      | 0, 1 => 1 | 1, 0 => g • Ph - Pqx * Ph⁻¹ * Pu | 1, 1 => Pqx * Ph⁻¹ + Pu
      | 2, 0 => -(Pqx * Ph⁻¹ * Pv) | 2, 1 => Pv | 2, 2 => Pqx * Ph⁻¹ | _, _ => 0) =
      sgFluxXJacReduced ρ φ g U := by ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> rfl

private lemma block3_sgFluxYJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    (block3 fun a b ↦ if a = 1 ∧ b ≠ 1 then 0 else
      let Ph := pceMulMatrix ρ φ (stateHeight U); let Pqy := pceMulMatrix ρ φ (stateQy U)
      let Pu := pceMulMatrix ρ φ (sgVelX ρ φ U); let Pv := pceMulMatrix ρ φ (sgVelY ρ φ U)
      match a, b with
      | 0, 2 => 1 | 1, 0 => -(Pqy * Ph⁻¹ * Pu) | 1, 1 => Pqy * Ph⁻¹ | 1, 2 => Pu
      | 2, 0 => g • Ph - Pqy * Ph⁻¹ * Pv | 2, 2 => Pqy * Ph⁻¹ + Pv | _, _ => 0) =
      sgFluxYJacReduced ρ φ g U := by ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Zeroing row-2 off-diagonal blocks preserves the characteristic polynomial of `sgFluxXJac`. -/
theorem charpoly_sgFluxXJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    (sgFluxXJac ρ φ g U).charpoly = (sgFluxXJacReduced ρ φ g U).charpoly := by
  rw [sgFluxXJac_def, ← block3_sgFluxXJac_eq_reduced]; exact charpoly_block3_eq_zeroRowTwo _ rfl rfl

/-- Zeroing row-2 off-diagonal blocks preserves the real spectrum of `sgFluxXJac`. -/
theorem spectrum_sgFluxXJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    spectrum ℝ (sgFluxXJac ρ φ g U) = spectrum ℝ (sgFluxXJacReduced ρ φ g U) := by
  rw [sgFluxXJac_def, ← block3_sgFluxXJac_eq_reduced]; exact spectrum_block3_eq_zeroRowTwo _ rfl rfl

/-- Zeroing row-2 off-diagonal blocks preserves `minRealEigenvalue` of `sgFluxXJac`. -/
theorem minRealEigenvalue_sgFluxXJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    minRealEigenvalue (sgFluxXJac ρ φ g U) = minRealEigenvalue (sgFluxXJacReduced ρ φ g U) := by
  rw [sgFluxXJac_def, ← block3_sgFluxXJac_eq_reduced]
  exact minRealEigenvalue_block3_eq_zeroRowTwo _ rfl rfl

/-- Zeroing row-2 off-diagonal blocks preserves `maxRealEigenvalue` of `sgFluxXJac`. -/
theorem maxRealEigenvalue_sgFluxXJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    maxRealEigenvalue (sgFluxXJac ρ φ g U) = maxRealEigenvalue (sgFluxXJacReduced ρ φ g U) := by
  rw [sgFluxXJac_def, ← block3_sgFluxXJac_eq_reduced]
  exact maxRealEigenvalue_block3_eq_zeroRowTwo _ rfl rfl

/-- Zeroing row-1 off-diagonal blocks preserves the characteristic polynomial of `sgFluxYJac`. -/
theorem charpoly_sgFluxYJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    (sgFluxYJac ρ φ g U).charpoly = (sgFluxYJacReduced ρ φ g U).charpoly := by
  rw [sgFluxYJac_def, ← block3_sgFluxYJac_eq_reduced]; exact charpoly_block3_eq_zeroRowOne _ rfl rfl

/-- Zeroing row-1 off-diagonal blocks preserves the real spectrum of `sgFluxYJac`. -/
theorem spectrum_sgFluxYJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    spectrum ℝ (sgFluxYJac ρ φ g U) = spectrum ℝ (sgFluxYJacReduced ρ φ g U) := by
  rw [sgFluxYJac_def, ← block3_sgFluxYJac_eq_reduced]; exact spectrum_block3_eq_zeroRowOne _ rfl rfl

/-- Zeroing row-1 off-diagonal blocks preserves `minRealEigenvalue` of `sgFluxYJac`. -/
theorem minRealEigenvalue_sgFluxYJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    minRealEigenvalue (sgFluxYJac ρ φ g U) = minRealEigenvalue (sgFluxYJacReduced ρ φ g U) := by
  rw [sgFluxYJac_def, ← block3_sgFluxYJac_eq_reduced]
  exact minRealEigenvalue_block3_eq_zeroRowOne _ rfl rfl

/-- Zeroing row-1 off-diagonal blocks preserves `maxRealEigenvalue` of `sgFluxYJac`. -/
theorem maxRealEigenvalue_sgFluxYJac_eq_reduced {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    maxRealEigenvalue (sgFluxYJac ρ φ g U) = maxRealEigenvalue (sgFluxYJacReduced ρ φ g U) := by
  rw [sgFluxYJac_def, ← block3_sgFluxYJac_eq_reduced]
  exact maxRealEigenvalue_block3_eq_zeroRowOne _ rfl rfl

/-- Characteristic-polynomial decoupling of `sgFluxXJac`. -/
theorem charpoly_sgFluxXJac_eq_mul {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) : (sgFluxXJac ρ φ g U).charpoly =
      (sgFluxXJacTopLeft ρ φ g U).charpoly *
        (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹).charpoly := by
  rw [sgFluxXJac_def]; refine (charpoly_block3_eq_mul_of_colTwoZero _ rfl rfl).trans ?_
  congr 2; ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Characteristic-polynomial decoupling of `sgFluxYJac`. -/
theorem charpoly_sgFluxYJac_eq_mul {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) : (sgFluxYJac ρ φ g U).charpoly =
      (sgFluxYJacCorner ρ φ g U).charpoly *
        (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹).charpoly := by
  rw [sgFluxYJac_def]; refine (charpoly_block3_eq_mul_of_colOneZero _ rfl rfl).trans ?_
  congr 2; ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> rfl

private lemma spectrum_eq_union_of_charpoly_mul {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {A : Matrix n n ℝ}
    {B : Matrix m m ℝ} {C : Matrix p p ℝ} (hchar : A.charpoly = B.charpoly * C.charpoly) :
    spectrum ℝ A = spectrum ℝ B ∪ spectrum ℝ C := by
  ext μ; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Set.mem_union, Polynomial.IsRoot,
    hchar, Polynomial.eval_mul, mul_eq_zero]

private lemma minRealEigenvalue_eq_min_of_union {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {A : Matrix n n ℝ}
    {B : Matrix m m ℝ} {C : Matrix p p ℝ} (hspec : spectrum ℝ A = spectrum ℝ B ∪ spectrum ℝ C)
    (hneB : (spectrum ℝ B).Nonempty) (hneC : (spectrum ℝ C).Nonempty) :
    minRealEigenvalue A = min (minRealEigenvalue B) (minRealEigenvalue C) := by
  simp only [minRealEigenvalue_def, hspec]
  exact csInf_union (spectrum_finite B).bddBelow hneB (spectrum_finite C).bddBelow hneC

private lemma maxRealEigenvalue_eq_max_of_union {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {A : Matrix n n ℝ}
    {B : Matrix m m ℝ} {C : Matrix p p ℝ} (hspec : spectrum ℝ A = spectrum ℝ B ∪ spectrum ℝ C)
    (hneB : (spectrum ℝ B).Nonempty) (hneC : (spectrum ℝ C).Nonempty) :
    maxRealEigenvalue A = max (maxRealEigenvalue B) (maxRealEigenvalue C) := by
  simp only [maxRealEigenvalue_def, hspec]
  exact csSup_union (spectrum_finite B).bddAbove hneB (spectrum_finite C).bddAbove hneC

/-- Real spectrum decomposition of `sgFluxXJac`. -/
theorem spectrum_sgFluxXJac_eq_union {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    spectrum ℝ (sgFluxXJac ρ φ g U) = spectrum ℝ (sgFluxXJacTopLeft ρ φ g U) ∪
      spectrum ℝ (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹) :=
  spectrum_eq_union_of_charpoly_mul (charpoly_sgFluxXJac_eq_mul ρ φ g U)

/-- Real spectrum decomposition of `sgFluxYJac`. -/
theorem spectrum_sgFluxYJac_eq_union {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    spectrum ℝ (sgFluxYJac ρ φ g U) = spectrum ℝ (sgFluxYJacCorner ρ φ g U) ∪
      spectrum ℝ (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹) :=
  spectrum_eq_union_of_charpoly_mul (charpoly_sgFluxYJac_eq_mul ρ φ g U)

/-- Minimum real eigenvalue decoupling for `sgFluxXJac`. -/
theorem minRealEigenvalue_sgFluxXJac_eq_min {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hne₁ : (spectrum ℝ (sgFluxXJacTopLeft ρ φ g U)).Nonempty) (hne₂ : (spectrum ℝ
      (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)).Nonempty) :
    minRealEigenvalue (sgFluxXJac ρ φ g U) = min (minRealEigenvalue (sgFluxXJacTopLeft ρ φ g U))
      (minRealEigenvalue (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  minRealEigenvalue_eq_min_of_union (spectrum_sgFluxXJac_eq_union ρ φ g U) hne₁ hne₂

/-- Maximum real eigenvalue decoupling for `sgFluxXJac`. -/
theorem maxRealEigenvalue_sgFluxXJac_eq_max {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hne₁ : (spectrum ℝ (sgFluxXJacTopLeft ρ φ g U)).Nonempty) (hne₂ : (spectrum ℝ
      (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)).Nonempty) :
    maxRealEigenvalue (sgFluxXJac ρ φ g U) = max (maxRealEigenvalue (sgFluxXJacTopLeft ρ φ g U))
      (maxRealEigenvalue (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  maxRealEigenvalue_eq_max_of_union (spectrum_sgFluxXJac_eq_union ρ φ g U) hne₁ hne₂

/-- Minimum real eigenvalue decoupling for `sgFluxYJac`. -/
theorem minRealEigenvalue_sgFluxYJac_eq_min {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hne₁ : (spectrum ℝ (sgFluxYJacCorner ρ φ g U)).Nonempty) (hne₂ : (spectrum ℝ
      (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)).Nonempty) :
    minRealEigenvalue (sgFluxYJac ρ φ g U) = min (minRealEigenvalue (sgFluxYJacCorner ρ φ g U))
      (minRealEigenvalue (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  minRealEigenvalue_eq_min_of_union (spectrum_sgFluxYJac_eq_union ρ φ g U) hne₁ hne₂

/-- Maximum real eigenvalue decoupling for `sgFluxYJac`. -/
theorem maxRealEigenvalue_sgFluxYJac_eq_max {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hne₁ : (spectrum ℝ (sgFluxYJacCorner ρ φ g U)).Nonempty) (hne₂ : (spectrum ℝ
      (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)).Nonempty) :
    maxRealEigenvalue (sgFluxYJac ρ φ g U) = max (maxRealEigenvalue (sgFluxYJacCorner ρ φ g U))
      (maxRealEigenvalue (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  maxRealEigenvalue_eq_max_of_union (spectrum_sgFluxYJac_eq_union ρ φ g U) hne₁ hne₂

end SpectralReduction

noncomputable section SgPdeSystem

/-- Pseudo-spectral closure `\eqref{eq:sg-assump-1}` for the $x$-momentum advection flux:
$\widehat{\Pi_\Lambda[q^x_\Lambda\,\Pi_\Lambda^\dagger[q^x_\Lambda / h_\Lambda]]} =
\mathcal{P}(\widehat{q^x}) \widehat{u}$. -/
theorem pceCoeff_sgAssump1_x {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (U : Fin 3 × Fin K → ℝ) :
    pceCoeff ρ φ (fun ξ ↦ pceEval φ (stateQx U) ξ *
        pcePseudoDiv ρ φ (stateHeight U) (stateQx U) ξ) =
      pceMulMatrix ρ φ (stateQx U) *ᵥ sgVelX ρ φ U :=
  pceCoeff_pceEval_mul hφ (stateQx U) (sgVelX ρ φ U)

/-- Pseudo-spectral closure `\eqref{eq:sg-assump-1}` for the $y$-momentum advection flux:
$\widehat{\Pi_\Lambda[q^y_\Lambda\,\Pi_\Lambda^\dagger[q^y_\Lambda / h_\Lambda]]} =
\mathcal{P}(\widehat{q^y}) \widehat{v}$. -/
theorem pceCoeff_sgAssump1_y {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (U : Fin 3 × Fin K → ℝ) :
    pceCoeff ρ φ (fun ξ ↦ pceEval φ (stateQy U) ξ *
        pcePseudoDiv ρ φ (stateHeight U) (stateQy U) ξ) =
      pceMulMatrix ρ φ (stateQy U) *ᵥ sgVelY ρ φ U :=
  pceCoeff_pceEval_mul hφ (stateQy U) (sgVelY ρ φ U)

/-- Pseudo-spectral closure `\eqref{eq:sg-assump-2}` matching the $y$-momentum block of
`sgFluxX`: $\widehat{\Pi_\Lambda[q^x_\Lambda\,\Pi_\Lambda^\dagger[q^y_\Lambda / h_\Lambda]]} =
\widehat{F}(\widehat{U})^{(3)}$. -/
theorem pceCoeff_sgAssump2 {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    pceCoeff ρ φ (fun ξ ↦ pceEval φ (stateQx U) ξ *
        pcePseudoDiv ρ φ (stateHeight U) (stateQy U) ξ) =
      stateQy (sgFluxX ρ φ g U) :=
  pceCoeff_pceEval_mul hφ (stateQx U) (sgVelY ρ φ U)

/-- Pseudo-spectral closure `\eqref{eq:sg-assump-3}` matching the $x$-momentum block of
`sgFluxY`: $\widehat{\Pi_\Lambda[q^y_\Lambda\,\Pi_\Lambda^\dagger[q^x_\Lambda / h_\Lambda]]} =
\widehat{G}(\widehat{U})^{(2)}$. -/
theorem pceCoeff_sgAssump3 {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    pceCoeff ρ φ (fun ξ ↦ pceEval φ (stateQy U) ξ *
        pcePseudoDiv ρ φ (stateHeight U) (stateQx U) ξ) =
      stateQx (sgFluxY ρ φ g U) :=
  pceCoeff_pceEval_mul hφ (stateQy U) (sgVelX ρ φ U)

/-- Residual of the stochastic Galerkin 2D shallow water PDE `\eqref{eq:swesg4}` at `(t, x, y)`:
$\partial_t \widehat{U} + \partial_x \widehat{F}(\widehat{U}) +
\partial_y \widehat{G}(\widehat{U}) - \widehat{S}(\widehat{U}, \widehat{B})$. -/
def sgPdeResidual {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : ℝ → ℝ → ℝ → (Fin 3 × Fin K → ℝ))
    (B : ℝ → ℝ → (Fin K → ℝ)) (t x y : ℝ) : Fin 3 × Fin K → ℝ :=
  deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ sgFluxX ρ φ g (U t ξ y)) x +
    deriv (fun η ↦ sgFluxY ρ φ g (U t x η)) y -
    sgSource ρ φ g (U t x y) (deriv (fun ξ ↦ B ξ y) x) (deriv (fun η ↦ B x η) y)

/-- Unfolded definition of `sgPdeResidual`. -/
theorem sgPdeResidual_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : ℝ → ℝ → ℝ → (Fin 3 × Fin K → ℝ))
    (B : ℝ → ℝ → (Fin K → ℝ)) (t x y : ℝ) :
    sgPdeResidual ρ φ g U B t x y =
      deriv (fun τ ↦ U τ x y) t + deriv (fun ξ ↦ sgFluxX ρ φ g (U t ξ y)) x +
        deriv (fun η ↦ sgFluxY ρ φ g (U t x η)) y -
        sgSource ρ φ g (U t x y) (deriv (fun ξ ↦ B ξ y) x) (deriv (fun η ↦ B x η) y) := rfl

/-- Pointwise classical solution predicate for the SG 2D shallow water balance law
`\eqref{eq:swesg4}` on a spacetime domain `D`, explicitly enforcing pseudo-spectral invertibility
`\eqref{eq:div-assump}` at every point `(t, x, y) ∈ D`. -/
def IsSgShallowWaterSol {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : ℝ → ℝ → ℝ → (Fin 3 × Fin K → ℝ))
    (B : ℝ → ℝ → (Fin K → ℝ)) (D : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ t x y, (t, x, y) ∈ D →
    IsUnit (pceMulMatrix ρ φ (stateHeight (U t x y))).det ∧
    DifferentiableAt ℝ (fun τ ↦ U τ x y) t ∧
    DifferentiableAt ℝ (fun ξ ↦ sgFluxX ρ φ g (U t ξ y)) x ∧
    DifferentiableAt ℝ (fun η ↦ sgFluxY ρ φ g (U t x η)) y ∧
    DifferentiableAt ℝ (fun ξ ↦ B ξ y) x ∧
    DifferentiableAt ℝ (fun η ↦ B x η) y ∧
    sgPdeResidual ρ φ g U B t x y = 0

/-- Characterization of `IsSgShallowWaterSol`. -/
theorem isSgShallowWaterSol_iff {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : ℝ → ℝ → ℝ → (Fin 3 × Fin K → ℝ))
    (B : ℝ → ℝ → (Fin K → ℝ)) (D : Set (ℝ × ℝ × ℝ)) :
    IsSgShallowWaterSol ρ φ g U B D ↔ ∀ t x y, (t, x, y) ∈ D →
      IsUnit (pceMulMatrix ρ φ (stateHeight (U t x y))).det ∧
      DifferentiableAt ℝ (fun τ ↦ U τ x y) t ∧
      DifferentiableAt ℝ (fun ξ ↦ sgFluxX ρ φ g (U t ξ y)) x ∧
      DifferentiableAt ℝ (fun η ↦ sgFluxY ρ φ g (U t x η)) y ∧
      DifferentiableAt ℝ (fun ξ ↦ B ξ y) x ∧
      DifferentiableAt ℝ (fun η ↦ B x η) y ∧
      sgPdeResidual ρ φ g U B t x y = 0 := Iff.rfl

/-- Totalization guard: the singular zero state `U ≡ 0` cannot satisfy `IsSgShallowWaterSol`
on any nonempty spacetime domain `D` (`0` matrix determinant is not a unit when `0 < K`). -/
theorem not_isSgShallowWaterSol_zero {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} [NeZero K] (φ : Fin K → Ω → ℝ) (g : ℝ) (B : ℝ → ℝ → (Fin K → ℝ))
    {D : Set (ℝ × ℝ × ℝ)} (hD : D.Nonempty) :
    ¬ IsSgShallowWaterSol ρ φ g (fun _ _ _ _ ↦ 0) B D := by
  intro hsol
  obtain ⟨⟨t, x, y⟩, hmem⟩ := hD
  have hunit := (hsol t x y hmem).1
  have hzero : pceMulMatrix ρ φ (stateHeight (fun _ : Fin 3 × Fin K ↦ (0 : ℝ))) = 0 := by
    ext i j
    simp [pceMulMatrix_def, stateHeight_def]
  rw [hzero] at hunit
  have hdet0 : (0 : Matrix (Fin K) (Fin K) ℝ).det = 0 := by simp
  rw [hdet0] at hunit
  exact not_isUnit_zero hunit

private lemma deriv_apply_finOne {α : Type*} (f : ℝ → α → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (a : α) :
    deriv f t a = deriv (fun τ ↦ f τ a) t :=
  congr_fun (deriv_pi (differentiableAt_pi.mp hf)) a

/-- Deterministic $K = 1$ reduction of the SG PDE residual `\eqref{eq:swesg4}` to the classical
2D shallow water system `\eqref{eq:swesg1}` around a positive-height differentiable profile. -/
theorem sgPdeResidual_finOne_eq {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (g : ℝ)
    (U : ℝ → ℝ → ℝ → (Fin 3 × Fin 1 → ℝ)) (B : ℝ → ℝ → (Fin 1 → ℝ)) {t x y : ℝ}
    (hUt : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hUx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hUy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hBx : DifferentiableAt ℝ (fun ξ ↦ B ξ y) x)
    (hBy : DifferentiableAt ℝ (fun η ↦ B x η) y)
    (hpos : ∀ ξ η, 0 < stateHeight (U t ξ η) 0) :
    let h := fun τ ξ η ↦ stateHeight (U τ ξ η) 0
    let qx := fun τ ξ η ↦ stateQx (U τ ξ η) 0
    let qy := fun τ ξ η ↦ stateQy (U τ ξ η) 0
    let b := fun ξ η ↦ B ξ η 0
    sgPdeResidual ρ φ g U B t x y = mkSgState
      (fun _ ↦ deriv (fun τ ↦ h τ x y) t + deriv (fun ξ ↦ qx t ξ y) x +
        deriv (fun η ↦ qy t x η) y)
      (fun _ ↦ deriv (fun τ ↦ qx τ x y) t +
        deriv (fun ξ ↦ qx t ξ y ^ 2 / h t ξ y + 1 / 2 * g * h t ξ y ^ 2) x +
        deriv (fun η ↦ qy t x η * qx t x η / h t x η) y - (-g * h t x y * deriv (fun ξ ↦ b ξ y) x))
      (fun _ ↦ deriv (fun τ ↦ qy τ x y) t +
        deriv (fun ξ ↦ qx t ξ y * qy t ξ y / h t ξ y) x +
        deriv (fun η ↦ qy t x η ^ 2 / h t x η + 1 / 2 * g * h t x η ^ 2) y -
        (-g * h t x y * deriv (fun η ↦ b x η) y)) := by
  intro h qx qy b
  have hDet : ∀ ξ η, IsUnit (pceMulMatrix ρ φ (stateHeight (U t ξ η))).det := fun ξ η ↦ by
    rw [pceMulMatrix_finOne hφ, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one,
      mul_one]
    exact isUnit_iff_ne_zero.mpr (hpos ξ η).ne'
  have hFx_diff : DifferentiableAt ℝ (fun ξ ↦ sgFluxX ρ φ g (U t ξ y)) x :=
    DifferentiableAt.comp (g := sgFluxX ρ φ g) (f := fun ξ ↦ U t ξ y) x
      (differentiableAt_sgFluxX ρ φ g (hDet x y)) hUx
  have hGy_diff : DifferentiableAt ℝ (fun η ↦ sgFluxY ρ φ g (U t x η)) y :=
    DifferentiableAt.comp (g := sgFluxY ρ φ g) (f := fun η ↦ U t x η) y
      (differentiableAt_sgFluxY ρ φ g (hDet x y)) hUy
  have hFx_pt : ∀ ξ, sgFluxX ρ φ g (U t ξ y) = mkSgState (stateQx (U t ξ y))
      (fun _ ↦ qx t ξ y ^ 2 / h t ξ y + 1 / 2 * g * h t ξ y ^ 2)
      (fun _ ↦ qx t ξ y * qy t ξ y / h t ξ y) :=
    fun ξ ↦ sgFluxX_finOne hφ g (U t ξ y) (hpos ξ y).ne'
  have hGy_pt : ∀ η, sgFluxY ρ φ g (U t x η) = mkSgState (stateQy (U t x η))
      (fun _ ↦ qy t x η * qx t x η / h t x η)
      (fun _ ↦ qy t x η ^ 2 / h t x η + 1 / 2 * g * h t x η ^ 2) :=
    fun η ↦ sgFluxY_finOne hφ g (U t x η) (hpos x η).ne'
  have hSrc : sgSource ρ φ g (U t x y) (deriv (fun ξ ↦ B ξ y) x) (deriv (fun η ↦ B x η) y) =
      mkSgState 0 (fun _ ↦ -g * h t x y * deriv (fun ξ ↦ b ξ y) x)
        (fun _ ↦ -g * h t x y * deriv (fun η ↦ b x η) y) := by
    rw [sgSource_finOne hφ]
    congr 1; · ext k; simp [b, h, deriv_apply_finOne (fun ξ ↦ B ξ y) x hBx 0]
    · ext k; simp [b, h, deriv_apply_finOne (fun η ↦ B x η) y hBy 0]
  refine sgState_ext ?_ ?_ ?_ <;>
    · ext k; fin_cases k
      simp only [sgPdeResidual_def, stateHeight_sub, stateHeight_add, stateQx_sub, stateQx_add,
        stateQy_sub, stateQy_add, stateHeight_mkSgState, stateQx_mkSgState, stateQy_mkSgState,
        Pi.sub_apply, Pi.add_apply, hSrc]
      simp only [stateHeight_def, stateQx_def, stateQy_def, Fin.zero_eta]
      rw [deriv_apply_finOne _ t hUt, deriv_apply_finOne _ x hFx_diff,
        deriv_apply_finOne _ y hGy_diff]
      simp_rw [hFx_pt, hGy_pt]
      simp [h, qx, qy, stateHeight, stateQx, stateQy]

/-- Deterministic $K = 1$ equivalence wiring `IsSgShallowWaterSol` directly to the classical 2D
shallow water PDE `\eqref{eq:swesg1}` for smooth positive-height profiles on `D`. -/
theorem isSgShallowWaterSol_finOne_iff {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (g : ℝ)
    (U : ℝ → ℝ → ℝ → (Fin 3 × Fin 1 → ℝ)) (B : ℝ → ℝ → (Fin 1 → ℝ))
    (D : Set (ℝ × ℝ × ℝ))
    (hUt : ∀ t x y, (t, x, y) ∈ D → DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hUx : ∀ t x y, (t, x, y) ∈ D → DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hUy : ∀ t x y, (t, x, y) ∈ D → DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hBx : ∀ t x y, (t, x, y) ∈ D → DifferentiableAt ℝ (fun ξ ↦ B ξ y) x)
    (hBy : ∀ t x y, (t, x, y) ∈ D → DifferentiableAt ℝ (fun η ↦ B x η) y)
    (hpos : ∀ t x y, (t, x, y) ∈ D → ∀ ξ η, 0 < stateHeight (U t ξ η) 0) :
    let h := fun τ ξ η ↦ stateHeight (U τ ξ η) 0
    let qx := fun τ ξ η ↦ stateQx (U τ ξ η) 0
    let qy := fun τ ξ η ↦ stateQy (U τ ξ η) 0
    let b := fun ξ η ↦ B ξ η 0
    IsSgShallowWaterSol ρ φ g U B D ↔ ∀ t x y, (t, x, y) ∈ D →
      deriv (fun τ ↦ h τ x y) t + deriv (fun ξ ↦ qx t ξ y) x +
        deriv (fun η ↦ qy t x η) y = 0 ∧
      deriv (fun τ ↦ qx τ x y) t +
        deriv (fun ξ ↦ qx t ξ y ^ 2 / h t ξ y + 1 / 2 * g * h t ξ y ^ 2) x +
        deriv (fun η ↦ qy t x η * qx t x η / h t x η) y =
          -g * h t x y * deriv (fun ξ ↦ b ξ y) x ∧
      deriv (fun τ ↦ qy τ x y) t +
        deriv (fun ξ ↦ qx t ξ y * qy t ξ y / h t ξ y) x +
        deriv (fun η ↦ qy t x η ^ 2 / h t x η + 1 / 2 * g * h t x η ^ 2) y =
          -g * h t x y * deriv (fun η ↦ b x η) y := by
  intro h qx qy b
  constructor
  · intro hsol t x y hmem
    have hres := (hsol t x y hmem).2.2.2.2.2.2
    rw [sgPdeResidual_finOne_eq hφ g U B (hUt t x y hmem) (hUx t x y hmem) (hUy t x y hmem)
      (hBx t x y hmem) (hBy t x y hmem) (hpos t x y hmem)] at hres
    have h1 := congrArg (fun v ↦ stateHeight v 0) hres
    have h2 := congrArg (fun v ↦ stateQx v 0) hres
    have h3 := congrArg (fun v ↦ stateQy v 0) hres
    simp only [stateHeight_mkSgState, stateQx_mkSgState, stateQy_mkSgState, stateHeight_zero,
      stateQx_zero, stateQy_zero, Pi.zero_apply, sub_eq_zero] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro hdet t x y hmem
    have hDet : IsUnit (pceMulMatrix ρ φ (stateHeight (U t x y))).det := by
      rw [pceMulMatrix_finOne hφ, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one,
        mul_one]
      exact isUnit_iff_ne_zero.mpr (hpos t x y hmem x y).ne'
    have hFx_diff : DifferentiableAt ℝ (fun ξ ↦ sgFluxX ρ φ g (U t ξ y)) x :=
      DifferentiableAt.comp (g := sgFluxX ρ φ g) (f := fun ξ ↦ U t ξ y) x
        (differentiableAt_sgFluxX ρ φ g hDet) (hUx t x y hmem)
    have hGy_diff : DifferentiableAt ℝ (fun η ↦ sgFluxY ρ φ g (U t x η)) y :=
      DifferentiableAt.comp (g := sgFluxY ρ φ g) (f := fun η ↦ U t x η) y
        (differentiableAt_sgFluxY ρ φ g hDet) (hUy t x y hmem)
    refine ⟨hDet, hUt t x y hmem, hFx_diff, hGy_diff, hBx t x y hmem, hBy t x y hmem, ?_⟩
    rw [sgPdeResidual_finOne_eq hφ g U B (hUt t x y hmem) (hUx t x y hmem) (hUy t x y hmem)
      (hBx t x y hmem) (hBy t x y hmem) (hpos t x y hmem)]
    obtain ⟨h1, h2, h3⟩ := hdet t x y hmem
    refine sgState_ext ?_ ?_ ?_ <;> ext k <;> fin_cases k
    · simpa [stateHeight_mkSgState] using h1
    · simpa only [stateQx_mkSgState, stateQx_zero, Pi.zero_apply, h, qx, qy, b, sub_eq_zero]
        using h2
    · simpa only [stateQy_mkSgState, stateQy_zero, Pi.zero_apply, h, qx, qy, b, sub_eq_zero]
        using h3

end SgPdeSystem

end Papers.arxiv_2104_11268
