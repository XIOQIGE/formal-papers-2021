module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Trakhinin, "On weak stability of shock
   waves in 2D compressible elastodynamics", arXiv:2102.08916v1,
   https://arxiv.org/abs/2102.08916v1.
   Original paper copyright (c) 2021 Yuri Trakhinin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for 2D Compressible Elastodynamics Shock Waves

Core state representations, symmetric hyperbolic matrices, Rankine-Hugoniot and Lax 1-shock
conditions, classical smooth shock solutions, rectilinear shock backgrounds, dimensionless
stability parameters, uniform stability criteria, and concrete non-vacuity witnesses.

## Main declarations

* `ElastodynamicsState`, `col1`, `col2`, `toVec7`, `ofVec7`, `soundSpeedSq`, `IsHyperbolicState`,
  `planarDiv`, `divRhoF1`, `divRhoF2`, `rhoDetF`, `A₀Mat`, `A₁Mat`, `A₂Mat`, `A₀Mat_isSymm`,
  `A₁Mat_isSymm`, `A₂Mat_isSymm`, `A₀Mat_posDef`.
* `omegaPlus`, `omegaMinus`, `shockCurve`, `phiDt`, `phiDx₂`, `phiDx₂_def`, `vNormal`, `vTangent`,
  `fNormal`, `fTangent`, `massFlux`, `mFluxCoeff`, `SatisfiesRankineHugoniotBC`,
  `SatisfiesLaxOneShock`, `stateDt`, `stateDx₁`, `stateDx₂`, `SatisfiesElastodynamicsPDE`,
  `IsSmoothShockSolution`.
* `RectilinearShockParams`, `RectilinearShockParams.statePlus`,
  `RectilinearShockParams.stateMinus`, `SatisfiesSteadyRH`, `IsAdmissibleRectilinearShock`,
  `fcalMat`, `machPlus`, `machMinus`, `densityRatio`, `m1Sq`, `m2Sq`, `mStarSq`, `ell0`,
  `betaSq`, `betaParam`, `d0Param`, `a0Param`, `sigmaParam`, `kParam`, `k1Param`, `k2Param`,
  `k3Param`, `tildeMSq`, `dDiscrim`, `SatisfiesDimensionlessLax`, `UniformStabilityCondition`,
  `UniformStabilityCondition1`, `UniformStabilityConditionK`.
* `sampleShockParams`, `isAdmissibleRectilinearShock_sample`, `uniformStabilityCondition_sample`,
  `isSmoothShockSolution_sample`.

## References

- Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  `arXiv:2102.08916v1` (2021-02-17, §§1–3).
-/

public section

namespace Papers.arxiv_2102_08916

open Matrix Set

/-! ### 1. Elastodynamics State, Constraints, and Symmetric Matrices -/

/-- State vector `U = (p, v, F)` of 2D compressible isentropic elastodynamics. -/
@[ext]
structure ElastodynamicsState where
  /-- Hydrostatic pressure `p`. -/
  p : ℝ
  /-- Planar velocity vector `v = (v₁, v₂)`. -/
  v : Fin 2 → ℝ
  /-- Planar deformation gradient `F = (Fᵢⱼ)`. -/
  F : Matrix (Fin 2) (Fin 2) ℝ

/-- First column `F₁ = (F₁₁, F₂₁)` of the deformation gradient `U.F`. -/
def col1 (U : ElastodynamicsState) : Fin 2 → ℝ := fun i ↦ U.F i 0
theorem col1_def : col1 = fun (U : ElastodynamicsState) i ↦ U.F i 0 := by rfl
@[simp] theorem col1_apply (U : ElastodynamicsState) (i : Fin 2) : col1 U i = U.F i 0 := by rfl
/-- Second column `F₂ = (F₁₂, F₂₂)` of the deformation gradient `U.F`. -/
def col2 (U : ElastodynamicsState) : Fin 2 → ℝ := fun i ↦ U.F i 1
theorem col2_def : col2 = fun (U : ElastodynamicsState) i ↦ U.F i 1 := by rfl
@[simp] theorem col2_apply (U : ElastodynamicsState) (i : Fin 2) : col2 U i = U.F i 1 := by rfl

/-- Seven-component vector representation `(p, v₁, v₂, F₁₁, F₂₁, F₁₂, F₂₂)` of a state. -/
def toVec7 (U : ElastodynamicsState) : Fin 7 → ℝ :=
  ![U.p, U.v 0, U.v 1, U.F 0 0, U.F 1 0, U.F 0 1, U.F 1 1]
theorem toVec7_def (U : ElastodynamicsState) :
    toVec7 U = ![U.p, U.v 0, U.v 1, U.F 0 0, U.F 1 0, U.F 0 1, U.F 1 1] := by rfl
@[simp] theorem toVec7_apply (U : ElastodynamicsState) (i : Fin 7) :
    toVec7 U i = ![U.p, U.v 0, U.v 1, U.F 0 0, U.F 1 0, U.F 0 1, U.F 1 1] i := by rfl
/-- Reconstruct an `ElastodynamicsState` from `(p, v₁, v₂, F₁₁, F₂₁, F₁₂, F₂₂)`. -/
def ofVec7 (w : Fin 7 → ℝ) : ElastodynamicsState := ⟨w 0, ![w 1, w 2], !![w 3, w 5; w 4, w 6]⟩
theorem ofVec7_def : ofVec7 = fun w ↦ ⟨w 0, ![w 1, w 2], !![w 3, w 5; w 4, w 6]⟩ := by rfl
@[simp] theorem ofVec7_p (w : Fin 7 → ℝ) : (ofVec7 w).p = w 0 := by rfl
@[simp] theorem ofVec7_v (w : Fin 7 → ℝ) : (ofVec7 w).v = ![w 1, w 2] := by rfl
@[simp] theorem ofVec7_F (w : Fin 7 → ℝ) (i j : Fin 2) :
    (ofVec7 w).F i j = !![w 3, w 5; w 4, w 6] i j := by rfl
@[simp] theorem toVec7_ofVec7 (w : Fin 7 → ℝ) : toVec7 (ofVec7 w) = w := by
  ext i; fin_cases i <;> rfl
@[simp] theorem ofVec7_toVec7 (U : ElastodynamicsState) : ofVec7 (toVec7 U) = U := by
  ext i j <;> [rfl; fin_cases i <;> rfl; fin_cases i <;> fin_cases j <;> rfl]

/-- Square of the sound speed `c² = 1 / ρ'(p)` for the equation of state `ρ = ρ(p)`. -/
noncomputable def soundSpeedSq (ρ : ℝ → ℝ) (p : ℝ) : ℝ := (deriv ρ p)⁻¹
theorem soundSpeedSq_def : soundSpeedSq = fun ρ p ↦ (deriv ρ p)⁻¹ := by rfl
@[simp] theorem soundSpeedSq_apply (ρ p) : soundSpeedSq ρ p = (deriv ρ p)⁻¹ := by rfl
/-- Hyperbolicity condition `ρ(p) > 0` and `ρ'(p) > 0` for the elastodynamics state `U`. -/
noncomputable def IsHyperbolicState (ρ : ℝ → ℝ) (U : ElastodynamicsState) : Prop :=
  0 < ρ U.p ∧ 0 < deriv ρ U.p
@[simp] theorem isHyperbolicState_iff (ρ U) :
    IsHyperbolicState ρ U ↔ 0 < ρ U.p ∧ 0 < deriv ρ U.p := by rfl

/-- Planar divergence `∂₁ G₁ + ∂₂ G₂` of a 2D vector field `G : ℝ² → ℝ²`. -/
noncomputable def planarDiv (G : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s ↦ G ![s, x 1] 0) (x 0) + deriv (fun s ↦ G ![x 0, s] 1) (x 1)
theorem planarDiv_def : planarDiv = fun G x ↦
    deriv (fun s ↦ G ![s, x 1] 0) (x 0) + deriv (fun s ↦ G ![x 0, s] 1) (x 1) := by rfl
@[simp] theorem planarDiv_apply (G x) : planarDiv G x =
    deriv (fun s ↦ G ![s, x 1] 0) (x 0) + deriv (fun s ↦ G ![x 0, s] 1) (x 1) := by rfl
/-- First divergence constraint `div(ρ F₁)` at spatial point `x`. -/
noncomputable def divRhoF1 (ρ : ℝ → ℝ) (U : (Fin 2 → ℝ) → ElastodynamicsState)
    (x : Fin 2 → ℝ) : ℝ := planarDiv (fun y ↦ ρ (U y).p • col1 (U y)) x
theorem divRhoF1_def :
    divRhoF1 = fun ρ U x ↦ planarDiv (fun y ↦ ρ (U y).p • col1 (U y)) x := by rfl
@[simp] theorem divRhoF1_apply (ρ U x) :
    divRhoF1 ρ U x = planarDiv (fun y ↦ ρ (U y).p • col1 (U y)) x := by rfl
/-- Second divergence constraint `div(ρ F₂)` at spatial point `x`. -/
noncomputable def divRhoF2 (ρ : ℝ → ℝ) (U : (Fin 2 → ℝ) → ElastodynamicsState)
    (x : Fin 2 → ℝ) : ℝ := planarDiv (fun y ↦ ρ (U y).p • col2 (U y)) x
theorem divRhoF2_def :
    divRhoF2 = fun ρ U x ↦ planarDiv (fun y ↦ ρ (U y).p • col2 (U y)) x := by rfl
@[simp] theorem divRhoF2_apply (ρ U x) :
    divRhoF2 ρ U x = planarDiv (fun y ↦ ρ (U y).p • col2 (U y)) x := by rfl
/-- Physical determinant product `ρ(p) det F` constrained to `1` on initial data. -/
def rhoDetF (ρ : ℝ → ℝ) (U : ElastodynamicsState) : ℝ := ρ U.p * U.F.det
theorem rhoDetF_def : rhoDetF = fun ρ (U : ElastodynamicsState) ↦ ρ U.p * U.F.det := by rfl
@[simp] theorem rhoDetF_apply (ρ U) : rhoDetF ρ U = ρ U.p * U.F.det := by rfl

/-- Symmetric positive-definite matrix `A₀(U) = diag(1/(ρ c²), ρ I₆)` of the system. -/
noncomputable def A₀Mat (ρ : ℝ → ℝ) (U : ElastodynamicsState) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal fun i : Fin 7 ↦ if i = 0 then (ρ U.p * soundSpeedSq ρ U.p)⁻¹ else ρ U.p
theorem A₀Mat_def (ρ : ℝ → ℝ) (U : ElastodynamicsState) : A₀Mat ρ U = Matrix.diagonal
    fun i : Fin 7 ↦ if i = 0 then (ρ U.p * soundSpeedSq ρ U.p)⁻¹ else ρ U.p := by rfl
@[simp] theorem A₀Mat_apply (ρ U i j) : A₀Mat ρ U i j =
    if i = j then (if i = 0 then (ρ U.p * soundSpeedSq ρ U.p)⁻¹ else ρ U.p) else 0 := by
  rw [A₀Mat_def, diagonal_apply]
/-- Symmetry of `A₀Mat`. -/
theorem A₀Mat_isSymm (ρ : ℝ → ℝ) (U : ElastodynamicsState) : (A₀Mat ρ U).IsSymm := by
  rw [A₀Mat_def]; exact isSymm_diagonal _
/-- Positive definiteness of `A₀Mat` under the hyperbolicity condition. -/
theorem A₀Mat_posDef {ρ : ℝ → ℝ} {U : ElastodynamicsState} (hU : IsHyperbolicState ρ U) :
    (A₀Mat ρ U).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (A₀Mat_isSymm ρ U))
    fun x hx ↦ ?_
  let d : Fin 7 → ℝ := fun i ↦ if i = 0 then (ρ U.p * soundSpeedSq ρ U.p)⁻¹ else ρ U.p
  have hd : ∀ i, 0 < d i := fun i ↦ (eq_or_ne i 0).elim
    (fun h ↦ by simpa [d, h] using mul_pos hU.2 (inv_pos.mpr hU.1))
    (fun h ↦ by simp only [d, h, ↓reduceIte, hU.1])
  rw [show star x ⬝ᵥ (A₀Mat ρ U *ᵥ x) = ∑ i, d i * x i ^ 2 by
    simp only [star_trivial, dotProduct, A₀Mat_def, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; ring]
  rcases not_forall.mp fun h ↦ hx (funext h) with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_iff.mpr hi₀)⟩

/-- First spatial symmetric matrix `A₁(U)` of the quasilinear elastodynamics system. -/
noncomputable def A₁Mat (ρ : ℝ → ℝ) (U : ElastodynamicsState) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ if i = j then
    (if i = 0 then U.v 0 / (ρ U.p * soundSpeedSq ρ U.p) else ρ U.p * U.v 0) else
    match i.val, j.val with
    | 0, 1 | 1, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -(ρ U.p * U.F 0 0)
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -(ρ U.p * U.F 0 1) | _, _ => 0
theorem A₁Mat_def (ρ : ℝ → ℝ) (U : ElastodynamicsState) : A₁Mat ρ U = Matrix.of fun i j ↦
    if i = j then (if i = 0 then U.v 0 / (ρ U.p * soundSpeedSq ρ U.p) else ρ U.p * U.v 0) else
    match i.val, j.val with
    | 0, 1 | 1, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -(ρ U.p * U.F 0 0)
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -(ρ U.p * U.F 0 1) | _, _ => 0 := by rfl
@[simp] theorem A₁Mat_apply (ρ U i j) : A₁Mat ρ U i j = if i = j then
    (if i = 0 then U.v 0 / (ρ U.p * soundSpeedSq ρ U.p) else ρ U.p * U.v 0) else
    match i.val, j.val with
    | 0, 1 | 1, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -(ρ U.p * U.F 0 0)
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -(ρ U.p * U.F 0 1) | _, _ => 0 := by rfl
/-- Symmetry of `A₁Mat`. -/
theorem A₁Mat_isSymm (ρ : ℝ → ℝ) (U : ElastodynamicsState) : (A₁Mat ρ U).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> dsimp [A₁Mat] <;> rfl

/-- Second spatial symmetric matrix `A₂(U)` of the quasilinear elastodynamics system. -/
noncomputable def A₂Mat (ρ : ℝ → ℝ) (U : ElastodynamicsState) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ if i = j then
    (if i = 0 then U.v 1 / (ρ U.p * soundSpeedSq ρ U.p) else ρ U.p * U.v 1) else
    match i.val, j.val with
    | 0, 2 | 2, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -(ρ U.p * U.F 1 0)
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -(ρ U.p * U.F 1 1) | _, _ => 0
theorem A₂Mat_def (ρ : ℝ → ℝ) (U : ElastodynamicsState) : A₂Mat ρ U = Matrix.of fun i j ↦
    if i = j then (if i = 0 then U.v 1 / (ρ U.p * soundSpeedSq ρ U.p) else ρ U.p * U.v 1) else
    match i.val, j.val with
    | 0, 2 | 2, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -(ρ U.p * U.F 1 0)
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -(ρ U.p * U.F 1 1) | _, _ => 0 := by rfl
@[simp] theorem A₂Mat_apply (ρ U i j) : A₂Mat ρ U i j = if i = j then
    (if i = 0 then U.v 1 / (ρ U.p * soundSpeedSq ρ U.p) else ρ U.p * U.v 1) else
    match i.val, j.val with
    | 0, 2 | 2, 0 => 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => -(ρ U.p * U.F 1 0)
    | 1, 5 | 5, 1 | 2, 6 | 6, 2 => -(ρ U.p * U.F 1 1) | _, _ => 0 := by rfl
/-- Symmetry of `A₂Mat`. -/
theorem A₂Mat_isSymm (ρ : ℝ → ℝ) (U : ElastodynamicsState) : (A₂Mat ρ U).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> dsimp [A₂Mat] <;> rfl

/-! ### 2. Shock Front, Rankine-Hugoniot, Lax 1-Shock Conditions, and Smooth Solutions -/

/-- Domain `Ω⁺(t) = {x | x₁ - φ(t, x₂) > 0}` behind the shock curve at time `t`. -/
def omegaPlus (φ : ℝ × ℝ → ℝ) (t : ℝ) : Set (Fin 2 → ℝ) := {x | 0 < x 0 - φ (t, x 1)}
theorem omegaPlus_def (φ t) : omegaPlus φ t = {x | 0 < x 0 - φ (t, x 1)} := by rfl
@[simp] theorem mem_omegaPlus_iff (φ t x) : x ∈ omegaPlus φ t ↔ 0 < x 0 - φ (t, x 1) := by rfl
/-- Domain `Ω⁻(t) = {x | x₁ - φ(t, x₂) < 0}` ahead of the shock curve at time `t`. -/
def omegaMinus (φ : ℝ × ℝ → ℝ) (t : ℝ) : Set (Fin 2 → ℝ) := {x | x 0 - φ (t, x 1) < 0}
theorem omegaMinus_def (φ t) : omegaMinus φ t = {x | x 0 - φ (t, x 1) < 0} := by rfl
@[simp] theorem mem_omegaMinus_iff (φ t x) : x ∈ omegaMinus φ t ↔ x 0 - φ (t, x 1) < 0 := by rfl
/-- Shock discontinuity curve `Γ(t) = {x | x₁ = φ(t, x₂)}` at time `t`. -/
def shockCurve (φ : ℝ × ℝ → ℝ) (t : ℝ) : Set (Fin 2 → ℝ) := {x | x 0 = φ (t, x 1)}
theorem shockCurve_def (φ t) : shockCurve φ t = {x | x 0 = φ (t, x 1)} := by rfl
@[simp] theorem mem_shockCurve_iff (φ t x) : x ∈ shockCurve φ t ↔ x 0 = φ (t, x 1) := by rfl
/-- Partial time derivative `∂ₜ φ(t, x₂)` of the shock front parameterization `φ`. -/
noncomputable def phiDt (φ : ℝ × ℝ → ℝ) (t x₂ : ℝ) : ℝ := deriv (fun s ↦ φ (s, x₂)) t
theorem phiDt_def : phiDt = fun φ t x₂ ↦ deriv (fun s ↦ φ (s, x₂)) t := by rfl
@[simp] theorem phiDt_apply (φ t x₂) : phiDt φ t x₂ = deriv (fun s ↦ φ (s, x₂)) t := by rfl
/-- Partial spatial derivative `∂₂ φ(t, x₂)` of the shock front parameterization `φ`. -/
noncomputable def phiDx₂ (φ : ℝ × ℝ → ℝ) (t x₂ : ℝ) : ℝ := deriv (fun y ↦ φ (t, y)) x₂
theorem phiDx₂_def : phiDx₂ = fun φ t x₂ ↦ deriv (fun y ↦ φ (t, y)) x₂ := by rfl
@[simp] theorem phiDx₂_apply (φ t x₂) : phiDx₂ φ t x₂ = deriv (fun y ↦ φ (t, y)) x₂ := by rfl

/-- Unnormalized normal velocity component `v_N = v₁ - v₂ ∂₂ φ`. -/
def vNormal (φ_x₂ : ℝ) (v : Fin 2 → ℝ) : ℝ := v 0 - v 1 * φ_x₂
theorem vNormal_def : vNormal = fun φ_x₂ (v : Fin 2 → ℝ) ↦ v 0 - v 1 * φ_x₂ := by rfl
@[simp] theorem vNormal_apply (φ_x₂ v) : vNormal φ_x₂ v = v 0 - v 1 * φ_x₂ := by rfl
/-- Unnormalized tangential velocity component `v_τ = v₁ ∂₂ φ + v₂`. -/
def vTangent (φ_x₂ : ℝ) (v : Fin 2 → ℝ) : ℝ := v 0 * φ_x₂ + v 1
theorem vTangent_def : vTangent = fun φ_x₂ (v : Fin 2 → ℝ) ↦ v 0 * φ_x₂ + v 1 := by rfl
@[simp] theorem vTangent_apply (φ_x₂ v) : vTangent φ_x₂ v = v 0 * φ_x₂ + v 1 := by rfl
/-- Normal component `F_{jN} = F_{1j} - F_{2j} ∂₂ φ` of the `j`-th column of `F`. -/
def fNormal (φ_x₂ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) : ℝ := F 0 j - F 1 j * φ_x₂
theorem fNormal_def : fNormal = fun φ_x₂ F j ↦ F 0 j - F 1 j * φ_x₂ := by rfl
@[simp] theorem fNormal_apply (φ_x₂ F j) : fNormal φ_x₂ F j = F 0 j - F 1 j * φ_x₂ := by rfl
/-- Tangential component `F_{jτ} = F_{1j} ∂₂ φ + F_{2j}` of the `j`-th column of `F`. -/
def fTangent (φ_x₂ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) : ℝ := F 0 j * φ_x₂ + F 1 j
theorem fTangent_def : fTangent = fun φ_x₂ F j ↦ F 0 j * φ_x₂ + F 1 j := by rfl
@[simp] theorem fTangent_apply (φ_x₂ F j) : fTangent φ_x₂ F j = F 0 j * φ_x₂ + F 1 j := by rfl
/-- Mass transfer flux `𝔪 = ρ (v_N - ∂ₜ φ)` across the shock curve. -/
def massFlux (ρ : ℝ → ℝ) (φ_t φ_x₂ : ℝ) (U : ElastodynamicsState) : ℝ :=
  ρ U.p * (vNormal φ_x₂ U.v - φ_t)
theorem massFlux_def : massFlux =
    fun ρ φ_t φ_x₂ (U : ElastodynamicsState) ↦ ρ U.p * (vNormal φ_x₂ U.v - φ_t) := by rfl
@[simp] theorem massFlux_apply (ρ φ_t φ_x₂ U) :
    massFlux ρ φ_t φ_x₂ U = ρ U.p * (vNormal φ_x₂ U.v - φ_t) := by rfl
/-- Elastic momentum-jump coefficient `𝔐 = 𝔪² - ρ² (F_{1N}² + F_{2N}²)`. -/
def mFluxCoeff (ρ : ℝ → ℝ) (φ_t φ_x₂ : ℝ) (U : ElastodynamicsState) : ℝ :=
  massFlux ρ φ_t φ_x₂ U ^ 2 - ρ U.p ^ 2 * (fNormal φ_x₂ U.F 0 ^ 2 + fNormal φ_x₂ U.F 1 ^ 2)
theorem mFluxCoeff_def : mFluxCoeff = fun ρ φ_t φ_x₂ U ↦ massFlux ρ φ_t φ_x₂ U ^ 2 -
    ρ U.p ^ 2 * (fNormal φ_x₂ U.F 0 ^ 2 + fNormal φ_x₂ U.F 1 ^ 2) := by rfl
@[simp] theorem mFluxCoeff_apply (ρ φ_t φ_x₂ U) : mFluxCoeff ρ φ_t φ_x₂ U = massFlux ρ φ_t φ_x₂
    U ^ 2 - ρ U.p ^ 2 * (fNormal φ_x₂ U.F 0 ^ 2 + fNormal φ_x₂ U.F 1 ^ 2) := by rfl

/-- Rankine-Hugoniot jump boundary conditions across the shock front. -/
def SatisfiesRankineHugoniotBC (ρ : ℝ → ℝ) (φ_t φ_x₂ : ℝ)
    (UPlus UMinus : ElastodynamicsState) : Prop :=
  massFlux ρ φ_t φ_x₂ UPlus = massFlux ρ φ_t φ_x₂ UMinus ∧ mFluxCoeff ρ φ_t φ_x₂ UPlus *
    ((ρ UPlus.p)⁻¹ - (ρ UMinus.p)⁻¹) + (1 + φ_x₂ ^ 2) * (UPlus.p - UMinus.p) = 0 ∧
  vTangent φ_x₂ UPlus.v = vTangent φ_x₂ UMinus.v ∧ (∀ j, fTangent φ_x₂ UPlus.F j =
    fTangent φ_x₂ UMinus.F j) ∧ ∀ j, ρ UPlus.p * fNormal φ_x₂ UPlus.F j =
    ρ UMinus.p * fNormal φ_x₂ UMinus.F j
@[simp] theorem satisfiesRankineHugoniotBC_iff (ρ φ_t φ_x₂ UPlus UMinus) :
    SatisfiesRankineHugoniotBC ρ φ_t φ_x₂ UPlus UMinus ↔ massFlux ρ φ_t φ_x₂ UPlus =
      massFlux ρ φ_t φ_x₂ UMinus ∧ mFluxCoeff ρ φ_t φ_x₂ UPlus * ((ρ UPlus.p)⁻¹ -
      (ρ UMinus.p)⁻¹) + (1 + φ_x₂ ^ 2) * (UPlus.p - UMinus.p) = 0 ∧ vTangent φ_x₂ UPlus.v =
      vTangent φ_x₂ UMinus.v ∧ (∀ j, fTangent φ_x₂ UPlus.F j = fTangent φ_x₂ UMinus.F j) ∧
      ∀ j, ρ UPlus.p * fNormal φ_x₂ UPlus.F j = ρ UMinus.p * fNormal φ_x₂ UMinus.F j := by rfl

/-- Lax 1-shock conditions at a point of the shock front with positive mass transfer flux. -/
noncomputable def SatisfiesLaxOneShock (ρ : ℝ → ℝ) (φ_t φ_x₂ : ℝ)
    (UPlus UMinus : ElastodynamicsState) : Prop :=
  Real.sqrt (soundSpeedSq ρ UMinus.p * (1 + φ_x₂ ^ 2) + fNormal φ_x₂ UMinus.F 0 ^ 2 +
    fNormal φ_x₂ UMinus.F 1 ^ 2) < vNormal φ_x₂ UMinus.v - φ_t ∧ Real.sqrt (fNormal φ_x₂ UPlus.F
    0 ^ 2 + fNormal φ_x₂ UPlus.F 1 ^ 2) < vNormal φ_x₂ UPlus.v - φ_t ∧ vNormal φ_x₂ UPlus.v -
    φ_t < Real.sqrt (soundSpeedSq ρ UPlus.p * (1 + φ_x₂ ^ 2) + fNormal φ_x₂ UPlus.F 0 ^ 2 +
    fNormal φ_x₂ UPlus.F 1 ^ 2)
@[simp] theorem satisfiesLaxOneShock_iff (ρ φ_t φ_x₂ UPlus UMinus) :
    SatisfiesLaxOneShock ρ φ_t φ_x₂ UPlus UMinus ↔ Real.sqrt (soundSpeedSq ρ UMinus.p *
      (1 + φ_x₂ ^ 2) + fNormal φ_x₂ UMinus.F 0 ^ 2 + fNormal φ_x₂ UMinus.F 1 ^ 2) <
      vNormal φ_x₂ UMinus.v - φ_t ∧ Real.sqrt (fNormal φ_x₂ UPlus.F 0 ^ 2 + fNormal φ_x₂ UPlus.F
      1 ^ 2) < vNormal φ_x₂ UPlus.v - φ_t ∧ vNormal φ_x₂ UPlus.v - φ_t < Real.sqrt (soundSpeedSq
      ρ UPlus.p * (1 + φ_x₂ ^ 2) + fNormal φ_x₂ UPlus.F 0 ^ 2 +
      fNormal φ_x₂ UPlus.F 1 ^ 2) := by rfl

/-- Time partial derivative `∂ₜ U(t, x)` in the 7-vector representation. -/
noncomputable def stateDt (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ)
    (x : Fin 2 → ℝ) : Fin 7 → ℝ := fun i ↦ deriv (fun s ↦ toVec7 (U s x) i) t
theorem stateDt_def : stateDt = fun U t x i ↦ deriv (fun s ↦ toVec7 (U s x) i) t := by rfl
@[simp] theorem stateDt_apply (U t x i) :
    stateDt U t x i = deriv (fun s ↦ toVec7 (U s x) i) t := by rfl
/-- First spatial partial derivative `∂₁ U(t, x)` in the 7-vector representation. -/
noncomputable def stateDx₁ (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ)
    (x : Fin 2 → ℝ) : Fin 7 → ℝ := fun i ↦ deriv (fun s ↦ toVec7 (U t ![s, x 1]) i) (x 0)
theorem stateDx₁_def :
    stateDx₁ = fun U t x i ↦ deriv (fun s ↦ toVec7 (U t ![s, x 1]) i) (x 0) := by rfl
@[simp] theorem stateDx₁_apply (U t x i) :
    stateDx₁ U t x i = deriv (fun s ↦ toVec7 (U t ![s, x 1]) i) (x 0) := by rfl
/-- Second spatial partial derivative `∂₂ U(t, x)` in the 7-vector representation. -/
noncomputable def stateDx₂ (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ)
    (x : Fin 2 → ℝ) : Fin 7 → ℝ := fun i ↦ deriv (fun s ↦ toVec7 (U t ![x 0, s]) i) (x 1)
theorem stateDx₂_def :
    stateDx₂ = fun U t x i ↦ deriv (fun s ↦ toVec7 (U t ![x 0, s]) i) (x 1) := by rfl
@[simp] theorem stateDx₂_apply (U t x i) :
    stateDx₂ U t x i = deriv (fun s ↦ toVec7 (U t ![x 0, s]) i) (x 1) := by rfl

/-- Pointwise satisfaction of `A₀(U) ∂ₜ U + A₁(U) ∂₁ U + A₂(U) ∂₂ U = 0` at `(t, x)`. -/
noncomputable def SatisfiesElastodynamicsPDE (ρ : ℝ → ℝ)
    (U : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (t : ℝ) (x : Fin 2 → ℝ) : Prop :=
  A₀Mat ρ (U t x) *ᵥ stateDt U t x + A₁Mat ρ (U t x) *ᵥ stateDx₁ U t x +
    A₂Mat ρ (U t x) *ᵥ stateDx₂ U t x = 0
@[simp] theorem satisfiesElastodynamicsPDE_iff (ρ U t x) : SatisfiesElastodynamicsPDE ρ U t x ↔
    A₀Mat ρ (U t x) *ᵥ stateDt U t x + A₁Mat ρ (U t x) *ᵥ stateDx₁ U t x +
      A₂Mat ρ (U t x) *ᵥ stateDx₂ U t x = 0 := by rfl

/-- Classical `C²` piecewise-smooth shock solution `(U⁺, U⁻, φ)` on `[0, T]` with open-neighborhood
`C²` extensions `W±` and uniform bounds on the velocity fields `v±` and front derivatives
`∂ₜ φ, ∂₂ φ` on `[0, T]`. -/
noncomputable def IsSmoothShockSolution (ρ : ℝ → ℝ) (T : ℝ)
    (UPlus UMinus : ℝ → (Fin 2 → ℝ) → ElastodynamicsState) (φ : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ 2 ρ ∧ (ContDiff ℝ 2 φ ∧ ∃ C_φ, ∀ t ∈ Icc 0 T, ∀ x₂, |phiDt φ t x₂| ≤ C_φ ∧
    |phiDx₂ φ t x₂| ≤ C_φ) ∧ (∃ WPlus WMinus : Set (ℝ × (Fin 2 → ℝ)), IsOpen WPlus ∧
    IsOpen WMinus ∧ {q | q.1 ∈ Icc 0 T ∧ 0 ≤ q.2 0 - φ (q.1, q.2 1)} ⊆ WPlus ∧
    {q | q.1 ∈ Icc 0 T ∧ q.2 0 - φ (q.1, q.2 1) ≤ 0} ⊆ WMinus ∧ ContDiffOn ℝ 2 (fun q ↦
    toVec7 (UPlus q.1 q.2)) WPlus ∧ ContDiffOn ℝ 2 (fun q ↦ toVec7 (UMinus q.1 q.2)) WMinus) ∧
  (∃ C_v, ∀ t ∈ Icc 0 T, ∀ x, (0 ≤ x 0 - φ (t, x 1) → ‖(UPlus t x).v‖ ≤ C_v) ∧ (x 0 - φ (t, x 1)
    ≤ 0 → ‖(UMinus t x).v‖ ≤ C_v)) ∧ (∀ t ∈ Icc 0 T, ∀ x, (0 ≤ x 0 - φ (t, x 1) →
    IsHyperbolicState ρ (UPlus t x)) ∧ (x 0 - φ (t, x 1) ≤ 0 → IsHyperbolicState ρ (UMinus t x)))
  ∧ (∀ t ∈ Icc 0 T, (∀ x ∈ omegaPlus φ t, SatisfiesElastodynamicsPDE ρ UPlus t x) ∧
    (∀ x ∈ omegaMinus φ t, SatisfiesElastodynamicsPDE ρ UMinus t x)) ∧ ∀ t ∈ Icc 0 T, ∀ x₂,
    SatisfiesRankineHugoniotBC ρ (phiDt φ t x₂) (phiDx₂ φ t x₂) (UPlus t ![φ (t, x₂), x₂])
      (UMinus t ![φ (t, x₂), x₂])
@[simp] theorem isSmoothShockSolution_iff (ρ T UPlus UMinus φ) : IsSmoothShockSolution ρ T
    UPlus UMinus φ ↔ 0 < T ∧ ContDiff ℝ 2 ρ ∧ (ContDiff ℝ 2 φ ∧ ∃ C_φ, ∀ t ∈ Icc 0 T, ∀ x₂,
      |phiDt φ t x₂| ≤ C_φ ∧ |phiDx₂ φ t x₂| ≤ C_φ) ∧ (∃ WPlus WMinus : Set (ℝ × (Fin 2 → ℝ)),
      IsOpen WPlus ∧ IsOpen WMinus ∧ {q | q.1 ∈ Icc 0 T ∧ 0 ≤ q.2 0 - φ (q.1, q.2 1)} ⊆ WPlus ∧
      {q | q.1 ∈ Icc 0 T ∧ q.2 0 - φ (q.1, q.2 1) ≤ 0} ⊆ WMinus ∧ ContDiffOn ℝ 2 (fun q ↦
      toVec7 (UPlus q.1 q.2)) WPlus ∧ ContDiffOn ℝ 2 (fun q ↦ toVec7 (UMinus q.1 q.2)) WMinus) ∧
    (∃ C_v, ∀ t ∈ Icc 0 T, ∀ x, (0 ≤ x 0 - φ (t, x 1) → ‖(UPlus t x).v‖ ≤ C_v) ∧ (x 0 - φ (t, x 1)
      ≤ 0 → ‖(UMinus t x).v‖ ≤ C_v)) ∧ (∀ t ∈ Icc 0 T, ∀ x, (0 ≤ x 0 - φ (t, x 1) →
      IsHyperbolicState ρ (UPlus t x)) ∧ (x 0 - φ (t, x 1) ≤ 0 →
      IsHyperbolicState ρ (UMinus t x))) ∧ (∀ t ∈ Icc 0 T, (∀ x ∈ omegaPlus φ t,
      SatisfiesElastodynamicsPDE ρ UPlus t x) ∧ (∀ x ∈ omegaMinus φ t,
      SatisfiesElastodynamicsPDE ρ UMinus t x)) ∧ ∀ t ∈ Icc 0 T, ∀ x₂,
      SatisfiesRankineHugoniotBC ρ (phiDt φ t x₂) (phiDx₂ φ t x₂) (UPlus t ![φ (t, x₂), x₂])
        (UMinus t ![φ (t, x₂), x₂]) := by rfl

/-! ### 3. Rectilinear Shock Background and Dimensionless Stability Parameters -/

/-- Constant background parameters of a rectilinear shock along `x₁ = 0` with `v₂± = 0`. -/
@[ext]
structure RectilinearShockParams where
  /-- Equation of state `ρ = ρ(p)` giving density as a function of pressure. -/
  ρ : ℝ → ℝ
  /-- Downstream pressure `p̂⁺` behind the shock (`x₁ > 0`). -/
  pPlus : ℝ
  /-- Upstream pressure `p̂⁻` ahead of the shock (`x₁ < 0`). -/
  pMinus : ℝ
  /-- Downstream normal velocity `v̂₁⁺`. -/
  v1Plus : ℝ
  /-- Upstream normal velocity `v̂₁⁻`. -/
  v1Minus : ℝ
  /-- Downstream deformation gradient `F̂⁺`. -/
  FPlus : Matrix (Fin 2) (Fin 2) ℝ
  /-- Upstream deformation gradient `F̂⁻`. -/
  FMinus : Matrix (Fin 2) (Fin 2) ℝ

namespace RectilinearShockParams
/-- Constant downstream elastodynamics state `Û⁺ = (p̂⁺, (v̂₁⁺, 0), F̂⁺)`. -/
def statePlus (P : RectilinearShockParams) : ElastodynamicsState :=
  ⟨P.pPlus, ![P.v1Plus, 0], P.FPlus⟩
theorem statePlus_def (P) : statePlus P = ⟨P.pPlus, ![P.v1Plus, 0], P.FPlus⟩ := by rfl
@[simp] theorem statePlus_p (P : RectilinearShockParams) : P.statePlus.p = P.pPlus := by rfl
@[simp] theorem statePlus_v (P) : (statePlus P).v = ![P.v1Plus, 0] := by rfl
@[simp] theorem statePlus_F (P : RectilinearShockParams) : P.statePlus.F = P.FPlus := by rfl
/-- Constant upstream elastodynamics state `Û⁻ = (p̂⁻, (v̂₁⁻, 0), F̂⁻)`. -/
def stateMinus (P : RectilinearShockParams) : ElastodynamicsState :=
  ⟨P.pMinus, ![P.v1Minus, 0], P.FMinus⟩
theorem stateMinus_def (P) : stateMinus P = ⟨P.pMinus, ![P.v1Minus, 0], P.FMinus⟩ := by rfl
@[simp] theorem stateMinus_p (P : RectilinearShockParams) : P.stateMinus.p = P.pMinus := by rfl
@[simp] theorem stateMinus_v (P) : (stateMinus P).v = ![P.v1Minus, 0] := by rfl
@[simp] theorem stateMinus_F (P : RectilinearShockParams) : P.stateMinus.F = P.FMinus := by rfl
end RectilinearShockParams

/-- Steady Rankine-Hugoniot relations across a planar rectilinear shock `x₁ = 0`. -/
def SatisfiesSteadyRH (P : RectilinearShockParams) : Prop :=
  P.ρ P.pPlus / P.ρ P.pMinus = P.v1Minus / P.v1Plus ∧ (P.ρ P.pPlus / P.ρ P.pMinus) *
    (P.v1Plus ^ 2 - (P.FPlus 0 0 ^ 2 + P.FPlus 0 1 ^ 2)) * (P.ρ P.pPlus - P.ρ P.pMinus) =
    P.pPlus - P.pMinus ∧ (∀ j, P.FPlus 1 j = P.FMinus 1 j) ∧
    ∀ j, P.ρ P.pPlus * P.FPlus 0 j = P.ρ P.pMinus * P.FMinus 0 j
@[simp] theorem satisfiesSteadyRH_iff (P) : SatisfiesSteadyRH P ↔
    P.ρ P.pPlus / P.ρ P.pMinus = P.v1Minus / P.v1Plus ∧ (P.ρ P.pPlus / P.ρ P.pMinus) *
    (P.v1Plus ^ 2 - (P.FPlus 0 0 ^ 2 + P.FPlus 0 1 ^ 2)) * (P.ρ P.pPlus - P.ρ P.pMinus) =
    P.pPlus - P.pMinus ∧ (∀ j, P.FPlus 1 j = P.FMinus 1 j) ∧
    ∀ j, P.ρ P.pPlus * P.FPlus 0 j = P.ρ P.pMinus * P.FMinus 0 j := by rfl

/-- Bridge from steady rectilinear Rankine-Hugoniot relations to `SatisfiesRankineHugoniotBC`. -/
theorem satisfiesRankineHugoniotBC_of_satisfiesSteadyRH {P : RectilinearShockParams}
    (hρPlus : 0 < P.ρ P.pPlus) (hρMinus : 0 < P.ρ P.pMinus)
    (hvPlus : 0 < P.v1Plus) (hRH : SatisfiesSteadyRH P) :
    SatisfiesRankineHugoniotBC P.ρ 0 0 P.statePlus P.stateMinus := by
  rcases hRH with ⟨hmass, hmom, hF2, hF1⟩
  have hρP := hρPlus.ne'; have hρM := hρMinus.ne'; have hvP := hvPlus.ne'
  refine ⟨?_, ?_, by simp [vTangent_apply], fun j ↦ by simpa [fTangent_apply] using hF2 j,
    fun j ↦ by simpa [fNormal_apply] using hF1 j⟩
  · suffices P.ρ P.pPlus * P.v1Plus = P.ρ P.pMinus * P.v1Minus by
      simpa [massFlux_apply, vNormal_apply] using this
    field_simp at hmass ⊢; linarith
  · suffices ((P.ρ P.pPlus * P.v1Plus) ^ 2 - P.ρ P.pPlus ^ 2 * (P.FPlus 0 0 ^ 2 +
        P.FPlus 0 1 ^ 2)) * ((P.ρ P.pPlus)⁻¹ - (P.ρ P.pMinus)⁻¹) + (P.pPlus - P.pMinus) = 0 by
      simpa [mFluxCoeff_apply, massFlux_apply, vNormal_apply, fNormal_apply] using this
    rw [show ((P.ρ P.pPlus * P.v1Plus) ^ 2 - P.ρ P.pPlus ^ 2 * (P.FPlus 0 0 ^ 2 +
        P.FPlus 0 1 ^ 2)) * ((P.ρ P.pPlus)⁻¹ - (P.ρ P.pMinus)⁻¹) = -((P.ρ P.pPlus /
        P.ρ P.pMinus) * (P.v1Plus ^ 2 - (P.FPlus 0 0 ^ 2 + P.FPlus 0 1 ^ 2)) *
        (P.ρ P.pPlus - P.ρ P.pMinus)) by field_simp; ring, hmom]; ring

/-- Admissibility of a rectilinear shock wave background. -/
noncomputable def IsAdmissibleRectilinearShock (P : RectilinearShockParams) : Prop :=
  ContDiff ℝ 2 P.ρ ∧ IsHyperbolicState P.ρ P.statePlus ∧ IsHyperbolicState P.ρ P.stateMinus ∧
  0 < P.v1Plus ∧ 0 < P.v1Minus ∧ P.ρ P.pPlus ≠ P.ρ P.pMinus ∧ rhoDetF P.ρ P.statePlus = 1 ∧
  rhoDetF P.ρ P.stateMinus = 1 ∧ SatisfiesSteadyRH P ∧
  SatisfiesLaxOneShock P.ρ 0 0 P.statePlus P.stateMinus
@[simp] theorem isAdmissibleRectilinearShock_iff (P) : IsAdmissibleRectilinearShock P ↔
    ContDiff ℝ 2 P.ρ ∧ IsHyperbolicState P.ρ P.statePlus ∧ IsHyperbolicState P.ρ P.stateMinus ∧
    0 < P.v1Plus ∧ 0 < P.v1Minus ∧ P.ρ P.pPlus ≠ P.ρ P.pMinus ∧ rhoDetF P.ρ P.statePlus = 1 ∧
    rhoDetF P.ρ P.stateMinus = 1 ∧ SatisfiesSteadyRH P ∧
    SatisfiesLaxOneShock P.ρ 0 0 P.statePlus P.stateMinus := by rfl

/-- Unperturbed scaled downstream deformation gradient `ℱ = (ĉ⁺)⁻¹ F̂⁺`. -/
noncomputable def fcalMat (P : RectilinearShockParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹ • P.FPlus
theorem fcalMat_def (P : RectilinearShockParams) :
    fcalMat P = (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹ • P.FPlus := by rfl
@[simp] theorem fcalMat_apply (P i j) :
    fcalMat P i j = (Real.sqrt (soundSpeedSq P.ρ P.pPlus))⁻¹ * P.FPlus i j := by rfl
/-- Downstream Mach number `M = v̂₁⁺ / ĉ⁺`. -/
noncomputable def machPlus (P : RectilinearShockParams) : ℝ :=
  P.v1Plus / Real.sqrt (soundSpeedSq P.ρ P.pPlus)
theorem machPlus_def (P : RectilinearShockParams) :
    machPlus P = P.v1Plus / Real.sqrt (soundSpeedSq P.ρ P.pPlus) := by rfl
@[simp] theorem machPlus_apply (P) :
    machPlus P = P.v1Plus / Real.sqrt (soundSpeedSq P.ρ P.pPlus) := by rfl
/-- Upstream Mach number `M₋ = v̂₁⁻ / ĉ⁻`. -/
noncomputable def machMinus (P : RectilinearShockParams) : ℝ :=
  P.v1Minus / Real.sqrt (soundSpeedSq P.ρ P.pMinus)
theorem machMinus_def :
    machMinus = fun P ↦ P.v1Minus / Real.sqrt (soundSpeedSq P.ρ P.pMinus) := by rfl
@[simp] theorem machMinus_apply (P) :
    machMinus P = P.v1Minus / Real.sqrt (soundSpeedSq P.ρ P.pMinus) := by rfl
/-- Density compression ratio `R = ρ̂⁺ / ρ̂⁻`. -/
noncomputable def densityRatio (P : RectilinearShockParams) : ℝ := P.ρ P.pPlus / P.ρ P.pMinus
theorem densityRatio_def : densityRatio = fun P ↦ P.ρ P.pPlus / P.ρ P.pMinus := by rfl
@[simp] theorem densityRatio_apply (P) : densityRatio P = P.ρ P.pPlus / P.ρ P.pMinus := by rfl

/-- Squared normal elastic Mach parameter `M₁² = ℱ₁₁² + ℱ₁₂²`. -/
def m1Sq (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2
theorem m1Sq_def : m1Sq = fun ℱ ↦ ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2 := by rfl
@[simp] theorem m1Sq_apply (ℱ) : m1Sq ℱ = ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2 := by rfl
/-- Squared tangential elastic Mach parameter `M₂² = ℱ₂₁² + ℱ₂₂²`. -/
def m2Sq (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ℱ 1 0 ^ 2 + ℱ 1 1 ^ 2
theorem m2Sq_def : m2Sq = fun ℱ ↦ ℱ 1 0 ^ 2 + ℱ 1 1 ^ 2 := by rfl
@[simp] theorem m2Sq_apply (ℱ) : m2Sq ℱ = ℱ 1 0 ^ 2 + ℱ 1 1 ^ 2 := by rfl
/-- Squared fast magnetoelastic-type speed `M_*² = 1 + M₁²`. -/
def mStarSq (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 1 + m1Sq ℱ
theorem mStarSq_def : mStarSq = fun ℱ ↦ 1 + m1Sq ℱ := by rfl
@[simp] theorem mStarSq_apply (ℱ) : mStarSq ℱ = 1 + m1Sq ℱ := by rfl
/-- Off-diagonal Cauchy-Green shear coupling `ℓ₀ = ℱ₁₁ ℱ₂₁ + ℱ₁₂ ℱ₂₂`. -/
def ell0 (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ℱ 0 0 * ℱ 1 0 + ℱ 0 1 * ℱ 1 1
theorem ell0_def : ell0 = fun ℱ ↦ ℱ 0 0 * ℱ 1 0 + ℱ 0 1 * ℱ 1 1 := by rfl
@[simp] theorem ell0_apply (ℱ) : ell0 ℱ = ℱ 0 0 * ℱ 1 0 + ℱ 0 1 * ℱ 1 1 := by rfl
/-- Squared subsonic parameter `β² = M_*² - M²`. -/
def betaSq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := mStarSq ℱ - M ^ 2
theorem betaSq_def : betaSq = fun M ℱ ↦ mStarSq ℱ - M ^ 2 := by rfl
@[simp] theorem betaSq_apply (M ℱ) : betaSq M ℱ = mStarSq ℱ - M ^ 2 := by rfl
/-- Dimensionless subsonic parameter `β = √(M_*² - M²)`. -/
noncomputable def betaParam (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Real.sqrt (betaSq M ℱ)
theorem betaParam_def : betaParam = fun M ℱ ↦ Real.sqrt (betaSq M ℱ) := by rfl
@[simp] theorem betaParam_apply (M ℱ) : betaParam M ℱ = Real.sqrt (betaSq M ℱ) := by rfl
/-- Linearized boundary coefficient `d₀ = (M_*² + M²) / (2 M²)`. -/
noncomputable def d0Param (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (mStarSq ℱ + M ^ 2) / (2 * M ^ 2)
theorem d0Param_def : d0Param = fun M ℱ ↦ (mStarSq ℱ + M ^ 2) / (2 * M ^ 2) := by rfl
@[simp] theorem d0Param_apply (M ℱ) : d0Param M ℱ = (mStarSq ℱ + M ^ 2) / (2 * M ^ 2) := by rfl
/-- Linearized front-perturbation coefficient `a₀ = -β² R / (2 M²)`. -/
noncomputable def a0Param (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -(betaSq M ℱ * R) / (2 * M ^ 2)
theorem a0Param_def : a0Param = fun M R ℱ ↦ -(betaSq M ℱ * R) / (2 * M ^ 2) := by rfl
@[simp] theorem a0Param_apply (M R ℱ) : a0Param M R ℱ = -(betaSq M ℱ * R) / (2 * M ^ 2) := by rfl
/-- Auxiliary radical `σ = √(M_*² (1 + M₂²) - ℓ₀²)`. -/
noncomputable def sigmaParam (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (mStarSq ℱ * (1 + m2Sq ℱ) - ell0 ℱ ^ 2)
theorem sigmaParam_def :
    sigmaParam = fun ℱ ↦ Real.sqrt (mStarSq ℱ * (1 + m2Sq ℱ) - ell0 ℱ ^ 2) := by rfl
@[simp] theorem sigmaParam_apply (ℱ) :
    sigmaParam ℱ = Real.sqrt (mStarSq ℱ * (1 + m2Sq ℱ) - ell0 ℱ ^ 2) := by rfl
/-- Stability parameter `K = R (M² - M₁²) + M₂²`. -/
def kParam (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := R * (M ^ 2 - m1Sq ℱ) + m2Sq ℱ
theorem kParam_def : kParam = fun M R ℱ ↦ R * (M ^ 2 - m1Sq ℱ) + m2Sq ℱ := by rfl
@[simp] theorem kParam_apply (M R ℱ) : kParam M R ℱ = R * (M ^ 2 - m1Sq ℱ) + m2Sq ℱ := by rfl
/-- Lower stability threshold `K₁ = (M σ - |ℓ₀| β)² / M_*⁴`. -/
noncomputable def k1Param (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ) ^ 2 / mStarSq ℱ ^ 2
theorem k1Param_def : k1Param = fun M ℱ ↦
    (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ) ^ 2 / mStarSq ℱ ^ 2 := by rfl
@[simp] theorem k1Param_apply (M ℱ) :
    k1Param M ℱ = (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ) ^ 2 / mStarSq ℱ ^ 2 := by rfl
/-- Baseline parameter `K₂ = 1 + M₂²`. -/
def k2Param (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 1 + m2Sq ℱ
theorem k2Param_def : k2Param = fun ℱ ↦ 1 + m2Sq ℱ := by rfl
@[simp] theorem k2Param_apply (ℱ) : k2Param ℱ = 1 + m2Sq ℱ := by rfl
/-- Upper transition threshold `K₃ = (M σ + |ℓ₀| β)² / M_*⁴`. -/
noncomputable def k3Param (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M * sigmaParam ℱ + |ell0 ℱ| * betaParam M ℱ) ^ 2 / mStarSq ℱ ^ 2
theorem k3Param_def : k3Param = fun M ℱ ↦
    (M * sigmaParam ℱ + |ell0 ℱ| * betaParam M ℱ) ^ 2 / mStarSq ℱ ^ 2 := by rfl
@[simp] theorem k3Param_apply (M ℱ) :
    k3Param M ℱ = (M * sigmaParam ℱ + |ell0 ℱ| * betaParam M ℱ) ^ 2 / mStarSq ℱ ^ 2 := by rfl
/-- Squared elastic Mach number `M̃² = M² - M₁²`. -/
def tildeMSq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M ^ 2 - m1Sq ℱ
theorem tildeMSq_def : tildeMSq = fun M ℱ ↦ M ^ 2 - m1Sq ℱ := by rfl
@[simp] theorem tildeMSq_apply (M ℱ) : tildeMSq M ℱ = M ^ 2 - m1Sq ℱ := by rfl

/-- Stabilizing elastic discriminant `𝒟 = (M σ - |ℓ₀| β)² - M_*⁴ M̃²` in factored form. -/
noncomputable def dDiscrim (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ - mStarSq ℱ * Real.sqrt (tildeMSq M ℱ)) *
    (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ + mStarSq ℱ * Real.sqrt (tildeMSq M ℱ))
theorem dDiscrim_def : dDiscrim = fun M ℱ ↦ (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ -
    mStarSq ℱ * Real.sqrt (tildeMSq M ℱ)) * (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ +
    mStarSq ℱ * Real.sqrt (tildeMSq M ℱ)) := by rfl
@[simp] theorem dDiscrim_apply (M ℱ) : dDiscrim M ℱ = (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ
    - mStarSq ℱ * Real.sqrt (tildeMSq M ℱ)) * (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ +
    mStarSq ℱ * Real.sqrt (tildeMSq M ℱ)) := by rfl

/-- Dimensionless Lax 1-shock inequalities `M₁ < M < M_*` and `M / √(M² - M₁²) < M₋`. -/
noncomputable def SatisfiesDimensionlessLax (M M_minus : ℝ)
    (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ) ∧ M / Real.sqrt (M ^ 2 - m1Sq ℱ) < M_minus
@[simp] theorem satisfiesDimensionlessLax_iff (M M_minus ℱ) : SatisfiesDimensionlessLax M
    M_minus ℱ ↔ Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ) ∧
      M / Real.sqrt (M ^ 2 - m1Sq ℱ) < M_minus := by rfl

/-- Uniform stability condition in explicit scaled variables `(M, R, ℱ)`. -/
noncomputable def UniformStabilityCondition (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (1 + ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2 + M ^ 2) * (1 + (ℱ 0 0 ^ 2 + ℱ 1 0 ^ 2 + ℱ 0 1 ^ 2 + ℱ 1 1 ^ 2) +
    ℱ.det ^ 2) - (R * (M ^ 2 - ℱ 0 0 ^ 2 - ℱ 0 1 ^ 2) + ℱ 1 0 ^ 2 + ℱ 1 1 ^ 2) *
    (1 + ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2) ^ 2 + (ℱ 0 0 * ℱ 1 0 + ℱ 0 1 * ℱ 1 1) ^ 2 * (2 * (1 + ℱ 0 0 ^ 2 +
    ℱ 0 1 ^ 2) - M ^ 2) > 2 * M * |ℱ 0 0 * ℱ 1 0 + ℱ 0 1 * ℱ 1 1| * Real.sqrt ((1 + ℱ 0 0 ^ 2 +
    ℱ 0 1 ^ 2 - M ^ 2) * (1 + (ℱ 0 0 ^ 2 + ℱ 1 0 ^ 2 + ℱ 0 1 ^ 2 + ℱ 1 1 ^ 2) + ℱ.det ^ 2))
@[simp] theorem uniformStabilityCondition_iff (M R ℱ) : UniformStabilityCondition M R ℱ ↔
    (1 + ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2 + M ^ 2) * (1 + (ℱ 0 0 ^ 2 + ℱ 1 0 ^ 2 + ℱ 0 1 ^ 2 + ℱ 1 1 ^ 2) +
    ℱ.det ^ 2) - (R * (M ^ 2 - ℱ 0 0 ^ 2 - ℱ 0 1 ^ 2) + ℱ 1 0 ^ 2 + ℱ 1 1 ^ 2) * (1 + ℱ 0 0 ^ 2 +
    ℱ 0 1 ^ 2) ^ 2 + (ℱ 0 0 * ℱ 1 0 + ℱ 0 1 * ℱ 1 1) ^ 2 * (2 * (1 + ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2) -
    M ^ 2) > 2 * M * |ℱ 0 0 * ℱ 1 0 + ℱ 0 1 * ℱ 1 1| * Real.sqrt ((1 + ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2 -
    M ^ 2) * (1 + (ℱ 0 0 ^ 2 + ℱ 1 0 ^ 2 + ℱ 0 1 ^ 2 + ℱ 1 1 ^ 2) + ℱ.det ^ 2)) := by rfl

/-- Uniform stability condition in elastic Mach form `M̃² (R - 1) < 1 + 𝒟 / M_*⁴`. -/
noncomputable def UniformStabilityCondition1 (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  tildeMSq M ℱ * (R - 1) < 1 + dDiscrim M ℱ / mStarSq ℱ ^ 2
@[simp] theorem uniformStabilityCondition1_iff (M R ℱ) : UniformStabilityCondition1 M R ℱ ↔
    tildeMSq M ℱ * (R - 1) < 1 + dDiscrim M ℱ / mStarSq ℱ ^ 2 := by rfl
/-- Uniform stability condition in `(K, K₁, K₂)` form `K < K₁ + K₂`. -/
noncomputable def UniformStabilityConditionK (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  kParam M R ℱ < k1Param M ℱ + k2Param ℱ
@[simp] theorem uniformStabilityConditionK_iff (M R ℱ) :
    UniformStabilityConditionK M R ℱ ↔ kParam M R ℱ < k1Param M ℱ + k2Param ℱ := by rfl

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Explicit admissible uniformly stable rectilinear shock background (`ρ(p) = 1 + p`,
`p⁺ = 1`, `p⁻ = 0`, `R = 2`, `F⁺ = diag(1/2, 1)`, `F⁻ = I₂`, `v₁⁺ = √3 / 2`, `v₁⁻ = √3`). -/
noncomputable def sampleShockParams : RectilinearShockParams where
  ρ p := 1 + p; pPlus := 1; pMinus := 0; v1Plus := Real.sqrt 3 / 2; v1Minus := Real.sqrt 3
  FPlus := diagonal ![1 / 2, 1]; FMinus := 1
theorem sampleShockParams_def : sampleShockParams =
    ⟨fun p ↦ 1 + p, 1, 0, Real.sqrt 3 / 2, Real.sqrt 3, diagonal ![1 / 2, 1], 1⟩ := by rfl
@[simp] theorem sampleShockParams_rho : sampleShockParams.ρ = fun p ↦ 1 + p := by rfl
@[simp] theorem sampleShockParams_pPlus : sampleShockParams.pPlus = 1 := by rfl
@[simp] theorem sampleShockParams_pMinus : sampleShockParams.pMinus = 0 := by rfl
@[simp] theorem sampleShockParams_v1Plus : sampleShockParams.v1Plus = Real.sqrt 3 / 2 := by rfl
@[simp] theorem sampleShockParams_v1Minus : sampleShockParams.v1Minus = Real.sqrt 3 := by rfl
@[simp] theorem sampleShockParams_FPlus : sampleShockParams.FPlus = diagonal ![1 / 2, 1] := by rfl
@[simp] theorem sampleShockParams_FMinus : sampleShockParams.FMinus = 1 := by rfl

/-- Non-vacuity check: `sampleShockParams` is an admissible rectilinear 1-shock. -/
theorem isAdmissibleRectilinearShock_sample : IsAdmissibleRectilinearShock sampleShockParams := by
  have hderiv : ∀ x : ℝ, deriv (fun p : ℝ ↦ 1 + p) x = 1 := fun _ ↦ deriv_const_add_id 1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨contDiff_const.add contDiff_id, by simp [hderiv], by simp [hderiv],
    by rw [sampleShockParams_v1Plus]; positivity, by rw [sampleShockParams_v1Minus]; positivity,
    by simp, by simp [det_diagonal]; norm_num, by simp [det_one], ⟨?_, ?_,
    fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp; norm_num⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [sampleShockParams_rho, sampleShockParams_pPlus, sampleShockParams_pMinus,
      sampleShockParams_v1Plus, sampleShockParams_v1Minus]
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; norm_num
  · suffices ((1 + 1 : ℝ) / 1) * ((Real.sqrt 3 / 2) ^ 2 - (2 ^ 2)⁻¹) * (1 + 1 - 1) = 1 by simpa
    nlinarith [hsq3]
  · suffices Real.sqrt (1 + 1) < Real.sqrt 3 by simpa [hderiv]
    exact Real.sqrt_lt' (by positivity) |>.mpr (by nlinarith [hsq3])
  · suffices (1 / 2 : ℝ) < Real.sqrt 3 / 2 by simpa
    have hlt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  · suffices Real.sqrt 3 / 2 < Real.sqrt (1 + (2 ^ 2)⁻¹) by simpa [hderiv]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith [hsq3])

/-- Non-vacuity check: `sampleShockParams` satisfies the uniform stability condition. -/
theorem uniformStabilityCondition_sample :
    UniformStabilityCondition (machPlus sampleShockParams) (densityRatio sampleShockParams)
      (fcalMat sampleShockParams) := by
  have hderiv : deriv (fun p : ℝ ↦ 1 + p) 1 = 1 := deriv_const_add_id 1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdet : (fcalMat sampleShockParams).det = 2⁻¹ := by simp [det_fin_two, hderiv]
  suffices ((1 + 1 : ℝ) * ((Real.sqrt 3 / 2) ^ 2 - (2 ^ 2)⁻¹) + 1) * (1 + (2 ^ 2)⁻¹) ^ 2 <
      (1 + (2 ^ 2)⁻¹ + (Real.sqrt 3 / 2) ^ 2) * (1 + ((2 ^ 2)⁻¹ + 1) + (2⁻¹ : ℝ) ^ 2)
    by simpa [hderiv, hdet]
  nlinarith [hsq3]

/-- Non-vacuity check: the constant piecewise shock determined by `sampleShockParams` is a
classical smooth shock solution on `[0, 1]`. -/
theorem isSmoothShockSolution_sample : IsSmoothShockSolution sampleShockParams.ρ 1
    (fun _ _ ↦ sampleShockParams.statePlus) (fun _ _ ↦ sampleShockParams.stateMinus)
    (fun _ ↦ 0) := by
  rcases isAdmissibleRectilinearShock_sample with ⟨hρ, hP, hM, hvP, _, _, _, _, hRH, _⟩
  have hle : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h0 : (fun _ : Fin 7 ↦ (0 : ℝ)) = 0 := rfl
  have hnorm : ∀ r : ℝ, 0 ≤ r → r ≤ 2 → ‖![r, (0 : ℝ)]‖ ≤ 2 := fun r hr0 hr2 ↦
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> simp [abs_of_nonneg hr0, hr2]
  exact ⟨by norm_num, hρ, ⟨contDiff_const, 0, fun _ _ _ ↦ by simp [deriv_const]⟩,
    ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, contDiffOn_const,
      contDiffOn_const⟩, ⟨2, fun _ _ _ ↦ ⟨fun _ ↦ hnorm _ (by positivity) (by
        rw [sampleShockParams_v1Plus]; linarith), fun _ ↦ hnorm _ (by positivity) (by
        rw [sampleShockParams_v1Minus]; exact hle)⟩⟩, fun _ _ _ ↦ ⟨fun _ ↦ hP, fun _ ↦ hM⟩,
    fun _ _ ↦ ⟨fun _ _ ↦ by simp [stateDt_def, stateDx₁_def, stateDx₂_def, deriv_const, h0],
      fun _ _ ↦ by simp [stateDt_def, stateDx₁_def, stateDx₂_def, deriv_const, h0]⟩,
    fun _ _ _ ↦ by simpa [deriv_const] using
      satisfiesRankineHugoniotBC_of_satisfiesSteadyRH hP.1 hM.1 hvP hRH⟩

end Papers.arxiv_2102_08916
