module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mark W. Spong, "Integral
   Line-of-Sight Path Following Control of Magnetic Helical Microswimmers Subject to Step-Out
   Frequencies", arXiv:2104.14241 (v1), https://arxiv.org/abs/2104.14241, DOI:
   https://doi.org/10.1016/j.automatica.2021.109554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14241.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Geometry.Euclidean.AnnularSector

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Planar Path Coordinates, ILOS Reference Field, and Closed-Loop Error Dynamics

Formalizes the cross-track and along-track path coordinate transformation, the integral
line-of-sight (ILOS) reference vector field and integrator drift, the integrator anti-windup
asymptotics, and the unconstrained closed-loop cross-track and along-track coordinate derivatives.

## Main declarations

- **Planar path geometry & coordinate transformation**: `pathDir`, `pathDirPerp`, `rotMat2D`,
  `straightLine`, `polarAngle`, `crossTrackError`, `alongTrackPos`,
  `crossTrackError_eq_norm_mul_sin`, `alongTrackPos_eq_norm_mul_cos`,
  `position_eq_path_decomp`, `mem_straightLine_iff`.
- **ILOS reference vector field & integrator drift**: `ilosRefField`, `ilosRefField_def`,
  `ilosRefField_eq_polar`, `ilosRefField_eq_decomp`, `inner_pathDirPerp_ilosRefField`,
  `inner_pathDir_ilosRefField`, `ilosRefField_on_path`, `ilosIntegratorDrift`,
  `ilosIntegratorDrift_def`, `ilosIntegratorDrift_zero_zero`.
- **Integrator anti-windup asymptotics**: `tendsto_ilosIntegratorDrift_atTop`,
  `tendsto_ilosIntegratorDrift_atBot`.
- **Nominal feedback & closed-loop coordinate dynamics**: `nominalControl`, `nominalControl_def`,
  `nominalControl_one_zero`, `closedLoop_velocity_eq`, `disturbPerp`, `abs_disturbPerp_le_norm`,
  `disturbPar`, `abs_disturbPar_le_norm`, `hasDerivAt_crossTrackError_closedLoop`,
  `hasDerivAt_alongTrackPos_closedLoop`, `hasDerivAt_crossTrackError_nominalControl`,
  `crossTrackState`.

## Source correspondence

Corresponds to `microIFAC.tex` (`arXiv:2104.14241v1`):
- Section 2 (`\label{sec:dynmodel}`): `\label{eq:theta}`.
- Section 3 (`\label{sec:ContProb}`): `\label{eq:output}`, `\label{eq:ehatThetarPerp}`,
  `\label{eq:zeroState}`, `\label{eq:ehatThetar}`, `\label{eq:output2}`, `\label{eq:z2}`.
- Section 4.1 (`\label{subsec:los}`): `\label{eq:los}`, `\label{eq:losdynvar}`,
  `\label{eq:los2}`, `\label{eq:nomCont}`, `\label{eq:closed1}`, `\label{rem:Estimates}`,
  `\label{eq:varepsilonDot}`, `\label{eq:zdyn}`, `\label{eq:los3}`, `\label{rem:LOSprop}`,
  `\label{eq:xCross}`.

## Formalization notes

In `microIFAC.tex`, the chain-rule scaling in `\label{eq:varepsilonDot}`, `\label{eq:zdyn}`, and
`\label{eq:los3}` omits the gain factor `e_{11}` on the linear cross-track terms in
`\label{eq:los3}` and scales the disturbance projections by `α_d`. The theorems
`hasDerivAt_crossTrackError_closedLoop`, `hasDerivAt_alongTrackPos_closedLoop`, and
`hasDerivAt_crossTrackError_nominalControl` formalize the exact chain-rule derivatives for the
closed-loop velocity dynamics. See `Papers/arxiv-2104.14241/README.md` for details.
-/

public section

namespace Papers.arxiv_2104_14241

open Filter Matrix Set Topology
open scoped RealInnerProductSpace

/-! ### Planar Path Geometry, Polar Coordinates, and ILOS Reference Vector Field -/

/-- Unit direction vector `ê_{θ_r} = [cos θ_r, sin θ_r]ᵀ` parallel to the target straight line
`𝒫` making angle `θ_r` with the inertial x-axis. -/
noncomputable def pathDir (θ_r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then Real.cos θ_r else Real.sin θ_r

/-- Definitional unfolding of `pathDir`. -/
lemma pathDir_def (θ_r : ℝ) :
    pathDir θ_r = WithLp.toLp 2 fun i ↦ if i = 0 then Real.cos θ_r else Real.sin θ_r := by rfl

/-- First coordinate of `pathDir θ_r`. -/
@[simp]
lemma pathDir_zero (θ_r : ℝ) : pathDir θ_r 0 = Real.cos θ_r := by rfl

/-- Second coordinate of `pathDir θ_r`. -/
@[simp]
lemma pathDir_one (θ_r : ℝ) : pathDir θ_r 1 = Real.sin θ_r := by rfl

/-- Unit normal vector `ê_{θ_r}^⊥ = [-sin θ_r, cos θ_r]ᵀ` perpendicular to the target line `𝒫`. -/
noncomputable def pathDirPerp (θ_r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then -Real.sin θ_r else Real.cos θ_r

/-- Definitional unfolding of `pathDirPerp`. -/
lemma pathDirPerp_def (θ_r : ℝ) :
    pathDirPerp θ_r =
      WithLp.toLp 2 fun i ↦ if i = 0 then -Real.sin θ_r else Real.cos θ_r := by rfl

/-- First coordinate of `pathDirPerp θ_r`. -/
@[simp]
lemma pathDirPerp_zero (θ_r : ℝ) : pathDirPerp θ_r 0 = -Real.sin θ_r := by rfl

/-- Second coordinate of `pathDirPerp θ_r`. -/
@[simp]
lemma pathDirPerp_one (θ_r : ℝ) : pathDirPerp θ_r 1 = Real.cos θ_r := by rfl

/-- Unit Euclidean norm of `pathDir θ_r`. -/
@[simp]
theorem norm_pathDir (θ_r : ℝ) : ‖pathDir θ_r‖ = 1 := by
  have hsq : ‖pathDir θ_r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [pathDir_zero, pathDir_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ_r
  nlinarith [norm_nonneg (pathDir θ_r)]

/-- Unit Euclidean norm of `pathDirPerp θ_r`. -/
@[simp]
theorem norm_pathDirPerp (θ_r : ℝ) : ‖pathDirPerp θ_r‖ = 1 := by
  have hsq : ‖pathDirPerp θ_r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [pathDirPerp_zero, pathDirPerp_one, Real.norm_eq_abs, sq_abs, neg_sq]
    exact Real.sin_sq_add_cos_sq θ_r
  nlinarith [norm_nonneg (pathDirPerp θ_r)]

/-- Orthogonality of `pathDir θ_r` and `pathDirPerp θ_r`. -/
@[simp]
theorem inner_pathDir_pathDirPerp (θ_r : ℝ) : ⟪pathDir θ_r, pathDirPerp θ_r⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [pathDir_zero, pathDir_one, pathDirPerp_zero, pathDirPerp_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Orthogonality of `pathDirPerp θ_r` and `pathDir θ_r`. -/
@[simp]
theorem inner_pathDirPerp_pathDir (θ_r : ℝ) : ⟪pathDirPerp θ_r, pathDir θ_r⟫ = 0 := by
  rw [real_inner_comm, inner_pathDir_pathDirPerp]

/-- Planar counterclockwise rotation matrix `R_{θ_r}` by angle `θ_r`. -/
noncomputable def rotMat2D (θ_r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ_r
    | 0, 1 => -Real.sin θ_r
    | 1, 0 => Real.sin θ_r
    | 1, 1 => Real.cos θ_r

/-- Definitional unfolding of `rotMat2D`. -/
lemma rotMat2D_def (θ_r : ℝ) :
    rotMat2D θ_r = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos θ_r
      | 0, 1 => -Real.sin θ_r
      | 1, 0 => Real.sin θ_r
      | 1, 1 => Real.cos θ_r := by rfl

/-- Entrywise evaluation of `rotMat2D`. -/
@[simp]
lemma rotMat2D_apply (θ_r : ℝ) (i j : Fin 2) :
    rotMat2D θ_r i j =
      match i, j with
      | 0, 0 => Real.cos θ_r
      | 0, 1 => -Real.sin θ_r
      | 1, 0 => Real.sin θ_r
      | 1, 1 => Real.cos θ_r := by rfl

/-- Applying `rotMat2D θ_r` expands a planar vector in the orthonormal path frame
`(pathDir θ_r, pathDirPerp θ_r)`. -/
theorem rotMat2D_mulVec_eq (θ_r : ℝ) (v : Fin 2 → ℝ) :
    WithLp.toLp 2 ((rotMat2D θ_r).mulVec v) = v 0 • pathDir θ_r + v 1 • pathDirPerp θ_r := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat2D_apply, mul_comm]

/-- Target straight-line path `𝒫 = {τ • ê_{θ_r} | τ ∈ ℝ}` in the planar workspace. -/
def straightLine (θ_r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ τ : ℝ, p = τ • pathDir θ_r}

/-- Definitional unfolding of `straightLine`. -/
lemma straightLine_def (θ_r : ℝ) :
    straightLine θ_r = {p | ∃ τ : ℝ, p = τ • pathDir θ_r} := by rfl

/-- Polar angle `θ = atan2(p_z, p_x)` of a planar center-of-mass position vector `p`. -/
noncomputable def polarAngle (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan2 (p 1) (p 0)

/-- Definitional unfolding of `polarAngle`. -/
lemma polarAngle_def (p : EuclideanSpace ℝ (Fin 2)) :
    polarAngle p = Real.arctan2 (p 1) (p 0) := by rfl

/-- Signed cross-track error `ε = ê_{θ_r}^⊥ · p` from the microswimmer center of mass `p` to the
straight-line path `𝒫`. -/
noncomputable def crossTrackError (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪pathDirPerp θ_r, p⟫

/-- Definitional unfolding of `crossTrackError`. -/
lemma crossTrackError_def (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    crossTrackError θ_r p = ⟪pathDirPerp θ_r, p⟫ := by rfl

/-- Coordinate expression `ε = -sin(θ_r) p_x + cos(θ_r) p_z` for `crossTrackError`. -/
lemma crossTrackError_eq_coords (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    crossTrackError θ_r p = -Real.sin θ_r * p 0 + Real.cos θ_r * p 1 := by
  rw [crossTrackError_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [pathDirPerp_zero, pathDirPerp_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Projected position `z = ê_{θ_r} · p` of the microswimmer along the straight-line path `𝒫`. -/
noncomputable def alongTrackPos (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪pathDir θ_r, p⟫

/-- Definitional unfolding of `alongTrackPos`. -/
lemma alongTrackPos_def (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    alongTrackPos θ_r p = ⟪pathDir θ_r, p⟫ := by rfl

/-- Coordinate expression `z = cos(θ_r) p_x + sin(θ_r) p_z` for `alongTrackPos`. -/
lemma alongTrackPos_eq_coords (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    alongTrackPos θ_r p = Real.cos θ_r * p 0 + Real.sin θ_r * p 1 := by
  rw [alongTrackPos_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [pathDir_zero, pathDir_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_fin2_eq_sqrt (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Polar identity `ε = |p| sin(θ - θ_r)` for the cross-track error. -/
theorem crossTrackError_eq_norm_mul_sin (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    crossTrackError θ_r p = ‖p‖ * Real.sin (polarAngle p - θ_r) := by
  rw [crossTrackError_eq_coords, polarAngle_def, norm_fin2_eq_sqrt, Real.sin_sub]
  have hx := Real.norm_mul_cos_arctan2 (p 1) (p 0)
  have hy := Real.norm_mul_sin_arctan2 (p 1) (p 0)
  linarith [mul_sub (Real.sqrt (p 0 ^ 2 + p 1 ^ 2))
    (Real.sin (Real.arctan2 (p 1) (p 0)) * Real.cos θ_r)
    (Real.cos (Real.arctan2 (p 1) (p 0)) * Real.sin θ_r),
    show Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * (Real.sin (Real.arctan2 (p 1) (p 0)) * Real.cos θ_r) =
      p 1 * Real.cos θ_r by rw [← mul_assoc, hy],
    show Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * (Real.cos (Real.arctan2 (p 1) (p 0)) * Real.sin θ_r) =
      p 0 * Real.sin θ_r by rw [← mul_assoc, hx]]

/-- Polar identity `z = |p| cos(θ - θ_r)` for the along-track projected position. -/
theorem alongTrackPos_eq_norm_mul_cos (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    alongTrackPos θ_r p = ‖p‖ * Real.cos (polarAngle p - θ_r) := by
  rw [alongTrackPos_eq_coords, polarAngle_def, norm_fin2_eq_sqrt, Real.cos_sub]
  have hx := Real.norm_mul_cos_arctan2 (p 1) (p 0)
  have hy := Real.norm_mul_sin_arctan2 (p 1) (p 0)
  linarith [mul_add (Real.sqrt (p 0 ^ 2 + p 1 ^ 2))
    (Real.cos (Real.arctan2 (p 1) (p 0)) * Real.cos θ_r)
    (Real.sin (Real.arctan2 (p 1) (p 0)) * Real.sin θ_r),
    show Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * (Real.cos (Real.arctan2 (p 1) (p 0)) * Real.cos θ_r) =
      p 0 * Real.cos θ_r by rw [← mul_assoc, hx],
    show Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * (Real.sin (Real.arctan2 (p 1) (p 0)) * Real.sin θ_r) =
      p 1 * Real.sin θ_r by rw [← mul_assoc, hy]]

/-- Decomposition of any planar position `p` into along-track and cross-track components. -/
theorem position_eq_path_decomp (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p = alongTrackPos θ_r p • pathDir θ_r + crossTrackError θ_r p • pathDirPerp θ_r := by
  ext i
  rw [alongTrackPos_eq_coords, crossTrackError_eq_coords]
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, pathDir_zero, pathDirPerp_zero,
      smul_eq_mul]
    linear_combination -p 0 * Real.sin_sq_add_cos_sq θ_r
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, pathDir_one, pathDirPerp_one,
      smul_eq_mul]
    linear_combination -p 1 * Real.sin_sq_add_cos_sq θ_r

/-- A planar position `p` lies on the straight-line path `𝒫` if and only if its cross-track error
vanishes. -/
@[simp]
theorem mem_straightLine_iff (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ straightLine θ_r ↔ crossTrackError θ_r p = 0 := by
  constructor
  · rintro ⟨τ, rfl⟩
    rw [crossTrackError_def, inner_smul_right, inner_pathDirPerp_pathDir, mul_zero]
  · intro hε
    refine ⟨alongTrackPos θ_r p, ?_⟩
    conv_lhs => rw [position_eq_path_decomp θ_r p]
    rw [hε, zero_smul, add_zero]

/-- Integral line-of-sight (ILOS) reference vector field
`v^d(p, s) = α_d R_{θ_r} [Δ_LOS, -ε(p) - σ₀ s]ᵀ`. -/
noncomputable def ilosRefField (θ_r α_d σ₀ Δ_LOS : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  α_d • WithLp.toLp 2 ((rotMat2D θ_r).mulVec fun i ↦
    if i = 0 then Δ_LOS else -crossTrackError θ_r p - σ₀ * s)

/-- Definitional unfolding of `ilosRefField`. -/
lemma ilosRefField_def (θ_r α_d σ₀ Δ_LOS : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ilosRefField θ_r α_d σ₀ Δ_LOS p s =
      α_d • WithLp.toLp 2 ((rotMat2D θ_r).mulVec fun i ↦
        if i = 0 then Δ_LOS else -crossTrackError θ_r p - σ₀ * s) := by rfl

/-- Polar form of the ILOS reference vector field substituting `ε = |p| sin(θ - θ_r)`. -/
theorem ilosRefField_eq_polar (θ_r α_d σ₀ Δ_LOS : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ilosRefField θ_r α_d σ₀ Δ_LOS p s =
      α_d • WithLp.toLp 2 ((rotMat2D θ_r).mulVec fun i ↦
        if i = 0 then Δ_LOS else -(‖p‖ * Real.sin (polarAngle p - θ_r)) - σ₀ * s) := by
  rw [ilosRefField_def, crossTrackError_eq_norm_mul_sin]

/-- Path-frame decomposition of the ILOS reference vector field. -/
theorem ilosRefField_eq_decomp (θ_r α_d σ₀ Δ_LOS : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ilosRefField θ_r α_d σ₀ Δ_LOS p s =
      (α_d * Δ_LOS) • pathDir θ_r +
        (α_d * (-crossTrackError θ_r p - σ₀ * s)) • pathDirPerp θ_r := by
  rw [ilosRefField_def, rotMat2D_mulVec_eq, smul_add, smul_smul, smul_smul]
  rfl

/-- Cross-track projection of the ILOS reference vector field. -/
@[simp]
theorem inner_pathDirPerp_ilosRefField (θ_r α_d σ₀ Δ_LOS : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ⟪pathDirPerp θ_r, ilosRefField θ_r α_d σ₀ Δ_LOS p s⟫ =
      α_d * (-crossTrackError θ_r p - σ₀ * s) := by
  rw [ilosRefField_eq_decomp, inner_add_right, inner_smul_right, inner_smul_right,
    inner_pathDirPerp_pathDir, real_inner_self_eq_norm_sq, norm_pathDirPerp]
  ring

/-- Along-track projection of the ILOS reference vector field. -/
@[simp]
theorem inner_pathDir_ilosRefField (θ_r α_d σ₀ Δ_LOS : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ⟪pathDir θ_r, ilosRefField θ_r α_d σ₀ Δ_LOS p s⟫ = α_d * Δ_LOS := by
  rw [ilosRefField_eq_decomp, inner_add_right, inner_smul_right, inner_smul_right,
    inner_pathDir_pathDirPerp, real_inner_self_eq_norm_sq, norm_pathDir]
  ring

/-- On the desired path `𝒫` with zero integral state (`s = 0`), the ILOS reference vector field
points along `pathDir θ_r` with magnitude `α_d * Δ_LOS`. -/
theorem ilosRefField_on_path (θ_r α_d σ₀ Δ_LOS : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ straightLine θ_r) :
    ilosRefField θ_r α_d σ₀ Δ_LOS p 0 = (α_d * Δ_LOS) • pathDir θ_r := by
  rw [ilosRefField_eq_decomp, (mem_straightLine_iff θ_r p).mp hp]
  simp

/-- Right-hand side of the ILOS dynamic integral variable equation
`ṡ = -k_d s + Δ_LOS ε / ((ε + σ₀ s)² + Δ_LOS²)`. -/
noncomputable def ilosIntegratorDrift (σ₀ Δ_LOS k_d ε s : ℝ) : ℝ :=
  -k_d * s + Δ_LOS * (ε / ((ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2))

/-- Definitional unfolding of `ilosIntegratorDrift`. -/
lemma ilosIntegratorDrift_def (σ₀ Δ_LOS k_d ε s : ℝ) :
    ilosIntegratorDrift σ₀ Δ_LOS k_d ε s =
      -k_d * s + Δ_LOS * (ε / ((ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2)) := by rfl

/-- At `ε = 0` and `s = 0`, the ILOS integrator drift vanishes. -/
@[simp]
lemma ilosIntegratorDrift_zero_zero (σ₀ Δ_LOS k_d : ℝ) :
    ilosIntegratorDrift σ₀ Δ_LOS k_d 0 0 = 0 := by
  simp [ilosIntegratorDrift_def]

/-! ### 1. Integrator Anti-Windup Asymptotics -/

private lemma tendsto_div_shifted_sq_add_sq_atTop (σ₀ Δ_LOS s : ℝ) (hΔ : 0 < Δ_LOS) :
    Tendsto (fun ε : ℝ ↦ ε / ((ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2)) atTop (𝓝 0) := by
  have hden_pos : ∀ ε : ℝ, 0 < (ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2 := fun ε ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hΔ)
  have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have htop : Tendsto (fun ε : ℝ ↦ 4 * ε⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ε hε
    exact div_nonneg hε (hden_pos ε).le
  · filter_upwards [eventually_gt_atTop (max 1 (2 * |σ₀ * s|))] with ε hε
    have hε1 : 1 < ε := (le_max_left _ _).trans_lt hε
    have hε_pos : 0 < ε := zero_lt_one.trans hε1
    have habs : 2 * |σ₀ * s| < ε := (le_max_right _ _).trans_lt hε
    have hlow : ε / 2 ≤ ε + σ₀ * s := by linarith [neg_abs_le (σ₀ * s)]
    have hsq : ε ^ 2 / 4 ≤ (ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2 := by
      have h1 : (ε / 2) ^ 2 ≤ (ε + σ₀ * s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlow 2
      linarith [sq_nonneg Δ_LOS]
    calc
      ε / ((ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2) ≤ ε / (ε ^ 2 / 4) :=
        div_le_div_of_nonneg_left hε_pos.le (by positivity) hsq
      _ = 4 * ε⁻¹ := by field_simp [hε_pos.ne']

/-- As the cross-track error `ε → +∞`, the ILOS integrator drift `ilosIntegratorDrift` converges to
`-k_d * s`, attenuating integral wind-up far from the desired path. -/
theorem tendsto_ilosIntegratorDrift_atTop (σ₀ Δ_LOS k_d s : ℝ) (hΔ : 0 < Δ_LOS) :
    Tendsto (fun ε ↦ ilosIntegratorDrift σ₀ Δ_LOS k_d ε s) atTop (𝓝 (-k_d * s)) := by
  have hfun : (fun ε ↦ ilosIntegratorDrift σ₀ Δ_LOS k_d ε s) =
      fun ε ↦ -k_d * s + Δ_LOS * (ε / ((ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2)) :=
    funext fun ε ↦ ilosIntegratorDrift_def σ₀ Δ_LOS k_d ε s
  rw [hfun]
  simpa only [mul_zero, add_zero] using
    tendsto_const_nhds.add ((tendsto_div_shifted_sq_add_sq_atTop σ₀ Δ_LOS s hΔ).const_mul Δ_LOS)

/-- As the cross-track error `ε → -∞`, the ILOS integrator drift `ilosIntegratorDrift` converges to
`-k_d * s`, attenuating integral wind-up symmetrically on both sides of the path. -/
theorem tendsto_ilosIntegratorDrift_atBot (σ₀ Δ_LOS k_d s : ℝ) (hΔ : 0 < Δ_LOS) :
    Tendsto (fun ε ↦ ilosIntegratorDrift σ₀ Δ_LOS k_d ε s) atBot (𝓝 (-k_d * s)) := by
  have hcomp : Tendsto (fun ε : ℝ ↦ (-ε) / ((-ε + -σ₀ * s) ^ 2 + Δ_LOS ^ 2)) atBot (𝓝 0) :=
    (tendsto_div_shifted_sq_add_sq_atTop (-σ₀) Δ_LOS s hΔ).comp tendsto_neg_atBot_atTop
  have hneg : Tendsto (fun ε : ℝ ↦ ε / ((ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2)) atBot (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ -((-ε) / ((-ε + -σ₀ * s) ^ 2 + Δ_LOS ^ 2))) atBot (𝓝 0) := by
      simpa only [neg_zero] using hcomp.neg
    refine h0.congr fun ε ↦ ?_
    have hsq : (-ε + -σ₀ * s) ^ 2 = (ε + σ₀ * s) ^ 2 := by ring
    rw [hsq, neg_div, neg_neg]
  have hfun : (fun ε ↦ ilosIntegratorDrift σ₀ Δ_LOS k_d ε s) =
      fun ε ↦ -k_d * s + Δ_LOS * (ε / ((ε + σ₀ * s) ^ 2 + Δ_LOS ^ 2)) :=
    funext fun ε ↦ ilosIntegratorDrift_def σ₀ Δ_LOS k_d ε s
  rw [hfun]
  simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hneg.const_mul Δ_LOS)

/-! ### 2. Nominal Unconstrained Feedback and Closed-Loop Coordinate Dynamics -/

/-- Nominal unconstrained planar angular-velocity control law
`u = (1 / e11Hat) • v_d - (1 / e11Hat) • dHat` formed from parameter estimate `e11Hat`, disturbance
estimate `dHat`, and desired velocity `v_d`. -/
noncomputable def nominalControl (e11Hat : ℝ) (dHat v_d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / e11Hat) • v_d - (1 / e11Hat) • dHat

/-- Definitional unfolding of `nominalControl`. -/
lemma nominalControl_def (e11Hat : ℝ) (dHat v_d : EuclideanSpace ℝ (Fin 2)) :
    nominalControl e11Hat dHat v_d = (1 / e11Hat) • v_d - (1 / e11Hat) • dHat := by rfl

/-- With uninformative estimates `e11Hat = 1` and `dHat = 0`, the nominal control equals `v_d`. -/
@[simp]
theorem nominalControl_one_zero (v_d : EuclideanSpace ℝ (Fin 2)) :
    nominalControl 1 0 v_d = v_d := by
  rw [nominalControl_def, div_one, one_smul, smul_zero, sub_zero]

/-- Closed-loop planar center-of-mass velocity identity under `nominalControl` whenever the gain
estimate `e11Hat` is nonzero. -/
theorem closedLoop_velocity_eq (e11 e11Hat : ℝ) (he11Hat : e11Hat ≠ 0)
    (d_μ dHat v_d : EuclideanSpace ℝ (Fin 2)) :
    e11 • nominalControl e11Hat dHat v_d + d_μ =
      (e11 / e11Hat) • v_d + d_μ - (e11 / e11Hat) • dHat := by
  have hscale : e11Hat • nominalControl e11Hat dHat v_d = v_d - dHat := by
    rw [nominalControl_def, smul_sub, smul_smul, smul_smul, mul_one_div_cancel he11Hat,
      one_smul, one_smul]
  have hu : e11 • nominalControl e11Hat dHat v_d =
      (e11 / e11Hat) • (e11Hat • nominalControl e11Hat dHat v_d) := by
    rw [smul_smul, div_mul_cancel₀ _ he11Hat]
  rw [hu, hscale, smul_sub, sub_add_eq_add_sub]

/-- Cross-track projection `d_μ^⊥ = ê_{θ_r}^⊥ · d_μ` of the planar disturbance velocity `d_μ`. -/
noncomputable def disturbPerp (θ_r : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪pathDirPerp θ_r, d_μ⟫

/-- Definitional unfolding of `disturbPerp`. -/
lemma disturbPerp_def (θ_r : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    disturbPerp θ_r d_μ = ⟪pathDirPerp θ_r, d_μ⟫ := by rfl

/-- The cross-track disturbance component is bounded in magnitude by the Euclidean norm `‖d_μ‖`. -/
theorem abs_disturbPerp_le_norm (θ_r : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    |disturbPerp θ_r d_μ| ≤ ‖d_μ‖ := by
  rw [disturbPerp_def]
  calc
    |⟪pathDirPerp θ_r, d_μ⟫| ≤ ‖pathDirPerp θ_r‖ * ‖d_μ‖ := abs_real_inner_le_norm _ _
    _ = ‖d_μ‖ := by rw [norm_pathDirPerp, one_mul]

/-- Along-track projection `d_μ^∥ = ê_{θ_r} · d_μ` of the planar disturbance velocity `d_μ`. -/
noncomputable def disturbPar (θ_r : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪pathDir θ_r, d_μ⟫

/-- Definitional unfolding of `disturbPar`. -/
lemma disturbPar_def (θ_r : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    disturbPar θ_r d_μ = ⟪pathDir θ_r, d_μ⟫ := by rfl

/-- The along-track disturbance component is bounded in magnitude by the Euclidean norm `‖d_μ‖`. -/
theorem abs_disturbPar_le_norm (θ_r : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    |disturbPar θ_r d_μ| ≤ ‖d_μ‖ := by
  rw [disturbPar_def]
  calc
    |⟪pathDir θ_r, d_μ⟫| ≤ ‖pathDir θ_r‖ * ‖d_μ‖ := abs_real_inner_le_norm _ _
    _ = ‖d_μ‖ := by rw [norm_pathDir, one_mul]

/-- Exact time derivative of the cross-track error `ε(t) = crossTrackError θ_r (p t)` along the
physical closed-loop dynamics `ṗ = e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t` with
`e11Hat = 1` and `dHat = 0`. -/
theorem hasDerivAt_crossTrackError_closedLoop (θ_r e11 α_d σ₀ Δ_LOS : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ) (d_μ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hp : HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t) t) :
    HasDerivAt (fun τ ↦ crossTrackError θ_r (p τ))
      (-e11 * α_d * crossTrackError θ_r (p t) - e11 * α_d * σ₀ * s t +
        disturbPerp θ_r (d_μ t)) t := by
  have hfun : (fun τ ↦ crossTrackError θ_r (p τ)) = fun τ ↦ ⟪pathDirPerp θ_r, p τ⟫ :=
    funext fun τ ↦ crossTrackError_def θ_r (p τ)
  rw [hfun]
  refine ((hasDerivAt_const t (pathDirPerp θ_r)).inner ℝ hp).congr_deriv ?_
  rw [inner_zero_left, add_zero, inner_add_right, inner_smul_right,
    inner_pathDirPerp_ilosRefField, ← disturbPerp_def]
  ring

/-- Exact time derivative of the along-track projected position `z(t) = alongTrackPos θ_r (p t)`
along the physical closed-loop dynamics `ṗ = e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) +
d_μ t` with `e11Hat = 1` and `dHat = 0`. -/
theorem hasDerivAt_alongTrackPos_closedLoop (θ_r e11 α_d σ₀ Δ_LOS : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ) (d_μ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hp : HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t) t) :
    HasDerivAt (fun τ ↦ alongTrackPos θ_r (p τ))
      (e11 * α_d * Δ_LOS + disturbPar θ_r (d_μ t)) t := by
  have hfun : (fun τ ↦ alongTrackPos θ_r (p τ)) = fun τ ↦ ⟪pathDir θ_r, p τ⟫ :=
    funext fun τ ↦ alongTrackPos_def θ_r (p τ)
  rw [hfun]
  refine ((hasDerivAt_const t (pathDir θ_r)).inner ℝ hp).congr_deriv ?_
  rw [inner_zero_left, add_zero, inner_add_right, inner_smul_right,
    inner_pathDir_ilosRefField, ← disturbPar_def]
  ring

/-- Exact time derivative of the cross-track error `ε(t) = crossTrackError θ_r (p t)` along the
physical closed-loop dynamics under `nominalControl` for arbitrary nonzero gain estimate
`e11Hat ≠ 0` and disturbance estimate `dHat`. -/
theorem hasDerivAt_crossTrackError_nominalControl (θ_r e11 e11Hat α_d σ₀ Δ_LOS : ℝ)
    (he11Hat : e11Hat ≠ 0) (dHat : EuclideanSpace ℝ (Fin 2))
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ) (d_μ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hp : HasDerivAt p
      (e11 • nominalControl e11Hat dHat (ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) + d_μ t) t) :
    HasDerivAt (fun τ ↦ crossTrackError θ_r (p τ))
      ((e11 / e11Hat) * α_d * (-crossTrackError θ_r (p t) - σ₀ * s t) +
        disturbPerp θ_r (d_μ t) - (e11 / e11Hat) * disturbPerp θ_r dHat) t := by
  have hfun : (fun τ ↦ crossTrackError θ_r (p τ)) = fun τ ↦ ⟪pathDirPerp θ_r, p τ⟫ :=
    funext fun τ ↦ crossTrackError_def θ_r (p τ)
  rw [hfun]
  refine ((hasDerivAt_const t (pathDirPerp θ_r)).inner ℝ hp).congr_deriv ?_
  rw [inner_zero_left, add_zero, closedLoop_velocity_eq e11 e11Hat he11Hat,
    inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_pathDirPerp_ilosRefField, ← disturbPerp_def, ← disturbPerp_def]
  ring

/-- Combined cross-track error and integral state vector `x = [ε(p), s]ᵀ : Fin 2 → ℝ`. -/
noncomputable def crossTrackState (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then crossTrackError θ_r p else s

/-- Definitional unfolding of `crossTrackState`. -/
lemma crossTrackState_def (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    crossTrackState θ_r p s = fun i ↦ if i = 0 then crossTrackError θ_r p else s := by rfl

/-- First coordinate of `crossTrackState`. -/
@[simp]
lemma crossTrackState_zero (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    crossTrackState θ_r p s 0 = crossTrackError θ_r p := by rfl

/-- Second coordinate of `crossTrackState`. -/
@[simp]
lemma crossTrackState_one (θ_r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    crossTrackState θ_r p s 1 = s := by rfl

end Papers.arxiv_2104_14241
